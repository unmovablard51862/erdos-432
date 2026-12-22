module

public import CoprimeSums.Stability.Split

/-!
# Joint stability on two intervals of arbitrary lengths

Above the smaller cardinality, keep charging the larger set for
its unavoidable collisions. This gives an extra logarithm of the
ratio of the cardinalities in the final estimate.
-/

@[expose] public section

open Finset Real CoprimeSums.Upper

namespace CoprimeSums.Stability

variable {A B : Finset ℕ} {s p x y z : ℕ}

theorem collision_min (ha : 0 < A.card) {f : ℕ → ℕ} (hf : ∀ a ∈ A, f a ∈ range p)
    (hp : 0 < p) : 1 / (p:ℝ) ≤ collision A p f := by
  rw [div_le_iff₀' (by exact_mod_cast hp : (0:ℝ) < p)]
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_range,freq_sum ha hf,
    collision] using sum_mul_sq_le_sq_mul_sq (range p) (fun _ => (1:ℝ)) (freq A f)

theorem excess_budget (ha : 0 < A.card) (hx : ∀ a ∈ A, a ≤ x) (hz : z ≤ A.card)
    {g : ℕ → ℕ → ℕ} (hgr : ∀ p, Nat.Prime p → ∀ a ∈ A, g p a ∈ range p)
    (hg : ∀ p, Nat.Prime p → ∀ a b, g p b = g p a → b ≡ a [MOD p]) :
    ∑ p ∈ Nat.primesLE z, (log p * collision A p (g p) - log p / p) ≤
      log x - log A.card + 5 := by
  have hP : ∀ p ∈ Nat.primesLE A.card, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primesLE hp
  have hl := collision_budget ha hx hP (g := g)
    (fun p hp => hgr p (hP p hp)) (fun p hp => hg p (hP p hp))
  have hu : (∑ p ∈ Nat.primesLE A.card, log p) / A.card ≤ 2 :=
    (div_le_iff₀ (by positivity : 0 < (A.card:ℝ))).mpr (weighted_upper _)
  apply (sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono hz) ?_).trans
  · rw [sum_sub_distrib]
    linarith [weighted_lower ha]
  · intro p hp _
    have h := hP p hp
    apply sub_nonneg.mpr
    simpa only [← mul_div_assoc,mul_one] using
      mul_le_mul_of_nonneg_left (collision_min ha (hgr p h) h.pos) h.log_pos.le

/-- The same partition can be used simultaneously for all subsamples satisfying Fits.
The bound depends on both cardinalities, even if they are very different. -/
theorem deviation_budget (ha : z ≤ A.card) (hb : z ≤ B.card)
    (hxa : ∀ a ∈ A, a ≤ x) (hxb : ∀ b ∈ B, b ≤ y) (hz : 0 < z)
    {U : ℕ → Finset ℕ}
    (hfits : ∀ p ∈ Nat.primesLE z, Fits A B (residue s 0 p) (· % p) (U p)) :
    ∑ p ∈ Nat.primesLE z, log p * deviation s p A B (U p) ≤
      log x + log y - log A.card - log B.card - 2 * log z + 24 := by
  have ha' := hz.trans_le ha
  have hb' := hz.trans_le hb
  have hl := excess_budget ha' hxa ha (g := residue s 0)
    (fun _ hp _ _ => mem_range.mpr (Nat.mod_lt _ hp.pos))
    (fun _ hp _ _ => (residue_eq hp).mp)
  have hr := excess_budget hb' hxb hb (g := fun p b => b % p)
    (fun _ hp _ _ => mem_range.mpr (Nat.mod_lt _ hp.pos))
    (fun _ _ _ _ h => h)
  have hu : (∑ p ∈ Nat.primesLE z, log p) / B.card ≤ 2 := by
    rw [div_le_iff₀ (by positivity : 0 < (B.card:ℝ))]
    exact (weighted_upper z).trans (by gcongr)
  calc
    _ ≤ ∑ p ∈ Nat.primesLE z,
        ((log p * collision A p (residue s 0 p) - log p / p) +
        (log p * collision B p (· % p) - log p / p) - 2 * (log p / p) +
        4 * (log p / B.card)) := by
      refine sum_le_sum fun p hp => ?_
      have h := Nat.prime_of_mem_primesLE hp
      have hd := deviation_le (hfits p hp) h ha' hb'
      have hh := mul_le_mul_of_nonneg_left hd h.log_pos.le
      simp only [div_eq_mul_inv] at hh ⊢
      linarith
    _ ≤ _ := by
      rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← sum_div]
      linarith [weighted_lower hz]

theorem Free_product (h : Free s A B)
    (hx : 0 < x) (hy : 0 < y) (hxa : ∀ a ∈ A, a ≤ x) (hxb : ∀ b ∈ B, b ≤ y) :
    (A.card:ℝ) * B.card * (min A.card B.card : ℕ)^2 ≤ exp 24 * x * y := by
  let z := min A.card B.card
  by_cases he : z = 0
  · change min A.card B.card = 0 at he
    rw [he]
    simp only [Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    positivity
  have hz := Nat.pos_of_ne_zero he
  have ha : z ≤ A.card := min_le_left ..
  have hb : z ≤ B.card := min_le_right ..
  have ha' := hz.trans_le ha
  have hb' := hz.trans_le hb
  have ht := deviation_budget ha hb hxa hxb hz (U := blocked s 0 A)
    (fun p hp => fits_of_free (Subset.rfl) h (Nat.prime_of_mem_primesLE hp))
  have hn : 0 ≤ ∑ p ∈ Nat.primesLE z, log p * deviation s p A B (blocked s 0 A p) :=
    sum_nonneg fun p hp => mul_nonneg (log_natCast_nonneg p) (deviation_nn ..)
  change (A.card:ℝ) * B.card * (z:ℝ)^2 ≤ _
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_exp]
  push_cast
  linarith

end CoprimeSums.Stability
