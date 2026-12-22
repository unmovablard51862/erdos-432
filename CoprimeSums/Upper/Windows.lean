module

public import CoprimeSums.Upper.Finite
public import CoprimeSums.Rough.Primes

/-!
# Forbidden residue densities for an arbitrary fixed width

Even if the shifts vary with the cutoff, most primes in a sufficiently
wide interval see them all as distinct. We use the elementary product
bounds from the lower construction to give each interval a definite
sum of reciprocal primes.
-/

@[expose] public section

open Finset CoprimeSums.Brun CoprimeSums.Rough

namespace CoprimeSums.Upper

variable {A : Finset ℕ} {s X m p n j r D : ℕ}

def exceptional (A : Finset ℕ) :=
  (A ×ˢ A).biUnion fun v => (v.1-v.2).primeFactors

theorem exceptional_card (ha : ∀ a ∈ A, a ≤ 2^m) :
    (exceptional A).card ≤ A.card^2 * m := by
  rw [sq,← card_product]
  apply card_biUnion_le_card_mul
  intro x hx
  exact factor_bound ((Nat.sub_le _ _).trans (ha _ (mem_product.mp hx).1))

private theorem avoids_diff {a b : ℕ} (hp : Nat.Prime p) (hne : p ∉ exceptional A)
    (ha : a ∈ A) (hb : b ∈ A) (h : a < b) : ¬a ≡ b [MOD p] := by
  intro he
  exact hne (mem_biUnion.mpr ⟨(b,a),mem_product.mpr ⟨hb,ha⟩,Nat.mem_primeFactors.mpr
    ⟨hp,(Nat.modEq_iff_dvd' h.le).mp he,(Nat.sub_pos_of_lt h).ne'⟩⟩)

theorem blocked_card (hp : Nat.Prime p) (hne : p ∉ exceptional A) :
    (blocked s X A p).card = A.card := by
  apply card_image_of_injOn
  intro a ha b hb he
  have h := (residue_eq hp).mp he
  rcases lt_trichotomy a b with h'|h'|h'
  · exact (avoids_diff hp hne ha hb h' h).elim
  · exact h'
  · exact (avoids_diff hp hne hb ha h' h.symm).elim

theorem window_reci (hn : 0 < n) :
    1/2 ≤ ∑ p ∈ window (2^n) (2^(n * 1024)), reci p := by
  by_contra! hbad
  have hh := volume_two (w := reci) (fun p _ => reci_nn p) hbad.le
  have hl := mertens_lower (n*1024)
  rw [window_decomp (Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ n*1024 by omega))] at hl
  have hv := zero_le_one.trans (volume_one (E := Nat.primesLE (2^n)) (w := reci)
    (fun p _ => reci_nn p))
  push_cast at hl
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  linarith [mul_le_mul_of_nonneg_left hh hv,mertens_upper hn]

theorem window_load (ha : ∀ a ∈ A, a ≤ 2^m) (hn : 0 < n)
    (hb : 4*A.card^2*m ≤ 2^n) (s X : ℕ) :
    (A.card:ℝ) / 4 ≤ load (blocked s X A) (window (2^n) (2^(n * 1024))) := by
  let P := window (2^n) (2^(n*1024))
  let F := P ∩ exceptional A
  have hf : 4*F.card ≤ 2^n := by
    rw [mul_assoc] at hb
    exact (Nat.mul_le_mul_left _ ((card_le_card inter_subset_right).trans
      (exceptional_card ha))).trans hb
  have hF : (∑ p ∈ F, reci p) ≤ 1/4 := by
    calc
      _ ≤ ∑ _p ∈ F, (1:ℝ)/2^n := by
        apply sum_le_sum
        intro p hp
        apply div_le_div_of_nonneg_left zero_le_one (by positivity)
        exact_mod_cast (mem_window.mp (mem_inter.mp hp).1).2.2.le
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        have hcast : 4*(F.card:ℝ) ≤ 2^n := by exact_mod_cast hf
        field_simp
        linarith
  have hsplit : (∑ p ∈ P \ F, reci p) + ∑ p ∈ F, reci p = ∑ p ∈ P, reci p :=
    sum_sdiff inter_subset_left
  have h₁ : 1/4 ≤ ∑ p ∈ P \ F, reci p := by
    have h₂ : 1/2 ≤ ∑ p ∈ P, reci p := window_reci hn
    linarith
  apply le_trans _ (load_mono (blocked s X A) (sdiff_subset (s := P) (t := F)))
  unfold load
  rw [div_eq_mul_one_div]
  apply (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)).trans
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hp',hp''⟩ := mem_sdiff.mp hp
  have hne : p ∉ exceptional A := fun h => hp'' (mem_inter.mpr ⟨hp',h⟩)
  rw [rate,blocked_card (mem_window.mp hp').2.1 hne,reci,← mul_div_assoc,mul_one]

/-- One quadratic factor for each successive interval of primes. -/
theorem fixed_gain (ha : ∀ a ∈ A, a ≤ 2^m) (hn : 0 < n)
    (hb : 4*A.card^2*m ≤ 2^n) (hd : 4*D ≤ A.card) (hj : n*2^(10*r) ≤ j) (s X : ℕ) :
    Gain (blocked s X A) (Nat.primesLE (2^(n*2^(10*r)))) (2^j) r D := by
  induction r with
  | zero => exact (Gain.empty _ _ _).more (empty_subset _)
  | succ r ih =>
    let d := n*2^(10*r)
    have hn' : 0 < d := by unfold d; positivity
    have he : n*2^(10*(r+1)) = d*1024 := by
      rw [Nat.mul_succ,pow_add,← mul_assoc]
      rfl
    rw [he] at hj ⊢
    let Y := 2^(d*1024)
    let Q := window (2^d) Y
    have hp : Q ⊆ Nat.primesLE (2^j) :=
      (filter_subset _ _).trans (Nat.primesLE_mono (Nat.pow_le_pow_right (by decide) hj))
    have hh : Nat.primesLE Y = Nat.primesLE (2^d) ∪ Q := by
      have hxy : 2^d ≤ Y := Nat.pow_le_pow_right (by decide) (by omega)
      ext p
      simp only [Q,mem_union,mem_window,Nat.mem_primesLE]
      grind
    have hdis : Disjoint (Nat.primesLE (2^d)) Q :=
      disjoint_left.mpr fun _ hp hq => (mem_window.mp hq).2.2.not_ge (Nat.mem_primesLE.mp hp).1
    rw [hh]
    have hle : n ≤ d := Nat.le_mul_of_pos_right _ (by positivity)
    apply (ih (show d ≤ j by omega)).append hdis (fun _ h =>
      valid_blocked _ _ _ (Nat.prime_of_mem_primesLE (hp h))) hp
    apply le_trans _ (window_load ha hn' (hb.trans (Nat.pow_le_pow_right (by decide) hle)) s X)
    exact (le_div_iff₀ (by norm_num)).mpr (by rw [mul_comm]; exact_mod_cast hd)

end CoprimeSums.Upper
