module

public import CoprimeSums.Brun.Scheme

/-!
# A quadratic bound for a small group of primes

If Z counts the forbidden primes encountered by one integer, use the upper
weight (1-Z)^2 and error Z(Z-1). The latter only involves distinct primes.
For a singleton the error vanishes, even if most residues are forbidden.
-/

@[expose] public section

open Finset

namespace CoprimeSums.Brun

noncomputable def rate (R : ℕ → Finset ℕ) (p : ℕ) : ℝ := (R p).card / (p : ℝ)

noncomputable def load (R : ℕ → Finset ℕ) (P : Finset ℕ) : ℝ := ∑ p ∈ P, rate R p

theorem rate_nonneg (R : ℕ → Finset ℕ) (p : ℕ) : 0 ≤ rate R p := by unfold rate; positivity

theorem load_nonneg (R : ℕ → Finset ℕ) (P : Finset ℕ) : 0 ≤ load R P :=
  sum_nonneg fun _ _ => rate_nonneg R _

theorem load_mono (R : ℕ → Finset ℕ) : Monotone (load R) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg h fun p _ _ => rate_nonneg R p

variable {R : ℕ → Finset ℕ} {P : Finset ℕ} {r n : ℕ}

private noncomputable def bad (R : ℕ → Finset ℕ) (p b : ℕ) : ℝ :=
  if b % p ∈ R p then 1 else 0

private theorem bad_nonneg (R : ℕ → Finset ℕ) (p b : ℕ) : 0 ≤ bad R p b := by
  unfold bad
  split <;> norm_num

private theorem bad_op (hv : Valid R P r) {p : ℕ} (hp : p ∈ P) :
    Op {p} (bad R p) (rate R p) r := by
  let f (a b : ℕ) : ℝ := if b ≡ a [MOD p] then 1 else 0
  have h : bad R p = fun b => ∑ a ∈ R p, f a b := by
    funext b
    have he : (∑ a ∈ R p, f a b) = ∑ a ∈ R p, if b%p = a then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro a ha
      simp only [f,Nat.ModEq,Nat.mod_eq_of_lt (hv.residues p hp _ ha)]
    rw [he,sum_ite_eq]
    rfl
  have ho := Op.sum (R p) f (fun _ => 1 / (p : ℝ)) (fun _ => 1)
    (P := {p}) (fun a _ => Op.residue (hv.prime p hp) a)
  simp only [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one] at ho
  rw [h]
  exact ho.weaken Subset.rfl (Nat.cast_le.mpr (hv.bound p hp))

private noncomputable def pairs (P : Finset ℕ) (z : ℕ → ℝ) :=
  ∑ p ∈ P, ∑ q ∈ P.erase p, z p * z q

private theorem pairs_nonneg {z : ℕ → ℝ} (hz : ∀ p, 0 ≤ z p) (P : Finset ℕ) :
    0 ≤ pairs P z :=
  sum_nonneg fun p _ => sum_nonneg fun q _ => mul_nonneg (hz p) (hz q)

private theorem pairs_le {z : ℕ → ℝ} (hz : ∀ p, 0 ≤ z p) (P : Finset ℕ) :
    pairs P z ≤ (∑ p ∈ P, z p)^2 := by
  rw [sq,sum_mul_sum]
  exact sum_le_sum fun p _ => sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
    fun q _ _ => mul_nonneg (hz p) (hz q)

private theorem pairs_id {z : ℕ → ℝ} (hz : ∀ p, z p * z p = z p) (P : Finset ℕ) :
    pairs P z = (∑ p ∈ P, z p)^2 - ∑ p ∈ P, z p := by
  rw [sq,sum_mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_erase_eq_sub hp,hz p]

private theorem pairs_op (hv : Valid R P r) :
    Op P (fun b => pairs P (fun p => bad R p b)) (pairs P (rate R))
      (((P.card : ℝ) * r)^2) := by
  let d := (r : ℝ) * r
  let f (p q b : ℕ) := bad R p b * bad R q b
  have h (p : ℕ) (hp : p ∈ P) (q : ℕ) (hq : q ∈ P.erase p) :
      Op P (f p q) (rate R p * rate R q) d := by
    obtain ⟨hne,hq'⟩ := mem_erase.mp hq
    have hd : Disjoint ({p} : Finset ℕ) {q} := by simp [hne.symm]
    exact ((bad_op hv hp).mul (bad_op hv hq') hd).weaken
      (union_subset (singleton_subset_iff.mpr hp) (singleton_subset_iff.mpr hq')) le_rfl
  have ho (p : ℕ) (hp : p ∈ P) :=
    Op.sum (P.erase p) (f p) (fun q => rate R p * rate R q) (fun _ => d) (h p hp)
  have hh := Op.sum P (fun p b => ∑ q ∈ P.erase p, f p q b)
    (fun p => ∑ q ∈ P.erase p, rate R p * rate R q)
    (fun p => ∑ _ ∈ P.erase p, d) ho
  refine hh.weaken Subset.rfl ?_
  calc
    _ ≤ ∑ _ ∈ P, ∑ _ ∈ P, d := sum_le_sum fun p _ =>
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by unfold d; positivity)
    _ = _ := by simp only [sum_const,nsmul_eq_mul,d]; ring

private theorem singleton_rate (hv : Valid R P r) {p : ℕ} (hp : p ∈ P) :
    1 ≤ (1 - rate R p) * ((r : ℝ)+1) := by
  have h1 : ((R p).card : ℝ) ≤ r := Nat.cast_le.mpr (hv.bound _ hp)
  have h2 : ((R p).card : ℝ) + 1 ≤ p := by exact_mod_cast (hv.proper _ hp)
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr (hv.prime _ hp).pos
  have h3 : ((R p).card : ℝ) / p ≤ 1 := (div_le_one hp').mpr (by linarith)
  unfold rate
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add_left h1 1) (sub_nonneg.mpr h3))
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (R p).card : 0 ≤ ((R p).card : ℝ))]

private theorem cost_bound (hP : P.card ≤ 2^n) (hr : r ≤ 2^n) :
    1 + (P.card : ℝ)*r + ((P.card : ℝ)*r)^2 ≤ (2 : ℝ)^(4*n+2) := by
  have h1 : (P.card : ℝ)*r ≤ (2 : ℝ)^n * 2^n := by
    exact_mod_cast Nat.mul_le_mul hP hr
  have h2 : (1 : ℝ) ≤ (2 : ℝ)^n * 2^n := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  have he : (2 : ℝ)^(4*n+2) = ((2 : ℝ)^n * 2^n)^2 * 4 := by
    rw [pow_add,mul_comm 4 n,pow_mul]; ring
  rw [he]
  nlinarith [pow_le_pow_left₀ (by positivity) h1 2,one_le_pow₀ h2 (n := 2)]

theorem group_scheme {η : ℝ} (hv : Valid R P r) (hP : P.card ≤ 2^n) (hr : r ≤ 2^n)
    (hη : 0 ≤ η) (hhalf : η ≤ 1/2) (hsmall : load R P ≤ η ∨ P.card ≤ 1) :
    Scheme R P (2 * η * load R P) (4*n+2) := by
  let Z (b : ℕ) := ∑ p ∈ P, bad R p b
  let E (b : ℕ) := pairs P (fun p => bad R p b)
  let U (b : ℕ) := 1 - Z b + E b
  let e := pairs P (rate R)
  let u := 1 - load R P + e
  have hz : Op P Z (load R P) ((P.card : ℝ)*r) := by
    have h := Op.sum P (bad R) (rate R) (fun _ => (r : ℝ))
      (fun p hp => (bad_op hv hp).weaken (singleton_subset_iff.mpr hp) le_rfl)
    rw [sum_const,nsmul_eq_mul] at h
    exact h
  have he : Op P E e (((P.card : ℝ)*r)^2) := pairs_op hv
  have hc := cost_bound hP hr
  have he0 : 0 ≤ e := pairs_nonneg (rate_nonneg R) _
  have hs := load_nonneg R P
  have h2 : 2 ≤ (2 : ℝ)^(4*n+2) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ 4*n+2 by omega)
  have main : 0 ≤ u ∧ 1 ≤ u * 2^(4*n+2) ∧ e ≤ (2 * η * load R P)*u := by
    rcases hsmall with hl | hl
    · have hu : 1/2 ≤ u := by unfold u; linarith
      have he' : e ≤ load R P ^ 2 := pairs_le (rate_nonneg R) _
      refine ⟨by linarith,?_,?_⟩
      · nlinarith
      · apply he'.trans
        have ht := mul_le_mul_of_nonneg_left hl hs
        have hv := mul_le_mul_of_nonneg_left hu (mul_nonneg hη hs)
        linarith
    · have hz' : e = 0 := by
        refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_
        exact ((mem_erase.mp hq).1 (card_le_one_iff.mp hl (mem_erase.mp hq).2 hp)).elim
      have hh : 1 ≤ u * ((r : ℝ)+1) := by
        rcases (Nat.eq_zero_or_pos P.card) with h0 | hpos
        · have hem := card_eq_zero.mp h0
          simp [u,hz',hem,load]
        · obtain ⟨p,hp⟩ := card_eq_one.mp (by omega : P.card = 1)
          have hx := singleton_rate hv (p := p) (hp.symm ▸ mem_singleton_self _)
          simpa only [u,hz',hp,load,sum_singleton,add_zero] using hx
      have hu : 0 ≤ u := by
        by_contra! hneg
        have := mul_neg_of_neg_of_pos hneg (show 0 < (r : ℝ)+1 by positivity)
        linarith
      have hr' : (r : ℝ)+1 ≤ 2^(4*n+2) := by
        have hle : r + 1 ≤ (2 : ℕ)^(4*n+2) := by
          have h1 : r < 2^(n+1) := by rw [pow_succ]; have : 0 < (2:ℕ)^n := by positivity
                                      omega
          exact h1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
        exact_mod_cast hle
      exact ⟨hu,hh.trans (mul_le_mul_of_nonneg_left hr' hu),hz'.le.trans (by positivity)⟩
  have heq (b : ℕ) : E b = Z b^2 - Z b := by
    apply pairs_id
    intro p
    unfold bad
    split <;> norm_num
  refine ⟨U,E,u,e,(((Op.one P).sub hz).add he).weaken Subset.rfl hc,
    he.weaken Subset.rfl (le_trans (le_add_of_nonneg_left (by positivity)) hc),
    main.1,main.2.1,main.2.2,?_,?_,?_,?_⟩
  · intro b
    unfold U
    rw [heq]
    nlinarith [sq_nonneg (1-Z b)]
  · exact fun b => pairs_nonneg (fun p => bad_nonneg R p b) P
  · intro b h
    have h0 : Z b = 0 := sum_eq_zero fun p hp => ite_eq_right (h p hp)
    simp [U,heq,h0]
  · intro b h
    unfold Survives at h
    push Not at h
    obtain ⟨p,hp,hbad⟩ := h
    have h1 : 1 ≤ Z b := by
      have hle := single_le_sum (f := fun p => bad R p b) (fun q _ => bad_nonneg R q b) hp
      exact (show (1 : ℝ) = bad R p b by simp [bad,hbad]).le.trans hle
    unfold U
    linarith

end CoprimeSums.Brun
