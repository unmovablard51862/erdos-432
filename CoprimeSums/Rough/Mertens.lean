module

public import CoprimeSums.Rough.Harmonic

/-!
# A finite product estimate on binary scales

We use only the elementary primorial bound and harmonic sums.
The upper bound counts squarefree products of bounded cost. The lower
bound uses removal of prime multiples and a summable correction.
-/

@[expose] public section

open Finset

namespace CoprimeSums.Rough

def bits (p : ℕ) := Nat.log 2 p + 1

theorem lt_bits (p : ℕ) : p < 2 ^ bits p :=
  Nat.lt_pow_succ_log_self (by decide) _

private theorem shell_cost (k : ℕ) (hk : 1 ≤ k) :
    ∑ p ∈ window (2^k) (2^(k+1)), (bits p : ℝ)*reci p ≤ 12 := by
  let P := window (2^k) (2^(k+1))
  have hs : k * P.card ≤ 4*2^k := by simpa [P] using dyadic_card k (2^k)
  have hh : (k : ℝ) * P.card ≤ 4*2^k := by exact_mod_cast hs
  calc
    _ ≤ ∑ _p ∈ P, 3*(k : ℝ)*(1/2^k) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hle,_,hlt⟩ := mem_window.mp hp
      have hb := Nat.log_mono_right (b := 2) hle
      rw [Nat.log_pow (by decide)] at hb
      apply mul_le_mul _ _ (reci_nn _) (by positivity)
      · exact_mod_cast (show bits p ≤ 3*k by unfold bits; omega)
      · exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hlt.le)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      field_simp
      linarith

theorem total_cost (n : ℕ) :
    ∑ p ∈ Nat.primesLE (2^n), (bits p : ℝ)*reci p ≤ 12*n := by
  induction n with
  | zero =>
    have he : Nat.primesLE 1 = ∅ := by
      ext p
      simp only [Nat.mem_primesLE,notMem_empty,iff_false]
      exact fun h => (h.1.not_gt h.2.one_lt)
    simp [he]
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      have he : Nat.primesLE 2 = {2} := by
        ext p
        rw [Nat.mem_primesLE,mem_singleton]
        exact ⟨fun h => le_antisymm h.1 h.2.two_le,by rintro rfl; exact ⟨le_rfl,Nat.prime_two⟩⟩
      norm_num [he,show bits 2 = 2 by decide,reci]
    let A := Nat.primesLE (2^n)
    let B := window (2^n) (2^(n+1))
    have hd : Disjoint A B := disjoint_left.mpr fun _ hp hp' =>
      (mem_window.mp hp').2.2.not_ge (Nat.mem_primesLE.mp hp).1
    have he : Nat.primesLE (2^(n+1)) = A ∪ B := by
      have hl : (2:ℕ)^n ≤ 2^(n+1) := Nat.pow_le_pow_right (by decide) (by omega)
      ext p
      simp only [A,B,mem_union,Nat.mem_primesLE,mem_window]
      grind
    rw [he,sum_union hd,Nat.cast_succ]
    have h' := shell_cost n (Nat.pos_of_ne_zero h)
    unfold A B
    linarith

private theorem lower_correction (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    (1:ℝ)/4 ≤ ∏ p ∈ P, ((1 - reci p)*(1 + reci p)) := by
  have hsum : ∑ p ∈ P, (reci p)^2 ≤ 3/4 := by
    have hs : ∑ p ∈ P.erase 2, (reci p)^2 ≤ 1/(2:ℝ) := by
      simp only [reci,div_pow,one_pow]
      apply tail (W := 2) (by decide)
      intro p h
      obtain ⟨hne,hp'⟩ := mem_erase.mp h
      exact lt_of_le_of_ne (hp p hp').two_le (Ne.symm hne)
    by_cases h : 2 ∈ P
    · rw [← add_sum_erase P _ h]
      have he : reci 2 = 1/2 := by norm_num [reci]
      rw [he]
      linarith
    · rw [erase_eq_of_notMem h] at hs
      linarith
  suffices h : 1 - ∑ p ∈ P, (reci p)^2 ≤ ∏ p ∈ P, ((1 - reci p)*(1 + reci p)) by linarith
  clear hsum
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hn ih =>
    have hh := hp p (mem_insert_self _ _)
    have h₁ : 0 ≤ reci p := reci_nn _
    have h₂ : reci p ≤ 1 := by
      unfold reci
      exact (div_le_one (by exact_mod_cast hh.pos : (0:ℝ) < p)).mpr (by exact_mod_cast hh.one_le)
    have h₃ : 0 ≤ ∑ p ∈ P, (reci p)^2 := sum_nonneg fun _ _ => sq_nonneg _
    rw [sum_insert hn,prod_insert hn]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (ih fun q hq => hp q (mem_insert_of_mem hq)) (mul_nonneg (sub_nonneg.mpr h₂) (by linarith)))
    nlinarith [mul_nonneg (sq_nonneg (reci p)) h₃]

theorem mertens_lower (n : ℕ) :
    (n : ℝ) ≤ 8 * volume reci (Nat.primesLE (2^n)) := by
  let P := Nat.primesLE (2^n)
  have hl := lower_correction P (fun _ hp => Nat.prime_of_mem_primesLE hp)
  rw [prod_mul_distrib] at hl
  have hp : 0 ≤ harm (2^n) := sum_nonneg fun _ _ => reci_nn _
  have hv := volume_one (E := P) (w := reci) (fun p _ => reci_nn p)
  have hh := sift_all (2^n)
  change harm (2^n) * ∏ p ∈ P, (1 - reci p) ≤ 1 at hh
  change (1:ℝ)/4 ≤ (∏ p ∈ P, (1 - reci p)) * volume reci P at hl
  change (n:ℝ) ≤ 8 * volume reci P
  linarith [mul_le_mul_of_nonneg_left hl hp,
    mul_le_mul_of_nonneg_right hh (zero_le_one.trans hv),(harm_bounds n).1]

private def val (S : Finset ℕ) : ℕ := ∏ p ∈ S, p

private theorem val_factors {S : Finset ℕ} (h : ∀ p ∈ S, Nat.Prime p) :
    0 < val S ∧ (val S).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp [val]
  | @insert p S hn ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun q hq => h _ (mem_insert_of_mem hq))
    have hp := h p (mem_insert_self _ _)
    have he : val (insert p S) = p * val S := prod_insert hn
    rw [he,Nat.primeFactors_mul hp.ne_zero h₁.ne', h₂, hp.primeFactors]
    exact ⟨Nat.mul_pos hp.pos h₁,by simp⟩

private theorem val_le (S : Finset ℕ) : val S ≤ 2 ^ cost bits S := by
  rw [cost,← prod_pow_eq_pow_sum]
  exact prod_le_prod fun p _ => (lt_bits p).le

private theorem cheap_harm (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (d : ℕ) :
    ∑ S ∈ P.powerset.filter (fun S => cost bits S ≤ d), weight reci S ≤ harm (2^d) := by
  let D := P.powerset.filter (fun S => cost bits S ≤ d)
  have hm (S : Finset ℕ) (hs : S ∈ D) := val_factors (S := S)
    (fun p h => hp p (mem_powerset.mp (mem_filter.mp hs).1 h))
  have hi : Set.InjOn val (D : Set (Finset ℕ)) := by
    intro S hs T ht he
    exact (hm S hs).2.symm.trans ((congrArg Nat.primeFactors he).trans (hm T ht).2)
  have hsub : D.image val ⊆ Ioc 0 (2^d) := by
    intro i hi
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hi
    exact mem_Ioc.mpr ⟨(hm S hS).1,(val_le S).trans
      (Nat.pow_le_pow_right (by decide) (mem_filter.mp hS).2)⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := reci) hsub (fun i _ _ => reci_nn i))
  rw [sum_image hi]
  exact le_of_eq (sum_congr rfl fun S _ => by simp [weight,reci,val,prod_inv_distrib])

theorem mertens_upper {n : ℕ} (hn : 0 < n) :
    volume reci (Nat.primesLE (2^n)) ≤ 50*n := by
  let P := Nat.primesLE (2^n)
  have hc := cheap_weight (l := bits) (E := P) (w := reci) (B := 12*n) (by omega)
    (fun p _ => reci_nn p) (by simpa using total_cost n)
  apply hc.trans
  have h := (cheap_harm P (fun _ hp => Nat.prime_of_mem_primesLE hp) (2*(12*n))).trans
    (harm_bounds _).2
  push_cast at h
  have h' : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith

end CoprimeSums.Rough
