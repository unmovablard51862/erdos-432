module

public import CoprimeSums.Rough.Transfer
public import CoprimeSums.Rough.Test

/-!
# Summing the transfer errors

Only subsets of total cost at most d are needed. The bound for their
number is exponential in d with absolute constants, even when the set
of shifts is arbitrarily large.
-/

@[expose] public section

open Finset CoprimeSums.Brun

namespace CoprimeSums.Rough

variable {U P : Finset ℕ} {F : Finset Cell → ℝ} {d : ℕ} {S T Q : Finset Cell}

theorem kraft (h : Valid U P) :
    ∑ x ∈ U ×ˢ P, (4:ℝ)⁻¹ ^ charge x ≤ 1/2 := by
  let W := 8*(2*U.card+1)
  have hp (p : ℕ) (hp : p ∈ P) : (4:ℝ)⁻¹ ^ bits p ≤ 1/(p:ℝ)^2 := by
    have h₂ : (p:ℝ) ≤ 2 ^ bits p := by exact_mod_cast (lt_bits p).le
    have h₃ : 0 < (p:ℝ) := by exact_mod_cast (h.prime _ hp).pos
    rw [inv_pow,← one_div,show (4:ℝ) = 2^2 by norm_num,← pow_mul,mul_comm, pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h₃.le h₂ _)
  have hh := (sum_le_sum hp).trans (tail (by omega) h.large)
  rw [sum_product]
  change ∑ _a ∈ U, ∑ p ∈ P, (4:ℝ)⁻¹ ^ bits p ≤ _
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg U.card)).trans
  have hW : 0 < (W:ℝ) := by unfold W; positivity
  field_simp
  exact_mod_cast (show U.card * 2 ≤ W by unfold W; omega)

def support (U P : Finset ℕ) (d : ℕ) := (U ×ˢ P).powerset.filter fun S => cost charge S ≤ d

structure Controlled (U P : Finset ℕ) (d : ℕ) (F : Finset Cell → ℝ) : Prop where
  bound : ∀ S ∈ (U ×ˢ P).powerset, |F S| ≤ 2^d
  short : ∀ S ∈ (U ×ˢ P).powerset, F S ≠ 0 → cost charge S ≤ d

theorem support_size (h : Valid U P) (d : ℕ) : ((support U P d).card:ℝ) ≤ 2^(2*d+1) := by
  apply (support_bound charge (kraft h) d).trans
  rw [pow_succ,pow_mul,show (2:ℝ)^2 = 4 by norm_num,mul_comm]

theorem Controlled.pointwise (hc : Controlled U P d F) (h : Valid U P) (Y : Finset Cell) :
    |poly (odds U) (U ×ˢ P) F Y| ≤ 2^(3*d+1) := by
  have he : poly (odds U) (U ×ˢ P) F Y = ∑ S ∈ support U P d, F S * basis (odds U) S Y := by
    symm
    refine sum_subset (filter_subset _ _) fun S hs hn => ?_
    rw [show F S = 0 from by_contra fun h' => hn (mem_filter.mpr ⟨hs,hc.short S hs h'⟩),zero_mul]
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _S ∈ support U P d, (2:ℝ)^d)
  · refine sum_le_sum fun S hs => ?_
    have hx := (mem_filter.mp hs).1
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (basis_le h.bounds (mem_powerset.mp hx) Y)).trans
      (hc.bound S hx)
  · rw [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right (support_size h _) (by positivity : (0:ℝ) ≤ 2^d)).trans
    rw [← pow_add,show 2*d+1+d = 3*d+1 by omega]

private theorem expand_on (hc : Controlled U P d F) (μ : Finset Cell → ℝ) (Q : Finset Cell) :
    meanSq μ (odds U) (U ×ˢ P) F Q =
      ∑ S ∈ support U P d, ∑ T ∈ support U P d, F S * F T *
        ∑ Y ∈ (U ×ˢ P).powerset, μ Y * monomial (odds U) S T Q Y := by
  let E := (U ×ˢ P).powerset
  let g := fun S T => F S * F T * ∑ Y ∈ E, μ Y * monomial (odds U) S T Q Y
  have hs : support U P d ⊆ E := filter_subset _ _
  have hz (S : Finset Cell) (hS : S ∈ E) (h' : S ∉ support U P d) : F S = 0 :=
    by_contra fun h => h' (mem_filter.mpr ⟨hS,hc.short S hS h⟩)
  rw [expand]
  symm
  calc
    _ = ∑ S ∈ support U P d, ∑ T ∈ E, g S T := by
      exact sum_congr rfl fun S _ => sum_subset hs fun T ht hn => by simp [hz _ ht hn]
    _ = _ := sum_subset hs fun S ht hn => by simp [g,hz _ ht hn]

theorem Controlled.accurate (hc : Controlled U P d F) (h : Valid U P)
    (hb : ∀ p ∈ P, bits p ≤ d)
    (m N M r : ℕ) (hm : 0 < M) (hp : ∀ p ∈ P, ¬p ∣ M) :
    Accurate (sample U P (slice m N M r)) (odds U) (U ×ˢ P) F
      ((N:ℝ)/M) (2^(9*d+2)) := by
  intro Q hq hq'
  have hqc : cost charge Q ≤ d := by
    calc
      _ ≤ ∑ _x ∈ Q, d := sum_le_sum fun x hx => hb _ (mem_product.mp (hq hx)).2
      _ = Q.card*d := by simp
      _ ≤ _ := by simpa using Nat.mul_le_mul_right d hq'
  rw [expand_on hc,expand_on hc]
  simp_rw [mul_sum (a := (N:ℝ)/M),← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _S ∈ support U P d, ∑ _T ∈ support U P d, (2:ℝ)^(5*d))
  · apply sum_le_sum
    intro S hs
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro T ht
    obtain ⟨hs,hs'⟩ := mem_filter.mp hs
    obtain ⟨ht,ht'⟩ := mem_filter.mp ht
    have hh := transfer h (mem_powerset.mp hs) (mem_powerset.mp ht) hq m N M r hm hp
    rw [mul_left_comm ((N:ℝ)/M),← mul_sub,abs_mul,abs_mul]
    apply (mul_le_mul (mul_le_mul (hc.bound S hs) (hc.bound T ht) (abs_nonneg _) (by positivity))
      hh (abs_nonneg _) (by positivity)).trans
    rw [← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,← mul_assoc,← sq]
    have hv := support_size h d
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hv 2)
      (by positivity : (0:ℝ) ≤ 2^(5*d))).trans
    rw [← pow_mul,← pow_add,show (2*d+1)*2+5*d = 9*d+2 by omega]

end CoprimeSums.Rough
