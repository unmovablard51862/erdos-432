module

public import CoprimeSums.Divisors
public import CoprimeSums.Tests

/-!
# Finite weighted estimates for the grouped sieve

The analytic input will concern the probabilities of a single prime and
a pair of primes within a group, together with a pointwise upper bound on
the normalized weights. The deductions of both estimates in UniformSieve
are finite.
-/

@[expose] public section

open Finset Filter
open scoped Classical

namespace CoprimeSums

/-- A finite weighted sum over Y. -/
noncomputable def mass {α : Type*} (Y : Finset α) (w : α → ℝ) (E : Set α) : ℝ :=
  ∑ b ∈ Y, if b ∈ E then w b else 0

variable {Y H : Finset ℕ} {w : ℕ → ℝ}

/-- Convert a normalized weight function into a law. -/
noncomputable def asLaw (hw : ∀ b ∈ Y, 0 ≤ w b) (hone : ∑ b ∈ Y, w b = 1) : Law where
  mass := mass Y w
  zero := by simp [mass]
  one := by simpa [mass] using hone
  mono := by
    intro s t h
    refine sum_le_sum fun b hb => ?_
    by_cases hs : b ∈ s
    · simp [hs,h hs]
    · simp only [ite_eq_right hs]
      split
      · exact hw b hb
      · exact le_rfl
  add := by
    intro E D
    unfold mass
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    by_cases he : b ∈ E <;> by_cases hd : b ∈ D <;> simp [he,hd]

theorem mass_sq_le (s Y : Finset ℕ) (w : ℕ → ℝ) :
    mass Y w (joint s) ^ 2 ≤
      ((passing s Y).card : ℝ) * (∑ b ∈ Y, (w b)^2) := by
  have he : mass Y w (joint s) = ∑ b ∈ passing s Y, w b := by
    rw [mass, ← sum_filter]
    congr 1
    ext b
    simp
  rw [he]
  have h := sum_mul_sq_le_sq_mul_sq (passing s Y) (fun _ => (1 : ℝ)) w
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
    (Nat.cast_nonneg _))

section
variable {α : Type*} {Y : Finset α} {w : α → ℝ} (event : ℕ → Set α)

/-- The number of successful shifts in H. -/
noncomputable def score (H : Finset ℕ) (b : α) : ℝ :=
  ∑ a ∈ H, if b ∈ event a then (1 : ℝ) else 0

private theorem first_eq (H : Finset ℕ) (Y : Finset α) (w : α → ℝ) :
    (∑ b ∈ Y, w b * score event H b) = ∑ a ∈ H, mass Y w (event a) := by
  simp only [score,mass,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]

private theorem second_eq (H : Finset ℕ) (Y : Finset α) (w : α → ℝ) :
    (∑ b ∈ Y, w b * score event H b ^ 2) =
      ∑ a ∈ H, ∑ d ∈ H, mass Y w (event a ∩ event d) := by
  unfold mass
  have h (b : α) : w b * score event H b ^ 2 =
      ∑ a ∈ H, ∑ d ∈ H, if b ∈ event a ∩ event d then w b else 0 := by
    rw [score,sq,sum_mul_sum,mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun d _ => ?_
    by_cases ha : b ∈ event a <;> by_cases hd : b ∈ event d <;> simp [ha,hd]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => sum_congr rfl fun b _ => ?_
  split_ifs <;> rfl

/-- Soft inclusion-exclusion with a parameter u. The diagonal
contribution is kept separate from the pairs of distinct shifts. -/
private theorem hit_ineq (H : Finset ℕ) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hw : ∀ b ∈ Y, 0 ≤ w b) :
    u * (∑ b ∈ Y, w b * score event H b) ≤ mass Y w ((⋃ a ∈ H, event a)) +
      u^2 * ((∑ b ∈ Y, w b * score event H b^2) - ∑ b ∈ Y, w b * score event H b) := by
  rw [mass, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun b hb => ?_
  by_cases hh : b ∈ (⋃ a ∈ H, event a)
  · rw [ite_eq_left hh]
    have hz : 0 ≤ score event H b := sum_nonneg fun _ _ => by split <;> norm_num
    have h1 : u * score event H b ≤ 1 + u^2 * (score event H b^2 - score event H b) := by
      have h2 := mul_nonneg (mul_nonneg hu (sub_nonneg.mpr hu')) hz
      nlinarith [sq_nonneg (1 - u * score event H b)]
    have h3 := mul_le_mul_of_nonneg_left h1 (hw b hb)
    linarith
  · have hz : score event H b = 0 := by
      refine sum_eq_zero fun a ha => ite_eq_right ?_
      exact fun hp => hh (Set.mem_iUnion₂.mpr ⟨a,ha,hp⟩)
    simp [hh,hz]

theorem first_lower {c : ℝ} (hh : H.Nonempty)
    (h : ∀ a ∈ H, c ≤ H.card * mass Y w (event a)) :
    c ≤ ∑ b ∈ Y, w b * score event H b := by
  rw [first_eq]
  have hp : 0 < (H.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hh)
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sum]
  simpa only [sum_const,nsmul_eq_mul] using
    (sum_le_sum (s := H) (f := fun _ => c)
    (g := fun a => H.card * mass Y w (event a)) h)

theorem second_upper {C : ℝ} (hc : 0 ≤ C) (hh : H.Nonempty)
    (h : ∀ a ∈ H, ∀ d ∈ H, a ≠ d →
      (H.card : ℝ)^2 * mass Y w (event a ∩ event d) ≤ C) :
    (∑ b ∈ Y, w b * score event H b^2) - (∑ b ∈ Y, w b * score event H b) ≤ C := by
  rw [second_eq,first_eq,← sum_sub_distrib]
  have hp : 0 < (H.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hh)
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  rw [mul_sum]
  calc
    _ ≤ ∑ _ ∈ H, ∑ _ ∈ H, C := by
      refine sum_le_sum fun a ha => ?_
      let P (d : ℕ) := mass Y w (event a ∩ event d)
      have ha' : P a = mass Y w (event a) := by simp [P]
      rw [← ha', ← sum_erase_eq_sub ha, mul_sum]
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (erase_subset a H) (fun _ _ _ => hc))
      refine sum_le_sum fun d hd => ?_
      exact h a ha d (mem_erase.mp hd).2 (mem_erase.mp hd).1.symm
    _ = _ := by rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,sq,mul_assoc]

/-- A positive lower bound on the first moment and a bounded second
factorial moment give a uniform chance of at least one success. -/
theorem mass_union {c C u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hc : 0 ≤ C) (hh : H.Nonempty) (hw : ∀ b ∈ Y, 0 ≤ w b)
    (h1 : ∀ a ∈ H, c ≤ H.card * mass Y w (event a))
    (h2 : ∀ a ∈ H, ∀ d ∈ H, a ≠ d →
      (H.card : ℝ)^2 * mass Y w (event a ∩ event d) ≤ C) :
    u*c - u^2*C ≤ mass Y w ((⋃ a ∈ H, event a)) := by
  have hl := (mul_le_mul_of_nonneg_left (first_lower event hh h1) hu).trans (hit_ineq event H hu hu' hw)
  have hr := mul_le_mul_of_nonneg_left (second_upper event hc hh h2) (sq_nonneg u)
  linarith

end
end CoprimeSums
