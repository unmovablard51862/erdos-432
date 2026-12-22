module

public import CoprimeSums.Rough.Product

/-!
# A dimension-independent total cost

The allowance of a shift with parameters J, m is 1/(J m).
For a whole group it is 1/m.
-/

@[expose] public section

open Finset

namespace CoprimeSums.Rough

noncomputable def allowance (J m : ℕ) := 1 / ((J:ℝ)*m)

structure Plan (w : ℕ → ℝ) (P U : Finset ℕ) (n : ℕ) where
  J : ℕ → ℕ
  m : ℕ → ℕ
  positive : ∀ a ∈ U, 0 < J a ∧ 0 < m a
  budget : ∑ a ∈ U, allowance (J a) (m a) ≤ 2
  tr : ∀ a ∈ U, Trial w bits P n (J a) (m a)

namespace Plan

variable {w : ℕ → ℝ} {P U D : Finset ℕ} {n : ℕ} (B : Plan w P U n)

noncomputable def F : Coeff := fun a => if h : a ∈ U then (B.tr a h).f else fun _ => 0

theorem at_mem {a : ℕ} (h : a ∈ U) : B.F a = (B.tr a h).f := by simp [F,h]

noncomputable def coeff (D : Finset ℕ) := box B.F P D

noncomputable def I (D : Finset ℕ) := energy (liftWeight w) (D ×ˢ P) (B.coeff D)
noncomputable def L (D : Finset ℕ) := linear (liftWeight w) (D ×ˢ P) (B.coeff D)

theorem I_eq (D : Finset ℕ) : B.I D = ∏ a ∈ D, energy w P (B.F a) :=
  energy_box w B.F P D

theorem L_eq (D : Finset ℕ) : B.L D = ∏ a ∈ D, linear w P (B.F a) :=
  linear_box w B.F P D

theorem I_one (hd : D ⊆ U) : 1 ≤ B.I D := by
  rw [B.I_eq]
  exact one_le_prod₀ fun a ha => by rw [B.at_mem (hd ha)]; exact (B.tr _ _).norm

theorem I_split (hd : D ⊆ U) : B.I U = B.I D * B.I (U \ D) := by
  simp only [B.I_eq]
  rw [← prod_union sdiff_disjoint.symm, union_sdiff_of_subset hd]

theorem coeff_nn (hd : D ⊆ U) (S : Finset Cell) : 0 ≤ B.coeff D S := by
  refine prod_nonneg fun a ha => ?_
  rw [B.at_mem (hd ha)]
  exact (B.tr _ _).nn _ (mem_powerset.mpr (row_sub P a S))

theorem coeff_top (hd : D ⊆ U) (S : Finset Cell) : B.coeff D S ≤ 2^D.card := by
  rw [← prod_const]
  apply prod_le_prod₀
  · intro a ha
    rw [B.at_mem (hd ha)]
    exact (B.tr _ _).nn _ (mem_powerset.mpr (row_sub P a S))
  · intro a ha
    rw [B.at_mem (hd ha)]
    exact (B.tr _ _).top _ (mem_powerset.mpr (row_sub P a S))

theorem coeff_cost (hd : D ⊆ U) {S : Finset Cell} (hs : S ⊆ D ×ˢ P) (h : B.coeff D S ≠ 0) :
    cost charge S ≤ D.card * (48*n) := by
  apply cost_box n _ hs h
  intro a ha
  rw [B.at_mem (hd ha)]
  exact (B.tr _ _).cap

theorem L_nn (hw : ∀ p ∈ P, 0 ≤ w p) (hd : D ⊆ U) : 0 ≤ B.L D :=
  sum_nonneg fun S hs => mul_nonneg
    (weight_nn (E := D ×ˢ P) (w := liftWeight w) (fun _ hp => hw _ (mem_product.mp hp).2)
      (mem_powerset.mp hs)) (B.coeff_nn hd S)

theorem price_le (hw : ∀ p ∈ P, 0 ≤ w p) (hd : D ⊆ U) :
    price (liftWeight w) charge (D ×ˢ P) (B.coeff D) ≤ 768*n * B.I D := by
  let r := fun a => 384*(n:ℝ) * allowance (B.J a) (B.m a)
  have hr (a : ℕ) (ha : a ∈ D) :
      price w bits P (B.F a) ≤ r a * energy w P (B.F a) := by
    obtain ⟨hj,hm⟩ := B.positive a (hd ha)
    rw [B.at_mem (hd ha)]
    have h := (B.tr a (hd ha)).avg
    unfold r allowance
    rw [← mul_div_assoc,mul_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    exact h
  apply (price_box hw r hr).trans
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (B.I_one hd))
  unfold r
  rw [← mul_sum]
  have h := (sum_le_sum_of_subset_of_nonneg hd
    (fun a _ _ => by unfold allowance; positivity : ∀ a ∈ U, a ∉ D →
      0 ≤ allowance (B.J a) (B.m a))).trans B.budget
  nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]

theorem rates {J : ℕ} (hw : ∀ p ∈ P, 0 ≤ w p) (hd : D ⊆ U)
    (he : ∀ a ∈ D, B.J a = J) :
    (volume w P)^D.card * B.I D ≤ (102400 * (J:ℝ))^D.card * B.L D^2 ∧
    (J:ℝ)^D.card * B.L D^2 ≤ (volume w P)^D.card * B.I D := by
  have hv := volume_one hw
  have hi (a : ℕ) (ha : a ∈ D) : 1 ≤ energy w P (B.F a) := by
    rw [B.at_mem (hd ha)]
    exact (B.tr _ _).norm
  have hl (a : ℕ) (ha : a ∈ D) :
      volume w P * energy w P (B.F a) ≤ 102400*(J:ℝ) * linear w P (B.F a)^2 := by
    rw [B.at_mem (hd ha),← he a ha]
    exact (B.tr _ _).lower
  have hu (a : ℕ) (ha : a ∈ D) :
      (J:ℝ) * linear w P (B.F a)^2 ≤ volume w P * energy w P (B.F a) := by
    rw [B.at_mem (hd ha),← he a ha]
    exact (B.tr _ _).upper
  have h₁ := prod_le_prod₀ (fun a ha => mul_nonneg (zero_le_one.trans hv)
    (zero_le_one.trans (hi a ha))) hl
  have h₂ := prod_le_prod₀ (fun a _ => mul_nonneg (Nat.cast_nonneg J)
    (sq_nonneg (linear w P (B.F a)))) hu
  simp only [prod_mul_distrib,prod_const,prod_pow] at h₁ h₂
  rw [B.I_eq,B.L_eq,mul_pow]
  exact ⟨h₁,h₂⟩

end Plan
end CoprimeSums.Rough
