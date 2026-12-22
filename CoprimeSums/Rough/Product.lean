module

public import CoprimeSums.Rough.One
public import CoprimeSums.Rough.Fibers

/-!
# Products of one-shift coefficients

These factorization rules are exact, before imposing a global cutoff
on the total cost.
-/

@[expose] public section

open Finset

namespace CoprimeSums.Rough

abbrev Coeff := ℕ → Finset ℕ → ℝ

def liftWeight (w : ℕ → ℝ) (x : Cell) := w x.2
def charge (x : Cell) := bits x.2

noncomputable def box (F : Coeff) (P U : Finset ℕ) (S : Finset Cell) : ℝ :=
  ∏ a ∈ U, F a (row P a S)

variable {w : ℕ → ℝ} {F : Coeff} {P U D : Finset ℕ} {S T : Finset Cell}

theorem box_union (h : Disjoint U D) (hs : S ⊆ U ×ˢ P) (ht : T ⊆ D ×ˢ P) :
    box F P (U ∪ D) (S ∪ T) = box F P U S * box F P D T := by
  rw [box,prod_union h]
  congr 1
  · exact prod_congr rfl fun a ha => by rw [row_join h ht ha]
  · exact prod_congr rfl fun a ha => by rw [union_comm,row_join h.symm hs ha]

theorem linear_box (w : ℕ → ℝ) (F : Coeff) (P U : Finset ℕ) :
    linear (liftWeight w) (U ×ˢ P) (box F P U) = ∏ a ∈ U, linear w P (F a) := by
  unfold linear
  rw [← factor_rows U P (fun a S => weight w S * F a S)]
  apply sum_congr rfl
  intro S hs
  unfold liftWeight
  rw [weight_rows w (mem_powerset.mp hs),prod_mul_distrib,box]

theorem energy_box (w : ℕ → ℝ) (F : Coeff) (P U : Finset ℕ) :
    energy (liftWeight w) (U ×ˢ P) (box F P U) = ∏ a ∈ U, energy w P (F a) := by
  unfold energy
  rw [← factor_rows U P (fun a S => weight w S * F a S ^ 2)]
  apply sum_congr rfl
  intro S hs
  unfold liftWeight
  rw [weight_rows w (mem_powerset.mp hs),prod_mul_distrib,box,prod_pow]

private theorem one_price (w : ℕ → ℝ) (F : Coeff) (P : Finset ℕ) {a : ℕ} (ha : a ∈ U) :
    ∑ S ∈ (U ×ˢ P).powerset, weight (liftWeight w) S * box F P U S ^ 2 *
      (cost bits (row P a S) : ℝ) =
    price w bits P (F a) * ∏ b ∈ U.erase a, energy w P (F b) := by
  let g := fun b S => weight w S * F b S^2 * (if a = b then (cost bits S : ℝ) else 1)
  have he : (∏ b ∈ U, ∑ T ∈ P.powerset, g b T) =
      price w bits P (F a) * ∏ b ∈ U.erase a, energy w P (F b) := by
    rw [← mul_prod_erase _ _ ha]
    congr 1
    · simp [price,g]
    · exact prod_congr rfl fun b hb => by simp [g,energy,(mem_erase.mp hb).1.symm]
  rw [← he,← factor_rows]
  apply sum_congr rfl
  intro S hs
  unfold g liftWeight box
  rw [weight_rows w (mem_powerset.mp hs),prod_mul_distrib,prod_mul_distrib,
    prod_pow,prod_ite_eq,ite_eq_left ha]

theorem price_box (hw : ∀ p ∈ P, 0 ≤ w p) (r : ℕ → ℝ)
    (h : ∀ a ∈ U, price w bits P (F a) ≤ r a * energy w P (F a)) :
    price (liftWeight w) charge (U ×ˢ P) (box F P U) ≤
      (∑ a ∈ U, r a) * energy (liftWeight w) (U ×ˢ P) (box F P U) := by
  have he : price (liftWeight w) charge (U ×ˢ P) (box F P U) =
      ∑ S ∈ (U ×ˢ P).powerset, ∑ a ∈ U, weight (liftWeight w) S * box F P U S ^ 2 *
        (cost bits (row P a S) : ℝ) := by
    apply sum_congr rfl
    intro S hs
    unfold charge
    rw [cost_rows bits (mem_powerset.mp hs),Nat.cast_sum,mul_sum]
  rw [he,sum_comm,energy_box,sum_mul]
  apply sum_le_sum
  intro a ha
  rw [one_price w F P ha,← mul_prod_erase _ _ ha,← mul_assoc]
  apply mul_le_mul_of_nonneg_right (h a ha)
  exact prod_nonneg fun b _ => sum_nonneg fun S hS =>
    mul_nonneg (weight_nn hw (mem_powerset.mp hS)) (sq_nonneg _)

theorem cost_box (n : ℕ)
    (h : ∀ a ∈ U, ∀ R ∈ P.powerset, F a R ≠ 0 → cost bits R ≤ 48*n)
    (hs : S ⊆ U ×ˢ P) (hf : box F P U S ≠ 0) :
    cost charge S ≤ U.card * (48*n) := by
  unfold charge
  rw [cost_rows bits hs]
  apply le_trans (b := ∑ _a ∈ U, 48*n)
  · refine sum_le_sum fun a ha => h _ ha _ (mem_powerset.mpr (row_sub P a S)) ?_
    exact fun h' => hf (prod_eq_zero ha h')
  · simp

end CoprimeSums.Rough
