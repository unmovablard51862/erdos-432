module

public import CoprimeSums.Rough.Plan

/-!
# Truncation and evaluation on a set of successful shifts

We keep only terms of total cost at most 4096 n. If one or two
shifts are successful, their terms have total cost at most 96 n.
Consequently the terms of the other shifts of cost at most 2048 n
survive the truncation even after evaluation.
-/

@[expose] public section

open Finset

namespace CoprimeSums.Rough

variable {α : Type*} {E : Finset α} {l : α → ℕ} {v : α → ℝ} {f : Finset α → ℝ}

noncomputable def clip (l : α → ℕ) (d : ℕ) (f : Finset α → ℝ) (S : Finset α) :=
  if cost l S ≤ d then f S else 0

theorem clip_energy {d : ℕ} (hd : 0 < d) (hv : ∀ e ∈ E, 0 ≤ v e)
    (hc : 2 * price v l E f ≤ d * energy v E f) :
    energy v E f ≤ 2 * energy v E (clip l d f) := by
  have h : (d:ℝ) * energy v E f ≤ (d:ℝ) * energy v E (clip l d f) + price v l E f := by
    unfold energy price
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro S hS
    have hp := mul_nonneg (weight_nn hv (mem_powerset.mp hS)) (sq_nonneg (f S))
    unfold clip
    split
    · exact le_add_of_nonneg_right (mul_nonneg hp (Nat.cast_nonneg _))
    · rename_i hh
      simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_add]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast le_of_not_ge hh) hp
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hd : (0:ℝ) < d)
  linarith

noncomputable def projected [DecidableEq α] (v : α → ℝ) (E : Finset α)
    (f : Finset α → ℝ) (S : Finset α) :=
  ∑ T ∈ E.powerset, weight v T * f (S ∪ T)

namespace Plan

variable {w : ℕ → ℝ} {P U D : Finset ℕ} {n : ℕ} (B : Plan w P U n)

noncomputable def cut := clip charge (4096*n) (B.coeff U)

noncomputable def proj (D : Finset ℕ) :=
  projected (liftWeight w) (D ×ˢ P) B.cut

noncomputable def norm := energy (liftWeight w) (U ×ˢ P) B.cut
noncomputable def partialNorm (D : Finset ℕ) :=
  energy (liftWeight w) ((U \ D) ×ˢ P) (B.proj D)

theorem clip_le (hw : ∀ p ∈ P, 0 ≤ w p) (hn : 0 < n) (hd : D ⊆ U)
    {d : ℕ} (hk : 2048*n ≤ d) :
    B.I D ≤ 2 * energy (liftWeight w) (D ×ˢ P) (clip charge d (B.coeff D)) := by
  apply clip_energy (v := liftWeight w) (by omega) (fun _ h => hw _ (mem_product.mp h).2)
  have hp := B.price_le hw hd
  have h : 2048*(n:ℝ) ≤ d := by exact_mod_cast hk
  have hI := B.I_one hd
  change _ ≤ (d:ℝ) * B.I D
  nlinarith [mul_le_mul_of_nonneg_right h (zero_le_one.trans hI)]

theorem norm_bounds (hw : ∀ p ∈ P, 0 ≤ w p) (hn : 0 < n) :
    B.I U ≤ 2*B.norm ∧ B.norm ≤ B.I U := by
  refine ⟨B.clip_le hw hn Subset.rfl (by omega),?_⟩
  apply sum_le_sum
  intro S hS
  unfold cut clip
  apply mul_le_mul_of_nonneg_left _ (weight_nn (fun _ hp => hw _ (mem_product.mp hp).2)
    (mem_powerset.mp hS))
  split
  · exact le_rfl
  · simpa using sq_nonneg (B.coeff U S)

private theorem cut_split (hd : D ⊆ U) {S T : Finset Cell} (hs : S ⊆ (U \ D) ×ˢ P)
    (ht : T ⊆ D ×ˢ P) : B.coeff U (S ∪ T) = B.coeff (U \ D) S * B.coeff D T := by
  have he := box_union (F := B.F) sdiff_disjoint hs ht
  rw [sdiff_union_of_subset hd] at he
  exact he

theorem proj_bounds (hw : ∀ p ∈ P, 0 ≤ w p) (hd : D ⊆ U) (hc : D.card ≤ 2)
    {S : Finset Cell} (hs : S ⊆ (U \ D) ×ˢ P) :
    clip charge (2048*n) (B.coeff (U \ D)) S * B.L D ≤ B.proj D S ∧
    B.proj D S ≤ B.coeff (U \ D) S * B.L D := by
  unfold proj projected L linear
  rw [mul_sum,mul_sum]
  have hp (T : Finset Cell) (ht : T ∈ (D ×ˢ P).powerset) :
      0 ≤ weight (liftWeight w) T :=
    weight_nn (fun _ h => hw _ (mem_product.mp h).2) (mem_powerset.mp ht)
  constructor
  · apply sum_le_sum
    intro T ht
    have ht' := mem_powerset.mp ht
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (hp _ ht)
    have hh : 0 ≤ B.cut (S ∪ T) := by
      unfold cut clip
      split
      · exact B.coeff_nn Subset.rfl _
      · exact le_rfl
    by_cases h : B.coeff D T = 0
    · rwa [h,mul_zero]
    unfold clip
    split
    · rename_i h'
      have hdis : Disjoint S T := (disjoint_product.mpr (Or.inl sdiff_disjoint)).mono hs ht'
      have hcost := (B.coeff_cost hd ht' h).trans (Nat.mul_le_mul_right _ hc)
      rw [cut,clip,cost_union _ hdis,ite_eq_left (by omega),B.cut_split hd hs ht']
    · rwa [zero_mul]
  · apply sum_le_sum
    intro T ht
    rw [mul_left_comm (B.coeff _ S),← B.cut_split hd hs (mem_powerset.mp ht)]
    apply mul_le_mul_of_nonneg_left _ (hp _ ht)
    unfold cut clip
    split
    · exact le_rfl
    · exact B.coeff_nn Subset.rfl _

theorem partial_bounds (hw : ∀ p ∈ P, 0 ≤ w p) (hn : 0 < n)
    (hd : D ⊆ U) (hc : D.card ≤ 2) :
    B.I (U \ D) * B.L D ^ 2 ≤ 2 * B.partialNorm D ∧
    B.partialNorm D ≤ B.I (U \ D) * B.L D ^ 2 := by
  have he : ∀ S, 0 ≤ clip charge (2048*n) (B.coeff (U \ D)) S := by
    intro S
    unfold clip
    split
    · exact B.coeff_nn sdiff_subset _
    · exact le_rfl
  have hp (S : Finset Cell) (hs : S ∈ ((U \ D) ×ˢ P).powerset) :
      0 ≤ weight (liftWeight w) S :=
    weight_nn (fun _ h => hw _ (mem_product.mp h).2) (mem_powerset.mp hs)
  constructor
  · apply (mul_le_mul_of_nonneg_right (B.clip_le hw hn (sdiff_subset (t := D)) le_rfl)
      (sq_nonneg (B.L D))).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    unfold partialNorm energy
    rw [sum_mul]
    apply sum_le_sum
    intro S hs
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (he S) (B.L_nn hw hd))
      (B.proj_bounds hw hd hc (mem_powerset.mp hs)).1 _) (hp S hs)
  · unfold partialNorm I energy
    rw [sum_mul]
    apply sum_le_sum
    intro S hs
    obtain ⟨h₁,h₂⟩ := B.proj_bounds hw hd hc (mem_powerset.mp hs)
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      ((mul_nonneg (he S) (B.L_nn hw hd)).trans h₁) h₂ _) (hp S hs)

end Plan
end CoprimeSums.Rough
