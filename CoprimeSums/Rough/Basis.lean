module

public import CoprimeSums.Rough.Subset

/-!
# Independent flags and their orthogonal functions

For odds w the probability of a bad flag is w/(1+w). The two values
of the centered function are -1 on a bad flag and w otherwise. Its
mean square is w. Products give an orthogonal family indexed by subsets.
-/

@[expose] public section

open Finset

namespace CoprimeSums.Rough

variable {α : Type*}

noncomputable def ideal (w : α → ℝ) (E Y : Finset α) := weight w Y / volume w E

variable {w : α → ℝ} {E S T Y : Finset α} {e : α}

theorem ideal_nn (hw : ∀ a ∈ E, 0 ≤ w a) (hy : Y ⊆ E) :
    0 ≤ ideal w E Y := div_nonneg (weight_nn hw hy) (zero_le_one.trans (volume_one hw))

theorem ideal_total (hw : ∀ a ∈ E, 0 ≤ w a) :
    ∑ Y ∈ E.powerset, ideal w E Y = 1 := by
  unfold ideal
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv,← volume_eq,div_self]
  exact (zero_lt_one.trans_le (volume_one hw)).ne'

variable [DecidableEq α]

noncomputable def basis (w : α → ℝ) (S Y : Finset α) :=
  ∏ e ∈ S, if e ∈ Y then (-1:ℝ) else w e

noncomputable def pin (Q Y : Finset α) : ℝ := if Q ⊆ Y then 1 else 0

noncomputable def monomial (w : α → ℝ) (S T Q Y : Finset α) :=
  basis w S Y * basis w T Y * pin Q Y

theorem basis_le (hw : ∀ a ∈ E, 0 ≤ w a ∧ w a ≤ 1) (hs : S ⊆ E) (Y : Finset α) :
    |basis w S Y| ≤ 1 := by
  unfold basis
  rw [Finset.abs_prod]
  apply prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro a ha
  obtain ⟨h,h'⟩ := hw a (hs ha)
  split
  · norm_num
  · rwa [abs_of_nonneg h]

theorem monomial_le (hw : ∀ a ∈ E, 0 ≤ w a ∧ w a ≤ 1)
    (hs : S ⊆ E) (ht : T ⊆ E) (Q Y : Finset α) :
    |monomial w S T Q Y| ≤ 1 := by
  have hp : |pin Q Y| ≤ 1 := by unfold pin; split <;> norm_num
  rw [monomial,abs_mul,abs_mul]
  apply (mul_le_of_le_one_right (by positivity) hp).trans
  exact (mul_le_of_le_one_right (abs_nonneg _) (basis_le hw ht Y)).trans (basis_le hw hs Y)

theorem basis_good (w : α → ℝ) (h : Disjoint S Y) : basis w S Y = weight w S :=
  prod_congr rfl fun _ ha => ite_eq_right (disjoint_left.mp h ha)

theorem basis_union (w : α → ℝ) (h : Disjoint S T) (Y : Finset α) :
    basis w (S ∪ T) Y = basis w S Y * basis w T Y := prod_union h

theorem basis_insert (w : α → ℝ) (he : e ∉ S) (Y : Finset α) :
    basis w S (insert e Y) = basis w S Y := by
  apply prod_congr rfl
  intro a ha
  have hh : a ≠ e := fun h => he (h ▸ ha)
  simp only [mem_insert,hh,false_or]

private theorem vanishes (w : α → ℝ) (hs : S ⊆ E) (he : e ∈ S) (ht : e ∉ T) :
    ∑ Y ∈ E.powerset, weight w Y * (basis w S Y * basis w T Y) = 0 := by
  let D := E.erase e
  have hx : insert e D = E := insert_erase (hs he)
  conv => lhs; arg 1; rw [← hx]
  rw [sum_subsets_insert _ (notMem_erase _ _),← sum_add_distrib]
  apply sum_eq_zero
  intro Y hY
  have hy : e ∉ Y := fun h => (notMem_erase e E) (mem_powerset.mp hY h)
  have h₁ : basis w S Y = w e * basis w (S.erase e) Y := by
    unfold basis
    rw [← mul_prod_erase S _ he,ite_eq_right hy]
  have h₂ : basis w S (insert e Y) = -basis w (S.erase e) Y := by
    rw [← basis_insert w (notMem_erase e S) Y]
    unfold basis
    rw [← mul_prod_erase S _ he,ite_eq_left (mem_insert_self _ _),neg_one_mul]
  have h₃ : weight w (insert e Y) = w e * weight w Y := prod_insert hy
  rw [h₁,h₂,h₃,basis_insert w ht]
  ring

private theorem diagonal (w : α → ℝ) (hs : S ⊆ E) :
    ∑ Y ∈ E.powerset, weight w Y * (basis w S Y * basis w S Y) =
      volume w E * weight w S := by
  induction E using Finset.induction_on generalizing S with
  | empty =>
    have hs' := Subset.antisymm hs (empty_subset _)
    simp [hs',volume,basis,weight]
  | @insert e E he ih =>
    let D := S.erase e
    have hd : D ⊆ E := by
      intro a ha
      obtain ⟨hne,ha'⟩ := mem_erase.mp ha
      exact (mem_insert.mp (hs ha')).resolve_left hne
    have hh (Y : Finset α) (hy : Y ∈ E.powerset) :
        weight w Y * (basis w S Y * basis w S Y) +
        weight w (insert e Y) * (basis w S (insert e Y) * basis w S (insert e Y)) =
        ((1+w e)*(if e ∈ S then w e else 1)) *
          (weight w Y * (basis w D Y * basis w D Y)) := by
      have hx : e ∉ Y := fun h => he (mem_powerset.mp hy h)
      have h₃ : weight w (insert e Y) = w e * weight w Y := prod_insert hx
      rw [h₃]
      by_cases h : e ∈ S
      · have h₁ : basis w S Y = w e * basis w D Y := by
          unfold basis D
          rw [← mul_prod_erase S _ h,ite_eq_right hx]
        have h₂ : basis w S (insert e Y) = -basis w D Y := by
          rw [← basis_insert w (notMem_erase e S) Y]
          unfold basis
          rw [← mul_prod_erase S _ h,ite_eq_left (mem_insert_self _ _),neg_one_mul]
        rw [ite_eq_left h,h₁,h₂]
        ring
      · have hD : D = S := erase_eq_of_notMem h
        rw [hD,basis_insert _ h,ite_eq_right h]
        ring
    rw [sum_subsets_insert _ he,← sum_add_distrib,sum_congr rfl hh,← mul_sum,ih hd]
    have hv : volume w (insert e E) = (1+w e)*volume w E := prod_insert he
    rw [hv]
    by_cases h : e ∈ S
    · have he' : weight w S = w e * weight w D := (mul_prod_erase _ _ h).symm
      rw [ite_eq_left h,he']
      ring
    · rw [ite_eq_right h,show D = S from erase_eq_of_notMem h]
      ring

theorem orthogonal (hw : ∀ a ∈ E, 0 ≤ w a) (hs : S ⊆ E) (ht : T ⊆ E) :
    ∑ Y ∈ E.powerset, ideal w E Y * (basis w S Y * basis w T Y) =
      if S = T then weight w S else 0 := by
  unfold ideal
  simp_rw [div_mul_eq_mul_div]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv]
  by_cases h : S = T
  · subst T
    rw [ite_eq_left rfl,diagonal w hs,mul_div_cancel_left₀ _ (zero_lt_one.trans_le (volume_one hw)).ne']
  rw [ite_eq_right h]
  by_cases h' : S ⊆ T
  · obtain ⟨e,he,hn⟩ := not_subset.mp (fun ht' => h (Subset.antisymm h' ht'))
    have heq (Y : Finset α) : basis w S Y * basis w T Y = basis w T Y * basis w S Y := mul_comm _ _
    simp_rw [heq]
    rw [vanishes w ht he hn,zero_div]
  · obtain ⟨e,he,hn⟩ := not_subset.mp h'
    rw [vanishes w hs he hn,zero_div]

end CoprimeSums.Rough
