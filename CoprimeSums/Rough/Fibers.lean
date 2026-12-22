module

public import CoprimeSums.Rough.Subset

/-!
# Factoring functions on a finite product

A subset of a product is a list of subsets, one for each row. We
use this equality twice, once by shift and once by prime.
-/

@[expose] public section

open Finset

namespace CoprimeSums.Rough

abbrev Cell := ℕ × ℕ

def row (P : Finset ℕ) (a : ℕ) (S : Finset Cell) := P.filter fun p => (a,p) ∈ S

def col (U : Finset ℕ) (p : ℕ) (S : Finset Cell) := U.filter fun a => (a,p) ∈ S

variable {P U D : Finset ℕ} {S T : Finset Cell} {a p : ℕ}

theorem row_sub (P : Finset ℕ) (a : ℕ) (S : Finset Cell) : row P a S ⊆ P := filter_subset _ _
theorem col_sub (U : Finset ℕ) (p : ℕ) (S : Finset Cell) : col U p S ⊆ U := filter_subset _ _

private theorem sum_single (a : ℕ) (P : Finset ℕ) (g : Finset Cell → ℝ) :
    ∑ S ∈ ({a} ×ˢ P).powerset, g S =
      ∑ A ∈ P.powerset, g ({a} ×ˢ A) := by
  simp_rw [singleton_product,map_eq_image,powerset_image]
  apply sum_image
  intro A _ B _ h
  simpa only [← map_eq_image,map_inj] using h

theorem row_join (h : Disjoint U D) (ht : T ⊆ D ×ˢ P) (ha : a ∈ U) :
    row P a (S ∪ T) = row P a S := by
  ext p
  have hx : (a,p) ∉ T := fun hp => disjoint_left.mp h ha (mem_product.mp (ht hp)).1
  simp [row,hx]

theorem factor_rows (U P : Finset ℕ) (g : ℕ → Finset ℕ → ℝ) :
    ∑ S ∈ (U ×ˢ P).powerset, ∏ a ∈ U, g a (row P a S) =
      ∏ a ∈ U, ∑ T ∈ P.powerset, g a T := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    have hd : Disjoint ({a} : Finset ℕ) U := disjoint_singleton_left.mpr ha
    have he : insert a U = {a} ∪ U := by simp
    conv => lhs; arg 1; rw [he,union_product]
    rw [sum_subsets_union _ (disjoint_product.mpr (Or.inl hd)), sum_single,prod_insert ha,
      ← ih,sum_mul_sum]
    apply sum_congr rfl
    intro A hA
    apply sum_congr rfl
    intro B hB
    rw [prod_insert ha,row_join hd (mem_powerset.mp hB) (mem_singleton_self _)]
    have hr : row P a ({a} ×ˢ A) = A := by
      ext p
      simp only [row,mem_filter,mem_product,mem_singleton,true_and]
      exact and_iff_right_of_imp (fun h => mem_powerset.mp hA h)
    rw [hr]
    congr 1
    apply prod_congr rfl
    intro b hb
    have hs := product_subset_product (Subset.rfl : ({a}:Finset ℕ) ⊆ {a}) (mem_powerset.mp hA)
    rw [union_comm,row_join hd.symm hs hb]

theorem factor_cols (U P : Finset ℕ) (g : ℕ → Finset ℕ → ℝ) :
    ∑ S ∈ (U ×ˢ P).powerset, ∏ p ∈ P, g p (col U p S) =
      ∏ p ∈ P, ∑ T ∈ U.powerset, g p T := by
  rw [← factor_rows]
  have he : U ×ˢ P = (P ×ˢ U).image Prod.swap := by
    ext ⟨a,p⟩
    simp
  rw [he,powerset_image,sum_image]
  · refine sum_congr rfl fun S _ => prod_congr rfl fun p _ => ?_
    congr 1
    ext a
    simp [col,row]
  · intro s _ t _ h
    have hh := congrArg (image Prod.swap) h
    simpa [image_image,Function.comp_def] using hh

theorem weight_rows (w : ℕ → ℝ) (hs : S ⊆ U ×ˢ P) :
    weight (fun x : Cell => w x.2) S = ∏ a ∈ U, weight w (row P a S) := by
  have he : S = (U ×ˢ P).filter (· ∈ S) := by
    rw [filter_mem_eq_inter,inter_eq_right.mpr hs]
  unfold weight
  conv => lhs; rw [he,prod_filter,prod_product]
  simp only [row,prod_filter]

theorem cost_rows (l : ℕ → ℕ) (hs : S ⊆ U ×ˢ P) :
    cost (fun x : Cell => l x.2) S = ∑ a ∈ U, cost l (row P a S) := by
  have he : S = (U ×ˢ P).filter (· ∈ S) := by
    rw [filter_mem_eq_inter,inter_eq_right.mpr hs]
  unfold cost
  conv => lhs; rw [he,sum_filter,sum_product]
  simp only [row,sum_filter]

theorem volume_rows (w : ℕ → ℝ) (U P : Finset ℕ) :
    volume (fun x : Cell => w x.2) (U ×ˢ P) = volume w P ^ U.card := by
  rw [volume,prod_product]
  exact prod_const (volume w P)

end CoprimeSums.Rough
