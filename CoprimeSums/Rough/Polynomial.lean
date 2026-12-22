module

public import CoprimeSums.Rough.Basis
public import CoprimeSums.Rough.Clip

/-!
# Evaluation and second moments of the finite expansions
-/

@[expose] public section

open Finset

namespace CoprimeSums.Rough

variable {α : Type*} [DecidableEq α]
variable {w : α → ℝ} {E D S T Y : Finset α} {e : α} {f : Finset α → ℝ}

noncomputable def poly (w : α → ℝ) (E : Finset α) (f : Finset α → ℝ) (Y : Finset α) :=
  ∑ S ∈ E.powerset, f S * basis w S Y

noncomputable def meanSq (μ : Finset α → ℝ) (w : α → ℝ) (E : Finset α)
    (f : Finset α → ℝ) (Q : Finset α) :=
  ∑ Y ∈ E.powerset, μ Y * (poly w E f Y ^ 2 * pin Q Y)

theorem expand (μ : Finset α → ℝ) (w : α → ℝ) (E : Finset α)
    (f : Finset α → ℝ) (Q : Finset α) :
    meanSq μ w E f Q =
      ∑ S ∈ E.powerset, ∑ T ∈ E.powerset, f S * f T *
        ∑ Y ∈ E.powerset, μ Y * monomial w S T Q Y := by
  unfold meanSq poly monomial
  simp_rw [sq,sum_mul_sum,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun T _ => sum_congr rfl fun Y _ => by ring

theorem parseval (hw : ∀ a ∈ E, 0 ≤ w a) (f : Finset α → ℝ) :
    meanSq (ideal w E) w E f ∅ = energy w E f := by
  rw [expand,energy]
  apply sum_congr rfl
  intro S hS
  have he (T : Finset α) (hT : T ∈ E.powerset) :
      f S * f T * ∑ Y ∈ E.powerset, ideal w E Y * monomial w S T ∅ Y =
        if S = T then f S * f T * weight w S else 0 := by
    simp only [monomial,pin,empty_subset,ite_true,mul_one]
    rw [orthogonal hw (mem_powerset.mp hS) (mem_powerset.mp hT),mul_ite,mul_zero]
  rw [sum_congr rfl he,sum_ite_eq,ite_eq_left hS]
  ring

theorem parseval_sum (hw : ∀ a ∈ E, 0 ≤ w a) (f : Finset α → ℝ) :
    ∑ Y ∈ E.powerset, ideal w E Y * poly w E f Y ^ 2 = energy w E f := by
  simpa [meanSq,pin] using parseval hw f

theorem poly_on_good (hw : Disjoint E Y) (w : α → ℝ) (f : Finset α → ℝ) :
    poly w E f Y = linear w E f := by
  refine sum_congr rfl fun S hS => ?_
  rw [basis_good w (disjoint_of_subset_left (mem_powerset.mp hS) hw),mul_comm]

theorem poly_project (w : α → ℝ) (f : Finset α → ℝ) (h : Disjoint E D) (hy : Disjoint D Y) :
    poly w (E ∪ D) f Y = poly w E (projected w D f) Y := by
  rw [poly,sum_subsets_union _ h,poly]
  apply sum_congr rfl
  intro S hs
  rw [projected,sum_mul]
  refine sum_congr rfl fun T ht => ?_
  have hd := h.mono (mem_powerset.mp hs) (mem_powerset.mp ht)
  rw [basis_union _ hd,basis_good _ (disjoint_of_subset_left (mem_powerset.mp ht) hy)]
  ring

theorem poly_split (w : α → ℝ) (f : Finset α → ℝ) (Y : Finset α) (he : e ∉ E) :
    poly w (insert e E) f (insert e Y) = poly w E (fun S => f S - f (insert e S)) Y := by
  rw [poly,sum_subsets_insert _ he,← sum_add_distrib,poly]
  apply sum_congr rfl
  intro S hs
  have hx : e ∉ S := fun h => he (mem_powerset.mp hs h)
  have hb : basis w (insert e S) (insert e Y) = -basis w S Y := by
    unfold basis
    rw [prod_insert hx,ite_eq_left (mem_insert_self _ _),neg_one_mul]
    exact congrArg Neg.neg (basis_insert w hx Y)
  rw [hb,basis_insert w hx]
  ring

theorem forced (hw : ∀ a ∈ E, 0 ≤ w a) (he : e ∈ E) (f : Finset α → ℝ) :
    meanSq (ideal w E) w E f {e} =
      (w e / (1+w e)) * energy w (E.erase e) (fun S => f S - f (insert e S)) := by
  have ha : ∀ a ∈ E.erase e, 0 ≤ w a := fun _ h => hw _ (mem_erase.mp h).2
  rw [← parseval_sum ha,mul_sum,meanSq]
  conv => lhs; arg 1; rw [← insert_erase he]
  rw [sum_subsets_insert _ (notMem_erase _ _),← sum_add_distrib]
  apply sum_congr rfl
  intro Y hy
  have hh : e ∉ Y := fun h => notMem_erase e E (mem_powerset.mp hy h)
  have hv : volume w E = (1+w e) * volume w (E.erase e) :=
    (mul_prod_erase E (fun a => 1+w a) he).symm
  have hx : ideal w E (insert e Y) = w e / (1+w e) * ideal w (E.erase e) Y := by
    rw [ideal,ideal,weight,prod_insert hh,hv,div_mul_div_comm,weight]
  have hp : poly w E f (insert e Y) =
      poly w (E.erase e) (fun S => f S - f (insert e S)) Y := by
    simpa only [insert_erase he] using poly_split w f Y (notMem_erase e E)
  rw [hx,hp]
  simp [pin,hh,mul_assoc]

/-- Product of expansions on disjoint sets of variables. -/
noncomputable def tensor (E D : Finset α) (f g : Finset α → ℝ) (S : Finset α) :=
  f (S ∩ E) * g (S ∩ D)

theorem tensor_eq (f g : Finset α → ℝ) (h : Disjoint E D) (hs : S ⊆ E) (ht : T ⊆ D) :
    tensor E D f g (S ∪ T) = f S * g T := by
  rw [tensor,subeq hs ht h,union_comm,subeq ht hs h.symm]

theorem poly_tensor (w : α → ℝ) (f g : Finset α → ℝ) (h : Disjoint E D) (Y : Finset α) :
    poly w (E ∪ D) (tensor E D f g) Y = poly w E f Y * poly w D g Y := by
  rw [poly,sum_subsets_union _ h,poly,poly,sum_mul_sum]
  refine sum_congr rfl fun S hs => sum_congr rfl fun T ht => ?_
  have h' := h.mono (mem_powerset.mp hs) (mem_powerset.mp ht)
  rw [tensor_eq f g h (mem_powerset.mp hs) (mem_powerset.mp ht),basis_union w h']
  ring

theorem energy_tensor (w : α → ℝ) (f g : Finset α → ℝ) (h : Disjoint E D) :
    energy w (E ∪ D) (tensor E D f g) = energy w E f * energy w D g := by
  rw [energy,sum_subsets_union _ h,energy,energy,sum_mul_sum]
  refine sum_congr rfl fun S hs => sum_congr rfl fun T ht => ?_
  have h' := h.mono (mem_powerset.mp hs) (mem_powerset.mp ht)
  rw [tensor_eq f g h (mem_powerset.mp hs) (mem_powerset.mp ht),weight_union w h']
  ring

end CoprimeSums.Rough
