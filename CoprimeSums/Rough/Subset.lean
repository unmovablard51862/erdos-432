module

public import CoprimeSums.Retention
public import Mathlib.Data.Finset.Powerset

/-!
# Weighted subsets

A subset has additive cost and multiplicative weight. We will use
these facts first for subsets of primes, then for subsets of pairs
consisting of a shift and a prime.
-/

@[expose] public section

open Finset

namespace CoprimeSums.Rough

variable {α : Type*} [DecidableEq α] {E D : Finset α} {e : α}

theorem sum_subsets_insert (f : Finset α → ℝ) (h : e ∉ E) :
    ∑ S ∈ (insert e E).powerset, f S =
      (∑ S ∈ E.powerset, f S) + ∑ S ∈ E.powerset, f (insert e S) := by
  rw [powerset_insert,sum_union, sum_image]
  · intro S hs T ht he
    have h₁ : e ∉ S := fun hh => h (mem_powerset.mp hs hh)
    have h₂ : e ∉ T := fun hh => h (mem_powerset.mp ht hh)
    simpa only [erase_insert h₁,erase_insert h₂] using congrArg (fun X => X.erase e) he
  · refine disjoint_left.mpr ?_
    intro S hs hh
    obtain ⟨T,_,rfl⟩ := mem_image.mp hh
    exact h (mem_powerset.mp hs (mem_insert_self _ _))

theorem subeq {S T : Finset α} (hs : S ⊆ E) (ht : T ⊆ D) (h : Disjoint E D) :
    (S ∪ T) ∩ E = S := by
  ext x
  rw [mem_inter,mem_union]
  exact ⟨fun ⟨hx,he⟩ => hx.resolve_right fun h' => disjoint_left.mp h he (ht h'),
    fun hx => ⟨Or.inl hx,hs hx⟩⟩

theorem sum_subsets_union (f : Finset α → ℝ) (h : Disjoint E D) :
    ∑ S ∈ (E ∪ D).powerset, f S =
      ∑ S ∈ E.powerset, ∑ T ∈ D.powerset, f (S ∪ T) := by
  rw [← sum_product']
  symm
  refine sum_bij (fun v _ => v.1 ∪ v.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨S,T⟩ hv
    obtain ⟨hs,ht⟩ := mem_product.mp hv
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp hs) (mem_powerset.mp ht))
  · rintro ⟨S,T⟩ hv ⟨S',T'⟩ hv' he
    obtain ⟨hs,ht⟩ := mem_product.mp hv
    obtain ⟨hs',ht'⟩ := mem_product.mp hv'
    change S ∪ T = S' ∪ T' at he
    have h₁ := subeq (mem_powerset.mp hs) (mem_powerset.mp ht) h
    have h₂ := subeq (mem_powerset.mp hs') (mem_powerset.mp ht') h
    have h₃ := subeq (mem_powerset.mp ht) (mem_powerset.mp hs) h.symm
    have h₄ := subeq (mem_powerset.mp ht') (mem_powerset.mp hs') h.symm
    apply Prod.ext
    · exact h₁.symm.trans ((congrArg (· ∩ E) he).trans h₂)
    · rw [union_comm] at h₃ h₄
      exact h₃.symm.trans ((congrArg (· ∩ D) he).trans h₄)
  · intro S hs
    refine ⟨(S ∩ E,S ∩ D),mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩,?_⟩
    change (S ∩ E) ∪ (S ∩ D) = S
    rw [← inter_union_distrib_left,inter_eq_left.mpr (mem_powerset.mp hs)]

def weight (w : α → ℝ) (S : Finset α) : ℝ := ∏ e ∈ S, w e
def volume (w : α → ℝ) (E : Finset α) : ℝ := ∏ e ∈ E, (1+w e)
def cost (l : α → ℕ) (S : Finset α) : ℕ := ∑ e ∈ S, l e

variable {w : α → ℝ} {l : α → ℕ} {S T : Finset α}

omit [DecidableEq α] in
theorem weight_nn (hw : ∀ e ∈ E, 0 ≤ w e) (hs : S ⊆ E) : 0 ≤ weight w S :=
  prod_nonneg (fun e he => hw e (hs he))

omit [DecidableEq α] in
theorem volume_one (hw : ∀ e ∈ E, 0 ≤ w e) : 1 ≤ volume w E :=
  one_le_prod₀ fun e he => le_add_of_nonneg_right (hw e he)

omit [DecidableEq α] in
theorem volume_eq (w : α → ℝ) (E : Finset α) :
    volume w E = ∑ S ∈ E.powerset, weight w S := prod_one_add _

theorem volume_union (w : α → ℝ) (h : Disjoint E D) :
    volume w (E ∪ D) = volume w E * volume w D := prod_union h

theorem weight_union (w : α → ℝ) (h : Disjoint E D) :
    weight w (E ∪ D) = weight w E * weight w D := prod_union h

theorem cost_union (l : α → ℕ) (h : Disjoint E D) :
    cost l (E ∪ D) = cost l E + cost l D := sum_union h

omit [DecidableEq α] in
theorem cost_mono (l : α → ℕ) (h : S ⊆ T) : cost l S ≤ cost l T :=
  sum_le_sum_of_subset h

theorem sum_cost_le (hw : ∀ e ∈ E, 0 ≤ w e) (l : α → ℕ) :
    ∑ S ∈ E.powerset, weight w S * cost l S ≤
      volume w E * ∑ e ∈ E, (l e : ℝ) * w e := by
  induction E using Finset.induction_on with
  | empty => simp [cost]
  | @insert e E he ih =>
    have h := hw e (mem_insert_self _ _)
    have hw' : ∀ x ∈ E, 0 ≤ w x := fun x hx => hw x (mem_insert_of_mem hx)
    have hp : 0 ≤ volume w E := zero_le_one.trans (volume_one hw')
    have hf (S : Finset α) (hs : S ∈ E.powerset) :
        weight w (insert e S) * cost l (insert e S) =
          w e * (weight w S * cost l S) + w e * l e * weight w S := by
      have he' : e ∉ S := fun h => he (mem_powerset.mp hs h)
      rw [weight,cost,prod_insert he',sum_insert he',Nat.cast_add]
      unfold weight cost
      ring
    rw [sum_subsets_insert _ he,sum_congr rfl hf,sum_add_distrib,
      ← mul_sum,← mul_sum,← volume_eq,sum_insert he]
    have hv : volume w (insert e E) = (1+w e)*volume w E := prod_insert he
    rw [hv]
    have hz := mul_nonneg (mul_nonneg (mul_nonneg h h) (Nat.cast_nonneg (l e) : 0 ≤ (l e : ℝ))) hp
    nlinarith [ih hw',mul_le_mul_of_nonneg_left (ih hw') h]

theorem cheap_weight {B : ℕ} (hb : 0 < B) (hw : ∀ e ∈ E, 0 ≤ w e)
    (hl : ∑ e ∈ E, (l e : ℝ) * w e ≤ B) :
    volume w E ≤ 2 * ∑ S ∈ E.powerset.filter (fun S => cost l S ≤ 2*B), weight w S := by
  have hp : 0 < (B : ℝ) := by exact_mod_cast hb
  have hv := volume_one hw
  have h := (sum_cost_le hw l).trans (mul_le_mul_of_nonneg_left hl (by linarith))
  have ht : (2 * B : ℝ) * ∑ S ∈ E.powerset.filter (fun S => ¬cost l S ≤ 2*B), weight w S ≤
      volume w E * B := by
    rw [mul_sum]
    apply le_trans _ h
    rw [sum_filter]
    apply sum_le_sum
    intro s hs
    have hn := weight_nn hw (mem_powerset.mp hs)
    split
    · rename_i h'
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast le_of_not_ge h') hn
    · exact mul_nonneg hn (Nat.cast_nonneg _)
  have he := sum_filter_add_sum_filter_not E.powerset (fun S => cost l S ≤ 2*B) (weight w)
  rw [← volume_eq] at he
  apply le_of_mul_le_mul_right _ hp
  linarith [congrArg (fun a : ℝ => a * B) he]


theorem volume_small (hw : ∀ e ∈ E, 0 ≤ w e) (hs : (∑ e ∈ E, w e) ≤ 1/2) :
    volume w E ≤ 1 + 2 * ∑ e ∈ E, w e := by
  suffices h : volume w E * (1 - ∑ e ∈ E, w e) ≤ 1 by
    have hv : volume w E ≤ 2 := by
      linarith [mul_le_mul_of_nonneg_left hs (zero_le_one.trans (volume_one hw))]
    linarith [mul_le_mul_of_nonneg_right hv (sum_nonneg hw)]
  induction E using Finset.induction_on with
  | empty => simp [volume]
  | @insert e E he ih =>
    have h := hw e (mem_insert_self _ _)
    have hw' : ∀ x ∈ E, 0 ≤ w x := fun x hx => hw x (mem_insert_of_mem hx)
    have hp : 0 ≤ volume w E := zero_le_one.trans (volume_one hw')
    have hv : volume w (insert e E) = (1+w e)*volume w E := prod_insert he
    rw [sum_insert he] at hs
    rw [sum_insert he,hv]
    apply le_trans _ (ih hw' (by linarith))
    rw [mul_comm _ (volume w E),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp
    nlinarith [mul_nonneg h (sum_nonneg hw')]

theorem volume_two (hw : ∀ e ∈ E, 0 ≤ w e) (hs : (∑ e ∈ E, w e) ≤ 1/2) :
    volume w E ≤ 2 := by
  linarith [volume_small hw hs]

theorem support_bound (l : α → ℕ) (h : (∑ e ∈ E, (4:ℝ)⁻¹ ^ l e) ≤ 1/2) (D : ℕ) :
    ((E.powerset.filter fun S => cost l S ≤ D).card : ℝ) ≤ 2 * 4^D := by
  let f := fun e => (4:ℝ)⁻¹ ^ l e
  have hp : ∀ e ∈ E, 0 ≤ f e := fun _ _ => by unfold f; positivity
  have hv := volume_two hp h
  rw [volume_eq] at hv
  calc
    _ = ∑ _S ∈ E.powerset.filter (fun S => cost l S ≤ D), (1:ℝ) := by simp
    _ ≤ ∑ S ∈ E.powerset, weight f S * 4^D := by
      rw [sum_filter]
      refine sum_le_sum fun S hS => ?_
      split
      · rename_i h'
        have he : weight f S = ((4:ℝ) ^ cost l S)⁻¹ := by
          unfold weight f cost
          rw [prod_pow_eq_pow_sum,inv_pow]
        rw [he,le_inv_mul_iff₀ (by positivity),mul_one]
        exact pow_le_pow_right₀ (by norm_num) h'
      · exact mul_nonneg (weight_nn hp (mem_powerset.mp hS)) (by positivity)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hv (by positivity)

end CoprimeSums.Rough
