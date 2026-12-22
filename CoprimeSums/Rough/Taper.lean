module

public import CoprimeSums.Rough.Polynomial

/-!
# A lower and an upper test for the absence of bad flags

Use a linear cutoff on the coefficient cost, then square the expansion.
On a configuration without bad flags it takes a known constant value.
For the lower test subtract a copy at every bad flag. The aggregate loss
is bounded by the first moment of the cost.
-/

@[expose] public section

open Finset

namespace CoprimeSums.Rough

variable {α : Type*} {E D S : Finset α} {w : α → ℝ} {l : α → ℕ} {d : ℕ} {e : α}

noncomputable def taper (l : α → ℕ) (d : ℕ) (S : Finset α) : ℝ :=
  max 0 (1 - (cost l S:ℝ) / d)

theorem taper_nn (l : α → ℕ) (d : ℕ) (S : Finset α) : 0 ≤ taper l d S := le_max_left _ _

theorem taper_le (l : α → ℕ) (d : ℕ) (S : Finset α) : taper l d S ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (by positivity))

theorem taper_cost (hd : 0 < d) (hs : taper l d S ≠ 0) : cost l S ≤ d := by
  by_contra! h
  have hv : 1 ≤ (cost l S:ℝ) / d := (one_le_div (by positivity)).mpr (by exact_mod_cast h.le)
  exact hs (max_eq_left (sub_nonpos.mpr hv))

theorem taper_estimate (hd : 0 < d) (hw : ∀ a ∈ D, 0 ≤ w a)
    (hc : 8*(∑ a ∈ D, (l a:ℝ)*w a) ≤ d) :
    4 * volume w D ≤ 8 * energy w D (taper l d) ∧
    energy w D (taper l d) ≤ linear w D (taper l d) ∧
    linear w D (taper l d) ≤ volume w D := by
  classical
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hv := volume_one hw
  have hm := (mul_le_mul_of_nonneg_left hc (zero_le_one.trans hv))
  have hb := sum_cost_le hw l
  refine ⟨?_,?_,?_⟩
  · have h : (d:ℝ) * volume w D ≤ (d:ℝ) * energy w D (taper l d) +
        2 * ∑ S ∈ D.powerset, weight w S * cost l S := by
      rw [volume_eq,energy,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro S hs
      have hx : 1 - (cost l S:ℝ) / d ≤ taper l d S := le_max_right _ _
      have hx' := (le_div_iff₀ hd').mp (sub_le_comm.mp hx)
      have ht : (d:ℝ) ≤ (d:ℝ) * taper l d S ^ 2 + 2 * cost l S := by
        nlinarith [mul_nonneg hd'.le (sq_nonneg (1 - taper l d S))]
      linarith only [mul_le_mul_of_nonneg_left ht (weight_nn hw (mem_powerset.mp hs))]
    apply le_of_mul_le_mul_left _ hd'
    linarith [mul_nonneg hd'.le (zero_le_one.trans hv)]
  · exact sum_le_sum fun S hs => mul_le_mul_of_nonneg_left
      (sq_le (taper_nn l d S) (taper_le l d S)) (weight_nn hw (mem_powerset.mp hs))
  · rw [volume_eq]
    exact sum_le_sum fun S hs => mul_le_of_le_one_right (weight_nn hw (mem_powerset.mp hs))
      (taper_le l d S)

variable [DecidableEq α]

private theorem taper_diff (l : α → ℕ) (hd : 0 < d) (he : e ∉ S) :
    (taper l d S - taper l d (insert e S)) ^ 2 ≤ (l e:ℝ) / d := by
  classical
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have h : 0 ≤ (l e:ℝ)/d := by positivity
  have hx : cost l (insert e S) = l e + cost l S := sum_insert he
  have hl : 0 ≤ taper l d S - taper l d (insert e S) ∧
      taper l d S - taper l d (insert e S) ≤ (l e:ℝ) / d := by
    unfold taper
    rw [hx,Nat.cast_add,add_div]
    cases le_total 0 (1 - ((l e:ℝ)/d + (cost l S:ℝ)/d)) with
    | inl h' =>
      rw [max_eq_right h',max_eq_right (by linarith : 0 ≤ 1 - (cost l S:ℝ)/d)]
      constructor <;> linarith
    | inr h' =>
      rw [max_eq_left h',sub_zero]
      exact ⟨le_max_left _ _,max_le h (by linarith)⟩
  apply le_trans _ hl.2
  have hu := (sub_le_self (taper l d S) (taper_nn l d (insert e S))).trans (taper_le _ _ _)
  nlinarith [mul_le_mul_of_nonneg_left hu hl.1]

private theorem forced_tensor (w : α → ℝ) (f g : Finset α → ℝ) (h : Disjoint E D)
    (he : e ∈ D) :
    energy w ((E ∪ D).erase e)
        (fun S => tensor E D f g S - tensor E D f g (insert e S)) =
    energy w E f * energy w (D.erase e) (fun S => g S - g (insert e S)) := by
  have hn : e ∉ E := fun he' => disjoint_left.mp h he' he
  have heq : (E ∪ D).erase e = E ∪ D.erase e := by
    ext a
    simp only [mem_erase,mem_union]
    by_cases hh : a = e
    · simp [hh,hn]
    · simp [hh]
  have hd : Disjoint E (D.erase e) := disjoint_of_subset_right (erase_subset _ _) h
  rw [heq,energy,sum_subsets_union _ hd,energy,energy,sum_mul_sum]
  refine sum_congr rfl fun S hs => sum_congr rfl fun T ht => ?_
  have hs' := mem_powerset.mp hs
  have ht' := mem_powerset.mp ht
  have htid : insert e T ⊆ D := insert_subset he (ht'.trans (erase_subset _ _))
  rw [weight_union w (hd.mono hs' ht'),tensor_eq _ _ h hs' (ht'.trans (erase_subset _ _)),
    ← union_insert, tensor_eq _ _ h hs' htid]
  ring

theorem forced_upper (h : Disjoint E D) (hw : ∀ a ∈ E ∪ D, 0 ≤ w a) (hd : 0 < d)
    (l : α → ℕ) (he : e ∈ D) (f : Finset α → ℝ) :
    meanSq (ideal w (E ∪ D)) w (E ∪ D) (tensor E D f (taper l d)) {e} ≤
      ((l e:ℝ) * w e / d) * (energy w E f * volume w D) := by
  have hwD := fun a ha => hw a (mem_union_right E ha)
  have he' := hwD e he
  have hn : 0 ≤ energy w E f := sum_nonneg fun S hs =>
    mul_nonneg (weight_nn (fun a ha => hw a (mem_union_left D ha)) (mem_powerset.mp hs))
      (sq_nonneg _)
  have hv : volume w (D.erase e) ≤ volume w D := prod_le_prod_of_subset_of_one_le₀
    (erase_subset _ _) (fun a ha => add_nonneg zero_le_one (hwD a (mem_erase.mp ha).2))
    (fun a ha _ => le_add_of_nonneg_right (hwD a ha))
  have hup : energy w (D.erase e)
      (fun S => taper l d S - taper l d (insert e S)) ≤ volume w D * ((l e:ℝ)/d) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hv (by positivity))
    rw [volume_eq,sum_mul]
    apply sum_le_sum
    intro S hs
    have hx := mem_powerset.mp hs
    exact mul_le_mul_of_nonneg_left (taper_diff l hd (fun h => notMem_erase _ _ (hx h)))
      (weight_nn hwD (hx.trans (erase_subset _ _)))
  rw [forced hw (mem_union_right E he),forced_tensor _ _ _ h he]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hup hn)
    (by positivity : 0 ≤ w e / (1+w e))).trans
  apply le_trans (b := w e * (energy w E f * (volume w D * ((l e:ℝ)/d))))
  · have hv' := volume_one hwD
    exact mul_le_mul_of_nonneg_right
      (div_le_self he' (le_add_of_nonneg_right he')) (by positivity)
  · exact le_of_eq (by ring)

end CoprimeSums.Rough
