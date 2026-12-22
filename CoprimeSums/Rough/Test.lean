module

public import CoprimeSums.Rough.Taper

/-!
# Tests on an approximately independent distribution

The distribution μ need not be normalized. Transfer is only required
for the square of one expansion and for that square multiplied by each
individual bad flag. This avoids estimating the joint occurrence of all
the desired rough values directly.
-/

@[expose] public section

open Finset

namespace CoprimeSums.Rough

variable {α : Type*} [DecidableEq α] {E D : Finset α} {w : α → ℝ}
  {μ F G : Finset α → ℝ} {l : α → ℕ} {d : ℕ} {L R : ℝ}

noncomputable def goodMass (μ : Finset α → ℝ) (w : α → ℝ) (E : Finset α)
    (F : Finset α → ℝ) (D : Finset α) :=
  ∑ Y ∈ E.powerset, if Disjoint D Y then μ Y * poly w E F Y ^ 2 else 0

theorem goodMass_nn (hμ : ∀ Y ∈ E.powerset, 0 ≤ μ Y) (w : α → ℝ) (F : Finset α → ℝ)
    (D : Finset α) : 0 ≤ goodMass μ w E F D :=
  sum_nonneg fun Y hY => by split; exact mul_nonneg (hμ _ hY) (sq_nonneg _); exact le_rfl

theorem test_bracket (hμ : ∀ Y ∈ E.powerset, 0 ≤ μ Y) (w : α → ℝ)
    (F : Finset α → ℝ) (D : Finset α) :
    meanSq μ w E F ∅ ≤ goodMass μ w E F D + ∑ e ∈ D, meanSq μ w E F {e} ∧
    goodMass μ w E F D ≤ meanSq μ w E F ∅ := by
  unfold meanSq goodMass
  simp only [pin,empty_subset,ite_true,mul_one,singleton_subset_iff]
  constructor
  · rw [sum_comm (s := D),← sum_add_distrib]
    apply sum_le_sum
    intro Y hy
    have hn (e : α) (_ : e ∈ D) :
        0 ≤ μ Y * (poly w E F Y ^ 2 * if e ∈ Y then (1:ℝ) else 0) := by
      split <;> exact mul_nonneg (hμ _ hy) (by positivity)
    split
    · exact le_add_of_nonneg_right (sum_nonneg hn)
    · rename_i h
      obtain ⟨e,he,hey⟩ := not_disjoint_iff.mp h
      simpa [hey] using single_le_sum hn he
  · refine sum_le_sum fun Y hy => ?_
    split
    · exact le_rfl
    · exact mul_nonneg (hμ _ hy) (sq_nonneg _)

private theorem eval_test (h : Disjoint E D)
    (hg : G = projected w D F) (H : Finset α → ℝ) (μ : Finset α → ℝ) :
    goodMass μ w (E ∪ D) (tensor E D G H) D =
      goodMass μ w (E ∪ D) F D * linear w D H ^ 2 := by
  unfold goodMass
  rw [sum_mul]
  apply sum_congr rfl
  intro Y _
  split
  · rename_i hy
    rw [poly_tensor w _ _ h,poly_on_good hy,poly_project w F h hy,hg,mul_pow,mul_assoc]
  · rw [zero_mul]

private theorem forced_total (h : Disjoint E D) (hw : ∀ a ∈ E ∪ D, 0 ≤ w a)
    (hd : 0 < d) (hc : 8*(∑ a ∈ D, (l a:ℝ)*w a) ≤ d) (G : Finset α → ℝ) :
    8 * (∑ e ∈ D, meanSq (ideal w (E ∪ D)) w (E ∪ D) (tensor E D G (taper l d)) {e}) ≤
      energy w E G * volume w D := by
  have he := sum_le_sum (s := D) fun e he => forced_upper h hw hd l he G
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hm : 0 ≤ energy w E G := sum_nonneg fun S hs =>
    mul_nonneg (weight_nn (fun a ha => hw a (mem_union_left D ha))
      (mem_powerset.mp hs)) (sq_nonneg _)
  have hv := volume_one (E := D) (w := w) fun a ha => hw a (mem_union_right E ha)
  apply (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 8)).trans
  simp_rw [div_eq_mul_inv,← sum_mul]
  rw [← mul_assoc,← mul_assoc,← div_eq_mul_inv]
  rw [← mul_div_assoc,mul_assoc _ (energy w E G)]
  exact mul_le_of_le_one_left (mul_nonneg hm (zero_le_one.trans hv))
    ((div_le_one hd').mpr hc)

/-- Absolute errors for the empty test and all the single-flag tests. -/
def Accurate (μ : Finset α → ℝ) (w : α → ℝ) (E : Finset α) (f : Finset α → ℝ) (L R : ℝ) :=
  ∀ Q ⊆ E, Q.card ≤ 1 →
    |meanSq μ w E f Q - L * meanSq (ideal w E) w E f Q| ≤ R

private theorem transfer_sum (ha : Accurate μ w E F L R) (h : D ⊆ E) :
    ∑ e ∈ D, meanSq μ w E F {e} ≤
      L * (∑ e ∈ D, meanSq (ideal w E) w E F {e}) + D.card*R := by
  have he : (D.card:ℝ) * R = ∑ _e ∈ D, R := by simp
  rw [he,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro e he
  have ht := (abs_le.mp (ha {e} (singleton_subset_iff.mpr (h he)) (by simp))).2
  linarith

theorem test_good (h : Disjoint E D) (hw : ∀ a ∈ E ∪ D, 0 ≤ w a)
    (hμ : ∀ Y ∈ (E ∪ D).powerset, 0 ≤ μ Y) (hd : 0 < d)
    (hc : 8*(∑ a ∈ D, (l a:ℝ)*w a) ≤ d)
    (hg : G = projected w D F)
    (ha : Accurate μ w (E ∪ D) (tensor E D G (taper l d)) L R)
    (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hsmall : 8 * (D.card+1:ℝ) * R ≤ L * (energy w E G * volume w D)) :
    L * energy w E G ≤ 4 * volume w D * goodMass μ w (E ∪ D) F D ∧
      volume w D * goodMass μ w (E ∪ D) F D ≤ 8 * L * energy w E G := by
  let H := taper l d
  let K := tensor E D G H
  have hm : 0 ≤ energy w E G := sum_nonneg fun S hs =>
    mul_nonneg (weight_nn (fun a ha => hw a (mem_union_left D ha))
      (mem_powerset.mp hs)) (sq_nonneg _)
  have hwD : ∀ a ∈ D, 0 ≤ w a := fun a ha => hw a (mem_union_right E ha)
  have hv := volume_one hwD
  obtain ⟨ht,ht',ht''⟩ := taper_estimate hd hwD hc
  have h₀ := abs_le.mp (ha ∅ (empty_subset _) (by simp))
  rw [parseval hw,energy_tensor _ _ _ h] at h₀
  have h₁ := transfer_sum ha (subset_union_right (s₁ := E) (s₂ := D))
  have h₂ := mul_le_mul_of_nonneg_left (forced_total h hw hd hc G) hL
  obtain ⟨h₃,h₄⟩ := test_bracket hμ w K D
  rw [eval_test h hg H μ] at h₃ h₄
  have hp := goodMass_nn hμ w F D
  have hh := mul_nonneg hL hm
  have hh' := mul_nonneg (Nat.cast_nonneg D.card) hR
  have hv' : 0 < volume w D := zero_lt_one.trans_le hv
  have he : volume w D ≤ 2 * linear w D H := by unfold H; linarith
  have hlin : 0 ≤ linear w D H := by linarith
  unfold K H at *
  constructor
  · apply le_of_mul_le_mul_right _ hv'
    linarith only [h₀.1,h₁,h₂,h₃,hsmall,mul_le_mul_of_nonneg_left ht hh,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlin ht'' 2) hp]
  · apply le_of_mul_le_mul_right _ hv'
    linarith only [h₀.2,h₄,hsmall,hh',mul_nonneg hh hv'.le,
      mul_le_mul_of_nonneg_left (ht'.trans ht'') hh,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv'.le he 2) hp]

end CoprimeSums.Rough
