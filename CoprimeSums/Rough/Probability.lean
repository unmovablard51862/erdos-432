module

public import CoprimeSums.Rough.Limits

/-!
# From the model to the weighted probabilities on an interval

The main terms are compared before normalization. The lower estimate
for one shift and the upper estimate for a pair have absolute constants.
-/

@[expose] public section

open Finset

namespace CoprimeSums.Rough

variable {U P D : Finset ℕ} {n J : ℕ} {L R : ℝ} {μ : Finset Cell → ℝ}

structure Fits (U P : Finset ℕ) (L R : ℝ) : Prop where
  pos : 0 < L
  nn : 0 ≤ R
  small : 16 * ((U.card:ℝ)*P.card + 1) * R * (102400*(U.card+1 : ℝ))^2 ≤ L

theorem Fits.four (h : Fits U P L R) : 4*R ≤ L := by
  have h₁ : 4 ≤ 16 * ((U.card:ℝ)*P.card + 1) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg U.card : 0 ≤ (U.card:ℝ)) (Nat.cast_nonneg P.card)]
  have h₂ : (1:ℝ) ≤ (102400*(U.card+1 : ℝ))^2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) U.card])
  apply le_trans _ h.small
  exact (mul_le_mul_of_nonneg_right h₁ h.nn).trans
    (le_mul_of_one_le_right (mul_nonneg (by positivity) h.nn) h₂)

namespace Plan

variable (B : Plan (bias U.card) P U n)

noncomputable def total (μ : Finset Cell → ℝ) :=
  meanSq μ (odds U) (U ×ˢ P) B.cut ∅

noncomputable def good (μ : Finset Cell → ℝ) (D : Finset ℕ) :=
  goodMass μ (odds U) (U ×ˢ P) B.cut (D ×ˢ P)

theorem total_bounds (h : Setup U P n) (hl : Fits U P L R)
    (ha : Accurate μ (odds U) (U ×ˢ P) B.cut L R) :
    L * B.I U ≤ 4 * B.total μ ∧ B.total μ ≤ 2 * L * B.I U := by
  have he := abs_le.mp (ha ∅ (empty_subset _) (by simp))
  have hw : ∀ a ∈ U ×ˢ P, 0 ≤ odds U a := fun a ha => (h.bounds a ha).1
  rw [parseval hw] at he
  change -R ≤ B.total μ - L * B.norm ∧ B.total μ - L * B.norm ≤ R at he
  obtain ⟨h₁,h₂⟩ := B.norm_bounds h.nn h.pos
  have hi := le_mul_of_one_le_right hl.pos.le (B.I_one Subset.rfl)
  constructor <;> linarith [hl.four,mul_le_mul_of_nonneg_left h₁ hl.pos.le,
    mul_le_mul_of_nonneg_left h₂ hl.pos.le,hl.pos]

theorem projected_rates (h : Setup U P n) (hd : D ⊆ U) (hc : D.card ≤ 2)
    (he : ∀ a ∈ D, B.J a = J) :
    B.I U * volume (odds U) (D ×ˢ P) ≤
        2 * (102400*(J:ℝ))^D.card * B.partialNorm D ∧
    (J:ℝ)^D.card * B.partialNorm D ≤ B.I U * volume (odds U) (D ×ˢ P) := by
  obtain ⟨h₁,h₂⟩ := B.rates h.nn hd he
  obtain ⟨h₃,h₄⟩ := B.partial_bounds h.nn h.pos hd hc
  have hp := zero_le_one.trans (B.I_one (sdiff_subset (s := U) (t := D)))
  unfold odds liftWeight
  rw [B.I_split hd,volume_rows]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h₁ hp,mul_le_mul_of_nonneg_left h₃
      (by positivity : 0 ≤ (102400*(J:ℝ))^D.card)]
  · linarith only [mul_le_mul_of_nonneg_right h₂ hp,mul_le_mul_of_nonneg_left h₄
      (by positivity : 0 ≤ (J:ℝ)^D.card)]

private theorem small (h : Setup U P n) (hl : Fits U P L R) (hd : D ⊆ U)
    (hc : D.card ≤ 2) (he : ∀ a ∈ D, B.J a = J) (hj : J ≤ U.card) :
    8 * (((D ×ˢ P).card:ℝ)+1) * R ≤ L * (B.partialNorm D * volume (odds U) (D ×ˢ P)) := by
  have hv : 1 ≤ volume (odds U) (D ×ˢ P) :=
    volume_one (fun _ hh => h.nn _ (mem_product.mp hh).2)
  have hi := one_le_mul_of_one_le_of_one_le (B.I_one Subset.rfl) hv
  have hp := hi.trans (B.projected_rates h hd hc he).1
  have hn : 0 ≤ B.partialNorm D := by
    apply sum_nonneg
    intro S hs
    apply mul_nonneg _ (sq_nonneg _)
    exact weight_nn (fun _ hh => h.nn _ (mem_product.mp hh).2) (mem_powerset.mp hs)
  have hk : (102400*(J:ℝ))^D.card ≤ (102400*(U.card+1:ℝ))^2 := by
    have h' : (J:ℝ) ≤ U.card := by exact_mod_cast hj
    apply (pow_le_pow_left₀ (by positivity : 0 ≤ 102400*(J:ℝ))
      (by linarith : 102400*(J:ℝ) ≤ 102400*(U.card+1:ℝ)) D.card).trans
    exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) U.card]) hc
  have ht : 1 ≤ 2 * (102400*(U.card+1:ℝ))^2 * B.partialNorm D :=
    hp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num)) hn)
  have hc' : ((D ×ˢ P).card:ℝ) ≤ (U.card:ℝ)*P.card := by
    rw [card_product,Nat.cast_mul]
    exact_mod_cast Nat.mul_le_mul_right P.card (card_le_card hd)
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hn hv) hl.pos.le)
  calc
    _ ≤ 8 * ((U.card:ℝ)*P.card + 1) * R :=
      mul_le_mul_of_nonneg_right (by linarith) hl.nn
    _ ≤ 8 * ((U.card:ℝ)*P.card + 1) * R *
        (2 * (102400*(U.card+1:ℝ))^2 * B.partialNorm D) :=
      le_mul_of_one_le_right (mul_nonneg (by positivity) hl.nn) ht
    _ = (16 * ((U.card:ℝ)*P.card + 1) * R * (102400*(U.card+1:ℝ))^2) * B.partialNorm D := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hl.small hn

theorem good_bounds (h : Setup U P n) (hl : Fits U P L R)
    (hμ : ∀ Y ∈ (U ×ˢ P).powerset, 0 ≤ μ Y)
    (hd : D ⊆ U) (hc : D.card ≤ 2) (he : ∀ a ∈ D, B.J a = J) (hj : J ≤ U.card)
    (ha : Accurate μ (odds U) (U ×ˢ P) (B.test D) L R) :
    L * B.I U ≤ 8 * (102400*(J:ℝ))^D.card * B.good μ D ∧
      (J:ℝ)^D.card * B.good μ D ≤ 8 * L * B.I U := by
  have hw : ∀ x ∈ U ×ˢ P, 0 ≤ odds U x := fun x hx => (h.bounds x hx).1
  have hh := test_good (separate U D P) (l := charge) (F := B.cut) (G := B.proj D)
    (by rw [split_cells hd]; exact hw) (μ := μ) (by rw [split_cells hd]; exact hμ)
    (by have := h.pos; omega : 0 < 512*n) (h.limit hc) rfl
    (by rw [split_cells hd]; exact ha) hl.pos.le hl.nn (B.small h hl hd hc he hj)
  rw [split_cells hd] at hh
  change L * B.partialNorm D ≤ 4 * volume (odds U) (D ×ˢ P) * B.good μ D ∧
    volume (odds U) (D ×ˢ P) * B.good μ D ≤ 8 * L * B.partialNorm D at hh
  have hv : 0 < volume (odds U) (D ×ˢ P) :=
    zero_lt_one.trans_le (volume_one fun _ hx => h.nn _ (mem_product.mp hx).2)
  obtain ⟨h₁,h₂⟩ := B.projected_rates h hd hc he
  constructor
  · apply le_of_mul_le_mul_right _ hv
    linarith only [mul_le_mul_of_nonneg_left h₁ hl.pos.le,mul_le_mul_of_nonneg_left hh.1
      (by positivity : 0 ≤ (102400*(J:ℝ))^D.card)]
  · apply le_of_mul_le_mul_right _ hv
    linarith only [mul_le_mul_of_nonneg_left h₂ hl.pos.le,mul_le_mul_of_nonneg_left hh.2
      (by positivity : 0 ≤ (J:ℝ)^D.card)]

end Plan
end CoprimeSums.Rough
