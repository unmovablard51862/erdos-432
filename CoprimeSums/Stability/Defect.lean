module

public import CoprimeSums.Stability.Peaks

/-!
# Permanent residue obstructions

A class occupied by both −A and B is exceptional, as is a class
occupied by neither of them. We count these classes using the
infinite sets, even when the samples omit their representatives.
-/

@[expose] public section

open Filter Finset Real CoprimeSums.Upper
open scoped Pointwise Classical

namespace CoprimeSums

/-- Residues occupied by both −A and B, or by neither. -/
noncomputable def unsplit (A B : Set ℕ) (p : ℕ) :=
  (range p).filter fun i => (i ∈ negClasses A p ↔ ∃ b ∈ B, b % p = i)

/-- Absolute error from half the classes for −A, plus the proportion
of classes where −A and B fail to partition the residues. -/
noncomputable def defect (A B : Set ℕ) (p : ℕ) : ℝ :=
  |1 - 2 * (negClasses A p).card / (p:ℝ)| + (unsplit A B p).card / (p:ℝ)

theorem defect_nn (A B : Set ℕ) (p : ℕ) : 0 ≤ defect A B p := by
  unfold defect
  positivity

namespace Stability

variable {A B : Set ℕ} {p i x : ℕ}

private theorem overlap (h : (A+B).Pairwise Nat.Coprime) (hp : Nat.Prime p)
    (ha : p ≤ side A x) (hi : ∃ b ∈ B, b % p = i) :
    freq (part A 0 x) (residue 0 0 p) i ≤ 1 / (p:ℝ) := by
  obtain ⟨b,hb,rfl⟩ := hi
  have hu : ((part A 0 x).filter fun a => residue 0 0 p a = b%p).card ≤ 1 := by
    rw [card_le_one]
    intro a h₁ c h₂
    obtain ⟨ha₁,he₁⟩ := mem_filter.mp h₁
    obtain ⟨ha₂,he₂⟩ := mem_filter.mp h₂
    have h₃ : p ∣ a+b := by
      simpa using dvd_of_residue hp (X := 0) (s := 0) (a := a) (b := b) (by simpa using he₁)
    have h₄ : p ∣ c+b := by
      simpa using dvd_of_residue hp (X := 0) (s := 0) (a := c) (b := b) (by simpa using he₂)
    by_contra hne
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,h₃,h₄⟩) (h
      (Set.add_mem_add (part_sub A x ha₁) hb) (Set.add_mem_add (part_sub A x ha₂) hb)
      (by omega))
  apply div_le_div₀ (by norm_num) (by exact_mod_cast hu) (by exact_mod_cast hp.pos)
  exact_mod_cast ha

private theorem one_class (h : (A+B).Pairwise Nat.Coprime) (hp : Nat.Prime p)
    (ha : p ≤ side A x) (hi : i ∈ unsplit A B p) :
    (1 / (p:ℝ))^2 ≤
      (freq (part A 0 x) (residue 0 0 p) i - target p (negClasses A p) i)^2 +
      (freq (part B 0 x) (· % p) i - target p (range p \ negClasses A p) i)^2 := by
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  by_cases hm : i ∈ negClasses A p
  · apply le_add_of_le_of_nonneg _ (sq_nonneg _)
    rw [target,ite_eq_left hm,← neg_sq (freq _ _ _ - _),neg_sub]
    apply pow_le_pow_left₀ (by positivity)
    have ht := overlap h hp ha (he.mp hm)
    simp only [div_eq_mul_inv] at ht ⊢
    linarith
  · apply le_add_of_nonneg_of_le (sq_nonneg _) _
    have hz : freq (part B 0 x) (· % p) i = 0 := by
      apply freq_zero
      intro h'
      obtain ⟨b,hb,he'⟩ := mem_image.mp h'
      exact hm (he.mpr ⟨b,part_sub B x hb,he'⟩)
    rw [hz,target,ite_eq_left (mem_sdiff.mpr ⟨hi,hm⟩),zero_sub,neg_sq]
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by norm_num) hp'.le) _

theorem unsplit_le (h : (A+B).Pairwise Nat.Coprime) (hp : Nat.Prime p)
    (ha : p ≤ side A x) :
    (unsplit A B p).card / (p:ℝ) ≤ splitError A B x p := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  calc
    _ = (p:ℝ) * ∑ _i ∈ unsplit A B p, (1 / (p:ℝ))^2 := by
      rw [sum_const,nsmul_eq_mul]
      field_simp
    _ ≤ _ := by
      unfold splitError deviation distSq
      rw [← sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ hp'.le
      exact (sum_le_sum fun i hi => one_class h hp ha hi).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
          (fun i _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)))

theorem defect_bound (h : (A+B).Pairwise Nat.Coprime) (hp : Nat.Prime p)
    (ha : p ≤ side A x) :
    (defect A B p)^2 ≤ 4 * min 1 (splitError A B x p) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  let u : ℝ := |1 - 2 * (negClasses A p).card / (p:ℝ)|
  let v : ℝ := (unsplit A B p).card / (p:ℝ)
  have hu : u ≤ 1 := by
    have hs : (negClasses A p).card ≤ p := (card_le_card (negClasses_sub A p)).trans_eq (card_range p)
    have hs' : 2 * (negClasses A p).card / (p:ℝ) ≤ 2 := by
      rw [div_le_iff₀ hp']
      gcongr
    apply abs_le.mpr
    constructor
    · linarith
    · exact sub_le_self _ (by positivity)
  have hv : v ≤ 1 := (div_le_one hp').mpr (by
    exact_mod_cast (show (unsplit A B p).card ≤ p from
      (card_filter_le _ _).trans_eq (card_range p)))
  have h₀ : 0 ≤ v := by unfold v; positivity
  have h₁ : 0 ≤ u := abs_nonneg _
  have h₂ : u^2 ≤ splitError A B x p := by
    unfold u
    rw [sq_abs]
    exact classes_error (hp.pos.trans_le ha) hp B
  have h₃ : v ≤ splitError A B x p := unsplit_le h hp ha
  change (u+v)^2 ≤ _
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
  exact le_min (by nlinarith) (by nlinarith [sq_nonneg (u-v)])

end Stability
end CoprimeSums
