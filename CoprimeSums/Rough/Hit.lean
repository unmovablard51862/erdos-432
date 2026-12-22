module

public import CoprimeSums.Rough.Probability
public import CoprimeSums.Weights

/-!
# A uniform chance of a hit in each group

We use a deliberately small rational constant. The important feature
is that it is positive and independent of the number of groups.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CoprimeSums.Rough

noncomputable def chance : ℝ := 1 / 10^16

theorem chance_pos : 0 < chance := by unfold chance; positivity

def clearAt (P : Finset ℕ) (a : ℕ) : Set (Finset Cell) := {Y | Disjoint ({a} ×ˢ P) Y}

def someClear (P H : Finset ℕ) : Set (Finset Cell) := ⋃ a ∈ H, clearAt P a

namespace Plan

variable {U P H : Finset ℕ} {n : ℕ} {μ : Finset Cell → ℝ} {L R : ℝ}
    (B : Plan (bias U.card) P U n)

noncomputable def weighted (μ : Finset Cell → ℝ) (Y : Finset Cell) :=
  μ Y * poly (odds U) (U ×ˢ P) B.cut Y ^ 2

theorem total_eq (μ : Finset Cell → ℝ) :
    B.total μ = ∑ Y ∈ (U ×ˢ P).powerset, B.weighted μ Y := by
  simp [total,meanSq,pin,weighted]

private theorem single (μ : Finset Cell → ℝ) (a : ℕ) :
    mass (U ×ˢ P).powerset (B.weighted μ) (clearAt P a) = B.good μ {a} := by
  unfold mass good goodMass weighted
  exact sum_congr rfl fun Y _ => by simp [clearAt]

private theorem double (μ : Finset Cell → ℝ) (a b : ℕ) :
    mass (U ×ˢ P).powerset (B.weighted μ) (clearAt P a ∩ clearAt P b) = B.good μ {a,b} := by
  unfold mass good goodMass weighted
  apply sum_congr rfl
  intro Y _
  have he : ({a,b} : Finset ℕ) = {a} ∪ {b} := by simp
  simp only [he,union_product,disjoint_union_left,Set.mem_inter_iff,clearAt,Set.mem_ofPred_eq]

theorem hit (h : Setup U P n) (hl : Fits U P L R)
    (hμ : ∀ Y ∈ (U ×ˢ P).powerset, 0 ≤ μ Y)
    (hh : H.Nonempty) (hu : H ⊆ U) (he : ∀ a ∈ H, B.J a = H.card)
    (ht : Accurate μ (odds U) (U ×ˢ P) B.cut L R)
    (ha : ∀ D ⊆ H, D.card ≤ 2 → Accurate μ (odds U) (U ×ˢ P) (B.test D) L R) :
    chance * B.total μ ≤ mass (U ×ˢ P).powerset (B.weighted μ) (someClear P H) := by
  obtain ⟨h₁,h₂⟩ := B.total_bounds h hl ht
  have hp : 0 ≤ B.total μ := by
    have := le_mul_of_one_le_right hl.pos.le (B.I_one Subset.rfl)
    linarith [hl.pos]
  have hs (a : ℕ) (ha' : a ∈ H) :
      B.total μ / 1638400 ≤ H.card * mass (U ×ˢ P).powerset (B.weighted μ) (clearAt P a) := by
    have hd : ({a}:Finset ℕ) ⊆ H := singleton_subset_iff.mpr ha'
    have ht' := (B.good_bounds h hl hμ (hd.trans hu) (by simp)
      (fun _ h' => he _ (hd h')) (card_le_card hu) (ha _ hd (by simp))).1
    rw [card_singleton,pow_one] at ht'
    rw [B.single]
    linarith
  have hd (a : ℕ) (ha' : a ∈ H) (b : ℕ) (hb : b ∈ H) (hne : a ≠ b) :
      (H.card:ℝ)^2 * mass (U ×ˢ P).powerset (B.weighted μ) (clearAt P a ∩ clearAt P b) ≤
        32 * B.total μ := by
    have hs' : ({a,b}:Finset ℕ) ⊆ H := insert_subset ha' (singleton_subset_iff.mpr hb)
    have hh' : ({a,b}:Finset ℕ).card = 2 := by simp [hne]
    have ht' := (B.good_bounds h hl hμ (hs'.trans hu) hh'.le
      (fun _ h' => he _ (hs' h')) (card_le_card hu) (ha _ hs' hh'.le)).2
    rw [hh'] at ht'
    rw [B.double]
    linarith
  have hw : ∀ Y ∈ (U ×ˢ P).powerset, 0 ≤ B.weighted μ Y :=
    fun Y hY => mul_nonneg (hμ _ hY) (sq_nonneg _)
  apply le_trans _ (mass_union (clearAt P) (u := 1/1000000000) (by norm_num)
    (by norm_num) (by positivity) hh hw hs hd)
  unfold chance
  linarith

end Plan
end CoprimeSums.Rough
