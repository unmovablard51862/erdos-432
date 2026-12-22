module

public import CoprimeSums.Uniform.Step

/-!
# Passing to two infinite sets

Columns can grow much more slowly than rows. If a column count ever
became permanent, its finite set would eventually fit below the row count
and the next width threshold would be passed. This forces another column.
-/

@[expose] public section

open Filter Finset
open scoped Pointwise

namespace CoprimeSums

namespace Uniform

structure Run (F : Windows) where
  s : ℕ → Stage F
  step : ∀ i, (s i).Step (s (i+1))

namespace Run

theorem exists_run (F : Windows) : Nonempty (Run F) := by
  obtain ⟨s₀⟩ := Stage.start F
  choose next hn using (Stage.advance (F := F))
  let s := Nat.rec (motive := fun _ => Stage F) s₀ fun _ q => next q
  exact ⟨s,fun i => hn (s i)⟩

variable {F : Windows} (R : Run F)

def A : Set ℕ := {a | ∃ i, a ∈ (R.s i).A}
def B : Set ℕ := {b | ∃ i, b ∈ (R.s i).B}

theorem monoA : Monotone fun i => (R.s i).A :=
  monotone_nat_of_le_succ fun i => (R.step i).rows

theorem monoB : Monotone fun i => (R.s i).B :=
  monotone_nat_of_le_succ fun i => (R.step i).cols

theorem countA : StrictMono fun i => (R.s i).A.card :=
  strictMono_nat_of_lt_succ fun i => Nat.lt_of_succ_le (R.step i).plus.ge

theorem countB (r : ℕ) : ∃ i, r ≤ (R.s i).B.card := by
  induction r with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ r ih =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨l,hl⟩ := eventually_atTop.1 (F.ready_late (r+1))
    let j := i + l + (R.s i).B.sup id
    have ha : j ≤ (R.s j).A.card := R.countA.id_le j
    have hb : (R.s i).B ⊆ (R.s j).B := R.monoB (show i ≤ j by unfold j; omega)
    by_cases h : r < (R.s j).B.card
    · exact ⟨j,h⟩
    have he := eq_of_subset_of_card_le hb (by omega)
    have hc : (R.s j).Can := by
      constructor
      · intro b hbj
        have hs : b ≤ (R.s i).B.sup id := le_sup (f := id) (he.symm ▸ hbj)
        unfold j at ha ⊢
        omega
      · have hs := card_le_card hb
        rw [show (R.s j).B.card = r by omega]
        exact hl _ (le_trans (show l ≤ j by unfold j; omega) ha)
    exact ⟨j+1,(hi.trans (card_le_card hb)).trans_lt ((R.step j).grow hc)⟩

theorem infiniteA : R.A.Infinite := by
  intro hf
  let i := R.A.ncard + 1
  have hs : ((R.s i).A : Set ℕ) ⊆ R.A := fun _ ha => ⟨i,ha⟩
  have he := Set.ncard_le_ncard hs hf
  rw [Set.ncard_coe_finset] at he
  exact (Nat.not_succ_le_self _) ((R.countA.id_le i).trans he)

theorem infiniteB : R.B.Infinite := by
  intro hf
  obtain ⟨i,hi⟩ := R.countB (R.B.ncard+1)
  have hs : ((R.s i).B : Set ℕ) ⊆ R.B := fun _ hb => ⟨i,hb⟩
  have he := Set.ncard_le_ncard hs hf
  rw [Set.ncard_coe_finset] at he
  exact (Nat.not_succ_le_self _) (hi.trans he)

private theorem common {a b c d : ℕ} (ha : a ∈ R.A) (hb : b ∈ R.B)
    (hc : c ∈ R.A) (hd : d ∈ R.B) :
    ∃ i, a ∈ (R.s i).A ∧ b ∈ (R.s i).B ∧ c ∈ (R.s i).A ∧ d ∈ (R.s i).B := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  obtain ⟨k,hk⟩ := hc
  obtain ⟨l,hl⟩ := hd
  refine ⟨i+j+k+l,?_,?_,?_,?_⟩
  · exact (R.monoA (show i ≤ i+j+k+l by omega) : (R.s i).A ⊆ _) hi
  · exact (R.monoB (show j ≤ i+j+k+l by omega) : (R.s j).B ⊆ _) hj
  · exact (R.monoA (show k ≤ i+j+k+l by omega) : (R.s k).A ⊆ _) hk
  · exact (R.monoB (show l ≤ i+j+k+l by omega) : (R.s l).B ⊆ _) hl

theorem pair : CoprimePair R.A R.B := by
  refine ⟨R.infiniteA,R.infiniteB,?_,?_⟩
  · rintro x ⟨a,ha,b,hb,rfl⟩ y ⟨c,hc,d,hd,rfl⟩ hne
    obtain ⟨i,h₁,h₂,h₃,h₄⟩ := R.common ha hb hc hd
    change a + b ≠ c + d at hne
    exact (R.s i).good.pair a h₁ b h₂ c h₃ d h₄ (by omega)
  · intro a ha b hb c hc d hd he
    obtain ⟨i,h₁,h₂,h₃,h₄⟩ := R.common ha hb hc hd
    exact (R.s i).good.unique h₁ h₂ h₃ h₄ he

end Run
end Uniform
end CoprimeSums
