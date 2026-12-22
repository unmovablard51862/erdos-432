module

public import CoprimeSums.Uniform.Start

/-!
# One step of the construction

At a stage with k rows and r columns, add a column if all existing
columns are at most k and the widths are ready for r+1 columns.
Then add a row. The index for both operations is k times the updated
number of columns.
-/

@[expose] public section

open Finset

namespace CoprimeSums.Uniform.Stage

variable {F : Windows} (s : Stage F)

def Can := (∀ b ∈ s.B, b ≤ s.A.card) ∧ F.Ready s.A.card (s.B.card+1)

def index (t : Stage F) := s.A.card * t.B.card

structure Step (t : Stage F) : Prop where
  rows : s.A ⊆ t.A
  cols : s.B ⊆ t.B
  plus : t.A.card = s.A.card + 1
  slow : t.B.card ≤ s.B.card + 1
  grow : s.Can → s.B.card < t.B.card
  below : ∀ a ∈ t.A, a ≤ F.Z (s.index t)
  row : ∀ a ∈ t.A, a ∉ s.A → F.X (s.index t) ≤ a
  col : ∀ b ∈ t.B, b ∉ s.B → F.X (s.index t) ≤ b

private structure Update (D : Finset ℕ) : Prop where
  sub : s.B ⊆ D
  slow : D.card ≤ s.B.card+1
  grow : s.Can → s.B.card < D.card
  ready : F.Ready s.A.card D.card
  short : Short D s.A.card
  good : Rect s.A D
  small : F.Small (s.A.card * D.card) D
  col : ∀ b ∈ D, b ∉ s.B → F.X (s.A.card * D.card) ≤ b

private theorem update : ∃ D : Finset ℕ, s.Update D := by
  by_cases h : s.Can
  · have hs := s.many
    have hr := s.two
    have hp := s.shape
    let u := s.A.card * (s.B.card+1)
    have hu : s.A.card ≤ u := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hun : s.A.card * s.B.card ≤ u := Nat.mul_le_mul_left _ (Nat.le_succ _)
    obtain ⟨b,hx,hno,hg,hb⟩ := Windows.add_column s.good (card_pos.mp (by omega)) hr hu
      (hp.trans hu) (s.smallA.mono hun) (s.smallB.mono hun) (hs.trans hu)
    have hc := card_insert_of_notMem hno
    refine ⟨insert b s.B,subset_insert _ _,hc.le,fun _ => by omega,
      by rw [hc]; exact h.2,⟨s.B,subset_insert _ _,hc.le,h.1⟩,hg,by rw [hc]; exact hb,?_⟩
    intro d hd hd'
    rw [hc,(mem_insert.mp hd).resolve_right hd']
    exact hx
  · exact ⟨s.B,Subset.rfl,Nat.le_succ _,fun hh => (h hh).elim,s.ready,s.short,
      s.good,s.smallB,fun _ hd hno => (hno hd).elim⟩

theorem advance : ∃ t : Stage F, s.Step t := by
  obtain ⟨D,hd⟩ := s.update
  have hinc := card_le_card hd.sub
  have hs := s.many
  have hr := s.two.trans hinc
  have hp := hd.slow.trans (Nat.succ_le_succ s.shape)
  let u := s.A.card * D.card
  have hu : s.A.card ≤ u := Nat.le_mul_of_pos_right _ (by omega)
  have hv : D.card ≤ u := Nat.le_mul_of_pos_left _ (by omega)
  have hun : s.A.card * s.B.card ≤ u := Nat.mul_le_mul_left _ hinc
  obtain ⟨x,hx,hy,hno,hg,hb⟩ := Windows.add_row hd.good (by omega) (card_pos.mp (by omega))
    hu hv (s.smallA.mono hun) hd.small hs hu hd.ready
  have hc := card_insert_of_notMem hno
  have hnext : s.A.card ≤ (insert x s.A).card := by omega
  have hn : u ≤ (insert x s.A).card * D.card := Nat.mul_le_mul_right _ hnext
  have hbound : ∀ a ∈ insert x s.A, a ≤ F.Z u := by
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact hy
    · exact (s.bound a ha).trans (F.stop hun)
  let t : Stage F := ⟨insert x s.A,D,hg,hs.trans hnext,hr,by omega,hb.mono hn,hd.small.mono hn,
    hd.ready.mono hnext,fun a ha => (hbound a ha).trans (F.stop hn),hd.short.mono hnext⟩
  refine ⟨t,subset_insert _ _,hd.sub,hc,hd.slow,hd.grow,hbound,?_,hd.col⟩
  intro a ha ha'
  exact ((mem_insert.mp ha).resolve_right ha').symm ▸ hx

end CoprimeSums.Uniform.Stage
