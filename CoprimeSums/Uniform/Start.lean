module

public import CoprimeSums.Uniform.Windows

/-!
# Starting the infinite construction

The four entries of the initial rectangle are 3, 5, 11 and 13.
At a sufficiently late fixed index we can first add as many rows as we
need. This avoids any requirement on the early values of the target.
-/

@[expose] public section

open Filter Finset

namespace CoprimeSums.Uniform

/-- All but possibly one column already lie below the number of rows. -/
def Short (B : Finset ℕ) (k : ℕ) : Prop :=
  ∃ C ⊆ B, B.card ≤ C.card + 1 ∧ ∀ b ∈ C, b ≤ k

theorem Short.mono {B : Finset ℕ} {k l : ℕ} (h : Short B k) (hl : k ≤ l) :
    Short B l := by
  obtain ⟨C,h₁,h₂,h₃⟩ := h
  exact ⟨C,h₁,h₂,fun b hb => (h₃ b hb).trans hl⟩

structure Stage (F : Windows) where
  A : Finset ℕ
  B : Finset ℕ
  good : Rect A B
  many : 100000000 ≤ A.card
  two : 2 ≤ B.card
  shape : B.card ≤ A.card
  smallA : F.Small (A.card * B.card) A
  smallB : F.Small (A.card * B.card) B
  ready : F.Ready A.card B.card
  bound : ∀ a ∈ A, a ≤ F.Z (A.card * B.card)
  short : Short B A.card

namespace Stage

variable {F : Windows}

private theorem seed {k : ℕ} (hk : 100000000 ≤ k) (hw : F.Ready k 2)
    (n : ℕ) (hn : 2 ≤ n) (hnk : n ≤ k) :
    ∃ A : Finset ℕ, A.card = n ∧ Rect A {2,10} ∧ F.Small (k*2) A ∧
      ∀ a ∈ A, a ≤ F.Z (k*2) := by
  have hx := (hw.fit (show k ≤ k*2 by omega)).trans (F.width _)
  have ht := F.X_top (k*2)
  have hz := F.endpt (k*2)
  induction n,hn using Nat.le_induction with
  | base =>
    refine ⟨{1,3},by decide,by constructor <;> decide,?_,?_⟩
    · simp only [Windows.Small,forall_mem_insert,mem_singleton,forall_eq]
      omega
    · simp only [forall_mem_insert,mem_singleton,forall_eq]
      omega
  | succ n hn ih =>
    obtain ⟨A,ha,hr,hs,hb⟩ := ih (by omega)
    have hc : ({2,10} : Finset ℕ).card = 2 := by decide
    have hs' : F.Small (k*2) {2,10} := by
      simp only [Windows.Small,forall_mem_insert,mem_singleton,forall_eq]
      omega
    obtain ⟨x,_,hx',hno,hr',hs''⟩ := Windows.add_row (u := k*2) hr (by omega)
      (by decide) (by omega) (by omega) hs hs' hk (by omega) (by rw [hc]; exact hw)
    refine ⟨insert x A,by rw [card_insert_of_notMem hno,ha],hr',hs'',?_⟩
    simpa only [forall_mem_insert] using And.intro hx' hb

theorem start (F : Windows) : Nonempty (Stage F) := by
  obtain ⟨k,hk,hw⟩ := ((eventually_ge_atTop 100000000).and (F.ready_late 2)).exists
  obtain ⟨A,ha,hr,hs,hb⟩ := seed hk hw k (by omega) le_rfl
  have hc : ({2,10} : Finset ℕ).card = 2 := by decide
  have hx := (hw.fit (show k ≤ k*2 by omega)).trans (F.width _)
  have ht := F.X_top (k*2)
  refine ⟨⟨A,{2,10},hr,by omega,by omega,by omega,by rwa [ha,hc],?_,
    by rwa [ha,hc],by rwa [ha,hc],?_⟩⟩
  · rw [ha,hc]
    simp only [Windows.Small,forall_mem_insert,mem_singleton,forall_eq]
    omega
  · refine ⟨{2,10},Subset.rfl,by omega,?_⟩
    simp only [forall_mem_insert,mem_singleton,forall_eq]
    omega

end Stage
end CoprimeSums.Uniform
