module

public import CoprimeSums.Selection

/-!
# From finite pools of translations to infinite coprime sumsets

The rows and columns need not come from the same stages. After selecting a
row we wait for a stage of positive probability for every selected shift
together. The next row starts strictly after that stage.
-/

@[expose] public section

open Set

namespace CoprimeSums

/-- The members of C making all the shifts in s prime. -/
def passing (s C : Finset ℕ) : Finset ℕ :=
  C.filter fun b => ∀ a ∈ s, Nat.Prime (a + b)

@[simp] theorem mem_passing {b : ℕ} {s C : Finset ℕ} :
    b ∈ passing s C ↔ b ∈ C ∧ b ∈ joint s :=
  Finset.mem_filter

/-- H comprises the shift blocks. U records the shifts available so far.
C is the set of translations retained after removing residue classes.
The distribution is used to select patterns and need not be supported on C. -/
structure BasePool (event : ℕ → Set ℕ) where
  H : ℕ → Finset ℕ
  U : ℕ → Finset ℕ
  C : ℕ → Finset ℕ
  T : ℕ → ℕ
  N : ℕ → ℕ
  μ : ℕ → Law
  hit : ∃ δ : ℝ, 0 < δ ∧ ∀ i, ∀ n ≥ i, δ ≤ (μ n).mass (hitsOf event (H i))
  hist : ∀ {i j}, i ≤ j → H i ⊆ U j
  nested : Monotone U
  row : ∀ i, ∀ a ∈ H i, T i < a
  bound : ∀ i, ∀ a ∈ U i, 2 * a < N i
  cols : ∀ i, ∀ a ∈ U i, ∀ b ∈ C i, 2 * a < b ∧ b ≤ 2 * N i
  gap : ∀ {i j}, i < j → 4 * N i < T j
  lower : ∀ {i j}, j < i → ∀ a ∈ H i, ∀ b ∈ C j, ∀ p, Nat.Prime p →
    p ≤ T i → ¬p ∣ a + b

structure Pool (f : ℕ → ℕ) extends BasePool primeAt where
  rich : ∀ i, ∀ s ⊆ U i, 1 ≤ (i : ℝ) * (μ i).mass (joint s) →
    f (3 * N i) + 1 ≤ (passing s (C i)).card

namespace BasePool

variable {event : ℕ → Set ℕ} (P : BasePool event)

structure Choice where
  r : ℕ
  c : ℕ
  a : ℕ
  s : Finset ℕ
  rc : r ≤ c
  row : a ∈ P.H r
  mem : a ∈ s
  used : s ⊆ P.U c
  pos : 1 ≤ (c : ℝ) * (P.μ c).mass (jointOf event s)
  large : ¬ Small event P.H P.μ (jointOf event s)

private theorem advance {s : Finset ℕ} (h : ¬ Small event P.H P.μ (jointOf event s))
    (m : ℕ) (sub : ∀ k ≥ m, s ⊆ P.U k) :
    ∃ q : P.Choice, m ≤ q.r ∧ s ⊆ q.s := by
  obtain ⟨r,hr,a,ha,hs⟩ := extend h m
  rw [← joint_insert] at hs
  obtain ⟨c,hc,hp⟩ := positive_late hs r
  have hu : insert a s ⊆ P.U c := Finset.insert_subset
    (P.hist hc ha) (sub c (hr.trans hc))
  exact ⟨⟨r,c,a,insert a s,hc,ha,Finset.mem_insert_self _ _,hu,hp,hs⟩,hr,
    Finset.subset_insert _ _⟩

theorem chain :
    ∃ D : ℕ → P.Choice, (∀ i, (D i).c < (D (i+1)).r) ∧ Monotone (fun i => (D i).s) := by
  obtain ⟨δ,hδ,hh⟩ := P.hit
  have h : ¬ Small event P.H P.μ (jointOf event ∅) := by rw [joint_empty]; exact large_univ hδ hh
  obtain ⟨q, _, _⟩ := P.advance h 0 (fun _ _ => Finset.empty_subset _)
  have next (w : P.Choice) : ∃ v : P.Choice, w.c < v.r ∧ w.s ⊆ v.s :=
    P.advance w.large (w.c+1) (fun _ hk => w.used.trans (P.nested (by omega)))
  choose g hg hg' using next
  let D : ℕ → P.Choice := Nat.rec q (fun _ x => g x)
  exact ⟨D, fun i => hg (D i), monotone_nat_of_le_succ (fun i => hg' (D i))⟩

end BasePool

namespace Pool

variable {f : ℕ → ℕ} (P : Pool f)

include P in
/-- The extraction theorem has no number-theory hypotheses beyond the pool. -/
theorem toPeaks : Peaks f := by
  obtain ⟨D,hc,hs⟩ := P.chain
  have hr : StrictMono (fun i => (D i).r) :=
    strictMono_nat_of_lt_succ (fun i => (D i).rc.trans_lt (hc i))
  have cross {i j : ℕ} (h : i < j) : (D i).c < (D j).r :=
    (hc i).trans_le (hr.monotone (Nat.succ_le_of_lt h))
  have rich (i : ℕ) := P.rich (D i).c (D i).s (D i).used (D i).pos
  apply Grid.toPeaks (f := f)
  refine {
    a := fun i => (D i).a
    B := fun i => passing (D i).s (P.C (D i).c)
    T := fun i => P.T (D i).r
    N := fun i => P.N (D i).c
    row := fun i => ⟨P.row _ _ (D i).row, P.bound _ _ ((D i).used (D i).mem)⟩
    cols := fun i b hb => P.cols _ _ ((D i).used (D i).mem) _ (mem_passing.mp hb).1
    gap := fun h => P.gap (cross h)
    nonempty := fun i => Finset.card_pos.mp (lt_of_lt_of_le (Nat.succ_pos _) (rich i))
    high := ?_
    within := ?_
    lower := ?_
    count := fun i => (Nat.le_succ _).trans (rich i)
  }
  · intro i j h b hb
    have ha : (D i).a ∈ (D j).s := hs h (D i).mem
    exact Grid.high_prime (P.cols _ _ ((D j).used (D j).mem) _ (mem_passing.mp hb).1).1
      ((mem_passing.mp hb).2 _ ha)
  · intro i j k hi hk b hb d hd
    exact Grid.within_prime ((mem_passing.mp hb).2 _ (hs hi (D i).mem))
      ((mem_passing.mp hd).2 _ (hs hk (D k).mem))
  · intro i j h b hb
    exact P.lower (cross h) _ (D i).row b (mem_passing.mp hb).1

end Pool
end CoprimeSums
