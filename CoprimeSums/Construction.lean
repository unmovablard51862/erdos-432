module

public import CoprimeSums.Reserve

/-!
# The infinite construction

At each step the old rows and every retained column must be kept, since we
do not yet know which finite patterns will recur. The size of the next block
is fixed before we choose the current endpoint. This permits a cutoff large
enough for the next application of the product estimate.
-/

@[expose] public section

open Finset Filter

namespace CoprimeSums

variable {J f : ℕ → ℕ} {δ : ℝ} {i : ℕ}

private def budget (k : ℕ) := 2 * 2^k

private def room (k : ℕ) := 2^(8 * budget k) + k + 1

private structure Frame (J : ℕ → ℕ) (i : ℕ) where
  F : Family J i
  O : Finset ℕ
  T : ℕ
  space : room (F.U.card + J i) ≤ T
  old : 2 * O.card ≤ T
  bound : ∀ a ∈ F.U, a ≤ T
  ready : Ready T F.U O

private def start (J : ℕ → ℕ) : Frame J 0 where
  F := Family.empty J
  O := ∅
  T := room (J 0)
  space := by simp [Family.empty]
  old := by simp
  bound := by simp [Family.empty]
  ready := ready_empty _

private abbrev Requirement := ℕ → ℕ → Finset ℕ → Finset ℕ → Finset ℕ → Prop

private def single (f : ℕ → ℕ) : Requirement :=
  fun _ N _ C s => f (3*N) + 1 ≤ (passing s C).card

/-- A batch condition asserted for a fixed stage and a fixed pattern. -/
abbrev Witness := ℕ → Finset ℕ → Finset ℕ → Finset ℕ → Prop

/-- Every large pattern with two or more shifts has a batch of its own. -/
def Supplies {event : ℕ → Set ℕ} (R : Witness) (P : BasePool event) : Prop :=
  ∀ i, ∀ s ⊆ P.U i, 1 ≤ (i : ℝ) * (P.μ i).mass (jointOf event s) →
    1 < s.card → ∃ D ⊆ P.C i, R i (P.U i) s D

abbrev HasBatches (K : Tests) (g f : ℕ → ℕ) (P : BasePool primeAt) : Prop :=
  Supplies (Batch K g f) P

private def batches (R : Witness) : Requirement :=
  fun i _ U C s => 1 < s.card → ∃ D ⊆ C, R i U s D

/-- Input for one step of the infinite construction. Each heavy pattern
must be available with arbitrarily large pre-sieve cutoffs. -/
def SupplyLaws (J : ℕ → ℕ) (event : ℕ → Set ℕ) (δ : ℝ) (R : Witness) : Prop :=
  ∀ i, ∀ F : Family J (i+1), Admissible F.U →
    ∃ μ : Law, (∀ j ≤ i, δ ≤ μ.mass (hitsOf event (F.H j))) ∧
      ∀ s ⊆ F.U, 1 ≤ (i:ℝ) * μ.mass (jointOf event s) → 1 < s.card →
        CanPlace F.U (R i F.U s)

variable {event : ℕ → Set ℕ}

private structure Move (event : ℕ → Set ℕ) (R : Requirement) (δ : ℝ) (q : Frame J i) where
  next : Frame J (i+1)
  C : Finset ℕ
  N : ℕ
  μ : Law
  same : ∀ j < i, next.F.H j = q.F.H j
  more : q.F.U ⊆ next.F.U
  prior : q.O ⊆ next.O
  kept : C ⊆ next.O
  grow : q.T ≤ next.T
  gap : 4*N < next.T
  hit : ∀ j ≤ i, δ ≤ μ.mass (hitsOf event (next.F.H j))
  row : ∀ a ∈ next.F.H i, q.T < a
  bound : ∀ a ∈ next.F.U, 2*a < N
  cols : ∀ a ∈ next.F.U, ∀ b ∈ C, 2*a < b ∧ b ≤ 2*N
  lower : ∀ a ∈ next.F.H i, ∀ b ∈ q.O, ∀ p, Nat.Prime p → p ≤ q.T → ¬p ∣ a + b
  rich : ∀ s ⊆ next.F.U, 1 ≤ (i : ℝ) * μ.mass (jointOf event s) →
    R i N next.F.U C s

private theorem make_move (hJ : ∀ i, 0 < J i) (hs : FiniteSieve J δ)
    (hf : Target f) (q : Frame J i) : Nonempty (Move primeAt (single f) δ q) := by
  let D := budget (q.F.U.card + J i)
  have hd : 0 < D := by unfold D budget; positivity
  have ht : 2^(8*D) ≤ q.T :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans q.space)
  obtain ⟨B⟩ := q.ready.grow (J i)
  have hpos : ∀ a ∈ B.X, 0 < a := fun a ha => Nat.zero_lt_of_lt (B.large a ha)
  have hdis : Disjoint q.F.U B.X := disjoint_left.mpr
    fun a ha ha' => (B.large a ha').not_ge (q.bound a ha)
  let F := q.F.push B.X B.size hpos hdis
  have hsize : F.U.card = q.F.U.card + J i := by
    change (q.F.U ∪ B.X).card = _
    rw [card_union_of_disjoint hdis, B.size]
  have hroom : F.U.card + 1 ≤ q.T := by
    rw [hsize]
    apply le_trans _ q.space
    exact Nat.add_le_add_right (Nat.le_add_left _ _) _
  have ha : Admissible F.U := B.admissible (Nat.le_of_succ_le hroom)
  obtain ⟨d,hs'⟩ := hs i F ha q.T
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hf (d+2+8*D))
  let R := room (F.U.card + J (i+1))
  obtain ⟨N,hN,μ,hhit,hμ⟩ :=
    hs' (max (m + q.T + R + 2 * F.U.sup id + 1) (2^i))
  have hNi := le_of_max_le_right hN
  replace hN := le_of_max_le_left hN
  have hbound : ∀ a ∈ F.U, 2*a < N := by
    intro a h
    have : a ≤ F.U.sup id := Finset.le_sup (f := id) h
    omega
  have hstep : 8 * N < 2 ^ scale N := scale_cut N
  have hT : q.T ≤ N := by omega
  have hD : 2 * F.U.powerset.card ≤ D := by
    rw [card_powerset, hsize]
    exact le_rfl
  let S := window q.T (2 ^ scale N)
  have hp : ∀ p ∈ S, 2 * q.O.card < p ∧ D < p := by
    intro p h
    have hz := (mem_window.mp h).2.2
    have : 8 * D < 2 ^ (8 * D) := Nat.lt_two_pow_self
    exact ⟨q.old.trans_lt hz, by omega⟩
  obtain ⟨C,hsub,hav,hpass⟩ := thin S q.O F.U (candidates q.T N F.U) hD hp
  have hcols : ∀ b ∈ C, N < b ∧ b ≤ 2*N :=
    fun b hb => (mem_candidates.mp (hsub hb)).1
  have hcard : C.card ≤ N := by
    have hc := card_le_card (hsub.trans (filter_subset _ _))
    rw [Nat.card_Ioc] at hc
    omega
  let q' : Frame J (i+1) := {
    F := F
    O := q.O ∪ C
    T := 2 ^ scale N
    space := show R ≤ 2 ^ scale N by omega
    old := by
      have := card_union_le q.O C
      have := q.old
      omega
    bound := by
      intro a ha
      have := hbound a ha
      omega
    ready := B.ready_next (hJ i) hroom (fun b hb => (mem_candidates.mp (hsub hb)).2) hav
  }
  have hnew : q'.F.H i = B.X := by simp [q', F, Family.push]
  refine ⟨{
    next := q'
    C := C
    N := N
    μ := μ
    same := fun j hj => by simp [q', F, Family.push, hj.ne]
    more := subset_union_left
    prior := subset_union_left
    kept := subset_union_right
    grow := show q.T ≤ 2 ^ scale N by omega
    gap := show 4 * N < 2 ^ scale N by omega
    hit := hhit
    row := by rw [hnew]; exact B.large
    bound := hbound
    cols := fun a ha b hb => ⟨(hbound _ ha).trans (hcols _ hb).1, (hcols _ hb).2⟩
    lower := ?_
    rich := ?_
  }⟩
  · rw [hnew]
    exact fun a ha b hb p pp hp => B.protects ha hb pp hp
  · intro s hsub' hz
    unfold single
    exact enough (scale_ge hNi) hd ht hT
      (hm N (by omega)) hz (hμ s hsub') (hpass s hsub')

private theorem assemble {R : Requirement} (hd : 0 < δ)
    (moves : ∀ i, ∀ q : Frame J i, Nonempty (Move event R δ q)) :
    ∃ P : BasePool event, ∀ i, ∀ s ⊆ P.U i, 1 ≤ (i : ℝ) * (P.μ i).mass (jointOf event s) →
      R i (P.N i) (P.U i) (P.C i) s := by
  /- Choose the stages recursively. Shift blocks and pools appearing at old
indices keep their values, even though all later stages can be chosen freely. -/
  let step := fun (i : ℕ) (q : Frame J i) => Classical.choice (moves i q)
  let Q : (i : ℕ) → Frame J i := Nat.rec (motive := Frame J) (start J)
    (fun i q => (step i q).next)
  let V := fun i => step i (Q i)
  have eqn (i : ℕ) : Q (i+1) = (V i).next := rfl
  have oldH {i j : ℕ} (h : i ≤ j) : (Q (j+1)).F.H i = (Q (i+1)).F.H i := by
    induction j, h using Nat.le_induction with
    | base => rfl
    | succ j h ih =>
      rw [eqn (j+1), (V (j+1)).same i (by omega)]
      exact ih
  have hU : Monotone (fun j => (Q j).F.U) :=
    monotone_nat_of_le_succ fun i => (V i).more
  have hO : Monotone (fun j => (Q j).O) :=
    monotone_nat_of_le_succ fun i => (V i).prior
  have hT : Monotone (fun j => (Q j).T) :=
    monotone_nat_of_le_succ fun i => (V i).grow
  refine ⟨{
    H := fun i => (Q (i+1)).F.H i
    U := fun i => (Q (i+1)).F.U
    C := fun i => (V i).C
    T := fun i => (Q i).T
    N := fun i => (V i).N
    μ := fun i => (V i).μ
    hit := ⟨δ,hd,?_⟩
    hist := ?_
    nested := fun _ _ h => hU (Nat.succ_le_succ h)
    row := fun i => (V i).row
    bound := fun i => (V i).bound
    cols := fun i => (V i).cols
    gap := fun h => ((V _).gap).trans_le (hT (Nat.succ_le_of_lt h))
    lower := ?_
  }, fun i => (V i).rich⟩
  · intro i j h
    rw [← oldH h]
    exact (V j).hit i h
  · intro i j h
    rw [← oldH h]
    exact (Q (j+1)).F.sub (Nat.lt_succ_of_le h)
  · intro i j h a ha b hb
    have hmem : b ∈ (Q i).O := hO (Nat.succ_le_of_lt h) ((V j).kept hb)
    exact (V i).lower a ha b hmem

theorem pool_of_sieve (hJ : ∀ i, 0 < J i) (hd : 0 < δ) (hs : FiniteSieve J δ)
    (hf : Target f) : Nonempty (Pool f) := by
  obtain ⟨P,hP⟩ := assemble (event := primeAt) (R := single f) (J := J) hd (fun _ => make_move hJ hs hf)
  exact ⟨⟨P,hP⟩⟩

/-- Conditional lower bound for Erdős 432. Both infinite sets are fixed
throughout the sequence of cutoffs, which is allowed to be sparse. -/
theorem peaks_of_sieve (hJ : ∀ i, 0 < J i) (hd : 0 < δ) (hs : FiniteSieve J δ)
    (hf : Target f) : Peaks f := by
  obtain ⟨P⟩ := pool_of_sieve hJ hd hs hf
  exact P.toPeaks

private theorem make_batch_move {R : Witness}
    (hJ : ∀ i, 0 < J i) (hs : SupplyLaws J event δ R) (q : Frame J i) :
    Nonempty (Move event (batches R) δ q) := by
  classical
  obtain ⟨B⟩ := q.ready.grow (J i)
  have hpos : ∀ a ∈ B.X, 0 < a := fun a ha => Nat.zero_lt_of_lt (B.large a ha)
  have hdis : Disjoint q.F.U B.X := disjoint_left.mpr
    fun a ha ha' => (B.large a ha').not_ge (q.bound a ha)
  let F := q.F.push B.X B.size hpos hdis
  have hsize : F.U.card = q.F.U.card + J i := by
    change (q.F.U ∪ B.X).card = _
    rw [card_union_of_disjoint hdis, B.size]
  have hroom : F.U.card + 1 ≤ q.T := by
    rw [hsize]
    apply le_trans _ q.space
    exact Nat.add_le_add_right (Nat.le_add_left _ _) _
  have ha : Admissible F.U := B.admissible (Nat.le_of_succ_le hroom)
  obtain ⟨μ,hhit,hl⟩ := hs i F ha
  let I := F.U.powerset.filter (fun s => 1 < s.card ∧ 1 ≤ (i : ℝ) * μ.mass (jointOf event s))
  have hcard : 2 * I.card ≤ q.T := by
    have hz : 2 * I.card ≤ budget (q.F.U.card + J i) := by
      have h := card_filter_le F.U.powerset (fun s => 1 < s.card ∧ 1 ≤ (i : ℝ) * μ.mass (jointOf event s))
      rw [card_powerset,hsize] at h
      exact Nat.mul_le_mul_left _ h
    let D := budget (q.F.U.card + J i)
    have ht : 2^(8*D) ≤ q.T :=
      (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans q.space)
    have hle : 8*D < 2^(8*D) := Nat.lt_two_pow_self
    apply hz.trans
    change D ≤ q.T
    omega
  have hinit : Reserved q.T F.U q.O I.card :=
    reserved_start (by have := q.old; omega)
  have hI : ∀ s ∈ I, CanPlace F.U (R i F.U s) := by
    intro s hs'
    obtain ⟨hu,hc,hz⟩ := mem_filter.mp hs'
    exact hl s (mem_powerset.mp hu) hz hc
  obtain ⟨C,hstop,hpre,hbatch⟩ := reserve_all F.pos I hinit hI
  let N := 2 * F.U.sup id + C.sup id + 1
  let W := room (F.U.card + J (i+1))
  let T' := q.T + W + 2 * (q.O ∪ C).card + 4*N + 1
  have hbound : ∀ a ∈ F.U, 2*a < N := by
    intro a ha
    have : a ≤ F.U.sup id := le_sup (f := id) ha
    unfold N
    omega
  have hgap : 4*N < T' := by unfold T'; omega
  let q' : Frame J (i+1) := {
    F := F
    O := q.O ∪ C
    T := T'
    space := show W ≤ T' by unfold T'; omega
    old := by unfold T'; omega
    bound := fun a ha => by have := hbound a ha; omega
    ready := B.ready_next (hJ i) hroom (fun b hb => (hpre b hb).2) (hstop.stop T')
  }
  have hnew : q'.F.H i = B.X := by simp [q', F, Family.push]
  refine ⟨{
    next := q'
    C := C
    N := N
    μ := μ
    same := fun j hj => by simp [q', F, Family.push, hj.ne]
    more := subset_union_left
    prior := subset_union_left
    kept := subset_union_right
    grow := show q.T ≤ T' by unfold T'; omega
    gap := hgap
    hit := hhit
    row := by rw [hnew]; exact B.large
    bound := hbound
    cols := ?_
    lower := ?_
    rich := ?_
  }⟩
  · intro a ha b hb
    have : b ≤ C.sup id := le_sup (f := id) hb
    exact ⟨(hpre b hb).1 a ha,by unfold N; omega⟩
  · rw [hnew]
    exact fun a ha b hb p pp hp => B.protects ha hb pp hp
  · intro s hsub hz hc
    exact hbatch s (mem_filter.mpr ⟨mem_powerset.mpr hsub,hc,hz⟩)

/-- The construction with one reserved batch per recurrent pattern. -/
theorem SupplyLaws.supplies {R : Witness} (h : SupplyLaws J event δ R)
    (hJ : ∀ i, 0 < J i) (hd : 0 < δ) :
    ∃ P : BasePool event, Supplies R P :=
  assemble (event := event) (R := batches R) (J := J) hd (fun _ => make_batch_move hJ h)

/-- The conditional specialization to prime tuples. -/
theorem pool_with_batches {g : ℕ → ℕ} (K : Tests) (hg : Tendsto g atTop atTop)
    (hJ : ∀ i, 0 < J i) (hd : 0 < δ) (hs : UniformSieve J δ) (hf : Target f) :
    ∃ P : BasePool primeAt, HasBatches K g f P := by
  apply SupplyLaws.supplies (J := J) (δ := δ) _ hJ hd
  intro i F ha
  obtain ⟨μ,hhit,hl⟩ := stable_law K hf hs i F ha
  exact ⟨μ,hhit,fun s hu hz hc => place_prime hg hu hc (hl s hu hz)⟩

end CoprimeSums
