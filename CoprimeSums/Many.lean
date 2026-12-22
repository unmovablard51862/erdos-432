module

public import CoprimeSums.Construction

/-!
# Many successful scales in one infinite sumset

Discarding the first chosen row leaves two active shifts in every pattern.
The chosen batches have unique representations in the upper triangle.
The spacing of the grid takes care of all other pairs.
-/

@[expose] public section

open Finset Filter
open scoped Pointwise

namespace CoprimeSums

namespace Grid

variable {f : ℕ → ℕ} (G : Grid f)

def Distinct : Prop :=
  ∀ j, ∀ i ≤ j, ∀ k ≤ j, ∀ b ∈ G.B j, ∀ d ∈ G.B j,
    G.a i + b = G.a k + d → G.a i = G.a k

private theorem neq_of_lt (h : G.Distinct) {i j k l b d : ℕ}
    (hik : i < k) (hb : b ∈ G.B j) (hd : d ∈ G.B l) : G.a i + b ≠ G.a k + d := by
  have hrow := G.row i
  have hcol := G.cols j b hb
  have hcol' := G.cols l d hd
  rcases lt_or_ge j k with hjk | hkj
  · have := G.row k
    have := G.gap hik
    have := G.gap hjk
    omega
  · rcases lt_trichotomy j l with hjl | rfl | hlj
    · have := G.row l
      have := G.gap hjl
      have := G.gap (hik.trans (hkj.trans_lt hjl))
      omega
    · exact fun e => (G.rows_strict hik).ne (h j i (hik.le.trans hkj) k hkj b hb d hd e)
    · have := G.gap hlj
      have := G.row j
      have := G.rows_strict.monotone hkj
      omega

theorem unique (h : G.Distinct) :
    ∀ a ∈ G.rows, ∀ b ∈ G.columns, ∀ a' ∈ G.rows, ∀ b' ∈ G.columns,
      a + b = a' + b' → a = a' ∧ b = b' := by
  rintro _ ⟨i,rfl⟩ b ⟨j,hb⟩ _ ⟨k,rfl⟩ d ⟨l,hd⟩ he
  rcases lt_trichotomy i k with hik | rfl | hki
  · exact (G.neq_of_lt h hik hb hd he).elim
  · exact ⟨rfl,Nat.add_left_cancel he⟩
  · exact (G.neq_of_lt h hki hd hb he.symm).elim

theorem count_at (j N : ℕ) (ha : G.a j ≤ N) :
    ((G.B j).filter (· ≤ 2*N)).card ≤ sumsetCounting G.rows G.columns (3*N) := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (G.a j + ·) ?_ (add_right_injective (G.a j)).injOn
    ((Set.finite_Icc 1 (3*N)).inter_of_right _)
  intro b hb
  obtain ⟨hb',hle⟩ := mem_filter.mp hb
  have := G.row j
  exact ⟨Set.add_mem_add (Set.mem_range_self j) (show b ∈ G.columns from ⟨j,hb'⟩),
    by constructor <;> omega⟩

end Grid

variable {K : Tests} {f g J : ℕ → ℕ} {δ : ℝ}

/-- Local properties of a batch used in the infinite sumset. -/
structure Suitable (s D : Finset ℕ) : Prop where
  nonempty : D.Nonempty
  high : ∀ b ∈ D, ∀ a ∈ s, ∀ x ∈ s, 2*x < b → ∀ p, Nat.Prime p → p ≤ 2*x → ¬p ∣ a+b
  within : ∀ a ∈ s, ∀ c ∈ s, ∀ b ∈ D, ∀ d ∈ D, a+b ≠ c+d → Nat.Coprime (a+b) (c+d)
  sep : Separated s D

theorem Supplies.realize {event : ℕ → Set ℕ} {R : Witness} {P : BasePool event}
    (h : Supplies R P) (hq : ∀ i U s D, s ⊆ U → R i U s D → Suitable s D) :
    ∃ A B : Set ℕ, CoprimePair A B ∧
      ∀ m, ∃ i ≥ m, ∃ U s D, R i U s D ∧
        ∀ N, (∀ a ∈ U, a ≤ N) → (D.filter (· ≤ 2*N)).card ≤ sumsetCounting A B (3*N) := by
  classical
  obtain ⟨E,hc,hs⟩ := P.chain
  have hr : StrictMono (fun i => (E i).r) :=
    strictMono_nat_of_lt_succ (fun i => (E i).rc.trans_lt (hc i))
  have across {i j : ℕ} (hij : i < j) : (E i).c < (E j).r :=
    (hc i).trans_le (hr.monotone (Nat.succ_le_of_lt hij))
  have ha : StrictMono (fun i => (E i).a) := by
    intro i j hij
    have := P.gap (across hij)
    have := P.bound _ _ ((E i).used (E i).mem)
    have := P.row _ _ (E j).row
    change (E i).a < (E j).a
    omega
  let D := fun i => E (i+1)
  have htwo (i : ℕ) : 1 < (D i).s.card :=
    one_lt_card.mpr ⟨(E 0).a,hs (Nat.zero_le (i+1)) (E 0).mem,(D i).a,(D i).mem,
      (ha (Nat.zero_lt_succ i)).ne⟩
  have hget (i : ℕ) := h (D i).c (D i).s (D i).used (D i).pos (htwo i)
  choose C hsub hbatch using hget
  have cross {i j : ℕ} (hij : i < j) : (D i).c < (D j).r :=
    across (Nat.succ_lt_succ hij)
  have prev {i j : ℕ} (hij : i ≤ j) : (D i).a ∈ (D j).s :=
    hs (Nat.succ_le_succ hij) (D i).mem
  have ok (j : ℕ) := hq _ _ _ _ (D j).used (hbatch j)
  let G : Grid (fun _ => 0) := {
    a := fun i => (D i).a
    B := C
    T := fun i => P.T (D i).r
    N := fun i => P.N (D i).c
    row := fun i => ⟨P.row _ _ (D i).row,P.bound _ _ ((D i).used (D i).mem)⟩
    cols := fun i b hb => P.cols _ _ ((D i).used (D i).mem) b (hsub i hb)
    gap := fun h => P.gap (cross h)
    nonempty := fun i => (ok i).nonempty
    high := fun hij b hb => (ok _).high b hb _ (prev hij) _ (D _).mem
      (P.cols _ _ ((D _).used (D _).mem) _ (hsub _ hb)).1
    within := fun hij hkj b hb d hd => (ok _).within _ (prev hij) _ (prev hkj) b hb d hd
    lower := fun hji b hb => P.lower (cross hji) _ (D _).row b (hsub _ hb)
    count := fun _ => Nat.zero_le _
  }
  have hd : G.Distinct := by
    intro j i hi k hk b hb d hd he
    exact (ok j).sep _ (prev hi) _ (prev hk) _ hb _ hd he
  refine ⟨G.rows,G.columns,⟨G.infinite_rows,G.infinite_columns,G.coprime,G.unique hd⟩,?_⟩
  intro m
  have hm : m ≤ (D m).r := (Nat.le_succ m).trans (hr.id_le (m+1))
  exact ⟨_,hm.trans (D m).rc,_,_,_,hbatch m,fun N hN =>
    G.count_at m N (hN _ ((D m).used (D m).mem))⟩

theorem many_of_batches {P : BasePool primeAt} (h : HasBatches K g f P) : Many K g f := by
  have hs : ∀ i U s D, s ⊆ U → Batch K g f i U s D → Suitable s D := by
    intro i U s D hsub hb
    refine ⟨hb.nonempty,?_,?_,?_⟩
    · exact fun b h a ha _ _ hx => Grid.high_prime hx (hb.prime b h a ha)
    · exact fun a ha c hc b h d hd => Grid.within_prime (hb.prime _ h _ ha) (hb.prime _ hd _ hc)
    · exact fun a ha c hc => hb.sep _ (hsub ha) _ (hsub hc)
  obtain ⟨A,B,hp,hw⟩ := Supplies.realize h hs
  refine ⟨A,B,hp.left,hp.right,hp.pair,hp.unique,?_⟩
  intro m
  obtain ⟨i,hi,U,s,D,hb,hcnt⟩ := hw m
  obtain ⟨t,ht,G,hG,hcard,hc⟩ := hb.test
  refine ⟨t,hi.trans ht,hcard.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro j hj
  obtain ⟨hrow,hf⟩ := hc j hj
  exact mem_filter.mpr ⟨hG hj,(Nat.le_succ _).trans (hf.trans (hcnt _ hrow))⟩

/-- Conditional multi-scale lower bound. The list of scales and the
arbitrarily slowly growing reciprocal proportion are fixed in advance. -/
theorem many_of_sieve (K : Tests) (hg : Tendsto g atTop atTop)
    (hJ : ∀ i, 0 < J i) (hd : 0 < δ) (hs : UniformSieve J δ) (hf : Target f) :
    Many K g f := by
  obtain ⟨P,h⟩ := pool_with_batches K hg hJ hd hs hf
  exact many_of_batches h

end CoprimeSums
