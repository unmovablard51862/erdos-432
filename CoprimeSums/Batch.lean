module

public import CoprimeSums.Tests

/-!
# Reserving a group of scales for one prime pattern

Each list gives a large residue class of translations modulo q. Among the
successful tests' indices, a fraction at least 1/q can use the same class.
It is important that q is fixed before we ask for the test, and can depend
on all the columns already chosen.
-/

@[expose] public section

open Finset Filter

namespace CoprimeSums

variable {K : Tests} {g f : ℕ → ℕ} {T i V m : ℕ} {U s D : Finset ℕ}

/-- No two distinct shifts give the same sum on these translations. -/
def Separated (U D : Finset ℕ) : Prop :=
  ∀ a ∈ U, ∀ a' ∈ U, ∀ b ∈ D, ∀ b' ∈ D, a + b = a' + b' → a = a'

/-- A witness on a whole test, with a common set D of translations. -/
structure Batch (K : Tests) (g f : ℕ → ℕ) (m : ℕ) (U s D : Finset ℕ) : Prop where
  prime : ∀ b ∈ D, b ∈ joint s
  sep : Separated U D
  test : ∃ t ≥ m, ∃ G ⊆ K.I t, (K.I t).card ≤ g t * G.card ∧
    ∀ j ∈ G, (∀ a ∈ U, a ≤ K.N t j) ∧
      f (3 * K.N t j) + 1 ≤ (D.filter (· ≤ 2 * K.N t j)).card

theorem Batch.nonempty (h : Batch K g f m U s D) : D.Nonempty := by
  obtain ⟨t,_,G,_,hc,ht⟩ := h.test
  have hpos := (card_pos.mpr (K.nonempty t)).trans_le hc
  have hg : 0 < G.card := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,mul_zero] at hpos
    exact (lt_irrefl _ hpos)
  obtain ⟨j,hj⟩ := card_pos.mp hg
  exact card_pos.mp ((Nat.succ_pos _).trans_le ((ht j hj).2.trans (card_filter_le _ _)))

private theorem large_fiber (X : Finset ℕ) {q : ℕ} (hq : 0 < q) (c : ℕ → ℕ)
    (hc : ∀ b ∈ X, c b < q) :
    ∃ r < q, X.card ≤ q * (X.filter (fun b => c b = r)).card := by
  let F := fun r => (X.filter fun b => c b = r).card
  obtain ⟨r,hr,hr'⟩ := exists_max_image (range q) F (nonempty_range_iff.mpr hq.ne')
  have he : X.filter (fun b => c b ∈ range q) = X :=
    filter_true_of_mem fun b hb => mem_range.mpr (hc b hb)
  have h := sum_le_card_nsmul (range q) F (F r) hr'
  unfold F at h
  rw [sum_card_fiberwise_eq_card_filter, he, card_range, Nat.nsmul_eq_mul] at h
  exact ⟨r,mem_range.mp hr,h⟩

private theorem common_sep {q r : ℕ} (hu : ∀ a ∈ U, a < q)
    (hd : ∀ b ∈ D, b % q = r) : Separated U D := by
  intro a ha a' ha' b hb b' hb' he
  have hmod : b ≡ b' [MOD q] := (hd b hb).trans (hd b' hb').symm
  apply (Nat.ModEq.add_right_cancel hmod
    (show a+b ≡ a'+b' [MOD q] by rw [he])).eq_of_lt_of_lt (hu a ha) (hu a' ha')

/-- The translation set is homogeneous at all the small primes and can
witness the requested fraction of a single arbitrarily late test. -/
theorem Recurs.batch (h : Recurs K f i V U s) (hg : Tendsto g atTop atTop)
    (hm : ℕ) (hU : ∀ a ∈ U, a < V) :
    ∃ D : Finset ℕ, Batch K g f hm U s D ∧
      (∀ b ∈ D, (∀ a ∈ U, 2*a < b) ∧ ∀ a ∈ U, ∀ p ∈ Nat.primesLE V, ¬p ∣ a+b) ∧
      ∃ r, ∀ b ∈ D, b % primorial V = r := by
  classical
  let q := primorial V
  have hq : 0 < q := primorial_pos _
  obtain ⟨l,hl⟩ := eventually_atTop.mp
    (((eventually_ge_atTop hm).and (hg.eventually (eventually_ge_atTop (2*i*q)))).and
      (K.late (2*V)))
  obtain ⟨t,ht,G,hG,hcard,hsize⟩ := h q l
  obtain ⟨⟨hm',hg'⟩,hN⟩ := hl t ht
  let X := fun j => passing s (candidates V (K.N t j) U)
  have hclass (j : ℕ) := large_fiber (X j) hq (· % q) (fun b _ => Nat.mod_lt b hq)
  choose c hc hc' using hclass
  obtain ⟨r,_,hr⟩ := large_fiber G hq c (fun j _ => hc j)
  let A := G.filter fun j => c j = r
  let Y := fun j => (X j).filter fun b => b % q = r
  let D := A.biUnion Y
  have he (b : ℕ) (hb : b ∈ D) : b % q = r := by
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hb
    exact (mem_filter.mp hj).2
  have hd (b : ℕ) (hb : b ∈ D) :
      ∃ j ∈ K.I t, b ∈ candidates V (K.N t j) U ∧ b ∈ joint s := by
    obtain ⟨j,hj,hb'⟩ := mem_biUnion.mp hb
    exact ⟨j,hG (mem_filter.mp hj).1,mem_passing.mp (mem_filter.mp hb').1⟩
  refine ⟨D, ⟨?_,common_sep (fun a ha => (hU a ha).trans_le le_primorial_self) he,?_⟩,
    ?_,⟨r,he⟩⟩
  · intro b hb
    obtain ⟨_,_,_,h'⟩ := hd b hb
    exact h'
  · have hA : A ⊆ K.I t := (filter_subset _ _).trans hG
    refine ⟨t,hm',A,hA,?_,?_⟩
    · apply hcard.trans
      apply (Nat.mul_le_mul_left (2*i) hr).trans
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ hg'
    · intro j hj
      have hmj := hN j (hA hj)
      refine ⟨fun a ha => by have := hU a ha; omega, ?_⟩
      have hY : Y j ⊆ D.filter (· ≤ 2 * K.N t j) := by
        intro b hb
        have hmem := (mem_passing.mp (mem_filter.mp hb).1).1
        exact mem_filter.mpr ⟨subset_biUnion_of_mem Y hj hb,(mem_candidates.mp hmem).1.2⟩
      apply le_trans _ (card_le_card hY)
      obtain ⟨hjG,hjr⟩ := mem_filter.mp hj
      have h' := hc' j
      rw [hjr] at h'
      exact Nat.le_of_mul_le_mul_left ((hsize j hjG).trans h') hq
  · intro b hb
    obtain ⟨j,hj,hb',_⟩ := hd b hb
    obtain ⟨⟨hh,_⟩,hsafe⟩ := mem_candidates.mp hb'
    refine ⟨?_,hsafe⟩
    intro a ha
    have := hN j hj
    have := hU a ha
    omega

end CoprimeSums
