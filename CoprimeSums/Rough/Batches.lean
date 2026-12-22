module

public import CoprimeSums.Rough.Fill

/-!
# Selecting patterns that recur at arbitrarily large pre-sieve cutoffs

The same law has to work for all subsets of the finite set of shifts.
Take an average over one test, then stabilize the list of heavy subsets
as the pre-sieve cutoff goes to infinity. The cutoff may thus depend on
the batches already chosen. All the scales in one batch use the same
residue modulo the primorial of that cutoff.
-/

@[expose] public section

open Filter Finset CoprimeSums.Uniform

namespace CoprimeSums.Rough

variable {K : Tests} {g : ℕ → ℕ} {i W : ℕ} {s U D : Finset ℕ}

/-- One finite set of columns witnessing several power bounds. -/
structure Batch (K : Tests) (g : ℕ → ℕ) (i : ℕ) (U s D : Finset ℕ) : Prop where
  rect : Rect s D
  high : ∀ b ∈ D, ∀ a ∈ s, ∀ x ∈ U, ∀ p, Nat.Prime p → p ≤ 2*x → ¬p ∣ a+b
  test : ∃ t ≥ i, ∃ G ⊆ K.I t, (K.I t).card ≤ g t * G.card ∧
    ∀ j ∈ G, (∀ a ∈ U, a ≤ length (K.N t j)) ∧
      2^(K.N t j) ≤ g t * (D.filter (· ≤ 2*length (K.N t j))).card

theorem Batch.nonempty (h : Batch K g i U s D) : D.Nonempty := by
  obtain ⟨t,_,G,_,hc,ht⟩ := h.test
  have hpos := (card_pos.mpr (K.nonempty t)).trans_le hc
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_mul_pos_left hpos)
  apply card_pos.mp
  exact (Nat.pos_of_mul_pos_left ((pow_pos (by decide : 0 < 2) _).trans_le
    (ht j hj).2)).trans_le (card_filter_le _ _)

/-- Conditions that allow a batch to be added to an existing collection. -/
def Available (K : Tests) (g : ℕ → ℕ) (i W : ℕ) (U s : Finset ℕ) :=
  ∃ D : Finset ℕ, Batch K g i U s D ∧
    (∀ b ∈ D, (∀ a ∈ U, 2*a < b) ∧ ∀ a ∈ U, ∀ p ∈ Nat.primesLE W, ¬p ∣ a+b) ∧
    ∃ r, ∀ b ∈ D, b % primorial W = r

private theorem batch_law (K : Tests) (hg : Tendsto g atTop atTop)
    (F : Family groupSize (i+1)) (ha : Admissible F.U)
    (hw : 8*(2*F.U.card+1) ≤ W) (hu : ∀ a ∈ F.U, a ≤ W) :
    ∃ ν : Law, (∀ j ≤ i, chance ≤ ν.mass (roughHits (F.H j))) ∧
      ∀ s ⊆ F.U, 1 ≤ (i:ℝ) * ν.mass (roughJoint s) →
        s.Nonempty → Available K g i W F.U s := by
  obtain ⟨r,hr,hl⟩ := sieve F ha hw hu
  obtain ⟨m,hm⟩ := eventually_atTop.mp hl
  have allN (n : ℕ) := hm (max m n) (le_max_left _ _)
  choose μ hμ using allN
  obtain ⟨t,⟨ht,ht'⟩,hK⟩ := (((eventually_ge_atTop i).and
    (hg.eventually (eventually_ge_atTop (fee (2*i) F.U.card + 2*i + 1)))).and
    (K.late (m + 2*W + 1))).exists
  have law (j : ℕ) (hj : j ∈ K.I t) :=
    show Distribution F W (K.N t j) (interval (K.N t j) (primorial W) r) (μ (K.N t j)) by
      have he := hμ (K.N t j)
      rw [max_eq_right (by have := hK j hj; omega)] at he
      exact he
  have bounds (j : ℕ) (hj : j ∈ K.I t) (a : ℕ) (ha : a ∈ F.U) :
      2*a ≤ 2^(K.N t j) := by
    have := hu _ ha
    have := hK j hj
    exact le_trans (by omega) Nat.lt_two_pow_self.le
  refine ⟨K.average t μ,fun j hj => K.average_lower fun k hk => (law k hk).hit j
    (Nat.lt_succ_of_le hj),?_⟩
  intro s hs hz hne
  obtain ⟨G,hG,hcard,hpos⟩ := K.average_many hz
  have hf : fee (2*i) s.card ≤ g t := by
    apply le_trans _ (show fee (2*i) F.U.card ≤ g t by omega)
    have hsub := card_le_card hs
    unfold fee
    gcongr
  obtain ⟨D,hrect,hcnt,hmem⟩ := fill (N := K.N t) (M := primorial W) (r := r) (J := G)
    hne (fun a ha => F.pos a (hs ha)) hf (by omega) (fun j hj => by
      have h := hK j (hG hj)
      refine ⟨by omega,?_,μ _,(law j (hG hj)).toSpread,hpos j hj⟩
      intro a h'
      have := bounds j (hG hj) a (hs h')
      omega)
  refine ⟨D,⟨hrect,?_,t,ht,G,hG,hcard.trans (Nat.mul_le_mul_right _ (by omega)),?_⟩,
    ?_,r % primorial W,?_⟩
  · intro b hb a ha x hx p hp hp'
    obtain ⟨h',j,hj,hb'⟩ := hmem b hb
    apply h' a ha p hp
    rw [threshold_eq (mem_interval.mp hb').1]
    exact hp'.trans (bounds j (hG hj) x hx)
  · intro j hj
    refine ⟨?_,hcnt _ hj⟩
    intro a ha
    have := (bounds j (hG hj) a ha).trans (le_length _)
    omega
  · intro b hb
    obtain ⟨_,j,hj,hb'⟩ := hmem b hb
    refine ⟨?_,(mem_candidates.mp (hr _ hb')).2⟩
    intro a ha
    exact ((bounds j (hG hj) a ha).trans (le_length _)).trans_lt (mem_interval.mp hb').1.1
  · intro b hb
    obtain ⟨_,j,_,hb'⟩ := hmem b hb
    exact (mem_interval.mp hb').2

theorem stable (K : Tests) (hg : Tendsto g atTop atTop)
    (F : Family groupSize (i+1)) (ha : Admissible F.U) :
    ∃ ν : Law, (∀ j ≤ i, chance ≤ ν.mass (roughHits (F.H j))) ∧
      ∀ s ⊆ F.U, 1 ≤ (i:ℝ) * ν.mass (roughJoint s) → s.Nonempty →
        ∀ m, ∃ W ≥ m, Available K g i W F.U s := by
  let W (m : ℕ) := m + F.U.sup id + 8*(2*F.U.card+1)
  have law (m : ℕ) := batch_law (W := W m) K hg F ha (Nat.le_add_left _ _) (by
    intro a ha
    have : a ≤ F.U.sup id := le_sup (f := id) ha
    unfold W
    omega)
  choose ν hit good using law
  let big (s : Finset ℕ) (t : ℕ) := 1 ≤ (i:ℝ) * (ν t).mass (roughJoint s)
  have ok : ∀ᶠ t in stages, ∀ s ∈ F.U.powerset, big s t → ∀ᶠ u in stages, big s u := by
    rw [eventually_all_finset]
    intro s _
    by_cases hb : ∀ᶠ u in stages, big s u
    · exact Eventually.of_forall fun _ _ => hb
    · have h' := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hb)
      exact h'.mono fun _ hn hnow => (hn hnow).elim
  obtain ⟨t,ht⟩ := ok.exists
  refine ⟨ν t,hit t,fun s hs hz hne m => ?_⟩
  obtain ⟨u,hu,hz'⟩ := (((eventually_ge_atTop m).filter_mono stages_le).and
    (ht s (mem_powerset.mpr hs) hz)).exists
  exact ⟨W u,by unfold W; omega,good u s hs hz' hne⟩

end CoprimeSums.Rough
