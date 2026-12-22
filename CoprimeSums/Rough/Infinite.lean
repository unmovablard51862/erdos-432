module

public import CoprimeSums.Many
public import CoprimeSums.Rough.Batches

/-!
# An unconditional power bound at many scales

No input about prime tuples or distribution of primes in progressions
occurs here. We use the finite sieve for rough translates, the explicit
collision estimate and a single infinite choice of the two sets.
-/

@[expose] public section

open Filter Finset

namespace CoprimeSums.Rough

variable {K : Tests} {g : ℕ → ℕ} {i : ℕ} {U s D : Finset ℕ}

theorem Batch.safe (h : Batch K g i U s D) (hu : s ⊆ U) (hs : 1 < s.card) :
    Safe U D := by
  intro p hp
  obtain ⟨a,ha,c,hc,hne⟩ := one_lt_card.mp hs
  by_contra! hbad
  obtain ⟨b,hb,hd⟩ := hbad a (hu ha)
  obtain ⟨d,hd',hd''⟩ := hbad c (hu hc)
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hd,hd''⟩)
    (h.rect.pair a ha b hb c hc d hd' (Or.inl hne))

theorem Batch.suitable (h : Batch K g i U s D) (hu : s ⊆ U) : Suitable s D := by
  refine ⟨h.nonempty,fun b hb a ha x hx _ => h.high b hb a ha x (hu hx),?_,?_⟩
  · intro a ha c hc b hb d hd hne
    apply h.rect.pair a ha b hb c hc d hd
    exact or_iff_not_imp_left.mpr fun h' h'' => hne (by rw [not_ne_iff.mp h',h''])
  · intro a ha c hc b hb d hd he
    exact (h.rect.unique ha hb hc hd he).1

theorem supply (K : Tests) (hg : Tendsto g atTop atTop) :
    SupplyLaws groupSize roughAt chance (Batch K g) := by
  intro i F ha
  obtain ⟨ν,hh,hl⟩ := stable K hg F ha
  refine ⟨ν,hh,?_⟩
  intro s hs hz hc m
  have hne := card_pos.mp (Nat.zero_lt_of_lt hc)
  obtain ⟨V,hV,D,hd,hpre,hr⟩ := hl s hs hz hne m
  exact ⟨V,hV,D,hd,hd.safe hs hc,hpre,hr⟩

/-- The test scales are indexed by n here. They correspond to the
cutoffs 3 * 2^(100000 n) in the counting function. -/
theorem many (K : Tests) (hg : Tendsto g atTop atTop) :
    ∃ A B : Set ℕ, CoprimePair A B ∧ ∀ m, ∃ t ≥ m,
      (K.I t).card ≤ g t * ((K.I t).filter fun j =>
        2^(K.N t j) ≤ g t * sumsetCounting A B (3 * length (K.N t j))).card := by
  obtain ⟨P,hP⟩ := (supply K hg).supplies groupSize_pos chance_pos
  obtain ⟨A,B,hp,hw⟩ := hP.realize (fun _ _ _ _ hu h => h.suitable hu)
  refine ⟨A,B,hp,?_⟩
  intro m
  obtain ⟨i,hi,U,s,D,hb,hcnt⟩ := hw m
  obtain ⟨t,ht,G,hG,hcard,hc⟩ := hb.test
  refine ⟨t,hi.trans ht,hcard.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro j hj
  obtain ⟨hrow,hle⟩ := hc j hj
  exact mem_filter.mpr ⟨hG hj,hle.trans (Nat.mul_le_mul_left _ (hcnt _ hrow))⟩

end CoprimeSums.Rough
