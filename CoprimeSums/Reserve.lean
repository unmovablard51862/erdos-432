module

public import CoprimeSums.Batch

/-!
# Preserving future choices through a finite list of batches

At a prime p above the old cutoff we maintain a disjunction. Either enough
residues remain for every batch still to come, or one of the existing shifts
is itself safe. At small primes a batch uses only one residue and respects
every safe shift. At a large prime two shifts with coprime sums
cannot both be unsafe. This second case is why singleton patterns are omitted.
-/

@[expose] public section

open Finset Filter

namespace CoprimeSums

variable {K : Tests} {g f : ℕ → ℕ} {T i V m : ℕ} {U O s D : Finset ℕ}

def Reserved (T : ℕ) (U O : Finset ℕ) (d : ℕ) : Prop :=
  ∀ p, Nat.Prime p → T < p →
    (O.image (negRes p)).card + d < p ∨ ∃ a ∈ U, ∀ b ∈ O, ¬p ∣ a + b

theorem reserved_start (h : O.card + m ≤ T) : Reserved T U O m := by
  intro p _ hp
  exact Or.inl ((Nat.add_le_add_right card_image_le _).trans_lt (h.trans_lt hp))

theorem Reserved.stop (h : Reserved T U O 0) (T' : ℕ) :
    ∀ p ∈ window T T', ∃ r < p, ∀ b ∈ O, ¬p ∣ r + b := by
  intro p hp
  obtain ⟨_,pp,hp'⟩ := mem_window.mp hp
  rcases h p pp hp' with hc | ⟨a,_,ha⟩
  · have hh : (O.image (negRes p)).card < (range p).card := by simpa using hc
    obtain ⟨r,hr,hr'⟩ := exists_mem_notMem_of_card_lt_card hh
    refine ⟨r,mem_range.mp hr,fun b hb => avoid_negRes pp.pos (mem_range.mp hr) ?_⟩
    exact fun he => hr' (mem_image.mpr ⟨b,hb,he⟩)
  · refine ⟨a % p, Nat.mod_lt a pp.pos, fun b hb hd => ha b hb ?_⟩
    exact (((Nat.mod_modEq a p).add_right b).dvd_iff (dvd_refl p)).mp hd

/-- At most one of the shifts can be spoiled by this prime. -/
private theorem safe_large {p : ℕ} (pp : Nat.Prime p)
    (h : Batch K g f m U s D) (hu : s ⊆ U) (hs : 1 < s.card) :
    ∃ a ∈ U, ∀ b ∈ D, ¬p ∣ a+b := by
  obtain ⟨a,ha,a',ha',hne⟩ := one_lt_card.mp hs
  by_contra! hbad
  obtain ⟨b,hb,hb'⟩ := hbad a (hu ha)
  obtain ⟨c,hc,hc'⟩ := hbad a' (hu ha')
  have e := (Nat.prime_dvd_prime_iff_eq pp (h.prime b hb a ha)).mp hb'
  have e' := (Nat.prime_dvd_prime_iff_eq pp (h.prime c hc a' ha')).mp hc'
  exact hne (h.sep _ (hu ha) _ (hu ha') _ hb _ hc (e.symm.trans e'))

private theorem homogeneous_card {p : ℕ} (pp : Nat.Prime p) (hp : p ≤ V)
    (hd : ∃ r, ∀ b ∈ D, b % primorial V = r) : (D.image (negRes p)).card ≤ 1 := by
  obtain ⟨r,hr⟩ := hd
  rw [card_le_one]
  intro u hu v hv
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hv
  have h : b ≡ c [MOD primorial V] := (hr b hb).trans (hr c hc).symm
  have h' : b % p = c % p := h.of_dvd (pp.dvd_primorial_iff.mpr hp)
  simp only [negRes,h']

/-- At every prime one of the shifts remains safe for the proposed columns. -/
def Safe (U D : Finset ℕ) : Prop :=
  ∀ p, Nat.Prime p → ∃ a ∈ U, ∀ b ∈ D, ¬p ∣ a+b

theorem Reserved.add_batch {d : ℕ} (ha : Reserved T U O (d+1))
    (h : Safe U D)
    (hpos : ∀ a ∈ U, 0 < a) (hv : U.sup id + O.sup id < V)
    (hpre : ∀ b ∈ D, ∀ a ∈ U, ∀ p ∈ Nat.primesLE V, ¬p ∣ a+b)
    (hd : ∃ r, ∀ b ∈ D, b % primorial V = r) :
    Reserved T U (O ∪ D) d := by
  intro p pp hp
  rcases le_or_gt p V with hsmall | hlarge
  · rcases ha p pp hp with hl | ⟨a,ha',hprev⟩
    · left
      have hc := homogeneous_card pp hsmall hd
      rw [image_union]
      have := card_union_le (O.image (negRes p)) (D.image (negRes p))
      omega
    · refine Or.inr ⟨a,ha',fun b hb => ?_⟩
      exact (mem_union.mp hb).elim (hprev b)
        (fun h' => hpre b h' a ha' p (Nat.mem_primesLE.mpr ⟨hsmall,pp⟩))
  · obtain ⟨a,ha',hsafe⟩ := h p pp
    refine Or.inr ⟨a,ha',fun b hb => ?_⟩
    rcases mem_union.mp hb with hb | hb
    · have h1 : a ≤ U.sup id := le_sup (f := id) ha'
      have h2 : b ≤ O.sup id := le_sup (f := id) hb
      have h3 := hpos a ha'
      exact fun hdiv => (Nat.le_of_dvd (by omega : 0 < a+b) hdiv).not_gt (by omega)
    · exact hsafe b hb

/-- A supply of witnesses using one residue class at all primes up to V.
The bound V can be taken as large as required after fixing the witness property. -/
def CanPlace (U : Finset ℕ) (R : Finset ℕ → Prop) : Prop :=
  ∀ m : ℕ, ∃ V ≥ m, ∃ D : Finset ℕ, R D ∧ Safe U D ∧
    (∀ b ∈ D, (∀ a ∈ U, 2*a < b) ∧ ∀ a ∈ U, ∀ p ∈ Nat.primesLE V, ¬p ∣ a+b) ∧
    ∃ r, ∀ b ∈ D, b % primorial V = r

theorem place_prime (hg : Tendsto g atTop atTop) (hu : s ⊆ U) (hs : 1 < s.card)
    (h : ∀ᶠ V in stages, Recurs K f i V U s) : CanPlace U (Batch K g f i U s) := by
  intro m
  obtain ⟨V,hV,hr⟩ := (((eventually_ge_atTop (max m (U.sup id + 1))).filter_mono
    stages_le).and h).exists
  have hU (a : ℕ) (ha : a ∈ U) : a < V :=
    (show a ≤ U.sup id from le_sup (f := id) ha).trans_lt (le_of_max_le_right hV)
  obtain ⟨D,hD,hpre,hmod⟩ := hr.batch hg i hU
  exact ⟨V,le_of_max_le_left hV,D,hD,fun _ hp => safe_large hp hD hu hs,hpre,hmod⟩

/-- Process the recurring patterns one at a time. The cutoffs V and the
modulus used within each batch may depend on all preceding choices. -/
theorem reserve_all {R : Finset ℕ → Finset ℕ → Prop} (hpos : ∀ a ∈ U, 0 < a)
    (I : Finset (Finset ℕ)) (hinit : Reserved T U O I.card)
    (hI : ∀ s ∈ I, CanPlace U (R s)) :
    ∃ C : Finset ℕ, Reserved T U (O ∪ C) 0 ∧
      (∀ b ∈ C, (∀ a ∈ U, 2*a < b) ∧ ∀ a ∈ U, ∀ p ∈ Nat.primesLE T, ¬p ∣ a+b) ∧
      ∀ s ∈ I, ∃ D ⊆ C, R s D := by
  induction I using Finset.induction_on generalizing O with
  | empty => exact ⟨∅,by simpa using hinit, by simp, by simp⟩
  | @insert s I hs ih =>
    rw [card_insert_of_notMem hs] at hinit
    obtain ⟨V,hV,D,hD,hready,hpre,hmod⟩ := hI s (mem_insert_self _ _)
      (max T (U.sup id + O.sup id + 1))
    have hv : U.sup id + O.sup id < V := le_of_max_le_right hV
    have hnext := hinit.add_batch hready hpos hv (fun b hb => (hpre b hb).2) hmod
    obtain ⟨C,hsafe,hc,hbatch⟩ := ih hnext (fun t ht => hI t (mem_insert_of_mem ht))
    refine ⟨D ∪ C,by rwa [← union_assoc],?_,?_⟩
    · intro b hb
      rcases mem_union.mp hb with hb | hb
      · refine ⟨(hpre b hb).1,fun a ha p hp => (hpre b hb).2 a ha p ?_⟩
        obtain ⟨hp',pp⟩ := Nat.mem_primesLE.mp hp
        exact Nat.mem_primesLE.mpr ⟨hp'.trans (le_of_max_le_left hV),pp⟩
      · exact hc _ hb
    · intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · exact ⟨D,subset_union_left,hD⟩
      · obtain ⟨D',hsub,hD'⟩ := hbatch t ht
        exact ⟨D',hsub.trans subset_union_right,hD'⟩

end CoprimeSums
