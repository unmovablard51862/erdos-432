module

public import CoprimeSums.Thinning
public import Mathlib.Data.Nat.ChineseRemainder

/-!
# Extending the admissible shift blocks

For each old prime we reserve a residue for the next row. It must protect all
previous columns and still leave some residue absent from the set of shifts.
A new prime is large enough that the second requirement is automatic.
-/

@[expose] public section

open Finset

namespace CoprimeSums

def Missing (p : ℕ) (U : Finset ℕ) : Prop := ∃ z < p, ∀ a ∈ U, a % p ≠ z

def Admissible (U : Finset ℕ) : Prop := ∀ p, Nat.Prime p → Missing p U

def Ready (T : ℕ) (U O : Finset ℕ) : Prop :=
  ∀ p ∈ Nat.primesLE T, ∃ r < p, (∀ b ∈ O, ¬p ∣ r + b) ∧ Missing p (insert r U)

theorem missing_of_card {p : ℕ} {U : Finset ℕ} (h : U.card < p) : Missing p U := by
  have hc : (U.image (· % p)).card < (range p).card := by
    rw [card_range]
    exact lt_of_le_of_lt card_image_le h
  obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card hc
  exact ⟨z,mem_range.mp hz,fun a ha he => hz' (mem_image.mpr ⟨a,ha,he⟩)⟩

theorem ready_empty (T : ℕ) : Ready T ∅ ∅ := by
  intro p hp
  have pp := Nat.prime_of_mem_primesLE hp
  exact ⟨0,pp.pos,by simp,missing_of_card (by simpa using pp.one_lt)⟩

/-- Pre-sieved translations in the interval (N, 2N]. -/
def candidates (T N : ℕ) (U : Finset ℕ) : Finset ℕ :=
  (Ioc N (2*N)).filter fun b => ∀ a ∈ U, ∀ p ∈ Nat.primesLE T, ¬p ∣ a + b

theorem mem_candidates {T N b : ℕ} {U : Finset ℕ} :
    b ∈ candidates T N U ↔ (N < b ∧ b ≤ 2*N) ∧
      ∀ a ∈ U, ∀ p ∈ Nat.primesLE T, ¬p ∣ a + b := by
  simp only [candidates, mem_filter, mem_Ioc]

/-- The block X extends U and is compatible with the old columns O. -/
structure Block (T : ℕ) (U O : Finset ℕ) (J : ℕ) where
  X : Finset ℕ
  size : X.card = J
  large : ∀ a ∈ X, T < a
  residue : ∀ p ∈ Nat.primesLE T, ∃ r < p, (∀ b ∈ O, ¬p ∣ r + b) ∧
      Missing p (insert r U) ∧ ∀ a ∈ X, a % p = r

/-- CRT gives arbitrarily many distinct shifts, all larger than T. -/
theorem Ready.grow {T : ℕ} {U O : Finset ℕ} (h : Ready T U O) (J : ℕ) :
    Nonempty (Block T U O J) := by
  classical
  unfold Ready at h
  choose! r hr ho hm using h
  have hpos : ∀ p ∈ Nat.primesLE T, p ≠ 0 :=
    fun _ hp => (Nat.prime_of_mem_primesLE hp).ne_zero
  have hpair : (↑(Nat.primesLE T) : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) :=
    fun _ hp _ hq hne =>
      (Nat.coprime_primes (Nat.prime_of_mem_primesLE hp) (Nat.prime_of_mem_primesLE hq)).mpr hne
  obtain ⟨c,hc⟩ := Nat.chineseRemainderOfFinset r id (Nat.primesLE T) hpos hpair
  let f := fun j : ℕ => c + (T+1+j) * primorial T
  have hf : Function.Injective f := by
    intro j k he
    exact Nat.add_left_cancel (Nat.mul_right_cancel (primorial_pos T) (Nat.add_left_cancel he))
  refine ⟨⟨(range J).image f, ?_, ?_, ?_⟩⟩
  · rw [card_image_of_injective _ hf, card_range]
  · intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    dsimp [f]
    have := Nat.le_mul_of_pos_right (T+1+j) (primorial_pos T)
    omega
  · intro p hp
    refine ⟨r p,hr p hp,ho p hp,hm p hp,?_⟩
    intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    obtain ⟨hle,pp⟩ := Nat.mem_primesLE.mp hp
    have hd := (pp.dvd_primorial_iff).mpr hle
    have hmod : f j ≡ r p [MOD p] := by
      have h0 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd (T+1+j))
      exact ((h0.add_left c).trans (by simpa using hc p hp))
    exact Eq.trans hmod (Nat.mod_eq_of_lt (hr p hp))

namespace Block

variable {T J : ℕ} {U O : Finset ℕ} (B : Block T U O J)

private theorem missing_more {p r : ℕ} (hr : r < p) (hm : Missing p (insert r U))
    (he : ∀ a ∈ B.X, a % p = r) : Missing p (insert r (U ∪ B.X)) := by
  obtain ⟨z,hz,hz'⟩ := hm
  refine ⟨z,hz,fun a ha => ?_⟩
  rcases mem_insert.mp ha with rfl | ha
  · exact hz' _ (mem_insert_self _ _)
  rcases mem_union.mp ha with h | h
  · exact hz' a (mem_insert_of_mem h)
  · rw [he a h, ← Nat.mod_eq_of_lt hr]
    exact hz' r (mem_insert_self _ _)

theorem admissible (hsize : (U ∪ B.X).card ≤ T) : Admissible (U ∪ B.X) := by
  intro p hp
  rcases le_or_gt p T with h | h
  · obtain ⟨r,hr,_,hm,he⟩ := B.residue p (Nat.mem_primesLE.mpr ⟨h,hp⟩)
    obtain ⟨z,hz,hz'⟩ := B.missing_more hr hm he
    exact ⟨z,hz,fun a ha => hz' a (mem_insert_of_mem ha)⟩
  · exact missing_of_card (hsize.trans_lt h)

theorem protects {a b p : ℕ} (ha : a ∈ B.X) (hb : b ∈ O)
    (pp : Nat.Prime p) (hp : p ≤ T) : ¬p ∣ a + b := by
  obtain ⟨r,hr,ho,_,he⟩ := B.residue p (Nat.mem_primesLE.mpr ⟨hp,pp⟩)
  have hmod : a ≡ r [MOD p] := (he a ha).trans (Nat.mod_eq_of_lt hr).symm
  exact fun hd => ho b hb (((hmod.add_right b).dvd_iff (dvd_refl p)).mp hd)

/-- The new residue choices only have to avoid the columns. The other
requirement follows from the cardinality bound on all shifts to date. -/
theorem ready_next {T' : ℕ} {C : Finset ℕ} (hj : 0 < J)
    (hsize : (U ∪ B.X).card + 1 ≤ T)
    (hpre : ∀ b ∈ C, ∀ a ∈ U ∪ B.X, ∀ p ∈ Nat.primesLE T, ¬p ∣ a+b)
    (hav : ∀ p ∈ window T T', ∃ r < p, ∀ b ∈ O ∪ C, ¬p ∣ r + b) :
    Ready T' (U ∪ B.X) (O ∪ C) := by
  intro p hp
  rcases le_or_gt p T with h | h
  · have hit := Nat.mem_primesLE.mpr ⟨h,Nat.prime_of_mem_primesLE hp⟩
    obtain ⟨r,hr,ho,hm,he⟩ := B.residue p hit
    refine ⟨r,hr,?_, B.missing_more hr hm he⟩
    intro b hb
    rcases mem_union.mp hb with hb | hb
    · exact ho b hb
    · obtain ⟨a,ha⟩ := card_pos.mp (B.size.symm ▸ hj : 0 < B.X.card)
      have hmod : a ≡ r [MOD p] := (he a ha).trans (Nat.mod_eq_of_lt hr).symm
      have hn := hpre b hb a (mem_union_right _ ha) p hit
      exact fun hd => hn (((hmod.add_right b).dvd_iff (dvd_refl p)).mpr hd)
  · obtain ⟨r,hr,ho⟩ := hav p (mem_filter.mpr ⟨hp,h⟩)
    exact ⟨r,hr,ho,missing_of_card ((card_insert_le _ _).trans_lt (hsize.trans_lt h))⟩

end Block
end CoprimeSums
