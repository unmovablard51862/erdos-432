/-
Counting definition and formulation adapted from ErdosProblems/432.lean.
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0. See licenses/Apache-2.0.txt.
This file adds definitions and proofs, changes the namespace, and records
the open classification as a predicate on a proposed family.
-/

module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Asymptotics.Defs

@[expose] public section

/-!
# Pairwise coprime sumsets

The counting convention and the target class follow Google DeepMind's
Formal Conjectures, ErdosProblems/432.lean (Apache 2.0).
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/432.lean

We use a separate namespace. The open classification is recorded as a predicate on
a proposed answer. None of the results below assume that this classification is known.
-/

open Filter Set
open scoped Pointwise

namespace CoprimeSums

/-- Distinct positive sums, including the upper endpoint. -/
noncomputable def sumsetCounting (A B : Set ℕ) (n : ℕ) : ℕ :=
  ((A + B) ∩ Set.Icc 1 n).ncard

/-- A proposed family must satisfy this predicate to answer the full question. -/
def IsAnswer (family : Set (ℕ → ℝ)) : Prop :=
  family = {f | (∀ᶠ n in atTop, 0 ≤ f n) ∧
    ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ (A + B).Pairwise Nat.Coprime ∧
      (fun n ↦ (sumsetCounting A B n : ℝ)) =Θ[atTop] f}

/-- A lower bound at arbitrarily large cutoffs using the same pair throughout. -/
def Peaks (f : ℕ → ℕ) : Prop :=
  ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ (A + B).Pairwise Nat.Coprime ∧
    ∀ m : ℕ, ∃ n ≥ m, f n ≤ sumsetCounting A B n

/-- A distinct prime factor for every value above one. The extra one is needed
for sets of naturals that may contain 0, as in the formal statement. -/
theorem count_le_primeCounting_add_one {A B : Set ℕ}
    (h : (A + B).Pairwise Nat.Coprime) (n : ℕ) :
    sumsetCounting A B n ≤ Nat.primeCounting n + 1 := by
  let T : Set ℕ := insert 1 (↑(Nat.primesLE n) : Set ℕ)
  have hm : ∀ a ∈ (A + B) ∩ Set.Icc 1 n, a.minFac ∈ T := by
    rintro a ⟨_, ha, han⟩
    by_cases he : a = 1
    · simp [he, T]
    · exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr (Nat.mem_primesLE.mpr
        ⟨(Nat.minFac_le ha).trans han, Nat.minFac_prime he⟩))
  have hi : Set.InjOn Nat.minFac ((A + B) ∩ Set.Icc 1 n) := by
    intro a ha b hb e
    by_contra hab
    have hc := h ha.1 hb.1 hab
    have hd : a.minFac ∣ Nat.gcd a b :=
      Nat.dvd_gcd (Nat.minFac_dvd a) (e.symm ▸ Nat.minFac_dvd b)
    rw [hc.gcd_eq_one] at hd
    have hone := Nat.eq_one_of_dvd_one hd
    have ha1 : a = 1 := by
      by_contra h'
      exact (Nat.minFac_prime h').ne_one hone
    have hb1 : b = 1 := by
      by_contra h'
      exact (Nat.minFac_prime h').ne_one (e.symm.trans hone)
    exact hab (ha1.trans hb1.symm)
  have hf : T.Finite := (Nat.primesLE n).finite_toSet.insert 1
  refine (Set.ncard_le_ncard_of_injOn Nat.minFac hm hi hf).trans ?_
  simpa [Nat.primesLE_card_eq_primeCounting] using
    (Set.ncard_insert_le 1 (Nat.primesLE n : Set ℕ))

structure CoprimePair (A B : Set ℕ) : Prop where
  left : A.Infinite
  right : B.Infinite
  pair : (A+B).Pairwise Nat.Coprime
  unique : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ A, ∀ d ∈ B, a+b = c+d → a = c ∧ b = d

/-- The data needed after selecting the shifts and the translation blocks.
The lower triangular entries are protected against small prime divisors.
Within a column block the upper sums are pairwise coprime and their
prime factors are too large to divide entries in older blocks. -/
structure Grid (f : ℕ → ℕ) where
  a : ℕ → ℕ
  B : ℕ → Finset ℕ
  T : ℕ → ℕ
  N : ℕ → ℕ
  row : ∀ i, T i < a i ∧ 2 * a i < N i
  cols : ∀ j, ∀ b ∈ B j, 2 * a j < b ∧ b ≤ 2 * N j
  gap : ∀ {i j}, i < j → 4 * N i < T j
  nonempty : ∀ j, (B j).Nonempty
  high : ∀ {i j}, i ≤ j → ∀ b ∈ B j, ∀ p, Nat.Prime p → p ≤ 2 * a j → ¬p ∣ a i + b
  within : ∀ {i j k}, i ≤ j → k ≤ j → ∀ b ∈ B j, ∀ d ∈ B j,
    a i + b ≠ a k + d → Nat.Coprime (a i + b) (a k + d)
  lower : ∀ {i j}, j < i → ∀ b ∈ B j, ∀ p, Nat.Prime p → p ≤ T i → ¬p ∣ a i + b
  count : ∀ j, f (3 * N j) ≤ (B j).card

namespace Grid

variable {f : ℕ → ℕ} (G : Grid f)

def rows := Set.range G.a

def columns : Set ℕ := {b | ∃ j, b ∈ G.B j}

theorem heights : StrictMono G.N := by
  intro i j hij
  have := G.gap hij
  have := G.row j
  omega

theorem rows_strict : StrictMono G.a := by
  intro i j hij
  have := G.gap hij
  have := G.row i
  have := G.row j
  omega

theorem infinite_rows : G.rows.Infinite :=
  Set.infinite_range_of_injective G.rows_strict.injective

theorem infinite_columns : G.columns.Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨m, hm⟩
  obtain ⟨b,hb⟩ := G.nonempty m
  have h := hm (show b ∈ G.columns from ⟨m,hb⟩)
  have h' : m ≤ G.a m := G.rows_strict.id_le m
  have := G.cols m b hb
  omega

private theorem old {i j b : ℕ} (h : j < i) (hb : b ∈ G.B j) :
    b < G.T i ∧ G.a i + b < G.N i ∧ b < G.a i := by
  have := G.row i
  have := G.gap h
  have := G.cols j b hb
  omega

theorem high_prime {x a b : ℕ} (hb : 2*x < b) (hp : Nat.Prime (a+b)) :
    ∀ p, Nat.Prime p → p ≤ 2*x → ¬p ∣ a+b := by
  intro p h h' hd
  have := (Nat.prime_dvd_prime_iff_eq h hp).mp hd
  omega

theorem within_prime {x y : ℕ} (hx : Nat.Prime x) (hy : Nat.Prime y) (hne : x ≠ y) :
    Nat.Coprime x y := (Nat.coprime_primes hx hy).mpr hne

private theorem above {i j k l b d : ℕ} (hij : i ≤ j) (hkl : k ≤ l) (hjl : j < l)
    (hb : b ∈ G.B j) (hd : d ∈ G.B l) : Nat.Coprime (G.a i + b) (G.a k + d) := by
  apply Nat.coprime_of_dvd
  intro p hp hp₁ hp₂
  have := G.cols j b hb
  have := G.row i
  have := G.row l
  have := G.heights.monotone hij
  have := G.gap hjl
  have := Nat.le_of_dvd (by omega : 0 < G.a i + b) hp₁
  exact G.high hkl d hd p hp (by omega) hp₂

private theorem cross {i j k l b d : ℕ} (hij : i ≤ j) (hlk : l < k)
    (hb : b ∈ G.B j) (hd : d ∈ G.B l) : Nat.Coprime (G.a i + b) (G.a k + d) := by
  apply Nat.coprime_of_dvd
  intro p hp hp₁ hp₂
  have he : 2 * G.a j < p := lt_of_not_ge fun h => G.high hij b hb p hp h hp₁
  have := G.cols j b hb
  have := G.old hlk hd
  rcases lt_or_ge j k with hjk | hkj
  · have := G.gap hjk
    have := G.heights.monotone hij
    have := G.row i
    have := Nat.le_of_dvd (by omega : 0 < G.a i + b) hp₁
    exact G.lower hlk d hd p hp (by omega) hp₂
  · have := G.rows_strict.monotone hkj
    have := Nat.le_of_dvd (by have := G.row k; omega : 0 < G.a k + d) hp₂
    omega

private theorem below {i j k l b d : ℕ} (hji : j < i) (hlk : l < k)
    (hb : b ∈ G.B j) (hd : d ∈ G.B l) (hne : G.a i + b ≠ G.a k + d) :
    Nat.Coprime (G.a i + b) (G.a k + d) := by
  apply Nat.coprime_of_dvd
  intro p hp hp₁ hp₂
  have h₁ := G.old hji hb
  have h₂ := G.old hlk hd
  have h₃ := Nat.le_of_dvd (by have := G.row i; omega : 0 < G.a i + b) hp₁
  have h₄ := Nat.le_of_dvd (by have := G.row k; omega : 0 < G.a k + d) hp₂
  have lp : G.T i < p := lt_of_not_ge fun h => G.lower hji b hb p hp h hp₁
  have rp : G.T k < p := lt_of_not_ge fun h => G.lower hlk d hd p hp h hp₂
  rcases lt_trichotomy i k with hik | rfl | hki
  · have := G.gap hik
    omega
  · rcases lt_or_gt_of_ne (show b ≠ d by omega) with h | h
    · have := Nat.le_of_dvd (by omega : 0 < G.a i + d - (G.a i + b))
        (Nat.dvd_sub hp₂ hp₁)
      omega
    · have := Nat.le_of_dvd (by omega : 0 < G.a i + b - (G.a i + d))
        (Nat.dvd_sub hp₁ hp₂)
      omega
  · have := G.gap hki
    omega

theorem coprime : (G.rows + G.columns).Pairwise Nat.Coprime := by
  rintro x ⟨_, ⟨i, rfl⟩, b, ⟨j,hb⟩, rfl⟩ y ⟨_, ⟨k, rfl⟩, d, ⟨l,hd⟩, rfl⟩ hne
  rcases le_or_gt i j with h | h <;> rcases le_or_gt k l with g | g
  · rcases lt_trichotomy j l with hjl | rfl | hlj
    · exact G.above h g hjl hb hd
    · exact G.within h g b hb d hd hne
    · exact (G.above g h hlj hd hb).symm
  · exact G.cross h g hb hd
  · exact (G.cross g h hd hb).symm
  · exact G.below h g hb hd hne

include G in
theorem toPeaks : Peaks f := by
  refine ⟨G.rows, G.columns, G.infinite_rows, G.infinite_columns, G.coprime, ?_⟩
  intro j
  refine ⟨3 * G.N j, by have : j ≤ G.N j := G.heights.id_le j; omega, (G.count j).trans ?_⟩
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (G.a j + ·) ?_ ?_
    ((Set.finite_Icc 1 (3 * G.N j)).inter_of_right _)
  · intro b hb
    have := G.cols j b hb
    have := G.row j
    exact ⟨Set.add_mem_add (Set.mem_range_self j) (show b ∈ G.columns from ⟨j,hb⟩),
      by constructor <;> omega⟩
  · exact (add_right_injective (G.a j)).injOn

end Grid
end CoprimeSums
