module

public import CoprimeSums.Basic
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# How much survives the removal of residue classes?

A deliberately coarse bound suffices. The elementary primorial estimate
controls the number of primes in each dyadic interval. Bernoulli's inequality
then gives a telescoping lower bound for the product. In particular, this
step does not need an asymptotic prime number theorem or Mertens' theorem.
-/

@[expose] public section

open Finset

namespace CoprimeSums

def window (T x : ℕ) : Finset ℕ := (Nat.primesLE x).filter (T < ·)

theorem mem_window {p T x : ℕ} :
    p ∈ window T x ↔ p ≤ x ∧ Nat.Prime p ∧ T < p := by
  simp only [window, mem_filter, Nat.mem_primesLE, and_assoc]

noncomputable def retain (D : ℕ) (S : Finset ℕ) : ℝ :=
  ∏ p ∈ S, (1 - (D : ℝ) / p)

theorem factor_nonneg {D p : ℕ} (hp : D < p) : 0 ≤ 1 - (D : ℝ) / p := by
  have h : (D : ℝ) < p := by exact_mod_cast hp
  exact sub_nonneg.mpr ((div_le_one ((Nat.cast_nonneg D).trans_lt h)).mpr h.le)

theorem retain_nonneg {D : ℕ} {S : Finset ℕ} (h : ∀ p ∈ S, D < p) :
    0 ≤ retain D S := prod_nonneg fun p hp => factor_nonneg (h p hp)

theorem dyadic_card (k T : ℕ) :
    k * (window (max T (2^k)) (2^(k+1))).card ≤ 4 * 2^k := by
  let S := window (max T (2^k)) (2^(k+1))
  have h : 2 ^ (k * S.card) ≤ (2 : ℕ) ^ (4 * 2^k) := by
    calc
      2 ^ (k * S.card) = ∏ _ ∈ S, (2 : ℕ)^k := by rw [pow_mul, prod_const]
      _ ≤ ∏ p ∈ S, p := by
        apply Finset.prod_le_prod
        intro p hp
        exact ((le_max_right _ _).trans_lt (mem_window.mp hp).2.2).le
      _ ≤ primorial (2^(k+1)) := by
        rw [primorial_eq_prod_primesLE]
        exact prod_le_prod_of_subset_of_one_le (filter_subset _ _)
          (fun p hp _ => (Nat.prime_of_mem_primesLE hp).one_le)
      _ ≤ 4 ^ (2^(k+1)) := primorial_le_four_pow _
      _ = (2 : ℕ) ^ (4 * 2^k) := by
        rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul, pow_succ (2 : ℕ) k]
        ring
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

private theorem dyadic_loss {k D : ℕ} (hk : 8 * D ≤ k) (hk' : 0 < k) (T : ℕ) :
    1 - 4 * (D : ℝ) / k ≤ retain D (window (max T (2^k)) (2^(k+1))) := by
  let S := window (max T (2^k)) (2^(k+1))
  have hcard : (k : ℝ) * S.card ≤ 4 * (2 : ℝ)^k := by exact_mod_cast dyadic_card k T
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk'
  have hD : (D : ℝ) ≤ 2^k := by
    exact_mod_cast (show D ≤ 2^k from (show D ≤ k by omega).trans Nat.lt_two_pow_self.le)
  have hratio := (div_le_one (by positivity : 0 < (2 : ℝ)^k)).mpr hD
  calc
    1 - 4 * (D : ℝ) / k ≤ 1 + S.card * (-(D / (2 : ℝ)^k)) := by
      have hh := mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg D : 0 ≤ (D : ℝ))
      field_simp
      linarith
    _ ≤ (1 + (-(D / (2 : ℝ)^k))) ^ S.card :=
      one_add_mul_le_pow (by linarith) _
    _ ≤ retain D S := by
      unfold retain
      rw [← prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => by linarith) ?_
      intro p hp
      rw [← sub_eq_add_neg]
      have hp' : 2^k ≤ (p : ℝ) := by
        exact_mod_cast ((le_max_right _ _).trans_lt (mem_window.mp hp).2.2).le
      exact sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hp') _

private theorem dyadic_step {k D : ℕ} (hk : 8 * D ≤ k) (hk' : 0 < k) (T : ℕ) :
    (k : ℝ) ^ (8*D) ≤ ((k : ℝ)+1) ^ (8*D) *
      retain D (window (max T (2^k)) (2^(k+1))) := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk'
  have hd : 8 * (D : ℝ) ≤ k := by exact_mod_cast hk
  have h : 0 ≤ 1 - 4 * (D : ℝ) / k := by
    rw [sub_nonneg, div_le_one hk0]
    linarith
  have hbern : 1 + 8 * (D : ℝ) / k ≤ (1 + 1 / (k : ℝ)) ^ (8*D) := by
    have := one_add_mul_le_pow (show -2 ≤ 1 / (k : ℝ) by linarith [one_div_pos.mpr hk0]) (8*D)
    push_cast at this
    simpa only [← mul_div_assoc, mul_one] using this
  have hl : 1 ≤ (1 + 8 * (D : ℝ) / k) * (1 - 4 * (D : ℝ) / k) := by
    have hm := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg D : 0 ≤ (D : ℝ))
    field_simp
    linarith
  have hi := hl.trans (mul_le_mul hbern (dyadic_loss hk hk' T) h (by positivity))
  rw [show 1 + 1 / (k : ℝ) = (k+1) / (k : ℝ) by field_simp, div_pow,
    div_mul_eq_mul_div, le_div_iff₀ (by positivity),
    one_mul] at hi
  exact hi

/-- Removing at most a D/p fraction at each prime costs a fixed power of
the dyadic scale, uniformly in the final cutoff. -/
theorem retain_bound {D T k : ℕ} (hd : 0 < D) (ht : 2^(8*D) ≤ T) (hk : 8*D ≤ k) :
    1 ≤ (k : ℝ) ^ (8*D) * retain D (window T (2^k)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have he : window T (2^(8*D)) = ∅ := by
      ext p
      simp only [mem_window, notMem_empty, iff_false]
      omega
    rw [he, retain, prod_empty, mul_one]
    exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ 8*D by omega))
  | succ k hk ih =>
    let A := window T (2^k)
    let B := window (max T (2^k)) (2^(k+1))
    have hle : (2 : ℕ)^k ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hu : window T (2^(k+1)) = A ∪ B := by
      ext p
      simp only [A, B, mem_union, mem_window]
      grind
    have hdis : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro p ha hb
      have := (mem_window.mp ha).1
      have := (mem_window.mp hb).2.2
      omega
    have hprod : retain D (A ∪ B) = retain D A * retain D B := prod_union hdis
    have hpos : 0 ≤ retain D A := by
      apply retain_nonneg
      intro p hp
      have := (mem_window.mp hp).2.2
      have : 8*D < 2^(8*D) := Nat.lt_two_pow_self
      omega
    rw [Nat.cast_succ, hu, hprod, mul_comm (retain D A) (retain D B), ← mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_right (dyadic_step hk (by omega) T) hpos)

end CoprimeSums
