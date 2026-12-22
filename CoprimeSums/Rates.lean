module

public import CoprimeSums.Grouped

/-!
# Concrete near-linear targets

All estimates are in natural numbers. This avoids any rounding convention
for real powers. The diagonal target eventually beats x^(p/(p+1)) for
every fixed natural number p, using a single function for all p.
-/

@[expose] public section

open Filter Finset
open scoped Pointwise

namespace CoprimeSums

/-- Division by a growing power of the binary length. -/
def logTarget (ω : ℕ → ℕ) (n : ℕ) := n / scale n ^ ω n

theorem logTarget_ok {ω : ℕ → ℕ} (hω : Tendsto ω atTop atTop) :
    Target (logTarget ω) := by
  intro d
  have h3 : Tendsto (fun n : ℕ => 3*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 3*n; omega) tendsto_id
  filter_upwards [scale_pow d, scale_tendsto.eventually (eventually_ge_atTop 6),
    (hω.comp h3).eventually (eventually_ge_atTop (d+1))] with N hN h6 hw
  have hsmall : scale N ^ d * 6 ≤ scale (3*N) ^ ω (3*N) := by
    have hle := scale_mono (show N ≤ 3*N by omega)
    calc
      _ ≤ scale (3*N)^d * scale (3*N) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hle _) (h6.trans hle)
      _ = _ ^ (d+1) := (pow_succ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (scale_pos _) hw
  have hmul := (Nat.mul_le_mul_left (logTarget ω (3*N)) hsmall).trans
    (Nat.div_mul_le_self _ _)
  rw [← mul_assoc] at hmul
  rw [add_mul,one_mul]
  omega

/-- Take the largest d ≤ n for which (2 L(n)^d)^d still fits below n. -/
def slow (n : ℕ) :=
  Nat.findGreatest (fun d => (2 * scale n ^ d)^d ≤ n) n

theorem slow_tendsto : Tendsto slow atTop atTop := by
  refine tendsto_atTop.mpr fun d => ?_
  filter_upwards [eventually_ge_atTop d,scale_pow (d*d+1),
    scale_tendsto.eventually (eventually_ge_atTop (2^d))] with n hd hp hl
  refine Nat.le_findGreatest hd ?_
  rw [mul_pow,← pow_mul]
  calc
    _ ≤ scale n * scale n ^ (d*d) := Nat.mul_le_mul_right _ hl
    _ = scale n^(d*d+1) := by rw [pow_succ,mul_comm]
    _ ≤ n := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans hp

def nearLinear := logTarget slow

theorem nearLinear_ok : Target nearLinear := logTarget_ok slow_tendsto

/-- A power comparison with no real asymptotics or limit interchange. -/
theorem nearLinear_lower (p : ℕ) :
    ∀ᶠ n in atTop, n^p ≤ nearLinear n ^ (p+1) := by
  filter_upwards [eventually_ge_atTop 1,
    slow_tendsto.eventually (eventually_ge_atTop (p+1))] with n hn hs
  let D := scale n ^ slow n
  have hd : 0 < D := pow_pos (scale_pos _) _
  have hslow : (2*D) ^ slow n ≤ n :=
    Nat.findGreatest_spec (P := fun d => (2 * scale n ^ d)^d ≤ n)
      (Nat.zero_le n) (by simpa)
  have hpow := (Nat.pow_le_pow_right (show 0 < 2*D by omega) hs).trans hslow
  have hD : D ≤ n :=
    (show D ≤ 2*D by omega).trans ((Nat.le_self_pow (Nat.succ_ne_zero p) _).trans hpow)
  have hdiv := Nat.div_pos hD hd
  have hx : n ≤ nearLinear n * (2*D) := by
    change n ≤ n / D * (2*D)
    have h' := Nat.lt_mul_div_succ n hd
    apply h'.le.trans
    rw [show n / D * (2*D) = D * (2 * (n / D)) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n by omega)
  rw [← pow_succ]
  apply (Nat.pow_le_pow_left hx (p+1)).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ hpow

/-- Test all exponents in [M,2M). At zero use the same test as at one. -/
def dyadic : Tests where
  I t := Ico (max 1 t) (2 * max 1 t)
  N _ j := 2^j
  nonempty := fun t => nonempty_Ico.mpr (by omega)
  late := by
    intro m
    filter_upwards [eventually_ge_atTop m] with t ht
    intro j hj
    exact (ht.trans ((le_max_right _ _).trans (mem_Ico.mp hj).1)).trans Nat.lt_two_pow_self.le

/-- The dyadic consequence in terms of the original counting function. -/
theorem dyadic_many {g ω : ℕ → ℕ} (h : GroupedSieve groupSize)
    (hg : Tendsto g atTop atTop) (hω : Tendsto ω atTop atTop) :
    ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ (A+B).Pairwise Nat.Coprime ∧
      (∀ a ∈ A, ∀ b ∈ B, ∀ a' ∈ A, ∀ b' ∈ B, a+b = a'+b' → a = a' ∧ b = b') ∧
      ∀ m, ∃ M ≥ m, M ≤ g M * ((Ico M (2*M)).filter fun j =>
        logTarget ω (3*2^j) ≤ sumsetCounting A B (3*2^j)).card := by
  obtain ⟨A,B,hA,hB,hpair,huniq,hgood⟩ := many_of_grouped h dyadic hg (logTarget_ok hω)
  refine ⟨A,B,hA,hB,hpair,huniq,fun m => ?_⟩
  obtain ⟨M,hM,hw⟩ := hgood (max 1 m)
  refine ⟨M,le_of_max_le_right hM,?_⟩
  simp only [dyadic,max_eq_right (le_of_max_le_left hM : 1 ≤ M),Nat.card_Ico,
    show 2*M - M = M by omega] at hw
  exact hw

end CoprimeSums
