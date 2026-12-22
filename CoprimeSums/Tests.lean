module

public import CoprimeSums.Finite

/-!
# Averages over prescribed finite lists of scales

For each test t choose finitely many scales N(t,j), with repetitions allowed.
Their minimum tends to infinity. We will meet a prescribed target at many
of these scales in a single test, for arbitrarily large t. Repetition gives
integer weights without any extra measure theory.
-/

@[expose] public section

open Finset Filter
open scoped Pointwise

namespace CoprimeSums

structure Tests where
  I : ℕ → Finset ℕ
  N : ℕ → ℕ → ℕ
  nonempty : ∀ t, (I t).Nonempty
  late : ∀ m, ∀ᶠ t in atTop, ∀ j ∈ I t, m ≤ N t j

/-- At arbitrarily late tests, the *same* pair succeeds on a fraction at
least 1/g(t) of the test, with all representations distinct. -/
def Many (K : Tests) (g f : ℕ → ℕ) : Prop :=
  ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ (A + B).Pairwise Nat.Coprime ∧
    (∀ a ∈ A, ∀ b ∈ B, ∀ a' ∈ A, ∀ b' ∈ B, a + b = a' + b' → a = a' ∧ b = b') ∧
    ∀ m, ∃ t ≥ m, (K.I t).card ≤ g t * ((K.I t).filter fun j =>
      f (3 * K.N t j) ≤ sumsetCounting A B (3 * K.N t j)).card

/-- Unlike FiniteSieve, this estimate is needed at every sufficiently
large N, with the shifts and the pre-sieve threshold held fixed. -/
def UniformSieve (J : ℕ → ℕ) (δ : ℝ) : Prop :=
  ∀ (i : ℕ) (F : Family J (i+1)), Admissible F.U → ∀ T : ℕ,
    ∃ d : ℕ, ∀ᶠ N : ℕ in atTop, ∃ μ : Law,
      (∀ j ≤ i, δ ≤ μ.mass (hits (F.H j))) ∧
      ∀ s ⊆ F.U, (N : ℝ) * (μ.mass (joint s))^2 ≤
        (passing s (candidates T N F.U)).card * (scale N : ℝ)^d

theorem UniformSieve.finite {J : ℕ → ℕ} {δ : ℝ} (hs : UniformSieve J δ) :
    FiniteSieve J δ := by
  intro i F ha T
  obtain ⟨d,h⟩ := hs i F ha T
  exact ⟨d,fun m => ((eventually_ge_atTop m).and h).exists⟩

namespace Tests

variable (K : Tests)

theorem lift {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) :
    ∀ᶠ t in atTop, ∀ j ∈ K.I t, P (K.N t j) := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp h
  filter_upwards [K.late m] with t ht
  exact fun j hj => hm _ (ht j hj)

noncomputable def average (t : ℕ) (μ : ℕ → Law) : Law where
  mass E := (∑ j ∈ K.I t, (μ (K.N t j)).mass E) / (K.I t).card
  zero := by simp [Law.zero]
  one := by
    have h : 0 < ((K.I t).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (K.nonempty t))
    simp [Law.one, div_self h.ne']
  mono := by
    intro E D he
    exact div_le_div_of_nonneg_right (sum_le_sum fun j _ => (μ (K.N t j)).mono he)
      (by positivity)
  add := by
    intro E D
    rw [← add_div, ← add_div, ← sum_add_distrib, ← sum_add_distrib]
    exact congrArg (· / ((K.I t).card : ℝ)) (sum_congr rfl (fun _ _ => Law.add _ _ _))

theorem average_lower {μ : ℕ → Law} {δ : ℝ} {E : Set ℕ} {t : ℕ}
    (h : ∀ j ∈ K.I t, δ ≤ (μ (K.N t j)).mass E) :
    δ ≤ (K.average t μ).mass E := by
  have hp : 0 < ((K.I t).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (K.nonempty t))
  rw [average, le_div_iff₀ hp, mul_comm]
  simpa only [sum_const, nsmul_eq_mul] using
    (sum_le_sum (s := K.I t) (f := fun _ => δ) (g := fun j => (μ (K.N t j)).mass E) h)

/-- If i times the average probability reaches 1, at least a fraction
1/(2i) of the scales have probability at least 1/(2i). -/
theorem average_many {μ : ℕ → Law} {i t : ℕ} {E : Set ℕ}
    (hz : 1 ≤ (i : ℝ) * (K.average t μ).mass E) :
    ∃ G ⊆ K.I t, (K.I t).card ≤ 2*i * G.card ∧
      ∀ j ∈ G, 1 ≤ ((2*i : ℕ) : ℝ) * (μ (K.N t j)).mass E := by
  classical
  let z := fun j => (μ (K.N t j)).mass E
  let r : ℝ := 2 * (i : ℝ)
  let G := (K.I t).filter (fun j => 1 ≤ r * z j)
  have hp : 0 < ((K.I t).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (K.nonempty t))
  change 1 ≤ (i : ℝ) * ((∑ j ∈ K.I t, z j) / (K.I t).card) at hz
  rw [← mul_div_assoc, le_div_iff₀ hp, one_mul] at hz
  have h : r * (∑ j ∈ K.I t, z j) ≤ (K.I t).card + (G.card : ℝ) * r := by
    calc
      _ = ∑ j ∈ K.I t, r * z j := mul_sum _ _ _
      _ ≤ ∑ j ∈ K.I t, (1 + if 1 ≤ r * z j then r else 0) := by
        refine sum_le_sum fun j hj => ?_
        split
        · have hl : z j ≤ 1 := Law.le_one _ _
          have hr : 0 ≤ r := by unfold r; positivity
          linarith [mul_le_of_le_one_right hr hl]
        · linarith
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter]
        simp only [sum_const, nsmul_eq_mul, mul_one, G]
  refine ⟨G, filter_subset _ _, ?_, ?_⟩
  · have hn : ((K.I t).card : ℝ) ≤ 2 * (i : ℝ) * G.card := by unfold r at h; linarith
    exact_mod_cast hn
  · intro j hj
    push_cast
    exact (mem_filter.mp hj).2

end Tests

/-- A pattern can be reserved on a positive proportion of arbitrarily late
tests. The multiplier B can be chosen after the pattern is fixed. -/
def Recurs (K : Tests) (f : ℕ → ℕ) (i T : ℕ) (U s : Finset ℕ) : Prop :=
  ∀ B m : ℕ, ∃ t ≥ m, ∃ G ⊆ K.I t, (K.I t).card ≤ 2*i * G.card ∧
    ∀ j ∈ G, B * (f (3 * K.N t j) + 1) ≤
      (passing s (candidates T (K.N t j) U)).card

private theorem scaled_count {N x r d B y : ℕ} {z : ℝ}
    (hB : B ≤ scale N) (hr : r ≤ scale N)
    (hf : (y+1) * scale N ^ (d+3) ≤ N)
    (hz : 1 ≤ (r : ℝ) * z)
    (hs : (N : ℝ) * z^2 ≤ (x : ℝ) * (scale N : ℝ)^d) :
    B * (y + 1) ≤ x := by
  have hr' : (r : ℝ) ≤ scale N := Nat.cast_le.mpr hr
  have hN : (N : ℝ) ≤ x * (scale N : ℝ) ^ (d+2) := by
    calc
      (N : ℝ) ≤ N * ((r : ℝ)*z)^2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hz)
      _ = N * z^2 * (r : ℝ)^2 := by ring
      _ ≤ (x : ℝ) * (scale N : ℝ)^d * (scale N : ℝ)^2 :=
        mul_le_mul hs (pow_le_pow_left₀ (by positivity) hr' _) (by positivity) (by positivity)
      _ = _ := by rw [pow_add, mul_assoc]
  have hn : N ≤ x * scale N ^ (d+2) := by exact_mod_cast hN
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (scale_pos N) (d+2))
  apply le_trans _ (hf.trans hn)
  rw [pow_succ (scale N) (d+2), mul_comm B, mul_assoc, mul_comm B]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hB)

/-- Choose a single law representing the recurring large events in the
averages. Only finitely many events need to be checked at each step. -/
theorem recurrent_law {J f : ℕ → ℕ} {δ : ℝ}
    (K : Tests) (hf : Target f) (hs : UniformSieve J δ)
    (i : ℕ) (F : Family J (i+1)) (ha : Admissible F.U) (T : ℕ) :
    ∃ ν : Law, (∀ j ≤ i, δ ≤ ν.mass (hits (F.H j))) ∧
      ∀ s ⊆ F.U, 1 ≤ (i : ℝ) * ν.mass (joint s) → Recurs K f i T F.U s := by
  classical
  obtain ⟨d,h⟩ := hs i F ha T
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  have allN (n : ℕ) := hm (max m n) (le_max_left _ _)
  choose μ hit cnt using allN
  let big (s : Finset ℕ) (t : ℕ) := 1 ≤ (i : ℝ) * (K.average t μ).mass (joint s)
  have ok : ∀ᶠ t in stages, ∀ s ∈ F.U.powerset, big s t → ∀ᶠ u in stages, big s u := by
    rw [eventually_all_finset]
    intro s _
    by_cases hb : ∀ᶠ u in stages, big s u
    · exact Eventually.of_forall fun _ _ => hb
    · have h' := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hb)
      exact h'.mono fun _ hn hnow => (hn hnow).elim
  obtain ⟨t,ht⟩ := ok.exists
  refine ⟨K.average t μ,fun j hj => K.average_lower (fun _ _ => hit _ j hj),?_⟩
  intro s hs' hbig B l
  have hscale := K.lift (hf (d+3))
  have hlate := K.late (max m (max (2^B) (2^(2*i))))
  have hgood := ht s (mem_powerset.mpr hs') hbig
  obtain ⟨u, ⟨hu,hL,hf'⟩,h'⟩ := (((eventually_ge_atTop l).and (hlate.and hscale)).filter_mono
    stages_le |>.and hgood).exists
  obtain ⟨G,hG,hcard,hz⟩ := K.average_many h'
  refine ⟨u,hu,G,hG,hcard,?_⟩
  intro j hj
  have h1 := hL j (hG hj)
  have h2 := le_of_max_le_right h1
  have h3 := cnt (K.N u j) s hs'
  rw [max_eq_right (le_of_max_le_left h1)] at h3
  exact scaled_count (scale_ge (le_of_max_le_left h2)) (scale_ge (le_of_max_le_right h2))
    (hf' j (hG hj)) (hz j hj) h3

/-- The pre-sieve cutoff can be chosen after selecting the pattern. The
logarithmic loss and the starting point are allowed to depend on this cutoff. -/
theorem stable_law {J f : ℕ → ℕ} {δ : ℝ}
    (K : Tests) (hf : Target f) (hs : UniformSieve J δ)
    (i : ℕ) (F : Family J (i+1)) (ha : Admissible F.U) :
    ∃ ν : Law, (∀ j ≤ i, δ ≤ ν.mass (hits (F.H j))) ∧
      ∀ s ⊆ F.U, 1 ≤ (i : ℝ) * ν.mass (joint s) →
        ∀ᶠ T in stages, Recurs K f i T F.U s := by
  classical
  choose ν hit good using recurrent_law K hf hs i F ha
  let big (s : Finset ℕ) (t : ℕ) := 1 ≤ (i : ℝ) * (ν t).mass (joint s)
  have ok : ∀ᶠ t in stages, ∀ s ∈ F.U.powerset, big s t → ∀ᶠ u in stages, big s u := by
    rw [eventually_all_finset]
    intro s _
    by_cases hb : ∀ᶠ u in stages, big s u
    · exact Eventually.of_forall fun _ _ => hb
    · have h' := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hb)
      exact h'.mono fun _ hn hnow => (hn hnow).elim
  obtain ⟨t,ht⟩ := ok.exists
  refine ⟨ν t,hit t,fun s hsub hz => ?_⟩
  filter_upwards [ht s (mem_powerset.mpr hsub) hz] with u hu
  exact good u s hsub hu

end CoprimeSums
