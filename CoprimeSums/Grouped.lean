module

public import CoprimeSums.Weights
public import CoprimeSums.Many

/-!
# Reduction to a grouped Selberg sieve

We isolate an analytic input with uniform constants only in the two prime
estimates. No conclusion about recurring patterns, infinite sequences or
coprime grids is included in this input. See README.md for the connection to
Polymath8b, Tao–Ziegler and the Asaka-Astronage manuscript.
-/

@[expose] public section

open Finset Filter

namespace CoprimeSums

/-- Single and double prime estimates for a normalized weight function. -/
structure Marginals (c C : ℝ) (Y H : Finset ℕ) (w : ℕ → ℝ) : Prop where
  lower : ∀ a ∈ H, c ≤ H.card * mass Y w (primeAt a)
  upper : ∀ a ∈ H, ∀ d ∈ H, a ≠ d →
    (H.card : ℝ)^2 * mass Y w (primeAt a ∩ primeAt d) ≤ C

/-- Normalized nonnegative weights on a pre-sieved interval. The exponent
in the pointwise bound may grow with the tuple of shifts. -/
structure Weighted {J : ℕ → ℕ} {i : ℕ} (F : Family J (i+1))
    (c C : ℝ) (T N k : ℕ) (w : ℕ → ℝ) : Prop where
  nonneg : ∀ b ∈ candidates T N F.U, 0 ≤ w b
  total : ∑ b ∈ candidates T N F.U, w b = 1
  bound : ∀ b ∈ candidates T N F.U,
    N * w b ≤ (scale N : ℝ)^k * divisorBound F.U b
  marginals : ∀ j ≤ i, Marginals c C (candidates T N F.U) (F.H j) w

/-- The finite analytic hypothesis used below. -/
def GroupedSieve (J : ℕ → ℕ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
    ∀ (i : ℕ) (F : Family J (i+1)), Admissible F.U → ∀ T : ℕ,
      ∃ k : ℕ, ∀ᶠ N : ℕ in atTop, ∃ w : ℕ → ℝ, Weighted F c C T N k w

private theorem choose_parameter {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ 0 < u*c - u^2*C := by
  let u := c / (c + C)
  have hp : 0 < c + C := by positivity
  have hu : 0 < u := div_pos hc hp
  refine ⟨u,hu,(div_le_one hp).mpr (by linarith),?_⟩
  have h : u * (c + C) = c := div_mul_cancel₀ c hp.ne'
  have he : u*c - u^2*C = u^2*c := by
    have := congrArg (u * ·) h
    linarith
  rw [he]
  positivity

variable {J f g : ℕ → ℕ} {c C : ℝ} {i T N k : ℕ} {F : Family J (i+1)} {w : ℕ → ℝ}

theorem Weighted.concentration (h : Weighted F c C T N k w)
    (hu : F.U.Nonempty) (hb : ∀ a ∈ F.U, a ≤ N)
    (hn : 0 < N) (hk : 3 * F.U.card ≤ scale N) (s : Finset ℕ) :
    (N : ℝ) * mass (candidates T N F.U) w (joint s)^2 ≤
      (passing s (candidates T N F.U)).card *
        (scale N : ℝ)^(2*k + 1 + 2^(4 * F.U.card)) := by
  have hm := weight_moment hu hb (show candidates T N F.U ⊆ Ioc N (2*N)
    from filter_subset _ _) hn hk h.nonneg h.bound
  apply le_trans (mul_le_mul_of_nonneg_left (mass_sq_le s _ _) (Nat.cast_nonneg N))
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)

/-- Only one use of the prime estimates is needed. The two uniform constants
yield a single positive probability threshold for every stage. -/
theorem GroupedSieve.uniform (h : GroupedSieve J) (hJ : ∀ i, 0 < J i) :
    ∃ δ : ℝ, 0 < δ ∧ UniformSieve J δ := by
  obtain ⟨c,C,hc,hC,hs⟩ := h
  obtain ⟨u,hu,hu',hd⟩ := choose_parameter hc hC
  refine ⟨u*c-u^2*C,hd,?_⟩
  intro i F ha T
  obtain ⟨k,hk⟩ := hs i F ha T
  have hnz (j : ℕ) (hj : j ≤ i) : (F.H j).Nonempty := by
    rw [← card_pos,F.size j (by omega)]
    exact hJ j
  have hu'F : F.U.Nonempty := (hnz i le_rfl).mono (F.sub (Nat.lt_succ_self i))
  refine ⟨2*k + 1 + 2^(4 * F.U.card),?_⟩
  filter_upwards [hk,eventually_ge_atTop (F.U.sup id),
    eventually_ge_atTop (2^(3 * F.U.card)),eventually_ge_atTop 1] with N hN hb hl hpos
  obtain ⟨w,hw⟩ := hN
  refine ⟨asLaw hw.nonneg hw.total,?_,?_⟩
  · intro j hj
    exact mass_union primeAt hu.le hu' hC (hnz j hj) hw.nonneg
      (hw.marginals j hj).lower (hw.marginals j hj).upper
  · intro s _
    exact hw.concentration hu'F (fun a ha => (le_sup (f := id) ha).trans hb)
      hpos (scale_ge hl) s

/-- One fixed pair succeeds at many of the specified cutoffs in arbitrarily
late tests. The counting target and reciprocal fraction are prescribed
before constructing the pair. -/
theorem many_of_grouped (h : GroupedSieve groupSize) (K : Tests)
    (hg : Tendsto g atTop atTop) (hf : Target f) : Many K g f := by
  obtain ⟨δ,hd,hs⟩ := h.uniform groupSize_pos
  exact many_of_sieve K hg groupSize_pos hd hs hf

end CoprimeSums
