module

public import CoprimeSums.Uniform.Bounds

/-!
# Subpolynomial growth at every sufficiently large cutoff

The lower bound holds without any monotonicity assumption on the
target. For a nondecreasing unbounded subpolynomial target satisfying
a doubling bound we realize the specified Θ class. These statements
do not depend on an analytic sieve hypothesis.
-/

@[expose] public section

open Filter Finset Asymptotics
open scoped Pointwise

namespace CoprimeSums

variable {f g : ℕ → ℕ}

theorem Subpower.pointwise_max (hf : Subpower f) (hg : Subpower g) :
    Subpower (fun n => max (f n) (g n)) := by
  intro d
  filter_upwards [hf d,hg d] with n h₁ h₂
  rcases le_total (f n) (g n) with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem Subpower.mul_const (hf : Subpower f) (c : ℕ) :
    Subpower (fun n => c * f n) := by
  intro d
  filter_upwards [hf (d+1),eventually_ge_atTop ((c * c^d)^d)] with n h₁ h₂
  rcases le_total (c^d) (f n) with h|h
  · rw [mul_pow]
    apply (Nat.mul_le_mul_right _ h).trans
    rwa [pow_succ,mul_comm] at h₁
  · exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) _).trans h₂

private theorem running_max (hf : Subpower f) : Subpower (fun n => (range (n+1)).sup f) := by
  intro d
  obtain ⟨m,hm⟩ := eventually_atTop.1 (hf d)
  filter_upwards [eventually_ge_atTop ((range m).sup f ^ d)] with n hn
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup (range (n+1)) (nonempty_range_iff.mpr (by omega)) f
  rw [he]
  rcases lt_or_ge i m with h|h
  · exact (Nat.pow_le_pow_left (le_sup (f := f) (mem_range.mpr h)) _).trans hn
  · exact (hm _ h).trans (Nat.le_of_lt_succ (mem_range.mp hi))

theorem scale_subpower : Subpower scale := by
  intro d
  filter_upwards [scale_pow d] with n hn
  omega

theorem Subpower.envelope (hf : Subpower f) :
    ∃ g, Profile g ∧ ∀ n, 2 * f n ≤ g n := by
  let g := fun n => max (scale n) ((range (n+1)).sup fun i => 2 * f i)
  refine ⟨g,⟨?_,?_,scale_subpower.pointwise_max (running_max (hf.mul_const 2))⟩,?_⟩
  · exact fun _ _ h => max_le_max (scale_mono h) (sup_mono (range_mono (Nat.succ_le_succ h)))
  · exact tendsto_atTop_mono (fun _ => le_max_left _ _) scale_tendsto
  · intro n
    exact (le_sup (f := fun i => 2*f i) (mem_range.mpr (Nat.lt_succ_self n))).trans
      (le_max_right _ _)

private theorem halves (h : Superpower g) : Superpower (fun t => g t / 2) := by
  intro d
  filter_upwards [h (d+1),eventually_ge_atTop 2] with t ht ht'
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  rw [pow_succ] at ht
  exact (Nat.mul_le_mul_left _ ht').trans ht

/-- The loss in the upper estimate is a doubling of the cutoff. Both
multiplicative errors can be made arbitrarily small for one pair. -/
theorem all_scales (h : Profile f) :
    ∃ A B : Set ℕ, CoprimePair A B ∧ ∀ m : ℕ, ∀ᶠ n in atTop,
      m * f n ≤ (m+1) * sumsetCounting A B n ∧
      m * sumsetCounting A B n ≤ (m+1) * f (2*n+1) := by
  let X := fun t => h.time t / 2
  have hx : Monotone X := fun _ _ h' => Nat.div_le_div_right (h.increasing h')
  have hs : Superpower X := halves h.growth
  have hr : Room X h.time := by
    intro d
    filter_upwards [hs.dominates 1 d] with t ht
    have hX : 2 * X t ≤ h.time t := Nat.mul_div_le _ _
    omega
  obtain ⟨A,B,hp,hb⟩ := prescribed_times hx h.increasing hs hr
  refine ⟨A,B,hp,fun m => ?_⟩
  have hg : Tendsto (fun n => f (2*n+1)) atTop atTop :=
    tendsto_atTop_mono (fun n => h.mono (by omega : n ≤ 2*n+1)) h.late
  filter_upwards [h.late.eventually (hb m),hg.eventually (hb m)] with n hn hn'
  constructor
  · exact hn.2.trans (Nat.mul_le_mul_left _
      (sumsetCounting_mono A B (h.time_le.mpr le_rfl)))
  · apply hn'.1
    unfold X
    have := h.before (2*n+1)
    omega

/-- Every subpolynomial target, even a bounded or oscillating one,
is eventually a lower bound at every cutoff. -/
theorem dominates_subpower (h : Subpower f) :
    ∃ A B : Set ℕ, CoprimePair A B ∧ ∀ᶠ n in atTop, f n ≤ sumsetCounting A B n := by
  obtain ⟨g,hg,hb⟩ := h.envelope
  obtain ⟨A,B,hp,hw⟩ := all_scales hg
  refine ⟨A,B,hp,?_⟩
  filter_upwards [hw 1] with n hn
  have := hb n
  omega

/-- A precise sufficient condition for membership in the answer to #432. -/
def Attained (f : ℕ → ℝ) : Prop :=
  ∃ A B : Set ℕ, CoprimePair A B ∧ (fun n => (sumsetCounting A B n : ℝ)) =Θ[atTop] f

theorem Attained.mem {family : Set (ℕ → ℝ)} (h : IsAnswer family)
    {F : ℕ → ℝ} (hf : Attained F) (hp : ∀ᶠ n in atTop, 0 ≤ F n) : F ∈ family := by
  obtain ⟨A,B,hab,he⟩ := hf
  rw [h]
  exact ⟨hp,A,B,hab.left,hab.right,hab.pair,he⟩

theorem bigO_nat {c : ℕ} (h : ∀ᶠ n in atTop, f n ≤ c * g n) :
    (fun n => (f n : ℝ)) =O[atTop] (fun n => (g n : ℝ)) := by
  apply IsBigO.of_bound (c : ℝ)
  filter_upwards [h] with n hn
  simp only [Real.norm_natCast]
  exact_mod_cast hn

/-- Exact growth up to constants for an unbounded nondecreasing
subpolynomial target with bounded doubling ratio. -/
theorem theta_of_doubling (h : Profile f) {C : ℕ}
    (hd : ∀ᶠ n in atTop, f (2*n+1) ≤ C * f n) :
    Attained (fun n => (f n : ℝ)) := by
  obtain ⟨A,B,hp,hw⟩ := all_scales h
  refine ⟨A,B,hp,bigO_nat (f := sumsetCounting A B) (g := f) (c := 2*C) ?_,
    bigO_nat (f := f) (g := sumsetCounting A B) (c := 2) ?_⟩
  · filter_upwards [hw 1,hd] with n hn hn'
    rw [mul_assoc]
    omega
  · filter_upwards [hw 1] with n hn
    omega

end CoprimeSums
