module

public import CoprimeSums.Uniform.Count

/-!
# Prescribing the inverse counting function

The times X(t) and V(t) bound when we want the count to reach t.
The widths must dominate every fixed power of the index plus the
length in bits of the starting time. All estimates here are integral.
-/

@[expose] public section

open Filter

namespace CoprimeSums

def Subpower (f : ℕ → ℕ) := ∀ d : ℕ, ∀ᶠ n in atTop, f n ^ d ≤ n

def Superpower (X : ℕ → ℕ) := ∀ d : ℕ, ∀ᶠ t in atTop, t ^ d ≤ X t

theorem Superpower.late {X : ℕ → ℕ} (h : Superpower X) : Tendsto X atTop atTop :=
  tendsto_atTop_mono' atTop (show (fun t => t) ≤ᶠ[atTop] X by filter_upwards [h 1] with t ht; simpa using ht) tendsto_id

theorem Superpower.dominates {X : ℕ → ℕ} (h : Superpower X) (c d : ℕ) :
    ∀ᶠ t in atTop, c * (t + scale (X t)) ^ d ≤ X t := by
  filter_upwards [eventually_ge_atTop (c*2^d),h (d+1),h.late.eventually (scale_pow (d+1))]
    with t ht ht' hs
  let a := max t (scale (X t))
  have ha : a ^ (d+1) ≤ X t := by
    unfold a
    rcases le_total t (scale (X t)) with h₁|h₁
    · rw [max_eq_right h₁]; omega
    · rwa [max_eq_left h₁]
  calc
    _ ≤ c * (2*a)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold a; omega) _)
    _ = c * 2^d * a^d := by rw [mul_pow,mul_assoc]
    _ ≤ a * a^d := Nat.mul_le_mul_right _ (ht.trans (le_max_left _ _))
    _ = a^(d+1) := by rw [pow_succ,mul_comm]
    _ ≤ _ := ha

/-- A separation condition on the two prescribed times. -/
def Room (X V : ℕ → ℕ) :=
  ∀ d : ℕ, ∀ᶠ t in atTop, X t + (t + scale (X t)) ^ d ≤ V t

theorem Room.gap {X V : ℕ → ℕ} (h : Room X V) (d : ℕ) :
    ∀ᶠ t in atTop, X t + 2 * (t + scale (X t)) ^ d ≤ V t := by
  filter_upwards [eventually_ge_atTop 2,h (d+1)] with t ht h'
  rw [pow_succ, mul_comm (_ ^ d)] at h'
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _
    (ht.trans (Nat.le_add_right _ _))) _).trans h'

private def spaced {X V : ℕ → ℕ} (hx : Monotone X) (hv : Monotone V)
    (hs : Superpower X) (hr : Room X V) : Uniform.Windows where
  X := X
  W t := min (X t) ((V t - X t) / 2)
  Z t := X t + (V t - X t) / 2
  start := hx
  stop := by
    intro s t h
    have := hx h
    have := hv h
    dsimp
    omega
  width := fun _ => min_le_left _ _
  endpt := fun _ => Nat.add_le_add_left (min_le_right _ _) _
  large := by
    intro d
    filter_upwards [hr.gap d,hs.dominates 1 d] with t ht ht'
    omega

/-- Control at *all* sufficiently late indices, with relative errors
arbitrarily small, in both directions and for one fixed pair of sets. -/
theorem prescribed_times {X V : ℕ → ℕ} (hx : Monotone X) (hv : Monotone V)
    (hs : Superpower X) (hr : Room X V) :
    ∃ A B : Set ℕ, CoprimePair A B ∧ ∀ m : ℕ,
      ∀ᶠ t in atTop, (∀ n < X (t+1), m * sumsetCounting A B n ≤ (m+1)*t) ∧
        m*t ≤ (m+1)*sumsetCounting A B (V t) := by
  obtain ⟨A,B,hp,h⟩ := in_windows (spaced hx hv hs hr)
  refine ⟨A,B,hp,fun m => ?_⟩
  filter_upwards [h m,hr.gap 1] with t ht hg
  refine ⟨ht.1,ht.2.trans (Nat.mul_le_mul_left _ (sumsetCounting_mono A B ?_))⟩
  change X t + (V t-X t)/2+t ≤ V t
  rw [pow_one] at hg
  omega

/-- A target indexed by cutoffs rather than by its values. -/
structure Profile (f : ℕ → ℕ) : Prop where
  mono : Monotone f
  late : Tendsto f atTop atTop
  small : Subpower f

namespace Profile

variable {f : ℕ → ℕ} (h : Profile f)

theorem hit (t : ℕ) (h : Profile f) : ∃ n, t ≤ f n :=
  (h.late.eventually (eventually_ge_atTop t)).exists

/-- First cutoff at which the target has reached the specified value. -/
noncomputable def time (t : ℕ) : ℕ := Nat.find (h.hit t)

theorem reaches (t : ℕ) : t ≤ f (h.time t) := Nat.find_spec (h.hit t)

theorem time_le {t n : ℕ} : h.time t ≤ n ↔ t ≤ f n :=
  ⟨fun h' => (h.reaches _).trans (h.mono h'),Nat.find_min' (h.hit _)⟩

theorem before (n : ℕ) : n < h.time (f n+1) :=
  lt_of_not_ge fun he => (Nat.not_succ_le_self _) (h.time_le.mp he)

theorem increasing : Monotone h.time :=
  fun _ _ he => h.time_le.mpr (he.trans (h.reaches _))

theorem time_late : Tendsto h.time atTop atTop := by
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [eventually_ge_atTop (f k+1)] with t ht
  exact (h.before k).le.trans (h.increasing ht)

theorem growth : Superpower h.time := by
  intro d
  filter_upwards [h.time_late.eventually (h.small d)] with t ht
  exact (Nat.pow_le_pow_left (h.reaches t) d).trans ht

end Profile
end CoprimeSums
