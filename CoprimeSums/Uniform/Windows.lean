module

public import CoprimeSums.Uniform.Rectangle
public import CoprimeSums.Growth

/-!
# Placement of rows and columns

For an index u a row goes into [X(u), X(u)+W(u)). The right endpoint
is bounded by Z(u). The width must eventually dominate every fixed power
of u and the number of digits of X(u). Columns may be much larger, but
they stay within a bound on the number of digits which also works at
all later steps. The polynomial dependence of the sieve exponent on
the number of classes matters here.
-/

@[expose] public section

open Filter Finset

namespace CoprimeSums.Uniform

structure Windows where
  X : ℕ → ℕ
  W : ℕ → ℕ
  Z : ℕ → ℕ
  start : Monotone X
  stop : Monotone Z
  width : ∀ u, W u ≤ X u
  endpt : ∀ u, X u + W u ≤ Z u
  large : ∀ d : ℕ, ∀ᶠ u in atTop, (u + scale (X u)) ^ d ≤ W u

private theorem exponent_bound {r y : ℕ} (hy : 100000000 ≤ y) (hr : r ≤ y) :
    Brun.exponent r ≤ y^4 := by
  have h₁ : 8192*(r+1)^2+1 ≤ 32769*y^2 := by nlinarith
  have h₂ : 4*r + 11 ≤ 15*y := by omega
  have h := Nat.mul_le_mul h₁ h₂
  unfold Brun.exponent Brun.outerCost Brun.innerCost Brun.groupCost
  rw [pow_succ y 3]
  have hy' : 1 ≤ y^3 := Nat.one_le_pow _ _ (by omega)
  nlinarith [Nat.mul_le_mul_left (y^3) hy]

private theorem column_cost {r y : ℕ} (hy : 100000000 ≤ y) (hr : r ≤ y) :
    (y^10) ^ Brun.exponent r ≤ 2^(y^6) := by
  apply (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := y)).le 10) _).trans
  rw [← pow_mul 2 y 10, ← pow_mul 2]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left y (show 10 ≤ y by omega)) (exponent_bound hy hr)).trans
  exact le_of_eq (by ring)

private theorem restrictions {A B : Finset ℕ} {y : ℕ} (hy : 100000000 ≤ y)
    (ca : A.card ≤ y) (cb : B.card ≤ y)
    (ha : ∀ a ∈ A, a ≤ 2*2^(y^6)) (hb : ∀ b ∈ B, b ≤ 2*2^(y^6)) :
    (Rect.primes A B).card ≤ y^10 := by
  have he : 2^(y^6+1) = 2 * 2^(y^6) := by rw [pow_succ,mul_comm]
  apply (Rect.count (L := y^6+1) (by rw [he]; exact ha) (by rw [he]; exact hb)).trans
  have ha' := Nat.mul_le_mul ca cb
  have hb' := Nat.mul_le_mul cb cb
  have hz : 1 ≤ y^6 := Nat.one_le_pow _ _ (by omega)
  have h₂ : 6 ≤ y*y := by nlinarith
  calc
    _ ≤ (y*y + y*y) * (3*y^6) := Nat.mul_le_mul (Nat.add_le_add ha' hb') (by omega)
    _ = 6*y^8 := by ring
    _ ≤ y*y*y^8 := Nat.mul_le_mul_right _ h₂
    _ = _ := by ring

namespace Windows

variable (F : Windows)

def size (u : ℕ) := u + scale (F.X u)
def top (u : ℕ) := 2 ^ (F.size u ^ 6)
def Small (u : ℕ) (A : Finset ℕ) := ∀ a ∈ A, a ≤ 2 * F.top u

/-- After this threshold, any index at least k can be used with r columns. -/
def Ready (k r : ℕ) := ∀ u ≥ k, (F.size u ^ 10) ^ Brun.exponent r ≤ F.W u

theorem ready_late (r : ℕ) : ∀ᶠ k in atTop, F.Ready k r := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (F.large (10 * Brun.exponent r))
  filter_upwards [eventually_ge_atTop k] with l hl
  intro u hu
  rw [← pow_mul]
  exact hk u (hl.trans hu)

variable {F} {k l u v r : ℕ} {A B : Finset ℕ}

theorem Ready.mono (h : F.Ready k r) (hk : k ≤ l) : F.Ready l r :=
  fun u hu => h u (hk.trans hu)

theorem Ready.fit (h : F.Ready k r) (hu : k ≤ u) : u ≤ F.W u := by
  calc
    u ≤ F.size u := Nat.le_add_right _ _
    _ ≤ F.size u ^ 10 := Nat.le_self_pow (by decide) _
    _ ≤ (F.size u ^ 10) ^ Brun.exponent r :=
      Nat.le_self_pow (by unfold Brun.exponent; omega) _
    _ ≤ _ := h u hu

theorem Small.mono (h : F.Small u A) (hu : u ≤ v) : F.Small v A := by
  intro a ha
  have hz : F.size u ≤ F.size v := Nat.add_le_add hu (scale_mono (F.start hu))
  exact (h a ha).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_left hz _)))

theorem X_top (F : Windows) (u : ℕ) : F.X u ≤ F.top u := by
  have hs : scale (F.X u) ≤ F.size u ^ 6 :=
    (Nat.le_add_left _ _).trans (Nat.le_self_pow (by decide) _)
  exact (show F.X u ≤ 2 ^ scale (F.X u) by have := scale_cut (F.X u); omega).trans
    (Nat.pow_le_pow_right (by decide) hs)

theorem add_row (h : Rect A B) (hl : 2 ≤ A.card) (hr : B.Nonempty)
    (ca : A.card ≤ u) (cb : B.card ≤ u) (ha : F.Small u A) (hb : F.Small u B)
    (hk : 100000000 ≤ k) (hu : k ≤ u) (hw : F.Ready k B.card) :
    ∃ x, F.X u ≤ x ∧ x ≤ F.Z u ∧ x ∉ A ∧ Rect (insert x A) B ∧ F.Small u (insert x A) := by
  have hs : u ≤ F.size u := Nat.le_add_right _ _
  have hsize := (hk.trans hu).trans hs
  have hc := restrictions hsize (ca.trans hs) (cb.trans hs) ha hb
  have hp : 2 ≤ F.size u ^ 10 := (show 2 ≤ F.size u by omega).trans (Nat.le_self_pow (by decide) _)
  have hx := (hw.fit hu).trans (F.width u)
  obtain ⟨x,h₁,h₂,h₃,h₄⟩ := h.extend hl hr hp hc (hw u hu) (by omega : 0 < F.X u)
  refine ⟨x,h₁,h₂.le.trans (F.endpt u),h₃,h₄,?_⟩
  intro a ha'
  rcases mem_insert.mp ha' with rfl|ha'
  · have := F.width u
    have := F.X_top u
    omega
  · exact ha a ha'

theorem add_column (h : Rect A B) (hl : A.Nonempty) (hr : 2 ≤ B.card)
    (ca : A.card ≤ u) (cb : B.card ≤ u) (ha : F.Small u A) (hb : F.Small u B)
    (hu : 100000000 ≤ u) :
    ∃ x, F.X u ≤ x ∧ x ∉ B ∧ Rect A (insert x B) ∧ F.Small u (insert x B) := by
  have hs : u ≤ F.size u := Nat.le_add_right _ _
  have hsize := hu.trans hs
  have hc := restrictions hsize (cb.trans hs) (ca.trans hs) hb ha
  have hp : 2 ≤ F.size u ^ 10 := (show 2 ≤ F.size u by omega).trans (Nat.le_self_pow (by decide) _)
  have hx : 0 < F.top u := by unfold top; positivity
  obtain ⟨x,h₁,h₂,h₃,h₄⟩ := h.swap.extend hr hl hp hc (column_cost hsize (ca.trans hs)) hx
  refine ⟨x,(F.X_top u).trans h₁,h₃,h₄.swap,?_⟩
  intro b hb'
  rcases mem_insert.mp hb' with rfl|hb'
  · change _ < F.top u + F.top u at h₂
    omega
  · exact hb b hb'

end Windows

end CoprimeSums.Uniform
