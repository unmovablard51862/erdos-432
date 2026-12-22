module

public import CoprimeSums.Residues
public import CoprimeSums.Growth

/-!
# A finite input and a target growth condition

The hypothesis in this file concerns one fixed finite list of shifts at a
time. Its constants may depend arbitrarily on that list. Only the probability
of hitting a block is required to have a positive uniform lower bound.
-/

@[expose] public section

open Finset Filter

namespace CoprimeSums

/-- f is small enough that every fixed logarithmic loss can be absorbed.
The construction counts at 3N, so only these values of f enter the condition. -/
def Target (f : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∀ᶠ N in atTop, (f (3*N) + 1) * (scale N)^d ≤ N

/-- Group sizes for the usual choice of budget proportional to 2^(-i-1). -/
def groupSize (i : ℕ) : ℕ := 2 ^ (2 ^ (i+1) : ℕ)

theorem groupSize_pos (i : ℕ) : 0 < groupSize i := by unfold groupSize; positivity

/-- A finite family, indexed by 0, ..., i-1. H outside this range is ignored. -/
structure Family (J : ℕ → ℕ) (i : ℕ) where
  H : ℕ → Finset ℕ
  U : Finset ℕ
  size : ∀ j < i, (H j).card = J j
  used : ∀ a, a ∈ U ↔ ∃ j < i, a ∈ H j
  sep : ∀ j < i, ∀ k < j, Disjoint (H k) (H j)
  pos : ∀ a ∈ U, 0 < a

namespace Family

variable {J : ℕ → ℕ} {i : ℕ}

def empty (J : ℕ → ℕ) : Family J 0 where
  H := fun _ => ∅
  U := ∅
  size := by simp
  used := by simp
  sep := by simp
  pos := by simp

theorem sub (F : Family J i) {j : ℕ} (hj : j < i) : F.H j ⊆ F.U :=
  fun a ha => (F.used a).mpr ⟨j,hj,ha⟩

def push (F : Family J i) (X : Finset ℕ) (hs : X.card = J i)
    (hp : ∀ a ∈ X, 0 < a) (hd : Disjoint F.U X) : Family J (i+1) where
  H j := if j = i then X else F.H j
  U := F.U ∪ X
  size := by
    intro j hj
    split
    · subst j; exact hs
    · exact F.size j (by omega)
  used := by
    intro a
    rw [mem_union]
    constructor
    · rintro (ha | ha)
      · obtain ⟨j,hj,h⟩ := (F.used a).mp ha
        exact ⟨j,by omega,by simpa only [ite_eq_right hj.ne]⟩
      · exact ⟨i,by omega,by simpa⟩
    · rintro ⟨j,hj,h⟩
      split at h
      · exact Or.inr h
      · exact Or.inl ((F.used a).mpr ⟨j,by omega,h⟩)
  sep := by
    intro j hj k hk
    rw [ite_eq_right (show k ≠ i by omega)]
    split
    · exact disjoint_of_subset_left (F.sub (by omega)) hd
    · exact F.sep j (by omega) k hk
  pos := by
    intro a ha
    exact (mem_union.mp ha).elim (F.pos a) (hp a)

end Family

/-- The finite prime-pattern assertion needed by the construction. The
second estimate is a bound on the concentration of a probability law.
It will also be deduced from explicit weighted estimates. -/
def FiniteSieve (J : ℕ → ℕ) (δ : ℝ) : Prop :=
  ∀ (i : ℕ) (F : Family J (i+1)), Admissible F.U → ∀ T : ℕ,
    ∃ d : ℕ, ∀ m : ℕ, ∃ N ≥ m, ∃ μ : Law,
      (∀ j ≤ i, δ ≤ μ.mass (hits (F.H j))) ∧
      ∀ s ⊆ F.U, (N : ℝ) * (μ.mass (joint s))^2 ≤
        (passing s (candidates T N F.U)).card * (scale N : ℝ)^d

/-- Combine the probability threshold, the cost of thinning, and the
logarithmic slack in the target. -/
theorem enough {i N d D T fN x y : ℕ} {z : ℝ}
    (hi : i ≤ scale N) (hd : 0 < D) (ht : 2^(8*D) ≤ T) (hn : T ≤ N)
    (hf : (fN+1) * scale N ^ (d + 2 + 8*D) ≤ N)
    (hz : 1 ≤ (i : ℝ) * z)
    (hs : (N : ℝ) * z^2 ≤ (x : ℝ) * (scale N : ℝ)^d)
    (hy : (x : ℝ) * retain D (window T (2^scale N)) ≤ (y : ℝ)) :
    fN + 1 ≤ y := by
  let L := (scale N : ℝ)
  have hl : 0 < L := Nat.cast_pos.mpr (scale_pos N)
  have hi' : (i : ℝ) ≤ L := Nat.cast_le.mpr hi
  have hN : (N : ℝ) ≤ x * L ^ (d + 2) := by
    calc
      (N : ℝ) ≤ N * ((i : ℝ)*z)^2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hz)
      _ = N * z^2 * (i : ℝ)^2 := by ring
      _ ≤ (x : ℝ) * L^d * L^2 :=
        mul_le_mul hs (pow_le_pow_left₀ (by positivity) hi' _) (by positivity) (by positivity)
      _ = _ := by rw [pow_add, mul_assoc]
  have hr := retain_bound hd ht (scale_ge (ht.trans hn))
  have hxy : (x : ℝ) ≤ y * L^(8*D) := by
    calc
      (x : ℝ) ≤ x * (L^(8*D) * retain D (window T (2^scale N))) :=
        le_mul_of_one_le_right (by positivity) hr
      _ = (x : ℝ) * retain D (window T (2^scale N)) * L^(8*D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hy (by positivity)
  have hfinal : (N : ℝ) ≤ (y : ℝ) * L^(d+2+8*D) := by
    apply hN.trans
    rw [pow_add L (d+2) (8*D), ← mul_assoc, mul_right_comm (y : ℝ)]
    exact mul_le_mul_of_nonneg_right hxy (by positivity)
  have hn' : N ≤ y * scale N ^ (d+2+8*D) := by unfold L at hfinal; exact_mod_cast hfinal
  exact Nat.le_of_mul_le_mul_right (hf.trans hn') (pow_pos (scale_pos N) _)

end CoprimeSums
