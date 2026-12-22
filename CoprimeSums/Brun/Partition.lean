module

public import CoprimeSums.Brun.Group

/-!
# Grouping the prime restrictions

Peel off groups carrying between η/2 and η of the sum of local densities.
A larger individual density is put in a singleton group, where the error
is zero. This gives a uniform cost bound even for large individual primes.
-/

@[expose] public section

open Finset

namespace CoprimeSums.Brun

variable {R : ℕ → Finset ℕ} {P : Finset ℕ} {r n m : ℕ} {η : ℝ}

theorem peel (hh : η < load R P) (he : 0 < η) :
    ∃ A ⊆ P, η/2 ≤ load R A ∧ (load R A ≤ η ∨ A.card ≤ 1) := by
  classical
  let W := P.powerset.filter fun S => η/2 ≤ load R S
  have hw : W.Nonempty :=
    ⟨P,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,by linarith⟩⟩
  obtain ⟨A,ha,hmin⟩ := exists_min_image W Finset.card hw
  obtain ⟨hsub,hA⟩ := mem_filter.mp ha
  have hs := mem_powerset.mp hsub
  refine ⟨A,hs,hA,?_⟩
  rcases le_or_gt A.card 1 with hc | hc
  · exact Or.inr hc
  left
  obtain ⟨p,hp,_,_,_⟩ := one_lt_card.mp hc
  have hsmall (S : Finset ℕ) (h : S ⊆ A) (hlt : S.card < A.card) : load R S < η/2 := by
    by_contra! h'
    exact hlt.not_ge (hmin S (mem_filter.mpr ⟨mem_powerset.mpr (h.trans hs),h'⟩))
  have h1 := hsmall {p} (singleton_subset_iff.mpr hp) (by simpa)
  have h2 := hsmall (A.erase p) (erase_subset _ _) (card_erase_lt_of_mem hp)
  rw [load,sum_singleton] at h1
  unfold load at h2 ⊢
  rw [sum_erase_eq_sub hp] at h2
  linarith

theorem partition_scheme (hv : Valid R P r) (hP : P.card ≤ 2^n) (hr : r ≤ 2^n)
    (hη : 0 < η) (hhalf : η ≤ 1/2) (hm : load R P ≤ m * (η/2)) :
    Scheme R P (2 * η * load R P) ((m+1)*(4*n+3)) := by
  induction m generalizing P with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at hm
    exact (group_scheme hv hP hr hη.le hhalf (Or.inl (hm.trans hη.le))).weaken
      le_rfl (by omega)
  | succ m ih =>
    rcases le_or_gt (load R P) η with hl | hl
    · apply (group_scheme hv hP hr hη.le hhalf (Or.inl hl)).weaken le_rfl
      exact (show 4*n+2 ≤ 4*n+3 by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
    obtain ⟨A,hsub,ha,hlight⟩ := peel hl hη
    have hsum : load R (P \ A) + load R A = load R P := sum_sdiff hsub
    have hm' : load R (P \ A) ≤ (m : ℝ) * (η/2) := by
      rw [Nat.cast_succ] at hm
      linarith
    have h1 := ih (hv.subset sdiff_subset) ((card_le_card sdiff_subset).trans hP) hm'
    have h2 := group_scheme (hv.subset hsub) ((card_le_card hsub).trans hP)
      hr hη.le hhalf hlight
    have h := h1.join h2 sdiff_disjoint
    rw [sdiff_union_of_subset hsub,← mul_add,hsum] at h
    exact h.weaken le_rfl (by rw [add_mul (m+1) 1]; omega)

/-- The error allowed at depth j. -/
noncomputable def tolerance (j : ℕ) : ℝ := 1 / (4 * (2 : ℝ)^j)

def groupCost (r : ℕ) : ℕ := (8192 * (r+1)^2 + 1) * (4*r + 11)

/-- For a set containing at most 2^ℓ primes of total local density at most
12r, spend Oᵣ(2^j ℓ) binary digits of error budget for tolerance 2^(-j-2). -/
theorem shell_scheme {ℓ : ℕ} (j : ℕ) (hv : Valid R P r)
    (hP : P.card ≤ 2^ℓ) (hℓ : 1 ≤ ℓ) (hs : load R P ≤ 12 * r) :
    Scheme R P (tolerance j) (groupCost r * 2^j * ℓ) := by
  let n := ℓ + r
  let A := 8192 * (r+1)^2
  let m := A * 2^j
  let η := 1 / (256 * ((r : ℝ)+1) * (2 : ℝ)^j)
  have he : 0 < η := by unfold η; positivity
  have h2 : 1 ≤ (2 : ℝ)^j := one_le_pow₀ (by norm_num)
  have h3 : (1 : ℝ) ≤ ((r : ℝ)+1) * 2^j :=
    one_le_mul_of_one_le_of_one_le (by simp) h2
  have hhalf : η ≤ 1/2 := by
    unfold η
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have hm : load R P ≤ m * (η/2) := by
    apply hs.trans
    unfold m A η
    push_cast
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) r]
  have hPn : P.card ≤ 2^n := hP.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have hrn : r ≤ 2^n := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  apply (partition_scheme hv hPn hrn he hhalf hm).weaken
  · apply (mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * η by positivity)).trans
    unfold tolerance η
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) r]
  · have hm' : m+1 ≤ (A+1)*2^j := by
      unfold m
      rw [add_mul,one_mul]
      exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by decide)) _
    have hn' : 4*n+3 ≤ (4*r+11)*ℓ := by
      unfold n
      nlinarith
    apply (Nat.mul_le_mul hm' hn').trans
    change (A+1)*2^j*((4*r+11)*ℓ) ≤ (A+1)*(4*r+11)*2^j*ℓ
    exact le_of_eq (by ring)

end CoprimeSums.Brun
