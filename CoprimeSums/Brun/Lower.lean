module

public import CoprimeSums.Brun.Shells

/-!
# A polynomial bound for simultaneous residue avoidance

If M ≥ 2 primes are allowed, and every prime forbids at most r classes
and misses at least one class, an interval of length M^C(r) suffices.
The size of the largest prime does not enter this bound.

The cutoffs have binary logarithms 1, 4, 16, ... . The relative errors
decrease geometrically inwards, while the costs at successive inner
levels have ratio at most 1/2. The exponent is deliberately generous.
-/

@[expose] public section

open Finset

namespace CoprimeSums.Brun

variable {R : ℕ → Finset ℕ} {P : Finset ℕ} {r h : ℕ}

def innerCost (r : ℕ) := 2 * groupCost r + 2

def outerCost (r : ℕ) := 2 * innerCost r + groupCost r + 1

def exponent (r : ℕ) := 16 * outerCost r + 3

private theorem inner_step (r j h : ℕ) :
    innerCost r * 2^(j+1) * 4^h + groupCost r * 2^j * 4^(h+1) + 1 ≤
      innerCost r * 2^j * 4^(h+1) := by
  unfold innerCost
  rw [pow_succ 2 j,pow_succ 4 h]
  have ht : 1 ≤ (2 : ℕ)^j * 4^h := by exact Nat.mul_pos (by positivity) (by positivity)
  nlinarith

private theorem inner_scheme (h j : ℕ) (hv : Valid R P r)
    (hp : ∀ p ∈ P, p ≤ 2 ^ (4^h : ℕ)) :
    Scheme R P (2 * tolerance j) (innerCost r * 2^j * 4^h) := by
  induction h generalizing P j with
  | zero =>
    have hc := card_of_bound hv hp
    have hl := load_tail hv (by positivity) hc (fun p h => (hv.prime p h).two_le)
    apply (shell_scheme (ℓ := 4^0) j hv hc (by decide) hl).weaken
    · have : 0 ≤ tolerance j := by unfold tolerance; positivity
      linarith
    · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (show groupCost r ≤ innerCost r by unfold innerCost; omega))
  | succ h ih =>
    let n := (4 : ℕ)^h
    let A := P.filter (· ≤ 2^n)
    let B := P \ A
    have ha : A ⊆ P := filter_subset _ _
    have hb : B ⊆ P := sdiff_subset
    have hi := ih (j+1) (hv.subset ha) (fun p h => (mem_filter.mp h).2)
    have hr (p : ℕ) (hh : p ∈ B) : 2^n < p ∧ p ≤ 2^(4*n) := by
      obtain ⟨hh,hn⟩ := mem_sdiff.mp hh
      exact ⟨lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hh,h⟩),
        by rw [mul_comm,← pow_succ]; exact hp p hh⟩
    have hs := load_shell (hv.subset hb) (show 0 < n by unfold n; positivity) hr
    have hc := card_of_bound (hv.subset hb) (fun p h => hp p (hb h))
    have ho := shell_scheme (ℓ := 4^(h+1)) j (hv.subset hb) hc (Nat.one_le_pow _ _ (by decide)) hs
    have hj := hi.join ho sdiff_disjoint.symm
    have he : 2*tolerance (j+1) + tolerance j = 2*tolerance j := by
      unfold tolerance
      rw [pow_succ]
      field_simp
      ring
    have hu : A ∪ B = P := union_sdiff_of_subset ha
    rw [he,hu] at hj
    exact hj.weaken le_rfl (inner_step r j h)

/-- Split at a cutoff which bounds the number of all restrictions. Every
larger prime is handled in one final group of bounded total density. -/
private theorem total_scheme (h : ℕ) (hv : Valid R P r) (hc : P.card ≤ 2 ^ (4^h : ℕ)) :
    Scheme R P (1/2) (outerCost r * 4^h) := by
  let n := 2 ^ (4^h : ℕ)
  let A := P.filter (· ≤ n)
  let B := P \ A
  have ha : A ⊆ P := filter_subset _ _
  have hb : B ⊆ P := sdiff_subset
  have hi := inner_scheme h 1 (hv.subset ha) (fun p hp => (mem_filter.mp hp).2)
  have hr (p : ℕ) (hp : p ∈ B) : n ≤ p := by
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    exact (lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hp,h⟩)).le
  have hc' : B.card ≤ n := (card_le_card hb).trans hc
  have hs := load_tail (hv.subset hb) (by unfold n; positivity) hc' hr
  have ho := shell_scheme (ℓ := 4^h) 0 (hv.subset hb) hc' (Nat.one_le_pow _ _ (by decide)) hs
  have hj := hi.join ho sdiff_disjoint.symm
  have hu : A ∪ B = P := union_sdiff_of_subset ha
  rw [hu] at hj
  apply hj.weaken
  · norm_num [tolerance]
  · have hpow : 1 ≤ (4 : ℕ)^h := Nat.one_le_pow _ _ (by decide)
    unfold outerCost
    nlinarith

private theorem pick_height {M : ℕ} (hm : 2 ≤ M) :
    ∃ h : ℕ, M ≤ 2 ^ (4^h : ℕ) ∧ 2 ^ (4^h : ℕ) ≤ M^8 := by
  let k := Nat.log 2 M + 1
  let h := Nat.log 4 k + 1
  have hl : M < 2^k := Nat.lt_pow_succ_log_self (by decide) _
  have hu : 2^k ≤ M^2 := by
    unfold k
    rw [pow_succ,sq]
    exact Nat.mul_le_mul (Nat.pow_log_le_self 2 (by omega)) hm
  have h1 : k < 4^h := Nat.lt_pow_succ_log_self (by decide) _
  have h2 : 4^h ≤ k*4 := by
    unfold h
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ (Nat.succ_ne_zero _))
  refine ⟨h,hl.le.trans (Nat.pow_le_pow_right (by decide) h1.le),?_⟩
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) h2).trans
  rw [pow_mul,show (8 : ℕ) = 2*4 by decide,pow_mul M]
  exact Nat.pow_le_pow_left hu _

/-- Elementary finite sieve with an exponent depending only on the maximum
number of forbidden classes. No hypothesis about the distribution of primes
is required. -/
theorem avoid {X M : ℕ} (hv : Valid R P r) (hm : 2 ≤ M) (hc : P.card ≤ M)
    (hx : M ^ exponent r ≤ X) (m : ℕ) :
    ∃ b ∈ Ico m (m+X), Survives R P b := by
  obtain ⟨h,h1,h2⟩ := pick_height hm
  have hs := total_scheme h hv (hc.trans h1)
  apply hs.exists_in_interval le_rfl
  apply lt_of_lt_of_le _ hx
  have hh : 2^(outerCost r * 4^h) ≤ M^(8 * outerCost r) := by
    rw [mul_comm (outerCost r),pow_mul,pow_mul M]
    exact Nat.pow_le_pow_left h2 _
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hh 2))
  rw [← pow_mul,show 8 * outerCost r * 2 = 16 * outerCost r by ring,exponent,pow_add,mul_comm 4]
  exact Nat.mul_lt_mul_of_pos_left ((show 4 < (2 : ℕ)^3 by decide).trans_le
    (Nat.pow_le_pow_left hm 3)) (pow_pos (show 0 < M by omega) _)

end CoprimeSums.Brun
