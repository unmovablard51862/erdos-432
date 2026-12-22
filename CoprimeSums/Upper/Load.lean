module

public import CoprimeSums.Upper.Collisions
public import CoprimeSums.Brun.Partition

/-!
# Total density of forbidden residues

Sum the collision inequalities over pairs of primes. The result is a
lower bound on the total number of occupied classes, without needing
a separate estimate at each prime. We then split the total into groups.
-/

@[expose] public section

open Finset CoprimeSums.Brun

namespace CoprimeSums.Upper

variable {A P : Finset ℕ} {s X Y m j r D : ℕ} {R : ℕ → Finset ℕ}

private theorem two_terms {a b c d y : ℕ} (h : y ≤ a*b) (h' : y ≤ c*d) :
    2*y ≤ a*d+c*b := by
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
  have hs : 2*(a*d)*(c*b) ≤ (a*d)^2 + (c*b)^2 := by
    rcases le_total (a*d) (c*b) with hh|hh <;> nlinarith [Nat.mul_le_mul hh hh]
  calc
    _ = 4 * (y*y) := by ring
    _ ≤ 4 * (a*b * (c*d)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h h')
    _ ≤ _ := by nlinarith

private theorem across {y : ℕ} {f g : ℕ → ℕ} (h : ∀ p ∈ P, y ≤ f p * g p) :
    P.card^2 * y ≤ (∑ p ∈ P, f p) * ∑ p ∈ P, g p := by
  have hz : (∑ p ∈ P, ∑ q ∈ P, 2*y) ≤
      ∑ p ∈ P, ∑ q ∈ P, (f p*g q + f q*g p) :=
    sum_le_sum fun _ hp => sum_le_sum fun _ hq => two_terms (h _ hp) (h _ hq)
  simp only [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,← mul_sum,← sum_mul] at hz
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    _ = P.card*(P.card*(2*y)) := by ring
    _ ≤ _ := hz
    _ = _ := by ring

theorem classes (ha : ∀ a ∈ A, a ≤ 2^m) (hA : A.Nonempty) (hp : ∀ p ∈ P, Nat.Prime p)
    (hc : P.card ≤ A.card) (s X : ℕ) :
    P.card^2 ≤ (∑ p ∈ P, (blocked s X A p).card) * (m+1) := by
  have ht := across (P := P) (y := A.card^2) (f := fun p => (blocked s X A p).card)
    (g := fun p => collisions A (residue s X p)) (fun p _ => collisions_lower _ _)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (card_pos.mpr hA) 2)
  apply ht.trans
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  apply (collisions_upper ha hp s X).trans
  apply (Nat.mul_le_mul_left _ (Nat.add_le_add_left hc _)).trans
  exact le_of_eq (by ring)

theorem load_bound (ha : ∀ a ∈ A, a ≤ 2^m) (hc : A.card = 2^j) (hj : 3 ≤ j) (s X : ℕ) :
    (2:ℝ)^j ≤ (2*(j:ℝ))^2 * (m+1) * load (blocked s X A) (Nat.primesLE (2^j)) := by
  let P := Nat.primesLE (2^j)
  let R := blocked s X A
  have hP : P ⊆ Ioc 0 (2^j) := fun p hp =>
    mem_Ioc.mpr ⟨(Nat.prime_of_mem_primesLE hp).pos,(Nat.mem_primesLE.mp hp).1⟩
  have hcard : P.card ≤ A.card := by rw [hc]; simpa using card_le_card hP
  have hclass := classes ha (card_pos.mp (by rw [hc]; positivity))
    (fun _ hp => Nat.prime_of_mem_primesLE hp) hcard s X
  have hb : (2^j)^2 ≤ (2*j)^2 * ((∑ p ∈ P, (R p).card) * (m+1)) := by
    apply (Nat.pow_le_pow_left (prime_supply hj) 2).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ hclass
  have hu : (∑ p ∈ P, ((R p).card:ℝ)) ≤ (2:ℝ)^j * load R P := by
    rw [load,mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨hp',pp⟩ := Nat.mem_primesLE.mp hp
    have hle : (p:ℝ) ≤ 2^j := by exact_mod_cast hp'
    apply le_trans _ (mul_le_mul_of_nonneg_right hle (rate_nonneg R p))
    unfold rate
    exact le_of_eq (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr pp.ne_zero)).symm
  have hb' : ((2:ℝ)^j)^2 ≤ (2*(j:ℝ))^2 * ((∑ p ∈ P, ((R p).card:ℝ)) * (m+1)) := by
    exact_mod_cast hb
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^j)
  rw [← sq]
  apply hb'.trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu
    (by positivity : (0:ℝ) ≤ m+1)) (sq_nonneg _)).trans
  change _ ≤ (2:ℝ)^j * (_ * load R P)
  exact le_of_eq (by ring)

/-- Peel off r disjoint groups, each with load at least D. -/
theorem gain_of_load (hp : P ⊆ Nat.primesLE Y) (hr : ∀ p ∈ P, R p ⊆ range p)
    (hd : 0 < D) (hl : r*(2*(D:ℝ)) < load R P) : Gain R P Y r D := by
  induction r generalizing P with
  | zero => exact (Gain.empty R Y D).more (empty_subset _)
  | succ r ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hl
    have hn : (0:ℝ) ≤ r*(2*(D:ℝ)) := by positivity
    obtain ⟨Q,hq,hq',hsmall⟩ := peel (show 2*(D:ℝ) < load R P by linarith) (by positivity)
    have hu : load R Q ≤ 2*(D:ℝ) := by
      rcases hsmall with h|h
      · exact h
      have h₀ : load R Q ≤ ∑ _p ∈ Q, (1:ℝ) := by
        apply sum_le_sum
        intro p h'
        have pp := Nat.prime_of_mem_primesLE (hp (hq h'))
        apply (div_le_one (Nat.cast_pos.mpr pp.pos)).mpr
        exact Nat.cast_le.mpr ((card_le_card (hr p (hq h'))).trans_eq (card_range p))
      rw [sum_const,nsmul_eq_mul,mul_one] at h₀
      exact h₀.trans (by exact_mod_cast (show Q.card ≤ 2*D by omega))
    have he : load R (P \ Q) + load R Q = load R P := sum_sdiff hq
    have h := ih (sdiff_subset.trans hp) (fun p h => hr p (sdiff_subset h)) (by linarith)
    have h' := h.append sdiff_disjoint (fun p h => hr p (hq h)) (hq.trans hp) (by linarith)
    rwa [sdiff_union_of_subset hq] at h'

end CoprimeSums.Upper
