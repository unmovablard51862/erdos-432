module

public import CoprimeSums.Upper.Expansion
public import CoprimeSums.Brun.Group

/-!
# A quadratic test for one group of primes

At each prime we subtract the indicator of a forbidden residue from its
average. Products of different centered indicators have mean zero.
The square of their sum has mean at most the sum of the local rates,
whereas on a survivor it equals the square of that sum.
-/

@[expose] public section

open Finset CoprimeSums.Brun

namespace CoprimeSums.Upper

variable {Y p q : ℕ} {P : Finset ℕ} {R : ℕ → Finset ℕ}

def hit (R : ℕ → Finset ℕ) (p b : ℕ) : ℝ := if b % p ∈ R p then 1 else 0

noncomputable def centered (R : ℕ → Finset ℕ) (p b : ℕ) : ℝ :=
  rate R p - hit R p b

private theorem rate_le (hp : Nat.Prime p) (hr : R p ⊆ range p) : rate R p ≤ 1 := by
  apply (div_le_one (Nat.cast_pos.mpr hp.pos)).mpr
  exact Nat.cast_le.mpr ((card_le_card hr).trans_eq (card_range _))

theorem expand_hit (hp : Nat.Prime p) (hr : R p ⊆ range p) (hl : p ≤ Y) :
    Expansion {p} Y (hit R p) (rate R p) Y := by
  have he : hit R p = fun b => ∑ a ∈ R p, indicator p a b := by
    funext b
    have hx : (∑ a ∈ R p, indicator p a b) =
        ∑ a ∈ R p, if b%p = a then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro a ha
      simp only [indicator,Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp (hr ha))]
    rw [hx,sum_ite_eq]
    rfl
  have h := Expansion.sum (P := {p}) (Q := Y) (R p) (indicator p)
    (fun _ => 1/(p:ℝ)) (fun _ => 1)
    (fun a _ => Expansion.residue hp.pos hl (fun _ hq hd =>
      mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd)) a)
  simp only [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one] at h
  rw [he]
  exact h.raise (Nat.cast_le.mpr (((card_le_card hr).trans_eq (card_range _)).trans hl))

theorem expand_centered (hp : Nat.Prime p) (hr : R p ⊆ range p) (hl : p ≤ Y) :
    Expansion {p} Y (centered R p) 0 (2*Y) := by
  have hy := hp.pos.trans_le hl
  have h := (Expansion.const {p} hy (rate R p)).add ((expand_hit hp hr hl).scale (-1))
  simp only [neg_one_mul,add_neg_cancel,abs_neg,abs_one,one_mul,
    abs_of_nonneg (rate_nonneg R p)] at h
  have hh : (1:ℝ) ≤ Y := by exact_mod_cast hy
  exact h.raise (by linarith [rate_le hp hr])

noncomputable def variance (R : ℕ → Finset ℕ) (p : ℕ) := rate R p - (rate R p)^2

private theorem diagonal (hp : Nat.Prime p) (hr : R p ⊆ range p) (hl : p ≤ Y) :
    Expansion {p} (Y*Y) (fun b => centered R p b * centered R p b)
      (variance R p) (2*Y * (2*Y)) := by
  have hy := hp.pos.trans_le hl
  have h := (Expansion.const {p} hy (rate R p ^ 2)).add
    ((expand_hit hp hr hl).scale (1-2*rate R p))
  have he : (fun b => centered R p b * centered R p b) =
      (fun b => rate R p ^ 2 + (1-2*rate R p)*hit R p b) := by
    funext b
    unfold centered hit
    split <;> ring
  have hv : variance R p = rate R p ^ 2 + (1-2*rate R p) * rate R p := by unfold variance; ring
  rw [he,hv]
  apply (h.larger Subset.rfl (Nat.le_mul_of_pos_left _ hy)).raise
  have hh : (1:ℝ) ≤ Y := by exact_mod_cast hy
  have hr' := rate_le hp hr
  have hr'' := rate_nonneg R p
  have h₁ : |1-2*rate R p| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg Y)]

theorem expand_pair (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : R p ⊆ range p)
    (hs : R q ⊆ range q) (ha : p ∈ P) (hb : q ∈ P) (hl : p ≤ Y) (hk : q ≤ Y) :
    Expansion P (Y*Y) (fun b => centered R p b * centered R q b)
      (if p=q then variance R p else 0) (2*Y * (2*Y)) := by
  by_cases he : p = q
  · subst q
    rw [ite_eq_left rfl]
    exact (diagonal hp hr hl).larger (singleton_subset_iff.mpr ha) le_rfl
  · rw [ite_eq_right he]
    have h := (expand_centered hp hr hl).mul (expand_centered hq hs hk)
      (disjoint_singleton.mpr he)
    rw [zero_mul] at h
    exact h.larger (union_subset (singleton_subset_iff.mpr ha)
      (singleton_subset_iff.mpr hb)) le_rfl

noncomputable def test (R : ℕ → Finset ℕ) (P : Finset ℕ) (n : ℕ) :=
  (∑ p ∈ P, centered R p n)^2

theorem test_survives {b : ℕ} (h : Survives R P b) : test R P b = load R P ^2 := by
  unfold test load
  congr 1
  apply sum_congr rfl
  intro p hp
  simp [centered,hit,h p hp]

theorem variance_bounds (hr : ∀ p ∈ P, R p ⊆ range p) (hp : ∀ p ∈ P, Nat.Prime p) :
    0 ≤ ∑ p ∈ P, variance R p ∧ ∑ p ∈ P, variance R p ≤ load R P := by
  constructor
  · apply sum_nonneg
    intro p h
    unfold variance
    nlinarith [rate_le (hp p h) (hr p h),rate_nonneg R p]
  · exact sum_le_sum (fun _ _ => sub_le_self _ (sq_nonneg _))

theorem expand_test (hr : ∀ p ∈ P, R p ⊆ range p) (hp : P ⊆ Nat.primesLE Y) :
    Expansion P (Y*Y) (test R P) (∑ p ∈ P, variance R p) (4*(Y:ℝ)^4) := by
  let V (p q : ℕ) := if p = q then variance R p else 0
  let C := 2*(Y:ℝ) * (2*Y)
  have h := Expansion.sum (P := P) (Q := Y*Y) P
    (fun p b => ∑ q ∈ P, centered R p b * centered R q b)
    (fun p => ∑ q ∈ P, V p q) (fun _ => ∑ _q ∈ P, C) (by
      intro p ha
      apply Expansion.sum P (fun q b => centered R p b * centered R q b) (V p) (fun _ => C)
      intro q hb
      obtain ⟨ha',ha''⟩ := Nat.mem_primesLE.mp (hp ha)
      obtain ⟨hb',hb''⟩ := Nat.mem_primesLE.mp (hp hb)
      exact expand_pair ha'' hb'' (hr _ ha) (hr _ hb) ha hb ha' hb')
  have hv : (∑ p ∈ P, ∑ q ∈ P, V p q) = ∑ p ∈ P, variance R p := by
    apply sum_congr rfl
    intro p h'
    simp [V,h']
  simp only [hv,sum_const,nsmul_eq_mul] at h
  have hc : (P.card:ℝ) ≤ Y := by
    have hsub : P ⊆ Ioc 0 Y := fun p h' => mem_Ioc.mpr
      ⟨(Nat.prime_of_mem_primesLE (hp h')).pos,(Nat.mem_primesLE.mp (hp h')).1⟩
    exact Nat.cast_le.mpr (by simpa using card_le_card hsub)
  unfold test
  simp only [sq,sum_mul_sum]
  apply h.raise
  unfold C
  apply (mul_le_mul hc (mul_le_mul_of_nonneg_right hc (by positivity :
    (0:ℝ) ≤ 2*Y*(2*Y))) (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

end CoprimeSums.Upper
