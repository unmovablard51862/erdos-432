module

public import CoprimeSums.Finite
public import Mathlib.NumberTheory.Divisors

/-!
# An elementary moment bound for the divisor function

Write D(r,x) for the sum of τ(n)^r/n up to x. Submultiplicativity of τ
gives D(r+1,x) ≤ D(r,x)^2 after splitting off a divisor and enlarging the
region of summation to a square. This is enough for the Selberg weights.
-/

@[expose] public section

open Finset

namespace CoprimeSums

noncomputable def tau (n : ℕ) : ℝ := n.divisors.card

theorem tau_nonneg (n : ℕ) : 0 ≤ tau n := Nat.cast_nonneg _

theorem tau_mul_le (a b : ℕ) : tau (a*b) ≤ tau a * tau b := by
  have hh : (a*b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun x => x.1 * x.2) := by
    intro d hd
    obtain ⟨hd,hne⟩ := Nat.mem_divisors.mp hd
    obtain ⟨u,v,hu,hv,he⟩ := Nat.dvd_mul.mp hd
    exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu,left_ne_zero_of_mul hne⟩,
      Nat.mem_divisors.mpr ⟨hv,right_ne_zero_of_mul hne⟩⟩,he⟩
  have h := (card_le_card hh).trans card_image_le
  rw [card_product] at h
  unfold tau
  exact_mod_cast h

private noncomputable def term (r n : ℕ) := (tau n)^r / n

private theorem term_nonneg (r n : ℕ) : 0 ≤ term r n :=
  div_nonneg (pow_nonneg (tau_nonneg n) _) (Nat.cast_nonneg n)

private theorem term_succ (r n : ℕ) :
    term (r+1) n ≤ ∑ x ∈ n.divisorsAntidiagonal, term r x.1 * term r x.2 := by
  have hc : n.divisorsAntidiagonal.card = n.divisors.card := by
    simpa using (Nat.sum_divisorsAntidiagonal (n := n) (fun _ _ => (1 : ℕ)))
  calc
    _ = ∑ _ ∈ n.divisorsAntidiagonal, term r n := by
      rw [sum_const,hc,nsmul_eq_mul]
      unfold term
      rw [pow_succ,← mul_div_assoc,mul_comm ((tau n)^r)]
      rfl
    _ ≤ _ := by
      apply sum_le_sum
      intro x hx
      have he := (Nat.mem_divisorsAntidiagonal.mp hx).1
      unfold term
      rw [div_mul_div_comm,← Nat.cast_mul,he,← mul_pow]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      apply pow_le_pow_left₀ (tau_nonneg n) _ r
      simpa only [he] using tau_mul_le x.1 x.2

private theorem term_double (r x : ℕ) :
    (∑ n ∈ Ioc 0 x, term (r+1) n) ≤ (∑ n ∈ Ioc 0 x, term r n)^2 := by
  let A := Ioc 0 x
  let w := fun p : ℕ × ℕ => term r p.1 * term r p.2
  have hd : (↑A : Set ℕ).PairwiseDisjoint Nat.divisorsAntidiagonal := by
    intro n _ m _ hne
    rw [Function.onFun, disjoint_left]
    intro p hp hq
    exact hne ((Nat.mem_divisorsAntidiagonal.mp hp).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hq).1)
  have hsub : A.biUnion Nat.divisorsAntidiagonal ⊆ A ×ˢ A := by
    intro p hp
    obtain ⟨n,hn,hp⟩ := mem_biUnion.mp hp
    obtain ⟨hpos,hx⟩ := mem_Ioc.mp hn
    have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
    have hp' : p.1 * p.2 ≠ 0 := he.trans_ne hpos.ne'
    have hl := Nat.pos_of_ne_zero (left_ne_zero_of_mul hp')
    have hr := Nat.pos_of_ne_zero (right_ne_zero_of_mul hp')
    exact mem_product.mpr ⟨mem_Ioc.mpr ⟨hl,(Nat.le_mul_of_pos_right _ hr).trans (he.trans_le hx)⟩,
      mem_Ioc.mpr ⟨hr,(Nat.le_mul_of_pos_left _ hl).trans (he.trans_le hx)⟩⟩
  calc
    _ ≤ ∑ n ∈ A, ∑ p ∈ n.divisorsAntidiagonal, w p :=
      sum_le_sum fun n _ => term_succ r n
    _ = ∑ p ∈ A.biUnion Nat.divisorsAntidiagonal, w p := (sum_biUnion hd).symm
    _ ≤ ∑ p ∈ A ×ˢ A, w p := sum_le_sum_of_subset_of_nonneg hsub
      fun _ _ _ => mul_nonneg (term_nonneg _ _) (term_nonneg _ _)
    _ = _ := by rw [sum_product, sq, sum_mul_sum]

private theorem harmonic_two_pow (k : ℕ) :
    (∑ n ∈ Ioc 0 ((2:ℕ)^k), (1 : ℝ) / n) ≤ (k : ℝ) + 1 := by
  induction k with
  | zero => simp [show Ioc 0 (1 : ℕ) = {1} by decide]
  | succ k ih =>
    let y := (2 : ℕ)^k
    have hy : 0 < (y : ℝ) := by unfold y; positivity
    have hle : y ≤ y*2 := by omega
    have hd : Disjoint (Ioc 0 y) (Ioc y (y*2)) := by
      rw [disjoint_left]
      exact fun _ ha hb => (mem_Ioc.mp hb).1.not_ge (mem_Ioc.mp ha).2
    have htail : (∑ n ∈ Ioc y (y*2), (1 : ℝ) / n) ≤ 1 := by
      calc
        _ ≤ ∑ _ ∈ Ioc y (y*2), (1 : ℝ) / y := by
          exact sum_le_sum fun n hn => div_le_div_of_nonneg_left zero_le_one hy
            (Nat.cast_le.mpr (mem_Ioc.mp hn).1.le)
        _ = 1 := by
          rw [sum_const, Nat.card_Ioc, show y*2-y = y by omega, nsmul_eq_mul]
          field_simp
    rw [pow_succ,← Ioc_union_Ioc_eq_Ioc (Nat.zero_le y) hle,sum_union hd,Nat.cast_succ]
    exact add_le_add ih htail

theorem harmonic_scale (N : ℕ) :
    (∑ n ∈ Ioc 0 (3*N), (1 : ℝ) / n) ≤ (scale N : ℝ) := by
  let k := Nat.log 2 (8*N)
  have h : 8*N < 2^(k+1) := scale_cut N
  rw [pow_succ] at h
  have hsub : Ioc 0 (3*N) ⊆ Ioc 0 (2^k) := by
    intro n hn
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hn
    exact mem_Ioc.mpr ⟨hl,by omega⟩
  have h' : (scale N : ℝ) = k + (1 : ℝ) := Nat.cast_succ k
  rw [h']
  exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
    (harmonic_two_pow k)

private theorem weighted_moment (N r : ℕ) :
    (∑ n ∈ Ioc 0 (3*N), term r n) ≤ (scale N : ℝ) ^ (2^r : ℕ) := by
  induction r with
  | zero => simpa [term] using harmonic_scale N
  | succ r ih =>
    apply (term_double r (3*N)).trans
    rw [pow_succ (2 : ℕ) r, pow_mul]
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => term_nonneg _ _) ih _

/-- All fixed powers of the divisor function have polylogarithmic average. -/
theorem divisor_moment (N r : ℕ) :
    (∑ n ∈ Ioc 0 (3*N), tau n ^ r) ≤ 3 * (N : ℝ) * (scale N : ℝ) ^ (2^r : ℕ) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (weighted_moment N r) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hp,hx⟩ := mem_Ioc.mp hn
  have hx' : (n : ℝ) ≤ 3 * N := by exact_mod_cast hx
  have hp' : 0 < (n : ℝ) := Nat.cast_pos.mpr hp
  apply le_trans _ (mul_le_mul_of_nonneg_right hx' (term_nonneg r n))
  unfold term
  rw [mul_div_cancel₀ _ hp'.ne']

/-- An upper bound for a Selberg square with bounded coefficients, up to
a constant depending on the fixed shifts and test function. -/
noncomputable def divisorBound (U : Finset ℕ) (b : ℕ) : ℝ :=
  (∏ a ∈ U, tau (a+b))^2

private theorem product_vs_sum {U : Finset ℕ} (hu : U.Nonempty) (b : ℕ) :
    divisorBound U b ^ 2 ≤ ∑ a ∈ U, tau (a+b) ^ (4 * U.card) := by
  obtain ⟨a,ha,hle⟩ := exists_max_image U (fun t => tau (t+b)) hu
  have hm : (∏ t ∈ U, tau (t+b)) ≤ tau (a+b) ^ U.card := by
    rw [← prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => tau_nonneg _) hle
  have hn : 0 ≤ ∏ t ∈ U, tau (t+b) := prod_nonneg fun _ _ => tau_nonneg _
  unfold divisorBound
  rw [← pow_mul]
  apply le_trans _ (single_le_sum (f := fun t => tau (t+b) ^ (4 * U.card))
    (fun _ _ => pow_nonneg (tau_nonneg _) _) ha)
  rw [mul_comm 4, pow_mul (tau (a+b)) U.card 4]
  exact pow_le_pow_left₀ hn hm 4

private theorem shifted_moment {N : ℕ} {Y : Finset ℕ} (hy : Y ⊆ Ioc N (2*N))
    {a : ℕ} (ha : a ≤ N) (r : ℕ) :
    (∑ b ∈ Y, tau (a+b)^r) ≤ 3 * (N : ℝ) * (scale N : ℝ)^(2^r : ℕ) := by
  have h : Y.image (a + ·) ⊆ Ioc 0 (3*N) := by
    intro n hn
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hn
    obtain ⟨_,_⟩ := mem_Ioc.mp (hy hb)
    exact mem_Ioc.mpr (by constructor <;> omega)
  apply le_trans _ (divisor_moment N r)
  rw [← sum_image (f := fun n => tau n ^ r) (add_right_injective a).injOn]
  exact sum_le_sum_of_subset_of_nonneg h fun _ _ _ => pow_nonneg (tau_nonneg _) _

/-- Bounding by the largest factor at each b avoids any need for Hölder
with a variable number of factors. -/
theorem divisorBound_moment {U Y : Finset ℕ} {N : ℕ} (hu : U.Nonempty)
    (hb : ∀ a ∈ U, a ≤ N) (hy : Y ⊆ Ioc N (2*N)) :
    (∑ b ∈ Y, divisorBound U b ^ 2) ≤
      3 * (U.card : ℝ) * N * (scale N : ℝ) ^ (2 ^ (4 * U.card) : ℕ) := by
  apply le_trans (sum_le_sum (s := Y) (fun b _ => product_vs_sum hu b))
  rw [sum_comm]
  apply le_trans (sum_le_card_nsmul _ _ _ (fun a ha => shifted_moment hy (hb a ha) (4*U.card)))
  rw [nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- A pointwise Selberg-type estimate gives the needed bound on the
squared mass. The exponent need only be fixed for the current shifts. -/
theorem weight_moment {U Y : Finset ℕ} {N d : ℕ} {w : ℕ → ℝ}
    (hu : U.Nonempty) (hb : ∀ a ∈ U, a ≤ N) (hy : Y ⊆ Ioc N (2*N))
    (hn : 0 < N) (hk : 3 * U.card ≤ scale N)
    (hw : ∀ b ∈ Y, 0 ≤ w b)
    (hd : ∀ b ∈ Y, N * w b ≤ (scale N : ℝ)^d * divisorBound U b) :
    (N : ℝ) * (∑ b ∈ Y, (w b)^2) ≤
      (scale N : ℝ) ^ (2*d + 1 + 2^(4 * U.card)) := by
  let L := (scale N : ℝ)
  let A := 2^(4 * U.card)
  have hk' : 3 * (U.card : ℝ) ≤ L := by unfold L; exact_mod_cast hk
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : 0 < (N : ℝ))
  calc
    _ = ∑ b ∈ Y, (N * w b)^2 := by rw [← mul_assoc,← sq,mul_sum]; simp only [mul_pow]
    _ ≤ ∑ b ∈ Y, (L^d * divisorBound U b)^2 := by
      exact sum_le_sum fun b h => pow_le_pow_left₀
        (mul_nonneg (Nat.cast_nonneg _) (hw b h)) (hd b h) _
    _ = (L^d)^2 * ∑ b ∈ Y, divisorBound U b ^ 2 := by simp only [mul_pow, mul_sum]
    _ ≤ (L^d)^2 * (3 * U.card * (N : ℝ) * L^A) :=
      mul_le_mul_of_nonneg_left (divisorBound_moment hu hb hy) (sq_nonneg _)
    _ ≤ (L^d)^2 * (L * (N : ℝ) * L^A) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg _))
          (by unfold L; positivity)) (sq_nonneg _)
    _ = _ := by
      change _ = (N : ℝ) * L ^ (2*d+1+A)
      rw [pow_add, pow_succ L (2*d), mul_comm 2 d, pow_mul L d 2]
      ring

end CoprimeSums
