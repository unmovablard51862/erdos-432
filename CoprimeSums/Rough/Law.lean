module

public import CoprimeSums.Rough.Local
public import CoprimeSums.Rough.Fibers
public import CoprimeSums.Rough.Product

/-!
# Distributions conditional on a translation

At each prime choose the set of bad shifts according to the local law.
The resulting subset of cells records all the flags. If a shift has no
bad flags then its translate avoids every prime in the window.
-/

@[expose] public section

open Finset

namespace CoprimeSums.Rough

variable {U P : Finset ℕ} {S T Q Y : Finset Cell} {b a p : ℕ}

noncomputable def flags (U P : Finset ℕ) (b : ℕ) (Y : Finset Cell) : ℝ :=
  ∏ p ∈ P, flagLaw U p (negRes p b) (col U p Y)

structure Valid (U P : Finset ℕ) : Prop where
  prime : ∀ p ∈ P, Nat.Prime p
  large : ∀ p ∈ P, 8*(2*U.card+1) < p
  above : ∀ p ∈ P, U ⊆ range p

/-- Odds at a cell, determined by its prime and the number of shifts. -/
noncomputable def odds (U : Finset ℕ) := liftWeight (bias U.card)

theorem Valid.bounds (h : Valid U P) (x : Cell) (hx : x ∈ U ×ˢ P) :
    0 ≤ odds U x ∧ odds U x ≤ 1 := by
  have he := bias_bounds (h.large _ (mem_product.mp hx).2)
  exact ⟨he.1,he.2.1⟩

theorem flags_nn (h : Valid U P) (b : ℕ) (Y : Finset Cell) : 0 ≤ flags U P b Y :=
  prod_nonneg fun p hp => flag_nn (h.large p hp) (col_sub _ _ _) _

theorem flags_total (h : Valid U P) (b : ℕ) :
    ∑ Y ∈ (U ×ˢ P).powerset, flags U P b Y = 1 := by
  unfold flags
  rw [factor_cols U P (fun p => flagLaw U p (negRes p b))]
  exact prod_eq_one fun p hp => flag_total (h.large p hp) _

theorem flags_avoid (h : Valid U P) (ha : a ∈ U) (hy : flags U P b Y ≠ 0)
    (hp : p ∈ P) (hn : (a,p) ∉ Y) : ¬p ∣ a+b := by
  have hg : flagLaw U p (negRes p b) (col U p Y) ≠ 0 := fun he => hy (prod_eq_zero hp he)
  apply avoid_negRes (h.prime _ hp).pos (mem_range.mp (h.above _ hp ha))
  intro he
  rw [he] at hg
  exact hn (mem_filter.mp (flag_forced ha hg)).2

theorem prod_cols (hs : S ⊆ U ×ˢ P) (g : Cell → ℝ) :
    ∏ x ∈ S, g x = ∏ p ∈ P, ∏ a ∈ col U p S, g (a,p) := by
  have he : S = (U ×ˢ P).filter (· ∈ S) := by rw [filter_mem_eq_inter,inter_eq_right.mpr hs]
  conv => lhs; rw [he,prod_filter,prod_product_right]
  simp only [col,prod_filter]

theorem ideal_cols (hy : Y ⊆ U ×ˢ P) :
    ideal (odds U) (U ×ˢ P) Y = ∏ p ∈ P, localIdeal U p (col U p Y) := by
  unfold localIdeal ideal weight volume
  rw [prod_div_distrib,prod_cols hy,prod_product_right]
  rfl

private theorem basis_cols (hs : S ⊆ U ×ˢ P) (Y : Finset Cell) :
    basis (odds U) S Y =
      ∏ p ∈ P, basis (fun _ => bias U.card p) (col U p S) (col U p Y) := by
  unfold basis
  rw [prod_cols hs]
  refine prod_congr rfl fun p _ => prod_congr rfl fun a ha => ?_
  have hu := (mem_filter.mp ha).1
  simp [col,hu,odds,liftWeight]

private theorem pin_cols (hq : Q ⊆ U ×ˢ P) (Y : Finset Cell) :
    pin Q Y = ∏ p ∈ P, pin (col U p Q) (col U p Y) := by
  by_cases h : Q ⊆ Y
  · rw [pin,ite_eq_left h]
    symm
    refine prod_eq_one fun p _ => ite_eq_left ?_
    intro a ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,h (mem_filter.mp ha).2⟩
  · obtain ⟨⟨a,p⟩,he,hn⟩ := not_subset.mp h
    obtain ⟨ha,hp⟩ := mem_product.mp (hq he)
    rw [pin,ite_eq_right h]
    symm
    apply prod_eq_zero (show p ∈ P from hp)
    apply ite_eq_right
    intro hh
    have ha' : a ∈ col U p Y := hh (show a ∈ col U p Q from mem_filter.mpr ⟨ha,he⟩)
    exact hn (mem_filter.mp ha').2

noncomputable def localTest (U : Finset ℕ) (S T Q : Finset Cell) (p : ℕ) :=
  monomial (fun _ => bias U.card p) (col U p S) (col U p T) (col U p Q)

theorem monomial_cols (hs : S ⊆ U ×ˢ P) (ht : T ⊆ U ×ˢ P) (hq : Q ⊆ U ×ˢ P)
    (Y : Finset Cell) :
    monomial (odds U) S T Q Y = ∏ p ∈ P, localTest U S T Q p (col U p Y) := by
  rw [monomial,basis_cols hs,basis_cols ht,pin_cols hq,← prod_mul_distrib,← prod_mul_distrib]
  rfl

noncomputable def idealAt (U : Finset ℕ) (S T Q : Finset Cell) (p : ℕ) :=
  ∑ A ∈ U.powerset, localIdeal U p A * localTest U S T Q p A

noncomputable def actualAt (U : Finset ℕ) (S T Q : Finset Cell) (p r : ℕ) :=
  ∑ A ∈ U.powerset, flagLaw U p r A * localTest U S T Q p A

theorem ideal_eval (hs : S ⊆ U ×ˢ P) (ht : T ⊆ U ×ˢ P) (hq : Q ⊆ U ×ˢ P) :
    ∑ Y ∈ (U ×ˢ P).powerset, ideal (odds U) (U ×ˢ P) Y * monomial (odds U) S T Q Y =
      ∏ p ∈ P, idealAt U S T Q p := by
  unfold idealAt
  rw [← factor_cols U P (fun p A => localIdeal U p A * localTest U S T Q p A)]
  apply sum_congr rfl
  intro Y hy
  rw [ideal_cols (mem_powerset.mp hy),monomial_cols hs ht hq,prod_mul_distrib]

theorem actual_eval (hs : S ⊆ U ×ˢ P) (ht : T ⊆ U ×ˢ P) (hq : Q ⊆ U ×ˢ P) (b : ℕ) :
    ∑ Y ∈ (U ×ˢ P).powerset, flags U P b Y * monomial (odds U) S T Q Y =
      ∏ p ∈ P, actualAt U S T Q p (negRes p b) := by
  unfold actualAt
  rw [← factor_cols U P (fun p A => flagLaw U p (negRes p b) A * localTest U S T Q p A)]
  apply sum_congr rfl
  intro Y hy
  rw [flags,monomial_cols hs ht hq,prod_mul_distrib]

theorem actual_average (hp : 8*(2*U.card+1) < p) (hu : U ⊆ range p) (S T Q : Finset Cell) :
    ∑ r ∈ range p, actualAt U S T Q p r = p * idealAt U S T Q p := by
  unfold actualAt idealAt
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro Y _
  rw [← sum_mul,flag_average hp hu,mul_assoc]

theorem actual_bound (hp : 8*(2*U.card+1) < p) (S T Q : Finset Cell) (r : ℕ) :
    |actualAt U S T Q p r| ≤ 1 := by
  have hn := bias_bounds hp
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (flag_total hp r).le
  apply sum_le_sum
  intro A hA
  have he := flag_nn hp (mem_powerset.mp hA) r
  rw [abs_mul,abs_of_nonneg he]
  exact mul_le_of_le_one_right he (monomial_le (fun _ _ => ⟨hn.1,hn.2.1⟩)
    (col_sub _ _ _) (col_sub _ _ _) _ _)

end CoprimeSums.Rough
