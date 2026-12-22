module

public import CoprimeSums.Stability.Budget
public import CoprimeSums.Upper

/-!
# A fixed partition across all cutoffs

The support of the reflected infinite set determines a test at each
prime. The two finite samples can be arbitrarily chosen.
-/

@[expose] public section

open Filter Finset Real CoprimeSums.Upper
open scoped Pointwise Classical

namespace CoprimeSums

/-- Residues taken by the negatives of the elements of A. -/
noncomputable def negClasses (A : Set ℕ) (p : ℕ) : Finset ℕ :=
  (range p).filter (fun i => ∃ a ∈ A, residue 0 0 p a = i)

theorem negClasses_sub (A : Set ℕ) (p : ℕ) : negClasses A p ⊆ range p :=
  filter_subset ..

/-- The total squared error relative to the two complementary models,
normalized so a bounded test has squared error at most this quantity. -/
noncomputable def splitError (A B : Set ℕ) (x p : ℕ) : ℝ :=
  p * Stability.deviation 0 p (part A 0 x) (part B 0 x) (negClasses A p)

namespace Stability

variable {A B : Set ℕ} {C E D : Finset ℕ} {p i x z : ℕ}

theorem fits_samples (h : (A+B).Pairwise Nat.Coprime)
    (hc : (C : Set ℕ) ⊆ A) (he : (E : Set ℕ) ⊆ B) (hp : Nat.Prime p) :
    Fits C E (residue 0 0 p) (· % p) (negClasses A p) where
  covers := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.pos),a,hc ha,rfl⟩
  exceptional i hi := by
    obtain ⟨a,ha,rfl⟩ := (mem_filter.mp hi).2
    have h' : Free 0 {a} E := by
      intro c hc b hb d hd e he'
      simp only [mem_singleton] at hc hd
      subst c d
      simpa using h (Set.add_mem_add ha (he hb)) (Set.add_mem_add ha (he he'))
    exact (fits_of_free (Subset.rfl) h' hp).exceptional _
      (mem_image_of_mem _ (mem_singleton_self a))

theorem part_sub (A : Set ℕ) (x : ℕ) : (part A 0 x : Set ℕ) ⊆ A :=
  fun _ hi => by simpa using (mem_part.mp hi).2

/-- A squared bias bound, uniformly in the choice of the test function. -/
theorem test_sq (C : Finset ℕ) (f : ℕ → ℕ) (D : Finset ℕ)
    {g : ℕ → ℝ} (hg : ∀ i ∈ range p, |g i| ≤ 1) :
    (∑ i ∈ range p, g i * (freq C f i - target p D i))^2 ≤
      p * distSq p C f D := by
  have hs : ∑ i ∈ range p, (g i)^2 ≤ p := by
    calc
      _ ≤ ∑ _i ∈ range p, (1:ℝ) := by
        refine sum_le_sum fun i hi => ?_
        nlinarith [abs_le.mp (hg i hi)]
      _ = _ := by simp
  exact (sum_mul_sq_le_sq_mul_sq (range p) g _).trans
    (mul_le_mul_of_nonneg_right hs (distSq_nn ..))

theorem support_sq {f : ℕ → ℕ} (hc : 0 < C.card) (hf : ∀ a ∈ C, f a ∈ range p)
    (hd : D ⊆ range p) :
    (1 - 2 * D.card / (p:ℝ))^2 ≤ p * distSq p C f D := by
  have he : ∑ i ∈ range p, target p D i = 2 * D.card / (p:ℝ) := by
    have hd' : (range p).filter (· ∈ D) = D := by
      ext i
      simp only [mem_filter,and_iff_right_iff_imp]
      exact fun h => hd h
    unfold target
    rw [← sum_filter,hd',sum_const,nsmul_eq_mul,← mul_div_assoc,mul_comm]
  have h := test_sq C f D (p := p) (g := fun _ => 1) (by simp)
  rwa [show (∑ i ∈ range p, 1 * (freq C f i - target p D i)) =
    1 - 2 * D.card / (p:ℝ) by simp only [one_mul,sum_sub_distrib,freq_sum hc hf,he]] at h

theorem error_nn (A B : Set ℕ) (x p : ℕ) : 0 ≤ splitError A B x p :=
  mul_nonneg (by positivity) (deviation_nn ..)

theorem classes_error (ha : 0 < side A x) (hp : Nat.Prime p) (B : Set ℕ) :
    (1 - 2 * (negClasses A p).card / (p:ℝ))^2 ≤ splitError A B x p := by
  apply (support_sq (C := part A 0 x) (f := residue 0 0 p) ha
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ hp.pos)) (negClasses_sub A p)).trans
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (distSq_nn ..)) (by positivity)

/-- The estimate for arbitrary cutoffs with no growth assumptions. -/
theorem split_budget (h : (A+B).Pairwise Nat.Coprime)
    (ha : z ≤ side A x) (hb : z ≤ side B x) (hz : 0 < z) :
    ∑ p ∈ Nat.primesLE z, log p / p * splitError A B x p ≤
      2 * log x - log (side A x) - log (side B x) - 2 * log z + 24 := by
  have ht := deviation_budget (A := part A 0 x) (B := part B 0 x) ha hb
    (fun _ ha => (mem_part.mp ha).1) (fun _ hb => (mem_part.mp hb).1) hz (U := negClasses A)
    (fun _ hp => fits_samples h (part_sub A x) (part_sub B x) (Nat.prime_of_mem_primesLE hp))
  rw [two_mul]
  apply le_trans _ ht
  apply le_of_eq
  refine sum_congr rfl fun p hp => ?_
  have hp' : (0:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos
  rw [splitError,← mul_assoc,div_mul_cancel₀ _ hp'.ne']

end Stability

end CoprimeSums
