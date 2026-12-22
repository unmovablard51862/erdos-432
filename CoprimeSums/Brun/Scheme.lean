module

public import CoprimeSums.Brun.Progression

/-!
# Combining sieve bounds

On good integers the upper weight is 1 and the error is zero. On every
other integer the error dominates the upper weight. On joining two groups
of primes the upper weights multiply and the relative errors add.
-/

@[expose] public section

open Finset

namespace CoprimeSums.Brun

def Survives (R : ℕ → Finset ℕ) (P : Finset ℕ) (b : ℕ) : Prop :=
  ∀ p ∈ P, b % p ∉ R p

structure Valid (R : ℕ → Finset ℕ) (P : Finset ℕ) (r : ℕ) : Prop where
  prime : ∀ p ∈ P, Nat.Prime p
  residues : ∀ p ∈ P, ∀ a ∈ R p, a < p
  bound : ∀ p ∈ P, (R p).card ≤ r
  proper : ∀ p ∈ P, (R p).card < p

variable {R : ℕ → Finset ℕ} {P Q : Finset ℕ} {r n k : ℕ} {ε δ : ℝ}

theorem Valid.subset (h : Valid R P r) (hs : Q ⊆ P) : Valid R Q r :=
  ⟨fun p hp => h.prime p (hs hp), fun p hp => h.residues p (hs hp),
    fun p hp => h.bound p (hs hp),fun p hp => h.proper p (hs hp)⟩

theorem survives_union {b : ℕ} :
    Survives R (P ∪ Q) b ↔ Survives R P b ∧ Survives R Q b := by
  simp only [Survives,mem_union,or_imp,forall_and]

/-- The integer n bounds the base-2 logarithm of both the absolute error
and the reciprocal of the main density. -/
def Scheme (R : ℕ → Finset ℕ) (P : Finset ℕ) (ε : ℝ) (n : ℕ) : Prop :=
  ∃ (U E : ℕ → ℝ) (u e : ℝ),
    Op P U u (2^n) ∧ Op P E e (2^n) ∧ 0 ≤ u ∧ 1 ≤ u * 2^n ∧ e ≤ ε*u ∧
    (∀ b, 0 ≤ U b) ∧ (∀ b, 0 ≤ E b) ∧
    (∀ b, Survives R P b → U b = 1 ∧ E b = 0) ∧
    (∀ b, ¬Survives R P b → U b ≤ E b)

namespace Scheme

theorem empty (R : ℕ → Finset ℕ) : Scheme R ∅ 0 0 := by
  refine ⟨fun _ => 1, fun _ => 0,1,0,by simpa using Op.one ∅,
    (Op.zero ∅).weaken Subset.rfl (by norm_num),?_⟩
  simp [Survives]

theorem weaken (h : Scheme R P ε n) (he : ε ≤ δ) (hc : n ≤ k) : Scheme R P δ k := by
  obtain ⟨U,E,u,e,hu,hE,hp,hl,hb,hrest⟩ := h
  have hi : (2 : ℝ)^n ≤ 2^k := pow_le_pow_right₀ (by norm_num) hc
  exact ⟨U,E,u,e,hu.weaken Subset.rfl hi,hE.weaken Subset.rfl hi,hp,
    hl.trans (mul_le_mul_of_nonneg_left hi hp),hb.trans (mul_le_mul_of_nonneg_right he hp),hrest⟩

theorem join (h : Scheme R P ε n) (h' : Scheme R Q δ k) (hd : Disjoint P Q) :
    Scheme R (P ∪ Q) (ε+δ) (n+k+1) := by
  obtain ⟨U,E,u,e,hu,hE,hp,hl,hb,hU0,hE0,h1,h2⟩ := h
  obtain ⟨V,D,v,d,hv,hD,hq,hm,hc,hV0,hD0,h3,h4⟩ := h'
  have heq : (2 : ℝ)^(n+k+1) = 2^n * 2^k + 2^n * 2^k := by rw [pow_succ,pow_add,mul_two]
  have hle : (2 : ℝ)^n * 2^k ≤ 2^(n+k+1) := by rw [heq]; apply le_add_of_nonneg_right; positivity
  refine ⟨fun b => U b * V b, fun b => E b * V b + U b * D b, u*v,e*v+u*d,
    (hu.mul hv hd).weaken Subset.rfl hle,((hE.mul hv hd).add (hu.mul hD hd)).weaken
      Subset.rfl heq.ge, mul_nonneg hp hq,?_,?_,?_,?_,?_,?_⟩
  · have ht := one_le_mul_of_one_le_of_one_le hl hm
    rw [mul_mul_mul_comm] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left hle (mul_nonneg hp hq))
  · calc
      _ ≤ ε*u*v + u*(δ*v) := add_le_add
        (mul_le_mul_of_nonneg_right hb hq) (mul_le_mul_of_nonneg_left hc hp)
      _ = _ := by ring
  · exact fun b => mul_nonneg (hU0 b) (hV0 b)
  · exact fun b => add_nonneg (mul_nonneg (hE0 b) (hV0 b)) (mul_nonneg (hU0 b) (hD0 b))
  · intro b hgood
    obtain ⟨ha,hb⟩ := survives_union.mp hgood
    simp [(h1 b ha).1,(h1 b ha).2,(h3 b hb).1,(h3 b hb).2]
  · intro b hbad
    by_cases ha : Survives R P b
    · have hn : ¬Survives R Q b := fun hb => hbad (survives_union.mpr ⟨ha,hb⟩)
      exact le_add_of_nonneg_of_le (mul_nonneg (hE0 b) (hV0 b))
        (mul_le_mul_of_nonneg_left (h4 b hn) (hU0 b))
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (h2 b ha) (hV0 b))
        (mul_nonneg (hU0 b) (hD0 b))

private theorem full {F : ℕ → ℝ} {u C : ℝ} (h : Op P F u C) (m X : ℕ) :
    |(∑ b ∈ Ico m (m+X), F b) - X*u| ≤ C := by
  have he := h.estimate m X 1 0 (by decide) (fun _ _ hp => hp.not_dvd_one)
  have hs : slice m X 1 0 = Ico m (m+X) :=
    filter_eq_self.mpr (fun _ _ => Nat.modEq_one)
  rwa [hs,Nat.cast_one,div_one] at he

/-- A quantitative lower bound on survivor counts in *every* interval. -/
theorem count (h : Scheme R P ε n) (he : ε ≤ 1/2) (m X : ℕ)
    [DecidablePred (Survives R P)] :
    (X : ℝ) ≤ 2 * (2 : ℝ)^n * (((Ico m (m+X)).filter (Survives R P)).card + 2 * 2^n) := by
  obtain ⟨U,E,u,e,hu,hE,hp,hl,hb,_,_,h1,h2⟩ := h
  have hsum : (∑ b ∈ Ico m (m+X), U b) - (∑ b ∈ Ico m (m+X), E b) ≤
      (((Ico m (m+X)).filter (Survives R P)).card : ℝ) := by
    rw [← sum_sub_distrib,← sum_boole]
    refine sum_le_sum fun b _ => ?_
    split
    · rename_i hs; simp [(h1 b hs).1,(h1 b hs).2]
    · rename_i hs; exact sub_nonpos.mpr (h2 b hs)
  have hlo := (abs_le.mp (full hu m X)).1
  have hhi := (abs_le.mp (full hE m X)).2
  have he' := mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right he hp))
    (Nat.cast_nonneg X : 0 ≤ (X : ℝ))
  have hhalf : (X : ℝ) * u / 2 ≤ (((Ico m (m+X)).filter (Survives R P)).card : ℝ)
      + 2 * 2^n := by linarith
  have h' := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ (2 : ℝ) * 2^n by positivity)
  have h'' := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg X : 0 ≤ (X : ℝ))
  linarith

theorem exists_in_interval (h : Scheme R P ε n) (he : ε ≤ 1/2) (m X : ℕ)
    (hx : 4 * (2^n)^2 < X) : ∃ b ∈ Ico m (m+X), Survives R P b := by
  classical
  by_contra! hno
  have hinter : (Ico m (m+X)).filter (Survives R P) = ∅ := filter_eq_empty_iff.mpr hno
  have hc := h.count he m X
  rw [hinter,card_empty,Nat.cast_zero] at hc
  have ht : 4 * ((2 : ℝ)^n)^2 < X := by exact_mod_cast hx
  linarith

end Scheme
end CoprimeSums.Brun
