module

public import CoprimeSums.Retention
public import Mathlib.Data.Nat.Periodic
public import Mathlib.Data.Nat.ChineseRemainder

/-!
# Counting a residue class in an interval

A complete period supplies exactly one representative. We retain the
absolute error of one even for progressions much longer than the interval.
-/

@[expose] public section

open Finset

namespace CoprimeSums.Brun

def slice (m X d a : ℕ) := (Ico m (m+X)).filter (fun b => b ≡ a [MOD d])

theorem slice_period {d : ℕ} (hd : 0 < d) (m a : ℕ) :
    (slice m d d a).card = 1 := by
  have hp : Function.Periodic (fun b => b ≡ a [MOD d]) d := by
    intro b
    simp [Nat.ModEq]
  have he : (range d).filter (fun b => b ≡ a [MOD d]) = {a % d} := by
    ext b
    rw [mem_filter,mem_range,mem_singleton]
    exact ⟨fun ⟨h,he⟩ => (Nat.mod_eq_of_lt h).symm.trans he,
      fun e => e.symm ▸ And.intro (Nat.mod_lt a hd) (Nat.mod_modEq a d)⟩
  rw [slice,Nat.filter_Ico_card_eq_of_periodic _ _ _ hp,Nat.count_eq_card_filter_range,
    he,card_singleton]

private theorem slice_multiple {d : ℕ} (hd : 0 < d) (m a k : ℕ) :
    (slice m (k*d) d a).card = k := by
  induction k with
  | zero => simp [slice]
  | succ k ih =>
    have hd' : Disjoint (slice m (k*d) d a) (slice (m+k*d) d d a) :=
      disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)
    have hu : slice m ((k+1)*d) d a = slice m (k*d) d a ∪ slice (m+k*d) d d a := by
      unfold slice
      rw [add_mul,one_mul,← add_assoc,← filter_union,Ico_union_Ico_eq_Ico
        (Nat.le_add_right _ _) (Nat.le_add_right _ _)]
    rw [hu,card_union_of_disjoint hd',ih,slice_period hd]

private theorem slice_mono (m d a : ℕ) : Monotone (fun X => slice m X d a) :=
  fun _ _ h => filter_subset_filter _ (Ico_subset_Ico le_rfl (Nat.add_le_add_left h _))

theorem slice_error {d : ℕ} (hd : 0 < d) (m X a : ℕ) :
    |((slice m X d a).card : ℝ) - (X : ℝ) / d| ≤ 1 := by
  let k := X/d
  have hl : k*d ≤ X := Nat.div_mul_le_self _ _
  have hr : X ≤ (k+1)*d := by
    rw [mul_comm]
    exact (Nat.lt_mul_div_succ X hd).le
  have hlo : (k : ℝ) ≤ (slice m X d a).card := by
    have h := card_le_card (slice_mono m d a hl)
    rw [slice_multiple hd] at h
    exact_mod_cast h
  have hhi : ((slice m X d a).card : ℝ) ≤ (k : ℝ)+1 := by
    have h := card_le_card (slice_mono m d a hr)
    rw [slice_multiple hd] at h
    exact_mod_cast h
  have hp : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hl' : (k : ℝ) ≤ (X : ℝ) / d := (le_div_iff₀ hp).mpr (by exact_mod_cast hl)
  have hr' : (X : ℝ) / d ≤ (k : ℝ)+1 := (div_le_iff₀ hp).mpr (by exact_mod_cast hr)
  rw [abs_le]
  constructor <;> linarith

/-- The main term has density v and absolute error at most C on every
progression with step coprime to the primes in P. -/
def Estimate (P : Finset ℕ) (F : ℕ → ℝ) (v C : ℝ) : Prop :=
  ∀ m X d a : ℕ, 0 < d → (∀ p ∈ P, Nat.Prime p → ¬p ∣ d) →
    |(∑ b ∈ slice m X d a, F b) - (X : ℝ) / d * v| ≤ C

theorem estimate_one : Estimate ∅ (fun _ => 1) 1 1 := by
  intro m X d a hd _
  simpa only [sum_const,nsmul_eq_mul,mul_one] using slice_error hd m X a

/-- An operator is a multiplier which can be applied to any existing
estimate on disjoint primes. Costs multiply under composition. -/
structure Op (P : Finset ℕ) (F : ℕ → ℝ) (v C : ℝ) : Prop where
  nonneg : 0 ≤ C
  act : ∀ {Q : Finset ℕ} {G : ℕ → ℝ} {u B : ℝ}, Disjoint P Q → 0 ≤ B →
    Estimate Q G u B → Estimate (P ∪ Q) (fun b => F b * G b) (v*u) (C*B)

namespace Op

variable {P Q : Finset ℕ} {F G : ℕ → ℝ} {v u C D : ℝ}

theorem estimate (h : Op P F v C) : Estimate P F v C := by
  simpa only [union_empty,mul_one] using h.act (disjoint_empty_right _) zero_le_one estimate_one

theorem weaken (h : Op P F v C) (hPQ : P ⊆ Q) (hc : C ≤ D) : Op Q F v D := by
  refine ⟨h.nonneg.trans hc,?_⟩
  intro S w t B hs hb he m X d a hd hp
  apply le_trans _ (mul_le_mul_of_nonneg_right hc hb)
  exact h.act (disjoint_of_subset_left hPQ hs) hb he m X d a hd
    fun p hp' => hp p (union_subset_union hPQ Subset.rfl hp')

theorem one (P : Finset ℕ) : Op P (fun _ => 1) 1 1 := by
  refine ⟨zero_le_one,?_⟩
  intro S w t B _ _ he m X d a hd hp
  simp only [one_mul]
  exact he m X d a hd (fun p hp' => hp p (mem_union_right _ hp'))

theorem zero (P : Finset ℕ) : Op P (fun _ => 0) 0 0 := by
  refine ⟨le_rfl,?_⟩
  intro S w t B _ _ he m X d a hd hp
  simp

theorem add (hf : Op P F v C) (hg : Op P G u D) :
    Op P (fun b => F b + G b) (v+u) (C+D) := by
  refine ⟨add_nonneg hf.nonneg hg.nonneg,?_⟩
  intro S w t B hs hb he m X d a hd hp
  have h := (abs_add_le _ _).trans (add_le_add
    (hf.act hs hb he m X d a hd hp) (hg.act hs hb he m X d a hd hp))
  simp only [add_mul,sum_add_distrib,mul_add]
  rw [add_sub_add_comm]
  exact h

theorem sub (hf : Op P F v C) (hg : Op P G u D) :
    Op P (fun b => F b - G b) (v-u) (C+D) := by
  refine ⟨add_nonneg hf.nonneg hg.nonneg,?_⟩
  intro S w t B hs hb he m X d a hd hp
  have h := (abs_sub _ _).trans (add_le_add
    (hf.act hs hb he m X d a hd hp) (hg.act hs hb he m X d a hd hp))
  simp only [sub_mul,sum_sub_distrib,mul_sub,add_mul]
  rw [sub_sub_sub_comm]
  exact h

theorem mul (hf : Op P F v C) (hg : Op Q G u D) (h : Disjoint P Q) :
    Op (P ∪ Q) (fun b => F b * G b) (v*u) (C*D) := by
  refine ⟨mul_nonneg hf.nonneg hg.nonneg,?_⟩
  intro S w t B hs hb he
  obtain ⟨hP,hQ⟩ := disjoint_union_left.mp hs
  have h' := hf.act (disjoint_union_right.mpr ⟨h,hP⟩) (mul_nonneg hg.nonneg hb)
    (hg.act hQ hb he)
  simpa only [mul_assoc,union_assoc] using h'

theorem sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (a c : ι → ℝ)
    (hf : ∀ i ∈ s, Op P (f i) (a i) (c i)) :
    Op P (fun b => ∑ i ∈ s, f i b) (∑ i ∈ s, a i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero P
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hf i (mem_insert_self _ _)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

/-- A single residue. Restricting a progression simply replaces its modulus
by p times the modulus, without enlarging the absolute error. -/
theorem residue {p : ℕ} (pp : Nat.Prime p) (r : ℕ) :
    Op {p} (fun b => if b ≡ r [MOD p] then 1 else 0) (1/(p : ℝ)) 1 := by
  refine ⟨zero_le_one,?_⟩
  intro S w t B hs hb he m X d a hd hp
  have hn := hp p (mem_union_left _ (mem_singleton_self p)) pp
  have hc := pp.coprime_iff_not_dvd.mpr hn
  obtain ⟨c,hc1,hc2⟩ := Nat.chineseRemainder hc r a
  have heq : (slice m X d a).filter (fun b => b ≡ r [MOD p]) = slice m X (p*d) c := by
    ext b
    simp only [slice,mem_filter,Nat.modEq_and_modEq_iff_modEq_mul hc |>.symm,and_assoc]
    exact and_congr_right fun _ => ⟨fun ⟨h₁,h₂⟩ => ⟨h₂.trans hc1.symm,h₁.trans hc2.symm⟩,
      fun ⟨h₁,h₂⟩ => ⟨h₂.trans hc2,h₁.trans hc1⟩⟩
  have hcop : ∀ q ∈ S, Nat.Prime q → ¬q ∣ p*d := by
    intro q hq hq' hdiv
    rcases hq'.dvd_mul.mp hdiv with h | h
    · have he := (Nat.prime_dvd_prime_iff_eq hq' pp).mp h
      exact disjoint_left.mp hs (mem_singleton.mpr he) hq
    · exact hp q (mem_union_right _ hq) hq' h
  simp only [ite_mul,one_mul,zero_mul,← sum_filter,heq]
  have e : (X : ℝ) / d * (1/(p : ℝ)*t) = (X : ℝ) / (↑(p*d : ℕ)) * t := by
    rw [Nat.cast_mul,← mul_assoc,div_mul_div_comm,mul_one,mul_comm (d : ℝ)]
  rw [e]
  exact he m X (p*d) c (Nat.mul_pos pp.pos hd) hcop

end Op
end CoprimeSums.Brun
