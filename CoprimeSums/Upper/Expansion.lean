module

public import CoprimeSums.Upper.Smooth

/-!
# Finite linear combinations of progressions

The parameters are the allowed prime factors, a bound for each modulus,
the function, its mean over a complete period, and an upper bound on
the sum of the absolute coefficients. Products on disjoint sets of
primes have multiplicative means by the Chinese remainder theorem.
-/

@[expose] public section

open Finset

namespace CoprimeSums.Upper

inductive Expansion (P : Finset ℕ) (Q : ℕ) : (ℕ → ℝ) → ℝ → ℝ → Prop where
  | zero : Expansion P Q (fun _ => 0) 0 0
  | residue {d : ℕ} (hd : 0 < d) (hle : d ≤ Q)
      (hs : ∀ p, Nat.Prime p → p ∣ d → p ∈ P) (a : ℕ) :
      Expansion P Q (indicator d a) (1/d) 1
  | add {f g : ℕ → ℝ} {u v c b : ℝ}
      (hf : Expansion P Q f u c) (hg : Expansion P Q g v b) :
      Expansion P Q (fun x => f x + g x) (u+v) (c+b)
  | scale {f : ℕ → ℝ} {u c : ℝ} (a : ℝ) (hf : Expansion P Q f u c) :
      Expansion P Q (fun x => a * f x) (a*u) (|a| * c)
  | raise {f : ℕ → ℝ} {u c b : ℝ} (hf : Expansion P Q f u c) (hc : c ≤ b) :
      Expansion P Q f u b

namespace Expansion

variable {P R : Finset ℕ} {Q M H : ℕ} {f g : ℕ → ℝ} {u v c b : ℝ}

theorem nn (h : Expansion P Q f u c) : 0 ≤ c := by
  induction h with
  | zero => exact le_rfl
  | residue => exact zero_le_one
  | add _ _ ih ih' => exact add_nonneg ih ih'
  | scale _ _ ih => exact mul_nonneg (abs_nonneg _) ih
  | raise _ hle ih => exact ih.trans hle

theorem larger (h : Expansion P Q f u c) (hp : P ⊆ R) (hq : Q ≤ M) :
    Expansion R M f u c := by
  induction h with
  | zero => exact zero
  | residue hd hle hs a => exact residue hd (hle.trans hq) (fun p h₁ h₂ => hp (hs p h₁ h₂)) a
  | add _ _ ih ih' => exact ih.add ih'
  | scale a _ ih => exact ih.scale a
  | raise _ hle ih => exact ih.raise hle

theorem const (P : Finset ℕ) (hq : 0 < Q) (a : ℝ) :
    Expansion P Q (fun _ => a) a |a| := by
  have h : Expansion P Q (indicator 1 0) (1/(1:ℕ)) 1 :=
    residue (by decide) hq (fun _ h hd => (h.ne_one (Nat.dvd_one.mp hd)).elim) _
  simpa only [indicator,Nat.modEq_one,ite_true,Nat.cast_one,div_one,mul_one] using h.scale a

theorem sum {α : Type*} (I : Finset α) (f : α → ℕ → ℝ) (u c : α → ℝ)
    (h : ∀ i ∈ I, Expansion P Q (f i) (u i) (c i)) :
    Expansion P Q (fun x => ∑ i ∈ I, f i x) (∑ i ∈ I, u i) (∑ i ∈ I, c i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using zero (P := P) (Q := Q)
  | @insert i I hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun _ hh => h _ (mem_insert_of_mem hh)))

private theorem product_atom {d e : ℕ}
    (hd : 0 < d) (hd' : d ≤ Q) (hdp : ∀ p, Nat.Prime p → p ∣ d → p ∈ P)
    (he : 0 < e) (he' : e ≤ M) (hep : ∀ p, Nat.Prime p → p ∣ e → p ∈ R)
    (hr : Disjoint P R) (a b : ℕ) :
    Expansion (P ∪ R) (Q*M) (fun x => indicator d a x * indicator e b x)
      (1/(d:ℝ) * (1/(e:ℝ))) (1*1) := by
  have hc : d.Coprime e := Nat.coprime_of_dvd fun p hp h₁ h₂ =>
    disjoint_left.mp hr (hdp p hp h₁) (hep p hp h₂)
  obtain ⟨s,hs,hs'⟩ := Nat.chineseRemainder hc a b
  have hz : (fun x => indicator d a x * indicator e b x) = indicator (d*e) s := by
    funext x
    have h : x ≡ s [MOD d*e] ↔ x ≡ a [MOD d] ∧ x ≡ b [MOD e] := by
      rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
      exact ⟨fun ⟨h₁,h₂⟩ => ⟨h₁.trans hs,h₂.trans hs'⟩,
        fun ⟨h₁,h₂⟩ => ⟨h₁.trans hs.symm,h₂.trans hs'.symm⟩⟩
    simp only [indicator,h]
    split_ifs <;> norm_num1 <;> grind
  rw [hz,div_mul_div_comm,one_mul,← Nat.cast_mul]
  exact residue (Nat.mul_pos hd he) (Nat.mul_le_mul hd' he') (fun p hp ha =>
    mem_union.mpr ((hp.dvd_mul.mp ha).imp (hdp p hp) (hep p hp))) s

private theorem atom_mul {d : ℕ}
    (hd : 0 < d) (hd' : d ≤ Q) (hdp : ∀ p, Nat.Prime p → p ∣ d → p ∈ P) (a : ℕ)
    (hg : Expansion R M g v b) (hr : Disjoint P R) :
    Expansion (P ∪ R) (Q*M) (fun x => indicator d a x * g x) (1/(d:ℝ)*v) (1*b) := by
  induction hg with
  | zero => simpa using zero (P := P ∪ R) (Q := Q*M)
  | residue he he' hep b => exact product_atom hd hd' hdp he he' hep hr _ b
  | add _ _ ih ih' =>
    simp only [mul_add]
    exact ih.add ih'
  | scale t _ ih =>
    simpa only [mul_left_comm t,mul_left_comm |t|] using ih.scale t
  | raise _ h ih => exact ih.raise (mul_le_mul_of_nonneg_left h zero_le_one)

theorem mul (hf : Expansion P Q f u c) (hg : Expansion R M g v b) (hr : Disjoint P R) :
    Expansion (P ∪ R) (Q*M) (fun x => f x * g x) (u*v) (c*b) := by
  induction hf with
  | zero => simpa using zero (P := P ∪ R) (Q := Q*M)
  | residue hd hd' hdp a => exact atom_mul hd hd' hdp a hg hr
  | add _ _ ih ih' =>
    simp only [add_mul]
    exact ih.add ih'
  | scale t _ ih => simpa only [mul_assoc] using ih.scale t
  | raise _ h ih => exact ih.raise (mul_le_mul_of_nonneg_right h hg.nn)

theorem error (hf : Expansion P Q f u c) (hh : 0 < H) (hq : 2*Q ≤ H) (k x : ℕ) :
    |smooth H k f x - u| ≤ c*(1/2^k) := by
  induction hf with
  | zero => simp [smooth_const hh]
  | residue hd hle _ a =>
    rw [one_mul]
    exact residue_smooth hd (by omega) a k x
  | add _ _ ih ih' =>
    rw [smooth_add,add_sub_add_comm,add_mul]
    exact (abs_add_le _ _).trans (add_le_add ih ih')
  | scale t _ ih =>
    rw [smooth_mul,← mul_sub,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (abs_nonneg _)
  | raise _ h ih => exact ih.trans (mul_le_mul_of_nonneg_right h (by positivity))

end Expansion
end CoprimeSums.Upper
