module

public import CoprimeSums.Upper.Variance

/-!
# Combining independent quadratic tests

Each group gives one factor D in the bound for survivors. We record
the cost and modulus bounds through the number of groups r. The same
statement will be used for both fixed and growing sets of shifts.
-/

@[expose] public section

open Finset CoprimeSums.Brun

namespace CoprimeSums.Upper

def Gain (R : ℕ → Finset ℕ) (P : Finset ℕ) (Y r D : ℕ) : Prop :=
  ∃ (f : ℕ → ℝ) (v M : ℝ),
    Expansion P ((Y*Y)^r) f v ((4*(Y:ℝ)^4)^r) ∧
    0 ≤ v ∧ v ≤ M ∧ (D:ℝ)^r ≤ M ∧
    (∀ b, 0 ≤ f b) ∧ (∀ b, Survives R P b → f b = M^2)

namespace Gain

variable {R : ℕ → Finset ℕ} {P Q : Finset ℕ} {X Y r D : ℕ}

theorem empty (R : ℕ → Finset ℕ) (Y D : ℕ) : Gain R ∅ Y 0 D := by
  refine ⟨fun _ => 1,1,1,?_,by norm_num,le_rfl,by simp,by simp,by simp⟩
  simpa using Expansion.const ∅ (Q := 1) (by decide) 1

theorem more (h : Gain R P Y r D) (hp : P ⊆ Q) : Gain R Q Y r D := by
  obtain ⟨f,v,M,hf,hv,hm,hg,hpos,he⟩ := h
  exact ⟨f,v,M,hf.larger hp le_rfl,hv,hm,hg,hpos,fun b hb =>
    he b (fun p hp' => hb p (hp hp'))⟩

theorem append (h : Gain R P Y r D) (hd : Disjoint P Q)
    (hr : ∀ p ∈ Q, R p ⊆ range p) (hp : Q ⊆ Nat.primesLE Y) (hl : D ≤ load R Q) :
    Gain R (P ∪ Q) Y (r+1) D := by
  obtain ⟨f,v,M,hf,hv,hm,hg,hpos,he⟩ := h
  obtain ⟨hv',hm'⟩ := variance_bounds hr (fun _ h => Nat.prime_of_mem_primesLE (hp h))
  refine ⟨fun b => f b * test R Q b,v * (∑ p ∈ Q, variance R p),M * load R Q,?_,
    mul_nonneg hv hv',mul_le_mul hm hm' hv' (hv.trans hm),?_,?_,?_⟩
  · rw [pow_succ,pow_succ _ r]
    exact hf.mul (expand_test hr hp) hd
  · rw [pow_succ]
    exact mul_le_mul hg hl (Nat.cast_nonneg _) (hv.trans hm)
  · exact fun b => mul_nonneg (hpos b) (sq_nonneg _)
  · intro b hb
    obtain ⟨ha,hb'⟩ := survives_union.mp hb
    simp only [he b ha,test_survives hb',mul_pow]

theorem count {S : Finset ℕ} {k H : ℕ}
    (h : Gain R P Y r D) (hd : 1 ≤ D) (hx : 1 ≤ X) (hS : ∀ b ∈ S, b ≤ X)
    (hs : ∀ b ∈ S, Survives R P (b+X))
    (hh : 0 < H) (hq : 2*((Y*Y)^r) ≤ H) (hk : k*H ≤ X) (he : (4*(Y:ℝ)^4)^r ≤ 2^k) :
    S.card * D^r ≤ 6*X := by
  obtain ⟨f,v,M,hf,hv,hm,hg,hpos,hf'⟩ := h
  have hM : 1 ≤ M := (one_le_pow₀ (by exact_mod_cast hd : (1:ℝ) ≤ D)).trans hg
  have hM' : 0 < M := zero_lt_one.trans_le hM
  have hupper (x : ℕ) : smooth H k f x ≤ 2*M := by
    have h₁ := (abs_le.mp (hf.error hh hq k x)).2
    have h₂ := mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ 1/2^k)
    rw [mul_one_div_cancel (by positivity)] at h₂
    linarith
  have hcount : (S.card:ℝ) * (D:ℝ)^r ≤ 6*(X:ℝ) := by
    apply (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)).trans
    apply le_of_mul_le_mul_right _ hM'
    calc
      (S.card:ℝ) * M * M = ∑ _b ∈ S, M^2 := by rw [sum_const,nsmul_eq_mul,mul_assoc,sq]
      _ = ∑ b ∈ S, f (b+X) := sum_congr rfl (fun b hb => (hf' _ (hs b hb)).symm)
      _ ≤ ∑ x ∈ range (2*X+1), smooth H k f x := cover hS hpos hh hk
      _ ≤ ∑ _x ∈ range (2*X+1), 2*M := sum_le_sum fun x _ => hupper _
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,card_range]
        push_cast
        have hX : (1:ℝ) ≤ X := by exact_mod_cast hx
        nlinarith
  exact_mod_cast hcount

end Gain

end CoprimeSums.Upper
