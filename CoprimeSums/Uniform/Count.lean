module

public import CoprimeSums.Uniform.Run

/-!
# Counting through all the windows

At a cutoff lying before the next row, count the whole rectangle for
an upper bound. For the lower bound discard at most one column. The
relative errors in these estimates can be made arbitrarily small as
the two dimensions separately tend to infinity.
-/

@[expose] public section

open Finset Filter
open scoped Pointwise

namespace CoprimeSums

theorem sumsetCounting_mono (A B : Set ℕ) : Monotone (sumsetCounting A B) := by
  intro m n h
  exact Set.ncard_le_ncard (fun _ hx => ⟨hx.1,hx.2.1,hx.2.2.trans h⟩)
    ((Set.finite_Icc 1 n).inter_of_right _)

namespace Uniform.Run

variable {F : Windows} (R : Run F)

def idx (i : ℕ) := (R.s i).index (R.s (i+1))

theorem idx_mono : Monotone R.idx := by
  intro i j h
  exact Nat.mul_le_mul (card_le_card (R.monoA h))
    (card_le_card (R.monoB (Nat.succ_le_succ h)))

private theorem locate (t : ℕ) (ht : R.idx 0 ≤ t) : ∃ i, R.idx i ≤ t ∧ t < R.idx (i+1) := by
  have ex : ∃ i, t < R.idx i := by
    refine ⟨t+1, (R.countA.id_le (t+1)).trans (Nat.le_mul_of_pos_right _ ?_)⟩
    exact Nat.lt_of_lt_of_le (by decide) (R.s (t+1+1)).two
  have ha := Nat.find_spec ex
  cases he : Nat.find ex with
  | zero => rw [he] at ha; omega
  | succ i =>
    exact ⟨i,le_of_not_gt (Nat.find_min ex (by omega)),he ▸ ha⟩

private theorem capture (i x : ℕ) (hx : x < F.X (R.idx i)) :
    (x ∈ R.A → x ∈ (R.s i).A) ∧ (x ∈ R.B → x ∈ (R.s i).B) := by
  have hh (j : ℕ) (hj : i ≤ j) :
      (x ∈ (R.s j).A → x ∈ (R.s i).A) ∧ (x ∈ (R.s j).B → x ∈ (R.s i).B) := by
    induction j,hj using Nat.le_induction with
    | base => exact ⟨id,id⟩
    | succ j hj ih =>
      have hx' := hx.trans_le (F.start (R.idx_mono hj))
      exact ⟨fun ha => ih.1 (by_contra fun h => hx'.not_ge ((R.step j).row x ha h)),
        fun hb => ih.2 (by_contra fun h => hx'.not_ge ((R.step j).col x hb h))⟩
  constructor
  · rintro ⟨j,hj⟩
    rcases le_total i j with h|h
    · exact (hh j h).1 hj
    · exact (R.monoA h : (R.s j).A ⊆ _) hj
  · rintro ⟨j,hj⟩
    rcases le_total i j with h|h
    · exact (hh j h).2 hj
    · exact (R.monoB h : (R.s j).B ⊆ _) hj

private theorem before {n : ℕ} (i : ℕ) (hn : n < F.X (R.idx i)) :
    sumsetCounting R.A R.B n ≤ (R.s i).A.card * (R.s i).B.card := by
  let P := (R.s i).A ×ˢ (R.s i).B
  let S := P.image fun v => v.1+v.2
  have hs : ((R.A + R.B) ∩ Set.Icc 1 n) ⊆ (S : Set ℕ) := by
    rintro _ ⟨⟨a,ha,b,hb,rfl⟩,_,hle⟩
    change a+b ≤ n at hle
    refine mem_image.mpr ⟨(a,b),mem_product.mpr ⟨?_,?_⟩,rfl⟩
    · exact (R.capture i a (by omega)).1 ha
    · exact (R.capture i b (by omega)).2 hb
  apply (Set.ncard_le_ncard hs S.finite_toSet).trans
  rw [Set.ncard_coe_finset,← card_product]
  exact card_image_le

private theorem inside {n : ℕ} (i : ℕ) (C : Finset ℕ) (hc : C ⊆ (R.s i).B)
    (hn : ∀ a ∈ (R.s i).A, ∀ b ∈ C, a+b ≤ n) :
    (R.s i).A.card * C.card ≤ sumsetCounting R.A R.B n := by
  rw [← card_product,← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun v => v.1+v.2) ?_ ?_
    ((Set.finite_Icc 1 n).inter_of_right _)
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    exact ⟨Set.add_mem_add (show a ∈ R.A from ⟨i,ha⟩) (show b ∈ R.B from ⟨i,hc hb⟩),
      Nat.add_pos_left ((R.s i).good.left a ha) _,hn a ha b hb⟩
  · rintro ⟨a,b⟩ h₁ ⟨c,d⟩ h₂ he
    obtain ⟨ha,hb⟩ := mem_product.mp h₁
    obtain ⟨hc',hd⟩ := mem_product.mp h₂
    obtain ⟨h,h'⟩ := (R.s i).good.unique ha (hc hb) hc' (hc hd) he
    exact Prod.ext h h'

private theorem upper {t m n i : ℕ} (hm : m ≤ i) (ht : R.idx i ≤ t) (ht' : t < R.idx (i+1))
    (hn : n < F.X (t+1)) : m * sumsetCounting R.A R.B n ≤ (m+1)*t := by
  have hs := hn.trans_le (F.start ht')
  apply (Nat.mul_le_mul_left m (R.before _ hs)).trans
  have ha := hm.trans (R.countA.id_le i)
  have hv : m * (R.s (i+1)).A.card ≤ (m+1) * (R.s i).A.card := by
    rw [(R.step i).plus,mul_add,add_mul,mul_one,one_mul]
    omega
  rw [← mul_assoc]
  apply (Nat.mul_le_mul_right _ hv).trans
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ ht

private theorem lower {t m i : ℕ} (hm : 2*m+1 ≤ (R.s (i+1)).B.card)
    (ht : R.idx i ≤ t) (ht' : t < R.idx (i+1)) :
    m*t ≤ (m+1)*sumsetCounting R.A R.B (F.Z t + t) := by
  obtain ⟨C,hc,hc',hs⟩ := (R.s (i+1)).short
  have hk : (R.s (i+1)).A.card ≤ t := by
    have h₁ := Nat.mul_le_mul_left (R.s i).A.card (R.s (i+1)).two
    have h₂ := (R.s i).many
    rw [(R.step i).plus]
    apply le_trans _ ht
    exact le_trans (by omega) h₁
  have hh := R.inside (n := F.Z t+t) (i+1) C hc (fun a ha b hb =>
    Nat.add_le_add (((R.step i).below a ha).trans (F.stop ht)) ((hs b hb).trans hk))
  have hv : m * (R.s (i+1+1)).B.card ≤ (m+1) * C.card := by
    have h₁ := (R.step (i+1)).slow
    apply (Nat.mul_le_mul_left m (show (R.s (i+1+1)).B.card ≤ C.card+2 by omega)).trans
    rw [add_mul,mul_add,one_mul]
    omega
  apply (Nat.mul_le_mul_left m ht'.le).trans
  apply le_trans _ (Nat.mul_le_mul_left (m+1) hh)
  unfold idx Stage.index
  rw [mul_left_comm m,mul_left_comm (m+1)]
  exact Nat.mul_le_mul_left _ hv

theorem count (m : ℕ) :
    ∀ᶠ t in atTop, (∀ n < F.X (t+1), m * sumsetCounting R.A R.B n ≤ (m+1)*t) ∧
      m*t ≤ (m+1)*sumsetCounting R.A R.B (F.Z t+t) := by
  obtain ⟨j,hj⟩ := R.countB (2*m+1)
  filter_upwards [eventually_ge_atTop (R.idx (m+j)+1)] with t ht
  obtain ⟨i,h₁,h₂⟩ := R.locate t ((R.idx_mono (Nat.zero_le (m+j))).trans (by omega))
  have h : m+j < i+1 := lt_of_not_ge fun h => h₂.not_ge ((R.idx_mono h).trans (by omega))
  have hb := hj.trans (card_le_card (R.monoB (by omega : j ≤ i+1)))
  exact ⟨fun _ hn => R.upper (by omega) h₁ h₂ hn,R.lower hb h₁ h₂⟩

end Uniform.Run

/-- Arbitrary prescribed windows, with the same pair working for all error levels m. -/
theorem in_windows (F : Uniform.Windows) :
    ∃ A B : Set ℕ, CoprimePair A B ∧ ∀ m : ℕ,
      ∀ᶠ t in atTop, (∀ n < F.X (t+1), m * sumsetCounting A B n ≤ (m+1)*t) ∧
        m*t ≤ (m+1)*sumsetCounting A B (F.Z t+t) := by
  obtain ⟨R⟩ := Uniform.Run.exists_run F
  exact ⟨R.A,R.B,R.pair,R.count⟩

end CoprimeSums
