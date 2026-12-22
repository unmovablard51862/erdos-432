module

public import CoprimeSums.Rough.Subset

/-!
# Elementary harmonic estimates

For the lower product bound, remove the multiples of each prime from
a finite harmonic sum. For the tail estimates, telescope the reciprocals
of consecutive integers. All products and sums here are finite.
-/

@[expose] public section

open Finset

namespace CoprimeSums.Rough

noncomputable def reci (n : ℕ) : ℝ := 1 / n
noncomputable def harm (m : ℕ) := ∑ n ∈ Ioc 0 m, reci n

theorem reci_nn (n : ℕ) : 0 ≤ reci n := by unfold reci; positivity

theorem harm_bounds (n : ℕ) :
    (n : ℝ) ≤ 2*harm (2^n) ∧ harm (2^n) ≤ n+1 := by
  induction n with
  | zero => norm_num [harm,reci,show Ioc 0 1 = ({1} : Finset ℕ) by decide]
  | succ n ih =>
    let a := 2^n
    have hp : 0 < a := by unfold a; positivity
    have h' : 0 < (a : ℝ) := by exact_mod_cast hp
    have he : harm (2^(n+1)) = harm (2^n) + ∑ i ∈ Ioc a (2*a), reci i := by
      rw [pow_succ,mul_comm]
      change harm (2*a) = harm a + _
      unfold harm
      rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) (show a ≤ 2*a by omega),
        sum_union (by rw [disjoint_left]; intro i hi hi'; exact (mem_Ioc.mp hi').1.not_ge (mem_Ioc.mp hi).2)]
    have hc : (Ioc a (2*a)).card = a := by rw [Nat.card_Ioc]; omega
    have hl : (1:ℝ)/2 ≤ ∑ i ∈ Ioc a (2*a), reci i := by
      calc
        _ = ∑ _i ∈ Ioc a (2*a), (1:ℝ)/(2*a) := by
          rw [sum_const,nsmul_eq_mul,hc]
          field_simp
        _ ≤ _ := by
          refine sum_le_sum fun i hi => ?_
          obtain ⟨hi,hi'⟩ := mem_Ioc.mp hi
          exact one_div_le_one_div_of_le (by exact_mod_cast (hp.trans hi)) (by exact_mod_cast hi')
    have hu : ∑ i ∈ Ioc a (2*a), reci i ≤ 1 := by
      calc
        _ ≤ ∑ _i ∈ Ioc a (2*a), (1:ℝ)/a := by
          refine sum_le_sum fun i hi => ?_
          exact one_div_le_one_div_of_le h' (by exact_mod_cast (mem_Ioc.mp hi).1.le)
        _ = _ := by rw [sum_const,nsmul_eq_mul,hc]; field_simp
    rw [he,Nat.cast_succ]
    constructor <;> linarith

private theorem tail_full {W n : ℕ} (hw : 0 < W) (hn : W ≤ n) :
    (∑ i ∈ Ioc W n, (1:ℝ)/(i:ℝ)^2) + 1/n ≤ 1/W := by
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hp : 0 < (n : ℝ) := by exact_mod_cast hw.trans_le hn
    have hi : Ioc W (n+1) = insert (n+1) (Ioc W n) := by
      ext i
      rw [mem_insert,mem_Ioc,mem_Ioc]
      omega
    rw [hi,sum_insert (by simp),Nat.cast_succ]
    have h : 1 / ((n : ℝ) + 1)^2 + 1/(n+1) ≤ 1/n := by
      field_simp
      linarith
    linarith

theorem tail {W : ℕ} {E : Finset ℕ} (hw : 0 < W) (he : ∀ i ∈ E, W < i) :
    ∑ i ∈ E, (1:ℝ)/(i:ℝ)^2 ≤ 1/W := by
  let n := W + E.sup id
  have hs : E ⊆ Ioc W n := fun i hi => mem_Ioc.mpr
    ⟨he i hi,(show i ≤ E.sup id from le_sup (f := id) hi).trans (Nat.le_add_left _ _)⟩
  apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
  exact (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 1/n)).trans
    (tail_full hw (Nat.le_add_right W _))

private def clean (X : ℕ) (P : Finset ℕ) :=
  (Ioc 0 X).filter fun a => ∀ p ∈ P, ¬p ∣ a

private theorem sift_one (X p : ℕ) (P : Finset ℕ) (hp : 0 < p) :
    (1 - reci p) * (∑ i ∈ clean X P, reci i) ≤ ∑ i ∈ clean X (insert p P), reci i := by
  let D := (clean X P).filter fun i => p ∣ i
  have hmem (i : ℕ) (hi : i ∈ D) : i/p ∈ clean X P := by
    obtain ⟨hi,hd⟩ := mem_filter.mp hi
    obtain ⟨hm,hn⟩ := mem_filter.mp hi
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hm
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₁ hd) hp,
      (Nat.div_le_self _ _).trans h₂⟩,?_⟩
    intro q hq h
    apply hn q hq
    exact h.trans (dvd_of_mul_right_eq _ (Nat.div_mul_cancel hd))
  have hi : Set.InjOn (fun i => i / p) (D : Set ℕ) := by
    intro a ha b hb h
    change a / p = b / p at h
    exact (Nat.div_mul_cancel (mem_filter.mp ha).2).symm.trans
      ((congrArg (· * p) h).trans (Nat.div_mul_cancel (mem_filter.mp hb).2))
  have hd : ∑ i ∈ D, reci i ≤ reci p * ∑ i ∈ clean X P, reci i := by
    calc
      _ = reci p * ∑ i ∈ D.image (fun i => i / p), reci i := by
        rw [sum_image hi,mul_sum]
        refine sum_congr rfl fun i hh => ?_
        have h := Nat.div_mul_cancel (mem_filter.mp hh).2
        conv => lhs; rw [← h]
        simp [reci,mul_comm]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (reci_nn _)
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => reci_nn i)
        intro j hj
        obtain ⟨i,hii,rfl⟩ := mem_image.mp hj
        exact hmem i hii
  have he : (clean X P).filter (fun i => ¬p ∣ i) = clean X (insert p P) := by
    ext i
    simp only [clean,mem_filter,forall_mem_insert]
    tauto
  have h := sum_filter_add_sum_filter_not (clean X P) (fun i => p ∣ i) reci
  rw [he] at h
  unfold D at hd
  linarith

private theorem sift_many (X : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    harm X * ∏ p ∈ P, (1 - reci p) ≤ ∑ i ∈ clean X P, reci i := by
  induction P using Finset.induction_on with
  | empty => simp [harm,clean]
  | @insert p P hn ih =>
    have h := (hp p (mem_insert_self _ _)).pos
    have h' : 0 ≤ 1 - reci p := sub_nonneg.mpr
      (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h : (1:ℝ) ≤ p) |>.trans (by norm_num))
    rw [prod_insert hn,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (ih (fun q hq => hp q (mem_insert_of_mem hq))) h').trans
      (sift_one X p P h)

theorem sift_all (X : ℕ) :
    harm X * ∏ p ∈ Nat.primesLE X, (1 - reci p) ≤ 1 := by
  apply (sift_many X _ (fun _ hp => Nat.prime_of_mem_primesLE hp)).trans
  have hs : clean X (Nat.primesLE X) ⊆ {1} := by
    intro i hi
    obtain ⟨hm,hn⟩ := mem_filter.mp hi
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hm
    rw [mem_singleton]
    by_contra he
    exact hn _ (Nat.mem_primesLE.mpr ⟨(Nat.minFac_le h₁).trans h₂,Nat.minFac_prime he⟩)
      (Nat.minFac_dvd i)
  apply (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => reci_nn i)).trans
  simp [reci]

end CoprimeSums.Rough
