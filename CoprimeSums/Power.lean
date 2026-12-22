module

public import CoprimeSums.Rough.Infinite
public import CoprimeSums.Uniform.Count

/-!
# A power bound for arbitrary lists of cutoffs

K gives one finite nonempty list per test t. Only the minimum cutoff
needs to tend to infinity. At arbitrarily large t a single pair of sets
succeeds at a fraction at least 1 / g(t) of the entire list. Both g
and the loss in the power bound can tend to infinity arbitrarily slowly.
-/

@[expose] public section

open Filter Finset

namespace CoprimeSums

namespace Rough

def index (x : ℕ) := Nat.log 2 (x / 3) / 100000

theorem index_late : Tendsto index atTop atTop := by
  apply tendsto_atTop.mpr
  intro m
  filter_upwards [eventually_ge_atTop (2^(m * 100000)*3)] with x hx
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 100000)).mpr
    (Nat.le_log_of_pow_le (by decide) ((Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr hx))

theorem index_bounds {x : ℕ} (hx : 3 ≤ x) :
    3*length (index x) ≤ x ∧ x ≤ (4*2^(index x))^100000 := by
  let L := Nat.log 2 (x/3)
  have h : 100000*index x ≤ L := Nat.mul_div_le _ _
  have h' : L < 100000*(index x+1) := Nat.lt_mul_div_succ _ (by decide)
  constructor
  · rw [mul_comm]
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mp
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
      (Nat.pow_log_le_self _ (by omega))
  · have hz : x/3 < 2^(100000*(index x+1)) :=
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).trans_le
        (Nat.pow_le_pow_right (by decide) h')
    calc
      x ≤ 2^(100000*(index x+1))*2^2 := by omega
      _ ≤ _ := by
        rw [show (4:ℕ) = 2^2 by decide, ← pow_add, ← pow_add, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Replace each requested cutoff by an index in the rough sieve. -/
def indexed (K : Tests) : Tests where
  I := K.I
  N t j := index (K.N t j)
  nonempty := K.nonempty
  late := fun m => K.lift (index_late.eventually (eventually_ge_atTop m))

private theorem losses (K : Tests) {g ω : ℕ → ℕ}
    (hg : Tendsto g atTop atTop) (hw : Tendsto ω atTop atTop) :
    ∃ h : ℕ → ℕ, Tendsto h atTop atTop ∧ ∀ t, h t ≤ g t ∧
      ∀ j ∈ K.I t, 4*h t ≤ ω (K.N t j) := by
  classical
  let P (t m : ℕ) := ∀ j ∈ K.I t, 4*m ≤ ω (K.N t j)
  let h (t : ℕ) := Nat.findGreatest (P t) (g t)
  refine ⟨h,?_,fun t => ⟨Nat.findGreatest_le _,Nat.findGreatest_spec
    (P := P t) (Nat.zero_le _) (by simp [P])⟩⟩
  apply tendsto_atTop.mpr
  intro m
  filter_upwards [hg.eventually (eventually_ge_atTop m),
    K.lift (hw.eventually (eventually_ge_atTop (4*m)))] with t ht hK
  exact Nat.le_findGreatest ht hK

end Rough

private theorem power_transfer {x a b d : ℕ} (h : x ≤ a^d) (hab : a ≤ b) :
    x ≤ b^d := h.trans (Nat.pow_le_pow_left hab d)

/-- Unconditional power bounds on a prescribed fraction of a test at
arbitrarily late times. The same pair is used for the entire theorem. -/
theorem power_many (K : Tests) {g ω : ℕ → ℕ}
    (hg : Tendsto g atTop atTop) (hw : Tendsto ω atTop atTop) :
    ∃ A B : Set ℕ, CoprimePair A B ∧ ∀ m, ∃ t ≥ m,
      (K.I t).card ≤ g t * ((K.I t).filter fun j =>
        K.N t j ≤ (ω (K.N t j) * sumsetCounting A B (K.N t j))^100000).card := by
  obtain ⟨h,hh,hb⟩ := Rough.losses K hg hw
  obtain ⟨A,B,hp,ht⟩ := Rough.many (Rough.indexed K) hh
  obtain ⟨l,hl⟩ := eventually_atTop.mp (K.late 3)
  refine ⟨A,B,hp,?_⟩
  intro m
  obtain ⟨t,hmt,hc⟩ := ht (max l m)
  refine ⟨t,le_of_max_le_right hmt,hc.trans (Nat.mul_le_mul (hb t).1 (card_le_card ?_))⟩
  intro j hj
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  obtain ⟨hne,hpow⟩ := Rough.index_bounds (hl t (le_of_max_le_left hmt) j hj)
  refine mem_filter.mpr ⟨hj,power_transfer hpow ?_⟩
  apply (Nat.mul_le_mul_left 4 hj').trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul ((hb t).2 j hj) (sumsetCounting_mono _ _ hne)

private theorem absorb {x y l d p : ℕ} (hd : 0 < d) (hx : 0 < x)
    (h : x ≤ (l*y)^d) (hl : l^(d*(d*p+1)) ≤ x) :
    x^p ≤ y^(d*p+1) := by
  apply (Nat.pow_le_pow_iff_left hd.ne').mp
  apply Nat.le_of_mul_le_mul_right _ hx
  calc
    (x^p)^d * x = x^(d*p+1) := by rw [← pow_mul,mul_comm p,pow_succ]
    _ ≤ ((l*y)^d)^(d*p+1) := Nat.pow_le_pow_left h _
    _ = y^(d*(d*p+1)) * l^(d*(d*p+1)) := by rw [← pow_mul,mul_pow,mul_comm]
    _ ≤ (y^(d*p+1))^d * x := by
      rw [← pow_mul, mul_comm (d*p+1)]
      exact Nat.mul_le_mul_left _ hl

/-- For one fixed pair the estimate holds for every exponent of the
form p / (100000 p + 1), on arbitrarily late tests depending on p. -/
theorem power_many_exp (K : Tests) {g : ℕ → ℕ} (hg : Tendsto g atTop atTop) :
    ∃ A B : Set ℕ, CoprimePair A B ∧ ∀ p m : ℕ, ∃ t ≥ m,
      (K.I t).card ≤ g t * ((K.I t).filter fun j =>
        (K.N t j)^p ≤ (sumsetCounting A B (K.N t j))^(100000*p+1)).card := by
  obtain ⟨A,B,hp,hw⟩ := power_many K hg scale_tendsto
  refine ⟨A,B,hp,?_⟩
  intro p m
  obtain ⟨l,hl⟩ := eventually_atTop.mp ((K.late 1).and
    (K.lift (scale_pow (100000*(100000*p+1)))))
  obtain ⟨t,ht,hc⟩ := hw (max l m)
  refine ⟨t,le_of_max_le_right ht,hc.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro j hj
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  obtain ⟨hx,hs⟩ := hl t (le_of_max_le_left ht)
  exact mem_filter.mpr ⟨hj,absorb (d := 100000) (by decide) (hx j hj) hj'
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (hs j hj))⟩

/-- Test any prescribed sequence of cutoffs tending to infinity. -/
def singletonTests (u : ℕ → ℕ) (hu : Tendsto u atTop atTop) : Tests where
  I _ := {0}
  N t _ := u t
  nonempty _ := singleton_nonempty _
  late m := (hu.eventually (eventually_ge_atTop m)).mono fun _ h _ _ => h

theorem power_subsequence {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) :
    ∃ A B : Set ℕ, CoprimePair A B ∧ ∀ p m : ℕ, ∃ t ≥ m,
      (u t)^p ≤ (sumsetCounting A B (u t))^(100000*p+1) := by
  obtain ⟨A,B,hp,hw⟩ := power_many_exp (singletonTests u hu) scale_tendsto
  refine ⟨A,B,hp,?_⟩
  intro p m
  obtain ⟨t,ht,hc⟩ := hw p m
  have hz := (card_pos.mpr ((singletonTests u hu).nonempty t)).trans_le hc
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_mul_pos_left hz)
  exact ⟨t,ht,(mem_filter.mp hj).2⟩

/-- In particular a fixed positive power is attained infinitely often. -/
theorem power_peaks :
    ∃ A B : Set ℕ, CoprimePair A B ∧ ∀ m, ∃ n ≥ m, n ≤ sumsetCounting A B n ^ 100001 := by
  obtain ⟨A,B,hp,hw⟩ := power_subsequence (u := id) tendsto_id
  refine ⟨A,B,hp,?_⟩
  intro m
  obtain ⟨n,hn,hc⟩ := hw 1 m
  simp only [id_eq] at hc
  rw [pow_one,show 100000*1+1=100001 by decide] at hc
  exact ⟨n,hn,hc⟩

end CoprimeSums
