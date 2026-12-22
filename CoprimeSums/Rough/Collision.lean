module

public import CoprimeSums.Rough.Sieve
public import CoprimeSums.Uniform.Rectangle

/-!
# Adding a translation without sharing any prime factors

At scale n, a single forbidden residue at a prime above 2^n costs
at most 8 / 2^n of the probability. Smaller primes are already excluded
by the event being tested. The primes to test come from the old sums
and from differences of two shifts in the same column.
-/

@[expose] public section

open Filter Finset CoprimeSums.Uniform

namespace CoprimeSums.Rough

variable {n i M r : ℕ} {X s D : Finset ℕ} {μ : Law}

private theorem sum_bound {α : Type*} (μ : Law) (I : Finset α) (E : α → Set ℕ)
    (h : ∀ x ∈ I, (2:ℝ)^n * μ.mass (E x) ≤ 8) :
    (2:ℝ)^n * μ.mass (⋃ x ∈ I, E x) ≤ I.card * 8 := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [μ.zero]
  | @insert x I hx ih =>
    have hl := h x (mem_insert_self _ _)
    have hr := ih (fun y hy => h _ (mem_insert_of_mem hy))
    rw [card_insert_of_notMem hx]
    push_cast
    change (2:ℝ)^n * μ.mass (⋃ y ∈ (↑(insert x I) : Set α), E y) ≤ _
    rw [coe_insert,Set.biUnion_insert]
    have hu : μ.mass (E x ∪ ⋃ y ∈ I, E y) ≤ μ.mass (E x) + μ.mass (⋃ y ∈ I, E y) :=
      (le_add_of_nonneg_right (μ.nonneg _)).trans_eq (μ.add _ _)
    exact (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 2^n)).trans
      (by rw [mul_add]; linarith)

def largeOnly (n : ℕ) (P : Finset ℕ) :=
  P.filter (fun p => Nat.Prime p ∧ 2^n < p)

theorem Spread.choose (h : Spread n X μ)
    (hm : 1 ≤ (i:ℝ) * μ.mass (roughJoint s)) (P : Finset ℕ)
    (hc : i * ((largeOnly n P).card * s.card) * 8 < 2^n) :
    ∃ b ∈ X, b ∈ roughJoint s ∧
      ∀ p ∈ P, Nat.Prime p → 2^n < p → ∀ a ∈ s, ¬p ∣ a+b := by
  let I := largeOnly n P ×ˢ s
  let E (x : ℕ × ℕ) : Set ℕ := {b | x.1 ∣ x.2+b}
  have hw : (2:ℝ)^n * μ.mass (⋃ x ∈ I, E x) ≤ I.card * 8 := by
    apply sum_bound
    intro x hx
    obtain ⟨hp,hp'⟩ := (mem_filter.mp (mem_product.mp hx).1).2
    exact h.avoid _ hp hp' x.2
  have hcard : i * (I.card * 8) < 2^n := by
    rw [mul_assoc i] at hc
    unfold I
    rw [card_product]
    exact hc
  by_contra! he
  have hs : roughJoint s ∩ (X : Set ℕ) ⊆ ⋃ x ∈ I, E x := by
    rintro b ⟨hb,hb'⟩
    obtain ⟨p,hp,h₁,h₂,a,ha,hd⟩ := he b hb' hb
    exact Set.mem_iUnion₂.mpr ⟨(p,a),mem_product.mpr
      ⟨mem_filter.mpr ⟨hp,h₁,h₂⟩,ha⟩,hd⟩
  rw [h.support] at hm
  have hc' : (i:ℝ) * (I.card * 8) < 2^n := by exact_mod_cast hcard
  apply hc'.not_ge
  calc
    (2:ℝ)^n ≤ 2^n * (i * μ.mass (⋃ x ∈ I, E x)) :=
      le_mul_of_one_le_right (by positivity) (hm.trans
        (mul_le_mul_of_nonneg_left (μ.mono hs) (Nat.cast_nonneg _)))
    _ ≤ _ := by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)

theorem Spread.extend (h : Spread n (interval n M r) μ)
    (hm : 1 ≤ (i:ℝ) * μ.mass (roughJoint s)) (hs : s.Nonempty)
    (hr : Rect s D) (hc : i * ((largeOnly n (Rect.primes D s)).card * s.card) * 8 < 2^n) :
    ∃ b ∈ interval n M r, b ∈ roughJoint s ∧ b ∉ D ∧ Rect s (insert b D) := by
  obtain ⟨b,hb,hb',hav⟩ := h.choose hm _ hc
  have he := (mem_interval.mp hb).1
  have hl := (length_pos n).trans he.1
  have hz : Brun.Survives (Rect.forbidden s) (Rect.primes D s) b := by
    intro p hp hmem
    have hpr : Nat.Prime p := by
      rcases mem_union.mp hp with h'|h' <;>
        obtain ⟨v,_,hv⟩ := mem_biUnion.mp h' <;> exact Nat.prime_of_mem_primeFactors hv
    obtain ⟨a,ha,heq⟩ := mem_image.mp hmem
    have hd : p ∣ a+b := by rw [add_comm]; exact dvd_of_negRes hpr.pos heq
    rcases le_or_gt p (2^n) with hle|hlt
    · exact hb' a ha p hpr (by rwa [threshold_eq he]) hd
    · exact hav p hp hpr hlt a ha hd
  obtain ⟨hf,hh⟩ := hr.swap.extend_of_survives hs hl hz
  exact ⟨b,hb,hb',hf,hh.swap⟩

/-- Each old sum can have only a bounded number of relevant factors.
The bound is independent of n and of the number of shifts. -/
private theorem factor_count {a : ℕ} (hn : 0 < n) (ha : a ≤ 2^(100002*n)) :
    (largeOnly n a.primeFactors).card ≤ 100002 := by
  by_cases hz : a = 0
  · simp [hz,largeOnly]
  let P := largeOnly n a.primeFactors
  apply Nat.le_of_mul_le_mul_left _ hn
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_mul,mul_comm n 100002]
  calc
    _ = ∏ _p ∈ P, 2^n := (prod_const _).symm
    _ ≤ ∏ p ∈ P, p := prod_le_prod fun _ hp => (mem_filter.mp hp).2.2.le
    _ ≤ ∏ p ∈ a.primeFactors, p := prod_le_prod_of_subset_of_one_le
      (filter_subset _ _) (fun _ hp _ => (Nat.prime_of_mem_primeFactors hp).pos)
    _ ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) (Nat.prod_primeFactors_dvd _)
    _ ≤ _ := ha

theorem collision_count (hn : 0 < n)
    (hs : ∀ a ∈ s, a ≤ 2^n) (hd : ∀ b ∈ D, b ≤ 2*length n) :
    (largeOnly n (Rect.primes D s)).card ≤ D.card * s.card * 100002 := by
  let P := (D ×ˢ s).biUnion fun x => largeOnly n (x.1+x.2).primeFactors
  have sub : largeOnly n (Rect.primes D s) ⊆ P := by
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    rcases mem_union.mp hp with h|h
    · obtain ⟨x,hx,hx'⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hx',hp'⟩⟩
    · obtain ⟨x,hx,hx'⟩ := mem_biUnion.mp h
      have hz := (Nat.le_of_mem_primeFactors hx').trans
        ((Nat.sub_le _ _).trans (hs _ (mem_product.mp hx).1))
      exact (hp'.2.not_ge hz).elim
  apply (card_le_card sub).trans
  rw [← card_product]
  apply card_biUnion_le_card_mul
  intro x hx
  apply factor_count hn
  have hl : 2^n ≤ length n := Nat.pow_le_pow_right (by decide) (by omega)
  have hu : 4*length n ≤ 2^(100002*n) := by
    change 2^2 * 2^(100000*n) ≤ _
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨ha,hb⟩ := mem_product.mp hx
  have := hs _ hb
  have := hd _ ha
  omega

/-- A fixed cost per selected column, as long as the set of shifts
and the reciprocal probability bound are fixed. -/
def fee (i k : ℕ) := i * k * 100002 * k * 8

theorem extend_of_room (h : Spread n (interval n M r) μ)
    (hm : 1 ≤ (i:ℝ) * μ.mass (roughJoint s)) (hs : s.Nonempty)
    (hr : Rect s D) (hn : 0 < n)
    (ha : ∀ a ∈ s, a ≤ 2^n) (hb : ∀ b ∈ D, b ≤ 2*length n)
    (hc : fee i s.card * D.card < 2^n) :
    ∃ b ∈ interval n M r, b ∈ roughJoint s ∧ b ∉ D ∧ Rect s (insert b D) := by
  apply h.extend hm hs hr
  apply lt_of_le_of_lt _ hc
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (collision_count hn ha hb)))).trans
  unfold fee
  exact le_of_eq (by ring)

end CoprimeSums.Rough
