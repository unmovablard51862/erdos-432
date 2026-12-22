module

public import CoprimeSums.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Tactic.Linarith

/-!
# Selection from finite distributions

We only use finite additivity. Along a fixed ultrafilter tending to infinity,
call an event small when its overlap with the hit event of block i tends to
zero as i grows. Small events are closed under finite unions. If an event is
not small, some individual shift in an arbitrarily late block can be added
to it without making it small. Otherwise finitely many small events would
have union of probability greater than one.

This substitutes a direct counting argument for the weak limit of measures
used in the proof of Tao and Ziegler, "Infinite partial sumsets in the primes",
section 3. The stages of a distribution and the indices of the blocks being
tested are separate variables throughout.
-/

@[expose] public section

open Filter Set

namespace CoprimeSums

/-- Prime shifts are events on the possible translations b. -/
def primeAt (a : ℕ) : Set ℕ := {b | Nat.Prime (a + b)}

def hitsOf (event : ℕ → Set ℕ) (s : Finset ℕ) : Set ℕ := ⋃ a ∈ s, event a

def jointOf (event : ℕ → Set ℕ) (s : Finset ℕ) : Set ℕ := {b | ∀ a ∈ s, b ∈ event a}

abbrev hits := hitsOf primeAt
abbrev joint := jointOf primeAt

variable {event : ℕ → Set ℕ}

@[simp] theorem joint_empty : jointOf event ∅ = univ := by
  ext b
  simp [jointOf]

theorem joint_insert (a : ℕ) (s : Finset ℕ) :
    jointOf event (insert a s) = jointOf event s ∩ event a := by
  ext b
  simp [jointOf, and_comm]

/-- A finitely additive probability on translations. Finite weighted averages
are the intended examples. No regularity or independence is assumed. -/
structure Law where
  mass : Set ℕ → ℝ
  zero : mass ∅ = 0
  one : mass univ = 1
  mono : Monotone mass
  add : ∀ E D, mass (E ∪ D) + mass (E ∩ D) = mass E + mass D

theorem Law.nonneg (P : Law) (E : Set ℕ) : 0 ≤ P.mass E :=
  P.zero ▸ P.mono (empty_subset E)

theorem Law.le_one (P : Law) (E : Set ℕ) : P.mass E ≤ 1 :=
  P.one ▸ P.mono (subset_univ E)

noncomputable def stages : Ultrafilter ℕ := Ultrafilter.of atTop

theorem stages_le : (stages : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

variable (event : ℕ → Set ℕ) (H : ℕ → Finset ℕ) (μ : ℕ → Law)

/-- The inner quantifier is along a single ultrafilter on stages.
This makes both small overlaps and positive overlaps stable under intersection
of finitely many conditions on the stage. -/
def Small (E : Set ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ᶠ n in stages, (μ n).mass (E ∩ hitsOf event (H i)) < ε

variable {event H μ}

theorem small_empty : Small event H μ ∅ := by
  intro ε hε
  exact Eventually.of_forall fun _ => Eventually.of_forall fun n => by
    simpa only [empty_inter, (μ n).zero] using hε

theorem Small.union {E D : Set ℕ} (hE : Small event H μ E) (hD : Small event H μ D) :
    Small event H μ (E ∪ D) := by
  intro ε hε
  filter_upwards [hE (ε/2) (half_pos hε), hD (ε/2) (half_pos hε)] with i hi hj
  filter_upwards [hi, hj] with n hn hm
  rw [union_inter_distrib_right]
  have h := (μ n).add (E ∩ hitsOf event (H i)) (D ∩ hitsOf event (H i))
  have := (μ n).nonneg ((E ∩ hitsOf event (H i)) ∩ (D ∩ hitsOf event (H i)))
  linarith

theorem small_hits {E : Set ℕ} {s : Finset ℕ}
    (h : ∀ a ∈ s, Small event H μ (E ∩ event a)) : Small event H μ (E ∩ hitsOf event s) := by
  induction s using Finset.induction_on with
  | empty => simpa [hitsOf] using (small_empty (event := event) (H := H) (μ := μ))
  | @insert a s _ ih =>
    change Small event H μ (E ∩ ⋃ x ∈ (↑(insert a s) : Set ℕ), event x)
    rw [Finset.coe_insert, Set.biUnion_insert, inter_union_distrib_left]
    exact (h a (Finset.mem_insert_self _ _)).union
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- A non-small event has uniform positive overlap with infinitely many blocks. -/
theorem large_overlap {E : Set ℕ} (h : ¬ Small event H μ E) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m, ∃ i ≥ m, ∀ᶠ n in stages,
      δ ≤ (μ n).mass (E ∩ hitsOf event (H i)) := by
  simp only [Small, not_forall, not_eventually, not_lt] at h
  obtain ⟨δ, hd, he⟩ := h
  refine ⟨δ, hd, fun m => ?_⟩
  obtain ⟨i, hi, hn⟩ := frequently_atTop.mp he m
  exact ⟨i, hi, Ultrafilter.frequently_iff_eventually.mp hn⟩

/-- A recurrent event eventually beats any threshold of the form 1/n
along unboundedly many stages. This permits the sieve estimates to depend
on the size of the current prefix. -/
theorem positive_late {E : Set ℕ} (h : ¬ Small event H μ E) (m : ℕ) :
    ∃ n ≥ m, 1 ≤ (n : ℝ) * (μ n).mass E := by
  obtain ⟨δ, hd, he⟩ := large_overlap h
  obtain ⟨i, _, hi⟩ := he 0
  obtain ⟨t, ht⟩ := exists_nat_gt (1 / δ)
  have hm := (eventually_ge_atTop (max m t)).filter_mono stages_le
  obtain ⟨n, hn, hn'⟩ := (hm.and hi).exists
  have hd' := hn'.trans ((μ n).mono inter_subset_left)
  have ht' : (t : ℝ) ≤ n := by exact_mod_cast (le_of_max_le_right hn : t ≤ n)
  exact ⟨n, le_of_max_le_left hn, ((div_lt_iff₀ hd).mp ht).le.trans
    (mul_le_mul ht' hd' hd.le (Nat.cast_nonneg n))⟩

/-- The increment step. Requiring a single additional shift still allows
arbitrarily late further extensions. -/
theorem extend {E : Set ℕ} (h : ¬ Small event H μ E) (m : ℕ) :
    ∃ i ≥ m, ∃ a ∈ H i, ¬ Small event H μ (E ∩ event a) := by
  by_contra! hbad
  obtain ⟨δ, hd, he⟩ := large_overlap h
  have hh := half_pos hd
  have step (k : ℕ) :
      ∃ U : Set ℕ, Small event H μ U ∧ ∀ᶠ n in stages, (k : ℝ) * (δ/2) ≤ (μ n).mass U := by
    induction k with
    | zero =>
      exact ⟨∅, small_empty, Eventually.of_forall fun n => by simp [(μ n).zero]⟩
    | succ k ih =>
      obtain ⟨U,hu,hk⟩ := ih
      obtain ⟨t,ht⟩ := eventually_atTop.mp (hu (δ/2) hh)
      obtain ⟨i,hi,hp⟩ := he (max m t)
      have hs := small_hits (hbad i (le_of_max_le_left hi))
      refine ⟨U ∪ (E ∩ hitsOf event (H i)), hu.union hs, ?_⟩
      filter_upwards [hk, hp, ht i (le_of_max_le_right hi)] with n hn hn' hn''
      have hl := (μ n).mono (inter_subset_inter_right U
        (inter_subset_right (s := E) (t := hitsOf event (H i))))
      have ha := (μ n).add U (E ∩ hitsOf event (H i))
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / (δ/2))
  obtain ⟨U, _, hu⟩ := step k
  obtain ⟨n, hn⟩ := hu.exists
  exact ((div_lt_iff₀ hh).mp hk).not_ge (hn.trans ((μ n).le_one _))

theorem large_univ {δ : ℝ} (hd : 0 < δ)
    (hit : ∀ i, ∀ n ≥ i, δ ≤ (μ n).mass (hitsOf event (H i))) :
    ¬ Small event H μ univ := by
  intro h
  obtain ⟨i, hi⟩ := (h δ hd).exists
  obtain ⟨n, hn, hn'⟩ := (((eventually_ge_atTop i).filter_mono stages_le).and hi).exists
  rw [univ_inter] at hn'
  exact hn'.not_ge (hit i n hn)

end CoprimeSums
