module

public import CoprimeSums.Brun.Lower
public import CoprimeSums.NegRes

/-!
# Extending a finite rectangle

The condition concerns different positions. In particular it precludes
repeated sums. Two rows automatically ensure local admissibility of the
columns. To add one more row, avoid the prime divisors of the old entries
and the prime divisors of the nonzero differences between columns.
-/

@[expose] public section

open Finset

namespace CoprimeSums.Uniform

structure Rect (A B : Finset ℕ) : Prop where
  left : ∀ a ∈ A, 0 < a
  right : ∀ b ∈ B, 0 < b
  pair : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ A, ∀ d ∈ B, a ≠ c ∨ b ≠ d →
    Nat.Coprime (a+b) (c+d)

namespace Rect

variable {A B : Finset ℕ} {m X L M : ℕ}

theorem swap (h : Rect A B) : Rect B A := by
  refine ⟨h.right,h.left,?_⟩
  intro b hb a ha d hd c hc hne
  rw [add_comm b,add_comm d]
  exact h.pair a ha b hb c hc d hd hne.symm

theorem restrict (h : Rect A B) {C D : Finset ℕ} (hc : C ⊆ A) (hd : D ⊆ B) : Rect C D :=
  ⟨fun x hx => h.left x (hc hx), fun y hy => h.right y (hd hy),
    fun a ha b hb c hc' d hd' => h.pair a (hc ha) b (hd hb) c (hc hc') d (hd hd')⟩

theorem unique (h : Rect A B) {a b c d : ℕ} (ha : a ∈ A) (hb : b ∈ B)
    (hc : c ∈ A) (hd : d ∈ B) (he : a+b = c+d) : a = c ∧ b = d := by
  by_contra! hne
  have hp := h.pair a ha b hb c hc d hd (or_iff_not_imp_left.mpr fun he' => hne (not_ne_iff.mp he'))
  have := hp.eq_one_of_dvd (dvd_of_eq he)
  have := h.left a ha
  have := h.right b hb
  omega

def forbidden (B : Finset ℕ) (p : ℕ) := B.image (negRes p)

theorem proper (h : Rect A B) (ha : 2 ≤ A.card) {p : ℕ} (hp : Nat.Prime p) :
    (forbidden B p).card < p := by
  by_contra! hn
  have hu : forbidden B p = range p := by
    apply eq_of_subset_of_card_le _ (by rwa [card_range])
    intro x hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.mod_lt _ hp.pos)
  have ex (a : ℕ) : ∃ b ∈ B, p ∣ a+b := by
    have hmem : a % p ∈ forbidden B p := by rw [hu]; exact mem_range.mpr (Nat.mod_lt _ hp.pos)
    obtain ⟨b,hb,he⟩ := mem_image.mp hmem
    exact ⟨b,hb,dvd_of_negRes hp.pos he⟩
  obtain ⟨a,h₁,c,h₂,hne⟩ := one_lt_card.mp ha
  obtain ⟨b,hb,hb'⟩ := ex a
  obtain ⟨d,hd,hd'⟩ := ex c
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hb',hd'⟩)
    (h.pair a h₁ b hb c h₂ d hd (Or.inl hne))

def primes (A B : Finset ℕ) :=
  ((A ×ˢ B).biUnion fun v => (v.1+v.2).primeFactors) ∪
  ((B ×ˢ B).biUnion fun v => (v.1-v.2).primeFactors)

private theorem factors {a : ℕ} (ha : a ≤ 2^L) : a.primeFactors.card ≤ L := by
  by_cases h : a = 0
  · simp [h]
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = ∏ _p ∈ a.primeFactors, 2 := (prod_const _).symm
    _ ≤ ∏ p ∈ a.primeFactors, p := prod_le_prod fun _ hp =>
      (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero h) (Nat.prod_primeFactors_dvd _)
    _ ≤ _ := ha

theorem count (ha : ∀ a ∈ A, a ≤ 2^L) (hb : ∀ b ∈ B, b ≤ 2^L) :
    (primes A B).card ≤ (A.card*B.card + B.card*B.card)*(L+1) := by
  unfold primes
  rw [add_mul,← card_product,← card_product]
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · apply card_biUnion_le_card_mul
    rintro ⟨a,b⟩ hv
    obtain ⟨h₁,h₂⟩ := mem_product.mp hv
    apply factors
    rw [pow_succ]
    exact (Nat.add_le_add (ha a h₁) (hb b h₂)).trans (by omega)
  · apply card_biUnion_le_card_mul
    rintro ⟨b,d⟩ hv
    apply factors
    rw [pow_succ]
    exact (Nat.sub_le b d).trans ((hb b (mem_product.mp hv).1).trans (by omega))

private theorem valid (h : Rect A B) (ha : 2 ≤ A.card) :
    Brun.Valid (forbidden B) (primes A B) B.card := by
  have pr : ∀ p ∈ primes A B, Nat.Prime p := by
    intro p hp
    rcases mem_union.mp hp with hs|hs <;>
      obtain ⟨v,_,hv⟩ := mem_biUnion.mp hs <;> exact Nat.prime_of_mem_primeFactors hv
  refine ⟨pr,?_,fun _ _ => card_image_le,fun p hp => h.proper ha (pr p hp)⟩
  intro p hp x hx
  obtain ⟨b,_,rfl⟩ := mem_image.mp hx
  exact Nat.mod_lt _ (pr p hp).pos

theorem extend_of_survives (h : Rect A B) (hb : B.Nonempty) {x : ℕ} (hx : 0 < x)
    (hs : Brun.Survives (forbidden B) (primes A B) x) :
    x ∉ A ∧ Rect (insert x A) B := by
  have avoid (b : ℕ) (h₁ : b ∈ B) (p : ℕ) (hp : Nat.Prime p) (hh : p ∈ primes A B) :
      ¬ p ∣ x+b := by
    intro hd
    have he := (Nat.mod_modEq x p).add_right b
    exact avoid_negRes hp.pos (Nat.mod_lt x hp.pos)
      (fun h' => hs p hh (mem_image.mpr ⟨b,h₁,h'⟩))
      (Nat.modEq_zero_iff_dvd.mp (he.trans (Nat.modEq_zero_iff_dvd.mpr hd)))
  have old (b : ℕ) (h₁ : b ∈ B) (c : ℕ) (hc : c ∈ A) (d : ℕ) (hd : d ∈ B) :
      Nat.Coprime (x+b) (c+d) := by
    apply Nat.coprime_of_dvd
    intro p hp hnew hold
    refine avoid b h₁ p hp (mem_union.mpr (Or.inl (mem_biUnion.mpr
      ⟨(c,d), mem_product.mpr ⟨hc,hd⟩, Nat.mem_primeFactors.mpr ⟨hp,hold,?_⟩⟩))) hnew
    exact (Nat.add_pos_left (h.left c hc) d).ne'
  have fresh (b : ℕ) (h₁ : b ∈ B) (d : ℕ) (h₂ : d ∈ B) (hlt : d < b) :
      Nat.Coprime (x+b) (x+d) := by
    apply Nat.coprime_of_dvd
    intro p hp hpb hpd
    have hdiv : p ∣ b-d := by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub hpb hpd
    exact avoid b h₁ p hp (mem_union.mpr (Or.inr (mem_biUnion.mpr
      ⟨(b,d),mem_product.mpr ⟨h₁,h₂⟩,
        Nat.mem_primeFactors.mpr ⟨hp,hdiv,(Nat.sub_pos_of_lt hlt).ne'⟩⟩))) hpb
  constructor
  · intro hmem
    obtain ⟨b,h₁⟩ := hb
    have := (Nat.coprime_self _).mp (old b h₁ x hmem b h₁)
    have := h.right b h₁
    omega
  refine ⟨by simpa only [forall_mem_insert] using And.intro hx h.left,h.right,?_⟩
  intro a ha b h₁ c hc d h₂ hne
  rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hc with he|hc
  · subst c
    rcases lt_or_gt_of_ne (hne.resolve_left (not_not.mpr rfl)) with hlt|hlt
    · exact (fresh d h₂ b h₁ hlt).symm
    · exact fresh b h₁ d h₂ hlt
  · exact old b h₁ c hc d h₂
  · subst c
    exact (old d h₂ a ha b h₁).symm
  · exact h.pair a ha b h₁ c hc d h₂ hne

/-- Extend either side, using transposition for the second side. -/
theorem extend (h : Rect A B) (ha : 2 ≤ A.card) (hb : B.Nonempty)
    (hm : 2 ≤ M) (hc : (primes A B).card ≤ M)
    (hx : M ^ Brun.exponent B.card ≤ X) (hpos : 0 < m) :
    ∃ x, m ≤ x ∧ x < m+X ∧ x ∉ A ∧ Rect (insert x A) B := by
  obtain ⟨x,hx',hs⟩ := Brun.avoid (h.valid ha) hm hc hx m
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hx'
  exact ⟨x,h₁,h₂,h.extend_of_survives hb (hpos.trans_le h₁) hs⟩

end Rect

end CoprimeSums.Uniform
