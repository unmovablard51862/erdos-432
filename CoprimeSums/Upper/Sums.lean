module

public import CoprimeSums.Upper.Groups
public import CoprimeSums.Growth

/-!
# From residue estimates to pairwise coprime sums

The local rectangles may start anywhere. One prime can divide at most
one distinct sum. That sum may have many representations, but fixing
a row fixes the column, so at most one column per row is exceptional.
-/

@[expose] public section

open Finset CoprimeSums.Brun

namespace CoprimeSums.Upper

variable {A B P : Finset ℕ} {s X Y p a b c d m j r D : ℕ}

/-- Pairwise coprimality of the distinct values in a translated rectangle. -/
def Free (s : ℕ) (A B : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ A, ∀ d ∈ B,
    s+a+b ≠ s+c+d → Nat.Coprime (s+a+b) (s+c+d)

theorem Free.restrict {C E : Finset ℕ} (h : Free s A B) (hc : C ⊆ A) (he : E ⊆ B) :
    Free s C E := fun a ha b hb c hc' d hd =>
  h a (hc ha) b (he hb) c (hc hc') d (he hd)

theorem Free.swap (h : Free s A B) : Free s B A := by
  intro b hb a ha d hd c hc
  rw [add_right_comm s b a,add_right_comm s d c]
  exact h a ha b hb c hc d hd

def exceptions (s p a : ℕ) (B : Finset ℕ) := B.filter (fun b => p ∣ s+a+b)

theorem Free.one (h : Free s A B) (ha : a ∈ A) (hp : Nat.Prime p) :
    (exceptions s p a B).card ≤ 1 := by
  rw [card_le_one]
  intro b hb d hd
  obtain ⟨hb',hb''⟩ := mem_filter.mp hb
  obtain ⟨hd',hd''⟩ := mem_filter.mp hd
  by_contra hne
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hb'',hd''⟩)
    (h a ha b hb' a ha d hd' (by omega))

/-- Forbidden residues of b+X for a column b. -/
def residue (s X p a : ℕ) := (X+p - (s+a)%p) % p

def blocked (s X : ℕ) (A : Finset ℕ) (p : ℕ) := A.image (residue s X p)

theorem valid_blocked (s X : ℕ) (A : Finset ℕ) (hp : Nat.Prime p) :
    blocked s X A p ⊆ range p := by
  intro x hx
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (Nat.mod_lt _ hp.pos)

theorem cancels (hp : Nat.Prime p) (s X a : ℕ) :
    residue s X p a + (s+a) ≡ X [MOD p] := by
  have h := (Nat.mod_modEq (X+p-(s+a)%p) p).add (Nat.mod_modEq (s+a) p).symm
  rw [Nat.sub_add_cancel (by have := Nat.mod_lt (s+a) hp.pos; omega)] at h
  exact h.trans (by simp [Nat.ModEq])

theorem residue_eq (hp : Nat.Prime p) :
    residue s X p a = residue s X p c ↔ a ≡ c [MOD p] := by
  constructor
  · intro he
    have h := (cancels hp s X a).trans (cancels hp s X c).symm
    rw [he] at h
    exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl s)
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) h)
  · intro h
    have hh : (s+a)%p = (s+c)%p := h.add_left s
    simp only [residue,hh]

theorem dvd_of_residue (hp : Nat.Prime p) (he : residue s X p a = (b+X)%p) :
    p ∣ s+a+b := by
  have hl : b+X ≡ residue s X p a [MOD p] := by
    rw [he]
    exact (Nat.mod_modEq _ _).symm
  have hh := (hl.add_right (s+a)).trans (cancels hp s X a)
  rw [show b+X+(s+a) = X+(s+a+b) by omega] at hh
  exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel (Nat.ModEq.refl X)
    (by simpa using hh))

theorem Free.sift (h : Free s A B) (X : ℕ) (hp : P ⊆ Nat.primesLE Y) :
    ∃ S ⊆ B, B.card ≤ S.card + Y*A.card ∧
      ∀ b ∈ S, Survives (blocked s X A) P (b+X) := by
  let E := (P ×ˢ A).biUnion (fun z => exceptions s z.1 z.2 B)
  have hc : E.card ≤ Y*A.card := by
    have he : E.card ≤ (P ×ˢ A).card * 1 := by
      apply card_biUnion_le_card_mul
      intro z hz
      obtain ⟨hp',ha⟩ := mem_product.mp hz
      exact h.one ha (Nat.prime_of_mem_primesLE (hp hp'))
    rw [card_product,mul_one] at he
    have hsub : P ⊆ Ioc 0 Y := fun p h' => mem_Ioc.mpr
      ⟨(Nat.prime_of_mem_primesLE (hp h')).pos,(Nat.mem_primesLE.mp (hp h')).1⟩
    exact he.trans (Nat.mul_le_mul_right _ (by simpa using card_le_card hsub))
  refine ⟨B \ E,sdiff_subset,?_,?_⟩
  · have := le_card_sdiff E B
    omega
  · intro b hb p hp' hmem
    obtain ⟨a,ha,he⟩ := mem_image.mp hmem
    obtain ⟨hb,hb'⟩ := mem_sdiff.mp hb
    exact hb' (mem_biUnion.mpr ⟨(p,a),mem_product.mpr ⟨hp',ha⟩,
      mem_filter.mpr ⟨hb,dvd_of_residue (Nat.prime_of_mem_primesLE (hp hp')) he⟩⟩)

/-- Explicit inequality for the product of r tests. The margin in the
modulus bound pays for all 6m averaging steps. -/
theorem Free.bound (h : Free s A B) (hb : ∀ b ∈ B, b ≤ 2^m)
    (ha : A.card ≤ 2^j) (hj : 0 < j) (hr : 2 ≤ r) (hd : 1 ≤ D) (hd' : D ≤ 2^j)
    (hm : 2*j*r + 4*scale m ≤ m)
    (hg : Gain (blocked s (2^m) A) (Nat.primesLE (2^j)) (2^j) r D) :
    B.card * D^r ≤ 2^(m+3) := by
  let H := 2 * ((2^j * 2^j)^r)
  have hh : 0 < H := by unfold H; positivity
  have hk : (6*m)*H ≤ 2^m := by
    have hu : 6*m ≤ 2^(scale m) := by have := scale_cut m; omega
    apply (Nat.mul_le_mul_right _ hu).trans
    unfold H
    rw [← pow_add,← pow_mul,← pow_succ',← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    rw [show (j+j)*r = 2*j*r by ring]
    have := scale_pos m
    omega
  have he : (4*(↑(2^j : ℕ):ℝ)^4)^r ≤ 2^(6*m) := by
    push_cast
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,← pow_add,← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    have hle : r ≤ j*r := Nat.le_mul_of_pos_left _ hj
    rw [show (2+j*4)*r = 2*r+4*(j*r) by ring]
    rw [mul_assoc 2 j r] at hm
    omega
  obtain ⟨S,hS,hc,hs⟩ := h.sift (2^m) (Subset.rfl : Nat.primesLE (2^j) ⊆ _)
  have hcnt := hg.count hd (pow_pos (by decide : 0 < 2) m) (fun b h => hb _ (hS h)) hs hh le_rfl hk he
  have hexc : 2^j * A.card * D^r ≤ 2^m := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) (Nat.pow_le_pow_left hd' r)).trans
    rw [← pow_mul,← pow_add,← pow_add]
    have ht : j*2 ≤ j*r := Nat.mul_le_mul_left _ hr
    rw [mul_assoc 2 j r] at hm
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (Nat.mul_le_mul_right _ hc).trans
  rw [add_mul,pow_add 2 m 3]
  omega

end CoprimeSums.Upper
