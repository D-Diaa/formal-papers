module

public import PaperLib.Combinatorics.StructuralDecomposition.SudokuStackStructure
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Fintype.Perm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Stabilizer Subgroup `Stab(0)` and Triple Action Infrastructure

This module develops finite-group orbit-stabilizer lemmas, triple actions `Matrix.actTriple` and
`Matrix.sortTriple`, proves `|Matrix.Stab0| = 1296` with its exact $6 \times 6 \times 6 \times 6$
factorization, and verifies kernel-native action tables for `Matrix.Stab0`.

## Main declarations

* `Matrix.card_orbit_mul_card_stab`, `Matrix.sum_orbit_of_invariant`,
  `Matrix.card_domain_eq_card_ker_mul_card_range`
* `Matrix.actTriple`, `Matrix.s3Perm`, `Matrix.permTripleIdx`, `Matrix.sortTriple`
* `Matrix.Stab0`, `Matrix.card_stab0`, `Matrix.stab0OfIdx`, `Matrix.stab0OfIdx_bijective`,
  `Matrix.actStab0Fast`, `Matrix.actStab0Fast_eq`
-/

@[expose] public section

namespace Matrix

section GroupOrbitLemmas

/-- Finite-group Orbit-Stabilizer theorem for a left action `act : G → α → α`. -/
theorem card_orbit_mul_card_stab {G α : Type*} [Group G] [Fintype G] [DecidableEq α]
    (act : G → α → α) (hone : ∀ x, act 1 x = x)
    (hmul : ∀ g₁ g₂ x, act (g₁ * g₂) x = act g₁ (act g₂ x)) (x : α) :
    (Finset.univ.image fun g : G ↦ act g x).card *
      (Finset.univ.filter fun g : G ↦ act g x = x).card = Fintype.card G := by
  let orb : Finset α := Finset.univ.image fun g : G ↦ act g x
  let stab : Finset G := Finset.univ.filter fun g : G ↦ act g x = x
  have hfib : ∀ y ∈ orb, (Finset.univ.filter fun g : G ↦ act g x = y).card = stab.card := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨g₀, _, rfl⟩
    refine Finset.card_bij (fun g _ ↦ g₀⁻¹ * g) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, stab] at hg ⊢
      rw [hmul, hg, ← hmul, inv_mul_cancel, hone]
    · intro g₁ _ g₂ _ h
      exact mul_left_cancel h
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, stab] at hh
      refine ⟨g₀ * h, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hmul, hh]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun g : G ↦ act g x)
    (s := Finset.univ) (t := orb) (fun g _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ g))
  rw [Finset.card_univ] at hsum
  rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

/-- Summing a `G`-invariant function over a `G`-orbit multiplies the representative value by the
orbit cardinality. -/
theorem sum_orbit_of_invariant {G α : Type*} [Fintype G] [DecidableEq α]
    (act : G → α → α) (F : α → ℕ) (hinv : ∀ g y, F (act g y) = F y) (x : α) :
    (∑ y ∈ Finset.univ.image fun g : G ↦ act g x, F y) =
      (Finset.univ.image fun g : G ↦ act g x).card * F x := by
  have hconst : ∀ y ∈ Finset.univ.image (fun g : G ↦ act g x), F y = F x := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨g, _, rfl⟩
    exact hinv g x
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]

/-- Cardinality of a finite group equals kernel cardinality times codomain cardinality for any
surjective homomorphism. -/
theorem card_domain_eq_card_ker_mul_card_range {G H : Type*} [Group G] [Fintype G]
    [Group H] [Fintype H] [DecidableEq H] (φ : G →* H) (hsurj : Function.Surjective φ) :
    Fintype.card G = (Finset.univ.filter fun g : G ↦ φ g = 1).card * Fintype.card H := by
  have hfib : ∀ y : H, (Finset.univ.filter fun g : G ↦ φ g = y).card =
      (Finset.univ.filter fun g : G ↦ φ g = 1).card := by
    intro y
    obtain ⟨g₀, rfl⟩ := hsurj y
    refine Finset.card_bij (fun g _ ↦ g₀⁻¹ * g) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [map_mul, map_inv, hg, inv_mul_cancel]
    · intro g₁ _ g₂ _ h
      exact mul_left_cancel h
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
      refine ⟨g₀ * h, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [map_mul, hh, mul_one]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := φ) (s := Finset.univ)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ] at hsum
  rw [hsum, Finset.sum_congr rfl fun y _ ↦ hfib y, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_comm]

/-- Soundness helper for a 6-element family of 280-entry 9-bit action tables with identity at 0. -/
theorem app_of_tbl6 (code : Fin 6 → ℕ) (t1 t2 t3 t4 t5 : ℕ)
    (hv : validPerm9Code (code 0) = true)
    (h0 : ∀ x : Fin 9, nib (code 0) x.val = x.val)
    (hok : checkPow2 (fun p ↦ if Nat.ble 280 p then true else
      Nat.beq (get9 t1 p) (actPartFast (code 1) p) &&
      Nat.beq (get9 t2 p) (actPartFast (code 2) p) &&
      Nat.beq (get9 t3 p) (actPartFast (code 3) p) &&
      Nat.beq (get9 t4 p) (actPartFast (code 4) p) &&
      Nat.beq (get9 t5 p) (actPartFast (code 5) p)) 9 0 = true)
    (i : Fin 6) (p : Fin 280) :
    (match i with
      | ⟨0, _⟩ => p.val | ⟨1, _⟩ => get9 t1 p.val | ⟨2, _⟩ => get9 t2 p.val
      | ⟨3, _⟩ => get9 t3 p.val | ⟨4, _⟩ => get9 t4 p.val | ⟨5, _⟩ => get9 t5 p.val) =
    actPartFast (code i) p.val := by
  have hp := forall_of_checkPow2 hok p.val (Nat.zero_le _)
    (Nat.lt_of_lt_of_le p.isLt (by decide))
  have hble : Nat.ble 280 p.val = false := by
    simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
  simp only [hble, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.beq_eq] at hp
  fin_cases i
  · have h1 : perm9OfCode (code 0) = 1 := by
      apply Equiv.ext; intro x
      apply (perm9OfCode (code 0)).symm.injective
      apply Fin.ext; rw [Equiv.symm_apply_apply]
      exact ((perm9OfCode_symm_val hv x).trans (h0 x)).symm
    have hid : (actPart (perm9OfCode (code 0)) p).val = p.val := by rw [h1, actPart_one]
    change p.val = actPartFast (code 0) p.val
    rw [← actPart_perm9OfCode_val hv p]
    exact hid.symm
  · exact hp.1.1.1.1
  · exact hp.1.1.1.2
  · exact hp.1.1.2
  · exact hp.1.2
  · exact hp.2

end GroupOrbitLemmas

section TripleActions

/-- Componentwise $S_9$ action on triples of canonical 3-partitions. -/
def actTriple (g : Equiv.Perm (Fin 9)) (s : Fin 280 × Fin 280 × Fin 280) :
    Fin 280 × Fin 280 × Fin 280 :=
  (actPart g s.1, actPart g s.2.1, actPart g s.2.2)

/-- Unfolding lemma for `Matrix.actTriple`. -/
lemma actTriple_def (g : Equiv.Perm (Fin 9)) (s : Fin 280 × Fin 280 × Fin 280) :
    actTriple g s = (actPart g s.1, actPart g s.2.1, actPart g s.2.2) :=
  rfl

/-- Identity law for `Matrix.actTriple`. -/
@[simp]
lemma actTriple_one (s : Fin 280 × Fin 280 × Fin 280) : actTriple 1 s = s := by
  simp [actTriple]

/-- Composition law for `Matrix.actTriple`. -/
@[simp]
lemma actTriple_mul (g₁ g₂ : Equiv.Perm (Fin 9)) (s : Fin 280 × Fin 280 × Fin 280) :
    actTriple (g₁ * g₂) s = actTriple g₁ (actTriple g₂ s) := by
  simp [actTriple, actPart_mul]

/-- `Matrix.actTriple` commutes with `Matrix.permTriple`. -/
lemma actTriple_permTriple (g : Equiv.Perm (Fin 9)) (π : Equiv.Perm (Fin 3))
    (s : Fin 280 × Fin 280 × Fin 280) :
    actTriple g (permTriple π s) = permTriple π (actTriple g s) := by
  dsimp only [actTriple]
  rw [permTriple_def, permTriple_def]
  dsimp only
  generalize actPart g = F
  have h : ∀ i : Fin 3,
      F (match i with | 0 => s.1 | 1 => s.2.1 | 2 => s.2.2) =
        (match i with | 0 => F s.1 | 1 => F s.2.1 | 2 => F s.2.2) := by
    intro i; fin_cases i <;> rfl
  exact Prod.ext (h (π.symm 0)) (Prod.ext (h (π.symm 1)) (h (π.symm 2)))

/-- `Matrix.innerSum` is invariant under `Matrix.actTriple`. -/
lemma innerSum_actTriple (g : Equiv.Perm (Fin 9)) (s₀ s₁ : Fin 280 × Fin 280 × Fin 280) :
    innerSum (actTriple g s₀) (actTriple g s₁) = innerSum s₀ s₁ :=
  innerSum_actPart g s₀ s₁

/-- Explicit enumeration of the 6 elements of `Equiv.Perm (Fin 3)` matching lexicographic order. -/
def s3Perm : Fin 6 → Equiv.Perm (Fin 3)
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => Equiv.swap 1 2
  | ⟨2, _⟩ => Equiv.swap 0 1
  | ⟨3, _⟩ => Equiv.swap 0 1 * Equiv.swap 1 2
  | ⟨4, _⟩ => Equiv.swap 1 2 * Equiv.swap 0 1
  | ⟨5, _⟩ => Equiv.swap 0 2

/-- `Matrix.s3Perm` is bijective onto `Equiv.Perm (Fin 3)`. -/
lemma s3Perm_bijective : Function.Bijective s3Perm := by
  refine (Fintype.bijective_iff_injective_and_card s3Perm).mpr ⟨?_, ?_⟩
  · intro i j h; revert i j h; decide
  · rw [Fintype.card_fin, Fintype.card_perm, Fintype.card_fin]; rfl

/-- Explicit coordinate permutation matching `Matrix.permTriple (Matrix.s3Perm i)`. -/
def permTripleIdx (i : Fin 6) (s : Fin 280 × Fin 280 × Fin 280) :
    Fin 280 × Fin 280 × Fin 280 :=
  match i with
  | ⟨0, _⟩ => (s.1, s.2.1, s.2.2)
  | ⟨1, _⟩ => (s.1, s.2.2, s.2.1)
  | ⟨2, _⟩ => (s.2.1, s.1, s.2.2)
  | ⟨3, _⟩ => (s.2.2, s.1, s.2.1)
  | ⟨4, _⟩ => (s.2.1, s.2.2, s.1)
  | ⟨5, _⟩ => (s.2.2, s.2.1, s.1)

/-- Coordinate evaluation of `Matrix.permTripleIdx` at index `0`. -/
@[simp]
lemma permTripleIdx_0 (s : Fin 280 × Fin 280 × Fin 280) :
    permTripleIdx 0 s = (s.1, s.2.1, s.2.2) := rfl

/-- Coordinate evaluation of `Matrix.permTripleIdx` at index `1`. -/
@[simp]
lemma permTripleIdx_1 (s : Fin 280 × Fin 280 × Fin 280) :
    permTripleIdx 1 s = (s.1, s.2.2, s.2.1) := rfl

/-- Coordinate evaluation of `Matrix.permTripleIdx` at index `2`. -/
@[simp]
lemma permTripleIdx_2 (s : Fin 280 × Fin 280 × Fin 280) :
    permTripleIdx 2 s = (s.2.1, s.1, s.2.2) := rfl

/-- Coordinate evaluation of `Matrix.permTripleIdx` at index `3`. -/
@[simp]
lemma permTripleIdx_3 (s : Fin 280 × Fin 280 × Fin 280) :
    permTripleIdx 3 s = (s.2.2, s.1, s.2.1) := rfl

/-- Coordinate evaluation of `Matrix.permTripleIdx` at index `4`. -/
@[simp]
lemma permTripleIdx_4 (s : Fin 280 × Fin 280 × Fin 280) :
    permTripleIdx 4 s = (s.2.1, s.2.2, s.1) := rfl

/-- Coordinate evaluation of `Matrix.permTripleIdx` at index `5`. -/
@[simp]
lemma permTripleIdx_5 (s : Fin 280 × Fin 280 × Fin 280) :
    permTripleIdx 5 s = (s.2.2, s.2.1, s.1) := rfl

/-- `Matrix.permTriple (Matrix.s3Perm i) s` equals `Matrix.permTripleIdx i s`. -/
lemma permTriple_s3Perm (i : Fin 6) (s : Fin 280 × Fin 280 × Fin 280) :
    permTriple (s3Perm i) s = permTripleIdx i s := by
  have hc : (s3Perm 0).symm 0 = 0 ∧ (s3Perm 0).symm 1 = 1 ∧ (s3Perm 0).symm 2 = 2 ∧
      (s3Perm 1).symm 0 = 0 ∧ (s3Perm 1).symm 1 = 2 ∧ (s3Perm 1).symm 2 = 1 ∧
      (s3Perm 2).symm 0 = 1 ∧ (s3Perm 2).symm 1 = 0 ∧ (s3Perm 2).symm 2 = 2 ∧
      (s3Perm 3).symm 0 = 2 ∧ (s3Perm 3).symm 1 = 0 ∧ (s3Perm 3).symm 2 = 1 ∧
      (s3Perm 4).symm 0 = 1 ∧ (s3Perm 4).symm 1 = 2 ∧ (s3Perm 4).symm 2 = 0 ∧
      (s3Perm 5).symm 0 = 2 ∧ (s3Perm 5).symm 1 = 1 ∧ (s3Perm 5).symm 2 = 0 := by decide
  fin_cases i
  · change permTriple (s3Perm 0) s = permTripleIdx 0 s
    simp only [permTriple_def, permTripleIdx, hc]
  · change permTriple (s3Perm 1) s = permTripleIdx 1 s
    simp only [permTriple_def, permTripleIdx, hc]
  · change permTriple (s3Perm 2) s = permTripleIdx 2 s
    simp only [permTriple_def, permTripleIdx, hc]
  · change permTriple (s3Perm 3) s = permTripleIdx 3 s
    simp only [permTriple_def, permTripleIdx, hc]
  · change permTriple (s3Perm 4) s = permTripleIdx 4 s
    simp only [permTriple_def, permTripleIdx, hc]
  · change permTriple (s3Perm 5) s = permTripleIdx 5 s
    simp only [permTriple_def, permTripleIdx, hc]

/-- Kernel-native 3-element sorting network on `ℕ`. -/
def sortTripleNat (a b c : ℕ) : ℕ × ℕ × ℕ :=
  let (a1, b1) := if Nat.ble a b then (a, b) else (b, a)
  let (b2, c2) := if Nat.ble b1 c then (b1, c) else (c, b1)
  let (a3, b3) := if Nat.ble a1 b2 then (a1, b2) else (b2, a1)
  (a3, b3, c2)

/-- Sort a triple in `Fin 280 × Fin 280 × Fin 280` into ascending order. -/
def sortTriple (s : Fin 280 × Fin 280 × Fin 280) : Fin 280 × Fin 280 × Fin 280 :=
  let (a1, b1) := if s.1 ≤ s.2.1 then (s.1, s.2.1) else (s.2.1, s.1)
  let (b2, c2) := if b1 ≤ s.2.2 then (b1, s.2.2) else (s.2.2, b1)
  let (a3, b3) := if a1 ≤ b2 then (a1, b2) else (b2, a1)
  (a3, b3, c2)

/-- `Matrix.sortTriple` agrees coordinatewise with `Matrix.sortTripleNat`. -/
lemma sortTriple_val (s : Fin 280 × Fin 280 × Fin 280) :
    ((sortTriple s).1.val, (sortTriple s).2.1.val, (sortTriple s).2.2.val) =
      sortTripleNat s.1.val s.2.1.val s.2.2.val := by
  rcases s with ⟨a, b, c⟩
  unfold sortTriple sortTripleNat
  simp only [Nat.ble_eq, Fin.le_def]
  split_ifs <;> rfl

private lemma sortTriple_case_abc {a b c : Fin 280} (h1 : a ≤ b) (h2 : b ≤ c) :
    sortTriple (a, b, c) = (a, b, c) := by
  simp only [sortTriple, h1, h2, ↓reduceIte]

private lemma sortTriple_case_acb {a b c : Fin 280} (h1 : a ≤ c) (h2 : c ≤ b) :
    sortTriple (a, b, c) = (a, c, b) := by
  have h3 : a ≤ b := le_trans h1 h2
  by_cases hbc : b ≤ c
  · have heq : b = c := le_antisymm hbc h2; subst heq; exact sortTriple_case_abc h1 (le_refl _)
  · simp only [sortTriple, h3, hbc, h1, ↓reduceIte]

private lemma sortTriple_case_bac {a b c : Fin 280} (h1 : b ≤ a) (h2 : a ≤ c) :
    sortTriple (a, b, c) = (b, a, c) := by
  by_cases hab : a ≤ b
  · have heq : a = b := le_antisymm hab h1; subst heq; exact sortTriple_case_abc (le_refl _) h2
  · simp only [sortTriple, hab, h2, h1, ↓reduceIte]

private lemma sortTriple_case_bca {a b c : Fin 280} (h1 : b ≤ c) (h2 : c ≤ a) :
    sortTriple (a, b, c) = (b, c, a) := by
  by_cases hab : a ≤ b
  · have heq1 : a = b := le_antisymm hab (le_trans h1 h2)
    have heq2 : b = c := le_antisymm h1 (heq1 ▸ h2)
    subst heq1; subst heq2; exact sortTriple_case_abc (le_refl _) (le_refl _)
  · by_cases hac : a ≤ c
    · have heq : a = c := le_antisymm hac h2
      subst heq; exact sortTriple_case_bac h1 (le_refl _)
    · simp only [sortTriple, hab, hac, h1, ↓reduceIte]

private lemma sortTriple_case_cab {a b c : Fin 280} (h1 : c ≤ a) (h2 : a ≤ b) :
    sortTriple (a, b, c) = (c, a, b) := by
  by_cases hbc : b ≤ c
  · have heq1 : b = c := le_antisymm hbc (le_trans h1 h2)
    have heq2 : a = b := le_antisymm h2 (heq1 ▸ h1)
    subst heq1; subst heq2; exact sortTriple_case_abc (le_refl _) (le_refl _)
  · by_cases hac : a ≤ c
    · have heq : a = c := le_antisymm hac h1
      subst heq; exact sortTriple_case_acb (le_refl _) h2
    · simp only [sortTriple, h2, hbc, hac, ↓reduceIte]

private lemma sortTriple_case_cba {a b c : Fin 280} (h1 : c ≤ b) (h2 : b ≤ a) :
    sortTriple (a, b, c) = (c, b, a) := by
  by_cases hab : a ≤ b
  · have heq : a = b := le_antisymm hab h2
    subst heq; exact sortTriple_case_cab h1 (le_refl _)
  · by_cases hac : a ≤ c
    · have heq1 : a = c := le_antisymm hac (le_trans h1 h2)
      have heq2 : b = a := le_antisymm h2 (heq1 ▸ h1)
      subst heq1; subst heq2; exact sortTriple_case_abc (le_refl _) (le_refl _)
    · by_cases hbc : b ≤ c
      · have heq : b = c := le_antisymm hbc h1
        subst heq; exact sortTriple_case_bca (le_refl _) h2
      · simp only [sortTriple, hab, hac, hbc, ↓reduceIte]

/-- `Matrix.sortTriple s` is always a coordinate permutation of `s`. -/
lemma sortTriple_eq_permTriple (s : Fin 280 × Fin 280 × Fin 280) :
    ∃ π : Equiv.Perm (Fin 3), sortTriple s = permTriple π s := by
  rcases s with ⟨a, b, c⟩
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact ⟨s3Perm 0, by rw [permTriple_s3Perm]; exact sortTriple_case_abc hab hbc⟩
    · rcases le_total a c with hac | hca
      · exact ⟨s3Perm 1, by rw [permTriple_s3Perm]; exact sortTriple_case_acb hac hcb⟩
      · exact ⟨s3Perm 3, by rw [permTriple_s3Perm]; exact sortTriple_case_cab hca hab⟩
  · rcases le_total a c with hac | hca
    · exact ⟨s3Perm 2, by rw [permTriple_s3Perm]; exact sortTriple_case_bac hba hac⟩
    · rcases le_total b c with hbc | hcb
      · exact ⟨s3Perm 4, by rw [permTriple_s3Perm]; exact sortTriple_case_bca hbc hca⟩
      · exact ⟨s3Perm 5, by rw [permTriple_s3Perm]; exact sortTriple_case_cba hcb hba⟩

/-- `Matrix.sortTriple` is invariant under permuting coordinates. -/
lemma sortTriple_permTriple (π : Equiv.Perm (Fin 3)) (s : Fin 280 × Fin 280 × Fin 280) :
    sortTriple (permTriple π s) = sortTriple s := by
  obtain ⟨i, rfl⟩ := s3Perm_bijective.2 π
  rw [permTriple_s3Perm]
  rcases s with ⟨a, b, c⟩
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · rw [sortTriple_case_abc hab hbc]
      fin_cases i <;> dsimp only [permTripleIdx]
      · exact sortTriple_case_abc hab hbc
      · exact sortTriple_case_acb hab hbc
      · exact sortTriple_case_bac hab hbc
      · exact sortTriple_case_bca hab hbc
      · exact sortTriple_case_cab hab hbc
      · exact sortTriple_case_cba hab hbc
    · rcases le_total a c with hac | hca
      · rw [sortTriple_case_acb hac hcb]
        fin_cases i <;> dsimp only [permTripleIdx]
        · exact sortTriple_case_acb hac hcb
        · exact sortTriple_case_abc hac hcb
        · exact sortTriple_case_bca hac hcb
        · exact sortTriple_case_bac hac hcb
        · exact sortTriple_case_cba hac hcb
        · exact sortTriple_case_cab hac hcb
      · rw [sortTriple_case_cab hca hab]
        fin_cases i <;> dsimp only [permTripleIdx]
        · exact sortTriple_case_cab hca hab
        · exact sortTriple_case_bac hca hab
        · exact sortTriple_case_cba hca hab
        · exact sortTriple_case_abc hca hab
        · exact sortTriple_case_bca hca hab
        · exact sortTriple_case_acb hca hab
  · rcases le_total a c with hac | hca
    · rw [sortTriple_case_bac hba hac]
      fin_cases i <;> dsimp only [permTripleIdx]
      · exact sortTriple_case_bac hba hac
      · exact sortTriple_case_cab hba hac
      · exact sortTriple_case_abc hba hac
      · exact sortTriple_case_cba hba hac
      · exact sortTriple_case_acb hba hac
      · exact sortTriple_case_bca hba hac
    · rcases le_total b c with hbc | hcb
      · rw [sortTriple_case_bca hbc hca]
        fin_cases i <;> dsimp only [permTripleIdx]
        · exact sortTriple_case_bca hbc hca
        · exact sortTriple_case_cba hbc hca
        · exact sortTriple_case_acb hbc hca
        · exact sortTriple_case_cab hbc hca
        · exact sortTriple_case_abc hbc hca
        · exact sortTriple_case_bac hbc hca
      · rw [sortTriple_case_cba hcb hba]
        fin_cases i <;> dsimp only [permTripleIdx]
        · exact sortTriple_case_cba hcb hba
        · exact sortTriple_case_bca hcb hba
        · exact sortTriple_case_cab hcb hba
        · exact sortTriple_case_acb hcb hba
        · exact sortTriple_case_bac hcb hba
        · exact sortTriple_case_abc hcb hba

/-- `Matrix.sortTriple` fixes strictly increasing triples. -/
lemma sortTriple_of_lt {s : Fin 280 × Fin 280 × Fin 280}
    (h1 : s.1 < s.2.1) (h2 : s.2.1 < s.2.2) : sortTriple s = s := by
  rcases s with ⟨a, b, c⟩
  dsimp only [sortTriple] at *
  have h1' : a ≤ b := le_of_lt h1
  have h2' : b ≤ c := le_of_lt h2
  simp [h1', h2']

/-- `Matrix.sortTriple` composed with `Matrix.actTriple` obeys the left-action law. -/
lemma sortTriple_actTriple_mul (g₁ g₂ : Equiv.Perm (Fin 9)) (s : Fin 280 × Fin 280 × Fin 280) :
    sortTriple (actTriple (g₁ * g₂) s) =
      sortTriple (actTriple g₁ (sortTriple (actTriple g₂ s))) := by
  obtain ⟨π, hπ⟩ := sortTriple_eq_permTriple (actTriple g₂ s)
  rw [hπ, actTriple_permTriple, sortTriple_permTriple, ← actTriple_mul]

/-- `Matrix.innerSum (0, 0, 0)` is invariant under `Matrix.sortTriple`. -/
lemma innerSum_zero_sortTriple (s : Fin 280 × Fin 280 × Fin 280) :
    innerSum (0, 0, 0) (sortTriple s) = innerSum (0, 0, 0) s := by
  obtain ⟨π, hπ⟩ := sortTriple_eq_permTriple s
  have h0 : permTriple π (0, 0, 0) = (0, 0, 0) := by
    obtain ⟨i, rfl⟩ := s3Perm_bijective.2 π
    rw [permTriple_s3Perm]
    fin_cases i <;> rfl
  conv_lhs => rw [hπ, ← h0]
  exact innerSum_permTriple π (0, 0, 0) s

end TripleActions

section Stab0Group

/-- The stabilizer subgroup `Stab(0) ⊆ S_9` of canonical partition `0`. -/
def Stab0 : Subgroup (Equiv.Perm (Fin 9)) where
  carrier := {g | actPart g 0 = 0}
  one_mem' := actPart_one 0
  mul_mem' {a b} ha hb := by change actPart (a * b) 0 = 0; rw [actPart_mul, hb, ha]
  inv_mem' {a} ha := by
    change actPart a⁻¹ 0 = 0
    have h := congrArg (actPart a⁻¹) ha
    rw [← actPart_mul, inv_mul_cancel, actPart_one] at h
    exact h.symm

/-- `Fintype` instance for `Matrix.Stab0`. -/
noncomputable instance : Fintype Stab0 :=
  @Subtype.fintype _ _ (fun g ↦ inferInstanceAs (Decidable (actPart g 0 = 0))) inferInstance

/-- Membership criterion for `Matrix.Stab0`. -/
@[simp]
lemma mem_stab0_iff {g : Equiv.Perm (Fin 9)} : g ∈ Stab0 ↔ actPart g 0 = 0 := Iff.rfl

private abbrev e33 : Fin 3 × Fin 3 ≃ Fin 9 := finProdFinEquiv

private def blockPairPerm (σ : Equiv.Perm (Fin 3)) (τ : Fin 3 → Equiv.Perm (Fin 3)) :
    Equiv.Perm (Fin 3 × Fin 3) where
  toFun p := (σ p.1, τ p.1 p.2)
  invFun q := (σ.symm q.1, (τ (σ.symm q.1)).symm q.2)
  left_inv p := by simp
  right_inv q := by simp

private def blockPerm (σ : Equiv.Perm (Fin 3)) (τ : Fin 3 → Equiv.Perm (Fin 3)) :
    Equiv.Perm (Fin 9) :=
  (e33.symm.trans (blockPairPerm σ τ)).trans e33

private lemma partOfIdx_zero_finProd (p : Fin 3 × Fin 3) :
    partOfIdx 0 (e33 p) = p.1 := by
  revert p; decide

private lemma partOfIdx_zero_eq_fst (x : Fin 9) :
    partOfIdx 0 x = (e33.symm x).1 := by
  have h := partOfIdx_zero_finProd (e33.symm x)
  simpa using h

private lemma blockPerm_mem_stab0 (σ : Equiv.Perm (Fin 3)) (τ : Fin 3 → Equiv.Perm (Fin 3)) :
    blockPerm σ τ ∈ Stab0 := by
  rw [mem_stab0_iff, actPart_def]
  have hcomp : partOfIdx 0 ∘ (blockPerm σ τ).symm = σ.symm ∘ partOfIdx 0 := by
    funext x
    simp only [Function.comp_apply, blockPerm, Equiv.symm_trans_apply, Equiv.symm_symm,
      blockPairPerm, Equiv.coe_fn_symm_mk, partOfIdx_zero_eq_fst, Equiv.symm_apply_apply]
  rw [hcomp, canonize3_comp_perm σ.symm (isCanonPart3_partOfIdx 0).1]
  have h1 := actPart_one (0 : Fin 280)
  rw [actPart_def] at h1
  exact h1

/-- Exact cardinality `|Stab(0)| = 1296`. -/
theorem card_stab0 : Fintype.card Stab0 = 1296 := by
  let φ : Equiv.Perm (Fin 3) × (Fin 3 → Equiv.Perm (Fin 3)) → Stab0 :=
    fun p ↦ ⟨blockPerm p.1 p.2, blockPerm_mem_stab0 p.1 p.2⟩
  have hinj : Function.Injective φ := by
    rintro ⟨σ₁, τ₁⟩ ⟨σ₂, τ₂⟩ h
    have hperm : blockPairPerm σ₁ τ₁ = blockPairPerm σ₂ τ₂ := by
      have hg : blockPerm σ₁ τ₁ = blockPerm σ₂ τ₂ := congrArg Subtype.val h
      apply Equiv.ext; intro p
      refine Prod.ext ?_ ?_
      · have hp := congrArg (fun e : Equiv.Perm (Fin 9) ↦ (e33.symm (e (e33 p))).1) hg
        simpa [blockPerm] using hp
      · have hp := congrArg (fun e : Equiv.Perm (Fin 9) ↦ (e33.symm (e (e33 p))).2) hg
        simpa [blockPerm] using hp
    have hσ : σ₁ = σ₂ := by
      apply Equiv.ext; intro b
      have := congrArg (fun e : Equiv.Perm (Fin 3 × Fin 3) ↦ (e (b, 0)).1) hperm
      simpa [blockPairPerm] using this
    subst hσ
    have hτ : τ₁ = τ₂ := by
      funext b; apply Equiv.ext; intro i
      have := congrArg (fun e : Equiv.Perm (Fin 3 × Fin 3) ↦ (e (b, i)).2) hperm
      simpa [blockPairPerm] using this
    exact Prod.ext rfl hτ
  have hsurj : Function.Surjective φ := by
    rintro ⟨g, hg⟩
    obtain ⟨ρ, hρ⟩ := partOfIdx_actPart_exists g 0
    rw [mem_stab0_iff.mp hg] at hρ
    let h : Equiv.Perm (Fin 3 × Fin 3) := (e33.trans g).trans e33.symm
    have hfst : ∀ p : Fin 3 × Fin 3, (h p).1 = ρ p.1 := by
      intro p
      have h1 := congrFun hρ (g (e33 p))
      simp only [Function.comp_apply, Equiv.symm_apply_apply, partOfIdx_zero_finProd] at h1
      change (e33.symm (g (e33 p))).1 = ρ p.1
      rw [← partOfIdx_zero_eq_fst]
      exact h1
    have hbij : ∀ b : Fin 3, Function.Bijective (fun i : Fin 3 ↦ (h (b, i)).2) := by
      intro b
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i₁ i₂ hi ↦ ?_, rfl⟩
      have hpair : h (b, i₁) = h (b, i₂) := Prod.ext (by rw [hfst, hfst]) hi
      exact congrArg Prod.snd (h.injective hpair)
    let τ : Fin 3 → Equiv.Perm (Fin 3) := fun b ↦ Equiv.ofBijective _ (hbij b)
    refine ⟨(ρ, τ), Subtype.ext ?_⟩
    apply Equiv.ext; intro x
    have hp : blockPairPerm ρ τ (e33.symm x) = h (e33.symm x) :=
      Prod.ext (hfst _).symm rfl
    change e33 (blockPairPerm ρ τ (e33.symm x)) = g x
    rw [hp]
    simp [h]
  rw [← Fintype.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩),
    Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]
  rfl


/-- 36-bit inverse permutation codes for the 6 block-permuting factors of `Matrix.Stab0`. -/
def facACode : Fin 6 → ℕ
  | ⟨0, _⟩ => 36344967696
  | ⟨1, _⟩ => 22607782416
  | ⟨2, _⟩ => 36341613891
  | ⟨3, _⟩ => 22601074806
  | ⟨4, _⟩ => 8867243331
  | ⟨5, _⟩ => 8863889526

/-- 36-bit inverse permutation codes for the 6 block-0 factors of `Matrix.Stab0`. -/
def facBCode : Fin 6 → ℕ
  | ⟨0, _⟩ => 36344967696
  | ⟨1, _⟩ => 36344967456
  | ⟨2, _⟩ => 36344967681
  | ⟨3, _⟩ => 36344967426
  | ⟨4, _⟩ => 36344967201
  | ⟨5, _⟩ => 36344967186

/-- 36-bit inverse permutation codes for the 6 block-1 factors of `Matrix.Stab0`. -/
def facCCode : Fin 6 → ℕ
  | ⟨0, _⟩ => 36344967696
  | ⟨1, _⟩ => 36343984656
  | ⟨2, _⟩ => 36344906256
  | ⟨3, _⟩ => 36343861776
  | ⟨4, _⟩ => 36342940176
  | ⟨5, _⟩ => 36342878736

/-- 36-bit inverse permutation codes for the 6 block-2 factors of `Matrix.Stab0`. -/
def facDCode : Fin 6 → ℕ
  | ⟨0, _⟩ => 36344967696
  | ⟨1, _⟩ => 32318435856
  | ⟨2, _⟩ => 36093309456
  | ⟨3, _⟩ => 31815119376
  | ⟨4, _⟩ => 28040245776
  | ⟨5, _⟩ => 27788587536


/-- Validity and `0`-fixing property of `Matrix.facACode`. -/
lemma facA_valid (i : Fin 6) :
    validPerm9Code (facACode i) = true ∧ actPartFast (facACode i) 0 = 0 := by
  revert i; decide

/-- Validity and `0`-fixing property of `Matrix.facBCode`. -/
lemma facB_valid (i : Fin 6) :
    validPerm9Code (facBCode i) = true ∧ actPartFast (facBCode i) 0 = 0 := by
  revert i; decide

/-- Validity and `0`-fixing property of `Matrix.facCCode`. -/
lemma facC_valid (i : Fin 6) :
    validPerm9Code (facCCode i) = true ∧ actPartFast (facCCode i) 0 = 0 := by
  revert i; decide

/-- Validity and `0`-fixing property of `Matrix.facDCode`. -/
lemma facD_valid (i : Fin 6) :
    validPerm9Code (facDCode i) = true ∧ actPartFast (facDCode i) 0 = 0 := by
  revert i; decide

/-- Block-permuting factor `A` of `Matrix.Stab0`. -/
noncomputable def facA (i : Fin 6) : Stab0 :=
  ⟨perm9OfCode (facACode i), actPart_perm9OfCode_eq (facA_valid i).1 (facA_valid i).2⟩

/-- Within-block-0 factor `B` of `Matrix.Stab0`. -/
noncomputable def facB (i : Fin 6) : Stab0 :=
  ⟨perm9OfCode (facBCode i), actPart_perm9OfCode_eq (facB_valid i).1 (facB_valid i).2⟩

/-- Within-block-1 factor `C` of `Matrix.Stab0`. -/
noncomputable def facC (i : Fin 6) : Stab0 :=
  ⟨perm9OfCode (facCCode i), actPart_perm9OfCode_eq (facC_valid i).1 (facC_valid i).2⟩

/-- Within-block-2 factor `D` of `Matrix.Stab0`. -/
noncomputable def facD (i : Fin 6) : Stab0 :=
  ⟨perm9OfCode (facDCode i), actPart_perm9OfCode_eq (facD_valid i).1 (facD_valid i).2⟩

private lemma facA_val (i : Fin 6) : (facA i).val = perm9OfCode (facACode i) := rfl

private lemma facB_val (i : Fin 6) : (facB i).val = perm9OfCode (facBCode i) := rfl

private lemma facC_val (i : Fin 6) : (facC i).val = perm9OfCode (facCCode i) := rfl

private lemma facD_val (i : Fin 6) : (facD i).val = perm9OfCode (facDCode i) := rfl

/-- Bijective parameterization `Fin 6 × Fin 6 × Fin 6 × Fin 6 → Matrix.Stab0`. -/
noncomputable def stab0OfIdx (p : Fin 6 × Fin 6 × Fin 6 × Fin 6) : Stab0 :=
  facA p.1 * facB p.2.1 * facC p.2.2.1 * facD p.2.2.2

/-- `Matrix.stab0OfIdx` is bijective onto `Matrix.Stab0`. -/
theorem stab0OfIdx_bijective : Function.Bijective stab0OfIdx := by
  have hcard : Fintype.card (Fin 6 × Fin 6 × Fin 6 × Fin 6) = Fintype.card Stab0 := by
    rw [card_stab0, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
  refine (Fintype.bijective_iff_injective_and_card stab0OfIdx).mpr ⟨?_, hcard⟩
  have hBdiv : ∀ (b : Fin 6) (x : Fin 9), nib (facBCode b) x.val / 3 = x.val / 3 := by decide
  have hCdiv : ∀ (c : Fin 6) (x : Fin 9), nib (facCCode c) x.val / 3 = x.val / 3 := by decide
  have hDdiv : ∀ (d : Fin 6) (x : Fin 9), nib (facDCode d) x.val / 3 = x.val / 3 := by decide
  have hAinj : ∀ a₁ a₂ : Fin 6,
      (∀ x : Fin 9, nib (facACode a₁) x.val / 3 = nib (facACode a₂) x.val / 3) → a₁ = a₂ := by
    decide
  have hBCD0 : ∀ (b c d : Fin 6) (x : Fin 3),
      nib (facDCode d) (nib (facCCode c) (nib (facBCode b) x.val)) = nib (facBCode b) x.val := by
    decide
  have hBCD1 : ∀ (b c d : Fin 6) (x : Fin 3),
      nib (facDCode d) (nib (facCCode c) (nib (facBCode b) (x.val + 3))) =
        nib (facCCode c) (x.val + 3) := by
    decide
  have hBCD2 : ∀ (b c d : Fin 6) (x : Fin 3),
      nib (facDCode d) (nib (facCCode c) (nib (facBCode b) (x.val + 6))) =
        nib (facDCode d) (x.val + 6) := by
    decide
  have hBinj : ∀ b₁ b₂ : Fin 6,
      (∀ x : Fin 3, nib (facBCode b₁) x.val = nib (facBCode b₂) x.val) → b₁ = b₂ := by decide
  have hCinj : ∀ c₁ c₂ : Fin 6,
      (∀ x : Fin 3, nib (facCCode c₁) (x.val + 3) = nib (facCCode c₂) (x.val + 3)) → c₁ = c₂ := by
    decide
  have hDinj : ∀ d₁ d₂ : Fin 6,
      (∀ x : Fin 3, nib (facDCode d₁) (x.val + 6) = nib (facDCode d₂) (x.val + 6)) → d₁ = d₂ := by
    decide
  have hsymm : ∀ (a b c d : Fin 6) (x : Fin 9),
      (((stab0OfIdx (a, b, c, d)).val).symm x).val =
        nib (facDCode d) (nib (facCCode c) (nib (facBCode b) (nib (facACode a) x.val))) := by
    intro a b c d x
    change ((perm9OfCode (facDCode d)).symm ((perm9OfCode (facCCode c)).symm
      ((perm9OfCode (facBCode b)).symm ((perm9OfCode (facACode a)).symm x)))).val = _
    rw [perm9OfCode_symm_val (facD_valid d).1, perm9OfCode_symm_val (facC_valid c).1,
      perm9OfCode_symm_val (facB_valid b).1, perm9OfCode_symm_val (facA_valid a).1]
  rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩ heq
  have ha : a₁ = a₂ := by
    apply hAinj
    intro x
    have hx := congrArg (fun g : Stab0 ↦ (g.val.symm x).val / 3) heq
    rw [hsymm, hsymm] at hx
    have hstep : ∀ (a b c d : Fin 6),
        nib (facDCode d) (nib (facCCode c) (nib (facBCode b) (nib (facACode a) x.val))) / 3 =
          nib (facACode a) x.val / 3 := fun a b c d ↦ by
      let y1 : Fin 9 := ⟨nib (facACode a) x.val, validPerm9Code_lt (facA_valid a).1 x⟩
      let y2 : Fin 9 := ⟨nib (facBCode b) y1.val, validPerm9Code_lt (facB_valid b).1 y1⟩
      let y3 : Fin 9 := ⟨nib (facCCode c) y2.val, validPerm9Code_lt (facC_valid c).1 y2⟩
      change nib (facDCode d) y3.val / 3 = y1.val / 3
      rw [hDdiv d y3, hCdiv c y2, hBdiv b y1]
    rw [hstep, hstep] at hx
    exact hx
  subst ha
  have hbcd : facB b₁ * facC c₁ * facD d₁ = facB b₂ * facC c₂ * facD d₂ := by
    have h1 : facA a₁ * (facB b₁ * facC c₁ * facD d₁) =
        facA a₁ * (facB b₂ * facC c₂ * facD d₂) := by
      simpa [stab0OfIdx, mul_assoc] using heq
    exact mul_left_cancel h1
  have hsymmBCD : ∀ (b c d : Fin 6) (x : Fin 9),
      (((facB b * facC c * facD d).val).symm x).val =
        nib (facDCode d) (nib (facCCode c) (nib (facBCode b) x.val)) := by
    intro b c d x
    change ((perm9OfCode (facDCode d)).symm ((perm9OfCode (facCCode c)).symm
      ((perm9OfCode (facBCode b)).symm x))).val = _
    rw [perm9OfCode_symm_val (facD_valid d).1, perm9OfCode_symm_val (facC_valid c).1,
      perm9OfCode_symm_val (facB_valid b).1]
  have hb : b₁ = b₂ := by
    apply hBinj; intro x
    have hx := congrArg (fun g : Stab0 ↦ (g.val.symm ⟨x.val, by omega⟩).val) hbcd
    rw [hsymmBCD, hsymmBCD, hBCD0, hBCD0] at hx
    exact hx
  have hc : c₁ = c₂ := by
    apply hCinj; intro x
    have hx := congrArg (fun g : Stab0 ↦ (g.val.symm ⟨x.val + 3, by omega⟩).val) hbcd
    rw [hsymmBCD, hsymmBCD, hBCD1, hBCD1] at hx
    exact hx
  have hd : d₁ = d₂ := by
    apply hDinj; intro x
    have hx := congrArg (fun g : Stab0 ↦ (g.val.symm ⟨x.val + 6, by omega⟩).val) hbcd
    rw [hsymmBCD, hsymmBCD, hBCD2, hBCD2] at hx
    exact hx
  exact Prod.ext rfl (Prod.ext hb (Prod.ext hc hd))


/-- Packed 9-bit action table for `Matrix.facA 1` on `Fin 280`. -/
def tblA1 : ℕ := packWords 288 [
  0x1f1146c33190e870351c8dc683b160a45030170ac5e2d150c41204008080a08018180e00,
  0x1107c4c250a0682e190b07430150e06c14100683c18130702c2411200f47844210fc8641,
  0x3f1ecfe7d3d204e46f371d8e8713a9cce07734194c86c3519cd669331b43c241088c4027,
  0x2e97cb8632f16cc46128158a65529164a8512c15c8c4c2492c904f2511c9c4d3e1e4f080,
  0x4d279389d4da7d2e964ca62170984436190a83416090780bfdfd0381401f8fb7d3f4b460,
  0x51a8a2b138945e2d148843e1d1170391c4e370b95badc6fb7984c66231586c75faf982c0,
  0x55aa95aac753b9d8ed75bbdcee674ba198d06733d9ad164b2196ca522a14ca752aa542a0,
  0x4522504854220de8f87b3ddeaf978bc1e6f26b369b0d96bb6da6d26ab515cb2582c55eb3,
  0x0000000000000000005d2e57ab85e2ed68b75b2d524914aa4128934623d1c8d4421d1686]

/-- Packed 9-bit action table for `Matrix.facA 2` on `Fin 280`. -/
def tblA2 : ℕ := packWords 288 [
  0x72878c86e3c3fa11127a3a9c05a41a110a894522d10874320a23077ea04ee6d228ec6200,
  0x74378c225010c0866c3fc19e4df31098023a221d9011079ba4c627140c8790386c5df2ef,
  0x86459b6d163850ca6f3cbfe13136b331845046a391e934a255249148230062f1c9aceafc,
  0x1b9a4e6fb65300ae1b028b8826a3ec15a8c12c0700838211d0fd0f6ab2cb21d148cc7b02,
  0x4ba753c9c4da5930994fa68944b261249047269389e460703c200d0602c2212098280c2d,
  0x8a2e1b8e67834990be7d4121cb455ac564b057aa958ad59ab942a7542994aa05128d52a4,
  0x1a0fa2abd2eb89d8ce6214cce71802e8b8e17b3618652331ee14b92dbadead766944e07a,
  0x2b0680e403e2dc42e376b3d8a17158d602bb10391eed963058543f85af03eee7c369a015,
  0x00000000000000000011179babf2a060122c342d4465f73b24aa19040d8e4b612181e2d3]

/-- Packed 9-bit action table for `Matrix.facA 3` on `Fin 280`. -/
def tblA3 : ℕ := packWords 288 [
  0x6f00e0c62130c0d8f2219fdbe028818c4e3a3b3cc888074806226d188ecef0722a05fa00,
  0x8bb94643c2d3f9e9087519224e0371e10489442290e8345a1908857e1844a2f35ba07275,
  0x34b286e736001a0a580e0b8d4d4209f58205879643a383a354847e658103d037cc35de28,
  0x6dc31a2298b31c663d283fdad096619626c2379e5189349251228d4aa411c8f7d95c362d,
  0x4b275389e4da5d3e9a4c265ce550c88cbec91b1c96c087895834243034c807c5b81c2902,
  0x5128dba540c088bcbf161a16a090abb9b4f86807e2abd1a0f8a2eb6bbd59a5b8a2e0e07a,
  0x59ab958ad0b391b2f76308216bc150fca4e16c3d9865c852e4cc7b5029d4ca852a8552a4,
  0x0784014110904c2ee367bb58a2180aec563529b899cec6217600ba339c554b1582c95eab,
  0x00000000000000000069321b8be733c168fa8243892482511c964c231349c4f068301c0b]

/-- Packed 9-bit action table for `Matrix.facA 4` on `Fin 280`. -/
def tblA4 : ℕ := packWords 288 [
  0x571149a5730a2526bb7cb6d66817d3edf8fe7fc060702803f5688c41168a0460f0501400,
  0x692a8f03c03040424c2ea3de0ab3c8f40e1a12158c0b778b4cf8400886c4a88492e9e8d6,
  0x48ae5d4cc520ec9c583122928bc77b455277824160d0884c2e1b0c8541c060d0b924a685,
  0x0b120a48464280dc320283c404b2e239cca1378cc101911954beb673b24e436090704c87,
  0x4ca713c9d4da612c974d27cce6a361acd26632194d06d158b8602f168a85029160c4040c,
  0x5c45158d4793a194a241a356b116fb89c8e370b79b8dd7039582c46331586c05f2fd84c7,
  0x0a87d7b153fac5b2cf539d494544345cfaaf7bbb54a732397921163d35deaeb669c0a25b,
  0x3b0e8022731c4086b06c3394c3907061171220ac9ecec540dc16224ac4c7cda7c3b9a034,
  0x0000000000000000001f9ed5aa3388d4121327c38847e6ab2ce83802074b30f22201e6e9]

/-- Packed 9-bit action table for `Matrix.facA 5` on `Fin 280`. -/
def tblA5 : ℕ := packWords 288 [
  0x5500d1e791e84098f01097556065b9f0801a2b3c448606981d684605050a08c0f1690400,
  0x5d2b8362540a25f2936d93576b32b985fafe81bfe04fa80c01f6fc429e0780d24b482e53,
  0x243202c52500091c6f1983c96e61017142055b1c86c192ab9c465f648208a887a249ac11,
  0x7524598125ca9038263ba29de946893978a92c18a0f0886c26190485c2a0b06421b8640c,
  0x4c2713a9e4da65349f4b25daa741c108fccb0e9661e04799d87444403a44e63880047687,
  0x5f2fd5a711a8fcf6a30993e1c091a369dcf8680f97b150a87ce0d775bd59a7a5c450a25b,
  0x70395b8dd1bac9d8f6541052b1305888e6af76bdd4a7d484588e5e603118ac661b0584c7,
  0x170c06228148b072b0673614c4345c481c183aac59ed9539fd0d1725151bce271b91c2df,
  0x0000000000000000007432958a26a3ca228346ad4d66933998d46c36990ca68178b4562a]

/-- Fast lookup of `Matrix.facA i` acting on partition index `p`. -/
def appA (i : Fin 6) (p : ℕ) : ℕ :=
  match i with
  | ⟨0, _⟩ => p
  | ⟨1, _⟩ => get9 tblA1 p
  | ⟨2, _⟩ => get9 tblA2 p
  | ⟨3, _⟩ => get9 tblA3 p
  | ⟨4, _⟩ => get9 tblA4 p
  | ⟨5, _⟩ => get9 tblA5 p

private lemma appA_eq_actPartFast (i : Fin 6) (p : Fin 280) :
    appA i p.val = actPartFast (facACode i) p.val :=
  app_of_tbl6 facACode tblA1 tblA2 tblA3 tblA4 tblA5
    (facA_valid 0).1 (by decide) rfl i p

/-- Packed 9-bit action table for `Matrix.facB 1` on `Fin 280`. -/
def tblB1 : ℕ := packWords 288 [
  0x2d968b2582b958aa5429948a250279389a4c259289248239181208038180a04018080200,
  0x3d9e8f2783b9d8ea74399c8e270379b8da6c359a8d26833998ca6431988c2602f978ba5c,
  0x1188842200f8783a1c0d86832180b8582a14098482210078381a0c0582902803f9f8fa7c,
  0x2190882401f8f87a3c1d8e872381b8d86a34198c86230178b85a2c158a85228138984a24,
  0x4d26d389d4f27d32984ba5920914924d289547a391a8c4321d10894522d0a8441a088a44,
  0x5faf970b95d2ed78bd5bad96ab4572bd60b1592cd5aac55aa948a55329d50a951a8942a0,
  0x6fb79badc6b35db0d96d36daad469b4998cd6733da0d165b2992c86130d88c56331d82c0,
  0x8140dfafc7dbe9e8f57b3ddf0f979bc9e2f0753add8ed773bdd2e873b99c0e17138dc8e5,
  0x0000000000000000008944e29158b45e231087c3a11098542e190d83c1a0b047f3fe0101]

/-- Packed 9-bit action table for `Matrix.facB 2` on `Fin 280`. -/
def tblB2 : ℕ := packWords 288 [
  0x0f8783a1c0d86832180b8582a14098482210078381a0c058281208038180a04018080200,
  0x1f8f87a3c1d8e872381b8d86a34198c86230178b85a2c158a85228138984a24118884220,
  0x64afd56a14ba0a1f057dbc5cedd552812c8c87411f4f073371a4c85f2d08a44219088240,
  0x6fb2d82b751a651e8583bcdbcd5602d95a984721222f27435194b5562891a8388419f8d3,
  0x8a3d5d6d766ae0f4702d94627097fb5998c23c9bcca5089421fcf475380f06e32169fae9,
  0x2f11e2b0b80ab9489a3e1c8d046803b1c4ce622e8e2672e94e14f670b6186b93d998b852,
  0x3f9d4a84a813b9c8a64e248e86a3012618f871ac136913f1a4be488b3dddaaf52a40fa73,
  0x49a2502612b93606d0632a13c883b1b0ac4c86b698ab24ea1d006b2a92e2ed967ac54e86,
  0x00000000000000000072b1d7a9f4aa2cda632c93dded15e2a5288a3b988b04e7cb6d76b3]

/-- Packed 9-bit action table for `Matrix.facB 3` on `Fin 280`. -/
def tblB3 : ℕ := packWords 288 [
  0x4ba0a1f057dbc5cedd552812c8c87411f4f073371a4c85f2d01208038180a04018080200,
  0x51a651e8583bcdbcd5602d95a984721222f27435194b5562891a8388419f8d364afd56a1,
  0x1188842200f8783a1c0d86832180b8582a14098482210078381a0c05829fae96fb2d82b7,
  0x2190882401f8f87a3c1d8e872381b8d86a34198c86230178b85a2c158a85228138984a24,
  0x5c335aeeb7ac50f4702d94584cc6b3fe13133c9bcca50703a9e8fe84448f06e321688a44,
  0x2f11d34a45740617153e1c8d0465d3119ce276400e2672e94d72c36c385ed0a3d998b852,
  0x3f9d4a84a492714ce477408e86a30125229b5838df10c3f1a4be48482955eed7bc58fa73,
  0x6dbe502612b935109e54319a1033b1b0ac4c43a7564c56d435006b2a92d0ca758b3db317,
  0x00000000000000000045a553ebd63b94da632c93d149454af1a2ef3b988b04e44a4d66bb]

/-- Packed 9-bit action table for `Matrix.facB 4` on `Fin 280`. -/
def tblB4 : ℕ := packWords 288 [
  0x2d968b2582b958aa5429948a250279389a4c259289248239181208038180a04018080200,
  0x3d9e8f2783b9d8ea74399c8e270379b8da6c359a8d26833998ca6431988c2602f978ba5c,
  0x64afd56a14ba0a1f057dbc5cedd552812c8c87411f4f073371a4c85f2d102803f9f8fa7c,
  0x6fb2d82b751a651e8583bcdbcd5602d95a984721222f27435194b5562891a8388419f8d3,
  0x8abe1dcda682f47c340f8562d0c8136da2c71e8cc52148bc3606f977b94783214079fae9,
  0x1102e290a802cd529f200d8580a80bb5c6cf62aec6a2b1085e16f7723658cbc1f8a84016,
  0x218e4300e7fbadc2a74ea4c702e1203612f5712c53c94210b4460c89bd9d8b2542548237,
  0x492208a250d845fccd61a9536891d0c034108435d88af4e228882f0c83e24d8672c14c8b,
  0x00000000000000000070309709a4821862270e84dd4cc5ca9122871d89838127a35974ae]

/-- Packed 9-bit action table for `Matrix.facB 5` on `Fin 280`. -/
def tblB5 : ℕ := packWords 288 [
  0x4ba0a1f057dbc5cedd552812c8c87411f4f073371a4c85f2d01208038180a04018080200,
  0x51a651e8583bcdbcd5602d95a984721222f27435194b5562891a8388419f8d364afd56a1,
  0x2f978ba5c2d968b2582b958aa5429948a250279389a4c25928924823919fae96fb2d82b7,
  0x3f9f8fa7c3d9e8f2783b9d8ea74399c8e270379b8da6c359a8d26833998ca6431988c260,
  0x5eb41b4ee7c4547c340f8558ed16dc0a19161e8cc521472bbdf30386c5c7832140790280,
  0x1102d3ea959c021514200d8580a5db159ee376c046a2b1085d78c66cb91ef0b1f8a84016,
  0x218e4300e49a754ee175bfc702e12035289e58b89eb09210b4460c4aaa164ec7b44c8237,
  0x6b3d08a250d845129b52b0d9afe1d0c03410452715ec46bc20882f0c83d16a658339b112,
  0x0000000000000000004324134b86138062270e84d0e91522e598ea1d8983812442495cba]

/-- Fast lookup of `Matrix.facB i` acting on partition index `p`. -/
def appB (i : Fin 6) (p : ℕ) : ℕ :=
  match i with
  | ⟨0, _⟩ => p
  | ⟨1, _⟩ => get9 tblB1 p
  | ⟨2, _⟩ => get9 tblB2 p
  | ⟨3, _⟩ => get9 tblB3 p
  | ⟨4, _⟩ => get9 tblB4 p
  | ⟨5, _⟩ => get9 tblB5 p

private lemma appB_eq_actPartFast (i : Fin 6) (p : Fin 280) :
    appB i p.val = actPartFast (facBCode i) p.val :=
  app_of_tbl6 facBCode tblB1 tblB2 tblB3 tblB4 tblB5
    (facB_valid 0).1 (by decide) rfl i p

/-- Packed 9-bit action table for `Matrix.facC 1` on `Fin 280`. -/
def tblC1 : ℕ := packWords 288 [
  0x0a8504e26128904622108803e1e09848220d0602c200f0702812080380c0401030140800,
  0x1f8f8783d1d8e06e3a1c8d86a34190cc622e168c05e2c158a850290e870361a0c8602e16,
  0x2a950a65228940c66230980be5e2e970b65a279389a492411c984b251188a42209108640,
  0x3ea00fe7c3d9e8f0793b9d0e6763a9c8e270371bcda6a349b0d66833998c8652c960ae56,
  0x4fa71369e4ea6932984b25d168a44a210e8642a1106824aa51269248a411e8e46a31027e,
  0x6eb717abc5dae972b85bad96ab459ac15eb258ab95aac552ad52a652aa14ea451a8940a1,
  0x60b017ebe7cbe1eef67abd1e6f278bc1deee76bb1d6ea74ba1cee672b91c6e270b81bede,
  0x7f3fdfafb7e3e9b6da6cb61aed66ab51a6d268b419ece66b3196ca64b218ec662b1186c2,
  0x0000000000000000008b45e2b148944e230f8843a190d85c2a110983c160d048140e0300]

/-- Packed 9-bit action table for `Matrix.facC 2` on `Fin 280`. -/
def tblC2 : ℕ := packWords 288 [
  0x110782612088401e0e06830160a0e870361a0c8602e160a85008050301c1009018080200,
  0x21104803c1d8e872351a0cc70371b0c86230178ac5429170b45828138984a211007c4823,
  0x2e16cc05f2f1689e4e26930964a249208e462c960ae562a950a652289408a44218fc7c3d,
  0x3f9ecf4793f1f4f8783b9d8ea71381bce873391b8da6c3599ccc65351a4d06431988c25d,
  0x63b198ac461b0982c05faf97abc5dae972b85bad96ab445a29128843a190a8441a090280,
  0x4ba592a9449a49229047a391a8c6db69b2d86bb59aad469b49a2d067b399acc65b2992c8,
  0x6fb79b8dd59ac962b057ab95aac55aa952a853a994aa451a8942a04fa793a9c4da693298,
  0x80bf9fafc7d3edf2f67abe1eef479bc9e0f177bb1d6ee76ba9d2e87339dcae270b91c6e0,
  0x0000000000000000008bc5227168ac4a23108743e1b0a84c32170883c1a090581c01ff02]

/-- Packed 9-bit action table for `Matrix.facC 3` on `Fin 280`. -/
def tblC3 : ℕ := packWords 288 [
  0x058284e2612884401f1208c441e0e87036170b05434190c05008050300c0401038201200,
  0x2110478401d8d4683a1c8cc7037190d8622b150c05e29170b4502c098482210078381a0c,
  0x25928924823918c66230974b85b3017cbc5a2c960ae5329144ac552a1408a3f1f110863d,
  0x3d200fe793f1f4f07c3b9c4e0763a9bce873371c8da67331b0d665351a4c868279389a4c,
  0x63b1186c662b0982c05f2fd168a44a210e8642a1106825eaf176ba5cae16eb65aad1027b,
  0x6e3752a9449a49229047a391a8c6db61aeda6cb59aad46934da2ce66b419ecc65b2990c9,
  0x4ca612e967cbd9eaf87bbd1e6f2783c5deec75bb9daea74ba1cce772b89c2e471b81bede,
  0x7f405fafa7e3ed66b258ac15eae56ab156aa54aa14ea652a9146a250a813e9e4ea71369a,
  0x0000000000000000008a45e271689456230e8843e150d84c32110b83c120d058040dff02]

/-- Packed 9-bit action table for `Matrix.facC 4` on `Fin 280`. -/
def tblC4 : ℕ := packWords 288 [
  0x0c050261208834180b0803c1c0a138984a241188842200f87802020181c1009030140800,
  0x2210c803d1d8e06e351a0c874391b0cc622e168ac5428180bc58290e87036170b0543419,
  0x29144ac552a1409e4e2692490472612c944631988c2602f978ba5c2d9688a42208fc7c3c,
  0x3e9ecf478401fcf8793b9d0e671381b8ec75391bcda6a3499ccc64361acd0652c960ae53,
  0x72b91c6e270b81bede6eb717abc5dae972b85bad96ab44aa51269248a411e8e46a31027e,
  0x4b25d168a44a210e8642a1106827cbe1eef67abd1e6f278bc1deee76bb1d6ea74ba1cee6,
  0x60b017cbf59ac15eb258ab95aac552ad52a652aa14ea451a8940a14fa71369e4ea693298,
  0x80bfdfafb7d3f1b6d86bb69b2d66ab51a4d368b399ad067b3196ca643258ec461b198ac2,
  0x0000000000000000008b45225178ac4e230f87442190a84436170983c16090681401fd03]

/-- Packed 9-bit action table for `Matrix.facC 5` on `Fin 280`. -/
def tblC5 : ℕ := packWords 288 [
  0x070283a1c0d85c2c150d0643014138984a211007c4823110780202018180a04038201200,
  0x2210c7a401d8d468381b8c87439198d8622b150b85a28180bc522c09848220d0602c200f,
  0x2411c984b25118b2582b94ca4512b154a85031988c25d2e16cc05f2f1688a3f1f108823c,
  0x3d1f8fa78401fcf27c3b9c4e074399b8ec75379c8da67331a8d264361acca68279389a49,
  0x72b89c2e471b81bede6e3752a9449a49229047a391a8c5eaf176ba5cae16eb65aad1027b,
  0x5f2fd168a44a210e8642a1106827cbd9eaf87bbd1e6f2783c5deec75bb9daea74ba1cce7,
  0x4ca612c976db61aeda6cb59aad46934da2ce66b419ecc65b2990c963b1186c662b0982c0,
  0x7fc05fafa7dbf166b057ac962ae56ab154ab54a994aa853a9146a2502853e9c4da793a9a,
  0x0000000000000000008a45a251789c56230e87c42150c84436130b83c120b0680409fd03]

/-- Fast lookup of `Matrix.facC i` acting on partition index `p`. -/
def appC (i : Fin 6) (p : ℕ) : ℕ :=
  match i with
  | ⟨0, _⟩ => p
  | ⟨1, _⟩ => get9 tblC1 p
  | ⟨2, _⟩ => get9 tblC2 p
  | ⟨3, _⟩ => get9 tblC3 p
  | ⟨4, _⟩ => get9 tblC4 p
  | ⟨5, _⟩ => get9 tblC5 p

private lemma appC_eq_actPartFast (i : Fin 6) (p : Fin 280) :
    appC i p.val = actPartFast (facCCode i) p.val :=
  app_of_tbl6 facCCode tblC1 tblC2 tblC3 tblC4 tblC5
    (facC_valid 0).1 (by decide) rfl i p

/-- Packed 9-bit action table for `Matrix.facD 1` on `Fin 280`. -/
def tblD1 : ℕ := packWords 288 [
  0x0f8783a1b0e06434180b05c2a1409844240f08038180d058281207040140c040100c0200,
  0x1a8d06632229108642209007e3e1e8f0622f180b45c2c150ac5228138944c23120884021,
  0x30178b85d2d968b2572c154ac542914ca250279349c4b26128904923918763a1c8e06e36,
  0x3a9d0e672389c0de6e40a00fe7e3e9f0f67a3c9e0da6b361a4d4683319cca6431984c45f,
  0x4fa753c9b4e26930994ba592a934a24524904723d1a8c45a25148744219088541a08ee76,
  0x5faf97abb5e2e574b85b2dd6ab454aa14ea652a9146a250a8166b258ac15eae56ab156aa,
  0x6f37dbadc68b419ece66b3196ca64b21b6da6cb61aed66ab51a6d263b158cc36230980c1,
  0x84c220f0682c11deee76bb1d6ea74ba1cee67cbe1eef67abd1e6f278bc1cae372385c4e0,
  0x0000000000000000008bc5a2b1489c4a231087c3a070280c01fefe7ebf1f6fa86c32170a]

/-- Packed 9-bit action table for `Matrix.facD 2` on `Fin 280`. -/
def tblD2 : ℕ := packWords 288 [
  0x10078381d0d86830190b8542c140904c22100703c1a0b060281009038180805018040400,
  0x1f0fc7a3c188c05e2e168b0562a148a0763a1c8e06e361a8d066321309c4a241108c421f,
  0x2f17cba5b2e168b0592b958a85529944a4502713c9a4c2512c9247241188a43221048440,
  0x401f4fc7c3d1ecf278369b0d66a349a0ce6632990ee763a9d0e672389c0de6e3118cc260,
  0x54aa14ea652a9146a250a81289549a49209147a351c8c4522d12884321d0a8342209027f,
  0x64b2178bd5dae970b95bad56cb459ac564af582b958ad55aa93e9e4ea71369a4ca612e96,
  0x74ba1cee66db65b4d76c359a8d569b498ec662b1186c260b017ebe68b419ece66b3196ca,
  0x7fbf9fafc7dbe9f2f77c3d5ecf4793cde2f072b91c6e270b81bede6eb71deee76bb1d6ea,
  0x00000000000000000086c32170a84c220f0682c122f168ac52271288c421f0e81c0a0300]

/-- Packed 9-bit action table for `Matrix.facD 3` on `Fin 280`. -/
def tblD3 : ℕ := packWords 288 [
  0x10078381b0e86034190a85c2c1409044260e0803c160d060281007048100c050080c0400,
  0x158a852282290c8841211007c3f1e8f076391d0dc70361a0d46632130944e221208c3e21,
  0x3017cb65d2e168b0572c950ac552894ca450271349e4a2612c8e49241186230178b85a2c,
  0x359a8d26833998ca64409fd007d3f1f0f47b3c9e0ee753b1cce872381c4de6e31184c65e,
  0x54a9d50a55329144a350a8128934aa41249146a3d1c8c4522516864421d068542208da6c,
  0x64b2178bb5eae174b95aadd6cb44fa793a9c4da6932984ba5966b1592bd60ae562b556aa,
  0x743a5cee663b198ac461b0982c05faf9b6d96d35db0d66a355a6d268b3da0cd6733194cb,
  0x89c4a231087c39cae471b89c2e06fb79badc7cbddf0f57b3d1e4f378bc1deed773add8ea,
  0x00000000000000000086c32170a84c220f0682c12070280c01fefe7ebf1f6fa8bc5a2b14]

/-- Packed 9-bit action table for `Matrix.facD 4` on `Fin 280`. -/
def tblD4 : ℕ := packWords 288 [
  0x10878361d0e064301a0b0542e140884c240f07040180b068280e09040140806010040600,
  0x1a0d46632188bc602d170b0542b148a08a442190882401f8f87a3c1289c4c2311090401f,
  0x2f180b85b2e968ae592c154a85629144a6502693c9c4b2513090472491876391d0dc7036,
  0x3b1cce872381c4de6e369acd869351a0cc673299102803f9f8fa7c3d9e8f2783098cc45f,
  0x59ac962b057ab95aac55aa926954a2452092472351e8c44a2d148743221088342a08ee75,
  0x69b4976bd5e2e570ba5b2d56eb454a9d50a55329144a350a813e9d4f26d389a4c2652e96,
  0x79bc9e2f068b3da0cd6733194cb64b218ec56330d88c2603057ebe6db69b2d86bb59aad4,
  0x84c220f0682c11deed773add8ea743a5cee672b8dc8e171381bcdf6eb71f2f87bbd9eaf4,
  0x00000000000000000081c0a03007fbf9fafc7dbea2f168ac52271288c421f0e86c32170a]

/-- Packed 9-bit action table for `Matrix.facD 5` on `Fin 280`. -/
def tblD5 : ℕ := packWords 288 [
  0x10878361c0e860321a0a8582e1408848260e07840160c068280e08048100a06008080600,
  0x150ac52281d8e474371c0d86835198c88a432210484401f0fc7a3c128984e22118903e20,
  0x2f980b65c2e968ae582c950aa5628948a650269389e4a259308e4824918622f180b45c2c,
  0x361a4d4683319cca643b9d4ec733a1c8e071379b9027f401f4fc7c3d1ecf27830988c65e,
  0x59ac564af582b958ad55aa926944aa41229246a391e8c44a29168643a21068442a08da6b,
  0x69b4976bc5eae172ba5aad96eb44fa753c9b4e26930994ba5952a7542954ca45128d42a0,
  0x793cde2f063b158cc36230980c15faf9a2cf683359ccc6532d92c86db65b4d76c359a8d5,
  0x89c4a231087c39cae372385c4e06f37dbadc77bb5dceb763a9d0e973b99f2f77c3d5ecf4,
  0x00000000000000000081c0a03007fbf9fafc7dbea1b0c85c2a130883c1a0b048bc5a2b14]

/-- Fast lookup of `Matrix.facD i` acting on partition index `p`. -/
def appD (i : Fin 6) (p : ℕ) : ℕ :=
  match i with
  | ⟨0, _⟩ => p
  | ⟨1, _⟩ => get9 tblD1 p
  | ⟨2, _⟩ => get9 tblD2 p
  | ⟨3, _⟩ => get9 tblD3 p
  | ⟨4, _⟩ => get9 tblD4 p
  | ⟨5, _⟩ => get9 tblD5 p

private lemma appD_eq_actPartFast (i : Fin 6) (p : Fin 280) :
    appD i p.val = actPartFast (facDCode i) p.val :=
  app_of_tbl6 facDCode tblD1 tblD2 tblD3 tblD4 tblD5
    (facD_valid 0).1 (by decide) rfl i p


/-- Fast lookup of `Matrix.stab0OfIdx (a, b, c, d)` acting on partition index `p`. -/
def actStab0Fast (a b c d : Fin 6) (p : ℕ) : ℕ :=
  appA a (appB b (appC c (appD d p)))

/-- Soundness of `Matrix.actStab0Fast`: matches `Matrix.actPart (Matrix.stab0OfIdx i).val p`. -/
theorem actStab0Fast_eq (i : Fin 6 × Fin 6 × Fin 6 × Fin 6) (p : Fin 280) :
    (actPart (stab0OfIdx i).val p).val = actStab0Fast i.1 i.2.1 i.2.2.1 i.2.2.2 p.val := by
  rcases i with ⟨a, b, c, d⟩
  have hmul : (stab0OfIdx (a, b, c, d)).val =
      (facA a).val * (facB b).val * (facC c).val * (facD d).val := rfl
  rw [hmul]
  simp only [actPart_mul, actStab0Fast]
  rw [facA_val, facB_val, facC_val, facD_val,
    actPart_perm9OfCode_val (facA_valid a).1, ← appA_eq_actPartFast a,
    actPart_perm9OfCode_val (facB_valid b).1, ← appB_eq_actPartFast b,
    actPart_perm9OfCode_val (facC_valid c).1, ← appC_eq_actPartFast c,
    actPart_perm9OfCode_val (facD_valid d).1, ← appD_eq_actPartFast d]

end Stab0Group

end Matrix

