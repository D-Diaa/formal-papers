/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.DiagramPermutations.Basic

/-!
# Shared Skew-Symmetric Matrix, Monomial Determinant, and Type $B$/$C$ Symmetry Helpers

This module provides reusable classical linear-algebra and root-combinatorial helpers shared across
the type-$B_l$, type-$C_l$, and type-$D_l$ maximal-parabolic classification proofs. All declarations
live in `namespace TauCeti.PopovProof` and are completely unconditional in Lean with standard
axioms.

## Main declarations

- Combinatorial identity and monomial determinants:
  - `two_mul_card_strictPair`: $2 \cdot |\{(a, b) \mid a < b\}| + l = l^2$ on $\mathrm{Fin}\, l$.
  - `det_monomial_ne_zero`: nonsingularity of monomial matrices with nonzero entries over any
    integral domain.
- Type $B_l$ Cartan-matrix and diagram-symmetry rigidity:
  - `cartanMatrix_B_perm_eq_id`: every permutation preserving `CartanMatrix.B l` ($l \ge 2$) is the
    identity.
  - `diagramSymmetry_B_eq_id`: every diagram symmetry of `DynkinType.B l` ($l \ge 2$) is the
    identity permutation.
- Skew-symmetric coordinate lift:
  - `skewOfStrict`, `@[simp] skewOfStrict_apply_lt`, `skewOfStrict_apply_self`,
    `skewOfStrict_apply_gt`, `skewOfStrict_skew`, `skewOfStrict_transpose`,
    `skewOfStrict_injective`, `skewOfStrict_of_skew`.
- Even-size block-$J_2$ skew matrix:
  - `skewEven`, `@[simp] skewEven_apply_zero`, `skewEven_apply_one`, `skewEven_apply_self`,
    `skewEven_skew`, `skewEven_transpose`, `skewEven_mul_self`, `skewEven_det_ne_zero`.
- Odd-size block-$(0, J_2, \dots, J_2)$ skew matrix:
  - `skewOdd`, `@[simp] skewOdd_apply_zero_left`, `@[simp] skewOdd_apply_zero_right`,
    `skewOdd_apply_self`, `skewOdd_skew`, `skewOdd_transpose`, `skewOdd_mul_self_apply`,
    `skewOdd_det_eq_zero`.
- Determinant separation witnesses for the $\det(W + c V V')$ semi-invariant obstruction:
  - `skewEven_witness_dets` (even $p \ge 2$) and `skewOdd_witness_dets` (odd $p \ge 3$).
- Concrete non-vacuity witnesses:
  - `det_monomial_ne_zero_witness_int`, `diagramSymmetry_B_two_witness`,
    `skewOfStrict_two_witness`, `skewEven_two_witness`, `skewOdd_three_witness`.
-/

public section

namespace TauCeti.PopovProof

universe u

open TauCeti TauCeti.DynkinType
open scoped _root_.Matrix

/-! ### Section 1: Strict Pairs, Monomial Determinants, and Type $B_l$ Diagram Symmetry -/

section CombinatorialAndDet

/-- Twice the number of strictly ordered pairs in `Fin l` plus `l` equals `l ^ 2`. -/
theorem two_mul_card_strictPair (l : ℕ) :
    2 * Fintype.card {p : Fin l × Fin l // p.1 < p.2} + l = l ^ 2 := by
  let SP := {p : Fin l × Fin l // p.1 < p.2}
  let e : (SP ⊕ SP) ⊕ Fin l ≃ Fin l × Fin l :=
    { toFun := fun x ↦ match x with
        | .inl (.inl p) => (p.1.1, p.1.2)
        | .inl (.inr p) => (p.1.2, p.1.1)
        | .inr a => (a, a)
      invFun := fun q ↦
        if h1 : q.1 < q.2 then .inl (.inl ⟨q, h1⟩)
        else if h2 : q.2 < q.1 then .inl (.inr ⟨(q.2, q.1), h2⟩)
        else .inr q.1
      left_inv := fun x ↦ by
        rcases x with (⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩) | a
        · simp [hab]
        · have hba : ¬ b < a := not_lt.mpr (le_of_lt hab)
          simp [hba, hab]
        · simp
      right_inv := fun ⟨a, b⟩ ↦ by
        dsimp only
        split_ifs with h1 h2
        · rfl
        · rfl
        · have hab : a = b := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
          simp [hab] }
  have hc := Fintype.card_congr e
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hc
  nlinarith

/-- Over an integral domain `K`, any monomial matrix with entry `d a` at `(a, π a)` and `0`
elsewhere has nonzero determinant whenever every weight `d i` is nonzero. -/
theorem det_monomial_ne_zero {K : Type*} [CommRing K] [IsDomain K]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : Equiv.Perm ι) (d : ι → K) (hd : ∀ i, d i ≠ 0) :
    (Matrix.of fun a b ↦ if b = π a then d a else 0).det ≠ 0 := by
  rw [Matrix.det_apply]
  have hsum : (∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ •
      ∏ i : ι, (if i = π (σ i) then d (σ i) else 0)) =
      Equiv.Perm.sign π⁻¹ • ∏ i : ι, d (π⁻¹ i) := by
    rw [Finset.sum_eq_single π⁻¹]
    · simp
    · intro σ _ hne
      have h0 : ∏ i : ι, (if i = π (σ i) then d (σ i) else 0) = 0 := by
        apply Finset.prod_eq_zero_iff.mpr
        by_contra hall
        push Not at hall
        apply hne
        ext i
        have hi := hall i (Finset.mem_univ i)
        by_contra hneq
        have hcond : i ≠ π (σ i) := fun h ↦ hneq (by
          have := congrArg π.symm h
          simpa using this.symm)
        simp [hcond] at hi
      simp [h0]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [Matrix.of_apply]
  rw [hsum, Units.smul_def, zsmul_eq_mul]
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd (π⁻¹ i))
  rcases Int.units_eq_one_or (Equiv.Perm.sign π⁻¹) with h | h <;> simp [h]

/-- Any permutation of `Fin l` (`l ≥ 2`) preserving `CartanMatrix.B l` is the identity. -/
theorem cartanMatrix_B_perm_eq_id {l : ℕ} (hl : 2 ≤ l) (τ : Equiv.Perm (Fin l))
    (hent : ∀ a b : Fin l, CartanMatrix.B l (τ a) (τ b) = CartanMatrix.B l a b) : τ = 1 := by
  have hBval (a b : Fin l) : CartanMatrix.B l a b =
      if a.1 = b.1 then 2
      else if a.1 + 1 = b.1 then if b.1 = l - 1 then -2 else -1
      else if b.1 + 1 = a.1 then -1
      else 0 := by
    simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff]
  have hneg2 (a b : Fin l) :
      CartanMatrix.B l a b = -2 ↔ a.1 + 1 = b.1 ∧ b.1 + 1 = l := by
    have ha := a.2
    have hb := b.2
    rw [hBval]
    split_ifs
    · constructor <;> intro h <;> (exfalso; omega)
    · constructor
      · intro _; exact ⟨by omega, by omega⟩
      · intro _; rfl
    · constructor <;> intro h <;> (exfalso; omega)
    · constructor <;> intro h <;> (exfalso; omega)
    · constructor <;> intro h <;> (exfalso; omega)
  let last : Fin l := ⟨l - 1, by omega⟩
  let penult : Fin l := ⟨l - 2, by omega⟩
  have hpair : (τ penult).1 + 1 = (τ last).1 ∧ (τ last).1 + 1 = l := by
    rw [← hneg2 (τ penult) (τ last), hent penult last, hneg2 penult last]
    dsimp only [penult, last]
    omega
  have hfix_last : τ last = last := Fin.ext (by
    have h := hpair.2; dsimp only [last] at h ⊢; omega)
  have hfix_penult : τ penult = penult := Fin.ext (by
    have h1 := hpair.1; have h2 := hpair.2; dsimp only [penult, last] at h1 h2 ⊢; omega)
  have hdown : ∀ d : ℕ, d < l → τ ⟨l - 1 - d, by omega⟩ = ⟨l - 1 - d, by omega⟩ := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd
      rcases d with _ | _ | d'
      · simpa [last] using hfix_last
      · have h1 : (⟨l - 1 - (0 + 1), by omega⟩ : Fin l) = penult :=
          Fin.ext (by dsimp [penult]; omega)
        rw [h1]; exact hfix_penult
      · let k : Fin l := ⟨l - 1 - (d' + 2), by omega⟩
        let k1 : Fin l := ⟨l - 1 - (d' + 1), by omega⟩
        let k2 : Fin l := ⟨l - 1 - d', by omega⟩
        have hkv : k.1 = l - 1 - (d' + 2) := rfl
        have hk1v : k1.1 = l - 1 - (d' + 1) := rfl
        have hk2v : k2.1 = l - 1 - d' := rfl
        have hk1 : τ k1 = k1 := ih (d' + 1) (by omega) (by omega)
        have hk2 : τ k2 = k2 := ih d' (by omega) (by omega)
        have hB : CartanMatrix.B l (τ k) k1 = -1 := by
          have := hent k k1
          rw [hk1] at this
          rw [this, hBval]
          split_ifs <;> omega
        have hadj : (τ k).1 + 1 = k1.1 ∨ k1.1 + 1 = (τ k).1 := by
          rw [hBval] at hB
          split_ifs at hB <;> omega
        change τ k = k
        rcases hadj with h1 | h2
        · exact Fin.ext (by omega)
        · exfalso
          have heq : τ k = k2 := Fin.ext (by omega)
          have hkk2 : k = k2 := τ.injective (heq.trans hk2.symm)
          have := congrArg Fin.val hkk2
          omega
  ext y
  have hy : y.1 < l := y.2
  have hx := hdown (l - 1 - y.1) (by omega)
  have heq : (⟨l - 1 - (l - 1 - y.1), by omega⟩ : Fin l) = y := Fin.ext (by dsimp; omega)
  rw [heq] at hx
  exact congrArg Fin.val hx

/-- Every diagram symmetry of `B l` (`l ≥ 2`) is the identity permutation. -/
theorem diagramSymmetry_B_eq_id {l : ℕ} (hl : 2 ≤ l)
    (σ : Equiv.Perm (Fin (DynkinType.B l).rank))
    (hσ : σ ∈ (DynkinType.B l).diagramSymmetry) : σ = 1 := by
  have hent : ∀ a b : Fin l, CartanMatrix.B l (σ a) (σ b) = CartanMatrix.B l a b := by
    intro a b
    have h := (DynkinType.mem_diagramSymmetry_iff.mp hσ) a b
    rw [DynkinType.cartanMatrix_B] at h
    exact h
  exact cartanMatrix_B_perm_eq_id hl σ hent

end CombinatorialAndDet

/-! ### Section 2: Skew-Symmetric Coordinate Lift and Block-$J_2$ Witnesses -/

section SkewMatrices

variable (K : Type u) [Field K]

/-- Reconstruct a skew-symmetric `l × l` matrix over `K` from its strictly upper-triangular
coordinates `f`, placing `f ⟨(a, b), _⟩` at `(a, b)` for `a < b`, `-f ⟨(b, a), _⟩` for `b < a`,
and `0` on the diagonal. -/
def skewOfStrict {l : ℕ} (f : {p : Fin l × Fin l // p.1 < p.2} → K) :
    Matrix (Fin l) (Fin l) K :=
  Matrix.of fun a b ↦
    if h1 : a < b then f ⟨(a, b), h1⟩
    else if h2 : b < a then -f ⟨(b, a), h2⟩
    else 0

/-- On a strictly upper-triangular entry `a < b`, `skewOfStrict K f a b` evaluates to
`f ⟨(a, b), hab⟩`. -/
@[simp]
theorem skewOfStrict_apply_lt {l : ℕ} (f : {p : Fin l × Fin l // p.1 < p.2} → K)
    {a b : Fin l} (hab : a < b) :
    skewOfStrict K f a b = f ⟨(a, b), hab⟩ := by
  simp [skewOfStrict, hab]

/-- Every diagonal entry of `skewOfStrict K f` is `0`. -/
theorem skewOfStrict_apply_self {l : ℕ} (f : {p : Fin l × Fin l // p.1 < p.2} → K) (a : Fin l) :
    skewOfStrict K f a a = 0 := by
  simp [skewOfStrict]

/-- On a strictly lower-triangular entry `b < a`, `skewOfStrict K f a b` evaluates to
`-f ⟨(b, a), hba⟩`. -/
theorem skewOfStrict_apply_gt {l : ℕ} (f : {p : Fin l × Fin l // p.1 < p.2} → K)
    {a b : Fin l} (hba : b < a) :
    skewOfStrict K f a b = -f ⟨(b, a), hba⟩ := by
  have hab : ¬ a < b := not_lt.mpr (le_of_lt hba)
  simp [skewOfStrict, hab, hba]

/-- Every matrix produced by `skewOfStrict` is skew-symmetric entrywise:
`skewOfStrict K f a b = -skewOfStrict K f b a`. -/
theorem skewOfStrict_skew {l : ℕ} (f : {p : Fin l × Fin l // p.1 < p.2} → K) (a b : Fin l) :
    skewOfStrict K f a b = -skewOfStrict K f b a := by
  simp only [skewOfStrict, Matrix.of_apply]
  by_cases h1 : a < b
  · have h2 : ¬ b < a := not_lt.mpr (le_of_lt h1)
    simp [h1, h2]
  · by_cases h2 : b < a
    · simp [h1, h2]
    · simp [h1, h2]

/-- Matrix-level skew-symmetry of `skewOfStrict`: `(skewOfStrict K f)ᵀ = -skewOfStrict K f`. -/
theorem skewOfStrict_transpose {l : ℕ} (f : {p : Fin l × Fin l // p.1 < p.2} → K) :
    (skewOfStrict K f)ᵀ = -skewOfStrict K f := by
  ext a b
  exact skewOfStrict_skew K f b a

/-- The coordinate lift `skewOfStrict K` is injective over any field `K`. -/
theorem skewOfStrict_injective {l : ℕ} :
    Function.Injective (skewOfStrict K (l := l)) := by
  intro f g hfg
  funext p
  have h := congrArg (fun M ↦ M p.1.1 p.1.2) hfg
  simpa [skewOfStrict_apply_lt K _ p.2] using h

/-- Over a field `K` of characteristic zero, `skewOfStrict` reconstructs any skew-symmetric matrix
`A` (`∀ a b, A a b = -A b a`) from its strictly upper-triangular coordinates. -/
theorem skewOfStrict_of_skew [CharZero K] {l : ℕ}
    (A : Matrix (Fin l) (Fin l) K) (hA : ∀ a b, A a b = -A b a) :
    skewOfStrict K (fun p : {p : Fin l × Fin l // p.1 < p.2} ↦ A p.1.1 p.1.2) = A := by
  ext a b
  simp only [skewOfStrict, Matrix.of_apply]
  split_ifs with h1 h2
  · rfl
  · rw [hA a b]
  · have hab : a = b := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
    subst hab
    have hdiag := hA a a
    have h2z : (2 : K) * A a a = 0 := by linear_combination hdiag
    exact ((mul_eq_zero.mp h2z).resolve_left two_ne_zero).symm

private def pairEven {l : ℕ} (heven : Even l) (k : Fin l) : Fin l :=
  if h : k.1 % 2 = 0 then ⟨k.1 + 1, by rcases heven with ⟨r, rfl⟩; omega⟩
  else ⟨k.1 - 1, by omega⟩

private lemma pairEven_val {l : ℕ} (heven : Even l) (k : Fin l) :
    (pairEven heven k).1 = if k.1 % 2 = 0 then k.1 + 1 else k.1 - 1 := by
  unfold pairEven; split_ifs <;> rfl

private lemma pairEven_invol {l : ℕ} (heven : Even l) (k : Fin l) :
    pairEven heven (pairEven heven k) = k := by
  ext
  rw [pairEven_val, pairEven_val]
  split_ifs <;> omega

private def pairEvenPerm {l : ℕ} (heven : Even l) : Equiv.Perm (Fin l) :=
  ⟨pairEven heven, pairEven heven, pairEven_invol heven, pairEven_invol heven⟩

/-- Block-diagonal skew-symmetric matrix of even size `l` over `K`, with `2 × 2` diagonal blocks
`[[0, 1], [-1, 0]]` ($J_2$) along adjacent index pairs `(2k, 2k + 1)`. -/
def skewEven {l : ℕ} (heven : Even l) : Matrix (Fin l) (Fin l) K :=
  Matrix.of fun a b ↦ if b = pairEven heven a then (if a.1 % 2 = 0 then 1 else -1) else 0

/-- For even `l` with `2 ≤ l`, row `0` of `skewEven K heven` has `1` in column `1` and `0`
elsewhere. -/
@[simp]
theorem skewEven_apply_zero {l : ℕ} (heven : Even l) (hl : 2 ≤ l) (b : Fin l) :
    skewEven K heven ⟨0, by omega⟩ b = if b = ⟨1, by omega⟩ then 1 else 0 := by
  have hp : pairEven heven ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext (by rw [pairEven_val]; simp)
  simp [skewEven, hp]

/-- For even `l` with `2 ≤ l`, row `1` of `skewEven K heven` has `-1` in column `0` and `0`
elsewhere. -/
theorem skewEven_apply_one {l : ℕ} (heven : Even l) (hl : 2 ≤ l) (b : Fin l) :
    skewEven K heven ⟨1, by omega⟩ b = if b = ⟨0, by omega⟩ then -1 else 0 := by
  have hp : pairEven heven ⟨1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by rw [pairEven_val]; simp)
  simp [skewEven, hp]

/-- Every diagonal entry of `skewEven K heven` is `0` (in arbitrary characteristic). -/
theorem skewEven_apply_self {l : ℕ} (heven : Even l) (a : Fin l) :
    skewEven K heven a a = 0 := by
  have hne : a ≠ pairEven heven a := by
    intro h
    have hv := congrArg Fin.val h
    rw [pairEven_val] at hv
    split_ifs at hv <;> omega
  simp [skewEven, hne]

/-- `skewEven K heven` is skew-symmetric entrywise:
`skewEven K heven a b = -skewEven K heven b a`. -/
theorem skewEven_skew {l : ℕ} (heven : Even l) (a b : Fin l) :
    skewEven K heven a b = -skewEven K heven b a := by
  simp only [skewEven, Matrix.of_apply]
  by_cases hab : b = pairEven heven a
  · subst hab
    have hmod : (pairEven heven a).1 % 2 = 0 ↔ a.1 % 2 ≠ 0 := by
      rw [pairEven_val]; split_ifs <;> omega
    simp only [pairEven_invol, ↓reduceIte]
    by_cases h0 : a.1 % 2 = 0
    · have hnot : ¬ (pairEven heven a).1 % 2 = 0 := by rw [hmod]; omega
      simp [h0, hnot]
    · simp [h0, hmod.mpr h0]
  · have hba : a ≠ pairEven heven b := fun h ↦ hab (by rw [h, pairEven_invol])
    simp [hab, hba]

/-- Matrix-level skew-symmetry of `skewEven`: `(skewEven K heven)ᵀ = -skewEven K heven`. -/
theorem skewEven_transpose {l : ℕ} (heven : Even l) :
    (skewEven K heven)ᵀ = -skewEven K heven := by
  ext a b
  exact skewEven_skew K heven b a

/-- The square of `skewEven K heven` is `-1` (complex-structure identity $J^2 = -I_l$). -/
theorem skewEven_mul_self {l : ℕ} (heven : Even l) :
    skewEven K heven * skewEven K heven = -(1 : Matrix (Fin l) (Fin l) K) := by
  ext a c
  simp only [Matrix.mul_apply, skewEven, Matrix.of_apply, Matrix.neg_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (pairEven heven a)]
  · simp only [↓reduceIte]
    by_cases hac : a = c
    · subst hac
      have hmod : (pairEven heven a).1 % 2 = 0 ↔ a.1 % 2 ≠ 0 := by
        rw [pairEven_val]; split_ifs <;> omega
      simp only [pairEven_invol, ↓reduceIte]
      by_cases h0 : a.1 % 2 = 0
      · have hnot : ¬ (pairEven heven a).1 % 2 = 0 := by rw [hmod]; omega
        simp [h0, hnot]
      · simp [h0, hmod.mpr h0]
    · have h1 : c ≠ pairEven heven (pairEven heven a) := by
        rw [pairEven_invol]; exact Ne.symm hac
      simp [hac, h1]
  · intro b _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- For any field `K` and any even `l`, `skewEven K heven` has nonzero determinant. -/
theorem skewEven_det_ne_zero {l : ℕ} (heven : Even l) :
    (skewEven K heven).det ≠ 0 :=
  det_monomial_ne_zero (pairEvenPerm heven)
    (fun k : Fin l ↦ if k.1 % 2 = 0 then (1 : K) else -1)
    fun k ↦ by
      split_ifs
      · exact one_ne_zero
      · exact neg_ne_zero.mpr one_ne_zero

private def pairOdd {l : ℕ} (hodd : Odd l) (k : Fin l) : Fin l :=
  if h0 : k.1 = 0 then k
  else if h1 : k.1 % 2 = 1 then ⟨k.1 + 1, by rcases hodd with ⟨r, rfl⟩; omega⟩
  else ⟨k.1 - 1, by omega⟩

private lemma pairOdd_val {l : ℕ} (hodd : Odd l) (k : Fin l) :
    (pairOdd hodd k).1 =
      if k.1 = 0 then 0 else if k.1 % 2 = 1 then k.1 + 1 else k.1 - 1 := by
  unfold pairOdd; split_ifs with h0 <;> simp [h0]

private lemma pairOdd_invol {l : ℕ} (hodd : Odd l) (k : Fin l) :
    pairOdd hodd (pairOdd hodd k) = k := by
  ext
  rw [pairOdd_val]
  by_cases h0 : k.1 = 0
  · have hv : (pairOdd hodd k).1 = 0 := by rw [pairOdd_val]; simp [h0]
    simp [hv, h0]
  · by_cases h1 : k.1 % 2 = 1
    · have hv : (pairOdd hodd k).1 = k.1 + 1 := by rw [pairOdd_val]; simp [h0, h1]
      have h3 : (k.1 + 1) % 2 ≠ 1 := by omega
      simp [hv, h3]
    · have hv : (pairOdd hodd k).1 = k.1 - 1 := by rw [pairOdd_val]; simp [h0, h1]
      have h2 : k.1 - 1 ≠ 0 := by omega
      have h3 : (k.1 - 1) % 2 = 1 := by omega
      rw [hv]; simp only [h2, h3, ↓reduceIte]; omega

private def pairOddPerm {l : ℕ} (hodd : Odd l) : Equiv.Perm (Fin l) :=
  ⟨pairOdd hodd, pairOdd hodd, pairOdd_invol hodd, pairOdd_invol hodd⟩

/-- Block-diagonal skew-symmetric matrix of odd size `l` over `K`, with zero row/column `0` and
`2 × 2` diagonal blocks `[[0, 1], [-1, 0]]` ($J_2$) along adjacent pairs `(2k + 1, 2k + 2)`. -/
def skewOdd {l : ℕ} (hodd : Odd l) : Matrix (Fin l) (Fin l) K :=
  Matrix.of fun a b ↦
    if a.1 = 0 ∨ b.1 = 0 then 0
    else if b = pairOdd hodd a then (if a.1 % 2 = 1 then 1 else -1) else 0

/-- Row `0` of `skewOdd K hodd` is identically zero. -/
@[simp]
theorem skewOdd_apply_zero_left {l : ℕ} (hodd : Odd l) (hl : 0 < l) (b : Fin l) :
    skewOdd K hodd ⟨0, hl⟩ b = 0 := by
  simp [skewOdd]

/-- Column `0` of `skewOdd K hodd` is identically zero. -/
@[simp]
theorem skewOdd_apply_zero_right {l : ℕ} (hodd : Odd l) (hl : 0 < l) (a : Fin l) :
    skewOdd K hodd a ⟨0, hl⟩ = 0 := by
  simp [skewOdd]

/-- Every diagonal entry of `skewOdd K hodd` is `0` (in arbitrary characteristic). -/
theorem skewOdd_apply_self {l : ℕ} (hodd : Odd l) (a : Fin l) :
    skewOdd K hodd a a = 0 := by
  by_cases ha0 : a.1 = 0
  · simp [skewOdd, ha0]
  · have hne : a ≠ pairOdd hodd a := by
      intro h
      have hv := congrArg Fin.val h
      rw [pairOdd_val] at hv
      simp only [ha0, ↓reduceIte] at hv
      split_ifs at hv <;> omega
    simp [skewOdd, ha0, hne]

/-- `skewOdd K hodd` is skew-symmetric entrywise:
`skewOdd K hodd a b = -skewOdd K hodd b a`. -/
theorem skewOdd_skew {l : ℕ} (hodd : Odd l) (a b : Fin l) :
    skewOdd K hodd a b = -skewOdd K hodd b a := by
  simp only [skewOdd, Matrix.of_apply]
  by_cases hz : a.1 = 0 ∨ b.1 = 0
  · have hz' : b.1 = 0 ∨ a.1 = 0 := hz.symm
    simp [hz, hz']
  · have hz' : ¬ (b.1 = 0 ∨ a.1 = 0) := fun h ↦ hz h.symm
    simp only [hz, hz', ↓reduceIte]
    push Not at hz
    by_cases hab : b = pairOdd hodd a
    · subst hab
      have hmod : (pairOdd hodd a).1 % 2 = 1 ↔ a.1 % 2 ≠ 1 := by
        rw [pairOdd_val]; simp only [hz.1, ↓reduceIte]; split_ifs <;> omega
      simp only [pairOdd_invol, ↓reduceIte]
      by_cases h1 : a.1 % 2 = 1
      · have hnot : ¬ (pairOdd hodd a).1 % 2 = 1 := by rw [hmod]; omega
        simp [h1, hnot]
      · simp [h1, hmod.mpr h1]
    · have hba : a ≠ pairOdd hodd b := fun h ↦ hab (by rw [h, pairOdd_invol])
      simp [hab, hba]

/-- Matrix-level skew-symmetry of `skewOdd`: `(skewOdd K hodd)ᵀ = -skewOdd K hodd`. -/
theorem skewOdd_transpose {l : ℕ} (hodd : Odd l) :
    (skewOdd K hodd)ᵀ = -skewOdd K hodd := by
  ext a b
  exact skewOdd_skew K hodd b a

/-- Entrywise formula for the square of `skewOdd K hodd`: zero on row `0`, `-1` on nonzero
diagonal entries, and `0` off the diagonal. -/
theorem skewOdd_mul_self_apply {l : ℕ} (hodd : Odd l) (a c : Fin l) :
    (skewOdd K hodd * skewOdd K hodd) a c =
      if a.1 = 0 then 0 else if a = c then -1 else 0 := by
  simp only [Matrix.mul_apply, skewOdd, Matrix.of_apply]
  by_cases ha0 : a.1 = 0
  · simp [ha0]
  · simp only [ha0, ↓reduceIte]
    rw [Finset.sum_eq_single (pairOdd hodd a)]
    · have hpa0 : (pairOdd hodd a).1 ≠ 0 := by
        rw [pairOdd_val]; simp only [ha0, ↓reduceIte]; split_ifs <;> omega
      simp only [hpa0, or_self, ↓reduceIte]
      by_cases hac : a = c
      · subst hac
        have hmod : (pairOdd hodd a).1 % 2 = 1 ↔ a.1 % 2 ≠ 1 := by
          rw [pairOdd_val]; simp only [ha0, ↓reduceIte]; split_ifs <;> omega
        simp only [ha0, or_self, pairOdd_invol, ↓reduceIte]
        by_cases h1 : a.1 % 2 = 1
        · have hnot : ¬ (pairOdd hodd a).1 % 2 = 1 := by rw [hmod]; omega
          simp [h1, hnot]
        · simp [h1, hmod.mpr h1]
      · simp only [hac, ↓reduceIte]
        by_cases hc0 : c.1 = 0
        · simp [hc0]
        · have hne : c ≠ pairOdd hodd (pairOdd hodd a) := by
            rw [pairOdd_invol]; exact Ne.symm hac
          simp [hc0, hne]
    · intro b _ hne
      by_cases hb0 : b.1 = 0
      · simp [hb0]
      · simp [hb0, hne]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- For any field `K` and any odd `l`, `skewOdd K hodd` has determinant `0` (since row `0` is
identically zero). -/
theorem skewOdd_det_eq_zero {l : ℕ} (hodd : Odd l) :
    (skewOdd K hodd).det = 0 := by
  have hl : 0 < l := by rcases hodd with ⟨r, rfl⟩; omega
  exact Matrix.det_eq_zero_of_row_eq_zero ⟨0, hl⟩ fun b ↦ skewOdd_apply_zero_left K hodd hl b

/-- Even-size determinant separation witness over a characteristic-zero field `K` for even `p ≥ 2`:
with `pert = e₀ e₁ᵀ + e₁ e₀ᵀ`, `skewEven K heven` and `skewEven K heven + 2 • pert` are
nonsingular, while `skewEven K heven + 1 • pert` has determinant `0`. -/
theorem skewEven_witness_dets [CharZero K] {p : ℕ} (heven : Even p) (hp2 : 2 ≤ p) :
    let p0 : Fin p := ⟨0, by omega⟩
    let p1 : Fin p := ⟨1, by omega⟩
    let e0 : Fin p → K := Pi.single p0 1
    let e1 : Fin p → K := Pi.single p1 1
    let pert : Matrix (Fin p) (Fin p) K := Matrix.of fun k r ↦ e0 k * e1 r + e1 k * e0 r
    (skewEven K heven).det ≠ 0 ∧
      (skewEven K heven + (1 : K) • pert).det = 0 ∧
      (skewEven K heven + (2 : K) • pert).det ≠ 0 := by
  let p0 : Fin p := ⟨0, by omega⟩
  let p1 : Fin p := ⟨1, by omega⟩
  let e0 : Fin p → K := Pi.single p0 1
  let e1 : Fin p → K := Pi.single p1 1
  let pert : Matrix (Fin p) (Fin p) K := Matrix.of fun k r ↦ e0 k * e1 r + e1 k * e0 r
  refine ⟨skewEven_det_ne_zero K heven, ?_, ?_⟩
  · refine Matrix.det_eq_zero_of_row_eq_zero p1 fun r ↦ ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul,
      skewEven, Matrix.of_apply, Pi.single_apply, p1]
    have hpair1 : pairEven heven ⟨1, by omega⟩ = ⟨0, by omega⟩ :=
      Fin.ext (by rw [pairEven_val]; simp)
    rw [hpair1]
    by_cases hr0 : r = ⟨0, by omega⟩
    · subst hr0; simp
    · simp [hr0]
  · let diagB : Fin p → K := fun k ↦
      if k = p0 then 3 else if k = p1 then 1 else if k.1 % 2 = 0 then 1 else -1
    have hmat : skewEven K heven + (2 : K) • pert =
        Matrix.of fun k r : Fin p ↦ if r = pairEven heven k then diagB k else 0 := by
      ext k r
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, skewEven, pert,
        Matrix.of_apply, diagB, e0, e1, Pi.single_apply]
      by_cases hk0 : k = p0
      · subst hk0
        have hp01 : pairEven heven p0 = p1 := Fin.ext (by rw [pairEven_val]; simp [p0, p1])
        simp only [hp01]
        by_cases hr1 : r = p1
        · subst hr1; simp [p0, p1]; ring
        · have hne : p1 ≠ p0 := by intro h; have := congrArg Fin.val h; simp [p0, p1] at this
          simp [hr1, p0, p1, hne.symm]
      · by_cases hk1 : k = p1
        · subst hk1
          have hp10 : pairEven heven p1 = p0 := Fin.ext (by rw [pairEven_val]; simp [p0, p1])
          simp only [hp10]
          by_cases hr0 : r = p0
          · subst hr0; simp [p0, p1]; ring
          · have hne : p1 ≠ p0 := by intro h; have := congrArg Fin.val h; simp [p0, p1] at this
            simp [hr0, p0, p1, hne]
        · simp [hk0, hk1]
    rw [hmat]
    exact det_monomial_ne_zero (pairEvenPerm heven) diagB fun k ↦ by
      simp only [diagB]; split_ifs <;> norm_num

/-- Odd-size determinant separation witness over a characteristic-zero field `K` for odd `p ≥ 3`
and nonzero `a0 : K`: with `base = a0 • (e₀ e₀ᵀ)` and `pert = e₁ e₂ᵀ + e₂ e₁ᵀ`, the matrices
`skewOdd K hodd + 1 • base` and `skewOdd K hodd + 2 • (base + pert)` are nonsingular, while
`skewOdd K hodd + 1 • (base + pert)` has determinant `0`. -/
theorem skewOdd_witness_dets [CharZero K] {p : ℕ} (hodd : Odd p) (hp3 : 3 ≤ p)
    {a0 : K} (ha0 : a0 ≠ 0) :
    let p0 : Fin p := ⟨0, by omega⟩
    let p1 : Fin p := ⟨1, by omega⟩
    let p2 : Fin p := ⟨2, by omega⟩
    let e0 : Fin p → K := Pi.single p0 1
    let e1 : Fin p → K := Pi.single p1 1
    let e2 : Fin p → K := Pi.single p2 1
    let base : Matrix (Fin p) (Fin p) K := Matrix.of fun k r ↦ a0 * e0 k * e0 r
    let pert : Matrix (Fin p) (Fin p) K := Matrix.of fun k r ↦ e1 k * e2 r + e2 k * e1 r
    (skewOdd K hodd + (1 : K) • base).det ≠ 0 ∧
      (skewOdd K hodd + (1 : K) • (base + pert)).det = 0 ∧
      (skewOdd K hodd + (2 : K) • (base + pert)).det ≠ 0 := by
  let p0 : Fin p := ⟨0, by omega⟩
  let p1 : Fin p := ⟨1, by omega⟩
  let p2 : Fin p := ⟨2, by omega⟩
  let e0 : Fin p → K := Pi.single p0 1
  let e1 : Fin p → K := Pi.single p1 1
  let e2 : Fin p → K := Pi.single p2 1
  let base : Matrix (Fin p) (Fin p) K := Matrix.of fun k r ↦ a0 * e0 k * e0 r
  let pert : Matrix (Fin p) (Fin p) K := Matrix.of fun k r ↦ e1 k * e2 r + e2 k * e1 r
  refine ⟨?_, ?_, ?_⟩
  · let diagA : Fin p → K := fun k ↦ if k.1 = 0 then a0 else if k.1 % 2 = 1 then 1 else -1
    have hmat : skewOdd K hodd + (1 : K) • base =
        Matrix.of fun k r : Fin p ↦ if r = pairOdd hodd k then diagA k else 0 := by
      ext k r
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul, skewOdd, base,
        Matrix.of_apply, diagA, e0, Pi.single_apply]
      by_cases hk0 : k.1 = 0
      · have hkeq : k = p0 := Fin.ext hk0
        subst hkeq
        have hpair0 : pairOdd hodd p0 = p0 := Fin.ext (by rw [pairOdd_val]; simp [p0])
        simp only [hpair0]
        by_cases hr0 : r = p0
        · subst hr0; simp [p0]
        · simp [hr0, p0]
      · have hkne : k ≠ p0 := fun h ↦ hk0 (by simp [h, p0])
        by_cases hr0 : r.1 = 0
        · have hreq : r = p0 := Fin.ext hr0
          subst hreq
          have hne_pair : p0 ≠ pairOdd hodd k := by
            intro h; have := congrArg Fin.val h
            rw [pairOdd_val] at this; simp only [p0, hk0, ↓reduceIte] at this
            split_ifs at this; omega
          simp [hk0, hkne, hne_pair, p0]
        · simp [hk0, hr0, hkne]
    rw [hmat]
    exact det_monomial_ne_zero (pairOddPerm hodd) diagA fun k ↦ by
      simp only [diagA]; split_ifs <;> first | exact ha0 | norm_num
  · refine Matrix.det_eq_zero_of_row_eq_zero p2 fun r ↦ ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul, skewOdd,
      Matrix.of_apply, Pi.single_apply, p2]
    have hpair2 : pairOdd hodd ⟨2, by omega⟩ = ⟨1, by omega⟩ :=
      Fin.ext (by rw [pairOdd_val]; simp)
    rw [hpair2]
    by_cases hr1 : r = ⟨1, by omega⟩
    · subst hr1; simp
    · by_cases hr0 : r.1 = 0 <;> simp [hr0, hr1]
  · let diagB : Fin p → K := fun k ↦
      if k.1 = 0 then 2 * a0
      else if k = p1 then 3
      else if k = p2 then 1
      else if k.1 % 2 = 1 then 1 else -1
    have hmat : skewOdd K hodd + (2 : K) • (base + pert) =
        Matrix.of fun k r : Fin p ↦ if r = pairOdd hodd k then diagB k else 0 := by
      ext k r
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, skewOdd, base, pert,
        Matrix.of_apply, diagB, e0, e1, e2, Pi.single_apply]
      by_cases hk0 : k.1 = 0
      · have hkeq : k = p0 := Fin.ext hk0
        subst hkeq
        have hpair0 : pairOdd hodd p0 = p0 := Fin.ext (by rw [pairOdd_val]; simp [p0])
        simp only [hpair0]
        by_cases hr0 : r = p0
        · subst hr0; simp [p0, p1, p2]
        · simp [hr0, p0, p1, p2]
      · have hkne0 : k ≠ p0 := fun h ↦ hk0 (by simp [h, p0])
        by_cases hk1 : k = p1
        · subst hk1
          have hp12 : pairOdd hodd p1 = p2 := Fin.ext (by rw [pairOdd_val]; simp [p1, p2])
          simp only [hp12]
          by_cases hr2 : r = p2
          · subst hr2; simp [p0, p1, p2]; ring
          · by_cases hr0 : r.1 = 0 <;> simp [hr2, hr0, p0, p1, p2]
        · by_cases hk2 : k = p2
          · subst hk2
            have hp21 : pairOdd hodd p2 = p1 := Fin.ext (by rw [pairOdd_val]; simp [p1, p2])
            simp only [hp21]
            by_cases hr1 : r = p1
            · subst hr1; simp [p0, p1, p2]; ring
            · by_cases hr0 : r.1 = 0 <;> simp [hr1, hr0, p0, p1, p2]
          · by_cases hr0 : r.1 = 0
            · have hreq : r = p0 := Fin.ext hr0
              subst hreq
              have hne_pair : p0 ≠ pairOdd hodd k := by
                intro h; have := congrArg Fin.val h
                rw [pairOdd_val] at this; simp only [p0, hk0, ↓reduceIte] at this
                split_ifs at this; omega
              simp [hk0, hkne0, hk1, hk2, hne_pair, p0]
            · simp [hk0, hr0, hkne0, hk1, hk2]
    rw [hmat]
    exact det_monomial_ne_zero (pairOddPerm hodd) diagB fun k ↦ by
      simp only [diagB]; split_ifs <;> first | exact mul_ne_zero two_ne_zero ha0 | norm_num

end SkewMatrices

/-! ### Section 3: Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete integer witness for `det_monomial_ne_zero`: the anti-diagonal `2 × 2` monomial matrix
over `ℤ` with swap permutation `Equiv.swap 0 1` and nonzero weights `(2, -3)` has nonzero
determinant. -/
theorem det_monomial_ne_zero_witness_int :
    (Matrix.of fun a b : Fin 2 ↦
      if b = Equiv.swap (0 : Fin 2) 1 a then (if a = 0 then (2 : ℤ) else -3) else 0).det ≠ 0 :=
  det_monomial_ne_zero (Equiv.swap (0 : Fin 2) 1)
    (fun a ↦ if a = 0 then (2 : ℤ) else -3)
    (fun a ↦ by fin_cases a <;> decide)

/-- Concrete witness for `diagramSymmetry_B_eq_id` at rank `2`: the identity belongs to
`(DynkinType.B 2).diagramSymmetry` and is its unique element. -/
theorem diagramSymmetry_B_two_witness :
    (1 : Equiv.Perm (Fin (DynkinType.B 2).rank)) ∈ (DynkinType.B 2).diagramSymmetry ∧
      ∀ σ ∈ (DynkinType.B 2).diagramSymmetry, σ = 1 :=
  ⟨one_mem _, fun σ hσ ↦ diagramSymmetry_B_eq_id (l := 2) (by decide) σ hσ⟩

/-- Concrete witness for `skewOfStrict` at `l = 2` over `ℚ`: lifting the constant coordinate `1`
recovers `skewEven ℚ (by decide : Even 2)` with entries `(0, 0) = 0`, `(0, 1) = 1`, `(1, 0) = -1`,
and `(1, 1) = 0`. -/
theorem skewOfStrict_two_witness :
    let J : Matrix (Fin 2) (Fin 2) ℚ := skewOfStrict ℚ (fun _ ↦ (1 : ℚ))
    J 0 0 = 0 ∧ J 0 1 = 1 ∧ J 1 0 = -1 ∧ J 1 1 = 0 ∧
      J = skewEven ℚ (by decide : Even 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact skewOfStrict_apply_self ℚ _ 0
  · exact skewOfStrict_apply_lt ℚ (fun _ ↦ (1 : ℚ)) (by decide : (0 : Fin 2) < 1)
  · exact skewOfStrict_apply_gt ℚ (fun _ ↦ (1 : ℚ)) (by decide : (0 : Fin 2) < 1)
  · exact skewOfStrict_apply_self ℚ _ 1
  · ext a b
    fin_cases a <;> fin_cases b
    · exact (skewOfStrict_apply_self ℚ _ 0).trans (skewEven_apply_self ℚ _ 0).symm
    · exact (skewOfStrict_apply_lt ℚ _ (by decide : (0 : Fin 2) < 1)).trans
        (by simpa using (skewEven_apply_zero ℚ (by decide : Even 2) (by decide) (1 : Fin 2)).symm)
    · exact (skewOfStrict_apply_gt ℚ _ (by decide : (0 : Fin 2) < 1)).trans
        (by simpa using (skewEven_apply_one ℚ (by decide : Even 2) (by decide) (0 : Fin 2)).symm)
    · exact (skewOfStrict_apply_self ℚ _ 1).trans (skewEven_apply_self ℚ _ 1).symm

/-- Concrete witness for `skewEven` and `skewEven_witness_dets` at `l = 2` over `ℚ`. -/
theorem skewEven_two_witness :
    let h2 : Even 2 := by decide
    let J : Matrix (Fin 2) (Fin 2) ℚ := skewEven ℚ h2
    let e0 : Fin 2 → ℚ := Pi.single (0 : Fin 2) 1
    let e1 : Fin 2 → ℚ := Pi.single (1 : Fin 2) 1
    let pert : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun k r ↦ e0 k * e1 r + e1 k * e0 r
    J 0 1 = 1 ∧ J 1 0 = -1 ∧ J * J = -(1 : Matrix (Fin 2) (Fin 2) ℚ) ∧
      J.det ≠ 0 ∧ (J + (1 : ℚ) • pert).det = 0 ∧ (J + (2 : ℚ) • pert).det ≠ 0 := by
  have h2 : Even 2 := by decide
  have hw := skewEven_witness_dets ℚ h2 (by decide : 2 ≤ 2)
  refine ⟨?_, ?_, skewEven_mul_self ℚ h2, hw.1, hw.2.1, hw.2.2⟩
  · simpa using skewEven_apply_zero ℚ h2 (by decide) (1 : Fin 2)
  · simpa using skewEven_apply_one ℚ h2 (by decide) (0 : Fin 2)

/-- Concrete witness for `skewOdd` and `skewOdd_witness_dets` at `l = 3` over `ℚ` with `a0 = 1`. -/
theorem skewOdd_three_witness :
    let h3 : Odd 3 := by decide
    let W : Matrix (Fin 3) (Fin 3) ℚ := skewOdd ℚ h3
    let e0 : Fin 3 → ℚ := Pi.single (0 : Fin 3) 1
    let e1 : Fin 3 → ℚ := Pi.single (1 : Fin 3) 1
    let e2 : Fin 3 → ℚ := Pi.single (2 : Fin 3) 1
    let base : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun k r ↦ (1 : ℚ) * e0 k * e0 r
    let pert : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun k r ↦ e1 k * e2 r + e2 k * e1 r
    W 0 1 = 0 ∧ W 1 0 = 0 ∧ W 1 2 = 1 ∧ W 2 1 = -1 ∧ W.det = 0 ∧
      (W + (1 : ℚ) • base).det ≠ 0 ∧
      (W + (1 : ℚ) • (base + pert)).det = 0 ∧
      (W + (2 : ℚ) • (base + pert)).det ≠ 0 := by
  have h3 : Odd 3 := by decide
  have hw := skewOdd_witness_dets ℚ h3 (by decide : 3 ≤ 3) (one_ne_zero : (1 : ℚ) ≠ 0)
  refine ⟨?_, ?_, ?_, ?_, skewOdd_det_eq_zero ℚ h3, hw.1, hw.2.1, hw.2.2⟩
  · exact skewOdd_apply_zero_left ℚ h3 (by decide) 1
  · exact skewOdd_apply_zero_right ℚ h3 (by decide) 1
  · have hp : pairOdd h3 1 = 2 := Fin.ext (by rw [pairOdd_val]; decide)
    simp [skewOdd, hp]
  · have hp : pairOdd h3 2 = 1 := Fin.ext (by rw [pairOdd_val]; decide)
    simp [skewOdd, hp]

end Witnesses

end TauCeti.PopovProof
