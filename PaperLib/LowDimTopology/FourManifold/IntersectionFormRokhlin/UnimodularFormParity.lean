/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Characteristic.VanDerBlij
public import TauCeti.LinearAlgebra.IntegralLattice.PosDef.EvenUnimodular

import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Order.Disjoint
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.IntegralLattice.Isometry.HyperbolicPlane
import TauCeti.LinearAlgebra.IntegralLattice.RankOne.Characteristic

/-!
# Unimodular Symmetric Intersection Forms, Parity, Wu Elements, and Stabilization

This module develops the foundational lattice-theoretic toolkit for symmetric unimodular
intersection forms of closed oriented smooth 4-manifolds and involutive automorphisms arising
from Akbulut corks, built directly on canonical `TauCeti.IntegralLattice` carriers under
standard Lean axioms.

## Main declarations

* `LowDimTopology.DehnWuHandle.IntersectionFormParity` and `formParity`: Type II (even) vs.
  Type I (odd) parity classification of integral symmetric bilinear forms, with invariance
  under isometry, negation, and orthogonal direct sums.
* `LowDimTopology.DehnWuHandle.signedSignature`: the signed signature
  `σ(L) = b₂⁺(L) - b₂⁻(L) ∈ ℤ`, with additivity under orthogonal sums, sign reversal under
  negation, definiteness characterizations, the rank bound `|σ(L)| ≤ rk(L)`, and the parity
  congruence `σ(L) ≡ rk(L) (mod 2)` for nondegenerate forms.
* `LowDimTopology.DehnWuHandle.IsCharacteristicWuElement`: characteristic (Wu) elements
  `w ∈ L` satisfying `Q(x, x) ≡ Q(x, w) (mod 2)` for all `x ∈ L`, proved equivalent to
  `TauCeti.IntegralLattice.IsCharacteristicVector`, together with existence and `2L`-coset
  uniqueness for unimodular forms and `mod 8` / `mod 16` shift congruences.
* `LowDimTopology.DehnWuHandle.vanDerBlij_characteristicSq_congr_signature_mod8` and
  `LowDimTopology.DehnWuHandle.evenUnimodularForm_signature_dvd_eight`: van der Blij's lemma
  `w² ≡ σ(L) (mod 8)`, divisibility `8 ∣ σ(L)` for even unimodular forms, evenness of the
  rank of every even unimodular form, divisibility `8 ∣ rk(L)` for definite even unimodular
  forms, and a non-unimodular sharpness witness (`⟨2⟩`).
* `LowDimTopology.DehnWuHandle.e8Lattice`, `evenUnimodularK3Lattice`,
  `evenUnimodular_isUnimodular_orthogonalSum_iff`, `evenUnimodular_isUnimodular_neg_iff`,
  `isEven_hyperbolicPlane`, and canonical 4-manifold intersection form invariants for `E₈`, `H`,
  `⟨±1⟩`, and the `K3` surface form `2(-E₈) ⊕ 3H` (even, unimodular, indefinite, rank 22,
  signature `-16`).
* `LowDimTopology.DehnWuHandle.oddStabilizationIsometry`,
  `oddStabilization_exists_isometry`, and `oddStabilization_finrank`: explicit integral lattice
  isometry `L ⊕ ⟨1⟩ ⊕ ⟨-1⟩ ≃ L ⊕ H` for any odd integral lattice `L` (containing a vector `v₀` of
  odd self-intersection), yielding `ℂP² # ℂP² # ℂP²̄ ≃ ℂP² # (S² × S²)` on intersection forms.
* `LowDimTopology.DehnWuHandle.IsLatticeInvolution`, `latticeInvolutionPosEigenspace`,
  `latticeInvolutionNegEigenspace`, and concrete Akbulut-style involution witnesses on `H`,
  `⟨1⟩ ⊕ ⟨1⟩`, and `E₈`: orthogonality and rational direct-sum decomposition of the `±1`
  eigenspaces, the index-two sublattice inclusion `2L ⊆ L₊ ⊕ L₋`, and preservation of
  characteristic Wu elements.

## References

* J. Milnor and D. Husemoller, *Symmetric Bilinear Forms*, Springer, 1973.
* R. E. Gompf and A. I. Stipsicz, *4-Manifolds and Kirby Calculus*, AMS, 1999.
* A. Scorpan, *The Wild World of 4-Manifolds*, AMS, 2005.
-/

public section

open TauCeti TauCeti.IntegralLattice

namespace LowDimTopology.DehnWuHandle

universe u v w

variable {V : Type u} [AddCommGroup V] [Module ℚ V]
variable {W : Type v} [AddCommGroup W] [Module ℚ W]
variable {U : Type w} [AddCommGroup U] [Module ℚ U]

/-! ## Section 1: Parity classification and signed signature -/

/-- The parity type of a symmetric integral bilinear form: Type II (`even`) when every lattice
vector has even self-intersection, and Type I (`odd`) otherwise. -/
inductive IntersectionFormParity
  | even
  | odd
  deriving DecidableEq

/-- The parity classification (`even` for Type II, `odd` for Type I) of an integral lattice. -/
noncomputable def formParity (L : IntegralLattice V) : IntersectionFormParity := by
  classical
  exact if L.IsEven then IntersectionFormParity.even else IntersectionFormParity.odd

/-- An integral lattice has `even` parity if and only if it is an even lattice. -/
@[simp]
theorem formParity_eq_even_iff (L : IntegralLattice V) :
    formParity L = IntersectionFormParity.even ↔ L.IsEven := by
  classical
  unfold formParity
  split_ifs with h <;> simp [h]

/-- An integral lattice has `odd` parity if and only if it is not even. -/
@[simp]
theorem formParity_eq_odd_iff (L : IntegralLattice V) :
    formParity L = IntersectionFormParity.odd ↔ ¬ L.IsEven := by
  classical
  unfold formParity
  split_ifs with h <;> simp [h]

/-- An integral lattice is not even if and only if it contains a vector of odd norm. -/
theorem formParity_exists_odd_norm_iff (L : IntegralLattice V) :
    (∃ x : L, Odd (L.integralNorm x)) ↔ ¬ L.IsEven := by
  constructor
  · rintro ⟨x, hx⟩ heven
    rw [isEven_iff_forall_norm] at heven
    obtain ⟨z, hz⟩ := heven x
    have hnorm : L.integralNorm x = 2 * z := by
      have hcast : (L.integralNorm x : ℚ) = ((2 * z : ℤ) : ℚ) := by
        rw [L.integralNorm_cast, hz]
        push_cast
        rfl
      exact Int.cast_injective hcast
    exact (Int.not_even_iff_odd.mpr hx) ⟨z, by omega⟩
  · intro hnot
    by_contra hall
    push Not at hall
    apply hnot
    rw [isEven_iff_forall_norm]
    intro x
    exact (L.even_integralNorm_iff x).mp (hall x)

/-- Existence of a lattice vector of odd norm forces odd parity. -/
theorem formParity_eq_odd_of_odd_norm {L : IntegralLattice V} {x : L}
    (hx : Odd (L.integralNorm x)) : formParity L = IntersectionFormParity.odd := by
  rw [formParity_eq_odd_iff]
  exact (formParity_exists_odd_norm_iff L).mp ⟨x, hx⟩

/-- An orthogonal direct sum is even if and only if both summands are even. -/
theorem formParity_orthogonalSum_eq_even_iff (L : IntegralLattice V) (M : IntegralLattice W) :
    formParity (L.orthogonalSum M) = IntersectionFormParity.even ↔
      formParity L = IntersectionFormParity.even ∧
      formParity M = IntersectionFormParity.even := by
  simp only [formParity_eq_even_iff, isEven_orthogonalSum_iff]

/-- An orthogonal direct sum is odd if and only if at least one summand is odd. -/
theorem formParity_orthogonalSum_eq_odd_iff (L : IntegralLattice V) (M : IntegralLattice W) :
    formParity (L.orthogonalSum M) = IntersectionFormParity.odd ↔
      formParity L = IntersectionFormParity.odd ∨
      formParity M = IntersectionFormParity.odd := by
  simp only [formParity_eq_odd_iff, isEven_orthogonalSum_iff, not_and_or]

/-- Isometric integral lattices have the same parity. -/
theorem formParity_eq_of_isometry {L : IntegralLattice V} {M : IntegralLattice W}
    (e : Isometry L M) : formParity L = formParity M := by
  cases h : formParity L with
  | even =>
    symm
    rw [formParity_eq_even_iff]
    exact e.isEven_iff.mp ((formParity_eq_even_iff L).mp h)
  | odd =>
    symm
    rw [formParity_eq_odd_iff]
    intro hM
    exact ((formParity_eq_odd_iff L).mp h) (e.isEven_iff.mpr hM)

/-- Negating the bilinear form preserves the parity of an integral lattice. -/
@[simp]
theorem formParity_neg (L : IntegralLattice V) : formParity (-L) = formParity L := by
  cases h : formParity L with
  | even =>
    rw [formParity_eq_even_iff, isEven_neg_iff]
    exact (formParity_eq_even_iff L).mp h
  | odd =>
    rw [formParity_eq_odd_iff, isEven_neg_iff]
    exact (formParity_eq_odd_iff L).mp h

/-- The signed signature `σ(L) = b₂⁺(L) - b₂⁻(L)` of an integral lattice. -/
noncomputable def signedSignature (L : IntegralLattice V) : ℤ :=
  (L.sigPos : ℤ) - L.sigNeg

/-- Unfolding lemma for `signedSignature`. -/
theorem signedSignature_def (L : IntegralLattice V) :
    signedSignature L = (L.sigPos : ℤ) - L.sigNeg := by
  rfl

/-- The signed signature is additive under orthogonal direct sums. -/
@[simp]
theorem signedSignature_orthogonalSum (L : IntegralLattice V) (M : IntegralLattice W) :
    signedSignature (L.orthogonalSum M) = signedSignature L + signedSignature M := by
  simp only [signedSignature_def, sigPos_orthogonalSum, sigNeg_orthogonalSum]
  push_cast
  ring

/-- Negating the bilinear form negates the signed signature. -/
@[simp]
theorem signedSignature_neg (L : IntegralLattice V) :
    signedSignature (-L) = -signedSignature L := by
  simp only [signedSignature_def, IntegralLattice.sigPos_neg, IntegralLattice.sigNeg_neg]
  ring

/-- Isometric integral lattices have equal signed signatures. -/
theorem signedSignature_eq_of_isometry {L : IntegralLattice V} {M : IntegralLattice W}
    (e : Isometry L M) : signedSignature L = signedSignature M := by
  simp only [signedSignature_def, e.sigPos_eq, e.sigNeg_eq]

/-- A positive definite integral lattice has signed signature equal to its rank. -/
theorem signedSignature_of_isPosDef {L : IntegralLattice V} (hL : L.IsPosDef) :
    signedSignature L = (Module.finrank ℤ L : ℤ) := by
  have hsig := hL.signature_eq
  have hpos : L.sigPos = Module.finrank ℤ L := by
    simpa only [IntegralLattice.signature] using congrArg Prod.fst hsig
  have hneg : L.sigNeg = 0 := (L.isPosDef_iff_sigNull_eq_zero_and_sigNeg_eq_zero.mp hL).2
  rw [signedSignature_def, hpos, hneg]
  omega

/-- A negative definite integral lattice has signed signature equal to the negative of its rank. -/
theorem signedSignature_of_isNegDef {L : IntegralLattice V} (hL : L.IsNegDef) :
    signedSignature L = -(Module.finrank ℤ L : ℤ) := by
  have hpos : (-L).IsPosDef := (isPosDef_neg_iff L).mpr hL
  have h := signedSignature_of_isPosDef hpos
  rw [signedSignature_neg, finrank_neg] at h
  omega

/-- The absolute value of the signed signature never exceeds the lattice rank. -/
theorem abs_signedSignature_le_finrank (L : IntegralLattice V) :
    |signedSignature L| ≤ (Module.finrank ℤ L : ℤ) := by
  have hsum : L.sigPos + L.sigNull + L.sigNeg = Module.finrank ℤ L := by
    rw [L.finrank_carrier]
    exact L.signature_sum_eq_finrank
  rw [signedSignature_def, abs_le]
  omega

private theorem sigNull_eq_zero_of_nondegenerate {L : IntegralLattice V}
    (hnd : L.form.Nondegenerate) : L.sigNull = 0 := by
  have hnotdeg : ¬ L.IsDegenerate := by
    rw [L.isDegenerate_iff_not_nondegenerate]
    exact not_not.mpr hnd
  rw [L.isDegenerate_iff_sigNull_pos] at hnotdeg
  omega

/-- For any nondegenerate integral lattice, the signed signature and rank have the same parity. -/
theorem signedSignature_mod_two_eq_finrank_mod_two (L : IntegralLattice V) [L.IsNondegenerate] :
    signedSignature L ≡ (Module.finrank ℤ L : ℤ) [ZMOD 2] := by
  have hnull : L.sigNull = 0 := sigNull_eq_zero_of_nondegenerate L.form_nondegenerate
  have hsum : L.sigPos + L.sigNeg = Module.finrank ℤ L := by
    have h := L.signature_sum_eq_finrank
    rw [hnull, ← L.finrank_carrier] at h
    omega
  rw [signedSignature_def, Int.modEq_iff_dvd]
  exact ⟨L.sigNeg, by omega⟩

/-- For any unimodular integral lattice, the signed signature and rank have the same parity. -/
theorem signedSignature_mod_two_eq_finrank_mod_two_of_isUnimodular {L : IntegralLattice V}
    (hL : L.IsUnimodular) : signedSignature L ≡ (Module.finrank ℤ L : ℤ) [ZMOD 2] := by
  have : L.IsNondegenerate := ⟨hL.nondegenerate⟩
  exact signedSignature_mod_two_eq_finrank_mod_two L

/-! ## Section 2: Characteristic Wu elements -/

/-- A lattice element `w ∈ L` is a characteristic (Wu) element if
`L.integralForm x x ≡ L.integralForm x w [ZMOD 2]` for every `x ∈ L`. -/
def IsCharacteristicWuElement (L : IntegralLattice V) (w : L) : Prop :=
  ∀ x : L, L.integralForm x x ≡ L.integralForm x w [ZMOD 2]

/-- Unfolding lemma for `IsCharacteristicWuElement`. -/
theorem isCharacteristicWuElement_def (L : IntegralLattice V) (w : L) :
    IsCharacteristicWuElement L w ↔
      ∀ x : L, L.integralForm x x ≡ L.integralForm x w [ZMOD 2] := by
  rfl

/-- Characteristic Wu elements coincide with `TauCeti.IntegralLattice.IsCharacteristicVector`. -/
theorem isCharacteristicWuElement_iff_isCharacteristicVector (L : IntegralLattice V) (w : L) :
    IsCharacteristicWuElement L w ↔ L.IsCharacteristicVector w := by
  rw [isCharacteristicWuElement_def, L.isCharacteristicVector_iff]
  constructor
  · intro hw x
    have hx := hw x
    rw [L.integralNorm_apply, L.isSymm_integralForm.eq w x]
    exact hx.symm
  · intro hw x
    have hx := hw x
    rw [L.integralNorm_apply, L.isSymm_integralForm.eq w x] at hx
    exact hx.symm

/-- An integral lattice is even if and only if `0` is a characteristic Wu element. -/
theorem isEven_iff_isCharacteristicWuElement_zero (L : IntegralLattice V) :
    L.IsEven ↔ IsCharacteristicWuElement L 0 := by
  rw [isCharacteristicWuElement_iff_isCharacteristicVector]
  exact L.isEven_iff_isCharacteristicVector_zero

/-- Every unimodular integral lattice possesses at least one characteristic Wu element. -/
theorem exists_isCharacteristicWuElement {L : IntegralLattice V} (hL : L.IsUnimodular) :
    ∃ w : L, IsCharacteristicWuElement L w := by
  obtain ⟨w, hw⟩ := hL.exists_isCharacteristicVector
  exact ⟨w, (isCharacteristicWuElement_iff_isCharacteristicVector L w).mpr hw⟩

/-- Translating a characteristic Wu element by `2 • v` preserves the characteristic property. -/
@[simp]
theorem isCharacteristicWuElement_add_two_smul_iff (L : IntegralLattice V) (w v : L) :
    IsCharacteristicWuElement L (w + (2 : ℤ) • v) ↔ IsCharacteristicWuElement L w := by
  simp only [isCharacteristicWuElement_iff_isCharacteristicVector,
    isCharacteristicVector_add_two_smul_iff]

/-- In a unimodular lattice, the set of characteristic Wu elements is a single `2L`-coset. -/
theorem isCharacteristicWuElement_iff_exists_two_smul {L : IntegralLattice V}
    (hL : L.IsUnimodular) {w₀ : L} (hw₀ : IsCharacteristicWuElement L w₀) (w : L) :
    IsCharacteristicWuElement L w ↔ ∃ v : L, w = w₀ + (2 : ℤ) • v := by
  rw [isCharacteristicWuElement_iff_isCharacteristicVector]
  exact hL.isCharacteristicVector_iff
    ((isCharacteristicWuElement_iff_isCharacteristicVector L w₀).mp hw₀) w

/-- Negating a vector preserves whether it is a characteristic Wu element. -/
@[simp]
theorem isCharacteristicWuElement_neg_iff (L : IntegralLattice V) (w : L) :
    IsCharacteristicWuElement L (-w) ↔ IsCharacteristicWuElement L w := by
  simp only [isCharacteristicWuElement_iff_isCharacteristicVector,
    isCharacteristicVector_neg_iff]

/-- Characteristic Wu elements of an orthogonal direct sum correspond to pairs of characteristic
Wu elements of the summands. -/
theorem isCharacteristicWuElement_orthogonalSum_iff (L : IntegralLattice V)
    (M : IntegralLattice W) (w : L.orthogonalSum M) :
    IsCharacteristicWuElement (L.orthogonalSum M) w ↔
      IsCharacteristicWuElement L (orthogonalSumFst L M w) ∧
      IsCharacteristicWuElement M (orthogonalSumSnd L M w) := by
  simp only [isCharacteristicWuElement_iff_isCharacteristicVector,
    isCharacteristicVector_orthogonalSum_iff]

/-- Lattice isometries preserve and reflect characteristic Wu elements. -/
theorem isCharacteristicWuElement_isometry_iff {L : IntegralLattice V} {M : IntegralLattice W}
    (e : Isometry L M) (w : L) :
    IsCharacteristicWuElement M (e.carrierEquiv w) ↔ IsCharacteristicWuElement L w := by
  simp only [isCharacteristicWuElement_iff_isCharacteristicVector, e.isCharacteristicVector_iff]

/-- If `w₂ - w₁ = 2 • v` and `w₁` is characteristic, then `w₂² ≡ w₁² (mod 8)`. -/
theorem characteristicWu_sq_modEq_eight_of_sub_two_smul {L : IntegralLattice V} {w₁ w₂ v : L}
    (hw₁ : IsCharacteristicWuElement L w₁) (hsub : w₂ - w₁ = (2 : ℤ) • v) :
    L.integralNorm w₂ ≡ L.integralNorm w₁ [ZMOD 8] := by
  have hw₂ : w₂ = w₁ + (2 : ℤ) • v := eq_add_of_sub_eq' hsub
  rw [hw₂]
  exact ((isCharacteristicWuElement_iff_isCharacteristicVector L w₁).mp
    hw₁).integralNorm_add_two_smul_modEq v

/-- Any two characteristic Wu elements of a unimodular lattice have norms congruent modulo 8. -/
theorem characteristicWu_sq_modEq_eight_of_isUnimodular {L : IntegralLattice V}
    (hL : L.IsUnimodular) {w₁ w₂ : L}
    (h₁ : IsCharacteristicWuElement L w₁) (h₂ : IsCharacteristicWuElement L w₂) :
    L.integralNorm w₁ ≡ L.integralNorm w₂ [ZMOD 8] :=
  hL.characteristicVector_integralNorm_modEq
    ((isCharacteristicWuElement_iff_isCharacteristicVector L w₁).mp h₁)
    ((isCharacteristicWuElement_iff_isCharacteristicVector L w₂).mp h₂)

/-- Shifting a characteristic Wu element by `4 • v` with `v` of even norm leaves its norm
invariant modulo 16. -/
theorem characteristicWu_sq_add_four_smul_modEq_sixteen {L : IntegralLattice V} {w v : L}
    (hw : IsCharacteristicWuElement L w) (hv : Even (L.integralNorm v)) :
    L.integralNorm (w + (4 : ℤ) • v) ≡ L.integralNorm w [ZMOD 16] := by
  have hstep :
      L.integralNorm (w + (4 : ℤ) • v) =
        L.integralNorm w + 16 * L.integralNorm v + 8 * L.integralForm w v := by
    rw [L.integralNorm_add, L.integralNorm_zsmul, map_zsmul]
    norm_num
    ring
  rw [hstep, Int.modEq_iff_dvd]
  have hmod : L.integralForm v v ≡ L.integralForm v w [ZMOD 2] := hw v
  rw [L.isSymm_integralForm.eq v w] at hmod
  obtain ⟨k, hk⟩ : (2 : ℤ) ∣ L.integralForm w v - L.integralForm v v :=
    Int.modEq_iff_dvd.mp hmod
  obtain ⟨m, hm⟩ := hv
  have hq : L.integralNorm v = L.integralForm v v := L.integralNorm_apply v
  refine ⟨-(2 * m + m + k), ?_⟩
  linarith

/-! ## Section 3: van der Blij's lemma and signature divisibility by 8 -/

/-- **van der Blij's Lemma**: For every unimodular integral lattice `L` and every characteristic
Wu element `w ∈ L`, the self-intersection `w²` is congruent to the signed signature `σ(L)`
modulo 8. -/
theorem vanDerBlij_characteristicSq_congr_signature_mod8 {L : IntegralLattice V}
    (hL : L.IsUnimodular) {w : L} (hw : IsCharacteristicWuElement L w) :
    L.integralNorm w ≡ signedSignature L [ZMOD 8] := by
  have hvb := TauCeti.IntegralLattice.vanDerBlij L hL
    ((isCharacteristicWuElement_iff_isCharacteristicVector L w).mp hw)
  rw [signedSignature_def]
  exact hvb.symm

/-- Every even unimodular integral lattice has signed signature divisible by 8. -/
theorem evenUnimodularForm_signature_dvd_eight {L : IntegralLattice V}
    (hL : L.IsUnimodular) (heven : L.IsEven) :
    (8 : ℤ) ∣ signedSignature L := by
  rw [signedSignature_def]
  exact eight_dvd_sigPos_sub_sigNeg_of_isUnimodular L heven hL

/-- Every even unimodular integral lattice has even rank. -/
theorem evenUnimodularForm_finrank_even {L : IntegralLattice V}
    (hL : L.IsUnimodular) (heven : L.IsEven) : Even (Module.finrank ℤ L) := by
  have h8 : (8 : ℤ) ∣ signedSignature L := evenUnimodularForm_signature_dvd_eight hL heven
  have hmod2 : signedSignature L ≡ (Module.finrank ℤ L : ℤ) [ZMOD 2] :=
    signedSignature_mod_two_eq_finrank_mod_two_of_isUnimodular hL
  obtain ⟨q, hq⟩ := h8
  obtain ⟨r, hr⟩ := Int.modEq_iff_dvd.mp hmod2
  have h2dvd : (2 : ℤ) ∣ (Module.finrank ℤ L : ℤ) := ⟨4 * q + r, by omega⟩
  obtain ⟨m, hm⟩ := h2dvd
  exact ⟨m.toNat, by omega⟩

/-- Every positive definite even unimodular lattice has rank divisible by 8. -/
theorem evenUnimodularForm_posDef_finrank_dvd_eight {L : IntegralLattice V}
    (hL : L.IsUnimodular) (heven : L.IsEven) (hpos : L.IsPosDef) :
    8 ∣ Module.finrank ℤ L := by
  rw [L.finrank_carrier]
  exact eight_dvd_finrank_of_isEven_isUnimodular_isPosDef L heven hL hpos

/-- Every negative definite even unimodular lattice has rank divisible by 8. -/
theorem evenUnimodularForm_negDef_finrank_dvd_eight {L : IntegralLattice V}
    (hL : L.IsUnimodular) (heven : L.IsEven) (hneg : L.IsNegDef) :
    8 ∣ Module.finrank ℤ L := by
  have h8 := evenUnimodularForm_signature_dvd_eight hL heven
  rw [signedSignature_of_isNegDef hneg, dvd_neg] at h8
  exact Int.ofNat_dvd.mp h8

/-- Every odd unimodular lattice admits a nonzero characteristic Wu element `w` with
`w² ≡ σ(L) (mod 8)`. -/
theorem oddUnimodularForm_charSq_congr_sig_mod8 {L : IntegralLattice V}
    (hL : L.IsUnimodular) (hodd : formParity L = IntersectionFormParity.odd) :
    ∃ w : L, IsCharacteristicWuElement L w ∧ w ≠ 0 ∧
      L.integralNorm w ≡ signedSignature L [ZMOD 8] := by
  obtain ⟨w, hw⟩ := exists_isCharacteristicWuElement hL
  have hne : w ≠ 0 := by
    intro h0
    subst h0
    exact ((formParity_eq_odd_iff L).mp hodd)
      ((isEven_iff_isCharacteristicWuElement_zero L).mpr hw)
  exact ⟨w, hw, hne, vanDerBlij_characteristicSq_congr_signature_mod8 hL hw⟩

/-- Arithmetic form of van der Blij's lemma used in Rokhlin's theorem: `8 ∣ (w² - σ(L))`. -/
theorem vanDerBlij_eight_dvd_characteristicSq_sub_signature {L : IntegralLattice V}
    (hL : L.IsUnimodular) {w : L} (hw : IsCharacteristicWuElement L w) :
    (8 : ℤ) ∣ L.integralNorm w - signedSignature L :=
  Int.modEq_iff_dvd.mp (vanDerBlij_characteristicSq_congr_signature_mod8 hL hw).symm

/-- Sharpness witness for van der Blij's lemma: the non-unimodular even lattice `⟨2⟩` has
every vector characteristic, yet `w² ≢ σ(⟨2⟩) (mod 8)` for every `w`. -/
theorem vanDerBlij_sharpness_rankOne_two (w : rankOne 2) :
    IsCharacteristicWuElement (rankOne 2) w ∧
      ¬ (rankOne 2).integralNorm w ≡ signedSignature (rankOne 2) [ZMOD 8] := by
  refine ⟨(isCharacteristicWuElement_iff_isCharacteristicVector _ w).mpr
    (isCharacteristicVector_rankOne_two w), ?_⟩
  intro h
  rw [signedSignature_def] at h
  exact not_integralNorm_rankOne_two_modEq_signature w h

/-! ## Section 4: Canonical 4-manifold intersection forms (`E₈`, `H`, `⟨±1⟩`, `K3`) -/

/-- An orthogonal direct sum of integral lattices is unimodular if and only if both summands
are unimodular. -/
theorem evenUnimodular_isUnimodular_orthogonalSum_iff (L : IntegralLattice V)
    (M : IntegralLattice W) :
    (L.orthogonalSum M).IsUnimodular ↔ L.IsUnimodular ∧ M.IsUnimodular := by
  simp only [isUnimodular_iff_discriminant_eq_one, discriminant_orthogonalSum, mul_eq_one]

/-- Negating the bilinear form preserves unimodularity. -/
theorem evenUnimodular_isUnimodular_neg_iff (L : IntegralLattice V) :
    (-L).IsUnimodular ↔ L.IsUnimodular := by
  simp only [isUnimodular_iff_discriminant_eq_one, discriminant_neg]

/-- The positive definite `E₈` root lattice in `ℚ⁸`, realized as `e8PowLattice 1`. -/
noncomputable def e8Lattice : IntegralLattice (Fin 8 → ℚ) :=
  e8PowLattice 1

/-- Unfolding lemma for `e8Lattice`. -/
theorem e8Lattice_def : e8Lattice = e8PowLattice 1 := by
  rfl

/-- The `E₈` lattice is even (Type II). -/
theorem isEven_e8Lattice : e8Lattice.IsEven :=
  isEven_e8PowLattice 1

/-- The `E₈` lattice is unimodular. -/
theorem isUnimodular_e8Lattice : e8Lattice.IsUnimodular :=
  isUnimodular_e8PowLattice 1

/-- The `E₈` lattice is positive definite. -/
theorem isPosDef_e8Lattice : e8Lattice.IsPosDef :=
  isPosDef_e8PowLattice 1

/-- The `E₈` lattice has rank 8. -/
theorem finrank_e8Lattice : Module.finrank ℤ e8Lattice = 8 := by
  rw [e8Lattice_def]
  simpa only [mul_one] using finrank_e8PowLattice 1

/-- The `E₈` lattice has even parity. -/
@[simp]
theorem formParity_e8Lattice : formParity e8Lattice = IntersectionFormParity.even :=
  (formParity_eq_even_iff e8Lattice).mpr isEven_e8Lattice

/-- The `E₈` lattice has signed signature `+8`. -/
@[simp]
theorem signedSignature_e8Lattice : signedSignature e8Lattice = 8 := by
  rw [signedSignature_of_isPosDef isPosDef_e8Lattice, finrank_e8Lattice]
  rfl

/-- The hyperbolic plane `H` is unimodular. -/
theorem isUnimodular_hyperbolicPlane : hyperbolicPlane.IsUnimodular := by
  rw [isUnimodular_iff_discriminant_eq_one]
  exact hyperbolicPlane_discriminant

/-- The hyperbolic plane `H` is even (Type II). -/
theorem isEven_hyperbolicPlane : hyperbolicPlane.IsEven :=
  TauCeti.IntegralLattice.isEven_hyperbolicPlane

/-- The hyperbolic plane `H` has rank 2. -/
theorem finrank_hyperbolicPlane : Module.finrank ℤ hyperbolicPlane = 2 := by
  rw [hyperbolicPlane.finrank_carrier]
  simp

/-- The hyperbolic plane `H` has even parity. -/
@[simp]
theorem formParity_hyperbolicPlane :
    formParity hyperbolicPlane = IntersectionFormParity.even :=
  (formParity_eq_even_iff _).mpr isEven_hyperbolicPlane

/-- The hyperbolic plane `H` has signed signature `0`. -/
@[simp]
theorem signedSignature_hyperbolicPlane : signedSignature hyperbolicPlane = 0 := by
  have hsig := hyperbolicPlane_signature
  have hpos : hyperbolicPlane.sigPos = 1 := congrArg Prod.fst hsig
  have hneg : hyperbolicPlane.sigNeg = 1 := congrArg (fun p ↦ p.2.2) hsig
  rw [signedSignature_def, hpos, hneg]
  norm_num

/-- The positive rank-one form `⟨1⟩` (the intersection form of `ℂP²`) is unimodular. -/
theorem isUnimodular_rankOne_one : (rankOne 1).IsUnimodular := by
  rw [isUnimodular_rankOne_iff]
  exact isUnit_one

/-- The negative rank-one form `⟨-1⟩` (the intersection form of `ℂP²̄`) is unimodular. -/
theorem isUnimodular_rankOne_neg_one : (rankOne (-1)).IsUnimodular := by
  rw [isUnimodular_rankOne_iff]
  exact isUnit_one.neg

/-- The rank-one form `⟨1⟩` is odd (not even). -/
theorem not_isEven_rankOne_one : ¬ (rankOne 1).IsEven := by
  rw [isEven_rankOne_iff]
  decide

/-- The rank-one form `⟨-1⟩` is odd (not even). -/
theorem not_isEven_rankOne_neg_one : ¬ (rankOne (-1)).IsEven := by
  rw [isEven_rankOne_iff]
  decide

/-- The rank-one form `⟨1⟩` has odd parity. -/
@[simp]
theorem formParity_rankOne_one : formParity (rankOne 1) = IntersectionFormParity.odd :=
  (formParity_eq_odd_iff _).mpr not_isEven_rankOne_one

/-- The rank-one form `⟨-1⟩` has odd parity. -/
@[simp]
theorem formParity_rankOne_neg_one : formParity (rankOne (-1)) = IntersectionFormParity.odd :=
  (formParity_eq_odd_iff _).mpr not_isEven_rankOne_neg_one

/-- The rank-one form `⟨1⟩` has signed signature `+1`. -/
@[simp]
theorem signedSignature_rankOne_one : signedSignature (rankOne 1) = 1 := by
  rw [signedSignature_of_isPosDef (isPosDef_rankOne (by norm_num)), finrank_rankOne]
  rfl

/-- The rank-one form `⟨-1⟩` has signed signature `-1`. -/
@[simp]
theorem signedSignature_rankOne_neg_one : signedSignature (rankOne (-1)) = -1 := by
  rw [signedSignature_of_isNegDef (isNegDef_rankOne (by norm_num)), finrank_rankOne]
  rfl

/-- The intersection form `2(-E₈) ⊕ 3H` of a smooth `K3` surface. -/
noncomputable def evenUnimodularK3Lattice :
    IntegralLattice
      ((Fin 8 → ℚ) × ((Fin 8 → ℚ) × ((Fin 2 → ℚ) × ((Fin 2 → ℚ) × (Fin 2 → ℚ))))) :=
  (-e8Lattice).orthogonalSum
    ((-e8Lattice).orthogonalSum
      (hyperbolicPlane.orthogonalSum (hyperbolicPlane.orthogonalSum hyperbolicPlane)))

/-- Unfolding lemma for `evenUnimodularK3Lattice`. -/
theorem evenUnimodularK3Lattice_def :
    evenUnimodularK3Lattice =
      (-e8Lattice).orthogonalSum
        ((-e8Lattice).orthogonalSum
          (hyperbolicPlane.orthogonalSum (hyperbolicPlane.orthogonalSum hyperbolicPlane))) := by
  rfl

/-- The `K3` intersection form is even (Type II). -/
theorem isEven_evenUnimodularK3Lattice : evenUnimodularK3Lattice.IsEven := by
  rw [evenUnimodularK3Lattice_def]
  simp only [isEven_orthogonalSum_iff, isEven_neg_iff]
  exact ⟨isEven_e8Lattice, isEven_e8Lattice, isEven_hyperbolicPlane,
    isEven_hyperbolicPlane, isEven_hyperbolicPlane⟩

/-- The `K3` intersection form is unimodular. -/
theorem isUnimodular_evenUnimodularK3Lattice : evenUnimodularK3Lattice.IsUnimodular := by
  rw [evenUnimodularK3Lattice_def]
  simp only [evenUnimodular_isUnimodular_orthogonalSum_iff,
    evenUnimodular_isUnimodular_neg_iff]
  exact ⟨isUnimodular_e8Lattice, isUnimodular_e8Lattice, isUnimodular_hyperbolicPlane,
    isUnimodular_hyperbolicPlane, isUnimodular_hyperbolicPlane⟩

/-- The `K3` intersection form has rank 22. -/
theorem finrank_evenUnimodularK3Lattice : Module.finrank ℤ evenUnimodularK3Lattice = 22 := by
  rw [evenUnimodularK3Lattice_def]
  simp only [finrank_orthogonalSum, finrank_neg, finrank_e8Lattice, finrank_hyperbolicPlane]

/-- The `K3` intersection form has signed signature `-16`. -/
@[simp]
theorem signedSignature_evenUnimodularK3Lattice : signedSignature evenUnimodularK3Lattice =
    -16 := by
  rw [evenUnimodularK3Lattice_def]
  simp only [signedSignature_orthogonalSum, signedSignature_neg, signedSignature_e8Lattice,
    signedSignature_hyperbolicPlane]
  norm_num

/-- The `K3` intersection form is indefinite (`b₂⁺ = 3`, `b₂⁻ = 19`). -/
theorem isIndefinite_evenUnimodularK3Lattice : evenUnimodularK3Lattice.IsIndefinite := by
  rw [isIndefinite_iff_not_semidef, isPosSemidef_iff_sigNeg_eq_zero,
    isNegSemidef_iff_sigPos_eq_zero]
  have hsigH := hyperbolicPlane_signature
  have hposH : hyperbolicPlane.sigPos = 1 := congrArg Prod.fst hsigH
  have hnegH : hyperbolicPlane.sigNeg = 1 := congrArg (fun p ↦ p.2.2) hsigH
  have hposE8 : e8Lattice.sigPos = 8 := by
    have h := isPosDef_e8Lattice.signature_eq
    simpa only [IntegralLattice.signature, finrank_e8Lattice] using congrArg Prod.fst h
  have hnegE8 : e8Lattice.sigNeg = 0 :=
    (e8Lattice.isPosDef_iff_sigNull_eq_zero_and_sigNeg_eq_zero.mp isPosDef_e8Lattice).2
  rw [evenUnimodularK3Lattice_def]
  simp only [sigPos_orthogonalSum, sigNeg_orthogonalSum, IntegralLattice.sigPos_neg,
    IntegralLattice.sigNeg_neg, hposH, hnegH, hposE8, hnegE8]
  omega

/-- The signature of the `K3` lattice is divisible by 16 (realizing Rokhlin's theorem). -/
theorem sixteen_dvd_signedSignature_evenUnimodularK3Lattice :
    (16 : ℤ) ∣ signedSignature evenUnimodularK3Lattice := by
  rw [signedSignature_evenUnimodularK3Lattice]
  exact ⟨-1, by norm_num⟩

/-! ## Section 5: Odd stabilization splitting theorem (`L ⊕ ⟨1⟩ ⊕ ⟨-1⟩ ≃ L ⊕ H`) -/

private noncomputable def oddStabilizationFwdLin (L : IntegralLattice V) (v₀ : V) (k : ℤ) :
    (V × (ℚ × ℚ)) →ₗ[ℚ] (V × (Fin 2 → ℚ)) where
  toFun p :=
    (p.1 + (p.2.1 + p.2.2) • v₀,
      ![-L.form p.1 v₀ - (k : ℚ) * p.2.1 - ((k + 1 : ℤ) : ℚ) * p.2.2, p.2.1 + p.2.2])
  map_add' p q := by
    ext
    · simp only [Prod.fst_add, Prod.snd_add, add_smul]
      abel
    · rename_i i
      fin_cases i
      · change -L.form (p.1 + q.1) v₀ - (k : ℚ) * (p.2.1 + q.2.1) -
            ((k + 1 : ℤ) : ℚ) * (p.2.2 + q.2.2) =
          (-L.form p.1 v₀ - (k : ℚ) * p.2.1 - ((k + 1 : ℤ) : ℚ) * p.2.2) +
            (-L.form q.1 v₀ - (k : ℚ) * q.2.1 - ((k + 1 : ℤ) : ℚ) * q.2.2)
        simp only [map_add, LinearMap.add_apply]
        ring
      · change (p.2.1 + q.2.1) + (p.2.2 + q.2.2) = (p.2.1 + p.2.2) + (q.2.1 + q.2.2)
        ring
  map_smul' c p := by
    ext
    · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add, add_smul,
        smul_smul, smul_eq_mul]
    · rename_i i
      fin_cases i
      · change -L.form (c • p.1) v₀ - (k : ℚ) * (c * p.2.1) -
            ((k + 1 : ℤ) : ℚ) * (c * p.2.2) =
          c * (-L.form p.1 v₀ - (k : ℚ) * p.2.1 - ((k + 1 : ℤ) : ℚ) * p.2.2)
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring
      · change c * p.2.1 + c * p.2.2 = c * (p.2.1 + p.2.2)
        ring

private noncomputable def oddStabilizationInvLin (L : IntegralLattice V) (v₀ : V) (k : ℤ) :
    (V × (Fin 2 → ℚ)) →ₗ[ℚ] (V × (ℚ × ℚ)) where
  toFun q :=
    (q.1 - (q.2 1) • v₀,
      (L.form q.1 v₀ - (k : ℚ) * q.2 1 + q.2 0,
       -L.form q.1 v₀ + ((k + 1 : ℤ) : ℚ) * q.2 1 - q.2 0))
  map_add' p q := by
    ext
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul]
      abel
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, LinearMap.add_apply]
      ring
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, LinearMap.add_apply]
      ring
  map_smul' c q := by
    ext
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, smul_sub, smul_smul]
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, map_smul, LinearMap.smul_apply]
      ring
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, map_smul, LinearMap.smul_apply]
      ring

private theorem oddStabilization_left_inv (L : IntegralLattice V) {v₀ : V} {k : ℤ}
    (hv₀ : L.form v₀ v₀ = (2 * k + 1 : ℚ)) (p : V × (ℚ × ℚ)) :
    oddStabilizationInvLin L v₀ k (oddStabilizationFwdLin L v₀ k p) = p := by
  ext
  · simp only [oddStabilizationInvLin, oddStabilizationFwdLin, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_one, Matrix.cons_val_zero, add_sub_cancel_right]
  · simp only [oddStabilizationInvLin, oddStabilizationFwdLin, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, hv₀]
    push_cast
    ring
  · simp only [oddStabilizationInvLin, oddStabilizationFwdLin, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, hv₀]
    push_cast
    ring

private theorem oddStabilization_right_inv (L : IntegralLattice V) {v₀ : V} {k : ℤ}
    (hv₀ : L.form v₀ v₀ = (2 * k + 1 : ℚ)) (q : V × (Fin 2 → ℚ)) :
    oddStabilizationFwdLin L v₀ k (oddStabilizationInvLin L v₀ k q) = q := by
  ext
  · simp only [oddStabilizationFwdLin, oddStabilizationInvLin, LinearMap.coe_mk, AddHom.coe_mk]
    have hsum :
        (L.form q.1 v₀ - (k : ℚ) * q.2 1 + q.2 0) +
          (-L.form q.1 v₀ + ((k + 1 : ℤ) : ℚ) * q.2 1 - q.2 0) = q.2 1 := by
      push_cast
      ring
    rw [hsum, sub_add_cancel]
  · rename_i i
    fin_cases i
    · change -L.form (q.1 - (q.2 1) • v₀) v₀ -
          (k : ℚ) * (L.form q.1 v₀ - (k : ℚ) * q.2 1 + q.2 0) -
          ((k + 1 : ℤ) : ℚ) * (-L.form q.1 v₀ + ((k + 1 : ℤ) : ℚ) * q.2 1 - q.2 0) = q.2 0
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hv₀]
      push_cast
      ring
    · change (L.form q.1 v₀ - (k : ℚ) * q.2 1 + q.2 0) +
          (-L.form q.1 v₀ + ((k + 1 : ℤ) : ℚ) * q.2 1 - q.2 0) = q.2 1
      push_cast
      ring

private theorem oddStabilization_map_form (L : IntegralLattice V) {v₀ : V} {k : ℤ}
    (hv₀ : L.form v₀ v₀ = (2 * k + 1 : ℚ)) (p q : V × (ℚ × ℚ)) :
    (L.orthogonalSum hyperbolicPlane).form
        (oddStabilizationFwdLin L v₀ k p) (oddStabilizationFwdLin L v₀ k q) =
      (L.orthogonalSum ((rankOne 1).orthogonalSum (rankOne (-1)))).form p q := by
  simp only [orthogonalSum_form, LinearMap.BilinForm.prod_apply, hyperbolicPlane_form_apply,
    rankOne_form_apply, oddStabilizationFwdLin, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hv₀]
  rw [L.isSymm.eq v₀ q.1]
  push_cast
  ring

private theorem oddStabilization_fwd_mem_carrier (L : IntegralLattice V) {v₀ : L} (k : ℤ)
    {p : V × (ℚ × ℚ)}
    (hp : p ∈ (L.orthogonalSum ((rankOne 1).orthogonalSum (rankOne (-1)))).carrier) :
    oddStabilizationFwdLin L (v₀ : V) k p ∈ (L.orthogonalSum hyperbolicPlane).carrier := by
  simp only [orthogonalSum_carrier, Submodule.mem_prod, mem_rankOne_carrier_iff,
    mem_hyperbolicPlane_carrier_iff] at hp ⊢
  rcases hp with ⟨hp1, ⟨a, ha⟩, ⟨b, hb⟩⟩
  refine ⟨?_, ?_⟩
  · change p.1 + (p.2.1 + p.2.2) • (v₀ : V) ∈ L.carrier
    have hsmul : (p.2.1 + p.2.2) • (v₀ : V) = (a + b : ℤ) • (v₀ : V) := by
      rw [← ha, ← hb, ← Int.cast_add, Int.cast_smul_eq_zsmul ℚ]
    rw [hsmul]
    exact L.carrier.add_mem hp1 (L.carrier.smul_mem (a + b) v₀.2)
  · intro i
    fin_cases i
    · refine ⟨-L.integralForm ⟨p.1, hp1⟩ v₀ - k * a - (k + 1) * b, ?_⟩
      change ((-L.integralForm ⟨p.1, hp1⟩ v₀ - k * a - (k + 1) * b : ℤ) : ℚ) =
        -L.form p.1 (v₀ : V) - (k : ℚ) * p.2.1 - ((k + 1 : ℤ) : ℚ) * p.2.2
      rw [← ha, ← hb, ← L.integralForm_cast ⟨p.1, hp1⟩ v₀]
      push_cast
      ring
    · refine ⟨a + b, ?_⟩
      change ((a + b : ℤ) : ℚ) = p.2.1 + p.2.2
      rw [← ha, ← hb]
      push_cast
      rfl

private theorem oddStabilization_inv_mem_carrier (L : IntegralLattice V) {v₀ : L} (k : ℤ)
    {q : V × (Fin 2 → ℚ)}
    (hq : q ∈ (L.orthogonalSum hyperbolicPlane).carrier) :
    oddStabilizationInvLin L (v₀ : V) k q ∈
      (L.orthogonalSum ((rankOne 1).orthogonalSum (rankOne (-1)))).carrier := by
  simp only [orthogonalSum_carrier, Submodule.mem_prod, mem_rankOne_carrier_iff,
    mem_hyperbolicPlane_carrier_iff] at hq ⊢
  rcases hq with ⟨hq1, hq2⟩
  obtain ⟨u₀, hu₀⟩ := hq2 0
  obtain ⟨u₁, hu₁⟩ := hq2 1
  refine ⟨?_, ?_, ?_⟩
  · change q.1 - (q.2 1) • (v₀ : V) ∈ L.carrier
    have hsmul : (q.2 1) • (v₀ : V) = u₁ • (v₀ : V) := by
      rw [← hu₁, Int.cast_smul_eq_zsmul ℚ]
    rw [hsmul]
    exact L.carrier.sub_mem hq1 (L.carrier.smul_mem u₁ v₀.2)
  · refine ⟨L.integralForm ⟨q.1, hq1⟩ v₀ - k * u₁ + u₀, ?_⟩
    change ((L.integralForm ⟨q.1, hq1⟩ v₀ - k * u₁ + u₀ : ℤ) : ℚ) =
      L.form q.1 (v₀ : V) - (k : ℚ) * q.2 1 + q.2 0
    rw [← hu₀, ← hu₁, ← L.integralForm_cast ⟨q.1, hq1⟩ v₀]
    push_cast
    ring
  · refine ⟨-L.integralForm ⟨q.1, hq1⟩ v₀ + (k + 1) * u₁ - u₀, ?_⟩
    change ((-L.integralForm ⟨q.1, hq1⟩ v₀ + (k + 1) * u₁ - u₀ : ℤ) : ℚ) =
      -L.form q.1 (v₀ : V) + ((k + 1 : ℤ) : ℚ) * q.2 1 - q.2 0
    rw [← hu₀, ← hu₁, ← L.integralForm_cast ⟨q.1, hq1⟩ v₀]
    push_cast
    ring

private theorem odd_integralNorm_form_eq {L : IntegralLattice V} {v₀ : L} {k : ℤ}
    (hk : L.integralNorm v₀ = 2 * k + 1) :
    L.form (v₀ : V) (v₀ : V) = (2 * k + 1 : ℚ) := by
  have h1 : (L.integralNorm v₀ : ℚ) = L.form (v₀ : V) (v₀ : V) := by
    rw [L.integralNorm_cast, L.norm_apply]
  rw [← h1, hk]
  push_cast
  rfl

/-- **Odd Stabilization Splitting Isometry**: Given any vector `v₀ ∈ L` of odd norm
`L.integralNorm v₀ = 2k + 1`, there is an explicit integral lattice isometry
`L ⊕ (⟨1⟩ ⊕ ⟨-1⟩) ≃ L ⊕ H` mapping
`(y, (a, b)) ↦ (y + (a + b) • v₀, ![-L.form y v₀ - k·a - (k + 1)·b, a + b])`. -/
noncomputable def oddStabilizationIsometry (L : IntegralLattice V) {v₀ : L}
    (hv₀ : Odd (L.integralNorm v₀)) :
    Isometry
      (L.orthogonalSum ((rankOne 1).orthogonalSum (rankOne (-1))))
      (L.orthogonalSum hyperbolicPlane) := by
  let k : ℤ := (L.integralNorm v₀ - 1) / 2
  have hk : L.integralNorm v₀ = 2 * k + 1 := by
    rcases hv₀ with ⟨m, hm⟩
    dsimp only [k]
    omega
  have hform : L.form (v₀ : V) (v₀ : V) = (2 * k + 1 : ℚ) := odd_integralNorm_form_eq hk
  let e : (V × (ℚ × ℚ)) ≃ₗ[ℚ] (V × (Fin 2 → ℚ)) :=
    LinearEquiv.ofLinearMap (oddStabilizationFwdLin L (v₀ : V) k)
      (oddStabilizationInvLin L (v₀ : V) k)
      (LinearMap.ext (oddStabilization_right_inv L hform))
      (LinearMap.ext (oddStabilization_left_inv L hform))
  refine
    { toLinearEquiv := e
      map_app' := oddStabilization_map_form L hform
      map_carrier := ?_ }
  apply le_antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact oddStabilization_fwd_mem_carrier L k hp
  · intro q hq
    refine ⟨oddStabilizationInvLin L (v₀ : V) k q,
      oddStabilization_inv_mem_carrier L k hq, ?_⟩
    exact oddStabilization_right_inv L hform q

/-- Explicit forward evaluation formula for `oddStabilizationIsometry`. -/
theorem oddStabilizationIsometry_apply (L : IntegralLattice V) {v₀ : L}
    (hv₀ : Odd (L.integralNorm v₀)) {k : ℤ} (hk : L.integralNorm v₀ = 2 * k + 1)
    (y : V) (a b : ℚ) :
    oddStabilizationIsometry L hv₀ (y, (a, b)) =
      (y + (a + b) • (v₀ : V),
        ![-L.form y (v₀ : V) - (k : ℚ) * a - ((k + 1 : ℤ) : ℚ) * b, a + b]) := by
  have hk_eq : (L.integralNorm v₀ - 1) / 2 = k := by omega
  change oddStabilizationFwdLin L (v₀ : V) ((L.integralNorm v₀ - 1) / 2) (y, (a, b)) = _
  rw [hk_eq]
  rfl

/-- Explicit inverse evaluation formula for `oddStabilizationIsometry`. -/
theorem oddStabilizationIsometry_symm_apply (L : IntegralLattice V) {v₀ : L}
    (hv₀ : Odd (L.integralNorm v₀)) {k : ℤ} (hk : L.integralNorm v₀ = 2 * k + 1)
    (z : V) (u : Fin 2 → ℚ) :
    (oddStabilizationIsometry L hv₀).symm (z, u) =
      (z - (u 1) • (v₀ : V),
        (L.form z (v₀ : V) - (k : ℚ) * u 1 + u 0,
         -L.form z (v₀ : V) + ((k + 1 : ℤ) : ℚ) * u 1 - u 0)) := by
  apply EquivLike.injective (oddStabilizationIsometry L hv₀)
  rw [Isometry.apply_symm_apply, oddStabilizationIsometry_apply L hv₀ hk]
  exact (oddStabilization_right_inv L (odd_integralNorm_form_eq hk) (z, u)).symm

/-- **Odd Stabilization Splitting Theorem**: For any odd (Type I) integral lattice `L`,
`L ⊕ ⟨1⟩ ⊕ ⟨-1⟩` is isometric to `L ⊕ H`. -/
theorem oddStabilization_exists_isometry {L : IntegralLattice V} (hOdd : ¬ L.IsEven) :
    Nonempty
      (Isometry
        (L.orthogonalSum ((rankOne 1).orthogonalSum (rankOne (-1))))
        (L.orthogonalSum hyperbolicPlane)) := by
  obtain ⟨v₀, hv₀⟩ := (formParity_exists_odd_norm_iff L).mpr hOdd
  exact ⟨oddStabilizationIsometry L hv₀⟩

/-- Classical 4-manifold stabilization identity on intersection forms:
`ℂP² # ℂP² # ℂP²̄` and `ℂP² # (S² × S²)` have isometric intersection forms
`⟨1⟩ ⊕ (⟨1⟩ ⊕ ⟨-1⟩) ≃ ⟨1⟩ ⊕ H`. -/
theorem oddStabilization_hyperbolicPlane_rankOne_one :
    Nonempty
      (Isometry
        ((rankOne 1).orthogonalSum ((rankOne 1).orthogonalSum (rankOne (-1))))
        ((rankOne 1).orthogonalSum hyperbolicPlane)) :=
  oddStabilization_exists_isometry not_isEven_rankOne_one

/-- Stabilizing any integral lattice by `⟨1⟩ ⊕ ⟨-1⟩` always yields an odd (Type I) lattice. -/
@[simp]
theorem oddStabilization_formParity_eq_odd (L : IntegralLattice V) :
    formParity (L.orthogonalSum ((rankOne 1).orthogonalSum (rankOne (-1)))) =
      IntersectionFormParity.odd := by
  rw [formParity_orthogonalSum_eq_odd_iff, formParity_orthogonalSum_eq_odd_iff]
  right
  left
  exact formParity_rankOne_one

/-- Stabilizing by `⟨1⟩ ⊕ ⟨-1⟩` preserves and reflects unimodularity. -/
theorem oddStabilization_isUnimodular_iff (L : IntegralLattice V) :
    (L.orthogonalSum ((rankOne 1).orthogonalSum (rankOne (-1)))).IsUnimodular ↔ L.IsUnimodular := by
  simp only [evenUnimodular_isUnimodular_orthogonalSum_iff, isUnimodular_rankOne_one,
    isUnimodular_rankOne_neg_one, and_true]

/-- Stabilizing any integral lattice by `⟨1⟩ ⊕ ⟨-1⟩` yields an indefinite lattice. -/
theorem oddStabilization_isIndefinite (L : IntegralLattice V) :
    (L.orthogonalSum ((rankOne 1).orthogonalSum (rankOne (-1)))).IsIndefinite := by
  rw [isIndefinite_iff_not_semidef, isPosSemidef_iff_sigNeg_eq_zero,
    isNegSemidef_iff_sigPos_eq_zero]
  have hpos1 : (rankOne 1).sigPos = 1 :=
    congrArg Prod.fst (rankOne_signature_of_pos (by norm_num))
  have hnegm1 : (rankOne (-1)).sigNeg = 1 :=
    congrArg (fun p ↦ p.2.2) (rankOne_signature_of_neg (by norm_num))
  simp only [sigPos_orthogonalSum, sigNeg_orthogonalSum, hpos1, hnegm1]
  omega

/-- Stabilizing any integral lattice by `⟨1⟩ ⊕ ⟨-1⟩` preserves the signed signature. -/
theorem oddStabilization_signedSignature (L : IntegralLattice V) :
    signedSignature (L.orthogonalSum ((rankOne 1).orthogonalSum (rankOne (-1)))) =
      signedSignature L := by
  simp only [signedSignature_orthogonalSum, signedSignature_rankOne_one,
    signedSignature_rankOne_neg_one]
  ring

/-- Stabilizing any integral lattice by `⟨1⟩ ⊕ ⟨-1⟩` increases the rank by 2. -/
theorem oddStabilization_finrank (L : IntegralLattice V) :
    Module.finrank ℤ (L.orthogonalSum ((rankOne 1).orthogonalSum (rankOne (-1)))) =
      Module.finrank ℤ L + 2 := by
  simp only [finrank_orthogonalSum, finrank_rankOne]

/-! ## Section 6: Involutive isometries and Akbulut cork witnesses -/

/-- A lattice self-isometry `τ` is an involution if `τ ∘ τ = id`. -/
def IsLatticeInvolution (L : IntegralLattice V) (τ : Isometry L L) : Prop :=
  τ.trans τ = Isometry.refl L

/-- Unfolding lemma for `IsLatticeInvolution`. -/
theorem isLatticeInvolution_def (L : IntegralLattice V) (τ : Isometry L L) :
    IsLatticeInvolution L τ ↔ τ.trans τ = Isometry.refl L := by
  rfl

/-- A lattice isometry is an involution if and only if `τ (τ x) = x` for all `x ∈ V`. -/
theorem isLatticeInvolution_iff_forall_apply (L : IntegralLattice V) (τ : Isometry L L) :
    IsLatticeInvolution L τ ↔ ∀ x : V, τ (τ x) = x := by
  rw [isLatticeInvolution_def]
  constructor
  · intro h x
    have hx := DFunLike.congr_fun h x
    simpa only [Isometry.trans_apply, Isometry.refl_apply] using hx
  · intro h
    ext x
    simpa only [Isometry.trans_apply, Isometry.refl_apply] using h x

/-- A lattice isometry is an involution if and only if it equals its own inverse. -/
theorem isLatticeInvolution_iff_symm_eq_self (L : IntegralLattice V) (τ : Isometry L L) :
    IsLatticeInvolution L τ ↔ τ.symm = τ := by
  rw [isLatticeInvolution_iff_forall_apply]
  constructor
  · intro h
    ext x
    calc τ.symm x = τ.symm (τ (τ x)) := by rw [h x]
      _ = τ x := τ.symm_apply_apply (τ x)
  · intro h x
    calc τ (τ x) = τ (τ.symm x) := by rw [h]
      _ = x := τ.apply_symm_apply x

/-- In the multiplicative isometry group `O(L)`, involutions satisfy `τ * τ = 1`. -/
theorem isLatticeInvolution_iff_mul_self_eq_one (L : IntegralLattice V) (τ : Isometry L L) :
    IsLatticeInvolution L τ ↔ τ * τ = 1 := by
  rw [isLatticeInvolution_def, Isometry.mul_def, Isometry.one_def]

/-- Pointwise involution identity on the ambient rational vector space. -/
theorem IsLatticeInvolution.apply_apply {L : IntegralLattice V} {τ : Isometry L L}
    (hτ : IsLatticeInvolution L τ) (x : V) : τ (τ x) = x :=
  (isLatticeInvolution_iff_forall_apply L τ).mp hτ x

/-- Pointwise involution identity on the integral lattice carrier. -/
theorem IsLatticeInvolution.carrierEquiv_apply_apply {L : IntegralLattice V} {τ : Isometry L L}
    (hτ : IsLatticeInvolution L τ) (x : L) :
    τ.carrierEquiv (τ.carrierEquiv x) = x := by
  apply Subtype.ext
  rw [τ.coe_carrierEquiv_apply, τ.coe_carrierEquiv_apply]
  exact hτ.apply_apply (x : V)

/-- On a unimodular lattice, every self-isometry translates each characteristic Wu element
by an element of `2L`. -/
theorem isometry_characteristicWu_sub_exists_two_smul {L : IntegralLattice V}
    (hL : L.IsUnimodular) (τ : Isometry L L) {w : L}
    (hw : IsCharacteristicWuElement L w) :
    ∃ v : L, τ.carrierEquiv w - w = (2 : ℤ) • v := by
  have hτw : IsCharacteristicWuElement L (τ.carrierEquiv w) :=
    (isCharacteristicWuElement_isometry_iff τ w).mpr hw
  obtain ⟨v, hv⟩ := (isCharacteristicWuElement_iff_exists_two_smul hL hw (τ.carrierEquiv w)).mp hτw
  exact ⟨v, sub_eq_of_eq_add' hv⟩

/-- The `+1`-eigenspace `{x ∈ V | τ(x) = x}` of a lattice self-isometry `τ`. -/
def latticeInvolutionPosEigenspace {L : IntegralLattice V} (τ : Isometry L L) : Submodule ℚ V where
  carrier := {x : V | τ x = x}
  add_mem' {x y} hx hy := by
    change τ (x + y) = x + y
    rw [map_add, hx, hy]
  zero_mem' := map_zero τ
  smul_mem' c {x} hx := by
    change τ (c • x) = c • x
    rw [map_smul, hx]

/-- Membership criterion for the `+1`-eigenspace of a lattice involution. -/
@[simp]
theorem mem_latticeInvolutionPosEigenspace_iff {L : IntegralLattice V} (τ : Isometry L L)
    (x : V) : x ∈ latticeInvolutionPosEigenspace τ ↔ τ x = x := by
  rfl

/-- The `-1`-eigenspace `{x ∈ V | τ(x) = -x}` of a lattice self-isometry `τ`. -/
def latticeInvolutionNegEigenspace {L : IntegralLattice V} (τ : Isometry L L) : Submodule ℚ V where
  carrier := {x : V | τ x = -x}
  add_mem' {x y} hx hy := by
    change τ (x + y) = -(x + y)
    rw [map_add, hx, hy, neg_add]
  zero_mem' := by
    change τ 0 = -0
    simp only [map_zero, neg_zero]
  smul_mem' c {x} hx := by
    change τ (c • x) = -(c • x)
    rw [map_smul, hx, smul_neg]

/-- Membership criterion for the `-1`-eigenspace of a lattice involution. -/
@[simp]
theorem mem_latticeInvolutionNegEigenspace_iff {L : IntegralLattice V} (τ : Isometry L L)
    (x : V) : x ∈ latticeInvolutionNegEigenspace τ ↔ τ x = -x := by
  rfl

/-- The `+1` and `-1` eigenspaces of a lattice self-isometry are mutually orthogonal with
respect to `L.form`. -/
theorem latticeInvolution_eigenspaces_orthogonal {L : IntegralLattice V} (τ : Isometry L L)
    {x y : V} (hx : x ∈ latticeInvolutionPosEigenspace τ)
    (hy : y ∈ latticeInvolutionNegEigenspace τ) :
    L.form x y = 0 := by
  have h1 : L.form (τ x) (τ y) = L.form x y := τ.map_app x y
  rw [(mem_latticeInvolutionPosEigenspace_iff τ x).mp hx,
    (mem_latticeInvolutionNegEigenspace_iff τ y).mp hy, map_neg] at h1
  linarith

/-- The `+1` and `-1` eigenspaces of a lattice self-isometry intersect trivially. -/
theorem latticeInvolution_eigenspaces_disjoint {L : IntegralLattice V} (τ : Isometry L L) :
    Disjoint (latticeInvolutionPosEigenspace τ) (latticeInvolutionNegEigenspace τ) := by
  rw [Submodule.disjoint_def]
  intro x hxpos hxneg
  have hp : τ x = x := (mem_latticeInvolutionPosEigenspace_iff τ x).mp hxpos
  have hn : τ x = -x := (mem_latticeInvolutionNegEigenspace_iff τ x).mp hxneg
  have h2 : (2 : ℚ) • x = 0 := by
    rw [two_smul]
    calc x + x = τ x + -(-x) := by rw [hp, neg_neg]
      _ = τ x + (-τ x) := by rw [← hn]
      _ = 0 := add_neg_cancel (τ x)
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- For any lattice involution `τ`, `x + τ x` lies in the `+1`-eigenspace. -/
theorem latticeInvolution_add_apply_mem_posEigenspace {L : IntegralLattice V} {τ : Isometry L L}
    (hτ : IsLatticeInvolution L τ) (x : V) :
    x + τ x ∈ latticeInvolutionPosEigenspace τ := by
  rw [mem_latticeInvolutionPosEigenspace_iff, map_add, hτ.apply_apply, add_comm]

/-- For any lattice involution `τ`, `x - τ x` lies in the `-1`-eigenspace. -/
theorem latticeInvolution_sub_apply_mem_negEigenspace {L : IntegralLattice V} {τ : Isometry L L}
    (hτ : IsLatticeInvolution L τ) (x : V) :
    x - τ x ∈ latticeInvolutionNegEigenspace τ := by
  rw [mem_latticeInvolutionNegEigenspace_iff, map_sub, hτ.apply_apply, neg_sub]

/-- The `+1` and `-1` eigenspaces of a lattice involution span the ambient rational space `V`. -/
theorem latticeInvolution_eigenspaces_sup_eq_top {L : IntegralLattice V} {τ : Isometry L L}
    (hτ : IsLatticeInvolution L τ) :
    latticeInvolutionPosEigenspace τ ⊔ latticeInvolutionNegEigenspace τ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hpos : ((2 : ℚ)⁻¹) • (x + τ x) ∈ latticeInvolutionPosEigenspace τ :=
    (latticeInvolutionPosEigenspace τ).smul_mem _
      (latticeInvolution_add_apply_mem_posEigenspace hτ x)
  have hneg : ((2 : ℚ)⁻¹) • (x - τ x) ∈ latticeInvolutionNegEigenspace τ :=
    (latticeInvolutionNegEigenspace τ).smul_mem _
      (latticeInvolution_sub_apply_mem_negEigenspace hτ x)
  have hdecomp : ((2 : ℚ)⁻¹) • (x + τ x) + ((2 : ℚ)⁻¹) • (x - τ x) = x := by
    rw [← smul_add]
    have hsum : (x + τ x) + (x - τ x) = (2 : ℚ) • x := by
      rw [two_smul]
      abel
    rw [hsum, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  rw [← hdecomp]
  exact Submodule.add_mem_sup hpos hneg

/-- The `+1` and `-1` eigenspaces of a lattice involution form complementary subspaces of `V`. -/
theorem latticeInvolution_eigenspaces_isCompl {L : IntegralLattice V} {τ : Isometry L L}
    (hτ : IsLatticeInvolution L τ) :
    IsCompl (latticeInvolutionPosEigenspace τ) (latticeInvolutionNegEigenspace τ) :=
  ⟨latticeInvolution_eigenspaces_disjoint τ, by
    rw [codisjoint_iff, latticeInvolution_eigenspaces_sup_eq_top hτ]⟩

/-- Integral eigen-decomposition (`2L ⊆ L₊ ⊕ L₋`): for every `x ∈ L`, `2 • x` decomposes as
`(x + τ x) + (x - τ x)` with summands in `L ∩ V₊` and `L ∩ V₋`. -/
theorem latticeInvolution_two_smul_decomp {L : IntegralLattice V} {τ : Isometry L L}
    (hτ : IsLatticeInvolution L τ) (x : L) :
    (2 : ℤ) • (x : V) = ((x : V) + τ (x : V)) + ((x : V) - τ (x : V)) ∧
      ((x : V) + τ (x : V)) ∈ latticeInvolutionPosEigenspace τ ∧
      ((x : V) - τ (x : V)) ∈ latticeInvolutionNegEigenspace τ ∧
      ((x : V) + τ (x : V)) ∈ L.carrier ∧
      ((x : V) - τ (x : V)) ∈ L.carrier := by
  have hτx : τ (x : V) ∈ L.carrier := (τ.apply_mem_carrier_iff (x : V)).mpr x.2
  refine ⟨?_, latticeInvolution_add_apply_mem_posEigenspace hτ (x : V),
    latticeInvolution_sub_apply_mem_negEigenspace hτ (x : V),
    L.carrier.add_mem x.2 hτx, L.carrier.sub_mem x.2 hτx⟩
  rw [two_zsmul]
  abel

/-! ### Concrete Akbulut cork and 4-manifold involution witnesses -/

/-- The hyperbolic swap involution `(x₀, x₁) ↦ (x₁, x₀)` on `H`, modeling the homological
involution on `S² × S²` induced by swapping the two 2-sphere factors (Akbulut cork model). -/
noncomputable def corkInvolutionHyperbolicPlane : Isometry hyperbolicPlane hyperbolicPlane :=
  hyperbolicPlaneSwap

/-- Pointwise formula for `corkInvolutionHyperbolicPlane`. -/
@[simp]
theorem corkInvolutionHyperbolicPlane_apply (x : Fin 2 → ℚ) :
    corkInvolutionHyperbolicPlane x = ![x 1, x 0] :=
  hyperbolicPlaneSwap_apply x

/-- `corkInvolutionHyperbolicPlane` is an involutive isometry of `H`. -/
theorem isLatticeInvolution_corkInvolutionHyperbolicPlane :
    IsLatticeInvolution hyperbolicPlane corkInvolutionHyperbolicPlane := by
  rw [isLatticeInvolution_iff_forall_apply]
  intro x
  ext i
  fin_cases i <;> simp

/-- The `+1`-eigenspace of the hyperbolic swap involution is spanned by `(1, 1)`. -/
theorem corkInvolutionHyperbolicPlane_posEigenspace_eq_span :
    latticeInvolutionPosEigenspace corkInvolutionHyperbolicPlane =
      Submodule.span ℚ {![(1 : ℚ), 1]} := by
  apply le_antisymm
  · intro x hx
    rw [mem_latticeInvolutionPosEigenspace_iff, corkInvolutionHyperbolicPlane_apply] at hx
    have h01 : x 1 = x 0 := by
      have h := congrFun hx 0
      simpa using h
    rw [Submodule.mem_span_singleton]
    refine ⟨x 0, ?_⟩
    ext i
    fin_cases i <;> simp [h01]
  · rw [Submodule.span_singleton_le_iff_mem, mem_latticeInvolutionPosEigenspace_iff,
      corkInvolutionHyperbolicPlane_apply]
    ext i
    fin_cases i <;> simp

/-- The generator `(1, 1)` of the `+1`-eigenspace of the hyperbolic swap has norm `+2`. -/
theorem corkInvolutionHyperbolicPlane_posGen_norm :
    hyperbolicPlane.norm ![(1 : ℚ), 1] = 2 := by
  rw [hyperbolicPlane_norm_apply]
  norm_num

/-- The `-1`-eigenspace of the hyperbolic swap involution is spanned by `(1, -1)`. -/
theorem corkInvolutionHyperbolicPlane_negEigenspace_eq_span :
    latticeInvolutionNegEigenspace corkInvolutionHyperbolicPlane =
      Submodule.span ℚ {![(1 : ℚ), -1]} := by
  apply le_antisymm
  · intro x hx
    rw [mem_latticeInvolutionNegEigenspace_iff, corkInvolutionHyperbolicPlane_apply] at hx
    have h01 : x 1 = -x 0 := by
      have h := congrFun hx 0
      simpa using h
    rw [Submodule.mem_span_singleton]
    refine ⟨x 0, ?_⟩
    ext i
    fin_cases i <;> simp [h01]
  · rw [Submodule.span_singleton_le_iff_mem, mem_latticeInvolutionNegEigenspace_iff,
      corkInvolutionHyperbolicPlane_apply]
    ext i
    fin_cases i <;> simp

/-- The generator `(1, -1)` of the `-1`-eigenspace of the hyperbolic swap has norm `-2`. -/
theorem corkInvolutionHyperbolicPlane_negGen_norm :
    hyperbolicPlane.norm ![(1 : ℚ), -1] = -2 := by
  rw [hyperbolicPlane_norm_apply]
  norm_num

/-- The coordinate-swap involution `(x, y) ↦ (y, x)` on `⟨1⟩ ⊕ ⟨1⟩`. -/
noncomputable def corkInvolutionRankOneSwap :
    Isometry
      ((rankOne 1).orthogonalSum (rankOne 1))
      ((rankOne 1).orthogonalSum (rankOne 1)) :=
  Isometry.orthogonalSumComm (rankOne 1) (rankOne 1)

/-- Pointwise formula for `corkInvolutionRankOneSwap`. -/
@[simp]
theorem corkInvolutionRankOneSwap_apply (p : ℚ × ℚ) :
    corkInvolutionRankOneSwap p = (p.2, p.1) :=
  Isometry.orthogonalSumComm_apply _ _ p

/-- `corkInvolutionRankOneSwap` is an involutive isometry of `⟨1⟩ ⊕ ⟨1⟩`. -/
theorem isLatticeInvolution_corkInvolutionRankOneSwap :
    IsLatticeInvolution ((rankOne 1).orthogonalSum (rankOne 1)) corkInvolutionRankOneSwap := by
  rw [isLatticeInvolution_iff_forall_apply]
  intro p
  simp

/-- The `+1` and `-1` eigenspace generators `(1, 1)` and `(1, -1)` for the swap on `⟨1⟩ ⊕ ⟨1⟩`
both have norm `2`. -/
theorem corkInvolutionRankOneSwap_eigenGenerators :
    ((1 : ℚ), (1 : ℚ)) ∈ latticeInvolutionPosEigenspace corkInvolutionRankOneSwap ∧
      ((1 : ℚ), (-1 : ℚ)) ∈ latticeInvolutionNegEigenspace corkInvolutionRankOneSwap ∧
      ((rankOne 1).orthogonalSum (rankOne 1)).norm (1, 1) = 2 ∧
      ((rankOne 1).orthogonalSum (rankOne 1)).norm (1, -1) = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_latticeInvolutionPosEigenspace_iff, corkInvolutionRankOneSwap_apply]
  · rw [mem_latticeInvolutionNegEigenspace_iff, corkInvolutionRankOneSwap_apply]
    ext <;> norm_num
  · rw [norm_apply, orthogonalSum_form, LinearMap.BilinForm.prod_apply, rankOne_form_apply]
    norm_num
  · rw [norm_apply, orthogonalSum_form, LinearMap.BilinForm.prod_apply, rankOne_form_apply]
    norm_num

/-- The sign-negation involution `-id` on the `E₈` lattice. -/
noncomputable def corkInvolutionE8Neg : Isometry e8Lattice e8Lattice :=
  Isometry.neg e8Lattice

/-- Pointwise formula for `corkInvolutionE8Neg`. -/
@[simp]
theorem corkInvolutionE8Neg_apply (x : Fin 8 → ℚ) : corkInvolutionE8Neg x = -x :=
  Isometry.neg_apply e8Lattice x

/-- `corkInvolutionE8Neg` is an involutive isometry of `E₈`. -/
theorem isLatticeInvolution_corkInvolutionE8Neg :
    IsLatticeInvolution e8Lattice corkInvolutionE8Neg := by
  rw [isLatticeInvolution_iff_forall_apply]
  intro x
  simp

/-- The `+1`-eigenspace of `-id` on `E₈` is trivial (`⊥`). -/
theorem corkInvolutionE8Neg_posEigenspace_eq_bot :
    latticeInvolutionPosEigenspace corkInvolutionE8Neg = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [mem_latticeInvolutionPosEigenspace_iff, corkInvolutionE8Neg_apply] at hx
  rw [Submodule.mem_bot]
  ext i
  have hi : -(x i) = x i := congrFun hx i
  simp only [Pi.zero_apply]
  linarith

/-- The `-1`-eigenspace of `-id` on `E₈` is the entire ambient space (`⊤`). -/
theorem corkInvolutionE8Neg_negEigenspace_eq_top :
    latticeInvolutionNegEigenspace corkInvolutionE8Neg = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [mem_latticeInvolutionNegEigenspace_iff, corkInvolutionE8Neg_apply]

end LowDimTopology.DehnWuHandle
