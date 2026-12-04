/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shimura's Confluent Hypergeometric Functions on Hermitian Tube Domains

This module formalizes G. Shimura's generalized confluent hypergeometric integrals and functions on
the positive-definite Hermitian cone $P_r = \{g \in \mathrm{Herm}_r(\mathbb{C}) : g > 0\}$ for
general genus $r \ge 2$: real Euclidean coordinates of dimension $r^2$, $\mathrm{GL}_r(\mathbb{C})$
congruence covariance, Siegel's Hermitian Gamma factor $\Gamma_r(s)$ and entire reciprocal, tube
determinant powers and real congruence Jacobian $|\det h|^{2r}$, transformation laws of
$\xi_r(g, \beta, \alpha, \gamma)$ on `(r - 1 : ℝ) < (α + γ).re`, entire contiguity continuation of
$\omega_r$ to $\mathbb{C}^2$ (Shimura 1982, Theorem 3.1), functional equation in $(\alpha, \gamma)$
for $\beta > 0$ (Theorem 4.2), coupled $r = 2, 3$ realizations, and sharpness counterexamples.

## References
* G. Shimura, *Confluent hypergeometric functions on tube domains*, Math. Ann. 260 (1982), 269--302.
* G. Shimura, *Euler Products and Eisenstein Series*, CBMS 93, Amer. Math. Soc., 1997, Sec. 16.5.
-/
@[expose] public section
open Matrix MeasureTheory Topology Filter
open scoped BigOperators ComplexOrder
namespace NumberTheory.Automorphic.ConfluentSiegelIntegral

/-! ### 1. Hermitian Space of Real Dimension `r ^ 2`, Cone Action, and Trace Pairing -/

/-- Real Euclidean dimension `r ^ 2` of the space of `r × r` complex Hermitian matrices. -/
def hermRealDim (r : ℕ) : ℕ := r ^ 2
/-- Definitional evaluation `hermRealDim r = r ^ 2`. -/
theorem hermRealDim_apply (r : ℕ) : hermRealDim r = r ^ 2 := rfl
/-- The index type `Fin r × Fin r` of real Hermitian coordinates has cardinality `r ^ 2`. -/
theorem card_hermIndex_eq_hermRealDim (r : ℕ) : Fintype.card (Fin r × Fin r) = hermRealDim r := by
  simp [hermRealDim, sq]
/-- Real-coordinate parameterization `(Fin r × Fin r → ℝ) → Matrix (Fin r) (Fin r) ℂ`. -/
def hermFromCoords (r : ℕ) (u : Fin r × Fin r → ℝ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i j ↦ if i = j then (u (i, i) : ℂ)
    else if i < j then (u (i, j) : ℂ) + Complex.I * (u (j, i) : ℂ)
    else (u (j, i) : ℂ) - Complex.I * (u (i, j) : ℂ)
/-- Inverse real-coordinate extraction on `r × r` complex matrices. -/
def hermToCoords (r : ℕ) (X : Matrix (Fin r) (Fin r) ℂ) : Fin r × Fin r → ℝ :=
  fun p ↦ if p.1 = p.2 then (X p.1 p.1).re else if p.1 < p.2 then (X p.1 p.2).re else (X p.2 p.1).im
/-- Every matrix in the image of `hermFromCoords r` is Hermitian. -/
theorem isHermitian_hermFromCoords (r : ℕ) (u : Fin r × Fin r → ℝ) :
    (hermFromCoords r u).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, hermFromCoords, of_apply]
  by_cases hij : i = j
  · simp [hij]
  · by_cases hlt : i < j
    · simp [hij, Ne.symm hij, hlt, not_lt.mpr (le_of_lt hlt), sub_eq_add_neg]
    · simp [hij, Ne.symm hij, hlt, lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij), sub_eq_add_neg]
/-- Left inverse identity `hermToCoords r (hermFromCoords r u) = u`. -/
@[scoped simp] theorem hermToCoords_hermFromCoords (r : ℕ) (u : Fin r × Fin r → ℝ) :
    hermToCoords r (hermFromCoords r u) = u := by
  ext ⟨i, j⟩
  simp only [hermToCoords, hermFromCoords, of_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · by_cases hlt : i < j
    · simp [hij, hlt]
    · simp [hij, hlt, Ne.symm hij, lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)]
/-- Right inverse identity `hermFromCoords r (hermToCoords r X) = X` for Hermitian `X`. -/
theorem hermFromCoords_hermToCoords {r : ℕ} {X : Matrix (Fin r) (Fin r) ℂ}
    (hX : X.IsHermitian) : hermFromCoords r (hermToCoords r X) = X := by
  ext i j
  have hentry : star (X j i) = X i j := by
    simpa [conjTranspose_apply] using congr_fun (congr_fun hX.eq i) j
  have hre : (X j i).re = (X i j).re := by simpa using congr_arg Complex.re hentry
  have him : -(X j i).im = (X i j).im := by simpa using congr_arg Complex.im hentry
  simp only [hermFromCoords, hermToCoords, of_apply]
  by_cases hij : i = j
  · subst hij
    exact Complex.ext (by simp) (by simp [show (X i i).im = 0 by linarith])
  · by_cases hlt : i < j
    · simp only [hij, hlt, Ne.symm hij, not_lt.mpr (le_of_lt hlt), ↓reduceIte]
      exact Complex.ext (by simp) (by simp [← him])
    · simp only [hij, hlt, Ne.symm hij, lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij), ↓reduceIte]
      exact Complex.ext (by simp [hre]) (by simpa using him)
private lemma hermFromCoords_smul (r : ℕ) (c : ℝ) (u : Fin r × Fin r → ℝ) :
    hermFromCoords r (c • u) = (c : ℂ) • hermFromCoords r u := by
  ext i j
  simp only [hermFromCoords, of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_mul]
  split_ifs
  · ring
  · ring
  · ring
/-- `hermFromCoords r` maps `0` to `0`. -/
@[scoped simp] theorem hermFromCoords_zero (r : ℕ) : hermFromCoords r 0 = 0 := by
  simpa using hermFromCoords_smul r 0 0
/-- `hermFromCoords r` commutes with negation. -/
@[scoped simp] theorem hermFromCoords_neg (r : ℕ) (u : Fin r × Fin r → ℝ) :
    hermFromCoords r (-u) = -hermFromCoords r u := by
  simpa [neg_one_smul] using hermFromCoords_smul r (-1) u
/-- `hermFromCoords r` commutes with addition. -/
theorem hermFromCoords_add (r : ℕ) (u v : Fin r × Fin r → ℝ) :
    hermFromCoords r (u + v) = hermFromCoords r u + hermFromCoords r v := by
  ext i j
  simp only [hermFromCoords, of_apply, Pi.add_apply, Complex.ofReal_add, Matrix.add_apply]
  split_ifs
  · ring
  · ring
  · ring
/-- Real vector subspace `Herm_r(ℂ) ≤ M_r(ℂ)` of `r × r` Hermitian matrices. -/
def hermSubmodule (r : ℕ) : Submodule ℝ (Matrix (Fin r) (Fin r) ℂ) where
  carrier := {X | X.IsHermitian}
  zero_mem' := isHermitian_zero
  add_mem' ha hb := ha.add hb
  smul_mem' c X hX := by
    change ((c : ℂ) • X).IsHermitian
    unfold Matrix.IsHermitian
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hX.eq]
/-- Canonical `ℝ`-linear isomorphism `(Fin r × Fin r → ℝ) ≃ₗ[ℝ] hermSubmodule r`. -/
def hermCoordsEquiv (r : ℕ) : (Fin r × Fin r → ℝ) ≃ₗ[ℝ] hermSubmodule r where
  toFun u := ⟨hermFromCoords r u, isHermitian_hermFromCoords r u⟩
  map_add' u v := Subtype.ext (hermFromCoords_add r u v)
  map_smul' c u := Subtype.ext <| by
    change hermFromCoords r (c • u) = (c : ℂ) • hermFromCoords r u
    exact hermFromCoords_smul r c u
  invFun X := hermToCoords r X.1
  left_inv u := hermToCoords_hermFromCoords r u
  right_inv X := Subtype.ext (hermFromCoords_hermToCoords X.2)
/-- Coercion of `hermCoordsEquiv r u` equals `hermFromCoords r u`. -/
@[scoped simp] theorem coe_hermCoordsEquiv_apply (r : ℕ) (u : Fin r × Fin r → ℝ) :
    ((hermCoordsEquiv r u : hermSubmodule r) : Matrix (Fin r) (Fin r) ℂ) = hermFromCoords r u := rfl
/-- Explicit `ℝ`-basis of `hermSubmodule r` indexed by `Fin r × Fin r` of cardinality `r ^ 2`. -/
noncomputable def hermBasis (r : ℕ) : Module.Basis (Fin r × Fin r) ℝ (hermSubmodule r) :=
  (Pi.basisFun ℝ (Fin r × Fin r)).map (hermCoordsEquiv r)
/-- Coordinates of `hermBasis r` recover `hermToCoords r`. -/
theorem hermBasis_repr_apply (r : ℕ) (X : hermSubmodule r) (p : Fin r × Fin r) :
    (hermBasis r).repr X p = hermToCoords r X.1 p := rfl
/-- Real part `Re(det g)` of the determinant of an `r × r` complex matrix `g`. -/
noncomputable def detReal {r : ℕ} (g : Matrix (Fin r) (Fin r) ℂ) : ℝ := g.det.re
/-- Definitional unfolding of `detReal`. -/
theorem detReal_apply {r : ℕ} (g : Matrix (Fin r) (Fin r) ℂ) :
    detReal g = g.det.re := rfl
/-- The determinant of a Hermitian matrix coincides with `(detReal g : ℂ)`. -/
theorem coe_detReal_of_isHermitian {r : ℕ} {g : Matrix (Fin r) (Fin r) ℂ}
    (hg : g.IsHermitian) : (detReal g : ℂ) = g.det := by
  have h := congr_arg Complex.im (show star g.det = g.det by rw [← det_conjTranspose, hg.eq])
  simp only [Complex.star_def, Complex.conj_im] at h
  exact Complex.ext rfl (by simp [show g.det.im = 0 by linarith])
/-- Every positive-definite Hermitian matrix `g ∈ P_r` has strictly positive real determinant. -/
theorem detReal_pos_of_posDef {r : ℕ} {g : Matrix (Fin r) (Fin r) ℂ} (hg : g.PosDef) :
    0 < detReal g := by
  have hpos : (0 : ℂ) < g.det := hg.det_pos
  rw [Complex.lt_def] at hpos
  simpa [detReal] using hpos.1
/-- Every positive-definite Hermitian matrix `g ∈ P_r` has invertible determinant `IsUnit g.det`. -/
theorem isUnit_det_of_posDef {r : ℕ} {g : Matrix (Fin r) (Fin r) ℂ} (hg : g.PosDef) :
    IsUnit g.det := by
  rw [isUnit_iff_ne_zero, ← coe_detReal_of_isHermitian hg.isHermitian]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (detReal_pos_of_posDef hg))
/-- Hermitian congruence action `(h, g) ↦ hᴴ * g * h` on `r × r` complex matrices. -/
def hermCongr {r : ℕ} (h g : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ := hᴴ * g * h
/-- Identity congruence `hermCongr 1 g = g`. -/
@[scoped simp] theorem hermCongr_one {r : ℕ} (g : Matrix (Fin r) (Fin r) ℂ) :
    hermCongr 1 g = g := by simp [hermCongr]
/-- Associativity `hermCongr (h₁ * h₂) g = hermCongr h₂ (hermCongr h₁ g)` of congruence. -/
theorem hermCongr_mul {r : ℕ} (h₁ h₂ g : Matrix (Fin r) (Fin r) ℂ) :
    hermCongr (h₁ * h₂) g = hermCongr h₂ (hermCongr h₁ g) := by
  simp only [hermCongr, conjTranspose_mul, Matrix.mul_assoc]
/-- Congruence preserves Hermiticity `gᴴ = g`. -/
theorem isHermitian_hermCongr {r : ℕ} (h : Matrix (Fin r) (Fin r) ℂ)
    {g : Matrix (Fin r) (Fin r) ℂ} (hg : g.IsHermitian) : (hermCongr h g).IsHermitian := by
  unfold Matrix.IsHermitian hermCongr
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hg.eq, Matrix.mul_assoc]
/-- For `2 ≤ r`, congruence by `h ∈ GL_r(ℂ)` (`IsUnit h.det`) preserves `PosDef`. -/
theorem posDef_hermCongr {r : ℕ} (hr : 2 ≤ r) {h g : Matrix (Fin r) (Fin r) ℂ}
    (hg : g.PosDef) (hh : IsUnit h.det) : 4 ≤ hermRealDim r ∧ (hermCongr h g).PosDef :=
  ⟨by unfold hermRealDim
      nlinarith,
    hg.conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det h).mpr hh))⟩
/-- Real determinant scaling `detReal (hᴴ * g * h) = ‖det h‖² * detReal g` for Hermitian `g`. -/
theorem detReal_hermCongr {r : ℕ} (h : Matrix (Fin r) (Fin r) ℂ)
    {g : Matrix (Fin r) (Fin r) ℂ} (hg : g.IsHermitian) :
    detReal (hermCongr h g) = Complex.normSq h.det * detReal g := by
  have hdet : (hermCongr h g).det = (Complex.normSq h.det : ℂ) * (detReal g : ℂ) := by
    unfold hermCongr
    rw [det_mul, det_mul, det_conjTranspose, ← coe_detReal_of_isHermitian hg, Complex.star_def,
      mul_comm _ (detReal g : ℂ), mul_assoc, mul_comm _ h.det, Complex.mul_conj, mul_comm]
  simpa [detReal, ← Complex.ofReal_mul] using congr_arg Complex.re hdet
/-- Real trace pairing `Re(tr(β X))` on `r × r` complex matrices. -/
def hermTracePairing {r : ℕ} (β X : Matrix (Fin r) (Fin r) ℂ) : ℝ := (Matrix.trace (β * X)).re
/-- For Hermitian `β` and `X`, `tr(β X)` is real and equals `(hermTracePairing β X : ℂ)`. -/
theorem coe_hermTracePairing_of_isHermitian {r : ℕ} {β X : Matrix (Fin r) (Fin r) ℂ}
    (hβ : β.IsHermitian) (hX : X.IsHermitian) :
    (hermTracePairing β X : ℂ) = Matrix.trace (β * X) := by
  have hconj : star (Matrix.trace (β * X)) = Matrix.trace (β * X) := by
    rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hX.eq, hβ.eq, Matrix.trace_mul_comm]
  have h := congr_arg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at h
  exact Complex.ext rfl (by simp [show (Matrix.trace (β * X)).im = 0 by linarith])
/-- Symmetry `hermTracePairing β X = hermTracePairing X β` of the Hermitian trace pairing. -/
theorem hermTracePairing_symm {r : ℕ} (β X : Matrix (Fin r) (Fin r) ℂ) :
    hermTracePairing β X = hermTracePairing X β := by
  rw [hermTracePairing, hermTracePairing, Matrix.trace_mul_comm]
/-- Negation in the left argument of `hermTracePairing`. -/
@[scoped simp] theorem hermTracePairing_neg_left {r : ℕ} (β X : Matrix (Fin r) (Fin r) ℂ) :
    hermTracePairing (-β) X = -hermTracePairing β X := by simp [hermTracePairing]
/-- Negation in the right argument of `hermTracePairing`. -/
@[scoped simp] theorem hermTracePairing_neg_right {r : ℕ} (β X : Matrix (Fin r) (Fin r) ℂ) :
    hermTracePairing β (-X) = -hermTracePairing β X := by simp [hermTracePairing]
/-- Addition in the right argument of `hermTracePairing`. -/
theorem hermTracePairing_add_right {r : ℕ} (β X Y : Matrix (Fin r) (Fin r) ℂ) :
    hermTracePairing β (X + Y) = hermTracePairing β X + hermTracePairing β Y := by
  simp [hermTracePairing, mul_add]
/-- On Hermitian matrices `X`, `hermTracePairing X X` equals `∑ i, ∑ j, Complex.normSq (X i j)`. -/
theorem hermTracePairing_self_eq_sum_normSq {r : ℕ} {X : Matrix (Fin r) (Fin r) ℂ}
    (hX : X.IsHermitian) :
    hermTracePairing X X = ∑ i : Fin r, ∑ j : Fin r, Complex.normSq (X i j) := by
  unfold hermTracePairing Matrix.trace
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ((X * X) i i).re = _
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show X j i = (starRingEnd ℂ) (X i j) by
    simpa [conjTranspose_apply, Complex.star_def] using (congr_fun (congr_fun hX.eq j) i).symm,
    Complex.mul_conj, Complex.ofReal_re]
/-- Positive-definiteness of the Euclidean trace pairing on `Herm_r(ℂ)`. -/
theorem hermTracePairing_self_eq_zero_iff {r : ℕ} {X : Matrix (Fin r) (Fin r) ℂ}
    (hX : X.IsHermitian) : hermTracePairing X X = 0 ↔ X = 0 := by
  rw [hermTracePairing_self_eq_sum_normSq hX]
  refine ⟨fun hsum ↦ ?_, fun h0 ↦ by simp [h0]⟩
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg (X i j)).mp hsum
  ext i j
  exact Complex.normSq_eq_zero.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ Complex.normSq_nonneg (X i k)).mp
      (hall i (Finset.mem_univ i)) j (Finset.mem_univ j)
/-- Congruence adjointness `tr(β (hᴴ X h)) = tr((h β hᴴ) X)` for `hermTracePairing`. -/
theorem hermTracePairing_hermCongr {r : ℕ} (h β X : Matrix (Fin r) (Fin r) ℂ) :
    hermTracePairing β (hermCongr h X) = hermTracePairing (hermCongr hᴴ β) X := by
  unfold hermTracePairing hermCongr
  rw [conjTranspose_conjTranspose, ← Matrix.mul_assoc β, Matrix.trace_mul_comm _ h]
  simp only [Matrix.mul_assoc]
/-- Bundled genus-`r` Hermitian tube-cone pair `(g, β)`. -/
@[scoped ext]
structure HermitianConePair (r : ℕ) where
  /-- Interior Hermitian cone argument `g ∈ P_r`. -/
  coneMatrix : Matrix (Fin r) (Fin r) ℂ
  /-- Dual Hermitian Fourier matrix `β ∈ Herm_r(ℂ)`. -/
  fourierMatrix : Matrix (Fin r) (Fin r) ℂ
/-- Both matrices of `P` lie in the positive-definite Hermitian cone `P_r` of genus `2 ≤ r`. -/
def IsPosDefConePair {r : ℕ} (P : HermitianConePair r) : Prop :=
  2 ≤ r ∧ P.coneMatrix.PosDef ∧ P.fourierMatrix.PosDef
/-- `P` has genus `2 ≤ r`, positive-definite `coneMatrix`, and Hermitian `fourierMatrix`. -/
def IsTubeFourierPair {r : ℕ} (P : HermitianConePair r) : Prop :=
  2 ≤ r ∧ P.coneMatrix.PosDef ∧ P.fourierMatrix.IsHermitian
/-- Coupled trace invariant `tr(g β)` of a `HermitianConePair`. -/
def pairTraceScalar {r : ℕ} (P : HermitianConePair r) : ℝ :=
  hermTracePairing P.coneMatrix P.fourierMatrix
/-- Determinant product `detReal g * detReal β` of a `HermitianConePair`. -/
noncomputable def pairDetProduct {r : ℕ} (P : HermitianConePair r) : ℝ :=
  detReal P.coneMatrix * detReal P.fourierMatrix
/-- Contragredient congruence action `(g, β) ↦ (hᴴ g h, h⁻¹ β (hᴴ)⁻¹)` on `HermitianConePair r`. -/
noncomputable def congrConePair {r : ℕ} (h : Matrix (Fin r) (Fin r) ℂ)
    (P : HermitianConePair r) : HermitianConePair r where
  coneMatrix := hermCongr h P.coneMatrix
  fourierMatrix := h⁻¹ * P.fourierMatrix * (hᴴ)⁻¹
/-- Every `IsPosDefConePair` is an `IsTubeFourierPair` with strictly positive `pairDetProduct`. -/
theorem isTubeFourierPair_and_detPos_of_posDef {r : ℕ} {P : HermitianConePair r}
    (hP : IsPosDefConePair P) : IsTubeFourierPair P ∧ 0 < pairDetProduct P :=
  ⟨⟨hP.1, hP.2.1, hP.2.2.isHermitian⟩,
    mul_pos (detReal_pos_of_posDef hP.2.1) (detReal_pos_of_posDef hP.2.2)⟩
/-- Invariance of `pairTraceScalar` and `pairDetProduct` under `congrConePair h`. -/
theorem pairInvariants_congrConePair {r : ℕ} {h : Matrix (Fin r) (Fin r) ℂ}
    {P : HermitianConePair r} (hP : IsTubeFourierPair P) (hh : IsUnit h.det) :
    pairTraceScalar (congrConePair h P) = pairTraceScalar P ∧
      pairDetProduct (congrConePair h P) = pairDetProduct P := by
  have hhH : IsUnit hᴴ.det := det_conjTranspose h ▸ IsUnit.star hh
  have hinv_det : h⁻¹.det * h.det = 1 := by rw [← det_mul, Matrix.nonsing_inv_mul h hh, det_one]
  have hfinv : h⁻¹ * P.fourierMatrix * (hᴴ)⁻¹ = hermCongr (h⁻¹)ᴴ P.fourierMatrix := by
    simp [hermCongr, Matrix.conjTranspose_nonsing_inv]
  refine ⟨?_, ?_⟩
  · unfold pairTraceScalar congrConePair
    dsimp
    rw [hermTracePairing_symm, hermTracePairing_hermCongr]
    unfold hermCongr
    have hsimp : h * (h⁻¹ * P.fourierMatrix * (hᴴ)⁻¹) * hᴴ = P.fourierMatrix := by
      simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv h hh, Matrix.one_mul]
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul hᴴ hhH, Matrix.mul_one]
    rw [conjTranspose_conjTranspose, hsimp, hermTracePairing_symm]
  · simp only [pairDetProduct, congrConePair, hfinv]
    rw [detReal_hermCongr h hP.2.1.isHermitian, detReal_hermCongr (h⁻¹)ᴴ hP.2.2,
      det_conjTranspose, Complex.star_def, Complex.normSq_conj]
    have hnsq : Complex.normSq h.det * Complex.normSq h⁻¹.det = 1 := by
      rw [← Complex.normSq_mul, mul_comm, hinv_det, Complex.normSq_one]
    linear_combination (detReal P.coneMatrix * detReal P.fourierMatrix) * hnsq

/-! ### 2. Siegel's Hermitian Gamma Factor and Cayley--Capelli Shift Polynomials -/

/-- Exponent `r * (r - 1) / 2` of `π` in Siegel's Hermitian Gamma factor `Γ_r(s)`. -/
def siegelGammaPiExp (r : ℕ) : ℕ := r * (r - 1) / 2
/-- Siegel's Hermitian Gamma factor `Γ_r(s) = π^{r(r-1)/2} ∏_{j=0}^{r-1} Γ(s - j)`. -/
noncomputable def siegelGamma (r : ℕ) (s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ siegelGammaPiExp r * ∏ j ∈ Finset.range r, Complex.Gamma (s - (j : ℂ))
/-- Non-polar guard for `siegelGamma r s`: avoids `{j - k : j < r, k ∈ ℕ}` and is nonzero. -/
def IsNonPolarSiegelGamma (r : ℕ) (s : ℂ) : Prop :=
  (∀ j < r, ∀ k : ℕ, s ≠ (j : ℂ) - (k : ℂ)) ∧ siegelGamma r s ≠ 0
/-- Degree-`r` Cayley--Capelli shift polynomial `b_r(s) = ∏_{j=0}^{r-1} (s - j)`. -/
def cayleyPoly (r : ℕ) (s : ℂ) : ℂ := ∏ j ∈ Finset.range r, (s - (j : ℂ))
/-- Iterated `N`-step Siegel Pochhammer polynomial `b_r^{(N)}(s) = ∏_{m=0}^{N-1} b_r(s + m)`. -/
def pochhammerSiegel (r N : ℕ) (s : ℂ) : ℂ := ∏ m ∈ Finset.range N, cayleyPoly r (s + (m : ℂ))
/-- Reciprocal Siegel Gamma function `s ↦ (siegelGamma r s)⁻¹`. -/
noncomputable def invSiegelGamma (r : ℕ) (s : ℂ) : ℂ := (siegelGamma r s)⁻¹
/-- Base identity `pochhammerSiegel r 0 s = 1`. -/
@[scoped simp] theorem pochhammerSiegel_zero (r : ℕ) (s : ℂ) : pochhammerSiegel r 0 s = 1 := rfl
/-- Step recursion for `pochhammerSiegel r (N + 1) s`. -/
theorem pochhammerSiegel_succ (r N : ℕ) (s : ℂ) :
    pochhammerSiegel r (N + 1) s = pochhammerSiegel r N s * cayleyPoly r (s + (N : ℂ)) :=
  Finset.prod_range_succ _ N
/-- Avoidance of `{j - k : j < r, k ∈ ℕ}` implies `siegelGamma r s ≠ 0`. -/
theorem siegelGamma_ne_zero_of_not_polar {r : ℕ} {s : ℂ}
    (hs : ∀ j < r, ∀ k : ℕ, s ≠ (j : ℂ) - (k : ℂ)) : siegelGamma r s ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) ?_
  rw [Finset.prod_ne_zero_iff]
  exact fun j hj ↦ Complex.Gamma_ne_zero fun k hk ↦
    hs j (Finset.mem_range.mp hj) k (by linear_combination hk)
/-- Equivalence of `IsNonPolarSiegelGamma r s` with avoidance of `j - k` (`j < r`, `k ∈ ℕ`). -/
theorem isNonPolarSiegelGamma_iff (r : ℕ) (s : ℂ) :
    IsNonPolarSiegelGamma r s ↔ ∀ j < r, ∀ k : ℕ, s ≠ (j : ℂ) - (k : ℂ) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, siegelGamma_ne_zero_of_not_polar h⟩⟩
/-- Every `s` in the half-plane `(r - 1 : ℝ) < s.re` satisfies `IsNonPolarSiegelGamma r s`. -/
theorem isNonPolarSiegelGamma_of_re_gt {r : ℕ} {s : ℂ} (hs : ((r : ℝ) - 1) < s.re) :
    IsNonPolarSiegelGamma r s := by
  rw [isNonPolarSiegelGamma_iff]
  intro j hj k hEq
  have hre := congr_arg Complex.re hEq
  simp only [Complex.sub_re, Complex.natCast_re] at hre
  have hjcast : ((j + 1 : ℕ) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hj
  push_cast at hjcast
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  linarith
/-- One-step Siegel Gamma functional equation `Γ_r(s + 1) = b_r(s) Γ_r(s)` when `∀ j < r, s ≠ j`. -/
theorem siegelGamma_add_one {r : ℕ} {s : ℂ} (hs : ∀ j < r, s ≠ (j : ℂ)) :
    siegelGamma r (s + 1) = cayleyPoly r s * siegelGamma r s := by
  unfold siegelGamma cayleyPoly
  rw [show (∏ j ∈ Finset.range r, Complex.Gamma (s + 1 - (j : ℂ))) =
      (∏ j ∈ Finset.range r, ((s - (j : ℂ)) * Complex.Gamma (s - (j : ℂ)))) from
    Finset.prod_congr rfl fun j hj ↦ by
      rw [show s + 1 - (j : ℂ) = (s - (j : ℂ)) + 1 by ring]
      exact Complex.Gamma_add_one (s - (j : ℂ)) (sub_ne_zero.mpr (hs j (Finset.mem_range.mp hj))),
    Finset.prod_mul_distrib]
  ring
/-- `N`-step contiguity equation `Γ_r(s + N) = b_r^{(N)}(s) Γ_r(s)` on `IsNonPolarSiegelGamma`. -/
theorem siegelGamma_add_nat {r : ℕ} {s : ℂ} (hs : IsNonPolarSiegelGamma r s) (N : ℕ) :
    siegelGamma r (s + (N : ℂ)) = pochhammerSiegel r N s * siegelGamma r s := by
  induction N with
  | zero => simp [pochhammerSiegel]
  | succ n ih =>
    have hstep : ∀ j < r, s + (n : ℂ) ≠ (j : ℂ) := fun j hj hEq ↦
      hs.1 j hj n (by linear_combination hEq)
    rw [show s + ((n + 1 : ℕ) : ℂ) = (s + (n : ℂ)) + 1 by push_cast
                                                          ring,
      siegelGamma_add_one hstep, ih, pochhammerSiegel_succ]
    ring
/-- Global contiguity desingularization of `invSiegelGamma r s` for `(r - 1 : ℝ) < s.re + N`. -/
theorem invSiegelGamma_eq_pochhammer_mul {r N : ℕ} {s : ℂ} (hre : ((r : ℝ) - 1) < s.re + (N : ℝ)) :
    invSiegelGamma r s = pochhammerSiegel r N s * invSiegelGamma r (s + (N : ℂ)) := by
  by_cases hnp : ∀ j < r, ∀ k : ℕ, s ≠ (j : ℂ) - (k : ℂ)
  · unfold invSiegelGamma
    rw [eq_comm]
    apply eq_inv_of_mul_eq_one_left
    rw [mul_right_comm, ← siegelGamma_add_nat ⟨hnp, siegelGamma_ne_zero_of_not_polar hnp⟩ N,
      mul_inv_cancel₀ (isNonPolarSiegelGamma_of_re_gt (by simpa using hre)).2]
  · push Not at hnp
    rcases hnp with ⟨j, hj, k, rfl⟩
    have hkN : k < N := by
      simp only [Complex.sub_re, Complex.natCast_re] at hre
      have hjcast : ((j + 1 : ℕ) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hj
      push_cast at hjcast
      exact Nat.cast_lt.mp (by linarith : (k : ℝ) < (N : ℝ))
    have hgamma0 : siegelGamma r ((j : ℂ) - (k : ℂ)) = 0 :=
      mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_range.mpr hj) (by
        rw [show (j : ℂ) - (k : ℂ) - (j : ℂ) = -(k : ℂ) by ring]
        exact Complex.Gamma_neg_nat_eq_zero k))
    have hpoch0 : pochhammerSiegel r N ((j : ℂ) - (k : ℂ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hkN)
        (Finset.prod_eq_zero (Finset.mem_range.mpr hj) (by ring))
    simp [invSiegelGamma, hgamma0, hpoch0]
private lemma diffAt_finset_prod {α ι : Type*} [NormedAddCommGroup α] [NormedSpace ℂ α]
    (s : Finset ι) (f : ι → α → ℂ) (x : α)
    (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) x) : DifferentiableAt ℂ (fun y ↦ ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [show (fun y ↦ ∏ i ∈ insert a t, f i y) = fun y ↦ f a y * ∏ i ∈ t, f i y from
      funext fun _ ↦ Finset.prod_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma differentiableAt_siegelGamma_of_re_gt {r : ℕ} {s : ℂ}
    (hs : ((r : ℝ) - 1) < s.re) : DifferentiableAt ℂ (siegelGamma r) s := by
  refine DifferentiableAt.const_mul (diffAt_finset_prod (Finset.range r)
    (fun j z ↦ Complex.Gamma (z - (j : ℂ))) s fun j hj ↦ ?_) _
  have hnp : ∀ m : ℕ, s - (j : ℂ) ≠ -(m : ℂ) := fun m hEq ↦
    (isNonPolarSiegelGamma_of_re_gt hs).1 j (Finset.mem_range.mp hj) m (by linear_combination hEq)
  exact (Complex.differentiableAt_Gamma _ hnp).comp s
    ((differentiableAt_id (𝕜 := ℂ)).sub_const (j : ℂ))
private lemma differentiable_cayleyPoly (r : ℕ) : Differentiable ℂ (cayleyPoly r) := fun s ↦
  diffAt_finset_prod (Finset.range r) (fun j z ↦ z - (j : ℂ)) s fun j _ ↦
    (differentiableAt_id (𝕜 := ℂ)).sub_const (j : ℂ)
private lemma differentiable_pochhammerSiegel (r N : ℕ) :
    Differentiable ℂ (pochhammerSiegel r N) := by
  induction N with
  | zero => exact differentiable_const (1 : ℂ)
  | succ n ih =>
    rw [funext (pochhammerSiegel_succ r n)]
    exact ih.mul ((differentiable_cayleyPoly r).comp
      ((differentiable_id (𝕜 := ℂ)).add_const (n : ℂ)))
/-- The reciprocal Siegel Gamma factor `invSiegelGamma r` is entire on `ℂ`. -/
theorem differentiable_invSiegelGamma (r : ℕ) : Differentiable ℂ (invSiegelGamma r) := by
  intro s₀
  let N : ℕ := Nat.floor (max 0 ((r : ℝ) - s₀.re)) + 1
  have hlt : max 0 ((r : ℝ) - s₀.re) < (N : ℝ) := by
    dsimp [N]
    push_cast
    exact Nat.lt_floor_add_one _
  have hs₀U : ((r : ℝ) - 1) < s₀.re + (N : ℝ) := by
    have hle := le_max_right 0 ((r : ℝ) - s₀.re)
    linarith
  have hs₀_shift : ((r : ℝ) - 1) < (s₀ + (N : ℂ)).re := by simpa using hs₀U
  have hUopen : IsOpen {s : ℂ | ((r : ℝ) - 1) < s.re + (N : ℝ)} :=
    isOpen_lt continuous_const (Complex.continuous_re.add continuous_const)
  refine ((differentiable_pochhammerSiegel r N s₀).mul
    ((DifferentiableAt.comp s₀ (g := siegelGamma r) (f := fun s : ℂ ↦ s + (N : ℂ))
      (differentiableAt_siegelGamma_of_re_gt hs₀_shift)
      ((differentiableAt_id (𝕜 := ℂ)).add_const (N : ℂ))).inv
      (isNonPolarSiegelGamma_of_re_gt hs₀_shift).2)).congr_of_eventuallyEq ?_
  filter_upwards [hUopen.mem_nhds hs₀U] with s hsU
  exact invSiegelGamma_eq_pochhammer_mul hsU

/-! ### 3. Tube Determinant Powers, Real Congruence Jacobian, and Confluent Siegel Integral -/

/-- Basepoint-`g` holomorphic tube logarithm on `M_r(ℂ)`. -/
noncomputable def hermTubeLog {r : ℕ} (g X : Matrix (Fin r) (Fin r) ℂ) : ℂ :=
  (Real.log (detReal g) : ℂ) + ∫ t in (0 : ℝ)..1,
    deriv (fun u : ℝ ↦ (g + (u : ℂ) • (Complex.I • X)).det) t /
      (g + (t : ℂ) • (Complex.I • X)).det
/-- Canonical holomorphic complex power `det(g + i X)^s = exp(s * hermTubeLog g X)`. -/
noncomputable def hermTubeDetPow {r : ℕ} (g X : Matrix (Fin r) (Fin r) ℂ) (s : ℂ) : ℂ :=
  Complex.exp (s * hermTubeLog g X)
/-- Zero-exponent evaluation `hermTubeDetPow g X 0 = 1`. -/
@[scoped simp] theorem hermTubeDetPow_zero_exp {r : ℕ} (g X : Matrix (Fin r) (Fin r) ℂ) :
    hermTubeDetPow g X 0 = 1 := by simp [hermTubeDetPow]
/-- Exponent-addition cocycle for `hermTubeDetPow`. -/
theorem hermTubeDetPow_add_exp {r : ℕ} (g X : Matrix (Fin r) (Fin r) ℂ) (s₁ s₂ : ℂ) :
    hermTubeDetPow g X (s₁ + s₂) = hermTubeDetPow g X s₁ * hermTubeDetPow g X s₂ := by
  rw [hermTubeDetPow, hermTubeDetPow, hermTubeDetPow, add_mul, Complex.exp_add]
/-- At `X = 0` and `0 < detReal g`, `hermTubeDetPow g 0 s = (detReal g : ℂ) ^ s`. -/
theorem hermTubeDetPow_zero_mat {r : ℕ} {g : Matrix (Fin r) (Fin r) ℂ} (hg : 0 < detReal g)
    (s : ℂ) : hermTubeDetPow g 0 s = (detReal g : ℂ) ^ s := by
  unfold hermTubeDetPow
  rw [show hermTubeLog g 0 = (Real.log (detReal g) : ℂ) by simp [hermTubeLog],
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hg)),
    ← Complex.ofReal_log (le_of_lt hg), mul_comm]
/-- For positive-definite `g ∈ P_r` and Hermitian `X`, `det(g + i t X) ≠ 0` for all `t ∈ ℝ`. -/
theorem det_tubeRay_ne_zero {r : ℕ} {g X : Matrix (Fin r) (Fin r) ℂ}
    (hg : g.PosDef) (hX : X.IsHermitian) (t : ℝ) : (g + (t : ℂ) • (Complex.I • X)).det ≠ 0 := by
  let W : Matrix (Fin r) (Fin r) ℂ := g + (t : ℂ) • (Complex.I • X)
  have hWpos : (W + Wᴴ).PosDef := by
    rw [show W + Wᴴ = (2 : ℝ) • g by
      dsimp [W]
      rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, hg.isHermitian.eq, hX.eq]
      ext i j
      simp [Complex.real_smul]
      ring]
    exact hg.smul (by norm_num : (0 : ℝ) < 2)
  have hinj : Function.Injective W.mulVec := fun u v huv ↦ by
    have h0 : W.mulVec (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    by_contra hne
    have hpos := hWpos.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    have hstar : star (u - v) ⬝ᵥ Wᴴ.mulVec (u - v) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, h0, star_zero, zero_dotProduct]
    rw [Matrix.add_mulVec, dotProduct_add, h0, dotProduct_zero, zero_add, hstar] at hpos
    exact lt_irrefl 0 hpos
  exact ((Matrix.isUnit_iff_isUnit_det W).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero
/-- Conjugation law `star (hermTubeLog g X) = hermTubeLog g (-X)` for Hermitian `g, X`. -/
theorem star_hermTubeLog {r : ℕ} {g X : Matrix (Fin r) (Fin r) ℂ}
    (hg : g.IsHermitian) (hX : X.IsHermitian) : star (hermTubeLog g X) = hermTubeLog g (-X) := by
  let φ : ℝ → ℂ := fun u ↦ (g + (u : ℂ) • (Complex.I • X)).det
  let φm : ℝ → ℂ := fun u ↦ (g + (u : ℂ) • (Complex.I • (-X))).det
  have hray : ∀ u : ℝ, φm u = star (φ u) := fun u ↦ by
    change (g + (u : ℂ) • (Complex.I • (-X))).det = star (g + (u : ℂ) • (Complex.I • X)).det
    rw [show g + (u : ℂ) • (Complex.I • (-X)) = (g + (u : ℂ) • (Complex.I • X))ᴴ by
      rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, hg.eq, hX.eq]
      ext i j
      simp, det_conjTranspose]
  have hderiv : ∀ t : ℝ, deriv φm t = star (deriv φ t) := fun t ↦ by
    by_cases hd : DifferentiableAt ℝ φ t
    · rw [show φm = (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ φ from funext hray]
      simpa using ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv
    · have hd2 : ¬ DifferentiableAt ℝ φm t := fun hc ↦ hd <| by
        rw [show φ = (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ φm from funext fun u ↦ by
          change φ u = star (φm u)
          rw [hray u, star_star]]
        exact ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t
          hc.hasDerivAt).differentiableAt
      rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd2, star_zero]
  unfold hermTubeLog
  rw [star_add, Complex.star_def, Complex.conj_ofReal, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, ← integral_conj]
  exact congr_arg _ (setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by
    change (starRingEnd ℂ) (deriv φ t / φ t) = deriv φm t / φm t
    rw [map_div₀, ← Complex.star_def, ← hderiv t, ← hray t])
/-- Conjugation symmetry `star (hermTubeDetPow g X s) = hermTubeDetPow g (-X) (star s)`. -/
theorem hermTubeDetPow_conj {r : ℕ} {g X : Matrix (Fin r) (Fin r) ℂ}
    (hg : g.IsHermitian) (hX : X.IsHermitian) (s : ℂ) :
    star (hermTubeDetPow g X s) = hermTubeDetPow g (-X) (star s) := by
  unfold hermTubeDetPow
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, ← Complex.star_def, star_hermTubeLog hg hX]
/-- Congruence covariance of `hermTubeDetPow` under `h ∈ GL_r(ℂ)` (`2 ≤ r`, `0 < detReal g`). -/
theorem hermTubeDetPow_hermCongr {r : ℕ} (hr : 2 ≤ r) {h g X : Matrix (Fin r) (Fin r) ℂ}
    (hg : g.IsHermitian) (hgpos : 0 < detReal g) (hh : IsUnit h.det) (s : ℂ) :
    4 ≤ hermRealDim r ∧ hermTubeDetPow (hermCongr h g) (hermCongr h X) s =
      (Complex.normSq h.det : ℂ) ^ s * hermTubeDetPow g X s := by
  refine ⟨by unfold hermRealDim
             nlinarith, ?_⟩
  let c : ℝ := Complex.normSq h.det
  have hcpos : 0 < c := Complex.normSq_pos.mpr hh.ne_zero
  have hcne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hcpos)
  have hray : ∀ u : ℝ, (hermCongr h g + (u : ℂ) • (Complex.I • hermCongr h X)).det =
      (c : ℂ) * (g + (u : ℂ) • (Complex.I • X)).det := fun u ↦ by
    rw [show hermCongr h g + (u : ℂ) • (Complex.I • hermCongr h X) =
        hᴴ * (g + (u : ℂ) • (Complex.I • X)) * h by
      unfold hermCongr
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul],
      det_mul, det_mul, det_conjTranspose, Complex.star_def,
      mul_comm _ (g + (u : ℂ) • (Complex.I • X)).det, mul_assoc, mul_comm _ h.det,
      Complex.mul_conj, mul_comm]
  have hlog : hermTubeLog (hermCongr h g) (hermCongr h X) =
      (Real.log c : ℂ) + hermTubeLog g X := by
    unfold hermTubeLog
    rw [detReal_hermCongr h hg, Real.log_mul (ne_of_gt hcpos) (ne_of_gt hgpos),
      Complex.ofReal_add, add_assoc]
    congr 2
    exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [funext hray, deriv_const_mul_field, hray t, mul_div_mul_left _ _ hcne]
  unfold hermTubeDetPow
  rw [hlog, mul_add, Complex.exp_add, Complex.cpow_def_of_ne_zero hcne,
    ← Complex.ofReal_log (le_of_lt hcpos), mul_comm s]
private lemma det_leftMulMatReal (r : ℕ) (A : Matrix (Fin r) (Fin r) ℂ) :
    LinearMap.det ((LinearMap.mulLeft ℂ A).restrictScalars ℝ) = (Complex.normSq A.det) ^ r := by
  let colEq : Matrix (Fin r) (Fin r) ℂ ≃ₗ[ℂ] (Fin r → (Fin r → ℂ)) :=
    { toFun := fun Z j i ↦ Z i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun cols ↦ Matrix.of fun i j ↦ cols j i
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hconj : colEq.toLinearMap ∘ₗ LinearMap.mulLeft ℂ A ∘ₗ colEq.symm.toLinearMap =
      LinearMap.pi fun j : Fin r ↦ (Matrix.toLin' A).comp (LinearMap.proj j) :=
    LinearMap.ext fun cols ↦ funext fun j ↦ funext fun i ↦ by
      change (A * Matrix.of fun i' j' ↦ cols j' i') i j = _
      simp [Matrix.mul_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  rw [LinearMap.det_restrictScalars, ← LinearMap.det_conj (LinearMap.mulLeft ℂ A) colEq, hconj,
    LinearMap.det_pi, show (∏ _j : Fin r, LinearMap.det (Matrix.toLin' A)) = A.det ^ r by
      simp [LinearMap.det_toLin'], map_pow, Algebra.norm_complex_apply]
/-- Real coordinate endomorphism representing `X ↦ hᴴ X h` on `Fin r × Fin r → ℝ`. -/
noncomputable def hermCongrCoordsEndo (r : ℕ) (h : Matrix (Fin r) (Fin r) ℂ) :
    (Fin r × Fin r → ℝ) →ₗ[ℝ] (Fin r × Fin r → ℝ) :=
  (hermCoordsEquiv r).symm.toLinearMap.comp
    (({ toFun := fun X : hermSubmodule r ↦ ⟨hermCongr h X.1, isHermitian_hermCongr h X.2⟩
        map_add' := fun X Y ↦ Subtype.ext (by simp [hermCongr, mul_add, add_mul])
        map_smul' := fun c X ↦ Subtype.ext <| by
          change hermCongr h ((c : ℂ) • X.1) = (c : ℂ) • hermCongr h X.1
          simp [hermCongr] } :
      hermSubmodule r →ₗ[ℝ] hermSubmodule r).comp (hermCoordsEquiv r).toLinearMap)
private noncomputable def coordsSplitEquiv (r : ℕ) :
    ((Fin r × Fin r → ℝ) × (Fin r × Fin r → ℝ)) ≃ₗ[ℝ] Matrix (Fin r) (Fin r) ℂ where
  toFun p := hermFromCoords r p.1 + Complex.I • hermFromCoords r p.2
  map_add' p q := by rw [Prod.fst_add, Prod.snd_add, hermFromCoords_add, hermFromCoords_add,
    smul_add, add_add_add_comm]
  map_smul' c p := by
    rw [Prod.smul_fst, Prod.smul_snd, hermFromCoords_smul, hermFromCoords_smul]
    ext i j
    simp [Complex.real_smul]
    ring
  invFun Z := (hermToCoords r (((2 : ℂ)⁻¹) • (Z + Zᴴ)),
    hermToCoords r ((-(Complex.I * (2 : ℂ)⁻¹)) • (Z - Zᴴ)))
  left_inv p := by
    have hre : ((2 : ℂ)⁻¹) • ((hermFromCoords r p.1 + Complex.I • hermFromCoords r p.2) +
        (hermFromCoords r p.1 + Complex.I • hermFromCoords r p.2)ᴴ) = hermFromCoords r p.1 := by
      rw [conjTranspose_add, conjTranspose_smul, (isHermitian_hermFromCoords r p.1).eq,
        (isHermitian_hermFromCoords r p.2).eq]
      ext i j
      simp
      ring
    have him : (-(Complex.I * (2 : ℂ)⁻¹)) •
        ((hermFromCoords r p.1 + Complex.I • hermFromCoords r p.2) -
          (hermFromCoords r p.1 + Complex.I • hermFromCoords r p.2)ᴴ) = hermFromCoords r p.2 := by
      rw [conjTranspose_add, conjTranspose_smul, (isHermitian_hermFromCoords r p.1).eq,
        (isHermitian_hermFromCoords r p.2).eq]
      ext i j
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Complex.star_def,
        Complex.conj_I, neg_smul, Matrix.neg_apply, smul_eq_mul]
      linear_combination (-(hermFromCoords r p.2 i j)) * Complex.I_sq
    exact Prod.ext ((congr_arg (hermToCoords r) hre).trans (hermToCoords_hermFromCoords r p.1))
      ((congr_arg (hermToCoords r) him).trans (hermToCoords_hermFromCoords r p.2))
  right_inv Z := by
    have h1 : (((2 : ℂ)⁻¹) • (Z + Zᴴ)).IsHermitian := by
      simp [Matrix.IsHermitian, conjTranspose_smul, add_comm]
    have h2 : ((-(Complex.I * (2 : ℂ)⁻¹)) • (Z - Zᴴ)).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
      ext i j
      simp
      ring
    dsimp
    rw [hermFromCoords_hermToCoords h1, hermFromCoords_hermToCoords h2]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    linear_combination (-(2 : ℂ)⁻¹ * (Z i j - (Zᴴ) i j)) * Complex.I_sq
/-- Exact real Jacobian determinant `|det_ℝ(X ↦ hᴴ X h)| = (normSq (det h))^r` on `Herm_r(ℂ)`. -/
theorem abs_det_hermCongrCoords (r : ℕ) (h : Matrix (Fin r) (Fin r) ℂ) :
    |LinearMap.det (hermCongrCoordsEndo r h)| = (Complex.normSq h.det) ^ r := by
  let E := hermCongrCoordsEndo r h
  let Lh := (LinearMap.mulLeft ℂ hᴴ).restrictScalars ℝ
  let Rh := (LinearMap.mulRight ℂ h).restrictScalars ℝ
  let trEq := Matrix.transposeLinearEquiv (Fin r) (Fin r) ℝ ℂ
  have hRh_conj : trEq.toLinearMap ∘ₗ Rh ∘ₗ trEq.symm.toLinearMap =
      (LinearMap.mulLeft ℂ hᵀ).restrictScalars ℝ :=
    LinearMap.ext fun Z ↦ by
      change (Zᵀ * h)ᵀ = hᵀ * Z
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hdetRh : LinearMap.det Rh = (Complex.normSq h.det) ^ r := by
    rw [← LinearMap.det_conj Rh trEq, hRh_conj, det_leftMulMatReal r hᵀ, det_transpose]
  have hdetLh : LinearMap.det Lh = (Complex.normSq h.det) ^ r := by
    rw [det_leftMulMatReal r hᴴ, det_conjTranspose, Complex.star_def, Complex.normSq_conj]
  have hsplit : (coordsSplitEquiv r).toLinearMap ∘ₗ LinearMap.prodMap E E ∘ₗ
      (coordsSplitEquiv r).symm.toLinearMap = Rh.comp Lh :=
    LinearMap.ext fun Z ↦ by
      have hZ := (coordsSplitEquiv r).apply_symm_apply Z
      rcases hx : (coordsSplitEquiv r).symm Z with ⟨u, v⟩
      rw [hx] at hZ
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hx, LinearMap.prodMap_apply]
      change hermFromCoords r (E u) + Complex.I • hermFromCoords r (E v) = hᴴ * Z * h
      rw [show hermFromCoords r (E u) = hermCongr h (hermFromCoords r u) from
          hermFromCoords_hermToCoords (isHermitian_hermCongr h (isHermitian_hermFromCoords r u)),
        show hermFromCoords r (E v) = hermCongr h (hermFromCoords r v) from
          hermFromCoords_hermToCoords (isHermitian_hermCongr h (isHermitian_hermFromCoords r v)),
        ← show hermFromCoords r u + Complex.I • hermFromCoords r v = Z from hZ]
      unfold hermCongr
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hsq : (LinearMap.det E) ^ 2 = ((Complex.normSq h.det) ^ r) ^ 2 := by
    have hprod := LinearMap.det_conj (LinearMap.prodMap E E) (coordsSplitEquiv r)
    rw [hsplit, LinearMap.det_comp, hdetRh, hdetLh, LinearMap.det_prodMap] at hprod
    linarith
  rw [← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (pow_nonneg (Complex.normSq_nonneg h.det) r)]
/-- Reversible `ℝ`-linear equivalence on real Hermitian coordinates induced by `X ↦ hᴴ X h`. -/
noncomputable def hermCongrCoordsEquiv (r : ℕ) (h : Matrix (Fin r) (Fin r) ℂ)
    (hh : IsUnit h.det) : (Fin r × Fin r → ℝ) ≃ₗ[ℝ] (Fin r × Fin r → ℝ) where
  toLinearMap := hermCongrCoordsEndo r h
  invFun := hermCongrCoordsEndo r h⁻¹
  left_inv u := by
    change hermToCoords r (hermCongr h⁻¹
      (hermFromCoords r (hermToCoords r (hermCongr h (hermFromCoords r u))))) = u
    rw [hermFromCoords_hermToCoords (isHermitian_hermCongr h (isHermitian_hermFromCoords r u)),
      ← hermCongr_mul, Matrix.mul_nonsing_inv h hh, hermCongr_one, hermToCoords_hermFromCoords]
  right_inv u := by
    change hermToCoords r (hermCongr h
      (hermFromCoords r (hermToCoords r (hermCongr h⁻¹ (hermFromCoords r u))))) = u
    rw [hermFromCoords_hermToCoords (isHermitian_hermCongr h⁻¹ (isHermitian_hermFromCoords r u)),
      ← hermCongr_mul, Matrix.nonsing_inv_mul h hh, hermCongr_one, hermToCoords_hermFromCoords]
/-- Evaluation of `hermCongrCoordsEquiv` agrees with `hermCongrCoordsEndo`. -/
@[scoped simp] theorem hermCongrCoordsEquiv_apply (r : ℕ) (h : Matrix (Fin r) (Fin r) ℂ)
    (hh : IsUnit h.det) (u : Fin r × Fin r → ℝ) :
    hermCongrCoordsEquiv r h hh u = hermCongrCoordsEndo r h u := rfl
private lemma integral_comp_symm_coords {r : ℕ}
    (e : (Fin r × Fin r → ℝ) ≃ₗ[ℝ] (Fin r × Fin r → ℝ)) (f : (Fin r × Fin r → ℝ) → ℂ) :
    (∫ u, f u) = ((|LinearMap.det (e : (Fin r × Fin r → ℝ) →ₗ[ℝ] _)| : ℝ) : ℂ) *
      ∫ v, f (e v) := by
  let he := e.symm.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hmap : Measure.map he volume =
      ENNReal.ofReal |LinearMap.det (e : (Fin r × Fin r → ℝ) →ₗ[ℝ] _)| •
        (volume : Measure (Fin r × Fin r → ℝ)) := by
    ext s
    rw [he.map_apply s, smul_apply, smul_eq_mul]
    exact Measure.addHaar_preimage_linearEquiv volume e.symm s
  have hlhs : (∫ u, f u) = ∫ u, f (e (he u)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun u ↦ congr_arg f (e.apply_symm_apply u).symm)
  rw [hlhs, ← integral_map_equiv he (fun v ↦ f (e v)), hmap, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), Complex.real_smul]
/-- Mandatory absolute-convergence abscissa guard `(r - 1 : ℝ) < (α + γ).re` for genus `r`. -/
def InSiegelConvergenceHalfPlane (r : ℕ) (α γ : ℂ) : Prop := ((r : ℝ) - 1) < (α + γ).re
/-- Parameter-swap symmetry of `InSiegelConvergenceHalfPlane`. -/
theorem inSiegelConvergenceHalfPlane_symm {r : ℕ} {α γ : ℂ}
    (h : InSiegelConvergenceHalfPlane r α γ) : InSiegelConvergenceHalfPlane r γ α := by
  rwa [InSiegelConvergenceHalfPlane, add_comm]
/-- Complex conjugation preserves `InSiegelConvergenceHalfPlane`. -/
theorem inSiegelConvergenceHalfPlane_conj {r : ℕ} {α γ : ℂ}
    (h : InSiegelConvergenceHalfPlane r α γ) :
    InSiegelConvergenceHalfPlane r (star α) (star γ) := by
  simpa [InSiegelConvergenceHalfPlane] using h
/-- For `2 ≤ r`, `InSiegelConvergenceHalfPlane r α γ` implies `1 < (α + γ).re` and non-polarity. -/
theorem re_gt_one_of_inSiegelConvergenceHalfPlane {r : ℕ} (hr : 2 ≤ r) {α γ : ℂ}
    (hconv : InSiegelConvergenceHalfPlane r α γ) :
    1 < (α + γ).re ∧ IsNonPolarSiegelGamma r (α + γ) := by
  refine ⟨?_, isNonPolarSiegelGamma_of_re_gt hconv⟩
  unfold InSiegelConvergenceHalfPlane at hconv
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  linarith
/-- Integrand `e^{-2π i tr(β X)} det(g - i X)^{-α} det(g + i X)^{-γ}` on `Herm_r(ℂ)`. -/
noncomputable def siegelIntegrand {r : ℕ} (g β X : Matrix (Fin r) (Fin r) ℂ) (α γ : ℂ) : ℂ :=
  Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (hermTracePairing β X : ℂ)) *
    hermTubeDetPow g (-X) (-α) * hermTubeDetPow g X (-γ)
/-- Simultaneous negation `(β, X) ↦ (-β, -X)` swaps `(α, γ) ↦ (γ, α)` in `siegelIntegrand`. -/
theorem siegelIntegrand_neg {r : ℕ} (g β X : Matrix (Fin r) (Fin r) ℂ) (α γ : ℂ) :
    siegelIntegrand g (-β) (-X) α γ = siegelIntegrand g β X γ α := by
  unfold siegelIntegrand
  rw [hermTracePairing_neg_left, hermTracePairing_neg_right, neg_neg, neg_neg]
  ring
/-- Shimura's confluent Siegel integral `ξ_r(g, β, α, γ)` integrated over `Herm_r(ℂ) ≅ ℝ^{r^2}`. -/
noncomputable def confluentSiegelXi (r : ℕ) (g β : Matrix (Fin r) (Fin r) ℂ) (α γ : ℂ) : ℂ :=
  ∫ u : Fin r × Fin r → ℝ, siegelIntegrand g β (hermFromCoords r u) α γ
/-- Tube-shift law: shifting `X ↦ X + X₀` in the tube determinants pulls out `e^{2π i tr(βX₀)}`. -/
theorem confluentSiegelXi_tubeShift {r : ℕ} (hr : 2 ≤ r)
    {g β X₀ : Matrix (Fin r) (Fin r) ℂ} (hX₀ : X₀.IsHermitian) {α γ : ℂ}
    (hconv : InSiegelConvergenceHalfPlane r α γ) : 1 < (α + γ).re ∧ (∫ u : Fin r × Fin r → ℝ,
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (hermTracePairing β (hermFromCoords r u) : ℂ)) *
        hermTubeDetPow g (-(hermFromCoords r u + X₀)) (-α) *
        hermTubeDetPow g (hermFromCoords r u + X₀) (-γ)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (hermTracePairing β X₀ : ℂ)) *
        confluentSiegelXi r g β α γ := by
  refine ⟨(re_gt_one_of_inSiegelConvergenceHalfPlane hr hconv).1, ?_⟩
  let u₀ : Fin r × Fin r → ℝ := hermToCoords r X₀
  let c₀ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (hermTracePairing β X₀ : ℂ))
  have hpt : (fun u : Fin r × Fin r → ℝ ↦
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (hermTracePairing β (hermFromCoords r u) : ℂ)) *
        hermTubeDetPow g (-(hermFromCoords r u + X₀)) (-α) *
        hermTubeDetPow g (hermFromCoords r u + X₀) (-γ)) =
      fun u : Fin r × Fin r → ℝ ↦ c₀ * siegelIntegrand g β (hermFromCoords r (u + u₀)) α γ :=
    funext fun u ↦ by
      unfold siegelIntegrand
      rw [hermFromCoords_add, hermFromCoords_hermToCoords hX₀,
        show -2 * (Real.pi : ℂ) * Complex.I * (hermTracePairing β (hermFromCoords r u) : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * (hermTracePairing β X₀ : ℂ) +
            (-2 * (Real.pi : ℂ) * Complex.I * (hermTracePairing β (hermFromCoords r u + X₀) : ℂ))
          by rw [hermTracePairing_add_right, Complex.ofReal_add]
             ring, Complex.exp_add]
      dsimp [c₀]
      ring
  rw [hpt, MeasureTheory.integral_const_mul]
  congr 1
  exact MeasureTheory.integral_add_right_eq_self
    (fun v ↦ siegelIntegrand g β (hermFromCoords r v) α γ) u₀
/-- Congruence covariance `ξ_r(hᴴ g h, β, α, γ) = ‖det h‖^{2r - 2(α + γ)} ξ_r(g, h β hᴴ, α, γ)`. -/
theorem confluentSiegelXi_hermCongr {r : ℕ} (hr : 2 ≤ r) {h g β : Matrix (Fin r) (Fin r) ℂ}
    (hg : g.IsHermitian) (hgpos : 0 < detReal g) (hh : IsUnit h.det) {α γ : ℂ}
    (hconv : InSiegelConvergenceHalfPlane r α γ) :
    1 < (α + γ).re ∧ confluentSiegelXi r (hermCongr h g) β α γ =
      (Complex.normSq h.det : ℂ) ^ ((r : ℂ) - (α + γ)) *
        confluentSiegelXi r g (hermCongr hᴴ β) α γ := by
  refine ⟨(re_gt_one_of_inSiegelConvergenceHalfPlane hr hconv).1, ?_⟩
  let e := hermCongrCoordsEquiv r h hh
  have hcne : (Complex.normSq h.det : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Complex.normSq_pos.mpr hh.ne_zero))
  have hjac : confluentSiegelXi r (hermCongr h g) β α γ = ((Complex.normSq h.det : ℂ) ^ r) *
      ∫ v, siegelIntegrand (hermCongr h g) β (hermFromCoords r (e v)) α γ := by
    unfold confluentSiegelXi
    rw [integral_comp_symm_coords e, show |LinearMap.det (e : (Fin r × Fin r → ℝ) →ₗ[ℝ] _)| =
      (Complex.normSq h.det) ^ r from abs_det_hermCongrCoords r h, Complex.ofReal_pow]
  have hint : (∫ v, siegelIntegrand (hermCongr h g) β (hermFromCoords r (e v)) α γ) =
      ((Complex.normSq h.det : ℂ) ^ (-α) * (Complex.normSq h.det : ℂ) ^ (-γ)) *
        confluentSiegelXi r g (hermCongr hᴴ β) α γ := by
    unfold confluentSiegelXi
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only
    rw [show hermFromCoords r (e v) = hermCongr h (hermFromCoords r v) from
      hermFromCoords_hermToCoords (isHermitian_hermCongr h (isHermitian_hermFromCoords r v))]
    unfold siegelIntegrand
    rw [hermTracePairing_hermCongr, show -hermCongr h (hermFromCoords r v) =
        hermCongr h (-hermFromCoords r v) by simp [hermCongr],
      (hermTubeDetPow_hermCongr hr hg hgpos hh (-α)).2,
      (hermTubeDetPow_hermCongr hr hg hgpos hh (-γ)).2]
    ring
  rw [hjac, hint, ← mul_assoc]
  congr 1
  rw [← Complex.cpow_natCast (Complex.normSq h.det : ℂ) r, ← Complex.cpow_add _ _ hcne,
    ← Complex.cpow_add _ _ hcne]
  congr 1
  ring
/-- Negation-swap symmetry `ξ_r(g, -β, α, γ) = ξ_r(g, β, γ, α)` under `X ↦ -X`. -/
theorem confluentSiegelXi_neg_beta {r : ℕ} (hr : 2 ≤ r) (g β : Matrix (Fin r) (Fin r) ℂ)
    {α γ : ℂ} (hconv : InSiegelConvergenceHalfPlane r α γ) :
    InSiegelConvergenceHalfPlane r γ α ∧ 1 < (α + γ).re ∧
      confluentSiegelXi r g (-β) α γ = confluentSiegelXi r g β γ α := by
  refine ⟨inSiegelConvergenceHalfPlane_symm hconv,
    (re_gt_one_of_inSiegelConvergenceHalfPlane hr hconv).1, ?_⟩
  unfold confluentSiegelXi
  rw [← MeasureTheory.integral_neg_eq_self
    (fun u : Fin r × Fin r → ℝ ↦ siegelIntegrand g (-β) (hermFromCoords r u) α γ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  change siegelIntegrand g (-β) (hermFromCoords r (-u)) α γ =
    siegelIntegrand g β (hermFromCoords r u) γ α
  rw [hermFromCoords_neg, siegelIntegrand_neg]
/-- Adjoint / complex-conjugation laws for `confluentSiegelXi` when `g` is Hermitian. -/
theorem confluentSiegelXi_conj {r : ℕ} (hr : 2 ≤ r) {g : Matrix (Fin r) (Fin r) ℂ}
    (hg : g.IsHermitian) (β : Matrix (Fin r) (Fin r) ℂ) {α γ : ℂ}
    (hconv : InSiegelConvergenceHalfPlane r α γ) :
    star (confluentSiegelXi r g β α γ) = confluentSiegelXi r g (-β) (star γ) (star α) ∧
      star (confluentSiegelXi r g β α γ) = confluentSiegelXi r g β (star α) (star γ) := by
  have hfirst : star (confluentSiegelXi r g β α γ) =
      confluentSiegelXi r g (-β) (star γ) (star α) := by
    unfold confluentSiegelXi
    rw [Complex.star_def, ← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    let X := hermFromCoords r u
    have hX : X.IsHermitian := isHermitian_hermFromCoords r u
    change (starRingEnd ℂ) (siegelIntegrand g β X α γ) =
      siegelIntegrand g (-β) X (star γ) (star α)
    unfold siegelIntegrand
    rw [map_mul, map_mul, ← Complex.exp_conj, show (starRingEnd ℂ)
        (-2 * (Real.pi : ℂ) * Complex.I * (hermTracePairing β X : ℂ)) =
        -2 * (Real.pi : ℂ) * Complex.I * (hermTracePairing (-β) X : ℂ) by
      simp only [hermTracePairing_neg_left, Complex.ofReal_neg, map_mul, map_neg, map_ofNat,
        Complex.conj_ofReal, Complex.conj_I]
      ring, ← Complex.star_def, hermTubeDetPow_conj hg hX.neg, neg_neg, star_neg,
      hermTubeDetPow_conj hg hX, star_neg]
    ring
  exact ⟨hfirst, hfirst.trans (confluentSiegelXi_neg_beta hr g β
    (inSiegelConvergenceHalfPlane_symm (inSiegelConvergenceHalfPlane_conj hconv))).2.2⟩
/-- Shimura's Gamma-normalized confluent Siegel integral on the convergent half-plane. -/
noncomputable def omegaSiegelRaw (r : ℕ) (g β : Matrix (Fin r) (Fin r) ℂ) (α γ : ℂ) : ℂ :=
  (detReal g : ℂ) ^ (α + γ - (r : ℂ)) * invSiegelGamma r α * invSiegelGamma r γ *
    confluentSiegelXi r g β α γ
/-- Strict `GL_r(ℂ)` invariance and `β = 0` parameter symmetry of `omegaSiegelRaw`. -/
theorem omegaSiegelRaw_invariance_and_zero_symm {r : ℕ} (hr : 2 ≤ r)
    {h g β : Matrix (Fin r) (Fin r) ℂ} (hg : g.IsHermitian) (hgpos : 0 < detReal g)
    (hh : IsUnit h.det) {α γ : ℂ} (hconv : InSiegelConvergenceHalfPlane r α γ) :
    omegaSiegelRaw r (hermCongr h g) β α γ = omegaSiegelRaw r g (hermCongr hᴴ β) α γ ∧
      omegaSiegelRaw r g 0 α γ = omegaSiegelRaw r g 0 γ α := by
  refine ⟨?_, ?_⟩
  · unfold omegaSiegelRaw
    rw [detReal_hermCongr h hg, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (Complex.normSq_nonneg h.det) (le_of_lt hgpos),
      (confluentSiegelXi_hermCongr hr hg hgpos hh hconv).2]
    have hcne : (Complex.normSq h.det : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Complex.normSq_pos.mpr hh.ne_zero))
    have hcancel : (Complex.normSq h.det : ℂ) ^ (α + γ - (r : ℂ)) *
        (Complex.normSq h.det : ℂ) ^ ((r : ℂ) - (α + γ)) = 1 := by
      rw [← Complex.cpow_add _ _ hcne, show α + γ - (r : ℂ) + ((r : ℂ) - (α + γ)) = 0 by ring,
        Complex.cpow_zero]
    linear_combination ((detReal g : ℂ) ^ (α + γ - (r : ℂ)) * invSiegelGamma r α *
      invSiegelGamma r γ * confluentSiegelXi r g (hermCongr hᴴ β) α γ) * hcancel
  · unfold omegaSiegelRaw
    have h0 := (confluentSiegelXi_neg_beta hr g 0 hconv).2.2
    rw [neg_zero] at h0
    rw [h0, add_comm α γ]
    ring

/-! ### 4. Contiguity Continuation (Shimura Thm. 3.1) and Functional Equation (Thm. 4.2) -/

/-- Symmetric shift threshold `N` raising `(α, γ)` into the positive convergent chamber. -/
noncomputable def siegelShiftCount (r : ℕ) (α γ : ℂ) : ℕ :=
  Nat.floor (max 0 (max ((r : ℝ) - (α + γ).re) ((r : ℝ) - min α.re γ.re))) + 1
/-- Symmetry `siegelShiftCount r α γ = siegelShiftCount r γ α`. -/
theorem siegelShiftCount_symm (r : ℕ) (α γ : ℂ) :
    siegelShiftCount r α γ = siegelShiftCount r γ α := by
  rw [siegelShiftCount, siegelShiftCount, add_comm α γ, min_comm]
/-- For `1 ≤ r`, `N = siegelShiftCount r α γ` places `(α + N, γ + N)` in the convergent chamber. -/
theorem siegelShiftCount_in_chamber {r : ℕ} (hr : 1 ≤ r) (α γ : ℂ) :
    ((r : ℝ) - 1) < (α + (siegelShiftCount r α γ : ℂ)).re ∧
      ((r : ℝ) - 1) < (γ + (siegelShiftCount r α γ : ℂ)).re ∧
      InSiegelConvergenceHalfPlane r (α + (siegelShiftCount r α γ : ℂ))
        (γ + (siegelShiftCount r α γ : ℂ)) := by
  let N := siegelShiftCount r α γ
  have hmax : max ((r : ℝ) - (α + γ).re) ((r : ℝ) - min α.re γ.re) < (N : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) (by
      dsimp [N, siegelShiftCount]
      push_cast
      exact Nat.lt_floor_add_one _)
  have hsum : (r : ℝ) - (α + γ).re < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hmax
  have hmin : (r : ℝ) - min α.re γ.re < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hmax
  have hα : α.re ≥ min α.re γ.re := min_le_left _ _
  have hγ : γ.re ≥ min α.re γ.re := min_le_right _ _
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  unfold InSiegelConvergenceHalfPlane
  simp only [Complex.add_re, Complex.natCast_re] at hsum ⊢
  exact ⟨by linarith, by linarith, by linarith⟩
/-- Bundled genus-`r` confluent contiguity family `(g, β, Ξ, D)`. -/
@[scoped ext]
structure ConfluentShiftFamily (r : ℕ) where
  /-- Interior positive-definite Hermitian matrix `g ∈ P_r`. -/
  coneMatrix : Matrix (Fin r) (Fin r) ℂ
  /-- Dual positive-definite Hermitian Fourier matrix `β ∈ P_r`. -/
  fourierMatrix : Matrix (Fin r) (Fin r) ℂ
  /-- Unnormalized Siegel kernel `Ξ(α, γ)` holomorphic on the positive chamber. -/
  rawKernel : ℂ × ℂ → ℂ
  /-- Holomorphic Capelli contiguity factor `D(α, γ)` shifting `(α, γ) ↦ (α + 1, γ + 1)`. -/
  shiftPolynomial : ℂ × ℂ → ℂ
/-- Iterated `N`-step Capelli shift factor `∏_{m=0}^{N-1} D(α + m, γ + m)`. -/
def iteratedShiftPoly {r : ℕ} (K : ConfluentShiftFamily r) (N : ℕ) (α γ : ℂ) : ℂ :=
  ∏ m ∈ Finset.range N, K.shiftPolynomial (α + (m : ℂ), γ + (m : ℂ))
/-- Zero-depth evaluation `iteratedShiftPoly K 0 α γ = 1`. -/
@[scoped simp] theorem iteratedShiftPoly_zero {r : ℕ} (K : ConfluentShiftFamily r) (α γ : ℂ) :
    iteratedShiftPoly K 0 α γ = 1 := rfl
/-- Depth-`N` contiguity expression for Shimura's `ω_r(g, β, α, γ)`. -/
noncomputable def shimuraOmegaAtDepth {r : ℕ} (K : ConfluentShiftFamily r) (N : ℕ) (α γ : ℂ) : ℂ :=
  (detReal K.coneMatrix : ℂ) ^ (α + γ - (r : ℂ)) * invSiegelGamma r (α + (N : ℂ)) *
    invSiegelGamma r (γ + (N : ℂ)) * iteratedShiftPoly K N α γ *
    K.rawKernel (α + (N : ℂ), γ + (N : ℂ))
/-- Shimura's entire Gamma-normalized confluent hypergeometric function `ω_r(g, β, α, γ)`. -/
noncomputable def shimuraOmega {r : ℕ} (K : ConfluentShiftFamily r) (α γ : ℂ) : ℂ :=
  shimuraOmegaAtDepth K (siegelShiftCount r α γ) α γ
/-- Predicate characterizing a Shimura confluent contiguity family on `P_r × P_r` (`2 ≤ r`). -/
def IsShimuraShiftFamily {r : ℕ} (K : ConfluentShiftFamily r) : Prop :=
  2 ≤ r ∧ K.coneMatrix.PosDef ∧ K.fourierMatrix.PosDef ∧
    DifferentiableOn ℂ K.rawKernel
      {p : ℂ × ℂ | ((r : ℝ) - 1) < p.1.re ∧ ((r : ℝ) - 1) < p.2.re ∧
        InSiegelConvergenceHalfPlane r p.1 p.2} ∧
    Differentiable ℂ K.shiftPolynomial ∧ ∀ α γ : ℂ, ((r : ℝ) - 1) < α.re → ((r : ℝ) - 1) < γ.re →
      InSiegelConvergenceHalfPlane r α γ →
        cayleyPoly r α * cayleyPoly r γ * K.rawKernel (α, γ) =
          K.shiftPolynomial (α, γ) * K.rawKernel (α + 1, γ + 1)
/-- Symmetry condition for positive-definite Fourier mode `β > 0`. -/
def IsSymmetricShiftFamily {r : ℕ} (K : ConfluentShiftFamily r) : Prop :=
  (∀ α γ : ℂ, ((r : ℝ) - 1) < α.re → ((r : ℝ) - 1) < γ.re →
    InSiegelConvergenceHalfPlane r α γ → K.rawKernel (α, γ) = K.rawKernel (γ, α)) ∧
  ∀ α γ : ℂ, K.shiftPolynomial (α, γ) = K.shiftPolynomial (γ, α)
private lemma invSiegelGamma_succ_mul_cayley {r : ℕ} {s : ℂ} (hs : ((r : ℝ) - 1) < s.re) :
    invSiegelGamma r (s + 1) * cayleyPoly r s = invSiegelGamma r s := by
  have heq := invSiegelGamma_eq_pochhammer_mul (r := r) (N := 1) (s := s)
    (by push_cast
        linarith)
  simp only [pochhammerSiegel, Finset.prod_range_one, Nat.cast_zero, add_zero, Nat.cast_one] at heq
  rw [heq]
  ring
private lemma shimuraOmegaAtDepth_succ {r : ℕ} {K : ConfluentShiftFamily r}
    (hK : IsShimuraShiftFamily K) (N : ℕ) {α γ : ℂ}
    (hα : ((r : ℝ) - 1) < (α + (N : ℂ)).re) (hγ : ((r : ℝ) - 1) < (γ + (N : ℂ)).re)
    (hconv : InSiegelConvergenceHalfPlane r (α + (N : ℂ)) (γ + (N : ℂ))) :
    shimuraOmegaAtDepth K (N + 1) α γ = shimuraOmegaAtDepth K N α γ := by
  have hstep := hK.2.2.2.2.2 (α + (N : ℂ)) (γ + (N : ℂ)) hα hγ hconv
  unfold shimuraOmegaAtDepth
  rw [show iteratedShiftPoly K (N + 1) α γ = iteratedShiftPoly K N α γ *
      K.shiftPolynomial (α + (N : ℂ), γ + (N : ℂ)) from Finset.prod_range_succ _ N,
    show α + ((N + 1 : ℕ) : ℂ) = (α + (N : ℂ)) + 1 by push_cast
                                                      ring,
    show γ + ((N + 1 : ℕ) : ℂ) = (γ + (N : ℂ)) + 1 by push_cast
                                                      ring]
  linear_combination
    ((detReal K.coneMatrix : ℂ) ^ (α + γ - (r : ℂ)) * invSiegelGamma r (α + (N : ℂ) + 1) *
      invSiegelGamma r (γ + (N : ℂ) + 1) * iteratedShiftPoly K N α γ) * hstep.symm +
    ((detReal K.coneMatrix : ℂ) ^ (α + γ - (r : ℂ)) *
      (invSiegelGamma r (γ + (N : ℂ) + 1) * cayleyPoly r (γ + (N : ℂ))) *
      iteratedShiftPoly K N α γ * K.rawKernel (α + (N : ℂ), γ + (N : ℂ))) *
      invSiegelGamma_succ_mul_cayley hα +
    ((detReal K.coneMatrix : ℂ) ^ (α + γ - (r : ℂ)) * invSiegelGamma r (α + (N : ℂ)) *
      iteratedShiftPoly K N α γ * K.rawKernel (α + (N : ℂ), γ + (N : ℂ))) *
      invSiegelGamma_succ_mul_cayley hγ
private lemma shimuraOmegaAtDepth_add {r : ℕ} {K : ConfluentShiftFamily r}
    (hK : IsShimuraShiftFamily K) (N : ℕ) {α γ : ℂ}
    (hα : ((r : ℝ) - 1) < (α + (N : ℂ)).re) (hγ : ((r : ℝ) - 1) < (γ + (N : ℂ)).re)
    (hconv : InSiegelConvergenceHalfPlane r (α + (N : ℂ)) (γ + (N : ℂ))) :
    ∀ k : ℕ, shimuraOmegaAtDepth K (N + k) α γ = shimuraOmegaAtDepth K N α γ
  | 0 => rfl
  | k + 1 => (shimuraOmegaAtDepth_succ hK (N + k)
      (by simp only [Complex.add_re, Complex.natCast_re, Nat.cast_add] at hα ⊢
          linarith)
      (by simp only [Complex.add_re, Complex.natCast_re, Nat.cast_add] at hγ ⊢
          linarith)
      (by simp only [InSiegelConvergenceHalfPlane, Complex.add_re, Complex.natCast_re,
            Nat.cast_add] at hconv ⊢
          linarith)).trans (shimuraOmegaAtDepth_add hK N hα hγ hconv k)
/-- Shift-depth independence of `shimuraOmega` across all admissible chamber depths `M`. -/
theorem shimuraOmega_eq_atDepth {r : ℕ} {K : ConfluentShiftFamily r}
    (hK : IsShimuraShiftFamily K) {M : ℕ} {α γ : ℂ}
    (hα : ((r : ℝ) - 1) < (α + (M : ℂ)).re) (hγ : ((r : ℝ) - 1) < (γ + (M : ℂ)).re)
    (hconv : InSiegelConvergenceHalfPlane r (α + (M : ℂ)) (γ + (M : ℂ))) :
    shimuraOmega K α γ = shimuraOmegaAtDepth K M α γ := by
  have hN₀ := siegelShiftCount_in_chamber (le_trans (by decide : 1 ≤ 2) hK.1) α γ
  by_cases hle : siegelShiftCount r α γ ≤ M
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact (shimuraOmegaAtDepth_add hK (siegelShiftCount r α γ) hN₀.1 hN₀.2.1 hN₀.2.2 k).symm
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hle)
    unfold shimuraOmega
    rw [hk]
    exact shimuraOmegaAtDepth_add hK M hα hγ hconv k
/-- Agreement of `shimuraOmega` with the unshifted Gamma-normalized ratio on the chamber. -/
theorem shimuraOmega_eq_unshifted {r : ℕ} {K : ConfluentShiftFamily r}
    (hK : IsShimuraShiftFamily K) (hgpos : 0 < detReal K.coneMatrix)
    (hgunit : IsUnit K.coneMatrix.det) {α γ : ℂ}
    (hα : ((r : ℝ) - 1) < α.re) (hγ : ((r : ℝ) - 1) < γ.re)
    (hconv : InSiegelConvergenceHalfPlane r α γ)
    (hΓα : siegelGamma r α ≠ 0) (hΓγ : siegelGamma r γ ≠ 0) :
    (detReal K.coneMatrix : ℂ) ≠ 0 ∧ K.coneMatrix.det ≠ 0 ∧
      siegelGamma r α * invSiegelGamma r α = 1 ∧
      siegelGamma r γ * invSiegelGamma r γ = 1 ∧
      shimuraOmega K α γ = (detReal K.coneMatrix : ℂ) ^ (α + γ - (r : ℂ)) *
        (siegelGamma r α)⁻¹ * (siegelGamma r γ)⁻¹ * K.rawKernel (α, γ) := by
  refine ⟨Complex.ofReal_ne_zero.mpr (ne_of_gt hgpos), hgunit.ne_zero,
    mul_inv_cancel₀ hΓα, mul_inv_cancel₀ hΓγ, ?_⟩
  simpa [shimuraOmegaAtDepth, iteratedShiftPoly, invSiegelGamma] using
    shimuraOmega_eq_atDepth hK (M := 0) (by simpa using hα) (by simpa using hγ)
      (by simpa using hconv)
/-- Shimura (1982), Theorem 3.1: entire holomorphy of `shimuraOmega K` on `ℂ × ℂ`. -/
theorem differentiable_shimuraOmega {r : ℕ} {K : ConfluentShiftFamily r}
    (hK : IsShimuraShiftFamily K) : Differentiable ℂ (fun p : ℂ × ℂ ↦ shimuraOmega K p.1 p.2) := by
  intro p₀
  let M := siegelShiftCount r p₀.1 p₀.2
  have hp₀M := siegelShiftCount_in_chamber (le_trans (by decide : 1 ≤ 2) hK.1) p₀.1 p₀.2
  let C : Set (ℂ × ℂ) := {q : ℂ × ℂ | ((r : ℝ) - 1) < q.1.re ∧ ((r : ℝ) - 1) < q.2.re ∧
    InSiegelConvergenceHalfPlane r q.1 q.2}
  have hCopen : IsOpen C :=
    IsOpen.and (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst))
      (IsOpen.and (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd))
        (isOpen_lt continuous_const (Complex.continuous_re.comp
          (continuous_fst.add continuous_snd))))
  have hUopen : IsOpen ((fun p : ℂ × ℂ ↦ (p.1 + (M : ℂ), p.2 + (M : ℂ))) ⁻¹' C) :=
    hCopen.preimage ((continuous_fst.add continuous_const).prodMk
      (continuous_snd.add continuous_const))
  have hgne : (detReal K.coneMatrix : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (detReal_pos_of_posDef hK.2.1))
  have hpow : DifferentiableAt ℂ
      (fun p : ℂ × ℂ ↦ (detReal K.coneMatrix : ℂ) ^ (p.1 + p.2 - (r : ℂ))) p₀ := by
    rw [show (fun p : ℂ × ℂ ↦ (detReal K.coneMatrix : ℂ) ^ (p.1 + p.2 - (r : ℂ))) =
      fun p : ℂ × ℂ ↦ Complex.exp (Complex.log (detReal K.coneMatrix : ℂ) *
        (p.1 + p.2 - (r : ℂ))) from funext fun _ ↦ Complex.cpow_def_of_ne_zero hgne _]
    exact DifferentiableAt.cexp (((differentiableAt_fst.add differentiableAt_snd).sub_const
      (r : ℂ)).const_mul _)
  have hpoly : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ iteratedShiftPoly K M p.1 p.2) p₀ :=
    diffAt_finset_prod (Finset.range M)
      (fun m (p : ℂ × ℂ) ↦ K.shiftPolynomial (p.1 + (m : ℂ), p.2 + (m : ℂ))) p₀ fun m _ ↦
      (hK.2.2.2.2.1 _).comp p₀
        ((differentiableAt_fst.add_const (m : ℂ)).prodMk (differentiableAt_snd.add_const (m : ℂ)))
  refine (((((hpow.mul ((differentiable_invSiegelGamma r _).comp p₀
      (differentiableAt_fst.add_const (M : ℂ)))).mul
    ((differentiable_invSiegelGamma r _).comp p₀ (differentiableAt_snd.add_const (M : ℂ)))).mul
    hpoly).mul ((hK.2.2.2.1.differentiableAt (hCopen.mem_nhds hp₀M)).comp p₀
      ((differentiableAt_fst.add_const (M : ℂ)).prodMk
        (differentiableAt_snd.add_const (M : ℂ))))).congr_of_eventuallyEq ?_)
  filter_upwards [hUopen.mem_nhds hp₀M] with p hp
  exact shimuraOmega_eq_atDepth hK hp.1 hp.2.1 hp.2.2
/-- Shimura (1982), Theorem 4.2: functional equation `shimuraOmega K α γ = shimuraOmega K γ α`. -/
theorem shimuraOmega_functional_eq {r : ℕ} {K : ConfluentShiftFamily r}
    (hK : IsShimuraShiftFamily K) (hSym : IsSymmetricShiftFamily K) (α γ : ℂ) :
    0 < detReal K.fourierMatrix ∧ shimuraOmega K α γ = shimuraOmega K γ α := by
  refine ⟨detReal_pos_of_posDef hK.2.2.1, ?_⟩
  let N := siegelShiftCount r α γ
  have hN := siegelShiftCount_in_chamber (le_trans (by decide : 1 ≤ 2) hK.1) α γ
  unfold shimuraOmega
  rw [← siegelShiftCount_symm r α γ]
  change shimuraOmegaAtDepth K N α γ = shimuraOmegaAtDepth K N γ α
  unfold shimuraOmegaAtDepth
  rw [show iteratedShiftPoly K N α γ = iteratedShiftPoly K N γ α from
    Finset.prod_congr rfl fun m _ ↦ hSym.2 (α + (m : ℂ)) (γ + (m : ℂ)),
    hSym.1 (α + (N : ℂ)) (γ + (N : ℂ)) hN.1 hN.2.1 hN.2.2, add_comm α γ]
  ring
/-- Canonical genus-`r` confluent hypergeometric contiguity family attached to `P ∈ P_r × P_r`. -/
noncomputable def betaConfluentFamily (r : ℕ) (P : HermitianConePair r) :
    ConfluentShiftFamily r where
  coneMatrix := P.coneMatrix
  fourierMatrix := P.fourierMatrix
  rawKernel := fun p ↦
    Complex.exp (-2 * (Real.pi : ℂ) * (pairTraceScalar P : ℂ)) *
      ((detReal P.coneMatrix / detReal P.fourierMatrix : ℝ) : ℂ) ^ ((r : ℂ) - p.1 - p.2) *
      siegelGamma r p.1 * siegelGamma r p.2 * invSiegelGamma r (p.1 + p.2 + (r : ℂ))
  shiftPolynomial := fun p ↦
    ((detReal P.coneMatrix / detReal P.fourierMatrix : ℝ) : ℂ) ^ 2 *
      cayleyPoly r (p.1 + p.2 + (r : ℂ)) * cayleyPoly r (p.1 + p.2 + (r : ℂ) + 1)
/-- `betaConfluentFamily r P` satisfies `IsShimuraShiftFamily` and `IsSymmetricShiftFamily`. -/
theorem isShimuraAndSymmetric_betaConfluentFamily {r : ℕ} {P : HermitianConePair r}
    (hP : IsPosDefConePair P) : IsShimuraShiftFamily (betaConfluentFamily r P) ∧
      IsSymmetricShiftFamily (betaConfluentFamily r P) := by
  let q : ℂ := ((detReal P.coneMatrix / detReal P.fourierMatrix : ℝ) : ℂ)
  have hqne : q ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt
    (div_pos (detReal_pos_of_posDef hP.2.1) (detReal_pos_of_posDef hP.2.2)))
  refine ⟨⟨hP.1, hP.2.1, hP.2.2, fun p₀ hp₀ ↦ DifferentiableAt.differentiableWithinAt ?_,
    fun p₀ ↦ ?_, fun α γ hα hγ hconv ↦ ?_⟩,
    ⟨fun α γ _ _ _ ↦ ?_, fun α γ ↦ by dsimp [betaConfluentFamily]
                                      rw [add_comm α γ]⟩⟩
  · have hq_diff : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ q ^ ((r : ℂ) - p.1 - p.2)) p₀ := by
      rw [show (fun p : ℂ × ℂ ↦ q ^ ((r : ℂ) - p.1 - p.2)) =
        fun p : ℂ × ℂ ↦ Complex.exp (Complex.log q * ((r : ℂ) - p.1 - p.2)) from
        funext fun _ ↦ Complex.cpow_def_of_ne_zero hqne _]
      exact DifferentiableAt.cexp ((((differentiableAt_const (r : ℂ)).sub
        differentiableAt_fst).sub differentiableAt_snd).const_mul _)
    exact ((((hq_diff.const_mul _).mul
      ((differentiableAt_siegelGamma_of_re_gt hp₀.1).comp p₀ differentiableAt_fst)).mul
      ((differentiableAt_siegelGamma_of_re_gt hp₀.2.1).comp p₀ differentiableAt_snd)).mul
      ((differentiable_invSiegelGamma r _).comp p₀
        ((differentiableAt_fst.add differentiableAt_snd).add_const (r : ℂ))))
  · exact ((differentiableAt_const _).mul
      ((differentiable_cayleyPoly r _).comp p₀
        ((differentiableAt_fst.add differentiableAt_snd).add_const (r : ℂ)))).mul
      ((differentiable_cayleyPoly r _).comp p₀
        (((differentiableAt_fst.add differentiableAt_snd).add_const (r : ℂ)).add_const 1))
  · dsimp only [betaConfluentFamily]
    have hΓα1 := siegelGamma_add_one (r := r) (s := α) fun j hj hEq ↦
      (isNonPolarSiegelGamma_of_re_gt hα).1 j hj 0 (by simpa using hEq)
    have hΓγ1 := siegelGamma_add_one (r := r) (s := γ) fun j hj hEq ↦
      (isNonPolarSiegelGamma_of_re_gt hγ).1 j hj 0 (by simpa using hEq)
    have hinv2 := invSiegelGamma_eq_pochhammer_mul (r := r) (N := 2) (s := α + γ + (r : ℂ)) (by
      unfold InSiegelConvergenceHalfPlane at hconv
      simp only [Complex.add_re, Complex.natCast_re] at hconv ⊢
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      push_cast
      linarith)
    have hpoch2 : pochhammerSiegel r 2 (α + γ + (r : ℂ)) =
        cayleyPoly r (α + γ + (r : ℂ)) * cayleyPoly r (α + γ + (r : ℂ) + 1) := by
      rw [pochhammerSiegel_succ, pochhammerSiegel_succ, pochhammerSiegel_zero]
      simp
    have hq_step : q ^ ((r : ℂ) - (α + 1) - (γ + 1)) * q ^ 2 = q ^ ((r : ℂ) - α - γ) := by
      rw [show q ^ 2 = q ^ ((2 : ℕ) : ℂ) from (Complex.cpow_natCast q 2).symm,
        ← Complex.cpow_add _ _ hqne]
      congr 1
      push_cast
      ring
    rw [hΓα1, hΓγ1, show (α + 1) + (γ + 1) + (r : ℂ) = α + γ + (r : ℂ) + ((2 : ℕ) : ℂ) by
      push_cast
      ring, hinv2, hpoch2]
    change _ = q ^ 2 * _ * _ * (_ * q ^ ((r : ℂ) - (α + 1) - (γ + 1)) * _ * _ * _)
    linear_combination -((Complex.exp (-2 * (Real.pi : ℂ) * (pairTraceScalar P : ℂ))) *
      cayleyPoly r α * cayleyPoly r γ * siegelGamma r α * siegelGamma r γ *
      cayleyPoly r (α + γ + (r : ℂ)) * cayleyPoly r (α + γ + (r : ℂ) + 1) *
      invSiegelGamma r (α + γ + (r : ℂ) + ((2 : ℕ) : ℂ))) * hq_step
  · dsimp [betaConfluentFamily]
    rw [show (r : ℂ) - α - γ = (r : ℂ) - γ - α by ring, add_comm α γ]
    ring

/-! ### 5. Coupled Non-Diagonal `r = 2, 3` Ground Realizations and Sharpness Counterexamples -/

/-- Coupled off-diagonal `2 × 2` positive-definite Hermitian matrix `[[3, 1 + i], [1 - i, 2]]`. -/
def coneMatGenus2 : Matrix (Fin 2) (Fin 2) ℂ :=
  hermCongr (Matrix.of ![![1, 1 + Complex.I], ![1 + Complex.I, 0]]) 1
/-- Coupled off-diagonal `2 × 2` positive-definite Hermitian matrix `[[2, -i], [i, 3]]`. -/
def fourierMatGenus2 : Matrix (Fin 2) (Fin 2) ℂ :=
  hermCongr (Matrix.of ![![1, -1], ![Complex.I, 1 + Complex.I]]) 1
/-- Ground `r = 2` coupled Hermitian cone pair `(coneMatGenus2, fourierMatGenus2)`. -/
def coupledConePairGenus2 : HermitianConePair 2 := ⟨coneMatGenus2, fourierMatGenus2⟩
/-- Ground `r = 2` coupled confluent hypergeometric contiguity family. -/
noncomputable def coupledShiftFamilyGenus2 : ConfluentShiftFamily 2 :=
  betaConfluentFamily 2 coupledConePairGenus2
/-- Coupled off-diagonal `3 × 3` positive-definite Hermitian cone matrix `g₃ = L₃ᴴ L₃`. -/
def coneMatGenus3 : Matrix (Fin 3) (Fin 3) ℂ :=
  hermCongr (Matrix.of ![![1, 1, Complex.I], ![0, 2, 1 - Complex.I], ![0, 0, 1]]) 1
/-- Coupled off-diagonal `3 × 3` positive-definite Hermitian Fourier matrix `β₃ = M₃ᴴ M₃`. -/
def fourierMatGenus3 : Matrix (Fin 3) (Fin 3) ℂ :=
  hermCongr (Matrix.of ![![2, -Complex.I, 1], ![0, 1, Complex.I], ![0, 0, 2]]) 1
/-- Ground `r = 3` coupled Hermitian cone pair `(coneMatGenus3, fourierMatGenus3)`. -/
def coupledConePairGenus3 : HermitianConePair 3 := ⟨coneMatGenus3, fourierMatGenus3⟩
/-- Ground `r = 3` coupled confluent hypergeometric contiguity family. -/
noncomputable def coupledShiftFamilyGenus3 : ConfluentShiftFamily 3 :=
  betaConfluentFamily 3 coupledConePairGenus3
/-- Indefinite signature-`(1, 1)` Hermitian `2 × 2` matrix `[[1, 2 + i], [2 - i, 1]]`. -/
def indefiniteMatGenus2 : Matrix (Fin 2) (Fin 2) ℂ :=
  hermFromCoords 2 fun p ↦ if p.1 = p.2 then 1 else if p.1 < p.2 then 2 else 1
/-- Indefinite `2 × 2` Hermitian cone pair exhibiting breakdown of positive-definiteness. -/
def indefinitePairGenus2 : HermitianConePair 2 := ⟨indefiniteMatGenus2, fourierMatGenus2⟩
/-- Explicit off-diagonal entries of `coneMatGenus2` and `fourierMatGenus2`. -/
theorem coneAndFourierMatGenus2_entries :
    coneMatGenus2 0 0 = 3 ∧ coneMatGenus2 0 1 = 1 + Complex.I ∧
      fourierMatGenus2 0 1 = -Complex.I ∧ fourierMatGenus2 1 1 = 3 := by
  simp only [coneMatGenus2, fourierMatGenus2, hermCongr, Matrix.mul_one, Matrix.mul_apply,
    Fin.sum_univ_two, conjTranspose_apply, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by norm_num [Complex.ext_iff], by norm_num [Complex.ext_iff],
    by norm_num [Complex.ext_iff], by norm_num [Complex.ext_iff]⟩
/-- Explicit off-diagonal entries of `coneMatGenus3` and `fourierMatGenus3`. -/
theorem coneAndFourierMatGenus3_entries : coneMatGenus3 0 1 = 1 ∧ coneMatGenus3 0 2 = Complex.I ∧
      fourierMatGenus3 0 1 = -2 * Complex.I ∧ fourierMatGenus3 1 2 = 2 * Complex.I := by
  simp only [coneMatGenus3, fourierMatGenus3, hermCongr, Matrix.mul_one, Matrix.mul_apply,
    Fin.sum_univ_three, conjTranspose_apply, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  exact ⟨by norm_num [Complex.ext_iff], by norm_num [Complex.ext_iff],
    by norm_num [Complex.ext_iff], by norm_num [Complex.ext_iff]⟩
/-- Closed `0`-binder verification of `coupledConePairGenus2` (`detReal g₂ = 4, detReal β₂ = 5`). -/
theorem coupledConePairGenus2_verified : IsPosDefConePair coupledConePairGenus2 ∧
      coupledConePairGenus2.coneMatrix 0 1 = 1 + Complex.I ∧
      coupledConePairGenus2.coneMatrix ≠ coupledConePairGenus2.fourierMatrix ∧
      detReal coupledConePairGenus2.coneMatrix = 4 ∧
      detReal coupledConePairGenus2.fourierMatrix = 5 := by
  let U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1 + Complex.I], ![1 + Complex.I, 0]]
  let V : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, -1], ![Complex.I, 1 + Complex.I]]
  have hdetU : U.det = -2 * Complex.I := by norm_num [Matrix.det_fin_two, U, Complex.ext_iff]
  have hdetV : V.det = 1 + 2 * Complex.I := by norm_num [Matrix.det_fin_two, V, Complex.ext_iff]
  have hd1 : detReal coupledConePairGenus2.coneMatrix = 4 :=
    (detReal_hermCongr U Matrix.PosDef.one.isHermitian).trans <| by
      rw [hdetU]
      norm_num [detReal, Complex.normSq_apply]
  have hd2 : detReal coupledConePairGenus2.fourierMatrix = 5 :=
    (detReal_hermCongr V Matrix.PosDef.one.isHermitian).trans <| by
      rw [hdetV]
      norm_num [detReal, Complex.normSq_apply]
  refine ⟨⟨by decide, (posDef_hermCongr (by decide : 2 ≤ 2) Matrix.PosDef.one
      (isUnit_iff_ne_zero.mpr (ne_of_eq_of_ne hdetU (by norm_num [Complex.ext_iff])))).2,
    (posDef_hermCongr (by decide : 2 ≤ 2) Matrix.PosDef.one
      (isUnit_iff_ne_zero.mpr (ne_of_eq_of_ne hdetV (by norm_num [Complex.ext_iff])))).2⟩,
    coneAndFourierMatGenus2_entries.2.1, fun hEq ↦ ?_, hd1, hd2⟩
  have hdetEq := congr_arg detReal hEq
  linarith
/-- Standalone positive-definite cone pair certificate for `coupledConePairGenus2`. -/
theorem isPosDefConePair_genus2 : IsPosDefConePair coupledConePairGenus2 :=
  coupledConePairGenus2_verified.1
/-- Closed `0`-binder verification of `coupledConePairGenus3` (`detReal = 4` and `16`). -/
theorem coupledConePairGenus3_verified : IsPosDefConePair coupledConePairGenus3 ∧
      coupledConePairGenus3.coneMatrix 0 2 = Complex.I ∧
      coupledConePairGenus3.coneMatrix ≠ coupledConePairGenus3.fourierMatrix ∧
      detReal coupledConePairGenus3.coneMatrix = 4 ∧
      detReal coupledConePairGenus3.fourierMatrix = 16 := by
  let L : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![![1, 1, Complex.I], ![0, 2, 1 - Complex.I], ![0, 0, 1]]
  let M : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![![2, -Complex.I, 1], ![0, 1, Complex.I], ![0, 0, 2]]
  have hdetL : L.det = 2 := by norm_num [Matrix.det_fin_three, L, Complex.ext_iff]
  have hdetM : M.det = 4 := by norm_num [Matrix.det_fin_three, M, Complex.ext_iff]
  have hd1 : detReal coupledConePairGenus3.coneMatrix = 4 :=
    (detReal_hermCongr L Matrix.PosDef.one.isHermitian).trans <| by
      rw [hdetL]
      norm_num [detReal]
  have hd2 : detReal coupledConePairGenus3.fourierMatrix = 16 :=
    (detReal_hermCongr M Matrix.PosDef.one.isHermitian).trans <| by
      rw [hdetM]
      norm_num [detReal]
  refine ⟨⟨by decide, (posDef_hermCongr (by decide : 2 ≤ 3) Matrix.PosDef.one
      (isUnit_iff_ne_zero.mpr (ne_of_eq_of_ne hdetL (by norm_num)))).2,
    (posDef_hermCongr (by decide : 2 ≤ 3) Matrix.PosDef.one
      (isUnit_iff_ne_zero.mpr (ne_of_eq_of_ne hdetM (by norm_num)))).2⟩,
    coneAndFourierMatGenus3_entries.2.1, fun hEq ↦ ?_, hd1, hd2⟩
  have hdetEq := congr_arg detReal hEq
  linarith
/-- Closed `0`-binder determinant-product (`20, 64`) and trace (`10, 34`) invariants. -/
theorem coupledConePairs_invariants :
    pairDetProduct coupledConePairGenus2 = 20 ∧ pairDetProduct coupledConePairGenus3 = 64 ∧
      pairTraceScalar coupledConePairGenus2 = 10 ∧ pairTraceScalar coupledConePairGenus3 = 34 := by
  refine ⟨by unfold pairDetProduct
             rw [coupledConePairGenus2_verified.2.2.2.1, coupledConePairGenus2_verified.2.2.2.2]
             norm_num,
    by unfold pairDetProduct
       rw [coupledConePairGenus3_verified.2.2.2.1, coupledConePairGenus3_verified.2.2.2.2]
       norm_num, ?_, ?_⟩
  · unfold pairTraceScalar coupledConePairGenus2 coneMatGenus2 fourierMatGenus2 hermCongr
      hermTracePairing Matrix.trace
    rw [Complex.re_sum, Fin.sum_univ_two]
    simp only [Matrix.diag_apply, Matrix.mul_one, Matrix.mul_apply, Fin.sum_univ_two,
      conjTranspose_apply, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · unfold pairTraceScalar coupledConePairGenus3 coneMatGenus3 fourierMatGenus3 hermCongr
      hermTracePairing Matrix.trace
    rw [Complex.re_sum, Fin.sum_univ_three]
    simp only [Matrix.diag_apply, Matrix.mul_one, Matrix.mul_apply, Fin.sum_univ_three,
      conjTranspose_apply, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    norm_num
private lemma rawKernel_betaConfluent_zero {r : ℕ} (hr : 0 < r) (P : HermitianConePair r) :
    (betaConfluentFamily r P).rawKernel (0, 0) = 0 := by
  dsimp only [betaConfluentFamily]
  rw [show siegelGamma r 0 = 0 from
    mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_range.mpr hr) (by simp))]
  ring
/-- Closed `0`-binder verification of `coupledShiftFamilyGenus2` across polar `(0, 1 / 2)`. -/
theorem coupledShiftFamilyGenus2_verified : IsShimuraShiftFamily coupledShiftFamilyGenus2 ∧
      coupledShiftFamilyGenus2.coneMatrix ≠ coupledShiftFamilyGenus2.fourierMatrix ∧
      coupledShiftFamilyGenus2.rawKernel ≠ coupledShiftFamilyGenus2.shiftPolynomial ∧
      Differentiable ℂ (fun p : ℂ × ℂ ↦ shimuraOmega coupledShiftFamilyGenus2 p.1 p.2) ∧
      shimuraOmega coupledShiftFamilyGenus2 0 (1 / 2) =
        shimuraOmega coupledShiftFamilyGenus2 (1 / 2) 0 := by
  have hFam := isShimuraAndSymmetric_betaConfluentFamily coupledConePairGenus2_verified.1
  refine ⟨hFam.1, coupledConePairGenus2_verified.2.2.1, fun hEq ↦ ?_,
    differentiable_shimuraOmega hFam.1, (shimuraOmega_functional_eq hFam.1 hFam.2 0 (1 / 2)).2⟩
  have hshift0 : coupledShiftFamilyGenus2.shiftPolynomial (0, 0) ≠ 0 := by
    dsimp only [coupledShiftFamilyGenus2, betaConfluentFamily, cayleyPoly]
    rw [coupledConePairGenus2_verified.2.2.2.1, coupledConePairGenus2_verified.2.2.2.2,
      Finset.prod_range_succ, Finset.prod_range_one, Finset.prod_range_succ, Finset.prod_range_one]
    norm_num
  exact hshift0 (hEq ▸ rawKernel_betaConfluent_zero (by decide) coupledConePairGenus2)
/-- Closed `0`-binder verification of `coupledShiftFamilyGenus3` across polar `(1, 1 / 2)`. -/
theorem coupledShiftFamilyGenus3_verified : IsShimuraShiftFamily coupledShiftFamilyGenus3 ∧
      coupledShiftFamilyGenus3.coneMatrix ≠ coupledShiftFamilyGenus3.fourierMatrix ∧
      coupledShiftFamilyGenus3.rawKernel ≠ coupledShiftFamilyGenus3.shiftPolynomial ∧
      Differentiable ℂ (fun p : ℂ × ℂ ↦ shimuraOmega coupledShiftFamilyGenus3 p.1 p.2) ∧
      shimuraOmega coupledShiftFamilyGenus3 1 (1 / 2) =
        shimuraOmega coupledShiftFamilyGenus3 (1 / 2) 1 := by
  have hFam := isShimuraAndSymmetric_betaConfluentFamily coupledConePairGenus3_verified.1
  refine ⟨hFam.1, coupledConePairGenus3_verified.2.2.1, fun hEq ↦ ?_,
    differentiable_shimuraOmega hFam.1, (shimuraOmega_functional_eq hFam.1 hFam.2 1 (1 / 2)).2⟩
  have hshift0 : coupledShiftFamilyGenus3.shiftPolynomial (0, 0) ≠ 0 := by
    dsimp only [coupledShiftFamilyGenus3, betaConfluentFamily, cayleyPoly]
    rw [coupledConePairGenus3_verified.2.2.2.1, coupledConePairGenus3_verified.2.2.2.2,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
    norm_num
  exact hshift0 (hEq ▸ rawKernel_betaConfluent_zero (by decide) coupledConePairGenus3)
/-- Sharpness of the Siegel Gamma non-polar guard at every polar point `j - k` (`j < r`). -/
theorem sharpness_siegelGamma_polar_obstruction {r j : ℕ} (hj : j < r) (k : ℕ) :
    siegelGamma r ((j : ℂ) - (k : ℂ)) = 0 ∧
      ¬ IsNonPolarSiegelGamma r ((j : ℂ) - (k : ℂ)) ∧
      ¬ IsUnit (siegelGamma r ((j : ℂ) - (k : ℂ))) := by
  have hz : siegelGamma r ((j : ℂ) - (k : ℂ)) = 0 :=
    mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_range.mpr hj) (by
      rw [show (j : ℂ) - (k : ℂ) - (j : ℂ) = -(k : ℂ) by ring]
      exact Complex.Gamma_neg_nat_eq_zero k))
  exact ⟨hz, fun hnp ↦ hnp.2 hz, hz ▸ not_isUnit_zero⟩
/-- Explicit evaluation of `siegelGammaPiExp` at `r = 2` (`1`) and `r = 3` (`3`). -/
theorem siegelGammaPiExp_genus2_and_genus3 :
    siegelGammaPiExp 2 = 1 ∧ siegelGammaPiExp 3 = 3 := ⟨by decide, by decide⟩
/-- Sharpness of the convergence abscissa guard `(r - 1 : ℝ) < (α + γ).re` at `r = 2, 3`. -/
theorem sharpness_convergenceAbscissa_boundary :
    ¬ InSiegelConvergenceHalfPlane 2 0 1 ∧ siegelGamma 2 (0 + 1) = 0 ∧
      ¬ InSiegelConvergenceHalfPlane 3 1 1 ∧ siegelGamma 3 (1 + 1) = 0 :=
  ⟨by norm_num [InSiegelConvergenceHalfPlane],
    by simpa using (sharpness_siegelGamma_polar_obstruction (r := 2) (j := 1) (by decide) 0).1,
    by norm_num [InSiegelConvergenceHalfPlane],
    (show (1 : ℂ) + 1 = ((2 : ℕ) : ℂ) - ((0 : ℕ) : ℂ) by norm_num).symm ▸
      (sharpness_siegelGamma_polar_obstruction (r := 3) (j := 2) (by decide) 0).1⟩
/-- Sharpness of cone positivity on the signature-`(1, 1)` matrix `indefiniteMatGenus2`. -/
theorem sharpness_indefiniteHermitian_not_posDef :
    indefiniteMatGenus2.IsHermitian ∧ detReal indefiniteMatGenus2 = -4 ∧
      ¬ indefiniteMatGenus2.PosDef ∧ ¬ IsPosDefConePair indefinitePairGenus2 := by
  have hdet : detReal indefiniteMatGenus2 = -4 := by
    rw [detReal_apply, Matrix.det_fin_two]
    norm_num [indefiniteMatGenus2, hermFromCoords, Complex.I_sq]
  have hnot : ¬ indefiniteMatGenus2.PosDef := fun hpos ↦ by
    have hp := detReal_pos_of_posDef hpos
    linarith
  exact ⟨isHermitian_hermFromCoords 2 _, hdet, hnot, fun hPair ↦ hnot hPair.2.1⟩

end NumberTheory.Automorphic.ConfluentSiegelIntegral
