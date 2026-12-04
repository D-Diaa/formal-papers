/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Rician MIMO Deterministic Resolvents and Matrix Fixed-Point Equations

Universe-polymorphic deterministic resolvent matrices (`ProbabilityTheory.ricianPhi`,
`ProbabilityTheory.ricianTildePhi`, `ProbabilityTheory.ricianGamma`,
`ProbabilityTheory.ricianTildeGamma`), the canonical Rician coupled fixed-point system
(`ProbabilityTheory.IsRicianMatrixFixedPoint`), and the deterministic capacity functional
(`ProbabilityTheory.ricianDetEquivalent`), proved strictly under standard Lean axioms following
J. Dumont, W. Hachem, S. Lasaulce, P. Loubaton, and J. Najim, *IEEE Trans. Inf. Theory* 56(3),
1048–1069 (2010), and W. Hachem, P. Loubaton, and J. Najim, *Ann. Appl. Probab.* 17(3),
875–938 (2007).

We establish positive definiteness of all four deterministic resolvent matrices and existence and
uniqueness of nonnegative and strictly positive solutions to the coupled Rician matrix fixed-point
system, together with a non-diagonal `Fin 2` witness.

## Main declarations

* `ProbabilityTheory.ricianPhi`, `ProbabilityTheory.ricianTildePhi`,
  `ProbabilityTheory.ricianGamma`, `ProbabilityTheory.ricianTildeGamma`,
  `ProbabilityTheory.IsRicianMatrixFixedPoint`, `ProbabilityTheory.ricianDetEquivalent`
* `ProbabilityTheory.ricianPhi_posDef`, `ProbabilityTheory.ricianTildePhi_posDef`,
  `ProbabilityTheory.ricianGamma_posDef`, `ProbabilityTheory.ricianTildeGamma_posDef`
* `ProbabilityTheory.existsUnique_nonneg_ricianMatrixFixedPoint`,
  `ProbabilityTheory.existsUnique_pos_ricianMatrixFixedPoint`,
  `ProbabilityTheory.exists_ricianMatrixFixedPoint_fin_two_witness`
-/

public section

open scoped ComplexOrder Matrix MatrixOrder

namespace ProbabilityTheory

section CarriersAndFixedPoint

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Receiver-side auxiliary resolvent matrix `(1 + (δ_tilde : ℂ) • D)⁻¹`. -/
noncomputable def ricianPhi (δ_tilde : ℝ) (D : Matrix m m ℂ) : Matrix m m ℂ :=
  (1 + (δ_tilde : ℂ) • D)⁻¹

/-- Definitional unfolding of `ProbabilityTheory.ricianPhi`. -/
theorem ricianPhi_def (δ_tilde : ℝ) (D : Matrix m m ℂ) :
    ricianPhi δ_tilde D = (1 + (δ_tilde : ℂ) • D)⁻¹ := by rfl

/-- Transmitter-side auxiliary resolvent matrix `(1 + (δ : ℂ) • D_tilde)⁻¹`. -/
noncomputable def ricianTildePhi (δ : ℝ) (D_tilde : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 + (δ : ℂ) • D_tilde)⁻¹

/-- Definitional unfolding of `ProbabilityTheory.ricianTildePhi`. -/
theorem ricianTildePhi_def (δ : ℝ) (D_tilde : Matrix n n ℂ) :
    ricianTildePhi δ D_tilde = (1 + (δ : ℂ) • D_tilde)⁻¹ := by rfl

/-- Receiver-side deterministic equivalent resolvent matrix `Γ`. -/
noncomputable def ricianGamma (noiseVar δ δ_tilde : ℝ) (B : Matrix m n ℂ)
    (D : Matrix m m ℂ) (D_tilde : Matrix n n ℂ) : Matrix m m ℂ :=
  ((noiseVar : ℂ) • (1 + (δ_tilde : ℂ) • D) + B * ricianTildePhi δ D_tilde * Bᴴ)⁻¹

/-- Definitional unfolding of `ProbabilityTheory.ricianGamma`. -/
theorem ricianGamma_def (noiseVar δ δ_tilde : ℝ) (B : Matrix m n ℂ)
    (D : Matrix m m ℂ) (D_tilde : Matrix n n ℂ) :
    ricianGamma noiseVar δ δ_tilde B D D_tilde =
      ((noiseVar : ℂ) • (1 + (δ_tilde : ℂ) • D) + B * ricianTildePhi δ D_tilde * Bᴴ)⁻¹ := by rfl

/-- Transmitter-side deterministic equivalent resolvent matrix `Γ̃`. -/
noncomputable def ricianTildeGamma (noiseVar δ δ_tilde : ℝ) (B : Matrix m n ℂ)
    (D : Matrix m m ℂ) (D_tilde : Matrix n n ℂ) : Matrix n n ℂ :=
  ((noiseVar : ℂ) • (1 + (δ : ℂ) • D_tilde) + Bᴴ * ricianPhi δ_tilde D * B)⁻¹

/-- Definitional unfolding of `ProbabilityTheory.ricianTildeGamma`. -/
theorem ricianTildeGamma_def (noiseVar δ δ_tilde : ℝ) (B : Matrix m n ℂ)
    (D : Matrix m m ℂ) (D_tilde : Matrix n n ℂ) :
    ricianTildeGamma noiseVar δ δ_tilde B D D_tilde =
      ((noiseVar : ℂ) • (1 + (δ : ℂ) • D_tilde) + Bᴴ * ricianPhi δ_tilde D * B)⁻¹ := by rfl

/-- Coupled scalar fixed-point equations characterizing `(δ, δ_tilde)` for the Rician
deterministic equivalent with normalization `1 / Fintype.card n`. -/
def IsRicianMatrixFixedPoint (noiseVar : ℝ) (B : Matrix m n ℂ) (D : Matrix m m ℂ)
    (D_tilde : Matrix n n ℂ) (δ δ_tilde : ℝ) : Prop :=
  δ = (1 / (Fintype.card n : ℝ)) *
      (D * ricianGamma noiseVar δ δ_tilde B D D_tilde).trace.re ∧
    δ_tilde = (1 / (Fintype.card n : ℝ)) *
      (D_tilde * ricianTildeGamma noiseVar δ δ_tilde B D D_tilde).trace.re

/-- Equivalence characterization of `ProbabilityTheory.IsRicianMatrixFixedPoint`. -/
@[simp]
theorem isRicianMatrixFixedPoint_iff (noiseVar : ℝ) (B : Matrix m n ℂ) (D : Matrix m m ℂ)
    (D_tilde : Matrix n n ℂ) (δ δ_tilde : ℝ) :
    IsRicianMatrixFixedPoint noiseVar B D D_tilde δ δ_tilde ↔
      δ = (1 / (Fintype.card n : ℝ)) *
          (D * ricianGamma noiseVar δ δ_tilde B D D_tilde).trace.re ∧
        δ_tilde = (1 / (Fintype.card n : ℝ)) *
          (D_tilde * ricianTildeGamma noiseVar δ δ_tilde B D D_tilde).trace.re := Iff.rfl

/-- Deterministic equivalent approximation to the Rician ergodic mutual information
`𝔼[log det(I + σ⁻² Σ Σᴴ)]`. -/
noncomputable def ricianDetEquivalent (noiseVar : ℝ) (B : Matrix m n ℂ) (D : Matrix m m ℂ)
    (D_tilde : Matrix n n ℂ) (δ δ_tilde : ℝ) : ℝ :=
  -Real.log (((noiseVar : ℂ) • ricianGamma noiseVar δ δ_tilde B D D_tilde).det.re) +
    Real.log ((1 + (δ : ℂ) • D_tilde).det.re) -
    noiseVar * (Fintype.card n : ℝ) * δ * δ_tilde

/-- Definitional unfolding of `ProbabilityTheory.ricianDetEquivalent`. -/
theorem ricianDetEquivalent_def (noiseVar : ℝ) (B : Matrix m n ℂ) (D : Matrix m m ℂ)
    (D_tilde : Matrix n n ℂ) (δ δ_tilde : ℝ) :
    ricianDetEquivalent noiseVar B D D_tilde δ δ_tilde =
      -Real.log (((noiseVar : ℂ) • ricianGamma noiseVar δ δ_tilde B D D_tilde).det.re) +
        Real.log ((1 + (δ : ℂ) • D_tilde).det.re) -
        noiseVar * (Fintype.card n : ℝ) * δ * δ_tilde := by rfl

private lemma coe_real_smul_matrix {a b : Type*} (c : ℝ) (M : Matrix a b ℂ) :
    (c : ℂ) • M = c • M := by
  ext i j; simp [Complex.real_smul]

private lemma posDef_one_add_smul {a : Type*} [DecidableEq a]
    {c : ℝ} (hc : 0 ≤ c) {D : Matrix a a ℂ} (hD : D.PosSemidef) :
    (1 + (c : ℂ) • D).PosDef := by
  rw [coe_real_smul_matrix]
  exact Matrix.PosDef.one.add_posSemidef (hD.smul hc)

private lemma posDef_gammaDenom {a b : Type*} [Finite a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {noiseVar δ δ_tilde : ℝ} (hσ : 0 < noiseVar)
    (hδ : 0 ≤ δ) (hδt : 0 ≤ δ_tilde) (B : Matrix a b ℂ) {D : Matrix a a ℂ} (hD : D.PosSemidef)
    {D_tilde : Matrix b b ℂ} (hDt : D_tilde.PosSemidef) :
    ((noiseVar : ℂ) • (1 + (δ_tilde : ℂ) • D) + B * ricianTildePhi δ D_tilde * Bᴴ).PosDef := by
  rw [coe_real_smul_matrix]
  have h1 : (noiseVar • (1 + (δ_tilde : ℂ) • D)).PosDef :=
    (posDef_one_add_smul hδt hD).smul hσ
  have hphi : (ricianTildePhi δ D_tilde).PosDef :=
    (posDef_one_add_smul hδ hDt).inv
  exact h1.add_posSemidef (hphi.posSemidef.mul_mul_conjTranspose_same B)

private lemma posDef_tildeGammaDenom {a b : Type*} [Fintype a] [DecidableEq a]
    [Finite b] [DecidableEq b] {noiseVar δ δ_tilde : ℝ} (hσ : 0 < noiseVar)
    (hδ : 0 ≤ δ) (hδt : 0 ≤ δ_tilde) (B : Matrix a b ℂ) {D : Matrix a a ℂ} (hD : D.PosSemidef)
    {D_tilde : Matrix b b ℂ} (hDt : D_tilde.PosSemidef) :
    ((noiseVar : ℂ) • (1 + (δ : ℂ) • D_tilde) + Bᴴ * ricianPhi δ_tilde D * B).PosDef := by
  rw [coe_real_smul_matrix]
  have h1 : (noiseVar • (1 + (δ : ℂ) • D_tilde)).PosDef :=
    (posDef_one_add_smul hδ hDt).smul hσ
  have hphi : (ricianPhi δ_tilde D).PosDef := (posDef_one_add_smul hδt hD).inv
  have hcongr : Bᴴ * ricianPhi δ_tilde D * B = Bᴴ * ricianPhi δ_tilde D * (Bᴴ)ᴴ := by
    rw [Matrix.conjTranspose_conjTranspose]
  rw [hcongr]
  exact h1.add_posSemidef (hphi.posSemidef.mul_mul_conjTranspose_same Bᴴ)

/-- Positive definiteness of `ricianPhi δ_tilde D` for `0 ≤ δ_tilde` and `D.PosSemidef`. -/
theorem ricianPhi_posDef {δ_tilde : ℝ} (hδt : 0 ≤ δ_tilde) {D : Matrix m m ℂ}
    (hD : D.PosSemidef) : (ricianPhi δ_tilde D).PosDef :=
  (posDef_one_add_smul hδt hD).inv

/-- Positive definiteness of `ricianTildePhi δ D_tilde` for `0 ≤ δ` and `D_tilde.PosSemidef`. -/
theorem ricianTildePhi_posDef {δ : ℝ} (hδ : 0 ≤ δ) {D_tilde : Matrix n n ℂ}
    (hDt : D_tilde.PosSemidef) : (ricianTildePhi δ D_tilde).PosDef :=
  (posDef_one_add_smul hδ hDt).inv

/-- Positive definiteness of `ricianGamma` for `0 < noiseVar`, `0 ≤ δ`, `0 ≤ δ_tilde`,
`D.PosSemidef`, and `D_tilde.PosSemidef`. -/
theorem ricianGamma_posDef {noiseVar δ δ_tilde : ℝ} (hσ : 0 < noiseVar) (hδ : 0 ≤ δ)
    (hδt : 0 ≤ δ_tilde) (B : Matrix m n ℂ) {D : Matrix m m ℂ} (hD : D.PosSemidef)
    {D_tilde : Matrix n n ℂ} (hDt : D_tilde.PosSemidef) :
    (ricianGamma noiseVar δ δ_tilde B D D_tilde).PosDef :=
  (posDef_gammaDenom hσ hδ hδt B hD hDt).inv

private lemma ricianGamma_conjTranspose_eq_tildeGamma (noiseVar δ δ_tilde : ℝ)
    (B : Matrix m n ℂ) (D : Matrix m m ℂ) (D_tilde : Matrix n n ℂ) :
    ricianGamma noiseVar δ_tilde δ Bᴴ D_tilde D =
      ricianTildeGamma noiseVar δ δ_tilde B D D_tilde := by
  simp [ricianGamma_def, ricianTildeGamma_def, ricianPhi_def, ricianTildePhi_def]

/-- Positive definiteness of `ricianTildeGamma` for `0 < noiseVar`, `0 ≤ δ`, `0 ≤ δ_tilde`,
`D.PosSemidef`, and `D_tilde.PosSemidef`. -/
theorem ricianTildeGamma_posDef {noiseVar δ δ_tilde : ℝ} (hσ : 0 < noiseVar) (hδ : 0 ≤ δ)
    (hδt : 0 ≤ δ_tilde) (B : Matrix m n ℂ) {D : Matrix m m ℂ} (hD : D.PosSemidef)
    {D_tilde : Matrix n n ℂ} (hDt : D_tilde.PosSemidef) :
    (ricianTildeGamma noiseVar δ δ_tilde B D D_tilde).PosDef := by
  rw [← ricianGamma_conjTranspose_eq_tildeGamma]
  exact ricianGamma_posDef hσ hδt hδ Bᴴ hDt hD

private def frobSq {a b : Type*} [Fintype a] [Fintype b] (M : Matrix a b ℂ) : ℝ :=
  (M * Mᴴ).trace.re

private lemma re_mul_star_self (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma frobSq_eq_sum {a b : Type*} [Fintype a] [Fintype b] (M : Matrix a b ℂ) :
    frobSq M = ∑ i : a, ∑ j : b, ‖M i j‖ ^ 2 := by
  unfold frobSq
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.conjTranspose_apply, re_mul_star_self]

private lemma frobSq_nonneg {a b : Type*} [Fintype a] [Fintype b] (M : Matrix a b ℂ) :
    0 ≤ frobSq M := by
  rw [frobSq_eq_sum]; positivity

private lemma frobSq_eq_zero_iff {a b : Type*} [Fintype a] [Fintype b] (M : Matrix a b ℂ) :
    frobSq M = 0 ↔ M = 0 := by
  rw [frobSq_eq_sum, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _, sq_eq_zero_iff, norm_eq_zero]
  exact ⟨fun h ↦ Matrix.ext h, fun h i j ↦ by simp [h]⟩

private lemma abs_re_trace_mul_conjTranspose_le {a b : Type*} [Fintype a] [Fintype b]
    (X Y : Matrix a b ℂ) :
    |(X * Yᴴ).trace.re| ≤ Real.sqrt (frobSq X * frobSq Y) := by
  have hle : |(X * Yᴴ).trace.re| ≤ ∑ p : a × b, ‖X p.1 p.2‖ * ‖Y p.1 p.2‖ := by
    rw [Matrix.trace, Complex.re_sum, Fintype.sum_prod_type]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [Matrix.conjTranspose_apply]
    exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_star])
  refine Real.le_sqrt_of_sq_le ?_
  have hsq : |(X * Yᴴ).trace.re| ^ 2 ≤ (∑ p : a × b, ‖X p.1 p.2‖ * ‖Y p.1 p.2‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hle 2
  have hsumX : frobSq X = ∑ p : a × b, ‖X p.1 p.2‖ ^ 2 := by
    rw [frobSq_eq_sum, Fintype.sum_prod_type]
  have hsumY : frobSq Y = ∑ p : a × b, ‖Y p.1 p.2‖ ^ 2 := by
    rw [frobSq_eq_sum, Fintype.sum_prod_type]
  rw [hsumX, hsumY]
  exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : a × b ↦ ‖X p.1 p.2‖) (fun p : a × b ↦ ‖Y p.1 p.2‖))

private noncomputable def pSqrt {a : Type*} [Fintype a] (S : Matrix a a ℂ) : Matrix a a ℂ := by
  classical exact CFC.sqrt S

private lemma pSqrt_conjTranspose {a : Type*} [Fintype a] (S : Matrix a a ℂ) :
    (pSqrt S)ᴴ = pSqrt S := by
  classical exact (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian.eq

private lemma pSqrt_mul_self {a : Type*} [Fintype a] {S : Matrix a a ℂ}
    (hS : S.PosSemidef) : pSqrt S * pSqrt S = S := by
  classical simpa [pSqrt] using CFC.sqrt_mul_sqrt_self S hS.nonneg

private lemma re_trace_mul_posSemidef_eq_frobSq {a : Type*} [Fintype a]
    {S T : Matrix a a ℂ} (hS : S.PosSemidef) (hT : T.PosSemidef) :
    (S * T).trace.re = frobSq (pSqrt S * pSqrt T) := by
  have htr : (S * T).trace = ((pSqrt S * pSqrt T) * (pSqrt S * pSqrt T)ᴴ).trace := by
    calc (S * T).trace
        = ((pSqrt S * pSqrt S) * (pSqrt T * pSqrt T)).trace := by
          rw [pSqrt_mul_self hS, pSqrt_mul_self hT]
      _ = (pSqrt S * (pSqrt S * (pSqrt T * pSqrt T))).trace := by rw [Matrix.mul_assoc]
      _ = ((pSqrt S * (pSqrt T * pSqrt T)) * pSqrt S).trace := Matrix.trace_mul_comm (pSqrt S) _
      _ = ((pSqrt S * pSqrt T) * (pSqrt S * pSqrt T)ᴴ).trace := by
          simp [Matrix.conjTranspose_mul, pSqrt_conjTranspose, Matrix.mul_assoc]
  rw [frobSq, htr]

private lemma re_trace_mul_posSemidef_nonneg {a : Type*} [Fintype a]
    {S T : Matrix a a ℂ} (hS : S.PosSemidef) (hT : T.PosSemidef) :
    0 ≤ (S * T).trace.re := by
  rw [re_trace_mul_posSemidef_eq_frobSq hS hT]
  exact frobSq_nonneg _

private lemma re_trace_posSemidef_eq_frobSq {a : Type*} [Fintype a]
    {S : Matrix a a ℂ} (hS : S.PosSemidef) :
    S.trace.re = frobSq (pSqrt S) := by
  have h : S = pSqrt S * (pSqrt S)ᴴ := by rw [pSqrt_conjTranspose, pSqrt_mul_self hS]
  conv_lhs => rw [h]
  rfl

private lemma posSemidef_eq_zero_iff_re_trace {a : Type*} [Fintype a]
    {S : Matrix a a ℂ} (hS : S.PosSemidef) :
    S.trace.re = 0 ↔ S = 0 := by
  rw [re_trace_posSemidef_eq_frobSq hS, frobSq_eq_zero_iff]
  refine ⟨fun h ↦ by rw [← pSqrt_mul_self hS, h, mul_zero], fun h ↦ ?_⟩
  subst h
  have h0 : (0 : Matrix a a ℂ).trace.re = frobSq (pSqrt (0 : Matrix a a ℂ)) :=
    re_trace_posSemidef_eq_frobSq Matrix.PosSemidef.zero
  simp only [Matrix.trace_zero, Complex.zero_re] at h0
  exact (frobSq_eq_zero_iff _).1 h0.symm

private lemma re_trace_mul_posDef_pos {a : Type*} [Fintype a]
    {S G : Matrix a a ℂ} (hS : S.PosSemidef) (hS_tr : 0 < S.trace.re) (hG : G.PosDef) :
    0 < (S * G).trace.re := by
  classical
  rw [re_trace_mul_posSemidef_eq_frobSq hS hG.posSemidef]
  refine lt_of_le_of_ne (frobSq_nonneg _) fun h0 ↦ ?_
  have hmul : pSqrt S * pSqrt G = 0 := (frobSq_eq_zero_iff _).1 h0.symm
  have hinv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).1 hG.isUnit)
  have hGG : G = pSqrt G * pSqrt G := (pSqrt_mul_self hG.posSemidef).symm
  have hS0 : pSqrt S = 0 := by
    calc pSqrt S = pSqrt S * (G * G⁻¹) := by rw [hinv, Matrix.mul_one]
      _ = pSqrt S * ((pSqrt G * pSqrt G) * G⁻¹) := congrArg (fun M ↦ pSqrt S * (M * G⁻¹)) hGG
      _ = (pSqrt S * pSqrt G) * (pSqrt G * G⁻¹) := by simp [Matrix.mul_assoc]
      _ = 0 := by rw [hmul, zero_mul]
  have hSeq : S = 0 := by rw [← pSqrt_mul_self hS, hS0, zero_mul]
  simp [hSeq] at hS_tr

private lemma re_trace_mul_posSemidef_le_of_le {a : Type*} [Fintype a]
    {S A B : Matrix a a ℂ} (hS : S.PosSemidef) (hAB : A ≤ B) :
    (S * A).trace.re ≤ (S * B).trace.re := by
  have hnn : 0 ≤ (S * (B - A)).trace.re :=
    re_trace_mul_posSemidef_nonneg hS (Matrix.le_iff.1 hAB)
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hnn
  linarith

private lemma smul_one_inv_eq {a : Type*} [Fintype a] [DecidableEq a] {c : ℝ} (hc : c ≠ 0) :
    ((c : ℂ) • (1 : Matrix a a ℂ))⁻¹ = (((c⁻¹ : ℝ) : ℂ) • (1 : Matrix a a ℂ)) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [smul_mul_smul_comm, mul_one, ← Complex.ofReal_mul, mul_inv_cancel₀ hc,
    Complex.ofReal_one, one_smul]

private lemma ricianGamma_le_inv_smul_one {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {noiseVar δ δ_tilde : ℝ} (hσ : 0 < noiseVar)
    (hδ : 0 ≤ δ) (hδt : 0 ≤ δ_tilde) (B : Matrix a b ℂ) {D : Matrix a a ℂ} (hD : D.PosSemidef)
    {D_tilde : Matrix b b ℂ} (hDt : D_tilde.PosSemidef) :
    ricianGamma noiseVar δ δ_tilde B D D_tilde ≤
      (((noiseVar⁻¹ : ℝ) : ℂ) • (1 : Matrix a a ℂ)) := by
  have hA : ((noiseVar : ℂ) • (1 : Matrix a a ℂ)).PosDef := by
    rw [coe_real_smul_matrix]; exact Matrix.PosDef.one.smul hσ
  have hle : ((noiseVar : ℂ) • (1 : Matrix a a ℂ)) ≤
      ((noiseVar : ℂ) • (1 + (δ_tilde : ℂ) • D) + B * ricianTildePhi δ D_tilde * Bᴴ) := by
    rw [Matrix.le_iff]
    have hdiff : ((noiseVar : ℂ) • (1 + (δ_tilde : ℂ) • D) + B * ricianTildePhi δ D_tilde * Bᴴ) -
        (noiseVar : ℂ) • (1 : Matrix a a ℂ) =
        (noiseVar * δ_tilde) • D + B * ricianTildePhi δ D_tilde * Bᴴ := by
      ext i j; simp [Complex.real_smul]; ring
    rw [hdiff]
    exact (hD.smul (mul_nonneg hσ.le hδt)).add
      ((ricianTildePhi_posDef hδ hDt).posSemidef.mul_mul_conjTranspose_same B)
  rw [ricianGamma_def, ← smul_one_inv_eq hσ.ne']
  exact Matrix.PosDef.inv_le_inv hA hle

private lemma re_trace_mul_ofReal_smul {a : Type*} [Fintype a]
    (D M : Matrix a a ℂ) (c : ℝ) :
    (D * ((c : ℂ) • M)).trace.re = c * (D * M).trace.re := by
  rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma re_trace_mul_ricianGamma_le {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {noiseVar δ δ_tilde : ℝ} (hσ : 0 < noiseVar)
    (hδ : 0 ≤ δ) (hδt : 0 ≤ δ_tilde) (B : Matrix a b ℂ) {D : Matrix a a ℂ} (hD : D.PosSemidef)
    {D_tilde : Matrix b b ℂ} (hDt : D_tilde.PosSemidef) :
    (D * ricianGamma noiseVar δ δ_tilde B D D_tilde).trace.re ≤ noiseVar⁻¹ * D.trace.re := by
  have h := re_trace_mul_posSemidef_le_of_le hD (ricianGamma_le_inv_smul_one hσ hδ hδt B hD hDt)
  rwa [re_trace_mul_ofReal_smul, Matrix.mul_one] at h

private lemma ricianTildePhi_self_decomp {b : Type*} [Fintype b] [DecidableEq b]
    {δ : ℝ} (hδ : 0 ≤ δ) {Dt : Matrix b b ℂ} (hDt : Dt.PosSemidef) :
    ricianTildePhi δ Dt = ricianTildePhi δ Dt * ricianTildePhi δ Dt +
      (δ : ℂ) • (ricianTildePhi δ Dt * Dt * ricianTildePhi δ Dt) := by
  set Ct : Matrix b b ℂ := 1 + (δ : ℂ) • Dt
  have hmul : Ct⁻¹ * Ct = 1 := Matrix.nonsing_inv_mul Ct
    ((Matrix.isUnit_iff_isUnit_det Ct).1 (posDef_one_add_smul hδ hDt).isUnit)
  calc Ct⁻¹ = (Ct⁻¹ * Ct) * Ct⁻¹ := by rw [hmul, Matrix.one_mul]
    _ = Ct⁻¹ * Ct⁻¹ + (δ : ℂ) • (Ct⁻¹ * Dt * Ct⁻¹) := by
        dsimp only [Ct]
        rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, mul_smul_comm, smul_mul_assoc,
          Matrix.mul_assoc]

private lemma ricianGamma_self_decomp {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {σ δ δt : ℝ} (hσ : 0 < σ) (hδ : 0 ≤ δ) (hδt : 0 ≤ δt)
    (B : Matrix a b ℂ) {D : Matrix a a ℂ} (hD : D.PosSemidef)
    {Dt : Matrix b b ℂ} (hDt : Dt.PosSemidef) :
    let Γ := ricianGamma σ δ δt B D Dt
    let Φt := ricianTildePhi δ Dt
    Γ = (σ : ℂ) • (Γ * Γ) + ((σ * δt : ℝ) : ℂ) • (Γ * D * Γ) +
      Γ * B * (Φt * Φt) * Bᴴ * Γ + (δ : ℂ) • (Γ * B * Φt * Dt * Φt * Bᴴ * Γ) := by
  intro Γ Φt
  let A : Matrix a a ℂ := (σ : ℂ) • (1 + (δt : ℂ) • D) + B * Φt * Bᴴ
  have hmul : Γ * A = 1 := Matrix.nonsing_inv_mul A
    ((Matrix.isUnit_iff_isUnit_det A).1 (posDef_gammaDenom hσ hδ hδt B hD hDt).isUnit)
  calc Γ = (Γ * A) * Γ := by rw [hmul, Matrix.one_mul]
    _ = Γ * ((σ : ℂ) • (1 + (δt : ℂ) • D) +
          B * (Φt * Φt + (δ : ℂ) • (Φt * Dt * Φt)) * Bᴴ) * Γ := by
        dsimp only [A, Φt]; conv_lhs => rw [ricianTildePhi_self_decomp hδ hDt]
    _ = _ := by
        simp only [smul_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          smul_smul, Complex.ofReal_mul, Matrix.mul_one, Matrix.mul_assoc, add_assoc]

private lemma matrix_inv_sub_inv {a : Type*} [Fintype a] [DecidableEq a]
    {A B : Matrix a a ℂ} (hA : IsUnit A) (hB : IsUnit B) :
    A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := by
  have hAl : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).1 hA)
  have hBr : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).1 hB)
  calc A⁻¹ - B⁻¹
      = A⁻¹ * (B * B⁻¹) - (A⁻¹ * A) * B⁻¹ := by rw [hBr, hAl, Matrix.mul_one, Matrix.one_mul]
    _ = A⁻¹ * (B - A) * B⁻¹ := by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

private lemma matrix_inv_sub_inv_right {a : Type*} [Fintype a] [DecidableEq a]
    {A B : Matrix a a ℂ} (hA : IsUnit A) (hB : IsUnit B) :
    A⁻¹ - B⁻¹ = B⁻¹ * (B - A) * A⁻¹ := by
  have hBl : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).1 hB)
  have hAr : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).1 hA)
  calc A⁻¹ - B⁻¹
      = (B⁻¹ * B) * A⁻¹ - B⁻¹ * (A * A⁻¹) := by rw [hBl, hAr, Matrix.one_mul, Matrix.mul_one]
    _ = B⁻¹ * (B - A) * A⁻¹ := by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

private lemma ricianTildePhi_sub_eq {b : Type*} [Fintype b] [DecidableEq b]
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) {Dt : Matrix b b ℂ} (hDt : Dt.PosSemidef) :
    ricianTildePhi δ₂ Dt - ricianTildePhi δ₁ Dt =
      ((δ₁ - δ₂ : ℝ) : ℂ) • (ricianTildePhi δ₁ Dt * Dt * ricianTildePhi δ₂ Dt) := by
  have h := matrix_inv_sub_inv_right (posDef_one_add_smul hδ₂ hDt).isUnit
    (posDef_one_add_smul hδ₁ hDt).isUnit
  have hsub : ((1 : Matrix b b ℂ) + (δ₁ : ℂ) • Dt) - (1 + (δ₂ : ℂ) • Dt) =
      ((δ₁ - δ₂ : ℝ) : ℂ) • Dt := by ext i j; simp [Complex.ofReal_sub, sub_mul]
  rw [ricianTildePhi_def, ricianTildePhi_def, h, hsub, mul_smul_comm, smul_mul_assoc]

private lemma ricianGamma_sub_eq {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {σ δ₁ δ₂ δt₁ δt₂ : ℝ} (hσ : 0 < σ)
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hδt₁ : 0 ≤ δt₁) (hδt₂ : 0 ≤ δt₂)
    (B : Matrix a b ℂ) {D : Matrix a a ℂ} (hD : D.PosSemidef)
    {Dt : Matrix b b ℂ} (hDt : Dt.PosSemidef) :
    let Γ₁ := ricianGamma σ δ₁ δt₁ B D Dt
    let Γ₂ := ricianGamma σ δ₂ δt₂ B D Dt
    let Φt₁ := ricianTildePhi δ₁ Dt
    let Φt₂ := ricianTildePhi δ₂ Dt
    Γ₁ - Γ₂ = ((δ₁ - δ₂ : ℝ) : ℂ) • (Γ₁ * B * Φt₁ * Dt * Φt₂ * Bᴴ * Γ₂) -
      ((σ * (δt₁ - δt₂) : ℝ) : ℂ) • (Γ₁ * D * Γ₂) := by
  intro Γ₁ Γ₂ Φt₁ Φt₂
  let A₁ := (σ : ℂ) • (1 + (δt₁ : ℂ) • D) + B * Φt₁ * Bᴴ
  let A₂ := (σ : ℂ) • (1 + (δt₂ : ℂ) • D) + B * Φt₂ * Bᴴ
  have h := matrix_inv_sub_inv (posDef_gammaDenom hσ hδ₁ hδt₁ B hD hDt).isUnit
    (posDef_gammaDenom hσ hδ₂ hδt₂ B hD hDt).isUnit
  have hB : B * Φt₂ * Bᴴ - B * Φt₁ * Bᴴ = ((δ₁ - δ₂ : ℝ) : ℂ) • (B * Φt₁ * Dt * Φt₂ * Bᴴ) := by
    calc B * Φt₂ * Bᴴ - B * Φt₁ * Bᴴ
        = B * (Φt₂ - Φt₁) * Bᴴ := by rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = _ := by
        dsimp only [Φt₁, Φt₂]; rw [ricianTildePhi_sub_eq hδ₁ hδ₂ hDt]
        simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hD_sub : (σ : ℂ) • (1 + (δt₂ : ℂ) • D) - (σ : ℂ) • (1 + (δt₁ : ℂ) • D) =
      -(((σ * (δt₁ - δt₂) : ℝ) : ℂ) • D) := by
    ext i j; simp [Complex.ofReal_mul, Complex.ofReal_sub]; ring
  have hA_sub : A₂ - A₁ = ((δ₁ - δ₂ : ℝ) : ℂ) • (B * Φt₁ * Dt * Φt₂ * Bᴴ) -
      ((σ * (δt₁ - δt₂) : ℝ) : ℂ) • D := by
    rw [show A₂ - A₁ = (B * Φt₂ * Bᴴ - B * Φt₁ * Bᴴ) +
      ((σ : ℂ) • (1 + (δt₂ : ℂ) • D) - (σ : ℂ) • (1 + (δt₁ : ℂ) • D)) by
        dsimp only [A₁, A₂]; abel, hB, hD_sub, ← sub_eq_add_neg]
  have h1 : A₁⁻¹ = Γ₁ := rfl; have h2 : A₂⁻¹ = Γ₂ := rfl
  rw [← h1, ← h2, h, hA_sub, h1, h2]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

private lemma trace_sandwich_X {a b : Type*} [Fintype a] [Fintype b]
    {D : Matrix a a ℂ} (hD : D.PosSemidef) {Dt : Matrix b b ℂ} (hDt : Dt.PosSemidef)
    (B : Matrix a b ℂ) {G₁ G₂ : Matrix a a ℂ} {P₁ P₂ : Matrix b b ℂ}
    (hG₂ : G₂ᴴ = G₂) (hP₂ : P₂ᴴ = P₂) :
    ((pSqrt D * G₁ * B * P₁ * pSqrt Dt) * (pSqrt D * G₂ * B * P₂ * pSqrt Dt)ᴴ).trace =
      (D * (G₁ * B * P₁ * Dt * P₂ * Bᴴ * G₂)).trace := by
  have hconj : (pSqrt D * G₂ * B * P₂ * pSqrt Dt)ᴴ = pSqrt Dt * P₂ * Bᴴ * G₂ * pSqrt D := by
    simp [Matrix.conjTranspose_mul, pSqrt_conjTranspose, hG₂, hP₂, Matrix.mul_assoc]
  rw [hconj]
  calc ((pSqrt D * G₁ * B * P₁ * pSqrt Dt) * (pSqrt Dt * P₂ * Bᴴ * G₂ * pSqrt D)).trace
      = (pSqrt D * (G₁ * B * P₁ * (pSqrt Dt * pSqrt Dt) * P₂ * Bᴴ * G₂ * pSqrt D)).trace := by
        simp [Matrix.mul_assoc]
    _ = (D * (G₁ * B * P₁ * Dt * P₂ * Bᴴ * G₂)).trace := by
        rw [pSqrt_mul_self hDt, Matrix.trace_mul_comm (pSqrt D), Matrix.mul_assoc,
          pSqrt_mul_self hD, Matrix.trace_mul_comm]

private lemma trace_sandwich_W {a : Type*} [Fintype a]
    {D : Matrix a a ℂ} (hD : D.PosSemidef) {G₁ G₂ : Matrix a a ℂ} (hG₂ : G₂ᴴ = G₂) :
    ((pSqrt D * G₁ * pSqrt D) * (pSqrt D * G₂ * pSqrt D)ᴴ).trace = (D * (G₁ * D * G₂)).trace := by
  have hconj : (pSqrt D * G₂ * pSqrt D)ᴴ = pSqrt D * G₂ * pSqrt D := by
    simp [Matrix.conjTranspose_mul, pSqrt_conjTranspose, hG₂, Matrix.mul_assoc]
  rw [hconj]
  calc ((pSqrt D * G₁ * pSqrt D) * (pSqrt D * G₂ * pSqrt D)).trace
      = (pSqrt D * (G₁ * (pSqrt D * pSqrt D) * G₂ * pSqrt D)).trace := by simp [Matrix.mul_assoc]
    _ = (D * (G₁ * D * G₂)).trace := by
        rw [pSqrt_mul_self hD, Matrix.trace_mul_comm (pSqrt D), Matrix.mul_assoc,
          pSqrt_mul_self hD, Matrix.trace_mul_comm]

private lemma ricianOneSide_strict {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {α σ δ δt : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hδ : 0 ≤ δ) (hδt : 0 ≤ δt) (B : Matrix a b ℂ) {D : Matrix a a ℂ} (hD : D.PosSemidef)
    (hD_tr : 0 < D.trace.re) {Dt : Matrix b b ℂ} (hDt : Dt.PosSemidef) :
    let Γ := ricianGamma σ δ δt B D Dt
    let Φt := ricianTildePhi δ Dt
    δ * (α * frobSq (pSqrt D * Γ * B * Φt * pSqrt Dt)) +
      δt * (α * σ * frobSq (pSqrt D * Γ * pSqrt D)) < α * (D * Γ).trace.re := by
  intro Γ Φt
  have hΓ : Γ.PosDef := ricianGamma_posDef hσ hδ hδt B hD hDt
  have hΦ : Φt.PosDef := ricianTildePhi_posDef hδ hDt
  have h1_pos : 0 < (D * (Γ * Γ)).trace.re := by
    have htr : (D * (Γ * Γ)).trace = ((pSqrt D * Γ) * (pSqrt D * Γ)ᴴ).trace := by
      calc (D * (Γ * Γ)).trace = ((pSqrt D * pSqrt D) * (Γ * Γ)).trace := by rw [pSqrt_mul_self hD]
        _ = (pSqrt D * (pSqrt D * (Γ * Γ))).trace := by rw [Matrix.mul_assoc]
        _ = ((pSqrt D * (Γ * Γ)) * pSqrt D).trace := Matrix.trace_mul_comm (pSqrt D) _
        _ = ((pSqrt D * Γ) * (pSqrt D * Γ)ᴴ).trace := by
            simp [Matrix.conjTranspose_mul, pSqrt_conjTranspose, hΓ.isHermitian.eq,
              Matrix.mul_assoc]
    rw [show (D * (Γ * Γ)).trace.re = frobSq (pSqrt D * Γ) by rw [frobSq, htr]]
    refine lt_of_le_of_ne (frobSq_nonneg _) fun h0 ↦ ?_
    have hmul : pSqrt D * Γ = 0 := (frobSq_eq_zero_iff _).1 h0.symm
    let A : Matrix a a ℂ := (σ : ℂ) • (1 + (δt : ℂ) • D) + B * Φt * Bᴴ
    have hinv : Γ * A = 1 := Matrix.nonsing_inv_mul A
      ((Matrix.isUnit_iff_isUnit_det A).1 (posDef_gammaDenom hσ hδ hδt B hD hDt).isUnit)
    have hS0 : pSqrt D = 0 := by
      calc pSqrt D = pSqrt D * (Γ * A) := by rw [hinv, Matrix.mul_one]
        _ = (pSqrt D * Γ) * A := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hmul, zero_mul]
    have hD0 : D = 0 := by rw [← pSqrt_mul_self hD, hS0, zero_mul]
    simp [hD0] at hD_tr
  have h3_nn : 0 ≤ (D * (Γ * B * (Φt * Φt) * Bᴴ * Γ)).trace.re := by
    refine re_trace_mul_posSemidef_nonneg hD ?_
    rw [show Γ * B * (Φt * Φt) * Bᴴ * Γ = (Γ * B * Φt) * (Γ * B * Φt)ᴴ by
      simp [Matrix.conjTranspose_mul, hΓ.isHermitian.eq, hΦ.isHermitian.eq, Matrix.mul_assoc]]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  have htr2 : (D * (Γ * D * Γ)).trace.re = frobSq (pSqrt D * Γ * pSqrt D) := by
    rw [frobSq, trace_sandwich_W hD hΓ.isHermitian.eq]
  have htr4 : (D * (Γ * B * Φt * Dt * Φt * Bᴴ * Γ)).trace.re =
      frobSq (pSqrt D * Γ * B * Φt * pSqrt Dt) := by
    rw [frobSq, trace_sandwich_X hD hDt B hΓ.isHermitian.eq hΦ.isHermitian.eq]
  have hsum : (D * Γ).trace.re = σ * (D * (Γ * Γ)).trace.re +
      (σ * δt) * frobSq (pSqrt D * Γ * pSqrt D) +
      (D * (Γ * B * (Φt * Φt) * Bᴴ * Γ)).trace.re +
      δ * frobSq (pSqrt D * Γ * B * Φt * pSqrt Dt) := by
    have hexp := ricianGamma_self_decomp hσ hδ hδt B hD hDt
    dsimp only [Γ, Φt] at htr2 htr4 ⊢; conv_lhs => rw [hexp]
    simp only [Matrix.mul_add, Matrix.trace_add, Complex.add_re, re_trace_mul_ofReal_smul, htr2,
      htr4]
  rw [hsum, mul_add, mul_add, mul_add]
  linarith [mul_pos hα (mul_pos hσ h1_pos), mul_nonneg hα.le h3_nn]

private lemma mul_sqrt_mul_eq {c x y : ℝ} (hc : 0 ≤ c) :
    c * Real.sqrt (x * y) = Real.sqrt ((c * x) * (c * y)) := by
  calc c * Real.sqrt (x * y) = Real.sqrt (c ^ 2) * Real.sqrt (x * y) := by rw [Real.sqrt_sq hc]
    _ = Real.sqrt (c ^ 2 * (x * y)) := (Real.sqrt_mul (sq_nonneg c) (x * y)).symm
    _ = Real.sqrt ((c * x) * (c * y)) := congrArg Real.sqrt (by ring)

private lemma ricianOneSide_contraction {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (B : Matrix a b ℂ) {D : Matrix a a ℂ} (hD : D.PosSemidef) (hD_tr : 0 < D.trace.re)
    {Dt : Matrix b b ℂ} (hDt : Dt.PosSemidef)
    {δ₁ δ₂ δt₁ δt₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hδt₁ : 0 ≤ δt₁) (hδt₂ : 0 ≤ δt₂)
    (hfp₁ : δ₁ = α * (D * ricianGamma σ δ₁ δt₁ B D Dt).trace.re)
    (hfp₂ : δ₂ = α * (D * ricianGamma σ δ₂ δt₂ B D Dt).trace.re) :
    ∃ p₁ p₂ q₁ q₂ : ℝ, 0 ≤ p₁ ∧ 0 ≤ p₂ ∧ 0 ≤ q₁ ∧ 0 ≤ q₂ ∧ 0 < δ₁ ∧ 0 < δ₂ ∧
      δ₁ * p₁ + δt₁ * q₁ < δ₁ ∧ δ₂ * p₂ + δt₂ * q₂ < δ₂ ∧
      |δ₁ - δ₂| ≤ Real.sqrt (p₁ * p₂) * |δ₁ - δ₂| + Real.sqrt (q₁ * q₂) * |δt₁ - δt₂| := by
  let Γ₁ := ricianGamma σ δ₁ δt₁ B D Dt
  let Γ₂ := ricianGamma σ δ₂ δt₂ B D Dt
  have hΓ₁ : Γ₁.PosDef := ricianGamma_posDef hσ hδ₁ hδt₁ B hD hDt
  have hΓ₂ : Γ₂.PosDef := ricianGamma_posDef hσ hδ₂ hδt₂ B hD hDt
  have hΦt₂ : (ricianTildePhi δ₂ Dt).PosDef := ricianTildePhi_posDef hδ₂ hDt
  have hδ₁_pos : 0 < δ₁ := by rw [hfp₁]; exact mul_pos hα (re_trace_mul_posDef_pos hD hD_tr hΓ₁)
  have hδ₂_pos : 0 < δ₂ := by rw [hfp₂]; exact mul_pos hα (re_trace_mul_posDef_pos hD hD_tr hΓ₂)
  let X₁ := pSqrt D * Γ₁ * B * ricianTildePhi δ₁ Dt * pSqrt Dt
  let X₂ := pSqrt D * Γ₂ * B * ricianTildePhi δ₂ Dt * pSqrt Dt
  let W₁ := pSqrt D * Γ₁ * pSqrt D
  let W₂ := pSqrt D * Γ₂ * pSqrt D
  have hs₁ := ricianOneSide_strict hα hσ hδ₁ hδt₁ B hD hD_tr hDt
  have hs₂ := ricianOneSide_strict hα hσ hδ₂ hδt₂ B hD hD_tr hDt
  have hdiff : δ₁ - δ₂ = (δ₁ - δ₂) * (α * (X₁ * X₂ᴴ).trace.re) -
      (δt₁ - δt₂) * (α * σ * (W₁ * W₂ᴴ).trace.re) := by
    have hfp_sub : δ₁ - δ₂ = α * (D * (Γ₁ - Γ₂)).trace.re := by
      conv_lhs => rw [hfp₁, hfp₂]
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]; ring
    have hΓ_sub := ricianGamma_sub_eq hσ hδ₁ hδ₂ hδt₁ hδt₂ B hD hDt
    have hx := (trace_sandwich_X hD hDt B hΓ₂.isHermitian.eq hΦt₂.isHermitian.eq
      (G₁ := Γ₁) (P₁ := ricianTildePhi δ₁ Dt)).symm
    have hw := (trace_sandwich_W hD hΓ₂.isHermitian.eq (G₁ := Γ₁)).symm
    conv_lhs => rw [hfp_sub, hΓ_sub]
    simp only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, re_trace_mul_ofReal_smul,
      hx, hw, X₁, X₂, W₁, W₂, Γ₁, Γ₂]
    ring
  have habsX : α * |(X₁ * X₂ᴴ).trace.re| ≤ Real.sqrt ((α * frobSq X₁) * (α * frobSq X₂)) :=
    (mul_le_mul_of_nonneg_left (abs_re_trace_mul_conjTranspose_le X₁ X₂) hα.le).trans_eq
      (mul_sqrt_mul_eq hα.le)
  have habsW : α * σ * |(W₁ * W₂ᴴ).trace.re| ≤
      Real.sqrt ((α * σ * frobSq W₁) * (α * σ * frobSq W₂)) :=
    (mul_le_mul_of_nonneg_left (abs_re_trace_mul_conjTranspose_le W₁ W₂)
      (mul_nonneg hα.le hσ.le)).trans_eq (mul_sqrt_mul_eq (mul_nonneg hα.le hσ.le))
  have hbd : |δ₁ - δ₂| ≤ Real.sqrt ((α * frobSq X₁) * (α * frobSq X₂)) * |δ₁ - δ₂| +
      Real.sqrt ((α * σ * frobSq W₁) * (α * σ * frobSq W₂)) * |δt₁ - δt₂| := by
    refine (congrArg abs hdiff).le.trans ((abs_sub _ _).trans ?_)
    simp only [abs_mul, abs_of_pos hα, abs_of_pos hσ]
    linarith [mul_le_mul_of_nonneg_right habsX (abs_nonneg (δ₁ - δ₂)),
      mul_le_mul_of_nonneg_right habsW (abs_nonneg (δt₁ - δt₂))]
  exact ⟨α * frobSq X₁, α * frobSq X₂, α * σ * frobSq W₁, α * σ * frobSq W₂,
    mul_nonneg hα.le (frobSq_nonneg _), mul_nonneg hα.le (frobSq_nonneg _),
    mul_nonneg (mul_nonneg hα.le hσ.le) (frobSq_nonneg _),
    mul_nonneg (mul_nonneg hα.le hσ.le) (frobSq_nonneg _),
    hδ₁_pos, hδ₂_pos, by linarith [hfp₁], by linarith [hfp₂], hbd⟩

private lemma one_sub_mul_one_sub_le_sq_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 - a) * (1 - b) ≤ (1 - Real.sqrt (a * b)) ^ 2 := by
  rw [Real.sqrt_mul ha]
  have h1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have h2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  have hdiff : (1 - Real.sqrt a * Real.sqrt b) ^ 2 - (1 - a) * (1 - b) =
      (Real.sqrt a - Real.sqrt b) ^ 2 := by
    calc (1 - Real.sqrt a * Real.sqrt b) ^ 2 - (1 - a) * (1 - b)
        = (1 - Real.sqrt a * Real.sqrt b) ^ 2 -
            (1 - Real.sqrt a ^ 2) * (1 - Real.sqrt b ^ 2) := by rw [h1, h2]
      _ = (Real.sqrt a - Real.sqrt b) ^ 2 := by ring
  linarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]

private lemma two_by_two_scalar_contraction {δ₁ δ₂ δt₁ δt₂ p₁ p₂ q₁ q₂ pt₁ pt₂ qt₁ qt₂ : ℝ}
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (hpt₁ : 0 ≤ pt₁) (hpt₂ : 0 ≤ pt₂) (hqt₁ : 0 ≤ qt₁) (hqt₂ : 0 ≤ qt₂)
    (hδ₁_pos : 0 < δ₁) (hδ₂_pos : 0 < δ₂) (hδt₁_pos : 0 < δt₁) (hδt₂_pos : 0 < δt₂)
    (hs₁ : δ₁ * p₁ + δt₁ * q₁ < δ₁) (hs₂ : δ₂ * p₂ + δt₂ * q₂ < δ₂)
    (hst₁ : δt₁ * pt₁ + δ₁ * qt₁ < δt₁) (hst₂ : δt₂ * pt₂ + δ₂ * qt₂ < δt₂)
    (hbd : |δ₁ - δ₂| ≤ Real.sqrt (p₁ * p₂) * |δ₁ - δ₂| + Real.sqrt (q₁ * q₂) * |δt₁ - δt₂|)
    (hbdt : |δt₁ - δt₂| ≤
      Real.sqrt (pt₁ * pt₂) * |δt₁ - δt₂| + Real.sqrt (qt₁ * qt₂) * |δ₁ - δ₂|) :
    δ₁ = δ₂ ∧ δt₁ = δt₂ := by
  let sp := Real.sqrt (p₁ * p₂); let spt := Real.sqrt (pt₁ * pt₂)
  let sq := Real.sqrt (q₁ * q₂); let sqt := Real.sqrt (qt₁ * qt₂)
  have h1mp₁ : 0 < 1 - p₁ := pos_of_mul_pos_right
    (show 0 < δ₁ * (1 - p₁) by linarith [mul_nonneg hδt₁_pos.le hq₁]) hδ₁_pos.le
  have h1mp₂ : 0 < 1 - p₂ := pos_of_mul_pos_right
    (show 0 < δ₂ * (1 - p₂) by linarith [mul_nonneg hδt₂_pos.le hq₂]) hδ₂_pos.le
  have h1mpt₁ : 0 < 1 - pt₁ := pos_of_mul_pos_right
    (show 0 < δt₁ * (1 - pt₁) by linarith [mul_nonneg hδ₁_pos.le hqt₁]) hδt₁_pos.le
  have h1mpt₂ : 0 < 1 - pt₂ := pos_of_mul_pos_right
    (show 0 < δt₂ * (1 - pt₂) by linarith [mul_nonneg hδ₂_pos.le hqt₂]) hδt₂_pos.le
  have hprod₁ : q₁ * qt₁ < (1 - p₁) * (1 - pt₁) := by
    have hm := mul_lt_mul'' (show δt₁ * q₁ < δ₁ * (1 - p₁) by linarith)
      (show δ₁ * qt₁ < δt₁ * (1 - pt₁) by linarith)
      (mul_nonneg hδt₁_pos.le hq₁) (mul_nonneg hδ₁_pos.le hqt₁)
    exact lt_of_mul_lt_mul_left (by simpa [mul_assoc, mul_left_comm, mul_comm] using hm)
      (mul_pos hδ₁_pos hδt₁_pos).le
  have hprod₂ : q₂ * qt₂ < (1 - p₂) * (1 - pt₂) := by
    have hm := mul_lt_mul'' (show δt₂ * q₂ < δ₂ * (1 - p₂) by linarith)
      (show δ₂ * qt₂ < δt₂ * (1 - pt₂) by linarith)
      (mul_nonneg hδt₂_pos.le hq₂) (mul_nonneg hδ₂_pos.le hqt₂)
    exact lt_of_mul_lt_mul_left (by simpa [mul_assoc, mul_left_comm, mul_comm] using hm)
      (mul_pos hδ₂_pos hδt₂_pos).le
  have hprod12 : (q₁ * q₂) * (qt₁ * qt₂) < ((1 - p₁) * (1 - p₂)) * ((1 - pt₁) * (1 - pt₂)) := by
    have hm := mul_lt_mul'' hprod₁ hprod₂ (mul_nonneg hq₁ hqt₁) (mul_nonneg hq₂ hqt₂)
    linarith [show (q₁ * qt₁) * (q₂ * qt₂) = (q₁ * q₂) * (qt₁ * qt₂) by ring,
      show ((1 - p₁) * (1 - pt₁)) * ((1 - p₂) * (1 - pt₂)) =
        ((1 - p₁) * (1 - p₂)) * ((1 - pt₁) * (1 - pt₂)) by ring]
  have h1_sp : 0 < 1 - sp := by
    have := mul_lt_mul'' (show p₁ < 1 by linarith) (show p₂ < 1 by linarith) hp₁ hp₂
    linarith [Real.sqrt_lt_sqrt (mul_nonneg hp₁ hp₂) (show p₁ * p₂ < 1 by linarith), Real.sqrt_one]
  have h1_spt : 0 < 1 - spt := by
    have := mul_lt_mul'' (show pt₁ < 1 by linarith) (show pt₂ < 1 by linarith) hpt₁ hpt₂
    linarith [Real.sqrt_lt_sqrt (mul_nonneg hpt₁ hpt₂) (show pt₁ * pt₂ < 1 by linarith),
      Real.sqrt_one]
  have hdet_sq : (sq * sqt) ^ 2 < ((1 - sp) * (1 - spt)) ^ 2 := by
    dsimp [sq, sqt, sp, spt]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hq₁ hq₂), Real.sq_sqrt (mul_nonneg hqt₁ hqt₂), mul_pow]
    exact hprod12.trans_le (mul_le_mul (one_sub_mul_one_sub_le_sq_sqrt hp₁ hp₂)
      (one_sub_mul_one_sub_le_sq_sqrt hpt₁ hpt₂) (mul_pos h1mpt₁ h1mpt₂).le (sq_nonneg _))
  have hdet : sq * sqt < (1 - sp) * (1 - spt) := by
    have hlt := Real.sqrt_lt_sqrt (sq_nonneg _) hdet_sq
    rwa [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      Real.sqrt_sq (mul_pos h1_sp h1_spt).le] at hlt
  have hlin1 : (1 - sp) * |δ₁ - δ₂| ≤ sq * |δt₁ - δt₂| := by linarith
  have hlin2 : (1 - spt) * |δt₁ - δt₂| ≤ sqt * |δ₁ - δ₂| := by linarith
  have hx0 : |δ₁ - δ₂| = 0 := by
    by_contra hne
    have hx_pos : 0 < |δ₁ - δ₂| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    have hc1 := mul_le_mul_of_nonneg_left hlin1 h1_spt.le
    have hc2 := mul_le_mul_of_nonneg_left hlin2 (Real.sqrt_nonneg (q₁ * q₂))
    have hc3 := mul_lt_mul_of_pos_right hdet hx_pos
    dsimp [sq] at hc1 hc2 hc3; linarith
  have hy0 : |δt₁ - δt₂| = 0 := by
    rw [hx0, mul_zero] at hlin2
    exact le_antisymm (nonpos_of_mul_nonpos_right hlin2 h1_spt) (abs_nonneg _)
  exact ⟨sub_eq_zero.1 (abs_eq_zero.1 hx0), sub_eq_zero.1 (abs_eq_zero.1 hy0)⟩

private lemma ricianFixedPoint_unique [Nonempty n] {σ : ℝ} (hσ : 0 < σ)
    (B : Matrix m n ℂ) {D : Matrix m m ℂ} (hD : D.PosSemidef)
    {Dt : Matrix n n ℂ} (hDt : Dt.PosSemidef)
    {δ₁ δt₁ δ₂ δt₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδt₁ : 0 ≤ δt₁) (hδ₂ : 0 ≤ δ₂) (hδt₂ : 0 ≤ δt₂)
    (hfp₁ : IsRicianMatrixFixedPoint σ B D Dt δ₁ δt₁)
    (hfp₂ : IsRicianMatrixFixedPoint σ B D Dt δ₂ δt₂) : δ₁ = δ₂ ∧ δt₁ = δt₂ := by
  have hα : 0 < 1 / (Fintype.card n : ℝ) := by positivity
  by_cases hD0 : D = 0
  · subst hD0
    have h1 : δ₁ = 0 := by simpa using hfp₁.1
    have h2 : δ₂ = 0 := by simpa using hfp₂.1
    refine ⟨h1.trans h2.symm, ?_⟩; rw [hfp₁.2, hfp₂.2, h1, h2]
    simp [ricianTildeGamma_def, ricianPhi_def]
  · by_cases hDt0 : Dt = 0
    · subst hDt0
      have h1 : δt₁ = 0 := by simpa using hfp₁.2
      have h2 : δt₂ = 0 := by simpa using hfp₂.2
      refine ⟨?_, h1.trans h2.symm⟩; rw [hfp₁.1, hfp₂.1, h1, h2]
      simp [ricianGamma_def, ricianTildePhi_def]
    · have hD_tr : 0 < D.trace.re := lt_of_le_of_ne
        (by rw [re_trace_posSemidef_eq_frobSq hD]; exact frobSq_nonneg _)
        (fun h ↦ hD0 ((posSemidef_eq_zero_iff_re_trace hD).1 h.symm))
      have hDt_tr : 0 < Dt.trace.re := lt_of_le_of_ne
        (by rw [re_trace_posSemidef_eq_frobSq hDt]; exact frobSq_nonneg _)
        (fun h ↦ hDt0 ((posSemidef_eq_zero_iff_re_trace hDt).1 h.symm))
      obtain ⟨p₁, p₂, q₁, q₂, hp₁, hp₂, hq₁, hq₂, hδ₁_pos, hδ₂_pos, hs₁, hs₂, hbd⟩ :=
        ricianOneSide_contraction hα hσ B hD hD_tr hDt hδ₁ hδ₂ hδt₁ hδt₂ hfp₁.1 hfp₂.1
      have hfp₁' : δt₁ = (1 / (Fintype.card n : ℝ)) *
          (Dt * ricianGamma σ δt₁ δ₁ Bᴴ Dt D).trace.re := by
        rw [ricianGamma_conjTranspose_eq_tildeGamma]; exact hfp₁.2
      have hfp₂' : δt₂ = (1 / (Fintype.card n : ℝ)) *
          (Dt * ricianGamma σ δt₂ δ₂ Bᴴ Dt D).trace.re := by
        rw [ricianGamma_conjTranspose_eq_tildeGamma]; exact hfp₂.2
      obtain ⟨pt₁, pt₂, qt₁, qt₂, hpt₁, hpt₂, hqt₁, hqt₂, hδt₁_pos, hδt₂_pos, hst₁, hst₂, hbdt⟩ :=
        ricianOneSide_contraction hα hσ Bᴴ hDt hDt_tr hD hδt₁ hδt₂ hδ₁ hδ₂ hfp₁' hfp₂'
      exact two_by_two_scalar_contraction hp₁ hp₂ hq₁ hq₂ hpt₁ hpt₂ hqt₁ hqt₂
        hδ₁_pos hδ₂_pos hδt₁_pos hδt₂_pos hs₁ hs₂ hst₁ hst₂ hbd hbdt

private lemma continuousOn_inv_of_posDef {X a : Type*} [TopologicalSpace X] [Fintype a]
    [DecidableEq a] {s : Set X} {F : X → Matrix a a ℂ} (hF : ContinuousOn F s)
    (hpd : ∀ x ∈ s, (F x).PosDef) : ContinuousOn (fun x ↦ (F x)⁻¹) s := by
  have heq : ∀ x, (F x)⁻¹ = ((F x).det)⁻¹ • (F x).adjugate := fun x ↦ by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  simp_rw [heq]
  exact ((continuous_id.matrix_det.comp_continuousOn hF).inv₀ fun x hx ↦
    isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det (F x)).1 (hpd x hx).isUnit)).smul
      (continuous_id.matrix_adjugate.comp_continuousOn hF)

private lemma continuous_re_trace_mul {a : Type*} [Fintype a] (D : Matrix a a ℂ) :
    Continuous (fun M : Matrix a a ℂ ↦ (D * M).trace.re) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]; fun_prop

private lemma continuousOn_ricianGamma {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {s : Set (ℝ × ℝ)}
    (hs : ∀ p ∈ s, 0 ≤ p.1 ∧ 0 ≤ p.2) {σ : ℝ} (hσ : 0 < σ)
    (B : Matrix a b ℂ) {D : Matrix a a ℂ} (hD : D.PosSemidef)
    {Dt : Matrix b b ℂ} (hDt : Dt.PosSemidef) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ricianGamma σ p.1 p.2 B D Dt) s := by
  have hc1 : Continuous (fun p : ℝ × ℝ ↦ (1 : Matrix b b ℂ) + (p.1 : ℂ) • Dt) := by fun_prop
  have hphi : ContinuousOn (fun p : ℝ × ℝ ↦ ricianTildePhi p.1 Dt) s :=
    continuousOn_inv_of_posDef hc1.continuousOn (fun p hp ↦ posDef_one_add_smul (hs p hp).1 hDt)
  refine continuousOn_inv_of_posDef ?_
    (fun p hp ↦ posDef_gammaDenom hσ (hs p hp).1 (hs p hp).2 B hD hDt)
  have h1 : Continuous (fun p : ℝ × ℝ ↦ (σ : ℂ) • ((1 : Matrix a a ℂ) + (p.2 : ℂ) • D)) := by
    fun_prop
  have h2 : Continuous (fun M : Matrix b b ℂ ↦ B * M * Bᴴ) := by
    refine continuous_matrix fun i j ↦ ?_; simp only [Matrix.mul_apply]; fun_prop
  exact h1.continuousOn.add (h2.comp_continuousOn hphi)

private lemma continuousOn_ricianTildeGamma {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {s : Set (ℝ × ℝ)}
    (hs : ∀ p ∈ s, 0 ≤ p.1 ∧ 0 ≤ p.2) {σ : ℝ} (hσ : 0 < σ)
    (B : Matrix a b ℂ) {D : Matrix a a ℂ} (hD : D.PosSemidef)
    {Dt : Matrix b b ℂ} (hDt : Dt.PosSemidef) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ricianTildeGamma σ p.1 p.2 B D Dt) s := by
  have hc1 : Continuous (fun p : ℝ × ℝ ↦ (1 : Matrix a a ℂ) + (p.2 : ℂ) • D) := by fun_prop
  have hphi : ContinuousOn (fun p : ℝ × ℝ ↦ ricianPhi p.2 D) s :=
    continuousOn_inv_of_posDef hc1.continuousOn (fun p hp ↦ posDef_one_add_smul (hs p hp).2 hD)
  refine continuousOn_inv_of_posDef ?_
    (fun p hp ↦ posDef_tildeGammaDenom hσ (hs p hp).1 (hs p hp).2 B hD hDt)
  have h1 : Continuous (fun p : ℝ × ℝ ↦ (σ : ℂ) • ((1 : Matrix b b ℂ) + (p.1 : ℂ) • Dt)) := by
    fun_prop
  have h2 : Continuous (fun M : Matrix a a ℂ ↦ Bᴴ * M * B) := by
    refine continuous_matrix fun i j ↦ ?_; simp only [Matrix.mul_apply]; fun_prop
  exact h1.continuousOn.add (h2.comp_continuousOn hphi)

private lemma exists_coupled_scalar_fixedPoint {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (f₁ f₂ : ℝ → ℝ → ℝ)
    (hf₁_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f₁ p.1 p.2) {p | 0 ≤ p.1 ∧ 0 ≤ p.2})
    (hf₂_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f₂ p.1 p.2) {p | 0 ≤ p.1 ∧ 0 ≤ p.2})
    (hf₁_bds : ∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ f₁ x y ∧ f₁ x y ≤ M₁)
    (hf₂_bds : ∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ f₂ x y ∧ f₂ x y ≤ M₂)
    (hf₁_uniq : ∀ y, 0 ≤ y → ∀ x₁ x₂, 0 ≤ x₁ → 0 ≤ x₂ →
      x₁ = f₁ x₁ y → x₂ = f₁ x₂ y → x₁ = x₂) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x = f₁ x y ∧ y = f₂ x y := by
  have hex : ∀ y, 0 ≤ y → ∃ x ∈ Set.Icc 0 M₁, x = f₁ x y := fun y hy ↦ by
    let g : ℝ → ℝ := fun x ↦ x - f₁ x y
    have hg_c : ContinuousOn g (Set.Icc 0 M₁) :=
      continuousOn_id.sub (hf₁_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x hx ↦ ⟨hx.1, hy⟩)
    have hg0 : g 0 ≤ 0 := by dsimp [g]; linarith [(hf₁_bds 0 y le_rfl hy).1]
    have hgM : 0 ≤ g M₁ := by dsimp [g]; linarith [(hf₁_bds M₁ y hM₁ hy).2]
    obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc hM₁ hg_c ⟨hg0, hgM⟩
    exact ⟨x, hx_mem, sub_eq_zero.1 hx_eq⟩
  let xHat : ℝ → ℝ := fun y ↦ if h : 0 ≤ y then (hex y h).choose else 0
  have hxHat_spec : ∀ y, 0 ≤ y → xHat y ∈ Set.Icc 0 M₁ ∧ xHat y = f₁ (xHat y) y := fun y hy ↦ by
    dsimp only [xHat]; split_ifs; exact (hex y hy).choose_spec
  have hxHat_cont : ContinuousOn xHat (Set.Icc 0 M₂) := by
    rw [continuousOn_iff_isClosed]; intro C hC
    let A : Set (ℝ × ℝ) := (Set.Icc 0 M₁ ∩ C) ×ˢ Set.Icc 0 M₂
    have hA_comp : IsCompact A := (isCompact_Icc.inter_right hC).prod isCompact_Icc
    let hfun : ℝ × ℝ → ℝ := fun p ↦ p.1 - f₁ p.1 p.2
    have hh_c : ContinuousOn hfun A :=
      continuous_fst.continuousOn.sub (hf₁_cont.mono fun p hp ↦ ⟨hp.1.1.1, hp.2.1⟩)
    obtain ⟨F, hF, heq⟩ := continuousOn_iff_isClosed.1 hh_c {0} isClosed_singleton
    have hK_comp : IsCompact (hfun ⁻¹' {(0 : ℝ)} ∩ A) :=
      hA_comp.of_isClosed_subset (by rw [heq]; exact hF.inter hA_comp.isClosed)
        Set.inter_subset_right
    refine ⟨Prod.snd '' (hfun ⁻¹' {(0 : ℝ)} ∩ A), (hK_comp.image continuous_snd).isClosed, ?_⟩
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Prod.exists, A, hfun,
      Set.mem_prod, Set.mem_singleton_iff]
    refine ⟨fun ⟨hyC, hy⟩ ↦ ?_, fun ⟨⟨x, y', ⟨hxfp, ⟨hxQ, hxC⟩, _⟩, hy_eq⟩, hy⟩ ↦ ?_⟩
    · obtain ⟨hmem, hfp⟩ := hxHat_spec y hy.1
      exact ⟨⟨xHat y, y, ⟨sub_eq_zero.2 hfp, ⟨hmem, hyC⟩, hy⟩, rfl⟩, hy⟩
    · subst hy_eq; obtain ⟨hmem, hfp⟩ := hxHat_spec y' hy.1
      exact ⟨hf₁_uniq y' hy.1 x (xHat y') hxQ.1 hmem.1 (sub_eq_zero.1 hxfp) hfp ▸ hxC, hy⟩
  let ψ : ℝ → ℝ := fun y ↦ y - f₂ (xHat y) y
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 M₂) :=
    continuousOn_id.sub (hf₂_cont.comp (hxHat_cont.prodMk continuousOn_id)
      fun y hy ↦ ⟨(hxHat_spec y hy.1).1.1, hy.1⟩)
  have hψ0 : ψ 0 ≤ 0 := by
    dsimp [ψ]; linarith [(hf₂_bds (xHat 0) 0 (hxHat_spec 0 le_rfl).1.1 le_rfl).1]
  have hψM : 0 ≤ ψ M₂ := by
    dsimp [ψ]; linarith [(hf₂_bds (xHat M₂) M₂ (hxHat_spec M₂ hM₂).1.1 hM₂).2]
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc hM₂ hψ_cont ⟨hψ0, hψM⟩
  obtain ⟨hx_mem, hx_eq⟩ := hxHat_spec y hy_mem.1
  exact ⟨xHat y, y, hx_mem.1, hy_mem.1, hx_eq, sub_eq_zero.1 hy_eq⟩

/-- Existence and uniqueness of a nonnegative solution `(δ, δ_tilde)` to the Rician matrix
fixed-point system `IsRicianMatrixFixedPoint`. -/
theorem existsUnique_nonneg_ricianMatrixFixedPoint [Nonempty n] {noiseVar : ℝ}
    (hσ : 0 < noiseVar) (B : Matrix m n ℂ) {D : Matrix m m ℂ} (hD : D.PosSemidef)
    {D_tilde : Matrix n n ℂ} (hDt : D_tilde.PosSemidef) :
    ∃! p : ℝ × ℝ, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
      IsRicianMatrixFixedPoint noiseVar B D D_tilde p.1 p.2 := by
  let S₀ : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2}
  let α : ℝ := 1 / (Fintype.card n : ℝ)
  have hα : 0 < α := by positivity
  let f₁ := fun δ δt ↦ α * (D * ricianGamma noiseVar δ δt B D D_tilde).trace.re
  let f₂ := fun δ δt ↦ α * (D_tilde * ricianTildeGamma noiseVar δ δt B D D_tilde).trace.re
  have hM₁ : 0 ≤ α * (noiseVar⁻¹ * D.trace.re) :=
    mul_nonneg hα.le (mul_nonneg (inv_nonneg.2 hσ.le)
      ((re_trace_mul_posSemidef_nonneg hD Matrix.PosDef.one.posSemidef).trans_eq
        (by rw [Matrix.mul_one])))
  have hM₂ : 0 ≤ α * (noiseVar⁻¹ * D_tilde.trace.re) :=
    mul_nonneg hα.le (mul_nonneg (inv_nonneg.2 hσ.le)
      ((re_trace_mul_posSemidef_nonneg hDt Matrix.PosDef.one.posSemidef).trans_eq
        (by rw [Matrix.mul_one])))
  have hf₁_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f₁ p.1 p.2) S₀ :=
    (continuous_const.mul (continuous_re_trace_mul D)).comp_continuousOn
      (continuousOn_ricianGamma (fun _ hp ↦ hp) hσ B hD hDt)
  have hf₂_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f₂ p.1 p.2) S₀ :=
    (continuous_const.mul (continuous_re_trace_mul D_tilde)).comp_continuousOn
      (continuousOn_ricianTildeGamma (fun _ hp ↦ hp) hσ B hD hDt)
  have hf₁_uniq : ∀ δt, 0 ≤ δt → ∀ δ₁ δ₂, 0 ≤ δ₁ → 0 ≤ δ₂ →
      δ₁ = f₁ δ₁ δt → δ₂ = f₁ δ₂ δt → δ₁ = δ₂ := fun δt hδt δ₁ δ₂ hδ₁ hδ₂ heq₁ heq₂ ↦ by
    by_cases hD0 : D = 0
    · subst hD0; simp [f₁] at heq₁ heq₂; exact heq₁.trans heq₂.symm
    · have hD_tr : 0 < D.trace.re := lt_of_le_of_ne
        (by rw [re_trace_posSemidef_eq_frobSq hD]; exact frobSq_nonneg _)
        (fun h ↦ hD0 ((posSemidef_eq_zero_iff_re_trace hD).1 h.symm))
      obtain ⟨p₁, p₂, _, _, hp₁, hp₂, hq₁, hq₂, hδ₁_pos, hδ₂_pos, hs₁, hs₂, hbd⟩ :=
        ricianOneSide_contraction hα hσ B hD hD_tr hDt hδ₁ hδ₂ hδt hδt heq₁ heq₂
      simp only [sub_self, abs_zero, mul_zero, add_zero] at hbd
      have hp₁_lt : p₁ < 1 := by
        have := pos_of_mul_pos_right
          (show 0 < δ₁ * (1 - p₁) by linarith [mul_nonneg hδt hq₁]) hδ₁_pos.le
        linarith
      have hp₂_lt : p₂ < 1 := by
        have := pos_of_mul_pos_right
          (show 0 < δ₂ * (1 - p₂) by linarith [mul_nonneg hδt hq₂]) hδ₂_pos.le
        linarith
      have hlt := mul_lt_mul'' hp₁_lt hp₂_lt hp₁ hp₂
      have h1_sub : 0 < 1 - Real.sqrt (p₁ * p₂) := by
        linarith [Real.sqrt_lt_sqrt (mul_nonneg hp₁ hp₂) (show p₁ * p₂ < 1 by linarith),
          Real.sqrt_one]
      exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm
        (nonpos_of_mul_nonpos_right (by linarith) h1_sub) (abs_nonneg _)))
  obtain ⟨δ, δt, hδ, hδt, h1, h2⟩ := exists_coupled_scalar_fixedPoint hM₁ hM₂ f₁ f₂
    hf₁_cont hf₂_cont
    (fun δ δt hδ hδt ↦ ⟨mul_nonneg hα.le
      (re_trace_mul_posSemidef_nonneg hD (ricianGamma_posDef hσ hδ hδt B hD hDt).posSemidef),
      mul_le_mul_of_nonneg_left (re_trace_mul_ricianGamma_le hσ hδ hδt B hD hDt) hα.le⟩)
    (fun δ δt hδ hδt ↦ by
      dsimp only [f₂]; rw [← ricianGamma_conjTranspose_eq_tildeGamma]
      exact ⟨mul_nonneg hα.le
        (re_trace_mul_posSemidef_nonneg hDt (ricianGamma_posDef hσ hδt hδ Bᴴ hDt hD).posSemidef),
        mul_le_mul_of_nonneg_left (re_trace_mul_ricianGamma_le hσ hδt hδ Bᴴ hDt hD) hα.le⟩)
    hf₁_uniq
  refine ⟨(δ, δt), ⟨hδ, hδt, h1, h2⟩, fun ⟨δ', δt'⟩ ⟨hδ', hδt', hfp'⟩ ↦ ?_⟩
  have heq := ricianFixedPoint_unique hσ B hD hDt hδ' hδt' hδ hδt hfp' ⟨h1, h2⟩
  exact Prod.ext heq.1 heq.2

/-- When `0 < D.trace.re` and `0 < D_tilde.trace.re`, there exists a unique strictly positive
solution `(δ, δ_tilde)` (`0 < δ`, `0 < δ_tilde`) to `IsRicianMatrixFixedPoint`. -/
theorem existsUnique_pos_ricianMatrixFixedPoint [Nonempty n] {noiseVar : ℝ}
    (hσ : 0 < noiseVar) (B : Matrix m n ℂ) {D : Matrix m m ℂ} (hD : D.PosSemidef)
    (hD_tr : 0 < D.trace.re) {D_tilde : Matrix n n ℂ} (hDt : D_tilde.PosSemidef)
    (hDt_tr : 0 < D_tilde.trace.re) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
      IsRicianMatrixFixedPoint noiseVar B D D_tilde p.1 p.2 := by
  have hα : 0 < 1 / (Fintype.card n : ℝ) := by positivity
  obtain ⟨p, ⟨hp1, hp2, hfp⟩, huniq⟩ := existsUnique_nonneg_ricianMatrixFixedPoint hσ B hD hDt
  have hp1_pos : 0 < p.1 := by
    rw [hfp.1]; exact mul_pos hα (re_trace_mul_posDef_pos hD hD_tr
      (ricianGamma_posDef hσ hp1 hp2 B hD hDt))
  have hp2_pos : 0 < p.2 := by
    rw [hfp.2]; exact mul_pos hα (re_trace_mul_posDef_pos hDt hDt_tr
      (ricianTildeGamma_posDef hσ hp1 hp2 B hD hDt))
  exact ⟨p, ⟨hp1_pos, hp2_pos, hfp⟩, fun q ⟨hq1, hq2, hqfp⟩ ↦ huniq q ⟨hq1.le, hq2.le, hqfp⟩⟩

/-- Concrete `2 × 2` non-diagonal complex witness instantiating
`existsUnique_pos_ricianMatrixFixedPoint` with nonzero off-diagonal entries in both `B` and `D`. -/
theorem exists_ricianMatrixFixedPoint_fin_two_witness :
    ∃ (B D D_tilde : Matrix (Fin 2) (Fin 2) ℂ),
      B 0 1 ≠ 0 ∧ D 0 1 ≠ 0 ∧ D.PosSemidef ∧ D_tilde.PosSemidef ∧
      0 < D.trace.re ∧ 0 < D_tilde.trace.re ∧
      ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧ IsRicianMatrixFixedPoint 1 B D D_tilde p.1 p.2 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then Complex.I else if i = j then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℂ := A
  let D : Matrix (Fin 2) (Fin 2) ℂ := Aᴴ * A
  let Dt : Matrix (Fin 2) (Fin 2) ℂ := A * Aᴴ
  have hB01 : B 0 1 ≠ 0 := by simp [B, A, Complex.I_ne_zero]
  have hD01 : D 0 1 ≠ 0 := by
    simp [D, A, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_ne_zero]
  have hD_psd : D.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hDt_psd : Dt.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose A
  have hD_tr : 0 < D.trace.re := by
    norm_num [D, A, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
  have hDt_tr : 0 < Dt.trace.re := by
    change 0 < frobSq A
    rw [frobSq_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [A]
  exact ⟨B, D, Dt, hB01, hD01, hD_psd, hDt_psd, hD_tr, hDt_tr,
    existsUnique_pos_ricianMatrixFixedPoint zero_lt_one B hD_psd hD_tr hDt_psd hDt_tr⟩

end CarriersAndFixedPoint

end ProbabilityTheory
