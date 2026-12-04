/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.PosDefPolar
public import PaperLib.Algebra.KTheory.BorelRegulator.VoronoiCuspForms
public import TauCeti.Analysis.Calculus.DifferentialForm.Poincare

import all PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PaperLib.Algebra.KTheory.GarlandSiegel.SiegelShellMoment

/-!
# Spectral Line-Segment Bounds and Logarithmic Cartan-Gauge Poincaré Growth

Establishes under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`) the spectral
and logarithmic growth estimates for TauCeti's convex Poincaré homotopy `poincareHomotopy` on the
archimedean positive-definite cone `ArchPosCone F₀ N`:

1. **Spectral Line-Segment Bounds (`posDef_lineMap_bounds`)**: sharp `L2Operator`-norm estimates
   along affine segments `P_t = (1 - t) U + t P` in the positive-definite cone.
2. **Logarithmic Cartan Gauge & Frame Norm (`cartanGauge`, `cartanFormNorm`)**: defines the
   Cartan-frame operator norm `‖(η P.1).compContinuousLinearMap (posSqrtConjCLM P)‖` and proves
   uniform boundedness for invariant forms `invSmoothFormAmb φ`
   (`cartanFormNorm_invSmoothForm_le`).
3. **Poincaré Homotopy Growth (`cartanFormNorm_poincareHomotopy_le`)**: proves that
   `poincareHomotopy u₀.1` raises logarithmic Cartan-gauge degree by at most `1`, and bounds
   `frameEvalRough` and `(cartanGauge (archConeAct q e)) ^ k` polynomially in `1 + archEnv q`.
-/

public noncomputable section

open AffineMap Bundle Filter Function Matrix MeasureTheory Metric Module
open NumberField Set Submodule TopologicalSpace Topology
open PaperLib.Algebra.KTheory.BorelRegulator.CongruenceVoronoiBridge
open PaperLib.Algebra.KTheory.BorelRegulator.PosDefPolar
open PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
open PaperLib.Algebra.KTheory.BorelRegulator.VoronoiCuspForms
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceSiegelDomain
open PaperLib.Algebra.KTheory.GarlandSiegel.ProjectiveHaarBox
open PaperLib.Algebra.KTheory.GarlandSiegel.SiegelShellMoment
open TauCeti
open scoped BigOperators ComplexOrder Manifold Matrix MatrixGroups MatrixOrder
  Matrix.Norms.L2Operator NumberField Pointwise
open scoped PaperLib.Algebra.KTheory.BorelRegulator.CongruenceVoronoiBridge
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel

namespace PaperLib.Algebra.KTheory.BorelRegulator.CartanPoincareGrowth

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-! ### 1. Spectral Line-Segment Matrix Bounds and Logarithmic Integrals -/

section SpectralLineBounds

variable {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}

/-- Left multiplication by a unitary matrix preserves `L2Operator` norm
(`\label{lem:br-btd-spectral}`). -/
private theorem unitary_mul_l2_opNorm {V A : Matrix (Fin N) (Fin N) 𝕜}
    (hV : V ∈ Matrix.unitaryGroup (Fin N) 𝕜) : ‖V * A‖ = ‖A‖ := by
  have hVV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hsq : ‖V * A‖ * ‖V * A‖ = ‖A‖ * ‖A‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.l2_opNorm_conjTranspose_mul_self,
      Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V A, hVV, Matrix.one_mul]
  have h1 : ‖V * A‖ ^ 2 = ‖A‖ ^ 2 := by simpa [sq] using hsq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1

/-- Right multiplication by a unitary matrix preserves `L2Operator` norm
(`\label{lem:br-btd-spectral}`). -/
private theorem mul_unitary_l2_opNorm {V A : Matrix (Fin N) (Fin N) 𝕜}
    (hV : V ∈ Matrix.unitaryGroup (Fin N) 𝕜) : ‖A * V‖ = ‖A‖ := by
  have hVs : Vᴴ ∈ Matrix.unitaryGroup (Fin N) 𝕜 := Unitary.star_mem hV
  rw [← Matrix.l2_opNorm_conjTranspose (A * V), Matrix.conjTranspose_mul,
    unitary_mul_l2_opNorm hVs, Matrix.l2_opNorm_conjTranspose]

/-- Rayleigh-quotient upper bound for the `L2Operator` norm of a positive-definite matrix
(`\label{lem:br-btd-spectral}`). -/
private theorem posDef_l2_opNorm_le_of_rayleigh {A : Matrix (Fin N) (Fin N) 𝕜} (hA : A.PosDef)
    {C : ℝ} (hC : 0 ≤ C)
    (hray : ∀ x : Fin N → 𝕜, RCLike.re (star x ⬝ᵥ (A *ᵥ x)) ≤ C * RCLike.re (star x ⬝ᵥ x)) :
    ‖A‖ ≤ C := by
  let U : Matrix.unitaryGroup (Fin N) 𝕜 := hA.isHermitian.eigenvectorUnitary
  have hspec :
      A = U.1 * Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) * star U.1 := by
    simpa [Unitary.conjStarAlgAut_apply, U] using hA.isHermitian.spectral_theorem
  rw [hspec, mul_unitary_l2_opNorm (Unitary.star_mem U.2), unitary_mul_l2_opNorm U.2,
    Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hC).mpr fun i ↦ ?_
  have heig_pos : 0 < hA.isHermitian.eigenvalues i := hA.eigenvalues_pos i
  simp only [Function.comp_apply, RCLike.norm_ofReal, abs_of_pos heig_pos]
  rw [hA.isHermitian.eigenvalues_eq i]
  have hnorm1 : RCLike.re (star ⇑(hA.isHermitian.eigenvectorBasis i) ⬝ᵥ
      ⇑(hA.isHermitian.eigenvectorBasis i)) = 1 := by
    have h1 : inner 𝕜 (hA.isHermitian.eigenvectorBasis i) (hA.isHermitian.eigenvectorBasis i) =
        (1 : 𝕜) := by
      rw [inner_self_eq_norm_sq_to_K, hA.isHermitian.eigenvectorBasis.orthonormal.1 i]; simp
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
    simpa using congrArg RCLike.re h1
  simpa [hnorm1, mul_one] using hray ⇑(hA.isHermitian.eigenvectorBasis i)

/-- Every matrix satisfies the Cauchy–Schwarz Rayleigh bound `re(x* A x) ≤ ‖A‖ * re(x* x)`
(`\label{lem:br-btd-spectral}`). -/
private theorem matrix_rayleigh_le_norm (A : Matrix (Fin N) (Fin N) 𝕜) (x : Fin N → 𝕜) :
    RCLike.re (star x ⬝ᵥ (A *ᵥ x)) ≤ ‖A‖ * RCLike.re (star x ⬝ᵥ x) := by
  let u : EuclideanSpace 𝕜 (Fin N) := WithLp.toLp 2 x
  have hinner : star x ⬝ᵥ (A *ᵥ x) = inner 𝕜 u (Matrix.toEuclideanCLM (𝕜 := 𝕜) A u) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanCLM_toLp, dotProduct_comm]
  have hnorm_sq : RCLike.re (star x ⬝ᵥ x) = ‖u‖ ^ 2 := by
    have h1 : inner 𝕜 u u = ((‖u‖ ^ 2 : ℝ) : 𝕜) := by
      simp [inner_self_eq_norm_sq_to_K]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
    simpa using congrArg RCLike.re h1
  rw [hinner, hnorm_sq]
  calc RCLike.re (inner 𝕜 u (Matrix.toEuclideanCLM (𝕜 := 𝕜) A u))
      ≤ ‖inner 𝕜 u (Matrix.toEuclideanCLM (𝕜 := 𝕜) A u)‖ := RCLike.re_le_norm _
    _ ≤ ‖u‖ * ‖Matrix.toEuclideanCLM (𝕜 := 𝕜) A u‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖Matrix.toEuclideanCLM (𝕜 := 𝕜) A‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := 𝕜) A).le_opNorm u) (norm_nonneg _)
    _ = ‖A‖ * ‖u‖ ^ 2 := by rw [Matrix.l2_opNorm_toEuclideanCLM]; ring

private theorem star_mulVec_dotProduct_eq {A B : Matrix (Fin N) (Fin N) 𝕜} (hA : A.IsHermitian)
    (x : Fin N → 𝕜) :
    star (A *ᵥ x) ⬝ᵥ (B *ᵥ (A *ᵥ x)) = star x ⬝ᵥ ((A * B * A) *ᵥ x) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hA.eq, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

private theorem posDef_rayleigh_nonneg {A : Matrix (Fin N) (Fin N) 𝕜} (hA : A.PosDef)
    (x : Fin N → 𝕜) : 0 ≤ RCLike.re (star x ⬝ᵥ (A *ᵥ x)) :=
  (RCLike.nonneg_iff.mp (hA.posSemidef.dotProduct_mulVec_nonneg x)).1

/-- Lower Rayleigh bound `re(x* x) ≤ ‖P⁻¹‖ * re(x* P x)` for positive-definite `P`
(`\label{lem:br-btd-spectral}`). -/
private theorem posDef_inv_rayleigh_lower {P : Matrix (Fin N) (Fin N) 𝕜} (hP : P.PosDef)
    (x : Fin N → 𝕜) :
    RCLike.re (star x ⬝ᵥ x) ≤ ‖P⁻¹‖ * RCLike.re (star x ⬝ᵥ (P *ᵥ x)) := by
  let S := P ^ (1 / 2 : ℝ)
  let Si := P ^ (-(1 / 2 : ℝ))
  have hS_herm : S.IsHermitian := (posDef_rpow hP (1 / 2)).isHermitian
  have hSi_herm : Si.IsHermitian := (posDef_rpow hP (-(1 / 2))).isHermitian
  have hSS : S * S = P := by
    dsimp only [S]
    rw [← posDef_rpow_add hP, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, posDef_rpow_one hP]
  have hSiSi : Si * Si = P⁻¹ := by
    dsimp only [Si]
    rw [← posDef_rpow_add hP, show -(1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num, posDef_rpow_neg_one hP]
  have hSiS : Si * S = 1 := by
    dsimp only [Si, S]
    rw [← posDef_rpow_add hP, show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, posDef_rpow_zero hP]
  let y := S *ᵥ x
  have hy_inv : Si *ᵥ y = x := by dsimp only [y]; rw [Matrix.mulVec_mulVec, hSiS, Matrix.one_mulVec]
  have h1 : star x ⬝ᵥ (P *ᵥ x) = star y ⬝ᵥ y := by
    have h := star_mulVec_dotProduct_eq hS_herm (B := 1) x
    simpa only [Matrix.one_mulVec, Matrix.mul_one, hSS] using h.symm
  have h2 : star x ⬝ᵥ x = star y ⬝ᵥ (P⁻¹ *ᵥ y) := by
    have h := star_mulVec_dotProduct_eq hSi_herm (B := 1) y
    simpa only [hy_inv, Matrix.one_mulVec, Matrix.mul_one, hSiSi] using h
  rw [h1, h2]
  exact matrix_rayleigh_le_norm P⁻¹ y

/-- **Positive-Definite Line-Segment `L2Operator` Bounds**: along `Pt = (1 - t) • U + t • P`
(`t ∈ (0, 1)`), controls `‖Pt‖`, `‖Pt⁻¹‖`, `‖Pt^{-1/2} P Pt^{-1/2}‖`, `‖Pt^{-1/2} U Pt^{-1/2}‖`,
and `‖Pt^{-1/2} P^{1/2}‖²` (`\label{prop:br-btd-line}`). -/
private theorem posDef_lineMap_bounds {U P : Matrix (Fin N) (Fin N) 𝕜}
    (hU : U.PosDef) (hP : P.PosDef) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    let Pt : Matrix (Fin N) (Fin N) 𝕜 := (1 - t) • U + t • P
    Pt.PosDef ∧
      ‖Pt‖ ≤ ‖U‖ + ‖P‖ ∧
      ‖Pt⁻¹‖ ≤ max ‖U⁻¹‖ ‖P⁻¹‖ ∧
      ‖Pt ^ (-(1 / 2 : ℝ)) * P * Pt ^ (-(1 / 2 : ℝ))‖ ≤ min (1 / t) (‖U⁻¹‖ * ‖P‖ / (1 - t)) ∧
      ‖Pt ^ (-(1 / 2 : ℝ)) * U * Pt ^ (-(1 / 2 : ℝ))‖ ≤ min (1 / (1 - t)) (‖P⁻¹‖ * ‖U‖ / t) ∧
      ‖Pt ^ (-(1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ)‖ ^ 2 ≤ 1 / t := by
  intro Pt
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  have hPt : Pt.PosDef := (hU.smul ht1).add (hP.smul ht0)
  have hnorm_Pt : ‖Pt‖ ≤ ‖U‖ + ‖P‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg ht1.le]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    · rw [norm_smul, Real.norm_of_nonneg ht0.le]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
  have hray_Pt : ∀ x : Fin N → 𝕜, RCLike.re (star x ⬝ᵥ (Pt *ᵥ x)) =
      (1 - t) * RCLike.re (star x ⬝ᵥ (U *ᵥ x)) + t * RCLike.re (star x ⬝ᵥ (P *ᵥ x)) := fun x ↦ by
    simp only [Pt, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      map_add, RCLike.smul_re]
  let S := Pt ^ (-(1 / 2 : ℝ))
  have hS_herm : S.IsHermitian := (posDef_rpow hPt (-(1 / 2))).isHermitian
  have hSS : S * S = Pt⁻¹ := by
    dsimp only [S]
    rw [← posDef_rpow_add hPt, show -(1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num,
      posDef_rpow_neg_one hPt]
  have hSPtS : S * Pt * S = 1 := by
    calc S * Pt * S
        = Pt ^ (-(1 / 2 : ℝ)) * Pt ^ (1 : ℝ) * Pt ^ (-(1 / 2 : ℝ)) := by
          dsimp only [S]; rw [posDef_rpow_one hPt]
      _ = 1 := by
          rw [← posDef_rpow_add hPt, ← posDef_rpow_add hPt,
            show -(1 / 2 : ℝ) + 1 + -(1 / 2) = 0 by norm_num, posDef_rpow_zero hPt]
  have hPt_change : ∀ (B : Matrix (Fin N) (Fin N) 𝕜) (y : Fin N → 𝕜),
      RCLike.re (star y ⬝ᵥ ((S * B * S) *ᵥ y)) = RCLike.re (star (S *ᵥ y) ⬝ᵥ (B *ᵥ (S *ᵥ y))) :=
    fun B y ↦ congrArg RCLike.re (star_mulVec_dotProduct_eq hS_herm y).symm
  have hPt_id : ∀ y : Fin N → 𝕜,
      RCLike.re (star (S *ᵥ y) ⬝ᵥ (Pt *ᵥ (S *ᵥ y))) = RCLike.re (star y ⬝ᵥ y) := fun y ↦ by
    have h := hPt_change Pt y
    simpa only [hSPtS, Matrix.one_mulVec] using h.symm
  have hnorm_inv : ‖Pt⁻¹‖ ≤ max ‖U⁻¹‖ ‖P⁻¹‖ := by
    refine posDef_l2_opNorm_le_of_rayleigh hPt.inv (le_trans (norm_nonneg _) (le_max_left _ _))
      fun y ↦ ?_
    let x := S *ᵥ y
    have hL : RCLike.re (star y ⬝ᵥ (Pt⁻¹ *ᵥ y)) = RCLike.re (star x ⬝ᵥ x) := by
      have h := hPt_change 1 y
      simpa only [Matrix.mul_one, hSS, Matrix.one_mulVec, x] using h
    have hU_nn := posDef_rayleigh_nonneg hU x
    have hP_nn := posDef_rayleigh_nonneg hP x
    have hU_lo := posDef_inv_rayleigh_lower hU x
    have hP_lo := posDef_inv_rayleigh_lower hP x
    have hM1 : ‖U⁻¹‖ ≤ max ‖U⁻¹‖ ‖P⁻¹‖ := le_max_left _ _
    have hM2 : ‖P⁻¹‖ ≤ max ‖U⁻¹‖ ‖P⁻¹‖ := le_max_right _ _
    rw [hL, ← hPt_id y, hray_Pt x]
    have h1 : (1 - t) * RCLike.re (star x ⬝ᵥ x) ≤
        (1 - t) * (max ‖U⁻¹‖ ‖P⁻¹‖ * RCLike.re (star x ⬝ᵥ (U *ᵥ x))) :=
      mul_le_mul_of_nonneg_left
        (hU_lo.trans (mul_le_mul_of_nonneg_right hM1 hU_nn)) ht1.le
    have h2 : t * RCLike.re (star x ⬝ᵥ x) ≤
        t * (max ‖U⁻¹‖ ‖P⁻¹‖ * RCLike.re (star x ⬝ᵥ (P *ᵥ x))) :=
      mul_le_mul_of_nonneg_left
        (hP_lo.trans (mul_le_mul_of_nonneg_right hM2 hP_nn)) ht0.le
    linarith
  have hQ_pos : ∀ {A : Matrix (Fin N) (Fin N) 𝕜}, A.PosDef → (S * A * S).PosDef := fun hA ↦ by
    have hS_unit : IsUnit S := (posDef_rpow hPt (-(1 / 2))).isUnit
    have h := hA.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr hS_unit)
    rwa [hS_herm.eq] at h
  have hP_conj : ‖S * P * S‖ ≤ min (1 / t) (‖U⁻¹‖ * ‖P‖ / (1 - t)) := by
    refine le_min ?_ ?_
    · refine posDef_l2_opNorm_le_of_rayleigh (hQ_pos hP) (by positivity) fun y ↦ ?_
      rw [hPt_change P y, ← hPt_id y, hray_Pt (S *ᵥ y)]
      have hU_nn := posDef_rayleigh_nonneg hU (S *ᵥ y)
      have h1 : t * RCLike.re (star (S *ᵥ y) ⬝ᵥ (P *ᵥ (S *ᵥ y))) ≤
          (1 - t) * RCLike.re (star (S *ᵥ y) ⬝ᵥ (U *ᵥ (S *ᵥ y))) +
            t * RCLike.re (star (S *ᵥ y) ⬝ᵥ (P *ᵥ (S *ᵥ y))) := by
        have : 0 ≤ (1 - t) * RCLike.re (star (S *ᵥ y) ⬝ᵥ (U *ᵥ (S *ᵥ y))) :=
          mul_nonneg ht1.le hU_nn
        linarith
      rw [one_div, le_inv_mul_iff₀ ht0]; exact h1
    · refine posDef_l2_opNorm_le_of_rayleigh (hQ_pos hP) (by positivity) fun y ↦ ?_
      rw [hPt_change P y, ← hPt_id y, hray_Pt (S *ᵥ y)]
      let x := S *ᵥ y
      have hP_nn := posDef_rayleigh_nonneg hP x
      have h1 : RCLike.re (star x ⬝ᵥ (P *ᵥ x)) ≤
          ‖U⁻¹‖ * ‖P‖ * RCLike.re (star x ⬝ᵥ (U *ᵥ x)) := by
        calc RCLike.re (star x ⬝ᵥ (P *ᵥ x))
            ≤ ‖P‖ * RCLike.re (star x ⬝ᵥ x) := matrix_rayleigh_le_norm P x
          _ ≤ ‖P‖ * (‖U⁻¹‖ * RCLike.re (star x ⬝ᵥ (U *ᵥ x))) :=
              mul_le_mul_of_nonneg_left (posDef_inv_rayleigh_lower hU x) (norm_nonneg _)
          _ = ‖U⁻¹‖ * ‖P‖ * RCLike.re (star x ⬝ᵥ (U *ᵥ x)) := by ring
      have h2 : (1 - t) * RCLike.re (star x ⬝ᵥ (P *ᵥ x)) ≤
          ‖U⁻¹‖ * ‖P‖ * ((1 - t) * RCLike.re (star x ⬝ᵥ (U *ᵥ x)) +
            t * RCLike.re (star x ⬝ᵥ (P *ᵥ x))) := by
        have htP : 0 ≤ ‖U⁻¹‖ * ‖P‖ * (t * RCLike.re (star x ⬝ᵥ (P *ᵥ x))) := by positivity
        have hmul := mul_le_mul_of_nonneg_left h1 ht1.le
        linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ ht1]; linarith
  have hU_conj : ‖S * U * S‖ ≤ min (1 / (1 - t)) (‖P⁻¹‖ * ‖U‖ / t) := by
    refine le_min ?_ ?_
    · refine posDef_l2_opNorm_le_of_rayleigh (hQ_pos hU) (by positivity) fun y ↦ ?_
      rw [hPt_change U y, ← hPt_id y, hray_Pt (S *ᵥ y)]
      have hP_nn := posDef_rayleigh_nonneg hP (S *ᵥ y)
      have h1 : (1 - t) * RCLike.re (star (S *ᵥ y) ⬝ᵥ (U *ᵥ (S *ᵥ y))) ≤
          (1 - t) * RCLike.re (star (S *ᵥ y) ⬝ᵥ (U *ᵥ (S *ᵥ y))) +
            t * RCLike.re (star (S *ᵥ y) ⬝ᵥ (P *ᵥ (S *ᵥ y))) := by
        have : 0 ≤ t * RCLike.re (star (S *ᵥ y) ⬝ᵥ (P *ᵥ (S *ᵥ y))) :=
          mul_nonneg ht0.le hP_nn
        linarith
      rw [one_div, le_inv_mul_iff₀ ht1]; exact h1
    · refine posDef_l2_opNorm_le_of_rayleigh (hQ_pos hU) (by positivity) fun y ↦ ?_
      rw [hPt_change U y, ← hPt_id y, hray_Pt (S *ᵥ y)]
      let x := S *ᵥ y
      have hU_nn := posDef_rayleigh_nonneg hU x
      have h1 : RCLike.re (star x ⬝ᵥ (U *ᵥ x)) ≤
          ‖P⁻¹‖ * ‖U‖ * RCLike.re (star x ⬝ᵥ (P *ᵥ x)) := by
        calc RCLike.re (star x ⬝ᵥ (U *ᵥ x))
            ≤ ‖U‖ * RCLike.re (star x ⬝ᵥ x) := matrix_rayleigh_le_norm U x
          _ ≤ ‖U‖ * (‖P⁻¹‖ * RCLike.re (star x ⬝ᵥ (P *ᵥ x))) :=
              mul_le_mul_of_nonneg_left (posDef_inv_rayleigh_lower hP x) (norm_nonneg _)
          _ = ‖P⁻¹‖ * ‖U‖ * RCLike.re (star x ⬝ᵥ (P *ᵥ x)) := by ring
      have h2 : t * RCLike.re (star x ⬝ᵥ (U *ᵥ x)) ≤
          ‖P⁻¹‖ * ‖U‖ * ((1 - t) * RCLike.re (star x ⬝ᵥ (U *ᵥ x)) +
            t * RCLike.re (star x ⬝ᵥ (P *ᵥ x))) := by
        have htU : 0 ≤ ‖P⁻¹‖ * ‖U‖ * ((1 - t) * RCLike.re (star x ⬝ᵥ (U *ᵥ x))) := by positivity
        have hmul := mul_le_mul_of_nonneg_left h1 ht0.le
        linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ ht0]; linarith
  have hsqrt_le : ‖S * P ^ (1 / 2 : ℝ)‖ ^ 2 ≤ 1 / t := by
    let A := P ^ (1 / 2 : ℝ) * S
    have hAh : Aᴴ = S * P ^ (1 / 2 : ℝ) := by
      dsimp only [A]
      rw [Matrix.conjTranspose_mul, hS_herm.eq, (posDef_rpow hP (1 / 2)).isHermitian.eq]
    have hPsq : P ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) = P := by
      rw [← posDef_rpow_add hP, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, posDef_rpow_one hP]
    have hAA : Aᴴ * A = S * P * S := by
      rw [hAh]; dsimp only [A]
      calc S * P ^ (1 / 2 : ℝ) * (P ^ (1 / 2 : ℝ) * S)
          = S * (P ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ)) * S := by simp only [Matrix.mul_assoc]
        _ = S * P * S := by rw [hPsq]
    have hsq : ‖S * P ^ (1 / 2 : ℝ)‖ ^ 2 = ‖S * P * S‖ := by
      rw [← hAh, Matrix.l2_opNorm_conjTranspose, sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hAA]
    rw [hsq]
    exact hP_conj.trans (min_le_left _ _)
  exact ⟨hPt, hnorm_Pt, hnorm_inv, hP_conj, hU_conj, hsqrt_le⟩


/-- Elementary polynomial domination `(1 + Real.log u) ^ k ≤ 2 ^ k * (1 + k!) * u` for `u ≥ 1`
(`\label{lem:br-cpg-logint}`). -/
private theorem one_add_log_pow_le {u : ℝ} (hu : 1 ≤ u) (k : ℕ) :
    (1 + Real.log u) ^ k ≤ (2 : ℝ) ^ k * (1 + (k.factorial : ℝ)) * u := by
  have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg hu
  have hpow : (Real.log u) ^ k ≤ (k.factorial : ℝ) * u := by
    have h := Real.pow_div_factorial_le_exp (Real.log u) hlog_nn k
    rw [Real.exp_log (lt_of_lt_of_le zero_lt_one hu)] at h
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    rwa [div_le_iff₀ hfac, mul_comm] at h
  have hle_max : 1 + Real.log u ≤ 2 * max 1 (Real.log u) := by
    have h1 : (1 : ℝ) ≤ max 1 (Real.log u) := le_max_left _ _
    have h2 : Real.log u ≤ max 1 (Real.log u) := le_max_right _ _
    linarith
  have hmax : (1 + Real.log u) ^ k ≤ (2 * max 1 (Real.log u)) ^ k :=
    pow_le_pow_left₀ (by linarith) hle_max k
  have hmax_pow : (max 1 (Real.log u)) ^ k ≤ 1 + (Real.log u) ^ k := by
    rcases le_total 1 (Real.log u) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h, one_pow]; linarith [pow_nonneg hlog_nn k]
  calc (1 + Real.log u) ^ k
      ≤ (2 * max 1 (Real.log u)) ^ k := hmax
    _ = (2 : ℝ) ^ k * (max 1 (Real.log u)) ^ k := mul_pow _ _ _
    _ ≤ (2 : ℝ) ^ k * (1 + (Real.log u) ^ k) :=
        mul_le_mul_of_nonneg_left hmax_pow (by positivity)
    _ ≤ (2 : ℝ) ^ k * (1 + (k.factorial : ℝ) * u) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hpow) (by positivity)
    _ ≤ (2 : ℝ) ^ k * ((1 + (k.factorial : ℝ)) * u) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = (2 : ℝ) ^ k * (1 + (k.factorial : ℝ)) * u := by ring

end SpectralLineBounds

/-! ### 2. Cartan Gauge, Frame Norm, and Poincaré Homotopy Growth Preservation -/

section CartanGaugePoincare

variable {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}

/-- Archimedean positive-definite size `∑_w (‖P_w‖ + ‖P_w⁻¹‖)` (`\label{def:br-cpg-gauge}`). -/
@[expose]
def archPosSize (P : ArchPosCone F₀ N) : ℝ :=
  (∑ w : RealPlace F₀, (‖(P.1.1 w).1‖ + ‖(P.1.1 w).1⁻¹‖)) +
  (∑ w : ComplexPlace F₀, (‖(P.1.2 w).1‖ + ‖(P.1.2 w).1⁻¹‖))

theorem archPosSize_nonneg (P : ArchPosCone F₀ N) : 0 ≤ archPosSize P :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Logarithmic Cartan gauge `1 + log(1 + archPosSize P) ≥ 1` on `ArchPosCone F₀ N`
(`\label{def:br-cpg-gauge}`). -/
@[expose]
def cartanGauge (P : ArchPosCone F₀ N) : ℝ :=
  1 + Real.log (1 + archPosSize P)

theorem one_le_cartanGauge (P : ArchPosCone F₀ N) : 1 ≤ cartanGauge P := by
  unfold cartanGauge
  linarith [Real.log_nonneg (le_add_of_nonneg_right (archPosSize_nonneg P))]

/-- Positive-definite square-root conjugation operator `V ↦ P^{1/2} V P^{1/2}` on
`ArchHermSpace F₀ N` (`\label{def:br-cpg-gauge}`). -/
@[expose]
def posSqrtConjCLM (P : ArchPosCone F₀ N) :
    ArchHermSpace F₀ N →L[ℝ] ArchHermSpace F₀ N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun V ↦
        (fun w ↦ ⟨(P.1.1 w).1 ^ (1 / 2 : ℝ) * (V.1 w).1 * (P.1.1 w).1 ^ (1 / 2 : ℝ), by
            have hA : ((P.1.1 w).1 ^ (1 / 2 : ℝ))ᴴ = (P.1.1 w).1 ^ (1 / 2 : ℝ) :=
              (posDef_rpow (P.2.1 w) (1 / 2)).1
            have h := isSelfAdjoint_conj ((P.1.1 w).1 ^ (1 / 2 : ℝ)) (V.1 w).2
            rwa [hA] at h⟩,
         fun w ↦ ⟨(P.1.2 w).1 ^ (1 / 2 : ℝ) * (V.2 w).1 * (P.1.2 w).1 ^ (1 / 2 : ℝ), by
            have hA : ((P.1.2 w).1 ^ (1 / 2 : ℝ))ᴴ = (P.1.2 w).1 ^ (1 / 2 : ℝ) :=
              (posDef_rpow (P.2.2 w) (1 / 2)).1
            have h := isSelfAdjoint_conj ((P.1.2 w).1 ^ (1 / 2 : ℝ)) (V.2 w).2
            rwa [hA] at h⟩)
      map_add' := fun V₁ V₂ ↦ Prod.ext
        (funext fun w ↦ Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul]))
        (funext fun w ↦ Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul]))
      map_smul' := fun c V ↦ Prod.ext
        (funext fun w ↦ Subtype.ext (by simp))
        (funext fun w ↦ Subtype.ext (by simp)) }

/-- Inverse square-root conjugation operator `V ↦ P^{-1/2} V P^{-1/2}` on `ArchHermSpace F₀ N`
(`\label{def:br-cpg-gauge}`). -/
@[expose]
def posInvSqrtConjCLM (P : ArchPosCone F₀ N) :
    ArchHermSpace F₀ N →L[ℝ] ArchHermSpace F₀ N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun V ↦
        (fun w ↦ ⟨(P.1.1 w).1 ^ (-(1 / 2 : ℝ)) * (V.1 w).1 * (P.1.1 w).1 ^ (-(1 / 2 : ℝ)),
            isSelfAdjoint_rpow_conj (((mem_archPosConeOpens P.1).mp P.2).1 w) (V.1 w).2⟩,
         fun w ↦ ⟨(P.1.2 w).1 ^ (-(1 / 2 : ℝ)) * (V.2 w).1 * (P.1.2 w).1 ^ (-(1 / 2 : ℝ)),
            isSelfAdjoint_rpow_conj (((mem_archPosConeOpens P.1).mp P.2).2 w) (V.2 w).2⟩)
      map_add' := fun V₁ V₂ ↦ Prod.ext
        (funext fun w ↦ Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul]))
        (funext fun w ↦ Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul]))
      map_smul' := fun c V ↦ Prod.ext
        (funext fun w ↦ Subtype.ext (by simp))
        (funext fun w ↦ Subtype.ext (by simp)) }

/-- Cancellation law `posSqrtConjCLM P (posInvSqrtConjCLM P V) = V`
(`\label{def:br-cpg-gauge}`). -/
@[simp]
theorem posSqrtConjCLM_comp_inv (P : ArchPosCone F₀ N) (V : ArchHermSpace F₀ N) :
    posSqrtConjCLM P (posInvSqrtConjCLM P V) = V := by
  refine Prod.ext (funext fun w ↦ Subtype.ext ?_) (funext fun w ↦ Subtype.ext ?_)
  · have h1 : (P.1.1 w).1 ^ (1 / 2 : ℝ) * (P.1.1 w).1 ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← posDef_rpow_add (P.2.1 w), show (1 / 2 : ℝ) + -(1 / 2) = 0 by norm_num,
        posDef_rpow_zero (P.2.1 w)]
    have h2 : (P.1.1 w).1 ^ (-(1 / 2 : ℝ)) * (P.1.1 w).1 ^ (1 / 2 : ℝ) = 1 := by
      rw [← posDef_rpow_add (P.2.1 w), show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num,
        posDef_rpow_zero (P.2.1 w)]
    change (P.1.1 w).1 ^ (1 / 2 : ℝ) *
        ((P.1.1 w).1 ^ (-(1 / 2 : ℝ)) * (V.1 w).1 * (P.1.1 w).1 ^ (-(1 / 2 : ℝ))) *
        (P.1.1 w).1 ^ (1 / 2 : ℝ) = (V.1 w).1
    calc _ = ((P.1.1 w).1 ^ (1 / 2 : ℝ) * (P.1.1 w).1 ^ (-(1 / 2 : ℝ))) * (V.1 w).1 *
            ((P.1.1 w).1 ^ (-(1 / 2 : ℝ)) * (P.1.1 w).1 ^ (1 / 2 : ℝ)) := by
            simp only [Matrix.mul_assoc]
      _ = (V.1 w).1 := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
  · have h1 : (P.1.2 w).1 ^ (1 / 2 : ℝ) * (P.1.2 w).1 ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← posDef_rpow_add (P.2.2 w), show (1 / 2 : ℝ) + -(1 / 2) = 0 by norm_num,
        posDef_rpow_zero (P.2.2 w)]
    have h2 : (P.1.2 w).1 ^ (-(1 / 2 : ℝ)) * (P.1.2 w).1 ^ (1 / 2 : ℝ) = 1 := by
      rw [← posDef_rpow_add (P.2.2 w), show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num,
        posDef_rpow_zero (P.2.2 w)]
    change (P.1.2 w).1 ^ (1 / 2 : ℝ) *
        ((P.1.2 w).1 ^ (-(1 / 2 : ℝ)) * (V.2 w).1 * (P.1.2 w).1 ^ (-(1 / 2 : ℝ))) *
        (P.1.2 w).1 ^ (1 / 2 : ℝ) = (V.2 w).1
    calc _ = ((P.1.2 w).1 ^ (1 / 2 : ℝ) * (P.1.2 w).1 ^ (-(1 / 2 : ℝ))) * (V.2 w).1 *
            ((P.1.2 w).1 ^ (-(1 / 2 : ℝ)) * (P.1.2 w).1 ^ (1 / 2 : ℝ)) := by
            simp only [Matrix.mul_assoc]
      _ = (V.2 w).1 := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]

/-- Pointwise Cartan-frame operator norm of an ambient `m`-form on `ArchPosCone F₀ N`
(`\label{def:br-cpg-gauge}`). -/
@[expose]
def cartanFormNorm {m : ℕ}
    (η : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin m]→L[ℝ] ℝ)
    (P : ArchPosCone F₀ N) : ℝ :=
  ‖(η P.1).compContinuousLinearMap (posSqrtConjCLM P)‖

/-- Ambient representative of `invSmoothForm φ` on `ArchHermSpace F₀ N`
(`\label{def:br-cpg-gauge}`). -/
def invSmoothFormAmb {q : ℕ} (φ : InvCartanForm F₀ N q) (P : ArchHermSpace F₀ N) :
    ArchHermSpace F₀ N [⋀^Fin q]→L[ℝ] ℝ :=
  (AlternatingMap.toContinuousAlternatingMap φ.1).compContinuousLinearMap (cartanFrameAmbient P)

theorem invSmoothFormAmb_eq {q : ℕ} (φ : InvCartanForm F₀ N q) (P : ArchPosCone F₀ N) :
    (invSmoothForm φ).1 P = invSmoothFormAmb φ P.1 := by rfl

theorem contDiffOn_invSmoothFormAmb {q : ℕ} (φ : InvCartanForm F₀ N q) :
    ContDiffOn ℝ 1 (invSmoothFormAmb φ) (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) :=
  (contDiffOn_compCLM_fixed contDiffOn_cartanFrameAmbient
    (AlternatingMap.toContinuousAlternatingMap φ.1)).of_le (by simp)

theorem extDeriv_invSmoothFormAmb_eq_zero {q : ℕ} (φ : InvCartanForm F₀ N q)
    {x : ArchHermSpace F₀ N} (hx : x ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N))) :
    extDeriv (invSmoothFormAmb φ) x = 0 := by
  have h0 : mextDeriv (invSmoothForm φ).1 ⟨x, hx⟩ = 0 := by
    have h := congrArg Subtype.val (mextDerivₗ_invSmoothForm_eq_zero φ)
    rw [mextDerivₗ_apply] at h
    exact congrFun h ⟨x, hx⟩
  have h1 := mextDeriv_opens_eq_extDeriv (ω := (invSmoothForm φ).1) (ω₀ := invSmoothFormAmb φ)
    (fun P ↦ invSmoothFormAmb_eq φ P) ⟨x, hx⟩
  exact h1.symm.trans h0

/-- Uniform boundedness of `cartanFormNorm (invSmoothFormAmb φ)` on all of `ArchPosCone F₀ N`
(`\label{prop:br-cpg-invbound}`). -/
theorem cartanFormNorm_invSmoothForm_le {q : ℕ} (φ : InvCartanForm F₀ N q) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ P : ArchPosCone F₀ N,
      cartanFormNorm (invSmoothFormAmb φ) P ≤ C₀ * (cartanGauge P) ^ 0 := by
  let ψ : ArchHermSpace F₀ N [⋀^Fin q]→L[ℝ] ℝ :=
    (AlternatingMap.toContinuousAlternatingMap φ.1).compContinuousLinearMap (cartanProj F₀ N)
  refine ⟨‖ψ‖ + 1, by positivity, fun P ↦ ?_⟩
  rw [pow_zero, mul_one]
  have heq : (invSmoothFormAmb φ P.1).compContinuousLinearMap (posSqrtConjCLM P) = ψ := by
    ext v
    simp only [invSmoothFormAmb, ψ, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      AlternatingMap.coe_toContinuousAlternatingMap]
    congr 1; funext i
    simp only [Function.comp_apply]
    rw [cartanFrameAmbient_apply]
    congr 1
    refine Prod.ext (funext fun w ↦ Subtype.ext ?_) (funext fun w ↦ Subtype.ext ?_)
    · have h1 : (P.1.1 w).1 ^ (-(1 / 2 : ℝ)) * (P.1.1 w).1 ^ (1 / 2 : ℝ) = 1 := by
        rw [← posDef_rpow_add (P.2.1 w), show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num,
          posDef_rpow_zero (P.2.1 w)]
      have h2 : (P.1.1 w).1 ^ (1 / 2 : ℝ) * (P.1.1 w).1 ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [← posDef_rpow_add (P.2.1 w), show (1 / 2 : ℝ) + -(1 / 2) = 0 by norm_num,
          posDef_rpow_zero (P.2.1 w)]
      change (P.1.1 w).1 ^ (-(1 / 2 : ℝ)) *
          ((P.1.1 w).1 ^ (1 / 2 : ℝ) * ((v i).1 w).1 * (P.1.1 w).1 ^ (1 / 2 : ℝ)) *
          (P.1.1 w).1 ^ (-(1 / 2 : ℝ)) = ((v i).1 w).1
      calc _ = ((P.1.1 w).1 ^ (-(1 / 2 : ℝ)) * (P.1.1 w).1 ^ (1 / 2 : ℝ)) * ((v i).1 w).1 *
              ((P.1.1 w).1 ^ (1 / 2 : ℝ) * (P.1.1 w).1 ^ (-(1 / 2 : ℝ))) := by
              simp only [Matrix.mul_assoc]
        _ = ((v i).1 w).1 := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    · have h1 : (P.1.2 w).1 ^ (-(1 / 2 : ℝ)) * (P.1.2 w).1 ^ (1 / 2 : ℝ) = 1 := by
        rw [← posDef_rpow_add (P.2.2 w), show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num,
          posDef_rpow_zero (P.2.2 w)]
      have h2 : (P.1.2 w).1 ^ (1 / 2 : ℝ) * (P.1.2 w).1 ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [← posDef_rpow_add (P.2.2 w), show (1 / 2 : ℝ) + -(1 / 2) = 0 by norm_num,
          posDef_rpow_zero (P.2.2 w)]
      change (P.1.2 w).1 ^ (-(1 / 2 : ℝ)) *
          ((P.1.2 w).1 ^ (1 / 2 : ℝ) * ((v i).2 w).1 * (P.1.2 w).1 ^ (1 / 2 : ℝ)) *
          (P.1.2 w).1 ^ (-(1 / 2 : ℝ)) = ((v i).2 w).1
      calc _ = ((P.1.2 w).1 ^ (-(1 / 2 : ℝ)) * (P.1.2 w).1 ^ (1 / 2 : ℝ)) * ((v i).2 w).1 *
              ((P.1.2 w).1 ^ (1 / 2 : ℝ) * (P.1.2 w).1 ^ (-(1 / 2 : ℝ))) := by
              simp only [Matrix.mul_assoc]
        _ = ((v i).2 w).1 := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
  unfold cartanFormNorm; rw [heq]; linarith

/-- **Poincaré Homotopy Logarithmic Cartan Growth**: if `η` is continuous on `ArchPosCone F₀ N`
with `cartanFormNorm η P ≤ C * (cartanGauge P) ^ k`, then `poincareHomotopy u₀.1 η` has
`cartanFormNorm ≤ C' * (cartanGauge P) ^ (k + 1)` globally on `ArchPosCone F₀ N`
(`\label{thm:br-cpg-poincare-growth}`). -/
theorem cartanFormNorm_poincareHomotopy_le {m k : ℕ} (u₀ : ArchPosCone F₀ N)
    {η : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (m + 1)]→L[ℝ] ℝ}
    (hη_cont : ContinuousOn η (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)))
    {C : ℝ} (hC : 0 ≤ C)
    (hη_le : ∀ P : ArchPosCone F₀ N, cartanFormNorm η P ≤ C * (cartanGauge P) ^ k) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ P : ArchPosCone F₀ N,
      cartanFormNorm (poincareHomotopy u₀.1 η) P ≤ C' * (cartanGauge P) ^ (k + 1) := by
  let S₀ : ℝ := 1 + archPosSize u₀
  have hS₀_ge1 : 1 ≤ S₀ := le_add_of_nonneg_right (archPosSize_nonneg u₀)
  let K₀ : ℝ := 2 + Real.log (2 * S₀)
  have hK₀_ge1 : 1 ≤ K₀ := by
    have : 0 ≤ Real.log (2 * S₀) := Real.log_nonneg (by linarith)
    linarith
  let C' : ℝ := C * K₀ ^ k * (4 + 2 * Real.log (2 * (1 + S₀))) + 1
  have hC'_pos : 0 < C' := by
    have hlog : 0 ≤ Real.log (2 * (1 + S₀)) := Real.log_nonneg (by linarith)
    have h1 : 0 ≤ C * K₀ ^ k * (4 + 2 * Real.log (2 * (1 + S₀))) := by positivity
    linarith
  refine ⟨C', hC'_pos, fun P ↦ ?_⟩
  unfold cartanFormNorm
  have hseg_sub : segment ℝ u₀.1 P.1 ⊆ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) :=
    (convex_archPosConeOpens F₀ N).segment_subset u₀.2 P.2
  have hcont_seg : ContinuousOn η (segment ℝ u₀.1 P.1) := hη_cont.mono hseg_sub
  have hcont_raw : ContinuousOn
      (fun t : ℝ ↦ t ^ m • (η (lineMap u₀.1 P.1 t)).curryLeft (P.1 - u₀.1)) (uIcc 0 1) := by
    have hmaps : MapsTo (lineMap u₀.1 P.1) (uIcc (0 : ℝ) 1) (segment ℝ u₀.1 P.1) := fun _ ht ↦
      lineMap_mem_segment ℝ u₀.1 P.1 (by rwa [uIcc_of_le zero_le_one] at ht)
    exact (continuousOn_pow m).smul (((ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ)
      (E := ArchHermSpace F₀ N) (F := ℝ) (n := m)).toContinuousLinearMap.flip
        (P.1 - u₀.1)).continuous.comp_continuousOn
        (hcont_seg.comp lineMap_continuous.continuousOn hmaps))
  have hint_raw : IntervalIntegrable
      (fun t : ℝ ↦ t ^ m • (η (lineMap u₀.1 P.1 t)).curryLeft (P.1 - u₀.1)) volume 0 1 :=
    hcont_raw.intervalIntegrable
  let compCLM : (ArchHermSpace F₀ N [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ]
      (ArchHermSpace F₀ N [⋀^Fin m]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (F := ℝ) (posSqrtConjCLM P)
  have hcomm : (poincareHomotopy u₀.1 η P.1).compContinuousLinearMap (posSqrtConjCLM P) =
      ∫ t in (0 : ℝ)..1,
        (t ^ m • (η (lineMap u₀.1 P.1 t)).curryLeft (P.1 - u₀.1)).compContinuousLinearMap
          (posSqrtConjCLM P) := by
    rw [poincareHomotopy_apply, ← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,
      ← ContinuousLinearMap.intervalIntegral_comp_comm compCLM hint_raw]
    rfl
  rw [hcomm]
  let gNorm : ℝ → ℝ := fun t ↦
    ‖(t ^ m • (η (lineMap u₀.1 P.1 t)).curryLeft (P.1 - u₀.1)).compContinuousLinearMap
      (posSqrtConjCLM P)‖
  have hgNorm_int : IntervalIntegrable gNorm volume 0 1 :=
    ((compCLM.continuous.comp_continuousOn hcont_raw).intervalIntegrable).norm
  have hnorm_le_int : ‖∫ t in (0 : ℝ)..1,
      (t ^ m • (η (lineMap u₀.1 P.1 t)).curryLeft (P.1 - u₀.1)).compContinuousLinearMap
        (posSqrtConjCLM P)‖ ≤ ∫ t in (0 : ℝ)..1, gNorm t :=
    intervalIntegral.norm_integral_le_integral_norm zero_le_one
  let A : ℝ := 1 + S₀ * (1 + archPosSize P)
  have hA_ge1 : 1 ≤ A := by
    have : 0 ≤ S₀ * (1 + archPosSize P) :=
      mul_nonneg (by linarith) (by linarith [archPosSize_nonneg P])
    linarith
  have hgauge_step : ∀ (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1),
      gNorm t ≤ C * (K₀ * cartanGauge P) ^ k *
        (min (1 / t) (A / (1 - t)) + min (1 / (1 - t)) (A / t)) := fun t ht ↦ by
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have hPt_mem : lineMap u₀.1 P.1 t ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) :=
      hseg_sub (lineMap_mem_segment ℝ u₀.1 P.1 (Ioo_subset_Icc_self ht))
    let Pt : ArchPosCone F₀ N := ⟨lineMap u₀.1 P.1 t, hPt_mem⟩
    have hPtR : ∀ w : RealPlace F₀,
        (Pt.1.1 w).1 = (1 - t) • (u₀.1.1 w).1 + t • (P.1.1 w).1 := fun w ↦ by
      simp [Pt, lineMap_apply_module]
    have hPtC : ∀ w : ComplexPlace F₀,
        (Pt.1.2 w).1 = (1 - t) • (u₀.1.2 w).1 + t • (P.1.2 w).1 := fun w ↦ by
      simp [Pt, lineMap_apply_module]
    have hPt_size : archPosSize Pt ≤ archPosSize u₀ + archPosSize P := by
      unfold archPosSize
      have hR : ∑ w : RealPlace F₀, (‖(Pt.1.1 w).1‖ + ‖(Pt.1.1 w).1⁻¹‖) ≤
          (∑ w : RealPlace F₀, (‖(u₀.1.1 w).1‖ + ‖(u₀.1.1 w).1⁻¹‖)) +
          (∑ w : RealPlace F₀, (‖(P.1.1 w).1‖ + ‖(P.1.1 w).1⁻¹‖)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun w _ ↦ ?_
        have hb := posDef_lineMap_bounds (u₀.2.1 w) (P.2.1 w) ht
        rw [hPtR w]
        have hmax : max ‖(u₀.1.1 w).1⁻¹‖ ‖(P.1.1 w).1⁻¹‖ ≤ ‖(u₀.1.1 w).1⁻¹‖ + ‖(P.1.1 w).1⁻¹‖ :=
          max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
        linarith [hb.2.1, hb.2.2.1]
      have hC : ∑ w : ComplexPlace F₀, (‖(Pt.1.2 w).1‖ + ‖(Pt.1.2 w).1⁻¹‖) ≤
          (∑ w : ComplexPlace F₀, (‖(u₀.1.2 w).1‖ + ‖(u₀.1.2 w).1⁻¹‖)) +
          (∑ w : ComplexPlace F₀, (‖(P.1.2 w).1‖ + ‖(P.1.2 w).1⁻¹‖)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun w _ ↦ ?_
        have hb := posDef_lineMap_bounds (u₀.2.2 w) (P.2.2 w) ht
        rw [hPtC w]
        have hmax : max ‖(u₀.1.2 w).1⁻¹‖ ‖(P.1.2 w).1⁻¹‖ ≤ ‖(u₀.1.2 w).1⁻¹‖ + ‖(P.1.2 w).1⁻¹‖ :=
          max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
        linarith [hb.2.1, hb.2.2.1]
      linarith
    have hgauge_Pt : cartanGauge Pt ≤ K₀ * cartanGauge P := by
      unfold cartanGauge
      have h1 : 1 + archPosSize Pt ≤ (2 * S₀) * (1 + archPosSize P) := by
        have hP_nn := archPosSize_nonneg P
        dsimp only [S₀]; nlinarith
      have hlog : Real.log (1 + archPosSize Pt) ≤
          Real.log (2 * S₀) + Real.log (1 + archPosSize P) := by
        calc Real.log (1 + archPosSize Pt)
            ≤ Real.log ((2 * S₀) * (1 + archPosSize P)) :=
              Real.log_le_log (by linarith [archPosSize_nonneg Pt]) h1
          _ = Real.log (2 * S₀) + Real.log (1 + archPosSize P) :=
              Real.log_mul (by linarith) (by linarith [archPosSize_nonneg P])
      have hP_log : 0 ≤ Real.log (1 + archPosSize P) :=
        Real.log_nonneg (le_add_of_nonneg_right (archPosSize_nonneg P))
      have hS_log : 0 ≤ Real.log (2 * S₀) := Real.log_nonneg (by linarith)
      dsimp only [K₀]; nlinarith
    -- Factor through `posSqrtConjCLM Pt` and `posInvSqrtConjCLM Pt`
    let M : ArchHermSpace F₀ N →L[ℝ] ArchHermSpace F₀ N :=
      (posInvSqrtConjCLM Pt).comp (posSqrtConjCLM P)
    have hM_norm : ‖M‖ ≤ 1 / t := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun V ↦ ?_
      have hR : ‖(M V).1‖ ≤ (1 / t) * ‖V‖ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun w ↦ ?_
        have hb := posDef_lineMap_bounds (u₀.2.1 w) (P.2.1 w) ht
        let B := (Pt.1.1 w).1 ^ (-(1 / 2 : ℝ)) * (P.1.1 w).1 ^ (1 / 2 : ℝ)
        have hBh : Bᴴ = (P.1.1 w).1 ^ (1 / 2 : ℝ) * (Pt.1.1 w).1 ^ (-(1 / 2 : ℝ)) := by
          dsimp only [B]
          rw [Matrix.conjTranspose_mul, (posDef_rpow (P.2.1 w) (1 / 2)).isHermitian.eq,
            (posDef_rpow (Pt.2.1 w) (-(1 / 2))).isHermitian.eq]
        have hBsq : ‖B‖ ^ 2 ≤ 1 / t := by simpa [B, hPtR w] using hb.2.2.2.2.2
        have hMV : ((M V).1 w).1 = B * (V.1 w).1 * Bᴴ := by
          rw [hBh]; dsimp only [B]; simp only [M, ContinuousLinearMap.comp_apply,
            posInvSqrtConjCLM, posSqrtConjCLM, LinearMap.coe_toContinuousLinearMap',
            LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc]
        change ‖((M V).1 w).1‖ ≤ _
        rw [hMV]
        calc ‖B * (V.1 w).1 * Bᴴ‖
            ≤ ‖B * (V.1 w).1‖ * ‖Bᴴ‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ (‖B‖ * ‖(V.1 w).1‖) * ‖B‖ := by
              rw [Matrix.l2_opNorm_conjTranspose]
              exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
          _ = ‖B‖ ^ 2 * ‖(V.1 w).1‖ := by ring
          _ ≤ (1 / t) * ‖V‖ := mul_le_mul hBsq
              ((norm_le_pi_norm V.1 w).trans (norm_fst_le V)) (norm_nonneg _) (by positivity)
      have hC : ‖(M V).2‖ ≤ (1 / t) * ‖V‖ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun w ↦ ?_
        have hb := posDef_lineMap_bounds (u₀.2.2 w) (P.2.2 w) ht
        let B := (Pt.1.2 w).1 ^ (-(1 / 2 : ℝ)) * (P.1.2 w).1 ^ (1 / 2 : ℝ)
        have hBh : Bᴴ = (P.1.2 w).1 ^ (1 / 2 : ℝ) * (Pt.1.2 w).1 ^ (-(1 / 2 : ℝ)) := by
          dsimp only [B]
          rw [Matrix.conjTranspose_mul, (posDef_rpow (P.2.2 w) (1 / 2)).isHermitian.eq,
            (posDef_rpow (Pt.2.2 w) (-(1 / 2))).isHermitian.eq]
        have hBsq : ‖B‖ ^ 2 ≤ 1 / t := by simpa [B, hPtC w] using hb.2.2.2.2.2
        have hMV : ((M V).2 w).1 = B * (V.2 w).1 * Bᴴ := by
          rw [hBh]; dsimp only [B]; simp only [M, ContinuousLinearMap.comp_apply,
            posInvSqrtConjCLM, posSqrtConjCLM, LinearMap.coe_toContinuousLinearMap',
            LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc]
        change ‖((M V).2 w).1‖ ≤ _
        rw [hMV]
        calc ‖B * (V.2 w).1 * Bᴴ‖
            ≤ ‖B * (V.2 w).1‖ * ‖Bᴴ‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ (‖B‖ * ‖(V.2 w).1‖) * ‖B‖ := by
              rw [Matrix.l2_opNorm_conjTranspose]
              exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
          _ = ‖B‖ ^ 2 * ‖(V.2 w).1‖ := by ring
          _ ≤ (1 / t) * ‖V‖ := mul_le_mul hBsq
              ((norm_le_pi_norm V.2 w).trans (norm_snd_le V)) (norm_nonneg _) (by positivity)
      rw [Prod.norm_def]; exact max_le hR hC
    let radV : ArchHermSpace F₀ N := posInvSqrtConjCLM Pt (P.1 - u₀.1)
    have hrad_norm : ‖radV‖ ≤ min (1 / t) (A / (1 - t)) + min (1 / (1 - t)) (A / t) := by
      have hbound_R : ‖radV.1‖ ≤ min (1 / t) (A / (1 - t)) + min (1 / (1 - t)) (A / t) := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun w ↦ ?_
        have hb := posDef_lineMap_bounds (u₀.2.1 w) (P.2.1 w) ht
        have hU_inv_le : ‖(u₀.1.1 w).1⁻¹‖ ≤ S₀ := by
          have h1 := Finset.single_le_sum (f := fun v : RealPlace F₀ ↦
            ‖(u₀.1.1 v).1‖ + ‖(u₀.1.1 v).1⁻¹‖)
            (fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ w)
          have h2 : 0 ≤ ∑ v : ComplexPlace F₀, (‖(u₀.1.2 v).1‖ + ‖(u₀.1.2 v).1⁻¹‖) :=
            Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
          dsimp only [S₀, archPosSize]; linarith [norm_nonneg (u₀.1.1 w).1]
        have hU_le : ‖(u₀.1.1 w).1‖ ≤ S₀ := by
          have h1 := Finset.single_le_sum (f := fun v : RealPlace F₀ ↦
            ‖(u₀.1.1 v).1‖ + ‖(u₀.1.1 v).1⁻¹‖)
            (fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ w)
          have h2 : 0 ≤ ∑ v : ComplexPlace F₀, (‖(u₀.1.2 v).1‖ + ‖(u₀.1.2 v).1⁻¹‖) :=
            Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
          dsimp only [S₀, archPosSize]; linarith [norm_nonneg (u₀.1.1 w).1⁻¹]
        have hP_le : ‖(P.1.1 w).1‖ ≤ 1 + archPosSize P := by
          have h1 := Finset.single_le_sum (f := fun v : RealPlace F₀ ↦
            ‖(P.1.1 v).1‖ + ‖(P.1.1 v).1⁻¹‖)
            (fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ w)
          have h2 : 0 ≤ ∑ v : ComplexPlace F₀, (‖(P.1.2 v).1‖ + ‖(P.1.2 v).1⁻¹‖) :=
            Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
          dsimp only [archPosSize]; linarith [norm_nonneg (P.1.1 w).1⁻¹]
        have hP_inv_le : ‖(P.1.1 w).1⁻¹‖ ≤ 1 + archPosSize P := by
          have h1 := Finset.single_le_sum (f := fun v : RealPlace F₀ ↦
            ‖(P.1.1 v).1‖ + ‖(P.1.1 v).1⁻¹‖)
            (fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ w)
          have h2 : 0 ≤ ∑ v : ComplexPlace F₀, (‖(P.1.2 v).1‖ + ‖(P.1.2 v).1⁻¹‖) :=
            Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
          dsimp only [archPosSize]; linarith [norm_nonneg (P.1.1 w).1]
        have hprod1 : ‖(u₀.1.1 w).1⁻¹‖ * ‖(P.1.1 w).1‖ ≤ A := by
          dsimp only [A]
          have := mul_le_mul hU_inv_le hP_le (norm_nonneg _) (by linarith)
          linarith
        have hprod2 : ‖(P.1.1 w).1⁻¹‖ * ‖(u₀.1.1 w).1‖ ≤ A := by
          dsimp only [A]
          have := mul_le_mul hU_le hP_inv_le (norm_nonneg _) (by linarith)
          linarith
        change ‖(Pt.1.1 w).1 ^ (-(1 / 2 : ℝ)) * ((P.1.1 w).1 - (u₀.1.1 w).1) *
            (Pt.1.1 w).1 ^ (-(1 / 2 : ℝ))‖ ≤ _
        rw [Matrix.mul_sub, Matrix.sub_mul]
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [hPtR w]
          exact hb.2.2.2.1.trans (min_le_min le_rfl (div_le_div_of_nonneg_right hprod1 ht1.le))
        · rw [hPtR w]
          exact hb.2.2.2.2.1.trans (min_le_min le_rfl (div_le_div_of_nonneg_right hprod2 ht0.le))
      have hbound_C : ‖radV.2‖ ≤ min (1 / t) (A / (1 - t)) + min (1 / (1 - t)) (A / t) := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun w ↦ ?_
        have hb := posDef_lineMap_bounds (u₀.2.2 w) (P.2.2 w) ht
        have hU_inv_le : ‖(u₀.1.2 w).1⁻¹‖ ≤ S₀ := by
          have h1 := Finset.single_le_sum (f := fun v : ComplexPlace F₀ ↦
            ‖(u₀.1.2 v).1‖ + ‖(u₀.1.2 v).1⁻¹‖)
            (fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ w)
          have h2 : 0 ≤ ∑ v : RealPlace F₀, (‖(u₀.1.1 v).1‖ + ‖(u₀.1.1 v).1⁻¹‖) :=
            Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
          dsimp only [S₀, archPosSize]; linarith [norm_nonneg (u₀.1.2 w).1]
        have hU_le : ‖(u₀.1.2 w).1‖ ≤ S₀ := by
          have h1 := Finset.single_le_sum (f := fun v : ComplexPlace F₀ ↦
            ‖(u₀.1.2 v).1‖ + ‖(u₀.1.2 v).1⁻¹‖)
            (fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ w)
          have h2 : 0 ≤ ∑ v : RealPlace F₀, (‖(u₀.1.1 v).1‖ + ‖(u₀.1.1 v).1⁻¹‖) :=
            Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
          dsimp only [S₀, archPosSize]; linarith [norm_nonneg (u₀.1.2 w).1⁻¹]
        have hP_le : ‖(P.1.2 w).1‖ ≤ 1 + archPosSize P := by
          have h1 := Finset.single_le_sum (f := fun v : ComplexPlace F₀ ↦
            ‖(P.1.2 v).1‖ + ‖(P.1.2 v).1⁻¹‖)
            (fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ w)
          have h2 : 0 ≤ ∑ v : RealPlace F₀, (‖(P.1.1 v).1‖ + ‖(P.1.1 v).1⁻¹‖) :=
            Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
          dsimp only [archPosSize]; linarith [norm_nonneg (P.1.2 w).1⁻¹]
        have hP_inv_le : ‖(P.1.2 w).1⁻¹‖ ≤ 1 + archPosSize P := by
          have h1 := Finset.single_le_sum (f := fun v : ComplexPlace F₀ ↦
            ‖(P.1.2 v).1‖ + ‖(P.1.2 v).1⁻¹‖)
            (fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ w)
          have h2 : 0 ≤ ∑ v : RealPlace F₀, (‖(P.1.1 v).1‖ + ‖(P.1.1 v).1⁻¹‖) :=
            Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
          dsimp only [archPosSize]; linarith [norm_nonneg (P.1.2 w).1]
        have hprod1 : ‖(u₀.1.2 w).1⁻¹‖ * ‖(P.1.2 w).1‖ ≤ A := by
          dsimp only [A]
          have := mul_le_mul hU_inv_le hP_le (norm_nonneg _) (by linarith)
          linarith
        have hprod2 : ‖(P.1.2 w).1⁻¹‖ * ‖(u₀.1.2 w).1‖ ≤ A := by
          dsimp only [A]
          have := mul_le_mul hU_le hP_inv_le (norm_nonneg _) (by linarith)
          linarith
        change ‖(Pt.1.2 w).1 ^ (-(1 / 2 : ℝ)) * ((P.1.2 w).1 - (u₀.1.2 w).1) *
            (Pt.1.2 w).1 ^ (-(1 / 2 : ℝ))‖ ≤ _
        rw [Matrix.mul_sub, Matrix.sub_mul]
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [hPtC w]
          exact hb.2.2.2.1.trans (min_le_min le_rfl (div_le_div_of_nonneg_right hprod1 ht1.le))
        · rw [hPtC w]
          exact hb.2.2.2.2.1.trans (min_le_min le_rfl (div_le_div_of_nonneg_right hprod2 ht0.le))
      rw [Prod.norm_def]; exact max_le hbound_R hbound_C
    dsimp only [gNorm]
    have hcg_nn : 0 ≤ cartanGauge P := by linarith [one_le_cartanGauge P]
    have hmin_nn : 0 ≤ min (1 / t) (A / (1 - t)) + min (1 / (1 - t)) (A / t) :=
      add_nonneg (le_min (by positivity) (by positivity)) (le_min (by positivity) (by positivity))
    have hbd_nn : 0 ≤ C * (K₀ * cartanGauge P) ^ k *
        (min (1 / t) (A / (1 - t)) + min (1 / (1 - t)) (A / t)) :=
      mul_nonneg (mul_nonneg hC (pow_nonneg (mul_nonneg (by linarith) hcg_nn) k)) hmin_nn
    refine ContinuousAlternatingMap.opNorm_le_bound _ hbd_nn fun v ↦ ?_
    have heval : η Pt.1 (Fin.cons (P.1 - u₀.1) fun i ↦ posSqrtConjCLM P (v i)) =
        ((η Pt.1).compContinuousLinearMap (posSqrtConjCLM Pt))
          (Fin.cons radV (fun i ↦ M (v i))) := by
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      congr 1; funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp only [Function.comp_apply, Fin.cons_zero, radV, posSqrtConjCLM_comp_inv]
      · simp only [Function.comp_apply, Fin.cons_succ, M, ContinuousLinearMap.comp_apply,
          posSqrtConjCLM_comp_inv]
    change ‖t ^ m • η Pt.1 (Fin.cons (P.1 - u₀.1) fun i ↦ posSqrtConjCLM P (v i))‖ ≤ _
    rw [heval, norm_smul, Real.norm_of_nonneg (pow_nonneg ht0.le m)]
    have h1 := ((η Pt.1).compContinuousLinearMap (posSqrtConjCLM Pt)).le_opNorm
      (Fin.cons radV (fun i ↦ M (v i)))
    rw [Fin.prod_univ_succ] at h1
    simp only [Fin.cons_zero, Fin.cons_succ] at h1
    have hprod_M : ∏ i : Fin m, ‖M (v i)‖ ≤ (1 / t) ^ m * ∏ i : Fin m, ‖v i‖ := by
      calc ∏ i : Fin m, ‖M (v i)‖
          ≤ ∏ i : Fin m, ((1 / t) * ‖v i‖) := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
            fun i _ ↦ (M.le_opNorm (v i)).trans (mul_le_mul_of_nonneg_right hM_norm (norm_nonneg _))
        _ = (1 / t) ^ m * ∏ i : Fin m, ‖v i‖ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const]; simp
    have ht_cancel : t ^ m * (1 / t) ^ m = 1 := by
      rw [← mul_pow, mul_one_div_cancel ht0.ne', one_pow]
    have hη_Pt : ‖(η Pt.1).compContinuousLinearMap (posSqrtConjCLM Pt)‖ ≤
        C * (K₀ * cartanGauge P) ^ k :=
      (hη_le Pt).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [one_le_cartanGauge Pt]) hgauge_Pt k) hC)
    calc t ^ m * ‖((η Pt.1).compContinuousLinearMap (posSqrtConjCLM Pt))
            (Fin.cons radV (fun i ↦ M (v i)))‖
        ≤ t ^ m * (‖(η Pt.1).compContinuousLinearMap (posSqrtConjCLM Pt)‖ *
            (‖radV‖ * ∏ i : Fin m, ‖M (v i)‖)) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg ht0.le m)
      _ ≤ t ^ m * ((C * (K₀ * cartanGauge P) ^ k) *
            ((min (1 / t) (A / (1 - t)) + min (1 / (1 - t)) (A / t)) *
              ((1 / t) ^ m * ∏ i : Fin m, ‖v i‖))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hη_Pt
            (mul_le_mul hrad_norm hprod_M (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
              (by positivity))
            (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
            (by positivity)) (pow_nonneg ht0.le m)
      _ = (t ^ m * (1 / t) ^ m) * (C * (K₀ * cartanGauge P) ^ k *
            (min (1 / t) (A / (1 - t)) + min (1 / (1 - t)) (A / t)) * ∏ i : Fin m, ‖v i‖) := by ring
      _ = C * (K₀ * cartanGauge P) ^ k *
            (min (1 / t) (A / (1 - t)) + min (1 / (1 - t)) (A / t)) * ∏ i : Fin m, ‖v i‖ := by
          rw [ht_cancel, one_mul]
  -- Split `gNorm t` into two halves bounded by `min(1/t, A/(1-t))` and `min(1/(1-t), A/t)`
  let D : ℝ := C * (K₀ * cartanGauge P) ^ k
  have hD_nn : 0 ≤ D :=
    mul_nonneg hC (pow_nonneg (mul_nonneg (by linarith) (by linarith [one_le_cartanGauge P])) k)
  have hint_tot : ∫ t in (0 : ℝ)..1, gNorm t ≤ D * (2 + 2 * Real.log (1 + A)) := by
    let a : ℝ := 1 / (1 + A)
    have h1A_pos : 0 < 1 + A := by linarith
    have ha_pos : 0 < a := div_pos one_pos h1A_pos
    have ha_lt : a < 1 := (div_lt_one h1A_pos).mpr (by linarith)
    let h₁ : ℝ → ℝ := fun t ↦ if t ≤ a then 1 + A else t⁻¹
    let h₂ : ℝ → ℝ := fun t ↦ h₁ (1 - t)
    have hh₁_int : IntervalIntegrable h₁ volume 0 1 := by
      have h1 : IntervalIntegrable h₁ volume 0 a :=
        (intervalIntegrable_const (c := 1 + A)).congr fun t ht ↦ by
          rw [Set.uIoc_of_le ha_pos.le] at ht
          simp [h₁, ht.2]
      have h2 : IntervalIntegrable h₁ volume a 1 := by
        have hinv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume a 1 :=
          intervalIntegral.intervalIntegrable_inv (fun t ht ↦ by
            rw [Set.uIcc_of_le ha_lt.le] at ht; linarith [ht.1]) continuousOn_id
        exact hinv.congr fun t ht ↦ by
          rw [Set.uIoc_of_le ha_lt.le] at ht
          have hnot : ¬ t ≤ a := not_le.mpr ht.1
          simp [h₁, hnot]
      exact h1.trans h2
    have hh₂_int : IntervalIntegrable h₂ volume 0 1 := by
      have h := (hh₁_int.comp_sub_left 1).symm
      simpa [h₂] using h
    have hpt : ∀ t ∈ Ioo (0 : ℝ) 1, gNorm t ≤ D * (h₁ t + h₂ t) := fun t ht ↦ by
      have hmin1 : min (1 / t) (A / (1 - t)) ≤ h₁ t := by
        dsimp only [h₁]
        split_ifs with hta
        · refine (min_le_right _ _).trans ?_
          have h1mt : A / (1 + A) ≤ 1 - t := by
            have hsub : 1 - a = A / (1 + A) := by dsimp only [a]; field_simp [h1A_pos.ne']; ring
            linarith
          rw [div_le_iff₀ (sub_pos.mpr ht.2)]
          have := mul_le_mul_of_nonneg_left h1mt h1A_pos.le
          have hL : (1 + A) * (A / (1 + A)) = A := by field_simp [h1A_pos.ne']
          linarith
        · simpa only [one_div] using min_le_left (1 / t) (A / (1 - t))
      have hmin2 : min (1 / (1 - t)) (A / t) ≤ h₂ t := by
        have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
        dsimp only [h₂, h₁]
        split_ifs with hta
        · refine (min_le_right _ _).trans ?_
          have h1mt : A / (1 + A) ≤ t := by
            have hsub : 1 - a = A / (1 + A) := by dsimp only [a]; field_simp [h1A_pos.ne']; ring
            linarith
          rw [div_le_iff₀ ht.1]
          have := mul_le_mul_of_nonneg_left h1mt h1A_pos.le
          have hL : (1 + A) * (A / (1 + A)) = A := by field_simp [h1A_pos.ne']
          linarith
        · simpa only [one_div] using min_le_left (1 / (1 - t)) (A / t)
      exact (hgauge_step t ht).trans (mul_le_mul_of_nonneg_left (add_le_add hmin1 hmin2) hD_nn)
    have hmono : ∫ t in (0 : ℝ)..1, gNorm t ≤ ∫ t in (0 : ℝ)..1, D * (h₁ t + h₂ t) := by
      refine intervalIntegral.integral_mono_ae_restrict zero_le_one hgNorm_int
        ((hh₁_int.add hh₂_int).const_mul D) ?_
      have hne0 : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), t ≠ (0 : ℝ) := by
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := (0 : ℝ)))] with t ht _
        exact ht
      have hne1 : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), t ≠ (1 : ℝ) := by
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := (1 : ℝ)))] with t ht _
        exact ht
      filter_upwards [ae_restrict_mem measurableSet_Icc, hne0, hne1] with t ht ht0 ht1
      exact hpt t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
    have hh₁_val : ∫ t in (0 : ℝ)..1, h₁ t ≤ 1 + Real.log (1 + A) := by
      have hh1a : IntervalIntegrable h₁ volume 0 a :=
        (intervalIntegrable_const (c := 1 + A)).congr fun t ht ↦ by
          rw [Set.uIoc_of_le ha_pos.le] at ht; simp [h₁, ht.2]
      have hh1b : IntervalIntegrable h₁ volume a 1 := by
        have hinv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume a 1 :=
          intervalIntegral.intervalIntegrable_inv (fun t ht ↦ by
            rw [Set.uIcc_of_le ha_lt.le] at ht; linarith [ht.1]) continuousOn_id
        exact hinv.congr fun t ht ↦ by
          rw [Set.uIoc_of_le ha_lt.le] at ht; simp [h₁, not_le.mpr ht.1]
      rw [← intervalIntegral.integral_add_adjacent_intervals hh1a hh1b]
      have hI1 : ∫ t in (0 : ℝ)..a, h₁ t = 1 := by
        have hc : ∫ t in (0 : ℝ)..a, h₁ t = ∫ _t in (0 : ℝ)..a, (1 + A) :=
          intervalIntegral.integral_congr fun t ht ↦ by
            rw [Set.uIcc_of_le ha_pos.le] at ht; simp [h₁, ht.2]
        rw [hc, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        dsimp only [a]; field_simp [h1A_pos.ne']
      have hI2 : ∫ t in a..1, h₁ t = Real.log (1 + A) := by
        have hc : ∫ t in a..1, h₁ t = ∫ t in a..1, t⁻¹ := by
          refine intervalIntegral.integral_congr_ae ?_
          have hne_a : ∀ᵐ t ∂volume, t ≠ a := compl_mem_ae_iff.mpr Real.volume_singleton
          filter_upwards [hne_a] with t hta ht
          rw [Set.uIoc_of_le ha_lt.le] at ht
          simp [h₁, not_le.mpr ht.1]
        rw [hc, integral_inv_of_pos ha_pos one_pos, div_eq_mul_inv, one_mul]
        dsimp only [a]; rw [one_div, inv_inv]
      linarith
    have hh₂_val : ∫ t in (0 : ℝ)..1, h₂ t ≤ 1 + Real.log (1 + A) := by
      have heq : ∫ t in (0 : ℝ)..1, h₂ t = ∫ t in (0 : ℝ)..1, h₁ t := by
        simp [h₂]
      rw [heq]; exact hh₁_val
    calc ∫ t in (0 : ℝ)..1, gNorm t
        ≤ ∫ t in (0 : ℝ)..1, D * (h₁ t + h₂ t) := hmono
      _ = D * ((∫ t in (0 : ℝ)..1, h₁ t) + (∫ t in (0 : ℝ)..1, h₂ t)) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hh₁_int hh₂_int]
      _ ≤ D * ((1 + Real.log (1 + A)) + (1 + Real.log (1 + A))) :=
          mul_le_mul_of_nonneg_left (add_le_add hh₁_val hh₂_val) hD_nn
      _ = D * (2 + 2 * Real.log (1 + A)) := by ring
  have hlogA : Real.log (1 + A) ≤ Real.log (2 * (1 + S₀)) + Real.log (1 + archPosSize P) := by
    have h1 : 1 + A ≤ 2 * (1 + S₀) * (1 + archPosSize P) := by
      dsimp only [A]; nlinarith [archPosSize_nonneg P]
    calc Real.log (1 + A)
        ≤ Real.log (2 * (1 + S₀) * (1 + archPosSize P)) := Real.log_le_log (by linarith) h1
      _ = Real.log (2 * (1 + S₀)) + Real.log (1 + archPosSize P) :=
          Real.log_mul (by linarith) (by linarith [archPosSize_nonneg P])
  have hlin : 2 + 2 * Real.log (1 + A) ≤ (4 + 2 * Real.log (2 * (1 + S₀))) * cartanGauge P := by
    have hP_log : 0 ≤ Real.log (1 + archPosSize P) :=
      Real.log_nonneg (le_add_of_nonneg_right (archPosSize_nonneg P))
    have hS_log : 0 ≤ Real.log (2 * (1 + S₀)) := Real.log_nonneg (by linarith)
    unfold cartanGauge
    nlinarith
  have hfinal : D * (2 + 2 * Real.log (1 + A)) ≤ C' * (cartanGauge P) ^ (k + 1) := by
    calc D * (2 + 2 * Real.log (1 + A))
        ≤ D * ((4 + 2 * Real.log (2 * (1 + S₀))) * cartanGauge P) :=
          mul_le_mul_of_nonneg_left hlin hD_nn
      _ = (C * K₀ ^ k * (4 + 2 * Real.log (2 * (1 + S₀)))) * (cartanGauge P) ^ (k + 1) := by
          dsimp only [D]; rw [mul_pow, pow_succ]; ring
      _ ≤ C' * (cartanGauge P) ^ (k + 1) :=
          mul_le_mul_of_nonneg_right (by dsimp only [C']; linarith)
            (pow_nonneg (by linarith [one_le_cartanGauge P]) _)
  exact hnorm_le_int.trans (hint_tot.trans hfinal)

/-- Frame-norm comparison `‖frameEvalRough (fun Q ↦ η Q.1) q‖ ≤ cartanFormNorm η (q · I)`
(`\label{prop:br-btd-frame}`). -/
theorem norm_frameEvalRough_le_cartanFormNorm {m : ℕ}
    (η : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin m]→L[ℝ] ℝ) (q : ArchProd F₀ N) :
    ‖frameEvalRough (fun Q : ArchPosCone F₀ N ↦ η Q.1) q‖ ≤
      cartanFormNorm η (archConeAct q (archConeBasepoint F₀ N)) := by
  let P := archConeAct q (archConeBasepoint F₀ N)
  let k : archCompactSubgroup F₀ N :=
    ⟨(fun w ↦ ⟨(P.1.1 w).1 ^ (-(1 / 2 : ℝ)) * (q.1 w).1 *
        (1 : Matrix (Fin N) (Fin N) ℝ) ^ (1 / 2 : ℝ),
          (polar_factor_spec (q.1 w) Matrix.PosDef.one).2⟩,
      fun w ↦ ⟨(P.1.2 w).1 ^ (-(1 / 2 : ℝ)) * (q.2 w).1 *
        (1 : Matrix (Fin N) (Fin N) ℂ) ^ (1 / 2 : ℝ),
          (polar_factor_spec (q.2 w) Matrix.PosDef.one).2⟩),
     ⟨fun w ↦ (polar_factor_spec (q.1 w) Matrix.PosDef.one).1,
      fun w ↦ (polar_factor_spec (q.2 w) Matrix.PosDef.one).1⟩⟩
  have hfact : archHermAct q = (posSqrtConjCLM P).comp (archHermAct k.1) := by
    refine ContinuousLinearMap.ext fun V ↦ ?_
    refine Prod.ext (funext fun w ↦ Subtype.ext ?_) (funext fun w ↦ Subtype.ext ?_)
    · have h1 : (P.1.1 w).1 ^ (1 / 2 : ℝ) * (P.1.1 w).1 ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [← posDef_rpow_add (P.2.1 w), show (1 / 2 : ℝ) + -(1 / 2) = 0 by norm_num,
          posDef_rpow_zero (P.2.1 w)]
      have h2 : (P.1.1 w).1 ^ (-(1 / 2 : ℝ)) * (P.1.1 w).1 ^ (1 / 2 : ℝ) = 1 := by
        rw [← posDef_rpow_add (P.2.1 w), show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num,
          posDef_rpow_zero (P.2.1 w)]
      have hSa : ((P.1.1 w).1 ^ (-(1 / 2 : ℝ)))ᴴ = (P.1.1 w).1 ^ (-(1 / 2 : ℝ)) :=
        (posDef_rpow (P.2.1 w) (-(1 / 2))).isHermitian.eq
      change (q.1 w).1 * (V.1 w).1 * (q.1 w).1ᴴ =
        (P.1.1 w).1 ^ (1 / 2 : ℝ) * (((k.1.1 w).1 * (V.1 w).1 * (k.1.1 w).1ᴴ)) *
          (P.1.1 w).1 ^ (1 / 2 : ℝ)
      have hk1 : (k.1.1 w).1 = (P.1.1 w).1 ^ (-(1 / 2 : ℝ)) * (q.1 w).1 := by
        simp [k]
      rw [hk1, Matrix.conjTranspose_mul, hSa]
      calc (q.1 w).1 * (V.1 w).1 * (q.1 w).1ᴴ
          = 1 * ((q.1 w).1 * (V.1 w).1 * (q.1 w).1ᴴ) * 1 := by simp
        _ = ((P.1.1 w).1 ^ (1 / 2 : ℝ) * (P.1.1 w).1 ^ (-(1 / 2 : ℝ))) *
              ((q.1 w).1 * (V.1 w).1 * (q.1 w).1ᴴ) *
              ((P.1.1 w).1 ^ (-(1 / 2 : ℝ)) * (P.1.1 w).1 ^ (1 / 2 : ℝ)) := by rw [h1, h2]
        _ = _ := by simp only [Matrix.mul_assoc]
    · have h1 : (P.1.2 w).1 ^ (1 / 2 : ℝ) * (P.1.2 w).1 ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [← posDef_rpow_add (P.2.2 w), show (1 / 2 : ℝ) + -(1 / 2) = 0 by norm_num,
          posDef_rpow_zero (P.2.2 w)]
      have h2 : (P.1.2 w).1 ^ (-(1 / 2 : ℝ)) * (P.1.2 w).1 ^ (1 / 2 : ℝ) = 1 := by
        rw [← posDef_rpow_add (P.2.2 w), show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num,
          posDef_rpow_zero (P.2.2 w)]
      have hSa : ((P.1.2 w).1 ^ (-(1 / 2 : ℝ)))ᴴ = (P.1.2 w).1 ^ (-(1 / 2 : ℝ)) :=
        (posDef_rpow (P.2.2 w) (-(1 / 2))).isHermitian.eq
      change (q.2 w).1 * (V.2 w).1 * (q.2 w).1ᴴ =
        (P.1.2 w).1 ^ (1 / 2 : ℝ) * (((k.1.2 w).1 * (V.2 w).1 * (k.1.2 w).1ᴴ)) *
          (P.1.2 w).1 ^ (1 / 2 : ℝ)
      have hk1 : (k.1.2 w).1 = (P.1.2 w).1 ^ (-(1 / 2 : ℝ)) * (q.2 w).1 := by
        simp [k]
      rw [hk1, Matrix.conjTranspose_mul, hSa]
      calc (q.2 w).1 * (V.2 w).1 * (q.2 w).1ᴴ
          = 1 * ((q.2 w).1 * (V.2 w).1 * (q.2 w).1ᴴ) * 1 := by simp
        _ = ((P.1.2 w).1 ^ (1 / 2 : ℝ) * (P.1.2 w).1 ^ (-(1 / 2 : ℝ))) *
              ((q.2 w).1 * (V.2 w).1 * (q.2 w).1ᴴ) *
              ((P.1.2 w).1 ^ (-(1 / 2 : ℝ)) * (P.1.2 w).1 ^ (1 / 2 : ℝ)) := by rw [h1, h2]
        _ = _ := by simp only [Matrix.mul_assoc]
  have hk_norm : ∀ V : ArchHermSpace F₀ N, ‖archHermAct k.1 V‖ = ‖V‖ := fun V ↦ by
    have hR : ‖(archHermAct k.1 V).1‖ = ‖V.1‖ := by
      simp only [Pi.norm_def]
      congr 1; refine Finset.sup_congr rfl fun w _ ↦ ?_
      change ‖(k.1.1 w).1 * (V.1 w).1 * (k.1.1 w).1ᴴ‖₊ = ‖(V.1 w).1‖₊
      exact Subtype.ext ((mul_unitary_l2_opNorm (Unitary.star_mem (k.2.1 w))).trans
        (unitary_mul_l2_opNorm (k.2.1 w)))
    have hC : ‖(archHermAct k.1 V).2‖ = ‖V.2‖ := by
      simp only [Pi.norm_def]
      congr 1; refine Finset.sup_congr rfl fun w _ ↦ ?_
      change ‖(k.1.2 w).1 * (V.2 w).1 * (k.1.2 w).1ᴴ‖₊ = ‖(V.2 w).1‖₊
      exact Subtype.ext ((mul_unitary_l2_opNorm (Unitary.star_mem (k.2.2 w))).trans
        (unitary_mul_l2_opNorm (k.2.2 w)))
    rw [Prod.norm_def, Prod.norm_def, hR, hC]
  refine ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  change ‖η P.1 (fun i ↦ archHermAct q (v i))‖ ≤ _
  rw [hfact]
  have h1 := ((η P.1).compContinuousLinearMap (posSqrtConjCLM P)).le_opNorm
    (fun i ↦ archHermAct k.1 (v i))
  unfold cartanFormNorm
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply] at h1
  simp_rw [hk_norm] at h1
  exact h1

/-- Polynomial domination of `(cartanGauge (q · I)) ^ k` by `C_k * (1 + archEnv q)` (`1 ≤ N`)
(`\label{prop:br-btd-gauge-env}`). -/
theorem cartanGauge_archConeAct_pow_le (hN : 1 ≤ N) (k : ℕ) :
    ∃ Ck : ℝ, 0 < Ck ∧ ∀ q : ArchProd F₀ N,
      (cartanGauge (archConeAct q (archConeBasepoint F₀ N))) ^ k ≤ Ck * (1 + archEnv q) := by
  have hmat_l2 : ∀ {𝕜 : Type} [RCLike 𝕜] (g : Matrix.SpecialLinearGroup (Fin N) 𝕜),
      ‖g.1‖ ≤ matNorm g := fun {𝕜} _ g ↦ by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (matNorm_nonneg g) fun x ↦ ?_
    have h1 : ‖WithLp.toLp 2 (g.1 *ᵥ x.ofLp)‖ ≤
        ∑ i : Fin N, ∑ j : Fin N, ‖g.1 i j‖ * ‖x.ofLp j‖ := by
      have hsq : ‖WithLp.toLp 2 (g.1 *ᵥ x.ofLp)‖ ≤ ∑ i : Fin N, ‖(g.1 *ᵥ x.ofLp) i‖ := by
        rw [EuclideanSpace.norm_eq]
        refine (Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩)
        calc ∑ i : Fin N, ‖(g.1 *ᵥ x.ofLp) i‖ ^ 2
            ≤ ∑ i : Fin N, ‖(g.1 *ᵥ x.ofLp) i‖ * ∑ j : Fin N, ‖(g.1 *ᵥ x.ofLp) j‖ :=
              Finset.sum_le_sum fun i _ ↦ by
                rw [sq]
                exact mul_le_mul_of_nonneg_left
                  (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
                  (norm_nonneg _)
          _ = (∑ i : Fin N, ‖(g.1 *ᵥ x.ofLp) i‖) ^ 2 := by rw [← Finset.sum_mul, sq]
      refine hsq.trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [Matrix.mulVec, dotProduct]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by rw [norm_mul])
    refine h1.trans ?_
    rw [matNorm_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact PiLp.norm_apply_le x j
  have hsl_mat : ∀ {𝕜 : Type} [RCLike 𝕜] (g : Matrix.SpecialLinearGroup (Fin N) 𝕜),
      matNorm g ≤ slEnv g ∧ matNorm g⁻¹ ≤ slEnv g := fun {𝕜} _ g ↦ by
    have hdet_ge1 : ∀ (h : Matrix.SpecialLinearGroup (Fin N) 𝕜), (1 : ℝ) ≤ matNorm h := fun h ↦ by
      have hdet_le : (1 : ℝ) ≤ (matNorm h) ^ N := by
        have hdet : ‖h.1.det‖ = 1 := by rw [h.2, norm_one]
        rw [← hdet, Matrix.det_apply]
        refine (norm_sum_le _ _).trans ?_
        have hperm : ∀ σ : Equiv.Perm (Fin N), ‖Equiv.Perm.sign σ • ∏ i, h.1 (σ i) i‖ ≤
            ∏ i : Fin N, ‖h.1 (σ i) i‖ := fun σ ↦ by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;>
            simp [h1, norm_prod]
        refine (Finset.sum_le_sum fun σ _ ↦ hperm σ).trans ?_
        have hexpand : ∑ σ : Equiv.Perm (Fin N), ∏ i : Fin N, ‖h.1 (σ i) i‖ ≤
            ∑ f : Fin N → Fin N, ∏ i : Fin N, ‖h.1 (f i) i‖ := by
          let s : Finset (Fin N → Fin N) :=
            Finset.univ.image (fun σ : Equiv.Perm (Fin N) ↦ (σ : Fin N → Fin N))
          have h1 : ∑ σ : Equiv.Perm (Fin N), ∏ i : Fin N, ‖h.1 (σ i) i‖ =
              ∑ f ∈ s, ∏ i : Fin N, ‖h.1 (f i) i‖ :=
            (Finset.sum_image (f := fun f : Fin N → Fin N ↦ ∏ i : Fin N, ‖h.1 (f i) i‖)
              (g := fun σ : Equiv.Perm (Fin N) ↦ (σ : Fin N → Fin N))
              (fun _ _ _ _ heq ↦ Equiv.ext (congrFun heq))).symm
          rw [h1]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
            fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
        refine hexpand.trans ?_
        calc ∑ f : Fin N → Fin N, ∏ i : Fin N, ‖h.1 (f i) i‖
            = ∏ i : Fin N, ∑ j : Fin N, ‖h.1 j i‖ :=
              (Fintype.prod_sum (fun i j ↦ ‖h.1 j i‖)).symm
          _ ≤ ∏ _i : Fin N, matNorm h := Finset.prod_le_prod₀
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
                rw [matNorm_def, Finset.sum_comm]
                exact Finset.single_le_sum (f := fun k : Fin N ↦ ∑ j : Fin N, ‖h.1 j k‖)
                  (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
          _ = (matNorm h) ^ N := by simp
      by_contra hlt
      push Not at hlt
      have : (matNorm h) ^ N < 1 := pow_lt_one₀ (matNorm_nonneg h) hlt (by omega : N ≠ 0)
      linarith
    rw [slEnv_def]
    exact ⟨le_mul_of_one_le_right (matNorm_nonneg _) (hdet_ge1 g⁻¹),
      le_mul_of_one_le_left (matNorm_nonneg _) (hdet_ge1 g)⟩
  let dPl : ℝ := (Fintype.card (RealPlace F₀) : ℝ) + (Fintype.card (ComplexPlace F₀) : ℝ) + 1
  have hdPl_ge1 : 1 ≤ dPl := by
    dsimp only [dPl]
    have h1 : (0 : ℝ) ≤ (Fintype.card (RealPlace F₀) : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (Fintype.card (ComplexPlace F₀) : ℝ) := Nat.cast_nonneg _
    linarith
  let C₀ : ℝ := 2 * dPl
  have hC₀_ge1 : 1 ≤ C₀ := by dsimp only [C₀]; linarith
  let M : ℝ := 2 + Real.log C₀
  have hM_ge1 : 1 ≤ M := by
    have : 0 ≤ Real.log C₀ := Real.log_nonneg hC₀_ge1
    linarith
  refine ⟨M ^ k * ((2 : ℝ) ^ k * (1 + (k.factorial : ℝ))), by positivity, fun q ↦ ?_⟩
  let P := archConeAct q (archConeBasepoint F₀ N)
  have hsize : archPosSize P ≤ 2 * dPl * (archEnv q) ^ 2 := by
    unfold archPosSize
    have hR : ∑ w : RealPlace F₀, (‖(P.1.1 w).1‖ + ‖(P.1.1 w).1⁻¹‖) ≤
        (Fintype.card (RealPlace F₀) : ℝ) * (2 * (archEnv q) ^ 2) := by
      have hterm : ∀ w : RealPlace F₀,
          ‖(P.1.1 w).1‖ + ‖(P.1.1 w).1⁻¹‖ ≤ 2 * (archEnv q) ^ 2 := fun w ↦ by
        have hP1 : (P.1.1 w).1 = (q.1 w).1 * (q.1 w).1ᴴ := by
          change (q.1 w).1 * (1 : Matrix (Fin N) (Fin N) ℝ) * (q.1 w).1ᴴ = _
          rw [Matrix.mul_one]
        have hPi : (P.1.1 w).1⁻¹ = ((q.1 w)⁻¹).1ᴴ * ((q.1 w)⁻¹).1 := by
          rw [hP1]
          have h := sl_conj_inv_eq (q.1 w) (Matrix.PosDef.one (n := Fin N) (R := ℝ))
          simpa using h
        have h1 : ‖(P.1.1 w).1‖ ≤ (archEnv q) ^ 2 := by
          rw [hP1]
          refine (Matrix.l2_opNorm_mul _ _).trans ?_
          rw [Matrix.l2_opNorm_conjTranspose, ← sq]
          have hle : ‖(q.1 w).1‖ ≤ archEnv q :=
            (hmat_l2 _).trans ((hsl_mat (q.1 w)).1.trans (by
              rw [archEnv_apply]
              have hs := Finset.single_le_sum (f := fun v : RealPlace F₀ ↦ slEnv (q.1 v))
                (fun _ _ ↦ slEnv_nonneg _) (Finset.mem_univ w)
              have hc : 0 ≤ ∑ v : ComplexPlace F₀, slEnv (q.2 v) :=
                Finset.sum_nonneg fun _ _ ↦ slEnv_nonneg _
              linarith))
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
        have h2 : ‖(P.1.1 w).1⁻¹‖ ≤ (archEnv q) ^ 2 := by
          rw [hPi, Matrix.l2_opNorm_conjTranspose_mul_self, ← sq]
          have hle : ‖((q.1 w)⁻¹).1‖ ≤ archEnv q :=
            (hmat_l2 _).trans ((hsl_mat (q.1 w)).2.trans (by
              rw [archEnv_apply]
              have hs := Finset.single_le_sum (f := fun v : RealPlace F₀ ↦ slEnv (q.1 v))
                (fun _ _ ↦ slEnv_nonneg _) (Finset.mem_univ w)
              have hc : 0 ≤ ∑ v : ComplexPlace F₀, slEnv (q.2 v) :=
                Finset.sum_nonneg fun _ _ ↦ slEnv_nonneg _
              linarith))
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
        linarith
      calc ∑ w : RealPlace F₀, (‖(P.1.1 w).1‖ + ‖(P.1.1 w).1⁻¹‖)
          ≤ ∑ _w : RealPlace F₀, (2 * (archEnv q) ^ 2) := Finset.sum_le_sum fun w _ ↦ hterm w
        _ = (Fintype.card (RealPlace F₀) : ℝ) * (2 * (archEnv q) ^ 2) := by simp
    have hC : ∑ w : ComplexPlace F₀, (‖(P.1.2 w).1‖ + ‖(P.1.2 w).1⁻¹‖) ≤
        (Fintype.card (ComplexPlace F₀) : ℝ) * (2 * (archEnv q) ^ 2) := by
      have hterm : ∀ w : ComplexPlace F₀,
          ‖(P.1.2 w).1‖ + ‖(P.1.2 w).1⁻¹‖ ≤ 2 * (archEnv q) ^ 2 := fun w ↦ by
        have hP1 : (P.1.2 w).1 = (q.2 w).1 * (q.2 w).1ᴴ := by
          change (q.2 w).1 * (1 : Matrix (Fin N) (Fin N) ℂ) * (q.2 w).1ᴴ = _
          rw [Matrix.mul_one]
        have hPi : (P.1.2 w).1⁻¹ = ((q.2 w)⁻¹).1ᴴ * ((q.2 w)⁻¹).1 := by
          rw [hP1]
          have h := sl_conj_inv_eq (q.2 w) (Matrix.PosDef.one (n := Fin N) (R := ℂ))
          simpa using h
        have h1 : ‖(P.1.2 w).1‖ ≤ (archEnv q) ^ 2 := by
          rw [hP1]
          refine (Matrix.l2_opNorm_mul _ _).trans ?_
          rw [Matrix.l2_opNorm_conjTranspose, ← sq]
          have hle : ‖(q.2 w).1‖ ≤ archEnv q :=
            (hmat_l2 _).trans ((hsl_mat (q.2 w)).1.trans (by
              rw [archEnv_apply]
              have hs := Finset.single_le_sum (f := fun v : ComplexPlace F₀ ↦ slEnv (q.2 v))
                (fun _ _ ↦ slEnv_nonneg _) (Finset.mem_univ w)
              have hr : 0 ≤ ∑ v : RealPlace F₀, slEnv (q.1 v) :=
                Finset.sum_nonneg fun _ _ ↦ slEnv_nonneg _
              linarith))
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
        have h2 : ‖(P.1.2 w).1⁻¹‖ ≤ (archEnv q) ^ 2 := by
          rw [hPi, Matrix.l2_opNorm_conjTranspose_mul_self, ← sq]
          have hle : ‖((q.2 w)⁻¹).1‖ ≤ archEnv q :=
            (hmat_l2 _).trans ((hsl_mat (q.2 w)).2.trans (by
              rw [archEnv_apply]
              have hs := Finset.single_le_sum (f := fun v : ComplexPlace F₀ ↦ slEnv (q.2 v))
                (fun _ _ ↦ slEnv_nonneg _) (Finset.mem_univ w)
              have hr : 0 ≤ ∑ v : RealPlace F₀, slEnv (q.1 v) :=
                Finset.sum_nonneg fun _ _ ↦ slEnv_nonneg _
              linarith))
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
        linarith
      calc ∑ w : ComplexPlace F₀, (‖(P.1.2 w).1‖ + ‖(P.1.2 w).1⁻¹‖)
          ≤ ∑ _w : ComplexPlace F₀, (2 * (archEnv q) ^ 2) := Finset.sum_le_sum fun w _ ↦ hterm w
        _ = (Fintype.card (ComplexPlace F₀) : ℝ) * (2 * (archEnv q) ^ 2) := by simp
    dsimp only [dPl]; nlinarith [sq_nonneg (archEnv q)]
  have h1 : 1 + archPosSize P ≤ C₀ * (1 + archEnv q) ^ 2 := by
    dsimp only [C₀]; nlinarith [archEnv_nonneg q, hdPl_ge1]
  have hgauge_le : cartanGauge P ≤ M * (1 + Real.log (1 + archEnv q)) := by
    unfold cartanGauge
    have hlog : Real.log (1 + archPosSize P) ≤ Real.log C₀ + 2 * Real.log (1 + archEnv q) := by
      calc Real.log (1 + archPosSize P)
          ≤ Real.log (C₀ * (1 + archEnv q) ^ 2) :=
            Real.log_le_log (by linarith [archPosSize_nonneg P]) h1
        _ = Real.log C₀ + Real.log ((1 + archEnv q) ^ 2) :=
            Real.log_mul (by linarith) (ne_of_gt (pow_pos (by linarith [archEnv_nonneg q]) 2))
        _ = Real.log C₀ + 2 * Real.log (1 + archEnv q) := by rw [Real.log_pow]; ring
    have hlogC : 0 ≤ Real.log C₀ := Real.log_nonneg hC₀_ge1
    have hlogE : 0 ≤ Real.log (1 + archEnv q) :=
      Real.log_nonneg (le_add_of_nonneg_right (archEnv_nonneg q))
    dsimp only [M]; nlinarith
  calc (cartanGauge P) ^ k
      ≤ (M * (1 + Real.log (1 + archEnv q))) ^ k :=
        pow_le_pow_left₀ (by linarith [one_le_cartanGauge P]) hgauge_le k
    _ = M ^ k * (1 + Real.log (1 + archEnv q)) ^ k := mul_pow _ _ _
    _ ≤ M ^ k * ((2 : ℝ) ^ k * (1 + (k.factorial : ℝ)) * (1 + archEnv q)) :=
        mul_le_mul_of_nonneg_left
          (one_add_log_pow_le (le_add_of_nonneg_right (archEnv_nonneg q)) k) (by positivity)
    _ = M ^ k * ((2 : ℝ) ^ k * (1 + (k.factorial : ℝ))) * (1 + archEnv q) := by ring

end CartanGaugePoincare
/-! ### 3. Ground Realization over `ℚ` at Rank `12` -/

/-- Ground witness over `ℚ` at rank `12` exercising `cartanGauge`,
`cartanFormNorm_invSmoothForm_le`, and `cartanGauge_archConeAct_pow_le`
(`\label{prop:br-cpg-ground}`). -/
theorem ground_cartan_poincare_growth (φ : InvCartanForm ℚ 12 2) :
    1 ≤ cartanGauge (archConeBasepoint ℚ 12) ∧
      (∃ C₀ > 0, ∀ P : ArchPosCone ℚ 12,
        cartanFormNorm (invSmoothFormAmb φ) P ≤ C₀ * (cartanGauge P) ^ 0) ∧
      (∃ Cg > 0, ∀ q : ArchProd ℚ 12,
        (cartanGauge (archConeAct q (archConeBasepoint ℚ 12))) ^ 2 ≤ Cg * (1 + archEnv q)) :=
  ⟨one_le_cartanGauge _, cartanFormNorm_invSmoothForm_le φ,
    cartanGauge_archConeAct_pow_le (F₀ := ℚ) (by omega) 2⟩

end PaperLib.Algebra.KTheory.BorelRegulator.CartanPoincareGrowth

end
