/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.SmoothCocycleForm
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Matrix.Exponential.Log
public import TauCeti.Analysis.Matrix.Polar

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Geodesic Cone Geometry and Maurer–Cartan Equations

Building on `SmoothCocycleForm`, `TauCeti.Analysis.Matrix.Polar`, and
`TauCeti.Analysis.Matrix.Exponential.Log` (under standard Lean axioms), this module constructs:
1. The symmetric-space logarithm `geoLog h ∈ SymLie 𝕜 N` and geodesics
   `geoMap x y t = x * slExp (t • (geoLog (x⁻¹ * y)).val)` on `SL(N, 𝕜) / K`, with exact
   left-`SL(N, 𝕜)`-equivariance, right-`K`-invariance in the second slot, joint continuity, and
   `geoMap x y 1 ∈ y K`.
2. Smooth geodesic cones `coneMap x y z u v = geoMap x (geoMap y z v) u`, their left-invariant
   pullbacks `conePullU` and `conePullV`, Cartan coordinates `coneSymU`, `coneSymV`, `coneSkewV`,
   the Maurer–Cartan identity `cone_maurer_cartan`, and all four boundary pullback identities.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder NNReal
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SymLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SkewLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.KugaFormSpace
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanCurvatureBound
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier
open PaperLib.Algebra.KTheory.GarlandSiegel.KugaFormSpace

namespace PaperLib.Algebra.KTheory.GarlandSiegel.GeodesicConeGeometry

/-! ### 1. Positive Definite Logarithm and Entrywise Smoothness (`L2Operator`) -/

section L2Log

open scoped Matrix.Norms.L2Operator

private theorem posDef_mul_star {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (h : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    (h.1 * star h.1).PosDef := by
  have hmul : h.1 * h⁻¹.1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  · have hy : h.1ᴴ *ᵥ x ≠ 0 := fun hzero ↦ hx (by
      have h1 : h⁻¹.1ᴴ *ᵥ (h.1ᴴ *ᵥ x) = 0 := by rw [hzero, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, ← Matrix.conjTranspose_mul, hmul, Matrix.conjTranspose_one,
        Matrix.one_mulVec] at h1
      exact h1)
    have hdot : star x ⬝ᵥ (h.1 * star h.1) *ᵥ x = star (h.1ᴴ *ᵥ x) ⬝ᵥ (h.1ᴴ *ᵥ x) := by
      rw [Matrix.star_eq_conjTranspose, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [hdot]
    have h1 : (1 : Matrix (Fin N) (Fin N) 𝕜).PosDef := Matrix.PosDef.one
    simpa only [Matrix.one_mulVec] using (Matrix.posDef_iff_dotProduct_mulVec.mp h1).2 hy

private theorem cfc_log_exp {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (h : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    NormedSpace.exp (cfc Real.log (CFC.sqrt (h.1 * star h.1))) = CFC.sqrt (h.1 * star h.1) := by
  have hP : (CFC.sqrt (h.1 * star h.1)).PosDef :=
    Matrix.GeneralLinearGroup.posDef_sqrt_mul_star (Matrix.SpecialLinearGroup.toGL h)
  exact hP.exp_cfc_log

/-- Trace vanishing of the positive-definite matrix logarithm on `SL(N, 𝕜)`
(`\label{def:gs-gcg-geo}`). -/
theorem cfc_log_trace {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (h : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    (cfc Real.log (CFC.sqrt (h.1 * star h.1))).trace = 0 := by
  let X := cfc Real.log (CFC.sqrt (h.1 * star h.1))
  have hX : X.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log _)
  let U : (Matrix (Fin N) (Fin N) 𝕜)ˣ := Unitary.toUnits hX.eigenvectorUnitary
  have hU_coe : (U : Matrix (Fin N) (Fin N) 𝕜) =
      (hX.eigenvectorUnitary : Matrix (Fin N) (Fin N) 𝕜) := rfl
  let D : Matrix (Fin N) (Fin N) 𝕜 := Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues)
  have hU_inv : (↑(U⁻¹) : Matrix (Fin N) (Fin N) 𝕜) = star (U : Matrix (Fin N) (Fin N) 𝕜) := by
    have h1 : (↑(U⁻¹) : Matrix (Fin N) (Fin N) 𝕜) * (U : Matrix (Fin N) (Fin N) 𝕜) = 1 := by
      exact_mod_cast U.inv_val
    calc (↑(U⁻¹) : Matrix (Fin N) (Fin N) 𝕜)
        = (↑(U⁻¹) : Matrix (Fin N) (Fin N) 𝕜) * 1 := (Matrix.mul_one _).symm
      _ = (↑(U⁻¹) : Matrix (Fin N) (Fin N) 𝕜) *
            ((U : Matrix (Fin N) (Fin N) 𝕜) * star (U : Matrix (Fin N) (Fin N) 𝕜)) := by
          rw [hU_coe, Unitary.mul_star_self_of_mem hX.eigenvectorUnitary.2]
      _ = ((↑(U⁻¹) : Matrix (Fin N) (Fin N) 𝕜) * (U : Matrix (Fin N) (Fin N) 𝕜)) *
            star (U : Matrix (Fin N) (Fin N) 𝕜) := (Matrix.mul_assoc _ _ _).symm
      _ = star (U : Matrix (Fin N) (Fin N) 𝕜) := by rw [h1, Matrix.one_mul]
  have hspec : X = (U : Matrix (Fin N) (Fin N) 𝕜) * D * (↑(U⁻¹) : Matrix (Fin N) (Fin N) 𝕜) := by
    have hs := hX.spectral_theorem
    simpa only [Unitary.conjStarAlgAut_apply, hU_coe, D, hU_inv, Matrix.mul_assoc] using hs
  have htr : X.trace = ((∑ i : Fin N, hX.eigenvalues i : ℝ) : 𝕜) := by
    conv_lhs => rw [hspec]
    rw [Matrix.trace_mul_comm ((U : Matrix (Fin N) (Fin N) 𝕜) * D), ← Matrix.mul_assoc]
    have hmul : (↑(U⁻¹) : Matrix (Fin N) (Fin N) 𝕜) * (U : Matrix (Fin N) (Fin N) 𝕜) = 1 := by
      exact_mod_cast U.inv_val
    rw [hmul, Matrix.one_mul, Matrix.trace_diagonal]
    simp only [Function.comp_apply, map_sum]
  have hexp_eq : NormedSpace.exp X =
      (U : Matrix (Fin N) (Fin N) 𝕜) * NormedSpace.exp D *
        (↑(U⁻¹) : Matrix (Fin N) (Fin N) 𝕜) := by
    conv_lhs => rw [hspec]
    exact Matrix.exp_units_conj U D
  have hdet_exp : (NormedSpace.exp X).det =
      ((Real.exp (∑ i : Fin N, hX.eigenvalues i) : ℝ) : 𝕜) := by
    rw [hexp_eq, Matrix.det_mul, Matrix.det_mul, mul_comm _ (NormedSpace.exp D).det, mul_assoc,
      ← Matrix.det_mul]
    have hmul : (U : Matrix (Fin N) (Fin N) 𝕜) * (↑(U⁻¹) : Matrix (Fin N) (Fin N) 𝕜) = 1 := by
      exact_mod_cast U.val_inv
    rw [hmul, Matrix.det_one, mul_one]
    have hd : NormedSpace.exp D =
        Matrix.diagonal (fun i : Fin N ↦ ((Real.exp (hX.eigenvalues i) : ℝ) : 𝕜)) := by
      dsimp only [D]
      rw [Matrix.exp_diagonal]
      congr 1
      ext i
      rw [Pi.coe_exp]
      exact RCLike.exp_ofReal (hX.eigenvalues i)
    rw [hd, Matrix.det_diagonal, Real.exp_sum]
    push_cast
    rfl
  have hdet_one : (NormedSpace.exp X).det = ((1 : ℝ) : 𝕜) := by
    rw [cfc_log_exp, Matrix.det_sqrt_mul_star, h.prop, norm_one]
  have hre : Real.exp (∑ i : Fin N, hX.eigenvalues i) = 1 :=
    RCLike.ofReal_injective (hdet_exp.symm.trans hdet_one)
  have hsum0 : ∑ i : Fin N, hX.eigenvalues i = 0 :=
    Real.exp_injective (by rw [hre, Real.exp_zero])
  rw [htr, hsum0, RCLike.ofReal_zero]

/-- Symmetric-space logarithm `geoLog h ∈ SymLie 𝕜 N` (`\label{def:gs-gcg-geo}`). -/
@[expose]
def geoLog {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (h : Matrix.SpecialLinearGroup (Fin N) 𝕜) : SymLie 𝕜 N :=
  ⟨cfc Real.log (CFC.sqrt (h.1 * star h.1)),
    Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log _),
    cfc_log_trace h⟩

/-- Evaluation of `geoLog` at the identity (`\label{def:gs-gcg-geo}`). -/
@[scoped simp]
theorem geo_log_one {𝕜 : Type} [RCLike 𝕜] {N : ℕ} :
    geoLog (1 : Matrix.SpecialLinearGroup (Fin N) 𝕜) = 0 := by
  apply SymLie.ext
  change cfc Real.log (CFC.sqrt ((1 : Matrix (Fin N) (Fin N) 𝕜) * star 1)) = 0
  rw [star_one, Matrix.one_mul, CFC.sqrt_one]
  have h0 : (0 : Matrix (Fin N) (Fin N) 𝕜).IsHermitian := Matrix.isHermitian_zero
  simpa only [NormedSpace.exp_zero] using h0.cfc_log_exp

/-- Continuity of `geoLog` on `SL(N, 𝕜)` (`\label{def:gs-gcg-geo}`). -/
theorem geo_log_cont {𝕜 : Type} [RCLike 𝕜] {N : ℕ} :
    Continuous (fun h : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ (geoLog h).val) := by
  have h1 : Continuous (fun h : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ h.1 * star h.1) :=
    continuous_subtype_val.mul (continuous_star.comp continuous_subtype_val)
  have hsqrt : ContinuousOn (CFC.sqrt : Matrix (Fin N) (Fin N) 𝕜 → Matrix (Fin N) (Fin N) 𝕜)
      { P | P.PosDef } :=
    (Matrix.contDiffOn_sqrt (n := Fin N) (𝕜 := 𝕜) (k := (⊤ : ℕ∞))).continuousOn
  have hlog : ContinuousOn (cfc Real.log : Matrix (Fin N) (Fin N) 𝕜 → Matrix (Fin N) (Fin N) 𝕜)
      { P | P.PosDef } :=
    (Matrix.contDiffOn_cfc_log (n := Fin N) (𝕜 := 𝕜) (k := (⊤ : ℕ∞))).continuousOn
  have h2 : Continuous (fun h : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ CFC.sqrt (h.1 * star h.1)) :=
    hsqrt.comp_continuous h1 fun h ↦ posDef_mul_star h
  exact hlog.comp_continuous h2 fun h ↦
    Matrix.GeneralLinearGroup.posDef_sqrt_mul_star (Matrix.SpecialLinearGroup.toGL h)

private theorem contDiff_geoLog_entry {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (C : ℝ → Matrix.SpecialLinearGroup (Fin N) 𝕜)
    (hC : ∀ i j : Fin N, ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ (C t).1 i j))
    (i j : Fin N) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ (geoLog (C t)).val i j) := by
  let _ : NormedAlgebra ℝ (Matrix (Fin N) (Fin N) 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hC_mat : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ (C t).1) := by
    have hrew : (fun t : ℝ ↦ (C t).1) =
        fun t ↦ ∑ a : Fin N, ∑ b : Fin N, (C t).1 a b • Matrix.single a b (1 : 𝕜) :=
      funext fun t ↦ by
        ext p q
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
          mul_one, mul_zero]
        rw [Finset.sum_eq_single p, Finset.sum_eq_single q]
        · simp
        · intro b _ hbq
          simp [hbq]
        · intro h
          exact absurd (Finset.mem_univ _) h
        · intro a _ hap
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          simp [hap]
        · intro h
          exact absurd (Finset.mem_univ _) h
    rw [hrew]
    refine ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦ ?_
    let S : 𝕜 →L[ℝ] Matrix (Fin N) (Fin N) 𝕜 :=
      LinearMap.toContinuousLinearMap
        { toFun := fun z ↦ z • Matrix.single a b (1 : 𝕜)
          map_add' := fun z1 z2 ↦ add_smul z1 z2 _
          map_smul' := fun r z ↦ by
            change (r • z) • _ = r • (z • _)
            rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
              smul_eq_mul, smul_smul] }
    exact S.contDiff.comp (hC a b)
  have _ : FiniteDimensional ℝ (Matrix (Fin N) (Fin N) 𝕜) := Module.Finite.matrix
  have hstar : ContDiff ℝ (⊤ : ℕ∞) (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ star A) := by
    let T : Matrix (Fin N) (Fin N) 𝕜 →L[ℝ] Matrix (Fin N) (Fin N) 𝕜 :=
      LinearMap.toContinuousLinearMap
        { toFun := fun A ↦ star A
          map_add' := fun A B ↦ star_add A B
          map_smul' := fun r A ↦ by
            change star (r • A) = r • star A
            rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
              star_smul, RCLike.star_def, RCLike.conj_ofReal] }
    exact T.contDiff
  have hprod : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ (C t).1 * star (C t).1) :=
    hC_mat.mul (hstar.comp hC_mat)
  have hsqrt : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ CFC.sqrt ((C t).1 * star (C t).1)) :=
    ((Matrix.contDiffOn_sqrt (n := Fin N) (𝕜 := 𝕜) (k := (⊤ : ℕ∞))).restrict_scalars
      ℝ).comp_contDiff hprod fun t ↦ posDef_mul_star (C t)
  have hlog : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ (geoLog (C t)).val) :=
    ((Matrix.contDiffOn_cfc_log (n := Fin N) (𝕜 := 𝕜) (k := (⊤ : ℕ∞))).restrict_scalars
      ℝ).comp_contDiff hsqrt fun t ↦
        Matrix.GeneralLinearGroup.posDef_sqrt_mul_star (Matrix.SpecialLinearGroup.toGL (C t))
  let E : Matrix (Fin N) (Fin N) 𝕜 →L[ℝ] 𝕜 :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ A i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  exact E.contDiff.comp hlog

end L2Log

/-! ### 2. Geodesics, Cones, Maurer–Cartan Equations, and Boundary Pullbacks -/

section ConeGeom

open scoped Matrix.Norms.Operator

private theorem unit_mul_star {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {k : Matrix.SpecialLinearGroup (Fin N) 𝕜} (hk : k.1ᴴ * k.1 = 1) :
    k.1 * k.1ᴴ = 1 ∧ k⁻¹.1 = k.1ᴴ := by
  have hmul : k.1 * k⁻¹.1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hinv : k⁻¹.1 = k.1ᴴ := by
    calc k⁻¹.1 = (k.1ᴴ * k.1) * k⁻¹.1 := by rw [hk, Matrix.one_mul]
      _ = k.1ᴴ * (k.1 * k⁻¹.1) := Matrix.mul_assoc _ _ _
      _ = k.1ᴴ := by rw [hmul, Matrix.mul_one]
  exact ⟨hinv ▸ hmul, hinv⟩

/-- Right `K`-invariance of `geoLog` (`\label{def:gs-gcg-geo}`). -/
theorem geo_log_unit {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (h : Matrix.SpecialLinearGroup (Fin N) 𝕜)
    {k : Matrix.SpecialLinearGroup (Fin N) 𝕜} (hk : k.1ᴴ * k.1 = 1) :
    geoLog (h * k) = geoLog h := by
  apply SymLie.ext
  change cfc Real.log (CFC.sqrt ((h * k).1 * star (h * k).1)) =
    cfc Real.log (CFC.sqrt (h.1 * star h.1))
  have hk_mul : k.1 * k.1ᴴ = 1 := (unit_mul_star hk).1
  have heq : (h * k).1 * star (h * k).1 = h.1 * star h.1 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.star_eq_conjTranspose,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc k.1 k.1ᴴ h.1ᴴ, hk_mul, Matrix.one_mul]
  rw [heq]

/-- Symmetric-space geodesic `geoMap x y t = x * exp (t • geoLog (x⁻¹ * y))`
(`\label{def:gs-gcg-geo}`). -/
@[expose]
def geoMap {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (x y : Matrix.SpecialLinearGroup (Fin N) 𝕜) (t : ℝ) :
    Matrix.SpecialLinearGroup (Fin N) 𝕜 :=
  x * slExp (t • (geoLog (x⁻¹ * y)).val)
    (by rw [Matrix.trace_smul, (geoLog (x⁻¹ * y)).tr, smul_zero])

/-- Endpoint `t = 0` of `geoMap` (`\label{def:gs-gcg-geo}`). -/
@[scoped simp]
theorem geo_map_zero {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (x y : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    geoMap x y 0 = x := by
  unfold geoMap
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, slExp_val, zero_smul, NormedSpace.exp_zero, Matrix.mul_one]

/-- Constant geodesic when `x = y` (`\label{def:gs-gcg-geo}`). -/
@[scoped simp]
theorem geo_map_self {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (x : Matrix.SpecialLinearGroup (Fin N) 𝕜) (t : ℝ) :
    geoMap x x t = x := by
  unfold geoMap
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, slExp_val, inv_mul_cancel, geo_log_one, SymLie.val_zero,
    smul_zero, NormedSpace.exp_zero, Matrix.mul_one]

/-- Left `SL(N, 𝕜)`-equivariance of `geoMap` (`\label{def:gs-gcg-geo}`). -/
theorem geo_map_mul {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (g x y : Matrix.SpecialLinearGroup (Fin N) 𝕜) (t : ℝ) :
    geoMap (g * x) (g * y) t = g * geoMap x y t := by
  unfold geoMap
  have hinv : (g * x)⁻¹ * (g * y) = x⁻¹ * y := by
    rw [mul_inv_rev, mul_assoc, ← mul_assoc g⁻¹ g y, inv_mul_cancel, one_mul]
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mul_assoc, slExp_val, slExp_val, hinv]

/-- Exact right `K`-invariance of `geoMap` in the second slot (`\label{def:gs-gcg-geo}`). -/
theorem geo_map_unit {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (x y : Matrix.SpecialLinearGroup (Fin N) 𝕜)
    {k : Matrix.SpecialLinearGroup (Fin N) 𝕜} (hk : k.1ᴴ * k.1 = 1) (t : ℝ) :
    geoMap x (y * k) t = geoMap x y t := by
  unfold geoMap
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, slExp_val, slExp_val,
    ← mul_assoc x⁻¹ y k, geo_log_unit (x⁻¹ * y) hk]

/-- Endpoint `t = 1` of `geoMap` lands in the right `K`-coset `y K`
(`\label{def:gs-gcg-geo}`). -/
theorem geo_map_one {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (x y : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    ∃ k : Matrix.SpecialLinearGroup (Fin N) 𝕜, k.1ᴴ * k.1 = 1 ∧ geoMap x y 1 = y * k := by
  let h := x⁻¹ * y
  let U : Matrix.unitaryGroup (Fin N) 𝕜 := Units.polarUnitary (Matrix.SpecialLinearGroup.toGL h)
  have hU_det : (U : Matrix (Fin N) (Fin N) 𝕜).det = 1 :=
    Matrix.GeneralLinearGroup.det_polarUnitary_of_det_eq_one (Matrix.SpecialLinearGroup.toGL h)
      h.prop
  let uSL : Matrix.SpecialLinearGroup (Fin N) 𝕜 := ⟨U, hU_det⟩
  have hu_unit : uSL.1ᴴ * uSL.1 = 1 := by
    change star (U : Matrix (Fin N) (Fin N) 𝕜) * (U : Matrix (Fin N) (Fin N) 𝕜) = 1
    exact Unitary.star_mul_self_of_mem U.2
  have hu_inv_unit : uSL⁻¹.1ᴴ * uSL⁻¹.1 = 1 := by
    obtain ⟨hmul, hinv⟩ := unit_mul_star hu_unit
    rw [hinv, Matrix.conjTranspose_conjTranspose, hmul]
  refine ⟨uSL⁻¹, hu_inv_unit, ?_⟩
  have hPU : CFC.sqrt (h.1 * star h.1) * uSL.1 = h.1 :=
    Units.sqrt_mul_star_mul_polarUnitary (Matrix.SpecialLinearGroup.toGL h)
  have hP : CFC.sqrt (h.1 * star h.1) = h.1 * uSL⁻¹.1 := by
    calc CFC.sqrt (h.1 * star h.1)
        = CFC.sqrt (h.1 * star h.1) * (uSL.1 * uSL⁻¹.1) := by
            rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
              Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
      _ = (CFC.sqrt (h.1 * star h.1) * uSL.1) * uSL⁻¹.1 := (Matrix.mul_assoc _ _ _).symm
      _ = h.1 * uSL⁻¹.1 := by rw [hPU]
  ext i j
  change (x * slExp ((1 : ℝ) • (geoLog h).val) _).1 i j = (y * uSL⁻¹).1 i j
  rw [Matrix.SpecialLinearGroup.coe_mul, slExp_val, one_smul]
  have hexp : NormedSpace.exp (geoLog h).val = h.1 * uSL⁻¹.1 := by
    change NormedSpace.exp (cfc Real.log (CFC.sqrt (h.1 * star h.1))) = _
    rw [cfc_log_exp, hP]
  rw [hexp, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_left,
    Matrix.SpecialLinearGroup.coe_mul]

/-- Joint continuity of `geoMap` on `(SL(N, 𝕜) × SL(N, 𝕜)) × ℝ` (`\label{def:gs-gcg-geo}`). -/
theorem geo_map_cont {𝕜 : Type} [RCLike 𝕜] {N : ℕ} :
    Continuous (fun p : (Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜) × ℝ ↦ geoMap p.1.1 p.1.2 p.2) := by
  refine continuous_induced_rng.mpr ?_
  change Continuous (fun p : (Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
      Matrix.SpecialLinearGroup (Fin N) 𝕜) × ℝ ↦ (geoMap p.1.1 p.1.2 p.2).1)
  have hfun : (fun p : (Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
      Matrix.SpecialLinearGroup (Fin N) 𝕜) × ℝ ↦ (geoMap p.1.1 p.1.2 p.2).1) =
      fun p ↦ p.1.1.1 * NormedSpace.exp (p.2 • (geoLog (p.1.1⁻¹ * p.1.2)).val) :=
    funext fun p ↦ by rw [geoMap, Matrix.SpecialLinearGroup.coe_mul, slExp_val]
  rw [hfun]
  have hlog : Continuous (fun p : (Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
      Matrix.SpecialLinearGroup (Fin N) 𝕜) × ℝ ↦ (geoLog (p.1.1⁻¹ * p.1.2)).val) :=
    geo_log_cont.comp ((continuous_fst.comp continuous_fst).inv.mul
      (continuous_snd.comp continuous_fst))
  exact (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
    (NormedSpace.exp_continuous.comp (continuous_snd.smul hlog))

/-- Geodesic cone `coneMap x y z u v = geoMap x (geoMap y z v) u`
(`\label{thm:gs-gcg-mc}`). -/
@[expose]
def coneMap {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (x y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) (u v : ℝ) :
    Matrix.SpecialLinearGroup (Fin N) 𝕜 :=
  geoMap x (geoMap y z v) u

private theorem contDiff_of_entries {𝕜 : Type} [RCLike 𝕜] {N : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → Matrix (Fin N) (Fin N) 𝕜)
    (hF : ∀ i j : Fin N, ContDiff ℝ (⊤ : ℕ∞) (fun x : E ↦ F x i j)) :
    ContDiff ℝ (⊤ : ℕ∞) F := by
  have hrew : F = fun x ↦ ∑ a : Fin N, ∑ b : Fin N, F x a b • Matrix.single a b (1 : 𝕜) :=
    funext fun x ↦ by
      ext p q
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero]
      rw [Finset.sum_eq_single p, Finset.sum_eq_single q]
      · simp
      · intro b _ hbq
        simp [hbq]
      · intro h
        exact absurd (Finset.mem_univ _) h
      · intro a _ hap
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [hap]
      · intro h
        exact absurd (Finset.mem_univ _) h
  rw [hrew]
  refine ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦ ?_
  let S : 𝕜 →L[ℝ] Matrix (Fin N) (Fin N) 𝕜 :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ z • Matrix.single a b (1 : 𝕜)
        map_add' := fun z1 z2 ↦ add_smul z1 z2 _
        map_smul' := fun r z ↦ by
          change (r • z) • _ = r • (z • _)
          rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
            smul_eq_mul, smul_smul] }
  exact S.contDiff.comp (hF a b)

private theorem contDiff_entry_op {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (i j : Fin N) :
    ContDiff ℝ (⊤ : ℕ∞) (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ A i j) := by
  let L : Matrix (Fin N) (Fin N) 𝕜 →ₗ[ℝ] 𝕜 :=
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact (ContinuousLinearMap.mk L ((continuous_apply j).comp (continuous_apply i))).contDiff

private theorem contDiff_mat_exp {𝕜 : Type} [RCLike 𝕜] {N : ℕ} :
    ContDiff ℝ (⊤ : ℕ∞)
      (NormedSpace.exp : Matrix (Fin N) (Fin N) 𝕜 → Matrix (Fin N) (Fin N) 𝕜) :=
  contDiff_iff_contDiffAt.mpr fun A ↦ (NormedSpace.exp_analytic A).contDiffAt.of_le le_top

private theorem contDiff_cone_log {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (x y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ ↦ (geoLog (x⁻¹ * geoMap y z v)).val) := by
  have hC : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ ↦ (x⁻¹ * geoMap y z v).1) := by
    have hrew : (fun v : ℝ ↦ (x⁻¹ * geoMap y z v).1) =
        fun v ↦ (x⁻¹ * y).1 * NormedSpace.exp (v • (geoLog (y⁻¹ * z)).val) := funext fun v ↦ by
      rw [geoMap, ← mul_assoc, Matrix.SpecialLinearGroup.coe_mul, slExp_val]
    rw [hrew]
    exact contDiff_const.mul (contDiff_mat_exp.comp (contDiff_id.smul contDiff_const))
  refine contDiff_of_entries (fun v ↦ (geoLog (x⁻¹ * geoMap y z v)).val) fun i j ↦ ?_
  exact contDiff_geoLog_entry (fun v ↦ x⁻¹ * geoMap y z v)
    (fun a b ↦ (contDiff_entry_op a b).comp hC) i j

/-- Smoothness (`C^∞`) of `coneMap x y z` as a matrix function on `ℝ × ℝ`
(`\label{thm:gs-gcg-mc}`). -/
theorem cone_map_smooth {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (x y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ (coneMap x y z p.1 p.2).1) := by
  have hrew : (fun p : ℝ × ℝ ↦ (coneMap x y z p.1 p.2).1) =
      fun p ↦ x.1 * NormedSpace.exp (p.1 • (geoLog (x⁻¹ * geoMap y z p.2)).val) :=
    funext fun p ↦ by rw [coneMap, geoMap, Matrix.SpecialLinearGroup.coe_mul, slExp_val]
  rw [hrew]
  exact contDiff_const.mul
    (contDiff_mat_exp.comp (contDiff_fst.smul ((contDiff_cone_log x y z).comp contDiff_snd)))

/-- Smoothness (`C^∞`) of `(coneMap x y z)⁻¹` as a matrix function on `ℝ × ℝ`
(`\label{thm:gs-gcg-mc}`). -/
theorem cone_inv_smooth {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (x y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ (coneMap x y z p.1 p.2)⁻¹.1) := by
  have hrew : (fun p : ℝ × ℝ ↦ (coneMap x y z p.1 p.2)⁻¹.1) =
      fun p ↦ NormedSpace.exp ((-p.1) • (geoLog (x⁻¹ * geoMap y z p.2)).val) * x⁻¹.1 :=
    funext fun p ↦ by
      rw [coneMap, geoMap, mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, slExp_neg, slExp_val,
        ← neg_smul]
  rw [hrew]
  exact (contDiff_mat_exp.comp
    (contDiff_fst.neg.smul ((contDiff_cone_log x y z).comp contDiff_snd))).mul contDiff_const

/-- Left-invariant `u`-derivative `q⁻¹ ∂_u q = geoLog (x⁻¹ * geoMap y z v)` of `coneMap`
(`\label{thm:gs-gcg-mc}`). -/
@[expose]
def conePullU {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (x y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) (_ : ℝ) (v : ℝ) :
    Matrix (Fin N) (Fin N) 𝕜 :=
  (geoLog (x⁻¹ * geoMap y z v)).val

/-- Left-invariant `v`-derivative `q⁻¹ ∂_v q` of `coneMap` (`\label{thm:gs-gcg-mc}`). -/
@[expose]
def conePullV {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (x y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) (u v : ℝ) :
    Matrix (Fin N) (Fin N) 𝕜 :=
  (coneMap x y z u v)⁻¹.1 * deriv (fun s : ℝ ↦ (coneMap x y z u s).1) v

/-- `𝔭`-basis coordinate of `conePullU` (`\label{thm:gs-gcg-mc}`). -/
@[expose]
def coneSymU {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (x y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) (u v : ℝ)
    (a : Fin (Module.finrank ℝ (SymLie 𝕜 N))) : ℝ :=
  RCLike.re (conePullU x y z u v * (symBasis 𝕜 N a).val).trace

/-- `𝔭`-basis coordinate of `conePullV` (`\label{thm:gs-gcg-mc}`). -/
@[expose]
def coneSymV {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (x y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) (u v : ℝ)
    (a : Fin (Module.finrank ℝ (SymLie 𝕜 N))) : ℝ :=
  RCLike.re (conePullV x y z u v * (symBasis 𝕜 N a).val).trace

/-- `𝔨`-basis coordinate of `conePullV` (`\label{thm:gs-gcg-mc}`). -/
@[expose]
def coneSkewV {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (x y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) (u v : ℝ)
    (r : Fin (Module.finrank ℝ (SkewLie 𝕜 N))) : ℝ :=
  -RCLike.re (conePullV x y z u v * (skewBasis 𝕜 N r).val).trace

private theorem mat_top_eq {𝕜 : Type} [RCLike 𝕜] {N : ℕ} :
    @UniformSpace.toTopologicalSpace (Matrix (Fin N) (Fin N) 𝕜)
      (@PseudoMetricSpace.toUniformSpace _
        (@SeminormedRing.toPseudoMetricSpace _
          (@NormedRing.toSeminormedRing _ (Matrix.linftyOpNormedRing (n := Fin N) (α := 𝕜))))) =
    instTopologicalSpaceMatrix := by
  let t1 : TopologicalSpace (Matrix (Fin N) (Fin N) 𝕜) :=
    @UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
      (@SeminormedRing.toPseudoMetricSpace _
        (@NormedRing.toSeminormedRing _ (Matrix.linftyOpNormedRing (n := Fin N) (α := 𝕜)))))
  have hc1 : @Continuous _ _ t1 instTopologicalSpaceMatrix id := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    let L : Matrix (Fin N) (Fin N) 𝕜 →ₗ[ℝ] 𝕜 :=
      { toFun := fun A ↦ A i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact (L.mkContinuous 1 fun A ↦ by
      rw [one_mul]
      exact Matrix.norm_apply_le_linfty_opNorm A i j).continuous
  have hopen2 : ∀ s : Set (Matrix (Fin N) (Fin N) 𝕜),
      @IsOpen _ t1 s → @IsOpen _ instTopologicalSpaceMatrix s := fun s hs ↦ by
    refine (@isOpen_iff_mem_nhds _ instTopologicalSpaceMatrix s).mpr fun A hA ↦ ?_
    obtain ⟨ε, hε, hball⟩ := (@Metric.isOpen_iff _
      (Matrix.linftyOpNormedAddCommGroup (m := Fin N) (n := Fin N) (α := 𝕜)).toPseudoMetricSpace
      s).mp hs A hA
    let U : Set (Matrix (Fin N) (Fin N) 𝕜) :=
      ⋂ i : Fin N, ⋂ j : Fin N, (fun B : Matrix (Fin N) (Fin N) 𝕜 ↦ B i j) ⁻¹'
        Metric.ball (A i j) (ε / ((N : ℝ) + 1))
    have hU_open : @IsOpen _ instTopologicalSpaceMatrix U :=
      isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
        Metric.isOpen_ball.preimage ((continuous_apply j).comp (continuous_apply i))
    have hA_U : A ∈ U := by
      simp only [U, Set.mem_iInter, Set.mem_preimage, Metric.mem_ball, dist_self]
      intro _ _
      exact div_pos hε (by positivity)
    have hU_sub : U ⊆ s := fun B hB ↦ hball (by
      rw [Metric.mem_ball, dist_eq_norm, Matrix.linfty_opNorm_def]
      have hsup : ((Finset.univ : Finset (Fin N)).sup fun i : Fin N ↦
          ∑ j : Fin N, ‖(B - A) i j‖₊) < ⟨ε, hε.le⟩ := by
        refine (Finset.sup_lt_iff (show (0 : ℝ≥0) < ⟨ε, hε.le⟩ from hε)).mpr fun i _ ↦ ?_
        have hlt : ∑ j : Fin N, ‖(B - A) i j‖ < ε := by
          have he : ∀ j : Fin N, ‖(B - A) i j‖ < ε / ((N : ℝ) + 1) := fun j ↦ by
            have hj := Set.mem_iInter.mp (Set.mem_iInter.mp hB i) j
            simpa only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, Matrix.sub_apply] using hj
          calc ∑ j : Fin N, ‖(B - A) i j‖
              ≤ ∑ _j : Fin N, ε / ((N : ℝ) + 1) :=
                Finset.sum_le_sum fun j _ ↦ (he j).le
            _ = (N : ℝ) * (ε / ((N : ℝ) + 1)) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ < ((N : ℝ) + 1) * (ε / ((N : ℝ) + 1)) :=
                mul_lt_mul_of_pos_right (lt_add_one (N : ℝ)) (div_pos hε (by positivity))
            _ = ε := mul_div_cancel₀ ε (by positivity)
        refine NNReal.coe_lt_coe.mp ?_
        rw [NNReal.coe_sum]
        exact hlt
      exact_mod_cast hsup)
    exact Filter.mem_of_superset (hU_open.mem_nhds hA_U) hU_sub
  exact TopologicalSpace.ext (funext fun s ↦ propext ⟨fun hs ↦ hopen2 s hs,
    fun hs ↦ hc1.isOpen_preimage s hs⟩)

private theorem hasDerivAt_mul_exp_pi {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (B A : Matrix (Fin N) (Fin N) 𝕜) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ B * NormedSpace.exp (s • A))
      (B * (NormedSpace.exp (t • A) * A)) t := by
  have h := (hasDerivAt_exp_smul_const A t).const_mul B
  have htop : @UniformSpace.toTopologicalSpace (Matrix (Fin N) (Fin N) 𝕜)
      (@PseudoMetricSpace.toUniformSpace _
        (@SeminormedRing.toPseudoMetricSpace _
          (@NormedRing.toSeminormedRing _ (Matrix.linftyOpNormedRing (n := Fin N) (α := 𝕜))))) =
      instTopologicalSpaceMatrix := mat_top_eq
  have hexp : ∀ M : Matrix (Fin N) (Fin N) 𝕜,
      @NormedSpace.exp (Matrix (Fin N) (Fin N) 𝕜) _
        (@UniformSpace.toTopologicalSpace (Matrix (Fin N) (Fin N) 𝕜)
          (@PseudoMetricSpace.toUniformSpace _
            (@SeminormedRing.toPseudoMetricSpace _
              (@NormedRing.toSeminormedRing _
                (Matrix.linftyOpNormedRing (n := Fin N) (α := 𝕜)))))) _ M =
      NormedSpace.exp M := fun M ↦ by
    change @NormedSpace.exp (Matrix (Fin N) (Fin N) 𝕜) _ _ _ M =
      @NormedSpace.exp (Matrix (Fin N) (Fin N) 𝕜) _ instTopologicalSpaceMatrix _ M
    congr 1
  convert h using 1
  · exact htop.symm
  · ext s i j
    rw [hexp]
  · rw [hexp]

/-- Derivative of `u ↦ (coneMap x y z u v).1` equals `coneMap * conePullU`
(`\label{thm:gs-gcg-mc}`). -/
theorem cone_deriv_u {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (x y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) (u v : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (coneMap x y z s v).1)
      ((coneMap x y z u v).1 * conePullU x y z u v) u := by
  have hfun : (fun s : ℝ ↦ (coneMap x y z s v).1) =
      fun s ↦ x.1 * NormedSpace.exp (s • conePullU x y z u v) := funext fun s ↦ by
    rw [coneMap, geoMap, Matrix.SpecialLinearGroup.coe_mul, slExp_val, conePullU]
  rw [hfun]
  have hd := hasDerivAt_mul_exp_pi x.1 (conePullU x y z u v) u
  refine hd.congr_deriv ?_
  rw [coneMap, geoMap, Matrix.SpecialLinearGroup.coe_mul, slExp_val, conePullU, Matrix.mul_assoc]

/-- Derivative of `v ↦ (coneMap x y z u v).1` equals `coneMap * conePullV`
(`\label{thm:gs-gcg-mc}`). -/
theorem cone_deriv_v {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (x y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) (u v : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (coneMap x y z u s).1)
      ((coneMap x y z u v).1 * conePullV x y z u v) v := by
  have hd : DifferentiableAt ℝ (fun s : ℝ ↦ (coneMap x y z u s).1) v :=
    (((cone_map_smooth x y z).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp)).differentiableAt
  have hmul : (coneMap x y z u v).1 * (coneMap x y z u v)⁻¹.1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have heq : (coneMap x y z u v).1 * conePullV x y z u v =
      deriv (fun s : ℝ ↦ (coneMap x y z u s).1) v := by
    rw [conePullV, ← Matrix.mul_assoc, hmul, Matrix.one_mul]
  rw [heq]
  exact hd.hasDerivAt

private theorem trace_eq_zero_of_det_one {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {A : ℝ → Matrix.SpecialLinearGroup (Fin N) 𝕜} {A' : Matrix (Fin N) (Fin N) 𝕜} {t : ℝ}
    (hA : HasDerivAt (fun s : ℝ ↦ (A s).1) A' t) :
    ((A t)⁻¹.1 * A').trace = 0 := by
  let B : ℝ → Matrix (Fin N) (Fin N) 𝕜 := fun s ↦ (A t)⁻¹.1 * (A s).1
  let M : Matrix (Fin N) (Fin N) 𝕜 := (A t)⁻¹.1 * A'
  have hB : HasDerivAt B M t := hA.const_mul (A t)⁻¹.1
  have hBt : B t = 1 := by
    dsimp only [B]
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hdet : (fun s : ℝ ↦ (B s).det) = fun _ ↦ (1 : 𝕜) := funext fun s ↦ by
    dsimp only [B]
    rw [Matrix.det_mul, (A t)⁻¹.prop, (A s).prop, mul_one]
  have hentry : ∀ i j : Fin N, HasDerivAt (fun s : ℝ ↦ B s i j) (M i j) t := fun i j ↦ by
    let E : Matrix (Fin N) (Fin N) 𝕜 →L[ℝ] 𝕜 :=
      ContinuousLinearMap.mk
        { toFun := fun X ↦ X i j
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        ((continuous_apply j).comp (continuous_apply i))
    exact E.hasFDerivAt.comp_hasDerivAt t hB
  have hprod : ∀ σ : Equiv.Perm (Fin N),
      HasDerivAt (fun s : ℝ ↦ ∏ i : Fin N, B s (σ i) i)
        (if σ = 1 then M.trace else 0) t := fun σ ↦ by
    have hp := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin N)))
      (f := fun i s ↦ B s (σ i) i) (f' := fun i ↦ M (σ i) i) (x := t)
      (fun i _ ↦ hentry (σ i) i)
    refine hp.congr_deriv ?_
    by_cases hσ : σ = 1
    · simp only [hσ, ↓reduceIte, Equiv.Perm.coe_one, id_eq, hBt, Matrix.one_apply_eq,
        Finset.prod_const_one, one_smul]
      rfl
    · simp only [hσ, ↓reduceIte]
      have htwo : ∃ i j : Fin N, i ≠ j ∧ σ i ≠ i ∧ σ j ≠ j := by
        have hex : ∃ i : Fin N, σ i ≠ i := by
          by_contra hall
          push Not at hall
          exact hσ (Equiv.ext hall)
        obtain ⟨i, hi⟩ := hex
        refine ⟨i, σ i, hi.symm, hi, fun hfix ↦ hi (σ.injective hfix)⟩
      obtain ⟨i1, i2, h12, hσ1, hσ2⟩ := htwo
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hzero : ∏ j ∈ Finset.univ.erase i, B t (σ j) j = 0 := by
        by_cases hi : i = i1
        · refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi ▸ h12.symm,
            Finset.mem_univ i2⟩) ?_
          rw [hBt, Matrix.one_apply_ne hσ2]
        · refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ i1⟩) ?_
          rw [hBt, Matrix.one_apply_ne hσ1]
      rw [hzero, zero_smul]
  have hsum : HasDerivAt (fun s : ℝ ↦ (B s).det) M.trace t := by
    have hrew : (fun s : ℝ ↦ (B s).det) =
        fun s ↦ ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i, B s (σ i) i :=
      funext fun s ↦ by
        simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [hrew]
    have hs := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin N))))
      (A := fun σ s ↦ ((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i, B s (σ i) i)
      (A' := fun σ ↦ ((Equiv.Perm.sign σ : ℤ) : 𝕜) * (if σ = 1 then M.trace else 0))
      (fun σ _ ↦ (hprod σ).const_mul _)
    refine hs.congr_deriv ?_
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin N))]
    · simp
    · intro σ _ hσ
      simp [hσ]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hzero : HasDerivAt (fun s : ℝ ↦ (B s).det) 0 t := by
    rw [hdet]
    exact hasDerivAt_const t (1 : 𝕜)
  exact hsum.unique hzero

/-- Both `conePullU` and `conePullV` are traceless (`\label{thm:gs-gcg-mc}`). -/
theorem cone_pull_trace {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (x y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) (u v : ℝ) :
    (conePullU x y z u v).trace = 0 ∧ (conePullV x y z u v).trace = 0 := by
  refine ⟨(geoLog (x⁻¹ * geoMap y z v)).tr, ?_⟩
  have h := trace_eq_zero_of_det_one (cone_deriv_v x y z u v)
  have hmul : (coneMap x y z u v)⁻¹.1 * (coneMap x y z u v).1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  rwa [← Matrix.mul_assoc, hmul, Matrix.one_mul] at h

/-- Smoothness (`C^∞`) of `conePullU` and `conePullV` on `ℝ × ℝ`
(`\label{thm:gs-gcg-mc}`). -/
theorem cone_pull_smooth {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (x y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ conePullU x y z p.1 p.2) ∧
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ conePullV x y z p.1 p.2) := by
  refine ⟨(contDiff_cone_log x y z).comp contDiff_snd, ?_⟩
  have hQ := cone_map_smooth x y z
  have hderiv_v : (fun p : ℝ × ℝ ↦ deriv (fun s : ℝ ↦ (coneMap x y z p.1 s).1) p.2) =
      fun p ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ (coneMap x y z q.1 q.2).1) p (0, 1) := funext fun p ↦ by
    have hf : HasFDerivAt (fun q : ℝ × ℝ ↦ (coneMap x y z q.1 q.2).1)
        (fderiv ℝ (fun q : ℝ × ℝ ↦ (coneMap x y z q.1 q.2).1) p) p :=
      (hQ.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hc : HasDerivAt (fun s : ℝ ↦ (p.1, s)) ((0 : ℝ), (1 : ℝ)) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact (hf.comp_hasDerivAt p.2 hc).deriv
  have hdv_smooth : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦ deriv (fun s : ℝ ↦ (coneMap x y z p.1 s).1) p.2) := by
    rw [hderiv_v]
    exact (hQ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  exact (cone_inv_smooth x y z).mul hdv_smooth

/-- Derivative of `u ↦ (coneMap x y z u v)⁻¹.1` (`\label{thm:gs-gcg-mc}`). -/
theorem cone_inv_u {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (x y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) (u v : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (coneMap x y z s v)⁻¹.1)
      (-(conePullU x y z u v * (coneMap x y z u v)⁻¹.1)) u := by
  have hdQi : DifferentiableAt ℝ (fun s : ℝ ↦ (coneMap x y z s v)⁻¹.1) u :=
    (((cone_inv_smooth x y z).comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by simp)).differentiableAt
  have hprod : (fun s : ℝ ↦ (coneMap x y z s v)⁻¹.1 * (coneMap x y z s v).1) =
      fun _ ↦ (1 : Matrix (Fin N) (Fin N) 𝕜) := funext fun s ↦ by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  have h1 := hdQi.hasDerivAt.mul (cone_deriv_u x y z u v)
  have h0 : HasDerivAt (fun s : ℝ ↦ (coneMap x y z s v)⁻¹.1 * (coneMap x y z s v).1) 0 u := by
    rw [hprod]
    exact hasDerivAt_const u 1
  have heq := h1.unique h0
  have hmul1 : (coneMap x y z u v)⁻¹.1 * (coneMap x y z u v).1 = 1 := congrFun hprod u
  have hmul2 : (coneMap x y z u v).1 * (coneMap x y z u v)⁻¹.1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hsolve : deriv (fun s : ℝ ↦ (coneMap x y z s v)⁻¹.1) u =
      -(conePullU x y z u v * (coneMap x y z u v)⁻¹.1) := by
    have h2 := congrArg (fun M ↦ M * (coneMap x y z u v)⁻¹.1) heq
    rw [Matrix.add_mul, Matrix.zero_mul, Matrix.mul_assoc _ (coneMap x y z u v).1, hmul2,
      Matrix.mul_one, ← Matrix.mul_assoc (coneMap x y z u v)⁻¹.1 (coneMap x y z u v).1, hmul1,
      Matrix.one_mul] at h2
    exact eq_neg_of_add_eq_zero_left h2
  rw [← hsolve]
  exact hdQi.hasDerivAt

/-- Derivative of `v ↦ (coneMap x y z u v)⁻¹.1` (`\label{thm:gs-gcg-mc}`). -/
theorem cone_inv_v {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (x y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) (u v : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (coneMap x y z u s)⁻¹.1)
      (-(conePullV x y z u v * (coneMap x y z u v)⁻¹.1)) v := by
  have hdQi : DifferentiableAt ℝ (fun s : ℝ ↦ (coneMap x y z u s)⁻¹.1) v :=
    (((cone_inv_smooth x y z).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp)).differentiableAt
  have hprod : (fun s : ℝ ↦ (coneMap x y z u s)⁻¹.1 * (coneMap x y z u s).1) =
      fun _ ↦ (1 : Matrix (Fin N) (Fin N) 𝕜) := funext fun s ↦ by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  have h1 := hdQi.hasDerivAt.mul (cone_deriv_v x y z u v)
  have h0 : HasDerivAt (fun s : ℝ ↦ (coneMap x y z u s)⁻¹.1 * (coneMap x y z u s).1) 0 v := by
    rw [hprod]
    exact hasDerivAt_const v 1
  have heq := h1.unique h0
  have hmul1 : (coneMap x y z u v)⁻¹.1 * (coneMap x y z u v).1 = 1 := congrFun hprod v
  have hmul2 : (coneMap x y z u v).1 * (coneMap x y z u v)⁻¹.1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hsolve : deriv (fun s : ℝ ↦ (coneMap x y z u s)⁻¹.1) v =
      -(conePullV x y z u v * (coneMap x y z u v)⁻¹.1) := by
    have h2 := congrArg (fun M ↦ M * (coneMap x y z u v)⁻¹.1) heq
    rw [Matrix.add_mul, Matrix.zero_mul, Matrix.mul_assoc _ (coneMap x y z u v).1, hmul2,
      Matrix.mul_one, ← Matrix.mul_assoc (coneMap x y z u v)⁻¹.1 (coneMap x y z u v).1, hmul1,
      Matrix.one_mul] at h2
    exact eq_neg_of_add_eq_zero_left h2
  rw [← hsolve]
  exact hdQi.hasDerivAt

private theorem entry_clairaut {𝕜 : Type} [RCLike 𝕜] {f : ℝ × ℝ → 𝕜}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (u v : ℝ) :
    HasDerivAt (fun s : ℝ ↦ deriv (fun t : ℝ ↦ f (s, t)) v)
      (fderiv ℝ (fderiv ℝ f) (u, v) (1, 0) (0, 1)) u ∧
    HasDerivAt (fun t : ℝ ↦ deriv (fun s : ℝ ↦ f (s, t)) u)
      (fderiv ℝ (fderiv ℝ f) (u, v) (1, 0) (0, 1)) v := by
  have hdv : ∀ s : ℝ, deriv (fun t : ℝ ↦ f (s, t)) v = fderiv ℝ f (s, v) (0, 1) := fun s ↦ by
    have h1 := ((hf.differentiable (by simp)).differentiableAt (x := (s, v))).hasFDerivAt
    have hc : HasDerivAt (fun t : ℝ ↦ (s, t)) ((0 : ℝ), (1 : ℝ)) v :=
      (hasDerivAt_const v s).prodMk (hasDerivAt_id v)
    exact (h1.comp_hasDerivAt v hc).deriv
  have hdu : ∀ t : ℝ, deriv (fun s : ℝ ↦ f (s, t)) u = fderiv ℝ f (u, t) (1, 0) := fun t ↦ by
    have h1 := ((hf.differentiable (by simp)).differentiableAt (x := (u, t))).hasFDerivAt
    have hc : HasDerivAt (fun s : ℝ ↦ (s, t)) ((1 : ℝ), (0 : ℝ)) u :=
      (hasDerivAt_id u).prodMk (hasDerivAt_const u t)
    exact (h1.comp_hasDerivAt u hc).deriv
  have hdf := (((hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable
    (by simp)).differentiableAt (x := (u, v))).hasFDerivAt
  have hsym : fderiv ℝ (fderiv ℝ f) (u, v) (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ f) (u, v) (1, 0) (0, 1) :=
    ((hf.contDiffAt.isSymmSndFDerivAt (by simp)) (1, 0) (0, 1)).symm
  refine ⟨?_, ?_⟩
  · simp_rw [hdv]
    have hc : HasDerivAt (fun s : ℝ ↦ (s, v)) ((1 : ℝ), (0 : ℝ)) u :=
      (hasDerivAt_id u).prodMk (hasDerivAt_const u v)
    exact (ContinuousLinearMap.apply ℝ 𝕜 ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt u
      (hdf.comp_hasDerivAt u hc)
  · simp_rw [hdu]
    have hc : HasDerivAt (fun t : ℝ ↦ (u, t)) ((0 : ℝ), (1 : ℝ)) v :=
      (hasDerivAt_const v u).prodMk (hasDerivAt_id v)
    rw [← hsym]
    exact (ContinuousLinearMap.apply ℝ 𝕜 ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt v
      (hdf.comp_hasDerivAt v hc)

private theorem hasDerivAt_entry {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {F : ℝ → Matrix (Fin N) (Fin N) 𝕜} {F' : Matrix (Fin N) (Fin N) 𝕜} {t : ℝ}
    (hF : HasDerivAt F F' t) (i j : Fin N) :
    HasDerivAt (fun s : ℝ ↦ F s i j) (F' i j) t := by
  let E : Matrix (Fin N) (Fin N) 𝕜 →L[ℝ] 𝕜 :=
    ContinuousLinearMap.mk
      { toFun := fun X ↦ X i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      ((continuous_apply j).comp (continuous_apply i))
  exact E.hasFDerivAt.comp_hasDerivAt t hF

private theorem cone_pull_bracket {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (x y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) (u v : ℝ)
    (c : Fin (Module.finrank ℝ (SymLie 𝕜 N))) :
    deriv (fun s : ℝ ↦ coneSymV x y z s v c) u - deriv (fun s : ℝ ↦ coneSymU x y z u s c) v =
      RCLike.re ((conePullV x y z u v * conePullU x y z u v -
        conePullU x y z u v * conePullV x y z u v) * (symBasis 𝕜 N c).val).trace := by
  let q : Fin N → Fin N → ℝ × ℝ → 𝕜 := fun j k p ↦ (coneMap x y z p.1 p.2).1 j k
  have hq_sm : ∀ j k, ContDiff ℝ (⊤ : ℕ∞) (q j k) := fun j k ↦
    (contDiff_entry_op j k).comp (cone_map_smooth x y z)
  let Q2 : Matrix (Fin N) (Fin N) 𝕜 :=
    Matrix.of fun j k ↦ fderiv ℝ (fderiv ℝ (q j k)) (u, v) (1, 0) (0, 1)
  have hdv_q : ∀ s j k, deriv (fun t : ℝ ↦ q j k (s, t)) v =
      ((coneMap x y z s v).1 * conePullV x y z s v) j k := fun s j k ↦
    (hasDerivAt_entry (cone_deriv_v x y z s v) j k).deriv
  have hdu_q : ∀ t j k, deriv (fun s : ℝ ↦ q j k (s, t)) u =
      ((coneMap x y z u t).1 * conePullU x y z u t) j k := fun t j k ↦
    (hasDerivAt_entry (cone_deriv_u x y z u t) j k).deriv
  have hdu_Lv : ∀ i k, HasDerivAt (fun s : ℝ ↦ conePullV x y z s v i k)
      ((-(conePullU x y z u v * conePullV x y z u v) +
        (coneMap x y z u v)⁻¹.1 * Q2) i k) u := fun i k ↦ by
    have hfun : (fun s : ℝ ↦ conePullV x y z s v i k) =
        fun s ↦ ∑ j : Fin N, (coneMap x y z s v)⁻¹.1 i j * deriv (fun t ↦ q j k (s, t)) v :=
      funext fun s ↦ by
        simp_rw [hdv_q s]
        change conePullV x y z s v i k =
          ((coneMap x y z s v)⁻¹.1 * ((coneMap x y z s v).1 * conePullV x y z s v)) i k
        have hm : (coneMap x y z s v)⁻¹.1 * (coneMap x y z s v).1 = 1 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
            Matrix.SpecialLinearGroup.coe_one]
        rw [← Matrix.mul_assoc, hm, Matrix.one_mul]
    rw [hfun]
    have hs := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin N)))
      (fun j _ ↦ (hasDerivAt_entry (cone_inv_u x y z u v) i j).mul
        (entry_clairaut (hq_sm j k) u v).1)
    refine hs.congr_deriv ?_
    simp_rw [hdv_q u, Finset.sum_add_distrib]
    change (-(conePullU x y z u v * (coneMap x y z u v)⁻¹.1) *
        ((coneMap x y z u v).1 * conePullV x y z u v)) i k +
      ((coneMap x y z u v)⁻¹.1 * Q2) i k = _
    have hm : (coneMap x y z u v)⁻¹.1 * (coneMap x y z u v).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    rw [Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (coneMap x y z u v)⁻¹.1, hm,
      Matrix.one_mul]
    rfl
  have hdv_Lu : ∀ i k, HasDerivAt (fun t : ℝ ↦ conePullU x y z u t i k)
      ((-(conePullV x y z u v * conePullU x y z u v) +
        (coneMap x y z u v)⁻¹.1 * Q2) i k) v := fun i k ↦ by
    have hfun : (fun t : ℝ ↦ conePullU x y z u t i k) =
        fun t ↦ ∑ j : Fin N, (coneMap x y z u t)⁻¹.1 i j * deriv (fun s ↦ q j k (s, t)) u :=
      funext fun t ↦ by
        simp_rw [hdu_q t]
        change conePullU x y z u t i k =
          ((coneMap x y z u t)⁻¹.1 * ((coneMap x y z u t).1 * conePullU x y z u t)) i k
        have hm : (coneMap x y z u t)⁻¹.1 * (coneMap x y z u t).1 = 1 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
            Matrix.SpecialLinearGroup.coe_one]
        rw [← Matrix.mul_assoc, hm, Matrix.one_mul]
    rw [hfun]
    have hs := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin N)))
      (fun j _ ↦ (hasDerivAt_entry (cone_inv_v x y z u v) i j).mul
        (entry_clairaut (hq_sm j k) u v).2)
    refine hs.congr_deriv ?_
    simp_rw [hdu_q v, Finset.sum_add_distrib]
    change (-(conePullV x y z u v * (coneMap x y z u v)⁻¹.1) *
        ((coneMap x y z u v).1 * conePullU x y z u v)) i k +
      ((coneMap x y z u v)⁻¹.1 * Q2) i k = _
    have hm : (coneMap x y z u v)⁻¹.1 * (coneMap x y z u v).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    rw [Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (coneMap x y z u v)⁻¹.1, hm,
      Matrix.one_mul]
    rfl
  have htr_d : ∀ {F : ℝ → Matrix (Fin N) (Fin N) 𝕜} {F' : Matrix (Fin N) (Fin N) 𝕜} {t : ℝ},
      (∀ i k, HasDerivAt (fun s ↦ F s i k) (F' i k) t) →
      deriv (fun s ↦ RCLike.re (F s * (symBasis 𝕜 N c).val).trace) t =
        RCLike.re (F' * (symBasis 𝕜 N c).val).trace := fun {F F' t} hF ↦ by
    have ht : HasDerivAt (fun s ↦ (F s * (symBasis 𝕜 N c).val).trace)
        (F' * (symBasis 𝕜 N c).val).trace t := by
      have hrew : (fun s ↦ (F s * (symBasis 𝕜 N c).val).trace) =
          fun s ↦ ∑ i : Fin N, ∑ k : Fin N, F s i k * (symBasis 𝕜 N c).val k i :=
        funext fun s ↦ rfl
      rw [hrew]
      exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun k _ ↦
        (hF i k).mul_const ((symBasis 𝕜 N c).val k i)
    exact ((RCLike.reCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt t ht).deriv
  have h1 : deriv (fun s : ℝ ↦ coneSymV x y z s v c) u =
      RCLike.re ((-(conePullU x y z u v * conePullV x y z u v) +
        (coneMap x y z u v)⁻¹.1 * Q2) * (symBasis 𝕜 N c).val).trace := htr_d hdu_Lv
  have h2 : deriv (fun s : ℝ ↦ coneSymU x y z u s c) v =
      RCLike.re ((-(conePullV x y z u v * conePullU x y z u v) +
        (coneMap x y z u v)⁻¹.1 * Q2) * (symBasis 𝕜 N c).val).trace := htr_d hdv_Lu
  rw [h1, h2, ← map_sub, ← Matrix.trace_sub, ← Matrix.sub_mul]
  congr 3
  abel

/-- **Maurer–Cartan identity** for the geodesic cone `coneMap x y z` in Cartan coordinates
(`\label{thm:gs-gcg-mc}`). -/
theorem cone_maurer_cartan {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (x y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) (u v : ℝ)
    (c : Fin (Module.finrank ℝ (SymLie 𝕜 N))) :
    deriv (fun s : ℝ ↦ coneSymV x y z s v c) u - deriv (fun s : ℝ ↦ coneSymU x y z u s c) v =
      ∑ r : Fin (Module.finrank ℝ (SkewLie 𝕜 N)),
        ∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
          coneSkewV x y z u v r * coneSymU x y z u v a * structConst 𝕜 N r a c := by
  rw [cone_pull_bracket]
  let proj : Matrix (Fin N) (Fin N) 𝕜 →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ RCLike.re (M * (symBasis 𝕜 N c).val).trace
      map_add' := fun M1 M2 ↦ by rw [Matrix.add_mul, Matrix.trace_add, map_add]
      map_smul' := fun r M ↦ by
        rw [Matrix.smul_mul, Matrix.trace_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜),
          smul_eq_mul, RCLike.re_ofReal_mul]
        rfl }
  change proj _ = _
  have htr_v := (cone_pull_trace x y z u v).2
  have hcd_v := cartan_decomp (conePullV x y z u v) htr_v
  have hcd_u : conePullU x y z u v =
      ∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)), coneSymU x y z u v a • (symBasis 𝕜 N a).val := by
    have hs := congrArg SymLie.toMat ((symBasis 𝕜 N).sum_repr' (geoLog (x⁻¹ * geoMap y z v)))
    rw [map_sum] at hs
    change _ = conePullU x y z u v at hs
    rw [← hs]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, real_inner_comm]
    rfl
  have hbr : conePullV x y z u v * conePullU x y z u v -
      conePullU x y z u v * conePullV x y z u v =
      (∑ b, ∑ a, (coneSymV x y z u v b * coneSymU x y z u v a) •
        (bracketPP (symBasis 𝕜 N b) (symBasis 𝕜 N a)).val) +
      (∑ r, ∑ a, (coneSkewV x y z u v r * coneSymU x y z u v a) •
        (bracketKP (skewBasis 𝕜 N r) (symBasis 𝕜 N a)).val) := by
    conv_lhs => rw [hcd_v, hcd_u]
    have hmul_sum : ∀ {ι₁ ι₂ : Type} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
        (c₁ : ι₁ → ℝ) (c₂ : ι₂ → ℝ) (A : ι₁ → Matrix (Fin N) (Fin N) 𝕜)
        (B : ι₂ → Matrix (Fin N) (Fin N) 𝕜),
        (∑ i ∈ s₁, c₁ i • A i) * (∑ j ∈ s₂, c₂ j • B j) -
        (∑ j ∈ s₂, c₂ j • B j) * (∑ i ∈ s₁, c₁ i • A i) =
        ∑ i ∈ s₁, ∑ j ∈ s₂, (c₁ i * c₂ j) • (A i * B j - B j * A i) := fun s₁ s₂ c₁ c₂ A B ↦ by
      rw [Finset.sum_mul, Finset.mul_sum]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        smul_smul, mul_comm (c₂ j), ← smul_sub]
    rw [Matrix.add_mul, Matrix.mul_add]
    have hrearr : ∀ P1 P2 Q1 Q2 : Matrix (Fin N) (Fin N) 𝕜,
        (P1 + P2) - (Q1 + Q2) = (P1 - Q1) + (P2 - Q2) := fun _ _ _ _ ↦ by abel
    rw [hrearr, hmul_sum, hmul_sum]
    rfl
  rw [hbr, map_add, map_sum, map_sum]
  have hzero_pp : ∀ b a,
      proj ((bracketPP (symBasis 𝕜 N b) (symBasis 𝕜 N a)).val) = 0 := fun b a ↦ by
    change RCLike.re ((bracketPP (symBasis 𝕜 N b) (symBasis 𝕜 N a)).val *
      (symBasis 𝕜 N c).val).trace = 0
    have hs : ((bracketPP (symBasis 𝕜 N b) (symBasis 𝕜 N a)).val * (symBasis 𝕜 N c).val).trace =
        -star ((bracketPP (symBasis 𝕜 N b) (symBasis 𝕜 N a)).val * (symBasis 𝕜 N c).val).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (symBasis 𝕜 N c).herm.eq,
        (bracketPP (symBasis 𝕜 N b) (symBasis 𝕜 N a)).skew, Matrix.mul_neg, Matrix.trace_neg,
        neg_neg, Matrix.trace_mul_comm]
    have hre := congrArg RCLike.re hs
    rw [map_neg, RCLike.star_def, RCLike.conj_re] at hre
    linarith
  have hsum_zero : ∑ b, proj (∑ a, (coneSymV x y z u v b * coneSymU x y z u v a) •
      (bracketPP (symBasis 𝕜 N b) (symBasis 𝕜 N a)).val) = 0 := by
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [map_smul, hzero_pp b a, smul_zero]
  rw [hsum_zero, zero_add]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  rfl

/-- Boundary `u = 0`: `coneMap` is constant `x`, and `conePullV` and `coneSymV` vanish
(`\label{thm:gs-gcg-mc}`). -/
theorem cone_u_zero {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (x y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) (v : ℝ) :
    coneMap x y z 0 v = x ∧ conePullV x y z 0 v = 0 ∧
      ∀ a, coneSymV x y z 0 v a = 0 := by
  have h0 : ∀ s : ℝ, coneMap x y z 0 s = x := fun s ↦ geo_map_zero x (geoMap y z s)
  have hdv : deriv (fun s : ℝ ↦ (coneMap x y z 0 s).1) v = 0 := by
    have hc : (fun s : ℝ ↦ (coneMap x y z 0 s).1) = fun _ ↦ x.1 := funext fun s ↦ by rw [h0 s]
    rw [hc]
    exact deriv_const v x.1
  have hpv : conePullV x y z 0 v = 0 := by
    rw [conePullV, hdv, Matrix.mul_zero]
  refine ⟨h0 v, hpv, fun a ↦ ?_⟩
  rw [coneSymV, hpv, Matrix.zero_mul, Matrix.trace_zero, map_zero]

/-- Boundary `v = 0`: `coneMap x y z u 0 = geoMap x y u` (`\label{thm:gs-gcg-mc}`). -/
theorem cone_v_zero {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (x y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) (u : ℝ) :
    coneMap x y z u 0 = geoMap x y u ∧ conePullU x y z u 0 = (geoLog (x⁻¹ * y)).val := by
  refine ⟨?_, ?_⟩
  · rw [coneMap, geo_map_zero]
  · rw [conePullU, geo_map_zero]

/-- Boundary `v = 1`: `coneMap x y z u 1 = geoMap x z u` (`\label{thm:gs-gcg-mc}`). -/
theorem cone_v_one {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (x y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) (u : ℝ) :
    coneMap x y z u 1 = geoMap x z u ∧ conePullU x y z u 1 = (geoLog (x⁻¹ * z)).val := by
  obtain ⟨k, hk, h1⟩ := geo_map_one y z
  refine ⟨?_, ?_⟩
  · rw [coneMap, h1, geo_map_unit x z hk u]
  · rw [conePullU, h1, ← mul_assoc, geo_log_unit (x⁻¹ * z) hk]

/-- Unitary gauge factor along the `u = 1` boundary edge of `coneMap`
(`\label{thm:gs-gcg-mc}`). -/
@[expose]
def coneUnit {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (x y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) (v : ℝ) :
    Matrix.SpecialLinearGroup (Fin N) 𝕜 :=
  (geoMap y z v)⁻¹ * coneMap x y z 1 v

/-- Boundary `u = 1`: `coneUnit x y z v` is unitary and `coneMap = geoMap * coneUnit`
(`\label{thm:gs-gcg-mc}`). -/
theorem cone_u_one {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (x y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) (v : ℝ) :
    (coneUnit x y z v).1ᴴ * (coneUnit x y z v).1 = 1 ∧
      coneMap x y z 1 v = geoMap y z v * coneUnit x y z v := by
  obtain ⟨k, hk, h1⟩ := geo_map_one x (geoMap y z v)
  have hku : coneUnit x y z v = k := by
    rw [coneUnit, coneMap, h1, inv_mul_cancel_left]
  exact ⟨hku ▸ hk, by rw [coneUnit, mul_inv_cancel_left]⟩

/-- Boundary `u = 1` pullback in Cartan coordinates (`\label{thm:gs-gcg-mc}`). -/
theorem cone_sym_one {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (x y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) (v : ℝ)
    (b : Fin (Module.finrank ℝ (SymLie 𝕜 N))) :
    coneSymV x y z 1 v b =
      ∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        inner ℝ (geoLog (y⁻¹ * z)) (symBasis 𝕜 N a) *
          conjMat (coneUnit x y z v) (cone_u_one x y z v).1 b a := by
  let Y := (geoLog (y⁻¹ * z)).val
  have hg_inv_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ (geoMap y z s)⁻¹.1) := by
    have hfun : (fun s : ℝ ↦ (geoMap y z s)⁻¹.1) = fun s ↦ NormedSpace.exp ((-s) • Y) * y⁻¹.1 :=
      funext fun s ↦ by
        rw [geoMap, mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, slExp_neg, slExp_val,
          ← neg_smul]
    rw [hfun]
    exact (contDiff_mat_exp.comp (contDiff_id.neg.smul contDiff_const)).mul contDiff_const
  have hk_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ (coneUnit x y z s).1) := by
    have hfun : (fun s : ℝ ↦ (coneUnit x y z s).1) =
        fun s ↦ (geoMap y z s)⁻¹.1 * (coneMap x y z 1 s).1 :=
      funext fun s ↦ by rw [coneUnit, Matrix.SpecialLinearGroup.coe_mul]
    rw [hfun]
    exact hg_inv_smooth.mul ((cone_map_smooth x y z).comp (contDiff_const.prodMk contDiff_id))
  have hdg : HasDerivAt (fun s : ℝ ↦ (geoMap y z s).1) ((geoMap y z v).1 * Y) v := by
    have hfun : (fun s : ℝ ↦ (geoMap y z s).1) = fun s ↦ y.1 * NormedSpace.exp (s • Y) :=
      funext fun s ↦ by rw [geoMap, Matrix.SpecialLinearGroup.coe_mul, slExp_val]
    rw [hfun]
    refine (hasDerivAt_mul_exp_pi y.1 Y v).congr_deriv ?_
    rw [geoMap, Matrix.SpecialLinearGroup.coe_mul, slExp_val, Matrix.mul_assoc]
  have hdk : DifferentiableAt ℝ (fun s : ℝ ↦ (coneUnit x y z s).1) v :=
    (hk_smooth.differentiable (by simp)).differentiableAt
  have hprod : (fun s : ℝ ↦ (coneMap x y z 1 s).1) =
      fun s ↦ (geoMap y z s).1 * (coneUnit x y z s).1 := funext fun s ↦ by
    rw [(cone_u_one x y z s).2, Matrix.SpecialLinearGroup.coe_mul]
  have hdq : HasDerivAt (fun s : ℝ ↦ (coneMap x y z 1 s).1)
      ((geoMap y z v).1 * Y * (coneUnit x y z v).1 +
        (geoMap y z v).1 * deriv (fun s : ℝ ↦ (coneUnit x y z s).1) v) v := by
    rw [hprod]
    exact hdg.mul hdk.hasDerivAt
  have hpull : conePullV x y z 1 v =
      (coneUnit x y z v)⁻¹.1 * Y * (coneUnit x y z v).1 +
      (coneUnit x y z v)⁻¹.1 * deriv (fun s : ℝ ↦ (coneUnit x y z s).1) v := by
    have huniq := (cone_deriv_v x y z 1 v).unique hdq
    have hmul_c : (coneMap x y z 1 v)⁻¹.1 * (coneMap x y z 1 v).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have hleft := congrArg (fun M ↦ (coneMap x y z 1 v)⁻¹.1 * M) huniq
    rw [← Matrix.mul_assoc, hmul_c, Matrix.one_mul, (cone_u_one x y z v).2, mul_inv_rev,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_add] at hleft
    rw [hleft]
    have hgi : (geoMap y z v)⁻¹.1 * (geoMap y z v).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    congr 1
    · calc (coneUnit x y z v)⁻¹.1 * (geoMap y z v)⁻¹.1 *
            ((geoMap y z v).1 * Y * (coneUnit x y z v).1)
          = (coneUnit x y z v)⁻¹.1 * ((geoMap y z v)⁻¹.1 * (geoMap y z v).1) * Y *
              (coneUnit x y z v).1 := by simp only [Matrix.mul_assoc]
        _ = (coneUnit x y z v)⁻¹.1 * Y * (coneUnit x y z v).1 := by rw [hgi, Matrix.mul_one]
    · calc (coneUnit x y z v)⁻¹.1 * (geoMap y z v)⁻¹.1 *
            ((geoMap y z v).1 * deriv (fun s : ℝ ↦ (coneUnit x y z s).1) v)
          = (coneUnit x y z v)⁻¹.1 * ((geoMap y z v)⁻¹.1 * (geoMap y z v).1) *
              deriv (fun s : ℝ ↦ (coneUnit x y z s).1) v := by simp only [Matrix.mul_assoc]
        _ = (coneUnit x y z v)⁻¹.1 * deriv (fun s : ℝ ↦ (coneUnit x y z s).1) v := by
            rw [hgi, Matrix.mul_one]
  let k := coneUnit x y z v
  have hk : k.1ᴴ * k.1 = 1 := (cone_u_one x y z v).1
  have hk_inv : k⁻¹.1 = k.1ᴴ := (unit_mul_star hk).2
  have hskew : (k⁻¹.1 * deriv (fun s : ℝ ↦ (coneUnit x y z s).1) v)ᴴ =
      -(k⁻¹.1 * deriv (fun s : ℝ ↦ (coneUnit x y z s).1) v) := by
    have _ : FiniteDimensional ℝ (Matrix (Fin N) (Fin N) 𝕜) := Module.Finite.matrix
    let T : Matrix (Fin N) (Fin N) 𝕜 →L[ℝ] Matrix (Fin N) (Fin N) 𝕜 :=
      LinearMap.toContinuousLinearMap
        { toFun := fun A ↦ Aᴴ
          map_add' := fun A B ↦ Matrix.conjTranspose_add A B
          map_smul' := fun r A ↦ by
            change (r • A)ᴴ = r • Aᴴ
            rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
              Matrix.conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal] }
    have hd_star : HasDerivAt (fun s : ℝ ↦ (coneUnit x y z s).1ᴴ)
        (deriv (fun s : ℝ ↦ (coneUnit x y z s).1) v)ᴴ v :=
      T.hasFDerivAt.comp_hasDerivAt v hdk.hasDerivAt
    have hconst : (fun s : ℝ ↦ (coneUnit x y z s).1ᴴ * (coneUnit x y z s).1) = fun _ ↦ 1 :=
      funext fun s ↦ (cone_u_one x y z s).1
    have h0 : HasDerivAt (fun s : ℝ ↦ (coneUnit x y z s).1ᴴ * (coneUnit x y z s).1) 0 v := by
      rw [hconst]
      exact hasDerivAt_const v 1
    have heq := (hd_star.mul hdk.hasDerivAt).unique h0
    rw [Matrix.conjTranspose_mul, hk_inv, Matrix.conjTranspose_conjTranspose]
    exact eq_neg_of_add_eq_zero_left heq
  have hzero_sk : RCLike.re ((k⁻¹.1 * deriv (fun s : ℝ ↦ (coneUnit x y z s).1) v) *
      (symBasis 𝕜 N b).val).trace = 0 := by
    have hs : ((k⁻¹.1 * deriv (fun s : ℝ ↦ (coneUnit x y z s).1) v) * (symBasis 𝕜 N b).val).trace =
        -star ((k⁻¹.1 * deriv (fun s : ℝ ↦ (coneUnit x y z s).1) v) *
          (symBasis 𝕜 N b).val).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (symBasis 𝕜 N b).herm.eq,
        hskew, Matrix.mul_neg, Matrix.trace_neg, neg_neg, Matrix.trace_mul_comm]
    have hre := congrArg RCLike.re hs
    rw [map_neg, RCLike.star_def, RCLike.conj_re] at hre
    linarith
  rw [coneSymV, hpull, Matrix.add_mul, Matrix.trace_add, map_add, hzero_sk, add_zero, hk_inv]
  have hconj : RCLike.re (k.1ᴴ * Y * k.1 * (symBasis 𝕜 N b).val).trace =
      inner ℝ (geoLog (y⁻¹ * z)) (conjSym k hk (symBasis 𝕜 N b)) := by
    simp only [SymLie.inner_def, conjSym_val, Y]
    rw [Matrix.trace_mul_comm (k.1ᴴ * (geoLog (y⁻¹ * z)).val * k.1) (symBasis 𝕜 N b).val]
    have ha : (symBasis 𝕜 N b).val * (k.1ᴴ * (geoLog (y⁻¹ * z)).val * k.1) =
        ((symBasis 𝕜 N b).val * k.1ᴴ * (geoLog (y⁻¹ * z)).val) * k.1 := by
      simp only [Matrix.mul_assoc]
    rw [ha, Matrix.trace_mul_comm]
    have hb : k.1 * ((symBasis 𝕜 N b).val * k.1ᴴ * (geoLog (y⁻¹ * z)).val) =
        (k.1 * (symBasis 𝕜 N b).val * k.1ᴴ) * (geoLog (y⁻¹ * z)).val := by
      simp only [Matrix.mul_assoc]
    rw [hb, Matrix.trace_mul_comm]
  rw [hconj]
  have hparse := (symBasis 𝕜 N).sum_inner_mul_inner (geoLog (y⁻¹ * z))
    (conjSym k hk (symBasis 𝕜 N b))
  rw [← hparse]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [conj_mat_def]
  congr 1
  exact real_inner_comm _ _

end ConeGeom

/-- Ground realization exercising `geo_log_one`, `geo_map_zero`, `geo_map_self`, and `cone_u_zero`
at `N = 3` (`\label{prop:gs-gcg-ground}`). -/
theorem ground_geodesic_cone :
    geoLog (1 : Matrix.SpecialLinearGroup (Fin 3) ℝ) = 0 ∧
    geoMap (1 : Matrix.SpecialLinearGroup (Fin 3) ℝ) 1 0 = 1 ∧
    coneMap (1 : Matrix.SpecialLinearGroup (Fin 3) ℝ) 1 1 0 0 = 1 := by
  exact ⟨geo_log_one, geo_map_zero 1 1, (cone_u_zero 1 1 1 0).1⟩

end PaperLib.Algebra.KTheory.GarlandSiegel.GeodesicConeGeometry
