/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Topology.Instances.Matrix

/-!
# Matrix-Weighted $L^2_W([a, b])$ Hilbert Space

This module constructs the complex Hilbert space `PaperLib.MeasureTheory.MatrixWeightedL2`
modeling $L^2_W([a, b]; \mathbb{C}^M)$ for a matrix weight $W : \mathbb{R} \to M_M(\mathbb{C})$ on
a bounded interval $[a, b] \subset \mathbb{R}$ that is entrywise integrable on $[a, b]$ and
almost-everywhere positive definite with respect to `volume.restrict (Set.Icc a b)`.

An element $f \in L^2_W([a, b])$ is represented by an almost-everywhere equivalence class
`toFun : AEEqFun ℝ (EuclideanSpace ℂ (Fin M)) (volume.restrict (Icc a b))` such that
$t \mapsto W(t)^{1/2} f(t)$ lies in $L^2([a, b]; \mathbb{C}^M)$, where $W(t)^{1/2}$ is the
continuous-functional-calculus square root `CFC.sqrt (W t)`. By working with entrywise
integrability, no global scoped matrix norm is fixed in the public interface.

## Main declarations

* `PaperLib.MeasureTheory.memMatrixWeightedL2_iff_integrable`: characterizes
  $W^{1/2} f \in L^2([a, b])$ as `AEStronglyMeasurable f (volume.restrict (Icc a b))` together with
  `IntegrableOn (fun t ↦ ⟪f t, (W t).toEuclideanLin (f t)⟫_ℂ) (Icc a b)`.
* `PaperLib.MeasureTheory.MatrixWeightedL2`: the matrix-weighted $L^2_W([a, b])$ space, equipped
  with `CoeFun` coercion to `ℝ → EuclideanSpace ℂ (Fin M)`, `@[ext]` extensionality
  `MatrixWeightedL2.ext_ae`, `AddCommGroup`, `Module ℂ`, `Inner ℂ`, `NormedAddCommGroup`,
  `InnerProductSpace ℂ`, `CompleteSpace`, and `SeparableSpace`.
* `PaperLib.MeasureTheory.MatrixWeightedL2.toLp`: canonical `LinearIsometryEquiv` onto
  `Lp (EuclideanSpace ℂ (Fin M)) 2 (volume.restrict (Icc a b))`, with `@[simp, grind =]`
  evaluation and integral identities `toLp_apply`, `inner_eq_integral`, and
  `norm_sq_eq_integral`, plus `coeFn_*` congruence lemmas.
* `PaperLib.MeasureTheory.MatrixWeightedL2.mkOfMemWeightedL2`,
  `PaperLib.MeasureTheory.MatrixWeightedL2.mkOfMemWeightedL2_congr_ae`,
  `PaperLib.MeasureTheory.MatrixWeightedL2.ofContinuousOn`,
  `PaperLib.MeasureTheory.MatrixWeightedL2.ofContinuousOn_ae_eq`,
  `PaperLib.MeasureTheory.MatrixWeightedL2.ofContinuousOn_zero`,
  `PaperLib.MeasureTheory.MatrixWeightedL2.ofContinuousOn_add`,
  `PaperLib.MeasureTheory.MatrixWeightedL2.ofContinuousOn_neg`,
  `PaperLib.MeasureTheory.MatrixWeightedL2.ofContinuousOn_sub`,
  `PaperLib.MeasureTheory.MatrixWeightedL2.ofContinuousOn_smul`,
  `PaperLib.MeasureTheory.MatrixWeightedL2.ofContinuousOn_injective`, and
  `PaperLib.MeasureTheory.MatrixWeightedL2.integrableOn_mulVec_of_mem`.
* `PaperLib.MeasureTheory.matrixWeightedL2_diag_witness_fin_two` and
  `PaperLib.MeasureTheory.not_memMatrixWeightedL2_inv_fin_two`: concrete positive and negative
  witnesses.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder

namespace PaperLib.MeasureTheory

section Helpers

variable {M : ℕ}

private lemma posDef_iff_isHermitian_re_dotProduct {A : Matrix (Fin M) (Fin M) ℂ} :
    A.PosDef ↔ A.IsHermitian ∧ ∀ x : Fin M → ℂ, x ≠ 0 → 0 < Complex.re (star x ⬝ᵥ A *ᵥ x) := by
  refine ⟨fun hA ↦ ⟨hA.isHermitian, fun x hx ↦ hA.re_dotProduct_pos hx⟩, fun ⟨hAH, hpos⟩ ↦ ?_⟩
  exact Matrix.PosDef.of_dotProduct_mulVec_pos hAH fun x hx ↦
    RCLike.pos_iff.mpr ⟨hpos x hx, hAH.im_star_dotProduct_mulVec_self x⟩

private lemma measurableSet_posDef :
    MeasurableSet {A : Matrix (Fin M) (Fin M) ℂ | A.PosDef} := by
  have heq : {A : Matrix (Fin M) (Fin M) ℂ | A.PosDef} =
      {A : Matrix (Fin M) (Fin M) ℂ | A.IsHermitian} ∩
        {A : Matrix (Fin M) (Fin M) ℂ |
          ∀ x : Fin M → ℂ, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ A *ᵥ x)} := by
    ext A
    exact posDef_iff_isHermitian_re_dotProduct
  rw [heq]
  have hHerm : IsClosed {A : Matrix (Fin M) (Fin M) ℂ | A.IsHermitian} :=
    isClosed_eq continuous_id.matrix_conjTranspose continuous_id
  exact hHerm.measurableSet.inter
    (TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := Fin M) (𝕜 := ℂ)).measurableSet

private lemma inner_cfcSqrt_toEuclideanLin {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.PosSemidef)
    (u v : EuclideanSpace ℂ (Fin M)) :
    ⟪(CFC.sqrt A).toEuclideanLin u, (CFC.sqrt A).toEuclideanLin v⟫_ℂ =
      ⟪u, A.toEuclideanLin v⟫_ℂ := by
  have hH : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  simp only [← Matrix.toEuclideanCLM_apply]
  rw [← ContinuousLinearMap.adjoint_inner_right, Matrix.adjoint_toEuclideanCLM, hH,
    ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
    CFC.sqrt_mul_sqrt_self A hA.nonneg]

private lemma norm_sq_cfcSqrt_toEuclideanLin {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.PosSemidef)
    (v : EuclideanSpace ℂ (Fin M)) :
    ‖(CFC.sqrt A).toEuclideanLin v‖ ^ 2 = (⟪v, A.toEuclideanLin v⟫_ℂ).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_cfcSqrt_toEuclideanLin hA]
  rfl

private lemma toEuclideanLin_cfcSqrt_inv_cancel {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.PosDef)
    (v : EuclideanSpace ℂ (Fin M)) :
    (CFC.sqrt A)⁻¹.toEuclideanLin ((CFC.sqrt A).toEuclideanLin v) = v := by
  have hdet : IsUnit (CFC.sqrt A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A)
  rw [← LinearMap.comp_apply, Matrix.toEuclideanLin, ← Matrix.toLpLin_mul_same,
    Matrix.nonsing_inv_mul _ hdet, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma toEuclideanLin_inv_cfcSqrt_cancel {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.PosDef)
    (v : EuclideanSpace ℂ (Fin M)) :
    (CFC.sqrt A).toEuclideanLin ((CFC.sqrt A)⁻¹.toEuclideanLin v) = v := by
  have hdet : IsUnit (CFC.sqrt A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A)
  rw [← LinearMap.comp_apply, Matrix.toEuclideanLin, ← Matrix.toLpLin_mul_same,
    Matrix.mul_nonsing_inv _ hdet, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma aestronglyMeasurable_weight {W : ℝ → Matrix (Fin M) (Fin M) ℂ} {a b : ℝ}
    (hW_int : ∀ i j, IntegrableOn (fun t ↦ W t i j) (Icc a b)) :
    AEStronglyMeasurable W (volume.restrict (Icc a b)) := by
  have h_aem : AEMeasurable W (volume.restrict (Icc a b)) :=
    aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦
      (hW_int i j).aemeasurable
  exact h_aem.aestronglyMeasurable

section ContinuousSqrt

open scoped Matrix.Norms.L2Operator

private lemma continuousOn_cfcSqrt :
    ContinuousOn (CFC.sqrt : Matrix (Fin M) (Fin M) ℂ → Matrix (Fin M) (Fin M) ℂ)
      {A : Matrix (Fin M) (Fin M) ℂ | A.PosSemidef} := by
  convert CFC.continuousOn_sqrt (A := Matrix (Fin M) (Fin M) ℂ) using 1
  ext A
  exact Matrix.nonneg_iff_posSemidef.symm

end ContinuousSqrt

private lemma aestronglyMeasurable_cfcSqrt {W : ℝ → Matrix (Fin M) (Fin M) ℂ} {a b : ℝ}
    (hW_int : ∀ i j, IntegrableOn (fun t ↦ W t i j) (Icc a b))
    (hW_pd : ∀ᵐ t ∂volume.restrict (Icc a b), (W t).PosDef) :
    AEStronglyMeasurable (fun t ↦ CFC.sqrt (W t)) (volume.restrict (Icc a b)) := by
  classical
  let μ := volume.restrict (Icc a b)
  have hW_aesm := aestronglyMeasurable_weight hW_int
  let W' := hW_aesm.mk W
  have hW'_m : Measurable W' := hW_aesm.stronglyMeasurable_mk.measurable
  have hW_eq : W =ᵐ[μ] W' := hW_aesm.ae_eq_mk
  let P : Set (Matrix (Fin M) (Fin M) ℂ) := {A | A.PosDef}
  let W'' : ℝ → Matrix (Fin M) (Fin M) ℂ := fun t ↦ if W' t ∈ P then W' t else 1
  have hW''_m : Measurable W'' :=
    Measurable.ite (hW'_m measurableSet_posDef) hW'_m measurable_const
  have hW''_pd : ∀ t, W'' t ∈ P := fun t ↦ by
    dsimp only [W'']
    split_ifs with h
    · exact h
    · exact Matrix.PosDef.one
  have hW''_eq : W =ᵐ[μ] W'' := by
    filter_upwards [hW_eq, hW_pd] with t ht hpd
    have hW't : W' t ∈ P := by simpa [P, ht] using hpd
    simp [W'', hW't, ht]
  have hcont : Continuous (fun A : P ↦ CFC.sqrt A.1) :=
    continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_cfcSqrt.mono fun _ hA ↦ hA.posSemidef)
  have hmeas_sub : Measurable (fun t ↦ (⟨W'' t, hW''_pd t⟩ : P)) := hW''_m.subtype_mk
  have hmeas : Measurable (fun t ↦ CFC.sqrt (W'' t)) := hcont.measurable.comp hmeas_sub
  exact hmeas.aestronglyMeasurable.congr (hW''_eq.symm.fun_comp CFC.sqrt)

private lemma aestronglyMeasurable_cfcSqrt_inv {W : ℝ → Matrix (Fin M) (Fin M) ℂ} {a b : ℝ}
    (hW_int : ∀ i j, IntegrableOn (fun t ↦ W t i j) (Icc a b))
    (hW_pd : ∀ᵐ t ∂volume.restrict (Icc a b), (W t).PosDef) :
    AEStronglyMeasurable (fun t ↦ (CFC.sqrt (W t))⁻¹) (volume.restrict (Icc a b)) := by
  classical
  let μ := volume.restrict (Icc a b)
  have hW_aesm := aestronglyMeasurable_weight hW_int
  let W' := hW_aesm.mk W
  have hW'_m : Measurable W' := hW_aesm.stronglyMeasurable_mk.measurable
  have hW_eq : W =ᵐ[μ] W' := hW_aesm.ae_eq_mk
  let P : Set (Matrix (Fin M) (Fin M) ℂ) := {A | A.PosDef}
  let W'' : ℝ → Matrix (Fin M) (Fin M) ℂ := fun t ↦ if W' t ∈ P then W' t else 1
  have hW''_m : Measurable W'' :=
    Measurable.ite (hW'_m measurableSet_posDef) hW'_m measurable_const
  have hW''_pd : ∀ t, W'' t ∈ P := fun t ↦ by
    dsimp only [W'']
    split_ifs with h
    · exact h
    · exact Matrix.PosDef.one
  have hW''_eq : W =ᵐ[μ] W'' := by
    filter_upwards [hW_eq, hW_pd] with t ht hpd
    have hW't : W' t ∈ P := by simpa [P, ht] using hpd
    simp [W'', hW't, ht]
  have hcont_sqrt : Continuous (fun A : P ↦ CFC.sqrt A.1) :=
    continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_cfcSqrt.mono fun _ hA ↦ hA.posSemidef)
  have hcont_inv : Continuous (fun A : P ↦ (CFC.sqrt A.1)⁻¹) := by
    rw [continuous_iff_continuousAt]
    intro A
    have hdet : (CFC.sqrt A.1).det ≠ 0 := by
      rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
      exact A.2.isStrictlyPositive.isUnit_cfcSqrt A.1
    exact ContinuousAt.matrix_inv hcont_sqrt.continuousAt hdet
  have hmeas_sub : Measurable (fun t ↦ (⟨W'' t, hW''_pd t⟩ : P)) := hW''_m.subtype_mk
  have hmeas : Measurable (fun t ↦ (CFC.sqrt (W'' t))⁻¹) := hcont_inv.measurable.comp hmeas_sub
  exact hmeas.aestronglyMeasurable.congr
    (hW''_eq.symm.fun_comp (fun A : Matrix (Fin M) (Fin M) ℂ ↦ (CFC.sqrt A)⁻¹))

private lemma aestronglyMeasurable_toEuclideanLin_comp {A : ℝ → Matrix (Fin M) (Fin M) ℂ}
    {f : ℝ → EuclideanSpace ℂ (Fin M)} {μ : Measure ℝ}
    (hA : AEStronglyMeasurable A μ) (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun t ↦ (A t).toEuclideanLin (f t)) μ := by
  have h_eq : (fun t ↦ (A t).toEuclideanLin (f t)) =
      (fun p : Matrix (Fin M) (Fin M) ℂ × EuclideanSpace ℂ (Fin M) ↦
        Matrix.toEuclideanCLM (n := Fin M) (𝕜 := ℂ) p.1 p.2) ∘ (fun t ↦ (A t, f t)) := by
    ext t i
    simp
  rw [h_eq]
  exact Matrix.continuous_uncurry_toEuclideanCLM.comp_aestronglyMeasurable (hA.prodMk hf)

end Helpers

/-- Characterization of matrix-weighted $L^2_W([a, b])$ membership: `W^{1/2} f` belongs to
`L^2` on `Icc a b` if and only if `f` is `AEStronglyMeasurable` on `Icc a b` and the quadratic
form `t ↦ ⟪f t, (W t).toEuclideanLin (f t)⟫_ℂ` is `IntegrableOn` `Icc a b`. -/
theorem memMatrixWeightedL2_iff_integrable {M : ℕ}
    {W : ℝ → Matrix (Fin M) (Fin M) ℂ} {a b : ℝ}
    (hW_int : ∀ i j, IntegrableOn (fun t ↦ W t i j) (Icc a b))
    (hW_pd : ∀ᵐ t ∂volume.restrict (Icc a b), (W t).PosDef)
    {f : ℝ → EuclideanSpace ℂ (Fin M)} :
    MemLp (fun t ↦ (CFC.sqrt (W t)).toEuclideanLin (f t)) 2 (volume.restrict (Icc a b)) ↔
      AEStronglyMeasurable f (volume.restrict (Icc a b)) ∧
        IntegrableOn (fun t ↦ ⟪f t, (W t).toEuclideanLin (f t)⟫_ℂ) (Icc a b) := by
  let μ := volume.restrict (Icc a b)
  let g : ℝ → EuclideanSpace ℂ (Fin M) := fun t ↦ (CFC.sqrt (W t)).toEuclideanLin (f t)
  have hsqrt_aesm := aestronglyMeasurable_cfcSqrt hW_int hW_pd
  have hsqrt_inv_aesm := aestronglyMeasurable_cfcSqrt_inv hW_int hW_pd
  constructor
  · intro hg
    have hf_eq : (fun t ↦ (CFC.sqrt (W t))⁻¹.toEuclideanLin (g t)) =ᵐ[μ] f := by
      filter_upwards [hW_pd] with t hpd
      exact toEuclideanLin_cfcSqrt_inv_cancel hpd (f t)
    have hf_aesm : AEStronglyMeasurable f μ :=
      (aestronglyMeasurable_toEuclideanLin_comp hsqrt_inv_aesm hg.aestronglyMeasurable).congr hf_eq
    have hnorm_sq : Integrable (fun t ↦ ‖g t‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
    have hint_real : Integrable (fun t ↦ ((‖g t‖ ^ 2 : ℝ) : ℂ)) μ :=
      Complex.ofRealCLM.integrable_comp hnorm_sq
    have hinner_eq : (fun t ↦ ((‖g t‖ ^ 2 : ℝ) : ℂ)) =ᵐ[μ]
        (fun t ↦ ⟪f t, (W t).toEuclideanLin (f t)⟫_ℂ) := by
      filter_upwards [hW_pd] with t hpd
      have hre : ((‖g t‖ ^ 2 : ℝ) : ℂ) = ⟪g t, g t⟫_ℂ := by
        push_cast
        exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (g t)).symm
      rw [hre, inner_cfcSqrt_toEuclideanLin hpd.posSemidef]
    exact ⟨hf_aesm, hint_real.congr hinner_eq⟩
  · rintro ⟨hf_aesm, hf_int⟩
    have hg_aesm : AEStronglyMeasurable g μ :=
      aestronglyMeasurable_toEuclideanLin_comp hsqrt_aesm hf_aesm
    have hre_int : Integrable (fun t ↦ (⟪f t, (W t).toEuclideanLin (f t)⟫_ℂ).re) μ :=
      Complex.reCLM.integrable_comp hf_int
    have hnorm_eq : (fun t ↦ (⟪f t, (W t).toEuclideanLin (f t)⟫_ℂ).re) =ᵐ[μ]
        (fun t ↦ ‖g t‖ ^ 2) := by
      filter_upwards [hW_pd] with t hpd
      exact (norm_sq_cfcSqrt_toEuclideanLin hpd.posSemidef (f t)).symm
    exact (memLp_two_iff_integrable_sq_norm hg_aesm).mpr (hre_int.congr hnorm_eq)

/-- The matrix-weighted Hilbert space $L^2_W([a, b])$ for an entrywise integrable,
almost-everywhere positive-definite matrix weight `W : ℝ → Matrix (Fin M) (Fin M) ℂ`. -/
structure MatrixWeightedL2 {M : ℕ} (W : ℝ → Matrix (Fin M) (Fin M) ℂ) (a b : ℝ)
    (hW_int : ∀ i j, IntegrableOn (fun t ↦ W t i j) (Icc a b))
    (hW_pd : ∀ᵐ t ∂volume.restrict (Icc a b), (W t).PosDef) where
  /-- The underlying `AEEqFun` class on `volume.restrict (Icc a b)`. -/
  toFun : AEEqFun ℝ (EuclideanSpace ℂ (Fin M)) (volume.restrict (Icc a b))
  /-- Square-integrability of `t ↦ (CFC.sqrt (W t)).toEuclideanLin (toFun t)` on `[a, b]`. -/
  memLp_sqrt :
    MemLp (fun t ↦ (CFC.sqrt (W t)).toEuclideanLin (toFun t)) 2 (volume.restrict (Icc a b))

namespace MatrixWeightedL2

section Core

variable {M : ℕ} {W : ℝ → Matrix (Fin M) (Fin M) ℂ} {a b : ℝ}
  {hW_int : ∀ i j, IntegrableOn (fun t ↦ W t i j) (Icc a b)}
  {hW_pd : ∀ᵐ t ∂volume.restrict (Icc a b), (W t).PosDef}

/-- Coercion of `MatrixWeightedL2` elements to functions `ℝ → EuclideanSpace ℂ (Fin M)`. -/
instance instCoeFun :
    CoeFun (MatrixWeightedL2 W a b hW_int hW_pd) (fun _ ↦ ℝ → EuclideanSpace ℂ (Fin M)) where
  coe f := (f.toFun : ℝ → EuclideanSpace ℂ (Fin M))

/-- Two elements of `MatrixWeightedL2` are equal if their `AEEqFun` carriers coincide. -/
theorem ext_toFun {f g : MatrixWeightedL2 W a b hW_int hW_pd} (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  simp only [mk.injEq]
  exact h

/-- Two elements of `MatrixWeightedL2` are equal if they agree almost everywhere on `[a, b]`. -/
@[ext]
theorem ext_ae {f g : MatrixWeightedL2 W a b hW_int hW_pd}
    (h : (f : ℝ → EuclideanSpace ℂ (Fin M)) =ᵐ[volume.restrict (Icc a b)] g) : f = g :=
  ext_toFun (AEEqFun.ext h)

@[simp]
theorem coeFn_mk (f : AEEqFun ℝ (EuclideanSpace ℂ (Fin M)) (volume.restrict (Icc a b)))
    (hf : MemLp (fun t ↦ (CFC.sqrt (W t)).toEuclideanLin (f t)) 2 (volume.restrict (Icc a b))) :
    ((⟨f, hf⟩ : MatrixWeightedL2 W a b hW_int hW_pd) : ℝ → EuclideanSpace ℂ (Fin M)) = f :=
  rfl

/-- Representative of a `MatrixWeightedL2` element is strongly measurable. -/
@[fun_prop]
protected theorem stronglyMeasurable (f : MatrixWeightedL2 W a b hW_int hW_pd) :
    StronglyMeasurable f :=
  f.toFun.stronglyMeasurable

/-- Representative of a `MatrixWeightedL2` element is a.e. strongly measurable on `[a, b]`. -/
@[fun_prop]
protected theorem aestronglyMeasurable (f : MatrixWeightedL2 W a b hW_int hW_pd) :
    AEStronglyMeasurable f (volume.restrict (Icc a b)) :=
  f.toFun.aestronglyMeasurable

/-- Representative of a `MatrixWeightedL2` element is Borel measurable. -/
@[fun_prop]
protected theorem measurable (f : MatrixWeightedL2 W a b hW_int hW_pd) : Measurable f :=
  f.toFun.measurable

/-- Every `f : MatrixWeightedL2` has integrable weighted quadratic form `⟪f t, W(t) f(t)⟫_ℂ`
on `[a, b]`. -/
protected theorem integrableOn_inner_self (f : MatrixWeightedL2 W a b hW_int hW_pd) :
    IntegrableOn (fun t ↦ ⟪f t, (W t).toEuclideanLin (f t)⟫_ℂ) (Icc a b) :=
  ((memMatrixWeightedL2_iff_integrable hW_int hW_pd).mp f.memLp_sqrt).2

/-- Zero element of `MatrixWeightedL2`. -/
instance instZero : Zero (MatrixWeightedL2 W a b hW_int hW_pd) where
  zero := ⟨0, by
    refine (MemLp.zero (p := 2) (μ := volume.restrict (Icc a b))).ae_eq ?_
    filter_upwards [AEEqFun.coeFn_zero (α := ℝ) (β := EuclideanSpace ℂ (Fin M))
      (μ := volume.restrict (Icc a b))] with t ht
    simp [ht]⟩

/-- Pointwise addition on `MatrixWeightedL2`. -/
instance instAdd : Add (MatrixWeightedL2 W a b hW_int hW_pd) where
  add f g := ⟨f.toFun + g.toFun, by
    refine (f.memLp_sqrt.add g.memLp_sqrt).ae_eq ?_
    filter_upwards [AEEqFun.coeFn_add f.toFun g.toFun] with t ht
    simp [ht, map_add]⟩

/-- Pointwise negation on `MatrixWeightedL2`. -/
instance instNeg : Neg (MatrixWeightedL2 W a b hW_int hW_pd) where
  neg f := ⟨-f.toFun, by
    refine f.memLp_sqrt.neg.ae_eq ?_
    filter_upwards [AEEqFun.coeFn_neg f.toFun] with t ht
    simp [ht, map_neg]⟩

/-- Pointwise subtraction on `MatrixWeightedL2`. -/
instance instSub : Sub (MatrixWeightedL2 W a b hW_int hW_pd) where
  sub f g := ⟨f.toFun - g.toFun, by
    refine (f.memLp_sqrt.sub g.memLp_sqrt).ae_eq ?_
    filter_upwards [AEEqFun.coeFn_sub f.toFun g.toFun] with t ht
    simp [ht, map_sub]⟩

/-- Pointwise complex scalar multiplication on `MatrixWeightedL2`. -/
instance instSMulComplex : SMul ℂ (MatrixWeightedL2 W a b hW_int hW_pd) where
  smul c f := ⟨c • f.toFun, by
    refine (f.memLp_sqrt.const_smul c).ae_eq ?_
    filter_upwards [AEEqFun.coeFn_smul c f.toFun] with t ht
    simp [ht, map_smul]⟩

@[simp, grind =]
theorem toFun_zero : (0 : MatrixWeightedL2 W a b hW_int hW_pd).toFun = 0 := rfl

@[simp, grind =]
theorem toFun_add (f g : MatrixWeightedL2 W a b hW_int hW_pd) :
    (f + g).toFun = f.toFun + g.toFun := rfl

@[simp, grind =]
theorem toFun_neg (f : MatrixWeightedL2 W a b hW_int hW_pd) : (-f).toFun = -f.toFun := rfl

@[simp, grind =]
theorem toFun_sub (f g : MatrixWeightedL2 W a b hW_int hW_pd) :
    (f - g).toFun = f.toFun - g.toFun := rfl

@[simp, grind =]
theorem toFun_smul (c : ℂ) (f : MatrixWeightedL2 W a b hW_int hW_pd) :
    (c • f).toFun = c • f.toFun := rfl

/-- Additive commutative group structure on `MatrixWeightedL2`. -/
instance instAddCommGroup : AddCommGroup (MatrixWeightedL2 W a b hW_int hW_pd) where
  add_assoc _ _ _ := ext_toFun (add_assoc _ _ _)
  zero_add _ := ext_toFun (zero_add _)
  add_zero _ := ext_toFun (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext_toFun (neg_add_cancel _)
  add_comm _ _ := ext_toFun (add_comm _ _)
  sub_eq_add_neg _ _ := ext_toFun (sub_eq_add_neg _ _)

/-- Complex vector space structure on `MatrixWeightedL2`. -/
instance instModuleComplex : Module ℂ (MatrixWeightedL2 W a b hW_int hW_pd) where
  one_smul x := ext_toFun (one_smul ℂ x.toFun)
  mul_smul r s x := ext_toFun (mul_smul r s x.toFun)
  smul_zero r := ext_toFun (smul_zero r (A := AEEqFun ℝ (EuclideanSpace ℂ (Fin M))
    (volume.restrict (Icc a b))))
  smul_add r x y := ext_toFun (smul_add r x.toFun y.toFun)
  add_smul r s x := ext_toFun (add_smul r s x.toFun)
  zero_smul x := ext_toFun (zero_smul ℂ x.toFun)

/-- Almost-everywhere evaluation of `0 : MatrixWeightedL2` on `[a, b]`. -/
theorem coeFn_zero :
    ((0 : MatrixWeightedL2 W a b hW_int hW_pd) : ℝ → EuclideanSpace ℂ (Fin M)) =ᵐ[
      volume.restrict (Icc a b)] 0 := by
  have h : (0 : MatrixWeightedL2 W a b hW_int hW_pd).toFun = 0 := toFun_zero
  simpa [h] using (AEEqFun.coeFn_zero (α := ℝ) (β := EuclideanSpace ℂ (Fin M))
    (μ := volume.restrict (Icc a b)))

/-- Almost-everywhere evaluation of `-f` in `MatrixWeightedL2` on `[a, b]`. -/
theorem coeFn_neg (f : MatrixWeightedL2 W a b hW_int hW_pd) :
    ((-f : MatrixWeightedL2 W a b hW_int hW_pd) : ℝ → EuclideanSpace ℂ (Fin M)) =ᵐ[
      volume.restrict (Icc a b)] -f := by
  have h : (-f : MatrixWeightedL2 W a b hW_int hW_pd).toFun = -f.toFun := toFun_neg f
  simpa [h] using AEEqFun.coeFn_neg f.toFun

/-- Almost-everywhere evaluation of `f + g` in `MatrixWeightedL2` on `[a, b]`. -/
theorem coeFn_add (f g : MatrixWeightedL2 W a b hW_int hW_pd) :
    ((f + g : MatrixWeightedL2 W a b hW_int hW_pd) : ℝ → EuclideanSpace ℂ (Fin M)) =ᵐ[
      volume.restrict (Icc a b)] f + g := by
  have h : (f + g : MatrixWeightedL2 W a b hW_int hW_pd).toFun = f.toFun + g.toFun :=
    toFun_add f g
  simpa [h] using AEEqFun.coeFn_add f.toFun g.toFun

/-- Almost-everywhere evaluation of `f - g` in `MatrixWeightedL2` on `[a, b]`. -/
theorem coeFn_sub (f g : MatrixWeightedL2 W a b hW_int hW_pd) :
    ((f - g : MatrixWeightedL2 W a b hW_int hW_pd) : ℝ → EuclideanSpace ℂ (Fin M)) =ᵐ[
      volume.restrict (Icc a b)] f - g := by
  have h : (f - g : MatrixWeightedL2 W a b hW_int hW_pd).toFun = f.toFun - g.toFun :=
    toFun_sub f g
  simpa [h] using AEEqFun.coeFn_sub f.toFun g.toFun

/-- Almost-everywhere evaluation of `c • f` in `MatrixWeightedL2` on `[a, b]`. -/
theorem coeFn_smul (c : ℂ) (f : MatrixWeightedL2 W a b hW_int hW_pd) :
    ((c • f : MatrixWeightedL2 W a b hW_int hW_pd) : ℝ → EuclideanSpace ℂ (Fin M)) =ᵐ[
      volume.restrict (Icc a b)] c • f := by
  have h : (c • f : MatrixWeightedL2 W a b hW_int hW_pd).toFun = c • f.toFun := toFun_smul c f
  simpa [h] using AEEqFun.coeFn_smul c f.toFun

private lemma coeFn_memLpSqrt_toLp (f : MatrixWeightedL2 W a b hW_int hW_pd) :
    (f.memLp_sqrt.toLp (fun t ↦ (CFC.sqrt (W t)).toEuclideanLin (f t)) :
        ℝ → EuclideanSpace ℂ (Fin M)) =ᵐ[volume.restrict (Icc a b)]
      fun t ↦ (CFC.sqrt (W t)).toEuclideanLin (f t) :=
  MemLp.coeFn_toLp f.memLp_sqrt

private lemma toLp_fun_zero :
    (0 : MatrixWeightedL2 W a b hW_int hW_pd).memLp_sqrt.toLp
        (fun t ↦ (CFC.sqrt (W t)).toEuclideanLin ((0 : MatrixWeightedL2 W a b hW_int hW_pd) t)) =
      0 := by
  ext1
  filter_upwards [coeFn_memLpSqrt_toLp (0 : MatrixWeightedL2 W a b hW_int hW_pd),
    Lp.coeFn_zero (EuclideanSpace ℂ (Fin M)) 2 (volume.restrict (Icc a b)),
    coeFn_zero (W := W) (a := a) (b := b) (hW_int := hW_int) (hW_pd := hW_pd)]
    with t ht1 ht2 h0
  rw [ht1, ht2, h0, Pi.zero_apply, map_zero]

private lemma toLp_fun_add (f g : MatrixWeightedL2 W a b hW_int hW_pd) :
    (f + g).memLp_sqrt.toLp (fun t ↦ (CFC.sqrt (W t)).toEuclideanLin ((f + g) t)) =
      f.memLp_sqrt.toLp (fun t ↦ (CFC.sqrt (W t)).toEuclideanLin (f t)) +
        g.memLp_sqrt.toLp (fun t ↦ (CFC.sqrt (W t)).toEuclideanLin (g t)) := by
  ext1
  filter_upwards [coeFn_memLpSqrt_toLp (f + g),
    Lp.coeFn_add (f.memLp_sqrt.toLp _) (g.memLp_sqrt.toLp _),
    coeFn_memLpSqrt_toLp f, coeFn_memLpSqrt_toLp g, coeFn_add f g] with t ht1 ht2 ht3 ht4 hadd
  rw [ht1, ht2, Pi.add_apply, ht3, ht4, hadd, Pi.add_apply, map_add]

private lemma toLp_fun_smul (c : ℂ) (f : MatrixWeightedL2 W a b hW_int hW_pd) :
    (c • f).memLp_sqrt.toLp (fun t ↦ (CFC.sqrt (W t)).toEuclideanLin ((c • f) t)) =
      c • f.memLp_sqrt.toLp (fun t ↦ (CFC.sqrt (W t)).toEuclideanLin (f t)) := by
  ext1
  filter_upwards [coeFn_memLpSqrt_toLp (c • f),
    Lp.coeFn_smul c (f.memLp_sqrt.toLp _),
    coeFn_memLpSqrt_toLp f, coeFn_smul c f] with t ht1 ht2 ht3 hsmul
  rw [ht1, ht2, Pi.smul_apply, ht3, hsmul, Pi.smul_apply, map_smul]

private lemma toLp_fun_neg (f : MatrixWeightedL2 W a b hW_int hW_pd) :
    (-f).memLp_sqrt.toLp (fun t ↦ (CFC.sqrt (W t)).toEuclideanLin ((-f) t)) =
      -f.memLp_sqrt.toLp (fun t ↦ (CFC.sqrt (W t)).toEuclideanLin (f t)) := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← toLp_fun_add, neg_add_cancel, toLp_fun_zero]

private lemma toLp_fun_injective :
    Function.Injective (fun f : MatrixWeightedL2 W a b hW_int hW_pd ↦
      f.memLp_sqrt.toLp (fun t ↦ (CFC.sqrt (W t)).toEuclideanLin (f t))) := by
  intro f g hfg
  dsimp only at hfg
  ext1
  have hcoe : (f.memLp_sqrt.toLp (fun t ↦ (CFC.sqrt (W t)).toEuclideanLin (f t)) :
        ℝ → EuclideanSpace ℂ (Fin M)) =ᵐ[volume.restrict (Icc a b)]
      g.memLp_sqrt.toLp (fun t ↦ (CFC.sqrt (W t)).toEuclideanLin (g t)) := by
    rw [hfg]
  filter_upwards [hW_pd, hcoe, coeFn_memLpSqrt_toLp f, coeFn_memLpSqrt_toLp g]
    with t hpd ht htf htg
  have heq : (CFC.sqrt (W t)).toEuclideanLin (f t) = (CFC.sqrt (W t)).toEuclideanLin (g t) := by
    rw [← htf, ← htg, ht]
  simpa only [toEuclideanLin_cfcSqrt_inv_cancel hpd] using
    congrArg ((CFC.sqrt (W t))⁻¹.toEuclideanLin) heq

/-- Normed additive commutative group structure on `MatrixWeightedL2`, induced by
$f \mapsto W^{1/2} f$ in $L^2([a, b]; \mathbb{C}^M)$. -/
instance instNormedAddCommGroup :
    NormedAddCommGroup (MatrixWeightedL2 W a b hW_int hW_pd) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun f ↦ ‖f.memLp_sqrt.toLp (fun t ↦ (CFC.sqrt (W t)).toEuclideanLin (f t))‖
      map_zero' := by rw [toLp_fun_zero, norm_zero]
      neg' := fun f ↦ by rw [toLp_fun_neg, norm_neg]
      add_le' := fun f g ↦ by rw [toLp_fun_add]; exact norm_add_le _ _
      eq_zero_of_map_eq_zero' := fun f hf ↦ by
        rw [norm_eq_zero] at hf
        exact toLp_fun_injective (hf.trans toLp_fun_zero.symm) }

/-- Complex inner product space structure on `MatrixWeightedL2`. -/
instance instInnerProductSpaceComplex :
    InnerProductSpace ℂ (MatrixWeightedL2 W a b hW_int hW_pd) where
  inner f g :=
    ⟪f.memLp_sqrt.toLp (fun t ↦ (CFC.sqrt (W t)).toEuclideanLin (f t)),
     g.memLp_sqrt.toLp (fun t ↦ (CFC.sqrt (W t)).toEuclideanLin (g t))⟫_ℂ
  norm_smul_le c f := by
    change ‖(c • f).memLp_sqrt.toLp _‖ ≤ ‖c‖ * ‖f.memLp_sqrt.toLp _‖
    rw [toLp_fun_smul, norm_smul]
  norm_sq_eq_re_inner f := by
    change ‖f.memLp_sqrt.toLp _‖ ^ 2 =
      RCLike.re ⟪f.memLp_sqrt.toLp _, f.memLp_sqrt.toLp _⟫_ℂ
    exact norm_sq_eq_re_inner (𝕜 := ℂ) (f.memLp_sqrt.toLp _)
  conj_inner_symm f g := by
    exact inner_conj_symm _ _
  add_left f g h := by
    change ⟪(f + g).memLp_sqrt.toLp _, h.memLp_sqrt.toLp _⟫_ℂ =
      ⟪f.memLp_sqrt.toLp _, h.memLp_sqrt.toLp _⟫_ℂ +
        ⟪g.memLp_sqrt.toLp _, h.memLp_sqrt.toLp _⟫_ℂ
    rw [toLp_fun_add, inner_add_left]
  smul_left f g c := by
    change ⟪(c • f).memLp_sqrt.toLp _, g.memLp_sqrt.toLp _⟫_ℂ =
      starRingEnd ℂ c * ⟪f.memLp_sqrt.toLp _, g.memLp_sqrt.toLp _⟫_ℂ
    rw [toLp_fun_smul, inner_smul_left]

variable (W a b hW_int hW_pd) in
/-- The canonical linear isometric equivalence between `MatrixWeightedL2 W a b hW_int hW_pd`
and `Lp (EuclideanSpace ℂ (Fin M)) 2 (volume.restrict (Icc a b))`, given by
$f \mapsto W^{1/2} f$. -/
def toLp :
    MatrixWeightedL2 W a b hW_int hW_pd ≃ₗᵢ[ℂ]
      Lp (EuclideanSpace ℂ (Fin M)) 2 (volume.restrict (Icc a b)) where
  toFun f := f.memLp_sqrt.toLp (fun t ↦ (CFC.sqrt (W t)).toEuclideanLin (f t))
  map_add' := by exact toLp_fun_add
  map_smul' := by exact toLp_fun_smul
  invFun g :=
    ⟨AEEqFun.mk (fun t ↦ (CFC.sqrt (W t))⁻¹.toEuclideanLin (g t))
      (by
        exact aestronglyMeasurable_toEuclideanLin_comp
          (aestronglyMeasurable_cfcSqrt_inv hW_int hW_pd) (Lp.aestronglyMeasurable g)),
      by
        refine (Lp.memLp g).ae_eq ?_
        filter_upwards [hW_pd, AEEqFun.coeFn_mk
          (fun t ↦ (CFC.sqrt (W t))⁻¹.toEuclideanLin (g t))
          (aestronglyMeasurable_toEuclideanLin_comp
            (aestronglyMeasurable_cfcSqrt_inv hW_int hW_pd) (Lp.aestronglyMeasurable g))]
          with t hpd ht
        rw [ht, toEuclideanLin_inv_cfcSqrt_cancel hpd]⟩
  left_inv f := by
    ext1
    have h_inv_aesm : AEStronglyMeasurable
        (fun t ↦ (CFC.sqrt (W t))⁻¹.toEuclideanLin
          ((f.memLp_sqrt.toLp (fun s ↦ (CFC.sqrt (W s)).toEuclideanLin (f s))) t))
        (volume.restrict (Icc a b)) :=
      aestronglyMeasurable_toEuclideanLin_comp (aestronglyMeasurable_cfcSqrt_inv hW_int hW_pd)
        (Lp.aestronglyMeasurable _)
    filter_upwards [hW_pd, AEEqFun.coeFn_mk _ h_inv_aesm, coeFn_memLpSqrt_toLp f]
      with t hpd ht1 ht2
    change (AEEqFun.mk _ h_inv_aesm : ℝ → EuclideanSpace ℂ (Fin M)) t = f t
    rw [ht1, ht2, toEuclideanLin_cfcSqrt_inv_cancel hpd]
  right_inv g := by
    ext1
    have h_inv_aesm : AEStronglyMeasurable
        (fun t ↦ (CFC.sqrt (W t))⁻¹.toEuclideanLin (g t)) (volume.restrict (Icc a b)) :=
      aestronglyMeasurable_toEuclideanLin_comp (aestronglyMeasurable_cfcSqrt_inv hW_int hW_pd)
        (Lp.aestronglyMeasurable g)
    have h_mem : MemLp (fun t ↦ (CFC.sqrt (W t)).toEuclideanLin
        ((AEEqFun.mk (fun s ↦ (CFC.sqrt (W s))⁻¹.toEuclideanLin (g s)) h_inv_aesm) t)) 2
        (volume.restrict (Icc a b)) := by
      refine (Lp.memLp g).ae_eq ?_
      filter_upwards [hW_pd, AEEqFun.coeFn_mk _ h_inv_aesm] with t hpd ht
      rw [ht, toEuclideanLin_inv_cfcSqrt_cancel hpd]
    filter_upwards [hW_pd, MemLp.coeFn_toLp h_mem, AEEqFun.coeFn_mk _ h_inv_aesm]
      with t hpd ht1 ht2
    change (h_mem.toLp _ : ℝ → EuclideanSpace ℂ (Fin M)) t = g t
    rw [ht1, ht2, toEuclideanLin_inv_cfcSqrt_cancel hpd]
  norm_map' _ := rfl

@[simp, grind =]
theorem toLp_apply (f : MatrixWeightedL2 W a b hW_int hW_pd) :
    toLp W a b hW_int hW_pd f =
      f.memLp_sqrt.toLp (fun t ↦ (CFC.sqrt (W t)).toEuclideanLin (f t)) := by
  rw [toLp]; rfl

/-- Almost-everywhere evaluation of `MatrixWeightedL2.toLp` on `[a, b]`. -/
theorem coeFn_toLp (f : MatrixWeightedL2 W a b hW_int hW_pd) :
    (toLp W a b hW_int hW_pd f : ℝ → EuclideanSpace ℂ (Fin M)) =ᵐ[volume.restrict (Icc a b)]
      fun t ↦ (CFC.sqrt (W t)).toEuclideanLin (f t) :=
  MemLp.coeFn_toLp f.memLp_sqrt

/-- Almost-everywhere evaluation of `(MatrixWeightedL2.toLp).symm` on `[a, b]`. -/
theorem coeFn_toLp_symm (g : Lp (EuclideanSpace ℂ (Fin M)) 2 (volume.restrict (Icc a b))) :
    ((toLp W a b hW_int hW_pd).symm g : ℝ → EuclideanSpace ℂ (Fin M)) =ᵐ[
        volume.restrict (Icc a b)]
      fun t ↦ (CFC.sqrt (W t))⁻¹.toEuclideanLin (g t) :=
  AEEqFun.coeFn_mk _ _

/-- `MatrixWeightedL2` is a complete Hilbert space. -/
instance instCompleteSpace : CompleteSpace (MatrixWeightedL2 W a b hW_int hW_pd) :=
  (toLp W a b hW_int hW_pd).toIsometryEquiv.completeSpace

/-- `MatrixWeightedL2` has a second-countable topology. -/
instance instSecondCountableTopology :
    SecondCountableTopology (MatrixWeightedL2 W a b hW_int hW_pd) := by
  have h1 : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have h2 : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have h_sc : SecondCountableTopology
      (Lp (EuclideanSpace ℂ (Fin M)) 2 (volume.restrict (Icc a b))) := inferInstance
  exact (toLp W a b hW_int hW_pd).toHomeomorph.isEmbedding.secondCountableTopology

/-- `MatrixWeightedL2` is separable. -/
instance instSeparableSpace :
    TopologicalSpace.SeparableSpace (MatrixWeightedL2 W a b hW_int hW_pd) :=
  inferInstance

/-- For any `f, g : MatrixWeightedL2`, the pointwise weighted inner product
`t ↦ ⟪f t, (W t).toEuclideanLin (g t)⟫_ℂ` is `IntegrableOn` `Icc a b`. -/
theorem integrableOn_inner (f g : MatrixWeightedL2 W a b hW_int hW_pd) :
    IntegrableOn (fun t ↦ ⟪f t, (W t).toEuclideanLin (g t)⟫_ℂ) (Icc a b) := by
  have hint := L2.integrable_inner (𝕜 := ℂ) (toLp W a b hW_int hW_pd f)
    (toLp W a b hW_int hW_pd g)
  refine hint.congr ?_
  filter_upwards [hW_pd, coeFn_toLp f, coeFn_toLp g] with t hpd htf htg
  rw [htf, htg, inner_cfcSqrt_toEuclideanLin hpd.posSemidef]

/-- The inner product in `MatrixWeightedL2` is the integral of the pointwise $W(t)$-inner
product over `[a, b]`. -/
@[simp, grind =]
theorem inner_eq_integral (f g : MatrixWeightedL2 W a b hW_int hW_pd) :
    ⟪f, g⟫_ℂ = ∫ t in Icc a b, ⟪f t, (W t).toEuclideanLin (g t)⟫_ℂ := by
  change ⟪toLp W a b hW_int hW_pd f, toLp W a b hW_int hW_pd g⟫_ℂ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hW_pd, coeFn_toLp f, coeFn_toLp g] with t hpd htf htg
  rw [htf, htg, inner_cfcSqrt_toEuclideanLin hpd.posSemidef]

/-- The squared norm in `MatrixWeightedL2` is the integral of
`Re ⟪f t, (W t).toEuclideanLin (f t)⟫_ℂ` over `[a, b]`. -/
@[simp, grind =]
theorem norm_sq_eq_integral (f : MatrixWeightedL2 W a b hW_int hW_pd) :
    ‖f‖ ^ 2 = ∫ t in Icc a b, (⟪f t, (W t).toEuclideanLin (f t)⟫_ℂ).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_eq_integral]
  exact (Complex.reCLM.integral_comp_comm (integrableOn_inner f f)).symm

end Core

section Constructors

variable {M : ℕ} (W : ℝ → Matrix (Fin M) (Fin M) ℂ) (a b : ℝ)
  (hW_int : ∀ i j, IntegrableOn (fun t ↦ W t i j) (Icc a b))
  (hW_pd : ∀ᵐ t ∂volume.restrict (Icc a b), (W t).PosDef)

/-- Construct an element of `MatrixWeightedL2` from an `AEStronglyMeasurable` function `f` whose
weighted quadratic form `t ↦ ⟪f t, (W t).toEuclideanLin (f t)⟫_ℂ` is `IntegrableOn` `Icc a b`. -/
def mkOfMemWeightedL2 (f : ℝ → EuclideanSpace ℂ (Fin M))
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc a b)))
    (hf_int : IntegrableOn (fun t ↦ ⟪f t, (W t).toEuclideanLin (f t)⟫_ℂ) (Icc a b)) :
    MatrixWeightedL2 W a b hW_int hW_pd where
  toFun := AEEqFun.mk f hf_meas
  memLp_sqrt := by
    have hmem : MemLp (fun t ↦ (CFC.sqrt (W t)).toEuclideanLin (f t)) 2
        (volume.restrict (Icc a b)) :=
      (memMatrixWeightedL2_iff_integrable hW_int hW_pd).mpr ⟨hf_meas, hf_int⟩
    refine hmem.ae_eq ?_
    filter_upwards [AEEqFun.coeFn_mk f hf_meas] with t ht
    rw [ht]

/-- Almost-everywhere evaluation of `MatrixWeightedL2.mkOfMemWeightedL2`. -/
theorem mkOfMemWeightedL2_ae_eq (f : ℝ → EuclideanSpace ℂ (Fin M))
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc a b)))
    (hf_int : IntegrableOn (fun t ↦ ⟪f t, (W t).toEuclideanLin (f t)⟫_ℂ) (Icc a b)) :
    (mkOfMemWeightedL2 W a b hW_int hW_pd f hf_meas hf_int :
        ℝ → EuclideanSpace ℂ (Fin M)) =ᵐ[volume.restrict (Icc a b)] f :=
  AEEqFun.coeFn_mk f hf_meas

/-- Two a.e. equal measurable functions yield the same `mkOfMemWeightedL2` element. -/
theorem mkOfMemWeightedL2_congr_ae {f g : ℝ → EuclideanSpace ℂ (Fin M)}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc a b)))
    (hf_int : IntegrableOn (fun t ↦ ⟪f t, (W t).toEuclideanLin (f t)⟫_ℂ) (Icc a b))
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Icc a b)))
    (hg_int : IntegrableOn (fun t ↦ ⟪g t, (W t).toEuclideanLin (g t)⟫_ℂ) (Icc a b))
    (hfg : f =ᵐ[volume.restrict (Icc a b)] g) :
    mkOfMemWeightedL2 W a b hW_int hW_pd f hf_meas hf_int =
      mkOfMemWeightedL2 W a b hW_int hW_pd g hg_meas hg_int := by
  ext1
  exact (mkOfMemWeightedL2_ae_eq W a b hW_int hW_pd f hf_meas hf_int).trans
    (hfg.trans (mkOfMemWeightedL2_ae_eq W a b hW_int hW_pd g hg_meas hg_int).symm)

private lemma inner_toEuclideanLin_eq_sum (A : Matrix (Fin M) (Fin M) ℂ)
    (u v : EuclideanSpace ℂ (Fin M)) :
    ⟪u, A.toEuclideanLin v⟫_ℂ = ∑ i : Fin M, ∑ j : Fin M, A i j * v j * star (u i) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul, RCLike.star_def]

/-- Embed a function continuous on `Icc a b` into `MatrixWeightedL2 W a b hW_int hW_pd`. -/
def ofContinuousOn (f : ℝ → EuclideanSpace ℂ (Fin M)) (hf : ContinuousOn f (Icc a b)) :
    MatrixWeightedL2 W a b hW_int hW_pd :=
  mkOfMemWeightedL2 W a b hW_int hW_pd f (hf.aestronglyMeasurable measurableSet_Icc) <| by
    have hW_aesm := aestronglyMeasurable_weight hW_int
    have hf_aesm : AEStronglyMeasurable f (volume.restrict (Icc a b)) :=
      hf.aestronglyMeasurable measurableSet_Icc
    have hlin_aesm := aestronglyMeasurable_toEuclideanLin_comp hW_aesm hf_aesm
    have hinner_aesm : AEStronglyMeasurable (fun t ↦ ⟪f t, (W t).toEuclideanLin (f t)⟫_ℂ)
        (volume.restrict (Icc a b)) := hf_aesm.inner hlin_aesm
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    have hbound : IntegrableOn (fun t ↦ ∑ i : Fin M, ∑ j : Fin M, C ^ 2 * ‖W t i j‖)
        (Icc a b) :=
      integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        (hW_int i j).norm.const_mul (C ^ 2)
    refine hbound.mono' hinner_aesm ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [inner_toEuclideanLin_eq_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hi : ‖f t i‖ ≤ C := (PiLp.norm_apply_le (f t) i).trans (hC t ht)
    have hj : ‖f t j‖ ≤ C := (PiLp.norm_apply_le (f t) j).trans (hC t ht)
    have hC0 : 0 ≤ C := (norm_nonneg (f t)).trans (hC t ht)
    calc ‖W t i j * f t j * star (f t i)‖
        = ‖W t i j‖ * ‖f t j‖ * ‖f t i‖ := by simp
      _ ≤ ‖W t i j‖ * C * C := by gcongr
      _ = C ^ 2 * ‖W t i j‖ := by ring

/-- Almost-everywhere evaluation of `MatrixWeightedL2.ofContinuousOn`. -/
theorem ofContinuousOn_ae_eq (f : ℝ → EuclideanSpace ℂ (Fin M)) (hf : ContinuousOn f (Icc a b)) :
    (ofContinuousOn W a b hW_int hW_pd f hf : ℝ → EuclideanSpace ℂ (Fin M)) =ᵐ[
      volume.restrict (Icc a b)] f :=
  mkOfMemWeightedL2_ae_eq W a b hW_int hW_pd f (hf.aestronglyMeasurable measurableSet_Icc) _

@[simp]
theorem ofContinuousOn_zero :
    ofContinuousOn W a b hW_int hW_pd 0 continuousOn_const = 0 := by
  ext1
  exact (ofContinuousOn_ae_eq W a b hW_int hW_pd 0 continuousOn_const).trans coeFn_zero.symm

/-- `ofContinuousOn` commutes with pointwise addition. -/
theorem ofContinuousOn_add {f g : ℝ → EuclideanSpace ℂ (Fin M)}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    ofContinuousOn W a b hW_int hW_pd (f + g) (hf.add hg) =
      ofContinuousOn W a b hW_int hW_pd f hf + ofContinuousOn W a b hW_int hW_pd g hg := by
  ext1
  filter_upwards [ofContinuousOn_ae_eq W a b hW_int hW_pd (f + g) (hf.add hg),
    coeFn_add (ofContinuousOn W a b hW_int hW_pd f hf)
      (ofContinuousOn W a b hW_int hW_pd g hg),
    ofContinuousOn_ae_eq W a b hW_int hW_pd f hf,
    ofContinuousOn_ae_eq W a b hW_int hW_pd g hg] with t hfg hadd hf_eq hg_eq
  rw [hfg, hadd, Pi.add_apply, Pi.add_apply, hf_eq, hg_eq]

/-- `ofContinuousOn` commutes with pointwise negation. -/
theorem ofContinuousOn_neg {f : ℝ → EuclideanSpace ℂ (Fin M)}
    (hf : ContinuousOn f (Icc a b)) :
    ofContinuousOn W a b hW_int hW_pd (-f) hf.neg =
      -ofContinuousOn W a b hW_int hW_pd f hf := by
  ext1
  filter_upwards [ofContinuousOn_ae_eq W a b hW_int hW_pd (-f) hf.neg,
    coeFn_neg (ofContinuousOn W a b hW_int hW_pd f hf),
    ofContinuousOn_ae_eq W a b hW_int hW_pd f hf] with t hneg hcoe hf_eq
  rw [hneg, hcoe, Pi.neg_apply, Pi.neg_apply, hf_eq]

/-- `ofContinuousOn` commutes with pointwise subtraction. -/
theorem ofContinuousOn_sub {f g : ℝ → EuclideanSpace ℂ (Fin M)}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    ofContinuousOn W a b hW_int hW_pd (f - g) (hf.sub hg) =
      ofContinuousOn W a b hW_int hW_pd f hf - ofContinuousOn W a b hW_int hW_pd g hg := by
  ext1
  filter_upwards [ofContinuousOn_ae_eq W a b hW_int hW_pd (f - g) (hf.sub hg),
    coeFn_sub (ofContinuousOn W a b hW_int hW_pd f hf)
      (ofContinuousOn W a b hW_int hW_pd g hg),
    ofContinuousOn_ae_eq W a b hW_int hW_pd f hf,
    ofContinuousOn_ae_eq W a b hW_int hW_pd g hg] with t hsub hcoe hf_eq hg_eq
  rw [hsub, hcoe, Pi.sub_apply, Pi.sub_apply, hf_eq, hg_eq]

/-- `ofContinuousOn` commutes with pointwise scalar multiplication. -/
theorem ofContinuousOn_smul (c : ℂ) {f : ℝ → EuclideanSpace ℂ (Fin M)}
    (hf : ContinuousOn f (Icc a b)) :
    ofContinuousOn W a b hW_int hW_pd (c • f) (hf.const_smul c) =
      c • ofContinuousOn W a b hW_int hW_pd f hf := by
  ext1
  filter_upwards [ofContinuousOn_ae_eq W a b hW_int hW_pd (c • f) (hf.const_smul c),
    coeFn_smul c (ofContinuousOn W a b hW_int hW_pd f hf),
    ofContinuousOn_ae_eq W a b hW_int hW_pd f hf] with t hsmul hcoe hf_eq
  rw [hsmul, hcoe, Pi.smul_apply, Pi.smul_apply, hf_eq]

/-- When `a < b`, two functions continuous on `Icc a b` that represent the same element of
`MatrixWeightedL2` coincide everywhere on `Icc a b`. -/
theorem ofContinuousOn_injective (hab : a < b) {f g : ℝ → EuclideanSpace ℂ (Fin M)}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (heq : ofContinuousOn W a b hW_int hW_pd f hf = ofContinuousOn W a b hW_int hW_pd g hg) :
    Set.EqOn f g (Icc a b) := by
  have hcoe : (ofContinuousOn W a b hW_int hW_pd f hf : ℝ → EuclideanSpace ℂ (Fin M)) =ᵐ[
      volume.restrict (Icc a b)] ofContinuousOn W a b hW_int hW_pd g hg := by
    rw [heq]
  have hae : f =ᵐ[volume.restrict (Icc a b)] g :=
    (ofContinuousOn_ae_eq W a b hW_int hW_pd f hf).symm.trans
      (hcoe.trans (ofContinuousOn_ae_eq W a b hW_int hW_pd g hg))
  exact Measure.eqOn_Icc_of_ae_eq volume hab.ne hae hf hg

/-- For every `f : MatrixWeightedL2 W a b hW_int hW_pd`, `t ↦ (W t).mulVec (f t)` is entrywise
`IntegrableOn` on `Icc a b`. -/
theorem integrableOn_mulVec_of_mem (f : MatrixWeightedL2 W a b hW_int hW_pd) (i : Fin M) :
    IntegrableOn (fun t ↦ (W t).mulVec (f t) i) (Icc a b) := by
  let e : EuclideanSpace ℂ (Fin M) := EuclideanSpace.single i (1 : ℂ)
  let ce : MatrixWeightedL2 W a b hW_int hW_pd :=
    ofContinuousOn W a b hW_int hW_pd (fun _ ↦ e) continuousOn_const
  have hinner := integrableOn_inner ce f
  refine hinner.congr ?_
  filter_upwards [ofContinuousOn_ae_eq W a b hW_int hW_pd (fun _ ↦ e) continuousOn_const]
    with t ht
  rw [ht]
  have he_eq : ⟪e, (W t).toEuclideanLin (f t)⟫_ℂ = (W t).mulVec (f t) i := by
    simp only [e, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
      EuclideanSpace.single, PiLp.ofLp_single]
    simp [dotProduct, Pi.single_apply]
  exact he_eq

end Constructors

end MatrixWeightedL2

section Witnesses

/-- Concrete positive witness: for the diagonal matrix weight `diag(1, 2)` on `[0, 1]`, the
continuous vector function `t ↦ !₂[1, t]` belongs to `MatrixWeightedL2` with squared norm `5 / 3`.
-/
theorem matrixWeightedL2_diag_witness_fin_two :
    let W : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ Matrix.diagonal ![1, 2]
    let f : ℝ → EuclideanSpace ℂ (Fin 2) := fun t ↦ !₂[(1 : ℂ), (t : ℂ)]
    ∃ (hW_int : ∀ i j, IntegrableOn (fun t ↦ W t i j) (Icc (0 : ℝ) 1))
      (hW_pd : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), (W t).PosDef)
      (hf : ContinuousOn f (Icc (0 : ℝ) 1)),
      Nontrivial (Fin 2) ∧
        ‖MatrixWeightedL2.ofContinuousOn W 0 1 hW_int hW_pd f hf‖ ^ 2 = (5 : ℝ) / 3 := by
  dsimp only
  have hW_int : ∀ i j, IntegrableOn
      (fun t ↦ (Matrix.diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) ℂ) i j) (Icc (0 : ℝ) 1) :=
    fun _ _ ↦ integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hW_pd : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      (Matrix.diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) ℂ).PosDef :=
    ae_of_all _ fun _ ↦ Matrix.PosDef.diagonal (fun i ↦ by fin_cases i <;> norm_num)
  have hf : ContinuousOn (fun t : ℝ ↦ !₂[(1 : ℂ), (t : ℂ)]) (Icc (0 : ℝ) 1) :=
    Continuous.continuousOn <| (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).comp
      (continuous_pi (Fin.forall_fin_two.mpr ⟨continuous_const, Complex.continuous_ofReal⟩))
  refine ⟨hW_int, hW_pd, hf, inferInstance, ?_⟩
  rw [MatrixWeightedL2.norm_sq_eq_integral]
  have hcongr : (fun t ↦ (⟪MatrixWeightedL2.ofContinuousOn
      (fun _ ↦ Matrix.diagonal ![1, 2]) 0 1 hW_int hW_pd (fun t ↦ !₂[(1 : ℂ), (t : ℂ)]) hf t,
      (Matrix.diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) ℂ).toEuclideanLin
        (MatrixWeightedL2.ofContinuousOn (fun _ ↦ Matrix.diagonal ![1, 2]) 0 1 hW_int hW_pd
          (fun t ↦ !₂[(1 : ℂ), (t : ℂ)]) hf t)⟫_ℂ).re) =ᵐ[
      volume.restrict (Icc (0 : ℝ) 1)] fun t : ℝ ↦ 1 + 2 * t ^ 2 := by
    filter_upwards [MatrixWeightedL2.ofContinuousOn_ae_eq (fun _ ↦ Matrix.diagonal ![1, 2]) 0 1
        hW_int hW_pd (fun t ↦ !₂[(1 : ℂ), (t : ℂ)]) hf] with t ht
    rw [ht]
    simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, map_one, Complex.conj_ofReal, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
      Complex.re_ofNat]
    ring
  rw [integral_congr_ae hcongr, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ 2 * t ^ 2) volume 0 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_pow]
  norm_num

/-- Concrete negative witness: `t ↦ (t⁻¹ : ℂ) • e₀` does not belong to the unweighted space
$L^2([0, 1]; \mathbb{C}^2)$. -/
theorem not_memMatrixWeightedL2_inv_fin_two :
    let W : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let g : ℝ → EuclideanSpace ℂ (Fin 2) := fun t ↦ (t⁻¹ : ℂ) • EuclideanSpace.single 0 (1 : ℂ)
    ¬ MemLp (fun t ↦ (CFC.sqrt (W t)).toEuclideanLin (g t)) 2
        (volume.restrict (Icc (0 : ℝ) 1)) ∧
      ¬ IntegrableOn (fun t ↦ ⟪g t, (W t).toEuclideanLin (g t)⟫_ℂ) (Icc (0 : ℝ) 1) := by
  dsimp only
  let W : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  let hW_int : ∀ i j, IntegrableOn (fun t ↦ W t i j) (Icc (0 : ℝ) 1) :=
    fun _ _ ↦ integrableOn_const (hs := measure_Icc_lt_top.ne)
  let hW_pd : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), (W t).PosDef :=
    ae_of_all _ fun _ ↦ Matrix.PosDef.one
  let g : ℝ → EuclideanSpace ℂ (Fin 2) := fun t ↦ (t⁻¹ : ℂ) • EuclideanSpace.single 0 (1 : ℂ)
  have hnot_int : ¬ IntegrableOn (fun t ↦ ⟪g t, (W t).toEuclideanLin (g t)⟫_ℂ) (Icc (0 : ℝ) 1) := by
    intro hint
    have hint_re : IntegrableOn (fun t ↦ (⟪g t, (W t).toEuclideanLin (g t)⟫_ℂ).re)
        (Icc (0 : ℝ) 1) := Complex.reCLM.integrable_comp hint
    have hre_eq : ∀ t : ℝ, (⟪g t, (W t).toEuclideanLin (g t)⟫_ℂ).re = (t⁻¹) ^ 2 := by
      intro t
      simp only [W, g, Matrix.toLpLin_one, LinearMap.id_apply,
        inner_smul_left, inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct,
        EuclideanSpace.single, PiLp.ofLp_single]
      simp [pow_two]
    simp_rw [hre_eq] at hint_re
    let I : ℝ := ∫ t in Icc (0 : ℝ) 1, (t⁻¹) ^ 2
    let eps : ℝ := min (1 / 2 : ℝ) (1 / (4 * (max I 0 + 1)))
    have heps_pos : 0 < eps := by
      refine lt_min (by norm_num) ?_
      have hden : 0 < 4 * (max I 0 + 1) := by linarith [le_max_right I 0]
      exact one_div_pos.mpr hden
    have heps_half : eps ≤ 1 / 2 := min_le_left _ _
    have heps_bound : eps ≤ 1 / (4 * (max I 0 + 1)) := min_le_right _ _
    have hsub : Icc eps (2 * eps) ⊆ Icc (0 : ℝ) 1 := fun t ⟨ht1, ht2⟩ ↦
      ⟨heps_pos.le.trans ht1, ht2.trans (by linarith)⟩
    have hint_sub : IntegrableOn (fun t : ℝ ↦ (t⁻¹) ^ 2) (Icc eps (2 * eps)) :=
      hint_re.mono_set hsub
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ ((2 * eps)⁻¹) ^ 2) (Icc eps (2 * eps)) :=
      integrableOn_const (C := ((2 * eps)⁻¹) ^ 2) (hs := measure_Icc_lt_top.ne)
    have hmono_fun : ∀ t ∈ Icc eps (2 * eps), ((2 * eps)⁻¹) ^ 2 ≤ (t⁻¹) ^ 2 := by
      intro t ⟨ht1, ht2⟩
      have ht_pos : 0 < t := heps_pos.trans_le ht1
      have hinv : (2 * eps)⁻¹ ≤ t⁻¹ := inv_anti₀ ht_pos ht2
      exact sq_le_sq' (by linarith [inv_pos.mpr (mul_pos two_pos heps_pos)]) hinv
    have hle1 : ∫ t in Icc eps (2 * eps), ((2 * eps)⁻¹) ^ 2 ≤
        ∫ t in Icc eps (2 * eps), (t⁻¹) ^ 2 :=
      setIntegral_mono_on hconst_int hint_sub measurableSet_Icc hmono_fun
    have hle2 : ∫ t in Icc eps (2 * eps), (t⁻¹) ^ 2 ≤ I :=
      setIntegral_mono_set hint_re (ae_of_all _ fun _ ↦ sq_nonneg _) hsub.eventuallySubset
    have hval : ∫ t in Icc eps (2 * eps), ((2 * eps)⁻¹) ^ 2 = 1 / (4 * eps) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)]
      have hne : eps ≠ 0 := heps_pos.ne'
      field_simp [hne]
      ring
    have h_gt : max I 0 + 1 ≤ 1 / (4 * eps) := by
      have hpos_rhs : 0 < max I 0 + 1 := by linarith [le_max_right I 0]
      rw [le_div_iff₀ (mul_pos (by norm_num) heps_pos)]
      calc (max I 0 + 1) * (4 * eps) = 4 * (max I 0 + 1) * eps := by ring
        _ ≤ 4 * (max I 0 + 1) * (1 / (4 * (max I 0 + 1))) :=
            mul_le_mul_of_nonneg_left heps_bound (by positivity)
        _ = 1 := by field_simp
    have hlt : I < 1 / (4 * eps) := lt_of_lt_of_le (by linarith [le_max_left I 0]) h_gt
    linarith
  refine ⟨fun hmem ↦ hnot_int ?_, hnot_int⟩
  exact ((memMatrixWeightedL2_iff_integrable hW_int hW_pd).mp hmem).2

end Witnesses

end PaperLib.MeasureTheory
