/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.GroupTheory.SemidirectProduct.PlanarSimilitude
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.RingTheory.Complex
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Multiplication
import TauCeti.MeasureTheory.Function.Lp.Subtype

/-!
# Unitary Irreducible Representation of $\mathrm{SIM}(2)$ on the Punctured Plane

This module formalizes the unitary irreducible representation $U$ of the planar similitude group
$\mathrm{SIM}(2)$ (`Similitude.Similitude2D`) on the punctured-plane Hilbert space
$\mathcal{H} = L^2(\mathbb{C}, \mathrm{d}^2\mathbf{x}) \simeq
L^2(\mathbb{R}_*^2, \mathrm{d}^2\mathbf{x})$:

1. **Punctured-plane Hilbert space (`PaperLib.MeasureTheory.PuncturedPlaneL2`,
   `PaperLib.MeasureTheory.puncturedPlaneSubtypeL2`,
   `PaperLib.MeasureTheory.puncturedPlaneSubtypeEquiv`)**: identification of
   $L^2(\mathbb{R}^2 \setminus \{0\}, \mathrm{d}^2\mathbf{x})$ with
   $L^2(\mathbb{C}, \mathrm{d}^2\mathbf{x})$ via `EuclideanGeometry.planarComplexEquiv` and
   `Measure.measurePreserving_subtype_coe` using Lebesgue-nullity of $\{0\}$.
2. **Pointwise representation kernel (`PaperLib.MeasureTheory.similitudeRepFun`)**:
   $(U(\mathbf{q}, \mathbf{p})\psi)(\mathbf{x}) =
   |\mathbf{q}|^{-1} e^{i \mathrm{Re}(\overline{\mathbf{p}}\,\mathbf{x})}
   \psi(\mathbf{x} / \mathbf{q})$,
   together with identity, group multiplication, formal $L^2$-adjoint, and $L^2$-norm preservation
   laws.
3. **Unitary representation operators (`PaperLib.MeasureTheory.similitudeRepOp`,
   `PaperLib.MeasureTheory.similitudeUnitaryRep`)**: bundled linear isometry equivalences
   `PuncturedPlaneL2 ≃ₗᵢ[ℂ] PuncturedPlaneL2`, group homomorphism into
   `PuncturedPlaneL2 →ₗᵢ[ℂ] PuncturedPlaneL2`, inverse-adjoint identity, and Hilbert-space
   adjoints.
4. **Strong continuity and topological irreducibility
   (`PaperLib.MeasureTheory.continuous_similitudeRepOp_apply`,
   `PaperLib.MeasureTheory.exists_eq_smul_id_of_commute_similitudeRepOp`)**: strong orbit continuity
   on $\mathrm{SIM}(2)$ via compactly supported continuous approximation and $L^2$ dominated
   convergence, and Schur's lemma showing that every bounded operator commuting with
   $U(\mathbf{q}, \mathbf{p})$ for all $(\mathbf{q}, \mathbf{p}) \in \mathrm{SIM}(2)$ is a scalar
   multiple of the identity.

## Main declarations

* `PaperLib.MeasureTheory.PuncturedPlaneL2`, `PaperLib.MeasureTheory.puncturedPlaneSubtypeL2`,
  `PaperLib.MeasureTheory.puncturedPlaneSubtypeEquiv`,
  `PaperLib.MeasureTheory.coeFn_puncturedPlaneSubtypeEquiv_symm`,
  `PaperLib.MeasureTheory.coeFn_puncturedPlaneSubtypeEquiv`.
* `PaperLib.MeasureTheory.similitudeRepFun`, `PaperLib.MeasureTheory.similitudeRepFun_def`,
  `PaperLib.MeasureTheory.similitudeRepFun_one`, `PaperLib.MeasureTheory.similitudeRepFun_mul`,
  `PaperLib.MeasureTheory.similitudeRepFun_adjoint`,
  `PaperLib.MeasureTheory.eLpNorm_similitudeRepFun_eq`,
  `PaperLib.MeasureTheory.memLp_similitudeRepFun`.
* `PaperLib.MeasureTheory.similitudeRepOp`, `PaperLib.MeasureTheory.similitudeRepOp_apply_ae`,
  `PaperLib.MeasureTheory.similitudeRepOp_one`, `PaperLib.MeasureTheory.similitudeRepOp_mul`,
  `PaperLib.MeasureTheory.similitudeRepOp_symm_eq_inv`,
  `PaperLib.MeasureTheory.inner_similitudeRepOp_left`,
  `PaperLib.MeasureTheory.adjoint_similitudeRepOp`, `PaperLib.MeasureTheory.similitudeUnitaryRep`,
  `PaperLib.MeasureTheory.similitudeUnitaryRep_apply`.
* `PaperLib.MeasureTheory.continuous_similitudeRepOp_apply`,
  `PaperLib.MeasureTheory.continuous_similitudeRepOp_apply_prod`,
  `PaperLib.MeasureTheory.exists_eq_smul_id_of_commute_similitudeRepOp`.

## References

* S. Twareque Ali, Jean-Pierre Antoine, and Jean-Pierre Gazeau, *Coherent States, Wavelets, and
  Their Generalizations*, Springer, 2013, `doi:10.1007/978-1-4614-8535-3`.
* Jean-Pierre Gazeau, Tomoi Koide, and Romain Murenzi, *2-D covariant affine integral
  quantization(s)*, Advances in Operator Theory (2020), `doi:10.1007/s43036-020-00039-9`.
* Walter Rudin, *Real and Complex Analysis*, McGraw-Hill, 1987.
-/

public section

noncomputable section

open Complex EuclideanGeometry Filter MeasureTheory Set Similitude Topology
open scoped BoundedContinuousFunction ComplexConjugate ENNReal FourierTransform
  InnerProductSpace Real SchwartzMap

namespace PaperLib.MeasureTheory

/-! ### 1. Punctured-Plane $L^2$ Hilbert Space -/

/-- The complex Hilbert space $L^2(\mathbb{C}, \mathrm{d}^2\mathbf{x})$ modeling square-integrable
wavefunctions on the punctured plane. -/
abbrev PuncturedPlaneL2 : Type :=
  Lp ℂ 2 (volume : Measure ℂ)

section PuncturedPlane

/-- Lebesgue measure on the punctured Euclidean plane `{x : ℝ² // x ≠ 0}` inherited from `ℝ²`. -/
local instance instMeasureSpacePuncturedPlaneSubtype :
    MeasureSpace {x : EuclideanSpace ℝ (Fin 2) // x ≠ 0} :=
  Measure.Subtype.measureSpace

/-- The complex Hilbert space $L^2(\mathbb{R}_*^2, \mathrm{d}^2\mathbf{x})$ on the punctured
Euclidean plane $\mathbb{R}^2 \setminus \{0\}$ with the restricted Lebesgue measure. -/
abbrev puncturedPlaneSubtypeL2 : Type :=
  Lp ℂ 2 (volume : Measure {x : EuclideanSpace ℝ (Fin 2) // x ≠ 0})

private lemma measurableSet_puncturedPlane :
    MeasurableSet ({x : EuclideanSpace ℝ (Fin 2) | x ≠ 0}) :=
  (isClosed_singleton (x := (0 : EuclideanSpace ℝ (Fin 2)))).isOpen_compl.measurableSet

private lemma restrict_puncturedPlane_volume :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict {x | x ≠ 0} = volume := by
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [ae_iff, show {a : EuclideanSpace ℝ (Fin 2) | a ∉ {x | x ≠ 0}} = {0} by ext; simp]
  exact measure_singleton (0 : EuclideanSpace ℝ (Fin 2))

/-- Canonical unitary equivalence $L^2(\mathbb{R}_*^2, \mathrm{d}^2\mathbf{x}) \simeq_{\mathbb{C}}
L^2(\mathbb{C}, \mathrm{d}^2\mathbf{x})$ induced by `planarComplexEquiv` and the subtype inclusion
of $\mathbb{R}^2 \setminus \{0\}$ into $\mathbb{R}^2$. -/
def puncturedPlaneSubtypeEquiv : puncturedPlaneSubtypeL2 ≃ₗᵢ[ℂ] PuncturedPlaneL2 :=
  (Lp.comapSubtypeEquivₗᵢ ℂ (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      measurableSet_puncturedPlane).symm.trans
    ((TauCeti.castLpₗᵢ (𝕜 := ℂ) restrict_puncturedPlane_volume).trans
      (Lp.compMeasurePreservingₗᵢEquiv ℂ planarComplexEquiv.symm.measurePreserving
        planarComplexEquiv.measurePreserving
        (Filter.EventuallyEq.of_eq (funext planarComplexEquiv.symm_apply_apply))))

/-- Almost-everywhere evaluation of the inverse equivalence `puncturedPlaneSubtypeEquiv.symm` via
precomposition with `planarComplexEquiv`. -/
theorem coeFn_puncturedPlaneSubtypeEquiv_symm (ψ : PuncturedPlaneL2) :
    (puncturedPlaneSubtypeEquiv.symm ψ : {x : EuclideanSpace ℝ (Fin 2) // x ≠ 0} → ℂ) =ᵐ[volume]
      fun x ↦ ψ (planarComplexEquiv x.1) := by
  have h1 := Lp.coeFn_comapSubtypeEquivₗᵢ (𝕜 := ℂ)
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2)))) measurableSet_puncturedPlane
    (((TauCeti.castLpₗᵢ (𝕜 := ℂ) restrict_puncturedPlane_volume).trans
      (Lp.compMeasurePreservingₗᵢEquiv ℂ planarComplexEquiv.symm.measurePreserving
        planarComplexEquiv.measurePreserving
        (Filter.EventuallyEq.of_eq (funext planarComplexEquiv.symm_apply_apply)))).symm ψ)
  have h2 := Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ
    planarComplexEquiv.symm.measurePreserving planarComplexEquiv.measurePreserving
    (Filter.EventuallyEq.of_eq (funext planarComplexEquiv.symm_apply_apply)) ψ
  have h3 : (TauCeti.castLpₗᵢ (𝕜 := ℂ) restrict_puncturedPlane_volume).symm
      ((Lp.compMeasurePreservingₗᵢEquiv ℂ planarComplexEquiv.symm.measurePreserving
        planarComplexEquiv.measurePreserving
        (Filter.EventuallyEq.of_eq (funext planarComplexEquiv.symm_apply_apply))).symm ψ) =ᵐ[
          volume.restrict {x | x ≠ 0}]
      fun x ↦ ψ (planarComplexEquiv x) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [h2] with x hx2
    rw [TauCeti.castLpₗᵢ_symm, TauCeti.coeFn_castLpₗᵢ]
    exact hx2
  have h4 := (ae_restrict_iff_subtype measurableSet_puncturedPlane).1 h3
  filter_upwards [h1, h4] with x hx1 hx4
  exact hx1.trans hx4

/-- Almost-everywhere evaluation of `puncturedPlaneSubtypeEquiv` on $\mathbb{C} \setminus \{0\}$. -/
theorem coeFn_puncturedPlaneSubtypeEquiv (ψ : puncturedPlaneSubtypeL2) :
    ∀ᵐ z : ℂ, ∀ hz : planarComplexEquiv.symm z ≠ 0,
      puncturedPlaneSubtypeEquiv ψ z = ψ ⟨planarComplexEquiv.symm z, hz⟩ := by
  set φ : PuncturedPlaneL2 := puncturedPlaneSubtypeEquiv ψ
  have hψ : ψ = puncturedPlaneSubtypeEquiv.symm φ :=
    (puncturedPlaneSubtypeEquiv.symm_apply_apply ψ).symm
  have hae_sub : ∀ᵐ x : {x : EuclideanSpace ℝ (Fin 2) // x ≠ 0},
      φ (planarComplexEquiv x.1) = ψ x := by
    filter_upwards [coeFn_puncturedPlaneSubtypeEquiv_symm φ] with x hx
    rw [hψ, hx]
  have hae_euc : ∀ᵐ x : EuclideanSpace ℝ (Fin 2),
      ∀ hx : x ≠ 0, φ (planarComplexEquiv x) = ψ ⟨x, hx⟩ := by
    have hres : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂(volume.restrict {x | x ≠ 0}),
        ∀ hx : x ≠ 0, φ (planarComplexEquiv x) = ψ ⟨x, hx⟩ := by
      rw [ae_restrict_iff_subtype measurableSet_puncturedPlane]
      filter_upwards [hae_sub] with x hx _
      exact hx
    rwa [restrict_puncturedPlane_volume] at hres
  filter_upwards [planarComplexEquiv.symm.measurePreserving.quasiMeasurePreserving.ae hae_euc]
    with z hz hz_ne
  simpa using hz hz_ne

end PuncturedPlane

/-! ### 2. Pointwise Action, Group Laws, Adjoint, and $L^2$ Isometry -/

/-- Pointwise action of `Similitude2D` on functions $\psi : \mathbb{C} \to \mathbb{C}$ given by
$(U(\mathbf{q}, \mathbf{p})\psi)(\mathbf{x}) =
|\mathbf{q}|^{-1} e^{i \mathrm{Re}(\overline{\mathbf{p}}\,\mathbf{x})}
\psi(\mathbf{x}/\mathbf{q})$. -/
@[expose] def similitudeRepFun (g : Similitude2D) (ψ : ℂ → ℂ) (x : ℂ) : ℂ :=
  Complex.exp (Complex.I * (⟪g.shift, x⟫_ℝ : ℂ)) / (‖(g.scale : ℂ)‖ : ℂ) * ψ (x / (g.scale : ℂ))

/-- Definitional unfolding of `similitudeRepFun`. -/
lemma similitudeRepFun_def (g : Similitude2D) (ψ : ℂ → ℂ) (x : ℂ) :
    similitudeRepFun g ψ x =
      Complex.exp (Complex.I * (⟪g.shift, x⟫_ℝ : ℂ)) / (‖(g.scale : ℂ)‖ : ℂ) *
        ψ (x / (g.scale : ℂ)) :=
  rfl

/-- The identity element of `Similitude2D` acts as the identity on $\mathbb{C} \to \mathbb{C}$. -/
@[simp, grind =] lemma similitudeRepFun_one (ψ : ℂ → ℂ) (x : ℂ) :
    similitudeRepFun 1 ψ x = ψ x := by
  simp [similitudeRepFun_def]

private lemma real_inner_div_star_left (p q x : ℂ) :
    ⟪p / star q, x⟫_ℝ = ⟪p, x / q⟫_ℝ := by
  simp only [Complex.inner, map_div₀, Complex.star_def, Complex.conj_conj]
  congr 1
  ring

private lemma real_inner_neg_star_mul_left (p q y : ℂ) :
    ⟪-star q * p, y⟫_ℝ = -⟪p, q * y⟫_ℝ := by
  simp only [Complex.inner, map_neg, map_mul, Complex.star_def, Complex.conj_conj]
  rw [← Complex.neg_re]
  congr 1
  ring

/-- Pointwise group multiplication law for `similitudeRepFun`. -/
lemma similitudeRepFun_mul (g₁ g₂ : Similitude2D) (ψ : ℂ → ℂ) (x : ℂ) :
    similitudeRepFun g₁ (similitudeRepFun g₂ ψ) x = similitudeRepFun (g₁ * g₂) ψ x := by
  simp only [similitudeRepFun_def, Similitude2D.mul_scale, Similitude2D.mul_shift, Units.val_mul,
    norm_mul, Complex.ofReal_mul]
  rw [div_div, inner_add_left, real_inner_div_star_left, Complex.ofReal_add, mul_add,
    Complex.exp_add]
  ring

private lemma norm_exp_I_mul_real (r : ℝ) :
    ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

private lemma norm_similitudeRepFun (g : Similitude2D) (ψ : ℂ → ℂ) (x : ℂ) :
    ‖similitudeRepFun g ψ x‖ = ‖(g.scale : ℂ)‖⁻¹ * ‖ψ (x / (g.scale : ℂ))‖ := by
  rw [similitudeRepFun_def, norm_mul, norm_div, norm_exp_I_mul_real, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), one_div]

private lemma map_mul_left_volume_complex {w : ℂ} (hw : w ≠ 0) :
    Measure.map (fun z : ℂ ↦ w * z) volume = ENNReal.ofReal (‖w‖ ^ 2)⁻¹ • volume := by
  let L : ℂ →ₗ[ℝ] ℂ := Algebra.lmul ℝ ℂ w
  have hdet : LinearMap.det L = ‖w‖ ^ 2 := by
    rw [← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
  have hdet_ne : LinearMap.det L ≠ 0 := hdet ▸ pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℂ) hdet_ne
  rwa [hdet, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖w‖))] at hmap

private lemma integral_comp_mul_left_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) {w : ℂ} (hw : w ≠ 0) :
    ∫ z : ℂ, f (w * z) = (‖w‖ ^ 2)⁻¹ • ∫ z : ℂ, f z := by
  let e : ℂ ≃ᵐ ℂ :=
    { toFun := fun z ↦ w * z, invFun := fun z ↦ w⁻¹ * z
      left_inv := fun z ↦ by dsimp; rw [← mul_assoc, inv_mul_cancel₀ hw, one_mul]
      right_inv := fun z ↦ by dsimp; rw [← mul_assoc, mul_inv_cancel₀ hw, one_mul]
      measurable_toFun := measurable_const.mul measurable_id
      measurable_invFun := measurable_const.mul measurable_id }
  calc
    ∫ z : ℂ, f (w * z) = ∫ z : ℂ, f z ∂Measure.map e volume := (integral_map_equiv e f).symm
    _ = ∫ z : ℂ, f z ∂(ENNReal.ofReal (‖w‖ ^ 2)⁻¹ • volume) := by
      rw [show (e : ℂ → ℂ) = fun z ↦ w * z from rfl, map_mul_left_volume_complex hw]
    _ = (‖w‖ ^ 2)⁻¹ • ∫ z : ℂ, f z := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg ‖w‖))]

/-- Formal $L^2$-adjoint identity for `similitudeRepFun`: for all $g \in \mathrm{SIM}(2)$ and
$\varphi, \psi : \mathbb{C} \to \mathbb{C}$,
$\int \overline{(U(g)\varphi)(x)}\,\psi(x)\,\mathrm{d}^2x =
\int \overline{\varphi(x)}\,(U(g^{-1})\psi)(x)\,\mathrm{d}^2x$. -/
theorem similitudeRepFun_adjoint (g : Similitude2D) (φ ψ : ℂ → ℂ) :
    ∫ x, star (similitudeRepFun g φ x) * ψ x =
      ∫ x, star (φ x) * similitudeRepFun g⁻¹ ψ x := by
  obtain ⟨q, p⟩ := g
  have hq : (q : ℂ) ≠ 0 := q.ne_zero
  have hnorm : ‖(q : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hcomp := integral_comp_mul_left_complex
    (fun x : ℂ ↦ star (similitudeRepFun ⟨q, p⟩ φ x) * ψ x) hq
  have hscale : ∫ x : ℂ, star (similitudeRepFun ⟨q, p⟩ φ x) * ψ x =
      (‖(q : ℂ)‖ ^ 2 : ℝ) •
        ∫ y : ℂ, star (similitudeRepFun ⟨q, p⟩ φ ((q : ℂ) * y)) * ψ ((q : ℂ) * y) := by
    rw [hcomp, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hnorm), one_smul]
  rw [hscale, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [similitudeRepFun_def, Similitude2D.inv_scale, Similitude2D.inv_shift,
    Units.val_inv_eq_inv_val, norm_inv, Complex.ofReal_inv, star_mul, star_div₀,
    Complex.real_smul, Complex.ofReal_pow, div_inv_eq_mul]
  rw [real_inner_neg_star_mul_left, Complex.ofReal_neg]
  simp only [Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_div_cancel_left₀ y hq]
  have hnorm_c : (‖(q : ℂ)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm
  field_simp [hnorm_c]

private def divScaleMeasurableEquiv (q : ℂˣ) : ℂ ≃ᵐ ℂ where
  toFun x := x / (q : ℂ)
  invFun y := (q : ℂ) * y
  left_inv x := mul_div_cancel₀ x q.ne_zero
  right_inv y := mul_div_cancel_left₀ y q.ne_zero
  measurable_toFun := measurable_id.div_const _
  measurable_invFun := measurable_const.mul measurable_id

private lemma map_divScaleMeasurableEquiv (q : ℂˣ) :
    Measure.map (divScaleMeasurableEquiv q) volume = ENNReal.ofReal (‖(q : ℂ)‖ ^ 2) • volume := by
  have hfun : (divScaleMeasurableEquiv q : ℂ → ℂ) = fun x ↦ (q : ℂ)⁻¹ * x := by
    ext x; exact div_eq_inv_mul x (q : ℂ)
  rw [hfun, map_mul_left_volume_complex (inv_ne_zero q.ne_zero), norm_inv, inv_pow, inv_inv]

private lemma quasiMeasurePreserving_divScale (q : ℂˣ) :
    QuasiMeasurePreserving (divScaleMeasurableEquiv q) volume volume := by
  refine ⟨(divScaleMeasurableEquiv q).measurable.aemeasurable, ?_⟩
  rw [map_divScaleMeasurableEquiv]
  exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _

private lemma aestronglyMeasurable_similitudeRepFun (g : Similitude2D) {ψ : ℂ → ℂ}
    (hψ : AEStronglyMeasurable ψ volume) :
    AEStronglyMeasurable (similitudeRepFun g ψ) volume := by
  have hcomp : AEStronglyMeasurable (fun x ↦ ψ (x / (g.scale : ℂ))) volume :=
    hψ.comp_quasiMeasurePreserving (quasiMeasurePreserving_divScale g.scale)
  exact (by fun_prop : Continuous fun x : ℂ ↦
    Complex.exp (Complex.I * (⟪g.shift, x⟫_ℝ : ℂ)) /
      (‖(g.scale : ℂ)‖ : ℂ)).aestronglyMeasurable.mul hcomp

/-- `similitudeRepFun g` preserves the $L^2$ seminorm `eLpNorm · 2 volume` for every
$\psi : \mathbb{C} \to \mathbb{C}$. -/
theorem eLpNorm_similitudeRepFun_eq (g : Similitude2D) (ψ : ℂ → ℂ) :
    eLpNorm (similitudeRepFun g ψ) 2 volume = eLpNorm ψ 2 volume := by
  by_cases hψ : AEStronglyMeasurable ψ volume
  · set q : ℂ := (g.scale : ℂ)
    have hnorm : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr g.scale.ne_zero
    have hmeas₁ : AEStronglyMeasurable (similitudeRepFun g ψ) volume :=
      aestronglyMeasurable_similitudeRepFun g hψ
    have hmeas₂ : AEStronglyMeasurable (‖q‖⁻¹ • (ψ ∘ divScaleMeasurableEquiv g.scale)) volume :=
      (hψ.comp_quasiMeasurePreserving (quasiMeasurePreserving_divScale g.scale)).const_smul _
    have hcongr : eLpNorm (similitudeRepFun g ψ) 2 volume =
        eLpNorm (‖q‖⁻¹ • (ψ ∘ divScaleMeasurableEquiv g.scale)) 2 volume := by
      refine eLpNorm_congr_norm_ae hmeas₁ hmeas₂ (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [norm_similitudeRepFun, Pi.smul_apply, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg q))]
      rfl
    have hpow : ENNReal.ofReal (‖q‖ ^ 2) ^ ((1 : ℝ) / 2) = ‖q‖ₑ := by
      have hpos : 0 < ‖q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr g.scale.ne_zero)
      rw [ENNReal.ofReal_rpow_of_pos hpos, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg q)]
      norm_num
    rw [hcongr, eLpNorm_const_smul,
      ← (divScaleMeasurableEquiv g.scale).measurableEmbedding.eLpNorm_map_measure,
      map_divScaleMeasurableEquiv,
      eLpNorm_smul_measure_of_ne_top (by simp), ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, hpow, eNorm_inv hnorm, eNorm_norm, smul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel (eNorm_ne_zero.mpr g.scale.ne_zero) eNorm_ne_top, one_mul]
    exact hψ
  · have hnot : ¬ AEStronglyMeasurable (similitudeRepFun g ψ) volume := fun h ↦
      hψ ((aestronglyMeasurable_similitudeRepFun g⁻¹ h).congr
        (Filter.Eventually.of_forall fun x ↦ by
          rw [similitudeRepFun_mul, inv_mul_cancel, similitudeRepFun_one]))
    rw [eLpNorm_of_not_aestronglyMeasurable hnot, eLpNorm_of_not_aestronglyMeasurable hψ]

/-- `similitudeRepFun g` preserves square-integrability `MemLp · 2 volume`. -/
theorem memLp_similitudeRepFun (g : Similitude2D) {ψ : ℂ → ℂ} (hψ : MemLp ψ 2 volume) :
    MemLp (similitudeRepFun g ψ) 2 volume := by
  rw [memLp_iff, eLpNorm_similitudeRepFun_eq]
  exact hψ.eLpNorm_lt_top

/-! ### 3. Bundled Unitary Operator and Group Homomorphism -/

private def similitudeRepLI (g : Similitude2D) : PuncturedPlaneL2 →ₗᵢ[ℂ] PuncturedPlaneL2 where
  toFun ψ := (memLp_similitudeRepFun g (Lp.memLp ψ)).toLp (similitudeRepFun g ψ)
  map_add' φ ψ := Lp.ext <| by
    have hadd := (quasiMeasurePreserving_divScale g.scale).ae_eq_comp (Lp.coeFn_add φ ψ)
    filter_upwards [(memLp_similitudeRepFun g (Lp.memLp (φ + ψ))).coeFn_toLp,
      Lp.coeFn_add ((memLp_similitudeRepFun g (Lp.memLp φ)).toLp (similitudeRepFun g φ))
        ((memLp_similitudeRepFun g (Lp.memLp ψ)).toLp (similitudeRepFun g ψ)),
      (memLp_similitudeRepFun g (Lp.memLp φ)).coeFn_toLp,
      (memLp_similitudeRepFun g (Lp.memLp ψ)).coeFn_toLp,
      hadd] with x h1 h2 h3 h4 h5
    have h5' : (φ + ψ : PuncturedPlaneL2) (x / (g.scale : ℂ)) =
        φ (x / (g.scale : ℂ)) + ψ (x / (g.scale : ℂ)) := h5
    rw [h1, h2, Pi.add_apply, h3, h4, similitudeRepFun_def, h5',
      similitudeRepFun_def, similitudeRepFun_def, mul_add]
  map_smul' c ψ := Lp.ext <| by
    have hsmul := (quasiMeasurePreserving_divScale g.scale).ae_eq_comp (Lp.coeFn_smul c ψ)
    filter_upwards [(memLp_similitudeRepFun g (Lp.memLp (c • ψ))).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_similitudeRepFun g (Lp.memLp ψ)).toLp (similitudeRepFun g ψ)),
      (memLp_similitudeRepFun g (Lp.memLp ψ)).coeFn_toLp,
      hsmul] with x h1 h2 h3 h4
    have h4' : (c • ψ : PuncturedPlaneL2) (x / (g.scale : ℂ)) =
        c * ψ (x / (g.scale : ℂ)) := h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, smul_eq_mul,
      similitudeRepFun_def, h4', similitudeRepFun_def]
    ring
  norm_map' ψ := by
    change ‖(memLp_similitudeRepFun g (Lp.memLp ψ)).toLp (similitudeRepFun g ψ)‖ = ‖ψ‖
    rw [Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (memLp_similitudeRepFun g (Lp.memLp ψ)).coeFn_toLp,
      eLpNorm_similitudeRepFun_eq]

private lemma coeFn_similitudeRepLI (g : Similitude2D) (ψ : PuncturedPlaneL2) :
    (similitudeRepLI g ψ : ℂ → ℂ) =ᵐ[volume] similitudeRepFun g ψ :=
  (memLp_similitudeRepFun g (Lp.memLp ψ)).coeFn_toLp

private lemma similitudeRepLI_one (ψ : PuncturedPlaneL2) :
    similitudeRepLI 1 ψ = ψ :=
  Lp.ext <| (coeFn_similitudeRepLI 1 ψ).trans (Filter.Eventually.of_forall (similitudeRepFun_one ψ))

private lemma similitudeRepLI_mul (g₁ g₂ : Similitude2D) (ψ : PuncturedPlaneL2) :
    similitudeRepLI (g₁ * g₂) ψ = similitudeRepLI g₁ (similitudeRepLI g₂ ψ) := by
  refine Lp.ext ?_
  have hcomp := (quasiMeasurePreserving_divScale g₁.scale).ae_eq_comp
    (coeFn_similitudeRepLI g₂ ψ)
  filter_upwards [coeFn_similitudeRepLI (g₁ * g₂) ψ,
    coeFn_similitudeRepLI g₁ (similitudeRepLI g₂ ψ), hcomp] with x h12 h1 h2
  rw [h12, h1, ← similitudeRepFun_mul]
  simp only [similitudeRepFun_def]
  congr 1
  exact h2.symm

/-- Unitary representation operator $U(g) : L^2(\mathbb{C}) \simeq_{\mathbb{C}} L^2(\mathbb{C})$
for $g \in \mathrm{SIM}(2)$. -/
def similitudeRepOp (g : Similitude2D) : PuncturedPlaneL2 ≃ₗᵢ[ℂ] PuncturedPlaneL2 :=
  LinearIsometryEquiv.ofLinearIsometry (similitudeRepLI g) (similitudeRepLI g⁻¹)
    (LinearMap.ext fun ψ ↦ by
      change similitudeRepLI g (similitudeRepLI g⁻¹ ψ) = ψ
      rw [← similitudeRepLI_mul, mul_inv_cancel, similitudeRepLI_one])
    (LinearMap.ext fun ψ ↦ by
      change similitudeRepLI g⁻¹ (similitudeRepLI g ψ) = ψ
      rw [← similitudeRepLI_mul, inv_mul_cancel, similitudeRepLI_one])

/-- Almost-everywhere evaluation of `similitudeRepOp g ψ` via `similitudeRepFun g ψ`. -/
theorem similitudeRepOp_apply_ae (g : Similitude2D) (ψ : PuncturedPlaneL2) :
    (similitudeRepOp g ψ : ℂ → ℂ) =ᵐ[volume] similitudeRepFun g ψ :=
  (memLp_similitudeRepFun g (Lp.memLp ψ)).coeFn_toLp

/-- The identity element of `Similitude2D` acts as the identity unitary operator. -/
@[simp] theorem similitudeRepOp_one :
    similitudeRepOp 1 = LinearIsometryEquiv.refl ℂ PuncturedPlaneL2 :=
  LinearIsometryEquiv.ext similitudeRepLI_one

/-- Group multiplication law $U(g_1 g_2)\psi = U(g_1)(U(g_2)\psi)$ on `PuncturedPlaneL2`. -/
theorem similitudeRepOp_mul (g₁ g₂ : Similitude2D) (ψ : PuncturedPlaneL2) :
    similitudeRepOp (g₁ * g₂) ψ = similitudeRepOp g₁ (similitudeRepOp g₂ ψ) :=
  similitudeRepLI_mul g₁ g₂ ψ

/-- The inverse unitary operator $(U(g))^{-1}$ equals $U(g^{-1})$. -/
@[simp] theorem similitudeRepOp_symm_eq_inv (g : Similitude2D) (ψ : PuncturedPlaneL2) :
    (similitudeRepOp g).symm ψ = similitudeRepOp g⁻¹ ψ := by
  apply (similitudeRepOp g).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← similitudeRepOp_mul, mul_inv_cancel,
    similitudeRepOp_one]
  rfl

/-- Unitary adjoint pairing
$\langle U(g)\varphi, \psi \rangle = \langle \varphi, U(g^{-1})\psi \rangle$
on `PuncturedPlaneL2`. -/
theorem inner_similitudeRepOp_left (g : Similitude2D) (φ ψ : PuncturedPlaneL2) :
    ⟪similitudeRepOp g φ, ψ⟫_ℂ = ⟪φ, similitudeRepOp g⁻¹ ψ⟫_ℂ := by
  calc
    ⟪similitudeRepOp g φ, ψ⟫_ℂ
        = ⟪similitudeRepOp g φ, similitudeRepOp g ((similitudeRepOp g).symm ψ)⟫_ℂ := by
          rw [LinearIsometryEquiv.apply_symm_apply]
    _ = ⟪φ, (similitudeRepOp g).symm ψ⟫_ℂ := (similitudeRepOp g).inner_map_map φ _
    _ = ⟪φ, similitudeRepOp g⁻¹ ψ⟫_ℂ := by rw [similitudeRepOp_symm_eq_inv]

/-- The Hilbert-space adjoint $(U(g))^\dagger$ equals $U(g^{-1})$. -/
@[simp] theorem adjoint_similitudeRepOp (g : Similitude2D) :
    ContinuousLinearMap.adjoint (similitudeRepOp g).toLinearIsometry.toContinuousLinearMap =
      (similitudeRepOp g⁻¹).toLinearIsometry.toContinuousLinearMap := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun φ ψ ↦ ?_).symm
  calc
    ⟪similitudeRepOp g⁻¹ φ, ψ⟫_ℂ
        = ⟪similitudeRepOp g (similitudeRepOp g⁻¹ φ), similitudeRepOp g ψ⟫_ℂ :=
          ((similitudeRepOp g).inner_map_map _ _).symm
    _ = ⟪φ, similitudeRepOp g ψ⟫_ℂ := by
          rw [← similitudeRepOp_mul, mul_inv_cancel, similitudeRepOp_one]
          rfl

/-- Unitary group representation
$U : \mathrm{SIM}(2) \to* (L^2(\mathbb{C}) \to_{\mathbb{C}} L^2(\mathbb{C}))$
sending $g$ to the linear isometry underlying `similitudeRepOp g`. -/
@[expose] def similitudeUnitaryRep :
    Similitude2D →* (PuncturedPlaneL2 →ₗᵢ[ℂ] PuncturedPlaneL2) where
  toFun g := (similitudeRepOp g).toLinearIsometry
  map_one' := LinearIsometry.ext fun ψ ↦ by simp [similitudeRepOp_one]
  map_mul' g₁ g₂ := LinearIsometry.ext fun ψ ↦ similitudeRepOp_mul g₁ g₂ ψ

/-- Evaluation of `similitudeUnitaryRep` at $g \in \mathrm{SIM}(2)$. -/
@[simp] lemma similitudeUnitaryRep_apply (g : Similitude2D) :
    similitudeUnitaryRep g = (similitudeRepOp g).toLinearIsometry :=
  rfl

/-! ### 4. Strong Continuity and Topological Irreducibility (Schur's Lemma) -/

private lemma continuous_similitudeRepOp_apply_compactSupport {φ : ℂ → ℂ}
    (hφ_supp : HasCompactSupport φ) (hφ_cont : Continuous φ) (hφ_mem : MemLp φ 2 volume) :
    Continuous (fun z : ℂˣ × ℂ ↦ similitudeRepOp ⟨z.1, z.2⟩ (hφ_mem.toLp φ)) := by
  have : FirstCountableTopology ℂˣ :=
    (Units.isInducing_embedProduct (M := ℂ)).firstCountableTopology
  rw [continuous_iff_continuousAt]
  intro z₀
  set q₀ : ℂ := (z₀.1 : ℂ)
  have hq₀ : q₀ ≠ 0 := z₀.1.ne_zero
  have hq₀_pos : 0 < ‖q₀‖ := norm_pos_iff.mpr hq₀
  obtain ⟨R₀, hR₀⟩ := hφ_supp.isCompact.isBounded.subset_closedBall 0
  set R : ℝ := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right _ _
  have hR_supp : ∀ y ∈ tsupport φ, ‖y‖ ≤ R := fun y hy ↦
    (mem_closedBall_zero_iff.1 (hR₀ hy)).trans (le_max_left _ _)
  obtain ⟨M, hM⟩ := hφ_supp.exists_bound_of_continuous hφ_cont
  have hM_nonneg : 0 ≤ M := (norm_nonneg (φ 0)).trans (hM 0)
  set U : Set (ℂˣ × ℂ) := {z : ℂˣ × ℂ | ‖(z.1 : ℂ) - q₀‖ < ‖q₀‖ / 2}
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_norm.comp ((Units.continuous_val.comp continuous_fst).sub
      continuous_const)) continuous_const
  have hz₀_U : z₀ ∈ U := by
    change ‖(z₀.1 : ℂ) - q₀‖ < ‖q₀‖ / 2
    simp [q₀, hq₀_pos]
  have hU_nhds : U ∈ 𝓝 z₀ := hU_open.mem_nhds hz₀_U
  set C : ℝ := (4 / ‖q₀‖) * M
  set bound : ℂ → ℝ := (Metric.closedBall (0 : ℂ) (2 * ‖q₀‖ * R)).indicator (fun _ ↦ C)
  have hbound_mem : MemLp bound 2 volume := by
    have h1 := Lp.memLp (indicatorConstLp (2 : ℝ≥0∞)
      (s := Metric.closedBall (0 : ℂ) (2 * ‖q₀‖ * R))
      measurableSet_closedBall (measure_closedBall_lt_top (μ := (volume : Measure ℂ))).ne C)
    refine h1.ae_eq ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2)
      (s := Metric.closedBall (0 : ℂ) (2 * ‖q₀‖ * R))
      (hs := measurableSet_closedBall)
      (hμs := (measure_closedBall_lt_top (μ := (volume : Measure ℂ))).ne) (c := C)] with x hx
    exact hx
  have hpoint_bound : ∀ z ∈ U, ∀ x : ℂ,
      ‖similitudeRepFun ⟨z.1, z.2⟩ φ x‖ ≤
        (Metric.closedBall (0 : ℂ) (2 * ‖q₀‖ * R)).indicator (fun _ ↦ (2 / ‖q₀‖) * M) x := by
    intro z hz x
    have hz_sub : ‖(z.1 : ℂ) - q₀‖ < ‖q₀‖ / 2 := hz
    have hz_upper : ‖(z.1 : ℂ)‖ ≤ 2 * ‖q₀‖ := by
      have h1 : ‖(z.1 : ℂ)‖ ≤ ‖(z.1 : ℂ) - q₀‖ + ‖q₀‖ := by
        calc ‖(z.1 : ℂ)‖ = ‖((z.1 : ℂ) - q₀) + q₀‖ := by ring_nf
          _ ≤ ‖(z.1 : ℂ) - q₀‖ + ‖q₀‖ := norm_add_le _ _
      linarith
    have hz_lower : ‖q₀‖ / 2 < ‖(z.1 : ℂ)‖ := by
      have h1 : ‖q₀‖ ≤ ‖(z.1 : ℂ)‖ + ‖(z.1 : ℂ) - q₀‖ := by
        calc ‖q₀‖ = ‖(z.1 : ℂ) - ((z.1 : ℂ) - q₀)‖ := by ring_nf
          _ ≤ ‖(z.1 : ℂ)‖ + ‖(z.1 : ℂ) - q₀‖ := norm_sub_le _ _
      linarith
    have hz_inv : ‖(z.1 : ℂ)‖⁻¹ ≤ 2 / ‖q₀‖ := by
      rw [inv_eq_one_div, div_le_div_iff₀ (norm_pos_iff.mpr z.1.ne_zero) hq₀_pos]
      linarith
    by_cases hx_ball : x ∈ Metric.closedBall (0 : ℂ) (2 * ‖q₀‖ * R)
    · rw [Set.indicator_of_mem hx_ball, norm_similitudeRepFun]
      exact mul_le_mul hz_inv (hM _) (norm_nonneg _) (by positivity)
    · rw [Set.indicator_of_notMem hx_ball]
      have hx_gt : 2 * ‖q₀‖ * R < ‖x‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hx_ball
      have hdiv_gt : R < ‖x / (z.1 : ℂ)‖ := by
        rw [norm_div, lt_div_iff₀ (norm_pos_iff.mpr z.1.ne_zero)]
        calc R * ‖(z.1 : ℂ)‖ ≤ R * (2 * ‖q₀‖) := mul_le_mul_of_nonneg_left hz_upper hR_nonneg
          _ = 2 * ‖q₀‖ * R := by ring
          _ < ‖x‖ := hx_gt
      have hnot_supp : x / (z.1 : ℂ) ∉ tsupport φ := fun hmem ↦
        (not_le_of_gt hdiv_gt) (hR_supp _ hmem)
      rw [similitudeRepFun_def, image_eq_zero_of_notMem_tsupport hnot_supp, mul_zero, norm_zero]
  have hlim_eLp : Tendsto
      (fun z : ℂˣ × ℂ ↦
        eLpNorm (similitudeRepFun ⟨z.1, z.2⟩ φ - similitudeRepFun ⟨z₀.1, z₀.2⟩ φ) 2 volume)
      (𝓝 z₀) (𝓝 0) := by
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (m := volume) (l := 𝓝 z₀) (C := 1)
      ENNReal.coe_ne_top ?_ hbound_mem ?_ ?_
    · exact Filter.Eventually.of_forall fun z ↦
        (memLp_similitudeRepFun ⟨z.1, z.2⟩ hφ_mem).aestronglyMeasurable
    · filter_upwards [hU_nhds] with z hz
      refine Filter.Eventually.of_forall fun x ↦ ?_
      rw [ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := hpoint_bound z hz x
      have h2 := hpoint_bound z₀ hz₀_U x
      refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
      by_cases hx : x ∈ Metric.closedBall (0 : ℂ) (2 * ‖q₀‖ * R)
      · simp [bound, C, hx, abs_of_nonneg hM_nonneg]; ring
      · simp [bound, hx]
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      have hcont_x : Continuous (fun z : ℂˣ × ℂ ↦ similitudeRepFun ⟨z.1, z.2⟩ φ x) := by
        simp only [similitudeRepFun_def]
        refine Continuous.mul (Continuous.div ?_ ?_ fun z ↦
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.1.ne_zero)) ?_
        · refine Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
          exact Continuous.inner continuous_snd continuous_const
        · exact Complex.continuous_ofReal.comp
            (continuous_norm.comp (Units.continuous_val.comp continuous_fst))
        · exact hφ_cont.comp (continuous_const.div (Units.continuous_val.comp continuous_fst)
            fun z ↦ z.1.ne_zero)
      exact hcont_x.continuousAt
  change Tendsto (fun z : ℂˣ × ℂ ↦ similitudeRepOp ⟨z.1, z.2⟩ (hφ_mem.toLp φ)) (𝓝 z₀)
    (𝓝 (similitudeRepOp ⟨z₀.1, z₀.2⟩ (hφ_mem.toLp φ)))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlim_real : Tendsto (fun z : ℂˣ × ℂ ↦
      (eLpNorm (similitudeRepFun ⟨z.1, z.2⟩ φ - similitudeRepFun ⟨z₀.1, z₀.2⟩ φ) 2 volume).toReal)
      (𝓝 z₀) (𝓝 0) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim_eLp
  filter_upwards [(Metric.tendsto_nhds.1 hlim_real) ε hε] with z hz
  have hdist_eq : dist (similitudeRepOp ⟨z.1, z.2⟩ (hφ_mem.toLp φ))
      (similitudeRepOp ⟨z₀.1, z₀.2⟩ (hφ_mem.toLp φ)) =
      (eLpNorm (similitudeRepFun ⟨z.1, z.2⟩ φ - similitudeRepFun ⟨z₀.1, z₀.2⟩ φ)
        2 volume).toReal := by
    rw [dist_eq_norm, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    have hcomp_z := (quasiMeasurePreserving_divScale z.1).ae_eq_comp hφ_mem.coeFn_toLp
    have hcomp_z₀ := (quasiMeasurePreserving_divScale z₀.1).ae_eq_comp hφ_mem.coeFn_toLp
    filter_upwards [Lp.coeFn_sub (similitudeRepOp ⟨z.1, z.2⟩ (hφ_mem.toLp φ))
      (similitudeRepOp ⟨z₀.1, z₀.2⟩ (hφ_mem.toLp φ)),
      similitudeRepOp_apply_ae ⟨z.1, z.2⟩ (hφ_mem.toLp φ),
      similitudeRepOp_apply_ae ⟨z₀.1, z₀.2⟩ (hφ_mem.toLp φ),
      hcomp_z, hcomp_z₀] with x hsub hz_ae hz₀_ae hcz hcz₀
    change (hφ_mem.toLp φ : ℂ → ℂ) (x / (z.1 : ℂ)) = φ (x / (z.1 : ℂ)) at hcz
    change (hφ_mem.toLp φ : ℂ → ℂ) (x / (z₀.1 : ℂ)) = φ (x / (z₀.1 : ℂ)) at hcz₀
    rw [hsub, Pi.sub_apply, hz_ae, hz₀_ae, Pi.sub_apply,
      similitudeRepFun_def, similitudeRepFun_def, similitudeRepFun_def,
      similitudeRepFun_def, hcz, hcz₀]
  rw [hdist_eq]
  simpa using hz

/-- Strong continuity of `similitudeRepOp` in the `(q, p) ∈ ℂˣ × ℂ` parameterization. -/
theorem continuous_similitudeRepOp_apply_prod (ψ : PuncturedPlaneL2) :
    Continuous (fun z : ℂˣ × ℂ ↦ similitudeRepOp ⟨z.1, z.2⟩ ψ) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  change Tendsto (fun z : ℂˣ × ℂ ↦ similitudeRepOp ⟨z.1, z.2⟩ ψ) (𝓝 z₀)
    (𝓝 (similitudeRepOp ⟨z₀.1, z₀.2⟩ ψ))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨φ, hφ_supp, hφ_eLp, hφ_cont, hφ_mem⟩ :=
    (Lp.memLp ψ).exists_hasCompactSupport_eLpNorm_sub_le ENNReal.coe_ne_top
      (ENNReal.ofReal_pos.mpr hε3).ne'
  set φ₀ : PuncturedPlaneL2 := hφ_mem.toLp φ
  have hnorm_sub : ‖ψ - φ₀‖ ≤ ε / 3 := by
    rw [Lp.norm_def]
    have hae : (⇑(ψ - φ₀) : ℂ → ℂ) =ᵐ[volume] fun x ↦ ψ x - φ x := by
      filter_upwards [Lp.coeFn_sub ψ φ₀, hφ_mem.coeFn_toLp] with x h1 h2
      rw [h1, Pi.sub_apply]
      change ψ x - (hφ_mem.toLp φ : ℂ → ℂ) x = ψ x - φ x
      rw [h2]
    rw [eLpNorm_congr_ae hae]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hφ_eLp).trans_eq
      (ENNReal.toReal_ofReal hε3.le)
  have hcont_at : ContinuousAt (fun z : ℂˣ × ℂ ↦ similitudeRepOp ⟨z.1, z.2⟩ φ₀) z₀ :=
    (continuous_similitudeRepOp_apply_compactSupport hφ_supp hφ_cont hφ_mem).continuousAt
  have hcont_φ₀ := (Metric.tendsto_nhds.1 hcont_at) (ε / 3) hε3
  filter_upwards [hcont_φ₀] with z hz
  have h1 : ‖similitudeRepOp ⟨z.1, z.2⟩ (ψ - φ₀)‖ = ‖ψ - φ₀‖ :=
    (similitudeRepOp ⟨z.1, z.2⟩).norm_map _
  have h2 : ‖similitudeRepOp ⟨z₀.1, z₀.2⟩ (φ₀ - ψ)‖ = ‖ψ - φ₀‖ := by
    rw [(similitudeRepOp ⟨z₀.1, z₀.2⟩).norm_map, norm_sub_rev]
  have hmid : ‖similitudeRepOp ⟨z.1, z.2⟩ φ₀ - similitudeRepOp ⟨z₀.1, z₀.2⟩ φ₀‖ < ε / 3 := by
    simpa [dist_eq_norm] using hz
  rw [dist_eq_norm]
  calc ‖similitudeRepOp ⟨z.1, z.2⟩ ψ - similitudeRepOp ⟨z₀.1, z₀.2⟩ ψ‖
      = ‖similitudeRepOp ⟨z.1, z.2⟩ (ψ - φ₀) +
          (similitudeRepOp ⟨z.1, z.2⟩ φ₀ - similitudeRepOp ⟨z₀.1, z₀.2⟩ φ₀) +
          similitudeRepOp ⟨z₀.1, z₀.2⟩ (φ₀ - ψ)‖ := by
        simp only [map_sub]
        abel_nf
    _ ≤ ‖similitudeRepOp ⟨z.1, z.2⟩ (ψ - φ₀) +
          (similitudeRepOp ⟨z.1, z.2⟩ φ₀ - similitudeRepOp ⟨z₀.1, z₀.2⟩ φ₀)‖ +
        ‖similitudeRepOp ⟨z₀.1, z₀.2⟩ (φ₀ - ψ)‖ := norm_add_le _ _
    _ ≤ (‖similitudeRepOp ⟨z.1, z.2⟩ (ψ - φ₀)‖ +
          ‖similitudeRepOp ⟨z.1, z.2⟩ φ₀ - similitudeRepOp ⟨z₀.1, z₀.2⟩ φ₀‖) +
        ‖similitudeRepOp ⟨z₀.1, z₀.2⟩ (φ₀ - ψ)‖ :=
        add_le_add_left (norm_add_le _ _) _
    _ = ‖ψ - φ₀‖ + ‖similitudeRepOp ⟨z.1, z.2⟩ φ₀ - similitudeRepOp ⟨z₀.1, z₀.2⟩ φ₀‖ +
          ‖ψ - φ₀‖ := by rw [h1, h2]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Strong continuity of the orbit map $g \mapsto U(g)\psi$ on `Similitude2D` for every
$\psi \in L^2(\mathbb{C})$. -/
theorem continuous_similitudeRepOp_apply (ψ : PuncturedPlaneL2) :
    Continuous (fun g : Similitude2D ↦ similitudeRepOp g ψ) := by
  have h : (fun g : Similitude2D ↦ similitudeRepOp g ψ) =
      fun g : Similitude2D ↦ similitudeRepOp ⟨g.scale, g.shift⟩ ψ := by
    funext g
    congr 1
  rw [h]
  exact continuous_def.2 fun s hs ↦
    ⟨(fun z : ℂˣ × ℂ ↦ similitudeRepOp ⟨z.1, z.2⟩ ψ) ⁻¹' s,
      hs.preimage (continuous_similitudeRepOp_apply_prod ψ), rfl⟩

private def charBCF (p : ℂ) : ℂ →ᵇ ℂ where
  toFun x := Complex.exp (Complex.I * (⟪p, x⟫_ℝ : ℂ))
  continuous_toFun := by fun_prop
  map_bounded' := ⟨2, fun x y ↦ (dist_le_norm_add_norm _ _).trans (by
    rw [norm_exp_I_mul_real, norm_exp_I_mul_real]
    norm_num)⟩

@[simp] private lemma charBCF_apply (p x : ℂ) :
    charBCF p x = Complex.exp (Complex.I * (⟪p, x⟫_ℝ : ℂ)) :=
  rfl

private def multBCF (f : ℂ →ᵇ ℂ) : PuncturedPlaneL2 →L[ℂ] PuncturedPlaneL2 :=
  Lp.multiplicationOperator (BoundedContinuousFunction.toLpTop volume ℂ f)

private lemma coeFn_multBCF (f : ℂ →ᵇ ℂ) (ψ : PuncturedPlaneL2) :
    (multBCF f ψ : ℂ → ℂ) =ᵐ[volume] fun x ↦ f x * ψ x := by
  filter_upwards [Lp.multiplicationOperator_ae (BoundedContinuousFunction.toLpTop volume ℂ f) ψ,
    BoundedContinuousFunction.coeFn_toLpTop volume (𝕜 := ℂ) f] with x h1 h2
  change (Lp.multiplicationOperator (BoundedContinuousFunction.toLpTop volume ℂ f) ψ : ℂ → ℂ) x =
    f x * ψ x
  rw [h1, smul_eq_mul, h2]

private lemma similitudeRepOp_one_shift (p : ℂ) (ψ : PuncturedPlaneL2) :
    similitudeRepOp ⟨1, p⟩ ψ = multBCF (charBCF p) ψ := by
  refine Lp.ext ?_
  filter_upwards [similitudeRepOp_apply_ae ⟨1, p⟩ ψ, coeFn_multBCF (charBCF p) ψ] with x h1 h2
  rw [h1, h2]
  simp [similitudeRepFun_def]

private def fourierKernel (h : 𝓢(ℂ, ℂ)) (η ψ₁ : PuncturedPlaneL2) (x v : ℂ) : ℂ :=
  h v * (star (η x) * (charBCF ((-2 * Real.pi) • v) x * ψ₁ x))

private lemma fourier_schwartz_eq_integral (h : 𝓢(ℂ, ℂ)) (x : ℂ) :
    (𝓕 h) x = ∫ v : ℂ, h v * charBCF ((-2 * Real.pi) • v) x := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  have hexp : Complex.exp ((↑(-2 * Real.pi * ⟪v, x⟫_ℝ) : ℂ) * Complex.I) =
      charBCF ((-2 * Real.pi) • v) x := by
    rw [charBCF_apply, real_inner_smul_left, mul_comm _ Complex.I]
  dsimp only
  rw [smul_eq_mul, hexp, mul_comm]

private lemma integrable_fourierKernel (h : 𝓢(ℂ, ℂ)) (η ψ₁ : PuncturedPlaneL2) :
    Integrable (Function.uncurry (fourierKernel h η ψ₁)) (volume.prod volume) := by
  have hmeas_char : Continuous (fun p : ℂ × ℂ ↦ charBCF ((-2 * Real.pi) • p.2) p.1) := by
    simp only [charBCF_apply]
    fun_prop
  have hmeas : AEStronglyMeasurable (Function.uncurry (fourierKernel h η ψ₁))
      (volume.prod volume) := by
    refine AEStronglyMeasurable.mul ?_
      (AEStronglyMeasurable.mul ?_ (AEStronglyMeasurable.mul ?_ ?_))
    · exact (h.continuous.comp continuous_snd).aestronglyMeasurable
    · exact ((Lp.aestronglyMeasurable η).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).star
    · exact hmeas_char.aestronglyMeasurable
    · exact (Lp.aestronglyMeasurable ψ₁).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst
  have hbound : Integrable (fun p : ℂ × ℂ ↦ (‖η p.1‖ * ‖ψ₁ p.1‖) * ‖h p.2‖)
      (volume.prod volume) := by
    have h1 : Integrable (fun x : ℂ ↦ ‖η x‖ * ‖ψ₁ x‖) volume := by
      simpa only [RCLike.inner_apply, starRingEnd_apply, norm_mul, norm_star] using
        (L2.integrable_inner (𝕜 := ℂ) ψ₁ η).norm
    exact h1.mul_prod h.integrable.norm
  refine hbound.mono' hmeas (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only [Function.uncurry_def, fourierKernel]
  rw [norm_mul, norm_mul, norm_mul, norm_star, charBCF_apply, norm_exp_I_mul_real, one_mul]
  exact le_of_eq (by ring)

private lemma inner_multBCF_fourier (h : 𝓢(ℂ, ℂ)) (η ψ₁ : PuncturedPlaneL2) :
    ⟪η, multBCF (𝓕 h).toBoundedContinuousFunction ψ₁⟫_ℂ =
      ∫ v : ℂ, h v * ⟪η, similitudeRepOp ⟨1, (-2 * Real.pi) • v⟩ ψ₁⟫_ℂ := by
  have hlhs : ⟪η, multBCF (𝓕 h).toBoundedContinuousFunction ψ₁⟫_ℂ =
      ∫ x : ℂ, ∫ v : ℂ, fourierKernel h η ψ₁ x v := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_multBCF (𝓕 h).toBoundedContinuousFunction ψ₁] with x hx
    rw [RCLike.inner_apply, starRingEnd_apply, hx, SchwartzMap.toBoundedContinuousFunction_apply,
      fourier_schwartz_eq_integral h x, ← integral_mul_const, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only [fourierKernel]
    ring
  have hrhs : (∫ v : ℂ, h v * ⟪η, similitudeRepOp ⟨1, (-2 * Real.pi) • v⟩ ψ₁⟫_ℂ) =
      ∫ v : ℂ, ∫ x : ℂ, fourierKernel h η ψ₁ x v := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only
    rw [similitudeRepOp_one_shift ((-2 * Real.pi) • v) ψ₁, L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_multBCF (charBCF ((-2 * Real.pi) • v)) ψ₁] with x hx
    rw [RCLike.inner_apply, starRingEnd_apply, hx]
    dsimp only [fourierKernel]
    ring
  exact hlhs.trans ((integral_integral_swap (integrable_fourierKernel h η ψ₁)).trans hrhs.symm)

private lemma commute_multBCF_schwartz {T : PuncturedPlaneL2 →L[ℂ] PuncturedPlaneL2}
    (hT : ∀ (g : Similitude2D) (ψ : PuncturedPlaneL2),
      T (similitudeRepOp g ψ) = similitudeRepOp g (T ψ))
    (φ : 𝓢(ℂ, ℂ)) (ψ₁ : PuncturedPlaneL2) :
    T (multBCF φ.toBoundedContinuousFunction ψ₁) =
      multBCF φ.toBoundedContinuousFunction (T ψ₁) := by
  obtain ⟨h, rfl⟩ : ∃ h : 𝓢(ℂ, ℂ), 𝓕 h = φ := ⟨𝓕⁻ φ, FourierTransform.fourier_fourierInv_eq φ⟩
  refine ext_inner_left ℂ fun ψ₂ ↦ ?_
  calc
    ⟪ψ₂, T (multBCF (𝓕 h).toBoundedContinuousFunction ψ₁)⟫_ℂ
        = ⟪ContinuousLinearMap.adjoint T ψ₂,
            multBCF (𝓕 h).toBoundedContinuousFunction ψ₁⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_left T
            (multBCF (𝓕 h).toBoundedContinuousFunction ψ₁) ψ₂).symm
    _ = ∫ v : ℂ, h v *
          ⟪ContinuousLinearMap.adjoint T ψ₂,
            similitudeRepOp ⟨1, (-2 * Real.pi) • v⟩ ψ₁⟫_ℂ :=
          inner_multBCF_fourier h _ ψ₁
    _ = ∫ v : ℂ, h v * ⟪ψ₂, T (similitudeRepOp ⟨1, (-2 * Real.pi) • v⟩ ψ₁)⟫_ℂ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
          dsimp only
          rw [ContinuousLinearMap.adjoint_inner_left T
            (similitudeRepOp ⟨1, (-2 * Real.pi) • v⟩ ψ₁) ψ₂]
    _ = ∫ v : ℂ, h v * ⟪ψ₂, similitudeRepOp ⟨1, (-2 * Real.pi) • v⟩ (T ψ₁)⟫_ℂ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
          have h1 := hT ⟨1, (-2 * Real.pi) • v⟩ ψ₁
          simp only [h1]
    _ = ⟪ψ₂, multBCF (𝓕 h).toBoundedContinuousFunction (T ψ₁)⟫_ℂ :=
          (inner_multBCF_fourier h ψ₂ (T ψ₁)).symm

private lemma ae_ne_zero_complex : ∀ᵐ z : ℂ, z ≠ 0 := by
  rw [ae_iff, show {a : ℂ | ¬a ≠ 0} = {0} by ext; simp]
  exact measure_singleton (0 : ℂ)

private lemma ae_eq_const_of_ae_div_unit_eq {m : ℂ → ℂ} (hm_meas : Measurable m)
    (hm_scale : ∀ q : ℂˣ, ∀ᵐ x : ℂ, m (x / (q : ℂ)) = m x) :
    ∃ c : ℂ, m =ᵐ[volume] fun _ ↦ c := by
  have hae_yx : ∀ᵐ y : ℂ, ∀ᵐ x : ℂ, m (x / y) = m x := by
    filter_upwards [ae_ne_zero_complex] with y hy
    simpa using hm_scale (Units.mk0 y hy)
  have hmeas_set : MeasurableSet {p : ℂ × ℂ | m (p.1 / p.2) = m p.1} :=
    measurableSet_eq_fun (hm_meas.comp (measurable_fst.div measurable_snd))
      (hm_meas.comp measurable_fst)
  have hae_xy : ∀ᵐ x : ℂ, ∀ᵐ y : ℂ, m (x / y) = m x :=
    (Measure.ae_ae_comm hmeas_set).2 hae_yx
  obtain ⟨x₀, hx₀_ne, hx₀_ae⟩ := (ae_ne_zero_complex.and hae_xy).exists
  refine ⟨m x₀, ?_⟩
  set S : Set ℂ := {z : ℂ | m z ≠ m x₀}
  have hS : MeasurableSet S := (measurableSet_eq_fun hm_meas measurable_const).compl
  set F : ℂ → ℝ := fun z ↦ (‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2) * S.indicator (fun _ ↦ 1) z
  have hlhs : ∫ y : ℂ, (‖y‖ ^ 2 : ℝ)⁻¹ * F (x₀ * y⁻¹) = 0 := by
    have hae_zero : ∀ᵐ y : ℂ, (‖y‖ ^ 2 : ℝ)⁻¹ * F (x₀ * y⁻¹) = 0 := by
      filter_upwards [hx₀_ae] with y hy
      have hnotS : x₀ * y⁻¹ ∉ S := by
        simpa [S, div_eq_mul_inv] using hy
      simp [F, Set.indicator_of_notMem hnotS]
    rw [integral_congr_ae hae_zero, integral_zero]
  have hrhs_eq : ∫ z : ℂ, (‖z‖ ^ 2 : ℝ)⁻¹ * F z = 0 := by
    simp_rw [← smul_eq_mul]
    rw [← integral_mul_div_normSq (Units.mk0 x₀ hx₀_ne) F]
    simp only [Units.val_mk0]
    rw [← integral_inv_div_normSq (fun q ↦ F (x₀ * q))]
    simpa [smul_eq_mul] using hlhs
  set G : ℂ → ℝ := fun z ↦ (1 + ‖z‖ ^ 2) ^ (-4 / 2 : ℝ) * S.indicator (fun _ ↦ 1) z
  have hG_ae : (fun z : ℂ ↦ (‖z‖ ^ 2 : ℝ)⁻¹ * F z) =ᵐ[volume] G := by
    filter_upwards [ae_ne_zero_complex] with z hz
    have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hpow : (1 + ‖z‖ ^ 2) ^ (-4 / 2 : ℝ) = ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ := by
      rw [show (-4 / 2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast]
    simp only [F, G, hpow]
    field_simp [hnorm]
  have hG_int : Integrable G volume := by
    have hdim : (Module.finrank ℝ ℂ : ℝ) < 4 := by
      rw [Module.finrank_eq_card_basis Complex.orthonormalBasisOneI.toBasis]
      norm_num
    have hbase : Integrable (fun z : ℂ ↦ (1 + ‖z‖ ^ 2) ^ (-4 / 2 : ℝ)) volume :=
      integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℂ)) (r := 4) hdim
    refine (hbase.bdd_mul (c := 1) (measurable_const.indicator hS).aestronglyMeasurable ?_).congr
      (Filter.Eventually.of_forall fun z ↦ mul_comm _ _)
    filter_upwards with z
    by_cases hz : z ∈ S <;> simp [hz]
  have hG_nonneg : 0 ≤ᵐ[volume] G := Filter.Eventually.of_forall fun z ↦ by
    by_cases hz : z ∈ S
    · simp only [G, Set.indicator_of_mem hz, mul_one]
      positivity
    · simp [G, Set.indicator_of_notMem hz]
  have hG_zero : G =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hG_nonneg hG_int).1 (by rwa [← integral_congr_ae hG_ae])
  filter_upwards [hG_zero] with z hz
  have hpos : (0 : ℝ) < (1 + ‖z‖ ^ 2) ^ (-4 / 2 : ℝ) := by positivity
  by_contra hne
  have hmem : z ∈ S := hne
  simp only [G, Pi.zero_apply, Set.indicator_of_mem hmem, mul_one] at hz
  linarith

/-- **Topological irreducibility (Schur's lemma)**: every bounded $\mathbb{C}$-linear operator
$T : L^2(\mathbb{C}) \to L^2(\mathbb{C})$ commuting with $U(g)$ for all $g \in \mathrm{SIM}(2)$ is a
scalar multiple of the identity operator. -/
theorem exists_eq_smul_id_of_commute_similitudeRepOp
    (T : PuncturedPlaneL2 →L[ℂ] PuncturedPlaneL2)
    (hT : ∀ (g : Similitude2D) (ψ : PuncturedPlaneL2),
      T (similitudeRepOp g ψ) = similitudeRepOp g (T ψ)) :
    ∃ c : ℂ, ∀ ψ : PuncturedPlaneL2, T ψ = c • ψ := by
  have hb0 : (0 : ℝ) < (1 : ℂ).re := by simp
  set g₀ : 𝓢(ℂ, ℂ) := SchwartzMap.gaussian hb0
  set ψ₀ : PuncturedPlaneL2 := SchwartzMap.toLpCLM ℂ ℂ 2 volume g₀
  set mk₀ : ℂ → ℂ := (Lp.aestronglyMeasurable (T ψ₀)).mk (T ψ₀)
  set m : ℂ → ℂ := fun x ↦ mk₀ x / g₀ x
  have hg₀_ne : ∀ x : ℂ, g₀ x ≠ 0 := fun x ↦ by
    simp [g₀]
  have hm_meas : Measurable m :=
    (Lp.aestronglyMeasurable (T ψ₀)).stronglyMeasurable_mk.measurable.div g₀.continuous.measurable
  have hTψ₀_ae : (T ψ₀ : ℂ → ℂ) =ᵐ[volume] fun x ↦ m x * g₀ x := by
    filter_upwards [(Lp.aestronglyMeasurable (T ψ₀)).ae_eq_mk] with x hx
    simp only [m, div_mul_cancel₀ _ (hg₀_ne x)]
    exact hx
  have hT_schwartz : ∀ φ : 𝓢(ℂ, ℂ),
      (T (SchwartzMap.toLpCLM ℂ ℂ 2 volume φ) : ℂ → ℂ) =ᵐ[volume] fun x ↦ m x * φ x := by
    intro φ
    set ψφ : PuncturedPlaneL2 := SchwartzMap.toLpCLM ℂ ℂ 2 volume φ
    have hswap : multBCF φ.toBoundedContinuousFunction ψ₀ =
        multBCF g₀.toBoundedContinuousFunction ψφ := by
      refine Lp.ext ?_
      filter_upwards [coeFn_multBCF φ.toBoundedContinuousFunction ψ₀,
        coeFn_multBCF g₀.toBoundedContinuousFunction ψφ,
        SchwartzMap.coeFn_toLp g₀ 2 volume,
        SchwartzMap.coeFn_toLp φ 2 volume] with x h1 h2 h3 h4
      rw [h1, h2, SchwartzMap.toBoundedContinuousFunction_apply,
        SchwartzMap.toBoundedContinuousFunction_apply]
      have h3' : ψ₀ x = g₀ x := h3
      have h4' : ψφ x = φ x := h4
      rw [h3', h4', mul_comm]
    have hcomm := congrArg T hswap
    rw [commute_multBCF_schwartz hT φ ψ₀, commute_multBCF_schwartz hT g₀ ψφ] at hcomm
    have hae := Lp.ext_iff.1 hcomm
    filter_upwards [hae, coeFn_multBCF φ.toBoundedContinuousFunction (T ψ₀),
      coeFn_multBCF g₀.toBoundedContinuousFunction (T ψφ), hTψ₀_ae] with x h1 h2 h3 h4
    have hlhs : (multBCF φ.toBoundedContinuousFunction (T ψ₀) : ℂ → ℂ) x =
        g₀ x * (m x * φ x) := by
      rw [h2, SchwartzMap.toBoundedContinuousFunction_apply, h4]
      ring
    have hrhs : (multBCF g₀.toBoundedContinuousFunction (T ψφ) : ℂ → ℂ) x =
        g₀ x * (T ψφ : ℂ → ℂ) x := by
      rw [h3, SchwartzMap.toBoundedContinuousFunction_apply]
    exact (mul_left_cancel₀ (hg₀_ne x) (hlhs.symm.trans (h1.trans hrhs))).symm
  have hm_scale : ∀ q : ℂˣ, ∀ᵐ x : ℂ, m (x / (q : ℂ)) = m x := by
    intro q
    have hbq : (0 : ℝ) < ((‖(q : ℂ)‖⁻¹ ^ 2 : ℝ) : ℂ).re := by
      rw [Complex.ofReal_re]
      exact sq_pos_of_pos (inv_pos.mpr (norm_pos_iff.mpr q.ne_zero))
    set gq : 𝓢(ℂ, ℂ) := ((‖(q : ℂ)‖ : ℂ)⁻¹) • SchwartzMap.gaussian hbq
    have hgq_eq : ∀ x : ℂ, gq x = similitudeRepFun ⟨q, 0⟩ g₀ x := by
      intro x
      simp only [gq, g₀, smul_apply, SchwartzMap.gaussian_apply, smul_eq_mul,
        similitudeRepFun_def, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        one_div, norm_div, ← Complex.ofReal_pow]
      congr 2
      push_cast
      ring
    have hgq_ne : ∀ x : ℂ, gq x ≠ 0 := fun x ↦ by
      rw [hgq_eq, similitudeRepFun_def]
      exact mul_ne_zero (div_ne_zero (Complex.exp_ne_zero _)
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr q.ne_zero))) (hg₀_ne _)
    have hop_eq : similitudeRepOp ⟨q, 0⟩ ψ₀ = SchwartzMap.toLpCLM ℂ ℂ 2 volume gq := by
      refine Lp.ext ?_
      have hcomp := (quasiMeasurePreserving_divScale q).ae_eq_comp
        (SchwartzMap.coeFn_toLp g₀ 2 volume)
      filter_upwards [similitudeRepOp_apply_ae ⟨q, 0⟩ ψ₀,
        SchwartzMap.coeFn_toLp gq 2 volume, hcomp] with x h1 h2 h3
      have h2' : (SchwartzMap.toLpCLM ℂ ℂ 2 volume gq : ℂ → ℂ) x = gq x := h2
      have h3' : ψ₀ (x / (q : ℂ)) = g₀ (x / (q : ℂ)) := h3
      rw [h1, h2', hgq_eq, similitudeRepFun_def, similitudeRepFun_def, h3']
    have hcomm := hT ⟨q, 0⟩ ψ₀
    rw [hop_eq] at hcomm
    have hae := Lp.ext_iff.1 hcomm
    have hcomp_T := (quasiMeasurePreserving_divScale q).ae_eq_comp hTψ₀_ae
    filter_upwards [hae, hT_schwartz gq, similitudeRepOp_apply_ae ⟨q, 0⟩ (T ψ₀),
      hcomp_T] with x h1 h2 h3 h4
    have h4' : (T ψ₀ : ℂ → ℂ) (x / (q : ℂ)) = m (x / (q : ℂ)) * g₀ (x / (q : ℂ)) := h4
    have hrhs : (similitudeRepOp ⟨q, 0⟩ (T ψ₀) : ℂ → ℂ) x = m (x / (q : ℂ)) * gq x := by
      rw [h3, similitudeRepFun_def, h4', hgq_eq, similitudeRepFun_def]
      ring
    exact mul_right_cancel₀ (hgq_ne x) (hrhs.symm.trans (h1.symm.trans h2))
  obtain ⟨c, hc⟩ := ae_eq_const_of_ae_div_unit_eq hm_meas hm_scale
  refine ⟨c, fun ψ ↦ ?_⟩
  have hdense := SchwartzMap.denseRange_toLpCLM (E := ℂ) (F := ℂ) (μ := volume)
    (p := 2) ENNReal.coe_ne_top
  have heq : (T : PuncturedPlaneL2 → PuncturedPlaneL2) ∘ SchwartzMap.toLpCLM ℂ ℂ 2 volume =
      (fun u : PuncturedPlaneL2 ↦ c • u) ∘ SchwartzMap.toLpCLM ℂ ℂ 2 volume := by
    funext φ
    refine Lp.ext ?_
    filter_upwards [hT_schwartz φ,
      Lp.coeFn_smul c (SchwartzMap.toLpCLM ℂ ℂ 2 volume φ),
      SchwartzMap.coeFn_toLp φ 2 volume, hc] with x h1 h2 h3 h4
    have h3' : (SchwartzMap.toLpCLM ℂ ℂ 2 volume φ : ℂ → ℂ) x = φ x := h3
    rw [Function.comp_apply, h1, h4, Function.comp_apply, h2, Pi.smul_apply, h3', smul_eq_mul]
  exact congrFun (hdense.equalizer T.continuous (continuous_const_smul c) heq) ψ

end PaperLib.MeasureTheory

end
