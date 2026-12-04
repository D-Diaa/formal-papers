module

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerret
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Square Root Velocity Transformation and Elastic Curve Metrics

This module develops the square root velocity (SRV) representation of parameterized curves in
real normed spaces and real inner product spaces, together with first-order elastic curve metrics
and the SRV pullback isometry:

1. **Vector-level SRV map**: `PaperLib.InnerProductGeometry.srvVector`
   ($v \mapsto \|v\|^{-1/2} v$, extended by $0 \mapsto 0$) and its explicit inverse
   `PaperLib.InnerProductGeometry.srvVectorInv` ($w \mapsto \|w\| w$) form a mutual homeomorphism
   `PaperLib.InnerProductGeometry.srvVectorHomeomorph : E ≃ₜ E` equivariant under linear isometries
   and nonnegative scaling, and smooth away from $0$ in any real inner product space with explicit
   Fréchet derivative `PaperLib.InnerProductGeometry.hasFDerivAt_srvVector`.
2. **Curve-level SRV transform and reconstruction**: `PaperLib.InnerProductGeometry.srvCurve`
   sends a curve $c : \mathbb{R} \to E$ to $q(t) = \mathrm{srv}(c'(t))$, invariant under
   translations and equivariant under ambient linear isometries and orientation-preserving
   reparametrizations. In a complete normed space, `PaperLib.InnerProductGeometry.srvReconstruct`
   inverts the transform up to translation, with uniqueness for $C^1$ curves sharing an SRV image.
3. **First-order elastic metrics and SRV pullback isometry**: decomposing the arc-length
   directional derivative $D_T h = \|c'(t)\|^{-1} h'(t)$ into tangential and normal parts along
   `curveTangent c t` (from `PaperLib.Geometry.DifferentialGeometry.FrenetSerret`) defines the
   $(a, b)$-elastic metric `PaperLib.InnerProductGeometry.elasticCurveMetric`. It is symmetric,
   nonnegative for $a, b \ge 0$, specializes at $(1, 1)$ to the first-order Sobolev metric, and is
   invariant under rigid motions and orientation-preserving $C^1$ reparametrizations.
   Differentiating $\varepsilon \mapsto \mathrm{srvCurve}(c + \varepsilon h)$ yields
   `PaperLib.InnerProductGeometry.srvCurveVariation`, pulling back the flat $L^2$ metric
   `PaperLib.InnerProductGeometry.flatCurveMetric` isometrically to `elasticCurveMetric (1 / 4) 1`.

## Main definitions

- `PaperLib.InnerProductGeometry.srvVector`, `PaperLib.InnerProductGeometry.srvVectorInv`,
  `PaperLib.InnerProductGeometry.srvVectorEquiv`,
  `PaperLib.InnerProductGeometry.srvVectorHomeomorph`: vector-level SRV bijection and
  homeomorphism.
- `PaperLib.InnerProductGeometry.srvCurve`, `PaperLib.InnerProductGeometry.srvReconstruct`:
  curve-level SRV transform and integral reconstruction.
- `PaperLib.InnerProductGeometry.arcLengthDeriv`, `PaperLib.InnerProductGeometry.curveTangentProj`,
  `PaperLib.InnerProductGeometry.curveNormalProj`, `PaperLib.InnerProductGeometry.elasticIntegrand`,
  `PaperLib.InnerProductGeometry.elasticCurveMetric`,
  `PaperLib.InnerProductGeometry.flatCurveMetric`,
  `PaperLib.InnerProductGeometry.srvCurveVariation`:
  arc-length derivative, tangential/normal projections, $(a, b)$-elastic metric, flat $L^2$ metric,
  and directional SRV variation.

## Main results

- `PaperLib.InnerProductGeometry.contDiffAt_srvVector`,
  `PaperLib.InnerProductGeometry.hasFDerivAt_srvVector`: smoothness of the vector SRV map away from
  $0$ and exact Fréchet derivative.
- `PaperLib.InnerProductGeometry.srvReconstruct_srvCurve`,
  `PaperLib.InnerProductGeometry.hasDerivAt_srvReconstruct`,
  `PaperLib.InnerProductGeometry.sub_eq_sub_zero_of_srvCurve_eq`: integral reconstruction and
  uniqueness modulo translations.
- `PaperLib.InnerProductGeometry.elasticCurveMetric_rigidMotion`,
  `PaperLib.InnerProductGeometry.elasticCurveMetric_comp`,
  `PaperLib.InnerProductGeometry.hasDerivAt_srvCurve_variation`,
  `PaperLib.InnerProductGeometry.inner_srvCurveVariation_eq_elasticIntegrand`,
  `PaperLib.InnerProductGeometry.flatCurveMetric_srvCurveVariation_eq_elasticCurveMetric`:
  invariance laws, directional SRV variation, and the pointwise and integral SRV pullback
  isometries.

## References

- Anuj Srivastava, Eric Klassen, Shantanu H. Joshi, and Ian H. Jermyn, "Shape Analysis of Elastic
  Curves in Euclidean Spaces", *IEEE Trans. Pattern Anal. Mach. Intell.* **33** (2011; published
  online 2010), DOI `10.1109/tpami.2010.184`.
- Laurent Younes, Peter W. Michor, Jayant Shah, and David Mumford, "A metric on shape space with
  explicit geodesics", *Rend. Lincei Mat. Appl.* **19** (2008), 25–57, DOI `10.4171/rlm/506`.
- Martin Bauer, Martins Bruveris, and Peter W. Michor, "Overview of the Geometries of Shape Spaces
  and Diffeomorphism Groups", *J. Math. Imaging Vis.* **50** (2014), 60–97,
  DOI `10.1007/s10851-013-0490-z`.
- Anuj Srivastava and Eric P. Klassen, *Functional and Shape Data Analysis*, Springer (2016),
  DOI `10.1007/978-1-4939-4020-2`.
- Wolfgang Kühnel, *Differential Geometry: Curves - Surfaces - Manifolds*, Student Mathematical
  Library **77**, AMS (2015), DOI `10.1090/stml/077`.
-/

public section

open Filter MeasureTheory Set Topology _root_.InnerProductGeometry
open scoped ContDiff RealInnerProductSpace

namespace PaperLib.InnerProductGeometry

/-! ### 1. Vector-level SRV map and homeomorphism -/

section NormedSpaceVectors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The vector-level square root velocity (SRV) map $v \mapsto \|v\|^{-1/2} v$ (sending $0$ to
$0$) in a real normed vector space. -/
noncomputable def srvVector (v : E) : E :=
  (Real.sqrt ‖v‖)⁻¹ • v

/-- Definitional unfolding of `PaperLib.InnerProductGeometry.srvVector`. -/
lemma srvVector_def (v : E) : srvVector v = (Real.sqrt ‖v‖)⁻¹ • v := by rfl

/-- The inverse vector-level SRV map $w \mapsto \|w\| w$ in a real normed vector space. -/
noncomputable def srvVectorInv (w : E) : E :=
  ‖w‖ • w

/-- Definitional unfolding of `PaperLib.InnerProductGeometry.srvVectorInv`. -/
lemma srvVectorInv_def (w : E) : srvVectorInv w = ‖w‖ • w := by rfl

/-- The vector-level SRV map sends $0$ to $0$. -/
@[simp, grind =]
theorem srvVector_zero : srvVector (0 : E) = 0 := by
  simp [srvVector_def]

/-- The inverse vector-level SRV map sends $0$ to $0$. -/
@[simp, grind =]
theorem srvVectorInv_zero : srvVectorInv (0 : E) = 0 := by
  simp [srvVectorInv_def]

/-- The vector-level SRV map is odd: $\mathrm{srv}(-v) = -\mathrm{srv}(v)$. -/
@[simp, grind =]
theorem srvVector_neg (v : E) : srvVector (-v) = -srvVector v := by
  simp [srvVector_def, smul_neg]

/-- The inverse vector-level SRV map is odd: $\mathrm{srv}^{-1}(-w) = -\mathrm{srv}^{-1}(w)$. -/
@[simp, grind =]
theorem srvVectorInv_neg (w : E) : srvVectorInv (-w) = -srvVectorInv w := by
  simp [srvVectorInv_def, smul_neg]

/-- The norm of `srvVector v` equals $\sqrt{\|v\|}$. -/
@[simp, grind =]
theorem norm_srvVector (v : E) : ‖srvVector v‖ = Real.sqrt ‖v‖ := by
  rw [srvVector_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  by_cases hv : v = 0
  · simp [hv]
  · have hpos : 0 < Real.sqrt ‖v‖ := Real.sqrt_pos.mpr (norm_pos_iff.mpr hv)
    calc (Real.sqrt ‖v‖)⁻¹ * ‖v‖
        = (Real.sqrt ‖v‖)⁻¹ * (Real.sqrt ‖v‖ * Real.sqrt ‖v‖) := by
            rw [Real.mul_self_sqrt (norm_nonneg v)]
      _ = Real.sqrt ‖v‖ := by
            rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- The squared norm of `srvVector v` equals $\|v\|$. -/
@[grind =]
theorem norm_srvVector_sq (v : E) : ‖srvVector v‖ ^ 2 = ‖v‖ := by
  rw [norm_srvVector, Real.sq_sqrt (norm_nonneg v)]

/-- The norm of `srvVectorInv w` equals $\|w\|^2$. -/
@[simp, grind =]
theorem norm_srvVectorInv (w : E) : ‖srvVectorInv w‖ = ‖w‖ ^ 2 := by
  rw [srvVectorInv_def, norm_smul, Real.norm_of_nonneg (norm_nonneg w), sq]

/-- `srvVector v = 0` if and only if $v = 0$. -/
@[simp, grind =]
theorem srvVector_eq_zero_iff (v : E) : srvVector v = 0 ↔ v = 0 := by
  rw [← norm_eq_zero, norm_srvVector, Real.sqrt_eq_zero (norm_nonneg v), norm_eq_zero]

/-- `srvVectorInv w = 0` if and only if $w = 0$. -/
@[simp, grind =]
theorem srvVectorInv_eq_zero_iff (w : E) : srvVectorInv w = 0 ↔ w = 0 := by
  rw [← norm_eq_zero, norm_srvVectorInv, sq_eq_zero_iff, norm_eq_zero]

/-- Nonnegative scalar homogeneity of `srvVector`: $\mathrm{srv}(r v) = \sqrt{r}\,\mathrm{srv}(v)$
for $r \ge 0$. -/
theorem srvVector_smul_nonneg {r : ℝ} (hr : 0 ≤ r) (v : E) :
    srvVector (r • v) = Real.sqrt r • srvVector v := by
  rcases hr.eq_or_lt with rfl | hrpos
  · simp
  · have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hrpos
    rw [srvVector_def, srvVector_def, norm_smul, Real.norm_of_nonneg hrpos.le,
      Real.sqrt_mul hrpos.le, mul_inv, smul_smul, smul_smul]
    congr 1
    calc (Real.sqrt r)⁻¹ * (Real.sqrt ‖v‖)⁻¹ * r
        = (Real.sqrt r)⁻¹ * (Real.sqrt ‖v‖)⁻¹ * (Real.sqrt r * Real.sqrt r) := by
            rw [Real.mul_self_sqrt hrpos.le]
      _ = Real.sqrt r * (Real.sqrt ‖v‖)⁻¹ := by
            field_simp [hsqrt_pos.ne']

/-- Nonnegative scalar homogeneity of `srvVectorInv`: $\mathrm{srv}^{-1}(r w) = r^2
\mathrm{srv}^{-1}(w)$ for $r \ge 0$. -/
theorem srvVectorInv_smul_nonneg {r : ℝ} (hr : 0 ≤ r) (w : E) :
    srvVectorInv (r • w) = r ^ 2 • srvVectorInv w := by
  rw [srvVectorInv_def, srvVectorInv_def, norm_smul, Real.norm_of_nonneg hr, smul_smul, smul_smul]
  congr 1
  ring

/-- Every linear isometry $L : E \to_{\mathrm{li}} F$ commutes with `srvVector`. -/
theorem srvVector_linearIsometry {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →ₗᵢ[ℝ] F) (v : E) : srvVector (L v) = L (srvVector v) := by
  rw [srvVector_def, srvVector_def, L.norm_map, map_smul]

/-- Every linear isometry $L : E \to_{\mathrm{li}} F$ commutes with `srvVectorInv`. -/
theorem srvVectorInv_linearIsometry {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →ₗᵢ[ℝ] F) (w : E) : srvVectorInv (L w) = L (srvVectorInv w) := by
  rw [srvVectorInv_def, srvVectorInv_def, L.norm_map, map_smul]

/-- `srvVectorInv` is a left inverse to `srvVector`. -/
@[simp, grind =]
theorem srvVectorInv_srvVector (v : E) : srvVectorInv (srvVector v) = v := by
  rw [srvVectorInv_def, norm_srvVector, srvVector_def, smul_smul]
  by_cases hv : v = 0
  · simp [hv]
  · have hpos : 0 < Real.sqrt ‖v‖ := Real.sqrt_pos.mpr (norm_pos_iff.mpr hv)
    rw [mul_inv_cancel₀ hpos.ne', one_smul]

/-- `srvVectorInv` is a right inverse to `srvVector`. -/
@[simp, grind =]
theorem srvVector_srvVectorInv (w : E) : srvVector (srvVectorInv w) = w := by
  rw [srvVector_def, norm_srvVectorInv, Real.sqrt_sq (norm_nonneg w), srvVectorInv_def, smul_smul]
  by_cases hw : w = 0
  · simp [hw]
  · rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul]

/-- Bundled bijection `srvVectorEquiv : E ≃ E` realizing the vector-level SRV correspondence. -/
noncomputable def srvVectorEquiv : E ≃ E where
  toFun := srvVector
  invFun := srvVectorInv
  left_inv := srvVectorInv_srvVector
  right_inv := srvVector_srvVectorInv

/-- Evaluating `PaperLib.InnerProductGeometry.srvVectorEquiv` returns `srvVector`. -/
@[simp]
theorem srvVectorEquiv_apply (v : E) : (srvVectorEquiv (E := E)) v = srvVector v := by rfl

/-- Evaluating the inverse of `PaperLib.InnerProductGeometry.srvVectorEquiv` returns
`srvVectorInv`. -/
@[simp]
theorem srvVectorEquiv_symm_apply (w : E) :
    (srvVectorEquiv (E := E)).symm w = srvVectorInv w := by rfl

/-- The vector-level SRV map `srvVector : E → E` is continuous everywhere, including at $0$. -/
theorem continuous_srvVector : Continuous (srvVector : E → E) := by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hv : v = 0
  · subst hv
    rw [ContinuousAt, srvVector_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun x : E ↦ ‖srvVector x‖) = fun x : E ↦ Real.sqrt ‖x‖ :=
      funext norm_srvVector
    rw [hnorm]
    have hcont : ContinuousAt (fun x : E ↦ Real.sqrt ‖x‖) 0 :=
      (continuous_norm.sqrt).continuousAt
    simpa using hcont.tendsto
  · have hpos : Real.sqrt ‖v‖ ≠ 0 := (Real.sqrt_pos.mpr (norm_pos_iff.mpr hv)).ne'
    have hinv : ContinuousAt (fun x : E ↦ (Real.sqrt ‖x‖)⁻¹) v :=
      (continuous_norm.continuousAt.sqrt).inv₀ hpos
    exact hinv.smul continuousAt_id

/-- The inverse vector-level SRV map `srvVectorInv : E → E` is continuous everywhere. -/
theorem continuous_srvVectorInv : Continuous (srvVectorInv : E → E) :=
  continuous_norm.smul continuous_id

/-- Bundled homeomorphism `srvVectorHomeomorph : E ≃ₜ E` realizing the vector-level SRV map and
its inverse. -/
noncomputable def srvVectorHomeomorph : E ≃ₜ E where
  toEquiv := srvVectorEquiv
  continuous_toFun := continuous_srvVector
  continuous_invFun := continuous_srvVectorInv

/-- Evaluating `PaperLib.InnerProductGeometry.srvVectorHomeomorph` returns `srvVector`. -/
@[simp]
theorem srvVectorHomeomorph_apply (v : E) :
    (srvVectorHomeomorph (E := E)) v = srvVector v := by rfl

/-- Evaluating the inverse of `PaperLib.InnerProductGeometry.srvVectorHomeomorph` returns
`srvVectorInv`. -/
@[simp]
theorem srvVectorHomeomorph_symm_apply (w : E) :
    (srvVectorHomeomorph (E := E)).symm w = srvVectorInv w := by rfl

end NormedSpaceVectors

section InnerProductSpaceVectors

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a real inner product space, `srvVector` is $C^n$ at every nonzero vector $v \neq 0$. -/
theorem contDiffAt_srvVector {n : WithTop ℕ∞} {v : E} (hv : v ≠ 0) :
    ContDiffAt ℝ n srvVector v := by
  have hn0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hs0 : Real.sqrt ‖v‖ ≠ 0 := (Real.sqrt_pos.mpr (norm_pos_iff.mpr hv)).ne'
  have hsqrt : ContDiffAt ℝ n (fun x : E ↦ Real.sqrt ‖x‖) v :=
    (contDiffAt_norm ℝ hv).sqrt hn0
  exact (hsqrt.inv hs0).smul contDiffAt_id

/-- In a real inner product space, `srvVectorInv` is $C^n$ at every nonzero vector $w \neq 0$. -/
theorem contDiffAt_srvVectorInv {n : WithTop ℕ∞} {w : E} (hw : w ≠ 0) :
    ContDiffAt ℝ n srvVectorInv w :=
  (contDiffAt_norm ℝ hw).smul contDiffAt_id

/-- Exact Fréchet derivative of `srvVector` at any nonzero vector $v \neq 0$ in a real inner
product space:
$D(\mathrm{srv})(v)(u) = \|v\|^{-1/2} \bigl(u - (2\|v\|^2)^{-1} \langle v, u\rangle v\bigr)$. -/
theorem hasFDerivAt_srvVector {v : E} (hv : v ≠ 0) :
    HasFDerivAt srvVector
      ((Real.sqrt ‖v‖)⁻¹ •
        (ContinuousLinearMap.id ℝ E - (2 * ‖v‖ ^ 2)⁻¹ • (innerSL ℝ v).smulRight v)) v := by
  have hn0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hn2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 hn0
  have hs0 : Real.sqrt ‖v‖ ≠ 0 := (Real.sqrt_pos.mpr (norm_pos_iff.mpr hv)).ne'
  have hnorm_sq : HasFDerivAt (fun x : E ↦ ‖x‖ ^ 2) (2 • innerSL ℝ v) v :=
    (hasStrictFDerivAt_norm_sq v).hasFDerivAt
  have hnorm_raw : HasFDerivAt (fun x : E ↦ Real.sqrt (‖x‖ ^ 2))
      ((1 / (2 * Real.sqrt (‖v‖ ^ 2))) • (2 • innerSL ℝ v)) v :=
    hnorm_sq.sqrt hn2
  have hnorm : HasFDerivAt (norm : E → ℝ) (‖v‖⁻¹ • innerSL ℝ v) v := by
    have hfun : (fun x : E ↦ Real.sqrt (‖x‖ ^ 2)) = norm :=
      funext fun x ↦ Real.sqrt_sq (norm_nonneg x)
    rw [hfun, Real.sqrt_sq (norm_nonneg v)] at hnorm_raw
    refine hnorm_raw.congr_fderiv ?_
    ext u
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp [hn0]
  have hsqrt : HasFDerivAt (fun x : E ↦ Real.sqrt ‖x‖)
      ((1 / (2 * Real.sqrt ‖v‖)) • (‖v‖⁻¹ • innerSL ℝ v)) v :=
    hnorm.sqrt hn0
  have hinv : HasFDerivAt (fun x : E ↦ (Real.sqrt ‖x‖)⁻¹)
      (-((Real.sqrt ‖v‖) ^ 2)⁻¹ • ((1 / (2 * Real.sqrt ‖v‖)) • (‖v‖⁻¹ • innerSL ℝ v))) v :=
    (hasDerivAt_inv hs0).comp_hasFDerivAt v hsqrt
  have hsmul := hinv.smul (hasFDerivAt_id v)
  have hfun : ((fun x : E ↦ (Real.sqrt ‖x‖)⁻¹) • (id : E → E)) = srvVector := by rfl
  rw [hfun] at hsmul
  refine hsmul.congr_fderiv ?_
  ext u
  simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, id_eq, smul_eq_mul, smul_sub,
    smul_smul]
  have hcoeff : -((Real.sqrt ‖v‖) ^ 2)⁻¹ * (1 / (2 * Real.sqrt ‖v‖) * ‖v‖⁻¹) =
      -((Real.sqrt ‖v‖)⁻¹ * (2 * ‖v‖ ^ 2)⁻¹) := by
    rw [Real.sq_sqrt (norm_nonneg v)]
    field_simp [hn0, hs0]
  rw [hcoeff, neg_mul, neg_smul, ← sub_eq_add_neg]

/-- Evaluation of `fderiv ℝ srvVector v` on a tangent vector $u$ when $v \neq 0$. -/
theorem fderiv_srvVector_apply {v : E} (hv : v ≠ 0) (u : E) :
    fderiv ℝ srvVector v u =
      (Real.sqrt ‖v‖)⁻¹ • (u - (2 * ‖v‖ ^ 2)⁻¹ • ⟪v, u⟫ • v) := by
  rw [(hasFDerivAt_srvVector hv).fderiv]
  simp [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

end InnerProductSpaceVectors

/-! ### 2. Curve-level SRV transform and reconstruction -/

section NormedSpaceCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The curve-level square root velocity (SRV) transform $q(t) = \mathrm{srv}(c'(t))$. -/
noncomputable def srvCurve (c : ℝ → E) (t : ℝ) : E :=
  srvVector (deriv c t)

/-- Definitional unfolding of `PaperLib.InnerProductGeometry.srvCurve`. -/
lemma srvCurve_def (c : ℝ → E) (t : ℝ) : srvCurve c t = srvVector (deriv c t) := by rfl

/-- The SRV transform of a constant curve vanishes identically. -/
@[simp]
theorem srvCurve_const (x : E) (t : ℝ) : srvCurve (fun _ ↦ x) t = 0 := by
  simp [srvCurve_def]

/-- The norm of `srvCurve c t` equals $\sqrt{\|c'(t)\|}$. -/
@[simp, grind =]
theorem norm_srvCurve (c : ℝ → E) (t : ℝ) : ‖srvCurve c t‖ = Real.sqrt ‖deriv c t‖ :=
  norm_srvVector (deriv c t)

/-- The squared norm of `srvCurve c t` equals the speed $\|c'(t)\|$. -/
@[grind =]
theorem norm_srvCurve_sq (c : ℝ → E) (t : ℝ) : ‖srvCurve c t‖ ^ 2 = ‖deriv c t‖ :=
  norm_srvVector_sq (deriv c t)

/-- `srvCurve c t = 0` if and only if $c'(t) = 0$. -/
@[simp, grind =]
theorem srvCurve_eq_zero_iff (c : ℝ → E) (t : ℝ) : srvCurve c t = 0 ↔ deriv c t = 0 :=
  srvVector_eq_zero_iff (deriv c t)

/-- Translation invariance of `srvCurve`: adding a constant vector on the right leaves `srvCurve`
unchanged. -/
@[simp]
theorem srvCurve_add_const (c : ℝ → E) (v₀ : E) :
    srvCurve (fun t ↦ c t + v₀) = srvCurve c := by
  funext t
  simp [srvCurve_def, deriv_add_const]

/-- Translation invariance of `srvCurve`: adding a constant vector on the left leaves `srvCurve`
unchanged. -/
@[simp]
theorem srvCurve_const_add (v₀ : E) (c : ℝ → E) :
    srvCurve (fun t ↦ v₀ + c t) = srvCurve c := by
  funext t
  simp [srvCurve_def, deriv_const_add]

private lemma deriv_linearIsometry {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →ₗᵢ[ℝ] F) {c : ℝ → E} {t : ℝ} (hc : DifferentiableAt ℝ c t) :
    deriv (fun s ↦ L (c s)) t = L (deriv c t) :=
  (L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt).deriv

private lemma deriv_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E ≃ₗᵢ[ℝ] F) (c : ℝ → E) (t : ℝ) :
    deriv (fun s ↦ L (c s)) t = L (deriv c t) := by
  by_cases hc : DifferentiableAt ℝ c t
  · exact deriv_linearIsometry L.toLinearIsometry hc
  · have hLc : ¬ DifferentiableAt ℝ (fun s ↦ L (c s)) t := by
      intro hdiff
      have hc' : DifferentiableAt ℝ (fun s ↦ L.symm (L (c s))) t :=
        L.symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp t hdiff
      simp only [LinearIsometryEquiv.symm_apply_apply] at hc'
      exact hc hc'
    rw [deriv_zero_of_not_differentiableAt hc, deriv_zero_of_not_differentiableAt hLc, map_zero]

/-- Linear isometry equivariance of `srvCurve` at any differentiable parameter $t$. -/
theorem srvCurve_linearIsometry {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →ₗᵢ[ℝ] F) {c : ℝ → E} {t : ℝ} (hc : DifferentiableAt ℝ c t) :
    srvCurve (fun s ↦ L (c s)) t = L (srvCurve c t) := by
  rw [srvCurve_def, srvCurve_def, deriv_linearIsometry L hc, srvVector_linearIsometry]

/-- Linear isometry equivalence equivariance of `srvCurve` (unconditionally in $c$ and $t$). -/
theorem srvCurve_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E ≃ₗᵢ[ℝ] F) (c : ℝ → E) (t : ℝ) :
    srvCurve (fun s ↦ L (c s)) t = L (srvCurve c t) := by
  rw [srvCurve_def, srvCurve_def, deriv_linearIsometryEquiv L c t]
  simpa using srvVector_linearIsometry L.toLinearIsometry (deriv c t)

/-- Equivariance of `srvCurve` under orientation-preserving reparametrizations:
$\mathrm{srv}(c \circ \varphi)(t) = \sqrt{\varphi'(t)} \, \mathrm{srv}(c)(\varphi(t))$ whenever
$\varphi'(t) \ge 0$. -/
theorem srvCurve_comp {c : ℝ → E} {φ : ℝ → ℝ} {t : ℝ}
    (hc : DifferentiableAt ℝ c (φ t)) (hφ : DifferentiableAt ℝ φ t) (hφ' : 0 ≤ deriv φ t) :
    srvCurve (c ∘ φ) t = Real.sqrt (deriv φ t) • srvCurve c (φ t) := by
  have hd : HasDerivAt (c ∘ φ) (deriv φ t • deriv c (φ t)) t :=
    hc.hasDerivAt.scomp t hφ.hasDerivAt
  rw [srvCurve_def, srvCurve_def, hd.deriv, srvVector_smul_nonneg hφ']

/-- Uniqueness up to translation for $C^1$ curves sharing an SRV transform:
if $c_1, c_2 \in C^1(\mathbb{R}, E)$ satisfy `srvCurve c₁ = srvCurve c₂`, then
$c_1(t) - c_2(t) = c_1(0) - c_2(0)$ for all $t \in \mathbb{R}$. -/
theorem sub_eq_sub_zero_of_srvCurve_eq {c₁ c₂ : ℝ → E}
    (hc₁ : ContDiff ℝ 1 c₁) (hc₂ : ContDiff ℝ 1 c₂)
    (heq : srvCurve c₁ = srvCurve c₂) (t : ℝ) :
    c₁ t - c₂ t = c₁ 0 - c₂ 0 := by
  let g : ℝ → E := c₁ - c₂
  have hdiff : Differentiable ℝ g :=
    (hc₁.differentiable one_ne_zero).sub (hc₂.differentiable one_ne_zero)
  have hderiv : ∀ s : ℝ, deriv g s = 0 := fun s ↦ by
    have hd1 := ((hc₁.differentiable one_ne_zero) s).hasDerivAt
    have hd2 := ((hc₂.differentiable one_ne_zero) s).hasDerivAt
    rw [(hd1.sub hd2).deriv]
    have hq : srvCurve c₁ s = srvCurve c₂ s := congrFun heq s
    have hinv := congrArg srvVectorInv hq
    simp only [srvCurve_def, srvVectorInv_srvVector] at hinv
    rw [hinv, sub_self]
  exact is_const_of_fderiv_eq_zero hdiff (fun s ↦ by ext; simp [hderiv s]) t 0

/-- Integral reconstruction of a curve from an initial point $p_0 \in E$ and an SRV profile
$q : \mathbb{R} \to E$:
$\mathrm{reconstruct}(p_0, q, t_0, t) = p_0 + \int_{t_0}^t \|q(s)\| q(s)\,ds$. -/
noncomputable def srvReconstruct (p₀ : E) (q : ℝ → E) (t₀ t : ℝ) : E :=
  p₀ + ∫ s in t₀..t, srvVectorInv (q s)

/-- Definitional unfolding of `PaperLib.InnerProductGeometry.srvReconstruct`. -/
lemma srvReconstruct_def (p₀ : E) (q : ℝ → E) (t₀ t : ℝ) :
    srvReconstruct p₀ q t₀ t = p₀ + ∫ s in t₀..t, srvVectorInv (q s) := by rfl

/-- Evaluating `srvReconstruct` at the base parameter $t_0$ recovers the initial point $p_0$. -/
@[simp]
theorem srvReconstruct_self (p₀ : E) (q : ℝ → E) (t₀ : ℝ) :
    srvReconstruct p₀ q t₀ t₀ = p₀ := by
  simp [srvReconstruct_def]

section CompleteSpaceReconstruction

variable [CompleteSpace E]

/-- Reconstruction of a $C^1$ curve from its initial value $c(t_0)$ and its SRV transform
`srvCurve c`. -/
theorem srvReconstruct_srvCurve {c : ℝ → E} {t₀ t : ℝ}
    (hc : ContDiffOn ℝ 1 c (Set.uIcc t₀ t)) :
    srvReconstruct (c t₀) (srvCurve c) t₀ t = c t := by
  rw [srvReconstruct_def]
  have hcongr : (fun s ↦ srvVectorInv (srvCurve c s)) = deriv c := by
    ext s
    exact srvVectorInv_srvVector (deriv c s)
  rw [hcongr, intervalIntegral.integral_deriv_of_contDiffOn_uIcc hc, add_sub_cancel]

/-- Derivative of `srvReconstruct p₀ q t₀` for any continuous SRV profile $q$. -/
theorem hasDerivAt_srvReconstruct {p₀ : E} {q : ℝ → E} {t₀ t : ℝ} (hq : Continuous q) :
    HasDerivAt (srvReconstruct p₀ q t₀) (srvVectorInv (q t)) t := by
  have hf : Continuous (fun s ↦ srvVectorInv (q s)) := continuous_srvVectorInv.comp hq
  have hi := intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable t₀ t) (hf.stronglyMeasurableAtFilter volume (𝓝 t)) hf.continuousAt
  convert (hasDerivAt_const t p₀).add hi using 1
  · ext s
    simp [srvReconstruct_def]
  · simp

/-- Inverting `srvReconstruct` via `srvCurve` recovers any continuous SRV profile $q$. -/
theorem srvCurve_srvReconstruct {p₀ : E} {q : ℝ → E} {t₀ : ℝ} (hq : Continuous q) :
    srvCurve (srvReconstruct p₀ q t₀) = q := by
  funext t
  rw [srvCurve_def, (hasDerivAt_srvReconstruct (p₀ := p₀) (t₀ := t₀) (t := t) hq).deriv,
    srvVector_srvVectorInv]

end CompleteSpaceReconstruction

end NormedSpaceCurves

section InnerProductSpaceCurveBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Polar decomposition of `srvCurve`: $\mathrm{srv}(c)(t) = \sqrt{\|c'(t)\|}\, T_c(t)$ at every
parameter $t \in \mathbb{R}$, including singular parameters where $c'(t) = 0$. -/
theorem srvCurve_eq_sqrt_smul_curveTangent (c : ℝ → E) (t : ℝ) :
    srvCurve c t = Real.sqrt ‖deriv c t‖ • curveTangent c t := by
  rw [srvCurve_def, srvVector_def, curveTangent_def, smul_smul]
  by_cases hreg : deriv c t = 0
  · simp [hreg]
  · have hs0 : Real.sqrt ‖deriv c t‖ ≠ 0 := (Real.sqrt_pos.mpr (norm_pos_iff.mpr hreg)).ne'
    congr 1
    calc (Real.sqrt ‖deriv c t‖)⁻¹
        = Real.sqrt ‖deriv c t‖ * (Real.sqrt ‖deriv c t‖ * Real.sqrt ‖deriv c t‖)⁻¹ := by
            field_simp [hs0]
      _ = Real.sqrt ‖deriv c t‖ * ‖deriv c t‖⁻¹ := by
            rw [Real.mul_self_sqrt (norm_nonneg _)]

end InnerProductSpaceCurveBridge

/-! ### 3. First-order elastic curve metrics and SRV pullback isometry -/

section ElasticCurveMetrics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Arc-length directional derivative $D_T h(t) = \|c'(t)\|^{-1} h'(t)$ of a variation $h$ along
a curve $c$. -/
noncomputable def arcLengthDeriv (c h : ℝ → E) (t : ℝ) : E :=
  ‖deriv c t‖⁻¹ • deriv h t

/-- Definitional unfolding of `PaperLib.InnerProductGeometry.arcLengthDeriv`. -/
lemma arcLengthDeriv_def (c h : ℝ → E) (t : ℝ) :
    arcLengthDeriv c h t = ‖deriv c t‖⁻¹ • deriv h t := by rfl

/-- The arc-length derivative along a constant curve vanishes. -/
@[simp]
theorem arcLengthDeriv_const_left (x : E) (h : ℝ → E) (t : ℝ) :
    arcLengthDeriv (fun _ ↦ x) h t = 0 := by
  simp [arcLengthDeriv_def]

/-- The arc-length derivative of a constant variation vanishes. -/
@[simp]
theorem arcLengthDeriv_const_right (c : ℝ → E) (x : E) (t : ℝ) :
    arcLengthDeriv c (fun _ ↦ x) t = 0 := by
  simp [arcLengthDeriv_def]

/-- Tangential orthogonal projection of $v \in E$ onto `curveTangent c t`:
$v^\top = \langle v, T_c(t) \rangle T_c(t)$. -/
noncomputable def curveTangentProj (c : ℝ → E) (v : E) (t : ℝ) : E :=
  ⟪v, curveTangent c t⟫ • curveTangent c t

/-- Definitional unfolding of `PaperLib.InnerProductGeometry.curveTangentProj`. -/
lemma curveTangentProj_def (c : ℝ → E) (v : E) (t : ℝ) :
    curveTangentProj c v t = ⟪v, curveTangent c t⟫ • curveTangent c t := by rfl

/-- Normal orthogonal projection of $v \in E$ relative to `curveTangent c t`:
$v^\perp = v - v^\top$. -/
noncomputable def curveNormalProj (c : ℝ → E) (v : E) (t : ℝ) : E :=
  v - curveTangentProj c v t

/-- Definitional unfolding of `PaperLib.InnerProductGeometry.curveNormalProj`. -/
lemma curveNormalProj_def (c : ℝ → E) (v : E) (t : ℝ) :
    curveNormalProj c v t = v - curveTangentProj c v t := by rfl

/-- The tangential projection of $0$ is $0$. -/
@[simp]
theorem curveTangentProj_zero (c : ℝ → E) (t : ℝ) : curveTangentProj c 0 t = 0 := by
  simp [curveTangentProj_def]

/-- The normal projection of $0$ is $0$. -/
@[simp]
theorem curveNormalProj_zero (c : ℝ → E) (t : ℝ) : curveNormalProj c 0 t = 0 := by
  simp [curveNormalProj_def]

/-- Orthogonal decomposition of any vector $v \in E$ into tangential and normal components along
$c$ at $t$. -/
theorem curveTangentProj_add_curveNormalProj (c : ℝ → E) (v : E) (t : ℝ) :
    curveTangentProj c v t + curveNormalProj c v t = v :=
  add_sub_cancel _ _

/-- At any regular parameter $c'(t) \neq 0$, the tangential projection $v^\top$ and normal
projection $w^\perp$ are orthogonal. -/
theorem inner_curveTangentProj_curveNormalProj {c : ℝ → E} {t : ℝ}
    (hreg : deriv c t ≠ 0) (v w : E) :
    ⟪curveTangentProj c v t, curveNormalProj c w t⟫ = 0 := by
  have hTT : ⟪curveTangent c t, curveTangent c t⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_curveTangent hreg, one_pow]
  rw [curveTangentProj_def, curveNormalProj_def, curveTangentProj_def,
    real_inner_smul_left, inner_sub_right, real_inner_smul_right, hTT, mul_one,
    real_inner_comm (curveTangent c t) w, sub_self, mul_zero]

/-- At any regular parameter $c'(t) \neq 0$, the normal projection $v^\perp$ and tangential
projection $w^\top$ are orthogonal. -/
theorem inner_curveNormalProj_curveTangentProj {c : ℝ → E} {t : ℝ}
    (hreg : deriv c t ≠ 0) (v w : E) :
    ⟪curveNormalProj c v t, curveTangentProj c w t⟫ = 0 := by
  rw [real_inner_comm, inner_curveTangentProj_curveNormalProj hreg]

/-- Pythagoras / orthogonal splitting of the inner product at a regular parameter $c'(t) \neq 0$:
$\langle v, w\rangle = \langle v^\top, w^\top\rangle + \langle v^\perp, w^\perp\rangle$. -/
theorem inner_eq_inner_curveTangentProj_add_curveNormalProj {c : ℝ → E} {t : ℝ}
    (hreg : deriv c t ≠ 0) (v w : E) :
    ⟪v, w⟫ =
      ⟪curveTangentProj c v t, curveTangentProj c w t⟫ +
        ⟪curveNormalProj c v t, curveNormalProj c w t⟫ := by
  conv_lhs =>
    rw [← curveTangentProj_add_curveNormalProj c v t,
      ← curveTangentProj_add_curveNormalProj c w t]
  rw [inner_add_left, inner_add_right, inner_add_right,
    inner_curveTangentProj_curveNormalProj hreg v w,
    inner_curveNormalProj_curveTangentProj hreg v w, add_zero, zero_add]

/-- Pointwise integrand of the first-order $(a, b)$-elastic curve metric:
$\bigl(a \langle (D_T h)^\top, (D_T k)^\top\rangle +
b \langle (D_T h)^\perp, (D_T k)^\perp\rangle\bigr) \|c'(t)\|$. -/
noncomputable def elasticIntegrand (a b : ℝ) (c h k : ℝ → E) (t : ℝ) : ℝ :=
  (a * ⟪curveTangentProj c (arcLengthDeriv c h t) t,
      curveTangentProj c (arcLengthDeriv c k t) t⟫ +
    b * ⟪curveNormalProj c (arcLengthDeriv c h t) t,
      curveNormalProj c (arcLengthDeriv c k t) t⟫) * ‖deriv c t‖

/-- Definitional unfolding of `PaperLib.InnerProductGeometry.elasticIntegrand`. -/
lemma elasticIntegrand_def (a b : ℝ) (c h k : ℝ → E) (t : ℝ) :
    elasticIntegrand a b c h k t =
      (a * ⟪curveTangentProj c (arcLengthDeriv c h t) t,
          curveTangentProj c (arcLengthDeriv c k t) t⟫ +
        b * ⟪curveNormalProj c (arcLengthDeriv c h t) t,
          curveNormalProj c (arcLengthDeriv c k t) t⟫) * ‖deriv c t‖ := by rfl

/-- The first-order $(a, b)$-elastic curve metric on parameter interval $[t_0, t_1]$:
$G^{a,b}_c(h, k) = \int_{t_0}^{t_1} \mathrm{elasticIntegrand}(a, b, c, h, k, t)\,dt$. -/
noncomputable def elasticCurveMetric (a b : ℝ) (c h k : ℝ → E) (t₀ t₁ : ℝ) : ℝ :=
  ∫ t in t₀..t₁, elasticIntegrand a b c h k t

/-- Definitional unfolding of `PaperLib.InnerProductGeometry.elasticCurveMetric`. -/
lemma elasticCurveMetric_def (a b : ℝ) (c h k : ℝ → E) (t₀ t₁ : ℝ) :
    elasticCurveMetric a b c h k t₀ t₁ = ∫ t in t₀..t₁, elasticIntegrand a b c h k t := by rfl

/-- The flat $L^2$ metric on curve variations $v, w : \mathbb{R} \to E$ over $[t_0, t_1]$:
$G^0(v, w) = \int_{t_0}^{t_1} \langle v(t), w(t)\rangle\,dt$. -/
noncomputable def flatCurveMetric (v w : ℝ → E) (t₀ t₁ : ℝ) : ℝ :=
  ∫ t in t₀..t₁, ⟪v t, w t⟫

/-- Definitional unfolding of `PaperLib.InnerProductGeometry.flatCurveMetric`. -/
lemma flatCurveMetric_def (v w : ℝ → E) (t₀ t₁ : ℝ) :
    flatCurveMetric v w t₀ t₁ = ∫ t in t₀..t₁, ⟪v t, w t⟫ := by rfl

/-- Symmetry of the pointwise elastic integrand in the two variation fields $h$ and $k$. -/
theorem elasticIntegrand_symm (a b : ℝ) (c h k : ℝ → E) (t : ℝ) :
    elasticIntegrand a b c h k t = elasticIntegrand a b c k h t := by
  simp only [elasticIntegrand_def, real_inner_comm]

/-- Symmetry of the first-order $(a, b)$-elastic curve metric in $h$ and $k$. -/
theorem elasticCurveMetric_symm (a b : ℝ) (c h k : ℝ → E) (t₀ t₁ : ℝ) :
    elasticCurveMetric a b c h k t₀ t₁ = elasticCurveMetric a b c k h t₀ t₁ := by
  simp only [elasticCurveMetric_def]
  exact intervalIntegral.integral_congr fun t _ ↦ elasticIntegrand_symm a b c h k t

/-- Nonnegativity of the pointwise elastic integrand for $a \ge 0$ and $b \ge 0$. -/
theorem elasticIntegrand_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (c h : ℝ → E) (t : ℝ) : 0 ≤ elasticIntegrand a b c h h t := by
  rw [elasticIntegrand_def]
  have hT : 0 ≤ ⟪curveTangentProj c (arcLengthDeriv c h t) t,
      curveTangentProj c (arcLengthDeriv c h t) t⟫ := real_inner_self_nonneg
  have hN : 0 ≤ ⟪curveNormalProj c (arcLengthDeriv c h t) t,
      curveNormalProj c (arcLengthDeriv c h t) t⟫ := real_inner_self_nonneg
  positivity

/-- Nonnegativity of `elasticCurveMetric a b c h h t₀ t₁` for $a \ge 0$, $b \ge 0$, and
$t_0 \le t_1$. -/
theorem elasticCurveMetric_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (c h : ℝ → E) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) :
    0 ≤ elasticCurveMetric a b c h h t₀ t₁ := by
  rw [elasticCurveMetric_def]
  exact intervalIntegral.integral_nonneg ht fun t _ ↦ elasticIntegrand_nonneg ha hb c h t

/-- At any regular parameter $c'(t) \neq 0$, the $(1, 1)$-elastic integrand reduces to the
first-order Sobolev integrand $\langle D_T h, D_T k\rangle \|c'(t)\|$. -/
theorem elasticIntegrand_one_one {c : ℝ → E} {t : ℝ} (hreg : deriv c t ≠ 0) (h k : ℝ → E) :
    elasticIntegrand 1 1 c h k t = ⟪arcLengthDeriv c h t, arcLengthDeriv c k t⟫ * ‖deriv c t‖ := by
  rw [elasticIntegrand_def, one_mul, one_mul,
    ← inner_eq_inner_curveTangentProj_add_curveNormalProj hreg]

/-- When $c'(t) \neq 0$ throughout `Set.uIcc t₀ t₁`, the $(1, 1)$-elastic metric equals the
first-order Sobolev metric $\int_{t_0}^{t_1} \langle D_T h, D_T k\rangle \|c'(t)\|\,dt$. -/
theorem elasticCurveMetric_one_one {c : ℝ → E} {t₀ t₁ : ℝ}
    (hreg : ∀ t ∈ Set.uIcc t₀ t₁, deriv c t ≠ 0) (h k : ℝ → E) :
    elasticCurveMetric 1 1 c h k t₀ t₁ =
      ∫ t in t₀..t₁, ⟪arcLengthDeriv c h t, arcLengthDeriv c k t⟫ * ‖deriv c t‖ := by
  rw [elasticCurveMetric_def]
  exact intervalIntegral.integral_congr fun t ht ↦ elasticIntegrand_one_one (hreg t ht) h k

private lemma deriv_rigidMotion_eq' {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : E ≃ₗᵢ[ℝ] F) (p₀ : F) (c : ℝ → E) (t : ℝ) :
    deriv (fun s ↦ L (c s) + p₀) t = L (deriv c t) := by
  rw [deriv_add_const]
  exact deriv_linearIsometryEquiv L c t

/-- Pointwise rigid-motion invariance of `elasticIntegrand` under $x \mapsto L(x) + p_0$ for
any linear isometry equivalence $L : E \simeq_{\mathrm{li}} F$ and translation $p_0 \in F$. -/
theorem elasticIntegrand_rigidMotion {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : E ≃ₗᵢ[ℝ] F) (p₀ : F) (a b : ℝ) (c h k : ℝ → E) (t : ℝ) :
    elasticIntegrand a b (fun s ↦ L (c s) + p₀) (fun s ↦ L (h s)) (fun s ↦ L (k s)) t =
      elasticIntegrand a b c h k t := by
  have hc' : deriv (fun s ↦ L (c s) + p₀) t = L (deriv c t) :=
    deriv_rigidMotion_eq' L p₀ c t
  have hh' : deriv (fun s ↦ L (h s)) t = L (deriv h t) :=
    deriv_linearIsometryEquiv L h t
  have hk' : deriv (fun s ↦ L (k s)) t = L (deriv k t) :=
    deriv_linearIsometryEquiv L k t
  have hT : curveTangent (fun s ↦ L (c s) + p₀) t = L (curveTangent c t) := by
    rw [curveTangent_def, curveTangent_def, hc', L.norm_map, map_smul]
  have hDh : arcLengthDeriv (fun s ↦ L (c s) + p₀) (fun s ↦ L (h s)) t =
      L (arcLengthDeriv c h t) := by
    rw [arcLengthDeriv_def, arcLengthDeriv_def, hc', hh', L.norm_map, map_smul]
  have hDk : arcLengthDeriv (fun s ↦ L (c s) + p₀) (fun s ↦ L (k s)) t =
      L (arcLengthDeriv c k t) := by
    rw [arcLengthDeriv_def, arcLengthDeriv_def, hc', hk', L.norm_map, map_smul]
  have hTp : ∀ v : E,
      curveTangentProj (fun s ↦ L (c s) + p₀) (L v) t = L (curveTangentProj c v t) := by
    intro v
    rw [curveTangentProj_def, curveTangentProj_def, hT, L.inner_map_map, map_smul]
  have hNp : ∀ v : E,
      curveNormalProj (fun s ↦ L (c s) + p₀) (L v) t = L (curveNormalProj c v t) := by
    intro v
    rw [curveNormalProj_def, curveNormalProj_def, hTp, map_sub]
  rw [elasticIntegrand_def, elasticIntegrand_def, hDh, hDk, hTp, hTp, hNp, hNp,
    L.inner_map_map, L.inner_map_map, hc', L.norm_map]

/-- Rigid-motion invariance of `elasticCurveMetric` under $x \mapsto L(x) + p_0$ for any linear
isometry equivalence $L : E \simeq_{\mathrm{li}} F$ and translation $p_0 \in F$. -/
theorem elasticCurveMetric_rigidMotion {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : E ≃ₗᵢ[ℝ] F) (p₀ : F) (a b : ℝ) (c h k : ℝ → E) (t₀ t₁ : ℝ) :
    elasticCurveMetric a b (fun s ↦ L (c s) + p₀) (fun s ↦ L (h s)) (fun s ↦ L (k s)) t₀ t₁ =
      elasticCurveMetric a b c h k t₀ t₁ := by
  simp only [elasticCurveMetric_def]
  exact intervalIntegral.integral_congr fun t _ ↦
    elasticIntegrand_rigidMotion L p₀ a b c h k t

private lemma elasticIntegrand_comp_of_pos {a b : ℝ} {c h k : ℝ → E} {φ : ℝ → ℝ} {t : ℝ}
    (hc : DifferentiableAt ℝ c (φ t)) (hh : DifferentiableAt ℝ h (φ t))
    (hk : DifferentiableAt ℝ k (φ t)) (hφ : DifferentiableAt ℝ φ t)
    (hφ' : 0 < deriv φ t) :
    elasticIntegrand a b (c ∘ φ) (h ∘ φ) (k ∘ φ) t =
      elasticIntegrand a b c h k (φ t) * deriv φ t := by
  have hdc : deriv (c ∘ φ) t = deriv φ t • deriv c (φ t) :=
    (hc.hasDerivAt.scomp t hφ.hasDerivAt).deriv
  have hdh : deriv (h ∘ φ) t = deriv φ t • deriv h (φ t) :=
    (hh.hasDerivAt.scomp t hφ.hasDerivAt).deriv
  have hdk : deriv (k ∘ φ) t = deriv φ t • deriv k (φ t) :=
    (hk.hasDerivAt.scomp t hφ.hasDerivAt).deriv
  have hnorm : ‖deriv (c ∘ φ) t‖ = deriv φ t * ‖deriv c (φ t)‖ := by
    rw [hdc, norm_smul, Real.norm_of_nonneg hφ'.le]
  have hT : curveTangent (c ∘ φ) t = curveTangent c (φ t) := by
    rw [curveTangent_def, curveTangent_def, hnorm, hdc, mul_inv, smul_smul]
    congr 1
    field_simp [hφ'.ne']
  have hDh : arcLengthDeriv (c ∘ φ) (h ∘ φ) t = arcLengthDeriv c h (φ t) := by
    rw [arcLengthDeriv_def, arcLengthDeriv_def, hnorm, hdh, mul_inv, smul_smul]
    congr 1
    field_simp [hφ'.ne']
  have hDk : arcLengthDeriv (c ∘ φ) (k ∘ φ) t = arcLengthDeriv c k (φ t) := by
    rw [arcLengthDeriv_def, arcLengthDeriv_def, hnorm, hdk, mul_inv, smul_smul]
    congr 1
    field_simp [hφ'.ne']
  have hTp : ∀ v : E, curveTangentProj (c ∘ φ) v t = curveTangentProj c v (φ t) := by
    intro v
    rw [curveTangentProj_def, curveTangentProj_def, hT]
  have hNp : ∀ v : E, curveNormalProj (c ∘ φ) v t = curveNormalProj c v (φ t) := by
    intro v
    rw [curveNormalProj_def, curveNormalProj_def, hTp]
  rw [elasticIntegrand_def, elasticIntegrand_def, hDh, hDk, hTp, hTp, hNp, hNp, hnorm]
  ring

private lemma continuousOn_derivWithin_Icc_of_contDiffOn {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : ℝ → G} {a b : ℝ} (hab : a < b) (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    ContinuousOn (derivWithin f (Icc a b)) (Icc a b) :=
  (hf.derivWithin (uniqueDiffOn_Icc hab) (m := 0) (by norm_num)).continuousOn

private lemma continuousOn_deriv_of_contDiffOn_of_deriv_ne_zero {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → G} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hne : ∀ t ∈ Icc a b, deriv f t ≠ 0) :
    ContinuousOn (deriv f) (Icc a b) := by
  have hcont := continuousOn_derivWithin_Icc_of_contDiffOn hab hf
  refine hcont.congr fun t ht ↦ ?_
  have hdiff : DifferentiableAt ℝ f t := differentiableAt_of_deriv_ne_zero (hne t ht)
  exact (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)).symm

/-- Orientation-preserving reparametrization invariance of the $(a, b)$-elastic curve metric:
if $s_0 \le s_1$, $\varphi$ is $C^1$ on `Set.uIcc s₀ s₁` with $\varphi'(t) > 0$ on
`Set.uIcc s₀ s₁`, $c$ is $C^1$ and regular on `Set.uIcc (φ s₀) (φ s₁)`, and $h, k$ are $C^1$ on
`Set.uIcc (φ s₀) (φ s₁)`, then
$G^{a,b}_{c \circ \varphi}(h \circ \varphi, k \circ \varphi) = G^{a,b}_c(h, k)$. -/
theorem elasticCurveMetric_comp (a b : ℝ) {c h k : ℝ → E} {φ : ℝ → ℝ} {s₀ s₁ : ℝ}
    (hs : s₀ ≤ s₁) (hφ : ContDiffOn ℝ 1 φ (Set.uIcc s₀ s₁))
    (hφ_pos : ∀ t ∈ Set.uIcc s₀ s₁, 0 < deriv φ t)
    (hc : ContDiffOn ℝ 1 c (Set.uIcc (φ s₀) (φ s₁)))
    (hc_reg : ∀ u ∈ Set.uIcc (φ s₀) (φ s₁), deriv c u ≠ 0)
    (hh : ContDiffOn ℝ 1 h (Set.uIcc (φ s₀) (φ s₁)))
    (hk : ContDiffOn ℝ 1 k (Set.uIcc (φ s₀) (φ s₁))) :
    elasticCurveMetric a b (c ∘ φ) (h ∘ φ) (k ∘ φ) s₀ s₁ =
      elasticCurveMetric a b c h k (φ s₀) (φ s₁) := by
  rcases hs.eq_or_lt with rfl | hslt
  · simp [elasticCurveMetric_def]
  rw [Set.uIcc_of_le hs] at hφ hφ_pos
  have hφ_diff : ∀ t ∈ Icc s₀ s₁, HasDerivAt φ (deriv φ t) t := fun t ht ↦
    (differentiableAt_of_deriv_ne_zero (hφ_pos t ht).ne').hasDerivAt
  have hφ_mono : StrictMonoOn φ (Icc s₀ s₁) :=
    strictMonoOn_of_deriv_pos (convex_Icc s₀ s₁) hφ.continuousOn fun t ht ↦
      hφ_pos t (interior_subset ht)
  have hφ_le : φ s₀ ≤ φ s₁ := (hφ_mono (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hslt).le
  have hφ_lt : φ s₀ < φ s₁ := hφ_mono (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hslt
  rw [Set.uIcc_of_le hφ_le] at hc hc_reg hh hk
  have hφ'_cont : ContinuousOn (deriv φ) (Icc s₀ s₁) :=
    continuousOn_deriv_of_contDiffOn_of_deriv_ne_zero hslt hφ fun t ht ↦ (hφ_pos t ht).ne'
  have hc'_cont : ContinuousOn (deriv c) (Icc (φ s₀) (φ s₁)) :=
    continuousOn_deriv_of_contDiffOn_of_deriv_ne_zero hφ_lt hc hc_reg
  let h' : ℝ → E := derivWithin h (Icc (φ s₀) (φ s₁))
  let k' : ℝ → E := derivWithin k (Icc (φ s₀) (φ s₁))
  have hh'_cont : ContinuousOn h' (Icc (φ s₀) (φ s₁)) :=
    continuousOn_derivWithin_Icc_of_contDiffOn hφ_lt hh
  have hk'_cont : ContinuousOn k' (Icc (φ s₀) (φ s₁)) :=
    continuousOn_derivWithin_Icc_of_contDiffOn hφ_lt hk
  let dh : ℝ → E := fun u ↦ ‖deriv c u‖⁻¹ • h' u
  let dk : ℝ → E := fun u ↦ ‖deriv c u‖⁻¹ • k' u
  let dhT : ℝ → E := fun u ↦ ⟪dh u, curveTangent c u⟫ • curveTangent c u
  let dkT : ℝ → E := fun u ↦ ⟪dk u, curveTangent c u⟫ • curveTangent c u
  let g : ℝ → ℝ := fun u ↦
    (a * ⟪dhT u, dkT u⟫ + b * ⟪dh u - dhT u, dk u - dkT u⟫) * ‖deriv c u‖
  have hg_cont : ContinuousOn g (Icc (φ s₀) (φ s₁)) := by
    have hnorm_c : ContinuousOn (fun u ↦ ‖deriv c u‖) (Icc (φ s₀) (φ s₁)) := hc'_cont.norm
    have hinv_c : ContinuousOn (fun u ↦ ‖deriv c u‖⁻¹) (Icc (φ s₀) (φ s₁)) :=
      hnorm_c.inv₀ fun u hu ↦ norm_ne_zero_iff.mpr (hc_reg u hu)
    have hT_c : ContinuousOn (curveTangent c) (Icc (φ s₀) (φ s₁)) :=
      (hinv_c.smul hc'_cont).congr fun u _ ↦ curveTangent_def c u
    have hdh_c : ContinuousOn dh (Icc (φ s₀) (φ s₁)) := hinv_c.smul hh'_cont
    have hdk_c : ContinuousOn dk (Icc (φ s₀) (φ s₁)) := hinv_c.smul hk'_cont
    have hdhT_c : ContinuousOn dhT (Icc (φ s₀) (φ s₁)) := (hdh_c.inner hT_c).smul hT_c
    have hdkT_c : ContinuousOn dkT (Icc (φ s₀) (φ s₁)) := (hdk_c.inner hT_c).smul hT_c
    exact ((continuousOn_const.mul (hdhT_c.inner hdkT_c)).add
      (continuousOn_const.mul ((hdh_c.sub hdhT_c).inner (hdk_c.sub hdkT_c)))).mul hnorm_c
  have hg_eq_Ioo : ∀ u ∈ Ioo (φ s₀) (φ s₁), g u = elasticIntegrand a b c h k u := fun u hu ↦ by
    have hmem := Icc_mem_nhds hu.1 hu.2
    have hhu : h' u = deriv h u := derivWithin_of_mem_nhds hmem
    have hku : k' u = deriv k u := derivWithin_of_mem_nhds hmem
    simp only [g, dh, dk, dhT, dkT, elasticIntegrand_def, curveNormalProj_def,
      curveTangentProj_def, arcLengthDeriv_def, hhu, hku]
  have hmaps : φ '' Icc s₀ s₁ ⊆ Icc (φ s₀) (φ s₁) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hφ_mono.monotoneOn (left_mem_Icc.mpr hs) ht ht.1,
      hφ_mono.monotoneOn ht (right_mem_Icc.mpr hs) ht.2⟩
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := s₀) (b := s₁)
    (fun t ht ↦ hφ_diff t (by simpa [Set.uIcc_of_le hs] using ht))
    (by simpa [Set.uIcc_of_le hs] using hφ'_cont)
    (hg_cont.mono (by simpa [Set.uIcc_of_le hs] using hmaps))
  have hrhs_eq : ∫ u in φ s₀..φ s₁, g u = elasticCurveMetric a b c h k (φ s₀) (φ s₁) := by
    rw [elasticCurveMetric_def, intervalIntegral.integral_of_le hφ_le,
      intervalIntegral.integral_of_le hφ_le]
    refine MeasureTheory.integral_congr_ae ?_
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact hg_eq_Ioo u hu
  have hlhs_eq : elasticCurveMetric a b (c ∘ φ) (h ∘ φ) (k ∘ φ) s₀ s₁ =
      ∫ t in s₀..s₁, g (φ t) * deriv φ t := by
    rw [elasticCurveMetric_def, intervalIntegral.integral_of_le hs,
      intervalIntegral.integral_of_le hs]
    refine MeasureTheory.integral_congr_ae ?_
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht_icc : t ∈ Icc s₀ s₁ := Ioo_subset_Icc_self ht
    have hφt_ioo : φ t ∈ Ioo (φ s₀) (φ s₁) :=
      ⟨hφ_mono (left_mem_Icc.mpr hs) ht_icc ht.1, hφ_mono ht_icc (right_mem_Icc.mpr hs) ht.2⟩
    have hnhds : Icc (φ s₀) (φ s₁) ∈ 𝓝 (φ t) := Icc_mem_nhds hφt_ioo.1 hφt_ioo.2
    have hcdiff : DifferentiableAt ℝ c (φ t) :=
      (hc.differentiableOn one_ne_zero).differentiableAt hnhds
    have hhdiff : DifferentiableAt ℝ h (φ t) :=
      (hh.differentiableOn one_ne_zero).differentiableAt hnhds
    have hkdiff : DifferentiableAt ℝ k (φ t) :=
      (hk.differentiableOn one_ne_zero).differentiableAt hnhds
    rw [elasticIntegrand_comp_of_pos hcdiff hhdiff hkdiff (hφ_diff t ht_icc).differentiableAt
      (hφ_pos t ht_icc), hg_eq_Ioo (φ t) hφt_ioo]
  rw [hlhs_eq, ← hrhs_eq]
  exact hsub

/-- Directional derivative of the curve-level SRV map along variation $h$:
$\delta_h \mathrm{srv}(c)(t) = \sqrt{\|c'(t)\|} \bigl(\tfrac{1}{2} (D_T h(t))^\top +
(D_T h(t))^\perp\bigr)$. -/
noncomputable def srvCurveVariation (c h : ℝ → E) (t : ℝ) : E :=
  Real.sqrt ‖deriv c t‖ •
    ((2⁻¹ : ℝ) • curveTangentProj c (arcLengthDeriv c h t) t +
      curveNormalProj c (arcLengthDeriv c h t) t)

/-- Definitional unfolding of `PaperLib.InnerProductGeometry.srvCurveVariation`. -/
lemma srvCurveVariation_def (c h : ℝ → E) (t : ℝ) :
    srvCurveVariation c h t =
      Real.sqrt ‖deriv c t‖ •
        ((2⁻¹ : ℝ) • curveTangentProj c (arcLengthDeriv c h t) t +
          curveNormalProj c (arcLengthDeriv c h t) t) := by rfl

/-- First variation of `srvCurve` along a differentiable perturbation $c + \varepsilon h$:
at any parameter $t$ where $c, h$ are differentiable and $c'(t) \neq 0$,
$\left.\frac{d}{d\varepsilon}\right|_{\varepsilon = 0} \mathrm{srv}(c + \varepsilon h)(t) =
\mathrm{srvCurveVariation}(c, h, t)$. -/
theorem hasDerivAt_srvCurve_variation {c h : ℝ → E} {t : ℝ}
    (hc : DifferentiableAt ℝ c t) (hh : DifferentiableAt ℝ h t) (hreg : deriv c t ≠ 0) :
    HasDerivAt (fun ε : ℝ ↦ srvCurve (fun s ↦ c s + ε • h s) t)
      (srvCurveVariation c h t) 0 := by
  have hfun : (fun ε : ℝ ↦ srvCurve (fun s ↦ c s + ε • h s) t) =
      fun ε : ℝ ↦ srvVector (deriv c t + ε • deriv h t) := by
    funext ε
    have hd : HasDerivAt (fun s ↦ c s + ε • h s) (deriv c t + ε • deriv h t) t :=
      hc.hasDerivAt.add (hh.hasDerivAt.const_smul ε)
    rw [srvCurve_def, hd.deriv]
  rw [hfun]
  have hpath : HasDerivAt (fun ε : ℝ ↦ deriv c t + ε • deriv h t) (deriv h t) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (deriv h t)).const_add (deriv c t)
  have h0 : deriv c t + (0 : ℝ) • deriv h t = deriv c t := by simp
  have hcomp := (h0 ▸ hasFDerivAt_srvVector hreg).comp_hasDerivAt (0 : ℝ) hpath
  have hcomp' : HasDerivAt (fun ε : ℝ ↦ srvVector (deriv c t + ε • deriv h t))
      ((Real.sqrt ‖deriv c t‖)⁻¹ •
        (deriv h t - (2 * ‖deriv c t‖ ^ 2)⁻¹ • ⟪deriv c t, deriv h t⟫ • deriv c t)) 0 := by
    simpa [Function.comp_def, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply] using hcomp
  refine hcomp'.congr_deriv ?_
  have hs0 : Real.sqrt ‖deriv c t‖ ≠ 0 := (Real.sqrt_pos.mpr (norm_pos_iff.mpr hreg)).ne'
  rw [srvCurveVariation_def, curveNormalProj_def]
  have halg : (2⁻¹ : ℝ) • curveTangentProj c (arcLengthDeriv c h t) t +
      (arcLengthDeriv c h t - curveTangentProj c (arcLengthDeriv c h t) t) =
      arcLengthDeriv c h t - (2⁻¹ : ℝ) • curveTangentProj c (arcLengthDeriv c h t) t := by
    rw [sub_eq_add_neg, ← add_assoc, add_comm ((2⁻¹ : ℝ) • _), add_assoc,
      ← neg_one_smul ℝ (curveTangentProj c (arcLengthDeriv c h t) t), ← add_smul]
    norm_num
    rw [← sub_eq_add_neg]
  rw [halg, arcLengthDeriv_def, curveTangentProj_def, curveTangent_def]
  simp only [real_inner_smul_left, real_inner_smul_right, smul_sub, smul_smul]
  rw [real_inner_comm (deriv h t) (deriv c t)]
  have hn0 : ‖deriv c t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hc1 : Real.sqrt ‖deriv c t‖ * ‖deriv c t‖⁻¹ = (Real.sqrt ‖deriv c t‖)⁻¹ := by
    field_simp [hs0, hn0]
    exact Real.sq_sqrt (norm_nonneg (deriv c t))
  congr 1
  · congr 1
    exact hc1.symm
  · congr 1
    calc (Real.sqrt ‖deriv c t‖)⁻¹ * ((2 * ‖deriv c t‖ ^ 2)⁻¹ * ⟪deriv h t, deriv c t⟫)
        = (Real.sqrt ‖deriv c t‖ * ‖deriv c t‖⁻¹) *
            ((2 * ‖deriv c t‖ ^ 2)⁻¹ * ⟪deriv h t, deriv c t⟫) := by rw [hc1]
      _ = Real.sqrt ‖deriv c t‖ * (2⁻¹ * (‖deriv c t‖⁻¹ *
            (‖deriv c t‖⁻¹ * ⟪deriv h t, deriv c t⟫) * ‖deriv c t‖⁻¹)) := by
          rw [mul_inv, ← inv_pow]
          ring

/-- **Pointwise SRV pullback isometry**: at any regular parameter $c'(t) \neq 0$,
$\langle \delta_h \mathrm{srv}(c)(t), \delta_k \mathrm{srv}(c)(t) \rangle =
\mathrm{elasticIntegrand}(1 / 4, 1, c, h, k, t)$. -/
theorem inner_srvCurveVariation_eq_elasticIntegrand {c : ℝ → E} {t : ℝ}
    (hreg : deriv c t ≠ 0) (h k : ℝ → E) :
    ⟪srvCurveVariation c h t, srvCurveVariation c k t⟫ = elasticIntegrand (1 / 4) 1 c h k t := by
  rw [srvCurveVariation_def, srvCurveVariation_def, elasticIntegrand_def,
    real_inner_smul_left, real_inner_smul_right]
  have hmul : Real.sqrt ‖deriv c t‖ * Real.sqrt ‖deriv c t‖ = ‖deriv c t‖ :=
    Real.mul_self_sqrt (norm_nonneg _)
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    inner_curveTangentProj_curveNormalProj hreg,
    inner_curveNormalProj_curveTangentProj hreg]
  simp only [mul_zero, add_zero, zero_add, one_mul]
  calc Real.sqrt ‖deriv c t‖ * (Real.sqrt ‖deriv c t‖ *
        (2⁻¹ * (2⁻¹ * ⟪curveTangentProj c (arcLengthDeriv c h t) t,
          curveTangentProj c (arcLengthDeriv c k t) t⟫) +
          ⟪curveNormalProj c (arcLengthDeriv c h t) t,
            curveNormalProj c (arcLengthDeriv c k t) t⟫))
      = (Real.sqrt ‖deriv c t‖ * Real.sqrt ‖deriv c t‖) *
          ((2⁻¹ * 2⁻¹) * ⟪curveTangentProj c (arcLengthDeriv c h t) t,
            curveTangentProj c (arcLengthDeriv c k t) t⟫ +
            ⟪curveNormalProj c (arcLengthDeriv c h t) t,
              curveNormalProj c (arcLengthDeriv c k t) t⟫) := by ring
    _ = (1 / 4 * ⟪curveTangentProj c (arcLengthDeriv c h t) t,
            curveTangentProj c (arcLengthDeriv c k t) t⟫ +
          ⟪curveNormalProj c (arcLengthDeriv c h t) t,
            curveNormalProj c (arcLengthDeriv c k t) t⟫) * ‖deriv c t‖ := by
          rw [hmul]; ring

/-- **Integral SRV pullback isometry**: whenever $c'(t) \neq 0$ for all $t \in [t_0, t_1]$,
the flat $L^2$ inner product of the SRV variations equals the $(1 / 4, 1)$-elastic curve metric:
$G^0(\delta_h \mathrm{srv}(c), \delta_k \mathrm{srv}(c)) = G^{1/4, 1}_c(h, k)$. -/
theorem flatCurveMetric_srvCurveVariation_eq_elasticCurveMetric {c : ℝ → E} {t₀ t₁ : ℝ}
    (hreg : ∀ t ∈ Set.uIcc t₀ t₁, deriv c t ≠ 0) (h k : ℝ → E) :
    flatCurveMetric (srvCurveVariation c h) (srvCurveVariation c k) t₀ t₁ =
      elasticCurveMetric (1 / 4) 1 c h k t₀ t₁ := by
  rw [flatCurveMetric_def, elasticCurveMetric_def]
  exact intervalIntegral.integral_congr fun t ht ↦
    inner_srvCurveVariation_eq_elasticIntegrand (hreg t ht) h k

end ElasticCurveMetrics

/-! ### 4. Concrete benchmarks on `EuclideanSpace ℝ (Fin 2)` -/

section Benchmarks

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private lemma deriv_linear_vec2 (x₀ x₁ : ℝ) (t : ℝ) :
    deriv (fun s : ℝ ↦ !₂[s * x₀, s * x₁]) t = !₂[x₀, x₁] := by
  have hfun : (fun s : ℝ ↦ !₂[s * x₀, s * x₁]) = fun s : ℝ ↦ s • (!₂[x₀, x₁] : ℝ²) := by
    funext s
    ext i
    fin_cases i <;> simp
  rw [hfun]
  have hd : HasDerivAt (fun s : ℝ ↦ s • (!₂[x₀, x₁] : ℝ²)) (!₂[x₀, x₁] : ℝ²) t := by
    simpa using (hasDerivAt_id t).smul_const (!₂[x₀, x₁] : ℝ²)
  exact hd.deriv

private lemma unit_x_norm : ‖(!₂[1, 0] : ℝ²)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp

private lemma unit_y_norm : ‖(!₂[0, 1] : ℝ²)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp

private lemma inner_unit_x_unit_y : ⟪(!₂[1, 0] : ℝ²), (!₂[0, 1] : ℝ²)⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num

private lemma line_x_deriv (t : ℝ) : deriv (fun s : ℝ ↦ (!₂[s, 0] : ℝ²)) t = !₂[1, 0] := by
  simpa using deriv_linear_vec2 1 0 t

private lemma line_y_deriv (t : ℝ) : deriv (fun s : ℝ ↦ (!₂[0, s] : ℝ²)) t = !₂[0, 1] := by
  simpa using deriv_linear_vec2 0 1 t

private lemma line_x_reg (t : ℝ) : deriv (fun s : ℝ ↦ (!₂[s, 0] : ℝ²)) t ≠ 0 := by
  intro h0
  have hn := congrArg norm h0
  rw [line_x_deriv t, unit_x_norm, norm_zero] at hn
  norm_num at hn

private lemma line_x_tangent (t : ℝ) : curveTangent (fun s : ℝ ↦ (!₂[s, 0] : ℝ²)) t = !₂[1, 0] := by
  rw [curveTangent_def, line_x_deriv t, unit_x_norm, inv_one, one_smul]

/-- Benchmark on `ℝ²`: for the unit-speed line $c(t) = (t, 0)$ and purely tangential variation
$h_1(t) = (t, 0)$, the $(a, b)$-elastic integrand equals $a$, the $(1/4, 1)$-elastic metric on
$[0, 1]$ equals $1/4$, and the pullback flat $L^2$ metric equals $1/4$ (whereas the Sobolev
$(1, 1)$-metric equals $1 \neq 1/4$). -/
theorem elasticCurveMetric_benchmark_tangential :
    let c : ℝ → ℝ² := fun t ↦ !₂[t, 0]
    let h₁ : ℝ → ℝ² := fun t ↦ !₂[t, 0]
    (∀ a b t : ℝ, elasticIntegrand a b c h₁ h₁ t = a) ∧
      elasticCurveMetric (1 / 4) 1 c h₁ h₁ 0 1 = 1 / 4 ∧
      flatCurveMetric (srvCurveVariation c h₁) (srvCurveVariation c h₁) 0 1 = 1 / 4 ∧
      elasticCurveMetric 1 1 c h₁ h₁ 0 1 ≠ elasticCurveMetric (1 / 4) 1 c h₁ h₁ 0 1 := by
  intro c h₁
  have hpt : ∀ a b t : ℝ, elasticIntegrand a b c h₁ h₁ t = a := fun a b t ↦ by
    have hDh : arcLengthDeriv c h₁ t = !₂[1, 0] := by
      rw [arcLengthDeriv_def, line_x_deriv t, unit_x_norm, inv_one, one_smul]
    have hTp : curveTangentProj c (arcLengthDeriv c h₁ t) t = !₂[1, 0] := by
      rw [curveTangentProj_def, hDh, line_x_tangent t, real_inner_self_eq_norm_sq, unit_x_norm,
        one_pow, one_smul]
    have hNp : curveNormalProj c (arcLengthDeriv c h₁ t) t = 0 := by
      rw [curveNormalProj_def, hTp, hDh, sub_self]
    rw [elasticIntegrand_def, hTp, hNp, inner_zero_left, mul_zero, add_zero,
      real_inner_self_eq_norm_sq, line_x_deriv t, unit_x_norm, one_pow, mul_one, mul_one]
  refine ⟨hpt, ?_, ?_, ?_⟩
  · simp [elasticCurveMetric_def, hpt]
  · rw [flatCurveMetric_srvCurveVariation_eq_elasticCurveMetric (c := c) (fun t _ ↦ line_x_reg t)]
    simp [elasticCurveMetric_def, hpt]
  · simp only [elasticCurveMetric_def, hpt, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, one_mul, ne_eq]
    norm_num

/-- Benchmark on `ℝ²`: for the unit-speed line $c(t) = (t, 0)$ and purely normal variation
$h_2(t) = (0, t)$, the $(a, b)$-elastic integrand equals $b$, both `elasticCurveMetric (1 / 4) 1`
and the pullback `flatCurveMetric` on $[0, 1]$ equal $1$, and the cross term with $c$ vanishes. -/
theorem elasticCurveMetric_benchmark_normal :
    let c : ℝ → ℝ² := fun t ↦ !₂[t, 0]
    let h₂ : ℝ → ℝ² := fun t ↦ !₂[0, t]
    (∀ a b t : ℝ, elasticIntegrand a b c h₂ h₂ t = b) ∧
      elasticCurveMetric (1 / 4) 1 c h₂ h₂ 0 1 = 1 ∧
      flatCurveMetric (srvCurveVariation c h₂) (srvCurveVariation c h₂) 0 1 = 1 ∧
      elasticCurveMetric (1 / 4) 1 c c h₂ 0 1 = 0 := by
  intro c h₂
  have hpt : ∀ a b t : ℝ, elasticIntegrand a b c h₂ h₂ t = b := fun a b t ↦ by
    have hDh : arcLengthDeriv c h₂ t = !₂[0, 1] := by
      rw [arcLengthDeriv_def, line_x_deriv t, line_y_deriv t, unit_x_norm, inv_one, one_smul]
    have hTp : curveTangentProj c (arcLengthDeriv c h₂ t) t = 0 := by
      rw [curveTangentProj_def, hDh, line_x_tangent t, real_inner_comm, inner_unit_x_unit_y,
        zero_smul]
    have hNp : curveNormalProj c (arcLengthDeriv c h₂ t) t = !₂[0, 1] := by
      rw [curveNormalProj_def, hTp, hDh, sub_zero]
    rw [elasticIntegrand_def, hTp, hNp, inner_zero_left, mul_zero, zero_add,
      real_inner_self_eq_norm_sq, unit_y_norm, line_x_deriv t, unit_x_norm, one_pow, mul_one,
      mul_one]
  refine ⟨hpt, ?_, ?_, ?_⟩
  · simp [elasticCurveMetric_def, hpt]
  · rw [flatCurveMetric_srvCurveVariation_eq_elasticCurveMetric (c := c) (fun t _ ↦ line_x_reg t)]
    simp [elasticCurveMetric_def, hpt]
  · rw [elasticCurveMetric_def]
    have hzero : ∀ t : ℝ, elasticIntegrand (1 / 4) 1 c c h₂ t = 0 := fun t ↦ by
      have hDc : arcLengthDeriv c c t = !₂[1, 0] := by
        rw [arcLengthDeriv_def, line_x_deriv t, unit_x_norm, inv_one, one_smul]
      have hDh : arcLengthDeriv c h₂ t = !₂[0, 1] := by
        rw [arcLengthDeriv_def, line_x_deriv t, line_y_deriv t, unit_x_norm, inv_one, one_smul]
      have hTp1 : curveTangentProj c (arcLengthDeriv c c t) t = !₂[1, 0] := by
        rw [curveTangentProj_def, hDc, line_x_tangent t, real_inner_self_eq_norm_sq, unit_x_norm,
          one_pow, one_smul]
      have hNp1 : curveNormalProj c (arcLengthDeriv c c t) t = 0 := by
        rw [curveNormalProj_def, hTp1, hDc, sub_self]
      have hTp2 : curveTangentProj c (arcLengthDeriv c h₂ t) t = 0 := by
        rw [curveTangentProj_def, hDh, line_x_tangent t, real_inner_comm, inner_unit_x_unit_y,
          zero_smul]
      rw [elasticIntegrand_def, hTp2, hNp1, inner_zero_right, inner_zero_left, mul_zero, mul_zero,
        add_zero, zero_mul]
    rw [intervalIntegral.integral_congr fun t _ ↦ hzero t]
    simp

end Benchmarks

end PaperLib.InnerProductGeometry
