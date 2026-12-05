module

public import PaperLib.Geometry.Hyperbolic.ConformalDensity
public import Mathlib.GroupTheory.FreeGroup.Basic
public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup

import PaperLib.Geometry.Hyperbolic.PoissonArcEstimate
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import TauCeti.Analysis.Complex.Fuchsian.Cusp.Datum
import TauCeti.Analysis.Complex.Fuchsian.ProperAction
import TauCeti.Analysis.Complex.Fuchsian.Stabilizer
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
import TauCeti.Geometry.Manifold.Instances.OnePoint.ContinuousSMul
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Uniqueness of Hyperbolic Conformal Densities and Boundary Arc Displacement Bounds

This module proves uniqueness of constant-mass conformal densities on the visual boundary sphere
`HypSphere m` of hyperbolic `(m + 1)`-space (`HypSpace m`, `1 ≤ m`), boundary north-south criteria
excluding invariant finite boundary measures, and two-dimensional hyperbolic displacement bounds
from measures dominated by `visualMeasure`.

## Main declarations

* `PaperLib.HyperbolicConformal.eq_zero_or_eq_dim_of_totalMass_const`: a `D`-conformal density on
  `HypSpace m` (`1 ≤ m`) with positive constant total mass satisfies `D = 0` or `D = m`.
* `PaperLib.HyperbolicConformal.eq_smul_areaDensity_of_totalMass_const_dim`,
  `PaperLib.HyperbolicConformal.measure_eq_smul_visualMeasure_of_totalMass_const_dim`: an
  `m`-conformal density (`1 ≤ m`) with constant total mass `C` is `C` times
  `ConformalDensity.areaDensity m`.
* `PaperLib.HyperbolicConformal.HasNoInvariantFiniteMeasure`,
  `PaperLib.HyperbolicConformal.hasNoInvariantFiniteMeasure_def`: exclusion of nonzero invariant
  finite Borel measures on `HypSphere m`.
* `PaperLib.HyperbolicConformal.prop_conformalDensity_eq_smul_areaDensity`,
  `PaperLib.HyperbolicConformal.eq_dim_and_smul_areaDensity_of_totalMass_const`:
  conformal density uniqueness under invariant-measure exclusion.
* `PaperLib.HyperbolicConformal.hasNoInvariantFiniteMeasure_of_northSouth`,
  `PaperLib.HyperbolicConformal.hasNoInvariantFiniteMeasure_map_psl2RToLorentz1_of_freeGroup`,
  and `PaperLib.HyperbolicConformal.hasNoInvariantFiniteMeasure_map_psl2RToLorentz1_`
  `of_discrete_torsionFree`: north-south and discrete Fuchsian criteria for
  `HasNoInvariantFiniteMeasure`.
* `PaperLib.HyperbolicConformal.tan_le_exp_mul_tan_of_measure_le_visualMeasure`,
  `PaperLib.HyperbolicConformal.log_tan_div_tan_le_of_measure_le_visualMeasure`,
  `PaperLib.HyperbolicConformal.tan_le_exp_mul_tan_of_measure_le_visualMeasure_upperHalfPlane`,
  `PaperLib.HyperbolicConformal.log_tan_div_tan_le_of_measure_le_visualMeasure_upperHalfPlane`:
  hyperbolic displacement bounds on `HypSpace 1` and `ℍ`.

## References

* D. Sullivan, *The density at infinity of a discrete group of hyperbolic motions*, Publ. Math.
  IHÉS 50 (1979), 171–202, DOI `10.1007/BF02684773`.
* A. F. Beardon, *The Geometry of Discrete Groups*, Springer, 1983,
  DOI `10.1007/978-1-4612-1146-4`.
* P. J. Nicholls, *The Ergodic Theory of Discrete Groups*, Cambridge University Press, 1989,
  DOI `10.1017/CBO9780511600678`.
* M. Culler and P. B. Shalen, *Paradoxical decompositions, 2-generator Kleinian groups, and volumes
  of hyperbolic 3-manifolds*, J. Amer. Math. Soc. 5 (1992), 231–288,
  DOI `10.1090/S0894-0347-1992-1135928-4`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Real InnerProductSpace Matrix MatrixGroups UpperHalfPlane OnePoint
open scoped Pointwise commutatorElement

namespace PaperLib.HyperbolicConformal

open TauCeti TauCeti.Mostow TauCeti.Mostow.LorentzGroup

/-! ### Part 1: Radial Geodesic Ray and Exponent Rigidity -/

section ExponentRigidity

variable {m : ℕ}

private def radialRay (r : ℝ) (ω : HypSphere m) : HypSpace m :=
  WithMetric.toWithMetric (hypMetric m) (Real.sinh r • (ω : EuclideanSpace ℝ (Fin (m + 1))))

private theorem hypTime_radialRay (r : ℝ) (ω : HypSphere m) :
    hypTime (radialRay r ω).ofWithMetric = Real.cosh r := by
  change hypTime (Real.sinh r • (ω : EuclideanSpace ℝ (Fin (m + 1)))) = Real.cosh r
  rw [hypTime_def, norm_smul, Real.norm_eq_abs, hypSphere_norm, mul_one, sq_abs]
  have hch : 1 + Real.sinh r ^ 2 = Real.cosh r ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq r]
  rw [hch, Real.sqrt_sq (Real.cosh_pos r).le]

private theorem poissonKernel_hypOrigin_radialRay (r : ℝ) (ω θ : HypSphere m) :
    poissonKernel (hypOrigin m) (radialRay r ω) θ =
      (Real.cosh r - Real.sinh r *
        ⟪(ω : EuclideanSpace ℝ (Fin (m + 1))), (θ : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ)⁻¹ := by
  rw [poissonKernel_hypOrigin, hypTime_radialRay]
  change (Real.cosh r - ⟪Real.sinh r • (ω : EuclideanSpace ℝ (Fin (m + 1))),
    (θ : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ)⁻¹ = _
  rw [inner_smul_left]; simp

private theorem continuous_poissonKernel_radialRay_prod (r : ℝ) :
    Continuous (fun p : HypSphere m × HypSphere m ↦
      poissonKernel (hypOrigin m) (radialRay r p.1) p.2) := by
  have h1 : Continuous (fun p : HypSphere m × HypSphere m ↦ radialRay r p.1) :=
    WithMetric.continuous_toWithMetric.comp
      ((continuous_const (y := Real.sinh r)).smul (continuous_subtype_val.comp continuous_fst))
  simp_rw [poissonKernel_def, busemann_hypOrigin, zero_sub]
  exact Real.continuous_exp.comp (continuous_busemann.comp (h1.prodMk continuous_snd)).neg

private theorem exp_neg_abs_le_cosh_sub_sinh_mul {r x : ℝ} (hx : |x| ≤ 1) :
    Real.exp (-|r|) ≤ Real.cosh r - Real.sinh r * x := by
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  have h1 : Real.cosh r - Real.sinh r = Real.exp (-r) := by rw [Real.cosh_eq, Real.sinh_eq]; ring
  have h2 : Real.cosh r + Real.sinh r = Real.exp r := by rw [Real.cosh_eq, Real.sinh_eq]; ring
  rcases le_or_gt 0 r with hr | hr
  · rw [abs_of_nonneg hr]; nlinarith [Real.sinh_nonneg_iff.mpr hr]
  · rw [abs_of_neg hr, neg_neg]; nlinarith [Real.sinh_neg_iff.mpr hr]

private theorem cosh_sub_sinh_mul_pos {r x : ℝ} (hx : |x| ≤ 1) :
    0 < Real.cosh r - Real.sinh r * x :=
  (Real.exp_pos _).trans_le (exp_neg_abs_le_cosh_sub_sinh_mul hx)

private theorem cosh_sub_sinh_mul_le_exp_abs {r x : ℝ} (hx : |x| ≤ 1) :
    Real.cosh r - Real.sinh r * x ≤ Real.exp |r| := by
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  have h1 : Real.cosh r - Real.sinh r = Real.exp (-r) := by rw [Real.cosh_eq, Real.sinh_eq]; ring
  have h2 : Real.cosh r + Real.sinh r = Real.exp r := by rw [Real.cosh_eq, Real.sinh_eq]; ring
  rcases le_or_gt 0 r with hr | hr
  · rw [abs_of_nonneg hr]; nlinarith [Real.sinh_nonneg_iff.mpr hr]
  · rw [abs_of_neg hr]; nlinarith [Real.sinh_neg_iff.mpr hr]

private theorem rpow_cosh_sub_sinh_le {r x : ℝ} (hx : |x| ≤ 1) (p : ℝ) :
    (Real.cosh r - Real.sinh r * x) ^ p ≤ Real.exp (|p| * |r|) := by
  have hpos := cosh_sub_sinh_mul_pos (r := r) hx
  rw [← Real.exp_log hpos, ← Real.exp_mul]
  refine Real.exp_le_exp.mpr <| (le_abs_self _).trans ?_
  rw [abs_mul, mul_comm |p|]
  refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (abs_nonneg p)
  · rw [← Real.log_exp (-|r|)]; exact Real.log_le_log (Real.exp_pos _)
      (exp_neg_abs_le_cosh_sub_sinh_mul hx)
  · rw [← Real.log_exp |r|]; exact Real.log_le_log hpos (cosh_sub_sinh_mul_le_exp_abs hx)

private theorem abs_coord_zero_le_one (ω : HypSphere m) :
    |(ω : EuclideanSpace ℝ (Fin (m + 1))) 0| ≤ 1 := by
  simpa [Real.norm_eq_abs, hypSphere_norm] using
    PiLp.norm_apply_le (ω : EuclideanSpace ℝ (Fin (m + 1))) (0 : Fin (m + 1))

private theorem abs_sinh_sub_cosh_mul_le {t x : ℝ} (ht : |t| ≤ 1) (hx : |x| ≤ 1) :
    |Real.sinh t - Real.cosh t * x| ≤ Real.sinh 1 + Real.cosh 1 := by
  obtain ⟨ht1, ht2⟩ := abs_le.mp ht
  have hs : |Real.sinh t| ≤ Real.sinh 1 :=
    abs_le.mpr ⟨by rw [← Real.sinh_neg]; exact Real.sinh_le_sinh.mpr (by linarith),
      Real.sinh_le_sinh.mpr ht2⟩
  have hc : Real.cosh t ≤ Real.cosh 1 := by rw [Real.cosh_le_cosh, abs_one]; exact ht
  calc |Real.sinh t - Real.cosh t * x|
      ≤ |Real.sinh t| + Real.cosh t * |x| := by
        simpa [abs_mul, abs_of_pos (Real.cosh_pos t)] using abs_sub (Real.sinh t) (Real.cosh t * x)
    _ ≤ Real.sinh 1 + Real.cosh 1 * 1 :=
        add_le_add hs (mul_le_mul hc hx (abs_nonneg _) (Real.cosh_pos 1).le)
    _ = Real.sinh 1 + Real.cosh 1 := by ring

private theorem integral_radial_poissonKernel_rpow_eq (D r : ℝ) (θ : HypSphere m) :
    ∫ ω : HypSphere m, poissonKernel (hypOrigin m) (radialRay r ω) θ ^ D ∂(sphereMeasure m) =
      ∫ ω : HypSphere m,
        (Real.cosh r - Real.sinh r * (ω : EuclideanSpace ℝ (Fin (m + 1))) 0) ^ (-D)
          ∂(sphereMeasure m) := by
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_single_zero
    (show ‖(θ : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 from hypSphere_norm θ)
  have hcont : Continuous (fun ω : HypSphere m ↦
      poissonKernel (hypOrigin m) (radialRay r ω) θ ^ D) :=
    ((continuous_poissonKernel_radialRay_prod r).comp (continuous_id.prodMk continuous_const))
      |>.rpow_const fun ω ↦ Or.inl (poissonKernel_pos _ _ _).ne'
  conv_lhs => rw [← sphereMeasure_map_ofOrthogonal U]
  rw [integral_map (continuous_lorentzAction_sphere (ofOrthogonal U)).measurable.aemeasurable
    hcont.aestronglyMeasurable]
  congr 1; funext ω
  rw [poissonKernel_hypOrigin_radialRay, ofOrthogonal_smul_sphere, ← hU, U.inner_map_map,
    EuclideanSpace.inner_single_right]
  simp only [one_mul, conj_trivial]
  rw [Real.inv_rpow (cosh_sub_sinh_mul_pos (abs_coord_zero_le_one ω)).le D,
    Real.rpow_neg (cosh_sub_sinh_mul_pos (abs_coord_zero_le_one ω)).le]

private theorem integral_coord_zero_sq_sphereMeasure (m : ℕ) :
    ∫ ω : HypSphere m, ((ω : EuclideanSpace ℝ (Fin (m + 1))) 0) ^ 2 ∂(sphereMeasure m) =
      ((m + 1 : ℝ))⁻¹ := by
  let e0 : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (0 : Fin (m + 1)) 1
  have h := integral_inner_mul_inner_sphereMeasure (m := m) e0 e0
  rw [show ⟪e0, e0⟫_ℝ = 1 by simp [e0], mul_one] at h
  rw [← h]; congr 1; funext ω; simp [e0, EuclideanSpace.inner_single_right, sq]

private theorem hasDerivAt_rpow_cosh_sub_sinh (D r : ℝ) {x : ℝ} (hx : |x| ≤ 1) :
    HasDerivAt (fun t ↦ (Real.cosh t - Real.sinh t * x) ^ (-D))
      (-D * (Real.cosh r - Real.sinh r * x) ^ (-D - 1) * (Real.sinh r - Real.cosh r * x)) r := by
  have hd : HasDerivAt (fun t ↦ Real.cosh t - Real.sinh t * x) (Real.sinh r - Real.cosh r * x) r :=
    (Real.hasDerivAt_cosh r).sub ((Real.hasDerivAt_sinh r).mul_const x)
  convert hd.rpow_const (p := -D) (Or.inl (cosh_sub_sinh_mul_pos hx).ne') using 1; ring

private theorem hasDerivAt_first_deriv_integrand (D r : ℝ) {x : ℝ} (hx : |x| ≤ 1) :
    let g := Real.cosh r - Real.sinh r * x
    let g' := Real.sinh r - Real.cosh r * x
    HasDerivAt
      (fun t ↦ -D * (Real.cosh t - Real.sinh t * x) ^ (-D - 1) * (Real.sinh t - Real.cosh t * x))
      (D * (D + 1) * g ^ (-D - 2) * g' ^ 2 - D * g ^ (-D - 1) * g) r := by
  intro g g'
  have hd_g : HasDerivAt (fun t ↦ Real.cosh t - Real.sinh t * x) g' r :=
    (Real.hasDerivAt_cosh r).sub ((Real.hasDerivAt_sinh r).mul_const x)
  have hd_g' : HasDerivAt (fun t ↦ Real.sinh t - Real.cosh t * x) g r :=
    (Real.hasDerivAt_sinh r).sub ((Real.hasDerivAt_cosh r).mul_const x)
  have hd_pow : HasDerivAt (fun t ↦ (Real.cosh t - Real.sinh t * x) ^ (-D - 1))
      ((-D - 1) * g ^ (-D - 1 - 1) * g') r := by
    convert hd_g.rpow_const (p := -D - 1) (Or.inl (cosh_sub_sinh_mul_pos hx).ne') using 1; ring
  convert (hd_pow.const_mul (-D)).mul hd_g' using 1
  rw [show -D - 1 - 1 = -D - 2 by ring]; ring

/-- **Exponent rigidity for constant-mass conformal densities**: if `M` is a `D`-conformal
density on `HypSpace m` (`1 ≤ m`) whose total mass is a positive constant everywhere on
`HypSpace m`, then `D = 0 ∨ D = (m : ℝ)`. -/
theorem eq_zero_or_eq_dim_of_totalMass_const (hm : 1 ≤ m) (D : ℝ) (M : ConformalDensity m D)
    (hpos : 0 < M.totalMass (hypOrigin m))
    (hconst : ∀ z : HypSpace m, M.totalMass z = M.totalMass (hypOrigin m)) :
    D = 0 ∨ D = (m : ℝ) := by
  set C : ℝ := M.totalMass (hypOrigin m)
  set μ₀ : Measure (HypSphere m) := M.measure (hypOrigin m)
  set σ : Measure (HypSphere m) := sphereMeasure m
  let x : HypSphere m → ℝ := fun ω ↦ (ω : EuclideanSpace ℝ (Fin (m + 1))) 0
  have hx_cont : Continuous x :=
    (EuclideanSpace.proj (0 : Fin (m + 1))).continuous.comp continuous_subtype_val
  have hx_le : ∀ ω, |x ω| ≤ 1 := abs_coord_zero_le_one
  let F : ℝ → HypSphere m → ℝ := fun r ω ↦ (Real.cosh r - Real.sinh r * x ω) ^ (-D)
  let F₁ : ℝ → HypSphere m → ℝ := fun r ω ↦
    -D * (Real.cosh r - Real.sinh r * x ω) ^ (-D - 1) * (Real.sinh r - Real.cosh r * x ω)
  let F₂ : ℝ → HypSphere m → ℝ := fun r ω ↦
    D * (D + 1) * (Real.cosh r - Real.sinh r * x ω) ^ (-D - 2) *
      (Real.sinh r - Real.cosh r * x ω) ^ 2 -
      D * (Real.cosh r - Real.sinh r * x ω) ^ (-D - 1) * (Real.cosh r - Real.sinh r * x ω)
  have hI_const : ∀ r : ℝ, ∫ ω, F r ω ∂σ = 1 := by
    intro r
    have hrad : Continuous (fun p : HypSphere m × HypSphere m ↦
        poissonKernel (hypOrigin m) (radialRay r p.1) p.2 ^ D) :=
      (continuous_poissonKernel_radialRay_prod r).rpow_const fun p ↦
        Or.inl (poissonKernel_pos _ _ _).ne'
    have hlhs : ∫ ω, (∫ θ, poissonKernel (hypOrigin m) (radialRay r ω) θ ^ D ∂μ₀) ∂σ = C := by
      have hinner : ∀ ω, ∫ θ, poissonKernel (hypOrigin m) (radialRay r ω) θ ^ D ∂μ₀ = C :=
        fun ω ↦ by rw [← M.totalMass_eq_integral (hypOrigin m) (radialRay r ω), hconst]
      simp_rw [hinner, integral_const, smul_eq_mul, measureReal_def, σ, measure_univ,
        ENNReal.toReal_one, one_mul]
    rw [integral_integral_swap (hrad.integrable_of_hasCompactSupport (.of_compactSpace _))] at hlhs
    have heq_rad : ∀ θ, ∫ ω, poissonKernel (hypOrigin m) (radialRay r ω) θ ^ D ∂σ =
        ∫ ω, F r ω ∂σ := fun θ ↦ integral_radial_poissonKernel_rpow_eq D r θ
    simp_rw [heq_rad] at hlhs
    rw [integral_const, smul_eq_mul, measureReal_def, ← M.totalMass_def] at hlhs
    exact mul_left_cancel₀ hpos.ne' (hlhs.trans (mul_one C).symm)
  have hpow_cont : ∀ (p r : ℝ), Continuous (fun ω ↦ (Real.cosh r - Real.sinh r * x ω) ^ p) :=
    fun p r ↦ (continuous_const.sub (continuous_const.mul hx_cont)).rpow_const
      fun ω ↦ Or.inl (cosh_sub_sinh_mul_pos (hx_le ω)).ne'
  have hlin_cont : ∀ r, Continuous (fun ω ↦ Real.sinh r - Real.cosh r * x ω) :=
    fun r ↦ continuous_const.sub (continuous_const.mul hx_cont)
  have hderiv1 : ∀ r ∈ ball (0 : ℝ) 1,
      HasDerivAt (fun t ↦ ∫ ω, F t ω ∂σ) (∫ ω, F₁ r ω ∂σ) r := by
    intro r hr
    set B₁ : ℝ := |D| * Real.exp (|-D - 1| * 1) * (Real.sinh 1 + Real.cosh 1)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := σ) (F := F) (F' := F₁)
      (bound := fun _ ↦ B₁) (isOpen_ball.mem_nhds hr)
      (Eventually.of_forall fun t ↦ (hpow_cont (-D) t).aestronglyMeasurable)
      ((hpow_cont (-D) r).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((continuous_const.mul (hpow_cont (-D - 1) r)).mul (hlin_cont r)).aestronglyMeasurable ?_
      (integrable_const B₁)
      (ae_of_all _ fun ω t _ ↦ hasDerivAt_rpow_cosh_sub_sinh D t (hx_le ω))).2
    refine ae_of_all _ fun ω t ht ↦ ?_
    have ht1 : |t| ≤ 1 := by simpa [Real.dist_eq] using (mem_ball.mp ht).le
    have hpow := (rpow_cosh_sub_sinh_le (hx_le ω) (-D - 1) (r := t)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht1 (abs_nonneg _)))
    rw [Real.norm_eq_abs]
    change |-D * (Real.cosh t - Real.sinh t * x ω) ^ (-D - 1) *
      (Real.sinh t - Real.cosh t * x ω)| ≤ B₁
    rw [abs_mul, abs_mul, abs_neg,
      abs_of_pos (Real.rpow_pos_of_pos (cosh_sub_sinh_mul_pos (hx_le ω)) _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (abs_nonneg D))
      (abs_sinh_sub_cosh_mul_le ht1 (hx_le ω)) (abs_nonneg _) (by positivity)
  have hI1_zero : ∀ r ∈ ball (0 : ℝ) 1, ∫ ω, F₁ r ω ∂σ = 0 := fun r hr ↦ by
    have hc : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 r := hasDerivAt_const r 1
    rw [← (funext hI_const : (fun t ↦ ∫ ω, F t ω ∂σ) = fun _ ↦ (1 : ℝ))] at hc
    exact (hderiv1 r hr).unique hc
  have hderiv2 : HasDerivAt (fun t ↦ ∫ ω, F₁ t ω ∂σ) (∫ ω, F₂ 0 ω ∂σ) 0 := by
    set S : ℝ := Real.sinh 1 + Real.cosh 1
    set B₂ : ℝ := |D * (D + 1)| * Real.exp (|-D - 2| * 1) * S ^ 2 +
      |D| * Real.exp (|-D - 1| * 1) * Real.exp 1
    have hF₂_cont : Continuous (F₂ 0) :=
      ((continuous_const.mul (hpow_cont (-D - 2) 0)).mul ((hlin_cont 0).pow 2)).sub
        ((continuous_const.mul (hpow_cont (-D - 1) 0)).mul
          (continuous_const.sub (continuous_const.mul hx_cont)))
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := σ) (F := F₁) (F' := F₂)
      (bound := fun _ ↦ B₂) (ball_mem_nhds 0 zero_lt_one)
      (Eventually.of_forall fun t ↦
        ((continuous_const.mul (hpow_cont (-D - 1) t)).mul (hlin_cont t)).aestronglyMeasurable)
      (((continuous_const.mul (hpow_cont (-D - 1) 0)).mul (hlin_cont 0))
        |>.integrable_of_hasCompactSupport (.of_compactSpace _))
      hF₂_cont.aestronglyMeasurable ?_ (integrable_const B₂)
      (ae_of_all _ fun ω t _ ↦ hasDerivAt_first_deriv_integrand D t (hx_le ω))).2
    refine ae_of_all _ fun ω t ht ↦ ?_
    have ht1 : |t| ≤ 1 := by simpa [Real.dist_eq] using (mem_ball.mp ht).le
    have hpow2 := (rpow_cosh_sub_sinh_le (hx_le ω) (-D - 2) (r := t)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht1 (abs_nonneg _)))
    have hpow1 := (rpow_cosh_sub_sinh_le (hx_le ω) (-D - 1) (r := t)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht1 (abs_nonneg _)))
    have hg : Real.cosh t - Real.sinh t * x ω ≤ Real.exp 1 :=
      (cosh_sub_sinh_mul_le_exp_abs (hx_le ω)).trans (Real.exp_le_exp.mpr ht1)
    have hg'2 : (Real.sinh t - Real.cosh t * x ω) ^ 2 ≤ S ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_sinh_sub_cosh_mul_le ht1 (hx_le ω)) 2
    rw [Real.norm_eq_abs]
    change |D * (D + 1) * (Real.cosh t - Real.sinh t * x ω) ^ (-D - 2) *
        (Real.sinh t - Real.cosh t * x ω) ^ 2 -
      D * (Real.cosh t - Real.sinh t * x ω) ^ (-D - 1) *
        (Real.cosh t - Real.sinh t * x ω)| ≤ B₂
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.sinh t - Real.cosh t * x ω)), abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos (cosh_sub_sinh_mul_pos (hx_le ω)) _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpow2 (abs_nonneg _)) hg'2 (sq_nonneg _)
        (by positivity)
    · rw [abs_mul, abs_of_pos (cosh_sub_sinh_mul_pos (hx_le ω)), abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos (cosh_sub_sinh_mul_pos (hx_le ω)) _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpow1 (abs_nonneg D)) hg
        (cosh_sub_sinh_mul_pos (hx_le ω)).le (by positivity)
  have hI2_zero : ∫ ω, F₂ 0 ω ∂σ = 0 :=
    hderiv2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.mono (ball_mem_nhds (0 : ℝ) zero_lt_one) hI1_zero))
  have hF₂_zero : F₂ 0 = fun ω ↦ D * (D + 1) * x ω ^ 2 - D := by
    funext ω; simp [F₂]
  rw [hF₂_zero] at hI2_zero
  have hint_sq : Integrable (fun ω ↦ x ω ^ 2) σ :=
    (hx_cont.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_sub (hint_sq.const_mul _) (integrable_const D), integral_const_mul,
    integral_coord_zero_sq_sphereMeasure, integral_const] at hI2_zero
  simp only [σ, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hI2_zero
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by exact_mod_cast Nat.succ_pos m
  have hquad : D * (D - (m : ℝ)) = 0 := by
    have hmul := congrArg (· * ((m : ℝ) + 1)) hI2_zero
    simp only [zero_mul] at hmul
    rwa [show (D * (D + 1) * ((m : ℝ) + 1)⁻¹ - D) * ((m : ℝ) + 1) = D * (D - (m : ℝ)) by
      field_simp [hm1.ne']; ring] at hmul
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases mul_eq_zero.mp hquad with hD0 | hDm
  · exact Or.inl hD0
  · exact Or.inr (by linarith [sub_eq_zero.mp hDm, hm_pos])

end ExponentRigidity

/-! ### Part 2: Radial Approximate Identity and Uniqueness at Exponent `m` -/

section RadialApproximateIdentity

variable {m : ℕ}

private theorem poissonKernel_hypOrigin_radialRay_comm (r : ℝ) (ω θ : HypSphere m) :
    poissonKernel (hypOrigin m) (radialRay r ω) θ =
      poissonKernel (hypOrigin m) (radialRay r θ) ω := by
  rw [poissonKernel_hypOrigin_radialRay, poissonKernel_hypOrigin_radialRay, real_inner_comm]

private theorem exp_neg_mul_busemann_radialRay (r : ℝ) (θ ω : HypSphere m) :
    Real.exp (-((m : ℝ) * busemann (radialRay r θ) ω)) =
      poissonKernel (hypOrigin m) (radialRay r θ) ω ^ (m : ℝ) := by
  rw [poissonKernel_def, busemann_hypOrigin, zero_sub, ← Real.exp_mul]; congr 1; ring

private theorem poissonKernel_radialRay_le_of_dist_ge {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    {θ ω : HypSphere m} (hdist : δ ≤ dist ω θ) :
    poissonKernel (hypOrigin m) (radialRay r θ) ω ≤ 2 / (δ ^ 2 * Real.sinh r) := by
  have hnorm_sq : δ ^ 2 ≤ ‖(ω : EuclideanSpace ℝ (Fin (m + 1))) -
      (θ : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 := by
    rw [← dist_eq_norm, ← Subtype.dist_eq]; exact pow_le_pow_left₀ hδ.le hdist 2
  have hexpand : ‖(ω : EuclideanSpace ℝ (Fin (m + 1))) -
      (θ : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 =
      2 * (1 - ⟪(θ : EuclideanSpace ℝ (Fin (m + 1))),
        (ω : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ) := by
    rw [norm_sub_sq_real, hypSphere_norm, hypSphere_norm, real_inner_comm]; ring
  have hsinh : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  have hden : Real.sinh r * (δ ^ 2 / 2) ≤ Real.cosh r - Real.sinh r *
      ⟪(θ : EuclideanSpace ℝ (Fin (m + 1))), (ω : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ := by
    have hmul : Real.sinh r * (δ ^ 2 / 2) ≤ Real.sinh r *
        (1 - ⟪(θ : EuclideanSpace ℝ (Fin (m + 1))), (ω : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) hsinh.le
    have hcs : Real.cosh r - Real.sinh r = Real.exp (-r) := by rw [Real.cosh_eq, Real.sinh_eq]; ring
    linarith [Real.exp_pos (-r)]
  rw [poissonKernel_hypOrigin_radialRay]
  calc (Real.cosh r - Real.sinh r *
        ⟪(θ : EuclideanSpace ℝ (Fin (m + 1))), (ω : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ)⁻¹
      ≤ (Real.sinh r * (δ ^ 2 / 2))⁻¹ := inv_anti₀ (by positivity) hden
    _ = 2 / (δ ^ 2 * Real.sinh r) := by field_simp [hsinh.ne', hδ.ne']

private theorem tendsto_integral_visualMeasure_radialRay (hm : 1 ≤ m)
    {f : HypSphere m → ℝ} (hf : Continuous f) (θ : HypSphere m) :
    Tendsto (fun r : ℝ ↦ ∫ ω, f ω ∂(visualMeasure (radialRay r θ))) atTop (𝓝 (f θ)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hM_nn : 0 ≤ M := (norm_nonneg (f θ)).trans (hM θ (mem_univ θ))
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) (ε / 2) (half_pos hε)
  set K : ℝ := 2 * M + 1; have hK : 0 < K := by positivity
  have htarget_pos : 0 < ε / (2 * K) := by positivity
  set L : ℝ := 2 / (δ ^ 2 * (ε / (2 * K)) ^ ((m : ℝ)⁻¹)) + 1
  refine ⟨Real.arsinh L, fun r hr ↦ ?_⟩
  have hsinh_ge : L ≤ Real.sinh r := by rw [← Real.sinh_arsinh L]; exact Real.sinh_le_sinh.mpr hr
  have hr_pos : 0 < r := (Real.arsinh_pos_iff.mpr (by positivity : 0 < L)).trans_le hr
  have _hsinh_pos : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr_pos
  set ν : Measure (HypSphere m) := visualMeasure (radialRay r θ)
  have hdiff : ∫ ω, f ω ∂ν - f θ = ∫ ω, (f ω - f θ) ∂ν := by
    rw [integral_sub (hf.integrable_of_hasCompactSupport (.of_compactSpace _)) (integrable_const _),
      integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  rw [Real.dist_eq, hdiff]
  have hsub_int : Integrable (fun ω ↦ |f ω - f θ|) ν :=
    ((hf.sub continuous_const).abs).integrable_of_hasCompactSupport (.of_compactSpace _)
  set S : Set (HypSphere m) := ball θ δ; have hS_meas : MeasurableSet S := isOpen_ball.measurableSet
  have hnear : ∫ ω in S, |f ω - f θ| ∂ν ≤ ε / 2 :=
    calc ∫ ω in S, |f ω - f θ| ∂ν
        ≤ ∫ _ in S, (ε / 2) ∂ν := integral_mono_ae hsub_int.restrict (integrable_const _)
          (ae_restrict_of_forall_mem hS_meas fun ω hω ↦ by
            simpa [Real.dist_eq] using (hδ_uc (mem_ball.mp hω)).le)
      _ = (ν S).toReal * (ε / 2) := by simp [integral_const, smul_eq_mul, measureReal_def]
      _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right
          ((ENNReal.toReal_mono ENNReal.one_ne_top ((measure_mono (subset_univ S)).trans
            (by simp [ν]))).trans (by simp)) (by positivity)
      _ = ε / 2 := one_mul _
  have hfar_meas : (ν Sᶜ).toReal ≤ (2 / (δ ^ 2 * Real.sinh r)) ^ m := by
    have hchar : ∫ _ in Sᶜ, (1 : ℝ) ∂ν = (ν Sᶜ).toReal := by simp [integral_const, measureReal_def]
    rw [← hchar, ← integral_indicator hS_meas.compl, integral_visualMeasure]
    simp_rw [smul_eq_mul, exp_neg_mul_busemann_radialRay, Real.rpow_natCast]
    have heq : (fun ω ↦ poissonKernel (hypOrigin m) (radialRay r θ) ω ^ m *
        Sᶜ.indicator (fun _ ↦ (1 : ℝ)) ω) =
        Sᶜ.indicator (fun ω ↦ poissonKernel (hypOrigin m) (radialRay r θ) ω ^ m) := by
      funext ω; by_cases hω : ω ∈ Sᶜ <;> simp [hω]
    have hint_ind : Integrable (fun ω ↦ poissonKernel (hypOrigin m) (radialRay r θ) ω ^ m *
        Sᶜ.indicator (fun _ ↦ (1 : ℝ)) ω) (sphereMeasure m) := by
      rw [heq]; exact (((continuous_poissonKernel_snd (hypOrigin m) (radialRay r θ)).pow m)
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)).indicator hS_meas.compl
    calc ∫ ω, poissonKernel (hypOrigin m) (radialRay r θ) ω ^ m *
            Sᶜ.indicator (fun _ ↦ (1 : ℝ)) ω ∂(sphereMeasure m)
        ≤ ∫ _, (2 / (δ ^ 2 * Real.sinh r)) ^ m ∂(sphereMeasure m) :=
          integral_mono hint_ind (integrable_const _) fun ω ↦ by
            by_cases hω : ω ∈ Sᶜ
            · rw [indicator_of_mem hω, mul_one]
              exact pow_le_pow_left₀ (poissonKernel_pos _ _ _).le
                (poissonKernel_radialRay_le_of_dist_ge hr_pos hδ
                  (not_lt.mp (show ¬ dist ω θ < δ from hω))) m
            · rw [indicator_of_notMem hω, mul_zero]; positivity
      _ = (2 / (δ ^ 2 * Real.sinh r)) ^ m := by simp [integral_const, measureReal_def]
  have hpow_lt : (2 / (δ ^ 2 * Real.sinh r)) ^ m < ε / (2 * K) := by
    have hbase_lt : 2 / (δ ^ 2 * Real.sinh r) < (ε / (2 * K)) ^ ((m : ℝ)⁻¹) := by
      have _hpos1 : 0 < (ε / (2 * K)) ^ ((m : ℝ)⁻¹) := Real.rpow_pos_of_pos htarget_pos _
      have hL_lt : 2 / (δ ^ 2 * (ε / (2 * K)) ^ ((m : ℝ)⁻¹)) < Real.sinh r := by linarith
      rw [div_lt_iff₀ (by positivity)] at hL_lt ⊢; nlinarith
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    rw [← Real.rpow_natCast]
    calc (2 / (δ ^ 2 * Real.sinh r)) ^ (m : ℝ)
        < ((ε / (2 * K)) ^ ((m : ℝ)⁻¹)) ^ (m : ℝ) :=
          Real.rpow_lt_rpow (by positivity) hbase_lt hm_pos
      _ = ε / (2 * K) := by
          rw [← Real.rpow_mul htarget_pos.le, inv_mul_cancel₀ hm_pos.ne', Real.rpow_one]
  have hfar : ∫ ω in Sᶜ, |f ω - f θ| ∂ν < ε / 2 :=
    calc ∫ ω in Sᶜ, |f ω - f θ| ∂ν
        ≤ ∫ _ in Sᶜ, K ∂ν := integral_mono_ae hsub_int.restrict (integrable_const K)
          (ae_restrict_of_forall_mem hS_meas.compl fun ω _ ↦ by
            have h1 := hM ω (mem_univ ω); have h2 := hM θ (mem_univ θ)
            rw [Real.norm_eq_abs] at h1 h2
            calc |f ω - f θ| ≤ |f ω| + |f θ| := abs_sub _ _
              _ ≤ K := by simp [K]; linarith)
      _ = (ν Sᶜ).toReal * K := by simp [integral_const, smul_eq_mul, measureReal_def]
      _ ≤ (2 / (δ ^ 2 * Real.sinh r)) ^ m * K := mul_le_mul_of_nonneg_right hfar_meas hK.le
      _ < (ε / (2 * K)) * K := mul_lt_mul_of_pos_right hpow_lt hK
      _ = ε / 2 := by field_simp [hK.ne']
  calc |∫ ω, (f ω - f θ) ∂ν|
      ≤ ∫ ω, |f ω - f θ| ∂ν := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω ↦ f ω - f θ)
    _ = ∫ ω in S, |f ω - f θ| ∂ν + ∫ ω in Sᶜ, |f ω - f θ| ∂ν :=
        (integral_add_compl hS_meas hsub_int).symm
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hnear hfar
    _ = ε := add_halves ε

/-- **Uniqueness of constant-mass `m`-conformal densities**: if `1 ≤ m` and `M` is an
`m`-conformal density on `HypSpace m` with constant total mass `C` everywhere on `HypSpace m`,
then `M = ConformalDensity.smul (Real.toNNReal C) (ConformalDensity.areaDensity m)`. -/
theorem eq_smul_areaDensity_of_totalMass_const_dim (hm : 1 ≤ m) (M : ConformalDensity m (m : ℝ))
    {C : ℝ} (hconst : ∀ z : HypSpace m, M.totalMass z = C) :
    M = ConformalDensity.smul (Real.toNNReal C) (ConformalDensity.areaDensity m) := by
  have hC_nn : 0 ≤ C := by rw [← hconst (hypOrigin m)]; exact M.totalMass_nonneg (hypOrigin m)
  set μ₀ : Measure (HypSphere m) := M.measure (hypOrigin m)
  set σ : Measure (HypSphere m) := sphereMeasure m
  have hfin_smul : IsFiniteMeasure ((Real.toNNReal C : ℝ≥0∞) • σ) := by
    rw [← ENNReal.smul_def]; infer_instance
  have hμ₀_eq : μ₀ = (Real.toNNReal C : ℝ≥0∞) • σ := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure; intro f
    have hf_cont : Continuous f := f.continuous
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf_cont.continuousOn
    have hJ : ∀ r : ℝ,
        C * ∫ ω, f ω ∂σ = ∫ θ, (∫ ω, f ω ∂(visualMeasure (radialRay r θ))) ∂μ₀ := by
      intro r
      have hrad_cont : Continuous (fun p : HypSphere m × HypSphere m ↦
          f p.1 * poissonKernel (hypOrigin m) (radialRay r p.1) p.2 ^ (m : ℝ)) :=
        (hf_cont.comp continuous_fst).mul ((continuous_poissonKernel_radialRay_prod r).rpow_const
          fun p ↦ Or.inl (poissonKernel_pos _ _ _).ne')
      have hlhs : ∫ ω, (∫ θ, f ω *
          poissonKernel (hypOrigin m) (radialRay r ω) θ ^ (m : ℝ) ∂μ₀) ∂σ =
          C * ∫ ω, f ω ∂σ := by
        have hinner : ∀ ω, ∫ θ, f ω *
            poissonKernel (hypOrigin m) (radialRay r ω) θ ^ (m : ℝ) ∂μ₀ = f ω * C := fun ω ↦ by
          rw [integral_const_mul, ← M.totalMass_eq_integral (hypOrigin m) (radialRay r ω), hconst]
        simp_rw [hinner, integral_mul_const, mul_comm _ C]
      rw [← hlhs, integral_integral_swap (hrad_cont.integrable_of_hasCompactSupport
        (.of_compactSpace _))]
      congr 1; funext θ; rw [integral_visualMeasure]; congr 1; funext ω
      rw [smul_eq_mul, exp_neg_mul_busemann_radialRay, poissonKernel_hypOrigin_radialRay_comm,
        mul_comm]
    let G : ℝ → HypSphere m → ℝ := fun r θ ↦ ∫ ω, f ω ∂(visualMeasure (radialRay r θ))
    have hG_cont : ∀ r : ℝ, Continuous (G r) := fun r ↦ by
      have hrad : Continuous (fun p : HypSphere m × HypSphere m ↦
          poissonKernel (hypOrigin m) (radialRay r p.1) p.2 ^ (m : ℝ) * f p.2) :=
        ((continuous_poissonKernel_radialRay_prod r).rpow_const fun p ↦
          Or.inl (poissonKernel_pos _ _ _).ne').mul (hf_cont.comp continuous_snd)
      have hG_eq : G r = fun θ ↦
          ∫ ω, poissonKernel (hypOrigin m) (radialRay r θ) ω ^ (m : ℝ) * f ω ∂σ := by
        funext θ; simp only [G, σ, integral_visualMeasure, smul_eq_mul,
          exp_neg_mul_busemann_radialRay]
      rw [hG_eq, continuous_iff_continuousAt]; intro θ₀
      obtain ⟨K₀, hK₀⟩ := isCompact_univ.exists_bound_of_continuousOn hrad.continuousOn
      exact MeasureTheory.continuousAt_of_dominated (bound := fun _ ↦ K₀)
        (Eventually.of_forall fun θ ↦
          (hrad.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun θ ↦ ae_of_all _ fun ω ↦ hK₀ (θ, ω) (mem_univ _))
        (integrable_const K₀)
        (ae_of_all _ fun ω ↦ (hrad.comp (continuous_id.prodMk continuous_const)).continuousAt)
    have hG_bound : ∀ r θ, ‖G r θ‖ ≤ B := fun r θ ↦
      calc ‖∫ ω, f ω ∂(visualMeasure (radialRay r θ))‖
          ≤ ∫ ω, ‖f ω‖ ∂(visualMeasure (radialRay r θ)) := norm_integral_le_integral_norm _
        _ ≤ ∫ _, B ∂(visualMeasure (radialRay r θ)) :=
            integral_mono (hf_cont.norm.integrable_of_hasCompactSupport (.of_compactSpace _))
              (integrable_const B) (fun ω ↦ hB ω (mem_univ ω))
        _ = B := by simp [integral_const, measureReal_def]
    have hlim : Tendsto (fun r : ℝ ↦ ∫ θ, G r θ ∂μ₀) atTop (𝓝 (∫ θ, f θ ∂μ₀)) :=
      tendsto_integral_filter_of_norm_le_const
        (Eventually.of_forall fun r ↦ (hG_cont r).aestronglyMeasurable)
        ⟨B, Eventually.of_forall fun r ↦ ae_of_all _ fun θ ↦ hG_bound r θ⟩
        (ae_of_all _ fun θ ↦ tendsto_integral_visualMeasure_radialRay hm hf_cont θ)
    have heq_int : ∫ θ, f θ ∂μ₀ = C * ∫ ω, f ω ∂σ :=
      tendsto_nhds_unique (hlim.congr fun r ↦ (hJ r).symm) tendsto_const_nhds
    rw [heq_int, integral_smul_measure, ENNReal.coe_toReal, Real.coe_toNNReal C hC_nn, smul_eq_mul]
  ext z : 2
  have harea := (ConformalDensity.areaDensity m).conformal_law (hypOrigin m) z
  simp only [ConformalDensity.areaDensity_measure, visualMeasure_hypOrigin] at harea
  rw [M.conformal_law (hypOrigin m) z, show M.measure (hypOrigin m) = μ₀ from rfl, hμ₀_eq,
    withDensity_smul_measure, ConformalDensity.smul_measure, ConformalDensity.areaDensity_measure,
    harea]

/-- Pointwise measure evaluation of `eq_smul_areaDensity_of_totalMass_const_dim`: for `1 ≤ m`,
any `m`-conformal density `M` with constant total mass `C` satisfies
`M.measure z = ENNReal.ofReal C • visualMeasure z` for all `z : HypSpace m`. -/
theorem measure_eq_smul_visualMeasure_of_totalMass_const_dim (hm : 1 ≤ m)
    (M : ConformalDensity m (m : ℝ)) {C : ℝ} (hconst : ∀ z : HypSpace m, M.totalMass z = C)
    (z : HypSpace m) :
    M.measure z = ENNReal.ofReal C • visualMeasure z := by
  have hz := congrArg (fun N : ConformalDensity m (m : ℝ) ↦ N.measure z)
    (eq_smul_areaDensity_of_totalMass_const_dim hm M hconst)
  simpa [ConformalDensity.smul_measure, ConformalDensity.areaDensity_measure,
    ENNReal.ofReal] using hz

end RadialApproximateIdentity

/-! ### Part 3: Non-Elementary Invariant Measure Exclusion and Conformal Density Uniqueness -/

section ConformalUniquenessProp

variable {m : ℕ}

/-- A subgroup `Γ ≤ LorentzGroup m` has no invariant finite boundary measure if every
`Γ`-invariant finite Borel measure on `HypSphere m` is zero. -/
def HasNoInvariantFiniteMeasure (Γ : Subgroup (LorentzGroup m)) : Prop :=
  ∀ μ : Measure (HypSphere m), IsFiniteMeasure μ →
    (∀ g ∈ Γ, Measure.map (fun θ : HypSphere m ↦ g • θ) μ = μ) → μ = 0

theorem hasNoInvariantFiniteMeasure_def (Γ : Subgroup (LorentzGroup m)) :
    HasNoInvariantFiniteMeasure Γ ↔
      ∀ μ : Measure (HypSphere m), IsFiniteMeasure μ →
        (∀ g ∈ Γ, Measure.map (fun θ : HypSphere m ↦ g • θ) μ = μ) → μ = 0 :=
  Iff.rfl

/-- **Conformal Density Uniqueness (Culler–Shalen, J. Amer. Math. Soc. 5 (1992), Prop. 3.9)**:
if `1 ≤ m`, `Γ ≤ LorentzGroup m` admits no nonzero invariant finite boundary measure, and `M` is
a `Γ`-invariant `D`-conformal density with positive constant total mass, then `D = (m : ℝ)` and
`M.measure z = ENNReal.ofReal (M.totalMass (hypOrigin m)) • visualMeasure z` for all
`z : HypSpace m`. -/
theorem prop_conformalDensity_eq_smul_areaDensity (hm : 1 ≤ m) (D : ℝ)
    (Γ : Subgroup (LorentzGroup m)) (hΓ : HasNoInvariantFiniteMeasure Γ)
    (M : ConformalDensity m D) (hinv : M.IsInvariant Γ)
    (hpos : 0 < M.totalMass (hypOrigin m))
    (hconst : ∀ z : HypSpace m, M.totalMass z = M.totalMass (hypOrigin m)) :
    D = (m : ℝ) ∧
      ∀ z : HypSpace m, M.measure z =
        ENNReal.ofReal (M.totalMass (hypOrigin m)) • visualMeasure z := by
  have hD : D = (m : ℝ) := by
    rcases eq_zero_or_eq_dim_of_totalMass_const hm D M hpos hconst with rfl | hDm
    · exfalso
      rw [ConformalDensity.isInvariant_def] at hinv
      have hzero : M.measure (hypOrigin m) = 0 := by
        refine hΓ (M.measure (hypOrigin m)) inferInstance fun g hg ↦ ?_
        rw [hinv g hg (hypOrigin m), M.conformal_law (hypOrigin m) (g • hypOrigin m)]
        simp
      rw [M.totalMass_def, hzero] at hpos
      simp at hpos
    · exact hDm
  subst hD
  exact ⟨rfl, measure_eq_smul_visualMeasure_of_totalMass_const_dim hm M hconst⟩

/-- Bundled-density form of conformal density uniqueness
(`prop_conformalDensity_eq_smul_areaDensity`). -/
theorem eq_dim_and_smul_areaDensity_of_totalMass_const (hm : 1 ≤ m) (D : ℝ)
    (Γ : Subgroup (LorentzGroup m)) (hΓ : HasNoInvariantFiniteMeasure Γ)
    (M : ConformalDensity m D) (hinv : M.IsInvariant Γ)
    (hpos : 0 < M.totalMass (hypOrigin m))
    (hconst : ∀ z : HypSpace m, M.totalMass z = M.totalMass (hypOrigin m)) :
    ∃ hD : D = (m : ℝ),
      hD ▸ M = ConformalDensity.smul (Real.toNNReal (M.totalMass (hypOrigin m)))
        (ConformalDensity.areaDensity m) := by
  obtain ⟨hD, _⟩ := prop_conformalDensity_eq_smul_areaDensity hm D Γ hΓ M hinv hpos hconst
  refine ⟨hD, ?_⟩
  subst hD
  exact eq_smul_areaDensity_of_totalMass_const_dim hm M hconst

private theorem measure_compl_pair_eq_zero_of_tendsto {g : LorentzGroup m}
    {μ : Measure (HypSphere m)} [IsFiniteMeasure μ]
    (hμ : Measure.map (fun θ : HypSphere m ↦ g • θ) μ = μ)
    {a r : HypSphere m} (hlim : ∀ θ : HypSphere m, θ ≠ r →
      Tendsto (fun n : ℕ ↦ g ^ n • θ) atTop (𝓝 a)) :
    μ ({a, r}ᶜ : Set (HypSphere m)) = 0 := by
  have hpow_inv : ∀ n : ℕ, Measure.map (fun θ : HypSphere m ↦ g ^ n • θ) μ = μ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hcomp : (fun θ : HypSphere m ↦ g ^ (n + 1) • θ) =
          (fun θ ↦ g • θ) ∘ (fun θ ↦ g ^ n • θ) := funext fun θ ↦ by simp [pow_succ', mul_smul]
      rw [hcomp, ← Measure.map_map (continuous_lorentzAction_sphere g).measurable
        (continuous_lorentzAction_sphere (g ^ n)).measurable, ih, hμ]
  let A : ℕ → ℕ → Set (HypSphere m) := fun k N ↦
    {θ | ((k : ℝ) + 1)⁻¹ ≤ dist θ a ∧ ((k : ℝ) + 1)⁻¹ ≤ dist θ r} ∩
      ⋂ s : ℕ, (fun θ : HypSphere m ↦ g ^ (N + s) • θ) ⁻¹' ball a ((k : ℝ) + 1)⁻¹
  have hA_meas : ∀ k N, MeasurableSet (A k N) := fun k N ↦
    ((isClosed_le continuous_const (continuous_id.dist continuous_const)).measurableSet.inter
      (isClosed_le continuous_const (continuous_id.dist continuous_const)).measurableSet).inter <|
    MeasurableSet.iInter fun s ↦ isOpen_ball.measurableSet.preimage
      (continuous_lorentzAction_sphere (g ^ (N + s))).measurable
  have hA_zero : ∀ k N, μ (A k N) = 0 := fun k N ↦ by
    let B : ℕ → Set (HypSphere m) := fun j ↦
      (fun θ : HypSphere m ↦ g ^ (j * (N + 1)) • θ) ⁻¹' A k N
    have hB_meas : ∀ j, MeasurableSet (B j) := fun j ↦
      (hA_meas k N).preimage (continuous_lorentzAction_sphere (g ^ (j * (N + 1)))).measurable
    have hB_eq : ∀ j, μ (B j) = μ (A k N) := fun j ↦ by
      rw [← Measure.map_apply (continuous_lorentzAction_sphere (g ^ (j * (N + 1)))).measurable
        (hA_meas k N), hpow_inv]
    have hlt_disj : ∀ {i j : ℕ}, i < j → Disjoint (B i) (B j) := fun {i j} hlt ↦ by
      rw [Set.disjoint_left]; intro θ hi hj
      set s₀ : ℕ := (j - i) * (N + 1) - N
      have hs₀ : N + s₀ = (j - i) * (N + 1) := Nat.add_sub_of_le <|
        le_trans (Nat.le_succ N)
          (by simpa using Nat.mul_le_mul_right (N + 1) (Nat.succ_le_of_lt (Nat.sub_pos_of_lt hlt)))
      have hmem : g ^ (N + s₀) • (g ^ (i * (N + 1)) • θ) ∈ ball a ((k : ℝ) + 1)⁻¹ :=
        Set.mem_iInter.mp hi.2 s₀
      have hpow_eq : g ^ (N + s₀) • (g ^ (i * (N + 1)) • θ) = g ^ (j * (N + 1)) • θ := by
        rw [hs₀, ← mul_smul, ← pow_add, ← add_mul, Nat.sub_add_cancel hlt.le]
      rw [hpow_eq] at hmem
      exact not_lt_of_ge hj.1.1 (mem_ball.mp hmem)
    have hB_disj : Pairwise fun i j ↦ Disjoint (B i) (B j) := fun i j hij ↦
      (lt_or_gt_of_ne hij).elim hlt_disj fun hgt ↦ (hlt_disj hgt).symm
    have hle_univ : ∀ n : ℕ, (n : ℝ≥0∞) * μ (A k N) ≤ μ Set.univ := fun n ↦
      calc (n : ℝ≥0∞) * μ (A k N)
          = ∑ j ∈ Finset.range n, μ (B j) := by simp [hB_eq]
        _ = μ (⋃ j ∈ Finset.range n, B j) :=
            (measure_biUnion_finset (fun i _ j _ hij ↦ hB_disj hij) (fun j _ ↦ hB_meas j)).symm
        _ ≤ μ Set.univ := measure_mono (subset_univ _)
    by_contra hne
    have hpos : 0 < (μ (A k N)).toReal := ENNReal.toReal_pos hne (measure_ne_top μ _)
    obtain ⟨n, hn⟩ := exists_nat_gt ((μ Set.univ).toReal / (μ (A k N)).toReal)
    have hle_r : (n : ℝ) * (μ (A k N)).toReal ≤ (μ Set.univ).toReal := by
      simpa [ENNReal.toReal_mul, ENNReal.toReal_natCast] using
        ENNReal.toReal_mono (measure_ne_top μ Set.univ) (hle_univ n)
    linarith [(div_lt_iff₀ hpos).mp hn]
  have hcover : ({a, r}ᶜ : Set (HypSphere m)) ⊆ ⋃ k : ℕ, ⋃ N : ℕ, A k N := fun θ hθ ↦ by
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hθ
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min (dist_pos.mpr hθ.1) (dist_pos.mpr hθ.2))
    have hlt' : ((k : ℝ) + 1)⁻¹ < min (dist θ a) (dist θ r) := by simpa [one_div] using hk
    have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp <|
      (hlim θ hθ.2).eventually (isOpen_ball.mem_nhds (mem_ball_self hk_pos))
    exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨N,
      ⟨⟨(hlt'.trans_le (min_le_left _ _)).le, (hlt'.trans_le (min_le_right _ _)).le⟩,
        mem_iInter.mpr fun s ↦ hN (N + s) (Nat.le_add_right N s)⟩⟩⟩
  exact measure_mono_null hcover
    (measure_iUnion_null fun k ↦ measure_iUnion_null fun N ↦ hA_zero k N)

/-- **North-south / parabolic contracting criterion for `HasNoInvariantFiniteMeasure`**:
if `Γ ≤ LorentzGroup m` contains two elements `g₁, g₂` with contracting dynamics
`g_i ^ n • θ → a_i` for `θ ≠ r_i`, and `{a₁, r₁} ∩ {a₂, r₂} = ∅`, then `Γ` admits no nonzero
invariant finite Borel measure on `HypSphere m`. -/
theorem hasNoInvariantFiniteMeasure_of_northSouth {Γ : Subgroup (LorentzGroup m)}
    {g₁ g₂ : LorentzGroup m} (hg₁ : g₁ ∈ Γ) (hg₂ : g₂ ∈ Γ) {a₁ r₁ a₂ r₂ : HypSphere m}
    (hlim₁ : ∀ θ : HypSphere m, θ ≠ r₁ → Tendsto (fun n : ℕ ↦ g₁ ^ n • θ) atTop (𝓝 a₁))
    (hlim₂ : ∀ θ : HypSphere m, θ ≠ r₂ → Tendsto (fun n : ℕ ↦ g₂ ^ n • θ) atTop (𝓝 a₂))
    (hdisj : Disjoint ({a₁, r₁} : Set (HypSphere m)) {a₂, r₂}) :
    HasNoInvariantFiniteMeasure Γ := by
  intro μ _ hinv
  have huniv : (Set.univ : Set (HypSphere m)) = {a₁, r₁}ᶜ ∪ {a₂, r₂}ᶜ := by
    rw [← compl_inter, hdisj.inter_eq, compl_empty]
  exact Measure.measure_univ_eq_zero.mp <| by
    rw [huniv]; exact measure_union_null
      (measure_compl_pair_eq_zero_of_tendsto (hinv g₁ hg₁) hlim₁)
      (measure_compl_pair_eq_zero_of_tendsto (hinv g₂ hg₂) hlim₂)

/-! #### Explicit `m = 1` Criterion for Discrete Torsion-Free & Free Subgroups of `PSL(2, ℝ)` -/

private def onePointToHypSphere1Fun : OnePoint ℝ → HypSphere 1
  | ∞ => ⟨WithLp.toLp 2 ![1, 0], by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
      nlinarith [norm_nonneg (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))]⟩
  | (t : ℝ) => ⟨WithLp.toLp 2 ![(t ^ 2 - 1) / (t ^ 2 + 1), 2 * t / (t ^ 2 + 1)], by
      rw [mem_sphere_zero_iff_norm]
      have hd : (0 : ℝ) < t ^ 2 + 1 := by positivity
      have hsq : ‖(WithLp.toLp 2 ![(t ^ 2 - 1) / (t ^ 2 + 1),
          2 * t / (t ^ 2 + 1)] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]; field_simp [hd.ne']; ring
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(t ^ 2 - 1) / (t ^ 2 + 1),
        2 * t / (t ^ 2 + 1)] : EuclideanSpace ℝ (Fin 2))]⟩

private theorem onePointToHypSphere1Fun_infty_zero :
    (onePointToHypSphere1Fun (∞ : OnePoint ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = 1 := rfl

private theorem onePointToHypSphere1Fun_infty_one :
    (onePointToHypSphere1Fun (∞ : OnePoint ℝ) : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl

private theorem onePointToHypSphere1Fun_coe_zero (t : ℝ) :
    (onePointToHypSphere1Fun (t : OnePoint ℝ) : EuclideanSpace ℝ (Fin 2)) 0 =
      (t ^ 2 - 1) / (t ^ 2 + 1) := rfl

private theorem onePointToHypSphere1Fun_coe_one (t : ℝ) :
    (onePointToHypSphere1Fun (t : OnePoint ℝ) : EuclideanSpace ℝ (Fin 2)) 1 =
      2 * t / (t ^ 2 + 1) := rfl

private def onePointEquivHypSphere1 : OnePoint ℝ ≃ HypSphere 1 where
  toFun := onePointToHypSphere1Fun
  invFun θ :=
    if (θ : EuclideanSpace ℝ (Fin 2)) 0 = 1 then (∞ : OnePoint ℝ)
    else (((θ : EuclideanSpace ℝ (Fin 2)) 1 / (1 - (θ : EuclideanSpace ℝ (Fin 2)) 0) : ℝ) :
      OnePoint ℝ)
  left_inv p := by
    dsimp only
    induction p using OnePoint.rec with
    | infty => simp only [onePointToHypSphere1Fun_infty_zero, ↓reduceIte]
    | coe t =>
      have hd : (0 : ℝ) < t ^ 2 + 1 := by positivity
      have hne : (t ^ 2 - 1) / (t ^ 2 + 1) ≠ 1 := by
        intro h; have := (div_eq_one_iff_eq hd.ne').mp h; linarith
      rw [onePointToHypSphere1Fun_coe_zero, onePointToHypSphere1Fun_coe_one, ite_eq_right_iff.mpr
        (fun h ↦ absurd h hne), OnePoint.coe_eq_coe]
      have hden : 1 - (t ^ 2 - 1) / (t ^ 2 + 1) ≠ 0 := sub_ne_zero.mpr hne.symm
      field_simp [hd.ne', hden]; ring
  right_inv θ := by
    dsimp only
    set x := (θ : EuclideanSpace ℝ (Fin 2)) 0
    set y := (θ : EuclideanSpace ℝ (Fin 2)) 1
    have hsq : x ^ 2 + y ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq (θ : EuclideanSpace ℝ (Fin 2))
      rw [hypSphere_norm, one_pow, Fin.sum_univ_two] at h
      simpa [Real.norm_eq_abs, sq_abs, x, y] using h.symm
    by_cases hx : x = 1
    · have hy : y = 0 := by nlinarith
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
      apply Subtype.ext; ext i; fin_cases i
      · exact onePointToHypSphere1Fun_infty_zero.trans hx.symm
      · exact onePointToHypSphere1Fun_infty_one.trans hy.symm
    · have h1mx : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
      set t := y / (1 - x)
      have hd : t ^ 2 + 1 = 2 / (1 - x) := by simp only [t]; field_simp [h1mx]; nlinarith
      apply Subtype.ext; ext i; fin_cases i
      · rw [show (⟨0, _⟩ : Fin 2) = 0 from rfl, onePointToHypSphere1Fun_coe_zero, hd]
        simp only [t]; field_simp [h1mx]; nlinarith
      · rw [show (⟨1, _⟩ : Fin 2) = 1 from rfl, onePointToHypSphere1Fun_coe_one, hd]
        simp only [t]; field_simp [h1mx]; ring

private def onePointToHypSphere1 : OnePoint ℝ ≃ₜ HypSphere 1 := by
  refine Continuous.homeoOfEquivCompactToT2 (f := onePointEquivHypSphere1) ?_
  rw [OnePoint.continuous_iff]
  refine ⟨?_, ?_⟩
  · rw [coclosedCompact_eq_cocompact, hasBasis_cocompact.tendsto_left_iff]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨closedBall (0 : ℝ) (Real.sqrt (4 / ε ^ 2 + 1)), isCompact_closedBall _ _, fun t ht ↦ ?_⟩
    apply hball; rw [mem_ball, Subtype.dist_eq, dist_eq_norm]
    have hgt : Real.sqrt (4 / ε ^ 2 + 1) < |t| := by simpa [mem_closedBall, Real.dist_eq] using ht
    have hsq_gt : 4 / ε ^ 2 + 1 < t ^ 2 := by
      have := pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity), sq_abs] at this
    have hd : 0 < t ^ 2 + 1 := by positivity
    have hnorm_sq : ‖(onePointEquivHypSphere1 t : EuclideanSpace ℝ (Fin 2)) -
        (onePointEquivHypSphere1 (∞ : OnePoint ℝ) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        4 / (t ^ 2 + 1) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [PiLp.sub_apply, Real.norm_eq_abs,
        sq_abs]
      change ((t ^ 2 - 1) / (t ^ 2 + 1) - 1) ^ 2 + (2 * t / (t ^ 2 + 1) - 0) ^ 2 = 4 / (t ^ 2 + 1)
      field_simp [hd.ne']; ring
    have hlt_sq : 4 / (t ^ 2 + 1) < ε ^ 2 := by
      rw [div_lt_iff₀ hd]
      have h2 := mul_lt_mul_of_pos_right (show 4 / ε ^ 2 < t ^ 2 + 1 by linarith) (pow_pos hε 2)
      rw [div_mul_cancel₀ _ (pow_pos hε 2).ne'] at h2; linarith
    have _hnn := norm_nonneg ((onePointEquivHypSphere1 t : EuclideanSpace ℝ (Fin 2)) -
      (onePointEquivHypSphere1 (∞ : OnePoint ℝ) : EuclideanSpace ℝ (Fin 2)))
    nlinarith [sq_nonneg (‖(onePointEquivHypSphere1 t : EuclideanSpace ℝ (Fin 2)) -
      (onePointEquivHypSphere1 (∞ : OnePoint ℝ) : EuclideanSpace ℝ (Fin 2))‖ - ε)]
  · refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun i ↦ ?_)) _
    fin_cases i
    · exact ((continuous_id.pow 2).sub continuous_const).div
        ((continuous_id.pow 2).add continuous_const) (fun t ↦ by positivity)
    · exact (continuous_const.mul continuous_id).div
        ((continuous_id.pow 2).add continuous_const) (fun t ↦ by positivity)

private theorem onePointToHypSphere1_apply (p : OnePoint ℝ) :
    onePointToHypSphere1 p = onePointToHypSphere1Fun p := rfl

private theorem onePointToHypSphere1_smul (g : PSL(2, ℝ)) (p : OnePoint ℝ) :
    onePointToHypSphere1 (g • p) = psl2RToLorentz1 g • onePointToHypSphere1 p := by
  induction g using QuotientGroup.induction_on with | H A =>
  rw [psl2RToLorentz1_mk, OnePoint.pslMk_smul]
  set a := A 0 0; set b := A 0 1; set c := A 1 0; set d := A 1 1
  have hdet : a * d - b * c = 1 := by
    have h := A.det_coe; rw [Matrix.det_fin_two] at h; exact h
  have hcheck : ∀ (u v : ℝ) (θ θ' : HypSphere 1) (k : ℝ), 0 < k →
      lorentzSymMatrix (1, (θ : EuclideanSpace ℝ (Fin 2))) =
        Matrix.of (fun i j ↦ match i, j with
          | ⟨0, _⟩, ⟨0, _⟩ => k * u ^ 2 | ⟨0, _⟩, ⟨1, _⟩ => k * (u * v)
          | ⟨1, _⟩, ⟨0, _⟩ => k * (u * v) | ⟨1, _⟩, ⟨1, _⟩ => k * v ^ 2) →
      (a * u + b * v) ^ 2 + (c * u + d * v) ^ 2 ≠ 0 →
      ((θ' : EuclideanSpace ℝ (Fin 2)) 0 =
        ((a * u + b * v) ^ 2 - (c * u + d * v) ^ 2) /
          ((a * u + b * v) ^ 2 + (c * u + d * v) ^ 2)) →
      ((θ' : EuclideanSpace ℝ (Fin 2)) 1 =
        2 * ((a * u + b * v) * (c * u + d * v)) /
          ((a * u + b * v) ^ 2 + (c * u + d * v) ^ 2)) →
      θ' = sl2RToLorentz1 A • θ := by
    intro u v θ θ' k hk hθ hne hx0 hx1
    have hM : lorentzSymMatrix (sl2RToLorentz1 A (1, (θ : EuclideanSpace ℝ (Fin 2)))) =
        Matrix.of (fun i j ↦ match i, j with
          | ⟨0, _⟩, ⟨0, _⟩ => k * (a * u + b * v) ^ 2
          | ⟨0, _⟩, ⟨1, _⟩ => k * ((a * u + b * v) * (c * u + d * v))
          | ⟨1, _⟩, ⟨0, _⟩ => k * ((a * u + b * v) * (c * u + d * v))
          | ⟨1, _⟩, ⟨1, _⟩ => k * (c * u + d * v) ^ 2) := by
      rw [lorentzSymMatrix_sl2RToLorentz1, hθ]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two,
          Fin.mk_zero, Fin.mk_one, a, b, c, d] <;> ring
    set w := sl2RToLorentz1 A (1, (θ : EuclideanSpace ℝ (Fin 2)))
    have h00 : w.1 + w.2 0 = k * (a * u + b * v) ^ 2 := by
      simpa [lorentzSymMatrix_def] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hM
    have h11 : w.1 - w.2 0 = k * (c * u + d * v) ^ 2 := by
      simpa [lorentzSymMatrix_def] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hM
    have h01 : w.2 1 = k * ((a * u + b * v) * (c * u + d * v)) := by
      simpa [lorentzSymMatrix_def] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hM
    have hfac : lorentzFactor (sl2RToLorentz1 A) θ = w.1 := by
      simpa [w] using (congrArg Prod.fst (lorentz_apply_null (sl2RToLorentz1 A) θ)).symm
    have hw1 : w.1 = k * ((a * u + b * v) ^ 2 + (c * u + d * v) ^ 2) / 2 := by linarith
    have hw0 : w.2 0 = k * ((a * u + b * v) ^ 2 - (c * u + d * v) ^ 2) / 2 := by linarith
    apply Subtype.ext; ext i; fin_cases i
    · change (θ' : EuclideanSpace ℝ (Fin 2)) 0 = ((sl2RToLorentz1 A • θ : HypSphere 1) :
        EuclideanSpace ℝ (Fin 2)) 0
      rw [smul_sphere_coe, PiLp.smul_apply, smul_eq_mul, hfac, hx0]
      change _ = w.1⁻¹ * w.2 0; rw [hw1, hw0]; field_simp [hk.ne', hne]
    · change (θ' : EuclideanSpace ℝ (Fin 2)) 1 = ((sl2RToLorentz1 A • θ : HypSphere 1) :
        EuclideanSpace ℝ (Fin 2)) 1
      rw [smul_sphere_coe, PiLp.smul_apply, smul_eq_mul, hfac, hx1]
      change _ = w.1⁻¹ * w.2 1; rw [hw1, h01]; field_simp [hk.ne', hne]
  have hgl00 : (Matrix.SpecialLinearGroup.toGL A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = a := rfl
  have hgl01 : (Matrix.SpecialLinearGroup.toGL A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = b := rfl
  have hgl10 : (Matrix.SpecialLinearGroup.toGL A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = c := rfl
  have hgl11 : (Matrix.SpecialLinearGroup.toGL A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = d := rfl
  have hrat : ∀ p q : ℝ, q ≠ 0 → p ^ 2 + q ^ 2 ≠ 0 →
      ((p / q) ^ 2 - 1) / ((p / q) ^ 2 + 1) = (p ^ 2 - q ^ 2) / (p ^ 2 + q ^ 2) ∧
      2 * (p / q) / ((p / q) ^ 2 + 1) = 2 * (p * q) / (p ^ 2 + q ^ 2) := fun p q hq hpq ↦ by
    have h1 : (p / q) ^ 2 + 1 = (p ^ 2 + q ^ 2) / q ^ 2 := by field_simp [hq]
    have h2 : (p / q) ^ 2 - 1 = (p ^ 2 - q ^ 2) / q ^ 2 := by field_simp [hq]
    exact ⟨by rw [h1, h2, div_div_div_cancel_right₀ (pow_ne_zero 2 hq)],
      by rw [h1]; field_simp [hq, hpq]⟩
  induction p using OnePoint.rec with
  | infty =>
    have hθ : lorentzSymMatrix (1,
        (onePointToHypSphere1 (∞ : OnePoint ℝ) : EuclideanSpace ℝ (Fin 2))) =
        Matrix.of fun i j ↦ match i, j with
          | ⟨0, _⟩, ⟨0, _⟩ => 2 * 1 ^ 2 | ⟨0, _⟩, ⟨1, _⟩ => 2 * (1 * 0)
          | ⟨1, _⟩, ⟨0, _⟩ => 2 * (1 * 0) | ⟨1, _⟩, ⟨1, _⟩ => 2 * 0 ^ 2 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [lorentzSymMatrix_def, Matrix.of_apply, onePointToHypSphere1_apply,
          onePointToHypSphere1Fun_infty_zero, onePointToHypSphere1Fun_infty_one] <;> norm_num
    have hne : (a * 1 + b * 0) ^ 2 + (c * 1 + d * 0) ^ 2 ≠ 0 := fun h0 ↦ by
      have ha0 : a = 0 := by nlinarith
      have hc0 : c = 0 := by nlinarith
      rw [ha0, hc0] at hdet; norm_num at hdet
    have hne' : a ^ 2 + c ^ 2 ≠ 0 := by simpa using hne
    rw [OnePoint.smul_infty_eq_ite]; split_ifs with hc0
    · have hc0' : c = 0 := hc0
      have ha0 : a ≠ 0 := fun h ↦ by rw [h, hc0'] at hdet; norm_num at hdet
      refine hcheck 1 0 _ _ 2 two_pos hθ hne ?_ ?_
      · rw [onePointToHypSphere1_apply, onePointToHypSphere1Fun_infty_zero]
        simp [hc0', div_self (pow_ne_zero 2 ha0)]
      · rw [onePointToHypSphere1_apply, onePointToHypSphere1Fun_infty_one]; simp [hc0']
    · refine hcheck 1 0 _ _ 2 two_pos hθ hne ?_ ?_
      · rw [onePointToHypSphere1_apply, onePointToHypSphere1Fun_coe_zero, hgl00, hgl10]
        simpa using (hrat a c hc0 hne').1
      · rw [onePointToHypSphere1_apply, onePointToHypSphere1Fun_coe_one, hgl00, hgl10]
        simpa using (hrat a c hc0 hne').2
  | coe t =>
    have hd : 0 < t ^ 2 + 1 := by positivity
    have hθ : lorentzSymMatrix (1,
        (onePointToHypSphere1 (t : OnePoint ℝ) : EuclideanSpace ℝ (Fin 2))) =
        Matrix.of fun i j ↦ match i, j with
          | ⟨0, _⟩, ⟨0, _⟩ => (2 / (t ^ 2 + 1)) * t ^ 2
          | ⟨0, _⟩, ⟨1, _⟩ => (2 / (t ^ 2 + 1)) * (t * 1)
          | ⟨1, _⟩, ⟨0, _⟩ => (2 / (t ^ 2 + 1)) * (t * 1)
          | ⟨1, _⟩, ⟨1, _⟩ => (2 / (t ^ 2 + 1)) * 1 ^ 2 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [lorentzSymMatrix_def, Matrix.of_apply, onePointToHypSphere1_apply,
          onePointToHypSphere1Fun_coe_zero, onePointToHypSphere1Fun_coe_one] <;>
        field_simp [hd.ne'] <;> ring
    have hne : (a * t + b * 1) ^ 2 + (c * t + d * 1) ^ 2 ≠ 0 := fun h0 ↦ by
      have h1 : a * t + b = 0 := by nlinarith
      have h2 : c * t + d = 0 := by nlinarith
      have : (a * t + b) * c - (c * t + d) * a = -1 := by linear_combination -hdet
      rw [h1, h2] at this; norm_num at this
    have hne' : (a * t + b) ^ 2 + (c * t + d) ^ 2 ≠ 0 := by simpa using hne
    rw [OnePoint.smul_some_eq_ite]; split_ifs with hden0
    · have hden0' : c * t + d = 0 := hden0
      have hnum0 : a * t + b ≠ 0 := fun h ↦ hne' (by rw [h, hden0']; norm_num)
      refine hcheck t 1 _ _ (2 / (t ^ 2 + 1)) (by positivity) hθ hne ?_ ?_
      · rw [onePointToHypSphere1_apply, onePointToHypSphere1Fun_infty_zero]
        simp [hden0', div_self (pow_ne_zero 2 hnum0)]
      · rw [onePointToHypSphere1_apply, onePointToHypSphere1Fun_infty_one]; simp [hden0']
    · refine hcheck t 1 _ _ (2 / (t ^ 2 + 1)) (by positivity) hθ hne ?_ ?_
      · rw [onePointToHypSphere1_apply, onePointToHypSphere1Fun_coe_zero,
          hgl00, hgl01, hgl10, hgl11]
        simpa using (hrat (a * t + b) (c * t + d) hden0 hne').1
      · rw [onePointToHypSphere1_apply, onePointToHypSphere1Fun_coe_one,
          hgl00, hgl01, hgl10, hgl11]
        simpa using (hrat (a * t + b) (c * t + d) hden0 hne').2

private theorem tendsto_upperRightHom_pow_smul {w : ℝ} (hw : w ≠ 0) (p : OnePoint ℝ) :
    Tendsto (fun n : ℕ ↦ (Matrix.ProjectiveSpecialLinearGroup.upperRightHom w) ^ n • p)
      atTop (𝓝 (∞ : OnePoint ℝ)) := by
  induction p using OnePoint.rec with
  | infty =>
    simp [← AddChar.map_nsmul_eq_pow, Matrix.ProjectiveSpecialLinearGroup.upperRightHom_smul_infty]
  | coe x =>
    have heq : ∀ n : ℕ, (Matrix.ProjectiveSpecialLinearGroup.upperRightHom w) ^ n •
        (x : OnePoint ℝ) = (((x + n * w : ℝ) : OnePoint ℝ)) := fun n ↦ by
      rw [← AddChar.map_nsmul_eq_pow, Matrix.ProjectiveSpecialLinearGroup.upperRightHom_smul_coe,
        nsmul_eq_mul]
    simp_rw [heq]
    refine OnePoint.tendsto_coe_infty.comp ?_
    rw [coclosedCompact_eq_cocompact, hasBasis_cocompact.tendsto_right_iff]
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    rw [eventually_atTop]
    obtain ⟨N, hN⟩ := exists_nat_gt ((R + |x|) / |w|)
    refine ⟨N, fun n hn hmem ↦ ?_⟩
    have hle : |x + (n : ℝ) * w| ≤ R := by simpa [mem_closedBall, Real.dist_eq] using hR hmem
    have hlt : R + |x| < (n : ℝ) * |w| := by
      have := (div_lt_iff₀ (abs_pos.mpr hw)).mp (hN.trans_le (Nat.cast_le.mpr hn)); linarith
    have htri : (n : ℝ) * |w| - |x| ≤ |x + (n : ℝ) * w| := by
      have := abs_sub_abs_le_abs_add ((n : ℝ) * w) x
      rw [add_comm, abs_mul, Nat.abs_cast] at this; linarith
    linarith

private theorem tendsto_dilation_pow_smul {s : ℝ} (hs : s ≠ 0) :
    ∃ a r : OnePoint ℝ, a ≠ r ∧
      ((Matrix.SpecialLinearGroup.dilation s : SL(2, ℝ)) : PSL(2, ℝ)) • a = a ∧
      ((Matrix.SpecialLinearGroup.dilation s : SL(2, ℝ)) : PSL(2, ℝ)) • r = r ∧
      ∀ p : OnePoint ℝ, p ≠ r →
        Tendsto (fun n : ℕ ↦ (((Matrix.SpecialLinearGroup.dilation s : SL(2, ℝ)) : PSL(2, ℝ)) ^ n)
          • p) atTop (𝓝 a) := by
  have hdil_pow : ∀ n : ℕ, Matrix.SpecialLinearGroup.dilation s ^ n =
      Matrix.SpecialLinearGroup.dilation ((n : ℝ) * s) := fun n ↦ by
    rw [← zpow_natCast, Matrix.SpecialLinearGroup.dilation_zpow, Int.cast_natCast]
  have hpow : ∀ (n : ℕ) (x : ℝ),
      (((Matrix.SpecialLinearGroup.dilation s : SL(2, ℝ)) : PSL(2, ℝ)) ^ n) • (x : OnePoint ℝ) =
        ((Real.exp s ^ n * x : ℝ) : OnePoint ℝ) := fun n x ↦ by
    rw [← QuotientGroup.mk_pow, hdil_pow, TauCeti.UpperHalfPlane.dilation_smul_coe,
      Real.exp_nat_mul]
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · refine ⟨(0 : ℝ), (∞ : OnePoint ℝ), OnePoint.coe_ne_infty 0,
      TauCeti.UpperHalfPlane.dilation_smul_zero s,
      TauCeti.UpperHalfPlane.dilation_smul_infty s, fun p hp ↦ ?_⟩
    obtain ⟨x, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hp
    simp_rw [hpow]
    exact (OnePoint.continuous_coe.tendsto 0).comp <| by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos s).le
        (Real.exp_lt_one_iff.mpr hneg)).mul_const x
  · refine ⟨(∞ : OnePoint ℝ), (0 : ℝ), (OnePoint.coe_ne_infty 0).symm,
      TauCeti.UpperHalfPlane.dilation_smul_infty s,
      TauCeti.UpperHalfPlane.dilation_smul_zero s, fun p hp ↦ ?_⟩
    induction p using OnePoint.rec with
    | infty =>
      simp_rw [← QuotientGroup.mk_pow, hdil_pow, TauCeti.UpperHalfPlane.dilation_smul_infty]
      exact tendsto_const_nhds
    | coe x =>
      have hx : x ≠ 0 := fun h ↦ hp (by simp [h])
      simp_rw [hpow]
      refine OnePoint.tendsto_coe_infty.comp ?_
      rw [coclosedCompact_eq_cocompact, hasBasis_cocompact.tendsto_right_iff]
      intro K hK
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
      have hinf : Tendsto (fun n : ℕ ↦ Real.exp s ^ n * |x|) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_exp_iff.mpr hpos)).atTop_mul_const
          (abs_pos.mpr hx)
      filter_upwards [hinf.eventually_gt_atTop R] with n hn hmem
      have hle : |Real.exp s ^ n * x| ≤ R := by simpa [mem_closedBall, Real.dist_eq] using hR hmem
      rw [abs_mul, abs_of_pos (pow_pos (Real.exp_pos s) n)] at hle; linarith

private theorem exists_boundary_contracting_of_mem_discrete_torsionFree
    {Φ : Subgroup PSL(2, ℝ)} [DiscreteTopology Φ] [IsMulTorsionFree Φ]
    {g : PSL(2, ℝ)} (hg : g ∈ Φ) (hg1 : g ≠ 1) :
    ∃ a r : OnePoint ℝ, g • a = a ∧ g • r = r ∧
      ∀ p : OnePoint ℝ, p ≠ r → Tendsto (fun n : ℕ ↦ g ^ n • p) atTop (𝓝 a) := by
  induction g using QuotientGroup.induction_on with | H A =>
  rcases lt_trichotomy |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| 2 with hlt | heq | hgt
  · exfalso
    have hell : (Matrix.SpecialLinearGroup.mapGL ℝ A).IsElliptic :=
      (Matrix.isElliptic_iff_abs_trace_lt_two A.det_coe).mpr hlt
    set z := UpperHalfPlane.fixedPt (Matrix.SpecialLinearGroup.mapGL ℝ A) hell
    have hfix : (⟨(A : PSL(2, ℝ)), hg⟩ : Φ) ∈ MulAction.stabilizer Φ z := by
      rw [MulAction.mem_stabilizer_iff, Subgroup.smul_def, UpperHalfPlane.pslMk_smul]
      exact (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt (by simp) hell).mpr rfl
    have : Finite (MulAction.stabilizer Φ z) :=
      (ProperlyDiscontinuousSMul.finite_stabilizer z).to_subtype
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp
      (isOfFinOrder_of_finite (⟨⟨(A : PSL(2, ℝ)), hg⟩, hfix⟩ : MulAction.stabilizer Φ z))
    have hfin : IsOfFinOrder (⟨(A : PSL(2, ℝ)), hg⟩ : Φ) :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by
        simpa using congrArg (fun x : MulAction.stabilizer Φ z ↦ (x : Φ)) hpow⟩
    exact hg1 (congrArg Subtype.val hfin.eq_one')
  · have htr4 : (A : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 = 4 := by
      rw [← sq_abs, heq]; norm_num
    have hpar : Matrix.ProjectiveSpecialLinearGroup.IsParabolic (A : PSL(2, ℝ)) :=
      (Matrix.ProjectiveSpecialLinearGroup.eq_one_or_isParabolic_of_trace_sq_eq_four htr4)
        |>.resolve_left hg1
    obtain ⟨σ, w, hw, hconj⟩ :=
      Matrix.ProjectiveSpecialLinearGroup.isParabolic_iff_exists_conj_upperRightHom.mp hpar
    refine ⟨σ • (∞ : OnePoint ℝ), σ • (∞ : OnePoint ℝ),
      by simp [hconj, mul_smul], by simp [hconj, mul_smul], fun p _ ↦ ?_⟩
    have hpow : ∀ n : ℕ, (A : PSL(2, ℝ)) ^ n • p =
        σ • ((Matrix.ProjectiveSpecialLinearGroup.upperRightHom w) ^ n • (σ⁻¹ • p)) := fun n ↦ by
      rw [hconj, conj_pow, mul_smul, mul_smul]
    simp_rw [hpow]
    exact ((continuous_const_smul σ).tendsto (∞ : OnePoint ℝ)).comp
      (tendsto_upperRightHom_pow_smul hw (σ⁻¹ • p))
  · obtain ⟨σ, s, hs, hconj⟩ :=
      TauCeti.UpperHalfPlane.exists_eq_conj_dilation_of_two_lt_abs_trace hgt
    obtain ⟨a, r, _, ha, hr, hlim⟩ := tendsto_dilation_pow_smul hs
    refine ⟨σ • a, σ • r, by simp [hconj, mul_smul, ha], by simp [hconj, mul_smul, hr],
      fun p hp ↦ ?_⟩
    have hpow : ∀ n : ℕ, (A : PSL(2, ℝ)) ^ n • p =
        σ • ((((Matrix.SpecialLinearGroup.dilation s : SL(2, ℝ)) : PSL(2, ℝ)) ^ n) •
          (σ⁻¹ • p)) := fun n ↦ by
      rw [hconj, conj_pow, mul_smul, mul_smul]
    simp_rw [hpow]
    exact ((continuous_const_smul σ).tendsto a).comp
      (hlim (σ⁻¹ • p) fun h ↦ hp (by rw [← h, smul_inv_smul]))

private theorem commute_of_shared_boundary_fixedPoint {Φ : Subgroup PSL(2, ℝ)}
    [DiscreteTopology Φ] {g₁ g₂ : PSL(2, ℝ)} (hg₁ : g₁ ∈ Φ) (hg₂ : g₂ ∈ Φ)
    {c : OnePoint ℝ} (hc₁ : g₁ • c = c) (hc₂ : g₂ • c = c) : Commute g₁ g₂ := by
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq PSL(2, ℝ) c (∞ : OnePoint ℝ)
  set Φ' : Subgroup PSL(2, ℝ) := ConjAct.toConjAct σ • Φ
  have : DiscreteTopology Φ' := TauCeti.discreteTopology_of_conjAct_smul_eq (H := Φ) (g := σ) rfl
  set h₁ : PSL(2, ℝ) := σ * g₁ * σ⁻¹
  set h₂ : PSL(2, ℝ) := σ * g₂ * σ⁻¹
  have hh₁_mem : h₁ ∈ Φ' := Subgroup.mem_conjAct_smul_iff.mpr (by simpa [h₁, mul_assoc] using hg₁)
  have hh₂_mem : h₂ ∈ Φ' := Subgroup.mem_conjAct_smul_iff.mpr (by simpa [h₂, mul_assoc] using hg₂)
  have hfix₁ : h₁ • (∞ : OnePoint ℝ) = (∞ : OnePoint ℝ) := by
    rw [← hσ, mul_smul, mul_smul, inv_smul_smul, hc₁]
  have hfix₂ : h₂ • (∞ : OnePoint ℝ) = (∞ : OnePoint ℝ) := by
    rw [← hσ, mul_smul, mul_smul, inv_smul_smul, hc₂]
  suffices hcomm : Commute h₁ h₂ by
    simpa [Commute, SemiconjBy, h₁, h₂, mul_assoc] using congrArg (fun x ↦ σ⁻¹ * x * σ) hcomm.eq
  by_contra hnc
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective h₁
  obtain ⟨B, hB⟩ := QuotientGroup.mk_surjective h₂
  have hA10 : A 1 0 = 0 :=
    (Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff A).mp (hA.symm ▸ hfix₁)
  have hB10 : B 1 0 = 0 :=
    (Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff B).mp (hB.symm ▸ hfix₂)
  have hdet : ∀ X : SL(2, ℝ), X 1 0 = 0 → X 0 0 * X 1 1 = 1 := fun X hX ↦ by
    have h := X.det_coe; rwa [Matrix.det_fin_two, hX, mul_zero, sub_zero] at h
  have hdetA := hdet A hA10; have hdetB := hdet B hB10
  set C : SL(2, ℝ) := ⁅A, B⁆
  have hC_mk : (C : PSL(2, ℝ)) = ⁅h₁, h₂⁆ := by simp [C, commutatorElement_def, ← hA, ← hB]
  have hC_entries : C 1 0 = 0 ∧ C 0 0 = 1 ∧ C 1 1 = 1 := by
    have hmul : ∀ X Y : SL(2, ℝ), X 1 0 = 0 → Y 1 0 = 0 →
        (X * Y) 1 0 = 0 ∧ (X * Y) 0 0 = X 0 0 * Y 0 0 ∧ (X * Y) 1 1 = X 1 1 * Y 1 1 :=
      fun X Y hX hY ↦ ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, hX, hY],
        by simp [Matrix.mul_apply, Fin.sum_univ_two, hY],
        by simp [Matrix.mul_apply, Fin.sum_univ_two, hX]⟩
    have hinv : ∀ X : SL(2, ℝ), X 1 0 = 0 →
        X⁻¹ 1 0 = 0 ∧ X⁻¹ 0 0 = X 1 1 ∧ X⁻¹ 1 1 = X 0 0 := fun X hX ↦ by simp [hX]
    obtain ⟨hAi10, hAi00, hAi11⟩ := hinv A hA10
    obtain ⟨hBi10, hBi00, hBi11⟩ := hinv B hB10
    obtain ⟨hAB10, hAB00, hAB11⟩ := hmul A B hA10 hB10
    obtain ⟨hABAi10, hABAi00, hABAi11⟩ := hmul (A * B) A⁻¹ hAB10 hAi10
    obtain ⟨hC10, hC00, hC11⟩ := hmul (A * B * A⁻¹) B⁻¹ hABAi10 hBi10
    have hC_def : C = A * B * A⁻¹ * B⁻¹ := commutatorElement_def A B
    refine ⟨hC_def ▸ hC10, ?_, ?_⟩
    · rw [hC_def, hC00, hABAi00, hAB00, hAi00, hBi00]
      linear_combination B 0 0 * B 1 1 * hdetA + hdetB
    · rw [hC_def, hC11, hABAi11, hAB11, hAi11, hBi11]
      linear_combination A 0 0 * A 1 1 * hdetB + hdetA
  have hC_ur : ⁅h₁, h₂⁆ = Matrix.ProjectiveSpecialLinearGroup.upperRightHom (C 0 0 * C 0 1) := by
    rw [← hC_mk]
    exact Matrix.ProjectiveSpecialLinearGroup.mk_eq_upperRightHom C hC_entries.1
      (hC_entries.2.1.trans hC_entries.2.2.symm)
  set w := C 0 0 * C 0 1
  have hw_ne : w ≠ 0 := fun hw0 ↦ hnc <| commutatorElement_eq_one_iff_commute.mp <| by
    rw [hC_ur, hw0, AddChar.map_zero_eq_one]
  have hpar : Matrix.ProjectiveSpecialLinearGroup.IsParabolic
      (Matrix.ProjectiveSpecialLinearGroup.upperRightHom w) :=
    Matrix.ProjectiveSpecialLinearGroup.isParabolic_upperRightHom_iff.mpr hw_ne
  have hur_mem : Matrix.ProjectiveSpecialLinearGroup.upperRightHom w ∈ Φ' := by
    rw [← hC_ur, commutatorElement_def]
    exact Φ'.mul_mem (Φ'.mul_mem (Φ'.mul_mem hh₁_mem hh₂_mem) (Φ'.inv_mem hh₁_mem))
      (Φ'.inv_mem hh₂_mem)
  have hex : ∀ {h : PSL(2, ℝ)}, h ∈ Φ' → h • (∞ : OnePoint ℝ) = (∞ : OnePoint ℝ) →
      ∃ y, h = Matrix.ProjectiveSpecialLinearGroup.upperRightHom y := fun hh hfix ↦
    Matrix.ProjectiveSpecialLinearGroup.exists_eq_upperRightHom_of_commute hw_ne
      (Subgroup.commute_of_smul_parabolicFixedPoint hur_mem hh hpar (by simpa using hfix)).symm
  obtain ⟨y₁, hy₁⟩ := hex hh₁_mem hfix₁
  obtain ⟨y₂, hy₂⟩ := hex hh₂_mem hfix₂
  exact hnc <| by
    rw [hy₁, hy₂, Commute, SemiconjBy, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
      add_comm]

/-- **Discrete torsion-free Fuchsian criterion**: if `Φ ≤ PSL(2, ℝ)` is discrete and torsion-free
and contains two non-commuting elements, then its image `Φ.map psl2RToLorentz1 ≤ LorentzGroup 1`
admits no nonzero invariant finite Borel measure on `HypSphere 1`. -/
theorem hasNoInvariantFiniteMeasure_map_psl2RToLorentz1_of_discrete_torsionFree
    (Φ : Subgroup PSL(2, ℝ)) [DiscreteTopology Φ] [IsMulTorsionFree Φ]
    {g₁ g₂ : PSL(2, ℝ)} (hg₁ : g₁ ∈ Φ) (hg₂ : g₂ ∈ Φ) (hnc : ¬ Commute g₁ g₂) :
    HasNoInvariantFiniteMeasure (Φ.map psl2RToLorentz1) := by
  obtain ⟨a₁, r₁, ha₁, hr₁, hlim₁⟩ :=
    exists_boundary_contracting_of_mem_discrete_torsionFree hg₁ (fun h ↦ hnc (by simp [h]))
  obtain ⟨a₂, r₂, ha₂, hr₂, hlim₂⟩ :=
    exists_boundary_contracting_of_mem_discrete_torsionFree hg₂ (fun h ↦ hnc (by simp [h]))
  have htr : ∀ (g : PSL(2, ℝ)) (a r : OnePoint ℝ),
      (∀ p : OnePoint ℝ, p ≠ r → Tendsto (fun n : ℕ ↦ g ^ n • p) atTop (𝓝 a)) →
      ∀ θ : HypSphere 1, θ ≠ onePointToHypSphere1 r →
        Tendsto (fun n : ℕ ↦ psl2RToLorentz1 g ^ n • θ) atTop (𝓝 (onePointToHypSphere1 a)) := by
    intro g a r hlim θ hθ
    have hp : onePointToHypSphere1.symm θ ≠ r := fun h ↦
      hθ (by rw [← h, onePointToHypSphere1.apply_symm_apply])
    have heq : ∀ n : ℕ, psl2RToLorentz1 g ^ n • θ =
        onePointToHypSphere1 (g ^ n • onePointToHypSphere1.symm θ) := fun n ↦ by
      rw [onePointToHypSphere1_smul, map_pow, onePointToHypSphere1.apply_symm_apply]
    simp_rw [heq]; exact (onePointToHypSphere1.continuous.tendsto a).comp (hlim _ hp)
  refine hasNoInvariantFiniteMeasure_of_northSouth
    (g₁ := psl2RToLorentz1 g₁) (g₂ := psl2RToLorentz1 g₂)
    ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, rfl⟩ (htr g₁ a₁ r₁ hlim₁) (htr g₂ a₂ r₂ hlim₂) ?_
  rw [Set.disjoint_left]; intro θ h1 h2
  have hne : ∀ x y : OnePoint ℝ, g₁ • x = x → g₂ • y = y →
      onePointToHypSphere1 x ≠ onePointToHypSphere1 y := fun x y hx hy heq ↦
    hnc (commute_of_shared_boundary_fixedPoint hg₁ hg₂ hx (onePointToHypSphere1.injective heq ▸ hy))
  rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> exact hne _ _ ‹_› ‹_› h

/-- **Discrete free Fuchsian criterion**: if `2 ≤ k`, `g : Fin k → PSL(2, ℝ)` generates a discrete
free subgroup `Φ = (FreeGroup.lift g).range ≤ PSL(2, ℝ)` (i.e. `FreeGroup.lift g` is injective),
then `Φ.map psl2RToLorentz1` admits no nonzero invariant finite Borel measure on `HypSphere 1`. -/
theorem hasNoInvariantFiniteMeasure_map_psl2RToLorentz1_of_freeGroup {k : ℕ} (hk : 2 ≤ k)
    (g : Fin k → PSL(2, ℝ)) (hinj : Function.Injective (FreeGroup.lift g))
    [DiscreteTopology (FreeGroup.lift g).range] :
    HasNoInvariantFiniteMeasure ((FreeGroup.lift g).range.map psl2RToLorentz1) := by
  let e : FreeGroup (Fin k) ≃* (FreeGroup.lift g).range :=
    MulEquiv.ofBijective (FreeGroup.lift g).rangeRestrict
      ⟨fun x y h ↦ hinj (congrArg Subtype.val h), (FreeGroup.lift g).rangeRestrict_surjective⟩
  have : IsMulTorsionFree (FreeGroup.lift g).range :=
    e.symm.injective.isMulTorsionFree e.symm.toMonoidHom
  set i0 : Fin k := ⟨0, by omega⟩
  set i1 : Fin k := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1]
  have hnc : ¬ Commute (g i0) (g i1) := by
    intro hc
    have hmul : FreeGroup.lift g (FreeGroup.of i0 * FreeGroup.of i1) =
        FreeGroup.lift g (FreeGroup.of i1 * FreeGroup.of i0) := by
      simpa [map_mul, FreeGroup.lift_apply_of] using hc.eq
    have hword := congrArg FreeGroup.toWord (hinj hmul)
    have htw : ∀ a b : Fin k, (FreeGroup.of a * FreeGroup.of b).toWord = [(a, true), (b, true)] :=
      fun a b ↦ by
        rw [FreeGroup.of, FreeGroup.of, FreeGroup.mul_mk, FreeGroup.toWord_mk]
        simp [FreeGroup.reduce]
    rw [htw, htw] at hword
    exact hi01 (by simpa using congrArg List.head? hword)
  exact hasNoInvariantFiniteMeasure_map_psl2RToLorentz1_of_discrete_torsionFree
    (FreeGroup.lift g).range ⟨FreeGroup.of i0, by simp⟩ ⟨FreeGroup.of i1, by simp⟩ hnc

end ConformalUniquenessProp

/-! ### Part 4: Two-Dimensional Hyperbolic Displacement Bounds -/

section GeometricArcEstimate

private theorem angleToHypSphere1_injOn_Ioo :
    InjOn angleToHypSphere1 (Ioo (-Real.pi) Real.pi) := by
  intro φ₁ hφ₁ φ₂ hφ₂ h
  have hcos : Real.cos φ₁ = Real.cos φ₂ := by
    simpa [angleToHypSphere1_apply_zero] using congrArg (fun θ : HypSphere 1 ↦ θ.1 0) h
  have hsin : Real.sin φ₁ = Real.sin φ₂ := by
    simpa [angleToHypSphere1_apply_one] using congrArg (fun θ : HypSphere 1 ↦ θ.1 1) h
  have hs0 : Real.sin ((φ₁ - φ₂) / 2) = 0 := by
    have h1 : Real.cos (φ₁ - φ₂) = 1 := by
      rw [Real.cos_sub, hcos, hsin, ← sq, ← sq, Real.cos_sq_add_sin_sq]
    have h2 : Real.cos (φ₁ - φ₂) = 1 - 2 * Real.sin ((φ₁ - φ₂) / 2) ^ 2 := by
      have := Real.cos_two_mul ((φ₁ - φ₂) / 2)
      rw [show 2 * ((φ₁ - φ₂) / 2) = φ₁ - φ₂ by ring] at this
      linarith [Real.sin_sq_add_cos_sq ((φ₁ - φ₂) / 2)]
    nlinarith
  have hlt : |(φ₁ - φ₂) / 2| < Real.pi := by
    rw [abs_lt]; constructor <;> linarith [hφ₁.1, hφ₁.2, hφ₂.1, hφ₂.2]
  rcases lt_trichotomy ((φ₁ - φ₂) / 2) 0 with hneg | hzero | hpos
  · have := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hneg) (by linarith [abs_lt.mp hlt])
    rw [Real.sin_neg, hs0] at this; linarith
  · linarith
  · have := Real.sin_pos_of_pos_of_lt_pi hpos (abs_lt.mp hlt).2; linarith

private theorem angleToHypSphere1_preimage_arc {a : ℝ} (ha1 : a < 1) :
    angleToHypSphere1 ⁻¹' (angleToHypSphere1 '' Ioo (-Real.pi * a) (Real.pi * a)) ∩
      Ioc (-Real.pi) Real.pi = Ioo (-Real.pi * a) (Real.pi * a) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsub : Ioo (-Real.pi * a) (Real.pi * a) ⊆ Ioo (-Real.pi) Real.pi :=
    fun φ hφ ↦ ⟨by nlinarith [hφ.1, hφ.2], by nlinarith [hφ.1, hφ.2]⟩
  ext φ; constructor
  · rintro ⟨⟨ψ, hψ, heq⟩, hφ⟩
    by_cases hpi_eq : φ = Real.pi
    · subst hpi_eq
      have hcos : Real.cos ψ = -1 := by
        simpa [angleToHypSphere1_apply_zero, Real.cos_pi] using
          congrArg (fun θ : HypSphere 1 ↦ (θ : EuclideanSpace ℝ (Fin 2)) 0) heq
      have h1 : Real.cos Real.pi < Real.cos |ψ| :=
        Real.strictAntiOn_cos ⟨abs_nonneg ψ, (abs_lt.mpr (hsub hψ)).le⟩
          (right_mem_Icc.mpr hpi.le) (abs_lt.mpr (hsub hψ))
      rw [Real.cos_abs, Real.cos_pi] at h1; linarith
    · rwa [← angleToHypSphere1_injOn_Ioo (hsub hψ) ⟨hφ.1, lt_of_le_of_ne hφ.2 hpi_eq⟩ heq]
  · intro hφ; exact ⟨⟨φ, hφ, rfl⟩, (hsub hφ).1, (hsub hφ).2.le⟩

private theorem angleToHypSphere1_arc_eq_superlevel {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    angleToHypSphere1 '' Ioo (-Real.pi * a) (Real.pi * a) =
      {θ : HypSphere 1 | Real.cos (Real.pi * a) < (θ : EuclideanSpace ℝ (Fin 2)) 0} := by
  have hpi : 0 < Real.pi := Real.pi_pos
  ext θ; constructor
  · rintro ⟨φ, hφ, rfl⟩
    simp only [mem_ofPred_eq, angleToHypSphere1_apply_zero]
    have habs : |φ| < Real.pi * a := abs_lt.mpr ⟨by linarith [hφ.1], hφ.2⟩
    rw [← Real.cos_abs φ]
    exact Real.strictAntiOn_cos ⟨abs_nonneg φ, by nlinarith⟩ ⟨by positivity, by nlinarith⟩ habs
  · intro hθ
    have hcos_mem : (θ : EuclideanSpace ℝ (Fin 2)) 0 ∈ Icc (-1 : ℝ) 1 := by
      simpa [abs_le] using abs_coord_zero_le_one θ
    set α : ℝ := Real.arccos ((θ : EuclideanSpace ℝ (Fin 2)) 0)
    have hα_lt : α < Real.pi * a := by
      have h := Real.strictAntiOn_arccos ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩ hcos_mem hθ
      rwa [Real.arccos_cos (by positivity) (by nlinarith)] at h
    have hα_nn : 0 ≤ α := Real.arccos_nonneg _
    have hcos_α : Real.cos α = (θ : EuclideanSpace ℝ (Fin 2)) 0 :=
      Real.cos_arccos hcos_mem.1 hcos_mem.2
    have hsin_sq : Real.sin α ^ 2 = ((θ : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 := by
      have h := EuclideanSpace.norm_sq_eq (θ : EuclideanSpace ℝ (Fin 2))
      rw [hypSphere_norm, one_pow, Fin.sum_univ_two] at h
      simp only [Real.norm_eq_abs, sq_abs] at h
      rw [← hcos_α] at h; linarith [Real.sin_sq_add_cos_sq α]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsin_sq with hs | hs
    · refine ⟨α, ⟨by linarith, hα_lt⟩, Subtype.ext ?_⟩
      ext i; fin_cases i <;> simp [hcos_α, hs]
    · refine ⟨-α, ⟨by linarith, by linarith⟩, Subtype.ext ?_⟩
      ext i; fin_cases i <;> simp [hcos_α, hs]

/-- **Two-dimensional hyperbolic displacement estimate (tangent form)**:
if `ν ≤ visualMeasure z` on `HypSphere 1` with total mass `(ν Set.univ).toReal ≤ a` (`0 ≤ a < 1`)
and `b ≤ ∫ θ, poissonKernel z (γ⁻¹ • z) θ ∂ν` (`0 ≤ b`), then `b < 1` and
`tan (b * π / 2) ≤ exp (hypDist z (γ • z)) * tan (a * π / 2)`. -/
theorem tan_le_exp_mul_tan_of_measure_le_visualMeasure (z : HypSpace 1) (γ : LorentzGroup 1)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b)
    {ν : Measure (HypSphere 1)} (hν_le : ν ≤ visualMeasure z)
    (hν_mass : (ν Set.univ).toReal ≤ a)
    (hν_int : b ≤ ∫ θ, poissonKernel z (γ⁻¹ • z) θ ∂ν) :
    b < 1 ∧ Real.tan (b * Real.pi / 2) ≤
      Real.exp (hypDist z (γ • z)) * Real.tan (a * Real.pi / 2) := by
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le (visualMeasure z) hν_le
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos
  · have hν0 : ν = 0 := by
      have h0 : (ν Set.univ).toReal = 0 := le_antisymm hν_mass ENNReal.toReal_nonneg
      exact Measure.measure_univ_eq_zero.mp
        ((ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top ν _))
    have hb_eq : b = 0 := le_antisymm (by simpa [hν0] using hν_int) hb0
    subst hb_eq; simp
  obtain ⟨g₀, hg₀⟩ := exists_smul_hypOrigin_eq z
  set w : HypSpace 1 := g₀⁻¹ • (γ⁻¹ • z)
  have hh_eq : hypDist (hypOrigin 1) w = hypDist z (γ • z) := by
    calc hypDist (hypOrigin 1) w
        = hypDist (g₀ • hypOrigin 1) (g₀ • w) := (hypDist_smul g₀ _ _).symm
      _ = hypDist z (γ⁻¹ • z) := by rw [hg₀, smul_inv_smul]
      _ = hypDist (γ • z) (γ • (γ⁻¹ • z)) := (hypDist_smul γ _ _).symm
      _ = hypDist z (γ • z) := by rw [smul_inv_smul, hypDist_comm]
  set h : ℝ := hypDist z (γ • z)
  have hh_nn : 0 ≤ h := hypDist_nonneg _ _
  obtain ⟨U, hU⟩ : ∃ U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      w.ofWithMetric = Real.sinh h • U (EuclideanSpace.single (0 : Fin 2) 1) := by
    by_cases hw0 : w.ofWithMetric = 0
    · have hh0 : h = 0 := by
        rw [← hh_eq, show w = hypOrigin 1 from WithMetric.ofWithMetric_injective
          (by rwa [ofWithMetric_hypOrigin]), hypDist_self]
      exact ⟨LinearIsometryEquiv.refl ℝ _, by simp [hw0, hh0]⟩
    · have hnorm : ‖w.ofWithMetric‖ = Real.sinh h := by rw [← hh_eq, norm_eq_sinh_hypDist]
      have hpos : 0 < ‖w.ofWithMetric‖ := norm_pos_iff.mpr hw0
      obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_single_zero
        (u := ‖w.ofWithMetric‖⁻¹ • w.ofWithMetric)
        (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
          inv_mul_cancel₀ hpos.ne'])
      exact ⟨U, by rw [hU, ← hnorm, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]⟩
  set g : LorentzGroup 1 := g₀ * ofOrthogonal U
  have hg_origin : g • hypOrigin 1 = z := by
    rw [mul_smul, show ofOrthogonal U • hypOrigin 1 = hypOrigin 1 from
      WithMetric.ofWithMetric_injective (by simp), hg₀]
  have hU_inv : (ofOrthogonal U)⁻¹ = ofOrthogonal U.symm :=
    inv_eq_of_mul_eq_one_right <| LorentzGroup.ext <| LinearEquiv.ext fun ⟨t, x⟩ ↦ by
      change ofOrthogonal U (ofOrthogonal U.symm (t, x)) = (t, x)
      rw [ofOrthogonal_apply, ofOrthogonal_apply, U.apply_symm_apply]
  have hgw : g⁻¹ • (γ⁻¹ • z) = radialRay h ⟨EuclideanSpace.single 0 1, by simp⟩ := by
    apply WithMetric.ofWithMetric_injective
    rw [mul_inv_rev, mul_smul, show g₀⁻¹ • (γ⁻¹ • z) = w from rfl, hU_inv, ofOrthogonal_smul,
      hU, map_smul, U.symm_apply_apply]
    rfl
  set ν' : Measure (HypSphere 1) := Measure.map (fun θ : HypSphere 1 ↦ g⁻¹ • θ) ν
  have hmeas_g : Measurable (fun θ : HypSphere 1 ↦ g⁻¹ • θ) :=
    (continuous_lorentzAction_sphere g⁻¹).measurable
  have hν'_le : ν' ≤ sphereMeasure 1 := by
    have hmap_vis : Measure.map (fun θ : HypSphere 1 ↦ g⁻¹ • θ) (visualMeasure z) =
        sphereMeasure 1 := by
      rw [visualMeasure_map_lorentzGroup, ← hg_origin, inv_smul_smul, visualMeasure_hypOrigin]
    rw [← hmap_vis]; exact Measure.map_mono hν_le hmeas_g
  have hν'_mass : ν' Set.univ ≤ ENNReal.ofReal a := by
    rw [Measure.map_apply hmeas_g .univ, Set.preimage_univ,
      ← ENNReal.ofReal_toReal (measure_ne_top ν Set.univ)]
    exact ENNReal.ofReal_le_ofReal hν_mass
  let P : HypSphere 1 → ℝ := fun θ ↦
    poissonKernel (hypOrigin 1) (radialRay h ⟨EuclideanSpace.single 0 1, by simp⟩) θ
  have hP_eval : ∀ θ : HypSphere 1,
      P θ = (Real.cosh h - Real.sinh h * (θ : EuclideanSpace ℝ (Fin 2)) 0)⁻¹ := fun θ ↦ by
    simp only [P, poissonKernel_hypOrigin_radialRay, EuclideanSpace.inner_single_left,
      one_mul, conj_trivial]
  have hP_cont : Continuous P := continuous_poissonKernel_snd _ _
  have hν'_int : b ≤ ∫ θ, P θ ∂ν' := by
    refine hν_int.trans_eq ?_
    rw [integral_map hmeas_g.aemeasurable hP_cont.aestronglyMeasurable]
    congr 1; funext θ
    dsimp only [P]
    rw [← hgw, ← poissonKernel_smul g⁻¹ z (γ⁻¹ • z) θ, ← hg_origin, inv_smul_smul]
  set C : Set (HypSphere 1) := angleToHypSphere1 '' Ioo (-Real.pi * a) (Real.pi * a)
  have hC_eq : C = {θ : HypSphere 1 | Real.cos (Real.pi * a) <
      (θ : EuclideanSpace ℝ (Fin 2)) 0} := angleToHypSphere1_arc_eq_superlevel ha_pos ha1
  have hC_meas : MeasurableSet C := by
    rw [hC_eq]
    exact (isOpen_lt continuous_const
      ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val)).measurableSet
  have hC_mass : sphereMeasure 1 C = ENNReal.ofReal a := by
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [sphereMeasure_one_eq_map_angle, smul_apply, smul_eq_mul,
      Measure.map_apply continuous_angleToHypSphere1.measurable hC_meas,
      Measure.restrict_apply (continuous_angleToHypSphere1.measurable hC_meas),
      angleToHypSphere1_preimage_arc ha1, Real.volume_Ioo,
      show Real.pi * a - -Real.pi * a = 2 * Real.pi * a by ring,
      ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi), ← mul_assoc,
      ENNReal.inv_mul_cancel (by simp [hpi]) ENNReal.ofReal_ne_top, one_mul]
  have hP_sep : ∀ θ₁ ∈ C, ∀ θ₂ ∈ Cᶜ, P θ₂ ≤ P θ₁ := by
    intro θ₁ hθ₁ θ₂ hθ₂
    rw [hC_eq, mem_ofPred_eq] at hθ₁
    have hθ₂' : (θ₂ : EuclideanSpace ℝ (Fin 2)) 0 ≤ Real.cos (Real.pi * a) :=
      not_lt.mp (by rwa [hC_eq] at hθ₂)
    rw [hP_eval, hP_eval]
    refine inv_anti₀ (cosh_sub_sinh_mul_pos (abs_coord_zero_le_one θ₁)) ?_
    nlinarith [Real.sinh_nonneg_iff.mpr hh_nn]
  have hcmp : ∫ θ, P θ ∂ν' ≤ ∫ θ in C, P θ ∂(sphereMeasure 1) :=
    integral_le_integral_of_le_measure hν'_le hC_meas (hC_mass ▸ hν'_mass)
      (fun θ ↦ (poissonKernel_pos _ _ _).le)
      (hP_cont.integrable_of_hasCompactSupport (.of_compactSpace _)) hP_sep
  have hpi : 0 < Real.pi := Real.pi_pos
  have harc_int : ∫ θ in C, P θ ∂(sphereMeasure 1) =
      (1 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi * a), poissonKernel2D h φ := by
    rw [← integral_indicator hC_meas, sphereMeasure_one_eq_map_angle, integral_smul_measure,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi), smul_eq_mul,
      integral_map continuous_angleToHypSphere1.measurable.aemeasurable
        (hP_cont.aestronglyMeasurable.indicator hC_meas)]
    have hcomp_ind : ∫ φ, C.indicator P (angleToHypSphere1 φ)
        ∂(volume.restrict (Ioc (-Real.pi) Real.pi)) =
        ∫ φ in Ioo (-Real.pi * a) (Real.pi * a), poissonKernel2D h φ := by
      have heq_f : ∀ φ, C.indicator P (angleToHypSphere1 φ) =
          (angleToHypSphere1 ⁻¹' C).indicator (fun ψ ↦ poissonKernel2D h ψ) φ := fun φ ↦ by
        by_cases hφ : angleToHypSphere1 φ ∈ C
        · rw [indicator_of_mem hφ, indicator_of_mem (mem_preimage.mpr hφ), hP_eval,
            angleToHypSphere1_apply_zero, poissonKernel2D_def]
        · rw [indicator_of_notMem hφ,
            indicator_of_notMem (show φ ∉ angleToHypSphere1 ⁻¹' C from hφ)]
      simp_rw [heq_f]
      rw [integral_indicator (continuous_angleToHypSphere1.measurable hC_meas),
        Measure.restrict_restrict (continuous_angleToHypSphere1.measurable hC_meas),
        angleToHypSphere1_preimage_arc ha1]
    rw [hcomp_ind, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by nlinarith : -Real.pi * a ≤ Real.pi * a),
      show -Real.pi * a = -(Real.pi * a) by ring,
      ← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
        ((continuous_poissonKernel2D h).intervalIntegrable _ _)
        ((continuous_poissonKernel2D h).intervalIntegrable _ _)]
    have heven : ∫ φ in -(Real.pi * a)..0, poissonKernel2D h φ =
        ∫ φ in (0 : ℝ)..(Real.pi * a), poissonKernel2D h φ := by
      simpa [poissonKernel2D_neg_angle] using
        intervalIntegral.integral_comp_neg (f := poissonKernel2D h) (a := -(Real.pi * a)) (b := 0)
    rw [heven]; ring
  exact tan_le_exp_mul_tan_of_le_arc_integral ha0 ha1 hb0 (hν'_int.trans (hcmp.trans_eq harc_int))

/-- **Logarithmic form of the two-dimensional hyperbolic displacement estimate** on `HypSpace 1`. -/
theorem log_tan_div_tan_le_of_measure_le_visualMeasure (z : HypSpace 1) (γ : LorentzGroup 1)
    {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    {ν : Measure (HypSphere 1)} (hν_le : ν ≤ visualMeasure z)
    (hν_mass : (ν Set.univ).toReal ≤ a)
    (hν_int : b ≤ ∫ θ, poissonKernel z (γ⁻¹ • z) θ ∂ν) :
    Real.log (Real.tan (b * Real.pi / 2) / Real.tan (a * Real.pi / 2)) ≤ hypDist z (γ • z) := by
  have ⟨hb1, htan⟩ := tan_le_exp_mul_tan_of_measure_le_visualMeasure z γ ha0.le ha1 hb0.le
    hν_le hν_mass hν_int
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha_tan_pos : 0 < Real.tan (a * Real.pi / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by nlinarith)
  have hb_tan_pos : 0 < Real.tan (b * Real.pi / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by nlinarith)
  exact (Real.log_le_iff_le_exp (div_pos hb_tan_pos ha_tan_pos)).mpr
    ((div_le_iff₀ ha_tan_pos).mpr htan)

/-- **Upper half-plane form of `tan_le_exp_mul_tan_of_measure_le_visualMeasure`** via the
canonical isometric equivariant bridge `upperHalfPlaneEquivHypSpace1 : ℍ ≃ₜ HypSpace 1` and
`psl2RToLorentz1 : PSL(2, ℝ) →* LorentzGroup 1`. -/
theorem tan_le_exp_mul_tan_of_measure_le_visualMeasure_upperHalfPlane (z : ℍ) (γ : PSL(2, ℝ))
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b)
    {ν : Measure (HypSphere 1)}
    (hν_le : ν ≤ visualMeasure (upperHalfPlaneEquivHypSpace1 z))
    (hν_mass : (ν Set.univ).toReal ≤ a)
    (hν_int : b ≤ ∫ θ, poissonKernel (upperHalfPlaneEquivHypSpace1 z)
      (upperHalfPlaneEquivHypSpace1 (γ⁻¹ • z)) θ ∂ν) :
    b < 1 ∧ Real.tan (b * Real.pi / 2) ≤
      Real.exp (dist z (γ • z)) * Real.tan (a * Real.pi / 2) := by
  rw [← hypDist_upperHalfPlaneEquivHypSpace1, upperHalfPlaneEquivHypSpace1_smul]
  exact tan_le_exp_mul_tan_of_measure_le_visualMeasure (upperHalfPlaneEquivHypSpace1 z)
    (psl2RToLorentz1 γ) ha0 ha1 hb0 hν_le hν_mass
    (by simpa [upperHalfPlaneEquivHypSpace1_smul, map_inv] using hν_int)

/-- **Logarithmic upper half-plane form of the two-dimensional displacement estimate**. -/
theorem log_tan_div_tan_le_of_measure_le_visualMeasure_upperHalfPlane (z : ℍ) (γ : PSL(2, ℝ))
    {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    {ν : Measure (HypSphere 1)}
    (hν_le : ν ≤ visualMeasure (upperHalfPlaneEquivHypSpace1 z))
    (hν_mass : (ν Set.univ).toReal ≤ a)
    (hν_int : b ≤ ∫ θ, poissonKernel (upperHalfPlaneEquivHypSpace1 z)
      (upperHalfPlaneEquivHypSpace1 (γ⁻¹ • z)) θ ∂ν) :
    Real.log (Real.tan (b * Real.pi / 2) / Real.tan (a * Real.pi / 2)) ≤ dist z (γ • z) := by
  rw [← hypDist_upperHalfPlaneEquivHypSpace1, upperHalfPlaneEquivHypSpace1_smul]
  exact log_tan_div_tan_le_of_measure_le_visualMeasure (upperHalfPlaneEquivHypSpace1 z)
    (psl2RToLorentz1 γ) ha0 ha1 hb0 hν_le hν_mass
    (by simpa [upperHalfPlaneEquivHypSpace1_smul, map_inv] using hν_int)

end GeometricArcEstimate

end PaperLib.HyperbolicConformal

end
