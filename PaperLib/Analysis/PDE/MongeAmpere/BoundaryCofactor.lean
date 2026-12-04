module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import PaperLib.Analysis.PDE.MongeAmpere.BoundaryRegularity

import PaperLib.Analysis.PDE.MongeAmpere.GlobalBounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Calculus.FDeriv.Hessian.Piola
import TauCeti.Analysis.Calculus.Gradient

/-!
# Boundary Cofactor Geometry, Gauss Curvature Expansion, and Green–Piola Identities

standard Lean axioms Layer-3 boundary geometry, Green–Piola identities, boundary-normal `Lⁿ` to
interior `L∞`
bounds, tangential Hessian identities, and Gauss-curvature cofactor expansion on domains `Ω ⊆ ℝⁿ`.

## Main declarations

* `TauCeti.PDE.outwardUnitNormal`, `norm_outwardUnitNormal`, `boundaryGaussCurvature`,
  `boundaryGaussCurvature_ball`, `boundaryGaussCurvature_unitBall`,
  `boundaryGaussCurvature_unitBall_witness`, `green_piola_first_identity`,
  `green_piola_double_identity`, `inner_gradient_ge_neg_of_convexOn_eqOn_frontier`,
  `linfty_bound_of_boundary_normal_Ln`, `gradient_eq_normal_smul_of_eqOn_frontier`,
  `tangential_hessian_eq_of_eqOn_frontier`, `boundaryGaussCurvature_pos_on_frontier`,
  `normalCofactor_gaussCurvature_expansion`.
-/

public section

noncomputable section

open PaperLib.PDE
namespace TauCeti.PDE

open Filter InnerProductSpace Matrix MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient RealInnerProductSpace

/-! ### Section 1: Outward unit normal, boundary Gauss curvature, and unit-ball witness -/

section Definitions

/-- Outward unit normal vector field `‖∇ρ(x)‖⁻¹ • ∇ρ(x)` induced by a defining function `ρ`. -/
def outwardUnitNormal {n : ℕ} (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ‖∇ ρ x‖⁻¹ • ∇ ρ x

/-- Function-level unfolding of `TauCeti.PDE.outwardUnitNormal`. -/
theorem outwardUnitNormal_def {n : ℕ} (ρ : EuclideanSpace ℝ (Fin n) → ℝ) :
    outwardUnitNormal ρ = fun x ↦ ‖∇ ρ x‖⁻¹ • ∇ ρ x := by rfl

/-- Pointwise evaluation of `TauCeti.PDE.outwardUnitNormal`. -/
@[grind =] theorem outwardUnitNormal_apply {n : ℕ} (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    outwardUnitNormal ρ x = ‖∇ ρ x‖⁻¹ • ∇ ρ x := by rfl

/-- Wherever `∇ρ(x) ≠ 0`, `outwardUnitNormal ρ x` has unit Euclidean norm. -/
theorem norm_outwardUnitNormal {n : ℕ} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hρ : ∇ ρ x ≠ 0) :
    ‖outwardUnitNormal ρ x‖ = 1 := by
  have hpos : 0 < ‖∇ ρ x‖ := norm_pos_iff.mpr hρ
  rw [outwardUnitNormal_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

/-- Basis-independent boundary Gauss curvature of `{ρ = 0}` at `x`:
`K(x) = ‖∇ρ(x)‖^{-(n - 1)} (ν(x) ⬝ᵥ (cof(D²ρ(x)) *ᵥ ν(x)))`, `ν(x) = outwardUnitNormal ρ x`. -/
def boundaryGaussCurvature {n : ℕ} (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖∇ ρ x‖ ^ (-(n - 1 : ℤ)) *
    (WithLp.ofLp (outwardUnitNormal ρ x) ⬝ᵥ
      (mongeAmpereCofactor ρ x *ᵥ WithLp.ofLp (outwardUnitNormal ρ x)))

/-- Function-level unfolding of `TauCeti.PDE.boundaryGaussCurvature`. -/
theorem boundaryGaussCurvature_def {n : ℕ} (ρ : EuclideanSpace ℝ (Fin n) → ℝ) :
    boundaryGaussCurvature ρ = fun x ↦
      ‖∇ ρ x‖ ^ (-(n - 1 : ℤ)) *
        (WithLp.ofLp (outwardUnitNormal ρ x) ⬝ᵥ
          (mongeAmpereCofactor ρ x *ᵥ WithLp.ofLp (outwardUnitNormal ρ x))) := by rfl

/-- Pointwise evaluation of `TauCeti.PDE.boundaryGaussCurvature`. -/
@[grind =] theorem boundaryGaussCurvature_apply {n : ℕ} (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    boundaryGaussCurvature ρ x =
      ‖∇ ρ x‖ ^ (-(n - 1 : ℤ)) *
        (WithLp.ofLp (outwardUnitNormal ρ x) ⬝ᵥ
          (mongeAmpereCofactor ρ x *ᵥ WithLp.ofLp (outwardUnitNormal ρ x))) := by rfl

/-- On any sphere `frontier (ball x₀ R)` (`R > 0`), `ρ(y) = (‖y - x₀‖² - R²) / 2` has constant
boundary Gauss curvature `R^{-(n - 1)}`. -/
theorem boundaryGaussCurvature_ball {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier (ball x₀ R)) :
    boundaryGaussCurvature (fun y ↦ (‖y - x₀‖ ^ 2 - R ^ 2) / 2) x = R ^ (-(n - 1 : ℤ)) := by
  have hρ_eq : (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y - x₀‖ ^ 2 - R ^ 2) / 2) =
      mongeAmpereBowl 1 x₀ R := by funext y; simp [mongeAmpereBowl_apply]; ring
  have hnorm : ‖x - x₀‖ = R := by rwa [frontier_ball x₀ hR.ne', mem_sphere_iff_norm] at hx
  have hgrad : ∇ (mongeAmpereBowl 1 x₀ R) x = x - x₀ := by
    rw [mongeAmpereBowl_eq_mongeAmpereParaboloid, gradient_mongeAmpereParaboloid]; simp
  rw [hρ_eq, boundaryGaussCurvature_apply, outwardUnitNormal_apply, hgrad, hnorm,
    show mongeAmpereCofactor (mongeAmpereBowl 1 x₀ R) x = 1 by
      simp [mongeAmpereCofactor_mongeAmpereBowl], Matrix.one_mulVec]
  have h1 : ⟪R⁻¹ • (x - x₀), R⁻¹ • (x - x₀)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
      hnorm, inv_mul_cancel₀ hR.ne', one_pow]
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
  rw [h1, mul_one]

/-- Positive witness: on `frontier (ball 0 1) ⊆ ℝⁿ`, `ρ(y) = (‖y‖² - 1) / 2` has boundary Gauss
curvature identically equal to `1`. -/
theorem boundaryGaussCurvature_unitBall {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    boundaryGaussCurvature (fun y ↦ (‖y‖ ^ 2 - 1) / 2) x = 1 := by
  simpa using boundaryGaussCurvature_ball (0 : EuclideanSpace ℝ (Fin n)) one_pos hx

/-- Concrete non-vacuity witness on the unit sphere in `ℝⁿ` (`n ≥ 1`): at `e₀`,
`outwardUnitNormal ρ e₀ = e₀` and `boundaryGaussCurvature ρ e₀ = 1` for `ρ(y) = (‖y‖² - 1) / 2`. -/
theorem boundaryGaussCurvature_unitBall_witness {n : ℕ} (hn : 0 < n) :
    let ρ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (‖y‖ ^ 2 - 1) / 2
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    e₀ ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
      outwardUnitNormal ρ e₀ = e₀ ∧ boundaryGaussCurvature ρ e₀ = 1 := by
  intro ρ e₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₀_fr : e₀ ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm]; exact he₀_norm
  have hgrad : ∇ ρ e₀ = e₀ := by
    have hρ_eq : ρ = mongeAmpereBowl 1 (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      funext y; simp [ρ, mongeAmpereBowl_apply]; ring
    rw [hρ_eq, mongeAmpereBowl_eq_mongeAmpereParaboloid, gradient_mongeAmpereParaboloid]; simp
  refine ⟨he₀_fr, ?_, boundaryGaussCurvature_unitBall he₀_fr⟩
  rw [outwardUnitNormal_apply, hgrad, he₀_norm, inv_one, one_smul]

end Definitions

/-! ### Section 2: Green–Piola first and double integration-by-parts identities -/

section GreenPiola

/-- Coordinate divergence agrees with the Fréchet-derivative trace at differentiable points. -/
private lemma fderivDivergence_eq_trace_fderiv {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F x) :
    fderivDivergence F x =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ F x).toLinearMap := by
  rw [fderivDivergence_apply,
    LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hcomp : HasFDerivAt (fun y ↦ F y j) (pj.comp (fderiv ℝ F x)) x :=
    pj.hasFDerivAt.comp x hF.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, LinearMap.toMatrix_apply]
  simp [pj, EuclideanSpace.basisFun_apply]

/-- Product rule for `fderivDivergence`: `div(w • V) = ⟪∇w, V⟫ + w * div V`. -/
private lemma fderivDivergence_smul {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hw : DifferentiableAt ℝ w x) (hV : DifferentiableAt ℝ V x) :
    fderivDivergence (fun y ↦ w y • V y) x = ⟪∇ w x, V x⟫_ℝ + w x * fderivDivergence V x := by
  have hterm : ∀ j : Fin n,
      fderiv ℝ (fun y ↦ w y * V y j) x (EuclideanSpace.single j 1) =
        fderiv ℝ w x (EuclideanSpace.single j 1) * V x j +
          w x * fderiv ℝ (fun y ↦ V y j) x (EuclideanSpace.single j 1) := fun j ↦ by
    let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hVj : DifferentiableAt ℝ (fun y ↦ V y j) x := pj.differentiableAt.comp x hV
    rw [(hw.hasFDerivAt.fun_mul hVj.hasFDerivAt).fderiv]; simp; ring
  have hgrad_coord : ∀ j : Fin n, fderiv ℝ w x (EuclideanSpace.single j 1) = ∇ w x j := fun j ↦ by
    rw [(hw.hasGradientAt.hasFDerivAt).fderiv, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_single_right, one_mul]
    simp only [starRingEnd_apply, star_trivial]
  simp only [fderivDivergence_apply, PiLp.smul_apply, smul_eq_mul, hterm, Finset.sum_add_distrib,
    ← Finset.mul_sum, hgrad_coord, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- `C^m` smoothness of the entries of `mongeAmpereHessian u` when `u` is `C^{m + 2}`. -/
private lemma contDiff_mongeAmpereHessian_entry {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {m : ℕ} (hu : ContDiff ℝ (m + 2 : ℕ) u) (i j : Fin n) :
    ContDiff ℝ m (fun y ↦ mongeAmpereHessian u y i j) := by
  have hD2 : ContDiff ℝ m (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (m := (m + 1 : ℕ)) (by norm_cast)).fderiv_right (m := (m : ℕ)) (by norm_cast)
  simpa only [mongeAmpereHessian_apply] using
    (hD2.clm_apply contDiff_const).clm_apply contDiff_const

/-- `C¹` smoothness of each entry of `mongeAmpereCofactor u` for `u ∈ C³(ℝⁿ)`. -/
private lemma contDiff_mongeAmpereCofactor_entry {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 3 u) (i j : Fin n) :
    ContDiff ℝ 1 (fun y ↦ mongeAmpereCofactor u y i j) := by
  simp_rw [mongeAmpereCofactor_apply, Matrix.adjugate_apply, Matrix.det_apply']
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun k _ ↦ ?_)
  by_cases hσ : σ k = j
  · simp_rw [hσ, Matrix.updateRow_self]; exact contDiff_const
  · simp_rw [Matrix.updateRow_ne hσ]
    exact contDiff_mongeAmpereHessian_entry (m := 1) (by simpa using hu) (σ k) k

/-- `C^m` (`m ≤ 1`) regularity of `y ↦ (mongeAmpereCofactor u y).toEuclideanLin (∇ v y)`. -/
private lemma contDiff_cofactor_mul_gradient {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ} {m : ℕ}
    (hm : m ≤ 1) (hu : ContDiff ℝ 3 u) (hv : ContDiff ℝ (m + 1 : ℕ) v) :
    ContDiff ℝ m (fun y ↦ (mongeAmpereCofactor u y).toEuclideanLin (∇ v y)) := by
  have hgv : ContDiff ℝ m (∇ v) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
      (hv.fderiv_right (m := m) (by norm_cast))
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  have hcoords : ContDiff ℝ m
      (fun y (i : Fin n) ↦ ∑ j : Fin n, mongeAmpereCofactor u y i j * ∇ v y j) := by
    refine contDiff_pi.mpr fun i ↦ ContDiff.sum fun j _ ↦ ?_
    let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
    exact ((contDiff_mongeAmpereCofactor_entry hu i j).of_le (by exact_mod_cast hm)).mul
      (pj.contDiff.comp hgv)
  have heq : (fun y ↦ (mongeAmpereCofactor u y).toEuclideanLin (∇ v y)) =
      fun y ↦ e.symm (fun i ↦ ∑ j : Fin n, mongeAmpereCofactor u y i j * ∇ v y j) := by
    funext y; ext i
    simp [e, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [heq]; exact e.symm.contDiff.comp hcoords

/-- Matrix representation of `TauCeti.hessianOperator f y` equals `mongeAmpereHessian f y`. -/
private lemma toMatrix_hessianOperator_eq_mongeAmpereHessian {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f y) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (TauCeti.hessianOperator f y).toLinearMap =
      mongeAmpereHessian f y := by
  ext i j
  rw [(EuclideanSpace.basisFun (Fin n) ℝ).toMatrix_hessianOperator_apply, mongeAmpereHessian_apply]
  simp only [EuclideanSpace.basisFun_apply]
  exact hf.isSymmSndFDerivAt (by norm_num) _ _

/-- Pointwise Piola identity: `div((cof D²u) ∇v) = tr((cof D²u) (D²v))`. -/
private lemma fderivDivergence_cofactor_gradient {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 3 u) (hv : ContDiff ℝ 2 v) (x : EuclideanSpace ℝ (Fin n)) :
    fderivDivergence (fun y ↦ (mongeAmpereCofactor u y).toEuclideanLin (∇ v y)) x =
      (mongeAmpereCofactor u x * mongeAmpereHessian v x).trace := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hpiola := b.trace_fderiv_adjugate_hessianOperator_gradient
    (hu.contDiffAt (x := x)) (hv.contDiffAt (x := x))
  have hfun : (fun y ↦ Matrix.toLin b.toBasis b.toBasis
      (LinearMap.toMatrix b.toBasis b.toBasis (TauCeti.hessianOperator u y).toLinearMap).adjugate
      (∇ v y)) = fun y ↦ (mongeAmpereCofactor u y).toEuclideanLin (∇ v y) := by
    funext y; ext i
    rw [toMatrix_hessianOperator_eq_mongeAmpereHessian ((hu.of_le (by norm_num)).contDiffAt)]
    simp [b, mongeAmpereCofactor_def, Matrix.toLin_apply, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [fderivDivergence_eq_trace_fderiv
    ((contDiff_cofactor_mul_gradient le_rfl hu (by simpa using hv)).differentiable one_ne_zero x),
    ← hfun, hpiola,
    toMatrix_hessianOperator_eq_mongeAmpereHessian ((hu.of_le (by norm_num)).contDiffAt),
    toMatrix_hessianOperator_eq_mongeAmpereHessian (hv.contDiffAt), mongeAmpereCofactor_def]

/-- Symmetry of `(mongeAmpereCofactor u x).toEuclideanLin` in the Euclidean inner product. -/
private lemma inner_cofactor_toEuclideanLin_comm {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x)
    (a b : EuclideanSpace ℝ (Fin n)) :
    ⟪(mongeAmpereCofactor u x).toEuclideanLin a, b⟫_ℝ =
      ⟪(mongeAmpereCofactor u x).toEuclideanLin b, a⟫_ℝ := by
  have hsym := mongeAmpereCofactor_isSymm hu
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : mongeAmpereCofactor u x j i = mongeAmpereCofactor u x i j := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsym.eq i) j
  rw [hij]; ring

/-- Green–Piola first integration-by-parts identity for `mongeAmpereCofactor u`:
`∫_Ω w tr((cof D²u) D²v) = ∫_{∂Ω} w ⟪(cof D²u) ∇v, ν⟫ dσ - ∫_Ω ⟪(cof D²u) ∇w, ∇v⟫`. -/
theorem green_piola_first_identity {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {D : GaussGreenBundle n} {u w v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩb : Bornology.IsBounded Ω) (hD : IsGaussGreenBoundaryDomain Ω D)
    (hu : ContDiff ℝ 3 u) (hw : ContDiff ℝ 1 w) (hv : ContDiff ℝ 2 v) :
    ∫ x in Ω, w x * (mongeAmpereCofactor u x * mongeAmpereHessian v x).trace =
      ∫ y in frontier Ω,
          w y * ⟪(mongeAmpereCofactor u y).toEuclideanLin (∇ v y), D.outwardNormal y⟫_ℝ
            ∂D.boundaryMeasure -
        ∫ x in Ω, ⟪(mongeAmpereCofactor u x).toEuclideanLin (∇ w x), ∇ v x⟫_ℝ := by
  let V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ (mongeAmpereCofactor u y).toEuclideanLin (∇ v y)
  have hV : ContDiff ℝ 1 V := contDiff_cofactor_mul_gradient le_rfl hu (by simpa using hv)
  obtain ⟨-, -, hGG⟩ := (isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.2.2.2.2 _ (hw.smul hV)
  have hdiv : ∀ x, fderivDivergence (fun y ↦ w y • V y) x =
      w x * (mongeAmpereCofactor u x * mongeAmpereHessian v x).trace +
        ⟪(mongeAmpereCofactor u x).toEuclideanLin (∇ w x), ∇ v x⟫_ℝ := fun x ↦ by
    rw [fderivDivergence_smul (hw.differentiable one_ne_zero x) (hV.differentiable one_ne_zero x),
      fderivDivergence_cofactor_gradient hu hv x]
    dsimp only [V]
    rw [real_inner_comm _ (∇ w x),
      inner_cofactor_toEuclideanLin_comm ((hu.of_le (by norm_num)).contDiffAt), add_comm]
  have hcont_tr : Continuous
      (fun x ↦ w x * (mongeAmpereCofactor u x * mongeAmpereHessian v x).trace) := by
    refine hw.continuous.mul ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (contDiff_mongeAmpereCofactor_entry hu i j).continuous.mul
        (contDiff_mongeAmpereHessian_entry (m := 0) (by simpa using hv) j i).continuous
  have hcont_in : Continuous
      (fun x ↦ ⟪(mongeAmpereCofactor u x).toEuclideanLin (∇ w x), ∇ v x⟫_ℝ) :=
    (contDiff_cofactor_mul_gradient (m := 0) (Nat.zero_le 1) hu
        (by simpa using hw)).continuous.inner
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
        ((hv.of_le one_le_two).continuous_fderiv one_ne_zero))
  have hlhs : ∫ x in Ω, fderivDivergence (fun y ↦ w y • V y) x =
      (∫ x in Ω, w x * (mongeAmpereCofactor u x * mongeAmpereHessian v x).trace) +
        ∫ x in Ω, ⟪(mongeAmpereCofactor u x).toEuclideanLin (∇ w x), ∇ v x⟫_ℝ := by
    rw [← integral_add
      ((hcont_tr.continuousOn.integrableOn_compact hΩb.isCompact_closure).mono_set subset_closure)
      ((hcont_in.continuousOn.integrableOn_compact hΩb.isCompact_closure).mono_set subset_closure)]
    exact integral_congr_ae (Eventually.of_forall hdiv)
  have hrhs : ∫ y in frontier Ω, ⟪w y • V y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure =
      ∫ y in frontier Ω, w y * ⟪V y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure :=
    integral_congr_ae (Eventually.of_forall fun y ↦ real_inner_smul_left _ _ _)
  change ∫ x in Ω, fderivDivergence (fun y ↦ w y • V y) x =
      ∫ y in frontier Ω, ⟪w y • V y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure at hGG
  rw [hlhs, hrhs] at hGG; linarith

/-- Green–Piola double integration-by-parts identity: for `v = 0` and purely normal gradient
`∇v = ⟪∇v, ν⟫ • ν` on `frontier Ω`,
`∫_Ω w tr((cof D²u) D²v) = ∫_{∂Ω} w (ν ⬝ᵥ (cof(D²u) *ᵥ ν)) ⟪∇v, ν⟫ dσ + ∫_Ω (ℒ_{cof D²u,0,0} w) v`.
-/
theorem green_piola_double_identity {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {D : GaussGreenBundle n} {u w v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩb : Bornology.IsBounded Ω) (hD : IsGaussGreenBoundaryDomain Ω D)
    (hu : ContDiff ℝ 3 u) (hw : ContDiff ℝ 2 w) (hv : ContDiff ℝ 2 v)
    (hv0 : Set.EqOn v 0 (frontier Ω))
    (hgrad_v : ∀ y ∈ frontier Ω, ∇ v y = ⟪∇ v y, D.outwardNormal y⟫_ℝ • D.outwardNormal y) :
    ∫ x in Ω, w x * (mongeAmpereCofactor u x * mongeAmpereHessian v x).trace =
      ∫ y in frontier Ω,
          w y * (WithLp.ofLp (D.outwardNormal y) ⬝ᵥ
              (mongeAmpereCofactor u y *ᵥ WithLp.ofLp (D.outwardNormal y))) *
            ⟪∇ v y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure +
        ∫ x in Ω, nonDivergenceOp (mongeAmpereCofactor u) 0 0 w x * v x := by
  have h1 := green_piola_first_identity hΩb hD hu (hw.of_le one_le_two) hv
  have h2 := green_piola_first_identity hΩb hD hu (hv.of_le one_le_two) hw
  have hbdr_zero : ∫ y in frontier Ω,
      v y * ⟪(mongeAmpereCofactor u y).toEuclideanLin (∇ w y), D.outwardNormal y⟫_ℝ
        ∂D.boundaryMeasure = 0 := by
    rw [setIntegral_congr_fun (g := fun _ ↦ (0 : ℝ)) isClosed_frontier.measurableSet
      (fun y hy ↦ by have hv_y : v y = 0 := hv0 hy; simp [hv_y]), integral_zero]
  have hsym_in : ∫ x in Ω, ⟪(mongeAmpereCofactor u x).toEuclideanLin (∇ v x), ∇ w x⟫_ℝ =
      ∫ x in Ω, ⟪(mongeAmpereCofactor u x).toEuclideanLin (∇ w x), ∇ v x⟫_ℝ :=
    integral_congr_ae (Eventually.of_forall fun x ↦
      inner_cofactor_toEuclideanLin_comm ((hu.of_le (by norm_num)).contDiffAt) (∇ v x) (∇ w x))
  have hnondiv : ∫ x in Ω, v x * (mongeAmpereCofactor u x * mongeAmpereHessian w x).trace =
      ∫ x in Ω, nonDivergenceOp (mongeAmpereCofactor u) 0 0 w x * v x := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have htr : (mongeAmpereCofactor u x * mongeAmpereHessian w x).trace =
        nonDivergenceOp (mongeAmpereCofactor u) 0 0 w x := by
      have hsym_w := mongeAmpereHessian_isSymm (hw.contDiffAt (x := x))
      rw [nonDivergenceOp_apply]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Pi.zero_apply, map_zero,
        zero_mul, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hji : mongeAmpereHessian w x j i = mongeAmpereHessian w x i j := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hsym_w.eq i) j
      rw [hji, mongeAmpereHessian_apply]
    dsimp only; rw [htr, mul_comm]
  have hbdr_eq : ∫ y in frontier Ω,
        w y * ⟪(mongeAmpereCofactor u y).toEuclideanLin (∇ v y), D.outwardNormal y⟫_ℝ
          ∂D.boundaryMeasure =
      ∫ y in frontier Ω,
        w y * (WithLp.ofLp (D.outwardNormal y) ⬝ᵥ
            (mongeAmpereCofactor u y *ᵥ WithLp.ofLp (D.outwardNormal y))) *
          ⟪∇ v y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure := by
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun y hy ↦ ?_
    have hdot : ⟪(mongeAmpereCofactor u y).toEuclideanLin (D.outwardNormal y),
        D.outwardNormal y⟫_ℝ = WithLp.ofLp (D.outwardNormal y) ⬝ᵥ
          (mongeAmpereCofactor u y *ᵥ WithLp.ofLp (D.outwardNormal y)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply]
    conv_lhs => rw [hgrad_v y hy]
    rw [map_smul, real_inner_smul_left, hdot]; ring
  linarith [h1, h2, hbdr_zero, hsym_in, hnondiv, hbdr_eq]

end GreenPiola

/-! ### Section 3: Boundary normal lower bound and `L∞`-by-boundary-`Lⁿ` estimate -/

section BoundaryNormalBounds

/-- A sublevel domain `{x ∈ W | ρ x < 0}` of a continuous defining function on `W ⊇ closure Ω`
is open. -/
private lemma isOpen_of_definingFn {n : ℕ} {Ω W : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hW : IsOpen W) (hclW : closure Ω ⊆ W)
    (hρ : ContinuousOn ρ W) (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0) : IsOpen Ω := by
  have heq : Ω = W ∩ ρ ⁻¹' Iio 0 := by
    ext x
    exact ⟨fun hx ↦ ⟨hclW (subset_closure hx), (hsign x (hclW (subset_closure hx))).mp hx⟩,
      fun ⟨hxW, hneg⟩ ↦ (hsign x hxW).mpr hneg⟩
  rw [heq]; exact hρ.isOpen_inter_preimage hW isOpen_Iio

/-- Continuity on `closure Ω` extends `ConvexOn ℝ Ω u` to `ConvexOn ℝ (closure Ω) u`. -/
private lemma convexOn_closure_of_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {u : E → ℝ} (hu_conv : ConvexOn ℝ Ω u) (hu_cont : ContinuousOn u (closure Ω)) :
    ConvexOn ℝ (closure Ω) u := by
  refine ⟨hu_conv.1.closure, fun x hx y hy a b ha hb hab ↦ ?_⟩
  obtain ⟨sx, hsxΩ, hsx⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨sy, hsyΩ, hsy⟩ := mem_closure_iff_seq_limit.mp hy
  have hto : ∀ {z : E} {s : ℕ → E}, (∀ k, s k ∈ Ω) → Tendsto s atTop (𝓝 z) →
      Tendsto s atTop (𝓝[closure Ω] z) := fun hs ht ↦
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht
      (Eventually.of_forall fun k ↦ subset_closure (hs k))
  have hcomb := hto (fun k ↦ hu_conv.1 (hsxΩ k) (hsyΩ k) ha hb hab)
    ((tendsto_const_nhds.smul hsx).add (tendsto_const_nhds.smul hsy))
  simpa only [smul_eq_mul] using le_of_tendsto_of_tendsto
    ((hu_cont _ (hu_conv.1.closure hx hy ha hb hab)).tendsto.comp hcomb)
    ((tendsto_const_nhds.mul ((hu_cont x hx).tendsto.comp (hto hsxΩ hsx))).add
      (tendsto_const_nhds.mul ((hu_cont y hy).tendsto.comp (hto hsyΩ hsy))))
    (Eventually.of_forall fun k ↦ hu_conv.2 (hsxΩ k) (hsyΩ k) ha hb hab)

/-- If `ρ ∈ C¹(W)` defines `Ω = {x ∈ W | ρ x < 0}` and `ρ(p) = 0`, `⟪∇ρ(p), ν⟫ > 0`, then for
every `ε > 0` there is `r ∈ (0, ε)` with `p - r • ν ∈ Ω`. -/
private lemma exists_interior_ray_point {n : ℕ} {Ω W : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {p ν : EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    (hW : IsOpen W) (hρ : ContDiffOn ℝ 1 ρ W) (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hpW : p ∈ W) (hp0 : ρ p = 0) (hpos : 0 < ⟪∇ ρ p, ν⟫_ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ p - r • ν ∈ Ω := by
  have hρd := ((hρ.contDiffAt (hW.mem_nhds hpW)).differentiableAt one_ne_zero).hasGradientAt
  have hray : HasDerivAt (fun r : ℝ ↦ ρ (p - r • ν)) (-⟪∇ ρ p, ν⟫_ℝ) 0 := by
    have hl : HasDerivAt (fun r : ℝ ↦ p - r • ν) (-ν) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) p).fun_sub ((hasDerivAt_id' (0 : ℝ)).smul_const ν)
    refine (hρd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).congr_deriv ?_
    rw [InnerProductSpace.toDual_apply_apply, inner_neg_right]
  have hlim : Tendsto (fun r : ℝ ↦ r⁻¹ * (ρ (p - r • ν) - ρ p))
      (𝓝[>] 0) (𝓝 (-⟪∇ ρ p, ν⟫_ℝ)) := by
    simpa [slope_def_field, div_eq_inv_mul] using hray.tendsto_slope_zero_right
  have hev1 : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hev2 : ∀ᶠ r : ℝ in 𝓝[>] 0, r < ε := nhdsWithin_le_nhds (Iio_mem_nhds hε)
  have hevW : ∀ᶠ r : ℝ in 𝓝[>] 0, p - r • ν ∈ W :=
    ((continuous_const.sub (continuous_id.smul continuous_const)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).eventually (by simpa using hW.mem_nhds hpW)
  obtain ⟨r, hr0, hrε, hrW, hrneg⟩ :=
    (hev1.and (hev2.and (hevW.and (hlim.eventually (Iio_mem_nhds (neg_lt_zero.mpr hpos)))))).exists
  rw [hp0, sub_zero] at hrneg
  exact ⟨r, hr0, hrε, (hsign _ hrW).mpr
    ((mul_neg_iff.mp hrneg).resolve_right fun h ↦ (inv_pos.mpr hr0).not_gt h.1).2⟩

/-- Boundary normal-derivative lower bound for convex `C¹` functions agreeing with `φ ∈ C¹(W)` on
`frontier Ω`: if `‖∇φ‖ ≤ Mφ1` on `closure Ω`, then `-Mφ1 ≤ ⟪∇u(y), ν(y)⟫` for all `y ∈ frontier Ω`.
-/
theorem inner_gradient_ge_neg_of_convexOn_eqOn_frontier {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ u φ : EuclideanSpace ℝ (Fin n) → ℝ} {Mφ1 : ℝ}
    (hbdd : Bornology.IsBounded Ω) (hW : IsOpen W) (hclW : closure Ω ⊆ W)
    (hρ : ContDiffOn ℝ 1 ρ W) (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfr : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    (hu_cd : ContDiffOn ℝ 1 u W) (hu_conv : ConvexOn ℝ Ω u)
    (hφ_cd : ContDiffOn ℝ 1 φ W) (huφ : Set.EqOn u φ (frontier Ω))
    (hφ_grad : ∀ x ∈ closure Ω, ‖∇ φ x‖ ≤ Mφ1) :
    ∀ y ∈ frontier Ω, -Mφ1 ≤ ⟪∇ u y, outwardUnitNormal ρ y⟫_ℝ := by
  have hopen : IsOpen Ω := isOpen_of_definingFn hW hclW hρ.continuousOn hsign
  have hu_cl : ConvexOn ℝ (closure Ω) u :=
    convexOn_closure_of_continuousOn hu_conv (hu_cd.continuousOn.mono hclW)
  intro y hy
  set ν := outwardUnitNormal ρ y
  have hgp : 0 < ‖∇ ρ y‖ := norm_pos_iff.mpr (hfr y hy).2
  have hν_norm : ‖ν‖ = 1 := norm_outwardUnitNormal (hfr y hy).2
  have hν_in : 0 < ⟪∇ ρ y, ν⟫_ℝ := by
    simp only [ν, outwardUnitNormal_apply, inner_smul_right, real_inner_self_eq_norm_sq, sq]
    have : ‖∇ ρ y‖⁻¹ * (‖∇ ρ y‖ * ‖∇ ρ y‖) = ‖∇ ρ y‖ := by field_simp [hgp.ne']
    linarith
  obtain ⟨r, hr0, _, hrin⟩ :=
    exists_interior_ray_point hW hρ hsign (hclW hy.1) (hfr y hy).1 hν_in one_pos
  set S : Set ℝ := {t : ℝ | 0 < t ∧ y - t • ν ∈ Ω}
  have hSbdd : BddAbove S := ⟨diam (closure Ω), fun t ht ↦ by
    simpa [dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, hν_norm] using
      dist_le_diam_of_mem hbdd.closure hy.1 (subset_closure ht.2)⟩
  set L : ℝ := sSup S
  have hLpos : 0 < L := hr0.trans_le (le_csSup hSbdd ⟨hr0, hrin⟩)
  set x₁ : EuclideanSpace ℝ (Fin n) := y - L • ν
  have hx₁_cl : x₁ ∈ closure Ω := by
    rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨t, htS, htL⟩ := exists_lt_of_lt_csSup (⟨r, hr0, hrin⟩ : S.Nonempty) (sub_lt_self L hε)
    refine ⟨y - t • ν, htS.2, ?_⟩
    rw [dist_eq_norm,
      show x₁ - (y - t • ν) = -(L - t) • ν by simp only [x₁, sub_smul, neg_smul]; abel,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sub_nonneg.mpr (le_csSup hSbdd htS)),
      hν_norm, mul_one]; linarith
  have hx₁_fr : x₁ ∈ frontier Ω := ⟨hx₁_cl, by
    rw [hopen.interior_eq]; intro hx₁_in
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x₁ hx₁_in
    have hmem : y - (L + δ / 2) • ν ∈ Ω := hball (by
      rw [mem_ball, dist_eq_norm,
        show (y - (L + δ / 2) • ν) - x₁ = -(δ / 2) • ν by simp only [x₁, add_smul, neg_smul]; abel,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hδ), hν_norm, mul_one]; linarith)
    linarith [le_csSup hSbdd ⟨by linarith, hmem⟩]⟩
  have hsupp : ⟪∇ u y, x₁ - y⟫_ℝ ≤ u x₁ - u y := by
    have hud :=
      ((hu_cd.contDiffAt (hW.mem_nhds (hclW hy.1))).differentiableAt one_ne_zero).hasGradientAt
    have hgd : HasDerivAt (fun t : ℝ ↦ u (y + t • (x₁ - y))) ⟪∇ u y, x₁ - y⟫_ℝ 0 := by
      have hl : HasDerivAt (fun t : ℝ ↦ y + t • (x₁ - y)) (x₁ - y) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) y).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const _)
      simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        hud.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
    refine le_of_tendsto (by simpa [slope_def_field, div_eq_inv_mul] using
      hgd.tendsto_slope_zero_right) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hc := hu_cl.2 hy.1 hx₁_cl (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    simp only [smul_eq_mul] at hc
    rw [show y + t • (x₁ - y) = (1 - t) • y + t • x₁ by module, inv_mul_le_iff₀ ht.1]; linarith
  have hφ_lip : |φ x₁ - φ y| ≤ Mφ1 * ‖x₁ - y‖ := by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ (hφ_cd.contDiffAt (hW.mem_nhds (hclW hz))).differentiableAt one_ne_zero)
      (fun z hz ↦ by
        rw [show ‖fderiv ℝ φ z‖ = ‖∇ φ z‖ by rw [gradient, LinearIsometryEquiv.norm_map]]
        exact hφ_grad z hz)
      hu_conv.1.closure hy.1 hx₁_cl
  rw [show x₁ - y = (-L) • ν by simp [x₁], real_inner_smul_right, huφ hx₁_fr, huφ hy] at hsupp
  rw [show x₁ - y = (-L) • ν by simp [x₁], norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hLpos,
    hν_norm, mul_one] at hφ_lip
  nlinarith [(abs_le.mp hφ_lip).2]

/-- Finite-measure Hölder inequality `∫_s f dσ ≤ σ(s)^{(n-1)/n} (∫_s f^n dσ)^{1/n}` for `n ≥ 2`. -/
private lemma setIntegral_le_rpow_of_nonneg {α : Type*} [MeasurableSpace α] {σ : Measure α}
    {s : Set α} {f : α → ℝ} {n : ℕ} (hn : 2 ≤ n) (hσ : σ s ≠ ⊤)
    (hf_meas : AEStronglyMeasurable f (σ.restrict s)) (hf_nn : ∀ x, 0 ≤ f x)
    (hfn_int : IntegrableOn (fun x ↦ f x ^ n) s σ) :
    ∫ x in s, f x ∂σ ≤
      (σ s).toReal ^ (((n : ℝ) - 1) / n) * (∫ x in s, f x ^ n ∂σ) ^ ((n : ℝ)⁻¹) := by
  have : IsFiniteMeasure (σ.restrict s) := ⟨by rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set p : ℝ := (n : ℝ); set q : ℝ := (n : ℝ) / ((n : ℝ) - 1)
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr
    ⟨by dsimp only [p]; exact_mod_cast (show 1 < n by omega),
      by dsimp only [p, q]; field_simp [hn_pos.ne']; ring⟩
  have hmem : MemLp f (ENNReal.ofReal p) (σ.restrict s) := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (ENNReal.ofReal_pos.mpr hn_pos).ne' ENNReal.ofReal_ne_top hf_meas,
      ENNReal.toReal_ofReal hn_pos.le]
    have hfin : ∫⁻ x in s, ENNReal.ofReal (f x ^ n) ∂σ < (⊤ : ℝ≥0∞) := by
      have hfi := hfn_int.hasFiniteIntegral; rw [hasFiniteIntegral_iff_eNorm] at hfi
      exact (lintegral_mono_ae (Eventually.of_forall fun x ↦ by
        rw [Real.eNorm_eq_ofReal (pow_nonneg (hf_nn x) n)])).trans_lt hfi
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity)
      ((lintegral_mono_ae (Eventually.of_forall fun x ↦ by
        rw [Real.eNorm_eq_ofReal (hf_nn x), ENNReal.ofReal_rpow_of_nonneg (hf_nn x) hn_pos.le,
          Real.rpow_natCast])).trans_lt hfin).ne
  have hh := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall hf_nn) (Eventually.of_forall fun _ ↦ zero_le_one) hmem (memLp_const 1)
  simp only [Measure.real, q, p, Real.rpow_natCast, Real.one_rpow, setIntegral_const, smul_eq_mul,
    mul_one, one_div, inv_div] at hh
  simpa only [mul_comm] using hh

/-- Divergence identity `div(((1/2) ‖y - x₀‖²) ∇u - u (y - x₀)) = (1/2) ‖y - x₀‖² tr(D²u) - n u`. -/
private lemma fderivDivergence_quadratic_flux {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (x₀ y : EuclideanSpace ℝ (Fin n)) :
    fderivDivergence (fun z ↦ ((1 / 2 : ℝ) * ‖z - x₀‖ ^ 2) • ∇ u z - u z • (z - x₀)) y =
      (1 / 2 : ℝ) * ‖y - x₀‖ ^ 2 * (mongeAmpereHessian u y).trace - (n : ℝ) * u y := by
  have hgu_cd : ContDiff ℝ 1 (∇ u) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
      (hu.fderiv_right (m := 1) (by norm_num))
  have hq_eq : (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z - x₀‖ ^ 2) =
      mongeAmpereParaboloid 1 x₀ 0 0 := by funext z; simp [mongeAmpereParaboloid_apply]
  have hq_diff : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z - x₀‖ ^ 2)
      y := by
    rw [hq_eq]
    exact ((contDiff_mongeAmpereParaboloid 1 x₀ 0 0).of_le le_top).differentiable one_ne_zero y
  have hq_grad : ∇ (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z - x₀‖ ^ 2) y = y - x₀ := by
    rw [hq_eq, gradient_mongeAmpereParaboloid]; simp
  have hsub_diff : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ z - x₀) y :=
    (differentiableAt_id (x := y)).fun_sub (differentiableAt_const x₀)
  have hdiv_lin : fderivDivergence (fun z : EuclideanSpace ℝ (Fin n) ↦ z - x₀) y = (n : ℝ) := by
    rw [fderivDivergence_apply]
    have hterm : ∀ j : Fin n,
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ (z - x₀) j) y
          (EuclideanSpace.single j 1) = 1 := fun j ↦ by
      let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
      have hfj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (z - x₀) j) pj y := by
        simpa [pj, Function.comp_def] using
          pj.hasFDerivAt.comp y ((hasFDerivAt_id y).fun_sub (hasFDerivAt_const x₀ y))
      rw [hfj.fderiv]; simp [pj]
    exact (Finset.sum_congr rfl fun j _ ↦ hterm j).trans (by simp)
  have hdiv_gu : fderivDivergence (∇ u) y = (mongeAmpereHessian u y).trace := by
    rw [fderivDivergence_apply, Matrix.trace]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hfj : HasFDerivAt (fun z ↦ ∇ u z j) (pj.comp (fderiv ℝ (∇ u) y)) y :=
      pj.hasFDerivAt.comp y (hgu_cd.differentiable one_ne_zero y).hasFDerivAt
    rw [hfj.fderiv, ContinuousLinearMap.comp_apply, Matrix.diag_apply, mongeAmpereHessian_apply,
      ← TauCeti.inner_hessianOperator_left, ← TauCeti.fderiv_gradient]
    simp [pj, EuclideanSpace.inner_single_right]
  have hsub_d : fderivDivergence
        (fun z ↦ ((1 / 2 : ℝ) * ‖z - x₀‖ ^ 2) • ∇ u z - u z • (z - x₀)) y =
      fderivDivergence (fun z ↦ ((1 / 2 : ℝ) * ‖z - x₀‖ ^ 2) • ∇ u z) y -
        fderivDivergence (fun z ↦ u z • (z - x₀)) y := by
    simp only [fderivDivergence_apply, PiLp.sub_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hd1 : DifferentiableAt ℝ (fun z ↦ (((1 / 2 : ℝ) * ‖z - x₀‖ ^ 2) • ∇ u z) j) y :=
      pj.differentiableAt.comp y (hq_diff.smul (hgu_cd.differentiable one_ne_zero y))
    have hd2 : DifferentiableAt ℝ (fun z ↦ (u z • (z - x₀)) j) y :=
      pj.differentiableAt.comp y
        (((hu.of_le one_le_two).differentiable one_ne_zero y).smul hsub_diff)
    rw [fderiv_fun_sub hd1 hd2, sub_apply]
  rw [hsub_d, fderivDivergence_smul hq_diff (hgu_cd.differentiable one_ne_zero y),
    fderivDivergence_smul ((hu.of_le one_le_two).differentiable one_ne_zero y) hsub_diff,
    hq_grad, hdiv_gu, hdiv_lin, real_inner_comm (y - x₀)]; ring

/-- Convexity Harnack lower bound on an interior half-ball `ball x₀ (r₀/2)`. -/
private lemma convex_harnack_halfBall {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ x : EuclideanSpace ℝ (Fin n)} {r₀ Mφ : ℝ}
    (hbdd : Bornology.IsBounded Ω) (hr₀ : 0 < r₀) (hball : ball x₀ r₀ ⊆ Ω)
    (hu_conv : ConvexOn ℝ Ω u) (hu_le : ∀ z ∈ Ω, u z ≤ Mφ) (hx : x ∈ Ω) :
    ∀ z ∈ ball x₀ (r₀ / 2), ((r₀ / 4) / (diam Ω + r₀ / 4)) * (Mφ - u x) ≤ Mφ - u z := by
  intro z hz
  have hzx : ‖z - x‖ ≤ diam Ω := by
    rw [← dist_eq_norm]
    exact dist_le_diam_of_mem hbdd (hball (ball_subset_ball (by linarith) hz)) hx
  by_cases hxz : z = x
  · subst hxz
    have hc₀_le : (r₀ / 4) / (diam Ω + r₀ / 4) ≤ 1 :=
      (div_le_one (by linarith [diam_nonneg (s := Ω)])).mpr (by linarith [diam_nonneg (s := Ω)])
    nlinarith [hu_le z hx]
  · have hdist_pos : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
    let r : ℝ := r₀ / 4; let w := z + (r / ‖z - x‖) • (z - x)
    have hwΩ : w ∈ Ω := hball (by
      rw [mem_ball] at hz ⊢
      have hdwz : dist w z = r₀ / 4 := by
        rw [dist_eq_norm, show w - z = (r / ‖z - x‖) • (z - x) by simp [w], norm_smul,
          Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hdist_pos.ne']
      linarith [dist_triangle w z x₀])
    let a : ℝ := r / (‖z - x‖ + r); let b : ℝ := ‖z - x‖ / (‖z - x‖ + r)
    have hden : 0 < ‖z - x‖ + r := by positivity
    have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hden.ne']; ring
    have hz_comb : a • x + b • w = z := by
      have h1 : b * (r / ‖z - x‖) = a := by dsimp only [a, b]; field_simp [hdist_pos.ne', hden.ne']
      calc a • x + b • w = a • x + b • z + (b * (r / ‖z - x‖)) • (z - x) := by
            simp only [w, smul_add, smul_smul, add_assoc]
        _ = (a + b) • z := by rw [h1, smul_sub, add_smul]; abel
        _ = z := by rw [hab, one_smul]
    have hc := hu_conv.2 hx hwΩ (by positivity) (by positivity) hab
    rw [hz_comb, smul_eq_mul, smul_eq_mul] at hc
    have ha_ge : (r₀ / 4) / (diam Ω + r₀ / 4) ≤ a :=
      div_le_div_of_nonneg_left (by positivity) hden (by dsimp only [r]; linarith)
    have hM : Mφ = a * Mφ + b * Mφ := by linear_combination Mφ * hab.symm
    have hstep : a * (Mφ - u x) ≤ Mφ - u z := by
      have hb_nn : 0 ≤ b := by positivity
      nlinarith [hu_le w hwΩ]
    exact (mul_le_mul_of_nonneg_right ha_ge (sub_nonneg.mpr (hu_le x hx))).trans hstep

/-- Measurability and `Lᵏ` integrability of `y ↦ max 0 ⟪∇u(y), D.outwardNormal y⟫` on
`frontier Ω`. -/
private lemma integrableOn_posPart_inner_pow {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {D : GaussGreenBundle n} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hbdd : Bornology.IsBounded Ω) (hD : IsGaussGreenBoundaryDomain Ω D) (hu : ContDiff ℝ 2 u) :
    AEStronglyMeasurable (fun y ↦ max 0 ⟪∇ u y, D.outwardNormal y⟫_ℝ)
        (D.boundaryMeasure.restrict (frontier Ω)) ∧
      ∀ k : ℕ, IntegrableOn (fun y ↦ (max 0 ⟪∇ u y, D.outwardNormal y⟫_ℝ) ^ k)
        (frontier Ω) D.boundaryMeasure := by
  have : IsFiniteMeasure D.boundaryMeasure := (isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.1
  have hgu_cd : ContDiff ℝ 1 (∇ u) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
      (hu.fderiv_right (m := 1) (by norm_num))
  have hmeas : AEStronglyMeasurable (fun y ↦ max 0 ⟪∇ u y, D.outwardNormal y⟫_ℝ)
      (D.boundaryMeasure.restrict (frontier Ω)) :=
    (continuous_const.max continuous_id).comp_aestronglyMeasurable
      (continuous_inner.comp_aestronglyMeasurable
        ((hgu_cd.continuous.measurable.aestronglyMeasurable).prodMk
          (isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.2.2.1.aestronglyMeasurable))
  have hcomp_fr : IsCompact (frontier Ω) :=
    hbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨M_g, hMg⟩ := hcomp_fr.exists_bound_of_continuousOn hgu_cd.continuous.norm.continuousOn
  refine ⟨hmeas, fun k ↦ IntegrableOn.of_bound (measure_lt_top D.boundaryMeasure (frontier Ω))
    ((continuous_pow k).comp_aestronglyMeasurable hmeas) ((max M_g 0) ^ k) ?_⟩
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (le_max_left 0 _) k)]
  have hν1 := (isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.2.2.2.1 y hy
  have hgu_le : ‖∇ u y‖ ≤ max M_g 0 := (show ‖∇ u y‖ ≤ M_g by
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hMg y hy).trans (le_max_left _ _)
  exact pow_le_pow_left₀ (le_max_left 0 _) (max_le (le_max_right _ _) ((le_abs_self _).trans
    ((abs_real_inner_le_norm _ _).trans (by rw [hν1, mul_one]; exact hgu_le)))) k

/-- Observation (B) (`L∞`-by-boundary-`Lⁿ` bound): on a bounded open convex Gauss–Green domain
`(Ω, D)` in `ℝⁿ` (`n ≥ 2`) containing `ball x₀ r₀ ⊆ Ω` (`r₀ > 0`), every `u ∈ C²(ℝⁿ)` convex on
`Ω` with `|u| ≤ Mφ` on `frontier Ω` satisfies
`|u(x)| ≤ C₁ + C₂ (∫_{∂Ω} (max 0 ⟪∇u, ν⟫)ⁿ dσ)^{1/n}` for all `x ∈ Ω`. -/
theorem linfty_bound_of_boundary_normal_Ln {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    {x₀ : EuclideanSpace ℝ (Fin n)} {r₀ Mφ : ℝ}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hconv : Convex ℝ Ω)
    (hD : IsGaussGreenBoundaryDomain Ω D) (hr₀ : 0 < r₀) (hball : ball x₀ r₀ ⊆ Ω)
    (hMφ : 0 ≤ Mφ) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ 2 u → ConvexOn ℝ Ω u →
        (∀ y ∈ frontier Ω, |u y| ≤ Mφ) →
        ∀ x ∈ Ω, |u x| ≤ C₁ + C₂ *
          (∫ y in frontier Ω,
            (max 0 ⟪∇ u y, D.outwardNormal y⟫_ℝ) ^ n ∂D.boundaryMeasure) ^ ((n : ℝ)⁻¹) := by
  have : IsFiniteMeasure D.boundaryMeasure := (isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.1
  let DΩ : ℝ := diam Ω; let S : ℝ := (D.boundaryMeasure (frontier Ω)).toReal
  let V : ℝ := (volume (ball x₀ (r₀ / 2))).toReal; let c₀ : ℝ := (r₀ / 4) / (DΩ + r₀ / 4)
  have hDΩ : 0 ≤ DΩ := diam_nonneg
  have hV : 0 < V :=
    ENNReal.toReal_pos (measure_ball_pos volume x₀ (half_pos hr₀)).ne' measure_ball_lt_top.ne
  have hc₀ : 0 < c₀ := div_pos (by positivity) (by linarith)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hκ : 0 < (n : ℝ) * c₀ * V := by positivity
  let C₁ : ℝ := Mφ + ((n : ℝ) * Mφ * (volume Ω).toReal + Mφ * DΩ * S) / ((n : ℝ) * c₀ * V)
  let C₂ : ℝ := ((1 / 2 : ℝ) * DΩ ^ 2 * S ^ (((n : ℝ) - 1) / n)) / ((n : ℝ) * c₀ * V)
  refine ⟨C₁, C₂, by positivity, by positivity, fun {u} hu hu_conv hubdr x hx ↦ ?_⟩
  have hu_le : ∀ z ∈ closure Ω, u z ≤ Mφ := fun z hz ↦ by
    have hsub := convexOn_le_zero_of_le_zero_frontier (by omega) hopen hbdd
      (hu_conv.sub (concaveOn_const Mφ hconv)) (hu.continuous.continuousOn.sub continuousOn_const)
      (fun y hy ↦ sub_nonpos.mpr (abs_le.mp (hubdr y hy)).2) z hz
    simp only [Pi.sub_apply] at hsub; linarith
  have hC₂X_nn : 0 ≤ C₂ * (∫ y in frontier Ω,
      (max 0 ⟪∇ u y, D.outwardNormal y⟫_ℝ) ^ n ∂D.boundaryMeasure) ^ ((n : ℝ)⁻¹) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg
      (integral_nonneg fun _ ↦ pow_nonneg (le_max_left 0 _) n) _)
  rw [abs_le]
  refine ⟨?_, by
    have hup : u x ≤ Mφ := hu_le x (subset_closure hx)
    have : 0 ≤ ((n : ℝ) * Mφ * (volume Ω).toReal + Mφ * DΩ * S) / ((n : ℝ) * c₀ * V) := by
      positivity
    dsimp only [C₁]; linarith⟩
  let F := fun y ↦ ((1 / 2 : ℝ) * ‖y - x₀‖ ^ 2) • ∇ u y - u y • (y - x₀)
  have hgu_cd : ContDiff ℝ 1 (∇ u) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
      (hu.fderiv_right (m := 1) (by norm_num))
  have hF_cd : ContDiff ℝ 1 F :=
    ((contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))).smul
      hgu_cd).sub ((hu.of_le one_le_two).smul (contDiff_id.sub contDiff_const))
  obtain ⟨hF_div_int, hF_bdr_int, hGG⟩ :=
    (isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.2.2.2.2 F hF_cd
  have hdiv_ge : ∀ y ∈ Ω, -(n : ℝ) * u y ≤ fderivDivergence F y := fun y hy ↦ by
    rw [fderivDivergence_quadratic_flux hu x₀ y]
    have hpsd := mongeAmpereHessian_posSemidef_of_convexOn hopen hu_conv hu.contDiffOn hy
    have htr_nn : 0 ≤ (mongeAmpereHessian u y).trace := Finset.sum_nonneg fun j _ ↦ by
      simpa [Matrix.diag_apply, dotProduct, Matrix.mulVec, Pi.single_apply, star_trivial] using
        hpsd.dotProduct_mulVec_nonneg (Pi.single j (1 : ℝ))
    nlinarith [sq_nonneg ‖y - x₀‖]
  have hint_mu : IntegrableOn (fun y ↦ Mφ - u y) Ω volume :=
    ((continuous_const.sub hu.continuous).continuousOn.integrableOn_compact
      hbdd.isCompact_closure).mono_set subset_closure
  have hvol_chain : (n : ℝ) * c₀ * V * (Mφ - u x) ≤
      (n : ℝ) * Mφ * (volume Ω).toReal + ∫ y in Ω, fderivDivergence F y := by
    have hball_sub : ball x₀ (r₀ / 2) ⊆ Ω := (ball_subset_ball (by linarith)).trans hball
    have hstep1 : c₀ * (Mφ - u x) * V ≤ ∫ z in ball x₀ (r₀ / 2), (Mφ - u z) := by
      have hm := setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
        (hint_mu.mono_set hball_sub) measurableSet_ball
        (convex_harnack_halfBall hbdd hr₀ hball hu_conv (fun z hz ↦ hu_le z (subset_closure hz)) hx)
      rwa [setIntegral_const, smul_eq_mul, Measure.real, mul_comm] at hm
    have hstep2 : ∫ z in ball x₀ (r₀ / 2), (Mφ - u z) ≤ ∫ z in Ω, (Mφ - u z) :=
      setIntegral_mono_set hint_mu ((ae_restrict_iff' hopen.measurableSet).mpr
        (Eventually.of_forall fun z hz ↦ sub_nonneg.mpr (hu_le z (subset_closure hz))))
        (Eventually.of_forall hball_sub)
    have hstep3 : ∫ y in Ω, -(n : ℝ) * u y ≤ ∫ y in Ω, fderivDivergence F y :=
      setIntegral_mono_on (((continuous_const.mul hu.continuous).continuousOn.integrableOn_compact
        hbdd.isCompact_closure).mono_set subset_closure) hF_div_int hopen.measurableSet hdiv_ge
    have hsplit : (n : ℝ) * ∫ y in Ω, (Mφ - u y) =
        (n : ℝ) * Mφ * (volume Ω).toReal + ∫ y in Ω, -(n : ℝ) * u y := by
      rw [integral_sub (integrableOn_const hbdd.measure_lt_top.ne)
        ((hu.continuous.continuousOn.integrableOn_compact
          hbdd.isCompact_closure).mono_set subset_closure),
        setIntegral_const, smul_eq_mul, Measure.real, integral_const_mul]; ring
    nlinarith
  obtain ⟨hmeas_f, hint_fk⟩ := integrableOn_posPart_inner_pow hbdd hD hu
  have hbdr_int_le : ∫ y in frontier Ω, ⟪F y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure ≤
      Mφ * DΩ * S + (1 / 2 : ℝ) * DΩ ^ 2 *
        ∫ y in frontier Ω, max 0 ⟪∇ u y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure := by
    have hint_f1 : IntegrableOn (fun y ↦ max 0 ⟪∇ u y, D.outwardNormal y⟫_ℝ)
        (frontier Ω) D.boundaryMeasure := by simpa using hint_fk 1
    have hbdr_pt : ∀ y ∈ frontier Ω, ⟪F y, D.outwardNormal y⟫_ℝ ≤
        Mφ * DΩ + (1 / 2 : ℝ) * DΩ ^ 2 * max 0 ⟪∇ u y, D.outwardNormal y⟫_ℝ := fun y hy ↦ by
      have hν1 := (isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.2.2.2.1 y hy
      have hdy : ‖y - x₀‖ ≤ DΩ := by
        have := dist_le_diam_of_mem hbdd.closure hy.1 (subset_closure (hball (mem_ball_self hr₀)))
        rwa [Metric.diam_closure, dist_eq_norm] at this
      have hterm1 : (1 / 2 : ℝ) * ‖y - x₀‖ ^ 2 * ⟪∇ u y, D.outwardNormal y⟫_ℝ ≤
          (1 / 2 : ℝ) * DΩ ^ 2 * max 0 ⟪∇ u y, D.outwardNormal y⟫_ℝ :=
        (mul_le_mul_of_nonneg_left (le_max_right 0 _) (by positivity)).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdy 2) (by norm_num))
            (le_max_left 0 _))
      have hterm2 : -(u y * ⟪y - x₀, D.outwardNormal y⟫_ℝ) ≤ Mφ * DΩ := by
        have h1 : |u y * ⟪y - x₀, D.outwardNormal y⟫_ℝ| ≤ Mφ * DΩ := by
          rw [abs_mul]
          exact mul_le_mul (hubdr y hy)
            ((abs_real_inner_le_norm _ _).trans (by rw [hν1, mul_one]; exact hdy))
            (abs_nonneg _) hMφ
        linarith [(abs_le.mp h1).1]
      dsimp only [F]; rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]; linarith
    have hm := setIntegral_mono_on hF_bdr_int
      ((integrableOn_const (measure_ne_top _ _)).add (hint_f1.const_mul _))
      isClosed_frontier.measurableSet hbdr_pt
    dsimp only [Pi.add_apply] at hm
    rw [integral_add (integrableOn_const (measure_ne_top _ _)) (hint_f1.const_mul _),
      setIntegral_const, smul_eq_mul, Measure.real, integral_const_mul] at hm
    dsimp only [S]; linarith
  have hholder := setIntegral_le_rpow_of_nonneg hn (measure_ne_top D.boundaryMeasure (frontier Ω))
    hmeas_f (fun _ ↦ le_max_left 0 _) (hint_fk n)
  have hmul := mul_le_mul_of_nonneg_left hholder (show 0 ≤ (1 / 2 : ℝ) * DΩ ^ 2 by positivity)
  have hdiv_κ : Mφ - u x ≤
      ((n : ℝ) * Mφ * (volume Ω).toReal + Mφ * DΩ * S) / ((n : ℝ) * c₀ * V) +
        C₂ * (∫ y in frontier Ω,
          (max 0 ⟪∇ u y, D.outwardNormal y⟫_ℝ) ^ n ∂D.boundaryMeasure) ^ ((n : ℝ)⁻¹) := by
    rw [← mul_div_right_comm, ← add_div, le_div_iff₀ hκ]
    dsimp only [S] at hmul ⊢; linarith [hvol_chain, hGG, hbdr_int_le, hmul]
  dsimp only [C₁] at hdiv_κ ⊢; linarith

end BoundaryNormalBounds

/-! ### Section 4: Tangential boundary derivatives and Gauss curvature expansion -/

section TangentialCurvature

/-- First and second derivatives of `t ↦ f (x₀ + t • v + s t • ν)` at `0` for `s ∈ C²` with
`s 0 = 0` and `deriv s 0 = 0`. -/
private lemma c2_curve_derivs {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ v ν : EuclideanSpace ℝ (Fin n)} {s : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f x₀)
    (hs : ContDiffAt ℝ 2 s 0) (hs0 : s 0 = 0) :
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x₀ + t • v + s t • ν
    deriv (f ∘ γ) 0 = ⟪∇ f x₀, v + deriv s 0 • ν⟫_ℝ ∧
    (deriv s 0 = 0 → deriv (deriv (f ∘ γ)) 0 =
      ⟪fderiv ℝ (∇ f) x₀ v, v⟫_ℝ + deriv (deriv s) 0 * ⟪∇ f x₀, ν⟫_ℝ) := by
  intro γ
  have hγ0 : γ 0 = x₀ := by simp [γ, hs0]
  have hγ_c2 : ContDiffAt ℝ 2 γ 0 :=
    (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)).add (hs.smul contDiffAt_const)
  have hs1 : ContDiffAt ℝ 1 (deriv s) 0 := hs.derivWithin (m := 1) (by norm_num)
  have hγ_d1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt γ (v + deriv s t • ν) t := by
    filter_upwards [hs.eventually (by norm_num)] with t ht
    have h1 : HasDerivAt (fun r : ℝ ↦ x₀ + r • v) v t := by
      simpa using (hasDerivAt_const t x₀).fun_add ((hasDerivAt_id' t).smul_const v)
    exact h1.fun_add ((ht.differentiableAt two_ne_zero).hasDerivAt.smul_const ν)
  have hfg_ev : deriv (f ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ ⟪∇ f (γ t), v + deriv s t • ν⟫_ℝ := by
    filter_upwards [hγ_c2.continuousAt.eventually (by rw [hγ0]; exact hf.eventually (by norm_num)),
      hγ_d1] with t ht hγt
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      (((ht.differentiableAt two_ne_zero).hasGradientAt.hasFDerivAt).comp_hasDerivAt t hγt).deriv
  refine ⟨by simpa [hγ0] using hfg_ev.self_of_nhds, fun hs'0 ↦ ?_⟩
  have hγ_d0 : HasDerivAt γ v 0 := by simpa [hs'0] using hγ_d1.self_of_nhds
  have hgrad_d : HasDerivAt (fun t ↦ ∇ f (γ t)) (fderiv ℝ (∇ f) x₀ v) 0 := by
    have hgd :=
      ((hf.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    simpa [Function.comp_def] using hgd.comp_hasDerivAt_of_eq 0 hγ_d0 hγ0.symm
  have hvec_d : HasDerivAt (fun t ↦ v + deriv s t • ν) (deriv (deriv s) 0 • ν) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) v).fun_add
      ((hs1.differentiableAt one_ne_zero).hasDerivAt.smul_const ν)
  rw [hfg_ev.deriv_eq, (hgrad_d.inner ℝ hvec_d).deriv]
  simp [hγ0, hs'0, inner_smul_right, add_comm]

/-- Implicit `C²` boundary curve `t ↦ x₀ + t • v + s t • ν ∈ frontier Ω` tangent to `v ⊥ ν` at
`x₀ ∈ frontier Ω`, constructed via `ContDiffAt.to_localInverse`. -/
private lemma exists_frontier_c2_curve {n : ℕ} {Ω W : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hW : IsOpen W) (hclW : closure Ω ⊆ W)
    (hρ : ContDiffOn ℝ 2 ρ W) (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfr : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ frontier Ω) {v : EuclideanSpace ℝ (Fin n)}
    (hv : ⟪v, outwardUnitNormal ρ x₀⟫_ℝ = 0) :
    ∃ s : ℝ → ℝ, ContDiffAt ℝ 2 s 0 ∧ s 0 = 0 ∧ deriv s 0 = 0 ∧
      deriv (deriv s) 0 = -(⟪fderiv ℝ (∇ ρ) x₀ v, v⟫_ℝ / ‖∇ ρ x₀‖) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), x₀ + t • v + s t • outwardUnitNormal ρ x₀ ∈ frontier Ω := by
  set ν := outwardUnitNormal ρ x₀
  have hopen := isOpen_of_definingFn hW hclW hρ.continuousOn hsign
  have hgp : 0 < ‖∇ ρ x₀‖ := norm_pos_iff.mpr (hfr x₀ hx₀).2
  have hρx : ContDiffAt ℝ 2 ρ x₀ := hρ.contDiffAt (hW.mem_nhds (hclW hx₀.1))
  have hν_in : ⟪∇ ρ x₀, ν⟫_ℝ = ‖∇ ρ x₀‖ := by
    simp only [ν, outwardUnitNormal_apply, inner_smul_right, real_inner_self_eq_norm_sq, sq]
    field_simp [hgp.ne']
  have hv_in : ⟪∇ ρ x₀, v⟫_ℝ = 0 := by
    rw [show ∇ ρ x₀ = ‖∇ ρ x₀‖ • ν by
      simp [ν, outwardUnitNormal_apply, smul_smul, mul_inv_cancel₀ hgp.ne'],
      real_inner_smul_left, real_inner_comm, hv, mul_zero]
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, ρ (x₀ + p.1 • v + p.2 • ν))
  let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun p ↦ (p.1, ‖∇ ρ x₀‖ * p.2)
      invFun := fun p ↦ (p.1, ‖∇ ρ x₀‖⁻¹ * p.2)
      map_add' := fun p q ↦ by ext <;> simp [mul_add]
      map_smul' := fun r p ↦ by ext <;> simp; ring
      left_inv := fun ⟨a, b⟩ ↦ by ext <;> simp [inv_mul_cancel_left₀ hgp.ne']
      right_inv := fun ⟨a, b⟩ ↦ by ext <;> simp [mul_inv_cancel_left₀ hgp.ne']
      continuous_toFun := continuous_fst.prodMk (continuous_const.mul continuous_snd)
      continuous_invFun := continuous_fst.prodMk (continuous_const.mul continuous_snd) }
  have hΦ_c2 : ContDiffAt ℝ 2 Φ (0, 0) :=
    contDiffAt_fst.prodMk
      ((by simpa using hρx : ContDiffAt ℝ 2 ρ (x₀ + (0 : ℝ) • v + (0 : ℝ) • ν)).comp (0, 0)
        ((contDiffAt_const.add (contDiffAt_fst.smul contDiffAt_const)).add
          (contDiffAt_snd.smul contDiffAt_const)))
  have hΦ_fd : HasFDerivAt Φ (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 0) := by
    have hmap : HasFDerivAt (fun p : ℝ × ℝ ↦ x₀ + p.1 • v + p.2 • ν)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ν) (0, 0) := by
      simpa using ((hasFDerivAt_const x₀ (0, 0)).fun_add (hasFDerivAt_fst.smul_const v)).fun_add
        (hasFDerivAt_snd.smul_const ν)
    have hρf : HasFDerivAt ρ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (∇ ρ x₀))
        (x₀ + (0 : ℝ) • v + (0 : ℝ) • ν) := by
      simpa using (hρx.differentiableAt two_ne_zero).hasGradientAt.hasFDerivAt
    have h2 := hρf.comp (0, 0) hmap
    refine (hasFDerivAt_fst.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ ?_)
    ext
    · rfl
    · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, add_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', InnerProductSpace.toDual_apply_apply, inner_add_right,
        real_inner_smul_right, hv_in, hν_in, mul_zero, zero_add, ContinuousLinearEquiv.coe_coe, L,
        ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      ring
  let Ψ := hΦ_c2.localInverse hΦ_fd two_ne_zero
  have hΦ0 : Φ (0, 0) = (0, 0) := by simp [Φ, (hfr x₀ hx₀).1]
  have hΨ_c2 : ContDiffAt ℝ 2 Ψ (0, 0) := by
    simpa [hΦ0] using hΦ_c2.to_localInverse hΦ_fd two_ne_zero
  have hΨ0 : Ψ (0, 0) = (0, 0) := by
    simpa [hΦ0] using hΦ_c2.localInverse_apply_image hΦ_fd two_ne_zero
  have hright : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)), Φ (Ψ q) = q := by
    simpa [hΦ0, Ψ, ContDiffAt.localInverse] using
      (hΦ_c2.hasStrictFDerivAt hΦ_fd two_ne_zero).eventually_right_inverse
  let s : ℝ → ℝ := fun t ↦ (Ψ (t, 0)).2
  have hΨ_t : ContDiffAt ℝ 2 (fun t : ℝ ↦ Ψ (t, 0)) 0 :=
    ContDiffAt.comp (g := Ψ) (f := fun t : ℝ ↦ (t, (0 : ℝ))) 0 hΨ_c2
      (contDiffAt_id.prodMk contDiffAt_const)
  have hs_c2 : ContDiffAt ℝ 2 s 0 := contDiffAt_snd.comp (0 : ℝ) hΨ_t
  have hs0 : s 0 = 0 := by simp [s, hΨ0]
  have hρ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ρ (x₀ + t • v + s t • ν) = 0 := by
    have hcont : ContinuousAt (fun t : ℝ ↦ (t, (0 : ℝ))) 0 :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.eventually hright] with t ht
    have h1 : (Ψ (t, 0)).1 = t := congrArg Prod.fst ht
    have h2 : ρ (x₀ + (Ψ (t, 0)).1 • v + (Ψ (t, 0)).2 • ν) = 0 := congrArg Prod.snd ht
    rwa [h1] at h2
  have hγ_cont : ContinuousAt (fun t : ℝ ↦ x₀ + t • v + s t • ν) 0 :=
    (continuousAt_const.add (continuousAt_id.smul continuousAt_const)).add
      (hs_c2.continuousAt.smul continuousAt_const)
  have hgrad_pos : ContinuousAt (fun x ↦ ⟪∇ ρ x, ν⟫_ℝ) x₀ :=
    ((hρx.gradient_right (m := 1) (by norm_num)).continuousAt).inner continuousAt_const
  have hfr_ev : ∀ᶠ t in 𝓝 (0 : ℝ), x₀ + t • v + s t • ν ∈ frontier Ω := by
    filter_upwards [hρ_ev,
      hγ_cont.eventually (by simp only [hs0, zero_smul, add_zero]; exact hW.mem_nhds (hclW hx₀.1)),
      hγ_cont.eventually (by
        simp only [hs0, zero_smul, add_zero]
        exact hgrad_pos.eventually (Ioi_mem_nhds (by dsimp only; rw [hν_in]; exact hgp)))]
      with t ht0 htW htg
    set p := x₀ + t • v + s t • ν
    refine ⟨?_, by
      rw [hopen.interior_eq]; intro hpΩ; exact lt_irrefl 0 (ht0 ▸ (hsign p htW).mp hpΩ)⟩
    rw [Metric.mem_closure_iff]; intro η hη
    obtain ⟨r, hr0, hrη, hrin⟩ := exists_interior_ray_point hW (hρ.of_le one_le_two) hsign htW ht0
      htg (div_pos hη (by positivity : (0 : ℝ) < ‖ν‖ + 1))
    refine ⟨p - r • ν, hrin, ?_⟩
    rw [dist_eq_norm, show p - (p - r • ν) = r • ν by abel, norm_smul, Real.norm_of_nonneg hr0.le]
    have h1 : r * (‖ν‖ + 1) < η := (lt_div_iff₀ (by positivity)).mp hrη
    nlinarith [norm_nonneg ν]
  have hd := c2_curve_derivs (v := v) (ν := ν) hρx hs_c2 hs0
  have hd1_zero : deriv (ρ ∘ fun t ↦ x₀ + t • v + s t • ν) 0 = 0 := by
    have : (ρ ∘ fun t ↦ x₀ + t • v + s t • ν) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := hρ_ev
    rw [this.deriv_eq, deriv_const]
  have hs'0 : deriv s 0 = 0 := by
    rw [hd.1, inner_add_right, real_inner_smul_right, hv_in, zero_add, hν_in] at hd1_zero
    exact (mul_eq_zero.mp hd1_zero).resolve_right hgp.ne'
  have hd2_zero : deriv (deriv (ρ ∘ fun t ↦ x₀ + t • v + s t • ν)) 0 = 0 := by
    have : deriv (ρ ∘ fun t ↦ x₀ + t • v + s t • ν) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
      have h0 : (ρ ∘ fun t ↦ x₀ + t • v + s t • ν) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := hρ_ev
      filter_upwards [h0.deriv] with t ht; simpa [deriv_const] using ht
    rw [this.deriv_eq, deriv_const]
  have hs''0 : deriv (deriv s) 0 = -(⟪fderiv ℝ (∇ ρ) x₀ v, v⟫_ℝ / ‖∇ ρ x₀‖) := by
    rw [hd.2 hs'0, hν_in] at hd2_zero
    field_simp [hgp.ne']; linarith
  exact ⟨s, hs_c2, hs0, hs'0, hs''0, hfr_ev⟩

/-- On `frontier Ω`, the gradient of any `C²` function `g` vanishing on `frontier Ω` is purely
normal: `∇g(x₀) = ⟪∇g(x₀), ν(x₀)⟫ • ν(x₀)`. -/
theorem gradient_eq_normal_smul_of_eqOn_frontier {n : ℕ} {Ω W : Set (EuclideanSpace ℝ (Fin n))}
    {ρ g : EuclideanSpace ℝ (Fin n) → ℝ} (hW : IsOpen W) (hclW : closure Ω ⊆ W)
    (hρ : ContDiffOn ℝ 2 ρ W) (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfr : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0) (hg : ContDiffOn ℝ 2 g W)
    (hg0 : Set.EqOn g 0 (frontier Ω)) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier Ω) :
    ∇ g x₀ = ⟪∇ g x₀, outwardUnitNormal ρ x₀⟫_ℝ • outwardUnitNormal ρ x₀ := by
  set ν := outwardUnitNormal ρ x₀
  have hν_sq : ⟪ν, ν⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_outwardUnitNormal (hfr x₀ hx₀).2, one_pow]
  set w := ∇ g x₀ - ⟪∇ g x₀, ν⟫_ℝ • ν
  have hw_nu : ⟪w, ν⟫_ℝ = 0 := by
    dsimp only [w]; rw [inner_sub_left, real_inner_smul_left, hν_sq, mul_one, sub_self]
  obtain ⟨s, hs_c2, hs0, hs'0, -, hfr_ev⟩ :=
    exists_frontier_c2_curve hW hclW hρ hsign hfr hx₀ hw_nu
  have hg_ev : (g ∘ fun t ↦ x₀ + t • w + s t • ν) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) :=
    hfr_ev.mono fun t ht ↦ hg0 ht
  have hgw : ⟪∇ g x₀, w⟫_ℝ = 0 := by
    have hd := (c2_curve_derivs (v := w) (ν := ν) (hg.contDiffAt (hW.mem_nhds (hclW hx₀.1)))
      hs_c2 hs0).1
    rw [hg_ev.deriv_eq, deriv_const, hs'0, zero_smul, add_zero] at hd; exact hd.symm
  have hνw : ⟪ν, w⟫_ℝ = 0 := by rwa [real_inner_comm]
  have hw_zero : ⟪w, w⟫_ℝ = 0 := by
    change ⟪∇ g x₀ - ⟪∇ g x₀, ν⟫_ℝ • ν, w⟫_ℝ = 0
    rw [inner_sub_left, real_inner_smul_left, hgw, hνw, mul_zero, sub_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hw_zero)

/-- Tangential Hessian identity on `frontier Ω`: if `g ∈ C²(W)` vanishes on `frontier Ω`, then
for every `x₀ ∈ frontier Ω` and tangent vectors `v, w ⊥ outwardUnitNormal ρ x₀`,
`⟪fderiv ℝ (∇g) x₀ v, w⟫ = (⟪∇g(x₀), ν(x₀)⟫ / ‖∇ρ(x₀)‖) * ⟪fderiv ℝ (∇ρ) x₀ v, w⟫`. -/
theorem tangential_hessian_eq_of_eqOn_frontier {n : ℕ} {Ω W : Set (EuclideanSpace ℝ (Fin n))}
    {ρ g : EuclideanSpace ℝ (Fin n) → ℝ} (hW : IsOpen W) (hclW : closure Ω ⊆ W)
    (hρ : ContDiffOn ℝ 2 ρ W) (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfr : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0) (hg : ContDiffOn ℝ 2 g W)
    (hg0 : Set.EqOn g 0 (frontier Ω)) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier Ω)
    {v w : EuclideanSpace ℝ (Fin n)} (hv : ⟪v, outwardUnitNormal ρ x₀⟫_ℝ = 0)
    (hw : ⟪w, outwardUnitNormal ρ x₀⟫_ℝ = 0) :
    ⟪fderiv ℝ (∇ g) x₀ v, w⟫_ℝ =
      (⟪∇ g x₀, outwardUnitNormal ρ x₀⟫_ℝ / ‖∇ ρ x₀‖) * ⟪fderiv ℝ (∇ ρ) x₀ v, w⟫_ℝ := by
  set ν := outwardUnitNormal ρ x₀
  have hρx : ContDiffAt ℝ 2 ρ x₀ := hρ.contDiffAt (hW.mem_nhds (hclW hx₀.1))
  have hgx : ContDiffAt ℝ 2 g x₀ := hg.contDiffAt (hW.mem_nhds (hclW hx₀.1))
  have hquad : ∀ u : EuclideanSpace ℝ (Fin n), ⟪u, ν⟫_ℝ = 0 →
      ⟪fderiv ℝ (∇ g) x₀ u, u⟫_ℝ =
        (⟪∇ g x₀, ν⟫_ℝ / ‖∇ ρ x₀‖) * ⟪fderiv ℝ (∇ ρ) x₀ u, u⟫_ℝ := fun u hu ↦ by
    obtain ⟨s, hs_c2, hs0, hs'0, hs''0, hfr_ev⟩ :=
      exists_frontier_c2_curve hW hclW hρ hsign hfr hx₀ hu
    have hg_ev : (g ∘ fun t ↦ x₀ + t • u + s t • ν) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) :=
      hfr_ev.mono fun t ht ↦ hg0 ht
    have hd2 : deriv (deriv (g ∘ fun t ↦ x₀ + t • u + s t • ν)) 0 = 0 := by
      have h1 : deriv (g ∘ fun t ↦ x₀ + t • u + s t • ν) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hg_ev.deriv] with t ht; simpa [deriv_const] using ht
      rw [h1.deriv_eq, deriv_const]
    rw [(c2_curve_derivs (v := u) (ν := ν) hgx hs_c2 hs0).2 hs'0, hs''0] at hd2
    have hgp : 0 < ‖∇ ρ x₀‖ := norm_pos_iff.mpr (hfr x₀ hx₀).2
    field_simp [hgp.ne'] at hd2 ⊢; linarith
  have hsym : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffAt ℝ 2 f x₀ →
      ⟪fderiv ℝ (∇ f) x₀ v, w⟫_ℝ = ⟪fderiv ℝ (∇ f) x₀ w, v⟫_ℝ := fun f hf ↦ by
    simp only [TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left]
    exact hf.isSymmSndFDerivAt (by norm_num) v w
  have h3 := hquad (v + w) (by rw [inner_add_left, hv, hw, add_zero])
  simp only [map_add, inner_add_left, inner_add_right] at h3
  rw [hquad v hv, hquad w hw, hsym g hgx, hsym ρ hρx] at h3
  rw [hsym g hgx, hsym ρ hρx]; linarith

/-- Orthogonal change-of-basis matrix `Q` whose `0`-th column is any given unit vector `ν`. -/
private lemma exists_orthog_matrix_mulVec_zero {m : ℕ}
    {ν : EuclideanSpace ℝ (Fin (m + 1))} (hν : ‖ν‖ = 1) :
    ∃ Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
      Qᵀ * Q = 1 ∧ Q.det ^ 2 = 1 ∧ Q.mulVec (Pi.single (0 : Fin (m + 1)) 1) = ν.ofLp := by
  have horth : Orthonormal ℝ (({(0 : Fin (m + 1))} : Set (Fin (m + 1))).domRestrict fun _ ↦ ν) :=
    ⟨fun _ ↦ hν, fun i j hij ↦ absurd (Subtype.ext (i.2.trans j.2.symm)) hij⟩
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let e := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := e.toBasis.toMatrix b.toBasis
  have hQtQ : Qᵀ * Q = 1 := by
    simpa [Q, Matrix.conjTranspose_eq_transpose_of_trivial] using
      e.toMatrix_orthonormalBasis_conjTranspose_mul_self b
  have hdet : Q.det ^ 2 = 1 := by
    have h := e.det_to_matrix_orthonormalBasis_real b
    rw [Module.Basis.det_apply] at h
    rcases h with h | h <;> simp [Q, h]
  refine ⟨Q, hQtQ, hdet, ?_⟩
  ext i
  have h0 : b 0 = ν := hb 0 rfl
  simp [Q, e, Matrix.mulVec, dotProduct, Pi.single_apply, Module.Basis.toMatrix_apply, h0]

/-- For any `(m + 1) × (m + 1)` matrix `A` and orthogonal `Q` with `Q e₀ = ν`,
`ν ⬝ᵥ (A.adjugate *ᵥ ν) = ((Qᵀ * A * Q).submatrix Fin.succ Fin.succ).det`. -/
private lemma dotProduct_adjugate_eq_det_tangential {m : ℕ}
    (A Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hQtQ : Qᵀ * Q = 1) (hdet : Q.det ^ 2 = 1) :
    let ν := Q.mulVec (Pi.single 0 1)
    dotProduct ν (A.adjugate.mulVec ν) = ((Qᵀ * A * Q).submatrix Fin.succ Fin.succ).det := by
  intro ν
  have hQ_adj : Q.adjugate = Q.det • Qᵀ := by
    have h1 := congrArg (fun M ↦ Qᵀ * M) (Matrix.mul_adjugate Q)
    rwa [← Matrix.mul_assoc, hQtQ, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h1
  have hadj_conj : (Qᵀ * A * Q).adjugate = Qᵀ * A.adjugate * Q := by
    rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hQ_adj,
      ← Matrix.adjugate_transpose, hQ_adj, Matrix.transpose_smul, Matrix.transpose_transpose]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hdet, one_smul, Matrix.mul_assoc]
  have h00 : dotProduct ν (A.adjugate.mulVec ν) = (Qᵀ * A.adjugate * Q) 0 0 := by
    have hν : ∀ i, ν i = Q i 0 := fun i ↦ by simp [ν]
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, hν,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h00, ← hadj_conj, Matrix.adjugate_apply, Matrix.det_succ_row_zero,
    Finset.sum_eq_single (0 : Fin (m + 1))]
  · simp only [Fin.val_zero, pow_zero, one_mul, Matrix.updateRow_self, Pi.single_eq_same, mul_one]
    exact congrArg Matrix.det (by ext i j; simp)
  · intro j _ hj; simp [Matrix.updateRow_self, Pi.single_eq_of_ne hj]
  · intro h0; exact (h0 (Finset.mem_univ _)).elim

/-- Matrix entry `(Qᵀ * mongeAmpereHessian f x * Q) i j` as `⟪fderiv ℝ (∇f) x (col i), col j⟫`. -/
private lemma orthog_conj_hessian_entry {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (Qᵀ * mongeAmpereHessian f x * Q) i j =
      ⟪fderiv ℝ (∇ f) x (WithLp.toLp 2 (fun k ↦ Q k i)),
        WithLp.toLp 2 (fun k ↦ Q k j)⟫_ℝ := by
  rw [TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left,
    ← dotProduct_mongeAmpereHessian_mulVec]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Uniform positivity of `boundaryGaussCurvature ρ` on `frontier Ω` for a strictly convex `C²`
defining function `ρ` on `W ⊇ closure Ω`. -/
theorem boundaryGaussCurvature_pos_on_frontier {n : ℕ} {Ω W : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ} (hbdd : Bornology.IsBounded Ω) (hW : IsOpen W)
    (hclW : closure Ω ⊆ W) (hρ : ContDiffOn ℝ 2 ρ W) (hfr : ∀ x ∈ frontier Ω, ∇ ρ x ≠ 0)
    (hc : 0 < c) (hρ_sc : ∀ x ∈ W, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ) :
    ∃ c_K > 0, ∀ x ∈ frontier Ω, c_K ≤ boundaryGaussCurvature ρ x := by
  cases n with
  | zero => exact ⟨1, one_pos, fun x hx ↦ absurd (Subsingleton.elim (∇ ρ x) 0) (hfr x hx)⟩
  | succ m =>
    have hcomp_fr : IsCompact (frontier Ω) :=
      hbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
    obtain ⟨M₁, hM₁⟩ := hcomp_fr.exists_bound_of_continuousOn fun x hx ↦
      ((hρ.contDiffAt (hW.mem_nhds (hclW hx.1))).gradient_right (m := 1)
        (by norm_num)).continuousAt.norm.continuousWithinAt
    let M : ℝ := max M₁ 0 + 1
    have hM : 0 < M := by positivity
    refine ⟨(c / M) ^ m, by positivity, fun x hx ↦ ?_⟩
    have hgp : 0 < ‖∇ ρ x‖ := norm_pos_iff.mpr (hfr x hx)
    have hgx_le : ‖∇ ρ x‖ ≤ M := by
      have h1 : ‖∇ ρ x‖ ≤ M₁ := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hM₁ x hx
      linarith [le_max_left M₁ 0]
    obtain ⟨Q, hQtQ, hdetQ, hQ0⟩ := exists_orthog_matrix_mulVec_zero
      (norm_outwardUnitNormal (hfr x hx))
    let Tρ := (Qᵀ * mongeAmpereHessian ρ x * Q).submatrix Fin.succ Fin.succ
    have hTρ_herm : Tρ.IsHermitian := by
      have hHsym := (mongeAmpereHessian_isSymm (hρ.contDiffAt (hW.mem_nhds (hclW hx.1)))).eq
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, Tρ, Matrix.submatrix_apply,
        Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      have hkl : mongeAmpereHessian ρ x k l = mongeAmpereHessian ρ x l k := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hHsym l) k
      rw [hkl]; ring
    have heig_ge : ∀ i : Fin m, c ≤ hTρ_herm.eigenvalues i := fun i ↦ by
      let u := hTρ_herm.eigenvectorBasis i
      let v : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (Q *ᵥ Fin.cons 0 u.ofLp)
      have hv_norm : ‖v‖ ^ 2 = 1 := by
        have hdot : (Q *ᵥ Fin.cons 0 u.ofLp) ⬝ᵥ (Q *ᵥ Fin.cons 0 u.ofLp) =
            Fin.cons 0 u.ofLp ⬝ᵥ Fin.cons 0 u.ofLp := by
          rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQtQ,
            Matrix.one_mulVec]
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        dsimp only [v]
        rw [hdot, show Fin.cons (0 : ℝ) u.ofLp ⬝ᵥ Fin.cons 0 u.ofLp = u.ofLp ⬝ᵥ u.ofLp by
          simp [dotProduct, Fin.sum_univ_succ]]
        have hsq : ⟪u, u⟫_ℝ = 1 := by
          rw [real_inner_self_eq_norm_sq, hTρ_herm.eigenvectorBasis.orthonormal.1 i, one_pow]
        rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hsq
      have hq_eq : u.ofLp ⬝ᵥ (Tρ *ᵥ u.ofLp) = ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ := by
        rw [TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left,
          ← dotProduct_mongeAmpereHessian_mulVec]
        dsimp only [v, Tρ]
        have hcons : u.ofLp ⬝ᵥ ((Qᵀ * mongeAmpereHessian ρ x * Q).submatrix Fin.succ Fin.succ *ᵥ
            u.ofLp) =
            Fin.cons 0 u.ofLp ⬝ᵥ ((Qᵀ * mongeAmpereHessian ρ x * Q) *ᵥ Fin.cons 0 u.ofLp) := by
          simp [dotProduct, Matrix.mulVec, Fin.sum_univ_succ]
        rw [hcons, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          dotProduct_mulVec, Matrix.vecMul_transpose]
      have hsc := hρ_sc x (hclW hx.1) v
      rw [hv_norm, mul_one, ← hq_eq] at hsc
      rw [hTρ_herm.eigenvalues_eq i]; simpa only [RCLike.re_to_real, star_trivial] using hsc
    have hdet_ge : c ^ m ≤ Tρ.det := by
      rw [hTρ_herm.det_eq_prod_eigenvalues]
      calc c ^ m = ∏ _i : Fin m, c := by simp
        _ ≤ ∏ i : Fin m, hTρ_herm.eigenvalues i :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hc.le) (fun i _ ↦ heig_ge i)
    have hK_eq : boundaryGaussCurvature ρ x = (‖∇ ρ x‖ ^ m)⁻¹ * Tρ.det := by
      rw [boundaryGaussCurvature_apply, mongeAmpereCofactor_def,
        show (-(↑(m + 1) - 1 : ℤ)) = -(m : ℤ) by omega, _root_.zpow_neg, zpow_natCast, ← hQ0]
      exact congrArg ((‖∇ ρ x‖ ^ m)⁻¹ * ·)
        (dotProduct_adjugate_eq_det_tangential (mongeAmpereHessian ρ x) Q hQtQ hdetQ)
    rw [hK_eq, div_pow, div_eq_inv_mul]
    exact mul_le_mul (inv_anti₀ (pow_pos hgp m) (pow_le_pow_left₀ hgp.le hgx_le m)) hdet_ge
      (by positivity) (by positivity)

/-- Algebraic perturbation bound for `det(t • A + B) - t^m * det A`. -/
private lemma det_smul_add_sub_det_mul_pow_le {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    {M_A M_B : ℝ} (hMA : 0 ≤ M_A) (hMB : 0 ≤ M_B)
    (hA : ∀ i j, |A i j| ≤ M_A) (hB : ∀ i j, |B i j| ≤ M_B) (t : ℝ) :
    |(t • A + B).det - t ^ m * A.det| ≤
      (m.factorial : ℝ) * m * M_B * (|t| * M_A + M_B) ^ (m - 1) := by
  have hprod_diff : ∀ (s : Finset (Fin m)) (a b : Fin m → ℝ),
      (∀ k ∈ s, |a k| ≤ |t| * M_A) → (∀ k ∈ s, |b k| ≤ M_B) →
      |∏ k ∈ s, (a k + b k) - ∏ k ∈ s, a k| ≤
        (|t| * M_A + M_B) ^ s.card - (|t| * M_A) ^ s.card := by
    intro s a b ha hb
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.card_insert_of_notMem hk,
        pow_succ, pow_succ]
      have ha_k := ha k (Finset.mem_insert_self k s)
      have hb_k := hb k (Finset.mem_insert_self k s)
      have hpa : |∏ j ∈ s, a j| ≤ (|t| * M_A) ^ s.card := by
        rw [Finset.abs_prod]
        exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
          (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))).trans (by simp)
      have hih := ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hb j (Finset.mem_insert_of_mem hj))
      rw [show (a k + b k) * ∏ j ∈ s, (a j + b j) - a k * ∏ j ∈ s, a j =
        (a k + b k) * (∏ j ∈ s, (a j + b j) - ∏ j ∈ s, a j) + b k * ∏ j ∈ s, a j by ring]
      have h1 : |a k + b k| ≤ |t| * M_A + M_B := (abs_add_le _ _).trans (add_le_add ha_k hb_k)
      have hnn1 : 0 ≤ (|t| * M_A + M_B) ^ s.card - (|t| * M_A) ^ s.card :=
        sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) (by linarith) _)
      calc |(a k + b k) * (∏ j ∈ s, (a j + b j) - ∏ j ∈ s, a j) + b k * ∏ j ∈ s, a j|
          ≤ |a k + b k| * |∏ j ∈ s, (a j + b j) - ∏ j ∈ s, a j| + |b k| * |∏ j ∈ s, a j| :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ (|t| * M_A + M_B) * ((|t| * M_A + M_B) ^ s.card - (|t| * M_A) ^ s.card) +
              M_B * (|t| * M_A) ^ s.card := by gcongr
        _ = (|t| * M_A + M_B) ^ s.card * (|t| * M_A + M_B) - (|t| * M_A) ^ s.card * (|t| * M_A) :=
            by ring
  have hpow_sub : (|t| * M_A + M_B) ^ m - (|t| * M_A) ^ m ≤
      (m : ℝ) * M_B * (|t| * M_A + M_B) ^ (m - 1) := by
    let x := |t| * M_A; let y := |t| * M_A + M_B
    have hdiff : y ^ m - x ^ m = (y - x) * ∑ k ∈ Finset.range m, y ^ k * x ^ (m - 1 - k) := by
      simpa [mul_comm] using (geom_sum₂_mul y x m).symm
    have hsum : ∑ k ∈ Finset.range m, y ^ k * x ^ (m - 1 - k) ≤ (m : ℝ) * y ^ (m - 1) := by
      calc ∑ k ∈ Finset.range m, y ^ k * x ^ (m - 1 - k)
          ≤ ∑ k ∈ Finset.range m, y ^ k * y ^ (m - 1 - k) :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (by dsimp only [x, y]; linarith) _) (by positivity)
        _ = ∑ _k ∈ Finset.range m, y ^ (m - 1) := Finset.sum_congr rfl fun k hk ↦ by
            rw [← pow_add, Nat.add_sub_cancel' (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))]
        _ = (m : ℝ) * y ^ (m - 1) := by simp
    rw [hdiff, show y - x = M_B by dsimp only [x, y]; ring]
    nlinarith [mul_le_mul_of_nonneg_left hsum hMB]
  have hdet_eq : (t • A + B).det - t ^ m * A.det =
      ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) *
        (∏ k : Fin m, (t * A (σ k) k + B (σ k) k) - ∏ k : Fin m, (t * A (σ k) k)) := by
    rw [Matrix.det_apply', Matrix.det_apply', Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have htm : t ^ m * ((Equiv.Perm.sign σ : ℝ) * ∏ k : Fin m, A (σ k) k) =
        (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin m, (t * A (σ k) k) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
    rw [htm, ← mul_sub]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hdet_eq]
  calc |∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) *
          (∏ k : Fin m, (t * A (σ k) k + B (σ k) k) - ∏ k : Fin m, (t * A (σ k) k))|
      ≤ ∑ σ : Equiv.Perm (Fin m), |(Equiv.Perm.sign σ : ℝ) *
          (∏ k : Fin m, (t * A (σ k) k + B (σ k) k) - ∏ k : Fin m, (t * A (σ k) k))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), ((m : ℝ) * M_B * (|t| * M_A + M_B) ^ (m - 1)) :=
        Finset.sum_le_sum fun σ _ ↦ by
          rw [abs_mul, show |(Equiv.Perm.sign σ : ℝ)| = 1 by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h], one_mul]
          have hterm := hprod_diff Finset.univ (fun k ↦ t * A (σ k) k) (fun k ↦ B (σ k) k)
            (fun k _ ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hA _ _) (abs_nonneg t))
            (fun k _ ↦ hB _ _)
          simp only [Finset.card_univ, Fintype.card_fin] at hterm
          exact hterm.trans hpow_sub
    _ = (m.factorial : ℝ) * m * M_B * (|t| * M_A + M_B) ^ (m - 1) := by
        simp [Fintype.card_perm, Fintype.card_fin, mul_assoc]

/-- Elementary power inequality `(a * b + c)^k ≤ 2^k * max(b^k, c^k) * (1 + a^k)`. -/
private lemma pow_mul_add_le_const_mul {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (k : ℕ) : (a * b + c) ^ k ≤ 2 ^ k * max (b ^ k) (c ^ k) * (1 + a ^ k) := by
  have h1 : a * b + c ≤ 2 * max (a * b) c := by
    linarith [le_max_left (a * b) c, le_max_right (a * b) c]
  calc (a * b + c) ^ k ≤ (2 * max (a * b) c) ^ k := pow_le_pow_left₀ (by positivity) h1 k
    _ = 2 ^ k * max ((a * b) ^ k) (c ^ k) := by
        rw [mul_pow]; congr 1
        rcases le_total (a * b) c with h | h
        · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (by positivity) h _)]
        · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hc h _)]
    _ ≤ 2 ^ k * (b ^ k * a ^ k + c ^ k) := by
        gcongr; rw [mul_pow, mul_comm (a ^ k)]
        exact max_le (le_add_of_nonneg_right (by positivity))
          (le_add_of_nonneg_left (by positivity))
    _ ≤ 2 ^ k * max (b ^ k) (c ^ k) * (1 + a ^ k) := by
        rw [mul_assoc]; gcongr
        nlinarith [le_max_left (b ^ k) (c ^ k), le_max_right (b ^ k) (c ^ k), pow_nonneg ha k]

/-- Uniform bilinear Hessian bound on compact `frontier Ω` for `f ∈ C²(W)` (`closure Ω ⊆ W`). -/
private lemma exists_frontier_hessian_bound {n : ℕ} {Ω W : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hbdd : Bornology.IsBounded Ω) (hW : IsOpen W)
    (hclW : closure Ω ⊆ W) (hf : ContDiffOn ℝ 2 f W) :
    ∃ M ≥ 0, ∀ x ∈ frontier Ω, ∀ v w, ‖v‖ = 1 → ‖w‖ = 1 → |⟪fderiv ℝ (∇ f) x v, w⟫_ℝ| ≤ M := by
  have hcomp_fr : IsCompact (frontier Ω) :=
    hbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨M, hM⟩ := hcomp_fr.exists_bound_of_continuousOn fun x hx ↦
    ((hf.contDiffAt (hW.mem_nhds (hclW hx.1))).gradient_right (m := 1)
      (by norm_num)).continuousAt_fderiv one_ne_zero |>.norm.continuousWithinAt
  refine ⟨max M 0, le_max_right _ _, fun x hx v w hv hw ↦ ?_⟩
  calc |⟪fderiv ℝ (∇ f) x v, w⟫_ℝ| ≤ ‖fderiv ℝ (∇ f) x‖ * ‖v‖ * ‖w‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg w))
    _ ≤ max M 0 := by
        rw [hv, hw, mul_one, mul_one]
        exact (show ‖fderiv ℝ (∇ f) x‖ ≤ M by
          simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hM x hx).trans
          (le_max_left _ _)

/-- Leibniz determinant bound `|det A| ≤ m! * M^m` for `m × m` matrices with `|A i j| ≤ M`. -/
private lemma abs_det_le_factorial_mul_pow {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) {M : ℝ}
    (hA : ∀ i j, |A i j| ≤ M) : |A.det| ≤ (m.factorial : ℝ) * M ^ m := by
  rw [Matrix.det_apply']
  calc |∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin m, A (σ k) k|
      ≤ ∑ σ : Equiv.Perm (Fin m), |(Equiv.Perm.sign σ : ℝ) * ∏ k : Fin m, A (σ k) k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), M ^ m := Finset.sum_le_sum fun σ _ ↦ by
        rw [abs_mul, show |(Equiv.Perm.sign σ : ℝ)| = 1 by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h], one_mul,
          Finset.abs_prod]
        exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ hA _ _).trans (by simp)
    _ = (m.factorial : ℝ) * M ^ m := by simp [Fintype.card_perm, Fintype.card_fin]

/-- Elementary power-difference estimate `|t^m - s^m| ≤ m * |t - s| * R^(m-1)` for `|t|, |s| ≤ R`.
-/
private lemma abs_pow_sub_pow_le {t s R : ℝ} {m : ℕ} (ht : |t| ≤ R) (hs : |s| ≤ R) :
    |t ^ m - s ^ m| ≤ (m : ℝ) * |t - s| * R ^ (m - 1) := by
  have hR : 0 ≤ R := (abs_nonneg t).trans ht
  have hdiff : t ^ m - s ^ m = (t - s) * ∑ k ∈ Finset.range m, t ^ k * s ^ (m - 1 - k) := by
    simpa [mul_comm] using (geom_sum₂_mul t s m).symm
  rw [hdiff, abs_mul]
  have hsum : |∑ k ∈ Finset.range m, t ^ k * s ^ (m - 1 - k)| ≤ (m : ℝ) * R ^ (m - 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.range m, |t ^ k * s ^ (m - 1 - k)|
        ≤ ∑ k ∈ Finset.range m, R ^ k * R ^ (m - 1 - k) := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul, abs_pow, abs_pow]
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg t) ht k)
            (pow_le_pow_left₀ (abs_nonneg s) hs _) (by positivity) (by positivity)
      _ = ∑ _k ∈ Finset.range m, R ^ (m - 1) := Finset.sum_congr rfl fun k hk ↦ by
          rw [← pow_add, Nat.add_sub_cancel' (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))]
      _ = (m : ℝ) * R ^ (m - 1) := by simp
  have := mul_le_mul_of_nonneg_left hsum (abs_nonneg (t - s)); linarith

/-- Tangential Hessian decomposition in an adapted orthonormal frame `Q` whose `0`-th column is
`ν = outwardUnitNormal ρ x`: `T_u = (⟪∇u - ∇φ, ν⟫ / ‖∇ρ‖) • T_ρ + T_φ`. -/
private lemma tangential_hessian_matrix_decomp {m : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin (m + 1)))} {ρ φ u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {x : EuclideanSpace ℝ (Fin (m + 1))} {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hW : IsOpen W) (hclW : closure Ω ⊆ W) (hρ : ContDiffOn ℝ 2 ρ W)
    (hsign : ∀ y ∈ W, y ∈ Ω ↔ ρ y < 0) (hfr : ∀ y ∈ frontier Ω, ρ y = 0 ∧ ∇ ρ y ≠ 0)
    (hφ : ContDiffOn ℝ 2 φ W) (hu : ContDiffOn ℝ 2 u W) (huφ : Set.EqOn u φ (frontier Ω))
    (hx : x ∈ frontier Ω) (hQtQ : Qᵀ * Q = 1)
    (hQ0 : Q *ᵥ Pi.single (0 : Fin (m + 1)) 1 = WithLp.ofLp (outwardUnitNormal ρ x)) :
    (Qᵀ * mongeAmpereHessian u x * Q).submatrix Fin.succ Fin.succ =
      (⟪∇ u x, outwardUnitNormal ρ x⟫_ℝ - ⟪∇ φ x, outwardUnitNormal ρ x⟫_ℝ) •
        ((‖∇ ρ x‖)⁻¹ • (Qᵀ * mongeAmpereHessian ρ x * Q).submatrix Fin.succ Fin.succ) +
      (Qᵀ * mongeAmpereHessian φ x * Q).submatrix Fin.succ Fin.succ := by
  ext i j
  have horth : ∀ k : Fin m,
      ⟪WithLp.toLp 2 (fun l ↦ Q l k.succ), outwardUnitNormal ρ x⟫_ℝ = 0 := fun k ↦ by
    have h1 := congrFun (congrFun hQtQ k.succ) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_ne (Fin.succ_ne_zero k)]
      at h1
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ← hQ0]
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply, mul_comm] using h1
  have htan := tangential_hessian_eq_of_eqOn_frontier hW hclW hρ hsign hfr (hu.sub hφ)
    (fun y hy ↦ sub_eq_zero.mpr (huφ hy)) hx (horth i) (horth j)
  have hux := hu.contDiffAt (hW.mem_nhds (hclW hx.1))
  have hφx := hφ.contDiffAt (hW.mem_nhds (hclW hx.1))
  have hgg : ∇ (fun y ↦ u y - φ y) x = ∇ u x - ∇ φ x :=
    TauCeti.gradient_sub (hux.differentiableAt two_ne_zero) (hφx.differentiableAt two_ne_zero)
  have hlin : fderiv ℝ (∇ (fun y ↦ u y - φ y)) x = fderiv ℝ (∇ u) x - fderiv ℝ (∇ φ) x := by
    have hev : ∇ (fun y ↦ u y - φ y) =ᶠ[𝓝 x] fun y ↦ ∇ u y - ∇ φ y := by
      filter_upwards [hux.eventually (by norm_num), hφx.eventually (by norm_num)] with y h1 h2
      exact TauCeti.gradient_sub (h1.differentiableAt two_ne_zero) (h2.differentiableAt two_ne_zero)
    rw [hev.fderiv_eq, fderiv_fun_sub
      ((hux.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      ((hφx.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply]
  rw [orthog_conj_hessian_entry, orthog_conj_hessian_entry, orthog_conj_hessian_entry]
  rw [hlin, hgg, sub_apply, inner_sub_left, inner_sub_left, div_eq_mul_inv] at htan
  linarith

/-- Uniform asymptotic expansion of `ν ⬝ᵥ (cof(D²u) *ᵥ ν)` on `frontier Ω` for `n ≥ 2`:
`|ν ⬝ᵥ (cof(D²u) *ᵥ ν) - K(x) ⟪∇u, ν⟫^{n-1}| ≤ C_E (1 + (max 0 ⟪∇u, ν⟫)^{n-2})`. -/
theorem normalCofactor_gaussCurvature_expansion {n : ℕ} (hn : 2 ≤ n)
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hbdd : Bornology.IsBounded Ω) (hW : IsOpen W) (hclW : closure Ω ⊆ W)
    (hρ : ContDiffOn ℝ 2 ρ W) (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfr : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0) (hφ : ContDiffOn ℝ 2 φ W) :
    ∃ C_E ≥ 0, ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiffOn ℝ 2 u W → ConvexOn ℝ Ω u →
      Set.EqOn u φ (frontier Ω) → ∀ x ∈ frontier Ω,
        |WithLp.ofLp (outwardUnitNormal ρ x) ⬝ᵥ
            (mongeAmpereCofactor u x *ᵥ WithLp.ofLp (outwardUnitNormal ρ x)) -
          boundaryGaussCurvature ρ x * ⟪∇ u x, outwardUnitNormal ρ x⟫_ℝ ^ (n - 1)| ≤
            C_E * (1 + (max 0 ⟪∇ u x, outwardUnitNormal ρ x⟫_ℝ) ^ (n - 2)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hcomp_fr : IsCompact (frontier Ω) :=
    hbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨M_ρ, hM_ρ, hbd_ρ⟩ := exists_frontier_hessian_bound hbdd hW hclW hρ
  obtain ⟨M_φ, hM_φ, hbd_φ⟩ := exists_frontier_hessian_bound hbdd hW hclW hφ
  obtain ⟨Mφ1_raw, hMφ1_raw⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn fun x hx ↦
    ((hφ.contDiffAt (hW.mem_nhds (hclW hx))).gradient_right (m := 1)
      (by norm_num)).continuousAt.norm.continuousWithinAt
  let Mφ1 : ℝ := max Mφ1_raw 0
  have hMφ1 : 0 ≤ Mφ1 := le_max_right _ _
  have hφ_grad : ∀ x ∈ closure Ω, ‖∇ φ x‖ ≤ Mφ1 := fun x hx ↦
    (show ‖∇ φ x‖ ≤ Mφ1_raw by
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hMφ1_raw x hx).trans
      (le_max_left _ _)
  obtain ⟨g_min, hg_min, hbd_g⟩ : ∃ g_min > 0, ∀ x ∈ frontier Ω, g_min ≤ ‖∇ ρ x‖ := by
    rcases (frontier Ω).eq_empty_or_nonempty with hem | hne
    · exact ⟨1, one_pos, fun x hx ↦ (hem ▸ hx).elim⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := hcomp_fr.exists_isMinOn hne fun x hx ↦
        ((hρ.contDiffAt (hW.mem_nhds (hclW hx.1))).gradient_right (m := 1)
          (by norm_num)).continuousAt.norm.continuousWithinAt
      exact ⟨‖∇ ρ x₀‖, norm_pos_iff.mpr (hfr x₀ hx₀).2, fun x hx ↦ hmin hx⟩
  let M_A := M_ρ / g_min; have hMA : 0 ≤ M_A := div_nonneg hM_ρ hg_min.le
  let K_max : ℝ := (m.factorial : ℝ) * M_A ^ m
  let C₁ := (m.factorial : ℝ) * m * M_φ *
    ((2 : ℝ) ^ (m - 1) * max (M_A ^ (m - 1)) ((2 * Mφ1 * M_A + M_φ) ^ (m - 1)))
  let C₂ := K_max * (m : ℝ) * Mφ1 * ((2 : ℝ) ^ (m - 1) * max 1 ((2 * Mφ1) ^ (m - 1)))
  refine ⟨C₁ + C₂, by positivity, fun {u} hu hu_conv huφ x hx ↦ ?_⟩
  set ν := outwardUnitNormal ρ x
  have hgp : 0 < ‖∇ ρ x‖ := norm_pos_iff.mpr (hfr x hx).2
  have hν_norm : ‖ν‖ = 1 := norm_outwardUnitNormal (hfr x hx).2
  obtain ⟨Q, hQtQ, hdetQ, hQ0⟩ := exists_orthog_matrix_mulVec_zero hν_norm
  let Tu := (Qᵀ * mongeAmpereHessian u x * Q).submatrix Fin.succ Fin.succ
  let Tρ := (Qᵀ * mongeAmpereHessian ρ x * Q).submatrix Fin.succ Fin.succ
  let Tφ := (Qᵀ * mongeAmpereHessian φ x * Q).submatrix Fin.succ Fin.succ
  let s : ℝ := ⟪∇ u x, ν⟫_ℝ; let a : ℝ := ⟪∇ φ x, ν⟫_ℝ; let t : ℝ := s - a; let p : ℝ := max 0 s
  have hcol_norm : ∀ j : Fin m, ‖WithLp.toLp 2 (fun k ↦ Q k j.succ)‖ = 1 := fun j ↦ by
    have h1 := congrFun (congrFun hQtQ j.succ) j.succ
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
    have hsq : ‖WithLp.toLp 2 (fun k ↦ Q k j.succ)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simpa only [RCLike.inner_apply, conj_trivial] using h1
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun k ↦ Q k j.succ))]
  have hTu_eq : Tu = t • ((‖∇ ρ x‖)⁻¹ • Tρ) + Tφ :=
    tangential_hessian_matrix_decomp hW hclW hρ hsign hfr hφ hu huφ hx hQtQ hQ0
  have hK_eq : boundaryGaussCurvature ρ x = ((‖∇ ρ x‖)⁻¹ • Tρ).det := by
    rw [boundaryGaussCurvature_apply, mongeAmpereCofactor_def,
      show (-(↑m.succ - 1 : ℤ)) = -(m : ℤ) by omega, _root_.zpow_neg, zpow_natCast, ← hQ0,
      dotProduct_adjugate_eq_det_tangential (mongeAmpereHessian ρ x) Q hQtQ hdetQ,
      Matrix.det_smul, Fintype.card_fin, inv_pow]
  have hU_eq : WithLp.ofLp ν ⬝ᵥ (mongeAmpereCofactor u x *ᵥ WithLp.ofLp ν) = Tu.det := by
    rw [mongeAmpereCofactor_def, ← hQ0]
    exact dotProduct_adjugate_eq_det_tangential (mongeAmpereHessian u x) Q hQtQ hdetQ
  have hbd_A : ∀ i j, |((‖∇ ρ x‖)⁻¹ • Tρ) i j| ≤ M_A := fun i j ↦ by
    simp only [Matrix.smul_apply, smul_eq_mul, Tρ, Matrix.submatrix_apply, abs_mul,
      abs_of_pos (inv_pos.mpr hgp)]
    rw [orthog_conj_hessian_entry, inv_mul_eq_div]
    exact div_le_div₀ hM_ρ (hbd_ρ x hx _ _ (hcol_norm i) (hcol_norm j)) hg_min (hbd_g x hx)
  have hbd_B : ∀ i j, |Tφ i j| ≤ M_φ := fun i j ↦ by
    simp only [Tφ, Matrix.submatrix_apply]; rw [orthog_conj_hessian_entry]
    exact hbd_φ x hx _ _ (hcol_norm i) (hcol_norm j)
  have hK_le : |boundaryGaussCurvature ρ x| ≤ K_max := by
    rw [hK_eq]; exact abs_det_le_factorial_mul_pow _ hbd_A
  have hs_lo : -Mφ1 ≤ s := inner_gradient_ge_neg_of_convexOn_eqOn_frontier hbdd hW hclW
    (hρ.of_le one_le_two) hsign hfr (hu.of_le one_le_two) hu_conv (hφ.of_le one_le_two) huφ
    hφ_grad x hx
  have ha_bd : |a| ≤ Mφ1 :=
    (abs_real_inner_le_norm _ _).trans (by rw [hν_norm, mul_one]; exact hφ_grad x hx.1)
  have hs_abs : |s| ≤ p + Mφ1 :=
    abs_le.mpr ⟨by linarith [le_max_left 0 s], by linarith [le_max_right 0 s]⟩
  have ht_abs : |t| ≤ p + 2 * Mφ1 := by have := abs_sub s a; dsimp only [t]; linarith
  have hdet_bd := det_smul_add_sub_det_mul_pow_le ((‖∇ ρ x‖)⁻¹ • Tρ) Tφ hMA hM_φ hbd_A hbd_B t
  rw [← hTu_eq, ← hU_eq, ← hK_eq, mul_comm (t ^ m)] at hdet_bd
  have hterm1 : |WithLp.ofLp ν ⬝ᵥ (mongeAmpereCofactor u x *ᵥ WithLp.ofLp ν) -
      boundaryGaussCurvature ρ x * t ^ m| ≤ C₁ * (1 + p ^ (m - 1)) := by
    have h1 : (|t| * M_A + M_φ) ^ (m - 1) ≤ (p * M_A + (2 * Mφ1 * M_A + M_φ)) ^ (m - 1) :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) _
    have h2 := pow_mul_add_le_const_mul (le_max_left 0 s) hMA
      (show 0 ≤ 2 * Mφ1 * M_A + M_φ by positivity) (m - 1)
    calc _ ≤ (m.factorial : ℝ) * m * M_φ * (|t| * M_A + M_φ) ^ (m - 1) := hdet_bd
      _ ≤ (m.factorial : ℝ) * m * M_φ * (p * M_A + (2 * Mφ1 * M_A + M_φ)) ^ (m - 1) := by gcongr
      _ ≤ C₁ * (1 + p ^ (m - 1)) := by
          dsimp only [C₁]; nlinarith [show 0 ≤ (m.factorial : ℝ) * m * M_φ by positivity]
  have hterm2 : |boundaryGaussCurvature ρ x * (t ^ m - s ^ m)| ≤ C₂ * (1 + p ^ (m - 1)) := by
    rw [abs_mul]
    have hpow := abs_pow_sub_pow_le (m := m) ht_abs (show |s| ≤ p + 2 * Mφ1 by linarith)
    rw [show t - s = -a by dsimp only [t]; ring, abs_neg] at hpow
    have hpow2 : |t ^ m - s ^ m| ≤ (m : ℝ) * Mφ1 * (p + 2 * Mφ1) ^ (m - 1) :=
      hpow.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_bd (by positivity))
        (by positivity))
    have h1 := pow_mul_add_le_const_mul (le_max_left 0 s) zero_le_one
      (show 0 ≤ 2 * Mφ1 by positivity) (m - 1)
    simp only [mul_one, one_pow] at h1
    calc |boundaryGaussCurvature ρ x| * |t ^ m - s ^ m|
        ≤ K_max * ((m : ℝ) * Mφ1 * (p + 2 * Mφ1) ^ (m - 1)) :=
          mul_le_mul hK_le hpow2 (abs_nonneg _) (by positivity)
      _ ≤ C₂ * (1 + p ^ (m - 1)) := by
          dsimp only [C₂]; nlinarith [show 0 ≤ K_max * (m : ℝ) * Mφ1 by positivity]
  rw [show m.succ - 1 = m by omega, show m.succ - 2 = m - 1 by omega]
  have htri : |WithLp.ofLp ν ⬝ᵥ (mongeAmpereCofactor u x *ᵥ WithLp.ofLp ν) -
      boundaryGaussCurvature ρ x * s ^ m| ≤
      |WithLp.ofLp ν ⬝ᵥ (mongeAmpereCofactor u x *ᵥ WithLp.ofLp ν) -
        boundaryGaussCurvature ρ x * t ^ m| +
      |boundaryGaussCurvature ρ x * (t ^ m - s ^ m)| := by
    rw [show WithLp.ofLp ν ⬝ᵥ (mongeAmpereCofactor u x *ᵥ WithLp.ofLp ν) -
        boundaryGaussCurvature ρ x * s ^ m =
      (WithLp.ofLp ν ⬝ᵥ (mongeAmpereCofactor u x *ᵥ WithLp.ofLp ν) -
        boundaryGaussCurvature ρ x * t ^ m) +
      boundaryGaussCurvature ρ x * (t ^ m - s ^ m) by ring]
    exact abs_add_le _ _
  linarith

end TangentialCurvature

end TauCeti.PDE

end
