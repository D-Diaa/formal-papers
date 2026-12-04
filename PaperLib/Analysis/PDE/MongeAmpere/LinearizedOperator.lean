module

public import PaperLib.Analysis.PDE.MongeAmpere.BoundaryRegularity
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Analysis.PDE.MaximumPrinciple.ContactSet

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.PDE.MaximumPrinciple.AleksandrovBakelmanPucci.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Linearized Monge–Ampère Operators with Drift, Section Covariance, and ABP Maximum Principle

standard Lean axioms Layer-3 analytical foundation for linearized Monge–Ampère equations with
bounded drift on
`EuclideanSpace ℝ (Fin n)` (`n ≥ 1`):

* Classical and strong operators `L_{u, b} v = tr(cof(D²u) D²v) + ⟪b, ∇v⟫`, their pointwise
  linearity, and classical–strong compatibility on `W^{2,p}(Ω, μ)`.
* Exact unimodular affine section covariance under `T(z) = y + √h • A⁻¹ z` (`det A = 1`):
  section normalization `S_{u'}(0, t) = T⁻¹(S_u(y, t h))`, convexity and `C²` regularity of the
  rescaled potential `u'`, half-dilation inclusion `(1 / 2) • S'_1 ⊆ S'_{1/2}`, exact Hessian,
  determinant, cofactor, operator (`L_{u', b'} v'(z) = h (L_{u, b} v)(T z)`), and `Lⁿ` norm
  (`‖f'‖_{Lⁿ(T⁻¹ S)} = √h ‖f‖_{Lⁿ(S)}`) transformation identities.
* Base-case (under standard Lean axioms) and degenerate sharpness witnesses: constant and affine
  solutions, quadratic
  paraboloid and radial bowl reductions, 1D reduction, and the 2D degenerate potential
  `u(x) = x₀² / 2` with oscillating solutions `v_k(x) = sin(k x₀)` refuting any uniform interior
  Hölder estimate without `det D²u ≥ lam > 0`.
* The (under standard Lean axioms) Aleksandrov–Bakelman–Pucci (ABP) maximum principle with bounded
  drift for classical
  `C²(Ω) ∩ C(closure Ω)` solutions of `L_{u, b} v = f` on bounded open sets `Ω ⊆ ℝⁿ`.

## Main declarations

* `TauCeti.PDE.linearizedMongeAmpereDriftOp`,
  `TauCeti.PDE.strongLinearizedMongeAmpereDriftOp`,
  `TauCeti.PDE.strongLinearizedMongeAmpereDriftOp_ae_eq_of_contDiffOn`.
* `TauCeti.PDE.mongeAmpereSectionMap`, `TauCeti.PDE.mongeAmpereSectionPotential`,
  `TauCeti.PDE.mongeAmpereSectionSol`, `TauCeti.PDE.mongeAmpereSectionDrift`,
  `TauCeti.PDE.mongeAmpereSectionRHS`, `TauCeti.PDE.mongeAmpereSection_convexSection`,
  `TauCeti.PDE.mongeAmpereSectionPotential_props`,
  `TauCeti.PDE.half_smul_mem_mongeAmpereSection_half`,
  `TauCeti.PDE.mongeAmpere_sectionPotential_identities`,
  `TauCeti.PDE.linearizedMongeAmpereDriftOp_sectionRescale`,
  `TauCeti.PDE.mongeAmpereSectionRHS_memLp_and_eLpNorm`.
* `TauCeti.PDE.linearizedMongeAmpereDriftOp_const`,
  `TauCeti.PDE.linearizedMongeAmpereDriftOp_affine`,
  `TauCeti.PDE.linearizedMongeAmpereDriftOp_mongeAmpereParaboloid`,
  `TauCeti.PDE.linearizedMongeAmpereDriftOp_mongeAmpereBowl`,
  `TauCeti.PDE.linearizedMongeAmpereDriftOp_oneDim`,
  `TauCeti.PDE.linearizedMongeAmpere_degenerate_sharpness_witness`.
* `TauCeti.PDE.linearizedMongeAmpere_abp_drift_estimate`.
-/

public section

noncomputable section

open PaperLib.PDE (det_mongeAmpereCofactor det_mongeAmpereHessian
  dotProduct_mongeAmpereHessian_mulVec mongeAmpereCofactor mongeAmpereCofactor_apply
  mongeAmpereCofactor_def mongeAmpereCofactor_mongeAmpereParaboloid mongeAmpereCofactor_posDef
  mongeAmpereDet mongeAmpereHessian mongeAmpereHessian_apply mongeAmpereHessian_isSymm
  mongeAmpereHessian_posSemidef_of_convexOn)
namespace TauCeti.PDE

open Filter InnerProductSpace Laplacian Matrix MeasureTheory Metric Module Set
  TopologicalSpace Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace

/-! ### Section 1: Classical and strong linearized Monge–Ampère operators with drift -/

section Operators

variable {n : ℕ}

/-- Classical linearized Monge–Ampère operator with drift `b` around a potential `u`:
`L_{u, b} v(x) = ∑_{i,j} (cof D²u(x))_{ij} ∂_i ∂_j v(x) + ⟪b(x), ∇v(x)⟫`. -/
def linearizedMongeAmpereDriftOp (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  nonDivergenceOp (mongeAmpereCofactor u) b 0 v x

/-- Function-level unfolding of `linearizedMongeAmpereDriftOp`. -/
theorem linearizedMongeAmpereDriftOp_def (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    linearizedMongeAmpereDriftOp u b v = nonDivergenceOp (mongeAmpereCofactor u) b 0 v := by rfl

/-- Pointwise evaluation of `linearizedMongeAmpereDriftOp`. -/
@[simp, grind =]
theorem linearizedMongeAmpereDriftOp_apply (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    linearizedMongeAmpereDriftOp u b v x = nonDivergenceOp (mongeAmpereCofactor u) b 0 v x := by
  rfl

/-- Coordinate and inner-product expansion of `linearizedMongeAmpereDriftOp`. -/
theorem linearizedMongeAmpereDriftOp_eq_sum_add_inner (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    linearizedMongeAmpereDriftOp u b v x =
      (∑ i, ∑ j, mongeAmpereCofactor u x i j *
        fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
      ⟪b x, ∇ v x⟫_ℝ := by
  rw [linearizedMongeAmpereDriftOp_apply, nonDivergenceOp_apply, Pi.zero_apply, zero_mul, add_zero,
    real_inner_comm]
  simp [gradient]

/-- Matrix trace expansion `tr(cof(D²u) D²v) + ⟪b, ∇v⟫` at any `C²` point of `v`. -/
theorem linearizedMongeAmpereDriftOp_eq_trace_add_inner (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hv : ContDiffAt ℝ 2 v x) :
    linearizedMongeAmpereDriftOp u b v x =
      Matrix.trace (mongeAmpereCofactor u x * mongeAmpereHessian v x) + ⟪b x, ∇ v x⟫_ℝ := by
  rw [linearizedMongeAmpereDriftOp_eq_sum_add_inner, Matrix.trace]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mongeAmpereHessian_apply, ← Matrix.transpose_apply (mongeAmpereHessian v x) i j,
    (mongeAmpereHessian_isSymm hv).eq]

/-- `linearizedMongeAmpereDriftOp` vanishes on `0`. -/
theorem linearizedMongeAmpereDriftOp_zero (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    linearizedMongeAmpereDriftOp u b 0 x = 0 := nonDivergenceOp_zero _ _ _ _

/-- `linearizedMongeAmpereDriftOp` commutes with negation. -/
theorem linearizedMongeAmpereDriftOp_neg (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    linearizedMongeAmpereDriftOp u b (-v) x = -linearizedMongeAmpereDriftOp u b v x :=
  nonDivergenceOp_neg _ _ _ _ _

/-- Pointwise additivity of `linearizedMongeAmpereDriftOp` at `C²` points. -/
theorem linearizedMongeAmpereDriftOp_add (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {v w : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hv : ContDiffAt ℝ 2 v x) (hw : ContDiffAt ℝ 2 w x) :
    linearizedMongeAmpereDriftOp u b (v + w) x =
      linearizedMongeAmpereDriftOp u b v x + linearizedMongeAmpereDriftOp u b w x :=
  nonDivergenceOp_add _ _ _ hv hw

/-- Pointwise subtractivity of `linearizedMongeAmpereDriftOp` at `C²` points. -/
theorem linearizedMongeAmpereDriftOp_sub (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {v w : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hv : ContDiffAt ℝ 2 v x) (hw : ContDiffAt ℝ 2 w x) :
    linearizedMongeAmpereDriftOp u b (v - w) x =
      linearizedMongeAmpereDriftOp u b v x - linearizedMongeAmpereDriftOp u b w x :=
  nonDivergenceOp_sub _ _ _ hv hw

/-- Pointwise scalar homogeneity of `linearizedMongeAmpereDriftOp`. -/
theorem linearizedMongeAmpereDriftOp_smul (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    linearizedMongeAmpereDriftOp u b (r • v) x = r * linearizedMongeAmpereDriftOp u b v x :=
  nonDivergenceOp_smul _ _ _ r v x

/-- Strong linearized Monge–Ampère operator with drift acting on `W^{2,p}(Ω, μ)`. -/
def strongLinearizedMongeAmpereDriftOp {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [μ.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (v : Wkp μ Ω p 2) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  strongNonDivergenceOp (mongeAmpereCofactor u) b 0 v x

/-- Function-level unfolding of `strongLinearizedMongeAmpereDriftOp`. -/
theorem strongLinearizedMongeAmpereDriftOp_def {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [μ.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (v : Wkp μ Ω p 2) :
    strongLinearizedMongeAmpereDriftOp u b v =
      strongNonDivergenceOp (mongeAmpereCofactor u) b 0 v := by rfl

/-- Pointwise evaluation of `strongLinearizedMongeAmpereDriftOp`. -/
@[simp, grind =]
theorem strongLinearizedMongeAmpereDriftOp_apply {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [μ.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (v : Wkp μ Ω p 2) (x : EuclideanSpace ℝ (Fin n)) :
    strongLinearizedMongeAmpereDriftOp u b v x =
      strongNonDivergenceOp (mongeAmpereCofactor u) b 0 v x := by rfl

/-- Classical–strong compatibility on `Ω` for `C²(Ω)` representatives of `W^{2,p}(Ω, μ)`. -/
theorem strongLinearizedMongeAmpereDriftOp_ae_eq_of_contDiffOn
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (v : Wkp μ Ω p 2) {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContDiffOn ℝ 2 w Ω)
    (hvw : (Wkp.value 2 v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μ.restrict Ω] w) :
    strongLinearizedMongeAmpereDriftOp u b v =ᵐ[μ.restrict Ω]
      linearizedMongeAmpereDriftOp u b w :=
  strongNonDivergenceOp_ae_eq_nonDivergenceOp_of_contDiffOn _ _ _ v hw hvw

end Operators

/-! ### Section 2: Unimodular affine section rescaling and PDE covariance -/

section SectionCovariance

variable {n : ℕ}

/-- Affine rescaling map `T(z) = y + √h • A⁻¹ z`. -/
def mongeAmpereSectionMap (y : EuclideanSpace ℝ (Fin n)) (h : ℝ)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  y + Real.sqrt h • A.symm z

/-- Function-level unfolding of `mongeAmpereSectionMap`. -/
theorem mongeAmpereSectionMap_def (y : EuclideanSpace ℝ (Fin n)) (h : ℝ)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    mongeAmpereSectionMap y h A = fun z ↦ y + Real.sqrt h • A.symm z := by rfl

/-- Pointwise evaluation of `mongeAmpereSectionMap`. -/
@[simp, grind =]
theorem mongeAmpereSectionMap_apply (y : EuclideanSpace ℝ (Fin n)) (h : ℝ)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) :
    mongeAmpereSectionMap y h A z = y + Real.sqrt h • A.symm z := by rfl

/-- Rescaled potential `u'(z) = h⁻¹ (u(T z) - u(y) - ⟪∇u(y), √h • A⁻¹ z⟫)`. -/
def mongeAmpereSectionPotential (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (h : ℝ)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  h⁻¹ * (u (mongeAmpereSectionMap y h A z) - u y - ⟪∇ u y, Real.sqrt h • A.symm z⟫_ℝ)

/-- Function-level unfolding of `mongeAmpereSectionPotential`. -/
theorem mongeAmpereSectionPotential_def (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (h : ℝ)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    mongeAmpereSectionPotential u y h A = fun z ↦
      h⁻¹ * (u (mongeAmpereSectionMap y h A z) - u y - ⟪∇ u y, Real.sqrt h • A.symm z⟫_ℝ) := by
  rfl

/-- Pointwise evaluation of `mongeAmpereSectionPotential`. -/
@[simp, grind =]
theorem mongeAmpereSectionPotential_apply (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (h : ℝ)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) :
    mongeAmpereSectionPotential u y h A z =
      h⁻¹ * (u (mongeAmpereSectionMap y h A z) - u y - ⟪∇ u y, Real.sqrt h • A.symm z⟫_ℝ) := by
  rfl

/-- Rescaled solution `v'(z) = v(T z) - c₀`. -/
def mongeAmpereSectionSol (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (h : ℝ)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (c₀ : ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  v (mongeAmpereSectionMap y h A z) - c₀

/-- Function-level unfolding of `mongeAmpereSectionSol`. -/
theorem mongeAmpereSectionSol_def (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (h : ℝ)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (c₀ : ℝ) :
    mongeAmpereSectionSol v y h A c₀ = fun z ↦ v (mongeAmpereSectionMap y h A z) - c₀ := by rfl

/-- Pointwise evaluation of `mongeAmpereSectionSol`. -/
@[simp, grind =]
theorem mongeAmpereSectionSol_apply (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (h : ℝ)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (c₀ : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    mongeAmpereSectionSol v y h A c₀ z = v (mongeAmpereSectionMap y h A z) - c₀ := by rfl

/-- Rescaled drift field `b'(z) = √h • A (b (T z))`. -/
def mongeAmpereSectionDrift (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (h : ℝ)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Real.sqrt h • A (b (mongeAmpereSectionMap y h A z))

/-- Function-level unfolding of `mongeAmpereSectionDrift`. -/
theorem mongeAmpereSectionDrift_def (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (h : ℝ)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    mongeAmpereSectionDrift b y h A =
      fun z ↦ Real.sqrt h • A (b (mongeAmpereSectionMap y h A z)) := by rfl

/-- Pointwise evaluation of `mongeAmpereSectionDrift`. -/
@[simp, grind =]
theorem mongeAmpereSectionDrift_apply (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (h : ℝ)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) :
    mongeAmpereSectionDrift b y h A z =
      Real.sqrt h • A (b (mongeAmpereSectionMap y h A z)) := by rfl

/-- Rescaled right-hand side `f'(z) = h * f(T z)`. -/
def mongeAmpereSectionRHS (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (h : ℝ)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  h * f (mongeAmpereSectionMap y h A z)

/-- Function-level unfolding of `mongeAmpereSectionRHS`. -/
theorem mongeAmpereSectionRHS_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (h : ℝ)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    mongeAmpereSectionRHS f y h A = fun z ↦ h * f (mongeAmpereSectionMap y h A z) := by rfl

/-- Pointwise evaluation of `mongeAmpereSectionRHS`. -/
@[simp, grind =]
theorem mongeAmpereSectionRHS_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (h : ℝ)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) :
    mongeAmpereSectionRHS f y h A z = h * f (mongeAmpereSectionMap y h A z) := by rfl

/-- Fréchet derivative of `mongeAmpereSectionMap y h A`. -/
theorem hasFDerivAt_mongeAmpereSectionMap (y : EuclideanSpace ℝ (Fin n)) (h : ℝ)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (mongeAmpereSectionMap y h A) (Real.sqrt h • A.symm.toContinuousLinearMap) z := by
  simpa only [mongeAmpereSectionMap_def, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearEquiv.coe_coe] using
    (Real.sqrt h • A.symm.toContinuousLinearMap).hasFDerivAt.const_add y

/-- Images under `z ↦ (√h)⁻¹ • A (z - y)` equal preimages under `mongeAmpereSectionMap y h A`. -/
theorem image_normalizingMap_eq_preimage_sectionMap (y : EuclideanSpace ℝ (Fin n))
    {h : ℝ} (hh : 0 < h) (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    (fun z ↦ (Real.sqrt h)⁻¹ • A (z - y)) '' S = mongeAmpereSectionMap y h A ⁻¹' S := by
  have hs : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
  ext w; simp only [mem_image, mem_preimage, mongeAmpereSectionMap_apply]
  exact ⟨fun ⟨z, hz, hw⟩ ↦ hw ▸ by simpa [map_smul, smul_smul, mul_inv_cancel₀ hs] using hz,
    fun hw ↦ ⟨y + Real.sqrt h • A.symm w, hw, by simp [map_smul, smul_smul, inv_mul_cancel₀ hs]⟩⟩

/-- Exact section normalization: the zero-slope height-`t` section of `u'` is `T⁻¹(S_u(y, t h))`. -/
theorem mongeAmpereSection_convexSection (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) {h : ℝ} (hh : 0 < h)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    TauCeti.convexSection (mongeAmpereSectionMap y h A ⁻¹' Ω)
        (mongeAmpereSectionPotential u y h A) 0 0 t =
      mongeAmpereSectionMap y h A ⁻¹'
        TauCeti.convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) (t * h) := by
  ext z
  simp only [TauCeti.mem_convexSection_iff, mem_preimage, mongeAmpereSectionPotential_apply,
    mongeAmpereSectionMap_apply, map_zero, smul_zero, add_zero, sub_self, inner_zero_right,
    mul_zero, LinearMap.zero_apply, zero_add, innerₗ_apply_apply, add_sub_cancel_left]
  refine ⟨fun ⟨hz, hb⟩ ↦ ⟨hz, ?_⟩, fun ⟨hz, hb⟩ ↦ ⟨hz, ?_⟩⟩
  · have := mul_lt_mul_of_pos_left hb hh
    rw [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at this; linarith
  · have := mul_lt_mul_of_pos_left (sub_lt_iff_lt_add'.mpr hb) (inv_pos.mpr hh)
    rwa [mul_comm t h, ← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul, sub_add_eq_sub_sub] at this

/-- Normalization `u'(0) = 0`, `∇u'(0) = 0`, `C²(T⁻¹ Ω)`, and convexity of `u'`. -/
theorem mongeAmpereSectionPotential_props {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)} {h : ℝ}
    (hΩ : IsOpen Ω) (hy : y ∈ Ω) (hh : 0 < h)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_conv : ConvexOn ℝ Ω u) :
    mongeAmpereSectionPotential u y h A 0 = 0 ∧
      ∇ (mongeAmpereSectionPotential u y h A) 0 = 0 ∧
      ContDiffOn ℝ 2 (mongeAmpereSectionPotential u y h A) (mongeAmpereSectionMap y h A ⁻¹' Ω) ∧
      ConvexOn ℝ (mongeAmpereSectionMap y h A ⁻¹' Ω) (mongeAmpereSectionPotential u y h A) := by
  have hT_cd : ContDiff ℝ 2 (mongeAmpereSectionMap y h A) :=
    contDiff_const.add ((A.symm.contDiff.of_le le_top).const_smul (Real.sqrt h))
  have hgrad0 : ∇ (mongeAmpereSectionPotential u y h A) 0 = 0 := by
    have hdu : HasFDerivAt u (fderiv ℝ u y) (mongeAmpereSectionMap y h A 0) := by
      simpa using ((hu_cd.contDiffAt (hΩ.mem_nhds hy)).differentiableAt two_ne_zero).hasFDerivAt
    let ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      (innerSL ℝ (∇ u y)).comp (Real.sqrt h • A.symm.toContinuousLinearMap)
    have hdiff : HasFDerivAt (mongeAmpereSectionPotential u y h A)
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 := by
      convert (((hdu.comp 0 (hasFDerivAt_mongeAmpereSectionMap y h A 0)).sub_const (u y)).sub
        ℓ.hasFDerivAt).const_mul h⁻¹ using 1
      · ext w; simp [ℓ, innerSL_apply_apply]
      · ext v; simp [ℓ, innerSL_apply_apply, gradient, InnerProductSpace.toDual_symm_apply]
    rw [gradient, hdiff.fderiv, map_zero]
  have hcd : ContDiffOn ℝ 2 (mongeAmpereSectionPotential u y h A)
      (mongeAmpereSectionMap y h A ⁻¹' Ω) :=
    contDiffOn_const.mul (((hu_cd.comp hT_cd.contDiffOn (mapsTo_preimage _ _)).sub
      contDiffOn_const).sub
      (((innerSL ℝ (∇ u y)).comp (Real.sqrt h • A.symm.toContinuousLinearMap)).contDiff.of_le
        le_top).contDiffOn)
  have haff : ∀ {x z : EuclideanSpace ℝ (Fin n)} {a b : ℝ}, a + b = 1 →
      mongeAmpereSectionMap y h A (a • x + b • z) =
        a • mongeAmpereSectionMap y h A x + b • mongeAmpereSectionMap y h A z := fun hab ↦ by
    simp only [mongeAmpereSectionMap_apply, map_add, map_smul, smul_add,
      smul_comm (Real.sqrt h) _]
    rw [add_add_add_comm, ← add_smul, hab, one_smul]
  refine ⟨by simp, hgrad0, hcd,
    fun x hx z hz a b ha hb hab ↦ by rw [mem_preimage, haff hab]; exact hu_conv.1 hx hz ha hb hab,
    fun x hx z hz a b ha hb hab ↦ ?_⟩
  have hu_ineq := hu_conv.2 hx hz ha hb hab
  simp only [mongeAmpereSectionPotential_apply, haff hab, map_add, map_smul, smul_add,
    inner_add_right, real_inner_smul_right, smul_eq_mul] at hu_ineq ⊢
  have hlin : a * (h⁻¹ * (u (mongeAmpereSectionMap y h A x) - u y -
        Real.sqrt h * ⟪∇ u y, A.symm x⟫_ℝ)) +
      b * (h⁻¹ * (u (mongeAmpereSectionMap y h A z) - u y -
        Real.sqrt h * ⟪∇ u y, A.symm z⟫_ℝ)) -
      h⁻¹ * (u (a • mongeAmpereSectionMap y h A x + b • mongeAmpereSectionMap y h A z) - u y -
        (a * (Real.sqrt h * ⟪∇ u y, A.symm x⟫_ℝ) + b * (Real.sqrt h * ⟪∇ u y, A.symm z⟫_ℝ))) =
      h⁻¹ * ((a * u (mongeAmpereSectionMap y h A x) + b * u (mongeAmpereSectionMap y h A z) -
        u (a • mongeAmpereSectionMap y h A x + b • mongeAmpereSectionMap y h A z)) +
        (1 - (a + b)) * u y) := by ring
  have hnn : 0 ≤ h⁻¹ * ((a * u (mongeAmpereSectionMap y h A x) +
      b * u (mongeAmpereSectionMap y h A z) -
      u (a • mongeAmpereSectionMap y h A x + b • mongeAmpereSectionMap y h A z)) +
      (1 - (a + b)) * u y) := by
    rw [hab, sub_self, zero_mul, add_zero]
    exact mul_nonneg (inv_nonneg.mpr hh.le) (sub_nonneg.mpr hu_ineq)
  linarith

/-- Half-dilation inclusion: if `w ∈ S'_1`, then `(1 / 2) • w ∈ S'_{1/2}`. -/
theorem half_smul_mem_mongeAmpereSection_half {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)} {h : ℝ}
    (hΩ : IsOpen Ω) (hy : y ∈ Ω) (hh : 0 < h)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_conv : ConvexOn ℝ Ω u)
    {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ TauCeti.convexSection (mongeAmpereSectionMap y h A ⁻¹' Ω)
      (mongeAmpereSectionPotential u y h A) 0 0 1) :
    (1 / 2 : ℝ) • w ∈ TauCeti.convexSection (mongeAmpereSectionMap y h A ⁻¹' Ω)
      (mongeAmpereSectionPotential u y h A) 0 0 (1 / 2) := by
  obtain ⟨h0, -, -, hconv⟩ := mongeAmpereSectionPotential_props hΩ hy hh A hu_cd hu_conv
  rw [TauCeti.mem_convexSection_iff] at hw ⊢
  have h0m : (0 : EuclideanSpace ℝ (Fin n)) ∈ mongeAmpereSectionMap y h A ⁻¹' Ω := by
    simpa using hy
  have hmid : (1 / 2 : ℝ) • w =
      (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin n)) + (1 / 2 : ℝ) • w := by simp
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  refine ⟨hmid ▸ hconv.1 h0m hw.1 hhalf hhalf hsum, ?_⟩
  have hineq := hconv.2 h0m hw.1 hhalf hhalf hsum
  rw [← hmid, h0, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hineq
  simp only [h0, LinearMap.zero_apply, zero_add] at hw ⊢; linarith

/-- Matrix chain rule for the Hessian of `g ∘ T` under `T z = y + √h • A.symm z`. -/
private lemma mongeAmpereHessian_comp_sectionMap (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {h : ℝ} (hh : 0 ≤ h)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {z : EuclideanSpace ℝ (Fin n)} (hg : ContDiffAt ℝ 2 g (mongeAmpereSectionMap y h A z)) :
    let Q : Matrix (Fin n) (Fin n) ℝ :=
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis A.symm.toLinearMap
    mongeAmpereHessian (g ∘ mongeAmpereSectionMap y h A) z =
      h • (Qᵀ * mongeAmpereHessian g (mongeAmpereSectionMap y h A z) * Q) := by
  intro Q
  set T := mongeAmpereSectionMap y h A
  set L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Real.sqrt h • A.symm.toContinuousLinearMap
  have hT_cont : Continuous T := by
    rw [show T = fun w ↦ y + Real.sqrt h • A.symm w from mongeAmpereSectionMap_def y h A]; fun_prop
  have hfderiv_eq : fderiv ℝ (g ∘ T) =ᶠ[𝓝 z] fun w ↦ (fderiv ℝ g (T w)).comp L :=
    (hT_cont.continuousAt.eventually (hg.eventually (by norm_num))).mono fun w hw ↦
      ((hw.differentiableAt two_ne_zero).hasFDerivAt.comp w
        (hasFDerivAt_mongeAmpereSectionMap y h A w)).fderiv
  have h2 := ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) ℝ).flip L).hasFDerivAt.comp z
    ((((hg.fderiv_right (m := 1) (by norm_cast)).differentiableAt one_ne_zero).hasFDerivAt).comp z
      (hasFDerivAt_mongeAmpereSectionMap y h A z))
  have hfun : (fun w ↦ (fderiv ℝ g (T w)).comp L) =
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n)) ℝ).flip L) ∘ fderiv ℝ g ∘ T := rfl
  ext i j
  rw [mongeAmpereHessian_apply, hfderiv_eq.fderiv_eq, hfun, h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, L, smul_apply, ContinuousLinearEquiv.coe_coe, map_smul,
    smul_eq_mul, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hQcol : ∀ k l : Fin n, Q k l = A.symm (EuclideanSpace.single l 1) k := fun k l ↦ by
    simp [Q, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
  have hbilin :
      (∑ x, (∑ x_1, Q x_1 i * mongeAmpereHessian g (T z) x_1 x) * Q x j) =
        WithLp.ofLp (A.symm (EuclideanSpace.single i 1)) ⬝ᵥ
          (mongeAmpereHessian g (T z) *ᵥ WithLp.ofLp (A.symm (EuclideanSpace.single j 1))) := by
    simp only [dotProduct, Matrix.mulVec, hQcol, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hbilin, dotProduct_mongeAmpereHessian_mulVec, ← mul_assoc, Real.mul_self_sqrt hh]

/-- Exact Hessian, determinant, and cofactor transformation of `u'` under `det A = 1`. -/
theorem mongeAmpere_sectionPotential_identities {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {h : ℝ} (hh : 0 < h)
    {A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hdetA : A.toLinearMap.det = 1) {z : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u (mongeAmpereSectionMap y h A z)) :
    let P : Matrix (Fin n) (Fin n) ℝ :=
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis A.toLinearMap
    let Q : Matrix (Fin n) (Fin n) ℝ :=
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis A.symm.toLinearMap
    mongeAmpereHessian (mongeAmpereSectionPotential u y h A) z =
        Qᵀ * mongeAmpereHessian u (mongeAmpereSectionMap y h A z) * Q ∧
      mongeAmpereDet (mongeAmpereSectionPotential u y h A) z =
        mongeAmpereDet u (mongeAmpereSectionMap y h A z) ∧
      mongeAmpereCofactor (mongeAmpereSectionPotential u y h A) z =
        P * mongeAmpereCofactor u (mongeAmpereSectionMap y h A z) * Pᵀ := by
  intro P Q
  set b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hPQ : P * Q = 1 := by
    rw [← LinearMap.toMatrix_comp b b b,
      show A.toLinearMap.comp A.symm.toLinearMap = LinearMap.id by ext v; simp,
      LinearMap.toMatrix_id]
  have hQP : Q * P = 1 := by
    rw [← LinearMap.toMatrix_comp b b b,
      show A.symm.toLinearMap.comp A.toLinearMap = LinearMap.id by ext v; simp,
      LinearMap.toMatrix_id]
  have hdetQ : Q.det = 1 := by
    have h1 : P.det * Q.det = 1 := by rw [← Matrix.det_mul, hPQ, Matrix.det_one]
    rwa [LinearMap.det_toMatrix b, hdetA, one_mul] at h1
  have hH_u : mongeAmpereHessian (mongeAmpereSectionPotential u y h A) z =
      Qᵀ * mongeAmpereHessian u (mongeAmpereSectionMap y h A z) * Q := by
    let ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      (innerSL ℝ (∇ u y)).comp (Real.sqrt h • A.symm.toContinuousLinearMap)
    have hrew : mongeAmpereSectionPotential u y h A =
        h⁻¹ • ((u ∘ mongeAmpereSectionMap y h A) - fun w ↦ u y + ℓ w) := by
      ext w; simp [ℓ, innerSL_apply_apply, sub_sub]
    have hcomp_cd : ContDiffAt ℝ 2 (u ∘ mongeAmpereSectionMap y h A) z :=
      hu.comp z (contDiffAt_const.add ((A.symm.contDiff.contDiffAt.of_le le_top).const_smul _))
    have haff_cd : ContDiffAt ℝ 2 (fun w ↦ u y + ℓ w) z :=
      contDiffAt_const.add (ℓ.contDiff.contDiffAt.of_le le_top)
    have haff_f2 : fderiv ℝ (fderiv ℝ (fun w ↦ u y + ℓ w)) z = 0 := by
      rw [show fderiv ℝ (fun w ↦ u y + ℓ w) = fun _ ↦ ℓ from
        funext fun w ↦ (ℓ.hasFDerivAt.const_add (u y)).fderiv, fderiv_const_apply]
    have hf2 : fderiv ℝ (fderiv ℝ (mongeAmpereSectionPotential u y h A)) z =
        h⁻¹ • fderiv ℝ (fderiv ℝ (u ∘ mongeAmpereSectionMap y h A)) z := by
      rw [hrew, fderiv_fderiv_const_smul]; congr 1; ext v₁ v₂
      simpa [iteratedFDeriv_two_apply, haff_f2] using
        congrArg (· ![v₁, v₂]) (iteratedFDeriv_sub_apply hcomp_cd haff_cd)
    ext i j
    have hij := congrFun (congrFun (mongeAmpereHessian_comp_sectionMap u y hh.le A hu) i) j
    rw [mongeAmpereHessian_apply, hf2, smul_apply, smul_apply, smul_eq_mul,
      ← mongeAmpereHessian_apply, hij, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hh.ne', one_mul]
  have hQadj : Q.adjugate = P := by
    calc Q.adjugate = (Q.adjugate * Q) * P := by rw [Matrix.mul_assoc, hQP, Matrix.mul_one]
      _ = P := by rw [Matrix.adjugate_mul, hdetQ, one_smul, Matrix.one_mul]
  refine ⟨hH_u, ?_, ?_⟩
  · rw [← det_mongeAmpereHessian, ← det_mongeAmpereHessian, hH_u, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, hdetQ, one_mul, mul_one]
  · rw [mongeAmpereCofactor_def, hH_u, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib,
      ← Matrix.adjugate_transpose, hQadj, Matrix.mul_assoc, ← mongeAmpereCofactor_def]

/-- Exact covariance `L_{u', b'} v'(z) = h · (L_{u, b} v)(T z)` under `det A = 1`. -/
theorem linearizedMongeAmpereDriftOp_sectionRescale {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) {h : ℝ} (hh : 0 < h)
    {A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hdetA : A.toLinearMap.det = 1) (c₀ : ℝ) {z : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u (mongeAmpereSectionMap y h A z))
    (hv : ContDiffAt ℝ 2 v (mongeAmpereSectionMap y h A z)) :
    linearizedMongeAmpereDriftOp (mongeAmpereSectionPotential u y h A)
        (mongeAmpereSectionDrift b y h A) (mongeAmpereSectionSol v y h A c₀) z =
      h * linearizedMongeAmpereDriftOp u b v (mongeAmpereSectionMap y h A z) := by
  set T := mongeAmpereSectionMap y h A
  set bas := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  set P : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix bas bas A.toLinearMap
  set Q : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix bas bas A.symm.toLinearMap
  have hQP : Q * P = 1 := by
    rw [← LinearMap.toMatrix_comp bas bas bas,
      show A.symm.toLinearMap.comp A.toLinearMap = LinearMap.id by ext w; simp,
      LinearMap.toMatrix_id]
  have hv'_cd : ContDiffAt ℝ 2 (mongeAmpereSectionSol v y h A c₀) z :=
    (hv.comp z (contDiffAt_const.add ((A.symm.contDiff.contDiffAt.of_le le_top).const_smul _))).sub
      contDiffAt_const
  obtain ⟨-, -, hcof⟩ := mongeAmpere_sectionPotential_identities hh hdetA hu
  have hHv : mongeAmpereHessian (mongeAmpereSectionSol v y h A c₀) z =
      h • (Qᵀ * mongeAmpereHessian v (T z) * Q) := by
    have hd1 : fderiv ℝ (mongeAmpereSectionSol v y h A c₀) = fderiv ℝ (v ∘ T) :=
      funext fun w ↦ fderiv_sub_const c₀
    ext i j
    rw [mongeAmpereHessian_apply, hd1, ← mongeAmpereHessian_apply,
      mongeAmpereHessian_comp_sectionMap v y hh.le A hv]
  have htrace : Matrix.trace (mongeAmpereCofactor (mongeAmpereSectionPotential u y h A) z *
        mongeAmpereHessian (mongeAmpereSectionSol v y h A c₀) z) =
      h * Matrix.trace (mongeAmpereCofactor u (T z) * mongeAmpereHessian v (T z)) := by
    rw [hcof, hHv, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; congr 1
    have hPtQt : Pᵀ * Qᵀ = 1 := by rw [← Matrix.transpose_mul, hQP, Matrix.transpose_one]
    calc Matrix.trace (P * mongeAmpereCofactor u (T z) * Pᵀ *
            (Qᵀ * mongeAmpereHessian v (T z) * Q))
        = Matrix.trace ((P * (mongeAmpereCofactor u (T z) * mongeAmpereHessian v (T z))) * Q) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Pᵀ Qᵀ, hPtQt, Matrix.one_mul]
      _ = Matrix.trace (Q * P * (mongeAmpereCofactor u (T z) * mongeAmpereHessian v (T z))) := by
          rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
      _ = Matrix.trace (mongeAmpereCofactor u (T z) * mongeAmpereHessian v (T z)) := by
          rw [hQP, Matrix.one_mul]
  have hdrift : ⟪mongeAmpereSectionDrift b y h A z,
        ∇ (mongeAmpereSectionSol v y h A c₀) z⟫_ℝ = h * ⟪b (T z), ∇ v (T z)⟫_ℝ := by
    have hfd_v : HasFDerivAt (mongeAmpereSectionSol v y h A c₀)
        ((fderiv ℝ v (T z)).comp (Real.sqrt h • A.symm.toContinuousLinearMap)) z :=
      ((hv.differentiableAt two_ne_zero).hasFDerivAt.comp z
        (hasFDerivAt_mongeAmpereSectionMap y h A z)).sub_const c₀
    rw [real_inner_comm (∇ (mongeAmpereSectionSol v y h A c₀) z), real_inner_comm (∇ v (T z)),
      gradient, gradient, InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply,
      hfd_v.fderiv]
    simp only [mongeAmpereSectionDrift_apply, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearEquiv.coe_coe, map_smul, ContinuousLinearEquiv.symm_apply_apply,
      smul_eq_mul, ← mul_assoc, Real.mul_self_sqrt hh.le]
    rfl
  rw [linearizedMongeAmpereDriftOp_eq_trace_add_inner _ _ hv'_cd,
    linearizedMongeAmpereDriftOp_eq_trace_add_inner _ _ hv, htrace, hdrift, mul_add]

/-- Exact `Lⁿ` norm transformation: `f' ∈ Lⁿ(T⁻¹ S) ↔ f ∈ Lⁿ(S)` and
`‖f'‖_{Lⁿ(T⁻¹ S)} = √h · ‖f‖_{Lⁿ(S)}`. -/
theorem mongeAmpereSectionRHS_memLp_and_eLpNorm (hn : 0 < n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (y : EuclideanSpace ℝ (Fin n)) {h : ℝ} (hh : 0 < h)
    {A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hdetA : A.toLinearMap.det = 1) {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S) :
    (MemLp (mongeAmpereSectionRHS f y h A) n
        (volume.restrict (mongeAmpereSectionMap y h A ⁻¹' S)) ↔
      MemLp f n (volume.restrict S)) ∧
    eLpNorm (mongeAmpereSectionRHS f y h A) n
        (volume.restrict (mongeAmpereSectionMap y h A ⁻¹' S)) =
      ENNReal.ofReal (Real.sqrt h) * eLpNorm f n (volume.restrict S) := by
  set T := mongeAmpereSectionMap y h A
  have hs_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    A.symm.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 (Real.sqrt h) hs_pos.ne'))
  have hT_eq : ∀ z, T z = y + L z := fun z ↦ by simp [T, L]
  let e : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
    (L.toHomeomorph.trans (Homeomorph.addLeft y)).toMeasurableEquiv
  have he_coe : (e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = T := funext hT_eq
  have hT_meas : Measurable T := he_coe ▸ e.measurable
  have hdetA_symm : A.symm.toLinearMap.det = 1 := by
    have hmul : A.toLinearMap.det * A.symm.toLinearMap.det = 1 := by
      rw [← LinearMap.det_comp, show A.toLinearMap.comp A.symm.toLinearMap = LinearMap.id by
        ext v; simp, LinearMap.det_id]
    rwa [hdetA, one_mul] at hmul
  have hdetL : L.toLinearMap.det = (Real.sqrt h) ^ n := by
    rw [show L.toLinearMap = Real.sqrt h • A.symm.toLinearMap by ext v; simp [L],
      LinearMap.det_smul, finrank_euclideanSpace, Fintype.card_fin, hdetA_symm, mul_one]
  have hmap_res : Measure.map T (volume.restrict (T ⁻¹' S)) =
      ENNReal.ofReal (((Real.sqrt h) ^ n)⁻¹) • volume.restrict S := by
    have hmap_vol : Measure.map T volume = ENNReal.ofReal (((Real.sqrt h) ^ n)⁻¹) • volume := by
      have hcomp : T = (fun w ↦ y + w) ∘ (L.toLinearMap : _ → _) := funext hT_eq
      rw [hcomp, ← Measure.map_map (measurable_const_add y)
          L.toLinearMap.continuous_of_finiteDimensional.measurable,
        Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hdetL]; positivity),
        hdetL, abs_of_pos (by positivity), Measure.map_smul,
        Measure.IsAddLeftInvariant.map_add_left_eq_self]
      exact (measurable_const_add y).aemeasurable
    ext s hs
    rw [Measure.map_apply hT_meas hs, Measure.restrict_apply (hT_meas hs),
      smul_apply, Measure.restrict_apply hs, ← Set.preimage_inter,
      ← Measure.map_apply hT_meas (hs.inter hS), hmap_vol, smul_apply]
  have hc_ne0 : ENNReal.ofReal (((Real.sqrt h) ^ n)⁻¹) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hcomp_norm : eLpNorm (f ∘ T) n (volume.restrict (T ⁻¹' S)) =
      ENNReal.ofReal (Real.sqrt h)⁻¹ * eLpNorm f n (volume.restrict S) := by
    have h1 : eLpNorm (f ∘ T) n (volume.restrict (T ⁻¹' S)) =
        eLpNorm f n (Measure.map T (volume.restrict (T ⁻¹' S))) := by
      rw [← he_coe]
      exact (e.measurableEmbedding.eLpNorm_map_measure).symm
    rw [h1, hmap_res, eLpNorm_smul_measure_of_ne_zero hc_ne0, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_natCast, one_div,
      ENNReal.ofReal_rpow_of_pos (by positivity), Real.inv_rpow (by positivity),
      Real.pow_rpow_inv_natCast hs_pos.le hn.ne', smul_eq_mul]
  have hnorm : eLpNorm (mongeAmpereSectionRHS f y h A) n (volume.restrict (T ⁻¹' S)) =
      ENNReal.ofReal (Real.sqrt h) * eLpNorm f n (volume.restrict S) := by
    have heq : mongeAmpereSectionRHS f y h A = h • (f ∘ T) := funext fun _ ↦ rfl
    rw [heq, eLpNorm_const_smul, hcomp_norm, Real.eNorm_eq_ofReal hh.le, ← mul_assoc,
      ← ENNReal.ofReal_mul hh.le,
      (mul_inv_eq_iff_eq_mul₀ hs_pos.ne').mpr (Real.mul_self_sqrt hh.le).symm]
  refine ⟨?_, hnorm⟩
  rw [memLp_iff, memLp_iff, hnorm, ENNReal.mul_lt_top_iff]
  have hs_ne0 : ENNReal.ofReal (Real.sqrt h) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hs_pos
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ Or.inl ⟨ENNReal.ofReal_lt_top, hlt⟩⟩
  rcases hlt with ⟨-, hlt⟩ | h0 | h0
  · exact hlt
  · exact absurd h0 hs_ne0
  · rw [h0]; exact ENNReal.zero_lt_top

end SectionCovariance

/-! ### Section 3: Base-case (under standard Lean axioms) and degenerate sharpness witnesses -/

section Witnesses

/-- Constant functions lie in the kernel of `linearizedMongeAmpereDriftOp u b`. -/
theorem linearizedMongeAmpereDriftOp_const {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (c₀ : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (β : ℝ≥0) :
    (∀ x, linearizedMongeAmpereDriftOp u b (fun _ ↦ c₀) x = 0) ∧
      HolderOnWith 0 β (fun _ : EuclideanSpace ℝ (Fin n) ↦ c₀) Ω :=
  ⟨fun x ↦ by rw [linearizedMongeAmpereDriftOp_apply, nonDivergenceOp_const]; simp,
    fun _ _ _ _ ↦ by simp⟩

/-- Affine functions `v(x) = ⟪p, x⟫ + c₀` satisfy `L_{u, b} v(x) = ⟪b x, p⟫`. -/
theorem linearizedMongeAmpereDriftOp_affine {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n)) (c₀ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    (∀ x, linearizedMongeAmpereDriftOp u b (fun y ↦ ⟪p, y⟫_ℝ + c₀) x = ⟪b x, p⟫_ℝ) ∧
      HolderOnWith ‖p‖₊ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪p, y⟫_ℝ + c₀) Ω := by
  have hd1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪p, y⟫_ℝ + c₀) =
      fun _ ↦ innerSL ℝ p := funext fun _ ↦ ((innerSL ℝ p).hasFDerivAt.add_const c₀).fderiv
  refine ⟨fun x ↦ ?_, fun x _ y _ ↦ ?_⟩
  · rw [linearizedMongeAmpereDriftOp_apply, nonDivergenceOp_apply, hd1, fderiv_const_apply]
    simp [innerSL_apply_apply, real_inner_comm]
  · rw [NNReal.coe_one, ENNReal.rpow_one, edist_dist, edist_dist, Real.dist_eq, dist_eq_norm,
      show (⟪p, x⟫_ℝ + c₀) - (⟪p, y⟫_ℝ + c₀) = ⟪p, x - y⟫_ℝ by rw [inner_sub_right]; ring,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _), coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal (abs_real_inner_le_norm p (x - y))

/-- Quadratic paraboloid reduction: `L_{u, b} v = α^{n-1} Δv + ⟪b, ∇v⟫`. -/
theorem linearizedMongeAmpereDriftOp_mongeAmpereParaboloid {n : ℕ} (α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (c : ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    linearizedMongeAmpereDriftOp (mongeAmpereParaboloid α x₀ ℓ c) b v x =
      α ^ (n - 1) * Δ v x + ⟪b x, ∇ v x⟫_ℝ := by
  rw [linearizedMongeAmpereDriftOp_eq_sum_add_inner, mongeAmpereCofactor_mongeAmpereParaboloid,
    congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis v
      (EuclideanSpace.basisFun (Fin n) ℝ)) x, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.one_apply, iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]

/-- Radial Dirichlet bowl reduction: `L_{u, b} v = α^{n-1} Δv + ⟪b, ∇v⟫`. -/
theorem linearizedMongeAmpereDriftOp_mongeAmpereBowl {n : ℕ} (α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    linearizedMongeAmpereDriftOp (mongeAmpereBowl α x₀ R) b v x =
      α ^ (n - 1) * Δ v x + ⟪b x, ∇ v x⟫_ℝ := by
  rw [mongeAmpereBowl_eq_mongeAmpereParaboloid,
    linearizedMongeAmpereDriftOp_mongeAmpereParaboloid]

/-- One-dimensional reduction: `mongeAmpereCofactor u x = 1` and
`L_{u, b} v(x) = v''(x) + b(x) v'(x)`. -/
theorem linearizedMongeAmpereDriftOp_oneDim (u : EuclideanSpace ℝ (Fin 1) → ℝ)
    (b : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (v : EuclideanSpace ℝ (Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    mongeAmpereCofactor u x = 1 ∧
      linearizedMongeAmpereDriftOp u b v x =
        fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
          b x 0 * (∇ v x) 0 := by
  have hcof : mongeAmpereCofactor u x = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [mongeAmpereCofactor_apply, Matrix.adjugate_apply]
  refine ⟨hcof, ?_⟩
  rw [linearizedMongeAmpereDriftOp_eq_sum_add_inner, hcof]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply_eq,
    one_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, mul_comm]

/-- standard Lean axioms 2D degenerate sharpness witness: for `u(x) = x₀² / 2` (`det D²u = 0`)
and `b = 0` on
`ball 0 1 ⊆ ℝ²`, the functions `v_k(x) = sin(k x₀)` satisfy `L_{u, 0} v_k = 0` and `|v_k| ≤ 1`,
yet `[v_k]_{β; ball 0 (1/2)} ≥ (2 k / π)^β` for every `k ≥ 4` and `β > 0`, refuting any uniform
`C^{0,β}` bound for `β ∈ (0, 1]`. -/
theorem linearizedMongeAmpere_degenerate_sharpness_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2 / 2
    let v : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun k x ↦ Real.sin ((k : ℝ) * x 0)
    ContDiff ℝ ⊤ u ∧ ConvexOn ℝ Ω u ∧ (∀ x, mongeAmpereDet u x = 0) ∧
      (∀ k : ℕ, ContDiff ℝ ⊤ (v k) ∧ (∀ x, linearizedMongeAmpereDriftOp u 0 (v k) x = 0) ∧
        (∀ x, |v k x| ≤ 1)) ∧
      (∀ (k : ℕ), 4 ≤ k → ∀ (β : ℝ≥0), 0 < β → ∀ K : ℝ≥0,
        HolderOnWith K β (v k) (ball 0 (1 / 2)) →
          (2 * (k : ℝ) / Real.pi) ^ (β : ℝ) ≤ (K : ℝ)) ∧
      (∀ (β : ℝ≥0), 0 < β → β ≤ 1 →
        ¬ ∃ K : ℝ≥0, ∀ k : ℕ, 4 ≤ k → HolderOnWith K β (v k) (ball 0 (1 / 2))) := by
  intro Ω u v
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have hu_cd : ContDiff ℝ ⊤ u := (p₀.contDiff.pow 2).div_const 2
  have hu_conv : ConvexOn ℝ Ω u := ⟨convex_ball 0 1, fun x _ y _ a b ha hb hab ↦ by
    simp only [u, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [sq_nonneg (x 0 - y 0), mul_nonneg ha hb]⟩
  have hHu : ∀ x, mongeAmpereHessian u x = Matrix.of ![![1, 0], ![0, 0]] := fun x ↦ by
    have hd1 : fderiv ℝ u = fun y ↦ (p₀ y) • p₀ := funext fun y ↦ by
      have h1 : HasFDerivAt u ((p₀ y) • p₀) y := by
        convert (p₀.hasFDerivAt.pow 2).mul_const (2 : ℝ)⁻¹ using 1
        · ext w; simp [u, p₀, div_eq_mul_inv]
        · ext w; simp [p₀]; ring
      exact h1.fderiv
    ext i j; rw [mongeAmpereHessian_apply, hd1, (p₀.hasFDerivAt.smul_const p₀).fderiv]
    fin_cases i <;> fin_cases j <;> simp [p₀]
  have hcof_u : ∀ x, mongeAmpereCofactor u x = Matrix.of ![![0, 0], ![0, 1]] := fun x ↦ by
    rw [mongeAmpereCofactor_def, hHu x]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
  have hv_props : ∀ k : ℕ, ContDiff ℝ ⊤ (v k) ∧
      (∀ x, linearizedMongeAmpereDriftOp u 0 (v k) x = 0) ∧ (∀ x, |v k x| ≤ 1) := fun k ↦ by
    have hd1 : fderiv ℝ (v k) = fun y ↦ ((k : ℝ) * Real.cos ((k : ℝ) * p₀ y)) • p₀ :=
      funext fun y ↦ by
        have hsin := (Real.hasDerivAt_sin ((k : ℝ) * p₀ y)).comp_hasFDerivAt y
          (p₀.hasFDerivAt.const_mul (k : ℝ))
        simpa [v, Function.comp_def, smul_smul, mul_comm, p₀] using hsin.fderiv
    have hd2 : ∀ x, fderiv ℝ (fderiv ℝ (v k)) x =
        (-((k : ℝ) ^ 2 * Real.sin ((k : ℝ) * p₀ x))) • (p₀.smulRight p₀) := fun x ↦ by
      rw [hd1]
      have hcos : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
            (k : ℝ) * Real.cos ((k : ℝ) * p₀ y))
          ((-((k : ℝ) ^ 2 * Real.sin ((k : ℝ) * p₀ x))) • p₀) x := by
        convert ((Real.hasDerivAt_cos ((k : ℝ) * p₀ x)).comp_hasFDerivAt x
          (p₀.hasFDerivAt.const_mul (k : ℝ))).const_mul (k : ℝ) using 1
        · ext w; rfl
        · ext w; simp only [smul_apply, smul_eq_mul]; ring
      rw [(hcos.smul_const p₀).fderiv]; ext w₁ w₂; simp; ring
    refine ⟨Real.contDiff_sin.comp (contDiff_const.mul p₀.contDiff), fun x ↦ ?_,
      fun x ↦ Real.abs_sin_le_one _⟩
    rw [linearizedMongeAmpereDriftOp_apply, nonDivergenceOp_apply, hcof_u x, hd2 x]
    simp [Fin.sum_univ_two, p₀]
  have hlower : ∀ (k : ℕ), 4 ≤ k → ∀ (β : ℝ≥0), 0 < β → ∀ K : ℝ≥0,
      HolderOnWith K β (v k) (ball 0 (1 / 2)) →
        (2 * (k : ℝ) / Real.pi) ^ (β : ℝ) ≤ (K : ℝ) := fun k hk β _ K hK ↦ by
    have hk_pos : (0 : ℝ) < k := by positivity
    let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (Real.pi / (2 * k))
    have hx₁_norm : ‖x₁‖ = Real.pi / (2 * k) := by simp [x₁]
    have hx₁_mem : x₁ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
      rw [mem_ball_zero_iff, hx₁_norm, div_lt_iff₀ (by positivity)]
      have : (4 : ℝ) ≤ k := by exact_mod_cast hk
      linarith [Real.pi_lt_four]
    have hstep := hK x₁ hx₁_mem 0 (by simp)
    have hvx₁ : v k x₁ = 1 := by
      have hx₁0 : x₁ 0 = Real.pi / (2 * k) := by simp [x₁]
      have : (k : ℝ) * x₁ 0 = Real.pi / 2 := by rw [hx₁0]; field_simp [hk_pos.ne']
      simp [v, this, Real.sin_pi_div_two]
    rw [hvx₁, show v k 0 = 0 by simp [v], edist_dist, edist_dist, Real.dist_eq, sub_zero, abs_one,
      dist_zero_right, hx₁_norm, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_pos (div_pos Real.pi_pos (by positivity)),
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg K)] at hstep
    have hreal : (1 : ℝ) ≤ (K : ℝ) * (Real.pi / (2 * k)) ^ (β : ℝ) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hstep
    rw [show (2 * (k : ℝ) / Real.pi) ^ (β : ℝ) = ((Real.pi / (2 * k)) ^ (β : ℝ))⁻¹ by
        rw [← Real.inv_rpow (by positivity), inv_div],
      inv_le_iff_one_le_mul₀' (Real.rpow_pos_of_pos (by positivity) _)]
    simpa [mul_comm] using hreal
  refine ⟨hu_cd, hu_conv,
    fun x ↦ by rw [← det_mongeAmpereHessian, hHu x, Matrix.det_fin_two]; norm_num,
    hv_props, hlower, fun β hβ _ ⟨K, hK⟩ ↦ ?_⟩
  have hβ_pos : (0 : ℝ) < (β : ℝ) := NNReal.coe_pos.mpr hβ
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.pi * ((K : ℝ) + 1) ^ ((β : ℝ)⁻¹))
  let k : ℕ := max 4 m
  have hbound := hlower k (le_max_left 4 m) β hβ K (hK k (le_max_left 4 m))
  have hdiv : ((K : ℝ) + 1) ^ ((β : ℝ)⁻¹) < 2 * (k : ℝ) / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos, mul_comm]
    have hmk : (m : ℝ) ≤ k := by exact_mod_cast le_max_right 4 m
    have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast le_max_left 4 m
    linarith
  have hpow := Real.rpow_lt_rpow (by positivity) hdiv hβ_pos
  rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hβ_pos.ne', Real.rpow_one] at hpow
  linarith

end Witnesses

/-! ### Section 4: standard Lean axioms Aleksandrov–Bakelman–Pucci estimate with bounded drift
-/

section ABPDrift

/-- Weighted non-injective area inequality for differentiable maps on measurable sets. -/
theorem lma_weighted_area_le {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : MeasurableSet s)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ p in f '' s, w p ≤ ∫⁻ y in s, w (f y) * ENNReal.ofReal |(f' y).det| := by
  have hcont : ContinuousOn f s := fun x hx ↦ (hf' x hx).continuousWithinAt
  have hmeas_inter : ∀ {A : Set (EuclideanSpace ℝ (Fin n))},
      MeasurableSet A → MeasurableSet (s ∩ f ⁻¹' A) := fun {A} hA ↦ by
    rw [← show ((↑) : s → EuclideanSpace ℝ (Fin n)) '' ((s.domRestrict f) ⁻¹' A) = s ∩ f ⁻¹' A by
      ext x; simp [Set.mem_image, Set.domRestrict, and_comm]]
    exact (MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr
      ((continuousOn_iff_continuous_domRestrict.mp hcont).measurable hA)
  have hsimple : ∀ (φ : SimpleFunc (EuclideanSpace ℝ (Fin n)) ℝ≥0∞),
      (∀ c ∈ φ.range, c ≠ ∞) →
      ∫⁻ p in f '' s, φ p ≤ ∫⁻ y in s, φ (f y) * ENNReal.ofReal |(f' y).det| := fun φ hfin ↦ by
    let t : ℝ≥0∞ → Set (EuclideanSpace ℝ (Fin n)) := fun c ↦ s ∩ f ⁻¹' (φ ⁻¹' {c})
    have ht_m : ∀ c, MeasurableSet (t c) := fun c ↦ hmeas_inter (φ.measurableSet_fiber c)
    have ht_d : PairwiseDisjoint (φ.range : Set ℝ≥0∞) t := fun c₁ _ c₂ _ hne ↦
      Set.disjoint_left.mpr fun y h₁ h₂ ↦ hne ((show φ (f y) = c₁ from h₁.2).symm.trans h₂.2)
    rw [SimpleFunc.lintegral_eq_lintegral, SimpleFunc.lintegral]
    calc ∑ c ∈ φ.range, c * volume.restrict (f '' s) (φ ⁻¹' {c})
        ≤ ∑ c ∈ φ.range, c * ∫⁻ y in t c, ENNReal.ofReal |(f' y).det| :=
          Finset.sum_le_sum fun c _ ↦ by
            gcongr; rw [Measure.restrict_apply (φ.measurableSet_fiber c), inter_comm,
              ← Set.image_inter_preimage]
            exact addHaar_image_le_lintegral_abs_det_fderiv volume (ht_m c)
              fun x hx ↦ (hf' x hx.1).mono inter_subset_left
      _ = ∑ c ∈ φ.range, ∫⁻ y in t c, φ (f y) * ENNReal.ofReal |(f' y).det| :=
          Finset.sum_congr rfl fun c hc ↦ by
            rw [← lintegral_const_mul' c _ (hfin c hc)]
            exact setLIntegral_congr_fun (ht_m c) fun y hy ↦ by rw [show φ (f y) = c from hy.2]
      _ = ∫⁻ y in s, φ (f y) * ENNReal.ofReal |(f' y).det| := by
          rw [← lintegral_biUnion_finset ht_d (fun c _ ↦ ht_m c),
            show (⋃ c ∈ φ.range, t c) = s by ext y; simp [t]]
  calc ∫⁻ p in f '' s, w p
      = ⨆ k, ∫⁻ p in f '' s, SimpleFunc.eapprox w k p := by
        rw [← lintegral_iSup (fun k ↦ (SimpleFunc.eapprox w k).measurable)
          (fun _ _ h p ↦ SimpleFunc.monotone_eapprox w h p)]
        exact lintegral_congr fun p ↦ (SimpleFunc.iSup_eapprox_apply hw p).symm
    _ ≤ ∫⁻ y in s, w (f y) * ENNReal.ofReal |(f' y).det| :=
        iSup_le fun k ↦ (hsimple (SimpleFunc.eapprox w k) fun c hc ↦ by
          obtain ⟨p, rfl⟩ := SimpleFunc.mem_range.mp hc
          exact (SimpleFunc.eapprox_lt_top w k p).ne
        ).trans <| lintegral_mono fun y ↦ by
          gcongr; rw [← SimpleFunc.iSup_eapprox_apply hw (f y)]
          exact le_iSup (fun m ↦ SimpleFunc.eapprox w m (f y)) k

/-- Exact radial logarithm integral over `ball 0 R ⊆ ℝⁿ` (`n ≥ 1`). -/
theorem lma_radial_log_integral {n : ℕ} (hn : 0 < n) {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r) :
    ∫⁻ p in ball (0 : EuclideanSpace ℝ (Fin n)) R, ENNReal.ofReal ((‖p‖ ^ n + r ^ n)⁻¹) =
      ENNReal.ofReal (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        Real.log (1 + (R / r) ^ n)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpos : ∀ {t : ℝ}, 0 ≤ t → 0 < t ^ n + r ^ n := fun ht ↦
    add_pos_of_nonneg_of_pos (pow_nonneg ht n) (pow_pos hr n)
  have hint : IntegrableOn (fun p : EuclideanSpace ℝ (Fin n) ↦ (‖p‖ ^ n + r ^ n)⁻¹)
      (ball 0 R) volume :=
    Integrable.mono' (integrableOn_const (hs := measure_ball_lt_top.ne) (C := (r ^ n)⁻¹))
      ((((continuous_norm.pow n).add continuous_const).inv₀
        fun p ↦ (hpos (norm_nonneg p)).ne').aestronglyMeasurable)
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact inv_anti₀ (pow_pos hr n) (le_add_of_nonneg_left (pow_nonneg (norm_nonneg p) n)))
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity)]; congr 1
  let f : ℝ → ℝ := fun t ↦ if 0 < t ∧ t < R then (t ^ n + r ^ n)⁻¹ else 0
  have hconv : ∫ p in ball (0 : EuclideanSpace ℝ (Fin n)) R, (‖p‖ ^ n + r ^ n)⁻¹ =
      ∫ p : EuclideanSpace ℝ (Fin n), f ‖p‖ := by
    rw [← integral_indicator measurableSet_ball]; refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin n)))]
      with p hp
    simp only [f, indicator, mem_ball, dist_zero_right, norm_pos_iff.mpr hp, true_and]
  have h1D : ∫ t in Ioi (0 : ℝ), t ^ (n - 1) * f t = Real.log (1 + (R / r) ^ n) / n := by
    have heq : EqOn (fun t : ℝ ↦ t ^ (n - 1) * f t)
        ((Ioo (0 : ℝ) R).indicator fun t ↦ t ^ (n - 1) / (t ^ n + r ^ n)) (Ioi 0) := fun t ht ↦ by
      by_cases hlt : t < R <;> simp [f, Set.mem_Ioi.mp ht, hlt, div_eq_mul_inv]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr Ioo_subset_Ioi_self, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hR, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ Real.log (t ^ n + r ^ n) / n) (f' := fun t ↦ t ^ (n - 1) / (t ^ n + r ^ n))
      (fun t ht ↦ by
        have hpow : HasDerivAt (fun s : ℝ ↦ s ^ n + r ^ n) ((n : ℝ) * t ^ (n - 1)) t := by
          simpa using (hasDerivAt_pow n t).add_const (r ^ n)
        convert (hpow.log (hpos (uIcc_of_le hR ▸ ht).1).ne').div_const (n : ℝ) using 1
        field_simp [hn_pos.ne'])
      (ContinuousOn.intervalIntegrable fun t ht ↦ ((continuousAt_id.pow (n - 1)).div
        ((continuousAt_id.pow n).add continuousAt_const)
        (hpos ((uIcc_of_le hR ▸ ht).1)).ne').continuousWithinAt)]
    simp only [zero_pow hn.ne', zero_add]
    rw [← sub_div, ← Real.log_div (by positivity) (pow_pos hr n).ne']
    congr 2; rw [add_div, div_self (pow_pos hr n).ne', div_pow, add_comm]
  have hrad := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin n))) f
  rw [finrank_euclideanSpace, Fintype.card_fin] at hrad
  rw [hconv, show ∫ p : EuclideanSpace ℝ (Fin n), f ‖p‖ =
    (n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
      ∫ t in Ioi (0 : ℝ), t ^ (n - 1) * f t by
    simpa [smul_eq_mul, nsmul_eq_mul, mul_assoc] using hrad, h1D]
  field_simp [hn_pos.ne']

/-- Pointwise weighted Hessian determinant bound on `upperContactSet v Ω` under bounded drift. -/
theorem lma_abp_pointwise_bound {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {lam M r : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M) (hr : 0 < r)
    {u v f : EuclideanSpace ℝ (Fin n) → ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_conv : ConvexOn ℝ Ω u)
    (hdet : ∀ x ∈ Ω, lam ≤ mongeAmpereDet u x) (hb : ∀ x ∈ Ω, ‖b x‖ ≤ M)
    (hv_cd : ContDiffOn ℝ 2 v Ω) (heq : ∀ x ∈ Ω, linearizedMongeAmpereDriftOp u b v x = f x)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ upperContactSet v Ω) :
    ENNReal.ofReal ((‖∇ v y‖ ^ n + r ^ n)⁻¹) * ENNReal.ofReal |(hessianOperator v y).det| ≤
      ENNReal.ofReal ((2 : ℝ) ^ (n - 1) / ((n : ℝ) ^ n * lam ^ (n - 1))) *
        (ENNReal.ofReal (M ^ n) + ENNReal.ofReal ((r ^ n)⁻¹) * ‖f y‖ₑ ^ n) := by
  have hyΩ : y ∈ Ω := upperContactSet_subset hy
  have hcof_pd : (mongeAmpereCofactor u y).PosDef :=
    mongeAmpereCofactor_posDef ((mongeAmpereHessian_posSemidef_of_convexOn hΩ hu_conv hu_cd hyΩ
      ).posDef_iff_det_ne_zero.mpr (by
        rw [det_mongeAmpereHessian]; exact (hlam.trans_le (hdet y hyΩ)).ne'))
  have hnonpos := sum_mul_fderiv_fderiv_nonpos_of_mem_upperContactSet hΩ hv_cd hy fun ξ ↦ by
    rw [Matrix.toQuadraticForm'_apply]
    simpa [star_trivial] using hcof_pd.posSemidef.dotProduct_mulVec_nonneg (WithLp.ofLp ξ)
  have hdet_bd := abs_det_hessianOperator_mul_det_le_of_mem_upperContactSet hΩ hv_cd hy
    hcof_pd.posSemidef
  rw [Fintype.card_fin, det_mongeAmpereCofactor] at hdet_bd
  have hsum_le : -∑ i, ∑ j, mongeAmpereCofactor u y i j *
      fderiv ℝ (fderiv ℝ v) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤
      M * ‖∇ v y‖ + |f y| := by
    have h1 := heq y hyΩ; rw [linearizedMongeAmpereDriftOp_eq_sum_add_inner] at h1
    have h2 : ⟪b y, ∇ v y⟫_ℝ ≤ M * ‖∇ v y‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb y hyΩ) (norm_nonneg _))
    linarith [neg_le_abs (f y)]
  have hconv_pow : (M * ‖∇ v y‖ + |f y|) ^ n ≤
      (2 : ℝ) ^ (n - 1) * (M ^ n * ‖∇ v y‖ ^ n + |f y| ^ n) := by
    have hc := (convexOn_pow n).2 (Set.mem_Ici.mpr (by positivity : 0 ≤ M * ‖∇ v y‖))
      (Set.mem_Ici.mpr (abs_nonneg (f y))) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left (by simpa [smul_eq_mul] using hc)
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n)
    have h2 : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hn]
    have hL : (2 : ℝ) ^ n * (1 / 2 * (M * ‖∇ v y‖) + 1 / 2 * |f y|) ^ n =
        (M * ‖∇ v y‖ + |f y|) ^ n := by rw [← mul_pow]; congr 1; ring
    have hR : (2 : ℝ) ^ n * (1 / 2 * (M * ‖∇ v y‖) ^ n + 1 / 2 * |f y| ^ n) =
        (2 : ℝ) ^ (n - 1) * (M ^ n * ‖∇ v y‖ ^ n + |f y| ^ n) := by rw [h2, mul_pow]; ring
    linarith
  set c : ℝ := (2 : ℝ) ^ (n - 1) / ((n : ℝ) ^ n * lam ^ (n - 1))
  have hdet_abs_le : |(hessianOperator v y).det| ≤ c * (M ^ n * ‖∇ v y‖ ^ n + |f y| ^ n) := by
    have h1 : |(hessianOperator v y).det| * lam ^ (n - 1) ≤ ((M * ‖∇ v y‖ + |f y|) / n) ^ n :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlam.le (hdet y hyΩ) (n - 1))
        (abs_nonneg _)).trans
        (hdet_bd.trans (pow_le_pow_left₀ (div_nonneg (by linarith) (Nat.cast_nonneg n))
          (div_le_div_of_nonneg_right hsum_le (Nat.cast_nonneg n)) n))
    have h2 : ((M * ‖∇ v y‖ + |f y|) / n) ^ n ≤
        (2 : ℝ) ^ (n - 1) / (n : ℝ) ^ n * (M ^ n * ‖∇ v y‖ ^ n + |f y| ^ n) := by
      rw [div_pow, div_eq_mul_inv, mul_comm _ (((n : ℝ) ^ n)⁻¹)]
      exact (mul_le_mul_of_nonneg_left hconv_pow (by positivity)).trans_eq (by ring)
    rw [show c = (2 : ℝ) ^ (n - 1) / (n : ℝ) ^ n / lam ^ (n - 1) by simp [c]; ring,
      div_mul_eq_mul_div, le_div_iff₀ (pow_pos hlam (n - 1))]
    exact h1.trans h2
  have hreal : (‖∇ v y‖ ^ n + r ^ n)⁻¹ * |(hessianOperator v y).det| ≤
      c * (M ^ n + (r ^ n)⁻¹ * |f y| ^ n) := by
    calc (‖∇ v y‖ ^ n + r ^ n)⁻¹ * |(hessianOperator v y).det|
        ≤ (‖∇ v y‖ ^ n + r ^ n)⁻¹ * (c * (M ^ n * ‖∇ v y‖ ^ n + |f y| ^ n)) :=
          mul_le_mul_of_nonneg_left hdet_abs_le (by positivity)
      _ = c * (M ^ n * (‖∇ v y‖ ^ n / (‖∇ v y‖ ^ n + r ^ n)) +
            (‖∇ v y‖ ^ n + r ^ n)⁻¹ * |f y| ^ n) := by ring
      _ ≤ c * (M ^ n * 1 + (r ^ n)⁻¹ * |f y| ^ n) := by
          gcongr
          · exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (pow_nonneg hr.le n))
          · exact le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) n)
      _ = c * (M ^ n + (r ^ n)⁻¹ * |f y| ^ n) := by ring
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (abs_nonneg _),
    ← Real.eNorm_eq_ofReal_abs]

/-- One-sided ABP upper bound with bounded drift for classical `C²(Ω) ∩ C(closure Ω)` solutions. -/
private lemma linearizedMongeAmpere_abp_drift_upper {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩb : Bornology.IsBounded Ω) (hΩ : IsOpen Ω)
    {lam M Mψ : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M)
    {u v f : EuclideanSpace ℝ (Fin n) → ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_conv : ConvexOn ℝ Ω u)
    (hdet : ∀ x ∈ Ω, lam ≤ mongeAmpereDet u x) (hb : ∀ x ∈ Ω, ‖b x‖ ≤ M)
    (hf : MemLp f n (volume.restrict Ω)) (hv_cont : ContinuousOn v (closure Ω))
    (hv_cd : ContDiffOn ℝ 2 v Ω) (hbdry : ∀ z ∈ frontier Ω, v z ≤ Mψ)
    (heq : ∀ x ∈ Ω, linearizedMongeAmpereDriftOp u b v x = f x) :
    let ω : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    let C₀ : ℝ := (Real.exp ((2 : ℝ) ^ (n - 1) / ((n : ℝ) ^ n * lam ^ (n - 1) * ω) *
        (M ^ n * volume.real Ω + 1)) - 1) ^ (n : ℝ)⁻¹
    ∀ x ∈ Ω, v x ≤ Mψ + diam Ω * C₀ * (eLpNorm f n (volume.restrict Ω)).toReal := by
  intro ω C₀ x hx
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hω : 0 < ω := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne'
    measure_ball_lt_top.ne
  have hC₀_pos : 0 < C₀ :=
    Real.rpow_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))) _
  set N := (eLpNorm f n (volume.restrict Ω)).toReal
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  rcases le_or_gt (v x) Mψ with hle | hgt
  · exact le_add_of_le_of_nonneg hle (by positivity)
  have hd : 0 < diam Ω := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
    let y' : EuclideanSpace ℝ (Fin n) := x + (ε / 2) • EuclideanSpace.single ⟨0, hn⟩ 1
    have hy' : y' ∈ Ω := hball (by
      rw [mem_ball, dist_eq_norm]
      simpa [y', norm_smul, abs_of_pos hε] using half_lt_self hε)
    have hdist : 0 < dist y' x := by
      have hnorm : dist y' x = ε / 2 := by
        rw [dist_eq_norm, show y' - x = (ε / 2) • EuclideanSpace.single ⟨0, hn⟩ 1 by simp [y']]
        simp [norm_smul, abs_of_pos hε]
      rw [hnorm]; exact half_pos hε
    exact hdist.trans_le (dist_le_diam_of_mem hΩb hy' hx)
  set R := (v x - Mψ) / diam Ω
  have hR : 0 < R := div_pos (sub_pos.mpr hgt) hd
  set c : ℝ := (2 : ℝ) ^ (n - 1) / ((n : ℝ) ^ n * lam ^ (n - 1))
  have hc : 0 < c := by positivity
  have hlog : ∀ r > 0, ω * Real.log (1 + (R / r) ^ n) ≤
      c * (M ^ n * volume.real Ω + N ^ n / r ^ n) := fun r hr ↦ by
    set Γ := upperContactSet v Ω
    have hΓ_m : MeasurableSet Γ := measurableSet_upperContactSet hΩ (hv_cd.of_le (by norm_num))
    let w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun p ↦ ENNReal.ofReal ((‖p‖ ^ n + r ^ n)⁻¹)
    have hw_m : Measurable w :=
      ENNReal.continuous_ofReal.measurable.comp
        ((((continuous_norm.pow n).add continuous_const).inv₀
          fun p ↦ (add_pos_of_nonneg_of_pos (pow_nonneg (norm_nonneg p) n)
            (pow_pos hr n)).ne').measurable)
    have hint_chain : ENNReal.ofReal (ω * Real.log (1 + (R / r) ^ n)) ≤
        ENNReal.ofReal c * (ENNReal.ofReal (M ^ n) * volume Ω +
          ENNReal.ofReal ((r ^ n)⁻¹) * eLpNorm f n (volume.restrict Ω) ^ n) :=
      calc ENNReal.ofReal (ω * Real.log (1 + (R / r) ^ n))
          = ∫⁻ p in ball (0 : EuclideanSpace ℝ (Fin n)) R, w p :=
            (lma_radial_log_integral hn hR.le hr).symm
        _ ≤ ∫⁻ p in ∇ v '' Γ, w p := lintegral_mono_set
            (ball_subset_image_gradient_upperContactSet hΩb hΩ hv_cont
              (hv_cd.differentiableOn two_ne_zero) hbdry hx)
        _ ≤ ∫⁻ y in Γ, w (∇ v y) * ENNReal.ofReal |(hessianOperator v y).det| :=
            lma_weighted_area_le hΓ_m (fun y hy ↦ (hv_cd.contDiffAt
              (hΩ.mem_nhds (upperContactSet_subset hy))).hasFDerivAt_gradient.hasFDerivWithinAt)
              hw_m
        _ ≤ ∫⁻ y in Γ, ENNReal.ofReal c * (ENNReal.ofReal (M ^ n) +
              ENNReal.ofReal ((r ^ n)⁻¹) * ‖f y‖ₑ ^ n) := setLIntegral_mono' hΓ_m
            fun y hy ↦ lma_abp_pointwise_bound hn hΩ hlam hM hr hu_cd hu_conv hdet hb hv_cd heq hy
        _ ≤ ∫⁻ y in Ω, ENNReal.ofReal c * (ENNReal.ofReal (M ^ n) +
              ENNReal.ofReal ((r ^ n)⁻¹) * ‖f y‖ₑ ^ n) :=
            lintegral_mono_set upperContactSet_subset
        _ = ENNReal.ofReal c * (ENNReal.ofReal (M ^ n) * volume Ω +
              ENNReal.ofReal ((r ^ n)⁻¹) * eLpNorm f n (volume.restrict Ω) ^ n) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_add_left measurable_const, setLIntegral_const,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_enorm_pow_eq_eLpNorm_pow hn.ne' hf.aestronglyMeasurable]
    have hvol_fin : volume Ω ≠ ∞ := hΩb.measure_lt_top.ne
    have hvol_eq : volume Ω = ENNReal.ofReal (volume.real Ω) :=
      (ENNReal.ofReal_toReal hvol_fin).symm
    have hN_eq : eLpNorm f n (volume.restrict Ω) = ENNReal.ofReal N :=
      (ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne).symm
    rw [hvol_eq, hN_eq, ← ENNReal.ofReal_pow hN, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul hc.le] at hint_chain
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hint_chain
    simpa only [div_eq_inv_mul] using hreal
  have hR_le : R ≤ C₀ * N := by
    rcases eq_or_lt_of_le hN with hN0 | hNpos
    · rw [← hN0, mul_zero]; by_contra hRpos; push Not at hRpos
      set E := c * (M ^ n * volume.real Ω) / ω + 1
      have h := hlog (R / Real.exp E) (div_pos hRpos (Real.exp_pos _))
      rw [← hN0, zero_pow hn.ne', zero_div, add_zero] at h
      have hgt' : Real.exp E ≤ (R / (R / Real.exp E)) ^ n := by
        rw [div_div_cancel₀ hRpos.ne']
        exact le_self_pow₀ (Real.one_le_exp (by positivity)) hn.ne'
      have hlt_log : E < Real.log (1 + (R / (R / Real.exp E)) ^ n) :=
        calc E = Real.log (Real.exp E) := (Real.log_exp E).symm
          _ < Real.log (1 + (R / (R / Real.exp E)) ^ n) :=
            Real.log_lt_log (Real.exp_pos _) (by linarith)
      have hmul := mul_lt_mul_of_pos_left hlt_log hω
      rw [show ω * E = c * (M ^ n * volume.real Ω) + ω by
        simp only [E]; field_simp [hω.ne']] at hmul
      linarith
    · have h := hlog N hNpos; rw [div_self (pow_pos hNpos n).ne'] at h
      have h1 : Real.log (1 + (R / N) ^ n) ≤
          (2 : ℝ) ^ (n - 1) / ((n : ℝ) ^ n * lam ^ (n - 1) * ω) *
            (M ^ n * volume.real Ω + 1) := by
        rw [show (2 : ℝ) ^ (n - 1) / ((n : ℝ) ^ n * lam ^ (n - 1) * ω) = c / ω by simp [c]; ring,
          div_mul_eq_mul_div, le_div_iff₀ hω]; linarith
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log (by positivity : 0 < 1 + (R / N) ^ n)] at h2
      have hpow : (R / N) ^ n ≤ C₀ ^ n := by
        rw [show C₀ ^ n = Real.exp ((2 : ℝ) ^ (n - 1) / ((n : ℝ) ^ n * lam ^ (n - 1) * ω) *
            (M ^ n * volume.real Ω + 1)) - 1 from
          Real.rpow_inv_natCast_pow (sub_nonneg.mpr (Real.one_le_exp (by positivity))) hn.ne']
        linarith
      exact (div_le_iff₀ hNpos).mp
        ((pow_le_pow_iff_left₀ (div_nonneg hR.le hNpos.le) hC₀_pos.le hn.ne').mp hpow)
  have hdiff : v x - Mψ ≤ diam Ω * (C₀ * N) := by rw [← div_le_iff₀' hd]; exact hR_le
  linarith

/-- **Aleksandrov–Bakelman–Pucci maximum principle with bounded drift** for classical
linearized Monge–Ampère equations `L_{u, b} v = f` on bounded open sets `Ω ⊆ ℝⁿ` (`n ≥ 1`):
`sup_{closure Ω} |v| ≤ sup_{frontier Ω} |v| + C * ‖f‖_{Lⁿ(Ω)}`. -/
theorem linearizedMongeAmpere_abp_drift_estimate {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩb : Bornology.IsBounded Ω) (hΩ : IsOpen Ω)
    {lam M : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M) :
    ∃ C_abp : ℝ, 0 < C_abp ∧
      ∀ {u v f : EuclideanSpace ℝ (Fin n) → ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Mψ : ℝ},
        ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x) →
        (∀ x ∈ Ω, ‖b x‖ ≤ M) →
        MemLp f n (volume.restrict Ω) →
        ContinuousOn v (closure Ω) → ContDiffOn ℝ 2 v Ω →
        (∀ z ∈ frontier Ω, |v z| ≤ Mψ) →
        (∀ x ∈ Ω, linearizedMongeAmpereDriftOp u b v x = f x) →
        ∀ x ∈ closure Ω, |v x| ≤ Mψ + C_abp * (eLpNorm f n (volume.restrict Ω)).toReal := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let ω : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω : 0 < ω := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne'
    measure_ball_lt_top.ne
  let C₀ : ℝ := (Real.exp ((2 : ℝ) ^ (n - 1) / ((n : ℝ) ^ n * lam ^ (n - 1) * ω) *
      (M ^ n * volume.real Ω + 1)) - 1) ^ (n : ℝ)⁻¹
  have hC₀_pos : 0 < C₀ :=
    Real.rpow_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))) _
  refine ⟨max 1 (diam Ω * C₀), by positivity,
    fun {u v f b Mψ} hu_cd hu_conv hdet hb hf hv_cont hv_cd hbdry heq ↦ ?_⟩
  have hΩ_bound : ∀ x ∈ Ω, |v x| ≤ Mψ + max 1 (diam Ω * C₀) *
      (eLpNorm f n (volume.restrict Ω)).toReal := fun x hx ↦ by
    have hpos := linearizedMongeAmpere_abp_drift_upper hn hΩb hΩ hlam hM hu_cd hu_conv hdet hb hf
      hv_cont hv_cd (fun z hz ↦ (le_abs_self _).trans (hbdry z hz)) heq x hx
    have hneg := linearizedMongeAmpere_abp_drift_upper hn hΩb hΩ hlam hM hu_cd hu_conv hdet hb
      hf.neg hv_cont.neg hv_cd.neg (fun z hz ↦ (neg_le_abs _).trans (hbdry z hz))
      (fun y hy ↦ by rw [linearizedMongeAmpereDriftOp_neg, heq y hy]; rfl) x hx
    rw [eLpNorm_neg] at hneg
    have hmono := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (diam Ω * C₀))
      (ENNReal.toReal_nonneg (a := eLpNorm f n (volume.restrict Ω)))
    exact abs_le.mpr ⟨by linarith [show -v x = (-v) x from rfl], by linarith⟩
  intro x hx
  obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hx
  have hv_lim : Tendsto (fun k ↦ |v (seq k)|) atTop (nhds |v x|) :=
    ((hv_cont.continuousWithinAt hx).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
        (Eventually.of_forall fun k ↦ subset_closure (hseq_mem k)))).abs
  exact le_of_tendsto hv_lim (Eventually.of_forall fun k ↦ hΩ_bound (seq k) (hseq_mem k))

end ABPDrift

end TauCeti.PDE
