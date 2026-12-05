module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Symmetries and Flow Homogeneity for Homogeneous Projection Methods

Reusable symmetry, flow-homogeneity, and coordinate-Euclideanization infrastructure in
`namespace PaperLib.NumericalAnalysis`, formalized under standard Lean axioms.

## Main definitions

- `IsFlowHomogeneous`, `IsFlowHomogeneousOn`: global and subset flow homogeneity of degree `k`
  under a one-parameter flow `ψ`.
- `linearAction`, `quadraticFormFun`, `matrixLeftRightAction`: one-parameter linear and
  left-right matrix exponential actions and real quadratic forms.
- `isotropicAction`, `IsPositiveCone`, `perspectiveFun`, `auxVarHomogenize`: isotropic
  exponential dilations, positive cones, perspective functions, and auxiliary-variable
  homogenization.
- `weightedAction`, `weightedMonomial`, `IsWeightedHomogeneousPoly`: weighted exponential
  dilations and weighted-homogeneous multivariate polynomials.
- `mechanicalHamiltonian`, `scaledProdAction`, `geodesicKinetic`, `nBodyCollisionFree`,
  `nBodyScalingAction`, `nBodyHamiltonian`: natural mechanical, Riemannian geodesic, and
  gravitational `N`-body Hamiltonians and scaling actions.
- `conjFlow`, `TriangularMap`, `choleskyKineticEquiv`: conjugate flows, triangular coordinate
  maps with explicit back-substitution inverses, and Cholesky kinetic Euclideanization.

## Main results

- `isFlowHomogeneousOn_iff_inner_gradient`, `isFlowHomogeneous_iff_inner_gradient`: equivalence
  with Euler's infinitesimal equation `⟪g x, gradient H x⟫_ℝ = k * H x`.
- `apply_eq_of_inner_gradient_eq_zero`, `div_eq_of_weak_invariants`: exact invariant and
  weak-invariant quotient conservation along differentiable flows.
- `hasDerivAt_linearAction`, `isFlowHomogeneous_quadraticFormFun_iff_sylvester`: Sylvester
  equation characterization `Aᵀ * S + S * A = κ • S` for quadratic forms.
- `isFlowHomogeneous_matrixLeftRightAction_det`, `rankDeficientStraighteningOn`,
  `inner_gradient_rankDeficientStraightening`,
  `isFlowHomogeneousOn_rankDeficientStraightening_of_inner_gradient`: matrix left-right
  determinant homogeneity and subset/infinitesimal straightening for rank-deficient linear
  actions.
- `starConvex_sublevel_of_isFlowHomogeneous`, `convexOn_perspectiveFun`,
  `isFlowHomogeneousOn_mvPolynomial_div`: star-convexity of sublevel sets, convexity of
  perspective functions, and homogeneity of rational polynomial quotients.
- `isFlowHomogeneous_weightedPoly`, `isFlowHomogeneousOn_mechanicalHamiltonian`,
  `isFlowHomogeneous_geodesicKinetic_vel`, `isFlowHomogeneousOn_nBodyHamiltonian`: flow
  homogeneity for weighted polynomials, mechanical systems, geodesic flows, and `N`-body
  Hamiltonians.
- `isFlowHomogeneousOn_conjFlow`, `isFlowHomogeneous_conjFlow_equiv`,
  `choleskyKineticEquiv_comp_symm`, `isFlowHomogeneous_choleskyKinetic`: conjugate
  homogeneity transfer and Cholesky kinetic Euclideanization.

## References

- E. Hairer, C. Lubich, and G. Wanner, *Geometric Numerical Integration: Structure-Preserving
  Algorithms for Ordinary Differential Equations*, Springer, 2002,
  `doi:10.1007/978-3-662-05018-7`.
- E. Hairer, C. Lubich, and G. Wanner, *Geometric numerical integration illustrated by the
  Störmer–Verlet method*, Acta Numerica (2003), `doi:10.1017/s0962492902000144`.
- B. Leimkuhler and S. Reich, *Simulating Hamiltonian Dynamics*, Cambridge University Press, 2005,
  `doi:10.1017/cbo9780511614118`.
-/

public section

open Filter Metric Set
open scoped InnerProductSpace Matrix RealInnerProductSpace Topology

namespace PaperLib.NumericalAnalysis

/-! ### 1. Flow Homogeneity on General Spaces and Open Subsets -/
section FlowHomogeneous
variable {M : Type*}
/-- Flow homogeneity of `H : M → ℝ` of degree `k` under `ψ`: `H (ψ t x) = \exp(k t) H(x)`. -/
@[expose] def IsFlowHomogeneous (ψ : ℝ → M → M) (H : M → ℝ) (k : ℝ) : Prop :=
  ∀ t x, H (ψ t x) = Real.exp (k * t) * H x

/-- Definitional unfolding of `IsFlowHomogeneous`. -/
lemma isFlowHomogeneous_def (ψ : ℝ → M → M) (H : M → ℝ) (k : ℝ) :
    IsFlowHomogeneous ψ H k = ∀ t x, H (ψ t x) = Real.exp (k * t) * H x := by rfl

/-- Characterization of `IsFlowHomogeneous`. -/
@[grind =] lemma isFlowHomogeneous_iff {ψ : ℝ → M → M} {H : M → ℝ} {k : ℝ} :
    IsFlowHomogeneous ψ H k ↔ ∀ t x, H (ψ t x) = Real.exp (k * t) * H x := Iff.rfl

/-- Flow homogeneity of `H : M → ℝ` of degree `k` on `U : Set M` under `ψ`. -/
@[expose] def IsFlowHomogeneousOn (ψ : ℝ → M → M) (H : M → ℝ) (U : Set M) (k : ℝ) : Prop :=
  ∀ t x, x ∈ U → ψ t x ∈ U → H (ψ t x) = Real.exp (k * t) * H x

/-- Definitional unfolding of `IsFlowHomogeneousOn`. -/
lemma isFlowHomogeneousOn_def (ψ : ℝ → M → M) (H : M → ℝ) (U : Set M) (k : ℝ) : IsFlowHomogeneousOn
    ψ H U k = ∀ t x, x ∈ U → ψ t x ∈ U → H (ψ t x) = Real.exp (k * t) * H x := by rfl

/-- Characterization of `IsFlowHomogeneousOn`. -/
@[grind =] lemma isFlowHomogeneousOn_iff {ψ : ℝ → M → M} {H : M → ℝ} {U : Set M} {k : ℝ} :
    IsFlowHomogeneousOn ψ H U k ↔
      ∀ t x, x ∈ U → ψ t x ∈ U → H (ψ t x) = Real.exp (k * t) * H x := Iff.rfl

/-- Flow homogeneity on `Set.univ` is equivalent to global flow homogeneity. -/
theorem isFlowHomogeneousOn_univ_iff {ψ : ℝ → M → M} {H : M → ℝ} {k : ℝ} :
    IsFlowHomogeneousOn ψ H Set.univ k ↔ IsFlowHomogeneous ψ H k :=
  ⟨fun h t x ↦ h t x trivial trivial, fun h t x _ _ ↦ h t x⟩

/-- Global flow homogeneity implies flow homogeneity on any subset `U`. -/
theorem IsFlowHomogeneous.isFlowHomogeneousOn {ψ : ℝ → M → M} {H : M → ℝ} {k : ℝ}
    (h : IsFlowHomogeneous ψ H k) (U : Set M) : IsFlowHomogeneousOn ψ H U k := fun t x _ _ ↦ h t x

/-- On a `ψ`-invariant subset `U`, `IsFlowHomogeneousOn ψ H U k` simplifies to pointwise scaling. -/
theorem isFlowHomogeneousOn_iff_of_mapsTo {ψ : ℝ → M → M} {H : M → ℝ} {U : Set M} {k : ℝ}
    (hU : ∀ t, Set.MapsTo (ψ t) U U) :
    IsFlowHomogeneousOn ψ H U k ↔ ∀ t, ∀ x ∈ U, H (ψ t x) = Real.exp (k * t) * H x :=
  ⟨fun h t x hx ↦ h t x hx (hU t hx), fun h t x hx _ ↦ h t x hx⟩

/-- Scalar multiples preserve `IsFlowHomogeneousOn`. -/
theorem IsFlowHomogeneousOn.const_mul {ψ : ℝ → M → M} {H : M → ℝ} {U : Set M} {k : ℝ}
    (h : IsFlowHomogeneousOn ψ H U k) (c : ℝ) : IsFlowHomogeneousOn ψ (fun x ↦ c * H x) U k :=
  fun t x hx htx ↦ by dsimp only; rw [h t x hx htx]; ring

/-- Scalar multiples preserve `IsFlowHomogeneous`. -/
theorem IsFlowHomogeneous.const_mul {ψ : ℝ → M → M} {H : M → ℝ} {k : ℝ}
    (h : IsFlowHomogeneous ψ H k) (c : ℝ) : IsFlowHomogeneous ψ (fun x ↦ c * H x) k :=
  isFlowHomogeneousOn_univ_iff.mp ((h.isFlowHomogeneousOn Set.univ).const_mul c)

/-- Sums of functions with the same homogeneity degree on `U` remain homogeneous. -/
theorem IsFlowHomogeneousOn.add {ψ : ℝ → M → M} {H₁ H₂ : M → ℝ} {U : Set M} {k : ℝ}
    (h₁ : IsFlowHomogeneousOn ψ H₁ U k) (h₂ : IsFlowHomogeneousOn ψ H₂ U k) :
    IsFlowHomogeneousOn ψ (fun x ↦ H₁ x + H₂ x) U k :=
  fun t x hx htx ↦ by dsimp only; rw [h₁ t x hx htx, h₂ t x hx htx]; ring

/-- Sums of functions with the same global homogeneity degree remain homogeneous. -/
theorem IsFlowHomogeneous.add {ψ : ℝ → M → M} {H₁ H₂ : M → ℝ} {k : ℝ} (h₁ : IsFlowHomogeneous ψ H₁
    k) (h₂ : IsFlowHomogeneous ψ H₂ k) : IsFlowHomogeneous ψ (fun x ↦ H₁ x + H₂ x) k :=
  isFlowHomogeneousOn_univ_iff.mp
    ((h₁.isFlowHomogeneousOn Set.univ).add (h₂.isFlowHomogeneousOn Set.univ))

/-- Products of flow-homogeneous functions of degrees `k₁, k₂` on `U` have degree `k₁ + k₂`. -/
theorem IsFlowHomogeneousOn.mul {ψ : ℝ → M → M} {H₁ H₂ : M → ℝ} {U : Set M} {k₁ k₂ : ℝ}
    (h₁ : IsFlowHomogeneousOn ψ H₁ U k₁) (h₂ : IsFlowHomogeneousOn ψ H₂ U k₂) :
    IsFlowHomogeneousOn ψ (fun x ↦ H₁ x * H₂ x) U (k₁ + k₂) :=
  fun t x hx htx ↦ by dsimp only; rw [h₁ t x hx htx, h₂ t x hx htx, add_mul, Real.exp_add]; ring

/-- Products of globally flow-homogeneous functions of degrees `k₁, k₂` have degree `k₁ + k₂`. -/
theorem IsFlowHomogeneous.mul {ψ : ℝ → M → M} {H₁ H₂ : M → ℝ} {k₁ k₂ : ℝ} (h₁ : IsFlowHomogeneous ψ
    H₁ k₁) (h₂ : IsFlowHomogeneous ψ H₂ k₂) : IsFlowHomogeneous ψ (fun x ↦ H₁ x * H₂ x) (k₁ + k₂) :=
  isFlowHomogeneousOn_univ_iff.mp
    ((h₁.isFlowHomogeneousOn Set.univ).mul (h₂.isFlowHomogeneousOn Set.univ))

/-- Quotients of flow-homogeneous functions of degrees `k₁, k₂` on `U` have degree `k₁ - k₂` on
`U ∩ {x | H₂ x ≠ 0}`. -/
theorem IsFlowHomogeneousOn.div {ψ : ℝ → M → M} {H₁ H₂ : M → ℝ} {U : Set M} {k₁ k₂ : ℝ}
    (h₁ : IsFlowHomogeneousOn ψ H₁ U k₁) (h₂ : IsFlowHomogeneousOn ψ H₂ U k₂) :
    IsFlowHomogeneousOn ψ (fun x ↦ H₁ x / H₂ x) (U ∩ {x | H₂ x ≠ 0}) (k₁ - k₂) := by
  intro t x ⟨hxU, hx0⟩ ⟨htxU, _⟩; dsimp only
  rw [h₁ t x hxU htxU, h₂ t x hxU htxU, sub_mul, Real.exp_sub]
  field_simp [Real.exp_ne_zero (k₂ * t), hx0]
end FlowHomogeneous

/-! ### 2. Euler's Infinitesimal Equation and Conservation Laws -/
section EulerEquation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
/-- Equivalence with Euler's infinitesimal equation on an open `ψ`-invariant subset `U`:
`IsFlowHomogeneousOn ψ H U k ↔ ∀ x ∈ U, ⟪g x, \nabla H(x)⟫ = k H(x)`. -/
theorem isFlowHomogeneousOn_iff_inner_gradient {ψ : ℝ → E → E} {g : E → E} {H : E → ℝ} {U : Set E}
    {k : ℝ} (hU : IsOpen U) (hinv : ∀ t, Set.MapsTo (ψ t) U U) (hH : DifferentiableOn ℝ H U)
    (hψ_zero : ∀ x ∈ U, ψ 0 x = x) (hψ_deriv : ∀ t, ∀ x ∈ U, HasDerivAt (fun s ↦ ψ s x) (g (ψ t x))
    t) : IsFlowHomogeneousOn ψ H U k ↔ ∀ x ∈ U, ⟪g x, gradient H x⟫_ℝ = k * H x := by
  refine ⟨fun hhom x hx ↦ ?_, fun heuler t x hx _ ↦ ?_⟩
  · have hd0 : HasDerivAt (fun t ↦ ψ t x) (g x) 0 := by
      simpa only [hψ_zero x hx] using hψ_deriv 0 x hx
    have hf0 : HasFDerivAt H (fderiv ℝ H x) (ψ 0 x) := by
      rw [hψ_zero x hx]; exact (hH.differentiableAt (hU.mem_nhds hx)).hasFDerivAt
    have hcomp : HasDerivAt (fun t ↦ H (ψ t x)) ⟪g x, gradient H x⟫_ℝ 0 := by
      simpa [Function.comp_def, inner_gradient_right] using hf0.comp_hasDerivAt 0 hd0
    have hev : (fun t ↦ H (ψ t x)) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ Real.exp (k * t) * H x :=
      (hd0.continuousAt.eventually_mem (by simpa [hψ_zero x hx] using hU.mem_nhds hx)).mono
        fun t ht ↦ hhom t x hx ht
    have hlin : HasDerivAt (fun t : ℝ ↦ k * t) k 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul k
    have hexp : HasDerivAt (fun t ↦ Real.exp (k * t) * H x) (k * H x) 0 := by
      simpa [mul_comm] using ((Real.hasDerivAt_exp (k * 0)).comp 0 hlin).mul_const (H x)
    exact (hcomp.congr_of_eventuallyEq hev.symm).unique hexp
  · let φ : ℝ → ℝ := fun s ↦ Real.exp (-k * s) * H (ψ s x)
    have hφ : ∀ s : ℝ, HasDerivAt φ 0 s := fun s ↦ by
      have hsU : ψ s x ∈ U := hinv s hx
      have hlin : HasDerivAt (fun u : ℝ ↦ -k * u) (-k) s := by
        simpa using (hasDerivAt_id s).const_mul (-k)
      have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-k * u)) (Real.exp (-k * s) * -k) s :=
        (Real.hasDerivAt_exp (-k * s)).comp s hlin
      have h2 : HasDerivAt (fun u : ℝ ↦ H (ψ u x)) (⟪g (ψ s x), gradient H (ψ s x)⟫_ℝ) s := by
        simpa [Function.comp_def, inner_gradient_right] using
          (hH.differentiableAt (hU.mem_nhds hsU)).hasFDerivAt.comp_hasDerivAt s (hψ_deriv s x hx)
      refine (h1.mul h2).congr_deriv ?_; rw [heuler (ψ s x) hsU]; ring
    have hφt : Real.exp (-k * t) * H (ψ t x) = H x := by
      simpa [φ, hψ_zero x hx] using
        is_const_of_deriv_eq_zero (fun s ↦ (hφ s).differentiableAt) (fun s ↦ (hφ s).deriv) t 0
    calc H (ψ t x) = Real.exp (k * t) * (Real.exp (-k * t) * H (ψ t x)) := by
          rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
      _ = Real.exp (k * t) * H x := by rw [hφt]

/-- Global equivalence with Euler's infinitesimal equation:
`IsFlowHomogeneous ψ H k ↔ ∀ x, ⟪g x, \nabla H(x)⟫ = k H(x)`. -/
theorem isFlowHomogeneous_iff_inner_gradient {ψ : ℝ → E → E} {g : E → E} {H : E → ℝ} {k : ℝ} (hH :
    Differentiable ℝ H) (hψ_zero : ∀ x, ψ 0 x = x) (hψ_deriv : ∀ t x, HasDerivAt (fun s ↦ ψ s x) (g
    (ψ t x)) t) : IsFlowHomogeneous ψ H k ↔ ∀ x, ⟪g x, gradient H x⟫_ℝ = k * H x :=
  isFlowHomogeneousOn_univ_iff.symm.trans <| by
    simpa using isFlowHomogeneousOn_iff_inner_gradient (ψ := ψ) (k := k) isOpen_univ
      (fun _ _ h ↦ h) hH.differentiableOn (fun x _ ↦ hψ_zero x) (fun t x _ ↦ hψ_deriv t x)

/-- ODE invariant conservation: if `⟪g x, \nabla H(x)⟫ = 0` everywhere, `H (ψ t x) = H x`. -/
theorem apply_eq_of_inner_gradient_eq_zero {ψ : ℝ → E → E} {g : E → E} {H : E → ℝ} (hH :
    Differentiable ℝ H) (hψ_zero : ∀ x, ψ 0 x = x) (hψ_deriv : ∀ t x, HasDerivAt (fun s ↦ ψ s x) (g
    (ψ t x)) t) (horth : ∀ x, ⟪g x, gradient H x⟫_ℝ = 0) (t : ℝ) (x : E) : H (ψ t x) = H x := by
  have hhom : IsFlowHomogeneous ψ H 0 :=
    (isFlowHomogeneous_iff_inner_gradient hH hψ_zero hψ_deriv).mpr fun y ↦ by simpa using horth y
  simpa using hhom t x

/-- Rational weak-invariant quotient conservation: if `⟪g x, \nabla H_i(x)⟫ = k H_i(x)` for
`i = 1, 2`, then `H₁ (ψ t x) / H₂ (ψ t x) = H₁ x / H₂ x` wherever `H₂ x ≠ 0`. -/
theorem div_eq_of_weak_invariants {ψ : ℝ → E → E} {g : E → E} {H₁ H₂ : E → ℝ} {k : ℝ} (hH₁ :
    Differentiable ℝ H₁) (hH₂ : Differentiable ℝ H₂) (hψ_zero : ∀ x, ψ 0 x = x) (hψ_deriv : ∀ t x,
    HasDerivAt (fun s ↦ ψ s x) (g (ψ t x)) t) (hw₁ : ∀ x, ⟪g x, gradient H₁ x⟫_ℝ = k * H₁ x) (hw₂ :
    ∀ x, ⟪g x, gradient H₂ x⟫_ℝ = k * H₂ x) (t : ℝ) {x : E} (_ : H₂ x ≠ 0) : H₁ (ψ t x) / H₂ (ψ t x)
    = H₁ x / H₂ x := by
  rw [(isFlowHomogeneous_iff_inner_gradient hH₁ hψ_zero hψ_deriv).mpr hw₁ t x,
    (isFlowHomogeneous_iff_inner_gradient hH₂ hψ_zero hψ_deriv).mpr hw₂ t x,
    mul_div_mul_left _ _ (Real.exp_ne_zero (k * t))]
end EulerEquation

/-! ### 3. Linear Group Actions and the Sylvester Equation -/
section LinearAction
/-- One-parameter linear group action `(t, x) ↦ \exp(t A) x` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def linearAction {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (NormedSpace.exp (t • A) *ᵥ x.ofLp)

/-- Definitional unfolding of `linearAction`. -/
lemma linearAction_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    : linearAction A t x = WithLp.toLp 2 (NormedSpace.exp (t • A) *ᵥ x.ofLp) := by rfl

/-- Coordinatewise evaluation of `linearAction`. -/
@[simp, grind =] lemma linearAction_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    linearAction A t x i = (NormedSpace.exp (t • A) *ᵥ x.ofLp) i := by rfl

/-- Evaluating `linearAction` at `t = 0` yields the identity. -/
@[simp] theorem linearAction_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : linearAction A 0 x = x := by
  ext i; simp [linearAction_def, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]

/-- Group action composition law for `linearAction`. -/
theorem linearAction_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) (x : EuclideanSpace ℝ (Fin
    n)) : linearAction A (s + t) x = linearAction A s (linearAction A t x) := by
  ext i; rw [linearAction_def, add_smul,
    Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left s).smul_right t),
    ← Matrix.mulVec_mulVec]; rfl

/-- Time derivative of the linear group orbit `s ↦ linearAction A s x`. -/
theorem hasDerivAt_linearAction {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : HasDerivAt (fun s ↦ linearAction A s x)
      (WithLp.toLp 2 (A *ᵥ (linearAction A t x).ofLp)) t := by
  let : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedAddCommGroup
  let : NormedRing (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedAlgebra
  let evalCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun M ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (M *ᵥ x.ofLp)
      map_add' := fun M N ↦ by ext i; simp [Matrix.add_mulVec]
      map_smul' := fun c M ↦ by ext i; simp [Matrix.smul_mulVec]
      cont := (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp
        (continuous_pi fun i ↦ by simp only [Matrix.mulVec, dotProduct]; fun_prop) }
  convert evalCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' A t) using 1
  · rfl
  · ext i; change (WithLp.toLp 2 (A *ᵥ (linearAction A t x).ofLp)).ofLp i =
      ((A * NormedSpace.exp (t • A)) *ᵥ x.ofLp) i
    rw [WithLp.ofLp_toLp, linearAction_def, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]

/-- Euler's infinitesimal characterization for linear group actions. -/
theorem isFlowHomogeneous_linearAction_iff_inner_gradient {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {H
    : EuclideanSpace ℝ (Fin n) → ℝ} (hH : Differentiable ℝ H) (k : ℝ) : IsFlowHomogeneous
    (linearAction A) H k ↔ ∀ x, ⟪WithLp.toLp 2 (A *ᵥ x.ofLp), gradient H x⟫_ℝ = k * H x :=
  isFlowHomogeneous_iff_inner_gradient hH (linearAction_zero A) (hasDerivAt_linearAction A)

/-- Real quadratic form `x ↦ x^{\mathsf{T}} S x` on `EuclideanSpace ℝ (Fin n)`. -/
def quadraticFormFun {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  dotProduct x.ofLp (S *ᵥ x.ofLp)

/-- Evaluation lemma for `quadraticFormFun`. -/
@[simp, grind =] lemma quadraticFormFun_apply {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : quadraticFormFun S x = dotProduct x.ofLp (S *ᵥ x.ofLp) := by
      rfl

private noncomputable def mulVecEuclideanCLM {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  { toFun := fun x ↦ WithLp.toLp 2 (S *ᵥ x.ofLp)
    map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add]
    map_smul' := fun c x ↦ by ext i; simp [Matrix.mulVec_smul]
    cont := (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp (continuous_pi fun i ↦ by
      have _hcoord : ∀ j : Fin n, Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp j) :=
        fun j ↦ PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j
      simp only [Matrix.mulVec, dotProduct]; fun_prop) }

private lemma euclidean_inner_eq_dotProduct {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, y⟫_ℝ = dotProduct x.ofLp y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp

private lemma dotProduct_symm_comm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (u v : Fin n → ℝ) : dotProduct v (M *ᵥ u) = dotProduct u (M *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]

private lemma hasGradientAt_quadraticFormFun {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsSymm) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (quadraticFormFun S) ((2 : ℝ) • WithLp.toLp 2 (S *ᵥ x.ofLp)) x := by
  have hquad : quadraticFormFun S = fun y ↦ ⟪y, mulVecEuclideanCLM S y⟫_ℝ := by
    ext y; rw [quadraticFormFun_apply, euclidean_inner_eq_dotProduct]; rfl
  rw [hquad, hasGradientAt_iff_hasFDerivAt]
  refine ((hasFDerivAt_id (𝕜 := ℝ) x).inner ℝ (mulVecEuclideanCLM S).hasFDerivAt).congr_fderiv ?_
  have hmul : ∀ z, (mulVecEuclideanCLM S z).ofLp = S *ᵥ z.ofLp := fun _ ↦ rfl
  ext v; simp only [fderivInnerCLM_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    InnerProductSpace.toDual_apply_apply, euclidean_inner_eq_dotProduct,
    WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul, id_eq]
  rw [hmul v, hmul x, dotProduct_symm_comm hS v.ofLp x.ofLp, dotProduct_comm (S *ᵥ x.ofLp), two_mul]

private lemma eq_of_forall_dotProduct_mulVec_eq {n : ℕ}
    {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ} (hM₁ : M₁.IsSymm) (hM₂ : M₂.IsSymm)
    (h : ∀ x : Fin n → ℝ, dotProduct x (M₁ *ᵥ x) = dotProduct x (M₂ *ᵥ x)) : M₁ = M₂ := by
  have hbilin : ∀ u v : Fin n → ℝ, dotProduct u (M₁ *ᵥ v) = dotProduct u (M₂ *ᵥ v) := fun u v ↦ by
    have hpol : ∀ M : Matrix (Fin n) (Fin n) ℝ, M.IsSymm →
        dotProduct (u + v) (M *ᵥ (u + v)) - dotProduct (u - v) (M *ᵥ (u - v)) =
          4 * dotProduct u (M *ᵥ v) := fun M hM ↦ by
      simp only [Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct, sub_dotProduct,
        dotProduct_add, dotProduct_sub, dotProduct_symm_comm hM u v]; ring
    linarith [h (u + v), h (u - v), hpol M₁ hM₁, hpol M₂ hM₂]
  ext i j; simpa [Matrix.mulVec_single, dotProduct_single] using
    hbilin (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))

/-- Sylvester equation characterization for symmetric `S`: `A^{\mathsf{T}} S + S A = κ S`. -/
theorem isFlowHomogeneous_quadraticFormFun_iff_sylvester {n : ℕ}
    (A S : Matrix (Fin n) (Fin n) ℝ) (hS : S.IsSymm) (κ : ℝ) :
    IsFlowHomogeneous (linearAction A) (quadraticFormFun S) κ ↔ Aᵀ * S + S * A = κ • S := by
  have hdiff : Differentiable ℝ (quadraticFormFun S) :=
    fun x ↦ (hasGradientAt_quadraticFormFun hS x).hasFDerivAt.differentiableAt
  rw [isFlowHomogeneous_linearAction_iff_inner_gradient A hdiff κ]
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin n),
      ⟪WithLp.toLp 2 (A *ᵥ x.ofLp), gradient (quadraticFormFun S) x⟫_ℝ =
        dotProduct x.ofLp ((Aᵀ * S + S * A) *ᵥ x.ofLp) := fun x ↦ by
    rw [(hasGradientAt_quadraticFormFun hS x).gradient, euclidean_inner_eq_dotProduct,
      WithLp.ofLp_smul, dotProduct_smul, smul_eq_mul, Matrix.add_mulVec, dotProduct_add]
    have hSA : dotProduct (A *ᵥ x.ofLp) (S *ᵥ x.ofLp) =
        dotProduct x.ofLp ((Aᵀ * S) *ᵥ x.ofLp) := by
      rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    have hAS : dotProduct (A *ᵥ x.ofLp) (S *ᵥ x.ofLp) =
        dotProduct x.ofLp ((S * A) *ᵥ x.ofLp) := by
      rw [dotProduct_symm_comm hS x.ofLp (A *ᵥ x.ofLp), ← Matrix.mulVec_mulVec]
    linarith
  have hsym1 : (Aᵀ * S + S * A).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hS.eq, add_comm]
  have hsym2 : (κ • S).IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_smul, hS.eq]
  refine ⟨fun h ↦ eq_of_forall_dotProduct_mulVec_eq hsym1 hsym2 fun x ↦ ?_, fun hsylv x ↦ ?_⟩
  · have hx := h (WithLp.toLp 2 x); rw [hgrad] at hx
    simpa [quadraticFormFun_apply, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hx
  · rw [hgrad, hsylv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, quadraticFormFun_apply]
end LinearAction

/-! ### 4. Jacobi's Determinant Exponential Formula and Left-Right Matrix Actions -/
section MatrixLeftRight
/-- Left-right matrix exponential action `(t, X) ↦ \exp(t A) X \exp(t B)`. -/
noncomputable def matrixLeftRightAction {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  NormedSpace.exp (t • A) * X * NormedSpace.exp (t • B)

/-- Definitional unfolding of `matrixLeftRightAction`. -/
lemma matrixLeftRightAction_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    matrixLeftRightAction A B t X = NormedSpace.exp (t • A) * X * NormedSpace.exp (t • B) := by rfl

/-- Entrywise evaluation of `matrixLeftRightAction`. -/
@[simp, grind =] lemma matrixLeftRightAction_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : matrixLeftRightAction A B t X i j =
    (NormedSpace.exp (t • A) * X * NormedSpace.exp (t • B)) i j := by rfl

/-- Evaluating `matrixLeftRightAction` at `t = 0` yields the identity. -/
@[simp] theorem matrixLeftRightAction_zero {n : ℕ} (A B X : Matrix (Fin n) (Fin n) ℝ) :
    matrixLeftRightAction A B 0 X = X := by
  simp [matrixLeftRightAction_def, zero_smul, NormedSpace.exp_zero]

/-- Group action composition law for `matrixLeftRightAction`. -/
theorem matrixLeftRightAction_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : matrixLeftRightAction A B (s + t) X =
      matrixLeftRightAction A B s (matrixLeftRightAction A B t X) := by
  rw [matrixLeftRightAction_def, add_smul, add_comm s t, add_smul,
    Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left s).smul_right t),
    Matrix.exp_add_of_commute _ _ (((Commute.refl B).smul_left t).smul_right s)]
  simp only [matrixLeftRightAction_def, mul_assoc]

/-- Determinant flow-homogeneity under `matrixLeftRightAction A B`. -/
theorem isFlowHomogeneous_matrixLeftRightAction_det {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    IsFlowHomogeneous (matrixLeftRightAction A B) Matrix.det (Matrix.trace A + Matrix.trace B) := by
  intro t X
  rw [matrixLeftRightAction_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_exp, Matrix.det_exp,
    ← Real.exp_eq_exp_ℝ, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, add_mul,
    mul_comm (Matrix.trace A) t, mul_comm (Matrix.trace B) t, Real.exp_add]
  ring
end MatrixLeftRight

/-! ### 5. Rank-Deficient Linear Actions Straightening Theorem -/
section RankDeficientStraightening
/-- Any covector `u` in `\ker(A^{\mathsf{T}})` yields a linear invariant `x ↦ u^{\mathsf{T}} x`. -/
theorem dotProduct_linearAction_of_transpose_mulVec_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {u : Fin n → ℝ} (hu : Aᵀ *ᵥ u = 0) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : dotProduct u
    (linearAction A t x).ofLp = dotProduct u x.ofLp := by
  let φ : ℝ → ℝ := fun s ↦ ⟪WithLp.toLp 2 u, linearAction A s x⟫_ℝ
  have hφ : ∀ s : ℝ, HasDerivAt φ 0 s := fun s ↦ by
    have hzero : ⟪WithLp.toLp 2 u, WithLp.toLp 2 (A *ᵥ (linearAction A s x).ofLp)⟫_ℝ = 0 := by
      rw [euclidean_inner_eq_dotProduct, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hu,
        zero_dotProduct]
    simpa [φ, Function.comp_def, hzero] using
      (innerSL ℝ (WithLp.toLp 2 u)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_linearAction A s x)
  simpa [φ, linearAction_zero, euclidean_inner_eq_dotProduct] using
    is_const_of_deriv_eq_zero (fun s ↦ (hφ s).differentiableAt) (fun s ↦ (hφ s).deriv) t 0

/-- Subset straightening theorem for rank-deficient linear actions: if
`w_i \in \ker(A^{\mathsf{T}})` and `s(\exp(t A) x) = s(x) + t` whenever `x, \exp(t A) x \in U`, then
`x ↦ \exp(k s(x)) G((w_i^{\mathsf{T}} x)_i)` is `k`-homogeneous on `U` under `linearAction A`. -/
theorem rankDeficientStraighteningOn {n : ℕ} {ι : Type*} (A : Matrix (Fin n) (Fin n) ℝ)
    (w : ι → Fin n → ℝ) (s : EuclideanSpace ℝ (Fin n) → ℝ) (G : (ι → ℝ) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (k : ℝ) (hw : ∀ i, Aᵀ *ᵥ w i = 0)
    (hs : ∀ t, ∀ x ∈ U, linearAction A t x ∈ U → s (linearAction A t x) = s x + t) :
    IsFlowHomogeneousOn (linearAction A)
      (fun x ↦ Real.exp (k * s x) * G (fun i ↦ dotProduct (w i) x.ofLp)) U k := by
  intro t x hx htx; dsimp only
  have hcoord : (fun i ↦ dotProduct (w i) (linearAction A t x).ofLp) =
      fun i ↦ dotProduct (w i) x.ofLp :=
    funext fun i ↦ dotProduct_linearAction_of_transpose_mulVec_eq_zero (hw i) t x
  rw [hs t x hx htx, hcoord, mul_add, add_comm (k * s x) (k * t), Real.exp_add, mul_assoc]

/-- Infinitesimal flow-box rectification for rank-deficient linear actions: if
`w_i \in \ker(A^{\mathsf{T}})` and `s` is differentiable on an open set `U` with
`\langle A x, \nabla s(x) \rangle = 1`, then `H(x) = \exp(k s(x)) G((w_i^{\mathsf{T}} x)_i)`
satisfies Euler's equation `\langle A x, \nabla H(x) \rangle = k H(x)` on `U`. -/
theorem inner_gradient_rankDeficientStraightening {n : ℕ} {ι : Type*} [Finite ι]
    (A : Matrix (Fin n) (Fin n) ℝ) (w : ι → Fin n → ℝ) (s : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : (ι → ℝ) → ℝ) (U : Set (EuclideanSpace ℝ (Fin n))) (k : ℝ) (hU : IsOpen U)
    (hw : ∀ i, Aᵀ *ᵥ w i = 0) (hG : Differentiable ℝ G) (hs_diff : DifferentiableOn ℝ s U)
    (hs_rect : ∀ x ∈ U, ⟪WithLp.toLp 2 (A *ᵥ x.ofLp), gradient s x⟫_ℝ = 1) :
    ∀ x ∈ U, ⟪WithLp.toLp 2 (A *ᵥ x.ofLp),
      gradient (fun y ↦ Real.exp (k * s y) * G (fun i ↦ dotProduct (w i) y.ofLp)) x⟫_ℝ =
      k * (Real.exp (k * s x) * G (fun i ↦ dotProduct (w i) x.ofLp)) := by
  let := Fintype.ofFinite ι
  let L : EuclideanSpace ℝ (Fin n) → (ι → ℝ) := fun y i ↦ dotProduct (w i) y.ofLp
  have hL_diff : Differentiable ℝ L := differentiable_pi.mpr fun i ↦ by
    have hEq : (fun y : EuclideanSpace ℝ (Fin n) ↦ dotProduct (w i) y.ofLp) =
        fun y ↦ ⟪WithLp.toLp 2 (w i), y⟫_ℝ := funext fun y ↦ by
      rw [euclidean_inner_eq_dotProduct]
    rw [hEq]; exact (innerSL ℝ (WithLp.toLp 2 (w i))).differentiable
  let H : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ Real.exp (k * s y) * G (L y)
  have hH_diff : DifferentiableOn ℝ H U :=
    (hs_diff.const_mul k).exp.mul (hG.comp hL_diff).differentiableOn
  intro x hx
  have hflow0 : HasDerivAt (fun t ↦ linearAction A t x) (WithLp.toLp 2 (A *ᵥ x.ofLp)) 0 := by
    simpa only [linearAction_zero] using hasDerivAt_linearAction A 0 x
  have hs_at : HasFDerivAt s (fderiv ℝ s x) (linearAction A 0 x) := by
    rw [linearAction_zero]; exact (hs_diff.differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have hs_flow : HasDerivAt (fun t ↦ s (linearAction A t x)) 1 0 :=
    (hs_at.comp_hasDerivAt 0 hflow0).congr_deriv
      (by have h := hs_rect x hx; simp only [inner_gradient_right] at h; exact h)
  have hexp_flow : HasDerivAt (fun t ↦ Real.exp (k * s (linearAction A t x)) * G (L x))
      (k * H x) 0 := by
    have h1 := ((Real.hasDerivAt_exp (k * s (linearAction A 0 x))).comp (0 : ℝ)
      (hs_flow.const_mul k)).mul_const (G (L x))
    refine h1.congr_deriv ?_
    simp only [H, linearAction_zero, mul_one]; ring
  have hL_const : ∀ t : ℝ, L (linearAction A t x) = L x := fun t ↦
    funext fun i ↦ dotProduct_linearAction_of_transpose_mulVec_eq_zero (hw i) t x
  have hH_eq : (fun t ↦ H (linearAction A t x)) =
      fun t ↦ Real.exp (k * s (linearAction A t x)) * G (L x) :=
    funext fun t ↦ by simp only [H, hL_const t]
  have hH_flow : HasDerivAt (fun t ↦ H (linearAction A t x))
      ⟪WithLp.toLp 2 (A *ᵥ x.ofLp), gradient H x⟫_ℝ 0 := by
    have hH_at : HasFDerivAt H (fderiv ℝ H x) (linearAction A 0 x) := by
      rw [linearAction_zero]; exact (hH_diff.differentiableAt (hU.mem_nhds hx)).hasFDerivAt
    simpa [Function.comp_def, inner_gradient_right] using hH_at.comp_hasDerivAt 0 hflow0
  exact hH_flow.unique (hH_eq ▸ hexp_flow)

/-- Flow homogeneity from infinitesimal rectification: on an open `linearAction A`-invariant subset
`U`, `\langle A x, \nabla s(x) \rangle = 1` and `w_i \in \ker(A^{\mathsf{T}})` imply
`IsFlowHomogeneousOn` for `H(x) = \exp(k s(x)) G((w_i^{\mathsf{T}} x)_i)`. -/
theorem isFlowHomogeneousOn_rankDeficientStraightening_of_inner_gradient {n : ℕ} {ι : Type*}
    [Finite ι] (A : Matrix (Fin n) (Fin n) ℝ) (w : ι → Fin n → ℝ)
    (s : EuclideanSpace ℝ (Fin n) → ℝ) (G : (ι → ℝ) → ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (k : ℝ) (hU : IsOpen U) (hinv : ∀ t, Set.MapsTo (linearAction A t) U U)
    (hw : ∀ i, Aᵀ *ᵥ w i = 0) (hG : Differentiable ℝ G) (hs_diff : DifferentiableOn ℝ s U)
    (hs_rect : ∀ x ∈ U, ⟪WithLp.toLp 2 (A *ᵥ x.ofLp), gradient s x⟫_ℝ = 1) :
    IsFlowHomogeneousOn (linearAction A)
      (fun x ↦ Real.exp (k * s x) * G (fun i ↦ dotProduct (w i) x.ofLp)) U k := by
  let := Fintype.ofFinite ι
  let L : EuclideanSpace ℝ (Fin n) → (ι → ℝ) := fun y i ↦ dotProduct (w i) y.ofLp
  have hL_diff : Differentiable ℝ L := differentiable_pi.mpr fun i ↦ by
    have hEq : (fun y : EuclideanSpace ℝ (Fin n) ↦ dotProduct (w i) y.ofLp) =
        fun y ↦ ⟪WithLp.toLp 2 (w i), y⟫_ℝ := funext fun y ↦ by
      rw [euclidean_inner_eq_dotProduct]
    rw [hEq]; exact (innerSL ℝ (WithLp.toLp 2 (w i))).differentiable
  have hH_diff : DifferentiableOn ℝ
      (fun x ↦ Real.exp (k * s x) * G (fun i ↦ dotProduct (w i) x.ofLp)) U :=
    (hs_diff.const_mul k).exp.mul (hG.comp hL_diff).differentiableOn
  exact (isFlowHomogeneousOn_iff_inner_gradient hU hinv hH_diff
    (fun x _ ↦ linearAction_zero A x) (fun t x _ ↦ hasDerivAt_linearAction A t x)).mpr
    (inner_gradient_rankDeficientStraightening A w s G U k hU hw hG hs_diff hs_rect)
end RankDeficientStraightening

/-! ### 6. Isotropic Dilations, Star-Shaped Sets, Perspective, and Homogenization -/
section IsotropicAndHomogenization
/-- Isotropic exponential dilation action `(t, x) ↦ e^t • x`. -/
noncomputable def isotropicAction {E : Type*} [SMul ℝ E] (t : ℝ) (x : E) : E := Real.exp t • x

/-- Evaluation lemma for `isotropicAction`. -/
@[simp, grind =] lemma isotropicAction_apply {E : Type*} [SMul ℝ E] (t : ℝ) (x : E) :
    isotropicAction t x = Real.exp t • x := by rfl

/-- Isotropic dilation at `t = 0` is the identity. -/
theorem isotropicAction_zero {E : Type*} [MulAction ℝ E] (x : E) :
    isotropicAction 0 x = x := by simp

/-- Group composition law for `isotropicAction`. -/
theorem isotropicAction_add {E : Type*} [MulAction ℝ E] (s t : ℝ) (x : E) :
    isotropicAction (s + t) x = isotropicAction s (isotropicAction t x) := by
  rw [isotropicAction_apply, Real.exp_add, mul_smul]; rfl

/-- Time derivative of `s ↦ isotropicAction s x`. -/
theorem hasDerivAt_isotropicAction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (x : E) : HasDerivAt (fun s ↦ isotropicAction s x) (isotropicAction t x) t := by
  simpa [isotropicAction_apply] using (Real.hasDerivAt_exp t).smul_const x

/-- On `EuclideanSpace ℝ (Fin n)`, `isotropicAction` coincides with `linearAction 1`. -/
theorem isotropicAction_eq_linearAction {n : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    isotropicAction t x = linearAction (1 : Matrix (Fin n) (Fin n) ℝ) t x := by
  ext i; rw [isotropicAction_apply, linearAction_apply, ← Matrix.diagonal_one,
    ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  simp [← Real.exp_eq_exp_ℝ, Matrix.mulVec_diagonal]

/-- Equivalence between flow homogeneity on `U` under `isotropicAction` and positive-scaling
homogeneity `H(c • x) = c^k H(x)` for `c > 0`. -/
theorem isFlowHomogeneousOn_isotropicAction_iff {E : Type*} [SMul ℝ E] (H : E → ℝ) (U : Set E)
    (k : ℝ) : IsFlowHomogeneousOn (isotropicAction (E := E)) H U k ↔
      ∀ c : ℝ, 0 < c → ∀ x ∈ U, c • x ∈ U → H (c • x) = c ^ k * H x := by
  refine ⟨fun h c hc x hx hcx ↦ ?_, fun h t x hx htx ↦ ?_⟩
  · have hlog := h (Real.log c) x hx (by simpa [isotropicAction_apply, Real.exp_log hc] using hcx)
    rwa [isotropicAction_apply, Real.exp_log hc, mul_comm k (Real.log c),
      ← Real.rpow_def_of_pos hc] at hlog
  · have hexp : 0 < Real.exp t := Real.exp_pos t
    simpa [Real.rpow_def_of_pos hexp, Real.log_exp, mul_comm t k] using h (Real.exp t) hexp x hx htx

/-- Global equivalence between flow homogeneity under `isotropicAction` and positive-scaling
homogeneity `H(c • x) = c^k H(x)` for `c > 0`. -/
theorem isFlowHomogeneous_isotropicAction_iff {E : Type*} [SMul ℝ E] (H : E → ℝ) (k : ℝ) :
    IsFlowHomogeneous (isotropicAction (E := E)) H k ↔
      ∀ c : ℝ, 0 < c → ∀ x : E, H (c • x) = c ^ k * H x := by
  simpa only [← isFlowHomogeneousOn_univ_iff, Set.mem_univ, forall_true_left] using
    isFlowHomogeneousOn_isotropicAction_iff H Set.univ k

/-- Euler's classical homogeneous function theorem on real Hilbert spaces. -/
theorem isFlowHomogeneous_isotropicAction_iff_inner_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {H : E → ℝ} (hH : Differentiable ℝ H) (k : ℝ) :
    IsFlowHomogeneous (isotropicAction (E := E)) H k ↔ ∀ x, ⟪x, gradient H x⟫_ℝ = k * H x :=
  isFlowHomogeneous_iff_inner_gradient hH isotropicAction_zero hasDerivAt_isotropicAction

/-- Positive cone predicate: closedness under multiplication by positive real scalars. -/
@[expose] def IsPositiveCone {E : Type*} [SMul ℝ E] (U : Set E) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ x ∈ U, c • x ∈ U

/-- Definitional unfolding of `IsPositiveCone`. -/
lemma isPositiveCone_def {E : Type*} [SMul ℝ E] (U : Set E) :
    IsPositiveCone U = ∀ c : ℝ, 0 < c → ∀ x ∈ U, c • x ∈ U := by rfl

/-- Characterization of `IsPositiveCone`. -/
@[grind =] lemma isPositiveCone_iff {E : Type*} [SMul ℝ E] {U : Set E} :
    IsPositiveCone U ↔ ∀ c : ℝ, 0 < c → ∀ x ∈ U, c • x ∈ U := Iff.rfl

/-- A subset `U` is a positive cone iff every `isotropicAction t` maps `U` into `U`. -/
theorem isPositiveCone_iff_mapsTo_isotropicAction {E : Type*} [SMul ℝ E] (U : Set E) :
    IsPositiveCone U ↔ ∀ t : ℝ, Set.MapsTo (isotropicAction t) U U :=
  ⟨fun h t _ hx ↦ h (Real.exp t) (Real.exp_pos t) _ hx,
    fun h c hc x hx ↦ by simpa [isotropicAction_apply, Real.exp_log hc] using h (Real.log c) hx⟩

/-- Adjoining `0` to any positive cone yields a set star-convex with respect to `0`. -/
theorem starConvex_zero_insert_of_isPositiveCone {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {U : Set E} (hU : IsPositiveCone U) : StarConvex ℝ (0 : E) (insert 0 U) := by
  intro x hx a b _ha hb hab; rw [smul_zero, zero_add]
  rcases eq_or_lt_of_le hb with rfl | hbpos
  · simp
  · rcases hx with rfl | hxU <;> [simp; exact Or.inr (hU b hbpos x hxU)]

/-- Non-negative sublevel sets `\{x \mid H(x) \le r\}` (`0 \le r`) of positively homogeneous
functions (`0 < k`) are star-convex with respect to `0`. -/
theorem starConvex_sublevel_of_isFlowHomogeneous {E : Type*} [AddCommGroup E] [Module ℝ E] {H : E →
    ℝ} {k r : ℝ} (hk : 0 < k) (hr : 0 ≤ r) (hH : IsFlowHomogeneous (isotropicAction (E := E)) H k) :
    StarConvex ℝ (0 : E) {x : E | H x ≤ r} := by
  have h0 : H 0 = 0 := by
    have h1 := hH 1 0; simp only [isotropicAction_apply, smul_zero, mul_one] at h1
    exact (mul_eq_zero.mp (by linarith : (1 - Real.exp k) * H 0 = 0)).resolve_left
      (sub_ne_zero.mpr (ne_of_lt (Real.one_lt_exp_iff.mpr hk)))
  intro x hx a b ha hb hab; rw [Set.mem_ofPred_eq, smul_zero, zero_add]
  rcases eq_or_lt_of_le hb with rfl | hbpos
  · simpa [h0] using hr
  · rw [(isFlowHomogeneous_isotropicAction_iff H k).mp hH b hbpos x]
    rcases le_or_gt (H x) 0 with hx0 | hx0
    · exact (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hbpos.le k) hx0).trans hr
    · exact (mul_le_mul (Real.rpow_le_one hbpos.le (by linarith) hk.le) hx hx0.le
        zero_le_one).trans (by simp)

/-- Perspective function `(x, y) ↦ y f(y^{-1} • x)` of `f : E → ℝ`. -/
noncomputable def perspectiveFun {E : Type*} [SMul ℝ E] (f : E → ℝ) (p : E × ℝ) : ℝ :=
  p.2 * f (p.2⁻¹ • p.1)

/-- Evaluation lemma for `perspectiveFun`. -/
@[simp, grind =] lemma perspectiveFun_apply {E : Type*} [SMul ℝ E] (f : E → ℝ) (p : E × ℝ) :
    perspectiveFun f p = p.2 * f (p.2⁻¹ • p.1) := by rfl

/-- Auxiliary-variable homogenization `(x, y) ↦ y^k K(y^{-1} • x)` of `K : E → ℝ`. -/
noncomputable def auxVarHomogenize {E : Type*} [SMul ℝ E] (k : ℝ) (K : E → ℝ) (p : E × ℝ) : ℝ :=
  p.2 ^ k * K (p.2⁻¹ • p.1)

/-- Evaluation lemma for `auxVarHomogenize`. -/
@[simp, grind =] lemma auxVarHomogenize_apply {E : Type*} [SMul ℝ E] (k : ℝ) (K : E → ℝ)
    (p : E × ℝ) : auxVarHomogenize k K p = p.2 ^ k * K (p.2⁻¹ • p.1) := by rfl

/-- Restricting `auxVarHomogenize k K` to `y = 1` recovers `K`. -/
theorem auxVarHomogenize_one {E : Type*} [MulAction ℝ E] (k : ℝ) (K : E → ℝ) (x : E) :
    auxVarHomogenize k K (x, 1) = K x := by simp

/-- On `\{p \mid 0 < p.2\}`, `perspectiveFun f` equals `auxVarHomogenize 1 f`. -/
theorem perspectiveFun_eq_auxVarHomogenize_one {E : Type*} [SMul ℝ E] (f : E → ℝ)
    {p : E × ℝ} (_ : 0 < p.2) : perspectiveFun f p = auxVarHomogenize 1 f p := by
  simp [Real.rpow_one]

/-- Auxiliary-variable homogenization `auxVarHomogenize k K` is flow-homogeneous of degree `k` on
`\{p : E × ℝ \mid 0 < p.2\}` under isotropic scaling. -/
theorem isFlowHomogeneousOn_auxVarHomogenize {E : Type*} [MulAction ℝ E] (k : ℝ) (K : E → ℝ) :
    IsFlowHomogeneousOn (isotropicAction (E := E × ℝ)) (auxVarHomogenize k K)
      {p : E × ℝ | 0 < p.2} k := by
  intro t ⟨x, y⟩ hp _; change 0 < y at hp
  have hexp : 0 < Real.exp t := Real.exp_pos t
  simp only [auxVarHomogenize_apply, isotropicAction_apply, Prod.smul_mk, smul_eq_mul]
  rw [Real.mul_rpow hexp.le hp.le, Real.rpow_def_of_pos hexp, Real.log_exp, mul_comm t k,
    mul_inv_rev, mul_smul, ← mul_smul (Real.exp t)⁻¹ (Real.exp t) x,
    inv_mul_cancel₀ hexp.ne', one_smul, mul_assoc]

/-- `perspectiveFun f` is flow-homogeneous of degree `1` on `\{p : E × ℝ \mid 0 < p.2\}`. -/
theorem isFlowHomogeneousOn_perspectiveFun {E : Type*} [MulAction ℝ E] (f : E → ℝ) :
    IsFlowHomogeneousOn (isotropicAction (E := E × ℝ)) (perspectiveFun f)
      {p : E × ℝ | 0 < p.2} 1 := fun t p hp htp ↦ by
  rw [perspectiveFun_eq_auxVarHomogenize_one f hp, perspectiveFun_eq_auxVarHomogenize_one f htp]
  exact isFlowHomogeneousOn_auxVarHomogenize 1 f t p hp htp

/-- Perspective of a globally convex function is convex on `\{p : E × ℝ \mid 0 < p.2\}`. -/
theorem convexOn_perspectiveFun {E : Type*} [AddCommMonoid E] [Module ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) : ConvexOn ℝ {p : E × ℝ | 0 < p.2} (perspectiveFun f) := by
  refine ⟨convex_halfSpace_gt (LinearMap.snd ℝ E ℝ).isLinear 0, ?_⟩
  rintro ⟨x₁, t₁⟩ ht₁ ⟨x₂, t₂⟩ ht₂ a b ha hb hab; change 0 < t₁ at ht₁; change 0 < t₂ at ht₂
  rcases eq_or_lt_of_le ha with rfl | hapos
  · simp only [zero_add] at hab; subst hab; simp
  · rcases eq_or_lt_of_le hb with rfl | hbpos
    · simp only [add_zero] at hab; subst hab; simp
    · set t : ℝ := a * t₁ + b * t₂
      have ht : 0 < t := add_pos (mul_pos hapos ht₁) (mul_pos hbpos ht₂)
      have harg : t⁻¹ • (a • x₁ + b • x₂) =
          (a * t₁ / t) • (t₁⁻¹ • x₁) + (b * t₂ / t) • (t₂⁻¹ • x₂) := by
        rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        congr 2 <;> field_simp [ht.ne', ht₁.ne', ht₂.ne']
      have hconv := hf.2 (Set.mem_univ (t₁⁻¹ • x₁)) (Set.mem_univ (t₂⁻¹ • x₂))
        (div_nonneg (mul_nonneg ha ht₁.le) ht.le) (div_nonneg (mul_nonneg hb ht₂.le) ht.le)
        (by rw [← add_div, div_self ht.ne'])
      rw [← harg, smul_eq_mul, smul_eq_mul] at hconv
      simp only [perspectiveFun_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul]
      calc t * f (t⁻¹ • (a • x₁ + b • x₂))
          ≤ t * ((a * t₁ / t) * f (t₁⁻¹ • x₁) + (b * t₂ / t) * f (t₂⁻¹ • x₂)) :=
            mul_le_mul_of_nonneg_left hconv ht.le
        _ = a * (t₁ * f (t₁⁻¹ • x₁)) + b * (t₂ * f (t₂⁻¹ • x₂)) := by field_simp [ht.ne']

private lemma isFlowHomogeneous_mvPolynomial {n : ℕ} {P : MvPolynomial (Fin n) ℝ} {d : ℕ}
    (hP : MvPolynomial.IsHomogeneous P d) : IsFlowHomogeneous
      (isotropicAction (E := EuclideanSpace ℝ (Fin n))) (fun x ↦ P.eval x.ofLp) (d : ℝ) := by
  intro t x; simp only [MvPolynomial.eval_eq', isotropicAction_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hdeg : (∑ i : Fin n, α i) = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hP (MvPolynomial.mem_support_iff.mp hα)
  simp only [mul_pow, Finset.prod_mul_distrib, ← Real.exp_nat_mul, ← Real.exp_sum,
    ← Finset.sum_mul, ← Nat.cast_sum, hdeg]; ring

/-- Rational homogeneous functions `P / Q` have degree `d₁ - d₂` on `\{x \mid Q(x) \ne 0\}`. -/
theorem isFlowHomogeneousOn_mvPolynomial_div {n : ℕ} {P Q : MvPolynomial (Fin n) ℝ} {d₁ d₂ : ℕ} (hP
    : MvPolynomial.IsHomogeneous P d₁) (hQ : MvPolynomial.IsHomogeneous Q d₂) : IsFlowHomogeneousOn
    (isotropicAction (E := EuclideanSpace ℝ (Fin n))) (fun x ↦ P.eval x.ofLp / Q.eval x.ofLp) {x :
    EuclideanSpace ℝ (Fin n) | Q.eval x.ofLp ≠ 0} ((d₁ : ℝ) - (d₂ : ℝ)) := by
  simpa only [Set.univ_inter] using ((isFlowHomogeneous_mvPolynomial hP).isFlowHomogeneousOn
    Set.univ).div ((isFlowHomogeneous_mvPolynomial hQ).isFlowHomogeneousOn Set.univ)
end IsotropicAndHomogenization

/-! ### 7. Weighted Dilations, Mechanical Systems, Geodesics, and the `N`-Body Problem -/
section WeightedAndMechanics
/-- Weighted exponential dilation `(t, x) ↦ (e^{w_1 t} x_1, \dots, e^{w_n t} x_n)`. -/
noncomputable def weightedAction {n : ℕ} (w : Fin n → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ Real.exp (w i * t) * x i

/-- Definitional unfolding of `weightedAction`. -/
lemma weightedAction_def {n : ℕ} (w : Fin n → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    weightedAction w t x = WithLp.toLp 2 fun i ↦ Real.exp (w i * t) * x i := by rfl

/-- Coordinatewise evaluation of `weightedAction`. -/
@[simp, grind =] lemma weightedAction_apply {n : ℕ} (w : Fin n → ℝ) (t : ℝ) (x : EuclideanSpace ℝ
    (Fin n)) (i : Fin n) : weightedAction w t x i = Real.exp (w i * t) * x i := by rfl

/-- Weighted dilation at `t = 0` is the identity. -/
@[simp] theorem weightedAction_zero {n : ℕ} (w : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    weightedAction w 0 x = x := by ext i; simp

/-- Group composition law for `weightedAction`. -/
theorem weightedAction_add {n : ℕ} (w : Fin n → ℝ) (s t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    weightedAction w (s + t) x = weightedAction w s (weightedAction w t x) := by
  ext i; simp only [weightedAction_apply, mul_add, Real.exp_add]; ring

/-- Weighted dilation equals the linear action of `Matrix.diagonal w`. -/
theorem weightedAction_eq_linearAction {n : ℕ} (w : Fin n → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin
    n)) : weightedAction w t x = linearAction (Matrix.diagonal w) t x := by
  ext i; rw [weightedAction_apply, linearAction_apply, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  simp [← Real.exp_eq_exp_ℝ, Matrix.mulVec_diagonal, mul_comm]

/-- Multivariate monomial `x ↦ ∏ i, x_i^{α_i}` on `EuclideanSpace ℝ (Fin n)`. -/
def weightedMonomial {n : ℕ} (α : Fin n → ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ := ∏ i, x i ^ α i

/-- Evaluation lemma for `weightedMonomial`. -/
@[simp, grind =] lemma weightedMonomial_apply {n : ℕ} (α : Fin n → ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : weightedMonomial α x = ∏ i, x i ^ α i := by rfl

/-- A monomial `x^α` has `weightedAction w` degree `\sum_i \alpha_i w_i`. -/
theorem isFlowHomogeneous_weightedMonomial {n : ℕ} (w : Fin n → ℝ) (α : Fin n → ℕ) :
    IsFlowHomogeneous (weightedAction w) (weightedMonomial α) (∑ i, (α i : ℝ) * w i) := by
  intro t x; simp only [weightedMonomial_apply, weightedAction_apply, mul_pow,
    Finset.prod_mul_distrib, ← Real.exp_nat_mul, ← Real.exp_sum, Finset.sum_mul]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- Predicate that every monomial in `P.support` has `w`-weighted degree `k`. -/
@[expose] def IsWeightedHomogeneousPoly {n : ℕ} (w : Fin n → ℝ) (P : MvPolynomial (Fin n) ℝ)
    (k : ℝ) : Prop :=
  ∀ α ∈ P.support, ∑ i, (α i : ℝ) * w i = k

/-- Definitional unfolding of `IsWeightedHomogeneousPoly`. -/
lemma isWeightedHomogeneousPoly_def {n : ℕ} (w : Fin n → ℝ) (P : MvPolynomial (Fin n) ℝ)
    (k : ℝ) : IsWeightedHomogeneousPoly w P k = ∀ α ∈ P.support, ∑ i, (α i : ℝ) * w i = k := by rfl

/-- Characterization of `IsWeightedHomogeneousPoly`. -/
@[grind =] lemma isWeightedHomogeneousPoly_iff {n : ℕ} {w : Fin n → ℝ}
    {P : MvPolynomial (Fin n) ℝ} {k : ℝ} :
    IsWeightedHomogeneousPoly w P k ↔ ∀ α ∈ P.support, ∑ i, (α i : ℝ) * w i = k := Iff.rfl

/-- Every `w`-weighted homogeneous polynomial of degree `k` has `weightedAction w` degree `k`. -/
theorem isFlowHomogeneous_weightedPoly {n : ℕ} {w : Fin n → ℝ} {P : MvPolynomial (Fin n) ℝ}
    {k : ℝ} (hP : IsWeightedHomogeneousPoly w P k) :
    IsFlowHomogeneous (weightedAction w) (fun x : EuclideanSpace ℝ (Fin n) ↦ P.eval x.ofLp) k := by
  intro t x; simp only [MvPolynomial.eval_eq']; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hm := isFlowHomogeneous_weightedMonomial w α t x; rw [hP α hα] at hm
  change P.coeff α * weightedMonomial α (weightedAction w t x) =
    Real.exp (k * t) * (P.coeff α * weightedMonomial α x); rw [hm]; ring

/-- Natural mechanical Hamiltonian `H(q, p) = \frac{1}{2} \|p\|^2 + V(q)`. -/
noncomputable def mechanicalHamiltonian {E F : Type*} [Norm F] (V : E → ℝ) (qp : E × F) : ℝ :=
  (1 / 2 : ℝ) * ‖qp.2‖ ^ 2 + V qp.1

/-- Evaluation lemma for `mechanicalHamiltonian`. -/
@[simp, grind =] lemma mechanicalHamiltonian_apply {E F : Type*} [Norm F] (V : E → ℝ)
    (qp : E × F) : mechanicalHamiltonian V qp = (1 / 2 : ℝ) * ‖qp.2‖ ^ 2 + V qp.1 := by rfl

/-- Two-scale exponential dilation `(t, (q, p)) ↦ (e^{\alpha t} • q, e^{\beta t} • p)`. -/
noncomputable def scaledProdAction {E F : Type*} [SMul ℝ E] [SMul ℝ F] (α β t : ℝ)
    (qp : E × F) : E × F := (Real.exp (α * t) • qp.1, Real.exp (β * t) • qp.2)

/-- Evaluation lemma for `scaledProdAction`. -/
@[simp, grind =] lemma scaledProdAction_apply {E F : Type*} [SMul ℝ E] [SMul ℝ F] (α β t : ℝ)
    (qp : E × F) : scaledProdAction α β t qp = (Real.exp (α * t) • qp.1, Real.exp (β * t) • qp.2) :=
  by rfl

/-- Mechanical systems with `d`-homogeneous potentials: when `d \alpha = k` and `2 \beta = k`,
`mechanicalHamiltonian V` has degree `k` on `U ×ˢ Set.univ` under `scaledProdAction α β`. -/
theorem isFlowHomogeneousOn_mechanicalHamiltonian {E F : Type*} [SMul ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {V : E → ℝ} {U : Set E} {d α β k : ℝ} (hV : IsFlowHomogeneousOn
    (isotropicAction (E := E)) V U d) (hdα : d * α = k) (h2β : 2 * β = k) : IsFlowHomogeneousOn
    (scaledProdAction (E := E) (F := F) α β) (mechanicalHamiltonian V) (U ×ˢ Set.univ) k := by
  intro t ⟨q, p⟩ ⟨hq, _⟩ ⟨htq, _⟩
  simp only [mechanicalHamiltonian_apply, scaledProdAction_apply, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
  have hpot : V (Real.exp (α * t) • q) = Real.exp (k * t) * V q := by
    have hv := hV (α * t) q hq htq; rwa [isotropicAction_apply, ← mul_assoc, hdα] at hv
  have hkin : Real.exp ((2 : ℕ) * (β * t)) = Real.exp (k * t) := by norm_num; rw [← mul_assoc, h2β]
  rw [hpot, hkin]; ring

/-- Geodesic kinetic energy `(q, v) ↦ \frac{1}{2} v^{\mathsf{T}} G(q) v`. -/
noncomputable def geodesicKinetic {Q : Type*} {n : ℕ} (G : Q → Matrix (Fin n) (Fin n) ℝ)
    (qv : Q × (Fin n → ℝ)) : ℝ := (1 / 2 : ℝ) * dotProduct qv.2 (G qv.1 *ᵥ qv.2)

/-- Evaluation lemma for `geodesicKinetic`. -/
@[simp, grind =] lemma geodesicKinetic_apply {Q : Type*} {n : ℕ}
    (G : Q → Matrix (Fin n) (Fin n) ℝ) (qv : Q × (Fin n → ℝ)) :
    geodesicKinetic G qv = (1 / 2 : ℝ) * dotProduct qv.2 (G qv.1 *ᵥ qv.2) := by rfl

/-- Geodesic kinetic energy has degree `2` under fiberwise velocity dilation. -/
theorem isFlowHomogeneous_geodesicKinetic_vel {Q : Type*} {n : ℕ}
    (G : Q → Matrix (Fin n) (Fin n) ℝ) : IsFlowHomogeneous
      (fun t (qv : Q × (Fin n → ℝ)) ↦ (qv.1, Real.exp t • qv.2)) (geodesicKinetic G) 2 := by
  intro t ⟨q, v⟩; simp only [geodesicKinetic_apply, Matrix.mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  have hexp : Real.exp t * Real.exp t = Real.exp (2 * t) := by rw [← Real.exp_add, two_mul]
  calc (1 / 2 : ℝ) * (Real.exp t * (Real.exp t * dotProduct v (G q *ᵥ v)))
      = (Real.exp t * Real.exp t) * ((1 / 2 : ℝ) * dotProduct v (G q *ᵥ v)) := by ring
    _ = Real.exp (2 * t) * ((1 / 2 : ℝ) * dotProduct v (G q *ᵥ v)) := by rw [hexp]

/-- Geodesic kinetic energy with `G(ψ_Q(t, q)) = e^{m t} G(q)` has degree `m + 2\beta`. -/
theorem isFlowHomogeneous_geodesicKinetic_scaled {Q : Type*} {n : ℕ} {ψQ : ℝ → Q → Q} (G : Q →
    Matrix (Fin n) (Fin n) ℝ) {m : ℝ} (β : ℝ) (hG : ∀ t q, G (ψQ t q) = Real.exp (m * t) • G q) :
    IsFlowHomogeneous (fun t (qv : Q × (Fin n → ℝ)) ↦ (ψQ t qv.1, Real.exp (β * t) • qv.2))
    (geodesicKinetic G) (m + 2 * β) := by
  intro t ⟨q, v⟩; simp only [geodesicKinetic_apply, hG t q, Matrix.smul_mulVec,
    Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  have hexp : Real.exp (β * t) * (Real.exp (m * t) * Real.exp (β * t)) =
      Real.exp ((m + 2 * β) * t) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc (1 / 2 : ℝ) * (Real.exp (β * t) * (Real.exp (m * t) * (Real.exp (β * t) *
        dotProduct v (G q *ᵥ v))))
      = (Real.exp (β * t) * (Real.exp (m * t) * Real.exp (β * t))) *
          ((1 / 2 : ℝ) * dotProduct v (G q *ᵥ v)) := by ring
    _ = Real.exp ((m + 2 * β) * t) * ((1 / 2 : ℝ) * dotProduct v (G q *ᵥ v)) := by rw [hexp]

/-- Collision-free phase space `\{(q, p) \mid \forall i \ne j,\, q_i \ne q_j\}` for `N` bodies. -/
def nBodyCollisionFree (N d : ℕ) :
    Set ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) :=
  {qp | ∀ i j : Fin N, i ≠ j → qp.1 i ≠ qp.1 j}

/-- Definitional unfolding of `nBodyCollisionFree`. -/
lemma nBodyCollisionFree_def (N d : ℕ) :
    nBodyCollisionFree N d = {qp | ∀ i j : Fin N, i ≠ j → qp.1 i ≠ qp.1 j} := by rfl

/-- Membership characterization for `nBodyCollisionFree`. -/
@[grind =] lemma mem_nBodyCollisionFree_iff {N d : ℕ}
    {qp : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))} :
    qp ∈ nBodyCollisionFree N d ↔ ∀ i j : Fin N, i ≠ j → qp.1 i ≠ qp.1 j := Iff.rfl

/-- Dynamical similarity scaling `(t, (q, p)) ↦ (e^{-2t} q, e^t p)` for the `N`-body problem. -/
noncomputable def nBodyScalingAction {N d : ℕ} (t : ℝ)
    (qp : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) :
    (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)) :=
  (fun i ↦ Real.exp (-2 * t) • qp.1 i, fun i ↦ Real.exp t • qp.2 i)

/-- Componentwise evaluation of `nBodyScalingAction`. -/
@[simp, grind =] lemma nBodyScalingAction_apply {N d : ℕ} (t : ℝ)
    (qp : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) :
    nBodyScalingAction t qp = (fun i ↦ Real.exp (-2 * t) • qp.1 i, fun i ↦ Real.exp t • qp.2 i) :=
  by rfl

/-- Gravitational `N`-body Hamiltonian `H(q, p) = T(p) + V(q)`. -/
noncomputable def nBodyHamiltonian {N d : ℕ} (γ : ℝ) (m : Fin N → ℝ)
    (qp : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) : ℝ :=
  (∑ i : Fin N, ‖qp.2 i‖ ^ 2 / (2 * m i)) -
    ∑ i : Fin N, ∑ j : Fin N, if i < j then (γ * m i * m j) / ‖qp.1 i - qp.1 j‖ else 0

/-- Evaluation lemma for `nBodyHamiltonian`. -/
@[simp, grind =] lemma nBodyHamiltonian_apply {N d : ℕ} (γ : ℝ) (m : Fin N → ℝ)
    (qp : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) :
    nBodyHamiltonian γ m qp = (∑ i : Fin N, ‖qp.2 i‖ ^ 2 / (2 * m i)) -
      ∑ i : Fin N, ∑ j : Fin N, if i < j then (γ * m i * m j) / ‖qp.1 i - qp.1 j‖ else 0 := by rfl

/-- Gravitational `N`-body Hamiltonian has degree `2` on `nBodyCollisionFree N d`. -/
theorem isFlowHomogeneousOn_nBodyHamiltonian (N d : ℕ) (γ : ℝ) (m : Fin N → ℝ) : IsFlowHomogeneousOn
    (nBodyScalingAction (N := N) (d := d)) (nBodyHamiltonian γ m) (nBodyCollisionFree N d) 2 := by
  intro t ⟨q, p⟩ _ _; simp only [nBodyHamiltonian_apply, nBodyScalingAction_apply]
  rw [mul_sub, Finset.mul_sum]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le, mul_pow, ← Real.exp_nat_mul]
    norm_num; ring
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs
    · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos (-2 * t)).le,
        div_mul_eq_div_div, div_right_comm, div_eq_inv_mul, ← Real.exp_neg, neg_mul, neg_neg]
    · simp
end WeightedAndMechanics

/-! ### 8. Conjugate Homogeneity, Triangular Maps, and Cholesky Kinetic Euclideanization -/
section ConjugateTriangularCholesky
/-- Conjugate flow `y ↦ e (ψ t (e.symm y))` transported along an equivalence `e : M ≃ N`. -/
def conjFlow {M N : Type*} (e : M ≃ N) (ψ : ℝ → M → M) (t : ℝ) (y : N) : N := e (ψ t (e.symm y))

/-- Evaluation lemma for `conjFlow`. -/
@[simp, grind =] lemma conjFlow_apply {M N : Type*} (e : M ≃ N) (ψ : ℝ → M → M) (t : ℝ) (y : N) :
    conjFlow e ψ t y = e (ψ t (e.symm y)) := by rfl

/-- Subset conjugate flow-homogeneity for `H ∘ e.symm` under `conjFlow e ψ`. -/
theorem isFlowHomogeneousOn_conjFlow {M N : Type*} (e : M ≃ N) {ψ : ℝ → M → M} {H : M → ℝ} {U : Set
    M} {V : Set N} {k : ℝ} (hUV : ∀ y ∈ V, e.symm y ∈ U) (hH : IsFlowHomogeneousOn ψ H U k) :
    IsFlowHomogeneousOn (conjFlow e ψ) (H ∘ e.symm) V k := fun t y hy hty ↦ by
  simpa [conjFlow_apply] using hH t (e.symm y) (hUV y hy)
    (by simpa [conjFlow_apply] using hUV (conjFlow e ψ t y) hty)

/-- Global conjugate flow-homogeneity equivalence for `conjFlow e ψ`. -/
theorem isFlowHomogeneous_conjFlow_equiv {M N : Type*} (e : M ≃ N) (ψ : ℝ → M → M) (H : N → ℝ)
    (k : ℝ) : IsFlowHomogeneous (conjFlow e ψ) H k ↔ IsFlowHomogeneous ψ (H ∘ e) k :=
  ⟨fun h t x ↦ by simpa [conjFlow_apply] using h t (e x),
    fun h t y ↦ by simpa [conjFlow_apply] using h t (e.symm y)⟩

/-- Lower-triangular bijection on `Fin n → ℝ` via prefix-dependent coordinate equivalences. -/
structure TriangularMap (n : ℕ) where
  /-- Coordinate bijection `x_i ↦ y_i` parameterized by strictly earlier coordinates. -/
  coord : ∀ i : Fin n, (Fin i → ℝ) → (ℝ ≃ ℝ)
namespace TriangularMap
/-- Forward evaluation of `T : TriangularMap n` on `x : Fin n → ℝ`. -/
def toFun {n : ℕ} (T : TriangularMap n) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ T.coord i (fun j : Fin i ↦ x ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) (x i)

/-- Definitional unfolding of `TriangularMap.toFun`. -/
lemma toFun_def {n : ℕ} (T : TriangularMap n) (x : Fin n → ℝ) : T.toFun x =
    fun i ↦ T.coord i (fun j : Fin i ↦ x ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) (x i) := by rfl

/-- Coordinatewise evaluation of `TriangularMap.toFun`. -/
@[simp, grind =] lemma toFun_apply {n : ℕ} (T : TriangularMap n) (x : Fin n → ℝ) (i : Fin n) :
    T.toFun x i = T.coord i (fun j : Fin i ↦ x ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) (x i) := by rfl

/-- Explicit recursive back-substitution inverse `invFun` of a `TriangularMap n`. -/
def invFun {n : ℕ} (T : TriangularMap n) (y : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ Nat.lt_wfRel.wf.fix (C := fun _ ↦ ℝ) (fun k ih ↦
    if hk : k < n then (T.coord ⟨k, hk⟩ fun j : Fin k ↦ ih j.val j.isLt).symm (y ⟨k, hk⟩)
    else 0) i.val

/-- Definitional unfolding of `TriangularMap.invFun`. -/
lemma invFun_def {n : ℕ} (T : TriangularMap n) (y : Fin n → ℝ) : T.invFun y = fun i ↦
    Nat.lt_wfRel.wf.fix (C := fun _ ↦ ℝ) (fun k ih ↦ if hk : k < n then
      (T.coord ⟨k, hk⟩ fun j : Fin k ↦ ih j.val j.isLt).symm (y ⟨k, hk⟩) else 0) i.val := by rfl

/-- Coordinatewise evaluation of `TriangularMap.invFun`. -/
@[simp, grind =] lemma invFun_apply {n : ℕ} (T : TriangularMap n) (y : Fin n → ℝ) (i : Fin n) :
    T.invFun y i = Nat.lt_wfRel.wf.fix (C := fun _ ↦ ℝ) (fun k ih ↦ if hk : k < n then
      (T.coord ⟨k, hk⟩ fun j : Fin k ↦ ih j.val j.isLt).symm (y ⟨k, hk⟩) else 0) i.val := by rfl

/-- Left inverse property of explicit back-substitution: `T.invFun (T.toFun x) = x`. -/
theorem left_inv {n : ℕ} (T : TriangularMap n) (x : Fin n → ℝ) : T.invFun (T.toFun x) = x := by
  have hind : ∀ k : ℕ, ∀ hk : k < n, T.invFun (T.toFun x) ⟨k, hk⟩ = x ⟨k, hk⟩ := fun k ↦
    Nat.strong_induction_on k fun k ih hk ↦ by
      rw [invFun_apply, WellFounded.fix_eq]; split_ifs
      · change (T.coord ⟨k, hk⟩ fun j : Fin k ↦
          T.invFun (T.toFun x) ⟨j.val, Nat.lt_trans j.isLt hk⟩).symm (T.toFun x ⟨k, hk⟩) = x ⟨k, hk⟩
        have hpre : (fun j : Fin k ↦ T.invFun (T.toFun x) ⟨j.val, Nat.lt_trans j.isLt hk⟩) =
            fun j : Fin k ↦ x ⟨j.val, Nat.lt_trans j.isLt hk⟩ :=
          funext fun j ↦ ih j.val j.isLt (Nat.lt_trans j.isLt hk)
        rw [hpre, toFun_apply]; exact (T.coord ⟨k, hk⟩ _).left_inv (x ⟨k, hk⟩)
      · contradiction
  ext ⟨k, hk⟩; exact hind k hk

/-- Right inverse property of explicit back-substitution: `T.toFun (T.invFun y) = y`. -/
theorem right_inv {n : ℕ} (T : TriangularMap n) (y : Fin n → ℝ) : T.toFun (T.invFun y) = y := by
  ext ⟨k, hk⟩; rw [toFun_apply, invFun_apply, WellFounded.fix_eq]
  split_ifs <;> [exact (T.coord ⟨k, hk⟩ _).right_inv (y ⟨k, hk⟩); contradiction]

/-- Equivalence `(Fin n → ℝ) ≃ (Fin n → ℝ)` bundled from a `TriangularMap n`. -/
def toEquiv {n : ℕ} (T : TriangularMap n) : (Fin n → ℝ) ≃ (Fin n → ℝ) where
  toFun := T.toFun; invFun := T.invFun; left_inv := T.left_inv; right_inv := T.right_inv

/-- Definitional unfolding of `TriangularMap.toEquiv`. -/
lemma toEquiv_def {n : ℕ} (T : TriangularMap n) :
    T.toEquiv = ⟨T.toFun, T.invFun, T.left_inv, T.right_inv⟩ := by rfl

/-- Coercion of `T.toEquiv` equals `T.toFun`. -/
@[simp, grind =] lemma toEquiv_apply {n : ℕ} (T : TriangularMap n) (x : Fin n → ℝ) :
    T.toEquiv x = T.toFun x := by rfl

/-- Coercion of `T.toEquiv.symm` equals `T.invFun`. -/
@[simp, grind =] lemma toEquiv_symm_apply {n : ℕ} (T : TriangularMap n) (y : Fin n → ℝ) :
    T.toEquiv.symm y = T.invFun y := by rfl

/-- Construct a `TriangularMap n` from an invertible lower-triangular matrix `L`. -/
noncomputable def ofLowerTriangular {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (hdiag : ∀ i, L i i ≠ 0) : TriangularMap n where
  coord i u := (Equiv.mulLeft₀ (L i i) (hdiag i)).trans
    (Equiv.addLeft (∑ j : Fin i, L i ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ * u j))

/-- Definitional unfolding of `TriangularMap.ofLowerTriangular`. -/
lemma ofLowerTriangular_def {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (hdiag : ∀ i, L i i ≠ 0) :
    ofLowerTriangular L hdiag = ⟨fun i u ↦ (Equiv.mulLeft₀ (L i i) (hdiag i)).trans
      (Equiv.addLeft (∑ j : Fin i, L i ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ * u j))⟩ := by rfl

/-- Coordinate bijection of `TriangularMap.ofLowerTriangular`. -/
@[simp, grind =] lemma ofLowerTriangular_coord {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (hdiag : ∀ i, L i i ≠ 0) (i : Fin n) (u : Fin i → ℝ) :
    (ofLowerTriangular L hdiag).coord i u = (Equiv.mulLeft₀ (L i i) (hdiag i)).trans
      (Equiv.addLeft (∑ j : Fin i, L i ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ * u j)) := by rfl

/-- Forward evaluation of `ofLowerTriangular L hdiag` equals `L *ᵥ x`. -/
theorem ofLowerTriangular_toFun {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (hL : L.IsLowerTriangular)
    (hdiag : ∀ i, L i i ≠ 0) (x : Fin n → ℝ) : (ofLowerTriangular L hdiag).toFun x = L *ᵥ x := by
  ext i; simp only [toFun_apply, ofLowerTriangular_coord, Equiv.trans_apply,
    Equiv.mulLeft₀_apply, Equiv.coe_addLeft, Matrix.mulVec, dotProduct]
  have hsplit : (∑ j : Fin n, L i j * x j) =
      (∑ j ∈ Finset.univ.filter (· < i), L i j * x j) + L i i * x i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < i) (fun j ↦ L i j * x j)]
    congr 1; refine Finset.sum_eq_single i (fun j hj hne ↦ ?_) (fun hi ↦ ?_)
    · have hgt : i < j := lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hj).2) hne.symm
      simp [hL hgt]
    · exact False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_irrefl i⟩))
  rw [hsplit]; congr 1
  exact Finset.sum_bij (fun (j : Fin i) _ ↦ ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- For invertible lower-triangular `L`, `(ofLowerTriangular L hdiag).invFun p = L⁻¹ *ᵥ p`. -/
theorem ofLowerTriangular_invFun {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (hL : L.IsLowerTriangular) (hdiag : ∀ i, L i i ≠ 0) (hdet : IsUnit L.det) (p : Fin n → ℝ) :
    (ofLowerTriangular L hdiag).invFun p = L⁻¹ *ᵥ p := by
  have h1 : L *ᵥ (ofLowerTriangular L hdiag).invFun p = p := by
    rw [← ofLowerTriangular_toFun L hL hdiag, right_inv]
  rw [← Matrix.one_mulVec ((ofLowerTriangular L hdiag).invFun p),
    ← Matrix.nonsing_inv_mul _ hdet, ← Matrix.mulVec_mulVec, h1]
end TriangularMap
private lemma mulVec_transpose_inv_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A.det) (v : Fin n → ℝ) : (Aᵀ)⁻¹ *ᵥ (Aᵀ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (by simpa [Matrix.det_transpose] using hA),
    Matrix.one_mulVec]

private lemma transpose_mulVec_transpose_inv_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A.det) (p : Fin n → ℝ) : Aᵀ *ᵥ ((Aᵀ)⁻¹ *ᵥ p) = p := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (by simpa [Matrix.det_transpose] using hA),
    Matrix.one_mulVec]

/-- Cholesky kinetic Euclideanization `(q, p) ↦ (q, (L(q)^{\mathsf{T}})^{-1} p)`. -/
noncomputable def choleskyKineticEquiv {Q : Type*} {n : ℕ} (L : Q → Matrix (Fin n) (Fin n) ℝ)
    (_ : ∀ q, (L q).IsLowerTriangular) (hL_inv : ∀ q, IsUnit (L q).det) :
    Q × (Fin n → ℝ) ≃ Q × (Fin n → ℝ) where
  toFun qp := (qp.1, ((L qp.1)ᵀ)⁻¹ *ᵥ qp.2); invFun qv := (qv.1, (L qv.1)ᵀ *ᵥ qv.2)
  left_inv qp := by ext1 <;> [rfl; exact transpose_mulVec_transpose_inv_mulVec (hL_inv qp.1) qp.2]
  right_inv qv := by ext1 <;> [rfl; exact mulVec_transpose_inv_mulVec (hL_inv qv.1) qv.2]

/-- Definitional unfolding of `choleskyKineticEquiv`. -/
lemma choleskyKineticEquiv_def {Q : Type*} {n : ℕ} (L : Q → Matrix (Fin n) (Fin n) ℝ)
    (hL_tri : ∀ q, (L q).IsLowerTriangular) (hL_inv : ∀ q, IsUnit (L q).det) :
    choleskyKineticEquiv L hL_tri hL_inv =
      ⟨fun qp ↦ (qp.1, ((L qp.1)ᵀ)⁻¹ *ᵥ qp.2), fun qv ↦ (qv.1, (L qv.1)ᵀ *ᵥ qv.2),
       fun qp ↦ by ext1 <;> [rfl; exact transpose_mulVec_transpose_inv_mulVec (hL_inv qp.1) qp.2],
       fun qv ↦ by ext1 <;> [rfl; exact mulVec_transpose_inv_mulVec (hL_inv qv.1) qv.2]⟩ := by rfl

/-- Forward evaluation of `choleskyKineticEquiv`. -/
@[simp, grind =] lemma choleskyKineticEquiv_apply {Q : Type*} {n : ℕ}
    (L : Q → Matrix (Fin n) (Fin n) ℝ) (hL_tri : ∀ q, (L q).IsLowerTriangular)
    (hL_inv : ∀ q, IsUnit (L q).det) (qp : Q × (Fin n → ℝ)) :
    choleskyKineticEquiv L hL_tri hL_inv qp = (qp.1, ((L qp.1)ᵀ)⁻¹ *ᵥ qp.2) := by rfl

/-- Inverse evaluation of `choleskyKineticEquiv`. -/
@[simp, grind =] lemma choleskyKineticEquiv_symm_apply {Q : Type*} {n : ℕ}
    (L : Q → Matrix (Fin n) (Fin n) ℝ) (hL_tri : ∀ q, (L q).IsLowerTriangular)
    (hL_inv : ∀ q, IsUnit (L q).det) (qv : Q × (Fin n → ℝ)) :
    (choleskyKineticEquiv L hL_tri hL_inv).symm qv = (qv.1, (L qv.1)ᵀ *ᵥ qv.2) := by rfl

/-- Cholesky kinetic Euclideanization identity when `M(q) = L(q)^{\mathsf{T}} L(q)`. -/
theorem choleskyKineticEquiv_comp_symm {Q : Type*} {n : ℕ} {L M : Q → Matrix (Fin n) (Fin n) ℝ}
    (hL_tri : ∀ q, (L q).IsLowerTriangular) (hL_inv : ∀ q, IsUnit (L q).det)
    (hM : ∀ q, M q = (L q)ᵀ * L q) (V : Q → ℝ) (H : Q × (Fin n → ℝ) → ℝ)
    (hH : ∀ q p, H (q, p) = (1 / 2 : ℝ) * dotProduct p ((M q)⁻¹ *ᵥ p) + V q) (q : Q)
    (v : Fin n → ℝ) :
    (H ∘ (choleskyKineticEquiv L hL_tri hL_inv).symm) (q, v) =
      (1 / 2 : ℝ) * dotProduct v v + V q := by
  rw [Function.comp_apply, choleskyKineticEquiv_symm_apply, hH q ((L q)ᵀ *ᵥ v)]
  have hMinv : (M q)⁻¹ = (L q)⁻¹ * ((L q)ᵀ)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_; rw [hM q, mul_assoc, ← mul_assoc (L q),
      Matrix.mul_nonsing_inv _ (hL_inv q), one_mul,
      Matrix.mul_nonsing_inv _ (by simpa [Matrix.det_transpose] using hL_inv q)]
  rw [hMinv, ← Matrix.mulVec_mulVec, mulVec_transpose_inv_mulVec (hL_inv q) v,
    ← Matrix.vecMul_transpose, Matrix.transpose_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hL_inv q), Matrix.one_mulVec]

/-- Flow-homogeneity of Cholesky-Euclideanized Hamiltonian under velocity scaling. -/
theorem isFlowHomogeneous_choleskyKineticEquiv_comp_symm {Q : Type*} {n : ℕ}
    {L M : Q → Matrix (Fin n) (Fin n) ℝ} (hL_tri : ∀ q, (L q).IsLowerTriangular)
    (hL_inv : ∀ q, IsUnit (L q).det) (hM : ∀ q, M q = (L q)ᵀ * L q) {ψV : ℝ → Q → Q}
    {V : Q → ℝ} {k : ℝ} (hV : IsFlowHomogeneous ψV V k) (H : Q × (Fin n → ℝ) → ℝ)
    (hH : ∀ q p, H (q, p) = (1 / 2 : ℝ) * dotProduct p ((M q)⁻¹ *ᵥ p) + V q) :
    IsFlowHomogeneous
      (fun t (qv : Q × (Fin n → ℝ)) ↦ (ψV t qv.1, Real.exp ((1 / 2 : ℝ) * k * t) • qv.2))
      (H ∘ (choleskyKineticEquiv L hL_tri hL_inv).symm) k := by
  intro t ⟨q, v⟩
  rw [choleskyKineticEquiv_comp_symm hL_tri hL_inv hM V H hH (ψV t q),
    choleskyKineticEquiv_comp_symm hL_tri hL_inv hM V H hH q v,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, hV t q]
  have hexp : Real.exp ((1 / 2 : ℝ) * (k * t)) * Real.exp ((1 / 2 : ℝ) * (k * t)) =
      Real.exp (k * t) := by rw [← Real.exp_add]; congr 1; ring
  dsimp only; rw [smul_eq_mul, mul_assoc (1 / 2 : ℝ), ← mul_assoc (Real.exp _), hexp]; ring

/-- Conjugate flow-homogeneity of `H(q, p)` under the Cholesky-transported flow. -/
theorem isFlowHomogeneous_choleskyKinetic {Q : Type*} {n : ℕ} {L M : Q → Matrix (Fin n) (Fin n) ℝ}
    (hL_tri : ∀ q, (L q).IsLowerTriangular) (hL_inv : ∀ q, IsUnit (L q).det)
    (hM : ∀ q, M q = (L q)ᵀ * L q) {ψV : ℝ → Q → Q} {V : Q → ℝ} {k : ℝ}
    (hV : IsFlowHomogeneous ψV V k) (H : Q × (Fin n → ℝ) → ℝ)
    (hH : ∀ q p, H (q, p) = (1 / 2 : ℝ) * dotProduct p ((M q)⁻¹ *ᵥ p) + V q) :
    IsFlowHomogeneous
      (conjFlow (choleskyKineticEquiv L hL_tri hL_inv).symm
        (fun t (qv : Q × (Fin n → ℝ)) ↦ (ψV t qv.1, Real.exp ((1 / 2 : ℝ) * k * t) • qv.2)))
      H k := by
  rw [isFlowHomogeneous_conjFlow_equiv]
  exact isFlowHomogeneous_choleskyKineticEquiv_comp_symm hL_tri hL_inv hM hV H hH
end ConjugateTriangularCholesky

/-! ### 9. Concrete Domain Witnesses -/
section DomainWitnesses
/-- Positive domain witness: quadratic form `x_0^2 + 2 x_1^2` under non-diagonal linear flow. -/
private theorem isFlowHomogeneous_quadratic_witness : IsFlowHomogeneous
    (linearAction !![(1 : ℝ), 2; -1, 1]) (quadraticFormFun !![(1 : ℝ), 0; 0, 2]) 2 := by
  have hS : (!![(1 : ℝ), 0; 0, 2]).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp
  refine (isFlowHomogeneous_quadraticFormFun_iff_sylvester _ _ hS 2).mpr ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> norm_num

/-- Negative domain witness: `x ↦ \|x\|^2 + 1` is not flow-homogeneous of any degree. -/
private theorem not_isFlowHomogeneous_inhomogeneous_witness :
    ¬ ∃ k : ℝ, IsFlowHomogeneous (isotropicAction (E := EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ dotProduct x.ofLp x.ofLp + 1) k := by
  rintro ⟨k, hk⟩; have h0 := hk 1 0
  simp only [isotropicAction_apply, smul_zero, WithLp.ofLp_zero, dotProduct_zero, zero_add,
    mul_one] at h0
  have hk0 : k = 0 := Real.exp_injective (by simpa using h0.symm)
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hx := hk 1 x; rw [hk0, zero_mul, Real.exp_zero, one_mul] at hx
  have hdotx : dotProduct x.ofLp x.ofLp = 1 := by simp [x, dotProduct, Fin.sum_univ_two]
  have hdotex : dotProduct (isotropicAction 1 x).ofLp (isotropicAction 1 x).ofLp =
      (Real.exp 1) ^ 2 := by simp [x, dotProduct, Fin.sum_univ_two, sq]
  change dotProduct (isotropicAction 1 x).ofLp (isotropicAction 1 x).ofLp + 1 =
    dotProduct x.ofLp x.ofLp + 1 at hx
  rw [hdotex, hdotx] at hx; nlinarith [Real.one_lt_exp_iff.mpr zero_lt_one]

/-- Cholesky kinetic Euclideanization witness for a position-dependent SPD mass matrix. -/
private theorem choleskyKinetic_witness :
    let L : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun q ↦ !![1, 0; q 0, 2]
    let M : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun q ↦ (L q)ᵀ * L q
    let V : (Fin 2 → ℝ) → ℝ := fun q ↦ q 0 ^ 2 + q 1 ^ 2
    let H : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ :=
      fun qp ↦ (1 / 2 : ℝ) * dotProduct qp.2 ((M qp.1)⁻¹ *ᵥ qp.2) + V qp.1
    ∃ (hL_tri : ∀ q, (L q).IsLowerTriangular) (hL_inv : ∀ q, IsUnit (L q).det),
      IsFlowHomogeneous (fun t (qv : (Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
        (Real.exp t • qv.1, Real.exp ((1 / 2 : ℝ) * 2 * t) • qv.2))
        (H ∘ (choleskyKineticEquiv L hL_tri hL_inv).symm) 2 := by
  intro L M V H
  have hL_tri : ∀ q, (L q).IsLowerTriangular := fun q i j hij ↦ by
    change i < j at hij; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;> simp_all [L]
  have hL_inv : ∀ q, IsUnit (L q).det := fun q ↦ by simp [L, Matrix.det_fin_two]
  have hV : IsFlowHomogeneous (fun t (q : Fin 2 → ℝ) ↦ Real.exp t • q) V 2 := fun t q ↦ by
    simp only [V, Pi.smul_apply, smul_eq_mul, mul_pow, ← Real.exp_nat_mul]; norm_num; ring
  exact ⟨hL_tri, hL_inv, isFlowHomogeneous_choleskyKineticEquiv_comp_symm
    hL_tri hL_inv (fun _ ↦ rfl) hV H (fun _ _ ↦ rfl)⟩

/-- Non-vacuity witness for subset and infinitesimal straightening of rank-deficient linear
actions on `{x : ℝ² | 0 < x₁}` with nilpotent `A = [[0, 1], [0, 0]]`, `w₀ = (0, 1)`, and
`s(x) = x₀ / x₁`. -/
private theorem rankDeficientStraightening_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let w : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![0, 1]
    let s : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 / x 1
    let G : (Fin 1 → ℝ) → ℝ := fun u ↦ (u 0) ^ 2 + 1
    let U : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 1}
    IsFlowHomogeneousOn (linearAction A)
      (fun x ↦ Real.exp (2 * s x) * G (fun i ↦ dotProduct (w i) x.ofLp)) U 2 := by
  intro A w s G U
  have hU : IsOpen U := isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  have hw : ∀ i, Aᵀ *ᵥ w i = 0 := fun _ ↦ by
    ext j; fin_cases j <;> simp [A, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hlin1 : ∀ t (x : EuclideanSpace ℝ (Fin 2)), linearAction A t x 1 = x 1 := fun t x ↦ by
    have hdot := dotProduct_linearAction_of_transpose_mulVec_eq_zero (hw 0) t x
    simpa [w, dotProduct, Fin.sum_univ_two] using hdot
  have hinv : ∀ t, Set.MapsTo (linearAction A t) U U := fun t x hx ↦ by
    change 0 < linearAction A t x 1; rw [hlin1]; exact hx
  have hG : Differentiable ℝ G := ((differentiable_apply (0 : Fin 1)).pow 2).add_const 1
  let c₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let c₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hs_fderiv : ∀ x ∈ U, HasFDerivAt s
      (c₀ x • ((-(x 1 ^ 2)⁻¹) • c₁) + (c₁ x)⁻¹ • c₀) x := fun x hx ↦ by
    change 0 < x 1 at hx
    have hinv1 : HasFDerivAt (fun y ↦ (c₁ y)⁻¹) ((-(x 1 ^ 2)⁻¹) • c₁) x :=
      ((hasDerivAt_inv (ne_of_gt hx)).hasFDerivAt.comp x c₁.hasFDerivAt).congr_fderiv
        (by ext v; simp [c₁]; ring)
    simpa [s, div_eq_mul_inv, c₀, c₁] using c₀.hasFDerivAt.fun_mul hinv1
  have hs_diff : DifferentiableOn ℝ s U := fun x hx ↦
    (hs_fderiv x hx).differentiableAt.differentiableWithinAt
  have hs_rect : ∀ x ∈ U, ⟪WithLp.toLp 2 (A *ᵥ x.ofLp), gradient s x⟫_ℝ = 1 := fun x hx ↦ by
    change 0 < x 1 at hx
    rw [inner_gradient_right, (hs_fderiv x hx).fderiv]
    suffices (x 1)⁻¹ * x 1 = 1 by simpa [c₀, c₁, A, dotProduct, Fin.sum_univ_two] using this
    exact inv_mul_cancel₀ (ne_of_gt hx)
  have _hrect := isFlowHomogeneousOn_rankDeficientStraightening_of_inner_gradient A w s G U 2 hU
    hinv hw hG hs_diff hs_rect
  refine rankDeficientStraighteningOn A w s G U 2 hw fun t x hx _ ↦ ?_
  have hlin0 : linearAction A t x 0 = x 0 + t * x 1 := by
    let φ : ℝ → ℝ := fun τ ↦ linearAction A τ x 0 - τ * x 1
    have hφ : ∀ τ : ℝ, HasDerivAt φ 0 τ := fun τ ↦ by
      have hA0 : (A *ᵥ (linearAction A τ x).ofLp) 0 = x 1 := by
        simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add]
        exact hlin1 τ x
      have hd := c₀.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_linearAction A τ x)
      have hd' : HasDerivAt (fun s ↦ linearAction A s x 0) (x 1) τ := by
        simpa [Function.comp_def, c₀, hA0] using hd
      exact (hd'.fun_sub ((hasDerivAt_id τ).mul_const (x 1))).congr_deriv (by simp)
    have hconst := is_const_of_deriv_eq_zero (fun τ ↦ (hφ τ).differentiableAt)
      (fun τ ↦ (hφ τ).deriv) t 0
    simp only [φ, linearAction_zero, zero_mul, sub_zero] at hconst
    linarith
  change 0 < x 1 at hx
  change linearAction A t x 0 / linearAction A t x 1 = x 0 / x 1 + t
  rw [hlin0, hlin1]; field_simp [ne_of_gt hx]
end DomainWitnesses

end PaperLib.NumericalAnalysis
