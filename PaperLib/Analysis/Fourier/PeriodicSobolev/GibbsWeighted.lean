module

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic
public import PaperLib.Analysis.Fourier.PeriodicSobolev.Operators
public import PaperLib.Analysis.Fourier.PeriodicSobolev.Gradient
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Fourier.Monomial

/-!
# Torus Smooth Calculus, Boltzmann–Gibbs Measure, and Weighted Poincaré Inequality

This module extends the periodic Sobolev space framework on the unit $d$-torus
$\mathbb{T}^d = \mathrm{UnitAddTorus}(\mathrm{Fin}\ d)$ with unit-period box measure bridges,
intrinsic smooth differential calculus, Boltzmann–Gibbs probability measures associated with
continuous potentials, the weighted zero-mean subspace $H^{1,0}(\mu_V)$, and the weighted
Poincaré inequality on $\mathbb{T}^d$.

All results in this module are proved under standard Lean axioms.

## Main declarations

* `UnitAddTorus.periodicBoxMeasure_one`, `UnitAddTorus.integral_periodicBoxMeasure_one`,
  `UnitAddTorus.ae_periodicBoxMeasure_one_iff`: unit-period bridge between `periodicBoxMeasure d 1`
  and Haar `volume`.
* `UnitAddTorus.torusProj`, `UnitAddTorus.IsTorusContDiff`, `UnitAddTorus.torusSliceDeriv`,
  `UnitAddTorus.torusGrad`, `UnitAddTorus.torusHessian`, `UnitAddTorus.torusMatrixDiv`:
  projection from $\mathbb{R}^d$ to $\mathbb{T}^d$, lifted $C^k$ regularity, intrinsic coordinate
  partial derivatives, gradient, Hessian matrix, and column-wise matrix divergence.
* `UnitAddTorus.gibbsPartitionFunc`, `UnitAddTorus.gibbsDensity`, `UnitAddTorus.gibbsMeasure`,
  `UnitAddTorus.exists_bounds_exp_neg`, `UnitAddTorus.gibbsPartitionFunc_pos`,
  `UnitAddTorus.gibbsDensity_pos`, `UnitAddTorus.continuous_gibbsDensity`,
  `UnitAddTorus.exists_bounds_gibbsDensity`, `UnitAddTorus.integral_gibbsDensity_eq_one`,
  `UnitAddTorus.isProbabilityMeasure_gibbsMeasure`, `UnitAddTorus.integral_gibbsMeasure_eq`,
  `UnitAddTorus.gibbsDensity_const`: Boltzmann–Gibbs probability measure $\mu_V$ with positive
  continuous density $\rho_V(q) = Z_V^{-1} e^{-V(q)}$.
* `UnitAddTorus.gibbsL2NormSq`, `UnitAddTorus.gibbsMean`, `UnitAddTorus.gibbsZeroMeanSubspace`,
  `UnitAddTorus.exists_nonzero_mem_gibbsZeroMeanSubspace`,
  `UnitAddTorus.gibbs_poincare_inequality`: weighted $L^2(\mu_V)$ squared norm, $\mu_V$-mean,
  closed zero-mean Sobolev subspace $H^{1,0}(\mu_V)$, non-triviality in dimension $d > 0$, and the
  weighted Poincaré inequality.
* `UnitAddTorus.isTorusContDiff_and_gibbsPartitionFunc_pos_cos_witness`: concrete smooth
  potential witness $V(q) = \cos(2\pi q)$ on $\mathbb{T}^1$.
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace

public section

namespace UnitAddTorus

/-! ### 1. Unit-Period Box Measure Bridge -/

section UnitPeriodBridge

/-- The unit-period box measure `periodicBoxMeasure d 1` equals Haar `volume` on
`UnitAddTorus (Fin d)`. -/
@[simp]
theorem periodicBoxMeasure_one (d : ℕ) :
    periodicBoxMeasure d 1 = (volume : Measure (UnitAddTorus (Fin d))) := by
  rw [periodicBoxMeasure_def]
  simp

/-- Integration against `periodicBoxMeasure d 1` agrees with integration against Haar `volume`. -/
theorem integral_periodicBoxMeasure_one {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : UnitAddTorus (Fin d) → E) :
    ∫ x, f x ∂(periodicBoxMeasure d 1) = ∫ x, f x := by
  rw [periodicBoxMeasure_one]

/-- Almost-everywhere properties for `periodicBoxMeasure d 1` and Haar `volume` coincide. -/
theorem ae_periodicBoxMeasure_one_iff {d : ℕ} {p : UnitAddTorus (Fin d) → Prop} :
    (∀ᵐ x ∂periodicBoxMeasure d 1, p x) ↔ ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))), p x := by
  rw [periodicBoxMeasure_one]

end UnitPeriodBridge

/-! ### 2. Smooth Calculus on the Unit Torus -/

section SmoothCalculus

/-- Canonical quotient projection from `EuclideanSpace ℝ (Fin d)` onto `UnitAddTorus (Fin d)`. -/
def torusProj (d : ℕ) : EuclideanSpace ℝ (Fin d) → UnitAddTorus (Fin d) :=
  fun x i ↦ (x i : UnitAddCircle)

/-- Definitional unfolding of `torusProj`. -/
theorem torusProj_def (d : ℕ) :
    torusProj d = fun x i ↦ (x i : UnitAddCircle) := by rfl

/-- Pointwise evaluation of `torusProj`. -/
@[simp]
theorem torusProj_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    torusProj d x i = (x i : UnitAddCircle) := by rfl

/-- `torusProj d` is continuous. -/
theorem continuous_torusProj (d : ℕ) : Continuous (torusProj d) := by
  rw [torusProj_def]
  refine continuous_pi fun i ↦ ?_
  exact (QuotientAddGroup.continuous_mk).comp ((EuclideanSpace.proj i).continuous)

/-- `torusProj d` is surjective. -/
theorem torusProj_surjective (d : ℕ) : Function.Surjective (torusProj d) := by
  intro q
  choose x hx using fun i : Fin d ↦ QuotientAddGroup.mk_surjective (q i)
  refine ⟨WithLp.toLp 2 x, funext fun i ↦ ?_⟩
  simpa [torusProj_apply] using hx i

/-- `torusProj d` is invariant under integer lattice translations. -/
theorem torusProj_add_int (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ) :
    torusProj d (x + WithLp.toLp 2 (fun i ↦ (k i : ℝ))) = torusProj d x := by
  ext i
  simp only [torusProj_apply, PiLp.add_apply]
  have hk : ((k i : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨k i, by simp⟩
  rw [QuotientAddGroup.mk_add, hk, add_zero]

/-- `torusProj d` is additive. -/
theorem torusProj_add (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    torusProj d (x + y) = torusProj d x + torusProj d y := by
  ext i
  simp only [torusProj_apply, PiLp.add_apply, Pi.add_apply, QuotientAddGroup.mk_add]

private theorem isQuotientMap_torusProj (d : ℕ) : IsQuotientMap (torusProj d) := by
  have hopen : IsOpenMap (torusProj d) := by
    have hpi : IsOpenMap (Pi.map fun _ : Fin d ↦ ((↑) : ℝ → UnitAddCircle)) :=
      IsOpenMap.piMap (fun _ ↦ QuotientAddGroup.isOpenMap_coe)
        (Filter.Eventually.of_forall fun _ ↦ QuotientAddGroup.mk_surjective)
    have hcomp :=
      hpi.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toHomeomorph.isOpenMap
    exact hcomp
  exact hopen.isQuotientMap (continuous_torusProj d) (torusProj_surjective d)

/-- A map on `UnitAddTorus (Fin d)` is $C^k$-smooth if its lift along `torusProj d` is
$C^k$-smooth on `EuclideanSpace ℝ (Fin d)`. -/
def IsTorusContDiff {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : WithTop ℕ∞) (f : UnitAddTorus (Fin d) → E) : Prop :=
  ContDiff ℝ k (f ∘ torusProj d)

/-- Definitional characterization of `IsTorusContDiff`. -/
theorem isTorusContDiff_def {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : WithTop ℕ∞) (f : UnitAddTorus (Fin d) → E) :
    IsTorusContDiff k f ↔ ContDiff ℝ k (f ∘ torusProj d) := by rfl

/-- Simp characterization of `IsTorusContDiff`. -/
@[simp]
theorem isTorusContDiff_iff {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : WithTop ℕ∞) (f : UnitAddTorus (Fin d) → E) :
    IsTorusContDiff k f ↔ ContDiff ℝ k (f ∘ torusProj d) := by rfl

/-- Every $C^k$-smooth function on the unit torus is continuous. -/
theorem IsTorusContDiff.continuous {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : WithTop ℕ∞} {f : UnitAddTorus (Fin d) → E} (hf : IsTorusContDiff k f) :
    Continuous f :=
  (isQuotientMap_torusProj d).continuous_iff.mpr ((isTorusContDiff_iff k f).mp hf).continuous

/-- Monotonicity of `IsTorusContDiff` in the regularity order `k`. -/
theorem IsTorusContDiff.of_le {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k₁ k₂ : WithTop ℕ∞} {f : UnitAddTorus (Fin d) → E} (hf : IsTorusContDiff k₂ f)
    (h : k₁ ≤ k₂) : IsTorusContDiff k₁ f :=
  ((isTorusContDiff_iff k₂ f).mp hf).of_le h

/-- Constant functions on the unit torus are $C^k$-smooth for all `k`. -/
theorem isTorusContDiff_const {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : WithTop ℕ∞) (c : E) :
    IsTorusContDiff (d := d) k (fun _ : UnitAddTorus (Fin d) ↦ c) :=
  contDiff_const

/-- The sum of two $C^k$-smooth functions on the unit torus is $C^k$-smooth. -/
theorem IsTorusContDiff.add {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : WithTop ℕ∞} {f g : UnitAddTorus (Fin d) → E}
    (hf : IsTorusContDiff k f) (hg : IsTorusContDiff k g) :
    IsTorusContDiff k (fun q ↦ f q + g q) :=
  ((isTorusContDiff_iff k f).mp hf).add ((isTorusContDiff_iff k g).mp hg)

/-- Pointwise scalar multiplication of $C^k$-smooth functions on the unit torus is $C^k$-smooth. -/
theorem IsTorusContDiff.smul {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : WithTop ℕ∞} {f : UnitAddTorus (Fin d) → ℝ} {g : UnitAddTorus (Fin d) → E}
    (hf : IsTorusContDiff k f) (hg : IsTorusContDiff k g) :
    IsTorusContDiff k (fun q ↦ f q • g q) :=
  ((isTorusContDiff_iff k f).mp hf).smul ((isTorusContDiff_iff k g).mp hg)

/-- The product of two $C^k$-smooth functions on the unit torus is $C^k$-smooth. -/
theorem IsTorusContDiff.mul {d : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {k : WithTop ℕ∞} {f g : UnitAddTorus (Fin d) → A}
    (hf : IsTorusContDiff k f) (hg : IsTorusContDiff k g) :
    IsTorusContDiff k (fun q ↦ f q * g q) :=
  ((isTorusContDiff_iff k f).mp hf).mul ((isTorusContDiff_iff k g).mp hg)

/-- The exponential of a real-valued $C^k$-smooth function on the unit torus is $C^k$-smooth. -/
theorem IsTorusContDiff.exp {d : ℕ} {k : WithTop ℕ∞} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : IsTorusContDiff k f) :
    IsTorusContDiff k (fun q ↦ Real.exp (f q)) :=
  (Real.contDiff_exp.of_le le_top).comp ((isTorusContDiff_iff k f).mp hf)

/-- Intrinsic $i$-th coordinate partial derivative of a real-valued function on
`UnitAddTorus (Fin d)`. -/
noncomputable def torusSliceDeriv {d : ℕ} (i : Fin d) (f : UnitAddTorus (Fin d) → ℝ)
    (q : UnitAddTorus (Fin d)) : ℝ :=
  deriv (fun t : ℝ ↦ f (q + Pi.single i (t : UnitAddCircle))) 0

/-- Definitional unfolding of `torusSliceDeriv`. -/
theorem torusSliceDeriv_def {d : ℕ} (i : Fin d) (f : UnitAddTorus (Fin d) → ℝ) :
    torusSliceDeriv i f =
      fun q ↦ deriv (fun t : ℝ ↦ f (q + Pi.single i (t : UnitAddCircle))) 0 := by rfl

/-- Pointwise evaluation of `torusSliceDeriv`. -/
@[simp]
theorem torusSliceDeriv_apply {d : ℕ} (i : Fin d) (f : UnitAddTorus (Fin d) → ℝ)
    (q : UnitAddTorus (Fin d)) :
    torusSliceDeriv i f q = deriv (fun t : ℝ ↦ f (q + Pi.single i (t : UnitAddCircle))) 0 := by
  rfl

/-- The coordinate partial derivative of a constant function vanishes identically. -/
theorem torusSliceDeriv_const {d : ℕ} (i : Fin d) (c : ℝ) (q : UnitAddTorus (Fin d)) :
    torusSliceDeriv i (fun _ ↦ c) q = 0 := by
  rw [torusSliceDeriv_apply, deriv_const]

private theorem differentiableAt_torusSlice {d : ℕ} (i : Fin d) {f : UnitAddTorus (Fin d) → ℝ}
    (hf : IsTorusContDiff 1 f) (q : UnitAddTorus (Fin d)) :
    DifferentiableAt ℝ (fun t : ℝ ↦ f (q + Pi.single i (t : UnitAddCircle))) 0 := by
  rcases torusProj_surjective d q with ⟨x, rfl⟩
  let ei : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single i (1 : ℝ))
  have hEq : (fun t : ℝ ↦ f (torusProj d x + Pi.single i (t : UnitAddCircle))) =
      (f ∘ torusProj d) ∘ fun t : ℝ ↦ x + t • ei := by
    funext t
    simp only [Function.comp_apply]
    congr 1
    rw [torusProj_add]
    congr 1
    ext j
    by_cases hji : j = i
    · subst hji
      simp [torusProj_apply, ei]
    · simp [torusProj_apply, ei, hji]
  rw [hEq]
  have hf_diff : Differentiable ℝ (f ∘ torusProj d) :=
    ((isTorusContDiff_iff 1 f).mp hf).differentiable one_ne_zero
  have hline : DifferentiableAt ℝ (fun t : ℝ ↦ x + t • ei) 0 :=
    (differentiableAt_const x).add (differentiableAt_id.smul_const ei)
  exact (hf_diff _).comp 0 hline

/-- Linearity of `torusSliceDeriv` under addition of $C^1$ torus functions. -/
theorem torusSliceDeriv_add {d : ℕ} (i : Fin d) {f g : UnitAddTorus (Fin d) → ℝ}
    (hf : IsTorusContDiff 1 f) (hg : IsTorusContDiff 1 g) (q : UnitAddTorus (Fin d)) :
    torusSliceDeriv i (fun p ↦ f p + g p) q =
      torusSliceDeriv i f q + torusSliceDeriv i g q := by
  rw [torusSliceDeriv_apply, torusSliceDeriv_apply, torusSliceDeriv_apply]
  exact deriv_add (differentiableAt_torusSlice i hf q) (differentiableAt_torusSlice i hg q)

/-- Homogeneity of `torusSliceDeriv` under scalar multiplication. -/
theorem torusSliceDeriv_smul {d : ℕ} (i : Fin d) (c : ℝ) (f : UnitAddTorus (Fin d) → ℝ)
    (q : UnitAddTorus (Fin d)) :
    torusSliceDeriv i (fun p ↦ c * f p) q = c * torusSliceDeriv i f q := by
  rw [torusSliceDeriv_apply, torusSliceDeriv_apply, deriv_const_mul_field]

/-- Intrinsic Euclidean gradient of a real-valued function on `UnitAddTorus (Fin d)`. -/
noncomputable def torusGrad {d : ℕ} (f : UnitAddTorus (Fin d) → ℝ) (q : UnitAddTorus (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ torusSliceDeriv i f q)

/-- Definitional unfolding of `torusGrad`. -/
theorem torusGrad_def {d : ℕ} (f : UnitAddTorus (Fin d) → ℝ) :
    torusGrad f = fun q ↦ WithLp.toLp 2 (fun i ↦ torusSliceDeriv i f q) := by rfl

/-- Coordinatewise evaluation of `torusGrad`. -/
@[simp]
theorem torusGrad_apply {d : ℕ} (f : UnitAddTorus (Fin d) → ℝ) (q : UnitAddTorus (Fin d))
    (i : Fin d) :
    torusGrad f q i = torusSliceDeriv i f q := by rfl

/-- The gradient of a constant function vanishes identically. -/
@[simp]
theorem torusGrad_const {d : ℕ} (c : ℝ) (q : UnitAddTorus (Fin d)) :
    torusGrad (fun _ ↦ c) q = 0 := by
  ext i
  simp

/-- Intrinsic Hessian matrix of a real-valued function on `UnitAddTorus (Fin d)`. -/
noncomputable def torusHessian {d : ℕ} (f : UnitAddTorus (Fin d) → ℝ) (q : UnitAddTorus (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ torusSliceDeriv i (torusSliceDeriv j f) q

/-- Definitional unfolding of `torusHessian`. -/
theorem torusHessian_def {d : ℕ} (f : UnitAddTorus (Fin d) → ℝ) :
    torusHessian f = fun q ↦ Matrix.of fun i j ↦ torusSliceDeriv i (torusSliceDeriv j f) q := by
  rfl

/-- Entrywise evaluation of `torusHessian`. -/
@[simp]
theorem torusHessian_apply {d : ℕ} (f : UnitAddTorus (Fin d) → ℝ) (q : UnitAddTorus (Fin d))
    (i j : Fin d) :
    torusHessian f q i j = torusSliceDeriv i (torusSliceDeriv j f) q := by rfl

/-- The Hessian of a constant function vanishes identically. -/
@[simp]
theorem torusHessian_const {d : ℕ} (c : ℝ) (q : UnitAddTorus (Fin d)) :
    torusHessian (fun _ ↦ c) q = 0 := by
  ext i j
  simp only [torusHessian_apply, Matrix.zero_apply]
  have h0 : torusSliceDeriv j (fun _ : UnitAddTorus (Fin d) ↦ c) = fun _ ↦ 0 := by
    funext p
    exact torusSliceDeriv_const j c p
  rw [h0, torusSliceDeriv_const]

/-- Column-wise divergence of a matrix-valued field on `UnitAddTorus (Fin d)`:
`(torusMatrixDiv D q) i = ∑ j, ∂_j (D · j i) q`. -/
noncomputable def torusMatrixDiv {d : ℕ} (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (q : UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ ∑ j : Fin d, torusSliceDeriv j (fun p ↦ D p j i) q)

/-- Definitional unfolding of `torusMatrixDiv`. -/
theorem torusMatrixDiv_def {d : ℕ} (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    torusMatrixDiv D =
      fun q ↦ WithLp.toLp 2 (fun i ↦ ∑ j : Fin d, torusSliceDeriv j (fun p ↦ D p j i) q) := by
  rfl

/-- Coordinatewise evaluation of `torusMatrixDiv`. -/
@[simp]
theorem torusMatrixDiv_apply {d : ℕ} (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (q : UnitAddTorus (Fin d)) (i : Fin d) :
    torusMatrixDiv D q i = ∑ j : Fin d, torusSliceDeriv j (fun p ↦ D p j i) q := by rfl

/-- The matrix divergence of a constant matrix field vanishes identically. -/
@[simp]
theorem torusMatrixDiv_const {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (q : UnitAddTorus (Fin d)) :
    torusMatrixDiv (fun _ ↦ M) q = 0 := by
  ext i
  simp

end SmoothCalculus

/-! ### 3. Boltzmann–Gibbs Probability Measure on the Unit Torus -/

section GibbsMeasure

/-- Partition function $Z_V = \int_{\mathbb{T}^d} e^{-V(q)}\,dq$ of a potential $V$. -/
noncomputable def gibbsPartitionFunc {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ) : ℝ :=
  ∫ q, Real.exp (-V q)

/-- Definitional unfolding of `gibbsPartitionFunc`. -/
theorem gibbsPartitionFunc_def {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ) :
    gibbsPartitionFunc V = ∫ q, Real.exp (-V q) := by rfl

/-- Normalized Boltzmann–Gibbs density $\rho_V(q) = Z_V^{-1} e^{-V(q)}$ on $\mathbb{T}^d$. -/
noncomputable def gibbsDensity {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (q : UnitAddTorus (Fin d)) : ℝ :=
  (gibbsPartitionFunc V)⁻¹ * Real.exp (-V q)

/-- Definitional unfolding of `gibbsDensity`. -/
theorem gibbsDensity_def {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ) :
    gibbsDensity V = fun q ↦ (gibbsPartitionFunc V)⁻¹ * Real.exp (-V q) := by rfl

/-- Pointwise evaluation of `gibbsDensity`. -/
@[simp]
theorem gibbsDensity_apply {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ) (q : UnitAddTorus (Fin d)) :
    gibbsDensity V q = (gibbsPartitionFunc V)⁻¹ * Real.exp (-V q) := by rfl

/-- Boltzmann–Gibbs measure $\mu_V(dq) = \rho_V(q)\,dq$ on `UnitAddTorus (Fin d)`. -/
noncomputable def gibbsMeasure {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ) :
    Measure (UnitAddTorus (Fin d)) :=
  (volume : Measure (UnitAddTorus (Fin d))).withDensity
    (fun q ↦ ENNReal.ofReal (gibbsDensity V q))

/-- Definitional unfolding of `gibbsMeasure`. -/
theorem gibbsMeasure_def {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ) :
    gibbsMeasure V = (volume : Measure (UnitAddTorus (Fin d))).withDensity
      (fun q ↦ ENNReal.ofReal (gibbsDensity V q)) := by rfl

/-- Uniform positive lower and upper bounds on $e^{-V}$ for continuous $V$ on the compact torus. -/
theorem exists_bounds_exp_neg {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ} (hV : Continuous V) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ q, m ≤ Real.exp (-V q) ∧ Real.exp (-V q) ≤ M := by
  have hcont : Continuous fun q : UnitAddTorus (Fin d) ↦ Real.exp (-V q) :=
    Real.continuous_exp.comp hV.neg
  obtain ⟨q₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  obtain ⟨q₁, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  refine ⟨Real.exp (-V q₀), Real.exp (-V q₁), Real.exp_pos _, hmin (Set.mem_univ q₁), fun q ↦
    ⟨hmin (Set.mem_univ q), hmax (Set.mem_univ q)⟩⟩

/-- The partition function $Z_V$ of a continuous potential is strictly positive. -/
theorem gibbsPartitionFunc_pos {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ} (hV : Continuous V) :
    0 < gibbsPartitionFunc V := by
  obtain ⟨m, _, hm, _, hbounds⟩ := exists_bounds_exp_neg hV
  have hint : Integrable (fun q : UnitAddTorus (Fin d) ↦ Real.exp (-V q)) volume :=
    (Real.continuous_exp.comp hV.neg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle : ∫ _ : UnitAddTorus (Fin d), m ≤ ∫ q, Real.exp (-V q) :=
    integral_mono (integrable_const m) hint fun q ↦ (hbounds q).1
  rw [integral_const, probReal_univ, one_smul] at hle
  rw [gibbsPartitionFunc_def]
  linarith

/-- The Boltzmann–Gibbs density $\rho_V$ of a continuous potential is strictly positive
everywhere. -/
theorem gibbsDensity_pos {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ} (hV : Continuous V)
    (q : UnitAddTorus (Fin d)) : 0 < gibbsDensity V q := by
  rw [gibbsDensity_apply]
  exact mul_pos (inv_pos.mpr (gibbsPartitionFunc_pos hV)) (Real.exp_pos _)

/-- The Boltzmann–Gibbs density $\rho_V$ of a continuous potential is continuous. -/
theorem continuous_gibbsDensity {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ} (hV : Continuous V) :
    Continuous (gibbsDensity V) := by
  rw [gibbsDensity_def]
  exact continuous_const.mul (Real.continuous_exp.comp hV.neg)

/-- Uniform positive lower and upper bounds on the Boltzmann–Gibbs density $\rho_V$ for continuous
potentials $V$. -/
theorem exists_bounds_gibbsDensity {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ} (hV : Continuous V) :
    ∃ μMin μMax : ℝ, 0 < μMin ∧ μMin ≤ μMax ∧
      ∀ q, μMin ≤ gibbsDensity V q ∧ gibbsDensity V q ≤ μMax := by
  obtain ⟨m, M, hm, hmM, hbounds⟩ := exists_bounds_exp_neg hV
  have hZ : 0 < gibbsPartitionFunc V := gibbsPartitionFunc_pos hV
  have hZinv : 0 < (gibbsPartitionFunc V)⁻¹ := inv_pos.mpr hZ
  refine ⟨(gibbsPartitionFunc V)⁻¹ * m, (gibbsPartitionFunc V)⁻¹ * M, mul_pos hZinv hm,
    mul_le_mul_of_nonneg_left hmM hZinv.le, fun q ↦ ?_⟩
  rw [gibbsDensity_apply]
  exact ⟨mul_le_mul_of_nonneg_left (hbounds q).1 hZinv.le,
    mul_le_mul_of_nonneg_left (hbounds q).2 hZinv.le⟩

/-- The Boltzmann–Gibbs density $\rho_V$ integrates to $1$ against Haar `volume`. -/
theorem integral_gibbsDensity_eq_one {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ} (hV : Continuous V) :
    ∫ q, gibbsDensity V q = 1 := by
  have hZne : gibbsPartitionFunc V ≠ 0 := (gibbsPartitionFunc_pos hV).ne'
  simp only [gibbsDensity_apply, integral_const_mul]
  rw [← gibbsPartitionFunc_def, inv_mul_cancel₀ hZne]

/-- The Boltzmann–Gibbs measure $\mu_V$ of a continuous potential is a probability measure. -/
theorem isProbabilityMeasure_gibbsMeasure {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ}
    (hV : Continuous V) : IsProbabilityMeasure (gibbsMeasure V) := by
  constructor
  rw [gibbsMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint : Integrable (gibbsDensity V) volume :=
    (continuous_gibbsDensity hV).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnonneg : 0 ≤ᵐ[volume] gibbsDensity V :=
    Filter.Eventually.of_forall fun q ↦ (gibbsDensity_pos hV q).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg, integral_gibbsDensity_eq_one hV,
    ENNReal.ofReal_one]

/-- Integration against `gibbsMeasure V` equals Haar integration weighted by `gibbsDensity V`. -/
theorem integral_gibbsMeasure_eq {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ} (hV : Continuous V)
    (f : UnitAddTorus (Fin d) → ℝ) :
    ∫ q, f q ∂(gibbsMeasure V) = ∫ q, f q * gibbsDensity V q := by
  rw [gibbsMeasure_def]
  have hmeas : Measurable fun q : UnitAddTorus (Fin d) ↦ ENNReal.ofReal (gibbsDensity V q) :=
    (continuous_gibbsDensity hV).measurable.ennreal_ofReal
  have hlt : ∀ᵐ q ∂(volume : Measure (UnitAddTorus (Fin d))),
      ENNReal.ofReal (gibbsDensity V q) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (gibbsDensity_pos hV q).le, smul_eq_mul, mul_comm]

/-- A constant potential induces the uniform density $\rho_c \equiv 1$. -/
theorem gibbsDensity_const {d : ℕ} (c : ℝ) (q : UnitAddTorus (Fin d)) :
    gibbsDensity (fun _ ↦ c) q = 1 := by
  rw [gibbsDensity_apply, gibbsPartitionFunc_def, integral_const, probReal_univ, one_smul,
    inv_mul_cancel₀ (Real.exp_pos (-c)).ne']

end GibbsMeasure

/-! ### 4. Weighted $L^2(\mu_V)$ Norm, Zero-Mean Subspace, and Weighted Poincaré Inequality -/

section WeightedPoincare

private theorem integrable_toL2_mul_gibbsDensity {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ}
    (hV : Continuous V) (u : PeriodicSobolev d 1 1) :
    Integrable (fun q ↦ PeriodicSobolev.toL2 u q * gibbsDensity V q) volume := by
  have huL1 : Integrable (fun q ↦ PeriodicSobolev.toL2 u q) volume := by
    have hmem : MemLp (PeriodicSobolev.toL2 u) 2 volume := by
      simpa [periodicBoxMeasure_one] using Lp.memLp (PeriodicSobolev.toL2 u)
    exact hmem.integrable one_le_two
  obtain ⟨_, μMax, _, _, hbounds⟩ := exists_bounds_gibbsDensity hV
  have hmul : Integrable (fun q ↦ gibbsDensity V q * PeriodicSobolev.toL2 u q) volume := by
    refine huL1.bdd_mul (c := μMax) (continuous_gibbsDensity hV).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (gibbsDensity_pos hV q)]
    exact (hbounds q).2
  exact hmul.congr (Filter.Eventually.of_forall fun q ↦ mul_comm _ _)

private theorem integrable_toL2_sq_volume {d : ℕ} (u : PeriodicSobolev d 1 1) :
    Integrable (fun q ↦ (PeriodicSobolev.toL2 u q) ^ 2) volume := by
  have hmem : MemLp (PeriodicSobolev.toL2 u) 2 volume := by
    simpa [periodicBoxMeasure_one] using Lp.memLp (PeriodicSobolev.toL2 u)
  simpa using hmem.integrable_sq

private theorem integrable_toL2_sq_mul_gibbsDensity {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ}
    (hV : Continuous V) (u : PeriodicSobolev d 1 1) :
    Integrable (fun q ↦ (PeriodicSobolev.toL2 u q) ^ 2 * gibbsDensity V q) volume := by
  obtain ⟨_, μMax, _, _, hbounds⟩ := exists_bounds_gibbsDensity hV
  have hmul : Integrable (fun q ↦ gibbsDensity V q * (PeriodicSobolev.toL2 u q) ^ 2) volume := by
    refine (integrable_toL2_sq_volume u).bdd_mul (c := μMax)
      (continuous_gibbsDensity hV).aestronglyMeasurable (Filter.Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (gibbsDensity_pos hV q)]
    exact (hbounds q).2
  exact hmul.congr (Filter.Eventually.of_forall fun q ↦ mul_comm _ _)

private theorem integral_toL2_sq_eq_norm_sq {d : ℕ} (u : PeriodicSobolev d 1 1) :
    ∫ q, (PeriodicSobolev.toL2 u q) ^ 2 = ‖PeriodicSobolev.toL2 u‖ ^ 2 := by
  have h := L2.inner_def (𝕜 := ℝ) (PeriodicSobolev.toL2 u) (PeriodicSobolev.toL2 u)
  rw [real_inner_self_eq_norm_sq, integral_periodicBoxMeasure_one] at h
  rw [h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  simp [sq]

private theorem integral_periodicGradL2_norm_sq {d : ℕ} (u : PeriodicSobolev d 1 1) :
    ∫ q, ‖periodicGradL2 d 1 u q‖ ^ 2 = ‖periodicGradL2 d 1 u‖ ^ 2 := by
  have h := integral_inner_periodicGradL2_eq_periodicGradInner (d := d) (L := 1) u u
  rw [integral_periodicBoxMeasure_one] at h
  have hE : periodicGradInner d 1 u u = ‖periodicGradL2 d 1 u‖ ^ 2 := by
    rw [← inner_periodicGradL2_eq_periodicGradInner, real_inner_self_eq_norm_sq]
  rw [← hE, ← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  dsimp only
  rw [real_inner_self_eq_norm_sq]

private theorem integrable_periodicGradL2_norm_sq {d : ℕ} (u : PeriodicSobolev d 1 1) :
    Integrable (fun q ↦ ‖periodicGradL2 d 1 u q‖ ^ 2) volume := by
  have hmem : MemLp (periodicGradL2 d 1 u) 2 volume := by
    simpa [periodicBoxMeasure_one] using Lp.memLp (periodicGradL2 d 1 u)
  simpa using hmem.norm.integrable_sq

private theorem integrable_periodicGradL2_norm_sq_mul_gibbsDensity {d : ℕ}
    {V : UnitAddTorus (Fin d) → ℝ} (hV : Continuous V) (u : PeriodicSobolev d 1 1) :
    Integrable (fun q ↦ ‖periodicGradL2 d 1 u q‖ ^ 2 * gibbsDensity V q) volume := by
  obtain ⟨_, μMax, _, _, hbounds⟩ := exists_bounds_gibbsDensity hV
  have hmul :
      Integrable (fun q ↦ gibbsDensity V q * ‖periodicGradL2 d 1 u q‖ ^ 2) volume := by
    refine (integrable_periodicGradL2_norm_sq u).bdd_mul (c := μMax)
      (continuous_gibbsDensity hV).aestronglyMeasurable (Filter.Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (gibbsDensity_pos hV q)]
    exact (hbounds q).2
  exact hmul.congr (Filter.Eventually.of_forall fun q ↦ mul_comm _ _)

/-- Weighted $L^2(\mu_V)$ squared norm $\int_{\mathbb{T}^d} u(q)^2 \rho_V(q)\,dq$ of
$u \in H^1_{\mathrm{per}}(\mathbb{T}^d)$. -/
noncomputable def gibbsL2NormSq {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (u : PeriodicSobolev d 1 1) : ℝ :=
  ∫ q, (PeriodicSobolev.toL2 u q) ^ 2 * gibbsDensity V q

/-- Definitional unfolding of `gibbsL2NormSq`. -/
theorem gibbsL2NormSq_def {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ) (u : PeriodicSobolev d 1 1) :
    gibbsL2NormSq V u = ∫ q, (PeriodicSobolev.toL2 u q) ^ 2 * gibbsDensity V q := by rfl

/-- The weighted $L^2(\mu_V)$ squared norm is non-negative for continuous $V$. -/
theorem gibbsL2NormSq_nonneg {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ} (hV : Continuous V)
    (u : PeriodicSobolev d 1 1) : 0 ≤ gibbsL2NormSq V u := by
  rw [gibbsL2NormSq_def]
  exact integral_nonneg fun q ↦ mul_nonneg (sq_nonneg _) (gibbsDensity_pos hV q).le

/-- The weighted $L^2(\mu_V)$ squared norm is strictly positive on every nonzero Sobolev
element when $V$ is continuous. -/
theorem gibbsL2NormSq_pos_of_ne_zero {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ} (hV : Continuous V)
    {u : PeriodicSobolev d 1 1} (hu : u ≠ 0) : 0 < gibbsL2NormSq V u := by
  obtain ⟨μMin, _, hμMin, _, hbounds⟩ := exists_bounds_gibbsDensity hV
  have hle : ∫ q, (PeriodicSobolev.toL2 u q) ^ 2 * μMin ≤
      ∫ q, (PeriodicSobolev.toL2 u q) ^ 2 * gibbsDensity V q :=
    integral_mono ((integrable_toL2_sq_volume u).mul_const μMin)
      (integrable_toL2_sq_mul_gibbsDensity hV u)
      fun q ↦ mul_le_mul_of_nonneg_left (hbounds q).1 (sq_nonneg _)
  rw [integral_mul_const, integral_toL2_sq_eq_norm_sq] at hle
  have hne : PeriodicSobolev.toL2 u ≠ 0 := by
    intro h0
    apply hu
    apply PeriodicSobolev.val_injective
    simpa [PeriodicSobolev.toL2_apply] using h0
  have hnorm_pos : 0 < ‖PeriodicSobolev.toL2 u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  rw [gibbsL2NormSq_def]
  linarith [mul_pos hnorm_pos hμMin]

/-- Quadratic scaling of `gibbsL2NormSq` under scalar multiplication. -/
theorem gibbsL2NormSq_smul {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ) (c : ℝ)
    (u : PeriodicSobolev d 1 1) :
    gibbsL2NormSq V (c • u) = c ^ 2 * gibbsL2NormSq V u := by
  rw [gibbsL2NormSq_def, gibbsL2NormSq_def, ← integral_const_mul]
  have hae : (PeriodicSobolev.toL2 (c • u) : UnitAddTorus (Fin d) → ℝ) =ᵐ[volume]
      fun q ↦ c * PeriodicSobolev.toL2 u q := by
    rw [map_smul]
    have h := (ae_periodicBoxMeasure_one_iff).mp (Lp.coeFn_smul c (PeriodicSobolev.toL2 u))
    filter_upwards [h] with q hq
    simpa [Pi.smul_apply, smul_eq_mul] using hq
  refine integral_congr_ae ?_
  filter_upwards [hae] with q hq
  rw [hq]
  ring

/-- Weighted mean $\int_{\mathbb{T}^d} u(q) \rho_V(q)\,dq$ of
$u \in H^1_{\mathrm{per}}(\mathbb{T}^d)$ with respect to $\mu_V$. -/
noncomputable def gibbsMean {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (u : PeriodicSobolev d 1 1) : ℝ :=
  ∫ q, PeriodicSobolev.toL2 u q * gibbsDensity V q

/-- Definitional unfolding of `gibbsMean`. -/
theorem gibbsMean_def {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ) (u : PeriodicSobolev d 1 1) :
    gibbsMean V u = ∫ q, PeriodicSobolev.toL2 u q * gibbsDensity V q := by rfl

/-- Additivity of `gibbsMean` for continuous potentials $V$. -/
theorem gibbsMean_add {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ} (hV : Continuous V)
    (u v : PeriodicSobolev d 1 1) :
    gibbsMean V (u + v) = gibbsMean V u + gibbsMean V v := by
  rw [gibbsMean_def, gibbsMean_def, gibbsMean_def]
  have hae : (PeriodicSobolev.toL2 (u + v) : UnitAddTorus (Fin d) → ℝ) =ᵐ[volume]
      fun q ↦ PeriodicSobolev.toL2 u q + PeriodicSobolev.toL2 v q := by
    rw [map_add]
    have h := (ae_periodicBoxMeasure_one_iff).mp
      (Lp.coeFn_add (PeriodicSobolev.toL2 u) (PeriodicSobolev.toL2 v))
    filter_upwards [h] with q hq
    simpa [Pi.add_apply] using hq
  have heq : ∫ q, PeriodicSobolev.toL2 (u + v) q * gibbsDensity V q =
      ∫ q, (PeriodicSobolev.toL2 u q * gibbsDensity V q +
        PeriodicSobolev.toL2 v q * gibbsDensity V q) := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with q hq
    rw [hq, add_mul]
  rw [heq, integral_add (integrable_toL2_mul_gibbsDensity hV u)
    (integrable_toL2_mul_gibbsDensity hV v)]

/-- Homogeneity of `gibbsMean` under scalar multiplication. -/
theorem gibbsMean_smul {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ) (c : ℝ)
    (u : PeriodicSobolev d 1 1) :
    gibbsMean V (c • u) = c * gibbsMean V u := by
  rw [gibbsMean_def, gibbsMean_def, ← integral_const_mul]
  have hae : (PeriodicSobolev.toL2 (c • u) : UnitAddTorus (Fin d) → ℝ) =ᵐ[volume]
      fun q ↦ c * PeriodicSobolev.toL2 u q := by
    rw [map_smul]
    have h := (ae_periodicBoxMeasure_one_iff).mp (Lp.coeFn_smul c (PeriodicSobolev.toL2 u))
    filter_upwards [h] with q hq
    simpa [Pi.smul_apply, smul_eq_mul] using hq
  refine integral_congr_ae ?_
  filter_upwards [hae] with q hq
  rw [hq, mul_assoc]

/-- The Gibbs mean of `0` vanishes. -/
@[simp]
theorem gibbsMean_zero {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ) :
    gibbsMean V 0 = 0 := by
  rw [gibbsMean_def]
  have hae : (PeriodicSobolev.toL2 (0 : PeriodicSobolev d 1 1) : UnitAddTorus (Fin d) → ℝ)
      =ᵐ[volume] 0 := by
    rw [map_zero]
    exact (ae_periodicBoxMeasure_one_iff).mp (Lp.coeFn_zero ℝ 2 (periodicBoxMeasure d 1))
  have h0 : (fun q ↦ PeriodicSobolev.toL2 (0 : PeriodicSobolev d 1 1) q * gibbsDensity V q)
      =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hae] with q hq
    rw [hq, Pi.zero_apply, zero_mul]
  rw [integral_congr_ae h0, integral_zero]

/-- The weighted zero-mean Sobolev subspace
$H^{1,0}(\mu_V) = \{u \in H^1_{\mathrm{per}}(\mathbb{T}^d) : u \rho_V \in L^1,\;
\int u \rho_V = 0\}$. For continuous potentials $V$, integrability holds automatically. -/
def gibbsZeroMeanSubspace {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ) :
    Submodule ℝ (PeriodicSobolev d 1 1) where
  carrier := { u | Integrable (fun q ↦ PeriodicSobolev.toL2 u q * gibbsDensity V q) volume ∧
      gibbsMean V u = 0 }
  zero_mem' := by
    refine ⟨?_, gibbsMean_zero V⟩
    have hae : (PeriodicSobolev.toL2 (0 : PeriodicSobolev d 1 1) : UnitAddTorus (Fin d) → ℝ)
        =ᵐ[volume] 0 := by
      rw [map_zero]
      exact (ae_periodicBoxMeasure_one_iff).mp (Lp.coeFn_zero ℝ 2 (periodicBoxMeasure d 1))
    refine (integrable_zero _ _ _).congr ?_
    filter_upwards [hae] with q hq
    rw [hq, Pi.zero_apply, zero_mul]
  add_mem' := by
    intro u v hu hv
    have hae : (PeriodicSobolev.toL2 (u + v) : UnitAddTorus (Fin d) → ℝ) =ᵐ[volume]
        fun q ↦ PeriodicSobolev.toL2 u q + PeriodicSobolev.toL2 v q := by
      rw [map_add]
      have h := (ae_periodicBoxMeasure_one_iff).mp
        (Lp.coeFn_add (PeriodicSobolev.toL2 u) (PeriodicSobolev.toL2 v))
      filter_upwards [h] with q hq
      simpa [Pi.add_apply] using hq
    have hmul : (fun q ↦ PeriodicSobolev.toL2 (u + v) q * gibbsDensity V q) =ᵐ[volume]
        fun q ↦ PeriodicSobolev.toL2 u q * gibbsDensity V q +
          PeriodicSobolev.toL2 v q * gibbsDensity V q := by
      filter_upwards [hae] with q hq
      rw [hq, add_mul]
    refine ⟨(hu.1.add hv.1).congr hmul.symm, ?_⟩
    rw [gibbsMean_def, integral_congr_ae hmul, integral_add hu.1 hv.1]
    rw [← gibbsMean_def, ← gibbsMean_def, hu.2, hv.2, add_zero]
  smul_mem' := by
    intro c u hu
    have hae : (PeriodicSobolev.toL2 (c • u) : UnitAddTorus (Fin d) → ℝ) =ᵐ[volume]
        fun q ↦ c * PeriodicSobolev.toL2 u q := by
      rw [map_smul]
      have h := (ae_periodicBoxMeasure_one_iff).mp (Lp.coeFn_smul c (PeriodicSobolev.toL2 u))
      filter_upwards [h] with q hq
      simpa [Pi.smul_apply, smul_eq_mul] using hq
    have hmul : (fun q ↦ PeriodicSobolev.toL2 (c • u) q * gibbsDensity V q) =ᵐ[volume]
        fun q ↦ c * (PeriodicSobolev.toL2 u q * gibbsDensity V q) := by
      filter_upwards [hae] with q hq
      rw [hq, mul_assoc]
    refine ⟨(hu.1.const_mul c).congr hmul.symm, ?_⟩
    rw [gibbsMean_smul, hu.2, mul_zero]

/-- Definitional membership characterization of `gibbsZeroMeanSubspace`. -/
theorem gibbsZeroMeanSubspace_def {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (u : PeriodicSobolev d 1 1) :
    u ∈ gibbsZeroMeanSubspace V ↔
      Integrable (fun q ↦ PeriodicSobolev.toL2 u q * gibbsDensity V q) volume ∧
        gibbsMean V u = 0 := by rfl

/-- For continuous potentials $V$, membership in `gibbsZeroMeanSubspace V` is equivalent to
vanishing Gibbs mean. -/
theorem mem_gibbsZeroMeanSubspace_iff {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ} (hV : Continuous V)
    (u : PeriodicSobolev d 1 1) :
    u ∈ gibbsZeroMeanSubspace V ↔ gibbsMean V u = 0 :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨integrable_toL2_mul_gibbsDensity hV u, h⟩⟩

/-- For continuous potentials $V$, `gibbsZeroMeanSubspace V` is closed in
`PeriodicSobolev d 1 1`. -/
theorem isClosed_gibbsZeroMeanSubspace {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ}
    (hV : Continuous V) :
    IsClosed (gibbsZeroMeanSubspace V : Set (PeriodicSobolev d 1 1)) := by
  have hρL2 : MemLp (gibbsDensity V) 2 (periodicBoxMeasure d 1) := by
    rw [periodicBoxMeasure_one]
    exact (continuous_gibbsDensity hV).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let ρLp : Lp ℝ 2 (periodicBoxMeasure d 1) := hρL2.toLp (gibbsDensity V)
  have hEq : (gibbsZeroMeanSubspace V : Set (PeriodicSobolev d 1 1)) =
      (fun u : PeriodicSobolev d 1 1 ↦ ⟪ρLp, PeriodicSobolev.toL2 u⟫_ℝ) ⁻¹' {0} := by
    ext u
    simp only [SetLike.mem_coe, mem_gibbsZeroMeanSubspace_iff hV, Set.mem_preimage,
      Set.mem_singleton_iff]
    have hinner : ⟪ρLp, PeriodicSobolev.toL2 u⟫_ℝ = gibbsMean V u := by
      rw [L2.inner_def, integral_periodicBoxMeasure_one, gibbsMean_def]
      have hρae : (ρLp : UnitAddTorus (Fin d) → ℝ) =ᵐ[volume] gibbsDensity V :=
        (ae_periodicBoxMeasure_one_iff).mp hρL2.coeFn_toLp
      refine integral_congr_ae ?_
      filter_upwards [hρae] with q hq
      simp only [RCLike.inner_apply, conj_trivial, hq]
    rw [hinner]
  rw [hEq]
  exact isClosed_singleton.preimage
    ((innerSL ℝ ρLp).continuous.comp PeriodicSobolev.toL2.continuous)

private noncomputable def constOneSobolev (d : ℕ) : PeriodicSobolev d 1 1 :=
  PeriodicSobolev.ofRealFourierCoeffs
    (fun k ↦ if k = 0 then 1 else 0)
    (fun _ ↦ 0)
    (fun k ↦ by simp)
    (fun _ ↦ by simp)
    (summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp only [Finset.mem_singleton] at hk
      simp [hk])

private theorem toL2_constOneSobolev_ae (d : ℕ) :
    (PeriodicSobolev.toL2 (constOneSobolev d) : UnitAddTorus (Fin d) → ℝ) =ᵐ[volume]
      fun _ ↦ (1 : ℝ) := by
  have h1 : MemLp (fun _ : UnitAddTorus (Fin d) ↦ (1 : ℝ)) 2 (periodicBoxMeasure d 1) :=
    memLp_const 1
  let oneLp : Lp ℝ 2 (periodicBoxMeasure d 1) := h1.toLp (fun _ ↦ 1)
  have hone_ae : (oneLp : UnitAddTorus (Fin d) → ℝ) =ᵐ[volume] fun _ ↦ (1 : ℝ) :=
    (ae_periodicBoxMeasure_one_iff).mp h1.coeFn_toLp
  have hval : (constOneSobolev d).val = oneLp := by
    refine eq_of_torusCoeff_eq_periodic zero_lt_one (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [torusCosCoeff_congr_ae hone_ae, torusCosCoeff_const]
      change torusCosCoeff (PeriodicSobolev.ofRealFourierCoeffs _ _ _ _ _).val k = _
      rw [PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs]
    · rw [torusSinCoeff_congr_ae hone_ae, torusSinCoeff_const]
      change torusSinCoeff (PeriodicSobolev.ofRealFourierCoeffs _ _ _ _ _).val k = _
      rw [PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs]
  rw [PeriodicSobolev.toL2_apply, hval]
  exact hone_ae

private theorem gibbsMean_constOneSobolev {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ}
    (hV : Continuous V) : gibbsMean V (constOneSobolev d) = 1 := by
  rw [gibbsMean_def]
  have hcongr : (fun q ↦ PeriodicSobolev.toL2 (constOneSobolev d) q * gibbsDensity V q)
      =ᵐ[volume] gibbsDensity V := by
    filter_upwards [toL2_constOneSobolev_ae d] with q hq
    rw [hq, one_mul]
  rw [integral_congr_ae hcongr, integral_gibbsDensity_eq_one hV]

/-- In every positive dimension `d > 0`, the weighted zero-mean Sobolev subspace
`gibbsZeroMeanSubspace V` contains a nonzero element. -/
theorem exists_nonzero_mem_gibbsZeroMeanSubspace {d : ℕ} (hd : 0 < d)
    {V : UnitAddTorus (Fin d) → ℝ} (hV : Continuous V) :
    ∃ u : PeriodicSobolev d 1 1, u ∈ gibbsZeroMeanSubspace V ∧ u ≠ 0 := by
  let i0 : Fin d := ⟨0, hd⟩
  let k1 : Fin d → ℤ := Pi.single i0 1
  have hne : k1 ≠ -k1 := fun h ↦ by
    have h0 := congrFun h i0
    simp [k1] at h0
  let s : (Fin d → ℤ) → ℝ := fun k ↦ if k = k1 then 1 else if k = -k1 then -1 else 0
  have hs_odd : ∀ k, s (-k) = -s k := fun k ↦ by
    by_cases h1 : k = k1
    · subst h1; simp [s, hne.symm]
    · by_cases h2 : k = -k1
      · subst h2; simp [s, hne.symm]
      · simp [s, h1, h2, show -k ≠ k1 from fun h ↦ h2 (by rw [← h, neg_neg]),
          show -k ≠ -k1 from fun h ↦ h1 (neg_inj.1 h)]
  let u₁ : PeriodicSobolev d 1 1 := PeriodicSobolev.ofRealFourierCoeffs (fun _ ↦ 0) s
    (fun _ ↦ rfl) hs_odd (summable_of_ne_finset_zero (s := {k1, -k1}) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [s, hk.1, hk.2])
  let c : ℝ := gibbsMean V u₁
  let u : PeriodicSobolev d 1 1 := u₁ - c • constOneSobolev d
  refine ⟨u, ?_, ?_⟩
  · rw [mem_gibbsZeroMeanSubspace_iff hV]
    have hsub : u = u₁ + (-c) • constOneSobolev d := by
      dsimp only [u]
      rw [sub_eq_add_neg, neg_smul]
    rw [hsub, gibbsMean_add hV, gibbsMean_smul, gibbsMean_constOneSobolev hV]
    ring
  · intro hu0
    have hsin_u1 : torusSinCoeff u₁.val k1 = 1 := by
      change torusSinCoeff (PeriodicSobolev.ofRealFourierCoeffs _ _ _ _ _).val k1 = 1
      rw [PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs]
      simp [s]
    have hsin_c1 : torusSinCoeff (constOneSobolev d).val k1 = 0 := by
      change torusSinCoeff (PeriodicSobolev.ofRealFourierCoeffs _ _ _ _ _).val k1 = 0
      rw [PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs]
    have hsin_u : torusSinCoeff u.val k1 = 1 := by
      change torusSinCoeff (u₁ - c • constOneSobolev d).val k1 = 1
      rw [PeriodicSobolev.val_sub, PeriodicSobolev.val_smul,
        torusSinCoeff_sub_periodic zero_lt_one, torusSinCoeff_smul_periodic zero_lt_one,
        hsin_u1, hsin_c1]
      ring
    have h0 := congrArg (fun w : PeriodicSobolev d 1 1 ↦ torusSinCoeff w.val k1) hu0
    rw [PeriodicSobolev.val_zero, torusSinCoeff_zero_periodic zero_lt_one, hsin_u] at h0
    linarith

private theorem periodicFluctProj_eq_sub_mean {d : ℕ} (u : PeriodicSobolev d 1 1) :
    periodicFluctProj d 1 1 u =
      u - periodicMean (PeriodicSobolev.toL2 u) • constOneSobolev d := by
  apply PeriodicSobolev.val_injective
  refine eq_of_torusCoeff_eq_periodic zero_lt_one (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_periodicFluctProj, PeriodicSobolev.val_sub, PeriodicSobolev.val_smul,
      torusCosCoeff_sub_periodic zero_lt_one, torusCosCoeff_smul_periodic zero_lt_one]
    have hc1 : torusCosCoeff (constOneSobolev d).val k = if k = 0 then 1 else 0 := by
      change torusCosCoeff (PeriodicSobolev.ofRealFourierCoeffs _ _ _ _ _).val k = _
      rw [PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs]
    rw [hc1, periodicMean_def, PeriodicSobolev.toL2_apply]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk]
  · rw [torusSinCoeff_periodicFluctProj, PeriodicSobolev.val_sub, PeriodicSobolev.val_smul,
      torusSinCoeff_sub_periodic zero_lt_one, torusSinCoeff_smul_periodic zero_lt_one]
    have hs1 : torusSinCoeff (constOneSobolev d).val k = 0 := by
      change torusSinCoeff (PeriodicSobolev.ofRealFourierCoeffs _ _ _ _ _).val k = 0
      rw [PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs]
    rw [hs1, mul_zero, sub_zero]
    by_cases hk : k = 0
    · subst hk; simp [torusSinCoeff_zero]
    · simp [hk]

private theorem periodicGradEnergy_periodicFluctProj {d : ℕ} (u : PeriodicSobolev d 1 1) :
    periodicGradEnergy d 1 (periodicFluctProj d 1 1 u) = periodicGradEnergy d 1 u := by
  rw [periodicGradEnergy_def, periodicGradEnergy_def]
  congr 1
  funext k
  rw [torusCosCoeff_periodicFluctProj, torusSinCoeff_periodicFluctProj]
  by_cases hk : k = 0
  · subst hk
    simp [periodicFreqSq_zero]
  · simp [hk]

/-- Weighted Poincaré inequality on the unit torus $\mathbb{T}^d$ with respect to the
Boltzmann–Gibbs measure $\mu_V$: for every continuous potential $V$, there exists $C > 0$ such
that for every $u \in H^{1,0}(\mu_V)$,
$$\int_{\mathbb{T}^d} u(q)^2 \rho_V(q)\,dq \le
  C \int_{\mathbb{T}^d} \|\nabla u(q)\|^2 \rho_V(q)\,dq.$$ -/
theorem gibbs_poincare_inequality {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ} (hV : Continuous V) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : PeriodicSobolev d 1 1, u ∈ gibbsZeroMeanSubspace V →
      gibbsL2NormSq V u ≤ C * ∫ q, ‖periodicGradL2 d 1 u q‖ ^ 2 * gibbsDensity V q := by
  obtain ⟨μMin, μMax, hμMin, hμLe, hbounds⟩ := exists_bounds_gibbsDensity hV
  have hμMax : 0 < μMax := lt_of_lt_of_le hμMin hμLe
  have h2pi_sq : 0 < (2 * Real.pi) ^ 2 := by positivity
  refine ⟨μMax / ((2 * Real.pi) ^ 2 * μMin), by positivity, fun u hu ↦ ?_⟩
  have hmean : gibbsMean V u = 0 := (mem_gibbsZeroMeanSubspace_iff hV u).mp hu
  let uBar : ℝ := periodicMean (PeriodicSobolev.toL2 u)
  let v : PeriodicSobolev d 1 1 := periodicFluctProj d 1 1 u
  have hv_ae : (PeriodicSobolev.toL2 v : UnitAddTorus (Fin d) → ℝ) =ᵐ[volume]
      fun q ↦ PeriodicSobolev.toL2 u q - uBar := by
    have hv_eq : v = u - uBar • constOneSobolev d := periodicFluctProj_eq_sub_mean u
    rw [hv_eq, map_sub, map_smul]
    have hsub := (ae_periodicBoxMeasure_one_iff).mp
      (Lp.coeFn_sub (PeriodicSobolev.toL2 u) (uBar • PeriodicSobolev.toL2 (constOneSobolev d)))
    have hsmul := (ae_periodicBoxMeasure_one_iff).mp
      (Lp.coeFn_smul uBar (PeriodicSobolev.toL2 (constOneSobolev d)))
    filter_upwards [hsub, hsmul, toL2_constOneSobolev_ae d] with q hq1 hq2 hq3
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hq1 hq2
    rw [hq1, hq2, hq3, mul_one]
  -- Step 1: Variance minimization under the zero-mean Gibbs constraint
  have hstep1 : gibbsL2NormSq V u ≤ gibbsL2NormSq V v := by
    have hexpand : (fun q ↦ (PeriodicSobolev.toL2 v q) ^ 2 * gibbsDensity V q) =ᵐ[volume]
        fun q ↦ ((PeriodicSobolev.toL2 u q) ^ 2 * gibbsDensity V q -
          (2 * uBar) * (PeriodicSobolev.toL2 u q * gibbsDensity V q)) +
          uBar ^ 2 * gibbsDensity V q := by
      filter_upwards [hv_ae] with q hq
      rw [hq]
      ring
    have hint1 : Integrable (fun q ↦ (PeriodicSobolev.toL2 u q) ^ 2 * gibbsDensity V q) volume :=
      integrable_toL2_sq_mul_gibbsDensity hV u
    have hint2 : Integrable (fun q ↦ (2 * uBar) * (PeriodicSobolev.toL2 u q * gibbsDensity V q))
        volume := (integrable_toL2_mul_gibbsDensity hV u).const_mul (2 * uBar)
    have hint12 : Integrable (fun q ↦ (PeriodicSobolev.toL2 u q) ^ 2 * gibbsDensity V q -
        (2 * uBar) * (PeriodicSobolev.toL2 u q * gibbsDensity V q)) volume :=
      hint1.sub hint2
    have hint3 : Integrable (fun q ↦ uBar ^ 2 * gibbsDensity V q) volume :=
      ((continuous_gibbsDensity hV).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul (uBar ^ 2)
    rw [gibbsL2NormSq_def V v, integral_congr_ae hexpand,
      integral_add hint12 hint3, integral_sub hint1 hint2,
      integral_const_mul, integral_const_mul, ← gibbsL2NormSq_def, ← gibbsMean_def,
      hmean, integral_gibbsDensity_eq_one hV]
    nlinarith [sq_nonneg uBar]
  -- Step 2: Upper bound by `μMax`
  have hstep2 : gibbsL2NormSq V v ≤ μMax * ‖PeriodicSobolev.toL2 v‖ ^ 2 := by
    have hle : ∫ q, (PeriodicSobolev.toL2 v q) ^ 2 * gibbsDensity V q ≤
        ∫ q, (PeriodicSobolev.toL2 v q) ^ 2 * μMax :=
      integral_mono (integrable_toL2_sq_mul_gibbsDensity hV v)
        ((integrable_toL2_sq_volume v).mul_const μMax)
        fun q ↦ mul_le_mul_of_nonneg_left (hbounds q).2 (sq_nonneg _)
    rw [integral_mul_const, integral_toL2_sq_eq_norm_sq, mul_comm] at hle
    simpa [gibbsL2NormSq_def] using hle
  -- Step 3: Unweighted periodic Poincaré inequality on `v`
  have hv_zm : v ∈ periodicZeroMeanSubspace d 1 1 :=
    (mem_periodicZeroMeanSubspace_iff v).mpr (isPeriodicZeroMean_periodicFluctProj u)
  have hpoinc := periodicPoincare_zeroMeanSubspace (d := d) (L := 1) ⟨v, hv_zm⟩
  have hstep3 : (2 * Real.pi) ^ 2 * ‖PeriodicSobolev.toL2 v‖ ^ 2 ≤
      ∫ q, ‖periodicGradL2 d 1 u q‖ ^ 2 := by
    have hv_norm : ‖periodicZeroMeanToL2 d 1 ⟨v, hv_zm⟩‖ = ‖PeriodicSobolev.toL2 v‖ := by
      rw [← Submodule.norm_coe, coe_periodicZeroMeanToL2]
    rw [hv_norm, div_one, norm_sq_periodicGradL2_eq_periodicGradEnergy,
      periodicGradEnergy_periodicFluctProj, ← norm_sq_periodicGradL2_eq_periodicGradEnergy,
      ← integral_periodicGradL2_norm_sq] at hpoinc
    exact hpoinc
  -- Step 4: Lower bound on weighted gradient energy by `μMin`
  have hstep4 : μMin * ∫ q, ‖periodicGradL2 d 1 u q‖ ^ 2 ≤
      ∫ q, ‖periodicGradL2 d 1 u q‖ ^ 2 * gibbsDensity V q := by
    have hle : ∫ q, ‖periodicGradL2 d 1 u q‖ ^ 2 * μMin ≤
        ∫ q, ‖periodicGradL2 d 1 u q‖ ^ 2 * gibbsDensity V q :=
      integral_mono ((integrable_periodicGradL2_norm_sq u).mul_const μMin)
        (integrable_periodicGradL2_norm_sq_mul_gibbsDensity hV u)
        fun q ↦ mul_le_mul_of_nonneg_left (hbounds q).1 (sq_nonneg _)
    rw [integral_mul_const, mul_comm] at hle
    exact hle
  -- Combine all four estimates
  have hcomb : (2 * Real.pi) ^ 2 * μMin * gibbsL2NormSq V u ≤
      μMax * ∫ q, ‖periodicGradL2 d 1 u q‖ ^ 2 * gibbsDensity V q := by
    have h1 : (2 * Real.pi) ^ 2 * μMin * gibbsL2NormSq V u ≤
        μMax * ((2 * Real.pi) ^ 2 * μMin * ‖PeriodicSobolev.toL2 v‖ ^ 2) := by
      have h12 := le_trans hstep1 hstep2
      nlinarith [mul_pos h2pi_sq hμMin]
    have h2 : (2 * Real.pi) ^ 2 * μMin * ‖PeriodicSobolev.toL2 v‖ ^ 2 ≤
        μMin * ∫ q, ‖periodicGradL2 d 1 u q‖ ^ 2 := by
      nlinarith [hμMin]
    have h3 : μMax * ((2 * Real.pi) ^ 2 * μMin * ‖PeriodicSobolev.toL2 v‖ ^ 2) ≤
        μMax * ∫ q, ‖periodicGradL2 d 1 u q‖ ^ 2 * gibbsDensity V q :=
      mul_le_mul_of_nonneg_left (le_trans h2 hstep4) hμMax.le
    exact le_trans h1 h3
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos h2pi_sq hμMin)]
  linarith

end WeightedPoincare

/-! ### 5. Concrete Smooth Potential Witness -/

section Witness

/-- Concrete smooth potential witness on $\mathbb{T}^1$: the cosine potential
$V(q) = \mathrm{Re}(\mathrm{mFourier}(1)(q)) = \cos(2\pi q)$ is $C^\infty$-smooth on the unit
torus and has strictly positive Boltzmann–Gibbs partition function. -/
theorem isTorusContDiff_and_gibbsPartitionFunc_pos_cos_witness :
    let V : UnitAddTorus (Fin 1) → ℝ := fun q ↦ (mFourier (fun _ : Fin 1 ↦ (1 : ℤ)) q).re
    IsTorusContDiff (∞ : WithTop ℕ∞) V ∧ 0 < gibbsPartitionFunc V := by
  intro V
  have hcomp : V ∘ torusProj 1 =
      fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (2 * Real.pi * x 0) := by
    funext x
    simp only [V, Function.comp_apply]
    have hproj : torusProj 1 x = fun i : Fin 1 ↦ ((x i : ℝ) : UnitAddCircle) := rfl
    rw [hproj, TauCeti.UnitAddTorus.mFourier_coe_apply]
    simp only [Fin.sum_univ_one, Int.cast_one, one_mul]
    have harg : (2 * ↑Real.pi * Complex.I * ↑(x 0)) =
        ((2 * Real.pi * x 0 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hsmooth : IsTorusContDiff (∞ : WithTop ℕ∞) V := by
    rw [isTorusContDiff_iff, hcomp]
    have hproj0 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
    have hlin : ContDiff ℝ (∞ : WithTop ℕ∞)
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ 2 * Real.pi * x 0) :=
      contDiff_const.mul hproj0
    exact (Real.contDiff_cos.of_le le_top).comp hlin
  exact ⟨hsmooth, gibbsPartitionFunc_pos hsmooth.continuous⟩

end Witness

end UnitAddTorus
