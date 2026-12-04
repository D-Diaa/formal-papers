module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# Abelian Covariant Derivative Calculus, Curvature Commutators, and Distributional Diamagnetism

Develops the differential and distributional calculus of abelian $U(1)$ connections
$A \colon \mathbb{R}^d \to \mathbb{R}^d$ acting on complex scalar fields
$\Phi \colon \mathbb{R}^d \to \mathbb{C}$ via the covariant directional derivatives
$\mathbf{D}_a \Phi = \partial_a \Phi - i A_a \Phi$:

1. **Covariant derivatives and magnetic curvature**: coordinate covariant derivatives
   `MagneticSchrodinger.covariantCoordDeriv`, exact curvature two-form components
   `MagneticSchrodinger.magneticCurvature` ($F_{ab} = \partial_a A_b - \partial_b A_a$), and exact
   $U(1)$ gauge covariance under $(A, \Phi) \mapsto (A + \nabla \chi, e^{i \chi} \Phi)$.
2. **Curvature, Bianchi, and covariant Laplacian commutator identities**: proves
   $[\mathbf{D}_a, \mathbf{D}_b]\Phi = -i F_{ab} \Phi$, the Bianchi identity
   $\partial_a F_{bc} = \partial_b F_{ac} - \partial_c F_{ab}$, and the covariant Laplacian
   commutator identity
   $[\mathbf{D}_a, \sum_{j \in S} \mathbf{D}_j \mathbf{D}_j]\Phi =
     \sum_{j \in S} (-2i F_{aj} \mathbf{D}_j \Phi - i (\partial_j F_{aj}) \Phi)$
   over any index finset $S \subseteq \mathrm{Fin}\,d$ (covering both full Euclidean Laplacians
   and spatial Laplacians on spacetime $\mathbb{R} \times \mathbb{R}^n$).
3. **Covariant Hermitian product rule and modulus-squared derivatives**: proves
   $\partial_a (\overline{\Phi} \Psi) = \overline{\mathbf{D}_a \Phi} \Psi +
   \overline{\Phi} \mathbf{D}_a \Psi$ and the first and second derivatives of
   $\lVert \Phi \rVert^2$.
4. **Pointwise, regularized, and distributional diamagnetic inequalities**: proves
   $\lvert \partial_a \lVert \Phi \rVert \rvert \le \lVert \mathbf{D}_a \Phi \rVert$ away from
   zeros, the global smooth bound for $\sqrt{\lVert \Phi \rVert^2 + \varepsilon^2}$, and the
   distributional pairing inequality against non-negative test functions
   $\eta \in \mathcal{D}(\mathbb{R}^d; \mathbb{R})$.

## Main declarations

* `MagneticSchrodinger.covariantCoordDeriv`, `MagneticSchrodinger.covariantCoordDeriv_def`,
  `MagneticSchrodinger.covariantCoordDeriv_gaugeTransform`.
* `MagneticSchrodinger.magneticCurvature`, `MagneticSchrodinger.magneticCurvature_def`,
  `MagneticSchrodinger.magneticCurvature_gaugeTransform`,
  `MagneticSchrodinger.covariant_commutator_eq`,
  `MagneticSchrodinger.magneticCurvature_bianchi`.
* `MagneticSchrodinger.covariantLaplacianOn`, `MagneticSchrodinger.covariant_sq_commutator`,
  `MagneticSchrodinger.covariant_laplacian_commutator`.
* `MagneticSchrodinger.covariant_mul_conj_deriv`,
  `MagneticSchrodinger.covariant_norm_sq_deriv`,
  `MagneticSchrodinger.covariant_norm_sq_second_deriv`.
* `MagneticSchrodinger.abs_lineDeriv_norm_le_covariantCoordDeriv`,
  `MagneticSchrodinger.abs_lineDeriv_sqrt_norm_sq_add_le`,
  `MagneticSchrodinger.diamagnetic_testFunction_le`,
  `MagneticSchrodinger.exists_noncommuting_covariantCoordDeriv_plane`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Gradient InnerProductSpace Topology

namespace MagneticSchrodinger

section Definitions

variable {d : ℕ}

/-- Coordinate basis vector $e_a \in \mathbb{R}^d$ on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def coordBasisVec (a : Fin d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single a 1

/-- Definitional equality for `MagneticSchrodinger.coordBasisVec`. -/
theorem coordBasisVec_def (a : Fin d) :
    coordBasisVec a = EuclideanSpace.single a (1 : ℝ) := rfl

@[simp]
theorem norm_coordBasisVec (a : Fin d) : ‖coordBasisVec a‖ = 1 := by
  simp [coordBasisVec]

/-- Abelian $U(1)$ coordinate covariant derivative
$(\mathbf{D}_a \Phi)(x) = \partial_a \Phi(x) - i A_a(x) \Phi(x)$ on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def covariantCoordDeriv
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a : Fin d) (Φ : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  lineDeriv ℝ Φ x (coordBasisVec a) - Complex.I * (A x a : ℂ) * Φ x

/-- Definitional equality for `MagneticSchrodinger.covariantCoordDeriv`. -/
theorem covariantCoordDeriv_def
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a : Fin d) (Φ : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    covariantCoordDeriv A a Φ x =
      lineDeriv ℝ Φ x (coordBasisVec a) - Complex.I * (A x a : ℂ) * Φ x := rfl

@[simp]
theorem covariantCoordDeriv_zero_field
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    covariantCoordDeriv A a 0 x = 0 := by
  simp [covariantCoordDeriv]

@[simp]
theorem covariantCoordDeriv_zero_pot
    (a : Fin d) (Φ : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    covariantCoordDeriv 0 a Φ x = lineDeriv ℝ Φ x (coordBasisVec a) := by
  simp [covariantCoordDeriv]

/-- Magnetic curvature $2$-form component
$F_{ab}(x) = \partial_a A_b(x) - \partial_b A_a(x)$ on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def magneticCurvature
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a b : Fin d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  lineDeriv ℝ (fun y ↦ A y b) x (coordBasisVec a) -
    lineDeriv ℝ (fun y ↦ A y a) x (coordBasisVec b)

/-- Definitional equality for `MagneticSchrodinger.magneticCurvature`. -/
theorem magneticCurvature_def
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a b : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    magneticCurvature A a b x =
      lineDeriv ℝ (fun y ↦ A y b) x (coordBasisVec a) -
        lineDeriv ℝ (fun y ↦ A y a) x (coordBasisVec b) := rfl

@[simp]
theorem magneticCurvature_self
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    magneticCurvature A a a x = 0 := by
  simp [magneticCurvature]

/-- Antisymmetry $F_{ba} = -F_{ab}$ of the magnetic curvature. -/
theorem magneticCurvature_swap
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a b : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    magneticCurvature A b a x = -magneticCurvature A a b x := by
  simp [magneticCurvature]

@[simp]
theorem magneticCurvature_zero (a b : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    magneticCurvature (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) a b x = 0 := by
  simp [magneticCurvature]

/-- Partial covariant Laplacian $\sum_{j \in S} \mathbf{D}_j \mathbf{D}_j \Phi(x)$ summed over an
arbitrary index finset $S \subseteq \mathrm{Fin}\,d$. -/
@[expose] def covariantLaplacianOn
    (S : Finset (Fin d))
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Φ : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ j ∈ S, covariantCoordDeriv A j (covariantCoordDeriv A j Φ) x

/-- Definitional equality for `MagneticSchrodinger.covariantLaplacianOn`. -/
theorem covariantLaplacianOn_def
    (S : Finset (Fin d))
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Φ : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    covariantLaplacianOn S A Φ x =
      ∑ j ∈ S, covariantCoordDeriv A j (covariantCoordDeriv A j Φ) x := rfl

end Definitions

section DifferentialAlgebra

variable {d : ℕ}

private lemma lineDeriv_eq_fderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin d) → F} {x v : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) :
    lineDeriv ℝ f x v = fderiv ℝ f x v :=
  hf.hasFDerivAt.hasLineDerivAt v |>.lineDeriv

private lemma lineDeriv_add_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : EuclideanSpace ℝ (Fin d) → F} {x v : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    lineDeriv ℝ (fun y ↦ f y + g y) x v =
      lineDeriv ℝ f x v + lineDeriv ℝ g x v := by
  have h := (hf.hasFDerivAt.add hg.hasFDerivAt).hasLineDerivAt v
  exact h.lineDeriv.trans (by
    rw [add_apply, ← lineDeriv_eq_fderiv_apply hf, ← lineDeriv_eq_fderiv_apply hg])

private lemma lineDeriv_sub_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : EuclideanSpace ℝ (Fin d) → F} {x v : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    lineDeriv ℝ (fun y ↦ f y - g y) x v =
      lineDeriv ℝ f x v - lineDeriv ℝ g x v := by
  have h := (hf.hasFDerivAt.sub hg.hasFDerivAt).hasLineDerivAt v
  exact h.lineDeriv.trans (by
    rw [sub_apply, ← lineDeriv_eq_fderiv_apply hf, ← lineDeriv_eq_fderiv_apply hg])

private lemma lineDeriv_const_mul_apply (c : ℂ)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} {x v : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) :
    lineDeriv ℝ (fun y ↦ c * f y) x v = c * lineDeriv ℝ f x v := by
  have h := (hf.hasFDerivAt.const_mul c).hasLineDerivAt v
  exact h.lineDeriv.trans (by
    rw [smul_apply, smul_eq_mul, ← lineDeriv_eq_fderiv_apply hf])

private lemma lineDeriv_mul_apply
    {f g : EuclideanSpace ℝ (Fin d) → ℂ} {x v : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    lineDeriv ℝ (fun y ↦ f y * g y) x v =
      lineDeriv ℝ f x v * g x + f x * lineDeriv ℝ g x v := by
  have h := (hf.hasFDerivAt.mul hg.hasFDerivAt).hasLineDerivAt v
  exact h.lineDeriv.trans (by
    rw [add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, ← lineDeriv_eq_fderiv_apply hf, ← lineDeriv_eq_fderiv_apply hg]
    ring)

private lemma lineDeriv_clm_comp {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {f : EuclideanSpace ℝ (Fin d) → F} {x v : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) :
    lineDeriv ℝ (fun y ↦ L (f y)) x v = L (lineDeriv ℝ f x v) := by
  have h := (L.hasFDerivAt.comp x hf.hasFDerivAt).hasLineDerivAt v
  exact h.lineDeriv.trans (by
    rw [ContinuousLinearMap.comp_apply, ← lineDeriv_eq_fderiv_apply hf])

private lemma lineDeriv_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiff ℝ 2 f) (a b : Fin d) :
    lineDeriv ℝ (fun y ↦ lineDeriv ℝ f y (coordBasisVec b)) x (coordBasisVec a) =
      lineDeriv ℝ (fun y ↦ lineDeriv ℝ f y (coordBasisVec a)) x (coordBasisVec b) := by
  have hdf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have h1 : (fun y ↦ lineDeriv ℝ f y (coordBasisVec b)) =
      fun y ↦ fderiv ℝ f y (coordBasisVec b) :=
    funext fun y ↦ lineDeriv_eq_fderiv_apply (hf.differentiable (by norm_num) y)
  have h2 : (fun y ↦ lineDeriv ℝ f y (coordBasisVec a)) =
      fun y ↦ fderiv ℝ f y (coordBasisVec a) :=
    funext fun y ↦ lineDeriv_eq_fderiv_apply (hf.differentiable (by norm_num) y)
  have hca : lineDeriv ℝ (fun y ↦ fderiv ℝ f y (coordBasisVec b)) x (coordBasisVec a) =
      fderiv ℝ (fderiv ℝ f) x (coordBasisVec a) (coordBasisVec b) := by
    have h := ((hdf x).hasFDerivAt.clm_apply
      (hasFDerivAt_const (coordBasisVec b) x)).hasLineDerivAt (coordBasisVec a)
    simpa using h.lineDeriv
  have hcb : lineDeriv ℝ (fun y ↦ fderiv ℝ f y (coordBasisVec a)) x (coordBasisVec b) =
      fderiv ℝ (fderiv ℝ f) x (coordBasisVec b) (coordBasisVec a) := by
    have h := ((hdf x).hasFDerivAt.clm_apply
      (hasFDerivAt_const (coordBasisVec a) x)).hasLineDerivAt (coordBasisVec b)
    simpa using h.lineDeriv
  rw [h1, h2, hca, hcb]
  exact hf.contDiffAt.isSymmSndFDerivAt (by norm_num) (coordBasisVec a) (coordBasisVec b)

private lemma coord_apply_diff {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hA : DifferentiableAt ℝ A x) (b : Fin d) :
    DifferentiableAt ℝ (fun y ↦ A y b) x :=
  (EuclideanSpace.proj b : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).differentiableAt.comp x hA

private lemma coord_apply_contDiff {n : WithTop ℕ∞}
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hA : ContDiff ℝ n A) (b : Fin d) :
    ContDiff ℝ n (fun y ↦ A y b) :=
  (EuclideanSpace.proj b : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp hA

/-- Additivity of `covariantCoordDeriv` in the complex scalar field. -/
theorem covariantCoordDeriv_add
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (a : Fin d)
    {Φ Ψ : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hΦ : DifferentiableAt ℝ Φ x) (hΨ : DifferentiableAt ℝ Ψ x) :
    covariantCoordDeriv A a (Φ + Ψ) x =
      covariantCoordDeriv A a Φ x + covariantCoordDeriv A a Ψ x := by
  have hld : lineDeriv ℝ (Φ + Ψ) x (coordBasisVec a) =
      lineDeriv ℝ Φ x (coordBasisVec a) + lineDeriv ℝ Ψ x (coordBasisVec a) :=
    lineDeriv_add_apply hΦ hΨ
  simp only [covariantCoordDeriv, Pi.add_apply, hld]
  ring

/-- Complex-scalar linearity of `covariantCoordDeriv`. -/
theorem covariantCoordDeriv_const_mul
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (a : Fin d) (c : ℂ)
    {Φ : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hΦ : DifferentiableAt ℝ Φ x) :
    covariantCoordDeriv A a (fun y ↦ c * Φ y) x = c * covariantCoordDeriv A a Φ x := by
  rw [covariantCoordDeriv_def, lineDeriv_const_mul_apply c hΦ, covariantCoordDeriv_def]
  ring

/-- Leibniz rule for `covariantCoordDeriv` under multiplication by a scalar function
$f \colon \mathbb{R}^d \to \mathbb{C}$:
$\mathbf{D}_a(f \Phi) = (\partial_a f)\Phi + f (\mathbf{D}_a \Phi)$. -/
theorem covariantCoordDeriv_mul_left
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (a : Fin d)
    {f Φ : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hΦ : DifferentiableAt ℝ Φ x) :
    covariantCoordDeriv A a (fun y ↦ f y * Φ y) x =
      lineDeriv ℝ f x (coordBasisVec a) * Φ x + f x * covariantCoordDeriv A a Φ x := by
  rw [covariantCoordDeriv_def, lineDeriv_mul_apply hf hΦ, covariantCoordDeriv_def]
  ring

/-- Regularity preservation: if $A \in C^k$ and $\Phi \in C^{k+1}$, then
$\mathbf{D}_a \Phi \in C^k$. -/
theorem contDiff_covariantCoordDeriv {k : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Φ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hA : ContDiff ℝ k A) (hΦ : ContDiff ℝ (k + 1) Φ) (a : Fin d) :
    ContDiff ℝ k (covariantCoordDeriv A a Φ) := by
  have hld : covariantCoordDeriv A a Φ = fun x ↦
      fderiv ℝ Φ x (coordBasisVec a) - Complex.I * ((A x a : ℝ) : ℂ) * Φ x := by
    ext x
    rw [covariantCoordDeriv_def,
      lineDeriv_eq_fderiv_apply (hΦ.differentiable (by positivity) x)]
  rw [hld]
  have hf : ContDiff ℝ k (fun x ↦ fderiv ℝ Φ x (coordBasisVec a)) :=
    (hΦ.fderiv_right (m := k) (by norm_cast)).clm_apply contDiff_const
  have hAc : ContDiff ℝ k (fun x ↦ ((A x a : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (coord_apply_contDiff hA a)
  exact hf.sub ((contDiff_const.mul hAc).mul (hΦ.of_le (by norm_cast; omega)))

/-- **Gauge covariance of `covariantCoordDeriv`**: under
$(A, \Phi) \mapsto (A + \nabla \chi, e^{i \chi} \Phi)$,
$\mathbf{D}_a^{(A + \nabla \chi)}(e^{i \chi} \Phi) = e^{i \chi} \mathbf{D}_a^{(A)} \Phi$. -/
theorem covariantCoordDeriv_gaugeTransform
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (a : Fin d)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} {Φ : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hχ : DifferentiableAt ℝ χ x) (hΦ : DifferentiableAt ℝ Φ x) :
    covariantCoordDeriv (fun y ↦ A y + ∇ χ y) a
        (fun y ↦ Complex.exp (Complex.I * (χ y : ℂ)) * Φ y) x =
      Complex.exp (Complex.I * (χ x : ℂ)) * covariantCoordDeriv A a Φ x := by
  have hχc : HasFDerivAt (fun y ↦ Complex.I * (χ y : ℂ))
      ((Complex.I : ℂ) • (Complex.ofRealCLM.comp (fderiv ℝ χ x))) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x hχ.hasFDerivAt).const_mul Complex.I
  have hexp_fd : HasFDerivAt (fun y ↦ Complex.exp (Complex.I * (χ y : ℂ)))
      (Complex.exp (Complex.I * (χ x : ℂ)) •
        ((Complex.I : ℂ) • (Complex.ofRealCLM.comp (fderiv ℝ χ x)))) x :=
    hχc.cexp
  have hexp_ld : lineDeriv ℝ (fun y ↦ Complex.exp (Complex.I * (χ y : ℂ))) x (coordBasisVec a) =
      Complex.exp (Complex.I * (χ x : ℂ)) * (Complex.I * (fderiv ℝ χ x (coordBasisVec a) : ℂ)) := by
    exact (hexp_fd.hasLineDerivAt (coordBasisVec a)).lineDeriv.trans (by
      simp [smul_eq_mul])
  have hgrad : (∇ χ x) a = fderiv ℝ χ x (coordBasisVec a) := by
    have h1 : ⟪∇ χ x, coordBasisVec a⟫_ℝ = fderiv ℝ χ x (coordBasisVec a) := by
      rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
    have h2 : ⟪∇ χ x, coordBasisVec a⟫_ℝ = (∇ χ x) a := by
      rw [coordBasisVec_def, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
    exact h2.symm.trans h1
  rw [covariantCoordDeriv_mul_left _ a hexp_fd.differentiableAt hΦ, hexp_ld]
  simp only [covariantCoordDeriv, PiLp.add_apply, hgrad, Complex.ofReal_add]
  ring

/-- **Gauge invariance of `magneticCurvature`**: for $\chi \in C^2(\mathbb{R}^d; \mathbb{R})$,
$F_{ab}(A + \nabla \chi) = F_{ab}(A)$. -/
theorem magneticCurvature_gaugeTransform
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {χ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Differentiable ℝ A) (hχ : ContDiff ℝ 2 χ)
    (a b : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    magneticCurvature (fun y ↦ A y + ∇ χ y) a b x = magneticCurvature A a b x := by
  have hgrad_coord (c : Fin d) :
      (fun y ↦ (∇ χ y) c) = fun y ↦ lineDeriv ℝ χ y (coordBasisVec c) := by
    ext y
    have h1 : ⟪∇ χ y, coordBasisVec c⟫_ℝ = fderiv ℝ χ y (coordBasisVec c) := by
      rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
    have h2 : ⟪∇ χ y, coordBasisVec c⟫_ℝ = (∇ χ y) c := by
      rw [coordBasisVec_def, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
    rw [lineDeriv_eq_fderiv_apply (hχ.differentiable (by norm_num) y)]
    exact h2.symm.trans h1
  have hgrad_diff (c : Fin d) : DifferentiableAt ℝ (fun y ↦ (∇ χ y) c) x := by
    rw [hgrad_coord c]
    have hfn : (fun y ↦ lineDeriv ℝ χ y (coordBasisVec c)) =
        fun y ↦ fderiv ℝ χ y (coordBasisVec c) :=
      funext fun y ↦ lineDeriv_eq_fderiv_apply (hχ.differentiable (by norm_num) y)
    rw [hfn]
    exact ((hχ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).clm_apply
      (differentiableAt_const _)
  have hadd (c e : Fin d) :
      lineDeriv ℝ (fun y ↦ A y c + (∇ χ y) c) x (coordBasisVec e) =
        lineDeriv ℝ (fun y ↦ A y c) x (coordBasisVec e) +
          lineDeriv ℝ (fun y ↦ lineDeriv ℝ χ y (coordBasisVec c)) x (coordBasisVec e) := by
    rw [lineDeriv_add_apply (coord_apply_diff (hA x) c) (hgrad_diff c), hgrad_coord c]
  simp only [magneticCurvature, PiLp.add_apply, hadd, lineDeriv_comm hχ a b]
  ring

/-- **Curvature commutator identity**: for $A \in C^1$ and $\Phi \in C^2$,
$(\mathbf{D}_a \mathbf{D}_b - \mathbf{D}_b \mathbf{D}_a)\Phi(x) = -i F_{ab}(x) \Phi(x)$. -/
theorem covariant_commutator_eq
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Φ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hA : ContDiff ℝ 1 A) (hΦ : ContDiff ℝ 2 Φ)
    (a b : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    covariantCoordDeriv A a (covariantCoordDeriv A b Φ) x -
        covariantCoordDeriv A b (covariantCoordDeriv A a Φ) x =
      -Complex.I * (magneticCurvature A a b x : ℂ) * Φ x := by
  have hΦ1 : Differentiable ℝ Φ := hΦ.differentiable (by norm_num)
  have hA0 : Differentiable ℝ A := hA.differentiable one_ne_zero
  have hld_diff (c : Fin d) : DifferentiableAt ℝ (fun y ↦ lineDeriv ℝ Φ y (coordBasisVec c)) x := by
    have hfn : (fun y ↦ lineDeriv ℝ Φ y (coordBasisVec c)) =
        fun y ↦ fderiv ℝ Φ y (coordBasisVec c) :=
      funext fun y ↦ lineDeriv_eq_fderiv_apply (hΦ1 y)
    rw [hfn]
    exact ((hΦ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).clm_apply
      (differentiableAt_const _)
  have hAc_diff (c : Fin d) : DifferentiableAt ℝ (fun y ↦ Complex.ofReal (A y c)) x :=
    Complex.ofRealCLM.differentiableAt.comp x (coord_apply_diff (hA0 x) c)
  have hmul_diff (c : Fin d) :
      DifferentiableAt ℝ (fun y ↦ Complex.I * (A y c : ℂ) * Φ y) x :=
    ((differentiableAt_const _).mul (hAc_diff c)).mul (hΦ1 x)
  have hmul_ld (c e : Fin d) :
      lineDeriv ℝ (fun y ↦ Complex.I * (A y c : ℂ) * Φ y) x (coordBasisVec e) =
        Complex.I * Complex.ofReal (lineDeriv ℝ (fun y ↦ A y c) x (coordBasisVec e)) * Φ x +
          Complex.I * (A x c : ℂ) * lineDeriv ℝ Φ x (coordBasisVec e) := by
    have hIAc : DifferentiableAt ℝ (fun y ↦ Complex.I * (A y c : ℂ)) x :=
      (differentiableAt_const _).mul (hAc_diff c)
    have h1 := lineDeriv_mul_apply (v := coordBasisVec e) hIAc (hΦ1 x)
    have h2 := lineDeriv_const_mul_apply (v := coordBasisVec e) Complex.I (hAc_diff c)
    have h3 : lineDeriv ℝ (fun y ↦ (A y c : ℂ)) x (coordBasisVec e) =
        Complex.ofReal (lineDeriv ℝ (fun y ↦ A y c) x (coordBasisVec e)) :=
      lineDeriv_clm_comp Complex.ofRealCLM (coord_apply_diff (hA0 x) c)
    rw [h1, h2, h3]
  have hexp (c e : Fin d) :
      covariantCoordDeriv A e (covariantCoordDeriv A c Φ) x =
        lineDeriv ℝ (fun y ↦ lineDeriv ℝ Φ y (coordBasisVec c)) x (coordBasisVec e) -
          (Complex.I * Complex.ofReal (lineDeriv ℝ (fun y ↦ A y c) x (coordBasisVec e)) * Φ x +
            Complex.I * (A x c : ℂ) * lineDeriv ℝ Φ x (coordBasisVec e)) -
          Complex.I * (A x e : ℂ) *
            (lineDeriv ℝ Φ x (coordBasisVec c) - Complex.I * (A x c : ℂ) * Φ x) := by
    have hsub : lineDeriv ℝ (covariantCoordDeriv A c Φ) x (coordBasisVec e) =
        lineDeriv ℝ (fun y ↦ lineDeriv ℝ Φ y (coordBasisVec c)) x (coordBasisVec e) -
          lineDeriv ℝ (fun y ↦ Complex.I * (A y c : ℂ) * Φ y) x (coordBasisVec e) :=
      lineDeriv_sub_apply (hld_diff c) (hmul_diff c)
    rw [covariantCoordDeriv_def, hsub, hmul_ld c e, covariantCoordDeriv_def]
  rw [hexp b a, hexp a b, lineDeriv_comm hΦ a b, magneticCurvature_def]
  push_cast
  ring

/-- **Bianchi identity**: for $A \in C^2$,
$\partial_a F_{bc} = \partial_b F_{ac} - \partial_c F_{ab}$. -/
theorem magneticCurvature_bianchi
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hA : ContDiff ℝ 2 A) (a b c : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    lineDeriv ℝ (magneticCurvature A b c) x (coordBasisVec a) =
      lineDeriv ℝ (magneticCurvature A a c) x (coordBasisVec b) -
        lineDeriv ℝ (magneticCurvature A a b) x (coordBasisVec c) := by
  have hpart (p q r : Fin d) :
      lineDeriv ℝ (magneticCurvature A q r) x (coordBasisVec p) =
        lineDeriv ℝ (fun y ↦ lineDeriv ℝ (fun z ↦ A z r) y (coordBasisVec q)) x (coordBasisVec p) -
          lineDeriv ℝ (fun y ↦ lineDeriv ℝ (fun z ↦ A z q) y (coordBasisVec r)) x
            (coordBasisVec p) := by
    have hd (u v : Fin d) :
        DifferentiableAt ℝ (fun y ↦ lineDeriv ℝ (fun z ↦ A z u) y (coordBasisVec v)) x := by
      have hAu := coord_apply_contDiff hA u
      have hfn : (fun y ↦ lineDeriv ℝ (fun z ↦ A z u) y (coordBasisVec v)) =
          fun y ↦ fderiv ℝ (fun z ↦ A z u) y (coordBasisVec v) :=
        funext fun y ↦ lineDeriv_eq_fderiv_apply (hAu.differentiable (by norm_num) y)
      rw [hfn]
      exact ((hAu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).clm_apply
        (differentiableAt_const _)
    exact lineDeriv_sub_apply (hd r q) (hd q r)
  rw [hpart a b c, hpart b a c, hpart c a b,
    lineDeriv_comm (coord_apply_contDiff hA c) a b,
    lineDeriv_comm (coord_apply_contDiff hA b) a c,
    lineDeriv_comm (coord_apply_contDiff hA a) b c]
  ring

/-- Single-index covariant second-derivative commutator: for $A \in C^2$ and $\Phi \in C^3$,
$[\mathbf{D}_a, \mathbf{D}_j \mathbf{D}_j]\Phi =
  -2i F_{aj} \mathbf{D}_j \Phi - i (\partial_j F_{aj}) \Phi$. -/
theorem covariant_sq_commutator
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Φ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hA : ContDiff ℝ 2 A) (hΦ : ContDiff ℝ 3 Φ)
    (a j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    covariantCoordDeriv A a (covariantCoordDeriv A j (covariantCoordDeriv A j Φ)) x -
        covariantCoordDeriv A j (covariantCoordDeriv A j (covariantCoordDeriv A a Φ)) x =
      -2 * Complex.I * (magneticCurvature A a j x : ℂ) * covariantCoordDeriv A j Φ x -
        Complex.I * Complex.ofReal (lineDeriv ℝ (magneticCurvature A a j) x (coordBasisVec j)) *
          Φ x := by
  have hA1 : ContDiff ℝ 1 A := hA.of_le (by norm_num)
  have hDj : ContDiff ℝ 2 (covariantCoordDeriv A j Φ) :=
    contDiff_covariantCoordDeriv hA (hΦ.of_le (by norm_num)) j
  have hc1 := covariant_commutator_eq hA1 hDj a j x
  have hc2_fn : covariantCoordDeriv A a (covariantCoordDeriv A j Φ) =
      covariantCoordDeriv A j (covariantCoordDeriv A a Φ) +
        fun y ↦ (-Complex.I * (magneticCurvature A a j y : ℂ)) * Φ y := by
    ext y
    simp only [Pi.add_apply]
    have h := covariant_commutator_eq hA1 (hΦ.of_le (by norm_num)) a j y
    linear_combination h
  have hF_diff : DifferentiableAt ℝ (magneticCurvature A a j) x := by
    have hd (u v : Fin d) :
        DifferentiableAt ℝ (fun y ↦ lineDeriv ℝ (fun z ↦ A z u) y (coordBasisVec v)) x := by
      have hAu := coord_apply_contDiff hA u
      have hfn : (fun y ↦ lineDeriv ℝ (fun z ↦ A z u) y (coordBasisVec v)) =
          fun y ↦ fderiv ℝ (fun z ↦ A z u) y (coordBasisVec v) :=
        funext fun y ↦ lineDeriv_eq_fderiv_apply (hAu.differentiable (by norm_num) y)
      rw [hfn]
      exact ((hAu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).clm_apply
        (differentiableAt_const _)
    exact (hd j a).sub (hd a j)
  have hFc_diff : DifferentiableAt ℝ (fun y ↦ (magneticCurvature A a j y : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x hF_diff
  have hf_diff : DifferentiableAt ℝ (fun y ↦ -Complex.I * (magneticCurvature A a j y : ℂ)) x :=
    (differentiableAt_const _).mul hFc_diff
  have hf_ld : lineDeriv ℝ (fun y ↦ -Complex.I * (magneticCurvature A a j y : ℂ)) x
      (coordBasisVec j) =
      -Complex.I * Complex.ofReal (lineDeriv ℝ (magneticCurvature A a j) x (coordBasisVec j)) := by
    rw [lineDeriv_const_mul_apply (-Complex.I) hFc_diff]
    have hof : lineDeriv ℝ (fun y ↦ (magneticCurvature A a j y : ℂ)) x (coordBasisVec j) =
        Complex.ofReal (lineDeriv ℝ (magneticCurvature A a j) x (coordBasisVec j)) :=
      lineDeriv_clm_comp Complex.ofRealCLM hF_diff
    rw [hof]
  have hDa_cd : ContDiff ℝ 2 (covariantCoordDeriv A a Φ) :=
    contDiff_covariantCoordDeriv hA (hΦ.of_le (by norm_num)) a
  have hDja_diff : DifferentiableAt ℝ (covariantCoordDeriv A j (covariantCoordDeriv A a Φ)) x :=
    (contDiff_covariantCoordDeriv hA1 hDa_cd j).differentiable one_ne_zero x
  have hΦ_diff : DifferentiableAt ℝ Φ x := hΦ.differentiable (by norm_num) x
  have hstep2 : covariantCoordDeriv A j (covariantCoordDeriv A a (covariantCoordDeriv A j Φ)) x =
      covariantCoordDeriv A j (covariantCoordDeriv A j (covariantCoordDeriv A a Φ)) x +
        (-Complex.I *
            Complex.ofReal (lineDeriv ℝ (magneticCurvature A a j) x (coordBasisVec j)) * Φ x +
          (-Complex.I * (magneticCurvature A a j x : ℂ)) * covariantCoordDeriv A j Φ x) := by
    rw [hc2_fn, covariantCoordDeriv_add A j hDja_diff (hf_diff.fun_mul hΦ_diff),
      covariantCoordDeriv_mul_left A j hf_diff hΦ_diff, hf_ld]
  linear_combination hc1 + hstep2

/-- **Covariant Laplacian commutator identity**: for $A \in C^2$, $\Phi \in C^3$, and any index
finset $S \subseteq \mathrm{Fin}\,d$,
$[\mathbf{D}_a, \sum_{j \in S} \mathbf{D}_j \mathbf{D}_j]\Phi =
  \sum_{j \in S} \bigl(-2i F_{aj} \mathbf{D}_j \Phi - i (\partial_j F_{aj}) \Phi\bigr)$. -/
theorem covariant_laplacian_commutator
    (S : Finset (Fin d))
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Φ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hA : ContDiff ℝ 2 A) (hΦ : ContDiff ℝ 3 Φ)
    (a : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    covariantCoordDeriv A a (covariantLaplacianOn S A Φ) x -
        covariantLaplacianOn S A (covariantCoordDeriv A a Φ) x =
      ∑ j ∈ S,
        (-2 * Complex.I * (magneticCurvature A a j x : ℂ) * covariantCoordDeriv A j Φ x -
          Complex.I * Complex.ofReal (lineDeriv ℝ (magneticCurvature A a j) x (coordBasisVec j)) *
            Φ x) := by
  have hterm_diff (j : Fin d) :
      DifferentiableAt ℝ (covariantCoordDeriv A j (covariantCoordDeriv A j Φ)) x := by
    have hDj : ContDiff ℝ 2 (covariantCoordDeriv A j Φ) :=
      contDiff_covariantCoordDeriv hA (hΦ.of_le (by norm_num)) j
    have hDjj : ContDiff ℝ 1 (covariantCoordDeriv A j (covariantCoordDeriv A j Φ)) :=
      contDiff_covariantCoordDeriv (hA.of_le (by norm_num)) hDj j
    exact hDjj.differentiable one_ne_zero x
  have hsum_da :
      covariantCoordDeriv A a (covariantLaplacianOn S A Φ) x =
        ∑ j ∈ S, covariantCoordDeriv A a
          (covariantCoordDeriv A j (covariantCoordDeriv A j Φ)) x := by
    classical
    revert S
    intro S
    induction S using Finset.induction with
    | empty =>
      have h0 : covariantLaplacianOn ∅ A Φ = 0 := by ext y; simp [covariantLaplacianOn]
      rw [h0, covariantCoordDeriv_zero_field, Finset.sum_empty]
    | @insert k s hks ih =>
      have hsplit : covariantLaplacianOn (insert k s) A Φ =
          covariantCoordDeriv A k (covariantCoordDeriv A k Φ) + covariantLaplacianOn s A Φ := by
        ext y; simp [covariantLaplacianOn, Finset.sum_insert hks]
      have hs_diff : DifferentiableAt ℝ (covariantLaplacianOn s A Φ) x := by
        unfold covariantLaplacianOn
        exact DifferentiableAt.fun_sum fun j _ ↦ hterm_diff j
      rw [hsplit, covariantCoordDeriv_add A a (hterm_diff k) hs_diff,
        Finset.sum_insert hks, ih]
  rw [hsum_da, covariantLaplacianOn_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ covariant_sq_commutator hA hΦ a j x

/-- **Covariant Hermitian product rule**: for scalar fields $\Phi, \Psi$ differentiable at $x$,
$\partial_a (\overline{\Phi} \Psi)(x) =
  \overline{\mathbf{D}_a \Phi(x)} \Psi(x) + \overline{\Phi(x)} \mathbf{D}_a \Psi(x)$. -/
theorem covariant_mul_conj_deriv
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (a : Fin d)
    {Φ Ψ : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hΦ : DifferentiableAt ℝ Φ x) (hΨ : DifferentiableAt ℝ Ψ x) :
    lineDeriv ℝ (fun y ↦ starRingEnd ℂ (Φ y) * Ψ y) x (coordBasisVec a) =
      starRingEnd ℂ (covariantCoordDeriv A a Φ x) * Ψ x +
        starRingEnd ℂ (Φ x) * covariantCoordDeriv A a Ψ x := by
  have hconj_diff : DifferentiableAt ℝ (fun y ↦ starRingEnd ℂ (Φ y)) x :=
    Complex.conjCLE.differentiableAt.comp x hΦ
  have hconj_ld : lineDeriv ℝ (fun y ↦ starRingEnd ℂ (Φ y)) x (coordBasisVec a) =
      starRingEnd ℂ (lineDeriv ℝ Φ x (coordBasisVec a)) :=
    lineDeriv_clm_comp Complex.conjCLE.toContinuousLinearMap hΦ
  rw [lineDeriv_mul_apply hconj_diff hΨ, hconj_ld, covariantCoordDeriv_def,
    covariantCoordDeriv_def, map_sub, map_mul, map_mul, conj_I, conj_ofReal]
  ring

/-- **First derivative of squared modulus**:
$\partial_a (\lVert \Phi \rVert^2)(x) =
  2 \mathrm{Re}(\overline{\Phi(x)} \mathbf{D}_a \Phi(x))$. -/
theorem covariant_norm_sq_deriv
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (a : Fin d)
    {Φ : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hΦ : DifferentiableAt ℝ Φ x) :
    lineDeriv ℝ (fun y ↦ ‖Φ y‖ ^ 2) x (coordBasisVec a) =
      2 * (starRingEnd ℂ (Φ x) * covariantCoordDeriv A a Φ x).re := by
  have heq : (fun y ↦ ‖Φ y‖ ^ 2) = fun y ↦ Complex.reCLM (starRingEnd ℂ (Φ y) * Φ y) := by
    ext y
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rfl
  have hprod_diff : DifferentiableAt ℝ (fun y ↦ starRingEnd ℂ (Φ y) * Φ y) x :=
    (Complex.conjCLE.differentiableAt.comp x hΦ).mul hΦ
  rw [heq, lineDeriv_clm_comp Complex.reCLM hprod_diff,
    covariant_mul_conj_deriv A a hΦ hΦ]
  have hconj_eq : starRingEnd ℂ (covariantCoordDeriv A a Φ x) * Φ x =
      starRingEnd ℂ (starRingEnd ℂ (Φ x) * covariantCoordDeriv A a Φ x) := by
    simp [mul_comm]
  simp only [Complex.reCLM_apply]
  rw [hconj_eq, Complex.add_re, Complex.conj_re]
  ring

/-- **Second derivative of squared modulus**: for $A \in C^1$ and $\Phi \in C^2$,
$\partial_b \partial_a (\lVert \Phi \rVert^2)(x) =
  2 \mathrm{Re}(\overline{\mathbf{D}_b \Phi(x)} \mathbf{D}_a \Phi(x) +
    \overline{\Phi(x)} \mathbf{D}_b \mathbf{D}_a \Phi(x))$. -/
theorem covariant_norm_sq_second_deriv
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Φ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hA : ContDiff ℝ 1 A) (hΦ : ContDiff ℝ 2 Φ)
    (a b : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    lineDeriv ℝ
        (fun z ↦ lineDeriv ℝ (fun y ↦ ‖Φ y‖ ^ 2) z (coordBasisVec a)) x (coordBasisVec b) =
      2 * (starRingEnd ℂ (covariantCoordDeriv A b Φ x) * covariantCoordDeriv A a Φ x +
        starRingEnd ℂ (Φ x) * covariantCoordDeriv A b (covariantCoordDeriv A a Φ) x).re := by
  have hfn : (fun z ↦ lineDeriv ℝ (fun y ↦ ‖Φ y‖ ^ 2) z (coordBasisVec a)) =
      fun z ↦ ((2 : ℝ) • Complex.reCLM) (starRingEnd ℂ (Φ z) * covariantCoordDeriv A a Φ z) := by
    ext z
    rw [covariant_norm_sq_deriv A a (hΦ.differentiable (by norm_num) z)]
    simp [smul_eq_mul]
  have hDa_diff : DifferentiableAt ℝ (covariantCoordDeriv A a Φ) x :=
    (contDiff_covariantCoordDeriv hA (hΦ.of_le (by norm_num)) a).differentiable one_ne_zero x
  have hΦ_diff : DifferentiableAt ℝ Φ x := hΦ.differentiable (by norm_num) x
  have hinner_diff :
      DifferentiableAt ℝ (fun z ↦ starRingEnd ℂ (Φ z) * covariantCoordDeriv A a Φ z) x :=
    (Complex.conjCLE.differentiableAt.comp x hΦ_diff).mul hDa_diff
  rw [hfn, lineDeriv_clm_comp ((2 : ℝ) • Complex.reCLM) hinner_diff,
    covariant_mul_conj_deriv A b hΦ_diff hDa_diff]
  rfl

end DifferentialAlgebra

section Diamagnetic

variable {d : ℕ}

private lemma abs_re_conj_mul_le (z w : ℂ) :
    |(starRingEnd ℂ z * w).re| ≤ ‖z‖ * ‖w‖ :=
  (Complex.abs_re_le_norm _).trans (by simp)

/-- **Smooth regularized diamagnetic inequality**: for every $\varepsilon > 0$ and $\Phi$
differentiable at $x$,
$\lvert \partial_a \sqrt{\lVert \Phi \rVert^2 + \varepsilon^2}(x) \rvert \le
  \lVert \mathbf{D}_a \Phi(x) \rVert$. -/
theorem abs_lineDeriv_sqrt_norm_sq_add_le
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (a : Fin d)
    {ε : ℝ} (hε : 0 < ε)
    {Φ : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hΦ : DifferentiableAt ℝ Φ x) :
    |lineDeriv ℝ (fun y ↦ √(‖Φ y‖ ^ 2 + ε ^ 2)) x (coordBasisVec a)| ≤
      ‖covariantCoordDeriv A a Φ x‖ := by
  have hpos : 0 < ‖Φ x‖ ^ 2 + ε ^ 2 := by positivity
  have hsq_diff : DifferentiableAt ℝ (fun y ↦ ‖Φ y‖ ^ 2) x := by
    have heq : (fun y ↦ ‖Φ y‖ ^ 2) = fun y ↦ Complex.reCLM (starRingEnd ℂ (Φ y) * Φ y) := by
      ext y; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; rfl
    rw [heq]
    exact Complex.reCLM.differentiableAt.comp x
      ((Complex.conjCLE.differentiableAt.comp x hΦ).mul hΦ)
  have hadd_fd := hsq_diff.hasFDerivAt.add_const (ε ^ 2)
  have hsqrt_fd := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt x hadd_fd
  have hld : lineDeriv ℝ (fun y ↦ √(‖Φ y‖ ^ 2 + ε ^ 2)) x (coordBasisVec a) =
      (2 * (starRingEnd ℂ (Φ x) * covariantCoordDeriv A a Φ x).re) *
        (1 / (2 * √(‖Φ x‖ ^ 2 + ε ^ 2))) := by
    exact (hsqrt_fd.hasLineDerivAt (coordBasisVec a)).lineDeriv.trans (by
      rw [smul_apply, smul_eq_mul, ← lineDeriv_eq_fderiv_apply hsq_diff,
        covariant_norm_sq_deriv A a hΦ]
      ring)
  rw [hld]
  have hsqrt_pos : 0 < √(‖Φ x‖ ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr hpos
  have hnorm_le : ‖Φ x‖ ≤ √(‖Φ x‖ ^ 2 + ε ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ε])
  have hcalc : |(starRingEnd ℂ (Φ x) * covariantCoordDeriv A a Φ x).re /
      √(‖Φ x‖ ^ 2 + ε ^ 2)| ≤ ‖covariantCoordDeriv A a Φ x‖ := by
    rw [abs_div, abs_of_pos hsqrt_pos, div_le_iff₀ hsqrt_pos]
    exact (abs_re_conj_mul_le (Φ x) (covariantCoordDeriv A a Φ x)).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg _))
  have hsimp : (2 * (starRingEnd ℂ (Φ x) * covariantCoordDeriv A a Φ x).re) *
      (1 / (2 * √(‖Φ x‖ ^ 2 + ε ^ 2))) =
      (starRingEnd ℂ (Φ x) * covariantCoordDeriv A a Φ x).re / √(‖Φ x‖ ^ 2 + ε ^ 2) := by
    field_simp [hsqrt_pos.ne']
  rwa [hsimp]

/-- **Pointwise diamagnetic inequality away from zeros**: if $\Phi$ is differentiable at $x$ and
$\Phi(x) \ne 0$, then
$\lvert \partial_a \lVert \Phi \rVert (x) \rvert \le \lVert \mathbf{D}_a \Phi(x) \rVert$. -/
theorem abs_lineDeriv_norm_le_covariantCoordDeriv
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (a : Fin d)
    {Φ : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hΦ : DifferentiableAt ℝ Φ x) (hne : Φ x ≠ 0) :
    |lineDeriv ℝ (fun y ↦ ‖Φ y‖) x (coordBasisVec a)| ≤ ‖covariantCoordDeriv A a Φ x‖ := by
  have hpos : 0 < ‖Φ x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hsq_diff : DifferentiableAt ℝ (fun y ↦ ‖Φ y‖ ^ 2) x := by
    have heq : (fun y ↦ ‖Φ y‖ ^ 2) = fun y ↦ Complex.reCLM (starRingEnd ℂ (Φ y) * Φ y) := by
      ext y; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; rfl
    rw [heq]
    exact Complex.reCLM.differentiableAt.comp x
      ((Complex.conjCLE.differentiableAt.comp x hΦ).mul hΦ)
  have heq_norm : (fun y ↦ ‖Φ y‖) = fun y ↦ √(‖Φ y‖ ^ 2) := by
    ext y; exact (Real.sqrt_sq (norm_nonneg _)).symm
  have hsqrt_fd := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt x hsq_diff.hasFDerivAt
  have hld : lineDeriv ℝ (fun y ↦ √(‖Φ y‖ ^ 2)) x (coordBasisVec a) =
      (2 * (starRingEnd ℂ (Φ x) * covariantCoordDeriv A a Φ x).re) *
        (1 / (2 * ‖Φ x‖)) := by
    exact (hsqrt_fd.hasLineDerivAt (coordBasisVec a)).lineDeriv.trans (by
      rw [smul_apply, smul_eq_mul, ← lineDeriv_eq_fderiv_apply hsq_diff,
        covariant_norm_sq_deriv A a hΦ, Real.sqrt_sq (norm_nonneg (Φ x))]
      ring)
  rw [heq_norm, hld]
  have hn_pos : 0 < ‖Φ x‖ := norm_pos_iff.mpr hne
  have hsimp : (2 * (starRingEnd ℂ (Φ x) * covariantCoordDeriv A a Φ x).re) *
      (1 / (2 * ‖Φ x‖)) =
      (starRingEnd ℂ (Φ x) * covariantCoordDeriv A a Φ x).re / ‖Φ x‖ := by
    field_simp [hn_pos.ne']
  rw [hsimp, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
  linarith [abs_re_conj_mul_le (Φ x) (covariantCoordDeriv A a Φ x)]

/-- **Distributional diamagnetic inequality**: for every $C^1$ scalar field $\Phi$, continuous
connection $A$, and non-negative test function
$\eta \in \mathcal{D}(\mathbb{R}^d; \mathbb{R})$ ($\eta \ge 0$),
$\bigl\lvert \int_{\mathbb{R}^d} (\partial_a \eta)(x) \lVert \Phi(x) \rVert \,\mathrm{d}x
  \bigr\rvert \le \int_{\mathbb{R}^d} \eta(x) \lVert \mathbf{D}_a \Phi(x) \rVert \,\mathrm{d}x$. -/
theorem diamagnetic_testFunction_le
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Φ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hA : Continuous A) (hΦ : ContDiff ℝ 1 Φ) (a : Fin d)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))
    (hη_nonneg : ∀ x, 0 ≤ (η : EuclideanSpace ℝ (Fin d) → ℝ) x) :
    |∫ x, lineDeriv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) x (coordBasisVec a) * ‖Φ x‖| ≤
      ∫ x, (η : EuclideanSpace ℝ (Fin d) → ℝ) x * ‖covariantCoordDeriv A a Φ x‖ := by
  let ε : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hε_pos (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hε_le_one (k : ℕ) : ε k ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  let f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun k y ↦ √(‖Φ y‖ ^ 2 + (ε k) ^ 2)
  have hf_cd (k : ℕ) : ContDiff ℝ 1 (f k) := by
    have hsq0 : ContDiff ℝ 1 (fun y ↦ ‖Φ y‖ ^ 2) := by
      have heq : (fun y ↦ ‖Φ y‖ ^ 2) = fun y ↦ Complex.reCLM (starRingEnd ℂ (Φ y) * Φ y) := by
        ext y; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; rfl
      rw [heq]
      exact Complex.reCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp hΦ).mul hΦ)
    exact (hsq0.add contDiff_const).sqrt fun _ ↦ by have := hε_pos k; positivity
  have hcov_cont : Continuous (fun x ↦ ‖covariantCoordDeriv A a Φ x‖) := by
    have heq : covariantCoordDeriv A a Φ = fun x ↦
        fderiv ℝ Φ x (coordBasisVec a) - Complex.I * ((A x a : ℝ) : ℂ) * Φ x := by
      ext x
      rw [covariantCoordDeriv_def, lineDeriv_eq_fderiv_apply (hΦ.differentiable one_ne_zero x)]
    rw [heq]
    have h1 : Continuous (fun x ↦ fderiv ℝ Φ x (coordBasisVec a)) :=
      (hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have h2 : Continuous (fun x ↦ Complex.I * ((A x a : ℝ) : ℂ) * Φ x) :=
      (continuous_const.mul (Complex.continuous_ofReal.comp
        ((EuclideanSpace.proj a : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp hA))).mul
        hΦ.continuous
    exact (h1.sub h2).norm
  have hrhs_int : Integrable (fun x ↦ (η : EuclideanSpace ℝ (Fin d) → ℝ) x *
      ‖covariantCoordDeriv A a Φ x‖) volume :=
    (η.continuous.mul hcov_cont).integrable_of_hasCompactSupport η.hasCompactSupport.mul_right
  have hk_bound (k : ℕ) :
      |∫ x, lineDeriv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) x (coordBasisVec a) * f k x| ≤
        ∫ x, (η : EuclideanSpace ℝ (Fin d) → ℝ) x * ‖covariantCoordDeriv A a Φ x‖ := by
    have hw := (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume)
      (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) (hf_cd k).contDiffOn).hasWeakLineDerivOn
      (coordBasisVec a)
    have hibp := hw.integral_lineDeriv_smul_eq_neg_integral_smul η
    have hgrad_eq (x : EuclideanSpace ℝ (Fin d)) :
        innerSL ℝ (∇ (f k) x) (coordBasisVec a) = lineDeriv ℝ (f k) x (coordBasisVec a) := by
      rw [innerSL_apply_apply, ← InnerProductSpace.toDual_apply_apply, toDual_gradient,
        lineDeriv_eq_fderiv_apply ((hf_cd k).differentiable one_ne_zero x)]
    simp only [smul_eq_mul, hgrad_eq] at hibp
    have hdf_cont : Continuous (fun x ↦ lineDeriv ℝ (f k) x (coordBasisVec a)) := by
      have hfn : (fun x ↦ lineDeriv ℝ (f k) x (coordBasisVec a)) =
          fun x ↦ fderiv ℝ (f k) x (coordBasisVec a) :=
        funext fun x ↦ lineDeriv_eq_fderiv_apply ((hf_cd k).differentiable one_ne_zero x)
      rw [hfn]
      exact ((hf_cd k).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hint_df : Integrable (fun x ↦ (η : EuclideanSpace ℝ (Fin d) → ℝ) x *
        lineDeriv ℝ (f k) x (coordBasisVec a)) volume :=
      (η.continuous.mul hdf_cont).integrable_of_hasCompactSupport η.hasCompactSupport.mul_right
    rw [hibp, abs_neg]
    calc |∫ x, (η : EuclideanSpace ℝ (Fin d) → ℝ) x * lineDeriv ℝ (f k) x (coordBasisVec a)|
        ≤ ∫ x, |(η : EuclideanSpace ℝ (Fin d) → ℝ) x * lineDeriv ℝ (f k) x (coordBasisVec a)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, (η : EuclideanSpace ℝ (Fin d) → ℝ) x * ‖covariantCoordDeriv A a Φ x‖ := by
          refine integral_mono hint_df.abs hrhs_int fun x ↦ ?_
          rw [abs_mul, abs_of_nonneg (hη_nonneg x)]
          exact mul_le_mul_of_nonneg_left
            (abs_lineDeriv_sqrt_norm_sq_add_le A a (hε_pos k) (hΦ.differentiable one_ne_zero x))
            (hη_nonneg x)
  let dη : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) :=
    TestFunction.lineDerivCLM ℝ (coordBasisVec a) η
  have hdη_eq (x : EuclideanSpace ℝ (Fin d)) :
      (dη : EuclideanSpace ℝ (Fin d) → ℝ) x =
        lineDeriv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) x (coordBasisVec a) :=
    TestFunction.lineDerivCLM_apply_of_le (k := ⊤) le_top
  have hdom : Integrable (fun x ↦ |(dη : EuclideanSpace ℝ (Fin d) → ℝ) x| * (‖Φ x‖ + 1)) volume :=
    (dη.continuous.abs.mul (hΦ.continuous.norm.add continuous_const))
      |>.integrable_of_hasCompactSupport dη.hasCompactSupport.abs.mul_right
  have hlim_int : Tendsto
      (fun k ↦ ∫ x, lineDeriv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) x (coordBasisVec a) * f k x)
      atTop
      (𝓝 (∫ x, lineDeriv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) x (coordBasisVec a) * ‖Φ x‖)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ |(dη : EuclideanSpace ℝ (Fin d) → ℝ) x| * (‖Φ x‖ + 1))
      (fun k ↦ ((dη.continuous.congr (fun x ↦ hdη_eq x)).mul (hf_cd k).continuous)
        |>.aestronglyMeasurable)
      hdom
      (fun k ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, ← hdη_eq x]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by
        have h1 : (ε k) ^ 2 ≤ 1 := by nlinarith [hε_pos k, hε_le_one k]
        nlinarith [norm_nonneg (Φ x)]⟩
    · have hε0 : Tendsto ε atTop (𝓝 0) :=
        by simpa [ε, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hfk : Tendsto (fun k ↦ f k x) atTop (𝓝 ‖Φ x‖) := by
        have hsq0 : Tendsto (fun k ↦ ‖Φ x‖ ^ 2 + (ε k) ^ 2) atTop (𝓝 (‖Φ x‖ ^ 2 + 0 ^ 2)) :=
          tendsto_const_nhds.add (hε0.pow 2)
        have hcomp : Tendsto (fun k ↦ √(‖Φ x‖ ^ 2 + (ε k) ^ 2)) atTop
            (𝓝 √(‖Φ x‖ ^ 2 + 0 ^ 2)) := (Real.continuous_sqrt.tendsto _).comp hsq0
        simpa [f, Real.sqrt_sq (norm_nonneg (Φ x))] using hcomp
      exact tendsto_const_nhds.mul hfk
  exact le_of_tendsto' (continuous_abs.tendsto _ |>.comp hlim_int) hk_bound

/-- **Non-vacuity witness on $\mathbb{R}^2$**: a uniform magnetic potential
$A(x_1, x_2) = (-x_2 / 2, x_1 / 2)$ has constant curvature $F_{01} = 1$ and strictly
non-commuting covariant derivatives $[\mathbf{D}_0, \mathbf{D}_1] 1 = -i \ne 0$. -/
theorem exists_noncommuting_covariantCoordDeriv_plane :
    ∃ (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Φ : EuclideanSpace ℝ (Fin 2) → ℂ),
      ContDiff ℝ 2 A ∧ ContDiff ℝ 3 Φ ∧
      (∀ x, magneticCurvature A 0 1 x = 1) ∧
      covariantCoordDeriv A 0 (covariantCoordDeriv A 1 Φ) 0 -
        covariantCoordDeriv A 1 (covariantCoordDeriv A 0 Φ) 0 = -Complex.I := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
    (-(2⁻¹ : ℝ) * x 1) • coordBasisVec 0 + ((2⁻¹ : ℝ) * x 0) • coordBasisVec 1
  let Φ : EuclideanSpace ℝ (Fin 2) → ℂ := fun _ ↦ 1
  have hA : ContDiff ℝ 2 A :=
    ((contDiff_const.mul p1.contDiff).smul contDiff_const).add
      ((contDiff_const.mul p0.contDiff).smul contDiff_const)
  have hΦ : ContDiff ℝ 3 Φ := contDiff_const
  have hcurv : ∀ x, magneticCurvature A 0 1 x = 1 := by
    intro x
    have hA1 : (fun y ↦ A y 1) = fun y ↦ (2⁻¹ : ℝ) * y 0 := by
      ext y; simp [A, coordBasisVec]
    have hA0 : (fun y ↦ A y 0) = fun y ↦ -(2⁻¹ : ℝ) * y 1 := by
      ext y; simp [A, coordBasisVec]
    have hl1 : lineDeriv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (2⁻¹ : ℝ) * y 0) x
        (coordBasisVec 0) = 2⁻¹ := by
      have hf := ((p0.hasFDerivAt (x := x)).const_mul (2⁻¹ : ℝ)).hasLineDerivAt (coordBasisVec 0)
      exact hf.lineDeriv.trans (by simp [p0, coordBasisVec])
    have hl0 : lineDeriv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(2⁻¹ : ℝ) * y 1) x
        (coordBasisVec 1) = -2⁻¹ := by
      have hf := ((p1.hasFDerivAt (x := x)).const_mul (-(2⁻¹ : ℝ))).hasLineDerivAt
        (coordBasisVec 1)
      exact hf.lineDeriv.trans (by simp [p1, coordBasisVec])
    rw [magneticCurvature_def, hA1, hA0, hl1, hl0]
    norm_num
  refine ⟨A, Φ, hA, hΦ, hcurv, ?_⟩
  rw [covariant_commutator_eq (hA.of_le (by norm_num)) (hΦ.of_le (by norm_num)) 0 1 0, hcurv 0]
  simp [Φ]

end Diamagnetic

end MagneticSchrodinger

end
