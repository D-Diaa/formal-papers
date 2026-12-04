/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuadraticAlgebra.SplitComplex
public import PaperLib.Geometry.PseudoRiemannian.Paracomplex.Linear
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.Prod

/-!
# Paraholomorphic Calculus, Paracomplex Manifolds, and Shirokov Connections

This module develops paraholomorphic differential calculus, smooth almost paracomplex structures
on finite-dimensional manifolds, paracomplexified tangent bundles, and Shirokov's real connection
realization on product manifolds:

* **Scheffers generalized Cauchy--Riemann equations and paraholomorphic calculus**
  (`PaperLib.Paracomplex`): structure constants `PaperLib.Paracomplex.structConst b j k h` of a
  finite-dimensional commutative associative $\mathbb{R}$-algebra $A$ with basis `b`, intrinsic
  Scheffers differentiability `PaperLib.Paracomplex.IsScheffersDifferentiableAt f x` via
  commutation of `fderiv ℝ f x` with `LinearMap.mulLeft ℝ a`, equivalence with the basis-dependent
  generalized Cauchy--Riemann system (`isScheffersDifferentiableAt_iff_cauchyRiemann`),
  specialization to `SplitComplex ℝ` (`PaperLib.Paracomplex.IsParaholomorphicAt`), the
  paraholomorphic Cauchy--Riemann system, and null-coordinate decoupling
  (`isParaholomorphicAt_iff_nullDecoupling`).
* **Smooth almost paracomplex structures and paracomplexified tangent fibers**
  (`PaperLib.Paracomplex`): `PaperLib.Paracomplex.AlmostParacomplexStructure I M`
  ($\mathfrak{K}_x^2 = \mathrm{id}$ and equal-rank $\pm 1$-eigenspaces
  $\dim_{\mathbb{R}} T^+_x M = \dim_{\mathbb{R}} T^-_x M$, equivalently
  $\mathrm{tr}(\mathfrak{K}_x) = 0$, fiberwise `toLinearStructure` into
  `PaperLib.Paracomplex.LinearStructure`), the paracomplexified tangent fiber
  `ParacomplexTangentFiber I M x := Paracomplexification (TangentSpace I x)` with
  $\pm\omega$-eigenspace splitting $T^{1,0}_x M \oplus T^{0,1}_x M$ (`tangentOneZero`,
  `tangentZeroOne`, `isCompl_tangentOneZero_tangentZeroOne`), the canonical product paracomplex
  structure `prodParacomplexStructure I M` on $M \times M$, and local adapted frame vectors
  `adaptedFramePlus` and `adaptedFrameMinus`.
* **Shirokov connection realization** (`PaperLib.Paracomplex`): structure constants `structConst`
  and Shirokov's real Christoffel coefficients `PaperLib.Paracomplex.shirokovChristoffel` in the
  idempotent basis $\{e_+, e_-\}$.

## Main declarations

* `PaperLib.Paracomplex.norm_splitComplex_eq`, `PaperLib.Paracomplex.structConst`,
  `PaperLib.Paracomplex.IsScheffersDifferentiableAt`,
  `PaperLib.Paracomplex.isScheffersDifferentiableAt_iff_cauchyRiemann`,
  `PaperLib.Paracomplex.isScheffersDifferentiableAt_mul_left`,
  `PaperLib.Paracomplex.IsParaholomorphicAt`,
  `PaperLib.Paracomplex.isParaholomorphicAt_iff_cauchyRiemann`,
  `PaperLib.Paracomplex.isParaholomorphicAt_iff_nullDecoupling`, `PaperLib.Paracomplex.idemBasis`,
  `PaperLib.Paracomplex.shirokovChristoffel`, `PaperLib.Paracomplex.shirokovChristoffel_idemBasis`.
* `PaperLib.Paracomplex.LinearStructure.trace_toLinearMap_eq_finrank_sub`,
  `PaperLib.Paracomplex.LinearStructure.isBalanced_iff_trace_eq_zero`,
  `PaperLib.Paracomplex.AlmostParacomplexStructure`,
  `PaperLib.Paracomplex.AlmostParacomplexStructure.toLinearStructure`,
  `PaperLib.Paracomplex.AlmostParacomplexStructure.isBalanced_toLinearStructure`,
  `PaperLib.Paracomplex.AlmostParacomplexStructure.trace_toLinearMap_eq_zero`,
  `PaperLib.Paracomplex.AlmostParacomplexStructure.even_finrank_tangentSpace`,
  `PaperLib.Paracomplex.AlmostParacomplexStructure.toEndomorphism_ne_id`,
  `PaperLib.Paracomplex.AlmostParacomplexStructure.toEndomorphism_ne_neg_id`,
  `PaperLib.Paracomplex.ParacomplexTangentFiber`,
  `PaperLib.Paracomplex.AlmostParacomplexStructure.paracomplexify`,
  `PaperLib.Paracomplex.AlmostParacomplexStructure.tangentOneZero`,
  `PaperLib.Paracomplex.AlmostParacomplexStructure.tangentZeroOne`,
  `PaperLib.Paracomplex.AlmostParacomplexStructure.isCompl_tangentOneZero_tangentZeroOne`,
  `PaperLib.Paracomplex.prodParacomplexStructure`, `PaperLib.Paracomplex.adaptedFramePlus`,
  `PaperLib.Paracomplex.adaptedFrameMinus`.

## References

* V. Cruceanu, P. Fortuny, and P. M. Gadea, *A Survey on Paracomplex Geometry*, Rocky Mountain J.
  Math. **26** (1996), no. 1, 83–115, DOI: `10.1216/rmjm/1181072105`.
* V. Cortés, C. Mayer, T. Mohaupt, and F. Saueressig, *Special Geometry of Euclidean Supersymmetry
  I: Vector Multiplets*, J. High Energy Phys. **2004** (2004), no. 3, 028,
  DOI: `10.1088/1126-6708/2004/03/028`.
* D. V. Alekseevsky, C. Medori, and A. Tomassini, *Homogeneous para-Kähler Einstein manifolds*,
  Russian Math. Surveys **64** (2009), no. 1, 1–43, DOI: `10.1070/rm2009v064n01abeh004591`.
* K. L. Duggal and A. Bejancu, *Lightlike Submanifolds of Semi-Riemannian Manifolds and
  Applications*, Springer, 1996, DOI: `10.1007/978-94-017-2089-2`.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, New York, 2012,
  DOI: `10.1007/978-1-4419-9982-5`.
-/

public section

open Bundle FiberBundle Filter Function Manifold Module Set TauCeti.Manifold TensorProduct
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

/-! ### 1. Scheffers Generalized Cauchy--Riemann Equations and Paraholomorphic Calculus -/

namespace PaperLib.Paracomplex

section NormedSplitComplex

open scoped PaperLib.Paracomplex

/-- Additive equivalence between `SplitComplex ℝ` and `PiLp 1 (fun _ : Fin 2 ↦ ℝ)`. -/
@[expose]
def splitComplexToLp1 : SplitComplex ℝ ≃+ PiLp 1 (fun _ : Fin 2 ↦ ℝ) where
  toFun z := WithLp.toLp 1 ![z.re, z.im]
  invFun w := ⟨WithLp.ofLp w 0, WithLp.ofLp w 1⟩
  left_inv _ := rfl
  right_inv w := by ext i; fin_cases i <;> rfl
  map_add' z w := by ext i; fin_cases i <;> rfl

/-- Canonical `NormedCommRing` structure on `SplitComplex ℝ` under the $\ell^1$ norm
$\|a + b\omega\| = |a| + |b|$. -/
scoped instance instNormedCommRingSplitComplex :
    NormedCommRing (SplitComplex ℝ) :=
  let nacg : NormedAddCommGroup (SplitComplex ℝ) :=
    NormedAddCommGroup.induced (SplitComplex ℝ) (PiLp 1 (fun _ : Fin 2 ↦ ℝ))
      splitComplexToLp1 splitComplexToLp1.injective
  have hnorm (z : SplitComplex ℝ) :
      @norm (SplitComplex ℝ) nacg.toNorm z = |z.re| + |z.im| := by
    let _ : NormedAddCommGroup (SplitComplex ℝ) := nacg
    change ‖splitComplexToLp1 z‖ = |z.re| + |z.im|
    rw [PiLp.norm_eq_of_nat (1 : ℕ) (by norm_num), Fin.sum_univ_two]
    change (‖z.re‖ ^ 1 + ‖z.im‖ ^ 1) ^ (1 / ((1 : ℕ) : ℝ)) = |z.re| + |z.im|
    simp [Real.norm_eq_abs]
  { (inferInstance : CommRing (SplitComplex ℝ)), nacg with
    dist_eq := fun x y ↦ by
      let _ : NormedAddCommGroup (SplitComplex ℝ) := nacg
      rw [dist_eq_norm, norm_sub_rev, sub_eq_add_neg, add_comm]
    norm_mul_le := fun z w ↦ by
      change @norm (SplitComplex ℝ) nacg.toNorm (z * w) ≤
        @norm (SplitComplex ℝ) nacg.toNorm z * @norm (SplitComplex ℝ) nacg.toNorm w
      rw [hnorm, hnorm, hnorm]
      have hre : (z * w).re = z.re * w.re + z.im * w.im := by
        simp [QuadraticAlgebra.re_mul]
      have him : (z * w).im = z.re * w.im + z.im * w.re := by
        simp [QuadraticAlgebra.im_mul]
      rw [hre, him]
      have h1 : |z.re * w.re + z.im * w.im| ≤ |z.re| * |w.re| + |z.im| * |w.im| := by
        simpa only [abs_mul] using abs_add_le (z.re * w.re) (z.im * w.im)
      have h2 : |z.re * w.im + z.im * w.re| ≤ |z.re| * |w.im| + |z.im| * |w.re| := by
        simpa only [abs_mul] using abs_add_le (z.re * w.im) (z.im * w.re)
      calc |z.re * w.re + z.im * w.im| + |z.re * w.im + z.im * w.re|
          ≤ (|z.re| * |w.re| + |z.im| * |w.im|) + (|z.re| * |w.im| + |z.im| * |w.re|) :=
            add_le_add h1 h2
        _ = (|z.re| + |z.im|) * (|w.re| + |w.im|) := by ring }

/-- Explicit formula $\|z\| = |z.\mathrm{re}| + |z.\mathrm{im}|$ for the canonical scoped $\ell^1$
norm on `SplitComplex ℝ`. -/
theorem norm_splitComplex_eq (z : SplitComplex ℝ) :
    ‖z‖ = |z.re| + |z.im| := by
  change ‖splitComplexToLp1 z‖ = |z.re| + |z.im|
  rw [PiLp.norm_eq_of_nat (1 : ℕ) (by norm_num), Fin.sum_univ_two]
  change (‖z.re‖ ^ 1 + ‖z.im‖ ^ 1) ^ (1 / ((1 : ℕ) : ℝ)) = |z.re| + |z.im|
  simp [Real.norm_eq_abs]

/-- Canonical `NormedAlgebra ℝ (SplitComplex ℝ)` structure. -/
scoped instance instNormedAlgebraSplitComplex :
    NormedAlgebra ℝ (SplitComplex ℝ) :=
  { (inferInstance : Algebra ℝ (SplitComplex ℝ)) with
    norm_smul_le := fun r z ↦ by
      rw [norm_splitComplex_eq, norm_splitComplex_eq, Real.norm_eq_abs]
      simp only [QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_eq_mul, abs_mul]
      rw [← mul_add] }

/-- The canonical `ℝ`-basis `(1, ω)` of `SplitComplex ℝ`. -/
def stdBasis : Module.Basis (Fin 2) ℝ (SplitComplex ℝ) :=
  Module.Basis.ofEquivFun
    { toFun := fun z ↦ ![z.re, z.im]
      invFun := fun v ↦ ⟨v 0, v 1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }

/-- Finite-dimensionality of `SplitComplex ℝ` over `ℝ`. -/
scoped instance instFiniteDimensionalSplitComplex :
    FiniteDimensional ℝ (SplitComplex ℝ) :=
  Module.Finite.of_basis stdBasis

@[simp, grind =]
lemma stdBasis_repr_apply (z : SplitComplex ℝ) : stdBasis.repr z = ![z.re, z.im] := by rfl

@[simp, grind =]
lemma stdBasis_zero : stdBasis 0 = 1 := by
  apply stdBasis.repr.injective
  ext i
  fin_cases i <;> simp [stdBasis_repr_apply, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

@[simp, grind =]
lemma stdBasis_one : stdBasis 1 = QuadraticAlgebra.omega := by
  apply stdBasis.repr.injective
  ext i
  fin_cases i <;> simp [stdBasis_repr_apply]

lemma stdBasis_apply (i : Fin 2) :
    stdBasis i = if i = 0 then 1 else QuadraticAlgebra.omega := by
  fin_cases i <;> simp

/-- The idempotent basis `(e_+, e_-)` of `SplitComplex ℝ`. -/
def idemBasis : Module.Basis (Fin 2) ℝ (SplitComplex ℝ) :=
  Module.Basis.ofEquivFun
    { toFun := fun z ↦ ![z.re + z.im, z.re - z.im]
      invFun := fun v ↦ ⟨(1 / 2 : ℝ) * (v 0 + v 1), (1 / 2 : ℝ) * (v 0 - v 1)⟩
      left_inv := fun z ↦ by ext <;> simp <;> ring
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_add' := fun z w ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r z ↦ by ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring }

@[simp, grind =]
lemma idemBasis_zero : idemBasis 0 = SplitComplex.ePlus := by
  ext <;> simp [idemBasis, SplitComplex.re_ePlus, SplitComplex.im_ePlus, invOf_eq_inv]

@[simp, grind =]
lemma idemBasis_one : idemBasis 1 = SplitComplex.eMinus := by
  ext <;> simp [idemBasis, SplitComplex.re_eMinus, SplitComplex.im_eMinus, invOf_eq_inv]

lemma idemBasis_apply (i : Fin 2) :
    idemBasis i = if i = 0 then SplitComplex.ePlus else SplitComplex.eMinus := by
  fin_cases i <;> simp

@[simp, grind =]
lemma idemBasis_repr_zero (z : SplitComplex ℝ) : idemBasis.repr z 0 = z.re + z.im := by rfl

@[simp, grind =]
lemma idemBasis_repr_one (z : SplitComplex ℝ) : idemBasis.repr z 1 = z.re - z.im := by rfl

end NormedSplitComplex

section Scheffers

variable {ι : Type*} {A : Type*} [CommRing A] [Algebra ℝ A]

/-- Structure constants $C^h_{jk}$ of a finite-dimensional commutative associative
$\mathbb{R}$-algebra $A$ with respect to a basis `b : Module.Basis ι ℝ A`, defined by
$b_j b_k = \sum_h C^h_{jk} b_h$. -/
def structConst (b : Module.Basis ι ℝ A) (j k h : ι) : ℝ :=
  b.repr (b j * b k) h

lemma structConst_def (b : Module.Basis ι ℝ A) (j k h : ι) :
    structConst b j k h = b.repr (b j * b k) h := by rfl

/-- Symmetry of structure constants $C^h_{jk} = C^h_{kj}$ for a commutative algebra $A$. -/
theorem structConst_comm (b : Module.Basis ι ℝ A) (j k h : ι) :
    structConst b j k h = structConst b k j h := by
  simp only [structConst_def, mul_comm]

/-- Basis multiplication expanded in terms of structure constants:
$b_j b_k = \sum_h C^h_{jk} b_h$. -/
theorem basis_mul_basis_eq_sum [Fintype ι] (b : Module.Basis ι ℝ A) (j k : ι) :
    b j * b k = ∑ h : ι, structConst b j k h • b h := by
  simpa only [structConst_def] using (b.sum_repr (b j * b k)).symm

private lemma finsupp_sum_apply {κ : Type*} (s : Finset ι) (f : ι → (κ →₀ ℝ)) (a : κ) :
    (∑ x ∈ s, f x) a = ∑ x ∈ s, f x a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx _ => simp

private lemma basis_coord_mul_eq_sum [Fintype ι] (b : Module.Basis ι ℝ A) (L : A →ₗ[ℝ] A)
    (α β γ : ι) :
    b.repr (L (b β * b γ)) α =
      ∑ h : ι, b.repr (L (b h)) α * structConst b β γ h := by
  rw [basis_mul_basis_eq_sum b β γ, map_sum, map_sum, finsupp_sum_apply]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private lemma basis_coord_mul_right_eq_sum [Fintype ι] (b : Module.Basis ι ℝ A) (L : A →ₗ[ℝ] A)
    (α β γ : ι) :
    b.repr (b γ * L (b β)) α =
      ∑ h : ι, b.repr (L (b β)) h * structConst b h γ α := by
  have hexp : L (b β) = ∑ h : ι, b.repr (L (b β)) h • b h := (b.sum_repr (L (b β))).symm
  conv_lhs => rw [hexp, mul_comm, Finset.sum_mul]
  rw [map_sum, finsupp_sum_apply]
  simp only [smul_mul_assoc, map_smul, Finsupp.smul_apply, smul_eq_mul, structConst_def]

end Scheffers

section ScheffersDiff

variable {B : Type*} [NormedCommRing B] [NormedAlgebra ℝ B]

/-- A map $f : B \to B$ on a commutative normed $\mathbb{R}$-algebra $B$ is
**Scheffers $B$-differentiable** at $x \in B$ if $f$ is Fr\'echet differentiable at $x$ and its
Fr\'echet derivative `fderiv ℝ f x` commutes with left multiplication by every element of $B$. -/
def IsScheffersDifferentiableAt (f : B → B) (x : B) : Prop :=
  DifferentiableAt ℝ f x ∧
    ∀ a : B,
      (fderiv ℝ f x).toLinearMap ∘ₗ LinearMap.mulLeft ℝ a =
        LinearMap.mulLeft ℝ a ∘ₗ (fderiv ℝ f x).toLinearMap

lemma isScheffersDifferentiableAt_def (f : B → B) (x : B) :
    IsScheffersDifferentiableAt f x ↔
      DifferentiableAt ℝ f x ∧
        ∀ a : B,
          (fderiv ℝ f x).toLinearMap ∘ₗ LinearMap.mulLeft ℝ a =
            LinearMap.mulLeft ℝ a ∘ₗ (fderiv ℝ f x).toLinearMap :=
  Iff.rfl

/-- **Scheffers generalized Cauchy--Riemann characterization**: for any finite $\mathbb{R}$-basis
`b : Module.Basis ι ℝ B`, $f : B \to B$ is Scheffers differentiable at $x$ if and only if $f$ is
Fr\'echet differentiable at $x$ and its Jacobian components satisfy the generalized Cauchy--Riemann
system $\sum_h \frac{\partial y_\alpha}{\partial x_h} C^h_{\beta\gamma} =
\sum_h \frac{\partial y_h}{\partial x_\beta} C^\alpha_{h\gamma}$. -/
theorem isScheffersDifferentiableAt_iff_cauchyRiemann {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ B) (f : B → B) (x : B) :
    IsScheffersDifferentiableAt f x ↔
      DifferentiableAt ℝ f x ∧
        ∀ α β γ : ι,
          ∑ h : ι, b.repr (fderiv ℝ f x (b h)) α * structConst b β γ h =
            ∑ h : ι, b.repr (fderiv ℝ f x (b β)) h * structConst b h γ α := by
  rw [isScheffersDifferentiableAt_def]
  refine and_congr_right fun _ ↦ ?_
  have hcomm_basis :
      (∀ a : B,
          (fderiv ℝ f x).toLinearMap ∘ₗ LinearMap.mulLeft ℝ a =
            LinearMap.mulLeft ℝ a ∘ₗ (fderiv ℝ f x).toLinearMap) ↔
        ∀ β γ : ι,
          (fderiv ℝ f x).toLinearMap (b γ * b β) = b γ * (fderiv ℝ f x).toLinearMap (b β) := by
    constructor
    · intro h β γ
      simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ContinuousLinearMap.coe_coe] using
        LinearMap.congr_fun (h (b γ)) (b β)
    · intro h a
      apply b.ext
      intro β
      have ha : a = ∑ γ : ι, b.repr a γ • b γ := (b.sum_repr a).symm
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ContinuousLinearMap.coe_coe]
      conv_lhs => rw [ha, Finset.sum_mul, map_sum]
      conv_rhs => rw [ha, Finset.sum_mul]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [smul_mul_assoc, map_smul, smul_mul_assoc]
      congr 1
      exact h β γ
  rw [hcomm_basis]
  constructor
  · intro hmul α β γ
    have hα := congrArg (fun z : B ↦ b.repr z α) (hmul β γ)
    rw [mul_comm (b γ) (b β), basis_coord_mul_eq_sum b _ α β γ,
      basis_coord_mul_right_eq_sum b _ α β γ] at hα
    exact hα
  · intro hcr β γ
    rw [mul_comm (b γ) (b β)]
    apply b.ext_elem
    intro α
    rw [basis_coord_mul_eq_sum b _ α β γ, basis_coord_mul_right_eq_sum b _ α β γ]
    exact hcr α β γ

lemma IsScheffersDifferentiableAt.differentiableAt {f : B → B} {x : B}
    (hf : IsScheffersDifferentiableAt f x) : DifferentiableAt ℝ f x :=
  hf.1

lemma IsScheffersDifferentiableAt.fderiv_mul {f : B → B} {x : B}
    (hf : IsScheffersDifferentiableAt f x) (a v : B) :
    fderiv ℝ f x (a * v) = a * fderiv ℝ f x v := by
  simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ContinuousLinearMap.coe_coe] using
    LinearMap.congr_fun (hf.2 a) v

/-- Left multiplication by any constant $a \in B$ is Scheffers $B$-differentiable everywhere. -/
theorem isScheffersDifferentiableAt_mul_left (a x : B) :
    IsScheffersDifferentiableAt (fun w : B ↦ a * w) x := by
  let mulCLM : B →L[ℝ] B :=
    (LinearMap.mulLeft ℝ a).mkContinuous ‖a‖ fun v ↦ by
      simpa only [LinearMap.mulLeft_apply] using norm_mul_le a v
  have hfn : (fun w : B ↦ a * w) = mulCLM := rfl
  refine ⟨by rw [hfn]; exact mulCLM.differentiableAt, fun c ↦ ?_⟩
  refine LinearMap.ext fun v ↦ ?_
  simp only [hfn, ContinuousLinearMap.fderiv, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    ContinuousLinearMap.coe_coe]
  exact mul_left_comm a c v

end ScheffersDiff

section Paraholomorphic

open scoped PaperLib.Paracomplex

/-- A map $f : \mathrm{SplitComplex}\,\mathbb{R} \to \mathrm{SplitComplex}\,\mathbb{R}$ is
**paraholomorphic** at $z$ if it is Scheffers differentiable at $z$. -/
def IsParaholomorphicAt (f : SplitComplex ℝ → SplitComplex ℝ) (z : SplitComplex ℝ) : Prop :=
  IsScheffersDifferentiableAt f z

lemma isParaholomorphicAt_def (f : SplitComplex ℝ → SplitComplex ℝ) (z : SplitComplex ℝ) :
    IsParaholomorphicAt f z ↔ IsScheffersDifferentiableAt f z :=
  Iff.rfl

/-- Explicit structure constants of `SplitComplex ℝ` in the standard basis `(1, ω)`. -/
@[simp]
lemma structConst_stdBasis (j k h : Fin 2) :
    structConst stdBasis j k h =
      if (j = k ∧ h = 0) ∨ (j ≠ k ∧ h = 1) then 1 else 0 := by
  fin_cases j <;> fin_cases k <;> fin_cases h <;>
    simp [structConst_def, SplitComplex.omega_mul_omega, QuadraticAlgebra.re_one,
      QuadraticAlgebra.im_one]

/-- **Paraholomorphic Cauchy--Riemann equations**: $f : \mathrm{SplitComplex}\,\mathbb{R} \to
\mathrm{SplitComplex}\,\mathbb{R}$ is paraholomorphic at $z$ if and only if $f$ is real
differentiable at $z$ and $\partial_{x_1} y_1 = \partial_{x_2} y_2$,
$\partial_{x_2} y_1 = \partial_{x_1} y_2$. -/
theorem isParaholomorphicAt_iff_cauchyRiemann
    (f : SplitComplex ℝ → SplitComplex ℝ) (z : SplitComplex ℝ) :
    IsParaholomorphicAt f z ↔
      DifferentiableAt ℝ f z ∧
        (fderiv ℝ f z 1).re = (fderiv ℝ f z QuadraticAlgebra.omega).im ∧
        (fderiv ℝ f z QuadraticAlgebra.omega).re = (fderiv ℝ f z 1).im := by
  rw [isParaholomorphicAt_def, isScheffersDifferentiableAt_iff_cauchyRiemann stdBasis]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    have h0 := h 0 0 1
    have h1 := h 1 0 1
    simp only [Fin.sum_univ_two, stdBasis_repr_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      stdBasis_zero, stdBasis_one, structConst_stdBasis] at h0 h1
    norm_num at h0 h1
    exact ⟨h1.symm, h0⟩
  · rintro ⟨hre, him⟩ α β γ
    fin_cases α <;> fin_cases β <;> fin_cases γ <;>
      simp only [Fin.sum_univ_two, stdBasis_repr_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        stdBasis_zero, stdBasis_one, structConst_stdBasis] <;>
      norm_num <;>
      first | exact hre | exact him | exact hre.symm | exact him.symm

private def reCLM : SplitComplex ℝ →L[ℝ] ℝ :=
  ({ toFun := QuadraticAlgebra.re
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } : SplitComplex ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

private def imCLM : SplitComplex ℝ →L[ℝ] ℝ :=
  ({ toFun := QuadraticAlgebra.im
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } : SplitComplex ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

@[simp] private lemma reCLM_apply (z : SplitComplex ℝ) : reCLM z = z.re := rfl

@[simp] private lemma imCLM_apply (z : SplitComplex ℝ) : imCLM z = z.im := rfl

private lemma ePlus_eq_half_add :
    (SplitComplex.ePlus : SplitComplex ℝ) =
      (1 / 2 : ℝ) • ((1 : SplitComplex ℝ) + QuadraticAlgebra.omega) := by
  rw [SplitComplex.ePlus_eq_smul, invOf_eq_inv]; norm_num

private lemma eMinus_eq_half_sub :
    (SplitComplex.eMinus : SplitComplex ℝ) =
      (1 / 2 : ℝ) • ((1 : SplitComplex ℝ) - QuadraticAlgebra.omega) := by
  rw [SplitComplex.eMinus_eq_smul, invOf_eq_inv]; norm_num

/-- For a paraholomorphic map $f$, the derivative of its $e_+$-component vanishes in the
$e_-$-direction ($\partial_{z_-} f_+ = 0$). -/
theorem fderiv_plus_comp_eMinus_eq_zero {f : SplitComplex ℝ → SplitComplex ℝ}
    {z : SplitComplex ℝ} (hf : IsParaholomorphicAt f z) :
    fderiv ℝ (fun w ↦ (f w).re + (f w).im) z SplitComplex.eMinus = 0 := by
  obtain ⟨hdiff, hre, him⟩ := (isParaholomorphicAt_iff_cauchyRiemann f z).mp hf
  have hcomp : (fun w ↦ (f w).re + (f w).im) = (reCLM + imCLM) ∘ f := rfl
  rw [hcomp, fderiv_comp z (reCLM + imCLM).differentiableAt hdiff]
  simp only [ContinuousLinearMap.fderiv, ContinuousLinearMap.coe_comp, Function.comp_apply,
    add_apply, reCLM_apply, imCLM_apply, eMinus_eq_half_sub, map_smul, map_sub, smul_eq_mul]
  linarith

/-- For a paraholomorphic map $f$, the derivative of its $e_-$-component vanishes in the
$e_+$-direction ($\partial_{z_+} f_- = 0$). -/
theorem fderiv_minus_comp_ePlus_eq_zero {f : SplitComplex ℝ → SplitComplex ℝ}
    {z : SplitComplex ℝ} (hf : IsParaholomorphicAt f z) :
    fderiv ℝ (fun w ↦ (f w).re - (f w).im) z SplitComplex.ePlus = 0 := by
  obtain ⟨hdiff, hre, him⟩ := (isParaholomorphicAt_iff_cauchyRiemann f z).mp hf
  have hcomp : (fun w ↦ (f w).re - (f w).im) = (reCLM - imCLM) ∘ f := rfl
  rw [hcomp, fderiv_comp z (reCLM - imCLM).differentiableAt hdiff]
  simp only [ContinuousLinearMap.fderiv, ContinuousLinearMap.coe_comp, Function.comp_apply,
    sub_apply, reCLM_apply, imCLM_apply, ePlus_eq_half_add, map_smul, map_add, smul_eq_mul]
  linarith

/-- **Null-coordinate decoupling**: $f : \mathrm{SplitComplex}\,\mathbb{R} \to
\mathrm{SplitComplex}\,\mathbb{R}$ is paraholomorphic at $z$ if and only if $f$ is real
differentiable at $z$ and the derivatives of its null-coordinate components $f_+ = f.\mathrm{re} +
f.\mathrm{im}$ and $f_- = f.\mathrm{re} - f.\mathrm{im}$ vanish in the opposite null directions
$e_-$ and $e_+$ respectively. -/
theorem isParaholomorphicAt_iff_nullDecoupling
    (f : SplitComplex ℝ → SplitComplex ℝ) (z : SplitComplex ℝ) :
    IsParaholomorphicAt f z ↔
      DifferentiableAt ℝ f z ∧
        fderiv ℝ (fun w ↦ (f w).re + (f w).im) z SplitComplex.eMinus = 0 ∧
        fderiv ℝ (fun w ↦ (f w).re - (f w).im) z SplitComplex.ePlus = 0 := by
  refine ⟨fun hf ↦ ⟨hf.1, fderiv_plus_comp_eMinus_eq_zero hf,
    fderiv_minus_comp_ePlus_eq_zero hf⟩, ?_⟩
  rintro ⟨hdiff, hp, hm⟩
  rw [isParaholomorphicAt_iff_cauchyRiemann]
  have hp' : (reCLM + imCLM) (fderiv ℝ f z SplitComplex.eMinus) = 0 := by
    have hc : (fun w ↦ (f w).re + (f w).im) = (reCLM + imCLM) ∘ f := rfl
    simpa only [hc, fderiv_comp z (reCLM + imCLM).differentiableAt hdiff,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.coe_comp, Function.comp_apply] using hp
  have hm' : (reCLM - imCLM) (fderiv ℝ f z SplitComplex.ePlus) = 0 := by
    have hc : (fun w ↦ (f w).re - (f w).im) = (reCLM - imCLM) ∘ f := rfl
    simpa only [hc, fderiv_comp z (reCLM - imCLM).differentiableAt hdiff,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.coe_comp, Function.comp_apply] using hm
  rw [eMinus_eq_half_sub, map_smul, map_sub] at hp'
  rw [ePlus_eq_half_add, map_smul, map_add] at hm'
  simp only [add_apply, sub_apply, reCLM_apply, imCLM_apply,
    QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, QuadraticAlgebra.re_sub,
    QuadraticAlgebra.im_sub, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
    smul_eq_mul] at hp' hm'
  exact ⟨hdiff, by linarith, by linarith⟩

/-- Left multiplication by any constant $a \in \mathrm{SplitComplex}\,\mathbb{R}$ is
paraholomorphic everywhere. -/
theorem isParaholomorphicAt_mul_left (a z : SplitComplex ℝ) :
    IsParaholomorphicAt (fun w : SplitComplex ℝ ↦ a * w) z :=
  isScheffersDifferentiableAt_mul_left a z

/-- Split-complex conjugation `star` is not paraholomorphic at `0`. -/
theorem not_isParaholomorphicAt_star :
    ¬ IsParaholomorphicAt (star : SplitComplex ℝ → SplitComplex ℝ) 0 := by
  intro h
  obtain ⟨_, hre, _⟩ := (isParaholomorphicAt_iff_cauchyRiemann star 0).mp h
  let starCLM : SplitComplex ℝ →L[ℝ] SplitComplex ℝ :=
    ({ toFun := star
       map_add' := star_add
       map_smul' := fun r z ↦ by ext <;> simp } :
      SplitComplex ℝ →ₗ[ℝ] SplitComplex ℝ).toContinuousLinearMap
  have hfn : (star : SplitComplex ℝ → SplitComplex ℝ) = starCLM := rfl
  rw [hfn, ContinuousLinearMap.fderiv] at hre
  simp [starCLM, QuadraticAlgebra.im_star, QuadraticAlgebra.re_one] at hre
  norm_num at hre

end Paraholomorphic

section ShirokovChristoffel

/-- Structure constants of `SplitComplex ℝ` in the idempotent basis `idemBasis = (e_+, e_-)`:
$C^\alpha_{s\beta} = 1$ if $s = \beta = \alpha$, and $0$ otherwise. -/
@[simp]
lemma structConst_idemBasis (s β α : Fin 2) :
    structConst idemBasis s β α = if s = β ∧ β = α then 1 else 0 := by
  fin_cases s <;> fin_cases β <;> fin_cases α <;>
    simp [structConst_def, SplitComplex.isIdempotentElem_ePlus.eq,
      SplitComplex.isIdempotentElem_eMinus.eq, SplitComplex.ePlus_mul_eMinus,
      SplitComplex.eMinus_mul_ePlus] <;> norm_num

/-- **Shirokov real Christoffel realization**: given Christoffel symbols $\Gamma^{is}_{jk}$ valued
in a finite-dimensional commutative associative $\mathbb{R}$-algebra $A$ with basis `bA`, the real
Shirokov connection coefficients are
$\Gamma^{(i,\alpha)}_{(j,\beta)(k,\gamma)} = \sum_{s,\delta} \Gamma^{is}_{jk} C^\delta_{s\beta}
C^\alpha_{\delta\gamma}$. -/
def shirokovChristoffel {ι κ : Type*} [Fintype κ]
    {A : Type*} [CommRing A] [Algebra ℝ A]
    (bA : Module.Basis κ ℝ A) (Γ_A : ι → ι → ι → κ → ℝ)
    (i : ι) (α : κ) (j : ι) (β : κ) (k : ι) (γ : κ) : ℝ :=
  ∑ s : κ, ∑ δ : κ, Γ_A i j k s * structConst bA s β δ * structConst bA δ γ α

lemma shirokovChristoffel_def {ι κ : Type*} [Fintype κ]
    {A : Type*} [CommRing A] [Algebra ℝ A]
    (bA : Module.Basis κ ℝ A) (Γ_A : ι → ι → ι → κ → ℝ)
    (i : ι) (α : κ) (j : ι) (β : κ) (k : ι) (γ : κ) :
    shirokovChristoffel bA Γ_A i α j β k γ =
      ∑ s : κ, ∑ δ : κ, Γ_A i j k s * structConst bA s β δ * structConst bA δ γ α := by
  rfl

/-- In the idempotent basis `idemBasis = (e_+, e_-)` of `SplitComplex ℝ`, the Shirokov real
Christoffel symbols decouple completely: $\Gamma^{(i,+)}_{(j,+)(k,+)} = \Gamma^{i+}_{jk}$,
$\Gamma^{(i,-)}_{(j,-)(k,-)} = \Gamma^{i-}_{jk}$, and all mixed components vanish. -/
theorem shirokovChristoffel_idemBasis {ι : Type*}
    (Γ_A : ι → ι → ι → Fin 2 → ℝ) (i j k : ι) (α β γ : Fin 2) :
    shirokovChristoffel idemBasis Γ_A i α j β k γ =
      if α = β ∧ β = γ then Γ_A i j k α else 0 := by
  fin_cases α <;> fin_cases β <;> fin_cases γ <;>
    simp [shirokovChristoffel_def]

end ShirokovChristoffel

/-! ### 2. Smooth Almost Paracomplex Structures and Paracomplexified Tangent Bundle -/

section AlmostParacomplex

namespace LinearStructure

/-- Explicit trace formula $\mathrm{tr}(\mathfrak{K}) = \dim_{\mathbb{R}} V_+ -
\dim_{\mathbb{R}} V_-$ for a linear paracomplex structure on a finite-dimensional real vector
space $V$. -/
theorem trace_toLinearMap_eq_finrank_sub {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (L : LinearStructure V) :
    LinearMap.trace ℝ V L.toLinearMap =
      (Module.finrank ℝ L.eigenspacePos : ℝ) - (Module.finrank ℝ L.eigenspaceNeg : ℝ) := by
  let bp := Module.finBasis ℝ L.eigenspacePos
  let bm := Module.finBasis ℝ L.eigenspaceNeg
  let c := (bp.prod bm).map L.eigenspaceSplitEquiv
  rw [LinearMap.trace_eq_matrix_trace ℝ c]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Fintype.sum_sum_type]
  have hp : ∑ i : Fin (Module.finrank ℝ L.eigenspacePos),
      c.repr (L.toLinearMap (c (Sum.inl i))) (Sum.inl i) =
      (Module.finrank ℝ L.eigenspacePos : ℝ) := by
    have hterm (i : Fin (Module.finrank ℝ L.eigenspacePos)) :
        c.repr (L.toLinearMap (c (Sum.inl i))) (Sum.inl i) = 1 := by
      have hmem : c (Sum.inl i) = (bp i : V) := by
        simp [c, bp, bm, LinearStructure.eigenspaceSplitEquiv_apply]
      have hL : L.toLinearMap (c (Sum.inl i)) = c (Sum.inl i) := by
        rw [hmem]
        exact (L.mem_eigenspacePos_iff (bp i : V)).mp (bp i).2
      rw [hL, c.repr_self, Finsupp.single_eq_same]
    simp [hterm]
  have hm : ∑ j : Fin (Module.finrank ℝ L.eigenspaceNeg),
      c.repr (L.toLinearMap (c (Sum.inr j))) (Sum.inr j) =
      -(Module.finrank ℝ L.eigenspaceNeg : ℝ) := by
    have hterm (j : Fin (Module.finrank ℝ L.eigenspaceNeg)) :
        c.repr (L.toLinearMap (c (Sum.inr j))) (Sum.inr j) = -1 := by
      have hmem : c (Sum.inr j) = (bm j : V) := by
        simp [c, bp, bm, LinearStructure.eigenspaceSplitEquiv_apply]
      have hL : L.toLinearMap (c (Sum.inr j)) = -c (Sum.inr j) := by
        rw [hmem]
        exact (L.mem_eigenspaceNeg_iff (bm j : V)).mp (bm j).2
      rw [hL, map_neg, Finsupp.coe_neg, Pi.neg_apply, c.repr_self, Finsupp.single_eq_same]
    simp [hterm]
  rw [hp, hm]
  ring

/-- A linear paracomplex structure on a finite-dimensional real vector space is balanced if and
only if its trace vanishes. -/
theorem isBalanced_iff_trace_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (L : LinearStructure V) :
    L.IsBalanced ↔ LinearMap.trace ℝ V L.toLinearMap = 0 := by
  rw [L.isBalanced_iff_finrank_eq, L.trace_toLinearMap_eq_finrank_sub, sub_eq_zero, Nat.cast_inj]

end LinearStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- A smooth **almost paracomplex structure** on a finite-dimensional smooth manifold $M$ is a
smooth bundle endomorphism $\mathfrak{K} \in C^\infty(M, \mathrm{End}(TM))$ satisfying
$\mathfrak{K}_x^2 = \mathrm{id}_{T_x M}$ and equal rank of its $\pm 1$-eigenspaces
$\dim_{\mathbb{R}} \ker(\mathfrak{K}_x - \mathrm{id}) =
\dim_{\mathbb{R}} \ker(\mathfrak{K}_x + \mathrm{id})$ (equivalently
$\mathrm{tr}(\mathfrak{K}_x) = 0$) at every point $x \in M$. -/
structure AlmostParacomplexStructure (I : ModelWithCorners ℝ E H) (M : Type*)
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] where
  /-- The pointwise paracomplex endomorphism $\mathfrak{K}_x : T_x M \toL[\mathbb{R}] T_x M$. -/
  toEndomorphism (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x
  /-- Smoothness of $\mathfrak{K}$ as a section of $\mathrm{End}(TM)$. -/
  contMDiff_toEndomorphism :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : M ↦
        Bundle.TotalSpace.mk' (E →L[ℝ] E)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
          x (toEndomorphism x))
  /-- Involution identity $\mathfrak{K}_x \circ \mathfrak{K}_x = \mathrm{id}_{T_x M}$. -/
  comp_self (x : M) :
    toEndomorphism x ∘L toEndomorphism x = ContinuousLinearMap.id ℝ (TangentSpace I x)
  /-- Equal-rank eigenspace condition $\dim_{\mathbb{R}} T^+_x M = \dim_{\mathbb{R}} T^-_x M$. -/
  finrank_eigenspace_eq (x : M) :
    Module.finrank ℝ (LinearMap.ker ((toEndomorphism x).toLinearMap - LinearMap.id)) =
      Module.finrank ℝ (LinearMap.ker ((toEndomorphism x).toLinearMap + LinearMap.id))

namespace AlmostParacomplexStructure

variable [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

instance : CoeFun (AlmostParacomplexStructure I M)
    (fun _ ↦ ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x) where
  coe K := K.toEndomorphism

@[ext]
lemma ext {K₁ K₂ : AlmostParacomplexStructure I M}
    (h : ∀ x : M, K₁ x = K₂ x) : K₁ = K₂ := by
  cases K₁; cases K₂; congr; exact funext h

/-- Pointwise involution property $\mathfrak{K}_x(\mathfrak{K}_x v) = v$. -/
@[simp, grind =]
lemma apply_apply (K : AlmostParacomplexStructure I M) (x : M) (v : TangentSpace I x) :
    K x (K x v) = v :=
  ContinuousLinearMap.ext_iff.mp (K.comp_self x) v

/-- Pointwise negation of an almost paracomplex structure. -/
def neg (K : AlmostParacomplexStructure I M) : AlmostParacomplexStructure I M where
  toEndomorphism x := -K x
  contMDiff_toEndomorphism := K.contMDiff_toEndomorphism.clm_bundle_neg
  comp_self x := by
    ext v
    simp [apply_apply]
  finrank_eigenspace_eq x := by
    have h1 : LinearMap.ker ((-K x).toLinearMap - LinearMap.id) =
        LinearMap.ker ((K x).toLinearMap + LinearMap.id) := by
      rw [ContinuousLinearMap.toLinearMap_neg, sub_eq_add_neg, ← neg_add, LinearMap.ker_neg]
    have h2 : LinearMap.ker ((-K x).toLinearMap + LinearMap.id) =
        LinearMap.ker ((K x).toLinearMap - LinearMap.id) := by
      rw [ContinuousLinearMap.toLinearMap_neg, neg_add_eq_sub, ← neg_sub, LinearMap.ker_neg]
    rw [h1, h2]
    exact (K.finrank_eigenspace_eq x).symm

instance : Neg (AlmostParacomplexStructure I M) := ⟨neg⟩

@[simp]
lemma neg_apply (K : AlmostParacomplexStructure I M) (x : M) (v : TangentSpace I x) :
    (-K) x v = -(K x v) := by rfl

/-- The fiberwise linear paracomplex structure on `TangentSpace I x`. -/
def toLinearStructure (K : AlmostParacomplexStructure I M) (x : M) :
    LinearStructure (TangentSpace I x) where
  toLinearMap := (K x).toLinearMap
  comp_self := LinearMap.ext fun v ↦ K.apply_apply x v

@[simp, grind =]
lemma toLinearStructure_apply (K : AlmostParacomplexStructure I M) (x : M)
    (v : TangentSpace I x) :
    K.toLinearStructure x v = K x v := by rfl

/-- The $+1$-eigenspace $T^+_x M = \ker(\mathfrak{K}_x - \mathrm{id})$ of an almost paracomplex
structure. -/
def plusEigenSubmodule (K : AlmostParacomplexStructure I M) (x : M) :
    Submodule ℝ (TangentSpace I x) :=
  (K.toLinearStructure x).eigenspacePos

/-- The $-1$-eigenspace $T^-_x M = \ker(\mathfrak{K}_x + \mathrm{id})$ of an almost paracomplex
structure. -/
def minusEigenSubmodule (K : AlmostParacomplexStructure I M) (x : M) :
    Submodule ℝ (TangentSpace I x) :=
  (K.toLinearStructure x).eigenspaceNeg

lemma mem_plusEigenSubmodule_iff (K : AlmostParacomplexStructure I M) (x : M)
    (v : TangentSpace I x) :
    v ∈ K.plusEigenSubmodule x ↔ K x v = v := by
  rw [plusEigenSubmodule, LinearStructure.mem_eigenspacePos_iff, toLinearStructure_apply]

lemma mem_minusEigenSubmodule_iff (K : AlmostParacomplexStructure I M) (x : M)
    (v : TangentSpace I x) :
    v ∈ K.minusEigenSubmodule x ↔ K x v = -v := by
  rw [minusEigenSubmodule, LinearStructure.mem_eigenspaceNeg_iff, toLinearStructure_apply]

/-- Real tangent space splitting $T_x M = T^+_x M \oplus T^-_x M$. -/
theorem isCompl_eigenSubmodules (K : AlmostParacomplexStructure I M) (x : M) :
    IsCompl (K.plusEigenSubmodule x) (K.minusEigenSubmodule x) :=
  isCompl_iff.mpr
    ⟨(K.toLinearStructure x).disjoint_eigenspacePos_eigenspaceNeg,
      codisjoint_iff.mpr (K.toLinearStructure x).eigenspacePos_sup_eigenspaceNeg⟩

/-- Equal-rank property $\dim_{\mathbb{R}} T^+_x M = \dim_{\mathbb{R}} T^-_x M$ for an almost
paracomplex structure. -/
theorem finrank_plusEigenSubmodule_eq_minusEigenSubmodule
    (K : AlmostParacomplexStructure I M) (x : M) :
    Module.finrank ℝ (K.plusEigenSubmodule x) = Module.finrank ℝ (K.minusEigenSubmodule x) := by
  rw [plusEigenSubmodule, minusEigenSubmodule, LinearStructure.eigenspacePos_def,
    LinearStructure.eigenspaceNeg_def]
  exact K.finrank_eigenspace_eq x

/-- The fiberwise linear paracomplex structure `K.toLinearStructure x` is balanced at every
point $x \in M$. -/
theorem isBalanced_toLinearStructure (K : AlmostParacomplexStructure I M) (x : M) :
    (K.toLinearStructure x).IsBalanced := by
  rw [LinearStructure.isBalanced_iff_finrank_eq, LinearStructure.eigenspacePos_def,
    LinearStructure.eigenspaceNeg_def]
  exact K.finrank_eigenspace_eq x

/-- Real tangent space dimension formula $\dim_{\mathbb{R}} T_x M = 2 \dim_{\mathbb{R}} T^+_x M$
at every point $x \in M$. -/
theorem finrank_tangentSpace_eq_two_mul (K : AlmostParacomplexStructure I M) (x : M) :
    Module.finrank ℝ (TangentSpace I x) = 2 * Module.finrank ℝ (K.plusEigenSubmodule x) :=
  (K.toLinearStructure x).finrank_eq_two_mul_of_isBalanced (K.isBalanced_toLinearStructure x)

/-- Every almost paracomplex manifold has even tangent space dimension at every point. -/
theorem even_finrank_tangentSpace (K : AlmostParacomplexStructure I M) (x : M) :
    Even (Module.finrank ℝ (TangentSpace I x)) :=
  (K.toLinearStructure x).even_finrank_of_isBalanced (K.isBalanced_toLinearStructure x)

/-- Tracelessness of an almost paracomplex structure: $\mathrm{tr}(\mathfrak{K}_x) = 0$ at every
point $x \in M$. -/
theorem trace_toLinearMap_eq_zero (K : AlmostParacomplexStructure I M) (x : M) :
    LinearMap.trace ℝ (TangentSpace I x) (K x).toLinearMap = 0 :=
  (LinearStructure.isBalanced_iff_trace_eq_zero (K.toLinearStructure x)).mp
    (K.isBalanced_toLinearStructure x)

/-- On a manifold of positive dimension, an almost paracomplex structure cannot equal
$\mathrm{id}$ at any point. -/
theorem toEndomorphism_ne_id [Nontrivial E] (K : AlmostParacomplexStructure I M) (x : M) :
    K x ≠ ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  intro h
  have htr := K.trace_toLinearMap_eq_zero x
  rw [h, ContinuousLinearMap.coe_id, LinearMap.trace_id] at htr
  have hpos : 0 < Module.finrank ℝ (TangentSpace I x) := by
    change 0 < Module.finrank ℝ E
    exact Module.finrank_pos
  have : ((Module.finrank ℝ (TangentSpace I x) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  exact this htr

/-- On a manifold of positive dimension, an almost paracomplex structure cannot equal
$-\mathrm{id}$ at any point. -/
theorem toEndomorphism_ne_neg_id [Nontrivial E] (K : AlmostParacomplexStructure I M) (x : M) :
    K x ≠ -ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  intro h
  have hneg : (-K) x = ContinuousLinearMap.id ℝ (TangentSpace I x) := by
    ext v; simp [h]
  exact (-K).toEndomorphism_ne_id x hneg

end AlmostParacomplexStructure

end AlmostParacomplex

/-! ### 3. Paracomplexified Tangent Bundle and `±ω`-Eigenspace Decomposition -/

section ParacomplexifiedFiber

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- The **paracomplexified tangent fiber** $T^{\mathfrak{A}}_x M = \mathrm{SplitComplex}\,\mathbb{R}
\otimes_{\mathbb{R}} T_x M$ at a point $x \in M$. -/
abbrev ParacomplexTangentFiber (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] (x : M) : Type _ :=
  Paracomplexification (TangentSpace I x)

namespace AlmostParacomplexStructure

variable [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma halfSplit_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (w : Paracomplexification V) :
    halfSplit • w = (1 / 2 : ℝ) • w := by
  have h : (2 : ℝ) • (halfSplit • w) = w := by
    rw [two_smul, ← add_smul, halfSplit_add_halfSplit, one_smul]
  calc halfSplit • w = (1 / 2 : ℝ) • ((2 : ℝ) • (halfSplit • w)) := by
        rw [smul_smul, one_div_mul_cancel two_ne_zero, one_smul]
    _ = (1 / 2 : ℝ) • w := by rw [h]

/-- The unique `SplitComplex ℝ`-linear extension $\mathfrak{K}_{\mathfrak{A}}$ of $\mathfrak{K}_x$
to the paracomplexified tangent fiber
$\mathrm{SplitComplex}\,\mathbb{R} \otimes_{\mathbb{R}} T_x M$, satisfying
$\mathfrak{K}_{\mathfrak{A}}(z \otimes v) = z \otimes (\mathfrak{K}_x v)$. -/
def paracomplexify (K : AlmostParacomplexStructure I M) (x : M) :
    ParacomplexTangentFiber I M x →ₗ[SplitComplex ℝ] ParacomplexTangentFiber I M x :=
  paracomplexifyEnd (K.toLinearStructure x)

@[simp, grind =]
lemma paracomplexify_tmul (K : AlmostParacomplexStructure I M) (x : M)
    (z : SplitComplex ℝ) (v : TangentSpace I x) :
    K.paracomplexify x (z ⊗ₜ[ℝ] v) = z ⊗ₜ[ℝ] (K x v) := by
  rw [paracomplexify, paracomplexifyEnd_tmul, toLinearStructure_apply]

/-- The paracomplexified endomorphism satisfies $\mathfrak{K}_{\mathfrak{A}}^2 = \mathrm{id}$. -/
@[simp, grind =]
lemma paracomplexify_apply_apply (K : AlmostParacomplexStructure I M) (x : M)
    (w : ParacomplexTangentFiber I M x) :
    K.paracomplexify x (K.paracomplexify x w) = w :=
  paracomplexifyEnd_apply_apply (K.toLinearStructure x) w

lemma paracomplexify_comp_self (K : AlmostParacomplexStructure I M) (x : M) :
    K.paracomplexify x ∘ₗ K.paracomplexify x = LinearMap.id :=
  paracomplexifyEnd_comp_self (K.toLinearStructure x)

/-- The canonical projection $\pi_+ = \frac{1}{2}(\mathrm{id} + \omega \mathfrak{K}_{\mathfrak{A}})$
onto the $+\omega$-eigenbundle $T^{1,0}_x M$. -/
def projOneZero (K : AlmostParacomplexStructure I M) (x : M) :
    ParacomplexTangentFiber I M x →ₗ[SplitComplex ℝ] ParacomplexTangentFiber I M x :=
  paracomplexProjPos (K.toLinearStructure x)

/-- The canonical projection $\pi_- = \frac{1}{2}(\mathrm{id} - \omega \mathfrak{K}_{\mathfrak{A}})$
onto the $-\omega$-eigenbundle $T^{0,1}_x M$. -/
def projZeroOne (K : AlmostParacomplexStructure I M) (x : M) :
    ParacomplexTangentFiber I M x →ₗ[SplitComplex ℝ] ParacomplexTangentFiber I M x :=
  paracomplexProjNeg (K.toLinearStructure x)

lemma projOneZero_apply (K : AlmostParacomplexStructure I M) (x : M)
    (w : ParacomplexTangentFiber I M x) :
    K.projOneZero x w =
      (1 / 2 : ℝ) • (w + (QuadraticAlgebra.omega : SplitComplex ℝ) • K.paracomplexify x w) :=
  (paracomplexProjPos_apply (K.toLinearStructure x) w).trans (halfSplit_smul _)

lemma projZeroOne_apply (K : AlmostParacomplexStructure I M) (x : M)
    (w : ParacomplexTangentFiber I M x) :
    K.projZeroOne x w =
      (1 / 2 : ℝ) • (w - (QuadraticAlgebra.omega : SplitComplex ℝ) • K.paracomplexify x w) :=
  (paracomplexProjNeg_apply (K.toLinearStructure x) w).trans (halfSplit_smul _)

/-- The $(1, 0)$ paracomplex tangent submodule $T^{1,0}_x M =
\{w \in T^{\mathfrak{A}}_x M \mid \mathfrak{K}_{\mathfrak{A}} w = \omega w\}$. -/
def tangentOneZero (K : AlmostParacomplexStructure I M) (x : M) :
    Submodule (SplitComplex ℝ) (ParacomplexTangentFiber I M x) :=
  paracomplexEigPos (K.toLinearStructure x)

/-- The $(0, 1)$ paracomplex tangent submodule $T^{0,1}_x M =
\{w \in T^{\mathfrak{A}}_x M \mid \mathfrak{K}_{\mathfrak{A}} w = -\omega w\}$. -/
def tangentZeroOne (K : AlmostParacomplexStructure I M) (x : M) :
    Submodule (SplitComplex ℝ) (ParacomplexTangentFiber I M x) :=
  paracomplexEigNeg (K.toLinearStructure x)

lemma mem_tangentOneZero_iff (K : AlmostParacomplexStructure I M) (x : M)
    (w : ParacomplexTangentFiber I M x) :
    w ∈ K.tangentOneZero x ↔
      K.paracomplexify x w = (QuadraticAlgebra.omega : SplitComplex ℝ) • w :=
  mem_paracomplexEigPos_iff (K.toLinearStructure x) w

lemma mem_tangentZeroOne_iff (K : AlmostParacomplexStructure I M) (x : M)
    (w : ParacomplexTangentFiber I M x) :
    w ∈ K.tangentZeroOne x ↔
      K.paracomplexify x w = -((QuadraticAlgebra.omega : SplitComplex ℝ) • w) := by
  rw [tangentZeroOne, paracomplexEigNeg_def, LinearMap.mem_ker, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg]; rfl

lemma projOneZero_add_projZeroOne_apply (K : AlmostParacomplexStructure I M) (x : M)
    (w : ParacomplexTangentFiber I M x) :
    K.projOneZero x w + K.projZeroOne x w = w :=
  paracomplexProjPos_add_paracomplexProjNeg (K.toLinearStructure x) w

lemma paracomplexify_projOneZero (K : AlmostParacomplexStructure I M) (x : M)
    (w : ParacomplexTangentFiber I M x) :
    K.paracomplexify x (K.projOneZero x w) =
      (QuadraticAlgebra.omega : SplitComplex ℝ) • K.projOneZero x w :=
  (mem_tangentOneZero_iff K x _).mp
    (paracomplexProjPos_mem_paracomplexEigPos (K.toLinearStructure x) w)

lemma paracomplexify_projZeroOne (K : AlmostParacomplexStructure I M) (x : M)
    (w : ParacomplexTangentFiber I M x) :
    K.paracomplexify x (K.projZeroOne x w) =
      -((QuadraticAlgebra.omega : SplitComplex ℝ) • K.projZeroOne x w) :=
  (mem_tangentZeroOne_iff K x _).mp
    (paracomplexProjNeg_mem_paracomplexEigNeg (K.toLinearStructure x) w)

lemma projOneZero_mem_tangentOneZero (K : AlmostParacomplexStructure I M) (x : M)
    (w : ParacomplexTangentFiber I M x) :
    K.projOneZero x w ∈ K.tangentOneZero x :=
  paracomplexProjPos_mem_paracomplexEigPos (K.toLinearStructure x) w

lemma projZeroOne_mem_tangentZeroOne (K : AlmostParacomplexStructure I M) (x : M)
    (w : ParacomplexTangentFiber I M x) :
    K.projZeroOne x w ∈ K.tangentZeroOne x :=
  paracomplexProjNeg_mem_paracomplexEigNeg (K.toLinearStructure x) w

lemma projOneZero_eq_self_of_mem_tangentOneZero (K : AlmostParacomplexStructure I M) (x : M)
    {w : ParacomplexTangentFiber I M x} (hw : w ∈ K.tangentOneZero x) :
    K.projOneZero x w = w :=
  paracomplexProjPos_eq_self_of_mem_paracomplexEigPos (K.toLinearStructure x) hw

lemma projZeroOne_eq_self_of_mem_tangentZeroOne (K : AlmostParacomplexStructure I M) (x : M)
    {w : ParacomplexTangentFiber I M x} (hw : w ∈ K.tangentZeroOne x) :
    K.projZeroOne x w = w :=
  paracomplexProjNeg_eq_self_of_mem_paracomplexEigNeg (K.toLinearStructure x) hw

/-- **Canonical $\pm\omega$-eigenspace decomposition** of the paracomplexified tangent fiber:
$T^{\mathfrak{A}}_x M = T^{1,0}_x M \oplus T^{0,1}_x M$ as a direct sum of
$\mathrm{SplitComplex}\,\mathbb{R}$-submodules. -/
theorem isCompl_tangentOneZero_tangentZeroOne (K : AlmostParacomplexStructure I M) (x : M) :
    IsCompl (K.tangentOneZero x) (K.tangentZeroOne x) :=
  isCompl_iff.mpr
    ⟨disjoint_paracomplexEigPos_paracomplexEigNeg (K.toLinearStructure x),
      codisjoint_iff.mpr (paracomplexEigPos_sup_paracomplexEigNeg (K.toLinearStructure x))⟩

end AlmostParacomplexStructure

end ParacomplexifiedFiber

/-! ### 4. Canonical Product Paracomplex Structure and Local Adapted Frame on `M × M` -/

section ProductParacomplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- The **canonical product paracomplex structure** on $M \times M$, acting at $(x, y)$ by
$\mathfrak{K}_{(x,y)}(u, v) = (u, -v)$ on $T_x M \oplus T_y M$, with $+1$-eigenbundle
$T_x M \oplus 0$ and $-1$-eigenbundle $0 \oplus T_y M$. -/
def prodParacomplexStructure (I : ModelWithCorners ℝ E H) (M : Type*)
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] :
    AlmostParacomplexStructure (I.prod I) (M × M) where
  toEndomorphism p :=
    (tangentSpaceProdEquiv p).symm.toContinuousLinearMap ∘L
      (((ContinuousLinearMap.id ℝ (TangentSpace I p.1)).prodMap
          (-ContinuousLinearMap.id ℝ (TangentSpace I p.2))) ∘L
        (tangentSpaceProdEquiv p).toContinuousLinearMap)
  contMDiff_toEndomorphism := by
    intro p₀
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    let c : (E × E) →L[ℝ] (E × E) :=
      (ContinuousLinearMap.fst ℝ E E).prod (-ContinuousLinearMap.snd ℝ E E)
    refine (contMDiffAt_const (c := c)).congr_of_eventuallyEq ?_
    let e_prod := trivializationAt (E × E) (TangentSpace (I.prod I)) p₀
    let e₁ := trivializationAt E (TangentSpace I) p₀.1
    let e₂ := trivializationAt E (TangentSpace I) p₀.2
    have hnhds : ∀ᶠ q : M × M in 𝓝 p₀,
        q ∈ e_prod.baseSet ∧ q.1 ∈ e₁.baseSet ∧ q.2 ∈ e₂.baseSet :=
      Filter.eventually_and.mpr
        ⟨e_prod.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ p₀),
          Filter.eventually_and.mpr
            ⟨continuous_fst.continuousAt.preimage_mem_nhds
              (e₁.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ p₀.1)),
              continuous_snd.continuousAt.preimage_mem_nhds
                (e₂.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ p₀.2))⟩⟩
    filter_upwards [hnhds] with q ⟨hq, _hq₁, _hq₂⟩
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    have hsymm := tangentSpaceProdEquiv_symmL_trivializationAt (I := I) (J := I) (p := p₀)
      (q := q) hq (u, v)
    have hsymm' := tangentSpaceProdEquiv_symmL_trivializationAt (I := I) (J := I) (p := p₀)
      (q := q) hq (u, -v)
    have hvec :
        ((tangentSpaceProdEquiv q).symm
          (((ContinuousLinearMap.id ℝ (TangentSpace I q.1)).prodMap
              (-ContinuousLinearMap.id ℝ (TangentSpace I q.2)))
            (tangentSpaceProdEquiv q (e_prod.symmL ℝ q (u, v))))) =
          e_prod.symmL ℝ q (u, -v) := by
      apply (tangentSpaceProdEquiv q).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, hsymm, hsymm']
      ext <;> simp [Prod.map]
    change (e_prod.continuousLinearMapAt ℝ q)
        ((tangentSpaceProdEquiv q).symm
          (((ContinuousLinearMap.id ℝ (TangentSpace I q.1)).prodMap
              (-ContinuousLinearMap.id ℝ (TangentSpace I q.2)))
            (tangentSpaceProdEquiv q (e_prod.symmL ℝ q (u, v))))) =
      c (u, v)
    rw [hvec, e_prod.continuousLinearMapAt_symmL hq (u, -v)]
    ext <;> simp [c]
  comp_self p := by
    ext v
    have h1 : tangentSpaceProdEquiv p
        ((tangentSpaceProdEquiv p).symm
          (((ContinuousLinearMap.id ℝ (TangentSpace I p.1)).prodMap
              (-ContinuousLinearMap.id ℝ (TangentSpace I p.2)))
            (tangentSpaceProdEquiv p v))) =
        ((ContinuousLinearMap.id ℝ (TangentSpace I p.1)).prodMap
            (-ContinuousLinearMap.id ℝ (TangentSpace I p.2)))
          (tangentSpaceProdEquiv p v) :=
      ContinuousLinearEquiv.apply_symm_apply (tangentSpaceProdEquiv p) _
    apply (tangentSpaceProdEquiv p).injective
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe]
    rw [ContinuousLinearEquiv.apply_symm_apply, h1]
    rcases v with ⟨a, b⟩
    ext <;> simp [Prod.map]
  finrank_eigenspace_eq p := by
    let T : TangentSpace (I.prod I) p →L[ℝ] TangentSpace (I.prod I) p :=
      (tangentSpaceProdEquiv p).symm.toContinuousLinearMap ∘L
        (((ContinuousLinearMap.id ℝ (TangentSpace I p.1)).prodMap
            (-ContinuousLinearMap.id ℝ (TangentSpace I p.2))) ∘L
          (tangentSpaceProdEquiv p).toContinuousLinearMap)
    have hT (v : TangentSpace (I.prod I) p) :
        tangentSpaceProdEquiv p (T v) =
          ((tangentSpaceProdEquiv p v).1, -(tangentSpaceProdEquiv p v).2) := by
      dsimp only [T]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      refine (ContinuousLinearEquiv.apply_symm_apply (tangentSpaceProdEquiv p) _).trans ?_
      rcases v with ⟨a, b⟩
      ext <;> simp [Prod.map]
    let ePos : TangentSpace I p.1 ≃ₗ[ℝ] LinearMap.ker (T.toLinearMap - LinearMap.id) :=
      { toFun := fun u ↦
          ⟨(tangentSpaceProdEquiv p).symm (u, 0), by
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
            apply (tangentSpaceProdEquiv p).injective
            change tangentSpaceProdEquiv p (T ((tangentSpaceProdEquiv p).symm (u, 0))) =
              tangentSpaceProdEquiv p ((tangentSpaceProdEquiv p).symm (u, 0))
            rw [hT, ContinuousLinearEquiv.apply_symm_apply]
            simp⟩
        invFun := fun w ↦ (tangentSpaceProdEquiv p w.1).1
        map_add' := fun u₁ u₂ ↦ by
          apply Subtype.ext
          change (tangentSpaceProdEquiv p).symm (u₁ + u₂, 0) =
            (tangentSpaceProdEquiv p).symm (u₁, 0) + (tangentSpaceProdEquiv p).symm (u₂, 0)
          rw [← map_add]
          congr 1
          simp
        map_smul' := fun r u ↦ by
          apply Subtype.ext
          change (tangentSpaceProdEquiv p).symm (r • u, 0) =
            r • (tangentSpaceProdEquiv p).symm (u, 0)
          rw [← map_smul]
          congr 1
          simp
        left_inv := fun u ↦ by
          dsimp only
          rw [ContinuousLinearEquiv.apply_symm_apply]
        right_inv := fun w ↦ by
          apply Subtype.ext
          dsimp only
          apply (tangentSpaceProdEquiv p).injective
          rw [ContinuousLinearEquiv.apply_symm_apply]
          have hw : T w.1 = w.1 := by
            have hk := w.2
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hk
            exact hk
          have hTw := congrArg (tangentSpaceProdEquiv p) hw
          rw [hT] at hTw
          have h2 : (tangentSpaceProdEquiv p w.1).2 = 0 := by
            have hsnd := congrArg Prod.snd hTw
            dsimp only at hsnd
            have hsum : (2 : ℝ) • (tangentSpaceProdEquiv p w.1).2 = 0 := by
              rw [two_smul]
              conv_lhs => lhs; rw [← hsnd]
              simp only [neg_add_cancel]
            exact (smul_eq_zero.mp hsum).resolve_left two_ne_zero
          ext
          · rfl
          · exact h2.symm }
    let eNeg : TangentSpace I p.2 ≃ₗ[ℝ] LinearMap.ker (T.toLinearMap + LinearMap.id) :=
      { toFun := fun v ↦
          ⟨(tangentSpaceProdEquiv p).symm (0, v), by
            rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg]
            apply (tangentSpaceProdEquiv p).injective
            change tangentSpaceProdEquiv p (T ((tangentSpaceProdEquiv p).symm (0, v))) =
              tangentSpaceProdEquiv p (-((tangentSpaceProdEquiv p).symm (0, v)))
            rw [hT, map_neg, ContinuousLinearEquiv.apply_symm_apply]
            simp⟩
        invFun := fun w ↦ (tangentSpaceProdEquiv p w.1).2
        map_add' := fun v₁ v₂ ↦ by
          apply Subtype.ext
          change (tangentSpaceProdEquiv p).symm (0, v₁ + v₂) =
            (tangentSpaceProdEquiv p).symm (0, v₁) + (tangentSpaceProdEquiv p).symm (0, v₂)
          rw [← map_add]
          congr 1
          simp
        map_smul' := fun r v ↦ by
          apply Subtype.ext
          change (tangentSpaceProdEquiv p).symm (0, r • v) =
            r • (tangentSpaceProdEquiv p).symm (0, v)
          rw [← map_smul]
          congr 1
          simp
        left_inv := fun v ↦ by
          dsimp only
          rw [ContinuousLinearEquiv.apply_symm_apply]
        right_inv := fun w ↦ by
          apply Subtype.ext
          dsimp only
          apply (tangentSpaceProdEquiv p).injective
          rw [ContinuousLinearEquiv.apply_symm_apply]
          have hw : T w.1 = -w.1 := by
            have hk := w.2
            rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
              add_eq_zero_iff_eq_neg] at hk
            exact hk
          have hTw := congrArg (tangentSpaceProdEquiv p) hw
          rw [hT, map_neg] at hTw
          have h1 : (tangentSpaceProdEquiv p w.1).1 = 0 := by
            have hfst := congrArg Prod.fst hTw
            dsimp only at hfst
            have hsum : (2 : ℝ) • (tangentSpaceProdEquiv p w.1).1 = 0 := by
              rw [two_smul]
              conv_lhs => rhs; rw [hfst]
              simp only [Prod.fst_neg, add_neg_cancel]
            exact (smul_eq_zero.mp hsum).resolve_left two_ne_zero
          ext
          · exact h1.symm
          · rfl }
    change Module.finrank ℝ (LinearMap.ker (T.toLinearMap - LinearMap.id)) =
      Module.finrank ℝ (LinearMap.ker (T.toLinearMap + LinearMap.id))
    rw [← ePos.finrank_eq, ← eNeg.finrank_eq]
    rfl

/-- Evaluation of `prodParacomplexStructure I M` under `tangentSpaceProdEquiv`:
$\mathfrak{K}_{(x,y)}(u, v) = (u, -v)$. -/
@[grind =]
theorem prodParacomplexStructure_apply {I : ModelWithCorners ℝ E H} {M : Type*}
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (p : M × M) (v : TangentSpace (I.prod I) p) :
    tangentSpaceProdEquiv p (prodParacomplexStructure I M p v) =
      ((tangentSpaceProdEquiv p v).1, -((tangentSpaceProdEquiv p v).2)) := by
  dsimp only [prodParacomplexStructure]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  refine (ContinuousLinearEquiv.apply_symm_apply (tangentSpaceProdEquiv p) _).trans ?_
  rcases v with ⟨a, b⟩
  ext <;> simp [Prod.map]

/-- Canonical $(1, 0)$ paracomplexified tangent lift $e_+ \otimes (u, 0) =
\frac{1}{2}(1 \otimes (u, 0) + \omega (1 \otimes (u, 0)))$ in $T^{1,0}_{(x,y)}(M \times M)$
associated to $u \in T_x M$. -/
def adaptedFramePlus (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M]
    (x y : M) (u : TangentSpace I x) :
    ParacomplexTangentFiber (I.prod I) (M × M) (x, y) :=
  (1 / 2 : ℝ) •
    ((1 : SplitComplex ℝ) ⊗ₜ[ℝ] ((tangentSpaceProdEquiv (x, y)).symm (u, 0)) +
      (QuadraticAlgebra.omega : SplitComplex ℝ) •
        ((1 : SplitComplex ℝ) ⊗ₜ[ℝ] ((tangentSpaceProdEquiv (x, y)).symm (u, 0))))

/-- Canonical $(0, 1)$ paracomplexified tangent lift $e_+ \otimes (0, v) =
\frac{1}{2}(1 \otimes (0, v) + \omega (1 \otimes (0, v)))$ in $T^{0,1}_{(x,y)}(M \times M)$
associated to $v \in T_y M$. -/
def adaptedFrameMinus (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M]
    (x y : M) (v : TangentSpace I y) :
    ParacomplexTangentFiber (I.prod I) (M × M) (x, y) :=
  (1 / 2 : ℝ) •
    ((1 : SplitComplex ℝ) ⊗ₜ[ℝ] ((tangentSpaceProdEquiv (x, y)).symm (0, v)) +
      (QuadraticAlgebra.omega : SplitComplex ℝ) •
        ((1 : SplitComplex ℝ) ⊗ₜ[ℝ] ((tangentSpaceProdEquiv (x, y)).symm (0, v))))

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

lemma adaptedFramePlus_def (x y : M) (u : TangentSpace I x) :
    adaptedFramePlus I M x y u =
      (1 / 2 : ℝ) •
        ((1 : SplitComplex ℝ) ⊗ₜ[ℝ] ((tangentSpaceProdEquiv (x, y)).symm (u, 0)) +
          (QuadraticAlgebra.omega : SplitComplex ℝ) •
            ((1 : SplitComplex ℝ) ⊗ₜ[ℝ] ((tangentSpaceProdEquiv (x, y)).symm (u, 0)))) := by
  rfl

lemma adaptedFrameMinus_def (x y : M) (v : TangentSpace I y) :
    adaptedFrameMinus I M x y v =
      (1 / 2 : ℝ) •
        ((1 : SplitComplex ℝ) ⊗ₜ[ℝ] ((tangentSpaceProdEquiv (x, y)).symm (0, v)) +
          (QuadraticAlgebra.omega : SplitComplex ℝ) •
            ((1 : SplitComplex ℝ) ⊗ₜ[ℝ] ((tangentSpaceProdEquiv (x, y)).symm (0, v)))) := by
  rfl

/-- `adaptedFramePlus` equals the tensor product $e_+ \otimes (u, 0)$. -/
theorem adaptedFramePlus_eq_tmul_ePlus (x y : M) (u : TangentSpace I x) :
    adaptedFramePlus I M x y u =
      SplitComplex.ePlus ⊗ₜ[ℝ] ((tangentSpaceProdEquiv (x, y)).symm (u, 0)) := by
  rw [adaptedFramePlus_def, TensorProduct.smul_tmul', ← TensorProduct.add_tmul,
    TensorProduct.smul_tmul', SplitComplex.ePlus_def, invOf_eq_inv]
  congr 1
  ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- `adaptedFrameMinus` equals the tensor product $e_+ \otimes (0, v)$. -/
theorem adaptedFrameMinus_eq_tmul_ePlus (x y : M) (v : TangentSpace I y) :
    adaptedFrameMinus I M x y v =
      SplitComplex.ePlus ⊗ₜ[ℝ] ((tangentSpaceProdEquiv (x, y)).symm (0, v)) := by
  rw [adaptedFrameMinus_def, TensorProduct.smul_tmul', ← TensorProduct.add_tmul,
    TensorProduct.smul_tmul', SplitComplex.ePlus_def, invOf_eq_inv]
  congr 1
  ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- For every $u \in T_x M$, `adaptedFramePlus I M x y u` lies in the $(1, 0)$-eigenbundle
$T^{1,0}_{(x,y)}(M \times M)$ of `prodParacomplexStructure I M`. -/
theorem adaptedFramePlus_mem_tangentOneZero [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    (x y : M) (u : TangentSpace I x) :
    adaptedFramePlus I M x y u ∈
      (prodParacomplexStructure I M).tangentOneZero (x, y) := by
  rw [AlmostParacomplexStructure.mem_tangentOneZero_iff, adaptedFramePlus_eq_tmul_ePlus,
    AlmostParacomplexStructure.paracomplexify_tmul]
  have h1 : prodParacomplexStructure I M (x, y) ((tangentSpaceProdEquiv (x, y)).symm (u, 0)) =
      (tangentSpaceProdEquiv (x, y)).symm (u, 0) := by
    apply (tangentSpaceProdEquiv (x, y)).injective
    rw [prodParacomplexStructure_apply]
    simp
  rw [h1, TensorProduct.smul_tmul']
  congr 1
  ext <;> simp [SplitComplex.re_ePlus, SplitComplex.im_ePlus, invOf_eq_inv]

/-- For every $v \in T_y M$, `adaptedFrameMinus I M x y v` lies in the $(0, 1)$-eigenbundle
$T^{0,1}_{(x,y)}(M \times M)$ of `prodParacomplexStructure I M`. -/
theorem adaptedFrameMinus_mem_tangentZeroOne [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    (x y : M) (v : TangentSpace I y) :
    adaptedFrameMinus I M x y v ∈
      (prodParacomplexStructure I M).tangentZeroOne (x, y) := by
  rw [AlmostParacomplexStructure.mem_tangentZeroOne_iff, adaptedFrameMinus_eq_tmul_ePlus,
    AlmostParacomplexStructure.paracomplexify_tmul]
  have h1 : prodParacomplexStructure I M (x, y) ((tangentSpaceProdEquiv (x, y)).symm (0, v)) =
      -((tangentSpaceProdEquiv (x, y)).symm (0, v)) := by
    apply (tangentSpaceProdEquiv (x, y)).injective
    rw [prodParacomplexStructure_apply]
    simp
  rw [h1, TensorProduct.tmul_neg, TensorProduct.smul_tmul', ← TensorProduct.neg_tmul]
  congr 1
  ext <;> simp [SplitComplex.re_ePlus, SplitComplex.im_ePlus, invOf_eq_inv]

/-- Positive witness on `ℝ × ℝ`: `prodParacomplexStructure 𝓘(ℝ, ℝ) ℝ` is traceless, balanced,
never equals `±id`, and satisfies `dim T_{(0,0)}(ℝ × ℝ) = 2 * dim T^+_{(0,0)}(ℝ × ℝ)`. -/
private theorem almostParacomplex_prod_real_witness :
    let K := prodParacomplexStructure 𝓘(ℝ, ℝ) ℝ
    let p₀ : ℝ × ℝ := (0, 0)
    LinearMap.trace ℝ (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) p₀) (K p₀).toLinearMap = 0 ∧
      (K.toLinearStructure p₀).IsBalanced ∧
      K p₀ ≠ ContinuousLinearMap.id ℝ _ ∧
      K p₀ ≠ -ContinuousLinearMap.id ℝ _ ∧
      Module.finrank ℝ (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) p₀) =
        2 * Module.finrank ℝ (K.plusEigenSubmodule p₀) := by
  let K := prodParacomplexStructure 𝓘(ℝ, ℝ) ℝ
  let p₀ : ℝ × ℝ := (0, 0)
  exact ⟨K.trace_toLinearMap_eq_zero p₀, K.isBalanced_toLinearStructure p₀,
    K.toEndomorphism_ne_id p₀, K.toEndomorphism_ne_neg_id p₀,
    K.finrank_tangentSpace_eq_two_mul p₀⟩

/-- Negative sharpness witness: the odd-dimensional manifold `ℝ` admits no almost paracomplex
structure. -/
private theorem not_exists_almostParacomplex_real_witness :
    IsEmpty (AlmostParacomplexStructure 𝓘(ℝ, ℝ) ℝ) := by
  refine ⟨fun K ↦ ?_⟩
  have heven : Even (Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) :=
    K.even_finrank_tangentSpace 0
  have h1 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = 1 := by
    change Module.finrank ℝ ℝ = 1
    exact Module.finrank_self ℝ
  rw [h1] at heven
  exact Nat.not_even_one heven

end ProductParacomplex

end PaperLib.Paracomplex
