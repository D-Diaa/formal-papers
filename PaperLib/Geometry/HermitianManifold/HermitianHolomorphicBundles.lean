/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.ChernConnection
public import PaperLib.Geometry.ComplexGeometricAnalysis.SlopeStability.HermitianEinstein
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.RestrictScalars

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.VectorBundle.RestrictScalars

/-!
# Hermitian Holomorphic Vector Bundles and the Canonical Chern Connection

Under standard Lean axioms, this module develops the sesquilinear Hermitian bundle pairing and the
canonical smooth Chern connection of finite-rank smooth Hermitian holomorphic vector bundles over
smooth complex manifolds modelled without boundary on a complex normed space `E`:

1. **Sesquilinear bundle pairing, Wirtinger identity, and uniqueness**: explicit sesquilinear
   Hermitian pairing `hermitianInner`, algebraic/positivity/nondegeneracy laws, smoothness on `C^n`
   sections, Wirtinger formula `wirtinger_oneZeroPart_of_isBundleChernConnection`, uniqueness
   `eq_of_isBundleChernConnection` on differentiable sections, and the complex Leibniz rule
   `leibniz_complex_of_isComplexConnection`.
2. **Existence, smoothness, and local holomorphic Gram-matrix formulas**: Hermitian Gram matrix
   `holomorphicFrameGramMatrix` (Hermitian symmetry, strict positive definiteness, entrywise
   smoothness of `H` and `H⁻¹`), explicit construction of `chernConnection`, proof of
   `isBundleChernConnection_chernConnection`, smooth covariant derivative instance
   `instContMDiffCovariantDerivativeChernConnection`, and local holomorphic frame Gram-matrix
   equations `∂ H = H * θ` (`delHolomorphicFrameGramMatrix_eq_mul`) and `θ = H⁻¹ * ∂ H`
   (`holomorphicFrameConnectionForm_matrix_eq_inv_mul`).

## Main declarations

- `HermitianManifold.hermitianInner`,
  `HermitianManifold.wirtinger_oneZeroPart_of_isBundleChernConnection`,
  `HermitianManifold.eq_of_isBundleChernConnection`,
  `HermitianManifold.leibniz_complex_of_isComplexConnection`
- `HermitianManifold.holomorphicFrameGramMatrix`,
  `HermitianManifold.posDef_holomorphicFrameGramMatrix`,
  `HermitianManifold.delHolomorphicFrameGramMatrix`, `HermitianManifold.chernConnection`
- `HermitianManifold.isBundleChernConnection_chernConnection`,
  `HermitianManifold.instContMDiffCovariantDerivativeChernConnection`,
  `HermitianManifold.delHolomorphicFrameGramMatrix_eq_mul`,
  `HermitianManifold.holomorphicFrameConnectionForm_matrix_eq_inv_mul`
-/

public section
noncomputable section

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Module Set TauCeti VectorField
open scoped ComplexConjugate ContDiff InnerProductSpace Manifold Matrix
open scoped TauCeti.ComplexManifold Topology

open SmoothAlmostComplexStructure

namespace HermitianManifold

/-! ### 1. Sesquilinear Bundle Pairing, Wirtinger Identity, and Uniqueness -/

section HermitianPairing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- The complex sesquilinear Hermitian pairing on the fiber `V x` induced by a smooth
`i`-invariant real bundle metric `(h, hI)`, conjugate-linear in the first slot and `ℂ`-linear in
the second: `⟨u, w⟩_h = h(u, w) + i h(i • u, w)`. -/
def hermitianInner (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (_hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u w : V x) : ℂ :=
  (h.inner x u w : ℂ) + Complex.I * (h.inner x (Complex.I • u) w : ℂ)

/-- Definitional formula for `HermitianManifold.hermitianInner`. -/
theorem hermitianInner_def (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w) :
    hermitianInner h hI =
      fun x u w ↦ (h.inner x u w : ℂ) + Complex.I * (h.inner x (Complex.I • u) w : ℂ) := by rfl

/-- Pointwise evaluation of `HermitianManifold.hermitianInner`. -/
@[grind =]
theorem hermitianInner_apply (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u w : V x) :
    hermitianInner h hI x u w =
      (h.inner x u w : ℂ) + Complex.I * (h.inner x (Complex.I • u) w : ℂ) := by rfl

private theorem inner_smul_I_right (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u w : V x) :
    h.inner x u (Complex.I • w) = -h.inner x (Complex.I • u) w := by
  rw [← hI x u (Complex.I • w), smul_smul, Complex.I_mul_I, neg_one_smul]; simp

/-- Additivity of `hermitianInner` in its first argument. -/
theorem hermitianInner_add_left (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u₁ u₂ w : V x) :
    hermitianInner h hI x (u₁ + u₂) w =
      hermitianInner h hI x u₁ w + hermitianInner h hI x u₂ w := by
  simp only [hermitianInner_apply, smul_add, map_add, add_apply]; push_cast; ring

/-- Additivity of `hermitianInner` in its second argument. -/
theorem hermitianInner_add_right (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u w₁ w₂ : V x) :
    hermitianInner h hI x u (w₁ + w₂) =
      hermitianInner h hI x u w₁ + hermitianInner h hI x u w₂ := by
  simp only [hermitianInner_apply, map_add]; push_cast; ring

/-- Negation in the first argument of `hermitianInner`. -/
@[simp]
theorem hermitianInner_neg_left (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u w : V x) :
    hermitianInner h hI x (-u) w = -hermitianInner h hI x u w := by
  simp only [hermitianInner_apply, smul_neg, map_neg, _root_.neg_apply, Complex.ofReal_neg]; ring

/-- Negation in the second argument of `hermitianInner`. -/
@[simp]
theorem hermitianInner_neg_right (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u w : V x) :
    hermitianInner h hI x u (-w) = -hermitianInner h hI x u w := by
  simp only [hermitianInner_apply, map_neg, Complex.ofReal_neg]; ring

/-- Subtraction in the first argument of `hermitianInner`. -/
theorem hermitianInner_sub_left (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u₁ u₂ w : V x) :
    hermitianInner h hI x (u₁ - u₂) w =
      hermitianInner h hI x u₁ w - hermitianInner h hI x u₂ w := by
  rw [sub_eq_add_neg, hermitianInner_add_left, hermitianInner_neg_left, ← sub_eq_add_neg]

/-- Subtraction in the second argument of `hermitianInner`. -/
theorem hermitianInner_sub_right (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u w₁ w₂ : V x) :
    hermitianInner h hI x u (w₁ - w₂) =
      hermitianInner h hI x u w₁ - hermitianInner h hI x u w₂ := by
  rw [sub_eq_add_neg, hermitianInner_add_right, hermitianInner_neg_right, ← sub_eq_add_neg]

/-- Zero in the first argument of `hermitianInner`. -/
@[simp]
theorem hermitianInner_zero_left (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (w : V x) :
    hermitianInner h hI x 0 w = 0 := by simp [hermitianInner_apply]

/-- Zero in the second argument of `hermitianInner`. -/
@[simp]
theorem hermitianInner_zero_right (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u : V x) :
    hermitianInner h hI x u 0 = 0 := by simp [hermitianInner_apply]

/-- Finite-sum linearity of `hermitianInner` in its first argument. -/
theorem hermitianInner_sum_left {ι : Type*} (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (S : Finset ι) (f : ι → V x) (w : V x) :
    hermitianInner h hI x (∑ i ∈ S, f i) w = ∑ i ∈ S, hermitianInner h hI x (f i) w := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [Finset.sum_insert hi, hermitianInner_add_left, ih, Finset.sum_insert hi]

/-- Finite-sum linearity of `hermitianInner` in its second argument. -/
theorem hermitianInner_sum_right {ι : Type*} (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u : V x) (S : Finset ι) (f : ι → V x) :
    hermitianInner h hI x u (∑ j ∈ S, f j) = ∑ j ∈ S, hermitianInner h hI x u (f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, hermitianInner_add_right, ih, Finset.sum_insert hj]

/-- The real part of `hermitianInner h hI x u w` recovers the real metric `h.inner x u w`. -/
@[simp]
theorem hermitianInner_re (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u w : V x) :
    (hermitianInner h hI x u w).re = h.inner x u w := by simp [hermitianInner_apply]

/-- On the diagonal, `hermitianInner h hI x u u` equals `(h.inner x u u : ℂ)`. -/
theorem hermitianInner_self (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u : V x) :
    hermitianInner h hI x u u = (h.inner x u u : ℂ) := by
  have hskew : h.inner x (Complex.I • u) u = 0 := by
    have h1 := inner_smul_I_right h hI x u u; rw [h.symm x u (Complex.I • u)] at h1; linarith
  simp [hermitianInner_apply, hskew]

/-- `hermitianInner h hI x u u = 0` if and only if `u = 0`. -/
@[simp]
theorem hermitianInner_self_eq_zero (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u : V x) :
    hermitianInner h hI x u u = 0 ↔ u = 0 := by
  rw [hermitianInner_self, Complex.ofReal_eq_zero]
  exact ⟨fun hu ↦ by_contra fun hne ↦ (h.pos x u hne).ne' hu, fun hu ↦ by simp [hu]⟩

/-- Nondegeneracy of `hermitianInner` in the second slot. -/
theorem ext_hermitianInner_left (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    {x : M} {w₁ w₂ : V x}
    (heq : ∀ u : V x, hermitianInner h hI x u w₁ = hermitianInner h hI x u w₂) : w₁ = w₂ := by
  have h0 : hermitianInner h hI x (w₁ - w₂) (w₁ - w₂) = 0 := by
    rw [hermitianInner_sub_right, heq (w₁ - w₂), sub_self]
  exact sub_eq_zero.mp ((hermitianInner_self_eq_zero h hI x (w₁ - w₂)).mp h0)

/-- Nondegeneracy of `hermitianInner` in the first slot. -/
theorem ext_hermitianInner_right (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    {x : M} {u₁ u₂ : V x}
    (heq : ∀ w : V x, hermitianInner h hI x u₁ w = hermitianInner h hI x u₂ w) : u₁ = u₂ := by
  have h0 : hermitianInner h hI x (u₁ - u₂) (u₁ - u₂) = 0 := by
    rw [hermitianInner_sub_left, heq (u₁ - u₂), sub_self]
  exact sub_eq_zero.mp ((hermitianInner_self_eq_zero h hI x (u₁ - u₂)).mp h0)

/-- Conjugate symmetry of `hermitianInner`. -/
theorem hermitianInner_conj_symm (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u w : V x) :
    conj (hermitianInner h hI x w u) = hermitianInner h hI x u w := by
  rw [hermitianInner_apply, hermitianInner_apply, h.symm x w u, h.symm x (Complex.I • w) u,
    inner_smul_I_right h hI x u w]
  simp only [map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

section ScalarTower

variable [∀ x, IsScalarTower ℝ ℂ (V x)]

/-- Conjugate-linearity of `hermitianInner` in its first argument. -/
theorem hermitianInner_smul_left (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (c : ℂ) (u w : V x) :
    hermitianInner h hI x (c • u) w = conj c * hermitianInner h hI x u w := by
  have hc : c • u = c.re • u + c.im • (Complex.I • u) := by
    rw [← algebraMap_smul ℂ c.re, ← algebraMap_smul ℂ c.im, Complex.coe_algebraMap, smul_smul,
      ← add_smul, Complex.re_add_im]
  have hconj : conj c = (c.re : ℂ) - Complex.I * (c.im : ℂ) := by
    conv_lhs => rw [← Complex.re_add_im c]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hc, hermitianInner_add_left, hconj]
  simp only [hermitianInner_apply, smul_comm Complex.I c.re, smul_comm Complex.I c.im,
    smul_smul Complex.I Complex.I, Complex.I_mul_I, neg_one_smul, smul_neg, map_smul, smul_apply,
    smul_eq_mul, map_neg, _root_.neg_apply, Complex.ofReal_mul, Complex.ofReal_neg]
  linear_combination ((h.inner x (Complex.I • u) w : ℂ) * (c.im : ℂ)) * Complex.I_mul_I

/-- Complex-linearity of `hermitianInner` in its second argument. -/
theorem hermitianInner_smul_right (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (c : ℂ) (u w : V x) :
    hermitianInner h hI x u (c • w) = c * hermitianInner h hI x u w := by
  rw [← hermitianInner_conj_symm h hI x u (c • w), hermitianInner_smul_left, map_mul,
    RingHomCompTriple.comp_apply, RingHom.id_apply, hermitianInner_conj_symm]

/-- `hermitianInner` agrees identically with the `InnerProductSpace ℂ` pairing constructed by
`Bundle.ContMDiffRiemannianMetric.complexInnerProductSpace`. -/
theorem inner_complexInnerProductSpace_eq_hermitianInner
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [VectorBundle ℂ F V]
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u w : V x) :
    (let _ : RiemannianBundle V := ⟨h.toRiemannianMetric⟩
     let _ := h.complexInnerProductSpace hI x
     inner ℂ u w) = hermitianInner h hI x u w :=
  h.complexInnerProductSpace_inner hI x u w

end ScalarTower

section RegularityAndUniqueness

/-- Differentiability at `x` of `y ↦ hermitianInner h hI y (s y) (t y)` for sections differentiable
at `x`. -/
theorem mdifferentiableAt_hermitianInner [VectorBundle ℂ F V]
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    {x : M} {s t : Π y : M, V y}
    (hs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% s) x)
    (ht : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% t) x) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun y ↦ hermitianInner h hI y (s y) (t y)) x := by
  have hreal {a b : Π y : M, V y}
      (ha : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% a) x)
      (hb : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% b) x) :
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y ↦ h.inner y (a y) (b y)) x := by
    have htot := MDifferentiableWithinAt.clm_bundle_apply₂ (F₁ := F) (F₂ := F) (F₃ := ℝ)
      (E₃ := Bundle.Trivial M ℝ) (b := id) (s := univ)
      ((h.contMDiff x).mdifferentiableAt (by simp)).mdifferentiableWithinAt
      ha.mdifferentiableWithinAt hb.mdifferentiableWithinAt
    exact mdifferentiableWithinAt_univ.mp ((mdifferentiableWithinAt_totalSpace ..).mp htot).2
  have hIs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% (Complex.I • s)) x :=
    hs.const_smul_section Complex.I
  have h1 := Complex.ofRealCLM.mdifferentiableAt.comp x (hreal hs ht)
  have h2 := (Complex.I • Complex.ofRealCLM).mdifferentiableAt.comp x (hreal hIs ht)
  refine (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  simp [hermitianInner_apply, smul_eq_mul]

variable [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)] [VectorBundle ℂ F V]

/-- Smoothness of `y ↦ hermitianInner h hI y (s y) (t y)` on a set `U` for `C^n` sections `s, t`. -/
theorem contMDiffOn_hermitianInner (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    {n : ℕ∞ω} {U : Set M} {s t : Π y : M, V y} (hn : n ≤ ∞)
    (hs : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) n (T% s) U)
    (ht : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) n (T% t) U) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) n (fun y ↦ hermitianInner h hI y (s y) (t y)) U := by
  have hreal {a b : Π y : M, V y}
      (ha : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) n (T% a) U)
      (hb : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) n (T% b) U) :
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n (fun y ↦ h.inner y (a y) (b y)) U := fun y hy ↦ by
    have htot := ContMDiffWithinAt.clm_bundle_apply₂ (F₁ := F) (F₂ := F) (F₃ := ℝ)
      (E₃ := Bundle.Trivial M ℝ) (b := id)
      ((h.contMDiff.of_le hn y).contMDiffWithinAt) (ha y hy) (hb y hy)
    exact (contMDiffWithinAt_totalSpace_iff.mp htot).2
  have hIs : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) n (T% (Complex.I • s)) U :=
    (((TauCeti.contMDiff_smulIEquiv_bundle (IB := 𝓘(ℝ, E)) (n := n) (G := F)
      (W := V)).contMDiffOn).clm_bundle_apply hs).congr fun y _ ↦
        congrArg (TotalSpace.mk' F y) (Complex.smulIEquiv_apply (s y)).symm
  have h1 := Complex.ofRealCLM.contMDiff.comp_contMDiffOn (hreal hs ht)
  have h2 := (Complex.I • Complex.ofRealCLM).contMDiff.comp_contMDiffOn (hreal hIs ht)
  exact (h1.add h2).congr fun y _ ↦ by simp [hermitianInner_apply, smul_eq_mul]

/-- Global smoothness of `y ↦ hermitianInner h hI y (s y) (t y)` for `C^n` sections `s, t`. -/
theorem contMDiff_hermitianInner (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    {n : ℕ∞ω} {s t : Π y : M, V y} (hn : n ≤ ∞)
    (hs : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) n (T% s))
    (ht : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) n (T% t)) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) n (fun y ↦ hermitianInner h hI y (s y) (t y)) := by
  rw [← contMDiffOn_univ]
  exact contMDiffOn_hermitianInner h hI hn hs.contMDiffOn ht.contMDiffOn

variable [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Characterization of `IsBundleChernConnection` directly in terms of `hermitianInner`. -/
theorem isBundleChernConnection_iff_hermitianInner
    {h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    {cov : CovariantDerivative 𝓘(ℝ, E) F V} :
    IsBundleChernConnection E F V h hI cov ↔
      cov.IsComplexConnection ∧
        (∀ ⦃x : M⦄ ⦃s t : Π y : M, V y⦄,
          MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% s) x →
          MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% t) x →
          ∀ v : TangentSpace 𝓘(ℝ, E) x,
            mvfderiv 𝓘(ℝ, E) (fun y ↦ hermitianInner h hI y (s y) (t y)) x v =
              hermitianInner h hI x (cov s x v) (t x) +
                hermitianInner h hI x (s x) (cov t x v)) ∧
        ∀ ⦃s : Π y : M, V y⦄ ⦃x : M⦄,
          MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% s) x →
          (ofComplexManifold E M).zeroOnePart (cov s x) = holomorphicDbar E F V s x := by
  simp only [isBundleChernConnection_iff, inner_complexInnerProductSpace_eq_hermitianInner]

/-- **Wirtinger identity for a bundle Chern connection**: on differentiable sections `s, t`, the
`(1, 0)`-part of `cov t x` is uniquely determined in `hermitianInner` by `∂ ⟨s, t⟩_h` and
`holomorphicDbar E F V s x`. -/
theorem wirtinger_oneZeroPart_of_isBundleChernConnection
    {h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    {cov : CovariantDerivative 𝓘(ℝ, E) F V}
    (hC : IsBundleChernConnection E F V h hI cov) {x : M} {s t : Π y : M, V y}
    (hs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% s) x)
    (ht : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% t) x)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    hermitianInner h hI x (s x) ((ofComplexManifold E M).oneZeroPart (cov t x) v) =
      (2 : ℂ)⁻¹ * (mvfderiv 𝓘(ℝ, E) (fun y ↦ hermitianInner h hI y (s y) (t y)) x v -
        Complex.I * mvfderiv 𝓘(ℝ, E) (fun y ↦ hermitianInner h hI y (s y) (t y)) x
          (ofComplexManifold E M x v)) -
      hermitianInner h hI x (holomorphicDbar E F V s x v) (t x) := by
  let J := ofComplexManifold E M
  have hdecomp (η : TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x) (w : TangentSpace 𝓘(ℝ, E) x) :
      η w = J.oneZeroPart η w + J.zeroOnePart η w := by
    simpa [add_apply] using (congrArg (fun L ↦ L w) (J.oneZeroPart_add_zeroOnePart η)).symm
  have h10 (η : TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x) :=
    (isOneZeroForm_iff.mp (J.isOneZeroForm_oneZeroPart η)) v
  have h01 (η : TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x) :=
    (isZeroOneForm_iff.mp (J.isZeroOneForm_zeroOnePart η)) v
  have hcompat := (isBundleChernConnection_iff_hermitianInner.mp hC).2.1
  have hv := hcompat hs ht v
  have hjv := hcompat hs ht (J x v)
  rw [hdecomp (cov s x) v, hdecomp (cov t x) v] at hv
  rw [hdecomp (cov s x) (J x v), hdecomp (cov t x) (J x v), h10, h01, h10, h01] at hjv
  change _ = (2 : ℂ)⁻¹ * (mvfderiv 𝓘(ℝ, E) (fun y ↦ hermitianInner h hI y (s y) (t y)) x v -
      Complex.I * mvfderiv 𝓘(ℝ, E) (fun y ↦ hermitianInner h hI y (s y) (t y)) x (J x v)) -
    hermitianInner h hI x (holomorphicDbar E F V s x v) (t x)
  rw [hv, hjv, ← hC.zeroOnePart_eq_holomorphicDbar hs]
  simp only [hermitianInner_add_left, hermitianInner_add_right, hermitianInner_neg_left,
    hermitianInner_neg_right, hermitianInner_smul_left, hermitianInner_smul_right, Complex.conj_I]
  linear_combination ((2 : ℂ)⁻¹ * (-hermitianInner h hI x (J.oneZeroPart (cov s x) v) (t x) +
    hermitianInner h hI x (J.zeroOnePart (cov s x) v) (t x) +
    hermitianInner h hI x (s x) (J.oneZeroPart (cov t x) v) -
    hermitianInner h hI x (s x) (J.zeroOnePart (cov t x) v))) * Complex.I_mul_I

/-- **Uniqueness of the Chern connection** of `(V, h, hI)` on every section differentiable
at `x`. -/
theorem eq_of_isBundleChernConnection
    {h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    {cov₁ cov₂ : CovariantDerivative 𝓘(ℝ, E) F V}
    (h₁ : IsBundleChernConnection E F V h hI cov₁)
    (h₂ : IsBundleChernConnection E F V h hI cov₂) {x : M} {s : Π y : M, V y}
    (hs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% s) x) :
    cov₁ s x = cov₂ s x := by
  let J := ofComplexManifold E M
  have h10 : J.oneZeroPart (cov₁ s x) = J.oneZeroPart (cov₂ s x) := by
    ext v; refine ext_hermitianInner_left h hI fun u ↦ ?_
    obtain ⟨t, ht, htx⟩ := FiberBundle.exists_mdifferentiableAt_section_apply_eq 𝓘(ℝ, E) F x u
    rw [← htx, wirtinger_oneZeroPart_of_isBundleChernConnection h₁ ht hs v,
      wirtinger_oneZeroPart_of_isBundleChernConnection h₂ ht hs v]
  rw [← J.oneZeroPart_add_zeroOnePart (cov₁ s x), ← J.oneZeroPart_add_zeroOnePart (cov₂ s x), h10,
    h₁.zeroOnePart_eq_holomorphicDbar hs, h₂.zeroOnePart_eq_holomorphicDbar hs]

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- **Complex Leibniz rule** for any complex connection `cov` on `V`: for `c : M → ℂ` and `s`
differentiable at `x`, `cov (c • s) x v = c x • cov s x v + mvfderiv 𝓘(ℝ, E) c x v • s x`. -/
theorem leibniz_complex_of_isComplexConnection
    {cov : CovariantDerivative 𝓘(ℝ, E) F V} (hℂ : cov.IsComplexConnection)
    {c : M → ℂ} {s : Π y : M, V y} {x : M}
    (hc : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) c x)
    (hs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% s) x)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    cov (c • s) x v = c x • cov s x v + mvfderiv 𝓘(ℝ, E) c x v • s x := by
  have hcre : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (Complex.reCLM ∘ c) x :=
    Complex.reCLM.mdifferentiableAt.comp x hc
  have hcim : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (Complex.imCLM ∘ c) x :=
    Complex.imCLM.mdifferentiableAt.comp x hc
  have hIs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% (Complex.I • s)) x :=
    hs.const_smul_section Complex.I
  have hsplit {y : M} (z : ℂ) (w : V y) : z.re • w + z.im • (Complex.I • w) = z • w := by
    rw [← algebraMap_smul ℂ z.re, ← algebraMap_smul ℂ z.im, Complex.coe_algebraMap, smul_smul,
      ← add_smul, Complex.re_add_im]
  have hsec : c • s = (Complex.reCLM ∘ c) • s + (Complex.imCLM ∘ c) • (Complex.I • s) :=
    funext fun y ↦ (hsplit (c y) (s y)).symm
  rw [hsec, cov.isCovariantDerivativeOnUniv.add (hcre.smul_section hs) (hcim.smul_section hIs),
    add_apply, cov.covariantDerivative_smul_section_apply hcre hs v,
    cov.covariantDerivative_smul_section_apply hcim hIs v, hℂ.complex_I_smul hs, smul_apply,
    Pi.smul_apply, Complex.reCLM.mvfderiv_comp_apply hc v, Complex.imCLM.mvfderiv_comp_apply hc v]
  dsimp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
  rw [← hsplit (c x) (cov s x v), ← hsplit (mvfderiv 𝓘(ℝ, E) c x v) (s x)]; abel

end RegularityAndUniqueness

end HermitianPairing

/-! ### 2. Canonical Chern Connection, Smoothness, and Local Holomorphic Gram-Matrix Formula -/

section ChernConnectionAndGram

open scoped ComplexOrder

private def complexSMulRightCLM {W : Type*} [AddCommGroup W] [Module ℂ W] [Module ℝ W]
    [IsScalarTower ℝ ℂ W] [TopologicalSpace W] [ContinuousSMul ℂ W] (w : W) : ℂ →L[ℝ] W :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight w).restrictScalars ℝ

@[simp]
private theorem complexSMulRightCLM_apply {W : Type*} [AddCommGroup W] [Module ℂ W] [Module ℝ W]
    [IsScalarTower ℝ ℂ W] [TopologicalSpace W] [ContinuousSMul ℂ W] (w : W) (z : ℂ) :
    complexSMulRightCLM w z = z • w := rfl

private theorem contMDiffOn_mul_complex
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {X : Type*} [TopologicalSpace X] [ChartedSpace HB X]
    {n : ℕ∞ω} {f g : X → ℂ} {s : Set X}
    (hf : ContMDiffOn IB 𝓘(ℝ, ℂ) n f s) (hg : ContMDiffOn IB 𝓘(ℝ, ℂ) n g s) :
    ContMDiffOn IB 𝓘(ℝ, ℂ) n (fun x ↦ f x * g x) s :=
  (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ) (n := n)).contMDiff.comp_contMDiffOn (hf.prodMk_space hg)

private theorem contMDiffOn_inv_complex
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {X : Type*} [TopologicalSpace X] [ChartedSpace HB X]
    {n : ℕ∞ω} {f : X → ℂ} {s : Set X}
    (hf : ContMDiffOn IB 𝓘(ℝ, ℂ) n f s) (hf₀ : ∀ x ∈ s, f x ≠ 0) :
    ContMDiffOn IB 𝓘(ℝ, ℂ) n (fun x ↦ (f x)⁻¹) s := fun x hx ↦
  (contDiffAt_inv (𝕜 := ℝ) (𝕜' := ℂ) (hf₀ x hx) (n := n)).contMDiffAt.comp_contMDiffWithinAt x
    (hf x hx)

private theorem contMDiffOn_matrix_det_complex
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {X : Type*} [TopologicalSpace X] [ChartedSpace HB X]
    {n : ℕ∞ω} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : X → Matrix ι ι ℂ} {s : Set X}
    (hA : ∀ i j, ContMDiffOn IB 𝓘(ℝ, ℂ) n (fun x ↦ A x i j) s) :
    ContMDiffOn IB 𝓘(ℝ, ℂ) n (fun x ↦ (A x).det) s := by
  classical
  rw [show (fun x : X ↦ (A x).det) =
    fun x : X ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) * ∏ i, A x (σ i) i
    from funext fun x ↦ by rw [Matrix.det_apply]; simp [Units.smul_def]]
  refine contMDiffOn_finsetSum fun σ _ ↦ contMDiffOn_mul_complex contMDiffOn_const ?_
  have hprod (S : Finset ι) : ContMDiffOn IB 𝓘(ℝ, ℂ) n (fun x ↦ ∏ i ∈ S, A x (σ i) i) s := by
    induction S using Finset.induction_on with
    | empty => simpa using contMDiffOn_const (c := (1 : ℂ))
    | insert i S hi ih =>
      simp only [Finset.prod_insert hi]; exact contMDiffOn_mul_complex (hA (σ i) i) ih
  exact hprod Finset.univ

private theorem contMDiffAt_totalSpaceMk_mvfderiv_of_contMDiffAt
    {E' H' M' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {n : ℕ∞ω} {f : M' → F'} {x₀ : M'}
    (hf : ContMDiffAt I' 𝓘(ℝ, F') (n + 1) f x₀) :
    ContMDiffAt I' (I'.prod 𝓘(ℝ, E' →L[ℝ] F')) n
      (fun x ↦ TotalSpace.mk' (E' →L[ℝ] F') (E := fun y : M' ↦ TangentSpace I' y →L[ℝ] F')
        x (mvfderiv I' f x)) x₀ := by
  have hd := ContMDiffAt.mfderiv (fun _ : M' ↦ f) id (hf.comp (x₀, x₀) contMDiffAt_snd)
    contMDiffAt_id le_rfl
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)⟩
  simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
    inTangentCoordinates, TangentBundle.continuousLinearMapAt_model_space]; rfl

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
  (V : M → Type*) [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]

section GramMatrix

variable {E F V} {ι : Type*}

omit [IsManifold 𝓘(ℂ, E) ∞ M] [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)] [VectorBundle ℂ F V] in
/-- The Hermitian Gram matrix `H_{ij}(x) = ⟨e_i(x), e_j(x)⟩_h` of a family of local sections
`frame : ι → Π x : M, V x` with respect to `(h, hI)` (conjugate-linear in `i`, `ℂ`-linear in
`j`). -/
def holomorphicFrameGramMatrix (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (frame : ι → Π x : M, V x) (x : M) : Matrix ι ι ℂ :=
  fun i j ↦ hermitianInner h hI x (frame i x) (frame j x)

omit [IsManifold 𝓘(ℂ, E) ∞ M] [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)] [VectorBundle ℂ F V] in
/-- Definitional formula for `HermitianManifold.holomorphicFrameGramMatrix`. -/
theorem holomorphicFrameGramMatrix_def (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (frame : ι → Π x : M, V x) (x : M) :
    holomorphicFrameGramMatrix h hI frame x =
      fun i j ↦ hermitianInner h hI x (frame i x) (frame j x) := by rfl

omit [IsManifold 𝓘(ℂ, E) ∞ M] [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)] [VectorBundle ℂ F V] in
/-- Entrywise evaluation of `HermitianManifold.holomorphicFrameGramMatrix`. -/
@[simp, grind =]
theorem holomorphicFrameGramMatrix_apply (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (frame : ι → Π x : M, V x) (x : M) (i j : ι) :
    holomorphicFrameGramMatrix h hI frame x i j =
      hermitianInner h hI x (frame i x) (frame j x) := by rfl

omit [IsManifold 𝓘(ℂ, E) ∞ M] [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)] [VectorBundle ℂ F V] in
/-- The Gram matrix `holomorphicFrameGramMatrix h hI frame x` is Hermitian at every point `x`. -/
theorem isHermitian_holomorphicFrameGramMatrix (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (frame : ι → Π x : M, V x) (x : M) :
    (holomorphicFrameGramMatrix h hI frame x).IsHermitian := by
  ext i j; rw [Matrix.conjTranspose_apply, holomorphicFrameGramMatrix_apply,
    holomorphicFrameGramMatrix_apply]
  exact hermitianInner_conj_symm h hI x (frame i x) (frame j x)

omit [IsManifold 𝓘(ℂ, E) ∞ M] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)] [VectorBundle ℂ F V] in
/-- At every point `x ∈ U` of a `ℂ`-local frame `hframe`, the Gram matrix
`holomorphicFrameGramMatrix h hI frame x` is strictly positive definite. -/
theorem posDef_holomorphicFrameGramMatrix (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    {frame : ι → Π x : M, V x} {U : Set M} {n : ℕ∞ω}
    (hframe : IsLocalFrameOn 𝓘(ℂ, E) F n frame U) {x : M} (hx : x ∈ U) :
    (holomorphicFrameGramMatrix h hI frame x).PosDef := by
  refine ⟨isHermitian_holomorphicFrameGramMatrix h hI frame x, fun v hv ↦ ?_⟩
  let u : V x := v.sum fun i vi ↦ vi • frame i x
  have hu_ne : u ≠ 0 := fun hu0 ↦
    hv ((linearIndependent_iff.mp (hframe.linearIndependent hx)) v hu0)
  have hquad : (v.sum fun i vi ↦ v.sum fun j vj ↦
      star vi * holomorphicFrameGramMatrix h hI frame x i j * vj) =
      hermitianInner h hI x u u := by
    dsimp only [u, Finsupp.sum]; rw [hermitianInner_sum_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hermitianInner_smul_left, hermitianInner_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hermitianInner_smul_right, holomorphicFrameGramMatrix_apply, Complex.star_def]; ring
  rw [hquad, hermitianInner_self]; exact Complex.zero_lt_real.mpr (h.pos x u hu_ne)

omit [IsManifold 𝓘(ℂ, E) ∞ M] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)] [VectorBundle ℂ F V] in
/-- At every point `x ∈ U` of a finite `ℂ`-local frame `hframe`, the determinant of the Gram matrix
`holomorphicFrameGramMatrix h hI frame x` is nonzero. -/
theorem det_holomorphicFrameGramMatrix_ne_zero [Fintype ι] [DecidableEq ι]
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    {frame : ι → Π x : M, V x} {U : Set M} {n : ℕ∞ω}
    (hframe : IsLocalFrameOn 𝓘(ℂ, E) F n frame U) {x : M} (hx : x ∈ U) :
    (holomorphicFrameGramMatrix h hI frame x).det ≠ 0 :=
  (posDef_holomorphicFrameGramMatrix h hI hframe hx).det_pos.ne'

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- Smoothness of each entry of `holomorphicFrameGramMatrix` over an open set `U` for a
holomorphic local frame `IsLocalFrameOn 𝓘(ℂ, E) F ∞ frame U`. -/
theorem contMDiffOn_holomorphicFrameGramMatrix_entry [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)]
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    {frame : ι → Π x : M, V x} {U : Set M}
    (hframe : IsLocalFrameOn 𝓘(ℂ, E) F ∞ frame U) (i j : ι) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x ↦ holomorphicFrameGramMatrix h hI frame x i j) U := by
  let _ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) := contMDiffVectorBundle_restrictScalars_real E F V
  have hreal_frame (k : ι) : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% (frame k)) U := by
    simpa only [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars] using
      (hframe.contMDiffOn k).restrictScalars ℝ
  exact contMDiffOn_hermitianInner h hI le_rfl (hreal_frame i) (hreal_frame j)

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- Smoothness of each entry of the inverse Gram matrix `(holomorphicFrameGramMatrix ·)⁻¹` on `U`
for a holomorphic local frame `IsLocalFrameOn 𝓘(ℂ, E) F ∞ frame U`. -/
theorem contMDiffOn_inv_holomorphicFrameGramMatrix_entry [Fintype ι] [DecidableEq ι]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)]
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    {frame : ι → Π x : M, V x} {U : Set M}
    (hframe : IsLocalFrameOn 𝓘(ℂ, E) F ∞ frame U) (i j : ι) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
      (fun x ↦ (holomorphicFrameGramMatrix h hI frame x)⁻¹ i j) U := by
  classical
  have hdet := contMDiffOn_matrix_det_complex
    (contMDiffOn_holomorphicFrameGramMatrix_entry h hI hframe)
  have hadj : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
      (fun x ↦ (holomorphicFrameGramMatrix h hI frame x).adjugate i j) U := by
    rw [show (fun x ↦ (holomorphicFrameGramMatrix h hI frame x).adjugate i j) =
      fun x ↦ ((holomorphicFrameGramMatrix h hI frame x).updateRow j (Pi.single i (1 : ℂ))).det
      from funext fun _ ↦ Matrix.adjugate_apply _ _ _]
    refine contMDiffOn_matrix_det_complex fun k l ↦ ?_
    by_cases hkj : k = j
    · subst k; simp only [Matrix.updateRow_self]; exact contMDiffOn_const
    · simp only [Matrix.updateRow_apply, hkj, ite_false]
      exact contMDiffOn_holomorphicFrameGramMatrix_entry h hI hframe k l
  refine (contMDiffOn_mul_complex (contMDiffOn_inv_complex hdet fun x hx ↦
    det_holomorphicFrameGramMatrix_ne_zero h hI hframe hx) hadj).congr fun x _ ↦ ?_
  rw [Matrix.inv_def]; simp only [Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]

omit [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)] [VectorBundle ℂ F V] in
/-- The `(1, 0)`-differential `∂ H` of `holomorphicFrameGramMatrix h hI frame` at `x` evaluated
along a tangent vector `v : TangentSpace 𝓘(ℝ, E) x`. -/
def delHolomorphicFrameGramMatrix (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (frame : ι → Π x : M, V x) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) : Matrix ι ι ℂ :=
  fun i j ↦ (ofComplexManifold E M).oneZeroPart (V := Trivial M ℂ)
    (mvfderiv 𝓘(ℝ, E) (fun y ↦ holomorphicFrameGramMatrix h hI frame y i j) x) v

omit [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)] [VectorBundle ℂ F V] in
/-- Definitional formula for `HermitianManifold.delHolomorphicFrameGramMatrix`. -/
theorem delHolomorphicFrameGramMatrix_def (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (frame : ι → Π x : M, V x) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    delHolomorphicFrameGramMatrix h hI frame x v =
      fun i j ↦ (ofComplexManifold E M).oneZeroPart (V := Trivial M ℂ)
        (mvfderiv 𝓘(ℝ, E) (fun y ↦ holomorphicFrameGramMatrix h hI frame y i j) x) v := by rfl

omit [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)] [VectorBundle ℂ F V] in
/-- Entrywise evaluation of `HermitianManifold.delHolomorphicFrameGramMatrix`. -/
@[simp, grind =]
theorem delHolomorphicFrameGramMatrix_apply (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (frame : ι → Π x : M, V x) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) (i j : ι) :
    delHolomorphicFrameGramMatrix h hI frame x v i j =
      (2⁻¹ : ℝ) • (mvfderiv 𝓘(ℝ, E) (fun y ↦ holomorphicFrameGramMatrix h hI frame y i j) x v -
        Complex.I • mvfderiv 𝓘(ℝ, E) (fun y ↦ holomorphicFrameGramMatrix h hI frame y i j) x
          (ofComplexManifold E M x v)) := by
  rw [delHolomorphicFrameGramMatrix, oneZeroPart_apply]

end GramMatrix

section Construction

variable [FiniteDimensional ℂ F] [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)]

private def chernTrivFlatDeriv (s : Π y : M, V y) (x : M) : TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x :=
  (((trivializationAt F V x).symmL ℂ x).restrictScalars ℝ).comp
    (mvfderiv 𝓘(ℝ, E) (fun y ↦ (trivializationAt F V x ⟨y, s y⟩).2) x)

private def chernTrivConnectionForm (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (k j : Fin (Module.finrank ℂ F)) : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℂ :=
  let frame := (trivializationAt F V x).localFrame (Module.finBasis ℂ F)
  ∑ i, ((holomorphicFrameGramMatrix h hI frame x)⁻¹ k i) •
    (ofComplexManifold E M).oneZeroPart (V := Trivial M ℂ)
      (mvfderiv 𝓘(ℝ, E) (fun y ↦ holomorphicFrameGramMatrix h hI frame y i j) x)

private def chernConnectionFun (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (s : Π y : M, V y) (x : M) : TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x :=
  chernTrivFlatDeriv E F V s x +
    ∑ j, ∑ k, ((trivializationAt F V x).localFrameCoeff 𝓘(ℂ, E) (Module.finBasis ℂ F) j x (s x)) •
      ((complexSMulRightCLM ((trivializationAt F V x).localFrame (Module.finBasis ℂ F) k x)).comp
        (chernTrivConnectionForm E F V h hI x k j))

omit [IsManifold 𝓘(ℂ, E) ∞ M] [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)] [FiniteDimensional ℂ F] in
private theorem mdifferentiableAt_trivSnd {s : Π y : M, V y} {x x₀ : M}
    (hx : x ∈ (trivializationAt F V x₀).baseSet)
    (hs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% s) x) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) (fun y ↦ (trivializationAt F V x₀ ⟨y, s y⟩).2) x := by
  let _ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) := contMDiffVectorBundle_restrictScalars_real E F V
  exact ((trivializationAt F V x₀).mdifferentiableAt_section_iff 𝓘(ℝ, E) s hx).mp hs

omit [IsManifold 𝓘(ℂ, E) ∞ M] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [FiniteDimensional ℂ F] [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)] in
private theorem mdifferentiableAt_mul_complex {f g : M → ℂ} {x : M}
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f x)
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) g x) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun y ↦ f y * g y) x :=
  ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ) (n := 1)).differentiable
    one_ne_zero (f x, g x)).mdifferentiableAt.comp x (hf.prodMk_space hg)

omit [IsManifold 𝓘(ℂ, E) ∞ M] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [FiniteDimensional ℂ F] [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)] in
private theorem mvfderiv_mul_complex {f g : M → ℂ} {x : M}
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f x)
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) g x) (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (fun y ↦ f y * g y) x v =
      f x * mvfderiv 𝓘(ℝ, E) g x v + mvfderiv 𝓘(ℝ, E) f x v * g x := by
  have hfre : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (Complex.reCLM ∘ f) x :=
    Complex.reCLM.mdifferentiableAt.comp x hf
  have hfim : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (Complex.imCLM ∘ f) x :=
    Complex.imCLM.mdifferentiableAt.comp x hf
  let LI : ℂ →L[ℝ] ℂ := Complex.I • ContinuousLinearMap.id ℝ ℂ
  have hIg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (LI ∘ g) x := LI.mdifferentiableAt.comp x hg
  have hsplit : (fun y ↦ f y * g y) =
      ((Complex.reCLM ∘ f) • g) + ((Complex.imCLM ∘ f) • (LI ∘ g)) := funext fun y ↦ by
    change f y * g y = (f y).re • g y + (f y).im • (LI (g y))
    rw [smul_apply, id_apply, Complex.real_smul, Complex.real_smul, smul_eq_mul]
    conv_lhs => rw [← Complex.re_add_im (f y)]
    ring
  rw [hsplit, mvfderiv_add (hfre.smul hg) (hfim.smul hIg), add_apply, mvfderiv_smul hfre hg,
    mvfderiv_smul hfim hIg, add_apply, add_apply, smul_apply, smul_apply, smulRight_apply,
    smulRight_apply, LI.mvfderiv_comp_apply hg v, Complex.reCLM.mvfderiv_comp_apply hf v,
    Complex.imCLM.mvfderiv_comp_apply hf v]
  dsimp only [LI, Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
  simp only [smul_apply, id_apply, Complex.real_smul, smul_eq_mul]
  conv_rhs => rw [← Complex.re_add_im (f x), ← Complex.re_add_im (mvfderiv 𝓘(ℝ, E) f x v)]
  ring

private theorem isCovariantDerivativeOnUniv_chernConnectionFun
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w) :
    IsCovariantDerivativeOn F (chernConnectionFun E F V h hI) univ where
  add {s t} {x} hs ht _ := by
    let e := trivializationAt F V x
    have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F V x
    have hds := mdifferentiableAt_trivSnd E F V hx hs
    have hdt := mdifferentiableAt_trivSnd E F V hx ht
    have heq : (fun y ↦ (e ⟨y, (s + t) y⟩).2) =ᶠ[𝓝 x]
        (fun y ↦ (e ⟨y, s y⟩).2) + fun y ↦ (e ⟨y, t y⟩).2 := by
      filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
      simpa only [Trivialization.linearMapAt_apply, hy, ite_true, Pi.add_apply] using
        (e.linearMapAt ℝ y).map_add (s y) (t y)
    have hmvf := heq.mvfderiv_eq.trans (mvfderiv_add hds hdt)
    ext v
    have hflat : chernTrivFlatDeriv E F V (s + t) x v =
        chernTrivFlatDeriv E F V s x v + chernTrivFlatDeriv E F V t x v := by
      change (e.symmL ℂ x) (mvfderiv 𝓘(ℝ, E) (fun y ↦ (e ⟨y, (s + t) y⟩).2) x v) = _
      rw [hmvf, add_apply, map_add]; rfl
    simp only [chernConnectionFun, add_apply, hflat, Pi.add_apply, map_add, add_smul,
      Finset.sum_add_distrib]
    abel
  leibniz {s g x} hs hg _ := by
    let e := trivializationAt F V x
    have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F V x
    have hds := mdifferentiableAt_trivSnd E F V hx hs
    have heq : (fun y ↦ (e ⟨y, (g • s) y⟩).2) =ᶠ[𝓝 x] g • fun y ↦ (e ⟨y, s y⟩).2 := by
      filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
      change (e ⟨y, g y • s y⟩).2 = g y • (e ⟨y, s y⟩).2
      simpa only [Trivialization.linearMapAt_apply, hy, ite_true] using
        (e.linearMapAt ℝ y).map_smul (g y) (s y)
    have hsymm_self : e.symmL ℂ x (e ⟨x, s x⟩).2 = s x := by
      rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℂ e hx]
      exact e.symmL_continuousLinearMapAt hx (s x)
    have hcoeff (j) : (trivializationAt F V x).localFrameCoeff 𝓘(ℂ, E)
        (Module.finBasis ℂ F) j x ((g • s) x) =
        g x • (trivializationAt F V x).localFrameCoeff 𝓘(ℂ, E) (Module.finBasis ℂ F) j x (s x) := by
      rw [show ((g • s) x : V x) = g x • s x from rfl, ← algebraMap_smul ℂ (g x) (s x), map_smul,
        algebraMap_smul]
    ext v
    have hflat : chernTrivFlatDeriv E F V (g • s) x v =
        g x • chernTrivFlatDeriv E F V s x v + mvfderiv 𝓘(ℝ, E) g x v • s x := by
      change (e.symmL ℂ x) (mvfderiv 𝓘(ℝ, E) (fun y ↦ (e ⟨y, (g • s) y⟩).2) x v) = _
      rw [heq.mvfderiv_eq, mvfderiv_smul hg hds, add_apply, smul_apply, smulRight_apply, map_add,
        map_smul_of_tower (e.symmL ℂ x), map_smul_of_tower (e.symmL ℂ x), hsymm_self]
      rfl
    change chernConnectionFun E F V h hI (g • s) x v =
      g x • chernConnectionFun E F V h hI s x v + mvfderiv 𝓘(ℝ, E) g x v • s x
    simp only [chernConnectionFun, add_apply, hflat, smul_add, sum_apply, smul_apply, comp_apply,
      complexSMulRightCLM_apply, hcoeff, Finset.smul_sum, smul_assoc]
    abel

/-- The canonical **Chern connection** `∇^{Ch}` of a finite-rank holomorphic vector bundle `V`
equipped with a smooth Hermitian bundle metric `(h, hI)`. -/
def chernConnection (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w) :
    CovariantDerivative 𝓘(ℝ, E) F V where
  toFun := chernConnectionFun E F V h hI
  isCovariantDerivativeOnUniv := isCovariantDerivativeOnUniv_chernConnectionFun E F V h hI

private theorem chernConnection_isComplexConnection
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w) :
    (chernConnection E F V h hI).IsComplexConnection := by
  rw [CovariantDerivative.isComplexConnection_iff]
  intro s x hs
  let e := trivializationAt F V x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F V x
  have hds := mdifferentiableAt_trivSnd E F V hx hs
  let LI : F →L[ℝ] F := Complex.I • ContinuousLinearMap.id ℝ F
  have heq : (fun y ↦ (e ⟨y, (Complex.I • s) y⟩).2) =ᶠ[𝓝 x] LI ∘ fun y ↦ (e ⟨y, s y⟩).2 := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    simpa only [LI, Trivialization.linearMapAt_apply, hy, ite_true, Pi.smul_apply,
      Function.comp_apply, smul_apply, id_apply] using (e.linearMapAt ℂ y).map_smul Complex.I (s y)
  ext v
  have hflat : chernTrivFlatDeriv E F V (Complex.I • s) x v =
      Complex.I • chernTrivFlatDeriv E F V s x v := by
    change (e.symmL ℂ x) (mvfderiv 𝓘(ℝ, E) (fun y ↦ (e ⟨y, (Complex.I • s) y⟩).2) x v) = _
    rw [heq.mvfderiv_eq, LI.mvfderiv_comp_apply hds v, smul_apply, id_apply, map_smul]; rfl
  change chernConnectionFun E F V h hI (Complex.I • s) x v =
    Complex.I • chernConnectionFun E F V h hI s x v
  simp only [chernConnectionFun, add_apply, hflat, smul_add, sum_apply, smul_apply, comp_apply,
    complexSMulRightCLM_apply, Pi.smul_apply, map_smul, Finset.smul_sum, smul_eq_mul, mul_smul]

private theorem zeroOnePart_chernConnection_all
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (s : Π y : M, V y) (x : M) :
    (ofComplexManifold E M).zeroOnePart (chernConnection E F V h hI s x) =
      holomorphicDbar E F V s x := by
  let J := ofComplexManifold E M
  let e := trivializationAt F V x
  let b := Module.finBasis ℂ F
  have h10_term (j k : Fin (Module.finrank ℂ F)) :
      J.IsOneZeroForm ((e.localFrameCoeff 𝓘(ℂ, E) b j x (s x)) •
        ((complexSMulRightCLM (e.localFrame b k x)).comp
          (chernTrivConnectionForm E F V h hI x k j))) := by
    rw [isOneZeroForm_iff]; intro v
    have hθ : J.IsOneZeroForm (V := Trivial M ℂ) (chernTrivConnectionForm E F V h hI x k j) := by
      rw [isOneZeroForm_iff]; intro w
      simp only [chernTrivConnectionForm, sum_apply, smul_apply]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := isOneZeroForm_iff.mp (J.isOneZeroForm_oneZeroPart (V := Trivial M ℂ)
        (mvfderiv 𝓘(ℝ, E) (fun y ↦ holomorphicFrameGramMatrix h hI (e.localFrame b) y i j) x)) w
      rw [hi, smul_comm]
    simp only [smul_apply, comp_apply, complexSMulRightCLM_apply, isOneZeroForm_iff.mp hθ v,
      smul_eq_mul, smul_smul, mul_left_comm]
  have h10_sum : J.IsOneZeroForm (∑ j, ∑ k, (e.localFrameCoeff 𝓘(ℂ, E) b j x (s x)) •
      ((complexSMulRightCLM (e.localFrame b k x)).comp
        (chernTrivConnectionForm E F V h hI x k j))) := by
    rw [isOneZeroForm_iff]; intro v
    simp only [sum_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      isOneZeroForm_iff.mp (h10_term j k) v
  have hz0 : J.zeroOnePart (∑ j, ∑ k, (e.localFrameCoeff 𝓘(ℂ, E) b j x (s x)) •
      ((complexSMulRightCLM (e.localFrame b k x)).comp
        (chernTrivConnectionForm E F V h hI x k j))) = 0 :=
    (J.isOneZeroForm_iff_zeroOnePart_eq_zero).mp h10_sum
  have hlin (η₁ η₂ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x) :
      J.zeroOnePart (η₁ + η₂) = J.zeroOnePart η₁ + J.zeroOnePart η₂ := by
    ext v; simp only [zeroOnePart_apply, add_apply, smul_add]; abel
  change J.zeroOnePart (chernTrivFlatDeriv E F V s x + _) = holomorphicDbar E F V s x
  rw [hlin, hz0, add_zero]; rfl

omit [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [FiniteDimensional ℂ F] [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)] in
private theorem mvfderiv_conj_decomp {f : M → ℂ} {x : M}
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f x) (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) f x v =
      (ofComplexManifold E M).oneZeroPart (V := Trivial M ℂ) (mvfderiv 𝓘(ℝ, E) f x) v +
        conj ((ofComplexManifold E M).oneZeroPart (V := Trivial M ℂ)
          (mvfderiv 𝓘(ℝ, E) (fun y ↦ conj (f y)) x) v) := by
  let J := ofComplexManifold E M
  have hstar (w : TangentSpace 𝓘(ℝ, E) x) :
      mvfderiv 𝓘(ℝ, E) (fun y ↦ conj (f y)) x w = conj (mvfderiv 𝓘(ℝ, E) f x w) :=
    Complex.conjCLE.toContinuousLinearMap.mvfderiv_comp_apply hf w
  have h01 : conj ((J.oneZeroPart (V := Trivial M ℂ)
        (mvfderiv 𝓘(ℝ, E) (fun y ↦ conj (f y)) x)) v) =
      (J.zeroOnePart (V := Trivial M ℂ) (mvfderiv 𝓘(ℝ, E) f x)) v := by
    simp only [oneZeroPart_apply, zeroOnePart_apply, hstar, Complex.real_smul, smul_eq_mul,
      map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    ring
  rw [h01]
  simpa only [add_apply] using
    (congrArg (fun L ↦ L v)
      (J.oneZeroPart_add_zeroOnePart (V := Trivial M ℂ) (mvfderiv 𝓘(ℝ, E) f x))).symm

/-- **Existence theorem for the Chern connection**: `chernConnection E F V h hI` satisfies
`IsBundleChernConnection E F V h hI`. -/
theorem isBundleChernConnection_chernConnection
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w) :
    IsBundleChernConnection E F V h hI (chernConnection E F V h hI) := by
  rw [isBundleChernConnection_iff_hermitianInner]
  refine ⟨chernConnection_isComplexConnection E F V h hI, fun x s t hs ht v ↦ ?_,
    fun s x _ ↦ zeroOnePart_chernConnection_all E F V h hI s x⟩
  let e := trivializationAt F V x
  let b := Module.finBasis ℂ F
  let frame := e.localFrame b
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F V x
  have hframe : IsLocalFrameOn 𝓘(ℂ, E) F ∞ frame e.baseSet :=
    e.isLocalFrameOn_localFrame_baseSet 𝓘(ℂ, E) ∞ b
  have hds := mdifferentiableAt_trivSnd E F V hx hs
  have hdt := mdifferentiableAt_trivSnd E F V hx ht
  let coordCLM (i : Fin (Module.finrank ℂ F)) : F →L[ℝ] ℂ :=
    (b.coord i).toContinuousLinearMap.restrictScalars ℝ
  let cs (i : Fin (Module.finrank ℂ F)) (y : M) : ℂ := coordCLM i (e ⟨y, s y⟩).2
  let ct (j : Fin (Module.finrank ℂ F)) (y : M) : ℂ := coordCLM j (e ⟨y, t y⟩).2
  have hdcs (i) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (cs i) x :=
    (coordCLM i).mdifferentiableAt.comp x hds
  have hdct (j) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (ct j) x :=
    (coordCLM j).mdifferentiableAt.comp x hdt
  have hdcs_conj (i) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun y ↦ conj (cs i y)) x :=
    Complex.conjCLE.toContinuousLinearMap.mdifferentiableAt.comp x (hdcs i)
  have hd_conj_apply (i) : mvfderiv 𝓘(ℝ, E) (fun y ↦ conj (cs i y)) x v =
      conj (mvfderiv 𝓘(ℝ, E) (cs i) x v) :=
    Complex.conjCLE.toContinuousLinearMap.mvfderiv_comp_apply (hdcs i) v
  let H := holomorphicFrameGramMatrix h hI frame
  have hdH (i j) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun y ↦ H y i j) x :=
    ((contMDiffOn_holomorphicFrameGramMatrix_entry h hI hframe i j).contMDiffAt
      (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have hcs_eq_coeff (u : Π y : M, V y) (i) {y : M} (hy : y ∈ e.baseSet) :
      coordCLM i (e ⟨y, u y⟩).2 = e.localFrameCoeff 𝓘(ℂ, E) b i y (u y) :=
    (e.localFrameCoeff_eq_coeff (I := 𝓘(ℂ, E)) (b := b) (s := u) hy).symm
  have heq_inner : (fun y ↦ hermitianInner h hI y (s y) (t y)) =ᶠ[𝓝 x]
      fun y ↦ ∑ i, ∑ j, (conj (cs i y) * ct j y) * H y i j := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    have hs_y : s y = ∑ i, cs i y • frame i y := by
      simpa only [cs, frame, hcs_eq_coeff s _ hy] using
        e.eq_sum_localFrameCoeff_smul (I := 𝓘(ℂ, E)) (b := b) (s := s) hy
    have ht_y : t y = ∑ j, ct j y • frame j y := by
      simpa only [ct, frame, hcs_eq_coeff t _ hy] using
        e.eq_sum_localFrameCoeff_smul (I := 𝓘(ℂ, E)) (b := b) (s := t) hy
    conv_lhs => rw [hs_y, ht_y]
    rw [hermitianInner_sum_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hermitianInner_smul_left, hermitianInner_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hermitianInner_smul_right]; simp only [H, holomorphicFrameGramMatrix_apply]; ring
  have hmvf_prod (i j) :
      mvfderiv 𝓘(ℝ, E) (fun y ↦ (conj (cs i y) * ct j y) * H y i j) x v =
        conj (mvfderiv 𝓘(ℝ, E) (cs i) x v) * ct j x * H x i j +
          conj (cs i x) * mvfderiv 𝓘(ℝ, E) (ct j) x v * H x i j +
          conj (cs i x) * ct j x * mvfderiv 𝓘(ℝ, E) (fun y ↦ H y i j) x v := by
    rw [mvfderiv_mul_complex E (mdifferentiableAt_mul_complex E (hdcs_conj i) (hdct j)) (hdH i j) v,
      mvfderiv_mul_complex E (hdcs_conj i) (hdct j) v, hd_conj_apply i]
    ring
  have hH_mul_inv : H x * (H x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (H x) (det_holomorphicFrameGramMatrix_ne_zero h hI hframe hx).isUnit
  have hH_θ (i j) :
      ∑ k, H x i k * chernTrivConnectionForm E F V h hI x k j v =
        delHolomorphicFrameGramMatrix h hI frame x v i j := by
    simp only [chernTrivConnectionForm, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hstep (l) : (∑ k, H x i k * ((H x)⁻¹ k l *
        (ofComplexManifold E M).oneZeroPart (V := Trivial M ℂ)
          (mvfderiv 𝓘(ℝ, E) (fun y ↦ H y l j) x) v)) =
        (if i = l then (1 : ℂ) else 0) * delHolomorphicFrameGramMatrix h hI frame x v l j := by
      have hmul : (H x * (H x)⁻¹) i l = if i = l then (1 : ℂ) else 0 := by
        rw [hH_mul_inv, Matrix.one_apply]
      rw [← hmul, Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [← mul_assoc]; rfl
    calc _ = ∑ l, (if i = l then (1 : ℂ) else 0) *
          delHolomorphicFrameGramMatrix h hI frame x v l j := Finset.sum_congr rfl fun l _ ↦ hstep l
      _ = delHolomorphicFrameGramMatrix h hI frame x v i j := by simp
  have hdH_eq (i j) :
      mvfderiv 𝓘(ℝ, E) (fun y ↦ H y i j) x v =
        (∑ k, H x i k * chernTrivConnectionForm E F V h hI x k j v) +
          ∑ k, conj (chernTrivConnectionForm E F V h hI x k i v) * H x k j := by
    have hconj_H : (fun y ↦ conj (H y i j)) = fun y ↦ H y j i :=
      funext fun y ↦ hermitianInner_conj_symm h hI y (frame j y) (frame i y)
    rw [mvfderiv_conj_decomp E (hdH i j) v, hconj_H]
    change delHolomorphicFrameGramMatrix h hI frame x v i j +
        conj (delHolomorphicFrameGramMatrix h hI frame x v j i) = _
    rw [← hH_θ i j, ← hH_θ j i, map_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, show conj (H x j k) = H x k j from
      hermitianInner_conj_symm h hI x (frame k x) (frame j x), mul_comm]
  have hflat_exp (u : Π y : M, V y) (hdu : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F)
      (fun y ↦ (e ⟨y, u y⟩).2) x) :
      chernTrivFlatDeriv E F V u x v =
        ∑ i, mvfderiv 𝓘(ℝ, E) (fun y ↦ coordCLM i (e ⟨y, u y⟩).2) x v • frame i x := by
    have hd_coord (i) : mvfderiv 𝓘(ℝ, E) (fun y ↦ coordCLM i (e ⟨y, u y⟩).2) x v =
        b.coord i (mvfderiv 𝓘(ℝ, E) (fun y ↦ (e ⟨y, u y⟩).2) x v) :=
      (coordCLM i).mvfderiv_comp_apply hdu v
    simp only [chernTrivFlatDeriv, comp_apply, coe_restrictScalars']
    conv_lhs => rw [← b.sum_repr (mvfderiv 𝓘(ℝ, E) (fun y ↦ (e ⟨y, u y⟩).2) x v)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, TauCeti.Manifold.symmL_basis_eq_localFrame b hx i, ← Basis.coord_apply,
        ← hd_coord i]
  have hs_x : s x = ∑ i, cs i x • frame i x := by
    simpa only [cs, frame, hcs_eq_coeff s _ hx] using
      e.eq_sum_localFrameCoeff_smul (I := 𝓘(ℂ, E)) (b := b) (s := s) hx
  have ht_x : t x = ∑ j, ct j x • frame j x := by
    simpa only [ct, frame, hcs_eq_coeff t _ hx] using
      e.eq_sum_localFrameCoeff_smul (I := 𝓘(ℂ, E)) (b := b) (s := t) hx
  have hcov_exp (u : Π y : M, V y) (cu : Fin (Module.finrank ℂ F) → M → ℂ)
      (hcu : ∀ i, cu i = fun y ↦ coordCLM i (e ⟨y, u y⟩).2)
      (hdu : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) (fun y ↦ (e ⟨y, u y⟩).2) x) :
      chernConnection E F V h hI u x v =
        (∑ i, mvfderiv 𝓘(ℝ, E) (cu i) x v • frame i x) +
          ∑ i, ∑ k, (cu i x * chernTrivConnectionForm E F V h hI x k i v) • frame k x := by
    change chernConnectionFun E F V h hI u x v = _
    simp only [chernConnectionFun, add_apply, hflat_exp u hdu, sum_apply, smul_apply, comp_apply,
      complexSMulRightCLM_apply]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [hcu i]
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← hcs_eq_coeff u i hx, hcu i, mul_smul]
  have hmvf_sum : mvfderiv 𝓘(ℝ, E) (fun y ↦ hermitianInner h hI y (s y) (t y)) x v =
      ∑ i, ∑ j, (conj (mvfderiv 𝓘(ℝ, E) (cs i) x v) * ct j x * H x i j +
        conj (cs i x) * mvfderiv 𝓘(ℝ, E) (ct j) x v * H x i j +
        conj (cs i x) * ct j x * mvfderiv 𝓘(ℝ, E) (fun y ↦ H y i j) x v) := by
    rw [heq_inner.mvfderiv_eq]
    have hdiff_ij (i j) :=
      mdifferentiableAt_mul_complex E (mdifferentiableAt_mul_complex E (hdcs_conj i) (hdct j))
        (hdH i j)
    have hdiff_i (i) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ)
        (fun y ↦ ∑ j, (conj (cs i y) * ct j y) * H y i j) x := by
      rw [show (fun y ↦ ∑ j, (conj (cs i y) * ct j y) * H y i j) =
        ∑ j, fun y ↦ (conj (cs i y) * ct j y) * H y i j from funext fun y ↦
          (Finset.sum_apply y Finset.univ fun j z ↦ (conj (cs i z) * ct j z) * H z i j).symm]
      exact MDifferentiableAt.sum fun j _ ↦ hdiff_ij i j
    rw [TauCeti.mvfderiv_fun_sum (u := Finset.univ) (fun i _ ↦ hdiff_i i), sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TauCeti.mvfderiv_fun_sum (u := Finset.univ) (fun j _ ↦ hdiff_ij i j), sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ hmvf_prod i j
  rw [hmvf_sum, hcov_exp s cs (fun _ ↦ rfl) hds, hcov_exp t ct (fun _ ↦ rfl) hdt,
    hermitianInner_add_left, hermitianInner_add_right]
  conv_rhs => arg 1; arg 1; rw [ht_x]
  conv_rhs => arg 1; arg 2; rw [ht_x]
  conv_rhs => arg 2; arg 1; rw [hs_x]
  conv_rhs => arg 2; arg 2; rw [hs_x]
  simp only [hermitianInner_sum_left, hermitianInner_sum_right, hermitianInner_smul_left,
    hermitianInner_smul_right, map_mul, Finset.mul_sum, hdH_eq, mul_add, Finset.sum_add_distrib]
  have h1 : (∑ i, ∑ j, conj (mvfderiv 𝓘(ℝ, E) (cs i) x v) * ct j x * H x i j) =
      ∑ j, ∑ i, ct j x * (conj (mvfderiv 𝓘(ℝ, E) (cs i) x v) *
        hermitianInner h hI x (frame i x) (frame j x)) :=
    Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp only [H, holomorphicFrameGramMatrix_apply]; ring
  have h2 : (∑ i, ∑ j, conj (cs i x) * mvfderiv 𝓘(ℝ, E) (ct j) x v * H x i j) =
      ∑ j, ∑ i, mvfderiv 𝓘(ℝ, E) (ct j) x v *
        (conj (cs i x) * hermitianInner h hI x (frame i x) (frame j x)) :=
    Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp only [H, holomorphicFrameGramMatrix_apply]; ring
  have h3 : (∑ i, ∑ j, ∑ k, conj (cs i x) * ct j x *
        (H x i k * chernTrivConnectionForm E F V h hI x k j v)) =
      ∑ j, ∑ k, ∑ i, (ct j x * chernTrivConnectionForm E F V h hI x k j v) *
        (conj (cs i x) * hermitianInner h hI x (frame i x) (frame k x)) :=
    Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans <|
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp only [H, holomorphicFrameGramMatrix_apply]; ring
  have h4 : (∑ i, ∑ j, ∑ k, conj (cs i x) * ct j x *
        (conj (chernTrivConnectionForm E F V h hI x k i v) * H x k j)) =
      ∑ j, ∑ i, ∑ k, ct j x * ((conj (cs i x) *
        conj (chernTrivConnectionForm E F V h hI x k i v)) *
        hermitianInner h hI x (frame k x) (frame j x)) :=
    Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by simp only [H, holomorphicFrameGramMatrix_apply]; ring
  rw [h1, h2, h3, h4]; abel

/-- `chernConnection E F V h hI` is a complex connection (`∇^{Ch}(i • s) = i • ∇^{Ch} s`). -/
theorem isComplexConnection_chernConnection
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w) :
    (chernConnection E F V h hI).IsComplexConnection :=
  (isBundleChernConnection_chernConnection E F V h hI).isComplexConnection

/-- The `(0, 1)`-part of `chernConnection E F V h hI` equals `holomorphicDbar E F V`. -/
@[simp]
theorem zeroOnePart_chernConnection
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (s : Π y : M, V y) (x : M) :
    (ofComplexManifold E M).zeroOnePart (chernConnection E F V h hI s x) =
      holomorphicDbar E F V s x :=
  zeroOnePart_chernConnection_all E F V h hI s x

/-- On any section complex-differentiable at `x`, `chernConnection E F V h hI s x` has pure
`(1, 0)`-type (`IsOneZeroForm`). -/
theorem isOneZeroForm_chernConnection_of_mdifferentiableAt
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    {s : Π y : M, V y} {x : M}
    (hs : MDifferentiableAt 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, F)) (T% s) x) :
    (ofComplexManifold E M).IsOneZeroForm (chernConnection E F V h hI s x) := by
  rw [(ofComplexManifold E M).isOneZeroForm_iff_zeroOnePart_eq_zero, zeroOnePart_chernConnection]
  exact holomorphicDbar_eq_zero_of_mdifferentiableAt E F V hs

/-- Hermitian metric compatibility of `chernConnection E F V h hI` on differentiable sections. -/
theorem mvfderiv_hermitianInner_chernConnection
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    {x : M} {s t : Π y : M, V y}
    (hs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% s) x)
    (ht : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% t) x)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (fun y ↦ hermitianInner h hI y (s y) (t y)) x v =
      hermitianInner h hI x (chernConnection E F V h hI s x v) (t x) +
        hermitianInner h hI x (s x) (chernConnection E F V h hI t x v) :=
  (isBundleChernConnection_iff_hermitianInner.mp
    (isBundleChernConnection_chernConnection E F V h hI)).2.1 hs ht v

/-- Wirtinger formula characterizing the `(1, 0)`-part of `chernConnection E F V h hI`. -/
theorem wirtinger_oneZeroPart_chernConnection
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    {x : M} {s t : Π y : M, V y}
    (hs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% s) x)
    (ht : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% t) x)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    hermitianInner h hI x (s x)
        ((ofComplexManifold E M).oneZeroPart (chernConnection E F V h hI t x) v) =
      (2 : ℂ)⁻¹ * (mvfderiv 𝓘(ℝ, E) (fun y ↦ hermitianInner h hI y (s y) (t y)) x v -
        Complex.I * mvfderiv 𝓘(ℝ, E) (fun y ↦ hermitianInner h hI y (s y) (t y)) x
          (ofComplexManifold E M x v)) -
      hermitianInner h hI x (holomorphicDbar E F V s x v) (t x) :=
  wirtinger_oneZeroPart_of_isBundleChernConnection
    (isBundleChernConnection_chernConnection E F V h hI) hs ht v

/-- Complex Leibniz rule for `chernConnection E F V h hI`. -/
theorem leibniz_complex_chernConnection
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    {c : M → ℂ} {s : Π y : M, V y} {x : M}
    (hc : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) c x)
    (hs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% s) x)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    chernConnection E F V h hI (c • s) x v =
      c x • chernConnection E F V h hI s x v + mvfderiv 𝓘(ℝ, E) c x v • s x :=
  leibniz_complex_of_isComplexConnection
    (isComplexConnection_chernConnection E F V h hI) hc hs v

/-- Every connection satisfying `IsBundleChernConnection E F V h hI` agrees with
`chernConnection E F V h hI` on differentiable sections. -/
theorem eq_chernConnection_of_isBundleChernConnection
    {h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    {cov : CovariantDerivative 𝓘(ℝ, E) F V}
    (hC : IsBundleChernConnection E F V h hI cov) {x : M} {s : Π y : M, V y}
    (hs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% s) x) :
    cov s x = chernConnection E F V h hI s x :=
  eq_of_isBundleChernConnection hC (isBundleChernConnection_chernConnection E F V h hI) hs

section LocalHolomorphicFrame

variable {E F V} {ι : Type*}

/-- The connection `1`-form coefficient `θ^k_j` of `chernConnection E F V h hI` in a holomorphic
local frame `hframe : IsLocalFrameOn 𝓘(ℂ, E) F ∞ frame U`, satisfying
`∇^{Ch} (frame j) = ∑ k, θ^k_j ⊗ (frame k)` on `U`. -/
def holomorphicFrameConnectionForm
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    {frame : ι → Π x : M, V x} {U : Set M}
    (hframe : IsLocalFrameOn 𝓘(ℂ, E) F ∞ frame U) (k j : ι) (x : M) :
    TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℂ :=
  have _ : FiniteDimensional ℂ (V x) := VectorBundle.finiteDimensional ℂ F V x
  have _ : T2Space (V x) := FiberBundle.t2Space F V x
  (((hframe.coeff k x).toContinuousLinearMap).restrictScalars ℝ).comp
    (chernConnection E F V h hI (frame j) x)

/-- Definitional formula for `HermitianManifold.holomorphicFrameConnectionForm`. -/
theorem holomorphicFrameConnectionForm_def
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    {frame : ι → Π x : M, V x} {U : Set M}
    (hframe : IsLocalFrameOn 𝓘(ℂ, E) F ∞ frame U) (k j : ι) (x : M) :
    holomorphicFrameConnectionForm h hI hframe k j x =
      have _ : FiniteDimensional ℂ (V x) := VectorBundle.finiteDimensional ℂ F V x
      have _ : T2Space (V x) := FiberBundle.t2Space F V x
      (((hframe.coeff k x).toContinuousLinearMap).restrictScalars ℝ).comp
        (chernConnection E F V h hI (frame j) x) := by rfl

/-- Pointwise evaluation of `HermitianManifold.holomorphicFrameConnectionForm`. -/
@[simp, grind =]
theorem holomorphicFrameConnectionForm_apply
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    {frame : ι → Π x : M, V x} {U : Set M}
    (hframe : IsLocalFrameOn 𝓘(ℂ, E) F ∞ frame U) (k j : ι) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    holomorphicFrameConnectionForm h hI hframe k j x v =
      hframe.coeff k x (chernConnection E F V h hI (frame j) x v) := by rfl

/-- Frame expansion `∇^{Ch}_v (frame j) = ∑ k, θ^k_j(v) • frame k` at any `x ∈ U`. -/
theorem chernConnection_frame_eq_sum [Fintype ι]
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    {frame : ι → Π x : M, V x} {U : Set M}
    (hframe : IsLocalFrameOn 𝓘(ℂ, E) F ∞ frame U) {x : M} (hx : x ∈ U)
    (j : ι) (v : TangentSpace 𝓘(ℝ, E) x) :
    chernConnection E F V h hI (frame j) x v =
      ∑ k, holomorphicFrameConnectionForm h hI hframe k j x v • frame k x := by
  simpa only [holomorphicFrameConnectionForm_apply] using
    hframe.coeff_sum_eq (fun y ↦ chernConnection E F V h hI (frame j) y v) hx

/-- In any local holomorphic frame on an open set `U`, each connection `1`-form coefficient
`θ^k_j` has pure `(1, 0)`-bidegree (`IsOneZeroForm`) at every `x ∈ U`. -/
theorem isOneZeroForm_holomorphicFrameConnectionForm
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    {frame : ι → Π x : M, V x} {U : Set M} (hu : IsOpen U)
    (hframe : IsLocalFrameOn 𝓘(ℂ, E) F ∞ frame U) {x : M} (hx : x ∈ U) (k j : ι) :
    (ofComplexManifold E M).IsOneZeroForm (V := Trivial M ℂ)
      (holomorphicFrameConnectionForm h hI hframe k j x) := by
  have hj_holo : MDifferentiableAt 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, F)) (T% (frame j)) x :=
    (hframe.contMDiffAt hu hx j).mdifferentiableAt (by simp)
  have h10 := isOneZeroForm_chernConnection_of_mdifferentiableAt E F V h hI hj_holo
  rw [isOneZeroForm_iff]; intro v
  rw [holomorphicFrameConnectionForm_apply, isOneZeroForm_iff.mp h10 v, map_smul,
    holomorphicFrameConnectionForm_apply]

/-- **Holomorphic Gram-matrix equation `∂ H = H * θ`**: in any holomorphic local frame `hframe`
over an open set `U`, the `(1, 0)`-differential of the Hermitian Gram matrix satisfies
`delHolomorphicFrameGramMatrix h hI frame x v = H(x) * θ_x(v)` at every `x ∈ U`. -/
theorem delHolomorphicFrameGramMatrix_eq_mul [Fintype ι]
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    {frame : ι → Π x : M, V x} {U : Set M} (hu : IsOpen U)
    (hframe : IsLocalFrameOn 𝓘(ℂ, E) F ∞ frame U) {x : M} (hx : x ∈ U)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    delHolomorphicFrameGramMatrix h hI frame x v =
      holomorphicFrameGramMatrix h hI frame x *
        Matrix.of (fun k j ↦ holomorphicFrameConnectionForm h hI hframe k j x v) := by
  let _ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) := contMDiffVectorBundle_restrictScalars_real E F V
  ext i j
  have hi_holo : MDifferentiableAt 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, F)) (T% (frame i)) x :=
    (hframe.contMDiffAt hu hx i).mdifferentiableAt (by simp)
  have hj_holo : MDifferentiableAt 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, F)) (T% (frame j)) x :=
    (hframe.contMDiffAt hu hx j).mdifferentiableAt (by simp)
  have hreal_frame (k : ι) :
      MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% (frame k)) x := by
    have hcr : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% (frame k)) U := by
      simpa only [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars] using
        (hframe.contMDiffOn k).restrictScalars ℝ
    exact (hcr.contMDiffAt (hu.mem_nhds hx)).mdifferentiableAt (by simp)
  have hwirt := wirtinger_oneZeroPart_chernConnection E F V h hI (hreal_frame i) (hreal_frame j) v
  have h10j :=
    (isOneZeroForm_chernConnection_of_mdifferentiableAt E F V h hI hj_holo).oneZeroPart_eq
  rw [h10j, holomorphicDbar_eq_zero_of_mdifferentiableAt E F V hi_holo, zero_apply,
    hermitianInner_zero_left, sub_zero] at hwirt
  have hdel : delHolomorphicFrameGramMatrix h hI frame x v i j =
      hermitianInner h hI x (frame i x) (chernConnection E F V h hI (frame j) x v) := by
    rw [hwirt, delHolomorphicFrameGramMatrix_apply, Complex.real_smul, smul_eq_mul]
    simp only [holomorphicFrameGramMatrix_apply]; norm_num
  rw [hdel, chernConnection_frame_eq_sum h hI hframe hx j v, hermitianInner_sum_right,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hermitianInner_smul_right, holomorphicFrameGramMatrix_apply, Matrix.of_apply, mul_comm]

/-- **Explicit inverse Gram-matrix formula `θ = H⁻¹ * ∂ H`** for the connection `1`-form matrix of
`chernConnection E F V h hI` in any local holomorphic frame `hframe` over an open set `U`. -/
theorem holomorphicFrameConnectionForm_matrix_eq_inv_mul [Fintype ι] [DecidableEq ι]
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    {frame : ι → Π x : M, V x} {U : Set M} (hu : IsOpen U)
    (hframe : IsLocalFrameOn 𝓘(ℂ, E) F ∞ frame U) {x : M} (hx : x ∈ U)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    Matrix.of (fun k j ↦ holomorphicFrameConnectionForm h hI hframe k j x v) =
      (holomorphicFrameGramMatrix h hI frame x)⁻¹ *
        delHolomorphicFrameGramMatrix h hI frame x v := by
  have hdet : IsUnit (holomorphicFrameGramMatrix h hI frame x).det :=
    (det_holomorphicFrameGramMatrix_ne_zero h hI hframe hx).isUnit
  rw [delHolomorphicFrameGramMatrix_eq_mul h hI hu hframe hx v, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

end LocalHolomorphicFrame

/-- **Smoothness of the Chern connection**: `chernConnection E F V h hI` is a `C^∞` covariant
derivative (`ContMDiffCovariantDerivative (chernConnection E F V h hI) ∞`). -/
instance instContMDiffCovariantDerivativeChernConnection
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w) :
    ContMDiffCovariantDerivative (chernConnection E F V h hI) ∞ := by
  let _ : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) := contMDiffVectorBundle_restrictScalars_real E F V
  refine ⟨⟨fun {σ} hσ ↦ ?_⟩⟩
  rw [contMDiffOn_univ] at hσ ⊢; intro x₀
  let e := trivializationAt F V x₀
  let b := Module.finBasis ℂ F
  let frame := e.localFrame b
  have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt F V x₀
  have hframe : IsLocalFrameOn 𝓘(ℂ, E) F ∞ frame e.baseSet :=
    e.isLocalFrameOn_localFrame_baseSet 𝓘(ℂ, E) ∞ b
  let coordCLM (j : Fin (Module.finrank ℂ F)) : F →L[ℝ] ℂ :=
    (b.coord j).toContinuousLinearMap.restrictScalars ℝ
  let c (j : Fin (Module.finrank ℂ F)) (y : M) : ℂ := coordCLM j (e ⟨y, σ y⟩).2
  have hg_smooth : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (fun y ↦ (e ⟨y, σ y⟩).2) e.baseSet :=
    (e.contMDiffOn_section_baseSet_iff (IB := 𝓘(ℝ, E))).mp
      ((show ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% σ) from by simpa using hσ).contMDiffOn)
  have hc_smooth (j) : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (c j) e.baseSet :=
    (coordCLM j).contMDiff.comp_contMDiffOn hg_smooth
  let J := ofComplexManifold E M
  have h1form_smooth {f : M → ℂ} (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f e.baseSet) :
      ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℂ)) ∞
        (fun z ↦ TotalSpace.mk' (E →L[ℝ] ℂ) (E := fun w ↦ TangentSpace 𝓘(ℝ, E) w →L[ℝ] ℂ)
          z (mvfderiv 𝓘(ℝ, E) f z)) x₀ :=
    contMDiffAt_totalSpaceMk_mvfderiv_of_contMDiffAt
      (by simpa using hf.contMDiffAt (e.open_baseSet.mem_nhds hx₀))
  let multI : (E →L[ℝ] ℂ) →L[ℝ] (E →L[ℝ] ℂ) := Complex.I • ContinuousLinearMap.id ℝ (E →L[ℝ] ℂ)
  have hsmul_1form {φ : M → ℂ} {η : Π w, TangentSpace 𝓘(ℝ, E) w →L[ℝ] ℂ}
      (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ φ x₀)
      (hη : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℂ)) ∞
        (fun z ↦ TotalSpace.mk' (E →L[ℝ] ℂ) z (η z)) x₀) :
      ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℂ)) ∞
        (fun z ↦ TotalSpace.mk' (E →L[ℝ] ℂ) z (φ z • η z)) x₀ := by
    rw [contMDiffAt_hom_bundle] at hη ⊢
    refine ⟨hη.1, (((Complex.reCLM.contDiff.comp_contMDiffAt hφ).smul hη.2).add
      ((Complex.imCLM.contDiff.comp_contMDiffAt hφ).smul
        (multI.contDiff.comp_contMDiffAt hη.2))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ ?_)⟩
    ext u
    simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp, comp_apply,
      add_apply, smul_apply, Pi.add_apply, multI]
    change φ z • η z _ = (φ z).re • η z _ + (φ z).im • (Complex.I • η z _)
    rw [← algebraMap_smul ℂ (φ z).re, ← algebraMap_smul ℂ (φ z).im, Complex.coe_algebraMap,
      smul_smul, ← add_smul, Complex.re_add_im]; rfl
  have hdelH_smooth (i j) :
      ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℂ)) ∞
        (fun z ↦ TotalSpace.mk' (E →L[ℝ] ℂ) (E := fun w ↦ TangentSpace 𝓘(ℝ, E) w →L[ℝ] ℂ)
          z (J.oneZeroPart (V := Trivial M ℂ) (mvfderiv 𝓘(ℝ, E)
            (fun w ↦ holomorphicFrameGramMatrix h hI frame w i j) z))) x₀ := by
    have hd := h1form_smooth (contMDiffOn_holomorphicFrameGramMatrix_entry h hI hframe i j)
    have hdJ := hd.clm_bundle_comp (J.toEndomorphism.contMDiff x₀)
    refine ((contMDiffAt_const (c := (2⁻¹ : ℝ))).smul_section
      (hd.sub_section (hsmul_1form (contMDiffAt_const (c := Complex.I)) hdJ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ congrArg (TotalSpace.mk' (E →L[ℝ] ℂ) z) ?_)
    ext u; simp [oneZeroPart_apply]
  have hsmulRight_frame_smooth (k) :
      ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, ℂ →L[ℝ] F)) ∞
        (fun z ↦ TotalSpace.mk' (ℂ →L[ℝ] F) (E := fun w ↦ Trivial M ℂ w →L[ℝ] V w)
          z (complexSMulRightCLM (frame k z))) x₀ := by
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id,
      (contMDiffAt_const (c := complexSMulRightCLM (b k))).congr_of_eventuallyEq ?_⟩
    filter_upwards [e.open_baseSet.mem_nhds hx₀] with z hz; ext w
    simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.symmL_trivialization, comp_apply, complexSMulRightCLM_apply]
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hz,
      ← Trivialization.continuousLinearMapAt_apply_of_mem ℂ e hz, map_smul,
      TauCeti.Manifold.continuousLinearMapAt_localFrame b hz k]
    simp
  let modelExpr (z : M) : TangentSpace 𝓘(ℝ, E) z →L[ℝ] V z :=
    ∑ j, ((complexSMulRightCLM (frame j z)).comp (mvfderiv 𝓘(ℝ, E) (c j) z) +
      ∑ k, ∑ i, (complexSMulRightCLM (frame k z)).comp
        ((c j z * (holomorphicFrameGramMatrix h hI frame z)⁻¹ k i) •
          J.oneZeroPart (V := Trivial M ℂ) (mvfderiv 𝓘(ℝ, E)
            (fun w ↦ holomorphicFrameGramMatrix h hI frame w i j) z)))
  have hmodel_smooth : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun z ↦ TotalSpace.mk' (E →L[ℝ] F)
        (E := fun w ↦ TangentSpace 𝓘(ℝ, E) w →L[ℝ] V w) z (modelExpr z)) x₀ := by
    refine ContMDiffAt.sum_section fun j _ ↦ ContMDiffAt.add_section
      ((hsmulRight_frame_smooth j).clm_bundle_comp (h1form_smooth (hc_smooth j))) ?_
    refine ContMDiffAt.sum_section fun k _ ↦ ContMDiffAt.sum_section fun i _ ↦ ?_
    have hcoef := (contMDiffOn_mul_complex (hc_smooth j)
      (contMDiffOn_inv_holomorphicFrameGramMatrix_entry h hI hframe k i)).contMDiffAt
      (e.open_baseSet.mem_nhds hx₀)
    exact (hsmulRight_frame_smooth k).clm_bundle_comp (hsmul_1form hcoef (hdelH_smooth i j))
  refine hmodel_smooth.congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx₀] with z hz
  refine congrArg (TotalSpace.mk' (E →L[ℝ] F) z) ?_
  ext v
  have hσ_eq : ∀ᶠ y in 𝓝 z, σ y = (∑ j, c j • frame j) y := by
    filter_upwards [e.open_baseSet.mem_nhds hz] with y hy
    rw [Finset.sum_apply]
    refine (e.eq_sum_localFrameCoeff_smul (I := 𝓘(ℂ, E)) (b := b) (s := σ) hy).trans
      (Finset.sum_congr rfl fun j _ ↦ ?_)
    change e.localFrameCoeff 𝓘(ℂ, E) b j y (σ y) • frame j y = c j y • frame j y
    rw [e.localFrameCoeff_eq_coeff (I := 𝓘(ℂ, E)) (b := b) (s := σ) hy]; rfl
  have hframe_diff (j) : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% (frame j)) z := by
    have hcr : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% (frame j)) e.baseSet := by
      simpa only [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars] using
        (hframe.contMDiffOn j).restrictScalars ℝ
    exact (hcr.contMDiffAt (e.open_baseSet.mem_nhds hz)).mdifferentiableAt (by simp)
  have hc_diff (j) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (c j) z :=
    ((hc_smooth j).contMDiffAt (e.open_baseSet.mem_nhds hz)).mdifferentiableAt (by simp)
  have hterm_diff (j) : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F))
      (T% (c j • frame j)) z := by
    have hsec : c j • frame j =
        (Complex.reCLM ∘ c j) • frame j + (Complex.imCLM ∘ c j) • (Complex.I • frame j) := by
      funext y
      change c j y • frame j y = (c j y).re • frame j y + (c j y).im • (Complex.I • frame j y)
      rw [← algebraMap_smul ℂ (c j y).re, ← algebraMap_smul ℂ (c j y).im,
        Complex.coe_algebraMap, smul_smul, ← add_smul, Complex.re_add_im]
    rw [hsec]
    exact mdifferentiableAt_add_section
      ((Complex.reCLM.mdifferentiableAt.comp z (hc_diff j)).smul_section (hframe_diff j))
      ((Complex.imCLM.mdifferentiableAt.comp z (hc_diff j)).smul_section
        ((hframe_diff j).const_smul_section Complex.I))
  have hsum_diff : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F))
      (T% (∑ j, c j • frame j)) z := by
    simpa [Finset.sum_apply] using
      MDifferentiableAt.sum_section (s := Finset.univ) fun j _ ↦ hterm_diff j
  have hσ_diff : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% σ) z :=
    ((show ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% σ) from by simpa using hσ)
      z).mdifferentiableAt (by simp)
  rw [(chernConnection E F V h hI).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hσ_diff hsum_diff Filter.univ_mem hσ_eq,
    TauCeti.Manifold.covariantDerivative_sum
      (chernConnection E F V h hI).isCovariantDerivativeOnUniv (mem_univ z)
      (fun j _ ↦ hterm_diff j)]
  simp only [modelExpr, sum_apply, add_apply, comp_apply, complexSMulRightCLM_apply, smul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [leibniz_complex_chernConnection E F V h hI (hc_diff j) (hframe_diff j) v, add_comm,
    chernConnection_frame_eq_sum h hI hframe hz j v]
  congr 1; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hkj := congrFun (congrFun
    (holomorphicFrameConnectionForm_matrix_eq_inv_mul h hI e.open_baseSet hframe hz v) k) j
  rw [Matrix.of_apply] at hkj
  rw [hkj, Matrix.mul_apply, smul_smul, Finset.mul_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc]; rfl

end Construction
end ChernConnectionAndGram
end HermitianManifold
