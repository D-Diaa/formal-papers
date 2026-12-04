/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE file.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DeRham.DegreeZero
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Smoothness
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Chern–Weil Power-Sum Forms and Curvature Algebra

This module develops the foundational algebra and differential-form constructions for Chern–Weil
theory on the tangent bundle of a smooth manifold `M` modeled on a finite-dimensional real normed
space `E`. It provides degree-casting helpers, exact algebraic quadrature on `[0, 1]` via Lagrange
interpolation, wedge powers and trace cyclicity for endomorphism-valued alternating forms on
finite-dimensional real topological vector spaces, and the global basis-independent power-sum
Chern–Weil `2r`-forms `tr(Ω^r)` of a smooth tangent connection.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `ChernWeil.castSmoothForm` and `ChernWeil.constZeroForm`: degree casts and constant `0`-forms.
* `ChernWeil.polyInt01` and `ChernWeil.lagrangeWeight`: algebraic integration of real polynomials
  on `[0, 1]` and its Lagrange quadrature weights at integer nodes.
* `ChernWeil.wedgeMulPow`, `ChernWeil.compEndList`, and `ChernWeil.clmTrace`: iterated wedge
  powers, pointwise endomorphism compositions, and continuous linear trace for `End(V)`-valued
  alternating forms.
* `ChernWeil.SmoothTangentConnection`: a smooth (`C^∞`) covariant derivative on the tangent bundle
  of `M`.
* `ChernWeil.curvTwoFormAt`, `ChernWeil.compCurvMap`, and `ChernWeil.compCurv`: pointwise curvature
  `2`-form and iterated curvature endomorphism compositions.
* `ChernWeil.chernWeilPowerForm`: the global smooth basis-independent power-sum Chern–Weil
  `2r`-form `tr(Ω^r)` associated to a smooth tangent connection.

## Main results

* `ChernWeil.polyInt01_derivative` and `ChernWeil.polyInt01_eq_sum_lagrangeWeight`: fundamental
  theorem of calculus and exact Lagrange quadrature for real polynomials on `[0, 1]`.
* `ChernWeil.wedgeMulPow_apply_eq_sum` and `ChernWeil.clmTrace_wedgeMul_comm`: explicit
  permutation formula for wedge powers and graded cyclicity of trace for `End(E)`-valued forms.
* `ChernWeil.chernWeilPowerForm_apply`, `ChernWeil.chernWeilPowerForm_zero`,
  `ChernWeil.chernWeilPowerForm_one_apply`, and `ChernWeil.chernWeilPowerForm_two_apply`:
  explicit evaluations of `tr(Ω^r)` in general and in low degrees `r = 0, 1, 2`.
* `ChernWeil.chernWeilPowerForm_eq_zero_of_trace_and_sq_zero`: vanishing of `tr(R)` and `Ω ∧ Ω`
  implies vanishing of all positive-degree power-sum Chern–Weil forms `tr(Ω^r)` (`r ≥ 1`).
-/

public section

noncomputable section

open Bundle FiberBundle Filter Module Polynomial Set TauCeti
open scoped ContDiff Manifold Topology

namespace ChernWeil

/-! ### Degree casting and constant zero-forms -/

section BasicFormHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Cast a smooth real-valued differential form along an equality of degrees. -/
def castSmoothForm {k l : ℕ} (h : k = l) (φ : SmoothForm I M ℝ k) : SmoothForm I M ℝ l :=
  LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) h φ

@[simp]
theorem castSmoothForm_apply {k l : ℕ} (h : k = l) (φ : SmoothForm I M ℝ k) (x : M)
    (v : Fin l → TangentSpace I x) :
    (castSmoothForm h φ).1 x v = φ.1 x (v ∘ Fin.cast h) :=
  SmoothForm.cast_apply h φ x v

@[simp]
theorem castSmoothForm_rfl {k : ℕ} (φ : SmoothForm I M ℝ k) :
    castSmoothForm rfl φ = φ := by
  ext x v
  simp

@[simp]
theorem castSmoothForm_castSmoothForm {k l m : ℕ} (h : k = l) (h' : l = m)
    (φ : SmoothForm I M ℝ k) :
    castSmoothForm h' (castSmoothForm h φ) = castSmoothForm (h.trans h') φ := by
  ext x v
  simp [Function.comp_def]

@[simp]
theorem castSmoothForm_zero {k l : ℕ} (h : k = l) :
    castSmoothForm (I := I) (M := M) h 0 = 0 :=
  map_zero _

@[simp]
theorem castSmoothForm_add {k l : ℕ} (h : k = l) (φ ψ : SmoothForm I M ℝ k) :
    castSmoothForm h (φ + ψ) = castSmoothForm h φ + castSmoothForm h ψ :=
  map_add _ φ ψ

@[simp]
theorem castSmoothForm_sub {k l : ℕ} (h : k = l) (φ ψ : SmoothForm I M ℝ k) :
    castSmoothForm h (φ - ψ) = castSmoothForm h φ - castSmoothForm h ψ :=
  map_sub _ φ ψ

@[simp]
theorem castSmoothForm_smul {k l : ℕ} (h : k = l) (c : ℝ) (φ : SmoothForm I M ℝ k) :
    castSmoothForm h (c • φ) = c • castSmoothForm h φ :=
  map_smul _ c φ

theorem mextDerivₗ_castSmoothForm {k l : ℕ} (h : k = l) (φ : SmoothForm I M ℝ k) :
    have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    mextDerivₗ I l (castSmoothForm h φ) =
      castSmoothForm (congrArg (· + 1) h) (mextDerivₗ I k φ) := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  exact SmoothForm.mextDerivₗ_cast h φ

theorem castSmoothForm_mem_closedForms {k l : ℕ} (h : k = l) {φ : SmoothForm I M ℝ k}
    (hφ : φ ∈ closedForms I M k) :
    castSmoothForm h φ ∈ closedForms I M l := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  rw [mem_closedForms_iff_mextDerivₗ_eq_zero] at hφ ⊢
  rw [mextDerivₗ_castSmoothForm, hφ, castSmoothForm_zero]

theorem castSmoothForm_mem_exactForms {k l : ℕ} (h : k = l) {φ : SmoothForm I M ℝ k}
    (hφ : φ ∈ exactForms I M k) :
    castSmoothForm h φ ∈ exactForms I M l := by
  subst h
  simpa using hφ

end BasicFormHelpers

/-- The constant smooth `0`-form on `M` with value `c : ℝ`. -/
def constZeroForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (c : ℝ) : SmoothForm I M ℝ 0 :=
  SmoothForm.ofFunction (I := I) (M := M) (F := ℝ) ⟨fun _ ↦ c, contMDiff_const⟩

section ConstZeroForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Evaluation of `constZeroForm`. -/
@[simp]
theorem constZeroForm_apply (c : ℝ) (x : M) (v : Fin 0 → TangentSpace I x) :
    (constZeroForm I M c).1 x v = c := by
  have h := SmoothForm.coe_ofFunction (I := I) (M := M) (F := ℝ) ⟨fun _ ↦ c, contMDiff_const⟩
  change ((SmoothForm.ofFunction (I := I) (M := M) (F := ℝ)
    ⟨fun _ ↦ c, contMDiff_const⟩ : RoughForm I M ℝ 0) x v) = c
  rw [h, RoughForm.ofFunction_apply]
  rfl

/-- Every constant `0`-form is closed. -/
theorem constZeroForm_mem_closedForms (c : ℝ) :
    constZeroForm I M c ∈ closedForms I M 0 := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  rw [mem_closedForms_zero_iff]
  simp only [constZeroForm_apply]
  exact IsLocallyConstant.const c

end ConstZeroForm

/-! ### Polynomial quadrature on `[0, 1]` -/

section PolynomialQuadrature

/-- Exact integral `∫₀¹ p(t) dt` of a real polynomial, defined algebraically on coefficients. -/
def polyInt01 (p : ℝ[X]) : ℝ :=
  ∑ m ∈ Finset.range (p.natDegree + 1), p.coeff m / (m + 1 : ℝ)

/-- Expanding `polyInt01` as a sum over any range covering `p.natDegree`. -/
theorem polyInt01_eq_sum_of_natDegree_le {p : ℝ[X]} {N : ℕ} (hN : p.natDegree ≤ N) :
    polyInt01 p = ∑ m ∈ Finset.range (N + 1), p.coeff m / (m + 1 : ℝ) := by
  unfold polyInt01
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) ?_
  intro m _ hm
  have hgt : p.natDegree < m := by
    simp only [Finset.mem_range, not_lt] at hm
    omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_div]

/-- Additivity of the algebraic polynomial integral on `[0, 1]`. -/
@[simp]
theorem polyInt01_add (p q : ℝ[X]) :
    polyInt01 (p + q) = polyInt01 p + polyInt01 q := by
  let N := max p.natDegree q.natDegree
  have hp : p.natDegree ≤ N := le_max_left _ _
  have hq : q.natDegree ≤ N := le_max_right _ _
  have hpq : (p + q).natDegree ≤ N := (Polynomial.natDegree_add_le p q).trans (le_refl N)
  rw [polyInt01_eq_sum_of_natDegree_le hpq, polyInt01_eq_sum_of_natDegree_le hp,
    polyInt01_eq_sum_of_natDegree_le hq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Polynomial.coeff_add, add_div]

/-- Scalar homogeneity of the algebraic polynomial integral on `[0, 1]`. -/
@[simp]
theorem polyInt01_smul (c : ℝ) (p : ℝ[X]) :
    polyInt01 (c • p) = c * polyInt01 p := by
  have hcp : (c • p).natDegree ≤ p.natDegree := Polynomial.natDegree_smul_le c p
  rw [polyInt01_eq_sum_of_natDegree_le hcp, polyInt01, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_eq_C_mul, Polynomial.coeff_C_mul, mul_div_assoc]

/-- Finite-sum linearity of `polyInt01`. -/
theorem polyInt01_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) :
    polyInt01 (∑ i ∈ s, f i) = ∑ i ∈ s, polyInt01 (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [polyInt01]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, polyInt01_add, ih, Finset.sum_insert ha]

/-- Fundamental theorem of calculus for `polyInt01`. -/
@[simp]
theorem polyInt01_derivative (p : ℝ[X]) :
    polyInt01 (Polynomial.derivative p) = p.eval 1 - p.eval 0 := by
  have hdeg : (Polynomial.derivative p).natDegree ≤ p.natDegree :=
    (Polynomial.natDegree_derivative_le p).trans (Nat.sub_le _ _)
  rw [polyInt01_eq_sum_of_natDegree_le hdeg]
  have hsum : ∑ m ∈ Finset.range (p.natDegree + 1),
      (Polynomial.derivative p).coeff m / (m + 1 : ℝ) =
      ∑ m ∈ Finset.range (p.natDegree + 1), p.coeff (m + 1) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.coeff_derivative]
    have hne : (m + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  rw [hsum]
  have heval1 : p.eval 1 = ∑ m ∈ Finset.range (p.natDegree + 1), p.coeff m := by
    rw [Polynomial.eval_eq_sum_range]
    simp
  have hshift :
      ∑ m ∈ Finset.range (p.natDegree + 2), p.coeff m =
        ∑ m ∈ Finset.range (p.natDegree + 1), p.coeff (m + 1) + p.coeff 0 := by
    rw [Finset.sum_range_succ', add_comm]
  have htop : ∑ m ∈ Finset.range (p.natDegree + 2), p.coeff m =
      ∑ m ∈ Finset.range (p.natDegree + 1), p.coeff m := by
    rw [Finset.sum_range_succ,
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self p.natDegree), add_zero]
  have heval0 : p.eval 0 = p.coeff 0 := (Polynomial.coeff_zero_eq_eval_zero p).symm
  linarith

/-- Quadrature weight for the `i`-th node `0, 1, ..., D` on `[0, 1]`. -/
def lagrangeWeight (D : ℕ) (i : Fin (D + 1)) : ℝ :=
  polyInt01 (Lagrange.basis (Finset.univ : Finset (Fin (D + 1))) (fun j : Fin (D + 1) ↦ (j : ℝ)) i)

/-- Exact Lagrange quadrature formula on `[0, 1]` for polynomials of degree at most `D`. -/
theorem polyInt01_eq_sum_lagrangeWeight {D : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ D) :
    polyInt01 p = ∑ i : Fin (D + 1), lagrangeWeight D i * p.eval (i : ℝ) := by
  have hinj : Set.InjOn (fun j : Fin (D + 1) ↦ (j : ℝ)) (Finset.univ : Finset (Fin (D + 1))) := by
    intro a _ b _ hab
    exact Fin.ext (Nat.cast_injective hab)
  have hdeg : p.degree < ((Finset.univ : Finset (Fin (D + 1))).card : WithBot ℕ) := by
    simp only [Finset.card_univ, Fintype.card_fin]
    have hlt : (p.natDegree : WithBot ℕ) < ((D + 1 : ℕ) : WithBot ℕ) := by
      exact_mod_cast Nat.lt_succ_of_le hp
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree hlt
  have hinterp := Lagrange.eq_interpolate (f := p) hinj hdeg
  conv_lhs => rw [hinterp]
  rw [Lagrange.interpolate_apply, polyInt01_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← smul_eq_C_mul, polyInt01_smul, mul_comm, lagrangeWeight]

end PolynomialQuadrature

/-! ### Algebraic wedge-power and trace lemmas -/

section WedgeAlgebra

/-- Any bilinear map between finite-dimensional real Hausdorff topological vector spaces is
jointly continuous. -/
private theorem continuous_bilinear_of_finiteDimensional {U W Z : Type*}
    [AddCommGroup U] [Module ℝ U] [TopologicalSpace U] [IsTopologicalAddGroup U]
    [ContinuousSMul ℝ U] [T2Space U] [FiniteDimensional ℝ U]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul ℝ W] [T2Space W] [FiniteDimensional ℝ W]
    [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    [ContinuousSMul ℝ Z] (B : U →ₗ[ℝ] W →ₗ[ℝ] Z) :
    Continuous (fun p : U × W ↦ B p.1 p.2) := by
  let bU := Module.finBasis ℝ U
  let bW := Module.finBasis ℝ W
  have hfun : (fun p : U × W ↦ B p.1 p.2) = fun p : U × W ↦
      ∑ i : Fin (Module.finrank ℝ U), ∑ j : Fin (Module.finrank ℝ W),
        (bU.coord i p.1 * bW.coord j p.2) • B (bU i) (bW j) := by
    funext p
    have hp1 : p.1 = ∑ i, bU.coord i p.1 • bU i := (bU.sum_repr p.1).symm
    have hp2 : p.2 = ∑ j, bW.coord j p.2 • bW j := (bW.sum_repr p.2).symm
    calc B p.1 p.2
        = B (∑ i, bU.coord i p.1 • bU i) p.2 := by rw [← hp1]
      _ = ∑ i, bU.coord i p.1 • B (bU i) p.2 := by
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      _ = ∑ i, bU.coord i p.1 • B (bU i) (∑ j, bW.coord j p.2 • bW j) := by rw [← hp2]
      _ = ∑ i, ∑ j, (bU.coord i p.1 * bW.coord j p.2) • B (bU i) (bW j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
  have hsum : ∀ {ι : Type} (s : Finset ι) (f : ι → U × W → Z),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun p ↦ ∑ i ∈ s, f i p) := by
    intro ι s f hf
    classical
    induction s using Finset.induction with
    | empty =>
      simpa using (continuous_const : Continuous (fun _ : U × W ↦ (0 : Z)))
    | insert a s ha ih =>
      have hfn : (fun p ↦ ∑ i ∈ insert a s, f i p) = fun p ↦ f a p + ∑ i ∈ s, f i p := by
        funext p
        exact Finset.sum_insert ha
      rw [hfn]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  rw [hfun]
  refine hsum Finset.univ _ fun i _ ↦ hsum Finset.univ _ fun j _ ↦ ?_
  have hi : Continuous (fun p : U × W ↦ bU.coord i p.1) :=
    (LinearMap.continuous_of_finiteDimensional (bU.coord i)).comp continuous_fst
  have hj : Continuous (fun p : U × W ↦ bW.coord j p.2) :=
    (LinearMap.continuous_of_finiteDimensional (bW.coord j)).comp continuous_snd
  exact (hi.mul hj).smul continuous_const

/-- Pointwise composition of `r` endomorphisms evaluated on consecutive pairs of `w`. -/
def compEndList {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] (Ω : V [⋀^Fin 2]→L[ℝ] (V →L[ℝ] V)) :
    (r : ℕ) → (Fin (2 * r) → V) → (V →L[ℝ] V)
  | 0, _ => 1
  | r + 1, w =>
    compEndList Ω r (fun i ↦ w (Fin.castAdd 2 i)) *
      Ω ![w ⟨2 * r, by omega⟩, w ⟨2 * r + 1, by omega⟩]

/-- Base case of `compEndList`. -/
@[simp]
theorem compEndList_zero {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] (Ω : V [⋀^Fin 2]→L[ℝ] (V →L[ℝ] V))
    (w : Fin 0 → V) :
    compEndList Ω 0 w = 1 := by
  rfl

/-- Recursive step of `compEndList`. -/
theorem compEndList_succ {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] (Ω : V [⋀^Fin 2]→L[ℝ] (V →L[ℝ] V)) (r : ℕ)
    (w : Fin (2 * (r + 1)) → V) :
    compEndList Ω (r + 1) w =
      compEndList Ω r (fun i ↦ w (Fin.castAdd 2 i)) *
        Ω ![w ⟨2 * r, by omega⟩, w ⟨2 * r + 1, by omega⟩] := by
  rfl

/-- Continuous bilinear multiplication on `V →L[ℝ] V` for a finite-dimensional real Hausdorff
topological vector space `V`. -/
private def clmMul (V : Type*) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] :
    (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f ↦ LinearMap.toContinuousLinearMap
        { toFun := fun g ↦ f * g
          map_add' := fun g₁ g₂ ↦ mul_add f g₁ g₂
          map_smul' := fun c g ↦ mul_smul_comm c f g }
      map_add' := fun f₁ f₂ ↦ by
        ext g v
        simp [add_mul]
      map_smul' := fun c f ↦ by
        ext g v
        simp }

private theorem clmMul_continuous (V : Type*) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] :
    Continuous (Function.uncurry fun f g : V →L[ℝ] V ↦ clmMul V f g) := by
  let B : (V →L[ℝ] V) →ₗ[ℝ] (V →L[ℝ] V) →ₗ[ℝ] (V →L[ℝ] V) :=
    (ContinuousLinearMap.coeLM ℝ).comp (clmMul V).toLinearMap
  exact continuous_bilinear_of_finiteDimensional B

/-- Continuous linear trace functional on `V →L[ℝ] V`. -/
def clmTrace (V : Type*) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] :
    (V →L[ℝ] V) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((LinearMap.trace ℝ V).comp (ContinuousLinearMap.coeLM ℝ))

section TVSAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]

@[simp]
private theorem clmMul_apply (f g : V →L[ℝ] V) : clmMul V f g = f * g := rfl

/-- Recursive `r`-th wedge power of an `End(V)`-valued `2`-form. -/
def wedgeMulPow (Ω : V [⋀^Fin 2]→L[ℝ] (V →L[ℝ] V)) :
    (r : ℕ) → V [⋀^Fin (2 * r)]→L[ℝ] (V →L[ℝ] V)
  | 0 => ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) (1 : V →L[ℝ] V)
  | r + 1 =>
    ContinuousAlternatingMap.pairedWedge (clmMul V) (clmMul_continuous V) (wedgeMulPow Ω r) Ω

/-- The zeroth wedge power of an `End(V)`-valued `2`-form is the constant identity `0`-form. -/
@[simp]
theorem wedgeMulPow_zero (Ω : V [⋀^Fin 2]→L[ℝ] (V →L[ℝ] V)) (v : Fin 0 → V) :
    wedgeMulPow Ω 0 v = 1 := by
  rfl

/-- Explicit signed-permutation expansion for the `r`-th wedge power of an `End(V)`-valued
`2`-form. -/
theorem wedgeMulPow_apply_eq_sum (Ω : V [⋀^Fin 2]→L[ℝ] (V →L[ℝ] V)) (r : ℕ)
    (v : Fin (2 * r) → V) :
    wedgeMulPow Ω r v =
      (1 / (2 : ℝ) ^ r) • ∑ τ : Equiv.Perm (Fin (2 * r)),
        (Equiv.Perm.sign τ : ℝ) • compEndList Ω r (v ∘ τ) := by
  induction r with
  | zero =>
    simp [wedgeMulPow, compEndList]
  | succ r ih =>
    change ContinuousAlternatingMap.pairedWedge (clmMul V) (clmMul_continuous V)
      (wedgeMulPow Ω r) Ω v = _
    rw [ContinuousAlternatingMap.pairedWedge_apply]
    simp only [Nat.factorial_two, Nat.cast_ofNat, clmMul_apply]
    have hinner :
        ∑ ρ : Equiv.Perm (Fin (2 * r + 2)),
          Equiv.Perm.sign ρ •
            (wedgeMulPow Ω r (fun i ↦ v (ρ (Fin.castAdd 2 i))) *
              Ω (fun j ↦ v (ρ (Fin.natAdd (2 * r) j)))) =
        (1 / (2 : ℝ) ^ r) •
          ∑ σ : Equiv.Perm (Fin (2 * r)),
            ∑ ρ : Equiv.Perm (Fin (2 * r + 2)),
              ((Equiv.Perm.sign ρ : ℝ) * (Equiv.Perm.sign σ : ℝ)) •
                (compEndList Ω r (fun i ↦ v (ρ (Fin.castAdd 2 (σ i)))) *
                  Ω ![v (ρ ⟨2 * r, by omega⟩), v (ρ ⟨2 * r + 1, by omega⟩)]) := by
      rw [Finset.sum_comm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [ih (fun i ↦ v (ρ (Fin.castAdd 2 i)))]
      have hvec : (fun j : Fin 2 ↦ v (ρ (Fin.natAdd (2 * r) j))) =
          ![v (ρ ⟨2 * r, by omega⟩), v (ρ ⟨2 * r + 1, by omega⟩)] := by
        ext j
        fin_cases j <;> rfl
      rw [hvec, smul_mul_assoc, Finset.sum_mul, smul_comm, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [smul_mul_assoc, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, smul_smul]
      rfl
    rw [hinner, smul_smul]
    have hreidx (σ : Equiv.Perm (Fin (2 * r))) :
        ∑ ρ : Equiv.Perm (Fin (2 * r + 2)),
          ((Equiv.Perm.sign ρ : ℝ) * (Equiv.Perm.sign σ : ℝ)) •
            (compEndList Ω r (fun i ↦ v (ρ (Fin.castAdd 2 (σ i)))) *
              Ω ![v (ρ ⟨2 * r, by omega⟩), v (ρ ⟨2 * r + 1, by omega⟩)]) =
        ∑ τ : Equiv.Perm (Fin (2 * r + 2)),
          (Equiv.Perm.sign τ : ℝ) • compEndList Ω (r + 1) (v ∘ τ) := by
      let eσ : Equiv.Perm (Fin (2 * r + 2)) :=
        Equiv.permCongr finSumFinEquiv (Equiv.Perm.sumCongrHom (Fin (2 * r)) (Fin 2) (σ, 1))
      have heσ_cast (i : Fin (2 * r)) : eσ (Fin.castAdd 2 i) = Fin.castAdd 2 (σ i) := by
        simp [eσ]
      have heσ_nat (j : Fin 2) : eσ (Fin.natAdd (2 * r) j) = Fin.natAdd (2 * r) j := by
        simp [eσ]
      have hsign_eσ : Equiv.Perm.sign eσ = Equiv.Perm.sign σ := by
        simp [eσ]
      refine Fintype.sum_equiv (Equiv.mulRight eσ) _ _ fun ρ ↦ ?_
      have hmul_eq : (Equiv.mulRight eσ) ρ = ρ * eσ := rfl
      rw [hmul_eq, map_mul, hsign_eσ, Units.val_mul, Int.cast_mul]
      congr 1
      simp only [compEndList, Function.comp_apply, Equiv.Perm.coe_mul]
      have h1 : (fun i : Fin (2 * r) ↦ v (ρ (eσ (Fin.castAdd 2 i)))) =
          fun i ↦ v (ρ (Fin.castAdd 2 (σ i))) := by
        ext i; rw [heσ_cast]
      have h2 : eσ ⟨2 * r, by omega⟩ = ⟨2 * r, by omega⟩ := by
        simpa [Fin.natAdd] using heσ_nat 0
      have h3 : eσ ⟨2 * r + 1, by omega⟩ = ⟨2 * r + 1, by omega⟩ := by
        simpa [Fin.natAdd] using heσ_nat 1
      rw [h1, h2, h3]
    simp_rw [hreidx]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    have hfac : ((2 * r).factorial : ℝ) ≠ 0 := by positivity
    have hpow : (2 : ℝ) ^ r ≠ 0 := by positivity
    rw [pow_succ]
    field_simp [hfac, hpow]

/-- Evaluation of `clmTrace` as `LinearMap.trace`. -/
@[simp]
theorem clmTrace_apply (f : V →L[ℝ] V) :
    clmTrace V f = LinearMap.trace ℝ V (f : V →ₗ[ℝ] V) := by
  simp [clmTrace]

/-- Cyclicity of `clmTrace` for composition of continuous endomorphisms. -/
theorem clmTrace_mul_comm (f g : V →L[ℝ] V) :
    clmTrace V (f * g) = clmTrace V (g * f) := by
  simp only [clmTrace_apply, ContinuousLinearMap.toLinearMap_mul]
  exact LinearMap.trace_mul_comm ℝ (f : V →ₗ[ℝ] V) (g : V →ₗ[ℝ] V)

end TVSAlgebra

section NormedAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional real normed space, the `(r + 1)`-st wedge power agrees with the
multiplicative wedge product `(wedgeMulPow Ω r).wedgeMul Ω`. -/
@[simp]
theorem wedgeMulPow_succ (Ω : E [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E)) (r : ℕ) :
    wedgeMulPow Ω (r + 1) = (wedgeMulPow Ω r).wedgeMul Ω := by
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  change ContinuousAlternatingMap.pairedWedge (clmMul E) (clmMul_continuous E)
    (wedgeMulPow Ω r) Ω v = ((wedgeMulPow Ω r).wedgeMul Ω) v
  rw [ContinuousAlternatingMap.wedgeMul_def, ContinuousAlternatingMap.pairedWedge_apply,
    ContinuousAlternatingMap.pairedWedge_apply]
  simp only [clmMul_apply, ContinuousLinearMap.mul_apply']

/-- Graded cyclicity of trace for `End(E)`-valued alternating forms. -/
theorem clmTrace_wedgeMul_comm {k l : ℕ}
    (φ : E [⋀^Fin k]→L[ℝ] (E →L[ℝ] E)) (ψ : E [⋀^Fin l]→L[ℝ] (E →L[ℝ] E))
    (v : Fin (k + l) → E) :
    clmTrace E (φ.wedgeMul ψ v) =
      (-1 : ℝ) ^ (k * l) * clmTrace E (ψ.wedgeMul φ (v ∘ Fin.cast (Nat.add_comm l k))) := by
  let μ : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) →L[ℝ] ℝ :=
    ContinuousLinearMap.postcomp (E →L[ℝ] E) (clmTrace E) ∘SL
      ContinuousLinearMap.mul ℝ (E →L[ℝ] E)
  have hsymm : ∀ a b : E →L[ℝ] E, μ a b = μ b a := fun a b ↦ clmTrace_mul_comm a b
  have h1 : clmTrace E (φ.wedgeMul ψ v) =
      ContinuousAlternatingMap.pairedWedge μ μ.continuous₂ φ ψ v := by
    rw [ContinuousAlternatingMap.wedgeMul_def]
    have hpost := ContinuousAlternatingMap.pairedWedge_postcomp (clmTrace E)
      (ContinuousLinearMap.mul ℝ (E →L[ℝ] E)) (ContinuousLinearMap.mul ℝ (E →L[ℝ] E)).continuous₂
      φ ψ
    have hcongr := congrArg (fun g ↦ g v) hpost.symm
    simpa only [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply]
      using hcongr
  have h2 : clmTrace E (ψ.wedgeMul φ (v ∘ Fin.cast (Nat.add_comm l k))) =
      ContinuousAlternatingMap.pairedWedge μ μ.continuous₂ ψ φ (v ∘ Fin.cast (Nat.add_comm l k))
        := by
    rw [ContinuousAlternatingMap.wedgeMul_def]
    have hpost := ContinuousAlternatingMap.pairedWedge_postcomp (clmTrace E)
      (ContinuousLinearMap.mul ℝ (E →L[ℝ] E)) (ContinuousLinearMap.mul ℝ (E →L[ℝ] E)).continuous₂
      ψ φ
    have hcongr := congrArg (fun g ↦ g (v ∘ Fin.cast (Nat.add_comm l k))) hpost.symm
    simpa only [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply]
      using hcongr
  rw [h1, h2, ContinuousAlternatingMap.pairedWedge_comm μ.continuous₂ hsymm φ ψ v, smul_eq_mul]

end NormedAlgebra

end WedgeAlgebra

/-! ### Smooth tangent connections and power-sum Chern–Weil forms -/

/-- A smooth covariant derivative on the tangent bundle of `M`. -/
structure SmoothTangentConnection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] where
  /-- The underlying covariant derivative on the tangent bundle. -/
  conn : CovariantDerivative I E (TangentSpace I : M → Type _)
  /-- Smoothness (`C^∞`) of the covariant derivative. -/
  smooth : CovariantDerivative.ContMDiffCovariantDerivative conn ∞

attribute [instance] SmoothTangentConnection.smooth

section PowerForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Pointwise composition of `r` curvature endomorphisms along a tuple of tangent vectors. -/
def compCurvMap (D : SmoothTangentConnection I M) (x : M) :
    (r : ℕ) → (Fin (2 * r) → TangentSpace I x) → Module.End ℝ (TangentSpace I x)
  | 0, _ => LinearMap.id
  | r + 1, w =>
    (compCurvMap D x r (fun i ↦ w (Fin.castAdd 2 i))).comp
      (D.conn.curvatureTensor x (w ⟨2 * r, by omega⟩) (w ⟨2 * r + 1, by omega⟩))

/-- Base case of `compCurvMap`. -/
@[simp]
theorem compCurvMap_zero (D : SmoothTangentConnection I M) (x : M)
    (w : Fin 0 → TangentSpace I x) :
    compCurvMap D x 0 w = LinearMap.id := by
  rfl

/-- Recursive step of `compCurvMap`. -/
theorem compCurvMap_succ (D : SmoothTangentConnection I M) (x : M) (r : ℕ)
    (w : Fin (2 * (r + 1)) → TangentSpace I x) :
    compCurvMap D x (r + 1) w =
      (compCurvMap D x r (fun i ↦ w (Fin.castAdd 2 i))).comp
        (D.conn.curvatureTensor x (w ⟨2 * r, by omega⟩) (w ⟨2 * r + 1, by omega⟩)) := by
  rfl

/-- Pointwise composition of `r` curvature endomorphisms evaluated on `v ∘ τ`. -/
def compCurv (D : SmoothTangentConnection I M) (x : M) {r : ℕ}
    (v : Fin (2 * r) → TangentSpace I x) (τ : Equiv.Perm (Fin (2 * r))) :
    Module.End ℝ (TangentSpace I x) :=
  compCurvMap D x r (v ∘ τ)

/-- Unfolding lemma for `compCurv`. -/
theorem compCurv_def (D : SmoothTangentConnection I M) (x : M) {r : ℕ}
    (v : Fin (2 * r) → TangentSpace I x) (τ : Equiv.Perm (Fin (2 * r))) :
    compCurv D x v τ = compCurvMap D x r (v ∘ τ) := by
  rfl

/-- Degree-zero evaluation of `compCurv`. -/
@[simp]
theorem compCurv_zero (D : SmoothTangentConnection I M) (x : M)
    (v : Fin 0 → TangentSpace I x) (τ : Equiv.Perm (Fin 0)) :
    compCurv (r := 0) D x v τ = LinearMap.id := by
  rfl

/-- Degree-one evaluation of `compCurv`. -/
@[simp]
theorem compCurv_one (D : SmoothTangentConnection I M) (x : M)
    (v : Fin 2 → TangentSpace I x) (τ : Equiv.Perm (Fin 2)) :
    compCurv (r := 1) D x v τ = D.conn.curvatureTensor x (v (τ 0)) (v (τ 1)) := by
  simp [compCurv, compCurvMap]

/-- Degree-two evaluation of `compCurv`. -/
@[simp]
theorem compCurv_two (D : SmoothTangentConnection I M) (x : M)
    (v : Fin 4 → TangentSpace I x) (τ : Equiv.Perm (Fin 4)) :
    compCurv (r := 2) D x v τ =
      (D.conn.curvatureTensor x (v (τ 0)) (v (τ 1))).comp
        (D.conn.curvatureTensor x (v (τ 2)) (v (τ 3))) := by
  simp [compCurv, compCurvMap]

/-- The pointwise curvature `2`-form of `D` at `x`, valued in `End(T_x M)`. -/
def curvTwoFormAt (D : SmoothTangentConnection I M) (x : M) :
    TangentSpace I x [⋀^Fin 2]→L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x) :=
  have := FiberBundle.t2Space E (TangentSpace I) x
  have := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let alt : AlternatingMap ℝ (TangentSpace I x) (TangentSpace I x →L[ℝ] TangentSpace I x) (Fin 2) :=
    { toFun := fun v ↦ D.conn.curvatureTensorCLM x (v 0) (v 1)
      map_update_add' := fun f i u w ↦ by
        fin_cases i
        · simp [Function.update]
        · simp [Function.update]
      map_update_smul' := fun f i c u ↦ by
        fin_cases i
        · simp [Function.update]
        · simp [Function.update]
      map_eq_zero_of_eq' := fun v i j hij hneq ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hneq
        · ext w
          have h01 : v 0 = v 1 := hij
          simp only [CovariantDerivative.curvatureTensorCLM_apply, _root_.zero_apply]
          rw [h01, CovariantDerivative.curvatureTensor_self]
          rfl
        · ext w
          have h10 : v 1 = v 0 := hij
          simp only [CovariantDerivative.curvatureTensorCLM_apply, _root_.zero_apply]
          rw [h10, CovariantDerivative.curvatureTensor_self]
          rfl
        · exact absurd rfl hneq }
  let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      (TangentSpace I x →L[ℝ] TangentSpace I x) :=
    (ContinuousLinearMap.coeLM ℝ).comp (D.conn.curvatureTensorCLM x).toLinearMap
  have hcont : Continuous alt.toFun := by
    have hpair : Continuous (fun v : Fin 2 → TangentSpace I x ↦ (v 0, v 1)) :=
      (continuous_apply (0 : Fin 2)).prodMk (continuous_apply (1 : Fin 2))
    exact (continuous_bilinear_of_finiteDimensional B).comp hpair
  ContinuousAlternatingMap.mk ⟨alt.toMultilinearMap, hcont⟩ alt.map_eq_zero_of_eq'

/-- Pointwise evaluation of `curvTwoFormAt` in terms of `curvatureTensorCLM`. -/
@[simp]
theorem curvTwoFormAt_apply (D : SmoothTangentConnection I M) (x : M)
    (v : Fin 2 → TangentSpace I x) :
    curvTwoFormAt D x v = D.conn.curvatureTensorCLM x (v 0) (v 1) := by
  rfl

/-- Underlying linear map of `compEndList (curvTwoFormAt D x)` agrees with `compCurvMap D x`. -/
theorem compEndList_curvTwoFormAt_toLinearMap (D : SmoothTangentConnection I M) (x : M)
    (r : ℕ) (w : Fin (2 * r) → TangentSpace I x) :
    ((compEndList (curvTwoFormAt D x) r w : TangentSpace I x →L[ℝ] TangentSpace I x) :
      TangentSpace I x →ₗ[ℝ] TangentSpace I x) = compCurvMap D x r w := by
  induction r with
  | zero => rfl
  | succ r ih =>
    ext u
    simp only [compEndList, compCurvMap, ContinuousLinearMap.toLinearMap_mul,
      mul_apply_eq_comp, LinearMap.comp_apply, curvTwoFormAt_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, ContinuousLinearMap.coe_coe,
      CovariantDerivative.curvatureTensorCLM_apply]
    exact DFunLike.congr_fun (ih (fun i ↦ w (Fin.castAdd 2 i))) _

/-- The rough power-sum Chern–Weil `2r`-form `tr(Ω^r)` of a smooth tangent connection. -/
private def chernWeilPowerRoughForm (D : SmoothTangentConnection I M) (r : ℕ) :
    RoughForm I M ℝ (2 * r) :=
  fun x ↦
    have := FiberBundle.t2Space E (TangentSpace I) x
    have := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
    (clmTrace (TangentSpace I x)).compContinuousAlternatingMap
      (wedgeMulPow (curvTwoFormAt D x) r)

private theorem chernWeilPowerRoughForm_apply (D : SmoothTangentConnection I M) (r : ℕ) (x : M)
    (v : Fin (2 * r) → TangentSpace I x) :
    chernWeilPowerRoughForm D r x v =
      (1 / (2 : ℝ) ^ r) * ∑ τ : Equiv.Perm (Fin (2 * r)),
        (Equiv.Perm.sign τ : ℝ) * LinearMap.trace ℝ (TangentSpace I x) (compCurv D x v τ) := by
  have := FiberBundle.t2Space E (TangentSpace I) x
  have := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  simp only [chernWeilPowerRoughForm, ContinuousLinearMap.compContinuousAlternatingMap_coe,
    Function.comp_apply]
  rw [wedgeMulPow_apply_eq_sum, map_smul, map_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [map_smul, smul_eq_mul, clmTrace_apply, compEndList_curvTwoFormAt_toLinearMap, compCurv]

private theorem isSmoothForm_chernWeilPowerRoughForm (D : SmoothTangentConnection I M) (r : ℕ) :
    IsSmoothForm I ∞ (chernWeilPowerRoughForm D r) := by
  rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x₀ v
  let e := trivializationAt E (TangentSpace I) x₀
  let b := Module.finBasis ℝ E
  have hbase : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have hcurv_smooth (u w : E) (k : Fin (Module.finrank ℝ E)) :
      ContMDiffAt I I.tangent ∞
        (fun y ↦ TotalSpace.mk' E y
          (D.conn.curvatureTensor y (e.symm y u) (e.symm y w) (e.symm y (b k)))) x₀ := by
    have hX (z : E) : ContMDiffAt I I.tangent ∞ (fun y ↦ TotalSpace.mk' E y (e.symm y z)) x₀ :=
      (TauCeti.Manifold.contMDiffOn_symm_baseSet z).contMDiffAt (e.open_baseSet.mem_nhds hbase)
    exact D.conn.contMDiffAt_curvatureTensor le_rfl (hX u) (hX w) (hX (b k))
  have hcomp_smooth :
      ∀ (m : ℕ) (w : Fin (2 * m) → E) (k : Fin (Module.finrank ℝ E)),
        ContMDiffAt I I.tangent ∞
          (fun y ↦ TotalSpace.mk' E y
            (compCurvMap D y m (fun i ↦ e.symm y (w i)) (e.symm y (b k)))) x₀ := by
    intro m
    induction m with
    | zero =>
      intro w k
      simpa [compCurvMap] using
        (TauCeti.Manifold.contMDiffOn_symm_baseSet (e := e) (b k)).contMDiffAt
          (e.open_baseSet.mem_nhds hbase)
    | succ m ih =>
      intro w k
      have hlast :
          ContMDiffAt I I.tangent ∞
            (fun y ↦ TotalSpace.mk' E y
              (D.conn.curvatureTensor y (e.symm y (w ⟨2 * m, by omega⟩))
                (e.symm y (w ⟨2 * m + 1, by omega⟩)) (e.symm y (b k)))) x₀ :=
        hcurv_smooth _ _ k
      have hcoord (j : Fin (Module.finrank ℝ E)) :
          ContMDiffAt I 𝓘(ℝ, ℝ) ∞
            (fun y ↦ b.coord j
              (e.continuousLinearMapAt ℝ y
                (D.conn.curvatureTensor y (e.symm y (w ⟨2 * m, by omega⟩))
                  (e.symm y (w ⟨2 * m + 1, by omega⟩)) (e.symm y (b k))))) x₀ := by
        have htriv :
            ContMDiffAt I 𝓘(ℝ, E) ∞
              (fun y ↦ (e ⟨y, D.conn.curvatureTensor y (e.symm y (w ⟨2 * m, by omega⟩))
                (e.symm y (w ⟨2 * m + 1, by omega⟩)) (e.symm y (b k))⟩).2) x₀ :=
          ((e.contMDiffAt_section_iff hbase).1 hlast)
        have hcomp_j :
            ContMDiffAt I 𝓘(ℝ, ℝ) ∞
              (fun y ↦ b.coord j (e ⟨y, D.conn.curvatureTensor y (e.symm y (w ⟨2 * m, by omega⟩))
                (e.symm y (w ⟨2 * m + 1, by omega⟩)) (e.symm y (b k))⟩).2) x₀ :=
          (LinearMap.toContinuousLinearMap (b.coord j)).contDiff.contMDiff.contMDiffAt.comp x₀ htriv
        refine hcomp_j.congr_of_eventuallyEq ?_
        filter_upwards [e.open_baseSet.mem_nhds hbase] with y hy
        simp [e.continuousLinearMapAt_apply_of_mem ℝ hy]
      have hsum_eq :
          (fun y ↦ TotalSpace.mk' E y
            (compCurvMap D y (m + 1) (fun i ↦ e.symm y (w i)) (e.symm y (b k)))) =ᶠ[𝓝 x₀]
          fun y ↦ TotalSpace.mk' E y
            (∑ j : Fin (Module.finrank ℝ E),
              b.coord j (e.continuousLinearMapAt ℝ y
                (D.conn.curvatureTensor y (e.symm y (w ⟨2 * m, by omega⟩))
                  (e.symm y (w ⟨2 * m + 1, by omega⟩)) (e.symm y (b k)))) •
                compCurvMap D y m (fun i ↦ e.symm y (w (Fin.castAdd 2 i))) (e.symm y (b j))) := by
        filter_upwards [e.open_baseSet.mem_nhds hbase] with y hy
        congr 1
        simp only [compCurvMap, LinearMap.comp_apply]
        have hexp :
            D.conn.curvatureTensor y (e.symm y (w ⟨2 * m, by omega⟩))
              (e.symm y (w ⟨2 * m + 1, by omega⟩)) (e.symm y (b k)) =
            ∑ j : Fin (Module.finrank ℝ E),
              b.coord j (e.continuousLinearMapAt ℝ y
                (D.conn.curvatureTensor y (e.symm y (w ⟨2 * m, by omega⟩))
                  (e.symm y (w ⟨2 * m + 1, by omega⟩)) (e.symm y (b k)))) •
                e.symm y (b j) := by
          let z := D.conn.curvatureTensor y (e.symm y (w ⟨2 * m, by omega⟩))
            (e.symm y (w ⟨2 * m + 1, by omega⟩)) (e.symm y (b k))
          have h1 : e.symmL ℝ y (e.continuousLinearMapAt ℝ y z) = z :=
            e.symmL_continuousLinearMapAt hy z
          have h2 : e.continuousLinearMapAt ℝ y z =
              ∑ j, b.coord j (e.continuousLinearMapAt ℝ y z) • b j :=
            (b.sum_repr (e.continuousLinearMapAt ℝ y z)).symm
          calc z = e.symmL ℝ y (e.continuousLinearMapAt ℝ y z) := h1.symm
            _ = e.symmL ℝ y (∑ j, b.coord j (e.continuousLinearMapAt ℝ y z) • b j) :=
                congrArg (e.symmL ℝ y) h2
            _ = ∑ j, b.coord j (e.continuousLinearMapAt ℝ y z) • e.symm y (b j) := by
                rw [map_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [map_smul, e.symmL_apply hy]
        conv_lhs => rw [hexp]
        simp [map_sum, map_smul]
      refine ContMDiffAt.congr_of_eventuallyEq ?_ hsum_eq
      rw [e.contMDiffAt_section_iff hbase]
      have htriv_sum :
          (fun y ↦ (e ⟨y, ∑ j : Fin (Module.finrank ℝ E),
            b.coord j (e.continuousLinearMapAt ℝ y
              (D.conn.curvatureTensor y (e.symm y (w ⟨2 * m, by omega⟩))
                (e.symm y (w ⟨2 * m + 1, by omega⟩)) (e.symm y (b k)))) •
              compCurvMap D y m (fun i ↦ e.symm y (w (Fin.castAdd 2 i)))
                (e.symm y (b j))⟩).2) =ᶠ[𝓝 x₀]
          fun y ↦ ∑ j : Fin (Module.finrank ℝ E),
            b.coord j (e.continuousLinearMapAt ℝ y
              (D.conn.curvatureTensor y (e.symm y (w ⟨2 * m, by omega⟩))
                (e.symm y (w ⟨2 * m + 1, by omega⟩)) (e.symm y (b k)))) •
              (e ⟨y, compCurvMap D y m (fun i ↦ e.symm y (w (Fin.castAdd 2 i)))
                (e.symm y (b j))⟩).2 := by
        filter_upwards [e.open_baseSet.mem_nhds hbase] with y hy
        simp [← e.continuousLinearMapAt_apply_of_mem ℝ hy, map_sum, map_smul]
      refine ContMDiffAt.congr_of_eventuallyEq ?_ htriv_sum
      exact ContMDiffAt.sum fun j _ ↦
        (hcoord j).smul ((e.contMDiffAt_section_iff hbase).1 (ih (fun i ↦ w (Fin.castAdd 2 i)) j))
  have htr_smooth (τ : Equiv.Perm (Fin (2 * r))) :
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        (fun y ↦ LinearMap.trace ℝ (TangentSpace I y)
          (compCurv D y (fun i ↦ e.symm y (v i)) τ)) x₀ := by
    have htr_eq :
        (fun y ↦ LinearMap.trace ℝ (TangentSpace I y)
          (compCurv D y (fun i ↦ e.symm y (v i)) τ)) =ᶠ[𝓝 x₀]
        fun y ↦ ∑ k : Fin (Module.finrank ℝ E),
          b.coord k (e ⟨y, compCurvMap D y r (fun i ↦ e.symm y (v (τ i))) (e.symm y (b k))⟩).2 := by
      filter_upwards [e.open_baseSet.mem_nhds hbase] with y hy
      let by_ : Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I y) :=
        b.map (e.continuousLinearEquivAt ℝ y hy).symm.toLinearEquiv
      rw [LinearMap.trace_eq_matrix_trace ℝ by_, Matrix.trace]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, by_, Basis.map_apply,
        Basis.map_repr, LinearEquiv.trans_apply]
      have hsym : ((e.continuousLinearEquivAt ℝ y hy).symm.toLinearEquiv) (b k) =
          e.symm y (b k) :=
        congrFun (e.continuousLinearEquivAt_symm_apply ℝ y hy) (b k)
      have hclm (u : TangentSpace I y) :
          ((e.continuousLinearEquivAt ℝ y hy).symm.toLinearEquiv).symm u = (e ⟨y, u⟩).2 :=
        congrFun (e.continuousLinearEquivAt_apply ℝ y hy) u
      simp only [compCurv, Function.comp_def, hsym, hclm, Basis.coord_apply]
    refine ContMDiffAt.congr_of_eventuallyEq ?_ htr_eq
    refine ContMDiffAt.sum fun k _ ↦ ?_
    exact (LinearMap.toContinuousLinearMap (b.coord k)).contDiff.contMDiff.contMDiffAt.comp x₀
      ((e.contMDiffAt_section_iff hbase).1 (hcomp_smooth r (v ∘ τ) k))
  have hform_eq :
      (fun y ↦ chernWeilPowerRoughForm D r y ((e.symmL ℝ y) ∘ v)) =ᶠ[𝓝 x₀]
      fun y ↦ (1 / (2 : ℝ) ^ r) * ∑ τ : Equiv.Perm (Fin (2 * r)),
        (Equiv.Perm.sign τ : ℝ) *
          LinearMap.trace ℝ (TangentSpace I y)
            (compCurv D y (fun i ↦ e.symm y (v i)) τ) := by
    filter_upwards [e.open_baseSet.mem_nhds hbase] with y hy
    have hcomp : (e.symmL ℝ y) ∘ v = fun i ↦ e.symm y (v i) := by
      funext i
      exact e.symmL_apply hy (v i)
    rw [hcomp]
    exact chernWeilPowerRoughForm_apply D r y (fun i ↦ e.symm y (v i))
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hform_eq
  exact contMDiffAt_const.mul (ContMDiffAt.sum fun τ _ ↦ contMDiffAt_const.mul (htr_smooth τ))

/-- The basis-independent power-sum Chern–Weil `2r`-form `tr(Ω^r)` of a smooth tangent
connection `D`. -/
def chernWeilPowerForm (D : SmoothTangentConnection I M) (r : ℕ) : SmoothForm I M ℝ (2 * r) :=
  ⟨chernWeilPowerRoughForm D r, (isSmoothForm_chernWeilPowerRoughForm D r).mem_smoothBundleForms⟩

/-- Pointwise signed-permutation formula for `chernWeilPowerForm D r`. -/
theorem chernWeilPowerForm_apply (D : SmoothTangentConnection I M) (r : ℕ) (x : M)
    (v : Fin (2 * r) → TangentSpace I x) :
    (chernWeilPowerForm D r).1 x v =
      (1 / (2 : ℝ) ^ r) * ∑ τ : Equiv.Perm (Fin (2 * r)),
        (Equiv.Perm.sign τ : ℝ) * LinearMap.trace ℝ (TangentSpace I x) (compCurv D x v τ) :=
  chernWeilPowerRoughForm_apply D r x v

/-- Degree-zero evaluation of `chernWeilPowerForm D 0` equals the dimension of `E`. -/
@[simp]
theorem chernWeilPowerForm_zero_apply (D : SmoothTangentConnection I M) (x : M)
    (v : Fin 0 → TangentSpace I x) :
    (chernWeilPowerForm D 0).1 x v = (Module.finrank ℝ E : ℝ) := by
  rw [chernWeilPowerForm_apply]
  have h0 : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} := by
    ext τ
    simp [Subsingleton.elim τ 1]
  have hfin : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := by
    let e := trivializationAt E (TangentSpace I) x
    have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
    exact (e.continuousLinearEquivAt ℝ x hx).toLinearEquiv.finrank_eq
  rw [h0, Finset.sum_singleton]
  simp only [pow_zero, div_one, one_mul, Equiv.Perm.sign_one, Units.val_one, Int.cast_one]
  change LinearMap.trace ℝ (TangentSpace I x) (compCurv (r := 0) D x v 1) = _
  rw [compCurv_zero, LinearMap.trace_id, hfin]

/-- The degree-zero power-sum Chern–Weil form is the constant form `dim(E)`. -/
theorem chernWeilPowerForm_zero (D : SmoothTangentConnection I M) :
    chernWeilPowerForm D 0 = constZeroForm I M (Module.finrank ℝ E : ℝ) := by
  ext x v
  rw [chernWeilPowerForm_zero_apply, constZeroForm_apply]

/-- Degree-two evaluation of `chernWeilPowerForm D 1` equals `tr(R(u, w))`. -/
theorem chernWeilPowerForm_one_apply (D : SmoothTangentConnection I M) (x : M)
    (u w : TangentSpace I x) :
    (chernWeilPowerForm D 1).1 x ![u, w] =
      LinearMap.trace ℝ (TangentSpace I x) (D.conn.curvatureTensor x u w) := by
  rw [chernWeilPowerForm_apply]
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext τ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h : τ 0 = 0
    · left
      ext i
      fin_cases i
      · exact congrArg Fin.val h
      · have hne : τ 1 ≠ 0 := fun h1 ↦ absurd (τ.injective (h1.trans h.symm)) (by decide)
        have hlt := (τ 1).isLt
        have hval : (τ 1).val ≠ 0 := fun hv ↦ hne (Fin.ext hv)
        change (τ 1).val = 1
        omega
    · right
      have h0 : τ 0 = 1 := by
        have hlt := (τ 0).isLt
        have hval : (τ 0).val ≠ 0 := fun hv ↦ h (Fin.ext hv)
        exact Fin.ext (by omega)
      ext i
      fin_cases i
      · exact congrArg Fin.val h0
      · have hne : τ 1 ≠ 1 := fun h1 ↦ absurd (τ.injective (h1.trans h0.symm)) (by decide)
        have hlt := (τ 1).isLt
        have hval : (τ 1).val ≠ 1 := fun hv ↦ hne (Fin.ext hv)
        change (τ 1).val = 0
        omega
  rw [hcard, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)]
  have h1 : compCurv (r := 1) D x ![u, w] 1 = D.conn.curvatureTensor x u w := by
    simp [compCurv_one]
  have h2 : compCurv (r := 1) D x ![u, w] (Equiv.swap 0 1) = -D.conn.curvatureTensor x u w := by
    simp [compCurv_one, D.conn.curvatureTensor_antisymm x w u]
  change (1 / (2 : ℝ) ^ 1) *
    ((Equiv.Perm.sign (1 : Equiv.Perm (Fin 2)) : ℝ) *
        LinearMap.trace ℝ (TangentSpace I x) (compCurv (r := 1) D x ![u, w] 1) +
      (Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℝ) *
        LinearMap.trace ℝ (TangentSpace I x) (compCurv (r := 1) D x ![u, w] (Equiv.swap 0 1))) = _
  rw [h1, h2]
  simp only [pow_one, one_div, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), Units.val_neg, Int.cast_neg, map_neg]
  ring

/-- Degree-four evaluation of `chernWeilPowerForm D 2`. -/
theorem chernWeilPowerForm_two_apply (D : SmoothTangentConnection I M) (x : M)
    (v : Fin 4 → TangentSpace I x) :
    (chernWeilPowerForm D 2).1 x v =
      (1 / 4 : ℝ) * ∑ τ : Equiv.Perm (Fin 4),
        (Equiv.Perm.sign τ : ℝ) *
          LinearMap.trace ℝ (TangentSpace I x)
            ((D.conn.curvatureTensor x (v (τ 0)) (v (τ 1))).comp
              (D.conn.curvatureTensor x (v (τ 2)) (v (τ 3)))) := by
  rw [chernWeilPowerForm_apply]
  have hterm (τ : Equiv.Perm (Fin 4)) :
      compCurv (r := 2) D x v τ =
        (D.conn.curvatureTensor x (v (τ 0)) (v (τ 1))).comp
          (D.conn.curvatureTensor x (v (τ 2)) (v (τ 3))) :=
    compCurv_two D x v τ
  simp_rw [hterm]
  norm_num

/-- If the curvature trace `tr(R)` vanishes and the curvature wedge-square `Ω ∧ Ω` vanishes
everywhere on `M`, then every positive-degree power-sum Chern–Weil form vanishes identically. -/
theorem chernWeilPowerForm_eq_zero_of_trace_and_sq_zero (D : SmoothTangentConnection I M)
    (htr : ∀ (x : M) (u v : TangentSpace I x),
      LinearMap.trace ℝ (TangentSpace I x) (D.conn.curvatureTensor x u v) = 0)
    (hsq : ∀ (x : M) (u : Fin 4 → TangentSpace I x),
      ∑ τ : Equiv.Perm (Fin 4), (Equiv.Perm.sign τ : ℝ) •
        ((D.conn.curvatureTensor x (u (τ 0)) (u (τ 1))).comp
          (D.conn.curvatureTensor x (u (τ 2)) (u (τ 3)))) = 0)
    {r : ℕ} (hr : 1 ≤ r) :
    chernWeilPowerForm D r = 0 := by
  ext x v
  change chernWeilPowerRoughForm D r x v = 0
  match r with
  | 0 => omega
  | 1 =>
    have hv : v = ![v 0, v 1] := by
      ext i; fin_cases i <;> rfl
    rw [hv]
    exact (chernWeilPowerForm_one_apply D x (v 0) (v 1)).trans (htr x (v 0) (v 1))
  | m + 2 =>
    have := FiberBundle.t2Space E (TangentSpace I) x
    have := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
    have hpow2 : wedgeMulPow (curvTwoFormAt D x) 2 = 0 := by
      ext u w
      rw [wedgeMulPow_apply_eq_sum]
      simp only [ContinuousAlternatingMap.coe_zero, smul_apply, FunLike.coe_sum, Finset.sum_apply]
      have hterm :
          ∑ τ : Equiv.Perm (Fin 4),
            (Equiv.Perm.sign τ : ℝ) • (compEndList (curvTwoFormAt D x) 2 (u ∘ τ)) w =
          (∑ τ : Equiv.Perm (Fin 4), (Equiv.Perm.sign τ : ℝ) •
            ((D.conn.curvatureTensor x (u (τ 0)) (u (τ 1))).comp
              (D.conn.curvatureTensor x (u (τ 2)) (u (τ 3))))) w := by
        rw [LinearMap.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        simp only [LinearMap.smul_apply]
        congr 1
        have h := compEndList_curvTwoFormAt_toLinearMap D x 2 (u ∘ τ)
        have hw := DFunLike.congr_fun h w
        simpa [compCurvMap] using hw
      rw [hterm, hsq x u, LinearMap.zero_apply, smul_zero]
      rfl
    have hpow_ge : ∀ k : ℕ, wedgeMulPow (curvTwoFormAt D x) (k + 2) = 0 := by
      intro k
      induction k with
      | zero => exact hpow2
      | succ k ih =>
        change ContinuousAlternatingMap.pairedWedge (clmMul (TangentSpace I x))
          (clmMul_continuous (TangentSpace I x))
          (wedgeMulPow (curvTwoFormAt D x) (k + 2)) (curvTwoFormAt D x) = 0
        rw [ih, ContinuousAlternatingMap.pairedWedge_zero_left]
    simp only [chernWeilPowerRoughForm, ContinuousLinearMap.compContinuousAlternatingMap_coe,
      Function.comp_apply, hpow_ge m, ContinuousAlternatingMap.coe_zero]
    rw [Pi.zero_apply, map_zero]

end PowerForms

end ChernWeil
