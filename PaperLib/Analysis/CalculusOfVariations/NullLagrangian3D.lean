/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.PiolaNullLagrangian
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Morrey

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Three-Dimensional Vector Sobolev Spaces, Morrey Compactness, and Poincaré Boundedness

This module develops the three-dimensional vector-valued Sobolev space
`CalculusOfVariations.W1pVec3`, supercritical Morrey continuous representatives and uniform
compactness on $\overline{\Omega}$, and gradient-plus-point Poincaré boundedness on bounded
connected Lipschitz domains $\Omega \subset E_3$ for $p > 3$.

## Main declarations

* `CalculusOfVariations.E3`, `CalculusOfVariations.e3Basis`, `CalculusOfVariations.finrank_E3`:
  model three-dimensional Euclidean product space `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))` and
  its canonical orthonormal basis.
* `CalculusOfVariations.W1pVec3`, `CalculusOfVariations.deformationGradMat`: vector-valued
  Sobolev space $W^{1,p}(\Omega, \mathbb{R}^3)$ and $3 \times 3$ weak deformation gradient matrix.
* `CalculusOfVariations.W1pVec3.tendsto_toWeakSpace_iff`,
  `CalculusOfVariations.W1pVec3.exists_subseq_tendsto_toWeakSpace`,
  `CalculusOfVariations.W1pVec3.morreyContRep`,
  `CalculusOfVariations.W1pVec3.tendstoUniformly_morreyContRep_of_tendsto_toWeakSpace`,
  `CalculusOfVariations.W1pVec3.isBounded_of_grad_bounded_of_point_eq`: weak sequential
  compactness, Morrey continuous representative, compact uniform convergence on $\overline{\Omega}$,
  and boundedness from gradient plus single-point control.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal Gradient InnerProductSpace
  Matrix NNReal Topology

namespace CalculusOfVariations

/-! ### Section 1: Canonical 3D Model Space `E3` and Orthonormal Basis `e3Basis` -/

/-- Model three-dimensional Euclidean space $\mathbb{R} \times \mathbb{R}^2$ equipped with the
$\ell^2$ product norm (`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))`), matching `TauCeti`'s Lipschitz
domain ambient carrier. -/
abbrev E3 : Type := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))

private def fin1SumFin2Equiv : Fin 1 ⊕ Fin 2 ≃ Fin 3 := finSumFinEquiv

/-- Canonical orthonormal basis of `E3` sending `0 ↦ (1, 0)`, `1 ↦ (0, e₀)`, and `2 ↦ (0, e₁)`. -/
def e3Basis : OrthonormalBasis (Fin 3) ℝ E3 :=
  ((OrthonormalBasis.singleton (Fin 1) ℝ).prod
    (EuclideanSpace.basisFun (Fin 2) ℝ)).reindex fin1SumFin2Equiv

@[simp, grind =]
theorem e3Basis_zero : e3Basis 0 = WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) := by
  have hsymm : fin1SumFin2Equiv.symm 0 = Sum.inl 0 :=
    finSumFinEquiv_symm_apply_castAdd (0 : Fin 1)
  rw [e3Basis, OrthonormalBasis.reindex_apply, hsymm, OrthonormalBasis.prod_apply]
  simp

@[simp, grind =]
theorem e3Basis_one :
    e3Basis 1 = WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  have hsymm : fin1SumFin2Equiv.symm 1 = Sum.inr 0 :=
    finSumFinEquiv_symm_apply_natAdd (0 : Fin 2)
  rw [e3Basis, OrthonormalBasis.reindex_apply, hsymm, OrthonormalBasis.prod_apply]
  simp [EuclideanSpace.basisFun_apply]

@[simp, grind =]
theorem e3Basis_two :
    e3Basis 2 = WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  have hsymm : fin1SumFin2Equiv.symm 2 = Sum.inr 1 :=
    finSumFinEquiv_symm_apply_natAdd (1 : Fin 2)
  rw [e3Basis, OrthonormalBasis.reindex_apply, hsymm, OrthonormalBasis.prod_apply]
  simp [EuclideanSpace.basisFun_apply]

/-- The real vector space dimension of `E3` is `3`. -/
theorem finrank_E3 : finrank ℝ E3 = 3 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin 2))).finrank_eq,
    Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]

/-! ### Section 2: `W1pVec3`, Weak Compactness, Morrey Continuity, and Poincaré Boundedness -/

/-- Three-component first-order Sobolev space $W^{1,p}(\Omega, \mathbb{R}^3)$ on an open set
$\Omega \subseteq E_3$ at exponent $p \in \mathbb{R}_{\ge 0}$. -/
abbrev W1pVec3 (Ω : Opens E3) (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))] : Type :=
  Fin 3 → W1p volume Ω (p : ℝ≥0∞)

/-- Weak $3 \times 3$ deformation gradient matrix $(\nabla y(x))_{i j} = \langle \nabla y_i(x),
e_j \rangle_{\mathbb{R}}$ of a Sobolev map $y \in W^{1,p}(\Omega, \mathbb{R}^3)$. -/
def deformationGradMat {Ω : Opens E3} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (y : W1pVec3 Ω p) (x : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ ⟪W1p.gradient (y i) x, e3Basis j⟫_ℝ

/-- Definitional matrix formula for `deformationGradMat`. -/
theorem deformationGradMat_def {Ω : Opens E3} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (y : W1pVec3 Ω p) (x : E3) :
    deformationGradMat y x = Matrix.of fun i j ↦ ⟪W1p.gradient (y i) x, e3Basis j⟫_ℝ := by
  rfl

@[simp, grind =]
theorem deformationGradMat_apply {Ω : Opens E3} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (y : W1pVec3 Ω p) (x : E3) (i j : Fin 3) :
    deformationGradMat y x i j = ⟪W1p.gradient (y i) x, e3Basis j⟫_ℝ := by
  rfl

namespace W1pVec3

private lemma finrank_E3_lt_of_three_lt {p : ℝ≥0} (hp : 3 < p) : (finrank ℝ E3 : ℝ≥0) < p := by
  rw [finrank_E3]
  exact_mod_cast hp

private lemma e3Basis_equivFun_symm_eq (v : Fin 3 → ℝ) :
    e3Basis.toBasis.equivFun.symm v = ∑ i : Fin 3, v i • e3Basis i := by
  simpa only [e3Basis.coe_toBasis] using e3Basis.toBasis.equivFun_symm_apply v

section WeakAndMorrey

variable {Ω : Opens E3} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-- Weak convergence in `W1pVec3 Ω p` is equivalent to coordinatewise weak convergence in
`W1p volume Ω p` for all three components `i : Fin 3`. -/
theorem tendsto_toWeakSpace_iff {α : Type*} {l : Filter α} {u : α → W1pVec3 Ω p}
    {y : W1pVec3 Ω p} :
    Tendsto (fun n ↦ toWeakSpace ℝ (W1pVec3 Ω p) (u n)) l (𝓝 (toWeakSpace ℝ (W1pVec3 Ω p) y)) ↔
      ∀ i : Fin 3,
        Tendsto (fun n ↦ toWeakSpace ℝ (W1p volume Ω (p : ℝ≥0∞)) (u n i)) l
          (𝓝 (toWeakSpace ℝ (W1p volume Ω (p : ℝ≥0∞)) (y i))) := by
  constructor
  · intro h i
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at h ⊢
    intro ℓ
    exact h (ℓ.comp (ContinuousLinearMap.proj (R := ℝ) i))
  · intro h
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro f
    let incl : Fin 3 → W1p volume Ω (p : ℝ≥0∞) →L[ℝ] W1pVec3 Ω p :=
      ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ W1p volume Ω (p : ℝ≥0∞))
    have hdecomp : ∀ z : W1pVec3 Ω p, f z = ∑ i : Fin 3, (f.comp (incl i)) (z i) := fun z ↦ by
      have hz : z = ∑ i : Fin 3, incl i (z i) := by ext j; simp [incl, Pi.single_apply]
      conv_lhs => rw [hz]
      simp [map_sum]
    simp_rw [hdecomp]
    exact tendsto_finsetSum Finset.univ fun i _ ↦
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (h i)) (f.comp (incl i))

private def mkVec3 {α : Type*} (x₀ x₁ x₂ : α) : Fin 3 → α
  | 0 => x₀
  | 1 => x₁
  | 2 => x₂

private lemma scalar_seqCompact {Y : Type*} [MeasurableSpace Y] [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] [OpensMeasurableSpace Y] {μ : Measure Y}
    [μ.IsAddHaarMeasure] {U : Opens Y} (hp : 1 < p)
    {u : ℕ → W1p μ U (p : ℝ≥0∞)} (hu : IsBounded (range u)) :
    ∃ x : W1p μ U (p : ℝ≥0∞), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (W1p μ U (p : ℝ≥0∞)) (u (φ n)))
        atTop (𝓝 (toWeakSpace ℝ (W1p μ U (p : ℝ≥0∞)) x)) := by
  have hp' : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast hp
  have huc_lp : UniformConvexSpace (Sobolev1JetLp μ U (p : ℝ≥0∞)) :=
    MeasureTheory.Lp.uniformConvexSpace hp' ENNReal.coe_ne_top
  have huc : UniformConvexSpace (W1p μ U (p : ℝ≥0∞)) := Submodule.uniformConvexSpace _
  have hsurj : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (W1p μ U (p : ℝ≥0∞))) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  exact TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure (𝕜 := ℝ)
    (E := W1p μ U (p : ℝ≥0∞)) (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hsurj hu)
    (fun n ↦ mem_range_self n)

private lemma vec3_seqCompact {Y : Type*} [MeasurableSpace Y] [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] [OpensMeasurableSpace Y] {μ : Measure Y}
    [μ.IsAddHaarMeasure] {U : Opens Y} (hp : 1 < p)
    {y : ℕ → Fin 3 → W1p μ U (p : ℝ≥0∞)} (hy : IsBounded (range y)) :
    ∃ y₀ : Fin 3 → W1p μ U (p : ℝ≥0∞), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (Fin 3 → W1p μ U (p : ℝ≥0∞)) (y (φ n)))
        atTop (𝓝 (toWeakSpace ℝ (Fin 3 → W1p μ U (p : ℝ≥0∞)) y₀)) := by
  have hcoord : ∀ (i : Fin 3) (σ : ℕ → ℕ), IsBounded (range fun k ↦ y (σ k) i) := fun i σ ↦ by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hy
    refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (norm_le_pi_norm (y (σ k)) i).trans (hM (y (σ k)) (mem_range_self (σ k)))
  obtain ⟨w₀, φ₀, hφ₀, hw₀⟩ := scalar_seqCompact hp (hcoord 0 id)
  obtain ⟨w₁, φ₁, hφ₁, hw₁⟩ := scalar_seqCompact hp (hcoord 1 φ₀)
  obtain ⟨w₂, φ₂, hφ₂, hw₂⟩ := scalar_seqCompact hp (hcoord 2 (φ₀ ∘ φ₁))
  refine ⟨mkVec3 w₀ w₁ w₂, fun n ↦ φ₀ (φ₁ (φ₂ n)), hφ₀.comp (hφ₁.comp hφ₂), ?_⟩
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  let incl : Fin 3 → W1p μ U (p : ℝ≥0∞) →L[ℝ] (Fin 3 → W1p μ U (p : ℝ≥0∞)) :=
    ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ W1p μ U (p : ℝ≥0∞))
  have hdecomp : ∀ z : Fin 3 → W1p μ U (p : ℝ≥0∞), f z =
      (f.comp (incl 0)) (z 0) + (f.comp (incl 1)) (z 1) + (f.comp (incl 2)) (z 2) := fun z ↦ by
    have hz : z = incl 0 (z 0) + incl 1 (z 1) + incl 2 (z 2) := by
      funext j; fin_cases j <;> simp [incl]
    conv_lhs => rw [hz]
    simp [map_add]
  simp_rw [hdecomp]
  have e₀ := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp
    (hw₀.comp (hφ₁.comp hφ₂).tendsto_atTop)) (f.comp (incl 0))
  have e₁ := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp
    (hw₁.comp hφ₂.tendsto_atTop)) (f.comp (incl 1))
  have e₂ := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw₂) (f.comp (incl 2))
  exact (e₀.add e₁).add e₂

/-- **Weak sequential compactness of `W1pVec3 Ω p` for `1 < p`**: every norm-bounded sequence in
`W1pVec3 Ω p` admits a weakly convergent subsequence. -/
theorem exists_subseq_tendsto_toWeakSpace (hp : 1 < p) {y : ℕ → W1pVec3 Ω p}
    (hy : IsBounded (range y)) :
    ∃ y₀ : W1pVec3 Ω p, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (W1pVec3 Ω p) (y (φ n)))
        atTop (𝓝 (toWeakSpace ℝ (W1pVec3 Ω p) y₀)) :=
  vec3_seqCompact hp hy

private def morreyCoordL {L : ℝ≥0} (hΩ : (Ω : Set E3).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set E3)) (hp : 3 < p) :
    W1p volume Ω (p : ℝ≥0∞) →L[ℝ] (closure (Ω : Set E3) →ᵇ ℝ) :=
  HolderSpace.toBoundedContinuousFunctionCLM.comp
    (W1p.exists_morreyEmbeddingL_of_isLipschitzDomainWith
      (finrank_E3_lt_of_three_lt hp) hΩ hb).choose

private lemma morreyCoordL_ae {L : ℝ≥0} (hΩ : (Ω : Set E3).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set E3)) (hp : 3 < p) (u : W1p volume Ω (p : ℝ≥0∞)) :
    ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω, morreyCoordL hΩ hb hp u ⟨x, subset_closure hx⟩ = W1p.value u x := by
  filter_upwards [(W1p.exists_morreyEmbeddingL_of_isLipschitzDomainWith
      (finrank_E3_lt_of_three_lt hp) hΩ hb).choose_spec u] with x hx hxΩ
  simp only [morreyCoordL, ContinuousLinearMap.comp_apply,
    HolderSpace.toBoundedContinuousFunctionCLM_apply, HolderSpace.toBoundedContinuousFunction_apply]
  exact hx hxΩ

/-- Canonical Morrey continuous representative `closure Ω → E3` of `y : W1pVec3 Ω p` (`3 < p`) on a
bounded Lipschitz domain `Ω ⊆ E3`, assembled from the three coordinate Morrey representatives along
`e3Basis`. -/
def morreyContRep {L : ℝ≥0} (hΩ : (Ω : Set E3).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set E3)) (hp : 3 < p) (y : W1pVec3 Ω p) : closure (Ω : Set E3) → E3 :=
  fun z ↦ ∑ i : Fin 3, morreyCoordL hΩ hb hp (y i) z • e3Basis i

/-- Coordinate formula for `W1pVec3.morreyContRep` in the `e3Basis` expansion. -/
theorem morreyContRep_def {L : ℝ≥0} (hΩ : (Ω : Set E3).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set E3)) (hp : 3 < p) (y : W1pVec3 Ω p) (z : closure (Ω : Set E3)) :
    morreyContRep hΩ hb hp y z =
      e3Basis.toBasis.equivFun.symm fun i ↦
        HolderSpace.toBoundedContinuousFunctionCLM
          ((W1p.exists_morreyEmbeddingL_of_isLipschitzDomainWith
            (by rw [finrank_E3]; exact_mod_cast hp) hΩ hb).choose (y i)) z :=
  (e3Basis_equivFun_symm_eq _).symm

/-- `W1pVec3.morreyContRep` is continuous on `closure Ω`. -/
theorem continuous_morreyContRep {L : ℝ≥0} (hΩ : (Ω : Set E3).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set E3)) (hp : 3 < p) (y : W1pVec3 Ω p) :
    Continuous (morreyContRep hΩ hb hp y) :=
  continuous_finsetSum Finset.univ fun i _ ↦
    (morreyCoordL hΩ hb hp (y i)).continuous.smul continuous_const

/-- Almost everywhere on `Ω`, `W1pVec3.morreyContRep hΩ hb hp y` agrees with the vector assembled
from `W1p.value (y i)` along `e3Basis`. -/
theorem morreyContRep_ae {L : ℝ≥0} (hΩ : (Ω : Set E3).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set E3)) (hp : 3 < p) (y : W1pVec3 Ω p) :
    ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
      morreyContRep hΩ hb hp y ⟨x, subset_closure hx⟩ =
        e3Basis.toBasis.equivFun.symm fun i ↦ W1p.value (y i) x := by
  filter_upwards [ae_all_iff.mpr fun i : Fin 3 ↦ morreyCoordL_ae hΩ hb hp (y i)] with x hx hxΩ
  rw [morreyContRep, e3Basis_equivFun_symm_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hx i hxΩ]

/-- Restricted-measure formulation of `W1pVec3.morreyContRep_ae`. -/
theorem value_ae_eq_morreyContRep {L : ℝ≥0} (hΩ : (Ω : Set E3).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set E3)) (hp : 3 < p) (y : W1pVec3 Ω p) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E3), ∃ hx : x ∈ Ω,
      (e3Basis.toBasis.equivFun.symm fun i ↦ W1p.value (y i) x) =
        morreyContRep hΩ hb hp y ⟨x, subset_closure hx⟩ := by
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
    ae_restrict_of_ae (morreyContRep_ae hΩ hb hp y)] with x hxΩ hx
  exact ⟨hxΩ, (hx hxΩ).symm⟩

/-- Uniqueness of `W1pVec3.morreyContRep` on `closure Ω` from almost-everywhere agreement on `Ω`
(in particular, independence of the Lipschitz constant `L`). -/
theorem morreyContRep_eq_of_ae_eq {L : ℝ≥0} (hΩ : (Ω : Set E3).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set E3)) (hp : 3 < p) (y : W1pVec3 Ω p)
    {f : closure (Ω : Set E3) → E3} (hf : Continuous f)
    (hae : ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
      f ⟨x, subset_closure hx⟩ = e3Basis.toBasis.equivFun.symm fun i ↦ W1p.value (y i) x) :
    morreyContRep hΩ hb hp y = f := by
  refine IsOpen.ext_closure_of_ae_eq (μ := volume) Ω.isOpen (continuous_morreyContRep hΩ hb hp y) hf
    ?_
  filter_upwards [morreyContRep_ae hΩ hb hp y, hae] with x h₁ h₂ hxΩ
  exact (h₁ hxΩ).trans (h₂ hxΩ).symm

private lemma eq_of_tendsto_toWeakSpace_of_tendsto_clm {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →L[ℝ] Y) {u : ℕ → X} {x : X} {w : Y}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)))
    (hstrong : Tendsto (fun n ↦ T (u n)) atTop (𝓝 w)) :
    T x = w := by
  obtain ⟨g, _, hgnorm⟩ := exists_dual_vector'' ℝ (T x - w)
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hgnorm
  have h₁ : Tendsto (fun n ↦ g (T (u n))) atTop (𝓝 (g (T x))) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak (g.comp T)
  have h₂ : Tendsto (fun n ↦ g (T (u n))) atTop (𝓝 (g w)) :=
    (g.continuous.tendsto w).comp hstrong
  have heq : g (T x) = g w := tendsto_nhds_unique h₁ h₂
  have h0 : ‖T x - w‖ = 0 := by rw [← hgnorm, map_sub, heq, sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

private lemma tendsto_compact_of_tendsto_toWeakSpace {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : X →L[ℝ] Y} (hK : IsCompactOperator K) {u : ℕ → X} {x : X}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x))) :
    Tendsto (fun n ↦ K (u n)) atTop (𝓝 (K x)) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  choose g hg using fun n : ℕ ↦ hbad n
  let σ : ℕ → ℕ := Nat.rec (g 0) fun _ prev ↦ g (prev + 1)
  have hσ : StrictMono σ := strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hg _).1
  have hdist : ∀ k, ε ≤ dist (K (u (σ k))) (K x) := fun k ↦ by
    cases k with
    | zero => exact (hg 0).2
    | succ k => exact (hg _).2
  have hweak_sub : Tendsto (fun k ↦ toWeakSpace ℝ X (u (σ k))) atTop (𝓝 (toWeakSpace ℝ X x)) :=
    hweak.comp hσ.tendsto_atTop
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hweak_sub.isBounded_range_of_toWeakSpace
  obtain ⟨w, ψ, hψ, hw⟩ :=
    hK.exists_subseq_tendsto (u := fun k ↦ u (σ k)) fun k ↦ hB _ (mem_range_self k)
  have hw_eq : K x = w :=
    eq_of_tendsto_toWeakSpace_of_tendsto_clm K (hweak_sub.comp hψ.tendsto_atTop) hw
  rw [← hw_eq] at hw
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hw) ε hε
  exact (hN N le_rfl).not_ge (hdist (ψ N))

private lemma morreyCoordL_tendstoUniformly_of_tendsto_toWeakSpace {L : ℝ≥0}
    (hΩ : (Ω : Set E3).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set E3)) (hp : 3 < p)
    {u : ℕ → W1p volume Ω (p : ℝ≥0∞)} {u₀ : W1p volume Ω (p : ℝ≥0∞)}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (W1p volume Ω (p : ℝ≥0∞)) (u n))
      atTop (𝓝 (toWeakSpace ℝ (W1p volume Ω (p : ℝ≥0∞)) u₀))) :
    TendstoUniformly (fun n z ↦ morreyCoordL hΩ hb hp (u n) z)
      (fun z ↦ morreyCoordL hΩ hb hp u₀ z) atTop := by
  have hkp : (finrank ℝ E3 : ℝ≥0) < p := finrank_E3_lt_of_three_lt hp
  have hβ : (0 : ℝ≥0) < 1 - (finrank ℝ E3 : ℝ≥0) / p :=
    tsub_pos_of_lt ((div_lt_one (zero_le.trans_lt hkp)).mpr hkp)
  obtain ⟨K, hK_cpt, hK_ae⟩ :=
    W1p.exists_isCompactOperator_holder_of_isLipschitzDomainWith hkp hΩ hb hβ
  let K_bcf : W1p volume Ω (p : ℝ≥0∞) →L[ℝ] (closure (Ω : Set E3) →ᵇ ℝ) :=
    HolderSpace.toBoundedContinuousFunctionCLM.comp K
  have hKbcf_cpt : IsCompactOperator K_bcf :=
    hK_cpt.clm_comp HolderSpace.toBoundedContinuousFunctionCLM
  have hK_eq : ∀ v : W1p volume Ω (p : ℝ≥0∞), K_bcf v = morreyCoordL hΩ hb hp v := fun v ↦ by
    ext z
    have heq : (K_bcf v : closure (Ω : Set E3) → ℝ) = morreyCoordL hΩ hb hp v := by
      refine IsOpen.ext_closure_of_ae_eq (μ := volume) Ω.isOpen (K_bcf v).continuous
        (morreyCoordL hΩ hb hp v).continuous ?_
      filter_upwards [hK_ae v, morreyCoordL_ae hΩ hb hp v] with x hx₁ hx₂ hxΩ
      simp only [K_bcf, ContinuousLinearMap.comp_apply,
        HolderSpace.toBoundedContinuousFunctionCLM_apply,
        HolderSpace.toBoundedContinuousFunction_apply]
      exact (hx₁ hxΩ).trans (hx₂ hxΩ).symm
    exact congrFun heq z
  have hlim := tendsto_compact_of_tendsto_toWeakSpace hKbcf_cpt hweak
  have hlim' : Tendsto (fun n ↦ morreyCoordL hΩ hb hp (u n)) atTop
      (𝓝 (morreyCoordL hΩ hb hp u₀)) := by
    simpa only [hK_eq] using hlim
  exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim'

private lemma sum_e3_eq (c : Fin 3 → ℝ) :
    (∑ i : Fin 3, c i • e3Basis i) = c 0 • e3Basis 0 + c 1 • e3Basis 1 + c 2 • e3Basis 2 :=
  Fin.sum_univ_three _

private lemma norm_smul_e3Basis (i : Fin 3) (r : ℝ) : ‖r • e3Basis i‖ = |r| := by
  rw [norm_smul, e3Basis.norm_eq_one i, mul_one, Real.norm_eq_abs]

private lemma e3_three_norm_le (a₀ a₁ a₂ : ℝ) :
    ‖a₀ • e3Basis 0 + a₁ • e3Basis 1 + a₂ • e3Basis 2‖ ≤ |a₀| + |a₁| + |a₂| := by
  have h₁ := norm_add_le (a₀ • e3Basis 0 + a₁ • e3Basis 1) (a₂ • e3Basis 2)
  have h₂ := norm_add_le (a₀ • e3Basis 0) (a₁ • e3Basis 1)
  rw [norm_smul_e3Basis] at h₁
  rw [norm_smul_e3Basis, norm_smul_e3Basis] at h₂
  linarith

private lemma sum_e3_dist_le (u v : Fin 3 → ℝ) :
    dist (∑ i : Fin 3, u i • e3Basis i) (∑ i : Fin 3, v i • e3Basis i) ≤
      |v 0 - u 0| + |v 1 - u 1| + |v 2 - u 2| := by
  have hdist : dist (∑ i : Fin 3, u i • e3Basis i) (∑ i : Fin 3, v i • e3Basis i) =
      ‖(v 0 - u 0) • e3Basis 0 + (v 1 - u 1) • e3Basis 1 + (v 2 - u 2) • e3Basis 2‖ := by
    rw [dist_comm, dist_eq_norm, sum_e3_eq, sum_e3_eq]
    simp only [sub_smul, add_sub_add_comm]
  rw [hdist]
  exact e3_three_norm_le _ _ _

/-- **Compact uniform Morrey convergence under weak `W1pVec3` convergence (`3 < p`)**: if
`y n ⇀ y₀` weakly in `W1pVec3 Ω p` on a bounded Lipschitz domain `Ω ⊆ E3` with `3 < p`, then
`morreyContRep hΩ hb hp (y n)` converges uniformly on `closure Ω` to `morreyContRep hΩ hb hp y₀`. -/
theorem tendstoUniformly_morreyContRep_of_tendsto_toWeakSpace {L : ℝ≥0}
    (hΩ : (Ω : Set E3).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set E3)) (hp : 3 < p)
    {y : ℕ → W1pVec3 Ω p} {y₀ : W1pVec3 Ω p}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (W1pVec3 Ω p) (y n))
      atTop (𝓝 (toWeakSpace ℝ (W1pVec3 Ω p) y₀))) :
    TendstoUniformly (fun n ↦ morreyContRep hΩ hb hp (y n)) (morreyContRep hΩ hb hp y₀) atTop := by
  have hcoord := tendsto_toWeakSpace_iff.mp hweak
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  filter_upwards
    [(Metric.tendstoUniformly_iff.mp
        (morreyCoordL_tendstoUniformly_of_tendsto_toWeakSpace hΩ hb hp (hcoord 0))) (ε / 3) hε3,
     (Metric.tendstoUniformly_iff.mp
        (morreyCoordL_tendstoUniformly_of_tendsto_toWeakSpace hΩ hb hp (hcoord 1))) (ε / 3) hε3,
     (Metric.tendstoUniformly_iff.mp
        (morreyCoordL_tendstoUniformly_of_tendsto_toWeakSpace hΩ hb hp (hcoord 2))) (ε / 3) hε3]
    with n hn0 hn1 hn2 z
  have hd0 := hn0 z; rw [Real.dist_eq] at hd0
  have hd1 := hn1 z; rw [Real.dist_eq] at hd1
  have hd2 := hn2 z; rw [Real.dist_eq] at hd2
  have hle : dist (morreyContRep hΩ hb hp y₀ z) (morreyContRep hΩ hb hp (y n) z) ≤
      |morreyCoordL hΩ hb hp (y₀ 0) z - morreyCoordL hΩ hb hp (y n 0) z| +
        |morreyCoordL hΩ hb hp (y₀ 1) z - morreyCoordL hΩ hb hp (y n 1) z| +
        |morreyCoordL hΩ hb hp (y₀ 2) z - morreyCoordL hΩ hb hp (y n 2) z| := by
    rw [dist_comm]
    exact sum_e3_dist_le
      (fun i ↦ morreyCoordL hΩ hb hp (y n i) z)
      (fun i ↦ morreyCoordL hΩ hb hp (y₀ i) z)
  linarith [add_lt_add (add_lt_add hd0 hd1) hd2]

private lemma norm_lpConst_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (a : ℝ) :
    ‖Lp.const q μ a‖ = |a| * ‖Lp.const q μ (1 : ℝ)‖ := by
  have hsmul : Lp.const q μ a = a • Lp.const q μ (1 : ℝ) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_const q μ a, Lp.coeFn_smul a (Lp.const q μ (1 : ℝ)),
      Lp.coeFn_const q μ (1 : ℝ)] with x h₁ h₂ h₃
    rw [h₁, h₂, Pi.smul_apply, h₃]; simp [Function.const_apply]
  rw [hsmul, norm_smul, Real.norm_eq_abs]

private lemma abs_sub_le_of_clm_opNorm {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {Z : Type*} [TopologicalSpace Z]
    (T : X →L[ℝ] (Z →ᵇ ℝ)) (z : Z) (w : X) {c a B : ℝ}
    (ha_eq : a = c - T w z) (hw : ‖w‖ ≤ B) :
    |a| ≤ |c| + ‖T‖ * B := by
  have hTw : |T w z| ≤ ‖T‖ * ‖w‖ := by
    rw [← Real.norm_eq_abs]
    exact ((T w).norm_coe_le_norm z).trans (T.le_opNorm w)
  have hTw' : |T w z| ≤ ‖T‖ * B := hTw.trans (mul_le_mul_of_nonneg_left hw (norm_nonneg T))
  have habs : |a| ≤ |c| + |T w z| := by rw [ha_eq]; exact abs_sub _ _
  linarith

private lemma scalar_w1p_norm_le {X : Type*} [MeasurableSpace X] [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X] {μ : Measure X}
    [μ.IsAddHaarMeasure] {U : Opens X}
    [IsFiniteMeasure (μ.restrict (U : Set X))]
    (T : W1p μ U (p : ℝ≥0∞) →L[ℝ] (closure (U : Set X) →ᵇ ℝ))
    (hT_ae : ∀ v : W1p μ U (p : ℝ≥0∞),
      ∀ᵐ x ∂μ, ∀ hx : x ∈ U, T v ⟨x, subset_closure hx⟩ = W1p.value v x)
    (C_pw : ℝ) (hC_pw0 : 0 ≤ C_pw)
    (hpw : ∀ u : W1p μ U (p : ℝ≥0∞),
      eLpNorm (fun x ↦ W1p.value u x - ⨍ w in (U : Set X), W1p.value u w ∂μ) (p : ℝ≥0∞)
          (μ.restrict (U : Set X)) ≤
        ENNReal.ofReal C_pw * ‖W1p.gradient u‖ₑ)
    {x₀ : X} (hx₀ : x₀ ∈ closure (U : Set X)) (c B₀ : ℝ)
    (u : W1p μ U (p : ℝ≥0∞))
    (hpt : T u ⟨x₀, hx₀⟩ = c)
    (hgrad : ‖W1p.gradient u‖ ≤ B₀) :
    ‖u‖ ≤ |c| * ‖Lp.const (p : ℝ≥0∞) (μ.restrict (U : Set X)) (1 : ℝ)‖ +
      (‖T‖ * (C_pw + 1) *
        ‖Lp.const (p : ℝ≥0∞) (μ.restrict (U : Set X)) (1 : ℝ)‖ + C_pw + 1) * B₀ := by
  have h₁ := hpw u
  generalize (⨍ w in (U : Set X), W1p.value u w ∂μ) = a at h₁
  generalize hw_def : u - W1p.const a = w
  have hgw : W1p.gradient w = W1p.gradient u := by
    rw [← hw_def, W1p.gradient_sub, W1p.gradient_const, sub_zero]
  have hvw : W1p.value w = W1p.value u - Lp.const (p : ℝ≥0∞) (μ.restrict (U : Set X)) a := by
    rw [← hw_def, ← W1p.valueL_apply (u - W1p.const a), map_sub, W1p.valueL_apply u,
      W1p.valueL_apply (W1p.const a), W1p.value_const]
  have hnorm_vw : ‖W1p.value w‖ ≤ C_pw * ‖W1p.gradient u‖ := by
    have hae : (fun x ↦ W1p.value u x - a) =ᵐ[μ.restrict (U : Set X)] W1p.value w := by
      filter_upwards [Lp.coeFn_sub (W1p.value u)
        (Lp.const (p : ℝ≥0∞) (μ.restrict (U : Set X)) a),
        Lp.coeFn_const (p : ℝ≥0∞) (μ.restrict (U : Set X)) a] with x hsub hconst
      rw [hvw, hsub, Pi.sub_apply, hconst]; rfl
    rw [eLpNorm_congr_ae hae, ← MeasureTheory.Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul hC_pw0] at h₁
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_pw0 (norm_nonneg _))).mp h₁
  have hnorm_w : ‖w‖ ≤ (C_pw + 1) * B₀ := by
    have hle : ‖w‖ ≤ ‖W1p.value w‖ + ‖W1p.gradient w‖ := W1p.norm_le_norm_value_add_norm_gradient w
    rw [hgw] at hle
    have hmul : (C_pw + 1) * ‖W1p.gradient u‖ ≤ (C_pw + 1) * B₀ :=
      mul_le_mul_of_nonneg_left hgrad (add_nonneg hC_pw0 zero_le_one)
    linarith
  have hTm_const : T (W1p.const a) ⟨x₀, hx₀⟩ = a := by
    have heq : (T (W1p.const a) : closure (U : Set X) → ℝ) = fun _ ↦ a := by
      refine IsOpen.ext_closure_of_ae_eq (μ := μ) U.isOpen
        (T (W1p.const a)).continuous continuous_const ?_
      have hconst_ae := (ae_restrict_iff' U.isOpen.measurableSet).mp
        (Lp.coeFn_const (p : ℝ≥0∞) (μ.restrict (U : Set X)) a)
      filter_upwards [hT_ae (W1p.const a), hconst_ae] with x hx₁ hx₂ hxU
      rw [hx₁ hxU, W1p.value_const, hx₂ hxU]; rfl
    exact congrFun heq ⟨x₀, hx₀⟩
  have ha_eq : a = c - T w ⟨x₀, hx₀⟩ := by
    have hmap : T w ⟨x₀, hx₀⟩ = T u ⟨x₀, hx₀⟩ - T (W1p.const a) ⟨x₀, hx₀⟩ := by
      rw [← hw_def, map_sub]; rfl
    linarith
  have ha_abs : |a| ≤ |c| + ‖T‖ * ((C_pw + 1) * B₀) :=
    abs_sub_le_of_clm_opNorm T ⟨x₀, hx₀⟩ w ha_eq hnorm_w
  generalize hV_def : ‖Lp.const (p : ℝ≥0∞) (μ.restrict (U : Set X)) (1 : ℝ)‖ = V_norm
  have hV_nonneg : 0 ≤ V_norm := by rw [← hV_def]; exact norm_nonneg _
  have hconst_a : ‖Lp.const (p : ℝ≥0∞) (μ.restrict (U : Set X)) a‖ = |a| * V_norm := by
    rw [← hV_def]
    exact norm_lpConst_eq (μ.restrict (U : Set X)) (p : ℝ≥0∞) a
  have hu_val : ‖W1p.value u‖ ≤ |a| * V_norm + C_pw * B₀ := by
    have heq_u : W1p.value u =
        Lp.const (p : ℝ≥0∞) (μ.restrict (U : Set X)) a + W1p.value w := by
      rw [hvw, add_sub_cancel]
    have htri : ‖W1p.value u‖ ≤ ‖Lp.const (p : ℝ≥0∞) (μ.restrict (U : Set X)) a‖ +
        ‖W1p.value w‖ := by rw [heq_u]; exact norm_add_le _ _
    have hcb : C_pw * ‖W1p.gradient u‖ ≤ C_pw * B₀ := mul_le_mul_of_nonneg_left hgrad hC_pw0
    linarith
  have h_u_le : ‖u‖ ≤ ‖W1p.value u‖ + ‖W1p.gradient u‖ :=
    W1p.norm_le_norm_value_add_norm_gradient u
  have hmul_V : |a| * V_norm ≤ (|c| + ‖T‖ * ((C_pw + 1) * B₀)) * V_norm :=
    mul_le_mul_of_nonneg_right ha_abs hV_nonneg
  linarith

/-- **Gradient-plus-point Poincaré boundedness on bounded connected Lipschitz domains (`3 < p`)**:
if `Ω ⊆ E3` is a bounded preconnected Lipschitz domain, `x₀ ∈ closure Ω`,
`morreyContRep hΩ hb hp (y n) ⟨x₀, hx₀⟩ = c₀` for all `n`, and `‖W1p.gradient (y n i)‖ ≤ M` for all
`n` and `i`, then `range y` is norm-bounded in `W1pVec3 Ω p`. -/
theorem isBounded_of_grad_bounded_of_point_eq {L : ℝ≥0}
    (hΩ : (Ω : Set E3).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set E3))
    (hconn : IsPreconnected (Ω : Set E3)) (hp : 3 < p)
    {x₀ : E3} (hx₀ : x₀ ∈ closure (Ω : Set E3)) {c₀ : E3} {M : ℝ}
    {y : ℕ → W1pVec3 Ω p}
    (hpt : ∀ n, morreyContRep hΩ hb hp (y n) ⟨x₀, hx₀⟩ = c₀)
    (hgrad : ∀ n i, ‖W1p.gradient (y n i)‖ ≤ M) :
    IsBounded (range y) := by
  obtain ⟨z₀, hz₀⟩ := (mem_closure_iff.mp hx₀ Set.univ isOpen_univ trivial).imp fun z hz ↦ hz.2
  have hpos : volume (Ω : Set E3) ≠ 0 := (Ω.isOpen.measure_pos volume ⟨z₀, hz₀⟩).ne'
  have : IsFiniteMeasure (volume.restrict (Ω : Set E3)) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨C_pw, hC_pw0, hpw⟩ :=
    W1p.exists_eLpNorm_value_sub_setAverage_le_of_isLipschitzDomainWith
      (p := (p : ℝ≥0∞)) hΩ hb hconn subset_rfl hpos
  let B₀ : ℝ := max M 0
  have hcoord : ∀ i : Fin 3, ∃ B : ℝ, ∀ n, ‖y n i‖ ≤ B := fun i ↦ by
    refine ⟨_, fun n ↦ scalar_w1p_norm_le (morreyCoordL hΩ hb hp) (morreyCoordL_ae hΩ hb hp)
      C_pw hC_pw0 hpw hx₀ (e3Basis.toBasis.equivFun c₀ i) B₀ (y n i) ?_
      ((hgrad n i).trans (le_max_left M 0))⟩
    have h := congrArg (fun v ↦ e3Basis.toBasis.equivFun v i) (hpt n)
    change e3Basis.toBasis.equivFun
        (∑ j : Fin 3, morreyCoordL hΩ hb hp (y n j) ⟨x₀, hx₀⟩ • e3Basis j) i =
      e3Basis.toBasis.equivFun c₀ i at h
    rw [← e3Basis_equivFun_symm_eq, LinearEquiv.apply_symm_apply] at h
    exact h
  choose B hB using hcoord
  refine isBounded_iff_forall_norm_le.mpr ⟨max (max (max (B 0) (B 1)) (B 2)) 0, ?_⟩
  rintro _ ⟨n, rfl⟩
  refine (pi_norm_le_iff_of_nonneg (le_max_right _ 0)).mpr fun i ↦ ?_
  fin_cases i
  · exact (hB 0 n).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  · exact (hB 1 n).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  · exact (hB 2 n).trans ((le_max_right _ _).trans (le_max_left _ _))

end WeakAndMorrey

end W1pVec3

end CalculusOfVariations
