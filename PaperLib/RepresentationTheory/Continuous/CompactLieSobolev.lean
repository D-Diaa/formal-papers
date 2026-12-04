/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Continuous.CompactLieLaplacian
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Group.Circle
public import TauCeti.Geometry.Manifold.Riemannian.Circle

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Geometry.Manifold.Riemannian.Harmonic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Geometry.Sphere.Connected
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.RepresentationTheory.Compact.IsotypicBlock.Basic

/-!
# Spectral Cutoff Projectors and Peter–Weyl Sobolev Spaces on Compact Lie Groups

This module defines spectral cutoff projectors and Peter–Weyl Sobolev spaces $H^s(K)$ on compact
Hausdorff smooth Lie groups $K$ equipped with a bi-invariant Riemannian metric, building on
`LieGroup.laplaceEigenvalue` from `PaperLib.RepresentationTheory.Continuous.CompactLieLaplacian`,
all proved under standard Lean axioms:

1. **Spectral cutoff set and orthogonal projector (`PaperLib.LieGroup.spectralCutoffSet`,
   `PaperLib.LieGroup.spectralCutoffSubmodule`, `PaperLib.LieGroup.laplaceSpectralProj`)**:
   Using the Peter–Weyl Hilbert basis `TauCeti.stdPeterWeylBasis ℂ K`, we define the eigenvalue
   cutoff set `{i | laplaceEigenvalue E i ≤ cutoff}`, the closed span `spectralCutoffSubmodule`,
   and the orthogonal projector `laplaceSpectralProj E cutoff` on $L^2(K)$. We establish the
   Peter–Weyl coordinate formula and preservation of almost-everywhere real-valued $L^2$ functions.
2. **Compact Lie Sobolev spaces $H^s(K)$ (`PaperLib.LieGroup.MemLieSobolev`,
   `PaperLib.LieGroup.lieSobolevNorm`)**:
   We define membership in $H^s(K)$ and the Sobolev norm via the $(1 + \lambda_i)^s$-weighted
   Peter–Weyl sum, prove monotonicity in $s$, closure under linear combinations and irreducible
   matrix coefficients, and prove the $L^2(K)$ and $L^1(K)$ spectral tail decay bounds.
3. **Intended-domain instantiation on `Circle` (`TauCeti.roundMetricCircle`)**:
   We verify that `TauCeti.roundMetricCircle` is bi-invariant on `Circle`, prove that the Laplace
   eigenvalue vanishes if and only if the representation class is trivial, and verify that the
   cosine mode belongs to $H^s(\mathbb{S}^1)$ for every $s \in \mathbb{R}$ and is annihilated by
   the zero-cutoff projector.

## Main definitions

* `PaperLib.LieGroup.spectralCutoffSet`, `PaperLib.LieGroup.spectralCutoffSubmodule`,
  `PaperLib.LieGroup.instHasOrthogonalProjectionSpectralCutoff`,
  `PaperLib.LieGroup.laplaceSpectralProj`:
  spectral cutoff set, subspace, orthogonal projection availability, and projector on $L^2(K)$.
* `PaperLib.LieGroup.MemLieSobolev`, `PaperLib.LieGroup.lieSobolevNorm`:
  Peter–Weyl Sobolev space $H^s(K)$ and Sobolev norm.
* `PaperLib.LieGroup.circleCosCont`:
  continuous real-part cosine mode on `Circle`.

## Main results

* `PaperLib.LieGroup.stdPeterWeylBasis_repr_laplaceSpectralProj`,
  `PaperLib.LieGroup.ae_im_eq_zero_laplaceSpectralProj`: Peter–Weyl coordinate formula and reality
  preservation for the spectral cutoff projector.
* `PaperLib.LieGroup.norm_sub_laplaceSpectralProj_le`,
  `PaperLib.LieGroup.integral_norm_sub_laplaceSpectralProj_le`:
  $L^2$ and $L^1$ spectral tail decay bounds for functions in $H^s(K)$.
* `PaperLib.LieGroup.circleIsContMDiffRiemannianBundle`,
  `PaperLib.LieGroup.isBiInvariantRiemannian_circle`,
  `PaperLib.LieGroup.laplaceEigenvalue_circle_eq_zero_iff`,
  `PaperLib.LieGroup.memLieSobolev_circle_cos`,
  `PaperLib.LieGroup.laplaceSpectralProj_zero_circle_cos`: instantiation on `Circle` with
  `TauCeti.roundMetricCircle`.

## References

* M. Ruzhansky and V. Turunen, *Pseudo-Differential Operators and Symmetries*,
  Birkhäuser Basel, 2009, DOI: 10.1007/978-3-7643-8514-9.
* M. E. Taylor, *Partial Differential Equations II*, 2nd ed., Springer New York, 2010/2011,
  DOI: 10.1007/978-1-4419-7052-7, Ch. 8.
* S. Helgason, *Groups and Geometric Analysis*, American Mathematical Society, 2000,
  DOI: 10.1090/surv/083.
* D. Bump, *Lie Groups*, 2nd ed., Springer GTM 225, 2013, Ch. 2.

## Tags

compact Lie group, Peter-Weyl theorem, Sobolev space, spectral projection, Laplace-Beltrami
-/

public section

open Bundle Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Manifold
open _root_.LieGroup

noncomputable section

namespace PaperLib.LieGroup

/-! ### 1. Spectral cutoff projector and compact Lie Sobolev space $H^s(K)$ -/

section SpectralCutoffSet

variable (E : Type*) {K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group K] [TopologicalSpace K] [ChartedSpace E K] [IsManifold 𝓘(ℝ, E) 2 K]
  [RiemannianBundle (fun x : K ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : K ↦ TangentSpace 𝓘(ℝ, E) x)]

include E in
/-- The set of irreducible unitary classes of `K` with Laplace–Beltrami eigenvalue at most
`cutoff`. -/
def spectralCutoffSet (cutoff : ℝ) : Set (TauCeti.IrrepClass ℂ K) :=
  {i : TauCeti.IrrepClass ℂ K | laplaceEigenvalue E i ≤ cutoff}

/-- Definitional formula for `PaperLib.LieGroup.spectralCutoffSet`. -/
theorem spectralCutoffSet_def (cutoff : ℝ) :
    spectralCutoffSet E cutoff = {i : TauCeti.IrrepClass ℂ K | laplaceEigenvalue E i ≤ cutoff} := by
  rw [spectralCutoffSet]

@[simp]
theorem mem_spectralCutoffSet_iff {cutoff : ℝ} {i : TauCeti.IrrepClass ℂ K} :
    i ∈ spectralCutoffSet E cutoff ↔ laplaceEigenvalue E i ≤ cutoff := by
  rw [spectralCutoffSet_def, Set.mem_ofPred_eq]

end SpectralCutoffSet

section SpectralCutoffDefs

variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [ChartedSpace E K]
  [IsManifold 𝓘(ℝ, E) 2 K] [MeasurableSpace K] [BorelSpace K]
  [RiemannianBundle (fun x : K ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : K ↦ TangentSpace 𝓘(ℝ, E) x)]

variable (E K) in
/-- Closed subspace of `Lp ℂ 2 (TauCeti.haarProb K)` spanned by Peter–Weyl matrix coefficients
of irreducible classes with Laplace–Beltrami eigenvalue at most `cutoff`. -/
def spectralCutoffSubmodule (cutoff : ℝ) :
    Submodule ℂ (Lp ℂ 2 (TauCeti.haarProb K)) :=
  (Submodule.span ℂ (TauCeti.stdPeterWeylBasis ℂ K ''
    {x | x.1 ∈ spectralCutoffSet E cutoff})).topologicalClosure

variable (E K) in
/-- Definitional characterization of `PaperLib.LieGroup.spectralCutoffSubmodule`. -/
theorem spectralCutoffSubmodule_def (cutoff : ℝ) :
    spectralCutoffSubmodule E K cutoff =
      (Submodule.span ℂ (TauCeti.stdPeterWeylBasis ℂ K ''
        {x | x.1 ∈ spectralCutoffSet E cutoff})).topologicalClosure := by
  rw [spectralCutoffSubmodule]

variable (E K) in
/-- `PaperLib.LieGroup.spectralCutoffSubmodule` is closed in `Lp ℂ 2 (TauCeti.haarProb K)`. -/
theorem isClosed_spectralCutoffSubmodule (cutoff : ℝ) :
    IsClosed (spectralCutoffSubmodule E K cutoff : Set (Lp ℂ 2 (TauCeti.haarProb K))) :=
  Submodule.isClosed_topologicalClosure _

variable (E K) in
/-- Orthogonal projection availability onto `PaperLib.LieGroup.spectralCutoffSubmodule`. -/
instance instHasOrthogonalProjectionSpectralCutoff (cutoff : ℝ) :
    (spectralCutoffSubmodule E K cutoff).HasOrthogonalProjection :=
  @Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ (Lp ℂ 2 (TauCeti.haarProb K)) _ _ _
    (spectralCutoffSubmodule E K cutoff)
    ((Submodule.isClosed_topologicalClosure _).isComplete.completeSpace_coe)

variable (E) in
/-- The orthogonal spectral cutoff projector onto the closed span of irreducible matrix
coefficients with `laplaceEigenvalue E i ≤ cutoff`. -/
def laplaceSpectralProj (cutoff : ℝ) :
    Lp ℂ 2 (TauCeti.haarProb K) →L[ℂ] Lp ℂ 2 (TauCeti.haarProb K) :=
  (spectralCutoffSubmodule E K cutoff).starProjection

variable (E) in
/-- Definitional formula for `PaperLib.LieGroup.laplaceSpectralProj`. -/
theorem laplaceSpectralProj_def (cutoff : ℝ) :
    laplaceSpectralProj E cutoff = (spectralCutoffSubmodule E K cutoff).starProjection := by
  rw [laplaceSpectralProj]

variable (E) in
/-- The image of `laplaceSpectralProj E cutoff` lies in `spectralCutoffSubmodule E K cutoff`. -/
theorem laplaceSpectralProj_apply_mem (cutoff : ℝ) (f : Lp ℂ 2 (TauCeti.haarProb K)) :
    laplaceSpectralProj E cutoff f ∈ spectralCutoffSubmodule E K cutoff :=
  Submodule.starProjection_apply_mem (spectralCutoffSubmodule E K cutoff) f

variable (E) in
/-- Membership in the compact Lie Sobolev space $H^s(K)$ defined by summability of the
Peter–Weyl coefficients weighted by `(1 + laplaceEigenvalue E x.1) ^ s`. -/
def MemLieSobolev (s : ℝ) (f : Lp ℂ 2 (TauCeti.haarProb K)) : Prop :=
  Summable fun x : (Σ i : TauCeti.IrrepClass ℂ K,
      Fin (TauCeti.IrrepClass.model i).dim × Fin (TauCeti.IrrepClass.model i).dim) ↦
    (1 + laplaceEigenvalue E x.1) ^ s * ‖(TauCeti.stdPeterWeylBasis ℂ K).repr f x‖ ^ 2

variable (E) in
/-- Definitional characterization of `PaperLib.LieGroup.MemLieSobolev`. -/
theorem memLieSobolev_def (s : ℝ) (f : Lp ℂ 2 (TauCeti.haarProb K)) :
    MemLieSobolev E s f =
      Summable fun x : (Σ i : TauCeti.IrrepClass ℂ K,
          Fin (TauCeti.IrrepClass.model i).dim × Fin (TauCeti.IrrepClass.model i).dim) ↦
        (1 + laplaceEigenvalue E x.1) ^ s *
          ‖(TauCeti.stdPeterWeylBasis ℂ K).repr f x‖ ^ 2 := by
  rw [MemLieSobolev]

variable (E) in
/-- Summability characterization of membership in `PaperLib.LieGroup.MemLieSobolev`. -/
theorem memLieSobolev_iff (s : ℝ) (f : Lp ℂ 2 (TauCeti.haarProb K)) :
    MemLieSobolev E s f ↔
      Summable fun x : (Σ i : TauCeti.IrrepClass ℂ K,
          Fin (TauCeti.IrrepClass.model i).dim × Fin (TauCeti.IrrepClass.model i).dim) ↦
        (1 + laplaceEigenvalue E x.1) ^ s *
          ‖(TauCeti.stdPeterWeylBasis ℂ K).repr f x‖ ^ 2 :=
  Iff.rfl

variable (E) in
/-- The compact Lie Sobolev $H^s(K)$-norm of `f : Lp ℂ 2 (TauCeti.haarProb K)`. -/
def lieSobolevNorm (s : ℝ) (f : Lp ℂ 2 (TauCeti.haarProb K)) : ℝ :=
  Real.sqrt (∑' x : (Σ i : TauCeti.IrrepClass ℂ K,
      Fin (TauCeti.IrrepClass.model i).dim × Fin (TauCeti.IrrepClass.model i).dim),
    (1 + laplaceEigenvalue E x.1) ^ s * ‖(TauCeti.stdPeterWeylBasis ℂ K).repr f x‖ ^ 2)

variable (E) in
/-- Definitional formula for `PaperLib.LieGroup.lieSobolevNorm`. -/
theorem lieSobolevNorm_def (s : ℝ) (f : Lp ℂ 2 (TauCeti.haarProb K)) :
    lieSobolevNorm E s f =
      Real.sqrt (∑' x : (Σ i : TauCeti.IrrepClass ℂ K,
          Fin (TauCeti.IrrepClass.model i).dim × Fin (TauCeti.IrrepClass.model i).dim),
        (1 + laplaceEigenvalue E x.1) ^ s *
          ‖(TauCeti.stdPeterWeylBasis ℂ K).repr f x‖ ^ 2) := by
  rw [lieSobolevNorm]

variable (E) in
/-- Formula for `PaperLib.LieGroup.lieSobolevNorm` as a square root of the weighted Peter–Weyl
series. -/
theorem lieSobolevNorm_apply (s : ℝ) (f : Lp ℂ 2 (TauCeti.haarProb K)) :
    lieSobolevNorm E s f =
      Real.sqrt (∑' x : (Σ i : TauCeti.IrrepClass ℂ K,
          Fin (TauCeti.IrrepClass.model i).dim × Fin (TauCeti.IrrepClass.model i).dim),
        (1 + laplaceEigenvalue E x.1) ^ s *
          ‖(TauCeti.stdPeterWeylBasis ℂ K).repr f x‖ ^ 2) := by
  rw [lieSobolevNorm]

end SpectralCutoffDefs

section ConjugateIrrep

variable {K : Type*} [Group K] [TopologicalSpace K]

private lemma irrepModel_inner_basis_self (M : TauCeti.IrrepModel ℂ K) (a : Fin M.dim) :
    ⟪M.basis a, M.basis a⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, M.basis.orthonormal.1 a]
  simp

omit [TopologicalSpace K] in
private lemma matrixCoeff_congr_apply {d d' : ℕ}
    {ρ₁ : ContRepresentation ℂ K (EuclideanSpace ℂ (Fin d))}
    {ρ₂ : ContRepresentation ℂ K (EuclideanSpace ℂ (Fin d'))}
    (e : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d'))
    (he : ContinuousLinearEquiv.congr e.toContinuousLinearEquiv ρ₁ = ρ₂)
    (v w : EuclideanSpace ℂ (Fin d)) (g : K) :
    ⟪ρ₂ g (e v), e w⟫_ℂ = ⟪ρ₁ g v, w⟫_ℂ := by
  simp [← he]

private lemma conjugate_isIrreducible (M : TauCeti.IrrepModel ℂ K) :
    (M.basis.conjugate M.rep).toRepresentation.IsIrreducible := by
  have : IsSimpleOrder (Subrepresentation M.rep.toRepresentation) := M.isIrreducible
  let V := EuclideanSpace ℂ (Fin M.dim)
  let invSub : Subrepresentation (M.basis.conjugate M.rep).toRepresentation →
      Subrepresentation M.rep.toRepresentation := fun W ↦
    { toSubmodule :=
        { carrier := {v : V | M.basis.conjugation v ∈ W.toSubmodule}
          add_mem' {u v} hu hv := by
            change M.basis.conjugation (u + v) ∈ W.toSubmodule
            rw [map_add]; exact W.toSubmodule.add_mem hu hv
          zero_mem' := by
            change M.basis.conjugation 0 ∈ W.toSubmodule
            rw [map_zero]; exact W.toSubmodule.zero_mem
          smul_mem' c {v} hv := by
            change M.basis.conjugation (c • v) ∈ W.toSubmodule
            rw [map_smulₛₗ]; exact W.toSubmodule.smul_mem (starRingEnd ℂ c) hv }
      apply_mem_toSubmodule g v hv := by
        change M.basis.conjugation (M.rep g v) ∈ W.toSubmodule
        have hm := W.apply_mem_toSubmodule g (hv : M.basis.conjugation v ∈ W.toSubmodule)
        change M.basis.conjugate M.rep g (M.basis.conjugation v) ∈ W.toSubmodule at hm
        rwa [M.basis.conjugate_apply, M.basis.conjCLM_apply,
          M.basis.conjugation_conjugation] at hm }
  have hnt : Nontrivial (Subrepresentation (M.basis.conjugate M.rep).toRepresentation) :=
    ⟨⟨⊥, ⊤, fun h ↦ bot_ne_top (α := Subrepresentation M.rep.toRepresentation) <|
      Subrepresentation.ext <| Submodule.ext fun x ↦
        ⟨fun hx ↦ hx.symm ▸ (⊤ : Submodule ℂ V).zero_mem, fun _ ↦ by
          have hx : M.basis.conjugation x ∈
              (⊤ : Subrepresentation (M.basis.conjugate M.rep).toRepresentation).toSubmodule :=
            Submodule.mem_top
          rw [← h] at hx
          have h0 : M.basis.conjugation x = 0 := hx
          rw [← M.basis.conjugation_conjugation x, h0, map_zero]
          exact Submodule.zero_mem _⟩⟩⟩
  refine { toNontrivial := hnt, eq_bot_or_eq_top := fun W ↦ ?_ }
  rcases eq_bot_or_eq_top (invSub W) with hbot | htop
  · left; refine Subrepresentation.ext (Submodule.ext fun x ↦
      ⟨fun hx ↦ ?_, fun hx ↦ hx.symm ▸ W.toSubmodule.zero_mem⟩)
    have hx' : M.basis.conjugation x ∈ (invSub W).toSubmodule := by
      change M.basis.conjugation (M.basis.conjugation x) ∈ W.toSubmodule
      rwa [M.basis.conjugation_conjugation]
    rw [hbot] at hx'
    have h0 : M.basis.conjugation x = 0 := hx'
    rw [← M.basis.conjugation_conjugation x, h0, map_zero]
    exact Submodule.zero_mem _
  · right
    refine Subrepresentation.ext (Submodule.ext fun x ↦ ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ ?_⟩)
    have hx' : M.basis.conjugation x ∈ (invSub W).toSubmodule := by
      rw [htop]; exact Submodule.mem_top
    change M.basis.conjugation (M.basis.conjugation x) ∈ W.toSubmodule at hx'
    rwa [M.basis.conjugation_conjugation] at hx'

end ConjugateIrrep

section SpectralCutoffProps

variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [ChartedSpace E K]
  [IsManifold 𝓘(ℝ, E) 2 K] [MeasurableSpace K] [BorelSpace K]
  [RiemannianBundle (fun x : K ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : K ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- A Peter–Weyl basis vector lies in `spectralCutoffSubmodule E K cutoff` if and only if its
Laplace–Beltrami eigenvalue is at most `cutoff`. -/
theorem stdPeterWeylBasis_mem_spectralCutoffSubmodule_iff (cutoff : ℝ)
    (x : Σ i : TauCeti.IrrepClass ℂ K,
      Fin (TauCeti.IrrepClass.model i).dim × Fin (TauCeti.IrrepClass.model i).dim) :
    TauCeti.stdPeterWeylBasis ℂ K x ∈ spectralCutoffSubmodule E K cutoff ↔
      laplaceEigenvalue E x.1 ≤ cutoff := by
  classical
  constructor
  · intro hx
    by_contra hlt
    have horth : ∀ y ∈ Submodule.span ℂ (TauCeti.stdPeterWeylBasis ℂ K ''
        {y | y.1 ∈ spectralCutoffSet E cutoff}),
        ⟪y, TauCeti.stdPeterWeylBasis ℂ K x⟫_ℂ = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem _ hm =>
        rcases hm with ⟨z, hz, rfl⟩
        exact (TauCeti.stdPeterWeylBasis ℂ K).orthonormal.inner_eq_zero fun hzx ↦ hlt (hzx ▸ hz)
      | zero => simp
      | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
      | smul c _ _ ha => rw [inner_smul_left, ha, mul_zero]
    have hmem_orth : TauCeti.stdPeterWeylBasis ℂ K x ∈
        (Submodule.span ℂ (TauCeti.stdPeterWeylBasis ℂ K ''
          {y | y.1 ∈ spectralCutoffSet E cutoff}))ᗮ :=
      (Submodule.mem_orthogonal _ _).mpr horth
    rw [← Submodule.orthogonal_closure, ← spectralCutoffSubmodule] at hmem_orth
    have hself : ⟪TauCeti.stdPeterWeylBasis ℂ K x, TauCeti.stdPeterWeylBasis ℂ K x⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hmem_orth _ hx
    have hnorm := (TauCeti.stdPeterWeylBasis ℂ K).orthonormal.1 x
    rw [inner_self_eq_norm_sq_to_K, hnorm] at hself
    norm_num at hself
  · intro hx
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, hx, rfl⟩)

/-- Peter–Weyl coordinate formula for `PaperLib.LieGroup.laplaceSpectralProj`: modes with
eigenvalue `≤ cutoff` are preserved and all higher modes are projected to `0`. -/
theorem stdPeterWeylBasis_repr_laplaceSpectralProj (cutoff : ℝ)
    (f : Lp ℂ 2 (TauCeti.haarProb K))
    (x : Σ i : TauCeti.IrrepClass ℂ K,
      Fin (TauCeti.IrrepClass.model i).dim × Fin (TauCeti.IrrepClass.model i).dim) :
    (TauCeti.stdPeterWeylBasis ℂ K).repr (laplaceSpectralProj E cutoff f) x =
      if laplaceEigenvalue E x.1 ≤ cutoff then (TauCeti.stdPeterWeylBasis ℂ K).repr f x else 0 := by
  classical
  let b := TauCeti.stdPeterWeylBasis ℂ K
  have hsub : f - (spectralCutoffSubmodule E K cutoff).starProjection f ∈
      (spectralCutoffSubmodule E K cutoff)ᗮ := Submodule.sub_starProjection_mem_orthogonal f
  have hmem : (spectralCutoffSubmodule E K cutoff).starProjection f ∈
      spectralCutoffSubmodule E K cutoff :=
    Submodule.starProjection_apply_mem (spectralCutoffSubmodule E K cutoff) f
  rw [laplaceSpectralProj, b.repr_apply_apply, b.repr_apply_apply]
  split_ifs with hx
  · have hex : b x ∈ spectralCutoffSubmodule E K cutoff :=
      (stdPeterWeylBasis_mem_spectralCutoffSubmodule_iff cutoff x).mpr hx
    have hperp := (Submodule.mem_orthogonal (spectralCutoffSubmodule E K cutoff)
      (f - (spectralCutoffSubmodule E K cutoff).starProjection f)).mp hsub (b x) hex
    rw [inner_sub_right, sub_eq_zero] at hperp
    exact hperp.symm
  · have horth : ∀ y ∈ Submodule.span ℂ
        (b '' {y | y.1 ∈ spectralCutoffSet E cutoff}), ⟪y, b x⟫_ℂ = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem _ hm =>
        rcases hm with ⟨z, hz, rfl⟩
        exact b.orthonormal.inner_eq_zero fun hzx ↦ hx (hzx ▸ hz)
      | zero => simp
      | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
      | smul c _ _ ha => rw [inner_smul_left, ha, mul_zero]
    have h0 : b x ∈ (Submodule.span ℂ
        (b '' {y | y.1 ∈ spectralCutoffSet E cutoff}))ᗮ :=
      (Submodule.mem_orthogonal _ _).mpr horth
    rw [← Submodule.orthogonal_closure] at h0
    exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp h0 _ hmem)

private lemma matrixCoeffLp_mem_span_class (S : Set (TauCeti.IrrepClass ℂ K))
    {j : TauCeti.IrrepClass ℂ K} (hj : j ∈ S)
    (v w : EuclideanSpace ℂ (Fin (TauCeti.IrrepClass.model j).dim)) :
    ContRepresentation.matrixCoeffLp (TauCeti.IrrepClass.model j).rep
      (TauCeti.IrrepClass.model j).continuous_rep v w ∈
      Submodule.span ℂ (TauCeti.stdPeterWeylBasis ℂ K '' {y | y.1 ∈ S}) := by
  have hblock := TauCeti.matrixCoeffLp_mem_peterWeylBlock (TauCeti.IrrepClass.model j) v w
  rw [TauCeti.peterWeylBlock_eq_span_range (TauCeti.IrrepClass.model (𝕜 := ℂ) (G := K)) j]
    at hblock
  refine Submodule.span_mono ?_ hblock
  rintro _ ⟨p, rfl⟩
  rw [← TauCeti.coe_stdPeterWeylBasis (𝕜 := ℂ) (G := K)]
  exact ⟨⟨j, p⟩, hj, rfl⟩

private noncomputable def conjCLMC : ℂ →L[ℝ] ℂ :=
  Complex.conjCLE.toContinuousLinearMap

/-- `lieSobolevNorm E s f` is always nonnegative. -/
theorem lieSobolevNorm_nonneg (s : ℝ) (f : Lp ℂ 2 (TauCeti.haarProb K)) :
    0 ≤ lieSobolevNorm E s f :=
  Real.sqrt_nonneg _

/-- `0` lies in `H^s(K)` for every `s : ℝ`. -/
theorem MemLieSobolev.zero (s : ℝ) : MemLieSobolev E s (0 : Lp ℂ 2 (TauCeti.haarProb K)) := by
  rw [memLieSobolev_iff]
  simp [summable_zero]

/-- Every `L²` function belongs to `H^0(K)`. -/
theorem memLieSobolev_zero (f : Lp ℂ 2 (TauCeti.haarProb K)) : MemLieSobolev E 0 f := by
  rw [memLieSobolev_iff]
  simpa using TauCeti.summable_norm_sq_peterWeylCoeff (TauCeti.isIrrepSkeleton_model ℂ K) f

/-- The `H^0(K)` Sobolev norm coincides with the `L²(K)` norm. -/
theorem lieSobolevNorm_zero (f : Lp ℂ 2 (TauCeti.haarProb K)) :
    lieSobolevNorm E 0 f = ‖f‖ := by
  rw [lieSobolevNorm_apply]
  have hts : ∑' x, (1 + laplaceEigenvalue E x.1) ^ (0 : ℝ) *
      ‖(TauCeti.stdPeterWeylBasis ℂ K).repr f x‖ ^ 2 = ‖f‖ ^ 2 := by
    simpa using TauCeti.tsum_norm_sq_peterWeylCoeff (TauCeti.isIrrepSkeleton_model ℂ K) f
  rw [hts, Real.sqrt_sq (norm_nonneg f)]

/-- Every Peter–Weyl basis vector lies in `H^s(K)` for every `s : ℝ`. -/
theorem memLieSobolev_stdPeterWeylBasis (s : ℝ)
    (x₀ : Σ i : TauCeti.IrrepClass ℂ K,
      Fin (TauCeti.IrrepClass.model i).dim × Fin (TauCeti.IrrepClass.model i).dim) :
    MemLieSobolev E s (TauCeti.stdPeterWeylBasis ℂ K x₀) := by
  classical
  rw [memLieSobolev_iff]
  refine summable_of_ne_finset_zero (s := {x₀}) fun x hx ↦ ?_
  have hne : x ≠ x₀ := by simpa using hx
  have hrepr : (TauCeti.stdPeterWeylBasis ℂ K).repr (TauCeti.stdPeterWeylBasis ℂ K x₀) x = 0 := by
    rw [HilbertBasis.repr_self, lp.single_apply, Pi.single_apply]; simp [hne]
  rw [hrepr, norm_zero, zero_pow two_ne_zero, mul_zero]

/-- `MemLieSobolev E s` is closed under scalar multiplication. -/
theorem MemLieSobolev.smul {s : ℝ} (c : ℂ) {f : Lp ℂ 2 (TauCeti.haarProb K)}
    (hf : MemLieSobolev E s f) :
    MemLieSobolev E s (c • f) := by
  rw [memLieSobolev_iff] at hf ⊢
  have hfun : (fun x ↦ (1 + laplaceEigenvalue E x.1) ^ s *
      ‖(TauCeti.stdPeterWeylBasis ℂ K).repr (c • f) x‖ ^ 2) =
      fun x ↦ ‖c‖ ^ 2 * ((1 + laplaceEigenvalue E x.1) ^ s *
        ‖(TauCeti.stdPeterWeylBasis ℂ K).repr f x‖ ^ 2) := by
    ext x
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    ring
  rw [hfun]
  exact hf.mul_left _

/-- `MemLieSobolev E s` is closed under negation. -/
theorem MemLieSobolev.neg {s : ℝ} {f : Lp ℂ 2 (TauCeti.haarProb K)}
    (hf : MemLieSobolev E s f) :
    MemLieSobolev E s (-f) := by
  simpa using hf.smul (-1 : ℂ)

end SpectralCutoffProps

section SpectralCutoffLieProps

variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
  [ChartedSpace E K] [LieGroup 𝓘(ℝ, E) ∞ K] [MeasurableSpace K] [BorelSpace K]
  [RiemannianBundle (fun x : K ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : K ↦ TangentSpace 𝓘(ℝ, E) x)]

private lemma laplaceSpectralProj_conjLp_comm (hbi : IsBiInvariantRiemannian E K) (cutoff : ℝ)
    (f : Lp ℂ 2 (TauCeti.haarProb K)) :
    conjCLMC.compLp (laplaceSpectralProj E cutoff f) =
      laplaceSpectralProj E cutoff (conjCLMC.compLp f) := by
  let J : Lp ℂ 2 (TauCeti.haarProb K) → Lp ℂ 2 (TauCeti.haarProb K) := conjCLMC.compLp
  -- Step 1: Algebraic and anti-unitary properties of pointwise conjugation on `L²(K)`.
  have hJ_ae : ∀ u, J u =ᵐ[TauCeti.haarProb K] fun g ↦ conjCLMC (u g) :=
    fun u ↦ ContinuousLinearMap.coeFn_compLp conjCLMC u
  have hJ_add : ∀ u v, J (u + v) = J u + J v := fun u v ↦ Lp.ext <| by
    filter_upwards [hJ_ae (u + v), hJ_ae u, hJ_ae v, Lp.coeFn_add u v,
      Lp.coeFn_add (J u) (J v)] with g huv hu hv hadd haddJ
    rw [huv, hadd, Pi.add_apply, map_add, haddJ, Pi.add_apply, hu, hv]
  have hJ_sub : ∀ u v, J (u - v) = J u - J v := fun u v ↦ Lp.ext <| by
    filter_upwards [hJ_ae (u - v), hJ_ae u, hJ_ae v, Lp.coeFn_sub u v,
      Lp.coeFn_sub (J u) (J v)] with g huv hu hv hsub hsubJ
    rw [huv, hsub, Pi.sub_apply, map_sub, hsubJ, Pi.sub_apply, hu, hv]
  have hJ_smul : ∀ (c : ℂ) u, J (c • u) = star c • J u := fun c u ↦ Lp.ext <| by
    filter_upwards [hJ_ae (c • u), hJ_ae u, Lp.coeFn_smul c u,
      Lp.coeFn_smul (star c) (J u)] with g hcu hu hs1 hs2
    have hsmul_step : conjCLMC (c • u g) = star c * conjCLMC (u g) := by
      simp [conjCLMC, smul_eq_mul, map_mul]
    rw [hcu, hs1, Pi.smul_apply, hsmul_step, hs2, Pi.smul_apply, hu, smul_eq_mul]
  have hJ_inner : ∀ u v, ⟪J u, J v⟫_ℂ = star ⟪u, v⟫_ℂ := fun u v ↦ by
    simp only [MeasureTheory.L2.inner_def]
    have hfun : (fun g ↦ ⟪(J u) g, (J v) g⟫_ℂ) =ᵐ[TauCeti.haarProb K]
        fun g ↦ (starRingEnd ℂ) ⟪u g, v g⟫_ℂ := by
      filter_upwards [hJ_ae u, hJ_ae v] with g hu hv
      rw [hu, hv]; simp [conjCLMC, mul_comm]
    rw [integral_congr_ae hfun, integral_conj, Complex.star_def]
  -- Step 2: `J` maps each Peter–Weyl basis vector in the cutoff set back into the cutoff subspace.
  have hJ_mem_gen : ∀ x ∈ {x : Σ i : TauCeti.IrrepClass ℂ K,
      Fin (TauCeti.IrrepClass.model i).dim × Fin (TauCeti.IrrepClass.model i).dim |
      x.1 ∈ spectralCutoffSet E cutoff},
      J (TauCeti.stdPeterWeylBasis ℂ K x) ∈ spectralCutoffSubmodule E K cutoff := by
    rintro ⟨i, a, b⟩ hi
    let M := TauCeti.IrrepClass.model i
    obtain ⟨j, e, he⟩ := (TauCeti.isIrrepSkeleton_model ℂ K).exists_congr_eq M.dim
      (M.basis.conjugate M.rep) (M.basis.continuous_conjugate M.rep M.continuous_rep)
      (M.basis.isUnitary_conjugate M.isUnitary) (conjugate_isIrreducible M)
    let Mj := TauCeti.IrrepClass.model j
    have hcoeff_eq : ∀ g : K,
        star ⟪M.rep g (M.basis a), M.basis b⟫_ℂ =
          ⟪Mj.rep g (e (M.basis.conjugation (M.basis a))),
            e (M.basis.conjugation (M.basis b))⟫_ℂ := fun g ↦ by
      have h1 := congrFun (congrArg DFunLike.coe
        (M.basis.star_matrixCoeff_eq_matrixCoeff_conjugate M.rep M.continuous_rep
          (M.basis a) (M.basis b))) g
      simp only [ContinuousMap.coe_star, Pi.star_apply, ContRepresentation.matrixCoeff_apply]
        at h1
      exact h1.trans (matrixCoeff_congr_apply e he _ _ g).symm
    have hne : ∃ g : K, ⟪M.rep g (M.basis a), M.basis b⟫_ℂ ≠ 0 := by
      rcases eq_or_ne a b with rfl | _
      · refine ⟨1, ?_⟩
        rw [map_one, one_apply_eq_self, irrepModel_inner_basis_self]
        exact one_ne_zero
      · by_contra hzero; push Not at hzero
        have hzero_lp : TauCeti.stdPeterWeylBasis ℂ K ⟨i, a, b⟩ = 0 := by
          rw [TauCeti.coe_stdPeterWeylBasis]; apply Lp.ext
          filter_upwards [TauCeti.coeFn_peterWeylFamily
            (TauCeti.IrrepClass.model (𝕜 := ℂ) (G := K)) ⟨i, a, b⟩,
            Lp.coeFn_zero ℂ 2 (TauCeti.haarProb K)] with g hg h0
          rw [hg, hzero g, mul_zero, h0, Pi.zero_apply]
        have h1 := (TauCeti.stdPeterWeylBasis ℂ K).orthonormal.1 ⟨i, a, b⟩
        rw [hzero_lp, norm_zero] at h1; norm_num at h1
    have heig_j : j ∈ spectralCutoffSet E cutoff := by
      have heq := laplaceEigenvalue_eq_of_star_matrixCoeff_eq hbi hne hcoeff_eq
      change laplaceEigenvalue E j ≤ cutoff; rw [← heq]; exact hi
    have hJ_eq : J (TauCeti.stdPeterWeylBasis ℂ K ⟨i, a, b⟩) =
        (Real.sqrt M.dim : ℂ) • ContRepresentation.matrixCoeffLp Mj.rep Mj.continuous_rep
          (e (M.basis.conjugation (M.basis a))) (e (M.basis.conjugation (M.basis b))) := by
      apply Lp.ext
      filter_upwards [hJ_ae (TauCeti.stdPeterWeylBasis ℂ K ⟨i, a, b⟩),
        TauCeti.coeFn_peterWeylFamily (TauCeti.IrrepClass.model (𝕜 := ℂ) (G := K)) ⟨i, a, b⟩,
        Lp.coeFn_smul (Real.sqrt M.dim : ℂ) (ContRepresentation.matrixCoeffLp Mj.rep
          Mj.continuous_rep (e (M.basis.conjugation (M.basis a)))
          (e (M.basis.conjugation (M.basis b)))),
        ContRepresentation.coeFn_matrixCoeffLp Mj.rep Mj.continuous_rep
          (e (M.basis.conjugation (M.basis a)))
          (e (M.basis.conjugation (M.basis b)))] with g hJg hpwg hsm hmc
      have hconj_coe : conjCLMC ((TauCeti.stdPeterWeylBasis ℂ K ⟨i, a, b⟩) g) =
          (starRingEnd ℂ) ((TauCeti.stdPeterWeylBasis ℂ K ⟨i, a, b⟩) g) := rfl
      have hpwg' : (TauCeti.stdPeterWeylBasis ℂ K ⟨i, a, b⟩) g =
          (Real.sqrt M.dim : ℂ) * ⟪M.rep g (M.basis a), M.basis b⟫_ℂ := by
        simpa [TauCeti.coe_stdPeterWeylBasis] using hpwg
      rw [hJg, hconj_coe, hpwg', map_mul, Complex.conj_ofReal, hsm, Pi.smul_apply, hmc, smul_eq_mul,
        ← Complex.star_def, hcoeff_eq g]
    rw [hJ_eq]
    exact Submodule.le_topologicalClosure _ (Submodule.smul_mem _ _
      (matrixCoeffLp_mem_span_class (spectralCutoffSet E cutoff) heig_j _ _))
  have hJ_mem_U : ∀ u ∈ spectralCutoffSubmodule E K cutoff,
      J u ∈ spectralCutoffSubmodule E K cutoff := fun u hu ↦ by
    have hspan : ∀ u ∈ Submodule.span ℂ (TauCeti.stdPeterWeylBasis ℂ K ''
        {x | x.1 ∈ spectralCutoffSet E cutoff}),
        J u ∈ spectralCutoffSubmodule E K cutoff := fun u hu ↦ by
      induction hu using Submodule.span_induction with
      | mem _ hm => rcases hm with ⟨x, hx, rfl⟩; exact hJ_mem_gen x hx
      | zero =>
        rw [show J 0 = 0 from Lp.ext <| by
          filter_upwards [hJ_ae (0 : Lp ℂ 2 (TauCeti.haarProb K)),
            Lp.coeFn_zero ℂ 2 (TauCeti.haarProb K)] with g hg h0
          rw [hg, h0, Pi.zero_apply, map_zero]]
        exact (spectralCutoffSubmodule E K cutoff).zero_mem
      | add _ _ _ _ hu hv =>
        rw [hJ_add]; exact (spectralCutoffSubmodule E K cutoff).add_mem hu hv
      | smul c _ _ hu =>
        rw [hJ_smul]; exact (spectralCutoffSubmodule E K cutoff).smul_mem (star c) hu
    exact ((Submodule.isClosed_topologicalClosure _).preimage
      (conjCLMC.lipschitzWith.continuous_compLp (map_zero conjCLMC))).closure_subset_iff.mpr
        hspan hu
  rw [laplaceSpectralProj]
  refine (Submodule.eq_starProjection_of_mem_orthogonal
    (hJ_mem_U _ ((spectralCutoffSubmodule E K cutoff).starProjection_apply_mem f)) ?_).symm
  rw [← hJ_sub, Submodule.mem_orthogonal]; intro u hu
  have hJJ : J (J u) = u := Lp.ext <| by
    filter_upwards [hJ_ae (J u), hJ_ae u] with g h1 h2; rw [h1, h2]; simp [conjCLMC]
  calc ⟪u, J (f - (spectralCutoffSubmodule E K cutoff).starProjection f)⟫_ℂ
      = ⟪J (J u), J (f - (spectralCutoffSubmodule E K cutoff).starProjection f)⟫_ℂ := by
          rw [hJJ]
    _ = star ⟪J u, f - (spectralCutoffSubmodule E K cutoff).starProjection f⟫_ℂ := hJ_inner _ _
    _ = star (0 : ℂ) := by
        rw [(Submodule.mem_orthogonal (spectralCutoffSubmodule E K cutoff) _).mp
          ((spectralCutoffSubmodule E K cutoff).sub_starProjection_mem_orthogonal f)
          (J u) (hJ_mem_U u hu)]
    _ = 0 := star_zero ℂ

/-- Under a bi-invariant Riemannian metric, the spectral cutoff projector `laplaceSpectralProj`
preserves almost-everywhere real-valued `L²` functions. -/
theorem ae_im_eq_zero_laplaceSpectralProj (hbi : IsBiInvariantRiemannian E K) (cutoff : ℝ)
    {f : Lp ℂ 2 (TauCeti.haarProb K)} (hf : ∀ᵐ g ∂TauCeti.haarProb K, (f g).im = 0) :
    ∀ᵐ g ∂TauCeti.haarProb K, (laplaceSpectralProj E cutoff f g).im = 0 := by
  have hJf : conjCLMC.compLp f = f := Lp.ext <| by
    filter_upwards [ContinuousLinearMap.coeFn_compLp conjCLMC f, hf] with g hg him
    rw [hg, conjCLMC]; exact Complex.ext rfl (by simp [him])
  have hJproj : conjCLMC.compLp (laplaceSpectralProj E cutoff f) =
      laplaceSpectralProj E cutoff f := by
    rw [laplaceSpectralProj_conjLp_comm hbi cutoff f, hJf]
  filter_upwards [ContinuousLinearMap.coeFn_compLp conjCLMC
      (laplaceSpectralProj E cutoff f), Lp.ext_iff.mp hJproj] with g hJg heq
  have hconj : (starRingEnd ℂ) (laplaceSpectralProj E cutoff f g) =
      laplaceSpectralProj E cutoff f g := by
    have h1 : conjCLMC (laplaceSpectralProj E cutoff f g) = laplaceSpectralProj E cutoff f g :=
      hJg ▸ heq
    simpa [conjCLMC] using h1
  have him_eq := congrArg Complex.im hconj
  simp only [Complex.conj_im] at him_eq
  linarith

/-- Monotonicity of `MemLieSobolev` in the Sobolev regularity exponent `s` (`r ≤ s`). -/
theorem MemLieSobolev.mono (hbi : IsBiInvariantRiemannian E K) {r s : ℝ} (hrs : r ≤ s)
    {f : Lp ℂ 2 (TauCeti.haarProb K)} (hf : MemLieSobolev E s f) :
    MemLieSobolev E r f := by
  rw [memLieSobolev_iff] at hf ⊢
  refine Summable.of_nonneg_of_le (fun x ↦ ?_) (fun x ↦ ?_) hf
  · exact mul_nonneg (Real.rpow_nonneg (by linarith [laplaceEigenvalue_nonneg hbi x.1]) _)
      (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by linarith [laplaceEigenvalue_nonneg hbi x.1]) hrs)
      (sq_nonneg _)

/-- Monotonicity of `lieSobolevNorm` in the Sobolev regularity exponent `s` (`r ≤ s`). -/
theorem lieSobolevNorm_mono (hbi : IsBiInvariantRiemannian E K) {r s : ℝ} (hrs : r ≤ s)
    {f : Lp ℂ 2 (TauCeti.haarProb K)} (hf : MemLieSobolev E s f) :
    lieSobolevNorm E r f ≤ lieSobolevNorm E s f := by
  rw [lieSobolevNorm_apply, lieSobolevNorm_apply]
  refine Real.sqrt_le_sqrt (Summable.tsum_le_tsum (fun x ↦ ?_) (hf.mono hbi hrs) hf)
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by linarith [laplaceEigenvalue_nonneg hbi x.1]) hrs)
    (sq_nonneg _)

/-- Exact $H^s$-norm of a Peter–Weyl basis vector under a bi-invariant Riemannian metric. -/
theorem lieSobolevNorm_stdPeterWeylBasis (hbi : IsBiInvariantRiemannian E K) (s : ℝ)
    (x₀ : Σ i : TauCeti.IrrepClass ℂ K,
      Fin (TauCeti.IrrepClass.model i).dim × Fin (TauCeti.IrrepClass.model i).dim) :
    lieSobolevNorm E s (TauCeti.stdPeterWeylBasis ℂ K x₀) =
      (1 + laplaceEigenvalue E x₀.1) ^ (s / 2) := by
  classical
  rw [lieSobolevNorm_apply]
  have hsum : ∑' x, (1 + laplaceEigenvalue E x.1) ^ s *
      ‖(TauCeti.stdPeterWeylBasis ℂ K).repr (TauCeti.stdPeterWeylBasis ℂ K x₀) x‖ ^ 2 =
      (1 + laplaceEigenvalue E x₀.1) ^ s := by
    rw [tsum_eq_single x₀]
    · rw [HilbertBasis.repr_self, lp.single_apply_self, norm_one, one_pow, mul_one]
    · intro x hx
      have hrepr : (TauCeti.stdPeterWeylBasis ℂ K).repr
          (TauCeti.stdPeterWeylBasis ℂ K x₀) x = 0 := by
        rw [HilbertBasis.repr_self, lp.single_apply, Pi.single_apply]; simp [hx]
      rw [hrepr, norm_zero, zero_pow two_ne_zero, mul_zero]
  have h1 : 0 ≤ 1 + laplaceEigenvalue E x₀.1 := by linarith [laplaceEigenvalue_nonneg hbi x₀.1]
  rw [hsum, ← Real.sqrt_sq (Real.rpow_nonneg h1 (s / 2)), ← Real.rpow_natCast,
    ← Real.rpow_mul h1, Nat.cast_ofNat, div_mul_cancel₀ s two_ne_zero]

/-- `MemLieSobolev E s` is closed under addition. -/
theorem MemLieSobolev.add (hbi : IsBiInvariantRiemannian E K) {s : ℝ}
    {f g : Lp ℂ 2 (TauCeti.haarProb K)}
    (hf : MemLieSobolev E s f) (hg : MemLieSobolev E s g) :
    MemLieSobolev E s (f + g) := by
  rw [memLieSobolev_iff] at hf hg ⊢
  refine Summable.of_nonneg_of_le (fun x ↦ ?_) (fun x ↦ ?_) ((hf.add hg).mul_left 2)
  · exact mul_nonneg (Real.rpow_nonneg (by linarith [laplaceEigenvalue_nonneg hbi x.1]) _)
      (sq_nonneg _)
  · have htri : ‖(TauCeti.stdPeterWeylBasis ℂ K).repr (f + g) x‖ ^ 2 ≤
        2 * (‖(TauCeti.stdPeterWeylBasis ℂ K).repr f x‖ ^ 2 +
          ‖(TauCeti.stdPeterWeylBasis ℂ K).repr g x‖ ^ 2) := by
      rw [map_add, lp.coeFn_add, Pi.add_apply]
      have h1 : ‖(TauCeti.stdPeterWeylBasis ℂ K).repr f x +
          (TauCeti.stdPeterWeylBasis ℂ K).repr g x‖ ≤
          ‖(TauCeti.stdPeterWeylBasis ℂ K).repr f x‖ +
            ‖(TauCeti.stdPeterWeylBasis ℂ K).repr g x‖ := norm_add_le _ _
      nlinarith [sq_nonneg (‖(TauCeti.stdPeterWeylBasis ℂ K).repr f x‖ -
          ‖(TauCeti.stdPeterWeylBasis ℂ K).repr g x‖),
        norm_nonneg ((TauCeti.stdPeterWeylBasis ℂ K).repr f x +
          (TauCeti.stdPeterWeylBasis ℂ K).repr g x)]
    have hw : 0 ≤ (1 + laplaceEigenvalue E x.1) ^ s :=
      Real.rpow_nonneg (by linarith [laplaceEigenvalue_nonneg hbi x.1]) _
    calc (1 + laplaceEigenvalue E x.1) ^ s *
          ‖(TauCeti.stdPeterWeylBasis ℂ K).repr (f + g) x‖ ^ 2
        ≤ (1 + laplaceEigenvalue E x.1) ^ s *
            (2 * (‖(TauCeti.stdPeterWeylBasis ℂ K).repr f x‖ ^ 2 +
              ‖(TauCeti.stdPeterWeylBasis ℂ K).repr g x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left htri hw
      _ = 2 * ((1 + laplaceEigenvalue E x.1) ^ s *
              ‖(TauCeti.stdPeterWeylBasis ℂ K).repr f x‖ ^ 2 +
            (1 + laplaceEigenvalue E x.1) ^ s *
              ‖(TauCeti.stdPeterWeylBasis ℂ K).repr g x‖ ^ 2) := by ring

/-- `MemLieSobolev E s` is closed under subtraction. -/
theorem MemLieSobolev.sub (hbi : IsBiInvariantRiemannian E K) {s : ℝ}
    {f g : Lp ℂ 2 (TauCeti.haarProb K)}
    (hf : MemLieSobolev E s f) (hg : MemLieSobolev E s g) :
    MemLieSobolev E s (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hbi hg.neg

/-- `MemLieSobolev E s` is closed under finite sums. -/
theorem memLieSobolev_sum (hbi : IsBiInvariantRiemannian E K) (s : ℝ) {ι : Type*}
    (t : Finset ι) (g : ι → Lp ℂ 2 (TauCeti.haarProb K))
    (hg : ∀ i ∈ t, MemLieSobolev E s (g i)) :
    MemLieSobolev E s (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction with
  | empty => rw [Finset.sum_empty, memLieSobolev_iff]; simp [summable_zero]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a t)).add hbi
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Every matrix coefficient of an irreducible unitary model `TauCeti.IrrepClass.model i` belongs
to `H^s(K)` for every `s : ℝ`. -/
theorem memLieSobolev_matrixCoeffLp (hbi : IsBiInvariantRiemannian E K) (s : ℝ)
    (i : TauCeti.IrrepClass ℂ K)
    (v w : EuclideanSpace ℂ (Fin (TauCeti.IrrepClass.model i).dim)) :
    MemLieSobolev E s (ContRepresentation.matrixCoeffLp
      (TauCeti.IrrepClass.model i).rep (TauCeti.IrrepClass.model i).continuous_rep v w) := by
  let M := TauCeti.IrrepClass.model i
  have hmem : ContRepresentation.matrixCoeffLp M.rep M.continuous_rep v w ∈
      Submodule.span ℂ (Set.range (TauCeti.peterWeylFamily
        (TauCeti.IrrepClass.model (𝕜 := ℂ) (G := K)))) :=
    TauCeti.matrixCoeffLp_mem_span_peterWeylFamily
      (TauCeti.IrrepClass.model (𝕜 := ℂ) (G := K)) i v w
  rw [← TauCeti.coe_stdPeterWeylBasis (𝕜 := ℂ) (G := K)] at hmem
  have hsub : ∀ u ∈ Submodule.span ℂ (Set.range (TauCeti.stdPeterWeylBasis ℂ K)),
      MemLieSobolev E s u := fun u hu ↦ by
    induction hu using Submodule.span_induction with
    | mem _ hm => rcases hm with ⟨x, rfl⟩; exact memLieSobolev_stdPeterWeylBasis s x
    | zero => rw [memLieSobolev_iff]; simp [summable_zero]
    | add _ _ _ _ ha hb => exact ha.add hbi hb
    | smul c _ _ ha => exact ha.smul c
  exact hsub _ hmem

/-- **Spectral tail inequality in `L²`**: for `0 ≤ cutoff`, `0 ≤ s`, and `f ∈ H^s(K)`, the `L²`
projection error `‖f - laplaceSpectralProj E cutoff f‖` decays at rate
`(1 + cutoff) ^ (-s / 2) * lieSobolevNorm E s f`. -/
theorem norm_sub_laplaceSpectralProj_le (hbi : IsBiInvariantRiemannian E K)
    {cutoff s : ℝ} (hcut : 0 ≤ cutoff) (hs : 0 ≤ s)
    {f : Lp ℂ 2 (TauCeti.haarProb K)} (hf : MemLieSobolev E s f) :
    ‖f - laplaceSpectralProj E cutoff f‖ ≤ (1 + cutoff) ^ (-s / 2) * lieSobolevNorm E s f := by
  have hcut1 : (0 : ℝ) < 1 + cutoff := by linarith
  have hsum_tail := TauCeti.summable_norm_sq_peterWeylCoeff (TauCeti.isIrrepSkeleton_model ℂ K)
    (f - laplaceSpectralProj E cutoff f)
  simp_rw [← TauCeti.stdPeterWeylBasis_repr_apply] at hsum_tail
  have hparseval : ‖f - laplaceSpectralProj E cutoff f‖ ^ 2 =
      ∑' x, ‖(TauCeti.stdPeterWeylBasis ℂ K).repr (f - laplaceSpectralProj E cutoff f) x‖ ^ 2 := by
    simpa only [TauCeti.stdPeterWeylBasis_repr_apply] using
      (TauCeti.tsum_norm_sq_peterWeylCoeff (TauCeti.isIrrepSkeleton_model ℂ K)
        (f - laplaceSpectralProj E cutoff f)).symm
  have hterm : ∀ x : Σ i : TauCeti.IrrepClass ℂ K,
      Fin (TauCeti.IrrepClass.model i).dim × Fin (TauCeti.IrrepClass.model i).dim,
      ‖(TauCeti.stdPeterWeylBasis ℂ K).repr (f - laplaceSpectralProj E cutoff f) x‖ ^ 2 ≤
        (1 + cutoff) ^ (-s) * ((1 + laplaceEigenvalue E x.1) ^ s *
          ‖(TauCeti.stdPeterWeylBasis ℂ K).repr f x‖ ^ 2) := fun x ↦ by
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, stdPeterWeylBasis_repr_laplaceSpectralProj]
    split_ifs with hx
    · rw [sub_self, norm_zero, sq, zero_mul]
      exact mul_nonneg (Real.rpow_nonneg hcut1.le _)
        (mul_nonneg (Real.rpow_nonneg (by linarith [laplaceEigenvalue_nonneg hbi x.1]) _)
          (sq_nonneg _))
    · rw [sub_zero]
      have hgt : 1 + cutoff < 1 + laplaceEigenvalue E x.1 := by linarith [lt_of_not_ge hx]
      have hpow : (1 + cutoff) ^ s ≤ (1 + laplaceEigenvalue E x.1) ^ s :=
        Real.rpow_le_rpow hcut1.le hgt.le hs
      have hinv : (1 + cutoff) ^ (-s) * (1 + cutoff) ^ s = 1 := by
        rw [Real.rpow_neg hcut1.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hcut1 s).ne']
      calc ‖(TauCeti.stdPeterWeylBasis ℂ K).repr f x‖ ^ 2
          = ((1 + cutoff) ^ (-s) * (1 + cutoff) ^ s) *
              ‖(TauCeti.stdPeterWeylBasis ℂ K).repr f x‖ ^ 2 := by rw [hinv, one_mul]
        _ ≤ (1 + cutoff) ^ (-s) * ((1 + laplaceEigenvalue E x.1) ^ s *
              ‖(TauCeti.stdPeterWeylBasis ℂ K).repr f x‖ ^ 2) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpow (sq_nonneg _)) (Real.rpow_nonneg hcut1.le _)
  have hf' := (memLieSobolev_iff E s f).mp hf
  have hsq : ‖f - laplaceSpectralProj E cutoff f‖ ^ 2 ≤
      (1 + cutoff) ^ (-s) * (lieSobolevNorm E s f) ^ 2 := by
    rw [hparseval, lieSobolevNorm_apply,
      Real.sq_sqrt (tsum_nonneg fun x ↦ mul_nonneg
        (Real.rpow_nonneg (by linarith [laplaceEigenvalue_nonneg hbi x.1]) _) (sq_nonneg _)),
      ← tsum_mul_left]
    exact Summable.tsum_le_tsum hterm hsum_tail (hf'.mul_left ((1 + cutoff) ^ (-s)))
  have hsq_eq : (1 + cutoff) ^ (-s) = ((1 + cutoff) ^ (-s / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hcut1.le, Nat.cast_ofNat]; ring_nf
  rw [hsq_eq, ← mul_pow] at hsq
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.rpow_nonneg hcut1.le _) (lieSobolevNorm_nonneg s f))).mp hsq

/-- **Spectral tail inequality in `L¹(haarProb K)`**: since `haarProb K` is a probability measure,
the `L¹` projection error is bounded by the same Sobolev decay factor. -/
theorem integral_norm_sub_laplaceSpectralProj_le (hbi : IsBiInvariantRiemannian E K)
    {cutoff s : ℝ} (hcut : 0 ≤ cutoff) (hs : 0 ≤ s)
    {f : Lp ℂ 2 (TauCeti.haarProb K)} (hf : MemLieSobolev E s f) :
    ∫ g, ‖(f - laplaceSpectralProj E cutoff f) g‖ ∂TauCeti.haarProb K ≤
      (1 + cutoff) ^ (-s / 2) * lieSobolevNorm E s f := by
  have hl1 := MeasureTheory.Lp.integral_norm_le_mul_norm (f - laplaceSpectralProj E cutoff f)
  have huniv : TauCeti.haarProb K Set.univ = 1 := measure_univ
  rw [huniv, ENNReal.one_rpow, ENNReal.toReal_one, one_mul] at hl1
  exact hl1.trans (norm_sub_laplaceSpectralProj_le hbi hcut hs hf)

end SpectralCutoffLieProps

/-! ### 2. Concrete intended-domain instantiation on `Circle` -/

section CircleWitness

/-- Dimension fact `finrank ℝ ℂ = 1 + 1` for the circle round-metric manifold instance. -/
local instance instCircleFinrankFactCompactLie : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  ⟨by norm_num [Complex.finrank_real_complex]⟩

/-- Standard charted space instance on `Circle`. -/
local instance instCircleChartedSpaceCompactLie :
    ChartedSpace (EuclideanSpace ℝ (Fin 1)) (Submonoid.unitSphere ℂ) :=
  instChartedSpaceEuclideanSpaceRealFinOfNatNatCircle

/-- Standard round Riemannian bundle metric on `Circle`. -/
local instance instRiemannianBundleCircleCompactLie :
    RiemannianBundle (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
  TauCeti.roundMetricCircle

/-- Smooth regularity bundle structure for `TauCeti.roundMetricCircle` on `Circle`. -/
theorem circleIsContMDiffRiemannianBundle :
    IsContMDiffRiemannianBundle (𝓡 1) 1 (EuclideanSpace ℝ (Fin 1))
      (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
  (⟨(TauCeti.sphereRoundMetric (E := ℂ) (n := 1)).inner,
    (TauCeti.sphereRoundMetric (E := ℂ) (n := 1)).contMDiff,
    fun x v w ↦ by
      rw [Circle.roundMetricCircle_inner x v w, ← mvfderiv_apply_eq_mfderiv_apply,
        ← mvfderiv_apply_eq_mfderiv_apply]
      exact (TauCeti.sphereRoundMetric_inner (E := ℂ) (n := 1) x v w).symm⟩ :
    IsContMDiffRiemannianBundle (𝓡 1) ω (EuclideanSpace ℝ (Fin 1))
      (fun x : Circle ↦ TangentSpace (𝓡 1) x)).of_le le_top

/-- Smoothness regularity instance for `TauCeti.roundMetricCircle` on `Circle`. -/
local instance instIsContMDiffRiemannianBundleCircleCompactLie :
    IsContMDiffRiemannianBundle (𝓡 1) 1 (EuclideanSpace ℝ (Fin 1))
      (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
  circleIsContMDiffRiemannianBundle

private lemma circle_coe_mul_left_isometry (g : Circle) :
    ∃ L : ℂ →ₗᵢ[ℝ] ℂ, ∀ z : Circle, ((g * z : Circle) : ℂ) = L (z : ℂ) := by
  let Lg : ℂ →ₗ[ℝ] ℂ :=
    { toFun u := (g : ℂ) * u
      map_add' u₁ u₂ := mul_add _ _ _
      map_smul' r u := by
        simp only [RingHom.id_apply, Algebra.smul_def, Complex.coe_algebraMap]; ring }
  refine ⟨⟨Lg, fun u ↦ ?_⟩, fun z ↦ by simp [Lg]⟩
  simp only [Lg, LinearMap.coe_mk, AddHom.coe_mk, norm_mul, Circle.norm_coe, one_mul]

/-- The round metric `TauCeti.roundMetricCircle` on `Circle` is bi-invariant. -/
theorem isBiInvariantRiemannian_circle :
    IsBiInvariantRiemannian (EuclideanSpace ℝ (Fin 1)) Circle := by
  have hleft : ∀ (g x : Circle) (v w : TangentSpace (𝓡 1) x),
      inner ℝ (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (g * ·) x v)
        (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (g * ·) x w) = inner ℝ v w := by
    intro g x v w
    obtain ⟨L, hL⟩ := circle_coe_mul_left_isometry g
    let incl : Circle → ℂ := fun z ↦ (z : ℂ)
    have hcomp_eq : (incl ∘ (g * ·)) = fun z : Circle ↦ L (incl z) := funext hL
    have hmd_incl : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) incl (g * x) :=
      (contMDiff_coe_sphere (E := ℂ) (m := ∞) (n := 1)).mdifferentiable (by simp) (g * x)
    have hmd_mul : MDifferentiableAt (𝓡 1) (𝓡 1) (g * ·) x := mdifferentiableAt_mul_left
    have hmd_incl_x : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) incl x :=
      (contMDiff_coe_sphere (E := ℂ) (m := ∞) (n := 1)).mdifferentiable (by simp) x
    have hmd_L : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (L.toContinuousLinearMap) (incl x) :=
      L.toContinuousLinearMap.differentiableAt.mdifferentiableAt
    have hchain1 : ∀ u : TangentSpace (𝓡 1) x,
        mfderiv (𝓡 1) 𝓘(ℝ, ℂ) incl (g * x) (mfderiv (𝓡 1) (𝓡 1) (g * ·) x u) =
          L (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) incl x u) := fun u ↦ by
      have hc1 : mfderiv (𝓡 1) 𝓘(ℝ, ℂ) incl (g * x) (mfderiv (𝓡 1) (𝓡 1) (g * ·) x u) =
          mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ L (incl z)) x u := by
        rw [← hcomp_eq]
        exact (mfderiv_comp_apply (I := 𝓡 1) (I' := 𝓡 1) (I'' := 𝓘(ℝ, ℂ))
          (g := incl) (f := (g * ·)) x hmd_incl hmd_mul u).symm
      have hc2 := mfderiv_comp_apply (I := 𝓡 1) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ))
        (g := (L.toContinuousLinearMap : ℂ → ℂ)) (f := incl) x hmd_L hmd_incl_x u
      rw [L.toContinuousLinearMap.mfderiv_eq] at hc2
      exact hc1.trans hc2
    have hLinner := L.inner_map_map (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) incl x v)
      (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) incl x w)
    exact (Circle.roundMetricCircle_inner (g * x) _ _).trans
      ((congrArg₂ (inner ℝ) (hchain1 v) (hchain1 w)).trans
        (hLinner.trans (Circle.roundMetricCircle_inner x v w).symm))
  refine (isBiInvariantRiemannian_iff (EuclideanSpace ℝ (Fin 1)) Circle).mpr
    ⟨hleft, fun g x v w ↦ ?_⟩
  have hcomm : (fun y : Circle ↦ y * g) = (g * ·) := funext fun z ↦ mul_comm z g
  have hpt : x * g = g * x := mul_comm x g
  rw [Circle.roundMetricCircle_inner (x * g), Circle.roundMetricCircle_inner x, hcomm, hpt]
  have hl := hleft g x v w
  rw [Circle.roundMetricCircle_inner (g * x), Circle.roundMetricCircle_inner x] at hl
  exact hl

/-- On `Circle` with `TauCeti.roundMetricCircle`, an irreducible unitary representation class has
vanishing Laplace–Beltrami eigenvalue if and only if it is trivial. -/
theorem laplaceEigenvalue_circle_eq_zero_iff (i : TauCeti.IrrepClass ℂ Circle) :
    laplaceEigenvalue (EuclideanSpace ℝ (Fin 1)) i = 0 ↔
      ∀ g : Circle, (TauCeti.IrrepClass.model i).rep g = 1 := by
  refine ⟨fun h0 g ↦ ?_, laplaceEigenvalue_eq_zero_of_rep_eq_one (EuclideanSpace ℝ (Fin 1))⟩
  let M := TauCeti.IrrepClass.model i
  have : ConnectedSpace Circle := TauCeti.connectedSpace_sphere (E := ℂ) 1
  have h2le : (2 : ℕ∞ω) ≤ ∞ := by simp
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℂ fun w ↦ ?_
  have hsm := contMDiff_irrepModel_matrixCoeff (EuclideanSpace ℝ (Fin 1)) M v w
  have hre0 : ∀ x : Circle, TauCeti.Manifold.laplaceBeltrami (𝓡 1)
      (fun y : Circle ↦ (⟪M.rep y v, w⟫_ℂ).re) x = 0 := fun x ↦ by
    have h := congrArg Complex.re (congrFun
      (posLaplaceBeltramiC_matrixCoeff isBiInvariantRiemannian_circle i v w) x)
    simp only [posLaplaceBeltramiC_apply, h0, Complex.ofReal_zero, zero_mul, Complex.zero_re,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, one_mul,
      Complex.ofReal_im, sub_zero, add_zero] at h
    linarith
  have him0 : ∀ x : Circle, TauCeti.Manifold.laplaceBeltrami (𝓡 1)
      (fun y : Circle ↦ (⟪M.rep y v, w⟫_ℂ).im) x = 0 := fun x ↦ by
    have h := congrArg Complex.im (congrFun
      (posLaplaceBeltramiC_matrixCoeff isBiInvariantRiemannian_circle i v w) x)
    simp only [posLaplaceBeltramiC_apply, h0, Complex.ofReal_zero, zero_mul, Complex.zero_im,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, one_mul,
      Complex.ofReal_re, zero_add] at h
    linarith
  have hre_const := TauCeti.Manifold.apply_eq_of_laplaceBeltrami_eq_zero
    (hsm.2.1.of_le h2le) hre0 g 1
  have him_const := TauCeti.Manifold.apply_eq_of_laplaceBeltrami_eq_zero
    (hsm.2.2.of_le h2le) him0 g 1
  simpa [one_apply_eq_self] using Complex.ext hre_const him_const

/-- The continuous real-part cosine mode `z ↦ ((z : ℂ).re : ℂ)` on `Circle`. -/
@[expose]
def circleCosCont : C(Circle, ℂ) where
  toFun z := ((z : ℂ).re : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp
    (Complex.continuous_re.comp continuous_subtype_val)

@[simp]
theorem circleCosCont_apply (z : Circle) : circleCosCont z = ((z : ℂ).re : ℂ) := rfl

private lemma circleCosCont_decomp :
    ∃ (j1 jm1 : TauCeti.IrrepClass ℂ Circle)
      (v1 : EuclideanSpace ℂ (Fin (TauCeti.IrrepClass.model j1).dim))
      (vm1 : EuclideanSpace ℂ (Fin (TauCeti.IrrepClass.model jm1).dim)),
      ((TauCeti.IrrepClass.model j1).rep (-1) ≠ 1) ∧
      ((TauCeti.IrrepClass.model jm1).rep (-1) ≠ 1) ∧
      ContinuousMap.toLp 2 (TauCeti.haarProb Circle) ℂ circleCosCont =
        ((2 : ℂ)⁻¹) • (ContRepresentation.matrixCoeffLp (TauCeti.IrrepClass.model j1).rep
            (TauCeti.IrrepClass.model j1).continuous_rep v1 v1 +
          ContRepresentation.matrixCoeffLp (TauCeti.IrrepClass.model jm1).rep
            (TauCeti.IrrepClass.model jm1).continuous_rep vm1 vm1) := by
  let M1 := TauCeti.circleZPowIrrepModel 1
  let Mm1 := TauCeti.circleZPowIrrepModel (-1)
  let a1 : Fin M1.dim := ⟨0, M1.dim_pos⟩
  let am1 : Fin Mm1.dim := ⟨0, Mm1.dim_pos⟩
  obtain ⟨j1, e1, he1⟩ := (TauCeti.isIrrepSkeleton_model ℂ Circle).exists_congr_eq M1.dim
    M1.rep M1.continuous_rep M1.isUnitary M1.isIrreducible
  obtain ⟨jm1, em1, hem1⟩ := (TauCeti.isIrrepSkeleton_model ℂ Circle).exists_congr_eq Mm1.dim
    Mm1.rep Mm1.continuous_rep Mm1.isUnitary Mm1.isIrreducible
  refine ⟨j1, jm1, e1 (M1.basis a1), em1 (Mm1.basis am1), ?_, ?_, ?_⟩
  -- Step 1: Neither `z ↦ z` nor `z ↦ z⁻¹` acts trivially at `-1`.
  · intro h
    have hc : ⟪e1 (M1.basis a1), e1 (M1.basis a1)⟫_ℂ = (-1 : ℂ) := by
      calc ⟪e1 (M1.basis a1), e1 (M1.basis a1)⟫_ℂ
          = ⟪(TauCeti.IrrepClass.model j1).rep (-1) (e1 (M1.basis a1)),
              e1 (M1.basis a1)⟫_ℂ := by rw [h, one_apply_eq_self]
        _ = ⟪M1.rep (-1) (M1.basis a1), M1.basis a1⟫_ℂ :=
            matrixCoeff_congr_apply e1 he1 _ _ (-1)
        _ = (-1 : ℂ) := by
            rw [TauCeti.circleZPowIrrepModel_rep_apply, inner_smul_left,
              irrepModel_inner_basis_self, mul_one, zpow_one]
            simp
    rw [inner_self_eq_norm_sq_to_K, e1.norm_map, M1.basis.orthonormal.1 a1] at hc
    norm_num at hc
  · intro h
    have hc : ⟪em1 (Mm1.basis am1), em1 (Mm1.basis am1)⟫_ℂ = (-1 : ℂ) := by
      calc ⟪em1 (Mm1.basis am1), em1 (Mm1.basis am1)⟫_ℂ
          = ⟪(TauCeti.IrrepClass.model jm1).rep (-1) (em1 (Mm1.basis am1)),
              em1 (Mm1.basis am1)⟫_ℂ := by rw [h, one_apply_eq_self]
        _ = ⟪Mm1.rep (-1) (Mm1.basis am1), Mm1.basis am1⟫_ℂ :=
            matrixCoeff_congr_apply em1 hem1 _ _ (-1)
        _ = (-1 : ℂ) := by
            rw [TauCeti.circleZPowIrrepModel_rep_apply, inner_smul_left,
              irrepModel_inner_basis_self, mul_one, zpow_neg_one]
            simp
    rw [inner_self_eq_norm_sq_to_K, em1.norm_map, Mm1.basis.orthonormal.1 am1] at hc
    norm_num at hc
  -- Step 2: Express `circleCosCont` in `L²(Circle)` as `(1/2) (z⁻¹ + z)`.
  · apply Lp.ext
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (TauCeti.haarProb Circle)
        circleCosCont,
      Lp.coeFn_smul ((2 : ℂ)⁻¹)
        (ContRepresentation.matrixCoeffLp (TauCeti.IrrepClass.model j1).rep
            (TauCeti.IrrepClass.model j1).continuous_rep
            (e1 (M1.basis a1)) (e1 (M1.basis a1)) +
          ContRepresentation.matrixCoeffLp (TauCeti.IrrepClass.model jm1).rep
            (TauCeti.IrrepClass.model jm1).continuous_rep
            (em1 (Mm1.basis am1)) (em1 (Mm1.basis am1))),
      Lp.coeFn_add
        (ContRepresentation.matrixCoeffLp (TauCeti.IrrepClass.model j1).rep
          (TauCeti.IrrepClass.model j1).continuous_rep (e1 (M1.basis a1)) (e1 (M1.basis a1)))
        (ContRepresentation.matrixCoeffLp (TauCeti.IrrepClass.model jm1).rep
          (TauCeti.IrrepClass.model jm1).continuous_rep
          (em1 (Mm1.basis am1)) (em1 (Mm1.basis am1))),
      ContRepresentation.coeFn_matrixCoeffLp (TauCeti.IrrepClass.model j1).rep
        (TauCeti.IrrepClass.model j1).continuous_rep (e1 (M1.basis a1)) (e1 (M1.basis a1)),
      ContRepresentation.coeFn_matrixCoeffLp (TauCeti.IrrepClass.model jm1).rep
        (TauCeti.IrrepClass.model jm1).continuous_rep
        (em1 (Mm1.basis am1)) (em1 (Mm1.basis am1))] with z hz hsmul hadd hf1 hfm1
    have h1z : ⟪(TauCeti.IrrepClass.model j1).rep z (e1 (M1.basis a1)),
        e1 (M1.basis a1)⟫_ℂ = ((z⁻¹ : Circle) : ℂ) := by
      rw [matrixCoeff_congr_apply e1 he1 _ _ z, TauCeti.circleZPowIrrepModel_rep_apply,
        inner_smul_left, irrepModel_inner_basis_self, mul_one, zpow_one]
      exact (Circle.coe_inv_eq_conj z).symm
    have hm1z : ⟪(TauCeti.IrrepClass.model jm1).rep z (em1 (Mm1.basis am1)),
        em1 (Mm1.basis am1)⟫_ℂ = (z : ℂ) := by
      rw [matrixCoeff_congr_apply em1 hem1 _ _ z, TauCeti.circleZPowIrrepModel_rep_apply,
        inner_smul_left, irrepModel_inner_basis_self, mul_one, zpow_neg_one]
      calc (starRingEnd ℂ) (z : ℂ)⁻¹
          = (starRingEnd ℂ) ((z⁻¹ : Circle) : ℂ) :=
            congrArg (starRingEnd ℂ) (Circle.coe_inv z).symm
        _ = (starRingEnd ℂ) ((starRingEnd ℂ) (z : ℂ)) :=
            congrArg (starRingEnd ℂ) (Circle.coe_inv_eq_conj z)
        _ = (z : ℂ) := Complex.conj_conj _
    rw [hz, hsmul, Pi.smul_apply, hadd, Pi.add_apply, hf1, hfm1, h1z, hm1z, smul_eq_mul]
    rw [circleCosCont_apply, Circle.coe_inv_eq_conj z]
    apply Complex.ext
    · simp only [Complex.ofReal_re, Complex.mul_re, Complex.inv_re, Complex.re_ofNat,
        Complex.normSq_ofNat, Complex.inv_im, Complex.im_ofNat, neg_zero, zero_div,
        Complex.add_re, Complex.conj_re, Complex.add_im, Complex.conj_im,
        zero_mul, sub_zero]
      ring
    · simp

/-- The cosine mode `z ↦ (z : ℂ).re` in `L²(haarProb Circle)` lies in every Sobolev space
`H^s(Circle)`. -/
theorem memLieSobolev_circle_cos (s : ℝ) :
    MemLieSobolev (EuclideanSpace ℝ (Fin 1)) s
      (ContinuousMap.toLp 2 (TauCeti.haarProb Circle) ℂ circleCosCont) := by
  obtain ⟨j1, jm1, v1, vm1, -, -, hcos_eq⟩ := circleCosCont_decomp
  rw [hcos_eq]
  exact ((memLieSobolev_matrixCoeffLp isBiInvariantRiemannian_circle s j1 v1 v1).add
    isBiInvariantRiemannian_circle
    (memLieSobolev_matrixCoeffLp isBiInvariantRiemannian_circle s jm1 vm1 vm1)).smul _

/-- The zero-cutoff spectral projector annihilates the cosine mode on `Circle`. -/
theorem laplaceSpectralProj_zero_circle_cos :
    laplaceSpectralProj (EuclideanSpace ℝ (Fin 1)) 0
      (ContinuousMap.toLp 2 (TauCeti.haarProb Circle) ℂ circleCosCont) = 0 := by
  obtain ⟨j1, jm1, v1, vm1, hj1_ne, hjm1_ne, hcos_eq⟩ := circleCosCont_decomp
  rw [hcos_eq]
  have hzero : ∀ (j : TauCeti.IrrepClass ℂ Circle)
      (v : EuclideanSpace ℂ (Fin (TauCeti.IrrepClass.model j).dim)),
      (TauCeti.IrrepClass.model j).rep (-1) ≠ 1 →
      laplaceSpectralProj (EuclideanSpace ℝ (Fin 1)) 0
        (ContRepresentation.matrixCoeffLp (TauCeti.IrrepClass.model j).rep
          (TauCeti.IrrepClass.model j).continuous_rep v v) = 0 := by
    intro j v hjne
    have hpos : 0 < laplaceEigenvalue (EuclideanSpace ℝ (Fin 1)) j := by
      refine lt_of_le_of_ne (laplaceEigenvalue_nonneg isBiInvariantRiemannian_circle j) ?_
      intro h0; exact hjne ((laplaceEigenvalue_circle_eq_zero_iff j).mp h0.symm (-1))
    apply (TauCeti.stdPeterWeylBasis ℂ Circle).repr.injective; ext x
    rw [stdPeterWeylBasis_repr_laplaceSpectralProj (E := EuclideanSpace ℝ (Fin 1)),
      map_zero, lp.coeFn_zero, Pi.zero_apply]
    split_ifs with hx
    · have hne_ix : x.1 ≠ j := fun hxj ↦ by rw [hxj] at hx; linarith
      have hmem := matrixCoeffLp_mem_span_class ({j} : Set (TauCeti.IrrepClass ℂ Circle))
        rfl v v
      rw [HilbertBasis.repr_apply_apply, inner_eq_zero_symm]
      refine Submodule.span_induction
        (p := fun u _ ↦ ⟪u, TauCeti.stdPeterWeylBasis ℂ Circle x⟫_ℂ = 0)
        ?_ (inner_zero_left _) (fun _ _ _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
        (fun c _ _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hmem
      rintro _ ⟨y, hy, rfl⟩
      exact (TauCeti.stdPeterWeylBasis ℂ Circle).orthonormal.inner_eq_zero
        fun hyx ↦ hne_ix (hyx ▸ hy)
    · rfl
  rw [map_smul, map_add, hzero j1 v1 hj1_ne, hzero jm1 vm1 hjm1_ne, add_zero, smul_zero]

end CircleWitness

end PaperLib.LieGroup

end
