/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Nil.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Nil.Curvature

/-!
# Intermediate Ricci Curvature and Jacobi Operator Lower Bounds

Pointwise and global nonnegative `k`-intermediate Ricci curvature (`Ric_k ≥ 0`) on smooth
Riemannian tangent bundles, monotonicity in `k`, local/global Riemannian isometry invariance,
inheritance across Riemannian products with flat factors, the sectional curvature lower bound and
vanishing of the tidal Jacobi operator along Ricci-null directions for `1 ≤ k ≤ n - 2`, and
non-vacuity and sharpness witnesses on spheres, Euclidean space, the Heisenberg group, and
trace-zero symmetric operators.

## Main declarations

* `CovariantDerivative.HasNonnegIntermediateRicciAt`,
  `CovariantDerivative.HasNonnegIntermediateRicci`: pointwise and global `Ric_k ≥ 0`.
* `CovariantDerivative.hasNonnegIntermediateRicciAt_iff_orthonormal_succ`,
  `CovariantDerivative.hasNonnegIntermediateRicciAt_iff_sum_inner_orthonormal_succ`,
  `CovariantDerivative.HasNonnegIntermediateRicciAt.mono`,
  `CovariantDerivative.HasNonnegIntermediateRicci.mono`: frame characterizations and monotonicity.
* `CovariantDerivative.hasNonnegIntermediateRicciAt_iff_of_isLocalRiemannianIsometry`,
  `CovariantDerivative.hasNonnegIntermediateRicci_iff_of_riemannianIsometry`,
  `CovariantDerivative.hasNonnegIntermediateRicciAt_of_prod_flat_left`,
  `CovariantDerivative.hasNonnegIntermediateRicci_of_prod_flat_left`,
  `CovariantDerivative.sectionalCurvature_nonneg_of_hasNonnegIntermediateRicciAt_one`,
  `CovariantDerivative.sectionalCurvature_nonneg_of_real_prod_hasNonnegIntermediateRicci_two`:
  isometry invariance and flat-product inheritance (`ℝ × M₂` with `Ric_2 ≥ 0` implies `K ≥ 0`).
* `CovariantDerivative.ricciTensor_nonneg_of_hasNonnegIntermediateRicciAt`,
  `CovariantDerivative.sectionalCurvature_ge_neg_mul_ricciTensor_of_hasNonnegIntermediateRicciAt`,
  `CovariantDerivative.inner_curvatureTensor_ge_neg_mul_ricciTensor`: Ricci nonnegativity and
  sectional lower bound `K(v, w) ≥ -((k - 1) / (n - 1 - k)) Ric(v, v)` for `1 ≤ k ≤ n - 2`.
* `CovariantDerivative.ricciTensor_eq_zero_iff_self_eq_zero_of_nonneg`,
  `CovariantDerivative.inner_curvatureTensor_eq_zero_of_ricciTensor_eq_zero`,
  `CovariantDerivative.inner_curvatureTensor_polar_eq_zero_of_ricciTensor_eq_zero`,
  `CovariantDerivative.curvatureTensor_self_eq_zero_of_ricciTensor_eq_zero`: Jacobi vanishing on
  `ker Ric` when `1 ≤ k` and `k + 2 ≤ finrank ℝ E`.
* `CovariantDerivative.hasNonnegIntermediateRicci_sphere`,
  `CovariantDerivative.hasNonnegIntermediateRicci_euclideanSpace`,
  `CovariantDerivative.not_hasNonnegIntermediateRicci_nil`,
  `CovariantDerivative.exists_symmetric_trace_zero_min_eigenvalue_neg_one`: witnesses & sharpness.
-/

public noncomputable section

open Bundle CovariantDerivative Function Manifold Metric Module Set
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace CovariantDerivative

private theorem orthonormal_pair {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) : Orthonormal ℝ ![u, v] := by
  have hvu : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm, huv]
  exact orthonormal_iff_ite.mpr fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [hu, hv, huv, hvu]

/-! ### 1. Pointwise and global intermediate Ricci nonnegativity (`Ric_k ≥ 0`) -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- A smooth metric-compatible connection `cov` has **nonnegative `k`-intermediate Ricci curvature
at `x`** (`Ric_k ≥ 0` at `x`) when for every unit vector `v : TangentSpace I x` and every
orthonormal `k`-tuple `e : Fin k → TangentSpace I x` orthogonal to `v`, the sum of sectional
curvatures `∑ i, K(v, e i)` is nonnegative. -/
def HasNonnegIntermediateRicciAt
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) (k : ℕ) : Prop :=
  ∀ (v : TangentSpace I x) (e : Fin k → TangentSpace I x),
    ‖v‖ = 1 → Orthonormal ℝ e → (∀ i, ⟪v, e i⟫_ℝ = 0) →
      0 ≤ ∑ i : Fin k, cov.sectionalCurvature hcov x v (e i)

/-- A smooth metric-compatible connection `cov` has **nonnegative `k`-intermediate Ricci curvature**
(`Ric_k ≥ 0`) on `M` when it has nonnegative `k`-intermediate Ricci curvature at every point. -/
def HasNonnegIntermediateRicci
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (k : ℕ) : Prop :=
  ∀ x : M, cov.HasNonnegIntermediateRicciAt hcov x k

theorem hasNonnegIntermediateRicciAt_iff
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) (k : ℕ) :
    cov.HasNonnegIntermediateRicciAt hcov x k ↔
      ∀ (v : TangentSpace I x) (e : Fin k → TangentSpace I x),
        ‖v‖ = 1 → Orthonormal ℝ e → (∀ i, ⟪v, e i⟫_ℝ = 0) →
          0 ≤ ∑ i : Fin k, cov.sectionalCurvature hcov x v (e i) := Iff.rfl

theorem hasNonnegIntermediateRicci_iff
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (k : ℕ) :
    cov.HasNonnegIntermediateRicci hcov k ↔
      ∀ x : M, cov.HasNonnegIntermediateRicciAt hcov x k := Iff.rfl

variable {cov} in
/-- Specialize global `Ric_k ≥ 0` to a point `x : M`. -/
theorem HasNonnegIntermediateRicci.hasNonnegIntermediateRicciAt
    {hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov}
    {k : ℕ} (h : cov.HasNonnegIntermediateRicci hcov k) (x : M) :
    cov.HasNonnegIntermediateRicciAt hcov x k := h x

@[simp] theorem hasNonnegIntermediateRicciAt_zero
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) : cov.HasNonnegIntermediateRicciAt hcov x 0 := by intro _ _ _ _ _; simp

@[simp] theorem hasNonnegIntermediateRicci_zero
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov) :
    cov.HasNonnegIntermediateRicci hcov 0 := fun x ↦ cov.hasNonnegIntermediateRicciAt_zero hcov x

/-- **Characterization of `Ric_k ≥ 0` via orthonormal `(k + 1)`-frames.** -/
theorem hasNonnegIntermediateRicciAt_iff_orthonormal_succ
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) (k : ℕ) :
    cov.HasNonnegIntermediateRicciAt hcov x k ↔
      ∀ f : Fin (k + 1) → TangentSpace I x, Orthonormal ℝ f →
        0 ≤ ∑ i : Fin k, cov.sectionalCurvature hcov x (f 0) (f i.succ) := by
  rw [cov.hasNonnegIntermediateRicciAt_iff]
  refine ⟨fun h f hf ↦ h (f 0) (fun i ↦ f i.succ) (hf.1 0)
    (orthonormal_iff_ite.mpr fun i j ↦ by
      rw [(orthonormal_iff_ite.mp hf) i.succ j.succ]; simp [Fin.succ_inj])
    (fun i ↦ hf.2 (Fin.succ_ne_zero i).symm), fun h v e hv he horth ↦ ?_⟩
  let f : Fin (k + 1) → TangentSpace I x := Fin.cons v e
  have hf : Orthonormal ℝ f := orthonormal_iff_ite.mpr <|
    Fin.cases (Fin.cases (by simp [f, hv]) fun j ↦
      by simp [f, horth j, (Fin.succ_ne_zero j).symm]) fun i ↦ Fin.cases
        (by simp [f, real_inner_comm, horth i, Fin.succ_ne_zero i]) fun j ↦
          by simp [f, (orthonormal_iff_ite.mp he) i j, Fin.succ_inj]
  simpa [f] using h f hf

/-- **Inner-product `(k + 1)`-frame characterization of `Ric_k ≥ 0`.** -/
theorem hasNonnegIntermediateRicciAt_iff_sum_inner_orthonormal_succ
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) (k : ℕ) :
    cov.HasNonnegIntermediateRicciAt hcov x k ↔
      ∀ f : Fin (k + 1) → TangentSpace I x, Orthonormal ℝ f →
        0 ≤ ∑ i : Fin k, ⟪cov.curvatureTensor x (f 0) (f i.succ) (f i.succ), f 0⟫_ℝ := by
  rw [cov.hasNonnegIntermediateRicciAt_iff_orthonormal_succ]
  refine forall_congr' fun f ↦ imp_congr_right fun hf ↦ ?_
  rw [show (∑ i : Fin k, cov.sectionalCurvature hcov x (f 0) (f i.succ)) =
      ∑ i : Fin k, ⟪cov.curvatureTensor x (f 0) (f i.succ) (f i.succ), f 0⟫_ℝ from
    Finset.sum_congr rfl fun i _ ↦ cov.sectionalCurvature_eq_of_orthonormal hcov x _ _
      (orthonormal_pair (hf.1 0) (hf.1 i.succ) (hf.2 (Fin.succ_ne_zero i).symm))]

/-- In dimensions `k + 1 > finrank ℝ E`, `Ric_k ≥ 0` holds vacuously at `x`. -/
theorem hasNonnegIntermediateRicciAt_of_finrank_le
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) {k : ℕ} (hk : Module.finrank ℝ E ≤ k) : cov.HasNonnegIntermediateRicciAt hcov x k := by
  rw [cov.hasNonnegIntermediateRicciAt_iff_orthonormal_succ]
  intro f hf; have hcard := hf.linearIndependent.fintype_card_le_finrank
  rw [Fintype.card_fin, TauCeti.finrank_tangentSpace] at hcard; omega

variable {cov} in
/-- **Monotonicity of `Ric_k ≥ 0` in `k`.** If `1 ≤ k₁ ≤ k₂`, then `Ric_{k₁} ≥ 0` at `x` implies
`Ric_{k₂} ≥ 0` at `x`. -/
theorem HasNonnegIntermediateRicciAt.mono
    {hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov}
    {x : M} {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂)
    (h : cov.HasNonnegIntermediateRicciAt hcov x k₁) :
    cov.HasNonnegIntermediateRicciAt hcov x k₂ := by
  intro v e hv he horth
  let κ : Fin k₂ → ℝ := fun j ↦ cov.sectionalCurvature hcov x v (e j)
  let S : Finset (Finset (Fin k₂)) := (Finset.univ : Finset (Fin k₂)).powersetCard k₁
  have htotal_nonneg : 0 ≤ ∑ s ∈ S, ∑ j ∈ s, κ j := Finset.sum_nonneg fun s hs ↦ by
    have hscard : s.card = k₁ := (Finset.mem_powersetCard.mp hs).2
    let emb : Fin k₁ ↪o Fin k₂ := s.orderEmbOfFin hscard
    have hval := h v (e ∘ emb) hv (he.comp emb emb.injective) (fun i ↦ horth (emb i))
    rwa [← s.image_orderEmbOfFin_univ hscard,
      Finset.sum_image (fun a _ b _ hab ↦ emb.injective hab)]
  have hdouble : (∑ s ∈ S, ∑ j ∈ s, κ j) =
      (Nat.choose (k₂ - 1) (k₁ - 1) : ℝ) * ∑ j : Fin k₂, κ j := by
    have hswap : (∑ s ∈ S, ∑ j ∈ s, κ j) =
        ∑ j : Fin k₂, ∑ s ∈ S.filter (fun s ↦ j ∈ s), κ j := by
      rw [show (∑ s ∈ S, ∑ j ∈ s, κ j) = ∑ s ∈ S, ∑ j : Fin k₂, if j ∈ s then κ j else 0 from
        Finset.sum_congr rfl fun s _ ↦ by rw [← Finset.sum_filter]; congr 1; ext j; simp,
        Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_filter _ _).symm
    rw [hswap, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, show S.filter (fun s ↦ j ∈ s) = S.filter ({j} ⊆ ·) by
      ext s; simp only [Finset.mem_filter, Finset.singleton_subset_iff]]
    congr 1; simpa [S] using congrArg (Nat.cast (R := ℝ))
      (Finset.card_filter_powersetCard_subset ({j} : Finset (Fin k₂)) Finset.univ k₁
        (Finset.subset_univ _) (by simpa using hk₁))
  rw [hdouble] at htotal_nonneg
  exact nonneg_of_mul_nonneg_right htotal_nonneg
    (by exact_mod_cast Nat.choose_pos (by omega : k₁ - 1 ≤ k₂ - 1))

variable {cov} in
/-- **Global monotonicity of `Ric_k ≥ 0` in `k`.** -/
theorem HasNonnegIntermediateRicci.mono
    {hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov}
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂)
    (h : cov.HasNonnegIntermediateRicci hcov k₁) :
    cov.HasNonnegIntermediateRicci hcov k₂ := fun x ↦ (h x).mono hk₁ hk

end Definitions

/-! ### 2. Invariance under local and global Riemannian isometries -/

section IsometryInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- **Pointwise equivalence of `Ric_k ≥ 0` under a local Riemannian isometry.** Because `df_x` is a
linear isometry equivalence carrying the Levi-Civita sectional curvature of `M` at `x` to that of
`N` at `f x`, `M` has `Ric_k ≥ 0` at `x` if and only if `N` has `Ric_k ≥ 0` at `f x`. -/
theorem hasNonnegIntermediateRicciAt_iff_of_isLocalRiemannianIsometry
    {f : M → N} (hf : TauCeti.IsLocalRiemannianIsometry I J f) (x : M) (k : ℕ) :
    (leviCivitaConnection I M).HasNonnegIntermediateRicciAt
        (isMetricCompatible_leviCivitaConnection I) x k ↔
      (leviCivitaConnection J N).HasNonnegIntermediateRicciAt
        (isMetricCompatible_leviCivitaConnection J) (f x) k := by
  obtain ⟨L, hL⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv x
  rw [hasNonnegIntermediateRicciAt_iff_orthonormal_succ,
    hasNonnegIntermediateRicciAt_iff_orthonormal_succ]
  refine ⟨fun h g hg ↦ ?_, fun h g hg ↦ ?_⟩
  · let g' : Fin (k + 1) → TangentSpace I x := fun i ↦ L.symm (g i)
    have hval := h g' (L.symm.toLinearIsometry.orthonormal_comp_iff.mpr hg)
    rwa [show (∑ i : Fin k, (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x (g' 0) (g' i.succ)) =
        ∑ i : Fin k, (leviCivitaConnection J N).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection J) (f x) (g 0) (g i.succ) from
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← hf.sectionalCurvature_mfderiv x (g' 0) (g' i.succ), ← hL, ← hL]; simp [g']] at hval
  · let g' : Fin (k + 1) → TangentSpace J (f x) := fun i ↦ L (g i)
    have hval := h g' (L.toLinearIsometry.orthonormal_comp_iff.mpr hg)
    rwa [show (∑ i : Fin k, (leviCivitaConnection J N).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection J) (f x) (g' 0) (g' i.succ)) =
        ∑ i : Fin k, (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x (g 0) (g i.succ) from
      Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [g']; rw [hL, hL, hf.sectionalCurvature_mfderiv]] at hval

/-- Pulling back `Ric_k ≥ 0` at `f x` along a local Riemannian isometry `f : M → N`. -/
theorem hasNonnegIntermediateRicciAt_of_isLocalRiemannianIsometry
    {f : M → N} (hf : TauCeti.IsLocalRiemannianIsometry I J f) {x : M} {k : ℕ}
    (h : (leviCivitaConnection J N).HasNonnegIntermediateRicciAt
      (isMetricCompatible_leviCivitaConnection J) (f x) k) :
    (leviCivitaConnection I M).HasNonnegIntermediateRicciAt
      (isMetricCompatible_leviCivitaConnection I) x k :=
  (hasNonnegIntermediateRicciAt_iff_of_isLocalRiemannianIsometry hf x k).mpr h

/-- **Pullback of global `Ric_k ≥ 0` along a local Riemannian isometry.** -/
theorem hasNonnegIntermediateRicci_of_isLocalRiemannianIsometry
    {f : M → N} (hf : TauCeti.IsLocalRiemannianIsometry I J f) {k : ℕ}
    (h : (leviCivitaConnection J N).HasNonnegIntermediateRicci
      (isMetricCompatible_leviCivitaConnection J) k) :
    (leviCivitaConnection I M).HasNonnegIntermediateRicci
      (isMetricCompatible_leviCivitaConnection I) k :=
  fun x ↦ hasNonnegIntermediateRicciAt_of_isLocalRiemannianIsometry hf (h (f x))

/-- **Equivalence of global `Ric_k ≥ 0` along a surjective local Riemannian isometry.** -/
theorem hasNonnegIntermediateRicci_iff_of_isLocalRiemannianIsometry
    {f : M → N} (hf : TauCeti.IsLocalRiemannianIsometry I J f) (hsurj : Surjective f) (k : ℕ) :
    (leviCivitaConnection I M).HasNonnegIntermediateRicci
        (isMetricCompatible_leviCivitaConnection I) k ↔
      (leviCivitaConnection J N).HasNonnegIntermediateRicci
        (isMetricCompatible_leviCivitaConnection J) k := by
  refine ⟨fun h y ↦ ?_, hasNonnegIntermediateRicci_of_isLocalRiemannianIsometry hf⟩
  obtain ⟨x, rfl⟩ := hsurj y
  exact (hasNonnegIntermediateRicciAt_iff_of_isLocalRiemannianIsometry hf x k).mp (h x)

/-- **Global Riemannian isometry invariance of `Ric_k ≥ 0`.** -/
theorem hasNonnegIntermediateRicci_iff_of_riemannianIsometry
    (Φ : TauCeti.RiemannianIsometry I J M N) (k : ℕ) :
    (leviCivitaConnection I M).HasNonnegIntermediateRicci
        (isMetricCompatible_leviCivitaConnection I) k ↔
      (leviCivitaConnection J N).HasNonnegIntermediateRicci
        (isMetricCompatible_leviCivitaConnection J) k :=
  hasNonnegIntermediateRicci_iff_of_isLocalRiemannianIsometry Φ.isLocalRiemannianIsometry
    (EquivLike.surjective Φ) k

end IsometryInvariance

section ProductInheritance

open scoped TauCeti

/-- `Ric_1 ≥ 0` at `x` implies nonnegative sectional curvature `0 ≤ K(v, w)` for all tangent
vectors `v w : TangentSpace I x`. -/
theorem sectionalCurvature_nonneg_of_hasNonnegIntermediateRicciAt_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    {hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov}
    {x : M} (h : cov.HasNonnegIntermediateRicciAt hcov x 1) (v w : TangentSpace I x) :
    0 ≤ cov.sectionalCurvature hcov x v w := by
  rcases eq_or_ne v 0 with rfl | hv; · simp
  have hv_sq : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  let w' : TangentSpace I x := w - (⟪v, w⟫_ℝ / ‖v‖ ^ 2) • v
  have hsec_eq : cov.sectionalCurvature hcov x v w = cov.sectionalCurvature hcov x v w' := by
    simpa [w', sub_eq_add_neg, neg_smul] using
      (cov.sectionalCurvature_add_smul_right hcov x v w (-(⟪v, w⟫_ℝ / ‖v‖ ^ 2))).symm
  rw [hsec_eq]
  rcases eq_or_ne w' 0 with hw0 | hw'; · simp [hw0]
  let u : TangentSpace I x := ‖v‖⁻¹ • v
  let z : TangentSpace I x := ‖w'‖⁻¹ • w'
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hv
  have hz_norm : ‖z‖ = 1 := norm_smul_inv_norm hw'
  have huz : ⟪u, z⟫_ℝ = 0 := by
    have hvw' : ⟪v, w'⟫_ℝ = 0 := by
      dsimp only [w']; rw [inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hv_sq, sub_self]
    simp [u, z, real_inner_smul_left, real_inner_smul_right, hvw']
  rw [(cov.sectionalCurvature_smul_smul hcov x v w' ‖v‖⁻¹ ‖w'‖⁻¹
    (inv_ne_zero (norm_ne_zero_iff.mpr hv)) (inv_ne_zero (norm_ne_zero_iff.mpr hw'))).symm]
  simpa [u, z] using h u (fun _ ↦ z) hu_norm
    (orthonormal_iff_ite.mpr fun i j ↦ by simp [Subsingleton.elim i j, hz_norm]) fun _ ↦ huz

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [T2Space M₁] [IsManifold I₁ ∞ M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [T2Space M₂] [IsManifold I₂ ∞ M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]

/-- **Pointwise product inheritance of intermediate Ricci curvature across a flat factor.** If
`M₁ × M₂` satisfies `Ric_{k+1} ≥ 0` at `(x₁, x₂)` and `M₁` is flat at `x₁`
(`curvatureTensor x₁ = 0`) with `1 ≤ finrank ℝ E₁`, then `M₂` satisfies `Ric_k ≥ 0` at `x₂`. -/
theorem hasNonnegIntermediateRicciAt_of_prod_flat_left
    {x₁ : M₁} {x₂ : M₂} {k : ℕ} (hdim : 1 ≤ Module.finrank ℝ E₁)
    (hflat : (leviCivitaConnection I₁ M₁).curvatureTensor x₁ = 0)
    (hprod : (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂)).HasNonnegIntermediateRicciAt
      (isMetricCompatible_leviCivitaConnection (I₁.prod I₂)) (x₁, x₂) (k + 1)) :
    (leviCivitaConnection I₂ M₂).HasNonnegIntermediateRicciAt
      (isMetricCompatible_leviCivitaConnection I₂) x₂ k := by
  have : Nontrivial (TangentSpace I₁ x₁) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [TauCeti.finrank_tangentSpace]; omega)
  obtain ⟨u, hu⟩ := exists_ne (0 : TangentSpace I₁ x₁)
  let u₀ : TangentSpace I₁ x₁ := ‖u‖⁻¹ • u
  have hu₀ : ‖u₀‖ = 1 := norm_smul_inv_norm hu
  let eqv := TauCeti.Manifold.tangentSpaceProdEquiv (I := I₁) (J := I₂) (x₁, x₂)
  intro v e hv he horth
  let V : TangentSpace (I₁.prod I₂) (x₁, x₂) := eqv.symm (0, v)
  let U₀ : TangentSpace (I₁.prod I₂) (x₁, x₂) := eqv.symm (u₀, 0)
  let E : Fin (k + 1) → TangentSpace (I₁.prod I₂) (x₁, x₂) := Fin.cons U₀ fun i ↦ eqv.symm (0, e i)
  have hV_norm : ‖V‖ = 1 := by
    have hV_sq : ‖V‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, TauCeti.Manifold.inner_tangentSpace_prod]
      dsimp only [V]; rw [ContinuousLinearEquiv.apply_symm_apply]; simp [hv]
    nlinarith [norm_nonneg V]
  have hU₀_norm : ‖U₀‖ = 1 := by
    have hU₀_sq : ‖U₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, TauCeti.Manifold.inner_tangentSpace_prod]
      dsimp only [U₀]; rw [ContinuousLinearEquiv.apply_symm_apply]; simp [hu₀]
    nlinarith [norm_nonneg U₀]
  have hE : Orthonormal ℝ E := orthonormal_iff_ite.mpr <| Fin.cases
    (Fin.cases (by dsimp only [E]; rw [Fin.cons_zero, real_inner_self_eq_norm_sq, hU₀_norm]; simp)
      fun j ↦ by
        dsimp only [E, U₀]; rw [Fin.cons_zero, Fin.cons_succ,
          TauCeti.Manifold.inner_tangentSpace_prod, ContinuousLinearEquiv.apply_symm_apply,
          ContinuousLinearEquiv.apply_symm_apply]; simp [(Fin.succ_ne_zero j).symm])
    fun i ↦ Fin.cases
      (by
        dsimp only [E, U₀]; rw [Fin.cons_succ, Fin.cons_zero,
          TauCeti.Manifold.inner_tangentSpace_prod, ContinuousLinearEquiv.apply_symm_apply,
          ContinuousLinearEquiv.apply_symm_apply]; simp [Fin.succ_ne_zero i])
      fun j ↦ by
        dsimp only [E]; rw [Fin.cons_succ, Fin.cons_succ,
          TauCeti.Manifold.inner_tangentSpace_prod, ContinuousLinearEquiv.apply_symm_apply,
          ContinuousLinearEquiv.apply_symm_apply]
        simp [(orthonormal_iff_ite.mp he) i j, Fin.succ_inj]
  have hVE (i : Fin (k + 1)) : ⟪V, E i⟫_ℝ = 0 := Fin.cases
    (by
      dsimp only [E, V, U₀]; rw [Fin.cons_zero, TauCeti.Manifold.inner_tangentSpace_prod,
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]; simp)
    (fun j ↦ by
      dsimp only [E, V]; rw [Fin.cons_succ, TauCeti.Manifold.inner_tangentSpace_prod,
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
      simp [horth j]) i
  have hval := hprod V E hV_norm hE hVE
  have hsec0 : (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂)).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection (I₁.prod I₂)) (x₁, x₂) V (E 0) = 0 := by
    rw [sectionalCurvature_eq_of_orthonormal _ _ (x₁, x₂) V (E 0)
      (orthonormal_pair hV_norm (hE.1 0) (hVE 0)), TauCeti.Manifold.inner_tangentSpace_prod,
      TauCeti.Manifold.tangentSpaceProdEquiv_curvatureTensor_leviCivitaConnection_prod]
    dsimp only [V, E, U₀]; rw [Fin.cons_zero, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]; simp [hflat]
  have hsec_succ (i : Fin k) : (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂)).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection (I₁.prod I₂)) (x₁, x₂) V (E i.succ) =
      (leviCivitaConnection I₂ M₂).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I₂) x₂ v (e i) := by
    rw [sectionalCurvature_eq_of_orthonormal _ _ (x₁, x₂) V (E i.succ)
      (orthonormal_pair hV_norm (hE.1 i.succ) (hVE i.succ)),
      sectionalCurvature_eq_of_orthonormal _ _ x₂ v (e i) (orthonormal_pair hv (he.1 i) (horth i)),
      TauCeti.Manifold.inner_tangentSpace_prod,
      TauCeti.Manifold.tangentSpaceProdEquiv_curvatureTensor_leviCivitaConnection_prod]
    dsimp only [V, E]; rw [Fin.cons_succ, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]; simp [hflat]
  rw [Fin.sum_univ_succ, hsec0, zero_add] at hval; simpa only [hsec_succ] using hval

/-- **Global product inheritance of `Ric_k ≥ 0` across a nonempty flat factor.** -/
theorem hasNonnegIntermediateRicci_of_prod_flat_left
    [Nonempty M₁] {k : ℕ} (hdim : 1 ≤ Module.finrank ℝ E₁)
    (hflat : ∀ x₁ : M₁, (leviCivitaConnection I₁ M₁).curvatureTensor x₁ = 0)
    (hprod : (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂)).HasNonnegIntermediateRicci
      (isMetricCompatible_leviCivitaConnection (I₁.prod I₂)) (k + 1)) :
    (leviCivitaConnection I₂ M₂).HasNonnegIntermediateRicci
      (isMetricCompatible_leviCivitaConnection I₂) k := by
  obtain ⟨x₁⟩ := ‹Nonempty M₁›
  exact fun x₂ ↦ hasNonnegIntermediateRicciAt_of_prod_flat_left hdim (hflat x₁) (hprod (x₁, x₂))

/-- **Nonnegative sectional curvature on `M₂` from `Ric_2 ≥ 0` on `ℝ × M₂`.** -/
theorem sectionalCurvature_nonneg_of_real_prod_hasNonnegIntermediateRicci_two
    (hprod : (leviCivitaConnection (𝓘(ℝ, ℝ).prod I₂) (ℝ × M₂)).HasNonnegIntermediateRicci
      (isMetricCompatible_leviCivitaConnection (𝓘(ℝ, ℝ).prod I₂)) 2)
    (y : M₂) (v w : TangentSpace I₂ y) :
    0 ≤ (leviCivitaConnection I₂ M₂).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I₂) y v w :=
  sectionalCurvature_nonneg_of_hasNonnegIntermediateRicciAt_one
    (hasNonnegIntermediateRicci_of_prod_flat_left (I₁ := 𝓘(ℝ, ℝ)) (M₁ := ℝ) (k := 1) (by simp)
      TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space hprod y) v w

end ProductInheritance

/-! ### 3. Pointwise Ricci nonnegativity and sectional curvature lower bound -/

section OrthogonalTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- Orthogonal-complement trace formula for Ricci curvature on `(ℝ ∙ w)ᗮ`. -/
private theorem sum_inner_orthogonal_eq_ricciTensor
    (x : M) (w : TangentSpace I x) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (ℝ ∙ w)ᗮ) :
    ∑ i : ι, ⟪cov.curvatureTensor x (b i : TangentSpace I x) w w,
      (b i : TangentSpace I x)⟫_ℝ = cov.ricciTensor x w w := by
  rcases eq_or_ne w 0 with rfl | hw; · simp
  let bFull := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [cov.ricciTensor_eq_sum_inner x bFull w w]
  let A : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    { toFun := fun z ↦ cov.curvatureTensor x z w w, map_add' := by simp, map_smul' := by simp }
  have hAw : A w = 0 := by
    dsimp only [A]; rw [LinearMap.coe_mk, AddHom.coe_mk, cov.curvatureTensor_self]; simp
  have hw_sq : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hdecomp (u : TangentSpace I x) : u = (⟪w, u⟫_ℝ / ‖w‖ ^ 2) • w +
      ∑ i : ι, ⟪(b i : TangentSpace I x), u⟫_ℝ • (b i : TangentSpace I x) := by
    let uOrth : (ℝ ∙ w)ᗮ := ⟨u - (⟪w, u⟫_ℝ / ‖w‖ ^ 2) • w, by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hw_sq, real_inner_comm u w, sub_self]⟩
    have hval : (∑ i : ι, ⟪b i, uOrth⟫_ℝ • (b i : TangentSpace I x)) =
        u - (⟪w, u⟫_ℝ / ‖w‖ ^ 2) • w := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (b.sum_repr' uOrth)
    have hinner (i : ι) : ⟪b i, uOrth⟫_ℝ = ⟪(b i : TangentSpace I x), u⟫_ℝ := by
      change ⟪(b i : TangentSpace I x), u - (⟪w, u⟫_ℝ / ‖w‖ ^ 2) • w⟫_ℝ = _
      rw [inner_sub_right, real_inner_smul_right,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b i).2, mul_zero, sub_zero]
    simp_rw [← hinner, hval]; abel
  have hexpand (j) : ⟪bFull j, A (bFull j)⟫_ℝ = ∑ i : ι,
      ⟪(b i : TangentSpace I x), bFull j⟫_ℝ * ⟪bFull j, A (b i : TangentSpace I x)⟫_ℝ := by
    have hAj : A (bFull j) =
        ∑ i : ι, ⟪(b i : TangentSpace I x), bFull j⟫_ℝ • A (b i : TangentSpace I x) := by
      conv_lhs => rw [hdecomp (bFull j)]
      rw [map_add, map_smul, hAw, smul_zero, zero_add, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_smul A _ _
    rw [hAj, inner_sum]; exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_right _ _ _
  change ∑ i : ι, ⟪A (b i : TangentSpace I x), (b i : TangentSpace I x)⟫_ℝ =
    ∑ j, ⟪bFull j, A (bFull j)⟫_ℝ
  simp_rw [hexpand]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [bFull.sum_inner_mul_inner (b i : TangentSpace I x) (A (b i : TangentSpace I x)),
      real_inner_comm]

end OrthogonalTrace

section AlgebraicBounds

private theorem orthonormal_coe_comp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Submodule ℝ V} {ι κ : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ W)
    {emb : κ → ι} (hemb : Injective emb) : Orthonormal ℝ (fun i : κ ↦ (b (emb i) : V)) := by
  classical
  exact (orthonormal_iff_ite.mpr fun i j ↦
    (orthonormal_iff_ite.mp b.orthonormal) i j).comp emb hemb

private theorem exists_orthonormalBasis_orthogonal_zero_eq
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {v w : V} (hw : ‖w‖ = 1) (hvw : ⟪v, w⟫_ℝ = 0) (hm_pos : 0 < Module.finrank ℝ (ℝ ∙ v)ᗮ) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ (ℝ ∙ v)ᗮ)) ℝ (ℝ ∙ v)ᗮ,
      (b ⟨0, hm_pos⟩ : V) = w := by
  let wSub : (ℝ ∙ v)ᗮ := ⟨w, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hvw⟩
  let s0 : Set (Fin (Module.finrank ℝ (ℝ ∙ v)ᗮ)) := {⟨0, hm_pos⟩}
  have hv0_ortho : Orthonormal ℝ (s0.domRestrict fun _ ↦ wSub) := orthonormal_iff_ite.mpr <| by
    rintro ⟨i, hi⟩ ⟨j, hj⟩; cases hi; cases hj
    have hwSub_norm : ‖wSub‖ = 1 := hw; simp [hwSub_norm]
  obtain ⟨b, hb⟩ := hv0_ortho.exists_orthonormalBasis_extension_of_card_eq (Fintype.card_fin _).symm
  exact ⟨b, congrArg Subtype.val (hb ⟨0, hm_pos⟩ rfl)⟩

/-- Pure finite-tuple sorting inequality underlying intermediate Ricci bounds. -/
private theorem sum_nonneg_and_le_of_k_sum_nonneg
    {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) {κ : Fin m → ℝ}
    (hsum : ∀ emb : Fin k → Fin m, Injective emb → 0 ≤ ∑ i : Fin k, κ (emb i)) :
    0 ≤ ∑ i : Fin m, κ i ∧ (k < m → ∀ j : Fin m,
      -((k : ℝ) - 1) / ((m : ℝ) - (k : ℝ)) * ∑ i : Fin m, κ i ≤ κ j) := by
  let σ : Equiv.Perm (Fin m) := Tuple.sort κ
  let μ : Fin m → ℝ := κ ∘ σ
  have hmono : Monotone μ := Tuple.monotone_sort κ
  have hsum_eq : ∑ i : Fin m, μ i = ∑ i : Fin m, κ i := Equiv.sum_comp σ κ
  let emb₀ : Fin k → Fin m := Fin.castLE hkm
  have hemb₀_inj : Injective emb₀ := Fin.castLE_injective hkm
  have hk_sum_nonneg : 0 ≤ ∑ i : Fin k, μ (emb₀ i) := hsum (σ ∘ emb₀) (σ.injective.comp hemb₀_inj)
  let ik : Fin k := ⟨k - 1, by omega⟩
  have hμk_nonneg : 0 ≤ μ (emb₀ ik) := by
    by_contra hneg; push Not at hneg
    linarith [Finset.sum_neg (fun i _ ↦ lt_of_le_of_lt
      (hmono (show emb₀ i ≤ emb₀ ik by change (i : ℕ) ≤ k - 1; omega)) hneg)
      ⟨ik, Finset.mem_univ _⟩]
  have hsplit_sum : ∑ i : Fin m, μ i =
      (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k), μ i) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k ≤ (i : ℕ)), μ i := by
    simpa only [not_lt] using (Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Fin m))) (fun i : Fin m ↦ (i : ℕ) < k) μ).symm
  have hfirst_eq : (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k), μ i) =
      ∑ i : Fin k, μ (emb₀ i) := by
    symm; refine Finset.sum_bij (fun (i : Fin k) _ ↦ emb₀ i) (fun i _ ↦ by simp [emb₀, i.isLt])
      (fun _ _ _ _ h ↦ hemb₀_inj h) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
  have htail_ge_zero : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k ≤ (i : ℕ)), μ i :=
    Finset.sum_nonneg fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hμk_nonneg.trans (hmono (show emb₀ ik ≤ i by change k - 1 ≤ (i : ℕ); omega))
  have htotal_nonneg : 0 ≤ ∑ i : Fin m, κ i := by rw [← hsum_eq, hsplit_sum, hfirst_eq]; linarith
  refine ⟨htotal_nonneg, fun hkm_lt j ↦ ?_⟩
  let i₀ : Fin m := ⟨0, by omega⟩
  have hμ₀_le_κj : μ i₀ ≤ κ j := by
    rw [show κ j = μ (σ.symm j) by simp [μ]]
    exact hmono (show i₀ ≤ σ.symm j by change 0 ≤ (σ.symm j : ℕ); omega)
  suffices hbound : -((k : ℝ) - 1) / ((m : ℝ) - (k : ℝ)) * ∑ i : Fin m, κ i ≤ μ i₀ from
    hbound.trans hμ₀_le_κj
  rcases eq_or_lt_of_le hk with rfl | hk_gt_one
  · rw [show -(((1 : ℕ) : ℝ) - 1) / ((m : ℝ) - ((1 : ℕ) : ℝ)) * ∑ i : Fin m, κ i = 0 by simp]
    rwa [show emb₀ ik = i₀ from Fin.ext (by simp [emb₀, ik, i₀])] at hμk_nonneg
  have hden_pos : (0 : ℝ) < (m : ℝ) - (k : ℝ) := by
    have hklt : (k : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hkm_lt; linarith
  by_cases hμ₀_nonneg : 0 ≤ μ i₀
  · have hnum_nonpos : -((k : ℝ) - 1) ≤ 0 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (by omega); linarith
    exact (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg hnum_nonpos hden_pos.le) htotal_nonneg).trans hμ₀_nonneg
  push Not at hμ₀_nonneg
  set a : ℝ := -μ i₀
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_gt_one
    linarith
  have hμk_ge : a / ((k : ℝ) - 1) ≤ μ (emb₀ ik) := by
    have hsplit_k : (∑ i : Fin k, μ (emb₀ i)) =
        μ i₀ + ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), μ (emb₀ i) := by
      rw [← (show emb₀ ⟨0, by omega⟩ = i₀ from Fin.ext rfl),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ _)]
    have herase_le : (∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), μ (emb₀ i)) ≤
        ((k : ℝ) - 1) * μ (emb₀ ik) :=
      (Finset.sum_le_sum fun i _ ↦ hmono
        (show emb₀ i ≤ emb₀ ik by change (i : ℕ) ≤ k - 1; omega)).trans_eq (by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega), Nat.cast_one])
    have hineq : a ≤ ((k : ℝ) - 1) * μ (emb₀ ik) := by dsimp [a]; linarith
    rwa [div_le_iff₀ hk1_pos, mul_comm]
  have hcard_tail : (Finset.univ.filter (fun i : Fin m ↦ k ≤ (i : ℕ))).card = m - k := by
    have hcomp : (Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k)).card +
        (Finset.univ.filter (fun i : Fin m ↦ k ≤ (i : ℕ))).card = m := by
      simpa [not_lt] using Finset.sum_filter_add_sum_filter_not
        (s := (Finset.univ : Finset (Fin m))) (fun i : Fin m ↦ (i : ℕ) < k) (fun _ ↦ (1 : ℕ))
    have himg : Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k) =
        Finset.image emb₀ Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
    rw [himg, Finset.card_image_of_injective _ hemb₀_inj, Finset.card_univ, Fintype.card_fin]
      at hcomp; omega
  have htail_ge : ((m : ℝ) - (k : ℝ)) * (a / ((k : ℝ) - 1)) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k ≤ (i : ℕ)), μ i :=
    (by rw [Finset.sum_const, nsmul_eq_mul, hcard_tail, Nat.cast_sub hkm] :
      ((m : ℝ) - (k : ℝ)) * (a / ((k : ℝ) - 1)) =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin m ↦ k ≤ (i : ℕ)), (a / ((k : ℝ) - 1))).trans_le
      (Finset.sum_le_sum fun i hi ↦ hμk_ge.trans (hmono (by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        change k - 1 ≤ (i : ℕ); omega)))
  have hsum_ge : ((m : ℝ) - (k : ℝ)) * (a / ((k : ℝ) - 1)) ≤ ∑ i : Fin m, κ i := by
    rw [← hsum_eq, hsplit_sum, hfirst_eq]; linarith
  have ha_le : a ≤ ((k : ℝ) - 1) / ((m : ℝ) - (k : ℝ)) * ∑ i : Fin m, κ i := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    have hmul := mul_le_mul_of_nonneg_left hsum_ge hk1_pos.le
    have hlhs : ((k : ℝ) - 1) * (((m : ℝ) - (k : ℝ)) * (a / ((k : ℝ) - 1))) =
        a * ((m : ℝ) - (k : ℝ)) := by field_simp [hk1_pos.ne']
    linarith
  linarith [neg_le_neg ha_le, show -a = μ i₀ from neg_neg (μ i₀),
    show -((k : ℝ) - 1) / ((m : ℝ) - (k : ℝ)) * ∑ i : Fin m, κ i =
      -(((k : ℝ) - 1) / ((m : ℝ) - (k : ℝ)) * ∑ i : Fin m, κ i) by ring]

private theorem finrank_orthogonal_singleton_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {x : M} {v : TangentSpace I x} (hv : v ≠ 0) :
    Module.finrank ℝ (ℝ ∙ v)ᗮ = Module.finrank ℝ E - 1 :=
  Nat.eq_sub_of_add_eq' (by
    rw [← TauCeti.finrank_tangentSpace (I := I) x,
      ← Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v), finrank_span_singleton hv])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- **Nonnegativity of Ricci curvature from `Ric_k ≥ 0`.** If `1 ≤ k ≤ finrank ℝ E - 1` and `cov`
has nonnegative `k`-intermediate Ricci curvature at `x`, then `0 ≤ cov.ricciTensor x v v` for
every tangent vector `v : TangentSpace I x` (no torsion-free hypothesis is needed). -/
theorem ricciTensor_nonneg_of_hasNonnegIntermediateRicciAt
    {hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov}
    {x : M} {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Module.finrank ℝ E - 1)
    (h : cov.HasNonnegIntermediateRicciAt hcov x k) (v : TangentSpace I x) :
    0 ≤ cov.ricciTensor x v v := by
  rcases eq_or_ne v 0 with rfl | hv; · simp
  let u : TangentSpace I x := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hv
  have hv_eq : v = ‖v‖ • u := by
    dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
  rw [show cov.ricciTensor x v v = ‖v‖ ^ 2 * cov.ricciTensor x u u by
    conv_lhs => rw [hv_eq]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring]
  refine mul_nonneg (by positivity) ?_
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
  have hfinW := finrank_orthogonal_singleton_eq hu_ne
  let b := stdOrthonormalBasis ℝ (ℝ ∙ u)ᗮ
  rw [← cov.sum_inner_orthogonal_eq_ricciTensor x u b,
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← cov.sectionalCurvature_eq_of_orthonormal hcov x (b i : TangentSpace I x) u
        (orthonormal_pair (b.orthonormal.1 i) hu_norm
          (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b i).2)),
        hcov.sectionalCurvature_comm x (b i : TangentSpace I x) u]]
  exact (sum_nonneg_and_le_of_k_sum_nonneg hk (hfinW ▸ hkn) (κ := fun i ↦
    cov.sectionalCurvature hcov x u (b i : TangentSpace I x)) fun emb hemb ↦
      h u (fun i ↦ (b (emb i) : TangentSpace I x)) hu_norm (orthonormal_coe_comp b hemb)
        fun i ↦ by
          rw [real_inner_comm]
          exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b (emb i)).2).1

/-- **Sectional curvature lower bound under `Ric_k ≥ 0` (`1 ≤ k ≤ n - 2`).** If `1 ≤ k`,
`k + 2 ≤ finrank ℝ E`, `cov.torsion = 0`, and `cov` has nonnegative `k`-intermediate Ricci
curvature at `x`, then for every orthonormal pair `v w : TangentSpace I x`,
`-(((k : ℝ) - 1) / ((finrank ℝ E : ℝ) - 1 - (k : ℝ))) * Ric(v, v) ≤ K(v, w)`. -/
theorem sectionalCurvature_ge_neg_mul_ricciTensor_of_hasNonnegIntermediateRicciAt
    {hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov}
    {x : M} {k : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ Module.finrank ℝ E)
    (ht : cov.torsion = 0) (h : cov.HasNonnegIntermediateRicciAt hcov x k)
    {v w : TangentSpace I x} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : ⟪v, w⟫_ℝ = 0) :
    -((k : ℝ) - 1) / ((Module.finrank ℝ E : ℝ) - 1 - (k : ℝ)) * cov.ricciTensor x v v ≤
      cov.sectionalCurvature hcov x v w := by
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
  have hfinW := finrank_orthogonal_singleton_eq hv_ne
  have hm_pos : 0 < Module.finrank ℝ (ℝ ∙ v)ᗮ := by omega
  obtain ⟨b, hb0⟩ := exists_orthonormalBasis_orthogonal_zero_eq hw hvw hm_pos
  rw [← cov.sum_inner_orthogonal_eq_ricciTensor x v b,
    show (∑ j, ⟪cov.curvatureTensor x (b j : TangentSpace I x) v v,
        (b j : TangentSpace I x)⟫_ℝ) =
      ∑ j, cov.sectionalCurvature hcov x v (b j : TangentSpace I x) from
    Finset.sum_congr rfl fun j _ ↦ by
      have hvj : ⟪v, (b j : TangentSpace I x)⟫_ℝ = 0 := by
        rw [real_inner_comm]; exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b j).2
      rw [cov.sectionalCurvature_eq_of_orthonormal hcov x v (b j : TangentSpace I x)
        (orthonormal_pair hv (b.orthonormal.1 j) hvj),
        hcov.inner_curvatureTensor_swap_pairs ht x (b j : TangentSpace I x) v v
          (b j : TangentSpace I x)], ← hb0]
  have hineq := (sum_nonneg_and_le_of_k_sum_nonneg hk (by omega)
    (κ := fun j ↦ cov.sectionalCurvature hcov x v (b j : TangentSpace I x))
    (fun emb hemb ↦ h v (fun i ↦ (b (emb i) : TangentSpace I x)) hv (orthonormal_coe_comp b hemb)
      fun i ↦ by
        rw [real_inner_comm]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b (emb i)).2)).2
    (by omega) ⟨0, hm_pos⟩
  rwa [show ((Module.finrank ℝ (ℝ ∙ v)ᗮ : ℝ) - (k : ℝ)) =
      (Module.finrank ℝ E : ℝ) - 1 - (k : ℝ) by
    rw [hfinW, Nat.cast_sub (by omega : 1 ≤ Module.finrank ℝ E), Nat.cast_one]] at hineq

/-- **Non-unit scaling form of the sectional lower bound under `Ric_k ≥ 0` (`1 ≤ k ≤ n - 2`).** For
arbitrary orthogonal vectors `v w : TangentSpace I x` (`⟪v, w⟫_ℝ = 0`),
`-(((k : ℝ) - 1) / ((finrank ℝ E : ℝ) - 1 - (k : ℝ))) * Ric(v, v) * ‖w‖ ^ 2 ≤ ⟪R(v, w)w, v⟫_ℝ`. -/
theorem inner_curvatureTensor_ge_neg_mul_ricciTensor
    {hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov}
    {x : M} {k : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ Module.finrank ℝ E)
    (ht : cov.torsion = 0) (h : cov.HasNonnegIntermediateRicciAt hcov x k)
    {v w : TangentSpace I x} (hvw : ⟪v, w⟫_ℝ = 0) :
    -((k : ℝ) - 1) / ((Module.finrank ℝ E : ℝ) - 1 - (k : ℝ)) *
        cov.ricciTensor x v v * ‖w‖ ^ 2 ≤
      ⟪cov.curvatureTensor x v w w, v⟫_ℝ := by
  rcases eq_or_ne v 0 with rfl | hv; · simp
  rcases eq_or_ne w 0 with rfl | hw; · simp
  let u : TangentSpace I x := ‖v‖⁻¹ • v
  let z : TangentSpace I x := ‖w‖⁻¹ • w
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hv
  have hz_norm : ‖z‖ = 1 := norm_smul_inv_norm hw
  have huz : ⟪u, z⟫_ℝ = 0 := by simp [u, z, real_inner_smul_left, real_inner_smul_right, hvw]
  have hsec := cov.sectionalCurvature_ge_neg_mul_ricciTensor_of_hasNonnegIntermediateRicciAt
    hk hkn ht h hu_norm hz_norm huz
  rw [cov.sectionalCurvature_eq_of_orthonormal hcov x u z
    (orthonormal_pair hu_norm hz_norm huz)] at hsec
  have hv_eq : v = ‖v‖ • u := by
    dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
  have hw_eq : w = ‖w‖ • z := by
    dsimp only [z]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul]
  have hric : cov.ricciTensor x v v = ‖v‖ ^ 2 * cov.ricciTensor x u u := by
    conv_lhs => rw [hv_eq]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  have hcurv : ⟪cov.curvatureTensor x v w w, v⟫_ℝ =
      (‖v‖ ^ 2 * ‖w‖ ^ 2) * ⟪cov.curvatureTensor x u z z, u⟫_ℝ := by
    conv_lhs => rw [hv_eq, hw_eq]
    simp only [map_smul, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hric, hcurv]
  linarith [mul_le_mul_of_nonneg_left hsec (by positivity : 0 ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2)]

/-! ### 4. Vanishing of the Jacobi operator along Ricci-null directions -/

/-- **Null-vector characterization for a nonnegative Ricci tensor.** When `cov` is
metric-compatible and torsion-free and `Ric_x ≥ 0` on the diagonal, `v` lies in `ker Ric_x`
(`∀ w, Ric_x(v, w) = 0`) if and only if `Ric_x(v, v) = 0`. -/
theorem ricciTensor_eq_zero_iff_self_eq_zero_of_nonneg
    {hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov}
    (ht : cov.torsion = 0) {x : M}
    (hnonneg : ∀ u : TangentSpace I x, 0 ≤ cov.ricciTensor x u u) (v : TangentSpace I x) :
    (∀ w : TangentSpace I x, cov.ricciTensor x v w = 0) ↔ cov.ricciTensor x v v = 0 := by
  refine ⟨fun h ↦ h v, fun hvv w ↦ ?_⟩
  by_contra hne
  let t : ℝ := -cov.ricciTensor x v w / (cov.ricciTensor x w w + 1)
  have hquad := hnonneg (v + t • w)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hvv,
    IsMetricCompatible.ricciTensor_comm (cov := cov) hcov ht x w v] at hquad
  have hden_pos : 0 < cov.ricciTensor x w w + 1 := by linarith [hnonneg w]
  have hcalc : 0 + t * cov.ricciTensor x v w +
      (t * cov.ricciTensor x v w + t * (t * cov.ricciTensor x w w)) < 0 := by
    have hnum_pos : 0 < (cov.ricciTensor x v w) ^ 2 := sq_pos_of_ne_zero hne
    have hww_nonneg : 0 ≤ cov.ricciTensor x w w := hnonneg w
    dsimp only [t]
    rw [show 0 + -cov.ricciTensor x v w / (cov.ricciTensor x w w + 1) * cov.ricciTensor x v w +
        (-cov.ricciTensor x v w / (cov.ricciTensor x w w + 1) * cov.ricciTensor x v w +
          -cov.ricciTensor x v w / (cov.ricciTensor x w w + 1) *
            (-cov.ricciTensor x v w / (cov.ricciTensor x w w + 1) * cov.ricciTensor x w w)) =
        -((cov.ricciTensor x v w) ^ 2 * (cov.ricciTensor x w w + 2)) /
          (cov.ricciTensor x w w + 1) ^ 2 by field_simp [hden_pos.ne']; ring]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by nlinarith)) (sq_pos_of_pos hden_pos)
  linarith

/-- **Vanishing of the Jacobi quadratic form, polarized curvature pairing, and tidal endomorphism on
`ker Ric` under `Ric_k ≥ 0` (`1 ≤ k ≤ n - 2`).** If `1 ≤ k`, `k + 2 ≤ finrank ℝ E`,
`cov.torsion = 0`, `cov.HasNonnegIntermediateRicciAt hcov x k`, and `cov.ricciTensor x v v = 0`,
then `∀ w, ⟪R(v, w)w, v⟫_ℝ = 0`, `∀ w₁ w₂, ⟪R(v, w₁)w₂, v⟫_ℝ = 0`, and `∀ w, R(w, v)v = 0`. -/
theorem inner_curvatureTensor_eq_zero_of_ricciTensor_eq_zero
    {hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov}
    {x : M} {k : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ Module.finrank ℝ E)
    (ht : cov.torsion = 0) (h : cov.HasNonnegIntermediateRicciAt hcov x k)
    {v : TangentSpace I x} (hric : cov.ricciTensor x v v = 0) :
    (∀ w : TangentSpace I x, ⟪cov.curvatureTensor x v w w, v⟫_ℝ = 0) ∧
      (∀ w₁ w₂ : TangentSpace I x, ⟪cov.curvatureTensor x v w₁ w₂, v⟫_ℝ = 0) ∧
      (∀ w : TangentSpace I x, cov.curvatureTensor x w v v = 0) := by
  have hquad (w : TangentSpace I x) : ⟪cov.curvatureTensor x v w w, v⟫_ℝ = 0 := by
    rcases eq_or_ne v 0 with rfl | hv_ne; · simp
    have hv_sq : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne)
    let wOrth : TangentSpace I x := w - (⟪v, w⟫_ℝ / ‖v‖ ^ 2) • v
    have hwOrth_perp : ⟪v, wOrth⟫_ℝ = 0 := by
      dsimp only [wOrth]; rw [inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hv_sq, sub_self]
    have hvv : ⟪cov.curvatureTensor x v wOrth v, v⟫_ℝ = 0 := CharZero.eq_neg_self_iff.mp
      (by simpa only [real_inner_comm] using hcov.inner_curvatureTensor_eq_neg x v wOrth v v)
    have hsame : ⟪cov.curvatureTensor x v w w, v⟫_ℝ =
        ⟪cov.curvatureTensor x v wOrth wOrth, v⟫_ℝ := by
      conv_lhs => rw [show w = wOrth + (⟪v, w⟫_ℝ / ‖v‖ ^ 2) • v by simp [wOrth]]
      simp only [map_add, map_smul, cov.curvatureTensor_self, smul_zero, add_zero,
        inner_add_left, real_inner_smul_left, hvv, mul_zero]
    rw [hsame]
    rcases eq_or_ne wOrth 0 with hw0 | hw_ne; · simp [hw0]
    have hfinW_eq := finrank_orthogonal_singleton_eq hv_ne
    have hfinW : 0 < Module.finrank ℝ (ℝ ∙ v)ᗮ := by omega
    set z : TangentSpace I x := ‖wOrth‖⁻¹ • wOrth with hz_def
    have hvz : ⟪v, z⟫_ℝ = 0 := by simp [hz_def, real_inner_smul_right, hwOrth_perp]
    obtain ⟨b, hb0⟩ := exists_orthonormalBasis_orthogonal_zero_eq
      (norm_smul_inv_norm hw_ne) hvz hfinW
    have hswap_inner (u : TangentSpace I x) :
        ⟪cov.curvatureTensor x u v v, u⟫_ℝ = ⟪cov.curvatureTensor x v u u, v⟫_ℝ := by
      rw [cov.curvatureTensor_antisymm x u v, LinearMap.neg_apply, inner_neg_left,
        hcov.inner_curvatureTensor_eq_neg x v u v u,
        real_inner_comm v (cov.curvatureTensor x v u u)]; ring
    have hsum_zero : ∑ i : Fin (Module.finrank ℝ (ℝ ∙ v)ᗮ),
        ⟪cov.curvatureTensor x v (b i : TangentSpace I x) (b i : TangentSpace I x), v⟫_ℝ = 0 := by
      have h1 := cov.sum_inner_orthogonal_eq_ricciTensor x v b
      rw [hric] at h1; simpa only [hswap_inner] using h1
    have hterm_nonneg (i : Fin (Module.finrank ℝ (ℝ ∙ v)ᗮ)) :
        0 ≤ ⟪cov.curvatureTensor x v (b i : TangentSpace I x) (b i : TangentSpace I x), v⟫_ℝ := by
      have hvbi : ⟪v, (b i : TangentSpace I x)⟫_ℝ = 0 := by
        rw [real_inner_comm]; exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b i).2
      simpa [hric] using cov.inner_curvatureTensor_ge_neg_mul_ricciTensor hk hkn ht h hvbi
    have hz_zero : ⟪cov.curvatureTensor x v z z, v⟫_ℝ = 0 := by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hterm_nonneg i)).mp hsum_zero
        ⟨0, hfinW⟩ (Finset.mem_univ _)
      rwa [hb0] at h0
    conv_lhs => rw [show wOrth = ‖wOrth‖ • z by
      rw [hz_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw_ne), one_smul]]
    simp [map_smul, LinearMap.smul_apply, real_inner_smul_left, hz_zero]
  have hpolar (w₁ w₂ : TangentSpace I x) : ⟪cov.curvatureTensor x v w₁ w₂, v⟫_ℝ = 0 := by
    have hsymm_pair : ⟪cov.curvatureTensor x v w₂ w₁, v⟫_ℝ =
        ⟪cov.curvatureTensor x v w₁ w₂, v⟫_ℝ := by
      rw [hcov.inner_curvatureTensor_swap_pairs ht x v w₂ w₁ v,
        cov.curvatureTensor_antisymm x w₁ v, LinearMap.neg_apply, inner_neg_left,
        hcov.inner_curvatureTensor_eq_neg x v w₁ v w₂,
        real_inner_comm v (cov.curvatureTensor x v w₁ w₂)]; ring
    have hexp := hquad (w₁ + w₂)
    simp only [map_add, LinearMap.add_apply, inner_add_left, hquad w₁, hquad w₂, zero_add,
      add_zero] at hexp
    linarith
  refine ⟨hquad, hpolar, fun w ↦ ext_inner_right ℝ fun z ↦ ?_⟩
  rw [hcov.inner_curvatureTensor_swap_pairs ht x w v v z, hpolar z w, inner_zero_left]

/-- Polarized curvature pairing vanishes along a Ricci-null vector under `Ric_k ≥ 0`
(`1 ≤ k ≤ n - 2`). -/
theorem inner_curvatureTensor_polar_eq_zero_of_ricciTensor_eq_zero
    {hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov}
    {x : M} {k : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ Module.finrank ℝ E)
    (ht : cov.torsion = 0) (h : cov.HasNonnegIntermediateRicciAt hcov x k)
    {v : TangentSpace I x} (hric : cov.ricciTensor x v v = 0) (w₁ w₂ : TangentSpace I x) :
    ⟪cov.curvatureTensor x v w₁ w₂, v⟫_ℝ = 0 :=
  (cov.inner_curvatureTensor_eq_zero_of_ricciTensor_eq_zero hk hkn ht h hric).2.1 w₁ w₂

/-- The tidal Jacobi endomorphism `w ↦ R(w, v)v` vanishes identically when `Ric(v, v) = 0` under
`Ric_k ≥ 0` (`1 ≤ k ≤ n - 2`). -/
theorem curvatureTensor_self_eq_zero_of_ricciTensor_eq_zero
    {hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov}
    {x : M} {k : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ Module.finrank ℝ E)
    (ht : cov.torsion = 0) (h : cov.HasNonnegIntermediateRicciAt hcov x k)
    {v : TangentSpace I x} (hric : cov.ricciTensor x v v = 0) (w : TangentSpace I x) :
    cov.curvatureTensor x w v v = 0 :=
  (cov.inner_curvatureTensor_eq_zero_of_ricciTensor_eq_zero hk hkn ht h hric).2.2 w

end AlgebraicBounds

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Non-vacuity witness on the round unit `n`-sphere.** The Levi-Civita connection of
`sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` satisfies `HasNonnegIntermediateRicci` for every
`k : ℕ`. -/
theorem hasNonnegIntermediateRicci_sphere (n k : ℕ) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    (leviCivitaConnection (𝓡 n)
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).HasNonnegIntermediateRicci
      (isMetricCompatible_leviCivitaConnection (𝓡 n)) k := by
  intro _ x
  rw [hasNonnegIntermediateRicciAt_iff_orthonormal_succ]
  refine fun f hf ↦ Finset.sum_nonneg fun i _ ↦ ?_
  linarith [(TauCeti.hasConstantSectionalCurvature_sphere
    (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n).hasSectionalCurvatureAt x).sectionalCurvature_eq
    (f 0) (f i.succ)
    (orthonormal_pair (hf.1 0) (hf.1 i.succ) (hf.2 (Fin.succ_ne_zero i).symm)).linearIndependent]

/-- **Non-vacuity witness on flat Euclidean space.** Flat `EuclideanSpace ℝ (Fin n)` satisfies
`HasNonnegIntermediateRicci` for every `k : ℕ`. -/
theorem hasNonnegIntermediateRicci_euclideanSpace (n k : ℕ) :
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).HasNonnegIntermediateRicci
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) k := by
  intro x v e _ _ _
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [sectionalCurvature_apply, TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space]
  simp

/-- **Negative witness on the `3`-dimensional Heisenberg group `Nil³`.** With its standard
left-invariant metric, `TauCeti.Nil` satisfies `Ric(e₁, e₁) = -1 / 2 < 0`, so it fails
`HasNonnegIntermediateRicci` for every `1 ≤ k ≤ 2`. -/
theorem not_hasNonnegIntermediateRicci_nil {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) :
    let _ : IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ TauCeti.Nil := IsManifold.of_le (n := ω) (by simp)
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ × ℝ × ℝ) 2 (ℝ × ℝ × ℝ)
        (fun p : TauCeti.Nil ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :=
      IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    ¬ (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil).HasNonnegIntermediateRicci
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ)) k := by
  intro _ _ hric
  let v := mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := TauCeti.Nil) ((1 : ℝ), (0, 0)) 1
  have hdim : k ≤ Module.finrank ℝ (ℝ × ℝ × ℝ) - 1 := by
    simp only [Module.finrank_prod, Module.finrank_self]; omega
  have hnn := (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ)
    TauCeti.Nil).ricciTensor_nonneg_of_hasNonnegIntermediateRicciAt hk1 hdim
    (hric.hasNonnegIntermediateRicciAt 1) v
  have hval : (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil).ricciTensor 1 v v = -1 / 2 := by
    simp only [v, TauCeti.Nil.ricciTensor_eq,
      TauCeti.Nil.tangentSpaceCastModel_mulInvariantVectorField]
    norm_num
  linarith

/-- **Algebraic sharpness witness at the endpoint `k = n - 1` (`n = 4`).** On
`EuclideanSpace ℝ (Fin 3)` (representing `vᗮ` in dimension `n = 4`), the diagonal symmetric
endomorphism with eigenvalues `(-1, 1 / 2, 1 / 2)` has trace `0` (corresponding to `Ric_3 ≥ 0`
with `Ric(v, v) = 0`), yet attains `-1 < 0` on a unit vector, showing `k ≤ n - 2` is sharp. -/
theorem exists_symmetric_trace_zero_min_eigenvalue_neg_one :
    ∃ T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3),
      T.IsSymmetric ∧ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) T = 0 ∧
      (∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧ ⟪T u, u⟫_ℝ = -1) ∧
      (∀ w : EuclideanSpace ℝ (Fin 3), -‖w‖ ^ 2 ≤ ⟪T w, w⟫_ℝ) := by
  let d : Fin 3 → ℝ := ![-1, 1 / 2, 1 / 2]
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let T := Matrix.toEuclideanLin (Matrix.diagonal d)
  have hT (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : T x i = d i * x i := by
    change (Matrix.mulVec (Matrix.diagonal d) x.ofLp) i = d i * x i; rw [Matrix.mulVec_diagonal]
  have hsymm : T.IsSymmetric := fun x y ↦ by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [RCLike.inner_apply, conj_trivial, hT]; ring
  have htrace : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) T = 0 := by
    rw [LinearMap.trace_eq_sum_inner T b]
    have hb (i j : Fin 3) : (b i).ofLp j = if i = j then 1 else 0 := by
      simp [b, EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]
    have hterm (i : Fin 3) : ⟪b i, T (b i)⟫_ℝ = d i := by
      rw [PiLp.inner_apply, show (∑ j : Fin 3, ⟪(b i).ofLp j, (T (b i)).ofLp j⟫_ℝ) =
          ∑ j : Fin 3, if i = j then d i else 0 from Finset.sum_congr rfl fun j _ ↦ by
        simp only [RCLike.inner_apply, conj_trivial, hT, hb]
        split_ifs with hij <;> [subst hij; skip] <;> ring, Finset.sum_ite_eq Finset.univ i]; simp
    simp_rw [hterm, Fin.sum_univ_three, d]; norm_num
  have hu_val : ⟪T (b 0), b 0⟫_ℝ = -1 := by
    have hu (i : Fin 3) : (b 0) i = if i = 0 then 1 else 0 := by
      simp [b, EuclideanSpace.basisFun_apply, PiLp.single_apply]
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, hT, hu, d]; norm_num
  have hmin (w : EuclideanSpace ℝ (Fin 3)) : -‖w‖ ^ 2 ≤ ⟪T w, w⟫_ℝ := by
    have hnorm_sq : ‖w‖ ^ 2 = ∑ i : Fin 3, (w i) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [hnorm_sq, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, hT, d, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  exact ⟨T, hsymm, htrace, ⟨b 0, b.orthonormal.1 0, hu_val⟩, hmin⟩

end Witnesses
end CovariantDerivative
end
