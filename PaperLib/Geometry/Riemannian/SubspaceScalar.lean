/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Chen's Algebraic Inequality, Subspace Scalar Curvature, and First Chen Invariant

Pointwise intrinsic curvature invariants introduced by Bang-Yen Chen on linear subspaces of
Riemannian tangent spaces, together with Chen's sharp sum-of-squares algebraic inequality and its
equality characterization.

Given a smooth metric-compatible connection `cov` on a Riemannian manifold `(M, g)` and `x : M`,
any `2`-dimensional subspace `P ≤ TangentSpace I x` carries a basis-independent sectional curvature
`PaperLib.CovariantDerivative.planeSectionalCurvature`. Over any subspace
`V ≤ TangentSpace I x`, minimizing `planeSectionalCurvature` over `2`-planes `P ≤ V` defines
`PaperLib.CovariantDerivative.minPlaneSectionalCurvature`, attained on a `2`-plane when
`2 ≤ Module.finrank ℝ V` by compactness of the Stiefel `2`-frame locus in `V × V`. Contracting the
curvature tensor over an orthonormal basis of `V` defines
`PaperLib.CovariantDerivative.chenScalarCurvature` (`τ(V)` in Chen's normalization,
`2 * τ(⊤) = Scal`), and subtracting `minPlaneSectionalCurvature` defines
`PaperLib.CovariantDerivative.subspaceChenFirstInvariant` and
`PaperLib.CovariantDerivative.chenFirstInvariant` (`δ_M`).

## Main definitions

* `PaperLib.CovariantDerivative.planeSectionalCurvature`:
  `2`-plane sectional curvature on tangent subspaces `P ≤ TangentSpace I x`.
* `PaperLib.CovariantDerivative.subspacePlaneCurvatureSet`,
  `PaperLib.CovariantDerivative.minPlaneSectionalCurvature`:
  set of `2`-plane sectional curvatures inside `V` and its infimum `inf_{P ⊂ V} K(P)`.
* `PaperLib.CovariantDerivative.chenScalarCurvature`:
  Chen's normalized subspace scalar curvature `τ(V)`.
* `PaperLib.CovariantDerivative.subspaceChenFirstInvariant`,
  `PaperLib.CovariantDerivative.chenFirstInvariant`:
  subspace first Chen invariant `δ_M(V)` and ambient first Chen invariant `δ_M`.

## Main results

* `PaperLib.ChenInvariant.chen_algebraic_sum_sq_identity`,
  `PaperLib.ChenInvariant.chen_algebraic_le`,
  `PaperLib.ChenInvariant.chen_algebraic_eq_iff`,
  `PaperLib.ChenInvariant.chen_algebraic_fin_le`,
  `PaperLib.ChenInvariant.chen_algebraic_fin_eq_iff`,
  `PaperLib.ChenInvariant.exists_chen_algebraic_fin_three_strict_lt`:
  Chen's sum-of-squares identity, inequality `β ≤ 2 * α i₁ * α i₂`, equality criterion, `Fin n`
  specializations, and strict-inequality witness at `n = 3`.
* `PaperLib.CovariantDerivative.sectionalCurvature_eq_of_span_eq`,
  `PaperLib.CovariantDerivative.planeSectionalCurvature_span_pair`,
  `PaperLib.CovariantDerivative.planeSectionalCurvature_eq_of_mem`,
  `PaperLib.CovariantDerivative.planeSectionalCurvature_eq_inner_of_orthonormal`:
  `2`-plane basis invariance and subspace sectional curvature on `2`-planes.
* `PaperLib.CovariantDerivative.subspacePlaneCurvatureSet_nonempty`,
  `PaperLib.CovariantDerivative.bddBelow_subspacePlaneCurvatureSet`,
  `PaperLib.CovariantDerivative.bddAbove_subspacePlaneCurvatureSet`,
  `PaperLib.CovariantDerivative.exists_plane_eq_minPlaneSectionalCurvature`,
  `PaperLib.CovariantDerivative.minPlaneSectionalCurvature_le`,
  `PaperLib.CovariantDerivative.minPlaneSectionalCurvature_le_sectionalCurvature`,
  `PaperLib.CovariantDerivative.le_minPlaneSectionalCurvature_iff`,
  `PaperLib.CovariantDerivative.le_minPlaneSectionalCurvature_iff_forall_pair`,
  `PaperLib.CovariantDerivative.minPlaneSectionalCurvature_anti`:
  Stiefel compactness, attainment of the minimum `2`-plane sectional curvature, and order API.
* `PaperLib.CovariantDerivative.two_mul_chenScalarCurvature_top`,
  `PaperLib.CovariantDerivative.chenScalarCurvature_eq_half_sum_inner`,
  `PaperLib.CovariantDerivative.two_mul_chenScalarCurvature_eq_sum_ne`,
  `PaperLib.CovariantDerivative.chenScalarCurvature_eq_sum_lt`,
  `PaperLib.CovariantDerivative.chenScalarCurvature_bot`,
  `PaperLib.CovariantDerivative.chenScalarCurvature_of_finrank_le_one`,
  `PaperLib.CovariantDerivative.chenScalarCurvature_sup_of_orthogonal`:
  Chen subspace scalar curvature `τ(V)` basis independence, pair sums, and orthogonal splitting.
* `PaperLib.CovariantDerivative.chenFirstInvariant_eq_subspace_top`,
  `PaperLib.CovariantDerivative.chenScalarCurvature_of_hasSectionalCurvatureAt`,
  `PaperLib.CovariantDerivative.minPlaneSectionalCurvature_of_hasSectionalCurvatureAt`,
  `PaperLib.CovariantDerivative.subspaceChenFirstInvariant_of_hasSectionalCurvatureAt`,
  `PaperLib.CovariantDerivative.chenFirstInvariant_euclideanSpace_three`,
  `PaperLib.CovariantDerivative.chenFirstInvariant_sphere_three`:
  first Chen invariant `δ_M(V)` and `δ_M`, constant-curvature formulas, and `ℝ³` / `S³` benchmarks.

## References

* B.-Y. Chen, *Some pinching and classification theorems for minimal submanifolds*, Arch. Math.
  **60** (1993), 568–578, DOI: `10.1007/bf01236084`.
* T. Sasahara, *On Chen invariant of CR-submanifolds in a complex hyperbolic space*, Tsukuba J.
  Math. **26** (2002), 119–132, DOI: `10.21099/tkbjm/1496164385`.
* B.-Y. Chen, *Pseudo-Riemannian Geometry, δ-Invariants and Applications*, World Scientific,
  Singapore, 2011, DOI: `10.1142/8003`.
* K. Yano and M. Kon, *Structures on Manifolds*, World Scientific, Singapore, 1985,
  DOI: `10.1142/0067`.
-/

public noncomputable section

open Bundle CovariantDerivative Function Manifold Metric Module Set
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace Topology

/-! ### 1. Chen's algebraic sum-of-squares identity and inequality -/

namespace PaperLib.ChenInvariant

/-- **Chen's algebraic sum-of-squares identity.** Under
`(∑ i, α i) ^ 2 = (|ι| - 1) * (∑ i, α i ^ 2 + β)` for `α : ι → ℝ` and `i₁ ≠ i₂`, the quantity
`(|ι| - 1) * (2 * α i₁ * α i₂ - β)` decomposes as a nonnegative sum of squares over
`j, k ∉ {i₁, i₂}`. -/
theorem chen_algebraic_sum_sq_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → ℝ} {β : ℝ} {i₁ i₂ : ι} (h12 : i₁ ≠ i₂)
    (h : (∑ i, α i) ^ 2 = ((Fintype.card ι : ℝ) - 1) * (∑ i, α i ^ 2 + β)) :
    ((Fintype.card ι : ℝ) - 1) * (2 * α i₁ * α i₂ - β) =
      (∑ j ∈ (Finset.univ.erase i₁).erase i₂, (α i₁ + α i₂ - α j) ^ 2) +
        (1 / 2 : ℝ) * ∑ j ∈ (Finset.univ.erase i₁).erase i₂,
          ∑ k ∈ ((Finset.univ.erase i₁).erase i₂).erase j, (α j - α k) ^ 2 := by
  let S : Finset ι := (Finset.univ.erase i₁).erase i₂
  have hi₂ : i₂ ∈ (Finset.univ : Finset ι).erase i₁ :=
    Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i₂⟩
  have hcard_ge : 2 ≤ Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨i₁, i₂, h12⟩
  have hS_card : (S.card : ℝ) = (Fintype.card ι : ℝ) - 2 := by
    have hc1 : ((Finset.univ : Finset ι).erase i₁).card = Fintype.card ι - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ]
    have hc2 : S.card = ((Finset.univ : Finset ι).erase i₁).card - 1 := Finset.card_erase_of_mem hi₂
    have hcast : (S.card : ℝ) + 2 = (Fintype.card ι : ℝ) := by
      exact_mod_cast (by omega : S.card + 2 = Fintype.card ι)
    linarith
  have hsplit (f : ι → ℝ) : (∑ i, f i) = f i₁ + f i₂ + ∑ j ∈ S, f j := by
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ i₁), ← Finset.add_sum_erase _ f hi₂, add_assoc]
  have hrhs1 : (∑ j ∈ S, (α i₁ + α i₂ - α j) ^ 2) =
      (S.card : ℝ) * (α i₁ + α i₂) ^ 2 - 2 * (α i₁ + α i₂) * (∑ j ∈ S, α j) + ∑ j ∈ S, α j ^ 2 := by
    rw [show (∑ j ∈ S, (α i₁ + α i₂ - α j) ^ 2) =
        ∑ j ∈ S, (((α i₁ + α i₂) ^ 2 - 2 * (α i₁ + α i₂) * α j) + α j ^ 2) from
      Finset.sum_congr rfl fun _ _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]
  have hrhs2 : (∑ j ∈ S, ∑ k ∈ S.erase j, (α j - α k) ^ 2) =
      2 * (S.card : ℝ) * (∑ j ∈ S, α j ^ 2) - 2 * (∑ j ∈ S, α j) ^ 2 := by
    have herase : (∑ j ∈ S, ∑ k ∈ S.erase j, (α j - α k) ^ 2) =
        ∑ j ∈ S, ∑ k ∈ S, (α j - α k) ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hadd := Finset.add_sum_erase S (fun k ↦ (α j - α k) ^ 2) hj
        linarith [show (α j - α j) ^ 2 = 0 by ring]
    have hinner (j : ι) : (∑ k ∈ S, (α j - α k) ^ 2) =
        (S.card : ℝ) * α j ^ 2 - 2 * α j * (∑ k ∈ S, α k) + ∑ k ∈ S, α k ^ 2 := by
      rw [show (∑ k ∈ S, (α j - α k) ^ 2) = ∑ k ∈ S, ((α j ^ 2 - 2 * α j * α k) + α k ^ 2) from
        Finset.sum_congr rfl fun _ _ ↦ by ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
    have hmid : (∑ x ∈ S, 2 * α x * ∑ k ∈ S, α k) = 2 * (∑ j ∈ S, α j) ^ 2 := by
      rw [show (∑ x ∈ S, 2 * α x * ∑ k ∈ S, α k) = ∑ x ∈ S, (2 * ∑ k ∈ S, α k) * α x from
        Finset.sum_congr rfl fun _ _ ↦ by ring, ← Finset.mul_sum]
      ring
    rw [herase, Finset.sum_congr rfl fun j _ ↦ hinner j, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hmid]
    ring
  change ((Fintype.card ι : ℝ) - 1) * (2 * α i₁ * α i₂ - β) =
    (∑ j ∈ S, (α i₁ + α i₂ - α j) ^ 2) + (1 / 2 : ℝ) * ∑ j ∈ S, ∑ k ∈ S.erase j, (α j - α k) ^ 2
  rw [hrhs1, hrhs2, hS_card]
  rw [hsplit α, hsplit (fun i ↦ α i ^ 2)] at h
  linear_combination h

/-- **Chen's algebraic inequality.** For `α : ι → ℝ`, `i₁ ≠ i₂`, and `β : ℝ` satisfying
`(∑ i, α i) ^ 2 = (|ι| - 1) * (∑ i, α i ^ 2 + β)`, one has `β ≤ 2 * α i₁ * α i₂`. -/
theorem chen_algebraic_le {ι : Type*} [Fintype ι] {α : ι → ℝ} {β : ℝ} {i₁ i₂ : ι} (h12 : i₁ ≠ i₂)
    (h : (∑ i, α i) ^ 2 = ((Fintype.card ι : ℝ) - 1) * (∑ i, α i ^ 2 + β)) :
    β ≤ 2 * α i₁ * α i₂ := by
  classical
  have hcard : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.one_lt_card_iff.mpr ⟨i₁, i₂, h12⟩
  have hnonneg : 0 ≤ ((Fintype.card ι : ℝ) - 1) * (2 * α i₁ * α i₂ - β) := by
    rw [chen_algebraic_sum_sq_identity h12 h]
    exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  linarith [nonneg_of_mul_nonneg_right hnonneg (by linarith : 0 < (Fintype.card ι : ℝ) - 1)]

/-- **Equality characterization in Chen's algebraic inequality.** Under `i₁ ≠ i₂` and
`(∑ i, α i) ^ 2 = (|ι| - 1) * (∑ i, α i ^ 2 + β)`, equality `2 * α i₁ * α i₂ = β` holds if and
only if `α i₁ + α i₂ = α j` for every `j` distinct from `i₁` and `i₂`. -/
theorem chen_algebraic_eq_iff {ι : Type*} [Fintype ι] {α : ι → ℝ} {β : ℝ} {i₁ i₂ : ι}
    (h12 : i₁ ≠ i₂)
    (h : (∑ i, α i) ^ 2 = ((Fintype.card ι : ℝ) - 1) * (∑ i, α i ^ 2 + β)) :
    2 * α i₁ * α i₂ = β ↔ ∀ j, j ≠ i₁ → j ≠ i₂ → α i₁ + α i₂ = α j := by
  classical
  let S : Finset ι := (Finset.univ.erase i₁).erase i₂
  have hid := chen_algebraic_sum_sq_identity h12 h
  have hcard : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.one_lt_card_iff.mpr ⟨i₁, i₂, h12⟩
  refine ⟨fun heq j hj₁ hj₂ ↦ ?_, fun hall ↦ ?_⟩
  · have hlhs : ((Fintype.card ι : ℝ) - 1) * (2 * α i₁ * α i₂ - β) = 0 := by
      rw [heq, sub_self, mul_zero]
    have hnn₁ : 0 ≤ ∑ r ∈ S, (α i₁ + α i₂ - α r) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnn₂ : 0 ≤ (1 / 2 : ℝ) * ∑ r ∈ S, ∑ k ∈ S.erase r, (α r - α k) ^ 2 :=
      mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsum_zero : ∑ r ∈ S, (α i₁ + α i₂ - α r) ^ 2 = 0 := by
      change ((Fintype.card ι : ℝ) - 1) * (2 * α i₁ * α i₂ - β) =
        (∑ r ∈ S, (α i₁ + α i₂ - α r) ^ 2) +
          (1 / 2 : ℝ) * ∑ r ∈ S, ∑ k ∈ S.erase r, (α r - α k) ^ 2 at hid
      linarith
    have hjS : j ∈ S :=
      Finset.mem_erase.mpr ⟨hj₂, Finset.mem_erase.mpr ⟨hj₁, Finset.mem_univ j⟩⟩
    linarith [sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_zero j hjS)]
  · have hmem (r : ι) (hr : r ∈ S) : α i₁ + α i₂ = α r :=
      hall r (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr)).1 (Finset.mem_erase.mp hr).1
    have hz₁ : ∑ r ∈ S, (α i₁ + α i₂ - α r) ^ 2 = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by rw [← hmem r hr, sub_self, zero_pow two_ne_zero]
    have hz₂ : ∑ r ∈ S, ∑ k ∈ S.erase r, (α r - α k) ^ 2 = 0 :=
      Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun k hk ↦ by
        rw [← hmem r hr, ← hmem k (Finset.mem_of_mem_erase hk), sub_self, zero_pow two_ne_zero]
    have hprod_zero : ((Fintype.card ι : ℝ) - 1) * (2 * α i₁ * α i₂ - β) = 0 := by
      rw [hid]
      change (∑ r ∈ S, (α i₁ + α i₂ - α r) ^ 2) +
        (1 / 2 : ℝ) * ∑ r ∈ S, ∑ k ∈ S.erase r, (α r - α k) ^ 2 = 0
      rw [hz₁, hz₂]; ring
    linarith [(mul_eq_zero.mp hprod_zero).resolve_left (by linarith : (Fintype.card ι : ℝ) - 1 ≠ 0)]

/-- Specialization of Chen's algebraic inequality to `Fin n` (`2 ≤ n`) at indices `0` and `1`. -/
theorem chen_algebraic_fin_le {n : ℕ} (hn : 2 ≤ n) {α : Fin n → ℝ} {β : ℝ}
    (h : (∑ i, α i) ^ 2 = ((n : ℝ) - 1) * (∑ i, α i ^ 2 + β)) :
    β ≤ 2 * α ⟨0, by omega⟩ * α ⟨1, by omega⟩ :=
  chen_algebraic_le (by simp : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩)
    (by simpa [Fintype.card_fin] using h)

/-- Specialization of the equality criterion in Chen's algebraic inequality to `Fin n` (`2 ≤ n`)
at indices `0` and `1`. -/
theorem chen_algebraic_fin_eq_iff {n : ℕ} (hn : 2 ≤ n) {α : Fin n → ℝ} {β : ℝ}
    (h : (∑ i, α i) ^ 2 = ((n : ℝ) - 1) * (∑ i, α i ^ 2 + β)) :
    2 * α ⟨0, by omega⟩ * α ⟨1, by omega⟩ = β ↔
      ∀ j : Fin n, 2 ≤ (j : ℕ) → α ⟨0, by omega⟩ + α ⟨1, by omega⟩ = α j := by
  have h12 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  rw [chen_algebraic_eq_iff h12 (by simpa [Fintype.card_fin] using h)]
  refine ⟨fun hall j hj ↦ hall j (by intro heq; simp [Fin.ext_iff] at heq; omega)
    (by intro heq; simp [Fin.ext_iff] at heq; omega), fun hall j hj₀ hj₁ ↦ hall j ?_⟩
  have hne0 : (j : ℕ) ≠ 0 := fun heq ↦ hj₀ (Fin.ext heq)
  have hne1 : (j : ℕ) ≠ 1 := fun heq ↦ hj₁ (Fin.ext heq)
  omega

/-- Concrete strict-inequality witness for Chen's algebraic lemma at `n = 3`: `α = ![1, 1, 0]` and
`β = 0` satisfy `(∑ i, α i) ^ 2 = (3 - 1) * (∑ i, α i ^ 2 + β)` while `β < 2 * α 0 * α 1`. -/
theorem exists_chen_algebraic_fin_three_strict_lt :
    ∃ (α : Fin 3 → ℝ) (β : ℝ),
      (∑ i, α i) ^ 2 = ((3 : ℝ) - 1) * (∑ i, α i ^ 2 + β) ∧ β < 2 * α 0 * α 1 :=
  ⟨![1, 1, 0], 0, by rw [Fin.sum_univ_three, Fin.sum_univ_three]; norm_num, by norm_num⟩

end PaperLib.ChenInvariant

/-! ### 2. Chen subspace scalar curvature (general connection) -/

namespace PaperLib.CovariantDerivative

private theorem orthonormal_pair_of_norm_inner {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {u v : W} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) :
    Orthonormal ℝ ![u, v] := by
  have hvu : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm, huv]
  exact orthonormal_iff_ite.mpr fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [hu, hv, huv, hvu]

private theorem finrank_span_pair_of_linearIndependent {W : Type*} [AddCommGroup W] [Module ℝ W]
    {u v : W} (huv : LinearIndependent ℝ ![u, v]) :
    Module.finrank ℝ (Submodule.span ℝ {u, v}) = 2 := by
  have hrange : Set.range ![u, v] = {u, v} := by ext w; simp [eq_comm, or_comm]
  rw [← hrange, finrank_span_eq_card huv, Fintype.card_fin]

private theorem orthonormal_coe_pair_of_ne {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {V : Submodule ℝ W} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) {i j : ι} (hij : i ≠ j) :
    Orthonormal ℝ ![(b i : W), (b j : W)] :=
  orthonormal_pair_of_norm_inner (b.orthonormal.1 i) (b.orthonormal.1 j) (b.orthonormal.2 hij)

private theorem continuous_sum_finset {X : Type*} [TopologicalSpace X] {ι : Type*} (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using (hf a (Finset.mem_insert_self a s)).fun_add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem isCompact_stiefel_and_continuous_quad {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (Q : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    IsCompact { p : W × W | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ⟪p.1, p.2⟫_ℝ = 0 } ∧
      Continuous (fun p : W × W ↦ Q p.1 p.2 p.2 p.1) := by
  let S : Set (W × W) := { p : W × W | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ⟪p.1, p.2⟫_ℝ = 0 }
  have hinner_cont : Continuous (fun p : W × W ↦ ⟪p.1, p.2⟫_ℝ) :=
    (continuous_inner (𝕜 := ℝ)).comp (continuous_fst.prodMk continuous_snd)
  have hS_closed : IsClosed S := (isClosed_eq continuous_fst.norm continuous_const).inter
    ((isClosed_eq continuous_snd.norm continuous_const).inter
      (isClosed_eq hinner_cont continuous_const))
  have hS_bdd : Bornology.IsBounded S := by
    refine (Metric.isBounded_closedBall (x := (0 : W × W)) (r := 1)).subset fun p hp ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, hp.1, hp.2.1, max_self]
  let b := stdOrthonormalBasis ℝ W
  have hQ_eq : (fun p : W × W ↦ Q p.1 p.2 p.2 p.1) = fun p : W × W ↦
      ∑ i, ∑ j, ∑ k, ∑ l, (⟪b i, p.1⟫_ℝ * ⟪b j, p.2⟫_ℝ * ⟪b k, p.2⟫_ℝ * ⟪b l, p.1⟫_ℝ) *
        Q (b l) (b k) (b j) (b i) := by
    ext p; conv_lhs => rw [← b.sum_repr' p.1, ← b.sum_repr' p.2]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  refine ⟨Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd, ?_⟩
  rw [hQ_eq]
  have hc1 (i : Fin (Module.finrank ℝ W)) : Continuous (fun p : W × W ↦ ⟪b i, p.1⟫_ℝ) :=
    (continuous_inner (𝕜 := ℝ)).comp (continuous_const.prodMk continuous_fst)
  have hc2 (j : Fin (Module.finrank ℝ W)) : Continuous (fun p : W × W ↦ ⟪b j, p.2⟫_ℝ) :=
    (continuous_inner (𝕜 := ℝ)).comp (continuous_const.prodMk continuous_snd)
  exact continuous_sum_finset _ fun i _ ↦ continuous_sum_finset _ fun j _ ↦
    continuous_sum_finset _ fun k _ ↦ continuous_sum_finset _ fun l _ ↦
      ((((hc1 i).mul (hc2 j)).mul (hc2 k)).mul (hc1 l)).mul continuous_const

section ChenScalarGeneral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

local notation "curvature" => cov.curvatureTensor (I := I) (M := M) (F := E) (V := TangentSpace I)

/-- **Chen's partial (subspace) scalar curvature** `τ(V)` of a subspace `V ≤ TangentSpace I x`,
defined with Chen's `(1 / 2)` normalization as half the double contraction of the curvature tensor
over an orthonormal basis of `V`. At `V = ⊤`, `2 * τ(⊤) = cov.scalarCurvature x`. -/
def chenScalarCurvature (x : M) (V : Submodule ℝ (TangentSpace I x)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j,
    ⟪curvature x (stdOrthonormalBasis ℝ V i : TangentSpace I x)
      (stdOrthonormalBasis ℝ V j : TangentSpace I x)
      (stdOrthonormalBasis ℝ V j : TangentSpace I x),
      (stdOrthonormalBasis ℝ V i : TangentSpace I x)⟫_ℝ

theorem chenScalarCurvature_def (x : M) (V : Submodule ℝ (TangentSpace I x)) :
    chenScalarCurvature cov x V =
      (1 / 2 : ℝ) * ∑ i, ∑ j,
        ⟪curvature x (stdOrthonormalBasis ℝ V i : TangentSpace I x)
          (stdOrthonormalBasis ℝ V j : TangentSpace I x)
          (stdOrthonormalBasis ℝ V j : TangentSpace I x),
          (stdOrthonormalBasis ℝ V i : TangentSpace I x)⟫_ℝ := by rfl

/-- **Orthonormal-basis independence of `chenScalarCurvature`.** For every orthonormal basis `b`
of `V`, `chenScalarCurvature` equals half the double contraction of the curvature tensor in `b`. -/
theorem chenScalarCurvature_eq_half_sum_inner {ι : Type*} [Fintype ι] {x : M}
    {V : Submodule ℝ (TangentSpace I x)} (b : OrthonormalBasis ι ℝ V) :
    chenScalarCurvature cov x V =
      (1 / 2 : ℝ) * ∑ i, ∑ j,
        ⟪curvature x (b i : TangentSpace I x) (b j : TangentSpace I x)
          (b j : TangentSpace I x), (b i : TangentSpace I x)⟫_ℝ := by
  let innerCurv (u v : V) : LinearMap.BilinForm ℝ V :=
    LinearMap.mk₂ ℝ (fun w₁ w₂ ↦ ⟪curvature x (w₁ : TangentSpace I x)
      (u : TangentSpace I x) (v : TangentSpace I x), (w₂ : TangentSpace I x)⟫_ℝ)
      (fun _ _ _ ↦ by simp [inner_add_left]) (fun _ _ _ ↦ by simp [real_inner_smul_left])
      (fun _ _ _ ↦ by simp [inner_add_right]) (fun _ _ _ ↦ by simp [real_inner_smul_right])
  let outerCurv : LinearMap.BilinForm ℝ V :=
    LinearMap.mk₂ ℝ (fun u v ↦ TauCeti.bilinFormTrace (innerCurv u v))
      (fun _ _ _ ↦ by rw [← map_add]; congr 1; ext; simp [innerCurv, inner_add_left])
      (fun _ _ _ ↦ by rw [← map_smul]; congr 1; ext; simp [innerCurv, real_inner_smul_left])
      (fun _ _ _ ↦ by rw [← map_add]; congr 1; ext; simp [innerCurv, inner_add_left])
      (fun _ _ _ ↦ by rw [← map_smul]; congr 1; ext; simp [innerCurv, real_inner_smul_left])
  let b₀ := stdOrthonormalBasis ℝ V
  calc chenScalarCurvature cov x V
      = (1 / 2 : ℝ) * ∑ j, TauCeti.bilinFormTrace (innerCurv (b₀ j) (b₀ j)) := by
          rw [chenScalarCurvature_def, Finset.sum_comm]; congr 1
          exact Finset.sum_congr rfl fun j _ ↦
            (TauCeti.bilinFormTrace_eq_sum (innerCurv (b₀ j) (b₀ j)) b₀).symm
    _ = (1 / 2 : ℝ) * TauCeti.bilinFormTrace outerCurv := by
          rw [TauCeti.bilinFormTrace_eq_sum outerCurv b₀]; rfl
    _ = (1 / 2 : ℝ) * ∑ j, TauCeti.bilinFormTrace (innerCurv (b j) (b j)) := by
          rw [TauCeti.bilinFormTrace_eq_sum outerCurv b]; rfl
    _ = (1 / 2 : ℝ) * ∑ i, ∑ j,
          ⟪curvature x (b i : TangentSpace I x) (b j : TangentSpace I x)
            (b j : TangentSpace I x), (b i : TangentSpace I x)⟫_ℝ := by
          rw [Finset.sum_comm]; congr 1
          exact Finset.sum_congr rfl fun j _ ↦
            TauCeti.bilinFormTrace_eq_sum (innerCurv (b j) (b j)) b

/-- Twice Chen's subspace scalar curvature on the full tangent space `⊤` equals the classical
scalar curvature `cov.scalarCurvature x`. -/
theorem two_mul_chenScalarCurvature_top (x : M) :
    2 * chenScalarCurvature cov x ⊤ = cov.scalarCurvature x := by
  let eTop : (⊤ : Submodule ℝ (TangentSpace I x)) ≃ₗᵢ[ℝ] TangentSpace I x :=
    { Submodule.topEquiv with norm_map' := fun _ ↦ rfl }
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let bTop : OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ
      (⊤ : Submodule ℝ (TangentSpace I x)) := b.map eTop.symm
  have hbTop (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      (bTop i : TangentSpace I x) = b i := eTop.apply_symm_apply (b i)
  have hsum :
      (∑ i, ∑ j, ⟪curvature x (bTop i : TangentSpace I x) (bTop j : TangentSpace I x)
        (bTop j : TangentSpace I x), (bTop i : TangentSpace I x)⟫_ℝ) =
      ∑ k, ∑ j, ⟪b k, curvature x (b k) (b j) (b j)⟫_ℝ :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hbTop i, hbTop j, real_inner_comm]
  rw [chenScalarCurvature_eq_half_sum_inner cov bTop, hsum, Finset.sum_comm,
    cov.scalarCurvature_eq_sum_inner_curvatureTensor x b]
  ring

/-- In dimension at most `1`, `chenScalarCurvature` vanishes identically. -/
theorem chenScalarCurvature_of_finrank_le_one {x : M} {V : Submodule ℝ (TangentSpace I x)}
    (hV : Module.finrank ℝ V ≤ 1) : chenScalarCurvature cov x V = 0 := by
  rw [chenScalarCurvature_def]
  have hzero : (∑ i : Fin (Module.finrank ℝ V), ∑ j : Fin (Module.finrank ℝ V),
      ⟪curvature x (stdOrthonormalBasis ℝ V i : TangentSpace I x)
        (stdOrthonormalBasis ℝ V j : TangentSpace I x)
        (stdOrthonormalBasis ℝ V j : TangentSpace I x),
        (stdOrthonormalBasis ℝ V i : TangentSpace I x)⟫_ℝ) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rcases (Fin.ext (by omega) : i = j) with rfl; simp [cov.curvatureTensor_self]
  rw [hzero, mul_zero]

/-- On the trivial subspace `⊥`, `chenScalarCurvature` vanishes. -/
@[simp, grind =]
theorem chenScalarCurvature_bot (x : M) : chenScalarCurvature cov x ⊥ = 0 :=
  chenScalarCurvature_of_finrank_le_one cov (by simp)

end ChenScalarGeneral

/-! ### 3. Two-plane sectional curvature, minimum curvature, and first Chen invariant -/

section MetricCompatible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

local notation "curvature" => cov.curvatureTensor (I := I) (M := M) (F := E) (V := TangentSpace I)
local notation "IsMetric" =>
  _root_.CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x)

/-- **Two-plane basis invariance of sectional curvature.** For a metric-compatible connection, two
linearly independent pairs spanning the same `2`-plane in `TangentSpace I x` have equal sectional
curvature. -/
theorem sectionalCurvature_eq_of_span_eq (hcov : IsMetric cov) {x : M}
    {u₁ v₁ u₂ v₂ : TangentSpace I x} (h₁ : LinearIndependent ℝ ![u₁, v₁])
    (h₂ : LinearIndependent ℝ ![u₂, v₂])
    (hspan : Submodule.span ℝ {u₁, v₁} = Submodule.span ℝ {u₂, v₂}) :
    cov.sectionalCurvature hcov x u₁ v₁ = cov.sectionalCurvature hcov x u₂ v₂ := by
  have hu₂ : u₂ ∈ Submodule.span ℝ {u₁, v₁} :=
    hspan ▸ Submodule.subset_span (Set.mem_insert u₂ {v₂})
  have hv₂ : v₂ ∈ Submodule.span ℝ {u₁, v₁} :=
    hspan ▸ Submodule.subset_span (Set.mem_insert_of_mem u₂ (Set.mem_singleton v₂))
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hu₂
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hv₂
  have hcurv_pair :
      curvature x (a • u₁ + b • v₁) (c • u₁ + d • v₁) = (a * d - b * c) • curvature x u₁ v₁ := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      cov.curvatureTensor_self, cov.curvatureTensor_antisymm x v₁ u₁, smul_zero, add_zero,
      zero_add, smul_neg, smul_smul]
    module
  have hzero (w : TangentSpace I x) : ⟪curvature x u₁ v₁ w, w⟫_ℝ = 0 :=
    CharZero.eq_neg_self_iff.mp (by
      simpa [real_inner_comm] using hcov.inner_curvatureTensor_eq_neg x u₁ v₁ w w)
  have hswap : ⟪curvature x u₁ v₁ u₁, v₁⟫_ℝ = -⟪curvature x u₁ v₁ v₁, u₁⟫_ℝ := by
    rw [hcov.inner_curvatureTensor_eq_neg x u₁ v₁ u₁ v₁, real_inner_comm u₁]
  have hnum :
      ⟪curvature x (a • u₁ + b • v₁) (c • u₁ + d • v₁) (c • u₁ + d • v₁), a • u₁ + b • v₁⟫_ℝ =
        (a * d - b * c) ^ 2 * ⟪curvature x u₁ v₁ v₁, u₁⟫_ℝ := by
    rw [hcurv_pair]
    simp only [LinearMap.smul_apply, map_add, map_smul, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hzero, hswap]
    ring
  have hdet :
      (Matrix.gram ℝ ![a • u₁ + b • v₁, c • u₁ + d • v₁]).det =
        (a * d - b * c) ^ 2 * (Matrix.gram ℝ ![u₁, v₁]).det := by
    simp only [Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq]
    exact TauCeti.sq_sub_inner_sq_smul_add_smul a b c d u₁ v₁
  rw [sectionalCurvature_apply, sectionalCurvature_apply,
    div_eq_div_iff (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr h₁)
      (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr h₂), hnum, hdet]
  ring

/-- The **sectional curvature of a tangent `2`-plane** `P ≤ TangentSpace I x`, defined on
`2`-dimensional subspaces via `stdOrthonormalBasis ℝ P` and set to `0` when
`Module.finrank ℝ P ≠ 2`. -/
def planeSectionalCurvature (hcov : IsMetric cov) (x : M) (P : Submodule ℝ (TangentSpace I x)) :
    ℝ :=
  if hP : Module.finrank ℝ P = 2 then
    let b := (stdOrthonormalBasis ℝ P).reindex (finCongr hP)
    cov.sectionalCurvature hcov x (b 0 : TangentSpace I x) (b 1 : TangentSpace I x)
  else 0

theorem planeSectionalCurvature_def (hcov : IsMetric cov) (x : M)
    (P : Submodule ℝ (TangentSpace I x)) :
    planeSectionalCurvature cov hcov x P =
      if hP : Module.finrank ℝ P = 2 then
        let b := (stdOrthonormalBasis ℝ P).reindex (finCongr hP)
        cov.sectionalCurvature hcov x (b 0 : TangentSpace I x) (b 1 : TangentSpace I x)
      else 0 := by rfl

private theorem planeSectionalCurvature_of_finrank_eq_two (hcov : IsMetric cov) {x : M}
    {P : Submodule ℝ (TangentSpace I x)} (hP : Module.finrank ℝ P = 2) :
    planeSectionalCurvature cov hcov x P =
      let b := (stdOrthonormalBasis ℝ P).reindex (finCongr hP)
      cov.sectionalCurvature hcov x (b 0 : TangentSpace I x) (b 1 : TangentSpace I x) := by
  rw [planeSectionalCurvature_def, dite_eq_left_of_eq_true (eq_true hP)]

/-- Outside dimension `2`, `planeSectionalCurvature` vanishes by convention. -/
theorem planeSectionalCurvature_of_finrank_ne_two (hcov : IsMetric cov) (x : M)
    {P : Submodule ℝ (TangentSpace I x)} (hP : Module.finrank ℝ P ≠ 2) :
    planeSectionalCurvature cov hcov x P = 0 := by
  rw [planeSectionalCurvature_def, dite_eq_right_of_eq_false (eq_false hP)]

@[simp, grind =]
theorem planeSectionalCurvature_bot (hcov : IsMetric cov) (x : M) :
    planeSectionalCurvature cov hcov x ⊥ = 0 :=
  planeSectionalCurvature_of_finrank_ne_two cov hcov x (by simp)

/-- On any `2`-plane `P`, `planeSectionalCurvature` agrees with `sectionalCurvature` evaluated on
any linearly independent pair `u, v ∈ P`. -/
theorem planeSectionalCurvature_eq_of_mem (hcov : IsMetric cov) {x : M}
    {P : Submodule ℝ (TangentSpace I x)} (hP : Module.finrank ℝ P = 2) {u v : TangentSpace I x}
    (hu : u ∈ P) (hv : v ∈ P) (huv : LinearIndependent ℝ ![u, v]) :
    planeSectionalCurvature cov hcov x P = cov.sectionalCurvature hcov x u v := by
  rw [planeSectionalCurvature_of_finrank_eq_two cov hcov hP]
  let b := (stdOrthonormalBasis ℝ P).reindex (finCongr hP)
  have hb_orth : Orthonormal ℝ ![(b 0 : TangentSpace I x), (b 1 : TangentSpace I x)] :=
    orthonormal_coe_pair_of_ne b (by decide)
  have hspan_b : Submodule.span ℝ {(b 0 : TangentSpace I x), (b 1 : TangentSpace I x)} = P := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le, Set.pair_subset_iff]; exact ⟨(b 0).2, (b 1).2⟩
    · rw [finrank_span_pair_of_linearIndependent hb_orth.linearIndependent, hP]
  have hspan_uv : Submodule.span ℝ {u, v} = P := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le, Set.pair_subset_iff]; exact ⟨hu, hv⟩
    · rw [finrank_span_pair_of_linearIndependent huv, hP]
  exact sectionalCurvature_eq_of_span_eq cov hcov hb_orth.linearIndependent huv
    (hspan_b.trans hspan_uv.symm)

/-- Evaluating `planeSectionalCurvature` on the span of two linearly independent tangent vectors
recovers `sectionalCurvature`. -/
@[simp, grind =]
theorem planeSectionalCurvature_span_pair (hcov : IsMetric cov) {x : M} {u v : TangentSpace I x}
    (huv : LinearIndependent ℝ ![u, v]) :
    planeSectionalCurvature cov hcov x (Submodule.span ℝ {u, v}) =
      cov.sectionalCurvature hcov x u v :=
  planeSectionalCurvature_eq_of_mem cov hcov (finrank_span_pair_of_linearIndependent huv)
    (Submodule.subset_span (Set.mem_insert u {v}))
    (Submodule.subset_span (Set.mem_insert_of_mem u (Set.mem_singleton v))) huv

/-- On the span of an orthonormal pair `u, v`, `planeSectionalCurvature` is `⟪R(u, v)v, u⟫_ℝ`. -/
theorem planeSectionalCurvature_eq_inner_of_orthonormal (hcov : IsMetric cov) {x : M}
    {u v : TangentSpace I x} (horth : Orthonormal ℝ ![u, v]) :
    planeSectionalCurvature cov hcov x (Submodule.span ℝ {u, v}) = ⟪curvature x u v v, u⟫_ℝ := by
  rw [planeSectionalCurvature_span_pair cov hcov horth.linearIndependent,
    cov.sectionalCurvature_eq_of_orthonormal hcov x u v horth]

/-- The set of sectional curvatures of all `2`-dimensional subspaces `P ≤ V` inside a tangent
subspace `V ≤ TangentSpace I x`. -/
def subspacePlaneCurvatureSet (hcov : IsMetric cov) (x : M) (V : Submodule ℝ (TangentSpace I x)) :
    Set ℝ :=
  { κ : ℝ | ∃ P ≤ V, Module.finrank ℝ P = 2 ∧ planeSectionalCurvature cov hcov x P = κ }

theorem subspacePlaneCurvatureSet_def (hcov : IsMetric cov) (x : M)
    (V : Submodule ℝ (TangentSpace I x)) :
    subspacePlaneCurvatureSet cov hcov x V =
      { κ : ℝ | ∃ P ≤ V, Module.finrank ℝ P = 2 ∧ planeSectionalCurvature cov hcov x P = κ } := by
  rfl

@[grind =]
theorem mem_subspacePlaneCurvatureSet_iff (hcov : IsMetric cov) {x : M}
    {V : Submodule ℝ (TangentSpace I x)} {κ : ℝ} :
    κ ∈ subspacePlaneCurvatureSet cov hcov x V ↔
      ∃ P ≤ V, Module.finrank ℝ P = 2 ∧ planeSectionalCurvature cov hcov x P = κ := by rfl

@[simp, grind =]
theorem subspacePlaneCurvatureSet_bot (hcov : IsMetric cov) (x : M) :
    subspacePlaneCurvatureSet cov hcov x ⊥ = ∅ := by
  ext κ; rw [mem_subspacePlaneCurvatureSet_iff cov]
  simp only [le_bot_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro P hP hdim; subst hP; simp at hdim

/-- Inclusion of subspaces induces inclusion of their `2`-plane sectional curvature sets. -/
theorem subspacePlaneCurvatureSet_mono (hcov : IsMetric cov) {x : M}
    {V₁ V₂ : Submodule ℝ (TangentSpace I x)} (h₁₂ : V₁ ≤ V₂) :
    subspacePlaneCurvatureSet cov hcov x V₁ ⊆ subspacePlaneCurvatureSet cov hcov x V₂ :=
  fun _ ⟨P, hPV₁, hP, hκ⟩ ↦ ⟨P, hPV₁.trans h₁₂, hP, hκ⟩

/-- The **minimum `2`-plane sectional curvature** `inf_{P ⊂ V} K(P)` of a tangent subspace
`V ≤ TangentSpace I x`. -/
def minPlaneSectionalCurvature (hcov : IsMetric cov) (x : M)
    (V : Submodule ℝ (TangentSpace I x)) : ℝ :=
  sInf (subspacePlaneCurvatureSet cov hcov x V)

theorem minPlaneSectionalCurvature_def (hcov : IsMetric cov) (x : M)
    (V : Submodule ℝ (TangentSpace I x)) :
    minPlaneSectionalCurvature cov hcov x V = sInf (subspacePlaneCurvatureSet cov hcov x V) := by
  rfl

@[simp, grind =]
theorem minPlaneSectionalCurvature_bot (hcov : IsMetric cov) (x : M) :
    minPlaneSectionalCurvature cov hcov x ⊥ = 0 := by
  rw [minPlaneSectionalCurvature_def, subspacePlaneCurvatureSet_bot, Real.sInf_empty]

private theorem subspacePlaneCurvatureSet_eq_image_stiefel (hcov : IsMetric cov)
    (x : M) (V : Submodule ℝ (TangentSpace I x)) :
    let S : Set (V × V) := { p : V × V | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ⟪p.1, p.2⟫_ℝ = 0 }
    let F : V × V → ℝ := fun p ↦
      ⟪curvature x (p.1 : TangentSpace I x) (p.2 : TangentSpace I x) (p.2 : TangentSpace I x),
        (p.1 : TangentSpace I x)⟫_ℝ
    IsCompact S ∧ Continuous F ∧ F '' S = subspacePlaneCurvatureSet cov hcov x V := by
  intro S F
  let Q : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v ↦ LinearMap.mk₂ ℝ (fun w z ↦
      ⟪curvature x (u : TangentSpace I x) (v : TangentSpace I x) (w : TangentSpace I x),
        (z : TangentSpace I x)⟫_ℝ)
      (fun _ _ _ ↦ by simp [inner_add_left]) (fun _ _ _ ↦ by simp [real_inner_smul_left])
      (fun _ _ _ ↦ by simp [inner_add_right]) (fun _ _ _ ↦ by simp [real_inner_smul_right]))
      (fun _ _ _ ↦ by ext; simp [inner_add_left]) (fun _ _ _ ↦ by ext; simp [real_inner_smul_left])
      (fun _ _ _ ↦ by ext; simp [inner_add_left]) (fun _ _ _ ↦ by ext; simp [real_inner_smul_left])
  obtain ⟨hS_compact, hF_cont⟩ := isCompact_stiefel_and_continuous_quad Q
  refine ⟨hS_compact, hF_cont, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    have horth : Orthonormal ℝ ![(p.1 : TangentSpace I x), (p.2 : TangentSpace I x)] :=
      orthonormal_pair_of_norm_inner hp.1 hp.2.1 hp.2.2
    refine ⟨Submodule.span ℝ {(p.1 : TangentSpace I x), (p.2 : TangentSpace I x)}, ?_,
      finrank_span_pair_of_linearIndependent horth.linearIndependent,
      planeSectionalCurvature_eq_inner_of_orthonormal cov hcov horth⟩
    rw [Submodule.span_le, Set.pair_subset_iff]; exact ⟨p.1.2, p.2.2⟩
  · rintro κ ⟨P, hPV, hP, rfl⟩
    let bP := (stdOrthonormalBasis ℝ P).reindex (finCongr hP)
    refine ⟨(⟨(bP 0 : TangentSpace I x), hPV (bP 0).2⟩, ⟨(bP 1 : TangentSpace I x), hPV (bP 1).2⟩),
      ⟨bP.orthonormal.1 0, bP.orthonormal.1 1, bP.orthonormal.2 (by decide)⟩, ?_⟩
    rw [planeSectionalCurvature_of_finrank_eq_two cov hcov hP]
    exact (cov.sectionalCurvature_eq_of_orthonormal hcov x _ _
      (orthonormal_coe_pair_of_ne bP (by decide))).symm

/-- The set of `2`-plane sectional curvatures inside any subspace `V` is compact in `ℝ`. -/
theorem isCompact_subspacePlaneCurvatureSet (hcov : IsMetric cov) (x : M)
    (V : Submodule ℝ (TangentSpace I x)) :
    IsCompact (subspacePlaneCurvatureSet cov hcov x V) := by
  obtain ⟨hK, hC, hEq⟩ := subspacePlaneCurvatureSet_eq_image_stiefel cov hcov x V
  rw [← hEq]; exact hK.image hC

/-- When `2 ≤ Module.finrank ℝ V`, `subspacePlaneCurvatureSet` is nonempty. -/
theorem subspacePlaneCurvatureSet_nonempty (hcov : IsMetric cov) {x : M}
    {V : Submodule ℝ (TangentSpace I x)} (hV : 2 ≤ Module.finrank ℝ V) :
    (subspacePlaneCurvatureSet cov hcov x V).Nonempty := by
  let b := stdOrthonormalBasis ℝ V
  let i₀ : Fin (Module.finrank ℝ V) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank ℝ V) := ⟨1, by omega⟩
  have horth := orthonormal_coe_pair_of_ne b (by simp [i₀, i₁] : i₀ ≠ i₁)
  refine ⟨_, ⟨Submodule.span ℝ {(b i₀ : TangentSpace I x), (b i₁ : TangentSpace I x)}, ?_,
    finrank_span_pair_of_linearIndependent horth.linearIndependent, rfl⟩⟩
  rw [Submodule.span_le, Set.pair_subset_iff]; exact ⟨(b i₀).2, (b i₁).2⟩

/-- `subspacePlaneCurvatureSet` is bounded below for every subspace `V`. -/
theorem bddBelow_subspacePlaneCurvatureSet (hcov : IsMetric cov) (x : M)
    (V : Submodule ℝ (TangentSpace I x)) :
    BddBelow (subspacePlaneCurvatureSet cov hcov x V) :=
  (isCompact_subspacePlaneCurvatureSet cov hcov x V).bddBelow

/-- `subspacePlaneCurvatureSet` is bounded above for every subspace `V`. -/
theorem bddAbove_subspacePlaneCurvatureSet (hcov : IsMetric cov) (x : M)
    (V : Submodule ℝ (TangentSpace I x)) :
    BddAbove (subspacePlaneCurvatureSet cov hcov x V) :=
  (isCompact_subspacePlaneCurvatureSet cov hcov x V).bddAbove

/-- **Attainment of the minimum `2`-plane sectional curvature.** When `2 ≤ Module.finrank ℝ V`,
there exists a `2`-plane `P ≤ V` whose sectional curvature equals `minPlaneSectionalCurvature`. -/
theorem exists_plane_eq_minPlaneSectionalCurvature (hcov : IsMetric cov) {x : M}
    {V : Submodule ℝ (TangentSpace I x)} (hV : 2 ≤ Module.finrank ℝ V) :
    ∃ P ≤ V, Module.finrank ℝ P = 2 ∧
      planeSectionalCurvature cov hcov x P = minPlaneSectionalCurvature cov hcov x V :=
  (isCompact_subspacePlaneCurvatureSet cov hcov x V).isClosed.csInf_mem
    (subspacePlaneCurvatureSet_nonempty cov hcov hV)
    (bddBelow_subspacePlaneCurvatureSet cov hcov x V)

/-- Every `2`-plane `P ≤ V` has sectional curvature at least `minPlaneSectionalCurvature`. -/
theorem minPlaneSectionalCurvature_le (hcov : IsMetric cov) {x : M}
    {V P : Submodule ℝ (TangentSpace I x)} (hPV : P ≤ V) (hP : Module.finrank ℝ P = 2) :
    minPlaneSectionalCurvature cov hcov x V ≤ planeSectionalCurvature cov hcov x P :=
  csInf_le (bddBelow_subspacePlaneCurvatureSet cov hcov x V) ⟨P, hPV, hP, rfl⟩

/-- Every linearly independent pair `u, v ∈ V` has sectional curvature at least
`minPlaneSectionalCurvature`. -/
theorem minPlaneSectionalCurvature_le_sectionalCurvature (hcov : IsMetric cov) {x : M}
    {V : Submodule ℝ (TangentSpace I x)} {u v : TangentSpace I x} (hu : u ∈ V) (hv : v ∈ V)
    (huv : LinearIndependent ℝ ![u, v]) :
    minPlaneSectionalCurvature cov hcov x V ≤ cov.sectionalCurvature hcov x u v := by
  rw [← planeSectionalCurvature_span_pair cov hcov huv]
  refine minPlaneSectionalCurvature_le cov hcov ?_ (finrank_span_pair_of_linearIndependent huv)
  rw [Submodule.span_le, Set.pair_subset_iff]; exact ⟨hu, hv⟩

/-- Greatest-lower-bound characterization of `minPlaneSectionalCurvature` over `2`-planes `P ≤ V`
when `2 ≤ Module.finrank ℝ V`. -/
theorem le_minPlaneSectionalCurvature_iff (hcov : IsMetric cov) {x : M}
    {V : Submodule ℝ (TangentSpace I x)} (hV : 2 ≤ Module.finrank ℝ V) {c : ℝ} :
    c ≤ minPlaneSectionalCurvature cov hcov x V ↔
      ∀ P ≤ V, Module.finrank ℝ P = 2 → c ≤ planeSectionalCurvature cov hcov x P := by
  rw [minPlaneSectionalCurvature_def,
    le_csInf_iff (bddBelow_subspacePlaneCurvatureSet cov hcov x V)
      (subspacePlaneCurvatureSet_nonempty cov hcov hV)]
  exact ⟨fun h P hPV hP ↦ h _ ⟨P, hPV, hP, rfl⟩, fun h _ ⟨P, hPV, hP, hκ⟩ ↦ hκ ▸ h P hPV hP⟩

/-- Greatest-lower-bound characterization of `minPlaneSectionalCurvature` over linearly independent
pairs `u, v ∈ V` when `2 ≤ Module.finrank ℝ V`. -/
theorem le_minPlaneSectionalCurvature_iff_forall_pair (hcov : IsMetric cov) {x : M}
    {V : Submodule ℝ (TangentSpace I x)} (hV : 2 ≤ Module.finrank ℝ V) {c : ℝ} :
    c ≤ minPlaneSectionalCurvature cov hcov x V ↔
      ∀ u ∈ V, ∀ v ∈ V, LinearIndependent ℝ ![u, v] → c ≤ cov.sectionalCurvature hcov x u v := by
  rw [le_minPlaneSectionalCurvature_iff cov hcov hV]
  refine ⟨fun h u hu v hv huv ↦ ?_, fun h P hPV hP ↦ ?_⟩
  · rw [← planeSectionalCurvature_span_pair cov hcov huv]
    refine h _ ?_ (finrank_span_pair_of_linearIndependent huv)
    rw [Submodule.span_le, Set.pair_subset_iff]; exact ⟨hu, hv⟩
  · let b := (stdOrthonormalBasis ℝ P).reindex (finCongr hP)
    rw [planeSectionalCurvature_of_finrank_eq_two cov hcov hP]
    exact h (b 0 : TangentSpace I x) (hPV (b 0).2) (b 1 : TangentSpace I x) (hPV (b 1).2)
      (orthonormal_coe_pair_of_ne b (by decide)).linearIndependent

/-- Antitonicity of `minPlaneSectionalCurvature` under subspace inclusion `V₁ ≤ V₂` when
`2 ≤ Module.finrank ℝ V₁`. -/
theorem minPlaneSectionalCurvature_anti (hcov : IsMetric cov) {x : M}
    {V₁ V₂ : Submodule ℝ (TangentSpace I x)} (hV₁ : 2 ≤ Module.finrank ℝ V₁) (h₁₂ : V₁ ≤ V₂) :
    minPlaneSectionalCurvature cov hcov x V₂ ≤ minPlaneSectionalCurvature cov hcov x V₁ :=
  csInf_le_csInf (bddBelow_subspacePlaneCurvatureSet cov hcov x V₂)
    (subspacePlaneCurvatureSet_nonempty cov hcov hV₁)
    (subspacePlaneCurvatureSet_mono cov hcov h₁₂)

/-- On a `2`-dimensional subspace `V`, `minPlaneSectionalCurvature` equals
`planeSectionalCurvature`. -/
theorem minPlaneSectionalCurvature_eq_planeSectionalCurvature_of_finrank_eq_two
    (hcov : IsMetric cov) {x : M} {V : Submodule ℝ (TangentSpace I x)}
    (hV : Module.finrank ℝ V = 2) :
    minPlaneSectionalCurvature cov hcov x V = planeSectionalCurvature cov hcov x V := by
  obtain ⟨P, hPV, hP, heq⟩ :=
    exists_plane_eq_minPlaneSectionalCurvature cov hcov (by omega : 2 ≤ Module.finrank ℝ V)
  rw [← heq, Submodule.eq_of_le_of_finrank_eq hPV (hP.trans hV.symm)]

/-- For a metric-compatible connection and any orthonormal basis `b` of `V`, twice
`chenScalarCurvature` is the sum of sectional curvatures `K(b i, b j)` over pairs `i ≠ j`. -/
theorem two_mul_chenScalarCurvature_eq_sum_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcov : IsMetric cov) {x : M} {V : Submodule ℝ (TangentSpace I x)}
    (b : OrthonormalBasis ι ℝ V) :
    2 * chenScalarCurvature cov x V =
      ∑ i, ∑ j ∈ Finset.univ.erase i,
        cov.sectionalCurvature hcov x (b i : TangentSpace I x) (b j : TangentSpace I x) := by
  rw [chenScalarCurvature_eq_half_sum_inner cov b]
  have hsum : (∑ i, ∑ j, ⟪curvature x (b i : TangentSpace I x) (b j : TangentSpace I x)
      (b j : TangentSpace I x), (b i : TangentSpace I x)⟫_ℝ) =
      ∑ i, ∑ j ∈ Finset.univ.erase i,
        cov.sectionalCurvature hcov x (b i : TangentSpace I x) (b j : TangentSpace I x) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [cov.curvatureTensor_self, LinearMap.zero_apply, inner_zero_left, zero_add]
      exact Finset.sum_congr rfl fun j hj ↦ (cov.sectionalCurvature_eq_of_orthonormal hcov x _ _
        (orthonormal_coe_pair_of_ne b (Finset.mem_erase.mp hj).1.symm)).symm
  rw [hsum]; ring

/-- For an orthonormal basis `b` of `V` indexed by `Fin k`, `chenScalarCurvature` is the sum of
sectional curvatures `K(b i, b j)` over strictly ordered pairs `i < j`. -/
theorem chenScalarCurvature_eq_sum_lt {k : ℕ} (hcov : IsMetric cov) {x : M}
    {V : Submodule ℝ (TangentSpace I x)} (b : OrthonormalBasis (Fin k) ℝ V) :
    chenScalarCurvature cov x V =
      ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (i < ·),
        cov.sectionalCurvature hcov x (b i : TangentSpace I x) (b j : TangentSpace I x) := by
  let K (i j : Fin k) : ℝ :=
    cov.sectionalCurvature hcov x (b i : TangentSpace I x) (b j : TangentSpace I x)
  have h2 := two_mul_chenScalarCurvature_eq_sum_ne cov hcov b
  have hpart (i : Fin k) : (∑ j ∈ Finset.univ.erase i, K i j) =
      (∑ j ∈ Finset.univ.filter (i < ·), K i j) + ∑ j ∈ Finset.univ.filter (· < i), K i j := by
    have hunion : (Finset.univ : Finset (Fin k)).erase i =
        Finset.univ.filter (i < ·) ∪ Finset.univ.filter (· < i) := by
      ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]
      exact ne_iff_lt_or_gt.trans or_comm
    rw [hunion, Finset.sum_union (Finset.disjoint_left.mpr fun _ hj₁ hj₂ ↦
      lt_asymm (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2)]
  have hsymm : (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (· < i), K i j) =
      ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (i < ·), K i j := by
    rw [show (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (· < i), K i j) =
        ∑ i : Fin k, ∑ j : Fin k, if j < i then K i j else 0 from
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_filter _ _, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hji
    · exact hcov.sectionalCurvature_comm x (b i : TangentSpace I x) (b j : TangentSpace I x)
    · rfl
  have hdouble : (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, K i j) =
      2 * ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (i < ·), K i j := by
    rw [Finset.sum_congr rfl fun i _ ↦ hpart i, Finset.sum_add_distrib, hsymm]; ring
  change 2 * chenScalarCurvature cov x V = ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, K i j at h2
  change chenScalarCurvature cov x V = ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (i < ·), K i j
  linarith

/-- **Orthogonal direct-sum decomposition of `chenScalarCurvature`.** For a metric-compatible
torsion-free connection and pairwise orthogonal subspaces `V₁, V₂ ≤ TangentSpace I x` with
orthonormal bases `b₁` and `b₂`, `τ(V₁ ⊔ V₂) = τ(V₁) + τ(V₂) + ∑ a, ∑ A, K(b₁ a, b₂ A)`. -/
theorem chenScalarCurvature_sup_of_orthogonal {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (hcov : IsMetric cov) (ht : cov.torsion = 0) {x : M}
    {V₁ V₂ : Submodule ℝ (TangentSpace I x)} (horth : ∀ u ∈ V₁, ∀ v ∈ V₂, ⟪u, v⟫_ℝ = 0)
    (b₁ : OrthonormalBasis ι₁ ℝ V₁) (b₂ : OrthonormalBasis ι₂ ℝ V₂) :
    chenScalarCurvature cov x (V₁ ⊔ V₂) =
      chenScalarCurvature cov x V₁ + chenScalarCurvature cov x V₂ +
        ∑ a : ι₁, ∑ A : ι₂,
          cov.sectionalCurvature hcov x (b₁ a : TangentSpace I x) (b₂ A : TangentSpace I x) := by
  classical
  let v : ι₁ ⊕ ι₂ → ↥(V₁ ⊔ V₂) :=
    Sum.elim (fun a ↦ ⟨(b₁ a : TangentSpace I x), Submodule.mem_sup_left (b₁ a).2⟩)
      (fun A ↦ ⟨(b₂ A : TangentSpace I x), Submodule.mem_sup_right (b₂ A).2⟩)
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    rintro (a | A) (a' | A')
    · simp only [Sum.inl.injEq, v, Sum.elim_inl]
      exact (Submodule.coe_inner V₁ (b₁ a) (b₁ a')).trans
        (orthonormal_iff_ite.mp b₁.orthonormal a a')
    · simp only [reduceCtorEq, ↓reduceIte, v, Sum.elim_inl, Sum.elim_inr]
      exact horth _ (b₁ a).2 _ (b₂ A').2
    · simp only [reduceCtorEq, ↓reduceIte, v, Sum.elim_inr, Sum.elim_inl]
      exact (real_inner_comm _ _).trans (horth _ (b₁ a').2 _ (b₂ A).2)
    · simp only [Sum.inr.injEq, v, Sum.elim_inr]
      exact (Submodule.coe_inner V₂ (b₂ A) (b₂ A')).trans
        (orthonormal_iff_ite.mp b₂.orthonormal A A')
  have hv_span : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    rintro ⟨w, hw⟩ _; obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hw
    change Submodule.inclusion le_sup_left ⟨y₁, hy₁⟩ +
      Submodule.inclusion le_sup_right ⟨y₂, hy₂⟩ ∈ _
    refine Submodule.add_mem _ ?_ ?_
    · rw [← b₁.sum_repr' ⟨y₁, hy₁⟩, map_sum]; refine Submodule.sum_mem _ fun a _ ↦ ?_
      rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl a, rfl⟩)
    · rw [← b₂.sum_repr' ⟨y₂, hy₂⟩, map_sum]; refine Submodule.sum_mem _ fun A _ ↦ ?_
      rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr A, rfl⟩)
  let b₁₂ : OrthonormalBasis (ι₁ ⊕ ι₂) ℝ ↥(V₁ ⊔ V₂) := OrthonormalBasis.mk hv_orth hv_span
  rw [chenScalarCurvature_eq_half_sum_inner cov b₁₂,
    chenScalarCurvature_eq_half_sum_inner cov b₁, chenScalarCurvature_eq_half_sum_inner cov b₂]
  simp only [b₁₂, OrthonormalBasis.coe_mk, Fintype.sum_sum_type, v, Sum.elim_inl, Sum.elim_inr]
  have hmix₁ (a : ι₁) (A : ι₂) :
      ⟪curvature x (b₁ a : TangentSpace I x) (b₂ A : TangentSpace I x)
        (b₂ A : TangentSpace I x), (b₁ a : TangentSpace I x)⟫_ℝ =
        cov.sectionalCurvature hcov x (b₁ a : TangentSpace I x) (b₂ A : TangentSpace I x) :=
    (cov.sectionalCurvature_eq_of_orthonormal hcov x _ _ <|
      orthonormal_pair_of_norm_inner (b₁.orthonormal.1 a) (b₂.orthonormal.1 A)
        (horth _ (b₁ a).2 _ (b₂ A).2)).symm
  have hmix₂ (A : ι₂) (a : ι₁) :
      ⟪curvature x (b₂ A : TangentSpace I x) (b₁ a : TangentSpace I x)
        (b₁ a : TangentSpace I x), (b₂ A : TangentSpace I x)⟫_ℝ =
        cov.sectionalCurvature hcov x (b₁ a : TangentSpace I x) (b₂ A : TangentSpace I x) := by
    rw [hcov.inner_curvatureTensor_swap_pairs ht x (b₂ A : TangentSpace I x)
      (b₁ a : TangentSpace I x) (b₁ a : TangentSpace I x) (b₂ A : TangentSpace I x), hmix₁ a A]
  simp only [hmix₁, hmix₂, Finset.sum_add_distrib]
  have hcomm : (∑ A : ι₂, ∑ a : ι₁,
      cov.sectionalCurvature hcov x (b₁ a : TangentSpace I x) (b₂ A : TangentSpace I x)) =
      ∑ a : ι₁, ∑ A : ι₂,
        cov.sectionalCurvature hcov x (b₁ a : TangentSpace I x) (b₂ A : TangentSpace I x) :=
    Finset.sum_comm
  rw [hcomm]; ring

/-- On a `2`-dimensional subspace `V`, `chenScalarCurvature` equals `planeSectionalCurvature`. -/
theorem chenScalarCurvature_eq_planeSectionalCurvature_of_finrank_eq_two
    (hcov : IsMetric cov) {x : M} {V : Submodule ℝ (TangentSpace I x)}
    (hV : Module.finrank ℝ V = 2) :
    chenScalarCurvature cov x V = planeSectionalCurvature cov hcov x V := by
  let b := (stdOrthonormalBasis ℝ V).reindex (finCongr hV)
  rw [chenScalarCurvature_eq_sum_lt cov hcov b,
    planeSectionalCurvature_of_finrank_eq_two cov hcov hV, Fin.sum_univ_two,
    show (Finset.univ : Finset (Fin 2)).filter ((0 : Fin 2) < ·) = {1} by decide,
    show (Finset.univ : Finset (Fin 2)).filter ((1 : Fin 2) < ·) = ∅ by decide,
    Finset.sum_singleton, Finset.sum_empty, add_zero]

/-- **Subspace first Chen invariant** `δ_M(V) = τ(V) - inf_{P ⊂ V} K(P)` of a subspace
`V ≤ TangentSpace I x`. -/
def subspaceChenFirstInvariant (hcov : IsMetric cov) (x : M)
    (V : Submodule ℝ (TangentSpace I x)) : ℝ :=
  chenScalarCurvature cov x V - minPlaneSectionalCurvature cov hcov x V

theorem subspaceChenFirstInvariant_def (hcov : IsMetric cov) (x : M)
    (V : Submodule ℝ (TangentSpace I x)) :
    subspaceChenFirstInvariant cov hcov x V =
      chenScalarCurvature cov x V - minPlaneSectionalCurvature cov hcov x V := by rfl

@[simp, grind =]
theorem subspaceChenFirstInvariant_bot (hcov : IsMetric cov) (x : M) :
    subspaceChenFirstInvariant cov hcov x ⊥ = 0 := by
  rw [subspaceChenFirstInvariant_def, chenScalarCurvature_bot, minPlaneSectionalCurvature_bot,
    sub_zero]

/-- On any `2`-dimensional subspace `V`, `subspaceChenFirstInvariant` vanishes identically. -/
theorem subspaceChenFirstInvariant_of_finrank_eq_two (hcov : IsMetric cov) {x : M}
    {V : Submodule ℝ (TangentSpace I x)} (hV : Module.finrank ℝ V = 2) :
    subspaceChenFirstInvariant cov hcov x V = 0 := by
  rw [subspaceChenFirstInvariant_def,
    chenScalarCurvature_eq_planeSectionalCurvature_of_finrank_eq_two cov hcov hV,
    minPlaneSectionalCurvature_eq_planeSectionalCurvature_of_finrank_eq_two cov hcov hV, sub_self]

/-- **Chen's first invariant** `δ_M(x) = τ(T_x M) - inf_{P ⊂ T_x M} K(P)` at `x : M`, defined as
`subspaceChenFirstInvariant` on the full tangent space `⊤`. -/
def chenFirstInvariant (hcov : IsMetric cov) (x : M) : ℝ :=
  subspaceChenFirstInvariant cov hcov x ⊤

theorem chenFirstInvariant_def (hcov : IsMetric cov) (x : M) :
    chenFirstInvariant cov hcov x =
      chenScalarCurvature cov x ⊤ - minPlaneSectionalCurvature cov hcov x ⊤ := by rfl

/-- `chenFirstInvariant` agrees with `subspaceChenFirstInvariant` on the full tangent space `⊤`. -/
theorem chenFirstInvariant_eq_subspace_top (hcov : IsMetric cov) (x : M) :
    chenFirstInvariant cov hcov x = subspaceChenFirstInvariant cov hcov x ⊤ := by rfl

/-- At a point where `cov` has constant sectional curvature `κ`, any subspace `V` of dimension `k`
has Chen scalar curvature `((k * (k - 1)) / 2) * κ`. -/
theorem chenScalarCurvature_of_hasSectionalCurvatureAt {hcov : IsMetric cov} {x : M}
    {κ : ℝ} (hκ : cov.HasSectionalCurvatureAt hcov x κ) (V : Submodule ℝ (TangentSpace I x)) :
    chenScalarCurvature cov x V =
      ((Module.finrank ℝ V : ℝ) * (Module.finrank ℝ V - 1) / 2) * κ := by
  let b := stdOrthonormalBasis ℝ V
  have h2 := two_mul_chenScalarCurvature_eq_sum_ne cov hcov b
  have hinner (i : Fin (Module.finrank ℝ V)) :
      (∑ j ∈ Finset.univ.erase i,
        cov.sectionalCurvature hcov x (b i : TangentSpace I x) (b j : TangentSpace I x)) =
        ((Module.finrank ℝ V - 1 : ℕ) : ℝ) * κ := by
    rw [Finset.sum_congr rfl fun j hj ↦ hκ.sectionalCurvature_eq _ _
      (orthonormal_coe_pair_of_ne b (Finset.mem_erase.mp hj).1.symm).linearIndependent,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ V) with hk | hk
  · rw [chenScalarCurvature_of_finrank_le_one cov (by omega), hk]; simp
  · rw [Nat.cast_sub hk, Nat.cast_one] at h2; linarith

/-- At a point where `cov` has constant sectional curvature `κ`, every subspace `V` with
`2 ≤ Module.finrank ℝ V` has `minPlaneSectionalCurvature` equal to `κ`. -/
theorem minPlaneSectionalCurvature_of_hasSectionalCurvatureAt {hcov : IsMetric cov}
    {x : M} {κ : ℝ} (hκ : cov.HasSectionalCurvatureAt hcov x κ)
    {V : Submodule ℝ (TangentSpace I x)} (hV : 2 ≤ Module.finrank ℝ V) :
    minPlaneSectionalCurvature cov hcov x V = κ := by
  obtain ⟨P, _, hP, heq⟩ := exists_plane_eq_minPlaneSectionalCurvature cov hcov hV
  rw [← heq, planeSectionalCurvature_of_finrank_eq_two cov hcov hP]
  let b := (stdOrthonormalBasis ℝ P).reindex (finCongr hP)
  exact hκ.sectionalCurvature_eq _ _ (orthonormal_coe_pair_of_ne b (by decide)).linearIndependent

/-- At a point where `cov` has constant sectional curvature `κ`, every subspace `V` of dimension
`k ≥ 2` has subspace first Chen invariant `((k + 1) * (k - 2) / 2) * κ`. -/
theorem subspaceChenFirstInvariant_of_hasSectionalCurvatureAt {hcov : IsMetric cov}
    {x : M} {κ : ℝ} (hκ : cov.HasSectionalCurvatureAt hcov x κ)
    {V : Submodule ℝ (TangentSpace I x)} (hV : 2 ≤ Module.finrank ℝ V) :
    subspaceChenFirstInvariant cov hcov x V =
      ((Module.finrank ℝ V + 1 : ℝ) * (Module.finrank ℝ V - 2) / 2) * κ := by
  rw [subspaceChenFirstInvariant_def, chenScalarCurvature_of_hasSectionalCurvatureAt cov hκ V,
    minPlaneSectionalCurvature_of_hasSectionalCurvatureAt cov hκ hV]
  ring

/-- At a point of dimension `n ≥ 2` where `cov` has constant sectional curvature `κ`, the ambient
first Chen invariant equals `((n + 1) * (n - 2) / 2) * κ`. -/
theorem chenFirstInvariant_of_hasSectionalCurvatureAt {hcov : IsMetric cov} {x : M}
    {κ : ℝ} (hκ : cov.HasSectionalCurvatureAt hcov x κ)
    (hx : 2 ≤ Module.finrank ℝ (TangentSpace I x)) :
    chenFirstInvariant cov hcov x =
      ((Module.finrank ℝ (TangentSpace I x) + 1 : ℝ) *
        (Module.finrank ℝ (TangentSpace I x) - 2) / 2) * κ := by
  have htop : 2 ≤ Module.finrank ℝ (⊤ : Submodule ℝ (TangentSpace I x)) := by rwa [finrank_top]
  rw [chenFirstInvariant_eq_subspace_top,
    subspaceChenFirstInvariant_of_hasSectionalCurvatureAt cov hκ htop, finrank_top]

end MetricCompatible

/-! ### 4. Concrete benchmarks on `EuclideanSpace ℝ (Fin 3)` and the round `3`-sphere -/

section Benchmarks

/-- **Flat `3`-space benchmark.** At every point `x : EuclideanSpace ℝ (Fin 3)`, the full tangent
space has dimension `3`, minimum `2`-plane sectional curvature `0`, Chen scalar curvature `0`, and
first Chen invariant `0`. -/
theorem chenFirstInvariant_euclideanSpace_three (x : EuclideanSpace ℝ (Fin 3)) :
    let cov := leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
    let hcov := isMetricCompatible_leviCivitaConnection (M := EuclideanSpace ℝ (Fin 3))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    Module.finrank ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) = 3 ∧
      chenScalarCurvature cov x ⊤ = 0 ∧ minPlaneSectionalCurvature cov hcov x ⊤ = 0 ∧
      chenFirstInvariant cov hcov x = 0 := by
  intro cov hcov
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) = 3 := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
  have hflat : cov.HasSectionalCurvatureAt hcov x 0 :=
    (cov.hasConstantSectionalCurvature_zero_of_curvatureTensor_eq_zero hcov
      TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space).hasSectionalCurvatureAt x
  have htop : 2 ≤ Module.finrank ℝ
      (⊤ : Submodule ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x)) := by
    rw [finrank_top, hdim]; omega
  exact ⟨hdim, by simpa using chenScalarCurvature_of_hasSectionalCurvatureAt cov hflat ⊤,
    minPlaneSectionalCurvature_of_hasSectionalCurvatureAt cov hflat htop,
    by simpa using chenFirstInvariant_of_hasSectionalCurvatureAt cov hflat (by omega)⟩

/-- **Curved `3`-sphere benchmark.** On the round unit `3`-sphere
`sphere (0 : EuclideanSpace ℝ (Fin 4)) 1` (constant sectional curvature `1`), every point `x` has
Chen scalar curvature `τ(⊤) = 3`, minimum `2`-plane sectional curvature `1`, and nonzero first Chen
invariant `δ_{S³}(x) = 2`. -/
theorem chenFirstInvariant_sphere_three (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let cov := leviCivitaConnection (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    let hcov := isMetricCompatible_leviCivitaConnection
      (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (𝓡 3)
    chenScalarCurvature cov x ⊤ = 3 ∧ minPlaneSectionalCurvature cov hcov x ⊤ = 1 ∧
      chenFirstInvariant cov hcov x = 2 := by
  intro _ cov hcov
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 3) x) = 3 := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
  have hsec : cov.HasSectionalCurvatureAt hcov x 1 :=
    (TauCeti.hasConstantSectionalCurvature_sphere
      (E := EuclideanSpace ℝ (Fin 4)) (n := 3)).hasSectionalCurvatureAt x
  have htop : 2 ≤ Module.finrank ℝ (⊤ : Submodule ℝ (TangentSpace (𝓡 3) x)) := by
    rw [finrank_top, hdim]; omega
  refine ⟨?_, minPlaneSectionalCurvature_of_hasSectionalCurvatureAt cov hsec htop, ?_⟩
  · rw [chenScalarCurvature_of_hasSectionalCurvatureAt cov hsec ⊤, finrank_top, hdim]; norm_num
  · rw [chenFirstInvariant_of_hasSectionalCurvatureAt cov hsec (by omega), hdim]; norm_num

end Benchmarks

end PaperLib.CovariantDerivative

end
