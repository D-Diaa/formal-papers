/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Garland Local Link Spectral Gap and $p$-adic Curvature Vanishing

Under standard Lean axioms, this module formalizes H. Garland's local curvature method
(*Ann. of Math.* **97** (1973), Theorems 2.5 and 5.9, Proposition 3.16) for vanishing of real
cohomology on finite-dimensional simplicial cochain complexes and spherical/Bruhat--Tits buildings:
1. Adjoint real cochain complexes $(C^\bullet, d, d^*)$, discrete Hodge Laplacian
   $\Delta_k = d_k^* d_k + d_{k-1} d_{k-1}^*$, harmonic cochains $\mathcal{H}^k = \ker \Delta_k$,
   and the Hodge isomorphism onto $\mathrm{H}^k(C^\bullet, \mathbb{R})$.
2. Garland's codimension-$2$ link localization $\varphi \mapsto (\varphi_\tau)_\tau$, proving link
   spectral gap $\lambda_1 > 1 - 1/(k + 1)$ forces $\kappa_k(\lambda_1) = (k + 1)\lambda_1 - k > 0$,
   $\kappa_k(\lambda_1)\|\varphi\|^2 \le \|d_k \varphi\|^2$ on $\ker d_{k-1}^*$, and
   $\mathcal{H}^k = 0$.
3. The Feit--Higman / Garland spectral gap $\lambda_1 = 1 - \sqrt{q}/(q + 1)$ on any finite
   projective plane of order $q \ge 1$, $\lambda_1(q) > 1/2$ for $q \ge 2$, and the sharp threshold
   $(k + 1)\lambda_1(q) > k \iff q \ge k^2 + 2k - 1$.
4. Desarguesian planes $\mathrm{PG}(2, F)$ ($q = 2, 3, 5, 7$), $\Delta^2$, the $q = 1$ thin
   $6$-cycle ($\lambda_1 = 1/2$), and $S^1$ with $\mathrm{H}^1(S^1, \mathbb{R}) \simeq \mathbb{R}$.

## Main definitions

- `GarlandCochainComplex`, `IsAdjointCochainComplex`, `coclosedSubspace`, `coboundarySubspace`,
  `coexactSubspace`, `coboundaryInCoclosed`, `hodgeLaplacian`, `harmonicSubspace`,
  `dirichletEnergy`, `harmonicToCohomology`, `HasHodgeCoboundarySplitting`,
  `harmonicCohomologyEquiv`.
- `GarlandLinkOperator`, `IsGarlandLinkDecomposition`, `HasLinkSpectralGap`,
  `garlandCurvatureConst`.
- `IncidencePlane`, `IsProjectivePlaneOfOrder`, `incidenceMarkovOp`, `incidenceLinkLaplacian`,
  `incidenceMeanProj`, `projectivePlaneSpectralGap`.
- `PG2Point`, `desarguesianPlane`, `fanoProjectivePlane`, `ternaryProjectivePlane`,
  `quinaryProjectivePlane`, `septenaryProjectivePlane`, `thinHexagonPlane`, `thinHexagonEigenmode`,
  `filledTriangleComplex`, `filledTriangleLinks`, `hollowCircleComplex`,
  `hollowCircleHarmonicForm`, `circleCohomologyEquivReal`.

## Main results

- `dAdj_comp_dAdj_eq_zero`, `coboundary_le_coclosed`, `hodgeLaplacian_zero`, `hodgeLaplacian_succ`,
  `mem_harmonicSubspace_iff`, `dirichletEnergy_eq_of_hodgeLaplacian_eq`, `dirichletEnergy_succ`,
  `dirichletEnergy_zero`, `dirichletEnergy_nonneg`, `hodgeLaplacian_selfAdjoint`,
  `mem_harmonicSubspace_succ_iff`, `mem_harmonicSubspace_iff_dirichletEnergy_eq_zero`,
  `inner_coboundary_coexact_eq_zero`, `harmonicToCohomology_injective`,
  `subsingleton_cohomology_of_harmonic_bot`.
- `garlandCurvatureConst_zero`, `garlandCurvatureConst_pos_iff`,
  `garland_local_link_sum_lower_bound`, `garland_fundamental_inequality`,
  `garland_harmonic_vanishing`, `garland_cohomology_vanishing`.
- `projectivePlaneSpectralGap_one`, `line_sum_sq_identity`, `point_sum_sq_identity`,
  `incidenceLinkLaplacian_spectral_gap`, `projectivePlaneSpectralGap_gt_half`,
  `projectivePlane_higher_degree_garland_iff`.
- `isProjectivePlaneOfOrder_desarguesianPlane`, `ground_projective_planes_card`,
  `ground_projective_planes_spectral_gap`, `thinHexagon_sharpness_at_q_one`,
  `filledTriangle_garland_vanishing`, `hollowCircle_nonvanishing_h1`.

## References

* [H. Garland, *$p$-adic curvature and the cohomology of discrete subgroups of $p$-adic groups*],
  Ann. of Math. (2) **97** (1973), 375--423, Theorems 2.5 and 5.9, Proposition 3.16.
* [A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of
  Reductive Groups*], 2nd ed., AMS, 2000, Ch. XI.
-/

public section
noncomputable section
open scoped BigOperators

namespace PaperLib.NumberTheory.Iwasawa.GarlandCuspidalVanishing.CurvatureSpectralGap

/-! ### 1. Adjoint Real Cochain Complexes and Discrete Hodge Decomposition -/

/-- Graded real inner-product cochain complex $(C^\bullet, d, d^*)$
(`\label{def:gcv-csg-hodge}`). -/
structure GarlandCochainComplex (C : ℕ → Type*)
    [∀ q, NormedAddCommGroup (C q)] [∀ q, InnerProductSpace ℝ (C q)] where
  /-- Simplicial coboundary operator $d_q : C^q \to_{\mathbb{R}} C^{q+1}$. -/
  d : ∀ q : ℕ, C q →ₗ[ℝ] C (q + 1)
  /-- Formal adjoint codifferential $d_q^* : C^{q+1} \to_{\mathbb{R}} C^q$. -/
  dAdj : ∀ q : ℕ, C (q + 1) →ₗ[ℝ] C q

section HodgeTheory
variable {C : ℕ → Type*} [∀ q, NormedAddCommGroup (C q)] [∀ q, InnerProductSpace ℝ (C q)]

/-- Coherence predicate $d_{q+1} \circ d_q = 0$ and $\langle d_q x, y \rangle = \langle x, d_q^* y
\rangle$ (`\label{def:gcv-csg-hodge}`). -/
def IsAdjointCochainComplex (K : GarlandCochainComplex C) : Prop :=
  (∀ (q : ℕ) (x : C q), K.d (q + 1) (K.d q x) = 0) ∧
    (∀ (q : ℕ) (x : C q) (y : C (q + 1)), inner ℝ (K.d q x) y = inner ℝ x (K.dAdj q y))

/-- Equivalence characterization of `IsAdjointCochainComplex` (`\label{def:gcv-csg-hodge}`). -/
theorem isAdjointCochainComplex_iff (K : GarlandCochainComplex C) :
    IsAdjointCochainComplex K ↔
      (∀ (q : ℕ) (x : C q), K.d (q + 1) (K.d q x) = 0) ∧
        (∀ (q : ℕ) (x : C q) (y : C (q + 1)), inner ℝ (K.d q x) y = inner ℝ x (K.dAdj q y)) :=
  Iff.rfl

private theorem real_eq_zero_of_inner_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : E} (h : inner ℝ v v = 0) : v = 0 :=
  norm_eq_zero.mp (sq_eq_zero_iff.mp ((real_inner_self_eq_norm_sq v).symm.trans h))

/-- Adjointness and $d^2 = 0$ force $d_q^*(d_{q+1}^* z) = 0$ (`\label{thm:gcv-csg-hodge}`). -/
theorem dAdj_comp_dAdj_eq_zero {K : GarlandCochainComplex C} (hK : IsAdjointCochainComplex K)
    (q : ℕ) (z : C (q + 2)) : K.dAdj q (K.dAdj (q + 1) z) = 0 := by
  obtain ⟨hdd, hadj⟩ := (isAdjointCochainComplex_iff K).mp hK
  apply real_eq_zero_of_inner_self
  rw [← hadj q _ (K.dAdj (q + 1) z), ← hadj (q + 1) _ z, hdd q _, inner_zero_left]

/-- Subspace $Z^k = \ker d_k \le C^k$ of cocycles (`\label{def:gcv-csg-hodge}`). -/
def coclosedSubspace (K : GarlandCochainComplex C) (k : ℕ) : Submodule ℝ (C k) :=
  LinearMap.ker (K.d k)
/-- Subspace $B^k \le C^k$ of coboundaries (`\label{def:gcv-csg-hodge}`). -/
def coboundarySubspace (K : GarlandCochainComplex C) : ∀ k : ℕ, Submodule ℝ (C k)
  | 0 => ⊥ | n + 1 => LinearMap.range (K.d n)
/-- Subspace $\ker d_{k-1}^* \le C^k$ of coclosed cochains (`\label{def:gcv-csg-hodge}`). -/
def coexactSubspace (K : GarlandCochainComplex C) : ∀ k : ℕ, Submodule ℝ (C k)
  | 0 => ⊤ | n + 1 => LinearMap.ker (K.dAdj n)
/-- Submodule $B^k \cap Z^k \le Z^k$ cutting out $\mathrm{H}^k$ (`\label{def:gcv-csg-hodge}`). -/
def coboundaryInCoclosed (K : GarlandCochainComplex C) (k : ℕ) :
    Submodule ℝ ↥(coclosedSubspace K k) :=
  (coboundarySubspace K k).comap (coclosedSubspace K k).subtype

/-- Every coboundary is a cocycle: $B^k \le Z^k$ (`\label{thm:gcv-csg-hodge}`). -/
theorem coboundary_le_coclosed {K : GarlandCochainComplex C} (hK : IsAdjointCochainComplex K)
    (k : ℕ) : coboundarySubspace K k ≤ coclosedSubspace K k := by
  cases k with
  | zero => exact bot_le
  | succ n =>
    rintro _ ⟨x, rfl⟩
    exact ((isAdjointCochainComplex_iff K).mp hK).1 n x

/-- Discrete Hodge Laplacian $\Delta_k : C^k \to_{\mathbb{R}} C^k$ (`\label{def:gcv-csg-hodge}`). -/
def hodgeLaplacian (K : GarlandCochainComplex C) : ∀ k : ℕ, C k →ₗ[ℝ] C k
  | 0 => (K.dAdj 0).comp (K.d 0)
  | n + 1 => (K.dAdj (n + 1)).comp (K.d (n + 1)) + (K.d n).comp (K.dAdj n)
/-- Harmonic $k$-cochain space $\mathcal{H}^k = \ker \Delta_k$ (`\label{def:gcv-csg-hodge}`). -/
def harmonicSubspace (K : GarlandCochainComplex C) (k : ℕ) : Submodule ℝ (C k) :=
  LinearMap.ker (hodgeLaplacian K k)
/-- Hodge--Dirichlet energy $\mathcal{E}_k(\varphi)$ (`\label{def:gcv-csg-hodge}`). -/
def dirichletEnergy (K : GarlandCochainComplex C) (k : ℕ) (φ : C k) : ℝ :=
  inner ℝ (hodgeLaplacian K k φ) φ

/-- Degree-$0$ action $\Delta_0 \varphi = d_0^*(d_0 \varphi)$ (`\label{thm:gcv-csg-hodge}`). -/
@[simp] theorem hodgeLaplacian_zero (K : GarlandCochainComplex C) (φ : C 0) :
    hodgeLaplacian K 0 φ = K.dAdj 0 (K.d 0 φ) := by rfl
/-- Positive-degree action $\Delta_{n+1}\varphi = d_{n+1}^*(d_{n+1}\varphi) + d_n(d_n^*\varphi)$
(`\label{thm:gcv-csg-hodge}`). -/
@[simp] theorem hodgeLaplacian_succ (K : GarlandCochainComplex C) (n : ℕ) (φ : C (n + 1)) :
    hodgeLaplacian K (n + 1) φ = K.dAdj (n + 1) (K.d (n + 1) φ) + K.d n (K.dAdj n φ) := by rfl
/-- Harmonic membership $\varphi \in \mathcal{H}^k \iff \Delta_k \varphi = 0$
(`\label{thm:gcv-csg-hodge}`). -/
@[simp] theorem mem_harmonicSubspace_iff (K : GarlandCochainComplex C) (k : ℕ) (φ : C k) :
    φ ∈ harmonicSubspace K k ↔ hodgeLaplacian K k φ = 0 := by rfl
/-- Rewriting `dirichletEnergy` from $\Delta_k \varphi = v$ (`\label{thm:gcv-csg-hodge}`). -/
theorem dirichletEnergy_eq_of_hodgeLaplacian_eq {K : GarlandCochainComplex C} {k : ℕ} {φ v : C k}
    (h : hodgeLaplacian K k φ = v) : dirichletEnergy K k φ = inner ℝ v φ := by
  rw [dirichletEnergy, h]
/-- Positive-degree energy $\mathcal{E}_{n+1}(\varphi) = \|d_{n+1}\varphi\|^2 + \|d_n^*\varphi\|^2$
(`\label{thm:gcv-csg-hodge}`). -/
theorem dirichletEnergy_succ {K : GarlandCochainComplex C} (hK : IsAdjointCochainComplex K)
    (n : ℕ) (φ : C (n + 1)) :
    dirichletEnergy K (n + 1) φ = ‖K.d (n + 1) φ‖ ^ 2 + ‖K.dAdj n φ‖ ^ 2 := by
  obtain ⟨_, hadj⟩ := (isAdjointCochainComplex_iff K).mp hK
  rw [dirichletEnergy, hodgeLaplacian_succ, inner_add_left,
    real_inner_comm _ (K.dAdj (n + 1) (K.d (n + 1) φ)), ← hadj (n + 1) φ (K.d (n + 1) φ),
    hadj n (K.dAdj n φ) φ, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
/-- Degree-$0$ energy $\mathcal{E}_0(\varphi) = \|d_0 \varphi\|^2$ (`\label{thm:gcv-csg-hodge}`). -/
theorem dirichletEnergy_zero {K : GarlandCochainComplex C} (hK : IsAdjointCochainComplex K)
    (φ : C 0) : dirichletEnergy K 0 φ = ‖K.d 0 φ‖ ^ 2 := by
  obtain ⟨_, hadj⟩ := (isAdjointCochainComplex_iff K).mp hK
  rw [dirichletEnergy, hodgeLaplacian_zero, real_inner_comm _ (K.dAdj 0 (K.d 0 φ)),
    ← hadj 0 φ (K.d 0 φ), real_inner_self_eq_norm_sq]
/-- Nonnegativity of the Hodge--Dirichlet energy (`\label{thm:gcv-csg-hodge}`). -/
theorem dirichletEnergy_nonneg {K : GarlandCochainComplex C} (hK : IsAdjointCochainComplex K)
    (k : ℕ) (φ : C k) : 0 ≤ dirichletEnergy K k φ := by
  cases k with
  | zero => exact (dirichletEnergy_zero hK φ).symm ▸ sq_nonneg _
  | succ n => exact (dirichletEnergy_succ hK n φ).symm ▸ add_nonneg (sq_nonneg _) (sq_nonneg _)
/-- Formal self-adjointness of `hodgeLaplacian` (`\label{thm:gcv-csg-hodge}`). -/
theorem hodgeLaplacian_selfAdjoint {K : GarlandCochainComplex C} (hK : IsAdjointCochainComplex K)
    (k : ℕ) (φ ψ : C k) : inner ℝ (hodgeLaplacian K k φ) ψ = inner ℝ φ (hodgeLaplacian K k ψ) := by
  obtain ⟨_, hadj⟩ := (isAdjointCochainComplex_iff K).mp hK
  cases k with
  | zero =>
    rw [hodgeLaplacian_zero, hodgeLaplacian_zero, real_inner_comm ψ _, ← hadj 0 ψ (K.d 0 φ),
      real_inner_comm (K.d 0 φ) (K.d 0 ψ), hadj 0 φ (K.d 0 ψ)]
  | succ n =>
    rw [hodgeLaplacian_succ, hodgeLaplacian_succ, inner_add_left, inner_add_right,
      real_inner_comm ψ (K.dAdj (n + 1) (K.d (n + 1) φ)), ← hadj (n + 1) ψ (K.d (n + 1) φ),
      real_inner_comm (K.d (n + 1) φ) (K.d (n + 1) ψ), hadj (n + 1) φ (K.d (n + 1) ψ),
      hadj n (K.dAdj n φ) ψ, real_inner_comm (K.dAdj n ψ) (K.dAdj n φ), ← hadj n (K.dAdj n ψ) φ,
      real_inner_comm φ (K.d n (K.dAdj n ψ))]
/-- Positive-degree harmonic criterion $\Delta_{n+1}\varphi = 0 \iff d_{n+1}\varphi = 0 \wedge
d_n^* \varphi = 0$ (`\label{thm:gcv-csg-hodge}`). -/
theorem mem_harmonicSubspace_succ_iff {K : GarlandCochainComplex C} (hK : IsAdjointCochainComplex K)
    (n : ℕ) (φ : C (n + 1)) :
    φ ∈ harmonicSubspace K (n + 1) ↔ K.d (n + 1) φ = 0 ∧ K.dAdj n φ = 0 := by
  refine ⟨fun hφ ↦ ?_, fun ⟨hd, hdAdj⟩ ↦ ?_⟩
  · have hE0 : dirichletEnergy K (n + 1) φ = 0 :=
      (dirichletEnergy_eq_of_hodgeLaplacian_eq hφ).trans (inner_zero_left _)
    rw [dirichletEnergy_succ hK] at hE0
    have h1 := sq_nonneg ‖K.d (n + 1) φ‖
    have h2 := sq_nonneg ‖K.dAdj n φ‖
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)),
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))⟩
  · rw [mem_harmonicSubspace_iff, hodgeLaplacian_succ, hd, hdAdj, map_zero, map_zero, add_zero]
private theorem mem_harmonicSubspace_zero_iff {K : GarlandCochainComplex C}
    (hK : IsAdjointCochainComplex K) (φ : C 0) : φ ∈ harmonicSubspace K 0 ↔ K.d 0 φ = 0 := by
  refine ⟨fun hφ ↦ ?_, fun hd ↦ by rw [mem_harmonicSubspace_iff, hodgeLaplacian_zero, hd, map_zero]⟩
  have hE0 := (dirichletEnergy_eq_of_hodgeLaplacian_eq hφ).trans (inner_zero_left _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((dirichletEnergy_zero hK φ).symm.trans hE0))
/-- Energy vanishing characterization $\varphi \in \mathcal{H}^k \iff \mathcal{E}_k(\varphi) = 0$
(`\label{thm:gcv-csg-hodge}`). -/
theorem mem_harmonicSubspace_iff_dirichletEnergy_eq_zero {K : GarlandCochainComplex C}
    (hK : IsAdjointCochainComplex K) (k : ℕ) (φ : C k) :
    φ ∈ harmonicSubspace K k ↔ dirichletEnergy K k φ = 0 := by
  refine ⟨fun hφ ↦ (dirichletEnergy_eq_of_hodgeLaplacian_eq hφ).trans (inner_zero_left _),
    fun hE0 ↦ ?_⟩
  cases k with
  | zero =>
    rw [dirichletEnergy_zero hK] at hE0
    exact (mem_harmonicSubspace_zero_iff hK φ).mpr (norm_eq_zero.mp (sq_eq_zero_iff.mp hE0))
  | succ n =>
    rw [dirichletEnergy_succ hK] at hE0
    have h1 := sq_nonneg ‖K.d (n + 1) φ‖
    have h2 := sq_nonneg ‖K.dAdj n φ‖
    exact (mem_harmonicSubspace_succ_iff hK n φ).mpr
      ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)),
       norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))⟩
private theorem harmonicSubspace_le_coclosed {K : GarlandCochainComplex C}
    (hK : IsAdjointCochainComplex K) : ∀ k : ℕ, harmonicSubspace K k ≤ coclosedSubspace K k
  | 0 => fun φ hφ ↦ (mem_harmonicSubspace_zero_iff hK φ).mp hφ
  | n + 1 => fun φ hφ ↦ ((mem_harmonicSubspace_succ_iff hK n φ).mp hφ).1
private theorem harmonicSubspace_le_coexact {K : GarlandCochainComplex C}
    (hK : IsAdjointCochainComplex K) : ∀ k : ℕ, harmonicSubspace K k ≤ coexactSubspace K k
  | 0 => le_top
  | n + 1 => fun φ hφ ↦ ((mem_harmonicSubspace_succ_iff hK n φ).mp hφ).2
/-- Orthogonality of coboundaries $B^k$ and $\ker d_{k-1}^*$ (`\label{thm:gcv-csg-hodge}`). -/
theorem inner_coboundary_coexact_eq_zero {K : GarlandCochainComplex C}
    (hK : IsAdjointCochainComplex K) (k : ℕ) {ψ φ : C k}
    (hψ : ψ ∈ coboundarySubspace K k) (hφ : φ ∈ coexactSubspace K k) : inner ℝ ψ φ = 0 := by
  cases k with
  | zero =>
    rw [coboundarySubspace, Submodule.mem_bot] at hψ
    rw [hψ, inner_zero_left]
  | succ n =>
    obtain ⟨x, rfl⟩ := hψ
    have hker : K.dAdj n φ = 0 := hφ
    rw [((isAdjointCochainComplex_iff K).mp hK).2 n x φ, hker, inner_zero_right]
/-- Canonical map $\mathcal{H}^k \to_{\mathbb{R}} \mathrm{H}^k$ (`\label{def:gcv-csg-hodge}`). -/
def harmonicToCohomology {K : GarlandCochainComplex C} (hK : IsAdjointCochainComplex K) (k : ℕ) :
    ↥(harmonicSubspace K k) →ₗ[ℝ] ↥(coclosedSubspace K k) ⧸ coboundaryInCoclosed K k :=
  (coboundaryInCoclosed K k).mkQ.comp (Submodule.inclusion (harmonicSubspace_le_coclosed hK k))
/-- Injectivity of `harmonicToCohomology` (`\label{thm:gcv-csg-hodge}`). -/
theorem harmonicToCohomology_injective {K : GarlandCochainComplex C}
    (hK : IsAdjointCochainComplex K) (k : ℕ) : Function.Injective (harmonicToCohomology hK k) := by
  intro u₁ u₂ heq
  have hdiff : harmonicToCohomology hK k (u₁ - u₂) = 0 := by rw [map_sub, heq, sub_self]
  dsimp only [harmonicToCohomology, LinearMap.comp_apply, Submodule.mkQ_apply] at hdiff
  rw [Submodule.Quotient.mk_eq_zero, coboundaryInCoclosed, Submodule.mem_comap] at hdiff
  exact sub_eq_zero.mp (Subtype.ext (real_eq_zero_of_inner_self
    (inner_coboundary_coexact_eq_zero hK k hdiff (harmonicSubspace_le_coexact hK k (u₁ - u₂).2))))
/-- Orthogonal coboundary splitting $Z^k = B^k + (Z^k \cap \ker d_{k-1}^*)$
(`\label{def:gcv-csg-hodge}`). -/
def HasHodgeCoboundarySplitting (K : GarlandCochainComplex C) (k : ℕ) : Prop :=
  ∀ z ∈ coclosedSubspace K k, ∃ b ∈ coboundarySubspace K k, z - b ∈ coexactSubspace K k
/-- **Discrete Hodge Isomorphism**: $\mathcal{H}^k \simeq_{\mathbb{R}}
\mathrm{H}^k(C^\bullet, \mathbb{R})$ (`\label{def:gcv-csg-hodge}`). -/
def harmonicCohomologyEquiv {K : GarlandCochainComplex C} (hK : IsAdjointCochainComplex K) {k : ℕ}
    (hSplit : HasHodgeCoboundarySplitting K k) :
    ↥(harmonicSubspace K k) ≃ₗ[ℝ] ↥(coclosedSubspace K k) ⧸ coboundaryInCoclosed K k :=
  LinearEquiv.ofBijective (harmonicToCohomology hK k) ⟨harmonicToCohomology_injective hK k, by
    intro qclass
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ qclass
    obtain ⟨b, hb, hcoex⟩ := hSplit z hz
    have hdiff_cocl : z - b ∈ coclosedSubspace K k :=
      (coclosedSubspace K k).sub_mem hz (coboundary_le_coclosed hK k hb)
    have hdiff_harm : z - b ∈ harmonicSubspace K k := by
      cases k with
      | zero => exact (mem_harmonicSubspace_zero_iff hK (z - b)).mpr hdiff_cocl
      | succ n => exact (mem_harmonicSubspace_succ_iff hK n (z - b)).mpr ⟨hdiff_cocl, hcoex⟩
    refine ⟨⟨z - b, hdiff_harm⟩, ?_⟩
    dsimp only [harmonicToCohomology, LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq, coboundaryInCoclosed, Submodule.mem_comap]
    change (z - b) - z ∈ coboundarySubspace K k
    rw [show (z - b) - z = -b by abel]
    exact (coboundarySubspace K k).neg_mem hb⟩
/-- Vanishing of $\mathcal{H}^k$ forces $\mathrm{H}^k(C^\bullet, \mathbb{R}) = 0$
(`\label{thm:gcv-csg-hodge}`). -/
theorem subsingleton_cohomology_of_harmonic_bot {K : GarlandCochainComplex C}
    (hK : IsAdjointCochainComplex K) {k : ℕ} (hSplit : HasHodgeCoboundarySplitting K k)
    (hBot : harmonicSubspace K k = ⊥) :
    Subsingleton (↥(coclosedSubspace K k) ⧸ coboundaryInCoclosed K k) := by
  let e := harmonicCohomologyEquiv hK hSplit
  refine ⟨fun x y ↦ e.symm.injective (Subtype.ext ?_)⟩
  have hx : (e.symm x).1 ∈ (⊥ : Submodule ℝ (C k)) := hBot ▸ (e.symm x).2
  have hy : (e.symm y).1 ∈ (⊥ : Submodule ℝ (C k)) := hBot ▸ (e.symm y).2
  rw [Submodule.mem_bot] at hx hy
  exact hx.trans hy.symm
end HodgeTheory

/-! ### 2. Garland's Local Link Localization and Fundamental Curvature Vanishing -/

/-- Codimension-$2$ link restriction, normalized link Laplacian, and local mean projection
(`\label{def:gcv-csg-garland}`). -/
structure GarlandLinkOperator (Idx : Type*) (CK : Type*)
    [NormedAddCommGroup CK] [InnerProductSpace ℝ CK]
    (L : Idx → Type*) [∀ τ, NormedAddCommGroup (L τ)] [∀ τ, InnerProductSpace ℝ (L τ)] where
  /-- Restriction $\varphi \mapsto \varphi_\tau$ to the link of codimension-$2$ simplex $\tau$. -/
  resLink : ∀ τ : Idx, CK →ₗ[ℝ] L τ
  /-- Normalized random-walk link Laplacian $\Delta_\tau^+ : L_\tau \to_{\mathbb{R}} L_\tau$. -/
  linkLap : ∀ τ : Idx, L τ →ₗ[ℝ] L τ
  /-- Orthogonal projection $P_\tau^0$ onto locally constant cochains on $\mathrm{lk}(\tau)$. -/
  linkMeanProj : ∀ τ : Idx, L τ →ₗ[ℝ] L τ

section GarlandLocalization
variable {Idx : Type*} [Fintype Idx] {C : ℕ → Type*}
  [∀ q, NormedAddCommGroup (C q)] [∀ q, InnerProductSpace ℝ (C q)]
  {L : Idx → Type*} [∀ τ, NormedAddCommGroup (L τ)] [∀ τ, InnerProductSpace ℝ (L τ)]

/-- Garland's local-to-global link decomposition at degree $k$ (`\label{def:gcv-csg-garland}`). -/
def IsGarlandLinkDecomposition (K : GarlandCochainComplex C) (k : ℕ)
    (G : GarlandLinkOperator Idx (C k) L) : Prop :=
  (∀ φ : C k, (∑ τ : Idx, ‖G.resLink τ φ‖ ^ 2) = ((k : ℝ) + 1) * ‖φ‖ ^ 2) ∧
    (∀ φ ∈ coexactSubspace K k, ∀ τ : Idx, G.linkMeanProj τ (G.resLink τ φ) = 0) ∧
    (∀ φ ∈ coexactSubspace K k, ‖K.d k φ‖ ^ 2 =
      (∑ τ : Idx, inner ℝ (G.linkLap τ (G.resLink τ φ)) (G.resLink τ φ)) - (k : ℝ) * ‖φ‖ ^ 2)

/-- Equivalence characterization of `IsGarlandLinkDecomposition` (`\label{def:gcv-csg-garland}`). -/
theorem isGarlandLinkDecomposition_iff (K : GarlandCochainComplex C) (k : ℕ)
    (G : GarlandLinkOperator Idx (C k) L) :
    IsGarlandLinkDecomposition K k G ↔
      (∀ φ : C k, (∑ τ : Idx, ‖G.resLink τ φ‖ ^ 2) = ((k : ℝ) + 1) * ‖φ‖ ^ 2) ∧
        (∀ φ ∈ coexactSubspace K k, ∀ τ : Idx, G.linkMeanProj τ (G.resLink τ φ) = 0) ∧
        (∀ φ ∈ coexactSubspace K k, ‖K.d k φ‖ ^ 2 =
          (∑ τ : Idx, inner ℝ (G.linkLap τ (G.resLink τ φ)) (G.resLink τ φ)) -
            (k : ℝ) * ‖φ‖ ^ 2) := Iff.rfl
end GarlandLocalization

/-- Uniform spectral gap `gap` on mean-zero link cochains (`\label{def:gcv-csg-garland}`). -/
def HasLinkSpectralGap {Idx : Type*} {CK : Type*} [NormedAddCommGroup CK] [InnerProductSpace ℝ CK]
    {L : Idx → Type*} [∀ τ, NormedAddCommGroup (L τ)] [∀ τ, InnerProductSpace ℝ (L τ)]
    (G : GarlandLinkOperator Idx CK L) (gap : ℝ) : Prop :=
  ∀ (τ : Idx) (u : L τ), G.linkMeanProj τ u = 0 → gap * ‖u‖ ^ 2 ≤ inner ℝ (G.linkLap τ u) u
/-- Equivalence characterization of `HasLinkSpectralGap` (`\label{def:gcv-csg-garland}`). -/
theorem hasLinkSpectralGap_iff {Idx : Type*} {CK : Type*} [NormedAddCommGroup CK]
    [InnerProductSpace ℝ CK] {L : Idx → Type*} [∀ τ, NormedAddCommGroup (L τ)]
    [∀ τ, InnerProductSpace ℝ (L τ)] (G : GarlandLinkOperator Idx CK L) (gap : ℝ) :
    HasLinkSpectralGap G gap ↔
      ∀ (τ : Idx) (u : L τ), G.linkMeanProj τ u = 0 →
        gap * ‖u‖ ^ 2 ≤ inner ℝ (G.linkLap τ u) u := Iff.rfl
/-- Garland curvature scalar $\kappa_k(\lambda_1) = (k + 1)\lambda_1 - k$
(`\label{def:gcv-csg-garland}`). -/
def garlandCurvatureConst (k : ℕ) (gap : ℝ) : ℝ := ((k : ℝ) + 1) * gap - (k : ℝ)
/-- Degree-$0$ identity $\kappa_0(\lambda_1) = \lambda_1$ (`\label{thm:gcv-csg-garland}`). -/
@[simp] theorem garlandCurvatureConst_zero (gap : ℝ) : garlandCurvatureConst 0 gap = gap := by
  simp [garlandCurvatureConst]
/-- Positivity criterion $0 < \kappa_k(\lambda_1) \iff 1 - 1/(k + 1) < \lambda_1$
(`\label{thm:gcv-csg-garland}`). -/
theorem garlandCurvatureConst_pos_iff (k : ℕ) (gap : ℝ) :
    0 < garlandCurvatureConst k gap ↔ 1 - 1 / ((k : ℝ) + 1) < gap := by
  dsimp only [garlandCurvatureConst]
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1 : 1 - 1 / ((k : ℝ) + 1) = (k : ℝ) / ((k : ℝ) + 1) := by
    field_simp
    ring
  rw [h1, div_lt_iff₀ hk1, mul_comm gap ((k : ℝ) + 1)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
section GarlandTheorems
variable {Idx : Type*} [Fintype Idx] {C : ℕ → Type*}
  [∀ q, NormedAddCommGroup (C q)] [∀ q, InnerProductSpace ℝ (C q)]
  {L : Idx → Type*} [∀ τ, NormedAddCommGroup (L τ)] [∀ τ, InnerProductSpace ℝ (L τ)]
/-- Lower bound $\sum_\tau \langle \Delta_\tau^+ \varphi_\tau, \varphi_\tau \rangle \ge
(k + 1)\lambda_1 \|\varphi\|^2$ on $\ker d_{k-1}^*$ (`\label{thm:gcv-csg-garland}`). -/
theorem garland_local_link_sum_lower_bound {K : GarlandCochainComplex C} {k : ℕ}
    {G : GarlandLinkOperator Idx (C k) L} {gap : ℝ}
    (hDecomp : IsGarlandLinkDecomposition K k G) (hGap : HasLinkSpectralGap G gap)
    {φ : C k} (hφ : φ ∈ coexactSubspace K k) :
    ((k : ℝ) + 1) * gap * ‖φ‖ ^ 2 ≤
      ∑ τ : Idx, inner ℝ (G.linkLap τ (G.resLink τ φ)) (G.resLink τ φ) := by
  obtain ⟨hNorm, hMean0, _⟩ := (isGarlandLinkDecomposition_iff K k G).mp hDecomp
  have hs := Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) ↦
    hGap τ (G.resLink τ φ) (hMean0 φ hφ τ)
  rw [← Finset.mul_sum, hNorm φ] at hs
  linarith
/-- **Garland's Fundamental Curvature Inequality** (Garland 1973, Theorem 2.5)
(`\label{thm:gcv-csg-garland}`). -/
theorem garland_fundamental_inequality {K : GarlandCochainComplex C}
    (hK : IsAdjointCochainComplex K) {k : ℕ} {G : GarlandLinkOperator Idx (C k) L} {gap : ℝ}
    (hDecomp : IsGarlandLinkDecomposition K k G) (hGap : HasLinkSpectralGap G gap)
    {φ : C k} (hφ : φ ∈ coexactSubspace K k) :
    garlandCurvatureConst k gap * ‖φ‖ ^ 2 ≤ ‖K.d k φ‖ ^ 2 ∧
      garlandCurvatureConst k gap * ‖φ‖ ^ 2 ≤ dirichletEnergy K k φ := by
  have hloc := garland_local_link_sum_lower_bound hDecomp hGap hφ
  have hcurv := ((isGarlandLinkDecomposition_iff K k G).mp hDecomp).2.2 φ hφ
  have hd_bound : garlandCurvatureConst k gap * ‖φ‖ ^ 2 ≤ ‖K.d k φ‖ ^ 2 := by
    dsimp only [garlandCurvatureConst]
    linarith
  refine ⟨hd_bound, ?_⟩
  cases k with
  | zero => rwa [dirichletEnergy_zero hK]
  | succ n =>
    rw [dirichletEnergy_succ hK]
    linarith [sq_nonneg ‖K.dAdj n φ‖]
/-- **Garland's Harmonic Vanishing Theorem** (`\label{thm:gcv-csg-garland}`). -/
theorem garland_harmonic_vanishing {K : GarlandCochainComplex C} (hK : IsAdjointCochainComplex K)
    {k : ℕ} {G : GarlandLinkOperator Idx (C k) L} {gap : ℝ}
    (hDecomp : IsGarlandLinkDecomposition K k G) (hGap : HasLinkSpectralGap G gap)
    (hThr : 1 - 1 / ((k : ℝ) + 1) < gap) : harmonicSubspace K k = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro φ hφ
  have hκ_pos : 0 < garlandCurvatureConst k gap := (garlandCurvatureConst_pos_iff k gap).mpr hThr
  have hineq := (garland_fundamental_inequality hK hDecomp hGap
    (harmonicSubspace_le_coexact hK k hφ)).1
  have hcocl : K.d k φ = 0 := harmonicSubspace_le_coclosed hK k hφ
  rw [hcocl, norm_zero, show (0 : ℝ) ^ 2 = 0 by norm_num] at hineq
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hineq hκ_pos) (sq_nonneg _)))
/-- **Garland's Cohomology Vanishing Theorem** (Garland 1973, Theorem 2.5)
(`\label{thm:gcv-csg-garland}`). -/
theorem garland_cohomology_vanishing {K : GarlandCochainComplex C} (hK : IsAdjointCochainComplex K)
    {k : ℕ} (hSplit : HasHodgeCoboundarySplitting K k) {G : GarlandLinkOperator Idx (C k) L}
    {gap : ℝ} (hDecomp : IsGarlandLinkDecomposition K k G) (hGap : HasLinkSpectralGap G gap)
    (hThr : 1 - 1 / ((k : ℝ) + 1) < gap) :
    Subsingleton (↥(coclosedSubspace K k) ⧸ coboundaryInCoclosed K k) ∧
      coclosedSubspace K k ≤ coboundarySubspace K k := by
  have hBot := garland_harmonic_vanishing hK hDecomp hGap hThr
  refine ⟨subsingleton_cohomology_of_harmonic_bot hK hSplit hBot, fun z hz ↦ ?_⟩
  obtain ⟨b, hb, hcoex⟩ := hSplit z hz
  have hzb_cocl : z - b ∈ coclosedSubspace K k :=
    (coclosedSubspace K k).sub_mem hz (coboundary_le_coclosed hK k hb)
  have hzb_harm : z - b ∈ harmonicSubspace K k := by
    cases k with
    | zero => exact (mem_harmonicSubspace_zero_iff hK (z - b)).mpr hzb_cocl
    | succ n => exact (mem_harmonicSubspace_succ_iff hK n (z - b)).mpr ⟨hzb_cocl, hcoex⟩
  rw [hBot, Submodule.mem_bot, sub_eq_zero] at hzb_harm
  rwa [hzb_harm]
end GarlandTheorems

/-! ### 3. Bipartite Incidence Laplacian and Spherical Building Spectral Gap -/

/-- Combinatorial point-line incidence plane of order $q$ (`\label{def:gcv-csg-proj-plane}`). -/
structure IncidencePlane (Pt Ln : Type*) where
  /-- Order $q \ge 1$ of the projective plane (each line has $q + 1$ points). -/
  order : ℕ
  /-- Decidable point-line incidence relation $p \in \ell$. -/
  inc : Pt → Ln → Bool

/-- Axioms of a finite projective plane of order $q \ge 1$ (`\label{def:gcv-csg-proj-plane}`). -/
def IsProjectivePlaneOfOrder {Pt Ln : Type*} [Fintype Pt] [Fintype Ln]
    (P : IncidencePlane Pt Ln) : Prop :=
  1 ≤ P.order ∧
    (Fintype.card Pt = P.order ^ 2 + P.order + 1 ∧
      Fintype.card Ln = P.order ^ 2 + P.order + 1) ∧
    ((∀ p : Pt, (Finset.univ.filter (fun ℓ ↦ P.inc p ℓ = true)).card = P.order + 1) ∧
      (∀ ℓ : Ln, (Finset.univ.filter (fun p ↦ P.inc p ℓ = true)).card = P.order + 1)) ∧
    ((∀ p₁ p₂ : Pt, p₁ ≠ p₂ →
        (Finset.univ.filter (fun ℓ ↦ P.inc p₁ ℓ = true ∧ P.inc p₂ ℓ = true)).card = 1) ∧
      (∀ ℓ₁ ℓ₂ : Ln, ℓ₁ ≠ ℓ₂ →
        (Finset.univ.filter (fun p ↦ P.inc p ℓ₁ = true ∧ P.inc p ℓ₂ = true)).card = 1))

/-- Equivalence characterization of `IsProjectivePlaneOfOrder`
(`\label{def:gcv-csg-proj-plane}`). -/
theorem isProjectivePlaneOfOrder_iff {Pt Ln : Type*} [Fintype Pt] [Fintype Ln]
    (P : IncidencePlane Pt Ln) :
    IsProjectivePlaneOfOrder P ↔
      1 ≤ P.order ∧
        (Fintype.card Pt = P.order ^ 2 + P.order + 1 ∧
          Fintype.card Ln = P.order ^ 2 + P.order + 1) ∧
        ((∀ p : Pt, (Finset.univ.filter (fun ℓ ↦ P.inc p ℓ = true)).card = P.order + 1) ∧
          (∀ ℓ : Ln, (Finset.univ.filter (fun p ↦ P.inc p ℓ = true)).card = P.order + 1)) ∧
        ((∀ p₁ p₂ : Pt, p₁ ≠ p₂ →
            (Finset.univ.filter (fun ℓ ↦ P.inc p₁ ℓ = true ∧ P.inc p₂ ℓ = true)).card = 1) ∧
          (∀ ℓ₁ ℓ₂ : Ln, ℓ₁ ≠ ℓ₂ →
            (Finset.univ.filter (fun p ↦ P.inc p ℓ₁ = true ∧ P.inc p ℓ₂ = true)).card = 1)) :=
  Iff.rfl

private def liftFunLinear {V W : Type*} (F : (V → ℝ) → (W → ℝ))
    (hadd : ∀ f g, F (f + g) = F f + F g) (hsmul : ∀ (c : ℝ) f, F (c • f) = c • F f) :
    EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ W where
  toFun f := WithLp.toLp 2 (F (WithLp.ofLp f))
  map_add' f g := congrArg (WithLp.toLp 2) (hadd (WithLp.ofLp f) (WithLp.ofLp g))
  map_smul' c f := congrArg (WithLp.toLp 2) (hsmul c (WithLp.ofLp f))
private theorem ite_inc_add (b : Bool) (x y : ℝ) :
    (if b = true then x + y else 0) =
      (if b = true then x else 0) + (if b = true then y else 0) := by
  by_cases h : b = true
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, add_zero]
private theorem ite_inc_mul (b : Bool) (c x : ℝ) :
    (if b = true then c * x else 0) = c * (if b = true then x else 0) := by
  by_cases h : b = true
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- Normalized random-walk Markov operator $M_P$ (`\label{def:gcv-csg-proj-plane}`). -/
def incidenceMarkovOp {Pt Ln : Type*} [Fintype Pt] [Fintype Ln] (P : IncidencePlane Pt Ln) :
    EuclideanSpace ℝ (Pt ⊕ Ln) →ₗ[ℝ] EuclideanSpace ℝ (Pt ⊕ Ln) :=
  liftFunLinear
    (fun f ↦ fun
      | Sum.inl p =>
          (1 / ((P.order : ℝ) + 1)) * ∑ ℓ : Ln, if P.inc p ℓ = true then f (.inr ℓ) else 0
      | Sum.inr ℓ =>
          (1 / ((P.order : ℝ) + 1)) * ∑ p : Pt, if P.inc p ℓ = true then f (.inl p) else 0)
    (fun _ _ ↦ funext fun
      | .inl _ => by simp only [Pi.add_apply, ite_inc_add, Finset.sum_add_distrib, mul_add]
      | .inr _ => by simp only [Pi.add_apply, ite_inc_add, Finset.sum_add_distrib, mul_add])
    (fun _ _ ↦ funext fun
      | .inl _ => by simp only [Pi.smul_apply, smul_eq_mul, ite_inc_mul, ← Finset.mul_sum,
          mul_left_comm]
      | .inr _ => by simp only [Pi.smul_apply, smul_eq_mul, ite_inc_mul, ← Finset.mul_sum,
          mul_left_comm])
/-- Normalized bipartite link Laplacian $\Delta_P^+ = I - M_P$
(`\label{def:gcv-csg-proj-plane}`). -/
def incidenceLinkLaplacian {Pt Ln : Type*} [Fintype Pt] [Fintype Ln] (P : IncidencePlane Pt Ln) :
    EuclideanSpace ℝ (Pt ⊕ Ln) →ₗ[ℝ] EuclideanSpace ℝ (Pt ⊕ Ln) :=
  LinearMap.id - incidenceMarkovOp P
/-- Uniform global-average projection $P_0$ (`\label{def:gcv-csg-proj-plane}`). -/
def incidenceMeanProj {Pt Ln : Type*} [Fintype Pt] [Fintype Ln] (_P : IncidencePlane Pt Ln) :
    EuclideanSpace ℝ (Pt ⊕ Ln) →ₗ[ℝ] EuclideanSpace ℝ (Pt ⊕ Ln) :=
  liftFunLinear (fun f _ ↦ (1 / (Fintype.card (Pt ⊕ Ln) : ℝ)) * ∑ w : Pt ⊕ Ln, f w)
    (fun _ _ ↦ funext fun _ ↦ by simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add])
    (fun _ _ ↦ funext fun _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_left_comm])
/-- Spherical building spectral gap $\lambda_1(q) = 1 - \sqrt{q}/(q + 1)$
(`\label{def:gcv-csg-proj-plane}`). -/
def projectivePlaneSpectralGap (q : ℕ) : ℝ := 1 - Real.sqrt (q : ℝ) / ((q : ℝ) + 1)
/-- Thin-building value $\lambda_1(1) = 1/2$ (`\label{thm:gcv-csg-proj-plane}`). -/
@[simp] theorem projectivePlaneSpectralGap_one : projectivePlaneSpectralGap 1 = 1 / 2 := by
  rw [projectivePlaneSpectralGap, Nat.cast_one, Real.sqrt_one]
  norm_num

/-- Second-moment line-sum identity $\sum_\ell (\sum_{p \in \ell} u(p))^2 =
q \sum_p u(p)^2 + (\sum_p u(p))^2$ (`\label{thm:gcv-csg-proj-plane}`). -/
theorem line_sum_sq_identity {Pt Ln : Type*} [Fintype Pt] [Fintype Ln]
    {P : IncidencePlane Pt Ln} (hP : IsProjectivePlaneOfOrder P) (u : Pt → ℝ) :
    (∑ ℓ : Ln, (∑ p : Pt, if P.inc p ℓ = true then u p else 0) ^ 2) =
      (P.order : ℝ) * (∑ p : Pt, u p ^ 2) + (∑ p : Pt, u p) ^ 2 := by
  classical
  obtain ⟨_, _, ⟨hdegP, _⟩, ⟨hjoin, _⟩⟩ := (isProjectivePlaneOfOrder_iff P).mp hP
  have hexpand (ℓ : Ln) : (∑ p : Pt, if P.inc p ℓ = true then u p else 0) ^ 2 =
      ∑ p₁ : Pt, ∑ p₂ : Pt, if P.inc p₁ ℓ = true ∧ P.inc p₂ ℓ = true then u p₁ * u p₂ else 0 := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
    by_cases h1 : P.inc p₁ ℓ = true
    · by_cases h2 : P.inc p₂ ℓ = true
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]
      · rw [ite_eq_left h1, ite_eq_right h2, mul_zero, ite_eq_right (fun h ↦ h2 h.2)]
    · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h ↦ h1 h.1)]
  simp only [hexpand]
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)]
  have hinter (p₁ p₂ : Pt) :
      (∑ ℓ : Ln, if P.inc p₁ ℓ = true ∧ P.inc p₂ ℓ = true then u p₁ * u p₂ else 0) =
        (if p₁ = p₂ then ((P.order : ℝ) + 1) else 1) * (u p₁ * u p₂) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    by_cases hp : p₁ = p₂
    · subst hp
      simp only [↓reduceIte, and_self]
      rw [hdegP p₁, Nat.cast_add, Nat.cast_one]
    · simp only [hp, ↓reduceIte]
      rw [hjoin p₁ p₂ hp, Nat.cast_one]
  simp only [hinter]
  have hsplit_inner (p₁ : Pt) :
      (∑ p₂ : Pt, (if p₁ = p₂ then ((P.order : ℝ) + 1) else 1) * (u p₁ * u p₂)) =
        (P.order : ℝ) * u p₁ ^ 2 + ∑ p₂ : Pt, u p₁ * u p₂ := by
    have hterm (p₂ : Pt) : (if p₁ = p₂ then ((P.order : ℝ) + 1) else 1) * (u p₁ * u p₂) =
        (if p₂ = p₁ then (P.order : ℝ) * u p₁ ^ 2 else 0) + u p₁ * u p₂ := by
      by_cases h : p₁ = p₂
      · subst h
        simp only [↓reduceIte]
        ring
      · simp only [h, Ne.symm h, ↓reduceIte]
        ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [hsplit_inner, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, sq, Finset.sum_mul_sum]

/-- Dual second-moment point-sum identity (`\label{thm:gcv-csg-proj-plane}`). -/
theorem point_sum_sq_identity {Pt Ln : Type*} [Fintype Pt] [Fintype Ln]
    {P : IncidencePlane Pt Ln} (hP : IsProjectivePlaneOfOrder P) (w : Ln → ℝ) :
    (∑ p : Pt, (∑ ℓ : Ln, if P.inc p ℓ = true then w ℓ else 0) ^ 2) =
      (P.order : ℝ) * (∑ ℓ : Ln, w ℓ ^ 2) + (∑ ℓ : Ln, w ℓ) ^ 2 := by
  obtain ⟨hq1, ⟨hcP, hcL⟩, ⟨hdegP, hdegL⟩, ⟨hjoin, hmeet⟩⟩ :=
    (isProjectivePlaneOfOrder_iff P).mp hP
  let Pdual : IncidencePlane Ln Pt := { order := P.order, inc := fun ℓ p ↦ P.inc p ℓ }
  exact line_sum_sq_identity
    ((isProjectivePlaneOfOrder_iff Pdual).mpr ⟨hq1, ⟨hcL, hcP⟩, ⟨hdegL, hdegP⟩, ⟨hmeet, hjoin⟩⟩) w

private theorem shift_mean_zero_sq {α : Type*} [Fintype α] {N μ : ℝ}
    (hcard : (Fintype.card α : ℝ) = N) (g : α → ℝ) (hg0 : (∑ x : α, (g x - μ)) = 0) :
    (∑ x : α, g x ^ 2) = (∑ x : α, (g x - μ) ^ 2) + N * μ ^ 2 := by
  have h1 : ∀ x : α, g x ^ 2 = (g x - μ) ^ 2 + 2 * μ * (g x - μ) + μ ^ 2 := fun _ ↦ by ring
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hg0, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]

/-- **Feit--Higman / Garland Spherical Building Spectral Gap** (Garland 1973, Theorem 5.9)
(`\label{thm:gcv-csg-proj-plane}`). -/
theorem incidenceLinkLaplacian_spectral_gap {Pt Ln : Type*} [Fintype Pt] [Fintype Ln]
    {P : IncidencePlane Pt Ln} (hP : IsProjectivePlaneOfOrder P)
    (f : EuclideanSpace ℝ (Pt ⊕ Ln)) (hf0 : incidenceMeanProj P f = 0) :
    projectivePlaneSpectralGap P.order * ‖f‖ ^ 2 ≤ inner ℝ (incidenceLinkLaplacian P f) f := by
  obtain ⟨hq1, ⟨hcP, hcL⟩, ⟨hdegP, hdegL⟩, _⟩ := (isProjectivePlaneOfOrder_iff P).mp hP
  set q : ℝ := (P.order : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr (by omega : 0 < P.order)
  set N : ℝ := q ^ 2 + q + 1
  have hN_pos : 0 < N := by positivity
  have hcardP : (Fintype.card Pt : ℝ) = N := by
    dsimp only [N, q]
    exact_mod_cast hcP
  have hcardL : (Fintype.card Ln : ℝ) = N := by
    dsimp only [N, q]
    exact_mod_cast hcL
  have hsum_zero : (∑ v : Pt ⊕ Ln, f v) = 0 := by
    have hp_pos : 0 < Fintype.card Pt := hcP ▸ by omega
    have hev0 : incidenceMeanProj P f
        (Sum.inl (Classical.choice (Fintype.card_pos_iff.mp hp_pos))) = 0 :=
      congrArg (fun g : EuclideanSpace ℝ (Pt ⊕ Ln) ↦ g.ofLp _) hf0
    change (1 / (Fintype.card (Pt ⊕ Ln) : ℝ)) * (∑ v : Pt ⊕ Ln, f v) = 0 at hev0
    rw [Fintype.card_sum, Nat.cast_add, hcardP, hcardL, show N + N = 2 * N by ring] at hev0
    exact (mul_eq_zero.mp hev0).resolve_left (one_div_ne_zero (by positivity))
  let u : Pt → ℝ := fun p ↦ f (Sum.inl p)
  let w : Ln → ℝ := fun ℓ ↦ f (Sum.inr ℓ)
  have hsum_split : (∑ p : Pt, u p) + (∑ ℓ : Ln, w ℓ) = 0 :=
    (Fintype.sum_sum_type _).symm.trans hsum_zero
  let μ : ℝ := (∑ p : Pt, u p) / N
  let u₀ : Pt → ℝ := fun p ↦ u p - μ
  let w₀ : Ln → ℝ := fun ℓ ↦ w ℓ - (-μ)
  have hu₀_sum : (∑ p : Pt, u₀ p) = 0 := by
    dsimp only [u₀, μ]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardP]
    field_simp
    ring
  have hw₀_sum : (∑ ℓ : Ln, w₀ ℓ) = 0 := by
    dsimp only [w₀, μ]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardL,
      show (∑ ℓ : Ln, w ℓ) = -(∑ p : Pt, u p) by linarith]
    field_simp
    ring
  have hnorm_f : ‖f‖ ^ 2 = (∑ p : Pt, u₀ p ^ 2) + (∑ ℓ : Ln, w₀ ℓ ^ 2) + 2 * N * μ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
    change (∑ p : Pt, u p ^ 2) + (∑ ℓ : Ln, w ℓ ^ 2) = _
    rw [shift_mean_zero_sq hcardP u hu₀_sum, shift_mean_zero_sq hcardL w hw₀_sum]
    ring
  have hinner_M : inner ℝ (incidenceMarkovOp P f) f =
      (2 / (q + 1)) * ∑ p : Pt, u p * (∑ ℓ : Ln, if P.inc p ℓ = true then w ℓ else 0) := by
    rw [PiLp.inner_apply, Fintype.sum_sum_type]
    have hpt : (∑ p : Pt, inner ℝ (incidenceMarkovOp P f (Sum.inl p)) (f (Sum.inl p))) =
        (1 / (q + 1)) * ∑ p : Pt, u p * (∑ ℓ : Ln, if P.inc p ℓ = true then w ℓ else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change u p * ((1 / (q + 1)) * ∑ ℓ : Ln, if P.inc p ℓ = true then w ℓ else 0) = _
      ring
    have hln : (∑ ℓ : Ln, inner ℝ (incidenceMarkovOp P f (Sum.inr ℓ)) (f (Sum.inr ℓ))) =
        (1 / (q + 1)) * ∑ p : Pt, u p * (∑ ℓ : Ln, if P.inc p ℓ = true then w ℓ else 0) := by
      have h1 : (∑ ℓ : Ln, inner ℝ (incidenceMarkovOp P f (Sum.inr ℓ)) (f (Sum.inr ℓ))) =
          (1 / (q + 1)) * ∑ ℓ : Ln, ∑ p : Pt, if P.inc p ℓ = true then w ℓ * u p else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        change w ℓ * ((1 / (q + 1)) * ∑ p : Pt, if P.inc p ℓ = true then u p else 0) = _
        simp only [ite_inc_mul (P.inc _ ℓ) (w ℓ), ← Finset.mul_sum]
        ring
      rw [h1, Finset.sum_comm]
      refine congrArg _ (Finset.sum_congr rfl fun p _ ↦ ?_)
      simp only [mul_comm (w _) (u p), ite_inc_mul (P.inc p _) (u p), ← Finset.mul_sum]
    rw [hpt, hln]
    ring
  have hdegP_sum (p : Pt) : (∑ ℓ : Ln, if P.inc p ℓ = true then (1 : ℝ) else 0) = q + 1 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hdegP p, Nat.cast_add,
      Nat.cast_one]
  have hdegL_sum (ℓ : Ln) : (∑ p : Pt, if P.inc p ℓ = true then (1 : ℝ) else 0) = q + 1 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hdegL ℓ, Nat.cast_add,
      Nat.cast_one]
  let A : Pt → ℝ := fun p ↦ ∑ ℓ : Ln, if P.inc p ℓ = true then w₀ ℓ else 0
  have hbilin_shift : (∑ p : Pt, u p * (∑ ℓ : Ln, if P.inc p ℓ = true then w ℓ else 0)) =
      (∑ p : Pt, u₀ p * A p) - N * (q + 1) * μ ^ 2 := by
    have hw_shift (p : Pt) : (∑ ℓ : Ln, if P.inc p ℓ = true then w ℓ else 0) =
        A p - (q + 1) * μ := by
      have ht (ℓ : Ln) : (if P.inc p ℓ = true then w ℓ else 0) =
          (if P.inc p ℓ = true then w₀ ℓ else 0) - μ * (if P.inc p ℓ = true then (1 : ℝ) else 0) :=
        by
          rw [show w ℓ = w₀ ℓ + (-μ) * 1 by ring, ite_inc_add, ite_inc_mul]
          ring
      simp only [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, hdegP_sum p, A]
      ring
    have hexp_p (p : Pt) : u p * (∑ ℓ : Ln, if P.inc p ℓ = true then w ℓ else 0) =
        u₀ p * A p - (q + 1) * μ * u₀ p + μ * A p - (q + 1) * μ ^ 2 := by
      rw [hw_shift p, show u p = u₀ p + μ by ring]
      ring
    have hsum_A : (∑ p : Pt, A p) = 0 := by
      dsimp only [A]
      rw [Finset.sum_comm]
      have hcol (ℓ : Ln) : (∑ p : Pt, if P.inc p ℓ = true then w₀ ℓ else 0) = (q + 1) * w₀ ℓ := by
        simp only [show ∀ p : Pt, (if P.inc p ℓ = true then w₀ ℓ else 0) =
          w₀ ℓ * (if P.inc p ℓ = true then (1 : ℝ) else 0) from fun _ ↦ by
            rw [← ite_inc_mul, mul_one]]
        rw [← Finset.mul_sum, hdegL_sum ℓ, mul_comm]
      simp only [hcol, ← Finset.mul_sum, hw₀_sum, mul_zero]
    simp only [hexp_p, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hu₀_sum, hsum_A, mul_zero, sub_zero, add_zero, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcardP]
    ring
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hsq_q : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt (le_of_lt hq_pos)
  have hpt_amgm (p : Pt) :
      2 * (u₀ p * A p) ≤ Real.sqrt q * u₀ p ^ 2 + (1 / Real.sqrt q) * A p ^ 2 := by
    have hdiff : Real.sqrt q * u₀ p ^ 2 + (1 / Real.sqrt q) * A p ^ 2 - 2 * (u₀ p * A p) =
        (Real.sqrt q * u₀ p - A p) ^ 2 / Real.sqrt q := by
      field_simp
      ring
    linarith [div_nonneg (sq_nonneg (Real.sqrt q * u₀ p - A p)) (le_of_lt hsqrt_pos)]
  have hsum_amgm : 2 * (∑ p : Pt, u₀ p * A p) ≤
      Real.sqrt q * ((∑ p : Pt, u₀ p ^ 2) + (∑ ℓ : Ln, w₀ ℓ ^ 2)) := by
    have hs := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ hpt_amgm p
    have hA_sq : (∑ p : Pt, A p ^ 2) = q * ∑ ℓ : Ln, w₀ ℓ ^ 2 := by
      dsimp only [A, q]
      rw [point_sum_sq_identity hP w₀, hw₀_sum]
      ring
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hA_sq] at hs
    have hsimp_q : (1 / Real.sqrt q) * (q * ∑ ℓ : Ln, w₀ ℓ ^ 2) =
        Real.sqrt q * ∑ ℓ : Ln, w₀ ℓ ^ 2 := by
      apply mul_left_cancel₀ (ne_of_gt hsqrt_pos)
      rw [show Real.sqrt q * (Real.sqrt q * ∑ ℓ : Ln, w₀ ℓ ^ 2) =
        (Real.sqrt q * Real.sqrt q) * ∑ ℓ : Ln, w₀ ℓ ^ 2 by ring, hsq_q]
      field_simp
    rw [hsimp_q] at hs
    linarith
  have hM_upper : inner ℝ (incidenceMarkovOp P f) f ≤ (Real.sqrt q / (q + 1)) * ‖f‖ ^ 2 := by
    rw [hinner_M, hbilin_shift]
    have h1 : (2 / (q + 1)) * ((∑ p : Pt, u₀ p * A p) - N * (q + 1) * μ ^ 2) ≤
        (1 / (q + 1)) * (2 * ∑ p : Pt, u₀ p * A p) := by
      have heq : (2 / (q + 1)) * ((∑ p : Pt, u₀ p * A p) - N * (q + 1) * μ ^ 2) =
          (1 / (q + 1)) * (2 * ∑ p : Pt, u₀ p * A p) - 2 * N * μ ^ 2 := by field_simp
      linarith [show 0 ≤ 2 * N * μ ^ 2 by positivity]
    have hm := mul_le_mul_of_nonneg_left hsum_amgm (by positivity : 0 ≤ 1 / (q + 1))
    have hnf_ge : (∑ p : Pt, u₀ p ^ 2) + (∑ ℓ : Ln, w₀ ℓ ^ 2) ≤ ‖f‖ ^ 2 := by
      rw [hnorm_f]
      linarith [show 0 ≤ 2 * N * μ ^ 2 by positivity]
    have hm2 := mul_le_mul_of_nonneg_left hnf_ge (by positivity : 0 ≤ Real.sqrt q / (q + 1))
    exact le_trans h1 (by linarith [show (1 / (q + 1)) * (Real.sqrt q *
        ((∑ p : Pt, u₀ p ^ 2) + (∑ ℓ : Ln, w₀ ℓ ^ 2))) =
      (Real.sqrt q / (q + 1)) * ((∑ p : Pt, u₀ p ^ 2) + (∑ ℓ : Ln, w₀ ℓ ^ 2)) by ring])
  dsimp only [incidenceLinkLaplacian, projectivePlaneSpectralGap]
  rw [LinearMap.sub_apply, LinearMap.id_apply, inner_sub_left, real_inner_self_eq_norm_sq]
  change (1 - Real.sqrt q / (q + 1)) * ‖f‖ ^ 2 ≤ ‖f‖ ^ 2 - inner ℝ (incidenceMarkovOp P f) f
  linarith

/-- For $q \ge 2$, $(q + 1)/2 < q + 1 - \sqrt{q}$, $\lambda_1(q) > 1/2$, and
$\kappa_1(\lambda_1(q)) > 0$ (`\label{thm:gcv-csg-proj-plane}`). -/
theorem projectivePlaneSpectralGap_gt_half {q : ℕ} (hq : 2 ≤ q) :
    ((q : ℝ) + 1) / 2 < (q : ℝ) + 1 - Real.sqrt (q : ℝ) ∧
      (1 : ℝ) / 2 < projectivePlaneSpectralGap q ∧
      0 < garlandCurvatureConst 1 (projectivePlaneSpectralGap q) := by
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsqrt_lt : Real.sqrt (q : ℝ) < ((q : ℝ) + 1) / 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
    rw [Real.sq_sqrt (by linarith)]
    have hqm1 : 0 < (q : ℝ) - 1 := by linarith
    linarith [show 0 < ((q : ℝ) - 1) ^ 2 / 4 by positivity,
      show (((q : ℝ) + 1) / 2) ^ 2 - (q : ℝ) = ((q : ℝ) - 1) ^ 2 / 4 by ring]
  have h2 : (1 : ℝ) / 2 < projectivePlaneSpectralGap q := by
    dsimp only [projectivePlaneSpectralGap]
    have hdiv : Real.sqrt (q : ℝ) / ((q : ℝ) + 1) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith : (0 : ℝ) < (q : ℝ) + 1) (by norm_num : (0 : ℝ) < 2)]
      linarith
    linarith
  refine ⟨by linarith, h2, ?_⟩
  dsimp only [garlandCurvatureConst]
  norm_num
  linarith

/-- **Sharp Higher-Degree Garland Criterion on $\mathrm{PG}(2, \mathbb{F}_q)$**: for $k \ge 1$ and
$q \ge 1$, $(k + 1)\lambda_1(q) > k \iff k^2 + 2k - 1 \le q$ (`\label{thm:gcv-csg-proj-plane}`). -/
theorem projectivePlane_higher_degree_garland_iff {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) :
    0 < garlandCurvatureConst k (projectivePlaneSpectralGap q) ↔ k ^ 2 + 2 * k - 1 ≤ q := by
  have hq_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hcurv_eq : garlandCurvatureConst k (projectivePlaneSpectralGap q) =
      (((q : ℝ) + 1) - ((k : ℝ) + 1) * Real.sqrt (q : ℝ)) / ((q : ℝ) + 1) := by
    dsimp only [garlandCurvatureConst, projectivePlaneSpectralGap]
    field_simp
    ring
  rw [hcurv_eq, div_pos_iff_of_pos_right (by linarith : (0 : ℝ) < (q : ℝ) + 1), sub_pos]
  refine ⟨fun hlt ↦ ?_, fun hle ↦ ?_⟩
  · have hsq := pow_lt_pow_left₀ hlt (by positivity) (by omega : 2 ≠ 0)
    rw [mul_pow, Real.sq_sqrt (by linarith)] at hsq
    have hint : (k + 1) ^ 2 * q < (q + 1) ^ 2 := by exact_mod_cast hsq
    by_contra hnot
    have hq_lt : q + 3 ≤ (k + 1) ^ 2 := by
      have hexp : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
      have hk_pos : 1 ≤ k ^ 2 + 2 * k := by nlinarith
      omega
    nlinarith [Nat.mul_le_mul_right q hq_lt]
  · have hle' : (k + 1) ^ 2 ≤ q + 2 := by
      have hexp : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
      have hk_pos : 1 ≤ k ^ 2 + 2 * k := by nlinarith
      omega
    have hint : (k + 1) ^ 2 * q < (q + 1) ^ 2 := by nlinarith [Nat.mul_le_mul_right q hle']
    refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    exact_mod_cast hint

/-! ### 4. Desarguesian Planes $\mathrm{PG}(2, F)$, Ground Models, and Boundary Counterexamples -/

private def vec3 {α : Type*} (a b c : α) : Fin 3 → α | 0 => a | 1 => b | 2 => c
@[simp] private theorem vec3_zero {α : Type*} (a b c : α) : vec3 a b c 0 = a := rfl
@[simp] private theorem vec3_one {α : Type*} (a b c : α) : vec3 a b c 1 = b := rfl
@[simp] private theorem vec3_two {α : Type*} (a b c : α) : vec3 a b c 2 = c := rfl
private def vec2 {α : Type*} (a b : α) : Fin 2 → α | 0 => a | 1 => b
@[simp] private theorem vec2_zero {α : Type*} (a b : α) : vec2 a b 0 = a := rfl
@[simp] private theorem vec2_one {α : Type*} (a b : α) : vec2 a b 1 = b := rfl
private def vec1 {α : Type*} (a : α) : Fin 1 → α | _ => a
@[simp] private theorem vec1_zero {α : Type*} (a : α) (i : Fin 1) : vec1 a i = a := rfl
private theorem fin3_forall {P : Fin 3 → Prop} : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ ?_⟩
  rcases i with ⟨v, hv⟩
  interval_cases v
  · exact h0
  · exact h1
  · exact h2
private theorem vec3_ext_iff {α : Type*} {u v : Fin 3 → α} :
    u = v ↔ u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩, fun h ↦ funext (fin3_forall.mpr h)⟩

/-- Three-chart point/line carrier $(F \times F) \oplus F \oplus \mathrm{Unit}$ for
$\mathrm{PG}(2, F)$ (`\label{def:gcv-csg-ground}`). -/
@[expose] def PG2Point (F : Type*) : Type _ := (F × F) ⊕ F ⊕ Unit
instance instFintypePG2Point (F : Type*) [Fintype F] : Fintype (PG2Point F) :=
  inferInstanceAs (Fintype ((F × F) ⊕ F ⊕ Unit))
instance instDecidableEqPG2Point (F : Type*) [DecidableEq F] : DecidableEq (PG2Point F) :=
  inferInstanceAs (DecidableEq ((F × F) ⊕ F ⊕ Unit))

private def pg2Vec {F : Type*} [Zero F] [One F] : PG2Point F → (Fin 3 → F)
  | Sum.inl (a, b) => vec3 1 a b | Sum.inr (Sum.inl c) => vec3 0 1 c
  | Sum.inr (Sum.inr ()) => vec3 0 0 1
@[simp] private theorem pg2Vec_inl {F : Type*} [Zero F] [One F] (a b : F) :
    pg2Vec (Sum.inl (a, b) : PG2Point F) = vec3 1 a b := rfl
@[simp] private theorem pg2Vec_inr_inl {F : Type*} [Zero F] [One F] (c : F) :
    pg2Vec (Sum.inr (Sum.inl c) : PG2Point F) = vec3 0 1 c := rfl
@[simp] private theorem pg2Vec_inr_inr {F : Type*} [Zero F] [One F] :
    pg2Vec (Sum.inr (Sum.inr ()) : PG2Point F) = vec3 0 0 1 := rfl
private theorem pg2Vec_exists_one {F : Type*} [Zero F] [One F] :
    ∀ q : PG2Point F, ∃ i : Fin 3, pg2Vec q i = 1
  | Sum.inl _ => ⟨0, rfl⟩ | Sum.inr (Sum.inl _) => ⟨1, rfl⟩ | Sum.inr (Sum.inr ()) => ⟨2, rfl⟩
private def dot3 {F : Type*} [Semiring F] (u v : Fin 3 → F) : F :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2
private def cross3 {F : Type*} [Ring F] (u v : Fin 3 → F) : Fin 3 → F :=
  vec3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)
private def pg2Normalize {F : Type*} [Field F] [DecidableEq F] (w : Fin 3 → F) : PG2Point F :=
  if w 0 ≠ 0 then Sum.inl ((w 0)⁻¹ * w 1, (w 0)⁻¹ * w 2)
  else if w 1 ≠ 0 then Sum.inr (Sum.inl ((w 1)⁻¹ * w 2)) else Sum.inr (Sum.inr ())
private theorem pg2Normalize_ne0 {F : Type*} [Field F] [DecidableEq F] {w : Fin 3 → F}
    (h0 : w 0 ≠ 0) : pg2Normalize w = Sum.inl ((w 0)⁻¹ * w 1, (w 0)⁻¹ * w 2) := ite_eq_left h0
private theorem pg2Normalize_eq0_ne1 {F : Type*} [Field F] [DecidableEq F] {w : Fin 3 → F}
    (h0 : ¬ w 0 ≠ 0) (h1 : w 1 ≠ 0) : pg2Normalize w = Sum.inr (Sum.inl ((w 1)⁻¹ * w 2)) :=
  (ite_eq_right h0).trans (ite_eq_left h1)
private theorem pg2Normalize_eq0_eq1 {F : Type*} [Field F] [DecidableEq F] {w : Fin 3 → F}
    (h0 : ¬ w 0 ≠ 0) (h1 : ¬ w 1 ≠ 0) : pg2Normalize w = Sum.inr (Sum.inr ()) :=
  (ite_eq_right h0).trans (ite_eq_right h1)

/-- Desarguesian projective plane $\mathrm{PG}(2, F)$ (`\label{def:gcv-csg-ground}`). -/
def desarguesianPlane (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    IncidencePlane (PG2Point F) (PG2Point F) where
  order := Fintype.card F
  inc p ℓ := if dot3 (pg2Vec p) (pg2Vec ℓ) = 0 then true else false

private theorem cross3_pg2Vec_zero_iff {F : Type*} [Field F] (p q : PG2Point F) :
    (∀ i : Fin 3, cross3 (pg2Vec p) (pg2Vec q) i = 0) ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h0, h1, h2⟩ := fin3_forall.mp h
    dsimp only [cross3, vec3_zero, vec3_one, vec3_two] at h0 h1 h2
    rcases p with ⟨a₁, b₁⟩ | (c₁ | ⟨⟩)
    · rcases q with ⟨a₂, b₂⟩ | (c₂ | ⟨⟩)
      · change b₁ * 1 - 1 * b₂ = 0 at h1
        change 1 * a₂ - a₁ * 1 = 0 at h2
        exact congrArg Sum.inl (Prod.ext (by linear_combination -h2) (by linear_combination h1))
      · change (1 : F) * 1 - a₁ * 0 = 0 at h2
        exact False.elim (one_ne_zero (by linear_combination h2))
      · change b₁ * 0 - (1 : F) * 1 = 0 at h1
        exact False.elim (one_ne_zero (by linear_combination -h1))
    · rcases q with ⟨a₂, _⟩ | (c₂ | ⟨⟩)
      · change (0 : F) * a₂ - 1 * 1 = 0 at h2
        exact False.elim (one_ne_zero (by linear_combination -h2))
      · change (1 : F) * c₂ - c₁ * 1 = 0 at h0
        exact congrArg (fun x ↦ Sum.inr (Sum.inl x)) (by linear_combination -h0)
      · change (1 : F) * 1 - c₁ * 0 = 0 at h0
        exact False.elim (one_ne_zero (by linear_combination h0))
    · rcases q with ⟨_, b₂⟩ | (c₂ | ⟨⟩)
      · change (1 : F) * 1 - 0 * b₂ = 0 at h1
        exact False.elim (one_ne_zero (by linear_combination h1))
      · change (0 : F) * c₂ - 1 * 1 = 0 at h0
        exact False.elim (one_ne_zero (by linear_combination -h0))
      · rfl
  · subst h
    simp only [fin3_forall, cross3, vec3_zero, vec3_one, vec3_two]
    exact ⟨by ring, by ring, by ring⟩
private def pg2HyperplaneVec {F : Type*} [Ring F] : PG2Point F → (F × F) → (Fin 3 → F)
  | Sum.inl (a, b), (y, z) => vec3 (-(a * y + b * z)) y z
  | Sum.inr (Sum.inl c), (x, z) => vec3 x (-(c * z)) z
  | Sum.inr (Sum.inr ()), (x, y) => vec3 x y 0
private theorem pg2Hyperplane_card {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (p : PG2Point F) : (Finset.univ.filter (fun v : Fin 3 → F ↦ dot3 (pg2Vec p) v = 0)).card =
      Fintype.card F ^ 2 := by
  have himg : Finset.univ.filter (fun v : Fin 3 → F ↦ dot3 (pg2Vec p) v = 0) =
      Finset.univ.image (pg2HyperplaneVec p) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rcases p with ⟨a, b⟩ | (c | ⟨⟩)
    · refine ⟨fun hd ↦ ⟨(v 1, v 2), vec3_ext_iff.mpr ⟨?_, rfl, rfl⟩⟩, fun ⟨⟨y, z⟩, hv⟩ ↦ ?_⟩
      · change 1 * v 0 + a * v 1 + b * v 2 = 0 at hd
        change -(a * v 1 + b * v 2) = v 0
        linear_combination -hd
      · subst hv
        change 1 * -(a * y + b * z) + a * y + b * z = 0
        ring
    · refine ⟨fun hd ↦ ⟨(v 0, v 2), vec3_ext_iff.mpr ⟨rfl, ?_, rfl⟩⟩, fun ⟨⟨x, z⟩, hv⟩ ↦ ?_⟩
      · change 0 * v 0 + 1 * v 1 + c * v 2 = 0 at hd
        change -(c * v 2) = v 1
        linear_combination -hd
      · subst hv
        change 0 * x + 1 * -(c * z) + c * z = 0
        ring
    · refine ⟨fun hd ↦ ⟨(v 0, v 1), vec3_ext_iff.mpr ⟨rfl, rfl, ?_⟩⟩, fun ⟨⟨x, y⟩, hv⟩ ↦ ?_⟩
      · change 0 * v 0 + 0 * v 1 + 1 * v 2 = 0 at hd
        change 0 = v 2
        linear_combination -hd
      · subst hv
        change 0 * x + 0 * y + 1 * 0 = 0
        ring
  have hinj : Function.Injective (pg2HyperplaneVec p) := fun ⟨_, _⟩ ⟨_, _⟩ heq ↦ match p with
    | Sum.inl _ => Prod.ext (congrFun heq 1) (congrFun heq 2)
    | Sum.inr (Sum.inl _) => Prod.ext (congrFun heq 0) (congrFun heq 2)
    | Sum.inr (Sum.inr ()) => Prod.ext (congrFun heq 0) (congrFun heq 1)
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod, sq]

private theorem pg2Normalize_scale {F : Type*} [Field F] [DecidableEq F]
    {w : Fin 3 → F} (hw : w ≠ 0) :
    ∃ s : F, s ≠ 0 ∧ ∀ i : Fin 3, w i = s * pg2Vec (pg2Normalize w) i := by
  by_cases hw0 : w 0 ≠ 0
  · refine ⟨w 0, hw0, ?_⟩
    rw [pg2Normalize_ne0 hw0]
    simp only [fin3_forall, pg2Vec_inl, vec3_zero, vec3_one, vec3_two]
    exact ⟨by ring, by field_simp, by field_simp⟩
  · have hw0_eq : w 0 = 0 := Classical.not_not.mp hw0
    by_cases hw1 : w 1 ≠ 0
    · refine ⟨w 1, hw1, ?_⟩
      rw [pg2Normalize_eq0_ne1 hw0 hw1]
      simp only [fin3_forall, pg2Vec_inr_inl, vec3_zero, vec3_one, vec3_two]
      exact ⟨by rw [hw0_eq, mul_zero], by ring, by field_simp⟩
    · have hw1_eq : w 1 = 0 := Classical.not_not.mp hw1
      have hw2 : w 2 ≠ 0 := fun hw2_eq ↦ hw (vec3_ext_iff.mpr ⟨hw0_eq, hw1_eq, hw2_eq⟩)
      refine ⟨w 2, hw2, ?_⟩
      rw [pg2Normalize_eq0_eq1 hw0 hw1]
      simp only [fin3_forall, pg2Vec_inr_inr, vec3_zero, vec3_one, vec3_two]
      exact ⟨by rw [hw0_eq, mul_zero], by rw [hw1_eq, mul_zero], by ring⟩

/-- **Desarguesian Projective Plane Theorem**: for every finite field $F$, `desarguesianPlane F`
satisfies `IsProjectivePlaneOfOrder` of order $|F| \ge 2$ (`\label{prop:gcv-csg-ground}`). -/
theorem isProjectivePlaneOfOrder_desarguesianPlane (F : Type*)
    [Field F] [Fintype F] [DecidableEq F] :
    IsProjectivePlaneOfOrder (desarguesianPlane F) := by
  have hgt1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hcard : Fintype.card (PG2Point F) = Fintype.card F ^ 2 + Fintype.card F + 1 := by
    change Fintype.card ((F × F) ⊕ F ⊕ Unit) = _
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit]
    ring
  have hdeg (p : PG2Point F) :
      (Finset.univ.filter (fun ℓ ↦ (desarguesianPlane F).inc p ℓ = true)).card =
        Fintype.card F + 1 := by
    let S := Finset.univ.filter (fun ℓ : PG2Point F ↦ (desarguesianPlane F).inc p ℓ = true)
    let Hstar := (Finset.univ.filter (fun v : Fin 3 → F ↦ dot3 (pg2Vec p) v = 0)).erase 0
    let scaleMap : PG2Point F × Fˣ → (Fin 3 → F) := fun ⟨ℓ, c⟩ ↦ (c : F) • pg2Vec ℓ
    have hinj : Function.Injective scaleMap := by
      rintro ⟨ℓ₁, c₁⟩ ⟨ℓ₂, c₂⟩ heq
      obtain ⟨h0, h1, h2⟩ := vec3_ext_iff.mp heq
      dsimp only [scaleMap, Pi.smul_apply, smul_eq_mul] at h0 h1 h2
      have hmul : ∀ i : Fin 3, (c₁ : F) * ((c₂ : F) * cross3 (pg2Vec ℓ₁) (pg2Vec ℓ₂) i) = 0 := by
        simp only [fin3_forall, cross3, vec3_zero, vec3_one, vec3_two]
        exact ⟨by linear_combination (c₂ : F) * pg2Vec ℓ₂ 2 * h1 - (c₂ : F) * pg2Vec ℓ₂ 1 * h2,
          by linear_combination (c₂ : F) * pg2Vec ℓ₂ 0 * h2 - (c₂ : F) * pg2Vec ℓ₂ 2 * h0,
          by linear_combination (c₂ : F) * pg2Vec ℓ₂ 1 * h0 - (c₂ : F) * pg2Vec ℓ₂ 0 * h1⟩
      have hℓ_eq : ℓ₁ = ℓ₂ := (cross3_pg2Vec_zero_iff ℓ₁ ℓ₂).mp fun i ↦
        (mul_eq_zero.mp ((mul_eq_zero.mp (hmul i)).resolve_left c₁.ne_zero)).resolve_left
          c₂.ne_zero
      subst hℓ_eq
      obtain ⟨i, hi⟩ := pg2Vec_exists_one ℓ₁
      have hci := congrFun heq i
      dsimp only [scaleMap, Pi.smul_apply, smul_eq_mul] at hci
      rw [hi, mul_one, mul_one] at hci
      exact Prod.ext rfl (Units.ext hci)
    have himg : (S ×ˢ (Finset.univ : Finset Fˣ)).image scaleMap = Hstar := by
      ext v
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, true_and, S,
        Hstar, Finset.mem_erase, Finset.mem_filter, desarguesianPlane, ite_eq_left_iff,
        Bool.false_eq_true, imp_false, Classical.not_not]
      refine ⟨fun ⟨⟨ℓ, c⟩, hdot, hv⟩ ↦ ?_, fun ⟨hv_nz, hdot⟩ ↦ ?_⟩
      · subst hv
        refine ⟨fun hz ↦ ?_, ?_⟩
        · obtain ⟨i, hi⟩ := pg2Vec_exists_one ℓ
          have hci := congrFun hz i
          dsimp only [scaleMap, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hci
          rw [hi, mul_one] at hci
          exact c.ne_zero hci
        · dsimp only [dot3, scaleMap, Pi.smul_apply, smul_eq_mul] at hdot ⊢
          linear_combination (c : F) * hdot
      · obtain ⟨s, hs_ne, hs_eq⟩ := pg2Normalize_scale hv_nz
        refine ⟨⟨pg2Normalize v, Units.mk0 s hs_ne⟩, ?_, funext fun i ↦ (hs_eq i).symm⟩
        have hd : dot3 (pg2Vec p) v = s * dot3 (pg2Vec p) (pg2Vec (pg2Normalize v)) := by
          dsimp only [dot3]
          rw [hs_eq 0, hs_eq 1, hs_eq 2]
          ring
        exact (mul_eq_zero.mp (hd.symm.trans hdot)).resolve_left hs_ne
    have hzero_mem : (0 : Fin 3 → F) ∈
        Finset.univ.filter (fun v : Fin 3 → F ↦ dot3 (pg2Vec p) v = 0) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change pg2Vec p 0 * 0 + pg2Vec p 1 * 0 + pg2Vec p 2 * 0 = 0
      ring
    have hmul_eq : S.card * (Fintype.card F - 1) = (Fintype.card F + 1) * (Fintype.card F - 1) := by
      have hc := congrArg Finset.card himg
      rw [Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_univ,
        Fintype.card_units, Finset.card_erase_of_mem hzero_mem, pg2Hyperplane_card p] at hc
      have hfactor : Fintype.card F ^ 2 - 1 = (Fintype.card F + 1) * (Fintype.card F - 1) := by
        zify [Nat.le_of_lt hgt1, (by nlinarith : 1 ≤ Fintype.card F ^ 2)]
        ring
      exact hc.trans hfactor
    exact Nat.mul_right_cancel (by omega : 0 < Fintype.card F - 1) hmul_eq
  have hsymm (p ℓ : PG2Point F) :
      (desarguesianPlane F).inc p ℓ = (desarguesianPlane F).inc ℓ p := by
    have hd : dot3 (pg2Vec p) (pg2Vec ℓ) = dot3 (pg2Vec ℓ) (pg2Vec p) := by
      dsimp only [dot3]
      ring
    dsimp only [desarguesianPlane]
    rw [hd]
  have hjoin (p₁ p₂ : PG2Point F) (hne : p₁ ≠ p₂) :
      (Finset.univ.filter (fun ℓ ↦ (desarguesianPlane F).inc p₁ ℓ = true ∧
        (desarguesianPlane F).inc p₂ ℓ = true)).card = 1 := by
    let w := cross3 (pg2Vec p₁) (pg2Vec p₂)
    have hw_nz : w ≠ 0 := fun hz ↦ hne ((cross3_pg2Vec_zero_iff p₁ p₂).mp (congrFun hz))
    obtain ⟨s, hs_ne, hs_eq⟩ := pg2Normalize_scale hw_nz
    let ℓ₀ := pg2Normalize w
    have hsingleton : Finset.univ.filter (fun ℓ ↦ (desarguesianPlane F).inc p₁ ℓ = true ∧
        (desarguesianPlane F).inc p₂ ℓ = true) = {ℓ₀} := by
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        desarguesianPlane, ite_eq_left_iff, Bool.false_eq_true, imp_false, Classical.not_not]
      refine ⟨fun ⟨hd1, hd2⟩ ↦ (cross3_pg2Vec_zero_iff ℓ ℓ₀).mp ?_, fun hℓ ↦ ?_⟩
      · dsimp only [dot3] at hd1 hd2
        have hlag : ∀ i : Fin 3, cross3 (pg2Vec ℓ) w i = 0 := by
          simp only [fin3_forall, w, cross3, vec3_zero, vec3_one, vec3_two]
          exact ⟨by linear_combination pg2Vec p₁ 0 * hd2 - pg2Vec p₂ 0 * hd1,
            by linear_combination pg2Vec p₁ 1 * hd2 - pg2Vec p₂ 1 * hd1,
            by linear_combination pg2Vec p₁ 2 * hd2 - pg2Vec p₂ 2 * hd1⟩
        have hsc : ∀ i : Fin 3, cross3 (pg2Vec ℓ) w i = s * cross3 (pg2Vec ℓ) (pg2Vec ℓ₀) i := by
          simp only [fin3_forall, cross3, vec3_zero, vec3_one, vec3_two, hs_eq 0, hs_eq 1, hs_eq 2]
          exact ⟨by ring, by ring, by ring⟩
        exact fun i ↦ (mul_eq_zero.mp ((hsc i).symm.trans (hlag i))).resolve_left hs_ne
      · subst hℓ
        have hdot_scale (u : Fin 3 → F) : dot3 u w = s * dot3 u (pg2Vec ℓ₀) := by
          dsimp only [dot3]
          rw [hs_eq 0, hs_eq 1, hs_eq 2]
          ring
        have h1 : dot3 (pg2Vec p₁) w = 0 := by
          dsimp only [dot3, w, cross3, vec3_zero, vec3_one, vec3_two]
          ring
        have h2 : dot3 (pg2Vec p₂) w = 0 := by
          dsimp only [dot3, w, cross3, vec3_zero, vec3_one, vec3_two]
          ring
        exact ⟨(mul_eq_zero.mp ((hdot_scale _).symm.trans h1)).resolve_left hs_ne,
          (mul_eq_zero.mp ((hdot_scale _).symm.trans h2)).resolve_left hs_ne⟩
    rw [hsingleton, Finset.card_singleton]
  refine (isProjectivePlaneOfOrder_iff _).mpr
    ⟨Nat.le_of_lt hgt1, ⟨hcard, hcard⟩, ⟨hdeg, fun ℓ ↦ ?_⟩, ⟨hjoin, fun ℓ₁ ℓ₂ hne ↦ ?_⟩⟩
  · rw [Finset.filter_congr (fun p _ ↦ by rw [hsymm p ℓ])]
    exact hdeg ℓ
  · rw [Finset.filter_congr (fun p _ ↦ by rw [hsymm p ℓ₁, hsymm p ℓ₂])]
    exact hjoin ℓ₁ ℓ₂ hne

local instance instFactPrimeTwoCSG : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance instFactPrimeThreeCSG : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance instFactPrimeFiveCSG : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
local instance instFactPrimeSevenCSG : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- Fano plane $\mathrm{PG}(2, \mathbb{F}_2)$ ($q = 2$) (`\label{def:gcv-csg-ground}`). -/
def fanoProjectivePlane : IncidencePlane (PG2Point (ZMod 2)) (PG2Point (ZMod 2)) :=
  desarguesianPlane (ZMod 2)
/-- Ternary plane $\mathrm{PG}(2, \mathbb{F}_3)$ ($q = 3$) (`\label{def:gcv-csg-ground}`). -/
def ternaryProjectivePlane : IncidencePlane (PG2Point (ZMod 3)) (PG2Point (ZMod 3)) :=
  desarguesianPlane (ZMod 3)
/-- Quinary plane $\mathrm{PG}(2, \mathbb{F}_5)$ ($q = 5$) (`\label{def:gcv-csg-ground}`). -/
def quinaryProjectivePlane : IncidencePlane (PG2Point (ZMod 5)) (PG2Point (ZMod 5)) :=
  desarguesianPlane (ZMod 5)
/-- Septenary plane $\mathrm{PG}(2, \mathbb{F}_7)$ ($q = 7$) (`\label{def:gcv-csg-ground}`). -/
def septenaryProjectivePlane : IncidencePlane (PG2Point (ZMod 7)) (PG2Point (ZMod 7)) :=
  desarguesianPlane (ZMod 7)

/-- Point cardinalities $7, 13, 31, 57$ of $\mathrm{PG}(2, \mathbb{F}_q)$ for $q = 2, 3, 5, 7$
(`\label{prop:gcv-csg-ground}`). -/
theorem ground_projective_planes_card :
    Fintype.card (PG2Point (ZMod 2)) = 7 ∧ Fintype.card (PG2Point (ZMod 3)) = 13 ∧
      Fintype.card (PG2Point (ZMod 5)) = 31 ∧ Fintype.card (PG2Point (ZMod 7)) = 57 := by
  have hc (p : ℕ) [Fact p.Prime] : Fintype.card (PG2Point (ZMod p)) = p ^ 2 + p + 1 := by
    have hp := ((isProjectivePlaneOfOrder_iff _).mp
      (isProjectivePlaneOfOrder_desarguesianPlane (ZMod p))).2.1.1
    exact hp.trans (by rw [show (desarguesianPlane (ZMod p)).order = p from ZMod.card p])
  exact ⟨(hc 2).trans (by norm_num), (hc 3).trans (by norm_num),
    (hc 5).trans (by norm_num), (hc 7).trans (by norm_num)⟩

/-- Closed ground verification of Fano ($q = 2$), ternary ($q = 3$), quinary ($q = 5$), and
septenary ($q = 7$) spectral gaps and $k = 2$ transition (`\label{prop:gcv-csg-ground}`). -/
theorem ground_projective_planes_spectral_gap :
    (1 : ℝ) / 2 < projectivePlaneSpectralGap fanoProjectivePlane.order ∧
      (1 : ℝ) / 2 < projectivePlaneSpectralGap ternaryProjectivePlane.order ∧
      ¬ (0 < garlandCurvatureConst 2 (projectivePlaneSpectralGap quinaryProjectivePlane.order)) ∧
      0 < garlandCurvatureConst 2 (projectivePlaneSpectralGap septenaryProjectivePlane.order) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show fanoProjectivePlane.order = 2 from ZMod.card 2]
    exact (projectivePlaneSpectralGap_gt_half (by omega)).2.1
  · rw [show ternaryProjectivePlane.order = 3 from ZMod.card 3]
    exact (projectivePlaneSpectralGap_gt_half (by omega)).2.1
  · rw [show quinaryProjectivePlane.order = 5 from ZMod.card 5,
      projectivePlane_higher_degree_garland_iff (by omega) (by omega)]
    omega
  · rw [show septenaryProjectivePlane.order = 7 from ZMod.card 7,
      projectivePlane_higher_degree_garland_iff (by omega) (by omega)]
    omega
/-- Thin $q = 1$ apartment (`6`-cycle $C_6$ of $3$ points and $3$ lines)
(`\label{def:gcv-csg-ground}`). -/
def thinHexagonPlane : IncidencePlane (Fin 3) (Fin 3) :=
  { order := 1, inc := fun p ℓ ↦ if p = ℓ then false else true }
/-- Explicit mean-zero eigenmode $f_{\mathrm{hex}} = ((2, -1, -1), (-2, 1, 1))$
(`\label{def:gcv-csg-ground}`). -/
def thinHexagonEigenmode : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) :=
  WithLp.toLp 2 fun
    | Sum.inl 0 => 2 | Sum.inl 1 => -1 | Sum.inl 2 => -1
    | Sum.inr 0 => -2 | Sum.inr 1 => 1 | Sum.inr 2 => 1
/-- **Sharpness at $q = 1$ (Thin $6$-Cycle Building)** (`\label{prop:gcv-csg-ground}`). -/
theorem thinHexagon_sharpness_at_q_one :
    IsProjectivePlaneOfOrder thinHexagonPlane ∧
      garlandCurvatureConst 1 (projectivePlaneSpectralGap thinHexagonPlane.order) = 0 ∧
      incidenceMeanProj thinHexagonPlane thinHexagonEigenmode = 0 ∧
      incidenceLinkLaplacian thinHexagonPlane thinHexagonEigenmode =
        ((1 : ℝ) / 2) • thinHexagonEigenmode := by
  have hdeg3 : ∀ x : Fin 3,
      (Finset.univ.filter (fun y : Fin 3 ↦ (if x = y then false else true) = true)).card = 2 := by
    simp only [Finset.card_filter, Fin.sum_univ_three]
    exact fin3_forall.mpr ⟨by norm_num, by norm_num, by norm_num⟩
  have hpair3 : ∀ x₁ x₂ : Fin 3, x₁ ≠ x₂ →
      (Finset.univ.filter (fun y : Fin 3 ↦ (if x₁ = y then false else true) = true ∧
        (if x₂ = y then false else true) = true)).card = 1 := by
    simp only [Finset.card_filter, Fin.sum_univ_three]
    exact fin3_forall.mpr
      ⟨fin3_forall.mpr ⟨fun h ↦ False.elim (h rfl), fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩,
       fin3_forall.mpr ⟨fun _ ↦ by norm_num, fun h ↦ False.elim (h rfl), fun _ ↦ by norm_num⟩,
       fin3_forall.mpr ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun h ↦ False.elim (h rfl)⟩⟩
  have hsymm : ∀ p ℓ : Fin 3, thinHexagonPlane.inc p ℓ = thinHexagonPlane.inc ℓ p :=
    fin3_forall.mpr ⟨fin3_forall.mpr ⟨rfl, rfl, rfl⟩, fin3_forall.mpr ⟨rfl, rfl, rfl⟩,
      fin3_forall.mpr ⟨rfl, rfl, rfl⟩⟩
  have hc3 : Fintype.card (Fin 3) = thinHexagonPlane.order ^ 2 + thinHexagonPlane.order + 1 := rfl
  have hP1 : IsProjectivePlaneOfOrder thinHexagonPlane :=
    (isProjectivePlaneOfOrder_iff thinHexagonPlane).mpr ⟨le_rfl, ⟨hc3, hc3⟩,
      ⟨hdeg3, fun ℓ ↦ by
        rw [Finset.filter_congr (fun p _ ↦ by rw [hsymm p ℓ])]
        exact hdeg3 ℓ⟩,
      ⟨hpair3, fun ℓ₁ ℓ₂ hne ↦ by
        rw [Finset.filter_congr (fun p _ ↦ by rw [hsymm p ℓ₁, hsymm p ℓ₂])]
        exact hpair3 ℓ₁ ℓ₂ hne⟩⟩
  have hcurv1 : garlandCurvatureConst 1 (projectivePlaneSpectralGap thinHexagonPlane.order) = 0 :=
    by
      rw [show thinHexagonPlane.order = 1 from rfl, projectivePlaneSpectralGap_one,
        garlandCurvatureConst]
      norm_num
  have hmean0 : incidenceMeanProj thinHexagonPlane thinHexagonEigenmode = 0 := by
    ext v
    change (1 / (Fintype.card (Fin 3 ⊕ Fin 3) : ℝ)) *
      (∑ w : Fin 3 ⊕ Fin 3, thinHexagonEigenmode w) = 0
    rw [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_three]
    change _ * ((2 + -1 + -1) + (-2 + 1 + 1)) = 0
    norm_num
  have heig : incidenceLinkLaplacian thinHexagonPlane thinHexagonEigenmode =
      ((1 : ℝ) / 2) • thinHexagonEigenmode := by
    have hpt : ∀ p : Fin 3,
        (incidenceLinkLaplacian thinHexagonPlane thinHexagonEigenmode).ofLp (Sum.inl p) =
          (((1 : ℝ) / 2) • thinHexagonEigenmode).ofLp (Sum.inl p) := by
      simp only [incidenceLinkLaplacian, incidenceMarkovOp, liftFunLinear, thinHexagonPlane,
        thinHexagonEigenmode, LinearMap.sub_apply, LinearMap.id_apply, WithLp.ofLp_sub,
        WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      exact fin3_forall.mpr ⟨by norm_num, by norm_num, by norm_num⟩
    have hln : ∀ ℓ : Fin 3,
        (incidenceLinkLaplacian thinHexagonPlane thinHexagonEigenmode).ofLp (Sum.inr ℓ) =
          (((1 : ℝ) / 2) • thinHexagonEigenmode).ofLp (Sum.inr ℓ) := by
      simp only [incidenceLinkLaplacian, incidenceMarkovOp, liftFunLinear, thinHexagonPlane,
        thinHexagonEigenmode, LinearMap.sub_apply, LinearMap.id_apply, WithLp.ofLp_sub,
        WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      exact fin3_forall.mpr ⟨by norm_num, by norm_num, by norm_num⟩
    ext v
    exact match v with | Sum.inl p => hpt p | Sum.inr ℓ => hln ℓ
  exact ⟨hP1, hcurv1, hmean0, heig⟩

/-! ### 5. Simplicial Cochain Realizations: Filled $\Delta^2$ vs Hollow Circle $S^1$ -/

private def matEuclidLinear {m n : ℕ} (M : Fin n → Fin m → ℝ) :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  liftFunLinear (fun f i ↦ ∑ j : Fin m, M i j * f j)
    (fun a b ↦ funext fun i ↦ by
      dsimp only [Pi.add_apply]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ mul_add (M i j) (a j) (b j))
    (fun c a ↦ funext fun i ↦ by
      dsimp only [Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring)
private theorem matEuclid_ofLp_three {n : ℕ} (M : Fin n → Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin n) :
    (matEuclidLinear M x).ofLp i = M i 0 * x.ofLp 0 + M i 1 * x.ofLp 1 + M i 2 * x.ofLp 2 := by
  change (∑ j : Fin 3, M i j * x.ofLp j) = _
  exact Fin.sum_univ_three _
private theorem matEuclid_ofLp_two {n : ℕ} (M : Fin n → Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
    (matEuclidLinear M x).ofLp i = M i 0 * x.ofLp 0 + M i 1 * x.ofLp 1 := by
  change (∑ j : Fin 2, M i j * x.ofLp j) = _
  exact Fin.sum_univ_two _
private theorem matEuclid_ofLp_one {n : ℕ} (M : Fin n → Fin 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) (i : Fin n) :
    (matEuclidLinear M x).ofLp i = M i 0 * x.ofLp 0 := by
  change (∑ j : Fin 1, M i j * x.ofLp j) = _
  exact Fin.sum_univ_one _
private theorem euclid3_ext_iff {u v : EuclideanSpace ℝ (Fin 3)} :
    u = v ↔ u.ofLp 0 = v.ofLp 0 ∧ u.ofLp 1 = v.ofLp 1 ∧ u.ofLp 2 = v.ofLp 2 := by
  refine ⟨fun h ↦ ⟨congrArg (fun g : EuclideanSpace ℝ (Fin 3) ↦ g.ofLp 0) h,
    congrArg (fun g : EuclideanSpace ℝ (Fin 3) ↦ g.ofLp 1) h,
    congrArg (fun g : EuclideanSpace ℝ (Fin 3) ↦ g.ofLp 2) h⟩, fun h ↦ ?_⟩
  ext i
  exact (vec3_ext_iff.mpr h |> congrFun) i
private theorem euclid2_ext_iff {u v : EuclideanSpace ℝ (Fin 2)} :
    u = v ↔ u.ofLp 0 = v.ofLp 0 ∧ u.ofLp 1 = v.ofLp 1 := by
  refine ⟨fun h ↦ ⟨congrArg (fun g : EuclideanSpace ℝ (Fin 2) ↦ g.ofLp 0) h,
    congrArg (fun g : EuclideanSpace ℝ (Fin 2) ↦ g.ofLp 1) h⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  ext i
  rcases i with ⟨vi, hvi⟩
  interval_cases vi
  · exact h0
  · exact h1
private def circleD0 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  matEuclidLinear (vec3 (vec3 0 (-1) 1) (vec3 1 0 (-1)) (vec3 (-1) 1 0))
private def circleD0Adj : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  matEuclidLinear (vec3 (vec3 0 1 (-1)) (vec3 (-1) 0 1) (vec3 1 (-1) 0))
private def triangleD1 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  matEuclidLinear (vec1 (vec3 1 1 1))
private def triangleD1Adj : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  matEuclidLinear (vec3 (vec1 1) (vec1 1) (vec1 1))

/-- Simplicial cochain complex of the filled $2$-simplex $\Delta^2$
(`\label{def:gcv-csg-ground}`). -/
def filledTriangleComplex : GarlandCochainComplex
    (fun q ↦ EuclideanSpace ℝ (Fin (match q with | 0 => 3 | 1 => 3 | 2 => 1 | _ + 3 => 0))) where
  d := fun | 0 => circleD0 | 1 => triangleD1 | 2 => 0 | _ + 3 => 0
  dAdj := fun | 0 => circleD0Adj | 1 => triangleD1Adj | 2 => 0 | _ + 3 => 0
/-- Vertex-link Garland operator on $C^1(\Delta^2)$ (`\label{def:gcv-csg-ground}`). -/
def filledTriangleLinks : GarlandLinkOperator (Fin 3) (EuclideanSpace ℝ (Fin 3))
    (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) where
  resLink := fun
    | 0 => matEuclidLinear (vec2 (vec3 0 0 1) (vec3 0 (-1) 0))
    | 1 => matEuclidLinear (vec2 (vec3 1 0 0) (vec3 0 0 (-1)))
    | 2 => matEuclidLinear (vec2 (vec3 0 1 0) (vec3 (-1) 0 0))
  linkLap _ := matEuclidLinear (vec2 (vec2 1 (-1)) (vec2 (-1) 1))
  linkMeanProj _ := matEuclidLinear (vec2 (vec2 (1 / 2) (1 / 2)) (vec2 (1 / 2) (1 / 2)))
/-- Simplicial cochain complex of the hollow circle $S^1 = \partial \Delta^2$
(`\label{def:gcv-csg-ground}`). -/
def hollowCircleComplex : GarlandCochainComplex
    (fun q ↦ EuclideanSpace ℝ (Fin (match q with | 0 => 3 | 1 => 3 | 2 => 0 | _ + 3 => 0))) where
  d := fun | 0 => circleD0 | 1 => 0 | 2 => 0 | _ + 3 => 0
  dAdj := fun | 0 => circleD0Adj | 1 => 0 | 2 => 0 | _ + 3 => 0
/-- Constant circulation harmonic $1$-cochain $\omega_{\mathrm{circ}} = (1, 1, 1)$
(`\label{def:gcv-csg-ground}`). -/
def hollowCircleHarmonicForm : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (vec3 1 1 1)

private theorem isAdjoint_filledTriangle : IsAdjointCochainComplex filledTriangleComplex := by
  refine (isAdjointCochainComplex_iff filledTriangleComplex).mpr ⟨fun q x ↦ ?_, fun q x y ↦ ?_⟩
  · match q with
    | 0 =>
      ext i
      rw [Subsingleton.elim i 0]
      dsimp only [filledTriangleComplex, triangleD1, circleD0]
      simp only [matEuclid_ofLp_three, vec1_zero, vec3_zero, vec3_one, vec3_two, WithLp.ofLp_zero,
        Pi.zero_apply]
      ring
    | 1 | 2 | _ + 3 => rfl
  · match q with
    | 0 =>
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
      dsimp only [filledTriangleComplex, circleD0, circleD0Adj, RCLike.inner_apply,
        RCLike.conj_to_real]
      simp only [matEuclid_ofLp_three, vec3_zero, vec3_one, vec3_two]
      ring
    | 1 =>
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_one, Fin.sum_univ_three]
      dsimp only [filledTriangleComplex, triangleD1, triangleD1Adj, RCLike.inner_apply,
        RCLike.conj_to_real]
      simp only [matEuclid_ofLp_three, matEuclid_ofLp_one, vec1_zero, vec3_zero, vec3_one, vec3_two]
      ring
    | 2 =>
      change inner ℝ (0 : EuclideanSpace ℝ (Fin 0)) y = inner ℝ x (0 : EuclideanSpace ℝ (Fin 1))
      rw [inner_zero_left, inner_zero_right]
    | _ + 3 =>
      change inner ℝ (0 : EuclideanSpace ℝ (Fin 0)) y = inner ℝ x (0 : EuclideanSpace ℝ (Fin 0))
      rw [inner_zero_left, inner_zero_right]
private theorem isAdjoint_hollowCircle : IsAdjointCochainComplex hollowCircleComplex := by
  refine (isAdjointCochainComplex_iff hollowCircleComplex).mpr ⟨fun q _ ↦ ?_, fun q x y ↦ ?_⟩
  · match q with | 0 | 1 | 2 | _ + 3 => rfl
  · match q with
    | 0 => exact ((isAdjointCochainComplex_iff _).mp isAdjoint_filledTriangle).2 0 x y
    | 1 =>
      change inner ℝ (0 : EuclideanSpace ℝ (Fin 0)) y = inner ℝ x (0 : EuclideanSpace ℝ (Fin 3))
      rw [inner_zero_left, inner_zero_right]
    | 2 | _ + 3 =>
      change inner ℝ (0 : EuclideanSpace ℝ (Fin 0)) y = inner ℝ x (0 : EuclideanSpace ℝ (Fin 0))
      rw [inner_zero_left, inner_zero_right]
private theorem coboundary_splitting_deg1_circle (φ : EuclideanSpace ℝ (Fin 3)) :
    ∃ x : EuclideanSpace ℝ (Fin 3), circleD0Adj (φ - circleD0 x) = 0 := by
  refine ⟨WithLp.toLp 2 (vec3 ((2 * φ.ofLp 1 - φ.ofLp 0 - φ.ofLp 2) / 3)
    ((φ.ofLp 1 + φ.ofLp 2 - 2 * φ.ofLp 0) / 3) 0), euclid3_ext_iff.mpr ?_⟩
  dsimp only [circleD0Adj, circleD0]
  simp only [matEuclid_ofLp_three, WithLp.ofLp_sub, WithLp.ofLp_zero, Pi.sub_apply, Pi.zero_apply,
    vec3_zero, vec3_one, vec3_two]
  exact ⟨by ring, by ring, by ring⟩
private theorem hollowCircleHarmonicForm_mem :
    hollowCircleHarmonicForm ∈ harmonicSubspace hollowCircleComplex 1 := by
  rw [mem_harmonicSubspace_succ_iff isAdjoint_hollowCircle 0]
  refine ⟨rfl, euclid3_ext_iff.mpr ?_⟩
  dsimp only [hollowCircleComplex, circleD0Adj, hollowCircleHarmonicForm]
  simp only [matEuclid_ofLp_three, WithLp.ofLp_zero, Pi.zero_apply, vec3_zero, vec3_one, vec3_two]
  exact ⟨by ring, by ring, by ring⟩

/-- **End-to-End Garland Vanishing on the Filled $2$-Simplex $\Delta^2$**
(`\label{prop:gcv-csg-ground}`). -/
theorem filledTriangle_garland_vanishing :
    IsGarlandLinkDecomposition filledTriangleComplex 1 filledTriangleLinks ∧
      HasLinkSpectralGap filledTriangleLinks 2 ∧
      harmonicSubspace filledTriangleComplex 1 = ⊥ ∧
      Subsingleton (↥(coclosedSubspace filledTriangleComplex 1) ⧸
        coboundaryInCoclosed filledTriangleComplex 1) := by
  have hAdj := isAdjoint_filledTriangle
  have hDecomp : IsGarlandLinkDecomposition filledTriangleComplex 1 filledTriangleLinks := by
    refine (isGarlandLinkDecomposition_iff _ 1 _).mpr ⟨fun φ ↦ ?_, fun φ hφ ↦ ?_, fun φ _ ↦ ?_⟩
    · simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two,
        filledTriangleLinks, matEuclid_ofLp_three, vec2_zero, vec2_one, vec3_zero, vec3_one,
        vec3_two]
      push_cast
      ring
    · obtain ⟨h01, h12, _⟩ := euclid3_ext_iff.mp hφ
      dsimp only [filledTriangleComplex, circleD0Adj] at h01 h12
      simp only [matEuclid_ofLp_three, WithLp.ofLp_zero, Pi.zero_apply, vec3_zero, vec3_one,
        vec3_two] at h01 h12
      simp only [fin3_forall, euclid2_ext_iff, filledTriangleLinks, matEuclid_ofLp_two,
        matEuclid_ofLp_three, WithLp.ofLp_zero, Pi.zero_apply, vec2_zero, vec2_one, vec3_zero,
        vec3_one, vec3_two]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · simp only [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, RCLike.inner_apply,
        RCLike.conj_to_real, Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_three,
        filledTriangleComplex, triangleD1, filledTriangleLinks, matEuclid_ofLp_two,
        matEuclid_ofLp_three, vec1_zero, vec2_zero, vec2_one, vec3_zero, vec3_one, vec3_two]
      push_cast
      ring
  have hGap : HasLinkSpectralGap filledTriangleLinks 2 := by
    intro τ u hu
    have hsum0 := (euclid2_ext_iff.mp hu).1
    dsimp only [filledTriangleLinks] at hsum0 ⊢
    simp only [matEuclid_ofLp_two, WithLp.ofLp_zero, Pi.zero_apply, vec2_zero, vec2_one] at hsum0
    simp only [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, RCLike.inner_apply,
      RCLike.conj_to_real, Fin.sum_univ_two, matEuclid_ofLp_two, vec2_zero, vec2_one]
    rw [show u.ofLp 1 = -u.ofLp 0 by linarith]
    linarith [sq_nonneg (u.ofLp 0)]
  have hSplit : HasHodgeCoboundarySplitting filledTriangleComplex 1 := fun z _ ↦ by
    obtain ⟨x, hx⟩ := coboundary_splitting_deg1_circle z
    exact ⟨circleD0 x, ⟨x, rfl⟩, hx⟩
  have hThr : 1 - 1 / (((1 : ℕ) : ℝ) + 1) < 2 := by norm_num
  exact ⟨hDecomp, hGap, garland_harmonic_vanishing hAdj hDecomp hGap hThr,
    (garland_cohomology_vanishing hAdj hSplit hDecomp hGap hThr).1⟩

/-- Linear isomorphism $\mathrm{H}^1(S^1, \mathbb{R}) \simeq_{\mathbb{R}} \mathbb{R}$ on
`hollowCircleComplex` (`\label{def:gcv-csg-ground}`). -/
def circleCohomologyEquivReal :
    (↥(coclosedSubspace hollowCircleComplex 1) ⧸ coboundaryInCoclosed hollowCircleComplex 1) ≃ₗ[ℝ]
      ℝ := by
  have hSplit : HasHodgeCoboundarySplitting hollowCircleComplex 1 := fun z _ ↦ by
    obtain ⟨x, hx⟩ := coboundary_splitting_deg1_circle z
    exact ⟨circleD0 x, ⟨x, rfl⟩, hx⟩
  refine (harmonicCohomologyEquiv isAdjoint_hollowCircle hSplit).symm.trans
    (LinearEquiv.ofBijective
      { toFun := fun ω ↦ (ω.1 : EuclideanSpace ℝ (Fin 3)).ofLp 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      ⟨?_, fun c ↦ ⟨⟨c • hollowCircleHarmonicForm,
        (harmonicSubspace hollowCircleComplex 1).smul_mem c hollowCircleHarmonicForm_mem⟩,
        mul_one c⟩⟩)
  rintro ⟨ω₁, hω₁⟩ ⟨ω₂, hω₂⟩ heq
  change ω₁.ofLp 0 = ω₂.ofLp 0 at heq
  obtain ⟨h1_0, h1_1, _⟩ := euclid3_ext_iff.mp
    ((mem_harmonicSubspace_succ_iff isAdjoint_hollowCircle 0 ω₁).mp hω₁).2
  obtain ⟨h2_0, h2_1, _⟩ := euclid3_ext_iff.mp
    ((mem_harmonicSubspace_succ_iff isAdjoint_hollowCircle 0 ω₂).mp hω₂).2
  dsimp only [hollowCircleComplex, circleD0Adj] at h1_0 h1_1 h2_0 h2_1
  simp only [matEuclid_ofLp_three, WithLp.ofLp_zero, Pi.zero_apply, vec3_zero, vec3_one,
    vec3_two] at h1_0 h1_1 h2_0 h2_1
  exact Subtype.ext (euclid3_ext_iff.mpr ⟨heq, by linarith, by linarith⟩)

/-- **Non-Vanishing $H^1(S^1, \mathbb{R}) \simeq_{\mathbb{R}} \mathbb{R} \ne 0$ at Zero Curvature**
(`\label{prop:gcv-csg-ground}`). -/
theorem hollowCircle_nonvanishing_h1 :
    hollowCircleHarmonicForm ∈ harmonicSubspace hollowCircleComplex 1 ∧
      hollowCircleHarmonicForm ≠ 0 ∧
      ¬ Subsingleton
        (↥(coclosedSubspace hollowCircleComplex 1) ⧸
          coboundaryInCoclosed hollowCircleComplex 1) := by
  have hne : hollowCircleHarmonicForm ≠ 0 := fun h0 ↦
    one_ne_zero (congrArg (fun g : EuclideanSpace ℝ (Fin 3) ↦ g.ofLp 0) h0)
  have hnot_sub : ¬ Subsingleton
      (↥(coclosedSubspace hollowCircleComplex 1) ⧸ coboundaryInCoclosed hollowCircleComplex 1) :=
    fun hsub ↦ zero_ne_one (circleCohomologyEquivReal.symm.injective (Subsingleton.elim _ _))
  exact ⟨hollowCircleHarmonicForm_mem, hne, hnot_sub⟩

end PaperLib.NumberTheory.Iwasawa.GarlandCuspidalVanishing.CurvatureSpectralGap
