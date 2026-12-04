/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.ParabolicSPDE.PathMartingale
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import PaperLib.Probability.SPDE.ChainQuadVar

/-!
# Quadratic-Variation Martingale Passage and Covariance Mode Tail Decay

This module transfers the discrete martingale and predictable quadratic-variation identities of the
approximating lattice branching chains (`PaperLib.Probability.ParabolicSPDE.LatticeMartingale`)
along any weak-limit probability measure `P` on `PathSpace d`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* **Covariance-mode tail decay**: `exists_cov_mode_tail_bound` and its `C_0`, `C_c`, and Schwartz
  (`SchwartzMap`) specializations upgrade compact uniform convergence of mode expansions to global
  weighted tail bounds.
* **Path-space quadratic-variation martingale passage**:
  `martingale_superprocessQuadVar_of_isChainWeakLimit` and `martingale_superprocessQuadVar_schwartz`
  show that `(M^f)^2 - Q^f` is a `(pathFiltration d, P)`-martingale for every `IsBoundedC2 f`
  (and every Schwartz test function).
* **Surrogate stability**: `exists_approxMart_sq_sub_qv_bound` and
  `exists_approxMart_sq_sub_qv_bound_schwartz` bound surrogate martingale-square minus finite-rank
  quadratic-variation discrepancies linearly in uniform test-function tolerances.

## Main definitions

* `approxTestMartingale`: surrogate test-function martingale replacing `Δ f` by `f_Δ`.
* `approxQuadVar`: surrogate finite-rank quadratic variation replacing `(f ·)^2` and covariance
  double integrals by `f_sq` and finitely many squared mode pairings `f_m`.

## Main results

* `exists_cov_mode_tail_bound_of_abs_sum_le`, `exists_cov_mode_tail_bound`,
  `exists_cov_mode_tail_bound_zeroAtInfty`, `exists_cov_mode_tail_bound_compactSupport`,
  `tendsto_cocompact_schwartz`, `exists_cov_mode_tail_bound_schwartz`,
  `isBoundedC2_schwartz`: global weighted covariance-mode tail bounds and Schwartz embedding.
* `stronglyAdapted_approxTestMartingale`, `stronglyAdapted_approxQuadVar`: strong adaptedness of the
  surrogate observables on `PathSpace d`.
* `martingale_superprocessQuadVar_of_isChainWeakLimit`, `martingale_superprocessQuadVar_schwartz`:
  passage of the quadratic-variation martingale property along weak limits on `PathSpace d`.
* `exists_approxMart_sq_sub_qv_bound`, `exists_approxMart_sq_sub_qv_bound_schwartz`: uniform
  linear stability of surrogate martingale-square minus finite-rank quadratic variation.

## References

* L. Mytnik, *Superprocesses in random environments*, Ann. Probab. **24** (1996), no. 4,
  1953–1978, DOI `10.1214/aop/1041903212`.
* L. Mytnik and J. Xiong, *Local extinction for superprocesses in random environments*,
  Electron. J. Probab. **12** (2007), 1349–1378, DOI `10.1214/ejp.v12-457`.
* E. Perkins, *Dawson–Watanabe superprocesses and measure-valued diffusions*, Lectures on
  Probability Theory and Statistics (Saint-Flour, 1999), Lecture Notes in Math. **1781**,
  Springer, 2002, Zbl `1020.60075`.
-/

public section

open MeasureTheory Filter Topology Laplacian TauCeti ProbabilityTheory
  CompactlySupportedContinuousMap
open scoped NNReal ENNReal CompactlySupported ZeroAtInfty SchwartzMap

namespace PaperLib.ProbabilityTheory

private lemma sq_le_one_add_pow_four (x : ℝ) : x ^ 2 ≤ 1 + x ^ 4 := by
  nlinarith [sq_nonneg (x ^ 2 - 1 / 2)]

/-! ### 1. Covariance-Mode Tail Decay and Schwartz Embedding -/

section ModeTails

private lemma abs_kernel_le_of_compact_uniform {α : Type*} [TopologicalSpace α]
    {g : α × α → ℝ} {C_g : ℝ} {h : ℕ → α → ℝ}
    (htrunc : ∀ N x y, |∑ m ∈ Finset.range N, h m x * h m y| ≤ C_g)
    (hcompact : ∀ K : Set α, IsCompact K → ∀ ε > 0,
      ∃ N₀, ∀ N ≥ N₀, ∀ x ∈ K, ∀ y ∈ K, |g (x, y) - ∑ m ∈ Finset.range N, h m x * h m y| < ε)
    (x y : α) : |g (x, y)| ≤ C_g := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hK : IsCompact ({x, y} : Set α) := (Set.toFinite ({x, y} : Set α)).isCompact
  obtain ⟨N₀, hN₀⟩ := hcompact {x, y} hK ε hε
  have h1 := hN₀ N₀ le_rfl x (by simp) y (by simp)
  have h2 := htrunc N₀ x y
  linarith [abs_sub_abs_le_abs_sub (g (x, y)) (∑ m ∈ Finset.range N₀, h m x * h m y)]

/-- Global weighted covariance-mode tail bound on an arbitrary topological space under a uniform
partial-sum bound `|∑ m < N, h m x * h m y| ≤ C_g` and compact uniform convergence. -/
theorem exists_cov_mode_tail_bound_of_abs_sum_le {α : Type*} [TopologicalSpace α]
    {g : α × α → ℝ} {C_g : ℝ} {h : ℕ → α → ℝ}
    (htrunc : ∀ N x y, |∑ m ∈ Finset.range N, h m x * h m y| ≤ C_g)
    (hcompact : ∀ K : Set α, IsCompact K → ∀ ε > 0,
      ∃ N₀, ∀ N ≥ N₀, ∀ x ∈ K, ∀ y ∈ K,
        |g (x, y) - ∑ m ∈ Finset.range N, h m x * h m y| < ε)
    {f : α → ℝ} (hf_bdd : ∃ M, ∀ x, |f x| ≤ M)
    (hf_van : Tendsto f (cocompact α) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ,
      (∀ x y, |f x * f y * (g (x, y) - ∑ m ∈ Finset.range N, h m x * h m y)| ≤ ε) ∧
      (∀ n ≥ N, ∀ x y, |f x * f y * ∑ m ∈ Finset.Ico N n, h m x * h m y| ≤ ε) := by
  rcases isEmpty_or_nonempty α with h_emp | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x _ ↦ isEmptyElim x, fun _ _ x _ ↦ isEmptyElim x⟩
  have hCg_nn : 0 ≤ C_g := by simpa using htrunc 0 x₀ x₀
  have hg_bdd : ∀ x y, |g (x, y)| ≤ C_g := abs_kernel_le_of_compact_uniform htrunc hcompact
  obtain ⟨M, hMf⟩ := hf_bdd
  have hMf_nn : 0 ≤ M := (abs_nonneg _).trans (hMf x₀)
  set η : ℝ := ε / (2 * (M + 1) * (2 * C_g + 1))
  set δ : ℝ := ε / (2 * (M + 1) ^ 2)
  have hη : 0 < η := by positivity
  have hδ : 0 < δ := by positivity
  obtain ⟨K, hK, hK_out⟩ := Filter.mem_cocompact.mp (hf_van (Metric.ball_mem_nhds 0 hη))
  have hdec : ∀ x ∉ K, |f x| ≤ η := fun x hx ↦ by
    have hmem : f x ∈ Metric.ball (0 : ℝ) η := hK_out hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
    exact hmem.le
  obtain ⟨N, hN⟩ := hcompact K hK δ hδ
  have hfar : ∀ x y, x ∉ K ∨ y ∉ K → |f x * f y| * (2 * C_g) ≤ ε := fun x y hxy ↦ by
    have hprod : |f x * f y| ≤ M * η := by
      rw [abs_mul]
      rcases hxy with hx | hy
      · rw [mul_comm]; exact mul_le_mul (hMf y) (hdec x hx) (abs_nonneg _) hMf_nn
      · exact mul_le_mul (hMf x) (hdec y hy) (abs_nonneg _) hMf_nn
    calc |f x * f y| * (2 * C_g)
        ≤ (M * η) * (2 * C_g) := mul_le_mul_of_nonneg_right hprod (by positivity)
      _ ≤ ((M + 1) * η) * (2 * C_g + 1) := mul_le_mul
          (mul_le_mul_of_nonneg_right (by linarith) hη.le) (by linarith) (by positivity)
          (by positivity)
      _ = ε / 2 := by dsimp only [η]; field_simp
      _ ≤ ε := by linarith
  refine ⟨N, fun x y ↦ ?_, fun n hn x y ↦ ?_⟩ <;> rw [abs_mul]
  · by_cases hxy : x ∈ K ∧ y ∈ K
    · have h1 : |f x * f y| ≤ M ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul (hMf x) (hMf y) (abs_nonneg _) hMf_nn
      calc |f x * f y| * |g (x, y) - ∑ m ∈ Finset.range N, h m x * h m y|
          ≤ M ^ 2 * δ := mul_le_mul h1 (hN N le_rfl x hxy.1 y hxy.2).le (abs_nonneg _) (sq_nonneg M)
        _ ≤ (M + 1) ^ 2 * δ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hMf_nn (by linarith) 2) hδ.le
        _ ≤ ε := by dsimp only [δ]; field_simp; linarith
    · have hdiff : |g (x, y) - ∑ m ∈ Finset.range N, h m x * h m y| ≤ 2 * C_g := by
        linarith [abs_sub (g (x, y)) (∑ m ∈ Finset.range N, h m x * h m y),
          hg_bdd x y, htrunc N x y]
      exact (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)).trans (hfar x y (not_and_or.mp hxy))
  · have hico : ∑ m ∈ Finset.Ico N n, h m x * h m y =
        (∑ m ∈ Finset.range n, h m x * h m y) - ∑ m ∈ Finset.range N, h m x * h m y := by
      have := Finset.sum_range_add_sum_Ico (fun m ↦ h m x * h m y) hn; linarith
    by_cases hxy : x ∈ K ∧ y ∈ K
    · have h1 : |f x * f y| ≤ M ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul (hMf x) (hMf y) (abs_nonneg _) hMf_nn
      have hdiff : |∑ m ∈ Finset.Ico N n, h m x * h m y| ≤ 2 * δ := by
        rw [hico, show (∑ m ∈ Finset.range n, h m x * h m y) -
              ∑ m ∈ Finset.range N, h m x * h m y =
            (g (x, y) - ∑ m ∈ Finset.range N, h m x * h m y) -
              (g (x, y) - ∑ m ∈ Finset.range n, h m x * h m y) by ring]
        linarith [abs_sub (g (x, y) - ∑ m ∈ Finset.range N, h m x * h m y)
          (g (x, y) - ∑ m ∈ Finset.range n, h m x * h m y),
          hN N le_rfl x hxy.1 y hxy.2, hN n hn x hxy.1 y hxy.2]
      calc |f x * f y| * |∑ m ∈ Finset.Ico N n, h m x * h m y|
          ≤ M ^ 2 * (2 * δ) := mul_le_mul h1 hdiff (abs_nonneg _) (sq_nonneg M)
        _ ≤ (M + 1) ^ 2 * (2 * δ) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hMf_nn (by linarith) 2) (by positivity)
        _ = ε := by dsimp only [δ]; field_simp
    · have hdiff : |∑ m ∈ Finset.Ico N n, h m x * h m y| ≤ 2 * C_g := by
        rw [hico]
        linarith [abs_sub (∑ m ∈ Finset.range n, h m x * h m y)
          (∑ m ∈ Finset.range N, h m x * h m y), htrunc n x y, htrunc N x y]
      exact (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)).trans (hfar x y (not_and_or.mp hxy))

/-- Global weighted covariance-mode tail bound on an arbitrary topological space: combines the
diagonal Bessel bound `∑ m < N, (h m x)^2 ≤ C_g` and compact uniform mode convergence with decay
along `cocompact α`. -/
theorem exists_cov_mode_tail_bound {α : Type*} [TopologicalSpace α]
    {g : α × α → ℝ} {C_g : ℝ} {h : ℕ → α → ℝ}
    (hsum : ∀ N x, ∑ m ∈ Finset.range N, (h m x) ^ 2 ≤ C_g)
    (hcompact : ∀ K : Set α, IsCompact K → ∀ ε > 0,
      ∃ N₀, ∀ N ≥ N₀, ∀ x ∈ K, ∀ y ∈ K,
        |g (x, y) - ∑ m ∈ Finset.range N, h m x * h m y| < ε)
    {f : α → ℝ} (hf_bdd : ∃ M, ∀ x, |f x| ≤ M)
    (hf_van : Tendsto f (cocompact α) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ,
      (∀ x y, |f x * f y * (g (x, y) - ∑ m ∈ Finset.range N, h m x * h m y)| ≤ ε) ∧
      (∀ n ≥ N, ∀ x y, |f x * f y * ∑ m ∈ Finset.Ico N n, h m x * h m y| ≤ ε) := by
  rcases isEmpty_or_nonempty α with h_emp | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x _ ↦ isEmptyElim x, fun _ _ x _ ↦ isEmptyElim x⟩
  exact exists_cov_mode_tail_bound_of_abs_sum_le
    (abs_sum_modes_mul_le hsum (by simpa using hsum 0 x₀)) hcompact hf_bdd hf_van hε

/-- Global weighted covariance-mode tail bound specialized to `C₀(α, ℝ)`. -/
theorem exists_cov_mode_tail_bound_zeroAtInfty {α : Type*} [TopologicalSpace α]
    {g : α × α → ℝ} {C_g : ℝ} {h : ℕ → α → ℝ}
    (hsum : ∀ N x, ∑ m ∈ Finset.range N, (h m x) ^ 2 ≤ C_g)
    (hcompact : ∀ K : Set α, IsCompact K → ∀ ε > 0,
      ∃ N₀, ∀ N ≥ N₀, ∀ x ∈ K, ∀ y ∈ K,
        |g (x, y) - ∑ m ∈ Finset.range N, h m x * h m y| < ε)
    (f : α →C₀ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ,
      (∀ x y, |f x * f y * (g (x, y) - ∑ m ∈ Finset.range N, h m x * h m y)| ≤ ε) ∧
      (∀ n ≥ N, ∀ x y, |f x * f y * ∑ m ∈ Finset.Ico N n, h m x * h m y| ≤ ε) :=
  exists_cov_mode_tail_bound hsum hcompact
    ⟨‖f.toBCF‖, fun x ↦ by simpa [Real.norm_eq_abs] using f.toBCF.norm_coe_le_norm x⟩
    f.zero_at_infty' hε

/-- Global weighted covariance-mode tail bound specialized to `C_c(α, ℝ)`. -/
theorem exists_cov_mode_tail_bound_compactSupport {α : Type*} [TopologicalSpace α]
    {g : α × α → ℝ} {C_g : ℝ} {h : ℕ → α → ℝ}
    (hsum : ∀ N x, ∑ m ∈ Finset.range N, (h m x) ^ 2 ≤ C_g)
    (hcompact : ∀ K : Set α, IsCompact K → ∀ ε > 0,
      ∃ N₀, ∀ N ≥ N₀, ∀ x ∈ K, ∀ y ∈ K,
        |g (x, y) - ∑ m ∈ Finset.range N, h m x * h m y| < ε)
    (f : C_c(α, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ,
      (∀ x y, |f x * f y * (g (x, y) - ∑ m ∈ Finset.range N, h m x * h m y)| ≤ ε) ∧
      (∀ n ≥ N, ∀ x y, |f x * f y * ∑ m ∈ Finset.Ico N n, h m x * h m y| ≤ ε) := by
  obtain ⟨M, hM⟩ := f.continuous.bounded_above_of_compact_support f.hasCompactSupport
  have hvan : Tendsto f (cocompact α) (𝓝 0) :=
    tendsto_const_nhds.congr' (Filter.Eventually.mono
      (Filter.mem_cocompact.mpr ⟨tsupport f, f.hasCompactSupport.isCompact, fun _ hx ↦ hx⟩)
      fun x hx ↦ (image_eq_zero_of_notMem_tsupport hx).symm)
  exact exists_cov_mode_tail_bound hsum hcompact ⟨M, fun x ↦ by simpa using hM x⟩ hvan hε

/-- Every Schwartz function on a finite-dimensional real normed space vanishes along `cocompact`. -/
theorem tendsto_cocompact_schwartz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : 𝓢(E, ℝ)) :
    Tendsto f (cocompact E) (𝓝 0) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  rw [Metric.tendsto_nhds]
  intro ε hε
  set C := (SchwartzMap.seminorm ℝ 1 0) f
  have hC : 0 ≤ C := apply_nonneg _ _
  refine Filter.mem_cocompact.mpr ⟨Metric.closedBall (0 : E) (C / ε + 1),
    isCompact_closedBall 0 _, fun x hx ↦ ?_⟩
  have hgt : C / ε + 1 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hx_pos : 0 < ‖x‖ := lt_trans (by positivity) hgt
  have hbd := SchwartzMap.norm_pow_mul_le_seminorm ℝ f 1 x
  simp only [pow_one, Real.norm_eq_abs] at hbd
  change dist (f x) 0 < ε
  rw [Real.dist_eq, sub_zero]
  have h1 : |f x| ≤ C / ‖x‖ := (le_div_iff₀ hx_pos).mpr (by simpa [mul_comm] using hbd)
  have h2 : C / ‖x‖ < ε := by
    by_cases hC0 : C = 0
    · simpa [hC0] using hε
    · have hC_pos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
      exact (div_lt_iff₀ hx_pos).mpr
        (by simpa only [mul_comm] using (div_lt_iff₀ hε).mp (by linarith))
  exact lt_of_le_of_lt h1 h2

/-- Global weighted covariance-mode tail bound specialized to Schwartz functions `𝓢(E, ℝ)`. -/
theorem exists_cov_mode_tail_bound_schwartz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : E × E → ℝ} {C_g : ℝ} {h : ℕ → E → ℝ}
    (hsum : ∀ N x, ∑ m ∈ Finset.range N, (h m x) ^ 2 ≤ C_g)
    (hcompact : ∀ K : Set E, IsCompact K → ∀ ε > 0,
      ∃ N₀, ∀ N ≥ N₀, ∀ x ∈ K, ∀ y ∈ K,
        |g (x, y) - ∑ m ∈ Finset.range N, h m x * h m y| < ε)
    (f : 𝓢(E, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ,
      (∀ x y, |f x * f y * (g (x, y) - ∑ m ∈ Finset.range N, h m x * h m y)| ≤ ε) ∧
      (∀ n ≥ N, ∀ x y, |f x * f y * ∑ m ∈ Finset.Ico N n, h m x * h m y| ≤ ε) :=
  exists_cov_mode_tail_bound hsum hcompact
    ⟨(SchwartzMap.seminorm ℝ 0 0) f, fun x ↦ by
      simpa [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ f x⟩
    (tendsto_cocompact_schwartz f) hε

/-- Every Schwartz function `f ∈ 𝓢(ℝ^d, ℝ)` belongs to `ProbabilityTheory.IsBoundedC2`. -/
theorem isBoundedC2_schwartz {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    IsBoundedC2 (f : EuclideanSpace ℝ (Fin d) → ℝ) := by
  refine ⟨f.smooth 2, ⟨(SchwartzMap.seminorm ℝ 0 0) f, fun x ↦ ?_⟩,
    ⟨(SchwartzMap.seminorm ℝ 0 1) f, fun x ↦ ?_⟩,
    ⟨(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) * (SchwartzMap.seminorm ℝ 0 2) f,
      fun x ↦ ?_⟩⟩
  · simpa [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ f x
  · rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) f]
    exact SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ f 1 x
  · rw [← Real.norm_eq_abs]
    refine (TauCeti.norm_laplacian_le (f : EuclideanSpace ℝ (Fin d) → ℝ) x).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ f 2 x

end ModeTails

/-! ### 2. Approximate Martingale and Quadratic-Variation Observables -/

section ApproxObservables

/-- Surrogate test-function martingale observable replacing `Δ f` by `f_Δ`. -/
@[expose] public noncomputable def approxTestMartingale {d : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d)))
    (f f_Δ : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  measurePairing f (X t ω) - measurePairing f (X 0 ω) -
    ∫ s in Set.Ioc (0 : ℝ≥0) t, measurePairing f_Δ (X s ω) ∂nnvolume

/-- Definitional equation for `approxTestMartingale`. -/
lemma approxTestMartingale_def {d : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d)))
    (f f_Δ : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ≥0) (ω : Ω) :
    approxTestMartingale X f f_Δ t ω =
      measurePairing f (X t ω) - measurePairing f (X 0 ω) -
        ∫ s in Set.Ioc (0 : ℝ≥0) t, measurePairing f_Δ (X s ω) ∂nnvolume := rfl

/-- At time `t = 0`, `approxTestMartingale` vanishes identically. -/
@[simp] lemma approxTestMartingale_zero {d : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d)))
    (f f_Δ : EuclideanSpace ℝ (Fin d) → ℝ) (ω : Ω) :
    approxTestMartingale X f f_Δ 0 ω = 0 := by simp [approxTestMartingale_def]

/-- Choosing `f_Δ = Δ f` recovers `superprocessTestMartingale`. -/
@[simp] lemma approxTestMartingale_laplacian {d : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ≥0) (ω : Ω) :
    approxTestMartingale X f (Δ f) t ω = superprocessTestMartingale X f t ω := rfl

/-- Surrogate finite-rank quadratic-variation observable replacing `(f ·)^2` and covariance double
integrals by `f_sq` and finitely many squared mode pairings `f_m`. -/
@[expose] public noncomputable def approxQuadVar {d : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d)))
    (f_sq : EuclideanSpace ℝ (Fin d) → ℝ) {N : ℕ}
    (f_m : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in Set.Ioc (0 : ℝ≥0) t,
    (measurePairing f_sq (X s ω) + ∑ m : Fin N, (measurePairing (f_m m) (X s ω)) ^ 2) ∂nnvolume

/-- Definitional equation for `approxQuadVar`. -/
lemma approxQuadVar_def {d : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d)))
    (f_sq : EuclideanSpace ℝ (Fin d) → ℝ) {N : ℕ}
    (f_m : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ≥0) (ω : Ω) :
    approxQuadVar X f_sq f_m t ω =
      ∫ s in Set.Ioc (0 : ℝ≥0) t,
        (measurePairing f_sq (X s ω) +
          ∑ m : Fin N, (measurePairing (f_m m) (X s ω)) ^ 2) ∂nnvolume := rfl

/-- At time `t = 0`, `approxQuadVar` vanishes identically. -/
@[simp] lemma approxQuadVar_zero {d : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d)))
    (f_sq : EuclideanSpace ℝ (Fin d) → ℝ) {N : ℕ}
    (f_m : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (ω : Ω) :
    approxQuadVar X f_sq f_m 0 ω = 0 := by simp [approxQuadVar_def]

/-- `approxTestMartingale pathMeasure f f_Δ` is strongly adapted to `pathFiltration d` for all
Borel measurable `f` and `f_Δ`. -/
theorem stronglyAdapted_approxTestMartingale {d : ℕ}
    {f f_Δ : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (hf_Δ : Measurable f_Δ) :
    StronglyAdapted (pathFiltration d) (approxTestMartingale pathMeasure f f_Δ) := fun t ↦ by
  have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)) :=
    ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have hm_t := (adapted_measurePairing_pathMeasure hf t).stronglyMeasurable
  have hm_0 := ((adapted_measurePairing_pathMeasure hf 0).mono
    ((pathFiltration d).mono (bot_le : (0 : ℝ≥0) ≤ t)) le_rfl).stronglyMeasurable
  have hint_m : StronglyMeasurable[pathFiltration d t]
      (fun ω ↦ ∫ s, measurePairing f_Δ (pathMeasure (min s t) ω)
        ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t))) :=
    @StronglyMeasurable.integral_prod_left' ℝ≥0 (PathSpace d) ℝ inferInstance
      (pathFiltration d t) (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)) _ _ _ _
      (stronglyMeasurable_measurePairing_min_prod t hf_Δ)
  have hdef : approxTestMartingale pathMeasure f f_Δ t =
      fun ω ↦ (measurePairing f (pathMeasure t ω) - measurePairing f (pathMeasure 0 ω)) -
        ∫ s, measurePairing f_Δ (pathMeasure (min s t) ω)
          ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)) := by
    ext ω; rw [approxTestMartingale_def]; congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [min_eq_left hs.2]
  rw [hdef]; exact (hm_t.sub hm_0).sub hint_m

/-- `approxQuadVar pathMeasure f_sq f_m` is strongly adapted to `pathFiltration d` for all Borel
measurable `f_sq` and `f_m`. -/
theorem stronglyAdapted_approxQuadVar {d : ℕ}
    {f_sq : EuclideanSpace ℝ (Fin d) → ℝ} {N : ℕ}
    {f_m : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_sq : Measurable f_sq) (hf_m : ∀ m, Measurable (f_m m)) :
    StronglyAdapted (pathFiltration d) (approxQuadVar pathMeasure f_sq f_m) := fun t ↦ by
  have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)) :=
    ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have hsum_meas : @Measurable (ℝ≥0 × PathSpace d) ℝ (mProd d t) _
      (fun p ↦ ∑ m : Fin N, (measurePairing (f_m m) (pathMeasure (min p.1 t) p.2)) ^ 2) := by
    let _ : MeasurableSpace (ℝ≥0 × PathSpace d) := mProd d t
    exact Finset.measurable_sum Finset.univ fun m _ ↦
      ((stronglyMeasurable_measurePairing_min_prod t (hf_m m)).measurable).pow_const 2
  have hint_m : StronglyMeasurable[pathFiltration d t]
      (fun ω ↦ ∫ s, (measurePairing f_sq (pathMeasure (min s t) ω) +
        ∑ m : Fin N, (measurePairing (f_m m) (pathMeasure (min s t) ω)) ^ 2)
        ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t))) :=
    @StronglyMeasurable.integral_prod_left' ℝ≥0 (PathSpace d) ℝ inferInstance
      (pathFiltration d t) (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)) _ _ _ _
      ((stronglyMeasurable_measurePairing_min_prod t hf_sq).add hsum_meas.stronglyMeasurable)
  have hcongr : approxQuadVar pathMeasure f_sq f_m t =
      fun ω ↦ ∫ s, (measurePairing f_sq (pathMeasure (min s t) ω) +
        ∑ m : Fin N, (measurePairing (f_m m) (pathMeasure (min s t) ω)) ^ 2)
        ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)) := by
    ext ω; rw [approxQuadVar_def]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [min_eq_left hs.2]
  rw [hcongr]; exact hint_m

end ApproxObservables

/-! ### 3. Quadratic-Variation Martingale Passage and Surrogate Stability -/

section QuadVarMartingalePassage

private lemma eq_zero_of_abs_le_mul_eps {x C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ε > 0, ε ≤ 1 → |x| ≤ C * ε) : x = 0 := by
  by_contra hx; have hpos : 0 < |x| := abs_pos.mpr hx; have hC1 : (0 : ℝ) < C + 1 := by linarith
  have h1 := h (min 1 (|x| / (2 * (C + 1)))) (lt_min zero_lt_one (by positivity)) (min_le_left _ _)
  have h2 : C * min 1 (|x| / (2 * (C + 1))) ≤ |x| / 2 := calc
    C * min 1 (|x| / (2 * (C + 1))) ≤ C * (|x| / (2 * (C + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hC
    _ ≤ (C + 1) * (|x| / (2 * (C + 1))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = |x| / 2 := by field_simp [hC1.ne']
  linarith

private lemma abs_le_one_add_pow_four (x : ℝ) : |x| ≤ 1 + x ^ 4 := by
  have := sq_le_one_add_pow_four x; nlinarith [sq_nonneg (|x| - 1), sq_abs x]

private lemma isFiniteMeasure_Ioc (u : ℝ≥0) :
    IsFiniteMeasure (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) u)) :=
  ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩

private lemma measurable_prodMk_const {d : ℕ} (u : ℝ≥0) (ω : PathSpace d) :
    @Measurable ℝ≥0 (ℝ≥0 × PathSpace d) inferInstance (mProd d u) (fun r ↦ (r, ω)) :=
  @Measurable.prodMk ℝ≥0 inferInstance ℝ≥0 (PathSpace d) inferInstance (pathFiltration d u)
    _ _ measurable_id (@measurable_const _ _ _ inferInstance _)

private lemma abs_measurePairing_sub_le {d : ℕ} (r : ℝ≥0) (ω : PathSpace d)
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ)
    {M₁ M₂ δ : ℝ} (hδ : 0 ≤ δ) (hM₁ : ∀ x, |φ x| ≤ M₁) (hM₂ : ∀ x, |ψ x| ≤ M₂)
    (hdiff : ∀ x, |φ x - ψ x| ≤ δ) :
    |measurePairing φ (pathMeasure r ω) - measurePairing ψ (pathMeasure r ω)| ≤
      δ * |evalTest .constOne r ω| := by
  have : IsFiniteMeasure (pathMeasure r ω) := isFiniteMeasure_pathMeasure r ω
  have hint1 : Integrable φ (pathMeasure r ω) := Integrable.of_bound hφ.aestronglyMeasurable M₁
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hM₁ x)
  have hint2 : Integrable ψ (pathMeasure r ω) := Integrable.of_bound hψ.aestronglyMeasurable M₂
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hM₂ x)
  rw [measurePairing_apply, measurePairing_apply, ← integral_sub hint1 hint2,
    ← measurePairing_apply]
  exact measurePairing_pathMeasure_abs_le r ω hδ hdiff

private lemma integral_Ioc_one_add_pow_four_le_pathMassDom {d : ℕ} (u : ℝ≥0) {ω : PathSpace d}
    (hcont : Continuous (fun r : ℝ≥0 ↦ evalTest .constOne r ω)) :
    ∫ r in Set.Ioc (0 : ℝ≥0) u, (1 + (evalTest .constOne r ω) ^ 4) ∂nnvolume ≤
      ((u : ℝ) + 1) * pathMassDom u ω := by
  have hfin := isFiniteMeasure_Ioc u
  have h4 : IntegrableOn (fun r : ℝ≥0 ↦ (evalTest .constOne r ω) ^ 4) (Set.Ioc 0 u) nnvolume :=
    ((hcont.pow 4).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  rw [integral_add (integrable_const (1 : ℝ)) h4.integrable, setIntegral_const, smul_eq_mul,
    Measure.real_def, TauCeti.nnvolume_Ioc, ENNReal.coe_toReal, mul_one, tsub_zero]
  have hpos : ∀ s, 0 ≤ (evalTest .constOne s ω) ^ 4 := fun _ ↦ by positivity
  have hI : 0 ≤ ∫ s in Set.Ioc (0 : ℝ≥0) u, (evalTest .constOne s ω) ^ 4 ∂nnvolume :=
    integral_nonneg fun _ ↦ by positivity
  change _ ≤ ((u : ℝ) + 1) *
    (1 + (evalTest .constOne u ω) ^ 4 + (evalTest .constOne 0 ω) ^ 4 + _)
  nlinarith [NNReal.coe_nonneg u, hpos u, hpos 0]

private lemma integral_Ioc_abs_evalTest_sq_le_pathMassDom {d : ℕ} (u : ℝ≥0) {ω : PathSpace d}
    (hcont : Continuous (fun r : ℝ≥0 ↦ evalTest .constOne r ω)) :
    (∫ r in Set.Ioc (0 : ℝ≥0) u, |evalTest .constOne r ω| ∂nnvolume) ^ 2 ≤
      ((u : ℝ) ^ 2 + (u : ℝ)) * pathMassDom u ω := by
  have hfin := isFiniteMeasure_Ioc u
  have h2 : IntegrableOn (fun r : ℝ≥0 ↦ (evalTest .constOne r ω) ^ 2) (Set.Ioc 0 u) nnvolume :=
    ((hcont.pow 2).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have h4 : IntegrableOn (fun r : ℝ≥0 ↦ 1 + (evalTest .constOne r ω) ^ 4)
      (Set.Ioc 0 u) nnvolume := (integrable_const (1 : ℝ)).add
    (((hcont.pow 4).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self).integrable
  have hcs := (abs_integral_mul_le_sqrt (ν := nnvolume.restrict (Set.Ioc (0 : ℝ≥0) u))
    (f := fun _ ↦ (1 : ℝ)) (g := fun r ↦ |evalTest .constOne r ω|)
    aestronglyMeasurable_const hcont.abs.aestronglyMeasurable
    (by simpa only [one_pow] using integrable_const (1 : ℝ))
    (by simpa only [sq_abs] using h2.integrable)).2
  simp only [one_mul, one_pow, sq_abs] at hcs
  rw [abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _), integral_const, smul_eq_mul,
    mul_one, Measure.real_def, Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc,
    ENNReal.coe_toReal, tsub_zero] at hcs
  have h1 := pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _) hcs 2
  rw [mul_pow, Real.sq_sqrt (NNReal.coe_nonneg u),
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at h1
  have hint2 := (integral_mono h2.integrable h4.integrable fun _ ↦
    sq_le_one_add_pow_four _).trans (integral_Ioc_one_add_pow_four_le_pathMassDom u hcont)
  exact (h1.trans (mul_le_mul_of_nonneg_left hint2 (NNReal.coe_nonneg u))).trans_eq (by ring)

private lemma pathMeasure_real_univ_le {d : ℕ} (r : ℝ≥0) (ω : PathSpace d) :
    (pathMeasure r ω).real Set.univ ≤ |evalTest .constOne r ω| := by
  have h1 := measurePairing_pathMeasure_abs_le (f := fun _ ↦ (1 : ℝ)) r ω zero_le_one
    fun _ ↦ by norm_num
  have heq : measurePairing (fun _ ↦ (1 : ℝ)) (pathMeasure r ω) =
      (pathMeasure r ω).real Set.univ := by
    rw [measurePairing_apply, integral_const, smul_eq_mul, mul_one]
  rwa [heq, one_mul, abs_of_nonneg measureReal_nonneg] at h1

private lemma integrableOn_measurePairing_Ioc {d : ℕ} (u : ℝ≥0) {ω : PathSpace d}
    (hcont : Continuous (fun r : ℝ≥0 ↦ evalTest .constOne r ω))
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh_meas : Measurable h)
    {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ x, |h x| ≤ M) :
    IntegrableOn (fun r : ℝ≥0 ↦ measurePairing h (pathMeasure r ω))
      (Set.Ioc 0 u) nnvolume := by
  have habs : IntegrableOn (fun r : ℝ≥0 ↦ |evalTest .constOne r ω|) (Set.Ioc 0 u) nnvolume :=
    (hcont.abs.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hm : Measurable (fun r : ℝ≥0 ↦ measurePairing h (pathMeasure (min r u) ω)) :=
    (stronglyMeasurable_measurePairing_min_prod u hh_meas).measurable.comp
      (measurable_prodMk_const u ω)
  refine (habs.const_mul M).mono'
    (hm.aestronglyMeasurable.congr (ae_restrict_of_forall_mem measurableSet_Ioc
      fun r hr ↦ by dsimp only; rw [min_eq_left hr.2]))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun r _ ↦ by
      rw [Real.norm_eq_abs]; exact measurePairing_pathMeasure_abs_le r ω hM_nn hM)

private lemma abs_double_integral_kernel_le {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    {K : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_cont : Continuous K) {B : ℝ} (hK_bdd : ∀ x y, |K (x, y)| ≤ B) :
    (∀ x, Integrable (fun y ↦ K (x, y)) ν) ∧
    Integrable (fun x ↦ ∫ y, K (x, y) ∂ν) ν ∧
    |∫ x, (∫ y, K (x, y) ∂ν) ∂ν| ≤ B * (ν.real Set.univ) ^ 2 := by
  have hy : ∀ x, Integrable (fun y ↦ K (x, y)) ν := fun x ↦ Integrable.of_bound
    (hK_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable B
    (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hK_bdd x y)
  have hinner : ∀ x, |∫ y, K (x, y) ∂ν| ≤ B * ν.real Set.univ := fun x ↦
    (abs_integral_le_integral_abs).trans <|
      (integral_mono (hy x).abs (integrable_const B) fun y ↦ hK_bdd x y).trans_eq
        (by rw [integral_const, smul_eq_mul, mul_comm])
  have hx : Integrable (fun x ↦ ∫ y, K (x, y) ∂ν) ν := Integrable.of_bound
    (hK_cont.stronglyMeasurable.integral_prod_right').aestronglyMeasurable (B * ν.real Set.univ)
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hinner x)
  exact ⟨hy, hx, (abs_integral_le_integral_abs).trans <|
    (integral_mono hx.abs (integrable_const _) hinner).trans_eq
      (by rw [integral_const, smul_eq_mul]; ring)⟩

private lemma integrableOn_cov_integrand_Ioc {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsEnvironmentCovariance g) {C_g : ℝ} (hCg_nn : 0 ≤ C_g) (hg_bdd : ∀ p, |g p| ≤ C_g)
    (u : ℝ≥0) {ω : PathSpace d}
    (hcont : Continuous (fun r : ℝ≥0 ↦ evalTest .constOne r ω))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M_f : ℝ} (hMf_nn : 0 ≤ M_f) (hMf : ∀ x, |f x| ≤ M_f) :
    IntegrableOn (fun r : ℝ≥0 ↦
      ∫ x, (∫ y, g (x, y) * f x * f y ∂(pathMeasure r ω)) ∂(pathMeasure r ω))
      (Set.Ioc 0 u) nnvolume := by
  obtain ⟨_, h, hCg'_nn, _, hh_cont, _, htrunc, hlim_g, _, _⟩ := exists_covariance_modes hg
  have h2 : IntegrableOn (fun r : ℝ≥0 ↦ (evalTest .constOne r ω) ^ 2) (Set.Ioc 0 u) nnvolume :=
    ((hcont.pow 2).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hm_mode : ∀ N : ℕ, Measurable (fun r : ℝ≥0 ↦ ∑ m ∈ Finset.range N,
      (measurePairing (fun x ↦ h m x * f x) (pathMeasure (min r u) ω)) ^ 2) := fun N ↦ by
    induction N with
    | zero => simp [measurable_const]
    | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (((stronglyMeasurable_measurePairing_min_prod u
        ((hh_cont N).measurable.mul hf_meas)).measurable.comp
        (measurable_prodMk_const u ω)).pow_const 2)
  have hm_cov : Measurable (fun r : ℝ≥0 ↦
      ∫ x, (∫ y, g (x, y) * f x * f y ∂(pathMeasure (min r u) ω)) ∂(pathMeasure (min r u) ω)) :=
    measurable_of_tendsto_metrizable hm_mode (tendsto_pi_nhds.mpr fun r ↦ by
      have := isFiniteMeasure_pathMeasure (min r u) ω
      exact tendsto_cov_mode_sum_measurePairing hCg'_nn hh_cont htrunc hlim_g _ hf_meas hMf_nn hMf)
  refine (h2.const_mul (C_g * M_f ^ 2)).mono'
    (hm_cov.aestronglyMeasurable.congr (ae_restrict_of_forall_mem measurableSet_Ioc
      fun r hr ↦ by dsimp only; rw [min_eq_left hr.2]))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun r _ ↦ ?_)
  rw [Real.norm_eq_abs, ← sq_abs (evalTest .constOne r ω)]
  exact (abs_double_integral_cov_le hg.1 hCg_nn hg_bdd (pathMeasure r ω)
    hf_meas hMf_nn hMf).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ measureReal_nonneg (pathMeasure_real_univ_le r ω) 2) (by positivity))

private lemma tendsto_measurePairing_of_seq {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    {F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {F_lim : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_meas : ∀ k, Measurable (F k)) {M : ℝ} (hM : ∀ k x, |F k x| ≤ M)
    (hlim : ∀ x, Tendsto (fun k ↦ F k x) atTop (𝓝 (F_lim x))) :
    Tendsto (fun k ↦ measurePairing (F k) ν) atTop (𝓝 (measurePairing F_lim ν)) := by
  simp_rw [measurePairing_apply]
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ M)
    (fun k ↦ (hF_meas k).aestronglyMeasurable) (integrable_const M)
    (fun k ↦ ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hM k x) (ae_of_all _ hlim)

private lemma tendsto_double_integral_cov_of_seq {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cont : Continuous g) {C_g : ℝ} (hCg_nn : 0 ≤ C_g) (hg_bdd : ∀ p, |g p| ≤ C_g)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    {f_k : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfk_cont : ∀ k, Continuous (f_k k)) {M₀ : ℝ} (hM₀ : ∀ k x, |f_k k x| ≤ M₀)
    (hlim_f : ∀ x, Tendsto (fun k ↦ f_k k x) atTop (𝓝 (f x))) :
    Tendsto (fun k ↦ ∫ x, (∫ y, g (x, y) * f_k k x * f_k k y ∂ν) ∂ν) atTop
      (𝓝 (∫ x, (∫ y, g (x, y) * f x * f y ∂ν) ∂ν)) := by
  have hK_bdd : ∀ k x y, |g (x, y) * f_k k x * f_k k y| ≤ C_g * M₀ ^ 2 := fun k x y ↦ by
    rw [abs_mul, abs_mul, sq, ← mul_assoc]
    exact mul_le_mul (mul_le_mul (hg_bdd (x, y)) (hM₀ k x) (abs_nonneg _) hCg_nn)
      (hM₀ k y) (abs_nonneg _) (mul_nonneg hCg_nn ((abs_nonneg _).trans (hM₀ k x)))
  have hK_c : ∀ k, Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      g p * f_k k p.1 * f_k k p.2) :=
    fun k ↦ (hg_cont.mul ((hfk_cont k).comp continuous_fst)).mul ((hfk_cont k).comp continuous_snd)
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ C_g * M₀ ^ 2 * ν.real Set.univ)
    (fun k ↦ ((hK_c k).stronglyMeasurable.integral_prod_right' (ν := ν)).aestronglyMeasurable)
    (integrable_const _) (fun k ↦ ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_integral_le_integral_abs).trans <| (integral_mono
        ((abs_double_integral_kernel_le ν (hK_c k) (hK_bdd k)).1 x).abs (integrable_const _)
        (fun y ↦ hK_bdd k x y)).trans_eq (by rw [integral_const, smul_eq_mul, mul_comm]))
    (ae_of_all _ fun x ↦ tendsto_integral_of_dominated_convergence (fun _ ↦ C_g * M₀ ^ 2)
      (fun k ↦ (((hg_cont.comp (continuous_const.prodMk continuous_id)).mul
        continuous_const).mul (hfk_cont k)).aestronglyMeasurable)
      (integrable_const _)
      (fun k ↦ ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hK_bdd k x y)
      (ae_of_all _ fun y ↦ (tendsto_const_nhds.mul (hlim_f x)).mul (hlim_f y)))

private lemma tendsto_cocompact_of_tendsto_zero_at_infinity {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hvan : ∀ ε > 0, ∃ R > 0, ∀ x : EuclideanSpace ℝ (Fin d), R ≤ ‖x‖ → |F x| ≤ ε) :
    Tendsto F (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, _, hR⟩ := hvan (ε / 2) (half_pos hε)
  refine Filter.mem_cocompact.mpr ⟨Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
    isCompact_closedBall 0 R, fun x hx ↦ ?_⟩
  have hgt : R < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  change dist (F x) 0 < ε; rw [Real.dist_eq, sub_zero]
  exact (hR x hgt.le).trans_lt (half_lt_self hε)

private noncomputable def qvErrCoeff (C_g M_f M_Δ : ℝ) (u : ℝ≥0) : ℝ :=
  3 * (2 * M_f ^ 2 + M_Δ ^ 2 * ((u : ℝ) ^ 2 + (u : ℝ))) + 2 * ((u : ℝ) ^ 2 + (u : ℝ)) +
    (3 + 2 * Real.sqrt C_g * M_f) * ((u : ℝ) + 1)

private lemma qvErrCoeff_nonneg {C_g M_f M_Δ : ℝ} (hMf : 0 ≤ M_f) (u : ℝ≥0) :
    0 ≤ qvErrCoeff C_g M_f M_Δ u := by
  dsimp only [qvErrCoeff]; have hu : 0 ≤ (u : ℝ) := u.2; positivity

private lemma abs_superprocessTestMartingale_sub_approx_le {d : ℕ}
    {f f_Δ : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsBoundedC2 f)
    {M_Δ : ℝ} (hMΔ : ∀ x, |Δ f x| ≤ M_Δ) (hf_Δ : Measurable f_Δ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hΔ : ∀ x, |Δ f x - f_Δ x| ≤ ε)
    (u : ℝ≥0) {ω : PathSpace d}
    (hcont : Continuous (fun r : ℝ≥0 ↦ evalTest .constOne r ω)) :
    |superprocessTestMartingale pathMeasure f u ω -
        approxTestMartingale pathMeasure f f_Δ u ω| ≤
      ε * ∫ r in Set.Ioc (0 : ℝ≥0) u, |evalTest .constOne r ω| ∂nnvolume := by
  have hMΔ_nn : 0 ≤ M_Δ := (abs_nonneg _).trans (hMΔ 0)
  have hfΔ_bdd : ∀ x, |f_Δ x| ≤ M_Δ + 1 := fun x ↦ by
    have h1 := abs_sub_abs_le_abs_sub (f_Δ x) (Δ f x); rw [abs_sub_comm] at h1
    linarith [hΔ x, hMΔ x, hε1]
  have hI1 := integrableOn_measurePairing_Ioc u hcont hf.1.continuous_laplacian.measurable
    hMΔ_nn hMΔ
  have hI2 := integrableOn_measurePairing_Ioc u hcont hf_Δ (by positivity) hfΔ_bdd
  have habs : IntegrableOn (fun r : ℝ≥0 ↦ |evalTest .constOne r ω|) (Set.Ioc 0 u) nnvolume :=
    (hcont.abs.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  rw [show superprocessTestMartingale pathMeasure f u ω -
      approxTestMartingale pathMeasure f f_Δ u ω = ∫ r in Set.Ioc (0 : ℝ≥0) u,
        (measurePairing f_Δ (pathMeasure r ω) - measurePairing (Δ f) (pathMeasure r ω)) ∂nnvolume
      from by rw [superprocessTestMartingale_def, approxTestMartingale_def,
        integral_sub hI2.integrable hI1.integrable]; ring]
  refine (abs_integral_le_integral_abs).trans
    ((integral_mono (hI2.sub hI1).abs (habs.const_mul ε) fun r ↦ abs_measurePairing_sub_le r ω
      hf_Δ hf.1.continuous_laplacian.measurable hε.le hfΔ_bdd hMΔ
      fun x ↦ by rw [abs_sub_comm]; exact hΔ x).trans_eq (integral_const_mul _ _))

private lemma abs_superprocessQuadVar_sub_approx_le {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsEnvironmentCovariance g) {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_cont : ∀ m, Continuous (h m)) (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (hg_bdd : ∀ p, |g p| ≤ C_g) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsBoundedC2 f)
    {M_f : ℝ} (hMf : ∀ x, |f x| ≤ M_f) {N : ℕ} {f_sq : EuclideanSpace ℝ (Fin d) → ℝ}
    {f_m : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf_sq : Measurable f_sq)
    (hf_m : ∀ m, Measurable (f_m m)) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hsq : ∀ x, |(f x) ^ 2 - f_sq x| ≤ ε)
    (hm : ∀ m : Fin N, ∀ x, |h m.1 x * f x - f_m m x| ≤ ε / ((N : ℝ) + 1))
    (htail : ∀ x y, |f x * f y * (g (x, y) - ∑ m ∈ Finset.range N, h m x * h m y)| ≤ ε)
    (u : ℝ≥0) {ω : PathSpace d}
    (hcont : Continuous (fun r : ℝ≥0 ↦ evalTest .constOne r ω)) :
    |superprocessQuadVar g pathMeasure f u ω - approxQuadVar pathMeasure f_sq f_m u ω| ≤
      (3 + 2 * Real.sqrt C_g * M_f) * ((u : ℝ) + 1) * ε * pathMassDom u ω := by
  have hCg_nn : 0 ≤ C_g := by simpa using hsum 0 0
  have htrunc := abs_sum_modes_mul_le hsum hCg_nn
  have hMf_nn : 0 ≤ M_f := (abs_nonneg _).trans (hMf 0)
  have hfin := isFiniteMeasure_Ioc u
  have hfx2_bd : ∀ x, |(f x) ^ 2| ≤ M_f ^ 2 := fun x ↦ by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hMf x) 2
  have hf_sq_bdd : ∀ x, |f_sq x| ≤ M_f ^ 2 + 1 := fun x ↦ by
    have h1 := abs_sub_abs_le_abs_sub (f_sq x) ((f x) ^ 2); rw [abs_sub_comm] at h1
    linarith [hfx2_bd x, hsq x, hε1]
  have hhm_bd : ∀ (m : Fin N) x, |h m.1 x * f x| ≤ Real.sqrt C_g * M_f := fun m x ↦ by
    rw [abs_mul]; exact mul_le_mul (abs_mode_le_sqrt hsum m.1 x) (hMf x)
      (abs_nonneg _) (Real.sqrt_nonneg _)
  have hf_m_bdd : ∀ m x, |f_m m x| ≤ Real.sqrt C_g * M_f + 1 := fun m x ↦ by
    have hdiv1 : ε / ((N : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have h1 := abs_sub_abs_le_abs_sub (f_m m x) (h m.1 x * f x); rw [abs_sub_comm] at h1
    linarith [hhm_bd m x, hm m x]
  have h2_int : IntegrableOn (fun r : ℝ≥0 ↦ (evalTest .constOne r ω) ^ 2) (Set.Ioc 0 u) nnvolume :=
    ((hcont.pow 2).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hQ_int : IntegrableOn (fun r : ℝ≥0 ↦ measurePairing (fun x ↦ (f x) ^ 2) (pathMeasure r ω) +
      ∫ x, (∫ y, g (x, y) * f x * f y ∂(pathMeasure r ω)) ∂(pathMeasure r ω))
      (Set.Ioc 0 u) nnvolume :=
    (integrableOn_measurePairing_Ioc u hcont (hf.continuous.measurable.pow_const 2)
      (sq_nonneg M_f) hfx2_bd).add
      (integrableOn_cov_integrand_Ioc hg hCg_nn hg_bdd u hcont hf.continuous.measurable hMf_nn hMf)
  have hA_sum_int : IntegrableOn (fun r : ℝ≥0 ↦
      ∑ m : Fin N, (measurePairing (f_m m) (pathMeasure r ω)) ^ 2) (Set.Ioc 0 u) nnvolume :=
    integrable_finsetSum _ fun m _ ↦ (h2_int.const_mul ((Real.sqrt C_g * M_f + 1) ^ 2)).mono'
      ((((stronglyMeasurable_measurePairing_min_prod u (hf_m m)).measurable.comp
        (measurable_prodMk_const u ω)).pow_const 2).aestronglyMeasurable.congr
        (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ by
          dsimp only [Function.comp_apply]; rw [min_eq_left hr.2]))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs,
          ← sq_abs (evalTest .constOne r ω)]
        exact (pow_le_pow_left₀ (abs_nonneg _) (measurePairing_pathMeasure_abs_le r ω
          (by positivity) (hf_m_bdd m)) 2).trans_eq (by ring))
  have hA_int : IntegrableOn (fun r : ℝ≥0 ↦ measurePairing f_sq (pathMeasure r ω) +
      ∑ m : Fin N, (measurePairing (f_m m) (pathMeasure r ω)) ^ 2)
      (Set.Ioc 0 u) nnvolume :=
    (integrableOn_measurePairing_Ioc u hcont hf_sq (by positivity) hf_sq_bdd).add hA_sum_int
  have h4_int : IntegrableOn (fun r : ℝ≥0 ↦ 1 + (evalTest .constOne r ω) ^ 4)
      (Set.Ioc 0 u) nnvolume := (integrable_const (1 : ℝ)).add
    (((hcont.pow 4).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self).integrable
  rw [superprocessQuadVar_def, approxQuadVar_def,
    ← integral_sub hQ_int.integrable hA_int.integrable]
  have hpw : ∀ r : ℝ≥0,
      |(measurePairing (fun x ↦ (f x) ^ 2) (pathMeasure r ω) +
          ∫ x, (∫ y, g (x, y) * f x * f y ∂(pathMeasure r ω)) ∂(pathMeasure r ω)) -
        (measurePairing f_sq (pathMeasure r ω) +
          ∑ m : Fin N, (measurePairing (f_m m) (pathMeasure r ω)) ^ 2)| ≤
        (3 + 2 * Real.sqrt C_g * M_f) * ε * (1 + (evalTest .constOne r ω) ^ 4) := fun r ↦ by
    set ν := pathMeasure r ω; have : IsFiniteMeasure ν := isFiniteMeasure_pathMeasure r ω
    have hpart1 := abs_measurePairing_sub_le r ω (hf.continuous.measurable.pow_const 2) hf_sq
      hε.le hfx2_bd hf_sq_bdd hsq
    let K₁ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ g p * f p.1 * f p.2
    let K₂ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun p ↦ (∑ m ∈ Finset.range N, h m p.1 * h m p.2) * f p.1 * f p.2
    let K : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun p ↦ f p.1 * f p.2 * (g p - ∑ m ∈ Finset.range N, h m p.1 * h m p.2)
    obtain ⟨h1y, h1x, _⟩ := abs_double_integral_kernel_le ν (K := K₁)
      (by have := hg.1; have := hf.continuous; fun_prop) (B := C_g * M_f ^ 2) fun x y ↦ by
        dsimp only [K₁]; rw [abs_mul, abs_mul, sq, ← mul_assoc]
        exact mul_le_mul (mul_le_mul (hg_bdd (x, y)) (hMf x) (abs_nonneg _) hCg_nn)
          (hMf y) (abs_nonneg _) (by positivity)
    obtain ⟨h2y, h2x, _⟩ := abs_double_integral_kernel_le ν (K := K₂)
      (by have := hf.continuous; fun_prop) (B := C_g * M_f ^ 2) fun x y ↦ by
        dsimp only [K₂]; rw [abs_mul, abs_mul, sq, ← mul_assoc]
        exact mul_le_mul (mul_le_mul (htrunc N x y) (hMf x) (abs_nonneg _) hCg_nn)
          (hMf y) (abs_nonneg _) (by positivity)
    obtain ⟨_, _, hK_bd⟩ := abs_double_integral_kernel_le ν (K := K)
      (by have := hg.1; have := hf.continuous; fun_prop) htail
    have hpart2 : |∫ x, (∫ y, g (x, y) * f x * f y ∂ν) ∂ν -
        ∑ m : Fin N, (measurePairing (fun x ↦ h m.1 x * f x) ν) ^ 2| ≤
        ε * (evalTest .constOne r ω) ^ 2 := by
      rw [show ∑ m : Fin N, (measurePairing (fun x ↦ h m.1 x * f x) ν) ^ 2 =
          ∑ m ∈ Finset.range N, (measurePairing (fun x ↦ h m x * f x) ν) ^ 2 from
          Fin.sum_univ_eq_sum_range (fun m ↦ (measurePairing (fun x ↦ h m x * f x) ν) ^ 2) N,
        cov_mode_sum_eq_double_integral hh_cont htrunc ν hf.continuous.measurable hMf N]
      have hsub_eq : (∫ x, (∫ y, g (x, y) * f x * f y ∂ν) ∂ν) -
          ∫ x, (∫ y, (∑ m ∈ Finset.range N, h m x * h m y) * f x * f y ∂ν) ∂ν =
          ∫ x, (∫ y, K (x, y) ∂ν) ∂ν := by
        change (∫ x, (∫ y, K₁ (x, y) ∂ν) ∂ν) - ∫ x, (∫ y, K₂ (x, y) ∂ν) ∂ν = _
        rw [← integral_sub h1x h2x]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only; rw [← integral_sub (h1y x) (h2y x)]
        exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only [K₁, K₂, K]; ring)
      rw [hsub_eq, ← sq_abs (evalTest .constOne r ω)]
      exact hK_bd.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ measureReal_nonneg (pathMeasure_real_univ_le r ω) 2) hε.le)
    have hpart3 : |∑ m : Fin N, (measurePairing (fun x ↦ h m.1 x * f x) ν) ^ 2 -
        ∑ m : Fin N, (measurePairing (f_m m) ν) ^ 2| ≤
        ε * (2 * Real.sqrt C_g * M_f + 1) * (evalTest .constOne r ω) ^ 2 :=
      (abs_sum_sq_sub_sum_sq_le hε.le hε1 (abs_nonneg _) (by positivity)
        (fun m ↦ measurePairing_pathMeasure_abs_le r ω (by positivity) (hhm_bd m))
        (fun m ↦ abs_measurePairing_sub_le r ω
          ((hh_cont m.1).mul hf.continuous : Continuous fun x ↦ h m.1 x * f x).measurable
          (hf_m m) (by positivity) (hhm_bd m) (hf_m_bdd m) (hm m))).trans_eq
        (by rw [sq_abs]; ring)
    have hrew : (measurePairing (fun x ↦ (f x) ^ 2) ν + ∫ x, (∫ y, g (x, y) * f x * f y ∂ν) ∂ν) -
          (measurePairing f_sq ν + ∑ m : Fin N, (measurePairing (f_m m) ν) ^ 2) =
        (measurePairing (fun x ↦ (f x) ^ 2) ν - measurePairing f_sq ν) +
        ((∫ x, (∫ y, g (x, y) * f x * f y ∂ν) ∂ν -
          ∑ m : Fin N, (measurePairing (fun x ↦ h m.1 x * f x) ν) ^ 2) +
         (∑ m : Fin N, (measurePairing (fun x ↦ h m.1 x * f x) ν) ^ 2 -
          ∑ m : Fin N, (measurePairing (f_m m) ν) ^ 2)) := by ring
    have htri := hrew ▸ (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    have hA := mul_le_mul_of_nonneg_left (abs_le_one_add_pow_four (evalTest .constOne r ω)) hε.le
    have hB := mul_le_mul_of_nonneg_left (sq_le_one_add_pow_four (evalTest .constOne r ω))
      (by positivity : 0 ≤ ε * (2 + 2 * Real.sqrt C_g * M_f))
    linarith
  calc _ ≤ ∫ r in Set.Ioc (0 : ℝ≥0) u,
        (3 + 2 * Real.sqrt C_g * M_f) * ε * (1 + (evalTest .constOne r ω) ^ 4) ∂nnvolume :=
      (abs_integral_le_integral_abs).trans
        (integral_mono (hQ_int.sub hA_int).abs (h4_int.const_mul _) hpw)
    _ ≤ (3 + 2 * Real.sqrt C_g * M_f) * ε * (((u : ℝ) + 1) * pathMassDom u ω) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_Ioc_one_add_pow_four_le_pathMassDom u hcont)
        (by positivity)
    _ = (3 + 2 * Real.sqrt C_g * M_f) * ((u : ℝ) + 1) * ε * pathMassDom u ω := by ring

private lemma abs_sq_sub_qv_diff_le {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsEnvironmentCovariance g) {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_cont : ∀ m, Continuous (h m)) (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (hg_bdd : ∀ p, |g p| ≤ C_g) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsBoundedC2 f)
    {M_f M_Δ : ℝ} (hMf : ∀ x, |f x| ≤ M_f) (hMΔ : ∀ x, |Δ f x| ≤ M_Δ)
    {N : ℕ} {f_Δ f_sq : EuclideanSpace ℝ (Fin d) → ℝ} {f_m : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {ε : ℝ} (hf_Δ : Measurable f_Δ) (hf_sq : Measurable f_sq) (hf_m : ∀ m, Measurable (f_m m))
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hΔ : ∀ x, |Δ f x - f_Δ x| ≤ ε)
    (hsq : ∀ x, |(f x) ^ 2 - f_sq x| ≤ ε)
    (hm : ∀ m : Fin N, ∀ x, |h m.1 x * f x - f_m m x| ≤ ε / ((N : ℝ) + 1))
    (htail : ∀ x y, |f x * f y * (g (x, y) - ∑ m ∈ Finset.range N, h m x * h m y)| ≤ ε)
    (u : ℝ≥0) {ω : PathSpace d} (hcont : Continuous (fun r : ℝ≥0 ↦ evalTest .constOne r ω)) :
    |((superprocessTestMartingale pathMeasure f u ω) ^ 2 -
        superprocessQuadVar g pathMeasure f u ω) -
      ((approxTestMartingale pathMeasure f f_Δ u ω) ^ 2 -
        approxQuadVar pathMeasure f_sq f_m u ω)| ≤
      qvErrCoeff C_g M_f M_Δ u * ε * pathMassDom u ω := by
  have hMf_nn : 0 ≤ M_f := (abs_nonneg _).trans (hMf 0)
  have hMΔ_nn : 0 ≤ M_Δ := (abs_nonneg _).trans (hMΔ 0)
  set Mu := superprocessTestMartingale pathMeasure f u ω
  set Map := approxTestMartingale pathMeasure f f_Δ u ω
  set Iu := ∫ r in Set.Ioc (0 : ℝ≥0) u, |evalTest .constOne r ω| ∂nnvolume
  have hdM := abs_superprocessTestMartingale_sub_approx_le hf hMΔ hf_Δ hε hε1 hΔ u hcont
  have hIu_sq := integral_Ioc_abs_evalTest_sq_le_pathMassDom u hcont
  have hMu_sq := superprocessTestMartingale_sq_le_pathMassDom hf hMf_nn hMΔ_nn hMf hMΔ u hcont
  have hM_sq_diff : |Mu ^ 2 - Map ^ 2| ≤
      (3 * (2 * M_f ^ 2 + M_Δ ^ 2 * ((u : ℝ) ^ 2 + (u : ℝ))) + 2 * ((u : ℝ) ^ 2 + (u : ℝ))) *
        ε * pathMassDom u ω := by
    have htri := abs_sub (2 * Mu * (Mu - Map)) ((Mu - Map) ^ 2)
    rw [abs_of_nonneg (sq_nonneg (Mu - Map)), abs_mul, abs_mul,
      show |(2 : ℝ)| = 2 by norm_num] at htri
    have hyoung : 2 * |Mu| * Iu ≤ Mu ^ 2 + Iu ^ 2 := by nlinarith [sq_nonneg (|Mu| - Iu), sq_abs Mu]
    have hsq_dm : (Mu - Map) ^ 2 ≤ ε * Iu ^ 2 := by
      have h1 : (Mu - Map) ^ 2 ≤ (ε * Iu) ^ 2 := by
        rw [← sq_abs (Mu - Map)]; exact pow_le_pow_left₀ (abs_nonneg _) hdM 2
      have h2 : ε ^ 2 ≤ ε := by nlinarith
      nlinarith [sq_nonneg Iu]
    have hcross : 2 * |Mu| * |Mu - Map| ≤ ε * (2 * |Mu| * Iu) :=
      (mul_le_mul_of_nonneg_left hdM (by positivity)).trans_eq (by ring)
    have h2mu := mul_le_mul_of_nonneg_left hyoung hε.le
    have hbd1 := mul_le_mul_of_nonneg_left (by linarith : Mu ^ 2 + 2 * Iu ^ 2 ≤
      (3 * (2 * M_f ^ 2 + M_Δ ^ 2 * ((u : ℝ) ^ 2 + (u : ℝ))) + 2 * ((u : ℝ) ^ 2 + (u : ℝ))) *
        pathMassDom u ω) hε.le
    rw [show Mu ^ 2 - Map ^ 2 = 2 * Mu * (Mu - Map) - (Mu - Map) ^ 2 by ring]
    linarith
  have hQ_diff := abs_superprocessQuadVar_sub_approx_le hg hh_cont hsum hg_bdd hf hMf hf_sq
    hf_m hε hε1 hsq hm htail u hcont
  rw [show (Mu ^ 2 - superprocessQuadVar g pathMeasure f u ω) -
    (Map ^ 2 - approxQuadVar pathMeasure f_sq f_m u ω) = (Mu ^ 2 - Map ^ 2) -
    (superprocessQuadVar g pathMeasure f u ω - approxQuadVar pathMeasure f_sq f_m u ω) by ring]
  have := abs_sub (Mu ^ 2 - Map ^ 2)
    (superprocessQuadVar g pathMeasure f u ω - approxQuadVar pathMeasure f_sq f_m u ω)
  dsimp only [qvErrCoeff]; linarith

private lemma abs_integral_mul_sq_sub_qv_diff_le {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsEnvironmentCovariance g) {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_cont : ∀ m, Continuous (h m)) (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (hg_bdd : ∀ p, |g p| ≤ C_g) {P : Measure (PathSpace d)} {φ : ℕ → ℕ}
    (hlim : IsChainWeakLimit μ C_g h P φ) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsBoundedC2 f)
    {M_f M_Δ : ℝ} (hMf : ∀ x, |f x| ≤ M_f) (hMΔ : ∀ x, |Δ f x| ≤ M_Δ) {s t : ℝ≥0}
    {Φ : PathSpace d → ℝ} {M_Φ : ℝ} (hΦ_meas : Measurable Φ) (hΦ_bdd : ∀ ω, |Φ ω| ≤ M_Φ)
    {N : ℕ} {f_Δ f_sq : EuclideanSpace ℝ (Fin d) → ℝ} {f_m : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {ε : ℝ} (hf_Δ : Measurable f_Δ) (hf_sq : Measurable f_sq) (hf_m : ∀ m, Measurable (f_m m))
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hΔ : ∀ x, |Δ f x - f_Δ x| ≤ ε)
    (hsq : ∀ x, |(f x) ^ 2 - f_sq x| ≤ ε)
    (hm : ∀ m : Fin N, ∀ x, |h m.1 x * f x - f_m m x| ≤ ε / ((N : ℝ) + 1))
    (htail : ∀ x y, |f x * f y * (g (x, y) - ∑ m ∈ Finset.range N, h m x * h m y)| ≤ ε) :
    |∫ ω, Φ ω *
        (((superprocessTestMartingale pathMeasure f t ω) ^ 2 -
            superprocessQuadVar g pathMeasure f t ω) -
          ((superprocessTestMartingale pathMeasure f s ω) ^ 2 -
            superprocessQuadVar g pathMeasure f s ω)) ∂P -
      ∫ ω, Φ ω *
        (((approxTestMartingale pathMeasure f f_Δ t ω) ^ 2 -
            approxQuadVar pathMeasure f_sq f_m t ω) -
          ((approxTestMartingale pathMeasure f f_Δ s ω) ^ 2 -
            approxQuadVar pathMeasure f_sq f_m s ω)) ∂P| ≤
      M_Φ * (qvErrCoeff C_g M_f M_Δ t * ∫ ω, pathMassDom t ω ∂P +
        qvErrCoeff C_g M_f M_Δ s * ∫ ω, pathMassDom s ω ∂P) * ε := by
  have : IsProbabilityMeasure P := hlim.1
  have htrunc := abs_sum_modes_mul_le hsum (by simpa using hsum 0 0)
  have hMΦ_nn : 0 ≤ M_Φ := (abs_nonneg _).trans (hΦ_bdd (Classical.arbitrary (PathSpace d)))
  let Z : ℝ≥0 → PathSpace d → ℝ := fun u ω ↦
    (superprocessTestMartingale pathMeasure f u ω) ^ 2 - superprocessQuadVar g pathMeasure f u ω
  let Zap : ℝ≥0 → PathSpace d → ℝ := fun u ω ↦
    (approxTestMartingale pathMeasure f f_Δ u ω) ^ 2 - approxQuadVar pathMeasure f_sq f_m u ω
  change |∫ ω, Φ ω * (Z t ω - Z s ω) ∂P - ∫ ω, Φ ω * (Zap t ω - Zap s ω) ∂P| ≤ _
  have hZ_int : ∀ u, Integrable (Z u) P := fun u ↦
    ((memLp_two_iff_integrable_sq ((stronglyAdapted_superprocessTestMartingale hf u).mono
      ((pathFiltration d).le u)).aestronglyMeasurable).mp
      (memLp_superprocessTestMartingale hsum htrunc hlim hf u)).sub
      (integrable_superprocessQuadVar hg hsum htrunc hlim hf u)
  have hae : ∀ u : ℝ≥0, ∀ᵐ ω ∂P, |Z u ω - Zap u ω| ≤
      qvErrCoeff C_g M_f M_Δ u * ε * pathMassDom u ω := fun u ↦ by
    filter_upwards [ae_continuous_evalTest hlim] with ω hcont
    exact abs_sq_sub_qv_diff_le hg hh_cont hsum hg_bdd hf hMf hMΔ hf_Δ hf_sq hf_m hε hε1 hΔ
      hsq hm htail u (hcont .constOne)
  have hZap_int : ∀ u : ℝ≥0, Integrable (Zap u) P := fun u ↦ by
    have hdiff_int := ((integrable_pathMassDom hsum htrunc hlim u).const_mul
      (qvErrCoeff C_g M_f M_Δ u * ε)).mono'
      ((((((stronglyAdapted_superprocessTestMartingale hf u).pow 2).sub
        (stronglyAdapted_superprocessQuadVar hg hf u)).mono ((pathFiltration d).le u)).sub
        ((((stronglyAdapted_approxTestMartingale hf.continuous.measurable hf_Δ u).pow 2).sub
          (stronglyAdapted_approxQuadVar hf_sq hf_m u)).mono
          ((pathFiltration d).le u))).aestronglyMeasurable)
      ((hae u).mono fun ω hω ↦ by rw [Real.norm_eq_abs]; exact hω.trans_eq (by ring))
    exact (show Zap u = fun ω ↦ Z u ω - (Z u ω - Zap u ω) by ext ω; ring) ▸
      (hZ_int u).sub hdiff_int
  have hΦZ_int : Integrable (fun ω ↦ Φ ω * (Z t ω - Z s ω)) P :=
    ((hZ_int t).sub (hZ_int s)).bdd_mul hΦ_meas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hΦ_bdd ω)
  have hΦZap_int : Integrable (fun ω ↦ Φ ω * (Zap t ω - Zap s ω)) P :=
    ((hZap_int t).sub (hZap_int s)).bdd_mul hΦ_meas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hΦ_bdd ω)
  have hdom_t := integrable_pathMassDom hsum htrunc hlim t
  have hdom_s := integrable_pathMassDom hsum htrunc hlim s
  rw [← integral_sub hΦZ_int hΦZap_int]
  calc |∫ ω, (Φ ω * (Z t ω - Z s ω) - Φ ω * (Zap t ω - Zap s ω)) ∂P|
      ≤ ∫ ω, |Φ ω * (Z t ω - Z s ω) - Φ ω * (Zap t ω - Zap s ω)| ∂P :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, (M_Φ * ε) * (qvErrCoeff C_g M_f M_Δ t * pathMassDom t ω +
          qvErrCoeff C_g M_f M_Δ s * pathMassDom s ω) ∂P :=
        integral_mono_ae (hΦZ_int.sub hΦZap_int).abs
          (((hdom_t.const_mul (qvErrCoeff C_g M_f M_Δ t)).add
            (hdom_s.const_mul (qvErrCoeff C_g M_f M_Δ s))).const_mul (M_Φ * ε)) (by
          filter_upwards [hae t, hae s] with ω ht_bd hs_bd
          rw [show Φ ω * (Z t ω - Z s ω) - Φ ω * (Zap t ω - Zap s ω) =
            Φ ω * ((Z t ω - Zap t ω) - (Z s ω - Zap s ω)) by ring, abs_mul]
          exact (mul_le_mul (hΦ_bdd ω) ((abs_sub _ _).trans (add_le_add ht_bd hs_bd))
            (abs_nonneg _) hMΦ_nn).trans_eq (by ring))
    _ = M_Φ * (qvErrCoeff C_g M_f M_Δ t * ∫ ω, pathMassDom t ω ∂P +
          qvErrCoeff C_g M_f M_Δ s * ∫ ω, pathMassDom s ω ∂P) * ε := by
        rw [integral_const_mul, integral_add (hdom_t.const_mul _) (hdom_s.const_mul _),
          integral_const_mul, integral_const_mul]; ring

private lemma pastCylinder_qv_gauss {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsEnvironmentCovariance g) {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_cont : ∀ m, Continuous (h m)) (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (hcompact : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ ε > 0,
      ∃ N₀, ∀ N ≥ N₀, ∀ x ∈ K, ∀ y ∈ K, |g (x, y) - ∑ m ∈ Finset.range N, h m x * h m y| < ε)
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ} (hlim : IsChainWeakLimit μ C_g h P φ)
    (l : List (GaussianAtom d)) {s t : ℝ≥0} (hst : s ≤ t) (Φ : PastCylinder d s) :
    ∫ ω, Φ.eval ω *
      (((superprocessTestMartingale pathMeasure (testFnEval (.gauss l)) t ω) ^ 2 -
          superprocessQuadVar g pathMeasure (testFnEval (.gauss l)) t ω) -
        ((superprocessTestMartingale pathMeasure (testFnEval (.gauss l)) s ω) ^ 2 -
          superprocessQuadVar g pathMeasure (testFnEval (.gauss l)) s ω)) ∂P = 0 := by
  have : IsProbabilityMeasure P := hlim.1
  have hCg_nn : 0 ≤ C_g := by simpa using hsum 0 0
  have htrunc := abs_sum_modes_mul_le hsum hCg_nn
  have hg_bdd : ∀ p, |g p| ≤ C_g := fun p ↦ abs_kernel_le_of_compact_uniform htrunc hcompact p.1 p.2
  have hf := isBoundedC2_testFnEval (.gauss l)
  obtain ⟨M_f, hMf⟩ := hf.2.1; obtain ⟨M_Δ, hMΔ⟩ := hf.2.2.2
  have hMf_nn : 0 ≤ M_f := (abs_nonneg _).trans (hMf 0)
  obtain ⟨C_lim, _, hClim⟩ := exists_chain_approxMart_sq_sub_qv_bound μ hsum hlim (.gauss l) hst
  have hdom_t := integrable_pathMassDom hsum htrunc hlim t
  have hdom_s := integrable_pathMassDom hsum htrunc hlim s
  set It := ∫ ω, pathMassDom t ω ∂P; set Is := ∫ ω, pathMassDom s ω ∂P
  have hIt_nn : 0 ≤ It := integral_nonneg fun ω ↦ pathMassDom_nonneg t ω
  have hIs_nn : 0 ≤ Is := integral_nonneg fun ω ↦ pathMassDom_nonneg s ω
  set C_tot : ℝ := C_lim * ‖Φ.ψ‖ + ‖Φ.ψ‖ *
    (qvErrCoeff C_g M_f M_Δ t * It + qvErrCoeff C_g M_f M_Δ s * Is)
  have hCtot_nn : 0 ≤ C_tot := by
    have hqt := qvErrCoeff_nonneg (C_g := C_g) (M_Δ := M_Δ) hMf_nn t
    have hqs := qvErrCoeff_nonneg (C_g := C_g) (M_Δ := M_Δ) hMf_nn s
    positivity
  let Z : ℝ≥0 → PathSpace d → ℝ := fun u ω ↦
    (superprocessTestMartingale pathMeasure (testFnEval (.gauss l)) u ω) ^ 2 -
      superprocessQuadVar g pathMeasure (testFnEval (.gauss l)) u ω
  change ∫ ω, Φ.eval ω * (Z t ω - Z s ω) ∂P = 0
  refine eq_zero_of_abs_le_mul_eps hCtot_nn fun ε hε hε1 ↦ ?_
  obtain ⟨N, htail, htail_ico⟩ := exists_cov_mode_tail_bound hsum hcompact ⟨M_f, hMf⟩
    (tendsto_cocompact_of_tendsto_zero_at_infinity (tendsto_zero_at_infinity_gaussianCombEval l)) hε
  obtain ⟨l_Δ, hl_Δ⟩ := exists_gaussianComb_approx_c0 hf.1.continuous_laplacian
    (tendsto_zero_at_infinity_laplacian_testFnEval (.gauss l)) hε
  set c_Δ : TestFnCode d := .gauss l_Δ
  have hΔ : ∀ x, |Δ (testFnEval (.gauss l)) x - testFnEval c_Δ x| ≤ ε := fun x ↦ by
    rw [testFnEval_gauss, abs_sub_comm]; exact hl_Δ x
  obtain ⟨l_sq, hl_sq⟩ := exists_gaussianComb_approx_c0
    (show Continuous (fun x ↦ (testFnEval (.gauss l) x) ^ 2) from hf.continuous.pow 2)
    (fun δ hδ ↦ by
      obtain ⟨R, hRp, hR⟩ := tendsto_zero_at_infinity_gaussianCombEval l (Real.sqrt δ)
        (Real.sqrt_pos.mpr hδ)
      exact ⟨R, hRp, fun x hx ↦ by
        rw [abs_of_nonneg (sq_nonneg _), testFnEval_gauss, ← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hR x hx) 2).trans_eq (Real.sq_sqrt hδ.le)⟩) hε
  set c_sq : TestFnCode d := .gauss l_sq
  have hsq : ∀ x, |(testFnEval (.gauss l) x) ^ 2 - testFnEval c_sq x| ≤ ε := fun x ↦ by
    rw [testFnEval_gauss, abs_sub_comm]; exact hl_sq x
  have hex_m : ∀ m : Fin N, ∃ l_m : List (GaussianAtom d),
      ∀ x, |gaussianCombEval l_m x - h m.1 x * testFnEval (.gauss l) x| ≤ ε / ((N : ℝ) + 1) :=
    fun m ↦ exists_gaussianComb_approx_c0
      (show Continuous (fun x ↦ h m.1 x * testFnEval (.gauss l) x) from
        (hh_cont m.1).mul hf.continuous) (fun δ hδ ↦ by
      have hden : (0 : ℝ) < Real.sqrt C_g + 1 := by positivity
      obtain ⟨R, hRp, hR⟩ := tendsto_zero_at_infinity_gaussianCombEval l
        (δ / (Real.sqrt C_g + 1)) (div_pos hδ hden)
      exact ⟨R, hRp, fun x hx ↦ by
        rw [abs_mul, testFnEval_gauss]
        exact (mul_le_mul (abs_mode_le_sqrt hsum m.1 x) (hR x hx) (abs_nonneg _)
          (Real.sqrt_nonneg _)).trans ((mul_le_mul_of_nonneg_right
            (by linarith : Real.sqrt C_g ≤ Real.sqrt C_g + 1)
            (div_pos hδ hden).le).trans_eq (by field_simp [hden.ne']))⟩) (by positivity)
  let c_m : Fin N → TestFnCode d := fun m ↦ .gauss (Classical.choose (hex_m m))
  have hm : ∀ m : Fin N, ∀ x,
      |h m.1 x * testFnEval (.gauss l) x - testFnEval (c_m m) x| ≤ ε / ((N : ℝ) + 1) :=
    fun m x ↦ by
      dsimp only [c_m]; rw [testFnEval_gauss, abs_sub_comm]; exact Classical.choose_spec (hex_m m) x
  have hae_bridge : ∀ u : ℝ≥0,
      (fun ω ↦ pathApproxMart (.gauss l) c_Δ u ω) =ᵐ[P]
        (fun ω ↦ approxTestMartingale pathMeasure (testFnEval (.gauss l)) (testFnEval c_Δ) u ω) ∧
      (fun ω ↦ pathApproxQV c_sq c_m u ω) =ᵐ[P]
        (fun ω ↦ approxQuadVar pathMeasure (testFnEval c_sq) (fun m ↦ testFnEval (c_m m)) u ω) :=
    fun u ↦ ⟨by
      filter_upwards [ae_isGoodAt hsum htrunc hlim, ae_pathApproxMart_eq_nnvolume hlim (.gauss l)
        c_Δ u] with ω hgood hA
      rw [hA, approxTestMartingale_def, (hgood u).measurePairing_testFnEval_pathMeasure (.gauss l),
        (hgood 0).measurePairing_testFnEval_pathMeasure (.gauss l)]
      congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦
        ((hgood r).measurePairing_testFnEval_pathMeasure c_Δ).symm, by
      filter_upwards [ae_isGoodAt hsum htrunc hlim, ae_continuous_evalTest hlim,
        ae_pathApproxQV_eq_nnvolume hlim c_sq c_m u] with ω hgood hcont hQ
      have hfin := isFiniteMeasure_Ioc u
      have hI_sq : IntegrableOn (fun r : ℝ≥0 ↦ evalTest c_sq r ω) (Set.Ioc 0 u) nnvolume :=
        ((hcont c_sq).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      have hI_m : ∀ m : Fin N, IntegrableOn (fun r : ℝ≥0 ↦ (evalTest (c_m m) r ω) ^ 2)
          (Set.Ioc 0 u) nnvolume := fun m ↦
        (((hcont (c_m m)).pow 2).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      rw [hQ, approxQuadVar_def, ← integral_finsetSum _ fun m _ ↦ hI_m m,
        ← integral_add hI_sq (integrable_finsetSum _ fun m _ ↦ hI_m m)]
      refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
      rw [(hgood r).measurePairing_testFnEval_pathMeasure c_sq]
      congr 1; exact Finset.sum_congr rfl fun m _ ↦ by
        rw [(hgood r).measurePairing_testFnEval_pathMeasure (c_m m)]⟩
  let Zap : ℝ≥0 → PathSpace d → ℝ := fun u ω ↦
    (approxTestMartingale pathMeasure (testFnEval (.gauss l)) (testFnEval c_Δ) u ω) ^ 2 -
      approxQuadVar pathMeasure (testFnEval c_sq) (fun m ↦ testFnEval (c_m m)) u ω
  let Ac : ℝ≥0 → PathSpace d → ℝ := fun u ω ↦
    (pathApproxMart (.gauss l) c_Δ u ω) ^ 2 - pathApproxQV c_sq c_m u ω
  have hbridge : ∫ ω, Φ.eval ω * (Zap t ω - Zap s ω) ∂P =
      ∫ ω, Φ.eval ω * (Ac t ω - Ac s ω) ∂P := integral_congr_ae (by
    filter_upwards [(hae_bridge t).1, (hae_bridge t).2, (hae_bridge s).1, (hae_bridge s).2]
      with ω hMt hQt hMs hQs
    dsimp only [Zap, Ac]; rw [hMt, hQt, hMs, hQs])
  have hchain_bd := hClim Φ c_Δ c_sq N c_m hε hε1 hΔ hsq hm htail_ico
  have hdiff_bd := abs_integral_mul_sq_sub_qv_diff_le hg hh_cont hsum hg_bdd hlim
    hf hMf hMΔ (s := s) (t := t) Φ.continuous.measurable Φ.abs_le
    (isBoundedC2_testFnEval c_Δ).continuous.measurable
    (isBoundedC2_testFnEval c_sq).continuous.measurable
    (fun m ↦ (isBoundedC2_testFnEval (c_m m)).continuous.measurable) hε hε1 hΔ hsq hm htail
  change |∫ ω, Φ.eval ω * (Z t ω - Z s ω) ∂P - ∫ ω, Φ.eval ω * (Zap t ω - Zap s ω) ∂P| ≤ _
    at hdiff_bd
  rw [hbridge] at hdiff_bd
  have htri := abs_sub_le (∫ ω, Φ.eval ω * (Z t ω - Z s ω) ∂P)
    (∫ ω, Φ.eval ω * (Ac t ω - Ac s ω) ∂P) 0
  simp only [sub_zero] at htri
  exact (show |∫ ω, Φ.eval ω * (Z t ω - Z s ω) ∂P| ≤ C_tot * ε by
    dsimp only [C_tot]; linarith)

private lemma pastCylinder_qv_tendsto_of_seq {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsEnvironmentCovariance g) {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g) (hg_bdd : ∀ p, |g p| ≤ C_g)
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ} (hlim : IsChainWeakLimit μ C_g h P φ)
    {f_k : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfk : ∀ k, IsBoundedC2 (f_k k)) {M₀ M₂ : ℝ} (hM₀_nn : 0 ≤ M₀) (hM₂_nn : 0 ≤ M₂)
    (hM₀ : ∀ k x, |f_k k x| ≤ M₀) (hM₂ : ∀ k x, |Δ (f_k k) x| ≤ M₂)
    (hlim_f : ∀ x, Tendsto (fun k ↦ f_k k x) atTop (𝓝 (f x)))
    (hlim_Δ : ∀ x, Tendsto (fun k ↦ Δ (f_k k) x) atTop (𝓝 (Δ f x)))
    (hQ_zero : ∀ k {s t : ℝ≥0}, s ≤ t → ∀ Φ : PastCylinder d s,
      ∫ ω, Φ.eval ω *
        (((superprocessTestMartingale pathMeasure (f_k k) t ω) ^ 2 -
            superprocessQuadVar g pathMeasure (f_k k) t ω) -
          ((superprocessTestMartingale pathMeasure (f_k k) s ω) ^ 2 -
            superprocessQuadVar g pathMeasure (f_k k) s ω)) ∂P = 0)
    {s t : ℝ≥0} (hst : s ≤ t) (Φ : PastCylinder d s) :
    ∫ ω, Φ.eval ω *
      (((superprocessTestMartingale pathMeasure f t ω) ^ 2 -
          superprocessQuadVar g pathMeasure f t ω) -
        ((superprocessTestMartingale pathMeasure f s ω) ^ 2 -
          superprocessQuadVar g pathMeasure f s ω)) ∂P = 0 := by
  have : IsProbabilityMeasure P := hlim.1
  have hCg_nn : 0 ≤ C_g := by simpa using hsum 0 0
  have hM_pw : ∀ (u : ℝ≥0) {ω : PathSpace d}, Continuous (fun r : ℝ≥0 ↦ evalTest .constOne r ω) →
      Tendsto (fun k ↦ superprocessTestMartingale pathMeasure (f_k k) u ω) atTop
        (𝓝 (superprocessTestMartingale pathMeasure f u ω)) := fun u {ω} hcont ↦ by
    simp_rw [superprocessTestMartingale_def]
    have hmp : ∀ v : ℝ≥0, Tendsto (fun k ↦ measurePairing (f_k k) (pathMeasure v ω)) atTop
        (𝓝 (measurePairing f (pathMeasure v ω))) := fun v ↦
      have : IsFiniteMeasure (pathMeasure v ω) := isFiniteMeasure_pathMeasure v ω
      tendsto_measurePairing_of_seq _ (fun k ↦ (hfk k).continuous.measurable) hM₀ hlim_f
    exact ((hmp u).sub (hmp 0)).sub (tendsto_integral_of_dominated_convergence
      (fun r ↦ M₂ * |evalTest .constOne r ω|) (fun k ↦ (integrableOn_measurePairing_Ioc u hcont
        (hfk k).1.continuous_laplacian.measurable hM₂_nn (hM₂ k)).aestronglyMeasurable)
      (((hcont.abs.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self).const_mul M₂)
      (fun k ↦ ae_of_all _ fun r ↦ by
        rw [Real.norm_eq_abs]; exact measurePairing_pathMeasure_abs_le r ω hM₂_nn (hM₂ k))
      (ae_of_all _ fun r ↦ by
        have : IsFiniteMeasure (pathMeasure r ω) := isFiniteMeasure_pathMeasure r ω
        exact tendsto_measurePairing_of_seq _ (fun k ↦ (hfk k).1.continuous_laplacian.measurable)
          hM₂ hlim_Δ))
  have hQ_pw : ∀ (u : ℝ≥0) {ω : PathSpace d}, Continuous (fun r : ℝ≥0 ↦ evalTest .constOne r ω) →
      Tendsto (fun k ↦ superprocessQuadVar g pathMeasure (f_k k) u ω) atTop
        (𝓝 (superprocessQuadVar g pathMeasure f u ω)) := fun u {ω} hcont ↦ by
    simp_rw [superprocessQuadVar_def]
    have hfin := isFiniteMeasure_Ioc u
    have h4 : IntegrableOn (fun r : ℝ≥0 ↦ 1 + (evalTest .constOne r ω) ^ 4)
        (Set.Ioc 0 u) nnvolume := (integrable_const (1 : ℝ)).add
      (((hcont.pow 4).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self).integrable
    refine tendsto_integral_of_dominated_convergence
      (fun r ↦ 2 * (1 + C_g) * M₀ ^ 2 * (1 + (evalTest .constOne r ω) ^ 4))
      (fun k ↦ ((integrableOn_measurePairing_Ioc u hcont
          ((hfk k).continuous.measurable.pow_const 2) (sq_nonneg M₀) (fun x ↦ by
            rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hM₀ k x) 2)).add
          (integrableOn_cov_integrand_Ioc hg hCg_nn hg_bdd u hcont (hfk k).continuous.measurable
            hM₀_nn (hM₀ k))).aestronglyMeasurable) (h4.const_mul _)
      (fun k ↦ ae_of_all _ fun r ↦ by
        have : IsFiniteMeasure (pathMeasure r ω) := isFiniteMeasure_pathMeasure r ω
        rw [Real.norm_eq_abs]
        have hsq_bd : |measurePairing (fun x ↦ (f_k k x) ^ 2) (pathMeasure r ω)| ≤
            M₀ ^ 2 * |evalTest .constOne r ω| :=
          measurePairing_pathMeasure_abs_le r ω (sq_nonneg M₀) fun x ↦ by
            rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hM₀ k x) 2
        have hcov_bd : |∫ x, (∫ y, g (x, y) * f_k k x * f_k k y ∂(pathMeasure r ω))
            ∂(pathMeasure r ω)| ≤ C_g * M₀ ^ 2 * (evalTest .constOne r ω) ^ 2 :=
          (abs_double_integral_cov_le hg.1 hCg_nn hg_bdd (pathMeasure r ω)
            (hfk k).continuous.measurable hM₀_nn (hM₀ k)).trans (by
            rw [← sq_abs (evalTest .constOne r ω)]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ measureReal_nonneg
              (pathMeasure_real_univ_le r ω) 2) (by positivity))
        have hsub1 := mul_le_mul_of_nonneg_left (abs_le_one_add_pow_four (evalTest .constOne r ω))
          (sq_nonneg M₀)
        have hsub2 := mul_le_mul_of_nonneg_left (sq_le_one_add_pow_four (evalTest .constOne r ω))
          (by positivity : 0 ≤ C_g * M₀ ^ 2)
        have := abs_add_le (measurePairing (fun x ↦ (f_k k x) ^ 2) (pathMeasure r ω))
          (∫ x, (∫ y, g (x, y) * f_k k x * f_k k y ∂(pathMeasure r ω)) ∂(pathMeasure r ω))
        nlinarith [show 0 ≤ M₀ ^ 2 * (1 + (evalTest .constOne r ω) ^ 4) by positivity])
      (ae_of_all _ fun r ↦ by
        have : IsFiniteMeasure (pathMeasure r ω) := isFiniteMeasure_pathMeasure r ω
        exact (tendsto_measurePairing_of_seq (pathMeasure r ω)
          (fun k ↦ (hfk k).continuous.measurable.pow_const 2) (fun k x ↦ by
            rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hM₀ k x) 2)
          (fun x ↦ (hlim_f x).pow 2)).add (tendsto_double_integral_cov_of_seq hg.1 hCg_nn hg_bdd
            (pathMeasure r ω) (fun k ↦ (hfk k).continuous) hM₀ hlim_f))
  let C_Z : ℝ≥0 → ℝ := fun u ↦
    3 * (2 * M₀ ^ 2 + M₂ ^ 2 * ((u : ℝ) ^ 2 + (u : ℝ))) + 2 * (1 + C_g) * M₀ ^ 2 * ((u : ℝ) + 1)
  have htend : Tendsto (fun k ↦ ∫ ω, Φ.eval ω *
      (((superprocessTestMartingale pathMeasure (f_k k) t ω) ^ 2 -
          superprocessQuadVar g pathMeasure (f_k k) t ω) -
        ((superprocessTestMartingale pathMeasure (f_k k) s ω) ^ 2 -
          superprocessQuadVar g pathMeasure (f_k k) s ω)) ∂P) atTop
      (𝓝 (∫ ω, Φ.eval ω *
        (((superprocessTestMartingale pathMeasure f t ω) ^ 2 -
            superprocessQuadVar g pathMeasure f t ω) -
          ((superprocessTestMartingale pathMeasure f s ω) ^ 2 -
            superprocessQuadVar g pathMeasure f s ω)) ∂P)) :=
    tendsto_integral_of_dominated_convergence _ (fun k ↦ Φ.continuous.aestronglyMeasurable.mul
      (((((stronglyAdapted_superprocessTestMartingale (hfk k) t).pow 2).sub
          (stronglyAdapted_superprocessQuadVar hg (hfk k) t)).mono
        ((pathFiltration d).le t)).aestronglyMeasurable.sub
       ((((stronglyAdapted_superprocessTestMartingale (hfk k) s).pow 2).sub
          (stronglyAdapted_superprocessQuadVar hg (hfk k) s)).mono
        ((pathFiltration d).le s)).aestronglyMeasurable))
      ((((integrable_pathMassDom hsum htrunc hlim t).const_mul (C_Z t)).add
        ((integrable_pathMassDom hsum htrunc hlim s).const_mul (C_Z s))).const_mul ‖Φ.ψ‖)
      (fun k ↦ by
        filter_upwards [ae_continuous_evalTest hlim] with ω hcont
        rw [Real.norm_eq_abs, abs_mul]
        have hu_bd : ∀ u, |(superprocessTestMartingale pathMeasure (f_k k) u ω) ^ 2 -
            superprocessQuadVar g pathMeasure (f_k k) u ω| ≤ C_Z u * pathMassDom u ω := fun u ↦ by
          have := (abs_sub ((superprocessTestMartingale pathMeasure (f_k k) u ω) ^ 2)
            (superprocessQuadVar g pathMeasure (f_k k) u ω)).trans (add_le_add
            ((abs_of_nonneg (sq_nonneg _)).trans_le (superprocessTestMartingale_sq_le_pathMassDom
              (hfk k) hM₀_nn hM₂_nn (hM₀ k) (hM₂ k) u (hcont .constOne)))
            (abs_superprocessQuadVar_le_pathMassDom hg hCg_nn hg_bdd (hfk k) hM₀_nn (hM₀ k) u
              (hcont .constOne)))
          dsimp only [C_Z]; linarith
        exact mul_le_mul (Φ.abs_le ω) ((abs_sub _ _).trans (add_le_add (hu_bd t) (hu_bd s)))
          (abs_nonneg _) (norm_nonneg _))
      (by
        filter_upwards [ae_continuous_evalTest hlim] with ω hcont
        exact tendsto_const_nhds.mul
          ((((hM_pw t (hcont .constOne)).pow 2).sub (hQ_pw t (hcont .constOne))).sub
           (((hM_pw s (hcont .constOne)).pow 2).sub (hQ_pw s (hcont .constOne)))))
  rw [show (fun k ↦ ∫ ω, Φ.eval ω *
      (((superprocessTestMartingale pathMeasure (f_k k) t ω) ^ 2 -
          superprocessQuadVar g pathMeasure (f_k k) t ω) -
        ((superprocessTestMartingale pathMeasure (f_k k) s ω) ^ 2 -
          superprocessQuadVar g pathMeasure (f_k k) s ω)) ∂P) = fun _ ↦ 0 from
    funext fun k ↦ hQ_zero k hst Φ] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

private lemma pastCylinder_qv_of_isBoundedC2_compact {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsEnvironmentCovariance g) {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_cont : ∀ m, Continuous (h m)) (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g) (hg_bdd : ∀ p, |g p| ≤ C_g)
    (hcompact : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ ε > 0,
      ∃ N₀, ∀ N ≥ N₀, ∀ x ∈ K, ∀ y ∈ K, |g (x, y) - ∑ m ∈ Finset.range N, h m x * h m y| < ε)
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ} (hlim : IsChainWeakLimit μ C_g h P φ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsBoundedC2 f) (hsupp : HasCompactSupport f)
    {s t : ℝ≥0} (hst : s ≤ t) (Φ : PastCylinder d s) :
    ∫ ω, Φ.eval ω *
      (((superprocessTestMartingale pathMeasure f t ω) ^ 2 -
          superprocessQuadVar g pathMeasure f t ω) -
        ((superprocessTestMartingale pathMeasure f s ω) ^ 2 -
          superprocessQuadVar g pathMeasure f s ω)) ∂P = 0 := by
  obtain ⟨B₀, hB₀⟩ := hf.2.1; obtain ⟨B₂, hB₂⟩ := hf.2.2.2
  have hex : ∀ k : ℕ, ∃ l : List (GaussianAtom d),
      (∀ x, |gaussianCombEval l x - f x| ≤ 1 / ((k : ℝ) + 1)) ∧
      (∀ x, |Δ (gaussianCombEval l) x - Δ f x| ≤ 1 / ((k : ℝ) + 1)) := fun k ↦
    exists_gaussianComb_approx_c2_compact hf hsupp (by positivity)
  let l_seq : ℕ → List (GaussianAtom d) := fun k ↦ Classical.choose (hex k)
  have heq : ∀ k, testFnEval (.gauss (l_seq k)) = gaussianCombEval (l_seq k) :=
    fun k ↦ by ext y; exact testFnEval_gauss _ y
  have hfrac_le1 : ∀ k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := fun k ↦
    (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  exact pastCylinder_qv_tendsto_of_seq hg hsum htrunc hg_bdd hlim
    (f_k := fun k ↦ testFnEval (.gauss (l_seq k)))
    (fun k ↦ isBoundedC2_testFnEval (.gauss (l_seq k)))
    (M₀ := max B₀ 0 + 1) (M₂ := max B₂ 0 + 1) (by positivity) (by positivity)
    (fun k x ↦ by
      rw [heq]; have := abs_sub_abs_le_abs_sub (gaussianCombEval (l_seq k) x) (f x)
      linarith [(Classical.choose_spec (hex k)).1 x, hfrac_le1 k, hB₀ x, le_max_left B₀ 0])
    (fun k x ↦ by
      rw [heq]; have := abs_sub_abs_le_abs_sub (Δ (gaussianCombEval (l_seq k)) x) (Δ f x)
      linarith [(Classical.choose_spec (hex k)).2 x, hfrac_le1 k, hB₂ x, le_max_left B₂ 0])
    (fun x ↦ tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by rw [Real.norm_eq_abs, heq]; exact (Classical.choose_spec (hex k)).1 x)
      tendsto_one_div_add_atTop_nhds_zero_nat))
    (fun x ↦ tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by rw [Real.norm_eq_abs, heq]; exact (Classical.choose_spec (hex k)).2 x)
      tendsto_one_div_add_atTop_nhds_zero_nat))
    (fun k {_ _} hst' Φ' ↦ pastCylinder_qv_gauss hg hh_cont hsum hcompact hlim (l_seq k) hst' Φ')
    hst Φ

private lemma pastCylinder_qv_of_isBoundedC2 {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsEnvironmentCovariance g) {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_cont : ∀ m, Continuous (h m)) (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g) (hg_bdd : ∀ p, |g p| ≤ C_g)
    (hcompact : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ ε > 0,
      ∃ N₀, ∀ N ≥ N₀, ∀ x ∈ K, ∀ y ∈ K, |g (x, y) - ∑ m ∈ Finset.range N, h m x * h m y| < ε)
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ} (hlim : IsChainWeakLimit μ C_g h P φ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsBoundedC2 f)
    {s t : ℝ≥0} (hst : s ≤ t) (Φ : PastCylinder d s) :
    ∫ ω, Φ.eval ω *
      (((superprocessTestMartingale pathMeasure f t ω) ^ 2 -
          superprocessQuadVar g pathMeasure f t ω) -
        ((superprocessTestMartingale pathMeasure f s ω) ^ 2 -
          superprocessQuadVar g pathMeasure f s ω)) ∂P = 0 := by
  obtain ⟨M₀, hM₀_nn, _, _, M₂, hM₂_nn, hcut, hcut_lim⟩ :=
    isBoundedC2_mul_one_sub_radialCutoff hf
  have hge1 : ∀ k : ℕ, (1 : ℝ) ≤ (k : ℝ) + 1 := fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hnat : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact pastCylinder_qv_tendsto_of_seq hg hsum htrunc hg_bdd hlim
    (f_k := fun k x ↦ f x * (1 - covRadialCutoff ((k : ℝ) + 1) x))
    (fun k ↦ (hcut (hge1 k)).1) hM₀_nn hM₂_nn
    (fun k ↦ (hcut (hge1 k)).2.2.1) (fun k ↦ (hcut (hge1 k)).2.2.2.2)
    (fun x ↦ tendsto_const_nhds.congr' ((hnat.eventually (hcut_lim x)).mono fun _ hk ↦ hk.1.symm))
    (fun x ↦ tendsto_const_nhds.congr' ((hnat.eventually (hcut_lim x)).mono fun _ hk ↦ hk.2.symm))
    (fun k {_ _} hst' Φ' ↦ pastCylinder_qv_of_isBoundedC2_compact hg hh_cont hsum htrunc hg_bdd
      hcompact hlim (hcut (hge1 k)).1 (hcut (hge1 k)).2.1 hst' Φ')
    hst Φ

/-- For every weak-limit probability measure `P` on `PathSpace d` of lattice branching chains
driven by `(μ, C_g, h)` whose continuous covariance modes `(h_m)` satisfy the diagonal Bessel
bound `∑ m < N, (h m x)^2 ≤ C_g` and converge compact-uniformly to an admissible covariance kernel
`g`, and for every `f ∈ C^2_b(ℝ^d)` (`IsBoundedC2 f`), the compensated quadratic-variation process
`(M^f_t)^2 - Q^f_t` along `pathMeasure` is a `(pathFiltration d, P)`-martingale. -/
theorem martingale_superprocessQuadVar_of_isChainWeakLimit {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsEnvironmentCovariance g)
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_cont : ∀ m, Continuous (h m))
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (hcompact : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ ε > 0,
      ∃ N₀, ∀ N ≥ N₀, ∀ x ∈ K, ∀ y ∈ K,
        |g (x, y) - ∑ m ∈ Finset.range N, h m x * h m y| < ε)
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ}
    (hlim : IsChainWeakLimit μ C_g h P φ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsBoundedC2 f) :
    Martingale (fun t ω ↦ (superprocessTestMartingale pathMeasure f t ω) ^ 2 -
      superprocessQuadVar g pathMeasure f t ω) (pathFiltration d) P := by
  have : IsProbabilityMeasure P := hlim.1
  have hCg_nn : 0 ≤ C_g := by simpa using hsum 0 0
  have htrunc := abs_sum_modes_mul_le hsum hCg_nn
  have hg_bdd : ∀ p, |g p| ≤ C_g := fun p ↦
    abs_kernel_le_of_compact_uniform htrunc hcompact p.1 p.2
  refine martingale_of_forall_pastCylinder_integral_eq_zero
    (fun t ↦ ((stronglyAdapted_superprocessTestMartingale hf t).pow 2).sub
      (stronglyAdapted_superprocessQuadVar hg hf t))
    (fun t ↦ ((memLp_two_iff_integrable_sq
        ((stronglyAdapted_superprocessTestMartingale hf t).mono
          ((pathFiltration d).le t)).aestronglyMeasurable).mp
        (memLp_superprocessTestMartingale hsum htrunc hlim hf t)).sub
        (integrable_superprocessQuadVar hg hsum htrunc hlim hf t))
    (fun {s t} hst Φ ↦ pastCylinder_qv_of_isBoundedC2 hg hh_cont hsum htrunc hg_bdd hcompact
      hlim hf hst Φ)

/-- Specialization of `martingale_superprocessQuadVar_of_isChainWeakLimit` to Schwartz test
functions `f ∈ 𝓢(ℝ^d, ℝ)`. -/
theorem martingale_superprocessQuadVar_schwartz {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsEnvironmentCovariance g)
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_cont : ∀ m, Continuous (h m))
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (hcompact : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ ε > 0,
      ∃ N₀, ∀ N ≥ N₀, ∀ x ∈ K, ∀ y ∈ K,
        |g (x, y) - ∑ m ∈ Finset.range N, h m x * h m y| < ε)
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ}
    (hlim : IsChainWeakLimit μ C_g h P φ)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    Martingale (fun t ω ↦
      (superprocessTestMartingale pathMeasure (f : EuclideanSpace ℝ (Fin d) → ℝ) t ω) ^ 2 -
        superprocessQuadVar g pathMeasure (f : EuclideanSpace ℝ (Fin d) → ℝ) t ω)
      (pathFiltration d) P :=
  martingale_superprocessQuadVar_of_isChainWeakLimit hg hh_cont hsum hcompact hlim
    (isBoundedC2_schwartz f)

/-- Quantitative stability bound for surrogate martingale-square minus finite-rank
quadratic-variation increments under any weak-limit probability measure `P` on `PathSpace d`: for
fixed `f ∈ C^2_b` and `s ≤ t`, there exists `C ≥ 0` (depending only on `g, C_g, P, f, s, t`)
such that for every bounded `pathFiltration d s`-measurable `Φ` and all Borel measurable
approximants `f_Δ`, `f_sq`, `f_m` within uniform tolerance `ε ∈ (0, 1]`, the past-weighted
increment integral is bounded by `C * M_Φ * ε`. -/
theorem exists_approxMart_sq_sub_qv_bound {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsEnvironmentCovariance g)
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_cont : ∀ m, Continuous (h m))
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (hcompact : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ ε > 0,
      ∃ N₀, ∀ N ≥ N₀, ∀ x ∈ K, ∀ y ∈ K,
        |g (x, y) - ∑ m ∈ Finset.range N, h m x * h m y| < ε)
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ}
    (hlim : IsChainWeakLimit μ C_g h P φ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsBoundedC2 f)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ∃ C ≥ 0, ∀ (Φ : PathSpace d → ℝ) (M_Φ : ℝ),
      Measurable[pathFiltration d s] Φ → (∀ ω, |Φ ω| ≤ M_Φ) →
      ∀ {N : ℕ} (f_Δ f_sq : EuclideanSpace ℝ (Fin d) → ℝ)
        (f_m : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) {ε : ℝ},
      Measurable f_Δ → Measurable f_sq → (∀ m, Measurable (f_m m)) →
      0 < ε → ε ≤ 1 →
      (∀ x, |Δ f x - f_Δ x| ≤ ε) →
      (∀ x, |(f x) ^ 2 - f_sq x| ≤ ε) →
      (∀ m : Fin N, ∀ x, |h m.1 x * f x - f_m m x| ≤ ε / ((N : ℝ) + 1)) →
      (∀ x y, |f x * f y * (g (x, y) - ∑ m ∈ Finset.range N, h m x * h m y)| ≤ ε) →
      |∫ ω, Φ ω *
        (((approxTestMartingale pathMeasure f f_Δ t ω) ^ 2 -
            approxQuadVar pathMeasure f_sq f_m t ω) -
          ((approxTestMartingale pathMeasure f f_Δ s ω) ^ 2 -
            approxQuadVar pathMeasure f_sq f_m s ω)) ∂P| ≤
        C * M_Φ * ε := by
  have : IsProbabilityMeasure P := hlim.1
  have htrunc := abs_sum_modes_mul_le hsum (by simpa using hsum 0 0)
  have hg_bdd : ∀ p, |g p| ≤ C_g := fun p ↦ abs_kernel_le_of_compact_uniform htrunc hcompact p.1 p.2
  obtain ⟨M_f, hMf⟩ := hf.2.1; obtain ⟨M_Δ, hMΔ⟩ := hf.2.2.2
  have hMf_nn : 0 ≤ M_f := (abs_nonneg _).trans (hMf 0)
  set It := ∫ ω, pathMassDom t ω ∂P; set Is := ∫ ω, pathMassDom s ω ∂P
  have hIt_nn : 0 ≤ It := integral_nonneg fun ω ↦ pathMassDom_nonneg t ω
  have hIs_nn : 0 ≤ Is := integral_nonneg fun ω ↦ pathMassDom_nonneg s ω
  set C : ℝ := qvErrCoeff C_g M_f M_Δ t * It + qvErrCoeff C_g M_f M_Δ s * Is
  have hC_nn : 0 ≤ C := add_nonneg (mul_nonneg (qvErrCoeff_nonneg hMf_nn t) hIt_nn)
    (mul_nonneg (qvErrCoeff_nonneg hMf_nn s) hIs_nn)
  have hMart := martingale_superprocessQuadVar_of_isChainWeakLimit hg hh_cont hsum hcompact hlim hf
  refine ⟨C, hC_nn, fun Φ M_Φ hΦ_m hΦ_bdd {N} f_Δ f_sq f_m {ε} hf_Δ hf_sq hf_m hε hε1 hΔ hsq
      hm htail ↦ ?_⟩
  let Z : ℝ≥0 → PathSpace d → ℝ := fun u ω ↦
    (superprocessTestMartingale pathMeasure f u ω) ^ 2 - superprocessQuadVar g pathMeasure f u ω
  have hΦ_sm : StronglyMeasurable[pathFiltration d s] Φ := hΦ_m.stronglyMeasurable
  have hΦZ_int : Integrable (fun ω ↦ Φ ω * (Z t ω - Z s ω)) P :=
    ((hMart.integrable t).sub (hMart.integrable s)).bdd_mul
      (hΦ_sm.mono ((pathFiltration d).le s)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hΦ_bdd ω)
  have hce_sub : P[fun ω ↦ Z t ω - Z s ω | pathFiltration d s] =ᵐ[P] 0 := by
    have h1 := condExp_sub (hMart.integrable t) (hMart.integrable s) (pathFiltration d s)
    have h2 : P[Z t | pathFiltration d s] =ᵐ[P] Z s := hMart.condExp_ae_eq hst
    have h3 : P[Z s | pathFiltration d s] = Z s := condExp_of_stronglyMeasurable
      ((pathFiltration d).le s) (hMart.stronglyAdapted s) (hMart.integrable s)
    filter_upwards [h1, h2] with ω h1ω h2ω
    change P[Z t - Z s | pathFiltration d s] ω = 0
    have heq : P[Z t - Z s | pathFiltration d s] ω =
        P[Z t | pathFiltration d s] ω - P[Z s | pathFiltration d s] ω := h1ω
    rw [heq, h2ω, h3, sub_self]
  have hce_mul : P[fun ω ↦ Φ ω * (Z t ω - Z s ω) | pathFiltration d s] =ᵐ[P]
      fun ω ↦ Φ ω * P[fun ω ↦ Z t ω - Z s ω | pathFiltration d s] ω :=
    condExp_mul_of_stronglyMeasurable_left hΦ_sm hΦZ_int
      ((hMart.integrable t).sub (hMart.integrable s))
  have hZ_zero : ∫ ω, Φ ω * (Z t ω - Z s ω) ∂P = 0 := by
    rw [← integral_condExp ((pathFiltration d).le s), integral_congr_ae (by
      filter_upwards [hce_mul, hce_sub] with ω h1ω h2ω
      change P[fun ω ↦ Φ ω * (Z t ω - Z s ω) | pathFiltration d s] ω = 0
      rw [h1ω, h2ω]; simp)]
    simp
  have hdiff := abs_integral_mul_sq_sub_qv_diff_le hg hh_cont hsum hg_bdd hlim hf hMf hMΔ
    (s := s) (t := t) (hΦ_m.mono ((pathFiltration d).le s) le_rfl) hΦ_bdd hf_Δ hf_sq hf_m
    hε hε1 hΔ hsq hm htail
  change |∫ ω, Φ ω * (Z t ω - Z s ω) ∂P - _| ≤ _ at hdiff
  rw [hZ_zero, zero_sub, abs_neg] at hdiff
  exact hdiff.trans_eq (by dsimp only [C, It, Is]; ring)

/-- Specialization of `exists_approxMart_sq_sub_qv_bound` to Schwartz test functions
`f ∈ 𝓢(ℝ^d, ℝ)`. -/
theorem exists_approxMart_sq_sub_qv_bound_schwartz {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsEnvironmentCovariance g)
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_cont : ∀ m, Continuous (h m))
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (hcompact : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ ε > 0,
      ∃ N₀, ∀ N ≥ N₀, ∀ x ∈ K, ∀ y ∈ K,
        |g (x, y) - ∑ m ∈ Finset.range N, h m x * h m y| < ε)
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ}
    (hlim : IsChainWeakLimit μ C_g h P φ)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {s t : ℝ≥0} (hst : s ≤ t) :
    ∃ C ≥ 0, ∀ (Φ : PathSpace d → ℝ) (M_Φ : ℝ),
      Measurable[pathFiltration d s] Φ → (∀ ω, |Φ ω| ≤ M_Φ) →
      ∀ {N : ℕ} (f_Δ f_sq : EuclideanSpace ℝ (Fin d) → ℝ)
        (f_m : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) {ε : ℝ},
      Measurable f_Δ → Measurable f_sq → (∀ m, Measurable (f_m m)) →
      0 < ε → ε ≤ 1 →
      (∀ x, |Δ (f : EuclideanSpace ℝ (Fin d) → ℝ) x - f_Δ x| ≤ ε) →
      (∀ x, |((f : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 - f_sq x| ≤ ε) →
      (∀ m : Fin N, ∀ x,
        |h m.1 x * (f : EuclideanSpace ℝ (Fin d) → ℝ) x - f_m m x| ≤ ε / ((N : ℝ) + 1)) →
      (∀ x y, |(f : EuclideanSpace ℝ (Fin d) → ℝ) x * (f : EuclideanSpace ℝ (Fin d) → ℝ) y *
        (g (x, y) - ∑ m ∈ Finset.range N, h m x * h m y)| ≤ ε) →
      |∫ ω, Φ ω *
        (((approxTestMartingale pathMeasure (f : EuclideanSpace ℝ (Fin d) → ℝ) f_Δ t ω) ^ 2 -
            approxQuadVar pathMeasure f_sq f_m t ω) -
          ((approxTestMartingale pathMeasure (f : EuclideanSpace ℝ (Fin d) → ℝ) f_Δ s ω) ^ 2 -
            approxQuadVar pathMeasure f_sq f_m s ω)) ∂P| ≤
        C * M_Φ * ε :=
  exists_approxMart_sq_sub_qv_bound hg hh_cont hsum hcompact hlim (isBoundedC2_schwartz f) hst

private example (d : ℕ) : True := by
  let g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 1
  let h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun m _ ↦ if m = 0 then 1 else 0
  have hg : IsEnvironmentCovariance g := isEnvironmentCovariance_const zero_le_one
  have hh_cont : ∀ m, Continuous (h m) := fun _ ↦ continuous_const
  have hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ (1 : ℝ) := fun N _ ↦ by
    cases N with
    | zero => simp
    | succ N => rw [Finset.sum_range_succ']; simp [h]
  have htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ (1 : ℝ) := fun N _ _ ↦ by
    cases N with
    | zero => simp
    | succ N => rw [Finset.sum_range_succ']; simp [h]
  have hcompact : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ ε > 0,
      ∃ N₀, ∀ N ≥ N₀, ∀ x ∈ K, ∀ y ∈ K,
        |g (x, y) - ∑ m ∈ Finset.range N, h m x * h m y| < ε := fun _ _ _ hε ↦
    ⟨1, fun N hN _ _ _ _ ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
      rw [Finset.sum_range_succ']
      simpa [g, h] using hε⟩
  obtain ⟨P, φ, hlim⟩ :=
    exists_pathSpace_weak_limit (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) hsum htrunc
  have _ := martingale_superprocessQuadVar_of_isChainWeakLimit hg hh_cont hsum hcompact hlim
    (isBoundedC2_one d)
  obtain ⟨C, _, hbd⟩ := exists_approxMart_sq_sub_qv_bound hg hh_cont hsum hcompact hlim
    (isBoundedC2_one d) (zero_le_one : (0 : ℝ≥0) ≤ 1)
  have _ := hbd (fun _ ↦ (1 : ℝ)) 1 measurable_const (fun _ ↦ by norm_num) (N := 1)
    (fun _ ↦ 0) (fun _ ↦ 1) (fun _ _ ↦ 1) (ε := 1) measurable_const measurable_const
    (fun _ ↦ measurable_const) zero_lt_one le_rfl (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun m _ ↦ by rw [Fin.eq_zero m]; simp [h])
    (fun _ _ ↦ by simp [g, h])
  trivial

end QuadVarMartingalePassage

end PaperLib.ProbabilityTheory
