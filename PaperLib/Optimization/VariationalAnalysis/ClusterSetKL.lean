/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
public import PaperLib.Optimization.VariationalAnalysis.OMinimalKL

import PaperLib.Analysis.AnalyticOMinimality.AnalyticOMinimal
import PaperLib.Analysis.AnalyticOMinimality.ExpansionBridge.Basic
import PaperLib.Optimization.VariationalAnalysis.PolynomiallyBoundedKL
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Cluster-Set Nonsmooth Kurdyka–Łojasiewicz Descent and Analytic-Indicator Local KL

This module extends `VariationalAnalysis` with two reusable tools for nonsmooth nonconvex
optimization on finite-dimensional real normed spaces (under standard Lean axioms):

1. **Local KL regularity of locally real-analytic + definable-indicator composites**:
   `VariationalAnalysis.hasLocalSubdiffKLAt_of_analyticAt_add_charIndicator` and its
   coordinate-free linear-equivalence version
   `VariationalAnalysis.hasLocalSubdiffKLAt_of_analyticAt_add_charIndicator_comp` show that if
   `g : E → ℝ` is real-analytic at `x₀ ∈ S` (without requiring global analyticity across the
   boundary of `S`) and `S` is definable in an o-minimal expansion `D` of
   `Real.restrictedAnalyticFamily`, then `x ↦ (g x : EReal) + charIndicator S x` satisfies
   `HasLocalSubdiffKLAt` at `x₀`.
2. **Cluster-set nonsmooth Kurdyka–Łojasiewicz finite-length convergence**
   (Bolte–Sabach–Teboulle 2014):
   `VariationalAnalysis.summable_norm_sub_and_tendsto_of_kl_clusterSet` proves that for any bounded
   sequence `z : ℕ → E` satisfying sufficient decrease (`hH1`), relative subgradient error (`hH2`),
   subsequence continuity (`hH3`), and `HasLocalSubdiffKLAt φ x` at every cluster point
   `x ∈ PaperLib.Optimization.omegaLimitSet z`, every cluster point is critical, `φ` is constant
   on `PaperLib.Optimization.omegaLimitSet z`, `∑ k, ‖z (k + 1) - z k‖ < ∞`, and `z` converges to
   a critical point.

## Main declarations

- `VariationalAnalysis.hasLocalSubdiffKLAt_of_analyticAt_add_charIndicator`,
  `VariationalAnalysis.hasLocalSubdiffKLAt_of_analyticAt_add_charIndicator_comp`.
- `VariationalAnalysis.summable_norm_sub_and_tendsto_of_kl_clusterSet`.
- `VariationalAnalysis.exists_nontrivial_hasLocalSubdiffKLAt_analytic_box`,
  `VariationalAnalysis.exists_nontrivial_clusterSet_kl_descent`.
-/

public section

open Filter Set Real.OMinimalStructure
open scoped Topology

namespace VariationalAnalysis

/-! ### Local KL Property for Locally Analytic Plus Definable Indicator Functionals -/

section LocalAnalyticKL

/-- Local subdifferential KL property at `x₀ ∈ S` for `(g · : EReal) + charIndicator S` whenever
`g : (Fin n → ℝ) → ℝ` is real-analytic at `x₀` and `S` is definable in an o-minimal expansion
`D` of `Real.restrictedAnalyticFamily`. -/
theorem hasLocalSubdiffKLAt_of_analyticAt_add_charIndicator {D : Real.OMinimalStructure}
    (hExp : D.IsExpansion Real.restrictedAnalyticFamily) {n : ℕ}
    {g : (Fin n → ℝ) → ℝ} {S : Set (Fin n → ℝ)} {x₀ : Fin n → ℝ}
    (hg : AnalyticAt ℝ g x₀) (hS : D.IsDefinable S) (hx₀ : x₀ ∈ S) :
    HasLocalSubdiffKLAt (fun x ↦ (g x : EReal) + charIndicator S x) x₀ := by
  let U : Set (Fin n → ℝ) := {x | AnalyticAt ℝ g x}
  have hU_open : IsOpen U := isOpen_analyticAt ℝ g
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.1 (hU_open.mem_nhds hg)
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  let a : Fin n → ℝ := fun i ↦ x₀ i - δ
  let b : Fin n → ℝ := fun i ↦ x₀ i + δ
  let B : Set (Fin n → ℝ) := Real.compactBox a b
  have hab : ∀ i : Fin n, a i < b i := fun i ↦ by dsimp [a, b]; linarith
  have hball_sub_B : Metric.ball x₀ δ ⊆ B := fun x hx ↦
    Real.mem_compactBox_iff.2 fun i ↦ by
      have hi : |x i - x₀ i| ≤ δ := by
        simpa [Real.dist_eq] using (dist_pi_le_iff hδ_pos.le).1 (Metric.mem_ball.1 hx).le i
      rw [abs_le] at hi; exact ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hB_sub_U : B ⊆ U := fun x hx ↦ hball <| Metric.mem_ball.2 <|
    ((dist_pi_le_iff hδ_pos.le).2 fun i ↦ by
      obtain ⟨h1, h2⟩ := (Real.mem_compactBox_iff.1 hx) i
      rw [Real.dist_eq, abs_le]
      exact ⟨by dsimp [a] at h1; linarith, by dsimp [b] at h2; linarith⟩).trans_lt
      (half_lt_self hr_pos)
  have hgB : D.IsDefinableFun B g :=
    Real.OMinimalStructure.isDefinableFun_compactBox_of_analyticOnNhd
      hExp hab hU_open hB_sub_U (fun _ hx ↦ hx)
  have hB_def : D.IsDefinable B := by
    dsimp [B]; rw [Real.compactBox_def]; exact isDefinable_pi_Icc D a b
  have hg_ext : D.IsDefinableFun Set.univ (B.indicator g) := by
    have hglue := hgB.glue (IsDefinableFun.const (IsDefinable.univ D n) 0)
      (h := B.indicator g) (fun x hx ↦ Set.indicator_of_mem hx g)
      (fun x hx ↦ Set.indicator_of_notMem hx.2 g)
    rwa [Set.union_univ] at hglue
  let Ψ : (Fin n → ℝ) → EReal :=
    fun x ↦ ((B.indicator g x : ℝ) : EReal) + charIndicator (S ∩ B) x
  have hΨ_def : IsDefinableEReal D Ψ :=
    isDefinableEReal_add (isDefinableEReal_coe hg_ext)
      (isDefinableEReal_charIndicator (hS.inter hB_def))
  have hx₀B : x₀ ∈ B := hball_sub_B (Metric.mem_ball_self hδ_pos)
  have hΨ_top : Ψ x₀ ≠ ⊤ := by
    dsimp [Ψ]
    rw [charIndicator_of_mem (show x₀ ∈ S ∩ B from ⟨hx₀, hx₀B⟩), add_zero]
    exact EReal.coe_ne_top _
  have hΨ_kl : HasLocalSubdiffKLAt Ψ x₀ := hasLocalSubdiffKLAt_of_isDefinableEReal hΨ_def hΨ_top
  refine (hasLocalSubdiffKLAt_congr_nhds ?_).1 hΨ_kl
  filter_upwards [Metric.ball_mem_nhds x₀ hδ_pos] with x hx
  have hxB : x ∈ B := hball_sub_B hx
  dsimp [Ψ]; rw [Set.indicator_of_mem hxB]
  by_cases hxS : x ∈ S
  · rw [charIndicator_of_mem (show x ∈ S ∩ B from ⟨hxS, hxB⟩), charIndicator_of_mem hxS]
  · rw [charIndicator_of_notMem (show x ∉ S ∩ B from fun h ↦ hxS h.1),
      charIndicator_of_notMem hxS]

/-- Coordinate-free finite-dimensional version of
`hasLocalSubdiffKLAt_of_analyticAt_add_charIndicator` along a continuous linear equivalence
`e : (Fin n → ℝ) ≃L[ℝ] E`. -/
theorem hasLocalSubdiffKLAt_of_analyticAt_add_charIndicator_comp {D : Real.OMinimalStructure}
    (hExp : D.IsExpansion Real.restrictedAnalyticFamily) {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {S : Set E} {x₀ : E} (e : (Fin n → ℝ) ≃L[ℝ] E)
    (hg : AnalyticAt ℝ g x₀) (hS : D.IsDefinable (e ⁻¹' S)) (hx₀ : x₀ ∈ S) :
    HasLocalSubdiffKLAt (fun x ↦ (g x : EReal) + charIndicator S x) x₀ := by
  let u₀ : Fin n → ℝ := e.symm x₀
  have heu₀ : e u₀ = x₀ := e.apply_symm_apply x₀
  have hg_comp : AnalyticAt ℝ (g ∘ e) u₀ :=
    (heu₀.symm ▸ hg).comp ((e : (Fin n → ℝ) →L[ℝ] E).analyticAt u₀)
  have hu₀ : u₀ ∈ e ⁻¹' S := by simp [u₀, heu₀, hx₀]
  have hkl_pull := hasLocalSubdiffKLAt_of_analyticAt_add_charIndicator hExp hg_comp hS hu₀
  have hfun : (fun u : Fin n → ℝ ↦ ((g ∘ e) u : EReal) + charIndicator (e ⁻¹' S) u) =
      (fun x : E ↦ (g x : EReal) + charIndicator S x) ∘ e := by
    ext u; dsimp [Function.comp_apply]
    by_cases hu : e u ∈ S
    · rw [charIndicator_of_mem (show u ∈ e ⁻¹' S from hu), charIndicator_of_mem hu]
    · rw [charIndicator_of_notMem (show u ∉ e ⁻¹' S from hu), charIndicator_of_notMem hu]
  rw [hfun] at hkl_pull
  exact heu₀ ▸ (hasLocalSubdiffKLAt_comp_continuousLinearEquiv e).1 hkl_pull

end LocalAnalyticKL

/-! ### Cluster-Set Nonsmooth Kurdyka–Łojasiewicz Finite-Length Convergence -/

section ClusterSetKLDescent

/-- **Cluster-set nonsmooth Kurdyka–Łojasiewicz finite-length convergence theorem**
(Bolte–Sabach–Teboulle 2014). Let `φ : E → EReal` never take `-∞` on a finite-dimensional real
normed space `E`, and let `z : ℕ → E` be a bounded sequence with `∀ k, φ (z k) ≠ ⊤` satisfying
sufficient decrease (`hH1`), relative subgradient error (`hH2`), subsequence continuity (`hH3`),
and `HasLocalSubdiffKLAt φ x` at every cluster point `x ∈ PaperLib.Optimization.omegaLimitSet z`.
Then every cluster point of `z` is a critical point of `φ`, `φ` takes a constant finite limit
value on `PaperLib.Optimization.omegaLimitSet z`, `z` has finite length
`Summable (fun k ↦ ‖z (k + 1) - z k‖)`, and `z` converges to a critical point
`z_star ∈ PaperLib.Optimization.omegaLimitSet z`. -/
theorem summable_norm_sub_and_tendsto_of_kl_clusterSet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E → EReal} {z : ℕ → E}
    (hbot : ∀ x, φ x ≠ ⊥)
    (hbdd : Bornology.IsBounded (Set.range z))
    (htop : ∀ k, φ (z k) ≠ ⊤)
    (hH1 : ∃ a > (0 : ℝ), ∀ k,
      φ (z (k + 1)) + ((a * ‖z (k + 1) - z k‖ ^ 2 : ℝ) : EReal) ≤ φ (z k))
    (hH2 : ∃ b > (0 : ℝ), ∀ k,
      ∃ w ∈ limitingSubdiff φ (z (k + 1)), ‖w‖ ≤ b * ‖z (k + 1) - z k‖)
    (hH3 : ∀ (x : E) (σ : ℕ → ℕ), StrictMono σ → Tendsto (z ∘ σ) atTop (𝓝 x) →
      φ x ≠ ⊤ ∧ Tendsto (fun j ↦ (φ (z (σ j))).toReal) atTop (𝓝 (φ x).toReal))
    (hkl : ∀ x ∈ PaperLib.Optimization.omegaLimitSet z, HasLocalSubdiffKLAt φ x) :
    (∀ x ∈ PaperLib.Optimization.omegaLimitSet z, (0 : E →L[ℝ] ℝ) ∈ limitingSubdiff φ x) ∧
      (∃ c_star : ℝ, Tendsto (fun k ↦ (φ (z k)).toReal) atTop (𝓝 c_star) ∧
        ∀ x ∈ PaperLib.Optimization.omegaLimitSet z, φ x = (c_star : EReal)) ∧
      Summable (fun k ↦ ‖z (k + 1) - z k‖) ∧
      ∃ z_star ∈ PaperLib.Optimization.omegaLimitSet z, Tendsto z atTop (𝓝 z_star) ∧
        (0 : E →L[ℝ] ℝ) ∈ limitingSubdiff φ z_star := by
  rcases hH1 with ⟨a, ha_pos, hdesc⟩; rcases hH2 with ⟨b, hb_pos, hrel⟩
  let e : ℕ → ℝ := fun k ↦ (φ (z k)).toReal
  have he_desc : ∀ k, e (k + 1) + a * ‖z (k + 1) - z k‖ ^ 2 ≤ e k := fun k ↦ by
    have hk := hdesc k
    rwa [← EReal.coe_toReal (htop (k + 1)) (hbot (z (k + 1))),
      ← EReal.coe_toReal (htop k) (hbot (z k)), ← EReal.coe_add, EReal.coe_le_coe_iff] at hk
  have he_anti : Antitone e := antitone_nat_of_succ_le fun k ↦ by
    linarith [he_desc k, mul_nonneg ha_pos.le (sq_nonneg ‖z (k + 1) - z k‖)]
  have hΩ_ne : (PaperLib.Optimization.omegaLimitSet z).Nonempty :=
    PaperLib.Optimization.nonempty_omegaLimitSet_of_isBounded hbdd
  have hΩ_comp : IsCompact (PaperLib.Optimization.omegaLimitSet z) :=
    PaperLib.Optimization.isCompact_omegaLimitSet_of_isBounded hbdd
  obtain ⟨x₀, hx₀Ω⟩ := hΩ_ne
  obtain ⟨σ₀, hσ₀_mono, hσ₀_lim⟩ :=
    PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.1 hx₀Ω
  obtain ⟨_, hσ₀_val⟩ := hH3 x₀ σ₀ hσ₀_mono hσ₀_lim
  let c_star : ℝ := (φ x₀).toReal
  have hc_le : ∀ k, c_star ≤ e k := fun k ↦ le_of_tendsto hσ₀_val <| by
    filter_upwards [eventually_ge_atTop k] with j hj; exact he_anti (hj.trans (hσ₀_mono.id_le j))
  have he_lim : Tendsto e atTop (𝓝 c_star) := by
    have hconv := tendsto_atTop_ciInf he_anti ⟨c_star, by rintro _ ⟨k, rfl⟩; exact hc_le k⟩
    rwa [tendsto_nhds_unique (hconv.comp hσ₀_mono.tendsto_atTop) hσ₀_val] at hconv
  have hΩ_const : ∀ x ∈ PaperLib.Optimization.omegaLimitSet z, φ x = (c_star : EReal) :=
    fun x hx ↦ by
    obtain ⟨σ, hσ_mono, hσ_lim⟩ :=
      PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.1 hx
    obtain ⟨hx_top, hσ_val⟩ := hH3 x σ hσ_mono hσ_lim
    rw [← tendsto_nhds_unique hσ_val (he_lim.comp hσ_mono.tendsto_atTop),
      EReal.coe_toReal hx_top (hbot x)]
  have hstep_sq_sum : ∀ N : ℕ, ∑ k ∈ Finset.range N, a * ‖z (k + 1) - z k‖ ^ 2 ≤ e 0 - c_star :=
    fun N ↦ by
      have htel : ∑ k ∈ Finset.range N, (e k - e (k + 1)) = e 0 - e N := by
        induction N with | zero => simp | succ N ih => rw [Finset.sum_range_succ, ih]; ring
      exact (Finset.sum_le_sum fun k _ ↦ by linarith [he_desc k]).trans
        (htel.le.trans (by linarith [hc_le N]))
  have hstep_tendsto : Tendsto (fun k ↦ ‖z (k + 1) - z k‖) atTop (𝓝 0) := by
    have hsum_sq := summable_of_sum_range_le
      (fun k ↦ mul_nonneg ha_pos.le (sq_nonneg _)) hstep_sq_sum
    have hsq0 : Tendsto (fun k ↦ ‖z (k + 1) - z k‖ ^ 2) atTop (𝓝 0) := by
      simpa [inv_mul_cancel_left₀ ha_pos.ne'] using hsum_sq.tendsto_atTop_zero.const_mul a⁻¹
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
    rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)
  have hΩ_crit : ∀ x ∈ PaperLib.Optimization.omegaLimitSet z,
      (0 : E →L[ℝ] ℝ) ∈ limitingSubdiff φ x := fun x hx ↦ by
    obtain ⟨σ, hσ_mono, hσ_lim⟩ :=
      PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.1 hx
    have hσ_succ : ∀ j, ∃ m, σ (j + 1) = m + 1 := fun j ↦
      Nat.exists_eq_succ_of_ne_zero ((Nat.zero_le (σ 0)).trans_lt (hσ_mono (Nat.succ_pos j))).ne'
    choose m hm using hσ_succ; choose w hw_mem hw_norm using hrel
    have hm_tendsto : Tendsto m atTop atTop := tendsto_atTop_atTop.2 fun N ↦ by
      obtain ⟨J, hJ⟩ := tendsto_atTop_atTop.1 hσ_mono.tendsto_atTop (N + 1)
      refine ⟨J, fun j hj ↦ ?_⟩
      have h1 := hJ (j + 1) (hj.trans (Nat.le_succ j)); rw [hm j] at h1; omega
    have hw_zero : Tendsto (fun j ↦ w (m j)) atTop (𝓝 (0 : E →L[ℝ] ℝ)) :=
      tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun j ↦ hw_norm (m j)) (by simpa using (hstep_tendsto.comp hm_tendsto).const_mul b)
    have hu_lim : Tendsto (fun j ↦ z (m j + 1)) atTop (𝓝 x) :=
      (hσ_lim.comp (tendsto_add_atTop_nat 1)).congr fun j ↦ by simp [Function.comp_apply, hm j]
    have hval_lim : Tendsto (fun j ↦ (φ (z (m j + 1))).toReal) atTop (𝓝 (φ x).toReal) := by
      rw [hΩ_const x hx, EReal.toReal_coe]
      exact (he_lim.comp (hσ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat 1))).congr fun j ↦ by
        simp [e, Function.comp_apply, hm j]
    exact mem_limitingSubdiff_of_tendsto (hbot x)
      (by rw [hΩ_const x hx]; exact EReal.coe_ne_top _) (fun j ↦ hw_mem (m j))
      hu_lim hval_lim hw_zero
  have hsumm : Summable (fun k ↦ ‖z (k + 1) - z k‖) := by
    by_cases hhit : ∃ k₀, e k₀ = c_star
    · rcases hhit with ⟨k₀, hk₀⟩
      have hzero : ∀ k ≥ k₀, ‖z (k + 1) - z k‖ = 0 := fun k hk ↦ by
        have h1 : e (k + 1) = c_star :=
          le_antisymm ((he_anti (hk.trans (Nat.le_succ k))).trans_eq hk₀) (hc_le (k + 1))
        have h2 : e k = c_star := le_antisymm ((he_anti hk).trans_eq hk₀) (hc_le k)
        exact sq_eq_zero_iff.1 <| le_antisymm
          (nonpos_of_mul_nonpos_right (by linarith [he_desc k]) ha_pos) (sq_nonneg _)
      rw [← summable_nat_add_iff k₀]
      exact (summable_zero (α := ℝ) (β := ℕ)).congr fun k ↦
        (hzero (k + k₀) (Nat.le_add_left k₀ k)).symm
    · push Not at hhit
      have he_gt : ∀ k, c_star < e k := fun k ↦ lt_of_le_of_ne (hc_le k) (Ne.symm (hhit k))
      obtain ⟨ε, hε_pos, η, ψ, hKL⟩ :=
        exists_uniform_subdiffKL_of_isCompact hΩ_comp ⟨x₀, hx₀Ω⟩ hΩ_const hkl
      obtain ⟨K, hK⟩ := eventually_atTop.1 <|
        ((PaperLib.Optimization.tendsto_infDist_omegaLimitSet_of_isBounded hbdd).eventually
          (Iio_mem_nhds hε_pos)).and
          (he_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right c_star hKL.1.eta_pos)))
      let d : ℕ → ℝ := fun k ↦ ‖z (k + 1) - z k‖
      let Δ : ℕ → ℝ := fun k ↦ ψ (e k - c_star) - ψ (e (k + 1) - c_star)
      have hstep_ineq : ∀ m ≥ K, 2 * d (m + 1) ≤ d m + (b / a) * Δ (m + 1) := fun m hm ↦ by
        obtain ⟨hdist_m1, he_m1⟩ := hK (m + 1) (hm.trans (Nat.le_succ m))
        obtain ⟨w, hw_mem, hw_norm⟩ := hrel m
        have hkl_m1 :=
          hKL.2 (z (m + 1)) hdist_m1 (hbot _) (htop _) ⟨he_gt (m + 1), he_m1⟩ w hw_mem
        have hderiv_pos : 0 < deriv ψ (e (m + 1) - c_star) :=
          hKL.1.deriv_pos ⟨sub_pos.2 (he_gt (m + 1)), by linarith⟩
        have h1_le : 1 ≤ deriv ψ (e (m + 1) - c_star) * (b * d m) :=
          hkl_m1.trans (mul_le_mul_of_nonneg_left hw_norm hderiv_pos.le)
        have htan : deriv ψ (e (m + 1) - c_star) * (e (m + 1) - e (m + 2)) ≤ Δ (m + 1) := by
          simpa [Δ, sub_sub_sub_cancel_right] using hKL.1.mul_sub_le_sub
            (sub_nonneg.2 (hc_le (m + 2)))
            (sub_le_sub_right (he_anti (Nat.le_succ (m + 1))) c_star) (by linarith)
            (sub_pos.2 (he_gt (m + 1)))
        have hΔ_nonneg : 0 ≤ Δ (m + 1) :=
          (mul_nonneg hderiv_pos.le (sub_nonneg.2 (he_anti (Nat.le_succ (m + 1))))).trans htan
        have ha_d : a * d (m + 1) ^ 2 ≤ e (m + 1) - e (m + 2) := by linarith [he_desc (m + 1)]
        have hmul : a * d (m + 1) ^ 2 ≤
            (deriv ψ (e (m + 1) - c_star) * (b * d m)) * (e (m + 1) - e (m + 2)) :=
          (one_mul (a * d (m + 1) ^ 2)).symm.le.trans <| mul_le_mul h1_le ha_d
            (mul_nonneg ha_pos.le (sq_nonneg _))
            (mul_nonneg hderiv_pos.le (mul_nonneg hb_pos.le (norm_nonneg _)))
        have hmul2 : a * d (m + 1) ^ 2 ≤ b * d m * Δ (m + 1) :=
          (by linarith : a * d (m + 1) ^ 2 ≤
            b * d m * (deriv ψ (e (m + 1) - c_star) * (e (m + 1) - e (m + 2)))).trans
            (mul_le_mul_of_nonneg_left htan (mul_nonneg hb_pos.le (norm_nonneg _)))
        have hquad : d (m + 1) ^ 2 ≤ ((b / a) * Δ (m + 1)) * d m := by
          rw [show ((b / a) * Δ (m + 1)) * d m = (b * d m * Δ (m + 1)) / a by ring]
          exact (le_div_iff₀ ha_pos).2 (by linarith)
        have hC_nn : 0 ≤ (b / a) * Δ (m + 1) := mul_nonneg (div_pos hb_pos ha_pos).le hΔ_nonneg
        have hsq : (2 * d (m + 1)) ^ 2 ≤ (d m + (b / a) * Δ (m + 1)) ^ 2 := by
          nlinarith [sq_nonneg (d m - (b / a) * Δ (m + 1))]
        nlinarith [norm_nonneg (z (m + 2) - z (m + 1)), norm_nonneg (z (m + 1) - z m)]
      have htel_Δ : ∀ N : ℕ, ∑ j ∈ Finset.range N, Δ (K + j + 1) =
          ψ (e (K + 1) - c_star) - ψ (e (K + N + 1) - c_star) := fun N ↦ by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          simp only [Δ, show K + N + 1 + 1 = K + (N + 1) + 1 by omega]; ring
      have hpartial : ∀ N : ℕ, ∑ j ∈ Finset.range N, d (K + j + 1) ≤
          d K + (b / a) * ψ (e (K + 1) - c_star) := fun N ↦ by
        have hsum_ineq : 2 * ∑ j ∈ Finset.range N, d (K + j + 1) ≤
            (∑ j ∈ Finset.range N, d (K + j)) +
              (b / a) * ∑ j ∈ Finset.range N, Δ (K + j + 1) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun j _ ↦ hstep_ineq (K + j) (Nat.le_add_right K j)
        have hshift : ∑ j ∈ Finset.range N, d (K + j) ≤
            d K + ∑ j ∈ Finset.range N, d (K + j + 1) := by
          induction N with
          | zero => simp [d, norm_nonneg]
          | succ N _ =>
            rw [Finset.sum_range_succ', Finset.sum_range_succ, add_zero]
            have hcongr : ∑ j ∈ Finset.range N, d (K + (j + 1)) =
                ∑ j ∈ Finset.range N, d (K + j + 1) := rfl
            rw [hcongr]; linarith [norm_nonneg (z (K + N + 1 + 1) - z (K + N + 1))]
        have hψ_nn : 0 ≤ ψ (e (K + N + 1) - c_star) :=
          hKL.1.nonneg ⟨sub_nonneg.2 (hc_le _), by linarith [(hK (K + N + 1) (by omega)).2]⟩
        rw [htel_Δ N] at hsum_ineq
        have hba_nn : 0 ≤ b / a := (div_pos hb_pos ha_pos).le
        nlinarith
      exact (summable_nat_add_iff (K + 1)).1 <| summable_of_sum_range_le (fun _ ↦ norm_nonneg _)
        fun N ↦ by
          convert hpartial N using 1
          exact Finset.sum_congr rfl fun j _ ↦ congrArg d (by omega)
  have hcauchy : CauchySeq z := cauchySeq_of_summable_dist
    (by simpa [dist_eq_norm, norm_sub_rev] using hsumm)
  obtain ⟨z_star, hz_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hz_mem : z_star ∈ PaperLib.Optimization.omegaLimitSet z :=
    PaperLib.Optimization.mem_omegaLimitSet_of_tendsto hz_lim
  exact ⟨hΩ_crit, ⟨c_star, he_lim, hΩ_const⟩, hsumm, z_star, hz_mem, hz_lim,
    hΩ_crit z_star hz_mem⟩

end ClusterSetKLDescent

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- `[Nontrivial]` positive witness for `hasLocalSubdiffKLAt_of_analyticAt_add_charIndicator`:
the restricted Boltzmann entropy plus compact-box indicator
`x ↦ (x 0 * Real.log (x 0) : EReal) + charIndicator (Real.compactBox ![1 / 2] ![2]) x`
satisfies `HasLocalSubdiffKLAt` at `![1]`. -/
theorem exists_nontrivial_hasLocalSubdiffKLAt_analytic_box :
    ∃ (φ : (Fin 1 → ℝ) → EReal) (x₀ : Fin 1 → ℝ),
      φ = (fun x ↦ ((x 0 * Real.log (x 0) : ℝ) : EReal) +
        charIndicator (Real.compactBox ![1 / 2] ![2]) x) ∧
      x₀ = ![1] ∧
      HasLocalSubdiffKLAt φ x₀ := by
  let S : Set (Fin 1 → ℝ) := Real.compactBox ![1 / 2] ![2]
  let g : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0 * Real.log (x 0)
  have hS_def : Real.anDivOMinimalStructure.IsDefinable S := by
    dsimp [S]; rw [Real.compactBox_def]; exact isDefinable_pi_Icc _ _ _
  have hg_an : AnalyticAt ℝ g ![1] := by
    let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
    have hlog : AnalyticAt ℝ Real.log (proj0 ![1]) := analyticAt_log (by simp [proj0])
    exact (proj0.analyticAt ![1]).mul (hlog.comp (proj0.analyticAt ![1]))
  have hx₀S : (![1] : Fin 1 → ℝ) ∈ S := by
    rw [Real.mem_compactBox_iff]; intro i; fin_cases i; norm_num
  exact ⟨_, ![1], rfl, rfl,
    hasLocalSubdiffKLAt_of_analyticAt_add_charIndicator
      Real.isExpansion_anDivOMinimalStructure_restrictedAnalyticFamily hg_an hS_def hx₀S⟩

/-- `[Nontrivial]` positive witness for `summable_norm_sub_and_tendsto_of_kl_clusterSet`:
geometric contraction `z k = (1 / 2 : ℝ) ^ k` on `ℝ` under the quadratic objective
`φ x = (x ^ 2 : EReal)`. -/
theorem exists_nontrivial_clusterSet_kl_descent :
    ∃ (φ : ℝ → EReal) (z : ℕ → ℝ),
      (∀ x, φ x ≠ ⊥) ∧
      Bornology.IsBounded (Set.range z) ∧
      (∀ k, φ (z k) ≠ ⊤) ∧
      (∃ a > (0 : ℝ), ∀ k,
        φ (z (k + 1)) + ((a * ‖z (k + 1) - z k‖ ^ 2 : ℝ) : EReal) ≤ φ (z k)) ∧
      (∃ b > (0 : ℝ), ∀ k,
        ∃ w ∈ limitingSubdiff φ (z (k + 1)), ‖w‖ ≤ b * ‖z (k + 1) - z k‖) ∧
      (∀ (x : ℝ) (σ : ℕ → ℕ), StrictMono σ → Tendsto (z ∘ σ) atTop (𝓝 x) →
        φ x ≠ ⊤ ∧ Tendsto (fun j ↦ (φ (z (σ j))).toReal) atTop (𝓝 (φ x).toReal)) ∧
      (∀ x ∈ PaperLib.Optimization.omegaLimitSet z, HasLocalSubdiffKLAt φ x) := by
  let φ : ℝ → EReal := fun x ↦ ((x ^ 2 : ℝ) : EReal)
  let z : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  have hbot : ∀ x, φ x ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hbdd : Bornology.IsBounded (Set.range z) := by
    refine isBounded_iff_forall_norm_le.2 ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_one₀ (by positivity) (by norm_num)
  have htop : ∀ k, φ (z k) ≠ ⊤ := fun _ ↦ EReal.coe_ne_top _
  have hH1 : ∃ a > (0 : ℝ), ∀ k,
      φ (z (k + 1)) + ((a * ‖z (k + 1) - z k‖ ^ 2 : ℝ) : EReal) ≤ φ (z k) := by
    refine ⟨3, by norm_num, fun k ↦ ?_⟩
    dsimp [φ]
    norm_cast
    have hzk : z (k + 1) = z k / 2 := by simp [z, pow_succ]; ring
    rw [hzk, sq_abs]
    linarith [sq_nonneg (z k)]
  have hH2 : ∃ b > (0 : ℝ), ∀ k,
      ∃ w ∈ limitingSubdiff φ (z (k + 1)), ‖w‖ ≤ b * ‖z (k + 1) - z k‖ := by
    refine ⟨2, by norm_num, fun k ↦ ?_⟩
    have hcd : ContDiffAt ℝ 1 (fun x : ℝ ↦ x ^ 2) (z (k + 1)) :=
      (contDiff_id.pow 2).contDiffAt
    have hderiv : HasFDerivAt (fun x : ℝ ↦ x ^ 2)
        (ContinuousLinearMap.toSpanSingleton ℝ (2 * z (k + 1))) (z (k + 1)) := by
      simpa using (hasDerivAt_pow 2 (z (k + 1))).hasFDerivAt
    refine ⟨ContinuousLinearMap.toSpanSingleton ℝ (2 * z (k + 1)), ?_, ?_⟩
    · rw [limitingSubdiff_coe_eq_singleton_of_contDiffAt hcd, hderiv.fderiv]
      exact Set.mem_singleton _
    · rw [ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs, Real.norm_eq_abs]
      have hzk : z (k + 1) = z k / 2 := by simp [z, pow_succ]; ring
      rw [hzk]
      have hz_nn : 0 ≤ z k := by positivity
      rw [abs_of_nonneg (by positivity), abs_of_nonpos (by linarith)]
      linarith
  have hH3 : ∀ (x : ℝ) (σ : ℕ → ℕ), StrictMono σ → Tendsto (z ∘ σ) atTop (𝓝 x) →
      φ x ≠ ⊤ ∧ Tendsto (fun j ↦ (φ (z (σ j))).toReal) atTop (𝓝 (φ x).toReal) := by
    intro x σ _ hlim
    refine ⟨EReal.coe_ne_top _, ?_⟩
    exact (continuous_pow 2).continuousAt.tendsto.comp hlim
  have hkl : ∀ x ∈ PaperLib.Optimization.omegaLimitSet z, HasLocalSubdiffKLAt φ x := by
    intro x _
    have hφ_def : IsDefinableEReal Real.semialgebraicOMinimalStructure
        (fun u : Fin 1 → ℝ ↦ φ (u 0)) := by
      convert isDefinableEReal_mvPolynomial Real.semialgebraicOMinimalStructure
        (MvPolynomial.X (0 : Fin 1) ^ 2) using 1
      ext u; simp [φ]
    let e : (Fin 1 → ℝ) ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
    have hcomp : (fun u : Fin 1 → ℝ ↦ φ (u 0)) = φ ∘ e := by
      ext u; simp [e]
    rw [hcomp] at hφ_def
    have hcd : ContDiffAt ℝ 1 (fun y : ℝ ↦ y ^ 2) x := (contDiff_id.pow 2).contDiffAt
    have hderiv : HasFDerivAt (fun y : ℝ ↦ y ^ 2)
        (ContinuousLinearMap.toSpanSingleton ℝ (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).hasFDerivAt
    exact (isSubdiffKLFun_of_isDefinableEReal_comp e hφ_def) x
      ⟨ContinuousLinearMap.toSpanSingleton ℝ (2 * x), by
        rw [limitingSubdiff_coe_eq_singleton_of_contDiffAt hcd, hderiv.fderiv]
        exact Set.mem_singleton _⟩
  exact ⟨φ, z, hbot, hbdd, htop, hH1, hH2, hH3, hkl⟩

end Witnesses

end VariationalAnalysis
