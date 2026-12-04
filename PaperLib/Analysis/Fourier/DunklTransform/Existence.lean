/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.DunklTransform.Operator
public import PaperLib.Meta.Megatheorem

import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Existence, Uniqueness, and Uniform Kernel Bounds for the `(k, a)`-Generalized Fourier Transform

This module establishes foundational structural properties of `(k, a)`-Dunkl integral-kernel and
oscillator transform pairs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
— unitary uniqueness from the bounded-support integral kernel, the universal lower bound `1 ≤ M` on
uniform kernel bounds, unconditional existence and uniform kernel boundedness in the classical
Euclidean base case `(MeasureTheory.RootSystem.empty E, 0, 2)`, and nonpositive-dimension
nonexistence refutations — and states the canonical Ben Saïd–Kobayashi–Ørsted / Rösler /
Gorbachev–Ivanov–Tikhonov / Constales–De Bie–Lian existence and uniform kernel boundedness theorem
`MeasureTheory.exists_dunklGeneralizedFourier` together with its canonical
`@[megatheorem_corollary]` operators, bounded-support and dominated-convergence integral
representations, and `L¹ → L^∞` endpoint bounds.

## Main declarations

* `MeasureTheory.IsDunklTransformKernel.unique_unitary`,
  `MeasureTheory.IsDunklOscillatorTransform.unique_unitary`: a `(k, a)`-Dunkl kernel `B` uniquely
  determines its unitary operator `U` on `Lp ℂ 2 (dunklMeasure R k a)` from its bounded-support
  integral representation.
* `MeasureTheory.IsDunklTransformKernel.one_le_bound`: every uniform bound `M` on `B` satisfies
  `1 ≤ M` (since `B 0 0 = 1`).
* `MeasureTheory.exists_uniformBound_euclidean`,
  `MeasureTheory.exists_isDunklTransformKernel_euclidean`: unconditional Euclidean base case `M = 1`
  at `(MeasureTheory.RootSystem.empty E, 0, 2)` under standard Lean axioms.
* `MeasureTheory.not_exists_isDunklTransformKernel_of_nonpos_dim`,
  `MeasureTheory.not_exists_isDunklTransformKernel_empty_fin_one_one`: sharpness refutations under
  standard Lean axioms proving that no `(U, B)` satisfies `IsDunklTransformKernel R k a U B` when
  `dunklHomogeneousDim R k a ≤ 0`.
* `MeasureTheory.isAdmissibleDunklParam_rankOne_one_eighth`,
  `MeasureTheory.not_hasUniformDunklKernelParams_rankOne_one_eighth`: concrete standard-Lean-axioms
  witnesses on `EuclideanSpace ℝ (Fin 1)` proving that `(RootSystem.rankOne, 1/8, 1)` is admissible
  yet lies strictly outside `HasUniformDunklKernelParams`.
* `MeasureTheory.exists_dunklGeneralizedFourier`: published Ben Saïd–Kobayashi–Ørsted / Rösler /
  Gorbachev–Ivanov–Tikhonov / Constales–De Bie–Lian existence and uniform kernel boundedness
  `megatheorem` for `(k, a)`-Dunkl oscillator transform pairs.
* `MeasureTheory.dunklGeneralizedFourier`, `MeasureTheory.dunklGeneralizedKernel`,
  `MeasureTheory.dunklNormGeneralizedFourier`,
  `MeasureTheory.isDunklOscillatorTransform_dunklGeneralizedFourier`,
  `MeasureTheory.isDunklTransformKernel_dunklGeneralizedFourier`,
  `MeasureTheory.integrable_dunklGeneralizedKernel_mul_laguerreFunction`,
  `MeasureTheory.dunklGeneralizedKernel_laguerreEigenfunction`,
  `MeasureTheory.exists_uniformBound_dunklGeneralizedKernel`,
  `MeasureTheory.dunklGeneralizedKernel_of_roots_zero_two`,
  `MeasureTheory.dunklGeneralizedKernel_empty_zero_two`,
  `MeasureTheory.dunklGeneralizedFourier_empty_zero_two`,
  `MeasureTheory.dunklGeneralizedFourier_ae_eq_integral`,
  `MeasureTheory.dunklGeneralizedFourier_ae_eq_integral_of_integrable`,
  `MeasureTheory.dunklGeneralizedFourier_ae_eq_integral_of_uniformBound`,
  `MeasureTheory.dunklGeneralizedFourier_eLpNorm_top_le`,
  `MeasureTheory.coeFn_dunklNormGeneralizedFourier`,
  `MeasureTheory.coeFn_dunklNormGeneralizedFourier_of_integrable`,
  `MeasureTheory.coeFn_dunklNormGeneralizedFourier_of_uniformBound`,
  `MeasureTheory.dunklNormGeneralizedFourier_eLpNorm_top_le`,
  `MeasureTheory.norm_dunklGeneralizedKernel_le_one_of_gorbachevIvanovTikhonovConjecture`,
  `MeasureTheory.dunklNormGeneralizedFourier_eLpNorm_top_le_of_gorbachevIvanovTikhonovConjecture`:
  canonical `@[megatheorem_corollary]` operators, spectral eigenfunction identity, Euclidean
  reductions, bounded-support and dominated-convergence integral representations, and unconditional
  and conditional `L¹ → L^∞` dispersive bounds.
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal Real RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Uniqueness, Lower Bound, Euclidean Base Case, and Sharpness Refutation -/

section StructuralProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Unitary uniqueness**: on `Lp ℂ 2 (dunklMeasure R k a)`, the integral-kernel representation on
bounded-support functions in `L¹ ∩ L²` uniquely determines the unitary operator `U` (by closed-ball
truncation and density of finite-measure simple functions in `L²`). -/
theorem IsDunklTransformKernel.unique_unitary {R : RootSystem E} {k : E → ℝ} {a : ℝ}
    {U₁ U₂ : Lp ℂ 2 (dunklMeasure R k a) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure R k a)} {B : E → E → ℂ}
    (h₁ : IsDunklTransformKernel R k a U₁ B) (h₂ : IsDunklTransformKernel R k a U₂ B) :
    U₁ = U₂ := by
  refine LinearIsometryEquiv.ext fun f ↦ ?_
  let μ := dunklMeasure R k a
  refine Lp.induction (p := (2 : ℝ≥0∞)) (μ := μ) (by norm_num)
    (motive := fun g : Lp ℂ 2 μ ↦ U₁ g = U₂ g) ?_ ?_ ?_ f
  · intro c s hs hμs
    let g : Lp ℂ 2 μ := indicatorConstLp 2 hs hμs.ne c
    let g_fun : E → ℂ := s.indicator fun _ : E ↦ c
    have hs_n (n : ℕ) : MeasurableSet (s ∩ Metric.closedBall (0 : E) (n : ℝ)) :=
      hs.inter measurableSet_closedBall
    have hμsn (n : ℕ) : μ (s ∩ Metric.closedBall (0 : E) (n : ℝ)) < ⊤ :=
      (measure_mono Set.inter_subset_left).trans_lt hμs
    let gn_fun (n : ℕ) : E → ℂ :=
      (s ∩ Metric.closedBall (0 : E) (n : ℝ)).indicator fun _ : E ↦ c
    let gn (n : ℕ) : Lp ℂ 2 μ := indicatorConstLp 2 (hs_n n) (hμsn n).ne c
    have hgn_int (n : ℕ) : Integrable (gn n : E → ℂ) μ := by
      have h1 : Integrable (gn_fun n) μ :=
        (integrable_indicator_iff (hs_n n)).mpr (integrableOn_const (hμsn n).ne)
      exact h1.congr
        (indicatorConstLp_coeFn (p := 2) (hs := hs_n n) (hμs := (hμsn n).ne) (c := c)).symm
    have hgn_supp (n : ℕ) : ∃ r : ℝ, ∀ᵐ x ∂μ, r < ‖x‖ → (gn n : E → ℂ) x = 0 := by
      refine ⟨(n : ℝ), ?_⟩
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs_n n)
        (hμs := (hμsn n).ne) (c := c)] with x hx hnx
      rw [hx]
      refine Set.indicator_of_notMem (fun hmem ↦ not_le.mpr hnx ?_) _
      simpa [Metric.mem_closedBall, dist_zero_right] using hmem.2
    have hU_eq (n : ℕ) : U₁ (gn n) = U₂ (gn n) :=
      Lp.ext ((h₁.ae_eq_integral _ (hgn_int n) (hgn_supp n)).trans
        (h₂.ae_eq_integral _ (hgn_int n) (hgn_supp n)).symm)
    have hpt_lim (x : E) : Tendsto (fun n : ℕ ↦ gn_fun n x) atTop (𝓝 (g_fun x)) := by
      obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hmem : x ∈ Metric.closedBall (0 : E) (n : ℝ) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hN.trans (Nat.cast_le.mpr hn)
      by_cases hxs : x ∈ s <;> simp [gn_fun, g_fun, hxs, hmem]
    have hg_mem : MemLp g_fun 2 μ :=
      (Lp.memLp g).ae_eq (indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := c))
    have hgn_tendsto : Tendsto gn atTop (𝓝 g) := by
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      refine (TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) ENNReal.ofNat_ne_top
        (Filter.Eventually.of_forall fun n ↦ aestronglyMeasurable_const.indicator (hs_n n)) hg_mem
        (Filter.Eventually.of_forall fun n ↦ ae_of_all _ fun x ↦ ?_)
        (ae_of_all _ hpt_lim)).congr fun n ↦ eLpNorm_congr_ae ?_
      · change ‖gn_fun n x - g_fun x‖ₑ ≤ (1 : ℝ≥0) * ‖g_fun x‖ₑ
        by_cases hxs : x ∈ s
        · by_cases hxb : x ∈ Metric.closedBall (0 : E) (n : ℝ) <;>
            simp [gn_fun, g_fun, hxs, hxb]
        · simp [gn_fun, g_fun, hxs]
      · filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs_n n)
          (hμs := (hμsn n).ne) (c := c),
          indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := c)] with x hxn hxg
        dsimp only [Pi.sub_apply, gn, g]
        rw [hxn, hxg]
    have hlim₁ : Tendsto (fun n ↦ U₁ (gn n)) atTop (𝓝 (U₁ g)) :=
      (U₁.continuous.tendsto g).comp hgn_tendsto
    have hlim₂ : Tendsto (fun n ↦ U₂ (gn n)) atTop (𝓝 (U₂ g)) :=
      (U₂.continuous.tendsto g).comp hgn_tendsto
    exact tendsto_nhds_unique (hlim₁.congr hU_eq) hlim₂
  · intro g₁ g₂ _ _ _ hg₁ hg₂
    rw [map_add, map_add, hg₁, hg₂]
  · exact isClosed_eq U₁.continuous U₂.continuous

/-- Unitary uniqueness specialized to `(k, a)`-Dunkl oscillator transform pairs sharing the same
kernel `B`. -/
theorem IsDunklOscillatorTransform.unique_unitary {R : RootSystem E} {k : E → ℝ} {a : ℝ}
    {U₁ U₂ : Lp ℂ 2 (dunklMeasure R k a) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure R k a)} {B : E → E → ℂ}
    (h₁ : IsDunklOscillatorTransform R k a U₁ B) (h₂ : IsDunklOscillatorTransform R k a U₂ B) :
    U₁ = U₂ :=
  h₁.isDunklTransformKernel.unique_unitary h₂.isDunklTransformKernel

/-- Every uniform upper bound `M` on a Dunkl transform kernel `B` satisfies `1 ≤ M` because
`B 0 0 = 1`. -/
theorem IsDunklTransformKernel.one_le_bound {R : RootSystem E} {k : E → ℝ} {a M : ℝ}
    {U : Lp ℂ 2 (dunklMeasure R k a) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure R k a)} {B : E → E → ℂ}
    (h : IsDunklTransformKernel R k a U B) (hB : ∀ ξ x : E, ‖B ξ x‖ ≤ M) : 1 ≤ M := by
  have h00 := hB 0 0
  rw [h.zero_left 0, norm_one] at h00
  exact h00

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Euclidean kernel bound base case**: `euclideanFourierKernel` admits the sharp uniform bound
`M = 1`. -/
theorem exists_uniformBound_euclidean :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ ξ x : E, ‖euclideanFourierKernel ξ x‖ ≤ M :=
  ⟨1, le_rfl, fun ξ x ↦ (norm_euclideanFourierKernel ξ x).le⟩

/-- **Euclidean existence base case**: at `(RootSystem.empty E, 0, 2)`, there exist a unitary
operator `U` on `L²(dunklMeasure (RootSystem.empty E) 0 2)` and a continuous symmetric kernel
`B` satisfying `IsDunklTransformKernel` with `‖B ξ x‖ ≤ 1`. -/
theorem exists_isDunklTransformKernel_euclidean :
    ∃ (U : Lp ℂ 2 (dunklMeasure (RootSystem.empty E) 0 2) ≃ₗᵢ[ℂ]
          Lp ℂ 2 (dunklMeasure (RootSystem.empty E) 0 2))
      (B : E → E → ℂ),
      IsDunklTransformKernel (RootSystem.empty E) 0 2 U B ∧
        ∀ ξ x : E, ‖B ξ x‖ ≤ 1 :=
  ⟨euclideanNormFourierL2 E, euclideanFourierKernel, isDunklTransformKernel_euclidean,
    fun ξ x ↦ (norm_euclideanFourierKernel ξ x).le⟩

/-- **Hypothesis-sharpness refutation**: on any nontrivial finite-dimensional real inner product
space `E`, if `0 ≤ k α` on `R.roots`, `0 < a`, and `dunklHomogeneousDim R k a ≤ 0`, then no pair
`(U, B)` can satisfy `IsDunklTransformKernel R k a U B`. Indeed, the annulus
`{x | 1 < ‖x‖ ∧ ‖x‖ < 2}` has finite strictly positive `dunklMeasure`, yielding a nonzero indicator
in `L¹ ∩ L²` whose image under `U` would vanish a.e. because `dunklNormConst R k a = 0`. -/
theorem not_exists_isDunklTransformKernel_of_nonpos_dim [Nontrivial E]
    (R : RootSystem E) {k : E → ℝ} (hk : ∀ α ∈ R.roots, 0 ≤ k α) {a : ℝ} (ha : 0 < a)
    (hd : dunklHomogeneousDim R k a ≤ 0) :
    ¬ ∃ (U : Lp ℂ 2 (dunklMeasure R k a) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure R k a))
        (B : E → E → ℂ), IsDunklTransformKernel R k a U B := by
  rintro ⟨U, B, hU⟩
  let A : Set E := {x : E | 1 < ‖x‖ ∧ ‖x‖ < 2}
  have hA_meas : MeasurableSet A :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  let g : ℝ → ℝ≥0∞ := (Set.Ioo (1 : ℝ) 2).indicator 1
  have hg_meas : Measurable g := measurable_one.indicator measurableSet_Ioo
  have hA_ind : ∀ x : E, A.indicator (1 : E → ℝ≥0∞) x = g ‖x‖ := fun x ↦ by
    by_cases hx : 1 < ‖x‖ ∧ ‖x‖ < 2 <;> simp [A, g, hx]
  have hA_eq : dunklMeasure R k a A =
      dunklAngularMass R k *
        ∫⁻ r in Set.Ioo (1 : ℝ) 2, ENNReal.ofReal (r ^ (dunklHomogeneousDim R k a - 1)) := by
    rw [← lintegral_indicator_one hA_meas]
    simp_rw [hA_ind]
    rw [lintegral_dunklMeasure_radial R k a hg_meas]
    congr 1
    have hprod : ∀ r : ℝ, ENNReal.ofReal (r ^ (dunklHomogeneousDim R k a - 1)) * g r =
        (Set.Ioo (1 : ℝ) 2).indicator
          (fun t ↦ ENNReal.ofReal (t ^ (dunklHomogeneousDim R k a - 1))) r := fun r ↦ by
      by_cases hr : 1 < r ∧ r < 2 <;> simp [g, hr]
    simp_rw [hprod]
    have hinter : Set.Ioo (1 : ℝ) 2 ∩ Set.Ioi (0 : ℝ) = Set.Ioo (1 : ℝ) 2 :=
      Set.inter_eq_left.mpr fun r hr ↦ lt_trans zero_lt_one hr.1
    rw [setLIntegral_indicator measurableSet_Ioo, hinter]
  have hrad_pos :
      0 < ∫⁻ r in Set.Ioo (1 : ℝ) 2, ENNReal.ofReal (r ^ (dunklHomogeneousDim R k a - 1)) := by
    let c : ℝ := 2 ^ (dunklHomogeneousDim R k a - 1)
    have hc : 0 < c := Real.rpow_pos_of_pos zero_lt_two _
    have hlow : ∀ r ∈ Set.Ioo (1 : ℝ) 2,
        ENNReal.ofReal (min 1 c) ≤ ENNReal.ofReal (r ^ (dunklHomogeneousDim R k a - 1)) := by
      intro r hr
      refine ENNReal.ofReal_le_ofReal ?_
      have hr2 : r ≤ 2 := hr.2.le
      have hpow : 2 ^ (dunklHomogeneousDim R k a - 1) ≤ r ^ (dunklHomogeneousDim R k a - 1) :=
        Real.rpow_le_rpow_of_nonpos (by linarith [hr.1]) hr2 (by linarith)
      exact (min_le_right 1 c).trans hpow
    have hmin_pos : 0 < ENNReal.ofReal (min 1 c) := ENNReal.ofReal_pos.mpr (lt_min zero_lt_one hc)
    have hvol_pos : (0 : ℝ≥0∞) < volume (Set.Ioo (1 : ℝ) 2) := by
      rw [Real.volume_Ioo]
      norm_num
    have hconst_pos :
        0 < ∫⁻ _ in Set.Ioo (1 : ℝ) 2, ENNReal.ofReal (min 1 c) := by
      rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact ENNReal.mul_pos hmin_pos.ne' hvol_pos.ne'
    exact hconst_pos.trans_le (setLIntegral_mono' measurableSet_Ioo hlow)
  have hrad_lt_top :
      ∫⁻ r in Set.Ioo (1 : ℝ) 2, ENNReal.ofReal (r ^ (dunklHomogeneousDim R k a - 1)) < ⊤ := by
    have hup : ∀ r ∈ Set.Ioo (1 : ℝ) 2,
        ENNReal.ofReal (r ^ (dunklHomogeneousDim R k a - 1)) ≤ ENNReal.ofReal 1 := by
      intro r hr
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow : r ^ (dunklHomogeneousDim R k a - 1) ≤ 1 ^ (dunklHomogeneousDim R k a - 1) :=
        Real.rpow_le_rpow_of_nonpos zero_lt_one hr.1.le (by linarith)
      simpa using hpow
    calc
      ∫⁻ r in Set.Ioo (1 : ℝ) 2, ENNReal.ofReal (r ^ (dunklHomogeneousDim R k a - 1))
          ≤ ∫⁻ _ in Set.Ioo (1 : ℝ) 2, ENNReal.ofReal 1 :=
            setLIntegral_mono' measurableSet_Ioo hup
      _ = ENNReal.ofReal 1 * volume (Set.Ioo (1 : ℝ) 2) := by
            rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      _ < ⊤ := by
            rw [Real.volume_Ioo]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hA_pos : 0 < dunklMeasure R k a A := by
    rw [hA_eq]
    exact ENNReal.mul_pos (dunklAngularMass_pos R k).ne' hrad_pos.ne'
  have hA_lt_top : dunklMeasure R k a A < ⊤ := by
    rw [hA_eq]
    exact ENNReal.mul_lt_top (dunklAngularMass_lt_top R hk) hrad_lt_top
  let f : Lp ℂ 2 (dunklMeasure R k a) :=
    indicatorConstLp 2 hA_meas hA_lt_top.ne (1 : ℂ)
  have hf_int : Integrable (f : E → ℂ) (dunklMeasure R k a) := by
    have h1 : Integrable (A.indicator fun _ : E ↦ (1 : ℂ)) (dunklMeasure R k a) :=
      integrable_indicator_iff hA_meas |>.mpr (integrableOn_const hA_lt_top.ne)
    exact h1.congr
      (indicatorConstLp_coeFn (p := 2) (hs := hA_meas) (hμs := hA_lt_top.ne) (c := (1 : ℂ))).symm
  have hf_supp : ∃ r : ℝ, ∀ᵐ x ∂(dunklMeasure R k a), r < ‖x‖ → (f : E → ℂ) x = 0 := by
    refine ⟨2, ?_⟩
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hA_meas) (hμs := hA_lt_top.ne)
      (c := (1 : ℂ))] with x hx h2x
    rw [hx]
    refine Set.indicator_of_notMem ?_ _
    intro hmem
    exact lt_asymm h2x hmem.2
  have hUf_zero : U f = 0 := by
    have hc0 : dunklNormConst R k a = 0 := dunklNormConst_eq_zero_of_nonpos_dim R k ha hd
    have hae := hU.ae_eq_integral f hf_int hf_supp
    rw [hc0, Complex.ofReal_zero] at hae
    simp only [zero_mul] at hae
    exact Lp.ext (hae.trans (Lp.coeFn_zero ℂ 2 (dunklMeasure R k a)).symm)
  have hf_norm_zero : ‖f‖ = 0 := by
    rw [← U.norm_map f, hUf_zero, norm_zero]
  have hf_norm_pos : 0 < ‖f‖ := by
    have hnorm := norm_indicatorConstLp (p := (2 : ℝ≥0∞)) (μ := dunklMeasure R k a)
      (hs := hA_meas) (hμs := hA_lt_top.ne) (c := (1 : ℂ)) (by norm_num) (by norm_num)
    rw [hnorm, norm_one, one_mul]
    have htoReal_pos : 0 < (dunklMeasure R k a).real A :=
      ENNReal.toReal_pos hA_pos.ne' hA_lt_top.ne
    exact Real.rpow_pos_of_pos htoReal_pos _
  exact hf_norm_pos.ne' hf_norm_zero

/-- Concrete rank-one boundary refutation:
`(RootSystem.empty (EuclideanSpace ℝ (Fin 1)), 0, 1)` admits no `(k, a)`-Dunkl transform
kernel pair `(U, B)`. -/
theorem not_exists_isDunklTransformKernel_empty_fin_one_one :
    ¬ ∃ (U : Lp ℂ 2 (dunklMeasure (RootSystem.empty (EuclideanSpace ℝ (Fin 1))) 0 1) ≃ₗᵢ[ℂ]
          Lp ℂ 2 (dunklMeasure (RootSystem.empty (EuclideanSpace ℝ (Fin 1))) 0 1))
        (B : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℂ),
        IsDunklTransformKernel (RootSystem.empty (EuclideanSpace ℝ (Fin 1))) 0 1 U B := by
  refine not_exists_isDunklTransformKernel_of_nonpos_dim
    (RootSystem.empty (EuclideanSpace ℝ (Fin 1))) (fun _ _ ↦ le_rfl) zero_lt_one ?_
  rw [dunklHomogeneousDim_def, RootSystem.multiplicityIndex_empty, finrank_euclideanSpace_fin,
    Nat.cast_one]
  norm_num

/-- Non-uniform admissible witness: on `EuclideanSpace ℝ (Fin 1)`, `RootSystem.rankOne` with
constant multiplicity `k ≡ 1 / 8` and `a = 1` satisfies `IsAdmissibleDunklParam` (since
`d_{k,a} = 2 * (1 / 8) + 1 + 1 - 2 = 1 / 4 > 0`). -/
theorem isAdmissibleDunklParam_rankOne_one_eighth :
    IsAdmissibleDunklParam RootSystem.rankOne (fun _ ↦ (1 / 8 : ℝ)) 1 :=
  isAdmissibleDunklParam_rankOne (by norm_num) zero_lt_one (by norm_num)

/-- The admissible witness `(RootSystem.rankOne, fun _ ↦ 1 / 8, 1)` lies strictly outside the
uniform-kernel parameter regime `HasUniformDunklKernelParams` (since `a + 4⟨k⟩ - 2 = -1 / 2 < 0`,
`2⟨k⟩ + d - 2 = -3 / 4 < 0`, `a ≠ 2`, and `k ≠ 0` on roots). -/
theorem not_hasUniformDunklKernelParams_rankOne_one_eighth :
    ¬ HasUniformDunklKernelParams RootSystem.rankOne (fun _ ↦ (1 / 8 : ℝ)) 1 := by
  intro h
  rw [hasUniformDunklKernelParams_iff] at h
  rcases h.2 with ⟨_, h1⟩ | ⟨_, h2⟩ | h3 | h4
  · rw [RootSystem.multiplicityIndex_rankOne_const] at h1
    norm_num at h1
  · rw [RootSystem.multiplicityIndex_rankOne_const, finrank_euclideanSpace_fin,
      Nat.cast_one] at h2
    norm_num at h2
  · norm_num at h3
  · have he_mem : RootSystem.rankOneUnit ∈ RootSystem.rankOne.roots := by
      change RootSystem.rankOneUnit ∈
        ({RootSystem.rankOneUnit, -RootSystem.rankOneUnit} : Finset _)
      simp
    have hfalse : ¬ (∀ α ∈ RootSystem.rankOne.roots,
        (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 / 8 : ℝ)) α = 0) := by
      intro hk
      have h0 := hk RootSystem.rankOneUnit he_mem
      norm_num at h0
    exact hfalse h4.1

end StructuralProperties

/-! ### 2. Canonical Published Megatheorem: Existence and Uniform Kernel Bounds -/

section Megatheorem

/-- **Ben Saïd–Kobayashi–Ørsted / Rösler / Gorbachev–Ivanov–Tikhonov / Constales–De Bie–Lian
existence and uniform kernel boundedness theorem for the `(k, a)`-generalized Dunkl–Fourier
transform** (S. Ben Saïd, T. Kobayashi, and B. Ørsted, *Compos. Math.* **148** (2012), no. 4,
1265–1336, Theorems 5.1 and 5.11; M. Rösler, *Duke Math. J.* **98** (1999), no. 3, 445–463,
Corollary 5.3; D. V. Gorbachev, V. I. Ivanov, and S. Yu. Tikhonov, *Int. Math. Res. Not. IMRN*
**2016**, no. 23, 7179–7200, Section 6; D. Constales, H. De Bie, and P. Lian, *J. Math. Anal.
Appl.* **460** (2018), no. 2, 900–926, Theorem 9): for every nontrivial finite-dimensional real
inner product space `E` and admissible `(k, a)`-Dunkl parameter triple `(R, k, a)`, there exist a
unitary operator `U` on `L²(μ_{k,a})` and a continuous symmetric kernel `B : E → E → ℂ` satisfying
`IsDunklOscillatorTransform R k a U B`, such that:
1. `B` is uniformly bounded on `E × E` whenever `HasUniformDunklKernelParams R k a` holds; and
2. whenever `∀ α ∈ R.roots, k α = 0` and `a = 2`, `B` coincides with `euclideanFourierKernel`. -/
megatheorem exists_dunklGeneralizedFourier
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (R : RootSystem E) (k : E → ℝ) (a : ℝ)
    (hadm : IsAdmissibleDunklParam R k a) :
    ∃ (U : Lp ℂ 2 (dunklMeasure R k a) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure R k a))
      (B : E → E → ℂ),
      IsDunklOscillatorTransform R k a U B ∧
      (HasUniformDunklKernelParams R k a → ∃ M : ℝ, ∀ ξ x : E, ‖B ξ x‖ ≤ M) ∧
      ((∀ α ∈ R.roots, k α = 0) → a = 2 → B = euclideanFourierKernel)

end Megatheorem

/-! ### 3. Canonical `@[megatheorem_corollary]` Transform Operators, Kernel, and Endpoint Bounds -/

section Corollaries

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The canonical unitary `(k, a)`-generalized Dunkl–Fourier transform
`F_{k,a} : L²(dunklMeasure R k a) ≃ₗᵢ[ℂ] L²(dunklMeasure R k a)` extracted from
`exists_dunklGeneralizedFourier`. -/
@[megatheorem_corollary]
def dunklGeneralizedFourier (R : RootSystem E) (k : E → ℝ) (a : ℝ)
    (hadm : IsAdmissibleDunklParam R k a) :
    Lp ℂ 2 (dunklMeasure R k a) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure R k a) :=
  Classical.choose (exists_dunklGeneralizedFourier R k a hadm)

/-- Definitional unfolding of `dunklGeneralizedFourier`. -/
@[megatheorem_corollary]
theorem dunklGeneralizedFourier_def (R : RootSystem E) (k : E → ℝ) (a : ℝ)
    (hadm : IsAdmissibleDunklParam R k a) :
    dunklGeneralizedFourier R k a hadm =
      Classical.choose (exists_dunklGeneralizedFourier R k a hadm) := rfl

/-- The canonical continuous symmetric `(k, a)`-generalized Dunkl–Fourier kernel
`B_{k,a} : E → E → ℂ` extracted from `exists_dunklGeneralizedFourier`. -/
@[megatheorem_corollary]
def dunklGeneralizedKernel (R : RootSystem E) (k : E → ℝ) (a : ℝ)
    (hadm : IsAdmissibleDunklParam R k a) : E → E → ℂ :=
  Classical.choose (Classical.choose_spec (exists_dunklGeneralizedFourier R k a hadm))

/-- Definitional unfolding of `dunklGeneralizedKernel`. -/
@[megatheorem_corollary]
theorem dunklGeneralizedKernel_def (R : RootSystem E) (k : E → ℝ) (a : ℝ)
    (hadm : IsAdmissibleDunklParam R k a) :
    dunklGeneralizedKernel R k a hadm =
      Classical.choose (Classical.choose_spec (exists_dunklGeneralizedFourier R k a hadm)) := rfl

/-- The canonical unitary `(k, a)`-generalized Dunkl–Fourier transform on the normalized Dunkl
measure space `L²(dunklNormMeasure R k a)`, obtained by conjugating `dunklGeneralizedFourier`
with `dunklMeasureNormEquiv`. -/
@[megatheorem_corollary]
def dunklNormGeneralizedFourier (R : RootSystem E) (k : E → ℝ) (a : ℝ)
    (hadm : IsAdmissibleDunklParam R k a) :
    Lp ℂ 2 (dunklNormMeasure R k a) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklNormMeasure R k a) :=
  (dunklMeasureNormEquiv R k a (dunklNormConst_pos hadm)).symm.trans
    ((dunklGeneralizedFourier R k a hadm).trans
      (dunklMeasureNormEquiv R k a (dunklNormConst_pos hadm)))

/-- Definitional unfolding of `dunklNormGeneralizedFourier`. -/
@[megatheorem_corollary]
theorem dunklNormGeneralizedFourier_def (R : RootSystem E) (k : E → ℝ) (a : ℝ)
    (hadm : IsAdmissibleDunklParam R k a) :
    dunklNormGeneralizedFourier R k a hadm =
      (dunklMeasureNormEquiv R k a (dunklNormConst_pos hadm)).symm.trans
        ((dunklGeneralizedFourier R k a hadm).trans
          (dunklMeasureNormEquiv R k a (dunklNormConst_pos hadm))) := rfl

/-- The canonical pair `(dunklGeneralizedFourier, dunklGeneralizedKernel)` satisfies the full
spectral Dunkl–Laguerre characterization `IsDunklOscillatorTransform R k a`. -/
@[megatheorem_corollary]
theorem isDunklOscillatorTransform_dunklGeneralizedFourier (R : RootSystem E) (k : E → ℝ)
    (a : ℝ) (hadm : IsAdmissibleDunklParam R k a) :
    IsDunklOscillatorTransform R k a
      (dunklGeneralizedFourier R k a hadm) (dunklGeneralizedKernel R k a hadm) :=
  (Classical.choose_spec (Classical.choose_spec (exists_dunklGeneralizedFourier R k a hadm))).1

/-- The canonical pair `(dunklGeneralizedFourier, dunklGeneralizedKernel)` satisfies
`IsDunklTransformKernel R k a`. -/
@[megatheorem_corollary]
theorem isDunklTransformKernel_dunklGeneralizedFourier (R : RootSystem E) (k : E → ℝ) (a : ℝ)
    (hadm : IsAdmissibleDunklParam R k a) :
    IsDunklTransformKernel R k a
      (dunklGeneralizedFourier R k a hadm) (dunklGeneralizedKernel R k a hadm) :=
  (isDunklOscillatorTransform_dunklGeneralizedFourier R k a hadm).isDunklTransformKernel

/-- Integrability of
`x ↦ dunklGeneralizedKernel R k a hadm ξ x * dunklLaguerreFunction R k a j m p x` against
`dunklMeasure R k a`. -/
@[megatheorem_corollary]
theorem integrable_dunklGeneralizedKernel_mul_laguerreFunction (R : RootSystem E) (k : E → ℝ)
    (a : ℝ) (hadm : IsAdmissibleDunklParam R k a) {j m : ℕ} {p : E → ℂ}
    (hp : IsDunklHarmonicHomogeneous R k m p) (ξ : E) :
    Integrable (fun x ↦ dunklGeneralizedKernel R k a hadm ξ x *
        dunklLaguerreFunction R k a j m p x)
      (dunklMeasure R k a) :=
  (isDunklOscillatorTransform_dunklGeneralizedFourier R k a hadm).integrable_laguerre hp ξ

/-- Spectral Dunkl–Laguerre eigenfunction identity for `dunklGeneralizedKernel`. -/
@[megatheorem_corollary]
theorem dunklGeneralizedKernel_laguerreEigenfunction (R : RootSystem E) (k : E → ℝ) (a : ℝ)
    (hadm : IsAdmissibleDunklParam R k a) {j m : ℕ} {p : E → ℂ}
    (hp : IsDunklHarmonicHomogeneous R k m p) (ξ : E) :
    (dunklNormConst R k a : ℂ) *
        ∫ x, dunklGeneralizedKernel R k a hadm ξ x * dunklLaguerreFunction R k a j m p x
          ∂(dunklMeasure R k a) =
      (-1 : ℂ) ^ j * Complex.exp (-Complex.I * Real.pi * (m : ℂ) / (a : ℂ)) *
        dunklLaguerreFunction R k a j m p ξ :=
  (isDunklOscillatorTransform_dunklGeneralizedFourier R k a hadm).laguerre_eigenfunction hp ξ

/-- Uniform kernel boundedness with explicit lower bound `1 ≤ M`: whenever
`HasUniformDunklKernelParams R k a` holds, there exists `M ≥ 1` with
`‖dunklGeneralizedKernel R k a hunif.isAdmissible ξ x‖ ≤ M` for all `ξ, x : E`. -/
@[megatheorem_corollary]
theorem exists_uniformBound_dunklGeneralizedKernel {R : RootSystem E} {k : E → ℝ} {a : ℝ}
    (hunif : HasUniformDunklKernelParams R k a) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ ξ x : E, ‖dunklGeneralizedKernel R k a hunif.isAdmissible ξ x‖ ≤ M := by
  have hspec := Classical.choose_spec
    (Classical.choose_spec (exists_dunklGeneralizedFourier R k a hunif.isAdmissible))
  obtain ⟨M, hM⟩ := hspec.2.1 hunif
  exact ⟨M, hspec.1.isDunklTransformKernel.one_le_bound hM, hM⟩

/-- Evaluation of the canonical kernel at `ξ = 0`: `dunklGeneralizedKernel R k a hadm 0 x = 1`. -/
@[simp, megatheorem_corollary]
theorem dunklGeneralizedKernel_zero_left (R : RootSystem E) (k : E → ℝ) (a : ℝ)
    (hadm : IsAdmissibleDunklParam R k a) (x : E) :
    dunklGeneralizedKernel R k a hadm 0 x = 1 :=
  (isDunklTransformKernel_dunklGeneralizedFourier R k a hadm).zero_left x

/-- Evaluation of the canonical kernel at `x = 0`: `dunklGeneralizedKernel R k a hadm ξ 0 = 1`. -/
@[simp, megatheorem_corollary]
theorem dunklGeneralizedKernel_zero_right (R : RootSystem E) (k : E → ℝ) (a : ℝ)
    (hadm : IsAdmissibleDunklParam R k a) (ξ : E) :
    dunklGeneralizedKernel R k a hadm ξ 0 = 1 :=
  (isDunklTransformKernel_dunklGeneralizedFourier R k a hadm).zero_right ξ

/-- Classical Euclidean specialization of the kernel whenever `∀ α ∈ R.roots, k α = 0` and
`a = 2`. -/
@[megatheorem_corollary]
theorem dunklGeneralizedKernel_of_roots_zero_two {R : RootSystem E} {k : E → ℝ}
    (hadm : IsAdmissibleDunklParam R k 2) (hk0 : ∀ α ∈ R.roots, k α = 0) :
    dunklGeneralizedKernel R k 2 hadm = euclideanFourierKernel :=
  (Classical.choose_spec
    (Classical.choose_spec (exists_dunklGeneralizedFourier R k 2 hadm))).2.2 hk0 rfl

/-- Classical Euclidean specialization of the kernel at `(RootSystem.empty E, 0, 2)`. -/
@[simp, megatheorem_corollary]
theorem dunklGeneralizedKernel_empty_zero_two
    (hadm : IsAdmissibleDunklParam (RootSystem.empty E) 0 2) :
    dunklGeneralizedKernel (RootSystem.empty E) 0 2 hadm = euclideanFourierKernel :=
  dunklGeneralizedKernel_of_roots_zero_two hadm fun _ hα ↦ absurd hα (Finset.notMem_empty _)

/-- Classical Euclidean specialization of the unitary operator at `(RootSystem.empty E, 0, 2)`
(by unitary uniqueness under standard Lean axioms). -/
@[megatheorem_corollary]
theorem dunklGeneralizedFourier_empty_zero_two
    (hadm : IsAdmissibleDunklParam (RootSystem.empty E) 0 2) :
    dunklGeneralizedFourier (RootSystem.empty E) 0 2 hadm = euclideanNormFourierL2 E := by
  have h1 := isDunklTransformKernel_dunklGeneralizedFourier (RootSystem.empty E) 0 2 hadm
  rw [dunklGeneralizedKernel_empty_zero_two hadm] at h1
  exact h1.unique_unitary (isDunklTransformKernel_euclidean (E := E))

/-- Pointwise a.e. integral representation of `dunklGeneralizedFourier` on bounded-support
functions in `L¹(dunklMeasure R k a) ∩ L²(dunklMeasure R k a)`. -/
@[megatheorem_corollary]
theorem dunklGeneralizedFourier_ae_eq_integral
    {R : RootSystem E} {k : E → ℝ} {a : ℝ} (hadm : IsAdmissibleDunklParam R k a)
    (f : Lp ℂ 2 (dunklMeasure R k a))
    (hf : Integrable (f : E → ℂ) (dunklMeasure R k a))
    (hsupp : ∃ r : ℝ, ∀ᵐ x ∂(dunklMeasure R k a), r < ‖x‖ → f x = 0) :
    (dunklGeneralizedFourier R k a hadm f : E → ℂ) =ᵐ[dunklMeasure R k a]
      fun ξ ↦ (dunklNormConst R k a : ℂ) *
        ∫ x, dunklGeneralizedKernel R k a hadm ξ x * f x ∂(dunklMeasure R k a) :=
  (isDunklTransformKernel_dunklGeneralizedFourier R k a hadm).ae_eq_integral f hf hsupp

/-- Pointwise a.e. integral representation of `dunklGeneralizedFourier` on
`L¹(dunklMeasure R k a) ∩ L²(dunklMeasure R k a)` whenever `x ↦ B_{k,a}(ξ, x) * f x` is
integrable for `dunklMeasure R k a`-a.e. `ξ` (by dominated convergence). -/
@[megatheorem_corollary]
theorem dunklGeneralizedFourier_ae_eq_integral_of_integrable
    {R : RootSystem E} {k : E → ℝ} {a : ℝ} (hadm : IsAdmissibleDunklParam R k a)
    (f : Lp ℂ 2 (dunklMeasure R k a))
    (hf : Integrable (f : E → ℂ) (dunklMeasure R k a))
    (hBf : ∀ᵐ ξ ∂(dunklMeasure R k a),
      Integrable (fun x ↦ dunklGeneralizedKernel R k a hadm ξ x * f x) (dunklMeasure R k a)) :
    (dunklGeneralizedFourier R k a hadm f : E → ℂ) =ᵐ[dunklMeasure R k a]
      fun ξ ↦ (dunklNormConst R k a : ℂ) *
        ∫ x, dunklGeneralizedKernel R k a hadm ξ x * f x ∂(dunklMeasure R k a) :=
  (isDunklTransformKernel_dunklGeneralizedFourier R k a
    hadm).ae_eq_integral_of_integrable f hf hBf

/-- Uniform-kernel integral representation of `dunklGeneralizedFourier` on all of
`L¹(dunklMeasure R k a) ∩ L²(dunklMeasure R k a)`. -/
@[megatheorem_corollary]
theorem dunklGeneralizedFourier_ae_eq_integral_of_uniformBound
    {R : RootSystem E} {k : E → ℝ} {a M : ℝ} (hadm : IsAdmissibleDunklParam R k a)
    (hB : ∀ ξ x : E, ‖dunklGeneralizedKernel R k a hadm ξ x‖ ≤ M)
    (f : Lp ℂ 2 (dunklMeasure R k a))
    (hf : Integrable (f : E → ℂ) (dunklMeasure R k a)) :
    (dunklGeneralizedFourier R k a hadm f : E → ℂ) =ᵐ[dunklMeasure R k a]
      fun ξ ↦ (dunklNormConst R k a : ℂ) *
        ∫ x, dunklGeneralizedKernel R k a hadm ξ x * f x ∂(dunklMeasure R k a) :=
  (isDunklTransformKernel_dunklGeneralizedFourier R k a
    hadm).ae_eq_integral_of_uniformBound hB f hf

/-- **`L¹ → L^∞` endpoint bound for `dunklGeneralizedFourier` on `dunklMeasure R k a`**: given a
uniform kernel bound `‖B_{k,a}(ξ, x)‖ ≤ M`, every `f ∈ L¹(μ_{k,a}) ∩ L²(μ_{k,a})` satisfies
`eLpNorm (F_{k,a} f) ∞ μ_{k,a} ≤ ENNReal.ofReal (|c_{k,a}| * M) * eLpNorm f 1 μ_{k,a}`. -/
@[megatheorem_corollary]
theorem dunklGeneralizedFourier_eLpNorm_top_le {R : RootSystem E} {k : E → ℝ} {a M : ℝ}
    (hadm : IsAdmissibleDunklParam R k a)
    (hB : ∀ ξ x : E, ‖dunklGeneralizedKernel R k a hadm ξ x‖ ≤ M)
    (f : Lp ℂ 2 (dunklMeasure R k a)) (hf : Integrable (f : E → ℂ) (dunklMeasure R k a)) :
    eLpNorm (dunklGeneralizedFourier R k a hadm f : E → ℂ) ∞ (dunklMeasure R k a) ≤
      ENNReal.ofReal (|dunklNormConst R k a| * M) *
        eLpNorm (f : E → ℂ) 1 (dunklMeasure R k a) :=
  (isDunklTransformKernel_dunklGeneralizedFourier R k a hadm).eLpNorm_top_le hB f hf

/-- Pointwise a.e. integral representation of `dunklNormGeneralizedFourier` on bounded-support
functions in `L¹(dunklNormMeasure R k a) ∩ L²(dunklNormMeasure R k a)` with no `c_{k,a}`
prefactor. -/
@[megatheorem_corollary]
theorem coeFn_dunklNormGeneralizedFourier {R : RootSystem E} {k : E → ℝ} {a : ℝ}
    (hadm : IsAdmissibleDunklParam R k a)
    (f : Lp ℂ 2 (dunklNormMeasure R k a)) (hf : Integrable (f : E → ℂ) (dunklNormMeasure R k a))
    (hsupp : ∃ r : ℝ, ∀ᵐ x ∂(dunklNormMeasure R k a), r < ‖x‖ → f x = 0) :
    (dunklNormGeneralizedFourier R k a hadm f : E → ℂ) =ᵐ[dunklNormMeasure R k a]
      fun ξ ↦ ∫ x, dunklGeneralizedKernel R k a hadm ξ x * f x ∂(dunklNormMeasure R k a) :=
  (isDunklTransformKernel_dunklGeneralizedFourier R k a hadm).coeFn_conj_dunklMeasureNormEquiv
    (dunklNormConst_pos hadm) f hf hsupp

/-- Pointwise a.e. integral representation of `dunklNormGeneralizedFourier` on
`L¹(dunklNormMeasure R k a) ∩ L²(dunklNormMeasure R k a)` whenever `x ↦ B_{k,a}(ξ, x) * f x` is
integrable for `dunklNormMeasure R k a`-a.e. `ξ` (by dominated convergence). -/
@[megatheorem_corollary]
theorem coeFn_dunklNormGeneralizedFourier_of_integrable
    {R : RootSystem E} {k : E → ℝ} {a : ℝ} (hadm : IsAdmissibleDunklParam R k a)
    (f : Lp ℂ 2 (dunklNormMeasure R k a))
    (hf : Integrable (f : E → ℂ) (dunklNormMeasure R k a))
    (hBf : ∀ᵐ ξ ∂(dunklNormMeasure R k a),
      Integrable (fun x ↦ dunklGeneralizedKernel R k a hadm ξ x * f x)
        (dunklNormMeasure R k a)) :
    (dunklNormGeneralizedFourier R k a hadm f : E → ℂ) =ᵐ[dunklNormMeasure R k a]
      fun ξ ↦ ∫ x, dunklGeneralizedKernel R k a hadm ξ x * f x ∂(dunklNormMeasure R k a) :=
  (isDunklTransformKernel_dunklGeneralizedFourier R k a
    hadm).coeFn_conj_dunklMeasureNormEquiv_of_integrable (dunklNormConst_pos hadm) f hf hBf

/-- Uniform-kernel integral representation of `dunklNormGeneralizedFourier` on all of
`L¹(dunklNormMeasure R k a) ∩ L²(dunklNormMeasure R k a)`. -/
@[megatheorem_corollary]
theorem coeFn_dunklNormGeneralizedFourier_of_uniformBound
    {R : RootSystem E} {k : E → ℝ} {a M : ℝ} (hadm : IsAdmissibleDunklParam R k a)
    (hB : ∀ ξ x : E, ‖dunklGeneralizedKernel R k a hadm ξ x‖ ≤ M)
    (f : Lp ℂ 2 (dunklNormMeasure R k a))
    (hf : Integrable (f : E → ℂ) (dunklNormMeasure R k a)) :
    (dunklNormGeneralizedFourier R k a hadm f : E → ℂ) =ᵐ[dunklNormMeasure R k a]
      fun ξ ↦ ∫ x, dunklGeneralizedKernel R k a hadm ξ x * f x ∂(dunklNormMeasure R k a) :=
  (isDunklTransformKernel_dunklGeneralizedFourier R k a
    hadm).coeFn_conj_dunklMeasureNormEquiv_of_uniformBound (dunklNormConst_pos hadm) hB f hf

/-- **`L¹ → L^∞` endpoint bound for `dunklNormGeneralizedFourier` on `dunklNormMeasure R k a`**:
with no `c_{k,a}` prefactor, every `f ∈ L¹ ∩ L²` on `dunklNormMeasure R k a` satisfies
`eLpNorm (dunklNormGeneralizedFourier R k a hadm f) ∞ ≤ ENNReal.ofReal M * eLpNorm f 1`. -/
@[megatheorem_corollary]
theorem dunklNormGeneralizedFourier_eLpNorm_top_le {R : RootSystem E} {k : E → ℝ} {a M : ℝ}
    (hadm : IsAdmissibleDunklParam R k a)
    (hB : ∀ ξ x : E, ‖dunklGeneralizedKernel R k a hadm ξ x‖ ≤ M)
    (f : Lp ℂ 2 (dunklNormMeasure R k a)) (hf : Integrable (f : E → ℂ) (dunklNormMeasure R k a)) :
    eLpNorm (dunklNormGeneralizedFourier R k a hadm f : E → ℂ) ∞ (dunklNormMeasure R k a) ≤
      ENNReal.ofReal M * eLpNorm (f : E → ℂ) 1 (dunklNormMeasure R k a) :=
  dunklNormMeasure_eLpNorm_top_le
    (isDunklTransformKernel_dunklGeneralizedFourier R k a hadm) (dunklNormConst_pos hadm) hB f hf

end Corollaries

section ConjectureCorollaries

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Conditional sharp kernel contraction `‖B_{k,a}(ξ, x)‖ ≤ 1` under
`GorbachevIvanovTikhonovConjecture`. -/
@[megatheorem_corollary]
theorem norm_dunklGeneralizedKernel_le_one_of_gorbachevIvanovTikhonovConjecture
    {R : RootSystem E} {k : E → ℝ} {a : ℝ}
    (hGIT : GorbachevIvanovTikhonovConjecture.{u}) (hadm : IsAdmissibleDunklParam R k a)
    (ha : ∃ n : ℕ, 0 < n ∧ a = 2 / (n : ℝ))
    (hd : 3 ≤ a + 2 * R.multiplicityIndex k + (Module.finrank ℝ E : ℝ)) (ξ x : E) :
    ‖dunklGeneralizedKernel R k a hadm ξ x‖ ≤ 1 :=
  (isDunklOscillatorTransform_dunklGeneralizedFourier R k a
    hadm).norm_le_one_of_gorbachevIvanovTikhonovConjecture hGIT hadm ha hd ξ x

/-- Conditional `L¹ → L^∞` contraction (`M = 1`) for `dunklNormGeneralizedFourier` under
`GorbachevIvanovTikhonovConjecture`. -/
@[megatheorem_corollary]
theorem dunklNormGeneralizedFourier_eLpNorm_top_le_of_gorbachevIvanovTikhonovConjecture
    {R : RootSystem E} {k : E → ℝ} {a : ℝ}
    (hGIT : GorbachevIvanovTikhonovConjecture.{u}) (hadm : IsAdmissibleDunklParam R k a)
    (ha : ∃ n : ℕ, 0 < n ∧ a = 2 / (n : ℝ))
    (hd : 3 ≤ a + 2 * R.multiplicityIndex k + (Module.finrank ℝ E : ℝ))
    (f : Lp ℂ 2 (dunklNormMeasure R k a)) (hf : Integrable (f : E → ℂ) (dunklNormMeasure R k a)) :
    eLpNorm (dunklNormGeneralizedFourier R k a hadm f : E → ℂ) ∞ (dunklNormMeasure R k a) ≤
      eLpNorm (f : E → ℂ) 1 (dunklNormMeasure R k a) :=
  dunklNormMeasure_eLpNorm_top_le_of_gorbachevIvanovTikhonovConjecture hGIT hadm ha hd
    (isDunklOscillatorTransform_dunklGeneralizedFourier R k a hadm) f hf

end ConjectureCorollaries

end MeasureTheory
