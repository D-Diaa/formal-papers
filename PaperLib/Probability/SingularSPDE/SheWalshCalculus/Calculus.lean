/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Whole-Line Walsh Stochastic Integral Calculus and Gaussian Moments

Universal algebraic, Hilbert-isometry, time-slicing, uniqueness, and adaptedness calculus for any
whole-line Walsh stochastic integral `IsLineWalshIntegralFor μ ℱ T W J` in
`ProbabilityTheory.SheCore`, together with exact Gaussian laws and centered raw moments for
space-time white noise and deterministic Walsh integrals.

## Main declarations

* Predictable integrand closure: `isLinePredictableWalshIntegrand_det`,
  `isLinePredictableWalshIntegrand_add`, `isLinePredictableWalshIntegrand_sub`,
  `isLinePredictableWalshIntegrand_smul`, `isLinePredictableWalshIntegrand_neg`,
  `isLinePredictableWalshIntegrand_finsetSum`, `isLinePredictableWalshIntegrand_congr_ae`,
  `isLinePredictableWalshIntegrand_ite_fst_le`, `isLinePredictableWalshIntegrand_ite_fst_gt`,
  `isLinePredictableWalshIntegrand_ite_fst_Ioc`,
  `isLinePredictableWalshIntegrand_ae_zero_of_not_mem_Ioc`,
  `isLinePredictableWalshIntegrand_rect_memLp_two`,
  `not_isLinePredictableWalshIntegrand_const_one`,
  `exists_not_isLinePredictableWalshIntegrand_nontrivial`.
* Operator calculus, isometry, uniqueness, and adaptedness:
  `IsLineWalshIntegralFor.map_neg`, `IsLineWalshIntegralFor.map_sub`,
  `IsLineWalshIntegralFor.map_finsetSum`, `IsLineWalshIntegralFor.congr_ae`,
  `IsLineWalshIntegralFor.indep_future_comap`, `IsLineWalshIntegralFor.toLinearIsometry`,
  `IsLineWalshIntegralFor.toLinearIsometry_apply_ae`, `IsLineWalshIntegralFor.isometry_iterated`,
  `IsLineWalshIntegralFor.inner_isometry_iterated`,
  `IsLineWalshIntegralFor.ae_eq_of_isLineWalshIntegralFor`,
  `IsLineWalshIntegralFor.aestronglyMeasurable_of_support_le`,
  `IsLineWalshIntegralFor.adapted_of_support`.
* Gaussian laws and centered moments:
  `IsLineSpaceTimeWhiteNoise.hasLaw_gaussianReal`, `IsLineWalshIntegralFor.hasLaw_det_gaussianReal`,
  `integral_pow_two_mul_of_hasLaw_gaussianReal_zero`,
  `integral_pow_two_mul_add_one_of_hasLaw_gaussianReal_zero`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.SheCore

section PrivateHelpers

private lemma toLp_eq_of_ae {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) (hfg : f =ᵐ[ν] g) :
    hf.toLp f = hg.toLp g := Lp.ext (hf.coeFn_toLp.trans (hfg.trans hg.coeFn_toLp.symm))

private lemma toLp_zero_eq {α : Type*} [MeasurableSpace α] {ν : Measure α} :
    (MemLp.zero : MemLp (0 : α → ℝ) 2 ν).toLp 0 = 0 :=
  Lp.ext ((MemLp.zero : MemLp (0 : α → ℝ) 2 ν).coeFn_toLp.trans (Lp.coeFn_zero ℝ 2 ν).symm)

private lemma norm_sq_toLp {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 ν) : ‖hf.toLp f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun _ hx ↦ by simp [hx, sq])

private lemma norm_sq_Lp {α : Type*} [MeasurableSpace α] {ν : Measure α} (u : Lp ℝ 2 ν) :
    ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂ν := by
  simpa only [Lp.toLp_coeFn] using norm_sq_toLp (Lp.memLp u)

private noncomputable def clampNat (n : ℕ) (x : ℝ) : ℝ := max (-(n : ℝ)) (min (n : ℝ) x)

private lemma abs_clampNat_le (n : ℕ) (x : ℝ) : |clampNat n x| ≤ |x| := by
  dsimp only [clampNat]; rcases le_total x (n : ℝ) with h1 | h1
  · rw [min_eq_right h1]; rcases le_total (-(n : ℝ)) x with h2 | h2
    · rw [max_eq_right h2]
    · rw [max_eq_left h2, abs_neg, abs_of_nonneg (Nat.cast_nonneg n),
        abs_of_nonpos (h2.trans (by linarith))]; linarith
  · rw [min_eq_left h1, max_eq_right (by linarith : -(n : ℝ) ≤ (n : ℝ)),
      abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (by linarith)]; exact h1

private lemma abs_clampNat_le_nat (n : ℕ) (x : ℝ) : |clampNat n x| ≤ (n : ℝ) :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampNat_eventually_eq (x : ℝ) : ∃ N : ℕ, ∀ n ≥ N, clampNat n x = x := by
  obtain ⟨N, hN⟩ := exists_nat_gt |x|; refine ⟨N, fun n hn ↦ ?_⟩
  have hle : |x| ≤ (n : ℝ) := hN.le.trans (by exact_mod_cast hn)
  rw [abs_le] at hle; simp [clampNat, min_eq_right hle.2, max_eq_right hle.1]

private lemma clampNat_memLp_top {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {a : ℝ} (n : ℕ) {Y : Ω → ℝ} (hYm : Measurable[ℱ a] Y) :
    MemLp (fun ω ↦ clampNat n (Y ω)) ⊤ μ :=
  memLp_top_of_bound
    ((measurable_const.max (measurable_const.min hYm)).mono (ℱ.le a) le_rfl).aestronglyMeasurable
    (n : ℝ) (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_clampNat_le_nat n (Y ω))

private lemma tendsto_toLp_of_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {Hn : ℕ → α → ℝ} {H : α → ℝ} (hHn : ∀ n, MemLp (Hn n) 2 ν) (hH : MemLp H 2 ν)
    (htend : Tendsto (fun n ↦ ∫ a, (Hn n a - H a) ^ 2 ∂ν) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (hHn n).toLp (Hn n)) atTop (𝓝 (hH.toLp H)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : ∀ n, ‖(hHn n).toLp (Hn n) - hH.toLp H‖ ^ 2 =
      ∫ a, (Hn n a - H a) ^ 2 ∂ν := fun n ↦ by
    have hsub : MemLp (fun a ↦ Hn n a - H a) 2 ν := (hHn n).sub hH
    have heq : (hHn n).toLp (Hn n) - hH.toLp H = hsub.toLp (fun a ↦ Hn n a - H a) := Lp.ext <| by
      filter_upwards [Lp.coeFn_sub ((hHn n).toLp _) (hH.toLp _), (hHn n).coeFn_toLp,
        hH.coeFn_toLp, hsub.coeFn_toLp] with a hs h1 h2 h3
      rw [hs, Pi.sub_apply, h1, h2, ← h3]
    rw [heq, norm_sq_toLp hsub]
  simpa only [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp htend).congr fun n ↦ by
    dsimp only [Function.comp_apply]; rw [← hnorm n, Real.sqrt_sq (norm_nonneg _)]

private lemma memLp_two_prod_mul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → ℝ} {g : β → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    MemLp (fun p : α × β ↦ f p.1 * g p.2) 2 (μ.prod ν) :=
  (memLp_two_iff_integrable_sq
    ((hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd))).mpr
    ((hf.integrable_sq.mul_prod hg.integrable_sq).congr (.of_forall fun _ ↦ (mul_pow _ _ 2).symm))

private noncomputable def indicatorCLM {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (S : Set α) (hS : MeasurableSet S) : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ((Lp.memLp u).indicator hS.nullMeasurableSet).toLp (S.indicator u)
      map_add' := fun u v ↦ Lp.ext <| by
        filter_upwards [((Lp.memLp (u + v)).indicator hS.nullMeasurableSet).coeFn_toLp,
          ((Lp.memLp u).indicator hS.nullMeasurableSet).coeFn_toLp,
          ((Lp.memLp v).indicator hS.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_add (((Lp.memLp u).indicator hS.nullMeasurableSet).toLp _)
            (((Lp.memLp v).indicator hS.nullMeasurableSet).toLp _), Lp.coeFn_add u v]
          with q h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3]
        by_cases hq : q ∈ S
        · simp only [Set.indicator_of_mem hq]; exact h5
        · simp [hq]
      map_smul' := fun c u ↦ Lp.ext <| by
        filter_upwards [((Lp.memLp (c • u)).indicator hS.nullMeasurableSet).coeFn_toLp,
          ((Lp.memLp u).indicator hS.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_smul c (((Lp.memLp u).indicator hS.nullMeasurableSet).toLp _),
          Lp.coeFn_smul c u] with q h1 h2 h3 h4
        simp only [RingHom.id_apply]; rw [h1, h3, Pi.smul_apply, h2]
        by_cases hq : q ∈ S
        · simp only [Set.indicator_of_mem hq]; exact h4
        · simp [hq] } 1
    fun u ↦ by
    rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.memLp u).eLpNorm_ne_top ?_
    rw [eLpNorm_congr_ae ((Lp.memLp u).indicator hS.nullMeasurableSet).coeFn_toLp]
    exact eLpNorm_mono_ae ((Lp.aestronglyMeasurable u).indicator hS)
      (.of_forall fun q ↦ by by_cases hq : q ∈ S <;> simp [hq])

private lemma indicatorCLM_coeFn {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (S : Set α) (hS : MeasurableSet S) (u : Lp ℝ 2 ν) :
    (indicatorCLM S hS u : α → ℝ) =ᵐ[ν] S.indicator u :=
  ((Lp.memLp u).indicator hS.nullMeasurableSet).coeFn_toLp

private lemma indicatorCLM_toLp_ae {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (S : Set α) (hS : MeasurableSet S) {f g : α → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν)
    (hae : S.indicator f =ᵐ[ν] g) : indicatorCLM S hS (hf.toLp f) = hg.toLp g := Lp.ext <| by
  filter_upwards [indicatorCLM_coeFn S hS (hf.toLp f), hf.coeFn_toLp, hg.coeFn_toLp, hae]
    with q h1 h2 h3 h4
  rw [h1, h3, ← h4]; by_cases hq : q ∈ S <;> simp [hq, h2]

private lemma clm_mem_on_closure {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Submodule ℝ E) (G : Set E) (hS : S = (Submodule.span ℝ G).topologicalClosure)
    (Φ : S →L[ℝ] F) (M : Submodule ℝ F) (hM : IsClosed (M : Set F))
    (hG : ∀ x (hx : x ∈ G),
      Φ ⟨x, hS ▸ Submodule.le_topologicalClosure _ (Submodule.subset_span hx)⟩ ∈ M) :
    ∀ u : S, Φ u ∈ M := by
  let W : Submodule ℝ E :=
    { carrier := {x | ∃ hx : x ∈ S, Φ ⟨x, hx⟩ ∈ M}
      zero_mem' := ⟨S.zero_mem, by change Φ 0 ∈ M; rw [Φ.map_zero]; exact M.zero_mem⟩
      add_mem' := fun ⟨hx, hPx⟩ ⟨hy, hPy⟩ ↦ ⟨S.add_mem hx hy, by
        change Φ (⟨_, hx⟩ + ⟨_, hy⟩) ∈ M; rw [Φ.map_add]; exact M.add_mem hPx hPy⟩
      smul_mem' := fun c {x} ⟨hx, hPx⟩ ↦ ⟨S.smul_mem c hx, by
        change Φ (c • ⟨_, hx⟩) ∈ M; rw [Φ.map_smul]; exact M.smul_mem c hPx⟩ }
  have hW_cl : IsClosed (W : Set E) := by
    have heq : (W : Set E) = Subtype.val '' (Φ ⁻¹' (M : Set F)) := by
      ext v; exact ⟨fun ⟨hv, hPv⟩ ↦ ⟨⟨v, hv⟩, hPv, rfl⟩,
        fun ⟨⟨w, hw⟩, hPw, hwe⟩ ↦ by subst hwe; exact ⟨hw, hPw⟩⟩
    rw [heq]
    have hS_cl : IsClosed (S : Set E) := hS ▸ Submodule.isClosed_topologicalClosure _
    exact hS_cl.isClosedEmbedding_subtypeVal.isClosedMap _ (hM.preimage Φ.continuous)
  have hle : (Submodule.span ℝ G).topologicalClosure ≤ W :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 fun x hx ↦
      show ∃ hx' : x ∈ S, Φ ⟨x, hx'⟩ ∈ M from
        ⟨hS ▸ Submodule.le_topologicalClosure _ (Submodule.subset_span hx), hG x hx⟩) hW_cl
  exact fun u ↦ (hle (hS ▸ u.2)).2

private lemma clm_eq_on_closure {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Submodule ℝ E) (G : Set E) (hS : S = (Submodule.span ℝ G).topologicalClosure)
    (f g : S →L[ℝ] F)
    (hG : ∀ x (hx : x ∈ G),
      f ⟨x, hS ▸ Submodule.le_topologicalClosure _ (Submodule.subset_span hx)⟩ =
      g ⟨x, hS ▸ Submodule.le_topologicalClosure _ (Submodule.subset_span hx)⟩) :
    ∀ u : S, f u = g u := fun u ↦ sub_eq_zero.mp <|
  clm_mem_on_closure S G hS (f - g) ⊥ isClosed_singleton (fun x hx ↦ by simp [hG x hx]) u

private noncomputable def lineRectKernel (a b : ℝ) (φ : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  if a < z.1 ∧ z.1 ≤ b then φ z.2 else 0

private lemma memLp_lineRectKernel (a b : ℝ) {φ : ℝ → ℝ}
    (hφ : MemLp φ 2 (volume : Measure ℝ)) :
    MemLp (lineRectKernel a b φ) 2 posHalfLineSpaceTimeMeasure := by
  have hind : MemLp ((Ioc a b).indicator fun _ : ℝ ↦ (1 : ℝ)) 2
      ((volume : Measure ℝ).restrict (Ioi 0)) :=
    memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet 1
      (Or.inr (Measure.restrict_apply_le _ _ |>.trans_lt
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)).ne)
  exact ((by rw [posHalfLineSpaceTimeMeasure_def]; exact memLp_two_prod_mul hind hφ :
    MemLp (fun z : ℝ × ℝ ↦ (Ioc a b).indicator (fun _ : ℝ ↦ (1 : ℝ)) z.1 * φ z.2) 2
      posHalfLineSpaceTimeMeasure).ae_eq (.of_forall fun z ↦ by
    by_cases hz : a < z.1 ∧ z.1 ≤ b <;> simp [lineRectKernel, hz, Set.mem_Ioc]))

private lemma memLp_lineRectProd (a b : ℝ) {φ : ℝ → ℝ}
    (hφ : MemLp φ 2 (volume : Measure ℝ)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    MemLp (fun p : (ℝ × ℝ) × Ω ↦ if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0)
      2 (posHalfLineSpaceTimeMeasure.prod P) :=
  (memLp_two_prod_mul (memLp_lineRectKernel a b hφ) hY).ae_eq (.of_forall fun p ↦ by
    by_cases hp : a < p.1.1 ∧ p.1.1 ≤ b <;> simp [lineRectKernel, hp])

private lemma clamp_diff_sq_tendsto {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {ν : Measure (α × Ω)} {K : α → ℝ} {Y : Ω → ℝ}
    (hH : MemLp (fun p : α × Ω ↦ K p.1 * Y p.2) 2 ν)
    (hHn : ∀ n : ℕ, MemLp (fun p : α × Ω ↦ K p.1 * clampNat n (Y p.2)) 2 ν) :
    Tendsto (fun n : ℕ ↦ ∫ p : α × Ω,
      (K p.1 * clampNat n (Y p.2) - K p.1 * Y p.2) ^ 2 ∂ν) atTop (𝓝 0) := by
  simpa using tendsto_integral_of_dominated_convergence
    (F := fun (n : ℕ) (p : α × Ω) ↦ (K p.1 * clampNat n (Y p.2) - K p.1 * Y p.2) ^ 2)
    (f := fun _ : α × Ω ↦ (0 : ℝ)) (fun p : α × Ω ↦ 4 * (K p.1 * Y p.2) ^ 2)
    (fun n ↦ ((hHn n).sub hH).integrable_sq.aestronglyMeasurable) (hH.integrable_sq.const_mul 4)
    (fun n ↦ .of_forall fun p : α × Ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hle : |K p.1 * clampNat n (Y p.2)| ≤ |K p.1 * Y p.2| := by
        rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (abs_clampNat_le n _) (abs_nonneg _)
      have hab : |K p.1 * clampNat n (Y p.2) - K p.1 * Y p.2| ≤ 2 * |K p.1 * Y p.2| :=
        (abs_sub _ _).trans (by linarith)
      nlinarith [sq_abs (K p.1 * clampNat n (Y p.2) - K p.1 * Y p.2), sq_abs (K p.1 * Y p.2),
        abs_nonneg (K p.1 * clampNat n (Y p.2) - K p.1 * Y p.2), abs_nonneg (K p.1 * Y p.2)])
    (.of_forall fun p : α × Ω ↦ by
      obtain ⟨N, hN⟩ := clampNat_eventually_eq (Y p.2)
      exact tendsto_const_nhds.congr'
        (eventually_atTop.mpr ⟨N, fun n hn ↦ by simp [hN n hn]⟩))

end PrivateHelpers

/-! ### Predictable Integrand Closure -/

section PredictableClosure

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Every deterministic kernel in $L^2((0, \infty) \times \mathbb{R})$ supported in
$(0, T] \times \mathbb{R}$ is a predictable Walsh integrand. -/
theorem isLinePredictableWalshIntegrand_det {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {ψ : ℝ × ℝ → ℝ}
    (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
    (hsupp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → ψ z = 0) :
    IsLinePredictableWalshIntegrand μ ℱ T (fun z _ ↦ ψ z) :=
  ⟨hψ.comp_fst μ, Submodule.le_topologicalClosure _
    (Submodule.subset_span (Or.inl ⟨ψ, hψ, hψ.comp_fst μ, hsupp, rfl⟩))⟩

/-- Sum of two predictable whole-line Walsh integrands is predictable. -/
theorem isLinePredictableWalshIntegrand_add {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {H₁ H₂ : ℝ × ℝ → Ω → ℝ}
    (hH₁ : IsLinePredictableWalshIntegrand μ ℱ T H₁)
    (hH₂ : IsLinePredictableWalshIntegrand μ ℱ T H₂) :
    IsLinePredictableWalshIntegrand μ ℱ T (H₁ + H₂) := by
  have hmem : MemLp (Function.uncurry (H₁ + H₂)) 2 (posHalfLineSpaceTimeMeasure.prod μ) :=
    hH₁.1.add hH₂.1
  refine ⟨hmem, ?_⟩
  rw [toLp_eq_of_ae hmem (hH₁.1.add hH₂.1) (.of_forall fun _ ↦ rfl),
    MemLp.toLp_add hH₁.1 hH₂.1]
  exact (lineWalshPredictableSubspace μ ℱ T).add_mem hH₁.2 hH₂.2

/-- Difference of two predictable whole-line Walsh integrands is predictable. -/
theorem isLinePredictableWalshIntegrand_sub {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {H₁ H₂ : ℝ × ℝ → Ω → ℝ}
    (hH₁ : IsLinePredictableWalshIntegrand μ ℱ T H₁)
    (hH₂ : IsLinePredictableWalshIntegrand μ ℱ T H₂) :
    IsLinePredictableWalshIntegrand μ ℱ T (H₁ - H₂) := by
  have hmem : MemLp (Function.uncurry (H₁ - H₂)) 2 (posHalfLineSpaceTimeMeasure.prod μ) :=
    hH₁.1.sub hH₂.1
  refine ⟨hmem, ?_⟩
  rw [toLp_eq_of_ae hmem (hH₁.1.sub hH₂.1) (.of_forall fun _ ↦ rfl),
    MemLp.toLp_sub hH₁.1 hH₂.1]
  exact (lineWalshPredictableSubspace μ ℱ T).sub_mem hH₁.2 hH₂.2

/-- Scalar multiple of a predictable whole-line Walsh integrand is predictable. -/
theorem isLinePredictableWalshIntegrand_smul {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} (c : ℝ) {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand μ ℱ T H) :
    IsLinePredictableWalshIntegrand μ ℱ T (c • H) := by
  have hmem : MemLp (Function.uncurry (c • H)) 2 (posHalfLineSpaceTimeMeasure.prod μ) :=
    hH.1.const_smul c
  refine ⟨hmem, ?_⟩
  rw [toLp_eq_of_ae hmem (hH.1.const_smul c) (.of_forall fun _ ↦ rfl),
    MemLp.toLp_const_smul c hH.1]
  exact (lineWalshPredictableSubspace μ ℱ T).smul_mem c hH.2

/-- Negation of a predictable whole-line Walsh integrand is predictable. -/
theorem isLinePredictableWalshIntegrand_neg {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand μ ℱ T H) :
    IsLinePredictableWalshIntegrand μ ℱ T (-H) := by
  simpa [neg_one_smul] using isLinePredictableWalshIntegrand_smul (-1 : ℝ) hH

/-- Finite sum of predictable whole-line Walsh integrands is predictable. -/
theorem isLinePredictableWalshIntegrand_finsetSum {ι : Type*} {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ} (s : Finset ι) (H : ι → ℝ × ℝ → Ω → ℝ)
    (hH : ∀ i ∈ s, IsLinePredictableWalshIntegrand μ ℱ T (H i)) :
    IsLinePredictableWalshIntegrand μ ℱ T (∑ i ∈ s, H i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLinePredictableWalshIntegrand_zero μ ℱ T
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isLinePredictableWalshIntegrand_add (hH a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi))

/-- Almost-everywhere congruence on the product space-time-probability space preserves
`IsLinePredictableWalshIntegrand`. -/
theorem isLinePredictableWalshIntegrand_congr_ae {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {H₁ H₂ : ℝ × ℝ → Ω → ℝ}
    (hH₁ : IsLinePredictableWalshIntegrand μ ℱ T H₁)
    (hae : Function.uncurry H₁ =ᵐ[posHalfLineSpaceTimeMeasure.prod μ] Function.uncurry H₂) :
    IsLinePredictableWalshIntegrand μ ℱ T H₂ :=
  ⟨hH₁.1.ae_eq hae, by rw [toLp_eq_of_ae _ hH₁.1 hae.symm]; exact hH₁.2⟩

private lemma isLinePredictableWalshIntegrand_curry {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} (u : lineWalshPredictableSubspace μ ℱ T) :
    IsLinePredictableWalshIntegrand μ ℱ T (Function.curry (u.1 : _ → ℝ)) := by
  have hmem : MemLp (Function.uncurry (Function.curry (u.1 : _ → ℝ))) 2
      (posHalfLineSpaceTimeMeasure.prod μ) := Lp.memLp u.1
  exact ⟨hmem, by rw [show hmem.toLp _ = u.1 from Lp.ext hmem.coeFn_toLp]; exact u.2⟩

private lemma clm_mem_sub {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : lineWalshPredictableSubspace μ ℱ T →L[ℝ] F) (M : Submodule ℝ F) (hM : IsClosed (M : Set F))
    (hdet : ∀ (ψ : ℝ × ℝ → ℝ) (_ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
      (hlp : MemLp (fun p : (ℝ × ℝ) × Ω ↦ ψ p.1) 2 (posHalfLineSpaceTimeMeasure.prod μ))
      (_ : ∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → ψ z = 0)
      (hm : hlp.toLp _ ∈ lineWalshPredictableSubspace μ ℱ T), Φ ⟨hlp.toLp _, hm⟩ ∈ M)
    (hrect : ∀ (a b : ℝ) (φ : ℝ → ℝ) (Y : Ω → ℝ)
      (hlp : MemLp (fun p : (ℝ × ℝ) × Ω ↦
        if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0) 2
        (posHalfLineSpaceTimeMeasure.prod μ)),
      0 ≤ a → a ≤ b → b ≤ T → MemLp φ 2 (volume : Measure ℝ) → Measurable[ℱ a] Y →
      MemLp Y ⊤ μ → ∀ (hm : hlp.toLp _ ∈ lineWalshPredictableSubspace μ ℱ T),
      Φ ⟨hlp.toLp _, hm⟩ ∈ M) :
    ∀ u : lineWalshPredictableSubspace μ ℱ T, Φ u ∈ M :=
  clm_mem_on_closure _ _ (lineWalshPredictableSubspace_def μ ℱ T) Φ M hM fun _ hx ↦ by
    rcases hx with ⟨ψ, hψ, hlp, hsupp, rfl⟩ | ⟨a, b, φ, Y, hlp, ha, hab, hbT, hφ, hYm, hYb, rfl⟩
    · exact hdet ψ hψ hlp hsupp _
    · exact hrect a b φ Y hlp ha hab hbT hφ hYm hYb _

private lemma clm_eq_sub {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f g : lineWalshPredictableSubspace μ ℱ T →L[ℝ] F)
    (hdet : ∀ (ψ : ℝ × ℝ → ℝ) (_ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
      (hlp : MemLp (fun p : (ℝ × ℝ) × Ω ↦ ψ p.1) 2 (posHalfLineSpaceTimeMeasure.prod μ))
      (_ : ∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → ψ z = 0)
      (hm : hlp.toLp _ ∈ lineWalshPredictableSubspace μ ℱ T),
      f ⟨hlp.toLp _, hm⟩ = g ⟨hlp.toLp _, hm⟩)
    (hrect : ∀ (a b : ℝ) (φ : ℝ → ℝ) (Y : Ω → ℝ)
      (hlp : MemLp (fun p : (ℝ × ℝ) × Ω ↦
        if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0) 2
        (posHalfLineSpaceTimeMeasure.prod μ)),
      0 ≤ a → a ≤ b → b ≤ T → MemLp φ 2 (volume : Measure ℝ) → Measurable[ℱ a] Y →
      MemLp Y ⊤ μ → ∀ (hm : hlp.toLp _ ∈ lineWalshPredictableSubspace μ ℱ T),
      f ⟨hlp.toLp _, hm⟩ = g ⟨hlp.toLp _, hm⟩) :
    ∀ u : lineWalshPredictableSubspace μ ℱ T, f u = g u :=
  clm_eq_on_closure _ _ (lineWalshPredictableSubspace_def μ ℱ T) f g fun _ hx ↦ by
    rcases hx with ⟨ψ, hψ, hlp, hsupp, rfl⟩ | ⟨a, b, φ, Y, hlp, ha, hab, hbT, hφ, hYm, hYb, rfl⟩
    · exact hdet ψ hψ hlp hsupp _
    · exact hrect a b φ Y hlp ha hab hbT hφ hYm hYb _

private noncomputable def truncPastCLM {μ : Measure Ω} (t : ℝ) :
    Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ) →L[ℝ]
      Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ) :=
  indicatorCLM {q : (ℝ × ℝ) × Ω | q.1.1 ≤ t}
    (measurableSet_le (measurable_fst.comp measurable_fst) measurable_const)

private lemma truncPastCLM_mem_sub {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T t₀ : ℝ}
    (u : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ))
    (hu : u ∈ lineWalshPredictableSubspace μ ℱ T) :
    truncPastCLM (μ := μ) t₀ u ∈ lineWalshPredictableSubspace μ ℱ (min T t₀) := by
  let ν := posHalfLineSpaceTimeMeasure.prod μ
  let S : Set ((ℝ × ℝ) × Ω) := {q | q.1.1 ≤ t₀}
  have hS : MeasurableSet S :=
    measurableSet_le (measurable_fst.comp measurable_fst) measurable_const
  let Φ : lineWalshPredictableSubspace μ ℱ T →L[ℝ] Lp ℝ 2 ν :=
    (truncPastCLM (μ := μ) t₀).comp (lineWalshPredictableSubspace μ ℱ T).subtypeL
  refine clm_mem_sub Φ (lineWalshPredictableSubspace μ ℱ (min T t₀))
    (Submodule.isClosed_topologicalClosure _)
    (fun ψ hψ hlp hsupp _ ↦ ?_) (fun a b φ Y hlp ha hab hbT hφ hYm hYtop _ ↦ ?_) ⟨u, hu⟩
  · let ψ' : ℝ × ℝ → ℝ := fun z ↦ if z.1 ≤ t₀ then ψ z else 0
    have hψ' : MemLp ψ' 2 posHalfLineSpaceTimeMeasure :=
      (hψ.indicator (measurableSet_le measurable_fst
        (measurable_const (a := t₀))).nullMeasurableSet).ae_eq
        (.of_forall fun z ↦ by by_cases hz : z.1 ≤ t₀ <;> simp [ψ', hz])
    have hlp' : MemLp (fun p : (ℝ × ℝ) × Ω ↦ ψ' p.1) 2 ν :=
      (hlp.indicator hS.nullMeasurableSet).ae_eq
        (.of_forall fun p ↦ by by_cases hp : p.1.1 ≤ t₀ <;> simp [ψ', S, hp])
    change indicatorCLM S hS (hlp.toLp _) ∈ _
    rw [indicatorCLM_toLp_ae S hS hlp hlp'
      (.of_forall fun p ↦ by by_cases hp : p.1.1 ≤ t₀ <;> simp [S, ψ', hp])]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inl ⟨ψ', hψ', hlp',
      fun z hz ↦ by
        by_cases hzt : z.1 ≤ t₀
        · simp only [ψ', hzt, ↓reduceIte]; exact hsupp z fun hm ↦ hz ⟨hm.1, le_min hm.2 hzt⟩
        · simp [ψ', hzt], rfl⟩))
  · change indicatorCLM S hS (hlp.toLp _) ∈ _
    by_cases hat : a < t₀
    · have hlp' : MemLp (fun p : (ℝ × ℝ) × Ω ↦
          if a < p.1.1 ∧ p.1.1 ≤ min b t₀ then φ p.1.2 * Y p.2 else 0) 2 ν :=
        (hlp.indicator hS.nullMeasurableSet).ae_eq (.of_forall fun p ↦ by
          by_cases h1 : p.1.1 ≤ t₀ <;> by_cases h2 : a < p.1.1 <;>
            by_cases h3 : p.1.1 ≤ b <;> simp [S, h1, h2, h3])
      rw [indicatorCLM_toLp_ae S hS hlp hlp' (.of_forall fun p ↦ by
        by_cases h1 : p.1.1 ≤ t₀ <;> by_cases h2 : a < p.1.1 <;>
          by_cases h3 : p.1.1 ≤ b <;> simp [S, h1, h2, h3])]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inr
        ⟨a, min b t₀, φ, Y, hlp', ha, le_min hab hat.le,
          le_min ((min_le_left _ _).trans hbT) (min_le_right _ _), hφ, hYm, hYtop, rfl⟩))
    · rw [indicatorCLM_toLp_ae S hS hlp MemLp.zero (.of_forall fun p ↦ by
        by_cases h1 : p.1.1 ≤ t₀
        · simp [S, h1, show ¬ a < p.1.1 by linarith]
        · simp [S, h1]), toLp_zero_eq]
      exact (lineWalshPredictableSubspace μ ℱ (min T t₀)).zero_mem

private lemma lineWalshPredictableSubspace_mono {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {s T : ℝ} (hsT : s ≤ T) :
    lineWalshPredictableSubspace μ ℱ s ≤ lineWalshPredictableSubspace μ ℱ T := by
  rw [lineWalshPredictableSubspace_def μ ℱ s, lineWalshPredictableSubspace_def μ ℱ T]
  refine Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_)
  rintro u (⟨ψ, hψ, hlp, hs, rfl⟩ | ⟨a, b, φ, Y, hlp, ha, hab, hbt, hφ, hYm, hYb, rfl⟩)
  · exact Submodule.subset_span
      (Or.inl ⟨ψ, hψ, hlp, fun z hz ↦ hs z fun hm ↦ hz ⟨hm.1, hm.2.trans hsT⟩, rfl⟩)
  · exact Submodule.subset_span
      (Or.inr ⟨a, b, φ, Y, hlp, ha, hab, hbt.trans hsT, hφ, hYm, hYb, rfl⟩)

/-- Restricting a predictable Walsh integrand to the past time region $\{s \le t_0\}$ preserves
predictability. -/
theorem isLinePredictableWalshIntegrand_ite_fst_le {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T t₀ : ℝ} {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ T H) :
    IsLinePredictableWalshIntegrand μ ℱ T (fun z ω ↦ if z.1 ≤ t₀ then H z ω else 0) := by
  let S : Set ((ℝ × ℝ) × Ω) := {q | q.1.1 ≤ t₀}
  have hS : MeasurableSet S :=
    measurableSet_le (measurable_fst.comp measurable_fst) measurable_const
  have hmem : MemLp (Function.uncurry fun z ω ↦ if z.1 ≤ t₀ then H z ω else 0) 2
      (posHalfLineSpaceTimeMeasure.prod μ) :=
    (hH.1.indicator hS.nullMeasurableSet).ae_eq (.of_forall fun p ↦ by
      by_cases hp : p.1.1 ≤ t₀ <;> simp [S, hp, Function.uncurry])
  refine ⟨hmem, ?_⟩
  rw [← indicatorCLM_toLp_ae S hS hH.1 hmem (.of_forall fun p ↦ by
    by_cases hp : p.1.1 ≤ t₀ <;> simp [S, hp, Function.uncurry])]
  exact lineWalshPredictableSubspace_mono (min_le_left T t₀) (truncPastCLM_mem_sub _ hH.2)

/-- Restricting a predictable Walsh integrand to the future time region $\{t_0 < s\}$ preserves
predictability. -/
theorem isLinePredictableWalshIntegrand_ite_fst_gt {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T t₀ : ℝ} {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ T H) :
    IsLinePredictableWalshIntegrand μ ℱ T (fun z ω ↦ if t₀ < z.1 then H z ω else 0) := by
  convert isLinePredictableWalshIntegrand_sub hH
    (isLinePredictableWalshIntegrand_ite_fst_le (t₀ := t₀) hH) using 1
  ext z ω; by_cases hz : t₀ < z.1 <;> [simp [hz, not_le.mpr hz]; simp [hz, not_lt.mp hz]]

/-- Restricting a predictable Walsh integrand to a half-open time slab $(a, b]$ preserves
predictability. -/
theorem isLinePredictableWalshIntegrand_ite_fst_Ioc {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T a b : ℝ} {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ T H) :
    IsLinePredictableWalshIntegrand μ ℱ T
      (fun z ω ↦ if a < z.1 ∧ z.1 ≤ b then H z ω else 0) := by
  convert isLinePredictableWalshIntegrand_ite_fst_gt (t₀ := a)
    (isLinePredictableWalshIntegrand_ite_fst_le (t₀ := b) hH) using 1
  ext z ω; by_cases ha : a < z.1 <;> by_cases hb : z.1 ≤ b <;> simp [ha, hb]

/-- Every predictable Walsh integrand on $(0, T] \times \mathbb{R}$ vanishes almost everywhere with
respect to `posHalfLineSpaceTimeMeasure.prod μ` outside $(0, T] \times \mathbb{R} \times \Omega$.
-/
theorem isLinePredictableWalshIntegrand_ae_zero_of_not_mem_Ioc {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand μ ℱ T H) :
    ∀ᵐ q ∂(posHalfLineSpaceTimeMeasure.prod μ), q.1.1 ∉ Ioc 0 T → H q.1 q.2 = 0 := by
  let ν := posHalfLineSpaceTimeMeasure.prod μ
  let S : Set ((ℝ × ℝ) × Ω) := {q | q.1.1 ≤ 0 ∨ T < q.1.1}
  have hS : MeasurableSet S :=
    (measurableSet_le (measurable_fst.comp measurable_fst) measurable_const).union
      (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst))
  let Φ : lineWalshPredictableSubspace μ ℱ T →L[ℝ] Lp ℝ 2 ν :=
    (indicatorCLM S hS).comp (lineWalshPredictableSubspace μ ℱ T).subtypeL
  have hzero : ∀ u : lineWalshPredictableSubspace μ ℱ T, Φ u = 0 :=
    clm_mem_sub Φ ⊥ isClosed_singleton
      (fun ψ _ hlp hsupp _ ↦ by
        change indicatorCLM S hS (hlp.toLp _) = 0
        rw [indicatorCLM_toLp_ae S hS hlp MemLp.zero (.of_forall fun q ↦ by
          by_cases hm : q ∈ S
          · simp [hm, hsupp q.1 fun h ↦ by rcases hm with hle | hgt <;> linarith [h.1, h.2]]
          · simp [hm]), toLp_zero_eq])
      (fun a b φ Y hlp ha hab hbT _ _ _ _ ↦ by
        change indicatorCLM S hS (hlp.toLp _) = 0
        rw [indicatorCLM_toLp_ae S hS hlp MemLp.zero (.of_forall fun q ↦ by
          by_cases hm : q ∈ S
          · by_cases h : a < q.1.1 ∧ q.1.1 ≤ b
            · exact False.elim (by rcases hm with hle | hgt <;> linarith [h.1, h.2])
            · simp [hm, h]
          · simp [hm]), toLp_zero_eq])
  let u : lineWalshPredictableSubspace μ ℱ T := ⟨hH.1.toLp _, hH.2⟩
  filter_upwards [indicatorCLM_coeFn S hS u.1, Lp.coeFn_zero ℝ 2 ν,
    Lp.ext_iff.mp (hzero u), hH.1.coeFn_toLp] with q h1 h2 h3 h4 hnot
  have hmem : q ∈ S := by
    by_contra hns; simp only [S, mem_ofPred_eq, not_or, not_le, not_lt] at hns
    exact hnot ⟨hns.1, hns.2⟩
  change Function.uncurry H q = 0
  rw [← h4, ← Set.indicator_of_mem hmem (u.1 : _ → ℝ), ← h1]
  exact h3.trans h2

/-- Elementary predictable rectangles with $L^2(\mu)$-integrable $\mathcal{F}_a$-measurable
coefficients are predictable whole-line Walsh integrands. -/
theorem isLinePredictableWalshIntegrand_rect_memLp_two {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    {φ : ℝ → ℝ} (hφ : MemLp φ 2 (volume : Measure ℝ))
    {Y : Ω → ℝ} (hYm : Measurable[ℱ a] Y) (hY2 : MemLp Y 2 μ) :
    IsLinePredictableWalshIntegrand μ ℱ T
      (fun z ω ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 * Y ω else 0) := by
  let ν := posHalfLineSpaceTimeMeasure.prod μ
  let H : (ℝ × ℝ) × Ω → ℝ := fun p ↦ if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0
  have hH_lp : MemLp H 2 ν := memLp_lineRectProd a b hφ hY2
  refine ⟨hH_lp, ?_⟩
  let Hn : ℕ → (ℝ × ℝ) × Ω → ℝ :=
    fun n p ↦ if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * clampNat n (Y p.2) else 0
  have hHn_lp : ∀ n, MemLp (Hn n) 2 ν := fun n ↦
    memLp_lineRectProd a b hφ ((clampNat_memLp_top n hYm).mono_exponent le_top)
  have hsq_tend : Tendsto (fun n ↦ ∫ p, (Hn n p - H p) ^ 2 ∂ν) atTop (𝓝 0) :=
    (clamp_diff_sq_tendsto (memLp_two_prod_mul (memLp_lineRectKernel a b hφ) hY2)
      (fun n ↦ memLp_two_prod_mul (memLp_lineRectKernel a b hφ)
        ((clampNat_memLp_top n hYm).mono_exponent le_top))).congr fun n ↦
      integral_congr_ae (.of_forall fun p ↦ by
        by_cases hp : a < p.1.1 ∧ p.1.1 ≤ b <;> simp [Hn, H, lineRectKernel, hp])
  exact (Submodule.isClosed_topologicalClosure _ :
      IsClosed (lineWalshPredictableSubspace μ ℱ T : Set _)).mem_of_tendsto
    (tendsto_toLp_of_sq hHn_lp hH_lp hsq_tend)
    (Eventually.of_forall fun n ↦ Submodule.le_topologicalClosure _ (Submodule.subset_span
      (Or.inr ⟨a, b, φ, _, hHn_lp n, ha, hab, hbT, hφ,
        measurable_const.max (measurable_const.min hYm), clampNat_memLp_top n hYm, rfl⟩)))

/-- Non-tautology witness: on any probability space, the constant-$1$ space-time-random field fails
to be a predictable whole-line Walsh integrand on $(0, T] \times \mathbb{R}$. -/
theorem not_isLinePredictableWalshIntegrand_const_one {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℝ mΩ) (T : ℝ) :
    ¬ IsLinePredictableWalshIntegrand μ ℱ T (fun _ _ ↦ (1 : ℝ)) := by
  intro hH
  let t₀ : ℝ := max T 0
  let s : Set (ℝ × ℝ) := Ioc t₀ (t₀ + 1) ×ˢ Icc 0 1
  have hs_vol : posHalfLineSpaceTimeMeasure s = 1 := by
    rw [posHalfLineSpaceTimeMeasure_def, Measure.prod_prod,
      Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left (fun x (hx : x ∈ Ioc t₀ (t₀ + 1)) ↦
        (le_max_right T 0).trans_lt hx.1),
      Real.volume_Ioc, Real.volume_Icc, add_sub_cancel_left, sub_zero, ENNReal.ofReal_one, mul_one]
  have hae := isLinePredictableWalshIntegrand_ae_zero_of_not_mem_Ioc hH
  have hnull : (posHalfLineSpaceTimeMeasure.prod μ) (s ×ˢ (univ : Set Ω)) = 0 := by
    refine measure_mono_null (fun q hq ↦ ?_) (ae_iff.mp hae)
    rcases hq with ⟨⟨hz1, _⟩, _⟩
    exact fun h0 ↦ one_ne_zero (h0 fun hm ↦ by linarith [hm.2, hz1.1, le_max_left T 0])
  rw [Measure.prod_prod, hs_vol, measure_univ, mul_one] at hnull
  exact one_ne_zero hnull

/-- Negative `[Nontrivial]` non-tautology witness for `IsLinePredictableWalshIntegrand`: there
exists a nontrivial probability space and bounded measurable field failing
`IsLinePredictableWalshIntegrand`. -/
theorem exists_not_isLinePredictableWalshIntegrand_nontrivial (T : ℝ) :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (ℱ : Filtration ℝ mΩ) (H : ℝ × ℝ → Ω → ℝ),
      ¬ IsLinePredictableWalshIntegrand μ ℱ T H := by
  obtain ⟨Ω, hnt, mΩ, μ, W, hW⟩ := exists_isLineSpaceTimeWhiteNoise_nontrivial
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  exact ⟨Ω, hnt, mΩ, μ, inferInstance, ⊥, fun _ _ ↦ 1,
    not_isLinePredictableWalshIntegrand_const_one ⊥ T⟩

end PredictableClosure

/-! ### Operator Calculus, Isometry, Uniqueness, and Adaptedness -/

section WalshOperatorCalculus

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Almost-sure negation homogeneity for any `IsLineWalshIntegralFor`. -/
theorem IsLineWalshIntegralFor.map_neg {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand μ ℱ T H) : J (-H) =ᵐ[μ] -J H := by
  simpa [neg_one_smul] using hJ.map_smul (-1 : ℝ) H hH

/-- Almost-sure subtraction linearity for any `IsLineWalshIntegralFor`. -/
theorem IsLineWalshIntegralFor.map_sub {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {H₁ H₂ : ℝ × ℝ → Ω → ℝ}
    (hH₁ : IsLinePredictableWalshIntegrand μ ℱ T H₁)
    (hH₂ : IsLinePredictableWalshIntegrand μ ℱ T H₂) : J (H₁ - H₂) =ᵐ[μ] J H₁ - J H₂ := by
  have hadd := hJ.map_add H₁ (-H₂) hH₁ (isLinePredictableWalshIntegrand_neg hH₂)
  rw [← sub_eq_add_neg] at hadd
  filter_upwards [hadd, IsLineWalshIntegralFor.map_neg hJ hH₂] with ω h1 h2
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at h1 h2 ⊢; linarith

/-- Almost-sure finite-sum linearity for any `IsLineWalshIntegralFor`. -/
theorem IsLineWalshIntegralFor.map_finsetSum {ι : Type*} {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ} (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    (s : Finset ι) (H : ι → ℝ × ℝ → Ω → ℝ)
    (hH : ∀ i ∈ s, IsLinePredictableWalshIntegrand μ ℱ T (H i)) :
    J (∑ i ∈ s, H i) =ᵐ[μ] ∑ i ∈ s, J (H i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hJ.map_zero_ae_eq
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hHs := isLinePredictableWalshIntegrand_finsetSum s H fun i hi ↦
      hH i (Finset.mem_insert_of_mem hi)
    filter_upwards [hJ.map_add (H a) (∑ i ∈ s, H i) (hH a (Finset.mem_insert_self a s)) hHs,
      ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi)] with ω h1 h2
    simp only [Pi.add_apply] at h1 ⊢; rw [h1, h2]

/-- Two predictable Walsh integrands that agree almost everywhere on $(0, \infty) \times \mathbb{R}
\times \Omega$ have almost-surely equal Walsh stochastic integrals. -/
theorem IsLineWalshIntegralFor.congr_ae {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {H₁ H₂ : ℝ × ℝ → Ω → ℝ}
    (hH₁ : IsLinePredictableWalshIntegrand μ ℱ T H₁)
    (hae : Function.uncurry H₁ =ᵐ[posHalfLineSpaceTimeMeasure.prod μ] Function.uncurry H₂) :
    J H₁ =ᵐ[μ] J H₂ := by
  have hH₂ := isLinePredictableWalshIntegrand_congr_ae hH₁ hae
  have hsub := isLinePredictableWalshIntegrand_sub hH₁ hH₂
  have hzero_int : ∫ ω, (J (H₁ - H₂) ω) ^ 2 ∂μ = 0 := by
    rw [(hJ.isometry (H₁ - H₂) hsub).2.2]
    exact (integral_congr_ae (hae.mono fun q hq ↦ by
      change (H₁ q.1 q.2 - H₂ q.1 q.2) ^ 2 = 0
      change H₁ q.1 q.2 = H₂ q.1 q.2 at hq; simp [hq])).trans (integral_zero _ _)
  filter_upwards [IsLineWalshIntegralFor.map_sub hJ hH₁ hH₂,
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    (hJ.isometry (H₁ - H₂) hsub).1.integrable_sq).mp hzero_int] with ω hω h0
  rw [sq_eq_zero_iff.mp h0] at hω; exact sub_eq_zero.mp hω.symm

/-- Any white-noise evaluation `W ψ` supported strictly after time $t$ is independent of the
past filtration $\sigma$-algebra $\mathcal{F}_t$. -/
theorem IsLineWalshIntegralFor.indep_future_comap {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {t : ℝ} (ht : 0 ≤ t) {ψ : ℝ × ℝ → ℝ}
    (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
    (hsupp : ∀ z : ℝ × ℝ, z.1 ≤ t → ψ z = 0) :
    Indep (MeasurableSpace.comap (W ψ) inferInstance) (ℱ t) μ := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  rw [Indep_iff]; rintro _ A ⟨B, hB, rfl⟩ hA
  have hA_eq : (A.indicator (fun _ : Ω ↦ (1 : ℝ))) ⁻¹' ({1} : Set ℝ) = A := by
    ext ω; by_cases hω : ω ∈ A <;> simp [hω]
  have h := (hJ.indep_future t ht ψ hψ hsupp A hA).measure_inter_preimage_eq_mul
    B ({1} : Set ℝ) hB (measurableSet_singleton 1)
  rwa [hA_eq] at h

/-- Linear $L^2$-isometry `lineWalshPredictableSubspace μ ℱ T →ₗᵢ[ℝ] Lp ℝ 2 μ` induced by any
whole-line Walsh stochastic integral `IsLineWalshIntegralFor`. -/
noncomputable def IsLineWalshIntegralFor.toLinearIsometry {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) :
    lineWalshPredictableSubspace μ ℱ T →ₗᵢ[ℝ] Lp ℝ 2 μ := by
  have hpred : ∀ u : lineWalshPredictableSubspace μ ℱ T,
      IsLinePredictableWalshIntegrand μ ℱ T (Function.curry (u.1 : _ → ℝ)) := fun u ↦ by
    have hmem : MemLp (Function.uncurry (Function.curry (u.1 : _ → ℝ))) 2
        (posHalfLineSpaceTimeMeasure.prod μ) := Lp.memLp u.1
    exact ⟨hmem, by rw [show hmem.toLp _ = u.1 from Lp.ext hmem.coeFn_toLp]; exact u.2⟩
  refine
    { toFun := fun u ↦ (hJ.isometry _ (hpred u)).1.toLp (J (Function.curry (u.1 : _ → ℝ)))
      map_add' := fun u v ↦ Lp.ext <| by
        have h1 := IsLineWalshIntegralFor.congr_ae hJ (hpred (u + v)) <| by
          filter_upwards [Lp.coeFn_add u.1 v.1] with ⟨z, ω⟩ hp
          simpa only [Submodule.coe_add, Pi.add_apply, Function.uncurry_apply_pair,
            Function.curry_apply] using hp
        filter_upwards [(hJ.isometry _ (hpred (u + v))).1.coeFn_toLp,
          Lp.coeFn_add ((hJ.isometry _ (hpred u)).1.toLp _) ((hJ.isometry _ (hpred v)).1.toLp _),
          (hJ.isometry _ (hpred u)).1.coeFn_toLp, (hJ.isometry _ (hpred v)).1.coeFn_toLp,
          h1, hJ.map_add _ _ (hpred u) (hpred v)] with ω h0 hadd hcu hcv hc hm
        rw [h0, hadd, Pi.add_apply, hcu, hcv, hc]; exact hm
      map_smul' := fun c u ↦ Lp.ext <| by
        have h1 := IsLineWalshIntegralFor.congr_ae hJ (hpred (c • u)) <| by
          filter_upwards [Lp.coeFn_smul c u.1] with ⟨z, ω⟩ hp
          simpa only [SetLike.val_smul, Pi.smul_apply, Function.uncurry_apply_pair,
            Function.curry_apply] using hp
        filter_upwards [(hJ.isometry _ (hpred (c • u))).1.coeFn_toLp,
          Lp.coeFn_smul c ((hJ.isometry _ (hpred u)).1.toLp _),
          (hJ.isometry _ (hpred u)).1.coeFn_toLp, h1, hJ.map_smul c _ (hpred u)]
          with ω h0 hsm hcu' hc hm
        simp only [RingHom.id_apply]; rw [h0, hsm, Pi.smul_apply, hcu', hc]; exact hm
      norm_map' := fun u ↦ by
        have h1 : ‖(hJ.isometry _ (hpred u)).1.toLp
            (J (Function.curry (u.1 : _ → ℝ)))‖ ^ 2 =
            ∫ ω, (J (Function.curry (u.1 : _ → ℝ)) ω) ^ 2 ∂μ := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          exact integral_congr_ae
            ((hJ.isometry _ (hpred u)).1.coeFn_toLp.mono fun _ hx ↦ by simp [hx, sq])
        have h2 : ‖u‖ ^ 2 =
            ∫ q, (Function.curry (u.1 : _ → ℝ) q.1 q.2) ^ 2
              ∂(posHalfLineSpaceTimeMeasure.prod μ) := by
          change ‖u.1‖ ^ 2 = _
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          exact integral_congr_ae (.of_forall fun _ ↦ by simp [sq])
        have hsq : ‖(hJ.isometry _ (hpred u)).1.toLp
            (J (Function.curry (u.1 : _ → ℝ)))‖ ^ 2 = ‖u‖ ^ 2 := by
          rw [h1, h2, (hJ.isometry _ (hpred u)).2.2]
        change ‖(hJ.isometry _ (hpred u)).1.toLp (J (Function.curry (u.1 : _ → ℝ)))‖ = ‖u‖
        nlinarith [norm_nonneg ((hJ.isometry _ (hpred u)).1.toLp
          (J (Function.curry (u.1 : _ → ℝ)))), norm_nonneg u] }

/-- Pointwise almost-everywhere identification of `hJ.toLinearIsometry` on any predictable Walsh
integrand. -/
theorem IsLineWalshIntegralFor.toLinearIsometry_apply_ae {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand μ ℱ T H) :
    (IsLineWalshIntegralFor.toLinearIsometry hJ
      ⟨hH.1.toLp (Function.uncurry H), hH.2⟩ : Ω → ℝ) =ᵐ[μ] J H := by
  let u : lineWalshPredictableSubspace μ ℱ T := ⟨hH.1.toLp (Function.uncurry H), hH.2⟩
  have hpu := isLinePredictableWalshIntegrand_curry u
  exact ((hJ.isometry _ hpu).1.coeFn_toLp).trans
    (IsLineWalshIntegralFor.congr_ae hJ hpu hH.1.coeFn_toLp)

/-- Iterated space-time form of the Itô--Walsh $L^2$-isometry for predictable integrands. -/
theorem IsLineWalshIntegralFor.isometry_iterated {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand μ ℱ T H) :
    ∫ ω, (J H ω) ^ 2 ∂μ = ∫ s in Ioi (0 : ℝ), ∫ y, ∫ ω, (H (s, y) ω) ^ 2 ∂μ := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  have hint : Integrable (fun zom : (ℝ × ℝ) × Ω ↦ H zom.1 zom.2 ^ 2)
      (posHalfLineSpaceTimeMeasure.prod μ) := hH.1.integrable_sq
  rw [(hJ.isometry H hH).2.2, integral_prod _ hint, posHalfLineSpaceTimeMeasure_def,
    integral_prod _ (by simpa [posHalfLineSpaceTimeMeasure_def] using hint.integral_prod_left)]

/-- Polarized Itô--Walsh $L^2$-isometry for predictable Walsh integrands:
$\mathbb{E}[J(H_1) J(H_2)] =
\int_0^\infty \int_{\mathbb{R}} \mathbb{E}[H_1(s, y) H_2(s, y)]\,\mathrm{d}y\,\mathrm{d}s$. -/
theorem IsLineWalshIntegralFor.inner_isometry_iterated {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {H₁ H₂ : ℝ × ℝ → Ω → ℝ}
    (hH₁ : IsLinePredictableWalshIntegrand μ ℱ T H₁)
    (hH₂ : IsLinePredictableWalshIntegrand μ ℱ T H₂) :
    ∫ ω, J H₁ ω * J H₂ ω ∂μ =
      ∫ s in Ioi (0 : ℝ), ∫ y, ∫ ω, H₁ (s, y) ω * H₂ (s, y) ω ∂μ := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let u₁ : lineWalshPredictableSubspace μ ℱ T := ⟨hH₁.1.toLp (Function.uncurry H₁), hH₁.2⟩
  let u₂ : lineWalshPredictableSubspace μ ℱ T := ⟨hH₂.1.toLp (Function.uncurry H₂), hH₂.2⟩
  have hL : inner ℝ (IsLineWalshIntegralFor.toLinearIsometry hJ u₁)
      (IsLineWalshIntegralFor.toLinearIsometry hJ u₂) =
      ∫ ω, J H₁ ω * J H₂ ω ∂μ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [IsLineWalshIntegralFor.toLinearIsometry_apply_ae hJ hH₁,
      IsLineWalshIntegralFor.toLinearIsometry_apply_ae hJ hH₂]
      with ω h1 h2
    rw [RCLike.inner_apply, conj_trivial,
      show (IsLineWalshIntegralFor.toLinearIsometry hJ u₁ : Ω → ℝ) ω = J H₁ ω from h1,
      show (IsLineWalshIntegralFor.toLinearIsometry hJ u₂ : Ω → ℝ) ω = J H₂ ω from h2, mul_comm]
  have hR : inner ℝ u₁ u₂ =
      ∫ q, H₁ q.1 q.2 * H₂ q.1 q.2 ∂(posHalfLineSpaceTimeMeasure.prod μ) := by
    change inner ℝ u₁.1 u₂.1 = _; rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hH₁.1.coeFn_toLp, hH₂.1.coeFn_toLp] with q h1 h2
    rw [RCLike.inner_apply, conj_trivial, show (u₁.1 : _ → ℝ) q = H₁ q.1 q.2 from h1,
      show (u₂.1 : _ → ℝ) q = H₂ q.1 q.2 from h2, mul_comm]
  have hint : Integrable (fun q : (ℝ × ℝ) × Ω ↦ H₁ q.1 q.2 * H₂ q.1 q.2)
      (posHalfLineSpaceTimeMeasure.prod μ) := hH₁.1.integrable_mul hH₂.1
  rw [← hL, (IsLineWalshIntegralFor.toLinearIsometry hJ).inner_map_map u₁ u₂, hR,
    integral_prod _ hint, posHalfLineSpaceTimeMeasure_def,
    integral_prod _ (by simpa [posHalfLineSpaceTimeMeasure_def] using hint.integral_prod_left)]

/-- **Uniqueness of the whole-line Walsh integral**: any two operators satisfying
`IsLineWalshIntegralFor` on the same `(μ, ℱ, T, W)` agree almost surely on every predictable
integrand. -/
theorem IsLineWalshIntegralFor.ae_eq_of_isLineWalshIntegralFor {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    {J₁ J₂ : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ₁ : IsLineWalshIntegralFor μ ℱ T W J₁) (hJ₂ : IsLineWalshIntegralFor μ ℱ T W J₂)
    {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ T H) :
    J₁ H =ᵐ[μ] J₂ H := by
  let I₁ := IsLineWalshIntegralFor.toLinearIsometry hJ₁
  let I₂ := IsLineWalshIntegralFor.toLinearIsometry hJ₂
  have hI_eq : ∀ u : lineWalshPredictableSubspace μ ℱ T, I₁ u = I₂ u :=
    clm_eq_sub I₁.toContinuousLinearMap I₂.toContinuousLinearMap
      (fun ψ hψ hlp hsupp hm ↦ Lp.ext <| by
        have hp : IsLinePredictableWalshIntegrand μ ℱ T (fun z _ ↦ ψ z) := ⟨hlp, hm⟩
        filter_upwards [IsLineWalshIntegralFor.toLinearIsometry_apply_ae hJ₁ hp,
          IsLineWalshIntegralFor.toLinearIsometry_apply_ae hJ₂ hp,
          (hJ₁.det_eq ψ hψ hsupp).trans (hJ₂.det_eq ψ hψ hsupp).symm] with _ h1 h2 h3
        exact h1.trans (h3.trans h2.symm))
      (fun a b φ Y hlp ha hab hbT hφ hYm hYb hm ↦ Lp.ext <| by
        have hp : IsLinePredictableWalshIntegrand μ ℱ T
            (fun z ω ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 * Y ω else 0) := ⟨hlp, hm⟩
        filter_upwards [IsLineWalshIntegralFor.toLinearIsometry_apply_ae hJ₁ hp,
          IsLineWalshIntegralFor.toLinearIsometry_apply_ae hJ₂ hp,
          (hJ₁.rect_eq a b ha hab hbT φ hφ Y hYm hYb).trans
            (hJ₂.rect_eq a b ha hab hbT φ hφ Y hYm hYb).symm] with _ h1 h2 h3
        exact h1.trans (h3.trans h2.symm))
  exact (IsLineWalshIntegralFor.toLinearIsometry_apply_ae hJ₁ hH).symm.trans
    ((by rw [hI_eq] : (I₁ ⟨hH.1.toLp _, hH.2⟩ : Ω → ℝ) =ᵐ[μ]
      (I₂ ⟨hH.1.toLp _, hH.2⟩ : Ω → ℝ)).trans
      (IsLineWalshIntegralFor.toLinearIsometry_apply_ae hJ₂ hH))

/-- If a predictable Walsh integrand on $(0, T]$ vanishes for $s > t$, its Walsh integral is
$\mathcal{F}_t$-a.e. strongly measurable for every $t \ge 0$. -/
theorem IsLineWalshIntegralFor.aestronglyMeasurable_of_support_le {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T t : ℝ} (ht0 : 0 ≤ t)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ T H)
    (hsupp : ∀ z : ℝ × ℝ, t < z.1 → ∀ ω : Ω, H z ω = 0) :
    AEStronglyMeasurable[ℱ t] (J H) μ := by
  let t' := min T t
  have ht'T : t' ≤ T := min_le_left T t; have ht't : t' ≤ t := min_le_right T t
  let L_incl : lineWalshPredictableSubspace μ ℱ t' →L[ℝ] lineWalshPredictableSubspace μ ℱ T :=
    { toFun := fun u ↦ ⟨u.1, lineWalshPredictableSubspace_mono ht'T u.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      cont := continuous_subtype_val.subtype_mk _ }
  let Φ : lineWalshPredictableSubspace μ ℱ t' →L[ℝ] Lp ℝ 2 μ :=
    (IsLineWalshIntegralFor.toLinearIsometry hJ).toContinuousLinearMap.comp L_incl
  have hM_sub : ∀ u : lineWalshPredictableSubspace μ ℱ t', Φ u ∈ lpMeas ℝ ℝ (ℱ t) 2 μ :=
    clm_mem_sub Φ (lpMeas ℝ ℝ (ℱ t) 2 μ) (isClosed_aestronglyMeasurable (ℱ.le t))
      (fun ψ hψ hlp hsupp_w hm ↦ by
        have hp : IsLinePredictableWalshIntegrand μ ℱ T (fun z _ ↦ ψ z) :=
          ⟨hlp, lineWalshPredictableSubspace_mono ht'T hm⟩
        obtain ⟨Y, hYm, hYae⟩ := hJ.causal_past t ht0 ψ hψ fun z hz ↦
          hsupp_w z fun hm' ↦ not_lt.mpr (hm'.2.trans ht't) hz
        exact hYm.stronglyMeasurable.aestronglyMeasurable.congr
          ((IsLineWalshIntegralFor.toLinearIsometry_apply_ae hJ hp).trans
            ((hJ.det_eq ψ hψ fun z hz ↦
              hsupp_w z fun hm' ↦ hz ⟨hm'.1, hm'.2.trans ht'T⟩).trans hYae)).symm)
      (fun a b φ Y hlp ha hab hb hφ hYm hYb hm ↦ by
        have hp : IsLinePredictableWalshIntegrand μ ℱ T
            (fun z ω ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 * Y ω else 0) :=
          ⟨hlp, lineWalshPredictableSubspace_mono ht'T hm⟩
        obtain ⟨Z, hZm, hZae⟩ := hJ.causal_past t ht0 (lineRectKernel a b φ)
          (memLp_lineRectKernel a b hφ) fun z hz ↦ by
            simp [lineRectKernel, not_le.mpr (lt_of_le_of_lt (hb.trans ht't) hz)]
        exact ((hYm.mono (ℱ.mono (hab.trans (hb.trans ht't))) le_rfl).mul
          hZm).stronglyMeasurable.aestronglyMeasurable.congr
          ((IsLineWalshIntegralFor.toLinearIsometry_apply_ae hJ hp).trans
            ((hJ.rect_eq a b ha hab (hb.trans ht'T) φ hφ Y hYm hYb).trans
              (hZae.mono fun ω hω ↦ congrArg (Y ω * ·) hω))).symm)
  let u : lineWalshPredictableSubspace μ ℱ T := ⟨hH.1.toLp (Function.uncurry H), hH.2⟩
  have htrunc_eq : truncPastCLM (μ := μ) t u.1 = u.1 := Lp.ext <| by
    filter_upwards [indicatorCLM_coeFn {q : (ℝ × ℝ) × Ω | q.1.1 ≤ t}
      (measurableSet_le (measurable_fst.comp measurable_fst) measurable_const) u.1,
      hH.1.coeFn_toLp] with p h1 h2
    rw [show (truncPastCLM (μ := μ) t u.1 : _ → ℝ) p =
      ({q : (ℝ × ℝ) × Ω | q.1.1 ≤ t}).indicator (u.1 : _ → ℝ) p from h1]
    by_cases hp : p.1.1 ≤ t
    · exact Set.indicator_of_mem hp _
    · rw [Set.indicator_of_notMem hp, h2]; exact (hsupp p.1 (not_le.mp hp) p.2).symm
  exact (hM_sub ⟨u.1, htrunc_eq ▸ truncPastCLM_mem_sub u.1 hH.2⟩).congr
    (IsLineWalshIntegralFor.toLinearIsometry_apply_ae hJ hH)

/-- If a predictable Walsh integrand on $(0, T]$ vanishes for $s > t$ ($t \ge 0$), its Walsh
integral is almost surely equal to an $\mathcal{F}_t$-measurable random variable. -/
theorem IsLineWalshIntegralFor.adapted_of_support {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T t : ℝ}
    (ht0 : 0 ≤ t) {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ T H)
    (hsupp : ∀ z : ℝ × ℝ, t < z.1 → ∀ ω : Ω, H z ω = 0) :
    ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ J H =ᵐ[μ] Y :=
  let hasm : AEStronglyMeasurable[ℱ t] (J H) μ :=
    IsLineWalshIntegralFor.aestronglyMeasurable_of_support_le ht0 hJ hH hsupp
  ⟨hasm.mk (J H), hasm.stronglyMeasurable_mk.measurable, hasm.ae_eq_mk⟩


end WalshOperatorCalculus

/-! ### Gaussian Laws and Centered Raw Moments -/

section GaussianMoments

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Every $L^2((0, \infty) \times \mathbb{R})$ test-function evaluation of a whole-line space-time
white noise has exact centered real Gaussian law with variance $\int \varphi^2$. -/
theorem IsLineSpaceTimeWhiteNoise.hasLaw_gaussianReal {μ : Measure Ω}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsLineSpaceTimeWhiteNoise μ W)
    {φ : ℝ × ℝ → ℝ} (hφ : MemLp φ 2 posHalfLineSpaceTimeMeasure) :
    HasLaw (W φ)
      (gaussianReal 0 (∫ z, φ z ^ 2 ∂posHalfLineSpaceTimeMeasure).toNNReal) μ where
  aemeasurable := (hW.isGaussianProcess.hasGaussianLaw_eval φ).aemeasurable
  map_eq := by
    have hG := hW.isGaussianProcess.hasGaussianLaw_eval φ
    have hmean : μ[W φ] = 0 := hW.integral_eq_zero φ hφ
    have hvar : Var[W φ; μ] = ∫ z, φ z ^ 2 ∂posHalfLineSpaceTimeMeasure := by
      rw [← covariance_self hG.aemeasurable, hW.covariance_eq hφ hφ]; simp_rw [sq]
    rw [hG.map_eq_gaussianReal, hmean, hvar]

/-- A deterministic Walsh stochastic integral on $(0, T] \times \mathbb{R}$ has exact centered real
Gaussian law with variance $\int \varphi^2$. -/
theorem IsLineWalshIntegralFor.hasLaw_det_gaussianReal {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {φ : ℝ × ℝ → ℝ}
    (hφ : MemLp φ 2 posHalfLineSpaceTimeMeasure)
    (hsupp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → φ z = 0) :
    HasLaw (J (fun z _ ↦ φ z))
      (gaussianReal 0 (∫ z, φ z ^ 2 ∂posHalfLineSpaceTimeMeasure).toNNReal) μ :=
  (IsLineSpaceTimeWhiteNoise.hasLaw_gaussianReal hJ.whiteNoise hφ).congr
    (hJ.det_eq φ hφ hsupp)

/-- Even raw moment identity $\mathbb{E}[X^{2n}] = v^n (2n - 1)!!$ for $X \sim \mathcal{N}(0, v)$.
-/
theorem integral_pow_two_mul_of_hasLaw_gaussianReal_zero {μ : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) μ) (n : ℕ) :
    ∫ ω, X ω ^ (2 * n) ∂μ = (v : ℝ) ^ n * (Nat.doubleFactorial (2 * n - 1) : ℝ) := by
  have hcomp : ∫ ω, X ω ^ (2 * n) ∂μ = ∫ x, x ^ (2 * n) ∂gaussianReal 0 v :=
    hX.integral_comp (f := fun x : ℝ ↦ x ^ (2 * n)) (by fun_prop)
  rw [hcomp]
  simpa only [sub_zero] using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v n

/-- Odd raw moment identity $\mathbb{E}[X^{2n + 1}] = 0$ for $X \sim \mathcal{N}(0, v)$. -/
theorem integral_pow_two_mul_add_one_of_hasLaw_gaussianReal_zero {μ : Measure Ω} {X : Ω → ℝ}
    {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) μ) (n : ℕ) :
    ∫ ω, X ω ^ (2 * n + 1) ∂μ = 0 := by
  have hcomp : ∫ ω, X ω ^ (2 * n + 1) ∂μ = ∫ x, x ^ (2 * n + 1) ∂gaussianReal 0 v :=
    hX.integral_comp (f := fun x : ℝ ↦ x ^ (2 * n + 1)) (by fun_prop)
  rw [hcomp]
  have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 v n
  simpa [centralMoment, integral_id_gaussianReal] using h

end GaussianMoments

end ProbabilityTheory.SheCore
