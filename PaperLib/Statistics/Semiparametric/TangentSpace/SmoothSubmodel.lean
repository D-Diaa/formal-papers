module

public import PaperLib.Statistics.Semiparametric.TangentSpace.Basic
public import PaperLib.Statistics.Semiparametric.TangentSpace.Nonparametric
public import PaperLib.Statistics.Semiparametric.CanonicalGradient.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Smooth Parametric Submodels, Functional Differentiation, and Bounded-Difference Algebras

This module connects smooth dominated one-dimensional parametric submodels with differentiable
densities to the quadratic-mean (DQM) tangent space and canonical gradient theory in
`PaperLib.Statistics.Semiparametric.TangentSpace.{Basic, Nonparametric}` and
`PaperLib.Statistics.Semiparametric.CanonicalGradient.Basic`.

## Main declarations

- `MeasureTheory.IsSmoothSubmodel`, `MeasureTheory.InModelSmoothSubmodel`: smooth dominated
  one-parameter probability submodels and their model-restricted counterparts.
- `MeasureTheory.IsSmoothSubmodel.memLp_score`, `MeasureTheory.hasDQMScoreAt_of_isSmoothSubmodel`,
  `MeasureTheory.mem_semiparametricTangentSpace_of_inModelSmoothSubmodel`: DQM differentiability
  and tangent-space membership for smooth submodels.
- `MeasureTheory.exists_isSmoothSubmodel_of_mem_zeroMeanL2`,
  `MeasureTheory.semiparametricTangentSpace_eq_zeroMeanL2_of_locallySaturated`,
  `MeasureTheory.isCanonicalGradientAt_of_isGradientAt_of_locallySaturated`: realization of every
  zero-mean $L^2(P)$ score by a smooth rational-tilted submodel and tangent-space / canonical
  gradient identification for locally saturated models.
- `MeasureTheory.tendsto_submodel_expectation_diff_quot`,
  `MeasureTheory.hasDerivAt_submodel_expectation`: dominated-convergence functional differentiation
  along smooth submodels.
- `MeasureTheory.SubmodelBoundedDiffSet`: uniform $L^\infty$ and $L^2$-difference-quotient algebra
  with `.zero`, `.const`, `.add`, `.smul`, `.sum`, `.mul`, `.tendsto_l2_sq`, `.tendsto_ae`, and
  `tendsto_submodel_expectation_diff_quot_of_mem_submodelBoundedDiffSet`.
- `MeasureTheory.exists_smoothSubmodel_witness_bool`: concrete smooth submodel example on `Bool`.
-/

public section

open Filter
open scoped ENNReal Topology InnerProductSpace

namespace MeasureTheory

section SmoothSubmodel

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- A smooth one-dimensional parametric submodel `P_path : ℝ → Measure 𝒳` passing through `P` at
`0` with dominating measure `μ` and score family `s : ℝ → 𝒳 → ℝ`: on a compact neighborhood
`[-u, u]` of `0`, each `P_path ε` is a probability measure dominated by `μ` with a nonnegative
density version `p ε` differentiable in `ε` with `p' ε x = p ε x * s ε x`, locally bounded score
`s · x`, and `μ`-integrable uniform domination bounds on `|p ε x * s ε x|` and
`p ε x * s ε x ^ 2`. -/
def IsSmoothSubmodel (μ : Measure 𝒳) (P_path : ℝ → Measure 𝒳) (P : Measure 𝒳)
    (s : ℝ → 𝒳 → ℝ) : Prop :=
  P_path 0 = P ∧
    ∃ u : ℝ, 0 < u ∧
      (∀ ε ∈ Set.Icc (-u) u, IsProbabilityMeasure (P_path ε) ∧ P_path ε ≪ μ) ∧
      ∃ p : ℝ → 𝒳 → ℝ,
        (∀ ε ∈ Set.Icc (-u) u,
          (∀ x, 0 ≤ p ε x) ∧ ∀ᵐ x ∂μ, ((P_path ε).rnDeriv μ x).toReal = p ε x) ∧
        (∀ᵐ x ∂μ, ∀ ε ∈ Set.Icc (-u) u, HasDerivAt (fun t ↦ p t x) (p ε x * s ε x) ε) ∧
        (∀ᵐ x ∂μ, ∃ M : ℝ, ∀ ε ∈ Set.Icc (-u) u, |s ε x| ≤ M) ∧
        (∃ g_dom : 𝒳 → ℝ, Integrable g_dom μ ∧
          ∀ᵐ x ∂μ, ∀ ε ∈ Set.Icc (-u) u, |p ε x * s ε x| ≤ g_dom x) ∧
        (∃ g_sq : 𝒳 → ℝ, Integrable g_sq μ ∧
          ∀ᵐ x ∂μ, ∀ ε ∈ Set.Icc (-u) u, p ε x * s ε x ^ 2 ≤ g_sq x)

/-- Definitional equality for `IsSmoothSubmodel`. -/
theorem isSmoothSubmodel_def (μ : Measure 𝒳) (P_path : ℝ → Measure 𝒳) (P : Measure 𝒳)
    (s : ℝ → 𝒳 → ℝ) :
    IsSmoothSubmodel μ P_path P s =
      (P_path 0 = P ∧
        ∃ u : ℝ, 0 < u ∧
          (∀ ε ∈ Set.Icc (-u) u, IsProbabilityMeasure (P_path ε) ∧ P_path ε ≪ μ) ∧
          ∃ p : ℝ → 𝒳 → ℝ,
            (∀ ε ∈ Set.Icc (-u) u,
              (∀ x, 0 ≤ p ε x) ∧ ∀ᵐ x ∂μ, ((P_path ε).rnDeriv μ x).toReal = p ε x) ∧
            (∀ᵐ x ∂μ, ∀ ε ∈ Set.Icc (-u) u, HasDerivAt (fun t ↦ p t x) (p ε x * s ε x) ε) ∧
            (∀ᵐ x ∂μ, ∃ M : ℝ, ∀ ε ∈ Set.Icc (-u) u, |s ε x| ≤ M) ∧
            (∃ g_dom : 𝒳 → ℝ, Integrable g_dom μ ∧
              ∀ᵐ x ∂μ, ∀ ε ∈ Set.Icc (-u) u, |p ε x * s ε x| ≤ g_dom x) ∧
            (∃ g_sq : 𝒳 → ℝ, Integrable g_sq μ ∧
              ∀ᵐ x ∂μ, ∀ ε ∈ Set.Icc (-u) u, p ε x * s ε x ^ 2 ≤ g_sq x)) := by
  rfl

/-- Unfolding equivalence for `IsSmoothSubmodel`. -/
theorem isSmoothSubmodel_iff {μ : Measure 𝒳} {P_path : ℝ → Measure 𝒳} {P : Measure 𝒳}
    {s : ℝ → 𝒳 → ℝ} :
    IsSmoothSubmodel μ P_path P s ↔
      P_path 0 = P ∧
        ∃ u : ℝ, 0 < u ∧
          (∀ ε ∈ Set.Icc (-u) u, IsProbabilityMeasure (P_path ε) ∧ P_path ε ≪ μ) ∧
          ∃ p : ℝ → 𝒳 → ℝ,
            (∀ ε ∈ Set.Icc (-u) u,
              (∀ x, 0 ≤ p ε x) ∧ ∀ᵐ x ∂μ, ((P_path ε).rnDeriv μ x).toReal = p ε x) ∧
            (∀ᵐ x ∂μ, ∀ ε ∈ Set.Icc (-u) u, HasDerivAt (fun t ↦ p t x) (p ε x * s ε x) ε) ∧
            (∀ᵐ x ∂μ, ∃ M : ℝ, ∀ ε ∈ Set.Icc (-u) u, |s ε x| ≤ M) ∧
            (∃ g_dom : 𝒳 → ℝ, Integrable g_dom μ ∧
              ∀ᵐ x ∂μ, ∀ ε ∈ Set.Icc (-u) u, |p ε x * s ε x| ≤ g_dom x) ∧
            (∃ g_sq : 𝒳 → ℝ, Integrable g_sq μ ∧
              ∀ᵐ x ∂μ, ∀ ε ∈ Set.Icc (-u) u, p ε x * s ε x ^ 2 ≤ g_sq x) := by
  rfl

/-- A smooth parametric submodel passing through `P` that eventually lies inside a statistical
model `M` near `0`. -/
def InModelSmoothSubmodel (M : Set (Measure 𝒳)) (μ : Measure 𝒳) (P_path : ℝ → Measure 𝒳)
    (P : Measure 𝒳) (s : ℝ → 𝒳 → ℝ) : Prop :=
  (∀ᶠ ε in 𝓝 0, P_path ε ∈ M) ∧ IsSmoothSubmodel μ P_path P s

/-- Definitional equality for `InModelSmoothSubmodel`. -/
theorem inModelSmoothSubmodel_def (M : Set (Measure 𝒳)) (μ : Measure 𝒳) (P_path : ℝ → Measure 𝒳)
    (P : Measure 𝒳) (s : ℝ → 𝒳 → ℝ) :
    InModelSmoothSubmodel M μ P_path P s =
      ((∀ᶠ ε in 𝓝 0, P_path ε ∈ M) ∧ IsSmoothSubmodel μ P_path P s) := by
  rfl

/-- Unfolding equivalence for `InModelSmoothSubmodel`. -/
theorem inModelSmoothSubmodel_iff {M : Set (Measure 𝒳)} {μ : Measure 𝒳} {P_path : ℝ → Measure 𝒳}
    {P : Measure 𝒳} {s : ℝ → 𝒳 → ℝ} :
    InModelSmoothSubmodel M μ P_path P s ↔
      (∀ᶠ ε in 𝓝 0, P_path ε ∈ M) ∧ IsSmoothSubmodel μ P_path P s := by
  rfl

/-- Monotonicity of `InModelSmoothSubmodel` under enlarging the ambient model `M`. -/
theorem InModelSmoothSubmodel.mono {M M' : Set (Measure 𝒳)} {μ : Measure 𝒳}
    {P_path : ℝ → Measure 𝒳} {P : Measure 𝒳} {s : ℝ → 𝒳 → ℝ}
    (h : InModelSmoothSubmodel M μ P_path P s) (hsub : M ⊆ M') :
    InModelSmoothSubmodel M' μ P_path P s := by
  rw [inModelSmoothSubmodel_iff] at h ⊢
  exact ⟨h.1.mono fun _ ht ↦ hsub ht, h.2⟩

private lemma exists_hasDerivAt_eq_slope_zero {u ε : ℝ} {f f' : ℝ → ℝ} (hu : 0 < u)
    (hε : ε ∈ Set.Icc (-u) u) (hne : ε ≠ 0)
    (hd : ∀ t ∈ Set.Icc (-u) u, HasDerivAt f (f' t) t) :
    ∃ c ∈ Set.Icc (-u) u, ε⁻¹ * (f ε - f 0) = f' c := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-u) u := ⟨by linarith, by linarith⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : Set.Icc ε 0 ⊆ Set.Icc (-u) u := fun t ht ↦ ⟨le_trans hε.1 ht.1, le_trans ht.2 h0.2⟩
    obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun t ht ↦ (hd t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hd t (hsub (Set.Ioo_subset_Icc_self ht)))
    exact ⟨c, hsub (Set.Ioo_subset_Icc_self hc), by rw [hsl]; field_simp [hne]; ring⟩
  · have hsub : Set.Icc 0 ε ⊆ Set.Icc (-u) u := fun t ht ↦ ⟨le_trans h0.1 ht.1, le_trans ht.2 hε.2⟩
    obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f f' hgt
      (fun t ht ↦ (hd t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hd t (hsub (Set.Ioo_subset_Icc_self ht)))
    exact ⟨c, hsub (Set.Ioo_subset_Icc_self hc), by rw [hsl]; field_simp [hne]; ring⟩

private lemma gronwall_density_dichotomy {u M : ℝ} {f s : ℝ → ℝ} (hu : 0 < u)
    (hf_nn : ∀ t ∈ Set.Icc (-u) u, 0 ≤ f t)
    (hf_deriv : ∀ t ∈ Set.Icc (-u) u, HasDerivAt f (f t * s t) t)
    (hs_bdd : ∀ t ∈ Set.Icc (-u) u, |s t| ≤ M) :
    (f 0 = 0 → ∀ t ∈ Set.Icc (-u) u, f t = 0) ∧
      (0 < f 0 → ∀ t ∈ Set.Icc (-u) u, 0 < f t) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-u) u := ⟨by linarith, by linarith⟩
  have hmul_exp : ∀ c : ℝ, ∀ t ∈ Set.Icc (-u) u,
      HasDerivAt (fun r ↦ f r * Real.exp (c * r)) ((s t + c) * f t * Real.exp (c * t)) t := by
    intro c t ht
    have h_exp : HasDerivAt (fun r : ℝ ↦ Real.exp (c * r)) (Real.exp (c * t) * c) t := by
      have hlin : HasDerivAt (fun r : ℝ ↦ c * r) c t := by
        simpa using (hasDerivAt_id t).const_mul c
      simpa [mul_comm] using hlin.exp
    convert (hf_deriv t ht).mul h_exp using 1; ring
  have hanti : AntitoneOn (fun r ↦ f r * Real.exp (-M * r)) (Set.Icc (-u) u) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (-u) u)
      (fun t ht ↦ (hmul_exp (-M) t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hmul_exp (-M) t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have htm := interior_subset ht
    rw [(hmul_exp (-M) t htm).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith [(abs_le.mp (hs_bdd t htm)).2]) (hf_nn t htm))
      (Real.exp_pos _).le
  have hmono : MonotoneOn (fun r ↦ f r * Real.exp (M * r)) (Set.Icc (-u) u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (-u) u)
      (fun t ht ↦ (hmul_exp M t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hmul_exp M t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have htm := interior_subset ht
    rw [(hmul_exp M t htm).deriv]
    exact mul_nonneg
      (mul_nonneg (by linarith [(abs_le.mp (hs_bdd t htm)).1]) (hf_nn t htm))
      (Real.exp_pos _).le
  refine ⟨fun hf0 t ht ↦ ?_, fun hf0 t ht ↦ ?_⟩
  · rcases le_total 0 t with h0t | ht0
    · have hle := hanti h0 ht h0t; simp only [hf0, zero_mul] at hle
      exact le_antisymm (nonpos_of_mul_nonpos_left hle (Real.exp_pos _)) (hf_nn t ht)
    · have hle := hmono ht h0 ht0; simp only [hf0, zero_mul] at hle
      exact le_antisymm (nonpos_of_mul_nonpos_left hle (Real.exp_pos _)) (hf_nn t ht)
  · rcases le_total 0 t with h0t | ht0
    · have hle := hmono h0 ht h0t; simp only [mul_zero, Real.exp_zero, mul_one] at hle
      exact pos_of_mul_pos_left (lt_of_lt_of_le hf0 hle) (Real.exp_pos _).le
    · have hle := hanti ht h0 ht0; simp only [mul_zero, Real.exp_zero, mul_one] at hle
      exact pos_of_mul_pos_left (lt_of_lt_of_le hf0 hle) (Real.exp_pos _).le

private lemma aestronglyMeasurable_density_mul_score {μ : Measure 𝒳} {P_path : ℝ → Measure 𝒳}
    {s : ℝ → 𝒳 → ℝ} {u : ℝ} {p : ℝ → 𝒳 → ℝ} (hu : 0 < u)
    (hp_ae : ∀ ε ∈ Set.Icc (-u) u, ∀ᵐ x ∂μ, ((P_path ε).rnDeriv μ x).toReal = p ε x)
    (hp_deriv : ∀ᵐ x ∂μ, ∀ ε ∈ Set.Icc (-u) u, HasDerivAt (fun t ↦ p t x) (p ε x * s ε x) ε) :
    AEStronglyMeasurable (fun x ↦ p 0 x * s 0 x) μ := by
  let t : ℕ → ℝ := fun n ↦ u / ((n : ℝ) + 1)
  have ht_mem : ∀ n : ℕ, t n ∈ Set.Icc (-u) u := fun n ↦
    ⟨by have : 0 ≤ t n := div_nonneg hu.le (by positivity); linarith,
      div_le_self hu.le (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have ht_lim : Tendsto t atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (Eventually.of_forall fun n ↦ (div_pos hu (by positivity)).ne')
  have h0 : (0 : ℝ) ∈ Set.Icc (-u) u := ⟨by linarith, by linarith⟩
  have hp_m : ∀ ε ∈ Set.Icc (-u) u, AEStronglyMeasurable (p ε) μ := fun ε hε ↦
    ((Measure.measurable_rnDeriv (P_path ε) μ).ennreal_toReal.aestronglyMeasurable).congr
      (hp_ae ε hε)
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n x ↦ (t n)⁻¹ * (p (t n) x - p 0 x))
    (fun n ↦ ((hp_m (t n) (ht_mem n)).sub (hp_m 0 h0)).const_mul (t n)⁻¹) ?_
  filter_upwards [hp_deriv] with x hx
  simpa [Function.comp_def, smul_eq_mul] using
    (hasDerivAt_iff_tendsto_slope_zero.mp (hx 0 h0)).comp ht_lim

/-- The score at `0` of any smooth parametric submodel lies in $L^2(P)$. -/
theorem IsSmoothSubmodel.memLp_score {μ : Measure 𝒳} [SigmaFinite μ] {P_path : ℝ → Measure 𝒳}
    {P : Measure 𝒳} [IsProbabilityMeasure P] {s : ℝ → 𝒳 → ℝ}
    (h : IsSmoothSubmodel μ P_path P s) : MemLp (s 0) 2 P := by
  obtain ⟨h0, u, hu, hprob, p, hp_ae, hp_deriv, _, _, g_sq, hg_int, hg_bound⟩ :=
    isSmoothSubmodel_iff.mp h
  have h0m : (0 : ℝ) ∈ Set.Icc (-u) u := ⟨by linarith, by linarith⟩
  have hPμ : P ≪ μ := h0 ▸ (hprob 0 h0m).2
  have hp0_ae : ∀ᵐ x ∂μ, (P.rnDeriv μ x).toReal = p 0 x := by simpa [h0] using (hp_ae 0 h0m).2
  have hps_m := aestronglyMeasurable_density_mul_score hu (fun ε hε ↦ (hp_ae ε hε).2) hp_deriv
  have hp0_m : AEStronglyMeasurable (p 0) μ :=
    ((Measure.measurable_rnDeriv P μ).ennreal_toReal.aestronglyMeasurable).congr hp0_ae
  have hs0_m : AEStronglyMeasurable (s 0) P := by
    refine ((hps_m.mono_ac hPμ).div₀ (hp0_m.mono_ac hPμ)).congr ?_
    filter_upwards [hPμ hp0_ae, Measure.rnDeriv_pos hPμ, hPμ (Measure.rnDeriv_lt_top P μ)] with
      x hx hpos hlt
    have hpz : p 0 x ≠ 0 := (hx ▸ ENNReal.toReal_pos hpos.ne' hlt.ne).ne'
    dsimp only [Pi.div_apply]; exact mul_div_cancel_left₀ _ hpz
  have hsq_μ : Integrable (fun x ↦ (P.rnDeriv μ x).toReal * s 0 x ^ 2) μ := by
    refine hg_int.mono' (((hps_m.pow 2).div₀ hp0_m).congr ?_) ?_
    · filter_upwards [hp0_ae] with x hx
      dsimp only [Pi.div_apply, Pi.pow_apply]; rw [hx]
      by_cases hpz : p 0 x = 0 <;> [simp [hpz]; field_simp [hpz]]
    · filter_upwards [hp0_ae, hg_bound] with x hx hgx
      rw [hx, Real.norm_of_nonneg (mul_nonneg ((hp_ae 0 h0m).1 x) (sq_nonneg _))]
      exact hgx 0 h0m
  exact (memLp_two_iff_integrable_sq hs0_m).mpr ((integrable_toReal_rnDeriv_mul_iff hPμ).mp hsq_μ)

/-- Every smooth parametric submodel is differentiable in quadratic mean (DQM) at `P` with score
`s 0` in $L^2(P)$. -/
theorem hasDQMScoreAt_of_isSmoothSubmodel {μ : Measure 𝒳} [SigmaFinite μ]
    {P_path : ℝ → Measure 𝒳} {P : Measure 𝒳} [IsProbabilityMeasure P] {s : ℝ → 𝒳 → ℝ}
    (h : IsSmoothSubmodel μ P_path P s) :
    HasDQMScoreAt P_path P (h.memLp_score.toLp (s 0)) := by
  have h_memLp := h.memLp_score
  let g : Lp ℝ 2 P := h_memLp.toLp (s 0)
  obtain ⟨h0, u, hu, hprob, p, hp_ae, hp_deriv, hs_bdd, _, g_sq, hg_int, hg_bound⟩ :=
    isSmoothSubmodel_iff.mp h
  have h0m : (0 : ℝ) ∈ Set.Icc (-u) u := ⟨by linarith, by linarith⟩
  have hPμ : P ≪ μ := h0 ▸ (hprob 0 h0m).2
  have hIcc : Set.Icc (-u) u ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) hu
  refine ⟨h0, Eventually.mono hIcc fun ε hε ↦ (hprob ε hε).1, ?_⟩
  let Φ : ℝ → 𝒳 → ℝ := fun ε x ↦ ε⁻¹ * (√(p ε x) - √(p 0 x)) - (1 / 2) * s 0 x * √(p 0 x)
  have hg_ae_μ : ∀ᵐ x ∂μ, p 0 x ≠ 0 → g x = s 0 x := by
    filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae μ h_memLp.coeFn_toLp,
      (hp_ae 0 h0m).2] with x hx hp0x hne
    rw [h0] at hp0x
    exact hx fun hz ↦ hne (by rw [← hp0x, hz, ENNReal.toReal_zero])
  have h_rem : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      ε⁻¹ ^ 2 * dqmRemainderSq P (P_path ε) ε g = ∫ x, Φ ε x ^ 2 ∂μ := by
    filter_upwards [nhdsWithin_le_nhds hIcc, self_mem_nhdsWithin] with ε hε hne
    have ht0 : ε ≠ 0 := hne
    have : IsProbabilityMeasure (P_path ε) := (hprob ε hε).1
    rw [dqmRemainderSq_eq_integral_of_ac hPμ (hprob ε hε).2 ε g, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [(hp_ae ε hε).2, (hp_ae 0 h0m).2, hg_ae_μ] with x hpx hp0x hgx
    rw [h0] at hp0x; rw [hpx, hp0x]
    by_cases hpz : p 0 x = 0
    · simp only [Φ, hpz, Real.sqrt_zero, mul_zero, sub_zero]; ring
    · rw [hgx hpz]; dsimp only [Φ]; field_simp [ht0]
  refine (tendsto_congr' h_rem).mpr ?_
  have hp_m : ∀ ε ∈ Set.Icc (-u) u, AEStronglyMeasurable (p ε) μ := fun ε hε ↦
    ((Measure.measurable_rnDeriv (P_path ε) μ).ennreal_toReal.aestronglyMeasurable).congr
      (hp_ae ε hε).2
  have hsqrt_s0 : AEStronglyMeasurable (fun x ↦ s 0 x * √(p 0 x)) μ := by
    refine ((aestronglyMeasurable_density_mul_score hu (fun ε hε ↦ (hp_ae ε hε).2) hp_deriv).div₀
      (Real.continuous_sqrt.comp_aestronglyMeasurable (hp_m 0 h0m))).congr (ae_of_all _ fun x ↦ ?_)
    have hnn := (hp_ae 0 h0m).1 x
    dsimp only [Pi.div_apply]
    by_cases hpz : p 0 x = 0
    · simp [hpz]
    · rw [div_eq_iff (Real.sqrt_pos.mpr (lt_of_le_of_ne hnn (Ne.symm hpz))).ne']
      calc p 0 x * s 0 x = √(p 0 x) * √(p 0 x) * s 0 x := by rw [Real.mul_self_sqrt hnn]
        _ = s 0 x * √(p 0 x) * √(p 0 x) := by ring
  have hF_m : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), AEStronglyMeasurable (fun x ↦ Φ ε x ^ 2) μ := by
    filter_upwards [nhdsWithin_le_nhds hIcc] with ε hε
    exact ((((Real.continuous_sqrt.comp_aestronglyMeasurable (hp_m ε hε)).sub
      (Real.continuous_sqrt.comp_aestronglyMeasurable (hp_m 0 h0m))).const_mul ε⁻¹).sub
      (hsqrt_s0.const_mul (1 / 2))).pow 2 |>.congr (ae_of_all _ fun x ↦ by dsimp [Φ]; ring)
  have h_dom : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ᵐ x ∂μ, ‖Φ ε x ^ 2‖ ≤ g_sq x := by
    filter_upwards [nhdsWithin_le_nhds hIcc, self_mem_nhdsWithin] with ε hε hne
    filter_upwards [hp_deriv, hs_bdd, hg_bound] with x hx_d ⟨M, hM⟩ hx_sq
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hdich := gronwall_density_dichotomy hu (fun t ht ↦ (hp_ae t ht).1 x) hx_d hM
    rcases eq_or_lt_of_le ((hp_ae 0 h0m).1 x) with hp0z | hp0pos
    · have h0z : p 0 x = 0 := hp0z.symm
      rw [show Φ ε x = 0 by simp [Φ, h0z, hdich.1 h0z ε hε], zero_pow two_ne_zero]
      exact le_trans (mul_nonneg ((hp_ae 0 h0m).1 x) (sq_nonneg _)) (hx_sq 0 h0m)
    · have hsq_d : ∀ t ∈ Set.Icc (-u) u,
          HasDerivAt (fun r ↦ √(p r x)) ((1 / 2) * s t x * √(p t x)) t := fun t ht ↦ by
        have hp := hdich.2 hp0pos t ht
        convert (hx_d t ht).sqrt hp.ne' using 1
        have hsq : √(p t x) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
        field_simp [hsq]; rw [Real.sq_sqrt hp.le]
      obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope_zero hu hε hne hsq_d
      rw [show Φ ε x = (1 / 2) * s c x * √(p c x) - (1 / 2) * s 0 x * √(p 0 x) by
        dsimp [Φ]; rw [hceq]]
      have ha2 : ((1 / 2) * s c x * √(p c x)) ^ 2 = (1 / 4) * (p c x * s c x ^ 2) := by
        calc _ = (1 / 4) * s c x ^ 2 * √(p c x) ^ 2 := by ring
          _ = _ := by rw [Real.sq_sqrt ((hp_ae c hc).1 x)]; ring
      have hb2 : ((1 / 2) * s 0 x * √(p 0 x)) ^ 2 = (1 / 4) * (p 0 x * s 0 x ^ 2) := by
        calc _ = (1 / 4) * s 0 x ^ 2 * √(p 0 x) ^ 2 := by ring
          _ = _ := by rw [Real.sq_sqrt ((hp_ae 0 h0m).1 x)]; ring
      nlinarith [sq_nonneg ((1 / 2) * s c x * √(p c x) + (1 / 2) * s 0 x * √(p 0 x)),
        ha2, hb2, hx_sq c hc, hx_sq 0 h0m]
  have h_pt : ∀ᵐ x ∂μ, Tendsto (fun ε ↦ Φ ε x ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    filter_upwards [hp_deriv, hs_bdd] with x hx_d ⟨M, hM⟩
    have hdich := gronwall_density_dichotomy hu (fun t ht ↦ (hp_ae t ht).1 x) hx_d hM
    rcases eq_or_lt_of_le ((hp_ae 0 h0m).1 x) with hp0z | hp0pos
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds hIcc] with ε hε
      simp [Φ, hp0z.symm, hdich.1 hp0z.symm ε hε]
    · have hsq_d0 : HasDerivAt (fun r ↦ √(p r x)) ((1 / 2) * s 0 x * √(p 0 x)) 0 := by
        convert (hx_d 0 h0m).sqrt hp0pos.ne' using 1
        have hsq : √(p 0 x) ≠ 0 := (Real.sqrt_pos.mpr hp0pos).ne'
        field_simp [hsq]; rw [Real.sq_sqrt hp0pos.le]
      have hΦ : Tendsto (fun ε ↦ Φ ε x) (𝓝[≠] 0) (𝓝 0) := by
        simpa [Φ, smul_eq_mul, sub_self] using
          (hasDerivAt_iff_tendsto_slope_zero.mp hsq_d0).sub
            (tendsto_const_nhds (x := (1 / 2) * s 0 x * √(p 0 x)))
      simpa using hΦ.pow 2
  simpa using tendsto_integral_filter_of_dominated_convergence g_sq hF_m h_dom hg_int h_pt

/-- The score at `0` of any smooth parametric submodel has zero mean under `P`. -/
theorem IsSmoothSubmodel.integral_score_eq_zero {μ : Measure 𝒳} [SigmaFinite μ]
    {P_path : ℝ → Measure 𝒳} {P : Measure 𝒳} [IsProbabilityMeasure P] {s : ℝ → 𝒳 → ℝ}
    (h : IsSmoothSubmodel μ P_path P s) : ∫ x, s 0 x ∂P = 0 := by
  have hdqm := (hasDQMScoreAt_of_isSmoothSubmodel h).integral_eq_zero
  rwa [integral_congr_ae h.memLp_score.coeFn_toLp] at hdqm

/-- A smooth parametric submodel eventually inside `M` satisfies `HasModelDQMScoreAt`. -/
theorem hasModelDQMScoreAt_of_inModelSmoothSubmodel {M : Set (Measure 𝒳)} {μ : Measure 𝒳}
    [SigmaFinite μ] {P_path : ℝ → Measure 𝒳} {P : Measure 𝒳} [IsProbabilityMeasure P]
    {s : ℝ → 𝒳 → ℝ} (h : InModelSmoothSubmodel M μ P_path P s) :
    HasModelDQMScoreAt M P_path P ((inModelSmoothSubmodel_iff.mp h).2.memLp_score.toLp (s 0)) :=
  ⟨(inModelSmoothSubmodel_iff.mp h).1,
    hasDQMScoreAt_of_isSmoothSubmodel (inModelSmoothSubmodel_iff.mp h).2⟩

/-- The score at `0` of any smooth parametric submodel eventually inside `M` belongs to the
semiparametric tangent space `semiparametricTangentSpace M P`. -/
theorem mem_semiparametricTangentSpace_of_inModelSmoothSubmodel {M : Set (Measure 𝒳)}
    {μ : Measure 𝒳} [SigmaFinite μ] {P_path : ℝ → Measure 𝒳} {P : Measure 𝒳}
    [IsProbabilityMeasure P] {s : ℝ → 𝒳 → ℝ} (h : InModelSmoothSubmodel M μ P_path P s) :
    (inModelSmoothSubmodel_iff.mp h).2.memLp_score.toLp (s 0) ∈ semiparametricTangentSpace M P :=
  mem_semiparametricTangentSpace_of_mem_tangentSet
    (hasModelDQMScoreAt_of_inModelSmoothSubmodel h).mem_tangentSet

end SmoothSubmodel

section LocallySaturated

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

private noncomputable def smoothTiltFn (w : ℝ) : ℝ := 1 + w / (1 + w ^ 2)

private noncomputable def smoothTiltFnDeriv (w : ℝ) : ℝ := (1 - w ^ 2) / (1 + w ^ 2) ^ 2

private lemma smoothTiltFn_bounds (w : ℝ) : 1 / 2 ≤ smoothTiltFn w ∧ smoothTiltFn w ≤ 3 / 2 := by
  have hden : 0 < 1 + w ^ 2 := by positivity
  rw [smoothTiltFn]
  exact ⟨by rw [← sub_nonneg, show 1 + w / (1 + w ^ 2) - 1 / 2 =
      (1 + w) ^ 2 / (2 * (1 + w ^ 2)) by field_simp; ring]; positivity,
    by rw [← sub_nonneg, show 3 / 2 - (1 + w / (1 + w ^ 2)) =
      (1 - w) ^ 2 / (2 * (1 + w ^ 2)) by field_simp; ring]; positivity⟩

private lemma hasDerivAt_smoothTiltFn (w : ℝ) :
    HasDerivAt smoothTiltFn (smoothTiltFnDeriv w) w := by
  have hden : 1 + w ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun r : ℝ ↦ 1 + r ^ 2) (2 * w) w := by
    simpa using (hasDerivAt_pow 2 w).const_add (1 : ℝ)
  have h2 := ((hasDerivAt_id w).div h1 hden).const_add (1 : ℝ)
  have hfun : smoothTiltFn = fun x ↦ 1 + x / (1 + x ^ 2) := rfl
  rw [hfun]
  convert h2 using 1
  · rfl
  · change (1 - w ^ 2) / (1 + w ^ 2) ^ 2 = (1 * (1 + w ^ 2) - w * (2 * w)) / (1 + w ^ 2) ^ 2
    field_simp [hden]; ring

private lemma abs_smoothTiltFnDeriv_le_one (w : ℝ) : |smoothTiltFnDeriv w| ≤ 1 := by
  have hden : 0 < (1 + w ^ 2) ^ 2 := by positivity
  rw [smoothTiltFnDeriv, abs_div, abs_of_pos hden, div_le_one hden, abs_le]
  constructor <;> nlinarith [sq_nonneg w]

/-- Every zero-mean square-integrable function `g ∈ zeroMeanL2 P` is realized as the score at `0`
of a smooth rational-tilted parametric submodel dominated by `P`. -/
theorem exists_isSmoothSubmodel_of_mem_zeroMeanL2 {P : Measure 𝒳} [IsProbabilityMeasure P]
    {g : Lp ℝ 2 P} (hg : g ∈ zeroMeanL2 P) :
    ∃ (P_path : ℝ → Measure 𝒳) (s : ℝ → 𝒳 → ℝ),
      IsSmoothSubmodel P P_path P s ∧ s 0 = g := by
  have hg0 : ∫ x, g x ∂P = 0 := mem_zeroMeanL2_iff.mp hg
  have hg_meas : Measurable (g : 𝒳 → ℝ) := g.1.measurable
  have hg_int : Integrable (fun x ↦ |g x|) P := ((Lp.memLp g).integrable one_le_two).abs
  have hg2_int : Integrable (fun x ↦ g x ^ 2) P := (Lp.memLp g).integrable_sq
  let ψ : ℝ → 𝒳 → ℝ := fun t x ↦ smoothTiltFn (t * g x)
  let ψ' : ℝ → 𝒳 → ℝ := fun t x ↦ smoothTiltFnDeriv (t * g x) * g x
  have hψ_m : ∀ t : ℝ, Measurable (ψ t) := fun t ↦ by
    change Measurable (fun x ↦ 1 + (t * g x) / (1 + (t * g x) ^ 2)); fun_prop
  have hψ'_m : ∀ t : ℝ, Measurable (ψ' t) := fun t ↦ by
    change Measurable (fun x ↦ ((1 - (t * g x) ^ 2) / (1 + (t * g x) ^ 2) ^ 2) * g x); fun_prop
  have hψ_int : ∀ t : ℝ, Integrable (ψ t) P := fun t ↦
    (integrable_const (3 / 2 : ℝ)).mono' (hψ_m t).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (by linarith [(smoothTiltFn_bounds (t * g x)).1])]
        exact (smoothTiltFn_bounds (t * g x)).2)
  have hψ_d : ∀ t x, HasDerivAt (fun r ↦ ψ r x) (ψ' t x) t := fun t x ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ r * g x) (g x) t := by
      simpa using (hasDerivAt_id t).mul_const (g x)
    have hcomp : HasDerivAt (smoothTiltFn ∘ fun r : ℝ ↦ r * g x)
        (smoothTiltFnDeriv (t * g x) * g x) t :=
      (hasDerivAt_smoothTiltFn (t * g x)).comp t h1
    exact hcomp
  have hψ'_b : ∀ t x, ‖ψ' t x‖ ≤ |g x| := fun t x ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_right (abs_smoothTiltFnDeriv_le_one _) (abs_nonneg _)).trans_eq
      (one_mul _)
  let c : ℝ → ℝ := fun t ↦ ∫ x, ψ t x ∂P
  let c' : ℝ → ℝ := fun t ↦ ∫ x, ψ' t x ∂P
  have hc_b : ∀ t : ℝ, 1 / 2 ≤ c t ∧ c t ≤ 3 / 2 := fun t ↦
    ⟨(by simp [probReal_univ] : (1 / 2 : ℝ) = ∫ _ : 𝒳, (1 / 2 : ℝ) ∂P).trans_le
        (integral_mono (integrable_const _) (hψ_int t) fun x ↦ (smoothTiltFn_bounds _).1),
      (integral_mono (hψ_int t) (integrable_const _) fun x ↦ (smoothTiltFn_bounds _).2).trans_eq
        (by simp [probReal_univ])⟩
  have hc0 : c 0 = 1 := by simp [c, ψ, smoothTiltFn, probReal_univ]
  have hc'0 : c' 0 = 0 := by simpa [c', ψ', smoothTiltFnDeriv] using hg0
  have hc_d : ∀ t : ℝ, HasDerivAt c (c' t) t := fun t ↦
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t zero_lt_one)
      (Eventually.of_forall fun r ↦ (hψ_m r).aestronglyMeasurable) (hψ_int t)
      (hψ'_m t).aestronglyMeasurable (ae_of_all _ fun x r _ ↦ hψ'_b r x) hg_int
      (ae_of_all _ fun x r _ ↦ hψ_d r x)).2
  let K := ∫ y, |g y| ∂P
  have hK_nn : 0 ≤ K := integral_nonneg fun y ↦ abs_nonneg (g y)
  have hc'_b : ∀ t : ℝ, |c' t| ≤ K := fun t ↦ by
    rw [← Real.norm_eq_abs]
    have hi : Integrable (ψ' t) P := hg_int.mono' (hψ'_m t).aestronglyMeasurable
      (ae_of_all _ (hψ'_b t))
    exact (norm_integral_le_integral_norm _).trans (integral_mono hi.norm hg_int (hψ'_b t))
  let ρ : ℝ → 𝒳 → ℝ := fun t x ↦ (c t)⁻¹ * ψ t x
  let s : ℝ → 𝒳 → ℝ := fun t x ↦ ψ' t x / ψ t x - c' t / c t
  let P_path : ℝ → Measure 𝒳 := fun t ↦ P.withDensity fun x ↦ ENNReal.ofReal (ρ t x)
  have hρ_m : ∀ t, Measurable (ρ t) := fun t ↦ measurable_const.mul (hψ_m t)
  have hρ_nn : ∀ t x, 0 ≤ ρ t x := fun t x ↦
    mul_nonneg (inv_nonneg.mpr (by linarith [(hc_b t).1]))
      (by linarith [(smoothTiltFn_bounds (t * g x)).1])
  have hρ_le3 : ∀ t x, ρ t x ≤ 3 := fun t x ↦ by
    have h1 : (c t)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith [(hc_b t).1]) (by norm_num)]; linarith [(hc_b t).1]
    have := (smoothTiltFn_bounds (t * g x)).2
    have : 0 ≤ (c t)⁻¹ := inv_nonneg.mpr (by linarith [(hc_b t).1])
    dsimp only [ρ]; nlinarith
  have hs_le : ∀ t x, |s t x| ≤ 2 * |g x| + 2 * K := fun t x ↦ by
    have hψp : 0 < ψ t x := by linarith [(smoothTiltFn_bounds (t * g x)).1]
    have hcp : 0 < c t := by linarith [(hc_b t).1]
    have h1 : |ψ' t x / ψ t x| ≤ 2 * |g x| := by
      rw [abs_div, abs_of_pos hψp, div_le_iff₀ hψp]
      have hb := hψ'_b t x; rw [Real.norm_eq_abs] at hb
      nlinarith [(smoothTiltFn_bounds (t * g x)).1, abs_nonneg (g x)]
    have h2 : |c' t / c t| ≤ 2 * K := by
      rw [abs_div, abs_of_pos hcp, div_le_iff₀ hcp]
      nlinarith [hc'_b t, (hc_b t).1]
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hpath0 : P_path 0 = P := by
    have h1 : (fun x ↦ ENNReal.ofReal (ρ 0 x)) = 1 := by ext x; simp [ρ, hc0, ψ, smoothTiltFn]
    dsimp only [P_path]; rw [h1, withDensity_one]
  refine ⟨P_path, s, isSmoothSubmodel_iff.mpr ⟨hpath0, 1, zero_lt_one, ?_, ρ, ?_, ?_,
    ae_of_all _ fun x ↦ ⟨2 * |g x| + 2 * K, fun t _ ↦ hs_le t x⟩, ?_, ?_⟩,
    by ext x; simp [s, ψ, ψ', smoothTiltFn, smoothTiltFnDeriv, hc0, hc'0]⟩
  · intro t _
    refine ⟨⟨?_⟩, withDensity_absolutelyContinuous _ _⟩
    have hc_ne : c t ≠ 0 := by linarith [(hc_b t).1]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ((hψ_int t).const_mul (c t)⁻¹)
        (ae_of_all _ (hρ_nn t)), integral_const_mul, inv_mul_cancel₀ hc_ne, ENNReal.ofReal_one]
  · intro t _
    refine ⟨hρ_nn t, ?_⟩
    filter_upwards [Measure.rnDeriv_withDensity P (hρ_m t).ennreal_ofReal] with x hx
    dsimp only [P_path]; rw [hx, ENNReal.toReal_ofReal (hρ_nn t x)]
  · refine ae_of_all _ fun x t _ ↦ ?_
    have hc_ne : c t ≠ 0 := by linarith [(hc_b t).1]
    have hψ_ne : ψ t x ≠ 0 := by linarith [(smoothTiltFn_bounds (t * g x)).1]
    have hd := (hψ_d t x).div (hc_d t) hc_ne
    rw [show (fun r ↦ ρ r x) = fun r ↦ ψ r x / c r by ext r; simp [ρ, div_eq_inv_mul]]
    convert hd using 1; dsimp only [ρ, s]; field_simp [hc_ne, hψ_ne]
  · refine ⟨fun x ↦ 3 * (2 * |g x| + 2 * K),
      ((hg_int.const_mul 2).add (integrable_const (2 * K))).const_mul 3,
      ae_of_all _ fun x t _ ↦ ?_⟩
    rw [abs_mul, abs_of_nonneg (hρ_nn t x)]
    exact mul_le_mul (hρ_le3 t x) (hs_le t x) (abs_nonneg _) (by norm_num)
  · refine ⟨fun x ↦ 24 * g x ^ 2 + 24 * K ^ 2,
      (hg2_int.const_mul 24).add (integrable_const (24 * K ^ 2)),
      ae_of_all _ fun x t _ ↦ ?_⟩
    have hs2 : s t x ^ 2 ≤ 8 * g x ^ 2 + 8 * K ^ 2 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hs_le t x) 2
      rw [sq_abs] at hsq; nlinarith [sq_nonneg (|g x| - K), sq_abs (g x)]
    nlinarith [hρ_le3 t x, hρ_nn t x, sq_nonneg (s t x)]

/-- Locally saturated model tangent space theorem: if every smooth submodel through `P` dominated
by `P` eventually lies in `M`, then `semiparametricTangentSpace M P = zeroMeanL2 P`. -/
theorem semiparametricTangentSpace_eq_zeroMeanL2_of_locallySaturated {M : Set (Measure 𝒳)}
    {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hsat : ∀ (P_path : ℝ → Measure 𝒳) (s : ℝ → 𝒳 → ℝ),
      IsSmoothSubmodel P P_path P s → ∀ᶠ ε in 𝓝 0, P_path ε ∈ M) :
    semiparametricTangentSpace M P = zeroMeanL2 P := by
  refine le_antisymm (semiparametricTangentSpace_le_zeroMeanL2 M P) fun g hg ↦ ?_
  obtain ⟨P_path, s, hsmooth, hs0⟩ := exists_isSmoothSubmodel_of_mem_zeroMeanL2 hg
  have hmem := mem_semiparametricTangentSpace_of_inModelSmoothSubmodel
    (inModelSmoothSubmodel_iff.mpr ⟨hsat P_path s hsmooth, hsmooth⟩)
  have heq : hsmooth.memLp_score.toLp (s 0) = g := Lp.ext
    (hsmooth.memLp_score.coeFn_toLp.mono fun x hx ↦ by rw [hx, hs0])
  rwa [heq] at hmem

/-- For a locally saturated statistical model `M` at `P`, every gradient `D` of `ψ` at `P` is
automatically the canonical gradient (efficient influence function) of `ψ` at `P`. -/
theorem isCanonicalGradientAt_of_isGradientAt_of_locallySaturated {I : Type*} [Fintype I]
    {M : Set (Measure 𝒳)} {ψ : Measure 𝒳 → EuclideanSpace ℝ I} {P : Measure 𝒳}
    [IsProbabilityMeasure P] {D : I → Lp ℝ 2 P}
    (hsat : ∀ (P_path : ℝ → Measure 𝒳) (s : ℝ → 𝒳 → ℝ),
      IsSmoothSubmodel P P_path P s → ∀ᶠ ε in 𝓝 0, P_path ε ∈ M)
    (hD : IsGradientAt M ψ P D) :
    IsCanonicalGradientAt M ψ P D :=
  ⟨fun i ↦ by rw [semiparametricTangentSpace_eq_zeroMeanL2_of_locallySaturated hsat]; exact hD.1 i,
    hD.2⟩

end LocallySaturated

section FunctionalDiff

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Dominated-convergence functional differentiation along a smooth parametric submodel: if `f ε`
is uniformly bounded and converges `P`-a.e. to `f 0` as `ε → 0`, then
`ε⁻¹ (∫ f ε d(P_path ε) - ∫ f ε dP) → ∫ s 0 * f 0 dP`. -/
theorem tendsto_submodel_expectation_diff_quot {μ : Measure 𝒳} [SigmaFinite μ]
    {P_path : ℝ → Measure 𝒳} {P : Measure 𝒳} [IsProbabilityMeasure P] {s : ℝ → 𝒳 → ℝ}
    (h : IsSmoothSubmodel μ P_path P s) {f : ℝ → 𝒳 → ℝ}
    (hf_meas : ∀ᶠ ε in 𝓝 0, AEStronglyMeasurable (f ε) P)
    (hf_lim : ∀ᵐ x ∂P, Tendsto (fun ε ↦ f ε x) (𝓝[≠] 0) (𝓝 (f 0 x)))
    (hf_bdd : ∃ M : ℝ, ∀ᶠ ε in 𝓝 0, ∀ᵐ x ∂P, |f ε x| ≤ M) :
    Tendsto (fun ε : ℝ ↦ ε⁻¹ * (∫ x, f ε x ∂(P_path ε) - ∫ x, f ε x ∂P))
      (𝓝[≠] 0) (𝓝 (∫ x, s 0 x * f 0 x ∂P)) := by
  obtain ⟨h0, u, hu, hprob, p, hp_ae, hp_deriv, hs_bdd, ⟨g_dom, hg_int, hg_bound⟩, _⟩ :=
    isSmoothSubmodel_iff.mp h
  obtain ⟨M, hM_ev⟩ := hf_bdd
  have h0m : (0 : ℝ) ∈ Set.Icc (-u) u := ⟨by linarith, by linarith⟩
  have hPμ : P ≪ μ := h0 ▸ (hprob 0 h0m).2
  have hIcc : Set.Icc (-u) u ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) hu
  let M' : ℝ := max M 0
  have h_ac : ∀ ε ∈ Set.Icc (-u) u, P_path ε ≪ P := fun ε hε ↦ by
    have : IsProbabilityMeasure (P_path ε) := (hprob ε hε).1
    refine Measure.AbsolutelyContinuous.mk fun A hAm hPA ↦ ?_
    have hP_int : ∫ x in A, (P.rnDeriv μ x).toReal ∂μ = 0 := by
      rw [Measure.setIntegral_toReal_rnDeriv hPμ A, measureReal_def, hPA, ENNReal.toReal_zero]
    have h_ae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
      ((Measure.integrableOn_toReal_rnDeriv (measure_ne_top P Set.univ)).mono_set
        (Set.subset_univ A))).mp hP_int
    have hA_pε : ∀ᵐ x ∂(μ.restrict A), ((P_path ε).rnDeriv μ x).toReal = 0 := by
      rw [ae_restrict_iff' hAm]
      filter_upwards [(ae_restrict_iff' hAm).mp h_ae, (hp_ae 0 h0m).2, (hp_ae ε hε).2,
        hp_deriv, hs_bdd] with x hx hp0x hpεx hdx ⟨K, hK⟩ hAx
      rw [h0] at hp0x; rw [hpεx]
      exact (gronwall_density_dichotomy hu (fun t ht ↦ (hp_ae t ht).1 x) hdx hK).1
        (hp0x ▸ hx hAx) ε hε
    have hz : (P_path ε).real A = 0 := by
      rw [← Measure.setIntegral_toReal_rnDeriv (hprob ε hε).2 A, integral_congr_ae hA_pε,
        integral_zero]
    rw [measureReal_def] at hz
    exact ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_ne_top _ _)
  let F : ℝ → 𝒳 → ℝ := fun ε x ↦ ε⁻¹ * (p ε x - p 0 x) * f ε x
  have h_pair : ∀ ε ∈ Set.Icc (-u) u, AEStronglyMeasurable (f ε) P →
      (∀ᵐ x ∂P, |f ε x| ≤ M) →
      Integrable (fun x ↦ p ε x * f ε x) μ ∧ Integrable (fun x ↦ p 0 x * f ε x) μ := by
    intro ε hε hfm hfb
    have : IsProbabilityMeasure (P_path ε) := (hprob ε hε).1
    have hfbε : ∀ᵐ x ∂(P_path ε), |f ε x| ≤ M := h_ac ε hε hfb
    have hfP : Integrable (f ε) P := (integrable_const M').mono' hfm
      (hfb.mono fun x hx ↦ by rw [Real.norm_eq_abs]; exact hx.trans (le_max_left M 0))
    have hfε : Integrable (f ε) (P_path ε) := (integrable_const M').mono'
      (hfm.mono_ac (h_ac ε hε))
      (hfbε.mono fun x hx ↦ by rw [Real.norm_eq_abs]; exact hx.trans (le_max_left M 0))
    exact ⟨((integrable_toReal_rnDeriv_mul_iff (hprob ε hε).2).mpr hfε).congr
        ((hp_ae ε hε).2.mono fun x hx ↦ by dsimp only; rw [hx]),
      ((integrable_toReal_rnDeriv_mul_iff hPμ).mpr hfP).congr
        ((hp_ae 0 h0m).2.mono fun x hx ↦ by rw [h0] at hx; dsimp only; rw [hx])⟩
  have h_eq : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      ε⁻¹ * (∫ x, f ε x ∂(P_path ε) - ∫ x, f ε x ∂P) = ∫ x, F ε x ∂μ := by
    filter_upwards [nhdsWithin_le_nhds hIcc, nhdsWithin_le_nhds hf_meas,
      nhdsWithin_le_nhds hM_ev] with ε hε hfm hfb
    have : IsProbabilityMeasure (P_path ε) := (hprob ε hε).1
    obtain ⟨h1, h2⟩ := h_pair ε hε hfm hfb
    have hIε : ∫ x, f ε x ∂(P_path ε) = ∫ x, p ε x * f ε x ∂μ := by
      rw [← integral_toReal_rnDeriv_mul (hprob ε hε).2]
      exact integral_congr_ae ((hp_ae ε hε).2.mono fun x hx ↦ by dsimp only; rw [hx])
    have hI0 : ∫ x, f ε x ∂P = ∫ x, p 0 x * f ε x ∂μ := by
      rw [← integral_toReal_rnDeriv_mul hPμ]
      exact integral_congr_ae ((hp_ae 0 h0m).2.mono fun x hx ↦ by
        rw [h0] at hx; dsimp only; rw [hx])
    rw [hIε, hI0, ← integral_sub h1 h2, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp [F]; ring)
  refine (tendsto_congr' h_eq).mpr ?_
  have hF_m : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), AEStronglyMeasurable (F ε) μ := by
    filter_upwards [nhdsWithin_le_nhds hIcc, nhdsWithin_le_nhds hf_meas,
      nhdsWithin_le_nhds hM_ev] with ε hε hfm hfb
    obtain ⟨h1, h2⟩ := h_pair ε hε hfm hfb
    exact ((h1.sub h2).const_mul ε⁻¹).aestronglyMeasurable.congr
      (ae_of_all _ fun x ↦ by dsimp [F]; ring)
  have h_dom : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ᵐ x ∂μ, ‖F ε x‖ ≤ M' * g_dom x := by
    filter_upwards [nhdsWithin_le_nhds hIcc, nhdsWithin_le_nhds hM_ev,
      self_mem_nhdsWithin] with ε hε hfb hne
    have hfb_μ : ∀ᵐ x ∂μ, p 0 x ≠ 0 → |f ε x| ≤ M := by
      filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae μ hfb, (hp_ae 0 h0m).2] with
        x hx hp0x hpne
      rw [h0] at hp0x; exact hx fun hz ↦ hpne (by rw [← hp0x, hz, ENNReal.toReal_zero])
    filter_upwards [hp_deriv, hs_bdd, hg_bound, hfb_μ] with x hx_d ⟨K, hK⟩ hxg hfx
    rw [Real.norm_eq_abs]
    have hdich := gronwall_density_dichotomy hu (fun t ht ↦ (hp_ae t ht).1 x) hx_d hK
    by_cases hpz : p 0 x = 0
    · simp only [F, hpz, hdich.1 hpz ε hε, sub_self, mul_zero, zero_mul, abs_zero]
      exact mul_nonneg (le_max_right M 0) (le_trans (abs_nonneg _) (hxg 0 h0m))
    · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope_zero hu hε hne hx_d
      dsimp only [F]; rw [hceq, abs_mul, mul_comm M']
      exact mul_le_mul (hxg c hc) ((hfx hpz).trans (le_max_left M 0)) (abs_nonneg _)
        (le_trans (abs_nonneg _) (hxg c hc))
  have h_pt : ∀ᵐ x ∂μ, Tendsto (fun ε ↦ F ε x) (𝓝[≠] 0) (𝓝 (p 0 x * s 0 x * f 0 x)) := by
    have hlim_μ : ∀ᵐ x ∂μ, p 0 x ≠ 0 → Tendsto (fun ε ↦ f ε x) (𝓝[≠] 0) (𝓝 (f 0 x)) := by
      filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae μ hf_lim, (hp_ae 0 h0m).2] with
        x hx hp0x hpne
      rw [h0] at hp0x; exact hx fun hz ↦ hpne (by rw [← hp0x, hz, ENNReal.toReal_zero])
    filter_upwards [hp_deriv, hs_bdd, hlim_μ] with x hx_d ⟨K, hK⟩ hfx
    have hdich := gronwall_density_dichotomy hu (fun t ht ↦ (hp_ae t ht).1 x) hx_d hK
    by_cases hpz : p 0 x = 0
    · simp only [hpz, zero_mul]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds hIcc] with ε hε
      simp [F, hpz, hdich.1 hpz ε hε]
    · simpa [F, smul_eq_mul] using (hasDerivAt_iff_tendsto_slope_zero.mp (hx_d 0 h0m)).mul (hfx hpz)
  have htarget : ∫ x, p 0 x * s 0 x * f 0 x ∂μ = ∫ x, s 0 x * f 0 x ∂P := by
    rw [← integral_toReal_rnDeriv_mul hPμ]
    exact integral_congr_ae ((hp_ae 0 h0m).2.mono fun x hx ↦ by
      rw [h0] at hx; dsimp only; rw [hx, mul_assoc])
  rw [← htarget]
  exact tendsto_integral_filter_of_dominated_convergence (fun x ↦ M' * g_dom x)
    hF_m h_dom (hg_int.const_mul M') h_pt

/-- Derivative of `ε ↦ ∫ x, f ε x ∂(P_path ε)` at `0` along a smooth submodel when `f` has a
`P`-a.e. derivative `f_dot` at `0` with `P`-integrable difference-quotient domination. -/
theorem hasDerivAt_submodel_expectation {μ : Measure 𝒳} [SigmaFinite μ]
    {P_path : ℝ → Measure 𝒳} {P : Measure 𝒳} [IsProbabilityMeasure P] {s : ℝ → 𝒳 → ℝ}
    (h : IsSmoothSubmodel μ P_path P s) {f : ℝ → 𝒳 → ℝ} {f_dot : 𝒳 → ℝ}
    (hf_meas : ∀ᶠ ε in 𝓝 0, AEStronglyMeasurable (f ε) P)
    (hf_deriv : ∀ᵐ x ∂P, HasDerivAt (fun ε ↦ f ε x) (f_dot x) 0)
    (hf_bdd : ∃ M : ℝ, ∀ᶠ ε in 𝓝 0, ∀ᵐ x ∂P, |f ε x| ≤ M)
    (hdiff_dom : ∃ h_dom : 𝒳 → ℝ, Integrable h_dom P ∧
      ∀ᶠ ε in 𝓝[≠] 0, ∀ᵐ x ∂P, |ε⁻¹ * (f ε x - f 0 x)| ≤ h_dom x) :
    HasDerivAt (fun ε ↦ ∫ x, f ε x ∂(P_path ε))
      (∫ x, s 0 x * f 0 x ∂P + ∫ x, f_dot x ∂P) 0 := by
  have h0 := (isSmoothSubmodel_iff.mp h).1
  have h1 := tendsto_submodel_expectation_diff_quot h hf_meas
    (hf_deriv.mono fun x hx ↦ hx.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hf_bdd
  obtain ⟨h_dom, hh_int, hh_dom⟩ := hdiff_dom
  have hf0_m : AEStronglyMeasurable (f 0) P := hf_meas.self_of_nhds
  have hfm_w : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), AEStronglyMeasurable (f ε) P := nhdsWithin_le_nhds hf_meas
  have h2 : Tendsto (fun ε : ℝ ↦ ∫ x, ε⁻¹ * (f ε x - f 0 x) ∂P) (𝓝[≠] 0)
      (𝓝 (∫ x, f_dot x ∂P)) :=
    tendsto_integral_filter_of_dominated_convergence h_dom
      (hfm_w.mono fun ε hfm ↦ (hfm.sub hf0_m).const_mul ε⁻¹)
      (hh_dom.mono fun _ hε ↦ hε.mono fun _ hx ↦ by rwa [Real.norm_eq_abs]) hh_int
      (hf_deriv.mono fun _ hx ↦ by
        simpa [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hx)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  obtain ⟨M, hM_ev⟩ := hf_bdd
  have hf0_i : Integrable (f 0) P := (integrable_const (max M 0)).mono' hf0_m
    (hM_ev.self_of_nhds.mono fun _ hx ↦ by rw [Real.norm_eq_abs]; exact hx.trans (le_max_left _ _))
  refine (h1.add h2).congr' ?_
  filter_upwards [nhdsWithin_le_nhds hf_meas, nhdsWithin_le_nhds hM_ev] with ε hfm hfb
  have hfε_i : Integrable (f ε) P := (integrable_const (max M 0)).mono' hfm
    (hfb.mono fun _ hx ↦ by rw [Real.norm_eq_abs]; exact hx.trans (le_max_left _ _))
  change ε⁻¹ * (∫ x, f ε x ∂(P_path ε) - ∫ x, f ε x ∂P) +
      ∫ x, ε⁻¹ * (f ε x - f 0 x) ∂P =
    ε⁻¹ • (∫ x, f (0 + ε) x ∂(P_path (0 + ε)) - ∫ x, f 0 x ∂(P_path 0))
  rw [integral_const_mul, integral_sub hfε_i hf0_i, h0, smul_eq_mul]
  ring

end FunctionalDiff

section BoundedDiffAlgebra

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The set of parameter-indexed functions `f : ℝ → 𝒳 → ℝ` on `[-u, u]` that are
`P`-a.e. strongly measurable, uniformly bounded in $L^\infty(P)$, and have uniformly bounded
$L^2(P)$ difference quotients `ε⁻¹ (f ε - f 0)` for `ε ≠ 0`. -/
def SubmodelBoundedDiffSet (P : Measure 𝒳) (u : ℝ) : Set (ℝ → 𝒳 → ℝ) :=
  {f : ℝ → 𝒳 → ℝ |
    (∀ ε ∈ Set.Icc (-u) u, AEStronglyMeasurable (f ε) P) ∧
    (∃ C : ℝ, ∀ ε ∈ Set.Icc (-u) u, ∀ᵐ x ∂P, |f ε x| ≤ C) ∧
    (∃ D : ℝ, ∀ ε ∈ Set.Icc (-u) u, ε ≠ 0 →
      Integrable (fun x ↦ (ε⁻¹ * (f ε x - f 0 x)) ^ 2) P ∧
        ∫ x, (ε⁻¹ * (f ε x - f 0 x)) ^ 2 ∂P ≤ D)}

/-- Definitional equality for `SubmodelBoundedDiffSet`. -/
theorem submodelBoundedDiffSet_def (P : Measure 𝒳) (u : ℝ) :
    SubmodelBoundedDiffSet P u =
      {f : ℝ → 𝒳 → ℝ |
        (∀ ε ∈ Set.Icc (-u) u, AEStronglyMeasurable (f ε) P) ∧
        (∃ C : ℝ, ∀ ε ∈ Set.Icc (-u) u, ∀ᵐ x ∂P, |f ε x| ≤ C) ∧
        (∃ D : ℝ, ∀ ε ∈ Set.Icc (-u) u, ε ≠ 0 →
          Integrable (fun x ↦ (ε⁻¹ * (f ε x - f 0 x)) ^ 2) P ∧
            ∫ x, (ε⁻¹ * (f ε x - f 0 x)) ^ 2 ∂P ≤ D)} := by
  rfl

/-- Membership characterization for `SubmodelBoundedDiffSet`. -/
theorem mem_submodelBoundedDiffSet_iff {P : Measure 𝒳} {u : ℝ} {f : ℝ → 𝒳 → ℝ} :
    f ∈ SubmodelBoundedDiffSet P u ↔
      (∀ ε ∈ Set.Icc (-u) u, AEStronglyMeasurable (f ε) P) ∧
      (∃ C : ℝ, ∀ ε ∈ Set.Icc (-u) u, ∀ᵐ x ∂P, |f ε x| ≤ C) ∧
      (∃ D : ℝ, ∀ ε ∈ Set.Icc (-u) u, ε ≠ 0 →
        Integrable (fun x ↦ (ε⁻¹ * (f ε x - f 0 x)) ^ 2) P ∧
          ∫ x, (ε⁻¹ * (f ε x - f 0 x)) ^ 2 ∂P ≤ D) := by
  rfl

/-- The zero family belongs to `SubmodelBoundedDiffSet P u`. -/
theorem SubmodelBoundedDiffSet.zero (P : Measure 𝒳) (u : ℝ) :
    (0 : ℝ → 𝒳 → ℝ) ∈ SubmodelBoundedDiffSet P u :=
  mem_submodelBoundedDiffSet_iff.mpr
    ⟨fun _ _ ↦ aestronglyMeasurable_const, ⟨0, fun _ _ ↦ ae_of_all _ fun _ ↦ by simp⟩,
      ⟨0, fun _ _ _ ↦ ⟨by simp, by simp⟩⟩⟩

/-- Any constant family belongs to `SubmodelBoundedDiffSet P u`. -/
theorem SubmodelBoundedDiffSet.const (P : Measure 𝒳) (u c : ℝ) :
    (fun _ _ ↦ c) ∈ SubmodelBoundedDiffSet P u :=
  mem_submodelBoundedDiffSet_iff.mpr
    ⟨fun _ _ ↦ aestronglyMeasurable_const, ⟨|c|, fun _ _ ↦ ae_of_all _ fun _ ↦ le_rfl⟩,
      ⟨0, fun _ _ _ ↦ ⟨by simp, by simp⟩⟩⟩

/-- `SubmodelBoundedDiffSet P u` is closed under pointwise addition. -/
theorem SubmodelBoundedDiffSet.add {P : Measure 𝒳} {u : ℝ} {f g : ℝ → 𝒳 → ℝ}
    (hf : f ∈ SubmodelBoundedDiffSet P u) (hg : g ∈ SubmodelBoundedDiffSet P u) :
    f + g ∈ SubmodelBoundedDiffSet P u := by
  obtain ⟨hfm, ⟨C₁, hC₁⟩, ⟨D₁, hD₁⟩⟩ := mem_submodelBoundedDiffSet_iff.mp hf
  obtain ⟨hgm, ⟨C₂, hC₂⟩, ⟨D₂, hD₂⟩⟩ := mem_submodelBoundedDiffSet_iff.mp hg
  refine mem_submodelBoundedDiffSet_iff.mpr ⟨fun ε hε ↦ (hfm ε hε).add (hgm ε hε),
    ⟨C₁ + C₂, fun ε hε ↦ (hC₁ ε hε).mp ((hC₂ ε hε).mono fun x h2 h1 ↦
      (abs_add_le _ _).trans (add_le_add h1 h2))⟩,
    ⟨2 * D₁ + 2 * D₂, fun ε hε hne ↦ ?_⟩⟩
  have h0m : (0 : ℝ) ∈ Set.Icc (-u) u := ⟨by linarith [hε.1, hε.2], by linarith [hε.1, hε.2]⟩
  obtain ⟨hi₁, hb₁⟩ := hD₁ ε hε hne
  obtain ⟨hi₂, hb₂⟩ := hD₂ ε hε hne
  have hm : AEStronglyMeasurable (fun x ↦ (ε⁻¹ * ((f + g) ε x - (f + g) 0 x)) ^ 2) P :=
    ((((hfm ε hε).add (hgm ε hε)).sub ((hfm 0 h0m).add (hgm 0 h0m))).const_mul ε⁻¹).pow 2
  have hpt : ∀ x, (ε⁻¹ * ((f + g) ε x - (f + g) 0 x)) ^ 2 ≤
      2 * (ε⁻¹ * (f ε x - f 0 x)) ^ 2 + 2 * (ε⁻¹ * (g ε x - g 0 x)) ^ 2 := fun x ↦ by
    have hs : ε⁻¹ * ((f + g) ε x - (f + g) 0 x) =
        ε⁻¹ * (f ε x - f 0 x) + ε⁻¹ * (g ε x - g 0 x) := by simp only [Pi.add_apply]; ring
    rw [hs]; nlinarith [sq_nonneg (ε⁻¹ * (f ε x - f 0 x) - ε⁻¹ * (g ε x - g 0 x))]
  have hdom : Integrable
      (fun x ↦ 2 * (ε⁻¹ * (f ε x - f 0 x)) ^ 2 + 2 * (ε⁻¹ * (g ε x - g 0 x)) ^ 2) P :=
    (hi₁.const_mul 2).add (hi₂.const_mul 2)
  have hint := hdom.mono' hm
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt x)
  refine ⟨hint, (integral_mono hint hdom hpt).trans ?_⟩
  rw [integral_add (hi₁.const_mul 2) (hi₂.const_mul 2), integral_const_mul, integral_const_mul]
  linarith

/-- `SubmodelBoundedDiffSet P u` is closed under real scalar multiplication. -/
theorem SubmodelBoundedDiffSet.smul {P : Measure 𝒳} {u : ℝ} {f : ℝ → 𝒳 → ℝ}
    (c : ℝ) (hf : f ∈ SubmodelBoundedDiffSet P u) :
    c • f ∈ SubmodelBoundedDiffSet P u := by
  obtain ⟨hfm, ⟨C, hC⟩, ⟨D, hD⟩⟩ := mem_submodelBoundedDiffSet_iff.mp hf
  refine mem_submodelBoundedDiffSet_iff.mpr ⟨fun ε hε ↦ (hfm ε hε).const_mul c,
    ⟨|c| * max C 0, fun ε hε ↦ (hC ε hε).mono fun x hx ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hx.trans (le_max_left C 0)) (abs_nonneg c)⟩,
    ⟨c ^ 2 * D, fun ε hε hne ↦ ?_⟩⟩
  obtain ⟨hi, hb⟩ := hD ε hε hne
  have heq : (fun x ↦ (ε⁻¹ * ((c • f) ε x - (c • f) 0 x)) ^ 2) =
      fun x ↦ c ^ 2 * (ε⁻¹ * (f ε x - f 0 x)) ^ 2 := by
    ext x; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [heq]
  exact ⟨hi.const_mul (c ^ 2), by
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hb (sq_nonneg c)⟩

/-- `SubmodelBoundedDiffSet P u` is closed under finite sums. -/
theorem SubmodelBoundedDiffSet.sum {ι : Type*} {P : Measure 𝒳} {u : ℝ} (s : Finset ι)
    {F : ι → ℝ → 𝒳 → ℝ} (hF : ∀ i ∈ s, F i ∈ SubmodelBoundedDiffSet P u) :
    (∑ i ∈ s, F i) ∈ SubmodelBoundedDiffSet P u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SubmodelBoundedDiffSet.zero P u
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact SubmodelBoundedDiffSet.add (hF a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- `SubmodelBoundedDiffSet P u` is closed under pointwise multiplication. -/
theorem SubmodelBoundedDiffSet.mul {P : Measure 𝒳} {u : ℝ} {f g : ℝ → 𝒳 → ℝ}
    (hf : f ∈ SubmodelBoundedDiffSet P u) (hg : g ∈ SubmodelBoundedDiffSet P u) :
    f * g ∈ SubmodelBoundedDiffSet P u := by
  obtain ⟨hfm, ⟨C₁, hC₁⟩, ⟨D₁, hD₁⟩⟩ := mem_submodelBoundedDiffSet_iff.mp hf
  obtain ⟨hgm, ⟨C₂, hC₂⟩, ⟨D₂, hD₂⟩⟩ := mem_submodelBoundedDiffSet_iff.mp hg
  let K₁ := max C₁ 0
  let K₂ := max C₂ 0
  refine mem_submodelBoundedDiffSet_iff.mpr ⟨fun ε hε ↦ (hfm ε hε).mul (hgm ε hε),
    ⟨K₁ * K₂, fun ε hε ↦ (hC₁ ε hε).mp ((hC₂ ε hε).mono fun x h2 h1 ↦ by
      simp only [Pi.mul_apply, abs_mul]
      exact mul_le_mul (h1.trans (le_max_left C₁ 0)) (h2.trans (le_max_left C₂ 0))
        (abs_nonneg _) (le_max_right C₁ 0))⟩,
    ⟨2 * K₂ ^ 2 * D₁ + 2 * K₁ ^ 2 * D₂, fun ε hε hne ↦ ?_⟩⟩
  have h0m : (0 : ℝ) ∈ Set.Icc (-u) u := ⟨by linarith [hε.1, hε.2], by linarith [hε.1, hε.2]⟩
  obtain ⟨hi₁, hb₁⟩ := hD₁ ε hε hne
  obtain ⟨hi₂, hb₂⟩ := hD₂ ε hε hne
  have hm : AEStronglyMeasurable (fun x ↦ (ε⁻¹ * ((f * g) ε x - (f * g) 0 x)) ^ 2) P :=
    ((((hfm ε hε).mul (hgm ε hε)).sub ((hfm 0 h0m).mul (hgm 0 h0m))).const_mul ε⁻¹).pow 2
  have hpt : ∀ᵐ x ∂P, (ε⁻¹ * ((f * g) ε x - (f * g) 0 x)) ^ 2 ≤
      2 * K₂ ^ 2 * (ε⁻¹ * (f ε x - f 0 x)) ^ 2 + 2 * K₁ ^ 2 * (ε⁻¹ * (g ε x - g 0 x)) ^ 2 := by
    filter_upwards [hC₁ 0 h0m, hC₂ ε hε] with x h1 h2
    have hs : ε⁻¹ * ((f * g) ε x - (f * g) 0 x) =
        g ε x * (ε⁻¹ * (f ε x - f 0 x)) + f 0 x * (ε⁻¹ * (g ε x - g 0 x)) := by
      simp only [Pi.mul_apply]; ring
    rw [hs]
    have hg2 : g ε x ^ 2 ≤ K₂ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h2.trans (le_max_left _ _)) 2
    have hf2 : f 0 x ^ 2 ≤ K₁ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans (le_max_left _ _)) 2
    nlinarith [sq_nonneg (g ε x * (ε⁻¹ * (f ε x - f 0 x)) - f 0 x * (ε⁻¹ * (g ε x - g 0 x))),
      mul_le_mul_of_nonneg_right hg2 (sq_nonneg (ε⁻¹ * (f ε x - f 0 x))),
      mul_le_mul_of_nonneg_right hf2 (sq_nonneg (ε⁻¹ * (g ε x - g 0 x)))]
  have hdom : Integrable (fun x ↦
      2 * K₂ ^ 2 * (ε⁻¹ * (f ε x - f 0 x)) ^ 2 + 2 * K₁ ^ 2 * (ε⁻¹ * (g ε x - g 0 x)) ^ 2) P :=
    (hi₁.const_mul (2 * K₂ ^ 2)).add (hi₂.const_mul (2 * K₁ ^ 2))
  have hint := hdom.mono' hm
    (hpt.mono fun _ hx ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx)
  refine ⟨hint, (integral_mono_ae hint hdom hpt).trans ?_⟩
  rw [integral_add (hi₁.const_mul _) (hi₂.const_mul _), integral_const_mul, integral_const_mul]
  linarith [mul_le_mul_of_nonneg_left hb₁ (by positivity : 0 ≤ 2 * K₂ ^ 2),
    mul_le_mul_of_nonneg_left hb₂ (by positivity : 0 ≤ 2 * K₁ ^ 2)]

/-- Any element of `SubmodelBoundedDiffSet P u` with `0 < u` converges to `f 0` in $L^2(P)$ as
`ε → 0`. -/
theorem SubmodelBoundedDiffSet.tendsto_l2_sq {P : Measure 𝒳} {u : ℝ} (hu : 0 < u)
    {f : ℝ → 𝒳 → ℝ} (hf : f ∈ SubmodelBoundedDiffSet P u) :
    Tendsto (fun ε : ℝ ↦ ∫ x, (f ε x - f 0 x) ^ 2 ∂P) (𝓝 0) (𝓝 0) := by
  obtain ⟨_, _, ⟨D, hD⟩⟩ := mem_submodelBoundedDiffSet_iff.mp hf
  refine squeeze_zero' (g := fun ε : ℝ ↦ ε ^ 2 * max D 0)
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_ ?_
  · filter_upwards [Icc_mem_nhds (by linarith : -u < 0) hu] with ε hε
    rcases eq_or_ne ε 0 with rfl | hne
    · simp
    · have heq : (fun x ↦ (f ε x - f 0 x) ^ 2) = fun x ↦ ε ^ 2 * (ε⁻¹ * (f ε x - f 0 x)) ^ 2 := by
        ext x; field_simp [hne]
      rw [heq, integral_const_mul]
      exact mul_le_mul_of_nonneg_left ((hD ε hε hne).2.trans (le_max_left D 0)) (sq_nonneg ε)
  · simpa using ((continuous_pow 2).tendsto 0).mul_const (max D 0)

/-- Along any sequence `ε : ℕ → ℝ` in `[-u, u]` with `∑ (ε n)^2 < ∞`, any family in
`SubmodelBoundedDiffSet P u` converges `P`-a.e. to `f 0`. -/
theorem SubmodelBoundedDiffSet.tendsto_ae {P : Measure 𝒳} {u : ℝ} {f : ℝ → 𝒳 → ℝ}
    (hf : f ∈ SubmodelBoundedDiffSet P u) {ε : ℕ → ℝ}
    (hε_mem : ∀ n, ε n ∈ Set.Icc (-u) u) (hε_sq : Summable fun n ↦ ε n ^ 2) :
    ∀ᵐ x ∂P, Tendsto (fun n ↦ f (ε n) x) atTop (𝓝 (f 0 x)) := by
  obtain ⟨hfm, _, ⟨D, hD⟩⟩ := mem_submodelBoundedDiffSet_iff.mp hf
  let D' := max D 0
  have h0m : (0 : ℝ) ∈ Set.Icc (-u) u :=
    ⟨by linarith [(hε_mem 0).1, (hε_mem 0).2], by linarith [(hε_mem 0).1, (hε_mem 0).2]⟩
  have hterm : ∀ n, ∫⁻ x, ENNReal.ofReal ((f (ε n) x - f 0 x) ^ 2) ∂P ≤
      ENNReal.ofReal (ε n ^ 2 * D') := fun n ↦ by
    rcases eq_or_ne (ε n) 0 with h0 | hne
    · simp [h0]
    · obtain ⟨hi, hb⟩ := hD (ε n) (hε_mem n) hne
      have heq : (fun x ↦ (f (ε n) x - f 0 x) ^ 2) =
          fun x ↦ ε n ^ 2 * ((ε n)⁻¹ * (f (ε n) x - f 0 x)) ^ 2 := by ext x; field_simp [hne]
      rw [← ofReal_integral_eq_lintegral_ofReal (heq ▸ hi.const_mul (ε n ^ 2))
        (ae_of_all _ fun _ ↦ sq_nonneg _), heq, integral_const_mul]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hb.trans (le_max_left D 0)) (sq_nonneg _))
  have hae_m : ∀ n, AEMeasurable (fun x ↦ ENNReal.ofReal ((f (ε n) x - f 0 x) ^ 2)) P := fun n ↦
    (((hfm (ε n) (hε_mem n)).sub (hfm 0 h0m)).pow 2).aemeasurable.ennreal_ofReal
  have hsum_fin : ∫⁻ x, ∑' n, ENNReal.ofReal ((f (ε n) x - f 0 x) ^ 2) ∂P < ⊤ := by
    rw [lintegral_tsum hae_m]
    calc ∑' n, ∫⁻ x, ENNReal.ofReal ((f (ε n) x - f 0 x) ^ 2) ∂P
        ≤ ∑' n, ENNReal.ofReal (ε n ^ 2 * D') := tsum_le_tsum hterm
      _ = ENNReal.ofReal (∑' n, ε n ^ 2 * D') := (ENNReal.ofReal_tsum_of_nonneg
            (fun n ↦ mul_nonneg (sq_nonneg _) (le_max_right D 0)) (hε_sq.mul_right D')).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hae_m) hsum_fin.ne] with x hx
  have hsq0 : Tendsto (fun n ↦ (f (ε n) x - f 0 x) ^ 2) atTop (𝓝 0) := by
    simpa [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _)] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
        (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne)
  have habs0 : Tendsto (fun n ↦ |f (ε n) x - f 0 x|) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using (Real.continuous_sqrt.tendsto 0).comp hsq0
  rw [Metric.tendsto_atTop] at habs0 ⊢
  intro δ hδ; obtain ⟨N, hN⟩ := habs0 δ hδ
  exact ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using hN n hn⟩

/-- Functional differentiation along a smooth submodel for any family `f ∈ SubmodelBoundedDiffSet`
(requiring only the $L^2(P)$-difference-quotient bound, without assuming pointwise convergence). -/
theorem tendsto_submodel_expectation_diff_quot_of_mem_submodelBoundedDiffSet {μ : Measure 𝒳}
    [SigmaFinite μ] {P_path : ℝ → Measure 𝒳} {P : Measure 𝒳} [IsProbabilityMeasure P]
    {s : ℝ → 𝒳 → ℝ} (h : IsSmoothSubmodel μ P_path P s) {v : ℝ} (hv : 0 < v)
    {f : ℝ → 𝒳 → ℝ} (hf : f ∈ SubmodelBoundedDiffSet P v) :
    Tendsto (fun ε : ℝ ↦ ε⁻¹ * (∫ x, f ε x ∂(P_path ε) - ∫ x, f ε x ∂P))
      (𝓝[≠] 0) (𝓝 (∫ x, s 0 x * f 0 x ∂P)) := by
  refine tendsto_of_subseq_tendsto fun ε hε_lim ↦ ?_
  have hIcc : Set.Icc (-v) v ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith : -v < 0) hv
  have hε_ev := (hε_lim.eventually (nhdsWithin_le_nhds hIcc)).and
    (hε_lim.eventually self_mem_nhdsWithin)
  have h_ex : ∀ n : ℕ, ∃ k : ℕ, n ≤ k ∧ |ε k| ≤ ((2 : ℝ) ^ n)⁻¹ ∧
      ε k ∈ Set.Icc (-v) v ∧ ε k ≠ 0 := fun n ↦ by
    have hb := (Metric.tendsto_nhds.mp (hε_lim.mono_right nhdsWithin_le_nhds))
      ((2 : ℝ) ^ n)⁻¹ (by positivity)
    obtain ⟨k, hk⟩ := ((eventually_ge_atTop n).and
      ((hb.mono fun _ h ↦ by simpa [Real.dist_eq] using h).and hε_ev)).exists
    exact ⟨k, hk.1, hk.2.1.le, hk.2.2.1, hk.2.2.2⟩
  choose ψ hψ_ge hψ_abs hψ_mem hψ_ne using h_ex
  have hψ_sq : Summable fun n ↦ ε (ψ n) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ by
      rw [← sq_abs]
      calc |ε (ψ n)| ^ 2 ≤ (((2 : ℝ) ^ n)⁻¹) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hψ_abs n) 2
        _ = (4 : ℝ)⁻¹ ^ n := by rw [← inv_pow, ← pow_mul, mul_comm, pow_mul]; norm_num)
      (summable_geometric_of_lt_one (by positivity) (by norm_num : (4 : ℝ)⁻¹ < 1))
  have hae := SubmodelBoundedDiffSet.tendsto_ae hf hψ_mem hψ_sq
  classical
  let g : ℝ → 𝒳 → ℝ := fun r x ↦ if r ∈ Set.range (ε ∘ ψ) then f r x else f 0 x
  obtain ⟨hfm, ⟨C, hC⟩, _⟩ := mem_submodelBoundedDiffSet_iff.mp hf
  have h0m : (0 : ℝ) ∈ Set.Icc (-v) v := ⟨by linarith, hv.le⟩
  have hg_m : ∀ᶠ r in 𝓝 0, AEStronglyMeasurable (g r) P :=
    Eventually.mono hIcc fun r hr ↦ by
      by_cases hm : r ∈ Set.range (ε ∘ ψ)
      · simpa only [g, hm, ↓reduceIte] using hfm r hr
      · simpa only [g, hm, ↓reduceIte] using hfm 0 h0m
  have hg_b : ∃ M : ℝ, ∀ᶠ r in 𝓝 0, ∀ᵐ x ∂P, |g r x| ≤ M :=
    ⟨C, Eventually.mono hIcc fun r hr ↦ by
      by_cases hm : r ∈ Set.range (ε ∘ ψ)
      · simpa only [g, hm, ↓reduceIte] using hC r hr
      · simpa only [g, hm, ↓reduceIte] using hC 0 h0m⟩
  have hg0 : g 0 = f 0 := by ext x; dsimp [g]; split_ifs <;> rfl
  have hg_lim : ∀ᵐ x ∂P, Tendsto (fun r ↦ g r x) (𝓝[≠] 0) (𝓝 (g 0 x)) := by
    filter_upwards [hae] with x hx
    rw [hg0, Metric.tendsto_nhdsWithin_nhds]
    intro δ hδ; obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx δ hδ
    have hpos : ∃ η > 0, ∀ n ∈ Finset.range N, η ≤ |ε (ψ n)| := by
      by_cases hS : (Finset.range N).Nonempty
      · exact ⟨(Finset.range N).inf' hS (fun n ↦ |ε (ψ n)|),
          (Finset.lt_inf'_iff hS).mpr fun n _ ↦ abs_pos.mpr (hψ_ne n),
          fun n hn ↦ Finset.inf'_le _ hn⟩
      · exact ⟨1, zero_lt_one, fun n hn ↦ (hS ⟨n, hn⟩).elim⟩
    obtain ⟨η, hη, hη_le⟩ := hpos
    refine ⟨η, hη, fun r _ hr ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hr
    by_cases hm : r ∈ Set.range (ε ∘ ψ)
    · obtain ⟨n, rfl⟩ := hm
      have hn : N ≤ n := by
        by_contra hlt; push Not at hlt
        exact not_lt.mpr (hη_le n (Finset.mem_range.mpr hlt)) hr
      have hgm : g ((ε ∘ ψ) n) x = f (ε (ψ n)) x := by
        dsimp only [g]
        split_ifs with hmem
        · rfl
        · exact (hmem (Set.mem_range_self n)).elim
      rw [hgm]
      exact hN n hn
    · simp only [g, hm, ↓reduceIte, dist_self, hδ]
  have hlim := tendsto_submodel_expectation_diff_quot h hg_m hg_lim hg_b
  refine ⟨ψ, ?_⟩
  have hψ_top : Tendsto ψ atTop atTop := tendsto_atTop_mono hψ_ge tendsto_id
  have hcomp := hlim.comp (hε_lim.comp hψ_top)
  rw [hg0] at hcomp
  exact hcomp.congr fun n ↦ by simp only [Function.comp_def, g, Set.mem_range_self, ↓reduceIte]

end BoundedDiffAlgebra

section Witness

/-- Local probability-measure instance for the symmetric Bernoulli law on `Bool`. -/
local instance instIsProbabilityMeasureSymmBernoulliSmooth :
    IsProbabilityMeasure
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
  isProbabilityMeasure_symmBernoulliBool

/-- Concrete non-degenerate witness on `Bool` under the symmetric Bernoulli law verifying
`IsSmoothSubmodel`, `hasDQMScoreAt_of_isSmoothSubmodel`, `tendsto_submodel_expectation_diff_quot`,
and `SubmodelBoundedDiffSet.mul`. -/
theorem exists_smoothSubmodel_witness_bool :
    let P : Measure Bool :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    ∃ (P_path : ℝ → Measure Bool) (s : ℝ → Bool → ℝ) (g : Lp ℝ 2 P)
      (f₁ f₂ : ℝ → Bool → ℝ),
      g ≠ 0 ∧ IsSmoothSubmodel P P_path P s ∧ s 0 = g ∧ HasDQMScoreAt P_path P g ∧
      f₁ ∈ SubmodelBoundedDiffSet P 1 ∧ f₂ ∈ SubmodelBoundedDiffSet P 1 ∧
      f₁ * f₂ ∈ SubmodelBoundedDiffSet P 1 ∧
      Tendsto (fun ε : ℝ ↦ ε⁻¹ * (∫ x, (f₁ * f₂) ε x ∂(P_path ε) - ∫ x, (f₁ * f₂) ε x ∂P))
        (𝓝[≠] 0) (𝓝 (∫ x, s 0 x * (f₁ * f₂) 0 x ∂P)) := by
  intro P
  obtain ⟨g, hg_ne, hg_mem⟩ := exists_ne_zero_mem_zeroMeanL2_bool
  obtain ⟨P_path, s, hsmooth, hs0⟩ := exists_isSmoothSubmodel_of_mem_zeroMeanL2 hg_mem
  have hdqm : HasDQMScoreAt P_path P g := by
    have h := hasDQMScoreAt_of_isSmoothSubmodel hsmooth
    have heq : hsmooth.memLp_score.toLp (s 0) = g :=
      Lp.ext (hsmooth.memLp_score.coeFn_toLp.mono fun x hx ↦ by rw [hx, hs0])
    rwa [heq] at h
  have hmem_ind : ∀ b₀ : Bool,
      (fun ε b ↦ if b = b₀ then 1 + ε else 1) ∈ SubmodelBoundedDiffSet P 1 := fun b₀ ↦ by
    refine mem_submodelBoundedDiffSet_iff.mpr
      ⟨fun _ _ ↦ (measurable_of_countable _).aestronglyMeasurable,
        ⟨2, fun ε hε ↦ ae_of_all _ fun b ↦ ?_⟩, ⟨1, fun ε _ hne ↦ ?_⟩⟩
    · split_ifs
      · rw [abs_le]; constructor <;> linarith [hε.1, hε.2]
      · norm_num
    · have hpt : ∀ b : Bool, (ε⁻¹ * ((if b = b₀ then 1 + ε else 1) -
          (if b = b₀ then 1 + 0 else 1))) ^ 2 ≤ 1 := fun b ↦ by split_ifs <;> simp [hne]
      have hi : Integrable (fun b : Bool ↦ (ε⁻¹ * ((if b = b₀ then 1 + ε else 1) -
          (if b = b₀ then 1 + 0 else 1))) ^ 2) P :=
        (integrable_const 1).mono' (measurable_of_countable _).aestronglyMeasurable
          (ae_of_all _ fun b ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt b)
      refine ⟨hi, (integral_mono hi (integrable_const 1) hpt).trans_eq ?_⟩
      rw [integral_const, probReal_univ, one_smul]
  let f₁ : ℝ → Bool → ℝ := fun ε b ↦ if b = true then 1 + ε else 1
  let f₂ : ℝ → Bool → ℝ := fun ε b ↦ if b = false then 1 + ε else 1
  have hf₁ := hmem_ind true
  have hf₂ := hmem_ind false
  have hmul := SubmodelBoundedDiffSet.mul hf₁ hf₂
  exact ⟨P_path, s, g, f₁, f₂, hg_ne, hsmooth, hs0, hdqm, hf₁, hf₂, hmul,
    tendsto_submodel_expectation_diff_quot_of_mem_submodelBoundedDiffSet hsmooth zero_lt_one hmul⟩

end Witness

end MeasureTheory
