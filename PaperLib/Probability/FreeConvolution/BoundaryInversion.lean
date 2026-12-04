module

public import PaperLib.Probability.FreeConvolution.GlobalInversion
public import PaperLib.Probability.FreeConvolution.JuliaCaratheodory

import PaperLib.Probability.FreeConvolution.Greenstein
import PaperLib.Probability.FreeConvolution.NevanlinnaBoundary
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import TauCeti.Analysis.Complex.Conformal.Reflection.LocalImage
import TauCeti.Analysis.Complex.Conformal.Reflection.Principle

/-!
# Real Boundary Points, Angular Derivatives, and Boundary Analyticity of Global Inversion

Real-boundary characterization, reciprocal angular derivatives, boundary tangency, conformality,
and real-analytic equivalence for `ω = nevanlinnaGlobalInverse a b ρ` and
`H = nevanlinnaDifference a b ρ` (`a ∈ ℝ`, `b > 0`, nonzero finite Borel measure `ρ` on `ℝ`).

## Main declarations

* `ProbabilityTheory.real_boundary_tfae` and pairwise equivalences for `α ∈ ∂Ω ∩ ℝ`.
* `ProbabilityTheory.integrable_nevanlinnaBoundaryKernel_of_singularNevanlinnaIntegral_lt_top`,
  `ProbabilityTheory.inversionBoundaryMap_eq_integral_of_singularNevanlinnaIntegral_le`,
  `ProbabilityTheory.nevanlinnaDifference_ofReal_eq_integral_of_singularNevanlinnaIntegral_le`,
  `ProbabilityTheory.nevanlinnaDifference_hasUHPAngularDerivAt`,
  `ProbabilityTheory.singularNevanlinnaIntegral_le_iff_hasUHPAngularDerivAt_inversionBoundaryMap`.
* `ProbabilityTheory.hasUHPAngularDerivAt_nevanlinnaGlobalInverse`,
  `ProbabilityTheory.hasUHPAngularDerivAt_nevanlinnaGlobalInverse_iff`,
  `ProbabilityTheory.uhpLowerDilation_nevanlinnaGlobalInverse_eq`,
  `ProbabilityTheory.uhpLowerDilation_nevanlinnaGlobalInverse_eq_top_iff`.
* `ProbabilityTheory.tendsto_inversionHeight_div_sub_of_singularNevanlinnaIntegral_lt`,
  `ProbabilityTheory.nontangential_transfer_nevanlinnaDifference_iff`.
* `ProbabilityTheory.re_deriv_nevanlinnaDifference_boundary_pos`,
  `ProbabilityTheory.analyticAt_nevanlinnaDifference_boundary_of_mem_inversionPosSet`,
  `ProbabilityTheory.exists_analyticExtension_nevanlinnaGlobalInverse_of_mem_inversionPosSet`,
  `ProbabilityTheory.measure_eq_zero_of_subset_compl_closure_inversionPosSet`,
  `ProbabilityTheory.analyticOnNhd_nevanlinnaDifference_of_subset_compl_closure_inversionPosSet`,
  `ProbabilityTheory.exists_analyticExtension_nevanlinnaGlobalInverse_of_compl_closure_posSet`,
  `ProbabilityTheory.exists_analyticExtension_nevanlinnaGlobalInverse_iff_analyticAt_boundary`,
  `ProbabilityTheory.exists_analyticExtension_nevanlinnaDifference_iff_nevanlinnaGlobalInverse`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal

namespace ProbabilityTheory

variable {ρ : Measure ℝ}

/-! ### Shared Private Helpers -/

private lemma tendsto_add_mul_I (z : ℂ) :
    Tendsto (fun η : ℝ ↦ z + (η : ℂ) * I) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
  simpa using tendsto_const_nhds.add
    (((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds)

private lemma tendsto_add_mul_I_nhdsNE (z : ℂ) :
    Tendsto (fun η : ℝ ↦ z + (η : ℂ) * I) (𝓝[>] (0 : ℝ)) (𝓝[≠] z) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_add_mul_I z, eventually_nhdsWithin_of_forall fun _ hη ↦ by
    simp [mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hη)) I_ne_zero]⟩

private lemma ofReal_mem_ball {x y r : ℝ} (h : x ∈ Metric.ball y r) :
    (x : ℂ) ∈ Metric.ball (y : ℂ) r := by
  simpa [Metric.mem_ball, Complex.dist_eq, Real.dist_eq, ← Complex.ofReal_sub] using
    Metric.mem_ball.mp h

private lemma add_mul_I_mem_ball {z : ℂ} {η r : ℝ} (hη : 0 ≤ η) (h : η < r) :
    z + (η : ℂ) * I ∈ Metric.ball z r := by
  simpa [Metric.mem_ball, dist_eq_norm, Real.norm_of_nonneg hη] using h

private lemma conj_mem_ball_ofReal {s r : ℝ} {z : ℂ} (hz : z ∈ Metric.ball (s : ℂ) r) :
    starRingEnd ℂ z ∈ Metric.ball (s : ℂ) r := by
  rw [Metric.mem_ball, dist_eq_norm] at hz ⊢; rwa [← conj_ofReal, ← map_sub, norm_conj]

private lemma deriv_ofReal_extension_eq {f : ℝ → ℝ} {f_C : ℂ → ℂ} {x₀ ε : ℝ} (hε : 0 < ε)
    (hf_an : AnalyticAt ℝ f x₀) (hfC_an : AnalyticAt ℂ f_C (x₀ : ℂ))
    (heq : ∀ t ∈ Ioo (x₀ - ε) (x₀ + ε), f_C (t : ℂ) = (f t : ℂ)) :
    deriv f_C (x₀ : ℂ) = ((deriv f x₀ : ℝ) : ℂ) :=
  hfC_an.differentiableAt.hasDerivAt.comp_ofReal.unique
    (hf_an.differentiableAt.hasDerivAt.ofReal_comp.congr_of_eventuallyEq (by
      filter_upwards [Metric.ball_mem_nhds x₀ hε] with t ht
      have ht' := abs_lt.mp (by simpa [Real.dist_eq] using Metric.mem_ball.mp ht)
      exact heq t ⟨by linarith, by linarith⟩))

private lemma eq_ofReal_re_of_im_eq_zero {z : ℂ} (h : z.im = 0) : z = (z.re : ℂ) :=
  Complex.ext rfl (by simp [h])

/-! ### Section 1: Five-Way TFAE for Real Boundary Points -/

private lemma nevanlinnaDifference_eq_sub_nevanlinna (a b : ℝ) (ρ : Measure ℝ) (z : ℂ) :
    (b : ℂ) * z - nevanlinnaDifference a b ρ z =
      ((-a : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * z + ∫ s, TauCeti.nevanlinnaKernel z s ∂ρ := by
  rw [nevanlinnaDifference_def]; push_cast; ring

private lemma hasUHPAngularDerivAt_nevanlinnaDifference_iff (a b : ℝ) (ρ : Measure ℝ)
    (α L : ℝ) (c : ℂ) :
    Complex.HasUHPAngularDerivAt (nevanlinnaDifference a b ρ) α L c ↔
      Complex.HasUHPAngularDerivAt
        (fun z : ℂ ↦ (b : ℂ) * z - nevanlinnaDifference a b ρ z) α (b * α - L) ((b : ℂ) - c) := by
  rw [Complex.hasUHPAngularDerivAt_iff, Complex.hasUHPAngularDerivAt_iff]
  have heq : (fun z : ℂ ↦ ((b : ℂ) * z - nevanlinnaDifference a b ρ z - ((b * α - L : ℝ) : ℂ)) /
        (z - (α : ℂ))) =ᶠ[Complex.uhpNontangentialFilter α]
      fun z : ℂ ↦ (b : ℂ) - (nevanlinnaDifference a b ρ z - (L : ℂ)) / (z - (α : ℂ)) := by
    filter_upwards [Complex.uhpNontangentialFilter_le_nhdsWithin_upperHalfPlaneSet α
      self_mem_nhdsWithin] with z hz
    have hne : z - (α : ℂ) ≠ 0 := fun h0 ↦
      (ne_of_gt (show 0 < z.im from hz)) (by simpa using congrArg Complex.im h0)
    push_cast; field_simp [hne]; ring
  refine ⟨fun h ↦ ((tendsto_const_nhds (x := (b : ℂ))).sub h).congr' heq.symm, fun h ↦ ?_⟩
  have h' := (tendsto_const_nhds (x := (b : ℂ))).sub (h.congr' heq)
  rw [sub_sub_cancel] at h'; exact h'.congr fun z ↦ by ring

private lemma ae_ne_of_singularNevanlinnaIntegral_lt_top {α : ℝ}
    (hfin : singularNevanlinnaIntegral ρ α < ⊤) : ∀ᵐ s : ℝ ∂ρ, s ≠ α := by
  rw [ae_iff]; by_contra hne
  have hpos : 0 < ρ {α} := by
    rw [show {s : ℝ | ¬ s ≠ α} = {α} by ext s; simp] at hne; exact pos_iff_ne_zero.mpr hne
  refine hfin.ne (top_le_iff.mp ?_); rw [singularNevanlinnaIntegral_def]
  calc (⊤ : ℝ≥0∞) = (⊤ : ℝ≥0∞) * ρ {α} := (ENNReal.top_mul hpos.ne').symm
    _ = ∫⁻ s in {α}, (⊤ : ℝ≥0∞) ∂ρ := (setLIntegral_const {α} ⊤).symm
    _ = ∫⁻ s in {α}, ENNReal.ofReal (1 + s ^ 2) / ENNReal.ofReal ((α - s) ^ 2) ∂ρ :=
        setLIntegral_congr_fun (measurableSet_singleton α) fun s hs ↦ by
          rw [mem_singleton_iff.mp hs, sub_self, zero_pow two_ne_zero, ENNReal.ofReal_zero,
            ENNReal.div_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    _ ≤ ∫⁻ s, ENNReal.ofReal (1 + s ^ 2) / ENNReal.ofReal ((α - s) ^ 2) ∂ρ :=
        setLIntegral_le_lintegral _ _

variable [IsFiniteMeasure ρ]

/-- When `singularNevanlinnaIntegral ρ α < ⊤`, both boundary kernels `(1 + α * s) / (α - s)` and
`(1 + s ^ 2) / (α - s) ^ 2` are `ρ`-integrable, and the Bochner integral of the latter equals
`(singularNevanlinnaIntegral ρ α).toReal`. -/
theorem integrable_nevanlinnaBoundaryKernel_of_singularNevanlinnaIntegral_lt_top {α : ℝ}
    (hfin : singularNevanlinnaIntegral ρ α < ⊤) :
    Integrable (fun s : ℝ ↦ (1 + α * s) / (α - s)) ρ ∧
      Integrable (fun s : ℝ ↦ (1 + s ^ 2) / (α - s) ^ 2) ρ ∧
      ∫ s : ℝ, (1 + s ^ 2) / (α - s) ^ 2 ∂ρ = (singularNevanlinnaIntegral ρ α).toReal := by
  obtain ⟨hint1, hint2, _⟩ := nevanlinna_hasUHPAngularDerivAt
    (F := fun z : ℂ ↦ (0 : ℂ) + (0 : ℂ) * z + ∫ s, TauCeti.nevanlinnaKernel z s ∂ρ)
    (fun _ _ ↦ rfl) α (by rwa [← singularNevanlinnaIntegral_def])
  have hint2' : Integrable (fun s : ℝ ↦ (1 + s ^ 2) / (α - s) ^ 2) ρ :=
    hint2.congr (ae_of_all _ fun s ↦ by dsimp only; rw [sub_sq_comm])
  have hlin : singularNevanlinnaIntegral ρ α =
      ∫⁻ s : ℝ, ENNReal.ofReal ((1 + s ^ 2) / (α - s) ^ 2) ∂ρ := by
    rw [singularNevanlinnaIntegral_def]
    exact lintegral_congr_ae ((ae_ne_of_singularNevanlinnaIntegral_lt_top hfin).mono fun s hs ↦ by
      dsimp only; rw [ENNReal.ofReal_div_of_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hs.symm))])
  exact ⟨hint1.neg.congr (ae_of_all _ fun s ↦ by rw [Pi.neg_apply, ← div_neg, neg_sub, mul_comm]),
    hint2', by rw [hlin, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity)
      hint2'.aestronglyMeasurable]⟩

private lemma nevanlinnaDifference_hasUHPAngularDerivAt_of_lt_top (a b : ℝ) {α : ℝ}
    (hfin : singularNevanlinnaIntegral ρ α < ⊤) :
    Complex.HasUHPAngularDerivAt (nevanlinnaDifference a b ρ) α
      (a + b * α + ∫ s : ℝ, (1 + α * s) / (α - s) ∂ρ)
      (((b - (singularNevanlinnaIntegral ρ α).toReal : ℝ)) : ℂ) := by
  obtain ⟨_, _, hangF⟩ := nevanlinna_hasUHPAngularDerivAt
    (F := fun z : ℂ ↦ (b : ℂ) * z - nevanlinnaDifference a b ρ z)
    (fun z _ ↦ nevanlinnaDifference_eq_sub_nevanlinna a b ρ z) α
    (by rwa [← singularNevanlinnaIntegral_def])
  obtain ⟨_, _, htoReal⟩ :=
    integrable_nevanlinnaBoundaryKernel_of_singularNevanlinnaIntegral_lt_top hfin
  have h1 : ∫ s : ℝ, (1 + s * α) / (s - α) ∂ρ = -∫ s : ℝ, (1 + α * s) / (α - s) ∂ρ := by
    rw [← integral_neg]; congr 1; ext s; rw [← div_neg, neg_sub, mul_comm]
  have h2 : ∫ s : ℝ, (1 + s ^ 2) / (s - α) ^ 2 ∂ρ = (singularNevanlinnaIntegral ρ α).toReal := by
    rw [← htoReal]; congr 1; ext s; rw [sub_sq_comm]
  rw [hasUHPAngularDerivAt_nevanlinnaDifference_iff,
    show b * α - (a + b * α + ∫ s : ℝ, (1 + α * s) / (α - s) ∂ρ) =
      -a + 0 * α + ∫ s : ℝ, (1 + s * α) / (s - α) ∂ρ by rw [h1]; ring,
    show (b : ℂ) - ((b - (singularNevanlinnaIntegral ρ α).toReal : ℝ) : ℂ) =
      (((0 + ∫ s : ℝ, (1 + s ^ 2) / (s - α) ^ 2 ∂ρ : ℝ)) : ℂ) by rw [h2]; push_cast; ring]
  exact hangF

/-- A real point `α` lies on `frontier (inversionDomain a b ρ)` iff `inversionHeight b ρ α = 0`. -/
theorem ofReal_mem_frontier_inversionDomain_iff_inversionHeight_eq_zero (a b : ℝ) (hb : 0 < b)
    (hρ : ρ ≠ 0) (α : ℝ) :
    (α : ℂ) ∈ frontier (inversionDomain a b ρ) ↔ inversionHeight b ρ α = 0 := by
  rw [frontier_inversionDomain_eq a b hb hρ, mem_image]
  exact ⟨fun ⟨x, _, hx⟩ ↦ by
      have hre : x = α := by simpa using congrArg Complex.re hx
      simpa [hre] using congrArg Complex.im hx,
    fun h0 ↦ ⟨α, mem_univ α, by simp [h0]⟩⟩

/-- `inversionHeight b ρ α = 0` iff `singularNevanlinnaIntegral ρ α ≤ ENNReal.ofReal b`. -/
theorem inversionHeight_eq_zero_iff_singularNevanlinnaIntegral_le {b : ℝ} (hb : 0 < b)
    (hρ : ρ ≠ 0) (α : ℝ) :
    inversionHeight b ρ α = 0 ↔ singularNevanlinnaIntegral ρ α ≤ ENNReal.ofReal b := by
  have hmem : 0 < inversionHeight b ρ α ↔ ENNReal.ofReal b < singularNevanlinnaIntegral ρ α := by
    rw [← mem_inversionPosSet_iff, inversionPosSet_eq hb hρ, mem_ofPred_eq]
  exact ⟨fun h0 ↦ by by_contra hlt; push Not at hlt; linarith [hmem.mpr hlt],
    fun hle ↦ le_antisymm (not_lt.mp fun hpos ↦ (hmem.mp hpos).not_ge hle)
      (inversionHeight_nonneg b ρ α)⟩

/-- A real point `α` lies on `frontier (inversionDomain a b ρ)` iff
`singularNevanlinnaIntegral ρ α ≤ ENNReal.ofReal b`. -/
theorem ofReal_mem_frontier_inversionDomain_iff_singularNevanlinnaIntegral_le (a b : ℝ)
    (hb : 0 < b) (hρ : ρ ≠ 0) (α : ℝ) :
    (α : ℂ) ∈ frontier (inversionDomain a b ρ) ↔
      singularNevanlinnaIntegral ρ α ≤ ENNReal.ofReal b :=
  (ofReal_mem_frontier_inversionDomain_iff_inversionHeight_eq_zero a b hb hρ α).trans
    (inversionHeight_eq_zero_iff_singularNevanlinnaIntegral_le hb hρ α)

/-- `inversionHeight b ρ α = 0` iff the vertical ray `α + y * I` (`y > 0`) maps into `ℂ⁺`
under `nevanlinnaDifference a b ρ`. -/
theorem inversionHeight_eq_zero_iff_forall_im_nevanlinnaDifference_pos (a b : ℝ) (hb : 0 < b)
    (hρ : ρ ≠ 0) (α : ℝ) :
    inversionHeight b ρ α = 0 ↔
      ∀ y : ℝ, 0 < y → 0 < (nevanlinnaDifference a b ρ ((α : ℂ) + (y : ℂ) * I)).im := by
  refine ⟨fun h0 y hy ↦ (mem_inversionDomain_iff.mp (by
      rw [inversionDomain_eq a b hb hρ, mem_ofPred_eq]; simpa [h0] using hy)).2,
    fun hall ↦ le_antisymm ?_ (inversionHeight_nonneg b ρ α)⟩
  by_contra hpos; push Not at hpos
  have hdom := mem_inversionDomain_iff.mpr ⟨by simpa using half_pos hpos, hall _ (half_pos hpos)⟩
  rw [inversionDomain_eq a b hb hρ, mem_ofPred_eq] at hdom; simp at hdom; linarith

/-- `singularNevanlinnaIntegral ρ α ≤ ENNReal.ofReal b` iff `nevanlinnaDifference a b ρ` admits
a nonnegative real upper half-plane angular derivative at `α`. -/
theorem singularNevanlinnaIntegral_le_iff_exists_hasUHPAngularDerivAt (a b : ℝ) (hb : 0 < b)
    (α : ℝ) :
    singularNevanlinnaIntegral ρ α ≤ ENNReal.ofReal b ↔
      ∃ L c : ℝ, 0 ≤ c ∧
        Complex.HasUHPAngularDerivAt (nevanlinnaDifference a b ρ) α L (c : ℂ) := by
  refine ⟨fun hle ↦ ⟨a + b * α + ∫ s : ℝ, (1 + α * s) / (α - s) ∂ρ,
      b - (singularNevanlinnaIntegral ρ α).toReal,
      sub_nonneg.mpr (ENNReal.toReal_le_of_le_ofReal hb.le hle),
      nevanlinnaDifference_hasUHPAngularDerivAt_of_lt_top a b (hle.trans_lt ENNReal.ofReal_lt_top)⟩,
    fun ⟨L, c, hc_nn, hang⟩ ↦ ?_⟩
  have hfin : singularNevanlinnaIntegral ρ α < ⊤ := by
    rw [singularNevanlinnaIntegral_def]
    exact (nevanlinna_angularDeriv_iff (fun z _ ↦ nevanlinnaDifference_eq_sub_nevanlinna a b ρ z)
      α).mpr ⟨b * α - L, (b : ℂ) - (c : ℂ),
        (hasUHPAngularDerivAt_nevanlinnaDifference_iff a b ρ α L (c : ℂ)).mp hang⟩
  have hc_eq : c = b - (singularNevanlinnaIntegral ρ α).toReal := by
    exact_mod_cast hang.unique_deriv (nevanlinnaDifference_hasUHPAngularDerivAt_of_lt_top a b hfin)
  rw [← ENNReal.ofReal_toReal hfin.ne]; exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Five-way TFAE characterization of real boundary points** of `inversionDomain a b ρ` for
`0 < b` and nonzero finite `ρ`. -/
theorem real_boundary_tfae (a b : ℝ) (hb : 0 < b) (hρ : ρ ≠ 0) (α : ℝ) :
    List.TFAE
      [ (α : ℂ) ∈ frontier (inversionDomain a b ρ),
        inversionHeight b ρ α = 0,
        singularNevanlinnaIntegral ρ α ≤ ENNReal.ofReal b,
        ∀ y : ℝ, 0 < y → 0 < (nevanlinnaDifference a b ρ ((α : ℂ) + (y : ℂ) * I)).im,
        ∃ L c : ℝ, 0 ≤ c ∧
          Complex.HasUHPAngularDerivAt (nevanlinnaDifference a b ρ) α L (c : ℂ) ] := by
  tfae_have 1 ↔ 2 := ofReal_mem_frontier_inversionDomain_iff_inversionHeight_eq_zero a b hb hρ α
  tfae_have 2 ↔ 3 := inversionHeight_eq_zero_iff_singularNevanlinnaIntegral_le hb hρ α
  tfae_have 2 ↔ 4 := inversionHeight_eq_zero_iff_forall_im_nevanlinnaDifference_pos a b hb hρ α
  tfae_have 3 ↔ 5 := singularNevanlinnaIntegral_le_iff_exists_hasUHPAngularDerivAt a b hb α
  tfae_finish

/-- A real point `α` lies on `frontier (inversionDomain a b ρ)` iff `nevanlinnaDifference a b ρ`
admits a nonnegative real upper half-plane angular derivative at `α`. -/
theorem ofReal_mem_frontier_inversionDomain_iff_exists_hasUHPAngularDerivAt (a b : ℝ) (hb : 0 < b)
    (hρ : ρ ≠ 0) (α : ℝ) :
    (α : ℂ) ∈ frontier (inversionDomain a b ρ) ↔
      ∃ L c : ℝ, 0 ≤ c ∧
        Complex.HasUHPAngularDerivAt (nevanlinnaDifference a b ρ) α L (c : ℂ) :=
  (real_boundary_tfae a b hb hρ α).out 1 5

/-! ### Section 2: Boundary Value, Reciprocal Angular Derivatives, and Tangency -/

/-- Boundary integral formula for `inversionBoundaryMap a b ρ α` when
`singularNevanlinnaIntegral ρ α ≤ ENNReal.ofReal b`. -/
theorem inversionBoundaryMap_eq_integral_of_singularNevanlinnaIntegral_le (a b : ℝ) (hb : 0 < b)
    (hρ : ρ ≠ 0) {α : ℝ} (hle : singularNevanlinnaIntegral ρ α ≤ ENNReal.ofReal b) :
    inversionBoundaryMap a b ρ α = a + b * α + ∫ s : ℝ, (1 + α * s) / (α - s) ∂ρ := by
  have hf0 := (inversionHeight_eq_zero_iff_singularNevanlinnaIntegral_le hb hρ α).mpr hle
  have hlim : Tendsto (fun y : ℝ ↦ nevanlinnaDifference a b ρ ((α : ℂ) + (y : ℂ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 (inversionBoundaryMap a b ρ α : ℂ)) := by
    rw [← (by simpa [hf0] using nevanlinnaDifference_boundary_eq a b hb hρ α :
      nevanlinnaDifference a b ρ (α : ℂ) = (inversionBoundaryMap a b ρ α : ℂ))]
    exact ((continuousOn_nevanlinnaDifference a b hb hρ).continuousWithinAt (by
      rw [closure_inversionDomain_eq a b hb hρ, mem_ofPred_eq]; simp [hf0])).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨tendsto_add_mul_I (α : ℂ),
        eventually_nhdsWithin_of_forall fun y hy ↦ by
          rw [closure_inversionDomain_eq a b hb hρ, mem_ofPred_eq]; simp [hf0, hy.le]⟩)
  exact_mod_cast tendsto_nhds_unique hlim
    (nevanlinnaDifference_hasUHPAngularDerivAt_of_lt_top a b
      (hle.trans_lt ENNReal.ofReal_lt_top)).tendsto_nontangential.uhpVertical

/-- Boundary value of `nevanlinnaDifference a b ρ` at a real boundary point `α` satisfying
`singularNevanlinnaIntegral ρ α ≤ ENNReal.ofReal b`. -/
theorem nevanlinnaDifference_ofReal_eq_integral_of_singularNevanlinnaIntegral_le (a b : ℝ)
    (hb : 0 < b) (hρ : ρ ≠ 0) {α : ℝ} (hle : singularNevanlinnaIntegral ρ α ≤ ENNReal.ofReal b) :
    nevanlinnaDifference a b ρ (α : ℂ) =
      ((a + b * α + ∫ s : ℝ, (1 + α * s) / (α - s) ∂ρ : ℝ) : ℂ) := by
  rw [← inversionBoundaryMap_eq_integral_of_singularNevanlinnaIntegral_le a b hb hρ hle]
  simpa [(inversionHeight_eq_zero_iff_singularNevanlinnaIntegral_le hb hρ α).mpr hle] using
    nevanlinnaDifference_boundary_eq a b hb hρ α

/-- Explicit upper half-plane angular derivative of `nevanlinnaDifference a b ρ` at a real
boundary point `α`: boundary limit `inversionBoundaryMap a b ρ α` and angular derivative
`b - (singularNevanlinnaIntegral ρ α).toReal`. -/
theorem nevanlinnaDifference_hasUHPAngularDerivAt (a b : ℝ) (hb : 0 < b) (hρ : ρ ≠ 0) {α : ℝ}
    (hle : singularNevanlinnaIntegral ρ α ≤ ENNReal.ofReal b) :
    Complex.HasUHPAngularDerivAt (nevanlinnaDifference a b ρ) α
      (inversionBoundaryMap a b ρ α) (((b - (singularNevanlinnaIntegral ρ α).toReal : ℝ)) : ℂ) := by
  rw [inversionBoundaryMap_eq_integral_of_singularNevanlinnaIntegral_le a b hb hρ hle]
  exact nevanlinnaDifference_hasUHPAngularDerivAt_of_lt_top a b (hle.trans_lt ENNReal.ofReal_lt_top)

/-- Equivalence between `singularNevanlinnaIntegral ρ α ≤ ENNReal.ofReal b` and existence of a
nonnegative real angular derivative of `nevanlinnaDifference a b ρ` at `α` with boundary limit
`inversionBoundaryMap a b ρ α`. -/
theorem singularNevanlinnaIntegral_le_iff_hasUHPAngularDerivAt_inversionBoundaryMap (a b : ℝ)
    (hb : 0 < b) (hρ : ρ ≠ 0) (α : ℝ) :
    singularNevanlinnaIntegral ρ α ≤ ENNReal.ofReal b ↔
      ∃ c : ℝ, 0 ≤ c ∧ Complex.HasUHPAngularDerivAt (nevanlinnaDifference a b ρ) α
        (inversionBoundaryMap a b ρ α) (c : ℂ) :=
  ⟨fun hle ↦ ⟨b - (singularNevanlinnaIntegral ρ α).toReal,
      sub_nonneg.mpr (ENNReal.toReal_le_of_le_ofReal hb.le hle),
      nevanlinnaDifference_hasUHPAngularDerivAt a b hb hρ hle⟩,
    fun ⟨c, hc, hang⟩ ↦ (singularNevanlinnaIntegral_le_iff_exists_hasUHPAngularDerivAt a b hb α).mpr
      ⟨inversionBoundaryMap a b ρ α, c, hc, hang⟩⟩

private lemma mapsTo_nevanlinnaGlobalInverse_uhp (a b : ℝ) (hb : 0 < b) (hρ : ρ ≠ 0) :
    MapsTo (nevanlinnaGlobalInverse a b ρ) UpperHalfPlane.upperHalfPlaneSet
      UpperHalfPlane.upperHalfPlaneSet := fun _ hz ↦
  (mem_inversionDomain_iff.mp ((bijOn_nevanlinnaGlobalInverse_uhp a b hb hρ).mapsTo hz)).1

private lemma tendsto_nevanlinnaGlobalInverse_vertical (a b : ℝ) (hb : 0 < b) (hρ : ρ ≠ 0) {α : ℝ}
    (hle : singularNevanlinnaIntegral ρ α ≤ ENNReal.ofReal b) :
    Tendsto (fun η : ℝ ↦ nevanlinnaGlobalInverse a b ρ
        ((inversionBoundaryMap a b ρ α : ℂ) + (η : ℂ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 (α : ℂ)) := by
  have hf0 := (inversionHeight_eq_zero_iff_singularNevanlinnaIntegral_le hb hρ α).mpr hle
  rw [← (by simpa [hf0] using nevanlinnaGlobalInverse_inversionBoundaryMap a b hb hρ α :
    nevanlinnaGlobalInverse a b ρ (inversionBoundaryMap a b ρ α : ℂ) = (α : ℂ))]
  exact ((continuousOn_nevanlinnaGlobalInverse a b hb hρ).continuousWithinAt
    (by simp : (inversionBoundaryMap a b ρ α : ℂ) ∈ {z : ℂ | 0 ≤ z.im})).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨tendsto_add_mul_I _,
      eventually_nhdsWithin_of_forall fun _ hη ↦ by simp [hη.le]⟩)

private lemma re_im_sub_div_mul_I (w : ℂ) (L η : ℝ) :
    ((w - (L : ℂ)) / ((η : ℂ) * I)).re = w.im / η ∧
    ((w - (L : ℂ)) / ((η : ℂ) * I)).im = -(w.re - L) / η :=
  ⟨by rw [div_eq_mul_inv, mul_inv, inv_I]
      simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_inv, div_eq_mul_inv],
   by rw [div_eq_mul_inv, mul_inv, inv_I]
      simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_inv, div_eq_mul_inv]; ring⟩

private lemma mul_angularDeriv_eq_one_of_hasUHPAngularDerivAt_globalInverse (a b : ℝ) (hb : 0 < b)
    (hρ : ρ ≠ 0) {α ω' : ℝ} (hle : singularNevanlinnaIntegral ρ α ≤ ENNReal.ofReal b)
    (hω'_pos : 0 < ω') (hang_ω : Complex.HasUHPAngularDerivAt (nevanlinnaGlobalInverse a b ρ)
      (inversionBoundaryMap a b ρ α) α (ω' : ℂ)) :
    (b - (singularNevanlinnaIntegral ρ α).toReal) * ω' = 1 := by
  set s : ℝ := inversionBoundaryMap a b ρ α
  have hq : Tendsto (fun η : ℝ ↦ (nevanlinnaGlobalInverse a b ρ ((s : ℂ) + (η : ℂ) * I) - (α : ℂ)) /
      ((η : ℂ) * I)) (𝓝[>] (0 : ℝ)) (𝓝 (ω' : ℂ)) := by
    simpa [add_sub_cancel_left] using (Complex.hasUHPAngularDerivAt_iff.mp hang_ω).uhpVertical
  have hcone : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
      nevanlinnaGlobalInverse a b ρ ((s : ℂ) + (η : ℂ) * I) ∈ Complex.uhpCone α 1 := by
    have hre := ((Complex.continuous_re.tendsto (ω' : ℂ)).comp hq).congr fun η ↦
      (re_im_sub_div_mul_I _ α η).1
    have him := ((Complex.continuous_im.tendsto (ω' : ℂ)).comp hq).congr fun η ↦
      (re_im_sub_div_mul_I _ α η).2
    filter_upwards [self_mem_nhdsWithin,
      hre.eventually (Ioi_mem_nhds (a := ω' / 2) (by simpa using half_lt_self hω'_pos)),
      him.abs.eventually (Iio_mem_nhds (by
        rw [Complex.ofReal_im, abs_zero]; exact half_pos hω'_pos))] with η hη h1 h2
    rw [Complex.mem_uhpCone_iff]
    refine ⟨mapsTo_nevanlinnaGlobalInverse_uhp a b hb hρ (by simpa using hη), ?_⟩
    rw [one_mul]
    rw [abs_div, abs_neg, abs_of_pos hη] at h2
    linarith [(div_lt_iff₀ hη).mp h2, (lt_div_iff₀ hη).mp h1]
  have hH_lim := (Complex.tendsto_uhpNontangentialFilter_iff.mp (Complex.hasUHPAngularDerivAt_iff.mp
      (nevanlinnaDifference_hasUHPAngularDerivAt a b hb hρ hle)) 1 one_pos).comp
    (tendsto_nhdsWithin_iff.mpr ⟨tendsto_nevanlinnaGlobalInverse_vertical a b hb hρ hle, hcone⟩)
  have hinv_lim : Tendsto (fun η : ℝ ↦
      (nevanlinnaDifference a b ρ (nevanlinnaGlobalInverse a b ρ ((s : ℂ) + (η : ℂ) * I)) -
        (s : ℂ)) / (nevanlinnaGlobalInverse a b ρ ((s : ℂ) + (η : ℂ) * I) - (α : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 ((ω' : ℂ)⁻¹)) :=
    (hq.inv₀ (Complex.ofReal_ne_zero.mpr hω'_pos.ne')).congr'
      (eventually_nhdsWithin_of_forall fun _ hη ↦ by
        dsimp only; rw [nevanlinnaDifference_nevanlinnaGlobalInverse a b hb hρ (by simp [hη.le]),
          add_sub_cancel_left, inv_div])
  have heq_R : b - (singularNevanlinnaIntegral ρ α).toReal = ω'⁻¹ := by
    have heq_C := tendsto_nhds_unique hH_lim hinv_lim
    rw [← Complex.ofReal_inv] at heq_C; exact_mod_cast heq_C
  rw [heq_R, inv_mul_cancel₀ hω'_pos.ne']

/-- **Reciprocal angular derivative of `nevanlinnaGlobalInverse a b ρ`** at
`s = inversionBoundaryMap a b ρ α` when `singularNevanlinnaIntegral ρ α < ENNReal.ofReal b`. -/
theorem hasUHPAngularDerivAt_nevanlinnaGlobalInverse (a b : ℝ) (hb : 0 < b) (hρ : ρ ≠ 0) {α : ℝ}
    (hlt : singularNevanlinnaIntegral ρ α < ENNReal.ofReal b) :
    Complex.HasUHPAngularDerivAt (nevanlinnaGlobalInverse a b ρ)
      (inversionBoundaryMap a b ρ α) α
      ((((b - (singularNevanlinnaIntegral ρ α).toReal)⁻¹ : ℝ)) : ℂ) := by
  set s : ℝ := inversionBoundaryMap a b ρ α
  set c : ℝ := b - (singularNevanlinnaIntegral ρ α).toReal
  have hc_pos : 0 < c := sub_pos.mpr (ENNReal.toReal_lt_of_lt_ofReal hlt)
  have hray_im := (inversionHeight_eq_zero_iff_forall_im_nevanlinnaDifference_pos a b hb hρ α).mp
    ((inversionHeight_eq_zero_iff_singularNevanlinnaIntegral_le hb hρ α).mpr hlt.le)
  have hangH := nevanlinnaDifference_hasUHPAngularDerivAt a b hb hρ hlt.le
  have hreH : Tendsto (fun η : ℝ ↦ (nevanlinnaDifference a b ρ ((α : ℂ) + (η : ℂ) * I)).im / η)
      (𝓝[>] (0 : ℝ)) (𝓝 c) :=
    ((Complex.continuous_re.tendsto (c : ℂ)).comp (by
      simpa only [add_sub_cancel_left] using (Complex.hasUHPAngularDerivAt_iff.mp
        hangH).uhpVertical)).congr fun η ↦ (re_im_sub_div_mul_I _ s η).1
  have hξ_uhp : Tendsto (fun η : ℝ ↦ nevanlinnaDifference a b ρ ((α : ℂ) + (η : ℂ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝[UpperHalfPlane.upperHalfPlaneSet] (s : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hangH.tendsto_nontangential.uhpVertical,
      eventually_nhdsWithin_of_forall hray_im⟩
  have hdil_ray : Tendsto (fun η : ℝ ↦ ENNReal.ofReal ((nevanlinnaGlobalInverse a b ρ
        (nevanlinnaDifference a b ρ ((α : ℂ) + (η : ℂ) * I))).im /
      (nevanlinnaDifference a b ρ ((α : ℂ) + (η : ℂ) * I)).im))
      (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal c⁻¹)) :=
    ((ENNReal.continuous_ofReal.tendsto c⁻¹).comp (hreH.inv₀ hc_pos.ne')).congr'
      (eventually_nhdsWithin_of_forall fun η hη ↦ by
        dsimp only [Function.comp_apply]
        rw [nevanlinnaGlobalInverse_nevanlinnaDifference a b hb hρ
          (subset_closure (mem_inversionDomain_iff.mpr ⟨by simpa using hη, hray_im η hη⟩))]
        simp [inv_div])
  have hdil_lt : Complex.uhpLowerDilation (nevanlinnaGlobalInverse a b ρ) s < ⊤ := by
    rw [Complex.uhpLowerDilation_def]
    exact (liminf_le_of_frequently_le (hξ_uhp.frequently ((hdil_ray.eventually (Iio_mem_nhds
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one c⁻¹)))).frequently.mono
      fun _ h ↦ h.le)) (by isBoundedDefault)).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨L', ω', hω'_pos, hang_ω⟩ :=
    (Complex.uhp_julia_caratheodory_iff (differentiableOn_nevanlinnaGlobalInverse a b hb hρ)
      (mapsTo_nevanlinnaGlobalInverse_uhp a b hb hρ) s).mp hdil_lt
  obtain rfl : L' = α := by
    exact_mod_cast tendsto_nhds_unique hang_ω.tendsto_nontangential.uhpVertical
      (tendsto_nevanlinnaGlobalInverse_vertical a b hb hρ hlt.le)
  have hprod := mul_angularDeriv_eq_one_of_hasUHPAngularDerivAt_globalInverse a b hb hρ hlt.le
    hω'_pos hang_ω
  rwa [show ω' = c⁻¹ by field_simp [hc_pos.ne'] at hprod ⊢; linarith] at hang_ω

/-- At a real boundary point `α`, `b - (singularNevanlinnaIntegral ρ α).toReal > 0` iff
`nevanlinnaGlobalInverse a b ρ` admits a positive real angular derivative at
`inversionBoundaryMap a b ρ α` with boundary value `α`. -/
theorem hasUHPAngularDerivAt_nevanlinnaGlobalInverse_iff (a b : ℝ) (hb : 0 < b) (hρ : ρ ≠ 0)
    {α : ℝ} (hle : singularNevanlinnaIntegral ρ α ≤ ENNReal.ofReal b) :
    0 < b - (singularNevanlinnaIntegral ρ α).toReal ↔
      ∃ ω' : ℝ, 0 < ω' ∧ Complex.HasUHPAngularDerivAt (nevanlinnaGlobalInverse a b ρ)
        (inversionBoundaryMap a b ρ α) α (ω' : ℂ) :=
  ⟨fun hc_pos ↦ ⟨(b - (singularNevanlinnaIntegral ρ α).toReal)⁻¹, inv_pos.mpr hc_pos,
      hasUHPAngularDerivAt_nevanlinnaGlobalInverse a b hb hρ (by
        rw [← ENNReal.ofReal_toReal (hle.trans_lt ENNReal.ofReal_lt_top).ne]
        exact (ENNReal.ofReal_lt_ofReal_iff hb).mpr (by linarith))⟩,
    fun ⟨_, hω'_pos, hang_ω⟩ ↦ by
      nlinarith [mul_angularDeriv_eq_one_of_hasUHPAngularDerivAt_globalInverse a b hb hρ hle
        hω'_pos hang_ω]⟩

/-- Unified lower dilation formula for `nevanlinnaGlobalInverse a b ρ` at
`inversionBoundaryMap a b ρ α` for any real boundary point `α`. -/
theorem uhpLowerDilation_nevanlinnaGlobalInverse_eq (a b : ℝ) (hb : 0 < b) (hρ : ρ ≠ 0) {α : ℝ}
    (hle : singularNevanlinnaIntegral ρ α ≤ ENNReal.ofReal b) :
    Complex.uhpLowerDilation (nevanlinnaGlobalInverse a b ρ) (inversionBoundaryMap a b ρ α) =
      (ENNReal.ofReal (b - (singularNevanlinnaIntegral ρ α).toReal))⁻¹ := by
  rcases hle.eq_or_lt with heq | hlt
  · rw [heq, ENNReal.toReal_ofReal hb.le, sub_self, ENNReal.ofReal_zero, ENNReal.inv_zero]
    by_contra hne
    obtain ⟨L', ω', hω'_pos, hang_ω⟩ :=
      (Complex.uhp_julia_caratheodory_iff (differentiableOn_nevanlinnaGlobalInverse a b hb hρ)
        (mapsTo_nevanlinnaGlobalInverse_uhp a b hb hρ) (inversionBoundaryMap a b ρ α)).mp
        (lt_top_iff_ne_top.mpr hne)
    obtain rfl : L' = α := by
      exact_mod_cast tendsto_nhds_unique hang_ω.tendsto_nontangential.uhpVertical
        (tendsto_nevanlinnaGlobalInverse_vertical a b hb hρ hle)
    have hpos := (hasUHPAngularDerivAt_nevanlinnaGlobalInverse_iff a b hb hρ hle).mpr
      ⟨ω', hω'_pos, hang_ω⟩
    rw [heq, ENNReal.toReal_ofReal hb.le, sub_self] at hpos; exact lt_irrefl _ hpos
  · obtain ⟨c₀, _, hc₀_eq, hdil_eq, _⟩ :=
      (hasUHPAngularDerivAt_nevanlinnaGlobalInverse a b hb hρ hlt).eq_uhpLowerDilation
        (differentiableOn_nevanlinnaGlobalInverse a b hb hρ)
        (mapsTo_nevanlinnaGlobalInverse_uhp a b hb hρ)
    rw [← hdil_eq, show c₀ = (b - (singularNevanlinnaIntegral ρ α).toReal)⁻¹ by
        exact_mod_cast hc₀_eq.symm,
      ENNReal.ofReal_inv_of_pos (sub_pos.mpr (ENNReal.toReal_lt_of_lt_ofReal hlt))]

/-- At a real boundary point `α`, `singularNevanlinnaIntegral ρ α = ENNReal.ofReal b` iff
`Complex.uhpLowerDilation (nevanlinnaGlobalInverse a b ρ) (inversionBoundaryMap a b ρ α) = ⊤`. -/
theorem uhpLowerDilation_nevanlinnaGlobalInverse_eq_top_iff (a b : ℝ) (hb : 0 < b) (hρ : ρ ≠ 0)
    {α : ℝ} (hle : singularNevanlinnaIntegral ρ α ≤ ENNReal.ofReal b) :
    singularNevanlinnaIntegral ρ α = ENNReal.ofReal b ↔
      Complex.uhpLowerDilation (nevanlinnaGlobalInverse a b ρ)
        (inversionBoundaryMap a b ρ α) = ⊤ := by
  rw [uhpLowerDilation_nevanlinnaGlobalInverse_eq a b hb hρ hle, ENNReal.inv_eq_top,
    ENNReal.ofReal_eq_zero, sub_nonpos]
  exact ⟨fun heq ↦ by rw [heq, ENNReal.toReal_ofReal hb.le], fun hge ↦ le_antisymm hle (by
    rw [← ENNReal.ofReal_toReal (hle.trans_lt ENNReal.ofReal_lt_top).ne]
    exact ENNReal.ofReal_le_ofReal hge)⟩

/-- **Tangency of `∂Ω` to `ℝ`**: if `singularNevanlinnaIntegral ρ α < ENNReal.ofReal b`, then
`inversionHeight b ρ x / (x - α) → 0` as `x → α`, `x ≠ α`. -/
theorem tendsto_inversionHeight_div_sub_of_singularNevanlinnaIntegral_lt (a b : ℝ) (hb : 0 < b)
    (hρ : ρ ≠ 0) {α : ℝ} (hlt : singularNevanlinnaIntegral ρ α < ENNReal.ofReal b) :
    Tendsto (fun x : ℝ ↦ inversionHeight b ρ x / (x - α)) (𝓝[≠] α) (𝓝 (0 : ℝ)) := by
  set c : ℝ := b - (singularNevanlinnaIntegral ρ α).toReal
  have hc_pos : 0 < c := sub_pos.mpr (ENNReal.toReal_lt_of_lt_ofReal hlt)
  have hf0 := (inversionHeight_eq_zero_iff_singularNevanlinnaIntegral_le hb hρ α).mpr hlt.le
  rw [Metric.tendsto_nhds]; intro ε hε
  have hcone_lim := Complex.tendsto_uhpNontangentialFilter_iff.mp
    (Complex.hasUHPAngularDerivAt_iff.mp
      (nevanlinnaDifference_hasUHPAngularDerivAt a b hb hρ hlt.le)) (2 / ε) (by positivity)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((((Complex.continuous_re.tendsto (c : ℂ)).comp hcone_lim).eventually
        (Ioi_mem_nhds (a := c / 2) (by simpa using half_lt_self hc_pos))).and
      ((((Complex.continuous_im.tendsto (c : ℂ)).comp hcone_lim).abs).eventually
        (Iio_mem_nhds (by simpa using mul_pos hε (half_pos hc_pos))))))
  have hball_x : ∀ᶠ x : ℝ in 𝓝 α,
      (x : ℂ) + (inversionHeight b ρ x : ℂ) * I ∈ Metric.ball (α : ℂ) r :=
    (Complex.continuous_ofReal.add ((Complex.continuous_ofReal.comp
      (continuous_inversionHeight hb hρ)).mul continuous_const)).continuousAt.tendsto.eventually
      (Metric.isOpen_ball.mem_nhds (by simpa [hf0] using Metric.mem_ball_self (x := (α : ℂ)) hr))
  filter_upwards [nhdsWithin_le_nhds hball_x, self_mem_nhdsWithin] with x hx_ball hx_ne
  rw [Real.dist_eq, sub_zero]; by_contra hge; push Not at hge
  have hx_abs : 0 < |x - α| := abs_pos.mpr (sub_ne_zero.mpr hx_ne)
  have hfx_ge : ε * |x - α| ≤ inversionHeight b ρ x := by
    rw [abs_div, abs_of_nonneg (inversionHeight_nonneg b ρ x)] at hge
    exact (le_div_iff₀ hx_abs).mp hge
  have hfx_pos : 0 < inversionHeight b ρ x := lt_of_lt_of_le (mul_pos hε hx_abs) hfx_ge
  set z : ℂ := (x : ℂ) + (inversionHeight b ρ x : ℂ) * I
  have hz_cone : z ∈ Complex.uhpCone α (2 / ε) := by
    rw [Complex.mem_uhpCone_iff]; refine ⟨by simpa [z] using hfx_pos, ?_⟩
    simp only [z, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, sub_zero, add_zero,
      add_im, mul_im, mul_one, zero_add]
    calc |x - α| = (1 / ε) * (ε * |x - α|) := by field_simp [hε.ne']
      _ ≤ (1 / ε) * inversionHeight b ρ x := by gcongr
      _ < (2 / ε) * inversionHeight b ρ x :=
          mul_lt_mul_of_pos_right (div_lt_div_of_pos_right one_lt_two hε) hfx_pos
  obtain ⟨hq_re, hq_im⟩ := hball (Metric.mem_ball.mp hx_ball) hz_cone
  set r_h := inversionBoundaryMap a b ρ x - inversionBoundaryMap a b ρ α
  set u := x - α; set v := inversionHeight b ρ x
  set q := (nevanlinnaDifference a b ρ z - (inversionBoundaryMap a b ρ α : ℂ)) / (z - (α : ℂ))
  have hq_eq : q = (r_h : ℂ) / ((u : ℂ) + (v : ℂ) * I) := by
    dsimp only [q, z, r_h, u, v]; rw [nevanlinnaDifference_boundary_eq a b hb hρ x]; push_cast
    ring_nf
  have hden : 0 < u ^ 2 + v ^ 2 := by positivity
  have hre : q.re = r_h * u / (u ^ 2 + v ^ 2) := by
    rw [hq_eq, div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re, Complex.normSq_apply]
    simp [div_eq_mul_inv, sq]; ring
  have him : q.im = -(r_h * v) / (u ^ 2 + v ^ 2) := by
    rw [hq_eq, div_eq_mul_inv, Complex.im_ofReal_mul, Complex.inv_im, Complex.normSq_apply]
    simp [div_eq_mul_inv, sq]; ring
  have hratio : ε * |q.re| ≤ |q.im| := by
    rw [hre, him, abs_div, abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos hden,
      abs_of_pos hfx_pos, ← mul_div_assoc, mul_comm ε, mul_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by rwa [mul_comm]) (abs_nonneg r_h)) hden.le
  linarith [mul_lt_mul_of_pos_left (lt_of_lt_of_le (show c / 2 < q.re from hq_re)
    (le_abs_self _)) hε, hratio, show |q.im| < ε * (c / 2) from hq_im]

/-- **Non-tangential curve transfer**: at a real boundary point `α` with positive angular
derivative, for any curve `γ : ℝ → ℂ` eventually in `inversionDomain a b ρ` with `γ t → α`
as `t → 1⁻`, `H (γ t)` approaches `h α` non-tangentially iff `γ t` approaches `α`
non-tangentially. -/
theorem nontangential_transfer_nevanlinnaDifference_iff (a b : ℝ) (hb : 0 < b) (hρ : ρ ≠ 0)
    {α : ℝ} (hlt : singularNevanlinnaIntegral ρ α < ENNReal.ofReal b) {γ : ℝ → ℂ}
    (hγ_dom : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), γ t ∈ inversionDomain a b ρ)
    (hγ_lim : Tendsto γ (𝓝[<] (1 : ℝ)) (𝓝 (α : ℂ))) :
    (∃ δ > (0 : ℝ), ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ),
        nevanlinnaDifference a b ρ (γ t) ∈ Complex.uhpCone (inversionBoundaryMap a b ρ α) δ) ↔
      (∃ δ > (0 : ℝ), ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), γ t ∈ Complex.uhpCone α δ) := by
  have hc_pos : 0 < b - (singularNevanlinnaIntegral ρ α).toReal :=
    sub_pos.mpr (ENNReal.toReal_lt_of_lt_ofReal hlt)
  have hf0 := (inversionHeight_eq_zero_iff_singularNevanlinnaIntegral_le hb hρ α).mpr hlt.le
  have hH_lim : Tendsto (nevanlinnaDifference a b ρ ∘ γ) (𝓝[<] (1 : ℝ))
      (𝓝 (inversionBoundaryMap a b ρ α : ℂ)) := by
    rw [← (by simpa [hf0] using nevanlinnaDifference_boundary_eq a b hb hρ α :
      nevanlinnaDifference a b ρ (α : ℂ) = (inversionBoundaryMap a b ρ α : ℂ))]
    exact ((continuousOn_nevanlinnaDifference a b hb hρ).continuousWithinAt (by
      rw [closure_inversionDomain_eq a b hb hρ, mem_ofPred_eq]; simp [hf0])).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hγ_lim, hγ_dom.mono fun _ h ↦ subset_closure h⟩)
  constructor
  · rintro ⟨δ, hδ, hH_cone⟩
    obtain ⟨δ', hδ', hcone', _⟩ := Complex.tendsto_uhpCone_of_quotient_pos hδ (inv_pos.mpr hc_pos)
      hH_lim hH_cone (hγ_dom.mono fun t ht ↦ by
        dsimp only [Function.comp_apply]
        rw [nevanlinnaGlobalInverse_nevanlinnaDifference a b hb hρ (subset_closure ht)]
        exact (mem_inversionDomain_iff.mp ht).1)
      ((Complex.tendsto_uhpNontangentialFilter_iff.mp (Complex.hasUHPAngularDerivAt_iff.mp
          (hasUHPAngularDerivAt_nevanlinnaGlobalInverse a b hb hρ hlt)) δ hδ).comp
        (tendsto_nhdsWithin_iff.mpr ⟨hH_lim, hH_cone⟩))
    exact ⟨δ', hδ', by
      filter_upwards [hcone', hγ_dom] with t ht hdom
      dsimp only [Function.comp_apply] at ht
      rwa [nevanlinnaGlobalInverse_nevanlinnaDifference a b hb hρ (subset_closure hdom)] at ht⟩
  · rintro ⟨δ, hδ, hγ_cone⟩
    obtain ⟨δ', hδ', hcone', _⟩ := Complex.tendsto_uhpCone_of_quotient_pos hδ hc_pos hγ_lim
      hγ_cone (hγ_dom.mono fun _ ht ↦ (mem_inversionDomain_iff.mp ht).2)
      ((Complex.tendsto_uhpNontangentialFilter_iff.mp (Complex.hasUHPAngularDerivAt_iff.mp
          (nevanlinnaDifference_hasUHPAngularDerivAt a b hb hρ hlt.le)) δ hδ).comp
        (tendsto_nhdsWithin_iff.mpr ⟨hγ_lim, hγ_cone⟩))
    exact ⟨δ', hδ', hcone'⟩

/-! ### Section 3: Boundary Conformality and Real-Analytic Equivalence -/

private lemma norm_one_add_sq_div_sub_sq_le {z : ℂ} {r R s : ℝ} (hr : 0 < r)
    (hsz : r ≤ ‖(s : ℂ) - z‖) (hzR : ‖z‖ ≤ R) :
    ‖((1 + s ^ 2 : ℝ) : ℂ) / ((s : ℂ) - z) ^ 2‖ ≤ (1 + 2 * R ^ 2) / r ^ 2 + 2 := by
  have hR : 0 ≤ R := (norm_nonneg z).trans hzR
  have hs_sq : s ^ 2 ≤ 2 * ‖(s : ℂ) - z‖ ^ 2 + 2 * R ^ 2 := by
    have h1 : |s| ≤ ‖(s : ℂ) - z‖ + R := by
      have h2 := norm_add_le ((s : ℂ) - z) z
      rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h2; linarith
    nlinarith [sq_nonneg (‖(s : ℂ) - z‖ - R), sq_abs s,
      (sq_le_sq₀ (abs_nonneg s) (by positivity)).mpr h1]
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_le_iff₀ (sq_pos_of_pos (lt_of_lt_of_le hr hsz))]
  have hmul := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hr.le (norm_nonneg _)).mpr hsz)
    (by positivity : 0 ≤ (1 + 2 * R ^ 2) / r ^ 2)
  rw [div_mul_cancel₀ _ (sq_pos_of_pos hr).ne'] at hmul; nlinarith

private lemma hasDerivAt_nevanlinnaDifference_of_ae_dist (a b : ℝ) {z₀ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ᵐ s : ℝ ∂ρ, δ ≤ ‖(s : ℂ) - z₀‖) {w : ℂ} (hw : w ∈ Metric.ball z₀ (δ / 2)) :
    HasDerivAt (nevanlinnaDifference a b ρ)
      ((b : ℂ) - ∫ s : ℝ, ((1 + s ^ 2 : ℝ) : ℂ) / ((s : ℂ) - w) ^ 2 ∂ρ) w := by
  set r : ℝ := δ / 2; have hr : 0 < r := half_pos hδ
  have hdb : ∀ z ∈ Metric.ball z₀ r, ∀ s : ℝ, δ ≤ ‖(s : ℂ) - z₀‖ → r ≤ ‖(s : ℂ) - z‖ :=
    fun z hz s hs ↦ by
      have h1 := norm_add_le ((s : ℂ) - z) (z - z₀)
      rw [sub_add_sub_cancel] at h1
      have hz' : ‖z - z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      dsimp only [r] at hz' ⊢; linarith
  have hint_w : Integrable (fun s : ℝ ↦ TauCeti.nevanlinnaKernel w s) ρ :=
    Integrable.of_bound (TauCeti.measurable_nevanlinnaKernel w).aestronglyMeasurable
      (‖w‖ + ‖(1 : ℂ) + w ^ 2‖ / r) (hdist.mono fun s hs ↦ by
        have hsw : (s : ℂ) - w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr (hdb w hw s hs))
        rw [show TauCeti.nevanlinnaKernel w s = w + (1 + w ^ 2) / ((s : ℂ) - w) by
          rw [TauCeti.nevanlinnaKernel_def]; field_simp [hsw]; ring]
        exact (norm_add_le _ _).trans (add_le_add le_rfl (by
          rw [norm_div]; exact div_le_div_of_nonneg_left (norm_nonneg _) hr (hdb w hw s hs))))
  set B : ℝ := (1 + 2 * (‖z₀‖ + r) ^ 2) / r ^ 2 + 2
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun z s ↦ ((1 + s ^ 2 : ℝ) : ℂ) / ((s : ℂ) - z) ^ 2) (bound := fun _ ↦ B)
    (Metric.isOpen_ball.mem_nhds hw)
    (Eventually.of_forall fun z ↦ (TauCeti.measurable_nevanlinnaKernel z).aestronglyMeasurable)
    hint_w ((Complex.measurable_ofReal.comp (by fun_prop)).div
      ((Complex.measurable_ofReal.sub measurable_const).pow_const 2)).aestronglyMeasurable
    (hdist.mono fun s hs z hz ↦ norm_one_add_sq_div_sub_sq_le hr (hdb z hz s hs) (by
      have h1 := norm_add_le (z - z₀) z₀; rw [sub_add_cancel] at h1
      linarith [show ‖z - z₀‖ < r by simpa [Metric.mem_ball, dist_eq_norm] using hz]))
    (integrable_const B) (hdist.mono fun s hs z hz ↦ by
      have hsz : (s : ℂ) - z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr (hdb z hz s hs))
      convert (by simpa using ((hasDerivAt_id z).const_mul (s : ℂ)).const_add (1 : ℂ) :
        HasDerivAt (fun u : ℂ ↦ (1 : ℂ) + (s : ℂ) * u) (s : ℂ) z).div
        ((hasDerivAt_id z).const_sub (s : ℂ)) hsz using 1
      · funext u; simp [TauCeti.nevanlinnaKernel_def, Pi.div_apply]
      · simp only [id_eq]; push_cast; ring)).2
  rw [show nevanlinnaDifference a b ρ =
    fun z : ℂ ↦ ((a : ℂ) + (b : ℂ) * z) - ∫ s : ℝ, TauCeti.nevanlinnaKernel z s ∂ρ from
      funext (nevanlinnaDifference_def a b ρ)]
  exact (by simpa using ((hasDerivAt_id w).const_mul (b : ℂ)).const_add (a : ℂ) :
    HasDerivAt (fun z : ℂ ↦ (a : ℂ) + (b : ℂ) * z) (b : ℂ) w).sub hder

private lemma eqOn_closure_of_eqOn_uhp_globalInverse (a b : ℝ) (hb : 0 < b) (hρ : ρ ≠ 0)
    {s₀ r : ℝ} {ω_ext : ℂ → ℂ} (hω_an : AnalyticOnNhd ℂ ω_ext (Metric.ball (s₀ : ℂ) r))
    (hω_eq : Set.EqOn ω_ext (nevanlinnaGlobalInverse a b ρ)
      (Metric.ball (s₀ : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet)) :
    Set.EqOn ω_ext (nevanlinnaGlobalInverse a b ρ)
      (Metric.ball (s₀ : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}) := fun z ⟨hz_ball, hz_im⟩ ↦ by
  rcases (show 0 ≤ z.im from hz_im).eq_or_lt with h0 | hpos
  · refine tendsto_nhds_unique ((hω_an z hz_ball).continuousAt.tendsto.comp (tendsto_add_mul_I z))
      ((((continuousOn_nevanlinnaGlobalInverse a b hb hρ).continuousWithinAt hz_im).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨tendsto_add_mul_I z,
          eventually_nhdsWithin_of_forall fun η hη ↦ by simp [← h0, hη.le]⟩)).congr' ?_)
    filter_upwards [(tendsto_add_mul_I z).eventually (Metric.isOpen_ball.mem_nhds hz_ball),
      self_mem_nhdsWithin] with η hη_ball hη_pos
    exact (hω_eq ⟨hη_ball, by simpa [← h0] using hη_pos⟩).symm
  · exact hω_eq ⟨hz_ball, hpos⟩

private lemma hasUHPAngularDerivAt_of_analyticExtension_globalInverse (a b : ℝ) (hb : 0 < b)
    (hρ : ρ ≠ 0) {x₀ s₀ r : ℝ} {ω_ext : ℂ → ℂ} (hr : 0 < r) (hf0 : inversionHeight b ρ x₀ = 0)
    (hs₀ : inversionBoundaryMap a b ρ x₀ = s₀)
    (hω_an : AnalyticOnNhd ℂ ω_ext (Metric.ball (s₀ : ℂ) r))
    (hω_eq : Set.EqOn ω_ext (nevanlinnaGlobalInverse a b ρ)
      (Metric.ball (s₀ : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ deriv ω_ext (s₀ : ℂ) = (c₀ : ℂ) := by
  have hωs₀ : ω_ext (s₀ : ℂ) = (x₀ : ℂ) := by
    rw [eqOn_closure_of_eqOn_uhp_globalInverse a b hb hρ hω_an hω_eq
      ⟨Metric.mem_ball_self hr, by simp⟩, ← hs₀]
    simpa [hf0] using nevanlinnaGlobalInverse_inversionBoundaryMap a b hb hρ x₀
  have hle_uhp := Complex.uhpNontangentialFilter_le_nhdsWithin_upperHalfPlaneSet s₀
  have hang : Complex.HasUHPAngularDerivAt (nevanlinnaGlobalInverse a b ρ) s₀ x₀
      (deriv ω_ext (s₀ : ℂ)) := by
    rw [Complex.hasUHPAngularDerivAt_iff]
    refine ((hasDerivAt_iff_tendsto_slope.mp (hω_an (s₀ : ℂ)
      (Metric.mem_ball_self hr)).differentiableAt.hasDerivAt).mono_left
      (hle_uhp.trans (nhdsWithin_mono _ fun z hz h0 ↦
        (ne_of_gt (show 0 < z.im from hz)) (by simpa using congrArg Complex.im h0)))).congr' ?_
    filter_upwards [hle_uhp (nhdsWithin_le_nhds (Metric.ball_mem_nhds (s₀ : ℂ) hr)),
      hle_uhp self_mem_nhdsWithin] with z hz_ball hz_uhp
    simp only [slope_def_field, hω_eq ⟨hz_ball, hz_uhp⟩, hωs₀]
  obtain ⟨c₀, hc₀_pos, hc₀_eq, _, _⟩ := hang.eq_uhpLowerDilation
    (differentiableOn_nevanlinnaGlobalInverse a b hb hρ)
    (mapsTo_nevanlinnaGlobalInverse_uhp a b hb hρ)
  exact ⟨c₀, hc₀_pos, hc₀_eq⟩

private lemma exists_analyticExtension_nevanlinnaGlobalInverse_of_extension (a b : ℝ) (hb : 0 < b)
    (hρ : ρ ≠ 0) {x₀ r₀ : ℝ} {H_ext : ℂ → ℂ} (hr₀ : 0 < r₀)
    (hH_an : AnalyticOnNhd ℂ H_ext
      (Metric.ball ((x₀ : ℂ) + (inversionHeight b ρ x₀ : ℂ) * I) r₀))
    (hH_eq : Set.EqOn H_ext (nevanlinnaDifference a b ρ)
      (Metric.ball ((x₀ : ℂ) + (inversionHeight b ρ x₀ : ℂ) * I) r₀ ∩
        closure (inversionDomain a b ρ)))
    (hderiv : deriv H_ext ((x₀ : ℂ) + (inversionHeight b ρ x₀ : ℂ) * I) ≠ 0) :
    ∃ r > (0 : ℝ), ∃ ω_ext : ℂ → ℂ,
      AnalyticOnNhd ℂ ω_ext (Metric.ball (inversionBoundaryMap a b ρ x₀ : ℂ) r) ∧
      Set.EqOn ω_ext (nevanlinnaGlobalInverse a b ρ)
        (Metric.ball (inversionBoundaryMap a b ρ x₀ : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}) := by
  set z₀ : ℂ := (x₀ : ℂ) + (inversionHeight b ρ x₀ : ℂ) * I
  set s₀ : ℝ := inversionBoundaryMap a b ρ x₀
  have hHz₀ : H_ext z₀ = (s₀ : ℂ) := by
    rw [hH_eq ⟨Metric.mem_ball_self hr₀, by
      rw [closure_inversionDomain_eq a b hb hρ, mem_ofPred_eq]; simp [z₀]⟩]
    exact nevanlinnaDifference_boundary_eq a b hb hρ x₀
  have hH_at : AnalyticAt ℂ H_ext z₀ := hH_an z₀ (Metric.mem_ball_self hr₀)
  let ω_loc := hH_at.hasStrictDerivAt.localInverse H_ext (deriv H_ext z₀) z₀ hderiv
  obtain ⟨r₁, hr₁, hω_an⟩ := Metric.eventually_nhds_iff.mp
    (show AnalyticAt ℂ ω_loc (s₀ : ℂ) by
      rw [← hHz₀]; exact hH_at.analyticAt_localInverse hderiv).eventually_analyticAt
  obtain ⟨ε, hε, hleft⟩ := Metric.eventually_nhds_iff.mp
    (hH_at.hasStrictDerivAt.eventually_left_inverse hderiv)
  have hcont := ((continuousOn_nevanlinnaGlobalInverse a b hb hρ).continuousWithinAt
    (by simp : (s₀ : ℂ) ∈ {z : ℂ | 0 ≤ z.im})).tendsto
  rw [nevanlinnaGlobalInverse_inversionBoundaryMap a b hb hρ x₀] at hcont
  obtain ⟨r₂, hr₂, hω_near⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hcont.eventually (Metric.ball_mem_nhds z₀ (lt_min hr₀ hε))))
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ω_loc,
    fun w hw ↦ hω_an (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_left _ _)),
    fun w ⟨hw_ball, hw_im⟩ ↦ ?_⟩
  have hωw := hω_near (lt_of_lt_of_le (Metric.mem_ball.mp hw_ball) (min_le_right _ _)) hw_im
  have hl := hleft (Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _) hωw))
  rwa [hH_eq ⟨Metric.ball_subset_ball (min_le_left _ _) hωw,
    (bijOn_nevanlinnaGlobalInverse_closure a b hb hρ).mapsTo hw_im⟩,
    nevanlinnaDifference_nevanlinnaGlobalInverse a b hb hρ hw_im] at hl

/-- For every `x ∈ inversionPosSet b ρ`, the complex derivative of `nevanlinnaDifference a b ρ`
at `x + f(x) * I ∈ ∂Ω ∩ ℂ⁺` has strictly positive real part. -/
theorem re_deriv_nevanlinnaDifference_boundary_pos (a b : ℝ) (hb : 0 < b) (hρ : ρ ≠ 0) {x : ℝ}
    (hx : x ∈ inversionPosSet b ρ) :
    0 < (deriv (nevanlinnaDifference a b ρ) ((x : ℂ) + (inversionHeight b ρ x : ℂ) * I)).re := by
  set y : ℝ := inversionHeight b ρ x; have hy : 0 < y := mem_inversionPosSet_iff.mp hx
  set z₀ : ℂ := (x : ℂ) + (y : ℂ) * I
  have hdist : ∀ s : ℝ, y ≤ ‖(s : ℂ) - z₀‖ := fun s ↦ by
    simpa [z₀, abs_of_pos hy] using Complex.abs_im_le_norm ((s : ℂ) - z₀)
  have hder := hasDerivAt_nevanlinnaDifference_of_ae_dist a b (ρ := ρ) hy (ae_of_all _ hdist)
    (Metric.mem_ball_self (half_pos hy))
  set B : ℝ := (1 + 2 * ‖z₀‖ ^ 2) / y ^ 2 + 2
  have hint_C : Integrable (fun s : ℝ ↦ ((1 + s ^ 2 : ℝ) : ℂ) / ((s : ℂ) - z₀) ^ 2) ρ :=
    Integrable.of_bound ((Complex.measurable_ofReal.comp (by fun_prop)).div
      ((Complex.measurable_ofReal.sub measurable_const).pow_const 2)).aestronglyMeasurable B
      (ae_of_all _ fun s ↦ norm_one_add_sq_div_sub_sq_le hy (hdist s) le_rfl)
  have hint_P : Integrable (fun s : ℝ ↦ (1 + s ^ 2) / ((x - s) ^ 2 + y ^ 2)) ρ :=
    Integrable.of_bound
      (Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity).aestronglyMeasurable B
      (ae_of_all _ fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
          show (x - s) ^ 2 + y ^ 2 = ‖(s : ℂ) - z₀‖ ^ 2 by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [z₀, sq]; ring]
        have h := norm_one_add_sq_div_sub_sq_le hy (hdist s) le_rfl
        rwa [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h)
  have hint_re : Integrable (fun s : ℝ ↦ (((1 + s ^ 2 : ℝ) : ℂ) / ((s : ℂ) - z₀) ^ 2).re) ρ := by
    simpa [Complex.reCLM_apply] using Complex.reCLM.integrable_comp hint_C
  have hdiff_pos : ∀ s : ℝ, 0 < (1 + s ^ 2) / ((x - s) ^ 2 + y ^ 2) -
      (((1 + s ^ 2 : ℝ) : ℂ) / ((s : ℂ) - z₀) ^ 2).re := fun s ↦ by
    have hre_id : (((1 + s ^ 2 : ℝ) : ℂ) / ((s : ℂ) - z₀) ^ 2).re =
        (1 + s ^ 2) * ((x - s) ^ 2 - y ^ 2) / ((x - s) ^ 2 + y ^ 2) ^ 2 := by
      rw [show ((s : ℂ) - z₀) ^ 2 =
          ((((x - s) ^ 2 - y ^ 2 : ℝ) : ℂ)) + (((2 * (x - s) * y : ℝ) : ℂ)) * I by
        apply Complex.ext <;> simp [z₀, sq] <;> ring,
        div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re, Complex.normSq_apply]
      have hns : ((x - s) ^ 2 - y ^ 2) * ((x - s) ^ 2 - y ^ 2) +
          (2 * (x - s) * y) * (2 * (x - s) * y) = ((x - s) ^ 2 + y ^ 2) ^ 2 := by ring
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, sub_zero, add_zero,
        add_im, mul_im, mul_one, zero_add, hns]; ring
    rw [hre_id, show (1 + s ^ 2) / ((x - s) ^ 2 + y ^ 2) -
        (1 + s ^ 2) * ((x - s) ^ 2 - y ^ 2) / ((x - s) ^ 2 + y ^ 2) ^ 2 =
        (1 + s ^ 2) * (2 * y ^ 2) / ((x - s) ^ 2 + y ^ 2) ^ 2 by
      field_simp [(by positivity : 0 < ((x - s) ^ 2 + y ^ 2) ^ 2).ne']; ring]
    positivity
  have hint_pos := (integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun s ↦ (hdiff_pos s).le) (hint_P.sub hint_re)).mpr (by
      rw [show (Function.support fun s : ℝ ↦ (1 + s ^ 2) / ((x - s) ^ 2 + y ^ 2) -
          (((1 + s ^ 2 : ℝ) : ℂ) / ((s : ℂ) - z₀) ^ 2).re) = univ from
        eq_univ_of_forall fun s ↦ (hdiff_pos s).ne', Measure.measure_univ_pos]; exact hρ)
  rw [integral_sub hint_P hint_re, ← poissonNevanlinnaIntegral_def,
    poissonNevanlinnaIntegral_inversionHeight hb hρ hx] at hint_pos
  rw [hder.deriv, Complex.sub_re, Complex.ofReal_re,
    show (∫ s : ℝ, ((1 + s ^ 2 : ℝ) : ℂ) / ((s : ℂ) - z₀) ^ 2 ∂ρ).re =
      ∫ s : ℝ, (((1 + s ^ 2 : ℝ) : ℂ) / ((s : ℂ) - z₀) ^ 2).re ∂ρ by
      simpa using (Complex.reCLM.integral_comp_comm hint_C).symm]
  linarith

/-- Conformality of `nevanlinnaDifference a b ρ` at `x + f(x) * I ∈ ∂Ω ∩ ℂ⁺` for every
`x ∈ inversionPosSet b ρ`. -/
theorem analyticAt_nevanlinnaDifference_boundary_of_mem_inversionPosSet (a b : ℝ) (hb : 0 < b)
    (hρ : ρ ≠ 0) {x : ℝ} (hx : x ∈ inversionPosSet b ρ) :
    AnalyticAt ℂ (nevanlinnaDifference a b ρ) ((x : ℂ) + (inversionHeight b ρ x : ℂ) * I) ∧
      deriv (nevanlinnaDifference a b ρ) ((x : ℂ) + (inversionHeight b ρ x : ℂ) * I) ≠ 0 :=
  ⟨(differentiableOn_nevanlinnaDifference a b ρ).analyticAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds
        (by simpa using mem_inversionPosSet_iff.mp hx)),
    fun h0 ↦ by
      have hpos := re_deriv_nevanlinnaDifference_boundary_pos a b hb hρ hx
      rw [h0, Complex.zero_re] at hpos; exact lt_irrefl _ hpos⟩

/-- For every `x ∈ inversionPosSet b ρ`, `nevanlinnaGlobalInverse a b ρ` extends analytically
to an open ball around `inversionBoundaryMap a b ρ x`, agreeing with it on `ℂ⁺` near `h(x)`. -/
theorem exists_analyticExtension_nevanlinnaGlobalInverse_of_mem_inversionPosSet (a b : ℝ)
    (hb : 0 < b) (hρ : ρ ≠ 0) {x : ℝ} (hx : x ∈ inversionPosSet b ρ) :
    ∃ r > (0 : ℝ), ∃ ω_ext : ℂ → ℂ,
      AnalyticOnNhd ℂ ω_ext (Metric.ball (inversionBoundaryMap a b ρ x : ℂ) r) ∧
      Set.EqOn ω_ext (nevanlinnaGlobalInverse a b ρ)
        (Metric.ball (inversionBoundaryMap a b ρ x : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet) := by
  obtain ⟨hH_an, hH_ne⟩ :=
    analyticAt_nevanlinnaDifference_boundary_of_mem_inversionPosSet a b hb hρ hx
  obtain ⟨r₀, hr₀, hH_ball⟩ := Metric.eventually_nhds_iff.mp hH_an.eventually_analyticAt
  obtain ⟨r, hr, ω_ext, hω_an, hω_eq⟩ :=
    exists_analyticExtension_nevanlinnaGlobalInverse_of_extension a b hb hρ hr₀
      (fun z hz ↦ hH_ball (Metric.mem_ball.mp hz)) (fun _ _ ↦ rfl) hH_ne
  exact ⟨r, hr, ω_ext, hω_an, fun z hz ↦ hω_eq ⟨hz.1, le_of_lt (show 0 < z.im from hz.2)⟩⟩

/-- For any open set `S ⊆ (closure (inversionPosSet b ρ))ᶜ`, `ρ S = 0`. -/
theorem measure_eq_zero_of_subset_compl_closure_inversionPosSet {b : ℝ} (hb : 0 < b) (hρ : ρ ≠ 0)
    {S : Set ℝ} (hS_open : IsOpen S) (hS : S ⊆ (closure (inversionPosSet b ρ))ᶜ) : ρ S = 0 := by
  let I : Type := {p : ℚ × ℚ // p.1 < p.2 ∧ Ioo (p.1 : ℝ) (p.2 : ℝ) ⊆ S}
  have hS_eq : S = ⋃ p : I, Ioo (p.1.1 : ℝ) (p.1.2 : ℝ) := by
    ext x; simp only [mem_iUnion]; constructor
    · intro hx; obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS_open x hx
      obtain ⟨q₁, _, hq₁⟩ := exists_rat_btwn (sub_lt_self x hε)
      obtain ⟨q₂, hq₂, _⟩ := exists_rat_btwn (lt_add_of_pos_right x hε)
      exact ⟨⟨(q₁, q₂), by exact_mod_cast hq₁.trans hq₂, fun y hy ↦ hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)⟩, hq₁, hq₂⟩
    · rintro ⟨⟨⟨_, _⟩, _, hsub⟩, hx⟩; exact hsub hx
  rw [hS_eq]
  exact measure_iUnion_null fun ⟨⟨q₁, q₂⟩, hq, hsub⟩ ↦
    measure_Ioo_eq_zero_of_iSup_singularNevanlinnaIntegral_lt_top (by exact_mod_cast hq)
      ((iSup₂_le fun x hx ↦ (inversionHeight_eq_zero_iff_singularNevanlinnaIntegral_le hb hρ x).mp
        (le_antisymm (not_lt.mp (mem_inversionPosSet_iff.not.mp fun hV ↦
          hS (hsub hx) (subset_closure hV))) (inversionHeight_nonneg b ρ x))).trans_lt
        ENNReal.ofReal_lt_top)

private lemma nevanlinnaDifference_conj (a b : ℝ) (ρ : Measure ℝ) (z : ℂ) :
    nevanlinnaDifference a b ρ (starRingEnd ℂ z) =
      starRingEnd ℂ (nevanlinnaDifference a b ρ z) := by
  rw [nevanlinnaDifference_def, nevanlinnaDifference_def, map_sub, map_add, map_mul,
    conj_ofReal, conj_ofReal, ← integral_conj]
  congr 2; ext s
  rw [TauCeti.nevanlinnaKernel_def, TauCeti.nevanlinnaKernel_def, map_div₀, map_add, map_one,
    map_mul, map_sub, conj_ofReal]

private lemma singularNevanlinnaIntegral_lt_of_mem_open_compl_closure {b : ℝ} (hb : 0 < b)
    (hρ : ρ ≠ 0) {S : Set ℝ} (hS_open : IsOpen S) (hS : S ⊆ (closure (inversionPosSet b ρ))ᶜ)
    {x : ℝ} (hx : x ∈ S) :
    singularNevanlinnaIntegral ρ x < ENNReal.ofReal b := by
  have hρS := measure_eq_zero_of_subset_compl_closure_inversionPosSet hb hρ hS_open hS
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS_open x hx
  set δ : ℝ := ε / 2; have hδ : 0 < δ := half_pos hε
  have hpt : ∀ t ∈ S, singularNevanlinnaIntegral ρ t ≤ ENNReal.ofReal b ∧
      Integrable (fun s : ℝ ↦ (1 + s ^ 2) / (t - s) ^ 2) ρ ∧
      ∫ s : ℝ, (1 + s ^ 2) / (t - s) ^ 2 ∂ρ = (singularNevanlinnaIntegral ρ t).toReal := by
    intro t ht
    have hle := (inversionHeight_eq_zero_iff_singularNevanlinnaIntegral_le hb hρ t).mp
      (le_antisymm (not_lt.mp (mem_inversionPosSet_iff.not.mp fun hV ↦ hS ht (subset_closure hV)))
        (inversionHeight_nonneg b ρ t))
    obtain ⟨_, hi, hr⟩ := integrable_nevanlinnaBoundaryKernel_of_singularNevanlinnaIntegral_lt_top
      (hle.trans_lt ENNReal.ofReal_lt_top)
    exact ⟨hle, hi, hr⟩
  obtain ⟨hgx_le, hint_x, hto_x⟩ := hpt x hx
  obtain ⟨hgxm_le, hint_xm, hto_xm⟩ := hpt (x - δ) (hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
    exact half_lt_self hε))
  obtain ⟨hgxp_le, hint_xp, hto_xp⟩ := hpt (x + δ) (hball (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]; exact half_lt_self hε))
  have hae_pos : ∀ᵐ s : ℝ ∂ρ, 0 < ((1 + s ^ 2) / (x - δ - s) ^ 2 + (1 + s ^ 2) / (x + δ - s) ^ 2) -
      2 * ((1 + s ^ 2) / (x - s) ^ 2) :=
    (show ∀ᵐ s : ℝ ∂ρ, s ∉ S by rw [ae_iff]; convert hρS using 2; ext s; simp).mono fun s hs ↦ by
      have hdist_ge : ε ≤ |s - x| := by
        by_contra hlt; push Not at hlt; exact hs (hball (by rwa [Metric.mem_ball, Real.dist_eq]))
      set u : ℝ := x - s
      have hu_gt : δ < |u| := by have := abs_sub_comm x s; dsimp only [δ, u]; linarith
      have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hu_gt; linarith
      have hum_ne : u - δ ≠ 0 := fun h0 ↦ by
        rw [sub_eq_zero.mp h0, abs_of_pos hδ] at hu_gt; exact lt_irrefl _ hu_gt
      have hup_ne : u + δ ≠ 0 := fun h0 ↦ by
        rw [eq_neg_of_add_eq_zero_left h0, abs_neg, abs_of_pos hδ] at hu_gt; exact lt_irrefl _ hu_gt
      rw [show x - δ - s = u - δ by dsimp only [u]; ring,
        show x + δ - s = u + δ by dsimp only [u]; ring,
        show (1 + s ^ 2) / (u - δ) ^ 2 + (1 + s ^ 2) / (u + δ) ^ 2 - 2 * ((1 + s ^ 2) / u ^ 2) =
          (1 + s ^ 2) * (2 * δ ^ 2 * (3 * u ^ 2 - δ ^ 2)) / (u ^ 2 * (u - δ) ^ 2 * (u + δ) ^ 2) by
          field_simp [hu_ne, hum_ne, hup_ne]; ring]
      have h3 : 0 < 3 * u ^ 2 - δ ^ 2 := by
        linarith [sq_pos_of_pos hδ, sq_abs u ▸ (sq_lt_sq' (by linarith [abs_nonneg u]) hu_gt)]
      have hden : 0 < u ^ 2 * (u - δ) ^ 2 * (u + δ) ^ 2 := by positivity
      positivity
  have hadd : Integrable (fun s : ℝ ↦
      (1 + s ^ 2) / (x - δ - s) ^ 2 + (1 + s ^ 2) / (x + δ - s) ^ 2) ρ := hint_xm.add hint_xp
  have hmul : Integrable (fun s : ℝ ↦ 2 * ((1 + s ^ 2) / (x - s) ^ 2)) ρ := hint_x.const_mul 2
  have hsupp_ae : (Function.support fun s : ℝ ↦
      ((1 + s ^ 2) / (x - δ - s) ^ 2 + (1 + s ^ 2) / (x + δ - s) ^ 2) -
        2 * ((1 + s ^ 2) / (x - s) ^ 2)) =ᵐ[ρ] univ :=
    Filter.eventuallyEqSet_univ.mpr (hae_pos.mono fun _ h ↦ h.ne')
  have hpos_int := (integral_pos_iff_support_of_nonneg_ae (hae_pos.mono fun _ h ↦ h.le)
    (hadd.sub hmul)).mpr (by rw [measure_congr hsupp_ae, Measure.measure_univ_pos]; exact hρ)
  rw [integral_sub hadd hmul, integral_add hint_xm hint_xp, integral_const_mul,
    hto_xm, hto_xp, hto_x] at hpos_int
  rw [← ENNReal.ofReal_toReal (hgx_le.trans_lt ENNReal.ofReal_lt_top).ne]
  exact (ENNReal.ofReal_lt_ofReal_iff hb).mpr (by
    linarith [ENNReal.toReal_le_of_le_ofReal hb.le hgxm_le,
      ENNReal.toReal_le_of_le_ofReal hb.le hgxp_le])

/-- **Schwarz-reflection continuation across `S ⊆ (closure (inversionPosSet b ρ))ᶜ`**:
`nevanlinnaDifference a b ρ` is analytic on `{z : ℂ | z.im ≠ 0 ∨ z.re ∈ S}`, satisfies
`H (conj z) = conj (H z)` identically, and has strictly positive real derivative
`b - (singularNevanlinnaIntegral ρ x).toReal > 0` at every `x ∈ S`. -/
theorem analyticOnNhd_nevanlinnaDifference_of_subset_compl_closure_inversionPosSet (a b : ℝ)
    (hb : 0 < b) (hρ : ρ ≠ 0) {S : Set ℝ} (hS_open : IsOpen S)
    (hS : S ⊆ (closure (inversionPosSet b ρ))ᶜ) :
    AnalyticOnNhd ℂ (nevanlinnaDifference a b ρ) {z : ℂ | z.im ≠ 0 ∨ z.re ∈ S} ∧
      (∀ z : ℂ, nevanlinnaDifference a b ρ (starRingEnd ℂ z) =
        starRingEnd ℂ (nevanlinnaDifference a b ρ z)) ∧
      ∀ x ∈ S, deriv (nevanlinnaDifference a b ρ) (x : ℂ) =
          (((b - (singularNevanlinnaIntegral ρ x).toReal : ℝ)) : ℂ) ∧
        0 < b - (singularNevanlinnaIntegral ρ x).toReal := by
  have hae_notS : ∀ᵐ s : ℝ ∂ρ, s ∉ S := by
    rw [ae_iff]; convert measure_eq_zero_of_subset_compl_closure_inversionPosSet hb hρ hS_open hS
      using 2; ext s; simp
  have hH_an : AnalyticOnNhd ℂ (nevanlinnaDifference a b ρ) {z : ℂ | z.im ≠ 0 ∨ z.re ∈ S} := by
    intro z₀ hz₀; rcases hz₀ with hne | hmem
    · have hδ : 0 < |z₀.im| := abs_pos.mpr hne
      exact DifferentiableOn.analyticAt (fun w hw ↦ (hasDerivAt_nevanlinnaDifference_of_ae_dist
        a b hδ (ae_of_all _ fun s ↦ by simpa using Complex.abs_im_le_norm ((s : ℂ) - z₀))
        hw).differentiableAt.differentiableWithinAt)
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hδ)))
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS_open z₀.re hmem
      have hdist : ∀ᵐ s : ℝ ∂ρ, ε ≤ ‖(s : ℂ) - z₀‖ := hae_notS.mono fun s hs ↦
        (show ε ≤ |s - z₀.re| from by
          by_contra hlt; push Not at hlt
          exact hs (hball (by rwa [Metric.mem_ball, Real.dist_eq]))).trans
          (by simpa using Complex.abs_re_le_norm ((s : ℂ) - z₀))
      exact DifferentiableOn.analyticAt (fun w hw ↦ (hasDerivAt_nevanlinnaDifference_of_ae_dist
        a b hε hdist hw).differentiableAt.differentiableWithinAt)
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hε)))
  refine ⟨hH_an, nevanlinnaDifference_conj a b ρ, fun x hx ↦ ?_⟩
  have hlt := singularNevanlinnaIntegral_lt_of_mem_open_compl_closure hb hρ hS_open hS hx
  have hHx : nevanlinnaDifference a b ρ (x : ℂ) = (inversionBoundaryMap a b ρ x : ℂ) := by
    simpa [(inversionHeight_eq_zero_iff_singularNevanlinnaIntegral_le hb hρ x).mpr hlt.le] using
      nevanlinnaDifference_boundary_eq a b hb hρ x
  have hq1 : Tendsto (fun η : ℝ ↦ (nevanlinnaDifference a b ρ ((x : ℂ) + (η : ℂ) * I) -
      (inversionBoundaryMap a b ρ x : ℂ)) / ((η : ℂ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 (deriv (nevanlinnaDifference a b ρ) (x : ℂ))) :=
    ((hasDerivAt_iff_tendsto_slope.mp (hH_an (x : ℂ)
      (Or.inr (by simpa using hx))).differentiableAt.hasDerivAt).comp
      (tendsto_add_mul_I_nhdsNE (x : ℂ))).congr' (eventually_nhdsWithin_of_forall fun _ _ ↦ by
        simp [slope_def_field, add_sub_cancel_left, hHx])
  exact ⟨tendsto_nhds_unique hq1 (by simpa only [add_sub_cancel_left] using
      (Complex.hasUHPAngularDerivAt_iff.mp
        (nevanlinnaDifference_hasUHPAngularDerivAt a b hb hρ hlt.le)).uhpVertical),
    sub_pos.mpr (ENNReal.toReal_lt_of_lt_ofReal hlt)⟩

/-- For any open set `S ⊆ (closure (inversionPosSet b ρ))ᶜ`, `nevanlinnaGlobalInverse a b ρ`
extends analytically across `inversionBoundaryMap a b ρ '' S` by Schwarz reflection, agreeing with
`nevanlinnaGlobalInverse a b ρ` on `ℂ⁺` and satisfying `ω_ext (h x) = x` for all `x ∈ S`. -/
theorem exists_analyticExtension_nevanlinnaGlobalInverse_of_compl_closure_posSet (a b : ℝ)
    (hb : 0 < b) (hρ : ρ ≠ 0) {S : Set ℝ} (hS_open : IsOpen S)
    (hS : S ⊆ (closure (inversionPosSet b ρ))ᶜ) :
    ∃ W : Set ℂ, ∃ ω_ext : ℂ → ℂ, IsOpen W ∧
      UpperHalfPlane.upperHalfPlaneSet ∪ (Complex.ofReal '' (inversionBoundaryMap a b ρ '' S)) ⊆ W ∧
      AnalyticOnNhd ℂ ω_ext W ∧
      Set.EqOn ω_ext (nevanlinnaGlobalInverse a b ρ) UpperHalfPlane.upperHalfPlaneSet ∧
      ∀ x ∈ S, ω_ext (inversionBoundaryMap a b ρ x : ℂ) = (x : ℂ) := by
  set W : Set ℂ := {z : ℂ | z.im ≠ 0 ∨ z.re ∈ inversionBoundaryMap a b ρ '' S}
  have hW_open : IsOpen W := (isOpen_ne_fun Complex.continuous_im continuous_const).union
    (((inversionBoundaryHomeomorph a b ρ hb hρ).isOpenMap S hS_open).preimage Complex.continuous_re)
  have hf0_on : ∀ x ∈ S, inversionHeight b ρ x = 0 := fun x hx ↦
    le_antisymm (not_lt.mp (mem_inversionPosSet_iff.not.mp fun hV ↦ hS hx (subset_closure hV)))
      (inversionHeight_nonneg b ρ x)
  have hS_diff : DifferentiableOn ℂ (TauCeti.schwarzReflection (nevanlinnaGlobalInverse a b ρ)) W :=
    TauCeti.differentiableOn_schwarzReflection_of_symmetric hW_open
      (fun _ hz ↦ hz.imp (fun h ↦ by simpa using h) (fun h ↦ by simpa using h))
      ((continuousOn_nevanlinnaGlobalInverse a b hb hρ).mono inter_subset_right)
      ((differentiableOn_nevanlinnaGlobalInverse a b hb hρ).mono inter_subset_right)
      (fun z hzW hz_im ↦ by
        rcases hzW with hne | ⟨x, hxS, hx_eq⟩
        · exact absurd hz_im hne
        · rw [eq_ofReal_re_of_im_eq_zero hz_im, ← hx_eq,
            nevanlinnaGlobalInverse_inversionBoundaryMap a b hb hρ x, hf0_on x hxS]; simp)
  refine ⟨W, TauCeti.schwarzReflection (nevanlinnaGlobalInverse a b ρ), hW_open, ?_,
    hS_diff.analyticOnNhd hW_open,
    fun z hz ↦ TauCeti.schwarzReflection_of_im_nonneg (le_of_lt (show 0 < z.im from hz)),
    fun x hx ↦ by
      rw [TauCeti.schwarzReflection_of_im_zero (by simp),
        nevanlinnaGlobalInverse_inversionBoundaryMap a b hb hρ x, hf0_on x hx]; simp⟩
  rintro z (hz_uhp | ⟨s, hs, rfl⟩)
  · exact Or.inl (ne_of_gt (show 0 < z.im from hz_uhp))
  · exact Or.inr (by simpa using hs)

private lemma deriv_ne_zero_of_analytic_maps_uhp {h_C : ℂ → ℂ} {x₀ s₀ δ : ℝ} (hδ : 0 < δ)
    (hh_an : AnalyticAt ℂ h_C (x₀ : ℂ)) (hh_x₀ : h_C (x₀ : ℂ) = (s₀ : ℂ))
    (hh_mono : ∀ t ∈ Ioo x₀ (x₀ + δ), s₀ < (h_C (t : ℂ)).re ∧ (h_C (t : ℂ)).im = 0)
    (hh_uhp : ∀ t ∈ Metric.ball (x₀ : ℂ) δ, 0 < t.im → 0 < (h_C t).im) :
    deriv h_C (x₀ : ℂ) ≠ 0 := by
  intro hderiv0
  have hnot_zero : ¬ (∀ᶠ t : ℂ in 𝓝 (x₀ : ℂ), (fun t : ℂ ↦ h_C t - (s₀ : ℂ)) t = 0) := by
    intro h0; obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp h0
    set t : ℝ := x₀ + min (r / 2) (δ / 2)
    have ht_gt : x₀ < t := by dsimp only [t]; linarith [lt_min (half_pos hr) (half_pos hδ)]
    have heq := congrArg Complex.re (sub_eq_zero.mp (hball (by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr ht_gt)]; dsimp only [t]; linarith [min_le_left (r / 2) (δ / 2)])))
    simp only [Complex.ofReal_re] at heq
    exact (hh_mono t ⟨ht_gt, by dsimp only [t]; linarith [min_le_right (r / 2) (δ / 2)]⟩).1.ne' heq
  obtain ⟨n, g, hg_an, hg_ne, hfac⟩ :=
    ((hh_an.sub analyticAt_const).exists_eventuallyEq_pow_smul_ne_zero_iff).mpr hnot_zero
  have hn_ne0 : n ≠ 0 := by
    rintro rfl; have h0 := hfac.self_of_nhds; simp [hh_x₀] at h0; exact hg_ne h0.symm
  have hn_ne1 : n ≠ 1 := by
    rintro rfl
    have h1 := ((hasDerivAt_id (x₀ : ℂ)).sub_const (x₀ : ℂ)).mul hg_an.differentiableAt.hasDerivAt
    simp only [id_eq, sub_self, one_mul, zero_mul, add_zero] at h1
    have h2 : HasDerivAt (fun t : ℂ ↦ h_C t - (s₀ : ℂ)) (deriv h_C (x₀ : ℂ)) (x₀ : ℂ) := by
      simpa using hh_an.differentiableAt.hasDerivAt.sub_const (s₀ : ℂ)
    exact hg_ne (((h1.congr_of_eventuallyEq (hfac.mono fun t ht ↦ by
      simpa [pow_one, smul_eq_mul] using ht)).unique h2).trans hderiv0)
  have hn_ge2 : 2 ≤ n := by omega
  have hr0 : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hreal_ray : Tendsto (fun r : ℝ ↦ ((x₀ + r : ℝ) : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (x₀ : ℂ)) := by
    simpa [Complex.ofReal_add] using tendsto_const_nhds.add hr0
  have hg_pos : (g (x₀ : ℂ)).im = 0 ∧ 0 < (g (x₀ : ℂ)).re := by
    have hreal_lim := hg_an.continuousAt.tendsto.comp hreal_ray
    have hpos_ev : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
        (g ((x₀ + r : ℝ) : ℂ)).im = 0 ∧ 0 < (g ((x₀ + r : ℝ) : ℂ)).re := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ),
        hreal_ray.eventually hfac] with r hr_pos hr_lt hr_eq
      have hm := hh_mono (x₀ + r) ⟨by linarith [show 0 < r from hr_pos],
        by linarith [show r < δ from hr_lt]⟩
      have hr_pow : (r : ℂ) ^ n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos))
      have hg_val : g ((x₀ + r : ℝ) : ℂ) =
          ((((h_C ((x₀ + r : ℝ) : ℂ)).re - s₀) / r ^ n : ℝ) : ℂ) := by
        rw [Pi.sub_apply, Complex.ofReal_add, add_sub_cancel_left, smul_eq_mul] at hr_eq
        apply mul_left_cancel₀ hr_pow
        rw [Complex.ofReal_add] at hm ⊢
        rw [← hr_eq, eq_ofReal_re_of_im_eq_zero hm.2]
        push_cast
        rw [mul_div_cancel₀ _ hr_pow]
        simp only [Complex.ofReal_re]
      rw [hg_val, Complex.ofReal_im, Complex.ofReal_re]
      exact ⟨rfl, div_pos (sub_pos.mpr hm.1) (pow_pos hr_pos n)⟩
    have him0 : (g (x₀ : ℂ)).im = 0 := tendsto_nhds_unique
      ((Complex.continuous_im.tendsto _).comp hreal_lim)
      (tendsto_const_nhds.congr' (hpos_ev.mono fun _ h ↦ h.1.symm))
    exact ⟨him0, lt_of_le_of_ne (ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hreal_lim)
      (hpos_ev.mono fun _ h ↦ h.2.le)) fun h0 ↦ hg_ne (Complex.ext h0.symm him0)⟩
  set θ : ℝ := 3 * Real.pi / (2 * (n : ℝ)); set u : ℂ := Complex.exp ((θ : ℂ) * I)
  have hu_im : 0 < u.im := by
    dsimp only [u]; rw [Complex.exp_mul_I]
    simpa [Complex.sin_ofReal_re] using Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by dsimp only [θ]; rw [div_lt_iff₀ (by positivity)]
          nlinarith [Real.pi_pos, show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn_ge2])
  have hu_pow : u ^ n = -I := by
    dsimp only [u]; rw [← Complex.exp_nat_mul, show (n : ℂ) * ((θ : ℂ) * I) =
        (Real.pi : ℂ) * I + ((Real.pi : ℂ) / 2) * I by
      dsimp only [θ]; push_cast; field_simp [show (n : ℂ) ≠ 0 by exact_mod_cast hn_ne0]; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]; ring
  have hray_lim : Tendsto (fun r : ℝ ↦ (x₀ : ℂ) + (r : ℂ) * u) (𝓝[>] (0 : ℝ)) (𝓝 (x₀ : ℂ)) := by
    simpa using tendsto_const_nhds.add (hr0.mul tendsto_const_nhds)
  have hlim_neg : Tendsto (fun r : ℝ ↦ ((h_C ((x₀ : ℂ) + (r : ℂ) * u) - (s₀ : ℂ)) /
        ((r : ℂ) ^ n)).im) (𝓝[>] (0 : ℝ)) (𝓝 (-(g (x₀ : ℂ)).re)) := by
    have h1 := (Complex.continuous_im.tendsto ((-I) * g (x₀ : ℂ))).comp
      (tendsto_const_nhds.mul (hg_an.continuousAt.tendsto.comp hray_lim))
    rw [show ((-I) * g (x₀ : ℂ)).im = -(g (x₀ : ℂ)).re by simp [hg_pos.1]] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hray_lim.eventually hfac] with r hr_pos hfac_r
    dsimp only [Function.comp_apply] at hfac_r ⊢
    rw [Pi.sub_apply] at hfac_r
    rw [hfac_r, add_sub_cancel_left, smul_eq_mul, mul_pow, hu_pow, mul_assoc,
      mul_div_cancel_left₀ _ (pow_ne_zero n (Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)))]
  have hge0 : 0 ≤ -(g (x₀ : ℂ)).re := ge_of_tendsto hlim_neg (by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with r hr_pos hr_lt
    have him_h := hh_uhp ((x₀ : ℂ) + (r : ℂ) * u) (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul]; dsimp only [u]
      rw [Complex.norm_exp_ofReal_mul_I θ, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hr_pos)]; exact hr_lt)
      (by rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
          exact mul_pos hr_pos hu_im)
    rw [← Complex.ofReal_pow, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm,
      Complex.im_ofReal_mul, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hr_pos) n)) him_h.le)
  linarith [hg_pos.2]

private lemma complex_height_mapsTo_inversionDomain (a b : ℝ) (hb : 0 < b) (hρ : ρ ≠ 0)
    {x₀ ε r₄ : ℝ} {f_C : ℂ → ℂ}
    (hfC_eq : ∀ t ∈ Ioo (x₀ - ε) (x₀ + ε), f_C (t : ℂ) = (inversionHeight b ρ t : ℂ))
    (hfC_lip : ∀ z ∈ Metric.ball (x₀ : ℂ) r₄, ∀ w ∈ Metric.ball (x₀ : ℂ) r₄,
      ‖f_C z - f_C w‖ ≤ (1 / 4 : ℝ) * ‖z - w‖)
    {t : ℂ} (hr₄_le : r₄ ≤ ε) (ht : t ∈ Metric.ball (x₀ : ℂ) (r₄ / 2)) (htim : 0 < t.im) :
    t + I * f_C t ∈ inversionDomain a b ρ := by
  have ht_norm : ‖t - (x₀ : ℂ)‖ < r₄ / 2 := by rwa [Metric.mem_ball, dist_eq_norm] at ht
  set u : ℝ := t.re; set v : ℝ := t.im
  have hu_lt : |u - x₀| < r₄ / 2 :=
    (show |u - x₀| ≤ ‖t - (x₀ : ℂ)‖ by
      simpa [u] using Complex.abs_re_le_norm (t - (x₀ : ℂ))).trans_lt ht_norm
  have hv_lt : v < r₄ / 2 :=
    (show v ≤ ‖t - (x₀ : ℂ)‖ by
      simpa [v, abs_of_pos htim] using Complex.abs_im_le_norm (t - (x₀ : ℂ))).trans_lt ht_norm
  have hu_ball : (u : ℂ) ∈ Metric.ball (x₀ : ℂ) r₄ := by
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hu_Ioo : u ∈ Ioo (x₀ - ε) (x₀ + ε) := by
    rw [abs_lt] at hu_lt; exact ⟨by linarith, by linarith⟩
  have hf_diff1 : ‖f_C t - (inversionHeight b ρ u : ℂ)‖ ≤ (1 / 4 : ℝ) * v := by
    rw [← hfC_eq u hu_Ioo, ← (show ‖t - (u : ℂ)‖ = v by
      have : t - (u : ℂ) = (v : ℂ) * I := Complex.ext (by simp [u]) (by simp [v])
      rw [this, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg htim.le])]
    exact hfC_lip t (Metric.ball_subset_ball (by linarith) ht) (u : ℂ) hu_ball
  have hre_diff : |(f_C t).re - inversionHeight b ρ u| ≤ (1 / 4 : ℝ) * v := by
    simpa only [Complex.sub_re, Complex.ofReal_re] using
      (Complex.abs_re_le_norm (f_C t - (inversionHeight b ρ u : ℂ))).trans hf_diff1
  have him_diff : |(f_C t).im| ≤ (1 / 4 : ℝ) * v := by
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
      (Complex.abs_im_le_norm (f_C t - (inversionHeight b ρ u : ℂ))).trans hf_diff1
  set u' : ℝ := u - (f_C t).im
  have hu'_lt : |u' - x₀| < r₄ := by
    have := abs_sub (u - x₀) (f_C t).im
    rw [show u - x₀ - (f_C t).im = u' - x₀ by dsimp only [u']; ring] at this
    linarith
  have hu'_ball : (u' : ℂ) ∈ Metric.ball (x₀ : ℂ) r₄ := by
    rwa [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hf_diff2 : |inversionHeight b ρ u - inversionHeight b ρ u'| ≤ (1 / 16 : ℝ) * v := by
    have h1 := hfC_lip (u : ℂ) hu_ball (u' : ℂ) hu'_ball
    rw [hfC_eq u hu_Ioo, hfC_eq u' (by rw [abs_lt] at hu'_lt; exact ⟨by linarith, by linarith⟩),
      ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, show u - u' = (f_C t).im by dsimp only [u']; ring] at h1
    linarith
  rw [inversionDomain_eq a b hb hρ, mem_ofPred_eq,
    show (t + I * f_C t).re = u' by simp [u', u, sub_eq_add_neg],
    show (t + I * f_C t).im = v + (f_C t).re by simp [v]]
  linarith [(abs_le.mp hre_diff).1, (abs_le.mp hf_diff2).1]

private lemma exists_analyticExtension_nevanlinnaGlobalInverse_of_analyticAt_zero (a b : ℝ)
    (hb : 0 < b) (hρ : ρ ≠ 0) {x₀ : ℝ} (hf0 : inversionHeight b ρ x₀ = 0)
    (hh_an : AnalyticAt ℝ (inversionBoundaryMap a b ρ) x₀)
    (hf_an : AnalyticAt ℝ (inversionHeight b ρ) x₀) :
    ∃ r > (0 : ℝ), ∃ ω_ext : ℂ → ℂ,
      AnalyticOnNhd ℂ ω_ext (Metric.ball (inversionBoundaryMap a b ρ x₀ : ℂ) r) ∧
      Set.EqOn ω_ext (nevanlinnaGlobalInverse a b ρ)
        (Metric.ball (inversionBoundaryMap a b ρ x₀ : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet) := by
  set s₀ : ℝ := inversionBoundaryMap a b ρ x₀
  have hf_der0 : deriv (inversionHeight b ρ) x₀ = 0 :=
    IsLocalMin.deriv_eq_zero (Eventually.of_forall fun x ↦ by
      rw [hf0]; exact inversionHeight_nonneg b ρ x)
  obtain ⟨ε₁, hε₁, hh_on⟩ := Metric.eventually_nhds_iff.mp hh_an.eventually_analyticAt
  obtain ⟨ε₂, hε₂, hf_on⟩ := Metric.eventually_nhds_iff.mp hf_an.eventually_analyticAt
  set ε : ℝ := min ε₁ ε₂; have hε : 0 < ε := lt_min hε₁ hε₂
  obtain ⟨Vh, h_C, hVh_open, hVh_sub, _, hhC_an, hhC_eq, hhC_conj⟩ :=
    exists_analyticOnNhd_complex_extension (a := x₀ - ε) (b := x₀ + ε) (fun x hx ↦ hh_on (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1, min_le_left ε₁ ε₂], by linarith [hx.2, min_le_left ε₁ ε₂]⟩))
  obtain ⟨Vf, f_C, hVf_open, hVf_sub, _, hfC_an, hfC_eq, _⟩ :=
    exists_analyticOnNhd_complex_extension (a := x₀ - ε) (b := x₀ + ε) (fun x hx ↦ hf_on (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1, min_le_right ε₁ ε₂], by linarith [hx.2, min_le_right ε₁ ε₂]⟩))
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp (hVh_open.inter hVf_open) (x₀ : ℂ)
    ⟨hVh_sub ⟨x₀, ⟨by linarith, by linarith⟩, rfl⟩, hVf_sub ⟨x₀, ⟨by linarith, by linarith⟩, rfl⟩⟩
  have hfC_der0 : deriv f_C (x₀ : ℂ) = 0 := by
    rw [deriv_ofReal_extension_eq hε hf_an (hfC_an _ (hr₁_sub (Metric.mem_ball_self hr₁)).2) hfC_eq,
      hf_der0, Complex.ofReal_zero]
  obtain ⟨r₃, hr₃, hder_le⟩ := Metric.eventually_nhds_iff.mp
    ((hfC_an.deriv.continuousOn.continuousAt
      (hVf_open.mem_nhds (hr₁_sub (Metric.mem_ball_self hr₁)).2)).tendsto.eventually (by
        rw [hfC_der0]; exact Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)))
  set r₄ : ℝ := min (min r₁ ε) r₃; have hr₄ : 0 < r₄ := lt_min (lt_min hr₁ hε) hr₃
  have hfC_lip : ∀ z ∈ Metric.ball (x₀ : ℂ) r₄, ∀ w ∈ Metric.ball (x₀ : ℂ) r₄,
      ‖f_C z - f_C w‖ ≤ (1 / 4 : ℝ) * ‖z - w‖ := fun z hz w hw ↦
    (convex_ball (x₀ : ℂ) r₄).norm_image_sub_le_of_norm_deriv_le
      (fun _ hu ↦ ((hfC_an.mono fun _ hv ↦ (hr₁_sub (Metric.ball_subset_ball
        ((min_le_left _ _).trans (min_le_left _ _)) hv)).2).differentiableOn).differentiableAt
        (Metric.isOpen_ball.mem_nhds hu))
      (fun _ hu ↦ by
        have h1 := hder_le (lt_of_lt_of_le (Metric.mem_ball.mp hu) (min_le_right _ _))
        rw [dist_zero_right] at h1; exact h1.le) hw hz
  set z_C : ℂ → ℂ := fun t ↦ t + I * f_C t
  set δ : ℝ := r₄ / 2; have hδ : 0 < δ := half_pos hr₄
  have hδ_le : δ ≤ ε := (half_lt_self hr₄).le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hzC_dom : ∀ t ∈ Metric.ball (x₀ : ℂ) δ, 0 < t.im → z_C t ∈ inversionDomain a b ρ :=
    fun _ ht htim ↦ complex_height_mapsTo_inversionDomain a b hb hρ hfC_eq hfC_lip
      ((min_le_left _ _).trans (min_le_right _ _)) ht htim
  have hre_Ioo : ∀ {t : ℂ}, t ∈ Metric.ball (x₀ : ℂ) δ → t.re ∈ Ioo (x₀ - ε) (x₀ + ε) :=
    fun {t} ht ↦ by
      have h1 := (show |t.re - x₀| ≤ ‖t - (x₀ : ℂ)‖ by
        simpa using Complex.abs_re_le_norm (t - (x₀ : ℂ))).trans_lt
        (by rwa [Metric.mem_ball, dist_eq_norm] at ht)
      rw [abs_lt] at h1; exact ⟨by linarith, by linarith⟩
  have hball_sub : Metric.ball (x₀ : ℂ) δ ⊆ Metric.ball (x₀ : ℂ) r₁ :=
    Metric.ball_subset_ball
      ((half_lt_self hr₄).le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hzC_an_δ : AnalyticOnNhd ℂ z_C (Metric.ball (x₀ : ℂ) δ) :=
    analyticOnNhd_id.add (analyticOnNhd_const.mul (hfC_an.mono fun _ ht ↦
      (hr₁_sub (hball_sub ht)).2))
  have hhC_an_δ : AnalyticOnNhd ℂ h_C (Metric.ball (x₀ : ℂ) δ) :=
    hhC_an.mono fun _ ht ↦ (hr₁_sub (hball_sub ht)).1
  have hS_diff : DifferentiableOn ℂ (TauCeti.schwarzReflection (nevanlinnaDifference a b ρ ∘ z_C))
      (Metric.ball (x₀ : ℂ) δ) :=
    TauCeti.differentiableOn_schwarzReflection_of_symmetric Metric.isOpen_ball
      (fun _ ht ↦ conj_mem_ball_ofReal ht)
      ((continuousOn_nevanlinnaDifference a b hb hρ).comp
        (hzC_an_δ.continuousOn.mono inter_subset_left) fun t ⟨ht_ball, ht_im⟩ ↦ by
          rcases (show 0 ≤ t.im from ht_im).eq_or_lt with h0 | hpos
          · rw [closure_inversionDomain_eq a b hb hρ, mem_ofPred_eq,
              eq_ofReal_re_of_im_eq_zero h0.symm]
            simp [z_C, hfC_eq t.re (hre_Ioo ht_ball)]
          · exact subset_closure (hzC_dom t ht_ball hpos))
      ((differentiableOn_nevanlinnaDifference a b ρ).comp
        (hzC_an_δ.differentiableOn.mono inter_subset_left)
        fun t ⟨ht_ball, ht_im⟩ ↦ (mem_inversionDomain_iff.mp (hzC_dom t ht_ball ht_im)).1)
      fun t ht_ball ht_im ↦ by
        dsimp only [Function.comp_apply]
        rw [eq_ofReal_re_of_im_eq_zero ht_im,
          show z_C (t.re : ℂ) = (t.re : ℂ) + (inversionHeight b ρ t.re : ℂ) * I by
            dsimp only [z_C]; rw [hfC_eq t.re (hre_Ioo ht_ball), mul_comm]]
        exact im_nevanlinnaDifference_boundary a b hb hρ t.re
  have hS_eq_hC : Set.EqOn (TauCeti.schwarzReflection (nevanlinnaDifference a b ρ ∘ z_C)) h_C
      (Metric.ball (x₀ : ℂ) δ) :=
    eqOn_of_preconnected_of_real_Ioo (convex_ball (x₀ : ℂ) δ).isPreconnected
      (hS_diff.analyticOnNhd Metric.isOpen_ball) hhC_an_δ hδ (Metric.mem_ball_self hδ) fun t ht ↦ by
      have ht_Ioo : t ∈ Ioo (x₀ - ε) (x₀ + ε) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [TauCeti.schwarzReflection_of_im_zero (by simp), Function.comp_apply,
        show z_C (t : ℂ) = (t : ℂ) + (inversionHeight b ρ t : ℂ) * I by
          dsimp only [z_C]; rw [hfC_eq t ht_Ioo, mul_comm],
        nevanlinnaDifference_boundary_eq a b hb hρ t, hhC_eq t ht_Ioo]
  have hhC_at : AnalyticAt ℂ h_C (x₀ : ℂ) := hhC_an_δ (x₀ : ℂ) (Metric.mem_ball_self hδ)
  have hhC_x₀ : h_C (x₀ : ℂ) = (s₀ : ℂ) := hhC_eq x₀ ⟨by linarith, by linarith⟩
  have hhC_der_ne : deriv h_C (x₀ : ℂ) ≠ 0 :=
    deriv_ne_zero_of_analytic_maps_uhp hδ hhC_at hhC_x₀
      (fun t ht ↦ by
        rw [hhC_eq t ⟨by linarith [ht.1], by linarith [ht.2]⟩, Complex.ofReal_re, Complex.ofReal_im]
        exact ⟨strictMono_inversionBoundaryMap a b hb hρ ht.1, rfl⟩)
      (fun t ht_ball ht_im ↦ by
        rw [← hS_eq_hC ht_ball, TauCeti.schwarzReflection_of_im_nonneg ht_im.le,
          Function.comp_apply]
        exact (mem_inversionDomain_iff.mp (hzC_dom t ht_ball ht_im)).2)
  have heq_d := deriv_ofReal_extension_eq hε hh_an hhC_at hhC_eq
  have hd_pos : 0 < deriv (inversionBoundaryMap a b ρ) x₀ :=
    lt_of_le_of_ne (strictMono_inversionBoundaryMap a b hb hρ).monotone.deriv_nonneg fun h0 ↦
      hhC_der_ne (by rw [heq_d, ← h0, Complex.ofReal_zero])
  have him_iff : ∀ᶠ t : ℂ in 𝓝 (x₀ : ℂ), 0 < (h_C t).im ↔ 0 < t.im :=
    HasStrictDerivAt.eventually_im_pos_iff_of_conj (heq_d ▸ hhC_at.hasStrictDerivAt) hd_pos
      (Filter.eventually_of_mem (hVh_open.mem_nhds (hr₁_sub (Metric.mem_ball_self hr₁)).1)
        fun z hz ↦ hhC_conj z hz)
  let h_inv := hhC_at.hasStrictDerivAt.localInverse h_C (deriv h_C (x₀ : ℂ)) (x₀ : ℂ) hhC_der_ne
  have hhinv_an : AnalyticAt ℂ h_inv (s₀ : ℂ) := by
    rw [← hhC_x₀]; exact hhC_at.analyticAt_localInverse hhC_der_ne
  have hhinv_s₀ : h_inv (s₀ : ℂ) = (x₀ : ℂ) := by
    rw [← hhC_x₀]; exact HasStrictFDerivAt.localInverse_apply_image ..
  obtain ⟨r_an, hr_an, hω_ball⟩ := Metric.eventually_nhds_iff.mp (AnalyticAt.comp
    (by rw [hhinv_s₀]; exact hzC_an_δ (x₀ : ℂ) (Metric.mem_ball_self hδ))
    hhinv_an).eventually_analyticAt
  have hright := hhC_at.hasStrictDerivAt.eventually_right_inverse hhC_der_ne; rw [hhC_x₀] at hright
  obtain ⟨r_eq, hr_eq, hgood⟩ := Metric.eventually_nhds_iff.mp
    ((hright.and (hhinv_an.continuousAt.tendsto.eventually
      (by rw [hhinv_s₀]; exact Metric.ball_mem_nhds _ hδ))).and
      (hhinv_an.continuousAt.tendsto.eventually (by rw [hhinv_s₀]; exact him_iff)))
  refine ⟨min r_an r_eq, lt_min hr_an hr_eq, z_C ∘ h_inv,
    fun w hw ↦ hω_ball (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_left _ _)),
    fun w ⟨hw_ball, hw_uhp⟩ ↦ ?_⟩
  obtain ⟨⟨hri, hδw⟩, himw⟩ :=
    hgood (lt_of_lt_of_le (Metric.mem_ball.mp hw_ball) (min_le_right _ _))
  have ht_im : 0 < (h_inv w).im := himw.mp (by rw [hri]; exact hw_uhp)
  have hH_z : nevanlinnaDifference a b ρ (z_C (h_inv w)) = w := by
    have h1 := hS_eq_hC hδw
    rw [TauCeti.schwarzReflection_of_im_nonneg ht_im.le, Function.comp_apply] at h1; rw [h1, hri]
  dsimp only [Function.comp_apply]
  rw [← hH_z, nevanlinnaGlobalInverse_nevanlinnaDifference a b hb hρ
    (subset_closure (hzC_dom (h_inv w) hδw ht_im)), hH_z]

/-- **Real-analytic boundary equivalence**: `nevanlinnaGlobalInverse a b ρ` extends
complex-analytically to an open neighborhood of `s₀ : ℝ` (agreeing with it on `ℂ⁺`) iff both
`inversionBoundaryMap a b ρ` and `inversionHeight b ρ` are real-analytic at
`x₀ = (inversionBoundaryHomeomorph a b ρ hb hρ).symm s₀`. -/
theorem exists_analyticExtension_nevanlinnaGlobalInverse_iff_analyticAt_boundary (a b : ℝ)
    (hb : 0 < b) (hρ : ρ ≠ 0) (s₀ : ℝ) :
    (∃ r > (0 : ℝ), ∃ ω_ext : ℂ → ℂ,
        AnalyticOnNhd ℂ ω_ext (Metric.ball (s₀ : ℂ) r) ∧
        Set.EqOn ω_ext (nevanlinnaGlobalInverse a b ρ)
          (Metric.ball (s₀ : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet)) ↔
      AnalyticAt ℝ (inversionBoundaryMap a b ρ)
        ((inversionBoundaryHomeomorph a b ρ hb hρ).symm s₀) ∧
      AnalyticAt ℝ (inversionHeight b ρ)
        ((inversionBoundaryHomeomorph a b ρ hb hρ).symm s₀) := by
  set h_homeo := inversionBoundaryHomeomorph a b ρ hb hρ; set x₀ : ℝ := h_homeo.symm s₀
  have hx₀_h : inversionBoundaryMap a b ρ x₀ = s₀ := h_homeo.apply_symm_apply s₀
  constructor
  · rintro ⟨r, hr, ω_ext, hω_an, hω_eq⟩
    have hω_cl := eqOn_closure_of_eqOn_uhp_globalInverse a b hb hρ hω_an hω_eq
    have hω_at : AnalyticAt ℂ ω_ext (s₀ : ℂ) := hω_an (s₀ : ℂ) (Metric.mem_ball_self hr)
    have hω_R : AnalyticAt ℝ (fun s : ℝ ↦ ω_ext (s : ℂ)) s₀ :=
      (hω_at.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt s₀)
    have hnear : ∀ᶠ s : ℝ in 𝓝 s₀,
        (ω_ext (s : ℂ)).re = h_homeo.symm s ∧
        (ω_ext (s : ℂ)).im = inversionHeight b ρ (h_homeo.symm s) := by
      filter_upwards [Metric.ball_mem_nhds s₀ hr] with s hs
      have h2 := nevanlinnaGlobalInverse_inversionBoundaryMap a b hb hρ (h_homeo.symm s)
      rw [show inversionBoundaryMap a b ρ (h_homeo.symm s) = s from h_homeo.apply_symm_apply s]
        at h2
      rw [hω_cl ⟨ofReal_mem_ball hs, by simp⟩, h2]; simp
    have hhinv_an : AnalyticAt ℝ h_homeo.symm s₀ :=
      ((Complex.reCLM.analyticAt _).comp hω_R).congr (hnear.mono fun _ h ↦ h.1)
    have hfcomp_an : AnalyticAt ℝ (inversionHeight b ρ ∘ h_homeo.symm) s₀ :=
      ((Complex.imCLM.analyticAt _).comp hω_R).congr (hnear.mono fun _ h ↦ h.2)
    have hder_re : HasDerivAt h_homeo.symm (deriv ω_ext (s₀ : ℂ)).re s₀ :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s₀
        hω_at.differentiableAt.hasDerivAt.comp_ofReal).congr_of_eventuallyEq
        (hnear.mono fun _ h ↦ h.1.symm)
    have hre_pos : 0 < (deriv ω_ext (s₀ : ℂ)).re := by
      by_cases hfx : 0 < inversionHeight b ρ x₀
      · set z₀ : ℂ := (x₀ : ℂ) + (inversionHeight b ρ x₀ : ℂ) * I
        have hH_re := re_deriv_nevanlinnaDifference_boundary_pos a b hb hρ
          (mem_inversionPosSet_iff.mpr hfx)
        obtain ⟨hH_an, hH_ne⟩ := analyticAt_nevanlinnaDifference_boundary_of_mem_inversionPosSet
          a b hb hρ (mem_inversionPosSet_iff.mpr hfx)
        have hωs₀ : ω_ext (s₀ : ℂ) = z₀ := by
          rw [hω_cl ⟨Metric.mem_ball_self hr, by simp⟩, ← hx₀_h]
          exact nevanlinnaGlobalInverse_inversionBoundaryMap a b hb hρ x₀
        have h1 : HasDerivAt (nevanlinnaDifference a b ρ)
            (deriv (nevanlinnaDifference a b ρ) z₀) (ω_ext (s₀ : ℂ)) := by
          rw [hωs₀]; exact hH_an.differentiableAt.hasDerivAt
        have hprod1 : deriv (nevanlinnaDifference a b ρ) z₀ * deriv ω_ext (s₀ : ℂ) = 1 :=
          (h1.comp (s₀ : ℂ) hω_at.differentiableAt.hasDerivAt).comp_ofReal.unique
            ((hasDerivAt_id s₀).ofReal_comp.congr_of_eventuallyEq (by
              filter_upwards [Metric.ball_mem_nhds s₀ hr] with t ht
              dsimp only [Function.comp_apply]; rw [hω_cl ⟨ofReal_mem_ball ht, by simp⟩]
              exact nevanlinnaDifference_nevanlinnaGlobalInverse a b hb hρ (by simp)))
        rw [mul_left_cancel₀ hH_ne (by rw [hprod1, mul_inv_cancel₀ hH_ne] :
            deriv (nevanlinnaDifference a b ρ) z₀ * deriv ω_ext (s₀ : ℂ) =
              deriv (nevanlinnaDifference a b ρ) z₀ * (deriv (nevanlinnaDifference a b ρ) z₀)⁻¹),
          Complex.inv_re]
        exact div_pos hH_re (Complex.normSq_pos.mpr hH_ne)
      · obtain ⟨c₀, hc₀_pos, hc₀_eq⟩ := hasUHPAngularDerivAt_of_analyticExtension_globalInverse
          a b hb hρ hr (le_antisymm (not_lt.mp hfx) (inversionHeight_nonneg b ρ x₀)) hx₀_h
          hω_an hω_eq
        rw [hc₀_eq, Complex.ofReal_re]; exact hc₀_pos
    have hder_ne : deriv h_homeo.symm s₀ ≠ 0 := by rw [hder_re.deriv]; exact hre_pos.ne'
    exact ⟨(analyticAt_comp_iff_of_deriv_ne_zero hhinv_an hder_ne).mp
        (by rw [show inversionBoundaryMap a b ρ ∘ h_homeo.symm = id from
          funext fun s ↦ h_homeo.apply_symm_apply s]; exact analyticAt_id),
      (analyticAt_comp_iff_of_deriv_ne_zero hhinv_an hder_ne).mp hfcomp_an⟩
  · rintro ⟨hh_an, hf_an⟩
    by_cases hfx : 0 < inversionHeight b ρ x₀
    · rw [← hx₀_h]; exact exists_analyticExtension_nevanlinnaGlobalInverse_of_mem_inversionPosSet
        a b hb hρ (mem_inversionPosSet_iff.mpr hfx)
    · rw [← hx₀_h]; exact exists_analyticExtension_nevanlinnaGlobalInverse_of_analyticAt_zero
        a b hb hρ (le_antisymm (not_lt.mp hfx) (inversionHeight_nonneg b ρ x₀)) hh_an hf_an

/-- **Analyticity equivalence at real boundary points with positive angular derivative**:
if `singularNevanlinnaIntegral ρ α < ENNReal.ofReal b`, then `nevanlinnaDifference a b ρ` extends
analytically from `ℂ⁺` to a neighborhood of `α` iff `nevanlinnaGlobalInverse a b ρ` extends
analytically from `ℂ⁺` to a neighborhood of `inversionBoundaryMap a b ρ α`. -/
theorem exists_analyticExtension_nevanlinnaDifference_iff_nevanlinnaGlobalInverse (a b : ℝ)
    (hb : 0 < b) (hρ : ρ ≠ 0) {α : ℝ} (hlt : singularNevanlinnaIntegral ρ α < ENNReal.ofReal b) :
    (∃ r > (0 : ℝ), ∃ H_ext : ℂ → ℂ,
        AnalyticOnNhd ℂ H_ext (Metric.ball (α : ℂ) r) ∧
        Set.EqOn H_ext (nevanlinnaDifference a b ρ)
          (Metric.ball (α : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet)) ↔
      (∃ r > (0 : ℝ), ∃ ω_ext : ℂ → ℂ,
        AnalyticOnNhd ℂ ω_ext (Metric.ball (inversionBoundaryMap a b ρ α : ℂ) r) ∧
        Set.EqOn ω_ext (nevanlinnaGlobalInverse a b ρ)
          (Metric.ball (inversionBoundaryMap a b ρ α : ℂ) r ∩
            UpperHalfPlane.upperHalfPlaneSet)) := by
  set s₀ : ℝ := inversionBoundaryMap a b ρ α
  have hf0 := (inversionHeight_eq_zero_iff_singularNevanlinnaIntegral_le hb hρ α).mpr hlt.le
  have hα_cl : (α : ℂ) ∈ closure (inversionDomain a b ρ) := by
    rw [closure_inversionDomain_eq a b hb hρ, mem_ofPred_eq]; simp [hf0]
  have hHα : nevanlinnaDifference a b ρ (α : ℂ) = (s₀ : ℂ) := by
    simpa [hf0] using nevanlinnaDifference_boundary_eq a b hb hρ α
  constructor
  · rintro ⟨r₀, hr₀, H_ext, hH_an, hH_eq⟩
    have hH_cl : Set.EqOn H_ext (nevanlinnaDifference a b ρ)
        (Metric.ball (α : ℂ) r₀ ∩ closure (inversionDomain a b ρ)) := fun z ⟨hz_ball, hz_cl⟩ ↦ by
      refine tendsto_nhds_unique ((hH_an z hz_ball).continuousAt.tendsto.comp (tendsto_add_mul_I z))
        ((((continuousOn_nevanlinnaDifference a b hb hρ).continuousWithinAt hz_cl).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨tendsto_add_mul_I z,
            eventually_nhdsWithin_of_forall fun η hη ↦ by
              rw [closure_inversionDomain_eq a b hb hρ, mem_ofPred_eq] at hz_cl ⊢
              simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, sub_zero,
                add_zero, add_im, mul_im, mul_one]; linarith [show 0 < η from hη]⟩)).congr' ?_)
      filter_upwards [(tendsto_add_mul_I z).eventually (Metric.isOpen_ball.mem_nhds hz_ball),
        self_mem_nhdsWithin] with η hη_ball hη_pos
      have hz_im : 0 ≤ z.im := (inversionHeight_nonneg b ρ z.re).trans
        (by rw [closure_inversionDomain_eq a b hb hρ, mem_ofPred_eq] at hz_cl; exact hz_cl)
      refine (hH_eq ⟨hη_ball, ?_⟩).symm
      change 0 < (z + (η : ℂ) * I).im
      simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
      linarith [show 0 < η from hη_pos]
    have hHext_α : H_ext (α : ℂ) = (s₀ : ℂ) := by rw [hH_cl ⟨Metric.mem_ball_self hr₀, hα_cl⟩, hHα]
    have hder_eq : deriv H_ext (α : ℂ) =
        (((b - (singularNevanlinnaIntegral ρ α).toReal : ℝ)) : ℂ) := by
      refine tendsto_nhds_unique (((hasDerivAt_iff_tendsto_slope.mp
        (hH_an (α : ℂ) (Metric.mem_ball_self hr₀)).differentiableAt.hasDerivAt).comp
          (tendsto_add_mul_I_nhdsNE (α : ℂ))).congr' ?_)
        (Complex.hasUHPAngularDerivAt_iff.mp
          (nevanlinnaDifference_hasUHPAngularDerivAt a b hb hρ hlt.le)).uhpVertical
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr₀)]
        with η hη_pos hη_lt
      simp only [Function.comp_apply, slope_def_field,
        hH_eq ⟨add_mul_I_mem_ball (z := (α : ℂ)) (le_of_lt hη_pos) hη_lt,
          by simpa using hη_pos⟩, hHext_α, s₀]
    have hder_ne : deriv H_ext ((α : ℂ) + (inversionHeight b ρ α : ℂ) * I) ≠ 0 := by
      rw [hf0, Complex.ofReal_zero, zero_mul, add_zero, hder_eq]
      exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr (ENNReal.toReal_lt_of_lt_ofReal hlt)).ne'
    obtain ⟨r, hr, ω_ext, hω_an, hω_eq⟩ :=
      exists_analyticExtension_nevanlinnaGlobalInverse_of_extension a b hb hρ hr₀
        (by simpa [hf0] using hH_an) (by simpa [hf0] using hH_cl) hder_ne
    exact ⟨r, hr, ω_ext, hω_an, fun z hz ↦ hω_eq ⟨hz.1, le_of_lt (show 0 < z.im from hz.2)⟩⟩
  · rintro ⟨r₀, hr₀, ω_ext, hω_an, hω_eq⟩
    have hω_at : AnalyticAt ℂ ω_ext (s₀ : ℂ) := hω_an (s₀ : ℂ) (Metric.mem_ball_self hr₀)
    have hωs₀ : ω_ext (s₀ : ℂ) = (α : ℂ) := by
      rw [eqOn_closure_of_eqOn_uhp_globalInverse a b hb hρ hω_an hω_eq
        ⟨Metric.mem_ball_self hr₀, by simp⟩]
      simpa [hf0] using nevanlinnaGlobalInverse_inversionBoundaryMap a b hb hρ α
    obtain ⟨c₀, hc₀_pos, hc₀_eq⟩ := hasUHPAngularDerivAt_of_analyticExtension_globalInverse
      a b hb hρ hr₀ hf0 rfl hω_an hω_eq
    have hder_ne : deriv ω_ext (s₀ : ℂ) ≠ 0 := by
      rw [hc₀_eq]; exact Complex.ofReal_ne_zero.mpr hc₀_pos.ne'
    let H_loc := hω_at.hasStrictDerivAt.localInverse ω_ext (deriv ω_ext (s₀ : ℂ)) (s₀ : ℂ) hder_ne
    obtain ⟨r₁, hr₁, hH_an⟩ := Metric.eventually_nhds_iff.mp
      (show AnalyticAt ℂ H_loc (α : ℂ) by
        rw [← hωs₀]; exact hω_at.analyticAt_localInverse hder_ne).eventually_analyticAt
    obtain ⟨ε, hε, hleft⟩ := Metric.eventually_nhds_iff.mp
      (hω_at.hasStrictDerivAt.eventually_left_inverse hder_ne)
    have hcont := ((continuousOn_nevanlinnaDifference a b hb hρ).continuousWithinAt hα_cl).tendsto
    rw [hHα] at hcont
    obtain ⟨r₂, hr₂, hH_near⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
      (hcont.eventually (Metric.ball_mem_nhds (s₀ : ℂ) (lt_min hr₀ hε))))
    set r : ℝ := min r₁ r₂; have hr : 0 < r := lt_min hr₁ hr₂
    have hH_an_r : AnalyticOnNhd ℂ H_loc (Metric.ball (α : ℂ) r) := fun z hz ↦
      hH_an (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _))
    have hEq_dom : Set.EqOn H_loc (nevanlinnaDifference a b ρ)
        (Metric.ball (α : ℂ) r ∩ inversionDomain a b ρ) := fun z ⟨hz_ball, hz_dom⟩ ↦ by
      have hHz := hH_near (lt_of_lt_of_le (Metric.mem_ball.mp hz_ball) (min_le_right _ _))
        (subset_closure hz_dom)
      have hl := hleft (Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _) hHz))
      rwa [hω_eq ⟨Metric.ball_subset_ball (min_le_left _ _) hHz,
          (mem_inversionDomain_iff.mp hz_dom).2⟩,
        nevanlinnaGlobalInverse_nevanlinnaDifference a b hb hρ (subset_closure hz_dom)] at hl
    have hconv_uhp : Convex ℝ UpperHalfPlane.upperHalfPlaneSet := fun z hz w hw u v hu _ _ ↦ by
      change 0 < (u • z + v • w).im
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      rcases lt_or_eq_of_le hu with _ | rfl <;>
        nlinarith [show 0 < z.im from hz, show 0 < w.im from hw]
    set z₁ : ℂ := (α : ℂ) + ((r / 2 : ℝ) : ℂ) * I
    have hz₁_ball : z₁ ∈ Metric.ball (α : ℂ) r :=
      add_mul_I_mem_ball (half_pos hr).le (half_lt_self hr)
    have hz₁_dom : z₁ ∈ inversionDomain a b ρ := by
      rw [inversionDomain_eq a b hb hρ, mem_ofPred_eq]; simp [z₁, hf0, half_pos hr]
    exact ⟨r, hr, H_loc, hH_an_r,
      (hH_an_r.mono inter_subset_left).eqOn_of_preconnected_of_frequently_eq
        (((differentiableOn_nevanlinnaDifference a b ρ).analyticOnNhd
          UpperHalfPlane.isOpen_upperHalfPlaneSet).mono inter_subset_right)
        ((convex_ball (α : ℂ) r).inter hconv_uhp).isPreconnected
        ⟨hz₁_ball, (mem_inversionDomain_iff.mp hz₁_dom).1⟩
        ((Filter.Eventually.frequently (mem_nhdsWithin_of_mem_nhds
          ((Metric.isOpen_ball.inter (isOpen_inversionDomain a b hb hρ)).mem_nhds
            ⟨hz₁_ball, hz₁_dom⟩))).mono hEq_dom)⟩

end ProbabilityTheory

end
