module

public import PaperLib.Analysis.ParabolicInverseSource.SmoothBoundary
public import PaperLib.Analysis.ParabolicInverseSource.StrongH21

import PaperLib.Analysis.ParabolicInverseSource.ParabolicApproximation
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Strong $H^{2,1}$ Parabolic Carleman Estimate on Smooth Connected Domains

This module lifts `TauCeti.PDE.parabolic_carleman_estimate_of_smoothDomain` from $C^2(\mathbb{R}^n
\times \mathbb{R})$ functions to arbitrary strong parabolic Sobolev Dirichlet functions
`TauCeti.PDE.IsParabolicStrongH21Dirichlet Ω D (t₀ - δ) (t₀ + δ) z` via the global $C^2$
space--time Dirichlet approximation `ParabolicInverseSource.exists_contDiff_two_parabolic_approx`
and a general bounded-weight $L^2$-norm stability lemma (`Lp` reverse triangle inequality).

## Main declarations

* `ParabolicInverseSource.parabolic_carleman_estimate_strongH21`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian Topology

namespace ParabolicInverseSource

section StrongCarleman

variable {n : ℕ}

private lemma exists_nonneg_bound_on_compact_sc {α : Type*} [TopologicalSpace α]
    {K : Set α} (hK : IsCompact K) {f : α → ℝ} (hf : Continuous f) :
    ∃ M ≥ 0, ∀ p ∈ K, |f p| ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | h_ne
  · exact ⟨0, le_rfl, fun _ hp ↦ hp.elim⟩
  · obtain ⟨p₀, _, hp₀⟩ := hK.exists_isMaxOn h_ne hf.abs.continuousOn
    exact ⟨|f p₀|, abs_nonneg _, fun p hp ↦ hp₀ hp⟩

private lemma tendsto_integral_sq_mul_weight_of_tendsto_sub {α V : Type*} [MeasurableSpace α]
    {ν : Measure α} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℕ → α → V} {f₀ : α → V} {w : α → ℝ} {M_w : ℝ}
    (hw_m : AEStronglyMeasurable w ν)
    (hw_bd : ∀ᵐ p ∂ν, 0 ≤ w p ∧ w p ≤ M_w)
    (hf₀ : MemLp f₀ 2 ν) (hf : ∀ k, MemLp (f k) 2 ν)
    (hlim : Tendsto (fun k ↦ ∫ p, ‖f k p - f₀ p‖ ^ 2 ∂ν) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ p, ‖f k p‖ ^ 2 * w p ∂ν) atTop
      (𝓝 (∫ p, ‖f₀ p‖ ^ 2 * w p ∂ν)) := by
  let sw : α → ℝ := fun p ↦ Real.sqrt (w p)
  have hsw_m : AEStronglyMeasurable sw ν := Real.continuous_sqrt.comp_aestronglyMeasurable hw_m
  have hmem : ∀ {g : α → V}, MemLp g 2 ν → MemLp (fun p ↦ sw p • g p) 2 ν := fun {g} hg ↦ by
    refine (hg.norm.const_mul (Real.sqrt M_w)).mono' (hsw_m.smul hg.aestronglyMeasurable) ?_
    filter_upwards [hw_bd] with p ⟨hp0, hpM⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hpM) (norm_nonneg _)
  let g₀_lp : Lp V 2 ν := (hmem hf₀).toLp (fun p ↦ sw p • f₀ p)
  let gk_lp : ℕ → Lp V 2 ν := fun k ↦ (hmem (hf k)).toLp (fun p ↦ sw p • f k p)
  have hnorm_eq : ∀ {g : α → V} (hg : MemLp g 2 ν),
      ‖(hmem hg).toLp (fun p ↦ sw p • g p)‖ ^ 2 = ∫ p, ‖g p‖ ^ 2 * w p ∂ν := fun {g} hg ↦ by
    rw [← Lp.integral_norm_sq_eq_norm_sq ((hmem hg).toLp (fun p ↦ sw p • g p))]
    refine integral_congr_ae ?_
    filter_upwards [(hmem hg).coeFn_toLp, hw_bd] with p hp ⟨hp0, _⟩
    rw [hp, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hp0, mul_comm]
  have hdiff_sq : ∀ k, ‖gk_lp k - g₀_lp‖ ^ 2 ≤ M_w * ∫ p, ‖f k p - f₀ p‖ ^ 2 ∂ν := fun k ↦ by
    rw [← Lp.integral_norm_sq_eq_norm_sq (gk_lp k - g₀_lp)]
    have hdiff_int : Integrable (fun p ↦ ‖f k p - f₀ p‖ ^ 2) ν :=
      ((hf k).sub hf₀).norm.integrable_sq
    have h_ae : (fun p ↦ ‖(gk_lp k - g₀_lp) p‖ ^ 2) =ᵐ[ν]
        fun p ↦ ‖f k p - f₀ p‖ ^ 2 * w p := by
      filter_upwards [Lp.coeFn_sub (gk_lp k) g₀_lp, (hmem (hf k)).coeFn_toLp,
        (hmem hf₀).coeFn_toLp, hw_bd] with p hp hpk hp₀ ⟨hp0, _⟩
      rw [hp, Pi.sub_apply, hpk, hp₀, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        Real.sq_sqrt hp0, mul_comm]
    rw [integral_congr_ae h_ae, ← integral_const_mul]
    have hleft_int : Integrable (fun p ↦ ‖f k p - f₀ p‖ ^ 2 * w p) ν := by
      have hi : Integrable (fun p ↦ ‖(gk_lp k - g₀_lp) p‖ ^ 2) ν := by
        simpa only [Real.norm_of_nonneg (norm_nonneg _)] using
          (Lp.memLp (gk_lp k - g₀_lp)).norm.integrable_sq
      exact hi.congr h_ae
    refine integral_mono_ae hleft_int (hdiff_int.const_mul M_w) ?_
    filter_upwards [hw_bd] with p ⟨_, hpM⟩
    exact (mul_le_mul_of_nonneg_left hpM (sq_nonneg _)).trans_eq (mul_comm _ _)
  have hdiff_sq_lim : Tendsto (fun k ↦ ‖gk_lp k - g₀_lp‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) hdiff_sq
      (by simpa [mul_zero] using hlim.const_mul M_w)
  have hdiff_lim : Tendsto (fun k ↦ ‖gk_lp k - g₀_lp‖) atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp hdiff_sq_lim
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h1
  have hnorm_lim : Tendsto (fun k ↦ ‖gk_lp k‖) atTop (𝓝 ‖g₀_lp‖) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ abs_norm_sub_norm_le _ _) hdiff_lim
  have hsq_lim := ((continuous_pow 2).tendsto ‖g₀_lp‖).comp hnorm_lim
  simpa only [Function.comp_def, gk_lp, g₀_lp, hnorm_eq (hf _), hnorm_eq hf₀] using hsq_lim

private lemma tendsto_integral_real_sq_mul_weight_of_tendsto_sub {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f : ℕ → α → ℝ} {f₀ : α → ℝ} {w : α → ℝ} {M_w : ℝ}
    (hw_m : AEStronglyMeasurable w ν)
    (hw_bd : ∀ᵐ p ∂ν, 0 ≤ w p ∧ w p ≤ M_w)
    (hf₀ : MemLp f₀ 2 ν) (hf : ∀ k, MemLp (f k) 2 ν)
    (hlim : Tendsto (fun k ↦ ∫ p, (f k p - f₀ p) ^ 2 ∂ν) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ p, f k p ^ 2 * w p ∂ν) atTop (𝓝 (∫ p, f₀ p ^ 2 * w p ∂ν)) := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    tendsto_integral_sq_mul_weight_of_tendsto_sub hw_m hw_bd hf₀ hf
      (by simpa only [Real.norm_eq_abs, sq_abs] using hlim)

private lemma strongH21_memLp_box {Ω : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    {a b : ℝ} {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu : TauCeti.PDE.IsParabolicStrongH21Dirichlet Ω D a b u) :
    let μ_box := (volume.restrict (Ioc a b)).prod (volume.restrict Ω)
    MemLp (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ u (q.2, q.1)) 2 μ_box ∧
    MemLp (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      gradient (fun y ↦ u (y, q.1)) q.2) 2 μ_box ∧
    MemLp (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      deriv (fun τ ↦ u (q.2, τ)) q.1) 2 μ_box ∧
    MemLp (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      Δ (fun y ↦ u (y, q.1)) q.2) 2 μ_box ∧
    MemLp (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      TauCeti.PDE.heatOp u q.2 q.1) 2 μ_box := by
  intro μ_box
  rcases TauCeti.PDE.isParabolicStrongH21Dirichlet_iff.mp hu with
    ⟨hu_m, hdt_m, hg_m, hΔ_m, _, hbulk, _, _, _, _⟩
  have hbulk_sw : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      u (q.2, q.1) ^ 2 + ‖gradient (fun y ↦ u (y, q.1)) q.2‖ ^ 2 +
        deriv (fun τ ↦ u (q.2, τ)) q.1 ^ 2 + Δ (fun y ↦ u (y, q.1)) q.2 ^ 2) μ_box := by
    have h1 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        u p ^ 2 + ‖gradient (fun y ↦ u (y, p.2)) p.1‖ ^ 2 +
          deriv (fun τ ↦ u (p.1, τ)) p.2 ^ 2 + Δ (fun y ↦ u (y, p.2)) p.1 ^ 2)
        (Ω ×ˢ Ioc a b) volume :=
      hbulk.mono_set (prod_mono Subset.rfl Ioc_subset_Icc_self)
    have hsw := h1.swap
    rwa [IntegrableOn, ← Measure.prod_restrict] at hsw
  have hu_mem : MemLp (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ u (q.2, q.1)) 2 μ_box := by
    refine (memLp_two_iff_integrable_sq (hu_m.comp measurable_swap).aestronglyMeasurable).mpr ?_
    refine hbulk_sw.mono'
      (((hu_m.comp measurable_swap).pow_const 2).aestronglyMeasurable)
      (Eventually.of_forall fun ⟨t, x⟩ ↦ ?_)
    dsimp only [Function.comp_def, Prod.swap_prod_mk]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have : 0 ≤ ‖gradient (fun y ↦ u (y, t)) x‖ ^ 2 +
        deriv (fun τ ↦ u (x, τ)) t ^ 2 + Δ (fun y ↦ u (y, t)) x ^ 2 := by positivity
    linarith
  have hg_mem : MemLp (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      gradient (fun y ↦ u (y, q.1)) q.2) 2 μ_box := by
    refine (memLp_two_iff_integrable_sq_norm
      (hg_m.comp measurable_swap).aestronglyMeasurable).mpr ?_
    refine hbulk_sw.mono'
      (((hg_m.comp measurable_swap).norm.pow_const 2).aestronglyMeasurable)
      (Eventually.of_forall fun ⟨t, x⟩ ↦ ?_)
    dsimp only [Function.comp_def, Prod.swap_prod_mk]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have : 0 ≤ u (x, t) ^ 2 + deriv (fun τ ↦ u (x, τ)) t ^ 2 +
        Δ (fun y ↦ u (y, t)) x ^ 2 := by positivity
    linarith
  have hdt_mem : MemLp (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      deriv (fun τ ↦ u (q.2, τ)) q.1) 2 μ_box := by
    refine (memLp_two_iff_integrable_sq (hdt_m.comp measurable_swap).aestronglyMeasurable).mpr ?_
    refine hbulk_sw.mono'
      (((hdt_m.comp measurable_swap).pow_const 2).aestronglyMeasurable)
      (Eventually.of_forall fun ⟨t, x⟩ ↦ ?_)
    dsimp only [Function.comp_def, Prod.swap_prod_mk]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have : 0 ≤ u (x, t) ^ 2 + ‖gradient (fun y ↦ u (y, t)) x‖ ^ 2 +
        Δ (fun y ↦ u (y, t)) x ^ 2 := by positivity
    linarith
  have hΔ_mem : MemLp (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      Δ (fun y ↦ u (y, q.1)) q.2) 2 μ_box := by
    refine (memLp_two_iff_integrable_sq (hΔ_m.comp measurable_swap).aestronglyMeasurable).mpr ?_
    refine hbulk_sw.mono'
      (((hΔ_m.comp measurable_swap).pow_const 2).aestronglyMeasurable)
      (Eventually.of_forall fun ⟨t, x⟩ ↦ ?_)
    dsimp only [Function.comp_def, Prod.swap_prod_mk]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have : 0 ≤ u (x, t) ^ 2 + ‖gradient (fun y ↦ u (y, t)) x‖ ^ 2 +
        deriv (fun τ ↦ u (x, τ)) t ^ 2 := by positivity
    linarith
  have hheat_eq : (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ TauCeti.PDE.heatOp u q.2 q.1) =
      (fun q ↦ deriv (fun τ ↦ u (q.2, τ)) q.1) - fun q ↦ Δ (fun y ↦ u (y, q.1)) q.2 := by
    ext q; simp [TauCeti.PDE.heatOp_apply]
  refine ⟨hu_mem, hg_mem, hdt_mem, hΔ_mem, hheat_eq ▸ hdt_mem.sub hΔ_mem⟩

private lemma strongH21_memLp_lat {Ω Γ : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    {a b : ℝ} (hGG : IsGaussGreenBoundaryDomain Ω D) (hΓ_sub : Γ ⊆ frontier Ω)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu : TauCeti.PDE.IsParabolicStrongH21Dirichlet Ω D a b u) :
    MemLp (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ⟪gradient (fun y ↦ u (y, q.1)) q.2, D.outwardNormal q.2⟫_ℝ)
      2 ((volume.restrict (Ioc a b)).prod (D.boundaryMeasure.restrict Γ)) := by
  have : IsFiniteMeasure D.boundaryMeasure :=
    (isGaussGreenBoundaryDomain_iff.mp hGG).2.2.2.1
  have : IsFiniteMeasure (D.boundaryMeasure.restrict Γ) := inferInstance
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp⟩
  have hmeas_ν : Measurable D.outwardNormal :=
    (isGaussGreenBoundaryDomain_iff.mp hGG).2.2.2.2.2.1
  rcases TauCeti.PDE.isParabolicStrongH21Dirichlet_iff.mp hu with
    ⟨_, _, hg_m, _, _, _, hbdry_int, _, _, _⟩
  have hm : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ⟪gradient (fun y ↦ u (y, q.1)) q.2, D.outwardNormal q.2⟫_ℝ) :=
    continuous_inner.measurable.comp
      ((hg_m.comp measurable_swap).prodMk (hmeas_ν.comp measurable_snd))
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_
  have h1 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      ⟪gradient (fun y ↦ u (y, p.2)) p.1, D.outwardNormal p.1⟫_ℝ ^ 2)
      (Γ ×ˢ Ioc a b) (D.boundaryMeasure.prod volume) :=
    hbdry_int.mono_set (prod_mono hΓ_sub Ioc_subset_Icc_self)
  have hsw := h1.swap
  rw [IntegrableOn, ← Measure.prod_restrict] at hsw
  simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap, Real.norm_eq_abs, sq_abs] using hsw

private lemma integrable_sq_mul_bounded_sc {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f w : α → ℝ} {M_w : ℝ} (hf : MemLp f 2 ν) (hw_m : AEStronglyMeasurable w ν)
    (hw_bd : ∀ᵐ p ∂ν, 0 ≤ w p ∧ w p ≤ M_w) :
    Integrable (fun p ↦ f p ^ 2 * w p) ν := by
  have hf2 : Integrable (fun p ↦ f p ^ 2) ν := by
    simpa only [Real.norm_eq_abs, sq_abs] using hf.norm.integrable_sq
  refine (hf2.const_mul M_w).mono' ((hf.aestronglyMeasurable.pow 2).mul hw_m) ?_
  filter_upwards [hw_bd] with p ⟨hp0, hpM⟩
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hp0)]
  exact (mul_le_mul_of_nonneg_left hpM (sq_nonneg _)).trans_eq (mul_comm _ _)

private lemma lhs_carleman_eq_sum {Ω : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    {a b s M_w : ℝ} (hab : a ≤ b)
    {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hw_cont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ w p.1 p.2))
    (hw_bd : ∀ p ∈ closure Ω ×ˢ Icc a b, 0 ≤ w p.1 p.2 ∧ w p.1 p.2 ≤ M_w)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu : TauCeti.PDE.IsParabolicStrongH21Dirichlet Ω D a b u) :
    let μ_box := (volume.restrict (Ioc a b)).prod (volume.restrict Ω)
    (∫ t in a..b, ∫ x in Ω,
      ((1 / s) * (deriv (fun τ ↦ u (x, τ)) t ^ 2 + Δ (fun y ↦ u (y, t)) x ^ 2) +
        s * ‖gradient (fun y ↦ u (y, t)) x‖ ^ 2 + s ^ 3 * u (x, t) ^ 2) * w x t) =
      (1 / s) * (∫ q, deriv (fun τ ↦ u (q.2, τ)) q.1 ^ 2 * w q.2 q.1 ∂μ_box) +
      (1 / s) * (∫ q, Δ (fun y ↦ u (y, q.1)) q.2 ^ 2 * w q.2 q.1 ∂μ_box) +
      s * (∫ q, ‖gradient (fun y ↦ u (y, q.1)) q.2‖ ^ 2 * w q.2 q.1 ∂μ_box) +
      s ^ 3 * (∫ q, u (q.2, q.1) ^ 2 * w q.2 q.1 ∂μ_box) := by
  intro μ_box
  obtain ⟨hu_m, hg_m, hdt_m, hΔ_m, _⟩ := strongH21_memLp_box hu
  have hw_m : AEStronglyMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ w q.2 q.1) μ_box :=
    (hw_cont.comp continuous_swap).measurable.aestronglyMeasurable
  have hw_ae : ∀ᵐ q ∂μ_box, 0 ≤ w q.2 q.1 ∧ w q.2 q.1 ≤ M_w := by
    have hsub := hw_bd
    dsimp only [μ_box]
    rw [Measure.prod_restrict]
    refine ae_restrict_of_ae_restrict_of_subset (Set.prod_mono Ioc_subset_Icc_self subset_closure)
      ((ae_restrict_iff' (measurableSet_Icc.prod isClosed_closure.measurableSet)).mpr
        (Eventually.of_forall fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ hsub ⟨x, t⟩ ⟨hx, ht⟩))
  have hi_u := integrable_sq_mul_bounded_sc hu_m hw_m hw_ae
  have hi_g : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ‖gradient (fun y ↦ u (y, q.1)) q.2‖ ^ 2 * w q.2 q.1) μ_box :=
    integrable_sq_mul_bounded_sc hg_m.norm hw_m hw_ae
  have hi_dt := integrable_sq_mul_bounded_sc hdt_m hw_m hw_ae
  have hi_Δ := integrable_sq_mul_bounded_sc hΔ_m hw_m hw_ae
  have hi_lhs : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ((1 / s) * (deriv (fun τ ↦ u (q.2, τ)) q.1 ^ 2 + Δ (fun y ↦ u (y, q.1)) q.2 ^ 2) +
        s * ‖gradient (fun y ↦ u (y, q.1)) q.2‖ ^ 2 + s ^ 3 * u (q.2, q.1) ^ 2) *
        w q.2 q.1) μ_box := by
    have hsum := (((hi_dt.const_mul (1 / s)).add (hi_Δ.const_mul (1 / s))).add
      (hi_g.const_mul s)).add (hi_u.const_mul (s ^ 3))
    refine hsum.congr (Eventually.of_forall fun q ↦ ?_)
    dsimp only [Pi.add_apply]; ring
  rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_prod _ hi_lhs]
  have hi1 := hi_dt.const_mul (1 / s)
  have hi2 := hi_Δ.const_mul (1 / s)
  have hi3 := hi_g.const_mul s
  have hi4 := hi_u.const_mul (s ^ 3)
  have heq : (∫ q, ((1 / s) * (deriv (fun τ ↦ u (q.2, τ)) q.1 ^ 2 +
          Δ (fun y ↦ u (y, q.1)) q.2 ^ 2) +
        s * ‖gradient (fun y ↦ u (y, q.1)) q.2‖ ^ 2 + s ^ 3 * u (q.2, q.1) ^ 2) *
        w q.2 q.1 ∂μ_box) =
      ∫ q, (((1 / s) * (deriv (fun τ ↦ u (q.2, τ)) q.1 ^ 2 * w q.2 q.1) +
        (1 / s) * (Δ (fun y ↦ u (y, q.1)) q.2 ^ 2 * w q.2 q.1)) +
        s * (‖gradient (fun y ↦ u (y, q.1)) q.2‖ ^ 2 * w q.2 q.1) +
        s ^ 3 * (u (q.2, q.1) ^ 2 * w q.2 q.1)) ∂μ_box :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  dsimp only [μ_box] at heq hi3
  rw [heq]
  have hi12 : Integrable (fun q ↦
      1 / s * (deriv (fun τ ↦ u (q.2, τ)) q.1 ^ 2 * w q.2 q.1) +
      1 / s * (Δ (fun y ↦ u (y, q.1)) q.2 ^ 2 * w q.2 q.1))
      ((volume.restrict (Ioc a b)).prod (volume.restrict Ω)) := hi1.add hi2
  have hi123 : Integrable (fun q ↦
      1 / s * (deriv (fun τ ↦ u (q.2, τ)) q.1 ^ 2 * w q.2 q.1) +
      1 / s * (Δ (fun y ↦ u (y, q.1)) q.2 ^ 2 * w q.2 q.1) +
      s * (‖gradient (fun y ↦ u (y, q.1)) q.2‖ ^ 2 * w q.2 q.1))
      ((volume.restrict (Ioc a b)).prod (volume.restrict Ω)) := hi12.add hi3
  rw [integral_add hi123 hi4, integral_add hi12 hi3, integral_add hi1 hi2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]

private lemma strongH21_slice_energy_eq {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {D : GaussGreenBundle n} {a b : ℝ} {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu : TauCeti.PDE.IsParabolicStrongH21Dirichlet Ω D a b u)
    {t : ℝ} (ht : t ∈ Icc a b) :
    MemLp (fun x ↦ u (x, t)) 2 (volume.restrict Ω) ∧
    MemLp (fun x ↦ gradient (fun y ↦ u (y, t)) x) 2 (volume.restrict Ω) ∧
    TauCeti.PDE.carlemanSliceEnergy u Ω t =
      (∫ x in Ω, u (x, t) ^ 2) + (∫ x in Ω, ‖gradient (fun y ↦ u (y, t)) x‖ ^ 2) := by
  rcases TauCeti.PDE.isParabolicStrongH21Dirichlet_iff.mp hu with
    ⟨hu_m, _, hg_m, _, hslice, _, _, _, _, _⟩
  have h1 : MemLp (fun x ↦ u (x, t)) 2 (volume.restrict Ω) := by
    have hm : Measurable (fun x ↦ u (x, t)) := hu_m.comp (measurable_id.prodMk measurable_const)
    refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_
    simpa only [IntegrableOn, Real.norm_eq_abs, sq_abs] using (hslice t ht).1
  have h2 : MemLp (fun x ↦ gradient (fun y ↦ u (y, t)) x) 2 (volume.restrict Ω) := by
    have hm : Measurable (fun x ↦ gradient (fun y ↦ u (y, t)) x) :=
      hg_m.comp (measurable_id.prodMk measurable_const)
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr (hslice t ht).2
  refine ⟨h1, h2, ?_⟩
  rw [TauCeti.PDE.carlemanSliceEnergy_apply, integral_add (hslice t ht).1 (hslice t ht).2]

/-- **Global parabolic Carleman estimate for strong $H^{2,1}$ Dirichlet functions.**
Extends `TauCeti.PDE.parabolic_carleman_estimate_of_smoothDomain` from $C^2(\mathbb{R}^n \times
\mathbb{R})$ functions to all strong parabolic Sobolev Dirichlet functions
`TauCeti.PDE.IsParabolicStrongH21Dirichlet Ω D (t₀ - δ) (t₀ + δ) z`. -/
theorem parabolic_carleman_estimate_strongH21 {n : ℕ} (hn : 1 ≤ n)
    {Ω Γ : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {c_d β δ t₀ : ℝ}
    (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    (hGG : IsGaussGreenBoundaryDomain Ω D)
    (hΓ_sub : Γ ⊆ frontier Ω) (hΓ_meas : MeasurableSet Γ) (hd : ContDiff ℝ 4 d)
    (hc_d : 0 < c_d) (hgrad_d : ∀ x ∈ closure Ω, c_d ≤ ‖gradient d x‖)
    (hΓ_sign : ∀ᵐ x ∂D.boundaryMeasure, x ∈ frontier Ω \ Γ →
      ⟪gradient d x, D.outwardNormal x⟫_ℝ ≤ 0)
    (hδ : 0 < δ) :
    ∃ lam₀ > 0, ∀ lam ≥ lam₀, ∃ s₀ > 0, ∃ C > 0, ∀ s ≥ s₀,
      ∀ Φ_end : ℝ, (∀ x ∈ closure Ω, TauCeti.PDE.carlemanPhi d lam β t₀ x (t₀ + δ) ≤ Φ_end) →
      ∀ z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
      TauCeti.PDE.IsParabolicStrongH21Dirichlet Ω D (t₀ - δ) (t₀ + δ) z →
      (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω,
          ((1 / s) * (deriv (fun τ ↦ z (x, τ)) t ^ 2 + Δ (fun y ↦ z (y, t)) x ^ 2) +
            s * ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 + s ^ 3 * z (x, t) ^ 2) *
          TauCeti.PDE.carlemanWeight d lam β t₀ s x t) ≤
        C * (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω,
            TauCeti.PDE.heatOp z x t ^ 2 * TauCeti.PDE.carlemanWeight d lam β t₀ s x t) +
          C * s * (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
              ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 *
              TauCeti.PDE.carlemanWeight d lam β t₀ s x t ∂D.boundaryMeasure) +
          C * (1 + s ^ 2) * Real.exp (2 * s * Φ_end) *
            (TauCeti.PDE.carlemanSliceEnergy z Ω (t₀ - δ) +
              TauCeti.PDE.carlemanSliceEnergy z Ω (t₀ + δ)) := by
  obtain ⟨lam₀, hlam₀, hbase⟩ := TauCeti.PDE.parabolic_carleman_estimate_of_smoothDomain
    (β := β) (t₀ := t₀) hΩ.isSmoothBoundedDomain hGG hΓ_sub hΓ_meas hd hc_d hgrad_d hΓ_sign hδ
  refine ⟨lam₀, hlam₀, fun lam hlam ↦ ?_⟩
  obtain ⟨s₀, hs₀, C, hC, hcar⟩ := hbase lam hlam
  refine ⟨s₀, hs₀, C, hC, fun s hs Φ_end hΦ_end z hz ↦ ?_⟩
  let a : ℝ := t₀ - δ
  let b : ℝ := t₀ + δ
  have hab_lt : a < b := by dsimp [a, b]; linarith
  have hab : a ≤ b := hab_lt.le
  obtain ⟨v, hv_cd, hv_fr, hlim_u, hlim_g, hlim_dt, hlim_Δ, hlim_h,
      hlim_ua, hlim_ga, hlim_ub, hlim_gb⟩ :=
    exists_contDiff_two_parabolic_approx hn hΩ hGG hab_lt hz
  have hv_sh : ∀ k, TauCeti.PDE.IsParabolicStrongH21Dirichlet Ω D a b (v k) := fun k ↦
    TauCeti.PDE.IsParabolicStrongH21Dirichlet.of_contDiff_two hΩ.isBounded hGG (hv_cd k)
      (fun x hx t ht ↦ hv_fr k t ht x hx)
  let μ_I : Measure ℝ := volume.restrict (Ioc a b)
  let μ_Ω : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict Ω
  let μ_box : Measure (ℝ × EuclideanSpace ℝ (Fin n)) := μ_I.prod μ_Ω
  let μ_Γ : Measure (EuclideanSpace ℝ (Fin n)) := D.boundaryMeasure.restrict Γ
  let μ_lat : Measure (ℝ × EuclideanSpace ℝ (Fin n)) := μ_I.prod μ_Γ
  have : IsFiniteMeasure D.boundaryMeasure :=
    (isGaussGreenBoundaryDomain_iff.mp hGG).2.2.2.1
  have : IsFiniteMeasure μ_Γ := inferInstance
  have : IsFiniteMeasure μ_I := ⟨by simp [μ_I]⟩
  have hw_cont := TauCeti.PDE.continuous_carlemanWeight hd.continuous lam β t₀ s
  obtain ⟨M_w, _, hMw_bd⟩ := exists_nonneg_bound_on_compact_sc
    (hΩ.isBounded.isCompact_closure.prod isCompact_Icc) hw_cont
  have hw_box_bd : ∀ p ∈ closure Ω ×ˢ Icc a b,
      0 ≤ TauCeti.PDE.carlemanWeight d lam β t₀ s p.1 p.2 ∧
      TauCeti.PDE.carlemanWeight d lam β t₀ s p.1 p.2 ≤ M_w := fun p hp ↦
    ⟨(TauCeti.PDE.carlemanWeight_pos ..).le, (le_abs_self _).trans (hMw_bd p hp)⟩
  have hw_box_m : AEStronglyMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      TauCeti.PDE.carlemanWeight d lam β t₀ s q.2 q.1) μ_box :=
    (hw_cont.comp continuous_swap).measurable.aestronglyMeasurable
  have hw_box_ae : ∀ᵐ q ∂μ_box,
      0 ≤ TauCeti.PDE.carlemanWeight d lam β t₀ s q.2 q.1 ∧
      TauCeti.PDE.carlemanWeight d lam β t₀ s q.2 q.1 ≤ M_w := by
    dsimp only [μ_box, μ_I, μ_Ω]
    rw [Measure.prod_restrict]
    exact ae_restrict_of_ae_restrict_of_subset (Set.prod_mono Ioc_subset_Icc_self subset_closure)
      ((ae_restrict_iff' (measurableSet_Icc.prod isClosed_closure.measurableSet)).mpr
        (Eventually.of_forall fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ hw_box_bd ⟨x, t⟩ ⟨hx, ht⟩))
  have hw_lat_m : AEStronglyMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      TauCeti.PDE.carlemanWeight d lam β t₀ s q.2 q.1) μ_lat :=
    (hw_cont.comp continuous_swap).measurable.aestronglyMeasurable
  have hw_lat_ae : ∀ᵐ q ∂μ_lat,
      0 ≤ TauCeti.PDE.carlemanWeight d lam β t₀ s q.2 q.1 ∧
      TauCeti.PDE.carlemanWeight d lam β t₀ s q.2 q.1 ≤ M_w := by
    dsimp only [μ_lat, μ_I, μ_Γ]
    rw [Measure.prod_restrict]
    exact ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono Ioc_subset_Icc_self (hΓ_sub.trans frontier_subset_closure))
      ((ae_restrict_iff' (measurableSet_Icc.prod isClosed_closure.measurableSet)).mpr
        (Eventually.of_forall fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ hw_box_bd ⟨x, t⟩ ⟨hx, ht⟩))
  have h1_ae : ∀ᵐ x ∂μ_Ω, (0 : ℝ) ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ (1 : ℝ) :=
    Eventually.of_forall fun _ ↦ ⟨zero_le_one, le_rfl⟩
  obtain ⟨hz_u, hz_g, hz_dt, hz_Δ, hz_heat⟩ := strongH21_memLp_box hz
  have hv_box := fun k ↦ strongH21_memLp_box (hv_sh k)
  have hbox_sq_eq : ∀ {f : ℕ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
      {f₀ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ},
      (∀ k, MemLp (f k) 2 μ_box) → MemLp f₀ 2 μ_box →
      Tendsto (fun k ↦ ∫ t in a..b, ∫ x in Ω, (f k (t, x) - f₀ (t, x)) ^ 2) atTop (𝓝 0) →
      Tendsto (fun k ↦ ∫ q, (f k q - f₀ q) ^ 2 ∂μ_box) atTop (𝓝 0) := by
    intro f f₀ hfk hf₀ hlim
    refine hlim.congr fun k ↦ ?_
    have hi : Integrable (fun q ↦ (f k q - f₀ q) ^ 2) μ_box := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
        ((hfk k).sub hf₀).norm.integrable_sq
    rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_prod _ hi]
  have hlim_u_w := tendsto_integral_real_sq_mul_weight_of_tendsto_sub hw_box_m hw_box_ae
    hz_u (fun k ↦ (hv_box k).1)
    (hbox_sq_eq (fun k ↦ (hv_box k).1) hz_u hlim_u)
  have hlim_g_w := tendsto_integral_sq_mul_weight_of_tendsto_sub hw_box_m hw_box_ae
    hz_g (fun k ↦ (hv_box k).2.1) (by
      refine hlim_g.congr fun k ↦ ?_
      have hi : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
          ‖gradient (fun y ↦ v k (y, q.1)) q.2 - gradient (fun y ↦ z (y, q.1)) q.2‖ ^ 2)
          μ_box := (((hv_box k).2.1).sub hz_g).norm.integrable_sq
      rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_prod _ hi])
  have hlim_dt_w := tendsto_integral_real_sq_mul_weight_of_tendsto_sub hw_box_m hw_box_ae
    hz_dt (fun k ↦ (hv_box k).2.2.1)
    (hbox_sq_eq (fun k ↦ (hv_box k).2.2.1) hz_dt hlim_dt)
  have hlim_Δ_w := tendsto_integral_real_sq_mul_weight_of_tendsto_sub hw_box_m hw_box_ae
    hz_Δ (fun k ↦ (hv_box k).2.2.2.1)
    (hbox_sq_eq (fun k ↦ (hv_box k).2.2.2.1) hz_Δ hlim_Δ)
  have hlim_heat_sub : Tendsto (fun k ↦ ∫ q,
      (TauCeti.PDE.heatOp (v k) q.2 q.1 - TauCeti.PDE.heatOp z q.2 q.1) ^ 2 ∂μ_box)
      atTop (𝓝 0) := by
    have hle : ∀ k, (∫ q, (TauCeti.PDE.heatOp (v k) q.2 q.1 -
          TauCeti.PDE.heatOp z q.2 q.1) ^ 2 ∂μ_box) ≤
        2 * (∫ t in a..b, ∫ x in Ω,
          (deriv (fun τ ↦ v k (x, τ)) t - deriv (fun τ ↦ z (x, τ)) t) ^ 2) +
        2 * (∫ t in a..b, ∫ x in Ω,
          (Δ (fun y ↦ v k (y, t)) x - Δ (fun y ↦ z (y, t)) x) ^ 2) := fun k ↦ by
      have hi_h : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
          (TauCeti.PDE.heatOp (v k) q.2 q.1 - TauCeti.PDE.heatOp z q.2 q.1) ^ 2) μ_box := by
        simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
          ((hv_box k).2.2.2.2.sub hz_heat).norm.integrable_sq
      have hi_dt : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
          (deriv (fun τ ↦ v k (q.2, τ)) q.1 - deriv (fun τ ↦ z (q.2, τ)) q.1) ^ 2) μ_box := by
        simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
          ((hv_box k).2.2.1.sub hz_dt).norm.integrable_sq
      have hi_Δ : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
          (Δ (fun y ↦ v k (y, q.1)) q.2 - Δ (fun y ↦ z (y, q.1)) q.2) ^ 2) μ_box := by
        simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
          ((hv_box k).2.2.2.1.sub hz_Δ).norm.integrable_sq
      have hm := integral_mono hi_h ((hi_dt.const_mul 2).add (hi_Δ.const_mul 2)) fun q ↦ by
        simp only [TauCeti.PDE.heatOp_apply, Pi.add_apply]
        set d1 := deriv (fun τ ↦ v k (q.2, τ)) q.1 - deriv (fun τ ↦ z (q.2, τ)) q.1
        set d2 := Δ (fun y ↦ v k (y, q.1)) q.2 - Δ (fun y ↦ z (y, q.1)) q.2
        have heq : deriv (fun τ ↦ v k (q.2, τ)) q.1 - Δ (fun y ↦ v k (y, q.1)) q.2 -
            (deriv (fun τ ↦ z (q.2, τ)) q.1 - Δ (fun y ↦ z (y, q.1)) q.2) = d1 - d2 := by ring
        rw [heq]; nlinarith [sq_nonneg (d1 + d2)]
      dsimp only [Pi.add_apply, μ_box, μ_I, μ_Ω] at hi_dt hi_Δ hm
      rw [integral_add (hi_dt.const_mul 2) (hi_Δ.const_mul 2), integral_const_mul,
        integral_const_mul, MeasureTheory.integral_prod _ hi_dt,
        MeasureTheory.integral_prod _ hi_Δ, ← intervalIntegral.integral_of_le hab,
        ← intervalIntegral.integral_of_le hab] at hm
      exact hm
    have h0 : Tendsto (fun k ↦ 2 * (∫ t in a..b, ∫ x in Ω,
          (deriv (fun τ ↦ v k (x, τ)) t - deriv (fun τ ↦ z (x, τ)) t) ^ 2) +
        2 * (∫ t in a..b, ∫ x in Ω,
          (Δ (fun y ↦ v k (y, t)) x - Δ (fun y ↦ z (y, t)) x) ^ 2)) atTop (𝓝 0) := by
      simpa [mul_zero, add_zero] using (hlim_dt.const_mul 2).add (hlim_Δ.const_mul 2)
    exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hle h0
  have hlim_heat_w := tendsto_integral_real_sq_mul_weight_of_tendsto_sub hw_box_m hw_box_ae
    hz_heat (fun k ↦ (hv_box k).2.2.2.2) hlim_heat_sub
  have hheat_eq_iter : ∀ {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ},
      TauCeti.PDE.IsParabolicStrongH21Dirichlet Ω D a b u →
      (∫ t in a..b, ∫ x in Ω, TauCeti.PDE.heatOp u x t ^ 2 *
        TauCeti.PDE.carlemanWeight d lam β t₀ s x t) =
      ∫ q, TauCeti.PDE.heatOp u q.2 q.1 ^ 2 *
        TauCeti.PDE.carlemanWeight d lam β t₀ s q.2 q.1 ∂μ_box := fun hu' ↦ by
    have hi := integrable_sq_mul_bounded_sc (strongH21_memLp_box hu').2.2.2.2 hw_box_m hw_box_ae
    rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_prod _ hi]
  have hmeas_ν : Measurable D.outwardNormal :=
    (isGaussGreenBoundaryDomain_iff.mp hGG).2.2.2.2.2.1
  have hcompl_zero : D.boundaryMeasure (frontier Ω)ᶜ = 0 :=
    (isGaussGreenBoundaryDomain_iff.mp hGG).2.2.2.2.1
  have hres_fr : D.boundaryMeasure.restrict (frontier Ω) = D.boundaryMeasure :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hcompl_zero)
  let μ_bdry : Measure (ℝ × EuclideanSpace ℝ (Fin n)) := μ_I.prod D.boundaryMeasure
  have hz_lat := strongH21_memLp_lat hGG hΓ_sub hz
  have hv_lat := fun k ↦ strongH21_memLp_lat hGG hΓ_sub (hv_sh k)
  have hz_bdry : MemLp (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ⟪gradient (fun y ↦ z (y, q.1)) q.2, D.outwardNormal q.2⟫_ℝ) 2 μ_bdry := by
    have h := strongH21_memLp_lat hGG Subset.rfl hz
    rwa [hres_fr] at h
  have hv_bdry : ∀ k, MemLp (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ⟪gradient (fun y ↦ v k (y, q.1)) q.2, D.outwardNormal q.2⟫_ℝ) 2 μ_bdry := fun k ↦ by
    have h := strongH21_memLp_lat hGG Subset.rfl (hv_sh k)
    rwa [hres_fr] at h
  have hlim_lat_sub : Tendsto (fun k ↦ ∫ q,
      (⟪gradient (fun y ↦ v k (y, q.1)) q.2, D.outwardNormal q.2⟫_ℝ -
        ⟪gradient (fun y ↦ z (y, q.1)) q.2, D.outwardNormal q.2⟫_ℝ) ^ 2 ∂μ_lat)
      atTop (𝓝 0) := by
    have hle : ∀ k, (∫ q, (⟪gradient (fun y ↦ v k (y, q.1)) q.2, D.outwardNormal q.2⟫_ℝ -
          ⟪gradient (fun y ↦ z (y, q.1)) q.2, D.outwardNormal q.2⟫_ℝ) ^ 2 ∂μ_lat) ≤
        ∫ t in a..b, ∫ x,
          (⟪gradient (fun y ↦ v k (y, t)) x, D.outwardNormal x⟫_ℝ -
            ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ) ^ 2 ∂D.boundaryMeasure :=
      fun k ↦ by
      have hi_bdry : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
          (⟪gradient (fun y ↦ v k (y, q.1)) q.2, D.outwardNormal q.2⟫_ℝ -
            ⟪gradient (fun y ↦ z (y, q.1)) q.2, D.outwardNormal q.2⟫_ℝ) ^ 2) μ_bdry := by
        simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
          ((hv_bdry k).sub hz_bdry).norm.integrable_sq
      have hlat_eq : μ_lat = μ_bdry.restrict (Set.univ ×ˢ Γ) := by
        dsimp only [μ_lat, μ_bdry]
        conv_lhs => rw [← Measure.restrict_univ (μ := μ_I)]
        rw [Measure.prod_restrict]
      rw [hlat_eq]
      have hsub_le := setIntegral_le_integral (s := Set.univ ×ˢ Γ) hi_bdry
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
      dsimp only [μ_bdry, μ_I] at hi_bdry hsub_le ⊢
      rw [MeasureTheory.integral_prod _ hi_bdry, ← intervalIntegral.integral_of_le hab] at hsub_le
      exact hsub_le
    exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hle hlim_h
  have hlim_lat_w := tendsto_integral_real_sq_mul_weight_of_tendsto_sub hw_lat_m hw_lat_ae
    hz_lat hv_lat hlim_lat_sub
  have hlat_eq_iter : ∀ {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ},
      TauCeti.PDE.IsParabolicStrongH21Dirichlet Ω D a b u →
      (∫ t in a..b, ∫ x in Γ,
        ⟪gradient (fun y ↦ u (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 *
          TauCeti.PDE.carlemanWeight d lam β t₀ s x t ∂D.boundaryMeasure) =
      ∫ q, ⟪gradient (fun y ↦ u (y, q.1)) q.2, D.outwardNormal q.2⟫_ℝ ^ 2 *
        TauCeti.PDE.carlemanWeight d lam β t₀ s q.2 q.1 ∂μ_lat := fun hu' ↦ by
    have hi := integrable_sq_mul_bounded_sc (strongH21_memLp_lat hGG hΓ_sub hu')
      hw_lat_m hw_lat_ae
    dsimp only [μ_lat, μ_Γ] at hi ⊢
    rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_prod _ hi]
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Icc a b := ⟨hab, le_rfl⟩
  obtain ⟨hz_ua, hz_ga, hEa_z⟩ := strongH21_slice_energy_eq hz ha_mem
  obtain ⟨hz_ub, hz_gb, hEb_z⟩ := strongH21_slice_energy_eq hz hb_mem
  have hv_ep_a := fun k ↦ strongH21_slice_energy_eq (hv_sh k) ha_mem
  have hv_ep_b := fun k ↦ strongH21_slice_energy_eq (hv_sh k) hb_mem
  have hlim_ua_w : Tendsto (fun k ↦ ∫ x in Ω, v k (x, a) ^ 2) atTop
      (𝓝 (∫ x in Ω, z (x, a) ^ 2)) := by
    simpa only [mul_one] using tendsto_integral_real_sq_mul_weight_of_tendsto_sub
      aestronglyMeasurable_const h1_ae hz_ua (fun k ↦ (hv_ep_a k).1) hlim_ua
  have hlim_ga_w : Tendsto (fun k ↦ ∫ x in Ω, ‖gradient (fun y ↦ v k (y, a)) x‖ ^ 2) atTop
      (𝓝 (∫ x in Ω, ‖gradient (fun y ↦ z (y, a)) x‖ ^ 2)) := by
    simpa only [mul_one] using tendsto_integral_sq_mul_weight_of_tendsto_sub
      aestronglyMeasurable_const h1_ae hz_ga (fun k ↦ (hv_ep_a k).2.1) hlim_ga
  have hlim_ub_w : Tendsto (fun k ↦ ∫ x in Ω, v k (x, b) ^ 2) atTop
      (𝓝 (∫ x in Ω, z (x, b) ^ 2)) := by
    simpa only [mul_one] using tendsto_integral_real_sq_mul_weight_of_tendsto_sub
      aestronglyMeasurable_const h1_ae hz_ub (fun k ↦ (hv_ep_b k).1) hlim_ub
  have hlim_gb_w : Tendsto (fun k ↦ ∫ x in Ω, ‖gradient (fun y ↦ v k (y, b)) x‖ ^ 2) atTop
      (𝓝 (∫ x in Ω, ‖gradient (fun y ↦ z (y, b)) x‖ ^ 2)) := by
    simpa only [mul_one] using tendsto_integral_sq_mul_weight_of_tendsto_sub
      aestronglyMeasurable_const h1_ae hz_gb (fun k ↦ (hv_ep_b k).2.1) hlim_gb
  have hEa_lim : Tendsto (fun k ↦ TauCeti.PDE.carlemanSliceEnergy (v k) Ω a) atTop
      (𝓝 (TauCeti.PDE.carlemanSliceEnergy z Ω a)) := by
    rw [hEa_z]
    exact (hlim_ua_w.add hlim_ga_w).congr fun k ↦ (hv_ep_a k).2.2.symm
  have hEb_lim : Tendsto (fun k ↦ TauCeti.PDE.carlemanSliceEnergy (v k) Ω b) atTop
      (𝓝 (TauCeti.PDE.carlemanSliceEnergy z Ω b)) := by
    rw [hEb_z]
    exact (hlim_ub_w.add hlim_gb_w).congr fun k ↦ (hv_ep_b k).2.2.symm
  have hLHS_lim : Tendsto (fun k ↦ ∫ t in a..b, ∫ x in Ω,
        ((1 / s) * (deriv (fun τ ↦ v k (x, τ)) t ^ 2 + Δ (fun y ↦ v k (y, t)) x ^ 2) +
          s * ‖gradient (fun y ↦ v k (y, t)) x‖ ^ 2 + s ^ 3 * v k (x, t) ^ 2) *
          TauCeti.PDE.carlemanWeight d lam β t₀ s x t) atTop
      (𝓝 (∫ t in a..b, ∫ x in Ω,
        ((1 / s) * (deriv (fun τ ↦ z (x, τ)) t ^ 2 + Δ (fun y ↦ z (y, t)) x ^ 2) +
          s * ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 + s ^ 3 * z (x, t) ^ 2) *
          TauCeti.PDE.carlemanWeight d lam β t₀ s x t)) := by
    have hsum := (((hlim_dt_w.const_mul (1 / s)).add (hlim_Δ_w.const_mul (1 / s))).add
      (hlim_g_w.const_mul s)).add (hlim_u_w.const_mul (s ^ 3))
    rw [← lhs_carleman_eq_sum hab hw_cont hw_box_bd hz] at hsum
    exact hsum.congr fun k ↦
      (lhs_carleman_eq_sum hab hw_cont hw_box_bd (hv_sh k)).symm
  have hRHS_lim : Tendsto (fun k ↦
        C * (∫ t in a..b, ∫ x in Ω, TauCeti.PDE.heatOp (v k) x t ^ 2 *
          TauCeti.PDE.carlemanWeight d lam β t₀ s x t) +
        C * s * (∫ t in a..b, ∫ x in Γ,
          ⟪gradient (fun y ↦ v k (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 *
            TauCeti.PDE.carlemanWeight d lam β t₀ s x t ∂D.boundaryMeasure) +
        C * (1 + s ^ 2) * Real.exp (2 * s * Φ_end) *
          (TauCeti.PDE.carlemanSliceEnergy (v k) Ω a +
            TauCeti.PDE.carlemanSliceEnergy (v k) Ω b)) atTop
      (𝓝 (C * (∫ t in a..b, ∫ x in Ω, TauCeti.PDE.heatOp z x t ^ 2 *
          TauCeti.PDE.carlemanWeight d lam β t₀ s x t) +
        C * s * (∫ t in a..b, ∫ x in Γ,
          ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 *
            TauCeti.PDE.carlemanWeight d lam β t₀ s x t ∂D.boundaryMeasure) +
        C * (1 + s ^ 2) * Real.exp (2 * s * Φ_end) *
          (TauCeti.PDE.carlemanSliceEnergy z Ω a +
            TauCeti.PDE.carlemanSliceEnergy z Ω b))) := by
    have h1 := (hlim_heat_w.const_mul C).congr fun k ↦ by
      rw [← hheat_eq_iter (hv_sh k)]
    rw [← hheat_eq_iter hz] at h1
    have h2 := (hlim_lat_w.const_mul (C * s)).congr fun k ↦ by
      rw [← hlat_eq_iter (hv_sh k)]
    rw [← hlat_eq_iter hz] at h2
    have h3 := (hEa_lim.add hEb_lim).const_mul (C * (1 + s ^ 2) * Real.exp (2 * s * Φ_end))
    exact (h1.add h2).add h3
  exact le_of_tendsto_of_tendsto hLHS_lim hRHS_lim
    (Eventually.of_forall fun k ↦ hcar s hs Φ_end hΦ_end (v k) (hv_cd k) (hv_fr k))

end StrongCarleman

end ParabolicInverseSource

end
