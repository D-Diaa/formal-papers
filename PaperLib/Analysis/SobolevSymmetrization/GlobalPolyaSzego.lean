/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.SymmetricCriticality
public import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
public import PaperLib.Analysis.SobolevSymmetrization.PolyaSzego

import PaperLib.Analysis.NormedSpace.KadecKlee
import PaperLib.Analysis.Sobolev.Duality.Basic
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Function.SchwarzRearrangement.Lipschitz
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Whole-Space Symmetric Decreasing Rearrangement and Pólya–Szegő Inequality in `W^{1,p}(E)`

This module constructs the whole-space symmetric decreasing (Schwarz) rearrangement operator on
`TauCeti.W1p μ (⊤ : Opens E) p` for every `1 < p < ∞` and additive Haar measure `μ` on a
finite-dimensional real inner product space `E`, and proves the whole-space Pólya–Szegő gradient
inequality under standard Lean axioms:

1. **Whole-space Sobolev Schwarz symmetrization** (`MeasureTheory.w1pSchwarzSymmetrization`):
   combines density of smooth compactly supported test functions `C_c^∞(E)` in `W^{1,p}(E)`
   (`TauCeti.W1p.denseRange_ofTestFunctionₗ_top`), the compact-support Lipschitz Pólya–Szegő
   inequality (`TauCeti.integral_norm_gradient_toReal_schwarzRearrangement_rpow_le`), `L^p`
   contraction of Schwarz rearrangement (`TauCeti.eLpNorm_edist_schwarzRearrangement_le`), weak
   sequential compactness (`TauCeti.W1p.exists_subseq_tendsto_toWeakSpace`), and weak lower
   semicontinuity of the `L^p` gradient norm.
2. **Algebraic, order, and invariance properties**: almost-everywhere nonnegativity, behavior on
   `0`, `-u`, and `|u|`, idempotence, dependence only on the almost-everywhere modulus `|u|`, and
   invariance under rigid affine isometries
   (`MeasureTheory.w1pSchwarzSymmetrization_compAffineIsometryEquivL`).
3. **Whole-space Pólya–Szegő gradient inequality**: norm, `eLpNorm`, `p`-th power Bochner
   integral, and `H^1` (`p = 2`) Dirichlet energy forms.
4. **Equimeasurability and `L^q` preservation**: equimeasurability of `‖u*‖ₑ` with `‖u‖ₑ`,
   preservation of `eLpNorm` and `MemLp` for all `q ∈ [0, ∞]`, `L^p` value norm equality, and
   `L^q` power lower/Bochner integral and `Integrable` preservation for all `0 < q < ∞`.
5. **Radial decreasing profile and `H^1_{\mathrm{rad}}(E)` membership**: explicit profile identity
   via `TauCeti.schwarzRearrangementProfile`, existence of a nonnegative radially antitone profile
   on `(0, ∞)`, orthogonal invariance and membership in `TauCeti.w1pRadialSubspace E` for `p = 2`,
   and an explicit translated radial bump witness on `ℝ^3`.

## Main declarations

* `MeasureTheory.w1pSchwarzSymmetrization`,
  `MeasureTheory.schwarzRearrangement_ofReal_abs_value_ae_ne_top`,
  `MeasureTheory.w1pSchwarzSymmetrization_value_ae`,
  `MeasureTheory.w1pSchwarzSymmetrization_value_ae_restrict`,
  `MeasureTheory.w1pSchwarzSymmetrization_eq_of_value_ae`,
  `MeasureTheory.w1pSchwarzSymmetrization_eq_of_value_ae_restrict`.
* `MeasureTheory.w1pSchwarzSymmetrization_nonneg_ae`,
  `MeasureTheory.w1pSchwarzSymmetrization_zero`,
  `MeasureTheory.w1pSchwarzSymmetrization_neg`,
  `MeasureTheory.w1pSchwarzSymmetrization_congr_abs_ae`,
  `MeasureTheory.w1pSchwarzSymmetrization_abs_eq`,
  `MeasureTheory.w1pSchwarzSymmetrization_idem`,
  `MeasureTheory.w1pSchwarzSymmetrization_compAffineIsometryEquivL`.
* `MeasureTheory.norm_gradient_w1pSchwarzSymmetrization_le`,
  `MeasureTheory.eLpNorm_gradient_w1pSchwarzSymmetrization_le`,
  `MeasureTheory.integral_norm_gradient_w1pSchwarzSymmetrization_rpow_le`,
  `MeasureTheory.integral_norm_gradient_w1pSchwarzSymmetrization_sq_le`.
* `MeasureTheory.equimeasurable_w1pSchwarzSymmetrization`,
  `MeasureTheory.eLpNorm_value_w1pSchwarzSymmetrization`,
  `MeasureTheory.memLp_value_w1pSchwarzSymmetrization_iff`,
  `MeasureTheory.norm_value_w1pSchwarzSymmetrization`,
  `MeasureTheory.lintegral_enorm_rpow_w1pSchwarzSymmetrization`,
  `MeasureTheory.integrable_abs_rpow_w1pSchwarzSymmetrization_iff`,
  `MeasureTheory.integral_abs_rpow_w1pSchwarzSymmetrization`.
* `MeasureTheory.value_w1pSchwarzSymmetrization_eq_profile_ae`,
  `MeasureTheory.exists_radial_profile_w1pSchwarzSymmetrization`,
  `MeasureTheory.w1pLinearIsometryEquiv_w1pSchwarzSymmetrization`,
  `MeasureTheory.mem_w1pRadialSubspace_w1pSchwarzSymmetrization`,
  `MeasureTheory.exists_nonradial_w1pSchwarzSymmetrization_euclidean_fin_three`.
-/

public section

noncomputable section

namespace MeasureTheory

open Bornology Filter Metric Set TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

/-! ### 1. Construction and Value Characterization of Whole-Space Sobolev Symmetrization -/

section Construction

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma exists_lipschitzWith_testFunction_top (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∃ K : ℝ≥0, LipschitzWith K (φ : E → ℝ) := by
  obtain ⟨C, hC⟩ := (φ.contDiff.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (φ.hasCompactSupport.fderiv ℝ)
  refine ⟨⟨max C 0, le_max_right _ _⟩,
    lipschitzWith_of_nnNorm_fderiv_le (φ.contDiff.differentiable (by simp)) fun x ↦ ?_⟩
  exact_mod_cast (hC x).trans (le_max_left C 0)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma ae_eq_restrict_top_iff {α : Type*} {μ : Measure E} {f g : E → α} :
    (f =ᵐ[μ.restrict (⊤ : Opens E)] g) ↔ f =ᵐ[μ] g := by
  simp

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma eLpNorm_restrict_top {F : Type*} [TopologicalSpace F] [ENorm F]
    (μ : Measure E) (f : E → F) (q : ℝ≥0∞) :
    eLpNorm f q (μ.restrict (⊤ : Opens E)) = eLpNorm f q μ := by
  simp

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma lp_norm_rpow_eq_integral_univ {F : Type*} [NormedAddCommGroup F] {μ : Measure E}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (g : Lp F p (μ.restrict (⊤ : Opens E))) :
    ‖g‖ ^ p.toReal = ∫ x, ‖g x‖ ^ p.toReal ∂μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hI : 0 ≤ ∫ x, ‖g x‖ ^ p.toReal ∂μ.restrict (⊤ : Opens E) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have h1 : ‖g‖ ^ p.toReal = ∫ x, ‖g x‖ ^ p.toReal ∂μ.restrict (⊤ : Opens E) := by
    rw [Lp.norm_def, (Lp.memLp g).eLpNorm_eq_integral_rpow_norm hp0 hp_top,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hI _), Real.rpow_inv_rpow hI hpr.ne']
  simpa only [Opens.coe_top, Measure.restrict_univ] using h1

private lemma hasCompactSupport_toReal_schwarzRearrangement (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ} (hf_cpt : HasCompactSupport f) :
    HasCompactSupport fun x ↦
      (TauCeti.schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (f y)) x).toReal := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : CompactSpace E := Finite.compactSpace
    exact HasCompactSupport.of_support_subset_isCompact isCompact_univ (subset_univ _)
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall 0 (TauCeti.symmetrizedRadius μ (tsupport f))) fun x hx ↦ ?_
    by_contra hnot
    have hgt : TauCeti.symmetrizedRadius μ (tsupport f) < ‖x‖ := by
      simpa only [mem_closedBall_zero_iff, not_le] using hnot
    have hsup : TauCeti.schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (f y)) x = 0 := by
      refine nonpos_iff_eq_zero.1 (le_of_not_gt fun hpos ↦ ?_)
      rw [TauCeti.lt_schwarzRearrangement_iff] at hpos
      exact hpos.not_ge
        ((measure_mono fun y hy ↦ subset_tsupport f (ENNReal.ofReal_pos.1 hy).ne').trans
          ((TauCeti.addHaar_ball_symmetrizedRadius μ
            hf_cpt.isCompact.measure_lt_top.ne).symm.trans_le
              (measure_mono (ball_subset_ball hgt.le))))
    exact hx (by simp [hsup])

/-- Package a compactly supported globally Lipschitz function on `E` into
`TauCeti.W1p μ (⊤ : Opens E) p` with value `g` and weak gradient `∇ g`. -/
private def w1pTopOfLipschitzCompactSupport (μ : Measure E) [μ.IsAddHaarMeasure]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {K : ℝ≥0} {g : E → ℝ} (hg_lip : LipschitzWith K g)
    (hg_cpt : HasCompactSupport g) : TauCeti.W1p μ (⊤ : Opens E) p :=
  have hμ : μ.restrict ((⊤ : Opens E) : Set E) = μ := by simp
  have hg_mem : MemLp g p (μ.restrict (⊤ : Opens E)) := by
    rw [hμ]
    exact hg_lip.continuous.memLp_of_hasCompactSupport hg_cpt
  have hweak0 := hg_lip.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn_fderiv
    (μ := μ) (Ω := ⊤)
  have hgrad_aesm : AEStronglyMeasurable (∇ g) (μ.restrict (⊤ : Opens E)) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_aestronglyMeasurable
      hweak0.locallyIntegrableOn_deriv.aestronglyMeasurable
  have hdom : MemLp ((tsupport g).indicator fun _ : E ↦ (K : ℝ)) p
      (μ.restrict (⊤ : Opens E)) := by
    rw [hμ]
    exact memLp_indicator_const p (isClosed_tsupport g).measurableSet.nullMeasurableSet (K : ℝ)
      (Or.inr hg_cpt.isCompact.measure_lt_top.ne)
  have hgrad_mem : MemLp (∇ g) p (μ.restrict (⊤ : Opens E)) :=
    hdom.mono' hgrad_aesm (Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ tsupport g
      · rw [Set.indicator_of_mem hx, gradient, LinearIsometryEquiv.norm_map]
        exact norm_fderiv_le_of_lipschitz ℝ hg_lip
      · rw [Set.indicator_of_notMem hx]
        have hzero : g =ᶠ[𝓝 x] 0 :=
          Filter.mem_of_superset ((isClosed_tsupport g).isOpen_compl.mem_nhds hx) fun y hy ↦
            image_eq_zero_of_notMem_tsupport hy
        simp [gradient, hzero.fderiv_eq.trans (fderiv_const_apply 0)])
  have hweak : TauCeti.HasWeakFDerivOn μ ⊤ (hg_mem.toLp g)
      (fun x ↦ innerSL ℝ (hgrad_mem.toLp (∇ g) x)) := by
    refine (hweak0.congr_ae hg_mem.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hgrad_mem.coeFn_toLp] with x hx
    rw [hx]
    ext v
    simp [innerSL_apply_apply, inner_gradient_left]
  TauCeti.W1p.mk (hg_mem.toLp g) (hgrad_mem.toLp (∇ g)) hweak

private lemma value_w1pTopOfLipschitzCompactSupport_ae (μ : Measure E) [μ.IsAddHaarMeasure]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {K : ℝ≥0} {g : E → ℝ} (hg_lip : LipschitzWith K g)
    (hg_cpt : HasCompactSupport g) :
    ⇑(TauCeti.W1p.value (w1pTopOfLipschitzCompactSupport μ p hg_lip hg_cpt)) =ᵐ[μ] g := by
  have h : ⇑(TauCeti.W1p.value (w1pTopOfLipschitzCompactSupport μ p hg_lip hg_cpt)) =ᵐ[
      μ.restrict (⊤ : Opens E)] g := by
    dsimp only [w1pTopOfLipschitzCompactSupport]
    rw [TauCeti.W1p.value_mk]
    exact MemLp.coeFn_toLp _
  exact ae_eq_restrict_top_iff.1 h

private lemma gradient_w1pTopOfLipschitzCompactSupport_ae (μ : Measure E) [μ.IsAddHaarMeasure]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {K : ℝ≥0} {g : E → ℝ} (hg_lip : LipschitzWith K g)
    (hg_cpt : HasCompactSupport g) :
    ⇑(TauCeti.W1p.gradient (w1pTopOfLipschitzCompactSupport μ p hg_lip hg_cpt)) =ᵐ[μ] ∇ g := by
  have h : ⇑(TauCeti.W1p.gradient (w1pTopOfLipschitzCompactSupport μ p hg_lip hg_cpt)) =ᵐ[
      μ.restrict (⊤ : Opens E)] ∇ g := by
    dsimp only [w1pTopOfLipschitzCompactSupport]
    rw [TauCeti.W1p.gradient_mk]
    exact MemLp.coeFn_toLp _
  exact ae_eq_restrict_top_iff.1 h

omit [FiniteDimensional ℝ E] in
private lemma aemeasurable_ofReal_abs_value_top (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : TauCeti.W1p μ (⊤ : Opens E) p) :
    AEMeasurable (fun y ↦ ENNReal.ofReal |TauCeti.W1p.value u y|) μ := by
  have h : AEMeasurable (fun y ↦ ENNReal.ofReal |TauCeti.W1p.value u y|)
      (μ.restrict (⊤ : Opens E)) := by
    simpa only [Function.comp_def, Real.norm_eq_abs] using
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        (Lp.aestronglyMeasurable (TauCeti.W1p.value u)).norm.aemeasurable
  simpa only [Opens.coe_top, Measure.restrict_univ] using h

private lemma eLpNorm_schwarzRearrangement_ofReal_abs_value (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : TauCeti.W1p μ (⊤ : Opens E) p) (q : ℝ≥0∞) :
    eLpNorm (TauCeti.schwarzRearrangement μ
        (fun y ↦ ENNReal.ofReal |TauCeti.W1p.value u y|)) q μ =
      eLpNorm (TauCeti.W1p.value u) q μ := by
  rw [TauCeti.eLpNorm_schwarzRearrangement μ (aemeasurable_ofReal_abs_value_top μ u) q]
  have hval_aesm : AEStronglyMeasurable (TauCeti.W1p.value u) μ := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.aestronglyMeasurable (TauCeti.W1p.value u)
  exact eLpNorm_congr_eNorm_ae (aemeasurable_ofReal_abs_value_top μ u).aestronglyMeasurable
    hval_aesm (Filter.Eventually.of_forall fun y ↦ by
      simp [eNorm_eq_self, Real.eNorm_eq_ofReal_abs])

/-- For any `u ∈ W^{1,p}(E, μ)` with `1 ≤ p < ∞`, the extended Schwarz rearrangement of `|u|` is
finite `μ`-almost everywhere. -/
theorem schwarzRearrangement_ofReal_abs_value_ae_ne_top (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (u : TauCeti.W1p μ (⊤ : Opens E) p) :
    ∀ᵐ x ∂μ,
      TauCeti.schwarzRearrangement μ (fun y ↦ ENNReal.ofReal |TauCeti.W1p.value u y|) x ≠ ∞ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hpr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  set g_u := TauCeti.schwarzRearrangement μ (fun y ↦ ENNReal.ofReal |TauCeti.W1p.value u y|)
  have hlt : eLpNorm g_u p μ < ∞ := by
    rw [eLpNorm_schwarzRearrangement_ofReal_abs_value μ u p, ← eLpNorm_restrict_top]
    exact (Lp.memLp (TauCeti.W1p.value u)).eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
    (TauCeti.measurable_schwarzRearrangement μ _).aestronglyMeasurable] at hlt
  have hint_ne : (∫⁻ x, g_u x ^ p.toReal ∂μ) ≠ ∞ := fun htop ↦ by
    have h1 : (∫⁻ x, ‖g_u x‖ₑ ^ p.toReal ∂μ) = ∞ := by simpa [eNorm_eq_self] using htop
    rw [h1, ENNReal.top_rpow_of_pos (one_div_pos.2 hpr0)] at hlt
    exact hlt.ne rfl
  filter_upwards [ae_lt_top'
    ((TauCeti.measurable_schwarzRearrangement μ _).pow_const p.toReal).aemeasurable hint_ne]
    with x hx htop
  change g_u x ^ p.toReal < ∞ at hx
  rw [htop, ENNReal.top_rpow_of_pos hpr0] at hx
  exact hx.ne rfl

private lemma exists_symmetrized_ofTestFunction (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∃ w : TauCeti.W1p μ (⊤ : Opens E) p,
      (⇑(TauCeti.W1p.value w) =ᵐ[μ] fun x ↦
        (TauCeti.schwarzRearrangement μ (fun y ↦ ENNReal.ofReal |(φ : E → ℝ) y|) x).toReal) ∧
      ‖TauCeti.W1p.gradient w‖ ≤
        ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ μ ⊤ p φ)‖ := by
  have hpr1 : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_strict_mono hp_top hp1
  have hpr0 : 0 < p.toReal := zero_lt_one.trans hpr1
  obtain ⟨K, hK⟩ := exists_lipschitzWith_testFunction_top φ
  let f : E → ℝ := fun x ↦ |(φ : E → ℝ) x|
  have hf_lip : LipschitzWith K f := by
    simpa [f, Function.comp_def, Real.norm_eq_abs] using lipschitzWith_one_norm.comp hK
  have hf_cpt : HasCompactSupport f := φ.hasCompactSupport.norm
  set fS : E → ℝ := fun x ↦
    (TauCeti.schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (f y)) x).toReal
  have hfS_lip : LipschitzWith K fS := TauCeti.lipschitzWith_toReal_schwarzRearrangement μ hf_lip
  have hfS_cpt : HasCompactSupport fS := hasCompactSupport_toReal_schwarzRearrangement μ hf_cpt
  let v := TauCeti.W1p.ofTestFunctionₗ μ ⊤ p φ
  let w : TauCeti.W1p μ (⊤ : Opens E) p := w1pTopOfLipschitzCompactSupport μ p hfS_lip hfS_cpt
  refine ⟨w, value_w1pTopOfLipschitzCompactSupport_ae μ p hfS_lip hfS_cpt, ?_⟩
  have hf_w1p_eq : w1pTopOfLipschitzCompactSupport μ p hf_lip hf_cpt =
      TauCeti.W1p.abs hp_top v := by
    refine TauCeti.W1p.ext_value (Lp.ext (ae_eq_restrict_top_iff.2 ?_))
    have h_abs : ⇑(TauCeti.W1p.value (TauCeti.W1p.abs hp_top v)) =ᵐ[μ]
        fun x ↦ |TauCeti.W1p.value v x| :=
      ae_eq_restrict_top_iff.1 (TauCeti.W1p.value_abs_ae hp_top v)
    filter_upwards [value_w1pTopOfLipschitzCompactSupport_ae μ p hf_lip hf_cpt, h_abs,
      TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := μ) (p := p) φ] with x h1 h2 h3
    rw [h1, h2, h3]
  have hgrad_f_eq : ∫ x, ‖∇ f x‖ ^ p.toReal ∂μ = ‖TauCeti.W1p.gradient v‖ ^ p.toReal := by
    rw [lp_norm_rpow_eq_integral_univ hp_top]
    have h_norm_abs : (fun x ↦ ‖TauCeti.W1p.gradient (TauCeti.W1p.abs hp_top v) x‖) =ᵐ[μ]
        fun x ↦ ‖TauCeti.W1p.gradient v x‖ :=
      ae_eq_restrict_top_iff.1 (TauCeti.W1p.norm_gradient_abs_ae hp_top v)
    refine integral_congr_ae ?_
    filter_upwards [gradient_w1pTopOfLipschitzCompactSupport_ae μ p hf_lip hf_cpt,
      Filter.EventuallyEq.of_eq
        (congrArg (fun g : Lp E p (μ.restrict (⊤ : Opens E)) ↦ (g : E → E))
          (congrArg TauCeti.W1p.gradient hf_w1p_eq)),
      h_norm_abs] with x h1 h2 h3
    rw [← h1, h2, h3]
  have hgrad_w_eq : ‖TauCeti.W1p.gradient w‖ ^ p.toReal = ∫ x, ‖∇ fS x‖ ^ p.toReal ∂μ := by
    rw [lp_norm_rpow_eq_integral_univ hp_top]
    exact integral_congr_ae
      ((gradient_w1pTopOfLipschitzCompactSupport_ae μ p hfS_lip hfS_cpt).mono fun x hx ↦ by
        change ‖TauCeti.W1p.gradient (w1pTopOfLipschitzCompactSupport μ p hfS_lip hfS_cpt) x‖ ^
          p.toReal = _
        rw [hx])
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hpr0).1 (by
    rw [hgrad_w_eq, ← hgrad_f_eq]
    exact TauCeti.integral_norm_gradient_toReal_schwarzRearrangement_rpow_le μ hpr1
      (fun _ ↦ abs_nonneg _) hf_lip hf_cpt)

private lemma norm_sub_symmetrized_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (u : TauCeti.W1p μ (⊤ : Opens E) p)
    (φ : 𝓓((⊤ : Opens E), ℝ)) (w : TauCeti.W1p μ (⊤ : Opens E) p)
    (hw_val : ⇑(TauCeti.W1p.value w) =ᵐ[μ] fun x ↦
      (TauCeti.schwarzRearrangement μ (fun y ↦ ENNReal.ofReal |(φ : E → ℝ) y|) x).toReal)
    {v_star : Lp ℝ p (μ.restrict (⊤ : Opens E))}
    (hv_star : ⇑v_star =ᵐ[μ] fun x ↦
      (TauCeti.schwarzRearrangement μ
        (fun y ↦ ENNReal.ofReal |TauCeti.W1p.value u y|) x).toReal) :
    ‖TauCeti.W1p.value w - v_star‖ ≤
      ‖TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ μ ⊤ p φ) - TauCeti.W1p.value u‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_lt_top _).ne ?_
  rw [eLpNorm_restrict_top, eLpNorm_restrict_top]
  let f_u : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |TauCeti.W1p.value u y|
  let f_n : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |(φ : E → ℝ) y|
  set g_u : E → ℝ≥0∞ := TauCeti.schwarzRearrangement μ f_u
  set g_n : E → ℝ≥0∞ := TauCeti.schwarzRearrangement μ f_n
  have hg_u_fin : ∀ᵐ x ∂μ, g_u x ≠ ∞ := schwarzRearrangement_ofReal_abs_value_ae_ne_top μ hp_top u
  obtain ⟨M, hM⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hg_n_fin : ∀ x, g_n x ≠ ∞ := fun x ↦
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M))
      ((TauCeti.schwarzRearrangement_le_essSup μ _ x).trans
        (essSup_le_of_ae_le _ (Filter.Eventually.of_forall fun y ↦
          ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hM y))))
  have hed_m : AEStronglyMeasurable (fun x ↦ edist (g_n x) (g_u x)) μ := by
    simp_rw [ENNReal.edist_eq_max]
    have hm1 : Measurable g_n := TauCeti.measurable_schwarzRearrangement μ f_n
    have hm2 : Measurable g_u := TauCeti.measurable_schwarzRearrangement μ f_u
    exact ((hm1.sub hm2).max (hm2.sub hm1)).aestronglyMeasurable
  have h1 : eLpNorm (⇑(TauCeti.W1p.value w - v_star)) p μ =
      eLpNorm (fun x ↦ edist (g_n x) (g_u x)) p μ := by
    have h_lhs_aesm : AEStronglyMeasurable (⇑(TauCeti.W1p.value w - v_star)) μ := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.aestronglyMeasurable (TauCeti.W1p.value w - v_star)
    refine eLpNorm_congr_eNorm_ae h_lhs_aesm hed_m ?_
    filter_upwards [ae_eq_restrict_top_iff.1 (Lp.coeFn_sub (TauCeti.W1p.value w) v_star),
      hw_val, hv_star, hg_u_fin] with x hsub hw hv hfin
    rw [hsub, Pi.sub_apply, hw, hv, eNorm_eq_self, ← eDist_eq_eNorm_sub]
    have ha := hg_n_fin x
    change edist (g_n x).toReal (g_u x).toReal = edist (g_n x) (g_u x)
    lift g_n x to ℝ≥0 using ha with a
    lift g_u x to ℝ≥0 using hfin with b
    simp [ENNReal.edist_coe, edist_dist, NNReal.dist_eq, Real.dist_eq]
  have hm_n : AEMeasurable f_n μ :=
    (ENNReal.continuous_ofReal.comp φ.continuous.abs).measurable.aemeasurable
  have hm_u : AEMeasurable f_u μ := aemeasurable_ofReal_abs_value_top μ u
  have h2 : eLpNorm (fun x ↦ edist (g_n x) (g_u x)) p μ ≤
      eLpNorm (fun x ↦ edist (f_n x) (f_u x)) p μ :=
    TauCeti.eLpNorm_edist_schwarzRearrangement_le μ hm_n hm_u Fact.out
  have h3 : eLpNorm (fun x ↦ edist (f_n x) (f_u x)) p μ ≤
      eLpNorm (⇑(TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ μ ⊤ p φ) -
        TauCeti.W1p.value u)) p μ := by
    have hed_m' : AEStronglyMeasurable (fun x ↦ edist (f_n x) (f_u x)) μ := by
      simp_rw [ENNReal.edist_eq_max]
      exact ((hm_n.sub hm_u).max (hm_u.sub hm_n)).aestronglyMeasurable
    refine eLpNorm_mono_eNorm_ae hed_m' ?_
    filter_upwards [ae_eq_restrict_top_iff.1
        (Lp.coeFn_sub (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ μ ⊤ p φ))
          (TauCeti.W1p.value u)),
      TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := μ) (p := p) φ] with x hsub hvn
    rw [hsub, Pi.sub_apply, hvn, eNorm_eq_self, Real.eNorm_eq_ofReal_abs, ENNReal.edist_eq_max]
    refine max_le ?_ ?_
    · rw [← ENNReal.ofReal_sub _ (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (abs_abs_sub_abs_le_abs_sub _ _))
    · rw [← ENNReal.ofReal_sub _ (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal
        ((le_abs_self _).trans (by rw [abs_sub_comm]; exact abs_abs_sub_abs_le_abs_sub _ _))
  exact h1.le.trans (h2.trans h3)

/-- Core existence theorem for whole-space `W^{1,p}(E, μ)` Schwarz symmetrization and the
Pólya–Szegő inequality via density of `C_c^∞(E)`, compact-support Lipschitz Pólya–Szegő, `L^p`
contraction, weak sequential compactness, and weak lower semicontinuity of the gradient norm. -/
private theorem exists_w1pSchwarzSymmetrization (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : TauCeti.W1p μ (⊤ : Opens E) p) :
    ∃ w : TauCeti.W1p μ (⊤ : Opens E) p,
      (⇑(TauCeti.W1p.value w) =ᵐ[μ] fun x ↦
        (TauCeti.schwarzRearrangement μ
          (fun y ↦ ENNReal.ofReal |TauCeti.W1p.value u y|) x).toReal) ∧
      ‖TauCeti.W1p.gradient w‖ ≤ ‖TauCeti.W1p.gradient u‖ := by
  obtain ⟨v_seq, hv_range, hv_lim⟩ := mem_closure_iff_seq_limit.1
    ((TauCeti.W1p.denseRange_ofTestFunctionₗ_top (mu := μ) (p := p) hp_top).closure_eq ▸
      mem_univ u)
  choose φ hφ using hv_range
  have hstep : ∀ n : ℕ, ∃ w : TauCeti.W1p μ (⊤ : Opens E) p,
      (⇑(TauCeti.W1p.value w) =ᵐ[μ] fun x ↦
        (TauCeti.schwarzRearrangement μ (fun y ↦ ENNReal.ofReal |(φ n : E → ℝ) y|) x).toReal) ∧
      ‖TauCeti.W1p.gradient w‖ ≤ ‖TauCeti.W1p.gradient (v_seq n)‖ := fun n ↦ by
    rw [← hφ n]
    exact exists_symmetrized_ofTestFunction μ hp1 hp_top (φ n)
  choose w_seq hw_val hw_grad using hstep
  let f_u : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |TauCeti.W1p.value u y|
  set g_u : E → ℝ≥0∞ := TauCeti.schwarzRearrangement μ f_u
  set targetFun : E → ℝ := fun x ↦ (g_u x).toReal
  have hg_u_fin : ∀ᵐ x ∂μ, g_u x ≠ ∞ :=
    schwarzRearrangement_ofReal_abs_value_ae_ne_top μ hp_top u
  have htarget_mem : MemLp targetFun p (μ.restrict (⊤ : Opens E)) := by
    rw [memLp_iff, eLpNorm_restrict_top]
    have hcongr : eLpNorm targetFun p μ = eLpNorm g_u p μ :=
      eLpNorm_congr_eNorm_ae
        (TauCeti.measurable_schwarzRearrangement μ _).ennreal_toReal.aestronglyMeasurable
        (TauCeti.measurable_schwarzRearrangement μ _).aestronglyMeasurable
        (hg_u_fin.mono fun x hx ↦ by
          simp [targetFun, Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal hx, eNorm_eq_self])
    rw [hcongr, eLpNorm_schwarzRearrangement_ofReal_abs_value μ u p, ← eLpNorm_restrict_top]
    exact (Lp.memLp (TauCeti.W1p.value u)).eLpNorm_lt_top
  set v_star : Lp ℝ p (μ.restrict (⊤ : Opens E)) := htarget_mem.toLp targetFun
  have hval_tendsto : Tendsto (fun n ↦ TauCeti.W1p.value (w_seq n)) atTop (𝓝 v_star) := by
    have hdist_le : ∀ n : ℕ, ‖TauCeti.W1p.value (w_seq n) - v_star‖ ≤
        ‖TauCeti.W1p.value (v_seq n) - TauCeti.W1p.value u‖ := fun n ↦ by
      rw [← hφ n]
      exact norm_sub_symmetrized_le μ hp_top u (φ n) (w_seq n) (hw_val n)
        (ae_eq_restrict_top_iff.1 htarget_mem.coeFn_toLp)
    have hval_orig :
        Tendsto (fun n ↦ ‖TauCeti.W1p.value (v_seq n) - TauCeti.W1p.value u‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 (by
        simpa only [Function.comp_def, TauCeti.W1p.valueL_apply] using
          (TauCeti.W1p.valueL.continuous.tendsto _).comp hv_lim)
    exact tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ ↦ norm_nonneg _) hdist_le hval_orig)
  -- Step 4: Norm-boundedness in `W^{1,p}(E, μ)` and weak sequential compactness.
  have hw_bdd : IsBounded (range w_seq) := by
    have hgrad_lim : Tendsto (fun n ↦ ‖TauCeti.W1p.gradient (v_seq n)‖) atTop
        (𝓝 ‖TauCeti.W1p.gradient u‖) := by
      simpa only [Function.comp_def, TauCeti.W1p.gradientL_apply] using
        (TauCeti.W1p.gradientL.continuous.norm.tendsto _).comp hv_lim
    obtain ⟨C₁, hC₁⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto _ hval_tendsto)
    obtain ⟨C₂, hC₂⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto _ hgrad_lim)
    refine isBounded_iff_forall_norm_le.2 ⟨C₁ + C₂, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (TauCeti.W1p.norm_le_norm_value_add_norm_gradient (w_seq n)).trans
      (add_le_add (hC₁ _ (mem_range_self n))
        ((hw_grad n).trans (by simpa using hC₂ _ (mem_range_self n))))
  obtain ⟨w, ψ, hψ, hw_weak⟩ := TauCeti.W1p.exists_subseq_tendsto_toWeakSpace hp1 hp_top hw_bdd
  -- Step 5: Identify `W1p.value w = v_star` and deduce the gradient bound via weak l.s.c.
  have hw_val_eq : TauCeti.W1p.value w = v_star := by
    apply sub_eq_zero.1
    by_contra hne
    obtain ⟨L, _, hL⟩ := exists_dual_vector'' ℝ (TauCeti.W1p.value w - v_star)
    have hw_eval : Tendsto (fun n ↦ L (TauCeti.W1p.value (w_seq (ψ n)))) atTop
        (𝓝 (L (TauCeti.W1p.value w))) := by
      simpa only [ContinuousLinearMap.comp_apply, TauCeti.W1p.valueL_apply] using
        TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hw_weak (L.comp TauCeti.W1p.valueL)
    have hv_eval : Tendsto (fun n ↦ L (TauCeti.W1p.value (w_seq (ψ n)))) atTop
        (𝓝 (L v_star)) := by
      simpa only [Function.comp_def] using
        (L.continuous.tendsto _).comp (hval_tendsto.comp hψ.tendsto_atTop)
    have heq : L (TauCeti.W1p.value w) = L v_star := tendsto_nhds_unique hw_eval hv_eval
    have h0 : ‖TauCeti.W1p.value w - v_star‖ = 0 := by
      have h := hL.symm
      simp only [map_sub, heq, sub_self, RCLike.ofReal_real_eq_id, id_eq] at h
      exact h
    exact hne (norm_eq_zero.1 h0)
  have hw_grad_weak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp E p (μ.restrict (⊤ : Opens E)))
      (TauCeti.W1p.gradient (w_seq (ψ n)))) atTop
      (𝓝 (toWeakSpace ℝ (Lp E p (μ.restrict (⊤ : Opens E))) (TauCeti.W1p.gradient w))) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun L ↦ by
      simpa only [ContinuousLinearMap.comp_apply, TauCeti.W1p.gradientL_apply] using
        TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hw_weak (L.comp TauCeti.W1p.gradientL)
  have hgrad_lim : Tendsto (fun n ↦ ‖TauCeti.W1p.gradient (v_seq (ψ n))‖) atTop
      (𝓝 ‖TauCeti.W1p.gradient u‖) := by
    simpa only [Function.comp_def, TauCeti.W1p.gradientL_apply] using
      ((TauCeti.W1p.gradientL.continuous.norm.tendsto _).comp hv_lim).comp hψ.tendsto_atTop
  refine ⟨w, ?_, ?_⟩
  · rw [hw_val_eq]
    exact ae_eq_restrict_top_iff.1 htarget_mem.coeFn_toLp
  · calc ‖TauCeti.W1p.gradient w‖
        ≤ liminf (fun n ↦ ‖TauCeti.W1p.gradient (w_seq (ψ n))‖) atTop :=
          NormedSpace.norm_le_liminf_of_tendsto_weak hw_grad_weak
      _ ≤ liminf (fun n ↦ ‖TauCeti.W1p.gradient (v_seq (ψ n))‖) atTop :=
          liminf_le_liminf (Filter.Eventually.of_forall fun n ↦ hw_grad (ψ n))
            (Filter.isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩)
            hgrad_lim.isCoboundedUnder_ge
      _ = ‖TauCeti.W1p.gradient u‖ := hgrad_lim.liminf_eq

/-- **Whole-space Schwarz symmetrization in `W^{1,p}(E, μ)`**: for `1 < p < ∞` and an additive Haar
measure `μ` on a finite-dimensional real inner product space `E`, maps `u ∈ W^{1,p}(E, μ)` to the
unique element `u* ∈ W^{1,p}(E, μ)` whose value agrees almost everywhere with the symmetric
decreasing rearrangement of `|u|`. -/
def w1pSchwarzSymmetrization (μ : Measure E) [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : TauCeti.W1p μ (⊤ : Opens E) p) :
    TauCeti.W1p μ (⊤ : Opens E) p :=
  Classical.choose (exists_w1pSchwarzSymmetrization μ hp1 hp_top u)

/-- The value of `w1pSchwarzSymmetrization μ hp1 hp_top u` agrees `μ`-almost everywhere with the
real-valued symmetric decreasing rearrangement of `|u|`. -/
theorem w1pSchwarzSymmetrization_value_ae (μ : Measure E) [μ.IsAddHaarMeasure] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : TauCeti.W1p μ (⊤ : Opens E) p) :
    ⇑(TauCeti.W1p.value (w1pSchwarzSymmetrization μ hp1 hp_top u)) =ᵐ[μ]
      fun x ↦ (TauCeti.schwarzRearrangement μ
        (fun y ↦ ENNReal.ofReal |TauCeti.W1p.value u y|) x).toReal :=
  (Classical.choose_spec (exists_w1pSchwarzSymmetrization μ hp1 hp_top u)).1

/-- The value of `w1pSchwarzSymmetrization μ hp1 hp_top u` agrees `μ.restrict (⊤ : Opens E)`-almost
everywhere with the real-valued symmetric decreasing rearrangement of `|u|`. -/
theorem w1pSchwarzSymmetrization_value_ae_restrict (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : TauCeti.W1p μ (⊤ : Opens E) p) :
    ⇑(TauCeti.W1p.value (w1pSchwarzSymmetrization μ hp1 hp_top u)) =ᵐ[μ.restrict (⊤ : Opens E)]
      fun x ↦ (TauCeti.schwarzRearrangement μ
        (fun y ↦ ENNReal.ofReal |TauCeti.W1p.value u y|) x).toReal :=
  ae_eq_restrict_top_iff.2 (w1pSchwarzSymmetrization_value_ae μ hp1 hp_top u)

/-- Uniqueness characterization of `w1pSchwarzSymmetrization` from `μ`-almost everywhere agreement
of values. -/
theorem w1pSchwarzSymmetrization_eq_of_value_ae (μ : Measure E) [μ.IsAddHaarMeasure] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : TauCeti.W1p μ (⊤ : Opens E) p)
    {w : TauCeti.W1p μ (⊤ : Opens E) p}
    (hw : ⇑(TauCeti.W1p.value w) =ᵐ[μ] fun x ↦
      (TauCeti.schwarzRearrangement μ
        (fun y ↦ ENNReal.ofReal |TauCeti.W1p.value u y|) x).toReal) :
    w1pSchwarzSymmetrization μ hp1 hp_top u = w :=
  TauCeti.W1p.ext_value (Lp.ext (ae_eq_restrict_top_iff.2
    ((w1pSchwarzSymmetrization_value_ae μ hp1 hp_top u).trans hw.symm)))

/-- Uniqueness characterization of `w1pSchwarzSymmetrization` from
`μ.restrict (⊤ : Opens E)`-almost everywhere agreement of values. -/
theorem w1pSchwarzSymmetrization_eq_of_value_ae_restrict (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : TauCeti.W1p μ (⊤ : Opens E) p) {w : TauCeti.W1p μ (⊤ : Opens E) p}
    (hw : ⇑(TauCeti.W1p.value w) =ᵐ[μ.restrict (⊤ : Opens E)] fun x ↦
      (TauCeti.schwarzRearrangement μ
        (fun y ↦ ENNReal.ofReal |TauCeti.W1p.value u y|) x).toReal) :
    w1pSchwarzSymmetrization μ hp1 hp_top u = w :=
  w1pSchwarzSymmetrization_eq_of_value_ae μ hp1 hp_top u (ae_eq_restrict_top_iff.1 hw)

end Construction

/-! ### 2. Basic Algebraic, Order, and Rigid-Motion Invariance Properties -/

section BasicProperties

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- `w1pSchwarzSymmetrization μ hp1 hp_top u` is nonnegative `μ`-almost everywhere. -/
theorem w1pSchwarzSymmetrization_nonneg_ae (μ : Measure E) [μ.IsAddHaarMeasure] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : TauCeti.W1p μ (⊤ : Opens E) p) :
    0 ≤ᵐ[μ] fun x ↦ TauCeti.W1p.value (w1pSchwarzSymmetrization μ hp1 hp_top u) x :=
  (w1pSchwarzSymmetrization_value_ae μ hp1 hp_top u).mono fun x hx ↦ by
    change (0 : ℝ) ≤ TauCeti.W1p.value (w1pSchwarzSymmetrization μ hp1 hp_top u) x
    rw [hx]
    exact ENNReal.toReal_nonneg

/-- The whole-space Sobolev Schwarz symmetrization of `0` is `0`. -/
@[simp]
theorem w1pSchwarzSymmetrization_zero (μ : Measure E) [μ.IsAddHaarMeasure] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    w1pSchwarzSymmetrization μ hp1 hp_top (0 : TauCeti.W1p μ (⊤ : Opens E) p) = 0 := by
  refine w1pSchwarzSymmetrization_eq_of_value_ae μ hp1 hp_top 0 ?_
  exact Eventually.of_forall fun _ ↦ by simp [TauCeti.schwarzRearrangement_def]

/-- If `|u| =ᵐ[μ] |v|`, then `u` and `v` have the same whole-space Sobolev Schwarz
symmetrization. -/
theorem w1pSchwarzSymmetrization_congr_abs_ae (μ : Measure E) [μ.IsAddHaarMeasure] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) {u v : TauCeti.W1p μ (⊤ : Opens E) p}
    (h : (fun x ↦ |TauCeti.W1p.value u x|) =ᵐ[μ] fun x ↦ |TauCeti.W1p.value v x|) :
    w1pSchwarzSymmetrization μ hp1 hp_top u = w1pSchwarzSymmetrization μ hp1 hp_top v := by
  refine w1pSchwarzSymmetrization_eq_of_value_ae μ hp1 hp_top u ?_
  rw [TauCeti.schwarzRearrangement_congr_ae μ (h.mono fun y hy ↦ congrArg ENNReal.ofReal hy)]
  exact w1pSchwarzSymmetrization_value_ae μ hp1 hp_top v

/-- Whole-space Sobolev Schwarz symmetrization is invariant under negation. -/
@[simp]
theorem w1pSchwarzSymmetrization_neg (μ : Measure E) [μ.IsAddHaarMeasure] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : TauCeti.W1p μ (⊤ : Opens E) p) :
    w1pSchwarzSymmetrization μ hp1 hp_top (-u) = w1pSchwarzSymmetrization μ hp1 hp_top u := by
  refine w1pSchwarzSymmetrization_congr_abs_ae μ hp1 hp_top ?_
  have hneg : ⇑(TauCeti.W1p.value (-u)) =ᵐ[μ] -⇑(TauCeti.W1p.value u) :=
    ae_eq_restrict_top_iff.1 (TauCeti.W1p.value_neg_ae u)
  exact hneg.mono fun _ hx ↦ by simp [hx]

/-- Whole-space Sobolev Schwarz symmetrization of `|u|` coincides with that of `u`. -/
@[simp]
theorem w1pSchwarzSymmetrization_abs_eq (μ : Measure E) [μ.IsAddHaarMeasure] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : TauCeti.W1p μ (⊤ : Opens E) p) :
    w1pSchwarzSymmetrization μ hp1 hp_top (TauCeti.W1p.abs hp_top u) =
      w1pSchwarzSymmetrization μ hp1 hp_top u := by
  refine w1pSchwarzSymmetrization_congr_abs_ae μ hp1 hp_top ?_
  have habs : ⇑(TauCeti.W1p.value (TauCeti.W1p.abs hp_top u)) =ᵐ[μ]
      fun x ↦ |TauCeti.W1p.value u x| :=
    ae_eq_restrict_top_iff.1 (TauCeti.W1p.value_abs_ae hp_top u)
  exact habs.mono fun _ hx ↦ by simp [hx]

/-- Whole-space Sobolev Schwarz symmetrization is idempotent. -/
@[simp]
theorem w1pSchwarzSymmetrization_idem (μ : Measure E) [μ.IsAddHaarMeasure] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : TauCeti.W1p μ (⊤ : Opens E) p) :
    w1pSchwarzSymmetrization μ hp1 hp_top (w1pSchwarzSymmetrization μ hp1 hp_top u) =
      w1pSchwarzSymmetrization μ hp1 hp_top u := by
  refine w1pSchwarzSymmetrization_eq_of_value_ae μ hp1 hp_top _ ?_
  have hae : (fun y ↦ ENNReal.ofReal
      |TauCeti.W1p.value (w1pSchwarzSymmetrization μ hp1 hp_top u) y|) =ᵐ[μ]
      TauCeti.schwarzRearrangement μ (fun y ↦ ENNReal.ofReal |TauCeti.W1p.value u y|) := by
    filter_upwards [w1pSchwarzSymmetrization_value_ae μ hp1 hp_top u,
      schwarzRearrangement_ofReal_abs_value_ae_ne_top μ hp_top u] with y hy hfin
    rw [hy, abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
  rw [TauCeti.schwarzRearrangement_congr_ae μ hae,
    TauCeti.schwarzRearrangement_schwarzRearrangement]
  exact w1pSchwarzSymmetrization_value_ae μ hp1 hp_top u

/-- Whole-space Sobolev Schwarz symmetrization on `(E, volume)` is invariant under precomposition
with any affine isometry equivalence (in particular, translations and orthogonal rotations). -/
theorem w1pSchwarzSymmetrization_compAffineIsometryEquivL {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (Φ : E ≃ᵃⁱ[ℝ] E)
    (u : TauCeti.W1p (volume : Measure E) (⊤ : Opens E) p) :
    w1pSchwarzSymmetrization volume hp1 hp_top
        (TauCeti.W1p.compAffineIsometryEquivL Φ (U := ⊤) (V := ⊤) (by simp) u) =
      w1pSchwarzSymmetrization volume hp1 hp_top u := by
  refine w1pSchwarzSymmetrization_eq_of_value_ae volume hp1 hp_top _ ?_
  let f : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |TauCeti.W1p.value u y|
  have hcomp_ae : (fun y ↦ ENNReal.ofReal |TauCeti.W1p.value
      (TauCeti.W1p.compAffineIsometryEquivL Φ (U := ⊤) (V := ⊤) (by simp) u) y|) =ᵐ[volume]
      (f ∘ Φ) := by
    have hv : ⇑(TauCeti.W1p.value
        (TauCeti.W1p.compAffineIsometryEquivL Φ (U := ⊤) (V := ⊤) (by simp) u)) =ᵐ[volume]
        fun y ↦ TauCeti.W1p.value u (Φ y) :=
      ae_eq_restrict_top_iff.1
        (TauCeti.W1p.value_compAffineIsometryEquivL_ae Φ (U := ⊤) (V := ⊤) (by simp) u)
    exact hv.mono fun y hy ↦ by simp [f, hy]
  have hf_meas : AEMeasurable f volume := aemeasurable_ofReal_abs_value_top volume u
  have heq_rearr : TauCeti.schwarzRearrangement volume (f ∘ Φ) =
      TauCeti.schwarzRearrangement volume f := by
    ext x
    refine eq_of_forall_lt_iff fun t ↦ ?_
    rw [TauCeti.lt_schwarzRearrangement_iff, TauCeti.lt_schwarzRearrangement_iff,
      (Φ.measurePreserving.equimeasurable_comp hf_meas).measure_setOf_lt_eq t]
  rw [TauCeti.schwarzRearrangement_congr_ae volume hcomp_ae, heq_rearr]
  exact w1pSchwarzSymmetrization_value_ae volume hp1 hp_top u

end BasicProperties

/-! ### 3. Whole-Space Pólya–Szegő Gradient Inequality -/

section PolyaSzegoInequality

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- **Whole-space Pólya–Szegő inequality in `W^{1,p}(E, μ)` (gradient `L^p` norm form).** -/
theorem norm_gradient_w1pSchwarzSymmetrization_le (μ : Measure E) [μ.IsAddHaarMeasure] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : TauCeti.W1p μ (⊤ : Opens E) p) :
    ‖TauCeti.W1p.gradient (w1pSchwarzSymmetrization μ hp1 hp_top u)‖ ≤
      ‖TauCeti.W1p.gradient u‖ :=
  (Classical.choose_spec (exists_w1pSchwarzSymmetrization μ hp1 hp_top u)).2

/-- **Whole-space Pólya–Szegő inequality in `W^{1,p}(E, μ)` (`eLpNorm` form).** -/
theorem eLpNorm_gradient_w1pSchwarzSymmetrization_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : TauCeti.W1p μ (⊤ : Opens E) p) :
    eLpNorm (TauCeti.W1p.gradient (w1pSchwarzSymmetrization μ hp1 hp_top u)) p μ ≤
      eLpNorm (TauCeti.W1p.gradient u) p μ := by
  have h := norm_gradient_w1pSchwarzSymmetrization_le μ hp1 hp_top u
  rw [Lp.norm_def, Lp.norm_def] at h
  have hle := (ENNReal.toReal_le_toReal (Lp.eLpNorm_lt_top _).ne (Lp.eLpNorm_lt_top _).ne).1 h
  rwa [eLpNorm_restrict_top, eLpNorm_restrict_top] at hle

/-- **Whole-space Pólya–Szegő inequality in `W^{1,p}(E, μ)` (Bochner integral form).** -/
theorem integral_norm_gradient_w1pSchwarzSymmetrization_rpow_le (μ : Measure E)
    [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : TauCeti.W1p μ (⊤ : Opens E) p) :
    ∫ x, ‖TauCeti.W1p.gradient (w1pSchwarzSymmetrization μ hp1 hp_top u) x‖ ^ p.toReal ∂μ ≤
      ∫ x, ‖TauCeti.W1p.gradient u x‖ ^ p.toReal ∂μ := by
  have hpr0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  rw [← lp_norm_rpow_eq_integral_univ hp_top, ← lp_norm_rpow_eq_integral_univ hp_top]
  exact Real.rpow_le_rpow (norm_nonneg _)
    (norm_gradient_w1pSchwarzSymmetrization_le μ hp1 hp_top u) hpr0.le

/-- **Whole-space Pólya–Szegő Dirichlet energy inequality in `W^{1,2}(E, μ)` (`p = 2` form).** -/
theorem integral_norm_gradient_w1pSchwarzSymmetrization_sq_le (μ : Measure E) [μ.IsAddHaarMeasure]
    (u : TauCeti.W1p μ (⊤ : Opens E) 2) :
    ∫ x, ‖TauCeti.W1p.gradient
        (w1pSchwarzSymmetrization μ ENNReal.one_lt_two ENNReal.ofNat_ne_top u) x‖ ^ 2 ∂μ ≤
      ∫ x, ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂μ := by
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
    integral_norm_gradient_w1pSchwarzSymmetrization_rpow_le μ ENNReal.one_lt_two
      ENNReal.ofNat_ne_top u

end PolyaSzegoInequality

/-! ### 4. Equimeasurability and `L^q` Norm / Integral Preservation -/

section Equimeasurability

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private lemma enorm_w1pSchwarzSymmetrization_ae (μ : Measure E) [μ.IsAddHaarMeasure] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : TauCeti.W1p μ (⊤ : Opens E) p) :
    (fun x ↦ ‖TauCeti.W1p.value (w1pSchwarzSymmetrization μ hp1 hp_top u) x‖ₑ) =ᵐ[μ]
      TauCeti.schwarzRearrangement μ (fun y ↦ ENNReal.ofReal |TauCeti.W1p.value u y|) := by
  filter_upwards [w1pSchwarzSymmetrization_value_ae μ hp1 hp_top u,
    schwarzRearrangement_ofReal_abs_value_ae_ne_top μ hp_top u] with x hx hfx
  rw [hx, Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfx]

/-- **Equimeasurability of `w1pSchwarzSymmetrization`**: `‖u*‖ₑ` is equimeasurable with `‖u‖ₑ`
with respect to `μ` on the whole space `E`. -/
theorem equimeasurable_w1pSchwarzSymmetrization (μ : Measure E) [μ.IsAddHaarMeasure] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : TauCeti.W1p μ (⊤ : Opens E) p) :
    Equimeasurable
      (fun x ↦ ‖TauCeti.W1p.value (w1pSchwarzSymmetrization μ hp1 hp_top u) x‖ₑ) μ
      (fun y ↦ ‖TauCeti.W1p.value u y‖ₑ) μ := by
  refine (Equimeasurable.of_ae_eq (enorm_w1pSchwarzSymmetrization_ae μ hp1 hp_top u)).trans ?_
  have hrearr : Equimeasurable
      (TauCeti.schwarzRearrangement μ (fun y ↦ ENNReal.ofReal |TauCeti.W1p.value u y|)) μ
      (fun y ↦ ENNReal.ofReal |TauCeti.W1p.value u y|) μ :=
    equimeasurable_iff.2 fun t ↦ TauCeti.addHaar_setOf_lt_schwarzRearrangement μ _ t
  exact hrearr.trans (Equimeasurable.of_ae_eq
    (Filter.Eventually.of_forall fun y ↦ by simp [Real.eNorm_eq_ofReal_abs]))

/-- **`L^q` seminorm preservation for every `q ∈ [0, ∞]`** under `w1pSchwarzSymmetrization`. -/
@[simp]
theorem eLpNorm_value_w1pSchwarzSymmetrization (μ : Measure E) [μ.IsAddHaarMeasure] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : TauCeti.W1p μ (⊤ : Opens E) p)
    (q : ℝ≥0∞) :
    eLpNorm (TauCeti.W1p.value (w1pSchwarzSymmetrization μ hp1 hp_top u)) q μ =
      eLpNorm (TauCeti.W1p.value u) q μ := by
  have hu_aesm : AEStronglyMeasurable (TauCeti.W1p.value u) μ := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.aestronglyMeasurable (TauCeti.W1p.value u)
  have hus_aesm : AEStronglyMeasurable
      (TauCeti.W1p.value (w1pSchwarzSymmetrization μ hp1 hp_top u)) μ := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.aestronglyMeasurable (TauCeti.W1p.value (w1pSchwarzSymmetrization μ hp1 hp_top u))
  rw [← eLpNorm_eNorm _ hus_aesm, ← eLpNorm_eNorm _ hu_aesm]
  exact (equimeasurable_w1pSchwarzSymmetrization μ hp1 hp_top u).eLpNorm_eq
    hus_aesm.eNorm hu_aesm.eNorm q

/-- **`MemLp` equivalence for every `q ∈ [0, ∞]`** under `w1pSchwarzSymmetrization`. -/
@[simp]
theorem memLp_value_w1pSchwarzSymmetrization_iff (μ : Measure E) [μ.IsAddHaarMeasure] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : TauCeti.W1p μ (⊤ : Opens E) p)
    {q : ℝ≥0∞} :
    MemLp (TauCeti.W1p.value (w1pSchwarzSymmetrization μ hp1 hp_top u)) q μ ↔
      MemLp (TauCeti.W1p.value u) q μ := by
  simp only [memLp_iff, eLpNorm_value_w1pSchwarzSymmetrization]

/-- **`L^p` value norm preservation** under `w1pSchwarzSymmetrization`. -/
@[simp]
theorem norm_value_w1pSchwarzSymmetrization (μ : Measure E) [μ.IsAddHaarMeasure] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : TauCeti.W1p μ (⊤ : Opens E) p) :
    ‖TauCeti.W1p.value (w1pSchwarzSymmetrization μ hp1 hp_top u)‖ = ‖TauCeti.W1p.value u‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_restrict_top, eLpNorm_restrict_top,
    eLpNorm_value_w1pSchwarzSymmetrization]

/-- For every `0 < q`, the `q`-th power lower integral of `‖u*‖ₑ` over `(E, μ)` equals that of
`‖u‖ₑ`. -/
theorem lintegral_enorm_rpow_w1pSchwarzSymmetrization (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : TauCeti.W1p μ (⊤ : Opens E) p) {q : ℝ} (hq : 0 < q) :
    ∫⁻ x, ‖TauCeti.W1p.value (w1pSchwarzSymmetrization μ hp1 hp_top u) x‖ₑ ^ q ∂μ =
      ∫⁻ x, ‖TauCeti.W1p.value u x‖ₑ ^ q ∂μ := by
  have hu_aem : AEMeasurable (fun y ↦ ‖TauCeti.W1p.value u y‖ₑ) μ := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.aestronglyMeasurable (TauCeti.W1p.value u)).eNorm
  have hus_aem : AEMeasurable
      (fun x ↦ ‖TauCeti.W1p.value (w1pSchwarzSymmetrization μ hp1 hp_top u) x‖ₑ) μ := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.aestronglyMeasurable (TauCeti.W1p.value (w1pSchwarzSymmetrization μ hp1 hp_top u))).eNorm
  exact (equimeasurable_w1pSchwarzSymmetrization μ hp1 hp_top u).lintegral_rpow_eq hus_aem hu_aem hq

/-- For every `0 < q`, `|u*|^q` is `μ`-integrable if and only if `|u|^q` is `μ`-integrable. -/
theorem integrable_abs_rpow_w1pSchwarzSymmetrization_iff (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : TauCeti.W1p μ (⊤ : Opens E) p) {q : ℝ} (hq : 0 < q) :
    Integrable (fun x ↦ |TauCeti.W1p.value (w1pSchwarzSymmetrization μ hp1 hp_top u) x| ^ q) μ ↔
      Integrable (fun x ↦ |TauCeti.W1p.value u x| ^ q) μ := by
  have hcont : Continuous fun t : ℝ ↦ |t| ^ q := continuous_abs.rpow_const fun _ ↦ Or.inr hq.le
  have hu_aesm : AEStronglyMeasurable (fun x ↦ |TauCeti.W1p.value u x| ^ q) μ := by
    refine hcont.comp_aestronglyMeasurable ?_
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.aestronglyMeasurable (TauCeti.W1p.value u)
  have hus_aesm : AEStronglyMeasurable
      (fun x ↦ |TauCeti.W1p.value (w1pSchwarzSymmetrization μ hp1 hp_top u) x| ^ q) μ := by
    refine hcont.comp_aestronglyMeasurable ?_
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.aestronglyMeasurable (TauCeti.W1p.value (w1pSchwarzSymmetrization μ hp1 hp_top u))
  have hen : ∀ (g : E → ℝ) (x : E), ‖|g x| ^ q‖ₑ = ‖g x‖ₑ ^ q := fun g x ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q),
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le, ← Real.eNorm_eq_ofReal_abs]
  simp only [Integrable, hus_aesm, hu_aesm, true_and, HasFiniteIntegral, hen,
    lintegral_enorm_rpow_w1pSchwarzSymmetrization μ hp1 hp_top u hq]

/-- For every `0 < q`, the Bochner `q`-th power integral of `|u*|` over `(E, μ)` equals that of
`|u|`. -/
theorem integral_abs_rpow_w1pSchwarzSymmetrization (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : TauCeti.W1p μ (⊤ : Opens E) p) {q : ℝ} (hq : 0 < q) :
    ∫ x, |TauCeti.W1p.value (w1pSchwarzSymmetrization μ hp1 hp_top u) x| ^ q ∂μ =
      ∫ x, |TauCeti.W1p.value u x| ^ q ∂μ := by
  by_cases hint : Integrable (fun x ↦ |TauCeti.W1p.value u x| ^ q) μ
  · have hints : Integrable
        (fun x ↦ |TauCeti.W1p.value (w1pSchwarzSymmetrization μ hp1 hp_top u) x| ^ q) μ :=
      (integrable_abs_rpow_w1pSchwarzSymmetrization_iff μ hp1 hp_top u hq).2 hint
    rw [integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
        hints.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
        hint.aestronglyMeasurable]
    have hpt : ∀ (g : E → ℝ) (x : E), ENNReal.ofReal (|g x| ^ q) = ‖g x‖ₑ ^ q := fun g x ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le, Real.eNorm_eq_ofReal_abs]
    simp_rw [hpt]
    rw [lintegral_enorm_rpow_w1pSchwarzSymmetrization μ hp1 hp_top u hq]
  · have hnot : ¬ Integrable
        (fun x ↦ |TauCeti.W1p.value (w1pSchwarzSymmetrization μ hp1 hp_top u) x| ^ q) μ :=
      fun hs ↦ hint ((integrable_abs_rpow_w1pSchwarzSymmetrization_iff μ hp1 hp_top u hq).1 hs)
    rw [integral_undef hnot, integral_undef hint]

end Equimeasurability

/-! ### 5. Radial Symmetry, Decreasing Profile, `H^1_{\mathrm{rad}}(E)`, and Non-Vacuity Witness -/

section RadialSymmetry

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Almost everywhere on `(E, μ)`, `w1pSchwarzSymmetrization μ hp1 hp_top u` is given radially by
`x ↦ TauCeti.schwarzRearrangementProfile μ (fun y ↦ ENNReal.ofReal |W1p.value u y|) ‖x‖`. -/
theorem value_w1pSchwarzSymmetrization_eq_profile_ae (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : TauCeti.W1p μ (⊤ : Opens E) p) :
    ∀ᵐ x ∂μ, TauCeti.W1p.value (w1pSchwarzSymmetrization μ hp1 hp_top u) x =
      TauCeti.schwarzRearrangementProfile μ
        (fun y ↦ ENNReal.ofReal |TauCeti.W1p.value u y|) ‖x‖ := by
  filter_upwards [w1pSchwarzSymmetrization_value_ae μ hp1 hp_top u] with x hx
  rw [hx, TauCeti.schwarzRearrangementProfile_norm]

/-- **Radial decreasing profile of `w1pSchwarzSymmetrization`**: for every `u ∈ W^{1,p}(E, μ)`
(`1 < p < ∞`), there exists a nonnegative profile `g : ℝ → ℝ` that is antitone on `(0, ∞)` and
satisfies `u*(x) = g ‖x‖` for `μ`-almost every `x ∈ E`. -/
theorem exists_radial_profile_w1pSchwarzSymmetrization (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : TauCeti.W1p μ (⊤ : Opens E) p) :
    ∃ g : ℝ → ℝ, (∀ r, 0 ≤ g r) ∧ AntitoneOn g (Ioi 0) ∧
      (∀ᵐ x ∂μ, TauCeti.W1p.value (w1pSchwarzSymmetrization μ hp1 hp_top u) x = g ‖x‖) := by
  let f : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |TauCeti.W1p.value u y|
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hpr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  refine ⟨TauCeti.schwarzRearrangementProfile μ f, TauCeti.schwarzRearrangementProfile_nonneg μ f,
    ?_, value_w1pSchwarzSymmetrization_eq_profile_ae μ hp1 hp_top u⟩
  refine TauCeti.schwarzRearrangementProfile_antitoneOn_Ioi μ
    (aemeasurable_ofReal_abs_value_top μ u) hpr0 fun htop ↦ ?_
  have hlt : eLpNorm (TauCeti.W1p.value u) p μ < ∞ := by
    rw [← eLpNorm_restrict_top]
    exact (Lp.memLp (TauCeti.W1p.value u)).eLpNorm_lt_top
  have hu_aesm : AEStronglyMeasurable (TauCeti.W1p.value u) μ := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.aestronglyMeasurable (TauCeti.W1p.value u)
  have hpow : (fun x ↦ f x ^ p.toReal) = fun x ↦ ‖TauCeti.W1p.value u x‖ₑ ^ p.toReal := by
    ext x
    simp [f, Real.eNorm_eq_ofReal_abs]
  rw [hpow] at htop
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hu_aesm, htop,
    ENNReal.top_rpow_of_pos (one_div_pos.2 hpr0)] at hlt
  exact hlt.ne rfl

/-- For `p = 2` and Lebesgue measure `volume`, `w1pSchwarzSymmetrization` is fixed by every
orthogonal transformation `TauCeti.w1pLinearIsometryEquiv Q`. -/
theorem w1pLinearIsometryEquiv_w1pSchwarzSymmetrization (Q : E ≃ₗᵢ[ℝ] E)
    (u : TauCeti.W1p (volume : Measure E) (⊤ : Opens E) 2) :
    TauCeti.w1pLinearIsometryEquiv Q
        (w1pSchwarzSymmetrization volume ENNReal.one_lt_two ENNReal.ofNat_ne_top u) =
      w1pSchwarzSymmetrization volume ENNReal.one_lt_two ENNReal.ofNat_ne_top u := by
  set uS := w1pSchwarzSymmetrization volume ENNReal.one_lt_two ENNReal.ofNat_ne_top u
  refine TauCeti.W1p.ext_value (Lp.ext (ae_eq_restrict_top_iff.2 ?_))
  have hQ_val : ⇑(TauCeti.W1p.value (TauCeti.w1pLinearIsometryEquiv Q uS)) =ᵐ[volume]
      fun x ↦ TauCeti.W1p.value uS (Q x) :=
    ae_eq_restrict_top_iff.1 (TauCeti.value_w1pLinearIsometryEquiv_ae Q uS)
  have hprof := value_w1pSchwarzSymmetrization_eq_profile_ae volume ENNReal.one_lt_two
    ENNReal.ofNat_ne_top u
  filter_upwards [hQ_val, Q.measurePreserving.quasiMeasurePreserving.ae hprof, hprof]
    with x hx hQx hux
  rw [hx, hQx, Q.norm_map, ← hux]

/-- **Membership in `H^1_{\mathrm{rad}}(E)`**: for `p = 2` and `μ = volume`, the whole-space
Schwarz symmetrization of every `u ∈ W^{1,2}(E)` belongs to `TauCeti.w1pRadialSubspace E`. -/
theorem mem_w1pRadialSubspace_w1pSchwarzSymmetrization
    (u : TauCeti.W1p (volume : Measure E) (⊤ : Opens E) 2) :
    w1pSchwarzSymmetrization volume ENNReal.one_lt_two ENNReal.ofNat_ne_top u ∈
      TauCeti.w1pRadialSubspace E :=
  TauCeti.mem_w1pRadialSubspace_iff.2 fun Q ↦ w1pLinearIsometryEquiv_w1pSchwarzSymmetrization Q u

private lemma exists_nonradial_w1pSchwarzSymmetrization_of_nontrivial [Nontrivial E] :
    ∃ u : TauCeti.W1p (volume : Measure E) (⊤ : Opens E) 2,
      u ≠ 0 ∧
      u ∉ TauCeti.w1pRadialSubspace E ∧
      w1pSchwarzSymmetrization volume ENNReal.one_lt_two ENNReal.ofNat_ne_top u ≠ 0 ∧
      w1pSchwarzSymmetrization volume ENNReal.one_lt_two ENNReal.ofNat_ne_top u ∈
        TauCeti.w1pRadialSubspace E ∧
      ∫ x, ‖TauCeti.W1p.gradient
          (w1pSchwarzSymmetrization volume ENNReal.one_lt_two ENNReal.ofNat_ne_top u) x‖ ^ 2 ≤
        ∫ x, ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  let c : E := (3 : ℝ) • e
  have hc_norm : ‖c‖ = 3 := by
    rw [norm_smul, Real.norm_eq_abs, he]
    norm_num
  let B : ContDiffBump c := ⟨1, 2, one_pos, one_lt_two⟩
  let φ : 𝓓((⊤ : Opens E), ℝ) := ⟨B, B.contDiff, B.hasCompactSupport, subset_univ _⟩
  let u : TauCeti.W1p (volume : Measure E) (⊤ : Opens E) 2 :=
    TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ
  have hu_ae : ⇑(TauCeti.W1p.value u) =ᵐ[volume] (B : E → ℝ) :=
    TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ
  have hBc : B c = 1 := B.one_of_mem_closedBall (mem_closedBall_self zero_le_one)
  have hu_val_ne : TauCeti.W1p.value u ≠ 0 := by
    intro h0
    have hz : ⇑(TauCeti.W1p.value u) =ᵐ[volume] (0 : E → ℝ) := by
      rw [h0]
      exact ae_eq_restrict_top_iff.1
        (Lp.coeFn_zero ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)))
    have hB0 : (B : E → ℝ) = 0 :=
      (φ.continuous.ae_eq_iff_eq volume continuous_const).1 (hu_ae.symm.trans hz)
    have h10 : (1 : ℝ) = 0 := hBc.symm.trans (congrFun hB0 c)
    norm_num at h10
  refine ⟨u, ?_, ?_, ?_, mem_w1pRadialSubspace_w1pSchwarzSymmetrization u,
    integral_norm_gradient_w1pSchwarzSymmetrization_sq_le volume u⟩
  · intro hu0
    exact hu_val_ne (by rw [← TauCeti.W1p.valueL_apply, hu0, map_zero])
  · intro hrad
    let Q : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
    have hQ := (TauCeti.mem_w1pRadialSubspace_iff_value_ae.1 hrad) Q
    have hQ_ae : (fun x ↦ TauCeti.W1p.value u (Q x)) =ᵐ[volume] fun x ↦ B (-x) :=
      (Q.measurePreserving.quasiMeasurePreserving.ae hu_ae).mono fun x hx ↦ hx
    have hBeq : (B : E → ℝ) = fun x ↦ B (-x) :=
      (φ.continuous.ae_eq_iff_eq volume
        (φ.continuous.comp continuous_neg)).1 (hu_ae.symm.trans (hQ.trans hQ_ae))
    have hB_neg : B (-c) = 0 := by
      apply B.zero_of_le_dist
      rw [dist_eq_norm, show -c - c = (-2 : ℝ) • c by module, norm_smul, Real.norm_eq_abs,
        hc_norm]
      change (2 : ℝ) ≤ |-2| * 3
      norm_num
    have h10 : (1 : ℝ) = 0 := hBc.symm.trans ((congrFun hBeq c).trans hB_neg)
    norm_num at h10
  · intro huS0
    have hnorm := norm_value_w1pSchwarzSymmetrization volume ENNReal.one_lt_two
      ENNReal.ofNat_ne_top u
    rw [huS0, ← TauCeti.W1p.valueL_apply, map_zero, norm_zero] at hnorm
    exact hu_val_ne (norm_eq_zero.1 hnorm.symm)

/-- **Domain-authentic non-vacuity witness on `ℝ^3`**: a smooth radial bump translated away from the
origin defines a nonzero non-radial element `u ∈ W^{1,2}(ℝ^3)` (`u ∉ w1pRadialSubspace`) whose
whole-space Schwarz symmetrization `u*` is nonzero, lies in `w1pRadialSubspace`, and satisfies the
whole-space Pólya–Szegő Dirichlet energy inequality. -/
theorem exists_nonradial_w1pSchwarzSymmetrization_euclidean_fin_three :
    ∃ u : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin 3)))
        (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) 2,
      u ≠ 0 ∧
      u ∉ TauCeti.w1pRadialSubspace (EuclideanSpace ℝ (Fin 3)) ∧
      w1pSchwarzSymmetrization volume ENNReal.one_lt_two ENNReal.ofNat_ne_top u ≠ 0 ∧
      w1pSchwarzSymmetrization volume ENNReal.one_lt_two ENNReal.ofNat_ne_top u ∈
        TauCeti.w1pRadialSubspace (EuclideanSpace ℝ (Fin 3)) ∧
      ∫ x, ‖TauCeti.W1p.gradient
          (w1pSchwarzSymmetrization volume ENNReal.one_lt_two ENNReal.ofNat_ne_top u) x‖ ^ 2 ≤
        ∫ x, ‖TauCeti.W1p.gradient u x‖ ^ 2 :=
  exists_nonradial_w1pSchwarzSymmetrization_of_nontrivial

end RadialSymmetry

end MeasureTheory

end
