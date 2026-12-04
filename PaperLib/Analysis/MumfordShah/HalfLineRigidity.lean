/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MumfordShah.BlowUp
public import PaperLib.Analysis.MumfordShah.CurveNetwork
public import PaperLib.Analysis.MumfordShah.LocalGeometry

import PaperLib.Analysis.MumfordShah.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Boundary $C^{1,\alpha}$ Regularity, Generalized Global Minimizers, and Half-Line Rigidity

Boundary $C^{1,\alpha}$ graph regularity on circles, disjointness of $C^1$ regular arc points from
$C^1$ triple junctions, generalized global minimizers of the planar Mumford–Shah functional, and
symmetry transport and equivalence with absolute global minimizers when `Kᶜ` is preconnected (in
particular for `MeasureTheory.cracktipSet`).

## Main declarations

- **Boundary $C^{1,\alpha}$ regularity & $C^1$ disjointness**: `IsBoundaryC1AlphaGraphPoint`,
  `isBoundaryC1AlphaGraphPoint_def`, `IsBoundaryC1AlphaGraphPoint.mem`,
  `IsBoundaryC1AlphaGraphPoint.isC1RegularArcPoint`,
  `IsC1RegularArcPoint.not_isC1TripleJunction`, `IsBoundaryC1AlphaGraphPoint.not_isC1LooseEnd`,
  `IsBoundaryC1AlphaGraphPoint.not_isC1TripleJunction`,
  `IsC1LooseEnd.exists_punctured_ball_isC1RegularArcPoint`,
  `IsC1TripleJunction.exists_punctured_ball_isC1RegularArcPoint`,
  `IsC1LooseEnd.exists_isC1RegularArcPoint_mem_ball`.
- **Generalized global minimizers & connectedness rigidity**: `IsGeneralizedGlobalMinimizer`,
  `isGeneralizedGlobalMinimizer_def`, `isGeneralizedGlobalMinimizer_iff`,
  `IsGeneralizedGlobalMinimizer.isMSAdmissible`, `IsGeneralizedGlobalMinimizer.congr_ae`,
  `IsGeneralizedGlobalMinimizer.add_const`, `IsGeneralizedGlobalMinimizer.neg`,
  `IsGeneralizedGlobalMinimizer.smul_sign`, `IsGeneralizedGlobalMinimizer.comp_affineIsometryEquiv`,
  `IsGeneralizedGlobalMinimizer.comp_unitMul`,
  `IsAbsoluteGlobalMinimizer.isGeneralizedGlobalMinimizer`,
  `IsGeneralizedGlobalMinimizer.isAbsoluteGlobalMinimizer_of_isPreconnected_compl`,
  `isPreconnected_cracktipSet_compl`,
  `IsGeneralizedGlobalMinimizer.isAbsoluteGlobalMinimizer_cracktip`,
  `isAbsoluteGlobalMinimizer_cracktip_of_generalized_symm`.
- **Witnesses**: `isBoundaryC1AlphaGraphPoint_unitSphere_one`,
  `not_isBoundaryC1AlphaGraphPoint_origin_unitSegment`,
  `not_isBoundaryC1AlphaGraphPoint_unitSegment_one`, `not_isC1TripleJunction_unitSphere_one`,
  `not_isGeneralizedGlobalMinimizer_zero_unitSegment`.
-/

public section

namespace MeasureTheory

open Filter Metric Set Topology
open scoped ENNReal MeasureTheory NNReal

/-! ### Boundary $C^{1,\alpha}$ graph regularity and $C^1$ regular-vs-triple disjointness -/

/-- A point `x ∈ K ∩ Metric.sphere c R` is a **boundary $C^{1,\alpha}$ graph point** of `K` on the
circle `Metric.sphere c R` if, in some ball `Metric.ball x r`, `K` coincides with the graph
`t ↦ x + t • τ - (φ t) • ν` over the tangent direction `τ = Complex.I * ν` relative to the outward
unit normal `ν = ‖x - c‖⁻¹ • (x - c)`, where `φ` is `C^{1,\alpha}` on `[-δ, δ]` with `φ 0 = 0` and
`deriv φ 0 = 0`. -/
def IsBoundaryC1AlphaGraphPoint (c : ℂ) (R : ℝ) (K : Set ℂ) (x : ℂ) : Prop :=
  x ∈ K ∩ sphere c R ∧
    ∃ δ > 0, ∃ r > 0, ∃ α ∈ Ioc (0 : ℝ) 1, ∃ C ≥ 0, ∃ φ : ℝ → ℝ,
      ContDiffOn ℝ 1 φ (Icc (-δ) δ) ∧ φ 0 = 0 ∧ deriv φ 0 = 0 ∧
      (∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc (-δ) δ, |deriv φ s - deriv φ t| ≤ C * |s - t| ^ α) ∧
      let ν : ℂ := ‖x - c‖⁻¹ • (x - c)
      let τ : ℂ := Complex.I * ν
      let γ : ℝ → ℂ := fun t ↦ x + t • τ - (φ t) • ν
      γ (-δ) ∉ ball x r ∧ γ δ ∉ ball x r ∧
      γ '' Ioo (-δ) δ ⊆ K ∧ K ∩ ball x r ⊆ γ '' Ioo (-δ) δ

/-- Definitional unfolding of `MeasureTheory.IsBoundaryC1AlphaGraphPoint`. -/
theorem isBoundaryC1AlphaGraphPoint_def {c : ℂ} {R : ℝ} {K : Set ℂ} {x : ℂ} :
    IsBoundaryC1AlphaGraphPoint c R K x ↔
      x ∈ K ∩ sphere c R ∧
        ∃ δ > 0, ∃ r > 0, ∃ α ∈ Ioc (0 : ℝ) 1, ∃ C ≥ 0, ∃ φ : ℝ → ℝ,
          ContDiffOn ℝ 1 φ (Icc (-δ) δ) ∧ φ 0 = 0 ∧ deriv φ 0 = 0 ∧
          (∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc (-δ) δ, |deriv φ s - deriv φ t| ≤ C * |s - t| ^ α) ∧
          let ν : ℂ := ‖x - c‖⁻¹ • (x - c)
          let τ : ℂ := Complex.I * ν
          let γ : ℝ → ℂ := fun t ↦ x + t • τ - (φ t) • ν
          γ (-δ) ∉ ball x r ∧ γ δ ∉ ball x r ∧
          γ '' Ioo (-δ) δ ⊆ K ∧ K ∩ ball x r ⊆ γ '' Ioo (-δ) δ :=
  Iff.rfl

/-- A boundary $C^{1,\alpha}$ graph point of `K` on `Metric.sphere c R` lies in
`K ∩ Metric.sphere c R`. -/
theorem IsBoundaryC1AlphaGraphPoint.mem {c : ℂ} {R : ℝ} {K : Set ℂ} {x : ℂ}
    (h : IsBoundaryC1AlphaGraphPoint c R K x) : x ∈ K ∩ sphere c R := h.1

private lemma inner_I_mul_self (ν : ℂ) : inner ℝ (Complex.I * ν) ν = 0 := by
  simp only [Complex.inner, map_mul, Complex.conj_I]
  have h : ν * (-Complex.I * starRingEnd ℂ ν) = -(Complex.I * (ν * starRingEnd ℂ ν)) := by ring
  rw [h, Complex.mul_conj]; simp

private lemma unit_vector_norm {z : ℂ} (hz : z ≠ 0) : ‖‖z‖⁻¹ • z‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hz),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

/-- Every boundary $C^{1,\alpha}$ graph point of `K` on a circle is a $C^1$ regular arc point
of `K`. -/
theorem IsBoundaryC1AlphaGraphPoint.isC1RegularArcPoint {c : ℂ} {R : ℝ} {K : Set ℂ} {x : ℂ}
    (h : IsBoundaryC1AlphaGraphPoint c R K x) : IsC1RegularArcPoint K x := by
  rcases h with ⟨⟨hxK, _⟩, δ, hδ, r, hr, _, _, _, _, φ, hφC1, hφ0, _, _, _, hδout, hsub, hloc⟩
  set ν : ℂ := ‖x - c‖⁻¹ • (x - c)
  set τ : ℂ := Complex.I * ν
  set γ : ℝ → ℂ := fun t ↦ x + t • τ - (φ t) • ν
  have hxne : x - c ≠ 0 := fun h0 ↦ hδout (by simp [γ, τ, ν, h0, mem_ball_self hr])
  have hτnorm : ‖τ‖ = 1 := by rw [norm_mul, Complex.norm_I, unit_vector_norm hxne, one_mul]
  have hντ : inner ℝ ν τ = 0 := by rw [real_inner_comm, inner_I_mul_self ν]
  have hinner_γ : ∀ t : ℝ, inner ℝ (γ t - x) τ = t := fun t ↦ by
    rw [show γ t - x = t • τ - (φ t) • ν by simp [γ, add_sub_assoc], inner_sub_left,
      inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, hτnorm, hντ]; simp
  have hnorm_ge : ∀ t : ℝ, |t| ≤ ‖γ t - x‖ := fun t ↦ by
    calc |t| = |inner ℝ (γ t - x) τ| := by rw [hinner_γ t]
      _ ≤ ‖γ t - x‖ * ‖τ‖ := abs_real_inner_le_norm (γ t - x) τ
      _ = ‖γ t - x‖ := by rw [hτnorm, mul_one]
  set δ' : ℝ := δ / 2 with hδ'_def
  have hδ' : 0 < δ' := half_pos hδ
  set r' : ℝ := min r δ' with hr'_def
  let β : ℝ → ℂ := fun s ↦ γ (δ' * s)
  have hmaps_open : ∀ s ∈ Icc (-1 : ℝ) 1, δ' * s ∈ Ioo (-δ) δ := fun s hs ↦
    ⟨by nlinarith [hs.1, hδ'_def], by nlinarith [hs.2, hδ'_def]⟩
  have hγC1 : ContDiffOn ℝ 1 γ (Icc (-δ) δ) :=
    (contDiffOn_const.add (contDiffOn_id.smul contDiffOn_const)).sub (hφC1.smul contDiffOn_const)
  have hexit : ∀ s : ℝ, |s| = 1 → β s ∉ ball x r' := fun s hs hmem ↦ by
    dsimp only [β] at hmem; rw [mem_ball, dist_eq_norm, hr'_def] at hmem
    have hge := hnorm_ge (δ' * s)
    rw [abs_mul, abs_of_pos hδ', hs, mul_one] at hge
    exact not_lt_of_ge ((min_le_right r δ').trans hge) hmem
  refine isC1RegularArcPoint_def.2 ⟨hxK, r', lt_min hr hδ', β,
    hγC1.comp (contDiffOn_const.mul contDiffOn_id)
      (fun s hs ↦ Ioo_subset_Icc_self (hmaps_open s hs)), ?_, ?_, by simp [β, γ, hφ0],
    hexit (-1) (by norm_num), hexit 1 (by norm_num),
    fun _ ⟨s, hs, h⟩ ↦ h ▸ hsub ⟨δ' * s, hmaps_open s (Ioo_subset_Icc_self hs), rfl⟩, ?_⟩
  · intro s _ t _ hst
    have h1 := congrArg (fun z : ℂ ↦ inner ℝ (z - x) τ) hst
    simp only [β, hinner_γ] at h1; exact mul_left_cancel₀ hδ'.ne' h1
  · intro s hs h0
    have hφdiff : DifferentiableAt ℝ φ (δ' * s) :=
      (hφC1.differentiableOn one_ne_zero).differentiableAt
        (Icc_mem_nhds (hmaps_open s hs).1 (hmaps_open s hs).2)
    have hlin : HasDerivAt (fun u : ℝ ↦ δ' * u) δ' s := by
      simpa using (hasDerivAt_id s).const_mul δ'
    have hβderiv : HasDerivAt β (δ' • τ - (deriv φ (δ' * s) * δ') • ν) s :=
      (by simpa using (hlin.smul_const τ).const_add x :
        HasDerivAt (fun u : ℝ ↦ x + (δ' * u) • τ) (δ' • τ) s).sub
          ((hφdiff.hasDerivAt.comp s hlin).smul_const ν)
    rw [hβderiv.deriv] at h0
    have hinner := congrArg (fun z : ℂ ↦ inner ℝ z τ) h0
    simp only [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hτnorm, hντ,
      inner_zero_left] at hinner
    norm_num at hinner; exact hδ'.ne' hinner
  · rintro z ⟨hzK, hzball⟩
    obtain ⟨t, _, rfl⟩ := hloc ⟨hzK, ball_subset_ball (min_le_left r δ') hzball⟩
    rw [mem_ball, dist_eq_norm] at hzball
    have habs : |t| < δ' := lt_of_le_of_lt (hnorm_ge t) (lt_of_lt_of_le hzball (min_le_right r δ'))
    refine ⟨t / δ', ⟨(lt_div_iff₀ hδ').2 (by linarith [(abs_lt.mp habs).1]),
      (div_lt_iff₀ hδ').2 (by linarith [(abs_lt.mp habs).2])⟩, ?_⟩
    dsimp [β]; rw [mul_div_cancel₀ t hδ'.ne']

private lemma tendsto_unit_secant_right {γ : ℝ → ℂ} (hd : deriv γ 0 ≠ 0) :
    Tendsto (fun t : ℝ ↦ ‖γ t - γ 0‖⁻¹ • (γ t - γ 0)) (𝓝[>] 0)
      (𝓝 (‖deriv γ 0‖⁻¹ • deriv γ 0)) := by
  have hdiff : DifferentiableAt ℝ γ 0 := by
    by_contra hnd; exact hd (deriv_zero_of_not_differentiableAt hnd)
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (γ t - γ 0)) (𝓝[>] 0) (𝓝 (deriv γ 0)) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp hdiff.hasDerivAt).mono_left
      (nhdsWithin_mono 0 (s := Ioi 0) fun _ ht ↦ ne_of_gt ht)
    simpa [sub_zero] using h
  have hcont : ContinuousAt (fun z : ℂ ↦ ‖z‖⁻¹ • z) (deriv γ 0) :=
    (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hd)).smul continuousAt_id
  refine (hcont.tendsto.comp hslope).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [Function.comp_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht, mul_inv,
    inv_inv, smul_smul]
  congr 1; field_simp [ht.ne']

private lemma tendsto_unit_secant_left {γ : ℝ → ℂ} (hd : deriv γ 0 ≠ 0) :
    Tendsto (fun t : ℝ ↦ ‖γ t - γ 0‖⁻¹ • (γ t - γ 0)) (𝓝[<] 0)
      (𝓝 (-(‖deriv γ 0‖⁻¹ • deriv γ 0))) := by
  have hdiff : DifferentiableAt ℝ γ 0 := by
    by_contra hnd; exact hd (deriv_zero_of_not_differentiableAt hnd)
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (γ t - γ 0)) (𝓝[<] 0) (𝓝 (deriv γ 0)) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp hdiff.hasDerivAt).mono_left
      (nhdsWithin_mono 0 (s := Iio 0) fun _ ht ↦ ne_of_lt ht)
    simpa [sub_zero] using h
  have hcont : ContinuousAt (fun z : ℂ ↦ -(‖z‖⁻¹ • z)) (deriv γ 0) :=
    ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hd)).smul continuousAt_id).neg
  refine (hcont.tendsto.comp hslope).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
  simp only [Function.comp_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_neg ht, mul_inv,
    inv_inv, ← neg_smul, smul_smul]
  congr 1; field_simp [ht.ne]

/-- A $C^1$ regular arc point of `K` cannot simultaneously be a $C^1$ triple junction of `K`. -/
theorem IsC1RegularArcPoint.not_isC1TripleJunction {K : Set ℂ} {x : ℂ}
    (hreg : IsC1RegularArcPoint K x) : ¬ IsC1TripleJunction K x := by
  intro htri
  obtain ⟨_, _, _, γ, _, hγinj, hγd, hγ0, _, _, hang, hγsub, _⟩ := isC1TripleJunction_def.1 htri
  obtain ⟨_, r₁, hr₁, β, hβC1, hβinj, hβd, hβ0, _, _, _, hβloc⟩ := isC1RegularArcPoint_def.1 hreg
  set w : ℂ := ‖deriv β 0‖⁻¹ • deriv β 0
  set v : Fin 3 → ℂ := fun i ↦ ‖deriv (γ i) 0‖⁻¹ • deriv (γ i) 0
  have hβd0 : deriv β 0 ≠ 0 := hβd 0 ⟨by norm_num, by norm_num⟩
  have hwnorm : ‖w‖ = 1 := unit_vector_norm hβd0
  have : CompactSpace (Icc (-1 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let e : Icc (-1 : ℝ) 1 ≃ₜ β '' Icc (-1 : ℝ) 1 :=
    Continuous.homeoOfEquivCompactToT2 (f := hβinj.bijOn_image.equiv β)
      (hβC1.continuousOn.mapsToRestrict hβinj.bijOn_image.mapsTo)
  have hv_mem : ∀ i : Fin 3, v i = w ∨ v i = -w := by
    intro i
    have hγdi : deriv (γ i) 0 ≠ 0 := hγd i 0 ⟨le_rfl, zero_le_one⟩
    have hγdiff : DifferentiableAt ℝ (γ i) 0 := by
      by_contra hnd; exact hγdi (deriv_zero_of_not_differentiableAt hnd)
    let t : ℕ → ℝ := fun n ↦ ((n + 2 : ℕ) : ℝ)⁻¹
    have ht_pos : ∀ n, 0 < t n := fun n ↦ inv_pos.mpr (by positivity)
    have ht_lt1 : ∀ n, t n < 1 := fun n ↦ inv_lt_one_of_one_lt₀ (by norm_cast; omega)
    have ht_tendsto : Tendsto t atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within t
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
        (Eventually.of_forall ht_pos)
    have hγt_tendsto : Tendsto (fun n ↦ γ i (t n)) atTop (𝓝 x) := by
      simpa [Function.comp_def, hγ0 i] using
        hγdiff.continuousAt.tendsto.comp (tendsto_nhds_of_tendsto_nhdsWithin ht_tendsto)
    have hex_s : ∀ᶠ n in atTop, ∃ s ∈ Ioo (-1 : ℝ) 1, β s = γ i (t n) := by
      filter_upwards [hγt_tendsto.eventually (ball_mem_nhds x hr₁)] with n hn
      exact hβloc ⟨hγsub (mem_iUnion.mpr ⟨i, t n, ⟨(ht_pos n).le, ht_lt1 n⟩, rfl⟩), hn⟩
    classical
    let s : ℕ → ℝ := fun n ↦
      if h : ∃ s ∈ Ioo (-1 : ℝ) 1, β s = γ i (t n) then h.choose else 0
    have hs_mem : ∀ᶠ n in atTop, s n ∈ Ioo (-1 : ℝ) 1 ∧ β (s n) = γ i (t n) := by
      filter_upwards [hex_s] with n hn; dsimp only [s]; split_ifs; exact hn.choose_spec
    have hs_ne0 : ∀ᶠ n in atTop, s n ≠ 0 := by
      filter_upwards [hs_mem] with n ⟨_, hβs⟩ h0
      rw [h0, hβ0] at hβs
      exact (ht_pos n).ne' <| hγinj i ⟨(ht_pos n).le, (ht_lt1 n).le⟩ ⟨le_rfl, zero_le_one⟩
        (hβs.symm.trans (hγ0 i).symm)
    have hs_tendsto : Tendsto s atTop (𝓝 0) := by
      let x₀ : β '' Icc (-1 : ℝ) 1 := ⟨x, 0, ⟨by norm_num, by norm_num⟩, hβ0⟩
      let y : ℕ → β '' Icc (-1 : ℝ) 1 := fun n ↦
        if h : ∃ s ∈ Ioo (-1 : ℝ) 1, β s = γ i (t n) then
          ⟨γ i (t n), h.choose, Ioo_subset_Icc_self h.choose_spec.1, h.choose_spec.2⟩
        else x₀
      have hy_tendsto : Tendsto y atTop (𝓝 x₀) := by
        rw [tendsto_subtype_rng]
        exact hγt_tendsto.congr' (hex_s.mono fun n hn ↦ by dsimp only [y]; split_ifs; rfl)
      have he0 : (e.symm x₀ : ℝ) = 0 := hβinj (e.symm x₀).2 ⟨by norm_num, by norm_num⟩
        ((congrArg Subtype.val (e.apply_symm_apply x₀)).trans hβ0.symm)
      have hconv : Tendsto (fun n ↦ (e.symm (y n) : ℝ)) atTop (𝓝 0) := by
        simpa [Function.comp_def, he0] using
          ((continuous_subtype_val.comp e.symm.continuous).tendsto x₀).comp hy_tendsto
      refine hconv.congr' ?_
      filter_upwards [hs_mem, hex_s] with n ⟨hsn, hβs⟩ hn
      exact hβinj (e.symm (y n)).2 (Ioo_subset_Icc_self hsn)
        ((congrArg Subtype.val (e.apply_symm_apply (y n))).trans
          (by dsimp only [y]; split_ifs; exact hβs.symm))
    have hsec_γ : Tendsto (fun n ↦ ‖γ i (t n) - x‖⁻¹ • (γ i (t n) - x)) atTop (𝓝 (v i)) := by
      simpa [Function.comp_def, hγ0 i, v] using (tendsto_unit_secant_right hγdi).comp ht_tendsto
    have hfreq : (∃ᶠ n in atTop, 0 < s n) ∨ (∃ᶠ n in atTop, s n < 0) := by
      by_contra hboth; push Not at hboth
      obtain ⟨n, hne, hle, hge⟩ := (hs_ne0.and (hboth.1.and hboth.2)).exists
      exact hne (le_antisymm hle hge)
    have hlim_of_freq : ∀ (S : Set ℝ) (L : ℂ), (∃ᶠ n in atTop, s n ∈ S) →
        Tendsto (fun u : ℝ ↦ ‖β u - β 0‖⁻¹ • (β u - β 0)) (𝓝[S] 0) (𝓝 L) → v i = L := by
      intro S L hfr hβL
      let F : Filter ℕ := atTop ⊓ 𝓟 {n | s n ∈ S}
      have : F.NeBot := Filter.frequently_iff_neBot.mp hfr
      have hF1 : Tendsto (fun n ↦ ‖β (s n) - x‖⁻¹ • (β (s n) - x)) F (𝓝 (v i)) :=
        (hsec_γ.mono_left inf_le_left).congr'
          ((hs_mem.mono fun n ⟨_, hβs⟩ ↦ by dsimp only; rw [hβs]).filter_mono inf_le_left)
      have hsF : Tendsto s F (𝓝[S] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s
          (hs_tendsto.mono_left inf_le_left) (mem_inf_of_right (mem_principal_self _))
      exact tendsto_nhds_unique hF1 (by simpa [Function.comp_def, hβ0] using hβL.comp hsF)
    exact hfreq.imp (fun hpos ↦ hlim_of_freq (Ioi 0) w hpos (tendsto_unit_secant_right hβd0))
      (fun hneg ↦ hlim_of_freq (Iio 0) (-w) hneg (tendsto_unit_secant_left hβd0))
  have hcontra : ∀ (i j : Fin 3), i ≠ j → v i = v j → False := fun i j hij heq ↦ by
    have h1 : inner ℝ (v i) (v j) = -(1 / 2 : ℝ) := hang i j hij
    have h2 : inner ℝ (v i) (v j) = 1 := by
      rw [heq, real_inner_self_eq_norm_sq]; rcases hv_mem j with h | h <;> simp [h, hwnorm]
    linarith
  rcases hv_mem 0 with h0 | h0 <;> rcases hv_mem 1 with h1 | h1 <;> rcases hv_mem 2 with h2 | h2 <;>
    first | exact hcontra 0 1 (by decide) (h0.trans h1.symm)
          | exact hcontra 0 2 (by decide) (h0.trans h2.symm)
          | exact hcontra 1 2 (by decide) (h1.trans h2.symm)

/-- A boundary $C^{1,\alpha}$ graph point cannot be a $C^1$ loose end. -/
theorem IsBoundaryC1AlphaGraphPoint.not_isC1LooseEnd {c : ℂ} {R : ℝ} {K : Set ℂ} {x : ℂ}
    (h : IsBoundaryC1AlphaGraphPoint c R K x) : ¬ IsC1LooseEnd K x :=
  h.isC1RegularArcPoint.not_isC1LooseEnd

/-- A boundary $C^{1,\alpha}$ graph point cannot be a $C^1$ triple junction. -/
theorem IsBoundaryC1AlphaGraphPoint.not_isC1TripleJunction {c : ℂ} {R : ℝ} {K : Set ℂ} {x : ℂ}
    (h : IsBoundaryC1AlphaGraphPoint c R K x) : ¬ IsC1TripleJunction K x :=
  h.isC1RegularArcPoint.not_isC1TripleJunction

private lemma isC1RegularArcPoint_of_arc_slice {K : Set ℂ} {γ : ℝ → ℂ} {t₀ δ ρ : ℝ}
    (hC1 : ContDiffOn ℝ 1 γ (Icc 0 1)) (hinj : InjOn γ (Icc 0 1))
    (hderiv : ∀ t ∈ Icc 0 1, deriv γ t ≠ 0) (hsub : γ '' Ico 0 1 ⊆ K)
    (ht₀ : t₀ ∈ Ioo 0 1) (hδ : 0 < δ) (hδsub : Icc (t₀ - δ) (t₀ + δ) ⊆ Ioo 0 1)
    (hρ : 0 < ρ) (hloc : K ∩ ball (γ t₀) ρ ⊆ γ '' Ioo (t₀ - δ) (t₀ + δ)) :
    IsC1RegularArcPoint K (γ t₀) := by
  have hm1_ne : γ (t₀ - δ) ≠ γ t₀ := fun h ↦
    (by linarith : t₀ - δ ≠ t₀)
      (hinj (Ioo_subset_Icc_self (hδsub ⟨le_rfl, by linarith⟩)) (Ioo_subset_Icc_self ht₀) h)
  have hp1_ne : γ (t₀ + δ) ≠ γ t₀ := fun h ↦
    (by linarith : t₀ + δ ≠ t₀)
      (hinj (Ioo_subset_Icc_self (hδsub ⟨by linarith, le_rfl⟩)) (Ioo_subset_Icc_self ht₀) h)
  set r' : ℝ := min ρ (min (dist (γ (t₀ - δ)) (γ t₀)) (dist (γ (t₀ + δ)) (γ t₀)))
  have hr' : 0 < r' := lt_min hρ (lt_min (dist_pos.mpr hm1_ne) (dist_pos.mpr hp1_ne))
  let β : ℝ → ℂ := fun s ↦ γ (t₀ + δ * s)
  have hmaps_Icc : ∀ s ∈ Icc (-1 : ℝ) 1, t₀ + δ * s ∈ Icc (t₀ - δ) (t₀ + δ) :=
    fun s hs ↦ ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hmaps_Ioo : ∀ s ∈ Ioo (-1 : ℝ) 1, t₀ + δ * s ∈ Ioo (t₀ - δ) (t₀ + δ) :=
    fun s hs ↦ ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  refine isC1RegularArcPoint_def.2 ⟨hsub ⟨t₀, ⟨ht₀.1.le, ht₀.2⟩, rfl⟩, r', hr', β,
    hC1.comp (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id))
      (fun s hs ↦ Ioo_subset_Icc_self (hδsub (hmaps_Icc s hs))),
    fun s₁ hs₁ s₂ hs₂ h12 ↦ mul_left_cancel₀ hδ.ne' <| add_left_cancel <|
      hinj (Ioo_subset_Icc_self (hδsub (hmaps_Icc s₁ hs₁)))
        (Ioo_subset_Icc_self (hδsub (hmaps_Icc s₂ hs₂))) h12,
    fun s hs ↦ ?_, by simp [β],
    by simp only [β, mul_neg_one, ← sub_eq_add_neg, mem_ball, not_lt]
       exact (min_le_right _ _).trans (min_le_left _ _),
    by simp only [β, mul_one, mem_ball, not_lt]
       exact (min_le_right _ _).trans (min_le_right _ _),
    by rintro _ ⟨s, hs, rfl⟩
       have hu := hδsub (hmaps_Icc s (Ioo_subset_Icc_self hs))
       exact hsub ⟨t₀ + δ * s, ⟨hu.1.le, hu.2⟩, rfl⟩,
    ?_⟩
  · have hu : t₀ + δ * s ∈ Icc 0 1 := Ioo_subset_Icc_self (hδsub (hmaps_Icc s hs))
    have hγdiff : DifferentiableAt ℝ γ (t₀ + δ * s) := by
      by_contra hnd; exact hderiv _ hu (deriv_zero_of_not_differentiableAt hnd)
    have haff : HasDerivAt (fun u : ℝ ↦ t₀ + δ * u) δ s := by
      simpa using ((hasDerivAt_id s).const_mul δ).const_add t₀
    rw [(show HasDerivAt β (δ • deriv γ (t₀ + δ * s)) s by
      simpa [β, Function.comp_def] using hγdiff.hasDerivAt.scomp s haff).deriv]
    exact smul_ne_zero hδ.ne' (hderiv _ hu)
  · rintro z ⟨hzK, hzb⟩
    obtain ⟨t, ht, rfl⟩ := hloc ⟨hzK, ball_subset_ball (min_le_left _ _) hzb⟩
    refine ⟨(t - t₀) / δ, ⟨(lt_div_iff₀ hδ).2 (by linarith [ht.1]),
      (div_lt_iff₀ hδ).2 (by linarith [ht.2])⟩, ?_⟩
    dsimp only [β]; rw [mul_div_cancel₀ _ hδ.ne', add_sub_cancel]

/-- Every point of `K` in a sufficiently small punctured ball around a $C^1$ loose end `x` is a
$C^1$ regular arc point of `K`. -/
theorem IsC1LooseEnd.exists_punctured_ball_isC1RegularArcPoint {K : Set ℂ} {x : ℂ}
    (h : IsC1LooseEnd K x) :
    ∃ r₀ > 0, ∀ z ∈ (K ∩ ball x r₀) \ {x}, IsC1RegularArcPoint K z := by
  rcases isC1LooseEnd_def.1 h with ⟨_, r₀, hr₀, γ, hC1, hinj, hderiv, h0, _, hsub, hloc⟩
  refine ⟨r₀, hr₀, fun z ⟨⟨hzK, hzb⟩, hzne⟩ ↦ ?_⟩
  obtain ⟨t₀, ht₀, rfl⟩ := hloc ⟨hzK, hzb⟩
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1 fun heq ↦ hzne (by simp [← heq, h0])
  set δ : ℝ := min (t₀ / 2) ((1 - t₀) / 2)
  have hδ : 0 < δ := lt_min (half_pos ht₀_pos) (half_pos (sub_pos.2 ht₀.2))
  have hδsub : Icc (t₀ - δ) (t₀ + δ) ⊆ Ioo 0 1 := fun t ht ↦
    ⟨by linarith [ht.1, min_le_left (t₀ / 2) ((1 - t₀) / 2)],
      by linarith [ht.2, min_le_right (t₀ / 2) ((1 - t₀) / 2)]⟩
  set S : Set ℝ := Icc 0 (t₀ - δ) ∪ Icc (t₀ + δ) 1
  have hSsub : S ⊆ Icc 0 1 := union_subset
    (Icc_subset_Icc le_rfl (by linarith [hδ, ht₀.2]))
    (Icc_subset_Icc (by linarith [hδ, ht₀_pos]) le_rfl)
  have hFcl : IsClosed (γ '' S) :=
    ((isCompact_Icc.union isCompact_Icc).image_of_continuousOn
      (hC1.continuousOn.mono hSsub)).isClosed
  have hnotF : γ t₀ ∉ γ '' S := by
    rintro ⟨t, ht, hEq⟩
    have htt₀ := hinj (hSsub ht) ⟨ht₀.1, ht₀.2.le⟩ hEq
    rcases ht with ht | ht <;> linarith [ht.1, ht.2]
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (isOpen_ball.sdiff hFcl) (γ t₀) ⟨hzb, hnotF⟩
  refine isC1RegularArcPoint_of_arc_slice hC1 hinj hderiv hsub ⟨ht₀_pos, ht₀.2⟩ hδ hδsub hρ
    fun w ⟨hwK, hwb⟩ ↦ ?_
  obtain ⟨hwb₀, hwF⟩ := hball hwb
  obtain ⟨t, ht, rfl⟩ := hloc ⟨hwK, hwb₀⟩
  refine ⟨t, ⟨?_, ?_⟩, rfl⟩
  · by_contra hle; exact hwF ⟨t, Or.inl ⟨ht.1, not_lt.1 hle⟩, rfl⟩
  · by_contra hge; exact hwF ⟨t, Or.inr ⟨not_lt.1 hge, ht.2.le⟩, rfl⟩

/-- Every point of `K` in a sufficiently small punctured ball around a $C^1$ triple junction `x` is
a $C^1$ regular arc point of `K`. -/
theorem IsC1TripleJunction.exists_punctured_ball_isC1RegularArcPoint {K : Set ℂ} {x : ℂ}
    (h : IsC1TripleJunction K x) :
    ∃ r₀ > 0, ∀ z ∈ (K ∩ ball x r₀) \ {x}, IsC1RegularArcPoint K z := by
  rcases isC1TripleJunction_def.1 h with
    ⟨_, r₀, hr₀, γ, hC1, hinj, hderiv, h0, _, hdisj, _, hsub, hloc⟩
  refine ⟨r₀, hr₀, fun z ⟨⟨hzK, hzb⟩, hzne⟩ ↦ ?_⟩
  obtain ⟨_, ⟨i, rfl⟩, t₀, ht₀, rfl⟩ := hloc ⟨hzK, hzb⟩
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1 fun heq ↦ hzne (by simp [← heq, h0 i])
  set δ : ℝ := min (t₀ / 2) ((1 - t₀) / 2)
  have hδ : 0 < δ := lt_min (half_pos ht₀_pos) (half_pos (sub_pos.2 ht₀.2))
  have hδsub : Icc (t₀ - δ) (t₀ + δ) ⊆ Ioo 0 1 := fun t ht ↦
    ⟨by linarith [ht.1, min_le_left (t₀ / 2) ((1 - t₀) / 2)],
      by linarith [ht.2, min_le_right (t₀ / 2) ((1 - t₀) / 2)]⟩
  set S : Set ℝ := Icc 0 (t₀ - δ) ∪ Icc (t₀ + δ) 1
  have hSsub : S ⊆ Icc 0 1 := union_subset
    (Icc_subset_Icc le_rfl (by linarith [hδ, ht₀.2]))
    (Icc_subset_Icc (by linarith [hδ, ht₀_pos]) le_rfl)
  set F : Set ℂ := γ i '' S ∪ ⋃ j ∈ ({i}ᶜ : Set (Fin 3)), γ j '' Icc 0 1
  have hFcl : IsClosed F :=
    ((isCompact_Icc.union isCompact_Icc).image_of_continuousOn
      ((hC1 i).continuousOn.mono hSsub)).isClosed.union <|
      (Set.toFinite _).isClosed_biUnion fun j _ ↦
        (isCompact_Icc.image_of_continuousOn (hC1 j).continuousOn).isClosed
  have hnotF : γ i t₀ ∉ F := by
    rintro (⟨t, ht, hEq⟩ | hother)
    · have htt₀ := hinj i (hSsub ht) ⟨ht₀.1, ht₀.2.le⟩ hEq
      rcases ht with ht | ht <;> linarith [ht.1, ht.2]
    · obtain ⟨j, hji, t, ht, hEq⟩ := mem_iUnion₂.1 hother
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · exact hzne (hEq.symm.trans (h0 j))
      · exact disjoint_left.mp (hdisj i j (Ne.symm hji))
          ⟨t₀, ⟨ht₀_pos, ht₀.2.le⟩, rfl⟩ ⟨t, ⟨ht_pos, ht.2⟩, hEq⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (isOpen_ball.sdiff hFcl) (γ i t₀) ⟨hzb, hnotF⟩
  refine isC1RegularArcPoint_of_arc_slice (hC1 i) (hinj i) (hderiv i)
    (fun _ hw ↦ hsub (mem_iUnion.2 ⟨i, hw⟩)) ⟨ht₀_pos, ht₀.2⟩ hδ hδsub hρ fun w ⟨hwK, hwb⟩ ↦ ?_
  obtain ⟨hwb₀, hwF⟩ := hball hwb
  obtain ⟨_, ⟨j, rfl⟩, t, ht, rfl⟩ := hloc ⟨hwK, hwb₀⟩
  by_cases hji : j = i
  · subst hji
    refine ⟨t, ⟨?_, ?_⟩, rfl⟩
    · by_contra hle; exact hwF (Or.inl ⟨t, Or.inl ⟨ht.1, not_lt.1 hle⟩, rfl⟩)
    · by_contra hge; exact hwF (Or.inl ⟨t, Or.inr ⟨not_lt.1 hge, ht.2.le⟩, rfl⟩)
  · exact False.elim (hwF (Or.inr (mem_iUnion₂.2 ⟨j, hji, t, ⟨ht.1, ht.2.le⟩, rfl⟩)))

/-- Near any $C^1$ loose end `x ∈ ball c r` of `K`, there exists an interior $C^1$ regular arc
point `y ∈ K ∩ ball c r` distinct from `x`. -/
theorem IsC1LooseEnd.exists_isC1RegularArcPoint_mem_ball {K : Set ℂ} {c x : ℂ} {r : ℝ}
    (hx : x ∈ ball c r) (h : IsC1LooseEnd K x) :
    ∃ y ∈ K ∩ ball c r, y ≠ x ∧ IsC1RegularArcPoint K y := by
  obtain ⟨r₁, hr₁, hreg⟩ := h.exists_punctured_ball_isC1RegularArcPoint
  rcases isC1LooseEnd_def.1 h with ⟨_, _, _, γ, hC1, hinj, _, h0, _, hsub, _⟩
  have hcont0 : ContinuousWithinAt γ (Icc 0 1) 0 :=
    hC1.continuousOn.continuousWithinAt ⟨le_rfl, zero_le_one⟩
  have hev : ∀ᶠ t in 𝓝[Icc 0 1] 0, γ t ∈ ball x r₁ ∩ ball c r :=
    hcont0.eventually ((isOpen_ball.inter isOpen_ball).mem_nhds
      (by rw [h0]; exact ⟨mem_ball_self hr₁, hx⟩))
  obtain ⟨δ, hδ, hδmem⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set t : ℝ := min (1 / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hδ)
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ht_ball : t ∈ ball (0 : ℝ) δ ∩ Icc 0 1 := by
    refine ⟨?_, ht_pos.le, ht_lt1.le⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
  obtain ⟨hyb₁, hyb⟩ := hδmem ht_ball
  have hyK : γ t ∈ K := hsub ⟨t, ⟨ht_pos.le, ht_lt1⟩, rfl⟩
  have hyne : γ t ≠ x := fun hEq ↦
    ht_pos.ne' (hinj ⟨ht_pos.le, ht_lt1.le⟩ ⟨le_rfl, zero_le_one⟩ (hEq.trans h0.symm))
  exact ⟨γ t, ⟨hyK, hyb⟩, hyne, hreg (γ t) ⟨⟨hyK, hyb₁⟩, hyne⟩⟩

/-! ### Generalized global minimizers and connectedness rigidity -/

/-- A **generalized global minimizer** of the planar Mumford–Shah functional: an admissible pair
`(u, K)` minimizing `mumfordShahEnergy` on every bounded open set `B` against all admissible
competitors `(v, J)` agreeing with `(u, K)` outside a compact subset of `B` that preserve the
topological separation of points in `Bᶜ \ K`. -/
def IsGeneralizedGlobalMinimizer (u : ℂ → ℝ) (K : Set ℂ) : Prop :=
  IsMSAdmissible u K ∧
    ∀ B : Set ℂ, IsOpen B → Bornology.IsBounded B →
      ∀ v J, IsMSAdmissible v J → AgreesOutsideCompactIn u K v J B →
        (∀ x ∈ Bᶜ \ K, ∀ y ∈ Bᶜ \ K,
          connectedComponentIn Jᶜ x = connectedComponentIn Jᶜ y →
          connectedComponentIn Kᶜ x = connectedComponentIn Kᶜ y) →
        mumfordShahEnergy u K B ≤ mumfordShahEnergy v J B

/-- Definitional unfolding of `MeasureTheory.IsGeneralizedGlobalMinimizer`. -/
theorem isGeneralizedGlobalMinimizer_def (u : ℂ → ℝ) (K : Set ℂ) :
    IsGeneralizedGlobalMinimizer u K ↔
      IsMSAdmissible u K ∧
        ∀ B : Set ℂ, IsOpen B → Bornology.IsBounded B →
          ∀ v J, IsMSAdmissible v J → AgreesOutsideCompactIn u K v J B →
            (∀ x ∈ Bᶜ \ K, ∀ y ∈ Bᶜ \ K,
              connectedComponentIn Jᶜ x = connectedComponentIn Jᶜ y →
              connectedComponentIn Kᶜ x = connectedComponentIn Kᶜ y) →
            mumfordShahEnergy u K B ≤ mumfordShahEnergy v J B := Iff.rfl

section GeneralizedGlobalMinimizer

variable {u v : ℂ → ℝ} {K J B : Set ℂ}

theorem isGeneralizedGlobalMinimizer_iff :
    IsGeneralizedGlobalMinimizer u K ↔
      IsMSAdmissible u K ∧
        ∀ B : Set ℂ, IsOpen B → Bornology.IsBounded B →
          ∀ v J, IsMSAdmissible v J → AgreesOutsideCompactIn u K v J B →
            (∀ x ∈ Bᶜ \ K, ∀ y ∈ Bᶜ \ K,
              connectedComponentIn Jᶜ x = connectedComponentIn Jᶜ y →
              connectedComponentIn Kᶜ x = connectedComponentIn Kᶜ y) →
            mumfordShahEnergy u K B ≤ mumfordShahEnergy v J B := Iff.rfl

/-- Every generalized global minimizer is Mumford–Shah admissible. -/
theorem IsGeneralizedGlobalMinimizer.isMSAdmissible (h : IsGeneralizedGlobalMinimizer u K) :
    IsMSAdmissible u K := h.1

/-- The crack set of any generalized global minimizer is closed. -/
theorem IsGeneralizedGlobalMinimizer.isClosed (h : IsGeneralizedGlobalMinimizer u K) :
    IsClosed K := h.1.isClosed

/-- Every generalized global minimizer belongs to `W^{1,2}_loc(ℂ \ K)`. -/
theorem IsGeneralizedGlobalMinimizer.memWkpLoc (h : IsGeneralizedGlobalMinimizer u K) :
    TauCeti.MemWkpLoc 2 Kᶜ 1 u := h.1.memWkpLoc

/-- Energy comparison inequality for a generalized global minimizer against any
separation-preserving admissible compact perturbation in a bounded open set `B`. -/
theorem IsGeneralizedGlobalMinimizer.energy_le (h : IsGeneralizedGlobalMinimizer u K)
    (hBo : IsOpen B) (hBb : Bornology.IsBounded B) (hvJ : IsMSAdmissible v J)
    (hagree : AgreesOutsideCompactIn u K v J B)
    (hsep : ∀ x ∈ Bᶜ \ K, ∀ y ∈ Bᶜ \ K,
      connectedComponentIn Jᶜ x = connectedComponentIn Jᶜ y →
      connectedComponentIn Kᶜ x = connectedComponentIn Kᶜ y) :
    mumfordShahEnergy u K B ≤ mumfordShahEnergy v J B := h.2 B hBo hBb v J hvJ hagree hsep

/-- Every absolute global minimizer is a generalized global minimizer. -/
theorem IsAbsoluteGlobalMinimizer.isGeneralizedGlobalMinimizer
    (h : IsAbsoluteGlobalMinimizer u K) : IsGeneralizedGlobalMinimizer u K :=
  isGeneralizedGlobalMinimizer_iff.2
    ⟨h.isMSAdmissible, fun _ hBo hBb _ _ hvJ hagree _ ↦ h.energy_le hBo hBb hvJ hagree⟩

/-- Every constant function with empty crack set is a generalized global minimizer. -/
@[simp] theorem isGeneralizedGlobalMinimizer_const_empty (c : ℝ) :
    IsGeneralizedGlobalMinimizer (fun _ ↦ c) ∅ :=
  (isAbsoluteGlobalMinimizer_const_empty c).isGeneralizedGlobalMinimizer

/-- If `Kᶜ` is preconnected, then every generalized global minimizer `(u, K)` is automatically an
absolute global minimizer, since the topological separation condition holds vacuously. -/
theorem IsGeneralizedGlobalMinimizer.isAbsoluteGlobalMinimizer_of_isPreconnected_compl
    (h : IsGeneralizedGlobalMinimizer u K) (hconn : IsPreconnected Kᶜ) :
    IsAbsoluteGlobalMinimizer u K :=
  isAbsoluteGlobalMinimizer_iff.2 ⟨h.isMSAdmissible, fun _ hBo hBb _ _ hvJ hagree ↦
    h.energy_le hBo hBb hvJ hagree fun _ hx _ hy _ ↦ by
      rw [hconn.connectedComponentIn hx.2, hconn.connectedComponentIn hy.2]⟩

/-- Almost-everywhere modification on `Kᶜ` preserves generalized global minimizers. -/
theorem IsGeneralizedGlobalMinimizer.congr_ae (h : IsGeneralizedGlobalMinimizer u K)
    (huv : u =ᵐ[volume.restrict Kᶜ] v) : IsGeneralizedGlobalMinimizer v K := by
  refine isGeneralizedGlobalMinimizer_iff.2
    ⟨h.isMSAdmissible.congr_ae huv, fun B hBo hBb w J hwJ hagree hsep ↦ ?_⟩
  rw [← mumfordShahEnergy_congr_ae h.isClosed huv]
  obtain ⟨C, hCc, hCB, hJK, hwv⟩ := agreesOutsideCompactIn_iff.1 hagree
  exact h.energy_le hBo hBb hwJ (agreesOutsideCompactIn_iff.2 ⟨C, hCc, hCB, hJK,
    hwv.trans (ae_mono (Measure.restrict_mono (sdiff_subset_compl Cᶜ K) le_rfl) huv.symm)⟩) hsep

/-- Adding a real constant preserves generalized global minimizers. -/
theorem IsGeneralizedGlobalMinimizer.add_const (h : IsGeneralizedGlobalMinimizer u K) (c : ℝ) :
    IsGeneralizedGlobalMinimizer (fun z ↦ u z + c) K := by
  refine isGeneralizedGlobalMinimizer_iff.2
    ⟨h.isMSAdmissible.add_const c, fun B hBo hBb v J hvJ hagree hsep ↦ ?_⟩
  rw [mumfordShahEnergy_add_const h.isClosed c]
  obtain ⟨C, hCc, hCB, hJK, hvu⟩ := agreesOutsideCompactIn_iff.1 hagree
  have hle := h.energy_le hBo hBb (hvJ.add_const (-c))
    (agreesOutsideCompactIn_iff.2 ⟨C, hCc, hCB, hJK, hvu.mono fun _ hz ↦ by linarith⟩) hsep
  rwa [mumfordShahEnergy_add_const hvJ.isClosed (-c)] at hle

/-- Negation preserves generalized global minimizers. -/
theorem IsGeneralizedGlobalMinimizer.neg (h : IsGeneralizedGlobalMinimizer u K) :
    IsGeneralizedGlobalMinimizer (-u) K := by
  refine isGeneralizedGlobalMinimizer_iff.2
    ⟨h.isMSAdmissible.neg, fun B hBo hBb v J hvJ hagree hsep ↦ ?_⟩
  rw [mumfordShahEnergy_neg h.isClosed]
  obtain ⟨C, hCc, hCB, hJK, hvu⟩ := agreesOutsideCompactIn_iff.1 hagree
  have hle := h.energy_le hBo hBb hvJ.neg (agreesOutsideCompactIn_iff.2
    ⟨C, hCc, hCB, hJK, hvu.mono fun _ hz ↦ by simp only [Pi.neg_apply] at hz ⊢; linarith⟩) hsep
  rwa [mumfordShahEnergy_neg hvJ.isClosed] at hle

/-- Multiplying by a sign `σ : ℝ` (`|σ| = 1`) preserves generalized global minimizers. -/
theorem IsGeneralizedGlobalMinimizer.smul_sign (h : IsGeneralizedGlobalMinimizer u K) {σ : ℝ}
    (hσ : |σ| = 1) : IsGeneralizedGlobalMinimizer (fun z ↦ σ * u z) K := by
  rcases eq_or_eq_neg_of_abs_eq hσ with rfl | rfl
  · simpa using h
  · rw [show (fun z ↦ (-1 : ℝ) * u z) = -u from funext fun z ↦ by simp]; exact h.neg

private theorem homeomorph_image_connectedComponentIn (e : ℂ ≃ₜ ℂ) (S : Set ℂ) (x : ℂ) :
    e '' connectedComponentIn (e ⁻¹' S) x = connectedComponentIn S (e x) := by
  by_cases hx : e x ∈ S
  · refine Subset.antisymm ?_ fun y hy ↦ ?_
    · refine ((isPreconnected_connectedComponentIn (F := e ⁻¹' S) (x := x)).image e
        e.continuous.continuousOn).subset_connectedComponentIn
        ⟨x, mem_connectedComponentIn hx, rfl⟩ ?_
      rintro _ ⟨z, hz, rfl⟩; exact connectedComponentIn_subset (e ⁻¹' S) x hz
    · have hsub : e.symm '' connectedComponentIn S (e x) ⊆ connectedComponentIn (e ⁻¹' S) x := by
        refine ((isPreconnected_connectedComponentIn (F := S) (x := e x)).image e.symm
          e.symm.continuous.continuousOn).subset_connectedComponentIn
          ⟨e x, mem_connectedComponentIn hx, e.symm_apply_apply x⟩ ?_
        rintro _ ⟨w, hw, rfl⟩
        change e (e.symm w) ∈ S; rw [e.apply_symm_apply]
        exact connectedComponentIn_subset S (e x) hw
      exact ⟨e.symm y, hsub ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
  · rw [connectedComponentIn_eq_empty (show x ∉ e ⁻¹' S from hx),
      connectedComponentIn_eq_empty hx, image_empty]

private theorem connectedComponentIn_preimage_eq_iff (e : ℂ ≃ₜ ℂ) (S : Set ℂ) (x y : ℂ) :
    connectedComponentIn (e ⁻¹' S) x = connectedComponentIn (e ⁻¹' S) y ↔
      connectedComponentIn S (e x) = connectedComponentIn S (e y) := by
  rw [← homeomorph_image_connectedComponentIn e S x, ← homeomorph_image_connectedComponentIn e S y,
    e.injective.image_injective.eq_iff]

private theorem measurePreserving_affineIsometry (e : ℂ ≃ᵃⁱ[ℝ] ℂ) :
    MeasurePreserving e volume volume := by
  rw [show (e : ℂ → ℂ) = (fun w ↦ w + e 0) ∘ (e.linearIsometryEquiv : ℂ → ℂ) from
    funext fun z ↦ by simpa using e.map_vadd 0 z]
  exact (measurePreserving_add_right volume (e 0)).comp e.linearIsometryEquiv.measurePreserving

private theorem agreesOutsideCompactIn_comp_affineIsometry
    (h : AgreesOutsideCompactIn u K v J B) (e : ℂ ≃ᵃⁱ[ℝ] ℂ) :
    AgreesOutsideCompactIn (u ∘ e) (e ⁻¹' K) (v ∘ e) (e ⁻¹' J) (e ⁻¹' B) := by
  obtain ⟨C, hCc, hCB, hJK, hvu⟩ := agreesOutsideCompactIn_iff.1 h
  refine agreesOutsideCompactIn_iff.2 ⟨e ⁻¹' C, e.toHomeomorph.isCompact_preimage.2 hCc,
    preimage_mono hCB, by rw [← preimage_sdiff, ← preimage_sdiff, hJK], ?_⟩
  rw [show (e ⁻¹' C)ᶜ \ (e ⁻¹' K) = e ⁻¹' (Cᶜ \ K) by rw [← preimage_compl, ← preimage_sdiff]]
  exact ((measurePreserving_affineIsometry e).restrict_preimage_emb
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (Cᶜ \ K)).quasiMeasurePreserving.ae_eq_comp hvu

/-- Precomposition with a planar affine isometry preserves generalized global minimizers. -/
theorem IsGeneralizedGlobalMinimizer.comp_affineIsometryEquiv
    (h : IsGeneralizedGlobalMinimizer u K) (e : ℂ ≃ᵃⁱ[ℝ] ℂ) :
    IsGeneralizedGlobalMinimizer (u ∘ e) (e ⁻¹' K) := by
  refine isGeneralizedGlobalMinimizer_iff.2
    ⟨h.isMSAdmissible.comp_affineIsometryEquiv e, fun B hBo hBb v J hvJ hagree hsep ↦ ?_⟩
  have hpre : e.symm ⁻¹' B = e '' B := by
    ext w; simp only [mem_preimage, mem_image]
    exact ⟨fun hw ↦ ⟨e.symm w, hw, e.apply_symm_apply w⟩,
      fun ⟨x, hx, hxw⟩ ↦ by rw [← hxw, e.symm_apply_apply]; exact hx⟩
  have hagree' : AgreesOutsideCompactIn u K (v ∘ e.symm) (e.symm ⁻¹' J) (e '' B) := by
    have h1 := agreesOutsideCompactIn_comp_affineIsometry hagree e.symm
    have he1 : (u ∘ e) ∘ e.symm = u := funext fun w ↦ by simp
    have he2 : e.symm ⁻¹' (e ⁻¹' K) = K := by ext w; simp
    rwa [he1, he2, hpre] at h1
  have hsep' : ∀ x' ∈ (e '' B)ᶜ \ K, ∀ y' ∈ (e '' B)ᶜ \ K,
      connectedComponentIn (e.symm ⁻¹' J)ᶜ x' = connectedComponentIn (e.symm ⁻¹' J)ᶜ y' →
      connectedComponentIn Kᶜ x' = connectedComponentIn Kᶜ y' := by
    intro x' hx' y' hy' hJeq
    have hx : e.symm x' ∈ Bᶜ \ (e ⁻¹' K) :=
      ⟨fun hb ↦ hx'.1 ⟨e.symm x', hb, e.apply_symm_apply x'⟩, fun hk ↦ hx'.2 (by simpa using hk)⟩
    have hy : e.symm y' ∈ Bᶜ \ (e ⁻¹' K) :=
      ⟨fun hb ↦ hy'.1 ⟨e.symm y', hb, e.apply_symm_apply y'⟩, fun hk ↦ hy'.2 (by simpa using hk)⟩
    rw [← preimage_compl] at hJeq
    have hKxy := hsep (e.symm x') hx (e.symm y') hy
      ((connectedComponentIn_preimage_eq_iff e.symm.toHomeomorph Jᶜ x' y').mp hJeq)
    rw [← preimage_compl] at hKxy
    simpa using
      (connectedComponentIn_preimage_eq_iff e.toHomeomorph Kᶜ (e.symm x') (e.symm y')).mp hKxy
  have hle := h.energy_le (e.toHomeomorph.isOpenMap B hBo)
    (e.isometry.lipschitzWith.isBounded_image hBb) (hvJ.comp_affineIsometryEquiv e.symm)
    hagree' hsep'
  have hLHS : mumfordShahEnergy (u ∘ e) (e ⁻¹' K) B = mumfordShahEnergy u K (e '' B) := by
    conv_lhs => rw [(e.injective.preimage_image B).symm]
    exact mumfordShahEnergy_comp_affineIsometryEquiv e h.isClosed
  have hRHS : mumfordShahEnergy (v ∘ e.symm) (e.symm ⁻¹' J) (e '' B) =
      mumfordShahEnergy v J B := by
    rw [← hpre, mumfordShahEnergy_comp_affineIsometryEquiv e.symm hvJ.isClosed]
  rw [hLHS, ← hRHS]; exact hle

private noncomputable def unitMulIsometry {ζ : ℂ} (hζ : ‖ζ‖ = 1) : ℂ ≃ᵃⁱ[ℝ] ℂ :=
  LinearIsometryEquiv.toAffineIsometryEquiv
    { toFun := fun z ↦ ζ * z
      invFun := fun w ↦ ζ⁻¹ * w
      left_inv := fun z ↦ by
        have hζ0 : ζ ≠ 0 := fun h ↦ by simp [h] at hζ
        simp [← mul_assoc, inv_mul_cancel₀ hζ0]
      right_inv := fun w ↦ by
        have hζ0 : ζ ≠ 0 := fun h ↦ by simp [h] at hζ
        simp [← mul_assoc, mul_inv_cancel₀ hζ0]
      map_add' := fun z₁ z₂ ↦ mul_add ζ z₁ z₂
      map_smul' := fun r z ↦ by simp [Complex.real_smul, mul_left_comm]
      norm_map' := fun z ↦ by simp [hζ] }

/-- Rotation by a unit complex number `ζ` (`‖ζ‖ = 1`) preserves generalized global minimizers. -/
theorem IsGeneralizedGlobalMinimizer.comp_unitMul (h : IsGeneralizedGlobalMinimizer u K) {ζ : ℂ}
    (hζ : ‖ζ‖ = 1) : IsGeneralizedGlobalMinimizer (fun z ↦ u (ζ * z)) {z | ζ * z ∈ K} :=
  h.comp_affineIsometryEquiv (unitMulIsometry hζ)

end GeneralizedGlobalMinimizer

/-- The complement of the cracktip half-line `cracktipSetᶜ = Complex.slitPlane` is preconnected
(being star-convex with respect to `1`). -/
theorem isPreconnected_cracktipSet_compl : IsPreconnected cracktipSetᶜ := by
  rw [cracktipSet_compl]
  have hseg : ∀ z ∈ Complex.slitPlane, segment ℝ (1 : ℂ) z ⊆ Complex.slitPlane := by
    intro z hz w ⟨a, b, ha, hb, hab, hw⟩; subst hw
    rw [Complex.mem_slitPlane_iff] at hz ⊢
    rcases eq_or_lt_of_le hb with rfl | hbpos
    · simp [show a = 1 by linarith]
    · rcases hz with hre | him
      · left; simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_one]; nlinarith
      · right; simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.one_re, Complex.one_im, mul_zero, zero_mul, add_zero, zero_add]
        exact mul_ne_zero hbpos.ne' him
  rw [Subset.antisymm
    (fun z hz ↦ (convex_segment (1 : ℂ) z).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ 1 z) (hseg z hz) (right_mem_segment ℝ 1 z))
    (connectedComponentIn_subset Complex.slitPlane 1)]
  exact isPreconnected_connectedComponentIn

/-- If the cracktip pair `(cracktipFun, cracktipSet)` is a generalized global minimizer, then it is
an absolute global minimizer. -/
theorem IsGeneralizedGlobalMinimizer.isAbsoluteGlobalMinimizer_cracktip
    (h : IsGeneralizedGlobalMinimizer cracktipFun cracktipSet) :
    IsAbsoluteGlobalMinimizer cracktipFun cracktipSet :=
  h.isAbsoluteGlobalMinimizer_of_isPreconnected_compl isPreconnected_cracktipSet_compl

/-- **Cracktip Symmetry Transport**: if `(uLim, KLim)` is a generalized global minimizer reducing
to `(cracktipFun, cracktipSet)` after rotation `ζ` (`‖ζ‖ = 1`), sign flip `σ` (`|σ| = 1`), and
shift `c₀`, then `(cracktipFun, cracktipSet)` is an absolute global minimizer. -/
theorem isAbsoluteGlobalMinimizer_cracktip_of_generalized_symm {uLim : ℂ → ℝ} {KLim : Set ℂ}
    (hgen : IsGeneralizedGlobalMinimizer uLim KLim) {ζ : ℂ} {c₀ σ : ℝ} (hζ : ‖ζ‖ = 1) (hσ : |σ| = 1)
    (hK : {z : ℂ | ζ * z ∈ KLim} = cracktipSet)
    (hu : (fun z ↦ σ * uLim (ζ * z) + c₀) =ᵐ[volume.restrict cracktipSetᶜ] cracktipFun) :
    IsAbsoluteGlobalMinimizer cracktipFun cracktipSet := by
  have h1 : IsGeneralizedGlobalMinimizer (fun z ↦ uLim (ζ * z)) cracktipSet := by
    simpa [hK] using hgen.comp_unitMul hζ
  exact (((h1.smul_sign hσ).add_const c₀).congr_ae hu).isAbsoluteGlobalMinimizer_cracktip

/-! ### Positive and negative witnesses -/

/-- Positive witness: `1` is a boundary $C^{1,\alpha}$ graph point (`α = 1`) of the unit circle
`Metric.sphere (0 : ℂ) 1` via the graph `φ t = 1 - √(1 - t ^ 2)`. -/
theorem isBoundaryC1AlphaGraphPoint_unitSphere_one :
    IsBoundaryC1AlphaGraphPoint (0 : ℂ) 1 (sphere (0 : ℂ) 1) 1 := by
  let φ : ℝ → ℝ := fun t ↦ 1 - Real.sqrt (1 - t ^ 2)
  have hpos_sq : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), (3 / 4 : ℝ) ≤ 1 - t ^ 2 := fun t ht ↦ by
    nlinarith [ht.1, ht.2]
  have hsqrt_ge : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), (1 / 2 : ℝ) ≤ Real.sqrt (1 - t ^ 2) :=
    fun t ht ↦ by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt (by linarith [hpos_sq t ht])
  have hhasDeriv : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt φ (t / Real.sqrt (1 - t ^ 2)) t := by
    intro t ht
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hsq : HasDerivAt (fun u : ℝ ↦ Real.sqrt (1 - u ^ 2))
        (1 / (2 * Real.sqrt (1 - t ^ 2)) * (-(2 * t))) t :=
      (Real.hasDerivAt_sqrt h1t.ne').comp t (by simpa using (hasDerivAt_pow 2 t).const_sub 1)
    refine (show HasDerivAt φ (-(1 / (2 * Real.sqrt (1 - t ^ 2)) * (-(2 * t)))) t by
      simpa [φ] using hsq.const_sub 1).congr_deriv ?_
    have hsne : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1t).ne'
    field_simp [hsne]
  have hφC1 : ContDiffOn ℝ 1 φ (Icc (-(1 / 2 : ℝ)) (1 / 2)) :=
    contDiffOn_const.sub ((contDiffOn_const.sub (contDiffOn_id.pow 2)).sqrt
      fun t ht ↦ by dsimp only [id]; linarith [hpos_sq t ht])
  have hν : ‖(1 : ℂ) - 0‖⁻¹ • ((1 : ℂ) - 0) = 1 := by simp
  have hγ_eq : ∀ t : ℝ, (1 : ℂ) + t • Complex.I - (φ t) • (1 : ℂ) =
      ((Real.sqrt (1 - t ^ 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I := fun t ↦ by
    apply Complex.ext <;> simp [φ, Complex.real_smul]
  have hexit : ∀ t : ℝ, |t| = 1 / 2 →
      ((Real.sqrt (1 - t ^ 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I ∉ ball (1 : ℂ) (1 / 2) := by
    intro t ht; rw [mem_ball, dist_eq_norm]; push Not
    have him := Complex.abs_im_le_norm
      ((((Real.sqrt (1 - t ^ 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)
    simpa [ht] using him
  refine ⟨⟨by simp, by simp⟩, 1 / 2, by norm_num, 1 / 2, by norm_num, 1, ⟨zero_lt_one, le_rfl⟩,
    8, by norm_num, φ, hφC1, by simp [φ], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(hhasDeriv 0 ⟨by norm_num, by norm_num⟩).deriv]; simp
  · intro s hs t ht
    rw [(hhasDeriv s ⟨by linarith [hs.1], by linarith [hs.2]⟩).deriv,
      (hhasDeriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩).deriv, Real.rpow_one]
    set a : ℝ := Real.sqrt (1 - s ^ 2); set b : ℝ := Real.sqrt (1 - t ^ 2)
    have ha : (1 / 2 : ℝ) ≤ a := hsqrt_ge s hs; have hb : (1 / 2 : ℝ) ≤ b := hsqrt_ge t ht
    have hb1 : b ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
    have ha_pos : 0 < a := by linarith
    have hb_pos : 0 < b := by linarith
    have hab_diff : b - a = (s - t) * (s + t) / (b + a) := by
      have hsq : b ^ 2 - a ^ 2 = (s - t) * (s + t) := by
        rw [Real.sq_sqrt (by linarith [hpos_sq t ht]), Real.sq_sqrt (by linarith [hpos_sq s hs])]
        ring
      have hba : b + a ≠ 0 := by linarith
      field_simp [hba]; linarith
    have hba_abs : |b - a| ≤ |s - t| := by
      have hst : |s + t| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
      rw [hab_diff, abs_div, abs_mul, abs_of_pos (by linarith : 0 < b + a),
        div_le_iff₀ (by linarith : 0 < b + a)]
      calc |s - t| * |s + t| ≤ |s - t| * 1 := by gcongr
        _ ≤ |s - t| * (b + a) := by gcongr; linarith
    have hnum : |s * b - t * a| ≤ 2 * |s - t| := by
      have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ht
      calc |s * b - t * a| = |(s - t) * b + t * (b - a)| := by ring_nf
        _ ≤ |(s - t) * b| + |t * (b - a)| := abs_add_le _ _
        _ = |s - t| * b + |t| * |b - a| := by rw [abs_mul, abs_mul, abs_of_pos hb_pos]
        _ ≤ |s - t| * 1 + (1 / 2) * |s - t| := by gcongr
        _ ≤ 2 * |s - t| := by linarith [abs_nonneg (s - t)]
    rw [show s / a - t / b = (s * b - t * a) / (a * b) by field_simp [ha_pos.ne', hb_pos.ne'],
      abs_div, abs_of_pos (mul_pos ha_pos hb_pos), div_le_iff₀ (mul_pos ha_pos hb_pos)]
    have hab_ge : (1 / 4 : ℝ) ≤ a * b := by nlinarith
    calc |s * b - t * a| ≤ 2 * |s - t| := hnum
      _ = 8 * |s - t| * (1 / 4) := by ring
      _ ≤ 8 * |s - t| * (a * b) := by gcongr
  · dsimp only; rw [hν, mul_one, hγ_eq]; exact hexit (-(1 / 2)) (by norm_num)
  · dsimp only; rw [hν, mul_one, hγ_eq]; exact hexit (1 / 2) (by norm_num)
  · rintro _ ⟨t, ht, rfl⟩
    dsimp only; rw [hν, mul_one, hγ_eq, mem_sphere_iff_norm, sub_zero]
    have hsq : ‖((Real.sqrt (1 - t ^ 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      rw [← sq, ← sq, Real.sq_sqrt (by nlinarith [ht.1, ht.2])]; ring
    nlinarith [norm_nonneg (((Real.sqrt (1 - t ^ 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)]
  · rintro z ⟨hzS, hzB⟩
    rw [mem_sphere_iff_norm, sub_zero] at hzS; rw [mem_ball, dist_eq_norm] at hzB
    have him : |z.im| < 1 / 2 := by
      have h := Complex.abs_im_le_norm (z - 1)
      simp only [Complex.sub_im, Complex.one_im, sub_zero] at h; exact h.trans_lt hzB
    have hre : 0 < z.re := by
      have h := Complex.abs_re_le_norm (z - 1)
      simp only [Complex.sub_re, Complex.one_re] at h; linarith [(abs_lt.mp (h.trans_lt hzB)).1]
    have hnormSq : z.re ^ 2 + z.im ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq z
      rw [hzS, one_pow, Complex.normSq_apply, ← sq, ← sq] at h; exact h
    refine ⟨z.im, abs_lt.mp him, ?_⟩
    dsimp only; rw [hν, mul_one, hγ_eq]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      rw [show 1 - z.im ^ 2 = z.re ^ 2 by linarith, Real.sqrt_sq hre.le]
    · simp

/-- Negative witness: `0` is not a boundary $C^{1,\alpha}$ graph point of the unit segment
`[0, 1] ⊂ ℂ` on the unit circle (being a $C^1$ loose end). -/
theorem not_isBoundaryC1AlphaGraphPoint_origin_unitSegment :
    ¬ IsBoundaryC1AlphaGraphPoint (0 : ℂ) 1 (Complex.ofReal '' Icc (0 : ℝ) 1) 0 :=
  fun h ↦ h.not_isC1LooseEnd isC1LooseEnd_unitSegment_zero

/-- Negative witness: `1 ∈ Metric.sphere 0 1` is not a boundary $C^{1,\alpha}$ graph point of the
unit segment `[0, 1] ⊂ ℂ` on the unit circle (being a $C^1$ loose end). -/
theorem not_isBoundaryC1AlphaGraphPoint_unitSegment_one :
    ¬ IsBoundaryC1AlphaGraphPoint (0 : ℂ) 1 (Complex.ofReal '' Icc (0 : ℝ) 1) 1 :=
  fun h ↦ h.not_isC1LooseEnd isC1LooseEnd_unitSegment_one

/-- Negative witness: `1` is not a $C^1$ triple junction of `Metric.sphere (0 : ℂ) 1`. -/
theorem not_isC1TripleJunction_unitSphere_one : ¬ IsC1TripleJunction (sphere (0 : ℂ) 1) 1 :=
  isBoundaryC1AlphaGraphPoint_unitSphere_one.not_isC1TripleJunction

/-- Negative witness: the zero function with the unit horizontal segment `[0, 1]` as crack set is
not a generalized global minimizer. -/
theorem not_isGeneralizedGlobalMinimizer_zero_unitSegment :
    ¬ IsGeneralizedGlobalMinimizer (fun _ ↦ (0 : ℝ))
      {z : ℂ | z.re ∈ Icc (0 : ℝ) 1 ∧ z.im = 0} := by
  intro hgen
  have hseg : {z : ℂ | z.re ∈ Icc (0 : ℝ) 1 ∧ z.im = 0} = segment ℝ (0 : ℂ) 1 := by
    ext z; simp only [mem_ofPred_eq, mem_Icc, segment_eq_image, mem_image]
    exact ⟨fun ⟨⟨h0, h1⟩, him⟩ ↦ ⟨z.re, ⟨h0, h1⟩,
        Complex.ext (by simp [Complex.real_smul]) (by simp [Complex.real_smul, him])⟩,
      fun ⟨t, ⟨h0, h1⟩, hz⟩ ↦ hz ▸ by simp [Complex.real_smul, h0, h1]⟩
  have hconn : IsPreconnected ({z : ℂ | z.re ∈ Icc (0 : ℝ) 1 ∧ z.im = 0}ᶜ) := by
    rw [hseg, ← Path.range_segment (0 : ℂ) 1]
    exact ((Path.segment (0 : ℂ) 1).isConnected_compl_range_of_injective
      (Path.segment_injective_of_ne zero_ne_one)).isPreconnected
  exact not_isAbsoluteGlobalMinimizer_zero_unitSegment
    (hgen.isAbsoluteGlobalMinimizer_of_isPreconnected_compl hconn)

end MeasureTheory
