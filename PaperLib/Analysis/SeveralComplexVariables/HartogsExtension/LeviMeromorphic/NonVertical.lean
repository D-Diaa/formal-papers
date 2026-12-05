/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.HartogsExtension.Figure
public import PaperLib.Analysis.SeveralComplexVariables.HartogsExtension.LeviMeromorphic.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Measure.Haar.Unique
import PaperLib.Analysis.SeveralComplexVariables.HartogsExtension.LeviMeromorphic.HankelCramer
import PaperLib.Analysis.SeveralComplexVariables.HartogsExtension.LeviMeromorphic.SlicePropagation
import PaperLib.Analysis.SeveralComplexVariables.HartogsExtension.LeviMeromorphic.Weierstrass

/-!
# Non-Vertical Meromorphic Extension on Generalized Hartogs Figures

This module proves the non-vertical meromorphic extension proposition on generalized Hartogs
figures in `ℂ × (ℂ × E)` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **`nonverticalGoodBase`**: the open, dense, connected good base `G_good ⊆ B` of parameters `z'`
   admitting a neighborhood `U` and a thin annulus `{w₁ | ρ - ε < ‖w₁ - c₂‖ < ρ + ε}` disjoint
   from `intrinsicSingularLocus f S₀ H_gen`.
2. **Local zero-locus control and extension
   (`nonvertical_meromorphicExtension_on_generalizedHartogsFigure`)**: `B \ nonverticalGoodBase` is
   locally contained in the zero set of a nonvanishing analytic function, and `f` extends
   meromorphically to `Metric.ball c₂ r₂ ×ˢ nonverticalGoodBase`.

## Main definitions

* `PaperLib.SeveralComplexVariables.nonverticalGoodBase`: the good base `G_good ⊆ B` away from
  the vertical bad locus.

## Main results

* `PaperLib.SeveralComplexVariables.mem_nonverticalGoodBase_iff`,
  `PaperLib.SeveralComplexVariables.nonverticalGoodBase_subset`,
  `PaperLib.SeveralComplexVariables.isOpen_nonverticalGoodBase`: basic properties of
  `nonverticalGoodBase`.
* `PaperLib.SeveralComplexVariables.nonvertical_meromorphicExtension_on_generalizedHartogsFigure`:
  non-vertical meromorphic extension (`prop:levi-mero-nonvertical-extension`).

## References

* E. E. Levi, *Studii sui punti singolari essenziali delle funzioni analitiche di due o più
  variabili complesse*, Ann. Mat. Pura Appl. (3) **17** (1910), 61–87.
* Y.-T. Siu, *Techniques of Extension of Analytic Objects*, Marcel Dekker, 1974.
* R. M. Range, *Holomorphic Functions and Integral Representations in Several Complex Variables*,
  Springer, 1986, `doi:10.1007/978-1-4757-1918-5`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology

namespace PaperLib.SeveralComplexVariables

/-! ### Private Helpers -/

section Helpers

private lemma not_countable_Ioo_real {a b : ℝ} (hab : a < b) : ¬ (Set.Ioo a b).Countable := by
  intro h
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real hab] at h
  exact Cardinal.aleph0_lt_continuum.not_ge h

private lemma isOpen_annulus_prod_helper {E : Type*} [TopologicalSpace E]
    (c₂ : ℂ) (r₁ r₂ : ℝ) {U : Set (ℂ × E)} (hUo : IsOpen U) :
    IsOpen ({w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂} ×ˢ U) :=
  (isOpen_Ioo.preimage (continuous_id.sub continuous_const).norm).prod hUo

private lemma isConnected_annulus_prod_helper {E : Type*} [TopologicalSpace E]
    (c₂ : ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂) {U : Set (ℂ × E)} (hUc : IsConnected U) :
    IsConnected ({w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂} ×ˢ U) := by
  have hAnn_ne : {w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂}.Nonempty := by
    refine ⟨c₂ + (((r₁ + r₂) / 2 : ℝ) : ℂ), ?_⟩
    rw [Set.mem_ofPred_eq, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    exact ⟨by linarith, by linarith⟩
  let φ : ℝ × ℝ → ℂ := fun p ↦ c₂ + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))
  have hφ_cont : Continuous φ :=
    continuous_const.add (Complex.continuous_ofReal.comp continuous_fst |>.mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp continuous_snd))))
  have himg : φ '' (Set.Ioo r₁ r₂ ×ˢ Set.univ) =
      {w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂} := by
    ext w
    simp only [Set.mem_image, Set.mem_prod, Set.mem_Ioo, Set.mem_univ, and_true,
      Set.mem_ofPred_eq, φ]
    constructor
    · rintro ⟨⟨r, θ⟩, hr_mem, rfl⟩
      have hr_pos : 0 < r := hr₁.trans_lt hr_mem.1
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr_mem
    · intro hw
      refine ⟨(‖w - c₂‖, Complex.arg (w - c₂)), hw, ?_⟩
      dsimp only
      rw [mul_comm Complex.I _, Complex.norm_mul_exp_arg_mul_I (w - c₂)]
      abel
  have hAnn_conn : IsConnected {w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂} := by
    rw [← himg]
    exact (((convex_Ioo r₁ r₂).isConnected (Set.nonempty_Ioo.mpr hr)).prod
      isConnected_univ).image φ hφ_cont.continuousOn
  exact hAnn_conn.prod hUc

private lemma measure_image_affine_eq_zero {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W]
    {μ : Measure V} {ν : Measure W} [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (L : V ≃L[ℂ] W) (c : V) {S : Set V} (hS : μ S = 0) :
    ν ((fun z ↦ L z + L c) '' S) = 0 := by
  have himg : (fun z ↦ L z + L c) '' S = (fun w ↦ L.symm w + (- c)) ⁻¹' S := by
    ext w
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa only [map_add, ContinuousLinearEquiv.symm_apply_apply, add_neg_cancel_right] using hz
    · intro hw
      refine ⟨L.symm w + (- c), hw, ?_⟩
      simp only [map_add, map_neg, ContinuousLinearEquiv.apply_symm_apply, neg_add_cancel_right]
  rw [himg]
  exact measure_preimage_affine_eq_zero L.symm (- c) hS

private lemma eqOn_sdiff_of_isOpen_of_interior_eq_empty {V : Type*} [PseudoMetricSpace V]
    {W S T : Set V} {f₁ f₂ : V → ℂ} (hWs : IsOpen (W \ S)) (hT_nd : interior T = ∅)
    (hf₁ : ContinuousOn f₁ (W \ S)) (hf₂ : ContinuousOn f₂ (W \ S))
    (heq : EqOn f₁ f₂ (W \ (S ∪ T))) :
    EqOn f₁ f₂ (W \ S) := by
  have hdense : W \ S ⊆ closure ((W \ S) \ T) :=
    subset_closure_sdiff_of_isOpen_of_interior_eq_empty hWs hT_nd
  have heq' : EqOn f₁ f₂ ((W \ S) \ T) := fun z ⟨⟨hzW, hzS⟩, hzT⟩ ↦
    heq ⟨hzW, fun h ↦ h.elim hzS hzT⟩
  exact heq'.of_subset_closure hf₁ hf₂ Set.sdiff_subset hdense

private lemma isMeromorphicExtOn_inter_domain {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : V → ℂ} {S U₁ U₂ : Set V}
    (hf : Complex.IsMeromorphicExtOn f S U₁) (hU₂ : IsOpen U₂) (hsub : U₂ ⊆ U₁) :
    Complex.IsMeromorphicExtOn f (S ∩ U₂) U₂ := by
  have h1 := hf.mono_domain hU₂ hsub
  refine ⟨h1.1.mono (fun _ hx ↦ ⟨hx.1, fun hs ↦ hx.2 ⟨hs, hx.1⟩⟩), fun p hp ↦ ?_⟩
  obtain ⟨_, r, hr, hball, g, h, hg, hh, hq, heq⟩ := h1.2 p hp
  exact ⟨hp, r, hr, hball, g, h, hg, hh, hq,
    fun z hz ↦ heq z ⟨hz.1, fun hs ↦ hz.2 ⟨hs, hball hz.1⟩⟩⟩

end Helpers

/-! ### Non-Vertical Extension on Generalized Hartogs Figures -/

section NonVerticalExtension

/-- The good base `G_good ⊆ B` of points `z' ∈ B` admitting an open neighborhood `U ⊆ B` and an
annulus `ρ - ε < ‖w₁ - c₂‖ < ρ + ε` (`r₁ < ρ - ε`, `ρ + ε < r₂`) avoiding the intrinsic singular
locus `intrinsicSingularLocus f S₀ (generalizedHartogsFigure c₂ r₁ r₂ B B₀)`. -/
def nonverticalGoodBase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ × (ℂ × E) → ℂ) (S₀ : Set (ℂ × (ℂ × E)))
    (c₂ : ℂ) (r₁ r₂ : ℝ) (B B₀ : Set (ℂ × E)) : Set (ℂ × E) :=
  {z' ∈ B | ∃ ρ ∈ Set.Ioo r₁ r₂, ∃ ε > 0, ∃ U ⊆ B, IsOpen U ∧ z' ∈ U ∧
    r₁ < ρ - ε ∧ ρ + ε < r₂ ∧
    ({w₁ : ℂ | ρ - ε < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < ρ + ε} ×ˢ U) ∩
      intrinsicSingularLocus f S₀ (generalizedHartogsFigure c₂ r₁ r₂ B B₀) = ∅}

/-- Membership characterization of `nonverticalGoodBase`. -/
theorem mem_nonverticalGoodBase_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ × (ℂ × E) → ℂ} {S₀ : Set (ℂ × (ℂ × E))}
    {c₂ : ℂ} {r₁ r₂ : ℝ} {B B₀ : Set (ℂ × E)} {z' : ℂ × E} :
    z' ∈ nonverticalGoodBase f S₀ c₂ r₁ r₂ B B₀ ↔
      z' ∈ B ∧ ∃ ρ ∈ Set.Ioo r₁ r₂, ∃ ε > 0, ∃ U ⊆ B, IsOpen U ∧ z' ∈ U ∧
        r₁ < ρ - ε ∧ ρ + ε < r₂ ∧
        ({w₁ : ℂ | ρ - ε < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < ρ + ε} ×ˢ U) ∩
          intrinsicSingularLocus f S₀ (generalizedHartogsFigure c₂ r₁ r₂ B B₀) = ∅ :=
  Iff.rfl

/-- `nonverticalGoodBase` is a subset of `B`. -/
theorem nonverticalGoodBase_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ × (ℂ × E) → ℂ) (S₀ : Set (ℂ × (ℂ × E)))
    (c₂ : ℂ) (r₁ r₂ : ℝ) (B B₀ : Set (ℂ × E)) :
    nonverticalGoodBase f S₀ c₂ r₁ r₂ B B₀ ⊆ B := fun _ h ↦ h.1

/-- `nonverticalGoodBase` is open. -/
theorem isOpen_nonverticalGoodBase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ × (ℂ × E) → ℂ) (S₀ : Set (ℂ × (ℂ × E)))
    (c₂ : ℂ) (r₁ r₂ : ℝ) (B B₀ : Set (ℂ × E)) :
    IsOpen (nonverticalGoodBase f S₀ c₂ r₁ r₂ B B₀) := by
  rw [isOpen_iff_forall_mem_open]
  intro z' ⟨_, ρ, hρ, ε, hε, U, hUB, hUo, hz'U, h1, h2, hinter⟩
  exact ⟨U, fun z'' hz'' ↦ ⟨hUB hz'', ρ, hρ, ε, hε, U, hUB, hUo, hz'', h1, h2, hinter⟩,
    hUo, hz'U⟩

end NonVerticalExtension

section NonVerticalProof

private structure AnnulusCoverPiece {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ × (ℂ × E) → ℂ) (S₀ : Set (ℂ × (ℂ × E)))
    (c₂ : ℂ) (r₁ r₂ : ℝ) (B B₀ : Set (ℂ × E)) (z'₀ : ℂ × E) (w₁ : ℂ) where
  x : ℂ
  δ : ℝ
  hδ : 0 < δ
  hx : w₁ ∈ Metric.ball x δ
  hball_ann : Metric.ball x (2 * δ) ⊆ {w : ℂ | r₁ < ‖w - c₂‖ ∧ ‖w - c₂‖ < r₂}
  hball_B : Metric.ball z'₀ (2 * δ) ⊆ B
  g : ℂ × (ℂ × E) → ℂ
  h : ℂ × (ℂ × E) → ℂ
  hg : AnalyticOnNhd ℂ g (Metric.ball x (2 * δ) ×ˢ Metric.ball z'₀ (2 * δ))
  hh : AnalyticOnNhd ℂ h (Metric.ball x (2 * δ) ×ˢ Metric.ball z'₀ (2 * δ))
  hq_ne : ∃ q ∈ Metric.ball x (2 * δ) ×ˢ Metric.ball z'₀ (2 * δ), h q ≠ 0
  hSig : intrinsicSingularLocus f S₀ (generalizedHartogsFigure c₂ r₁ r₂ B B₀) ∩
      (Metric.ball x (2 * δ) ×ˢ Metric.ball z'₀ (2 * δ)) ⊆
    {z ∈ Metric.ball x (2 * δ) ×ˢ Metric.ball z'₀ (2 * δ) | h z = 0}

private lemma nonverticalGoodBase_local_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B B₀ : Set (ℂ × E)} {c₂ : ℂ} {r₁ r₂ : ℝ} {S₀ : Set (ℂ × (ℂ × E))} {f : ℂ × (ℂ × E) → ℂ}
    (hBo : IsOpen B) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hS₀_nd : interior S₀ = ∅) (hf : Complex.IsMeromorphicExtOn f S₀
      (generalizedHartogsFigure c₂ r₁ r₂ B B₀)) :
    ∀ z'₀ ∈ B, ∃ δ > 0, Metric.ball z'₀ δ ⊆ B ∧ ∃ φ : ℂ × E → ℂ,
      AnalyticOnNhd ℂ φ (Metric.ball z'₀ δ) ∧
      (∃ q ∈ Metric.ball z'₀ δ, φ q ≠ 0) ∧
      (B \ nonverticalGoodBase f S₀ c₂ r₁ r₂ B B₀) ∩ Metric.ball z'₀ δ ⊆
        {z' ∈ Metric.ball z'₀ δ | φ z' = 0} := by
  classical
  let H_gen := generalizedHartogsFigure c₂ r₁ r₂ B B₀
  let Sig₀ := intrinsicSingularLocus f S₀ H_gen
  intro z'₀ hz'₀
  let r'₁ : ℝ := (2 * r₁ + r₂) / 3
  let r'₂ : ℝ := (r₁ + 2 * r₂) / 3
  have hr₁_r'₁ : r₁ < r'₁ := by dsimp [r'₁]; linarith
  have hr'₁_r'₂ : r'₁ < r'₂ := by dsimp [r'₁, r'₂]; linarith
  have hr'₂_r₂ : r'₂ < r₂ := by dsimp [r'₂]; linarith
  have hr'₁_pos : 0 < r'₁ := hr₁.trans hr₁_r'₁
  let K : Set ℂ := {w₁ : ℂ | r'₁ ≤ ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ ≤ r'₂}
  have hK_closed : IsClosed K := isClosed_Icc.preimage (continuous_id.sub continuous_const).norm
  have hK_sub_cb : K ⊆ Metric.closedBall c₂ r'₂ := fun _ hw ↦
    Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using hw.2)
  have hK_comp : IsCompact K := (isCompact_closedBall c₂ r'₂).of_isClosed_subset hK_closed hK_sub_cb
  have hK_ne : K.Nonempty := by
    refine ⟨c₂ + (((r'₁ + r'₂) / 2 : ℝ) : ℂ), ?_⟩
    rw [Set.mem_ofPred_eq, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    exact ⟨by linarith, by linarith⟩
  have hpiece_ex : ∀ w₁ ∈ K, Nonempty (AnnulusCoverPiece f S₀ c₂ r₁ r₂ B B₀ z'₀ w₁) := by
    intro w₁ hw₁
    have hw₁_ann : r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂ :=
      ⟨hr₁_r'₁.trans_le hw₁.1, hw₁.2.trans_lt hr'₂_r₂⟩
    have hpt_H : (w₁, z'₀) ∈ H_gen :=
      Or.inr ⟨hw₁_ann, hz'₀⟩
    obtain ⟨_, r₀, hr₀, hball_r₀, g, h, hg, hh, hq_ne, heq⟩ := hf.2 (w₁, z'₀) hpt_H
    have h_ann_open : IsOpen {w : ℂ | r₁ < ‖w - c₂‖ ∧ ‖w - c₂‖ < r₂} :=
      isOpen_Ioo.preimage (continuous_id.sub continuous_const).norm
    obtain ⟨r_a, hr_a, hra_sub⟩ := Metric.isOpen_iff.mp h_ann_open w₁ hw₁_ann
    obtain ⟨r_b, hr_b, hrb_sub⟩ := Metric.isOpen_iff.mp hBo z'₀ hz'₀
    let δ : ℝ := min (min r_a r_b) r₀ / 2
    have hδ : 0 < δ := by positivity
    have h2δ_le_ra : 2 * δ ≤ r_a := by
      dsimp [δ]; linarith [min_le_left r_a r_b, min_le_left (min r_a r_b) r₀]
    have h2δ_le_rb : 2 * δ ≤ r_b := by
      dsimp [δ]; linarith [min_le_right r_a r_b, min_le_left (min r_a r_b) r₀]
    have h2δ_le_r0 : 2 * δ ≤ r₀ := by
      dsimp [δ]; linarith [min_le_right (min r_a r_b) r₀]
    have hprod_sub : Metric.ball w₁ (2 * δ) ×ˢ Metric.ball z'₀ (2 * δ) ⊆
        Metric.ball (w₁, z'₀) r₀ := by
      rw [_root_.ball_prod_same]
      exact Metric.ball_subset_ball h2δ_le_r0
    have hsub_H : Metric.ball (w₁, z'₀) (2 * δ) ⊆ H_gen :=
      (Metric.ball_subset_ball h2δ_le_r0).trans hball_r₀
    have hg_2δ : AnalyticOnNhd ℂ g (Metric.ball (w₁, z'₀) (2 * δ)) :=
      hg.mono (Metric.ball_subset_ball h2δ_le_r0)
    have hh_2δ : AnalyticOnNhd ℂ h (Metric.ball (w₁, z'₀) (2 * δ)) :=
      hh.mono (Metric.ball_subset_ball h2δ_le_r0)
    have hq_2δ : ∃ q ∈ Metric.ball (w₁, z'₀) (2 * δ), h q ≠ 0 := by
      rw [← _root_.ball_prod_same]
      have hconn : IsPreconnected (Metric.ball (w₁, z'₀) r₀) := (convex_ball _ _).isPreconnected
      have hWne : (Metric.ball w₁ (2 * δ) ×ˢ Metric.ball z'₀ (2 * δ)).Nonempty :=
        (Metric.nonempty_ball.mpr (mul_pos two_pos hδ)).prod
          (Metric.nonempty_ball.mpr (mul_pos two_pos hδ))
      exact exists_ne_zero_of_isPreconnected hh hconn hq_ne
        (isOpen_ball.prod isOpen_ball) hWne hprod_sub
    have hSig_raw := intrinsicSingularLocus_inter_ball_subset_zeroSet hS₀_nd hsub_H hg_2δ hh_2δ
      hq_2δ (fun z hz ↦ heq z ⟨(Metric.ball_subset_ball h2δ_le_r0) hz.1, hz.2⟩)
    rw [← _root_.ball_prod_same] at hSig_raw hq_2δ hg_2δ hh_2δ
    exact ⟨
      { x := w₁
        δ := δ
        hδ := hδ
        hx := Metric.mem_ball_self hδ
        hball_ann := (Metric.ball_subset_ball h2δ_le_ra).trans hra_sub
        hball_B := (Metric.ball_subset_ball h2δ_le_rb).trans hrb_sub
        g := g
        h := h
        hg := hg_2δ
        hh := hh_2δ
        hq_ne := hq_2δ
        hSig := hSig_raw.1 }⟩
  let hpiece (w₁ : ℂ) (hw₁ : w₁ ∈ K) : AnnulusCoverPiece f S₀ c₂ r₁ r₂ B B₀ z'₀ w₁ :=
    Classical.choice (hpiece_ex w₁ hw₁)
  have hcover : K ⊆ ⋃ (w : K), Metric.ball (hpiece w.1 w.2).x (hpiece w.1 w.2).δ := by
    intro w hw
    exact Set.mem_iUnion.mpr ⟨⟨w, hw⟩, (hpiece w hw).hx⟩
  obtain ⟨s, hs⟩ := hK_comp.elim_finite_subcover
    (fun w : K ↦ Metric.ball (hpiece w.1 w.2).x (hpiece w.1 w.2).δ)
    (fun _ ↦ isOpen_ball) hcover
  have hs_ne : s.Nonempty := by
    obtain ⟨w₀, hw₀⟩ := hK_ne
    have hmem := hs hw₀
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨i, hi, _⟩ := hmem
    exact ⟨i, hi⟩
  have : Nonempty s := hs_ne.to_subtype
  let δ : ℝ := s.inf' hs_ne fun i ↦ (hpiece i.1 i.2).δ
  have hδ : 0 < δ := (Finset.lt_inf'_iff hs_ne).mpr fun i _ ↦ (hpiece i.1 i.2).hδ
  have hδ_le : ∀ i ∈ s, δ ≤ (hpiece i.1 i.2).δ := fun i hi ↦
    Finset.inf'_le (fun j ↦ (hpiece j.1 j.2).δ) hi
  have hΔ'_sub_B : Metric.ball z'₀ δ ⊆ B := by
    obtain ⟨i₀, hi₀⟩ := hs_ne
    refine (Metric.ball_subset_ball ?_).trans (hpiece i₀.1 i₀.2).hball_B
    exact (hδ_le i₀ hi₀).trans (by linarith [(hpiece i₀.1 i₀.2).hδ])
  have hΔ'_sub_piece :
      ∀ i ∈ s, Metric.ball z'₀ δ ⊆ Metric.ball z'₀ (2 * (hpiece i.1 i.2).δ) :=
    fun i hi ↦ Metric.ball_subset_ball ((hδ_le i hi).trans (by linarith [(hpiece i.1 i.2).hδ]))
  have hζ_ex : ∀ i : s, ∃ ζ ∈ Metric.ball (hpiece i.1.1 i.1.2).x (2 * (hpiece i.1.1 i.1.2).δ),
      ∃ q ∈ Metric.ball z'₀ δ, (hpiece i.1.1 i.1.2).h (ζ, q) ≠ 0 := by
    intro i
    let p := hpiece i.1.1 i.1.2
    have hprod_ne : (Metric.ball p.x (2 * p.δ) ×ˢ Metric.ball z'₀ δ).Nonempty :=
      (Metric.nonempty_ball.mpr (mul_pos two_pos p.hδ)).prod (Metric.nonempty_ball.mpr hδ)
    have hprod_sub : Metric.ball p.x (2 * p.δ) ×ˢ Metric.ball z'₀ δ ⊆
        Metric.ball p.x (2 * p.δ) ×ˢ Metric.ball z'₀ (2 * p.δ) :=
      Set.prod_mono Subset.rfl (hΔ'_sub_piece i.1 i.2)
    have hconn : IsPreconnected (Metric.ball p.x (2 * p.δ) ×ˢ Metric.ball z'₀ (2 * p.δ)) :=
      ((convex_ball _ _).prod (convex_ball _ _)).isPreconnected
    obtain ⟨⟨ζ, q⟩, ⟨hζ, hq⟩, hne⟩ := exists_ne_zero_of_isPreconnected p.hh hconn p.hq_ne
      (isOpen_ball.prod isOpen_ball) hprod_ne hprod_sub
    exact ⟨ζ, hζ, q, hq, hne⟩
  choose ζ_star hζ_star q_star hq_star hζ_nz using hζ_ex
  let φ_i : s → ℂ × E → ℂ := fun i z' ↦ (hpiece i.1.1 i.1.2).h (ζ_star i, z')
  have hφ_i_an : ∀ i : s, AnalyticOnNhd ℂ (φ_i i) (Metric.ball z'₀ δ) := by
    intro i z' hz'
    exact ((hpiece i.1.1 i.1.2).hh (ζ_star i, z')
      ⟨hζ_star i, hΔ'_sub_piece i.1 i.2 hz'⟩).comp_of_eq
        (analyticAt_const.prod (analyticAt_id (𝕜 := ℂ) (E := ℂ × E) (z := z'))) rfl
  let φ : ℂ × E → ℂ := fun z' ↦ ∏ i : s, φ_i i z'
  have hφ_an : AnalyticOnNhd ℂ φ (Metric.ball z'₀ δ) := by
    intro z' hz'
    exact Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ hφ_i_an i z' hz'
  have hφ_nz : ∃ q ∈ Metric.ball z'₀ δ, φ q ≠ 0 := by
    refine exists_finset_prod_ne_zero_of_isOpen_isConnected Finset.univ isOpen_ball
      ((convex_ball z'₀ δ).isConnected (Metric.nonempty_ball.mpr hδ))
      (fun i _ ↦ hφ_i_an i) (fun i _ ↦ ⟨q_star i, hq_star i, hζ_nz i⟩)
  refine ⟨δ, hδ, hΔ'_sub_B, φ, hφ_an, hφ_nz, ?_⟩
  rintro z' ⟨⟨hz'_B, hz'_not_good⟩, hz'_Δ'⟩
  refine ⟨hz'_Δ', ?_⟩
  by_contra hφz'_ne
  have hφi_ne : ∀ i : s, φ_i i z' ≠ 0 := by
    intro i hi0
    exact hφz'_ne (Finset.prod_eq_zero (Finset.mem_univ i) hi0)
  let Z_i : s → Set ℂ := fun i ↦
    {w₁ ∈ Metric.ball (hpiece i.1.1 i.1.2).x (2 * (hpiece i.1.1 i.1.2).δ) |
      (hpiece i.1.1 i.1.2).h (w₁, z') = 0}
  have hZ_count : ∀ i : s, (Z_i i).Countable := by
    intro i
    let p := hpiece i.1.1 i.1.2
    have hslice_an : AnalyticOnNhd ℂ (fun w₁ ↦ p.h (w₁, z')) (Metric.ball p.x (2 * p.δ)) := by
      intro w₁ hw₁
      exact (p.hh (w₁, z') ⟨hw₁, hΔ'_sub_piece i.1 i.2 hz'_Δ'⟩).comp_of_eq
        ((analyticAt_id (𝕜 := ℂ) (E := ℂ) (z := w₁)).prod analyticAt_const) rfl
    exact zeroSet_countable hslice_an (convex_ball _ _).isPreconnected
      ⟨ζ_star i, hζ_star i, hφi_ne i⟩
  let R_bad : Set ℝ := (fun w₁ : ℂ ↦ ‖w₁ - c₂‖) '' (⋃ i : s, Z_i i)
  have hR_bad_count : R_bad.Countable := (Set.countable_iUnion hZ_count).image _
  have hρ_ex : ∃ ρ ∈ Set.Ioo r'₁ r'₂, ρ ∉ R_bad := by
    by_contra! hall
    exact not_countable_Ioo_real hr'₁_r'₂ (hR_bad_count.mono hall)
  obtain ⟨ρ, hρ_Ioo, hρ_not_bad⟩ := hρ_ex
  have hpiece_loc : ∀ i : s, ∃ ε_i > 0, ∃ η_i > 0, Metric.ball z' η_i ⊆ Metric.ball z'₀ δ ∧
      ∀ w₁ ∈ Metric.closedBall (hpiece i.1.1 i.1.2).x (hpiece i.1.1 i.1.2).δ,
        abs (‖w₁ - c₂‖ - ρ) < ε_i → ∀ z'' ∈ Metric.ball z' η_i,
          (hpiece i.1.1 i.1.2).h (w₁, z'') ≠ 0 := by
    intro i
    let p := hpiece i.1.1 i.1.2
    let K_i : Set ℂ := Metric.sphere c₂ ρ ∩ Metric.closedBall p.x p.δ
    have hK_i_comp : IsCompact K_i :=
      (isCompact_closedBall p.x p.δ).of_isClosed_subset
        (isClosed_sphere.inter isClosed_closedBall) Set.inter_subset_right
    have hw_open : ∀ w ∈ K_i, ∃ r_w > 0, Metric.ball w r_w ⊆ Metric.ball p.x (2 * p.δ) ∧
        Metric.ball z' r_w ⊆ Metric.ball z'₀ δ ∧
        ∀ q ∈ Metric.ball w r_w ×ˢ Metric.ball z' r_w, p.h q ≠ 0 := by
      intro w hw
      have hw_ball2 : w ∈ Metric.ball p.x (2 * p.δ) :=
        Metric.closedBall_subset_ball (by linarith [p.hδ]) hw.2
      have hne0 : p.h (w, z') ≠ 0 := by
        intro h0
        apply hρ_not_bad
        refine ⟨w, Set.mem_iUnion.mpr ⟨i, hw_ball2, h0⟩, ?_⟩
        simpa only [Metric.mem_sphere, dist_eq_norm] using hw.1
      have hcont : ContinuousAt p.h (w, z') :=
        (p.hh (w, z') ⟨hw_ball2, hΔ'_sub_piece i.1 i.2 hz'_Δ'⟩).continuousAt
      have hev : ∀ᶠ q in 𝓝 (w, z'),
          q ∈ Metric.ball p.x (2 * p.δ) ×ˢ Metric.ball z'₀ δ ∧ p.h q ≠ 0 := by
        have hmem : (w, z') ∈ Metric.ball p.x (2 * p.δ) ×ˢ Metric.ball z'₀ δ :=
          ⟨hw_ball2, hz'_Δ'⟩
        have hopen : IsOpen (Metric.ball p.x (2 * p.δ) ×ˢ Metric.ball z'₀ δ) :=
          isOpen_ball.prod isOpen_ball
        exact Filter.Eventually.and (hopen.mem_nhds hmem) (hcont.eventually_ne hne0)
      obtain ⟨r_w, hr_w, hr_prop⟩ := Metric.mem_nhds_iff.mp hev
      refine ⟨r_w, hr_w, ?_, ?_, ?_⟩
      · intro w₁ hw₁
        have hmem : (w₁, z') ∈ Metric.ball (w, z') r_w := by
          rw [← _root_.ball_prod_same]; exact ⟨hw₁, Metric.mem_ball_self hr_w⟩
        exact (hr_prop hmem).1.1
      · intro z'' hz''
        have hmem : (w, z'') ∈ Metric.ball (w, z') r_w := by
          rw [← _root_.ball_prod_same]; exact ⟨Metric.mem_ball_self hr_w, hz''⟩
        exact (hr_prop hmem).1.2
      · intro q hq
        rw [_root_.ball_prod_same] at hq
        exact (hr_prop hq).2
    choose rad hrad_pos _ hrad_Δ' hrad_ne using hw_open
    have hKi_cov : K_i ⊆ ⋃ w : K_i, Metric.ball w.1 (rad w.1 w.2) := fun w hw ↦
      Set.mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (hrad_pos w hw)⟩
    obtain ⟨t, ht⟩ := hK_i_comp.elim_finite_subcover
      (fun w : K_i ↦ Metric.ball w.1 (rad w.1 w.2)) (fun _ ↦ isOpen_ball) hKi_cov
    let U_i : Set ℂ := ⋃ w ∈ t, Metric.ball w.1 (rad w.1 w.2)
    have hU_i_open : IsOpen U_i := isOpen_biUnion fun _ _ ↦ isOpen_ball
    have hKi_sub_Ui : K_i ⊆ U_i := fun w hw ↦ by
      have h := ht hw
      simp only [U_i, Set.mem_iUnion, exists_prop] at h ⊢
      exact h
    let η_base : ℝ := δ - dist z' z'₀
    have hη_base : 0 < η_base := sub_pos.mpr (Metric.mem_ball.mp hz'_Δ')
    let η_i : ℝ := if hne : t.Nonempty then min η_base (t.inf' hne fun w ↦ rad w.1 w.2)
      else η_base
    have hη_i : 0 < η_i := by
      dsimp only [η_i]
      split_ifs with hne
      · exact lt_min hη_base ((Finset.lt_inf'_iff hne).mpr fun w _ ↦ hrad_pos w.1 w.2)
      · exact hη_base
    have hη_sub : Metric.ball z' η_i ⊆ Metric.ball z'₀ δ := by
      intro z'' hz''
      have hle : η_i ≤ η_base := by
        dsimp only [η_i]
        split_ifs
        · exact min_le_left _ _
        · exact le_rfl
      rw [Metric.mem_ball]
      linarith [dist_triangle z'' z' z'₀, Metric.mem_ball.mp hz'']
    have hUi_ne : ∀ w₁ ∈ U_i, ∀ z'' ∈ Metric.ball z' η_i, p.h (w₁, z'') ≠ 0 := by
      intro w₁ hw₁ z'' hz''
      simp only [U_i, Set.mem_iUnion, exists_prop] at hw₁
      obtain ⟨w, hw_t, hw₁_ball⟩ := hw₁
      have hη_le : η_i ≤ rad w.1 w.2 := by
        dsimp only [η_i]
        split_ifs with hne
        · exact (min_le_right _ _).trans (Finset.inf'_le (fun u ↦ rad u.1 u.2) hw_t)
        · exact absurd ⟨w, hw_t⟩ hne
      exact hrad_ne w.1 w.2 (w₁, z'') ⟨hw₁_ball, Metric.ball_subset_ball hη_le hz''⟩
    let A_i : Set ℂ := Metric.closedBall p.x p.δ \ U_i
    have hAi_comp : IsCompact A_i := (isCompact_closedBall p.x p.δ).diff hU_i_open
    by_cases hAi_ne : A_i.Nonempty
    · have hcont_dist : Continuous (fun w₁ : ℂ ↦ abs (‖w₁ - c₂‖ - ρ)) :=
        ((continuous_id.sub continuous_const).norm.sub continuous_const).abs
      obtain ⟨w_min, hw_min, hmin⟩ := hAi_comp.exists_isMinOn hAi_ne hcont_dist.continuousOn
      have hε_i_pos : 0 < abs (‖w_min - c₂‖ - ρ) := by
        refine abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ hw_min.2 (hKi_sub_Ui ⟨?_, hw_min.1⟩))
        simpa only [Metric.mem_sphere, dist_eq_norm] using heq
      refine ⟨abs (‖w_min - c₂‖ - ρ), hε_i_pos, η_i, hη_i, hη_sub, fun w₁ hw₁ hlt z'' hz'' ↦ ?_⟩
      have hw₁_Ui : w₁ ∈ U_i := by
        by_contra hnot
        exact absurd (hmin ⟨hw₁, hnot⟩) hlt.not_ge
      exact hUi_ne w₁ hw₁_Ui z'' hz''
    · rw [Set.not_nonempty_iff_eq_empty] at hAi_ne
      refine ⟨1, zero_lt_one, η_i, hη_i, hη_sub, fun w₁ hw₁ _ z'' hz'' ↦ ?_⟩
      have hw₁_Ui : w₁ ∈ U_i := by
        by_contra hnot
        have hmem : w₁ ∈ A_i := ⟨hw₁, hnot⟩
        rw [hAi_ne] at hmem
        exact hmem
      exact hUi_ne w₁ hw₁_Ui z'' hz''
  choose ε_i hε_i_pos η_i hη_i_pos _ hprop_i using hpiece_loc
  let ε : ℝ := min (min (ρ - r'₁) (r'₂ - ρ)) (Finset.univ.inf' Finset.univ_nonempty ε_i)
  have hε : 0 < ε := lt_min (lt_min (sub_pos.mpr hρ_Ioo.1) (sub_pos.mpr hρ_Ioo.2))
    ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hε_i_pos i)
  have hε_left : r₁ < ρ - ε := by
    have : ε ≤ ρ - r'₁ := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hε_right : ρ + ε < r₂ := by
    have : ε ≤ r'₂ - ρ := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hε_le_r'₁ : r'₁ ≤ ρ - ε := by
    have : ε ≤ ρ - r'₁ := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hε_le_r'₂ : ρ + ε ≤ r'₂ := by
    have : ε ≤ r'₂ - ρ := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  let η : ℝ := min (δ - dist z' z'₀) (Finset.univ.inf' Finset.univ_nonempty η_i)
  have hη : 0 < η := lt_min (sub_pos.mpr (Metric.mem_ball.mp hz'_Δ'))
    ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hη_i_pos i)
  have hU_sub_Δ' : Metric.ball z' η ⊆ Metric.ball z'₀ δ := by
    intro z'' hz''
    have hη_le : η ≤ δ - dist z' z'₀ := min_le_left _ _
    rw [Metric.mem_ball]
    linarith [dist_triangle z'' z' z'₀, Metric.mem_ball.mp hz'']
  have hU_sub_B : Metric.ball z' η ⊆ B := hU_sub_Δ'.trans hΔ'_sub_B
  apply hz'_not_good
  refine ⟨hz'_B, ρ, ⟨hr₁_r'₁.trans hρ_Ioo.1, hρ_Ioo.2.trans hr'₂_r₂⟩, ε, hε,
    Metric.ball z' η, hU_sub_B, isOpen_ball, Metric.mem_ball_self hη, hε_left, hε_right, ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro ⟨w₁, z''⟩ ⟨⟨hw₁_ann, hz''_U⟩, hz_Sig⟩
  have hw₁_K : w₁ ∈ K := ⟨hε_le_r'₁.trans hw₁_ann.1.le, hw₁_ann.2.le.trans hε_le_r'₂⟩
  have hmem := hs hw₁_K
  simp only [Set.mem_iUnion, exists_prop] at hmem
  obtain ⟨i, hi, hw₁_ball⟩ := hmem
  have hε_le_i : ε ≤ ε_i ⟨i, hi⟩ :=
    (min_le_right _ _).trans (Finset.inf'_le ε_i (Finset.mem_univ ⟨i, hi⟩))
  have hη_le_i : η ≤ η_i ⟨i, hi⟩ :=
    (min_le_right _ _).trans (Finset.inf'_le η_i (Finset.mem_univ ⟨i, hi⟩))
  have habs_lt : abs (‖w₁ - c₂‖ - ρ) < ε_i ⟨i, hi⟩ :=
    (abs_sub_lt_iff.mpr ⟨by linarith [hw₁_ann.2], by linarith [hw₁_ann.1]⟩).trans_le hε_le_i
  have hne0 := hprop_i ⟨i, hi⟩ w₁ (Metric.ball_subset_closedBall hw₁_ball) habs_lt z''
    (Metric.ball_subset_ball hη_le_i hz''_U)
  let p := hpiece i.1 i.2
  have hw₁_2δ : w₁ ∈ Metric.ball p.x (2 * p.δ) :=
    Metric.ball_subset_ball (by linarith [p.hδ]) hw₁_ball
  have hz''_2δ : z'' ∈ Metric.ball z'₀ (2 * p.δ) :=
    hΔ'_sub_piece i hi (hU_sub_Δ' hz''_U)
  exact hne0 (p.hSig ⟨hz_Sig, hw₁_2δ, hz''_2δ⟩).2

end NonVerticalProof


section NonVerticalTheorem

/-- **Meromorphic extension off the vertical bad locus on generalized Hartogs figures
(`prop:levi-mero-nonvertical-extension`)**: let `B ⊆ ℂ × E` be nonempty, open, and connected,
`B₀ ⊆ B` nonempty and open, `0 < r₁ < r₂`, and let `f` be meromorphic on
`generalizedHartogsFigure c₂ r₁ r₂ B B₀` off a relatively closed, nowhere-dense, Haar-null
locus `S₀`. Putting `G_good := nonverticalGoodBase f S₀ c₂ r₁ r₂ B B₀` and `ℰ := B \ G_good`:
1. `G_good` is open (`ℰ` is relatively closed in `B`), `ℰ` is locally contained in analytic zero
   loci of locally nonvanishing analytic functions on `B`, and `G_good` is nonempty, dense in
   `B`, and connected;
2. there exist a relatively closed, nowhere-dense, Haar-null set `S' ⊆ Metric.ball c₂ r₂ ×ˢ G_good`
   and a function `f_ext` meromorphic on `Metric.ball c₂ r₂ ×ˢ G_good` off `S'` agreeing with
   `f` on `(generalizedHartogsFigure c₂ r₁ r₂ B B₀ ∩ (Metric.ball c₂ r₂ ×ˢ G_good)) \ (S' ∪ S₀)`. -/
theorem nonvertical_meromorphicExtension_on_generalizedHartogsFigure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace (ℂ × (ℂ × E))] [BorelSpace (ℂ × (ℂ × E))]
    {μ : Measure (ℂ × (ℂ × E))} [μ.IsAddHaarMeasure]
    {B B₀ : Set (ℂ × E)} {c₂ : ℂ} {r₁ r₂ : ℝ} {S₀ : Set (ℂ × (ℂ × E))} {f : ℂ × (ℂ × E) → ℂ}
    (hBo : IsOpen B) (hBne : B.Nonempty) (hBc : IsPreconnected B)
    (hB₀o : IsOpen B₀) (hB₀ne : B₀.Nonempty) (hB₀B : B₀ ⊆ B)
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (_hS₀_sub : S₀ ⊆ generalizedHartogsFigure c₂ r₁ r₂ B B₀)
    (hS₀_closed : IsOpen (generalizedHartogsFigure c₂ r₁ r₂ B B₀ \ S₀))
    (hS₀_nd : interior S₀ = ∅) (hS₀_null : μ S₀ = 0)
    (hf : Complex.IsMeromorphicExtOn f S₀ (generalizedHartogsFigure c₂ r₁ r₂ B B₀)) :
    let G_good := nonverticalGoodBase f S₀ c₂ r₁ r₂ B B₀
    IsOpen G_good ∧
      (∀ z'₀ ∈ B, ∃ δ > 0, Metric.ball z'₀ δ ⊆ B ∧ ∃ φ : ℂ × E → ℂ,
        AnalyticOnNhd ℂ φ (Metric.ball z'₀ δ) ∧ (∃ q ∈ Metric.ball z'₀ δ, φ q ≠ 0) ∧
        (B \ G_good) ∩ Metric.ball z'₀ δ ⊆ {z' ∈ Metric.ball z'₀ δ | φ z' = 0}) ∧
      G_good.Nonempty ∧
      B ⊆ closure G_good ∧
      IsConnected G_good ∧
      ∃ (S' : Set (ℂ × (ℂ × E))) (f_ext : ℂ × (ℂ × E) → ℂ),
        S' ⊆ Metric.ball c₂ r₂ ×ˢ G_good ∧
        IsOpen ((Metric.ball c₂ r₂ ×ˢ G_good) \ S') ∧
        interior S' = ∅ ∧
        μ S' = 0 ∧
        Complex.IsMeromorphicExtOn f_ext S' (Metric.ball c₂ r₂ ×ˢ G_good) ∧
        EqOn f_ext f
          ((generalizedHartogsFigure c₂ r₁ r₂ B B₀ ∩ (Metric.ball c₂ r₂ ×ˢ G_good)) \
            (S' ∪ S₀)) := by
  classical
  let H_gen := generalizedHartogsFigure c₂ r₁ r₂ B B₀
  let Sig₀ := intrinsicSingularLocus f S₀ H_gen
  let f_reg := regularize f S₀ H_gen
  let G_good := nonverticalGoodBase f S₀ c₂ r₁ r₂ B B₀
  have hG_sub : G_good ⊆ B := nonverticalGoodBase_subset f S₀ c₂ r₁ r₂ B B₀
  have hG_open : IsOpen G_good := isOpen_nonverticalGoodBase f S₀ c₂ r₁ r₂ B B₀
  have hE_closed : IsOpen (B \ (B \ G_good)) := by
    have heq : B \ (B \ G_good) = G_good := by
      ext z'; simp only [Set.mem_sdiff, not_and, not_not]
      exact ⟨fun ⟨h1, h2⟩ ↦ h2 h1, fun h ↦ ⟨hG_sub h, fun _ ↦ h⟩⟩
    rwa [heq]
  have hE_loc := nonverticalGoodBase_local_zero hBo hr₁ hr₁₂ hS₀_nd hf
  obtain ⟨hG_ne_raw, _, hG_dense_raw, hG_path_raw⟩ := isPathConnected_sdiff_of_local_analytic_zero
    hBo ⟨hBne, hBc⟩ Set.sdiff_subset hE_closed hE_loc
  have hBG_eq : B \ (B \ G_good) = G_good := by
    ext z'; simp only [Set.mem_sdiff, not_and, not_not]
    exact ⟨fun ⟨h1, h2⟩ ↦ h2 h1, fun h ↦ ⟨hG_sub h, fun _ ↦ h⟩⟩
  rw [hBG_eq] at hG_ne_raw hG_dense_raw hG_path_raw
  have hG_conn : IsConnected G_good := hG_path_raw.isConnected
  have hSig₀_closed : IsOpen (H_gen \ Sig₀) := isOpen_sdiff_intrinsicSingularLocus f S₀ H_gen
  have hSig₀_nd : interior Sig₀ = ∅ := interior_intrinsicSingularLocus hf hS₀_closed hS₀_nd
  have hSig₀_null : μ Sig₀ = 0 := measure_intrinsicSingularLocus hf hS₀_closed hS₀_null
  have hfreg_mero : Complex.IsMeromorphicExtOn f_reg Sig₀ H_gen :=
    isMeromorphicExtOn_regularize hf hS₀_nd
  have hfreg_eq : EqOn f_reg f (H_gen \ S₀) := regularize_eqOn_sdiff hf hS₀_closed hS₀_nd
  let GoodOpen (U : Set (ℂ × E)) : Prop :=
    U ⊆ G_good ∧ IsOpen U ∧
      ∃ (S_U : Set (ℂ × (ℂ × E))) (f_U : ℂ × (ℂ × E) → ℂ),
        S_U ⊆ Metric.ball c₂ r₂ ×ˢ U ∧
        IsOpen ((Metric.ball c₂ r₂ ×ˢ U) \ S_U) ∧
        interior S_U = ∅ ∧
        μ S_U = 0 ∧
        Complex.IsMeromorphicExtOn f_U S_U (Metric.ball c₂ r₂ ×ˢ U) ∧
        EqOn f_U f_reg
          (({w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂} ×ˢ U) \ (S_U ∪ Sig₀))
  have hGood_compat : ∀ {U₁ U₂ : Set (ℂ × E)} {S₁ S₂ : Set (ℂ × (ℂ × E))} {f₁ f₂ : ℂ × (ℂ × E) → ℂ},
      U₁ ⊆ G_good → IsOpen U₁ → S₁ ⊆ Metric.ball c₂ r₂ ×ˢ U₁ →
      IsOpen ((Metric.ball c₂ r₂ ×ˢ U₁) \ S₁) → interior S₁ = ∅ →
      Complex.IsMeromorphicExtOn f₁ S₁ (Metric.ball c₂ r₂ ×ˢ U₁) →
      EqOn f₁ f_reg (({w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂} ×ˢ U₁) \ (S₁ ∪ Sig₀)) →
      U₂ ⊆ G_good → IsOpen U₂ → S₂ ⊆ Metric.ball c₂ r₂ ×ˢ U₂ →
      IsOpen ((Metric.ball c₂ r₂ ×ˢ U₂) \ S₂) → interior S₂ = ∅ →
      Complex.IsMeromorphicExtOn f₂ S₂ (Metric.ball c₂ r₂ ×ˢ U₂) →
      EqOn f₂ f_reg (({w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂} ×ˢ U₂) \ (S₂ ∪ Sig₀)) →
      EqOn f₁ f₂ ((Metric.ball c₂ r₂ ×ˢ (U₁ ∩ U₂)) \ (S₁ ∪ S₂)) := by
    intro U₁ U₂ S₁ S₂ f₁ f₂ _ hU₁o hS₁_sub hS₁_closed hS₁_nd hf₁ heq₁ _ hU₂o hS₂_sub hS₂_closed
      hS₂_nd hf₂ heq₂ z hz
    let C := connectedComponentIn (U₁ ∩ U₂) z.2
    have hCo : IsOpen C := (hU₁o.inter hU₂o).connectedComponentIn
    have hCc : IsPreconnected C := isPreconnected_connectedComponentIn
    have hzC : z.2 ∈ C := mem_connectedComponentIn hz.1.2
    have hC_sub : C ⊆ U₁ ∩ U₂ := connectedComponentIn_subset (U₁ ∩ U₂) z.2
    let D := Metric.ball c₂ r₂ ×ˢ C
    let S₁D := S₁ ∩ D
    let S₂D := S₂ ∩ D
    have hD_open : IsOpen D := isOpen_ball.prod hCo
    have hD_conn : IsPreconnected D := (convex_ball c₂ r₂).isPreconnected.prod hCc
    have hS₁D_closed : IsOpen (D \ S₁D) := by
      have h_eq : D \ S₁D = D ∩ ((Metric.ball c₂ r₂ ×ˢ U₁) \ S₁) := by
        ext q
        simp only [S₁D, D, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_prod]
        exact ⟨fun ⟨⟨hq1, hq2⟩, hnot⟩ ↦
            ⟨⟨hq1, hq2⟩, ⟨hq1, (hC_sub hq2).1⟩, fun hs ↦ hnot ⟨hs, hq1, hq2⟩⟩,
          fun ⟨hqD, _, hns⟩ ↦ ⟨hqD, fun hs ↦ hns hs.1⟩⟩
      rw [h_eq]; exact hD_open.inter hS₁_closed
    have hS₂D_closed : IsOpen (D \ S₂D) := by
      have h_eq : D \ S₂D = D ∩ ((Metric.ball c₂ r₂ ×ˢ U₂) \ S₂) := by
        ext q
        simp only [S₂D, D, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_prod]
        exact ⟨fun ⟨⟨hq1, hq2⟩, hnot⟩ ↦
            ⟨⟨hq1, hq2⟩, ⟨hq1, (hC_sub hq2).2⟩, fun hs ↦ hnot ⟨hs, hq1, hq2⟩⟩,
          fun ⟨hqD, _, hns⟩ ↦ ⟨hqD, fun hs ↦ hns hs.1⟩⟩
      rw [h_eq]; exact hD_open.inter hS₂_closed
    have hS₁D_nd : interior S₁D = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      hS₁_nd.subset (interior_mono Set.inter_subset_left hx) |>.elim
    have hS₂D_nd : interior S₂D = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      hS₂_nd.subset (interior_mono Set.inter_subset_left hx) |>.elim
    have hf₁D : Complex.IsMeromorphicExtOn f₁ S₁D D :=
      isMeromorphicExtOn_inter_domain hf₁ hD_open
        (Set.prod_mono Subset.rfl (hC_sub.trans Set.inter_subset_left))
    have hf₂D : Complex.IsMeromorphicExtOn f₂ S₂D D :=
      isMeromorphicExtOn_inter_domain hf₂ hD_open
        (Set.prod_mono Subset.rfl (hC_sub.trans Set.inter_subset_right))
    let W := {w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂} ×ˢ C
    have hWo : IsOpen W := isOpen_annulus_prod_helper c₂ r₁ r₂ hCo
    have hWne : W.Nonempty := by
      refine ⟨(c₂ + (((r₁ + r₂) / 2 : ℝ) : ℂ), z.2), ?_, hzC⟩
      rw [Set.mem_ofPred_eq, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      exact ⟨by linarith, by linarith⟩
    have hWD : W ⊆ D := by
      rintro ⟨w₁, z'⟩ ⟨hw₁, hz'⟩
      refine ⟨?_, hz'⟩
      rw [Metric.mem_ball, dist_eq_norm]
      exact hw₁.2
    have hS₁₂_open : IsOpen (W \ (S₁D ∪ S₂D)) := by
      have heq : W \ (S₁D ∪ S₂D) = W ∩ ((D \ S₁D) ∩ (D \ S₂D)) := by
        ext q
        simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff, not_or]
        exact ⟨fun ⟨hqW, h1, h2⟩ ↦ ⟨hqW, ⟨hWD hqW, h1⟩, ⟨hWD hqW, h2⟩⟩,
          fun ⟨hqW, ⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨hqW, h1, h2⟩⟩
      rw [heq]; exact hWo.inter (hS₁D_closed.inter hS₂D_closed)
    have heq_W_dense : EqOn f₁ f₂ (W \ ((S₁D ∪ S₂D) ∪ Sig₀)) := by
      intro q ⟨hqW, hq_not⟩
      have hq₁ : q ∈ ({w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂} ×ˢ U₁) \ (S₁ ∪ Sig₀) :=
        ⟨⟨hqW.1, (hC_sub hqW.2).1⟩,
          fun h ↦ hq_not (h.elim (fun h1 ↦ Or.inl (Or.inl ⟨h1, hWD hqW⟩)) Or.inr)⟩
      have hq₂ : q ∈ ({w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂} ×ˢ U₂) \ (S₂ ∪ Sig₀) :=
        ⟨⟨hqW.1, (hC_sub hqW.2).2⟩,
          fun h ↦ hq_not (h.elim (fun h2 ↦ Or.inl (Or.inr ⟨h2, hWD hqW⟩)) Or.inr)⟩
      exact (heq₁ hq₁).trans (heq₂ hq₂).symm
    have heq_W : EqOn f₁ f₂ (W \ (S₁D ∪ S₂D)) := by
      refine eqOn_sdiff_of_isOpen_of_interior_eq_empty hS₁₂_open hSig₀_nd ?_ ?_ heq_W_dense
      · exact hf₁D.analyticOnNhd.continuousOn.mono fun q ⟨hqW, hnot⟩ ↦
          ⟨hWD hqW, fun h ↦ hnot (Or.inl h)⟩
      · exact hf₂D.analyticOnNhd.continuousOn.mono fun q ⟨hqW, hnot⟩ ↦
          ⟨hWD hqW, fun h ↦ hnot (Or.inr h)⟩
    have heq_D := eqOn_of_isMeromorphicExtOn_of_isConnected hD_conn Set.inter_subset_right
      hS₁D_closed hS₁D_nd Set.inter_subset_right hS₂D_closed hS₂D_nd hf₁D hf₂D
      hWo hWne hWD heq_W
    exact heq_D ⟨⟨hz.1.1, hzC⟩, fun h ↦ hz.2 (h.elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.1))⟩
  have hB₀G_good : GoodOpen (B₀ ∩ G_good) := by
    refine ⟨Set.inter_subset_right, hB₀o.inter hG_open, Sig₀ ∩ (Metric.ball c₂ r₂ ×ˢ (B₀ ∩ G_good)),
      f_reg, Set.inter_subset_right, ?_, ?_, ?_, ?_, ?_⟩
    · have heq : (Metric.ball c₂ r₂ ×ˢ (B₀ ∩ G_good)) \
          (Sig₀ ∩ (Metric.ball c₂ r₂ ×ˢ (B₀ ∩ G_good))) =
          (Metric.ball c₂ r₂ ×ˢ (B₀ ∩ G_good)) ∩ (H_gen \ Sig₀) := by
        ext q
        simp only [Set.mem_sdiff, Set.mem_inter_iff]
        exact ⟨fun ⟨hq, hn⟩ ↦ ⟨hq, Or.inl ⟨hq.1, hq.2.1⟩, fun hs ↦ hn ⟨hs, hq⟩⟩,
          fun ⟨hq, _, hn⟩ ↦ ⟨hq, fun hs ↦ hn hs.1⟩⟩
      rw [heq]
      exact (isOpen_ball.prod (hB₀o.inter hG_open)).inter hSig₀_closed
    · rw [Set.eq_empty_iff_forall_notMem]
      intro q hq
      have h0 : q ∈ interior Sig₀ := interior_mono Set.inter_subset_left hq
      rwa [hSig₀_nd] at h0
    · exact measure_mono_null Set.inter_subset_left hSig₀_null
    · exact isMeromorphicExtOn_inter_domain hfreg_mero (isOpen_ball.prod (hB₀o.inter hG_open))
        fun q hq ↦ Or.inl ⟨hq.1, hq.2.1⟩
    · intro q ⟨hq, hn⟩
      rfl
  let ι := {U : Set (ℂ × E) // GoodOpen U}
  have hFamUo : ∀ α : ι, IsOpen α.1 := fun α ↦ α.2.2.1
  let S_fam : ι → Set (ℂ × (ℂ × E)) := fun α ↦ α.2.2.2.choose
  let f_fam : ι → ℂ × (ℂ × E) → ℂ := fun α ↦ α.2.2.2.choose_spec.choose
  have hS_fam_prop : ∀ α : ι,
      S_fam α ⊆ Metric.ball c₂ r₂ ×ˢ α.1 ∧
      IsOpen ((Metric.ball c₂ r₂ ×ˢ α.1) \ S_fam α) ∧
      interior (S_fam α) = ∅ ∧
      μ (S_fam α) = 0 ∧
      Complex.IsMeromorphicExtOn (f_fam α) (S_fam α) (Metric.ball c₂ r₂ ×ˢ α.1) ∧
      EqOn (f_fam α) f_reg
        (({w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂} ×ˢ α.1) \ (S_fam α ∪ Sig₀)) :=
    fun α ↦ α.2.2.2.choose_spec.choose_spec
  let Ω : Set (ℂ × E) := ⋃ α : ι, α.1
  have hΩ_sub : Ω ⊆ G_good := Set.iUnion_subset fun α ↦ α.2.1
  have hΩ_open : IsOpen Ω := isOpen_iUnion hFamUo
  have hProd_iUnion : (⋃ α : ι, Metric.ball c₂ r₂ ×ˢ α.1) = Metric.ball c₂ r₂ ×ˢ Ω := by
    ext q
    simp only [Set.mem_iUnion, Set.mem_prod, Ω]
    exact ⟨fun ⟨α, h1, h2⟩ ↦ ⟨h1, α, h2⟩, fun ⟨h1, α, h2⟩ ↦ ⟨α, h1, h2⟩⟩
  have hcompat_fam : ∀ α β : ι,
      EqOn (f_fam α) (f_fam β)
        (((Metric.ball c₂ r₂ ×ˢ α.1) ∩ (Metric.ball c₂ r₂ ×ˢ β.1)) \ (S_fam α ∪ S_fam β)) := by
    intro α β z hz
    have h_inter : (Metric.ball c₂ r₂ ×ˢ α.1) ∩ (Metric.ball c₂ r₂ ×ˢ β.1) =
        Metric.ball c₂ r₂ ×ˢ (α.1 ∩ β.1) := by
      ext q; simp only [Set.mem_inter_iff, Set.mem_prod]; tauto
    rw [h_inter] at hz
    exact hGood_compat α.2.1 α.2.2.1 (hS_fam_prop α).1 (hS_fam_prop α).2.1
      (hS_fam_prop α).2.2.1 (hS_fam_prop α).2.2.2.2.1 (hS_fam_prop α).2.2.2.2.2
      β.2.1 β.2.2.1 (hS_fam_prop β).1 (hS_fam_prop β).2.1
      (hS_fam_prop β).2.2.1 (hS_fam_prop β).2.2.2.2.1 (hS_fam_prop β).2.2.2.2.2 hz
  obtain ⟨S_Ω_raw, f_Ω, hS_Ω_sub_raw, hS_Ω_closed_raw, hS_Ω_nd, hS_Ω_null, hf_Ω_raw,
      hS_Ω_inter, hf_Ω_eq⟩ :=
    exists_isMeromorphicExtOn_iUnion_of_compatible
      (fun α : ι ↦ isOpen_ball.prod (hFamUo α))
      (fun α ↦ (hS_fam_prop α).1) (fun α ↦ (hS_fam_prop α).2.1)
      (fun α ↦ (hS_fam_prop α).2.2.1) (fun α ↦ (hS_fam_prop α).2.2.2.1)
      (fun α ↦ (hS_fam_prop α).2.2.2.2.1) hcompat_fam
  rw [hProd_iUnion] at hS_Ω_sub_raw hS_Ω_closed_raw hf_Ω_raw
  have hΩ_ann_eq : EqOn f_Ω f_reg
      (({w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂} ×ˢ Ω) \ (S_Ω_raw ∪ Sig₀)) := by
    intro q ⟨⟨hq_ann, hq_Ω⟩, hq_not⟩
    simp only [Ω, Set.mem_iUnion] at hq_Ω
    obtain ⟨α, hq_α⟩ := hq_Ω
    have hq_Dα : q ∈ Metric.ball c₂ r₂ ×ˢ α.1 :=
      ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact hq_ann.2, hq_α⟩
    have hWα_open : IsOpen (({w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂} ×ˢ α.1) \
        (S_Ω_raw ∪ Sig₀)) := by
      have heq : ({w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂} ×ˢ α.1) \ (S_Ω_raw ∪ Sig₀) =
          ({w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂} ×ˢ α.1) ∩
            ((Metric.ball c₂ r₂ ×ˢ Ω) \ S_Ω_raw) ∩ (H_gen \ Sig₀) := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff, Set.mem_prod, not_or]
        refine ⟨fun ⟨⟨hx1, hx2⟩, hns, hnσ⟩ ↦ ?_,
          fun ⟨⟨⟨hx1, hx2⟩, _, hns⟩, _, hnσ⟩ ↦ ⟨⟨hx1, hx2⟩, hns, hnσ⟩⟩
        refine ⟨⟨⟨hx1, hx2⟩, ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact hx1.2,
          Set.mem_iUnion.mpr ⟨α, hx2⟩⟩, hns⟩, Or.inr ⟨hx1, hG_sub (α.2.1 hx2)⟩, hnσ⟩
      rw [heq]
      exact ((isOpen_annulus_prod_helper c₂ r₁ r₂ (hFamUo α)).inter hS_Ω_closed_raw).inter
        hSig₀_closed
    have hSα_dense : ({w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂} ×ˢ α.1) \ (S_Ω_raw ∪ Sig₀) ⊆
        closure ((({w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂} ×ˢ α.1) \ (S_Ω_raw ∪ Sig₀)) \
          S_fam α) :=
      subset_closure_sdiff_of_isOpen_of_interior_eq_empty hWα_open (hS_fam_prop α).2.2.1
    have hfΩ_cont : ContinuousOn f_Ω
        (({w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂} ×ˢ α.1) \ (S_Ω_raw ∪ Sig₀)) :=
      hf_Ω_raw.analyticOnNhd.continuousOn.mono fun x ⟨⟨hx1, hx2⟩, hn⟩ ↦
        ⟨⟨by rw [Metric.mem_ball, dist_eq_norm]; exact hx1.2, Set.mem_iUnion.mpr ⟨α, hx2⟩⟩,
          fun hs ↦ hn (Or.inl hs)⟩
    have hfreg_cont : ContinuousOn f_reg
        (({w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂} ×ˢ α.1) \ (S_Ω_raw ∪ Sig₀)) :=
      hfreg_mero.analyticOnNhd.continuousOn.mono fun x ⟨⟨hx1, hx2⟩, hn⟩ ↦
        ⟨Or.inr ⟨hx1, hG_sub (α.2.1 hx2)⟩, fun hs ↦ hn (Or.inr hs)⟩
    have heq_sub : EqOn f_Ω f_reg
        ((({w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂} ×ˢ α.1) \ (S_Ω_raw ∪ Sig₀)) \
          S_fam α) := by
      intro x ⟨⟨⟨hx1, hx2⟩, hn⟩, hnsα⟩
      have hxD : x ∈ Metric.ball c₂ r₂ ×ˢ α.1 :=
        ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact hx1.2, hx2⟩
      have h1 := hf_Ω_eq α ⟨hxD, hnsα⟩
      have h2 := (hS_fam_prop α).2.2.2.2.2 ⟨⟨hx1, hx2⟩, fun h ↦ h.elim hnsα fun hs ↦ hn (Or.inr hs)⟩
      exact h1.trans h2
    exact heq_sub.of_subset_closure hfΩ_cont hfreg_cont Set.sdiff_subset hSα_dense
      ⟨⟨hq_ann, hq_α⟩, hq_not⟩
  have hΩ_closed_in_G : G_good ∩ closure Ω ⊆ Ω := by
    rintro z'₀ ⟨hz'_good, hz'_cl⟩
    have hz'_good_mem : z'₀ ∈ G_good := hz'_good
    obtain ⟨_, ρ, _, ε, hε, U_raw, hU_sub_B, hUo_raw, hz'_Uraw, hr₁_eps, hr₂_eps, hinter⟩ :=
      hz'_good
    obtain ⟨r_U, hr_U, hrU_sub⟩ := Metric.isOpen_iff.mp hUo_raw z'₀ hz'_Uraw
    obtain ⟨r_G, hr_G, hrG_sub⟩ := Metric.isOpen_iff.mp hG_open z'₀ hz'_good_mem
    let δ := min r_U r_G
    have hδ : 0 < δ := lt_min hr_U hr_G
    let U : Set (ℂ × E) := Metric.ball z'₀ δ
    have hUo : IsOpen U := isOpen_ball
    have hU_sub_Uraw : U ⊆ U_raw := (Metric.ball_subset_ball (min_le_left _ _)).trans hrU_sub
    have hU_sub_G : U ⊆ G_good := (Metric.ball_subset_ball (min_le_right _ _)).trans hrG_sub
    have hU_sub_B' : U ⊆ B := hU_sub_G.trans hG_sub
    have hUc : IsPreconnected U := (convex_ball z'₀ δ).isPreconnected
    have hUne : U.Nonempty := Metric.nonempty_ball.mpr hδ
    let U₀ : Set (ℂ × E) := U ∩ Ω
    have hU₀o : IsOpen U₀ := hUo.inter hΩ_open
    have hU₀ne : U₀.Nonempty :=
      _root_.mem_closure_iff_nhds.mp hz'_cl U (hUo.mem_nhds (Metric.mem_ball_self hδ))
    let rNeg : ℝ := ρ - ε
    let rPos : ℝ := ρ + ε
    have hrNeg_pos : 0 < rNeg := hr₁.trans hr₁_eps
    have hrNeg_ρ : rNeg < ρ := by dsimp [rNeg]; linarith
    have hρrPos : ρ < rPos := by dsimp [rPos]; linarith
    have hfreg_ann_an : AnalyticOnNhd ℂ f_reg
        ({w₁ : ℂ | rNeg < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < rPos} ×ˢ U) := by
      intro q hq
      refine hfreg_mero.analyticOnNhd q ⟨Or.inr ⟨⟨hr₁_eps.trans hq.1.1, hq.1.2.trans hr₂_eps⟩,
        hU_sub_B' hq.2⟩, fun hSig ↦ ?_⟩
      have hmem : q ∈ ({w₁ : ℂ | rNeg < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < rPos} ×ˢ U_raw) ∩ Sig₀ :=
        ⟨⟨hq.1, hU_sub_Uraw hq.2⟩, hSig⟩
      rwa [hinter] at hmem
    let S₀' : Set (ℂ × (ℂ × E)) := S_Ω_raw ∩ (Metric.ball c₂ r₂ ×ˢ U₀)
    have hS₀'_sub : S₀' ⊆ Metric.ball c₂ r₂ ×ˢ U₀ := Set.inter_subset_right
    have hS₀'_closed : IsOpen ((Metric.ball c₂ r₂ ×ˢ U₀) \ S₀') := by
      have heq : (Metric.ball c₂ r₂ ×ˢ U₀) \ S₀' =
          (Metric.ball c₂ r₂ ×ˢ U₀) ∩ ((Metric.ball c₂ r₂ ×ˢ Ω) \ S_Ω_raw) := by
        ext q
        simp only [S₀', Set.mem_sdiff, Set.mem_inter_iff, Set.mem_prod]
        exact ⟨fun ⟨⟨hq1, hq2⟩, hns⟩ ↦ ⟨⟨hq1, hq2⟩, ⟨hq1, hq2.2⟩, fun hs ↦ hns ⟨hs, hq1, hq2⟩⟩,
          fun ⟨hq, _, hns⟩ ↦ ⟨hq, fun hs ↦ hns hs.1⟩⟩
      rw [heq]; exact (isOpen_ball.prod hU₀o).inter hS_Ω_closed_raw
    have hS₀'_nd : interior S₀' = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun q hq ↦
      hS_Ω_nd.subset (interior_mono Set.inter_subset_left hq) |>.elim
    have hf₀_mero : Complex.IsMeromorphicExtOn f_Ω S₀' (Metric.ball c₂ r₂ ×ˢ U₀) :=
      isMeromorphicExtOn_inter_domain hf_Ω_raw (isOpen_ball.prod hU₀o)
        (Set.prod_mono Subset.rfl Set.inter_subset_right)
    have hf₀_reg_eq : EqOn (regularize f_Ω S₀' (Metric.ball c₂ r₂ ×ˢ U₀)) f_reg
        ({w₁ : ℂ | rNeg < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < rPos} ×ˢ U₀) := by
      refine regularize_eqOn_of_analyticOnNhd hS₀'_nd (fun q hq ↦ ?_)
        (isOpen_annulus_prod_helper c₂ rNeg rPos hU₀o)
        (hfreg_ann_an.mono (Set.prod_mono Subset.rfl Set.inter_subset_left)) ?_
      · exact ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact hq.1.2.trans hr₂_eps, hq.2⟩
      · intro q ⟨⟨hq_ann, hq_U₀⟩, hq_not_S₀'⟩
        have hq_not_SΩ : q ∉ S_Ω_raw := fun h ↦
          hq_not_S₀' ⟨h, by rw [Metric.mem_ball, dist_eq_norm]; exact hq_ann.2.trans hr₂_eps, hq_U₀⟩
        have hq_not_Sig₀ : q ∉ Sig₀ := fun hSig ↦ by
          have hmem : q ∈ ({w₁ : ℂ | rNeg < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < rPos} ×ˢ U_raw) ∩ Sig₀ :=
            ⟨⟨hq_ann, hU_sub_Uraw hq_U₀.1⟩, hSig⟩
          rwa [hinter] at hmem
        exact (hΩ_ann_eq ⟨⟨⟨hr₁_eps.trans hq_ann.1, hq_ann.2.trans hr₂_eps⟩, hq_U₀.2⟩,
          fun h ↦ h.elim hq_not_SΩ hq_not_Sig₀⟩).symm
    have hf₀_reg_ann : AnalyticOnNhd ℂ (regularize f_Ω S₀' (Metric.ball c₂ r₂ ×ˢ U₀))
        ({w₁ : ℂ | rNeg < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < rPos} ×ˢ U₀) :=
      (hfreg_ann_an.mono (Set.prod_mono Subset.rfl Set.inter_subset_left)).congr
        (isOpen_annulus_prod_helper c₂ rNeg rPos hU₀o) hf₀_reg_eq.symm
    obtain ⟨U₁, hU₁_sub_U₀, hU₁o, hU₁ne, k, hmult_reg⟩ :=
      exists_polynomial_multiplier_of_isMeromorphicExtOn hU₀o hU₀ne hrNeg_pos hrNeg_ρ hρrPos
        hr₂_eps hS₀'_sub hS₀'_closed hS₀'_nd hf₀_mero hf₀_reg_ann
    have hmult : ∀ z' ∈ U₁, ∃ Q : Polynomial ℂ, Q ≠ 0 ∧ Q.natDegree ≤ k ∧
        ∃ ψ : ℂ → ℂ, AnalyticOnNhd ℂ ψ (Metric.ball c₂ rPos) ∧
          ∀ w₁, rNeg < ‖w₁ - c₂‖ → ‖w₁ - c₂‖ < rPos → ψ w₁ = Q.eval (w₁ - c₂) * f_reg (w₁, z') := by
      intro z' hz'
      obtain ⟨Q, hQ_ne, hQ_deg, ψ, hψ_an, hψ_eq⟩ := hmult_reg z' hz'
      refine ⟨Q, hQ_ne, hQ_deg, ψ, hψ_an, fun w₁ hw₁1 hw₁2 ↦ ?_⟩
      rw [hψ_eq w₁ hw₁1 hw₁2, hf₀_reg_eq ⟨⟨hw₁1, hw₁2⟩, hU₁_sub_U₀ hz'⟩]
    obtain ⟨P, G_tilde, _, _, _, hZP_closed, hZP_nd, hZP_null, _, hf_tilde_mero, hf_tilde_eq⟩ :=
      hankelCramer_extension_of_annulus hUo hUne hUc hrNeg_pos hrNeg_ρ hρrPos hfreg_ann_an
        (hU₁_sub_U₀.trans Set.inter_subset_left) hU₁o hU₁ne k hmult
    let Z_P := {q ∈ Metric.ball c₂ rPos ×ˢ U | P q = 0}
    let f_tilde := fun q ↦ G_tilde q / P q
    let D₁ := Metric.ball c₂ rPos ×ˢ U
    let D₂ := {w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂} ×ˢ U
    let S₂ := Sig₀ ∩ D₂
    have hD₁o : IsOpen D₁ := isOpen_ball.prod hUo
    have hD₂o : IsOpen D₂ := isOpen_annulus_prod_helper c₂ r₁ r₂ hUo
    have hD₂_sub_H : D₂ ⊆ H_gen := fun q hq ↦ Or.inr ⟨hq.1, hU_sub_B' hq.2⟩
    have hS₂_closed : IsOpen (D₂ \ S₂) := by
      have heq : D₂ \ S₂ = D₂ ∩ (H_gen \ Sig₀) := by
        ext q
        simp only [S₂, Set.mem_sdiff, Set.mem_inter_iff]
        exact ⟨fun ⟨hq, hns⟩ ↦ ⟨hq, hD₂_sub_H hq, fun hs ↦ hns ⟨hs, hq⟩⟩,
          fun ⟨hq, _, hns⟩ ↦ ⟨hq, fun hs ↦ hns hs.1⟩⟩
      rw [heq]; exact hD₂o.inter hSig₀_closed
    have hS₂_nd : interior S₂ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun q hq ↦
      hSig₀_nd.subset (interior_mono Set.inter_subset_left hq) |>.elim
    have hS₂_null : μ S₂ = 0 := measure_mono_null Set.inter_subset_left hSig₀_null
    have hf₂_mero : Complex.IsMeromorphicExtOn f_reg S₂ D₂ :=
      isMeromorphicExtOn_inter_domain hfreg_mero hD₂o hD₂_sub_H
    have hD₁₂_conn : IsPreconnected (D₁ ∩ D₂) := by
      have heq : D₁ ∩ D₂ = {w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < rPos} ×ˢ U := by
        ext ⟨w₁, z'⟩
        simp only [D₁, D₂, Set.mem_inter_iff, Set.mem_prod, Metric.mem_ball, dist_eq_norm,
          Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨hw₁_p, hz'⟩, ⟨hw₁_1, hw₁_2⟩, _⟩; exact ⟨⟨hw₁_1, hw₁_p⟩, hz'⟩
        · rintro ⟨⟨hw₁_1, hw₁_p⟩, hz'⟩
          exact ⟨⟨hw₁_p, hz'⟩, ⟨hw₁_1, hw₁_p.trans hr₂_eps⟩, hz'⟩
      rw [heq]
      exact (isConnected_annulus_prod_helper c₂ hr₁.le (hr₁_eps.trans (hrNeg_ρ.trans hρrPos))
        ⟨hUne, hUc⟩).isPreconnected
    have hcompat_pieces : EqOn f_tilde f_reg ((D₁ ∩ D₂) \ (Z_P ∪ S₂)) := by
      let W := {w₁ : ℂ | rNeg < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < rPos} ×ˢ U
      have hWo : IsOpen W := isOpen_annulus_prod_helper c₂ rNeg rPos hUo
      have hWne : W.Nonempty := (isConnected_annulus_prod_helper c₂ hrNeg_pos.le
        (hrNeg_ρ.trans hρrPos) ⟨hUne, hUc⟩).nonempty
      have hWD : W ⊆ D₁ ∩ D₂ := fun ⟨w₁, z'⟩ ⟨hw₁, hz'⟩ ↦
        ⟨⟨by rw [Metric.mem_ball, dist_eq_norm]; exact hw₁.2, hz'⟩,
          ⟨⟨hr₁_eps.trans hw₁.1, hw₁.2.trans hr₂_eps⟩, hz'⟩⟩
      let Z_P_sub := Z_P ∩ (D₁ ∩ D₂)
      let S₂_sub := S₂ ∩ (D₁ ∩ D₂)
      have hZP_sub_closed : IsOpen ((D₁ ∩ D₂) \ Z_P_sub) := by
        have heq : (D₁ ∩ D₂) \ Z_P_sub = (D₁ ∩ D₂) ∩ (D₁ \ Z_P) := by
          ext q; simp only [Z_P_sub, Set.mem_sdiff, Set.mem_inter_iff]
          exact ⟨fun ⟨hq, hn⟩ ↦ ⟨hq, hq.1, fun hz ↦ hn ⟨hz, hq⟩⟩,
            fun ⟨hq, _, hn⟩ ↦ ⟨hq, fun hz ↦ hn hz.1⟩⟩
        rw [heq]; exact (hD₁o.inter hD₂o).inter hZP_closed
      have hS₂_sub_closed : IsOpen ((D₁ ∩ D₂) \ S₂_sub) := by
        have heq : (D₁ ∩ D₂) \ S₂_sub = (D₁ ∩ D₂) ∩ (D₂ \ S₂) := by
          ext q; simp only [S₂_sub, Set.mem_sdiff, Set.mem_inter_iff]
          exact ⟨fun ⟨hq, hn⟩ ↦ ⟨hq, hq.2, fun hz ↦ hn ⟨hz, hq⟩⟩,
            fun ⟨hq, _, hn⟩ ↦ ⟨hq, fun hz ↦ hn hz.1⟩⟩
        rw [heq]; exact (hD₁o.inter hD₂o).inter hS₂_closed
      have hZP_sub_nd : interior Z_P_sub = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun q hq ↦
        hZP_nd.subset (interior_mono Set.inter_subset_left hq) |>.elim
      have hS₂_sub_nd : interior S₂_sub = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun q hq ↦
        hS₂_nd.subset (interior_mono Set.inter_subset_left hq) |>.elim
      have hf1_sub : Complex.IsMeromorphicExtOn f_tilde Z_P_sub (D₁ ∩ D₂) :=
        isMeromorphicExtOn_inter_domain hf_tilde_mero (hD₁o.inter hD₂o) Set.inter_subset_left
      have hf2_sub : Complex.IsMeromorphicExtOn f_reg S₂_sub (D₁ ∩ D₂) :=
        isMeromorphicExtOn_inter_domain hf₂_mero (hD₁o.inter hD₂o) Set.inter_subset_right
      have heq_W : EqOn f_tilde f_reg (W \ (Z_P_sub ∪ S₂_sub)) := by
        intro q ⟨hqW, hn⟩
        exact hf_tilde_eq ⟨hqW, fun hz ↦ hn (Or.inl ⟨hz, hWD hqW⟩)⟩
      have heq_all := eqOn_of_isMeromorphicExtOn_of_isConnected hD₁₂_conn Set.inter_subset_right
        hZP_sub_closed hZP_sub_nd Set.inter_subset_right hS₂_sub_closed hS₂_sub_nd
        hf1_sub hf2_sub hWo hWne hWD heq_W
      intro q ⟨hqD, hqn⟩
      exact heq_all ⟨hqD, fun h ↦ hqn (h.elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.1))⟩
    let D_fam : Fin 2 → Set (ℂ × (ℂ × E)) := ![D₁, D₂]
    let f_pair : Fin 2 → ℂ × (ℂ × E) → ℂ := ![f_tilde, f_reg]
    let S_pair : Fin 2 → Set (ℂ × (ℂ × E)) := ![Z_P, S₂]
    have hD_union : (⋃ i : Fin 2, D_fam i) = Metric.ball c₂ r₂ ×ˢ U := by
      ext ⟨w₁, z'⟩
      simp only [Set.mem_iUnion, Fin.exists_fin_two, D_fam, Matrix.cons_val_zero,
        Matrix.cons_val_one, D₁, D₂, Set.mem_prod, Metric.mem_ball,
        dist_eq_norm, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨hw₁, hz'⟩ | ⟨hw₁, hz'⟩)
        · exact ⟨hw₁.trans hr₂_eps, hz'⟩
        · exact ⟨hw₁.2, hz'⟩
      · rintro ⟨hw₁, hz'⟩
        by_cases hlt : ‖w₁ - c₂‖ < rPos
        · exact Or.inl ⟨hlt, hz'⟩
        · exact Or.inr ⟨⟨hr₁_eps.trans (hrNeg_ρ.trans (hρrPos.trans_le (not_lt.mp hlt))), hw₁⟩, hz'⟩
    have hcompat_pair : ∀ i j : Fin 2,
        EqOn (f_pair i) (f_pair j) ((D_fam i ∩ D_fam j) \ (S_pair i ∪ S_pair j)) := by
      intro i j
      fin_cases i <;> fin_cases j
      · intro q hq; rfl
      · exact hcompat_pieces
      · intro q ⟨hq, hn⟩
        exact (hcompat_pieces ⟨⟨hq.2, hq.1⟩, fun h ↦ hn (h.elim Or.inr Or.inl)⟩).symm
      · intro q hq; rfl
    obtain ⟨S_U, f_U, hS_U_sub, hS_U_closed, hS_U_nd, hS_U_null, hf_U_mero, hS_U_inter, hf_U_eq⟩ :=
      exists_isMeromorphicExtOn_iUnion_of_compatible
        (fun i ↦ match i with | ⟨0, _⟩ => hD₁o | ⟨1, _⟩ => hD₂o)
        (fun i ↦ match i with | ⟨0, _⟩ => (fun _ h ↦ h.1) | ⟨1, _⟩ => Set.inter_subset_right)
        (fun i ↦ match i with | ⟨0, _⟩ => hZP_closed | ⟨1, _⟩ => hS₂_closed)
        (fun i ↦ match i with | ⟨0, _⟩ => hZP_nd | ⟨1, _⟩ => hS₂_nd)
        (fun i ↦ match i with | ⟨0, _⟩ => hZP_null μ | ⟨1, _⟩ => hS₂_null)
        (fun i ↦ match i with | ⟨0, _⟩ => hf_tilde_mero | ⟨1, _⟩ => hf₂_mero)
        hcompat_pair
    rw [hD_union] at hS_U_sub hS_U_closed hf_U_mero
    have hU_good : GoodOpen U := by
      refine ⟨hU_sub_G, hUo, S_U, f_U, hS_U_sub, hS_U_closed, hS_U_nd, hS_U_null, hf_U_mero, ?_⟩
      intro q ⟨hqD₂, hqn⟩
      have hq_S₂ : q ∉ S₂ := fun hs₂ ↦ hqn (Or.inr hs₂.1)
      exact hf_U_eq 1 ⟨hqD₂, hq_S₂⟩
    exact Set.mem_iUnion.mpr ⟨⟨U, hU_good⟩, Metric.mem_ball_self hδ⟩
  have hG_sub_Ω : G_good ⊆ Ω := by
    have hcov : G_good ⊆ Ω ∪ (G_good \ Ω) := fun z' hz' ↦ by
      by_cases h : z' ∈ Ω
      · exact Or.inl h
      · exact Or.inr ⟨hz', h⟩
    have hΩ_compl_open : IsOpen (G_good \ Ω) := by
      have heq : G_good \ Ω = G_good ∩ (closure Ω)ᶜ := by
        ext z'
        simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hcl ↦ h2 (hΩ_closed_in_G ⟨h1, hcl⟩)⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, fun hω ↦ h2 (subset_closure hω)⟩⟩
      rw [heq]; exact hG_open.inter isClosed_closure.isOpen_compl
    rcases hG_conn.isPreconnected.subset_or_subset hΩ_open hΩ_compl_open
        disjoint_sdiff_self_right hcov with hL | hR
    · exact hL
    · have hB₀G_ne : (B₀ ∩ G_good).Nonempty := by
        obtain ⟨w, hw⟩ := hB₀ne
        exact _root_.mem_closure_iff_nhds.mp (hG_dense_raw (hB₀B hw)) B₀ (hB₀o.mem_nhds hw)
      obtain ⟨w, hw⟩ := hB₀G_ne
      have hw_Ω : w ∈ Ω := Set.mem_iUnion.mpr ⟨⟨B₀ ∩ G_good, hB₀G_good⟩, hw⟩
      exact absurd hw_Ω (hR (hΩ_sub hw_Ω)).2
  have hΩ_eq_G : Ω = G_good := Subset.antisymm hΩ_sub hG_sub_Ω
  have hΩ_eq_G_prod : Metric.ball c₂ r₂ ×ˢ Ω = Metric.ball c₂ r₂ ×ˢ G_good := by rw [hΩ_eq_G]
  rw [hΩ_eq_G_prod] at hS_Ω_sub_raw hS_Ω_closed_raw hf_Ω_raw
  refine ⟨hG_open, hE_loc, hG_ne_raw, hG_dense_raw, hG_conn, S_Ω_raw, f_Ω,
    hS_Ω_sub_raw, hS_Ω_closed_raw, hS_Ω_nd, hS_Ω_null, hf_Ω_raw, ?_⟩
  have heq_f_reg : EqOn f_Ω f_reg
      ((H_gen ∩ (Metric.ball c₂ r₂ ×ˢ G_good)) \ (S_Ω_raw ∪ Sig₀)) := by
    intro q ⟨⟨hqH, hqG⟩, hqn⟩
    rcases hqH with ⟨_, hqB₀⟩ | ⟨hq_ann, _⟩
    · let C := connectedComponentIn (B₀ ∩ G_good) q.2
      have hCo : IsOpen C := (hB₀o.inter hG_open).connectedComponentIn
      have hCc : IsPreconnected C := isPreconnected_connectedComponentIn
      have hC_sub : C ⊆ B₀ ∩ G_good := connectedComponentIn_subset (B₀ ∩ G_good) q.2
      have hqC : q.2 ∈ C := mem_connectedComponentIn ⟨hqB₀, hqG.2⟩
      let D := Metric.ball c₂ r₂ ×ˢ C
      let S₁D := S_Ω_raw ∩ D
      let S₂D := Sig₀ ∩ D
      have hDo : IsOpen D := isOpen_ball.prod hCo
      have hDc : IsPreconnected D := (convex_ball c₂ r₂).isPreconnected.prod hCc
      have hD_sub_G : D ⊆ Metric.ball c₂ r₂ ×ˢ G_good :=
        Set.prod_mono Subset.rfl (hC_sub.trans Set.inter_subset_right)
      have hD_sub_H : D ⊆ H_gen := fun x hx ↦ Or.inl ⟨hx.1, (hC_sub hx.2).1⟩
      have hS₁D_closed : IsOpen (D \ S₁D) := by
        have heq : D \ S₁D = D ∩ ((Metric.ball c₂ r₂ ×ˢ G_good) \ S_Ω_raw) := by
          ext x; simp only [S₁D, Set.mem_sdiff, Set.mem_inter_iff]
          exact ⟨fun ⟨hxD, hn⟩ ↦ ⟨hxD, hD_sub_G hxD, fun hs ↦ hn ⟨hs, hxD⟩⟩,
            fun ⟨hxD, _, hn⟩ ↦ ⟨hxD, fun hs ↦ hn hs.1⟩⟩
        rw [heq]; exact hDo.inter hS_Ω_closed_raw
      have hS₂D_closed : IsOpen (D \ S₂D) := by
        have heq : D \ S₂D = D ∩ (H_gen \ Sig₀) := by
          ext x; simp only [S₂D, Set.mem_sdiff, Set.mem_inter_iff]
          exact ⟨fun ⟨hxD, hn⟩ ↦ ⟨hxD, hD_sub_H hxD, fun hs ↦ hn ⟨hs, hxD⟩⟩,
            fun ⟨hxD, _, hn⟩ ↦ ⟨hxD, fun hs ↦ hn hs.1⟩⟩
        rw [heq]; exact hDo.inter hSig₀_closed
      have hS₁D_nd : interior S₁D = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        hS_Ω_nd.subset (interior_mono Set.inter_subset_left hx) |>.elim
      have hS₂D_nd : interior S₂D = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        hSig₀_nd.subset (interior_mono Set.inter_subset_left hx) |>.elim
      have hf₁D : Complex.IsMeromorphicExtOn f_Ω S₁D D :=
        isMeromorphicExtOn_inter_domain hf_Ω_raw hDo hD_sub_G
      have hf₂D : Complex.IsMeromorphicExtOn f_reg S₂D D :=
        isMeromorphicExtOn_inter_domain hfreg_mero hDo hD_sub_H
      let W := {w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂} ×ˢ C
      have hWo : IsOpen W := isOpen_annulus_prod_helper c₂ r₁ r₂ hCo
      have hWne : W.Nonempty := (isConnected_annulus_prod_helper c₂ hr₁.le hr₁₂
        ⟨⟨q.2, hqC⟩, hCc⟩).nonempty
      have hWD : W ⊆ D := fun ⟨w₁, z'⟩ ⟨hw₁, hz'⟩ ↦
        ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact hw₁.2, hz'⟩
      have heq_W : EqOn f_Ω f_reg (W \ (S₁D ∪ S₂D)) := by
        intro x ⟨hxW, hxn⟩
        refine hΩ_ann_eq ⟨⟨hxW.1, hΩ_eq_G ▸ (hC_sub hxW.2).2⟩, ?_⟩
        exact fun h ↦ hxn (h.elim (fun h1 ↦ Or.inl ⟨h1, hWD hxW⟩) (fun h2 ↦ Or.inr ⟨h2, hWD hxW⟩))
      have heq_D := eqOn_of_isMeromorphicExtOn_of_isConnected hDc Set.inter_subset_right
        hS₁D_closed hS₁D_nd Set.inter_subset_right hS₂D_closed hS₂D_nd
        hf₁D hf₂D hWo hWne hWD heq_W
      exact heq_D ⟨⟨hqG.1, hqC⟩, fun h ↦ hqn (h.elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.1))⟩
    · exact hΩ_ann_eq ⟨⟨hq_ann, hΩ_eq_G ▸ hqG.2⟩, hqn⟩
  intro q ⟨hqHG, hqn⟩
  have hq_not_Sig₀ : q ∉ Sig₀ :=
    fun hσ ↦ hqn (Or.inr (intrinsicSingularLocus_subset hf hS₀_closed hσ))
  have h1 := heq_f_reg ⟨hqHG, fun h ↦ h.elim (fun h1 ↦ hqn (Or.inl h1)) hq_not_Sig₀⟩
  have h2 := hfreg_eq ⟨hqHG.1, fun hs0 ↦ hqn (Or.inr hs0)⟩
  exact h1.trans h2

end NonVerticalTheorem

end PaperLib.SeveralComplexVariables
