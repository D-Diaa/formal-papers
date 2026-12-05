/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.HartogsExtension.LeviMeromorphic.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Hankel–Cramer Meromorphic Extension from an Annulus

This module proves the Hankel–Cramer meromorphic extension theorem from an annulus product
`A(c₂; rNeg, rPos) ×ˢ U` to `Metric.ball c₂ rPos ×ˢ U` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.SeveralComplexVariables.hankelCramer_extension_of_annulus`: given a complex-analytic
  function `f` on `A(c₂; rNeg, rPos) ×ˢ U` (`U ⊆ ℂ × E` nonempty, open, connected) admitting a
  nonempty open subset `U₁ ⊆ U` and uniform degree bound `k` for polynomial denominators killing
  singularities in `Metric.ball c₂ rPos`, `f` extends as a quotient `G_tilde / P` of analytic
  functions on `Metric.ball c₂ rPos ×ˢ U`, with `P` nonvanishing somewhere on
  `Metric.ball c₂ rPos ×ˢ U`, and `{P = 0}` relatively closed, nowhere dense, and Haar-null.

## References

* E. E. Levi, *Studii sui punti singolari essenziali delle funzioni analitiche di due o più
  variabili complesse*, Ann. Mat. Pura Appl. (3) **17** (1910), 61–87.
* Y.-T. Siu, *Techniques of Extension of Analytic Objects*, Marcel Dekker, 1974.
-/

public section

noncomputable section

open Complex Filter Matrix MeasureTheory Metric Real Set Topology

namespace PaperLib.SeveralComplexVariables

/-! ### Private Analytic and Contour-Integral Helpers -/

section Helpers

private lemma analyticOnNhd_finset_sum {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {s : Finset ι} {f : ι → V → ℂ} {U : Set V} (hf : ∀ i ∈ s, AnalyticOnNhd ℂ (f i) U) :
    AnalyticOnNhd ℂ (fun z ↦ ∑ i ∈ s, f i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (analyticOnNhd_const (E := V) (v := (0 : ℂ)))
  | @insert a s ha ih =>
    have hadd : AnalyticOnNhd ℂ (fun z ↦ f a z + ∑ i ∈ s, f i z) U :=
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    intro z hz
    exact (hadd z hz).congr
      (Filter.Eventually.of_forall fun w ↦ (Finset.sum_insert (f := fun i ↦ f i w) ha).symm)

private theorem analyticOnNhd_matrix_det {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {n : ℕ} {U : Set V} {M : V → Matrix (Fin n) (Fin n) ℂ}
    (hM : ∀ i j : Fin n, AnalyticOnNhd ℂ (fun z ↦ M z i j) U) :
    AnalyticOnNhd ℂ (fun z ↦ (M z).det) U := by
  have hsum : AnalyticOnNhd ℂ
      (fun z ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, M z (σ i) i) U := by
    refine analyticOnNhd_finset_sum fun σ _ ↦ ?_
    refine (analyticOnNhd_const (E := V) (v := ((Equiv.Perm.sign σ : ℤ) : ℂ))).mul ?_
    exact Finset.analyticOnNhd_fun_prod (Finset.univ : Finset (Fin n)) fun i _ ↦ hM (σ i) i
  intro z hz
  refine (hsum z hz).congr (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [Matrix.det_apply']

private lemma matrix_det_eq_zero_of_mulVec_eq_zero {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) {v : Fin n → ℂ} (hv : v ≠ 0) (hAv : Matrix.mulVec A v = 0) :
    A.det = 0 := by
  have h1 : A.det • v = 0 := by
    calc
      A.det • v = Matrix.mulVec (A.det • (1 : Matrix (Fin n) (Fin n) ℂ)) v := by
        simp [Matrix.smul_mulVec]
      _ = Matrix.mulVec (A.adjugate * A) v := by rw [Matrix.adjugate_mul]
      _ = Matrix.mulVec A.adjugate (Matrix.mulVec A v) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hAv, Matrix.mulVec_zero]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  have h2 : A.det * v j = 0 := by simpa using congr_fun h1 j
  exact (mul_eq_zero.mp h2).resolve_right hj

private lemma matrix_det_eq_zero_of_not_injective {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) {cols : Fin m → Fin n}
    (hnotinj : ¬ Function.Injective cols)
    (hcol_eq : ∀ i j₁ j₂, cols j₁ = cols j₂ → A i j₁ = A i j₂) :
    A.det = 0 := by
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨j₁, j₂, hcols, hne⟩ := hnotinj
  exact Matrix.det_zero_of_column_eq hne fun i ↦ hcol_eq i j₁ j₂ hcols

private lemma annulus_cauchy_integral_formula {c₂ w₁ : ℂ} {rNeg r₀' ρ rPos : ℝ}
    {g : ℂ → ℂ} (hrNeg : 0 < rNeg) (hrNeg_r₀' : rNeg < r₀')
    (hr₀'_w₁ : r₀' < ‖w₁ - c₂‖) (hw₁_ρ : ‖w₁ - c₂‖ < ρ) (hρ_rPos : ρ < rPos)
    (hg : AnalyticOnNhd ℂ g {ζ : ℂ | rNeg < ‖ζ - c₂‖ ∧ ‖ζ - c₂‖ < rPos}) :
    (2 * π * I : ℂ) * g w₁ =
      (∮ ζ in C(c₂, ρ), (ζ - w₁)⁻¹ * g ζ) - (∮ ζ in C(c₂, r₀'), (ζ - w₁)⁻¹ * g ζ) := by
  have hr₀'_pos : 0 < r₀' := hrNeg.trans hrNeg_r₀'
  have hr₀'_le : r₀' ≤ ρ := (hr₀'_w₁.trans hw₁_ρ).le
  have hρ_pos : 0 < ρ := hr₀'_pos.trans_le hr₀'_le
  let ann : Set ℂ := {ζ : ℂ | rNeg < ‖ζ - c₂‖ ∧ ‖ζ - c₂‖ < rPos}
  have hw₁_ann : w₁ ∈ ann :=
    ⟨hrNeg_r₀'.trans hr₀'_w₁, hw₁_ρ.trans hρ_rPos⟩
  have hcl_sub : Metric.closedBall c₂ ρ \ Metric.ball c₂ r₀' ⊆ ann := by
    intro ζ ⟨hζ_le, hζ_lt⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hζ_le
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hζ_lt
    exact ⟨hrNeg_r₀'.trans_le hζ_lt, hζ_le.trans_lt hρ_rPos⟩
  let Φ : ℂ → ℂ := fun ζ ↦ if ζ = w₁ then deriv g w₁ else (g ζ - g w₁) / (ζ - w₁)
  have hΦ_cont_ne : ∀ ζ ∈ ann, ζ ≠ w₁ → ContinuousAt Φ ζ := by
    intro ζ hζ hne
    have hopen : IsOpen (ann \ {w₁}) :=
      (isOpen_Ioo.preimage (continuous_id.sub continuous_const).norm).sdiff isClosed_singleton
    have hcont_at : ContinuousAt (fun z ↦ (g z - g w₁) / (z - w₁)) ζ := by
      refine ((hg ζ hζ).continuousAt.sub continuousAt_const).div
        (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hne)
    refine hcont_at.congr (Filter.eventually_of_mem (hopen.mem_nhds ⟨hζ, hne⟩) fun z hz ↦ ?_)
    dsimp only [Φ]
    rw [eq_comm, ite_eq_right_iff]
    exact fun h ↦ absurd h hz.2
  have hΦ_cont_w₁ : ContinuousAt Φ w₁ := by
    have hderiv : HasDerivAt g (deriv g w₁) w₁ := (hg w₁ hw₁_ann).differentiableAt.hasDerivAt
    have htend : Tendsto (slope g w₁) (𝓝[≠] w₁) (𝓝 (deriv g w₁)) :=
      hasDerivAt_iff_tendsto_slope.mp hderiv
    rw [Metric.continuousAt_iff]
    intro ε hε
    rw [Metric.tendsto_nhdsWithin_nhds] at htend
    obtain ⟨δ, hδ, hδ_bound⟩ := htend ε hε
    refine ⟨δ, hδ, fun ζ hζ ↦ ?_⟩
    by_cases hzw : ζ = w₁
    · subst hzw
      simp [Φ, hε]
    · have hslope : Φ ζ = slope g w₁ ζ := by
        simp only [Φ, hzw, ↓reduceIte, slope_def_field]
      have hΦw₁ : Φ w₁ = deriv g w₁ := by simp [Φ]
      rw [hslope, hΦw₁]
      exact hδ_bound hzw hζ
  have hΦ_cont : ContinuousOn Φ (Metric.closedBall c₂ ρ \ Metric.ball c₂ r₀') := by
    intro ζ hζ
    by_cases hzw : ζ = w₁
    · subst hzw
      exact hΦ_cont_w₁.continuousWithinAt
    · exact (hΦ_cont_ne ζ (hcl_sub hζ) hzw).continuousWithinAt
  have hΦ_diff : ∀ ζ ∈ (Metric.ball c₂ ρ \ Metric.closedBall c₂ r₀') \ {w₁},
      DifferentiableAt ℂ Φ ζ := by
    intro ζ ⟨⟨hζ_lt, hζ_nle⟩, hne⟩
    have hζ_ann : ζ ∈ ann := by
      rw [Metric.mem_ball, dist_eq_norm] at hζ_lt
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hζ_nle
      exact ⟨hrNeg_r₀'.trans hζ_nle, hζ_lt.trans hρ_rPos⟩
    have hopen : IsOpen (ann \ {w₁}) :=
      (isOpen_Ioo.preimage (continuous_id.sub continuous_const).norm).sdiff isClosed_singleton
    have hdiff : DifferentiableAt ℂ (fun z ↦ (g z - g w₁) / (z - w₁)) ζ :=
      ((hg ζ hζ_ann).differentiableAt.sub (differentiableAt_const _)).div
        (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.mpr hne)
    refine hdiff.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hopen.mem_nhds ⟨hζ_ann, hne⟩) fun z hz ↦ by
        simp only [Φ, ite_eq_right_iff]; exact fun h ↦ absurd h hz.2)
  have h_ann_eq :
      (∮ ζ in C(c₂, ρ), Φ ζ) = ∮ ζ in C(c₂, r₀'), Φ ζ :=
    Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr₀'_pos hr₀'_le
      (Set.countable_singleton w₁) hΦ_cont hΦ_diff
  have h_eq_ρ : EqOn Φ (fun ζ ↦ (ζ - w₁)⁻¹ * g ζ - (ζ - w₁)⁻¹ * g w₁) (Metric.sphere c₂ ρ) := by
    intro ζ hζ
    have hne : ζ ≠ w₁ := by
      intro hzw
      subst hzw
      rw [Metric.mem_sphere, dist_eq_norm] at hζ
      linarith
    simp only [Φ, hne, ↓reduceIte]
    ring
  have h_eq_r₀' :
      EqOn Φ (fun ζ ↦ (ζ - w₁)⁻¹ * g ζ - (ζ - w₁)⁻¹ * g w₁) (Metric.sphere c₂ r₀') := by
    intro ζ hζ
    have hne : ζ ≠ w₁ := by
      intro hzw
      subst hzw
      rw [Metric.mem_sphere, dist_eq_norm] at hζ
      linarith
    simp only [Φ, hne, ↓reduceIte]
    ring
  have h_sub_ρ : (∮ ζ in C(c₂, ρ), Φ ζ) =
      (∮ ζ in C(c₂, ρ), (ζ - w₁)⁻¹ * g ζ) - (2 * π * I : ℂ) * g w₁ := by
    rw [circleIntegral.integral_congr hρ_pos.le h_eq_ρ]
    have hg_ann_ρ : ContinuousOn g (Metric.sphere c₂ ρ) := by
      refine hg.continuousOn.mono fun ζ hζ ↦ ?_
      rw [Metric.mem_sphere, dist_eq_norm] at hζ
      exact ⟨(hrNeg_r₀'.trans hr₀'_w₁).trans (hw₁_ρ.trans_eq hζ.symm),
        hζ.symm ▸ hρ_rPos⟩
    have hw₁_not_ρ : w₁ ∉ Metric.sphere c₂ |ρ| := by
      rw [abs_of_pos hρ_pos, Metric.mem_sphere, dist_eq_norm]
      exact hw₁_ρ.ne
    have hi1 : CircleIntegrable (fun ζ ↦ (ζ - w₁)⁻¹ * g ζ) c₂ ρ :=
      ((hg_ann_ρ.circleIntegrable hρ_pos.le).sub_zpow_smul (-1) hw₁_not_ρ).congr_codiscreteWithin
        (Filter.Eventually.of_forall fun ζ ↦ by rw [_root_.zpow_neg_one, smul_eq_mul])
    have hi2 : CircleIntegrable (fun ζ ↦ (ζ - w₁)⁻¹ * g w₁) c₂ ρ :=
      (((circleIntegrable_const (g w₁) c₂ ρ).sub_zpow_smul (-1)
        hw₁_not_ρ)).congr_codiscreteWithin
        (Filter.Eventually.of_forall fun ζ ↦ by rw [_root_.zpow_neg_one, smul_eq_mul])
    rw [circleIntegral.integral_sub hi1 hi2]
    have hconst_cif : (∮ ζ in C(c₂, ρ), (ζ - w₁)⁻¹ * g w₁) = (2 * π * I : ℂ) * g w₁ := by
      have hdc : DiffContOnCl ℂ (fun _ : ℂ ↦ g w₁) (Metric.ball c₂ ρ) :=
        ⟨differentiableOn_const _, continuousOn_const⟩
      have hw₁_ball : w₁ ∈ Metric.ball c₂ ρ := by
        rw [Metric.mem_ball, dist_eq_norm]; exact hw₁_ρ
      simpa [smul_eq_mul] using hdc.circleIntegral_sub_inv_smul hw₁_ball
    rw [hconst_cif]
  have h_sub_r₀' : (∮ ζ in C(c₂, r₀'), Φ ζ) = ∮ ζ in C(c₂, r₀'), (ζ - w₁)⁻¹ * g ζ := by
    rw [circleIntegral.integral_congr hr₀'_pos.le h_eq_r₀']
    have hg_ann_r₀' : ContinuousOn g (Metric.sphere c₂ r₀') := by
      refine hg.continuousOn.mono fun ζ hζ ↦ ?_
      rw [Metric.mem_sphere, dist_eq_norm] at hζ
      exact ⟨hζ.symm ▸ hrNeg_r₀',
        hζ.symm ▸ (hr₀'_w₁.trans (hw₁_ρ.trans hρ_rPos))⟩
    have hw₁_not_r₀' : w₁ ∉ Metric.sphere c₂ |r₀'| := by
      rw [abs_of_pos hr₀'_pos, Metric.mem_sphere, dist_eq_norm]
      exact hr₀'_w₁.ne'
    have hi1 : CircleIntegrable (fun ζ ↦ (ζ - w₁)⁻¹ * g ζ) c₂ r₀' :=
      ((hg_ann_r₀'.circleIntegrable hr₀'_pos.le).sub_zpow_smul (-1)
        hw₁_not_r₀').congr_codiscreteWithin
        (Filter.Eventually.of_forall fun ζ ↦ by rw [_root_.zpow_neg_one, smul_eq_mul])
    have hi2 : CircleIntegrable (fun ζ ↦ (ζ - w₁)⁻¹ * g w₁) c₂ r₀' :=
      (((circleIntegrable_const (g w₁) c₂ r₀').sub_zpow_smul (-1)
        hw₁_not_r₀')).congr_codiscreteWithin
        (Filter.Eventually.of_forall fun ζ ↦ by rw [_root_.zpow_neg_one, smul_eq_mul])
    rw [circleIntegral.integral_sub hi1 hi2]
    have hzero : (∮ ζ in C(c₂, r₀'), (ζ - w₁)⁻¹ * g w₁) = 0 := by
      have hdiff_on : DifferentiableOn ℂ (fun ζ ↦ (ζ - w₁)⁻¹ * g w₁) (Metric.ball c₂ r₀') := by
        intro ζ hζ
        have hne : ζ ≠ w₁ := by
          intro hzw; subst hzw
          rw [Metric.mem_ball, dist_eq_norm] at hζ
          linarith
        exact ((differentiableAt_id.sub (differentiableAt_const w₁)).inv
          (sub_ne_zero.mpr hne)).mul_const (g w₁) |>.differentiableWithinAt
      have hcont_on : ContinuousOn (fun ζ ↦ (ζ - w₁)⁻¹ * g w₁) (closure (Metric.ball c₂ r₀')) := by
        rw [closure_ball c₂ hr₀'_pos.ne']
        intro ζ hζ
        have hne : ζ ≠ w₁ := by
          intro hzw; subst hzw
          rw [Metric.mem_closedBall, dist_eq_norm] at hζ
          linarith
        exact ((continuousAt_id.sub continuousAt_const).inv₀
          (sub_ne_zero.mpr hne)).mul continuousAt_const |>.continuousWithinAt
      exact DiffContOnCl.circleIntegral_eq_zero hr₀'_pos.le ⟨hdiff_on, hcont_on⟩
    rw [hzero, sub_zero]
  rw [h_sub_ρ, h_sub_r₀'] at h_ann_eq
  linear_combination -h_ann_eq

private lemma circleIntegral_inner_annulus_eq_zero {c₂ w₁ : ℂ} {r₀' : ℝ}
    {h : ℂ → ℂ} (hr₀' : 0 < r₀') (hw₁ : r₀' < ‖w₁ - c₂‖)
    (hh_cont : ContinuousOn h (Metric.sphere c₂ r₀'))
    (hm_zero : ∀ m : ℕ, (∮ ζ in C(c₂, r₀'), (ζ - c₂) ^ m * h ζ) = 0) :
    (∮ ζ in C(c₂, r₀'), (ζ - w₁)⁻¹ * h ζ) = 0 := by
  have hw₁_ne_c₂ : w₁ - c₂ ≠ 0 := by
    rw [← norm_ne_zero_iff]
    linarith
  let S_part : ℕ → ℂ → ℂ := fun N ζ ↦
    (∑ m ∈ Finset.range N, -((ζ - c₂) ^ m / (w₁ - c₂) ^ (m + 1))) * h ζ
  have hS_eq : ∀ N : ℕ, ∀ ζ ∈ Metric.sphere c₂ r₀',
      S_part N ζ - (ζ - w₁)⁻¹ * h ζ =
        -((ζ - c₂) / (w₁ - c₂)) ^ N * ((ζ - w₁)⁻¹ * h ζ) := by
    intro N ζ hζ
    have hζ_ne_w₁ : ζ - w₁ ≠ 0 := by
      intro h0
      have : ζ = w₁ := sub_eq_zero.mp h0
      subst this
      rw [Metric.mem_sphere, dist_eq_norm] at hζ
      linarith
    have hq_ne1 : 1 - (ζ - c₂) / (w₁ - c₂) ≠ 0 := by
      rw [one_sub_div hw₁_ne_c₂, div_ne_zero_iff]
      refine ⟨?_, hw₁_ne_c₂⟩
      have heq : (w₁ - c₂) - (ζ - c₂) = -(ζ - w₁) := by ring
      rw [heq, neg_ne_zero]
      exact hζ_ne_w₁
    have hsum :
        (∑ m ∈ Finset.range N, -((ζ - c₂) ^ m / (w₁ - c₂) ^ (m + 1))) =
          -(w₁ - c₂)⁻¹ * ((1 - ((ζ - c₂) / (w₁ - c₂)) ^ N) / (1 - (ζ - c₂) / (w₁ - c₂))) := by
      calc
        ∑ m ∈ Finset.range N, -((ζ - c₂) ^ m / (w₁ - c₂) ^ (m + 1))
            = ∑ m ∈ Finset.range N, (-(w₁ - c₂)⁻¹) * ((ζ - c₂) / (w₁ - c₂)) ^ m := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [div_pow, pow_succ]
          field_simp [hw₁_ne_c₂]
        _ = -(w₁ - c₂)⁻¹ * ∑ m ∈ Finset.range N, ((ζ - c₂) / (w₁ - c₂)) ^ m := by
          rw [Finset.mul_sum]
        _ = -(w₁ - c₂)⁻¹ * ((1 - ((ζ - c₂) / (w₁ - c₂)) ^ N) / (1 - (ζ - c₂) / (w₁ - c₂))) := by
          have hne1 : (ζ - c₂) / (w₁ - c₂) ≠ 1 := by
            intro heq
            have h1 : ζ - c₂ = w₁ - c₂ := (div_eq_one_iff_eq hw₁_ne_c₂).mp heq
            have hzw : ζ = w₁ := by linear_combination h1
            subst hzw
            rw [Metric.mem_sphere, dist_eq_norm] at hζ
            linarith
          rw [geom_sum_eq hne1, ← neg_div_neg_eq]
          congr 1
          ring
    have hinv_id : -(w₁ - c₂)⁻¹ / (1 - (ζ - c₂) / (w₁ - c₂)) = (ζ - w₁)⁻¹ := by
      rw [one_sub_div hw₁_ne_c₂]
      have heq : (w₁ - c₂) - (ζ - c₂) = -(ζ - w₁) := by ring
      rw [heq]
      field_simp [hw₁_ne_c₂, hζ_ne_w₁]
    simp only [S_part]
    rw [hsum]
    calc
      -(w₁ - c₂)⁻¹ * ((1 - ((ζ - c₂) / (w₁ - c₂)) ^ N) / (1 - (ζ - c₂) / (w₁ - c₂))) * h ζ -
          (ζ - w₁)⁻¹ * h ζ
          = (-(w₁ - c₂)⁻¹ / (1 - (ζ - c₂) / (w₁ - c₂))) *
              (1 - ((ζ - c₂) / (w₁ - c₂)) ^ N) * h ζ - (ζ - w₁)⁻¹ * h ζ := by ring
      _ = (ζ - w₁)⁻¹ * (1 - ((ζ - c₂) / (w₁ - c₂)) ^ N) * h ζ - (ζ - w₁)⁻¹ * h ζ := by
          rw [hinv_id]
      _ = -((ζ - c₂) / (w₁ - c₂)) ^ N * ((ζ - w₁)⁻¹ * h ζ) := by ring
  have hcomp_sph : IsCompact (Metric.sphere c₂ r₀') := isCompact_sphere c₂ r₀'
  have hcont_tail : ContinuousOn (fun ζ ↦ (ζ - w₁)⁻¹ * h ζ) (Metric.sphere c₂ r₀') := by
    refine ContinuousOn.mul ?_ hh_cont
    intro ζ hζ
    have hne : ζ ≠ w₁ := by
      intro hzw; subst hzw
      rw [Metric.mem_sphere, dist_eq_norm] at hζ
      linarith
    exact ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hne)).continuousWithinAt
  obtain ⟨M, hM⟩ := hcomp_sph.exists_bound_of_continuousOn hcont_tail
  let q : ℝ := r₀' / ‖w₁ - c₂‖
  have hq_nonneg : 0 ≤ q := div_nonneg hr₀'.le (norm_nonneg _)
  have hq_lt1 : q < 1 := (div_lt_one (by linarith)).mpr hw₁
  have hS_cont : ∀ N : ℕ, ContinuousOn (S_part N) (Metric.sphere c₂ r₀') := fun N ↦ by
    refine ContinuousOn.mul ?_ hh_cont
    have hpoly : Continuous fun ζ : ℂ ↦
        ∑ m ∈ Finset.range N, -((ζ - c₂) ^ m / (w₁ - c₂) ^ (m + 1)) := by fun_prop
    exact hpoly.continuousOn
  have hS_unif :
      TendstoUniformlyOn S_part (fun ζ ↦ (ζ - w₁)⁻¹ * h ζ) atTop (Metric.sphere c₂ r₀') := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have htend0 : Tendsto (fun N : ℕ ↦ (max M 1) * q ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := max M 1)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt1)
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp htend0) ε hε)
    refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN ζ hζ ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev, hS_eq N ζ hζ, norm_mul, norm_neg, norm_pow, norm_div]
    have hζ_norm : ‖ζ - c₂‖ = r₀' := by
      simpa [dist_eq_norm] using hζ
    rw [hζ_norm]
    have hle1 : q ^ N * ‖(ζ - w₁)⁻¹ * h ζ‖ ≤ max M 1 * q ^ N := by
      calc
        q ^ N * ‖(ζ - w₁)⁻¹ * h ζ‖ ≤ q ^ N * M :=
          mul_le_mul_of_nonneg_left (hM ζ hζ) (pow_nonneg hq_nonneg N)
        _ = M * q ^ N := mul_comm _ _
        _ ≤ max M 1 * q ^ N := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hq_nonneg N)
    have hlt2 : max M 1 * q ^ N < ε := by
      have := hN₀ N hN
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (le_trans zero_le_one (le_max_right M 1))
          (pow_nonneg hq_nonneg N))] at this
      exact this
    exact hle1.trans_lt hlt2
  have htend_int :
      Tendsto (fun N : ℕ ↦ ∮ ζ in C(c₂, r₀'), S_part N ζ) atTop
        (𝓝 (∮ ζ in C(c₂, r₀'), (ζ - w₁)⁻¹ * h ζ)) :=
    hS_unif.tendsto_circleIntegral_of_continuousOn hr₀'.le
      (Filter.Eventually.of_forall hS_cont)
  have hS_int_zero : ∀ N : ℕ, (∮ ζ in C(c₂, r₀'), S_part N ζ) = 0 := by
    intro N
    have hrewrite : EqOn (S_part N)
        (fun ζ ↦ ∑ m ∈ Finset.range N, -((w₁ - c₂) ^ (m + 1))⁻¹ * ((ζ - c₂) ^ m * h ζ))
        (Metric.sphere c₂ r₀') := by
      intro ζ _
      simp only [S_part, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    rw [circleIntegral.integral_congr hr₀'.le hrewrite]
    have hi_term : ∀ m ∈ Finset.range N,
        CircleIntegrable (fun ζ ↦ -((w₁ - c₂) ^ (m + 1))⁻¹ * ((ζ - c₂) ^ m * h ζ)) c₂ r₀' := by
      intro m _
      refine (continuousOn_const.mul
        (((continuous_id.sub continuous_const).pow m).continuousOn.mul hh_cont)).circleIntegrable
        hr₀'.le
    rw [circleIntegral.integral_fun_sum hi_term]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [circleIntegral.integral_const_mul, hm_zero m, mul_zero]
  have htend_zero : Tendsto (fun N : ℕ ↦ ∮ ζ in C(c₂, r₀'), S_part N ζ) atTop (𝓝 0) :=
    tendsto_const_nhds.congr (fun N ↦ (hS_int_zero N).symm)
  exact tendsto_nhds_unique htend_int htend_zero

private lemma exists_ne_zero_of_analytic_ball_poly (Q : Polynomial ℂ) (hQ : Q ≠ 0)
    (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ w ∈ Metric.ball c r, Q.eval (w - c) ≠ 0 := by
  by_contra h
  push Not at h
  let u : ℕ → ℂ := fun n ↦ ((r / ((n : ℝ) + 2) : ℝ) : ℂ)
  have hu_inj : Function.Injective u := by
    intro m n hmn
    have h1 : r / ((m : ℝ) + 2) = r / ((n : ℝ) + 2) := Complex.ofReal_inj.mp hmn
    have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h2 : (m : ℝ) + 2 = (n : ℝ) + 2 :=
      mul_left_cancel₀ hr.ne' (by field_simp [hm_pos.ne', hn_pos.ne'] at h1 ⊢; linarith)
    exact Nat.cast_injective (by linarith : (m : ℝ) = n)
  have hu_mem : ∀ n : ℕ, u n ∈ Q.roots := by
    intro n
    rw [Polynomial.mem_roots hQ]
    have hball : c + u n ∈ Metric.ball c r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact div_lt_self hr (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
    simpa [u] using h (c + u n) hball
  have hcard : ∀ N : ℕ, N ≤ Q.roots.toFinset.card := fun N ↦ by
    calc
      N = (Finset.range N).card := (Finset.card_range N).symm
      _ = ((Finset.range N).image u).card :=
        (Finset.card_image_of_injective (Finset.range N) hu_inj).symm
      _ ≤ Q.roots.toFinset.card := Finset.card_le_card fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩
        exact Multiset.mem_toFinset.mpr (hu_mem n)
  exact Nat.lt_irrefl _
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hcard (Q.roots.toFinset.card + 1)))

private lemma exists_hankel_annihilator {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {U : Set V} (hUne : U.Nonempty) (k : ℕ) (H : ℕ → ℕ → V → ℂ)
    (hH_an : ∀ m j : ℕ, AnalyticOnNhd ℂ (H m j) U)
    (hminor_kp1 : ∀ (rows : Fin (k + 1) → ℕ), ∀ z' ∈ U,
      (Matrix.of fun s j : Fin (k + 1) ↦ H (rows s) (j : ℕ) z').det = 0) :
    ∃ b : Fin (k + 1) → V → ℂ,
      (∀ j, AnalyticOnNhd ℂ (b j) U) ∧
      (∃ j₀ : Fin (k + 1), ∃ z'_2 ∈ U, b j₀ z'_2 ≠ 0) ∧
      (∀ m : ℕ, ∀ z' ∈ U, ∑ j : Fin (k + 1), H m (j : ℕ) z' * b j z' = 0) := by
  classical
  let allZero : ℕ → Prop := fun r ↦
    ∀ (rows : Fin r → ℕ) (cols : Fin r → Fin (k + 1)), ∀ z' ∈ U,
      (Matrix.of fun s t : Fin r ↦ H (rows s) (cols t : ℕ) z').det = 0
  have hallZero_kp1 : allZero (k + 1) := by
    intro rows cols z' hz'
    by_cases hinj : Function.Injective cols
    · have hbij : Function.Bijective cols := (Fintype.bijective_iff_injective_and_card cols).mpr
        ⟨hinj, by simp⟩
      let e : Equiv.Perm (Fin (k + 1)) := Equiv.ofBijective cols hbij
      have he_eq : (Matrix.of fun s t : Fin (k + 1) ↦ H (rows s) (cols t : ℕ) z') =
          (Matrix.of fun s j : Fin (k + 1) ↦ H (rows s) (j : ℕ) z').submatrix id e := by
        ext s t
        rfl
      rw [he_eq, Matrix.det_permute', hminor_kp1 rows z' hz', mul_zero]
    · exact matrix_det_eq_zero_of_not_injective _ hinj fun i j₁ j₂ hij ↦ by simp [hij]
  have hallZero_0_false : ¬ allZero 0 := by
    intro h0
    obtain ⟨z₀, hz₀⟩ := hUne
    have := h0 Fin.elim0 Fin.elim0 z₀ hz₀
    simp at this
  let rSet : Finset ℕ := (Finset.range (k + 1)).filter fun r ↦ ¬ allZero r
  have hrSet_ne : rSet.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ k), hallZero_0_false⟩⟩
  let r : ℕ := rSet.max' hrSet_ne
  have hr_mem : r ∈ rSet := Finset.max'_mem rSet hrSet_ne
  have hr_le : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1)
  have hr_not_allZero : ¬ allZero r := (Finset.mem_filter.mp hr_mem).2
  have hr_succ_allZero : allZero (r + 1) := by
    by_cases hreq : r = k
    · simpa [hreq] using hallZero_kp1
    · have hr1_lt : r + 1 < k + 1 := Nat.lt_succ_iff.mpr (Nat.lt_of_le_of_ne hr_le hreq)
      by_contra hnot
      have hmem1 : r + 1 ∈ rSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr1_lt, hnot⟩
      exact absurd (Finset.le_max' rSet (r + 1) hmem1) (Nat.not_succ_le_self r)
  by_cases hr0 : r = 0
  · refine ⟨fun j _ ↦ if (j : ℕ) = 0 then 1 else 0, fun j ↦ analyticOnNhd_const,
      ⟨0, hUne.some, hUne.some_mem, by simp⟩, fun m z' hz' ↦ ?_⟩
    have hr1_allZero : allZero 1 := by simpa only [hr0, zero_add] using hr_succ_allZero
    have heq_zero : H m 0 z' = 0 := by
      have h1 := hr1_allZero (fun _ ↦ m) (fun _ ↦ 0) z' hz'
      simpa [Matrix.det_fin_one] using h1
    rw [Finset.sum_eq_single (0 : Fin (k + 1))]
    · simp [heq_zero]
    · intro j _ hj0
      have hj_nat : (j : ℕ) ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      simp [hj_nat]
    · intro hmem; exact absurd (Finset.mem_univ 0) hmem
  · obtain ⟨rows, cols, z'_2, hz'_2, hD_ne⟩ := by
      simpa only [allZero, not_forall] using hr_not_allZero
    have hcols_inj : Function.Injective cols := by
      by_contra hnotinj
      exact hD_ne (matrix_det_eq_zero_of_not_injective _ hnotinj fun i j₁ j₂ hij ↦ by simp [hij])
    have hcols_not_surj : ¬ Function.Surjective cols := by
      intro hsurj
      have hcard : Fintype.card (Fin (k + 1)) ≤ Fintype.card (Fin r) :=
        Fintype.card_le_of_surjective cols hsurj
      simp only [Fintype.card_fin] at hcard
      omega
    rw [Function.Surjective] at hcols_not_surj
    push Not at hcols_not_surj
    obtain ⟨j_star, hj_star⟩ := hcols_not_surj
    let cols' : Fin (r + 1) → Fin (k + 1) := Fin.cons j_star cols
    have hcols'_inj : Function.Injective cols' := by
      intro a b hab
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => rfl
        | succ b' => exact absurd (by simpa [cols'] using hab.symm) (hj_star b')
      | succ a' =>
        cases b using Fin.cases with
        | zero => exact absurd (by simpa [cols'] using hab) (hj_star a')
        | succ b' => congr 1; exact hcols_inj (by simpa [cols'] using hab)
    let c_t : Fin (r + 1) → V → ℂ := fun t z' ↦
      (-1 : ℂ) ^ (t : ℕ) *
        (Matrix.of fun s u : Fin r ↦ H (rows s) (cols' (t.succAbove u) : ℕ) z').det
    have hc_t_an : ∀ t : Fin (r + 1), AnalyticOnNhd ℂ (c_t t) U := fun t z' hz' ↦
      analyticAt_const.mul
        (analyticOnNhd_matrix_det (M := fun z' s u ↦ H (rows s) (cols' (t.succAbove u) : ℕ) z')
          (fun s u ↦ hH_an (rows s) (cols' (t.succAbove u) : ℕ)) z' hz')
    have hc_t_0 : c_t 0 z'_2 ≠ 0 := by
      simp only [c_t, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
      have hsub : (Matrix.of fun s u : Fin r ↦ H (rows s) (cols' u.succ : ℕ) z'_2) =
          (Matrix.of fun s t : Fin r ↦ H (rows s) (cols t : ℕ) z'_2) := by
        ext s u; simp [cols']
      rw [hsub]
      exact hD_ne
    let b : Fin (k + 1) → V → ℂ := fun j z' ↦
      if h : ∃ t : Fin (r + 1), cols' t = j then c_t h.choose z' else 0
    have hb_an : ∀ j : Fin (k + 1), AnalyticOnNhd ℂ (b j) U := by
      intro j
      by_cases h : ∃ t : Fin (r + 1), cols' t = j
      · intro z' hz'
        exact (hc_t_an h.choose z' hz').congr (Filter.Eventually.of_forall fun w ↦ by simp [b, h])
      · intro z' hz'
        exact (analyticOnNhd_const (E := V) (v := (0 : ℂ)) z' hz').congr
          (Filter.Eventually.of_forall fun w ↦ by simp [b, h])
    have hb_ne : ∃ j₀ : Fin (k + 1), ∃ z' ∈ U, b j₀ z' ≠ 0 := by
      refine ⟨j_star, z'_2, hz'_2, ?_⟩
      have hex : ∃ t : Fin (r + 1), cols' t = j_star := ⟨0, by simp [cols']⟩
      have hch : hex.choose = 0 := hcols'_inj (by simp [hex.choose_spec, cols'])
      simpa [b, hex, hch] using hc_t_0
    have hb_rel : ∀ m : ℕ, ∀ z' ∈ U, ∑ j : Fin (k + 1), H m (j : ℕ) z' * b j z' = 0 := by
      intro m z' hz'
      let rows' : Fin (r + 1) → ℕ := Fin.cons m rows
      let M_tilde : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
        Matrix.of fun s t : Fin (r + 1) ↦ H (rows' s) (cols' t : ℕ) z'
      have hminor : M_tilde.det = 0 := hr_succ_allZero rows' cols' z' hz'
      rw [Matrix.det_succ_row_zero] at hminor
      have hsum_t : (∑ t : Fin (r + 1), H m (cols' t : ℕ) z' * c_t t z') = 0 := by
        rw [← hminor]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hsub_eq : M_tilde.submatrix Fin.succ t.succAbove =
            Matrix.of fun s u : Fin r ↦ H (rows s) (cols' (t.succAbove u) : ℕ) z' := by
          ext s u; simp [M_tilde, rows']
        simp only [M_tilde, rows', Matrix.of_apply, Fin.cons_zero, c_t]
        rw [hsub_eq]
        ring
      have hsum_eq : (∑ j : Fin (k + 1), H m (j : ℕ) z' * b j z') =
          ∑ t : Fin (r + 1), H m (cols' t : ℕ) z' * c_t t z' := by
        have hb_cols : ∀ t : Fin (r + 1), b (cols' t) z' = c_t t z' := by
          intro t
          have hex : ∃ t' : Fin (r + 1), cols' t' = cols' t := ⟨t, rfl⟩
          have hch : hex.choose = t := hcols'_inj hex.choose_spec
          simp [b, hex, hch]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.image cols' Finset.univ))]
        · rw [Finset.sum_image (fun x _ y _ hxy ↦ hcols'_inj hxy)]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [hb_cols t]
        · intro j _ hj_img
          have hnex : ¬ ∃ t : Fin (r + 1), cols' t = j := by
            intro ⟨t, ht⟩
            exact hj_img (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩)
          simp [b, hnex]
      rw [hsum_eq, hsum_t]
    exact ⟨b, hb_an, hb_ne, hb_rel⟩

end Helpers

/-! ### Hankel–Cramer Meromorphic Extension Theorem -/

/-- **Hankel–Cramer meromorphic extension from an annulus**: suppose `f` is complex-analytic on
`A(c₂; rNeg, rPos) ×ˢ U` (`U ⊆ ℂ × E` nonempty, open, and connected; `0 < rNeg < ρ < rPos`).
If there exist a nonempty open `U₁ ⊆ U` and `k : ℕ` such that for each `z' ∈ U₁` some nonzero
polynomial `Q` of degree `≤ k` makes `w₁ ↦ Q.eval (w₁ - c₂) * f (w₁, z')` extend holomorphically
to `Metric.ball c₂ rPos`, then there exist complex-analytic `P, G_tilde` on
`Metric.ball c₂ rPos ×ˢ U` such that `P` is nonvanishing somewhere, `P * f = G_tilde` on
`A(c₂; rNeg, rPos) ×ˢ U`, and `G_tilde / P` is meromorphic on `Metric.ball c₂ rPos ×ˢ U` off
`{P = 0}` (which is relatively closed, nowhere dense, and Haar-null) and agrees with `f` off
`{P = 0}`. -/
theorem hankelCramer_extension_of_annulus {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U U₁ : Set (ℂ × E)} {c₂ : ℂ} {rNeg ρ rPos : ℝ} {f : ℂ × (ℂ × E) → ℂ}
    (hUo : IsOpen U) (hUne : U.Nonempty) (hUconn : IsPreconnected U)
    (hrNeg : 0 < rNeg) (hrNeg_ρ : rNeg < ρ) (hρrPos : ρ < rPos)
    (hf : AnalyticOnNhd ℂ f ({w₁ : ℂ | rNeg < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < rPos} ×ˢ U))
    (hU₁_sub : U₁ ⊆ U) (hU₁o : IsOpen U₁) (hU₁ne : U₁.Nonempty) (k : ℕ)
    (hmult : ∀ z' ∈ U₁, ∃ Q : Polynomial ℂ, Q ≠ 0 ∧ Q.natDegree ≤ k ∧
      ∃ ψ : ℂ → ℂ, AnalyticOnNhd ℂ ψ (Metric.ball c₂ rPos) ∧
        ∀ w₁, rNeg < ‖w₁ - c₂‖ → ‖w₁ - c₂‖ < rPos → ψ w₁ = Q.eval (w₁ - c₂) * f (w₁, z')) :
    ∃ P G_tilde : ℂ × (ℂ × E) → ℂ,
      AnalyticOnNhd ℂ P (Metric.ball c₂ rPos ×ˢ U) ∧
      AnalyticOnNhd ℂ G_tilde (Metric.ball c₂ rPos ×ˢ U) ∧
      (∃ q ∈ Metric.ball c₂ rPos ×ˢ U, P q ≠ 0) ∧
      IsOpen ((Metric.ball c₂ rPos ×ˢ U) \ {q ∈ Metric.ball c₂ rPos ×ˢ U | P q = 0}) ∧
      interior {q ∈ Metric.ball c₂ rPos ×ˢ U | P q = 0} = ∅ ∧
      (∀ [MeasurableSpace (ℂ × (ℂ × E))] [BorelSpace (ℂ × (ℂ × E))]
        (μ : Measure (ℂ × (ℂ × E))) [μ.IsAddHaarMeasure],
        μ {q ∈ Metric.ball c₂ rPos ×ˢ U | P q = 0} = 0) ∧
      (∀ q ∈ ({w₁ : ℂ | rNeg < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < rPos} ×ˢ U),
        P q * f q = G_tilde q) ∧
      Complex.IsMeromorphicExtOn (fun q ↦ G_tilde q / P q)
        {q ∈ Metric.ball c₂ rPos ×ˢ U | P q = 0} (Metric.ball c₂ rPos ×ˢ U) ∧
      EqOn (fun q ↦ G_tilde q / P q) f
        (({w₁ : ℂ | rNeg < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < rPos} ×ˢ U) \
          {q ∈ Metric.ball c₂ rPos ×ˢ U | P q = 0}) := by
  classical
  have hρ_pos : 0 < ρ := hrNeg.trans hrNeg_ρ
  let ann : Set ℂ := {w₁ : ℂ | rNeg < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < rPos}
  have hann_o : IsOpen ann := isOpen_Ioo.preimage (continuous_id.sub continuous_const).norm
  have hsph_ann : Metric.sphere c₂ ρ ⊆ ann := fun ζ hζ ↦ by
    rw [Metric.mem_sphere, dist_eq_norm] at hζ
    exact ⟨hζ.symm ▸ hrNeg_ρ, hζ.symm ▸ hρrPos⟩
  -- Negative Laurent-type moments `H_entry m j z' = a_{-m - 1 - j}(z')` on `U`
  let H_entry : ℕ → ℕ → (ℂ × E) → ℂ := fun m j z' ↦
    (2 * π * I : ℂ)⁻¹ * ∮ ζ in C(c₂, ρ), (ζ - c₂) ^ (m + j) * f (ζ, z')
  have hH_an : ∀ m j : ℕ, AnalyticOnNhd ℂ (H_entry m j) U := by
    intro m j
    refine AnalyticOnNhd.mul analyticOnNhd_const ?_
    have hint_an : AnalyticOnNhd ℂ
        (fun p : (ℂ × E) × ℂ ↦ (p.2 - c₂) ^ (m + j) * f (p.2, p.1))
        (U ×ˢ Metric.sphere c₂ |ρ|) := by
      rw [abs_of_pos hρ_pos]
      intro ⟨z', ζ⟩ ⟨hz', hζ⟩
      have h1 : AnalyticAt ℂ (fun p : (ℂ × E) × ℂ ↦ (p.2 - c₂) ^ (m + j)) (z', ζ) :=
        ((analyticAt_snd.sub analyticAt_const).pow (m + j))
      have h2 : AnalyticAt ℂ (fun p : (ℂ × E) × ℂ ↦ f (p.2, p.1)) (z', ζ) :=
        (hf (ζ, z') ⟨hsph_ann hζ, hz'⟩).comp_of_eq (analyticAt_snd.prod analyticAt_fst) rfl
      exact h1.mul h2
    exact TauCeti.analyticOnNhd_circleIntegral hint_an
  -- All `(k + 1) × (k + 1)` minors vanish on `U`
  have hminor_kp1 : ∀ (rows : Fin (k + 1) → ℕ), ∀ z' ∈ U,
      (Matrix.of fun s j : Fin (k + 1) ↦ H_entry (rows s) (j : ℕ) z').det = 0 := by
    intro rows z' hz'
    let g_det : (ℂ × E) → ℂ := fun w ↦
      (Matrix.of fun s j : Fin (k + 1) ↦ H_entry (rows s) (j : ℕ) w).det
    have hg_an : AnalyticOnNhd ℂ g_det U :=
      analyticOnNhd_matrix_det fun s j ↦ hH_an (rows s) (j : ℕ)
    have hg_U₁ : ∀ w ∈ U₁, g_det w = 0 := by
      intro w hw
      obtain ⟨Q, hQne, hQdeg, ψ, hψ_an, hψ_eq⟩ := hmult w hw
      let q_vec : Fin (k + 1) → ℂ := fun j ↦ Q.coeff (j : ℕ)
      have hq_ne : q_vec ≠ 0 := by
        intro h0
        have hlt : Q.natDegree < k + 1 := Nat.lt_succ_of_le hQdeg
        have hcoeff0 : Q.coeff Q.natDegree = 0 := by
          simpa [q_vec] using congr_fun h0 ⟨Q.natDegree, hlt⟩
        exact Q.leadingCoeff_ne_zero.mpr hQne hcoeff0
      refine matrix_det_eq_zero_of_mulVec_eq_zero _ hq_ne ?_
      ext s
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      have h_id :
          (∑ j : Fin (k + 1), H_entry (rows s) (j : ℕ) w * q_vec j) =
            (2 * π * I : ℂ)⁻¹ * ∮ ζ in C(c₂, ρ), (ζ - c₂) ^ rows s * ψ ζ := by
        have h_sph : EqOn (fun ζ ↦ (ζ - c₂) ^ rows s * ψ ζ)
            (fun ζ ↦ ∑ j : Fin (k + 1), q_vec j * ((ζ - c₂) ^ (rows s + (j : ℕ)) * f (ζ, w)))
            (Metric.sphere c₂ ρ) := by
          intro ζ hζ
          have hζ_ann := hsph_ann hζ
          dsimp only
          rw [hψ_eq ζ hζ_ann.1 hζ_ann.2]
          have hQ_sum : Q.eval (ζ - c₂) = ∑ j : Fin (k + 1), q_vec j * (ζ - c₂) ^ (j : ℕ) := by
            rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQdeg),
              Finset.sum_fin_eq_sum_range]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            simp [q_vec, hj]
          rw [hQ_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [pow_add]
          ring
        rw [circleIntegral.integral_congr hρ_pos.le h_sph]
        have hi_j : ∀ j ∈ (Finset.univ : Finset (Fin (k + 1))),
            CircleIntegrable (fun ζ ↦ q_vec j * ((ζ - c₂) ^ (rows s + (j : ℕ)) * f (ζ, w)))
              c₂ ρ := by
          intro j _
          refine ContinuousOn.circleIntegrable hρ_pos.le ?_
          refine continuousOn_const.mul (ContinuousOn.mul ?_ ?_)
          · exact ((continuous_id.sub continuous_const).pow _).continuousOn
          · refine hf.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn ?_
            intro ζ hζ
            exact ⟨hsph_ann hζ, hU₁_sub hw⟩
        rw [circleIntegral.integral_fun_sum hi_j, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [circleIntegral.integral_const_mul]
        simp only [H_entry]
        ring
      rw [h_id]
      have hψ_zero : (∮ ζ in C(c₂, ρ), (ζ - c₂) ^ rows s * ψ ζ) = 0 := by
        have hball_sub : Metric.closedBall c₂ ρ ⊆ Metric.ball c₂ rPos :=
          Metric.closedBall_subset_ball hρrPos
        have hdc : DiffContOnCl ℂ (fun ζ ↦ (ζ - c₂) ^ rows s * ψ ζ) (Metric.ball c₂ ρ) := by
          refine ⟨?_, ?_⟩
          · intro ζ hζ
            have hψ_diff := (hψ_an ζ (Metric.ball_subset_ball hρrPos.le hζ)).differentiableAt
            exact (((differentiableAt_id.sub (differentiableAt_const _)).pow _).mul
              hψ_diff).differentiableWithinAt
          · rw [closure_ball c₂ hρ_pos.ne']
            intro ζ hζ
            exact (((continuousAt_id.sub continuousAt_const).pow _).mul
              ((hψ_an ζ (hball_sub hζ)).continuousAt)).continuousWithinAt
        exact hdc.circleIntegral_eq_zero hρ_pos.le
      rw [hψ_zero, mul_zero]
    obtain ⟨w₀, hw₀⟩ := hU₁ne
    have hev0 : g_det =ᶠ[𝓝 w₀] 0 :=
      Filter.eventually_of_mem (hU₁o.mem_nhds hw₀) hg_U₁
    exact hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUconn (hU₁_sub hw₀) hev0 hz'
  -- Construct analytic coefficients `b j : (ℂ × E) → ℂ` (`0 ≤ j ≤ k`)
  obtain ⟨b, hb_an, ⟨j_star, z'_2, hz'_2, hb_nz⟩, hb_rel⟩ :=
    exists_hankel_annihilator hUne k H_entry hH_an hminor_kp1
  -- Define `P(w₁, z') = ∑ j, b j z' * (w₁ - c₂)^j`
  let P : ℂ × (ℂ × E) → ℂ := fun q ↦ ∑ j : Fin (k + 1), b j q.2 * (q.1 - c₂) ^ (j : ℕ)
  have hP_an : AnalyticOnNhd ℂ P (Metric.ball c₂ rPos ×ˢ U) := by
    refine analyticOnNhd_finset_sum fun j _ ↦ ?_
    refine AnalyticOnNhd.mul ?_ ?_
    · exact fun q hq ↦ (hb_an j q.2 hq.2).comp_of_eq analyticAt_snd rfl
    · exact ((analyticOnNhd_fst.sub analyticOnNhd_const).pow (j : ℕ))
  have hP_ne : ∃ q ∈ Metric.ball c₂ rPos ×ˢ U, P q ≠ 0 := by
    let Q_z₂ : Polynomial ℂ :=
      ∑ j ∈ (Finset.univ : Finset (Fin (k + 1))), Polynomial.C (b j z'_2) * Polynomial.X ^ (j : ℕ)
    have hP_poly_nz : Q_z₂ ≠ 0 := by
      intro h0
      have hc0 : (Polynomial.lcoeff ℂ (j_star : ℕ)) Q_z₂ = 0 := by simp [h0]
      simp only [Q_z₂, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero] at hc0
      have hsum_one : (∑ j : Fin (k + 1), if (j_star : ℕ) = (j : ℕ) then b j z'_2 else 0) =
          b j_star z'_2 := by
        rw [Finset.sum_eq_single j_star]
        · simp
        · intro j _ hj
          have hne : (j_star : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ j_star) hmem
      rw [hsum_one] at hc0
      exact hb_nz hc0
    have hrPos_pos : 0 < rPos := hρ_pos.trans hρrPos
    obtain ⟨w₁, hw₁, hQw₁⟩ := exists_ne_zero_of_analytic_ball_poly Q_z₂ hP_poly_nz c₂ hrPos_pos
    refine ⟨(w₁, z'_2), ⟨hw₁, hz'_2⟩, ?_⟩
    have hQ_eval : Q_z₂.eval (w₁ - c₂) = P (w₁, z'_2) := by
      change (Polynomial.evalRingHom (w₁ - c₂)) Q_z₂ = P (w₁, z'_2)
      simp only [Q_z₂, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, P]
    rwa [← hQ_eval]
  -- Define `G` on `ball c₂ ρ ×ˢ U` via Cauchy integral on `C(c₂, ρ)`
  let G : ℂ × (ℂ × E) → ℂ := fun q ↦
    (2 * π * I : ℂ)⁻¹ * ∮ ζ in C(c₂, ρ), (ζ - q.1)⁻¹ * (P (ζ, q.2) * f (ζ, q.2))
  have hG_an : AnalyticOnNhd ℂ G (Metric.ball c₂ ρ ×ˢ U) := by
    refine AnalyticOnNhd.mul analyticOnNhd_const ?_
    have hint_an : AnalyticOnNhd ℂ
        (fun p : (ℂ × (ℂ × E)) × ℂ ↦ (p.2 - p.1.1)⁻¹ * (P (p.2, p.1.2) * f (p.2, p.1.2)))
        ((Metric.ball c₂ ρ ×ˢ U) ×ˢ Metric.sphere c₂ |ρ|) := by
      rw [abs_of_pos hρ_pos]
      intro ⟨⟨w₁, z'⟩, ζ⟩ ⟨⟨hw₁, hz'⟩, hζ⟩
      have hne : ζ - w₁ ≠ 0 := by
        intro h0
        have : ζ = w₁ := sub_eq_zero.mp h0
        subst this
        rw [Metric.mem_sphere, dist_eq_norm] at hζ
        rw [Metric.mem_ball, dist_eq_norm] at hw₁
        linarith
      have h1 : AnalyticAt ℂ (fun p : (ℂ × (ℂ × E)) × ℂ ↦ (p.2 - p.1.1)⁻¹) ((w₁, z'), ζ) :=
        (analyticAt_snd.sub (analyticAt_fst.comp_of_eq analyticAt_fst rfl)).inv hne
      have h2 : AnalyticAt ℂ (fun p : (ℂ × (ℂ × E)) × ℂ ↦ P (p.2, p.1.2)) ((w₁, z'), ζ) :=
        (hP_an (ζ, z') ⟨by
          rw [Metric.mem_ball, dist_eq_norm]
          rw [Metric.mem_sphere, dist_eq_norm] at hζ
          linarith, hz'⟩).comp_of_eq
          (analyticAt_snd.prod (analyticAt_snd.comp_of_eq analyticAt_fst rfl)) rfl
      have h3 : AnalyticAt ℂ (fun p : (ℂ × (ℂ × E)) × ℂ ↦ f (p.2, p.1.2)) ((w₁, z'), ζ) :=
        (hf (ζ, z') ⟨hsph_ann hζ, hz'⟩).comp_of_eq
          (analyticAt_snd.prod (analyticAt_snd.comp_of_eq analyticAt_fst rfl)) rfl
      exact h1.mul (h2.mul h3)
    exact TauCeti.analyticOnNhd_circleIntegral hint_an
  -- Show `G = P * f` on `{w₁ | rNeg < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < ρ} ×ˢ U`
  have hG_eq_overlap : ∀ q ∈ ({w₁ : ℂ | rNeg < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < ρ} ×ˢ U),
      G q = P q * f q := by
    intro ⟨w₁, z'⟩ ⟨⟨hrNeg_w₁, hw₁_ρ⟩, hz'⟩
    let r₀' : ℝ := (rNeg + ‖w₁ - c₂‖) / 2
    have hrNeg_r₀' : rNeg < r₀' := by dsimp [r₀']; linarith
    have hr₀'_w₁ : r₀' < ‖w₁ - c₂‖ := by dsimp [r₀']; linarith
    have hr₀'_pos : 0 < r₀' := hrNeg.trans hrNeg_r₀'
    have hg_an : AnalyticOnNhd ℂ (fun ζ ↦ P (ζ, z') * f (ζ, z')) ann := by
      intro ζ hζ
      have hζ_ball : ζ ∈ Metric.ball c₂ rPos := by
        rw [Metric.mem_ball, dist_eq_norm]; exact hζ.2
      have hP_at : AnalyticAt ℂ (fun ζ ↦ P (ζ, z')) ζ :=
        (hP_an (ζ, z') ⟨hζ_ball, hz'⟩).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
      have hf_at : AnalyticAt ℂ (fun ζ ↦ f (ζ, z')) ζ :=
        (hf (ζ, z') ⟨hζ, hz'⟩).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
      exact hP_at.mul hf_at
    have hcif := annulus_cauchy_integral_formula hrNeg hrNeg_r₀' hr₀'_w₁ hw₁_ρ hρrPos hg_an
    have hinner_zero :
        (∮ ζ in C(c₂, r₀'), (ζ - w₁)⁻¹ * (P (ζ, z') * f (ζ, z'))) = 0 := by
      refine circleIntegral_inner_annulus_eq_zero hr₀'_pos hr₀'_w₁ (hg_an.continuousOn.mono ?_) ?_
      · intro ζ hζ
        rw [Metric.mem_sphere, dist_eq_norm] at hζ
        exact ⟨hζ.symm ▸ hrNeg_r₀', hζ.symm ▸ (hr₀'_w₁.trans (hw₁_ρ.trans hρrPos))⟩
      · intro m
        have hrew : EqOn (fun ζ ↦ (ζ - c₂) ^ m * (P (ζ, z') * f (ζ, z')))
            (fun ζ ↦ ∑ j : Fin (k + 1), b j z' * ((ζ - c₂) ^ (m + j) * f (ζ, z')))
            (Metric.closedBall c₂ ρ \ Metric.ball c₂ r₀') := by
          intro ζ _
          simp only [P, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [pow_add]
          ring
        have h_shift :
            (∮ ζ in C(c₂, r₀'), (ζ - c₂) ^ m * (P (ζ, z') * f (ζ, z'))) =
              ∮ ζ in C(c₂, ρ), (ζ - c₂) ^ m * (P (ζ, z') * f (ζ, z')) := by
          refine (Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr₀'_pos
            (hr₀'_w₁.trans hw₁_ρ).le Set.countable_empty ?_ ?_).symm
          · refine (((continuous_id.sub continuous_const).pow m).continuousOn.mul
              (hg_an.continuousOn.mono ?_))
            intro ζ ⟨hζ_le, hζ_lt⟩
            rw [Metric.mem_closedBall, dist_eq_norm] at hζ_le
            rw [Metric.mem_ball, dist_eq_norm, not_lt] at hζ_lt
            exact ⟨hrNeg_r₀'.trans_le hζ_lt, hζ_le.trans_lt hρrPos⟩
          · intro ζ ⟨⟨hζ_lt, hζ_nle⟩, _⟩
            rw [Metric.mem_ball, dist_eq_norm] at hζ_lt
            rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hζ_nle
            exact ((differentiableAt_id.sub (differentiableAt_const _)).pow m).mul
              (hg_an ζ ⟨hrNeg_r₀'.trans hζ_nle, hζ_lt.trans hρrPos⟩).differentiableAt
        rw [h_shift]
        have hrew_ρ : EqOn (fun ζ ↦ (ζ - c₂) ^ m * (P (ζ, z') * f (ζ, z')))
            (fun ζ ↦ ∑ j : Fin (k + 1), b j z' * ((ζ - c₂) ^ (m + j) * f (ζ, z')))
            (Metric.sphere c₂ ρ) := fun ζ hζ ↦ hrew ⟨Metric.sphere_subset_closedBall hζ, by
          rw [Metric.mem_sphere] at hζ
          rw [Metric.mem_ball, hζ, not_lt]
          exact (hr₀'_w₁.trans hw₁_ρ).le⟩
        rw [circleIntegral.integral_congr hρ_pos.le hrew_ρ]
        have hi_j : ∀ j ∈ (Finset.univ : Finset (Fin (k + 1))),
            CircleIntegrable (fun ζ ↦ b j z' * ((ζ - c₂) ^ (m + (j : ℕ)) * f (ζ, z')))
              c₂ ρ := fun j _ ↦ by
          refine ContinuousOn.circleIntegrable hρ_pos.le
            (continuousOn_const.mul (ContinuousOn.mul ?_ ?_))
          · exact ((continuous_id.sub continuous_const).pow _).continuousOn
          · refine hf.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn ?_
            intro ζ hζ; exact ⟨hsph_ann hζ, hz'⟩
        rw [circleIntegral.integral_fun_sum hi_j]
        have hsum_b : (∑ j : Fin (k + 1),
            ∮ ζ in C(c₂, ρ), b j z' * ((ζ - c₂) ^ (m + (j : ℕ)) * f (ζ, z'))) =
            (2 * π * I : ℂ) * ∑ j : Fin (k + 1), H_entry m (j : ℕ) z' * b j z' := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [circleIntegral.integral_const_mul]
          simp only [H_entry]
          have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
          field_simp [h2pi]
        rw [hsum_b, hb_rel m z' hz', mul_zero]
    rw [hinner_zero, sub_zero] at hcif
    have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    dsimp only [G]
    rw [← hcif]
    field_simp [h2pi]
  -- Glue `G` on `ball c₂ ρ ×ˢ U` and `P * f` on `ann ×ˢ U` to `G_tilde` on `ball c₂ rPos ×ˢ U`
  let G_tilde : ℂ × (ℂ × E) → ℂ := fun q ↦
    if ‖q.1 - c₂‖ < ρ then G q else P q * f q
  have hG_tilde_eq_G : EqOn G_tilde G (Metric.ball c₂ ρ ×ˢ U) := by
    intro q hq
    have hw₁ : ‖q.1 - c₂‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hq.1
    simp [G_tilde, hw₁]
  have hG_tilde_eq_Pf : EqOn G_tilde (fun q ↦ P q * f q) (ann ×ˢ U) := by
    intro q hq
    by_cases hlt : ‖q.1 - c₂‖ < ρ
    · simp only [G_tilde, hlt, ↓reduceIte]
      exact hG_eq_overlap q ⟨⟨hq.1.1, hlt⟩, hq.2⟩
    · simp only [G_tilde, hlt, ↓reduceIte]
  have hG_tilde_an : AnalyticOnNhd ℂ G_tilde (Metric.ball c₂ rPos ×ˢ U) := by
    intro ⟨w₁, z'⟩ ⟨hw₁, hz'⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw₁
    by_cases hlt : ‖w₁ - c₂‖ < ρ
    · have hmem : (w₁, z') ∈ Metric.ball c₂ ρ ×ˢ U :=
        ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact hlt, hz'⟩
      exact (hG_an (w₁, z') hmem).congr
        (Filter.eventually_of_mem ((isOpen_ball.prod hUo).mem_nhds hmem) fun p hp ↦
          (hG_tilde_eq_G hp).symm)
    · have hmem : (w₁, z') ∈ ann ×ˢ U := ⟨⟨hrNeg_ρ.trans_le (not_lt.mp hlt), hw₁⟩, hz'⟩
      have hPf_an : AnalyticAt ℂ (fun p ↦ P p * f p) (w₁, z') :=
        (hP_an (w₁, z') ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact hw₁, hz'⟩).mul
          (hf (w₁, z') hmem)
      exact hPf_an.congr
        (Filter.eventually_of_mem ((hann_o.prod hUo).mem_nhds hmem) fun p hp ↦
          (hG_tilde_eq_Pf hp).symm)
  -- Assemble all conclusions
  let Ω : Set (ℂ × (ℂ × E)) := Metric.ball c₂ rPos ×ˢ U
  let Z_P : Set (ℂ × (ℂ × E)) := {q ∈ Ω | P q = 0}
  have hΩo : IsOpen Ω := isOpen_ball.prod hUo
  have hΩconn : IsPreconnected Ω :=
    ((convex_ball c₂ rPos).isConnected
      (nonempty_ball.mpr (hρ_pos.trans hρrPos))).isPreconnected.prod hUconn
  refine ⟨P, G_tilde, hP_an, hG_tilde_an, hP_ne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h_eq : Ω \ Z_P = {q ∈ Ω | P q ≠ 0} := by
      ext q; simp only [Z_P, Set.mem_sdiff, Set.mem_sep_iff]; tauto
    rw [h_eq]
    exact hP_an.continuousOn.isOpen_inter_preimage hΩo isOpen_ne
  · exact zeroSet_interior_eq_empty hP_an hΩconn hP_ne
  · intro _ _ μ _
    exact zeroSet_measure_eq_zero hP_an hΩconn hP_ne
  · intro q hq
    exact (hG_tilde_eq_Pf hq).symm
  · have hG_mero := Complex.isMeromorphicExtOn_of_analyticOnNhd hG_tilde_an hΩo
    have hmero := hG_mero.div_of_analyticOnNhd_of_isPreconnected hΩconn hP_an hP_ne
    simpa [Z_P] using hmero
  · intro q ⟨hq_ann, hq_nZ⟩
    have hq_Ω : q ∈ Ω := ⟨by
      rw [Metric.mem_ball, dist_eq_norm]; exact hq_ann.1.2, hq_ann.2⟩
    have hPq_ne : P q ≠ 0 := fun h0 ↦ hq_nZ ⟨hq_Ω, h0⟩
    dsimp only
    rw [hG_tilde_eq_Pf hq_ann]
    field_simp [hPq_ne]

end PaperLib.SeveralComplexVariables
