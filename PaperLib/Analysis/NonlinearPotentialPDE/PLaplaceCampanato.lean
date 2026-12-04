/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplaceCompare

import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative
import TauCeti.Analysis.SpecificLimits.DecayIteration
import TauCeti.MeasureTheory.Function.Campanato
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Local `C^{1,α}` Regularity for Metric `p`-Laplace Equations with Lipschitz Coefficients

Given a weak `W^{1,p}` solution `u` (`1 < p < ∞`) of the divergence-form metric `p`-Laplace
equation `-div(ρ(x) A_{G(x)}(∇u)) = f(x)` on `B_R(x₀) ⊂ ℝ^{n+1}`, with bounded positive
Lipschitz weight `ρ`, uniformly elliptic symmetric Lipschitz metric tensor `G`, and bounded
measurable forcing `f`, we prove that `u` agrees a.e. on `B_{R/2}(x₀)` with a `C^{1,α}` function
`v` whose classical gradient `∇v` is `α`-Hölder continuous on `B_{R/2}(x₀)` for a universal
exponent `α(n, p) ∈ (0, 1)`.

## Main declarations

* `TauCeti.PDE.exists_metricPLaplace_growth_and_excess`: one-ball growth and excess decay for
  `∫_{B_ρ(z)} ‖∇u‖^p` and `∫_{B_ρ(z)} ‖∇u - (∇u)_{B_ρ}‖^p` on concentric balls.
* `TauCeti.PDE.exists_contDiffOn_one_holder_grad_of_weakMetricPLaplace`: interior `C^{1,α}`
  regularity on `ball x₀ (R / 2)` with universal exponent `α(n, p) ∈ (0, 1)`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology TopologicalSpace
open TauCeti.MeasureTheory
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti.PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-! ### 1. Ball-measure, `L^p`-average, and determinant helpers -/

section Helpers

private lemma add_rpow_le_two_rpow_add {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
  have hmax : a + b ≤ 2 * max a b := by
    linarith [le_max_left a b, le_max_right a b]
  have h1 : (a + b) ^ p ≤ (2 * max a b) ^ p :=
    Real.rpow_le_rpow (add_nonneg ha hb) hmax hp.le
  rw [Real.mul_rpow two_pos.le (le_max_of_le_left ha)] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg two_pos.le p))
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab]; exact le_add_of_nonneg_left (Real.rpow_nonneg ha p)
  · rw [max_eq_left hba]; exact le_add_of_nonneg_right (Real.rpow_nonneg hb p)

private lemma integrableOn_norm_gradient_rpow_of_subset {p : ℝ} (hp : 0 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {Ω : Opens E} (u : W1p volume Ω (ENNReal.ofReal p))
    {s : Set E} (hs : s ⊆ (Ω : Set E)) :
    IntegrableOn (fun x ↦ ‖W1p.gradient u x‖ ^ p) s volume := by
  have hΩ : IntegrableOn (fun x ↦ ‖W1p.gradient u x‖ ^ p) (Ω : Set E) volume := by
    change Integrable _ (volume.restrict (Ω : Set E))
    simpa only [ENNReal.toReal_ofReal hp.le] using
      (Lp.memLp (W1p.gradient u)).integrable_norm_rpow
        (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  exact hΩ.mono_set hs

private lemma integrableOn_norm_sub_rpow_of_subset {p : ℝ} (hp : 0 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {Ω : Opens E} (u : W1p volume Ω (ENNReal.ofReal p))
    {s : Set E} (hs : s ⊆ (Ω : Set E)) (hs_fin : (volume : Measure E) s ≠ ⊤) (ξ : E) :
    IntegrableOn (fun x ↦ ‖W1p.gradient u x - ξ‖ ^ p) s volume := by
  have : IsFiniteMeasure ((volume : Measure E).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hs_fin.lt_top⟩
  have hlp : MemLp (fun x ↦ W1p.gradient u x - ξ) (ENNReal.ofReal p) (volume.restrict s) :=
    ((Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono_set volume hs)).sub
      (memLp_const ξ)
  change Integrable _ (volume.restrict s)
  simpa only [ENNReal.toReal_ofReal hp.le] using
    hlp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top

private lemma restrict_closedBall_eq_restrict_ball (z : E) (r : ℝ) :
    (volume : Measure E).restrict (closedBall z r) =
      (volume : Measure E).restrict (ball z r) :=
  Measure.restrict_congr_set <| ae_eq_set.mpr
    ⟨by rw [closedBall_sdiff_ball]; exact Measure.addHaar_sphere volume z r,
      by rw [sdiff_eq_empty.mpr ball_subset_closedBall, measure_empty]⟩

private lemma volume_real_ball_eq (z : E) {r : ℝ} (hr : 0 < r) :
    (volume : Measure E).real (ball z r) =
      r ^ ((n : ℝ) + 1) * (volume : Measure E).real (ball (0 : E) 1) := by
  have hdim : Module.finrank ℝ E = n + 1 := finrank_euclideanSpace_fin
  rw [measureReal_def, volume.addHaar_ball_of_pos z hr, hdim, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le (n + 1)), ← measureReal_def,
    ← Real.rpow_natCast r (n + 1)]
  norm_cast

private lemma setAverage_norm_le_rpow_setAverage_rpow {F : Type*} [NormedAddCommGroup F]
    {p : ℝ} (hp : 1 < p) {s : Set E}
    (hs_pos : 0 < (volume : Measure E).real s) (hs_fin : (volume : Measure E) s ≠ ⊤)
    {g : E → F} (hg : MemLp g (ENNReal.ofReal p) (volume.restrict s)) :
    ⨍ x in s, ‖g x‖ ≤ (⨍ x in s, ‖g x‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set q : ℝ := p / (p - 1)
  have hq1 : 1 < q := by dsimp only [q]; rw [one_lt_div hp1]; linarith
  have hconj : Real.HolderConjugate q p :=
    Real.holderConjugate_iff.mpr ⟨hq1, by dsimp only [q]; field_simp [hp0.ne', hp1.ne']; ring⟩
  have : IsFiniteMeasure ((volume : Measure E).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hs_fin.lt_top⟩
  have hhold : ∫ x in s, (1 : ℝ) * ‖g x‖ ≤
      (∫ _ in s, (1 : ℝ) ^ q) ^ (1 / q) * (∫ x in s, ‖g x‖ ^ p) ^ (1 / p) :=
    integral_mul_le_Lp_mul_Lq_of_nonneg hconj
      (Eventually.of_forall fun (_ : E) ↦ zero_le_one)
      (Eventually.of_forall fun x ↦ norm_nonneg (g x))
      (memLp_const (1 : ℝ)) hg.norm
  simp only [one_mul, Real.one_rpow, setIntegral_const, smul_eq_mul, mul_one] at hhold
  have hq_exp : 1 / q = 1 - 1 / p := by dsimp only [q]; field_simp [hp0.ne', hp1.ne']
  have havg_eq : (volume : Measure E).real s ^ (1 / q) / (volume : Measure E).real s =
      ((volume : Measure E).real s)⁻¹ ^ (1 / p) := by
    rw [hq_exp, Real.rpow_sub hs_pos, Real.rpow_one, div_div, mul_comm, ← div_div,
      div_self hs_pos.ne', Real.inv_rpow hs_pos.le, one_div]
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  calc ((volume : Measure E).real s)⁻¹ * ∫ x in s, ‖g x‖
      ≤ ((volume : Measure E).real s)⁻¹ *
          ((volume : Measure E).real s ^ (1 / q) * (∫ x in s, ‖g x‖ ^ p) ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left hhold (inv_nonneg.mpr hs_pos.le)
    _ = ((volume : Measure E).real s ^ (1 / q) / (volume : Measure E).real s) *
          (∫ x in s, ‖g x‖ ^ p) ^ (1 / p) := by ring
    _ = ((volume : Measure E).real s)⁻¹ ^ (1 / p) * (∫ x in s, ‖g x‖ ^ p) ^ (1 / p) := by
        rw [havg_eq]
    _ = (((volume : Measure E).real s)⁻¹ * ∫ x in s, ‖g x‖ ^ p) ^ (1 / p) := by
        rw [← Real.mul_rpow (inv_nonneg.mpr hs_pos.le)
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]

private lemma integral_norm_sub_setAverage_rpow_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {p : ℝ} (hp : 1 < p) {s : Set E}
    (hs_pos : 0 < (volume : Measure E).real s) (hs_fin : (volume : Measure E) s ≠ ⊤)
    {g : E → F} (hg : MemLp g (ENNReal.ofReal p) (volume.restrict s)) (ξ : F) :
    ∫ x in s, ‖g x - ⨍ y in s, g y‖ ^ p ≤
      (2 : ℝ) ^ (p + 1) * ∫ x in s, ‖g x - ξ‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have : IsFiniteMeasure ((volume : Measure E).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hs_fin.lt_top⟩
  have hsub_lp : MemLp (fun x ↦ g x - ξ) (ENNReal.ofReal p) (volume.restrict s) :=
    hg.sub (memLp_const ξ)
  have havg_lp : MemLp (fun x ↦ g x - ⨍ y in s, g y) (ENNReal.ofReal p) (volume.restrict s) :=
    hg.sub (memLp_const _)
  have hint_sub : IntegrableOn (fun x ↦ ‖g x - ξ‖ ^ p) s volume := by
    change Integrable _ (volume.restrict s)
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      hsub_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hint_avg : IntegrableOn (fun x ↦ ‖g x - ⨍ y in s, g y‖ ^ p) s volume := by
    change Integrable _ (volume.restrict s)
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      havg_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have havg_sub : (⨍ y in s, g y) - ξ = ⨍ y in s, (g y - ξ) := by
    have h1 : IntegrableOn g s volume :=
      hg.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le)
    rw [setAverage_eq, setAverage_eq, integral_sub h1 (integrableOn_const hs_fin),
      setIntegral_const, smul_sub, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]
  have hnorm_avg : ‖(⨍ y in s, g y) - ξ‖ ≤ (⨍ y in s, ‖g y - ξ‖ ^ p) ^ (1 / p) := by
    rw [havg_sub]
    calc ‖⨍ y in s, (g y - ξ)‖
        ≤ ⨍ y in s, ‖g y - ξ‖ := by
          rw [setAverage_eq, setAverage_eq, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr hs_pos.le), smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
            (inv_nonneg.mpr hs_pos.le)
      _ ≤ (⨍ y in s, ‖g y - ξ‖ ^ p) ^ (1 / p) :=
          setAverage_norm_le_rpow_setAverage_rpow hp hs_pos hs_fin hsub_lp
  have havg_pow : (volume : Measure E).real s * ‖(⨍ y in s, g y) - ξ‖ ^ p ≤
      ∫ y in s, ‖g y - ξ‖ ^ p := by
    have h1 := Real.rpow_le_rpow (norm_nonneg _) hnorm_avg hp0.le
    rw [← Real.rpow_mul (by
      rw [setAverage_eq, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hs_pos.le)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)),
      one_div_mul_cancel hp0.ne', Real.rpow_one] at h1
    conv_rhs at h1 => rw [setAverage_eq, smul_eq_mul]
    have h2 := mul_le_mul_of_nonneg_left h1 hs_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul] at h2
  have hpt : ∀ x, ‖g x - ⨍ y in s, g y‖ ^ p ≤
      (2 : ℝ) ^ p * (‖g x - ξ‖ ^ p + ‖(⨍ y in s, g y) - ξ‖ ^ p) := fun x ↦ by
    have htri : ‖g x - ⨍ y in s, g y‖ ≤ ‖g x - ξ‖ + ‖(⨍ y in s, g y) - ξ‖ := by
      have : g x - ⨍ y in s, g y = (g x - ξ) - ((⨍ y in s, g y) - ξ) := by abel
      rw [this]; exact norm_sub_le _ _
    exact (Real.rpow_le_rpow (norm_nonneg _) htri hp0.le).trans
      (add_rpow_le_two_rpow_add (norm_nonneg _) (norm_nonneg _) hp0)
  have hmono := integral_mono_ae hint_avg
    ((hint_sub.add (integrableOn_const hs_fin)).const_mul ((2 : ℝ) ^ p))
    (Eventually.of_forall hpt)
  simp only [Pi.add_apply] at hmono
  rw [integral_const_mul, integral_add hint_sub (integrableOn_const hs_fin),
    setIntegral_const, smul_eq_mul] at hmono
  have h2p1 : (2 : ℝ) ^ p * 2 = (2 : ℝ) ^ (p + 1) := by
    rw [← Real.rpow_add_one two_ne_zero p]
  calc ∫ x in s, ‖g x - ⨍ y in s, g y‖ ^ p
      ≤ (2 : ℝ) ^ p * ((∫ x in s, ‖g x - ξ‖ ^ p) + ∫ x in s, ‖g x - ξ‖ ^ p) :=
        hmono.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl havg_pow) (by positivity))
    _ = (2 : ℝ) ^ (p + 1) * ∫ x in s, ‖g x - ξ‖ ^ p := by rw [← h2p1]; ring

/-- From `√m_G ‖ξ‖ ≤ ‖R ξ‖`, the inverse determinant satisfies
`|det R|⁻¹ ≤ m_G ^ (-(n + 1) / 2)`. -/
private lemma det_inv_le_of_sqrt_lower {m_G : ℝ} (hmG : 0 < m_G) (R : E ≃L[ℝ] E)
    (hR_lo : ∀ ξ, √m_G * ‖ξ‖ ≤ ‖R ξ‖) :
    |LinearMap.det (R : E →ₗ[ℝ] E)|⁻¹ ≤ m_G ^ (-((n : ℝ) + 1) / 2) := by
  have hsub : R ⁻¹' ball (0 : E) 1 ⊆ ball (0 : E) (1 / √m_G) := by
    intro y hy
    simp only [mem_preimage, mem_ball, dist_zero_right] at hy ⊢
    have h1 := hR_lo y
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr hmG), mul_comm]
    exact h1.trans_lt hy
  have hvol_eq : |LinearMap.det (R : E →ₗ[ℝ] E)| *
      (volume : Measure E).real (R ⁻¹' ball (0 : E) 1) =
      (volume : Measure E).real (ball (0 : E) 1) := by
    have h := setIntegral_comp_continuousLinearEquiv (mu := (volume : Measure E))
      R (ball (0 : E) 1) (fun _ ↦ (1 : ℝ))
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using h
  have hvol_pos : 0 < (volume : Measure E).real (ball (0 : E) 1) :=
    measureReal_ball_pos volume 0 one_pos
  have hdet_pos : 0 < |LinearMap.det (R : E →ₗ[ℝ] E)| := by
    by_contra hle; push Not at hle
    have h0 : |LinearMap.det (R : E →ₗ[ℝ] E)| = 0 := le_antisymm hle (abs_nonneg _)
    rw [h0, zero_mul] at hvol_eq; linarith
  have hmono : (volume : Measure E).real (R ⁻¹' ball (0 : E) 1) ≤
      (volume : Measure E).real (ball (0 : E) (1 / √m_G)) :=
    measureReal_mono hsub measure_ball_lt_top.ne
  rw [volume_real_ball_eq (n := n) 0 (div_pos one_pos (Real.sqrt_pos.mpr hmG))] at hmono
  have hpre_eq : (volume : Measure E).real (R ⁻¹' ball (0 : E) 1) =
      |LinearMap.det (R : E →ₗ[ℝ] E)|⁻¹ * (volume : Measure E).real (ball (0 : E) 1) := by
    rw [← hvol_eq, inv_mul_cancel_left₀ hdet_pos.ne']
  rw [hpre_eq] at hmono
  have hinv_le : |LinearMap.det (R : E →ₗ[ℝ] E)|⁻¹ ≤ (1 / √m_G) ^ ((n : ℝ) + 1) :=
    le_of_mul_le_mul_right hmono hvol_pos
  have hpow_eq : (1 / √m_G) ^ ((n : ℝ) + 1) = m_G ^ (-((n : ℝ) + 1) / 2) := by
    rw [one_div, Real.inv_rpow (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hmG.le, ← Real.rpow_neg hmG.le]
    congr 1; ring
  rwa [hpow_eq] at hinv_le

end Helpers

/-! ### 2. Frozen-coefficient `p`-harmonic growth and excess decay -/

section FrozenDecay

private lemma abs_det_pos_of_equiv (R : E ≃L[ℝ] E) :
    0 < |LinearMap.det (R : E →ₗ[ℝ] E)| := by
  by_contra hle; push Not at hle
  have h0 : |LinearMap.det (R : E →ₗ[ℝ] E)| = 0 := le_antisymm hle (abs_nonneg _)
  have h := setIntegral_comp_continuousLinearEquiv (mu := (volume : Measure E))
    R (ball (0 : E) 1) (fun _ ↦ (1 : ℝ))
  simp only [setIntegral_const, smul_eq_mul, mul_one, h0, zero_mul] at h
  exact (measureReal_ball_pos volume (0 : E) one_pos).ne' h.symm

private lemma norm_rpow_le_of_sqrt_lower {p m_G : ℝ} (hp0 : 0 < p) (hmG : 0 < m_G)
    (R : E ≃L[ℝ] E) (hR_lo : ∀ ξ, √m_G * ‖ξ‖ ≤ ‖R ξ‖) (ξ : E) :
    ‖ξ‖ ^ p ≤ m_G ^ (-p / 2) * ‖R ξ‖ ^ p := by
  have hsm_pos : 0 < √m_G := Real.sqrt_pos.mpr hmG
  have hsqrt_m_inv : m_G ^ (-p / 2) * √m_G ^ p = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hmG.le, one_div_mul_eq_div,
      ← Real.rpow_add hmG, show -p / 2 + p / 2 = 0 by ring, Real.rpow_zero]
  have h1 : √m_G ^ p * ‖ξ‖ ^ p ≤ ‖R ξ‖ ^ p := by
    rw [← Real.mul_rpow hsm_pos.le (norm_nonneg _)]
    exact Real.rpow_le_rpow (by positivity) (hR_lo ξ) hp0.le
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hmG.le (-p / 2))
  rwa [← mul_assoc, hsqrt_m_inv, one_mul] at h2

private lemma ball_preimage_subset_of_upper {M_G : ℝ} (hMG_pos : 0 < M_G)
    (R : E ≃L[ℝ] E) (hR_hi : ∀ ξ, ‖R ξ‖ ≤ √M_G * ‖ξ‖) (z : E) (r : ℝ) :
    ball (R.symm z) (r / √M_G) ⊆ (preimageOpens R ⟨ball z r, isOpen_ball⟩ : Set E) := by
  rw [coe_preimageOpens]
  have hsM_pos : 0 < √M_G := Real.sqrt_pos.mpr hMG_pos
  intro y hy
  simp only [mem_preimage, TopologicalSpace.Opens.coe_mk, mem_ball, dist_eq_norm] at hy ⊢
  rw [← R.apply_symm_apply z, ← map_sub]
  have h1 := hR_hi (y - R.symm z)
  exact h1.trans_lt ((lt_div_iff₀ hsM_pos).mp hy |> fun h ↦ by linarith)

private lemma preimage_ball_subset_of_lower {m_G : ℝ} (hmG : 0 < m_G)
    (R : E ≃L[ℝ] E) (hR_lo : ∀ ξ, √m_G * ‖ξ‖ ≤ ‖R ξ‖) (z : E) (ρ : ℝ) :
    R ⁻¹' ball z ρ ⊆ ball (R.symm z) (ρ / √m_G) := by
  have hsm_pos : 0 < √m_G := Real.sqrt_pos.mpr hmG
  intro y hy
  simp only [mem_preimage, mem_ball, dist_eq_norm] at hy ⊢
  rw [lt_div_iff₀ hsm_pos, mul_comm]
  have h1 := hR_lo (y - R.symm z)
  rw [map_sub, R.apply_symm_apply z] at h1
  exact h1.trans_lt hy

/-- Energy bound for the pullback `w = h ∘ R` of a frozen `G(z)`-`p`-harmonic replacement `h`. -/
private lemma frozen_harmonic_energy
    {p M_G : ℝ} (hp : 1 < p) (hMG_pos : 0 < M_G)
    [Fact (1 ≤ ENNReal.ofReal p)] {z : E} {r : ℝ}
    {T : E →L[ℝ] E} (R : E ≃L[ℝ] E)
    (hR_sym : ∀ ξ η, ⟪R ξ, η⟫_ℝ = ⟪ξ, R η⟫_ℝ)
    (hR_hi : ∀ ξ, ‖R ξ‖ ≤ √M_G * ‖ξ‖)
    (hR_flux : ∀ ξ η,
      ⟪metricPLaplaceVec p T ξ, η⟫_ℝ = ⟪pLaplaceVec p (R ξ), R η⟫_ℝ)
    {u h : W1p volume ⟨ball z r, isOpen_ball⟩ (ENNReal.ofReal p)}
    (hbdry : h - u ∈ w1p0Submodule volume ⟨ball z r, isOpen_ball⟩ (ENNReal.ofReal p))
    (hh_harm : ∀ φ : W1p0 volume ⟨ball z r, isOpen_ball⟩ (ENNReal.ofReal p),
      ∫ x in ball z r, ⟪metricPLaplaceVec p T (W1p.gradient h x),
        W1p.gradient (φ : W1p volume ⟨ball z r, isOpen_ball⟩ (ENNReal.ofReal p)) x⟫_ℝ =
          0) :
    ∫ y in ball (R.symm z) (r / √M_G),
        ‖W1p.gradient (w1pCompEquiv ENNReal.ofReal_ne_top R h) y‖ ^ p ≤
      |LinearMap.det (R : E →ₗ[ℝ] E)|⁻¹ * M_G ^ (p / 2) *
        ∫ x in ball z r, ‖W1p.gradient u x‖ ^ p := by
  let B : Opens E := ⟨ball z r, isOpen_ball⟩
  let U : Opens E := preimageOpens R B
  let w : W1p volume U (ENNReal.ofReal p) := w1pCompEquiv ENNReal.ofReal_ne_top R h
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hsM_pos : 0 < √M_G := Real.sqrt_pos.mpr hMG_pos
  have hdet_pos : 0 < |LinearMap.det (R : E →ₗ[ℝ] E)| := abs_det_pos_of_equiv R
  have hball_U : ball (R.symm z) (r / √M_G) ⊆ (U : Set E) :=
    ball_preimage_subset_of_upper hMG_pos R hR_hi z r
  have hgw : (W1p.gradient w : E → E) =ᵐ[volume.restrict (U : Set E)]
      fun y ↦ R (W1p.gradient h (R y)) :=
    gradient_w1pCompEquiv_ae_of_symm ENNReal.ofReal_ne_top R hR_sym h
  have hw_int_U : IntegrableOn (fun y ↦ ‖W1p.gradient w y‖ ^ p) (U : Set E) volume :=
    integrableOn_norm_gradient_rpow_of_subset hp0 w subset_rfl
  have h1 : ∫ y in ball (R.symm z) (r / √M_G), ‖W1p.gradient w y‖ ^ p ≤
      ∫ y in (U : Set E), ‖W1p.gradient w y‖ ^ p :=
    setIntegral_mono_set hw_int_U
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      (Eventually.of_forall hball_U)
  have h2 : ∫ y in (U : Set E), ‖W1p.gradient w y‖ ^ p =
      ∫ y in R ⁻¹' ball z r, ‖R (W1p.gradient h (R y))‖ ^ p := by
    have hU_eq : (U : Set E) = R ⁻¹' ball z r := by
      simp only [U, coe_preimageOpens, B, TopologicalSpace.Opens.coe_mk]
    rw [← hU_eq]
    exact integral_congr_ae (hgw.mono fun y hy ↦ congrArg (fun v ↦ ‖v‖ ^ p) hy)
  have hcov := setIntegral_comp_continuousLinearEquiv (mu := (volume : Measure E))
    R (ball z r) (fun x ↦ ‖R (W1p.gradient h x)‖ ^ p)
  rw [smul_eq_mul] at hcov
  have h3 : ∫ y in R ⁻¹' ball z r, ‖R (W1p.gradient h (R y))‖ ^ p =
      |LinearMap.det (R : E →ₗ[ℝ] E)|⁻¹ *
        ∫ x in ball z r, ‖R (W1p.gradient h x)‖ ^ p := by
    rw [← hcov, inv_mul_cancel_left₀ hdet_pos.ne']
  have hmin : ∫ x in ball z r, ‖R (W1p.gradient h x)‖ ^ p ≤
      ∫ x in ball z r, ‖R (W1p.gradient u x)‖ ^ p :=
    integral_norm_sqrt_grad_le_of_metricPHarmonic hp R hR_flux hbdry hh_harm
  have hRu_le : ∫ x in ball z r, ‖R (W1p.gradient u x)‖ ^ p ≤
      M_G ^ (p / 2) * ∫ x in ball z r, ‖W1p.gradient u x‖ ^ p := by
    have hRu_int : IntegrableOn (fun x ↦ ‖R (W1p.gradient u x)‖ ^ p) (ball z r) volume := by
      change Integrable (fun x ↦ ‖((R : E →L[ℝ] E) ∘ (W1p.gradient u : E → E)) x‖ ^ p)
        (volume.restrict ((⟨ball z r, isOpen_ball⟩ : Opens E) : Set E))
      simpa only [ENNReal.toReal_ofReal hp0.le] using
        ((R : E →L[ℝ] E).comp_memLp' (Lp.memLp (W1p.gradient u))).integrable_norm_rpow
          (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    have hu_int : IntegrableOn (fun x ↦ ‖W1p.gradient u x‖ ^ p) (ball z r) volume :=
      integrableOn_norm_gradient_rpow_of_subset hp0 u subset_rfl
    rw [← integral_const_mul]
    refine integral_mono_ae hRu_int (hu_int.const_mul _) (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hsqrt_M : √M_G ^ p = M_G ^ (p / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hMG_pos.le, one_div_mul_eq_div]
    rw [← hsqrt_M, ← Real.mul_rpow hsM_pos.le (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hR_hi _) hp0.le
  calc ∫ y in ball (R.symm z) (r / √M_G), ‖W1p.gradient w y‖ ^ p
      ≤ |LinearMap.det (R : E →ₗ[ℝ] E)|⁻¹ *
          ∫ x in ball z r, ‖R (W1p.gradient h x)‖ ^ p := by
        rw [← h3, ← h2]; exact h1
    _ ≤ |LinearMap.det (R : E →ₗ[ℝ] E)|⁻¹ *
          (M_G ^ (p / 2) * ∫ x in ball z r, ‖W1p.gradient u x‖ ^ p) :=
        mul_le_mul_of_nonneg_left (hmin.trans hRu_le) (inv_nonneg.mpr hdet_pos.le)
    _ = |LinearMap.det (R : E →ₗ[ℝ] E)|⁻¹ * M_G ^ (p / 2) *
          ∫ x in ball z r, ‖W1p.gradient u x‖ ^ p := by ring

private lemma frozen_harmonic_growth_alg {p m_G M_G C₁ r ρ v₀ d U : ℝ}
    (hmG : 0 < m_G) (hMG : 0 < M_G) (hC₁ : 0 < C₁) (hr : 0 < r) (hρ : 0 < ρ)
    (hv₀ : 0 < v₀) (hd : 0 < d) (hU : 0 ≤ U)
    (hd_inv : d⁻¹ ≤ m_G ^ (-((n : ℝ) + 1) / 2)) :
    (ρ ^ ((n : ℝ) + 1) * v₀) * (m_G ^ (-p / 2) * (C₁ *
      ((((r / √M_G) ^ ((n : ℝ) + 1) * v₀)⁻¹) * (d⁻¹ * M_G ^ (p / 2) * U)))) ≤
      (C₁ * (M_G / m_G) ^ ((p + (n : ℝ) + 1) / 2)) * (ρ / r) ^ ((n : ℝ) + 1) * U := by
  have hsM_pos : 0 < √M_G := Real.sqrt_pos.mpr hMG
  have hrE_pow : (r / √M_G) ^ ((n : ℝ) + 1) =
      r ^ ((n : ℝ) + 1) * M_G ^ (-((n : ℝ) + 1) / 2) := by
    rw [div_eq_mul_inv, Real.mul_rpow hr.le (inv_nonneg.mpr hsM_pos.le),
      Real.inv_rpow hsM_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hMG.le,
      ← Real.rpow_neg hMG.le]
    congr 2; ring
  have hcoeff_eq : m_G ^ (-p / 2) * C₁ * M_G ^ (p / 2) *
      (M_G ^ (-((n : ℝ) + 1) / 2))⁻¹ * m_G ^ (-((n : ℝ) + 1) / 2) =
      C₁ * (M_G / m_G) ^ ((p + (n : ℝ) + 1) / 2) := by
    have hM_inv : (M_G ^ (-((n : ℝ) + 1) / 2))⁻¹ = M_G ^ (((n : ℝ) + 1) / 2) := by
      rw [← Real.rpow_neg hMG.le]; congr 1; ring
    have hm_inv : (m_G ^ ((p + (n : ℝ) + 1) / 2))⁻¹ =
        m_G ^ (-p / 2) * m_G ^ (-((n : ℝ) + 1) / 2) := by
      rw [← Real.rpow_neg hmG.le,
        show -((p + (n : ℝ) + 1) / 2) = -p / 2 + -((n : ℝ) + 1) / 2 by ring,
        Real.rpow_add hmG]
    conv_rhs =>
      rw [Real.div_rpow hMG.le hmG.le, div_eq_mul_inv, hm_inv,
        show (p + (n : ℝ) + 1) / 2 = p / 2 + ((n : ℝ) + 1) / 2 by ring,
        Real.rpow_add hMG]
    rw [hM_inv]
    ring
  have hrne : r ^ ((n : ℝ) + 1) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hMne : M_G ^ (-((n : ℝ) + 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos hMG _).ne'
  have hrew : (ρ ^ ((n : ℝ) + 1) * v₀) * (m_G ^ (-p / 2) * (C₁ *
      ((((r / √M_G) ^ ((n : ℝ) + 1) * v₀)⁻¹) * (d⁻¹ * M_G ^ (p / 2) * U)))) =
      (m_G ^ (-p / 2) * C₁ * M_G ^ (p / 2) * (M_G ^ (-((n : ℝ) + 1) / 2))⁻¹ * d⁻¹) *
        (ρ / r) ^ ((n : ℝ) + 1) * U := by
    rw [hrE_pow, Real.div_rpow hρ.le hr.le]
    field_simp [hv₀.ne', hrne, hMne]
  rw [hrew, ← hcoeff_eq]
  have hpos1 : 0 ≤ m_G ^ (-p / 2) * C₁ * M_G ^ (p / 2) * (M_G ^ (-((n : ℝ) + 1) / 2))⁻¹ :=
    by positivity
  have hpos2 : 0 ≤ (ρ / r) ^ ((n : ℝ) + 1) := by positivity
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_inv hpos1) hpos2) hU

/-- Growth estimate for a frozen `G(z)`-`p`-harmonic replacement `h` of `u` on `ball z r`
over concentric balls `ball z ρ` with `0 < ρ ≤ (√m_G / (2 * √M_G)) * r`. -/
private lemma frozen_harmonic_growth
    {p m_G M_G C₁ : ℝ} (hp : 1 < p) (hmG : 0 < m_G) (hMG : m_G ≤ M_G) (hC₁ : 0 < C₁)
    [Fact (1 ≤ ENNReal.ofReal p)] {z : E} {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hρr : ρ ≤ (√m_G / (2 * √M_G)) * r)
    {T : E →L[ℝ] E} (R : E ≃L[ℝ] E)
    (hR_sym : ∀ ξ η, ⟪R ξ, η⟫_ℝ = ⟪ξ, R η⟫_ℝ)
    (hR_bnd : ∀ ξ, √m_G * ‖ξ‖ ≤ ‖R ξ‖ ∧ ‖R ξ‖ ≤ √M_G * ‖ξ‖)
    (hR_flux : ∀ ξ η,
      ⟪metricPLaplaceVec p T ξ, η⟫_ℝ = ⟪pLaplaceVec p (R ξ), R η⟫_ℝ)
    {u h : W1p volume ⟨ball z r, isOpen_ball⟩ (ENNReal.ofReal p)}
    (hbdry : h - u ∈ w1p0Submodule volume ⟨ball z r, isOpen_ball⟩ (ENNReal.ofReal p))
    (hh_harm : ∀ φ : W1p0 volume ⟨ball z r, isOpen_ball⟩ (ENNReal.ofReal p),
      ∫ x in ball z r, ⟪metricPLaplaceVec p T (W1p.gradient h x),
        W1p.gradient (φ : W1p volume ⟨ball z r, isOpen_ball⟩ (ENNReal.ofReal p)) x⟫_ℝ =
          0)
    (hE1 : ∀ {Ω' : Opens E} {w : W1p volume Ω' (ENNReal.ofReal p)}, IsWeakPHarmonic w →
      ∀ {y₀ : E} {s : ℝ}, 0 < s → ball y₀ s ⊆ (Ω' : Set E) →
        ∀ᵐ y ∂volume.restrict (ball y₀ (s / 2)),
          ‖W1p.gradient w y‖ ^ p ≤
            C₁ * ⨍ w' in ball y₀ s, ‖W1p.gradient w w'‖ ^ p) :
    ∫ x in ball z ρ, ‖W1p.gradient h x‖ ^ p ≤
      (C₁ * (M_G / m_G) ^ ((p + (n : ℝ) + 1) / 2)) * (ρ / r) ^ ((n : ℝ) + 1) *
        ∫ x in ball z r, ‖W1p.gradient u x‖ ^ p := by
  let B : Opens E := ⟨ball z r, isOpen_ball⟩
  let U : Opens E := preimageOpens R B
  let w : W1p volume U (ENNReal.ofReal p) := w1pCompEquiv ENNReal.ofReal_ne_top R h
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hMG_pos : 0 < M_G := hmG.trans_le hMG
  have hsm_pos : 0 < √m_G := Real.sqrt_pos.mpr hmG
  have hsM_pos : 0 < √M_G := Real.sqrt_pos.mpr hMG_pos
  have hκ_le : √m_G / (2 * √M_G) ≤ 1 / 2 := by
    have hsq : √m_G ≤ √M_G := Real.sqrt_le_sqrt hMG
    rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
  have hBρ_sub : ball z ρ ⊆ ball z r := ball_subset_ball (hρr.trans (by nlinarith))
  have hrE_pos : 0 < r / √M_G := div_pos hr hsM_pos
  have hρE_le_half : ρ / √m_G ≤ (r / √M_G) / 2 := by
    rw [div_le_iff₀ hsm_pos, div_div]
    calc ρ ≤ (√m_G / (2 * √M_G)) * r := hρr
      _ = r / (√M_G * 2) * √m_G := by ring
  have hball_U : ball (R.symm z) (r / √M_G) ⊆ (U : Set E) :=
    ball_preimage_subset_of_upper hMG_pos R (fun ξ ↦ (hR_bnd ξ).2) z r
  have hpre_sub : R ⁻¹' ball z ρ ⊆ ball (R.symm z) (ρ / √m_G) :=
    preimage_ball_subset_of_lower hmG R (fun ξ ↦ (hR_bnd ξ).1) z ρ
  have hw_harm : IsWeakPHarmonic w :=
    (isWeakPHarmonic_w1pCompEquiv_iff hp R hR_sym hR_flux h).mpr hh_harm
  have hgw : (W1p.gradient w : E → E) =ᵐ[volume.restrict (U : Set E)]
      fun y ↦ R (W1p.gradient h (R y)) :=
    gradient_w1pCompEquiv_ae_of_symm ENNReal.ofReal_ne_top R hR_sym h
  have hpre_U : R ⁻¹' ball z ρ ⊆ (U : Set E) := by
    rw [coe_preimageOpens]; exact preimage_mono hBρ_sub
  have hgw_pre : (W1p.gradient w : E → E) =ᵐ[volume.restrict (R ⁻¹' ball z ρ)]
      fun y ↦ R (W1p.gradient h (R y)) :=
    ae_restrict_of_ae_restrict_of_subset hpre_U hgw
  have hdet_pos : 0 < |LinearMap.det (R : E →ₗ[ℝ] E)| := abs_det_pos_of_equiv R
  have hw_energy : ∫ y in ball (R.symm z) (r / √M_G), ‖W1p.gradient w y‖ ^ p ≤
      |LinearMap.det (R : E →ₗ[ℝ] E)|⁻¹ * M_G ^ (p / 2) *
        ∫ x in ball z r, ‖W1p.gradient u x‖ ^ p :=
    frozen_harmonic_energy hp hMG_pos R hR_sym (fun ξ ↦ (hR_bnd ξ).2) hR_flux hbdry hh_harm
  have hnorm_inv : ∀ ξ : E, ‖ξ‖ ^ p ≤ m_G ^ (-p / 2) * ‖R ξ‖ ^ p :=
    norm_rpow_le_of_sqrt_lower hp0 hmG R (fun ξ ↦ (hR_bnd ξ).1)
  have hdet_inv_le : |LinearMap.det (R : E →ₗ[ℝ] E)|⁻¹ ≤ m_G ^ (-((n : ℝ) + 1) / 2) :=
    det_inv_le_of_sqrt_lower hmG R (fun ξ ↦ (hR_bnd ξ).1)
  have hv₀_pos : 0 < (volume : Measure E).real (ball (0 : E) 1) :=
    measureReal_ball_pos volume 0 one_pos
  have hu_nn : 0 ≤ ∫ x in ball z r, ‖W1p.gradient u x‖ ^ p :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hpre_vol : (volume : Measure E).real (R ⁻¹' ball z ρ) =
      |LinearMap.det (R : E →ₗ[ℝ] E)|⁻¹ * (volume : Measure E).real (ball z ρ) := by
    have h := setIntegral_comp_continuousLinearEquiv (mu := (volume : Measure E))
      R (ball z ρ) (fun _ ↦ (1 : ℝ))
    simp only [setIntegral_const, smul_eq_mul, mul_one] at h
    rw [← h, inv_mul_cancel_left₀ hdet_pos.ne']
  have hcov := setIntegral_comp_continuousLinearEquiv (mu := (volume : Measure E))
    R (ball z ρ) (fun x ↦ ‖W1p.gradient h x‖ ^ p)
  rw [smul_eq_mul] at hcov
  have hh_int_pre : IntegrableOn (fun y ↦ ‖W1p.gradient h (R y)‖ ^ p)
      (R ⁻¹' ball z ρ) volume := by
    have hw_int : IntegrableOn (fun y ↦ ‖W1p.gradient w y‖ ^ p)
        (R ⁻¹' ball z ρ) volume :=
      integrableOn_norm_gradient_rpow_of_subset hp0 w hpre_U
    refine (hw_int.const_mul (m_G ^ (-p / 2))).mono' ?_ ?_
    · have hRinv_w : AEStronglyMeasurable (fun y ↦ R.symm (W1p.gradient w y))
          (volume.restrict (R ⁻¹' ball z ρ)) :=
        R.symm.continuous.comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable (W1p.gradient w)).mono_measure
            (Measure.restrict_mono_set volume hpre_U))
      refine ((Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable
        hRinv_w.norm).congr (hgw_pre.mono fun y hy ↦ ?_)
      dsimp only; rw [hy, R.symm_apply_apply]
    · filter_upwards [hgw_pre] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p), hy]
      exact hnorm_inv (W1p.gradient h (R y))
  have hpre_fin : (volume : Measure E) (R ⁻¹' ball z ρ) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hpre_sub)
  have hE1_pre : ∀ᵐ y ∂volume.restrict (R ⁻¹' ball z ρ),
      ‖W1p.gradient h (R y)‖ ^ p ≤ m_G ^ (-p / 2) *
        (C₁ * ⨍ w' in ball (R.symm z) (r / √M_G), ‖W1p.gradient w w'‖ ^ p) := by
    have hsub_half : R ⁻¹' ball z ρ ⊆ ball (R.symm z) ((r / √M_G) / 2) :=
      hpre_sub.trans (ball_subset_ball hρE_le_half)
    filter_upwards [hgw_pre, ae_restrict_of_ae_restrict_of_subset hsub_half
      (hE1 hw_harm hrE_pos hball_U)] with y hy hbound
    exact (hnorm_inv _).trans (by
      rw [← hy]; exact mul_le_mul_of_nonneg_left hbound (by positivity))
  have hint_le : ∫ y in R ⁻¹' ball z ρ, ‖W1p.gradient h (R y)‖ ^ p ≤
      (volume : Measure E).real (R ⁻¹' ball z ρ) * (m_G ^ (-p / 2) *
        (C₁ * ⨍ w' in ball (R.symm z) (r / √M_G), ‖W1p.gradient w w'‖ ^ p)) := by
    have h := integral_mono_ae hh_int_pre (integrableOn_const hpre_fin) hE1_pre
    simpa only [setIntegral_const, smul_eq_mul] using h
  have hAw_le : (⨍ w' in ball (R.symm z) (r / √M_G), ‖W1p.gradient w w'‖ ^ p) ≤
      (((r / √M_G) ^ ((n : ℝ) + 1) * (volume : Measure E).real (ball (0 : E) 1))⁻¹) *
        (|LinearMap.det (R : E →ₗ[ℝ] E)|⁻¹ * M_G ^ (p / 2) *
          ∫ x in ball z r, ‖W1p.gradient u x‖ ^ p) := by
    rw [setAverage_eq, smul_eq_mul, volume_real_ball_eq (n := n) (R.symm z) hrE_pos]
    exact mul_le_mul_of_nonneg_left hw_energy (by positivity)
  have hstep1 : ∫ x in ball z ρ, ‖W1p.gradient h x‖ ^ p ≤
      (ρ ^ ((n : ℝ) + 1) * (volume : Measure E).real (ball (0 : E) 1)) *
        (m_G ^ (-p / 2) * (C₁ * ((((r / √M_G) ^ ((n : ℝ) + 1) *
          (volume : Measure E).real (ball (0 : E) 1))⁻¹) *
          (|LinearMap.det (R : E →ₗ[ℝ] E)|⁻¹ * M_G ^ (p / 2) *
            ∫ x in ball z r, ‖W1p.gradient u x‖ ^ p)))) := by
    rw [← hcov]
    have h1 := mul_le_mul_of_nonneg_left hint_le hdet_pos.le
    rw [hpre_vol, ← mul_assoc, mul_inv_cancel_left₀ hdet_pos.ne',
      volume_real_ball_eq (n := n) z hρ] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAw_le hC₁.le) (by positivity)
  exact hstep1.trans (frozen_harmonic_growth_alg (n := n) hmG hMG_pos hC₁ hr hρ hv₀_pos
    hdet_pos hu_nn hdet_inv_le)

private lemma frozen_harmonic_excess_alg {p m_G M_G α₀ C₂ r ρ d U : ℝ}
    (hmG : 0 < m_G) (hMG : 0 < M_G) (hr : 0 < r) (hρ : 0 < ρ) (hd : 0 < d) :
    (2 : ℝ) ^ (p + 1) * (d * (m_G ^ (-p / 2) * (C₂ *
      ((ρ / √m_G) / (r / √M_G)) ^ ((n : ℝ) + 1 + α₀) * (d⁻¹ * M_G ^ (p / 2) * U)))) =
      ((2 : ℝ) ^ (p + 1) * C₂ * (M_G / m_G) ^ ((p + (n : ℝ) + 1 + α₀) / 2)) *
        (ρ / r) ^ ((n : ℝ) + 1 + α₀) * U := by
  have hsm_pos : 0 < √m_G := Real.sqrt_pos.mpr hmG
  have hsM_pos : 0 < √M_G := Real.sqrt_pos.mpr hMG
  have hratio : ((ρ / √m_G) / (r / √M_G)) ^ ((n : ℝ) + 1 + α₀) =
      (M_G / m_G) ^ (((n : ℝ) + 1 + α₀) / 2) * (ρ / r) ^ ((n : ℝ) + 1 + α₀) := by
    have h1 : (ρ / √m_G) / (r / √M_G) = √(M_G / m_G) * (ρ / r) := by
      rw [Real.sqrt_div hMG.le]; field_simp [hsm_pos.ne', hsM_pos.ne']
    rw [h1, Real.mul_rpow (Real.sqrt_nonneg _) (div_nonneg hρ.le hr.le),
      Real.sqrt_eq_rpow, ← Real.rpow_mul (div_nonneg hMG.le hmG.le)]
    congr 2; ring
  have hcoeff_eq : (2 : ℝ) ^ (p + 1) * (m_G ^ (-p / 2) * (C₂ *
      ((M_G / m_G) ^ (((n : ℝ) + 1 + α₀) / 2) * M_G ^ (p / 2)))) =
      (2 : ℝ) ^ (p + 1) * C₂ * (M_G / m_G) ^ ((p + (n : ℝ) + 1 + α₀) / 2) := by
    have hMp : m_G ^ (-p / 2) * M_G ^ (p / 2) = (M_G / m_G) ^ (p / 2) := by
      have hm_inv : (m_G ^ (p / 2))⁻¹ = m_G ^ (-p / 2) := by
        rw [← Real.rpow_neg hmG.le, neg_div]
      conv_rhs => rw [Real.div_rpow hMG.le hmG.le, div_eq_mul_inv, hm_inv]
      ring
    rw [show (p + (n : ℝ) + 1 + α₀) / 2 = p / 2 + ((n : ℝ) + 1 + α₀) / 2 by ring,
      Real.rpow_add (div_pos hMG hmG), ← hMp]
    ring
  rw [hratio, ← hcoeff_eq]
  field_simp [hd.ne']

/-- Excess decay for a frozen `G(z)`-`p`-harmonic replacement `h` of `u` on `ball z r`
over concentric balls `ball z ρ` with `0 < ρ ≤ (√m_G / (2 * √M_G)) * r`. -/
private lemma frozen_harmonic_excess
    {p m_G M_G α₀ C₂ : ℝ} (hp : 1 < p) (hmG : 0 < m_G) (hMG : m_G ≤ M_G)
    (hC₂ : 0 < C₂)
    [Fact (1 ≤ ENNReal.ofReal p)] {z : E} {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hρr : ρ ≤ (√m_G / (2 * √M_G)) * r)
    {T : E →L[ℝ] E} (R : E ≃L[ℝ] E)
    (hR_sym : ∀ ξ η, ⟪R ξ, η⟫_ℝ = ⟪ξ, R η⟫_ℝ)
    (hR_bnd : ∀ ξ, √m_G * ‖ξ‖ ≤ ‖R ξ‖ ∧ ‖R ξ‖ ≤ √M_G * ‖ξ‖)
    (hR_flux : ∀ ξ η,
      ⟪metricPLaplaceVec p T ξ, η⟫_ℝ = ⟪pLaplaceVec p (R ξ), R η⟫_ℝ)
    {u h : W1p volume ⟨ball z r, isOpen_ball⟩ (ENNReal.ofReal p)}
    (hbdry : h - u ∈ w1p0Submodule volume ⟨ball z r, isOpen_ball⟩ (ENNReal.ofReal p))
    (hh_harm : ∀ φ : W1p0 volume ⟨ball z r, isOpen_ball⟩ (ENNReal.ofReal p),
      ∫ x in ball z r, ⟪metricPLaplaceVec p T (W1p.gradient h x),
        W1p.gradient (φ : W1p volume ⟨ball z r, isOpen_ball⟩ (ENNReal.ofReal p)) x⟫_ℝ =
          0)
    (hE2 : ∀ {Ω' : Opens E} {w : W1p volume Ω' (ENNReal.ofReal p)}, IsWeakPHarmonic w →
      ∀ {y₀ : E} {s : ℝ}, 0 < s → ball y₀ s ⊆ (Ω' : Set E) →
        ∀ {t : ℝ}, 0 < t → t ≤ s →
          ⨍ y in ball y₀ t,
            ‖W1p.gradient w y - ⨍ w' in ball y₀ t, W1p.gradient w w'‖ ^ p ≤
            C₂ * (t / s) ^ α₀ * ⨍ w' in ball y₀ s, ‖W1p.gradient w w'‖ ^ p) :
    ∫ x in ball z ρ, ‖W1p.gradient h x - ⨍ y in ball z ρ, W1p.gradient h y‖ ^ p ≤
      ((2 : ℝ) ^ (p + 1) * C₂ * (M_G / m_G) ^ ((p + (n : ℝ) + 1 + α₀) / 2)) *
        (ρ / r) ^ ((n : ℝ) + 1 + α₀) * ∫ x in ball z r, ‖W1p.gradient u x‖ ^ p := by
  let B : Opens E := ⟨ball z r, isOpen_ball⟩
  let U : Opens E := preimageOpens R B
  let w : W1p volume U (ENNReal.ofReal p) := w1pCompEquiv ENNReal.ofReal_ne_top R h
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hMG_pos : 0 < M_G := hmG.trans_le hMG
  have hsm_pos : 0 < √m_G := Real.sqrt_pos.mpr hmG
  have hsM_pos : 0 < √M_G := Real.sqrt_pos.mpr hMG_pos
  have hκ_le : √m_G / (2 * √M_G) ≤ 1 / 2 := by
    have hsq : √m_G ≤ √M_G := Real.sqrt_le_sqrt hMG
    rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
  have hBρ_sub : ball z ρ ⊆ ball z r := ball_subset_ball (hρr.trans (by nlinarith))
  have hrE_pos : 0 < r / √M_G := div_pos hr hsM_pos
  have hρE_pos : 0 < ρ / √m_G := div_pos hρ hsm_pos
  have hρE_le_rE : ρ / √m_G ≤ r / √M_G := by
    rw [div_le_iff₀ hsm_pos]
    calc ρ ≤ (√m_G / (2 * √M_G)) * r := hρr
      _ ≤ (√m_G / √M_G) * r :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hsm_pos.le hsM_pos (by linarith))
            hr.le
      _ = r / √M_G * √m_G := by ring
  have hball_U : ball (R.symm z) (r / √M_G) ⊆ (U : Set E) :=
    ball_preimage_subset_of_upper hMG_pos R (fun ξ ↦ (hR_bnd ξ).2) z r
  have hpre_sub : R ⁻¹' ball z ρ ⊆ ball (R.symm z) (ρ / √m_G) :=
    preimage_ball_subset_of_lower hmG R (fun ξ ↦ (hR_bnd ξ).1) z ρ
  have hw_harm : IsWeakPHarmonic w :=
    (isWeakPHarmonic_w1pCompEquiv_iff hp R hR_sym hR_flux h).mpr hh_harm
  have hgw : (W1p.gradient w : E → E) =ᵐ[volume.restrict (U : Set E)]
      fun y ↦ R (W1p.gradient h (R y)) :=
    gradient_w1pCompEquiv_ae_of_symm ENNReal.ofReal_ne_top R hR_sym h
  have hpre_U : R ⁻¹' ball z ρ ⊆ (U : Set E) := by
    rw [coe_preimageOpens]; exact preimage_mono hBρ_sub
  have hgw_pre : (W1p.gradient w : E → E) =ᵐ[volume.restrict (R ⁻¹' ball z ρ)]
      fun y ↦ R (W1p.gradient h (R y)) :=
    ae_restrict_of_ae_restrict_of_subset hpre_U hgw
  have hdet_pos : 0 < |LinearMap.det (R : E →ₗ[ℝ] E)| := abs_det_pos_of_equiv R
  have hw_energy : ∫ y in ball (R.symm z) (r / √M_G), ‖W1p.gradient w y‖ ^ p ≤
      |LinearMap.det (R : E →ₗ[ℝ] E)|⁻¹ * M_G ^ (p / 2) *
        ∫ x in ball z r, ‖W1p.gradient u x‖ ^ p :=
    frozen_harmonic_energy hp hMG_pos R hR_sym (fun ξ ↦ (hR_bnd ξ).2) hR_flux hbdry hh_harm
  have hnorm_inv : ∀ ξ : E, ‖ξ‖ ^ p ≤ m_G ^ (-p / 2) * ‖R ξ‖ ^ p :=
    norm_rpow_le_of_sqrt_lower hp0 hmG R (fun ξ ↦ (hR_bnd ξ).1)
  have hv₀_pos : 0 < (volume : Measure E).real (ball (0 : E) 1) :=
    measureReal_ball_pos volume 0 one_pos
  let ξE : E := ⨍ w' in ball (R.symm z) (ρ / √m_G), W1p.gradient w w'
  let ξ : E := R.symm ξE
  have hqmin :
      ∫ x in ball z ρ, ‖W1p.gradient h x - ⨍ y in ball z ρ, W1p.gradient h y‖ ^ p ≤
      (2 : ℝ) ^ (p + 1) * ∫ x in ball z ρ, ‖W1p.gradient h x - ξ‖ ^ p :=
    integral_norm_sub_setAverage_rpow_le hp (measureReal_ball_pos volume z hρ)
      measure_ball_lt_top.ne ((Lp.memLp (W1p.gradient h)).mono_measure
        (Measure.restrict_mono_set volume hBρ_sub)) ξ
  have hcov := setIntegral_comp_continuousLinearEquiv (mu := (volume : Measure E))
    R (ball z ρ) (fun x ↦ ‖W1p.gradient h x - ξ‖ ^ p)
  rw [smul_eq_mul] at hcov
  have hw_sub_int : IntegrableOn (fun y ↦ ‖W1p.gradient w y - ξE‖ ^ p)
      (ball (R.symm z) (ρ / √m_G)) volume :=
    integrableOn_norm_sub_rpow_of_subset hp0 w ((ball_subset_ball hρE_le_rE).trans hball_U)
      measure_ball_lt_top.ne ξE
  have hh_sub_int : IntegrableOn (fun y ↦ ‖W1p.gradient h (R y) - ξ‖ ^ p)
      (R ⁻¹' ball z ρ) volume := by
    refine ((hw_sub_int.mono_set hpre_sub).const_mul (m_G ^ (-p / 2))).mono' ?_ ?_
    · have hRinv_w : AEStronglyMeasurable (fun y ↦ R.symm (W1p.gradient w y) - ξ)
          (volume.restrict (R ⁻¹' ball z ρ)) :=
        (R.symm.continuous.comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable (W1p.gradient w)).mono_measure
            (Measure.restrict_mono_set volume hpre_U))).sub aestronglyMeasurable_const
      refine ((Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable
        hRinv_w.norm).congr (hgw_pre.mono fun y hy ↦ ?_)
      dsimp only; rw [hy, R.symm_apply_apply]
    · filter_upwards [hgw_pre] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      have h1 := hnorm_inv (W1p.gradient h (R y) - ξ)
      rwa [map_sub, show R ξ = ξE from R.apply_symm_apply ξE, ← hy] at h1
  have hpre_le_ball : ∫ y in R ⁻¹' ball z ρ, ‖W1p.gradient h (R y) - ξ‖ ^ p ≤
      m_G ^ (-p / 2) *
        ∫ y in ball (R.symm z) (ρ / √m_G), ‖W1p.gradient w y - ξE‖ ^ p := by
    have h1 : ∫ y in R ⁻¹' ball z ρ, ‖W1p.gradient h (R y) - ξ‖ ^ p ≤
        m_G ^ (-p / 2) * ∫ y in R ⁻¹' ball z ρ, ‖W1p.gradient w y - ξE‖ ^ p := by
      rw [← integral_const_mul]
      refine integral_mono_ae hh_sub_int ((hw_sub_int.mono_set hpre_sub).const_mul _) ?_
      filter_upwards [hgw_pre] with y hy
      have h := hnorm_inv (W1p.gradient h (R y) - ξ)
      rwa [map_sub, show R ξ = ξE from R.apply_symm_apply ξE, ← hy] at h
    have h2 : ∫ y in R ⁻¹' ball z ρ, ‖W1p.gradient w y - ξE‖ ^ p ≤
        ∫ y in ball (R.symm z) (ρ / √m_G), ‖W1p.gradient w y - ξE‖ ^ p :=
      setIntegral_mono_set hw_sub_int
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
        (Eventually.of_forall hpre_sub)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hE2_int : ∫ y in ball (R.symm z) (ρ / √m_G), ‖W1p.gradient w y - ξE‖ ^ p ≤
      C₂ * ((ρ / √m_G) / (r / √M_G)) ^ ((n : ℝ) + 1 + α₀) *
        ∫ y in ball (R.symm z) (r / √M_G), ‖W1p.gradient w y‖ ^ p := by
    have hE2' := hE2 hw_harm hrE_pos hball_U hρE_pos hρE_le_rE
    conv_lhs at hE2' => rw [setAverage_eq, smul_eq_mul]
    conv_rhs at hE2' => rw [setAverage_eq, smul_eq_mul]
    have hρE_vol := measureReal_ball_pos volume (R.symm z) hρE_pos
    have hmul := mul_le_mul_of_nonneg_left hE2' hρE_vol.le
    rw [← mul_assoc, mul_inv_cancel₀ hρE_vol.ne', one_mul] at hmul
    refine hmul.trans_eq ?_
    rw [volume_real_ball_eq (n := n) (R.symm z) hρE_pos,
      volume_real_ball_eq (n := n) (R.symm z) hrE_pos,
      Real.rpow_add (div_pos hρE_pos hrE_pos) ((n : ℝ) + 1) α₀,
      Real.div_rpow hρE_pos.le hrE_pos.le ((n : ℝ) + 1)]
    have hv₀ne : (volume : Measure E).real (ball (0 : E) 1) ≠ 0 := hv₀_pos.ne'
    have hrEne : (r / √M_G) ^ ((n : ℝ) + 1) ≠ 0 := (Real.rpow_pos_of_pos hrE_pos _).ne'
    field_simp [hv₀ne, hrEne]
  have hstep :
      ∫ x in ball z ρ, ‖W1p.gradient h x - ⨍ y in ball z ρ, W1p.gradient h y‖ ^ p ≤
      (2 : ℝ) ^ (p + 1) * (|LinearMap.det (R : E →ₗ[ℝ] E)| *
        (m_G ^ (-p / 2) * (C₂ * ((ρ / √m_G) / (r / √M_G)) ^ ((n : ℝ) + 1 + α₀) *
          (|LinearMap.det (R : E →ₗ[ℝ] E)|⁻¹ * M_G ^ (p / 2) *
            ∫ x in ball z r, ‖W1p.gradient u x‖ ^ p)))) := by
    refine hqmin.trans (by
      rw [← hcov]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hdet_pos.le) (by positivity)
      exact hpre_le_ball.trans (mul_le_mul_of_nonneg_left
        (hE2_int.trans (mul_le_mul_of_nonneg_left hw_energy (by positivity))) (by positivity)))
  exact hstep.trans_eq (frozen_harmonic_excess_alg (n := n) hmG hMG_pos hr hρ hdet_pos)

private lemma metricPLaplace_large_radius_bounds {p α₀ κ A_G B_G A_E B_E : ℝ}
    (hp : 1 < p) (hα₀ : 0 < α₀) (hκ : 0 < κ)
    (hAG_le : κ ^ (-((n : ℝ) + 1)) ≤ A_G) (hBG : 0 < B_G)
    (hAE_le : (2 : ℝ) ^ (p + 1) * κ ^ (-((n : ℝ) + 1 + α₀)) ≤ A_E) (hBE : 0 < B_E)
    [Fact (1 ≤ ENNReal.ofReal p)] {Ω : Opens E} {z : E} {r s : ℝ}
    (hr0 : 0 < r) (hs0 : 0 < s) (hsr : s ≤ r) (hbig : κ * r < s)
    (hBrΩ : ball z r ⊆ (Ω : Set E)) (u : W1p volume Ω (ENNReal.ofReal p)) :
    (∫ x in ball z s, ‖W1p.gradient u x‖ ^ p ≤
      A_G * ((s / r) ^ ((n : ℝ) + 1) + r ^ min (p / 2) 1) *
        (∫ x in ball z r, ‖W1p.gradient u x‖ ^ p) + B_G * r ^ ((n : ℝ) + 2)) ∧
    (∫ x in ball z s, ‖W1p.gradient u x - ⨍ y in ball z s, W1p.gradient u y‖ ^ p ≤
      A_E * ((s / r) ^ ((n : ℝ) + 1 + α₀) + r ^ min (p / 2) 1) *
        (∫ x in ball z r, ‖W1p.gradient u x‖ ^ p) + B_E * r ^ ((n : ℝ) + 2)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hu_int_r : IntegrableOn (fun x ↦ ‖W1p.gradient u x‖ ^ p) (ball z r) volume :=
    integrableOn_norm_gradient_rpow_of_subset hp0 u hBrΩ
  have hU_nn : 0 ≤ ∫ x in ball z r, ‖W1p.gradient u x‖ ^ p :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hBs_sub : ball z s ⊆ ball z r := ball_subset_ball hsr
  have hratio_gt : κ < s / r := (lt_div_iff₀ hr0).mpr hbig
  have hAG_nn : 0 ≤ A_G := le_trans (by positivity) hAG_le
  have hAE_nn : 0 ≤ A_E := le_trans (by positivity) hAE_le
  have h1_G : 1 ≤ κ ^ (-((n : ℝ) + 1)) * (s / r) ^ ((n : ℝ) + 1) := by
    rw [Real.rpow_neg hκ.le, inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos hκ _)]
    exact Real.rpow_le_rpow hκ.le hratio_gt.le (by positivity)
  have h1_E : 1 ≤ κ ^ (-((n : ℝ) + 1 + α₀)) * (s / r) ^ ((n : ℝ) + 1 + α₀) := by
    rw [Real.rpow_neg hκ.le, inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos hκ _)]
    exact Real.rpow_le_rpow hκ.le hratio_gt.le (by positivity)
  have hmono : ∫ x in ball z s, ‖W1p.gradient u x‖ ^ p ≤
      ∫ x in ball z r, ‖W1p.gradient u x‖ ^ p :=
    setIntegral_mono_set hu_int_r
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      (Eventually.of_forall hBs_sub)
  constructor
  · have h1 : κ ^ (-((n : ℝ) + 1)) * (s / r) ^ ((n : ℝ) + 1) ≤
        A_G * ((s / r) ^ ((n : ℝ) + 1) + r ^ min (p / 2) 1) :=
      mul_le_mul hAG_le (le_add_of_nonneg_right (by positivity)) (by positivity) hAG_nn
    have h2 : ∫ x in ball z s, ‖W1p.gradient u x‖ ^ p ≤
        (κ ^ (-((n : ℝ) + 1)) * (s / r) ^ ((n : ℝ) + 1)) *
          ∫ x in ball z r, ‖W1p.gradient u x‖ ^ p :=
      hmono.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1_G hU_nn)
    exact h2.trans ((mul_le_mul_of_nonneg_right h1 hU_nn).trans
      (le_add_of_nonneg_right (by positivity)))
  · have hq0 :
        ∫ x in ball z s, ‖W1p.gradient u x - ⨍ y in ball z s, W1p.gradient u y‖ ^ p ≤
        (2 : ℝ) ^ (p + 1) * ∫ x in ball z s, ‖W1p.gradient u x‖ ^ p := by
      simpa only [sub_zero] using integral_norm_sub_setAverage_rpow_le hp
        (measureReal_ball_pos volume z hs0) measure_ball_lt_top.ne
        ((Lp.memLp (W1p.gradient u)).mono_measure
          (Measure.restrict_mono_set volume (hBs_sub.trans hBrΩ))) 0
    have h1 :
        ((2 : ℝ) ^ (p + 1) * κ ^ (-((n : ℝ) + 1 + α₀))) *
          (s / r) ^ ((n : ℝ) + 1 + α₀) ≤
        A_E * ((s / r) ^ ((n : ℝ) + 1 + α₀) + r ^ min (p / 2) 1) :=
      mul_le_mul hAE_le (le_add_of_nonneg_right (by positivity)) (by positivity) hAE_nn
    have h2 :
        ∫ x in ball z s, ‖W1p.gradient u x - ⨍ y in ball z s, W1p.gradient u y‖ ^ p ≤
        ((2 : ℝ) ^ (p + 1) * κ ^ (-((n : ℝ) + 1 + α₀))) *
          (s / r) ^ ((n : ℝ) + 1 + α₀) *
          ∫ x in ball z r, ‖W1p.gradient u x‖ ^ p := by
      have h3 := hq0.trans (mul_le_mul_of_nonneg_left
        (hmono.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1_E hU_nn))
        (by positivity))
      simpa only [mul_assoc] using h3
    exact h2.trans ((mul_le_mul_of_nonneg_right h1 hU_nn).trans
      (le_add_of_nonneg_right (by positivity)))

private lemma combine_growth_excess_alg {c C₁ C₂ A B x y U R : ℝ}
    (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) (hU : 0 ≤ U)
    (hA : c * max C₁ C₂ ≤ A) (hB : B = c * C₂ * R) :
    c * (C₁ * x * U + C₂ * (y * U + R)) ≤ A * (x + y) * U + B := by
  have hm1 : C₁ ≤ max C₁ C₂ := le_max_left _ _
  have hm2 : C₂ ≤ max C₁ C₂ := le_max_right _ _
  have h1 : c * (C₁ * x * U + C₂ * (y * U + R)) =
      c * C₁ * x * U + c * C₂ * y * U + B := by rw [hB]; ring
  have h2 : (c * max C₁ C₂) * (x + y) * U + B =
      c * max C₁ C₂ * x * U + c * max C₁ C₂ * y * U + B := by ring
  have hstep1 : c * C₁ * x * U ≤ c * max C₁ C₂ * x * U :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm1 hc) hx) hU
  have hstep2 : c * C₂ * y * U ≤ c * max C₁ C₂ * y * U :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm2 hc) hy) hU
  have hstep3 : (c * max C₁ C₂) * (x + y) * U ≤ A * (x + y) * U :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (add_nonneg hx hy)) hU
  linarith

private lemma metricPLaplace_combine_small_radius
    {p α₀ C_hA C_hE C_cmp v₀ A_G B_G A_E B_E : ℝ}
    (hp : 1 < p) (hAG_le : (2 : ℝ) ^ p * max C_hA C_cmp ≤ A_G)
    (hBG_eq : B_G = (2 : ℝ) ^ p * C_cmp * v₀)
    (hAE_le : (2 : ℝ) ^ (2 * p + 1) * max C_hE C_cmp ≤ A_E)
    (hBE_eq : B_E = (2 : ℝ) ^ (2 * p + 1) * C_cmp * v₀)
    [Fact (1 ≤ ENNReal.ofReal p)] {Ω : Opens E} {z : E} {r s : ℝ}
    (hr0 : 0 < r) (hs0 : 0 < s) (hsr : s ≤ r) (hBrΩ : ball z r ⊆ (Ω : Set E))
    {u : W1p volume Ω (ENNReal.ofReal p)}
    {uB h : W1p volume ⟨ball z r, isOpen_ball⟩ (ENNReal.ofReal p)}
    (hguB : (W1p.gradient uB : E → E) =ᵐ[volume.restrict (ball z r)] W1p.gradient u)
    (hcmp_r : ∫ x in ball z r, ‖W1p.gradient uB x - W1p.gradient h x‖ ^ p ≤
      C_cmp * (r ^ min (p / 2) 1 * (∫ x in ball z r, ‖W1p.gradient u x‖ ^ p) +
        v₀ * r ^ ((n : ℝ) + 2)))
    (hh_growth : ∫ x in ball z s, ‖W1p.gradient h x‖ ^ p ≤
      C_hA * (s / r) ^ ((n : ℝ) + 1) * ∫ x in ball z r, ‖W1p.gradient u x‖ ^ p)
    (hh_excess :
      ∫ x in ball z s, ‖W1p.gradient h x - ⨍ y in ball z s, W1p.gradient h y‖ ^ p ≤
      C_hE * (s / r) ^ ((n : ℝ) + 1 + α₀) * ∫ x in ball z r, ‖W1p.gradient u x‖ ^ p) :
    (∫ x in ball z s, ‖W1p.gradient u x‖ ^ p ≤
      A_G * ((s / r) ^ ((n : ℝ) + 1) + r ^ min (p / 2) 1) *
        (∫ x in ball z r, ‖W1p.gradient u x‖ ^ p) + B_G * r ^ ((n : ℝ) + 2)) ∧
    (∫ x in ball z s, ‖W1p.gradient u x - ⨍ y in ball z s, W1p.gradient u y‖ ^ p ≤
      A_E * ((s / r) ^ ((n : ℝ) + 1 + α₀) + r ^ min (p / 2) 1) *
        (∫ x in ball z r, ‖W1p.gradient u x‖ ^ p) + B_E * r ^ ((n : ℝ) + 2)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hBs_sub : ball z s ⊆ ball z r := ball_subset_ball hsr
  have hguB_s : (W1p.gradient uB : E → E) =ᵐ[volume.restrict (ball z s)] W1p.gradient u :=
    ae_restrict_of_ae_restrict_of_subset hBs_sub hguB
  have hu_int_r : IntegrableOn (fun x ↦ ‖W1p.gradient u x‖ ^ p) (ball z r) volume :=
    integrableOn_norm_gradient_rpow_of_subset hp0 u hBrΩ
  have hU_nn : 0 ≤ ∫ x in ball z r, ‖W1p.gradient u x‖ ^ p :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hdiff_int_r : IntegrableOn (fun x ↦ ‖W1p.gradient uB x - W1p.gradient h x‖ ^ p)
      (ball z r) volume := by
    have hlp : MemLp (fun x ↦ W1p.gradient uB x - W1p.gradient h x) (ENNReal.ofReal p)
        (volume.restrict (ball z r)) := (Lp.memLp (W1p.gradient uB)).sub (Lp.memLp (W1p.gradient h))
    change Integrable _ (volume.restrict (ball z r))
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      hlp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hdiff_s_le : ∫ x in ball z s, ‖W1p.gradient uB x - W1p.gradient h x‖ ^ p ≤
      ∫ x in ball z r, ‖W1p.gradient uB x - W1p.gradient h x‖ ^ p :=
    setIntegral_mono_set hdiff_int_r
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      (Eventually.of_forall hBs_sub)
  have hh_int_s : IntegrableOn (fun x ↦ ‖W1p.gradient h x‖ ^ p) (ball z s) volume :=
    integrableOn_norm_gradient_rpow_of_subset hp0 h hBs_sub
  constructor
  · have htri : ∫ x in ball z s, ‖W1p.gradient u x‖ ^ p ≤
        (2 : ℝ) ^ p * ((∫ x in ball z s, ‖W1p.gradient h x‖ ^ p) +
          ∫ x in ball z s, ‖W1p.gradient uB x - W1p.gradient h x‖ ^ p) := by
      rw [← integral_add hh_int_s (hdiff_int_r.mono_set hBs_sub), ← integral_const_mul]
      refine integral_mono_ae (hu_int_r.mono_set hBs_sub)
        ((hh_int_s.add (hdiff_int_r.mono_set hBs_sub)).const_mul _) ?_
      filter_upwards [hguB_s] with x hx
      rw [← hx]
      have h1 : ‖W1p.gradient uB x‖ ≤
          ‖W1p.gradient h x‖ + ‖W1p.gradient uB x - W1p.gradient h x‖ := by
        simpa only [add_sub_cancel] using
          norm_add_le (W1p.gradient h x) (W1p.gradient uB x - W1p.gradient h x)
      exact (Real.rpow_le_rpow (norm_nonneg _) h1 hp0.le).trans
        (add_rpow_le_two_rpow_add (norm_nonneg _) (norm_nonneg _) hp0)
    have h2 := htri.trans (mul_le_mul_of_nonneg_left
      (add_le_add hh_growth (hdiff_s_le.trans hcmp_r)) (by positivity))
    exact h2.trans (combine_growth_excess_alg (by positivity) (by positivity) (by positivity)
      hU_nn hAG_le (by rw [hBG_eq]; ring))
  · let ξh : E := ⨍ y in ball z s, W1p.gradient h y
    have hqmin := integral_norm_sub_setAverage_rpow_le hp
      (measureReal_ball_pos volume z hs0) measure_ball_lt_top.ne
      ((Lp.memLp (W1p.gradient u)).mono_measure
        (Measure.restrict_mono_set volume (hBs_sub.trans hBrΩ))) ξh
    have hsub_u_int : IntegrableOn (fun x ↦ ‖W1p.gradient u x - ξh‖ ^ p) (ball z s) volume :=
      integrableOn_norm_sub_rpow_of_subset hp0 u (hBs_sub.trans hBrΩ) measure_ball_lt_top.ne ξh
    have hsub_h_int : IntegrableOn (fun x ↦ ‖W1p.gradient h x - ξh‖ ^ p) (ball z s) volume :=
      integrableOn_norm_sub_rpow_of_subset hp0 h hBs_sub measure_ball_lt_top.ne ξh
    have htri : ∫ x in ball z s, ‖W1p.gradient u x - ξh‖ ^ p ≤
        (2 : ℝ) ^ p * ((∫ x in ball z s, ‖W1p.gradient h x - ξh‖ ^ p) +
          ∫ x in ball z s, ‖W1p.gradient uB x - W1p.gradient h x‖ ^ p) := by
      rw [← integral_add hsub_h_int (hdiff_int_r.mono_set hBs_sub), ← integral_const_mul]
      refine integral_mono_ae hsub_u_int
        ((hsub_h_int.add (hdiff_int_r.mono_set hBs_sub)).const_mul _) ?_
      filter_upwards [hguB_s] with x hx
      rw [← hx]
      have h1 : ‖W1p.gradient uB x - ξh‖ ≤
          ‖W1p.gradient h x - ξh‖ + ‖W1p.gradient uB x - W1p.gradient h x‖ := by
        have : W1p.gradient uB x - ξh =
            (W1p.gradient h x - ξh) + (W1p.gradient uB x - W1p.gradient h x) := by abel
        rw [this]; exact norm_add_le _ _
      exact (Real.rpow_le_rpow (norm_nonneg _) h1 hp0.le).trans
        (add_rpow_le_two_rpow_add (norm_nonneg _) (norm_nonneg _) hp0)
    have hpow2 : (2 : ℝ) ^ (p + 1) * (2 : ℝ) ^ p = (2 : ℝ) ^ (2 * p + 1) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    have h2 :
        ∫ x in ball z s, ‖W1p.gradient u x - ⨍ y in ball z s, W1p.gradient u y‖ ^ p ≤
        (2 : ℝ) ^ (2 * p + 1) * (C_hE * (s / r) ^ ((n : ℝ) + 1 + α₀) *
          (∫ x in ball z r, ‖W1p.gradient u x‖ ^ p) +
          C_cmp * (r ^ min (p / 2) 1 * (∫ x in ball z r, ‖W1p.gradient u x‖ ^ p) +
            v₀ * r ^ ((n : ℝ) + 2))) := by
      have h1 := hqmin.trans (mul_le_mul_of_nonneg_left htri (by positivity))
      rw [← mul_assoc, hpow2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (add_le_add hh_excess (hdiff_s_le.trans hcmp_r)) (by positivity))
    exact h2.trans (combine_growth_excess_alg (by positivity) (by positivity) (by positivity)
      hU_nn hAE_le (by rw [hBE_eq]; ring))

/-- **One-ball growth and excess decay for weak metric `p`-Laplace solutions (`1 < p < ∞`).**
The decay exponent `α₀(n, p) ∈ (0, 1)` depends only on `(n, p)`, while `A_G, B_G, A_E, B_E > 0`
depend on the structural bounds `(n, p, m_ρ, M_ρ, L_ρ, m_G, M_G, L_G, M_f)`. -/
theorem exists_metricPLaplace_growth_and_excess {p : ℝ} (hp : 1 < p) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ < 1 ∧
      ∀ {m_ρ M_ρ L_ρ m_G M_G L_G M_f : ℝ},
        0 < m_ρ → m_ρ ≤ M_ρ → 0 ≤ L_ρ → 0 < m_G → m_G ≤ M_G → 0 ≤ L_G →
          0 ≤ M_f →
      ∃ (A_G B_G A_E B_E : ℝ), 0 < A_G ∧ 0 < B_G ∧ 0 < A_E ∧ 0 < B_E ∧
        ∀ [Fact (1 ≤ ENNReal.ofReal p)] {Ω : Opens E} {z : E} {r : ℝ},
          0 < r → r ≤ 1 → ball z r ⊆ (Ω : Set E) →
          ∀ {ρ : E → ℝ} {G : E → (E →L[ℝ] E)} {f : E → ℝ},
            AEStronglyMeasurable ρ (volume.restrict (ball z r)) →
            AEStronglyMeasurable G (volume.restrict (ball z r)) →
            AEStronglyMeasurable f (volume.restrict (ball z r)) →
            (∀ x ∈ ball z r, m_ρ ≤ ρ x ∧ ρ x ≤ M_ρ) →
            (∀ x ∈ ball z r, |ρ x - ρ z| ≤ L_ρ * r) →
            (∀ x ∈ ball z r, (G x).toLinearMap.IsSymmetric) →
            (∀ x ∈ ball z r, ∀ ξ,
              m_G * ‖ξ‖ ^ 2 ≤ ⟪G x ξ, ξ⟫_ℝ ∧
                ⟪G x ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2) →
            (∀ x ∈ ball z r, ‖G x - G z‖ ≤ L_G * r) →
            (∀ᵐ x ∂volume.restrict (ball z r), |f x| ≤ M_f) →
          ∀ {u : W1p volume Ω (ENNReal.ofReal p)},
            (∀ φ : 𝓓(Ω, ℝ),
              ∫ x in (Ω : Set E), ⟪ρ x • metricPLaplaceVec p (G x) (W1p.gradient u x),
                ∇ (φ : E → ℝ) x⟫_ℝ = ∫ x in (Ω : Set E), f x * φ x) →
            ∀ {s : ℝ}, 0 < s → s ≤ r →
              (∫ x in ball z s, ‖W1p.gradient u x‖ ^ p ≤
                A_G * ((s / r) ^ ((n : ℝ) + 1) + r ^ min (p / 2) 1) *
                  (∫ x in ball z r, ‖W1p.gradient u x‖ ^ p) + B_G * r ^ ((n : ℝ) + 2)) ∧
              (∫ x in ball z s,
                  ‖W1p.gradient u x - ⨍ y in ball z s, W1p.gradient u y‖ ^ p ≤
                A_E * ((s / r) ^ ((n : ℝ) + 1 + α₀) + r ^ min (p / 2) 1) *
                  (∫ x in ball z r, ‖W1p.gradient u x‖ ^ p) + B_E * r ^ ((n : ℝ) + 2)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨C₁, hC₁, hE1⟩ := exists_pHarmonic_grad_rpow_le_setAverage (n := n) hp
  obtain ⟨α₀, C₂, hα₀0, hα₀1, hC₂, hE2⟩ :=
    exists_pHarmonic_grad_excess_rpow_le (n := n) hp
  refine ⟨α₀, hα₀0, hα₀1, fun {m_ρ M_ρ L_ρ m_G M_G L_G M_f}
    hmρ hMρ hLρ hmG hMG hLG hMf ↦ ?_⟩
  obtain ⟨C_cmp, hCcmp, hcmp⟩ := exists_comparison_grad_sub_rpow_le (mu := (volume : Measure E))
    hp hmρ hMρ hLρ hmG hMG hLG hMf
  have hMG_pos : 0 < M_G := hmG.trans_le hMG
  let v₀ : ℝ := (volume : Measure E).real (ball (0 : E) 1)
  have hv₀_pos : 0 < v₀ := measureReal_ball_pos volume 0 one_pos
  let κ : ℝ := √m_G / (2 * √M_G)
  have hκ_pos : 0 < κ := by positivity
  let C_hA : ℝ := C₁ * (M_G / m_G) ^ ((p + (n : ℝ) + 1) / 2)
  let C_hE : ℝ := (2 : ℝ) ^ (p + 1) * C₂ * (M_G / m_G) ^ ((p + (n : ℝ) + 1 + α₀) / 2)
  let A_G : ℝ := max (κ ^ (-((n : ℝ) + 1))) ((2 : ℝ) ^ p * max C_hA C_cmp)
  let B_G : ℝ := (2 : ℝ) ^ p * C_cmp * v₀
  let A_E : ℝ := max ((2 : ℝ) ^ (p + 1) * κ ^ (-((n : ℝ) + 1 + α₀)))
    ((2 : ℝ) ^ (2 * p + 1) * max C_hE C_cmp)
  let B_E : ℝ := (2 : ℝ) ^ (2 * p + 1) * C_cmp * v₀
  have hBG_pos : 0 < B_G := by positivity
  have hBE_pos : 0 < B_E := by positivity
  refine ⟨A_G, B_G, A_E, B_E,
    lt_of_lt_of_le (by positivity) (le_max_left _ _), hBG_pos,
    lt_of_lt_of_le (by positivity) (le_max_left _ _), hBE_pos, ?_⟩
  intro _ Ω z r hr0 hr1 hBrΩ ρ G f hρm hGm hfm hρb hρl hGs hGe hGl hfb u hu_sol s hs0 hsr
  rcases lt_or_ge (κ * r) s with hbig | hsmall
  · exact metricPLaplace_large_radius_bounds (n := n) hp hα₀0 hκ_pos
      (le_max_left _ _) hBG_pos (le_max_left _ _) hBE_pos hr0 hs0 hsr hbig hBrΩ u
  · let B : Opens E := ⟨ball z r, isOpen_ball⟩
    have hBΩ : B ≤ Ω := SetLike.coe_subset_coe.mp hBrΩ
    let uB : W1p volume B (ENNReal.ofReal p) := W1p.restrictL hBΩ u
    have hguB : (W1p.gradient uB : E → E) =ᵐ[volume.restrict (ball z r)] W1p.gradient u :=
      W1p.gradient_restrictL_ae hBΩ u
    have huB_sol : ∀ φ : 𝓓(B, ℝ),
        ∫ x in ball z r, ⟪ρ x • metricPLaplaceVec p (G x) (W1p.gradient uB x),
          ∇ (φ : E → ℝ) x⟫_ℝ = ∫ x in ball z r, f x * φ x := fun φ ↦ by
      let ψ : 𝓓(Ω, ℝ) := TestFunction.monoCLM ℝ (Ω₂ := Ω) φ
      have hψ_coe : (ψ : E → ℝ) = (φ : E → ℝ) := by
        ext x; simp [ψ, TestFunction.monoCLM_apply, hBΩ]
      have hL : ∫ x in (Ω : Set E), ⟪ρ x • metricPLaplaceVec p (G x) (W1p.gradient u x),
          ∇ (ψ : E → ℝ) x⟫_ℝ =
          ∫ x in ball z r, ⟪ρ x • metricPLaplaceVec p (G x) (W1p.gradient uB x),
            ∇ (φ : E → ℝ) x⟫_ℝ := by
        rw [hψ_coe,
          φ.setIntegral_inner_gradient_eq_integral_inner_gradient _
            (φ.tsupport_subset.trans hBrΩ),
          ← φ.setIntegral_inner_gradient_eq_integral_inner_gradient _ φ.tsupport_subset]
        exact integral_congr_ae (hguB.symm.mono fun x hx ↦ by dsimp only; rw [hx])
      have hR : ∫ x in (Ω : Set E), f x * ψ x = ∫ x in ball z r, f x * φ x := by
        have hsupp : ∀ x ∉ ball z r, f x * φ x = 0 := fun x hx ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h), mul_zero]
        rw [hψ_coe,
          setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun x hx ↦ hsupp x fun h ↦ hx (hBrΩ h)),
          ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
      rw [← hL, ← hR]; exact hu_sol ψ
    have hz_mem : z ∈ ball z r := mem_ball_self hr0
    obtain ⟨R, hR_sym, _, _, hR_bnd, _, hR_flux⟩ :=
      exists_symm_sqrt_equiv hmG (hGs z hz_mem)
        (fun ξ ↦ (hGe z hz_mem ξ).1) (fun ξ ↦ (hGe z hz_mem ξ).2)
    let U : Opens E := preimageOpens R B
    have hU_sub : (U : Set E) ⊆ ball (R.symm z) (r / √m_G) := by
      rw [coe_preimageOpens]
      exact preimage_ball_subset_of_lower hmG R (fun ξ ↦ (hR_bnd ξ).1) z r
    have hp1_e : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff hp0).mpr hp
    obtain ⟨hEuc, hhEuc, -⟩ := existsUnique_isWeakPLaplaceDirichletSol_of_subset_ball
      hp1_e ENNReal.ofReal_ne_top (div_nonneg hr0.le (Real.sqrt_nonneg _)) hU_sub
      (w1pCompEquiv ENNReal.ofReal_ne_top R uB) 0
    obtain ⟨hhEuc_bdry, hhEuc_harm⟩ := isWeakPLaplaceDirichletSol_zero_iff.mp hhEuc
    let h : W1p volume B (ENNReal.ofReal p) := w1pCompEquivInv ENNReal.ofReal_ne_top R hEuc
    have hbdry : h - uB ∈ w1p0Submodule volume B (ENNReal.ofReal p) := by
      have h1 := w1pCompEquivInv_mem_w1p0Submodule ENNReal.ofReal_ne_top R hhEuc_bdry
      rwa [map_sub, w1pCompEquivInv_w1pCompEquiv] at h1
    have hh_harm : ∀ φ : W1p0 volume B (ENNReal.ofReal p),
        ∫ x in ball z r, ⟪metricPLaplaceVec p (G z) (W1p.gradient h x),
          W1p.gradient (φ : W1p volume B (ENNReal.ofReal p)) x⟫_ℝ = 0 := by
      change ∀ φ : W1p0 volume B (ENNReal.ofReal p),
        ∫ x in (B : Set E), ⟪metricPLaplaceVec p (G z) (W1p.gradient h x),
          W1p.gradient (φ : W1p volume B (ENNReal.ofReal p)) x⟫_ℝ = 0
      rw [← isWeakPHarmonic_w1pCompEquiv_iff hp R hR_sym (hR_flux hp) h,
        w1pCompEquiv_w1pCompEquivInv]
      exact hhEuc_harm
    have hpoinc : ‖W1p.value (uB - h)‖ ≤ 2 * r * ‖W1p.gradient (uB - h)‖ := by
      have hv_mem : uB - h ∈ w1p0Submodule volume B (ENNReal.ofReal p) := by
        have : uB - h = -(h - uB) := by abel
        rw [this]; exact Submodule.neg_mem _ hbdry
      exact W1p.norm_value_le_mul_norm_gradient_of_subset_ball subset_rfl hv_mem
    have hcmp_r := hcmp hr0 hr1 hρm hGm hfm hρb hρl hGs hGe hGl hfb hbdry hpoinc huB_sol hh_harm
    have hU_eq : ∫ x in ball z r, ‖W1p.gradient uB x‖ ^ p =
        ∫ x in ball z r, ‖W1p.gradient u x‖ ^ p :=
      integral_congr_ae (hguB.mono fun x hx ↦ congrArg (fun v ↦ ‖v‖ ^ p) hx)
    have hr_vol : r * (volume : Measure E).real (ball z r) = v₀ * r ^ ((n : ℝ) + 2) := by
      dsimp only [v₀]
      rw [volume_real_ball_eq (n := n) z hr0,
        show (n : ℝ) + 2 = ((n : ℝ) + 1) + 1 by ring, Real.rpow_add_one hr0.ne' ((n : ℝ) + 1)]
      ring
    rw [hU_eq, hr_vol] at hcmp_r
    have hh_growth := frozen_harmonic_growth hp hmG hMG hC₁ hr0 hs0 hsmall R hR_sym hR_bnd
      (hR_flux hp) hbdry hh_harm hE1
    have hh_excess := frozen_harmonic_excess hp hmG hMG hC₂ hr0 hs0 hsmall R hR_sym hR_bnd
      (hR_flux hp) hbdry hh_harm hE2
    rw [hU_eq] at hh_growth hh_excess
    exact metricPLaplace_combine_small_radius (n := n) hp (le_max_right _ _) rfl
      (le_max_right _ _) rfl hr0 hs0 hsr hBrΩ hguB hcmp_r hh_growth hh_excess

end FrozenDecay

/-! ### 3. Morrey iteration and Campanato `C^{1,α}` regularity -/

section CampanatoHolder

private lemma campanato_morrey_bound {p η δ A_G B_G R : ℝ}
    (hp0 : 0 < p) (hη0 : 0 < η) (hδ0 : 0 < δ) (hAG : 0 < A_G) (hBG : 0 < B_G) (hR : 0 < R)
    [Fact (1 ≤ ENNReal.ofReal p)] {x₀ : E}
    {u : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)}
    (hdecay_G : ∀ {z : E}, z ∈ ball x₀ (R / 2) → ∀ {s r : ℝ},
      0 < s → s ≤ r → r ≤ min (R / 2) 1 →
      ∫ x in ball z s, ‖W1p.gradient u x‖ ^ p ≤
        A_G * ((s / r) ^ ((n : ℝ) + 1) + r ^ η) *
          (∫ x in ball z r, ‖W1p.gradient u x‖ ^ p) + B_G * r ^ ((n : ℝ) + 2)) :
    ∃ r₀ > 0, r₀ ≤ R / 2 ∧ r₀ ≤ 1 ∧ ∃ K_M > 0,
      ∀ {z : E}, z ∈ ball x₀ (R / 2) → ∀ {r : ℝ}, 0 < r → r ≤ r₀ →
        ∫ x in ball z r, ‖W1p.gradient u x‖ ^ p ≤ K_M * r ^ ((n : ℝ) + 1 - δ) := by
  obtain ⟨ε₀, C_it, hε₀, hCit, hiter⟩ :=
    TauCeti.exists_le_mul_div_rpow_mul_add_mul_rpow_of_le_mul_add
      (A := A_G) (α := (n : ℝ) + 1) (β := (n : ℝ) + 1 - δ) (γ := (n : ℝ) + 1 - δ)
      hAG.le (by linarith) (by linarith)
  let r₀ : ℝ := min (min (R / 2) 1) (min ε₀ 1 ^ (1 / η))
  have hr₀_pos : 0 < r₀ :=
    lt_min (lt_min (half_pos hR) one_pos) (Real.rpow_pos_of_pos (lt_min hε₀ one_pos) _)
  have hr₀_le_min : r₀ ≤ min (R / 2) 1 := min_le_left _ _
  have hr₀_le_R2 : r₀ ≤ R / 2 := hr₀_le_min.trans (min_le_left _ _)
  have hr₀_le1 : r₀ ≤ 1 := hr₀_le_min.trans (min_le_right _ _)
  have hr₀_η : r₀ ^ η ≤ ε₀ := by
    have h2 := Real.rpow_le_rpow hr₀_pos.le (min_le_right (min (R / 2) 1) _) hη0.le
    rw [← Real.rpow_mul (lt_min hε₀ one_pos).le, one_div_mul_cancel hη0.ne',
      Real.rpow_one] at h2
    exact h2.trans (min_le_left _ _)
  have hu_int_R : IntegrableOn (fun x ↦ ‖W1p.gradient u x‖ ^ p) (ball x₀ R) volume :=
    integrableOn_norm_gradient_rpow_of_subset hp0 u subset_rfl
  let U_tot : ℝ := ∫ x in ball x₀ R, ‖W1p.gradient u x‖ ^ p
  have hUtot_nn : 0 ≤ U_tot := integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  let K_M : ℝ := C_it * (r₀ ^ (-((n : ℝ) + 1 - δ)) * U_tot + B_G)
  have hKM_pos : 0 < K_M :=
    mul_pos hCit (add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) hUtot_nn) hBG)
  refine ⟨r₀, hr₀_pos, hr₀_le_R2, hr₀_le1, K_M, hKM_pos, ?_⟩
  intro z hz r hr0 hrr₀
  have hsub_R : ∀ {t : ℝ}, t ≤ r₀ → ball z t ⊆ ball x₀ R := fun {t} ht y hy ↦ by
    rw [mem_ball] at hz hy ⊢
    calc dist y x₀ ≤ dist y z + dist z x₀ := dist_triangle y z x₀
      _ < t + R / 2 := add_lt_add hy hz
      _ ≤ R / 2 + R / 2 := by linarith [ht.trans hr₀_le_R2]
      _ = R := add_halves R
  let φ : ℝ → ℝ := fun t ↦ ∫ x in ball z t, ‖W1p.gradient u x‖ ^ p
  have hφ_nn : ∀ t ∈ Ioc 0 r₀, 0 ≤ φ t := fun t _ ↦
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hφ_mono : MonotoneOn φ (Ioc 0 r₀) := fun a _ b hb hab ↦
    setIntegral_mono_set (hu_int_R.mono_set (hsub_R hb.2))
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      (Eventually.of_forall (ball_subset_ball hab))
  have hφ_step : ∀ s t, 0 < s → s ≤ t → t ≤ r₀ →
      φ s ≤ A_G * ((s / t) ^ ((n : ℝ) + 1) + r₀ ^ η) * φ t +
        B_G * t ^ ((n : ℝ) + 1 - δ) := fun s t hs hst htr₀ ↦ by
    have ht0 : 0 < t := hs.trans_le hst
    have h1 := hdecay_G hz hs hst (htr₀.trans hr₀_le_min)
    have h2 : t ^ η ≤ r₀ ^ η := Real.rpow_le_rpow ht0.le htr₀ hη0.le
    have h3 : t ^ ((n : ℝ) + 2) ≤ t ^ ((n : ℝ) + 1 - δ) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 (htr₀.trans hr₀_le1) (by linarith)
    have h4 : A_G * ((s / t) ^ ((n : ℝ) + 1) + t ^ η) * φ t ≤
        A_G * ((s / t) ^ ((n : ℝ) + 1) + r₀ ^ η) * φ t :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) hAG.le) (hφ_nn t ⟨ht0, htr₀⟩)
    exact h1.trans (add_le_add h4 (mul_le_mul_of_nonneg_left h3 hBG.le))
  have hbound := hiter hBG.le hr₀_η hφ_mono hφ_nn hφ_step r r₀ hr0 hrr₀ le_rfl
  have hφr₀_le : φ r₀ ≤ U_tot :=
    setIntegral_mono_set hu_int_R
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      (Eventually.of_forall (hsub_R le_rfl))
  have hratio_nn : 0 ≤ (r / r₀) ^ ((n : ℝ) + 1 - δ) :=
    Real.rpow_nonneg (div_nonneg hr0.le hr₀_pos.le) _
  have hstep :
      C_it * ((r / r₀) ^ ((n : ℝ) + 1 - δ) * φ r₀ + B_G * r ^ ((n : ℝ) + 1 - δ)) ≤
      C_it * ((r / r₀) ^ ((n : ℝ) + 1 - δ) * U_tot + B_G * r ^ ((n : ℝ) + 1 - δ)) :=
    mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hφr₀_le hratio_nn) le_rfl) hCit.le
  refine (hbound.trans hstep).trans_eq ?_
  dsimp only [K_M]
  rw [Real.div_rpow hr0.le hr₀_pos.le, div_eq_mul_inv, ← Real.rpow_neg hr₀_pos.le]
  ring

private lemma campanato_osc_exponents {α₀ η β δ σ t : ℝ}
    (hη1 : η ≤ 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hδ0 : 0 < δ)
    (hδ_le_η2 : δ ≤ η / 2) (hδ_le_α : δ ≤ (1 - β) * α₀ / 2)
    (hσ_le_η : σ ≤ η / 4) (hσ_le_α : σ ≤ (1 - β) * α₀ / 2)
    (hβ_eq : β * ((n : ℝ) + 1 + η / 2) = (n : ℝ) + 1 + η / 4)
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ((t / t ^ β) ^ ((n : ℝ) + 1 + α₀) * (t ^ β) ^ ((n : ℝ) + 1 - δ) ≤
      t ^ ((n : ℝ) + 1 + σ)) ∧
    ((t ^ β) ^ η * (t ^ β) ^ ((n : ℝ) + 1 - δ) ≤ t ^ ((n : ℝ) + 1 + σ)) ∧
    ((t ^ β) ^ ((n : ℝ) + 2) ≤ t ^ ((n : ℝ) + 1 + σ)) := by
  have hr_pos : 0 < t ^ β := Real.rpow_pos_of_pos ht0 β
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.div_rpow ht0.le hr_pos.le, div_eq_mul_inv, ← Real.rpow_mul ht0.le,
      ← Real.rpow_neg ht0.le, ← Real.rpow_mul ht0.le,
      ← Real.rpow_add ht0, ← Real.rpow_add ht0]
    refine Real.rpow_le_rpow_of_exponent_ge ht0 ht1 ?_
    have hβδ : β * δ ≤ δ := mul_le_of_le_one_left hδ0.le hβ1.le
    have hring :
        ((n : ℝ) + 1 + α₀) + -(β * ((n : ℝ) + 1 + α₀)) + β * ((n : ℝ) + 1 - δ) =
        ((n : ℝ) + 1) + (1 - β) * α₀ - β * δ := by ring
    rw [hring]; linarith
  · rw [← Real.rpow_add hr_pos, ← Real.rpow_mul ht0.le]
    refine Real.rpow_le_rpow_of_exponent_ge ht0 ht1 ?_
    have h4 := mul_le_mul_of_nonneg_left
      (show (n : ℝ) + 1 + η / 2 ≤ η + ((n : ℝ) + 1 - δ) by linarith) hβ0.le
    linarith
  · rw [← Real.rpow_mul ht0.le]
    refine Real.rpow_le_rpow_of_exponent_ge ht0 ht1 ?_
    have h4 := mul_le_mul_of_nonneg_left (show (n : ℝ) + 1 + η / 2 ≤ (n : ℝ) + 2 by
      linarith) hβ0.le
    linarith

private lemma campanato_osc_bound {p α₀ η β δ σ A_E B_E R r₀ K_M : ℝ}
    (hp : 1 < p) (hη1 : η ≤ 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hδ0 : 0 < δ)
    (hδ_le_η2 : δ ≤ η / 2) (hδ_le_α : δ ≤ (1 - β) * α₀ / 2)
    (hσ_le_η : σ ≤ η / 4) (hσ_le_α : σ ≤ (1 - β) * α₀ / 2)
    (hβ_eq : β * ((n : ℝ) + 1 + η / 2) = (n : ℝ) + 1 + η / 4)
    (hAE : 0 < A_E) (hBE : 0 < B_E) (hKM : 0 < K_M)
    (hr₀_pos : 0 < r₀) (hr₀_le_R2 : r₀ ≤ R / 2) (hr₀_le1 : r₀ ≤ 1)
    [Fact (1 ≤ ENNReal.ofReal p)] {x₀ : E}
    {u : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)}
    (hdecay_E : ∀ {z : E}, z ∈ ball x₀ (R / 2) → ∀ {s r : ℝ},
      0 < s → s ≤ r → r ≤ r₀ →
      ∫ x in ball z s, ‖W1p.gradient u x - ⨍ y in ball z s, W1p.gradient u y‖ ^ p ≤
        A_E * ((s / r) ^ ((n : ℝ) + 1 + α₀) + r ^ η) *
          (∫ x in ball z r, ‖W1p.gradient u x‖ ^ p) + B_E * r ^ ((n : ℝ) + 2))
    (hMorrey : ∀ {z : E}, z ∈ ball x₀ (R / 2) → ∀ {r : ℝ}, 0 < r → r ≤ r₀ →
      ∫ x in ball z r, ‖W1p.gradient u x‖ ^ p ≤ K_M * r ^ ((n : ℝ) + 1 - δ)) :
    let r₁ := min r₀ (r₀ ^ (1 / β))
    let M_osc := ((2 * A_E * K_M + B_E) / (volume : Measure E).real (ball (0 : E) 1)) ^ (1 / p)
    ∀ z ∈ ball x₀ (R / 2), ∀ t, 0 < t → t ≤ r₁ →
      ⨍ y in closedBall z t,
          ‖W1p.gradient u y - ⨍ w in closedBall z t, W1p.gradient u w‖ ≤
        M_osc * t ^ (σ / p) := by
  intro r₁ M_osc z hz t ht0 htr₁
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hv₀_pos : 0 < (volume : Measure E).real (ball (0 : E) 1) :=
    measureReal_ball_pos volume 0 one_pos
  have htr₀ : t ≤ r₀ := htr₁.trans (min_le_left _ _)
  have ht1 : t ≤ 1 := htr₀.trans hr₀_le1
  have hr_pos : 0 < t ^ β := Real.rpow_pos_of_pos ht0 β
  have htr : t ≤ t ^ β := by
    conv_lhs => rw [← Real.rpow_one t]
    exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hβ1.le
  have hrr₀ : t ^ β ≤ r₀ := by
    have h2 := Real.rpow_le_rpow ht0.le (htr₁.trans (min_le_right _ _)) hβ0.le
    rwa [← Real.rpow_mul hr₀_pos.le, one_div_mul_cancel hβ0.ne', Real.rpow_one] at h2
  obtain ⟨hexp1, hexp2, hexp3⟩ := campanato_osc_exponents (n := n)
    hη1 hβ0 hβ1 hδ0 hδ_le_η2 hδ_le_α hσ_le_η hσ_le_α hβ_eq ht0 ht1
  have hLp_int :
      ∫ y in ball z t, ‖W1p.gradient u y - ⨍ w in ball z t, W1p.gradient u w‖ ^ p ≤
      (2 * A_E * K_M + B_E) * t ^ ((n : ℝ) + 1 + σ) := by
    have hfac_nn : 0 ≤ A_E * ((t / t ^ β) ^ ((n : ℝ) + 1 + α₀) + (t ^ β) ^ η) :=
      mul_nonneg hAE.le (add_nonneg (Real.rpow_nonneg (div_nonneg ht0.le hr_pos.le) _)
        (Real.rpow_nonneg hr_pos.le _))
    have h1 := (hdecay_E hz ht0 htr hrr₀).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hMorrey hz hr_pos hrr₀) hfac_nn) le_rfl)
    have hrew : A_E * ((t / t ^ β) ^ ((n : ℝ) + 1 + α₀) + (t ^ β) ^ η) *
          (K_M * (t ^ β) ^ ((n : ℝ) + 1 - δ)) + B_E * (t ^ β) ^ ((n : ℝ) + 2) =
        A_E * K_M * ((t / t ^ β) ^ ((n : ℝ) + 1 + α₀) * (t ^ β) ^ ((n : ℝ) + 1 - δ)) +
          A_E * K_M * ((t ^ β) ^ η * (t ^ β) ^ ((n : ℝ) + 1 - δ)) +
          B_E * (t ^ β) ^ ((n : ℝ) + 2) := by ring
    rw [hrew] at h1
    have hAK : 0 ≤ A_E * K_M := mul_nonneg hAE.le hKM.le
    have h2 :
        A_E * K_M * ((t / t ^ β) ^ ((n : ℝ) + 1 + α₀) * (t ^ β) ^ ((n : ℝ) + 1 - δ)) +
          A_E * K_M * ((t ^ β) ^ η * (t ^ β) ^ ((n : ℝ) + 1 - δ)) +
          B_E * (t ^ β) ^ ((n : ℝ) + 2) ≤
        A_E * K_M * t ^ ((n : ℝ) + 1 + σ) + A_E * K_M * t ^ ((n : ℝ) + 1 + σ) +
          B_E * t ^ ((n : ℝ) + 1 + σ) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hexp1 hAK)
        (mul_le_mul_of_nonneg_left hexp2 hAK)) (mul_le_mul_of_nonneg_left hexp3 hBE.le)
    exact (h1.trans h2).trans_eq (by ring)
  have hLp_avg :
      ⨍ y in ball z t, ‖W1p.gradient u y - ⨍ w in ball z t, W1p.gradient u w‖ ^ p ≤
      ((2 * A_E * K_M + B_E) / (volume : Measure E).real (ball (0 : E) 1)) * t ^ σ := by
    rw [setAverage_eq, smul_eq_mul, volume_real_ball_eq (n := n) z ht0]
    have h1 := mul_le_mul_of_nonneg_left hLp_int (by positivity :
      (0 : ℝ) ≤ (t ^ ((n : ℝ) + 1) * (volume : Measure E).real (ball (0 : E) 1))⁻¹)
    refine h1.trans_eq ?_
    rw [Real.rpow_add ht0 ((n : ℝ) + 1) σ]
    have htne : t ^ ((n : ℝ) + 1) ≠ 0 := (Real.rpow_pos_of_pos ht0 _).ne'
    field_simp [htne, hv₀_pos.ne']
  have hsub_t : ball z t ⊆ ball x₀ R := fun y hy ↦ by
    rw [mem_ball] at hz hy ⊢
    calc dist y x₀ ≤ dist y z + dist z x₀ := dist_triangle y z x₀
      _ < t + R / 2 := add_lt_add hy hz
      _ ≤ R / 2 + R / 2 := by linarith [htr₀.trans hr₀_le_R2]
      _ = R := add_halves R
  have hL1_ball :
      ⨍ y in ball z t, ‖W1p.gradient u y - ⨍ w in ball z t, W1p.gradient u w‖ ≤
      M_osc * t ^ (σ / p) := by
    have : IsFiniteMeasure ((volume : Measure E).restrict (ball z t)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hlp_sub : MemLp (fun y ↦ W1p.gradient u y - ⨍ w in ball z t, W1p.gradient u w)
        (ENNReal.ofReal p) (volume.restrict (ball z t)) :=
      ((Lp.memLp (W1p.gradient u)).mono_measure
        (Measure.restrict_mono_set volume hsub_t)).sub (memLp_const _)
    have h1 := setAverage_norm_le_rpow_setAverage_rpow hp
      (measureReal_ball_pos volume z ht0) measure_ball_lt_top.ne hlp_sub
    have h2 := Real.rpow_le_rpow
      (by
        rw [setAverage_eq, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr (measureReal_ball_pos volume z ht0).le)
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p))
      hLp_avg (by positivity : (0 : ℝ) ≤ 1 / p)
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg ht0.le σ),
      ← Real.rpow_mul ht0.le, mul_one_div] at h2
    exact h1.trans h2
  have hrest := restrict_closedBall_eq_restrict_ball z t
  simpa only [hrest] using hL1_ball

private lemma campanato_upgrade_c1_holder {p α R r₁ M_osc : ℝ}
    (hp : 1 < p) (hα0 : 0 < α) (hR : 0 < R) (hr₁_pos : 0 < r₁) (hr₁_le : r₁ ≤ R / 2)
    [Fact (1 ≤ ENNReal.ofReal p)] {x₀ : E}
    {u : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)}
    (hosc : ∀ z ∈ ball x₀ (R / 2), ∀ t, 0 < t → t ≤ r₁ →
      ⨍ y in closedBall z t,
          ‖W1p.gradient u y - ⨍ w in closedBall z t, W1p.gradient u w‖ ≤
        M_osc * t ^ α) :
    ∃ (v : E → ℝ) (K : ℝ≥0),
      ContDiffOn ℝ 1 v (ball x₀ (R / 2)) ∧
      W1p.value u =ᵐ[volume.restrict (ball x₀ (R / 2))] v ∧
      W1p.gradient u =ᵐ[volume.restrict (ball x₀ (R / 2))] ∇ v ∧
      HolderOnWith K (Real.toNNReal α) (∇ v) (ball x₀ (R / 2)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hv₀_pos : 0 < (volume : Measure E).real (ball (0 : E) 1) :=
    measureReal_ball_pos volume 0 one_pos
  have hu_int_R : IntegrableOn (fun x ↦ ‖W1p.gradient u x‖ ^ p) (ball x₀ R) volume :=
    integrableOn_norm_gradient_rpow_of_subset hp0 u subset_rfl
  have hsub_r₁ : ∀ {z : E}, z ∈ ball x₀ (R / 2) → ball z r₁ ⊆ ball x₀ R := by
    intro z hz y hy
    rw [mem_ball] at hz hy ⊢
    calc dist y x₀ ≤ dist y z + dist z x₀ := dist_triangle y z x₀
      _ < r₁ + R / 2 := add_lt_add hy hz
      _ ≤ R / 2 + R / 2 := by linarith
      _ = R := add_halves R
  let B_avg : ℝ := ((∫ x in ball x₀ R, ‖W1p.gradient u x‖ ^ p) /
    (r₁ ^ ((n : ℝ) + 1) * (volume : Measure E).real (ball (0 : E) 1))) ^ (1 / p)
  have havg_r₁ : ∀ z ∈ ball x₀ (R / 2),
      ‖⨍ y in closedBall z r₁, W1p.gradient u y‖ ≤ B_avg := fun z hz ↦ by
    have hrest := restrict_closedBall_eq_restrict_ball z r₁
    simp only [hrest]
    have hsub := hsub_r₁ hz
    have hvol_pos := measureReal_ball_pos volume z hr₁_pos
    have h1 : ‖⨍ y in ball z r₁, W1p.gradient u y‖ ≤
        ⨍ y in ball z r₁, ‖W1p.gradient u y‖ := by
      rw [setAverage_eq, setAverage_eq, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hvol_pos.le), smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
        (inv_nonneg.mpr hvol_pos.le)
    have h2 := setAverage_norm_le_rpow_setAverage_rpow hp hvol_pos measure_ball_lt_top.ne
      ((Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono_set volume hsub))
    have h3 : ⨍ y in ball z r₁, ‖W1p.gradient u y‖ ^ p ≤
        (∫ x in ball x₀ R, ‖W1p.gradient u x‖ ^ p) /
          (r₁ ^ ((n : ℝ) + 1) * (volume : Measure E).real (ball (0 : E) 1)) := by
      rw [setAverage_eq, smul_eq_mul, volume_real_ball_eq (n := n) z hr₁_pos, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right
        (setIntegral_mono_set hu_int_R
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
          (Eventually.of_forall hsub)) (by positivity)
    exact (h1.trans h2).trans (Real.rpow_le_rpow
      (by
        rw [setAverage_eq, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr hvol_pos.le)
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p))
      h3 (by positivity))
  have hint_closed : ∀ z ∈ ball x₀ (R / 2),
      IntegrableOn (W1p.gradient u : E → E) (closedBall z r₁) volume := fun z hz ↦ by
    change Integrable _ ((volume : Measure E).restrict (closedBall z r₁))
    rw [restrict_closedBall_eq_restrict_ball]
    have : IsFiniteMeasure ((volume : Measure E).restrict (ball z r₁)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    exact ((Lp.memLp (W1p.gradient u)).mono_measure
      (Measure.restrict_mono_set volume (hsub_r₁ hz))).integrable
        (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le)
  have hαnn_pos : (0 : ℝ≥0) < Real.toNNReal α := Real.toNNReal_pos.mpr hα0
  have hαnn_coe : (Real.toNNReal α : ℝ) = α := Real.coe_toNNReal α hα0.le
  have hhold_G := holderOnWith_preciseRepresentative_of_setAverage_norm_sub_le
    (μ := (volume : Measure E)) (f := (W1p.gradient u : E → E))
    (α := Real.toNNReal α) (S := ball x₀ (R / 2)) (ρ := r₁) (M := M_osc) (B := B_avg)
    hαnn_pos hr₁_pos hint_closed
    (fun z hz t ht0 htr₁ ↦ by rw [hαnn_coe]; exact hosc z hz t ht0 htr₁)
    havg_r₁
  let G_rep : E → E := preciseRepresentative volume (W1p.gradient u : E → E)
  have hG_cont : ContinuousOn G_rep (ball x₀ (R / 2)) := hhold_G.continuousOn hαnn_pos
  have hhalf_sub : ball x₀ (R / 2) ⊆ ball x₀ R := ball_subset_ball (half_le_self hR.le)
  have hgrad_ae : (W1p.gradient u : E → E) =ᵐ[volume.restrict (ball x₀ (R / 2))] G_rep :=
    ae_restrict_of_ae_restrict_of_subset hhalf_sub
      (ae_eq_restrict_preciseRepresentative isOpen_ball (W1p.locallyIntegrableOn_gradient u))
  let Bhalf : Opens E := ⟨ball x₀ (R / 2), isOpen_ball⟩
  have hweak : HasWeakFDerivOn volume Bhalf (W1p.value u) (fun x ↦ innerSL ℝ (G_rep x)) :=
    ((W1p.hasWeakFDerivOn u).mono (SetLike.coe_subset_coe.mp hhalf_sub)).congr_ae_deriv
      (hgrad_ae.fun_comp (innerSL ℝ))
  obtain ⟨v, hv_c1, huv_ae, hv_fderiv⟩ :=
    hweak.exists_contDiffOn_one_ae_eq ((innerSL ℝ).continuous.comp_continuousOn hG_cont)
  have hgrad_v : EqOn (∇ v) G_rep (ball x₀ (R / 2)) := fun x hx ↦
    (hasGradientAt_iff_hasFDerivAt.mpr (hv_fderiv x hx)).gradient
  have hhold_v : HolderOnWith _ (Real.toNNReal α) (∇ v) (ball x₀ (R / 2)) :=
    fun x hx y hy ↦ by rw [hgrad_v hx, hgrad_v hy]; exact hhold_G x hx y hy
  refine ⟨v, _, hv_c1, huv_ae, hgrad_ae.trans ?_, hhold_v⟩
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact (hgrad_v hx).symm

/-- **Local `C^{1,α}` regularity for weak solutions of metric `p`-Laplace equations with
Lipschitz coefficients (`1 < p < ∞`).**
The Hölder exponent `α(n, p) ∈ (0, 1)` is universal (independent of the ball radius, solution,
or ellipticity/Lipschitz constants). -/
theorem exists_contDiffOn_one_holder_grad_of_weakMetricPLaplace {p : ℝ} (hp : 1 < p) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ [Fact (1 ≤ ENNReal.ofReal p)] {x₀ : E} {R : ℝ}, 0 < R →
        ∀ {m_ρ M_ρ L_ρ m_G M_G L_G M_f : ℝ},
          0 < m_ρ → m_ρ ≤ M_ρ → 0 ≤ L_ρ → 0 < m_G → m_G ≤ M_G → 0 ≤ L_G →
            0 ≤ M_f →
        ∀ {ρ : E → ℝ} {G : E → (E →L[ℝ] E)} {f : E → ℝ},
          AEStronglyMeasurable ρ (volume.restrict (ball x₀ R)) →
          AEStronglyMeasurable G (volume.restrict (ball x₀ R)) →
          AEStronglyMeasurable f (volume.restrict (ball x₀ R)) →
          (∀ x ∈ ball x₀ R, m_ρ ≤ ρ x ∧ ρ x ≤ M_ρ) →
          (∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, |ρ x - ρ y| ≤ L_ρ * ‖x - y‖) →
          (∀ x ∈ ball x₀ R, (G x).toLinearMap.IsSymmetric) →
          (∀ x ∈ ball x₀ R, ∀ ξ,
            m_G * ‖ξ‖ ^ 2 ≤ ⟪G x ξ, ξ⟫_ℝ ∧
              ⟪G x ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2) →
          (∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, ‖G x - G y‖ ≤ L_G * ‖x - y‖) →
          (∀ᵐ x ∂volume.restrict (ball x₀ R), |f x| ≤ M_f) →
        ∀ {u : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)},
          (∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
            ∫ x in ball x₀ R, ⟪ρ x • metricPLaplaceVec p (G x) (W1p.gradient u x),
              ∇ (φ : E → ℝ) x⟫_ℝ = ∫ x in ball x₀ R, f x * φ x) →
          ∃ (v : E → ℝ) (K : ℝ≥0),
            ContDiffOn ℝ 1 v (ball x₀ (R / 2)) ∧
            W1p.value u =ᵐ[volume.restrict (ball x₀ (R / 2))] v ∧
            W1p.gradient u =ᵐ[volume.restrict (ball x₀ (R / 2))] ∇ v ∧
            HolderOnWith K (Real.toNNReal α) (∇ v) (ball x₀ (R / 2)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨α₀, hα₀0, _, hGE⟩ := exists_metricPLaplace_growth_and_excess (n := n) hp
  let η : ℝ := min (p / 2) 1
  have hη0 : 0 < η := lt_min (half_pos hp0) one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  let β : ℝ := ((n : ℝ) + 1 + η / 4) / ((n : ℝ) + 1 + η / 2)
  have hden_pos : 0 < (n : ℝ) + 1 + η / 2 := by positivity
  have hβ0 : 0 < β := div_pos (by positivity) hden_pos
  have hβ1 : β < 1 := (div_lt_one hden_pos).mpr (by linarith)
  have hβ_eq : β * ((n : ℝ) + 1 + η / 2) = (n : ℝ) + 1 + η / 4 := by
    dsimp only [β]; field_simp [hden_pos.ne']
  let δ : ℝ := min (η / 2) ((1 - β) * α₀ / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hη0) (by linarith [mul_pos (sub_pos.mpr hβ1) hα₀0])
  let σ : ℝ := min (η / 4) ((1 - β) * α₀ / 2)
  have hσ0 : 0 < σ := lt_min (by positivity) (by linarith [mul_pos (sub_pos.mpr hβ1) hα₀0])
  have hσ_lt1 : σ < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hα0 : 0 < σ / p := div_pos hσ0 hp0
  have hα1 : σ / p < 1 := (div_lt_one hp0).mpr (hσ_lt1.trans hp)
  refine ⟨σ / p, hα0, hα1, fun _ {x₀ R} hR {m_ρ M_ρ L_ρ m_G M_G L_G M_f}
    hmρ hMρ hLρ hmG hMG hLG hMf {ρ G f}
    hρm hGm hfm hρb hρl hGs hGe hGl hfb {u} hu_sol ↦ ?_⟩
  obtain ⟨A_G, B_G, A_E, B_E, hAG, hBG, hAE, hBE, hdecay⟩ :=
    hGE hmρ hMρ hLρ hmG hMG hLG hMf
  have hball_decay : ∀ {z : E}, z ∈ ball x₀ (R / 2) → ∀ {s r : ℝ},
      0 < s → s ≤ r → r ≤ min (R / 2) 1 →
      (∫ x in ball z s, ‖W1p.gradient u x‖ ^ p ≤
        A_G * ((s / r) ^ ((n : ℝ) + 1) + r ^ η) *
          (∫ x in ball z r, ‖W1p.gradient u x‖ ^ p) + B_G * r ^ ((n : ℝ) + 2)) ∧
      (∫ x in ball z s, ‖W1p.gradient u x - ⨍ y in ball z s, W1p.gradient u y‖ ^ p ≤
        A_E * ((s / r) ^ ((n : ℝ) + 1 + α₀) + r ^ η) *
          (∫ x in ball z r, ‖W1p.gradient u x‖ ^ p) + B_E * r ^ ((n : ℝ) + 2)) := by
    intro z hz s r hs hsr hrm
    have hr0 : 0 < r := hs.trans_le hsr
    have hsub : ball z r ⊆ ball x₀ R := fun y hy ↦ by
      rw [mem_ball] at hz hy ⊢
      calc dist y x₀ ≤ dist y z + dist z x₀ := dist_triangle y z x₀
        _ < r + R / 2 := add_lt_add hy hz
        _ ≤ R / 2 + R / 2 := by linarith [hrm.trans (min_le_left _ _)]
        _ = R := add_halves R
    have hzR : z ∈ ball x₀ R := hsub (mem_ball_self hr0)
    exact hdecay hr0 (hrm.trans (min_le_right _ _)) hsub
      (hρm.mono_measure (Measure.restrict_mono_set volume hsub))
      (hGm.mono_measure (Measure.restrict_mono_set volume hsub))
      (hfm.mono_measure (Measure.restrict_mono_set volume hsub))
      (fun x hx ↦ hρb x (hsub hx))
      (fun x hx ↦ (hρl x (hsub hx) z hzR).trans (mul_le_mul_of_nonneg_left
        (by simpa only [mem_ball, dist_eq_norm] using hx.le) hLρ))
      (fun x hx ↦ hGs x (hsub hx))
      (fun x hx ξ ↦ hGe x (hsub hx) ξ)
      (fun x hx ↦ (hGl x (hsub hx) z hzR).trans (mul_le_mul_of_nonneg_left
        (by simpa only [mem_ball, dist_eq_norm] using hx.le) hLG))
      (ae_restrict_of_ae_restrict_of_subset hsub hfb) hu_sol hs hsr
  obtain ⟨r₀, hr₀_pos, hr₀_le_R2, hr₀_le1, K_M, hKM_pos, hMorrey⟩ :=
    campanato_morrey_bound (n := n) hp0 hη0 hδ0 hAG hBG hR (u := u)
      (fun {_} hz {_ _} hs hsr hrm ↦ (hball_decay hz hs hsr hrm).1)
  have hosc := campanato_osc_bound (n := n) hp hη1 hβ0 hβ1 hδ0
    (min_le_left _ _) (min_le_right _ _) (min_le_left _ _) (min_le_right _ _) hβ_eq
    hAE hBE hKM_pos hr₀_pos hr₀_le_R2 hr₀_le1 (u := u)
    (fun {_} hz {_ _} hs hsr hrr₀ ↦ (hball_decay hz hs hsr (le_min (hrr₀.trans hr₀_le_R2)
      (hrr₀.trans hr₀_le1))).2) hMorrey
  exact campanato_upgrade_c1_holder (n := n) hp hα0 hR
    (lt_min hr₀_pos (Real.rpow_pos_of_pos hr₀_pos _)) ((min_le_left _ _).trans hr₀_le_R2) hosc

end CampanatoHolder

end TauCeti.PDE
end
