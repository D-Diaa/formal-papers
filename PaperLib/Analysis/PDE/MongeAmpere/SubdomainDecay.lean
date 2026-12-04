module

public import PaperLib.Analysis.PDE.MongeAmpere.ExhaustionGeometry
public import PaperLib.Analysis.PDE.MongeAmpere.LinearizedGreen
public import PaperLib.Analysis.PDE.MongeAmpere.LinearizedHarnack

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Smooth Exhaustion `(-ρ_t)^γ` Decay Estimate

Pure-proof under standard Lean axioms of the one-sided `(-ρ_t)^γ` decay estimate
`smooth_subdomain_gamma_upper` for
smooth solutions of driftless linearized Monge–Ampère equations `L_{u, 0} g = F` on uniformly
convex exhaustion subdomains (`n ≥ 2`, `q > n / 2`, `γ = min (1 / 2) (1 - n / (2 q))`), via the
affine tangent hyperplane barrier `L(z) = d₀^γ + γ d₀^(γ - 1) ⟪-∇ρ(x₀), z - x₀⟫`, the weighted
AM–GM gap `1 - γ - (1/16)^γ ≥ γ / 2`, the interior `L^q` maximum principle, and measure Harnack.
-/

public section

noncomputable section

open PaperLib.PDE (det_mongeAmpereHessian mongeAmpereDet mongeAmpereHessian
  mongeAmpereHessian_posSemidef_of_convexOn)
namespace TauCeti.PDE

open Filter InnerProductSpace Matrix _root_.MeasureTheory Metric Module Set
open TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

section Helpers

/-- Homeomorphism underlying `mongeAmpereSectionMap y h A`. -/
private lemma sectionMap_homeomorph_dec {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) {h : ℝ}
    (hh : 0 < h) (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∃ e : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n),
      ⇑e = mongeAmpereSectionMap y h A := by
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  refine ⟨
    { toFun := mongeAmpereSectionMap y h A
      invFun := fun z ↦ (Real.sqrt h)⁻¹ • A (z - y)
      left_inv := fun z ↦ by
        simp [mongeAmpereSectionMap_apply, smul_smul, inv_mul_cancel₀ hs.ne']
      right_inv := fun z ↦ by
        simp [mongeAmpereSectionMap_apply, smul_smul, mul_inv_cancel₀ hs.ne']
      continuous_toFun := by
        have : mongeAmpereSectionMap y h A = fun z ↦ y + Real.sqrt h • A.symm z :=
          funext fun z ↦ mongeAmpereSectionMap_apply y h A z
        rw [this]; fun_prop
      continuous_invFun := by fun_prop }, rfl⟩

/-- Any continuous affine function `z ↦ ℓ z + c` lies in the kernel of `L_{u, 0}`. -/
private lemma linearizedMongeAmpereDriftOp_clm_add_const_zero {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    linearizedMongeAmpereDriftOp u 0 (fun z ↦ ℓ z + c) x = 0 := by
  have hd1 : fderiv ℝ (fun z ↦ ℓ z + c) = fun _ ↦ ℓ :=
    funext fun _ ↦ (ℓ.hasFDerivAt.add_const c).fderiv
  rw [linearizedMongeAmpereDriftOp_eq_sum_add_inner, Pi.zero_apply, inner_zero_left, add_zero,
    hd1]
  simp [fderiv_const_apply]

/-- Elementary sublevel properties of a normalized convex section `S`. -/
private lemma sublevel_props_dec {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hSo : IsOpen S) (hSc : Convex ℝ S)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : ContinuousOn u (closure S))
    (hu_conv : ConvexOn ℝ S u) (hu_fr : ∀ z ∈ frontier S, u z = 1)
    {s : ℝ} (hs1 : s < 1) :
    let D := {y ∈ S | u y < s}
    IsOpen D ∧ Convex ℝ D ∧ closure D ⊆ S ∧
      (∀ z ∈ closure D, u z ≤ s) ∧ (∀ z ∈ frontier D, u z = s) := by
  intro D
  have hDo : IsOpen D :=
    (hu_cont.mono subset_closure).isOpen_inter_preimage hSo isOpen_Iio
  have hDc : Convex ℝ D := by
    intro a ha b hb s_c t_c hs ht hst
    refine ⟨hSc ha.1 hb.1 hs ht hst, ?_⟩
    have hcv := hu_conv.2 ha.1 hb.1 hs ht hst
    simp only [smul_eq_mul] at hcv
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · have ht1 : t_c = 1 := by linarith only [hst]
      subst ht1; linarith only [hcv, hb.2]
    · have h1 : s_c * u a < s_c * s := mul_lt_mul_of_pos_left ha.2 hs_pos
      have h2 : t_c * u b ≤ t_c * s := mul_le_mul_of_nonneg_left hb.2.le ht
      have heq : s_c * s + t_c * s = s := by rw [← add_mul, hst, one_mul]
      linarith only [hcv, h1, h2, heq]
  have hsub : D ⊆ S := fun _ hw ↦ hw.1
  have hDcl_le : ∀ z ∈ closure D, u z ≤ s := fun z hz ↦ by
    obtain ⟨seq, hseq, hlim⟩ := mem_closure_iff_seq_limit.mp hz
    have hz_cl : z ∈ closure S := closure_mono hsub hz
    have hcont := (hu_cont.continuousWithinAt hz_cl).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
        (Eventually.of_forall fun k ↦ subset_closure (hseq k).1))
    exact le_of_tendsto hcont (Eventually.of_forall fun k ↦ (hseq k).2.le)
  have hDcl_sub : closure D ⊆ S := fun z hz ↦ by
    have hz_cl : z ∈ closure S := closure_mono hsub hz
    by_contra hnot
    have hfr : z ∈ frontier S := hSo.frontier_eq.symm ▸ ⟨hz_cl, hnot⟩
    linarith only [hDcl_le z hz, hu_fr z hfr, hs1]
  have hDfr : ∀ z ∈ frontier D, u z = s := fun z hz ↦ by
    have hle : u z ≤ s := hDcl_le z hz.1
    have hzS : z ∈ S := hDcl_sub hz.1
    have hge : s ≤ u z := by
      by_contra hlt; push Not at hlt
      exact (hDo.frontier_eq.symm ▸ hz).2 ⟨hzS, hlt⟩
    exact le_antisymm hle hge
  exact ⟨hDo, hDc, hDcl_sub, hDcl_le, hDfr⟩

/-- Convexity and `u 0 = 0`, `u ≤ 1` on `S ⊇ ball 0 r₁` imply `u ≤ 1 / 2` on `ball 0 (r₁ / 2)`. -/
private lemma half_ball_le_half_dec {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hball : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_conv : ConvexOn ℝ S u)
    (hu0 : u 0 = 0) (hu_le1 : ∀ y ∈ S, u y ≤ 1)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (r₁ / 2)) :
    y ∈ S ∧ u y ≤ 1 / 2 := by
  have hyS : y ∈ S := hball (ball_subset_ball (by linarith only [hr₁]) hy)
  have h2y_ball : (2 : ℝ) • y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₁ := by
    rw [mem_ball_zero_iff] at hy ⊢
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [hy]
  have h0S : (0 : EuclideanSpace ℝ (Fin n)) ∈ S := hball (mem_ball_self hr₁)
  have h2yS : (2 : ℝ) • y ∈ S := hball h2y_ball
  have hcomb : (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin n)) + (1 / 2 : ℝ) • ((2 : ℝ) • y) = y := by
    simp [smul_smul]
  have hcv := hu_conv.2 h0S h2yS (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hcomb, hu0, smul_eq_mul, smul_eq_mul] at hcv
  exact ⟨hyS, by linarith only [hcv, hu_le1 _ h2yS]⟩

/-- Elementary weighted AM–GM bound: for `γ ∈ (0, 1/2]`, `1 - γ - (1/16)^γ ≥ γ / 2`. -/
private lemma amgm_sixteenth_bound {γ : ℝ} (hγ0 : 0 < γ) (hγ_half : γ ≤ 1 / 2) :
    γ / 2 ≤ 1 - γ - (1 / 16 : ℝ) ^ γ := by
  have h2γ_nn : 0 ≤ 2 * γ := by linarith only [hγ0]
  have h1m_nn : 0 ≤ 1 - 2 * γ := by linarith only [hγ_half]
  have hgm := Real.geom_mean_le_arith_mean2_weighted h2γ_nn h1m_nn
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 1) (by ring)
  rw [Real.one_rpow, mul_one] at hgm
  have hpow : (1 / 16 : ℝ) ^ γ = (1 / 4 : ℝ) ^ (2 * γ) := by
    have h16 : (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h16, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  linarith only [hgm, hpow]

/-- Continuity of `Q x = if x ∈ D then g x / (-ρ_t x)^γ else 0` when `|g x| ≤ C_lin * (-ρ_t x)`
and `γ ∈ (0, 1)`. -/
private lemma continuousOn_ratio_pow_dec {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ D)] (hDo : IsOpen D)
    {ρ_t g : EuclideanSpace ℝ (Fin n) → ℝ} {γ C_lin : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hC_nn : 0 ≤ C_lin)
    (hρ_cont : ContinuousOn ρ_t (closure D))
    (hρ_neg : ∀ x ∈ D, ρ_t x < 0) (hρ_fr : ∀ x ∈ frontier D, ρ_t x = 0)
    (hg_cont : ContinuousOn g (closure D))
    (hg_bd : ∀ x ∈ D, |g x| ≤ C_lin * (-ρ_t x)) :
    ContinuousOn (fun x ↦ if x ∈ D then g x / (-ρ_t x) ^ γ else 0) (closure D) := by
  set Q : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ if x ∈ D then g x / (-ρ_t x) ^ γ else 0
  intro x hx
  by_cases hxD : x ∈ D
  · have hmem : D ∈ 𝓝[closure D] x :=
      mem_nhdsWithin_of_mem_nhds (hDo.mem_nhds hxD)
    have hcongr : Q =ᶠ[𝓝[closure D] x] fun z ↦ g z / (-ρ_t z) ^ γ :=
      Filter.eventually_of_mem hmem fun z hz ↦ by simp [Q, hz]
    have hden_ne : (-ρ_t x) ^ γ ≠ 0 := (Real.rpow_pos_of_pos (neg_pos.mpr (hρ_neg x hxD)) γ).ne'
    have hdiv : ContinuousWithinAt (fun z ↦ g z / (-ρ_t z) ^ γ) (closure D) x :=
      (hg_cont x hx).div
        ((Real.continuous_rpow_const hγ0.le).continuousAt.comp_continuousWithinAt
          (hρ_cont x hx).neg) hden_ne
    exact hdiv.congr_of_eventuallyEq hcongr (by simp [Q, hxD])
  · have hx_fr : x ∈ frontier D := hDo.frontier_eq.symm ▸ ⟨hx, hxD⟩
    have hQx : Q x = 0 := by simp [Q, hxD]
    rw [ContinuousWithinAt, Metric.tendsto_nhds, hQx]
    intro ε hε
    have hlim_bd : Tendsto (fun z ↦ C_lin * (-ρ_t z) ^ (1 - γ)) (𝓝[closure D] x) (𝓝 0) := by
      have h1 : Tendsto (fun z ↦ (-ρ_t z) ^ (1 - γ)) (𝓝[closure D] x)
          (𝓝 ((-ρ_t x) ^ (1 - γ))) :=
        (Real.continuous_rpow_const (by linarith only [hγ1])).continuousAt.tendsto.comp
          (hρ_cont x hx).neg.tendsto
      rw [hρ_fr x hx_fr, neg_zero, Real.zero_rpow (by linarith only [hγ1])] at h1
      simpa using h1.const_mul C_lin
    filter_upwards [Metric.tendsto_nhds.mp hlim_bd ε hε] with z hz
    rw [Real.dist_eq, sub_zero] at hz ⊢
    by_cases hzD : z ∈ D
    · have hdz_pos : 0 < -ρ_t z := neg_pos.mpr (hρ_neg z hzD)
      have hpow_pos : 0 < (-ρ_t z) ^ γ := Real.rpow_pos_of_pos hdz_pos γ
      have hsplit : (-ρ_t z) / (-ρ_t z) ^ γ = (-ρ_t z) ^ (1 - γ) := by
        rw [Real.rpow_sub hdz_pos, Real.rpow_one]
      have hQ_le : |Q z| ≤ C_lin * (-ρ_t z) ^ (1 - γ) := by
        simp only [Q, hzD, ↓reduceIte, abs_div, abs_of_pos hpow_pos]
        calc |g z| / (-ρ_t z) ^ γ ≤ (C_lin * (-ρ_t z)) / (-ρ_t z) ^ γ :=
              div_le_div_of_nonneg_right (hg_bd z hzD) hpow_pos.le
          _ = C_lin * ((-ρ_t z) / (-ρ_t z) ^ γ) := by ring
          _ = C_lin * (-ρ_t z) ^ (1 - γ) := by rw [hsplit]
      have hnn : 0 ≤ C_lin * (-ρ_t z) ^ (1 - γ) :=
        mul_nonneg hC_nn (Real.rpow_nonneg hdz_pos.le _)
      rw [abs_of_nonneg hnn] at hz
      exact lt_of_le_of_lt hQ_le hz
    · simp only [Q, hzD, ↓reduceIte, abs_zero]
      exact hε

end Helpers

/-! ### Section 2: Smooth exhaustion `(-ρ_t)^γ` decay via tangent hyperplane barrier -/

section SmoothDecay

/-- **One-sided `(-ρ_t)^γ` decay on a smooth exhaustion subdomain** (`n ≥ 2`, `q > n / 2`,
`γ = min (1/2) (1 - n / (2 q))`). Uses the affine tangent hyperplane `L(z)` at the maximum `x₀` of
`g / (-ρ_t)^γ`, the weighted AM–GM gap `1 - γ - (1/16)^γ ≥ γ / 2`, the interior `L^q` maximum
principle (`linearizedMongeAmpere_interior_lq_max_principle`), and the measure Harnack inequality
(`linearizedMongeAmpere_measure_harnack`). -/
theorem smooth_subdomain_gamma_upper {n : ℕ} (hn : 2 ≤ n)
    {lam Lam g_max R_ρ C₄ C₆ C_h : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hg_max : 0 < g_max)
    (hR_ρ : 1 ≤ R_ρ) (hC₄ : 1 ≤ C₄) (hC₆ : 0 < C₆) (hCh : 0 < C_h)
    {q : ℝ≥0∞} (hq : ENNReal.ofReal ((n : ℝ) / 2) < q) (hq_top : q ≠ ⊤) :
    let σ : ℝ := 1 - (n : ℝ) / (2 * q.toReal)
    let γ : ℝ := min (1 / 2) σ
    0 < σ ∧ 0 < γ ∧ γ ≤ 1 / 2 ∧ γ ≤ σ ∧
    ∃ C_dec : ℝ, 0 < C_dec ∧
      ∀ {D U : Set (EuclideanSpace ℝ (Fin n))} {ρ_t u F g : EuclideanSpace ℝ (Fin n) → ℝ}
        {C_lin : ℝ},
        IsOpen D → Bornology.IsBounded D → Convex ℝ D → D.Nonempty →
        IsOpen U → closure D ⊆ U →
        ContinuousOn ρ_t (closure D) →
        (∀ x ∈ closure D, ρ_t x ≤ 0 ∧ -ρ_t x ≤ R_ρ) →
        (∀ x ∈ D, ρ_t x < 0) →
        (∀ x ∈ frontier D, ρ_t x = 0) →
        (∀ x₀ ∈ D, ∃ g_a : EuclideanSpace ℝ (Fin n),
          ∀ z ∈ closure D, ρ_t x₀ + ⟪g_a, z - x₀⟫_ℝ ≤ ρ_t z) →
        ContDiffOn ℝ ∞ u U →
        (∀ x ∈ U, (mongeAmpereHessian u x).PosDef) →
        (∀ x ∈ D, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        (∀ x₀ ∈ D,
          let ut : EuclideanSpace ℝ (Fin n) → ℝ :=
            fun x ↦ u x - (u x₀ + ⟪∇ u x₀, x - x₀⟫_ℝ)
          let h₀ : ℝ := sInf (ut '' frontier D)
          let S₀ := TauCeti.convexSection D u x₀
            (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)) h₀
          0 < h₀ ∧ h₀ ≤ C_h * (-ρ_t x₀) ∧
          ∃ p₀ ∈ frontier D, ut p₀ = h₀ ∧ (∀ z ∈ frontier D, h₀ ≤ ut z) ∧
            ∃ ν : EuclideanSpace ℝ (Fin n),
              let ℓ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ⟪ν, z - p₀⟫_ℝ
              (∀ z ∈ closure D, 0 ≤ -ρ_t z ∧ -ρ_t z ≤ g_max * ℓ z) ∧
              (∀ z ∈ closure S₀, ℓ z ≤ C₄ * C₆ * (-ρ_t x₀)) ∧
              ℓ x₀ ≤ C₆ * (-ρ_t x₀) ∧
              (∀ τ ∈ Ioo (0 : ℝ) 1,
                let Sτ := TauCeti.convexSection D u x₀
                  (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)) ((1 - τ) * h₀)
                closure Sτ ⊆ D ∧ ∃ qτ ∈ frontier Sτ, ℓ qτ ≤ τ * ℓ x₀)) →
        ContDiffOn ℝ ∞ F U →
        ContinuousOn g (closure D) → ContDiffOn ℝ 2 g D →
        (∀ z ∈ frontier D, g z = 0) →
        (∀ x ∈ D, linearizedMongeAmpereDriftOp u 0 g x = F x) →
        0 ≤ C_lin → (∀ x ∈ D, |g x| ≤ C_lin * (-ρ_t x)) →
        ∀ x ∈ D, g x ≤ C_dec * (-ρ_t x) ^ γ * (eLpNorm F q (volume.restrict D)).toReal := by
  have hn_pos : 0 < n := by omega
  have hn1 : 1 ≤ n := by omega
  have hLam : 0 < Lam := hlam.trans_le hlamLam
  have hq_real_gt : (n : ℝ) / 2 < q.toReal := by
    have hnn : 0 ≤ (n : ℝ) / 2 := by positivity
    rw [← ENNReal.toReal_ofReal hnn]
    exact (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hq_top).mpr hq
  have hq_real_pos : 0 < q.toReal := by
    have : (0 : ℝ) < (n : ℝ) / 2 := by positivity
    linarith only [this, hq_real_gt]
  have hq1 : 1 ≤ q := by
    have h2 : (1 : ℝ) ≤ (n : ℝ) / 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [this]
    exact (by simpa using ENNReal.ofReal_le_ofReal h2 : (1 : ℝ≥0∞) ≤ _).trans hq.le
  intro σ γ
  have hσ_pos : 0 < σ := by
    have hfrac : (n : ℝ) / (2 * q.toReal) < 1 := by
      rw [div_lt_one (by positivity)]; linarith only [hq_real_gt]
    simp only [σ]; linarith only [hfrac]
  have hγ_pos : 0 < γ := lt_min (by norm_num) hσ_pos
  have hγ_half : γ ≤ 1 / 2 := min_le_left _ _
  have hγ_le_σ : γ ≤ σ := min_le_right _ _
  have hγ_lt1 : γ < 1 := by linarith only [hγ_half]
  refine ⟨hσ_pos, hγ_pos, hγ_half, hγ_le_σ, ?_⟩
  -- Universal normalization radii `0 < r₁ ≤ r₂`.
  obtain ⟨r₁, r₂, hr₁_pos, hr₁r₂, hnorm⟩ :=
    mongeAmpere_interior_section_normalize hn_pos hlam hlamLam
  -- Universal step parameters `α₀`, `τ`, `s₀`, `s_D`.
  set α₀ : ℝ := min (1 / 4) (1 / (32 * g_max * C₄ * C₆))
  have hα₀_pos : 0 < α₀ := lt_min (by norm_num) (by positivity)
  have hα₀_le_qtr : α₀ ≤ 1 / 4 := min_le_left _ _
  have hα₀_le_bd : α₀ ≤ 1 / (32 * g_max * C₄ * C₆) := min_le_right _ _
  set τ : ℝ := min (1 / 2) (1 / (32 * g_max * C₆))
  have hτ_pos : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ_le_half : τ ≤ 1 / 2 := min_le_left _ _
  have hτ_le_bd : τ ≤ 1 / (32 * g_max * C₆) := min_le_right _ _
  have h1mτ_pos : 0 < 1 - τ := by linarith only [hτ_le_half]
  set s₀ : ℝ := 1 - α₀ / 4
  set s_D : ℝ := 1 - α₀ / 8
  have hs₀_pos : 0 < s₀ := by simp only [s₀]; linarith only [hα₀_le_qtr]
  have hs_D_gt_half : 1 / 2 < s_D := by simp only [s_D]; linarith only [hα₀_le_qtr]
  have hs₀_lt_sD : s₀ < s_D := by simp only [s₀, s_D]; linarith only [hα₀_pos]
  have hsD_lt1 : s_D < 1 := by simp only [s_D]; linarith only [hα₀_pos]
  have hsD_pos : 0 < s_D := by linarith only [hs_D_gt_half]
  -- Interior `L^q` maximum principle constant `C_q` at level `s_D`.
  obtain ⟨C_q, hCq_pos, hmax_lq⟩ :=
    linearizedMongeAmpere_interior_lq_max_principle hn hr₁_pos hr₁r₂ hlam hlamLam hsD_lt1 hq hq_top
  -- Measure Harnack constant `c_H` on rescaled `û = s_D⁻¹ • ũ` on `D_sub`.
  set lam_hat : ℝ := (s_D⁻¹) ^ n * lam
  set Lam_hat : ℝ := (s_D⁻¹) ^ n * Lam
  have hlam_hat : 0 < lam_hat := by positivity
  have hlamLam_hat : lam_hat ≤ Lam_hat :=
    mul_le_mul_of_nonneg_left hlamLam (by positivity)
  set s₀_hat : ℝ := s₀ / s_D
  have hs₀_hat_pos : 0 < s₀_hat := div_pos hs₀_pos hsD_pos
  have hs₀_hat_lt1 : s₀_hat < 1 := (div_lt_one hsD_pos).mpr hs₀_lt_sD
  set c_vol : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (α₀ * r₁ / 2))
  have hcvol_pos : 0 < c_vol :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 (by positivity)).ne' measure_ball_lt_top.ne
  obtain ⟨c_H, hcH_pos, hcH_lt1, hharnack⟩ :=
    linearizedMongeAmpere_measure_harnack hn1 (r₁ := r₁ / 2) (r₂ := r₂) (half_pos hr₁_pos)
      hlam_hat hlamLam_hat hs₀_hat_pos hs₀_hat_lt1 hs₀_hat_pos hcvol_pos
  set C_dec : ℝ := (4 / (c_H * γ)) * C_q * C_h ^ σ * R_ρ ^ (σ - γ)
  have hCdec_pos : 0 < C_dec := by
    have hR_pos : 0 < R_ρ := by linarith only [hR_ρ]
    positivity
  refine ⟨C_dec, hCdec_pos, ?_⟩
  intro D U ρ_t u F g C_lin hDo hDb hDc hDne hUo hDU hρ_cont hρ_bd hρ_neg hρ_fr hρ_sup
    hu_cd hu_pd hdet hgeom hF_cd hg_cont hg_cd hg_fr hg_pde hClin_nn hg_lin
  classical
  -- Continuous quotient `Q x = g x / (-ρ_t x)^γ` on compact `closure D`.
  set Q : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ if x ∈ D then g x / (-ρ_t x) ^ γ else 0
  have hQ_cont : ContinuousOn Q (closure D) :=
    continuousOn_ratio_pow_dec hDo hγ_pos hγ_lt1 hClin_nn hρ_cont hρ_neg hρ_fr hg_cont hg_lin
  obtain ⟨x₀, hx₀_cl, hx₀_max⟩ :=
    hDb.isCompact_closure.exists_isMaxOn (hDne.mono subset_closure) hQ_cont
  set M_star : ℝ := Q x₀
  set F_norm : ℝ := (eLpNorm F q (volume.restrict D)).toReal
  have hF_nn : 0 ≤ F_norm := ENNReal.toReal_nonneg
  suffices hM_le : M_star ≤ C_dec * F_norm by
    intro x hx
    have hdx_pos : 0 < -ρ_t x := neg_pos.mpr (hρ_neg x hx)
    have hpow_pos : 0 < (-ρ_t x) ^ γ := Real.rpow_pos_of_pos hdx_pos γ
    have hQx : Q x = g x / (-ρ_t x) ^ γ := by simp [Q, hx]
    have hle : g x / (-ρ_t x) ^ γ ≤ M_star := hQx ▸ hx₀_max (subset_closure hx)
    have hmul := (div_le_iff₀ hpow_pos).mp (hle.trans hM_le)
    linarith only [hmul, (show C_dec * F_norm * (-ρ_t x) ^ γ =
      C_dec * (-ρ_t x) ^ γ * F_norm by ring)]
  by_cases hM_pos : M_star ≤ 0
  · exact hM_pos.trans (mul_nonneg hCdec_pos.le hF_nn)
  push Not at hM_pos
  have hx₀_D : x₀ ∈ D := by
    by_contra hnot
    have : M_star = 0 := by simp [M_star, Q, hnot]
    linarith only [this, hM_pos]
  set d₀ : ℝ := -ρ_t x₀
  have hd₀_pos : 0 < d₀ := neg_pos.mpr (hρ_neg x₀ hx₀_D)
  have hd₀_le_R : d₀ ≤ R_ρ := (hρ_bd x₀ (subset_closure hx₀_D)).2
  have hg_x₀ : g x₀ = M_star * d₀ ^ γ := by
    have : M_star = g x₀ / d₀ ^ γ := by simp [M_star, Q, hx₀_D, d₀]
    rw [this, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hd₀_pos γ).ne']
  have hg_le_M : ∀ z ∈ closure D, g z ≤ M_star * (-ρ_t z) ^ γ := fun z hz ↦ by
    by_cases hzD : z ∈ D
    · have hdz_pos : 0 < -ρ_t z := neg_pos.mpr (hρ_neg z hzD)
      have hpow_pos : 0 < (-ρ_t z) ^ γ := Real.rpow_pos_of_pos hdz_pos γ
      have hle : g z / (-ρ_t z) ^ γ ≤ M_star := by
        simpa [Q, hzD] using hx₀_max hz
      exact (div_le_iff₀ hpow_pos).mp hle
    · have hfr : z ∈ frontier D := hDo.frontier_eq.symm ▸ ⟨hz, hzD⟩
      rw [hg_fr z hfr, hρ_fr z hfr, neg_zero, Real.zero_rpow hγ_pos.ne', mul_zero]
  -- Exact affine tangent hyperplane `L` at `x₀`.
  obtain ⟨g_a, hg_a⟩ := hρ_sup x₀ hx₀_D
  let L : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z ↦ d₀ ^ γ + γ * d₀ ^ (γ - 1) * ⟪-g_a, z - x₀⟫_ℝ
  have hL_x₀ : L x₀ = d₀ ^ γ := by simp [L]
  have ha_ge : ∀ z ∈ closure D, -ρ_t z ≤ d₀ + ⟪-g_a, z - x₀⟫_ℝ := fun z hz ↦ by
    have hsup := hg_a z hz
    rw [inner_neg_left]
    simp only [d₀]
    linarith only [hsup]
  have hL_ge_pow : ∀ z ∈ closure D, (-ρ_t z) ^ γ ≤ L z := fun z hz ↦ by
    have hdz_nn : 0 ≤ -ρ_t z := neg_nonneg.mpr (hρ_bd z hz).1
    have hgm := Real.geom_mean_le_arith_mean2_weighted hγ_pos.le
      (show (0 : ℝ) ≤ 1 - γ by linarith only [hγ_lt1])
      (div_nonneg hdz_nn hd₀_pos.le) zero_le_one (by ring)
    rw [Real.one_rpow, mul_one, mul_one] at hgm
    have hmul := mul_le_mul_of_nonneg_left hgm (Real.rpow_pos_of_pos hd₀_pos γ).le
    have hlhs : d₀ ^ γ * ((-ρ_t z) / d₀) ^ γ = (-ρ_t z) ^ γ := by
      rw [Real.div_rpow hdz_nn hd₀_pos.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hd₀_pos γ).ne']
    have hrhs_term : d₀ ^ γ * (γ * (-ρ_t z / d₀)) = γ * d₀ ^ (γ - 1) * (-ρ_t z) := by
      have hsub : d₀ ^ (γ - 1) = d₀ ^ γ / d₀ := by rw [Real.rpow_sub hd₀_pos, Real.rpow_one]
      rw [hsub]; field_simp [hd₀_pos.ne']
    have hrhs_le : (1 - γ) * d₀ ^ γ + γ * d₀ ^ (γ - 1) * (-ρ_t z) ≤ L z := by
      have hcoef_nn : 0 ≤ γ * d₀ ^ (γ - 1) :=
        mul_nonneg hγ_pos.le (Real.rpow_pos_of_pos hd₀_pos _).le
      have hstep := mul_le_mul_of_nonneg_left (ha_ge z hz) hcoef_nn
      have hcomb : (1 - γ) * d₀ ^ γ + γ * d₀ ^ (γ - 1) * d₀ = d₀ ^ γ := by
        have h1 : d₀ ^ (γ - 1) * d₀ = d₀ ^ γ := by
          rw [Real.rpow_sub hd₀_pos, Real.rpow_one, div_mul_cancel₀ _ hd₀_pos.ne']
        linear_combination γ * h1
      simp only [L]
      linarith only [hstep, hcomb, (show γ * d₀ ^ (γ - 1) * (d₀ + ⟪-g_a, z - x₀⟫_ℝ) =
        γ * d₀ ^ (γ - 1) * d₀ + γ * d₀ ^ (γ - 1) * ⟪-g_a, z - x₀⟫_ℝ by ring)]
    have hexp : d₀ ^ γ * (γ * (-ρ_t z / d₀) + (1 - γ)) =
        (1 - γ) * d₀ ^ γ + d₀ ^ γ * (γ * (-ρ_t z / d₀)) := by ring
    rw [hlhs, hexp, hrhs_term] at hmul
    exact hmul.trans hrhs_le
  have hL_ge_const : ∀ z ∈ closure D, (1 - γ) * d₀ ^ γ ≤ L z := fun z hz ↦ by
    have hdz_nn : 0 ≤ -ρ_t z := neg_nonneg.mpr (hρ_bd z hz).1
    have ha_nn : 0 ≤ d₀ + ⟪-g_a, z - x₀⟫_ℝ := hdz_nn.trans (ha_ge z hz)
    have h1 : d₀ ^ (γ - 1) * d₀ = d₀ ^ γ := by
      rw [Real.rpow_sub hd₀_pos, Real.rpow_one, div_mul_cancel₀ _ hd₀_pos.ne']
    have hLeq : L z = (1 - γ) * d₀ ^ γ + γ * d₀ ^ (γ - 1) * (d₀ + ⟪-g_a, z - x₀⟫_ℝ) := by
      simp only [L]; linear_combination -γ * h1
    rw [hLeq]
    have hnn : 0 ≤ γ * d₀ ^ (γ - 1) * (d₀ + ⟪-g_a, z - x₀⟫_ℝ) :=
      mul_nonneg (mul_nonneg hγ_pos.le (Real.rpow_pos_of_pos hd₀_pos _).le) ha_nn
    linarith only [hnn]
  have hgap_near : ∀ z ∈ closure D, -ρ_t z ≤ (1 / 16) * d₀ →
      M_star * d₀ ^ γ * (γ / 2) ≤ M_star * L z - g z := fun z hz hsmall ↦ by
    have hdz_nn : 0 ≤ -ρ_t z := neg_nonneg.mpr (hρ_bd z hz).1
    have hpow_le : (-ρ_t z) ^ γ ≤ (1 / 16 : ℝ) ^ γ * d₀ ^ γ := by
      calc (-ρ_t z) ^ γ ≤ ((1 / 16) * d₀) ^ γ := Real.rpow_le_rpow hdz_nn hsmall hγ_pos.le
        _ = (1 / 16 : ℝ) ^ γ * d₀ ^ γ := Real.mul_rpow (by norm_num) hd₀_pos.le
    have hgz := hg_le_M z hz
    have hLz := hL_ge_const z hz
    have h16 := amgm_sixteenth_bound hγ_pos hγ_half
    have hdiff : d₀ ^ γ * (γ / 2) ≤ L z - (-ρ_t z) ^ γ := by
      have hmul := mul_le_mul_of_nonneg_left h16 (Real.rpow_pos_of_pos hd₀_pos γ).le
      linarith only [hmul, hLz, hpow_le]
    have hM_mul := mul_le_mul_of_nonneg_left hdiff hM_pos.le
    linarith only [hM_mul, hgz, (show M_star * (d₀ ^ γ * (γ / 2)) =
      M_star * d₀ ^ γ * (γ / 2) by ring)]
  -- Extract section geometry at `x₀ ∈ D`.
  set ut : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - (u x₀ + ⟪∇ u x₀, x - x₀⟫_ℝ)
  set h₀ : ℝ := sInf (ut '' frontier D)
  set S₀ := TauCeti.convexSection D u x₀ (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)) h₀
  obtain ⟨hh₀_pos, hh₀_le_Ch, p₀, hp₀_fr, -, -, ν, hρt_le_gℓ, hℓ_S₀_le, hℓx₀_le, hSτ_props⟩ :=
    hgeom x₀ hx₀_D
  set ℓ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ⟪ν, z - p₀⟫_ℝ
  set hτ : ℝ := (1 - τ) * h₀
  have hhτ_pos : 0 < hτ := mul_pos h1mτ_pos hh₀_pos
  have hhτ_le_h₀ : hτ ≤ h₀ := by
    have : 1 - τ ≤ 1 := by linarith only [hτ_pos]
    nlinarith only [this, hh₀_pos]
  set Sτ := TauCeti.convexSection D u x₀ (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)) hτ
  obtain ⟨hSτ_cl, qτ, hqτ_fr, hℓ_qτ⟩ := hSτ_props τ ⟨hτ_pos, by linarith only [hτ_le_half]⟩
  have hu_cd2_D : ContDiffOn ℝ 2 u D := (hu_cd.mono (subset_closure.trans hDU)).of_le (by simp)
  have hu_conv_D : ConvexOn ℝ D u :=
    convexOn_of_mongeAmpereHessian_posDef hDo hDc hu_cd2_D
      fun z hz ↦ hu_pd z (hDU (subset_closure hz))
  have hSτ_open : IsOpen Sτ :=
    TauCeti.isOpen_convexSection hDo hu_cd2_D.continuousOn
      (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)).continuous_of_finiteDimensional
  -- Normalize `Sτ` via `mongeAmpere_interior_section_normalize`.
  obtain ⟨A, hdetA, hball₁, hball₂⟩ :=
    hnorm hDo hDb hDc hu_cd2_D hu_conv_D hdet hx₀_D hhτ_pos hSτ_cl
  set T := mongeAmpereSectionMap x₀ hτ A
  set S' := T ⁻¹' Sτ
  obtain ⟨eT, heT⟩ := sectionMap_homeomorph_dec x₀ hhτ_pos A
  have heT' : ⇑eT = T := heT
  have hT_cont : Continuous T := heT' ▸ eT.continuous
  have hT_cd : ContDiff ℝ ∞ T := by
    have : T = fun z ↦ x₀ + Real.sqrt hτ • A.symm z :=
      funext fun z ↦ mongeAmpereSectionMap_apply x₀ hτ A z
    rw [this]; exact contDiff_const.add ((A.symm.contDiff.of_le le_top).const_smul _)
  have hS'_open : IsOpen S' := hSτ_open.preimage hT_cont
  have hS'_sub_pre : S' ⊆ T ⁻¹' D := preimage_mono TauCeti.convexSection_subset
  have hS'_cl_eq : closure S' = T ⁻¹' closure Sτ := by
    change closure (T ⁻¹' Sτ) = T ⁻¹' closure Sτ
    rw [← heT']; exact (eT.preimage_closure Sτ).symm
  have hS'_fr_eq : frontier S' = T ⁻¹' frontier Sτ := by
    change frontier (T ⁻¹' Sτ) = T ⁻¹' frontier Sτ
    rw [← heT']; exact (eT.preimage_frontier Sτ).symm
  have hS'_conv : Convex ℝ S' := by
    have heq := mongeAmpereSection_convexSection D u x₀ hhτ_pos A 1
    rw [one_mul] at heq
    rw [show S' = T ⁻¹' Sτ from rfl, ← heq]
    exact TauCeti.convex_convexSection
      (mongeAmpereSectionPotential_props hDo hx₀_D hhτ_pos A hu_cd2_D hu_conv_D).2.2.2
  have hS'_cl_preU : closure S' ⊆ T ⁻¹' U := by
    rw [hS'_cl_eq]; exact preimage_mono (hSτ_cl.trans (subset_closure.trans hDU))
  have hS'_cl_preD : closure S' ⊆ T ⁻¹' D := by
    rw [hS'_cl_eq]; exact preimage_mono hSτ_cl
  let u' := mongeAmpereSectionPotential u x₀ hτ A
  let f' := mongeAmpereSectionRHS F x₀ hτ A
  obtain ⟨hu'0, -, -, hu'_conv_pre⟩ :=
    mongeAmpereSectionPotential_props hDo hx₀_D hhτ_pos A hu_cd2_D hu_conv_D
  have hu'_cd_preU : ContDiffOn ℝ ∞ u' (T ⁻¹' U) := by
    have hlin : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) ↦
        Real.sqrt hτ * ⟪∇ u x₀, A.symm z⟫_ℝ) :=
      contDiff_const.mul
        (((innerSL ℝ (∇ u x₀)).comp A.symm.toContinuousLinearMap).contDiff.of_le le_top)
    have heq : u' = fun z ↦ hτ⁻¹ * (u (T z) - u x₀ - Real.sqrt hτ * ⟪∇ u x₀, A.symm z⟫_ℝ) := by
      ext z; simp only [u', T, mongeAmpereSectionPotential_apply, real_inner_smul_right]
    rw [heq]
    exact contDiffOn_const.mul
      (((hu_cd.comp hT_cd.contDiffOn (mapsTo_preimage _ _)).sub contDiffOn_const).sub
        hlin.contDiffOn)
  have hu'_cont : ContinuousOn u' (closure S') := hu'_cd_preU.continuousOn.mono hS'_cl_preU
  have hu'_cd_S' : ContDiffOn ℝ ∞ u' S' :=
    hu'_cd_preU.mono (subset_closure.trans hS'_cl_preU)
  have hu'_conv : ConvexOn ℝ S' u' := hu'_conv_pre.subset hS'_sub_pre hS'_conv
  have hu'_nn : ∀ z ∈ S', 0 ≤ u' z := fun z hz ↦ by
    simp only [u', mongeAmpereSectionPotential_apply, real_inner_smul_right]
    have hsup := supporting_gradient_le hDo hu_cd2_D hu_conv_D hx₀_D (T z)
      (TauCeti.convexSection_subset hz)
    have hsub : T z - x₀ = Real.sqrt hτ • A.symm z := by
      simp only [T, mongeAmpereSectionMap_apply]; abel
    rw [hsub, real_inner_smul_right] at hsup
    exact mul_nonneg (inv_nonneg.mpr hhτ_pos.le) (by linarith only [hsup])
  have hu'_le1 : ∀ z ∈ S', u' z ≤ 1 := fun z hz ↦ by
    simp only [u', mongeAmpereSectionPotential_apply, real_inner_smul_right]
    have hmem := (TauCeti.mem_convexSection_iff.mp hz).2
    have hsub : T z - x₀ = Real.sqrt hτ • A.symm z := by
      simp only [T, mongeAmpereSectionMap_apply]; abel
    simp only [innerₗ_apply_apply, hsub, real_inner_smul_right] at hmem
    have hmul := mul_le_mul_of_nonneg_left (by linarith only [hmem] :
        u (T z) - u x₀ - Real.sqrt hτ * ⟪∇ u x₀, A.symm z⟫_ℝ ≤ hτ) (inv_nonneg.mpr hhτ_pos.le)
    rwa [inv_mul_cancel₀ hhτ_pos.ne'] at hmul
  have hu'_fr : ∀ z ∈ frontier S', u' z = 1 := fun z hz ↦ by
    rw [hS'_fr_eq] at hz
    have hfr_eq := ((closure_and_frontier_convexSection hDo hDc hu_cd2_D hu_conv_D hx₀_D
      hhτ_pos hSτ_cl).2 (T z)).mp hz
    simp only [u', mongeAmpereSectionPotential_apply, real_inner_smul_right]
    have hsub : T z - x₀ = Real.sqrt hτ • A.symm z := by
      simp only [T, mongeAmpereSectionMap_apply]; abel
    rw [hsub, real_inner_smul_right] at hfr_eq
    rw [show u (T z) - u x₀ - Real.sqrt hτ * ⟪∇ u x₀, A.symm z⟫_ℝ = hτ by
      linarith only [hfr_eq.2], inv_mul_cancel₀ hhτ_pos.ne']
  have hu'_det : ∀ z ∈ S', lam ≤ mongeAmpereDet u' z ∧ mongeAmpereDet u' z ≤ Lam := fun z hz ↦ by
    have hzD : T z ∈ D := TauCeti.convexSection_subset hz
    have hid := (mongeAmpere_sectionPotential_identities (u := u) hhτ_pos hdetA
      (hu_cd2_D.contDiffAt (hDo.mem_nhds hzD))).2.1
    rw [hid]; exact hdet (T z) hzD
  have hu'_psd : ∀ z ∈ S', (mongeAmpereHessian u' z).PosSemidef := fun z hz ↦
    mongeAmpereHessian_posSemidef_of_convexOn hS'_open hu'_conv (hu'_cd_S'.of_le (by simp)) hz
  have hu'_pd : ∀ z ∈ S', (mongeAmpereHessian u' z).PosDef := fun z hz ↦ by
    have hpsd := hu'_psd z hz
    have hdet_pos : 0 < (mongeAmpereHessian u' z).det := by
      rw [det_mongeAmpereHessian]; exact hlam.trans_le (hu'_det z hz).1
    exact hpsd.posDef_iff_det_ne_zero.mpr hdet_pos.ne'
  -- Sublevel `D_sub = {y ∈ S' | u' y < s_D}` strictly inside `S'`.
  set D_sub : Set (EuclideanSpace ℝ (Fin n)) := {y ∈ S' | u' y < s_D}
  obtain ⟨hDsub_open, hDsub_conv, hDsub_cl_sub, hDsub_cl_le, hDsub_fr⟩ :=
    sublevel_props_dec hS'_open hS'_conv hu'_cont hu'_conv hu'_fr hsD_lt1
  have hDsub_sub : D_sub ⊆ S' := fun _ h ↦ h.1
  have hDsub_bdd : Bornology.IsBounded D_sub := isBounded_ball.subset (hDsub_sub.trans hball₂)
  have hDsub_ball₁ : ball (0 : EuclideanSpace ℝ (Fin n)) (r₁ / 2) ⊆ D_sub := fun y hy ↦ by
    obtain ⟨hyS, huy⟩ := half_ball_le_half_dec hr₁_pos hball₁ hu'_conv hu'0 hu'_le1 hy
    exact ⟨hyS, huy.trans_lt hs_D_gt_half⟩
  have hDsub_ball₂ : D_sub ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂ := hDsub_sub.trans hball₂
  have h0_Dsub : (0 : EuclideanSpace ℝ (Fin n)) ∈ D_sub :=
    hDsub_ball₁ (mem_ball_self (half_pos hr₁_pos))
  -- Solve `L_{u', 0} v_in = f'` on `D_sub` with `v_in = 0` on `frontier D_sub`.
  have hf'_cd : ContDiffOn ℝ ∞ f' S' := by
    have heq : f' = fun z ↦ hτ * F (T z) := funext fun z ↦ mongeAmpereSectionRHS_apply F x₀ hτ A z
    rw [heq]
    exact contDiffOn_const.mul (hF_cd.comp hT_cd.contDiffOn
      ((mapsTo_preimage T U).mono_left (subset_closure.trans hS'_cl_preU)))
  obtain ⟨M_F₀, hMF₀⟩ := hDsub_bdd.isCompact_closure.exists_bound_of_continuousOn
    (hf'_cd.continuousOn.mono hDsub_cl_sub)
  set M_F : ℝ := max 0 M_F₀
  have hMF_bd : ∀ y ∈ D_sub, |f' y| ≤ M_F := fun y hy ↦ by
    have h1 := hMF₀ y (subset_closure hy)
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_right _ _)
  let ρ_D : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ u' y - s_D
  have hρD_cd : ContDiffOn ℝ 2 ρ_D S' := (hu'_cd_S'.of_le (by simp)).sub contDiffOn_const
  have hρD_op : ∀ y ∈ D_sub,
      (n : ℝ) * lam ≤ linearizedMongeAmpereDriftOp u' 0 ρ_D y := fun y hy ↦ by
    have hself := linearizedMongeAmpereDriftOp_self (u := u')
      ((hu'_cd_S'.of_le (by simp)).contDiffAt (hS'_open.mem_nhds hy.1))
    have hsub_c : linearizedMongeAmpereDriftOp u' 0 ρ_D y =
        linearizedMongeAmpereDriftOp u' 0 u' y := by
      have heq : ρ_D = u' - fun _ ↦ s_D := rfl
      rw [heq, linearizedMongeAmpereDriftOp_sub u' 0
        ((hu'_cd_S'.of_le (by simp)).contDiffAt (hS'_open.mem_nhds hy.1)) contDiffAt_const,
        (linearizedMongeAmpereDriftOp_const u' 0 s_D univ 1).1 y, sub_zero]
    rw [hsub_c, hself]
    exact mul_le_mul_of_nonneg_left (hu'_det y hy.1).1 (by positivity)
  obtain ⟨v_in, hv_in_cd, hv_in_cont, hv_in_fr, hv_in_pde, -⟩ :=
    exists_classical_dirichlet_zero_of_smooth hn1 hDsub_open hDsub_bdd hS'_open hDsub_cl_sub
      hlam (le_max_left _ _) (by positivity : 0 < (n : ℝ) * lam) hu'_cd_S' hu'_psd
      (fun z hz ↦ (hu'_det z hz).1) hf'_cd hMF_bd hρD_cd (fun y hy ↦ sub_neg.mpr hy.2)
      (fun y hy ↦ sub_eq_zero.mpr (hDsub_fr y hy)) hρD_op
  -- Bound `|v_in|` on `closure D_sub` by `E := C_q * hτ ^ σ * F_norm`.
  have hF_ne_D : eLpNorm F q (volume.restrict D) ≠ ⊤ := by
    obtain ⟨M_FD, hM_FD⟩ := hDb.isCompact_closure.exists_bound_of_continuousOn
      (hF_cd.continuousOn.mono hDU)
    have hF_aem : AEStronglyMeasurable F (volume.restrict D) :=
      (hF_cd.continuousOn.mono (subset_closure.trans hDU)).aestronglyMeasurable hDo.measurableSet
    have hae : ∀ᵐ z ∂volume.restrict D, ‖F z‖ ≤ M_FD := by
      filter_upwards [ae_restrict_mem hDo.measurableSet] with z hz
      exact hM_FD z (subset_closure hz)
    have hle := eLpNorm_le_of_ae_bound (p := q) hF_aem hae
    rw [Measure.restrict_apply_univ] at hle
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
        hDb.measure_lt_top.ne).ne ENNReal.ofReal_ne_top) hle
  have hf'_scale := (mongeAmpereSectionRHS_memLp_and_eLpNorm_lq x₀ hhτ_pos hdetA
    hSτ_open.measurableSet hq1 hq_top (f := F)).2
  have hf'_ne_S' : eLpNorm f' q (volume.restrict S') ≠ ⊤ := by
    change eLpNorm (mongeAmpereSectionRHS F x₀ hτ A) q (volume.restrict (T ⁻¹' Sτ)) ≠ ⊤
    rw [hf'_scale]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top hF_ne_D
        (eLpNorm_mono_measure F (Measure.restrict_mono TauCeti.convexSection_subset le_rfl)))
  have hf'_ne_Dsub : eLpNorm f' q (volume.restrict D_sub) ≠ ⊤ :=
    ne_top_of_le_ne_top hf'_ne_S'
      (eLpNorm_mono_measure f' (Measure.restrict_mono hDsub_sub le_rfl))
  have hf'_toReal : (eLpNorm f' q (volume.restrict D_sub)).toReal ≤ hτ ^ σ * F_norm := by
    have h1 : (eLpNorm f' q (volume.restrict D_sub)).toReal ≤
        (eLpNorm f' q (volume.restrict S')).toReal :=
      ENNReal.toReal_mono hf'_ne_S'
        (eLpNorm_mono_measure f' (Measure.restrict_mono hDsub_sub le_rfl))
    have h2 : (eLpNorm f' q (volume.restrict S')).toReal ≤ hτ ^ σ * F_norm := by
      change (eLpNorm (mongeAmpereSectionRHS F x₀ hτ A) q
        (volume.restrict (T ⁻¹' Sτ))).toReal ≤ _
      rw [hf'_scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono hF_ne_D
          (eLpNorm_mono_measure F (Measure.restrict_mono TauCeti.convexSection_subset le_rfl)))
        (by positivity)
    exact h1.trans h2
  set E : ℝ := C_q * (hτ ^ σ * F_norm)
  have hE_nn : 0 ≤ E := by positivity
  have hv_in_bd : ∀ y ∈ closure D_sub, |v_in y| ≤ E := fun y hy ↦ by
    have hmp := hmax_lq hS'_open hS'_conv hball₁ hball₂ hu'_cont hu'_cd_S' hu'_conv hu'_nn hu'_fr
      hu'_det (M_bdry := 0) hv_in_cont (hv_in_cd.of_le (by simp))
      (fun z hz ↦ by simp [hv_in_fr z hz]) hv_in_pde hf'_ne_Dsub y hy
    rw [zero_add] at hmp
    exact hmp.trans (mul_le_mul_of_nonneg_left hf'_toReal hCq_pos.le)
  -- Construct harmonic supersolution `w₀ y = M_star * L (T y) - g (T y) + v_in y` on `D_sub`.
  let w₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ M_star * L (T y) - g (T y) + v_in y
  have hLT_affine : ∃ (ℓ_L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (c_L : ℝ),
      (fun y ↦ M_star * L (T y)) = fun y ↦ ℓ_L y + c_L := by
    let ℓ_L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      (M_star * (γ * d₀ ^ (γ - 1)) * Real.sqrt hτ) •
        ((innerSL ℝ (-g_a)).comp A.symm.toContinuousLinearMap)
    refine ⟨ℓ_L, M_star * d₀ ^ γ, funext fun y ↦ ?_⟩
    have hsub : T y - x₀ = Real.sqrt hτ • A.symm y := by
      simp only [T, mongeAmpereSectionMap_apply]; abel
    simp only [L, ℓ_L, hsub, real_inner_smul_right, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, innerSL_apply_apply,
      smul_eq_mul]
    ring
  obtain ⟨ℓ_L, c_L, hLT_eq⟩ := hLT_affine
  have hLT_cd : ContDiff ℝ ∞ (fun y ↦ M_star * L (T y)) := by
    rw [hLT_eq]; exact (ℓ_L.contDiff.of_le le_top).add contDiff_const
  have hgT_cd : ContDiffOn ℝ 2 (fun y ↦ g (T y)) S' :=
    hg_cd.comp (hT_cd.contDiffOn.of_le (by simp)) ((mapsTo_preimage T D).mono_left hS'_sub_pre)
  have hgT_cont : ContinuousOn (fun y ↦ g (T y)) (closure D_sub) :=
    hg_cont.comp hT_cont.continuousOn
      ((mapsTo_preimage T (closure D)).mono_left
        (hDsub_cl_sub.trans (subset_closure.trans
          (hS'_cl_preD.trans (preimage_mono subset_closure)))))
  have hw₀_cont : ContinuousOn w₀ (closure D_sub) :=
    ((hLT_cd.continuous.continuousOn).sub hgT_cont).add hv_in_cont
  have hw₀_cd : ContDiffOn ℝ 2 w₀ D_sub :=
    ((hLT_cd.contDiffOn.of_le (by simp)).sub (hgT_cd.mono hDsub_sub)).add
      (hv_in_cd.of_le (by simp))
  have hw₀_pde : ∀ y ∈ D_sub, linearizedMongeAmpereDriftOp u' 0 w₀ y = 0 := fun y hy ↦ by
    have hyD : T y ∈ D := TauCeti.convexSection_subset hy.1
    have hdrift0 : mongeAmpereSectionDrift (0 : EuclideanSpace ℝ (Fin n) → _) x₀ hτ A = 0 := by
      ext z; simp [mongeAmpereSectionDrift_apply]
    have hgT_op : linearizedMongeAmpereDriftOp u' 0 (fun z ↦ g (T z)) y = f' y := by
      have hres := linearizedMongeAmpereDriftOp_sectionRescale (u := u) (v := g) 0 x₀ hhτ_pos
        hdetA 0 (hu_cd2_D.contDiffAt (hDo.mem_nhds hyD)) (hg_cd.contDiffAt (hDo.mem_nhds hyD))
      rw [hdrift0, hg_pde (T y) hyD] at hres
      have heq_sol : mongeAmpereSectionSol g x₀ hτ A 0 = fun z ↦ g (T z) := by
        ext z; simp [mongeAmpereSectionSol_apply, T]
      simpa only [u', f', heq_sol, mongeAmpereSectionRHS_apply] using hres
    have hLT_op : linearizedMongeAmpereDriftOp u' 0 (fun z ↦ M_star * L (T z)) y = 0 := by
      rw [hLT_eq]; exact linearizedMongeAmpereDriftOp_clm_add_const_zero u' ℓ_L c_L y
    have h1_cd : ContDiffAt ℝ 2 (fun z ↦ M_star * L (T z)) y :=
      (hLT_cd.of_le (by simp)).contDiffAt
    have h2_cd : ContDiffAt ℝ 2 (fun z ↦ g (T z)) y :=
      hgT_cd.contDiffAt (hS'_open.mem_nhds hy.1)
    have h3_cd : ContDiffAt ℝ 2 v_in y :=
      (hv_in_cd.of_le (by simp)).contDiffAt (hDsub_open.mem_nhds hy)
    have h12_eq : (fun z ↦ M_star * L (T z) - g (T z)) =
        (fun z ↦ M_star * L (T z)) - (fun z ↦ g (T z)) := rfl
    have hw_eq : w₀ = (fun z ↦ M_star * L (T z) - g (T z)) + v_in := rfl
    rw [hw_eq, linearizedMongeAmpereDriftOp_add u' 0 (h1_cd.sub h2_cd) h3_cd,
      h12_eq, linearizedMongeAmpereDriftOp_sub u' 0 h1_cd h2_cd, hLT_op, hgT_op, hv_in_pde y hy]
    ring
  have hw₀_fr_nn : ∀ z ∈ frontier D_sub, 0 ≤ w₀ z := fun z hz ↦ by
    have hz_cl : T z ∈ closure D :=
      subset_closure (hS'_cl_preD (subset_closure (hDsub_cl_sub hz.1)))
    have hgz := hg_le_M (T z) hz_cl
    have hLz := hL_ge_pow (T z) hz_cl
    have hmul := mul_le_mul_of_nonneg_left hLz hM_pos.le
    simp only [w₀, hv_in_fr z hz, add_zero]
    linarith only [hgz, hmul]
  have hw₀_nn : ∀ y ∈ closure D_sub, 0 ≤ w₀ y :=
    nonneg_of_linearizedMongeAmpereDriftOp_nonpos hn1 hDsub_open hDsub_bdd
      (fun y hy ↦ hu'_pd y hy.1) hw₀_cont hw₀_cd hw₀_fr_nn (fun y hy ↦ (hw₀_pde y hy).le)
  have hT0 : T 0 = x₀ := by simp [T, mongeAmpereSectionMap_apply]
  have hw₀_0 : w₀ 0 ≤ E := by
    have h0_eq : w₀ 0 = v_in 0 := by
      simp only [w₀, hT0, hL_x₀, hg_x₀, sub_self, zero_add]
    rw [h0_eq]
    exact (le_abs_self _).trans (hv_in_bd 0 (subset_closure h0_Dsub))
  -- Build near-boundary ball `B_near ⊆ {y ∈ D_sub | u' y < s₀}` where `-ρ_t (T y) ≤ (1/16) * d₀`.
  obtain ⟨q', hq'_eq⟩ : ∃ q', T q' = qτ := ⟨eT.symm qτ, by rw [← heT', eT.apply_symm_apply]⟩
  have hq'_fr : q' ∈ frontier S' := by
    rw [hS'_fr_eq, mem_preimage, hq'_eq]
    exact hqτ_fr
  set B_near : Set (EuclideanSpace ℝ (Fin n)) :=
    ball ((1 - α₀) • q') (α₀ * r₁ / 2)
  have hB_props : ∀ y ∈ B_near, y ∈ D_sub ∧ u' y < s₀ ∧ -ρ_t (T y) ≤ (1 / 16) * d₀ := fun y hy ↦ by
    set b : EuclideanSpace ℝ (Fin n) := α₀⁻¹ • (y - (1 - α₀) • q')
    have hb_norm : ‖b‖ < r₁ / 2 := by
      rw [mem_ball, dist_eq_norm] at hy
      have h1 : ‖b‖ = α₀⁻¹ * ‖y - (1 - α₀) • q'‖ := by
        simp only [b, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα₀_pos.le)]
      rw [h1]
      calc α₀⁻¹ * ‖y - (1 - α₀) • q'‖ < α₀⁻¹ * (α₀ * r₁ / 2) :=
            mul_lt_mul_of_pos_left hy (inv_pos.mpr hα₀_pos)
        _ = r₁ / 2 := by field_simp [hα₀_pos.ne']
    have hy_combo : (1 - α₀) • q' + α₀ • b = y := by
      simp only [b, smul_smul, mul_inv_cancel₀ hα₀_pos.ne', one_smul, add_sub_cancel]
    -- Approximate `q' ∈ closure S'` by `q'' ∈ S'` so `y = (1 - α₀) • q'' + α₀ • b'` inside `S'`.
    set ε_b : ℝ := r₁ / 2 - ‖b‖
    have hεb_pos : 0 < ε_b := sub_pos.mpr hb_norm
    have h1mα_pos : 0 < 1 - α₀ := by linarith only [hα₀_le_qtr]
    obtain ⟨q'', hq''_S', hq''_dist⟩ :=
      Metric.mem_closure_iff.mp hq'_fr.1 ((α₀ / (1 - α₀)) * ε_b) (by positivity)
    set b' : EuclideanSpace ℝ (Fin n) := b - ((1 - α₀) / α₀) • (q'' - q')
    have hb'_norm : ‖b'‖ < r₁ / 2 := by
      have hqd : ‖q'' - q'‖ < (α₀ / (1 - α₀)) * ε_b := by
        simpa [dist_eq_norm, norm_sub_rev] using hq''_dist
      have htri : ‖b'‖ ≤ ‖b‖ + ((1 - α₀) / α₀) * ‖q'' - q'‖ := by
        calc ‖b'‖ ≤ ‖b‖ + ‖((1 - α₀) / α₀) • (q'' - q')‖ := norm_sub_le _ _
          _ = ‖b‖ + ((1 - α₀) / α₀) * ‖q'' - q'‖ := by
              congr 1
              rw [norm_smul, Real.norm_of_nonneg (show (0 : ℝ) ≤ (1 - α₀) / α₀ by positivity)]
      have hmul : ((1 - α₀) / α₀) * ‖q'' - q'‖ < ε_b := by
        calc ((1 - α₀) / α₀) * ‖q'' - q'‖
            < ((1 - α₀) / α₀) * ((α₀ / (1 - α₀)) * ε_b) :=
              mul_lt_mul_of_pos_left hqd (by positivity)
          _ = ε_b := by field_simp [hα₀_pos.ne', h1mα_pos.ne']
      simp only [ε_b] at hmul
      linarith only [htri, hmul]
    have hy_combo' : (1 - α₀) • q'' + α₀ • b' = y := by
      rw [← hy_combo]
      simp only [b', smul_sub, smul_smul]
      have hsc : α₀ * ((1 - α₀) / α₀) = 1 - α₀ := by field_simp [hα₀_pos.ne']
      rw [hsc]
      abel
    obtain ⟨hb'_S', hub'_le⟩ :=
      half_ball_le_half_dec hr₁_pos hball₁ hu'_conv hu'0 hu'_le1 (mem_ball_zero_iff.mpr hb'_norm)
    have hy_S' : y ∈ S' := hy_combo' ▸ hS'_conv hq''_S' hb'_S' h1mα_pos.le hα₀_pos.le (by ring)
    have huy_lt : u' y < s₀ := by
      have hcv := hu'_conv.2 hq''_S' hb'_S' h1mα_pos.le hα₀_pos.le (by ring)
      rw [hy_combo', smul_eq_mul, smul_eq_mul] at hcv
      have huq : u' q'' ≤ 1 := hu'_le1 q'' hq''_S'
      have h1 : (1 - α₀) * u' q'' ≤ 1 - α₀ := by nlinarith only [huq, h1mα_pos]
      have h2 : α₀ * u' b' ≤ α₀ * (1 / 2) := mul_le_mul_of_nonneg_left hub'_le hα₀_pos.le
      simp only [s₀]
      linarith only [hcv, h1, h2, hα₀_pos]
    -- Affine bound on `ℓ (T y) = (1 - α₀) * ℓ qτ + α₀ * ℓ (T b)`.
    have hTy_combo : T y = (1 - α₀) • qτ + α₀ • T b := by
      have hTb : T b = x₀ + Real.sqrt hτ • A.symm b := mongeAmpereSectionMap_apply x₀ hτ A b
      have hTq : qτ = x₀ + Real.sqrt hτ • A.symm q' := by
        rw [← hq'_eq]; exact mongeAmpereSectionMap_apply x₀ hτ A q'
      have hTy : T y = x₀ + Real.sqrt hτ • A.symm y := mongeAmpereSectionMap_apply x₀ hτ A y
      rw [hTy, hTb, hTq, ← hy_combo, map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul]
      simp only [smul_add, smul_smul]
      have hx : ((1 - α₀) • x₀ + α₀ • x₀ : EuclideanSpace ℝ (Fin n)) = x₀ := by
        rw [← add_smul, sub_add_cancel, one_smul]
      rw [mul_comm (Real.sqrt hτ) (1 - α₀), mul_comm (Real.sqrt hτ) α₀]
      calc x₀ + (((1 - α₀) * Real.sqrt hτ) • A.symm q' + (α₀ * Real.sqrt hτ) • A.symm b)
          = ((1 - α₀) • x₀ + α₀ • x₀) +
              (((1 - α₀) * Real.sqrt hτ) • A.symm q' + (α₀ * Real.sqrt hτ) • A.symm b) := by
            rw [hx]
        _ = (1 - α₀) • x₀ + ((1 - α₀) * Real.sqrt hτ) • A.symm q' +
              (α₀ • x₀ + (α₀ * Real.sqrt hτ) • A.symm b) := by abel
    have hℓ_combo : ℓ (T y) = (1 - α₀) * ℓ qτ + α₀ * ℓ (T b) := by
      have hsub : T y - p₀ = (1 - α₀) • (qτ - p₀) + α₀ • (T b - p₀) := by
        rw [hTy_combo]
        calc (1 - α₀) • qτ + α₀ • T b - p₀
            = (1 - α₀) • qτ + α₀ • T b - ((1 - α₀) + α₀) • p₀ := by rw [sub_add_cancel, one_smul]
          _ = (1 - α₀) • (qτ - p₀) + α₀ • (T b - p₀) := by
              rw [add_smul, smul_sub, smul_sub]; abel
      simp only [ℓ, hsub, inner_add_right, real_inner_smul_right]
    have hb_S' : b ∈ S' :=
      hball₁ (ball_subset_ball (by linarith only [hr₁_pos]) (mem_ball_zero_iff.mpr hb_norm))
    have hTb_S₀ : T b ∈ closure S₀ := by
      have hmem := TauCeti.mem_convexSection_iff.mp hb_S'
      exact subset_closure (TauCeti.mem_convexSection_iff.mpr
        ⟨hmem.1, by linarith only [hmem.2, hhτ_le_h₀]⟩)
    have hℓ_Tb : ℓ (T b) ≤ C₄ * C₆ * d₀ := hℓ_S₀_le (T b) hTb_S₀
    have hqτ_clD : qτ ∈ closure D := subset_closure (hSτ_cl hqτ_fr.1)
    have hℓ_qτ_nn : 0 ≤ ℓ qτ := by
      have h1 := hρt_le_gℓ qτ hqτ_clD
      have h2 : 0 ≤ g_max * ℓ qτ := h1.1.trans h1.2
      exact nonneg_of_mul_nonneg_right h2 hg_max
    have hℓ_qτ_bd : ℓ qτ ≤ τ * C₆ * d₀ := by
      have h1 := hℓ_qτ.trans (mul_le_mul_of_nonneg_left hℓx₀_le hτ_pos.le)
      linarith only [h1, (show τ * (C₆ * d₀) = τ * C₆ * d₀ by ring)]
    have hρt_Ty : -ρ_t (T y) ≤ (1 / 16) * d₀ := by
      have hTy_clD : T y ∈ closure D := subset_closure (TauCeti.convexSection_subset hy_S')
      have h1 := (hρt_le_gℓ (T y) hTy_clD).2
      have h1m_le1 : 1 - α₀ ≤ 1 := by linarith only [hα₀_pos]
      have hterm1 : (1 - α₀) * ℓ qτ ≤ τ * C₆ * d₀ :=
        (mul_le_mul_of_nonneg_right h1m_le1 hℓ_qτ_nn).trans (by linarith only [hℓ_qτ_bd])
      have hterm2 : α₀ * ℓ (T b) ≤ α₀ * (C₄ * C₆ * d₀) :=
        mul_le_mul_of_nonneg_left hℓ_Tb hα₀_pos.le
      have h2 : g_max * (τ * C₆) ≤ 1 / 32 := by
        have hm := mul_le_mul_of_nonneg_left hτ_le_bd (by positivity : 0 ≤ g_max * C₆)
        have heq : g_max * C₆ * (1 / (32 * g_max * C₆)) = 1 / 32 := by
          field_simp [hg_max.ne', hC₆.ne']
        linarith only [hm, heq, (show g_max * (τ * C₆) = g_max * C₆ * τ by ring)]
      have h3 : g_max * (α₀ * (C₄ * C₆)) ≤ 1 / 32 := by
        have hm := mul_le_mul_of_nonneg_left hα₀_le_bd
          (by positivity : 0 ≤ g_max * (C₄ * C₆))
        have heq : g_max * (C₄ * C₆) * (1 / (32 * g_max * C₄ * C₆)) = 1 / 32 := by
          field_simp [hg_max.ne', (show C₄ ≠ 0 by linarith only [hC₄]), hC₆.ne']
        linarith only [hm, heq, (show g_max * (α₀ * (C₄ * C₆)) = g_max * (C₄ * C₆) * α₀ by ring)]
      calc -ρ_t (T y) ≤ g_max * ℓ (T y) := h1
        _ = g_max * ((1 - α₀) * ℓ qτ + α₀ * ℓ (T b)) := by rw [hℓ_combo]
        _ ≤ g_max * (τ * C₆ * d₀ + α₀ * (C₄ * C₆ * d₀)) :=
            mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hg_max.le
        _ = (g_max * (τ * C₆) + g_max * (α₀ * (C₄ * C₆))) * d₀ := by ring
        _ ≤ (1 / 32 + 1 / 32) * d₀ :=
            mul_le_mul_of_nonneg_right (add_le_add h2 h3) hd₀_pos.le
        _ = (1 / 16) * d₀ := by ring
    exact ⟨⟨hy_S', huy_lt.trans hs₀_lt_sD⟩, huy_lt, hρt_Ty⟩
  -- Deduce `M_star * d₀ ^ γ ≤ (4 / (c_H * γ)) * E` via case split + measure Harnack.
  have hMd_le : M_star * d₀ ^ γ ≤ (4 / (c_H * γ)) * E := by
    by_cases hcase : M_star * d₀ ^ γ * (γ / 2) ≤ 2 * E
    · have h1 : M_star * d₀ ^ γ ≤ (4 / γ) * E := by
        have := mul_le_mul_of_nonneg_left hcase (by positivity : 0 ≤ 2 / γ)
        have hl : (2 / γ) * (M_star * d₀ ^ γ * (γ / 2)) = M_star * d₀ ^ γ := by
          field_simp [hγ_pos.ne']
        have hr : (2 / γ) * (2 * E) = (4 / γ) * E := by ring
        linarith only [this, hl, hr]
      have hc : 4 / γ ≤ 4 / (c_H * γ) := by
        rw [div_le_div_iff₀ hγ_pos (mul_pos hcH_pos hγ_pos)]
        nlinarith only [hcH_lt1, hγ_pos]
      exact h1.trans (mul_le_mul_of_nonneg_right hc hE_nn)
    · push Not at hcase
      set μ : ℝ := M_star * d₀ ^ γ * (γ / 4)
      have hμ_pos : 0 < μ := by
        have : 0 < d₀ ^ γ := Real.rpow_pos_of_pos hd₀_pos γ
        positivity
      -- Rescale potential `u_hat = s_D⁻¹ • u'` on `D_sub` and solution `w_hat = μ⁻¹ • w₀`.
      let u_hat : EuclideanSpace ℝ (Fin n) → ℝ := s_D⁻¹ • u'
      let w_hat : EuclideanSpace ℝ (Fin n) → ℝ := μ⁻¹ • w₀
      have huhat_cd : ContDiffOn ℝ 3 u_hat D_sub :=
        ((hu'_cd_S'.mono hDsub_sub).of_le (by simp)).const_smul s_D⁻¹
      have huhat_conv : ConvexOn ℝ D_sub u_hat :=
        (hu'_conv.subset hDsub_sub hDsub_conv).smul (inv_nonneg.mpr hsD_pos.le)
      have huhat_cont : ContinuousOn u_hat (closure D_sub) :=
        (hu'_cont.mono (hDsub_cl_sub.trans subset_closure)).const_smul s_D⁻¹
      have huhat_nn : ∀ y ∈ D_sub, 0 ≤ u_hat y := fun y hy ↦
        mul_nonneg (inv_nonneg.mpr hsD_pos.le) (hu'_nn y hy.1)
      have huhat_fr : ∀ z ∈ frontier D_sub, u_hat z = 1 := fun z hz ↦ by
        simp only [u_hat, Pi.smul_apply, smul_eq_mul, hDsub_fr z hz, inv_mul_cancel₀ hsD_pos.ne']
      have huhat_det : ∀ y ∈ D_sub, lam_hat ≤ mongeAmpereDet u_hat y ∧
          mongeAmpereDet u_hat y ≤ Lam_hat := fun y hy ↦ by
        rw [(mongeAmpere_const_smul_identities (u := u') (v := w_hat) (c := s_D⁻¹) y).2.1]
        exact ⟨mul_le_mul_of_nonneg_left (hu'_det y hy.1).1 (by positivity),
          mul_le_mul_of_nonneg_left (hu'_det y hy.1).2 (by positivity)⟩
      have hwhat_cd : ContDiffOn ℝ 2 w_hat D_sub := hw₀_cd.const_smul μ⁻¹
      have hwhat_nn : ∀ y ∈ D_sub, 0 ≤ w_hat y := fun y hy ↦
        mul_nonneg (inv_nonneg.mpr hμ_pos.le) (hw₀_nn y (subset_closure hy))
      have hwhat_super : ∀ y ∈ D_sub, linearizedMongeAmpereDriftOp u_hat 0 w_hat y ≤ 0 :=
        fun y hy ↦ by
          rw [(mongeAmpere_const_smul_identities (u := u') (v := w_hat) (c := s_D⁻¹) y).2.2.2,
            linearizedMongeAmpereDriftOp_smul u' 0 μ⁻¹ w₀ y, hw₀_pde y hy, mul_zero, mul_zero]
      have hB_sub_A : B_near ⊆ {y ∈ D_sub | u_hat y < s₀_hat ∧ 1 ≤ w_hat y} := fun y hy ↦ by
        obtain ⟨hyDsub, huy_lt, hρt_le⟩ := hB_props y hy
        have huhat_lt : u_hat y < s₀_hat := by
          simp only [u_hat, s₀_hat, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
          exact mul_lt_mul_of_pos_left huy_lt (inv_pos.mpr hsD_pos)
        have hTy_cl : T y ∈ closure D := subset_closure (TauCeti.convexSection_subset hyDsub.1)
        have hgap := hgap_near (T y) hTy_cl hρt_le
        have hvin_ge : -E ≤ v_in y :=
          (abs_le.mp (hv_in_bd y (subset_closure hyDsub))).1
        have hw₀_ge : μ ≤ w₀ y := by
          simp only [w₀, μ]
          linarith only [hgap, hvin_ge, hcase]
        have hwhat_ge : 1 ≤ w_hat y := by
          simp only [w_hat, Pi.smul_apply, smul_eq_mul]
          calc (1 : ℝ) = μ⁻¹ * μ := (inv_mul_cancel₀ hμ_pos.ne').symm
            _ ≤ μ⁻¹ * w₀ y := mul_le_mul_of_nonneg_left hw₀_ge (inv_nonneg.mpr hμ_pos.le)
        exact ⟨hyDsub, huhat_lt, hwhat_ge⟩
      have hvol_B :
          volume B_near = volume (ball (0 : EuclideanSpace ℝ (Fin n)) (α₀ * r₁ / 2)) := by
        have hr_pos : 0 < α₀ * r₁ / 2 := by positivity
        calc volume B_near
            = ENNReal.ofReal ((α₀ * r₁ / 2) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) *
                volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
              simpa only [B_near] using
                Measure.addHaar_ball_of_pos volume ((1 - α₀) • q') hr_pos
          _ = volume (ball (0 : EuclideanSpace ℝ (Fin n)) (α₀ * r₁ / 2)) :=
              (Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin n)) hr_pos).symm
      have hvol_A : c_vol ≤ volume.real {y ∈ D_sub | u_hat y < s₀_hat ∧ 1 ≤ w_hat y} := by
        have hA_sub : {y ∈ D_sub | u_hat y < s₀_hat ∧ 1 ≤ w_hat y} ⊆ D_sub := fun _ h ↦ h.1
        have hfin : volume {y ∈ D_sub | u_hat y < s₀_hat ∧ 1 ≤ w_hat y} ≠ ⊤ :=
          ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono (hA_sub.trans hDsub_ball₂))
        calc c_vol = volume.real B_near := by
              simp only [c_vol, Measure.real, hvol_B]
          _ ≤ volume.real {y ∈ D_sub | u_hat y < s₀_hat ∧ 1 ≤ w_hat y} :=
              ENNReal.toReal_mono hfin (measure_mono hB_sub_A)
      have huhat0 : u_hat 0 ≤ 0 := by simp [u_hat, u']
      have h0_ge := hharnack hDsub_open hDsub_conv hDsub_ball₁ hDsub_ball₂ huhat_cd huhat_conv
        huhat_cont huhat_nn huhat_fr huhat_det hwhat_cd hwhat_nn hwhat_super hvol_A 0 h0_Dsub huhat0
      have hmul_cH : c_H * μ ≤ E := by
        simp only [w_hat, Pi.smul_apply, smul_eq_mul] at h0_ge
        have h1 : c_H * μ ≤ w₀ 0 := by
          have hle := mul_le_mul_of_nonneg_right h0_ge hμ_pos.le
          have heq : μ⁻¹ * w₀ 0 * μ = w₀ 0 := by field_simp [hμ_pos.ne']
          linarith only [hle, heq]
        exact h1.trans hw₀_0
      have hdiv := mul_le_mul_of_nonneg_left hmul_cH (by positivity : 0 ≤ 4 / (c_H * γ))
      have hl : (4 / (c_H * γ)) * (c_H * μ) = M_star * d₀ ^ γ := by
        simp only [μ]; field_simp [hcH_pos.ne', hγ_pos.ne']
      linarith only [hdiv, hl]
  -- Combine `hτ ≤ h₀ ≤ C_h * d₀` and `d₀ ^ (σ - γ) ≤ R_ρ ^ (σ - γ)` to cancel `d₀ ^ γ`.
  have hhτ_pow : hτ ^ σ ≤ C_h ^ σ * R_ρ ^ (σ - γ) * d₀ ^ γ := by
    have hτ_le : hτ ≤ C_h * d₀ := hhτ_le_h₀.trans hh₀_le_Ch
    have h1 : hτ ^ σ ≤ (C_h * d₀) ^ σ := Real.rpow_le_rpow hhτ_pos.le hτ_le hσ_pos.le
    rw [Real.mul_rpow hCh.le hd₀_pos.le] at h1
    have h2 : d₀ ^ σ = d₀ ^ (σ - γ) * d₀ ^ γ := by
      rw [← Real.rpow_add hd₀_pos, sub_add_cancel]
    have h3 : d₀ ^ (σ - γ) ≤ R_ρ ^ (σ - γ) :=
      Real.rpow_le_rpow hd₀_pos.le hd₀_le_R (sub_nonneg.mpr hγ_le_σ)
    calc hτ ^ σ ≤ C_h ^ σ * d₀ ^ σ := h1
      _ = C_h ^ σ * (d₀ ^ (σ - γ) * d₀ ^ γ) := by rw [h2]
      _ ≤ C_h ^ σ * (R_ρ ^ (σ - γ) * d₀ ^ γ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (by positivity)) (by positivity)
      _ = C_h ^ σ * R_ρ ^ (σ - γ) * d₀ ^ γ := by ring
  have hE_le : E ≤ C_q * (C_h ^ σ * R_ρ ^ (σ - γ) * d₀ ^ γ) * F_norm := by
    simp only [E]
    calc C_q * (hτ ^ σ * F_norm)
        ≤ C_q * (C_h ^ σ * R_ρ ^ (σ - γ) * d₀ ^ γ * F_norm) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hhτ_pow hF_nn) hCq_pos.le
      _ = C_q * (C_h ^ σ * R_ρ ^ (σ - γ) * d₀ ^ γ) * F_norm := by ring
  have hcomb : M_star * d₀ ^ γ ≤ C_dec * F_norm * d₀ ^ γ := by
    calc M_star * d₀ ^ γ ≤ (4 / (c_H * γ)) * E := hMd_le
      _ ≤ (4 / (c_H * γ)) * (C_q * (C_h ^ σ * R_ρ ^ (σ - γ) * d₀ ^ γ) * F_norm) :=
          mul_le_mul_of_nonneg_left hE_le (by positivity)
      _ = C_dec * F_norm * d₀ ^ γ := by simp only [C_dec]; ring
  exact le_of_mul_le_mul_right hcomb (Real.rpow_pos_of_pos hd₀_pos γ)

end SmoothDecay

end TauCeti.PDE
