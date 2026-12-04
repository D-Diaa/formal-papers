/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.AnisotropicMorrey.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# `[Nontrivial]` Positive and Sharpness Witnesses for $W^{(2,1)}_q(\mathbb{R}^2)$

Positive and negative membership witnesses for `TauCeti.MemAnisoW21`, together with sharpness
counterexamples showing that decay at infinity fails for $q \le 0$ and continuous representatives
need not exist for $1 \le q < 3/2$.

## Main declarations

* `TauCeti.exists_nonzero_memAnisoW21`: nonzero compactly supported smooth witness in
  `MemAnisoW21 q`.
* `TauCeti.exists_not_memAnisoW21`: negative witness violating the weak derivative identity.
* `TauCeti.exists_memAnisoW21_not_tendsto_cocompact_of_nonpos`: constant sharpness witness for
  $q \le 0$.
* `TauCeti.exists_memAnisoW21_not_continuous_ae_eq_of_lt`: sharpness witness showing no continuous
  a.e. representative exists for $1 \le q < 3/2$.
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "e₀" => (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
local notation "e₁" => (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))

section Witnesses

private lemma contDiff_dir {f : E₂ → ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ (n + 1) f)
    (v : E₂) : ContDiff ℝ n (fun w ↦ fderiv ℝ f w v) :=
  (hf.fderiv_right (m := n) le_rfl).clm_apply contDiff_const

private lemma hasCompactSupport_dir {f : E₂ → ℝ} (hf : HasCompactSupport f) (v : E₂) :
    HasCompactSupport (fun w ↦ fderiv ℝ f w v) :=
  (hf.fderiv ℝ).comp_left (g := fun A : E₂ →L[ℝ] ℝ ↦ A v) (by simp)

private def toE₂Equiv : ℝ × ℝ ≃ᵐ E₂ :=
  (@MeasurableEquiv.finTwoArrow ℝ _).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma toE₂Equiv_apply (p : ℝ × ℝ) : toE₂Equiv p = p.1 • e₀ + p.2 • e₁ := by
  ext i; fin_cases i <;> simp [toE₂Equiv]

private lemma measurePreserving_toE₂Equiv : MeasurePreserving toE₂Equiv volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

private lemma fderiv_sep_e0 {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (C r₁ c₁ r₂ : ℝ) (z : E₂) :
    fderiv ℝ (fun w : E₂ ↦ C * f (w 0 / r₁ - c₁) * g (w 1 / r₂)) z e₀ =
      (C / r₁) * deriv f (z 0 / r₁ - c₁) * g (z 1 / r₂) := by
  let c₀ : E₂ →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : E₂ →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hc₀ : HasFDerivAt (fun t : E₂ ↦ t 0 / r₁ - c₁) (r₁⁻¹ • c₀) z := by
    simpa [div_eq_mul_inv, c₀] using ((c₀.hasFDerivAt (x := z)).mul_const r₁⁻¹).sub_const c₁
  have hp₁ : HasFDerivAt (fun t : E₂ ↦ t 1 / r₂) (r₂⁻¹ • p₁) z := by
    simpa [div_eq_mul_inv, p₁] using (p₁.hasFDerivAt (x := z)).mul_const r₂⁻¹
  have hd := (((hf (z 0 / r₁ - c₁)).hasDerivAt.comp_hasFDerivAt z hc₀).const_mul C).mul
    ((hg (z 1 / r₂)).hasDerivAt.comp_hasFDerivAt z hp₁)
  have hfun : (fun w : E₂ ↦ C * f (w 0 / r₁ - c₁) * g (w 1 / r₂)) =
      (fun y ↦ C * (f ∘ fun t : E₂ ↦ t 0 / r₁ - c₁) y) * (g ∘ fun t : E₂ ↦ t 1 / r₂) := rfl
  have h00 : c₀ e₀ = 1 := by simp [c₀]
  have h10 : p₁ e₀ = 0 := by simp [p₁]
  rw [hfun, hd.fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, h00, h10, div_eq_mul_inv, Function.comp_apply]
  ring

private lemma fderiv_sep_e1 {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (C r₁ c₁ r₂ : ℝ) (z : E₂) :
    fderiv ℝ (fun w : E₂ ↦ C * f (w 0 / r₁ - c₁) * g (w 1 / r₂)) z e₁ =
      (C / r₂) * f (z 0 / r₁ - c₁) * deriv g (z 1 / r₂) := by
  let c₀ : E₂ →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : E₂ →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hc₀ : HasFDerivAt (fun t : E₂ ↦ t 0 / r₁ - c₁) (r₁⁻¹ • c₀) z := by
    simpa [div_eq_mul_inv, c₀] using ((c₀.hasFDerivAt (x := z)).mul_const r₁⁻¹).sub_const c₁
  have hp₁ : HasFDerivAt (fun t : E₂ ↦ t 1 / r₂) (r₂⁻¹ • p₁) z := by
    simpa [div_eq_mul_inv, p₁] using (p₁.hasFDerivAt (x := z)).mul_const r₂⁻¹
  have hd := (((hf (z 0 / r₁ - c₁)).hasDerivAt.comp_hasFDerivAt z hc₀).const_mul C).mul
    ((hg (z 1 / r₂)).hasDerivAt.comp_hasFDerivAt z hp₁)
  have hfun : (fun w : E₂ ↦ C * f (w 0 / r₁ - c₁) * g (w 1 / r₂)) =
      (fun y ↦ C * (f ∘ fun t : E₂ ↦ t 0 / r₁ - c₁) y) * (g ∘ fun t : E₂ ↦ t 1 / r₂) := rfl
  have h01 : c₀ e₁ = 0 := by simp [c₀]
  have h11 : p₁ e₁ = 1 := by simp [p₁]
  rw [hfun, hd.fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, h01, h11, div_eq_mul_inv, Function.comp_apply]
  ring

/-- Positive `[Nontrivial]` witness: a nonzero compactly supported smooth function lies in
`MemAnisoW21 q` for every exponent `q`. -/
theorem exists_nonzero_memAnisoW21 {q : ℝ} :
    ∃ u uxx uy : E₂ → ℝ, MemAnisoW21 q u uxx uy ∧ u ≠ 0 ∧ ¬ u =ᵐ[volume] 0 := by
  let ρ : ContDiffBump (0 : E₂) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hρ : ContDiff ℝ 2 (ρ : E₂ → ℝ) := ρ.contDiff (n := (2 : ℕ∞))
  let uxx : E₂ → ℝ := fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ ρ w e₀) z e₀
  let uy : E₂ → ℝ := fun z ↦ fderiv ℝ ρ z e₁
  refine ⟨ρ, uxx, uy, memAnisoW21_of_contDiff hρ
    (ρ.continuous.memLp_of_hasCompactSupport ρ.hasCompactSupport)
    ((contDiff_dir (n := 0) (contDiff_dir (n := 1) hρ e₀) e₀).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_dir (hasCompactSupport_dir ρ.hasCompactSupport e₀) e₀))
    ((contDiff_dir (n := 1) hρ e₁).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_dir ρ.hasCompactSupport e₁)), ?_, ?_⟩
  · intro h0; have h1 := congrFun h0 0
    simp [ρ.one_of_mem_closedBall (mem_closedBall_self zero_le_one)] at h1
  · intro hae
    have h1 := congrFun ((ρ.continuous.ae_eq_iff_eq volume continuous_zero).1 hae) 0
    simp [ρ.one_of_mem_closedBall (mem_closedBall_self zero_le_one)] at h1

/-- Negative witness: membership in `MemAnisoW21 q` genuinely constrains the weak derivatives
(an incompatible triple violates the weak derivative identity). -/
theorem exists_not_memAnisoW21 {q : ℝ} :
    ∃ u uxx uy : E₂ → ℝ, ¬ MemAnisoW21 q u uxx uy := by
  let ρ : ContDiffBump (0 : E₂) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  refine ⟨ρ, 0, ρ, fun h ↦ ?_⟩
  have hρ : ContDiff ℝ ∞ (ρ : E₂ → ℝ) := (ρ.contDiff (n := (⊤ : ℕ∞))).of_le (by simp)
  have hρc : HasCompactSupport (ρ : E₂ → ℝ) := ρ.hasCompactSupport
  have hibp := h.integral_mul_y hρ hρc
  have hi {f g : E₂ → ℝ} (hf : Continuous f) (hg : Continuous g) (hgc : HasCompactSupport g) :
      Integrable (fun z ↦ f z * g z) volume :=
    (hf.mul hg).integrable_of_hasCompactSupport hgc.mul_left
  have hibp' := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (hi (contDiff_dir (n := (∞ : WithTop ℕ∞)) hρ e₁).continuous ρ.continuous hρc)
    (hi ρ.continuous (contDiff_dir (n := (∞ : WithTop ℕ∞)) hρ e₁).continuous
      (hasCompactSupport_dir hρc e₁))
    (hi ρ.continuous ρ.continuous hρc)
    (fun z _ ↦ hρ.differentiable (by simp) z) (fun z _ ↦ hρ.differentiable (by simp) z)
  have h_comm : ∫ z, fderiv ℝ ρ z e₁ * ρ z = ∫ z, ρ z * fderiv ℝ ρ z e₁ :=
    integral_congr_ae (ae_of_all _ fun z ↦ mul_comm _ _)
  have hint0 : ∫ z, ρ z * ρ z = 0 := by linarith
  have hae0 : (fun z ↦ ρ z * ρ z) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun z ↦ mul_self_nonneg _)
      (hi ρ.continuous ρ.continuous hρc)).1 hint0
  have h0 := congrFun
    (((ρ.continuous.mul ρ.continuous).ae_eq_iff_eq volume continuous_zero).1 hae0) 0
  simp [ρ.one_of_mem_closedBall (mem_closedBall_self zero_le_one)] at h0

/-- Sharpness witness for $q \le 0$: constant functions lie in `MemAnisoW21 q` without decaying
at infinity. -/
theorem exists_memAnisoW21_not_tendsto_cocompact_of_nonpos {q : ℝ} (hq : q ≤ 0) :
    ∃ u uxx uy : E₂ → ℝ, MemAnisoW21 q u uxx uy ∧ ¬ Tendsto u (cocompact E₂) (𝓝 0) := by
  refine ⟨fun _ ↦ 1, 0, 0, ?_, ?_⟩
  · refine (memAnisoW21_def q (fun _ ↦ 1) 0 0).2 ⟨?_, MemLp.zero, MemLp.zero, fun φ hφ hφc ↦ ?_⟩
    · rw [ENNReal.ofReal_eq_zero.2 hq, memLp_zero_iff_aestronglyMeasurable]
      exact continuous_const.aestronglyMeasurable
    · have hi {g : E₂ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
          Integrable (fun z ↦ (1 : ℝ) * g z) volume := by
        simpa using hg.integrable_of_hasCompactSupport hgc
      have hφ0 := contDiff_dir (n := (∞ : WithTop ℕ∞)) hφ e₀
      have hφ0c := hasCompactSupport_dir hφc e₀
      have hibp1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (by simp)
        (hi (contDiff_dir (n := (∞ : WithTop ℕ∞)) hφ0 e₀).continuous
          (hasCompactSupport_dir hφ0c e₀))
        (hi hφ0.continuous hφ0c)
        (fun z _ ↦ (differentiable_const (1 : ℝ)) z) (fun z _ ↦ hφ0.differentiable (by simp) z)
      have hibp2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (by simp)
        (hi (contDiff_dir (n := (∞ : WithTop ℕ∞)) hφ e₁).continuous (hasCompactSupport_dir hφc e₁))
        (hi hφ.continuous hφc)
        (fun z _ ↦ (differentiable_const (1 : ℝ)) z) (fun z _ ↦ hφ.differentiable (by simp) z)
      simp only [fderiv_const_apply, zero_apply, zero_mul, integral_zero, neg_zero] at hibp1 hibp2
      exact ⟨by simpa using hibp1, by simpa using hibp2⟩
  · intro hlim
    exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hlim)

private def sharpBump : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private def sharpRad (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 2)

private def sharpRect (n : ℕ) : Set E₂ :=
  {z : E₂ | z 0 ∈ Ioo (2 * sharpRad n) (4 * sharpRad n) ∧
    z 1 ∈ Ioo (-(sharpRad n) ^ 2) ((sharpRad n) ^ 2)}

private lemma sharpRect_pairwise_disjoint :
    Pairwise fun n m ↦ Disjoint (sharpRect n) (sharpRect m) := by
  intro n m hnm
  rw [Set.disjoint_left]
  intro z hzn hzm
  have h4le (i j : ℕ) (hij : i < j) : 4 * sharpRad j ≤ 2 * sharpRad i := by
    have hp : (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ (i + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
    have hrj : 4 * sharpRad j = (1 / 2 : ℝ) ^ j := by simp [sharpRad, pow_add]; ring
    have hri : 2 * sharpRad i = (1 / 2 : ℝ) ^ (i + 1) := by simp [sharpRad, pow_add]; ring
    linarith
  rcases lt_trichotomy n m with hlt | rfl | hgt
  · linarith [hzn.1.1, hzm.1.2, h4le n m hlt]
  · exact hnm rfl
  · linarith [hzm.1.1, hzn.1.2, h4le m n hgt]

private lemma sharpRect_measurableSet (n : ℕ) : MeasurableSet (sharpRect n) :=
  (measurableSet_Ioo.preimage (EuclideanSpace.proj 0).continuous.measurable).inter
    (measurableSet_Ioo.preimage (EuclideanSpace.proj 1).continuous.measurable)

private lemma sharpRect_volume (n : ℕ) :
    volume (sharpRect n) = ENNReal.ofReal (4 * (sharpRad n) ^ 3) := by
  have hpos : 0 < sharpRad n := by dsimp [sharpRad]; positivity
  have hpre : toE₂Equiv ⁻¹' sharpRect n =
      Ioo (2 * sharpRad n) (4 * sharpRad n) ×ˢ Ioo (-(sharpRad n) ^ 2) ((sharpRad n) ^ 2) := by
    ext p; simp [sharpRect, toE₂Equiv_apply]
  rw [← measurePreserving_toE₂Equiv.measure_preimage
      (sharpRect_measurableSet n).nullMeasurableSet,
    hpre, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

private lemma sharp_hasCompactSupport (g : ℕ → E₂ → ℝ)
    (hg : ∀ n {z}, z ∉ sharpRect n → g n z = 0) (n : ℕ) : HasCompactSupport (g n) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E₂) 5)
    fun z hz ↦ ?_
  have hzR : z ∈ sharpRect n := by_contra fun hnot ↦ hz (hg n hnot)
  have hrpos : 0 < sharpRad n := by dsimp [sharpRad]; positivity
  have hrle : sharpRad n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hnorm : ‖z‖ ≤ |z 0| + |z 1| := by
    have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (|z 0| + |z 1| - ‖z‖), norm_nonneg z, abs_nonneg (z 0),
      abs_nonneg (z 1), sq_abs (z 0), sq_abs (z 1)]
  have hz0 : |z 0| ≤ 4 := by
    rw [abs_le]; constructor <;> linarith [hzR.1.1, hzR.1.2]
  have hz1 : |z 1| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [hzR.2.1, hzR.2.2, sq_nonneg (sharpRad n)]
  rw [mem_closedBall_zero_iff]; linarith

private lemma sharp_memLp_tsum {q α M : ℝ} (hq0 : 0 < q) (hα0 : 0 < α)
    (g : ℕ → E₂ → ℝ) (hg_cont : ∀ n, Continuous (g n))
    (hg_supp : ∀ n {z}, z ∉ sharpRect n → g n z = 0)
    (hg_bnd : ∀ n z, |g n z| ≤ M ^ 2 * (sharpRad n) ^ (-(α + 2)))
    (hexp : -(α + 2) * q + (3 : ℝ) = q * α) :
    MemLp (fun z ↦ ∑' n, g n z) (ENNReal.ofReal q) volume := by
  have hp0 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hq0
  have hp_top : ENNReal.ofReal q ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have h_meas : Measurable (fun z ↦ ∑' n, g n z) := by
    refine measurable_of_tendsto_metrizable (f := fun N z ↦ ∑ n ∈ Finset.range N, g n z)
      (fun N ↦ Finset.measurable_sum _ fun n _ ↦ (hg_cont n).measurable)
      (tendsto_pi_nhds.2 fun z ↦ ?_)
    by_cases hex : ∃ n, z ∈ sharpRect n
    · obtain ⟨n, hzn⟩ := hex
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n + 1, fun N hN ↦ ?_⟩)
      dsimp only
      rw [Finset.sum_eq_single n (fun m _ hmn ↦ hg_supp m fun hzm ↦
        Set.disjoint_left.1 (sharpRect_pairwise_disjoint hmn) hzm hzn)
        (fun hn ↦ absurd (Finset.mem_range.2 hN) hn),
        tsum_eq_single n fun m hmn ↦ hg_supp m fun hzm ↦
          Set.disjoint_left.1 (sharpRect_pairwise_disjoint hmn) hzm hzn]
    · push Not at hex; simp [hg_supp _ (hex _)]
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp_top h_meas.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq0.le]
  have h_enorm (z : E₂) : ‖∑' n, g n z‖ₑ ^ q = ∑' n, ‖g n z‖ₑ ^ q := by
    by_cases hex : ∃ n, z ∈ sharpRect n
    · obtain ⟨n, hzn⟩ := hex
      have hzero (m : ℕ) (hmn : m ≠ n) : g m z = 0 :=
        hg_supp m fun hzm ↦ Set.disjoint_left.1 (sharpRect_pairwise_disjoint hmn) hzm hzn
      rw [tsum_eq_single n hzero,
        tsum_eq_single n fun m hmn ↦ by simp [hzero m hmn, ENNReal.zero_rpow_of_pos hq0]]
    · push Not at hex
      have h0 (n : ℕ) : g n z = 0 := hg_supp n (hex n)
      simp [h0, ENNReal.zero_rpow_of_pos hq0]
  simp_rw [h_enorm]
  rw [lintegral_tsum fun n ↦ ((hg_cont n).measurable.eNorm.pow_const q).aemeasurable]
  have h_term (n : ℕ) : ∫⁻ z, ‖g n z‖ₑ ^ q ≤
      ENNReal.ofReal (4 * (M ^ 2) ^ q * ((1 / 2 : ℝ) ^ (q * α)) ^ (n + 2)) := by
    have hrpos : 0 < sharpRad n := by dsimp [sharpRad]; positivity
    have h_le : ∫⁻ z, ‖g n z‖ₑ ^ q ≤
        ∫⁻ _ in sharpRect n, ENNReal.ofReal ((M ^ 2 * (sharpRad n) ^ (-(α + 2))) ^ q) := by
      rw [← lintegral_add_compl _ (sharpRect_measurableSet n),
        (lintegral_eq_zero_iff'
          ((hg_cont n).measurable.eNorm.pow_const q).aemeasurable.restrict).2
          (ae_restrict_of_forall_mem (sharpRect_measurableSet n).compl fun z hz ↦ by
            simp [hg_supp n hz, hq0]),
        add_zero]
      refine setLIntegral_mono' (sharpRect_measurableSet n) fun z _ ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (hg_bnd n z) hq0.le)
    refine h_le.trans_eq ?_
    rw [setLIntegral_const, sharpRect_volume n, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h_exp : ((sharpRad n) ^ (-(α + 2))) ^ q * (sharpRad n) ^ 3 =
        ((1 / 2 : ℝ) ^ (q * α)) ^ (n + 2) := by
      rw [← Real.rpow_mul hrpos.le, ← Real.rpow_natCast (sharpRad n) 3, ← Real.rpow_add hrpos]
      rw [Nat.cast_ofNat, hexp,
        show sharpRad n = (1 / 2 : ℝ) ^ (n + 2) from rfl,
        ← Real.rpow_natCast (1 / 2 : ℝ) (n + 2),
        ← Real.rpow_mul (by positivity), mul_comm ((n + 2 : ℕ) : ℝ) (q * α),
        Real.rpow_mul (by positivity), Real.rpow_natCast]
    calc (M ^ 2 * (sharpRad n) ^ (-(α + 2))) ^ q * (4 * (sharpRad n) ^ 3)
        = 4 * (M ^ 2) ^ q * (((sharpRad n) ^ (-(α + 2))) ^ q * (sharpRad n) ^ 3) := by
            rw [Real.mul_rpow (by positivity) (by positivity)]; ring
      _ = 4 * (M ^ 2) ^ q * ((1 / 2 : ℝ) ^ (q * α)) ^ (n + 2) := by rw [h_exp]
  let term : ℕ → ℝ≥0 := fun n ↦
    ⟨4 * (M ^ 2) ^ q * ((1 / 2 : ℝ) ^ (q * α)) ^ (n + 2), by positivity⟩
  have hsum : Summable term := by
    rw [← NNReal.summable_coe]
    exact ((summable_geometric_of_lt_one (by positivity) (Real.rpow_lt_one (by positivity)
      (by norm_num) (mul_pos hq0 hα0))).comp_injective (add_left_injective 2)).mul_left _
  have htop := ENNReal.tsum_coe_ne_top_iff_summable.2 hsum
  refine lt_of_le_of_lt (tsum_le_tsum h_term) ?_
  rw [show (fun n ↦ ENNReal.ofReal (4 * (M ^ 2) ^ q * ((1 / 2 : ℝ) ^ (q * α)) ^ (n + 2))) =
      fun n ↦ (term n : ℝ≥0∞) from funext fun n ↦ ENNReal.ofReal_eq_coe_nnreal (term n).2]
  exact htop.lt_top

private lemma sharp_integral_tsum_mul {α M : ℝ} (hα1 : α < 1)
    (g : ℕ → E₂ → ℝ) (hg_cont : ∀ n, Continuous (g n))
    (hg_supp : ∀ n {z}, z ∉ sharpRect n → g n z = 0)
    (hg_bnd : ∀ n z, |g n z| ≤ M ^ 2 * (sharpRad n) ^ (-(α + 2)))
    {Φ : E₂ → ℝ} (hΦc : Continuous Φ) (hΦs : HasCompactSupport Φ) :
    ∫ z, (∑' n, g n z) * Φ z = ∑' n, ∫ z, g n z * Φ z := by
  obtain ⟨B, hB⟩ := hΦc.bounded_above_of_compact_support hΦs
  let B' := max B 0
  have hB' (z : E₂) : |Φ z| ≤ B' := (hB z).trans (le_max_left _ _)
  have hF_int (n : ℕ) : Integrable (fun z ↦ g n z * Φ z) volume :=
    ((hg_cont n).mul hΦc).integrable_of_hasCompactSupport
      ((sharp_hasCompactSupport g hg_supp n).mul_right)
  have h_int_bnd (n : ℕ) : ∫ z, ‖g n z * Φ z‖ ≤
      4 * M ^ 2 * B' * ((1 / 2 : ℝ) ^ (1 - α)) ^ (n + 2) := by
    have hrpos : 0 < sharpRad n := by dsimp [sharpRad]; positivity
    have h1 : ∫ z, ‖g n z * Φ z‖ ≤
        ∫ _ in sharpRect n, (M ^ 2 * (sharpRad n) ^ (-(α + 2)) * B') := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by simp [hg_supp n hz]]
      exact setIntegral_mono_on (hF_int n).norm.integrableOn
        (integrableOn_const (by rw [sharpRect_volume n]; exact ENNReal.ofReal_lt_top.ne))
        (sharpRect_measurableSet n) fun z _ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hg_bnd n z) (hB' z) (abs_nonneg _) (by positivity)
    refine h1.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, sharpRect_volume n,
      ENNReal.toReal_ofReal (by positivity)]
    have hexp : (sharpRad n) ^ (-(α + 2)) * (sharpRad n) ^ 3 =
        ((1 / 2 : ℝ) ^ (1 - α)) ^ (n + 2) := by
      rw [← Real.rpow_natCast (sharpRad n) 3, ← Real.rpow_add hrpos, Nat.cast_ofNat,
        show -(α + 2) + (3 : ℝ) = 1 - α by ring,
        show sharpRad n = (1 / 2 : ℝ) ^ (n + 2) from rfl,
        ← Real.rpow_natCast (1 / 2 : ℝ) (n + 2),
        ← Real.rpow_mul (by positivity), mul_comm ((n + 2 : ℕ) : ℝ) (1 - α),
        Real.rpow_mul (by positivity), Real.rpow_natCast]
    calc 4 * (sharpRad n) ^ 3 * (M ^ 2 * (sharpRad n) ^ (-(α + 2)) * B')
        = 4 * M ^ 2 * B' * ((sharpRad n) ^ (-(α + 2)) * (sharpRad n) ^ 3) := by ring
      _ = 4 * M ^ 2 * B' * ((1 / 2 : ℝ) ^ (1 - α)) ^ (n + 2) := by rw [hexp]
  have hsum : Summable (fun n ↦ 4 * M ^ 2 * B' * ((1 / 2 : ℝ) ^ (1 - α)) ^ (n + 2)) :=
    ((summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one (by positivity) (by norm_num) (by linarith))).comp_injective
        (add_left_injective 2)).mul_left _
  have h_int_sum : Summable (fun n ↦ ∫ z, ‖g n z * Φ z‖) :=
    Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) h_int_bnd hsum
  rw [show (fun z ↦ (∑' n, g n z) * Φ z) = fun z ↦ ∑' n, (g n z * Φ z) by
    ext z; exact (tsum_mul_right (f := fun n ↦ g n z) (a := Φ z)).symm]
  exact (integral_tsum_of_summable_integral_norm hF_int h_int_sum).symm

/-- Sharpness witness for $1 \le q < 3/2$: there exists a triple `MemAnisoW21 q u uxx uy` with
no continuous representative equal to `u` almost everywhere, proving that $q > 3/2$ is sharp. -/
theorem exists_memAnisoW21_not_continuous_ae_eq_of_lt {q : ℝ} (hq1 : 1 ≤ q) (hq3 : q < 3 / 2) :
    ∃ u uxx uy : E₂ → ℝ, MemAnisoW21 q u uxx uy ∧ ∀ u_tilde : C(E₂, ℝ), ¬ u_tilde =ᵐ[volume] u := by
  let η := sharpBump
  have hη_inf : ContDiff ℝ ∞ (η : ℝ → ℝ) := (η.contDiff (n := (⊤ : ℕ∞))).of_le (by simp)
  have hη_d1 : Continuous (deriv η) := (hη_inf.iterate_deriv 1).continuous
  have hη_d2 : Continuous (deriv (deriv η)) := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using (hη_inf.iterate_deriv 2).continuous
  have hη_tsupp : tsupport (η : ℝ → ℝ) ⊆ closedBall 0 (1 / 2) :=
    closure_minimal (by rw [η.support_eq]; exact ball_subset_closedBall) isClosed_closedBall
  have hη_zero {t : ℝ} (ht : 1 / 2 < |t|) :
      η t = 0 ∧ deriv η t = 0 ∧ deriv (deriv η) t = 0 := by
    have hnt : t ∉ closedBall (0 : ℝ) (1 / 2) := by
      simpa [mem_closedBall_zero_iff, Real.norm_eq_abs] using ht
    exact ⟨notMem_tsupport_iff_eventuallyEq.1 (fun h ↦ hnt (hη_tsupp h)) |>.eq_of_nhds,
      notMem_tsupport_iff_eventuallyEq.1 (fun h ↦ hnt (hη_tsupp (tsupport_deriv_subset h)))
        |>.eq_of_nhds,
      notMem_tsupport_iff_eventuallyEq.1
        (fun h ↦ hnt (hη_tsupp (tsupport_deriv_subset (tsupport_deriv_subset h)))) |>.eq_of_nhds⟩
  obtain ⟨M₀, hM₀⟩ := η.continuous.bounded_above_of_compact_support η.hasCompactSupport
  obtain ⟨M₁, hM₁⟩ := hη_d1.bounded_above_of_compact_support η.hasCompactSupport.deriv
  obtain ⟨M₂, hM₂⟩ := hη_d2.bounded_above_of_compact_support η.hasCompactSupport.deriv.deriv
  let M : ℝ := max (max (max M₀ M₁) M₂) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM0 (t : ℝ) : |η t| ≤ M := (hM₀ t).trans ((le_max_left _ _).trans
    ((le_max_left _ _).trans (le_max_left _ _)))
  have hM1 (t : ℝ) : |deriv η t| ≤ M := (hM₁ t).trans ((le_max_right _ _).trans
    ((le_max_left _ _).trans (le_max_left _ _)))
  have hM2 (t : ℝ) : |deriv (deriv η) t| ≤ M := (hM₂ t).trans ((le_max_right _ _).trans
    (le_max_left _ _))
  have hr_pos (n : ℕ) : 0 < sharpRad n := by dsimp [sharpRad]; positivity
  have hr_le_one (n : ℕ) : sharpRad n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let α : ℝ := (3 / q - 2) / 2
  have hq0 : 0 < q := by linarith
  have hα_pos : 0 < α := by
    have : 2 < 3 / q := (lt_div_iff₀ hq0).2 (by linarith); dsimp only [α]; linarith
  have hα_le : α ≤ 1 / 2 := by
    have : 3 / q ≤ 3 := (div_le_iff₀ hq0).2 (by linarith); dsimp only [α]; linarith
  let a : ℕ → ℝ := fun n ↦ (sharpRad n) ^ (-α)
  have ha_pos (n : ℕ) : 0 < a n := Real.rpow_pos_of_pos (hr_pos n) _
  let ψ : ℕ → E₂ → ℝ := fun n z ↦ a n * η (z 0 / sharpRad n - 3) * η (z 1 / (sharpRad n) ^ 2)
  let ψxx : ℕ → E₂ → ℝ :=
    fun n z ↦ (a n / (sharpRad n) ^ 2) * deriv (deriv η) (z 0 / sharpRad n - 3) *
      η (z 1 / (sharpRad n) ^ 2)
  let ψy : ℕ → E₂ → ℝ :=
    fun n z ↦ (a n / (sharpRad n) ^ 2) * η (z 0 / sharpRad n - 3) *
      deriv η (z 1 / (sharpRad n) ^ 2)
  have hR_supp (n : ℕ) {z : E₂} (hz : z ∉ sharpRect n) :
      ψ n z = 0 ∧ ψxx n z = 0 ∧ ψy n z = 0 := by
    have h_or : 1 / 2 < |z 0 / sharpRad n - 3| ∨ 1 / 2 < |z 1 / (sharpRad n) ^ 2| := by
      by_contra hnot
      push Not at hnot
      apply hz
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · have := (abs_le.1 hnot.1).1
        nlinarith [hr_pos n, mul_div_cancel₀ (z 0) (hr_pos n).ne']
      · have := (abs_le.1 hnot.1).2
        nlinarith [hr_pos n, mul_div_cancel₀ (z 0) (hr_pos n).ne']
      · have := (abs_le.1 hnot.2).1; have hp := sq_pos_of_pos (hr_pos n)
        nlinarith [mul_div_cancel₀ (z 1) hp.ne']
      · have := (abs_le.1 hnot.2).2; have hp := sq_pos_of_pos (hr_pos n)
        nlinarith [mul_div_cancel₀ (z 1) hp.ne']
    rcases h_or with h | h
    · obtain ⟨h0, _, h2⟩ := hη_zero h; simp [ψ, ψxx, ψy, h0, h2]
    · obtain ⟨h0, h1, _⟩ := hη_zero h; simp [ψ, ψxx, ψy, h0, h1]
  have hη_diff : Differentiable ℝ (η : ℝ → ℝ) := hη_inf.differentiable (by simp)
  have hη1_diff : Differentiable ℝ (deriv η) := (hη_inf.iterate_deriv 1).differentiable (by simp)
  have h_fderiv_y (n : ℕ) (z : E₂) : fderiv ℝ (ψ n) z e₁ = ψy n z :=
    fderiv_sep_e1 hη_diff hη_diff (a n) (sharpRad n) 3 ((sharpRad n) ^ 2) z
  have h_fderiv_xx (n : ℕ) (z : E₂) :
      fderiv ℝ (fun w ↦ fderiv ℝ (ψ n) w e₀) z e₀ = ψxx n z := by
    rw [show (fun w ↦ fderiv ℝ (ψ n) w e₀) =
      fun w ↦ (a n / sharpRad n) * deriv η (w 0 / sharpRad n - 3) * η (w 1 / (sharpRad n) ^ 2) from
        funext (fderiv_sep_e0 hη_diff hη_diff (a n) (sharpRad n) 3 ((sharpRad n) ^ 2)),
      fderiv_sep_e0 hη1_diff hη_diff (a n / sharpRad n) (sharpRad n) 3 ((sharpRad n) ^ 2) z]
    simp only [ψxx]; rw [div_div, sq]
  have h_cont_ψ (n : ℕ) : ContDiff ℝ 2 (ψ n) :=
    (contDiff_const.mul ((hη_inf.of_le (by simp)).comp
      ((((EuclideanSpace.proj 0 : E₂ →L[ℝ] ℝ).contDiff).div_const _).sub contDiff_const))).mul
      ((hη_inf.of_le (by simp)).comp
        (((EuclideanSpace.proj 1 : E₂ →L[ℝ] ℝ).contDiff).div_const _))
  have h_cont_ψxx (n : ℕ) : Continuous (ψxx n) := by
    dsimp only [ψxx]
    exact (continuous_const.mul (hη_d2.comp (((EuclideanSpace.proj 0).continuous.div_const _).sub
      continuous_const))).mul (η.continuous.comp ((EuclideanSpace.proj 1).continuous.div_const _))
  have h_cont_ψy (n : ℕ) : Continuous (ψy n) := by
    dsimp only [ψy]
    exact (continuous_const.mul (η.continuous.comp
      (((EuclideanSpace.proj 0).continuous.div_const _).sub continuous_const))).mul
      (hη_d1.comp ((EuclideanSpace.proj 1).continuous.div_const _))
  have h_memAniso_n (n : ℕ) : MemAnisoW21 q (ψ n) (ψxx n) (ψy n) := by
    have hcs0 := sharp_hasCompactSupport ψ (fun k _ hz ↦ (hR_supp k hz).1) n
    have hcsx := sharp_hasCompactSupport ψxx (fun k _ hz ↦ (hR_supp k hz).2.1) n
    have hcsy := sharp_hasCompactSupport ψy (fun k _ hz ↦ (hR_supp k hz).2.2) n
    have hxx_fun : (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ (ψ n) w e₀) z e₀) = ψxx n :=
      funext (h_fderiv_xx n)
    have hy_fun : (fun z ↦ fderiv ℝ (ψ n) z e₁) = ψy n := funext (h_fderiv_y n)
    have h0 := memAnisoW21_of_contDiff (q := q) (h_cont_ψ n)
      ((h_cont_ψ n).continuous.memLp_of_hasCompactSupport hcs0)
      (by rw [hxx_fun]; exact (h_cont_ψxx n).memLp_of_hasCompactSupport hcsx)
      (by rw [hy_fun]; exact (h_cont_ψy n).memLp_of_hasCompactSupport hcsy)
    rwa [hxx_fun, hy_fun] at h0
  have h_bound_all (n : ℕ) (z : E₂) :
      |ψ n z| ≤ M ^ 2 * (sharpRad n) ^ (-(α + 2)) ∧
      |ψxx n z| ≤ M ^ 2 * (sharpRad n) ^ (-(α + 2)) ∧
      |ψy n z| ≤ M ^ 2 * (sharpRad n) ^ (-(α + 2)) := by
    have hrpow : a n ≤ (sharpRad n) ^ (-(α + 2)) := by
      dsimp only [a]; exact Real.rpow_le_rpow_of_exponent_ge (hr_pos n) (hr_le_one n) (by linarith)
    have hrpow_eq : a n / (sharpRad n) ^ 2 = (sharpRad n) ^ (-(α + 2)) := by
      dsimp only [a]; rw [← Real.rpow_natCast (sharpRad n) 2, ← Real.rpow_sub (hr_pos n)]
      congr 1; ring
    have hrpow_nn : 0 ≤ (sharpRad n) ^ (-(α + 2)) := (Real.rpow_pos_of_pos (hr_pos n) _).le
    refine ⟨?_, ?_, ?_⟩
    · calc |ψ n z| = a n * |η (z 0 / sharpRad n - 3)| * |η (z 1 / (sharpRad n) ^ 2)| := by
            simp only [ψ, abs_mul, abs_of_pos (ha_pos n)]
        _ ≤ (sharpRad n) ^ (-(α + 2)) * M * M :=
            mul_le_mul (mul_le_mul hrpow (hM0 _) (abs_nonneg _) hrpow_nn)
              (hM0 _) (abs_nonneg _) (mul_nonneg hrpow_nn hM_pos.le)
        _ = M ^ 2 * (sharpRad n) ^ (-(α + 2)) := by ring
    · calc |ψxx n z| = (a n / (sharpRad n) ^ 2) * |deriv (deriv η) (z 0 / sharpRad n - 3)| *
            |η (z 1 / (sharpRad n) ^ 2)| := by
            simp only [ψxx, abs_mul, abs_of_pos (div_pos (ha_pos n) (sq_pos_of_pos (hr_pos n)))]
        _ ≤ (sharpRad n) ^ (-(α + 2)) * M * M := by
            rw [hrpow_eq]
            exact mul_le_mul (mul_le_mul le_rfl (hM2 _) (abs_nonneg _) hrpow_nn)
              (hM0 _) (abs_nonneg _) (mul_nonneg hrpow_nn hM_pos.le)
        _ = M ^ 2 * (sharpRad n) ^ (-(α + 2)) := by ring
    · calc |ψy n z| = (a n / (sharpRad n) ^ 2) * |η (z 0 / sharpRad n - 3)| *
            |deriv η (z 1 / (sharpRad n) ^ 2)| := by
            simp only [ψy, abs_mul, abs_of_pos (div_pos (ha_pos n) (sq_pos_of_pos (hr_pos n)))]
        _ ≤ (sharpRad n) ^ (-(α + 2)) * M * M := by
            rw [hrpow_eq]
            exact mul_le_mul (mul_le_mul le_rfl (hM0 _) (abs_nonneg _) hrpow_nn)
              (hM1 _) (abs_nonneg _) (mul_nonneg hrpow_nn hM_pos.le)
        _ = M ^ 2 * (sharpRad n) ^ (-(α + 2)) := by ring
  have hexp : -(α + 2) * q + (3 : ℝ) = q * α := by dsimp only [α]; field_simp; ring
  let u : E₂ → ℝ := fun z ↦ ∑' n, ψ n z
  let uxx : E₂ → ℝ := fun z ↦ ∑' n, ψxx n z
  let uy : E₂ → ℝ := fun z ↦ ∑' n, ψy n z
  have h_memAniso : MemAnisoW21 q u uxx uy := by
    refine (memAnisoW21_def q u uxx uy).2
      ⟨sharp_memLp_tsum hq0 hα_pos ψ (fun n ↦ (h_cont_ψ n).continuous)
        (fun n _ hz ↦ (hR_supp n hz).1) (fun n z ↦ (h_bound_all n z).1) hexp,
      sharp_memLp_tsum hq0 hα_pos ψxx h_cont_ψxx
        (fun n _ hz ↦ (hR_supp n hz).2.1) (fun n z ↦ (h_bound_all n z).2.1) hexp,
      sharp_memLp_tsum hq0 hα_pos ψy h_cont_ψy
        (fun n _ hz ↦ (hR_supp n hz).2.2) (fun n z ↦ (h_bound_all n z).2.2) hexp,
      fun φ hφ hφc ↦ ?_⟩
    have hφ0 := contDiff_dir (n := (∞ : WithTop ℕ∞)) hφ e₀
    have hφ0c := hasCompactSupport_dir hφc e₀
    refine ⟨?_, ?_⟩
    · rw [sharp_integral_tsum_mul (by linarith) ψ (fun n ↦ (h_cont_ψ n).continuous)
          (fun n _ hz ↦ (hR_supp n hz).1) (fun n z ↦ (h_bound_all n z).1)
          (contDiff_dir (n := (∞ : WithTop ℕ∞)) hφ0 e₀).continuous (hasCompactSupport_dir hφ0c e₀),
        sharp_integral_tsum_mul (by linarith) ψxx h_cont_ψxx
          (fun n _ hz ↦ (hR_supp n hz).2.1) (fun n z ↦ (h_bound_all n z).2.1)
          hφ.continuous hφc]
      exact tsum_congr fun n ↦ (h_memAniso_n n).integral_mul_xx hφ hφc
    · rw [sharp_integral_tsum_mul (by linarith) ψ (fun n ↦ (h_cont_ψ n).continuous)
          (fun n _ hz ↦ (hR_supp n hz).1) (fun n z ↦ (h_bound_all n z).1)
          (contDiff_dir (n := (∞ : WithTop ℕ∞)) hφ e₁).continuous (hasCompactSupport_dir hφc e₁),
        sharp_integral_tsum_mul (by linarith) ψy h_cont_ψy
          (fun n _ hz ↦ (hR_supp n hz).2.2) (fun n z ↦ (h_bound_all n z).2.2)
          hφ.continuous hφc, ← tsum_neg]
      exact tsum_congr fun n ↦ (h_memAniso_n n).integral_mul_y hφ hφc
  refine ⟨u, uxx, uy, h_memAniso, fun u_tilde hae ↦ ?_⟩
  let U : ℕ → Set E₂ := fun n ↦
    {z : E₂ | |z 0 / sharpRad n - 3| < 1 / 4 ∧ |z 1 / (sharpRad n) ^ 2| < 1 / 4}
  have hU_open (n : ℕ) : IsOpen (U n) :=
    (isOpen_lt (continuous_abs.comp (((EuclideanSpace.proj 0).continuous.div_const _).sub
      continuous_const)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp ((EuclideanSpace.proj 1).continuous.div_const _))
        continuous_const)
  have hU_pos (n : ℕ) : 0 < volume (U n) :=
    (hU_open n).measure_pos volume ⟨toE₂Equiv (3 * sharpRad n, 0),
      by simp [U, toE₂Equiv_apply, (hr_pos n).ne']⟩
  have h_ex (n : ℕ) : ∃ z ∈ U n, u_tilde z = a n := by
    have h_inter : (U n ∩ {z | u_tilde z = u z}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub : U n ⊆ {z | u_tilde z ≠ u z} := fun z hz hzu ↦
        Set.eq_empty_iff_forall_notMem.1 hempty z ⟨hz, hzu⟩
      exact (hU_pos n).ne' (measure_mono_null hsub (ae_iff.1 hae))
    obtain ⟨z, hzU, hzu⟩ := h_inter
    refine ⟨z, hzU, hzu.trans ?_⟩
    have hzR : z ∈ sharpRect n := by
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · have := (abs_lt.1 hzU.1).1; nlinarith [hr_pos n, mul_div_cancel₀ (z 0) (hr_pos n).ne']
      · have := (abs_lt.1 hzU.1).2; nlinarith [hr_pos n, mul_div_cancel₀ (z 0) (hr_pos n).ne']
      · have := (abs_lt.1 hzU.2).1; have hp := sq_pos_of_pos (hr_pos n)
        nlinarith [mul_div_cancel₀ (z 1) hp.ne']
      · have := (abs_lt.1 hzU.2).2; have hp := sq_pos_of_pos (hr_pos n)
        nlinarith [mul_div_cancel₀ (z 1) hp.ne']
    have hη1 : η (z 0 / sharpRad n - 3) = 1 :=
      η.one_of_mem_closedBall (by
        simpa [η, sharpBump, mem_closedBall_zero_iff, Real.norm_eq_abs] using hzU.1.le)
    have hη2 : η (z 1 / (sharpRad n) ^ 2) = 1 := by
      refine η.one_of_mem_closedBall ?_
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      simpa [η, sharpBump] using hzU.2.le
    calc u z = ψ n z := tsum_eq_single n fun m hmn ↦ (hR_supp m fun hzm ↦
          Set.disjoint_left.1 (sharpRect_pairwise_disjoint hmn.symm) hzR hzm).1
      _ = a n := by simp [ψ, hη1, hη2]
  choose zₙ hzₙ_U hzₙ_eq using h_ex
  have hz_lim : Tendsto zₙ atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h_bnd (n : ℕ) : ‖zₙ n‖ ≤ 5 * sharpRad n := by
      have h0 : |zₙ n 0| ≤ 4 * sharpRad n := by
        have := abs_lt.1 (hzₙ_U n).1
        rw [abs_le]; constructor <;> nlinarith [hr_pos n, mul_div_cancel₀ (zₙ n 0) (hr_pos n).ne']
      have h1 : |zₙ n 1| ≤ sharpRad n := by
        have := abs_lt.1 (hzₙ_U n).2; have hp := sq_pos_of_pos (hr_pos n)
        have hsq : (sharpRad n) ^ 2 ≤ sharpRad n := by nlinarith [hr_pos n, hr_le_one n]
        rw [abs_le]; constructor <;> nlinarith [mul_div_cancel₀ (zₙ n 1) hp.ne']
      have hnorm : ‖zₙ n‖ ≤ |zₙ n 0| + |zₙ n 1| := by
        have hsq : ‖zₙ n‖ ^ 2 = (zₙ n 0) ^ 2 + (zₙ n 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (|zₙ n 0| + |zₙ n 1| - ‖zₙ n‖), norm_nonneg (zₙ n),
          abs_nonneg (zₙ n 0), abs_nonneg (zₙ n 1), sq_abs (zₙ n 0), sq_abs (zₙ n 1)]
      linarith
    exact squeeze_zero (fun n ↦ norm_nonneg _) h_bnd (by
      simpa [sharpRad] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_add_atTop_nat 2)).const_mul 5)
  have hu_lim : Tendsto (fun n ↦ u_tilde (zₙ n)) atTop (𝓝 (u_tilde 0)) :=
    (u_tilde.continuous.tendsto 0).comp hz_lim
  have ha_lim : Tendsto a atTop atTop := by
    have heq : a = fun n ↦ ((2 : ℝ) ^ α) ^ (n + 2) := by
      ext n; dsimp only [a, sharpRad]
      rw [← Real.rpow_natCast (1 / 2 : ℝ) (n + 2), ← Real.rpow_mul (by positivity),
        mul_comm ((n + 2 : ℕ) : ℝ) (-α), Real.rpow_mul (by positivity),
        one_div, Real.inv_rpow zero_le_two, Real.rpow_neg (by positivity), inv_inv,
        Real.rpow_natCast]
    rw [heq]
    exact (tendsto_pow_atTop_atTop_of_one_lt
      (Real.one_lt_rpow one_lt_two hα_pos)).comp (tendsto_add_atTop_nat 2)
  exact not_tendsto_atTop_of_tendsto_nhds hu_lim (by simpa [hzₙ_eq] using ha_lim)

end Witnesses

end TauCeti
