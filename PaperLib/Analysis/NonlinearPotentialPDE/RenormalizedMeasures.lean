/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedLimitData
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import PaperLib.MeasureTheory.Function.VitaliConvergence

/-!
# Limit Energy-Concentration Measures and Renormalized Equation

Constructs the limit energy-concentration measures `λ_k^±` via inside-transition ramps and the
Riesz–Markov–Kakutani theorem and establishes the exact limit renormalized equation.

## Main declarations

* `TauCeti.PDE.lamPos`, `TauCeti.PDE.lamNeg`, `TauCeti.PDE.lamNeg_def`: limit positive and
  negative energy-concentration measures at height `k > 0`.
* `TauCeti.PDE.isFiniteMeasure_lamPos`, `TauCeti.PDE.isPCapDiffuseOn_lamPos`,
  `TauCeti.PDE.lamPos_compl_eq_zero` (and `lamNeg` counterparts): finiteness, $p$-capacity
  diffuseness, and exact concentration on `{x ∈ Ω | u x = ±k}`.
* `TauCeti.PDE.renormLimit_eq`: exact limit renormalized equation at height `k > 0`.
-/

open MeasureTheory Filter Topology Set TopologicalSpace CompactlySupportedContinuousMap
open scoped ENNReal InnerProductSpace CompactlySupported

namespace TauCeti.PDE

open PaperLib.Analysis.NonlinearPotentialPDE PaperLib.MeasureTheory

section MeasuresSection

variable {N : ℕ}

/-! ### Section 1: Inside-Transition Ramps and Elementary Helpers -/

private lemma integrable_norm_rpow_of_memLp {r : ℝ} (hr : 0 < r)
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {v : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hv : MemLp v (ENNReal.ofReal r) (volume.restrict Ω)) :
    Integrable (fun x ↦ ‖v x‖ ^ r) (volume.restrict Ω) := by
  simpa [ENNReal.toReal_ofReal hr.le] using
    hv.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top

private lemma deriv_smoothTransition_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    deriv Real.smoothTransition t = 0 := by
  obtain ⟨_, _, h⟩ := exists_deriv_rampPos_bound
  have h1 := (rampPos_props zero_lt_one).2.2.2.2 (t + 1)
  have h0 := (h zero_lt_one (t + 1)).2.2.1 (by linarith)
  simp only [inv_one, one_mul, add_sub_cancel_right, div_one] at h1
  linarith

private lemma deriv_smoothTransition_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    deriv Real.smoothTransition t = 0 := by
  obtain ⟨_, _, h⟩ := exists_deriv_rampPos_bound
  have h1 := (rampPos_props zero_lt_one).2.2.2.2 (t + 1)
  have h0 := (h zero_lt_one (t + 1)).2.2.2 (by linarith)
  simp only [inv_one, one_mul, add_sub_cancel_right, div_one] at h1
  linarith

private noncomputable def innerRampPos (k δ t : ℝ) : ℝ :=
  Real.smoothTransition ((t - (k - δ)) / δ)

private noncomputable def posCutoff (k t : ℝ) : ℝ := Real.smoothTransition (2 * t / k)

private noncomputable def hPos (k δ t : ℝ) : ℝ := posCutoff k t * (1 - innerRampPos k δ t)

private noncomputable def innerPlateau (k δ t : ℝ) : ℝ :=
  1 - innerRampPos k δ t - innerRampPos k δ (-t)

private noncomputable def stepSeq (k : ℝ) (m : ℕ) : ℝ := k / (4 * ((m : ℝ) + 1))

private lemma stepSeq_pos {k : ℝ} (hk : 0 < k) (m : ℕ) : 0 < stepSeq k m := by
  dsimp only [stepSeq]; positivity

private lemma stepSeq_lt_half {k : ℝ} (hk : 0 < k) (m : ℕ) : stepSeq k m < k / 2 := by
  dsimp only [stepSeq]
  have hm : (2 : ℝ) < 4 * ((m : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  exact div_lt_div_of_pos_left hk (by positivity) hm

private lemma tendsto_stepSeq_zero (k : ℝ) : Tendsto (stepSeq k) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num))

private lemma innerRampPos_contDiff (k δ : ℝ) : ContDiff ℝ 1 (innerRampPos k δ) :=
  ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).of_le (by simp)).comp
    ((contDiff_id.sub contDiff_const).div_const δ)

private lemma innerRampPos_deriv {k δ : ℝ} (t : ℝ) :
    deriv (innerRampPos k δ) t = deriv Real.smoothTransition ((t - (k - δ)) / δ) / δ := by
  have hst : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  have h1 : HasDerivAt (fun s : ℝ ↦ (s - (k - δ)) / δ) (1 / δ) t :=
    ((hasDerivAt_id t).sub_const (k - δ)).div_const δ
  have h2 : HasDerivAt (innerRampPos k δ)
      (deriv Real.smoothTransition ((t - (k - δ)) / δ) * (1 / δ)) t :=
    ((hst.differentiable (by simp) _).hasDerivAt).comp t h1
  rw [h2.deriv]; ring

private lemma innerRampPos_zero_of_le {k δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ k - δ) :
    innerRampPos k δ t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)

private lemma innerRampPos_one_of_le {k δ t : ℝ} (hδ : 0 < δ) (ht : k ≤ t) :
    innerRampPos k δ t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div hδ).mpr (by linarith))

private lemma deriv_innerRampPos_nonneg {k δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    0 ≤ deriv (innerRampPos k δ) t := by
  rw [innerRampPos_deriv]; exact div_nonneg (deriv_smoothTransition_nonneg _) hδ.le

private lemma deriv_innerRampPos_zero_of_le {k δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ k - δ) :
    deriv (innerRampPos k δ) t = 0 := by
  rw [innerRampPos_deriv,
    deriv_smoothTransition_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le),
    zero_div]

private lemma deriv_innerRampPos_zero_of_ge {k δ t : ℝ} (hδ : 0 < δ) (ht : k ≤ t) :
    deriv (innerRampPos k δ) t = 0 := by
  rw [innerRampPos_deriv,
    deriv_smoothTransition_zero_of_one_le ((one_le_div hδ).mpr (by linarith)), zero_div]

private lemma posCutoff_contDiff (k : ℝ) : ContDiff ℝ 1 (posCutoff k) :=
  ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).of_le (by simp)).comp
    ((contDiff_const.mul contDiff_id).div_const k)

private lemma posCutoff_deriv {k : ℝ} (t : ℝ) :
    deriv (posCutoff k) t = deriv Real.smoothTransition (2 * t / k) * (2 / k) := by
  have hst : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s / k) (2 / k) t := by
    simpa [mul_one] using ((hasDerivAt_id t).const_mul (2 : ℝ)).div_const k
  exact (((hst.differentiable (by simp) _).hasDerivAt).comp t h1).deriv

private lemma posCutoff_range (k t : ℝ) : 0 ≤ posCutoff k t ∧ posCutoff k t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma posCutoff_zero_of_nonpos {k t : ℝ} (hk : 0 < k) (ht : t ≤ 0) :
    posCutoff k t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hk.le)

private lemma posCutoff_one_of_half_le {k t : ℝ} (hk : 0 < k) (ht : k / 2 ≤ t) :
    posCutoff k t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div hk).mpr (by linarith))

private lemma deriv_posCutoff_zero_of_half_le {k t : ℝ} (hk : 0 < k) (ht : k / 2 ≤ t) :
    deriv (posCutoff k) t = 0 := by
  rw [posCutoff_deriv, deriv_smoothTransition_zero_of_one_le ((one_le_div hk).mpr (by linarith)),
    zero_mul]

private lemma hPos_props {k δ : ℝ} (hk : 0 < k) (hδ : 0 < δ) (hδk : δ < k / 2) :
    ContDiff ℝ 1 (hPos k δ) ∧ (∀ t, 0 ≤ hPos k δ t ∧ hPos k δ t ≤ 1) ∧
    (∀ t, k ≤ |t| → hPos k δ t = 0) ∧
    (∀ t, deriv (hPos k δ) t = deriv (posCutoff k) t - deriv (innerRampPos k δ) t) := by
  have hcd : ContDiff ℝ 1 (hPos k δ) :=
    (posCutoff_contDiff k).mul (contDiff_const.sub (innerRampPos_contDiff k δ))
  have hrng : ∀ t, 0 ≤ hPos k δ t ∧ hPos k δ t ≤ 1 := fun t ↦ by
    have h1 := posCutoff_range k t
    have h2 : 0 ≤ 1 - innerRampPos k δ t ∧ 1 - innerRampPos k δ t ≤ 1 :=
      ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
        sub_le_self 1 (Real.smoothTransition.nonneg _)⟩
    exact ⟨mul_nonneg h1.1 h2.1, (mul_le_of_le_one_left h2.1 h1.2).trans h2.2⟩
  have hzero : ∀ t, k ≤ |t| → hPos k δ t = 0 := fun t ht ↦ by
    dsimp only [hPos]
    rcases le_abs.mp ht with h1 | h1
    · rw [innerRampPos_one_of_le hδ h1, sub_self, mul_zero]
    · rw [posCutoff_zero_of_nonpos hk (by linarith), zero_mul]
  have hder : ∀ t, deriv (hPos k δ) t = deriv (posCutoff k) t - deriv (innerRampPos k δ) t :=
    fun t ↦ by
      have hd1 := ((posCutoff_contDiff k).differentiable one_ne_zero t).hasDerivAt
      have hd2 := ((innerRampPos_contDiff k δ).differentiable one_ne_zero t).hasDerivAt
      have hmul := hd1.mul ((hasDerivAt_const t (1 : ℝ)).sub hd2)
      have hval : deriv (hPos k δ) t = deriv (posCutoff k) t * (1 - innerRampPos k δ t) +
          posCutoff k t * (0 - deriv (innerRampPos k δ) t) := hmul.deriv
      rw [hval]
      by_cases ht : t ≤ k - δ
      · rw [innerRampPos_zero_of_le hδ ht, deriv_innerRampPos_zero_of_le hδ ht]; ring
      · push Not at ht
        have hhalf : k / 2 ≤ t := by linarith
        rw [posCutoff_one_of_half_le hk hhalf, deriv_posCutoff_zero_of_half_le hk hhalf]; ring
  exact ⟨hcd, hrng, hzero, hder⟩

/-! ### Section 2: Limit Energy Functional `LPos` and Approximating Sequence `rampEnergy` -/

private noncomputable def LPos {p : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {μ₀Pos μ₀Neg : Measure (EuclideanSpace ℝ (Fin N))}
    (D : RenormLimit p Ω μ₀Pos μ₀Neg) (k : ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) : ℝ :=
  (∫ x in Ω, posCutoff k (symmTruncEReal k (D.u x)) *
      ⟪pLaplaceVec p (D.gradTrunc k x), gradPhi x⟫_ℝ ∂volume) +
    (∫ x in Ω, deriv (posCutoff k) (symmTruncEReal k (D.u x)) * φ x *
      ‖D.gradTrunc k x‖ ^ p ∂volume) -
    (∫ x in Ω, (if D.u x < (k : EReal) then
      posCutoff k (symmTruncEReal k (D.u x)) * φ x else 0) ∂μ₀Pos) +
    (∫ x in Ω, (if D.u x < (k : EReal) then
      posCutoff k (symmTruncEReal k (D.u x)) * φ x else 0) ∂μ₀Neg)

private noncomputable def rampEnergy {p : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {μ₀Pos μ₀Neg : Measure (EuclideanSpace ℝ (Fin N))}
    (D : RenormLimit p Ω μ₀Pos μ₀Neg) (k : ℝ) (m : ℕ)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  ∫ x in Ω, deriv (innerRampPos k (stepSeq k m)) (symmTruncEReal k (D.u x)) *
    f x * ‖D.gradTrunc k x‖ ^ p ∂volume

private lemma aestronglyMeasurable_of_hasWeakDirichletGrad_diffuse {p : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hφ : HasWeakDirichletGrad p Ω φ gradPhi)
    {ν : Measure (EuclideanSpace ℝ (Fin N))} (hνf : IsFiniteMeasure (ν.restrict Ω))
    (hνd : IsPCapDiffuseOn p Ω ν) : AEStronglyMeasurable φ (ν.restrict Ω) := by
  rcases hasWeakDirichletGrad_iff.mp hφ with ⟨_, _, _, _, φSeq, hφ_r, _, _, hφ_ae⟩
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (fun j ↦ (hφ_r j).1.continuous.aestronglyMeasurable) (hφ_ae ν hνf hνd)

private lemma rampEnergy_integrable_of_isOpen {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {μ₀Pos μ₀Neg : Measure (EuclideanSpace ℝ (Fin N))}
    (D : RenormLimit p Ω μ₀Pos μ₀Neg) {k : ℝ} (hk : 0 < k) (m : ℕ)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_m : AEStronglyMeasurable f (volume.restrict Ω))
    {Mf : ℝ} (hf_b : ∀ x ∈ Ω, |f x| ≤ Mf) :
    Integrable (fun x ↦ deriv (innerRampPos k (stepSeq k m)) (symmTruncEReal k (D.u x)) *
      f x * ‖D.gradTrunc k x‖ ^ p) (volume.restrict Ω) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hgt_int := integrable_norm_rpow_of_memLp hp0
    (hasWeakDirichletGrad_iff.mp (D.hasWeakDirichletGrad_trunc k hk)).2.2.1
  have hTr_m : Measurable (fun x ↦ symmTruncEReal k (D.u x)) :=
    (continuous_symmTruncEReal hk.le).measurable.comp D.meas_u
  obtain ⟨Cst, hCst_pos, hCst⟩ := exists_deriv_smTrans_bound
  have hCst_abs : ∀ t, |deriv Real.smoothTransition t| ≤ Cst := fun t ↦ by
    simpa only [Real.norm_eq_abs] using hCst t
  have hδm := stepSeq_pos hk m
  refine (hgt_int.const_mul ((Cst / stepSeq k m) * Mf)).mono'
    (((((innerRampPos_contDiff k (stepSeq k m)).continuous_deriv le_rfl).measurable.comp
      hTr_m).aestronglyMeasurable.mul hf_m).mul hgt_int.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hxΩ
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
  have hd : |deriv (innerRampPos k (stepSeq k m)) (symmTruncEReal k (D.u x))| ≤
      Cst / stepSeq k m := by
    rw [innerRampPos_deriv, abs_div, abs_of_pos hδm]
    exact div_le_div_of_nonneg_right (hCst_abs _) hδm.le
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hd (hf_b x hxΩ) (abs_nonneg _) (div_nonneg hCst_pos.le hδm.le)) (by positivity)

private lemma tendsto_rampEnergy_eq_LPos {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {μ₀Pos μ₀Neg : Measure (EuclideanSpace ℝ (Fin N))}
    (D : RenormLimit p Ω μ₀Pos μ₀Neg) {k : ℝ} (hk : 0 < k)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hφ : HasWeakDirichletGrad p Ω φ gradPhi) {Mφ : ℝ} (hMφ : 0 ≤ Mφ) (hφ_b : ∀ x, |φ x| ≤ Mφ) :
    Tendsto (fun m ↦ rampEnergy D k m φ) atTop (𝓝 (LPos D k φ gradPhi)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hgt_lp := (hasWeakDirichletGrad_iff.mp (D.hasWeakDirichletGrad_trunc k hk)).2.2.1
  have hgt_int := integrable_norm_rpow_of_memLp hp0 hgt_lp
  have hφ_lp := (hasWeakDirichletGrad_iff.mp hφ).2.1
  have hgφ_lp := (hasWeakDirichletGrad_iff.mp hφ).2.2.1
  have hfl_int : Integrable (fun x ↦ ⟪pLaplaceVec p (D.gradTrunc k x), gradPhi x⟫_ℝ)
      (volume.restrict Ω) :=
    (integrable_inner_of_memLp hp1 hgφ_lp (memLp_pLaplaceVec_of_memLp hp1 hgt_lp)).congr
      (Eventually.of_forall fun x ↦ real_inner_comm _ _)
  have hTr_m : Measurable (fun x ↦ symmTruncEReal k (D.u x)) :=
    (continuous_symmTruncEReal hk.le).measurable.comp D.meas_u
  obtain ⟨Cst, hCst_pos, hCst⟩ := exists_deriv_smTrans_bound
  have hCst_abs : ∀ t, |deriv Real.smoothTransition t| ≤ Cst := fun t ↦ by
    simpa only [Real.norm_eq_abs] using hCst t
  have hhPos_pt : ∀ x, Tendsto (fun m ↦ hPos k (stepSeq k m) (symmTruncEReal k (D.u x))) atTop
      (𝓝 (if D.u x < (k : EReal) then posCutoff k (symmTruncEReal k (D.u x)) else 0)) := fun x ↦ by
    by_cases hx : D.u x < (k : EReal)
    · simp only [hx, ↓reduceIte]
      have hlt : symmTruncEReal k (D.u x) < k := (symmTruncEReal_lt_iff hk (D.u x)).mpr hx
      have hev : ∀ᶠ m in atTop, stepSeq k m < k - symmTruncEReal k (D.u x) :=
        (tendsto_stepSeq_zero k).eventually (Iio_mem_nhds (sub_pos.mpr hlt))
      refine tendsto_const_nhds.congr' (hev.mono fun m hm ↦ ?_)
      dsimp only [hPos]
      rw [innerRampPos_zero_of_le (stepSeq_pos hk m) (by linarith), sub_zero, mul_one]
    · simp only [hx, ↓reduceIte]
      have hge : k ≤ symmTruncEReal k (D.u x) := by
        by_contra hlt; exact hx ((symmTruncEReal_lt_iff hk (D.u x)).mp (not_le.mp hlt))
      refine tendsto_const_nhds.congr fun m ↦ ?_
      dsimp only [hPos]
      rw [innerRampPos_one_of_le (stepSeq_pos hk m) hge, sub_self, mul_zero]
  have hPm := fun m ↦ hPos_props hk (stepSeq_pos hk m) (stepSeq_lt_half hk m)
  have hT1 : Tendsto (fun m ↦ ∫ x in Ω, hPos k (stepSeq k m) (symmTruncEReal k (D.u x)) *
        ⟪pLaplaceVec p (D.gradTrunc k x), gradPhi x⟫_ℝ ∂volume) atTop
      (𝓝 (∫ x in Ω, posCutoff k (symmTruncEReal k (D.u x)) *
        ⟪pLaplaceVec p (D.gradTrunc k x), gradPhi x⟫_ℝ ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖⟪pLaplaceVec p (D.gradTrunc k x), gradPhi x⟫_ℝ‖)
      (fun m ↦ ((hPm m).1.continuous.measurable.comp hTr_m).aestronglyMeasurable.mul
        hfl_int.aestronglyMeasurable)
      hfl_int.norm (fun m ↦ Eventually.of_forall fun x ↦ by
        have hr := (hPm m).2.1 (symmTruncEReal k (D.u x))
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hr.1, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) hr.2) ?_
    filter_upwards [D.gradTrunc_ae_strict k hk] with x hgt
    by_cases hx : D.u x < (k : EReal)
    · have ht := hhPos_pt x; simp only [hx, ↓reduceIte] at ht
      exact ht.mul_const _
    · have hnot : ¬(((-k : ℝ) : EReal) < D.u x ∧ D.u x < (k : EReal)) := fun h ↦ hx h.2
      have h0 : D.gradTrunc k x = 0 := by rw [hgt]; simp only [hnot, ↓reduceIte]
      simp only [h0, pLaplaceVec_zero, inner_zero_left, mul_zero]
      exact tendsto_const_nhds
  have hTμ : ∀ (ν : Measure (EuclideanSpace ℝ (Fin N))), IsFiniteMeasure (ν.restrict Ω) →
      IsPCapDiffuseOn p Ω ν →
      Tendsto (fun m ↦ ∫ x in Ω, hPos k (stepSeq k m) (symmTruncEReal k (D.u x)) * φ x ∂ν) atTop
        (𝓝 (∫ x in Ω, (if D.u x < (k : EReal) then
          posCutoff k (symmTruncEReal k (D.u x)) * φ x else 0) ∂ν)) := fun ν hνf hνd ↦ by
    have hφ_m := aestronglyMeasurable_of_hasWeakDirichletGrad_diffuse hφ hνf hνd
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Mφ)
      (fun m ↦ ((hPm m).1.continuous.measurable.comp hTr_m).aestronglyMeasurable.mul hφ_m)
      (integrable_const Mφ) (fun m ↦ Eventually.of_forall fun x ↦ by
        have hr := (hPm m).2.1 (symmTruncEReal k (D.u x))
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hr.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans (hφ_b x)) ?_
    refine Eventually.of_forall fun x ↦ ?_
    have ht := (hhPos_pt x).mul_const (φ x)
    by_cases hx : D.u x < (k : EReal) <;> simpa [hx] using ht
  have heq : ∀ m, rampEnergy D k m φ =
      (∫ x in Ω, hPos k (stepSeq k m) (symmTruncEReal k (D.u x)) *
          ⟪pLaplaceVec p (D.gradTrunc k x), gradPhi x⟫_ℝ ∂volume) +
        (∫ x in Ω, deriv (posCutoff k) (symmTruncEReal k (D.u x)) * φ x *
          ‖D.gradTrunc k x‖ ^ p ∂volume) -
        (∫ x in Ω, hPos k (stepSeq k m) (symmTruncEReal k (D.u x)) * φ x ∂μ₀Pos) +
        (∫ x in Ω, hPos k (stepSeq k m) (symmTruncEReal k (D.u x)) * φ x ∂μ₀Neg) := fun m ↦ by
    have hp_m := hPos_props hk (stepSeq_pos hk m) (stepSeq_lt_half hk m)
    have hreq := D.renorm_compact hk hp_m.1 hp_m.2.2.1 hφ hMφ hφ_b
    have hpc_int : Integrable (fun x ↦ deriv (posCutoff k) (symmTruncEReal k (D.u x)) * φ x *
        ‖D.gradTrunc k x‖ ^ p) (volume.restrict Ω) :=
      (hgt_int.const_mul (Cst * (2 / k) * Mφ)).mono'
        (((((posCutoff_contDiff k).continuous_deriv le_rfl).measurable.comp
          hTr_m).aestronglyMeasurable.mul hφ_lp.aestronglyMeasurable).mul
          hgt_int.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
          have hd : |deriv (posCutoff k) (symmTruncEReal k (D.u x))| ≤ Cst * (2 / k) := by
            rw [posCutoff_deriv, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 / k by positivity)]
            exact mul_le_mul_of_nonneg_right (hCst_abs _) (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hd (hφ_b x) (abs_nonneg _) (mul_nonneg hCst_pos.le (by positivity)))
            (by positivity))
    have hir_int := rampEnergy_integrable_of_isOpen hp1 hΩ D hk m hφ_lp.aestronglyMeasurable
      (fun x _ ↦ hφ_b x)
    have hsplit_der : (∫ x in Ω, deriv (hPos k (stepSeq k m)) (symmTruncEReal k (D.u x)) * φ x *
          ‖D.gradTrunc k x‖ ^ p ∂volume) =
        (∫ x in Ω, deriv (posCutoff k) (symmTruncEReal k (D.u x)) * φ x *
          ‖D.gradTrunc k x‖ ^ p ∂volume) - rampEnergy D k m φ := by
      dsimp only [rampEnergy]
      rw [← integral_sub hpc_int hir_int]
      refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by
        rw [hp_m.2.2.2]; ring
    linarith
  simp_rw [heq]
  exact ((hT1.add tendsto_const_nhds).sub
    (hTμ μ₀Pos D.finite_μ₀Pos D.diffuse_μ₀Pos)).add
    (hTμ μ₀Neg D.finite_μ₀Neg D.diffuse_μ₀Neg)

private lemma tendsto_LPos_of_approx {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {μ₀Pos μ₀Neg : Measure (EuclideanSpace ℝ (Fin N))}
    (D : RenormLimit p Ω μ₀Pos μ₀Neg) {k : ℝ} (hk : 0 < k)
    {ψSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {v : EuclideanSpace ℝ (Fin N) → ℝ}
    {gv : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hψ_m : ∀ j, AEStronglyMeasurable (ψSeq j) (volume.restrict Ω))
    (hψ_mP : ∀ j, AEStronglyMeasurable (ψSeq j) (μ₀Pos.restrict Ω))
    (hψ_mN : ∀ j, AEStronglyMeasurable (ψSeq j) (μ₀Neg.restrict Ω))
    {M : ℝ} (hM : 0 ≤ M) (hψ_b : ∀ j x, |ψSeq j x| ≤ M)
    (hg_lp : ∀ j, MemLp (gSeq j) (ENNReal.ofReal p) (volume.restrict Ω))
    (hgv_lp : MemLp gv (ENNReal.ofReal p) (volume.restrict Ω))
    (hg_conv : Tendsto (fun j ↦ eLpNorm (fun x ↦ gSeq j x - gv x)
      (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0))
    (hae_vol : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun j ↦ ψSeq j x) atTop (𝓝 (v x)))
    (hae_P : ∀ᵐ x ∂(μ₀Pos.restrict Ω), Tendsto (fun j ↦ ψSeq j x) atTop (𝓝 (v x)))
    (hae_N : ∀ᵐ x ∂(μ₀Neg.restrict Ω), Tendsto (fun j ↦ ψSeq j x) atTop (𝓝 (v x))) :
    Tendsto (fun j ↦ LPos D k (ψSeq j) (gSeq j)) atTop (𝓝 (LPos D k v gv)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hgt_lp := (hasWeakDirichletGrad_iff.mp (D.hasWeakDirichletGrad_trunc k hk)).2.2.1
  have hgt_int := integrable_norm_rpow_of_memLp hp0 hgt_lp
  have hTr_m : Measurable (fun x ↦ symmTruncEReal k (D.u x)) :=
    (continuous_symmTruncEReal hk.le).measurable.comp D.meas_u
  have hlt_m : MeasurableSet {x | D.u x < (k : EReal)} := measurableSet_lt D.meas_u measurable_const
  obtain ⟨Cst, hCst_pos, hCst⟩ := exists_deriv_smTrans_bound
  have hCst_abs : ∀ t, |deriv Real.smoothTransition t| ≤ Cst := fun t ↦ by
    simpa only [Real.norm_eq_abs] using hCst t
  have hpc_fl : MemLp (fun x ↦ posCutoff k (symmTruncEReal k (D.u x)) •
      pLaplaceVec p (D.gradTrunc k x)) (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) :=
    (memLp_pLaplaceVec_of_memLp hp1 hgt_lp).mono
      (((posCutoff_contDiff k).continuous.measurable.comp hTr_m).aestronglyMeasurable.smul
        (memLp_pLaplaceVec_of_memLp hp1 hgt_lp).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (posCutoff_range k _).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (posCutoff_range k _).2)
  have hT1 : Tendsto (fun j ↦ ∫ x in Ω, posCutoff k (symmTruncEReal k (D.u x)) *
        ⟪pLaplaceVec p (D.gradTrunc k x), gSeq j x⟫_ℝ ∂volume) atTop
      (𝓝 (∫ x in Ω, posCutoff k (symmTruncEReal k (D.u x)) *
        ⟪pLaplaceVec p (D.gradTrunc k x), gv x⟫_ℝ ∂volume)) := by
    have hdiff_tr : Tendsto (fun j ↦ (eLpNorm (fun x ↦ gSeq j x - gv x)
        (ENNReal.ofReal p) (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hg_conv
    have herr : Tendsto (fun j ↦ (∫ x in Ω, posCutoff k (symmTruncEReal k (D.u x)) *
          ⟪pLaplaceVec p (D.gradTrunc k x), gSeq j x⟫_ℝ ∂volume) -
        (∫ x in Ω, posCutoff k (symmTruncEReal k (D.u x)) *
          ⟪pLaplaceVec p (D.gradTrunc k x), gv x⟫_ℝ ∂volume)) atTop (𝓝 0) := by
      set C_fl : ℝ := (eLpNorm (fun x ↦ posCutoff k (symmTruncEReal k (D.u x)) •
          pLaplaceVec p (D.gradTrunc k x)) (ENNReal.ofReal (p / (p - 1)))
          (volume.restrict Ω)).toReal
      refine squeeze_zero_norm (fun j ↦ ?_) (by simpa using hdiff_tr.mul_const C_fl)
      have hi1 : Integrable (fun x ↦ posCutoff k (symmTruncEReal k (D.u x)) *
          ⟪pLaplaceVec p (D.gradTrunc k x), gSeq j x⟫_ℝ) (volume.restrict Ω) :=
        (integrable_inner_of_memLp hp1 (hg_lp j) hpc_fl).congr
          (Eventually.of_forall fun x ↦ by
            dsimp only; rw [real_inner_comm, inner_smul_left, RCLike.conj_to_real])
      have hi2 : Integrable (fun x ↦ posCutoff k (symmTruncEReal k (D.u x)) *
          ⟪pLaplaceVec p (D.gradTrunc k x), gv x⟫_ℝ) (volume.restrict Ω) :=
        (integrable_inner_of_memLp hp1 hgv_lp hpc_fl).congr
          (Eventually.of_forall fun x ↦ by
            dsimp only; rw [real_inner_comm, inner_smul_left, RCLike.conj_to_real])
      rw [← integral_sub hi1 hi2, Real.norm_eq_abs]
      have hrew : (∫ x in Ω, (posCutoff k (symmTruncEReal k (D.u x)) *
            ⟪pLaplaceVec p (D.gradTrunc k x), gSeq j x⟫_ℝ -
          posCutoff k (symmTruncEReal k (D.u x)) *
            ⟪pLaplaceVec p (D.gradTrunc k x), gv x⟫_ℝ) ∂volume) =
          ∫ x in Ω, ⟪gSeq j x - gv x, posCutoff k (symmTruncEReal k (D.u x)) •
            pLaplaceVec p (D.gradTrunc k x)⟫_ℝ ∂volume :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only
          rw [inner_smul_right, inner_sub_left, real_inner_comm (gSeq j x),
            real_inner_comm (gv x)]; ring)
      rw [hrew]
      have hsub_lp : MemLp (fun x ↦ gSeq j x - gv x) (ENNReal.ofReal p) (volume.restrict Ω) :=
        (hg_lp j).sub hgv_lp
      exact abs_integral_inner_le_eLpNorm_mul hp1 hsub_lp hpc_fl
    simpa using herr.add_const (∫ x in Ω, posCutoff k (symmTruncEReal k (D.u x)) *
      ⟪pLaplaceVec p (D.gradTrunc k x), gv x⟫_ℝ ∂volume)
  have hT2 : Tendsto (fun j ↦ ∫ x in Ω, deriv (posCutoff k) (symmTruncEReal k (D.u x)) *
        ψSeq j x * ‖D.gradTrunc k x‖ ^ p ∂volume) atTop
      (𝓝 (∫ x in Ω, deriv (posCutoff k) (symmTruncEReal k (D.u x)) *
        v x * ‖D.gradTrunc k x‖ ^ p ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ (Cst * (2 / k) * M) * ‖D.gradTrunc k x‖ ^ p)
      (fun j ↦ ((((posCutoff_contDiff k).continuous_deriv le_rfl).measurable.comp
        hTr_m).aestronglyMeasurable.mul (hψ_m j)).mul hgt_int.aestronglyMeasurable)
      (hgt_int.const_mul _) (fun j ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
        have hd : |deriv (posCutoff k) (symmTruncEReal k (D.u x))| ≤ Cst * (2 / k) := by
          rw [posCutoff_deriv, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 / k by positivity)]
          exact mul_le_mul_of_nonneg_right (hCst_abs _) (by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hd (hψ_b j x) (abs_nonneg _) (mul_nonneg hCst_pos.le (by positivity)))
          (by positivity)) ?_
    filter_upwards [hae_vol] with x hx
    exact (hx.const_mul _).mul_const _
  have hTμ : ∀ (ν : Measure (EuclideanSpace ℝ (Fin N))), IsFiniteMeasure (ν.restrict Ω) →
      (∀ j, AEStronglyMeasurable (ψSeq j) (ν.restrict Ω)) →
      (∀ᵐ x ∂(ν.restrict Ω), Tendsto (fun j ↦ ψSeq j x) atTop (𝓝 (v x))) →
      Tendsto (fun j ↦ ∫ x in Ω, (if D.u x < (k : EReal) then
        posCutoff k (symmTruncEReal k (D.u x)) * ψSeq j x else 0) ∂ν) atTop
      (𝓝 (∫ x in Ω, (if D.u x < (k : EReal) then
        posCutoff k (symmTruncEReal k (D.u x)) * v x else 0) ∂ν)) :=
    fun ν _ hmj haej ↦ by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
        (fun j ↦ ((((posCutoff_contDiff k).continuous.measurable.comp
          hTr_m).aestronglyMeasurable.mul (hmj j)).indicator hlt_m).congr
          (Eventually.of_forall fun x ↦ by by_cases hx : D.u x < (k : EReal) <;>
            simp [indicator, hx]))
        (integrable_const M) (fun j ↦ Eventually.of_forall fun x ↦ by
          by_cases hx : D.u x < (k : EReal)
          · simp only [hx, ↓reduceIte, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (posCutoff_range k _).1]
            exact (mul_le_of_le_one_left (abs_nonneg _) (posCutoff_range k _).2).trans (hψ_b j x)
          · simp [hx, hM]) ?_
      filter_upwards [haej] with x hx
      by_cases hlt : D.u x < (k : EReal)
      · simp only [hlt, ↓reduceIte]; exact hx.const_mul _
      · simp only [hlt, ↓reduceIte]; exact tendsto_const_nhds
  exact ((hT1.add hT2).sub (hTμ μ₀Pos D.finite_μ₀Pos hψ_mP hae_P)).add
    (hTμ μ₀Neg D.finite_μ₀Neg hψ_mN hae_N)

private lemma exists_rampEnergy_tendsto_contDiff {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {μ₀Pos μ₀Neg : Measure (EuclideanSpace ℝ (Fin N))}
    (D : RenormLimit p Ω μ₀Pos μ₀Neg) {k : ℝ} (hk : 0 < k)
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
    {Bψ Gψ : ℝ} (hBψ : 0 ≤ Bψ) (hGψ : 0 ≤ Gψ)
    (hψ_b : ∀ x, |ψ x| ≤ Bψ) (hψ_g : ∀ x, ‖gradient ψ x‖ ≤ Gψ) :
    ∃ L : ℝ, Tendsto (fun m ↦ rampEnergy D k m ψ) atTop (𝓝 L) := by
  obtain ⟨Cst, hCst_pos, hCst⟩ := exists_deriv_smTrans_bound
  have hCst_abs : ∀ t, |deriv Real.smoothTransition t| ≤ Cst := fun t ↦ by
    simpa only [Real.norm_eq_abs] using hCst t
  have hw0 : HasWeakDirichletGrad p Ω (fun x ↦ posCutoff k (symmTruncEReal k (D.u x)))
      (Ω.indicator fun x ↦ deriv (posCutoff k) (symmTruncEReal k (D.u x)) • D.gradTrunc k x) :=
    (D.hasWeakDirichletGrad_trunc k hk).comp_contDiff_zero hp1 hΩ (posCutoff_contDiff k)
      (posCutoff_zero_of_nonpos hk le_rfl)
      (mul_nonneg hCst_pos.le (show (0 : ℝ) ≤ 2 / k by positivity)) (fun t ↦ by
        rw [posCutoff_deriv, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 / k by positivity)]
        exact mul_le_mul_of_nonneg_right (hCst_abs _) (show (0 : ℝ) ≤ 2 / k by positivity))
  have hmul := hw0.mul_contDiff_bounded hp1 hΩ hψ_cd hBψ hGψ hψ_b hψ_g
  have ht := tendsto_rampEnergy_eq_LPos hp1 hΩ D hk hmul hBψ (fun x ↦ by
    rw [abs_mul, abs_of_nonneg (posCutoff_range k _).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (posCutoff_range k _).2).trans (hψ_b x))
  refine ⟨_, ht.congr fun m ↦ ?_⟩
  dsimp only [rampEnergy]
  refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
  by_cases hle : symmTruncEReal k (D.u x) ≤ k - stepSeq k m
  · rw [deriv_innerRampPos_zero_of_le (stepSeq_pos hk m) hle]; ring
  · push Not at hle
    have hhalf : k / 2 ≤ symmTruncEReal k (D.u x) := by linarith [stepSeq_lt_half hk m]
    rw [posCutoff_one_of_half_le hk hhalf, one_mul]

private lemma exists_rampEnergy_tendsto_continuous {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀Pos μ₀Neg : Measure (EuclideanSpace ℝ (Fin N))}
    (D : RenormLimit p Ω μ₀Pos μ₀Neg) {k : ℝ} (hk : 0 < k)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : Continuous f) :
    ∃ L : ℝ, Tendsto (fun m ↦ rampEnergy D k m f) atTop (𝓝 L) := by
  obtain ⟨C1, hC1_tend⟩ := exists_rampEnergy_tendsto_contDiff hp1 hΩ D hk
    (ψ := fun _ ↦ (1 : ℝ)) contDiff_const zero_le_one le_rfl (fun _ ↦ by norm_num) (fun x ↦ by
      have hg0 : gradient (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ)) x = 0 := by simp [gradient]
      simp only [hg0, norm_zero, le_rfl])
  have hC1_nn : 0 ≤ C1 := ge_of_tendsto' hC1_tend fun m ↦
    setIntegral_nonneg hΩ.measurableSet fun x _ ↦
      mul_nonneg (mul_nonneg (deriv_innerRampPos_nonneg (stepSeq_pos hk m) _) zero_le_one)
        (Real.rpow_nonneg (norm_nonneg _) p)
  set M1 : ℝ := C1 + 1
  have hM1_pos : 0 < M1 := by positivity
  have hK : IsCompact (closure Ω) := hΩb.isCompact_closure
  obtain ⟨Mf0, hMf0⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  set Mf := max Mf0 0
  have hf_b : ∀ x ∈ Ω, |f x| ≤ Mf := fun x hxΩ ↦ by
    have hb : |f x| ≤ Mf0 := by simpa only [Real.norm_eq_abs] using hMf0 x (subset_closure hxΩ)
    exact hb.trans (le_max_left _ _)
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
  have hη : 0 < ε / (3 * M1) := by positivity
  obtain ⟨g, hg_cd, hg_cs, hg_near⟩ :=
    exists_contDiff_compactSupport_approx_on_isCompact hK hf hη
  obtain ⟨Bg, Gg, hBg, hGg, hg_b, hg_g⟩ :=
    exists_val_and_grad_bound_of_hasCompactSupport hg_cd hg_cs
  obtain ⟨Lg, hLg_tend⟩ := exists_rampEnergy_tendsto_contDiff hp1 hΩ D hk hg_cd hBg hGg hg_b hg_g
  have hev1 : ∀ᶠ m in atTop, rampEnergy D k m (fun _ ↦ 1) < M1 :=
    hC1_tend.eventually (Iio_mem_nhds (by linarith : C1 < M1))
  have hevg : ∀ᶠ m in atTop, |rampEnergy D k m g - Lg| < ε / 6 :=
    (hLg_tend.eventually (Metric.ball_mem_nhds Lg (by positivity : (0 : ℝ) < ε / 6))).mono
      fun m hm ↦ by simpa only [Metric.mem_ball, Real.dist_eq] using hm
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hev1.and hevg)
  refine ⟨N0, fun m hm n hn ↦ ?_⟩
  have hdiff : ∀ j, N0 ≤ j → |rampEnergy D k j f - rampEnergy D k j g| ≤ ε / 3 := fun j hj ↦ by
    have hfi := rampEnergy_integrable_of_isOpen hp1 hΩ D hk j hf.aestronglyMeasurable hf_b
    have hgi := rampEnergy_integrable_of_isOpen hp1 hΩ D hk j hg_cd.continuous.aestronglyMeasurable
      (fun x _ ↦ hg_b x)
    have h1i := rampEnergy_integrable_of_isOpen hp1 hΩ D hk j (f := fun _ ↦ (1 : ℝ))
      continuous_const.aestronglyMeasurable (Mf := 1) (fun _ _ ↦ by norm_num)
    dsimp only [rampEnergy]
    rw [← integral_sub hfi hgi]
    have hle1 : |∫ x in Ω, (deriv (innerRampPos k (stepSeq k j)) (symmTruncEReal k (D.u x)) *
          f x * ‖D.gradTrunc k x‖ ^ p -
        deriv (innerRampPos k (stepSeq k j)) (symmTruncEReal k (D.u x)) *
          g x * ‖D.gradTrunc k x‖ ^ p) ∂volume| ≤
        ∫ x in Ω, (ε / (3 * M1)) * (deriv (innerRampPos k (stepSeq k j))
          (symmTruncEReal k (D.u x)) * 1 * ‖D.gradTrunc k x‖ ^ p) ∂volume := by
      have hni : |∫ x in Ω, (deriv (innerRampPos k (stepSeq k j)) (symmTruncEReal k (D.u x)) *
            f x * ‖D.gradTrunc k x‖ ^ p -
          deriv (innerRampPos k (stepSeq k j)) (symmTruncEReal k (D.u x)) *
            g x * ‖D.gradTrunc k x‖ ^ p) ∂volume| ≤
          ∫ x in Ω, ‖deriv (innerRampPos k (stepSeq k j)) (symmTruncEReal k (D.u x)) *
            f x * ‖D.gradTrunc k x‖ ^ p -
          deriv (innerRampPos k (stepSeq k j)) (symmTruncEReal k (D.u x)) *
            g x * ‖D.gradTrunc k x‖ ^ p‖ ∂volume := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      refine hni.trans (setIntegral_mono_on (hfi.sub hgi).norm (h1i.const_mul _)
        hΩ.measurableSet fun x hxΩ ↦ ?_)
      have hfac : deriv (innerRampPos k (stepSeq k j)) (symmTruncEReal k (D.u x)) *
            f x * ‖D.gradTrunc k x‖ ^ p -
          deriv (innerRampPos k (stepSeq k j)) (symmTruncEReal k (D.u x)) *
            g x * ‖D.gradTrunc k x‖ ^ p =
          (f x - g x) * (deriv (innerRampPos k (stepSeq k j)) (symmTruncEReal k (D.u x)) *
            1 * ‖D.gradTrunc k x‖ ^ p) := by ring
      have hnn : 0 ≤ deriv (innerRampPos k (stepSeq k j)) (symmTruncEReal k (D.u x)) *
          1 * ‖D.gradTrunc k x‖ ^ p :=
        mul_nonneg (mul_nonneg (deriv_innerRampPos_nonneg (stepSeq_pos hk j) _) zero_le_one)
          (Real.rpow_nonneg (norm_nonneg _) p)
      rw [Real.norm_eq_abs, hfac, abs_mul, abs_of_nonneg hnn]
      have hfg : |f x - g x| ≤ ε / (3 * M1) := by
        rw [abs_sub_comm]; exact (hg_near x (subset_closure hxΩ)).le
      exact mul_le_mul_of_nonneg_right hfg hnn
    rw [integral_const_mul] at hle1
    have hle2 : (ε / (3 * M1)) * rampEnergy D k j (fun _ ↦ 1) ≤ (ε / (3 * M1)) * M1 :=
      mul_le_mul_of_nonneg_left (hN0 j hj).1.le hη.le
    have heq : (ε / (3 * M1)) * M1 = ε / 3 := by field_simp
    exact hle1.trans (hle2.trans_eq heq)
  rw [Real.dist_eq]
  have h1 := hdiff m hm
  have h2 := hdiff n hn
  have h3 := (hN0 m hm).2
  have h4 := (hN0 n hn).2
  have htri : |rampEnergy D k m f - rampEnergy D k n f| ≤
      |rampEnergy D k m f - rampEnergy D k m g| +
      |rampEnergy D k m g - Lg| + |Lg - rampEnergy D k n g| +
      |rampEnergy D k n g - rampEnergy D k n f| := by
    have := abs_sub_le (rampEnergy D k m f) (rampEnergy D k m g) (rampEnergy D k n f)
    have := abs_sub_le (rampEnergy D k m g) Lg (rampEnergy D k n f)
    have := abs_sub_le Lg (rampEnergy D k n g) (rampEnergy D k n f)
    linarith
  rw [abs_sub_comm Lg (rampEnergy D k n g), abs_sub_comm (rampEnergy D k n g) (rampEnergy D k n f)]
    at htri
  linarith

/-! ### Section 3: Riesz Construction of `lamPos` and `lamNeg` -/

private noncomputable def lamPosVal {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀Pos μ₀Neg : Measure (EuclideanSpace ℝ (Fin N))}
    (D : RenormLimit p Ω μ₀Pos μ₀Neg) {k : ℝ} (hk : 0 < k)
    (f : C_c(EuclideanSpace ℝ (Fin N), ℝ)) : ℝ :=
  Classical.choose (exists_rampEnergy_tendsto_continuous hp1 hΩ hΩb D hk f.continuous)

private lemma tendsto_rampEnergy_lamPosVal {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀Pos μ₀Neg : Measure (EuclideanSpace ℝ (Fin N))}
    (D : RenormLimit p Ω μ₀Pos μ₀Neg) {k : ℝ} (hk : 0 < k)
    (f : C_c(EuclideanSpace ℝ (Fin N), ℝ)) :
    Tendsto (fun m ↦ rampEnergy D k m f) atTop (𝓝 (lamPosVal hp1 hΩ hΩb D hk f)) :=
  Classical.choose_spec (exists_rampEnergy_tendsto_continuous hp1 hΩ hΩb D hk f.continuous)

private noncomputable def lamPosFunctional {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀Pos μ₀Neg : Measure (EuclideanSpace ℝ (Fin N))}
    (D : RenormLimit p Ω μ₀Pos μ₀Neg) {k : ℝ} (hk : 0 < k) :
    C_c(EuclideanSpace ℝ (Fin N), ℝ) →ₚ[ℝ] ℝ where
  toFun := lamPosVal hp1 hΩ hΩb D hk
  map_add' f g := by
    obtain ⟨Mf0, hMf0⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
    obtain ⟨Mg0, hMg0⟩ := g.hasCompactSupport.exists_bound_of_continuous g.continuous
    have hfb : ∀ x ∈ Ω, |f x| ≤ max Mf0 0 := fun x _ ↦
      (show |f x| ≤ Mf0 by simpa only [Real.norm_eq_abs] using hMf0 x).trans (le_max_left _ _)
    have hgb : ∀ x ∈ Ω, |g x| ≤ max Mg0 0 := fun x _ ↦
      (show |g x| ≤ Mg0 by simpa only [Real.norm_eq_abs] using hMg0 x).trans (le_max_left _ _)
    have hadd (m : ℕ) : rampEnergy D k m (f + g) = rampEnergy D k m f + rampEnergy D k m g := by
      have hfi := rampEnergy_integrable_of_isOpen hp1 hΩ D hk m (f := fun x ↦ f x)
        f.continuous.aestronglyMeasurable hfb
      have hgi := rampEnergy_integrable_of_isOpen hp1 hΩ D hk m (f := fun x ↦ g x)
        g.continuous.aestronglyMeasurable hgb
      dsimp only [rampEnergy]
      rw [← integral_add hfi hgi]
      refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by
        simp only [Pi.add_apply]; ring
    exact tendsto_nhds_unique (tendsto_rampEnergy_lamPosVal hp1 hΩ hΩb D hk (f + g))
      (((tendsto_rampEnergy_lamPosVal hp1 hΩ hΩb D hk f).add
        (tendsto_rampEnergy_lamPosVal hp1 hΩ hΩb D hk g)).congr fun m ↦ (hadd m).symm)
  map_smul' c f := by
    have hsm : ∀ m, rampEnergy D k m (c • f) = c * rampEnergy D k m f := fun m ↦ by
      dsimp only [rampEnergy]
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]; ring
    exact tendsto_nhds_unique (tendsto_rampEnergy_lamPosVal hp1 hΩ hΩb D hk (c • f))
      (((tendsto_rampEnergy_lamPosVal hp1 hΩ hΩb D hk f).const_mul c).congr fun m ↦ (hsm m).symm)
  monotone' f g hfg := by
    obtain ⟨Mf0, hMf0⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
    obtain ⟨Mg0, hMg0⟩ := g.hasCompactSupport.exists_bound_of_continuous g.continuous
    have hfb : ∀ x ∈ Ω, |f x| ≤ max Mf0 0 := fun x _ ↦
      (show |f x| ≤ Mf0 by simpa only [Real.norm_eq_abs] using hMf0 x).trans (le_max_left _ _)
    have hgb : ∀ x ∈ Ω, |g x| ≤ max Mg0 0 := fun x _ ↦
      (show |g x| ≤ Mg0 by simpa only [Real.norm_eq_abs] using hMg0 x).trans (le_max_left _ _)
    refine le_of_tendsto_of_tendsto
      (tendsto_rampEnergy_lamPosVal hp1 hΩ hΩb D hk f)
      (tendsto_rampEnergy_lamPosVal hp1 hΩ hΩb D hk g)
      (Eventually.of_forall fun m ↦ ?_)
    have hfi := rampEnergy_integrable_of_isOpen hp1 hΩ D hk m (f := fun x ↦ f x)
      f.continuous.aestronglyMeasurable hfb
    have hgi := rampEnergy_integrable_of_isOpen hp1 hΩ D hk m (f := fun x ↦ g x)
      g.continuous.aestronglyMeasurable hgb
    exact setIntegral_mono_on hfi hgi hΩ.measurableSet fun x _ ↦
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hfg x) (deriv_innerRampPos_nonneg (stepSeq_pos hk m) _))
        (Real.rpow_nonneg (norm_nonneg _) p)

/-- Limit positive energy-concentration measure `λ_k^+` at height `k` constructed via
Riesz–Markov–Kakutani (`RealRMK.rieszMeasure`) for `k > 0` and `0` for `k ≤ 0`. -/
public noncomputable def lamPos {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀Pos μ₀Neg : Measure (EuclideanSpace ℝ (Fin N))}
    (D : RenormLimit p Ω μ₀Pos μ₀Neg) (k : ℝ) :
    Measure (EuclideanSpace ℝ (Fin N)) :=
  if hk : 0 < k then RealRMK.rieszMeasure (lamPosFunctional hp1 hΩ hΩb D hk) else 0

/-- Limit negative energy-concentration measure `λ_k^-` defined by sign-reversal symmetry. -/
@[expose] public noncomputable def lamNeg {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀Pos μ₀Neg : Measure (EuclideanSpace ℝ (Fin N))}
    (D : RenormLimit p Ω μ₀Pos μ₀Neg) (k : ℝ) :
    Measure (EuclideanSpace ℝ (Fin N)) :=
  lamPos hp1 hΩ hΩb (D.neg hp1 hΩ) k

/-- Definitional unfolding of `lamNeg` as `lamPos` evaluated on `D.neg hp1 hΩ`. -/
public theorem lamNeg_def {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀Pos μ₀Neg : Measure (EuclideanSpace ℝ (Fin N))}
    (D : RenormLimit p Ω μ₀Pos μ₀Neg) (k : ℝ) :
    lamNeg hp1 hΩ hΩb D k = lamPos hp1 hΩ hΩb (D.neg hp1 hΩ) k := rfl

private lemma lamPosFunctional_eq_LPos_of_compact {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀Pos μ₀Neg : Measure (EuclideanSpace ℝ (Fin N))}
    (D : RenormLimit p Ω μ₀Pos μ₀Neg) {k : ℝ} (hk : 0 < k)
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
    (hψ_cs : HasCompactSupport ψ) (hψ_ts : tsupport ψ ⊆ Ω) :
    lamPosFunctional hp1 hΩ hΩb D hk ⟨⟨ψ, hψ_cd.continuous⟩, hψ_cs⟩ =
      LPos D k ψ (gradient ψ) := by
  obtain ⟨Bψ, _, hBψ, _, hψ_b, _⟩ := exists_val_and_grad_bound_of_hasCompactSupport hψ_cd hψ_cs
  have hψ_hw := hasWeakDirichletGrad_of_contDiff_one hp1 hψ_cd hψ_cs hψ_ts
  exact tendsto_nhds_unique
    (tendsto_rampEnergy_lamPosVal hp1 hΩ hΩb D hk ⟨⟨ψ, hψ_cd.continuous⟩, hψ_cs⟩)
    (tendsto_rampEnergy_eq_LPos hp1 hΩ D hk hψ_hw hBψ hψ_b)

private lemma lamPos_total_and_compl {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀Pos μ₀Neg : Measure (EuclideanSpace ℝ (Fin N))}
    (D : RenormLimit p Ω μ₀Pos μ₀Neg) {k : ℝ} (hk : 0 < k) :
    IsFiniteMeasure (lamPos hp1 hΩ hΩb D k) ∧
      (lamPos hp1 hΩ hΩb D k) Ωᶜ = 0 := by
  have hlam : lamPos hp1 hΩ hΩb D k = RealRMK.rieszMeasure (lamPosFunctional hp1 hΩ hΩb D hk) := by
    simp only [lamPos, hk, ↓reduceDIte]
  rw [hlam]
  let Λ := lamPosFunctional hp1 hΩ hΩb D hk
  have : (RealRMK.rieszMeasure Λ).Regular := RealRMK.regular_rieszMeasure Λ
  obtain ⟨Cst, hCst_pos, hCst⟩ := exists_deriv_smTrans_bound
  have hCst_abs : ∀ t, |deriv Real.smoothTransition t| ≤ Cst := fun t ↦ by
    simpa only [Real.norm_eq_abs] using hCst t
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hpE_pos : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hpE_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp1.le
  let w0 : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ posCutoff k (symmTruncEReal k (D.u x))
  let gw0 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    Ω.indicator fun x ↦ deriv (posCutoff k) (symmTruncEReal k (D.u x)) • D.gradTrunc k x
  have hw0 : HasWeakDirichletGrad p Ω w0 gw0 :=
    (D.hasWeakDirichletGrad_trunc k hk).comp_contDiff_zero hp1 hΩ (posCutoff_contDiff k)
      (posCutoff_zero_of_nonpos hk le_rfl)
      (mul_nonneg hCst_pos.le (show (0 : ℝ) ≤ 2 / k by positivity)) (fun t ↦ by
        rw [posCutoff_deriv, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 / k by positivity)]
        exact mul_le_mul_of_nonneg_right (hCst_abs _) (show (0 : ℝ) ≤ 2 / k by positivity))
  set Ck : ℝ := LPos D k w0 gw0
  have h1_tend : Tendsto (fun m ↦ rampEnergy D k m (fun _ ↦ 1)) atTop (𝓝 Ck) := by
    have ht := tendsto_rampEnergy_eq_LPos hp1 hΩ D hk hw0 zero_le_one (fun x ↦ by
      rw [abs_of_nonneg (posCutoff_range k _).1]; exact (posCutoff_range k _).2)
    refine ht.congr fun m ↦ ?_
    dsimp only [rampEnergy, w0]
    refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
    by_cases hle : symmTruncEReal k (D.u x) ≤ k - stepSeq k m
    · rw [deriv_innerRampPos_zero_of_le (stepSeq_pos hk m) hle]; ring
    · push Not at hle
      have hhalf : k / 2 ≤ symmTruncEReal k (D.u x) := by linarith [stepSeq_lt_half hk m]
      rw [posCutoff_one_of_half_le hk hhalf]
  have huniv_le : RealRMK.rieszMeasure Λ univ ≤ ENNReal.ofReal Ck := by
    rw [isOpen_univ.measure_eq_iSup_isCompact (RealRMK.rieszMeasure Λ)]
    refine iSup_le fun K ↦ iSup_le fun _ ↦ iSup_le fun hK ↦ ?_
    obtain ⟨χ, hχ_cd, hχ_cs, _, hχ_rng, hχ_K⟩ :=
      exists_smoothUrysohn_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ K)
    let χ_cc : C_c(EuclideanSpace ℝ (Fin N), ℝ) := ⟨⟨χ, hχ_cd.continuous⟩, hχ_cs⟩
    have hΛ_le : Λ χ_cc ≤ Ck := by
      refine le_of_tendsto_of_tendsto (tendsto_rampEnergy_lamPosVal hp1 hΩ hΩb D hk χ_cc) h1_tend
        (Eventually.of_forall fun m ↦ ?_)
      have hi1 := rampEnergy_integrable_of_isOpen hp1 hΩ D hk m (f := χ)
        hχ_cd.continuous.aestronglyMeasurable
        (fun x _ ↦ by rw [abs_of_nonneg (hχ_rng x).1]; exact (hχ_rng x).2)
      have hi2 := rampEnergy_integrable_of_isOpen hp1 hΩ D hk m (f := fun _ ↦ (1 : ℝ))
        continuous_const.aestronglyMeasurable (Mf := 1) (fun _ _ ↦ by norm_num)
      exact setIntegral_mono_on hi1 hi2 hΩ.measurableSet fun x _ ↦
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hχ_rng x).2 (deriv_innerRampPos_nonneg (stepSeq_pos hk m) _))
          (Real.rpow_nonneg (norm_nonneg _) p)
    exact (RealRMK.rieszMeasure_le_of_eq_one Λ (fun x ↦ (hχ_rng x).1) hK hχ_K).trans
      (ENNReal.ofReal_le_ofReal hΛ_le)
  have hΩ_ge : ENNReal.ofReal Ck ≤ RealRMK.rieszMeasure Λ Ω := by
    rcases hasWeakDirichletGrad_iff.mp hw0 with
      ⟨_, hw0_lp, hgw0_lp, _, φSeq, hφ_r, hφ_v, hφ_g, hφ_ae⟩
    obtain ⟨idx, hidx_mono, hidx_ae⟩ :=
      (tendstoInMeasure_of_tendsto_eLpNorm hpE_pos hφ_v).exists_seq_tendsto_ae
    have hst : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
    let ρ : ℝ → ℝ := fun t ↦ Real.smoothTransition (2 * t - 1)
    have hρ_cd : ContDiff ℝ 1 ρ :=
      (hst.of_le (by simp)).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
    have hρ_0 : ρ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have hρ_1 : ρ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have hρ_rng : ∀ t, 0 ≤ ρ t ∧ ρ t ≤ 1 := fun t ↦
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hρ_der : ∀ t, deriv ρ t = deriv Real.smoothTransition (2 * t - 1) * 2 := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s - 1) 2 t := by
        simpa [mul_one] using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const 1
      exact (((hst.differentiable (by simp) _).hasDerivAt).comp t h1).deriv
    have hρ_db : ∀ t, |deriv ρ t| ≤ Cst * 2 := fun t ↦ by
      rw [hρ_der, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_right (hCst_abs _) (by norm_num)
    let ψ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun j x ↦ ρ (φSeq (idx j) x)
    have hψ_reg : ∀ j, ContDiff ℝ 1 (ψ j) ∧ HasCompactSupport (ψ j) ∧ tsupport (ψ j) ⊆ Ω :=
      fun j ↦ ⟨hρ_cd.comp (hφ_r (idx j)).1, (hφ_r (idx j)).2.1.comp_left hρ_0,
        (tsupport_comp_subset hρ_0 (φSeq (idx j))).trans (hφ_r (idx j)).2.2⟩
    let v0 : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ρ (w0 x)
    let gv0 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
      Ω.indicator fun x ↦ deriv ρ (w0 x) • gw0 x
    have hv0_hw : HasWeakDirichletGrad p Ω v0 gv0 :=
      hw0.comp_contDiff_zero hp1 hΩ hρ_cd hρ_0 (mul_nonneg hCst_pos.le (by norm_num)) hρ_db
    have hgv0_lp := (hasWeakDirichletGrad_iff.mp hv0_hw).2.2.1
    have hL_v0 : LPos D k v0 gv0 = Ck := by
      have ht1 := tendsto_rampEnergy_eq_LPos hp1 hΩ D hk hv0_hw zero_le_one (fun x ↦ by
        rw [abs_of_nonneg (hρ_rng _).1]; exact (hρ_rng _).2)
      refine tendsto_nhds_unique ht1 (h1_tend.congr fun m ↦ ?_)
      dsimp only [rampEnergy, v0, w0]
      refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
      by_cases hle : symmTruncEReal k (D.u x) ≤ k - stepSeq k m
      · rw [deriv_innerRampPos_zero_of_le (stepSeq_pos hk m) hle]; ring
      · push Not at hle
        have hhalf : k / 2 ≤ symmTruncEReal k (D.u x) := by linarith [stepSeq_lt_half hk m]
        rw [posCutoff_one_of_half_le hk hhalf, hρ_1]
    have hgrad_conv : Tendsto (fun j ↦ eLpNorm (fun x ↦ gradient (ψ j) x - gv0 x)
        (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun j ↦ eLpNorm (fun x ↦ deriv ρ (φSeq (idx j) x) •
          (gradient (φSeq (idx j)) x - gw0 x)) (ENNReal.ofReal p) (volume.restrict Ω))
          atTop (𝓝 0) := by
        have hmul0 : Tendsto (fun j ↦ ENNReal.ofReal (Cst * 2) *
            eLpNorm (fun x ↦ gradient (φSeq (idx j)) x - gw0 x)
              (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) := by
          simpa only [Function.comp_def, mul_zero] using ENNReal.Tendsto.const_mul
            (hφ_g.comp hidx_mono.tendsto_atTop) (Or.inr ENNReal.ofReal_ne_top)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul0
          (fun _ ↦ zero_le) (fun j ↦ ?_)
        have hle : eLpNorm (fun x ↦ deriv ρ (φSeq (idx j) x) •
            (gradient (φSeq (idx j)) x - gw0 x)) (ENNReal.ofReal p) (volume.restrict Ω) ≤
            eLpNorm ((Cst * 2) • fun x ↦ gradient (φSeq (idx j)) x - gw0 x)
            (ENNReal.ofReal p) (volume.restrict Ω) :=
          eLpNorm_mono
            (((hρ_cd.continuous_deriv le_rfl).comp
              (hφ_r (idx j)).1.continuous).aestronglyMeasurable.smul
              (((hφ_r (idx j)).1.continuous_gradient one_ne_zero).aestronglyMeasurable.sub
                hgw0_lp.aestronglyMeasurable))
            fun x ↦ by
              simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
                abs_of_nonneg (mul_nonneg hCst_pos.le (by norm_num : (0 : ℝ) ≤ 2))]
              exact mul_le_mul_of_nonneg_right (hρ_db _) (norm_nonneg _)
        exact hle.trans_eq (by rw [eLpNorm_const_smul, ← ofReal_norm,
          Real.norm_of_nonneg (mul_nonneg hCst_pos.le (by norm_num))])
      have h2 : Tendsto (fun j ↦ eLpNorm (fun x ↦ (deriv ρ (φSeq (idx j) x) - deriv ρ (w0 x)) •
          gw0 x) (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) :=
        tendsto_eLpNorm_smul_zero (C := 2 * (Cst * 2)) (by positivity)
          (a := fun j x ↦ deriv ρ (φSeq (idx j) x) - deriv ρ (w0 x)) hgw0_lp
          (fun j ↦ ((hρ_cd.continuous_deriv le_rfl).comp
            (hφ_r (idx j)).1.continuous).aestronglyMeasurable.sub
            ((hρ_cd.continuous_deriv le_rfl).comp_aestronglyMeasurable
              hw0_lp.aestronglyMeasurable))
          (fun j ↦ Eventually.of_forall fun x ↦ by
            have hb1 := hρ_db (φSeq (idx j) x); have hb2 := hρ_db (w0 x)
            exact (abs_sub _ _).trans (by linarith))
          (hidx_ae.mono fun x hx ↦ by
            simpa using ((hρ_cd.continuous_deriv le_rfl).continuousAt.tendsto.comp hx).sub
              (tendsto_const_nhds (x := deriv ρ (w0 x))))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using h1.add h2) (fun _ ↦ zero_le) (fun j ↦ ?_)
      have hae_eq : (fun x ↦ gradient (ψ j) x - gv0 x) =ᵐ[volume.restrict Ω]
          ((fun x ↦ deriv ρ (φSeq (idx j) x) • (gradient (φSeq (idx j)) x - gw0 x)) +
            (fun x ↦ (deriv ρ (φSeq (idx j) x) - deriv ρ (w0 x)) • gw0 x)) := by
        filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hxΩ
        dsimp only [gv0, Pi.add_apply]
        rw [indicator_of_mem hxΩ, gradient_comp_real hρ_cd (hφ_r (idx j)).1 x, smul_sub, sub_smul]
        abel
      rw [eLpNorm_congr_ae hae_eq]
      exact eLpNorm_add_le hpE_ge
    have hL_tend : Tendsto (fun j ↦ LPos D k (ψ j) (gradient (ψ j))) atTop (𝓝 Ck) := by
      rw [← hL_v0]
      refine tendsto_LPos_of_approx hp1 D hk
        (fun j ↦ (hψ_reg j).1.continuous.aestronglyMeasurable)
        (fun j ↦ (hψ_reg j).1.continuous.aestronglyMeasurable)
        (fun j ↦ (hψ_reg j).1.continuous.aestronglyMeasurable)
        zero_le_one (fun j x ↦ by rw [abs_of_nonneg (hρ_rng _).1]; exact (hρ_rng _).2)
        (fun j ↦ (hasWeakDirichletGrad_iff.mp
          (hasWeakDirichletGrad_of_contDiff_one hp1 (hψ_reg j).1 (hψ_reg j).2.1
            (hψ_reg j).2.2)).2.2.1)
        hgv0_lp hgrad_conv
        (hidx_ae.mono fun x hx ↦ hρ_cd.continuous.continuousAt.tendsto.comp hx)
        ((hφ_ae μ₀Pos D.finite_μ₀Pos D.diffuse_μ₀Pos).mono fun x hx ↦
          hρ_cd.continuous.continuousAt.tendsto.comp (hx.comp hidx_mono.tendsto_atTop))
        ((hφ_ae μ₀Neg D.finite_μ₀Neg D.diffuse_μ₀Neg).mono fun x hx ↦
          hρ_cd.continuous.continuousAt.tendsto.comp (hx.comp hidx_mono.tendsto_atTop))
    have hle_j : ∀ j, ENNReal.ofReal (LPos D k (ψ j) (gradient (ψ j))) ≤
        RealRMK.rieszMeasure Λ Ω := fun j ↦ by
      rw [← lamPosFunctional_eq_LPos_of_compact hp1 hΩ hΩb D hk (hψ_reg j).1 (hψ_reg j).2.1
        (hψ_reg j).2.2]
      exact RealRMK.le_rieszMeasure_tsupport_subset Λ (fun x ↦ hρ_rng _) (hψ_reg j).2.2
    exact le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hL_tend)
      (Eventually.of_forall hle_j)
  have hfin : RealRMK.rieszMeasure Λ univ < ⊤ := huniv_le.trans_lt ENNReal.ofReal_lt_top
  have hcompl : RealRMK.rieszMeasure Λ Ωᶜ = 0 := by
    have hadd := measure_add_measure_compl (μ := RealRMK.rieszMeasure Λ) hΩ.measurableSet
    have heq : RealRMK.rieszMeasure Λ Ω = RealRMK.rieszMeasure Λ univ :=
      le_antisymm (measure_mono (subset_univ Ω)) (huniv_le.trans hΩ_ge)
    rw [heq] at hadd
    have hne : RealRMK.rieszMeasure Λ univ ≠ ⊤ := hfin.ne
    exact (ENNReal.add_right_inj hne).mp (by simpa using hadd)
  exact ⟨⟨hfin⟩, hcompl⟩

/-- Finiteness of `(lamPos hp1 hΩ hΩb D k).restrict Ω`. -/
public theorem isFiniteMeasure_lamPos {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀Pos μ₀Neg : Measure (EuclideanSpace ℝ (Fin N))}
    (D : RenormLimit p Ω μ₀Pos μ₀Neg) {k : ℝ} (hk : 0 < k) :
    IsFiniteMeasure ((lamPos hp1 hΩ hΩb D k).restrict Ω) := by
  have hfin := (lamPos_total_and_compl hp1 hΩ hΩb D hk).1
  exact ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (subset_univ Ω)).trans_lt hfin.measure_univ_lt_top⟩

/-- `p`-capacity diffuseness of `lamPos hp1 hΩ hΩb D k` on `Ω`. -/
public theorem isPCapDiffuseOn_lamPos [NeZero N] {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀Pos μ₀Neg : Measure (EuclideanSpace ℝ (Fin N))}
    (D : RenormLimit p Ω μ₀Pos μ₀Neg) {k : ℝ} (hk : 0 < k) :
    IsPCapDiffuseOn p Ω (lamPos hp1 hΩ hΩb D k) := by
  have hlam : lamPos hp1 hΩ hΩb D k = RealRMK.rieszMeasure (lamPosFunctional hp1 hΩ hΩb D hk) := by
    simp only [lamPos, hk, ↓reduceDIte]
  rw [isPCapDiffuseOn_iff, hlam]
  let Λ := lamPosFunctional hp1 hΩ hΩb D hk
  have : (RealRMK.rieszMeasure Λ).Regular := RealRMK.regular_rieszMeasure Λ
  have hfin := hlam ▸ (lamPos_total_and_compl hp1 hΩ hΩb D hk).1
  have hp0 : 0 < p := zero_lt_one.trans hp1
  intro E hE hEΩ hEcap
  have hne : RealRMK.rieszMeasure Λ E ≠ ⊤ :=
    ((measure_mono (subset_univ E)).trans_lt hfin.measure_univ_lt_top).ne
  rw [hE.measure_eq_iSup_isCompact_of_ne_top hne]
  refine ENNReal.iSup_eq_zero.mpr fun K ↦ ENNReal.iSup_eq_zero.mpr fun hKE ↦
    ENNReal.iSup_eq_zero.mpr fun hK ↦ ?_
  have hKΩ : K ⊆ Ω := hKE.trans hEΩ
  rw [show Opens.interior Ω = ⟨Ω, hΩ⟩ from Opens.ext hΩ.interior_eq] at hEcap
  have hKcap : MeasureTheory.relSobolevCapacity volume p K ⟨Ω, hΩ⟩ = 0 :=
    (relSobolevOuterCapacity_eq_relSobolevCapacity_of_isCompact volume p hK _).symm.trans <|
      nonpos_iff_eq_zero.mp ((relSobolevOuterCapacity_mono_set volume p hKE _).trans_eq hEcap)
  have hex : ∀ n : ℕ, ∃ ψ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ω ∧
      (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧ (∀ x ∈ K, ψ x = 1) ∧
      (∫ x in Ω, ‖gradient ψ x‖ ^ p ∂volume) < ((1 / 4 : ℝ) ^ n) ^ p := fun n ↦ by
    obtain ⟨ψ, h1, h2, h3, h4, h5, h6, _, _⟩ :=
      exists_smoothCutoff_of_compact_cap_zero hp1 hΩ hΩb hΩ subset_rfl hK hKΩ hKcap
        (integrableOn_zero) (MemLp.zero) (η := ((1 / 4 : ℝ) ^ n) ^ p) (by positivity)
    exact ⟨ψ, h1, h2, h3, h4, h5, h6⟩
  choose ψ hψ_cd hψ_cs hψ_ts hψ_rng hψ_K hψ_en using hex
  have hψ_hw : ∀ n, HasWeakDirichletGrad p Ω (ψ n) (gradient (ψ n)) := fun n ↦
    hasWeakDirichletGrad_of_contDiff_one hp1 ((hψ_cd n).of_le (by simp)) (hψ_cs n) (hψ_ts n)
  have hψ_fast : ∀ n, (eLpNorm (gradient (ψ n)) (ENNReal.ofReal p)
      (volume.restrict Ω)).toReal ≤ 1 * (1 / 4 : ℝ) ^ n := fun n ↦ by
    have hglp := (hasWeakDirichletGrad_iff.mp (hψ_hw n)).2.2.1
    have hpow := Real.rpow_le_rpow (by positivity)
      ((eLpNorm_toReal_rpow_eq_integral hp0 hglp).trans_le (hψ_en n).le)
      (by positivity : 0 ≤ 1 / p)
    rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one,
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one] at hpow
    simpa only [one_mul] using hpow
  have hgrad_zero : Tendsto (fun n ↦ eLpNorm (fun x ↦ gradient (ψ n) x - 0)
      (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) := by
    have htr : Tendsto (fun n ↦ (eLpNorm (gradient (ψ n)) (ENNReal.ofReal p)
        (volume.restrict Ω)).toReal) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) hψ_fast
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (by norm_num : (1 / 4 : ℝ) < 1)).const_mul 1)
    have ht_of := ENNReal.continuous_ofReal.continuousAt.tendsto.comp htr
    rw [ENNReal.ofReal_zero] at ht_of
    refine ht_of.congr fun n ↦ ?_
    have hglp := (hasWeakDirichletGrad_iff.mp (hψ_hw n)).2.2.1
    simp only [Function.comp_def, sub_zero, ENNReal.ofReal_toReal hglp.eLpNorm_lt_top.ne]
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hΩb.measure_lt_top⟩
  have := D.finite_μ₀Pos
  have := D.finite_μ₀Neg
  have hae_vol := ae_tendsto_zero_of_hasWeakDirichletGrad_fast hp1.le hΩ hΩb hψ_hw zero_le_one
    hψ_fast (isPCapDiffuseOn_volume_of_isBounded hp1.le hΩb)
  have hae_P := ae_tendsto_zero_of_hasWeakDirichletGrad_fast hp1.le hΩ hΩb hψ_hw zero_le_one
    hψ_fast D.diffuse_μ₀Pos
  have hae_N := ae_tendsto_zero_of_hasWeakDirichletGrad_fast hp1.le hΩ hΩb hψ_hw zero_le_one
    hψ_fast D.diffuse_μ₀Neg
  have hL0 : LPos D k (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by simp [LPos]
  have hL_tend : Tendsto (fun n ↦ LPos D k (ψ n) (gradient (ψ n))) atTop (𝓝 0) := by
    rw [← hL0]
    exact tendsto_LPos_of_approx hp1 D hk
      (fun n ↦ (hψ_cd n).continuous.aestronglyMeasurable)
      (fun n ↦ (hψ_cd n).continuous.aestronglyMeasurable)
      (fun n ↦ (hψ_cd n).continuous.aestronglyMeasurable)
      zero_le_one (fun n x ↦ by rw [abs_of_nonneg (hψ_rng n x).1]; exact (hψ_rng n x).2)
      (fun n ↦ (hasWeakDirichletGrad_iff.mp (hψ_hw n)).2.2.1)
      MemLp.zero hgrad_zero hae_vol hae_P hae_N
  have hle_n : ∀ n, RealRMK.rieszMeasure Λ K ≤
      ENNReal.ofReal (LPos D k (ψ n) (gradient (ψ n))) := fun n ↦ by
    rw [← lamPosFunctional_eq_LPos_of_compact hp1 hΩ hΩb D hk ((hψ_cd n).of_le (by simp))
      (hψ_cs n) (hψ_ts n)]
    exact RealRMK.rieszMeasure_le_of_eq_one Λ (fun x ↦ (hψ_rng n x).1) hK (hψ_K n)
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto (by
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hL_tend)
    (Eventually.of_forall hle_n))

private lemma integral_lamPos_eq_LPos [NeZero N] {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀Pos μ₀Neg : Measure (EuclideanSpace ℝ (Fin N))}
    (D : RenormLimit p Ω μ₀Pos μ₀Neg) {k : ℝ} (hk : 0 < k)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hφ : HasWeakDirichletGrad p Ω φ gradPhi) {Mφ : ℝ} (hMφ : 0 ≤ Mφ) (hφ_b : ∀ x, |φ x| ≤ Mφ) :
    ∫ x in Ω, φ x ∂(lamPos hp1 hΩ hΩb D k) = LPos D k φ gradPhi := by
  have hlam : lamPos hp1 hΩ hΩb D k = RealRMK.rieszMeasure (lamPosFunctional hp1 hΩ hΩb D hk) := by
    simp only [lamPos, hk, ↓reduceDIte]
  have hfin_Ω := isFiniteMeasure_lamPos hp1 hΩ hΩb D hk
  have hdif := isPCapDiffuseOn_lamPos hp1 hΩ hΩb D hk
  have hcompl := (lamPos_total_and_compl hp1 hΩ hΩb D hk).2
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hpE_pos : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hpE_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp1.le
  rcases hasWeakDirichletGrad_iff.mp hφ with
    ⟨_, _, hgφ_lp, _, φSeq, hφ_r, hφ_v, hφ_g, hφ_ae⟩
  obtain ⟨τ, hτ_cd, hτ0, hτ_id, hτ_d1, hτ_bdd, hτ_dbdd⟩ := exists_contDiff_trunc hMφ
  obtain ⟨idx, hidx_mono, hidx_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm hpE_pos hφ_v).exists_seq_tendsto_ae
  let ψ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun j x ↦ τ (φSeq (idx j) x)
  have hψ_reg : ∀ j, ContDiff ℝ 1 (ψ j) ∧ HasCompactSupport (ψ j) ∧ tsupport (ψ j) ⊆ Ω :=
    fun j ↦ ⟨hτ_cd.comp (hφ_r (idx j)).1, (hφ_r (idx j)).2.1.comp_left hτ0,
      (tsupport_comp_subset hτ0 (φSeq (idx j))).trans (hφ_r (idx j)).2.2⟩
  have hψ_int_eq : ∀ j, ∫ x in Ω, ψ j x ∂(lamPos hp1 hΩ hΩb D k) =
      LPos D k (ψ j) (gradient (ψ j)) := fun j ↦ by
    have hrest : (lamPos hp1 hΩ hΩb D k).restrict Ω = lamPos hp1 hΩ hΩb D k :=
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hcompl)
    rw [hrest, hlam]
    let ψ_cc : C_c(EuclideanSpace ℝ (Fin N), ℝ) := ⟨⟨ψ j, (hψ_reg j).1.continuous⟩, (hψ_reg j).2.1⟩
    change ∫ x, ψ_cc x ∂RealRMK.rieszMeasure (lamPosFunctional hp1 hΩ hΩb D hk) = _
    rw [RealRMK.integral_rieszMeasure (lamPosFunctional hp1 hΩ hΩb D hk) ψ_cc]
    exact lamPosFunctional_eq_LPos_of_compact hp1 hΩ hΩb D hk (hψ_reg j).1 (hψ_reg j).2.1
      (hψ_reg j).2.2
  have hLHS : Tendsto (fun j ↦ ∫ x in Ω, ψ j x ∂(lamPos hp1 hΩ hΩb D k)) atTop
      (𝓝 (∫ x in Ω, φ x ∂(lamPos hp1 hΩ hΩb D k))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Mφ + 2)
      (fun j ↦ (hψ_reg j).1.continuous.aestronglyMeasurable) (integrable_const (Mφ + 2))
      (fun j ↦ Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hτ_bdd _) ?_
    filter_upwards [hφ_ae (lamPos hp1 hΩ hΩb D k) hfin_Ω hdif] with x hx
    have hτφ : τ (φ x) = φ x := hτ_id (φ x) ((hφ_b x).trans (by linarith))
    simpa only [Function.comp_def, hτφ] using
      hτ_cd.continuous.continuousAt.tendsto.comp (hx.comp hidx_mono.tendsto_atTop)
  have hgrad_conv : Tendsto (fun j ↦ eLpNorm (fun x ↦ gradient (ψ j) x - gradPhi x)
      (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j ↦ eLpNorm (fun x ↦ deriv τ (φSeq (idx j) x) •
        (gradient (φSeq (idx j)) x - gradPhi x)) (ENNReal.ofReal p) (volume.restrict Ω))
        atTop (𝓝 0) := by
      have hmul0 : Tendsto (fun j ↦ ENNReal.ofReal 3 *
          eLpNorm (fun x ↦ gradient (φSeq (idx j)) x - gradPhi x)
            (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero] using ENNReal.Tendsto.const_mul
          (hφ_g.comp hidx_mono.tendsto_atTop) (Or.inr ENNReal.ofReal_ne_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul0
        (fun _ ↦ zero_le) (fun j ↦ ?_)
      have hle : eLpNorm (fun x ↦ deriv τ (φSeq (idx j) x) •
          (gradient (φSeq (idx j)) x - gradPhi x)) (ENNReal.ofReal p) (volume.restrict Ω) ≤
          eLpNorm ((3 : ℝ) • fun x ↦ gradient (φSeq (idx j)) x - gradPhi x)
          (ENNReal.ofReal p) (volume.restrict Ω) :=
        eLpNorm_mono
          (((hτ_cd.continuous_deriv le_rfl).comp
            (hφ_r (idx j)).1.continuous).aestronglyMeasurable.smul
            (((hφ_r (idx j)).1.continuous_gradient one_ne_zero).aestronglyMeasurable.sub
              hgφ_lp.aestronglyMeasurable))
          fun x ↦ by
            simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
            have hd := hτ_dbdd (φSeq (idx j) x)
            exact mul_le_mul_of_nonneg_right (by rw [abs_of_nonneg hd.1]; linarith) (norm_nonneg _)
      exact hle.trans_eq (by rw [eLpNorm_const_smul, ← ofReal_norm,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)])
    have h2 : Tendsto (fun j ↦ eLpNorm (fun x ↦ (deriv τ (φSeq (idx j) x) - 1) • gradPhi x)
        (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) :=
      tendsto_eLpNorm_smul_zero (C := 4) (by norm_num)
        (a := fun j x ↦ deriv τ (φSeq (idx j) x) - 1) hgφ_lp
        (fun j ↦ ((hτ_cd.continuous_deriv le_rfl).comp
          (hφ_r (idx j)).1.continuous).aestronglyMeasurable.sub aestronglyMeasurable_const)
        (fun j ↦ Eventually.of_forall fun x ↦ by
          have hb := hτ_dbdd (φSeq (idx j) x)
          exact (abs_sub _ _).trans (by rw [abs_of_nonneg hb.1, abs_one]; linarith))
        (hidx_ae.mono fun x hx ↦ by
          have hd1 : deriv τ (φ x) = 1 := hτ_d1 (φ x) ((hφ_b x).trans (by linarith))
          simpa [hd1] using ((hτ_cd.continuous_deriv le_rfl).continuousAt.tendsto.comp hx).sub
            (tendsto_const_nhds (x := (1 : ℝ))))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h1.add h2) (fun _ ↦ zero_le) (fun j ↦ ?_)
    have hae_eq : (fun x ↦ gradient (ψ j) x - gradPhi x) =ᵐ[volume.restrict Ω]
        ((fun x ↦ deriv τ (φSeq (idx j) x) • (gradient (φSeq (idx j)) x - gradPhi x)) +
          (fun x ↦ (deriv τ (φSeq (idx j) x) - 1) • gradPhi x)) := by
      filter_upwards with x
      dsimp only [Pi.add_apply]
      rw [gradient_comp_real hτ_cd (hφ_r (idx j)).1 x, smul_sub, sub_smul, one_smul]
      abel
    rw [eLpNorm_congr_ae hae_eq]
    exact eLpNorm_add_le hpE_ge
  have hRHS : Tendsto (fun j ↦ LPos D k (ψ j) (gradient (ψ j))) atTop
      (𝓝 (LPos D k φ gradPhi)) :=
    tendsto_LPos_of_approx hp1 D hk
      (fun j ↦ (hψ_reg j).1.continuous.aestronglyMeasurable)
      (fun j ↦ (hψ_reg j).1.continuous.aestronglyMeasurable)
      (fun j ↦ (hψ_reg j).1.continuous.aestronglyMeasurable)
      (by linarith : 0 ≤ Mφ + 2) (fun j x ↦ hτ_bdd _)
      (fun j ↦ (hasWeakDirichletGrad_iff.mp
        (hasWeakDirichletGrad_of_contDiff_one hp1 (hψ_reg j).1 (hψ_reg j).2.1
          (hψ_reg j).2.2)).2.2.1)
      hgφ_lp hgrad_conv
      (hidx_ae.mono fun x hx ↦ by
        have hτφ : τ (φ x) = φ x := hτ_id (φ x) ((hφ_b x).trans (by linarith))
        simpa only [Function.comp_def, hτφ] using hτ_cd.continuous.continuousAt.tendsto.comp hx)
      ((hφ_ae μ₀Pos D.finite_μ₀Pos D.diffuse_μ₀Pos).mono fun x hx ↦ by
        have hτφ : τ (φ x) = φ x := hτ_id (φ x) ((hφ_b x).trans (by linarith))
        simpa only [Function.comp_def, hτφ] using
          hτ_cd.continuous.continuousAt.tendsto.comp (hx.comp hidx_mono.tendsto_atTop))
      ((hφ_ae μ₀Neg D.finite_μ₀Neg D.diffuse_μ₀Neg).mono fun x hx ↦ by
        have hτφ : τ (φ x) = φ x := hτ_id (φ x) ((hφ_b x).trans (by linarith))
        simpa only [Function.comp_def, hτφ] using
          hτ_cd.continuous.continuousAt.tendsto.comp (hx.comp hidx_mono.tendsto_atTop))
  exact tendsto_nhds_unique (hLHS.congr hψ_int_eq) hRHS

/-- Concentration of `lamPos hp1 hΩ hΩb D k` on `{x ∈ Ω | D.u x = k}`. -/
public theorem lamPos_compl_eq_zero [NeZero N] {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀Pos μ₀Neg : Measure (EuclideanSpace ℝ (Fin N))}
    (D : RenormLimit p Ω μ₀Pos μ₀Neg) {k : ℝ} (hk : 0 < k) :
    (lamPos hp1 hΩ hΩb D k) {x | x ∈ Ω ∧ D.u x = (k : EReal)}ᶜ = 0 := by
  have hlam : lamPos hp1 hΩ hΩb D k = RealRMK.rieszMeasure (lamPosFunctional hp1 hΩ hΩb D hk) := by
    simp only [lamPos, hk, ↓reduceDIte]
  have htot := lamPos_total_and_compl hp1 hΩ hΩb D hk
  have hfin_Ω := isFiniteMeasure_lamPos hp1 hΩ hΩb D hk
  have hdif := isPCapDiffuseOn_lamPos hp1 hΩ hΩb D hk
  obtain ⟨Cst, hCst_pos, hCst⟩ := exists_deriv_smTrans_bound
  have hCst_abs : ∀ t, |deriv Real.smoothTransition t| ≤ Cst := fun t ↦ by
    simpa only [Real.norm_eq_abs] using hCst t
  have hst : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  have habove : (lamPos hp1 hΩ hΩb D k) {x | x ∈ Ω ∧ (k : EReal) < D.u x} = 0 := by
    let η : ℝ → ℝ := fun t ↦ Real.smoothTransition (t - k)
    have hη_cd : ContDiff ℝ 1 η := (hst.of_le (by simp)).comp (contDiff_id.sub contDiff_const)
    have hη0 : η 0 = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    have hη_db : ∀ t, |deriv η t| ≤ Cst := fun t ↦ by
      have hd : HasDerivAt η (deriv Real.smoothTransition (t - k) * 1) t :=
        ((hst.differentiable (by simp) _).hasDerivAt).comp t ((hasDerivAt_id t).sub_const k)
      simpa [hd.deriv] using hCst_abs (t - k)
    let φ2 : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ η (symmTruncEReal (k + 1) (D.u x))
    have hφ2_hw := (D.hasWeakDirichletGrad_trunc (k + 1) (by linarith)).comp_contDiff_zero hp1 hΩ
      hη_cd hη0 hCst_pos.le hη_db
    have hφ2_nn : ∀ x, 0 ≤ φ2 x := fun x ↦ Real.smoothTransition.nonneg _
    have hφ2_b : ∀ x, |φ2 x| ≤ 1 := fun x ↦ by
      rw [abs_of_nonneg (hφ2_nn x)]; exact Real.smoothTransition.le_one _
    have hint0 : ∫ x in Ω, φ2 x ∂(lamPos hp1 hΩ hΩb D k) = 0 := by
      rw [integral_lamPos_eq_LPos hp1 hΩ hΩb D hk hφ2_hw zero_le_one hφ2_b]
      have ht := tendsto_rampEnergy_eq_LPos hp1 hΩ D hk hφ2_hw zero_le_one hφ2_b
      refine tendsto_nhds_unique ht (tendsto_const_nhds.congr fun m ↦ ?_)
      symm; dsimp only [rampEnergy]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
      by_cases hgt : (k : EReal) < D.u x
      · have hge : k ≤ symmTruncEReal k (D.u x) := by
          by_contra hlt; exact (not_lt_of_ge hgt.le) ((symmTruncEReal_lt_iff hk (D.u x)).mp
            (not_le.mp hlt))
        rw [deriv_innerRampPos_zero_of_ge (stepSeq_pos hk m) hge]; ring
      · have hle : symmTruncEReal (k + 1) (D.u x) ≤ k := by
          have hule : D.u x ≤ (k : EReal) := not_lt.mp hgt
          cases hux : D.u x using EReal.rec with
          | bot => simp [symmTruncEReal_bot]; linarith
          | top => rw [hux] at hule; exact (EReal.coe_ne_top k (top_le_iff.mp hule)).elim
          | coe r =>
            rw [hux, EReal.coe_le_coe_iff] at hule
            simp only [symmTruncEReal_coe, symmTrunc_def]
            exact max_le (by linarith) ((min_le_right _ _).trans hule)
        have hφ0 : η (symmTruncEReal (k + 1) (D.u x)) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by linarith)
        rw [hφ0]; ring
    have hφ2_int : Integrable φ2 ((lamPos hp1 hΩ hΩb D k).restrict Ω) :=
      (integrable_const (1 : ℝ)).mono'
        (aestronglyMeasurable_of_hasWeakDirichletGrad_diffuse hφ2_hw hfin_Ω hdif)
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hφ2_b x)
    have hae0 : φ2 =ᵐ[(lamPos hp1 hΩ hΩb D k).restrict Ω] 0 :=
      (integral_eq_zero_iff_of_nonneg hφ2_nn hφ2_int).mp hint0
    have hsub : {x | x ∈ Ω ∧ (k : EReal) < D.u x} ⊆ {x ∈ Ω | φ2 x ≠ 0} := by
      rintro x ⟨hxΩ, hgt⟩
      refine ⟨hxΩ, ?_⟩
      have htr_gt : k < symmTruncEReal (k + 1) (D.u x) := by
        cases hux : D.u x using EReal.rec with
        | bot => rw [hux] at hgt; exact (not_lt_bot hgt).elim
        | top => simp [symmTruncEReal_top]
        | coe r =>
          rw [hux, EReal.coe_lt_coe_iff] at hgt
          simp only [symmTruncEReal_coe, symmTrunc_def]
          exact lt_max_of_lt_right (lt_min (by linarith) hgt)
      exact mt Real.smoothTransition.zero_iff_nonpos.mp (not_le.mpr (sub_pos.mpr htr_gt))
    have hnull : (lamPos hp1 hΩ hΩb D k) {x ∈ Ω | φ2 x ≠ 0} = 0 := by
      have h1 : ((lamPos hp1 hΩ hΩb D k).restrict Ω) {x | φ2 x ≠ 0} = 0 := ae_iff.mp hae0
      rwa [Measure.restrict_apply' hΩ.measurableSet, inter_comm] at h1
    exact measure_mono_null hsub hnull
  have hbelow : (lamPos hp1 hΩ hΩb D k) {x | x ∈ Ω ∧ D.u x < (k : EReal)} = 0 := by
    have hmeas : MeasurableSet {x | x ∈ Ω ∧ D.u x < (k : EReal)} :=
      hΩ.measurableSet.inter (measurableSet_lt D.meas_u measurable_const)
    have : (lamPos hp1 hΩ hΩb D k).Regular := hlam ▸ RealRMK.regular_rieszMeasure _
    have hne : (lamPos hp1 hΩ hΩb D k) {x | x ∈ Ω ∧ D.u x < (k : EReal)} ≠ ⊤ :=
      ((measure_mono (subset_univ _)).trans_lt htot.1.measure_univ_lt_top).ne
    rw [hmeas.measure_eq_iSup_isCompact_of_ne_top hne]
    refine ENNReal.iSup_eq_zero.mpr fun K ↦ ENNReal.iSup_eq_zero.mpr fun hKsub ↦
      ENNReal.iSup_eq_zero.mpr fun hK ↦ ?_
    obtain ⟨χ, hχ_cd, hχ_cs, hχ_ts, hχ_rng, hχ_K⟩ :=
      exists_smoothUrysohn_of_isCompact_subset_isOpen hK hΩ (fun x hx ↦ (hKsub hx).1)
    obtain ⟨Bχ, Gχ, hBχ, hGχ, hχ_b, hχ_g⟩ :=
      exists_val_and_grad_bound_of_hasCompactSupport (hχ_cd.of_le (by simp)) hχ_cs
    have h1_hw := (hasWeakDirichletGrad_of_contDiff_one hp1
      (hχ_cd.of_le (by simp)) hχ_cs hχ_ts).smul' hp1 hΩ k
    have h2_hw := (D.hasWeakDirichletGrad_trunc k hk).mul_contDiff_bounded hp1 hΩ
      (hχ_cd.of_le (by simp)) hBχ hGχ hχ_b hχ_g
    have hφ1_hw := h1_hw.sub hp1 hΩ h2_hw
    let φ1 : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (k - symmTruncEReal k (D.u x)) * χ x
    have hφ1_eq : (k • χ - fun x ↦ symmTruncEReal k (D.u x) * χ x) = φ1 := by
      ext x; simp only [φ1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hφ1_eq] at hφ1_hw
    have hφ1_nn : ∀ x, 0 ≤ φ1 x := fun x ↦
      mul_nonneg (sub_nonneg.mpr ((abs_le.mp (abs_symmTruncEReal_le hk.le (D.u x))).2))
        (hχ_rng x).1
    have hφ1_b : ∀ x, |φ1 x| ≤ 2 * k := fun x ↦ by
      rw [abs_of_nonneg (hφ1_nn x)]
      have h1 : k - symmTruncEReal k (D.u x) ≤ 2 * k := by
        linarith [(abs_le.mp (abs_symmTruncEReal_le hk.le (D.u x))).1]
      exact (mul_le_of_le_one_right (by linarith [(abs_le.mp
        (abs_symmTruncEReal_le hk.le (D.u x))).2]) (hχ_rng x).2).trans h1
    obtain ⟨C1, hC1_tend⟩ := exists_rampEnergy_tendsto_contDiff hp1 hΩ D hk
      (ψ := fun _ ↦ (1 : ℝ)) contDiff_const zero_le_one le_rfl (fun _ ↦ by norm_num) (fun x ↦ by
        have hg0 : gradient (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ)) x = 0 := by
          simp [gradient]
        simp only [hg0, norm_zero, le_rfl])
    have hint0 : ∫ x in Ω, φ1 x ∂(lamPos hp1 hΩ hΩb D k) = 0 := by
      rw [integral_lamPos_eq_LPos hp1 hΩ hΩb D hk hφ1_hw (by positivity) hφ1_b]
      have ht := tendsto_rampEnergy_eq_LPos hp1 hΩ D hk hφ1_hw (by positivity) hφ1_b
      have hsq : Tendsto (fun m ↦ rampEnergy D k m φ1) atTop (𝓝 0) := by
        refine squeeze_zero (fun m ↦ setIntegral_nonneg hΩ.measurableSet fun x _ ↦
          mul_nonneg (mul_nonneg (deriv_innerRampPos_nonneg (stepSeq_pos hk m) _) (hφ1_nn x))
            (Real.rpow_nonneg (norm_nonneg _) p))
          (fun m ↦ ?_) (by simpa using (tendsto_stepSeq_zero k).mul hC1_tend)
        have hfi := rampEnergy_integrable_of_isOpen hp1 hΩ D hk m
          (hasWeakDirichletGrad_iff.mp hφ1_hw).2.1.aestronglyMeasurable (fun x _ ↦ hφ1_b x)
        have h1i := rampEnergy_integrable_of_isOpen hp1 hΩ D hk m (f := fun _ ↦ (1 : ℝ))
          continuous_const.aestronglyMeasurable (Mf := 1) (fun _ _ ↦ by norm_num)
        dsimp only [rampEnergy]
        rw [← integral_const_mul]
        refine setIntegral_mono_on hfi (h1i.const_mul _) hΩ.measurableSet fun x _ ↦ ?_
        by_cases hle : symmTruncEReal k (D.u x) ≤ k - stepSeq k m
        · rw [deriv_innerRampPos_zero_of_le (stepSeq_pos hk m) hle]; simp
        · push Not at hle
          have hφ_le : φ1 x ≤ stepSeq k m := by
            have hsub : k - symmTruncEReal k (D.u x) ≤ stepSeq k m := by linarith
            exact (mul_le_of_le_one_right (sub_nonneg.mpr
              ((abs_le.mp (abs_symmTruncEReal_le hk.le (D.u x))).2)) (hχ_rng x).2).trans hsub
          have hmul := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hφ_le
              (deriv_innerRampPos_nonneg (k := k) (stepSeq_pos hk m) (symmTruncEReal k (D.u x))))
            (Real.rpow_nonneg (norm_nonneg (D.gradTrunc k x)) p)
          linarith
      exact tendsto_nhds_unique ht hsq
    have hφ1_int : Integrable φ1 ((lamPos hp1 hΩ hΩb D k).restrict Ω) :=
      (integrable_const (2 * k)).mono'
        (aestronglyMeasurable_of_hasWeakDirichletGrad_diffuse hφ1_hw hfin_Ω hdif)
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hφ1_b x)
    have hae0 : φ1 =ᵐ[(lamPos hp1 hΩ hΩb D k).restrict Ω] 0 :=
      (integral_eq_zero_iff_of_nonneg hφ1_nn hφ1_int).mp hint0
    have hsub : K ⊆ {x ∈ Ω | φ1 x ≠ 0} := fun x hxK ↦ by
      refine ⟨(hKsub hxK).1, ?_⟩
      dsimp only [φ1]; rw [hχ_K x hxK, mul_one]
      exact sub_ne_zero.mpr (ne_of_gt ((symmTruncEReal_lt_iff hk (D.u x)).mpr (hKsub hxK).2))
    have hnull : (lamPos hp1 hΩ hΩb D k) {x ∈ Ω | φ1 x ≠ 0} = 0 := by
      have h1 : ((lamPos hp1 hΩ hΩb D k).restrict Ω) {x | φ1 x ≠ 0} = 0 := ae_iff.mp hae0
      rwa [Measure.restrict_apply' hΩ.measurableSet, inter_comm] at h1
    exact measure_mono_null hsub hnull
  have hcov : {x | x ∈ Ω ∧ D.u x = (k : EReal)}ᶜ ⊆
      Ωᶜ ∪ ({x | x ∈ Ω ∧ D.u x < (k : EReal)} ∪ {x | x ∈ Ω ∧ (k : EReal) < D.u x}) := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · right
      rcases lt_or_gt_of_ne (fun heq ↦ hx ⟨hxΩ, heq⟩) with hlt | hgt
      · exact Or.inl ⟨hxΩ, hlt⟩
      · exact Or.inr ⟨hxΩ, hgt⟩
    · exact Or.inl hxΩ
  exact measure_mono_null hcov (measure_union_null htot.2 (measure_union_null hbelow habove))

/-! ### Section 4: Symmetric `lamNeg` Properties and Exact Limit Renormalized Equation -/

/-- Finiteness of `(lamNeg hp1 hΩ hΩb D k).restrict Ω`. -/
public theorem isFiniteMeasure_lamNeg {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀Pos μ₀Neg : Measure (EuclideanSpace ℝ (Fin N))} (D : RenormLimit p Ω μ₀Pos μ₀Neg)
    {k : ℝ} (hk : 0 < k) : IsFiniteMeasure ((lamNeg hp1 hΩ hΩb D k).restrict Ω) :=
  isFiniteMeasure_lamPos hp1 hΩ hΩb (D.neg hp1 hΩ) hk

/-- `p`-capacity diffuseness of `lamNeg hp1 hΩ hΩb D k` on `Ω`. -/
public theorem isPCapDiffuseOn_lamNeg [NeZero N] {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀Pos μ₀Neg : Measure (EuclideanSpace ℝ (Fin N))} (D : RenormLimit p Ω μ₀Pos μ₀Neg)
    {k : ℝ} (hk : 0 < k) : IsPCapDiffuseOn p Ω (lamNeg hp1 hΩ hΩb D k) :=
  isPCapDiffuseOn_lamPos hp1 hΩ hΩb (D.neg hp1 hΩ) hk

/-- Concentration of `lamNeg hp1 hΩ hΩb D k` on `{x ∈ Ω | D.u x = -k}`. -/
public theorem lamNeg_compl_eq_zero [NeZero N] {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀Pos μ₀Neg : Measure (EuclideanSpace ℝ (Fin N))}
    (D : RenormLimit p Ω μ₀Pos μ₀Neg) {k : ℝ} (hk : 0 < k) :
    (lamNeg hp1 hΩ hΩb D k) {x | x ∈ Ω ∧ D.u x = ((-k : ℝ) : EReal)}ᶜ = 0 := by
  have hset : {x | x ∈ Ω ∧ (D.neg hp1 hΩ).u x = (k : EReal)}ᶜ =
      {x | x ∈ Ω ∧ D.u x = ((-k : ℝ) : EReal)}ᶜ := by
    ext x
    simp only [mem_compl_iff, mem_ofPred_eq, RenormLimit.neg_u, Pi.neg_apply, EReal.coe_neg]
    constructor <;> intro h ⟨hxΩ, heq⟩ <;> apply h ⟨hxΩ, ?_⟩ <;>
      simpa using congrArg Neg.neg heq
  rw [← hset]
  exact lamPos_compl_eq_zero hp1 hΩ hΩb (D.neg hp1 hΩ) hk

/-- **Exact limit renormalized equation** for `(D.u, D.gradU, lamPos, lamNeg)` at every height
`k > 0` and every bounded `W_0^{1,p}(Ω)` test function `(φ, gradPhi)`. -/
public theorem renormLimit_eq [NeZero N] {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀Pos μ₀Neg : Measure (EuclideanSpace ℝ (Fin N))}
    (D : RenormLimit p Ω μ₀Pos μ₀Neg) {k : ℝ} (hk : 0 < k)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hφ : HasWeakDirichletGrad p Ω φ gradPhi) {Mφ : ℝ} (hMφ : 0 ≤ Mφ) (hφ_b : ∀ x, |φ x| ≤ Mφ) :
    (∫ x in {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < D.u y ∧ D.u y < (k : EReal)},
        ⟪pLaplaceVec p (D.gradU x), gradPhi x⟫_ℝ ∂volume) -
      (∫ x in Ω, φ x ∂(lamPos hp1 hΩ hΩb D k)) +
      (∫ x in Ω, φ x ∂(lamNeg hp1 hΩ hΩb D k)) =
    (∫ x in {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < D.u y ∧ D.u y < (k : EReal)}, φ x ∂μ₀Pos) -
      (∫ x in {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < D.u y ∧ D.u y < (k : EReal)}, φ x ∂μ₀Neg) := by
  have hgt_lp := (hasWeakDirichletGrad_iff.mp (D.hasWeakDirichletGrad_trunc k hk)).2.2.1
  have hgφ_lp := (hasWeakDirichletGrad_iff.mp hφ).2.2.1
  have hfl_int : Integrable (fun x ↦ ⟪pLaplaceVec p (D.gradTrunc k x), gradPhi x⟫_ℝ)
      (volume.restrict Ω) :=
    (integrable_inner_of_memLp hp1 hgφ_lp (memLp_pLaplaceVec_of_memLp hp1 hgt_lp)).congr
      (Eventually.of_forall fun x ↦ real_inner_comm _ _)
  have hTr_m : Measurable (fun x ↦ symmTruncEReal k (D.u x)) :=
    (continuous_symmTruncEReal hk.le).measurable.comp D.meas_u
  set S_k : Set (EuclideanSpace ℝ (Fin N)) :=
    {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < D.u y ∧ D.u y < (k : EReal)}
  have hSk_m : MeasurableSet S_k :=
    hΩ.measurableSet.inter ((measurableSet_lt measurable_const D.meas_u).inter
      (measurableSet_lt D.meas_u measurable_const))
  have hpl_props : ∀ m, ContDiff ℝ 1 (innerPlateau k (stepSeq k m)) ∧
      (∀ t, 0 ≤ innerPlateau k (stepSeq k m) t ∧ innerPlateau k (stepSeq k m) t ≤ 1) ∧
      (∀ t, k ≤ |t| → innerPlateau k (stepSeq k m) t = 0) ∧
      (∀ t, deriv (innerPlateau k (stepSeq k m)) t =
        -deriv (innerRampPos k (stepSeq k m)) t + deriv (innerRampPos k (stepSeq k m)) (-t)) := by
    intro m
    have hδ := stepSeq_pos hk m
    have hδk := stepSeq_lt_half hk m
    have hcd : ContDiff ℝ 1 (innerPlateau k (stepSeq k m)) :=
      (contDiff_const.sub (innerRampPos_contDiff k (stepSeq k m))).sub
        ((innerRampPos_contDiff k (stepSeq k m)).comp contDiff_neg)
    have hrng : ∀ t, 0 ≤ innerPlateau k (stepSeq k m) t ∧ innerPlateau k (stepSeq k m) t ≤ 1 := by
      intro t; dsimp only [innerPlateau]
      by_cases ht : 0 ≤ t
      · rw [innerRampPos_zero_of_le hδ (by linarith : -t ≤ k - stepSeq k m), sub_zero]
        exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
          sub_le_self 1 (Real.smoothTransition.nonneg _)⟩
      · rw [innerRampPos_zero_of_le hδ (by linarith : t ≤ k - stepSeq k m), sub_zero]
        exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
          sub_le_self 1 (Real.smoothTransition.nonneg _)⟩
    have hzero : ∀ t, k ≤ |t| → innerPlateau k (stepSeq k m) t = 0 := fun t ht ↦ by
      dsimp only [innerPlateau]
      rcases le_abs.mp ht with h1 | h1
      · rw [innerRampPos_one_of_le hδ h1, innerRampPos_zero_of_le hδ (by linarith)]; ring
      · rw [innerRampPos_zero_of_le hδ (by linarith), innerRampPos_one_of_le hδ h1]; ring
    have hder : ∀ t, deriv (innerPlateau k (stepSeq k m)) t =
        -deriv (innerRampPos k (stepSeq k m)) t + deriv (innerRampPos k (stepSeq k m)) (-t) := by
      intro t
      have hd1 := ((innerRampPos_contDiff k (stepSeq k m)).differentiable one_ne_zero t).hasDerivAt
      have hd2 := (((innerRampPos_contDiff k (stepSeq k m)).differentiable one_ne_zero
        (-t)).hasDerivAt).comp t (hasDerivAt_neg t)
      have hall : HasDerivAt (innerPlateau k (stepSeq k m))
          (0 - deriv (innerRampPos k (stepSeq k m)) t -
            deriv (innerRampPos k (stepSeq k m)) (-t) * -1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub hd1).sub hd2
      rw [hall.deriv]; ring
    exact ⟨hcd, hrng, hzero, hder⟩
  have hpl_pt : ∀ x, Tendsto (fun m ↦ innerPlateau k (stepSeq k m) (symmTruncEReal k (D.u x))) atTop
      (𝓝 (if ((-k : ℝ) : EReal) < D.u x ∧ D.u x < (k : EReal) then (1 : ℝ) else 0)) := fun x ↦ by
    by_cases hx : ((-k : ℝ) : EReal) < D.u x ∧ D.u x < (k : EReal)
    · simp only [hx, and_self, ↓reduceIte]
      have h1 : symmTruncEReal k (D.u x) < k := (symmTruncEReal_lt_iff hk (D.u x)).mpr hx.2
      have h2 : -k < symmTruncEReal k (D.u x) := (neg_lt_symmTruncEReal_iff hk (D.u x)).mpr hx.1
      have hev1 : ∀ᶠ m in atTop, stepSeq k m < k - symmTruncEReal k (D.u x) :=
        (tendsto_stepSeq_zero k).eventually (Iio_mem_nhds (sub_pos.mpr h1))
      have hev2 : ∀ᶠ m in atTop, stepSeq k m < k + symmTruncEReal k (D.u x) :=
        (tendsto_stepSeq_zero k).eventually (Iio_mem_nhds (by linarith))
      refine tendsto_const_nhds.congr' ((hev1.and hev2).mono fun m ⟨hm1, hm2⟩ ↦ ?_)
      dsimp only [innerPlateau]
      rw [innerRampPos_zero_of_le (stepSeq_pos hk m) (by linarith),
        innerRampPos_zero_of_le (stepSeq_pos hk m) (by linarith)]; ring
    · simp only [hx, ↓reduceIte]
      have hge : k ≤ |symmTruncEReal k (D.u x)| := by
        by_contra hlt; push Not at hlt
        rcases abs_lt.mp hlt with ⟨h1, h2⟩
        exact hx ⟨(neg_lt_symmTruncEReal_iff hk (D.u x)).mp h1,
          (symmTruncEReal_lt_iff hk (D.u x)).mp h2⟩
      exact tendsto_const_nhds.congr fun m ↦ ((hpl_props m).2.2.1 _ hge).symm
  have hT1 : Tendsto (fun m ↦ ∫ x in Ω, innerPlateau k (stepSeq k m) (symmTruncEReal k (D.u x)) *
        ⟪pLaplaceVec p (D.gradTrunc k x), gradPhi x⟫_ℝ ∂volume) atTop
      (𝓝 (∫ x in S_k, ⟪pLaplaceVec p (D.gradU x), gradPhi x⟫_ℝ ∂volume)) := by
    have hlim_eq : ∫ x in S_k, ⟪pLaplaceVec p (D.gradU x), gradPhi x⟫_ℝ ∂volume =
        ∫ x in Ω, (if ((-k : ℝ) : EReal) < D.u x ∧ D.u x < (k : EReal) then (1 : ℝ) else 0) *
          ⟪pLaplaceVec p (D.gradTrunc k x), gradPhi x⟫_ℝ ∂volume := by
      have hsub_Ω : S_k ⊆ Ω := fun _ h ↦ h.1
      rw [← inter_eq_right.mpr hsub_Ω, ← setIntegral_indicator hSk_m]
      refine setIntegral_congr_ae hΩ.measurableSet ?_
      filter_upwards [(ae_restrict_iff' hΩ.measurableSet).mp (D.gradTrunc_ae_strict k hk)]
        with x hgt hxΩ
      have hgt' := hgt hxΩ
      by_cases hx : ((-k : ℝ) : EReal) < D.u x ∧ D.u x < (k : EReal)
      · rw [indicator_of_mem (show x ∈ S_k from ⟨hxΩ, hx⟩), hgt']
        simp only [hx, and_self, ↓reduceIte, one_mul]
      · rw [indicator_of_notMem (show x ∉ S_k from fun h ↦ hx h.2)]
        simp only [hx, ↓reduceIte, zero_mul]
    rw [hlim_eq]
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖⟪pLaplaceVec p (D.gradTrunc k x), gradPhi x⟫_ℝ‖)
      (fun m ↦ ((hpl_props m).1.continuous.measurable.comp hTr_m).aestronglyMeasurable.mul
        hfl_int.aestronglyMeasurable)
      hfl_int.norm (fun m ↦ Eventually.of_forall fun x ↦ by
        have hr := (hpl_props m).2.1 (symmTruncEReal k (D.u x))
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hr.1, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) hr.2)
      (Eventually.of_forall fun x ↦ (hpl_pt x).mul_const _)
  have hT2_pos : Tendsto (fun m ↦ rampEnergy D k m φ) atTop
      (𝓝 (∫ x in Ω, φ x ∂(lamPos hp1 hΩ hΩb D k))) := by
    rw [integral_lamPos_eq_LPos hp1 hΩ hΩb D hk hφ hMφ hφ_b]
    exact tendsto_rampEnergy_eq_LPos hp1 hΩ D hk hφ hMφ hφ_b
  have hT2_neg : Tendsto (fun m ↦ rampEnergy (D.neg hp1 hΩ) k m φ) atTop
      (𝓝 (∫ x in Ω, φ x ∂(lamNeg hp1 hΩ hΩb D k))) := by
    rw [lamNeg_def, integral_lamPos_eq_LPos hp1 hΩ hΩb (D.neg hp1 hΩ) hk hφ hMφ hφ_b]
    exact tendsto_rampEnergy_eq_LPos hp1 hΩ (D.neg hp1 hΩ) hk hφ hMφ hφ_b
  have hT2 : Tendsto (fun m ↦ ∫ x in Ω, deriv (innerPlateau k (stepSeq k m))
        (symmTruncEReal k (D.u x)) * φ x * ‖D.gradTrunc k x‖ ^ p ∂volume) atTop
      (𝓝 (-(∫ x in Ω, φ x ∂(lamPos hp1 hΩ hΩb D k)) +
        (∫ x in Ω, φ x ∂(lamNeg hp1 hΩ hΩb D k)))) := by
    refine (hT2_pos.neg.add hT2_neg).congr fun m ↦ ?_
    have hiP : Integrable (fun x ↦ -(deriv (innerRampPos k (stepSeq k m))
        (symmTruncEReal k (D.u x)) * φ x * ‖D.gradTrunc k x‖ ^ p)) (volume.restrict Ω) :=
      (rampEnergy_integrable_of_isOpen hp1 hΩ D hk m
        (hasWeakDirichletGrad_iff.mp hφ).2.1.aestronglyMeasurable (fun x _ ↦ hφ_b x)).neg
    have hiN := rampEnergy_integrable_of_isOpen hp1 hΩ (D.neg hp1 hΩ) hk m
      (hasWeakDirichletGrad_iff.mp hφ).2.1.aestronglyMeasurable (fun x _ ↦ hφ_b x)
    dsimp only [rampEnergy]
    rw [← integral_neg, ← integral_add hiP hiN]
    refine setIntegral_congr_fun hΩ.measurableSet fun x hxΩ ↦ ?_
    simp only [(hpl_props m).2.2.2, RenormLimit.neg_u, RenormLimit.neg_gradTrunc,
      Pi.neg_apply, symmTruncEReal_neg hk.le, indicator_of_mem hxΩ, norm_neg]
    ring
  have hTμ : ∀ (ν : Measure (EuclideanSpace ℝ (Fin N))), IsFiniteMeasure (ν.restrict Ω) →
      IsPCapDiffuseOn p Ω ν →
      Tendsto (fun m ↦ ∫ x in Ω, innerPlateau k (stepSeq k m) (symmTruncEReal k (D.u x)) * φ x ∂ν)
        atTop (𝓝 (∫ x in S_k, φ x ∂ν)) := fun ν hνf hνd ↦ by
    have hφ_m := aestronglyMeasurable_of_hasWeakDirichletGrad_diffuse hφ hνf hνd
    have hlim_eq : ∫ x in S_k, φ x ∂ν =
        ∫ x in Ω, (if ((-k : ℝ) : EReal) < D.u x ∧ D.u x < (k : EReal) then (1 : ℝ) else 0) *
          φ x ∂ν := by
      have hsub_Ω : S_k ⊆ Ω := fun _ h ↦ h.1
      rw [← inter_eq_right.mpr hsub_Ω, ← setIntegral_indicator hSk_m]
      refine setIntegral_congr_fun hΩ.measurableSet fun x hxΩ ↦ ?_
      by_cases hx : ((-k : ℝ) : EReal) < D.u x ∧ D.u x < (k : EReal)
      · rw [indicator_of_mem (show x ∈ S_k from ⟨hxΩ, hx⟩)]
        simp only [hx, and_self, ↓reduceIte, one_mul]
      · rw [indicator_of_notMem (show x ∉ S_k from fun h ↦ hx h.2)]
        simp only [hx, ↓reduceIte, zero_mul]
    rw [hlim_eq]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Mφ)
      (fun m ↦ ((hpl_props m).1.continuous.measurable.comp hTr_m).aestronglyMeasurable.mul hφ_m)
      (integrable_const Mφ) (fun m ↦ Eventually.of_forall fun x ↦ by
        have hr := (hpl_props m).2.1 (symmTruncEReal k (D.u x))
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hr.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans (hφ_b x))
      (Eventually.of_forall fun x ↦ (hpl_pt x).mul_const (φ x))
  have hlim := tendsto_nhds_unique (hT1.add hT2)
    (((hTμ μ₀Pos D.finite_μ₀Pos D.diffuse_μ₀Pos).sub
      (hTμ μ₀Neg D.finite_μ₀Neg D.diffuse_μ₀Neg)).congr fun m ↦
      (D.renorm_compact hk (hpl_props m).1 (hpl_props m).2.2.1 hφ hMφ hφ_b).symm)
  linarith

end MeasuresSection

end TauCeti.PDE
