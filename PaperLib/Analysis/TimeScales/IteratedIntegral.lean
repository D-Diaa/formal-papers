/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.TimeScales.DynamicCalculus
public import PaperLib.Analysis.TimeScales.Periodic
public import PaperLib.Analysis.TimeScales.VectorCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import PaperLib.Analysis.TimeScales.GuseinovMeasure
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Vector Mean Value Inequality, Oriented Δ-Integration, and Iterated Time-Scale Integrals

This module extends vector-valued Hilger $\Delta$-calculus and oriented Lebesgue–Bochner
$\Delta$-integration (`TimeScale.signedDeltaIntegral`) on an arbitrary time scale `𝕋` under
standard Lean axioms:

1. **Scaled-integer vector $\Delta$-derivative and mean value inequality**:
   `TimeScale.hasVecDeltaDerivAt_scaledInt`, `TimeScale.vecDeltaDeriv_scaledInt`,
   `TimeScale.norm_sub_le_of_norm_vecDeltaDeriv_le`,
   `TimeScale.norm_sub_le_of_norm_vecDeltaDeriv_le_const`,
   `TimeScale.eq_of_hasVecDeltaDerivAt_zero_on_Icc`, and
   `TimeScale.eq_of_hasVecDeltaDerivAt_zero`.
2. **Bochner integrability, linearity, concrete reductions, and Fundamental Theorem of
   $\Delta$-Calculus**:
   `TimeScale.IsRdContinuousOn.integrableOn_deltaMeasure_Ico`,
   `TimeScale.signedDeltaIntegral_of_le_eq_deltaIntegral`, congruence/linearity/order lemmas,
   `TimeScale.signedDeltaIntegral_sigma`, `TimeScale.signedDeltaIntegral_real_eq`,
   `TimeScale.signedDeltaIntegral_scaledInt_eq`, `TimeScale.signedDeltaIntegral_int_eq`,
   `TimeScale.signedDeltaIntegral_eq_sum_of_Icc_finset`,
   `TimeScale.IsDiscrete.signedDeltaIntegral_eq_sum`, continuity and vector FTC Part I & II
   (`TimeScale.hasVecDeltaDerivAt_signedDeltaIntegral`,
   `TimeScale.signedDeltaIntegral_vecDeltaDeriv_eq_sub`), and uniform-limit exchange
   (`TimeScale.tendsto_signedDeltaIntegral_of_tendstoUniformlyOn`).
3. **Monotone/antitone comparison, iterated $\Delta$-integrals, and time-scale monomials**:
   `TimeScale.signedDeltaIntegral_le_intervalIntegral_of_monotoneOn`,
   `TimeScale.intervalIntegral_le_signedDeltaIntegral_of_antitoneOn`,
   `TimeScale.iterDeltaIntegral`, `TimeScale.monomial`,
   `TimeScale.norm_iterDeltaIntegral_le`, `TimeScale.monomial_nonneg`,
   `TimeScale.monomial_le`, and `TimeScale.iterDeltaIntegral_eq_zero_of_ncard_lt`.
-/

public section

open Set Filter Topology MeasureTheory
open scoped Interval ENNReal

namespace TimeScale

/-! ### 1. Scaled-Integer Vector Δ-Derivative and Mean Value Inequality -/

section ScaledIntAndMVI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On `TimeScale.scaledInt h hh`, every function `f : ℝ → E` has vector `Δ`-derivative
`h⁻¹ • (f (k * h + h) - f (k * h))` at `k * h`. -/
theorem hasVecDeltaDerivAt_scaledInt {h : ℝ} (hh : 0 < h) (f : ℝ → E) (k : ℤ) :
    PaperLib.TimeScale.HasVecDeltaDerivAt (scaledInt h hh) f
      (h⁻¹ • (f ((k : ℝ) * h + h) - f ((k : ℝ) * h))) ((k : ℝ) * h) := by
  have hper : (scaledInt h hh).IsPeriodic h := by
    simpa using isPeriodic_scaledInt hh (m := 1) zero_lt_one
  have ht : (k : ℝ) * h ∈ (scaledInt h hh).kappaTop := by
    rw [hper.kappaTop_eq_carrier]
    exact mul_mem_scaledInt h hh k
  have hsig : (scaledInt h hh).sigma ((k : ℝ) * h) = (k : ℝ) * h + h := by
    rw [sigma_scaledInt]
    push_cast
    ring
  rw [PaperLib.TimeScale.hasVecDeltaDerivAt_iff_of_lt_sigma ht (by linarith)]
  have hdisc : DiscreteTopology (scaledInt h hh) := isDiscrete_iff.mp (isDiscrete_scaledInt h hh)
  have hcont : ContinuousOn f (scaledInt h hh : Set ℝ) :=
    continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology
  exact ⟨hcont _ (mul_mem_scaledInt h hh k), by rw [mu_scaledInt, hsig]⟩

/-- Evaluation of `vecDeltaDeriv` on `TimeScale.scaledInt h hh`. -/
@[simp]
theorem vecDeltaDeriv_scaledInt {h : ℝ} (hh : 0 < h) (f : ℝ → E) (k : ℤ) :
    PaperLib.TimeScale.vecDeltaDeriv (scaledInt h hh) f ((k : ℝ) * h) =
      h⁻¹ • (f ((k : ℝ) * h + h) - f ((k : ℝ) * h)) :=
  (hasVecDeltaDerivAt_scaledInt hh f k).vecDeltaDeriv_eq

/-- Time-scale mean value inequality on `𝕋.Icc a b` (`a, b ∈ 𝕋`, `a ≤ b`): if `g : ℝ → E` and
`h : ℝ → ℝ` are continuous on `𝕋.Icc a b`, and at every `t ∈ 𝕋.Ico a b` admit vector
`Δ`-derivatives `g' t` and `h' t` satisfying `‖g' t‖ ≤ h' t`, then `‖g b - g a‖ ≤ h b - h a`. -/
theorem norm_sub_le_of_norm_vecDeltaDeriv_le {𝕋 : TimeScale} {a b : ℝ}
    (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) (hab : a ≤ b) {g g' : ℝ → E} {h h' : ℝ → ℝ}
    (hg_cont : ContinuousOn g (𝕋.Icc a b)) (hh_cont : ContinuousOn h (𝕋.Icc a b))
    (hderiv : ∀ t ∈ 𝕋.Ico a b,
      PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 g (g' t) t ∧
        PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 h (h' t) t ∧ ‖g' t‖ ≤ h' t) :
    ‖g b - g a‖ ≤ h b - h a := by
  have heps : ∀ ε > 0, ∀ t ∈ 𝕋.Icc a b, ‖g t - g a‖ ≤ (h t - h a) + ε * (t - a) := by
    intro ε hε
    refine 𝕋.induction_Icc ha hb hab (P := fun t ↦ ‖g t - g a‖ ≤ (h t - h a) + ε * (t - a))
      (by simp) ?_ ?_ ?_
    · intro t ht hrs hPt
      rcases hderiv t ht with ⟨hgt, hht, hle⟩
      have hmu_nn : 0 ≤ 𝕋.mu t := 𝕋.mu_nonneg t
      have hgsig : g (𝕋.sigma t) - g a = (g t - g a) + 𝕋.mu t • g' t := by
        rw [hgt.sigma_apply]
        abel
      have hhsig : h (𝕋.sigma t) = h t + 𝕋.mu t * h' t := hht.sigma_apply
      have hstep : ‖g (𝕋.sigma t) - g a‖ ≤ (h (𝕋.sigma t) - h a) + ε * (t - a) :=
        calc ‖g (𝕋.sigma t) - g a‖
            ≤ ‖g t - g a‖ + ‖𝕋.mu t • g' t‖ := by rw [hgsig]; exact norm_add_le _ _
          _ = ‖g t - g a‖ + 𝕋.mu t * ‖g' t‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hmu_nn]
          _ ≤ ((h t - h a) + ε * (t - a)) + 𝕋.mu t * h' t :=
              add_le_add hPt (mul_le_mul_of_nonneg_left hle hmu_nn)
          _ = (h (𝕋.sigma t) - h a) + ε * (t - a) := by rw [hhsig]; ring
      linarith [mul_le_mul_of_nonneg_left hrs.2.le hε.le]
    · intro t ht hrd hPt
      rcases hderiv t ht with ⟨hgt, hht, hle⟩
      have hsig_eq : 𝕋.sigma t = t := hrd.sigma_eq
      rcases (PaperLib.TimeScale.hasVecDeltaDerivAt_iff.mp hgt).2 (ε / 2) (half_pos hε) with
        ⟨δ₁, hδ₁, hbg⟩
      rcases (PaperLib.TimeScale.hasVecDeltaDerivAt_iff.mp hht).2 (ε / 2) (half_pos hε) with
        ⟨δ₂, hδ₂, hbh⟩
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun τ hτ hlt hτδ ↦ ?_⟩
      have hτT : τ ∈ 𝕋 := (mem_Icc.mp hτ).2.2
      have hpos : 0 < τ - t := sub_pos.mpr hlt
      have hd₁ : |τ - t| < δ₁ := by rw [abs_of_pos hpos]; linarith [min_le_left δ₁ δ₂]
      have hd₂ : |τ - t| < δ₂ := by rw [abs_of_pos hpos]; linarith [min_le_right δ₁ δ₂]
      have hg_est := hbg τ hτT hd₁
      have hh_est := hbh τ hτT hd₂
      rw [hsig_eq, abs_sub_comm t τ, abs_of_pos hpos] at hg_est hh_est
      have hrew : ‖(g τ - g t) - (τ - t) • g' t‖ = ‖(g t - g τ) - (t - τ) • g' t‖ := by
        rw [← norm_neg]
        congr 1
        rw [show τ - t = -(t - τ) by ring, neg_smul]
        abel
      have hg_step : ‖g τ - g t‖ ≤ (τ - t) * h' t + (ε / 2) * (τ - t) := by
        have h1 : ‖g τ - g t‖ ≤ ‖(g τ - g t) - (τ - t) • g' t‖ + ‖(τ - t) • g' t‖ := by
          simpa only [sub_add_cancel] using norm_add_le ((g τ - g t) - (τ - t) • g' t)
            ((τ - t) • g' t)
        rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos hpos] at h1
        linarith [mul_le_mul_of_nonneg_left hle hpos.le]
      have hh_step : (τ - t) * h' t ≤ (h τ - h t) + (ε / 2) * (τ - t) := by
        rw [Real.norm_eq_abs, smul_eq_mul] at hh_est
        linarith [(abs_le.mp hh_est).2]
      have htri : ‖g τ - g a‖ ≤ ‖g t - g a‖ + ‖g τ - g t‖ := by
        rw [show g τ - g a = (g t - g a) + (g τ - g t) by abel]
        exact norm_add_le _ _
      linarith
    · intro t ht hld hbefore
      rcases mem_Ioc.mp ht with ⟨hat, htb, htT⟩
      have ht_Icc : t ∈ 𝕋.Icc a b := mem_Icc.mpr ⟨hat.le, htb, htT⟩
      have hsub : 𝕋.Ico a t ⊆ 𝕋.Icc a b := fun s hs ↦ by
        rcases mem_Ico.mp hs with ⟨has, hst, hsT⟩
        exact mem_Icc.mpr ⟨has, hst.le.trans htb, hsT⟩
      have hneBot : (𝓝[𝕋.Ico a t] t).NeBot := by
        refine nhdsWithin_neBot.mpr fun U hU ↦ ?_
        rcases Metric.mem_nhds_iff.mp hU with ⟨r, hr, hball⟩
        obtain ⟨s, hsT, hsr, hst⟩ :=
          (isLeftDense_iff_forall_exists.mp hld).2 (min r (t - a)) (lt_min hr (sub_pos.mpr hat))
        refine ⟨s, hball ?_, mem_Ico.mpr ⟨by linarith [min_le_right r (t - a)], hst, hsT⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hst)]
        linarith [min_le_left r (t - a)]
      exact le_of_tendsto_of_tendsto
        ((((hg_cont t ht_Icc).mono hsub).sub continuousWithinAt_const).norm)
        ((((hh_cont t ht_Icc).mono hsub).sub continuousWithinAt_const).add
          (continuousWithinAt_const.mul (continuousWithinAt_id.sub continuousWithinAt_const)))
        (eventually_nhdsWithin_of_forall hbefore)
  have hb_Icc : b ∈ 𝕋.Icc a b := mem_Icc.mpr ⟨hab, le_rfl, hb⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · by_contra hgt
    push Not at hgt
    set ε := (‖g b - g a‖ - (h b - h a)) / (2 * (b - a))
    have hε : 0 < ε := div_pos (sub_pos.mpr hgt) (by linarith)
    have hbound := heps ε hε b hb_Icc
    have hmul : ε * (b - a) = (‖g b - g a‖ - (h b - h a)) / 2 := by
      dsimp [ε]
      field_simp
    linarith

/-- Constant-bound specialization of the time-scale mean value inequality on `𝕋.Icc a b`. -/
theorem norm_sub_le_of_norm_vecDeltaDeriv_le_const {𝕋 : TimeScale} {a b C : ℝ}
    (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) (hab : a ≤ b) {g g' : ℝ → E}
    (hg_cont : ContinuousOn g (𝕋.Icc a b))
    (hg' : ∀ t ∈ 𝕋.Ico a b, PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 g (g' t) t)
    (hle : ∀ t ∈ 𝕋.Ico a b, ‖g' t‖ ≤ C) :
    ‖g b - g a‖ ≤ C * (b - a) := by
  have h := norm_sub_le_of_norm_vecDeltaDeriv_le ha hb hab hg_cont
    (h := fun x : ℝ ↦ C * x) (h' := fun _ ↦ C) (continuousOn_const.mul continuousOn_id)
    fun t ht ↦ ⟨hg' t ht,
      by simpa using
        (PaperLib.TimeScale.hasVecDeltaDerivAt_id (hg' t ht).mem_kappaTop).const_smul C,
      hle t ht⟩
  linarith

/-- If `g : ℝ → E` is continuous on `𝕋.Icc a b` (`a ∈ 𝕋`) and has zero vector `Δ`-derivative on
`𝕋.Ico a b`, then `g t = g a` for all `t ∈ 𝕋.Icc a b`. -/
theorem eq_of_hasVecDeltaDerivAt_zero_on_Icc {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋) {g : ℝ → E}
    (hg_cont : ContinuousOn g (𝕋.Icc a b))
    (hg' : ∀ t ∈ 𝕋.Ico a b, PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 g 0 t) :
    ∀ t ∈ 𝕋.Icc a b, g t = g a := by
  intro t ht
  rcases mem_Icc.mp ht with ⟨hat, htb, htT⟩
  have hsub_Icc : 𝕋.Icc a t ⊆ 𝕋.Icc a b := 𝕋.Icc_subset_Icc_of_le le_rfl htb
  have hsub_Ico : 𝕋.Ico a t ⊆ 𝕋.Ico a b := 𝕋.Ico_subset_Ico_of_le le_rfl htb
  have hle := norm_sub_le_of_norm_vecDeltaDeriv_le ha htT hat (hg_cont.mono hsub_Icc)
    continuousOn_const (g' := fun _ ↦ 0) (h := fun _ ↦ 0) (h' := fun _ ↦ 0) fun s hs ↦
      ⟨hg' s (hsub_Ico hs),
        PaperLib.TimeScale.hasVecDeltaDerivAt_const (hg' s (hsub_Ico hs)).mem_kappaTop (0 : ℝ),
        by simp⟩
  rw [sub_self] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- If `g : ℝ → E` is continuous on `𝕋.Icc a b` (`a, b ∈ 𝕋`, `a ≤ b`) and has zero vector
`Δ`-derivative on `𝕋.Ico a b`, then `g b = g a`. -/
theorem eq_of_hasVecDeltaDerivAt_zero {𝕋 : TimeScale} {a b : ℝ}
    (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) (hab : a ≤ b) {g : ℝ → E}
    (hg_cont : ContinuousOn g (𝕋.Icc a b))
    (hg' : ∀ t ∈ 𝕋.Ico a b, PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 g 0 t) :
    g b = g a :=
  eq_of_hasVecDeltaDerivAt_zero_on_Icc ha hg_cont hg' b (mem_Icc.mpr ⟨hab, le_rfl, hb⟩)

end ScaledIntAndMVI

/-! ### 2. Restriction Measure Identity and Integrability of `IsRdContinuousOn` -/

section RestrictionMeasure

private lemma sigma_restrictIcc_eq' {𝕋 : TimeScale} {a b t : ℝ} (hb : b ∈ 𝕋)
    (hne : (𝕋.Icc a b).Nonempty) (ht : t ∈ 𝕋.Ico a b) :
    (𝕋.restrictIcc a b hne).sigma t = 𝕋.sigma t := by
  have hlt : t < b := (mem_Ico.mp ht).2.1
  have hab : a ≤ b := (mem_Ico.mp ht).1.trans hlt.le
  have hb' : b ∈ 𝕋.restrictIcc a b hne := mem_restrictIcc.mpr ⟨hab, le_rfl, hb⟩
  have hsig_le : 𝕋.sigma t ≤ b := sigma_le_of_mem_of_lt hb hlt
  have hsig_mem : 𝕋.sigma t ∈ 𝕋.restrictIcc a b hne :=
    mem_restrictIcc.mpr ⟨(mem_Ico.mp ht).1.trans (𝕋.le_sigma t), hsig_le,
      sigma_mem (mem_Ico.mp ht).2.2⟩
  refine le_antisymm ?_ ?_
  · rcases eq_or_lt_of_le (𝕋.le_sigma t) with h_eq | h_lt
    · rw [← h_eq]
      have hnd : ¬ (𝕋.restrictIcc a b hne).IsRightScattered t := by
        intro hrs
        have hlt_sig : t < (𝕋.restrictIcc a b hne).sigma t := hrs.2
        have hsub : 𝕋.sigma t ≤ (𝕋.restrictIcc a b hne).sigma t := by
          rw [sigma_eq_sInf_of_exists ⟨b, hb, hlt⟩, sigma_eq_sInf_of_exists ⟨b, hb', hlt⟩]
          exact csInf_le_csInf ⟨t, fun _ hs ↦ hs.2.le⟩ ⟨b, hb', hlt⟩
            fun s hs ↦ ⟨(mem_restrictIcc.mp hs.1).2.2, hs.2⟩
        have hge : ∀ s ∈ 𝕋, t < s → (𝕋.restrictIcc a b hne).sigma t ≤ s := fun s hs hts ↦ by
          by_cases hsb : s ≤ b
          · exact sigma_le_of_mem_of_lt
              (mem_restrictIcc.mpr ⟨(mem_Ico.mp ht).1.trans hts.le, hsb, hs⟩) hts
          · exact (sigma_le_of_mem_of_lt hb' hlt).trans (le_of_not_ge hsb)
        have : (𝕋.restrictIcc a b hne).sigma t ≤ 𝕋.sigma t := by
          rw [sigma_eq_sInf_of_exists ⟨b, hb, hlt⟩]
          exact le_csInf ⟨b, hb, hlt⟩ fun s hs ↦ hge s hs.1 hs.2
        linarith
      exact not_lt.mp fun h ↦ hnd ⟨mem_restrictIcc.mpr ⟨(mem_Ico.mp ht).1, hlt.le,
        (mem_Ico.mp ht).2.2⟩, h⟩
    · exact sigma_le_of_mem_of_lt hsig_mem h_lt
  · rw [sigma_eq_sInf_of_exists ⟨b, hb, hlt⟩, sigma_eq_sInf_of_exists ⟨b, hb', hlt⟩]
    exact csInf_le_csInf ⟨t, fun _ hs ↦ hs.2.le⟩ ⟨b, hb', hlt⟩
      fun s hs ↦ ⟨(mem_restrictIcc.mp hs.1).2.2, hs.2⟩

private lemma deltaMeasure_restrictIcc_eq {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋)
    (hab : a ≤ b) :
    (𝕋.restrictIcc a b ⟨a, mem_Icc.mpr ⟨le_rfl, hab, ha⟩⟩).deltaMeasure =
      𝕋.deltaMeasure.restrict (𝕋.Ico a b) := by
  have hne : (𝕋.Icc a b).Nonempty := ⟨a, mem_Icc.mpr ⟨le_rfl, hab, ha⟩⟩
  let 𝕋' := 𝕋.restrictIcc a b hne
  have hIcc_eq : (𝕋' : Set ℝ) = 𝕋.Ico a b ∪ {b} := by
    ext x
    simp only [𝕋', restrictIcc_def, mem_Icc, mem_Ico, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hax, hxb, hxT⟩
      rcases eq_or_lt_of_le hxb with rfl | hlt
      · exact Or.inr rfl
      · exact Or.inl ⟨hax, hlt, hxT⟩
    · rintro (⟨hax, hlt, hxT⟩ | rfl)
      · exact ⟨hax, hlt.le, hxT⟩
      · exact ⟨hab, le_rfl, hb⟩
  have hvol : volume.restrict (𝕋' : Set ℝ) =
    (volume.restrict (𝕋 : Set ℝ)).restrict (𝕋.Ico a b) := by
    have hdisj : Disjoint (𝕋.Ico a b) {b} :=
      Disjoint.symm (Set.disjoint_singleton_left.mpr fun h ↦ (mem_Ico.mp h).2.1.ne rfl)
    rw [Measure.restrict_restrict (𝕋.measurableSet_Ico a b),
      Set.inter_eq_left.mpr (𝕋.Ico_subset_carrier a b), hIcc_eq,
      Measure.restrict_union hdisj (measurableSet_singleton b),
      Measure.restrict_eq_zero.mpr Real.volume_singleton, add_zero]
  have hsig_eq : ∀ t ∈ 𝕋.Ico a b, 𝕋'.sigma t = 𝕋.sigma t :=
    fun t ht ↦ sigma_restrictIcc_eq' hb hne ht
  have hmu_eq : ∀ t ∈ 𝕋.Ico a b, 𝕋'.mu t = 𝕋.mu t := fun t ht ↦ by
    rw [mu_def, mu_def, hsig_eq t ht]
  have hrs_iff : ∀ t : ℝ, t ∈ 𝕋'.rightScatteredSet ↔ t ∈ 𝕋.rightScatteredSet ∧ t ∈ 𝕋.Ico a b := by
    intro t
    constructor
    · intro ht
      rcases mem_restrictIcc.mp ht.1 with ⟨hat, htb, htT⟩
      have hlt_b : t < b := by
        rcases eq_or_lt_of_le htb with htb_eq | hlt
        · have hsig_b : 𝕋'.sigma t = t :=
            sigma_eq_self_of_forall_le fun s hs ↦ (mem_restrictIcc.mp hs).2.1.trans_eq htb_eq.symm
          have hlt2 := ht.2
          rw [hsig_b] at hlt2
          exact absurd hlt2 (lt_irrefl t)
        · exact hlt
      have ht_Ico : t ∈ 𝕋.Ico a b := mem_Ico.mpr ⟨hat, hlt_b, htT⟩
      exact ⟨⟨htT, hsig_eq t ht_Ico ▸ ht.2⟩, ht_Ico⟩
    · rintro ⟨ht_rs, ht_Ico⟩
      refine ⟨mem_restrictIcc.mpr ⟨(mem_Ico.mp ht_Ico).1, (mem_Ico.mp ht_Ico).2.1.le, ht_rs.1⟩, ?_⟩
      rw [hsig_eq t ht_Ico]
      exact ht_rs.2
  ext A hA
  rw [Measure.restrict_apply hA, deltaMeasure_def, deltaMeasure_def, add_apply, add_apply, hvol,
    Measure.restrict_apply hA]
  congr 1
  rw [Measure.sum_apply_of_countable, Measure.sum_apply_of_countable]
  have hmeas_inter : MeasurableSet (A ∩ 𝕋.Ico a b) := hA.inter (𝕋.measurableSet_Ico a b)
  let F : 𝕋'.rightScatteredSet → ℝ≥0∞ := fun t ↦ (ENNReal.ofReal (𝕋'.mu t.1) • Measure.dirac t.1) A
  let G : 𝕋.rightScatteredSet → ℝ≥0∞ :=
    fun t ↦ (ENNReal.ofReal (𝕋.mu t.1) • Measure.dirac t.1) (A ∩ 𝕋.Ico a b)
  change (∑' t : 𝕋'.rightScatteredSet, F t) = ∑' t : 𝕋.rightScatteredSet, G t
  have hmem_of_G_ne : ∀ t : 𝕋.rightScatteredSet, G t ≠ 0 → t.1 ∈ A ∩ 𝕋.Ico a b := by
    intro t ht
    by_contra hnot
    apply ht
    simp [G, Measure.dirac_apply' _ hmeas_inter, hnot]
  let idx : (Function.support G) → 𝕋'.rightScatteredSet := fun x ↦
    ⟨x.1.1, (hrs_iff x.1.1).mpr ⟨x.1.2, (hmem_of_G_ne x.1 x.2).2⟩⟩
  refine tsum_eq_tsum_of_ne_zero_bij idx (fun x y hxy ↦ ?_) (fun t ht ↦ ?_) (fun x ↦ ?_)
  · exact Subtype.ext (Subtype.ext (congrArg (fun z : 𝕋'.rightScatteredSet ↦ z.1) hxy))
  · have ht_Ico : t.1 ∈ 𝕋.Ico a b := ((hrs_iff t.1).mp t.2).2
    have ht_rs : t.1 ∈ 𝕋.rightScatteredSet := ((hrs_iff t.1).mp t.2).1
    have htA : t.1 ∈ A := by
      by_contra hnot
      apply ht
      simp [F, Measure.dirac_apply' _ hA, hnot]
    have hg_ne : G ⟨t.1, ht_rs⟩ ≠ 0 := by
      intro h0
      apply ht
      dsimp only [F]
      rw [hmu_eq t.1 ht_Ico, smul_apply, Measure.dirac_apply' _ hA, Set.indicator_of_mem htA]
      simpa [G, Measure.dirac_apply' _ hmeas_inter, htA, ht_Ico] using h0
    exact ⟨⟨⟨t.1, ht_rs⟩, hg_ne⟩, Subtype.ext rfl⟩
  · have hx_inter := hmem_of_G_ne x.1 x.2
    dsimp only [idx, F, G]
    rw [hmu_eq x.1.1 hx_inter.2, smul_apply, smul_apply, Measure.dirac_apply' _ hA,
      Measure.dirac_apply' _ hmeas_inter, Set.indicator_of_mem hx_inter.1,
      Set.indicator_of_mem hx_inter]

/-- Every function `f : ℝ → E` that is `rd`-continuous on `𝕋.Icc a b` (`a, b ∈ 𝕋`, `a ≤ b`) is
Bochner integrable on `𝕋.Ico a b` with respect to `𝕋.deltaMeasure`. -/
theorem IsRdContinuousOn.integrableOn_deltaMeasure_Ico {E : Type*} [NormedAddCommGroup E]
    {𝕋 : TimeScale} {f : ℝ → E} {a b : ℝ}
    (hf : PaperLib.TimeScale.IsRdContinuousOn 𝕋 f (𝕋.Icc a b))
    (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) (hab : a ≤ b) :
    IntegrableOn f (𝕋.Ico a b) 𝕋.deltaMeasure := by
  let hne : (𝕋.Icc a b).Nonempty := ⟨a, mem_Icc.mpr ⟨le_rfl, hab, ha⟩⟩
  let 𝕋' := 𝕋.restrictIcc a b hne
  have hIcc_inter : 𝕋.Icc a b ∩ (𝕋 : Set ℝ) = 𝕋.Icc a b :=
    Set.inter_eq_left.mpr (𝕋.Icc_subset_carrier a b)
  have hf' : 𝕋'.IsRdContinuous f := by
    rw [isRdContinuous_iff]
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · obtain ⟨ht_rd, hat, htb⟩ := isRightDense_of_restrictIcc ht
      have ht_Icc : t ∈ 𝕋.Icc a b := mem_Icc.mpr ⟨hat, htb.le, ht_rd.1⟩
      have hne_r : (𝓝[𝕋.Icc a b ∩ (𝕋 : Set ℝ) ∩ Set.Ioi t] t).NeBot := by
        rw [hIcc_inter]
        exact PaperLib.TimeScale.neBot_nhdsWithin_Icc_inter_Ioi_of_isRightDense ht_rd hat htb
      have hc := hf.continuousWithinAt ⟨ht_Icc, ht_rd.1⟩ hne_r
      rwa [restrictIcc_def, ← hIcc_inter]
    · obtain ⟨ht_ld, hat, htb⟩ := isLeftDense_of_restrictIcc ht
      have ht_Icc : t ∈ 𝕋.Icc a b := mem_Icc.mpr ⟨hat.le, htb, ht_ld.1⟩
      have hne_l : (𝓝[𝕋.Icc a b ∩ (𝕋 : Set ℝ) ∩ Set.Iio t] t).NeBot := by
        rw [hIcc_inter]
        exact PaperLib.TimeScale.neBot_nhdsWithin_Icc_inter_Iio_of_isLeftDense ht_ld hat htb
      have hl := hf.exists_tendsto_left ⟨ht_Icc, ht_ld.1⟩ hne_l
      rwa [restrictIcc_def, ← hIcc_inter]
  have ha' : a ∈ 𝕋' := mem_restrictIcc.mpr ⟨le_rfl, hab, ha⟩
  have hb' : b ∈ 𝕋' := mem_restrictIcc.mpr ⟨hab, le_rfl, hb⟩
  have hint' : IntegrableOn f (𝕋'.Ico a b) 𝕋'.deltaMeasure :=
    hf'.integrableOn_deltaMeasure_Ico ha' hb'
  have hsub' : (𝕋' : Set ℝ) ⊆ Set.Icc a b := fun x hx ↦
    let ⟨h1, h2, _⟩ := mem_restrictIcc.mp hx; ⟨h1, h2⟩
  rw [IntegrableOn, deltaMeasure_restrict_Ico_eq_self hb' hsub',
    deltaMeasure_restrictIcc_eq ha hb hab] at hint'
  exact hint'

end RestrictionMeasure

/-! ### 3. Algebraic, Order, and Concrete Reduction Lemmas for `signedDeltaIntegral` -/

section SignedIntegralExtensions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- When `a ≤ b`, `𝕋.signedDeltaIntegral a b f` coincides with `𝕋.deltaIntegral a b f`. -/
theorem signedDeltaIntegral_of_le_eq_deltaIntegral {𝕋 : TimeScale} {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → ℝ) :
    𝕋.signedDeltaIntegral a b f = 𝕋.deltaIntegral a b f := by
  rw [signedDeltaIntegral_of_le hab, deltaIntegral_def]

/-- Congruence of `signedDeltaIntegral` under pointwise equality on `𝕋.Ico a b` (`a ≤ b`). -/
theorem signedDeltaIntegral_congr_Ico {𝕋 : TimeScale} {f g : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (heq : Set.EqOn f g (𝕋.Ico a b)) :
    𝕋.signedDeltaIntegral a b f = 𝕋.signedDeltaIntegral a b g := by
  rw [signedDeltaIntegral_of_le hab, signedDeltaIntegral_of_le hab]
  exact setIntegral_congr_fun (𝕋.measurableSet_Ico a b) heq

/-- Additivity of `signedDeltaIntegral` in the integrand when `a ≤ b`. -/
theorem signedDeltaIntegral_add_of_le {𝕋 : TimeScale} {a b : ℝ} (hab : a ≤ b) {f g : ℝ → E}
    (hf : IntegrableOn f (𝕋.Ico a b) 𝕋.deltaMeasure)
    (hg : IntegrableOn g (𝕋.Ico a b) 𝕋.deltaMeasure) :
    𝕋.signedDeltaIntegral a b (fun t ↦ f t + g t) =
      𝕋.signedDeltaIntegral a b f + 𝕋.signedDeltaIntegral a b g := by
  rw [signedDeltaIntegral_of_le hab, signedDeltaIntegral_of_le hab, signedDeltaIntegral_of_le hab]
  exact integral_add hf hg

/-- Subtraction of integrands in `signedDeltaIntegral` when `a ≤ b`. -/
theorem signedDeltaIntegral_sub_of_le {𝕋 : TimeScale} {a b : ℝ} (hab : a ≤ b) {f g : ℝ → E}
    (hf : IntegrableOn f (𝕋.Ico a b) 𝕋.deltaMeasure)
    (hg : IntegrableOn g (𝕋.Ico a b) 𝕋.deltaMeasure) :
    𝕋.signedDeltaIntegral a b (fun t ↦ f t - g t) =
      𝕋.signedDeltaIntegral a b f - 𝕋.signedDeltaIntegral a b g := by
  rw [signedDeltaIntegral_of_le hab, signedDeltaIntegral_of_le hab, signedDeltaIntegral_of_le hab]
  exact integral_sub hf hg

/-- Scalar multiplication in `signedDeltaIntegral`. -/
theorem signedDeltaIntegral_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] [SMulCommClass ℝ 𝕜 E] (𝕋 : TimeScale) (a b : ℝ) (c : 𝕜) (f : ℝ → E) :
    𝕋.signedDeltaIntegral a b (fun t ↦ c • f t) = c • 𝕋.signedDeltaIntegral a b f := by
  rcases le_or_gt a b with hab | hba
  · rw [signedDeltaIntegral_of_le hab, signedDeltaIntegral_of_le hab]
    exact MeasureTheory.integral_smul c f
  · rw [signedDeltaIntegral_of_lt hba, signedDeltaIntegral_of_lt hba,
      MeasureTheory.integral_smul c f, smul_neg]

/-- Constant scalar multiplication for real-valued `signedDeltaIntegral`. -/
theorem signedDeltaIntegral_const_mul (𝕋 : TimeScale) (a b c : ℝ) (f : ℝ → ℝ) :
    𝕋.signedDeltaIntegral a b (fun t ↦ c * f t) = c * 𝕋.signedDeltaIntegral a b f := by
  simpa [smul_eq_mul] using signedDeltaIntegral_smul 𝕋 a b c f

/-- Nonnegativity of `signedDeltaIntegral` for nonnegative integrands on `𝕋.Ico a b` (`a ≤ b`). -/
theorem signedDeltaIntegral_nonneg {𝕋 : TimeScale} {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ∀ t ∈ 𝕋.Ico a b, 0 ≤ f t) :
    0 ≤ 𝕋.signedDeltaIntegral a b f := by
  rw [signedDeltaIntegral_of_le_eq_deltaIntegral hab]
  exact deltaIntegral_nonneg hf

/-- Monotonicity of `signedDeltaIntegral` for real-valued integrable functions (`a ≤ b`). -/
theorem signedDeltaIntegral_le_of_le {𝕋 : TimeScale} {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : IntegrableOn f (𝕋.Ico a b) 𝕋.deltaMeasure)
    (hg : IntegrableOn g (𝕋.Ico a b) 𝕋.deltaMeasure)
    (hfg : ∀ t ∈ 𝕋.Ico a b, f t ≤ g t) :
    𝕋.signedDeltaIntegral a b f ≤ 𝕋.signedDeltaIntegral a b g := by
  rw [signedDeltaIntegral_of_le_eq_deltaIntegral hab,
    signedDeltaIntegral_of_le_eq_deltaIntegral hab]
  exact deltaIntegral_mono hf hg hfg

/-- Domination inequality `‖𝕋.signedDeltaIntegral a b f‖ ≤ 𝕋.signedDeltaIntegral a b g`
when `a ≤ b` and `‖f t‖ ≤ g t` on `𝕋.Ico a b`. -/
theorem norm_signedDeltaIntegral_le_of_le {𝕋 : TimeScale} {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → E} {g : ℝ → ℝ} (hg : IntegrableOn g (𝕋.Ico a b) 𝕋.deltaMeasure)
    (hle : ∀ t ∈ 𝕋.Ico a b, ‖f t‖ ≤ g t) :
    ‖𝕋.signedDeltaIntegral a b f‖ ≤ 𝕋.signedDeltaIntegral a b g := by
  rw [signedDeltaIntegral_of_le hab, signedDeltaIntegral_of_le hab]
  refine norm_integral_le_of_norm_le hg ?_
  filter_upwards [ae_restrict_mem (𝕋.measurableSet_Ico a b)] with t ht
  exact hle t ht

/-- Single-jump formula `𝕋.signedDeltaIntegral t (𝕋.sigma t) f = 𝕋.mu t • f t` for every
`t ∈ 𝕋` and arbitrary `f : ℝ → E`. -/
theorem signedDeltaIntegral_sigma [CompleteSpace E] {𝕋 : TimeScale} {t : ℝ} (ht : t ∈ 𝕋)
    (f : ℝ → E) :
    𝕋.signedDeltaIntegral t (𝕋.sigma t) f = 𝕋.mu t • f t := by
  rcases eq_or_lt_of_le (𝕋.le_sigma t) with hsig | hrs
  · rw [← hsig, signedDeltaIntegral_self, mu_def, ← hsig, sub_self, zero_smul]
  · rw [signedDeltaIntegral_of_le hrs.le]
    have hIco : 𝕋.Ico t (𝕋.sigma t) = {t} := by
      ext u
      simp only [mem_Ico, mem_singleton_iff]
      refine ⟨fun ⟨htu, hus, hu⟩ ↦ le_antisymm ?_ htu, ?_⟩
      · by_contra hut
        push Not at hut
        exact 𝕋.notMem_of_lt_lt_sigma hut hus hu
      · rintro rfl
        exact ⟨le_rfl, hrs, ht⟩
    rw [hIco, MeasureTheory.integral_singleton, Measure.real_def,
      deltaMeasure_singleton_eq ht, ENNReal.toReal_ofReal (𝕋.mu_nonneg t)]

/-- On `TimeScale.real`, `signedDeltaIntegral` coincides with the standard interval integral
`∫ x in a..b, f x` for arbitrary endpoints `a, b : ℝ`. -/
theorem signedDeltaIntegral_real_eq (a b : ℝ) (f : ℝ → E) :
    TimeScale.real.signedDeltaIntegral a b f = ∫ x in a..b, f x := by
  have hIco : ∀ x y : ℝ, TimeScale.real.Ico x y = Set.Ico x y := fun x y ↦ by
    rw [Ico_def, coe_real, Set.inter_univ]
  rcases le_or_gt a b with hab | hba
  · rw [signedDeltaIntegral_of_le hab, deltaMeasure_real, hIco,
      intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ico_eq_integral_Ioc]
  · rw [signedDeltaIntegral_of_lt hba, deltaMeasure_real, hIco,
      intervalIntegral.integral_of_ge hba.le, MeasureTheory.integral_Ico_eq_integral_Ioc]

/-- Finite-interval reduction: when `a ≤ b` and `𝕋.Ico a b` is finite,
`𝕋.signedDeltaIntegral a b f = ∑ t ∈ hfin.toFinset, 𝕋.mu t • f t`. -/
theorem signedDeltaIntegral_eq_sum_of_Icc_finset [CompleteSpace E] {𝕋 : TimeScale} {a b : ℝ}
    (hab : a ≤ b) (hfin : (𝕋.Ico a b).Finite) (f : ℝ → E) :
    𝕋.signedDeltaIntegral a b f = ∑ t ∈ hfin.toFinset, 𝕋.mu t • f t := by
  classical
  rw [signedDeltaIntegral_of_le hab]
  conv_lhs => rw [← hfin.coe_toFinset]
  have hsub : ∀ t ∈ hfin.toFinset, t ∈ 𝕋 := fun t ht ↦ (mem_Ico.mp (hfin.mem_toFinset.mp ht)).2.2
  suffices hgen : ∀ (s : Finset ℝ), (∀ t ∈ s, t ∈ 𝕋) →
      (∫ x in (s : Set ℝ), f x ∂𝕋.deltaMeasure) = ∑ t ∈ s, 𝕋.mu t • f t from
    hgen hfin.toFinset hsub
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simp
  | @insert u s hu ih =>
    intro hs
    have huT : u ∈ 𝕋 := hs u (Finset.mem_insert_self u s)
    have hsT : ∀ t ∈ s, t ∈ 𝕋 := fun t ht ↦ hs t (Finset.mem_insert_of_mem ht)
    have hdisj : Disjoint ({u} : Set ℝ) (s : Set ℝ) :=
      Set.disjoint_singleton_left.mpr (by simpa using hu)
    have hint_u : IntegrableOn f {u} 𝕋.deltaMeasure :=
      integrableOn_singleton eNorm_ne_top
        (by rw [deltaMeasure_singleton_eq huT]; exact ENNReal.ofReal_lt_top)
    have hint_s : IntegrableOn f (s : Set ℝ) 𝕋.deltaMeasure := by
      have hsU : (s : Set ℝ) = ⋃ t ∈ s, ({t} : Set ℝ) := by ext x; simp
      rw [hsU]
      exact integrableOn_finset_iUnion.mpr fun t ht ↦
        integrableOn_singleton eNorm_ne_top
          (by rw [deltaMeasure_singleton_eq (hsT t ht)]; exact ENNReal.ofReal_lt_top)
    rw [Finset.coe_insert, ← Set.singleton_union,
      setIntegral_union hdisj s.measurableSet hint_u hint_s, Finset.sum_insert hu,
      MeasureTheory.integral_singleton, Measure.real_def, deltaMeasure_singleton_eq huT,
      ENNReal.toReal_ofReal (𝕋.mu_nonneg u), ih hsT]

/-- On a discrete time scale `𝕋`, `𝕋.signedDeltaIntegral a b f` (`a ≤ b`) equals the finite sum
`∑ t ∈ (h𝕋.finite_Ico a b).toFinset, 𝕋.mu t • f t`. -/
theorem IsDiscrete.signedDeltaIntegral_eq_sum [CompleteSpace E] {𝕋 : TimeScale}
    (h𝕋 : 𝕋.IsDiscrete) {a b : ℝ} (hab : a ≤ b) (f : ℝ → E) :
    𝕋.signedDeltaIntegral a b f = ∑ t ∈ (h𝕋.finite_Ico a b).toFinset, 𝕋.mu t • f t :=
  signedDeltaIntegral_eq_sum_of_Icc_finset hab (h𝕋.finite_Ico a b) f

/-- On `TimeScale.scaledInt h hh`, `signedDeltaIntegral` over `[m * h, n * h]` (`m ≤ n`) reduces
to the Riemann sum `∑ k ∈ Finset.Ico m n, h • f (k * h)`. -/
theorem signedDeltaIntegral_scaledInt_eq [CompleteSpace E] {h : ℝ} (hh : 0 < h) {m n : ℤ}
    (hmn : m ≤ n) (f : ℝ → E) :
    (scaledInt h hh).signedDeltaIntegral ((m : ℝ) * h) ((n : ℝ) * h) f =
      ∑ k ∈ Finset.Ico m n, h • f ((k : ℝ) * h) := by
  have hab : (m : ℝ) * h ≤ (n : ℝ) * h :=
    mul_le_mul_of_nonneg_right (Int.cast_le.mpr hmn) hh.le
  rw [(isDiscrete_scaledInt h hh).signedDeltaIntegral_eq_sum hab f]
  have hset : ((isDiscrete_scaledInt h hh).finite_Ico ((m : ℝ) * h) ((n : ℝ) * h)).toFinset =
      (Finset.Ico m n).image (fun k : ℤ ↦ (k : ℝ) * h) := by
    ext x
    simp only [Set.Finite.mem_toFinset, mem_Ico, mem_scaledInt, Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨hm, hn, k, rfl⟩
      exact ⟨k, ⟨Int.cast_le.mp (le_of_mul_le_mul_right hm hh),
        Int.cast_lt.mp (lt_of_mul_lt_mul_right hn hh.le)⟩, rfl⟩
    · rintro ⟨k, ⟨hmk, hkn⟩, rfl⟩
      exact ⟨mul_le_mul_of_nonneg_right (Int.cast_le.mpr hmk) hh.le,
        mul_lt_mul_of_pos_right (Int.cast_lt.mpr hkn) hh, k, rfl⟩
  rw [hset, Finset.sum_image]
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [mu_scaledInt]
  · intro x _ y _ hxy
    exact Int.cast_injective (mul_right_cancel₀ hh.ne' hxy)

/-- On `TimeScale.int`, `signedDeltaIntegral` over `[m, n]` (`m ≤ n`) reduces to the forward sum
`∑ k ∈ Finset.Ico m n, f k`. -/
theorem signedDeltaIntegral_int_eq [CompleteSpace E] {m n : ℤ} (hmn : m ≤ n) (f : ℝ → E) :
    TimeScale.int.signedDeltaIntegral (m : ℝ) (n : ℝ) f =
      ∑ k ∈ Finset.Ico m n, f (k : ℝ) := by
  have hab : (m : ℝ) ≤ (n : ℝ) := Int.cast_le.mpr hmn
  rw [isDiscrete_int.signedDeltaIntegral_eq_sum hab f]
  have hset : (isDiscrete_int.finite_Ico (m : ℝ) (n : ℝ)).toFinset =
      (Finset.Ico m n).image (Int.cast : ℤ → ℝ) := by
    ext x
    simp only [Set.Finite.mem_toFinset, mem_Ico, mem_int_iff, Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨hm, hn, k, rfl⟩
      exact ⟨k, ⟨Int.cast_le.mp hm, Int.cast_lt.mp hn⟩, rfl⟩
    · rintro ⟨k, ⟨hmk, hkn⟩, rfl⟩
      exact ⟨Int.cast_le.mpr hmk, Int.cast_lt.mpr hkn, k, rfl⟩
  rw [hset, Finset.sum_image (fun _ _ _ _ h ↦ Int.cast_injective h)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [int_mu, one_smul]

end SignedIntegralExtensions

/-! ### 4. Continuity, Vector Fundamental Theorem of Δ-Calculus, and Uniform Limits -/

section FundamentalTheoremAndLimits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `f` is `rd`-continuous on `𝕋.Icc a b` (`a, b ∈ 𝕋`), then `t ↦ 𝕋.signedDeltaIntegral a t f`
is continuous on `𝕋.Icc a b`. -/
theorem IsRdContinuousOn.continuousOn_signedDeltaIntegral_Icc {𝕋 : TimeScale} {f : ℝ → E}
    {a b : ℝ} (hf : PaperLib.TimeScale.IsRdContinuousOn 𝕋 f (𝕋.Icc a b))
    (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) :
    ContinuousOn (fun t ↦ 𝕋.signedDeltaIntegral a t f) (𝕋.Icc a b) := by
  rcases lt_or_ge b a with hba | hab
  · have hemp : 𝕋.Icc a b = ∅ := by
      ext t; simp only [mem_Icc, mem_empty_iff_false, iff_false]; rintro ⟨h1, h2, -⟩; linarith
    rw [hemp]
    exact continuousOn_empty _
  · rcases hf.exists_norm_le_Icc with ⟨M, _, hM⟩
    have hint : IntegrableOn f (𝕋.Ico a b) 𝕋.deltaMeasure :=
      IsRdContinuousOn.integrableOn_deltaMeasure_Ico hf ha hb hab
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    rcases mem_Icc.mp ht with ⟨hat, htb, htT⟩
    refine ⟨ε / (M + 1), by positivity, fun s hs hd ↦ ?_⟩
    rcases mem_Icc.mp hs with ⟨has, hsb, hsT⟩
    rw [Real.dist_eq] at hd
    rw [dist_eq_norm]
    have hmin_ge : a ≤ min a (min t s) := le_min le_rfl (le_min hat has)
    have hmax_le : max a (max t s) ≤ b := max_le hab (max_le htb hsb)
    have hadd := signedDeltaIntegral_add (a := a) (b := t) (c := s) f
      (hint.mono_set (𝕋.Ico_subset_Ico_of_le hmin_ge hmax_le))
    have hsub : 𝕋.signedDeltaIntegral a s f - 𝕋.signedDeltaIntegral a t f =
        𝕋.signedDeltaIntegral t s f := sub_eq_of_eq_add' hadd.symm
    rw [hsub]
    have hbound : ‖𝕋.signedDeltaIntegral t s f‖ ≤ M * |s - t| :=
      norm_signedDeltaIntegral_le htT hsT fun u hu ↦ by
        rcases mem_Ico.mp hu with ⟨hminu, humax, huT⟩
        exact hM u (mem_Icc.mpr
          ⟨(le_min hat has).trans hminu, humax.le.trans (max_le htb hsb), huT⟩)
    calc ‖𝕋.signedDeltaIntegral t s f‖
        ≤ M * |s - t| := hbound
      _ ≤ (M + 1) * |s - t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hd (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)

/-- If `f` is `rd`-continuous on `𝕋.Icc a b` (`a, b ∈ 𝕋`), then `t ↦ 𝕋.signedDeltaIntegral a t f`
is `rd`-continuous on `𝕋.Icc a b`. -/
theorem IsRdContinuousOn.isRdContinuousOn_signedDeltaIntegral_Icc {𝕋 : TimeScale} {f : ℝ → E}
    {a b : ℝ} (hf : PaperLib.TimeScale.IsRdContinuousOn 𝕋 f (𝕋.Icc a b))
    (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) :
    PaperLib.TimeScale.IsRdContinuousOn 𝕋 (fun t ↦ 𝕋.signedDeltaIntegral a t f)
      (𝕋.Icc a b) := by
  have hIcc : 𝕋.Icc a b ∩ (𝕋 : Set ℝ) = 𝕋.Icc a b :=
    Set.inter_eq_left.mpr (𝕋.Icc_subset_carrier a b)
  exact PaperLib.TimeScale.continuousOn_isRdContinuousOn
    (by rw [hIcc]; exact IsRdContinuousOn.continuousOn_signedDeltaIntegral_Icc hf ha hb :
      ContinuousOn (fun t ↦ 𝕋.signedDeltaIntegral a t f) (𝕋.Icc a b ∩ (𝕋 : Set ℝ)))

/-- Continuity of the indefinite signed `Δ`-integral `t ↦ 𝕋.signedDeltaIntegral a t f` on `𝕋`
for any `rd`-continuous function `f`. -/
theorem continuousOn_signedDeltaIntegral {𝕋 : TimeScale} {f : ℝ → E} {a : ℝ} (ha : a ∈ 𝕋)
    (hf : 𝕋.IsRdContinuous f) :
    ContinuousOn (fun t ↦ 𝕋.signedDeltaIntegral a t f) (𝕋 : Set ℝ) :=
  fun _ ht ↦ hf.continuousWithinAt_signedDeltaIntegral ha ht

/-- Vector Fundamental Theorem of `Δ`-Calculus (Part I): if `f : ℝ → E` is `rd`-continuous on `𝕋`
and continuous within `𝕋` at `t ∈ 𝕋.kappaTop`, then `s ↦ 𝕋.signedDeltaIntegral a s f` has vector
`Δ`-derivative `f t` at `t`. -/
theorem hasVecDeltaDerivAt_signedDeltaIntegral [CompleteSpace E] {𝕋 : TimeScale} {f : ℝ → E}
    {a t : ℝ} (ha : a ∈ 𝕋) (ht : t ∈ 𝕋.kappaTop) (hf : 𝕋.IsRdContinuous f)
    (hcont : ContinuousWithinAt f (𝕋 : Set ℝ) t) :
    PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 (fun s ↦ 𝕋.signedDeltaIntegral a s f)
      (f t) t := by
  have htT : t ∈ 𝕋 := 𝕋.kappaTop_subset_carrier ht
  rcases eq_or_lt_of_le (𝕋.le_sigma t) with hsig | hrs
  · rw [PaperLib.TimeScale.hasVecDeltaDerivAt_iff_of_sigma_eq ht hsig.symm]
    exact hasDerivWithinAt_signedDeltaIntegral_of_continuousWithinAt hf ha htT hcont
  · rw [PaperLib.TimeScale.hasVecDeltaDerivAt_iff_of_lt_sigma ht hrs]
    refine ⟨hf.continuousWithinAt_signedDeltaIntegral ha htT, ?_⟩
    have hdiff : 𝕋.signedDeltaIntegral a (𝕋.sigma t) f - 𝕋.signedDeltaIntegral a t f =
        𝕋.signedDeltaIntegral t (𝕋.sigma t) f :=
      sub_eq_of_eq_add' (hf.signedDeltaIntegral_add ha htT (sigma_mem htT)).symm
    have hmu_ne : 𝕋.mu t ≠ 0 := by rw [mu_def]; linarith
    rw [hdiff, signedDeltaIntegral_sigma htT f, smul_smul, inv_mul_cancel₀ hmu_ne, one_smul]

/-- At any right-dense point `t`, `s ↦ 𝕋.signedDeltaIntegral a s f` has vector `Δ`-derivative `f t`
for every `rd`-continuous function `f`. -/
theorem hasVecDeltaDerivAt_signedDeltaIntegral_of_isRightDense [CompleteSpace E] {𝕋 : TimeScale}
    {f : ℝ → E} {a t : ℝ} (ha : a ∈ 𝕋) (ht : 𝕋.IsRightDense t) (hf : 𝕋.IsRdContinuous f) :
    PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 (fun s ↦ 𝕋.signedDeltaIntegral a s f) (f t) t :=
  hasVecDeltaDerivAt_signedDeltaIntegral ha ht.mem_kappaTop hf (hf.1 t ht)

/-- Vector Fundamental Theorem of `Δ`-Calculus (Part II / Barrow's formula): if `F : ℝ → E` is
continuous on `𝕋.Icc a b`, vector `Δ`-differentiable on `𝕋.Ico a b`, and `𝕋.vecDeltaDeriv F` is
`rd`-continuous on `𝕋.Icc a b` (`a, b ∈ 𝕋`, `a ≤ b`), then
`𝕋.signedDeltaIntegral a b (𝕋.vecDeltaDeriv F) = F b - F a`. -/
theorem signedDeltaIntegral_vecDeltaDeriv_eq_sub [CompleteSpace E] {𝕋 : TimeScale} {F : ℝ → E}
    {a b : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) (hab : a ≤ b)
    (hF_cont : ContinuousOn F (𝕋.Icc a b))
    (hF_diff : ∀ t ∈ 𝕋.Ico a b, PaperLib.TimeScale.VecDeltaDifferentiableAt 𝕋 F t)
    (hF_rd : PaperLib.TimeScale.IsRdContinuousOn 𝕋 (PaperLib.TimeScale.vecDeltaDeriv 𝕋 F)
      (𝕋.Icc a b)) :
    𝕋.signedDeltaIntegral a b (PaperLib.TimeScale.vecDeltaDeriv 𝕋 F) = F b - F a := by
  have hint_all : IntegrableOn (PaperLib.TimeScale.vecDeltaDeriv 𝕋 F) (𝕋.Ico a b)
      𝕋.deltaMeasure :=
    IsRdContinuousOn.integrableOn_deltaMeasure_Ico hF_rd ha hb hab
  have heps : ∀ ε > 0, ∀ t ∈ 𝕋.Icc a b,
      ‖𝕋.signedDeltaIntegral a t (PaperLib.TimeScale.vecDeltaDeriv 𝕋 F) - (F t - F a)‖ ≤
        ε * (t - a) := by
    intro ε hε
    refine 𝕋.induction_Icc ha hb hab
      (P := fun t ↦ ‖𝕋.signedDeltaIntegral a t (PaperLib.TimeScale.vecDeltaDeriv 𝕋 F) -
        (F t - F a)‖ ≤ ε * (t - a))
      (by simp) ?_ ?_ ?_
    · intro t ht hrs hPt
      rcases mem_Ico.mp ht with ⟨hat, htb, htT⟩
      have hsig_le_b : 𝕋.sigma t ≤ b := sigma_le_of_mem_of_lt hb htb
      have hmin_ge : a ≤ min a (min t (𝕋.sigma t)) :=
        le_min le_rfl (le_min hat (hat.trans hrs.2.le))
      have hmax_le : max a (max t (𝕋.sigma t)) ≤ b := max_le hab (max_le htb.le hsig_le_b)
      have hsplit : 𝕋.signedDeltaIntegral a (𝕋.sigma t) (PaperLib.TimeScale.vecDeltaDeriv 𝕋 F) =
          𝕋.signedDeltaIntegral a t (PaperLib.TimeScale.vecDeltaDeriv 𝕋 F) +
            𝕋.signedDeltaIntegral t (𝕋.sigma t) (PaperLib.TimeScale.vecDeltaDeriv 𝕋 F) :=
        (signedDeltaIntegral_add (PaperLib.TimeScale.vecDeltaDeriv 𝕋 F)
          (hint_all.mono_set (𝕋.Ico_subset_Ico_of_le hmin_ge hmax_le))).symm
      have hjump : F (𝕋.sigma t) = F t + 𝕋.mu t • PaperLib.TimeScale.vecDeltaDeriv 𝕋 F t :=
        (hF_diff t ht).hasVecDeltaDerivAt.sigma_apply
      have heq : 𝕋.signedDeltaIntegral a (𝕋.sigma t) (PaperLib.TimeScale.vecDeltaDeriv 𝕋 F) -
          (F (𝕋.sigma t) - F a) =
          𝕋.signedDeltaIntegral a t (PaperLib.TimeScale.vecDeltaDeriv 𝕋 F) - (F t - F a) := by
        rw [hsplit, signedDeltaIntegral_sigma htT (PaperLib.TimeScale.vecDeltaDeriv 𝕋 F), hjump]
        abel
      rw [heq]
      linarith [mul_le_mul_of_nonneg_left hrs.2.le hε.le]
    · intro t ht hrd hPt
      rcases mem_Ico.mp ht with ⟨hat, htb, htT⟩
      have hsig_eq : 𝕋.sigma t = t := hrd.sigma_eq
      have ht_Icc : t ∈ 𝕋.Icc a b := mem_Icc.mpr ⟨hat, htb.le, htT⟩
      have hIcc : 𝕋.Icc a b ∩ (𝕋 : Set ℝ) = 𝕋.Icc a b :=
        Set.inter_eq_left.mpr (𝕋.Icc_subset_carrier a b)
      have hcont_dF :
          ContinuousWithinAt (PaperLib.TimeScale.vecDeltaDeriv 𝕋 F) (𝕋.Icc a b) t := by
        have hne : (𝓝[𝕋.Icc a b ∩ (𝕋 : Set ℝ) ∩ Set.Ioi t] t).NeBot := by
          rw [hIcc]
          exact PaperLib.TimeScale.neBot_nhdsWithin_Icc_inter_Ioi_of_isRightDense hrd hat htb
        have hc := hF_rd.continuousWithinAt ⟨ht_Icc, htT⟩ hne
        rwa [hIcc] at hc
      rcases Metric.continuousWithinAt_iff.mp hcont_dF (ε / 2) (half_pos hε) with ⟨δ₁, hδ₁, hbd1⟩
      rcases (PaperLib.TimeScale.hasVecDeltaDerivAt_iff.mp
          (hF_diff t ht).hasVecDeltaDerivAt).2 (ε / 2) (half_pos hε)
        with ⟨δ₂, hδ₂, hbd2⟩
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun τ hτ hlt hτδ ↦ ?_⟩
      rcases mem_Icc.mp hτ with ⟨haτ, hτb, hτT⟩
      have hpos : 0 < τ - t := sub_pos.mpr hlt
      have hmin_ge : a ≤ min a (min t τ) := le_min le_rfl (le_min hat haτ)
      have hmax_le : max a (max t τ) ≤ b := max_le hab (max_le htb.le hτb)
      have hsplit : 𝕋.signedDeltaIntegral a τ (PaperLib.TimeScale.vecDeltaDeriv 𝕋 F) =
          𝕋.signedDeltaIntegral a t (PaperLib.TimeScale.vecDeltaDeriv 𝕋 F) +
            𝕋.signedDeltaIntegral t τ (PaperLib.TimeScale.vecDeltaDeriv 𝕋 F) :=
        (signedDeltaIntegral_add (PaperLib.TimeScale.vecDeltaDeriv 𝕋 F)
          (hint_all.mono_set (𝕋.Ico_subset_Ico_of_le hmin_ge hmax_le))).symm
      have hint_tτ : IntegrableOn (PaperLib.TimeScale.vecDeltaDeriv 𝕋 F) (𝕋.Ico t τ)
          𝕋.deltaMeasure :=
        hint_all.mono_set (𝕋.Ico_subset_Ico_of_le hat hτb)
      have hint_c : IntegrableOn (fun _ ↦ PaperLib.TimeScale.vecDeltaDeriv 𝕋 F t) (𝕋.Ico t τ)
          𝕋.deltaMeasure :=
        (isRdContinuous_const 𝕋
          (PaperLib.TimeScale.vecDeltaDeriv 𝕋 F t)).integrableOn_deltaMeasure_Ico htT hτT
      have hstep1 : ‖𝕋.signedDeltaIntegral t τ (PaperLib.TimeScale.vecDeltaDeriv 𝕋 F) -
          (τ - t) • PaperLib.TimeScale.vecDeltaDeriv 𝕋 F t‖ ≤ (ε / 2) * (τ - t) := by
        have hc_eq : (τ - t) • PaperLib.TimeScale.vecDeltaDeriv 𝕋 F t =
            𝕋.signedDeltaIntegral t τ (fun _ ↦ PaperLib.TimeScale.vecDeltaDeriv 𝕋 F t) :=
          (signedDeltaIntegral_const_smul 𝕋 htT hτT
            (PaperLib.TimeScale.vecDeltaDeriv 𝕋 F t)).symm
        rw [hc_eq, ← signedDeltaIntegral_sub_of_le hlt.le hint_tτ hint_c]
        have hle_b := norm_signedDeltaIntegral_le htT hτT
          (f := fun u ↦
            PaperLib.TimeScale.vecDeltaDeriv 𝕋 F u - PaperLib.TimeScale.vecDeltaDeriv 𝕋 F t)
          (C := ε / 2) fun u hu ↦ by
          rw [min_eq_left hlt.le, max_eq_right hlt.le] at hu
          rcases mem_Ico.mp hu with ⟨htu, huτ, huT⟩
          have hu_Icc : u ∈ 𝕋.Icc a b := mem_Icc.mpr ⟨hat.trans htu, huτ.le.trans hτb, huT⟩
          have hud : dist u t < δ₁ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htu)]
            linarith [min_le_left δ₁ δ₂]
          rw [← dist_eq_norm]
          exact (hbd1 hu_Icc hud).le
        simpa [abs_of_pos hpos] using hle_b
      have hstep2 :
          ‖(F τ - F t) - (τ - t) • PaperLib.TimeScale.vecDeltaDeriv 𝕋 F t‖ ≤
            (ε / 2) * (τ - t) := by
        have hτd : |τ - t| < δ₂ := by
          rw [abs_of_pos hpos]
          linarith [min_le_right δ₁ δ₂]
        have h2 := hbd2 τ hτT hτd
        rw [hsig_eq, abs_sub_comm t τ, abs_of_pos hpos] at h2
        have hrew : ‖(F τ - F t) - (τ - t) • PaperLib.TimeScale.vecDeltaDeriv 𝕋 F t‖ =
            ‖(F t - F τ) - (t - τ) • PaperLib.TimeScale.vecDeltaDeriv 𝕋 F t‖ := by
          rw [← norm_neg]
          congr 1
          rw [show τ - t = -(t - τ) by ring, neg_smul]
          abel
        rwa [hrew]
      have htri : 𝕋.signedDeltaIntegral a τ (PaperLib.TimeScale.vecDeltaDeriv 𝕋 F) - (F τ - F a) =
          (𝕋.signedDeltaIntegral a t (PaperLib.TimeScale.vecDeltaDeriv 𝕋 F) - (F t - F a)) +
            ((𝕋.signedDeltaIntegral t τ (PaperLib.TimeScale.vecDeltaDeriv 𝕋 F) -
                (τ - t) • PaperLib.TimeScale.vecDeltaDeriv 𝕋 F t) -
              ((F τ - F t) - (τ - t) • PaperLib.TimeScale.vecDeltaDeriv 𝕋 F t)) := by
        rw [hsplit]
        abel
      rw [htri]
      have hadd_le :
          ‖(𝕋.signedDeltaIntegral a t (PaperLib.TimeScale.vecDeltaDeriv 𝕋 F) - (F t - F a)) +
            ((𝕋.signedDeltaIntegral t τ (PaperLib.TimeScale.vecDeltaDeriv 𝕋 F) -
                (τ - t) • PaperLib.TimeScale.vecDeltaDeriv 𝕋 F t) -
              ((F τ - F t) - (τ - t) • PaperLib.TimeScale.vecDeltaDeriv 𝕋 F t))‖ ≤
          ‖𝕋.signedDeltaIntegral a t (PaperLib.TimeScale.vecDeltaDeriv 𝕋 F) - (F t - F a)‖ +
            (‖𝕋.signedDeltaIntegral t τ (PaperLib.TimeScale.vecDeltaDeriv 𝕋 F) -
                (τ - t) • PaperLib.TimeScale.vecDeltaDeriv 𝕋 F t‖ +
              ‖(F τ - F t) - (τ - t) • PaperLib.TimeScale.vecDeltaDeriv 𝕋 F t‖) :=
        (norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
      linarith
    · intro t ht hld hbefore
      rcases mem_Ioc.mp ht with ⟨hat, htb, htT⟩
      have ht_Icc : t ∈ 𝕋.Icc a b := mem_Icc.mpr ⟨hat.le, htb, htT⟩
      have hsub : 𝕋.Ico a t ⊆ 𝕋.Icc a b := fun s hs ↦ by
        rcases mem_Ico.mp hs with ⟨has, hst, hsT⟩
        exact mem_Icc.mpr ⟨has, hst.le.trans htb, hsT⟩
      have hneBot : (𝓝[𝕋.Ico a t] t).NeBot := by
        refine nhdsWithin_neBot.mpr fun U hU ↦ ?_
        rcases Metric.mem_nhds_iff.mp hU with ⟨r, hr, hball⟩
        obtain ⟨s, hsT, hsr, hst⟩ :=
          (isLeftDense_iff_forall_exists.mp hld).2 (min r (t - a)) (lt_min hr (sub_pos.mpr hat))
        refine ⟨s, hball ?_, mem_Ico.mpr ⟨by linarith [min_le_right r (t - a)], hst, hsT⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hst)]
        linarith [min_le_left r (t - a)]
      have hint_cont := IsRdContinuousOn.continuousOn_signedDeltaIntegral_Icc hF_rd ha hb
      exact le_of_tendsto_of_tendsto
        ((((hint_cont t ht_Icc).mono hsub).sub (((hF_cont t ht_Icc).mono hsub).sub
          continuousWithinAt_const)).norm)
        (continuousWithinAt_const.mul (continuousWithinAt_id.sub continuousWithinAt_const))
        (eventually_nhdsWithin_of_forall hbefore)
  have hb_Icc : b ∈ 𝕋.Icc a b := mem_Icc.mpr ⟨hab, le_rfl, hb⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · by_contra hne
    have hpos : 0 < ‖𝕋.signedDeltaIntegral a b (PaperLib.TimeScale.vecDeltaDeriv 𝕋 F) -
        (F b - F a)‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    set ε := ‖𝕋.signedDeltaIntegral a b (PaperLib.TimeScale.vecDeltaDeriv 𝕋 F) -
      (F b - F a)‖ / (2 * (b - a))
    have hε : 0 < ε := div_pos hpos (by linarith)
    have hbound := heps ε hε b hb_Icc
    have hmul : ε * (b - a) =
      ‖𝕋.signedDeltaIntegral a b (PaperLib.TimeScale.vecDeltaDeriv 𝕋 F) - (F b - F a)‖ / 2 := by
      dsimp [ε]
      field_simp
    linarith

/-- Uniform convergence on `𝕋.Icc a b` (`a, b ∈ 𝕋`, `a ≤ b`) commutes with
`TimeScale.signedDeltaIntegral`. -/
theorem tendsto_signedDeltaIntegral_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι} [l.NeBot]
    {𝕋 : TimeScale} {F : ι → ℝ → E} {f : ℝ → E} {a b : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) (hab : a ≤ b)
    (hF : ∀ n, PaperLib.TimeScale.IsRdContinuousOn 𝕋 (F n) (𝕋.Icc a b))
    (hunif : TendstoUniformlyOn F f l (𝕋.Icc a b)) :
    Tendsto (fun n ↦ 𝕋.signedDeltaIntegral a b (F n)) l (𝓝 (𝕋.signedDeltaIntegral a b f)) := by
  have hunif_m := Metric.tendstoUniformlyOn_iff.mp hunif
  have hex_seq : ∀ k : ℕ, ∃ n : ι, ∀ t ∈ 𝕋.Icc a b, dist (F n t) (f t) < 1 / ((k + 1 : ℕ) : ℝ) := by
    intro k
    rcases (hunif_m (1 / ((k + 1 : ℕ) : ℝ)) (by positivity)).exists with ⟨n, hn⟩
    exact ⟨n, fun t ht ↦ by rw [dist_comm]; exact hn t ht⟩
  choose seq hseq using hex_seq
  have hf_aem : AEStronglyMeasurable f (𝕋.deltaMeasure.restrict (𝕋.Ico a b)) := by
    refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (fun k ↦
        (IsRdContinuousOn.integrableOn_deltaMeasure_Ico
          (hF (seq k)) ha hb hab).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (𝕋.measurableSet_Ico a b)] with t ht
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases exists_nat_gt (1 / ε) with ⟨N, hN⟩
    refine ⟨N, fun k hk ↦ ?_⟩
    have hdist := hseq k t (𝕋.Ico_subset_Icc a b ht)
    have hlt : 1 / ((k + 1 : ℕ) : ℝ) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      have h2 : (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ_of_le hk
      nlinarith
    exact hdist.trans hlt
  rcases (hF (seq 0)).exists_norm_le_Icc with ⟨M₀, _, hM₀⟩
  have hf_int : IntegrableOn f (𝕋.Ico a b) 𝕋.deltaMeasure := by
    have : IsFiniteMeasure (𝕋.deltaMeasure.restrict (𝕋.Ico a b)) :=
      isFiniteMeasure_deltaMeasure_restrict_Ico ha hb
    refine Integrable.of_bound hf_aem (M₀ + 1) ?_
    filter_upwards [ae_restrict_mem (𝕋.measurableSet_Ico a b)] with t ht
    have ht_Icc := 𝕋.Ico_subset_Icc a b ht
    have hd0 := hseq 0 t ht_Icc
    rw [dist_comm, dist_eq_norm] at hd0
    simp only [zero_add, Nat.cast_one, div_one] at hd0
    linarith [norm_sub_norm_le (f t) (F (seq 0) t), hM₀ t ht_Icc]
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ε' := ε / (b - a + 1)
  have hε' : 0 < ε' := div_pos hε (by linarith)
  filter_upwards [hunif_m ε' hε'] with n hn
  rw [dist_eq_norm, ← signedDeltaIntegral_sub_of_le hab
    (IsRdContinuousOn.integrableOn_deltaMeasure_Ico (hF n) ha hb hab) hf_int]
  have hle_b := norm_signedDeltaIntegral_le ha hb (f := fun t ↦ F n t - f t) (C := ε') fun t ht ↦ by
    rw [min_eq_left hab, max_eq_right hab] at ht
    rw [← dist_eq_norm, dist_comm]
    exact (hn t (𝕋.Ico_subset_Icc a b ht)).le
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hle_b
  calc ‖𝕋.signedDeltaIntegral a b (fun t ↦ F n t - f t)‖
      ≤ ε' * (b - a) := hle_b
    _ < ε' * (b - a + 1) := mul_lt_mul_of_pos_left (by linarith) hε'
    _ = ε := div_mul_cancel₀ ε (by linarith)

end FundamentalTheoremAndLimits

/-! ### 5. Monotone/Antitone Comparison, Iterated Δ-Integrals, and Monomials -/

section MonotoneAndIterated

/-- For a monotone function `f` on `Set.Icc a b` (`a, b ∈ 𝕋`, `a ≤ b`),
`𝕋.signedDeltaIntegral a b f ≤ ∫ x in a..b, f x`. -/
theorem signedDeltaIntegral_le_intervalIntegral_of_monotoneOn {𝕋 : TimeScale} {f : ℝ → ℝ}
    {a b : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) (hab : a ≤ b) (hmono : MonotoneOn f (Set.Icc a b)) :
    𝕋.signedDeltaIntegral a b f ≤ ∫ x in a..b, f x := by
  let hne : (𝕋.Icc a b).Nonempty := ⟨a, mem_Icc.mpr ⟨le_rfl, hab, ha⟩⟩
  let 𝕋' := 𝕋.restrictIcc a b hne
  have ha' : a ∈ 𝕋' := mem_restrictIcc.mpr ⟨le_rfl, hab, ha⟩
  have hb' : b ∈ 𝕋' := mem_restrictIcc.mpr ⟨hab, le_rfl, hb⟩
  have hsub' : (𝕋' : Set ℝ) ⊆ Set.Icc a b := fun x hx ↦
    let ⟨h1, h2, _⟩ := mem_restrictIcc.mp hx; ⟨h1, h2⟩
  let clamp : ℝ → ℝ := fun x ↦ max a (min x b)
  have hclamp_mem : ∀ x, clamp x ∈ Set.Icc a b := fun x ↦
    ⟨le_max_left a _, max_le hab (min_le_right x b)⟩
  have hclamp_eq : ∀ x ∈ Set.Icc a b, clamp x = x := fun x hx ↦ by
    dsimp [clamp]
    rw [min_eq_left hx.2, max_eq_right hx.1]
  have hclamp_mono : Monotone clamp := fun x y hxy ↦
    max_le_max_left a (min_le_min_right b hxy)
  let g : ℝ → ℝ := fun x ↦ f (clamp x)
  have hg_mono : Monotone g := fun x y hxy ↦
    hmono (hclamp_mem x) (hclamp_mem y) (hclamp_mono hxy)
  have hg_meas : Measurable g := hg_mono.measurable
  have hg_bound : ∀ x, ‖g x‖ ≤ max |f a| |f b| := fun x ↦ by
    rw [Real.norm_eq_abs, abs_le]
    have hmem := hclamp_mem x
    have h1 : f a ≤ g x := hmono (left_mem_Icc.mpr hab) hmem hmem.1
    have h2 : g x ≤ f b := hmono hmem (right_mem_Icc.mpr hab) hmem.2
    refine ⟨?_, h2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    linarith [neg_abs_le (f a), neg_le_neg (le_max_left |f a| |f b|)]
  have hlhs : 𝕋.signedDeltaIntegral a b f = ∫ x in Set.Icc a b, g (𝕋'.rho x) := by
    rw [signedDeltaIntegral_of_le hab]
    have hfg : Set.EqOn f g (𝕋.Ico a b) := fun x hx ↦
      (congrArg f (hclamp_eq x ⟨(mem_Ico.mp hx).1, (mem_Ico.mp hx).2.1.le⟩)).symm
    rw [setIntegral_congr_fun (𝕋.measurableSet_Ico a b) hfg,
      ← deltaMeasure_restrictIcc_eq ha hb hab,
      integral_deltaMeasure_eq_integral_rho ha' hb' hsub' hg_meas.aestronglyMeasurable]
  have hrhs : (∫ x in a..b, f x) = ∫ x in Set.Icc a b, g x := by
    rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    exact (setIntegral_congr_fun _root_.measurableSet_Icc fun x hx ↦
      congrArg f (hclamp_eq x hx)).symm
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Icc a b)) := ⟨by simp⟩
  have hint_rho : IntegrableOn (fun x ↦ g (𝕋'.rho x)) (Set.Icc a b) :=
    Integrable.of_bound (hg_meas.comp 𝕋'.measurable_rho).aestronglyMeasurable (max |f a| |f b|)
      (Eventually.of_forall fun x ↦ hg_bound (𝕋'.rho x))
  have hint_g : IntegrableOn g (Set.Icc a b) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable (max |f a| |f b|)
      (Eventually.of_forall hg_bound)
  rw [hlhs, hrhs]
  exact setIntegral_mono_on hint_rho hint_g _root_.measurableSet_Icc fun x _ ↦
    hg_mono (𝕋'.rho_le x)

/-- For an antitone function `f` on `Set.Icc a b` (`a, b ∈ 𝕋`, `a ≤ b`),
`∫ x in a..b, f x ≤ 𝕋.signedDeltaIntegral a b f`. -/
theorem intervalIntegral_le_signedDeltaIntegral_of_antitoneOn {𝕋 : TimeScale} {f : ℝ → ℝ}
    {a b : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) (hab : a ≤ b) (hanti : AntitoneOn f (Set.Icc a b)) :
    ∫ x in a..b, f x ≤ 𝕋.signedDeltaIntegral a b f := by
  have h := signedDeltaIntegral_le_intervalIntegral_of_monotoneOn ha hb hab hanti.neg
  rw [signedDeltaIntegral_neg, intervalIntegral.integral_neg] at h
  linarith

section IteratedDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `n`-fold iterated Hilger `Δ`-integral of `f : ℝ → E` based at `a`. -/
@[expose] noncomputable def iterDeltaIntegral (𝕋 : TimeScale) (f : ℝ → E) (a : ℝ) : ℕ → ℝ → E
  | 0 => f
  | n + 1 => fun t ↦ 𝕋.signedDeltaIntegral a t (𝕋.iterDeltaIntegral f a n)

/-- The `0`-th iterated `Δ`-integral is `f`. -/
@[simp]
theorem iterDeltaIntegral_zero (𝕋 : TimeScale) (f : ℝ → E) (a : ℝ) :
    𝕋.iterDeltaIntegral f a 0 = f := rfl

/-- Unapplied successor step for `TimeScale.iterDeltaIntegral`. -/
theorem iterDeltaIntegral_succ (𝕋 : TimeScale) (f : ℝ → E) (a : ℝ) (n : ℕ) :
    𝕋.iterDeltaIntegral f a (n + 1) =
      fun t ↦ 𝕋.signedDeltaIntegral a t (𝕋.iterDeltaIntegral f a n) := rfl

/-- Pointwise evaluation of `TimeScale.iterDeltaIntegral` at `n + 1`. -/
@[simp]
theorem iterDeltaIntegral_succ_apply (𝕋 : TimeScale) (f : ℝ → E) (a : ℝ) (n : ℕ) (t : ℝ) :
    𝕋.iterDeltaIntegral f a (n + 1) t =
      𝕋.signedDeltaIntegral a t (𝕋.iterDeltaIntegral f a n) := rfl

/-- Every positive-order iterated `Δ`-integral vanishes at the base point `a`. -/
theorem iterDeltaIntegral_succ_self (𝕋 : TimeScale) (f : ℝ → E) (a : ℝ) (n : ℕ) :
    𝕋.iterDeltaIntegral f a (n + 1) a = 0 := by
  simp

/-- The Taylor monomial `h_n(t, a)` on a time scale `𝕋`, defined by iterating `Δ`-integration
starting from the constant function `1`. -/
@[expose] noncomputable def monomial (𝕋 : TimeScale) (a : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  𝕋.iterDeltaIntegral (fun _ ↦ (1 : ℝ)) a n t

/-- Unfolding lemma for `TimeScale.monomial`. -/
theorem monomial_def (𝕋 : TimeScale) (a : ℝ) (n : ℕ) (t : ℝ) :
    𝕋.monomial a n t = 𝕋.iterDeltaIntegral (fun _ ↦ (1 : ℝ)) a n t := rfl

/-- The `0`-th time-scale monomial `h_0(t, a)` is identically `1`. -/
@[simp]
theorem monomial_zero (𝕋 : TimeScale) (a t : ℝ) :
    𝕋.monomial a 0 t = 1 := rfl

/-- Recurrence relation `h_{n+1}(t, a) = ∫_a^t h_n(s, a) Δs` for time-scale monomials. -/
@[simp]
theorem monomial_succ (𝕋 : TimeScale) (a : ℝ) (n : ℕ) (t : ℝ) :
    𝕋.monomial a (n + 1) t = 𝕋.signedDeltaIntegral a t (𝕋.monomial a n) := rfl

/-- Every positive-order time-scale monomial vanishes at `t = a`. -/
theorem monomial_succ_self (𝕋 : TimeScale) (a : ℝ) (n : ℕ) :
    𝕋.monomial a (n + 1) a = 0 := by
  simp

end IteratedDefs

private lemma intervalIntegral_const_mul_sub_pow_div_factorial (c a t : ℝ) (k : ℕ) :
    ∫ x in a..t, c * (x - a) ^ k / (k.factorial : ℝ) =
      c * (t - a) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  let F : ℝ → ℝ := fun x ↦ c * (x - a) ^ (k + 1) / ((k + 1).factorial : ℝ)
  have hderiv : ∀ x ∈ Set.uIcc a t, HasDerivAt F (c * (x - a) ^ k / (k.factorial : ℝ)) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ y - a) (1 : ℝ) x := (hasDerivAt_id x).sub_const a
    have h2 : HasDerivAt (fun y : ℝ ↦ (y - a) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (x - a) ^ k * 1) x := HasDerivAt.pow h1 (k + 1)
    have h3 : HasDerivAt (fun y : ℝ ↦ (c / ((k + 1).factorial : ℝ)) * (y - a) ^ (k + 1))
        (0 * (x - a) ^ (k + 1) +
          (c / ((k + 1).factorial : ℝ)) * (((k + 1 : ℕ) : ℝ) * (x - a) ^ k * 1)) x :=
      HasDerivAt.mul (hasDerivAt_const x (c / ((k + 1).factorial : ℝ))) h2
    have h3' : HasDerivAt F
        (c * (((k + 1 : ℕ) : ℝ) * (x - a) ^ k * 1) / ((k + 1).factorial : ℝ)) x := by
      have hEq : (fun y : ℝ ↦ (c / ((k + 1).factorial : ℝ)) * (y - a) ^ (k + 1)) = F := by
        ext y; simp [F, div_mul_eq_mul_div]
      rw [hEq] at h3
      convert h3 using 1
      ring
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    convert h3' using 1
    rw [hfac]
    field_simp
  have hint : IntervalIntegrable (fun x ↦ c * (x - a) ^ k / (k.factorial : ℝ)) volume a t :=
    (Continuous.intervalIntegrable
      (((continuous_id.sub continuous_const).pow k).const_mul c |>.div_const _) a t)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  simp

/-- Factorial simplex bound for iterated `Δ`-integrals on `𝕋.Icc a b` (`a, b ∈ 𝕋`, `a ≤ b`): if
`u₀` is `rd`-continuous on `𝕋.Icc a b` and `‖u₀ t‖ ≤ c` on `𝕋.Ico a b`, then for every `n ≥ 1`
and `t ∈ 𝕋.Icc a b`, `‖𝕋.iterDeltaIntegral u₀ a n t‖ ≤ c * (t - a)^n / n!`. -/
theorem norm_iterDeltaIntegral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {𝕋 : TimeScale} {u₀ : ℝ → E} {a b c : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) (hab : a ≤ b)
    (hc : 0 ≤ c) (hu₀ : PaperLib.TimeScale.IsRdContinuousOn 𝕋 u₀ (𝕋.Icc a b))
    (hbound : ∀ t ∈ 𝕋.Ico a b, ‖u₀ t‖ ≤ c) :
    ∀ (n : ℕ), 1 ≤ n → ∀ t ∈ 𝕋.Icc a b,
      ‖𝕋.iterDeltaIntegral u₀ a n t‖ ≤ c * (t - a) ^ n / (n.factorial : ℝ) := by
  suffices h : ∀ (m : ℕ) (t : ℝ), t ∈ 𝕋.Icc a b →
      ‖𝕋.iterDeltaIntegral u₀ a (m + 1) t‖ ≤ c * (t - a) ^ (m + 1) / ((m + 1).factorial : ℝ) ∧
        PaperLib.TimeScale.IsRdContinuousOn 𝕋
          (𝕋.iterDeltaIntegral u₀ a (m + 1)) (𝕋.Icc a b) by
    intro n hn t ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
    exact (h m t ht).1
  intro m
  induction m with
  | zero =>
    intro t ht
    rcases mem_Icc.mp ht with ⟨hat, htb, htT⟩
    refine ⟨?_, IsRdContinuousOn.isRdContinuousOn_signedDeltaIntegral_Icc hu₀ ha hb⟩
    rw [iterDeltaIntegral_succ_apply, iterDeltaIntegral_zero]
    have h1 := norm_signedDeltaIntegral_le ha htT (C := c) fun s hs ↦ by
      rw [min_eq_left hat, max_eq_right hat] at hs
      exact hbound s (𝕋.Ico_subset_Ico_of_le le_rfl htb hs)
    simpa [abs_of_nonneg (sub_nonneg.mpr hat)] using h1
  | succ k ih =>
    intro t ht
    rcases mem_Icc.mp ht with ⟨hat, htb, htT⟩
    have hrd_k : PaperLib.TimeScale.IsRdContinuousOn 𝕋
        (𝕋.iterDeltaIntegral u₀ a (k + 1)) (𝕋.Icc a b) :=
      (ih a (mem_Icc.mpr ⟨le_rfl, hab, ha⟩)).2
    refine ⟨?_, IsRdContinuousOn.isRdContinuousOn_signedDeltaIntegral_Icc hrd_k ha hb⟩
    rw [iterDeltaIntegral_succ_apply]
    let g : ℝ → ℝ := fun s ↦ c * (s - a) ^ (k + 1) / ((k + 1).factorial : ℝ)
    have hg_mono : MonotoneOn g (Set.Icc a t) := by
      intro x hx y hy hxy
      dsimp [g]
      have hpow : (x - a) ^ (k + 1) ≤ (y - a) ^ (k + 1) :=
        pow_le_pow_left₀ (sub_nonneg.mpr hx.1) (by linarith) (k + 1)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hc) (by positivity)
    have hg_int : IntegrableOn g (𝕋.Ico a t) 𝕋.deltaMeasure :=
      IsRdContinuousOn.integrableOn_deltaMeasure_Ico
        (PaperLib.TimeScale.continuous_isRdContinuousOn
          (((continuous_id.sub continuous_const).pow (k + 1)).const_mul c |>.div_const _)
          (𝕋.Icc a t))
        ha htT hat
    have hdom : ‖𝕋.signedDeltaIntegral a t (𝕋.iterDeltaIntegral u₀ a (k + 1))‖ ≤
        𝕋.signedDeltaIntegral a t g :=
      norm_signedDeltaIntegral_le_of_le hat hg_int fun s hs ↦
        (ih s (𝕋.Ico_subset_Icc a b (𝕋.Ico_subset_Ico_of_le le_rfl htb hs))).1
    have hcomp : 𝕋.signedDeltaIntegral a t g ≤ ∫ x in a..t, g x :=
      signedDeltaIntegral_le_intervalIntegral_of_monotoneOn ha htT hat hg_mono
    rw [intervalIntegral_const_mul_sub_pow_div_factorial] at hcomp
    exact hdom.trans hcomp

/-- Nonnegativity of time-scale monomials `0 ≤ h_n(t, a)` for `a ≤ t`. -/
theorem monomial_nonneg {𝕋 : TimeScale} {a t : ℝ} (hat : a ≤ t) (n : ℕ) :
    0 ≤ 𝕋.monomial a n t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [monomial_succ]
    exact signedDeltaIntegral_nonneg hat fun s hs ↦ ih (mem_Ico.mp hs).1

/-- Upper bound `h_n(t, a) ≤ (t - a)^n / n!` for time-scale monomials (`a, t ∈ 𝕋`, `a ≤ t`). -/
theorem monomial_le {𝕋 : TimeScale} {a t : ℝ} (ha : a ∈ 𝕋) (ht : t ∈ 𝕋) (hat : a ≤ t) (n : ℕ) :
    𝕋.monomial a n t ≤ (t - a) ^ n / (n.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hbound := norm_iterDeltaIntegral_le ha ht hat zero_le_one
      (PaperLib.TimeScale.isRdContinuousOn_const 𝕋 (1 : ℝ) (𝕋.Icc a t))
      (fun _ _ ↦ by norm_num) n hn t (mem_Icc.mpr ⟨hat, le_rfl, ht⟩)
    rw [← monomial_def, Real.norm_of_nonneg (monomial_nonneg hat n)] at hbound
    simpa using hbound

/-- Finite-support nilpotency of iterated `Δ`-integrals: if `a ≤ b`, `𝕋.Ico a b` is finite,
and `(𝕋.Ico a b).ncard < n`, then `𝕋.iterDeltaIntegral u₀ a n b = 0`. -/
theorem iterDeltaIntegral_eq_zero_of_ncard_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {𝕋 : TimeScale} (u₀ : ℝ → E) {a b : ℝ} (hab : a ≤ b)
    (hfin : (𝕋.Ico a b).Finite) {n : ℕ} (hn : (𝕋.Ico a b).ncard < n) :
    𝕋.iterDeltaIntegral u₀ a n b = 0 := by
  induction n generalizing b with
  | zero =>
    exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    rw [iterDeltaIntegral_succ_apply, signedDeltaIntegral_eq_sum_of_Icc_finset hab hfin]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have ht_Ico : t ∈ 𝕋.Ico a b := hfin.mem_toFinset.mp ht
    rcases mem_Ico.mp ht_Ico with ⟨hat, htb, _⟩
    have hssub : 𝕋.Ico a t ⊂ 𝕋.Ico a b := by
      refine ssubset_iff_subset_ne.mpr ⟨𝕋.Ico_subset_Ico_of_le le_rfl htb.le, fun heq ↦ ?_⟩
      have ht_in : t ∈ 𝕋.Ico a t := heq ▸ ht_Ico
      exact lt_irrefl t (mem_Ico.mp ht_in).2.1
    have hfin_t : (𝕋.Ico a t).Finite := hfin.subset hssub.subset
    have hncard_t : (𝕋.Ico a t).ncard < n :=
      Nat.lt_of_lt_of_le (Set.ncard_lt_ncard hssub hfin) (Nat.lt_succ_iff.mp hn)
    rw [ih hat hfin_t hncard_t, smul_zero]

end MonotoneAndIterated

end TimeScale
