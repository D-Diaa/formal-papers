module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.Analysis.Normed.Lp.GraphDomain
public import TauCeti.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Flat Half-Space $H^1(\mathbb{R}^3_+) \to H^{1/2}(\mathbb{R}^2)$ Trace Inequalities

This module proves the flat model inequalities underlying three-dimensional Gagliardo boundary
trace theory on $\mathrm{WithLp}\,2\,(\mathbb{R} \times \mathbb{R}^2)$:
1. The one-dimensional Hardy inequality on $(0, \infty)$ for compactly supported continuous
   nonnegative functions.
2. The flat $L^2(\mathbb{R}^2)$ trace inequality from $H^1(\mathbb{R}^3_+)$.
3. The flat Gagliardo $H^{1/2}(\mathbb{R}^2)$ trace inequality from $H^1(\mathbb{R}^3_+)$ via
   polar coordinates, a three-segment vertical--horizontal--vertical split, Hardy's inequality,
   and one-dimensional Cauchy--Schwarz.

## Main declarations

* `MeasureTheory.measurePreserving_toLp_split3`: Lebesgue volume preservation of
  `WithLp.toLp 2 : ℝ × EuclideanSpace ℝ (Fin 2) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))`.
* `MeasureTheory.lintegral_flat_trace_sq_le`: flat $L^2$ trace bound on the upper half-space.
* `MeasureTheory.lintegral_flat_gagliardo_le`: flat Gagliardo $H^{1/2}$ trace bound on the upper
  half-space.
-/

public section

noncomputable section

open Filter Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace MeasureTheory

private abbrev Tan2 := EuclideanSpace ℝ (Fin 2)

private abbrev Split3 := WithLp 2 (ℝ × Tan2)

/-- One-dimensional Cauchy--Schwarz on `[0, r]` for continuous functions. -/
private lemma sq_intervalIntegral_le_mul {f : ℝ → ℝ} (hf : Continuous f) {r : ℝ} (hr : 0 < r) :
    (∫ s in (0 : ℝ)..r, f s) ^ 2 ≤ r * ∫ s in (0 : ℝ)..r, f s ^ 2 := by
  let c : ℝ := (∫ s in (0 : ℝ)..r, f s) / r
  have hint1 : IntervalIntegrable f volume 0 r := hf.intervalIntegrable 0 r
  have hint2 : IntervalIntegrable (fun s ↦ f s ^ 2) volume 0 r :=
    (hf.pow 2).intervalIntegrable 0 r
  have hintc : IntervalIntegrable (fun _ : ℝ ↦ c ^ 2) volume 0 r := intervalIntegrable_const
  have hintm : IntervalIntegrable (fun s ↦ 2 * c * f s) volume 0 r := hint1.const_mul (2 * c)
  have h0 : 0 ≤ ∫ s in (0 : ℝ)..r, (f s - c) ^ 2 :=
    intervalIntegral.integral_nonneg hr.le fun s _ ↦ sq_nonneg _
  have hexp : (∫ s in (0 : ℝ)..r, (f s - c) ^ 2) =
      (∫ s in (0 : ℝ)..r, f s ^ 2) - 2 * c * (∫ s in (0 : ℝ)..r, f s) + c ^ 2 * r := by
    have hfun : (fun s ↦ (f s - c) ^ 2) = fun s ↦ (f s ^ 2 - 2 * c * f s) + c ^ 2 :=
      funext fun s ↦ by ring
    rw [hfun, intervalIntegral.integral_add (hint2.sub hintm) hintc,
      intervalIntegral.integral_sub hint2 hintm, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm r (c ^ 2)]
  rw [hexp] at h0
  have hcr : c * r = ∫ s in (0 : ℝ)..r, f s := div_mul_cancel₀ _ hr.ne'
  have hmul : 0 ≤ r * ((∫ s in (0 : ℝ)..r, f s ^ 2) - 2 * c * (∫ s in (0 : ℝ)..r, f s) +
      c ^ 2 * r) := mul_nonneg hr.le h0
  have hsimp : r * ((∫ s in (0 : ℝ)..r, f s ^ 2) - 2 * c * (∫ s in (0 : ℝ)..r, f s) +
      c ^ 2 * r) = r * (∫ s in (0 : ℝ)..r, f s ^ 2) - (∫ s in (0 : ℝ)..r, f s) ^ 2 := by
    calc r * ((∫ s in (0 : ℝ)..r, f s ^ 2) - 2 * c * (∫ s in (0 : ℝ)..r, f s) + c ^ 2 * r)
      _ = r * (∫ s in (0 : ℝ)..r, f s ^ 2) - 2 * (c * r) * (∫ s in (0 : ℝ)..r, f s) +
            (c * r) ^ 2 := by ring
      _ = r * (∫ s in (0 : ℝ)..r, f s ^ 2) - (∫ s in (0 : ℝ)..r, f s) ^ 2 := by rw [hcr]; ring
  linarith

/-- **One-dimensional Hardy inequality on `(0, ∞)`** for continuous, compactly supported,
nonnegative functions. -/
private lemma lintegral_hardy_Ioi {f : ℝ → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hf0 : ∀ s, 0 ≤ f s) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (((∫ s in (0 : ℝ)..r, f s) / r) ^ 2) ≤
      4 * ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (f s ^ 2) := by
  let F : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, f s
  have hF_deriv : ∀ r : ℝ, HasDerivAt F (f r) r := fun r ↦
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 r)
      (hf.stronglyMeasurableAtFilter volume (𝓝 r)) hf.continuousAt
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun r ↦ (hF_deriv r).continuousAt
  have hF_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ F r := fun r hr ↦
    intervalIntegral.integral_nonneg hr fun s _ ↦ hf0 s
  obtain ⟨M, hM_bound⟩ := hfc.exists_bound_of_continuous hf
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM_bound 0)
  have hF_le : ∀ r : ℝ, 0 ≤ r → F r ≤ M * r := fun r hr ↦ by
    have h1 := intervalIntegral.integral_mono_on hr (hf.intervalIntegrable 0 r)
      (intervalIntegrable_const (c := M) (μ := volume)) fun s _ ↦ by
        have := hM_bound s; rwa [Real.norm_of_nonneg (hf0 s)] at this
    simpa [F, smul_eq_mul, mul_comm, sub_zero] using h1
  have hf2_int : IntegrableOn (fun s ↦ f s ^ 2) (Ioi (0 : ℝ)) volume :=
    ((hf.pow 2).integrable_of_hasCompactSupport (μ := volume)
      (hfc.comp_left (zero_pow two_ne_zero))).integrableOn
  let I : ℝ := ∫ s in Ioi (0 : ℝ), f s ^ 2
  have hI_nonneg : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun s _ ↦ sq_nonneg (f s)
  have hwin : ∀ {ε R : ℝ}, 0 < ε → ε ≤ R →
      (∫ r in ε..R, (F r / r) ^ 2) ≤ 4 * I + 2 * M ^ 2 * ε := by
    intro ε R hε hεR
    let G : ℝ → ℝ := fun r ↦ -(F r ^ 2) / r
    have hG_deriv : ∀ r ∈ uIcc ε R, HasDerivAt G ((F r / r) ^ 2 - 2 * (F r / r) * f r) r := by
      intro r hr
      have hr_pos : 0 < r := hε.trans_le (by rw [uIcc_of_le hεR] at hr; exact hr.1)
      have hnum : HasDerivAt (fun t ↦ -(F t ^ 2)) (-(2 * F r * f r)) r := by
        simpa [pow_one, mul_assoc, mul_comm, mul_left_comm] using ((hF_deriv r).fun_pow 2).fun_neg
      have hq := hnum.fun_div (hasDerivAt_id' r) hr_pos.ne'
      have hval : (-(2 * F r * f r) * r - -(F r ^ 2) * 1) / r ^ 2 =
          (F r / r) ^ 2 - 2 * (F r / r) * f r := by field_simp [hr_pos.ne']; ring
      rwa [hval] at hq
    have hcont_div : ContinuousOn (fun r ↦ F r / r) (uIcc ε R) :=
      hF_cont.continuousOn.div continuousOn_id fun r hr ↦
        (hε.trans_le (by rw [uIcc_of_le hεR] at hr; exact hr.1)).ne'
    have hint_sq : IntervalIntegrable (fun r ↦ (F r / r) ^ 2) volume ε R :=
      (hcont_div.pow 2).intervalIntegrable
    have hint_cross : IntervalIntegrable (fun r ↦ 2 * (F r / r) * f r) volume ε R :=
      ((continuousOn_const.mul hcont_div).mul hf.continuousOn).intervalIntegrable
    have hint_f2 : IntervalIntegrable (fun r ↦ f r ^ 2) volume ε R :=
      (hf.pow 2).intervalIntegrable ε R
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hint_sq.sub hint_cross)
    rw [intervalIntegral.integral_sub hint_sq hint_cross] at hftc
    have hG_bound : G R - G ε ≤ M ^ 2 * ε := by
      have hR_pos : 0 < R := hε.trans_le hεR
      have hGR : G R ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hR_pos.le
      have hFε : F ε ^ 2 ≤ (M * ε) ^ 2 :=
        pow_le_pow_left₀ (hF_nonneg ε hε.le) (hF_le ε hε.le) 2
      have hGε : -G ε ≤ M ^ 2 * ε := by
        change -(-(F ε ^ 2) / ε) ≤ M ^ 2 * ε
        rw [neg_div, neg_neg, div_le_iff₀ hε]
        calc F ε ^ 2 ≤ (M * ε) ^ 2 := hFε
          _ = M ^ 2 * ε * ε := by ring
      linarith
    have hyoung : (∫ r in ε..R, 2 * (F r / r) * f r) ≤
        (1 / 2) * (∫ r in ε..R, (F r / r) ^ 2) + 2 * (∫ r in ε..R, f r ^ 2) := by
      have hpt : ∀ r ∈ Icc ε R, 2 * (F r / r) * f r ≤ (1 / 2) * (F r / r) ^ 2 + 2 * f r ^ 2 := by
        intro r _; nlinarith [sq_nonneg (F r / r - 2 * f r)]
      have hle := intervalIntegral.integral_mono_on hεR hint_cross
        ((hint_sq.const_mul (1 / 2)).add (hint_f2.const_mul 2)) hpt
      rw [intervalIntegral.integral_add (hint_sq.const_mul (1 / 2)) (hint_f2.const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hle
      exact hle
    have hf2_le_I : (∫ r in ε..R, f r ^ 2) ≤ I := by
      rw [intervalIntegral.integral_of_le hεR]
      exact setIntegral_mono_set hf2_int (Eventually.of_forall fun s ↦ sq_nonneg (f s))
        (Eventually.of_forall fun s hs ↦ hε.trans_le hs.1.le)
    linarith
  let A : ℕ → Set ℝ := fun n ↦ Ioc (1 / ((n : ℝ) + 2)) ((n : ℝ) + 1)
  let g : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal ((F r / r) ^ 2)
  have hg_meas : Measurable g :=
    ((hF_cont.measurable.div measurable_id).pow_const 2).ennreal_ofReal
  have hA_mono : Monotone fun n ↦ (A n).indicator g := fun m n hmn r ↦ by
    dsimp only
    by_cases hm : r ∈ A m
    · have hn : r ∈ A n := by
        refine ⟨lt_of_le_of_lt ?_ hm.1, hm.2.trans ?_⟩
        · exact one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hmn 2)
        · exact_mod_cast Nat.add_le_add_right hmn 1
      rw [indicator_of_mem hm, indicator_of_mem hn]
    · rw [indicator_of_notMem hm]; exact bot_le
  have hsup : (⨆ n : ℕ, (A n).indicator g) = (Ioi (0 : ℝ)).indicator g := by
    ext r
    rw [iSup_apply]
    by_cases hr : 0 < r
    · rw [indicator_of_mem hr]
      refine le_antisymm (iSup_le fun n ↦ ?_) ?_
      · by_cases hrm : r ∈ A n
        · rw [indicator_of_mem hrm]
        · rw [indicator_of_notMem hrm]; exact bot_le
      · obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / r)
        obtain ⟨N₂, hN₂⟩ := exists_nat_gt r
        let N := max N₁ N₂
        have hrN : r ∈ A N := by
          refine ⟨?_, ?_⟩
          · rw [one_div_lt (by positivity) hr]
            have h1 : 1 / r < (N : ℝ) := hN₁.trans_le (by exact_mod_cast le_max_left N₁ N₂)
            linarith
          · have h2 : r < (N : ℝ) := hN₂.trans_le (by exact_mod_cast le_max_right N₁ N₂)
            linarith
        exact le_iSup_of_le N (by rw [indicator_of_mem hrN])
    · rw [indicator_of_notMem hr]
      refine le_antisymm (iSup_le fun n ↦ ?_) bot_le
      have hnot : r ∉ A n := fun h ↦ hr ((by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 2)).trans h.1)
      rw [indicator_of_notMem hnot]
  have hlim_lhs : Tendsto (fun n : ℕ ↦ ∫⁻ r, (A n).indicator g r) atTop
      (𝓝 (∫⁻ r in Ioi (0 : ℝ), g r)) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← hsup]
    simp_rw [iSup_apply]
    rw [lintegral_iSup (fun n ↦ hg_meas.indicator measurableSet_Ioc) hA_mono]
    exact tendsto_atTop_iSup fun m n hmn ↦ lintegral_mono (hA_mono hmn)
  have hlim_rhs : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (4 * I + 2 * M ^ 2 * (1 / ((n : ℝ) + 2))))
      atTop (𝓝 (ENNReal.ofReal (4 * I))) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    have hreal : Tendsto (fun n : ℕ ↦ 4 * I + 2 * M ^ 2 * (1 / ((n : ℝ) + 2))) atTop
        (𝓝 (4 * I)) := by
      simpa only [mul_zero, add_zero] using (tendsto_const_nhds.mul h0).const_add (4 * I)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  have hstep : ∀ n : ℕ, (∫⁻ r, (A n).indicator g r) ≤
      ENNReal.ofReal (4 * I + 2 * M ^ 2 * (1 / ((n : ℝ) + 2))) := by
    intro n
    have hε : 0 < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
    have hεR : (1 : ℝ) / ((n : ℝ) + 2) ≤ (n : ℝ) + 1 := by
      calc (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        _ ≤ (n : ℝ) + 1 := by linarith
    have hint_An : IntegrableOn (fun r ↦ (F r / r) ^ 2) (A n) volume := by
      have hcont : ContinuousOn (fun r ↦ (F r / r) ^ 2) (Icc (1 / ((n : ℝ) + 2)) ((n : ℝ) + 1)) :=
        (hF_cont.continuousOn.div continuousOn_id fun r (hr : r ∈ Icc _ _) ↦
          (hε.trans_le hr.1).ne').pow 2
      exact (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    rw [lintegral_indicator measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hint_An (Eventually.of_forall fun r ↦ sq_nonneg _),
      ← intervalIntegral.integral_of_le hεR]
    exact ENNReal.ofReal_le_ofReal (hwin hε hεR)
  have hmain : (∫⁻ r in Ioi (0 : ℝ), g r) ≤ ENNReal.ofReal (4 * I) :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hstep)
  have hI_eq : 4 * ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (f s ^ 2) = ENNReal.ofReal (4 * I) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf2_int (Eventually.of_forall fun s ↦ sq_nonneg _),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num [I]
  rwa [hI_eq]

/-- Measure-preserving identification of `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))` with
`ℝ × EuclideanSpace ℝ (Fin 2)`. -/
theorem measurePreserving_toLp_split3 :
    MeasurePreserving
      (WithLp.toLp 2 : ℝ × EuclideanSpace ℝ (Fin 2) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))
      volume volume :=
  WithLp.volume_preserving_toLp ℝ Tan2

/-- `lintegral` on `normalHalfSpace 0` written as an iterated `lintegral` on `Tan2 × (0, ∞)`. -/
private lemma lintegral_normalHalfSpace_eq_lintegral_tan_Ioi {h : Split3 → ℝ≥0∞}
    (hh : Measurable h) :
    (∫⁻ w in (TauCeti.normalHalfSpace (E := Tan2) 0 : Set Split3), h w) =
      ∫⁻ x' : Tan2, ∫⁻ t in Ioi (0 : ℝ), h (WithLp.toLp 2 (t, x')) := by
  have hmp := measurePreserving_toLp_split3
  have hemb := (WithLp.homeomorphProd 2 ℝ Tan2).symm.measurableEmbedding
  have hmeasH : MeasurableSet (TauCeti.normalHalfSpace (E := Tan2) 0 : Set Split3) :=
    (TauCeti.normalHalfSpace (E := Tan2) 0).isOpen.measurableSet
  rw [← lintegral_indicator hmeasH, ← hmp.lintegral_comp_emb hemb]
  have hind : (fun p : ℝ × Tan2 ↦
      (TauCeti.normalHalfSpace (E := Tan2) 0 : Set Split3).indicator h (WithLp.toLp 2 p)) =
      fun p ↦ (Ioi (0 : ℝ)).indicator (fun t ↦ h (WithLp.toLp 2 (t, p.2))) p.1 := by
    ext ⟨t, x'⟩
    by_cases ht : (0 : ℝ) < t <;> simp [TauCeti.mem_normalHalfSpace, ht]
  rw [hind, Measure.volume_eq_prod, lintegral_prod_symm]
  · refine lintegral_congr fun x' ↦ ?_
    exact lintegral_indicator measurableSet_Ioi _
  · have hm : Measurable (fun p : ℝ × Tan2 ↦ h (WithLp.toLp 2 (p.1, p.2))) :=
      hh.comp (WithLp.homeomorphProd 2 ℝ Tan2).symm.continuous.measurable
    exact (hm.indicator (measurableSet_Ioi.preimage measurable_fst)).aemeasurable

/-- Flat $L^2$-trace inequality on the upper half-space for $C_c^1$ functions on
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))`. -/
theorem lintegral_flat_trace_sq_le
    {v : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) → ℝ}
    (hv : ContDiff ℝ 1 v) (hvc : HasCompactSupport v) :
    (∫⁻ x' : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (v (WithLp.toLp 2 (0, x')) ^ 2)) ≤
      ∫⁻ w in (TauCeti.normalHalfSpace (E := EuclideanSpace ℝ (Fin 2)) 0 :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))),
        ENNReal.ofReal (v w ^ 2 + ‖fderiv ℝ v w‖ ^ 2) := by
  obtain ⟨R, hR_sub⟩ := hvc.isCompact.isBounded.subset_closedBall (0 : Split3)
  let R₀ : ℝ := max R 0 + 1
  have hR₀_pos : 0 < R₀ := by positivity
  let ePerp : Split3 := WithLp.toLp 2 ((1 : ℝ), (0 : Tan2))
  have hePerp_norm : ‖ePerp‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]
    simp [ePerp]
  let eqv := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Tan2).symm.toContinuousLinearMap
  have hslice : ∀ x' : Tan2,
      ENNReal.ofReal (v (WithLp.toLp 2 (0, x')) ^ 2) ≤
        ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (v (WithLp.toLp 2 (t, x')) ^ 2 +
            ‖fderiv ℝ v (WithLp.toLp 2 (t, x'))‖ ^ 2) := by
    intro x'
    let f : ℝ → ℝ := fun t ↦ v (WithLp.toLp 2 (t, x'))
    have hf_cd : ContDiff ℝ 1 f :=
      hv.comp (eqv.contDiff.comp (contDiff_id.prodMk contDiff_const))
    have hf_deriv : ∀ t : ℝ, HasDerivAt f (fderiv ℝ v (WithLp.toLp 2 (t, x')) ePerp) t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s, x')) ((1 : ℝ), (0 : Tan2)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x')
      have hpath : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (s, x')) ePerp t :=
        eqv.hasFDerivAt.comp_hasDerivAt t h1
      exact ((hv.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t hpath
    have hfR₀ : f R₀ = 0 := by
      by_contra hne
      have hmem := hR_sub (subset_tsupport v (Function.mem_support.mpr hne))
      rw [mem_closedBall_zero_iff] at hmem
      have hsq : R₀ ^ 2 ≤ ‖WithLp.toLp 2 (R₀, x')‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp
      have hle : R₀ ≤ ‖WithLp.toLp 2 (R₀, x')‖ := by
        rw [← sq_le_sq₀ hR₀_pos.le (norm_nonneg _)]; exact hsq
      linarith [le_max_left R 0]
    have hfd_cont : Continuous (fun t ↦ fderiv ℝ v (WithLp.toLp 2 (t, x')) ePerp) :=
      ((hv.continuous_fderiv one_ne_zero).comp
        ((WithLp.homeomorphProd 2 ℝ Tan2).symm.continuous.comp
          (continuous_id.prodMk continuous_const))).clm_apply continuous_const
    have hftc : f R₀ ^ 2 - f 0 ^ 2 =
        ∫ t in (0 : ℝ)..R₀, 2 * f t * fderiv ℝ v (WithLp.toLp 2 (t, x')) ePerp := by
      have hsq_d : ∀ t ∈ uIcc (0 : ℝ) R₀,
          HasDerivAt (fun s ↦ f s ^ 2) (2 * f t * fderiv ℝ v (WithLp.toLp 2 (t, x')) ePerp) t :=
        fun t _ ↦ by simpa [pow_one, mul_assoc] using (hf_deriv t).fun_pow 2
      have hcont : Continuous (fun t ↦ 2 * f t * fderiv ℝ v (WithLp.toLp 2 (t, x')) ePerp) :=
        (continuous_const.mul hf_cd.continuous).mul hfd_cont
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hsq_d
        (hcont.intervalIntegrable 0 R₀)).symm
    have hcont2 : Continuous (fun t ↦ f t ^ 2 + ‖fderiv ℝ v (WithLp.toLp 2 (t, x'))‖ ^ 2) :=
      (hf_cd.continuous.pow 2).add
        (((hv.continuous_fderiv one_ne_zero).comp
          ((WithLp.homeomorphProd 2 ℝ Tan2).symm.continuous.comp
            (continuous_id.prodMk continuous_const))).norm.pow 2)
    have hle_int : f 0 ^ 2 ≤ ∫ t in (0 : ℝ)..R₀,
        (f t ^ 2 + ‖fderiv ℝ v (WithLp.toLp 2 (t, x'))‖ ^ 2) := by
      have hneg : f 0 ^ 2 =
          ∫ t in (0 : ℝ)..R₀, -(2 * f t * fderiv ℝ v (WithLp.toLp 2 (t, x')) ePerp) := by
        rw [intervalIntegral.integral_neg, ← hftc, hfR₀]; ring
      rw [hneg]
      have hcont1 : Continuous (fun t ↦ -(2 * f t * fderiv ℝ v (WithLp.toLp 2 (t, x')) ePerp)) :=
        ((continuous_const.mul hf_cd.continuous).mul hfd_cont).neg
      refine intervalIntegral.integral_mono_on hR₀_pos.le (hcont1.intervalIntegrable 0 R₀)
        (hcont2.intervalIntegrable 0 R₀) fun t _ ↦ ?_
      have hop : |fderiv ℝ v (WithLp.toLp 2 (t, x')) ePerp| ≤
          ‖fderiv ℝ v (WithLp.toLp 2 (t, x'))‖ := by
        simpa [hePerp_norm, mul_one] using
          (fderiv ℝ v (WithLp.toLp 2 (t, x'))).le_opNorm ePerp
      have habs : -(2 * f t * fderiv ℝ v (WithLp.toLp 2 (t, x')) ePerp) ≤
          2 * |f t| * |fderiv ℝ v (WithLp.toLp 2 (t, x')) ePerp| := by
        have := neg_le_abs (2 * f t * fderiv ℝ v (WithLp.toLp 2 (t, x')) ePerp)
        simpa [abs_mul, mul_assoc] using this
      nlinarith [sq_nonneg (|f t| - ‖fderiv ℝ v (WithLp.toLp 2 (t, x'))‖), sq_abs (f t),
        abs_nonneg (f t)]
    have hint_Ioc : IntegrableOn
        (fun t ↦ f t ^ 2 + ‖fderiv ℝ v (WithLp.toLp 2 (t, x'))‖ ^ 2) (Ioc 0 R₀) volume :=
      (hcont2.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    calc ENNReal.ofReal (f 0 ^ 2)
      _ ≤ ENNReal.ofReal (∫ t in (0 : ℝ)..R₀,
            (f t ^ 2 + ‖fderiv ℝ v (WithLp.toLp 2 (t, x'))‖ ^ 2)) :=
          ENNReal.ofReal_le_ofReal hle_int
      _ = ∫⁻ t in Ioc (0 : ℝ) R₀,
            ENNReal.ofReal (f t ^ 2 + ‖fderiv ℝ v (WithLp.toLp 2 (t, x'))‖ ^ 2) := by
          rw [intervalIntegral.integral_of_le hR₀_pos.le,
            ofReal_integral_eq_lintegral_ofReal hint_Ioc
              (Eventually.of_forall fun t ↦ by positivity)]
      _ ≤ ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (f t ^ 2 + ‖fderiv ℝ v (WithLp.toLp 2 (t, x'))‖ ^ 2) :=
          lintegral_mono_set Ioc_subset_Ioi_self
  have hm : Measurable (fun w : Split3 ↦ ENNReal.ofReal (v w ^ 2 + ‖fderiv ℝ v w‖ ^ 2)) :=
    ((hv.continuous.pow 2).add
      ((hv.continuous_fderiv one_ne_zero).norm.pow 2)).measurable.ennreal_ofReal
  rw [lintegral_normalHalfSpace_eq_lintegral_tan_Ioi hm]
  exact lintegral_mono hslice

/-- **Flat half-space Gagliardo $H^{1/2}$ trace inequality** for $C_c^1$ functions on
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))`. -/
theorem lintegral_flat_gagliardo_le
    {v : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) → ℝ}
    (hv : ContDiff ℝ 1 v) (hvc : HasCompactSupport v) :
    (∫⁻ x' : EuclideanSpace ℝ (Fin 2), ∫⁻ y' : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal ((v (WithLp.toLp 2 (0, x')) - v (WithLp.toLp 2 (0, y'))) ^ 2 /
          ‖x' - y'‖ ^ 3)) ≤
      (27 * (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere univ) *
        ∫⁻ w in (TauCeti.normalHalfSpace (E := EuclideanSpace ℝ (Fin 2)) 0 :
            Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))),
          ENNReal.ofReal (‖fderiv ℝ v w‖ ^ 2) := by
  let v0 : Tan2 → ℝ := fun x' ↦ v (WithLp.toLp 2 (0, x'))
  have hv0_cont : Continuous v0 :=
    hv.continuous.comp ((WithLp.homeomorphProd 2 ℝ Tan2).symm.continuous.comp
      (continuous_const.prodMk continuous_id))
  let g : Split3 → ℝ := fun w ↦ ‖fderiv ℝ v w‖
  have hg_cont : Continuous g := (hv.continuous_fderiv one_ne_zero).norm
  have hg_cpt : HasCompactSupport g := (hvc.fderiv ℝ).comp_left norm_zero
  have hg2_meas : Measurable (fun w : Split3 ↦ ENNReal.ofReal (g w ^ 2)) :=
    (hg_cont.pow 2).measurable.ennreal_ofReal
  let J : ℝ≥0∞ := ∫⁻ w in (TauCeti.normalHalfSpace (E := Tan2) 0 : Set Split3),
    ENNReal.ofReal (g w ^ 2)
  have hJ_eq : J = ∫⁻ x' : Tan2, ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (g (WithLp.toLp 2 (t, x')) ^ 2) :=
    lintegral_normalHalfSpace_eq_lintegral_tan_Ioi hg2_meas
  let eqv := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Tan2).symm.toContinuousLinearMap
  have hshift :
      (∫⁻ x' : Tan2, ∫⁻ y' : Tan2, ENNReal.ofReal ((v0 x' - v0 y') ^ 2 / ‖x' - y'‖ ^ 3)) =
        ∫⁻ h : Tan2, ∫⁻ x' : Tan2, ENNReal.ofReal ((v0 (x' + h) - v0 x') ^ 2 / ‖h‖ ^ 3) := by
    have hinner : ∀ x' : Tan2,
        (∫⁻ y' : Tan2, ENNReal.ofReal ((v0 x' - v0 y') ^ 2 / ‖x' - y'‖ ^ 3)) =
          ∫⁻ h : Tan2, ENNReal.ofReal ((v0 (x' + h) - v0 x') ^ 2 / ‖h‖ ^ 3) := fun x' ↦ by
      have hmp := measurePreserving_add_left (volume : Measure Tan2) x'
      have hemb := (Homeomorph.addLeft x').measurableEmbedding
      rw [← hmp.lintegral_comp_emb hemb]
      refine lintegral_congr fun h ↦ ?_
      have h1 : (v0 x' - v0 (x' + h)) ^ 2 = (v0 (x' + h) - v0 x') ^ 2 := by ring
      have h2 : ‖x' - (x' + h)‖ = ‖h‖ := by simp [sub_add_cancel_left]
      rw [h1, h2]
    simp_rw [hinner]
    refine lintegral_lintegral_swap ?_
    exact ((((hv0_cont.measurable.comp (measurable_fst.add measurable_snd)).sub
      (hv0_cont.measurable.comp measurable_fst)).pow_const 2).div
        (measurable_snd.norm.pow_const 3)).ennreal_ofReal.aemeasurable
  have hpolar :
      (∫⁻ h : Tan2, ∫⁻ x' : Tan2, ENNReal.ofReal ((v0 (x' + h) - v0 x') ^ 2 / ‖h‖ ^ 3)) =
        ∫⁻ u : sphere (0 : Tan2) 1,
          (∫⁻ r in Ioi (0 : ℝ), ∫⁻ x' : Tan2,
            ENNReal.ofReal ((v0 (x' + r • (u : Tan2)) - v0 x') ^ 2 / r ^ 2))
          ∂(volume : Measure Tan2).toSphere := by
    have hm_outer : Measurable (fun h : Tan2 ↦
        ∫⁻ x' : Tan2, ENNReal.ofReal ((v0 (x' + h) - v0 x') ^ 2 / ‖h‖ ^ 3)) :=
      Measurable.lintegral_prod_right' <|
        ((((hv0_cont.measurable.comp (measurable_snd.add measurable_fst)).sub
          (hv0_cont.measurable.comp measurable_snd)).pow_const 2).div
            (measurable_fst.norm.pow_const 3)).ennreal_ofReal
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hm_outer]
    refine lintegral_congr fun u ↦ setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hfr : Module.finrank ℝ Tan2 - 1 = 1 := by
      have : Module.finrank ℝ Tan2 = 2 := finrank_euclideanSpace_fin; omega
    have hnorm : ‖r • (u : Tan2)‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.le]
    rw [hfr, pow_one, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x' ↦ ?_
    rw [hnorm, ← ENNReal.ofReal_mul hr.le]
    congr 1; field_simp [hr.ne']
  have hray : ∀ u : sphere (0 : Tan2) 1,
      (∫⁻ r in Ioi (0 : ℝ), ∫⁻ x' : Tan2,
          ENNReal.ofReal ((v0 (x' + r • (u : Tan2)) - v0 x') ^ 2 / r ^ 2)) ≤ 27 * J := by
    intro u
    let ePerp : Split3 := WithLp.toLp 2 ((1 : ℝ), (0 : Tan2))
    let eU : Split3 := WithLp.toLp 2 ((0 : ℝ), (u : Tan2))
    have hePerp_norm : ‖ePerp‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]; simp [ePerp]
    have heU_norm : ‖eU‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]
      simp [eU, norm_eq_of_mem_sphere u]
    have hvert : ∀ (y' : Tan2) {r : ℝ}, 0 < r →
        |v (WithLp.toLp 2 (r, y')) - v0 y'| ≤ ∫ s in (0 : ℝ)..r, g (WithLp.toLp 2 (s, y')) := by
      intro y' r hr
      have hderiv : ∀ s ∈ uIcc (0 : ℝ) r,
          HasDerivAt (fun t ↦ v (WithLp.toLp 2 (t, y')))
            (fderiv ℝ v (WithLp.toLp 2 (s, y')) ePerp) s := fun s _ ↦ by
        have hp : HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 (t, y')) ePerp s :=
          eqv.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s y'))
        exact ((hv.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt s hp
      have hcd : Continuous (fun s ↦ fderiv ℝ v (WithLp.toLp 2 (s, y')) ePerp) :=
        ((hv.continuous_fderiv one_ne_zero).comp
          ((WithLp.homeomorphProd 2 ℝ Tan2).symm.continuous.comp
            (continuous_id.prodMk continuous_const))).clm_apply continuous_const
      have hftc :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcd.intervalIntegrable 0 r)
      rw [← hftc]
      calc |∫ s in (0 : ℝ)..r, fderiv ℝ v (WithLp.toLp 2 (s, y')) ePerp|
        _ ≤ ∫ s in (0 : ℝ)..r, |fderiv ℝ v (WithLp.toLp 2 (s, y')) ePerp| :=
            intervalIntegral.abs_integral_le_integral_abs hr.le
        _ ≤ ∫ s in (0 : ℝ)..r, g (WithLp.toLp 2 (s, y')) := by
            refine intervalIntegral.integral_mono_on hr.le (hcd.abs.intervalIntegrable 0 r)
              ((hg_cont.comp ((WithLp.homeomorphProd 2 ℝ Tan2).symm.continuous.comp
                (continuous_id.prodMk continuous_const))).intervalIntegrable 0 r) fun s _ ↦ ?_
            simpa [g, hePerp_norm, mul_one] using
              (fderiv ℝ v (WithLp.toLp 2 (s, y'))).le_opNorm ePerp
    have hhoriz : ∀ (x' : Tan2) {r : ℝ}, 0 < r →
        |v (WithLp.toLp 2 (r, x' + r • (u : Tan2))) - v (WithLp.toLp 2 (r, x'))| ≤
          ∫ s in (0 : ℝ)..r, g (WithLp.toLp 2 (r, x' + s • (u : Tan2))) := by
      intro x' r hr
      have hderiv : ∀ s ∈ uIcc (0 : ℝ) r,
          HasDerivAt (fun t ↦ v (WithLp.toLp 2 (r, x' + t • (u : Tan2))))
            (fderiv ℝ v (WithLp.toLp 2 (r, x' + s • (u : Tan2))) eU) s := fun s _ ↦ by
        have hp2 : HasDerivAt (fun t : ℝ ↦ x' + t • (u : Tan2)) (u : Tan2) s := by
          rw [hasDerivAt_const_add_iff]
          simpa only [one_smul] using (hasDerivAt_id' s).smul_const (u : Tan2)
        have hp : HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 (r, x' + t • (u : Tan2))) eU s :=
          eqv.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s r).prodMk hp2)
        exact ((hv.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt s hp
      have hpath_cont : Continuous (fun s : ℝ ↦ WithLp.toLp 2 (r, x' + s • (u : Tan2))) :=
        (WithLp.homeomorphProd 2 ℝ Tan2).symm.continuous.comp
          (continuous_const.prodMk (continuous_const.fun_add
            (continuous_id.smul continuous_const)))
      have hcd : Continuous (fun s ↦ fderiv ℝ v (WithLp.toLp 2 (r, x' + s • (u : Tan2))) eU) :=
        ((hv.continuous_fderiv one_ne_zero).comp hpath_cont).clm_apply continuous_const
      have hftc :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcd.intervalIntegrable 0 r)
      simp only [zero_smul, add_zero] at hftc
      rw [← hftc]
      calc |∫ s in (0 : ℝ)..r, fderiv ℝ v (WithLp.toLp 2 (r, x' + s • (u : Tan2))) eU|
        _ ≤ ∫ s in (0 : ℝ)..r, |fderiv ℝ v (WithLp.toLp 2 (r, x' + s • (u : Tan2))) eU| :=
            intervalIntegral.abs_integral_le_integral_abs hr.le
        _ ≤ ∫ s in (0 : ℝ)..r, g (WithLp.toLp 2 (r, x' + s • (u : Tan2))) := by
            refine intervalIntegral.integral_mono_on hr.le (hcd.abs.intervalIntegrable 0 r)
              ((hg_cont.comp hpath_cont).intervalIntegrable 0 r) fun s _ ↦ ?_
            simpa [g, heU_norm, mul_one] using
              (fderiv ℝ v (WithLp.toLp 2 (r, x' + s • (u : Tan2)))).le_opNorm eU
    let A : ℝ → Tan2 → ℝ≥0∞ := fun r x' ↦
      ENNReal.ofReal
        ((v0 (x' + r • (u : Tan2)) - v (WithLp.toLp 2 (r, x' + r • (u : Tan2)))) ^ 2 / r ^ 2)
    let B : ℝ → Tan2 → ℝ≥0∞ := fun r x' ↦
      ENNReal.ofReal
        ((v (WithLp.toLp 2 (r, x' + r • (u : Tan2))) - v (WithLp.toLp 2 (r, x'))) ^ 2 / r ^ 2)
    let C : ℝ → Tan2 → ℝ≥0∞ := fun r x' ↦
      ENNReal.ofReal ((v (WithLp.toLp 2 (r, x')) - v0 x') ^ 2 / r ^ 2)
    have hpt_abc : ∀ r ∈ Ioi (0 : ℝ), ∀ x' : Tan2,
        ENNReal.ofReal ((v0 (x' + r • (u : Tan2)) - v0 x') ^ 2 / r ^ 2) ≤
          3 * (A r x' + B r x' + C r x') := by
      intro r hr x'
      have ha_r : (v0 (x' + r • (u : Tan2)) - v0 x') ^ 2 / r ^ 2 ≤
          3 * ((v0 (x' + r • (u : Tan2)) - v (WithLp.toLp 2 (r, x' + r • (u : Tan2)))) ^ 2 / r ^ 2 +
            (v (WithLp.toLp 2 (r, x' + r • (u : Tan2))) - v (WithLp.toLp 2 (r, x'))) ^ 2 / r ^ 2 +
            (v (WithLp.toLp 2 (r, x')) - v0 x') ^ 2 / r ^ 2) := by
        have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
        have h3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c ↦ by
          nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
        have hsum : v0 (x' + r • (u : Tan2)) - v0 x' =
            (v0 (x' + r • (u : Tan2)) - v (WithLp.toLp 2 (r, x' + r • (u : Tan2)))) +
            (v (WithLp.toLp 2 (r, x' + r • (u : Tan2))) - v (WithLp.toLp 2 (r, x'))) +
            (v (WithLp.toLp 2 (r, x')) - v0 x') := by ring
        rw [hsum, ← add_div, ← add_div, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (h3 _ _ _) hr2.le
      calc ENNReal.ofReal ((v0 (x' + r • (u : Tan2)) - v0 x') ^ 2 / r ^ 2)
        _ ≤ ENNReal.ofReal (3 * ((v0 (x' + r • (u : Tan2)) -
              v (WithLp.toLp 2 (r, x' + r • (u : Tan2)))) ^ 2 / r ^ 2 +
            (v (WithLp.toLp 2 (r, x' + r • (u : Tan2))) - v (WithLp.toLp 2 (r, x'))) ^ 2 / r ^ 2 +
            (v (WithLp.toLp 2 (r, x')) - v0 x') ^ 2 / r ^ 2)) := ENNReal.ofReal_le_ofReal ha_r
        _ = 3 * (A r x' + B r x' + C r x') := by
            rw [ENNReal.ofReal_mul (by norm_num),
              ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_add (by positivity) (by positivity)]
            norm_num [A, B, C]
    have hC_bound : (∫⁻ r in Ioi (0 : ℝ), ∫⁻ x' : Tan2, C r x') ≤ 4 * J := by
      have hmC : Measurable (fun p : ℝ × Tan2 ↦ C p.1 p.2) :=
        ((((hv.continuous.measurable.comp
          (WithLp.homeomorphProd 2 ℝ Tan2).symm.continuous.measurable).sub
          (hv0_cont.measurable.comp measurable_snd)).pow_const 2).div
            (measurable_fst.pow_const 2)).ennreal_ofReal
      rw [lintegral_lintegral_swap hmC.aemeasurable, hJ_eq, ← lintegral_const_mul' 4 _ (by simp)]
      refine lintegral_mono fun x' ↦ ?_
      have hslice_c : HasCompactSupport (fun s : ℝ ↦ g (WithLp.toLp 2 (s, x'))) := by
        obtain ⟨R, hR⟩ := hg_cpt.isCompact.isBounded.subset_closedBall (0 : Split3)
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
          fun s hs ↦ ?_
        have hmem := hR (subset_tsupport g hs)
        rw [mem_closedBall_zero_iff] at hmem
        have habs : |s| ≤ R := by
          have hsq : s ^ 2 ≤ ‖WithLp.toLp 2 (s, x')‖ ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2]; simp
          rw [← sq_le_sq₀ (abs_nonneg s) (le_trans (norm_nonneg _) hmem), sq_abs]
          exact hsq.trans (pow_le_pow_left₀ (norm_nonneg _) hmem 2)
        exact abs_le.mp habs
      have hslice_cont : Continuous (fun s : ℝ ↦ g (WithLp.toLp 2 (s, x'))) :=
        hg_cont.comp ((WithLp.homeomorphProd 2 ℝ Tan2).symm.continuous.comp
          (continuous_id.prodMk continuous_const))
      calc ∫⁻ r in Ioi (0 : ℝ), C r x'
        _ ≤ ∫⁻ r in Ioi (0 : ℝ),
              ENNReal.ofReal (((∫ s in (0 : ℝ)..r, g (WithLp.toLp 2 (s, x'))) / r) ^ 2) := by
            refine setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ENNReal.ofReal_le_ofReal ?_
            rw [div_pow]
            refine div_le_div_of_nonneg_right ?_ (sq_nonneg r)
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hvert x' hr) 2
        _ ≤ 4 * ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (g (WithLp.toLp 2 (s, x')) ^ 2) :=
            lintegral_hardy_Ioi hslice_cont hslice_c fun _ ↦ norm_nonneg _
    have hA_eq_C : (∫⁻ r in Ioi (0 : ℝ), ∫⁻ x' : Tan2, A r x') =
        ∫⁻ r in Ioi (0 : ℝ), ∫⁻ x' : Tan2, C r x' := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      have hmp := measurePreserving_add_right (volume : Measure Tan2) (r • (u : Tan2))
      have hemb := (Homeomorph.addRight (r • (u : Tan2))).measurableEmbedding
      symm
      rw [← hmp.lintegral_comp_emb hemb]
      refine lintegral_congr fun x' ↦ ?_
      dsimp only [A, C, Function.comp_apply]
      congr 2; ring
    have hB_bound : (∫⁻ r in Ioi (0 : ℝ), ∫⁻ x' : Tan2, B r x') ≤ J := by
      have hJ_swap : J = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ x' : Tan2,
          ENNReal.ofReal (g (WithLp.toLp 2 (r, x')) ^ 2) := by
        rw [hJ_eq]
        refine lintegral_lintegral_swap ?_
        exact (hg2_meas.comp ((WithLp.homeomorphProd 2 ℝ Tan2).symm.continuous.measurable.comp
          (measurable_snd.prodMk measurable_fst))).aemeasurable
      rw [hJ_swap]
      refine setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_
      have hB_pt : ∀ x' : Tan2, B r x' ≤
          ENNReal.ofReal r⁻¹ * ∫⁻ s in Ioc (0 : ℝ) r,
            ENNReal.ofReal (g (WithLp.toLp 2 (r, x' + s • (u : Tan2))) ^ 2) := fun x' ↦ by
        have hscont : Continuous (fun s : ℝ ↦ g (WithLp.toLp 2 (r, x' + s • (u : Tan2)))) :=
          hg_cont.comp ((WithLp.homeomorphProd 2 ℝ Tan2).symm.continuous.comp
            (continuous_const.prodMk (continuous_const.fun_add
              (continuous_id.smul continuous_const))))
        have hcs := sq_intervalIntegral_le_mul hscont hr
        have hdiv : (v (WithLp.toLp 2 (r, x' + r • (u : Tan2))) - v (WithLp.toLp 2 (r, x'))) ^ 2 /
            r ^ 2 ≤ r⁻¹ * ∫ s in (0 : ℝ)..r, g (WithLp.toLp 2 (r, x' + s • (u : Tan2))) ^ 2 := by
          have hsq : (v (WithLp.toLp 2 (r, x' + r • (u : Tan2))) -
              v (WithLp.toLp 2 (r, x'))) ^ 2 ≤
              r * ∫ s in (0 : ℝ)..r, g (WithLp.toLp 2 (r, x' + s • (u : Tan2))) ^ 2 := by
            rw [← sq_abs]
            exact (pow_le_pow_left₀ (abs_nonneg _) (hhoriz x' hr) 2).trans hcs
          calc _ ≤ (r * ∫ s in (0 : ℝ)..r,
                g (WithLp.toLp 2 (r, x' + s • (u : Tan2))) ^ 2) / r ^ 2 :=
                div_le_div_of_nonneg_right hsq (sq_nonneg r)
            _ = r⁻¹ * ∫ s in (0 : ℝ)..r, g (WithLp.toLp 2 (r, x' + s • (u : Tan2))) ^ 2 := by
                field_simp [hr.ne']
        have hint : IntegrableOn (fun s ↦ g (WithLp.toLp 2 (r, x' + s • (u : Tan2))) ^ 2)
            (Ioc 0 r) volume :=
          ((hscont.pow 2).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
        calc B r x'
          _ ≤ ENNReal.ofReal (r⁻¹ * ∫ s in (0 : ℝ)..r,
                g (WithLp.toLp 2 (r, x' + s • (u : Tan2))) ^ 2) := ENNReal.ofReal_le_ofReal hdiv
          _ = ENNReal.ofReal r⁻¹ * ∫⁻ s in Ioc (0 : ℝ) r,
                ENNReal.ofReal (g (WithLp.toLp 2 (r, x' + s • (u : Tan2))) ^ 2) := by
              rw [ENNReal.ofReal_mul (inv_nonneg.mpr hr.le),
                intervalIntegral.integral_of_le hr.le,
                ofReal_integral_eq_lintegral_ofReal hint
                  (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      have hm_sw : Measurable (fun p : Tan2 × ℝ ↦
          ENNReal.ofReal (g (WithLp.toLp 2 (r, p.1 + p.2 • (u : Tan2))) ^ 2)) :=
        ((hg_cont.comp ((WithLp.homeomorphProd 2 ℝ Tan2).symm.continuous.comp
          (continuous_const.prodMk (continuous_fst.add
            (continuous_snd.smul continuous_const))))).pow 2).measurable.ennreal_ofReal
      calc ∫⁻ x' : Tan2, B r x'
        _ ≤ ∫⁻ x' : Tan2, ENNReal.ofReal r⁻¹ * ∫⁻ s in Ioc (0 : ℝ) r,
              ENNReal.ofReal (g (WithLp.toLp 2 (r, x' + s • (u : Tan2))) ^ 2) :=
            lintegral_mono hB_pt
        _ = ENNReal.ofReal r⁻¹ * ∫⁻ x' : Tan2, ∫⁻ s in Ioc (0 : ℝ) r,
              ENNReal.ofReal (g (WithLp.toLp 2 (r, x' + s • (u : Tan2))) ^ 2) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal r⁻¹ * ∫⁻ s in Ioc (0 : ℝ) r, ∫⁻ x' : Tan2,
              ENNReal.ofReal (g (WithLp.toLp 2 (r, x' + s • (u : Tan2))) ^ 2) := by
            rw [lintegral_lintegral_swap hm_sw.aemeasurable]
        _ = ENNReal.ofReal r⁻¹ * ∫⁻ _s in Ioc (0 : ℝ) r, ∫⁻ x' : Tan2,
              ENNReal.ofReal (g (WithLp.toLp 2 (r, x')) ^ 2) := by
            congr 1
            refine setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
            have hmp := measurePreserving_add_right (volume : Measure Tan2) (s • (u : Tan2))
            have hemb := (Homeomorph.addRight (s • (u : Tan2))).measurableEmbedding
            exact hmp.lintegral_comp_emb hemb
              (fun y' ↦ ENNReal.ofReal (g (WithLp.toLp 2 (r, y')) ^ 2))
        _ = ∫⁻ x' : Tan2, ENNReal.ofReal (g (WithLp.toLp 2 (r, x')) ^ 2) := by
            rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
              mul_comm (∫⁻ x' : Tan2, ENNReal.ofReal (g (WithLp.toLp 2 (r, x')) ^ 2)),
              ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne',
              ENNReal.ofReal_one, one_mul]
    have hmA : ∀ r : ℝ, Measurable (A r) := fun r ↦
      ((((hv0_cont.measurable.comp (measurable_id.add measurable_const)).sub
        (hv.continuous.measurable.comp
          ((WithLp.homeomorphProd 2 ℝ Tan2).symm.continuous.measurable.comp
            (measurable_const.prodMk (measurable_id.add measurable_const))))).pow_const 2).div
              measurable_const).ennreal_ofReal
    have hmB : ∀ r : ℝ, Measurable (B r) := fun r ↦
      ((((hv.continuous.measurable.comp
          ((WithLp.homeomorphProd 2 ℝ Tan2).symm.continuous.measurable.comp
            (measurable_const.prodMk (measurable_id.add measurable_const)))).sub
        (hv.continuous.measurable.comp
          ((WithLp.homeomorphProd 2 ℝ Tan2).symm.continuous.measurable.comp
            (measurable_const.prodMk measurable_id)))).pow_const 2).div
              measurable_const).ennreal_ofReal
    have hmpA : Measurable (fun r ↦ ∫⁻ x' : Tan2, A r x') :=
      Measurable.lintegral_prod_right' <|
        ((((hv0_cont.measurable.comp
          (measurable_snd.add (measurable_fst.smul measurable_const))).sub
          (hv.continuous.measurable.comp
            ((WithLp.homeomorphProd 2 ℝ Tan2).symm.continuous.measurable.comp
              (measurable_fst.prodMk (measurable_snd.add
                (measurable_fst.smul measurable_const)))))).pow_const 2).div
              (measurable_fst.pow_const 2)).ennreal_ofReal
    have hmpB : Measurable (fun r ↦ ∫⁻ x' : Tan2, B r x') :=
      Measurable.lintegral_prod_right' <|
        ((((hv.continuous.measurable.comp
            ((WithLp.homeomorphProd 2 ℝ Tan2).symm.continuous.measurable.comp
              (measurable_fst.prodMk (measurable_snd.add
                (measurable_fst.smul measurable_const))))).sub
          (hv.continuous.measurable.comp
            ((WithLp.homeomorphProd 2 ℝ Tan2).symm.continuous.measurable.comp
              (measurable_fst.prodMk measurable_snd)))).pow_const 2).div
              (measurable_fst.pow_const 2)).ennreal_ofReal
    calc ∫⁻ r in Ioi (0 : ℝ), ∫⁻ x' : Tan2,
          ENNReal.ofReal ((v0 (x' + r • (u : Tan2)) - v0 x') ^ 2 / r ^ 2)
      _ ≤ ∫⁻ r in Ioi (0 : ℝ), ∫⁻ x' : Tan2, 3 * (A r x' + B r x' + C r x') :=
          setLIntegral_mono' measurableSet_Ioi fun r hr ↦ lintegral_mono (hpt_abc r hr)
      _ = 3 * ((∫⁻ r in Ioi (0 : ℝ), ∫⁻ x' : Tan2, A r x') +
            (∫⁻ r in Ioi (0 : ℝ), ∫⁻ x' : Tan2, B r x') +
            (∫⁻ r in Ioi (0 : ℝ), ∫⁻ x' : Tan2, C r x')) := by
          simp_rw [lintegral_const_mul' 3 _ (by simp)]
          congr 1
          have hadd1 : ∀ r : ℝ, (∫⁻ x' : Tan2, A r x' + B r x' + C r x') =
              (∫⁻ x' : Tan2, A r x') + (∫⁻ x' : Tan2, B r x') + (∫⁻ x' : Tan2, C r x') :=
            fun r ↦ by
              rw [lintegral_add_left ((hmA r).fun_add (hmB r)), lintegral_add_left (hmA r)]
          simp_rw [hadd1]
          rw [lintegral_add_left (hmpA.fun_add hmpB), lintegral_add_left hmpA]
      _ ≤ 3 * (4 * J + J + 4 * J) := by
          rw [hA_eq_C]
          gcongr
      _ = 27 * J := by ring
  rw [hshift, hpolar]
  calc ∫⁻ u : sphere (0 : Tan2) 1,
        (∫⁻ r in Ioi (0 : ℝ), ∫⁻ x' : Tan2,
          ENNReal.ofReal ((v0 (x' + r • (u : Tan2)) - v0 x') ^ 2 / r ^ 2))
        ∂(volume : Measure Tan2).toSphere
    _ ≤ ∫⁻ _u : sphere (0 : Tan2) 1, 27 * J ∂(volume : Measure Tan2).toSphere :=
        lintegral_mono hray
    _ = (27 * (volume : Measure Tan2).toSphere univ) * J := by
        rw [lintegral_const]; ring

end MeasureTheory

end
