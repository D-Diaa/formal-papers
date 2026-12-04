module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.SharpGarding.FriedrichsRemainder

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Friedrichs Operator Positivity and the Lax–Nirenberg Sharp Gårding Inequality

Establishes frequency-rescaling invariance of `S^m_{ρ, δ}`, the `S⁰_{0,0}` Calderón–Vaillancourt
quadratic-form bound, exact nonnegativity of the quantized Friedrichs symmetrization operator
`Op(p_F)` for globally nonnegative first-order symbols `a ∈ S¹_{1,0}`, and the complete
high-frequency cutoff proof of the Lax–Nirenberg / Hörmander sharp Gårding inequality.
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform Finset Metric Set Filter
open scoped ContDiff RealInnerProductSpace InnerProductSpace SchwartzMap Topology

namespace TauCeti.Symbol

section RescalingAndS00

variable {n : ℕ}

private theorem one_add_norm_sq_pos_op (ξ : CoordinateSpace n) : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by
  positivity

private theorem coordinateDeriv_comp_const_smul {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : CoordinateSpace n → A} (hf : ContDiff ℝ ∞ f) (c : ℝ)
    (β : List (Fin n)) (ξ : CoordinateSpace n) :
    coordinateDeriv β (fun η ↦ f (c • η)) ξ = c ^ β.length • coordinateDeriv β f (c • ξ) := by
  induction β generalizing ξ with
  | nil => simp
  | cons j β ih =>
    have hfun : coordinateDeriv β (fun η ↦ f (c • η)) =
        fun η ↦ c ^ β.length • coordinateDeriv β f (c • η) := funext ih
    rw [coordinateDeriv_cons, hfun]
    let g : CoordinateSpace n → A := coordinateDeriv β f
    have hg : ContDiff ℝ ∞ g := hf.coordinateDeriv β
    have hd1 : HasFDerivAt g (fderiv ℝ g (c • ξ)) (c • ξ) :=
      (hg.differentiable (by simp) (c • ξ)).hasFDerivAt
    have hd2 : HasFDerivAt (fun η : CoordinateSpace n ↦ c • η)
        (c • ContinuousLinearMap.id ℝ (CoordinateSpace n)) ξ :=
      (hasFDerivAt_id ξ).const_smul c
    have hd3 : HasFDerivAt (fun η : CoordinateSpace n ↦ c ^ β.length • g (c • η))
        (c ^ β.length • ((fderiv ℝ g (c • ξ)).comp
          (c • ContinuousLinearMap.id ℝ (CoordinateSpace n)))) ξ :=
      (hd1.comp ξ hd2).const_smul (c ^ β.length)
    rw [hd3.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_smul, List.length_cons, pow_succ,
      coordinateDeriv_cons, g]

private theorem mixedDeriv_comp_snd_const_smul {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {a : CoordinateSpace n × CoordinateSpace n → A} (ha : ContDiff ℝ ∞ a) (c : ℝ)
    (α β : List (Fin n)) (x ξ : CoordinateSpace n) :
    mixedDeriv α β (fun p ↦ a (p.1, c • p.2)) x ξ =
      c ^ β.length • mixedDeriv α β a x (c • ξ) := by
  rw [mixedDeriv_def, mixedDeriv_def]
  have hinner (y : CoordinateSpace n) :
      coordinateDeriv β (fun η ↦ a (y, c • η)) ξ =
        c ^ β.length • coordinateDeriv β (fun η ↦ a (y, η)) (c • ξ) :=
    coordinateDeriv_comp_const_smul (ha.comp (contDiff_const.prodMk contDiff_id)) c β ξ
  simp_rw [hinner]
  exact congrFun (coordinateDeriv_const_smul α
    (fun y ↦ coordinateDeriv β (fun η ↦ a (y, η)) (c • ξ)) (c ^ β.length)) x

private theorem one_add_norm_smul_sq_rpow_le {c : ℝ} (hc : c ≠ 0) (r : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ : CoordinateSpace n,
      (1 + ‖c • ξ‖ ^ 2) ^ r ≤ K * (1 + ‖ξ‖ ^ 2) ^ r := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hmin_pos : 0 < min 1 (c ^ 2) := lt_min zero_lt_one hc2
  have hmax_pos : 0 < max 1 (c ^ 2) := lt_max_of_lt_left zero_lt_one
  refine ⟨max ((max 1 (c ^ 2)) ^ r) ((min 1 (c ^ 2)) ^ r), by positivity, fun ξ ↦ ?_⟩
  have hbr_pos : 0 < 1 + ‖ξ‖ ^ 2 := one_add_norm_sq_pos_op ξ
  have hnorm : 1 + ‖c • ξ‖ ^ 2 = 1 + c ^ 2 * ‖ξ‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hnorm]
  by_cases hr : 0 ≤ r
  · have hle : 1 + c ^ 2 * ‖ξ‖ ^ 2 ≤ max 1 (c ^ 2) * (1 + ‖ξ‖ ^ 2) := by
      have h1 : (1 : ℝ) ≤ max 1 (c ^ 2) := le_max_left _ _
      have h2 : c ^ 2 ≤ max 1 (c ^ 2) := le_max_right _ _
      nlinarith [sq_nonneg ‖ξ‖]
    calc (1 + c ^ 2 * ‖ξ‖ ^ 2) ^ r
        ≤ (max 1 (c ^ 2) * (1 + ‖ξ‖ ^ 2)) ^ r :=
          Real.rpow_le_rpow (by positivity) hle hr
      _ = (max 1 (c ^ 2)) ^ r * (1 + ‖ξ‖ ^ 2) ^ r :=
          Real.mul_rpow hmax_pos.le hbr_pos.le
      _ ≤ max ((max 1 (c ^ 2)) ^ r) ((min 1 (c ^ 2)) ^ r) * (1 + ‖ξ‖ ^ 2) ^ r :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hlt : r ≤ 0 := (not_le.1 hr).le
    have hge : min 1 (c ^ 2) * (1 + ‖ξ‖ ^ 2) ≤ 1 + c ^ 2 * ‖ξ‖ ^ 2 := by
      have h1 : min 1 (c ^ 2) ≤ 1 := min_le_left _ _
      have h2 : min 1 (c ^ 2) ≤ c ^ 2 := min_le_right _ _
      nlinarith [sq_nonneg ‖ξ‖]
    calc (1 + c ^ 2 * ‖ξ‖ ^ 2) ^ r
        ≤ (min 1 (c ^ 2) * (1 + ‖ξ‖ ^ 2)) ^ r :=
          Real.rpow_le_rpow_of_nonpos (mul_pos hmin_pos hbr_pos) hge hlt
      _ = (min 1 (c ^ 2)) ^ r * (1 + ‖ξ‖ ^ 2) ^ r :=
          Real.mul_rpow hmin_pos.le hbr_pos.le
      _ ≤ max ((max 1 (c ^ 2)) ^ r) ((min 1 (c ^ 2)) ^ r) * (1 + ‖ξ‖ ^ 2) ^ r :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Rescaling the frequency variable by a nonzero scalar preserves `S^m_{ρ, δ}`. -/
theorem isUniformSymbol_comp_snd_const_smul {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {m ρ δ : ℝ} {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : IsUniformSymbol m ρ δ a) {c : ℝ} (hc : c ≠ 0) :
    IsUniformSymbol m ρ δ (fun p ↦ a (p.1, c • p.2)) := by
  obtain ⟨ha_sm, ha_bd⟩ := isUniformSymbol_iff.1 ha
  rw [isUniformSymbol_iff]
  refine ⟨ha_sm.comp (contDiff_fst.prodMk (contDiff_snd.const_smul c)), fun α β ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := ha_bd α β
  set r : ℝ := (m + δ * (α.length : ℝ) - ρ * (β.length : ℝ)) / 2
  obtain ⟨K, hK0, hK⟩ := one_add_norm_smul_sq_rpow_le (n := n) hc r
  refine ⟨|c| ^ β.length * C * K, by positivity, fun x ξ ↦ ?_⟩
  rw [mixedDeriv_comp_snd_const_smul ha_sm c α β x ξ, norm_smul, Real.norm_eq_abs, abs_pow]
  calc |c| ^ β.length * ‖mixedDeriv α β a x (c • ξ)‖
      ≤ |c| ^ β.length * (C * (1 + ‖c • ξ‖ ^ 2) ^ r) :=
        mul_le_mul_of_nonneg_left (hC x (c • ξ)) (by positivity)
    _ ≤ |c| ^ β.length * (C * (K * (1 + ‖ξ‖ ^ 2) ^ r)) := by
        have := hK ξ; gcongr
    _ = |c| ^ β.length * C * K * (1 + ‖ξ‖ ^ 2) ^ r := by ring

/-- `S⁰_{0,0}` quadratic-form bound and integrability from Calderón–Vaillancourt. -/
theorem exists_abs_re_integral_inner_quantize_S00_le {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] V}
    (ha : IsUniformSymbol 0 0 0 a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      Integrable (fun x : CoordinateSpace n ↦ ⟪quantizeSchwartzValue a u x, u x⟫_ℂ) volume ∧
      |(∫ x, ⟪quantizeSchwartzValue a u x, u x⟫_ℂ).re| ≤
        C * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 := by
  obtain ⟨T, hT⟩ := TauCeti.exists_quantize_S00_Lp ha
  refine ⟨‖T‖, T.opNorm_nonneg, fun u ↦ ?_⟩
  have hae : (fun x : CoordinateSpace n ↦
        ⟪(T (u.toLp 2 volume) : CoordinateSpace n → V) x,
          (u.toLp 2 volume : CoordinateSpace n → V) x⟫_ℂ) =ᵐ[volume]
      fun x : CoordinateSpace n ↦ ⟪quantizeSchwartzValue a u x, u x⟫_ℂ := by
    filter_upwards [hT u, u.coeFn_toLp 2 volume] with x h1 h2
    rw [h1, h2]
  have hint : Integrable (fun x : CoordinateSpace n ↦
      ⟪quantizeSchwartzValue a u x, u x⟫_ℂ) volume :=
    (L2.integrable_inner (𝕜 := ℂ) (T (u.toLp 2 volume)) (u.toLp 2 volume)).congr hae
  have hlp : ∫ x, ⟪quantizeSchwartzValue a u x, u x⟫_ℂ =
      ⟪T (u.toLp 2 volume), u.toLp 2 volume⟫_ℂ := by
    rw [L2.inner_def]
    exact (integral_congr_ae hae).symm
  refine ⟨hint, ?_⟩
  rw [hlp]
  calc |(⟪T (u.toLp 2 volume), u.toLp 2 volume⟫_ℂ).re|
      ≤ ‖T (u.toLp 2 volume)‖ * ‖u.toLp 2 volume‖ :=
        (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ ‖T‖ * ‖u.toLp 2 volume‖ * ‖u.toLp 2 volume‖ :=
        mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _)
    _ = ‖T‖ * ‖u.toLp 2 volume‖ ^ 2 := by ring

end RescalingAndS00

section FriedrichsPositivity

variable {n : ℕ}

private theorem integral_inner_left {α V : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {f : α → V} (hf : Integrable f μ) (c : V) :
    ∫ x, ⟪f x, c⟫_ℂ ∂μ = ⟪∫ x, f x ∂μ, c⟫_ℂ := by
  have h1 := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (hf.const_inner (𝕜 := ℂ) c)
  rw [integral_inner (𝕜 := ℂ) hf c] at h1
  simpa only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, inner_conj_symm] using h1

private def friedrichsWeightSchwartz (n : ℕ) (η : CoordinateSpace n) :
    𝓢(CoordinateSpace n, ℂ) :=
  ((hasCompactSupport_friedrichsWeight n η).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (contDiff_friedrichsWeight n η))

private theorem friedrichsWeightSchwartz_apply (n : ℕ) (η ζ : CoordinateSpace n) :
    friedrichsWeightSchwartz n η ζ = (friedrichsWeight n η ζ : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ ζ

private theorem fourierInv_friedrichsWeightSchwartz (n : ℕ) (η z : CoordinateSpace n) :
    𝓕⁻ (friedrichsWeightSchwartz n η) z =
      𝐞 ⟪η, z⟫ • (((1 + ‖η‖ ^ 2) ^ ((n : ℝ) / 8) : ℝ) : ℂ) •
        friedrichsKernel n ((1 + ‖η‖ ^ 2) ^ (1 / 4 : ℝ) • z) := by
  rw [SchwartzMap.fourierInv_coe,
    show (friedrichsWeightSchwartz n η : CoordinateSpace n → ℂ) =
      fun ζ ↦ (friedrichsWeight n η ζ : ℂ) from funext (friedrichsWeightSchwartz_apply n η)]
  exact fourierInv_friedrichsWeight_complex n η z

private theorem conj_fourierInv_friedrichsWeightSchwartz (n : ℕ) (η z : CoordinateSpace n) :
    starRingEnd ℂ (𝓕⁻ (friedrichsWeightSchwartz n η) z) =
      𝓕⁻ (friedrichsWeightSchwartz n η) (-z) := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, Real.fourierInv_eq]
  have hint : Integrable (fun ζ : CoordinateSpace n ↦
      𝐞 ⟪ζ, z⟫ • friedrichsWeightSchwartz n η ζ) volume :=
    (friedrichsWeightSchwartz n η).integrable.norm.mono'
      ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
        (friedrichsWeightSchwartz n η).continuous).aestronglyMeasurable
      (.of_forall fun ζ ↦ by rw [Circle.norm_smul])
  have hconj := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint
  change Complex.conjCLE.toContinuousLinearMap _ = _
  rw [← hconj]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, friedrichsWeightSchwartz_apply,
    Circle.smul_def, smul_eq_mul, map_mul, Complex.conj_ofReal, inner_neg_right]
  congr 1
  rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

private theorem fourierMultiplierCLM_friedrichsWeight_eq_integral {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (η : CoordinateSpace n) (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n) :
    SchwartzMap.fourierMultiplierCLM V (friedrichsWeightSchwartz n η) u y =
      ∫ ζ : CoordinateSpace n, 𝐞 ⟪ζ, y⟫ • (friedrichsWeight n η ζ : ℂ) • 𝓕 u ζ := by
  rw [SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
  dsimp only
  rw [SchwartzMap.smulLeftCLM_apply_apply (friedrichsWeightSchwartz n η).hasTemperateGrowth,
    friedrichsWeightSchwartz_apply]

private def sliceOp {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W) (η : CoordinateSpace n)
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) : W :=
  ∫ ζ : CoordinateSpace n, 𝐞 ⟪ζ, x⟫ • friedrichsSlice a η (x, ζ) (𝓕 u ζ)

private theorem continuous_friedrichsSlice_joint {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : IsUniformSymbol 1 1 0 a) :
    Continuous fun q : (CoordinateSpace n × CoordinateSpace n) × CoordinateSpace n ↦
      friedrichsSlice a q.2 q.1 := by
  obtain ⟨ha_sm, ha_bd⟩ := isUniformSymbol_iff.1 ha
  obtain ⟨Ca, hCa0, hCa⟩ := ha_bd [] []
  have hCa' (y η : CoordinateSpace n) : ‖a (y, η)‖ ≤ Ca * (1 + ‖η‖ ^ 2) ^ (1 / 2 : ℝ) := by
    simpa [mixedDeriv_nil_nil] using hCa y η
  have hbr_cont : Continuous fun η : CoordinateSpace n ↦ (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) :=
    (continuous_const.add (continuous_norm.pow 2)).rpow_const fun η ↦
      Or.inl (one_add_norm_sq_pos_op η).ne'
  have hpre : Continuous fun q : (CoordinateSpace n × CoordinateSpace n) × CoordinateSpace n ↦
      (1 + ‖q.2‖ ^ 2) ^ (-(n : ℝ) / 4) *
        friedrichsMollifier n ((1 + ‖q.2‖ ^ 2) ^ (-1 / 4 : ℝ) • (q.2 - q.1.2)) :=
    ((continuous_const.add ((continuous_norm.comp continuous_snd).pow 2)).rpow_const fun q ↦
        Or.inl (one_add_norm_sq_pos_op q.2).ne').mul
      ((friedrichsMollifier n).continuous.comp
        ((hbr_cont.comp continuous_snd).smul (continuous_snd.sub (continuous_snd.comp
          continuous_fst))))
  have hint_cont : Continuous fun q : (CoordinateSpace n × CoordinateSpace n) × CoordinateSpace n ↦
      ∫ w : CoordinateSpace n,
        (𝐞 ⟪(1 + ‖q.2‖ ^ 2) ^ (-1 / 4 : ℝ) • (q.2 - q.1.2), w⟫ • friedrichsKernel n w) •
          a (q.1.1 - (1 + ‖q.2‖ ^ 2) ^ (-1 / 4 : ℝ) • w, q.2) := by
    rw [continuous_iff_continuousAt]
    intro q₀
    let B : ℝ := Ca * (1 + (‖q₀.2‖ + 1) ^ 2) ^ (1 / 2 : ℝ)
    have hcont_w : Continuous fun p :
        ((CoordinateSpace n × CoordinateSpace n) × CoordinateSpace n) × CoordinateSpace n ↦
          (𝐞 ⟪(1 + ‖p.1.2‖ ^ 2) ^ (-1 / 4 : ℝ) • (p.1.2 - p.1.1.2), p.2⟫ •
            friedrichsKernel n p.2) •
            a (p.1.1.1 - (1 + ‖p.1.2‖ ^ 2) ^ (-1 / 4 : ℝ) • p.2, p.1.2) := by
      have hphase : Continuous fun p :
          ((CoordinateSpace n × CoordinateSpace n) × CoordinateSpace n) × CoordinateSpace n ↦
            𝐞 ⟪(1 + ‖p.1.2‖ ^ 2) ^ (-1 / 4 : ℝ) • (p.1.2 - p.1.1.2), p.2⟫ :=
        Real.continuous_fourierChar.comp
          (((hbr_cont.comp (continuous_snd.comp continuous_fst)).smul
            ((continuous_snd.comp continuous_fst).sub
              (continuous_snd.comp (continuous_fst.comp continuous_fst)))).inner continuous_snd)
      have harg : Continuous fun p :
          ((CoordinateSpace n × CoordinateSpace n) × CoordinateSpace n) × CoordinateSpace n ↦
            a (p.1.1.1 - (1 + ‖p.1.2‖ ^ 2) ^ (-1 / 4 : ℝ) • p.2, p.1.2) :=
        ha_sm.continuous.comp
          (((continuous_fst.comp (continuous_fst.comp continuous_fst)).sub
            ((hbr_cont.comp (continuous_snd.comp continuous_fst)).smul continuous_snd)).prodMk
            (continuous_snd.comp continuous_fst))
      exact (hphase.smul ((friedrichsKernel n).continuous.comp continuous_snd)).smul harg
    refine continuousAt_of_dominated (bound := fun w ↦ ‖friedrichsKernel n w‖ * B)
      (Eventually.of_forall fun q ↦
        (hcont_w.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Filter.mem_of_superset (Metric.closedBall_mem_nhds q₀ one_pos) fun q hq ↦
        ae_of_all volume fun w ↦ ?_)
      ((friedrichsKernel n).integrable.norm.mul_const B)
      (ae_of_all volume fun w ↦
        (hcont_w.comp (continuous_id.prodMk continuous_const)).continuousAt)
    have hq2 : dist q.2 q₀.2 ≤ 1 :=
      (le_max_right (dist q.1 q₀.1) (dist q.2 q₀.2)).trans
        (by simpa [Prod.dist_eq] using Metric.mem_closedBall.1 hq)
    have hη_le : ‖q.2‖ ≤ ‖q₀.2‖ + 1 := by
      have htri := norm_sub_norm_le q.2 q₀.2
      rw [← dist_eq_norm] at htri
      linarith
    have hbr_le : (1 + ‖q.2‖ ^ 2) ^ (1 / 2 : ℝ) ≤ (1 + (‖q₀.2‖ + 1) ^ 2) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg q.2, norm_nonneg q₀.2])
        (by norm_num)
    rw [norm_smul, Circle.norm_smul]
    exact mul_le_mul_of_nonneg_left
      ((hCa' _ _).trans (mul_le_mul_of_nonneg_left hbr_le hCa0)) (norm_nonneg _)
  have heq : (fun q : (CoordinateSpace n × CoordinateSpace n) × CoordinateSpace n ↦
      friedrichsSlice a q.2 q.1) =
      fun q ↦ ((1 + ‖q.2‖ ^ 2) ^ (-(n : ℝ) / 4) *
        friedrichsMollifier n ((1 + ‖q.2‖ ^ 2) ^ (-1 / 4 : ℝ) • (q.2 - q.1.2))) •
        ∫ w : CoordinateSpace n,
          (𝐞 ⟪(1 + ‖q.2‖ ^ 2) ^ (-1 / 4 : ℝ) • (q.2 - q.1.2), w⟫ • friedrichsKernel n w) •
            a (q.1.1 - (1 + ‖q.2‖ ^ 2) ^ (-1 / 4 : ℝ) • w, q.2) := by
    ext1 q; exact friedrichsSlice_def a q.2 q.1
  rw [heq]
  exact hpre.smul hint_cont

private theorem continuous_sliceOp_joint {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : IsUniformSymbol 1 1 0 a) (u : 𝓢(CoordinateSpace n, V)) :
    Continuous fun p : CoordinateSpace n × CoordinateSpace n ↦ sliceOp a p.2 u p.1 := by
  obtain ⟨Cs, _, hCs⟩ := exists_norm_friedrichsSlice_le ha
  have hK_joint := continuous_friedrichsSlice_joint ha
  change Continuous fun p : CoordinateSpace n × CoordinateSpace n ↦
    ∫ ζ : CoordinateSpace n, 𝐞 ⟪ζ, p.1⟫ • friedrichsSlice a p.2 (p.1, ζ) (𝓕 u ζ)
  refine continuous_of_dominated
    (F := fun (p : CoordinateSpace n × CoordinateSpace n) (ζ : CoordinateSpace n) ↦
      𝐞 ⟪ζ, p.1⟫ • friedrichsSlice a p.2 (p.1, ζ) (𝓕 u ζ))
    (bound := fun ζ ↦ Cs * ((1 + ‖(1 : ℝ) • ζ‖ ^ 2) ^ ((1 : ℝ) / 2) * ‖𝓕 u ζ‖))
    (fun p ↦ ?_) (fun p ↦ ae_of_all volume fun ζ ↦ ?_)
    (((𝓕 u).integrable_one_add_norm_smul_sq_rpow_mul_norm 1 1).const_mul Cs)
    (ae_of_all volume fun ζ ↦ ?_)
  · exact ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
      ((hK_joint.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)).clm_apply
        (𝓕 u).continuous)).aestronglyMeasurable
  · rw [Circle.norm_smul, one_smul, ← mul_assoc]
    exact ((friedrichsSlice a p.2 (p.1, ζ)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hCs p.2 p.1 ζ) (norm_nonneg _))
  · exact (Real.continuous_fourierChar.comp (continuous_const.inner continuous_fst)).smul
      ((hK_joint.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)).clm_apply
        continuous_const)

private theorem sliceOp_eq_conv {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : IsUniformSymbol 1 1 0 a) (η : CoordinateSpace n)
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    sliceOp a η u x =
      ∫ z : CoordinateSpace n,
        𝓕⁻ (friedrichsWeightSchwartz n η) z •
          a (x - z, η)
            (SchwartzMap.fourierMultiplierCLM V (friedrichsWeightSchwartz n η) u (x - z)) := by
  obtain ⟨ha_sm, ha_bd⟩ := isUniformSymbol_iff.1 ha
  obtain ⟨Ca, hCa0, hCa⟩ := ha_bd [] []
  have hCa' (y : CoordinateSpace n) : ‖a (y, η)‖ ≤ Ca * (1 + ‖η‖ ^ 2) ^ (1 / 2 : ℝ) := by
    simpa [mixedDeriv_nil_nil] using hCa y η
  set M_η : ℝ := Ca * (1 + ‖η‖ ^ 2) ^ (1 / 2 : ℝ)
  have hM_η0 : 0 ≤ M_η := by positivity
  set c : ℝ := (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ)
  have hpos : 0 < 1 + ‖η‖ ^ 2 := one_add_norm_sq_pos_op η
  have hc : 0 < c := by positivity
  set u_η := SchwartzMap.fourierMultiplierCLM V (friedrichsWeightSchwartz n η) u
  let F : CoordinateSpace n → CoordinateSpace n → W := fun ζ w ↦
    (((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 8) : ℝ) : ℂ) •
      (𝐞 ⟪η, c • w⟫ • friedrichsKernel n w) •
        a (x - c • w, η) (𝐞 ⟪ζ, x - c • w⟫ • (friedrichsWeight n η ζ : ℂ) • 𝓕 u ζ)
  have hpt (ζ : CoordinateSpace n) :
      𝐞 ⟪ζ, x⟫ • friedrichsSlice a η (x, ζ) (𝓕 u ζ) = ∫ w : CoordinateSpace n, F ζ w := by
    have hint_w : Integrable (fun w : CoordinateSpace n ↦
        (𝐞 ⟪c • (η - ζ), w⟫ • friedrichsKernel n w) • a (x - c • w, η)) volume := by
      have hcont_w : Continuous fun w : CoordinateSpace n ↦
          (𝐞 ⟪c • (η - ζ), w⟫ • friedrichsKernel n w) • a (x - c • w, η) :=
        ((Real.continuous_fourierChar.comp (continuous_const.inner continuous_id)).smul
          (friedrichsKernel n).continuous).smul
          (ha_sm.continuous.comp ((continuous_const.sub (continuous_id.const_smul c)).prodMk
            continuous_const))
      exact ((friedrichsKernel n).integrable.norm.mul_const M_η).mono' hcont_w.aestronglyMeasurable
        (.of_forall fun w ↦ by
          rw [norm_smul, Circle.norm_smul]
          exact mul_le_mul_of_nonneg_left (hCa' _) (norm_nonneg _))
    rw [friedrichsSlice_def, smul_apply, ContinuousLinearMap.integral_apply hint_w (𝓕 u ζ),
      ← integral_smul, Circle.smul_def, ← integral_smul]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only [F]
    have hφ_even : friedrichsMollifier n (c • (η - ζ)) = friedrichsMollifier n (c • (ζ - η)) := by
      rw [← friedrichsMollifier_neg n (c • (ζ - η)), ← smul_neg, neg_sub]
    have hpow_split : (1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 4) =
        (1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 8) * (1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 8) := by
      rw [← Real.rpow_add hpos]; congr 1; ring
    have hphase : (𝐞 ⟪ζ, x⟫ : ℂ) * (𝐞 ⟪c • (η - ζ), w⟫ : ℂ) =
        (𝐞 ⟪η, c • w⟫ : ℂ) * (𝐞 ⟪ζ, x - c • w⟫ : ℂ) := by
      rw [← Circle.coe_mul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 2
      rw [inner_smul_left, inner_sub_left, inner_sub_right, inner_smul_right, inner_smul_right]
      simp only [conj_trivial]
      ring
    simp only [smul_apply, map_smul, Circle.smul_def, smul_eq_mul, ← Complex.coe_smul, smul_smul]
    congr 1
    rw [hφ_even, hpow_split, friedrichsWeight_def]
    push_cast
    linear_combination ((((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 8) : ℝ) : ℂ) *
      ((((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 8) : ℝ) : ℂ) *
        ((friedrichsMollifier n (c • (ζ - η)) : ℝ) : ℂ)) * friedrichsKernel n w) * hphase
  have hF_int : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hF_cont : Continuous (Function.uncurry F) := by
      have h1 : Continuous fun p : CoordinateSpace n × CoordinateSpace n ↦
          𝐞 ⟪η, c • p.2⟫ • friedrichsKernel n p.2 :=
        (Real.continuous_fourierChar.comp
          (continuous_const.inner (continuous_snd.const_smul c))).smul
          ((friedrichsKernel n).continuous.comp continuous_snd)
      have h2 : Continuous fun p : CoordinateSpace n × CoordinateSpace n ↦
          a (x - c • p.2, η) :=
        ha_sm.continuous.comp ((continuous_const.sub (continuous_snd.const_smul c)).prodMk
          continuous_const)
      have h3 : Continuous fun p : CoordinateSpace n × CoordinateSpace n ↦
          𝐞 ⟪p.1, x - c • p.2⟫ • (friedrichsWeight n η p.1 : ℂ) • 𝓕 u p.1 :=
        (Real.continuous_fourierChar.comp
          (continuous_fst.inner (continuous_const.sub (continuous_snd.const_smul c)))).smul
          (((Complex.ofRealCLM.continuous.comp (contDiff_friedrichsWeight n η).continuous).comp
            continuous_fst).smul ((𝓕 u).continuous.comp continuous_fst))
      exact continuous_const.smul (h1.smul (h2.clm_apply h3))
    set M_q : ℝ := SchwartzMap.seminorm ℝ 0 0 (friedrichsWeightSchwartz n η)
    have hdom : Integrable (fun p : CoordinateSpace n × CoordinateSpace n ↦
        ((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 8) * M_η * M_q * ‖𝓕 u p.1‖) *
          ‖friedrichsKernel n p.2‖) (volume.prod volume) :=
      ((𝓕 u).integrable.norm.const_mul _).mul_prod (friedrichsKernel n).integrable.norm
    refine hdom.mono' hF_cont.aestronglyMeasurable (.of_forall fun ⟨ζ, w⟩ ↦ ?_)
    dsimp only [Function.uncurry, F]
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Circle.norm_smul]
    have hq_le : ‖(friedrichsWeight n η ζ : ℂ)‖ ≤ M_q := by
      simpa [friedrichsWeightSchwartz_apply] using
        (friedrichsWeightSchwartz n η).norm_le_seminorm ℝ ζ
    have ha_app : ‖a (x - c • w, η) (𝐞 ⟪ζ, x - c • w⟫ • (friedrichsWeight n η ζ : ℂ) • 𝓕 u ζ)‖ ≤
        M_η * (M_q * ‖𝓕 u ζ‖) := by
      refine ((a (x - c • w, η)).le_opNorm _).trans ?_
      rw [Circle.norm_smul, norm_smul]
      have h1 := hCa' (x - c • w)
      gcongr
    have hker0 : 0 ≤ ‖friedrichsKernel n w‖ := norm_nonneg _
    have hpow0 : 0 ≤ (1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 8) := by positivity
    calc (1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 8) * (‖friedrichsKernel n w‖ *
            ‖a (x - c • w, η) (𝐞 ⟪ζ, x - c • w⟫ • (friedrichsWeight n η ζ : ℂ) • 𝓕 u ζ)‖)
        ≤ (1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 8) * (‖friedrichsKernel n w‖ * (M_η * (M_q * ‖𝓕 u ζ‖))) := by
          gcongr
      _ = (1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 8) * M_η * M_q * ‖𝓕 u ζ‖ * ‖friedrichsKernel n w‖ := by ring
  have hstep1 : sliceOp a η u x =
      ∫ w : CoordinateSpace n,
        (((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 8) : ℝ) : ℂ) •
          (𝐞 ⟪η, c • w⟫ • friedrichsKernel n w) • a (x - c • w, η) (u_η (x - c • w)) := by
    rw [sliceOp, integral_congr_ae (.of_forall hpt), integral_integral_swap hF_int]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only [F]
    rw [integral_smul, integral_smul]
    have hint_ζ : Integrable (fun ζ : CoordinateSpace n ↦
        𝐞 ⟪ζ, x - c • w⟫ • (friedrichsWeight n η ζ : ℂ) • 𝓕 u ζ) volume := by
      set M_q : ℝ := SchwartzMap.seminorm ℝ 0 0 (friedrichsWeightSchwartz n η)
      have hcont_ζ : Continuous fun ζ : CoordinateSpace n ↦
          𝐞 ⟪ζ, x - c • w⟫ • (friedrichsWeight n η ζ : ℂ) • 𝓕 u ζ :=
        (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
          ((Complex.ofRealCLM.continuous.comp (contDiff_friedrichsWeight n η).continuous).smul
            (𝓕 u).continuous)
      exact ((𝓕 u).integrable.norm.const_mul M_q).mono' hcont_ζ.aestronglyMeasurable
        (.of_forall fun ζ ↦ by
          rw [Circle.norm_smul, norm_smul]
          have hq : ‖(friedrichsWeight n η ζ : ℂ)‖ ≤ M_q := by
            simpa [friedrichsWeightSchwartz_apply] using
              (friedrichsWeightSchwartz n η).norm_le_seminorm ℝ ζ
          exact mul_le_mul_of_nonneg_right hq (norm_nonneg _))
    rw [(a (x - c • w, η)).integral_comp_comm hint_ζ,
      ← fourierMultiplierCLM_friedrichsWeight_eq_integral η u (x - c • w)]
  rw [hstep1]
  let g : CoordinateSpace n → W := fun z ↦
    𝓕⁻ (friedrichsWeightSchwartz n η) z • a (x - z, η) (u_η (x - z))
  have hcov := MeasureTheory.Measure.integral_comp_smul_of_nonneg
    (μ := (volume : Measure (CoordinateSpace n))) g c (hR := hc.le)
  have hcn_pos : 0 < c ^ Module.finrank ℝ (CoordinateSpace n) := pow_pos hc _
  have hcn_eq : c ^ Module.finrank ℝ (CoordinateSpace n) = (1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 4) := by
    rw [finrank_euclideanSpace_fin, ← Real.rpow_natCast c n, ← Real.rpow_mul hpos.le]
    congr 1; ring
  have hsm := congrArg (c ^ Module.finrank ℝ (CoordinateSpace n) • ·) hcov
  rw [smul_smul, mul_inv_cancel₀ hcn_pos.ne', one_smul] at hsm
  rw [← hsm, ← integral_smul]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  dsimp only [g]
  rw [hcn_eq, fourierInv_friedrichsWeightSchwartz n η (c • w)]
  have hcw : (1 + ‖η‖ ^ 2) ^ (1 / 4 : ℝ) • (c • w) = w := by
    rw [smul_smul, ← Real.rpow_add hpos]; norm_num
  simp only [hcw, ← Complex.coe_smul, Circle.smul_def, smul_eq_mul, smul_smul]
  congr 1
  have hexp : (((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 4) : ℝ) : ℂ) *
      (((1 + ‖η‖ ^ 2) ^ ((n : ℝ) / 8) : ℝ) : ℂ) =
      (((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 8) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hpos]
    congr 2; ring
  calc (((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 8) : ℝ) : ℂ) *
        ((𝐞 ⟪η, c • w⟫ : ℂ) * friedrichsKernel n w)
      = ((((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 4) : ℝ) : ℂ) *
          (((1 + ‖η‖ ^ 2) ^ ((n : ℝ) / 8) : ℝ) : ℂ)) *
        ((𝐞 ⟪η, c • w⟫ : ℂ) * friedrichsKernel n w) := by rw [hexp]
    _ = (((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 4) : ℝ) : ℂ) *
        ((𝐞 ⟪η, c • w⟫ : ℂ) *
          ((((1 + ‖η‖ ^ 2) ^ ((n : ℝ) / 8) : ℝ) : ℂ) * friedrichsKernel n w)) := by ring

private theorem integral_inner_sliceOp_eq {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] V}
    (ha : IsUniformSymbol 1 1 0 a) (η : CoordinateSpace n)
    (u : 𝓢(CoordinateSpace n, V)) :
    ∫ x : CoordinateSpace n, ⟪sliceOp a η u x, u x⟫_ℂ =
      ∫ y : CoordinateSpace n,
        ⟪a (y, η) (SchwartzMap.fourierMultiplierCLM V (friedrichsWeightSchwartz n η) u y),
          SchwartzMap.fourierMultiplierCLM V (friedrichsWeightSchwartz n η) u y⟫_ℂ := by
  obtain ⟨ha_sm, ha_bd⟩ := isUniformSymbol_iff.1 ha
  obtain ⟨Ca, hCa0, hCa⟩ := ha_bd [] []
  have hCa' (y : CoordinateSpace n) : ‖a (y, η)‖ ≤ Ca * (1 + ‖η‖ ^ 2) ^ (1 / 2 : ℝ) := by
    simpa [mixedDeriv_nil_nil] using hCa y η
  set M_η : ℝ := Ca * (1 + ‖η‖ ^ 2) ^ (1 / 2 : ℝ)
  have hM_η0 : 0 ≤ M_η := by positivity
  set σ : 𝓢(CoordinateSpace n, ℂ) := friedrichsWeightSchwartz n η
  set u_η : 𝓢(CoordinateSpace n, V) := SchwartzMap.fourierMultiplierCLM V σ u
  set M_u : ℝ := SchwartzMap.seminorm ℝ 0 0 u
  set M_uη : ℝ := SchwartzMap.seminorm ℝ 0 0 u_η
  have hstep1 (x : CoordinateSpace n) :
      ⟪sliceOp a η u x, u x⟫_ℂ =
        ∫ z : CoordinateSpace n, ⟪𝓕⁻ σ z • a (x - z, η) (u_η (x - z)), u x⟫_ℂ := by
    rw [sliceOp_eq_conv ha η u x]
    have hint_z : Integrable (fun z : CoordinateSpace n ↦
        𝓕⁻ σ z • a (x - z, η) (u_η (x - z))) volume := by
      have hcont_z : Continuous fun z : CoordinateSpace n ↦
          𝓕⁻ σ z • a (x - z, η) (u_η (x - z)) :=
        (𝓕⁻ σ).continuous.smul
          ((ha_sm.continuous.comp ((continuous_const.sub continuous_id).prodMk
            continuous_const)).clm_apply (u_η.continuous.comp (continuous_const.sub continuous_id)))
      exact ((𝓕⁻ σ).integrable.norm.mul_const (M_η * M_uη)).mono' hcont_z.aestronglyMeasurable
        (.of_forall fun z ↦ by
          rw [norm_smul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          refine ((a (x - z, η)).le_opNorm _).trans ?_
          exact mul_le_mul (hCa' _) (u_η.norm_le_seminorm ℝ _) (norm_nonneg _) hM_η0)
    exact (integral_inner_left hint_z (u x)).symm
  rw [integral_congr_ae (.of_forall hstep1)]
  have hswap1 : Integrable (Function.uncurry fun x z : CoordinateSpace n ↦
      ⟪𝓕⁻ σ z • a (x - z, η) (u_η (x - z)), u x⟫_ℂ) (volume.prod volume) := by
    have hcont : Continuous (Function.uncurry fun x z : CoordinateSpace n ↦
        ⟪𝓕⁻ σ z • a (x - z, η) (u_η (x - z)), u x⟫_ℂ) :=
      (((𝓕⁻ σ).continuous.comp continuous_snd).smul
        ((ha_sm.continuous.comp ((continuous_fst.sub continuous_snd).prodMk
          continuous_const)).clm_apply
          (u_η.continuous.comp (continuous_fst.sub continuous_snd)))).inner
        (u.continuous.comp continuous_fst)
    have hdom : Integrable (fun p : CoordinateSpace n × CoordinateSpace n ↦
        (M_η * M_uη * ‖u p.1‖) * ‖𝓕⁻ σ p.2‖) (volume.prod volume) :=
      (u.integrable.norm.const_mul (M_η * M_uη)).mul_prod (𝓕⁻ σ).integrable.norm
    refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun ⟨x, z⟩ ↦ ?_)
    dsimp only [Function.uncurry]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_smul]
    have ha_le : ‖a (x - z, η) (u_η (x - z))‖ ≤ M_η * M_uη :=
      ((a (x - z, η)).le_opNorm _).trans
        (mul_le_mul (hCa' _) (u_η.norm_le_seminorm ℝ _) (norm_nonneg _) hM_η0)
    have h1 : ‖𝓕⁻ σ z‖ * ‖a (x - z, η) (u_η (x - z))‖ * ‖u x‖ ≤
        ‖𝓕⁻ σ z‖ * (M_η * M_uη) * ‖u x‖ := by gcongr
    linarith
  rw [integral_integral_swap hswap1]
  have hshift (z : CoordinateSpace n) :
      ∫ x : CoordinateSpace n, ⟪𝓕⁻ σ z • a (x - z, η) (u_η (x - z)), u x⟫_ℂ =
        ∫ y : CoordinateSpace n, ⟪a (y, η) (u_η y), 𝓕⁻ σ (-z) • u (y + z)⟫_ℂ := by
    rw [← MeasureTheory.integral_add_right_eq_self _ z]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [add_sub_cancel_right, inner_smul_left, conj_fourierInv_friedrichsWeightSchwartz n η z,
      ← inner_smul_right]
  rw [integral_congr_ae (.of_forall hshift)]
  have hswap2 : Integrable (Function.uncurry fun z y : CoordinateSpace n ↦
      ⟪a (y, η) (u_η y), 𝓕⁻ σ (-z) • u (y + z)⟫_ℂ) (volume.prod volume) := by
    have hcont : Continuous (Function.uncurry fun z y : CoordinateSpace n ↦
        ⟪a (y, η) (u_η y), 𝓕⁻ σ (-z) • u (y + z)⟫_ℂ) :=
      ((ha_sm.continuous.comp (continuous_snd.prodMk continuous_const)).clm_apply
        (u_η.continuous.comp continuous_snd)).inner
        (((𝓕⁻ σ).continuous.comp continuous_fst.neg).smul
          (u.continuous.comp (continuous_snd.add continuous_fst)))
    have hdom : Integrable (fun p : CoordinateSpace n × CoordinateSpace n ↦
        ‖𝓕⁻ σ (-p.1)‖ * (M_η * M_u * ‖u_η p.2‖)) (volume.prod volume) :=
      (𝓕⁻ σ).integrable.norm.comp_neg.mul_prod (u_η.integrable.norm.const_mul (M_η * M_u))
    refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun ⟨z, y⟩ ↦ ?_)
    dsimp only [Function.uncurry]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_smul]
    have ha_le : ‖a (y, η) (u_η y)‖ ≤ M_η * ‖u_η y‖ :=
      ((a (y, η)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hCa' y) (norm_nonneg _))
    have hu_le : ‖u (y + z)‖ ≤ M_u := u.norm_le_seminorm ℝ (y + z)
    have h1 : ‖a (y, η) (u_η y)‖ * (‖𝓕⁻ σ (-z)‖ * ‖u (y + z)‖) ≤
        (M_η * ‖u_η y‖) * (‖𝓕⁻ σ (-z)‖ * M_u) := by gcongr
    linarith
  rw [integral_integral_swap hswap2]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  have hint_z : Integrable (fun z : CoordinateSpace n ↦ 𝓕⁻ σ (-z) • u (y + z)) volume := by
    have hcont_z : Continuous fun z : CoordinateSpace n ↦ 𝓕⁻ σ (-z) • u (y + z) :=
      ((𝓕⁻ σ).continuous.comp continuous_neg).smul
        (u.continuous.comp (continuous_const.add continuous_id))
    exact ((𝓕⁻ σ).integrable.norm.comp_neg.mul_const M_u).mono' hcont_z.aestronglyMeasurable
      (.of_forall fun z ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (u.norm_le_seminorm ℝ _) (norm_nonneg _))
  rw [integral_inner (𝕜 := ℂ) hint_z]
  congr 1
  rw [← MeasureTheory.integral_sub_right_eq_self _ y]
  have hconv : ∫ x' : CoordinateSpace n, 𝓕⁻ σ (-(x' - y)) • u (y + (x' - y)) =
      ∫ x' : CoordinateSpace n, 𝓕⁻ σ (y - x') • u x' :=
    integral_congr_ae (.of_forall fun x' ↦ by dsimp only; rw [neg_sub, add_sub_cancel])
  rw [hconv, ← SchwartzMap.fourierMultiplierCLM_apply_eq_integral σ u y]

/-- **Exact positivity of the quantized Friedrichs symmetrization operator**: for any globally
nonnegative `a ∈ S¹_{1,0}(ℝⁿ; 𝓛(V, V))`, the quadratic form `Re ∫ ⟪Op(p_F) u, u⟫` is nonnegative
and integrable for every Schwartz function `u`. -/
theorem re_integral_inner_quantize_friedrichs_nonneg {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] V}
    (ha : IsUniformSymbol 1 1 0 a)
    (hnn : ∀ x ζ : CoordinateSpace n, ∀ v : V, 0 ≤ (⟪a (x, ζ) v, v⟫_ℂ).re)
    (u : 𝓢(CoordinateSpace n, V)) :
    Integrable (fun x : CoordinateSpace n ↦
      ⟪quantizeSchwartzValue (fun p ↦ friedrichsSymbol a (p.1, (2 * π)⁻¹ • p.2)) u x, u x⟫_ℂ)
        volume ∧
    0 ≤ (∫ x : CoordinateSpace n,
      ⟪quantizeSchwartzValue (fun p ↦ friedrichsSymbol a (p.1, (2 * π)⁻¹ • p.2)) u x,
        u x⟫_ℂ).re := by
  obtain ⟨Cs, hCs0, hCs⟩ := exists_norm_friedrichsSlice_le ha
  obtain ⟨ha_sm, ha_bd⟩ := isUniformSymbol_iff.1 ha
  obtain ⟨Ca, hCa0, hCa⟩ := ha_bd [] []
  have hCa' (y η : CoordinateSpace n) : ‖a (y, η)‖ ≤ Ca * (1 + ‖η‖ ^ 2) ^ (1 / 2 : ℝ) := by
    simpa [mixedDeriv_nil_nil] using hCa y η
  let S_dom : Set (CoordinateSpace n × CoordinateSpace n) :=
    {p | ‖p.2 - p.1‖ ≤ (1 / 4 : ℝ) * (1 + ‖p.1‖ ^ 2) ^ (1 / 4 : ℝ)}
  have hS_meas : MeasurableSet S_dom :=
    (isClosed_le (continuous_snd.sub continuous_fst).norm
      (continuous_const.mul ((continuous_const.add ((continuous_norm.comp continuous_fst).pow 2))
        |>.rpow_const fun p ↦ Or.inl (one_add_norm_sq_pos_op p.1).ne'))).measurableSet
  let M_dom : CoordinateSpace n × CoordinateSpace n → ℝ :=
    S_dom.indicator (fun p ↦ Cs * (1 + ‖p.1‖ ^ 2) ^ (1 / 2 : ℝ) * ‖𝓕 u p.1‖)
  have hM_nonneg (p : CoordinateSpace n × CoordinateSpace n) : 0 ≤ M_dom p :=
    Set.indicator_nonneg (fun _ _ ↦ by positivity) _
  have hM_meas : AEStronglyMeasurable M_dom (volume.prod volume) :=
    ((continuous_const.mul ((continuous_const.add ((continuous_norm.comp continuous_fst).pow 2))
      |>.rpow_const fun p ↦ Or.inl (one_add_norm_sq_pos_op p.1).ne')).mul
      ((𝓕 u).continuous.norm.comp continuous_fst)).aestronglyMeasurable.indicator hS_meas
  have hM_slice (ζ : CoordinateSpace n) :
      (fun η : CoordinateSpace n ↦ M_dom (ζ, η)) =
        (Metric.closedBall ζ ((1 / 4 : ℝ) * (1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ))).indicator
          (fun _ ↦ Cs * (1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖𝓕 u ζ‖) := by
    ext η
    by_cases h : η ∈ Metric.closedBall ζ ((1 / 4 : ℝ) * (1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ))
    · have hS : (ζ, η) ∈ S_dom := by simpa [S_dom, Metric.mem_closedBall, dist_eq_norm] using h
      dsimp only [M_dom]
      rw [Set.indicator_of_mem hS, Set.indicator_of_mem h]
    · have hS : (ζ, η) ∉ S_dom := by simpa [S_dom, Metric.mem_closedBall, dist_eq_norm] using h
      dsimp only [M_dom]
      rw [Set.indicator_of_notMem hS, Set.indicator_of_notMem h]
  have hM_int : Integrable M_dom (volume.prod volume) := by
    rw [integrable_prod_iff hM_meas]
    refine ⟨.of_forall fun ζ ↦ ?_, ?_⟩
    · rw [hM_slice ζ, integrable_indicator_iff measurableSet_closedBall]
      exact integrableOn_const (hs := measure_closedBall_lt_top.ne)
    · have hnorm_int : (fun ζ : CoordinateSpace n ↦ ∫ η, ‖M_dom (ζ, η)‖) =
          fun ζ ↦ ((1 / 4 : ℝ) ^ n * volume.real (Metric.ball (0 : CoordinateSpace n) 1) * Cs) *
            ((1 + ‖(1 : ℝ) • ζ‖ ^ 2) ^ (((n : ℝ) / 2 + 1) / 2) * ‖𝓕 u ζ‖) := by
        ext ζ
        have hpos : 0 < 1 + ‖ζ‖ ^ 2 := one_add_norm_sq_pos_op ζ
        have hnonneg : (fun η ↦ ‖M_dom (ζ, η)‖) = fun η ↦ M_dom (ζ, η) :=
          funext fun η ↦ Real.norm_of_nonneg (hM_nonneg (ζ, η))
        rw [hnonneg, hM_slice ζ, integral_indicator measurableSet_closedBall, setIntegral_const,
          smul_eq_mul, Measure.addHaar_real_closedBall volume ζ (by positivity),
          finrank_euclideanSpace_fin, mul_pow,
          ← Real.rpow_natCast ((1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ)) n, ← Real.rpow_mul hpos.le,
          one_smul]
        have hexp : (1 + ‖ζ‖ ^ 2) ^ ((1 / 4 : ℝ) * (n : ℝ)) * (1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ) =
            (1 + ‖ζ‖ ^ 2) ^ (((n : ℝ) / 2 + 1) / 2) := by
          rw [← Real.rpow_add hpos]; congr 1; ring
        rw [← hexp]; ring
      rw [hnorm_int]
      exact ((𝓕 u).integrable_one_add_norm_smul_sq_rpow_mul_norm 1 ((n : ℝ) / 2 + 1)).const_mul _
  let G : CoordinateSpace n → ℝ := fun η ↦ ∫ ζ : CoordinateSpace n, M_dom (ζ, η)
  have hG_int : Integrable G volume := hM_int.integral_prod_right
  have hK_joint := continuous_friedrichsSlice_joint ha
  have hslice_dom (x ζ η : CoordinateSpace n) :
      ‖𝐞 ⟪ζ, x⟫ • friedrichsSlice a η (x, ζ) (𝓕 u ζ)‖ ≤ M_dom (ζ, η) := by
    rw [Circle.norm_smul]
    dsimp only [M_dom]
    by_cases h : (ζ, η) ∈ S_dom
    · rw [Set.indicator_of_mem h]
      exact ((friedrichsSlice a η (x, ζ)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hCs η x ζ) (norm_nonneg _))
    · have hlt : (1 / 4 : ℝ) * (1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ) < ‖η - ζ‖ := by
        simpa [S_dom] using h
      rw [Set.indicator_of_notMem h, friedrichsSlice_eq_zero_of_lt_norm a hlt,
        zero_apply, norm_zero]
  have hquant_eq (x : CoordinateSpace n) :
      quantizeSchwartzValue (fun p ↦ friedrichsSymbol a (p.1, (2 * π)⁻¹ • p.2)) u x =
        ∫ η : CoordinateSpace n, sliceOp a η u x := by
    rw [quantizeSchwartzValue_def]
    have hpt (ζ : CoordinateSpace n) :
        𝐞 ⟪ζ, x⟫ • friedrichsSymbol a (x, (2 * π)⁻¹ • (2 * π) • ζ) (𝓕 u ζ) =
          ∫ η : CoordinateSpace n, 𝐞 ⟪ζ, x⟫ • friedrichsSlice a η (x, ζ) (𝓕 u ζ) := by
      rw [inv_smul_smul₀ Real.two_pi_pos.ne', friedrichsSymbol_def]
      have hint_η : Integrable (fun η : CoordinateSpace n ↦ friedrichsSlice a η (x, ζ)) volume := by
        have hcont_η : Continuous fun η : CoordinateSpace n ↦ friedrichsSlice a η (x, ζ) :=
          hK_joint.comp (continuous_const.prodMk continuous_id)
        have hdom_η : Integrable ((Metric.closedBall ζ
            ((1 / 4 : ℝ) * (1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ))).indicator
            (fun _ ↦ Cs * (1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ))) volume :=
          (integrable_indicator_iff measurableSet_closedBall).2
            (integrableOn_const (hs := measure_closedBall_lt_top.ne))
        refine hdom_η.mono' hcont_η.aestronglyMeasurable (.of_forall fun η ↦ ?_)
        by_cases h : η ∈ Metric.closedBall ζ ((1 / 4 : ℝ) * (1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ))
        · rw [Set.indicator_of_mem h]; exact hCs η x ζ
        · have hlt : (1 / 4 : ℝ) * (1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ) < ‖η - ζ‖ := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using h
          rw [Set.indicator_of_notMem h, friedrichsSlice_eq_zero_of_lt_norm a hlt, norm_zero]
      rw [ContinuousLinearMap.integral_apply hint_η (𝓕 u ζ)]
      simp_rw [Circle.smul_def]
      rw [← integral_smul]
    rw [integral_congr_ae (.of_forall hpt)]
    have hjoint_ζη : Integrable (Function.uncurry fun ζ η : CoordinateSpace n ↦
        𝐞 ⟪ζ, x⟫ • friedrichsSlice a η (x, ζ) (𝓕 u ζ)) (volume.prod volume) := by
      have hcont : Continuous (Function.uncurry fun ζ η : CoordinateSpace n ↦
          𝐞 ⟪ζ, x⟫ • friedrichsSlice a η (x, ζ) (𝓕 u ζ)) :=
        (Real.continuous_fourierChar.comp (continuous_fst.inner continuous_const)).smul
          ((hK_joint.comp ((continuous_const.prodMk continuous_fst).prodMk
            continuous_snd)).clm_apply ((𝓕 u).continuous.comp continuous_fst))
      exact hM_int.mono' hcont.aestronglyMeasurable (.of_forall fun ⟨ζ, η⟩ ↦ hslice_dom x ζ η)
    exact integral_integral_swap hjoint_ζη
  have hsliceOp_cont : Continuous fun p : CoordinateSpace n × CoordinateSpace n ↦
      sliceOp a p.2 u p.1 :=
    continuous_sliceOp_joint ha u
  have hsliceOp_norm (x η : CoordinateSpace n) : ‖sliceOp a η u x‖ ≤ G η := by
    change ‖∫ ζ : CoordinateSpace n, 𝐞 ⟪ζ, x⟫ • friedrichsSlice a η (x, ζ) (𝓕 u ζ)‖ ≤ G η
    refine (norm_integral_le_integral_norm _).trans ?_
    have hint_Mζ : Integrable (fun ζ : CoordinateSpace n ↦ M_dom (ζ, η)) volume := by
      have hcont_dom : Integrable (fun ζ : CoordinateSpace n ↦
          Cs * ((1 + ‖(1 : ℝ) • ζ‖ ^ 2) ^ ((1 : ℝ) / 2) * ‖𝓕 u ζ‖)) volume :=
        ((𝓕 u).integrable_one_add_norm_smul_sq_rpow_mul_norm 1 1).const_mul Cs
      have hMζ_eq : (fun ζ : CoordinateSpace n ↦ M_dom (ζ, η)) =
          {ζ : CoordinateSpace n | ‖η - ζ‖ ≤ (1 / 4 : ℝ) * (1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ)}.indicator
            (fun ζ ↦ Cs * (1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖𝓕 u ζ‖) := by
        ext ζ
        by_cases h : ‖η - ζ‖ ≤ (1 / 4 : ℝ) * (1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ)
        · dsimp only [M_dom]; rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
        · dsimp only [M_dom]; rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
      have hmeas_Mζ : AEStronglyMeasurable (fun ζ : CoordinateSpace n ↦ M_dom (ζ, η)) volume := by
        rw [hMζ_eq]
        exact ((continuous_const.mul ((continuous_const.add (continuous_norm.pow 2)).rpow_const
          fun ζ ↦ Or.inl (one_add_norm_sq_pos_op ζ).ne')).mul
          (𝓕 u).continuous.norm).aestronglyMeasurable.indicator
          (isClosed_le (continuous_const.sub continuous_id).norm
            (continuous_const.mul ((continuous_const.add (continuous_norm.pow 2)).rpow_const
              fun ζ ↦ Or.inl (one_add_norm_sq_pos_op ζ).ne'))).measurableSet
      refine hcont_dom.mono' hmeas_Mζ (.of_forall fun ζ ↦ ?_)
      rw [Real.norm_of_nonneg (hM_nonneg (ζ, η)), one_smul, ← mul_assoc]
      exact Set.indicator_le_self' (fun _ _ ↦ by positivity) _
    exact integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hint_Mζ
      (.of_forall fun ζ ↦ hslice_dom x ζ η)
  have hinner_eq (x : CoordinateSpace n) :
      ⟪quantizeSchwartzValue (fun p ↦ friedrichsSymbol a (p.1, (2 * π)⁻¹ • p.2)) u x, u x⟫_ℂ =
        ∫ η : CoordinateSpace n, ⟪sliceOp a η u x, u x⟫_ℂ := by
    rw [hquant_eq x]
    have hint_η : Integrable (fun η : CoordinateSpace n ↦ sliceOp a η u x) volume :=
      hG_int.mono' (hsliceOp_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (.of_forall fun η ↦ hsliceOp_norm x η)
    exact (integral_inner_left hint_η (u x)).symm
  have hjoint_xη : Integrable (Function.uncurry fun x η : CoordinateSpace n ↦
      ⟪sliceOp a η u x, u x⟫_ℂ) (volume.prod volume) := by
    have hcont : Continuous (Function.uncurry fun x η : CoordinateSpace n ↦
        ⟪sliceOp a η u x, u x⟫_ℂ) :=
      hsliceOp_cont.inner (u.continuous.comp continuous_fst)
    refine (u.integrable.norm.mul_prod hG_int).mono' hcont.aestronglyMeasurable
      (.of_forall fun ⟨x, η⟩ ↦ ?_)
    dsimp only [Function.uncurry]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hsliceOp_norm x η) (norm_nonneg _)
  have hint_outer : Integrable (fun x : CoordinateSpace n ↦
      ⟪quantizeSchwartzValue (fun p ↦ friedrichsSymbol a (p.1, (2 * π)⁻¹ • p.2)) u x,
        u x⟫_ℂ) volume := by
    rw [show (fun x ↦ ⟪quantizeSchwartzValue (fun p ↦
          friedrichsSymbol a (p.1, (2 * π)⁻¹ • p.2)) u x, u x⟫_ℂ) =
        fun x ↦ ∫ η, ⟪sliceOp a η u x, u x⟫_ℂ from funext hinner_eq]
    exact hjoint_xη.integral_prod_left
  refine ⟨hint_outer, ?_⟩
  have hint_rhs : Integrable (fun η : CoordinateSpace n ↦
      ∫ x : CoordinateSpace n, ⟪sliceOp a η u x, u x⟫_ℂ) volume :=
    hjoint_xη.integral_prod_right
  rw [integral_congr_ae (.of_forall hinner_eq), integral_integral_swap hjoint_xη,
    show (∫ η, ∫ x, ⟪sliceOp a η u x, u x⟫_ℂ).re =
      RCLike.re (∫ η, ∫ x, ⟪sliceOp a η u x, u x⟫_ℂ) from rfl,
    ← integral_re hint_rhs]
  refine integral_nonneg fun η ↦ ?_
  dsimp only
  rw [integral_inner_sliceOp_eq ha η u]
  set u_η : 𝓢(CoordinateSpace n, V) :=
    SchwartzMap.fourierMultiplierCLM V (friedrichsWeightSchwartz n η) u
  have hint_y : Integrable (fun y : CoordinateSpace n ↦ ⟪a (y, η) (u_η y), u_η y⟫_ℂ) volume := by
    have hcont_y : Continuous fun y : CoordinateSpace n ↦ ⟪a (y, η) (u_η y), u_η y⟫_ℂ :=
      ((ha_sm.continuous.comp (continuous_id.prodMk continuous_const)).clm_apply
        u_η.continuous).inner u_η.continuous
    set M_uη : ℝ := SchwartzMap.seminorm ℝ 0 0 u_η
    exact (u_η.integrable.norm.const_mul (Ca * (1 + ‖η‖ ^ 2) ^ (1 / 2 : ℝ) * M_uη)).mono'
      hcont_y.aestronglyMeasurable (.of_forall fun y ↦ by
        refine (norm_inner_le_norm _ _).trans ?_
        have h1 : ‖a (y, η) (u_η y)‖ ≤ Ca * (1 + ‖η‖ ^ 2) ^ (1 / 2 : ℝ) * ‖u_η y‖ :=
          ((a (y, η)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hCa' y η) (norm_nonneg _))
        have h2 : ‖u_η y‖ ≤ M_uη := u_η.norm_le_seminorm ℝ y
        have h3 : ‖a (y, η) (u_η y)‖ * ‖u_η y‖ ≤
            (Ca * (1 + ‖η‖ ^ 2) ^ (1 / 2 : ℝ) * ‖u_η y‖) * M_uη := by gcongr
        linarith)
  rw [← integral_re hint_y]
  exact integral_nonneg fun y ↦ hnn y η (u_η y)

end FriedrichsPositivity

section MainTheorem

variable {n : ℕ}

private theorem exists_iteratedFDeriv_le_of_hasCompactSupport {χ : CoordinateSpace n → ℝ}
    (hχ_sm : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ) (m₀ : ℝ) (i : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ : CoordinateSpace n,
      ‖iteratedFDeriv ℝ i χ ξ‖ ≤ M * (1 + ‖ξ‖ ^ 2) ^ ((m₀ - (i : ℝ)) / 2) := by
  let g : CoordinateSpace n → ℝ := fun ξ ↦
    ‖iteratedFDeriv ℝ i χ ξ‖ * (1 + ‖ξ‖ ^ 2) ^ (-((m₀ - (i : ℝ)) / 2))
  have hg_cont : Continuous g :=
    (hχ_sm.continuous_iteratedFDeriv (by simp)).norm.mul
      ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ ↦
        Or.inl (one_add_norm_sq_pos_op ξ).ne')
  obtain ⟨B, hB⟩ := hχ_cs.exists_bound_of_continuousOn hg_cont.continuousOn
  refine ⟨max B 0, le_max_right B 0, fun ξ ↦ ?_⟩
  by_cases hξ : ξ ∈ tsupport χ
  · have hpos : 0 < 1 + ‖ξ‖ ^ 2 := one_add_norm_sq_pos_op ξ
    have hg_le : g ξ ≤ max B 0 :=
      (le_abs_self (g ξ)).trans ((Real.norm_eq_abs _ ▸ hB ξ hξ).trans (le_max_left B 0))
    have hmul : (1 + ‖ξ‖ ^ 2) ^ (-((m₀ - (i : ℝ)) / 2)) *
        (1 + ‖ξ‖ ^ 2) ^ ((m₀ - (i : ℝ)) / 2) = 1 := by
      rw [← Real.rpow_add hpos]; simp
    calc ‖iteratedFDeriv ℝ i χ ξ‖
        = g ξ * (1 + ‖ξ‖ ^ 2) ^ ((m₀ - (i : ℝ)) / 2) := by
          dsimp only [g]; rw [mul_assoc, hmul, mul_one]
      _ ≤ max B 0 * (1 + ‖ξ‖ ^ 2) ^ ((m₀ - (i : ℝ)) / 2) :=
          mul_le_mul_of_nonneg_right hg_le (by positivity)
  · have hnot : ξ ∉ Function.support (iteratedFDeriv ℝ i χ) := fun hmem ↦
      hξ (tsupport_iteratedFDeriv_subset i (subset_tsupport _ hmem))
    rw [Function.notMem_support.1 hnot, norm_zero]
    positivity

/-- Pure-proof under standard Lean axioms of the Lax–Nirenberg / Hörmander sharp Gårding
inequality for uniform
first-order systems `P ∈ S¹_{\mathrm{unif}}(ℝⁿ; 𝓛(V, V))`. -/
theorem laxNirenberg_matrix_sharpGarding_aux
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (P : Symbol n V V 1) (hP : P.IsUniform) {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hnn : ∀ x ξ : CoordinateSpace n, R₀ ≤ ‖ξ‖ → ∀ v : V,
      0 ≤ (⟪P.coefficient (x, ξ) v, v⟫_ℂ).re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      -(C * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2) ≤
        (∫ x, ⟪quantizeSchwartzValue P.coefficient u x, u x⟫_ℂ).re := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  have hP_sym : IsUniformSymbol 1 1 0 P.coefficient := Symbol.isUniform_iff_isUniformSymbol.1 hP
  let b : ContDiffBump (0 : CoordinateSpace n) :=
    ⟨R₀ + 1 / 2, R₀ + 1, by linarith, by linarith⟩
  let P_low : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] V :=
    fun p ↦ b p.2 • P.coefficient p
  let P_high : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] V :=
    fun p ↦ P.coefficient p - P_low p
  have hPlow_010 : IsUniformSymbol 0 1 0 P_low := by
    simpa using isUniformSymbol_freq_smul b.contDiff
      (exists_iteratedFDeriv_le_of_hasCompactSupport b.contDiff b.hasCompactSupport (-1 : ℝ)) hP_sym
  have hPlow_000 : IsUniformSymbol 0 0 0 P_low := hPlow_010.mono le_rfl (by norm_num) le_rfl
  have hPlow_110 : IsUniformSymbol 1 1 0 P_low := hPlow_010.mono (by norm_num) le_rfl le_rfl
  have hPhigh_110 : IsUniformSymbol 1 1 0 P_high := hP_sym.sub hPlow_110
  have hPhigh_nn (x ξ : CoordinateSpace n) (v : V) : 0 ≤ (⟪P_high (x, ξ) v, v⟫_ℂ).re := by
    have hact : P_high (x, ξ) v = (1 - b ξ) • P.coefficient (x, ξ) v := by
      change P.coefficient (x, ξ) v - b ξ • P.coefficient (x, ξ) v = _
      rw [sub_smul, one_smul]
    rw [hact, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    by_cases hξ : R₀ ≤ ‖ξ‖
    · exact mul_nonneg (sub_nonneg.2 b.le_one) (hnn x ξ hξ v)
    · have hmem : ξ ∈ Metric.closedBall (0 : CoordinateSpace n) b.rIn := by
        rw [Metric.mem_closedBall, dist_zero_right]
        dsimp only [b]; linarith [not_le.1 hξ]
      rw [b.one_of_mem_closedBall hmem, sub_self, zero_mul]
  let a_ζ : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] V :=
    fun p ↦ P_high (p.1, (2 * π) • p.2)
  have ha_ζ : IsUniformSymbol 1 1 0 a_ζ :=
    isUniformSymbol_comp_snd_const_smul hPhigh_110 Real.two_pi_pos.ne'
  have ha_ζ_nn (x ζ : CoordinateSpace n) (v : V) : 0 ≤ (⟪a_ζ (x, ζ) v, v⟫_ℂ).re :=
    hPhigh_nn x ((2 * π) • ζ) v
  let p_F : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] V :=
    fun p ↦ friedrichsSymbol a_ζ (p.1, (2 * π)⁻¹ • p.2)
  have hdiff_ζ : IsUniformSymbol 0 0 0 (fun p ↦ friedrichsSymbol a_ζ p - a_ζ p) :=
    isUniformSymbol_friedrichsSymbol_sub ha_ζ
  have hdiff_ξ : IsUniformSymbol 0 0 0 (fun p ↦ p_F p - P_high p) := by
    have heq : (fun p : CoordinateSpace n × CoordinateSpace n ↦ p_F p - P_high p) =
        fun p ↦ (fun q ↦ friedrichsSymbol a_ζ q - a_ζ q) (p.1, (2 * π)⁻¹ • p.2) := by
      ext1 ⟨x, ξ⟩
      simp only [p_F, a_ζ, smul_inv_smul₀ Real.two_pi_pos.ne']
    rw [heq]
    exact isUniformSymbol_comp_snd_const_smul hdiff_ζ (inv_ne_zero Real.two_pi_pos.ne')
  let r : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] V := fun p ↦ P.coefficient p - p_F p
  have hr : IsUniformSymbol 0 0 0 r := by
    have heq : r = fun p ↦ P_low p - (p_F p - P_high p) := by
      ext1 p; dsimp only [r, P_high]; abel
    rw [heq]
    exact hPlow_000.sub hdiff_ξ
  obtain ⟨hr_sm, hr_bd⟩ := isUniformSymbol_iff.1 hr
  obtain ⟨hP_sm, hP_bd⟩ := isUniformSymbol_iff.1 hP_sym
  obtain ⟨Cr, hCr0, hCr⟩ := hr_bd [] []
  obtain ⟨CP, hCP0, hCP⟩ := hP_bd [] []
  obtain ⟨C, hC0, hC⟩ := exists_abs_re_integral_inner_quantize_S00_le hr
  refine ⟨C, hC0, fun u ↦ ?_⟩
  obtain ⟨hint_r, hbd_r⟩ := hC u
  obtain ⟨hint_F, hpos_F⟩ := re_integral_inner_quantize_friedrichs_nonneg ha_ζ ha_ζ_nn u
  have hpF_cont : Continuous p_F := by
    have heq : p_F = fun p ↦ P.coefficient p - r p := by ext1 p; dsimp only [r]; abel
    rw [heq]
    exact hP_sm.continuous.sub hr_sm.continuous
  have hq_split (x : CoordinateSpace n) :
      quantizeSchwartzValue P.coefficient u x =
        quantizeSchwartzValue r u x + quantizeSchwartzValue p_F u x := by
    have hsum : P.coefficient = r + p_F := by ext1 p; dsimp only [Pi.add_apply, r]; abel
    rw [hsum]
    refine quantizeSchwartzValue_add_left (m := 0) (C' := CP + Cr) (m' := 1)
      (hr_sm.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (fun ξ ↦ by simpa [mixedDeriv_nil_nil] using hCr x ξ)
      (hpF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (fun ξ ↦ ?_) u
    have h1 : (1 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) :=
      Real.one_le_rpow (by nlinarith [sq_nonneg ‖ξ‖]) (by norm_num)
    have hpF_eq : p_F (x, ξ) = P.coefficient (x, ξ) - r (x, ξ) := by dsimp only [r]; abel
    rw [hpF_eq]
    have hPξ : ‖P.coefficient (x, ξ)‖ ≤ CP * (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) := by
      simpa [mixedDeriv_nil_nil] using hCP x ξ
    have hrξ : ‖r (x, ξ)‖ ≤ Cr := by simpa [mixedDeriv_nil_nil] using hCr x ξ
    calc ‖P.coefficient (x, ξ) - r (x, ξ)‖
        ≤ ‖P.coefficient (x, ξ)‖ + ‖r (x, ξ)‖ := norm_sub_le _ _
      _ ≤ CP * (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) + Cr * 1 := by linarith
      _ ≤ CP * (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) + Cr * (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) := by gcongr
      _ = (CP + Cr) * (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) := by ring
  have hint_eq : ∫ x : CoordinateSpace n, ⟪quantizeSchwartzValue P.coefficient u x, u x⟫_ℂ =
      (∫ x : CoordinateSpace n, ⟪quantizeSchwartzValue r u x, u x⟫_ℂ) +
        ∫ x : CoordinateSpace n, ⟪quantizeSchwartzValue p_F u x, u x⟫_ℂ := by
    rw [← integral_add hint_r hint_F]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [hq_split x, inner_add_left]
  rw [hint_eq, Complex.add_re]
  linarith [(neg_le_abs _).trans hbd_r, hpos_F]

end MainTheorem

end TauCeti.Symbol
