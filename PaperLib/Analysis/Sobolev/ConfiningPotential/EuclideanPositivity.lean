module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Analysis.Sobolev.W1p.Density

import PaperLib.Analysis.Sobolev.ConfiningPotential.Basic
import PaperLib.Analysis.Sobolev.Stampacchia.Clamp
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Analysis.PDE.Regularity.Harnack
import TauCeti.Analysis.PDE.Regularity.Inhomogeneous
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Euclidean Positivity and Gauge Transformation for Weak Schrödinger Supersolutions

Develops the scalar compression nonlinearities, bounded exponential and product calculus on
`W^{1,2}(Ω)`, local integrability of `q⁺ u` under `q⁺ ∈ Lʳ_loc` (`r > 1`, `2 r > dim_ℝ E`), and
the Euclidean gauge transformation combined with Stampacchia's `L^∞` estimate and Moser's weak
Harnack inequality to obtain local essential positive lower bounds on balls in `ℝ^N` (`N ≥ 1`).

## Main declarations

* `TauCeti.W1p.integrableOn_posPart_mul_value_ball`: local integrability of `q⁺ u` on `B(0, R)`
  for `u ∈ W^{1,2}(E)` and `q⁺ ∈ Lʳ(B(0, R))` with `r > 1` and `2 r > dim_ℝ E`.
* `TauCeti.W1p.exists_pos_ae_le_value_ball_of_local_weakSupersolution_euclid`: local essential
  positive lower bound on every ball `B(0, rad)` in `ℝ^N` (`N ≥ 1`) for a nonnegative nonzero
  `u ∈ W^{1,2}(ℝ^N)` satisfying local weak supersolution inequalities `-Δu + q_loc⁺ u ≥ 0` on
  balls with `q_loc⁺ ∈ Lʳ` (`r > 1`, `2 r > N`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti

open ConfinedH1 (ae_of_restrict_top ae_restrict_top_of_ae restrict_top_eq)

/-! ### Scalar nonlinearities and bounded-product calculus on `W^{1,2}` -/

section ScalarNonlinearities

/-- `C¹` exponential compression `1 - exp (-t)` on `[0, ∞)` and `t` on `(-∞, 0]`. -/
private def expCompress (t : ℝ) : ℝ := if 0 ≤ t then 1 - Real.exp (-t) else t

/-- Derivative of `expCompress`: `exp (-t)` on `[0, ∞)` and `1` on `(-∞, 0]`. -/
private def expCompressDeriv (t : ℝ) : ℝ := if 0 ≤ t then Real.exp (-t) else 1

private theorem hasDerivAt_expCompress (t : ℝ) :
    HasDerivAt expCompress (expCompressDeriv t) t := by
  have hpos (x : ℝ) : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-x)) x := by
    simpa [Pi.sub_def] using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x).neg.exp
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine ((hasDerivAt_id t).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Iio_mem_nhds ht] with s hs; simp [expCompress, not_le.2 hs]
    · simp [expCompressDeriv, not_le.2 ht]
  · have hleft : HasDerivWithinAt expCompress 1 (Set.Iic 0) 0 := by
      refine (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr
        (fun s hs ↦ ?_) (by simp [expCompress])
      rcases eq_or_lt_of_le hs with rfl | hlt <;> simp [expCompress, not_le.2, *]
    have hright : HasDerivWithinAt expCompress 1 (Set.Ici 0) 0 :=
      (by simpa using (hpos 0).hasDerivWithinAt :
        HasDerivWithinAt (fun s : ℝ ↦ 1 - Real.exp (-s)) 1 (Set.Ici 0) 0).congr
        (fun s hs ↦ by simp [expCompress, Set.mem_Ici.1 hs]) (by simp [expCompress])
    have hU := hleft.union hright
    rw [Set.Iic_union_Ici] at hU
    simpa [expCompressDeriv] using hU.hasDerivAt Filter.univ_mem
  · refine ((hpos t).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds ht] with s hs; simp [expCompress, le_of_lt hs]
    · simp [expCompressDeriv, le_of_lt ht]

private theorem contDiff_expCompress : ContDiff ℝ 1 expCompress := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_expCompress t).differentiableAt, ?_⟩
  rw [show deriv expCompress = expCompressDeriv from
    funext fun t ↦ (hasDerivAt_expCompress t).deriv]
  refine (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-max t 0)).congr fun t ↦ ?_
  by_cases ht : 0 ≤ t
  · simp [expCompressDeriv, ht]
  · simp [expCompressDeriv, ht, max_eq_right (le_of_not_ge ht)]

private theorem deriv_expCompress_eq (t : ℝ) : deriv expCompress t = expCompressDeriv t :=
  (hasDerivAt_expCompress t).deriv

private theorem nnnorm_deriv_expCompress_le (t : ℝ) : ‖deriv expCompress t‖₊ ≤ 1 := by
  rw [deriv_expCompress_eq, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs]
  by_cases ht : 0 ≤ t
  · simp [expCompressDeriv, ht, abs_of_pos (Real.exp_pos _),
      Real.exp_le_one_iff.2 (neg_nonpos.2 ht)]
  · simp [expCompressDeriv, ht]

private theorem expCompress_bounds {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ expCompress t ∧ expCompress t ≤ 1 ∧ expCompress t ≤ t ∧
      t * expCompressDeriv t ≤ expCompress t ∧ 0 < expCompressDeriv t ∧
      expCompressDeriv t ≤ 1 := by
  simp only [expCompress, expCompressDeriv, ite_eq_left ht]
  have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 ht)
  have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have h2 : (t + 1) * Real.exp (-t) ≤ 1 := by
    calc (t + 1) * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  exact ⟨by linarith, by linarith [Real.exp_pos (-t)], by linarith, by linarith,
    Real.exp_pos _, he1⟩

/-- `C¹` function `exp (-t) - 1` on `[0, ∞)` and `-t` on `(-∞, 0]`. -/
private def dFSubOne (t : ℝ) : ℝ := if 0 ≤ t then Real.exp (-t) - 1 else -t

private theorem hasDerivAt_dFSubOne (t : ℝ) :
    HasDerivAt dFSubOne (-expCompressDeriv t) t := by
  have hpos (x : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) - 1) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_id x).neg.exp.sub_const 1
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine ((hasDerivAt_id t).neg.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Iio_mem_nhds ht] with s hs; simp [dFSubOne, not_le.2 hs]
    · simp [expCompressDeriv, not_le.2 ht]
  · have hleft : HasDerivWithinAt dFSubOne (-1) (Set.Iic 0) 0 := by
      refine (hasDerivAt_id (0 : ℝ)).neg.hasDerivWithinAt.congr
        (fun s hs ↦ ?_) (by simp [dFSubOne])
      rcases eq_or_lt_of_le hs with rfl | hlt <;> simp [dFSubOne, not_le.2, *]
    have hright : HasDerivWithinAt dFSubOne (-1) (Set.Ici 0) 0 :=
      (by simpa using (hpos 0).hasDerivWithinAt :
        HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-s) - 1) (-1) (Set.Ici 0) 0).congr
        (fun s hs ↦ by simp [dFSubOne, Set.mem_Ici.1 hs]) (by simp [dFSubOne])
    have hU := hleft.union hright
    rw [Set.Iic_union_Ici] at hU
    simpa [expCompressDeriv] using hU.hasDerivAt Filter.univ_mem
  · refine ((hpos t).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds ht] with s hs; simp [dFSubOne, le_of_lt hs]
    · simp [expCompressDeriv, le_of_lt ht]

private theorem contDiff_dFSubOne : ContDiff ℝ 1 dFSubOne := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_dFSubOne t).differentiableAt, ?_⟩
  rw [show deriv dFSubOne = fun t ↦ -expCompressDeriv t from
    funext fun t ↦ (hasDerivAt_dFSubOne t).deriv]
  refine (by fun_prop : Continuous fun t : ℝ ↦ -Real.exp (-max t 0)).congr fun t ↦ ?_
  by_cases ht : 0 ≤ t
  · simp [expCompressDeriv, ht]
  · simp [expCompressDeriv, ht, max_eq_right (le_of_not_ge ht)]

private theorem nnnorm_deriv_dFSubOne_le (t : ℝ) : ‖deriv dFSubOne t‖₊ ≤ 1 := by
  rw [(hasDerivAt_dFSubOne t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one,
    Real.norm_eq_abs, abs_neg, ← Real.norm_eq_abs, ← coe_nnNorm, ← deriv_expCompress_eq]
  exact nnnorm_deriv_expCompress_le t

private theorem dFSubOne_add_one_eq {t : ℝ} (ht : 0 ≤ t) :
    dFSubOne t + 1 = expCompressDeriv t := by simp [dFSubOne, expCompressDeriv, ht]

/-- Odd smooth cutoff equal to the identity on `[-M - 1, M + 1]` and in `[-M - 2, M + 2]`. -/
private def smoothClampId (M t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, (1 - Real.smoothTransition (|s| - (M + 1)))

private theorem smoothClampId_deriv_cont (M : ℝ) :
    Continuous (fun s : ℝ ↦ 1 - Real.smoothTransition (|s| - (M + 1))) := by fun_prop

private theorem hasDerivAt_smoothClampId (M t : ℝ) :
    HasDerivAt (smoothClampId M) (1 - Real.smoothTransition (|t| - (M + 1))) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((smoothClampId_deriv_cont M).intervalIntegrable _ _)
    ((smoothClampId_deriv_cont M).stronglyMeasurableAtFilter _ _)
    (smoothClampId_deriv_cont M).continuousAt

private theorem contDiff_smoothClampId (M : ℝ) : ContDiff ℝ 1 (smoothClampId M) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_smoothClampId M t).differentiableAt, ?_⟩
  simpa [funext fun t ↦ (hasDerivAt_smoothClampId M t).deriv] using smoothClampId_deriv_cont M

private theorem smoothClampId_eq_self {M t : ℝ} (ht : |t| ≤ M + 1) : smoothClampId M t = t := by
  have hcongr : smoothClampId M t = ∫ _s in (0 : ℝ)..t, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have habs : |s| ≤ |t| := by
      rcases le_total 0 t with ht0 | ht0
      · rw [Set.uIcc_of_le ht0] at hs
        rw [abs_of_nonneg hs.1, abs_of_nonneg ht0]; exact hs.2
      · rw [Set.uIcc_of_ge ht0] at hs
        rw [abs_of_nonpos hs.2, abs_of_nonpos ht0]; linarith [hs.1]
    simp [Real.smoothTransition.zero_of_nonpos (by linarith : |s| - (M + 1) ≤ 0)]
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]

private theorem abs_smoothClampId_le {M : ℝ} (hM : 0 ≤ M) (t : ℝ) :
    |smoothClampId M t| ≤ M + 2 := by
  have hnn : ∀ x ≥ 0, 0 ≤ smoothClampId M x ∧ smoothClampId M x ≤ M + 2 := fun x hx ↦ by
    refine ⟨intervalIntegral.integral_nonneg hx fun s _ ↦
      sub_nonneg.2 (Real.smoothTransition.le_one _), ?_⟩
    have hle : ∀ y, 0 ≤ y → y ≤ M + 2 → smoothClampId M y ≤ M + 2 :=
      fun y hy0 hy2 ↦ by
      calc smoothClampId M y ≤ ∫ _s in (0 : ℝ)..y, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hy0
              ((smoothClampId_deriv_cont M).intervalIntegrable _ _) intervalIntegrable_const
              fun s _ ↦ by linarith [Real.smoothTransition.nonneg (|s| - (M + 1))]
        _ = y := by simp
        _ ≤ M + 2 := hy2
    rcases le_total x (M + 2) with hx2 | hx2
    · exact hle x hx hx2
    · have hsplit : smoothClampId M x = smoothClampId M (M + 2) := by
        rw [smoothClampId, ← intervalIntegral.integral_add_adjacent_intervals
          ((smoothClampId_deriv_cont M).intervalIntegrable 0 (M + 2))
          ((smoothClampId_deriv_cont M).intervalIntegrable (M + 2) x)]
        have hzero : ∫ s in (M + 2)..x, (1 - Real.smoothTransition (|s| - (M + 1))) = 0 := by
          rw [intervalIntegral.integral_congr fun s hs ↦ ?_, intervalIntegral.integral_zero]
          rw [Set.uIcc_of_le hx2] at hs
          simp [Real.smoothTransition.one_of_one_le
            (by rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.1] : 1 ≤ |s| - (M + 1))]
        rw [hzero, add_zero]; rfl
      rw [hsplit]; exact hle (M + 2) (by linarith) le_rfl
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg (hnn t ht).1]; exact (hnn t ht).2
  · have hodd : smoothClampId M (-t) = -smoothClampId M t := by
      have h1 := intervalIntegral.integral_comp_neg
        (f := fun s : ℝ ↦ 1 - Real.smoothTransition (|s| - (M + 1))) (a := 0) (b := -t)
      simp only [neg_zero, neg_neg, abs_neg] at h1
      rw [smoothClampId, smoothClampId, ← intervalIntegral.integral_symm, h1]
    have hb := hnn (-t) (neg_nonneg.2 ht); rw [hodd] at hb
    rw [abs_of_nonpos (by linarith [hb.1])]; exact hb.2

private theorem abs_deriv_smoothClampId_le (M t : ℝ) : |deriv (smoothClampId M) t| ≤ 1 := by
  rw [(hasDerivAt_smoothClampId M t).deriv,
    abs_of_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _))]
  linarith [Real.smoothTransition.nonneg (|t| - (M + 1))]

/-- Clamped smooth composition `F ∘ smoothClampId M`. -/
private def clampComp (F : ℝ → ℝ) (M t : ℝ) : ℝ := F (smoothClampId M t)

private theorem contDiff_clampComp {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (M : ℝ) :
    ContDiff ℝ 1 (clampComp F M) := hF.comp (contDiff_smoothClampId M)

private theorem clampComp_eq_of_abs_le {F : ℝ → ℝ} {M t : ℝ} (ht : |t| ≤ M + 1) :
    clampComp F M t = F t := by simp [clampComp, smoothClampId_eq_self ht]

private theorem deriv_clampComp_eq_of_abs_le {F : ℝ → ℝ} {M t : ℝ}
    (ht : |t| ≤ M) : deriv (clampComp F M) t = deriv F t := by
  have heq : clampComp F M =ᶠ[𝓝 t] F := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
      (show |t| < M + 1 by linarith)] with s hs
    exact clampComp_eq_of_abs_le (le_of_lt hs)
  exact heq.deriv_eq

private theorem nnnorm_deriv_clampComp_le {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {M L : ℝ}
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hbound : ∀ s, |s| ≤ M + 2 → |deriv F s| ≤ L) (t : ℝ) :
    ‖deriv (clampComp F M) t‖₊ ≤ L.toNNReal := by
  have hd : HasDerivAt (clampComp F M)
      (deriv F (smoothClampId M t) * deriv (smoothClampId M) t) t :=
    HasDerivAt.comp t ((hF.differentiable one_ne_zero _).hasDerivAt)
      ((contDiff_smoothClampId M).differentiable one_ne_zero t).hasDerivAt
  rw [hd.deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hL, Real.norm_eq_abs,
    abs_mul]
  exact (mul_le_mul (hbound _ (abs_smoothClampId_le hM t)) (abs_deriv_smoothClampId_le M t)
    (abs_nonneg _) hL).trans_eq (mul_one L)

end ScalarNonlinearities

/-! ### Bounded exponentials and products in `W^{1,2}(Ω)` on finite-measure domains -/

section BoundedCalculus

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E}

/-- For bounded `w ∈ W^{1,2}(Ω)` on finite-measure `Ω`, `exp (α w) ∈ W^{1,2}(Ω)`. -/
private theorem exists_w1pBoundedExp [IsFiniteMeasure (mu.restrict Omega)] (α : ℝ)
    {M : ℝ} (hM : 0 ≤ M) (w : W1p mu Omega 2)
    (hw : ∀ᵐ x ∂mu.restrict Omega, |W1p.value w x| ≤ M) :
    ∃ e : W1p mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, W1p.value e x = Real.exp (α * W1p.value w x)) ∧
      (∀ᵐ x ∂mu.restrict Omega,
        W1p.gradient e x = (α * Real.exp (α * W1p.value w x)) • W1p.gradient w x) := by
  let F : ℝ → ℝ := fun s ↦ Real.exp (α * s) - 1
  have hF : ContDiff ℝ 1 F :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).sub contDiff_const
  have hdF (s : ℝ) : deriv F s = α * Real.exp (α * s) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ α * t) α s := by
      simpa using (hasDerivAt_id s).const_mul α
    simpa [F, mul_comm] using (h1.exp.sub_const 1).deriv
  have hbound : ∀ s, |s| ≤ M + 2 → |deriv F s| ≤ |α| * Real.exp (|α| * (M + 2)) :=
    fun s hs ↦ by
    rw [hdF, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg α)
    exact (le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs (abs_nonneg α))
  have h0 : clampComp F M 0 = 0 := by
    rw [clampComp_eq_of_abs_le (by rw [abs_zero]; linarith)]; simp [F]
  have hcF := contDiff_clampComp hF M
  have hndF := nnnorm_deriv_clampComp_le hF hM (by positivity) hbound
  let g := W1p.contDiffComp ENNReal.ofNat_ne_top hcF hndF h0 w
  refine ⟨g + W1p.const 1, ?_, ?_⟩
  · filter_upwards [W1p.value_add_const_ae g 1,
      W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top hcF hndF h0 w, hw] with x h1 h2 hwx
    rw [h1, h2, clampComp_eq_of_abs_le (by linarith)]; simp [F]
  · rw [W1p.gradient_add_const]
    filter_upwards [W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top hcF hndF h0 w, hw]
      with x h1 hwx
    rw [h1, deriv_clampComp_eq_of_abs_le hwx, hdF]

/-- Bounded product via polarization: if `|f|, |g| ≤ K` a.e. on `Ω`, then `f g ∈ W^{1,2}(Ω)`
with weak Leibniz rule `∇(f g) = f ∇g + g ∇f`. -/
private theorem exists_w1pBoundedMul {K : ℝ} (hK : 0 ≤ K) {f g : W1p mu Omega 2}
    (hf : ∀ᵐ x ∂mu.restrict Omega, |W1p.value f x| ≤ K)
    (hg : ∀ᵐ x ∂mu.restrict Omega, |W1p.value g x| ≤ K) :
    ∃ p : W1p mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, W1p.value p x = W1p.value f x * W1p.value g x) ∧
      (∀ᵐ x ∂mu.restrict Omega, W1p.gradient p x =
        W1p.value f x • W1p.gradient g x + W1p.value g x • W1p.gradient f x) := by
  let S : ℝ → ℝ := fun s ↦ s ^ 2
  have hS : ContDiff ℝ 1 S := contDiff_id.pow 2
  have hdS (s : ℝ) : deriv S s = 2 * s := by simp [S]
  have hbound : ∀ s, |s| ≤ 2 * K + 2 → |deriv S s| ≤ 2 * (2 * K + 2) := fun s hs ↦ by
    rw [hdS, abs_mul, abs_of_pos two_pos]; linarith
  have h0 : clampComp S (2 * K) 0 = 0 := by
    rw [clampComp_eq_of_abs_le (by rw [abs_zero]; linarith)]; simp [S]
  have hcS := contDiff_clampComp hS (2 * K)
  have hndS := nnnorm_deriv_clampComp_le hS (by linarith) (by linarith) hbound
  let sq : W1p mu Omega 2 → W1p mu Omega 2 := W1p.contDiffComp ENNReal.ofNat_ne_top hcS hndS h0
  let prod : W1p mu Omega 2 := (2 : ℝ)⁻¹ • (sq (f + g) - sq f - sq g)
  have hadd_b : ∀ᵐ x ∂mu.restrict Omega, |W1p.value (f + g) x| ≤ 2 * K := by
    filter_upwards [W1p.value_add_ae f g, hf, hg] with x hadd hfx hgx
    rw [hadd, Pi.add_apply]; exact (abs_add_le _ _).trans (by linarith)
  refine ⟨prod, ?_, ?_⟩
  · filter_upwards [W1p.value_smul_ae (2 : ℝ)⁻¹ (sq (f + g) - sq f - sq g),
      W1p.value_sub_ae (sq (f + g) - sq f) (sq g), W1p.value_sub_ae (sq (f + g)) (sq f),
      W1p.value_add_ae f g,
      W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top hcS hndS h0 (f + g),
      W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top hcS hndS h0 f,
      W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top hcS hndS h0 g,
      hf, hg, hadd_b] with x hs hsub1 hsub2 hadd hfgv hfv hgv hfx hgx hfgx
    change W1p.value ((2 : ℝ)⁻¹ • (sq (f + g) - sq f - sq g)) x = _
    rw [hs, Pi.smul_apply, smul_eq_mul, hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, hfgv, hfv, hgv,
      clampComp_eq_of_abs_le (by linarith : |W1p.value (f + g) x| ≤ 2 * K + 1),
      clampComp_eq_of_abs_le (by linarith : |W1p.value f x| ≤ 2 * K + 1),
      clampComp_eq_of_abs_le (by linarith : |W1p.value g x| ≤ 2 * K + 1), hadd, Pi.add_apply]
    dsimp only [S]; ring
  · have hgrad_lin : W1p.gradient prod = (2 : ℝ)⁻¹ •
        (W1p.gradient (sq (f + g)) - W1p.gradient (sq f) - W1p.gradient (sq g)) := by
      simp only [prod, ← W1p.gradientL_apply, map_smul, map_sub]
    filter_upwards [Lp.coeFn_smul (2 : ℝ)⁻¹
        (W1p.gradient (sq (f + g)) - W1p.gradient (sq f) - W1p.gradient (sq g)),
      Lp.coeFn_sub (W1p.gradient (sq (f + g)) - W1p.gradient (sq f)) (W1p.gradient (sq g)),
      Lp.coeFn_sub (W1p.gradient (sq (f + g))) (W1p.gradient (sq f)),
      W1p.value_add_ae f g, Lp.coeFn_add (W1p.gradient f) (W1p.gradient g),
      W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top hcS hndS h0 (f + g),
      W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top hcS hndS h0 f,
      W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top hcS hndS h0 g,
      hf, hg, hadd_b] with x hs hsub1 hsub2 haddv haddg hfgG hfG hgG hfx hgx hfgx
    rw [hgrad_lin, hs, Pi.smul_apply, hsub1, Pi.sub_apply, hsub2, Pi.sub_apply]
    change (2 : ℝ)⁻¹ • (W1p.gradient (sq (f + g)) x - W1p.gradient (sq f) x -
      W1p.gradient (sq g) x) = _
    rw [hfgG, hfG, hgG, deriv_clampComp_eq_of_abs_le hfgx,
      deriv_clampComp_eq_of_abs_le (by linarith : |W1p.value f x| ≤ 2 * K),
      deriv_clampComp_eq_of_abs_le (by linarith : |W1p.value g x| ≤ 2 * K),
      hdS, hdS, hdS, W1p.gradient_add, haddg, Pi.add_apply, haddv, Pi.add_apply]
    module

/-- On `B(0, R)`, `q⁺ u` is integrable when `u ∈ W^{1,2}(E)` and `q⁺ ∈ Lʳ(B(0, R))` with
`r > 1` and `2 r > dim_ℝ E`. -/
theorem W1p.integrableOn_posPart_mul_value_ball [Nontrivial E] {r_exp : ℝ≥0}
    (hr1 : 1 < r_exp) (hrE : (finrank ℝ E : ℝ) < 2 * r_exp) {q : E → ℝ} {R : ℝ}
    (hq : MemLp (fun x ↦ max (q x) 0) r_exp (mu.restrict (ball 0 R))) (u : W1p mu ⊤ 2) :
    Integrable (fun x ↦ max (q x) 0 * W1p.value u x) (mu.restrict (ball 0 R)) := by
  have hr1R : (1 : ℝ) < r_exp := by exact_mod_cast hr1
  have hrpos : (0 : ℝ) < r_exp := zero_lt_one.trans hr1R
  set sR : ℝ := (r_exp : ℝ) / ((r_exp : ℝ) - 1)
  have hsR_gt : 1 < sR := by rw [one_lt_div (sub_pos.2 hr1R)]; linarith
  let s : ℝ≥0 := sR.toNNReal
  have hs_coe : (s : ℝ) = sR := Real.coe_toNNReal sR (zero_lt_one.trans hsR_gt).le
  have hinv_sum : (r_exp : ℝ)⁻¹ + (s : ℝ)⁻¹ = 1 := by
    rw [hs_coe]; simp only [sR]; field_simp [hrpos.ne', (sub_pos.2 hr1R).ne']; ring
  have hmem_u : MemLp (W1p.value u) s (mu.restrict (ball 0 R)) := by
    have hV : IsCompact (closure (ball (0 : E) R)) :=
      (isCompact_closedBall (0 : E) R).of_isClosed_subset
        isClosed_closure closure_ball_subset_closedBall
    by_cases hs2 : (s : ℝ) ≤ 2
    · have : IsFiniteMeasure (mu.restrict (ball (0 : E) R)) :=
        isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
      exact ((Lp.memLp (W1p.value u)).mono_measure
        (Measure.restrict_mono (subset_univ _) le_rfl)).mono_exponent (by exact_mod_cast hs2)
    · have h2s : (2 : ℝ≥0) ≤ s := by exact_mod_cast (le_of_not_ge hs2)
      have hgap : ((2 : ℝ≥0) : ℝ)⁻¹ - (s : ℝ)⁻¹ < (finrank ℝ E : ℝ)⁻¹ := by
        have hNpos_nat : 0 < finrank ℝ E := finrank_pos
        have hNpos : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 hNpos_nat
        have hsinv : (s : ℝ)⁻¹ = 1 - (r_exp : ℝ)⁻¹ := by linarith
        rw [hsinv, NNReal.coe_ofNat]
        have h1 : (r_exp : ℝ)⁻¹ < 2 / finrank ℝ E := by
          rw [inv_lt_iff_one_lt_mul₀ hrpos]
          calc (1 : ℝ) = (finrank ℝ E : ℝ) / finrank ℝ E := (div_self hNpos.ne').symm
            _ < (2 * r_exp) / finrank ℝ E := div_lt_div_of_pos_right hrE hNpos
            _ = (2 / finrank ℝ E) * r_exp := by ring
        rcases lt_or_ge (finrank ℝ E : ℝ) 2 with hlt | hge
        · have hN_lt : finrank ℝ E < 2 := by exact_mod_cast hlt
          have hN_eq : finrank ℝ E = 1 := by omega
          rw [hN_eq]; norm_num; linarith [inv_lt_one_of_one_lt₀ hr1R]
        · have h12 : (finrank ℝ E : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos hge
          have h2N : (2 : ℝ) / finrank ℝ E =
              (finrank ℝ E : ℝ)⁻¹ + (finrank ℝ E : ℝ)⁻¹ := by ring
          linarith
      have : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
      obtain ⟨C, hC⟩ := W1p.exists_eLpNorm_value_le_of_subcritical_gain (μ := mu) (Ω := ⊤)
        (q := 2) (s := s) h2s hgap hV (subset_univ _)
      exact (hC u).trans_lt (by finiteness)
  have htrip : ENNReal.HolderTriple (r_exp : ℝ≥0∞) (s : ℝ≥0∞) 1 :=
    ENNReal.HolderTriple.of_toReal (by
      simpa using (show Real.HolderTriple (r_exp : ℝ) (s : ℝ) 1 from
        ⟨by simpa using hinv_sum, hrpos, zero_lt_one.trans (by rwa [hs_coe])⟩))
  simpa [ContinuousLinearMap.mul_apply'] using
    (memLp_one_iff_integrable.1 <| (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hq hmem_u)

end BoundedCalculus

/-! ### Euclidean weak supersolutions, gauge transformation, and Moser's weak Harnack bound -/

section EuclideanPositivity

variable {N : ℕ} {mu : Measure (EuclideanSpace ℝ (Fin N))} [mu.IsAddHaarMeasure]

local instance restrict_top_isAddHaarMeasure :
    (mu.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set _)).IsAddHaarMeasure := by
  rw [restrict_top_eq]; infer_instance

/-- Extending the weak supersolution inequality from `𝓓(⊤, ℝ)` to any bounded nonnegative
`w ∈ W^{1,2}(B)` vanishing a.e. outside a compact `S ⊆ B = B(0, R)` via mollification. -/
private theorem supersolution_ball_of_compact_support [Nonempty (Fin N)] {r_exp : ℝ≥0}
    (hr1 : 1 < r_exp) (hrN : (N : ℝ) < 2 * r_exp) {q : EuclideanSpace ℝ (Fin N) → ℝ}
    {u : W1p mu ⊤ 2} {R : ℝ} (hq : MemLp (fun x ↦ max (q x) 0) r_exp (mu.restrict (ball 0 R)))
    (hsuper : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ),
      (∀ x, 0 ≤ φ x) → (∀ x ∉ ball (0 : EuclideanSpace ℝ (Fin N)) R, φ x = 0) →
      0 ≤ (∫ x, ⟪W1p.gradient u x, ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ ∂mu) +
        ∫ x, max (q x) 0 * W1p.value u x * φ x ∂mu)
    {w : W1p mu ⟨ball 0 R, isOpen_ball⟩ 2} {S : Set (EuclideanSpace ℝ (Fin N))} {K : ℝ}
    (hK : 0 ≤ K) (hS : IsCompact S) (hSB : S ⊆ ball 0 R)
    (hsupp : ∀ᵐ x ∂mu.restrict (ball 0 R), x ∉ S → W1p.value w x = 0)
    (hwb : ∀ᵐ x ∂mu.restrict (ball 0 R), 0 ≤ W1p.value w x ∧ W1p.value w x ≤ K) :
    0 ≤ (∫ x in ball 0 R, ⟪W1p.gradient u x, W1p.gradient w x⟫_ℝ ∂mu) +
      ∫ x in ball 0 R, max (q x) 0 * W1p.value u x * W1p.value w x ∂mu := by
  let B : Opens (EuclideanSpace ℝ (Fin N)) := ⟨ball 0 R, isOpen_ball⟩
  have htop : mu.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set _) = mu :=
    restrict_top_eq mu
  have hrE : (finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) < 2 * r_exp := by
    simpa [finrank_euclideanSpace, Fintype.card_fin] using hrN
  have hqu : Integrable (fun x ↦ max (q x) 0 * W1p.value u x) (mu.restrict B) :=
    W1p.integrableOn_posPart_mul_value_ball hr1 hrE hq u
  have hw0 : w ∈ w1p0Submodule mu B 2 :=
    W1p.mem_w1p0Submodule_of_isCompact ENNReal.ofNat_ne_top hS hSB hsupp
  let wT : W1p mu ⊤ 2 := (W1p0.extendByZeroL (le_top : B ≤ ⊤) ⟨w, hw0⟩).1
  have hBtop : (B : Set (EuclideanSpace ℝ (Fin N))) ⊆
      ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set _) := subset_univ _
  have hwT_val : ∀ᵐ x ∂mu, W1p.value wT x = (B : Set _).indicator (W1p.value w) x :=
    ae_of_restrict_top <| (W1p0.value_extendByZeroL (le_top : B ≤ ⊤) ⟨w, hw0⟩) ▸
      coeFn_extendByZeroLpₗᵢ ℝ (μ := mu) B.isOpen.measurableSet.nullMeasurableSet hBtop
        (W1p.value w)
  have hwT_grad : ∀ᵐ x ∂mu, W1p.gradient wT x = (B : Set _).indicator (W1p.gradient w) x :=
    ae_of_restrict_top <| (W1p0.gradient_extendByZeroL (le_top : B ≤ ⊤) ⟨w, hw0⟩) ▸
      coeFn_extendByZeroLpₗᵢ ℝ (μ := mu) B.isOpen.measurableSet.nullMeasurableSet hBtop
        (W1p.gradient w)
  have hgrad_w_zero : ∀ᵐ x ∂mu.restrict B, x ∉ S → W1p.gradient w x = 0 := by
    have hopen : IsOpen ((B : Set _) \ S) := B.isOpen.sdiff hS.isClosed
    have hz : ∀ᵐ x ∂mu.restrict (⟨(B : Set _) \ S, hopen⟩ : Opens _),
        W1p.gradient w x = 0 :=
      W1p.gradient_ae_eq_zero_of_value_ae_eq_zero (sdiff_subset : (⟨_, hopen⟩ : Opens _) ≤ B)
        (by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset hsupp,
            ae_restrict_mem hopen.measurableSet] with x h2 hx; exact h2 hx.2)
    filter_upwards [ae_restrict_mem B.isOpen.measurableSet,
      ae_restrict_of_ae ((ae_restrict_iff' hopen.measurableSet).1 hz)] with x hxB hg hxS
    exact hg ⟨hxB, hxS⟩
  have hjet_zero : ∀ᵐ x ∂mu.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set _),
      x ∉ S → (wT : Sobolev1JetLp mu ⊤ 2) x = 0 := by
    refine ae_restrict_top_of_ae ?_
    filter_upwards [ae_of_restrict_top (W1p.value_apply_ae wT),
      ae_of_restrict_top (W1p.gradient_apply_ae wT), hwT_val, hwT_grad,
      (ae_restrict_iff' B.isOpen.measurableSet).1 hsupp,
      (ae_restrict_iff' B.isOpen.measurableSet).1 hgrad_w_zero] with x hv hg hTv hTg hvw hgw hxS
    apply WithLp.ofLp_injective 2; apply Prod.ext
    · change ((wT : Sobolev1JetLp mu ⊤ 2) x).fst = 0
      rw [← hv, hTv]; by_cases hxB : x ∈ (B : Set _)
      · rw [indicator_of_mem hxB]; exact hvw hxB hxS
      · exact indicator_of_notMem hxB _
    · change ((wT : Sobolev1JetLp mu ⊤ 2) x).snd = 0
      rw [← hg, hTg]; by_cases hxB : x ∈ (B : Set _)
      · rw [indicator_of_mem hxB]; exact hgw hxB hxS
      · exact indicator_of_notMem hxB _
  obtain ⟨δ, hδ, hδB⟩ : ∃ δ > 0, ∀ x ∈ S, ball x δ ⊆ (B : Set _) := by
    obtain ⟨δ, hδ, hthick⟩ := hS.exists_thickening_subset_open B.isOpen hSB
    exact ⟨δ, hδ, fun x hx y hy ↦
      hthick (mem_thickening_iff.2 ⟨x, hx, by simpa [dist_comm] using hy⟩)⟩
  let ρ (k : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) :=
    ⟨δ / (2 * ((k : ℝ) + 2)), δ / ((k : ℝ) + 2), by positivity,
      div_lt_div_of_pos_left hδ (by positivity) (by linarith)⟩
  have hρ_lim : Tendsto (fun k : ℕ ↦ (ρ k).rOut) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := δ)).div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have hmol_lim :
      Tendsto (fun k ↦ W1p.normedBumpL ENNReal.ofNat_ne_top (ρ k) wT) atTop (𝓝 wT) :=
    W1p.tendsto_normedBumpL ENNReal.ofNat_ne_top hρ_lim wT
  choose φseq hφseq using fun k : ℕ ↦
    W1p.normedBumpL_mem_range_of_ae_eq_zero ENNReal.ofNat_ne_top (ρ k) hS hjet_zero
  let f₀ : EuclideanSpace ℝ (Fin N) → ℝ :=
    S.indicator (fun x ↦ min (max (W1p.value w x) 0) K)
  have hf₀_eq :
      W1p.value wT =ᵐ[mu.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set _)] f₀ := by
    refine ae_restrict_top_of_ae ?_
    filter_upwards [hwT_val, (ae_restrict_iff' B.isOpen.measurableSet).1 hsupp,
      (ae_restrict_iff' B.isOpen.measurableSet).1 hwb] with x hTv hsu hbd
    by_cases hxS : x ∈ S
    · have hxB : x ∈ (B : Set _) := hSB hxS
      simp [f₀, hTv, hxB, hxS, max_eq_left (hbd hxB).1, min_eq_left (hbd hxB).2]
    · simp only [f₀, indicator_of_notMem hxS, hTv]
      by_cases hxB : x ∈ (B : Set _)
      · rw [indicator_of_mem hxB]; exact hsu hxB hxS
      · exact indicator_of_notMem hxB _
  have hf₀_mem :
      MemLp f₀ 2 (mu.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set _)) :=
    (Lp.memLp (W1p.value wT)).ae_eq hf₀_eq
  have hf₀_mem' : MemLp f₀ 2 mu := by rwa [htop] at hf₀_mem
  have hf₀_toLp : hf₀_mem.toLp f₀ = W1p.value wT :=
    Lp.ext (hf₀_mem.coeFn_toLp.trans hf₀_eq.symm)
  have hφ_props (k : ℕ) : (∀ x, 0 ≤ φseq k x ∧ φseq k x ≤ K) ∧
      ∀ x ∉ (B : Set _), φseq k x = 0 := by
    have hfact : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    have hconv : (φseq k : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[mu]
        (ρ k).normed mu ⋆[ContinuousLinearMap.lsmul ℝ ℝ, mu] f₀ := by
      have h1 : W1p.value (W1p.ofTestFunctionₗ mu ⊤ 2 (φseq k)) =
          normedBumpLp ENNReal.ofNat_ne_top (ρ k)
            (mu.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set _))
            (hf₀_mem.toLp f₀) := by rw [hφseq k, W1p.value_normedBumpL, hf₀_toLp]
      have h2 := normedBumpLp_ae_eq_convolution (p := (2 : ℝ≥0∞))
        ENNReal.ofNat_ne_top (ρ k) hf₀_mem
      rw [← h1, W1p.value_ofTestFunctionₗ] at h2
      filter_upwards [ae_of_restrict_top
        (testFunctionLp_apply_ae (mu := mu) (Omega := ⊤) 2 (φseq k)),
        ae_of_restrict_top h2] with x hx1 hx2
      rw [← hx1, hx2, htop]
    have hconv_cont :
        Continuous ((ρ k).normed mu ⋆[ContinuousLinearMap.lsmul ℝ ℝ, mu] f₀) :=
      ((ρ k).hasCompactSupport_normed.contDiff_convolution_left (n := (⊤ : ℕ∞))
        (ContinuousLinearMap.lsmul ℝ ℝ) ((ρ k).contDiff_normed (n := (⊤ : ℕ∞)))
        (hf₀_mem'.locallyIntegrable one_le_two)).continuous
    have hpt := ((φseq k).continuous.ae_eq_iff_eq mu hconv_cont).1 hconv
    have h0le (y : EuclideanSpace ℝ (Fin N)) : 0 ≤ f₀ y ∧ f₀ y ≤ K := by
      by_cases hy : y ∈ S
      · simp only [f₀, indicator_of_mem hy]
        exact ⟨le_min (le_max_right _ _) hK, min_le_right _ _⟩
      · simp only [f₀, indicator_of_notMem hy]; exact ⟨le_rfl, hK⟩
    refine ⟨fun x ↦ ?_, fun x hxB ↦ ?_⟩
    · rw [hpt, convolution_def]
      have hmeas_sub : AEStronglyMeasurable (fun t ↦ f₀ (x - t)) mu :=
        (hf₀_mem'.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.measurePreserving_neg mu).quasiMeasurePreserving).comp_quasiMeasurePreserving
          (measurePreserving_add_right mu (-x)).quasiMeasurePreserving |>.congr
          (Eventually.of_forall fun t ↦ by simp [sub_eq_add_neg])
      have hint : Integrable (fun t ↦ (ρ k).normed mu t * f₀ (x - t)) mu :=
        ((ρ k).integrable_normed.const_mul K).mono'
          ((((ρ k).contDiff_normed (n := (⊤ : ℕ∞))).continuous.aestronglyMeasurable).mul
            hmeas_sub)
          (Eventually.of_forall fun t ↦ by
            have hnn : 0 ≤ (ρ k).normed mu t := (ρ k).nonneg_normed t
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, abs_of_nonneg (h0le _).1, mul_comm K]
            exact mul_le_mul_of_nonneg_left (h0le _).2 hnn)
      refine ⟨integral_nonneg fun t ↦ mul_nonneg ((ρ k).nonneg_normed t) (h0le _).1, ?_⟩
      calc ∫ t, (ρ k).normed mu t * f₀ (x - t) ∂mu
          ≤ ∫ t, (ρ k).normed mu t * K ∂mu :=
            integral_mono hint ((ρ k).integrable_normed.mul_const K) fun t ↦
              mul_le_mul_of_nonneg_left (h0le _).2 ((ρ k).nonneg_normed t)
        _ = K := by rw [integral_mul_const, (ρ k).integral_normed, one_mul]
    · rw [hpt, convolution_def]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun t ↦ ?_)
      by_cases ht : t ∈ tsupport ((ρ k).normed mu)
      · have hnorm_t : ‖t‖ < δ := by
          have hts : tsupport ((ρ k).normed mu) ⊆ closedBall 0 (ρ k).rOut :=
            closure_minimal (by rw [(ρ k).support_normed_eq]; exact ball_subset_closedBall)
              isClosed_closedBall
          have hle : ‖t‖ ≤ (ρ k).rOut := by
            simpa [mem_closedBall, dist_zero_right] using hts ht
          exact hle.trans_lt (div_lt_self hδ (by linarith))
        have hnotS : x - t ∉ S := fun hmem ↦ hxB <| hδB (x - t) hmem (by
          rw [mem_ball, dist_eq_norm]; simpa [sub_sub_cancel] using hnorm_t)
        simp [f₀, indicator_of_notMem hnotS]
      · simp [image_eq_zero_of_notMem_tsupport ht]
  have hnonneg_seq (k : ℕ) : 0 ≤
      (∫ x, ⟪W1p.gradient u x,
        W1p.gradient (W1p.normedBumpL ENNReal.ofNat_ne_top (ρ k) wT) x⟫_ℝ ∂mu) +
      ∫ x in ball 0 R, max (q x) 0 * W1p.value u x * φseq k x ∂mu := by
    have hs := hsuper (φseq k) (fun x ↦ ((hφ_props k).1 x).1)
      (fun x hx ↦ (hφ_props k).2 x hx)
    have hg_eq :
        ∫ x, ⟪W1p.gradient u x, ∇ (φseq k : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ ∂mu =
        ∫ x, ⟪W1p.gradient u x,
          W1p.gradient (W1p.normedBumpL ENNReal.ofNat_ne_top (ρ k) wT) x⟫_ℝ ∂mu := by
      refine integral_congr_ae ?_
      filter_upwards [ae_of_restrict_top
        (gradientTestFunctionLp_apply_ae (mu := mu) (Omega := ⊤) 2 (φseq k))] with x hx
      rw [← hφseq k, W1p.gradient_ofTestFunctionₗ, hx]
    have hq_eq : ∫ x, max (q x) 0 * W1p.value u x * φseq k x ∂mu =
        ∫ x in ball 0 R, max (q x) 0 * W1p.value u x * φseq k x ∂mu := by
      rw [← setIntegral_univ, ← integral_indicator MeasurableSet.univ,
        ← integral_indicator isOpen_ball.measurableSet]
      congr 1; ext x; by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R
      · simp [hx]
      · simp [hx, (hφ_props k).2 x hx]
    linarith
  obtain ⟨ns, hns, hae_val⟩ := (tendstoInMeasure_of_tendsto_Lp
    (W1p.valueL.continuous.continuousAt.tendsto.comp hmol_lim)).exists_seq_tendsto_ae
  have hgrad_lim : Tendsto (fun k ↦ ∫ x, ⟪W1p.gradient u x,
      W1p.gradient (W1p.normedBumpL ENNReal.ofNat_ne_top (ρ (ns k)) wT) x⟫_ℝ ∂mu) atTop
      (𝓝 (∫ x in ball 0 R, ⟪W1p.gradient u x, W1p.gradient w x⟫_ℝ ∂mu)) := by
    have hT :=
      ((innerSL ℝ (W1p.gradient u)).comp W1p.gradientL).continuous.continuousAt.tendsto.comp
        (hmol_lim.comp hns.tendsto_atTop)
    have hint_top (v : W1p mu ⊤ 2) :
        ((innerSL ℝ (W1p.gradient u)).comp W1p.gradientL) v =
        ∫ x, ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ ∂mu := by
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, W1p.gradientL_apply,
        L2.inner_def]
      exact congrArg (fun ν ↦ ∫ x, ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ ∂ν) htop
    have heq_lim : ((innerSL ℝ (W1p.gradient u)).comp W1p.gradientL) wT =
        ∫ x in ball 0 R, ⟪W1p.gradient u x, W1p.gradient w x⟫_ℝ ∂mu := by
      rw [hint_top wT, ← integral_indicator isOpen_ball.measurableSet]
      refine integral_congr_ae (hwT_grad.mono fun x hx ↦ ?_)
      dsimp only; rw [hx]; by_cases hxB : x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R
      · simp [B, hxB]
      · simp [B, hxB]
    rw [heq_lim] at hT
    exact hT.congr fun k ↦ hint_top _
  have hq_lim :
      Tendsto (fun k ↦ ∫ x in ball 0 R, max (q x) 0 * W1p.value u x * φseq (ns k) x ∂mu)
      atTop (𝓝 (∫ x in ball 0 R, max (q x) 0 * W1p.value u x * W1p.value w x ∂mu)) := by
    refine tendsto_integral_of_dominated_convergence
      (bound := fun x ↦ K * ‖max (q x) 0 * W1p.value u x‖)
      (fun k ↦ hqu.aestronglyMeasurable.mul (φseq (ns k)).continuous.aestronglyMeasurable)
      (hqu.norm.const_mul K) (fun k ↦ Eventually.of_forall fun x ↦ by
        rw [norm_mul, Real.norm_of_nonneg ((hφ_props (ns k)).1 x).1, mul_comm K]
        exact mul_le_mul_of_nonneg_left ((hφ_props (ns k)).1 x).2 (norm_nonneg _)) ?_
    have hseq_ae : ∀ᵐ x ∂mu, ∀ k,
        W1p.value (W1p.normedBumpL ENNReal.ofNat_ne_top (ρ (ns k)) wT) x = φseq (ns k) x :=
      ae_all_iff.2 fun k ↦
        (W1p.value_ofTestFunctionₗ_top_ae (mu := mu) (p := 2) (φseq (ns k))).mono fun x hx ↦ by
          rw [← hφseq (ns k), hx]
    have hae_val' : ∀ᵐ x ∂mu,
        Tendsto (fun k ↦ W1p.value (W1p.normedBumpL ENNReal.ofNat_ne_top (ρ (ns k)) wT) x)
          atTop (𝓝 (W1p.value wT x)) :=
      ae_of_restrict_top
        (by simpa only [Function.comp_apply, W1p.valueL_apply] using hae_val)
    filter_upwards [ae_restrict_of_ae hae_val', ae_restrict_of_ae hseq_ae,
      ae_restrict_of_ae hwT_val, ae_restrict_mem B.isOpen.measurableSet] with x hx hse hTv hxB
    rw [hTv, indicator_of_mem (show x ∈ (B : Set _) from hxB)] at hx
    exact (tendsto_const_nhds.mul hx).congr fun k ↦ by rw [hse k]
  exact ge_of_tendsto (hgrad_lim.add hq_lim) (Eventually.of_forall fun k ↦ hnonneg_seq (ns k))

private theorem gauge_t1_grad {V : Type*} [AddCommGroup V] [Module ℝ V]
    (em dF z : ℝ) (gz gw gu : V) :
    (em * dF) • gz + z • (em • (-dF • gu) + dF • ((-em) • gw)) =
    (em * dF) • gz + (-(z * em * dF)) • gw + (-(z * em * dF)) • gu := by
  module

private theorem gauge_t2_grad {V : Type*} [AddCommGroup V] [Module ℝ V]
    (em F dF z : ℝ) (gz gw gu : V) :
    (em * F) • gz + z • (em • (dF • gu) + F • ((-em) • gw)) =
    (em * F) • gz + (-(z * em * F)) • gw + (z * em * dF) • gu := by
  module

/-- Algebraic pointwise inequality underlying the gauge transformation `v = e^{+w} F(u)` with
`-Δw = q⁺` and `e⁻ = e^{-w}`. -/
private theorem pointwise_gauge_gradient_ineq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {u F dF em z qpos : ℝ} {gu gw gz : V}
    (hF : 0 ≤ F) (hdF : 0 ≤ dF) (huF : u * dF ≤ F) (hem : 0 < em) (hz : 0 ≤ z) (hq : 0 ≤ qpos) :
    (⟪gu, (em * dF) • gz + (-(z * em * dF)) • gw + (-(z * em * dF)) • gu⟫_ℝ +
      qpos * u * (em * dF * z)) +
    (⟪gw, (em * F) • gz + (-(z * em * F)) • gw + (z * em * dF) • gu⟫_ℝ -
      qpos * (em * F * z)) ≤
    em ^ 2 * ⟪em⁻¹ • (dF • gu) + F • (em⁻¹ • gw), gz⟫_ℝ := by
  have hdiff :
      em ^ 2 * ⟪em⁻¹ • (dF • gu) + F • (em⁻¹ • gw), gz⟫_ℝ -
      ((⟪gu, (em * dF) • gz + (-(z * em * dF)) • gw + (-(z * em * dF)) • gu⟫_ℝ +
        qpos * u * (em * dF * z)) +
      (⟪gw, (em * F) • gz + (-(z * em * F)) • gw + (z * em * dF) • gu⟫_ℝ -
        qpos * (em * F * z))) =
      z * em * dF * ‖gu‖ ^ 2 + z * em * F * ‖gw‖ ^ 2 + z * em * qpos * (F - u * dF) := by
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_comm gw gu]
    field_simp [hem.ne']
    ring
  have hnn : 0 ≤ z * em * dF * ‖gu‖ ^ 2 + z * em * F * ‖gw‖ ^ 2 + z * em * qpos * (F - u * dF) :=
    add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hz hem.le) hdF) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (mul_nonneg hz hem.le) hF) (sq_nonneg _)))
      (mul_nonneg (mul_nonneg (mul_nonneg hz hem.le) hq) (sub_nonneg.2 huF))
  linarith

private theorem gauge_pointwise_step {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u uB w em F dF emdF emF z t₁ t₂ qpos : ℝ}
    {gu guB gw gz gF gdF gv gemdF gemF gt₁ gt₂ gem : V}
    (hq : 0 ≤ qpos) (hnn : 0 ≤ uB) (hz : 0 ≤ z)
    (huBv : uB = u) (hguB : guB = gu)
    (hemv : em = Real.exp (-1 * w)) (hemg : gem = (-1 * Real.exp (-1 * w)) • gw)
    (hFv : F = expCompress uB) (hFg : gF = expCompressDeriv uB • guB)
    (hdFv : dF = expCompressDeriv uB) (hdFg : gdF = (-expCompressDeriv uB) • guB)
    (hvg : gv = Real.exp w • gF + F • (Real.exp w • gw))
    (hem_dFv : emdF = em * dF) (hem_dFg : gemdF = em • gdF + dF • gem)
    (hem_Fv : emF = em * F) (hem_Fg : gemF = em • gF + F • gem)
    (ht₁v : t₁ = emdF * z) (ht₁g : gt₁ = emdF • gz + z • gemdF)
    (ht₂v : t₂ = emF * z) (ht₂g : gt₂ = emF • gz + z • gemF) :
    (⟪gu, gt₁⟫_ℝ + qpos * u * t₁) + (⟪gw, gt₂⟫_ℝ - qpos * t₂) ≤
      Real.exp (-2 * w) * ⟪gv, gz⟫_ℝ := by
  have hF_b := expCompress_bounds hnn
  have hw_inv : (Real.exp (-w))⁻¹ = Real.exp w := by rw [Real.exp_neg, inv_inv]
  have he2 : Real.exp (-2 * w) = (Real.exp (-w)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hv_expr : gv = (Real.exp (-w))⁻¹ • (expCompressDeriv uB • guB) +
      expCompress uB • ((Real.exp (-w))⁻¹ • gw) := by
    rw [hvg, hFg, hFv, hw_inv, smul_comm]
  have ht₁_expr : gt₁ =
      (Real.exp (-w) * expCompressDeriv uB) • gz +
      (-(z * Real.exp (-w) * expCompressDeriv uB)) • gw +
      (-(z * Real.exp (-w) * expCompressDeriv uB)) • guB := by
    rw [ht₁g, hem_dFv, hem_dFg, hemv, hdFv, hemg, hdFg]
    simp only [neg_one_mul]
    exact gauge_t1_grad (V := V) (Real.exp (-w)) (expCompressDeriv uB) z gz gw guB
  have ht₂_expr : gt₂ =
      (Real.exp (-w) * expCompress uB) • gz +
      (-(z * Real.exp (-w) * expCompress uB)) • gw +
      (z * Real.exp (-w) * expCompressDeriv uB) • guB := by
    rw [ht₂g, hem_Fv, hem_Fg, hemv, hFv, hemg, hFg]
    simp only [neg_one_mul]
    exact gauge_t2_grad (V := V) (Real.exp (-w)) (expCompress uB) (expCompressDeriv uB) z gz gw guB
  rw [← huBv, ← hguB, ht₁v, hem_dFv, hemv, hdFv, ht₂v, hem_Fv, hemv, hFv, neg_one_mul,
    ht₁_expr, ht₂_expr, hv_expr, he2]
  exact pointwise_gauge_gradient_ineq hF_b.1 hF_b.2.2.2.2.1.le hF_b.2.2.2.1
    (Real.exp_pos (-w)) hz hq

private theorem euclidean_gauge_super_of_test [Nonempty (Fin N)]
    {r_exp : ℝ≥0} (hr1 : 1 < r_exp) (hrN : (N : ℝ) < 2 * r_exp)
    {q : EuclideanSpace ℝ (Fin N) → ℝ} {u : W1p mu ⊤ 2} {R M₀ : ℝ}
    (hqR : MemLp (fun x ↦ max (q x) 0) r_exp (mu.restrict (ball 0 R)))
    (hsuper : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ),
      (∀ x, 0 ≤ φ x) → (∀ x ∉ ball (0 : EuclideanSpace ℝ (Fin N)) R, φ x = 0) →
      0 ≤ (∫ x, ⟪W1p.gradient u x, ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ ∂mu) +
        ∫ x, max (q x) 0 * W1p.value u x * φ x ∂mu)
    {w : W1p0 mu ⟨ball 0 R, isOpen_ball⟩ 2}
    (hw_sol : ∀ z : W1p0 mu ⟨ball 0 R, isOpen_ball⟩ 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p mu ⟨ball 0 R, isOpen_ball⟩ 2)
        (z : W1p mu ⟨ball 0 R, isOpen_ball⟩ 2) =
      ∫ x in ball 0 R,
        max (q x) 0 * W1p.value (z : W1p mu ⟨ball 0 R, isOpen_ball⟩ 2) x ∂mu)
    (hw_bd : ∀ᵐ x ∂mu.restrict (ball 0 R),
      |W1p.value (w : W1p mu ⟨ball 0 R, isOpen_ball⟩ 2) x| ≤ M₀)
    {uB em F_u dF_u v : W1p mu ⟨ball 0 R, isOpen_ball⟩ 2}
    (huB_val : W1p.value uB =ᵐ[mu.restrict (ball 0 R)] W1p.value u)
    (huB_grad : W1p.gradient uB =ᵐ[mu.restrict (ball 0 R)] W1p.gradient u)
    (huB_nn : ∀ᵐ x ∂mu.restrict (ball 0 R), 0 ≤ W1p.value uB x)
    (hem_val : ∀ᵐ x ∂mu.restrict (ball 0 R),
      W1p.value em x = Real.exp (-1 * W1p.value (w : W1p mu ⟨ball 0 R, isOpen_ball⟩ 2) x))
    (hem_grad : ∀ᵐ x ∂mu.restrict (ball 0 R),
      W1p.gradient em x =
        (-1 * Real.exp (-1 * W1p.value (w : W1p mu ⟨ball 0 R, isOpen_ball⟩ 2) x)) •
          W1p.gradient (w : W1p mu ⟨ball 0 R, isOpen_ball⟩ 2) x)
    (hF_val : ∀ᵐ x ∂mu.restrict (ball 0 R), W1p.value F_u x = expCompress (W1p.value uB x))
    (hF_grad : ∀ᵐ x ∂mu.restrict (ball 0 R),
      W1p.gradient F_u x = expCompressDeriv (W1p.value uB x) • W1p.gradient uB x)
    (hdF_val : ∀ᵐ x ∂mu.restrict (ball 0 R), W1p.value dF_u x = expCompressDeriv (W1p.value uB x))
    (hdF_grad : ∀ᵐ x ∂mu.restrict (ball 0 R),
      W1p.gradient dF_u x = (-expCompressDeriv (W1p.value uB x)) • W1p.gradient uB x)
    (hv_grad : ∀ᵐ x ∂mu.restrict (ball 0 R),
      W1p.gradient v x =
        Real.exp (W1p.value (w : W1p mu ⟨ball 0 R, isOpen_ball⟩ 2) x) • W1p.gradient F_u x +
        W1p.value F_u x • (Real.exp (W1p.value (w : W1p mu ⟨ball 0 R, isOpen_ball⟩ 2) x) •
          W1p.gradient (w : W1p mu ⟨ball 0 R, isOpen_ball⟩ 2) x))
    (φ : 𝓓((⟨ball 0 R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin N))), ℝ)) :
    0 ≤ TauCeti.PDE.energyFormH1
      (fun x ↦ Real.exp (-2 * max (-M₀) (min M₀
        (W1p.value (w : W1p mu ⟨ball 0 R, isOpen_ball⟩ 2) x))) •
        (1 : Matrix (Fin N) (Fin N) ℝ))
      0 0 v (W1p.posPart ENNReal.ofNat_ne_top
        (W1p.ofTestFunctionₗ mu ⟨ball 0 R, isOpen_ball⟩ 2 φ)) := by
  let B : Opens (EuclideanSpace ℝ (Fin N)) := ⟨ball 0 R, isOpen_ball⟩
  have hB_eq : (B : Set (EuclideanSpace ℝ (Fin N))) = ball 0 R := rfl
  let z : W1p mu B 2 := W1p.posPart ENNReal.ofNat_ne_top (W1p.ofTestFunctionₗ mu B 2 φ)
  have : IsFiniteMeasure (mu.restrict B) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  let K_w : ℝ := max (Real.exp M₀) 1
  have hK_w_nn : 0 ≤ K_w := le_trans zero_le_one (le_max_right _ _)
  have hem_bd : ∀ᵐ x ∂mu.restrict B, |W1p.value em x| ≤ K_w := by
    filter_upwards [hem_val, hw_bd] with x h1 h2
    rw [h1, neg_one_mul, abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_exp.2 (neg_le.2 (neg_abs_le _ |>.trans' (neg_le_neg h2)))).trans
      (le_max_left _ _)
  have hF_bd : ∀ᵐ x ∂mu.restrict B, |W1p.value F_u x| ≤ K_w := by
    filter_upwards [hF_val, huB_nn] with x h1 hnn
    have hb := expCompress_bounds hnn; rw [h1, abs_of_nonneg hb.1]
    exact hb.2.1.trans (le_max_right _ _)
  have hdF_bd : ∀ᵐ x ∂mu.restrict B, |W1p.value dF_u x| ≤ K_w := by
    filter_upwards [hdF_val, huB_nn] with x h1 hnn
    have hb := expCompress_bounds hnn; rw [h1, abs_of_pos hb.2.2.2.2.1]
    exact hb.2.2.2.2.2.trans (le_max_right _ _)
  let S : Set (EuclideanSpace ℝ (Fin N)) := tsupport (φ : EuclideanSpace ℝ (Fin N) → ℝ)
  have hS : IsCompact S := φ.hasCompactSupport.isCompact
  have hSB : S ⊆ ball 0 R := hB_eq ▸ φ.tsupport_subset
  obtain ⟨Mφ, hMφ⟩ := hS.bddAbove_image φ.continuous.continuousOn
  let K_z : ℝ := max Mφ 0
  have hK_z_nn : 0 ≤ K_z := le_max_right _ _
  have hz_val : ∀ᵐ x ∂mu.restrict B, W1p.value z x = max (φ x) 0 := by
    filter_upwards [Lp.coeFn_posPart (W1p.value (W1p.ofTestFunctionₗ mu B 2 φ)),
      W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := B) (p := 2) φ] with x h1 h2
    change W1p.value (W1p.posPart ENNReal.ofNat_ne_top (W1p.ofTestFunctionₗ mu B 2 φ)) x = _
    rw [W1p.value_posPart, h1, h2]
  have hz_supp : ∀ᵐ x ∂mu.restrict B, x ∉ S → W1p.value z x = 0 := by
    filter_upwards [hz_val] with x hx hxS
    rw [hx, image_eq_zero_of_notMem_tsupport hxS, max_self]
  have hz_bd : ∀ᵐ x ∂mu.restrict B, 0 ≤ W1p.value z x ∧ W1p.value z x ≤ K_z := by
    filter_upwards [hz_val] with x hx
    rw [hx]; refine ⟨le_max_right _ _, ?_⟩
    by_cases hxS : x ∈ S
    · exact max_le ((hMφ ⟨x, hxS, rfl⟩).trans (le_max_left _ _)) hK_z_nn
    · rw [image_eq_zero_of_notMem_tsupport hxS, max_self]; exact hK_z_nn
  obtain ⟨em_dF, hem_dF_val, hem_dF_grad⟩ := exists_w1pBoundedMul hK_w_nn hem_bd hdF_bd
  obtain ⟨em_F, hem_F_val, hem_F_grad⟩ := exists_w1pBoundedMul hK_w_nn hem_bd hF_bd
  have hem_dF_bd : ∀ᵐ x ∂mu.restrict B, |W1p.value em_dF x| ≤ K_w ^ 2 := by
    filter_upwards [hem_dF_val, hem_bd, hdF_bd] with x h1 h2 h3
    rw [h1, abs_mul, sq]; exact mul_le_mul h2 h3 (abs_nonneg _) hK_w_nn
  have hem_F_bd : ∀ᵐ x ∂mu.restrict B, |W1p.value em_F x| ≤ K_w ^ 2 := by
    filter_upwards [hem_F_val, hem_bd, hF_bd] with x h1 h2 h3
    rw [h1, abs_mul, sq]; exact mul_le_mul h2 h3 (abs_nonneg _) hK_w_nn
  obtain ⟨t₁, ht₁_val, ht₁_grad⟩ := exists_w1pBoundedMul (le_trans (sq_nonneg _) (le_max_left _ _))
    (hem_dF_bd.mono fun _ h ↦ h.trans (le_max_left _ _))
    (hz_bd.mono fun _ h ↦ by rw [abs_of_nonneg h.1]; exact h.2.trans (le_max_right _ _))
  obtain ⟨t₂, ht₂_val, ht₂_grad⟩ := exists_w1pBoundedMul (le_trans (sq_nonneg _) (le_max_left _ _))
    (hem_F_bd.mono fun _ h ↦ h.trans (le_max_left _ _))
    (hz_bd.mono fun _ h ↦ by rw [abs_of_nonneg h.1]; exact h.2.trans (le_max_right _ _))
  have ht₁_supp : ∀ᵐ x ∂mu.restrict B, x ∉ S → W1p.value t₁ x = 0 := by
    filter_upwards [ht₁_val, hz_supp] with x h1 h2 hxS; rw [h1, h2 hxS, mul_zero]
  have ht₂_supp : ∀ᵐ x ∂mu.restrict B, x ∉ S → W1p.value t₂ x = 0 := by
    filter_upwards [ht₂_val, hz_supp] with x h1 h2 hxS; rw [h1, h2 hxS, mul_zero]
  have ht₁_bd : ∀ᵐ x ∂mu.restrict B,
      0 ≤ W1p.value t₁ x ∧ W1p.value t₁ x ≤ K_w ^ 2 * K_z := by
    filter_upwards [ht₁_val, hem_dF_val, hem_val, hdF_val, huB_nn, hz_bd, hem_dF_bd]
      with x h1 h2 h3 h4 hnn hzb hbd
    have hdF_nn : 0 ≤ W1p.value em_dF x := by
      rw [h2, h3, h4]; exact mul_nonneg (Real.exp_pos _).le (expCompress_bounds hnn).2.2.2.2.1.le
    rw [h1]; exact ⟨mul_nonneg hdF_nn hzb.1,
      mul_le_mul (by rwa [abs_of_nonneg hdF_nn] at hbd) hzb.2 hzb.1 (sq_nonneg _)⟩
  have hsup1 := supersolution_ball_of_compact_support hr1 hrN hqR hsuper
    (mul_nonneg (sq_nonneg _) hK_z_nn) hS hSB ht₁_supp ht₁_bd
  have hsol2 := hw_sol ⟨t₂, W1p.mem_w1p0Submodule_of_isCompact ENNReal.ofNat_ne_top hS hSB ht₂_supp⟩
  rw [TauCeti.PDE.energyFormH1_one_zero_zero_apply] at hsol2
  have hsub2 : 0 =
      (∫ x in ball 0 R, ⟪W1p.gradient (w : W1p mu B 2) x, W1p.gradient t₂ x⟫_ℝ ∂mu) -
      ∫ x in ball 0 R, max (q x) 0 * W1p.value t₂ x ∂mu := by
    have hdot : ∫ x in ball 0 R, W1p.gradient t₂ x ⬝ᵥ W1p.gradient (w : W1p mu B 2) x ∂mu =
        ∫ x in ball 0 R, ⟪W1p.gradient (w : W1p mu B 2) x, W1p.gradient t₂ x⟫_ℝ ∂mu :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial])
    change ∫ x in ball 0 R, W1p.gradient t₂ x ⬝ᵥ W1p.gradient (w : W1p mu B 2) x ∂mu =
      ∫ x in ball 0 R, max (q x) 0 * W1p.value t₂ x ∂mu at hsol2
    rw [hdot] at hsol2; exact (sub_eq_zero.2 hsol2).symm
  have henergy_eq : TauCeti.PDE.energyFormH1
      (fun x ↦ Real.exp (-2 * max (-M₀) (min M₀ (W1p.value (w : W1p mu B 2) x))) •
        (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 v z =
      ∫ x in ball 0 R, Real.exp (-2 * W1p.value (w : W1p mu B 2) x) *
        ⟪W1p.gradient v x, W1p.gradient z x⟫_ℝ ∂mu := by
    rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
    refine integral_congr_ae (hw_bd.mono fun x hx ↦ ?_)
    have hw_cl : max (-M₀) (min M₀ (W1p.value (w : W1p mu B 2) x)) =
        W1p.value (w : W1p mu B 2) x := by
      rw [min_eq_right (abs_le.1 hx).2, max_eq_right (abs_le.1 hx).1]
    dsimp only
    rw [hw_cl, TauCeti.PDE.matrixBilinearForm_smul_apply, TauCeti.PDE.matrixBilinearForm_one_apply,
      real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hint_u : Integrable (fun x ↦ ⟪W1p.gradient u x, W1p.gradient t₁ x⟫_ℝ)
      (mu.restrict (ball 0 R)) := by
    have hgu : MemLp (W1p.gradient u) 2 (mu.restrict (ball 0 R)) :=
      (Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono (subset_univ _) le_rfl)
    exact (L2.integrable_inner (𝕜 := ℝ) (hgu.toLp _) (W1p.gradient t₁)).congr
      (hgu.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  have hint_qu : Integrable (fun x ↦ max (q x) 0 * W1p.value u x * W1p.value t₁ x)
      (mu.restrict (ball 0 R)) := by
    have hrE : (finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) < 2 * r_exp := by
      simpa [finrank_euclideanSpace, Fintype.card_fin] using hrN
    have hqu := W1p.integrableOn_posPart_mul_value_ball hr1 hrE hqR u
    refine (hqu.norm.const_mul (K_w ^ 2 * K_z)).mono'
      (hqu.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (W1p.value t₁))) ?_
    filter_upwards [ht₁_bd] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx.1, mul_comm (K_w ^ 2 * K_z)]
    exact mul_le_mul_of_nonneg_left hx.2 (abs_nonneg _)
  have hint_w : Integrable (fun x ↦ ⟪W1p.gradient (w : W1p mu B 2) x, W1p.gradient t₂ x⟫_ℝ)
      (mu.restrict (ball 0 R)) :=
    L2.integrable_inner (𝕜 := ℝ) (W1p.gradient (w : W1p mu B 2)) (W1p.gradient t₂)
  have hint_qw : Integrable (fun x ↦ max (q x) 0 * W1p.value t₂ x)
      (mu.restrict (ball 0 R)) := by
    have hq1 : Integrable (fun x ↦ max (q x) 0) (mu.restrict (ball 0 R)) :=
      (hqR.mono_exponent (by exact_mod_cast hr1.le)).integrable le_rfl
    refine (hq1.const_mul (K_w ^ 2 * K_z)).mono'
      (hq1.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (W1p.value t₂))) ?_
    filter_upwards [ht₂_val, hem_F_bd, hz_bd] with x h1 h2 h3
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right (q x) 0), mul_comm (K_w ^ 2 * K_z),
      h1, abs_mul, abs_of_nonneg h3.1]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h2 h3.2 h3.1 (sq_nonneg _)) (le_max_right _ _)
  have hint_v : Integrable (fun x ↦ Real.exp (-2 * W1p.value (w : W1p mu B 2) x) *
      ⟪W1p.gradient v x, W1p.gradient z x⟫_ℝ) (mu.restrict (ball 0 R)) := by
    have hgvz := L2.integrable_inner (𝕜 := ℝ) (W1p.gradient v) (W1p.gradient z)
    refine (hgvz.norm.const_mul (Real.exp (2 * M₀))).mono'
      (((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).aestronglyMeasurable.comp_aemeasurable
        (Lp.aestronglyMeasurable (W1p.value (w : W1p mu B 2))).aemeasurable).mul
        hgvz.aestronglyMeasurable) ?_
    filter_upwards [hw_bd] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm (Real.exp (2 * M₀)),
      Real.norm_eq_abs, mul_comm (Real.exp (-2 * W1p.value (w : W1p mu B 2) x))]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [(abs_le.1 hx).1]))
      (abs_nonneg _)
  rw [← integral_add hint_u hint_qu] at hsup1
  rw [← integral_sub hint_w hint_qw] at hsub2
  have hsum_nn : 0 ≤ ∫ x in ball 0 R,
      ((⟪W1p.gradient u x, W1p.gradient t₁ x⟫_ℝ +
          max (q x) 0 * W1p.value u x * W1p.value t₁ x) +
        (⟪W1p.gradient (w : W1p mu B 2) x, W1p.gradient t₂ x⟫_ℝ -
          max (q x) 0 * W1p.value t₂ x)) ∂mu := by
    have hadd := integral_add (hint_u.add hint_qu) (hint_w.sub hint_qw)
    simp only [Pi.add_apply, Pi.sub_apply] at hadd; rw [hadd]; linarith
  have hpt_le :
      (fun x ↦ (⟪W1p.gradient u x, W1p.gradient t₁ x⟫_ℝ +
          max (q x) 0 * W1p.value u x * W1p.value t₁ x) +
        (⟪W1p.gradient (w : W1p mu B 2) x, W1p.gradient t₂ x⟫_ℝ - max (q x) 0 * W1p.value t₂ x))
      ≤ᵐ[mu.restrict (ball 0 R)]
      (fun x ↦ Real.exp (-2 * W1p.value (w : W1p mu B 2) x) *
        ⟪W1p.gradient v x, W1p.gradient z x⟫_ℝ) := by
    filter_upwards [huB_val, huB_grad, hem_val, hem_grad, hF_val, hF_grad, hdF_val, hdF_grad,
      hv_grad, hem_dF_val, hem_dF_grad, hem_F_val, hem_F_grad, ht₁_val, ht₁_grad, ht₂_val,
      ht₂_grad, huB_nn, hz_bd] with
      x huBv hguB hemv hemg hFv hFg hdFv hdFg hvg hem_dFv hem_dFg hem_Fv hem_Fg
        ht₁v ht₁g ht₂v ht₂g hnn hzb
    exact gauge_pointwise_step (le_max_right _ _) hnn hzb.1 huBv hguB hemv hemg hFv hFg hdFv
      hdFg hvg hem_dFv hem_dFg hem_Fv hem_Fg ht₁v ht₁g ht₂v ht₂g
  exact (hsum_nn.trans (integral_mono_ae ((hint_u.add hint_qu).add (hint_w.sub hint_qw))
    hint_v hpt_le)).trans_eq henergy_eq.symm

private theorem euclidean_harnack_finish [Nonempty (Fin N)]
    {u : W1p mu ⊤ 2} {B : Opens (EuclideanSpace ℝ (Fin N))}
    {rad R₀ M₀ : ℝ} {k₀ : ℕ}
    (hk₀ : 0 < mu (ball (0 : EuclideanSpace ℝ (Fin N)) (k₀ + 1) ∩ {x | 0 < W1p.value u x}))
    (hrad_le_R₀ : rad ≤ R₀) (hk₀_le_2R₀ : (k₀ : ℝ) + 1 ≤ 2 * R₀) (hR₀_pos : 0 < R₀)
    (hball_sub : ball (0 : EuclideanSpace ℝ (Fin N)) (8 * √(Fintype.card (Fin N) : ℝ) * R₀) ⊆
      (B : Set (EuclideanSpace ℝ (Fin N))))
    (h2R₀_B : ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R₀) ⊆ (B : Set _))
    {w : W1p0 mu B 2} {ep F_u v : W1p mu B 2}
    (hw_bd : ∀ᵐ x ∂mu.restrict B, |W1p.value (w : W1p mu B 2) x| ≤ M₀)
    (huB_nn : ∀ᵐ x ∂mu.restrict B, 0 ≤ W1p.value (W1p.restrictL (le_top : B ≤ ⊤) u) x)
    (hep_val : ∀ᵐ x ∂mu.restrict B,
      W1p.value ep x = Real.exp (1 * W1p.value (w : W1p mu B 2) x))
    (hF_val : ∀ᵐ x ∂mu.restrict B,
      W1p.value F_u x = expCompress (W1p.value (W1p.restrictL (le_top : B ≤ ⊤) u) x))
    (hv_val : ∀ᵐ x ∂mu.restrict B, W1p.value v x = W1p.value ep x * W1p.value F_u x)
    (hv_nn : ∀ᵐ x ∂mu.restrict B, 0 ≤ W1p.value v x)
    {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    (ha_ell : TauCeti.PDE.UniformlyEllipticOn (B : Set (EuclideanSpace ℝ (Fin N))) a
      (Real.exp (-2 * M₀)) (Real.exp (2 * M₀)))
    (ha_meas : AEStronglyMeasurable a (mu.restrict B))
    (hv_super : ∀ z : W1p0 mu B 2,
      (∀ᵐ x ∂mu.restrict B, 0 ≤ W1p.value (z : W1p mu B 2) x) →
      0 ≤ TauCeti.PDE.energyFormH1 a 0 0 v (z : W1p mu B 2)) :
    ∃ c > 0, ∀ᵐ x ∂mu.restrict (ball 0 rad), c ≤ W1p.value u x := by
  obtain ⟨p₀, hp₀, hp₀2, C_wh, hC_wh, hwh⟩ :=
    TauCeti.PDE.exists_pos_ae_setAverage_rpow_rpow_inv_le_mul_value (ι := Fin N) (mu := mu)
      (lam := Real.exp (-2 * M₀)) (Lam := Real.exp (2 * M₀))
  have hwh_ball := hwh ha_ell ha_meas hv_super hv_nn hball_sub
  have : IsFiniteMeasure (mu.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R₀))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hv_nn_2R₀ : ∀ᵐ x ∂mu.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R₀)),
      0 ≤ W1p.value v x :=
    ae_restrict_of_ae_restrict_of_subset h2R₀_B hv_nn
  have havg_nn :
      0 ≤ ⨍ y in ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R₀), W1p.value v y ^ p₀ ∂mu :=
    average_nonneg_of_ae (hv_nn_2R₀.mono fun y hy ↦ Real.rpow_nonneg hy _)
  have havg_ne0 :
      ⨍ y in ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R₀), W1p.value v y ^ p₀ ∂mu ≠ 0 := by
    intro h0
    have hv_zero := TauCeti.ae_eq_zero_of_setAverage_rpow_eq_zero hp₀
      ((ENNReal.ofReal_le_ofReal hp₀2).trans_eq (ENNReal.ofReal_ofNat 2))
      (measure_ball_pos mu 0 (by positivity)).ne' measure_ball_lt_top.ne
      ((Lp.memLp (W1p.value v)).mono_measure (Measure.restrict_mono h2R₀_B le_rfl))
      hv_nn_2R₀ h0
    have hball_k₀ : ball (0 : EuclideanSpace ℝ (Fin N)) (k₀ + 1) ⊆ ball 0 (2 * R₀) :=
      ball_subset_ball hk₀_le_2R₀
    have hu_zero_k₀ : ∀ᵐ x ∂mu.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) (k₀ + 1)),
        W1p.value u x ≤ 0 := by
      have h_sub : ball (0 : EuclideanSpace ℝ (Fin N)) (k₀ + 1) ⊆ (B : Set _) :=
        hball_k₀.trans h2R₀_B
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hball_k₀ hv_zero,
        ae_restrict_of_ae_restrict_of_subset h_sub hv_val,
        ae_restrict_of_ae_restrict_of_subset h_sub hep_val,
        ae_restrict_of_ae_restrict_of_subset h_sub hF_val,
        ae_restrict_of_ae_restrict_of_subset h_sub (W1p.value_restrictL_ae (le_top : B ≤ ⊤) u),
        ae_restrict_of_ae_restrict_of_subset h_sub huB_nn] with
        x hv0 hvv hev hFv hur hnn
      rw [hvv, hev, hFv, hur] at hv0
      rcases mul_eq_zero.1 hv0 with hexp0 | hF0
      · exact absurd hexp0 (Real.exp_pos _).ne'
      · rw [hur] at hnn
        rw [expCompress, ite_eq_left hnn] at hF0
        by_contra hgt
        push Not at hgt
        have : Real.exp (-W1p.value u x) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hgt)
        linarith
    have hk₀_null :
        mu (ball (0 : EuclideanSpace ℝ (Fin N)) (k₀ + 1) ∩ {x | 0 < W1p.value u x}) = 0 := by
      have h : mu {x : EuclideanSpace ℝ (Fin N) |
          ¬ (x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) (k₀ + 1) → W1p.value u x ≤ 0)} = 0 := by
        simpa [ae_iff] using (ae_restrict_iff' isOpen_ball.measurableSet).1 hu_zero_k₀
      refine measure_mono_null (fun x hx ↦ ?_) h
      simp only [mem_ofPred_eq, not_forall, not_le]
      exact ⟨hx.1, hx.2⟩
    exact hk₀.ne' hk₀_null
  have havg_pos : 0 < (⨍ y in ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R₀),
      W1p.value v y ^ p₀ ∂mu) ^ p₀⁻¹ :=
    Real.rpow_pos_of_pos (lt_of_le_of_ne havg_nn havg_ne0.symm) _
  let c_v : ℝ := (⨍ y in ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R₀),
    W1p.value v y ^ p₀ ∂mu) ^ p₀⁻¹ / C_wh
  have hc_v_pos : 0 < c_v := div_pos havg_pos hC_wh
  let c : ℝ := c_v / Real.exp M₀
  refine ⟨c, div_pos hc_v_pos (Real.exp_pos M₀), ?_⟩
  have hrad_R₀ : ball (0 : EuclideanSpace ℝ (Fin N)) rad ⊆ ball 0 R₀ := ball_subset_ball hrad_le_R₀
  have hrad_B : ball (0 : EuclideanSpace ℝ (Fin N)) rad ⊆ (B : Set _) :=
    hrad_R₀.trans ((ball_subset_ball (by linarith)).trans h2R₀_B)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hrad_R₀ hwh_ball,
    ae_restrict_of_ae_restrict_of_subset hrad_B hv_val,
    ae_restrict_of_ae_restrict_of_subset hrad_B hep_val,
    ae_restrict_of_ae_restrict_of_subset hrad_B hF_val,
    ae_restrict_of_ae_restrict_of_subset hrad_B hw_bd,
    ae_restrict_of_ae_restrict_of_subset hrad_B (W1p.value_restrictL_ae (le_top : B ≤ ⊤) u),
    ae_restrict_of_ae_restrict_of_subset hrad_B huB_nn] with
    x hwhx hvv hev hFv hwx hur hnn
  have hv_ge : c_v ≤ W1p.value v x := (div_le_iff₀' hC_wh).2 hwhx
  have hep_le : Real.exp (1 * W1p.value (w : W1p mu B 2) x) ≤ Real.exp M₀ :=
    Real.exp_le_exp.2 (by rw [one_mul]; exact (abs_le.1 hwx).2)
  have hFu_ge : c ≤ expCompress (W1p.value (W1p.restrictL (le_top : B ≤ ⊤) u) x) := by
    rw [hvv, hev, hFv] at hv_ge
    rw [div_le_iff₀ (Real.exp_pos M₀)]
    calc c_v ≤ Real.exp (1 * W1p.value (w : W1p mu B 2) x) *
          expCompress (W1p.value (W1p.restrictL (le_top : B ≤ ⊤) u) x) := hv_ge
      _ ≤ Real.exp M₀ * expCompress (W1p.value (W1p.restrictL (le_top : B ≤ ⊤) u) x) :=
        mul_le_mul_of_nonneg_right hep_le (expCompress_bounds hnn).1
      _ = expCompress (W1p.value (W1p.restrictL (le_top : B ≤ ⊤) u) x) * Real.exp M₀ := mul_comm _ _
  rw [hur] at hFu_ge hnn
  exact hFu_ge.trans (expCompress_bounds hnn).2.2.1

private theorem euclidean_gauge_solve_and_bound [Nonempty (Fin N)]
    {r_exp : ℝ≥0} (hr1 : 1 < r_exp) (hrN : (N : ℝ) < 2 * r_exp)
    {q : EuclideanSpace ℝ (Fin N) → ℝ} {R : ℝ}
    (hqR : MemLp (fun x ↦ max (q x) 0) r_exp (mu.restrict (ball 0 R))) :
    ∃ (M₀ : ℝ) (w : W1p0 mu ⟨ball 0 R, isOpen_ball⟩ 2),
      0 ≤ M₀ ∧
      (∀ z : W1p0 mu ⟨ball 0 R, isOpen_ball⟩ 2,
        TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p mu ⟨ball 0 R, isOpen_ball⟩ 2)
          (z : W1p mu ⟨ball 0 R, isOpen_ball⟩ 2) =
        ∫ x in ball 0 R,
          max (q x) 0 * W1p.value (z : W1p mu ⟨ball 0 R, isOpen_ball⟩ 2) x ∂mu) ∧
      (∀ᵐ x ∂mu.restrict (ball 0 R),
        |W1p.value (w : W1p mu ⟨ball 0 R, isOpen_ball⟩ 2) x| ≤ M₀) := by
  let B : Opens (EuclideanSpace ℝ (Fin N)) := ⟨ball 0 R, isOpen_ball⟩
  have hBfin : mu B ≠ (∞ : ℝ≥0∞) := measure_ball_lt_top.ne
  have hNpos : (0 : ℝ) < N :=
    Nat.cast_pos.2 (by simpa [Fintype.card_fin] using Fintype.card_pos (α := Fin N))
  have hrn' : (Fintype.card (Fin N) : ℝ) * (2 - r_exp) < 2 * r_exp := by
    rw [Fintype.card_fin]
    have hr1R : (1 : ℝ) < r_exp := by exact_mod_cast hr1
    nlinarith [mul_pos hNpos (sub_pos.2 hr1R)]
  have hB_ell := TauCeti.PDE.uniformlyEllipticOn_const_one_one (n := Fin N)
    (B : Set (EuclideanSpace ℝ (Fin N)))
  obtain ⟨w, hw_sol, -⟩ :=
    hB_ell.existsUnique_forall_energyFormH1_eq_setIntegral_of_memLp
      (mu := mu) (Omega := B) (c := 0) (gamma := 0) aestronglyMeasurable_const
      aestronglyMeasurable_const (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) hBfin hr1 hrn' hqR
  obtain ⟨C_bd, _, hstamp⟩ := TauCeti.PDE.exists_ae_abs_value_le_mul_div_mul_rpow (ι := Fin N)
    (mu := mu) hr1 (by simpa [Fintype.card_fin] using hrN)
  set M₀ : ℝ := max (C_bd * (eLpNorm (fun x ↦ max (q x) 0) r_exp (mu.restrict B)).toReal / 1 *
    mu.real B ^ (2 / (Fintype.card (Fin N) : ℝ) - (r_exp : ℝ)⁻¹)) 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  have hw_bd : ∀ᵐ x ∂mu.restrict B, |W1p.value (w : W1p mu B 2) x| ≤ M₀ :=
    (hstamp (Omega := B) (c := 0) (gamma := 0) hBfin hB_ell aestronglyMeasurable_const
      aestronglyMeasurable_const (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) hqR hw_sol).mono
      fun _ hx ↦ hx.trans (le_max_left _ _)
  exact ⟨M₀, w, hM₀_nn, hw_sol, hw_bd⟩

private theorem euclidean_gauge_construct [Nonempty (Fin N)]
    {r_exp : ℝ≥0} (hr1 : 1 < r_exp) (hrN : (N : ℝ) < 2 * r_exp)
    {q : EuclideanSpace ℝ (Fin N) → ℝ} {u : W1p mu ⊤ 2} {R M₀ : ℝ}
    (hu_nn : ∀ᵐ x ∂mu, 0 ≤ W1p.value u x)
    (hM₀_nn : 0 ≤ M₀) (hqR : MemLp (fun x ↦ max (q x) 0) r_exp (mu.restrict (ball 0 R)))
    (hsuper : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ),
      (∀ x, 0 ≤ φ x) → (∀ x ∉ ball (0 : EuclideanSpace ℝ (Fin N)) R, φ x = 0) →
      0 ≤ (∫ x, ⟪W1p.gradient u x, ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ ∂mu) +
        ∫ x, max (q x) 0 * W1p.value u x * φ x ∂mu)
    {w : W1p0 mu ⟨ball 0 R, isOpen_ball⟩ 2}
    (hw_sol : ∀ z : W1p0 mu ⟨ball 0 R, isOpen_ball⟩ 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p mu ⟨ball 0 R, isOpen_ball⟩ 2)
        (z : W1p mu ⟨ball 0 R, isOpen_ball⟩ 2) =
      ∫ x in ball 0 R,
        max (q x) 0 * W1p.value (z : W1p mu ⟨ball 0 R, isOpen_ball⟩ 2) x ∂mu)
    (hw_bd : ∀ᵐ x ∂mu.restrict (ball 0 R),
      |W1p.value (w : W1p mu ⟨ball 0 R, isOpen_ball⟩ 2) x| ≤ M₀) :
    let B : Opens (EuclideanSpace ℝ (Fin N)) := ⟨ball 0 R, isOpen_ball⟩
    let a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ :=
      fun x ↦ Real.exp (-2 * max (-M₀) (min M₀ (W1p.value (w : W1p mu B 2) x))) •
        (1 : Matrix (Fin N) (Fin N) ℝ)
    ∃ ep F_u v : W1p mu B 2,
      (∀ᵐ x ∂mu.restrict B, W1p.value ep x = Real.exp (1 * W1p.value (w : W1p mu B 2) x)) ∧
      (∀ᵐ x ∂mu.restrict B,
        W1p.value F_u x = expCompress (W1p.value (W1p.restrictL (le_top : B ≤ ⊤) u) x)) ∧
      (∀ᵐ x ∂mu.restrict B, W1p.value v x = W1p.value ep x * W1p.value F_u x) ∧
      (∀ᵐ x ∂mu.restrict B, 0 ≤ W1p.value v x) ∧
      TauCeti.PDE.UniformlyEllipticOn (B : Set (EuclideanSpace ℝ (Fin N))) a
        (Real.exp (-2 * M₀)) (Real.exp (2 * M₀)) ∧
      AEStronglyMeasurable a (mu.restrict B) ∧
      ∀ z : W1p0 mu B 2,
        (∀ᵐ x ∂mu.restrict B, 0 ≤ W1p.value (z : W1p mu B 2) x) →
        0 ≤ TauCeti.PDE.energyFormH1 a 0 0 v (z : W1p mu B 2) := by
  let B : Opens (EuclideanSpace ℝ (Fin N)) := ⟨ball 0 R, isOpen_ball⟩
  have : IsFiniteMeasure (mu.restrict B) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  let uB : W1p mu B 2 := W1p.restrictL (le_top : B ≤ ⊤) u
  have huB_nn : ∀ᵐ x ∂mu.restrict B, 0 ≤ W1p.value uB x := by
    filter_upwards [W1p.value_restrictL_ae (le_top : B ≤ ⊤) u,
      ae_restrict_of_ae hu_nn] with x hx hnn
    rw [hx]; exact hnn
  obtain ⟨ep, hep_val, hep_grad⟩ := exists_w1pBoundedExp 1 hM₀_nn (w : W1p mu B 2) hw_bd
  obtain ⟨em, hem_val, hem_grad⟩ := exists_w1pBoundedExp (-1) hM₀_nn (w : W1p mu B 2) hw_bd
  let F_u : W1p mu B 2 :=
    W1p.contDiffComp ENNReal.ofNat_ne_top contDiff_expCompress nnnorm_deriv_expCompress_le
      (by simp [expCompress]) uB
  have hF_val : ∀ᵐ x ∂mu.restrict B, W1p.value F_u x = expCompress (W1p.value uB x) :=
    W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top contDiff_expCompress
      nnnorm_deriv_expCompress_le (by simp [expCompress]) uB
  have hF_grad : ∀ᵐ x ∂mu.restrict B,
      W1p.gradient F_u x = expCompressDeriv (W1p.value uB x) • W1p.gradient uB x := by
    filter_upwards [W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top contDiff_expCompress
      nnnorm_deriv_expCompress_le (by simp [expCompress]) uB] with x hx
    rw [hx, deriv_expCompress_eq]
  have hdFu_0 : dFSubOne 0 = 0 := by simp [dFSubOne]
  let dF_u_sub : W1p mu B 2 :=
    W1p.contDiffComp ENNReal.ofNat_ne_top contDiff_dFSubOne nnnorm_deriv_dFSubOne_le hdFu_0 uB
  let dF_u : W1p mu B 2 := dF_u_sub + W1p.const 1
  have hdF_val : ∀ᵐ x ∂mu.restrict B, W1p.value dF_u x = expCompressDeriv (W1p.value uB x) := by
    filter_upwards [W1p.value_add_const_ae dF_u_sub 1,
      W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top contDiff_dFSubOne
        nnnorm_deriv_dFSubOne_le hdFu_0 uB, huB_nn] with x h1 h2 hnn
    rw [h1, h2, dFSubOne_add_one_eq hnn]
  have hdF_grad : ∀ᵐ x ∂mu.restrict B,
      W1p.gradient dF_u x = (-expCompressDeriv (W1p.value uB x)) • W1p.gradient uB x := by
    rw [W1p.gradient_add_const]
    filter_upwards [W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top contDiff_dFSubOne
      nnnorm_deriv_dFSubOne_le hdFu_0 uB] with x hx
    rw [hx, (hasDerivAt_dFSubOne (W1p.value uB x)).deriv]
  let K_w : ℝ := max (Real.exp M₀) 1
  have hK_w_nn : 0 ≤ K_w := le_trans zero_le_one (le_max_right _ _)
  have hep_bd : ∀ᵐ x ∂mu.restrict B, |W1p.value ep x| ≤ K_w := by
    filter_upwards [hep_val, hw_bd] with x h1 h2
    rw [h1, one_mul, abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_exp.2 (le_abs_self _ |>.trans h2)).trans (le_max_left _ _)
  have hF_bd : ∀ᵐ x ∂mu.restrict B, |W1p.value F_u x| ≤ K_w := by
    filter_upwards [hF_val, huB_nn] with x h1 hnn
    have hb := expCompress_bounds hnn
    rw [h1, abs_of_nonneg hb.1]
    exact hb.2.1.trans (le_max_right _ _)
  obtain ⟨v, hv_val, hv_grad⟩ := exists_w1pBoundedMul hK_w_nn hep_bd hF_bd
  have hv_nn : ∀ᵐ x ∂mu.restrict B, 0 ≤ W1p.value v x := by
    filter_upwards [hv_val, hep_val, hF_val, huB_nn] with x h1 h2 h3 hnn
    rw [h1, h2, h3]
    exact mul_nonneg (Real.exp_pos _).le (expCompress_bounds hnn).1
  let wClamp : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun x ↦ max (-M₀) (min M₀ (W1p.value (w : W1p mu B 2) x))
  let a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ :=
    fun x ↦ Real.exp (-2 * wClamp x) • (1 : Matrix (Fin N) (Fin N) ℝ)
  have ha_ell : TauCeti.PDE.UniformlyEllipticOn (B : Set (EuclideanSpace ℝ (Fin N))) a
      (Real.exp (-2 * M₀)) (Real.exp (2 * M₀)) := by
    refine TauCeti.PDE.uniformlyEllipticOn_smul_one (B : Set _) (fun x ↦ Real.exp (-2 * wClamp x))
      (Real.exp_pos _) (Real.exp_le_exp.2 (by linarith)) fun {x} _ ↦ ?_
    have h1 : -M₀ ≤ wClamp x := le_max_left _ _
    have h2 : wClamp x ≤ M₀ := max_le (by linarith) (min_le_left _ _)
    exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩
  have ha_meas : AEStronglyMeasurable a (mu.restrict B) := by
    have hwc : AEStronglyMeasurable wClamp (mu.restrict B) :=
      aestronglyMeasurable_const.sup (aestronglyMeasurable_const.inf (Lp.aestronglyMeasurable _))
    exact ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).aestronglyMeasurable.comp_aemeasurable
      hwc.aemeasurable).smul aestronglyMeasurable_const
  have ha_coeff := TauCeti.PDE.memLp_energyIntegrand_of_bounds (mu := mu) (Omega := B) (a := a)
    (b := 0) (c := 0) (beta := 0) (gamma := 0) ha_ell.upper_nonneg ha_meas
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ hx η ξ ↦ ha_ell.upper_bound hx η ξ) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  have hv_grad' : ∀ᵐ x ∂mu.restrict B, W1p.gradient v x =
      Real.exp (W1p.value (w : W1p mu B 2) x) • W1p.gradient F_u x +
      W1p.value F_u x • (Real.exp (W1p.value (w : W1p mu B 2) x) •
        W1p.gradient (w : W1p mu B 2) x) := by
    filter_upwards [hv_grad, hep_val, hep_grad] with x h1 h2 h3
    rw [h1, h2, h3, one_mul, one_mul]
  have hv_super_test : ∀ φ : 𝓓(B, ℝ), 0 ≤ TauCeti.PDE.energyFormH1 a 0 0 v
      (W1p.posPart ENNReal.ofNat_ne_top (W1p.ofTestFunctionₗ mu B 2 φ)) :=
    fun φ ↦ euclidean_gauge_super_of_test hr1 hrN hqR hsuper
      hw_sol hw_bd (W1p.value_restrictL_ae (le_top : B ≤ ⊤) u)
      (W1p.gradient_restrictL_ae (le_top : B ≤ ⊤) u)
      huB_nn hem_val hem_grad hF_val hF_grad hdF_val hdF_grad hv_grad' φ
  refine ⟨ep, F_u, v, hep_val, hF_val, hv_val, hv_nn, ha_ell, ha_meas, fun z hz_nn ↦ ?_⟩
  have hclosed : IsClosed {y : W1p mu B 2 |
      0 ≤ TauCeti.PDE.energyFormH1 a 0 0 v (W1p.posPart ENNReal.ofNat_ne_top y)} := by
    simp only [← TauCeti.PDE.energyFormH1L_apply ha_coeff]
    exact isClosed_le continuous_const
      ((TauCeti.PDE.energyFormH1L ha_coeff v).continuous.comp
        (W1p.continuous_posPart ENNReal.ofNat_ne_top))
  have hsub := w1p0Submodule_subset_of_isClosed hclosed hv_super_test z.2
  rw [mem_ofPred_eq, W1p.posPart_eq_self_of_ae_nonneg ENNReal.ofNat_ne_top hz_nn] at hsub
  exact hsub

private theorem euclidean_locate_pos_ball {u : W1p mu ⊤ 2}
    (hu_nn : ∀ᵐ x ∂mu, 0 ≤ W1p.value u x) (hu_ne : u ≠ 0) (rad : ℝ) :
    ∃ (k₀ : ℕ) (R₀ : ℝ),
      0 < mu (ball (0 : EuclideanSpace ℝ (Fin N)) (k₀ + 1) ∩ {x | 0 < W1p.value u x}) ∧
      0 < R₀ ∧ rad ≤ R₀ ∧ (k₀ : ℝ) + 1 ≤ 2 * R₀ := by
  have hpos_meas : 0 < mu {x | 0 < W1p.value u x} := by
    by_contra h0
    have hle0 : mu {x | 0 < W1p.value u x} = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
    have hzero : ∀ᵐ x ∂mu, W1p.value u x = 0 := by
      filter_upwards [hu_nn, compl_mem_ae_iff.2 hle0] with x hnn hnp
      exact le_antisymm (not_lt.1 hnp) hnn
    exact hu_ne (W1p.ext_value (Lp.ext (by
      have h0v : W1p.value (0 : W1p mu ⊤ 2) = 0 := by rw [← W1p.valueL_apply, map_zero]
      rw [h0v]
      exact Filter.EventuallyEq.trans (ae_restrict_top_of_ae hzero)
        (Lp.coeFn_zero ℝ 2 (mu.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set _))).symm)))
  have hcov : {x : EuclideanSpace ℝ (Fin N) | 0 < W1p.value u x} ⊆
      ⋃ k : ℕ, ball (0 : EuclideanSpace ℝ (Fin N)) (k + 1) ∩ {x | 0 < W1p.value u x} :=
    fun x hx ↦ by
      obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
      refine mem_iUnion.2 ⟨k, ⟨?_, hx⟩⟩
      simpa [mem_ball, dist_zero_right] using hk.trans (by linarith)
  have hnot_all_zero : ∃ k : ℕ,
      0 < mu (ball (0 : EuclideanSpace ℝ (Fin N)) (k + 1) ∩ {x | 0 < W1p.value u x}) := by
    by_contra hnone
    push Not at hnone
    have hsum0 : mu (⋃ k : ℕ,
        ball (0 : EuclideanSpace ℝ (Fin N)) (k + 1) ∩ {x | 0 < W1p.value u x}) = 0 :=
      measure_iUnion_null fun k ↦ nonpos_iff_eq_zero.1 (hnone k)
    exact hpos_meas.ne' (measure_mono_null hcov hsum0)
  obtain ⟨k₀, hk₀⟩ := hnot_all_zero
  let R₀ : ℝ := max (max rad 1) ((k₀ : ℝ) + 1)
  have hR₀_pos : 0 < R₀ :=
    lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_left _ _))
  have hrad_le_R₀ : rad ≤ R₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hk₀_le_2R₀ : (k₀ : ℝ) + 1 ≤ 2 * R₀ := by
    have : (k₀ : ℝ) + 1 ≤ R₀ := le_max_right _ _
    linarith
  exact ⟨k₀, R₀, hk₀, hR₀_pos, hrad_le_R₀, hk₀_le_2R₀⟩

private theorem euclidean_weakSupersolution_ball_pos_lower_bound_on [Nonempty (Fin N)]
    {r_exp : ℝ≥0} (hr1 : 1 < r_exp) (hrN : (N : ℝ) < 2 * r_exp)
    {q : EuclideanSpace ℝ (Fin N) → ℝ} {u : W1p mu ⊤ 2}
    {rad R₀ : ℝ} {k₀ : ℕ}
    (hk₀ : 0 < mu (ball (0 : EuclideanSpace ℝ (Fin N)) (k₀ + 1) ∩ {x | 0 < W1p.value u x}))
    (hR₀_pos : 0 < R₀) (hrad_le_R₀ : rad ≤ R₀) (hk₀_le_2R₀ : (k₀ : ℝ) + 1 ≤ 2 * R₀)
    (hu_nn : ∀ᵐ x ∂mu, 0 ≤ W1p.value u x)
    (hqR : MemLp (fun x ↦ max (q x) 0) r_exp (mu.restrict (ball 0 (8 * √(N : ℝ) * R₀ + 1))))
    (hsuper : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ),
      (∀ x, 0 ≤ φ x) →
      (∀ x ∉ ball (0 : EuclideanSpace ℝ (Fin N)) (8 * √(N : ℝ) * R₀ + 1), φ x = 0) →
      0 ≤ (∫ x, ⟪W1p.gradient u x, ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ ∂mu) +
        ∫ x, max (q x) 0 * W1p.value u x * φ x ∂mu) :
    ∃ c > 0, ∀ᵐ x ∂mu.restrict (ball 0 rad), c ≤ W1p.value u x := by
  let R : ℝ := 8 * √(N : ℝ) * R₀ + 1
  let B : Opens (EuclideanSpace ℝ (Fin N)) := ⟨ball 0 R, isOpen_ball⟩
  have hNpos : (0 : ℝ) < N :=
    Nat.cast_pos.2 (by simpa [Fintype.card_fin] using Fintype.card_pos (α := Fin N))
  obtain ⟨M₀, w, hM₀_nn, hw_sol, hw_bd⟩ := euclidean_gauge_solve_and_bound hr1 hrN hqR
  obtain ⟨ep, F_u, v, hep_val, hF_val, hv_val, hv_nn, ha_ell, ha_meas, hv_super⟩ :=
    euclidean_gauge_construct hr1 hrN hu_nn hM₀_nn hqR hsuper hw_sol hw_bd
  have huB_nn : ∀ᵐ x ∂mu.restrict B, 0 ≤ W1p.value (W1p.restrictL (le_top : B ≤ ⊤) u) x := by
    filter_upwards [W1p.value_restrictL_ae (le_top : B ≤ ⊤) u,
      ae_restrict_of_ae hu_nn] with x hx hnn
    rw [hx]; exact hnn
  have hball_sub : ball (0 : EuclideanSpace ℝ (Fin N)) (8 * √(Fintype.card (Fin N) : ℝ) * R₀) ⊆
      (B : Set (EuclideanSpace ℝ (Fin N))) := by
    rw [Fintype.card_fin]
    exact ball_subset_ball (by dsimp only [B, Opens.coe_mk, R]; linarith)
  have h2R₀_B : ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R₀) ⊆ (B : Set _) := by
    refine ball_subset_ball ?_
    have hsqrt : (1 : ℝ) ≤ √(N : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hNpos)
    dsimp only [B, Opens.coe_mk, R]
    nlinarith
  exact euclidean_harnack_finish hk₀ hrad_le_R₀ hk₀_le_2R₀ hR₀_pos hball_sub h2R₀_B
    hw_bd huB_nn hep_val hF_val hv_val hv_nn ha_ell ha_meas hv_super

/-- **Local essential positive lower bound for weak supersolutions on `ℝ^N`.**
If `u ∈ W^{1,2}(ℝ^N)` (`N ≥ 1`) is nonnegative a.e., nonzero, and on every ball `B(0, R)` with
`R > 0` there is a local potential `q_loc` with `q_loc⁺ ∈ Lʳ(B(0, R))` (`r > 1`, `2 r > N`) such
that `∫ ⟪∇u, ∇φ⟫ + ∫ q_loc⁺ u φ ≥ 0` for every nonnegative `φ ∈ C_c^∞(ℝ^N)` supported in `B(0, R)`,
then on every ball `B(0, rad)` there exists `c > 0` with `c ≤ u(x)` a.e. -/
theorem W1p.exists_pos_ae_le_value_ball_of_local_weakSupersolution_euclid [Nonempty (Fin N)]
    {r_exp : ℝ≥0} (hr1 : 1 < r_exp) (hrN : (N : ℝ) < 2 * r_exp) {u : W1p mu ⊤ 2}
    (hu_nn : ∀ᵐ x ∂mu, 0 ≤ W1p.value u x) (hu_ne : u ≠ 0)
    (hstep : ∀ R > 0, ∃ q_loc : EuclideanSpace ℝ (Fin N) → ℝ,
      MemLp (fun x ↦ max (q_loc x) 0) r_exp (mu.restrict (ball 0 R)) ∧
      (∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ),
        (∀ x, 0 ≤ φ x) →
        (∀ x ∉ ball (0 : EuclideanSpace ℝ (Fin N)) R, φ x = 0) →
        0 ≤ (∫ x, ⟪W1p.gradient u x,
              ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ ∂mu) +
          ∫ x, max (q_loc x) 0 * W1p.value u x * φ x ∂mu))
    (rad : ℝ) :
    ∃ c > 0, ∀ᵐ x ∂mu.restrict (ball 0 rad), c ≤ W1p.value u x := by
  obtain ⟨k₀, R₀, hk₀, hR₀_pos, hrad_le_R₀, hk₀_le_2R₀⟩ :=
    euclidean_locate_pos_ball hu_nn hu_ne rad
  let R : ℝ := 8 * √(N : ℝ) * R₀ + 1
  obtain ⟨q_loc, hqR, hsuper⟩ := hstep R (by positivity)
  exact euclidean_weakSupersolution_ball_pos_lower_bound_on hr1 hrN
    hk₀ hR₀_pos hrad_le_R₀ hk₀_le_2R₀ hu_nn hqR hsuper

end EuclideanPositivity

end TauCeti
