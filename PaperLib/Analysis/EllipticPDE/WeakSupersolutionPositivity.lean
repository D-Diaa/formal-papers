module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.MaximumPrinciple.GlobalBoundedness
import TauCeti.Analysis.PDE.Regularity.Harnack
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Strong Positivity Dichotomy for Nonnegative Weak Elliptic Supersolutions

Establishes the weak-Harnack strong positivity dichotomy for nonnegative weak supersolutions
`u ∈ W^{1,2}(Ω)` of `-Δu + a(x) u ≥ 0` on an arbitrary preconnected open set `Ω ⊆ ℝ^N`
(`N ≥ 1`), with lower-order potential `a⁺ ∈ Lʳ_loc(Ω)` (`r > 1`, `2r > N`), proved under
standard Lean axioms:

* `EllipticPDE.eq_zero_or_ae_pos_of_nonneg_weakSupersolution`: either `u = 0` in `W^{1,2}(Ω)` or
  `0 < u(x)` almost everywhere on `Ω`.
* `EllipticPDE.ae_pos_of_ne_zero_nonneg_weakSupersolution`: global `a ≥ 0`, `a ∈ Lʳ(Ω)` version
  assuming `u ≠ 0`.
* `EllipticPDE.exists_pos_ae_le_on_compact_of_nonneg_weakSupersolution` and
  `EllipticPDE.exists_pos_ae_le_on_compact_of_ne_zero_nonneg_weakSupersolution`: local uniform
  essential positive lower bounds `0 < c_K ≤ u(x)` a.e. on every compact `K ⊆ Ω`.
* `EllipticPDE.weakSupersolution_ball_const_one_witness` and
  `EllipticPDE.disconnected_weakSupersolution_sharpness_counterexample`: concrete positive domain
  witness on the unit ball in `ℝ²` and disconnected-domain counterexample showing preconnectedness
  cannot be dropped.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace EllipticPDE

open TauCeti

/-! ### Scalar nonlinearities and bounded calculus on `W^{1,2}` -/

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
  simp only [expCompress, expCompressDeriv, ht, ↓reduceIte]
  have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 ht)
  have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have h2 : (t + 1) * Real.exp (-t) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
  exact ⟨by linarith, by linarith [Real.exp_pos (-t)], by linarith, by linarith,
    Real.exp_pos _, he1⟩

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
      · rw [Set.uIcc_of_le ht0] at hs; rw [abs_of_nonneg hs.1, abs_of_nonneg ht0]; exact hs.2
      · rw [Set.uIcc_of_ge ht0] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos ht0]; linarith [hs.1]
    simp [Real.smoothTransition.zero_of_nonpos (by linarith : |s| - (M + 1) ≤ 0)]
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]

private theorem abs_smoothClampId_le {M : ℝ} (hM : 0 ≤ M) (t : ℝ) :
    |smoothClampId M t| ≤ M + 2 := by
  have hnn : ∀ x ≥ 0, 0 ≤ smoothClampId M x ∧ smoothClampId M x ≤ M + 2 := fun x hx ↦ by
    refine ⟨intervalIntegral.integral_nonneg hx fun s _ ↦
      sub_nonneg.2 (Real.smoothTransition.le_one _), ?_⟩
    have hle : ∀ y, 0 ≤ y → y ≤ M + 2 → smoothClampId M y ≤ M + 2 := fun y hy0 hy2 ↦ by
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

private theorem deriv_clampComp_eq_of_abs_le {F : ℝ → ℝ} {M t : ℝ} (ht : |t| ≤ M) :
    deriv (clampComp F M) t = deriv F t :=
  (Filter.EventuallyEq.deriv_eq <| by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
      (show |t| < M + 1 by linarith)] with s hs
    exact clampComp_eq_of_abs_le (le_of_lt hs))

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
    simpa [F, mul_comm] using (((hasDerivAt_id s).const_mul α).exp.sub_const 1).deriv
  have hbound : ∀ s, |s| ≤ M + 2 → |deriv F s| ≤ |α| * Real.exp (|α| * (M + 2)) :=
    fun s hs ↦ by
    rw [hdF, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 <| (le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs (abs_nonneg α))) (abs_nonneg α)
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

/-- Local integrability of `a⁺ u` on `ball x₀ R` when `closedBall x₀ R ⊆ Ω` and
`a⁺ ∈ Lʳ(ball x₀ R)` (`r > 1`, `2 r > dim_ℝ E`). -/
private theorem integrableOn_posPart_mul_value_ball [Nontrivial E] {r_exp : ℝ≥0}
    (hr1 : 1 < r_exp) (hrE : (finrank ℝ E : ℝ) < 2 * r_exp) {a : E → ℝ} {x₀ : E} {R : ℝ}
    (hclosed : closedBall x₀ R ⊆ (Omega : Set E))
    (ha : MemLp (fun x ↦ max (a x) 0) r_exp (mu.restrict (ball x₀ R))) (u : W1p mu Omega 2) :
    Integrable (fun x ↦ max (a x) 0 * W1p.value u x) (mu.restrict (ball x₀ R)) := by
  have hr1R : (1 : ℝ) < r_exp := by exact_mod_cast hr1
  have hrpos : (0 : ℝ) < r_exp := zero_lt_one.trans hr1R
  set sR : ℝ := (r_exp : ℝ) / ((r_exp : ℝ) - 1)
  have hsR_gt : 1 < sR := by rw [one_lt_div (sub_pos.2 hr1R)]; linarith
  let s : ℝ≥0 := sR.toNNReal
  have hs_coe : (s : ℝ) = sR := Real.coe_toNNReal sR (zero_lt_one.trans hsR_gt).le
  have hinv_sum : (r_exp : ℝ)⁻¹ + (s : ℝ)⁻¹ = 1 := by
    rw [hs_coe]; simp only [sR]; field_simp [hrpos.ne', (sub_pos.2 hr1R).ne']; ring
  have hV : IsCompact (closure (ball x₀ R)) :=
    (isCompact_closedBall x₀ R).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hVΩ : closure (ball x₀ R) ⊆ (Omega : Set E) := closure_ball_subset_closedBall.trans hclosed
  have hmem_u : MemLp (W1p.value u) s (mu.restrict (ball x₀ R)) := by
    by_cases hs2 : (s : ℝ) ≤ 2
    · have : IsFiniteMeasure (mu.restrict (ball x₀ R)) :=
        isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
      exact ((Lp.memLp (W1p.value u)).mono_measure
        (Measure.restrict_mono (subset_closure.trans hVΩ) le_rfl)).mono_exponent
        (by exact_mod_cast hs2)
    · have h2s : (2 : ℝ≥0) ≤ s := by exact_mod_cast (le_of_not_ge hs2)
      have hgap : ((2 : ℝ≥0) : ℝ)⁻¹ - (s : ℝ)⁻¹ < (finrank ℝ E : ℝ)⁻¹ := by
        have hNpos : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 finrank_pos
        have hsinv : (s : ℝ)⁻¹ = 1 - (r_exp : ℝ)⁻¹ := by linarith
        rw [hsinv, NNReal.coe_ofNat]
        have h1 : (r_exp : ℝ)⁻¹ < 2 / finrank ℝ E := by
          rw [inv_lt_iff_one_lt_mul₀ hrpos]
          calc (1 : ℝ) = (finrank ℝ E : ℝ) / finrank ℝ E := (div_self hNpos.ne').symm
            _ < (2 * r_exp) / finrank ℝ E := div_lt_div_of_pos_right hrE hNpos
            _ = (2 / finrank ℝ E) * r_exp := by ring
        rcases lt_or_ge (finrank ℝ E : ℝ) 2 with hlt | hge
        · have hN_lt : finrank ℝ E < 2 := by exact_mod_cast hlt
          have hNpos_nat : 0 < finrank ℝ E := finrank_pos
          have hN_eq : finrank ℝ E = 1 := by omega
          rw [hN_eq]; norm_num; linarith [inv_lt_one_of_one_lt₀ hr1R]
        · have h12 : (finrank ℝ E : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos hge
          have h2N : (2 : ℝ) / finrank ℝ E = (finrank ℝ E : ℝ)⁻¹ + (finrank ℝ E : ℝ)⁻¹ := by ring
          linarith
      have : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
      obtain ⟨C, hC⟩ := W1p.exists_eLpNorm_value_le_of_subcritical_gain (μ := mu) (Ω := Omega)
        (q := 2) (s := s) h2s hgap hV hVΩ
      exact (hC u).trans_lt (by finiteness)
  have htrip : ENNReal.HolderTriple (r_exp : ℝ≥0∞) (s : ℝ≥0∞) 1 :=
    ENNReal.HolderTriple.of_toReal (by
      simpa using (show Real.HolderTriple (r_exp : ℝ) (s : ℝ) 1 from
        ⟨by simpa using hinv_sum, hrpos, zero_lt_one.trans (by rwa [hs_coe])⟩))
  simpa [ContinuousLinearMap.mul_apply'] using
    (memLp_one_iff_integrable.1 <| (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 ha hmem_u)

end BoundedCalculus

/-! ### Restriction of weak supersolutions to balls and gauge transformation -/

section LocalSupersolution

variable {N : ℕ} {mu : Measure (EuclideanSpace ℝ (Fin N))} [mu.IsAddHaarMeasure]

private theorem value_restrictL_nonneg {Ω B : Opens (EuclideanSpace ℝ (Fin N))} (hBΩ : B ≤ Ω)
    {u : W1p mu Ω 2} (hu_nn : ∀ᵐ x ∂mu.restrict (Ω : Set _), 0 ≤ W1p.value u x) :
    ∀ᵐ x ∂mu.restrict (B : Set _), 0 ≤ W1p.value (W1p.restrictL hBΩ u) x := by
  filter_upwards [W1p.value_restrictL_ae hBΩ u,
    ae_restrict_of_ae_restrict_of_subset hBΩ hu_nn] with x hx hnn
  rw [hx]; exact hnn

private theorem restrict_weakSupersolution_ball {Ω B : Opens (EuclideanSpace ℝ (Fin N))}
    (hBΩ : B ≤ Ω) {a : EuclideanSpace ℝ (Fin N) → ℝ} {u : W1p mu Ω 2}
    (hsuper : ∀ v : W1p0 mu Ω 2,
      (∀ᵐ x ∂mu.restrict (Ω : Set _), 0 ≤ W1p.value (v : W1p mu Ω 2) x) →
      0 ≤ (∫ x in (Ω : Set _), ⟪W1p.gradient u x, W1p.gradient (v : W1p mu Ω 2) x⟫_ℝ ∂mu) +
          ∫ x in (Ω : Set _), max (a x) 0 * W1p.value u x * W1p.value (v : W1p mu Ω 2) x ∂mu)
    (t : W1p0 mu B 2) (ht : ∀ᵐ x ∂mu.restrict (B : Set _), 0 ≤ W1p.value (t : W1p mu B 2) x) :
    0 ≤ (∫ x in (B : Set _), ⟪W1p.gradient (W1p.restrictL hBΩ u) x,
            W1p.gradient (t : W1p mu B 2) x⟫_ℝ ∂mu) +
        ∫ x in (B : Set _), max (a x) 0 * W1p.value (W1p.restrictL hBΩ u) x *
            W1p.value (t : W1p mu B 2) x ∂mu := by
  let v : W1p0 mu Ω 2 := W1p0.extendByZeroL hBΩ t
  have hv_nn : ∀ᵐ x ∂mu.restrict (Ω : Set _), 0 ≤ W1p.value (v : W1p mu Ω 2) x := by
    rw [show v = W1p0.extendByZeroL hBΩ t from rfl, W1p0.value_extendByZeroL]
    filter_upwards [coeFn_extendByZeroLpₗᵢ ℝ B.isOpen.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hBΩ) (W1p.value (t : W1p mu B 2)),
      ae_restrict_of_ae ((ae_restrict_iff' B.isOpen.measurableSet).1 ht)] with x hx hxt
    rw [hx]
    by_cases hxB : x ∈ (B : Set _)
    · rw [indicator_of_mem hxB]; exact hxt hxB
    · rw [indicator_of_notMem hxB]
  have hs := hsuper v hv_nn
  have hgrad_eq : ∫ x in (Ω : Set _),
      ⟪W1p.gradient u x, W1p.gradient (v : W1p mu Ω 2) x⟫_ℝ ∂mu =
      ∫ x in (B : Set _), ⟪W1p.gradient (W1p.restrictL hBΩ u) x,
        W1p.gradient (t : W1p mu B 2) x⟫_ℝ ∂mu := by
    have he := TauCeti.PDE.energyFormH1_restrictL (fun _ ↦ (1 : Matrix (Fin N) (Fin N) ℝ))
      0 0 hBΩ u t
    rw [TauCeti.PDE.energyFormH1_one_zero_zero_apply,
      TauCeti.PDE.energyFormH1_one_zero_zero_apply] at he
    have hdot₁ : ∫ x in (Ω : Set _), W1p.gradient (v : W1p mu Ω 2) x ⬝ᵥ W1p.gradient u x ∂mu =
        ∫ x in (Ω : Set _), ⟪W1p.gradient u x, W1p.gradient (v : W1p mu Ω 2) x⟫_ℝ ∂mu :=
      integral_congr_ae (Eventually.of_forall fun _ ↦ by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial])
    have hdot₂ : ∫ x in (B : Set _),
        W1p.gradient (t : W1p mu B 2) x ⬝ᵥ W1p.gradient (W1p.restrictL hBΩ u) x ∂mu =
        ∫ x in (B : Set _), ⟪W1p.gradient (W1p.restrictL hBΩ u) x,
          W1p.gradient (t : W1p mu B 2) x⟫_ℝ ∂mu :=
      integral_congr_ae (Eventually.of_forall fun _ ↦ by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial])
    rw [← hdot₁, ← hdot₂]; exact he.symm
  have hpot_eq : ∫ x in (Ω : Set _),
      max (a x) 0 * W1p.value u x * W1p.value (v : W1p mu Ω 2) x ∂mu =
      ∫ x in (B : Set _), max (a x) 0 * W1p.value (W1p.restrictL hBΩ u) x *
        W1p.value (t : W1p mu B 2) x ∂mu := by
    have hv_ind : (W1p.value (v : W1p mu Ω 2) : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[mu.restrict Ω]
        (B : Set _).indicator (W1p.value (t : W1p mu B 2)) := by
      rw [show v = W1p0.extendByZeroL hBΩ t from rfl, W1p0.value_extendByZeroL]
      exact coeFn_extendByZeroLpₗᵢ ℝ B.isOpen.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hBΩ) (W1p.value (t : W1p mu B 2))
    calc ∫ x in (Ω : Set _), max (a x) 0 * W1p.value u x * W1p.value (v : W1p mu Ω 2) x ∂mu
        = ∫ x in (Ω : Set _), (B : Set _).indicator (fun x ↦
            max (a x) 0 * W1p.value u x * W1p.value (t : W1p mu B 2) x) x ∂mu :=
          integral_congr_ae (hv_ind.mono fun x hx ↦ by
            dsimp only; rw [hx]; by_cases hxB : x ∈ (B : Set _) <;> simp [hxB])
      _ = ∫ x in (B : Set _), max (a x) 0 * W1p.value u x * W1p.value (t : W1p mu B 2) x ∂mu := by
          rw [integral_indicator B.isOpen.measurableSet,
            Measure.restrict_restrict B.isOpen.measurableSet,
            inter_eq_left.2 (SetLike.coe_subset_coe.mpr hBΩ)]
      _ = ∫ x in (B : Set _), max (a x) 0 * W1p.value (W1p.restrictL hBΩ u) x *
            W1p.value (t : W1p mu B 2) x ∂mu :=
          integral_congr_ae
            ((W1p.value_restrictL_ae hBΩ u).mono fun x hx ↦ by dsimp only; rw [hx])
  linarith

/-- Algebraic pointwise inequality underlying the gauge transformation `v = e^{+w} F(u)`. -/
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
    field_simp [hem.ne']; ring
  have hnn : 0 ≤ z * em * dF * ‖gu‖ ^ 2 + z * em * F * ‖gw‖ ^ 2 + z * em * qpos * (F - u * dF) :=
    add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hz hem.le) hdF) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (mul_nonneg hz hem.le) hF) (sq_nonneg _)))
      (mul_nonneg (mul_nonneg (mul_nonneg hz hem.le) hq) (sub_nonneg.2 huF))
  linarith

private theorem gauge_pointwise_step {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {uB w em F dF emdF emF z t₁ t₂ qpos : ℝ}
    {guB gw gz gF gdF gv gemdF gemF gt₁ gt₂ gem : V}
    (hq : 0 ≤ qpos) (hnn : 0 ≤ uB) (hz : 0 ≤ z)
    (hemv : em = Real.exp (-1 * w)) (hemg : gem = (-1 * Real.exp (-1 * w)) • gw)
    (hFv : F = expCompress uB) (hFg : gF = expCompressDeriv uB • guB)
    (hdFv : dF = expCompressDeriv uB) (hdFg : gdF = (-expCompressDeriv uB) • guB)
    (hvg : gv = Real.exp w • gF + F • (Real.exp w • gw))
    (hem_dFv : emdF = em * dF) (hem_dFg : gemdF = em • gdF + dF • gem)
    (hem_Fv : emF = em * F) (hem_Fg : gemF = em • gF + F • gem)
    (ht₁v : t₁ = emdF * z) (ht₁g : gt₁ = emdF • gz + z • gemdF)
    (ht₂v : t₂ = emF * z) (ht₂g : gt₂ = emF • gz + z • gemF) :
    (⟪guB, gt₁⟫_ℝ + qpos * uB * t₁) + (⟪gw, gt₂⟫_ℝ - qpos * t₂) ≤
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
    rw [ht₁g, hem_dFv, hem_dFg, hemv, hdFv, hemg, hdFg]; simp only [neg_one_mul]; module
  have ht₂_expr : gt₂ =
      (Real.exp (-w) * expCompress uB) • gz +
      (-(z * Real.exp (-w) * expCompress uB)) • gw +
      (z * Real.exp (-w) * expCompressDeriv uB) • guB := by
    rw [ht₂g, hem_Fv, hem_Fg, hemv, hFv, hemg, hFg]; simp only [neg_one_mul]; module
  rw [ht₁v, hem_dFv, hemv, hdFv, ht₂v, hem_Fv, hemv, hFv, neg_one_mul,
    ht₁_expr, ht₂_expr, hv_expr, he2]
  exact pointwise_gauge_gradient_ineq hF_b.1 hF_b.2.2.2.2.1.le hF_b.2.2.2.1
    (Real.exp_pos (-w)) hz hq

private theorem ball_gauge_super_of_test [Nonempty (Fin N)] {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {r_exp : ℝ≥0} (hr1 : 1 < r_exp) (hrN : (N : ℝ) < 2 * r_exp)
    {a : EuclideanSpace ℝ (Fin N) → ℝ} {u : W1p mu Ω 2}
    {x₀ : EuclideanSpace ℝ (Fin N)} {R M₀ : ℝ}
    {B : Opens (EuclideanSpace ℝ (Fin N))} (hB : B = ⟨ball x₀ R, isOpen_ball⟩)
    (hclosed : closedBall x₀ R ⊆ (Ω : Set _))
    (haR : MemLp (fun x ↦ max (a x) 0) r_exp (mu.restrict (ball x₀ R)))
    (hsuper : ∀ v : W1p0 mu Ω 2,
      (∀ᵐ x ∂mu.restrict (Ω : Set _), 0 ≤ W1p.value (v : W1p mu Ω 2) x) →
      0 ≤ (∫ x in (Ω : Set _),
            ⟪W1p.gradient u x, W1p.gradient (v : W1p mu Ω 2) x⟫_ℝ ∂mu) +
          ∫ x in (Ω : Set _),
            max (a x) 0 * W1p.value u x * W1p.value (v : W1p mu Ω 2) x ∂mu)
    {w : W1p0 mu B 2}
    (hw_sol : ∀ z : W1p0 mu B 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p mu B 2) (z : W1p mu B 2) =
      ∫ x in (B : Set _), max (a x) 0 * W1p.value (z : W1p mu B 2) x ∂mu)
    (hw_bd : ∀ᵐ x ∂mu.restrict (B : Set _), |W1p.value (w : W1p mu B 2) x| ≤ M₀)
    {em F_u v : W1p mu B 2} {hBΩ : B ≤ Ω}
    (huB_nn : ∀ᵐ x ∂mu.restrict (B : Set _), 0 ≤ W1p.value (W1p.restrictL hBΩ u) x)
    (hem_val : ∀ᵐ x ∂mu.restrict (B : Set _),
      W1p.value em x = Real.exp (-1 * W1p.value (w : W1p mu B 2) x))
    (hem_grad : ∀ᵐ x ∂mu.restrict (B : Set _), W1p.gradient em x =
      (-1 * Real.exp (-1 * W1p.value (w : W1p mu B 2) x)) • W1p.gradient (w : W1p mu B 2) x)
    (hF_val : ∀ᵐ x ∂mu.restrict (B : Set _),
      W1p.value F_u x = expCompress (W1p.value (W1p.restrictL hBΩ u) x))
    (hF_grad : ∀ᵐ x ∂mu.restrict (B : Set _), W1p.gradient F_u x =
      expCompressDeriv (W1p.value (W1p.restrictL hBΩ u) x) • W1p.gradient (W1p.restrictL hBΩ u) x)
    (hv_grad : ∀ᵐ x ∂mu.restrict (B : Set _), W1p.gradient v x =
      Real.exp (W1p.value (w : W1p mu B 2) x) • W1p.gradient F_u x +
      W1p.value F_u x • (Real.exp (W1p.value (w : W1p mu B 2) x) •
        W1p.gradient (w : W1p mu B 2) x))
    (φ : 𝓓(B, ℝ)) :
    0 ≤ TauCeti.PDE.energyFormH1
      (fun x ↦ Real.exp (-2 * max (-M₀) (min M₀ (W1p.value (w : W1p mu B 2) x))) •
        (1 : Matrix (Fin N) (Fin N) ℝ))
      0 0 v (W1p.posPart ENNReal.ofNat_ne_top (W1p.ofTestFunctionₗ mu B 2 φ)) := by
  subst hB
  let B : Opens (EuclideanSpace ℝ (Fin N)) := ⟨ball x₀ R, isOpen_ball⟩
  let uB : W1p mu B 2 := W1p.restrictL hBΩ u
  let z : W1p mu B 2 := W1p.posPart ENNReal.ofNat_ne_top (W1p.ofTestFunctionₗ mu B 2 φ)
  have : IsFiniteMeasure (mu.restrict B) := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  let dF_u : W1p mu B 2 := W1p.const 1 - F_u
  have hdF_val : ∀ᵐ x ∂mu.restrict B, W1p.value dF_u x = expCompressDeriv (W1p.value uB x) := by
    have h1 : ∀ᵐ x ∂mu.restrict B, W1p.value (W1p.const 1 : W1p mu B 2) x = 1 := by
      rw [W1p.value_const]; exact Lp.coeFn_const 2 (mu.restrict B) (1 : ℝ)
    filter_upwards [W1p.value_sub_ae (W1p.const 1) F_u, h1, hF_val, huB_nn]
      with x hs h1x hFx hnn
    simp only [dF_u, uB, hs, Pi.sub_apply, h1x, hFx, expCompress, expCompressDeriv, hnn,
      ↓reduceIte]
    ring
  have hdF_grad : ∀ᵐ x ∂mu.restrict B,
      W1p.gradient dF_u x = (-expCompressDeriv (W1p.value uB x)) • W1p.gradient uB x := by
    have hg : W1p.gradient dF_u = -W1p.gradient F_u := by
      simp only [dF_u, W1p.gradient_sub, W1p.gradient_const, zero_sub]
    rw [hg]
    filter_upwards [Lp.coeFn_neg (W1p.gradient F_u), hF_grad] with x hn hFg
    rw [hn, Pi.neg_apply, hFg, neg_smul]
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
  have hSB : S ⊆ ball x₀ R := φ.tsupport_subset
  obtain ⟨Mφ, hMφ⟩ := hS.bddAbove_image φ.continuous.continuousOn
  let K_z : ℝ := max Mφ 0
  have hK_z_nn : 0 ≤ K_z := le_max_right _ _
  have hz_val : ∀ᵐ x ∂mu.restrict B, W1p.value z x = max (φ x) 0 := by
    filter_upwards [Lp.coeFn_posPart (W1p.value (W1p.ofTestFunctionₗ mu B 2 φ)),
      W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := B) (p := 2) φ] with x h1 h2
    change W1p.value (W1p.posPart ENNReal.ofNat_ne_top (W1p.ofTestFunctionₗ mu B 2 φ)) x = _
    rw [W1p.value_posPart, h1, h2]
  have hz_supp : ∀ᵐ x ∂mu.restrict B, x ∉ S → W1p.value z x = 0 :=
    hz_val.mono fun x hx hxS ↦ by rw [hx, image_eq_zero_of_notMem_tsupport hxS, max_self]
  have hz_bd : ∀ᵐ x ∂mu.restrict B, 0 ≤ W1p.value z x ∧ W1p.value z x ≤ K_z :=
    hz_val.mono fun x hx ↦ by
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
  obtain ⟨t₁, ht₁_val, ht₁_grad⟩ := exists_w1pBoundedMul
    (le_trans (sq_nonneg _) (le_max_left _ _))
    (hem_dF_bd.mono fun _ h ↦ h.trans (le_max_left _ _))
    (hz_bd.mono fun _ h ↦ by rw [abs_of_nonneg h.1]; exact h.2.trans (le_max_right _ _))
  obtain ⟨t₂, ht₂_val, ht₂_grad⟩ := exists_w1pBoundedMul
    (le_trans (sq_nonneg _) (le_max_left _ _))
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
  have hsup1 := restrict_weakSupersolution_ball hBΩ hsuper
    ⟨t₁, W1p.mem_w1p0Submodule_of_isCompact ENNReal.ofNat_ne_top hS hSB ht₁_supp⟩
    (ht₁_bd.mono fun _ h ↦ h.1)
  have hsol2 := hw_sol
    ⟨t₂, W1p.mem_w1p0Submodule_of_isCompact ENNReal.ofNat_ne_top hS hSB ht₂_supp⟩
  rw [TauCeti.PDE.energyFormH1_one_zero_zero_apply] at hsol2
  have hsub2 : 0 =
      (∫ x in ball x₀ R, ⟪W1p.gradient (w : W1p mu B 2) x, W1p.gradient t₂ x⟫_ℝ ∂mu) -
      ∫ x in ball x₀ R, max (a x) 0 * W1p.value t₂ x ∂mu := by
    have hdot : ∫ x in ball x₀ R, W1p.gradient t₂ x ⬝ᵥ W1p.gradient (w : W1p mu B 2) x ∂mu =
        ∫ x in ball x₀ R, ⟪W1p.gradient (w : W1p mu B 2) x, W1p.gradient t₂ x⟫_ℝ ∂mu :=
      integral_congr_ae (Eventually.of_forall fun _ ↦ by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial])
    change ∫ x in ball x₀ R, W1p.gradient t₂ x ⬝ᵥ W1p.gradient (w : W1p mu B 2) x ∂mu =
      ∫ x in ball x₀ R, max (a x) 0 * W1p.value t₂ x ∂mu at hsol2
    rw [hdot] at hsol2; exact (sub_eq_zero.2 hsol2).symm
  have henergy_eq : TauCeti.PDE.energyFormH1
      (fun x ↦ Real.exp (-2 * max (-M₀) (min M₀ (W1p.value (w : W1p mu B 2) x))) •
        (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 v z =
      ∫ x in ball x₀ R, Real.exp (-2 * W1p.value (w : W1p mu B 2) x) *
        ⟪W1p.gradient v x, W1p.gradient z x⟫_ℝ ∂mu := by
    rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
    refine integral_congr_ae (hw_bd.mono fun x hx ↦ ?_)
    have hw_cl : max (-M₀) (min M₀ (W1p.value (w : W1p mu B 2) x)) =
        W1p.value (w : W1p mu B 2) x := by
      rw [min_eq_right (abs_le.1 hx).2, max_eq_right (abs_le.1 hx).1]
    dsimp only
    rw [hw_cl, TauCeti.PDE.matrixBilinearForm_smul_apply,
      TauCeti.PDE.matrixBilinearForm_one_apply, real_inner_comm,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hint_u : Integrable (fun x ↦ ⟪W1p.gradient uB x, W1p.gradient t₁ x⟫_ℝ)
      (mu.restrict (ball x₀ R)) :=
    L2.integrable_inner (𝕜 := ℝ) (W1p.gradient uB) (W1p.gradient t₁)
  have hint_qu : Integrable (fun x ↦ max (a x) 0 * W1p.value uB x * W1p.value t₁ x)
      (mu.restrict (ball x₀ R)) := by
    have hrE : (finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) < 2 * r_exp := by
      simpa [finrank_euclideanSpace, Fintype.card_fin] using hrN
    have hqu : Integrable (fun x ↦ max (a x) 0 * W1p.value uB x) (mu.restrict (ball x₀ R)) :=
      (integrableOn_posPart_mul_value_ball hr1 hrE hclosed haR u).congr
        ((W1p.value_restrictL_ae hBΩ u).symm.mono fun x hx ↦ by dsimp only; rw [hx])
    refine (hqu.norm.const_mul (K_w ^ 2 * K_z)).mono'
      (hqu.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (W1p.value t₁))) ?_
    filter_upwards [ht₁_bd] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx.1, mul_comm (K_w ^ 2 * K_z)]
    exact mul_le_mul_of_nonneg_left hx.2 (abs_nonneg _)
  have hint_w : Integrable (fun x ↦ ⟪W1p.gradient (w : W1p mu B 2) x, W1p.gradient t₂ x⟫_ℝ)
      (mu.restrict (ball x₀ R)) :=
    L2.integrable_inner (𝕜 := ℝ) (W1p.gradient (w : W1p mu B 2)) (W1p.gradient t₂)
  have hint_qw : Integrable (fun x ↦ max (a x) 0 * W1p.value t₂ x)
      (mu.restrict (ball x₀ R)) := by
    have hq1 : Integrable (fun x ↦ max (a x) 0) (mu.restrict (ball x₀ R)) :=
      (haR.mono_exponent (by exact_mod_cast hr1.le)).integrable le_rfl
    refine (hq1.const_mul (K_w ^ 2 * K_z)).mono'
      (hq1.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (W1p.value t₂))) ?_
    filter_upwards [ht₂_val, hem_F_bd, hz_bd] with x h1 h2 h3
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right (a x) 0), mul_comm (K_w ^ 2 * K_z),
      h1, abs_mul, abs_of_nonneg h3.1]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h2 h3.2 h3.1 (sq_nonneg _)) (le_max_right _ _)
  have hint_v : Integrable (fun x ↦ Real.exp (-2 * W1p.value (w : W1p mu B 2) x) *
      ⟪W1p.gradient v x, W1p.gradient z x⟫_ℝ) (mu.restrict (ball x₀ R)) := by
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
  have hsum_nn : 0 ≤ ∫ x in ball x₀ R,
      ((⟪W1p.gradient uB x, W1p.gradient t₁ x⟫_ℝ +
          max (a x) 0 * W1p.value uB x * W1p.value t₁ x) +
        (⟪W1p.gradient (w : W1p mu B 2) x, W1p.gradient t₂ x⟫_ℝ -
          max (a x) 0 * W1p.value t₂ x)) ∂mu := by
    have h1 := integral_add (hint_u.add hint_qu) (hint_w.sub hint_qw)
    have h2 := integral_add hint_u hint_qu
    have h3 := integral_sub hint_w hint_qw
    dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3
    dsimp only [B, Opens.coe_mk] at hsup1
    linarith
  have hpt_le :
      (fun x ↦ (⟪W1p.gradient uB x, W1p.gradient t₁ x⟫_ℝ +
          max (a x) 0 * W1p.value uB x * W1p.value t₁ x) +
        (⟪W1p.gradient (w : W1p mu B 2) x, W1p.gradient t₂ x⟫_ℝ - max (a x) 0 * W1p.value t₂ x))
      ≤ᵐ[mu.restrict (ball x₀ R)]
      (fun x ↦ Real.exp (-2 * W1p.value (w : W1p mu B 2) x) *
        ⟪W1p.gradient v x, W1p.gradient z x⟫_ℝ) := by
    filter_upwards [hem_val, hem_grad, hF_val, hF_grad, hdF_val, hdF_grad,
      hv_grad, hem_dF_val, hem_dF_grad, hem_F_val, hem_F_grad, ht₁_val, ht₁_grad, ht₂_val,
      ht₂_grad, huB_nn, hz_bd] with
      x hemv hemg hFv hFg hdFv hdFg hvg hem_dFv hem_dFg hem_Fv hem_Fg
        ht₁v ht₁g ht₂v ht₂g hnn hzb
    exact gauge_pointwise_step (le_max_right _ _) hnn hzb.1 hemv hemg hFv hFg hdFv
      hdFg hvg hem_dFv hem_dFg hem_Fv hem_Fg ht₁v ht₁g ht₂v ht₂g
  exact (hsum_nn.trans (integral_mono_ae ((hint_u.add hint_qu).add (hint_w.sub hint_qw))
    hint_v hpt_le)).trans_eq henergy_eq.symm

private theorem ball_gauge_solve_and_bound [Nonempty (Fin N)]
    {r_exp : ℝ≥0} (hr1 : 1 < r_exp) (hrN : (N : ℝ) < 2 * r_exp)
    {a : EuclideanSpace ℝ (Fin N) → ℝ} {x₀ : EuclideanSpace ℝ (Fin N)} {R : ℝ}
    (haR : MemLp (fun x ↦ max (a x) 0) r_exp (mu.restrict (ball x₀ R))) :
    ∃ (M₀ : ℝ) (w : W1p0 mu ⟨ball x₀ R, isOpen_ball⟩ 2),
      0 ≤ M₀ ∧
      (∀ z : W1p0 mu ⟨ball x₀ R, isOpen_ball⟩ 2,
        TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p mu ⟨ball x₀ R, isOpen_ball⟩ 2)
          (z : W1p mu ⟨ball x₀ R, isOpen_ball⟩ 2) =
        ∫ x in ball x₀ R,
          max (a x) 0 * W1p.value (z : W1p mu ⟨ball x₀ R, isOpen_ball⟩ 2) x ∂mu) ∧
      (∀ᵐ x ∂mu.restrict (ball x₀ R),
        |W1p.value (w : W1p mu ⟨ball x₀ R, isOpen_ball⟩ 2) x| ≤ M₀) := by
  let B : Opens (EuclideanSpace ℝ (Fin N)) := ⟨ball x₀ R, isOpen_ball⟩
  have hBfin : mu B ≠ (∞ : ℝ≥0∞) := measure_ball_lt_top.ne
  have hNpos : (0 : ℝ) < N :=
    Nat.cast_pos.2 (by simpa [Fintype.card_fin] using Fintype.card_pos (α := Fin N))
  have hrn' : (Fintype.card (Fin N) : ℝ) * (2 - r_exp) < 2 * r_exp := by
    rw [Fintype.card_fin]; have hr1R : (1 : ℝ) < r_exp := by exact_mod_cast hr1
    nlinarith [mul_pos hNpos (sub_pos.2 hr1R)]
  have hB_ell := TauCeti.PDE.uniformlyEllipticOn_const_one_one (n := Fin N)
    (B : Set (EuclideanSpace ℝ (Fin N)))
  obtain ⟨w, hw_sol, -⟩ :=
    hB_ell.existsUnique_forall_energyFormH1_eq_setIntegral_of_memLp
      (mu := mu) (Omega := B) (c := 0) (gamma := 0) aestronglyMeasurable_const
      aestronglyMeasurable_const (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) hBfin hr1 hrn' haR
  obtain ⟨C_bd, _, hstamp⟩ := TauCeti.PDE.exists_ae_abs_value_le_mul_div_mul_rpow (ι := Fin N)
    (mu := mu) hr1 (by simpa [Fintype.card_fin] using hrN)
  set M₀ : ℝ := max (C_bd * (eLpNorm (fun x ↦ max (a x) 0) r_exp (mu.restrict B)).toReal / 1 *
    mu.real B ^ (2 / (Fintype.card (Fin N) : ℝ) - (r_exp : ℝ)⁻¹)) 0
  have hw_bd : ∀ᵐ x ∂mu.restrict B, |W1p.value (w : W1p mu B 2) x| ≤ M₀ :=
    (hstamp (Omega := B) (c := 0) (gamma := 0) hBfin hB_ell aestronglyMeasurable_const
      aestronglyMeasurable_const (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) haR hw_sol).mono
      fun _ hx ↦ hx.trans (le_max_left _ _)
  exact ⟨M₀, w, le_max_right _ _, hw_sol, hw_bd⟩

private theorem ball_gauge_construct [Nonempty (Fin N)] {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {r_exp : ℝ≥0} (hr1 : 1 < r_exp) (hrN : (N : ℝ) < 2 * r_exp)
    {a : EuclideanSpace ℝ (Fin N) → ℝ} {u : W1p mu Ω 2}
    {x₀ : EuclideanSpace ℝ (Fin N)} {R M₀ : ℝ}
    (hclosed : closedBall x₀ R ⊆ (Ω : Set _))
    (hu_nn : ∀ᵐ x ∂mu.restrict (Ω : Set _), 0 ≤ W1p.value u x)
    (hM₀_nn : 0 ≤ M₀) (haR : MemLp (fun x ↦ max (a x) 0) r_exp (mu.restrict (ball x₀ R)))
    (hsuper : ∀ v : W1p0 mu Ω 2,
      (∀ᵐ x ∂mu.restrict (Ω : Set _), 0 ≤ W1p.value (v : W1p mu Ω 2) x) →
      0 ≤ (∫ x in (Ω : Set _), ⟪W1p.gradient u x, W1p.gradient (v : W1p mu Ω 2) x⟫_ℝ ∂mu) +
          ∫ x in (Ω : Set _), max (a x) 0 * W1p.value u x * W1p.value (v : W1p mu Ω 2) x ∂mu)
    {w : W1p0 mu ⟨ball x₀ R, isOpen_ball⟩ 2}
    (hw_sol : ∀ z : W1p0 mu ⟨ball x₀ R, isOpen_ball⟩ 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p mu ⟨ball x₀ R, isOpen_ball⟩ 2)
        (z : W1p mu ⟨ball x₀ R, isOpen_ball⟩ 2) =
      ∫ x in ball x₀ R,
        max (a x) 0 * W1p.value (z : W1p mu ⟨ball x₀ R, isOpen_ball⟩ 2) x ∂mu)
    (hw_bd : ∀ᵐ x ∂mu.restrict (ball x₀ R),
      |W1p.value (w : W1p mu ⟨ball x₀ R, isOpen_ball⟩ 2) x| ≤ M₀) :
    let B : Opens (EuclideanSpace ℝ (Fin N)) := ⟨ball x₀ R, isOpen_ball⟩
    let a_ell : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ :=
      fun x ↦ Real.exp (-2 * max (-M₀) (min M₀ (W1p.value (w : W1p mu B 2) x))) •
        (1 : Matrix (Fin N) (Fin N) ℝ)
    ∃ ep F_u v : W1p mu B 2,
      (∀ᵐ x ∂mu.restrict B, W1p.value ep x = Real.exp (1 * W1p.value (w : W1p mu B 2) x)) ∧
      (∀ᵐ x ∂mu.restrict B,
        W1p.value F_u x =
          expCompress (W1p.value (W1p.restrictL (U := B) (ball_subset_closedBall.trans hclosed) u)
            x)) ∧
      (∀ᵐ x ∂mu.restrict B, W1p.value v x = W1p.value ep x * W1p.value F_u x) ∧
      (∀ᵐ x ∂mu.restrict B, 0 ≤ W1p.value v x) ∧
      TauCeti.PDE.UniformlyEllipticOn (B : Set (EuclideanSpace ℝ (Fin N))) a_ell
        (Real.exp (-2 * M₀)) (Real.exp (2 * M₀)) ∧
      AEStronglyMeasurable a_ell (mu.restrict B) ∧
      ∀ z : W1p0 mu B 2,
        (∀ᵐ x ∂mu.restrict B, 0 ≤ W1p.value (z : W1p mu B 2) x) →
        0 ≤ TauCeti.PDE.energyFormH1 a_ell 0 0 v (z : W1p mu B 2) := by
  let B : Opens (EuclideanSpace ℝ (Fin N)) := ⟨ball x₀ R, isOpen_ball⟩
  have hBΩ : B ≤ Ω := ball_subset_closedBall.trans hclosed
  have : IsFiniteMeasure (mu.restrict B) := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  let uB : W1p mu B 2 := W1p.restrictL hBΩ u
  have huB_nn : ∀ᵐ x ∂mu.restrict B, 0 ≤ W1p.value uB x := value_restrictL_nonneg hBΩ hu_nn
  obtain ⟨ep, hep_val, hep_grad⟩ := exists_w1pBoundedExp 1 hM₀_nn (w : W1p mu B 2) hw_bd
  obtain ⟨em, hem_val, hem_grad⟩ := exists_w1pBoundedExp (-1) hM₀_nn (w : W1p mu B 2) hw_bd
  let F_u : W1p mu B 2 := W1p.contDiffComp ENNReal.ofNat_ne_top contDiff_expCompress
    nnnorm_deriv_expCompress_le (by simp [expCompress]) uB
  have hF_val : ∀ᵐ x ∂mu.restrict B, W1p.value F_u x = expCompress (W1p.value uB x) :=
    W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top contDiff_expCompress
      nnnorm_deriv_expCompress_le (by simp [expCompress]) uB
  have hF_grad : ∀ᵐ x ∂mu.restrict B,
      W1p.gradient F_u x = expCompressDeriv (W1p.value uB x) • W1p.gradient uB x := by
    filter_upwards [W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top contDiff_expCompress
      nnnorm_deriv_expCompress_le (by simp [expCompress]) uB] with x hx
    rw [hx, deriv_expCompress_eq]
  let K_w : ℝ := max (Real.exp M₀) 1
  have hK_w_nn : 0 ≤ K_w := le_trans zero_le_one (le_max_right _ _)
  have hep_bd : ∀ᵐ x ∂mu.restrict B, |W1p.value ep x| ≤ K_w := by
    filter_upwards [hep_val, hw_bd] with x h1 h2
    rw [h1, one_mul, abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_exp.2 (le_abs_self _ |>.trans h2)).trans (le_max_left _ _)
  have hF_bd : ∀ᵐ x ∂mu.restrict B, |W1p.value F_u x| ≤ K_w := by
    filter_upwards [hF_val, huB_nn] with x h1 hnn
    have hb := expCompress_bounds hnn; rw [h1, abs_of_nonneg hb.1]
    exact hb.2.1.trans (le_max_right _ _)
  obtain ⟨v, hv_val, hv_grad⟩ := exists_w1pBoundedMul hK_w_nn hep_bd hF_bd
  have hv_nn : ∀ᵐ x ∂mu.restrict B, 0 ≤ W1p.value v x := by
    filter_upwards [hv_val, hep_val, hF_val, huB_nn] with x h1 h2 h3 hnn
    rw [h1, h2, h3]; exact mul_nonneg (Real.exp_pos _).le (expCompress_bounds hnn).1
  let wClamp : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun x ↦ max (-M₀) (min M₀ (W1p.value (w : W1p mu B 2) x))
  let a_ell : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ :=
    fun x ↦ Real.exp (-2 * wClamp x) • (1 : Matrix (Fin N) (Fin N) ℝ)
  have ha_ell : TauCeti.PDE.UniformlyEllipticOn (B : Set (EuclideanSpace ℝ (Fin N))) a_ell
      (Real.exp (-2 * M₀)) (Real.exp (2 * M₀)) := by
    refine TauCeti.PDE.uniformlyEllipticOn_smul_one (B : Set _) (fun x ↦ Real.exp (-2 * wClamp x))
      (Real.exp_pos _) (Real.exp_le_exp.2 (by linarith)) fun {x} _ ↦ ?_
    have h1 : -M₀ ≤ wClamp x := le_max_left _ _
    have h2 : wClamp x ≤ M₀ := max_le (by linarith) (min_le_left _ _)
    exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩
  have ha_meas : AEStronglyMeasurable a_ell (mu.restrict B) := by
    have hwc : AEStronglyMeasurable wClamp (mu.restrict B) :=
      aestronglyMeasurable_const.sup (aestronglyMeasurable_const.inf (Lp.aestronglyMeasurable _))
    exact ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).aestronglyMeasurable.comp_aemeasurable
      hwc.aemeasurable).smul aestronglyMeasurable_const
  have ha_coeff := TauCeti.PDE.memLp_energyIntegrand_of_bounds (mu := mu) (Omega := B)
    (a := a_ell) (b := 0) (c := 0) (beta := 0) (gamma := 0) ha_ell.upper_nonneg ha_meas
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ hx η ξ ↦ ha_ell.upper_bound hx η ξ) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  have hv_grad' : ∀ᵐ x ∂mu.restrict B, W1p.gradient v x =
      Real.exp (W1p.value (w : W1p mu B 2) x) • W1p.gradient F_u x +
      W1p.value F_u x • (Real.exp (W1p.value (w : W1p mu B 2) x) •
        W1p.gradient (w : W1p mu B 2) x) := by
    filter_upwards [hv_grad, hep_val, hep_grad] with x h1 h2 h3
    rw [h1, h2, h3, one_mul, one_mul]
  have hv_super_test : ∀ φ : 𝓓(B, ℝ), 0 ≤ TauCeti.PDE.energyFormH1 a_ell 0 0 v
      (W1p.posPart ENNReal.ofNat_ne_top (W1p.ofTestFunctionₗ mu B 2 φ)) :=
    fun φ ↦ ball_gauge_super_of_test hr1 hrN rfl hclosed haR hsuper
      hw_sol hw_bd huB_nn hem_val hem_grad hF_val hF_grad hv_grad' φ
  refine ⟨ep, F_u, v, hep_val, hF_val, hv_val, hv_nn, ha_ell, ha_meas, fun z hz_nn ↦ ?_⟩
  have hclosed_set : IsClosed {y : W1p mu B 2 |
      0 ≤ TauCeti.PDE.energyFormH1 a_ell 0 0 v (W1p.posPart ENNReal.ofNat_ne_top y)} := by
    simp only [← TauCeti.PDE.energyFormH1L_apply ha_coeff]
    exact isClosed_le continuous_const
      ((TauCeti.PDE.energyFormH1L ha_coeff v).continuous.comp
        (W1p.continuous_posPart ENNReal.ofNat_ne_top))
  have hsub := w1p0Submodule_subset_of_isClosed hclosed_set hv_super_test z.2
  rwa [mem_ofPred_eq, W1p.posPart_eq_self_of_ae_nonneg ENNReal.ofNat_ne_top hz_nn] at hsub

private theorem ball_pos_lower_bound_of_pos_inter [Nonempty (Fin N)]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {r_exp : ℝ≥0} (hr1 : 1 < r_exp)
    (hrN : (N : ℝ) < 2 * r_exp) {a : EuclideanSpace ℝ (Fin N) → ℝ} {u : W1p mu Ω 2}
    {x₀ : EuclideanSpace ℝ (Fin N)} {R : ℝ} (hR : 0 < R)
    (hclosed : closedBall x₀ R ⊆ (Ω : Set _))
    (haR : MemLp (fun x ↦ max (a x) 0) r_exp (mu.restrict (ball x₀ R)))
    (hu_nn : ∀ᵐ x ∂mu.restrict (Ω : Set _), 0 ≤ W1p.value u x)
    (hsuper : ∀ v : W1p0 mu Ω 2,
      (∀ᵐ x ∂mu.restrict (Ω : Set _), 0 ≤ W1p.value (v : W1p mu Ω 2) x) →
      0 ≤ (∫ x in (Ω : Set _), ⟪W1p.gradient u x, W1p.gradient (v : W1p mu Ω 2) x⟫_ℝ ∂mu) +
          ∫ x in (Ω : Set _), max (a x) 0 * W1p.value u x * W1p.value (v : W1p mu Ω 2) x ∂mu)
    (hpos_inter : 0 < mu (ball x₀ (2 * (R / (9 * √(N : ℝ)))) ∩ {x | 0 < W1p.value u x})) :
    ∃ c > 0, ∀ᵐ x ∂mu.restrict (ball x₀ (R / (9 * √(N : ℝ)))), c ≤ W1p.value u x := by
  let B : Opens (EuclideanSpace ℝ (Fin N)) := ⟨ball x₀ R, isOpen_ball⟩
  have hBΩ : B ≤ Ω := ball_subset_closedBall.trans hclosed
  let rad : ℝ := R / (9 * √(N : ℝ))
  have hNpos : (0 : ℝ) < N :=
    Nat.cast_pos.2 (by simpa [Fintype.card_fin] using Fintype.card_pos (α := Fin N))
  have hsqrt : (1 : ℝ) ≤ √(N : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hNpos)
  have hrad_pos : 0 < rad := by positivity
  have hball_sub : ball x₀ (8 * √(Fintype.card (Fin N) : ℝ) * rad) ⊆ (B : Set _) := by
    refine ball_subset_ball ?_; rw [Fintype.card_fin]
    have hsq : √(N : ℝ) ≠ 0 := (zero_lt_one.trans_le hsqrt).ne'
    have hcalc : 8 * √(N : ℝ) * (R / (9 * √(N : ℝ))) = (8 / 9) * R := by field_simp
    dsimp only [rad]; linarith [hcalc]
  have h2r_B : ball x₀ (2 * rad) ⊆ (B : Set _) := by
    refine ball_subset_ball ?_
    have hle : 2 * rad ≤ (2 / 9) * R :=
      (by dsimp only [rad]; ring : 2 * rad = (2 / 9) * R / √(N : ℝ)).trans_le
        ((div_le_div_of_nonneg_left (by positivity) zero_lt_one hsqrt).trans_eq (div_one _))
    linarith
  have hr_B : ball x₀ rad ⊆ (B : Set _) := (ball_subset_ball (by linarith)).trans h2r_B
  obtain ⟨M₀, w, hM₀_nn, hw_sol, hw_bd⟩ := ball_gauge_solve_and_bound hr1 hrN haR
  obtain ⟨ep, F_u, v, hep_val, hF_val, hv_val, hv_nn, ha_ell, ha_meas, hv_super⟩ :=
    ball_gauge_construct hr1 hrN hclosed hu_nn hM₀_nn haR hsuper hw_sol hw_bd
  obtain ⟨p₀, hp₀, hp₀2, C_wh, hC_wh, hwh⟩ :=
    TauCeti.PDE.exists_pos_ae_setAverage_rpow_rpow_inv_le_mul_value (ι := Fin N) (mu := mu)
      (lam := Real.exp (-2 * M₀)) (Lam := Real.exp (2 * M₀))
  have hwh_ball := hwh ha_ell ha_meas hv_super hv_nn hball_sub
  have : IsFiniteMeasure (mu.restrict (ball x₀ (2 * rad))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hv_nn_2r : ∀ᵐ x ∂mu.restrict (ball x₀ (2 * rad)), 0 ≤ W1p.value v x :=
    ae_restrict_of_ae_restrict_of_subset h2r_B hv_nn
  have havg_nn : 0 ≤ ⨍ y in ball x₀ (2 * rad), W1p.value v y ^ p₀ ∂mu :=
    average_nonneg_of_ae (hv_nn_2r.mono fun y hy ↦ Real.rpow_nonneg hy _)
  have huB_nn := value_restrictL_nonneg hBΩ hu_nn
  have havg_ne0 : ⨍ y in ball x₀ (2 * rad), W1p.value v y ^ p₀ ∂mu ≠ 0 := by
    intro h0
    have hv_zero := TauCeti.ae_eq_zero_of_setAverage_rpow_eq_zero hp₀
      ((ENNReal.ofReal_le_ofReal hp₀2).trans_eq (ENNReal.ofReal_ofNat 2))
      (measure_ball_pos mu x₀ (by positivity)).ne' measure_ball_lt_top.ne
      ((Lp.memLp (W1p.value v)).mono_measure (Measure.restrict_mono h2r_B le_rfl)) hv_nn_2r h0
    have hu_zero : ∀ᵐ x ∂mu.restrict (ball x₀ (2 * rad)), W1p.value u x ≤ 0 := by
      filter_upwards [hv_zero, ae_restrict_of_ae_restrict_of_subset h2r_B hv_val,
        ae_restrict_of_ae_restrict_of_subset h2r_B hep_val,
        ae_restrict_of_ae_restrict_of_subset h2r_B hF_val,
        ae_restrict_of_ae_restrict_of_subset h2r_B (W1p.value_restrictL_ae hBΩ u),
        ae_restrict_of_ae_restrict_of_subset h2r_B huB_nn] with
        x hv0 hvv hev hFv hur hnn
      rw [hvv, hev, hFv, hur] at hv0
      rcases mul_eq_zero.1 hv0 with hexp0 | hF0
      · exact absurd hexp0 (Real.exp_pos _).ne'
      · rw [hur] at hnn; simp only [expCompress, hnn, ↓reduceIte] at hF0
        by_contra hgt; push Not at hgt; linarith [Real.exp_lt_one_iff.2 (neg_lt_zero.2 hgt)]
    have hae := (ae_restrict_iff' isOpen_ball.measurableSet).1 hu_zero
    exact hpos_inter.ne' (measure_mono_null (fun _ hx ↦ not_imp.2 ⟨hx.1, not_le.2 hx.2⟩)
      (ae_iff.1 hae))
  let c_v : ℝ := (⨍ y in ball x₀ (2 * rad), W1p.value v y ^ p₀ ∂mu) ^ p₀⁻¹ / C_wh
  have hc_v_pos : 0 < c_v :=
    div_pos (Real.rpow_pos_of_pos (lt_of_le_of_ne havg_nn havg_ne0.symm) _) hC_wh
  refine ⟨c_v / Real.exp M₀, div_pos hc_v_pos (Real.exp_pos M₀), ?_⟩
  filter_upwards [hwh_ball, ae_restrict_of_ae_restrict_of_subset hr_B hv_val,
    ae_restrict_of_ae_restrict_of_subset hr_B hep_val,
    ae_restrict_of_ae_restrict_of_subset hr_B hF_val,
    ae_restrict_of_ae_restrict_of_subset hr_B hw_bd,
    ae_restrict_of_ae_restrict_of_subset hr_B (W1p.value_restrictL_ae hBΩ u),
    ae_restrict_of_ae_restrict_of_subset hr_B huB_nn] with
    x hwhx hvv hev hFv hwx hur hnn
  have hv_ge : c_v ≤ W1p.value v x := (div_le_iff₀' hC_wh).2 hwhx
  have hep_le : Real.exp (1 * W1p.value (w : W1p mu B 2) x) ≤ Real.exp M₀ :=
    Real.exp_le_exp.2 (by rw [one_mul]; exact (abs_le.1 hwx).2)
  have hFu_ge : c_v / Real.exp M₀ ≤ expCompress (W1p.value (W1p.restrictL hBΩ u) x) := by
    rw [hvv, hev, hFv] at hv_ge; rw [div_le_iff₀ (Real.exp_pos M₀)]
    exact hv_ge.trans ((mul_le_mul_of_nonneg_right hep_le (expCompress_bounds hnn).1).trans_eq
      (mul_comm _ _))
  rw [hur] at hFu_ge hnn; exact hFu_ge.trans (expCompress_bounds hnn).2.2.1

end LocalSupersolution

/-! ### Open-disjoint dichotomy and main positivity theorems -/

section MainTheorems

private theorem ae_restrict_of_ball_cover {N : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin N))}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {P : EuclideanSpace ℝ (Fin N) → Prop}
    (hcover : ∀ x ∈ (Ω : Set _), ∃ r > 0, ball x r ⊆ (Ω : Set _) ∧
      ∀ᵐ y ∂mu.restrict (ball x r), P y) :
    ∀ᵐ y ∂mu.restrict (Ω : Set _), P y := by
  let ℬ : Set (Set (EuclideanSpace ℝ (Fin N))) :=
    {s | IsOpen s ∧ s ⊆ (Ω : Set _) ∧ ∀ᵐ y ∂mu.restrict s, P y}
  obtain ⟨C, hCc, hCB, hCs⟩ := isOpen_sUnion_countable ℬ fun s hs ↦ hs.1
  have hU : ⋃₀ ℬ = (Ω : Set _) :=
    Subset.antisymm (sUnion_subset fun _ hs ↦ hs.2.1) fun x hx ↦
      let ⟨r, hr, hrΩ, hrP⟩ := hcover x hx
      ⟨ball x r, ⟨isOpen_ball, hrΩ, hrP⟩, mem_ball_self hr⟩
  rw [hU] at hCs; rw [ae_restrict_iff' Ω.isOpen.measurableSet, ae_iff]
  have hnull : mu (⋃ s ∈ C, (s ∩ {y | ¬ P y})) = 0 :=
    (measure_biUnion_null_iff hCc).2 fun s hs ↦
      measure_mono_null (fun _ hy ↦ not_imp.2 ⟨hy.1, hy.2⟩)
        (ae_iff.1 ((ae_restrict_iff' (hCB hs).1.measurableSet).1 (hCB hs).2.2))
  refine measure_mono_null (fun y hy ↦ ?_) hnull
  rw [mem_ofPred_eq, not_imp] at hy
  obtain ⟨s, hsC, hys⟩ := hCs.symm ▸ hy.1
  exact mem_biUnion hsC ⟨hys, hy.2⟩

private theorem eq_zero_of_ae_value_eq_zero {N : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin N))} [mu.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {u : W1p mu Ω 2}
    (hzero : ∀ᵐ x ∂mu.restrict (Ω : Set _), W1p.value u x = 0) : u = 0 := by
  refine W1p.ext_value (Lp.ext ?_)
  have h0v : ⇑(W1p.value (0 : W1p mu Ω 2)) =ᵐ[mu.restrict (Ω : Set _)] 0 := by
    rw [← W1p.valueL_apply, map_zero]; exact Lp.coeFn_zero ℝ 2 (mu.restrict (Ω : Set _))
  filter_upwards [hzero, h0v] with x hx h0x; exact hx.trans h0x.symm

private theorem weakSupersolution_of_nonneg_memLp {N : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin N))} [mu.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {r : ℝ≥0} {a : EuclideanSpace ℝ (Fin N) → ℝ}
    (ha_nn : ∀ᵐ x ∂mu.restrict (Ω : Set _), 0 ≤ a x)
    (ha_mem : MemLp a r (mu.restrict (Ω : Set _))) {u : W1p mu Ω 2}
    (hsuper_a : ∀ v : W1p0 mu Ω 2,
      (∀ᵐ x ∂mu.restrict (Ω : Set _), 0 ≤ W1p.value (v : W1p mu Ω 2) x) →
      0 ≤ (∫ x in (Ω : Set _), ⟪W1p.gradient u x, W1p.gradient (v : W1p mu Ω 2) x⟫_ℝ ∂mu) +
          ∫ x in (Ω : Set _), a x * W1p.value u x * W1p.value (v : W1p mu Ω 2) x ∂mu) :
    (∀ x₀ R, 0 < R → ball x₀ R ⊆ (Ω : Set _) →
      MemLp (fun x ↦ max (a x) 0) r (mu.restrict (ball x₀ R))) ∧
    (∀ v : W1p0 mu Ω 2,
      (∀ᵐ x ∂mu.restrict (Ω : Set _), 0 ≤ W1p.value (v : W1p mu Ω 2) x) →
      0 ≤ (∫ x in (Ω : Set _), ⟪W1p.gradient u x, W1p.gradient (v : W1p mu Ω 2) x⟫_ℝ ∂mu) +
          ∫ x in (Ω : Set _),
            max (a x) 0 * W1p.value u x * W1p.value (v : W1p mu Ω 2) x ∂mu) := by
  refine ⟨fun x₀ R _ hsub ↦ (ha_mem.mono_measure (Measure.restrict_mono hsub le_rfl)).ae_eq
    ((ae_restrict_of_ae_restrict_of_subset hsub ha_nn).mono fun x hx ↦ (max_eq_left hx).symm),
    fun v hv ↦ ?_⟩
  have heq : ∫ x in (Ω : Set _), max (a x) 0 * W1p.value u x * W1p.value (v : W1p mu Ω 2) x ∂mu =
      ∫ x in (Ω : Set _), a x * W1p.value u x * W1p.value (v : W1p mu Ω 2) x ∂mu :=
    integral_congr_ae (ha_nn.mono fun x hx ↦ by dsimp only; rw [max_eq_left hx])
  rw [heq]; exact hsuper_a v hv

private theorem posSet_zeroSet_dichotomy {N : ℕ} [Nonempty (Fin N)]
    {mu : Measure (EuclideanSpace ℝ (Fin N))} [mu.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {r : ℝ≥0} (hr₁ : 1 < r) (hrN : (N : ℝ) < 2 * r)
    {a : EuclideanSpace ℝ (Fin N) → ℝ}
    (ha_loc : ∀ x₀ R, 0 < R → ball x₀ R ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) →
      MemLp (fun x ↦ max (a x) 0) r (mu.restrict (ball x₀ R)))
    {u : W1p mu Ω 2}
    (hu_nn : ∀ᵐ x ∂mu.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ W1p.value u x)
    (hsuper : ∀ v : W1p0 mu Ω 2,
      (∀ᵐ x ∂mu.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        0 ≤ W1p.value (v : W1p mu Ω 2) x) →
      0 ≤ (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            ⟪W1p.gradient u x, W1p.gradient (v : W1p mu Ω 2) x⟫_ℝ ∂mu) +
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            max (a x) 0 * W1p.value u x * W1p.value (v : W1p mu Ω 2) x ∂mu) :
    ((Ω : Set _) ⊆ {x ∈ (Ω : Set _) | ∃ rad > 0, ball x rad ⊆ (Ω : Set _) ∧
      ∃ c > 0, ∀ᵐ y ∂mu.restrict (ball x rad), c ≤ W1p.value u y}) ∨
    ((Ω : Set _) ⊆ {x ∈ (Ω : Set _) | ∃ rad > 0, ball x rad ⊆ (Ω : Set _) ∧
      ∀ᵐ y ∂mu.restrict (ball x rad), W1p.value u y = 0}) := by
  let PosSet : Set (EuclideanSpace ℝ (Fin N)) :=
    {x ∈ (Ω : Set _) | ∃ rad > 0, ball x rad ⊆ (Ω : Set _) ∧
      ∃ c > 0, ∀ᵐ y ∂mu.restrict (ball x rad), c ≤ W1p.value u y}
  let ZeroSet : Set (EuclideanSpace ℝ (Fin N)) :=
    {x ∈ (Ω : Set _) | ∃ rad > 0, ball x rad ⊆ (Ω : Set _) ∧
      ∀ᵐ y ∂mu.restrict (ball x rad), W1p.value u y = 0}
  have hsub_ball {x z : EuclideanSpace ℝ (Fin N)} {rad : ℝ}
      (hz : z ∈ ball x rad) : ball z (rad - dist z x) ⊆ ball x rad := fun y hy ↦ by
    rw [mem_ball] at hy ⊢; linarith [dist_triangle y z x]
  have hPosOpen : IsOpen PosSet := by
    rw [isOpen_iff_mem_nhds]; rintro x ⟨_, rad, hrad, hradΩ, c, hc, hball⟩
    exact Metric.mem_nhds_iff.2 ⟨rad, hrad, fun z hz ↦
      ⟨hradΩ hz, rad - dist z x, sub_pos.2 (mem_ball.1 hz), (hsub_ball hz).trans hradΩ,
        c, hc, ae_restrict_of_ae_restrict_of_subset (hsub_ball hz) hball⟩⟩
  have hZeroOpen : IsOpen ZeroSet := by
    rw [isOpen_iff_mem_nhds]; rintro x ⟨_, rad, hrad, hradΩ, hball⟩
    exact Metric.mem_nhds_iff.2 ⟨rad, hrad, fun z hz ↦
      ⟨hradΩ hz, rad - dist z x, sub_pos.2 (mem_ball.1 hz), (hsub_ball hz).trans hradΩ,
        ae_restrict_of_ae_restrict_of_subset (hsub_ball hz) hball⟩⟩
  have hDisj : Disjoint PosSet ZeroSet := by
    rw [Set.disjoint_left]; rintro x ⟨_, r₁, hr₁p, _, c, hc, h1⟩ ⟨_, r₂, hr₂p, _, h2⟩
    have : (ae (mu.restrict (ball x (min r₁ r₂)))).NeBot :=
      ae_restrict_neBot.2 (Metric.measure_ball_pos mu x (lt_min hr₁p hr₂p)).ne'
    obtain ⟨y, hy1, hy2⟩ :=
      ((ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (min_le_left _ _)) h1).and
        (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (min_le_right _ _)) h2)).exists
    linarith
  have hCov : (Ω : Set _) ⊆ PosSet ∪ ZeroSet := by
    intro x₀ hx₀
    obtain ⟨R_big, hR_big, hR_big_sub⟩ := Metric.isOpen_iff.1 Ω.isOpen x₀ hx₀
    let R := R_big / 2
    have hR : 0 < R := half_pos hR_big
    have hclosed : closedBall x₀ R ⊆ (Ω : Set _) :=
      (closedBall_subset_ball (half_lt_self hR_big)).trans hR_big_sub
    have haR : MemLp (fun x ↦ max (a x) 0) r (mu.restrict (ball x₀ R)) :=
      ha_loc x₀ R hR (ball_subset_closedBall.trans hclosed)
    let r_wh := R / (9 * √(N : ℝ))
    have hNpos : (0 : ℝ) < N :=
      Nat.cast_pos.2 (by simpa [Fintype.card_fin] using Fintype.card_pos (α := Fin N))
    have hsqrt : (1 : ℝ) ≤ √(N : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hNpos)
    have hr_wh_pos : 0 < r_wh := by positivity
    have h2r_sub : ball x₀ (2 * r_wh) ⊆ (Ω : Set _) := by
      refine (ball_subset_ball ?_).trans (ball_subset_closedBall.trans hclosed)
      exact (by dsimp only [r_wh]; ring : 2 * r_wh = (2 / 9) * R / √(N : ℝ)).trans_le
        (((div_le_div_of_nonneg_left (by positivity) zero_lt_one hsqrt).trans_eq
          (div_one _)).trans (by linarith))
    by_cases hzero : ∀ᵐ y ∂mu.restrict (ball x₀ (2 * r_wh)), W1p.value u y = 0
    · exact Or.inr ⟨hx₀, 2 * r_wh, by positivity, h2r_sub, hzero⟩
    · refine Or.inl ⟨hx₀, r_wh, hr_wh_pos, (ball_subset_ball (by linarith)).trans h2r_sub, ?_⟩
      have hpos_inter : 0 < mu (ball x₀ (2 * r_wh) ∩ {x | 0 < W1p.value u x}) := by
        by_contra h0
        have hle0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
        have hae_le : ∀ᵐ y ∂mu.restrict (ball x₀ (2 * r_wh)), W1p.value u y ≤ 0 := by
          rw [ae_restrict_iff' isOpen_ball.measurableSet, ae_iff]
          exact measure_mono_null
            (fun y hy ↦ by rw [mem_ofPred_eq, not_imp, not_le] at hy; exact hy) hle0
        exact hzero ((ae_restrict_of_ae_restrict_of_subset h2r_sub hu_nn).and hae_le |>.mono
          fun _ h ↦ le_antisymm h.2 h.1)
      exact ball_pos_lower_bound_of_pos_inter hr₁ hrN hR hclosed haR hu_nn hsuper hpos_inter
  exact hconn.subset_or_subset hPosOpen hZeroOpen hDisj hCov

/-- **Strong positivity dichotomy for nonnegative weak supersolutions.**
On any preconnected open set `Ω ⊆ ℝ^N` (`N ≥ 1`), if `u ∈ W^{1,2}(Ω)` is nonnegative a.e. and
satisfies the weak supersolution inequality `∫_Ω ⟪∇u, ∇v⟫ + ∫_Ω a⁺ u v ≥ 0` for all nonnegative
`v ∈ W^{1,2}_0(Ω)` with `a⁺ ∈ Lʳ_loc(Ω)` (`r > 1`, `2r > N`), then either `u = 0` in `W^{1,2}(Ω)`
or `0 < u(x)` almost everywhere on `Ω`. -/
theorem eq_zero_or_ae_pos_of_nonneg_weakSupersolution
    {N : ℕ} [Nonempty (Fin N)] {mu : Measure (EuclideanSpace ℝ (Fin N))} [mu.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {r : ℝ≥0} (hr₁ : 1 < r) (hrN : (N : ℝ) < 2 * r)
    {a : EuclideanSpace ℝ (Fin N) → ℝ}
    (ha_loc : ∀ x₀ R, 0 < R → ball x₀ R ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) →
      MemLp (fun x ↦ max (a x) 0) r (mu.restrict (ball x₀ R)))
    {u : TauCeti.W1p mu Ω 2}
    (hu_nn : ∀ᵐ x ∂mu.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ TauCeti.W1p.value u x)
    (hsuper : ∀ v : TauCeti.W1p0 mu Ω 2,
      (∀ᵐ x ∂mu.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        0 ≤ TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2) x) →
      0 ≤ (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient (v : TauCeti.W1p mu Ω 2) x⟫_ℝ ∂mu) +
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            max (a x) 0 * TauCeti.W1p.value u x *
              TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2) x ∂mu) :
    u = 0 ∨ ∀ᵐ x ∂mu.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      0 < TauCeti.W1p.value u x := by
  rcases posSet_zeroSet_dichotomy hconn hr₁ hrN ha_loc hu_nn hsuper with hPos | hZero
  · refine Or.inr (ae_restrict_of_ball_cover fun x hx ↦ ?_)
    obtain ⟨_, rad, hrad, hradΩ, c, hc, hball⟩ := hPos hx
    exact ⟨rad, hrad, hradΩ, hball.mono fun _ hy ↦ hc.trans_le hy⟩
  · exact Or.inl (eq_zero_of_ae_value_eq_zero (ae_restrict_of_ball_cover fun x hx ↦ (hZero hx).2))

/-- **Strict a.e. positivity for nonzero nonnegative weak supersolutions (global coefficient).**
On any preconnected open set `Ω ⊆ ℝ^N` (`N ≥ 1`), if `u ∈ W^{1,2}(Ω)` is nonnegative a.e.,
nonzero, and satisfies `∫_Ω ⟪∇u, ∇v⟫ + ∫_Ω a u v ≥ 0` for all nonnegative `v ∈ W^{1,2}_0(Ω)` with
`0 ≤ a` a.e. and `a ∈ Lʳ(Ω)` (`r > 1`, `2r > N`), then `0 < u(x)` a.e. on `Ω`. -/
theorem ae_pos_of_ne_zero_nonneg_weakSupersolution
    {N : ℕ} [Nonempty (Fin N)] {mu : Measure (EuclideanSpace ℝ (Fin N))} [mu.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {r : ℝ≥0} (hr₁ : 1 < r) (hrN : (N : ℝ) < 2 * r)
    {a : EuclideanSpace ℝ (Fin N) → ℝ}
    (ha_nn : ∀ᵐ x ∂mu.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ a x)
    (ha_mem : MemLp a r (mu.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {u : TauCeti.W1p mu Ω 2}
    (hu_nn : ∀ᵐ x ∂mu.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ TauCeti.W1p.value u x)
    (hu_ne : u ≠ 0)
    (hsuper_a : ∀ v : TauCeti.W1p0 mu Ω 2,
      (∀ᵐ x ∂mu.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        0 ≤ TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2) x) →
      0 ≤ (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient (v : TauCeti.W1p mu Ω 2) x⟫_ℝ ∂mu) +
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            a x * TauCeti.W1p.value u x *
              TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2) x ∂mu) :
    ∀ᵐ x ∂mu.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 < TauCeti.W1p.value u x :=
  have ⟨ha_loc, hsuper⟩ := weakSupersolution_of_nonneg_memLp ha_nn ha_mem hsuper_a
  (eq_zero_or_ae_pos_of_nonneg_weakSupersolution hconn hr₁ hrN ha_loc hu_nn hsuper).resolve_left
    hu_ne

/-- **Uniform essential positive lower bound on compact subsets.**
Under the hypotheses of `eq_zero_or_ae_pos_of_nonneg_weakSupersolution` with `u ≠ 0`, for every
compact set `K ⊆ Ω` there exists a constant `c > 0` such that `c ≤ u(x)` almost everywhere on `K`.
-/
theorem exists_pos_ae_le_on_compact_of_nonneg_weakSupersolution
    {N : ℕ} [Nonempty (Fin N)] {mu : Measure (EuclideanSpace ℝ (Fin N))} [mu.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {r : ℝ≥0} (hr₁ : 1 < r) (hrN : (N : ℝ) < 2 * r)
    {a : EuclideanSpace ℝ (Fin N) → ℝ}
    (ha_loc : ∀ x₀ R, 0 < R → ball x₀ R ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) →
      MemLp (fun x ↦ max (a x) 0) r (mu.restrict (ball x₀ R)))
    {u : TauCeti.W1p mu Ω 2}
    (hu_nn : ∀ᵐ x ∂mu.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ TauCeti.W1p.value u x)
    (hu_ne : u ≠ 0)
    (hsuper : ∀ v : TauCeti.W1p0 mu Ω 2,
      (∀ᵐ x ∂mu.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        0 ≤ TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2) x) →
      0 ≤ (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient (v : TauCeti.W1p mu Ω 2) x⟫_ℝ ∂mu) +
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            max (a x) 0 * TauCeti.W1p.value u x *
              TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2) x ∂mu)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K)
    (hKΩ : K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ c > 0, ∀ᵐ x ∂mu.restrict K, c ≤ TauCeti.W1p.value u x := by
  have hPos : (Ω : Set _) ⊆ {x ∈ (Ω : Set _) | ∃ rad > 0, ball x rad ⊆ (Ω : Set _) ∧
      ∃ c > 0, ∀ᵐ y ∂mu.restrict (ball x rad), c ≤ W1p.value u y} := by
    rcases posSet_zeroSet_dichotomy hconn hr₁ hrN ha_loc hu_nn hsuper with hP | hZ
    · exact hP
    · exact absurd (eq_zero_of_ae_value_eq_zero
        (ae_restrict_of_ball_cover fun x hx ↦ (hZ hx).2)) hu_ne
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, by simp⟩
  have hcover : ∀ x ∈ K, ∃ rad > 0, ∃ c > 0, ∀ᵐ y ∂mu.restrict (ball x rad), c ≤ W1p.value u y :=
    fun x hx ↦ let ⟨_, rad, hrad, _, c, hc, hball⟩ := hPos (hKΩ hx); ⟨rad, hrad, c, hc, hball⟩
  choose rad hrad_pos c hc_pos hball using fun x : K ↦ hcover x.1 x.2
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K ↦ ball x.1 (rad x))
    (fun _ ↦ isOpen_ball) fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hrad_pos ⟨y, hy⟩)⟩
  have ht_ne : t.Nonempty := by
    obtain ⟨y, hy⟩ := hKne; obtain ⟨x, hx, _⟩ := mem_iUnion₂.1 (ht hy); exact ⟨x, hx⟩
  let c₀ : ℝ := t.inf' ht_ne c
  refine ⟨c₀, (Finset.lt_inf'_iff ht_ne).2 fun x _ ↦ hc_pos x, ?_⟩
  rw [ae_restrict_iff' hK.measurableSet, ae_iff]
  have hnull : mu (⋃ x ∈ t, (ball (x : EuclideanSpace ℝ (Fin N)) (rad x) ∩
      {y | ¬ c₀ ≤ W1p.value u y})) = 0 :=
    (measure_biUnion_null_iff t.countable_toSet).2 fun x hx ↦
      measure_mono_null (fun _ hy ↦ not_imp.2 ⟨hy.1, hy.2⟩)
        (ae_iff.1 ((ae_restrict_iff' isOpen_ball.measurableSet).1
          ((hball x).mono fun _ hy ↦ (Finset.inf'_le c hx).trans hy)))
  refine measure_mono_null (fun y hy ↦ ?_) hnull
  rw [mem_ofPred_eq, not_imp] at hy
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht hy.1)
  exact mem_biUnion hx ⟨hyx, hy.2⟩

/-- **Uniform essential positive lower bound on compact subsets (global coefficient).**
Global `0 ≤ a` a.e., `a ∈ Lʳ(Ω)` version of
`exists_pos_ae_le_on_compact_of_nonneg_weakSupersolution`. -/
theorem exists_pos_ae_le_on_compact_of_ne_zero_nonneg_weakSupersolution
    {N : ℕ} [Nonempty (Fin N)] {mu : Measure (EuclideanSpace ℝ (Fin N))} [mu.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {r : ℝ≥0} (hr₁ : 1 < r) (hrN : (N : ℝ) < 2 * r)
    {a : EuclideanSpace ℝ (Fin N) → ℝ}
    (ha_nn : ∀ᵐ x ∂mu.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ a x)
    (ha_mem : MemLp a r (mu.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {u : TauCeti.W1p mu Ω 2}
    (hu_nn : ∀ᵐ x ∂mu.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ TauCeti.W1p.value u x)
    (hu_ne : u ≠ 0)
    (hsuper_a : ∀ v : TauCeti.W1p0 mu Ω 2,
      (∀ᵐ x ∂mu.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        0 ≤ TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2) x) →
      0 ≤ (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient (v : TauCeti.W1p mu Ω 2) x⟫_ℝ ∂mu) +
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            a x * TauCeti.W1p.value u x *
              TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2) x ∂mu)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K)
    (hKΩ : K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ c > 0, ∀ᵐ x ∂mu.restrict K, c ≤ TauCeti.W1p.value u x :=
  have ⟨ha_loc, hsuper⟩ := weakSupersolution_of_nonneg_memLp ha_nn ha_mem hsuper_a
  exists_pos_ae_le_on_compact_of_nonneg_weakSupersolution hconn hr₁ hrN ha_loc hu_nn hu_ne
    hsuper hK hKΩ

end MainTheorems

/-! ### Positive witness and disconnected sharpness counterexample -/

section Witnesses

/-- **Positive unit-ball witness in `ℝ²`.**
On the unit ball `B(0, 1) ⊂ ℝ²` with potential `a ≡ 1` and `r = 2`, the constant Sobolev function
`u = 1 ∈ W^{1,2}(B(0, 1))` satisfies all hypotheses of
`ae_pos_of_ne_zero_nonneg_weakSupersolution` and is strictly positive almost everywhere. -/
theorem weakSupersolution_ball_const_one_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    let u : TauCeti.W1p volume Ω 2 :=
      @TauCeti.W1p.const (EuclideanSpace ℝ (Fin 2)) _ _ volume Ω 2 _ _ _ _ _ _ hfin 1
    let a : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))), 0 ≤ a x) ∧
      MemLp a (2 : ℝ≥0) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        0 ≤ TauCeti.W1p.value u x) ∧
      u ≠ 0 ∧
      (∀ v : TauCeti.W1p0 volume Ω 2,
        (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          0 ≤ TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x) →
        0 ≤ (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
              ⟪TauCeti.W1p.gradient u x,
                TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x⟫_ℝ) +
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
              a x * TauCeti.W1p.value u x *
                TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        0 < TauCeti.W1p.value u x) := by
  dsimp only
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
  let S_Ω : Set (EuclideanSpace ℝ (Fin 2)) := Ω
  let hfin : IsFiniteMeasure (volume.restrict S_Ω) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have : IsFiniteMeasure (volume.restrict S_Ω) := hfin
  let u : TauCeti.W1p volume Ω 2 :=
    @TauCeti.W1p.const (EuclideanSpace ℝ (Fin 2)) _ _ volume Ω 2 _ _ _ _ _ _ hfin 1
  let a : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
  have hconn : IsPreconnected S_Ω := (convex_ball 0 1).isPreconnected
  have ha_nn : ∀ᵐ x ∂volume.restrict S_Ω, 0 ≤ a x := Eventually.of_forall fun _ ↦ zero_le_one
  have ha_mem : MemLp a (2 : ℝ≥0) (volume.restrict S_Ω) := memLp_const 1
  have hu_one : ∀ᵐ x ∂volume.restrict S_Ω, W1p.value u x = 1 := by
    rw [show u = W1p.const 1 from rfl, W1p.value_const]
    exact Lp.coeFn_const 2 (volume.restrict S_Ω) (1 : ℝ)
  have hu_nn : ∀ᵐ x ∂volume.restrict S_Ω, 0 ≤ W1p.value u x :=
    hu_one.mono fun _ hx ↦ by rw [hx]; exact zero_le_one
  have hu_ne : u ≠ 0 := by
    intro h0
    have : (ae (volume.restrict S_Ω)).NeBot :=
      ae_restrict_neBot.2 (Metric.measure_ball_pos volume 0 one_pos).ne'
    have hval0 : W1p.value u = 0 :=
      (congrArg W1p.value h0).trans (by rw [← W1p.valueL_apply, map_zero])
    have hzero : ∀ᵐ x ∂volume.restrict S_Ω, W1p.value u x = 0 :=
      (Lp.coeFn_zero ℝ 2 (volume.restrict S_Ω)).mono fun x hx ↦
        (congrFun (congrArg (fun f : Lp ℝ 2 _ ↦ (f : EuclideanSpace ℝ (Fin 2) → ℝ)) hval0)
          x).trans hx
    obtain ⟨x, h1, h2⟩ := (hu_one.and hzero).exists; linarith
  have hsuper : ∀ v : W1p0 volume Ω 2,
      (∀ᵐ x ∂volume.restrict S_Ω, 0 ≤ W1p.value (v : W1p volume Ω 2) x) →
      0 ≤ (∫ x in S_Ω, ⟪W1p.gradient u x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) +
          ∫ x in S_Ω, a x * W1p.value u x * W1p.value (v : W1p volume Ω 2) x := by
    intro v hv
    have hg0 : W1p.gradient u = 0 := by rw [show u = W1p.const 1 from rfl, W1p.gradient_const]
    have hg0' : (W1p.gradient u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[
        volume.restrict S_Ω] 0 := by
      rw [hg0]; exact Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict S_Ω)
    have hint1 : ∫ x in S_Ω, ⟪W1p.gradient u x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ = 0 := by
      calc ∫ x in S_Ω, ⟪W1p.gradient u x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ
          = ∫ _x in S_Ω, (0 : ℝ) := integral_congr_ae (hg0'.mono fun x hx ↦ by
              dsimp only; rw [hx, Pi.zero_apply, inner_zero_left])
        _ = 0 := by simp
    have hint2 : 0 ≤ ∫ x in S_Ω, a x * W1p.value u x * W1p.value (v : W1p volume Ω 2) x :=
      integral_nonneg_of_ae (hu_one.and hv |>.mono fun x ⟨hx, hvx⟩ ↦ by
        simp only [a, hx, mul_one, one_mul]; exact hvx)
    linarith
  exact ⟨hconn, ha_nn, ha_mem, hu_nn, hu_ne, hsuper,
    ae_pos_of_ne_zero_nonneg_weakSupersolution hconn (by norm_num) (by norm_num)
      ha_nn ha_mem hu_nn hu_ne hsuper⟩

/-- **Sharpness counterexample for preconnectedness.**
On the disconnected union `Ω = B(-3 e₀, 1) ∪ B(3 e₀, 1) ⊂ ℝ²`, the indicator of the left ball
represents a nonzero nonnegative `u ∈ W^{1,2}(Ω)` solving `-Δu = 0` (`a ≡ 0`), yet `u = 0` a.e.
on the right ball, so `0 < u` a.e. on `Ω` fails. -/
theorem disconnected_weakSupersolution_sharpness_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let B_L : Set (EuclideanSpace ℝ (Fin 2)) := ball (-3 • e₀) 1
    let B_R : Set (EuclideanSpace ℝ (Fin 2)) := ball (3 • e₀) 1
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨B_L ∪ B_R, isOpen_ball.union isOpen_ball⟩
    ∃ u : TauCeti.W1p volume Ω 2,
      ¬ IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        TauCeti.W1p.value u x = B_L.indicator (fun _ ↦ (1 : ℝ)) x) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        0 ≤ TauCeti.W1p.value u x) ∧
      u ≠ 0 ∧
      (∀ v : TauCeti.W1p0 volume Ω 2,
        (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          0 ≤ TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x) →
        0 ≤ (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
              ⟪TauCeti.W1p.gradient u x,
                TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x⟫_ℝ) +
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
              max ((0 : ℝ)) 0 * TauCeti.W1p.value u x *
                TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x) ∧
      (∀ᵐ x ∂volume.restrict B_R, TauCeti.W1p.value u x = 0) ∧
      ¬ (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        0 < TauCeti.W1p.value u x) := by
  dsimp only
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let B_L : Set (EuclideanSpace ℝ (Fin 2)) := ball (-3 • e₀) 1
  let B_R : Set (EuclideanSpace ℝ (Fin 2)) := ball (3 • e₀) 1
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨B_L ∪ B_R, isOpen_ball.union isOpen_ball⟩
  let S_Ω : Set (EuclideanSpace ℝ (Fin 2)) := Ω
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hdist : dist (-3 • e₀) (3 • e₀) = 6 := by
    rw [dist_eq_norm, show -3 • e₀ - 3 • e₀ = (-6 : ℝ) • e₀ by module,
      norm_smul, he₀, mul_one, Real.norm_eq_abs]; norm_num
  have hdisj : Disjoint B_L B_R := by
    rw [Set.disjoint_left]; intro x hxL hxR
    have h1 := mem_ball.1 hxL; have h2 := mem_ball.1 hxR
    linarith [dist_triangle (-3 • e₀) x (3 • e₀), dist_comm x (-3 • e₀)]
  have hnot_conn : ¬ IsPreconnected S_Ω := by
    intro hconn
    rcases hconn.subset_or_subset isOpen_ball isOpen_ball hdisj (Subset.rfl : B_L ∪ B_R ⊆ _) with
      hsubL | hsubR
    · exact Set.disjoint_left.1 hdisj (hsubL (Or.inr (mem_ball_self one_pos)))
        (mem_ball_self one_pos)
    · exact Set.disjoint_left.1 hdisj (mem_ball_self one_pos)
        (hsubR (Or.inl (mem_ball_self one_pos)))
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := B_L.indicator (fun _ ↦ (1 : ℝ))
  have hf_locL {x} (hx : x ∈ B_L) : f =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hx) fun _ hy ↦ indicator_of_mem hy _
  have hf_locR {x} (hx : x ∈ B_R) : f =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hx) fun _ hy ↦
      indicator_of_notMem (Set.disjoint_right.1 hdisj hy) _
  have hf_cd : ContDiffOn ℝ 1 f S_Ω := fun x hx ↦ by
    rcases hx with hxL | hxR
    · exact (contDiffAt_const.congr_of_eventuallyEq (hf_locL hxL)).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq (hf_locR hxR)).contDiffWithinAt
  have hΩ_fin : volume S_Ω < ⊤ :=
    (measure_union_le B_L B_R).trans_lt (ENNReal.add_lt_top.2
      ⟨measure_ball_lt_top, measure_ball_lt_top⟩)
  have : IsFiniteMeasure (volume.restrict S_Ω) := isFiniteMeasure_restrict.2 hΩ_fin.ne
  have hf_mem : MemLp f 2 (volume.restrict S_Ω) :=
    MemLp.of_bound (measurable_const.indicator isOpen_ball.measurableSet).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ B_L <;> simp [f, hx])
  have hgrad_zero : ∀ x ∈ S_Ω, ∇ f x = 0 := fun x hx ↦ by
    have hfd0 : fderiv ℝ f x = 0 := by
      rcases hx with hxL | hxR
      · rw [(hf_locL hxL).fderiv_eq]; exact fderiv_const_apply 1
      · rw [(hf_locR hxR).fderiv_eq]; exact fderiv_const_apply 0
    simp [gradient, hfd0]
  have hgrad_mem : MemLp (∇ f) 2 (volume.restrict S_Ω) :=
    (MemLp.zero : MemLp (0 : EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict S_Ω)).ae_eq
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ (hgrad_zero x hx).symm)
  obtain ⟨u, hu_val, hu_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn hf_cd hf_mem hgrad_mem
  have hu_nn : ∀ᵐ x ∂volume.restrict S_Ω, 0 ≤ W1p.value u x :=
    hu_val.mono fun x hx ↦ by rw [hx]; by_cases hxL : x ∈ B_L <;> simp [f, hxL]
  have hu_ne : u ≠ 0 := by
    intro h0
    have hval0 : W1p.value u = 0 :=
      (congrArg W1p.value h0).trans (by rw [← W1p.valueL_apply, map_zero])
    have hzero : ∀ᵐ x ∂volume.restrict S_Ω, W1p.value u x = 0 :=
      (Lp.coeFn_zero ℝ 2 (volume.restrict S_Ω)).mono fun x hx ↦
        (congrFun (congrArg (fun f : Lp ℝ 2 _ ↦ (f : EuclideanSpace ℝ (Fin 2) → ℝ)) hval0)
          x).trans hx
    have : (ae (volume.restrict B_L)).NeBot :=
      ae_restrict_neBot.2 (Metric.measure_ball_pos volume _ one_pos).ne'
    have hL : B_L ⊆ S_Ω := subset_union_left
    obtain ⟨x, hx1, hx2, hxL⟩ :=
      ((ae_restrict_of_ae_restrict_of_subset hL hu_val).and
        ((ae_restrict_of_ae_restrict_of_subset hL hzero).and
          (ae_restrict_mem isOpen_ball.measurableSet))).exists
    simp only [f, indicator_of_mem hxL] at hx1; linarith
  have hsuper : ∀ v : W1p0 volume Ω 2,
      (∀ᵐ x ∂volume.restrict S_Ω, 0 ≤ W1p.value (v : W1p volume Ω 2) x) →
      0 ≤ (∫ x in S_Ω, ⟪W1p.gradient u x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) +
          ∫ x in S_Ω, max ((0 : ℝ)) 0 * W1p.value u x * W1p.value (v : W1p volume Ω 2) x := by
    intro v _
    have hint1 : ∫ x in S_Ω, ⟪W1p.gradient u x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ = 0 := by
      calc ∫ x in S_Ω, ⟪W1p.gradient u x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ
          = ∫ _x in S_Ω, (0 : ℝ) := integral_congr_ae (by
            filter_upwards [hu_grad, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hmx
            rw [hx, hgrad_zero x hmx, inner_zero_left])
        _ = 0 := by simp
    simp only [max_self, zero_mul, integral_zero, add_zero, hint1, le_refl]
  have hu_BR : ∀ᵐ x ∂volume.restrict B_R, W1p.value u x = 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (subset_union_right : B_R ⊆ _) hu_val,
      ae_restrict_mem isOpen_ball.measurableSet] with x hx hxR
    rw [hx]; exact indicator_of_notMem (Set.disjoint_right.1 hdisj hxR) _
  have hnot_pos : ¬ (∀ᵐ x ∂volume.restrict S_Ω, 0 < W1p.value u x) := by
    intro hpos
    have : (ae (volume.restrict B_R)).NeBot :=
      ae_restrict_neBot.2 (Metric.measure_ball_pos volume _ one_pos).ne'
    obtain ⟨x, hx0, hxpos⟩ := (hu_BR.and
      (ae_restrict_of_ae_restrict_of_subset (subset_union_right : B_R ⊆ _) hpos)).exists
    linarith
  exact ⟨u, hnot_conn, hu_val, hu_nn, hu_ne, hsuper, hu_BR, hnot_pos⟩

end Witnesses

end EllipticPDE

end
