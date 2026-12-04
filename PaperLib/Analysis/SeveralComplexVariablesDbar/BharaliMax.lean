module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.NoellCalculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Perspective Regularized Maximum for Homogeneous Plurisubharmonic Gluing

Constructs a `C^∞` convex regularized positive-part function `smoothPosPart : ℝ → ℝ` obtained by
integrating the symmetric transition function `smoothPosSlope u := Real.smoothTransition ((u+1)/2)`,
and the associated homogeneous perspective smooth maximum

`perspMax η a b s z := b z + η * s z * smoothPosPart ((a z - b z) / (η * s z))`.

Because `Real.smoothTransition (1 - x) = 1 - Real.smoothTransition x`, `smoothPosPart` satisfies:
* `smoothPosPart t = 0` for `t ≤ -1`;
* `smoothPosPart t = t` for `1 ≤ t`;
* `max t 0 ≤ smoothPosPart t ≤ max t 0 + 1 / 2` for all `t : ℝ`;
* `smoothPosPart t - t * smoothPosSlope t ≥ 0` for all `t : ℝ`.

Consequently, at any point `z` where `a, b, s` are `C^2` and `0 < η * s z`, the Levi form of
`perspMax η a b s` obeys the exact identity

`(leviForm (perspMax η a b s) z v v).re =`
`  (1 - g'(u)) * (leviForm b).re + g'(u) * (leviForm a).re`
`  + (g(u) - u * g'(u)) * η * (leviForm s).re`
`  + (1 / 4) * (η * s z) * g''(u) * (|du(v)|^2 + |du(Iv)|^2)`,

which is nonnegative whenever `a, b, s` have nonnegative Levi forms and `0 < η`, `0 < s z`.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff Real

namespace Complex

public section

/-- Symmetric `C^∞` transition function equal to `0` on `(-∞, -1]` and `1` on `[1, ∞)`. -/
noncomputable def smoothPosSlope (u : ℝ) : ℝ :=
  Real.smoothTransition ((u + 1) / 2)

theorem smoothPosSlope_eq_zero {u : ℝ} (hu : u ≤ -1) : smoothPosSlope u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem smoothPosSlope_eq_one {u : ℝ} (hu : 1 ≤ u) : smoothPosSlope u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem smoothPosSlope_nonneg (u : ℝ) : 0 ≤ smoothPosSlope u :=
  Real.smoothTransition.nonneg _

theorem smoothPosSlope_le_one (u : ℝ) : smoothPosSlope u ≤ 1 :=
  Real.smoothTransition.le_one _

theorem smoothPosSlope_neg (u : ℝ) : smoothPosSlope (-u) = 1 - smoothPosSlope u := by
  unfold smoothPosSlope
  have h1 : (-u + 1) / 2 = 1 - (u + 1) / 2 := by ring
  rw [h1]
  set x : ℝ := (u + 1) / 2
  unfold Real.smoothTransition
  have hsub : 1 - (1 - x) = x := by ring
  rw [hsub]
  have hd1 : 0 < expNegInvGlue x + expNegInvGlue (1 - x) := Real.smoothTransition.pos_denom x
  have hd2 : 0 < expNegInvGlue (1 - x) + expNegInvGlue x := by linarith
  field_simp [hd1.ne', hd2.ne']
  ring

theorem monotone_smoothPosSlope : Monotone smoothPosSlope := fun _ _ hxy ↦
  Real.smoothTransition.monotone (by linarith)

theorem contDiff_smoothPosSlope : ContDiff ℝ ∞ smoothPosSlope :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    ((contDiff_id.add contDiff_const).div_const 2)

theorem continuous_smoothPosSlope : Continuous smoothPosSlope :=
  contDiff_smoothPosSlope.continuous

theorem deriv_smoothPosSlope_nonneg (u : ℝ) : 0 ≤ deriv smoothPosSlope u :=
  monotone_smoothPosSlope.deriv_nonneg

/-- Smooth convex approximation to `t ↦ max t 0` agreeing identically with `0` on `(-∞, -1]`
and with `t` on `[1, ∞)`. -/
noncomputable def smoothPosPart (t : ℝ) : ℝ :=
  ∫ u in (-1 : ℝ)..t, smoothPosSlope u

theorem hasDerivAt_smoothPosPart (t : ℝ) :
    HasDerivAt smoothPosPart (smoothPosSlope t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (continuous_smoothPosSlope.intervalIntegrable (-1) t)
    (continuous_smoothPosSlope.stronglyMeasurableAtFilter volume (𝓝 t))
    continuous_smoothPosSlope.continuousAt

theorem deriv_smoothPosPart (t : ℝ) : deriv smoothPosPart t = smoothPosSlope t :=
  (hasDerivAt_smoothPosPart t).deriv

theorem iteratedDeriv_two_smoothPosPart (t : ℝ) :
    iteratedDeriv 2 smoothPosPart t = deriv smoothPosSlope t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv smoothPosPart = smoothPosSlope from funext deriv_smoothPosPart]

theorem iteratedDeriv_two_smoothPosPart_nonneg (t : ℝ) :
    0 ≤ iteratedDeriv 2 smoothPosPart t := by
  rw [iteratedDeriv_two_smoothPosPart]
  exact deriv_smoothPosSlope_nonneg t

theorem contDiff_smoothPosPart : ContDiff ℝ ∞ smoothPosPart := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_smoothPosPart t).differentiableAt, ?_⟩
  rw [show deriv smoothPosPart = smoothPosSlope from funext deriv_smoothPosPart]
  exact contDiff_smoothPosSlope

theorem monotone_smoothPosPart : Monotone smoothPosPart :=
  monotone_of_deriv_nonneg (fun t ↦ (hasDerivAt_smoothPosPart t).differentiableAt) fun t ↦ by
    rw [deriv_smoothPosPart]; exact smoothPosSlope_nonneg t

theorem smoothPosPart_eq_zero {t : ℝ} (ht : t ≤ -1) : smoothPosPart t = 0 := by
  unfold smoothPosPart
  have hzero : EqOn smoothPosSlope (fun _ ↦ (0 : ℝ)) (uIcc (-1) t) := fun u hu ↦ by
    have hu_le : u ≤ max (-1) t := (mem_uIcc.mp hu).elim
      (fun h ↦ h.2.trans (le_max_right _ _)) (fun h ↦ h.2.trans (le_max_left _ _))
    exact smoothPosSlope_eq_zero (hu_le.trans (max_le le_rfl ht))
  rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]

@[simp] theorem smoothPosPart_one : smoothPosPart 1 = 1 := by
  have hneg : ∫ u in (-1 : ℝ)..1, smoothPosSlope (-u) =
      ∫ u in (-1 : ℝ)..1, smoothPosSlope u := by
    have := intervalIntegral.integral_comp_neg (f := smoothPosSlope) (a := (-1 : ℝ)) (b := 1)
    simpa only [neg_neg] using this
  have hsum : (∫ u in (-1 : ℝ)..1, smoothPosSlope u) +
      (∫ u in (-1 : ℝ)..1, smoothPosSlope (-u)) = 2 := by
    have hint1 : IntervalIntegrable smoothPosSlope volume (-1) 1 :=
      continuous_smoothPosSlope.intervalIntegrable (-1) 1
    have hint2 : IntervalIntegrable (fun u ↦ smoothPosSlope (-u)) volume (-1) 1 :=
      (continuous_smoothPosSlope.comp continuous_neg).intervalIntegrable (-1) 1
    rw [← intervalIntegral.integral_add hint1 hint2]
    have hcongr : EqOn (fun u ↦ smoothPosSlope u + smoothPosSlope (-u)) (fun _ ↦ (1 : ℝ))
        (uIcc (-1) 1) := fun u _ ↦ by dsimp only; rw [smoothPosSlope_neg]; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
    norm_num
  unfold smoothPosPart
  linarith

theorem smoothPosPart_eq_self {t : ℝ} (ht : 1 ≤ t) : smoothPosPart t = t := by
  unfold smoothPosPart
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (continuous_smoothPosSlope.intervalIntegrable (-1) 1)
    (continuous_smoothPosSlope.intervalIntegrable 1 t)]
  have h1 : ∫ u in (-1 : ℝ)..1, smoothPosSlope u = 1 := smoothPosPart_one
  have hcongr : EqOn smoothPosSlope (fun _ ↦ (1 : ℝ)) (uIcc 1 t) := fun u hu ↦ by
    have hu_ge : min 1 t ≤ u := (mem_uIcc.mp hu).elim
      (fun h ↦ (min_le_left _ _).trans h.1) (fun h ↦ (min_le_right _ _).trans h.1)
    exact smoothPosSlope_eq_one ((le_min le_rfl ht).trans hu_ge)
  rw [h1, intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem smoothPosPart_sub_eq_integral (a b : ℝ) :
    smoothPosPart b - smoothPosPart a = ∫ u in a..b, smoothPosSlope u := by
  unfold smoothPosPart
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (continuous_smoothPosSlope.intervalIntegrable (μ := volume) (-1) a)
    (continuous_smoothPosSlope.intervalIntegrable (μ := volume) a b)
  linarith

theorem le_smoothPosPart (t : ℝ) : max t 0 ≤ smoothPosPart t := by
  refine max_le ?_ ?_
  · rcases le_or_gt 1 t with ht | ht
    · rw [smoothPosPart_eq_self ht]
    · have hdiff := smoothPosPart_sub_eq_integral t 1
      rw [smoothPosPart_one] at hdiff
      have hle : ∫ u in t..1, smoothPosSlope u ≤ ∫ _u in t..1, (1 : ℝ) :=
        intervalIntegral.integral_mono_on ht.le
          (continuous_smoothPosSlope.intervalIntegrable t 1)
          intervalIntegrable_const fun u _ ↦ smoothPosSlope_le_one u
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle
      linarith
  · rcases le_or_gt t (-1) with ht | ht
    · rw [smoothPosPart_eq_zero ht]
    · exact intervalIntegral.integral_nonneg ht.le fun u _ ↦ smoothPosSlope_nonneg u

theorem smoothPosPart_zero_le_half : smoothPosPart 0 ≤ 1 / 2 := by
  unfold smoothPosPart
  have hhalf : ∀ u ∈ Icc (-1 : ℝ) 0, smoothPosSlope u ≤ 1 / 2 := fun u hu ↦ by
    have hle : smoothPosSlope u ≤ smoothPosSlope (-u) :=
      monotone_smoothPosSlope (by linarith [hu.2])
    rw [smoothPosSlope_neg] at hle
    linarith
  have hle : ∫ u in (-1 : ℝ)..0, smoothPosSlope u ≤ ∫ _u in (-1 : ℝ)..0, (1 / 2 : ℝ) :=
    intervalIntegral.integral_mono_on (by norm_num)
      (continuous_smoothPosSlope.intervalIntegrable (-1) 0)
      intervalIntegrable_const hhalf
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  linarith

theorem smoothPosPart_le (t : ℝ) : smoothPosPart t ≤ max t 0 + 1 / 2 := by
  rcases le_or_gt t 0 with ht | ht
  · have h1 : smoothPosPart t ≤ smoothPosPart 0 := monotone_smoothPosPart ht
    have h2 : smoothPosPart 0 ≤ 1 / 2 := smoothPosPart_zero_le_half
    have h3 : 0 ≤ max t 0 := le_max_right t 0
    linarith
  · have hdiff := smoothPosPart_sub_eq_integral 0 t
    have hle : ∫ u in (0 : ℝ)..t, smoothPosSlope u ≤ ∫ _u in (0 : ℝ)..t, (1 : ℝ) :=
      intervalIntegral.integral_mono_on ht.le
        (continuous_smoothPosSlope.intervalIntegrable 0 t)
        intervalIntegrable_const fun u _ ↦ smoothPosSlope_le_one u
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hle
    have h0 := smoothPosPart_zero_le_half
    have hmax : t ≤ max t 0 := le_max_left t 0
    linarith

theorem smoothPosPart_sub_mul_slope_nonneg (t : ℝ) :
    0 ≤ smoothPosPart t - t * smoothPosSlope t := by
  let F : ℝ → ℝ := fun u ↦ smoothPosPart u - u * smoothPosSlope u
  have hF_deriv : ∀ u : ℝ, HasDerivAt F (-u * deriv smoothPosSlope u) u := fun u ↦ by
    have hs : HasDerivAt smoothPosSlope (deriv smoothPosSlope u) u :=
      (contDiff_smoothPosSlope.differentiable (by simp)).differentiableAt.hasDerivAt
    have h1 := (hasDerivAt_smoothPosPart u).fun_sub ((hasDerivAt_id u).fun_mul hs)
    simp only [id_eq] at h1
    exact h1.congr_deriv (by ring)
  have hF_diff : Differentiable ℝ F := fun u ↦ (hF_deriv u).differentiableAt
  rcases le_or_gt t 0 with ht | ht
  · rcases le_or_gt t (-1) with ht1 | ht1
    · rw [smoothPosPart_eq_zero ht1, smoothPosSlope_eq_zero ht1]; ring_nf; rfl
    · have hmono : MonotoneOn F (Iic (0 : ℝ)) :=
        monotoneOn_of_deriv_nonneg (convex_Iic 0) hF_diff.continuous.continuousOn
          hF_diff.differentiableOn fun u hu ↦ by
            rw [(hF_deriv u).deriv]
            have hu0 : u ≤ 0 := (interior_subset hu)
            exact mul_nonneg (neg_nonneg.mpr hu0) (deriv_smoothPosSlope_nonneg u)
      have h0 : F (-1) = 0 := by
        simp only [F, smoothPosPart_eq_zero le_rfl, smoothPosSlope_eq_zero le_rfl]; ring
      rw [← h0]
      exact hmono (by norm_num : (-1 : ℝ) ∈ Iic 0) ht ht1.le
  · rcases le_or_gt 1 t with ht1 | ht1
    · rw [smoothPosPart_eq_self ht1, smoothPosSlope_eq_one ht1]; ring_nf; rfl
    · have hanti : AntitoneOn F (Ici (0 : ℝ)) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0) hF_diff.continuous.continuousOn
          hF_diff.differentiableOn fun u hu ↦ by
            rw [(hF_deriv u).deriv]
            have hu0 : 0 ≤ u := (interior_subset hu)
            exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu0)
              (deriv_smoothPosSlope_nonneg u)
      have h1 : F 1 = 0 := by
        simp only [F, smoothPosPart_eq_self le_rfl, smoothPosSlope_eq_one le_rfl]; ring
      rw [← h1]
      exact hanti ht.le (by norm_num : (1 : ℝ) ∈ Ici 0) ht1.le

/-- Perspective smooth maximum of `a` and `b` with positive weight `η * s`. -/
noncomputable def perspMax {E : Type*} (η : ℝ) (a b s : E → ℝ) (z : E) : ℝ :=
  b z + η * s z * smoothPosPart ((a z - b z) / (η * s z))

theorem perspMax_scale {E : Type*} {η c : ℝ} (hc : 0 < c) {a b s : E → ℝ} {z z' : E}
    (ha : a z' = c * a z) (hb : b z' = c * b z) (hs : s z' = c * s z) :
    perspMax η a b s z' = c * perspMax η a b s z := by
  unfold perspMax
  rw [ha, hb, hs]
  have hdiv : (c * a z - c * b z) / (η * (c * s z)) = (a z - b z) / (η * s z) := by
    rw [← mul_sub, mul_left_comm, mul_div_mul_left _ _ hc.ne']
  rw [hdiv]
  ring

theorem perspMax_eq_right {E : Type*} {η : ℝ} {a b s : E → ℝ} {z : E}
    (hσ : 0 < η * s z) (h : a z - b z ≤ -(η * s z)) :
    perspMax η a b s z = b z := by
  unfold perspMax
  have hle : (a z - b z) / (η * s z) ≤ -1 := by
    rw [div_le_iff₀ hσ]; linarith
  rw [smoothPosPart_eq_zero hle, mul_zero, add_zero]

theorem perspMax_eq_left {E : Type*} {η : ℝ} {a b s : E → ℝ} {z : E}
    (hσ : 0 < η * s z) (h : η * s z ≤ a z - b z) :
    perspMax η a b s z = a z := by
  unfold perspMax
  have hge : 1 ≤ (a z - b z) / (η * s z) := by
    rw [le_div_iff₀ hσ]; linarith
  rw [smoothPosPart_eq_self hge, mul_div_cancel₀ _ hσ.ne']
  ring

theorem max_le_perspMax {E : Type*} {η : ℝ} {a b s : E → ℝ} {z : E}
    (hσ : 0 < η * s z) : max (a z) (b z) ≤ perspMax η a b s z := by
  unfold perspMax
  have h := mul_le_mul_of_nonneg_left (le_smoothPosPart ((a z - b z) / (η * s z))) hσ.le
  rw [mul_max_of_nonneg _ _ hσ.le, mul_div_cancel₀ _ hσ.ne', mul_zero] at h
  rcases le_or_gt (a z) (b z) with hab | hab
  · rw [max_eq_right hab]; linarith [le_max_right (a z - b z) 0]
  · rw [max_eq_left hab.le]; linarith [le_max_left (a z - b z) 0]

theorem perspMax_le_max_add {E : Type*} {η : ℝ} {a b s : E → ℝ} {z : E}
    (hσ : 0 < η * s z) :
    perspMax η a b s z ≤ max (a z) (b z) + (1 / 2) * (η * s z) := by
  unfold perspMax
  have h := mul_le_mul_of_nonneg_left (smoothPosPart_le ((a z - b z) / (η * s z))) hσ.le
  rw [mul_add, mul_max_of_nonneg _ _ hσ.le, mul_div_cancel₀ _ hσ.ne', mul_zero] at h
  rcases le_or_gt (a z) (b z) with hab | hab
  · rw [max_eq_right hab, max_eq_right (by linarith : a z - b z ≤ 0)] at *
    linarith
  · rw [max_eq_left hab.le, max_eq_left (by linarith : 0 ≤ a z - b z)] at *
    linarith

theorem contDiffAt_perspMax {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} (hn : n ≤ ∞) {η : ℝ} {a b s : E → ℝ} {z : E}
    (ha : ContDiffAt ℝ n a z) (hb : ContDiffAt ℝ n b z) (hs : ContDiffAt ℝ n s z)
    (hσ : η * s z ≠ 0) :
    ContDiffAt ℝ n (perspMax η a b s) z := by
  have hσ_cd : ContDiffAt ℝ n (fun w ↦ η * s w) z := contDiffAt_const.mul hs
  have hu_cd : ContDiffAt ℝ n (fun w ↦ (a w - b w) / (η * s w)) z :=
    (ha.sub hb).div hσ_cd hσ
  have hg_cd : ContDiffAt ℝ n (fun w ↦ smoothPosPart ((a w - b w) / (η * s w))) z :=
    (contDiff_smoothPosPart.of_le hn).contDiffAt.comp z hu_cd
  exact hb.add (hσ_cd.mul hg_cd)

theorem contDiffOn_perspMax {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} (hn : n ≤ ∞) {η : ℝ} {a b s : E → ℝ} {U : Set E}
    (ha : ContDiffOn ℝ n a U) (hb : ContDiffOn ℝ n b U) (hs : ContDiffOn ℝ n s U)
    (hσ : ∀ z ∈ U, η * s z ≠ 0) :
    ContDiffOn ℝ n (perspMax η a b s) U := by
  have hσ_cd : ContDiffOn ℝ n (fun w ↦ η * s w) U := contDiffOn_const.mul hs
  have hu_cd : ContDiffOn ℝ n (fun w ↦ (a w - b w) / (η * s w)) U :=
    (ha.sub hb).div hσ_cd hσ
  have hg_cd : ContDiffOn ℝ n (fun w ↦ smoothPosPart ((a w - b w) / (η * s w))) U :=
    (contDiff_smoothPosPart.of_le hn).comp_contDiffOn hu_cd
  exact hb.add (hσ_cd.mul hg_cd)

/-- Exact real part of the Levi form of `perspMax η a b s` at a point `z` where `0 < η * s z`. -/
theorem re_leviForm_perspMax {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {η : ℝ} {a b s : E → ℝ} {z : E}
    (ha : ContDiffAt ℝ 2 a z) (hb : ContDiffAt ℝ 2 b z) (hs : ContDiffAt ℝ 2 s z)
    (hσ : 0 < η * s z) (v : E) :
    let u : E → ℝ := fun w ↦ (a w - b w) / (η * s w)
    (TauCeti.leviForm (perspMax η a b s) z v v).re =
      (1 - smoothPosSlope (u z)) * (TauCeti.leviForm b z v v).re +
      smoothPosSlope (u z) * (TauCeti.leviForm a z v v).re +
      (smoothPosPart (u z) - u z * smoothPosSlope (u z)) * η *
        (TauCeti.leviForm s z v v).re +
      (1 / 4) * (η * s z) * deriv smoothPosSlope (u z) *
        ((fderiv ℝ u z v) ^ 2 + (fderiv ℝ u z (Complex.I • v)) ^ 2) := by
  dsimp only
  let σ : E → ℝ := fun w ↦ η * s w
  let d : E → ℝ := fun w ↦ a w - b w
  let u : E → ℝ := fun w ↦ d w / σ w
  have hσ_cd : ContDiffAt ℝ 2 σ z := contDiffAt_const.mul hs
  have hd_cd : ContDiffAt ℝ 2 d z := ha.sub hb
  have hu_cd : ContDiffAt ℝ 2 u z := hd_cd.div hσ_cd hσ.ne'
  have hg_cd : ContDiffAt ℝ 2 smoothPosPart (u z) :=
    (contDiff_smoothPosPart.of_le (by simp)).contDiffAt
  have hgu_cd : ContDiffAt ℝ 2 (smoothPosPart ∘ u) z := hg_cd.comp z hu_cd
  have hprod_cd : ContDiffAt ℝ 2 (fun w ↦ σ w * (smoothPosPart ∘ u) w) z := hσ_cd.mul hgu_cd
  have hadd : (TauCeti.leviForm (perspMax η a b s) z v v).re =
      (TauCeti.leviForm b z v v).re +
        (TauCeti.leviForm (fun w ↦ σ w * (smoothPosPart ∘ u) w) z v v).re := by
    have heq : perspMax η a b s = b + fun w ↦ σ w * (smoothPosPart ∘ u) w := rfl
    rw [heq, TauCeti.leviForm_add hb hprod_cd, LinearMap.add_apply, LinearMap.add_apply,
      Complex.add_re]
  have hLσ : (TauCeti.leviForm σ z v v).re = η * (TauCeti.leviForm s z v v).re := by
    have heq : σ = η • s := rfl
    rw [heq, TauCeti.leviForm_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
      Complex.re_ofReal_mul]
  have hLd_sub : (TauCeti.leviForm d z v v).re =
      (TauCeti.leviForm a z v v).re - (TauCeti.leviForm b z v v).re := by
    have heq : d = a + (-1 : ℝ) • b := by ext w; simp [d]; ring
    have hneg : ContDiffAt ℝ 2 ((-1 : ℝ) • b) z := hb.const_smul (-1 : ℝ)
    rw [heq, TauCeti.leviForm_add ha hneg, LinearMap.add_apply,
      LinearMap.add_apply, Complex.add_re, TauCeti.leviForm_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]
    ring
  have hLd_eq : (TauCeti.leviForm (fun w ↦ σ w * u w) z v v).re =
      (TauCeti.leviForm d z v v).re := by
    have hev : (fun w ↦ σ w * u w) =ᶠ[𝓝 z] d := by
      filter_upwards [hσ_cd.continuousAt.eventually (Ioi_mem_nhds hσ)] with w hw
      exact mul_div_cancel₀ (d w) hw.ne'
    have h2 : fderiv ℝ (fderiv ℝ (fun w ↦ σ w * u w)) z = fderiv ℝ (fderiv ℝ d) z :=
      hev.fderiv.fderiv_eq
    simp only [TauCeti.re_leviForm_apply, h2]
  have hL_su : (TauCeti.leviForm (fun w ↦ σ w * u w) z v v).re =
      σ z * (TauCeti.leviForm u z v v).re + u z * (TauCeti.leviForm σ z v v).re +
        (1 / 2) * (fderiv ℝ σ z v * fderiv ℝ u z v +
          fderiv ℝ σ z (Complex.I • v) * fderiv ℝ u z (Complex.I • v)) :=
    re_leviForm_mul_apply hσ_cd hu_cd v
  have hL_sgu : (TauCeti.leviForm (fun w ↦ σ w * (smoothPosPart ∘ u) w) z v v).re =
      σ z * (TauCeti.leviForm (smoothPosPart ∘ u) z v v).re +
        smoothPosPart (u z) * (TauCeti.leviForm σ z v v).re +
        (1 / 2) * (fderiv ℝ σ z v * fderiv ℝ (smoothPosPart ∘ u) z v +
          fderiv ℝ σ z (Complex.I • v) * fderiv ℝ (smoothPosPart ∘ u) z (Complex.I • v)) :=
    re_leviForm_mul_apply hσ_cd hgu_cd v
  have hL_gu : (TauCeti.leviForm (smoothPosPart ∘ u) z v v).re =
      smoothPosSlope (u z) * (TauCeti.leviForm u z v v).re +
        (1 / 4) * deriv smoothPosSlope (u z) *
          ((fderiv ℝ u z v) ^ 2 + (fderiv ℝ u z (Complex.I • v)) ^ 2) := by
    rw [re_leviForm_scalar_comp_apply hg_cd hu_cd v, deriv_smoothPosPart,
      iteratedDeriv_two_smoothPosPart]
  have hfderiv_gu : ∀ w : E,
      fderiv ℝ (smoothPosPart ∘ u) z w = smoothPosSlope (u z) * fderiv ℝ u z w := by
    have hcomp := (hasDerivAt_smoothPosPart (u z)).comp_hasFDerivAt z
      (hu_cd.differentiableAt (by simp)).hasFDerivAt
    intro w
    simp only [hcomp.fderiv, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [hadd, hL_sgu, hL_gu, hfderiv_gu v, hfderiv_gu (Complex.I • v)]
  rw [hLd_eq, hLd_sub] at hL_su
  rw [hLσ] at hL_su ⊢
  dsimp only [σ] at hL_su ⊢
  linear_combination -smoothPosSlope (u z) * hL_su

/-- Nonnegativity of the Levi form of `perspMax η a b s` whenever `a, b, s` have nonnegative
Levi forms, `0 < η`, and `0 < s z`. -/
theorem re_leviForm_perspMax_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {η : ℝ} {a b s : E → ℝ} {z : E}
    (ha : ContDiffAt ℝ 2 a z) (hb : ContDiffAt ℝ 2 b z) (hs : ContDiffAt ℝ 2 s z)
    (hη : 0 < η) (hsz : 0 < s z) (v : E)
    (hLa : 0 ≤ (TauCeti.leviForm a z v v).re)
    (hLb : 0 ≤ (TauCeti.leviForm b z v v).re)
    (hLs : 0 ≤ (TauCeti.leviForm s z v v).re) :
    0 ≤ (TauCeti.leviForm (perspMax η a b s) z v v).re := by
  have hσ : 0 < η * s z := mul_pos hη hsz
  rw [re_leviForm_perspMax ha hb hs hσ v]
  set u : E → ℝ := fun w ↦ (a w - b w) / (η * s w)
  have h1 : 0 ≤ (1 - smoothPosSlope (u z)) * (TauCeti.leviForm b z v v).re :=
    mul_nonneg (sub_nonneg.mpr (smoothPosSlope_le_one _)) hLb
  have h2 : 0 ≤ smoothPosSlope (u z) * (TauCeti.leviForm a z v v).re :=
    mul_nonneg (smoothPosSlope_nonneg _) hLa
  have h3 : 0 ≤ (smoothPosPart (u z) - u z * smoothPosSlope (u z)) * η *
      (TauCeti.leviForm s z v v).re :=
    mul_nonneg (mul_nonneg (smoothPosPart_sub_mul_slope_nonneg _) hη.le) hLs
  have h4 : 0 ≤ (1 / 4) * (η * s z) * deriv smoothPosSlope (u z) *
      ((fderiv ℝ u z v) ^ 2 + (fderiv ℝ u z (Complex.I • v)) ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hσ.le) (deriv_smoothPosSlope_nonneg _))
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  linarith

end

end Complex
