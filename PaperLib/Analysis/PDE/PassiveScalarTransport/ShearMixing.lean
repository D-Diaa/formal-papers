module

public import PaperLib.Analysis.PDE.PassiveScalarTransport.TorusFourier
public import PaperLib.Analysis.PassiveScalarTransport.Mollifier

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.Torus.Smooth

/-!
# Smoothed Triangle-Wave Pure Shear Flows and High-Frequency Mixing on the Flat Torus

Construction and quantitative analysis of smoothed triangle-wave pure shear velocities on
`UnitAddTorus (Fin d)` for passive scalar transport:
- Part 1: 1D smoothed triangle profile `triangleProfile` via periodic mollification of
  `rawTriangle w = 1 - 4 * ‖w‖`, with smoothness, `L^∞`, Lipschitz, derivative, affine-piece, and
  oscillatory integral bounds.
- Part 2: Smooth compactly supported time bump `timeBump` and cumulative primitive `timeBumpInt`.
- Part 3: Single-epoch pure shear velocity `shearVel`, volume-preserving shear map `shearMap`,
  pullback `shearPullback`, exact inviscid shear transport `shearInviscidSol`, spatial `L^∞` and
  `C^α` Hölder bounds, Dirichlet energy growth bound, and the high-frequency energy transfer lower
  bound `highFreqEnergy_shearPullback_ge`.
-/

public section

open MeasureTheory Filter UnitAddTorus
open scoped ContDiff NNReal ENNReal Topology

namespace PaperLib.PassiveScalarTransport

variable {d : ℕ}

/-! ### Part 1: 1D Smoothed Triangle Wave `triangleProfile` -/

/-- Raw 1D periodic triangle wave `1 - 4 * ‖w‖` on `UnitAddCircle`. -/
noncomputable def rawTriangle (w : UnitAddCircle) : ℝ := 1 - 4 * ‖w‖

/-- Smoothed 1D triangle profile obtained by periodically mollifying `rawTriangle` at scale `r`. -/
noncomputable def triangleProfile (r : ℝ) (w : UnitAddCircle) : ℝ :=
  UnitAddTorus.periodicMollify r
    (fun z : UnitAddTorus (Fin 1) ↦ rawTriangle (z 0)) (fun _ ↦ w)

private lemma norm_unitAddCircle_le_half (w : UnitAddCircle) : ‖w‖ ≤ 1 / 2 := by
  let s : ℝ := (AddCircle.equivIoc (1 : ℝ) (-1 / 2) w : ℝ)
  have hm := (AddCircle.equivIoc (1 : ℝ) (-1 / 2) w).2
  have habs : |s| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hcoe : (s : UnitAddCircle) = w := AddCircle.coe_equivIoc
  rw [← hcoe, (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by simpa using habs)]
  exact habs

private lemma norm_unitAddCircle_coe_le_abs (x : ℝ) : ‖(x : UnitAddCircle)‖ ≤ |x| := by
  rcases le_or_gt |x| (1 / 2) with h | h
  · rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by simpa using h)]
  · exact (norm_unitAddCircle_le_half _).trans h.le

private lemma abs_rawTriangle_le_one (w : UnitAddCircle) : |rawTriangle w| ≤ 1 := by
  rw [rawTriangle, abs_le]; constructor <;> linarith [norm_nonneg w, norm_unitAddCircle_le_half w]

private lemma rawTriangle_lip (w₁ w₂ : UnitAddCircle) :
    |rawTriangle w₁ - rawTriangle w₂| ≤ 4 * dist w₁ w₂ := by
  rw [show rawTriangle w₁ - rawTriangle w₂ = 4 * (‖w₂‖ - ‖w₁‖) by simp [rawTriangle]; ring,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), dist_eq_norm, norm_sub_rev]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le w₂ w₁) (by norm_num)

private lemma rawTriangle_coe_of_Icc_left {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    rawTriangle (y : UnitAddCircle) = 1 - 4 * y := by
  have habs : |y| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, hy1⟩
  rw [rawTriangle, (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr
    (by simpa using habs), abs_of_nonneg hy0]

private lemma rawTriangle_coe_of_Icc_right {y : ℝ} (hy0 : 1 / 2 ≤ y) (hy1 : y ≤ 1) :
    rawTriangle (y : UnitAddCircle) = 4 * y - 3 := by
  have hcoe : (y : UnitAddCircle) = ((y - 1 : ℝ) : UnitAddCircle) := by
    rw [QuotientAddGroup.mk_sub, AddCircle.coe_period, sub_zero]
  have habs : |y - 1| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [rawTriangle, hcoe, (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr
    (by simpa using habs), abs_of_nonpos (by linarith)]; ring

private lemma integrable_of_cont {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma continuous_rawTriangle : Continuous rawTriangle :=
  continuous_const.sub (continuous_const.mul continuous_norm)

private lemma integrable_rawTriangle_torus :
    Integrable (fun z : UnitAddTorus (Fin 1) ↦ rawTriangle (z 0)) volume :=
  integrable_of_cont (continuous_rawTriangle.comp (continuous_apply 0))

/-- Smoothness of the periodic lift of `triangleProfile r`. -/
theorem contDiff_triangleProfile_coe (r : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ triangleProfile r (y : UnitAddCircle)) :=
  (isSmoothTorus_periodicMollify r integrable_rawTriangle_torus).comp
    (contDiff_pi.mpr fun _ ↦ contDiff_id)

/-- Uniform `L^∞` bound `|triangleProfile r w| ≤ 1`. -/
theorem abs_triangleProfile_le_one (r : ℝ) (w : UnitAddCircle) : |triangleProfile r w| ≤ 1 :=
  abs_periodicMollify_le_of_ae_bound r integrable_rawTriangle_torus.aestronglyMeasurable
    (Eventually.of_forall fun z ↦ abs_rawTriangle_le_one (z 0)) (fun _ ↦ w)

/-- Global `4`-Lipschitz continuity of `triangleProfile r` on `UnitAddCircle`. -/
theorem lipschitzWith_triangleProfile (r : ℝ) : LipschitzWith 4 (triangleProfile r) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro w₁ w₂
  rw [Real.dist_eq, triangleProfile, triangleProfile, periodicMollify_eq_integral_sub_right,
    periodicMollify_eq_integral_sub_right]
  simp only [Pi.sub_apply]
  have hK := (isSmoothTorus_periodicMollifier (d := 1) r).continuous
  have hint : ∀ w : UnitAddCircle, Integrable
      (fun z : UnitAddTorus (Fin 1) ↦ periodicMollifier r z * rawTriangle (w - z 0)) volume :=
    fun w ↦ integrable_of_cont (hK.mul (continuous_rawTriangle.comp
      (continuous_const.sub (continuous_apply 0))))
  rw [← integral_sub (hint w₁) (hint w₂),
    show (fun z : UnitAddTorus (Fin 1) ↦
        periodicMollifier r z * rawTriangle (w₁ - z 0) -
          periodicMollifier r z * rawTriangle (w₂ - z 0)) =
      fun z ↦ periodicMollifier r z * (rawTriangle (w₁ - z 0) - rawTriangle (w₂ - z 0)) from
      funext fun _ ↦ by ring]
  calc |∫ z : UnitAddTorus (Fin 1),
          periodicMollifier r z * (rawTriangle (w₁ - z 0) - rawTriangle (w₂ - z 0))|
      ≤ ∫ z : UnitAddTorus (Fin 1),
          ‖periodicMollifier r z * (rawTriangle (w₁ - z 0) - rawTriangle (w₂ - z 0))‖ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ z : UnitAddTorus (Fin 1), periodicMollifier r z * (4 * dist w₁ w₂) := by
        refine integral_mono (integrable_of_cont (hK.mul ((continuous_rawTriangle.comp
            (continuous_const.sub (continuous_apply 0))).sub
            (continuous_rawTriangle.comp (continuous_const.sub (continuous_apply 0))))).norm)
          (integrable_of_cont (hK.mul continuous_const)) fun z ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (periodicMollifier_nonneg r z)]
        have hd : dist (w₁ - z 0) (w₂ - z 0) = dist w₁ w₂ := by simp [dist_eq_norm]
        exact mul_le_mul_of_nonneg_left (hd ▸ rawTriangle_lip (w₁ - z 0) (w₂ - z 0))
          (periodicMollifier_nonneg r z)
    _ = (4 : ℝ≥0) * dist w₁ w₂ := by
        rw [integral_mul_const, integral_periodicMollifier_eq_one, one_mul]; norm_num

/-- Uniform derivative bound `|d/dy triangleProfile r (y : UnitAddCircle)| ≤ 4`. -/
theorem abs_deriv_triangleProfile_le (r : ℝ) :
    ∀ y : ℝ, |deriv (fun s : ℝ ↦ triangleProfile r (s : UnitAddCircle)) y| ≤ 4 := fun y ↦ by
  have hlip : LipschitzWith 4 (fun s : ℝ ↦ triangleProfile r (s : UnitAddCircle)) := by
    rw [lipschitzWith_iff_dist_le_mul]; intro s₁ s₂
    have h1 := (lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_triangleProfile r))
      (s₁ : UnitAddCircle) (s₂ : UnitAddCircle)
    have h2 : dist (s₁ : UnitAddCircle) (s₂ : UnitAddCircle) ≤ dist s₁ s₂ := by
      rw [dist_eq_norm, Real.dist_eq, ← QuotientAddGroup.mk_sub]
      exact norm_unitAddCircle_coe_le_abs (s₁ - s₂)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hd := ((contDiff_triangleProfile_coe r).differentiable (by simp) y).hasDerivAt
  have hle : ∀ᶠ t : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ,
      ‖t⁻¹ • (triangleProfile r ((y + t : ℝ) : UnitAddCircle) -
        triangleProfile r (y : UnitAddCircle))‖ ≤ (4 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv]
    have hdist := lipschitzWith_iff_dist_le_mul.mp hlip (y + t) y
    rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left] at hdist
    calc |t|⁻¹ * |triangleProfile r ((y + t : ℝ) : UnitAddCircle) -
            triangleProfile r (y : UnitAddCircle)|
        ≤ |t|⁻¹ * (4 * |t|) := by gcongr; exact_mod_cast hdist
      _ = 4 := by field_simp [abs_ne_zero.mpr ht]
  simpa [Real.norm_eq_abs] using le_of_tendsto hd.tendsto_slope_zero.norm hle

private lemma triangleProfile_eq_of_odd_sub {r y c : ℝ} (hr0 : 0 < r)
    (hodd_local : ∀ s : ℝ, |s| < r →
      rawTriangle ((y + s : ℝ) : UnitAddCircle) - c =
        -(rawTriangle ((y - s : ℝ) : UnitAddCircle) - c)) :
    triangleProfile r (y : UnitAddCircle) = c := by
  have hK := (isSmoothTorus_periodicMollifier (d := 1) r).continuous
  let h : UnitAddTorus (Fin 1) → ℝ := fun z ↦
    periodicMollifier r z * (rawTriangle ((y : UnitAddCircle) - z 0) - c)
  have hdiff : triangleProfile r (y : UnitAddCircle) - c = ∫ z : UnitAddTorus (Fin 1), h z := by
    rw [triangleProfile, periodicMollify_eq_integral_sub_right]; simp only [Pi.sub_apply]
    have h1 : Integrable (fun z : UnitAddTorus (Fin 1) ↦
        periodicMollifier r z * rawTriangle ((y : UnitAddCircle) - z 0)) volume :=
      integrable_of_cont (hK.mul (continuous_rawTriangle.comp
        ((continuous_const (y := (y : UnitAddCircle))).sub (continuous_apply 0))))
    have h2 : Integrable (fun z : UnitAddTorus (Fin 1) ↦ periodicMollifier r z * c) volume :=
      integrable_of_cont (hK.mul continuous_const)
    rw [show h = fun z ↦ periodicMollifier r z * rawTriangle ((y : UnitAddCircle) - z 0) -
        periodicMollifier r z * c from funext fun _ ↦ by dsimp only [h]; ring,
      integral_sub h1 h2, integral_mul_const, integral_periodicMollifier_eq_one, one_mul]
  have hodd : ∀ z : UnitAddTorus (Fin 1), h (-z) = -h z := fun z ↦ by
    dsimp only [h]; rw [periodicMollifier_neg]
    rcases le_or_gt r (dist z 0) with hge | hlt
    · rw [periodicMollifier_eq_zero_of_le_dist hr0 hge]; ring
    · let s : ℝ := (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (z 0) : ℝ)
      have hm := (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (z 0)).2
      have habs : |s| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
      have hcoe : (s : UnitAddCircle) = z 0 := AddCircle.coe_equivIoc
      have hs_lt : |s| < r := by
        have hnorm : ‖z 0‖ = |s| := by
          rw [← hcoe]
          exact (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by simpa using habs)
        have hd : dist z 0 = ‖z 0‖ := by rw [dist_zero_right, Pi.norm_def]; simp
        linarith
      rw [show (y : UnitAddCircle) - z 0 = ((y - s : ℝ) : UnitAddCircle) by
          rw [← hcoe, QuotientAddGroup.mk_sub],
        show (y : UnitAddCircle) - (-z) 0 = ((y + s : ℝ) : UnitAddCircle) by
          rw [Pi.neg_apply, sub_neg_eq_add, ← hcoe, QuotientAddGroup.mk_add],
        hodd_local s hs_lt, mul_neg]
  have heq : (∫ z : UnitAddTorus (Fin 1), h (-z)) = ∫ z : UnitAddTorus (Fin 1), h z :=
    measurePreserving_neg.integral_comp
      (MeasurableEquiv.neg (UnitAddTorus (Fin 1))).measurableEmbedding h
  have hneg : (∫ z : UnitAddTorus (Fin 1), h (-z)) = -(∫ z : UnitAddTorus (Fin 1), h z) := by
    simp_rw [hodd, integral_neg]
  linarith

/-- Exact affine formula on `[r, 1/2 - r]` for `triangleProfile r`. -/
theorem triangleProfile_eq_left {r y : ℝ} (hr0 : 0 < r) (_hr : r < 1 / 8)
    (hy1 : r ≤ y) (hy2 : y ≤ 1 / 2 - r) : triangleProfile r (y : UnitAddCircle) = 1 - 4 * y :=
  triangleProfile_eq_of_odd_sub hr0 fun s hs ↦ by
    have hsb := abs_lt.mp hs
    rw [rawTriangle_coe_of_Icc_left (by linarith) (by linarith),
      rawTriangle_coe_of_Icc_left (by linarith) (by linarith)]; ring

/-- Exact affine formula on `[1/2 + r, 1 - r]` for `triangleProfile r`. -/
theorem triangleProfile_eq_right {r y : ℝ} (hr0 : 0 < r) (_hr : r < 1 / 8)
    (hy1 : 1 / 2 + r ≤ y) (hy2 : y ≤ 1 - r) : triangleProfile r (y : UnitAddCircle) = 4 * y - 3 :=
  triangleProfile_eq_of_odd_sub hr0 fun s hs ↦ by
    have hsb := abs_lt.mp hs
    rw [rawTriangle_coe_of_Icc_right (by linarith) (by linarith),
      rawTriangle_coe_of_Icc_right (by linarith) (by linarith)]; ring

private lemma norm_exp_pureImag (t : ℝ) : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

private lemma norm_integral_exp_affine_le {a b c freq : ℝ} (hfreq : freq ≠ 0) :
    ‖∫ y in a..b, Complex.exp (((c + freq * y : ℝ) : ℂ) * Complex.I)‖ ≤ 2 / |freq| := by
  let lam : ℂ := (freq : ℂ) * Complex.I
  have hlam : lam ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hfreq) Complex.I_ne_zero
  let F : ℝ → ℂ := fun y ↦ lam⁻¹ * Complex.exp (((c + freq * y : ℝ) : ℂ) * Complex.I)
  have hderiv : ∀ y ∈ Set.uIcc a b,
      HasDerivAt F (Complex.exp (((c + freq * y : ℝ) : ℂ) * Complex.I)) y := fun y _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ c + freq * s) freq y := by
      simpa using ((hasDerivAt_id y).const_mul freq).const_add c
    have hlin : HasDerivAt (fun s : ℝ ↦ ((c + freq * s : ℝ) : ℂ) * Complex.I) lam y := by
      simpa [lam] using h1.ofReal_comp.mul_const Complex.I
    convert hlin.cexp.const_mul lam⁻¹ using 1; field_simp [hlam]
  have hint : IntervalIntegrable
      (fun y : ℝ ↦ Complex.exp (((c + freq * y : ℝ) : ℂ) * Complex.I)) volume a b :=
    (by fun_prop : Continuous fun y : ℝ ↦
      Complex.exp (((c + freq * y : ℝ) : ℂ) * Complex.I)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hnorm_lam : ‖lam⁻¹‖ = 1 / |freq| := by
    rw [norm_inv, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, one_div]
  calc ‖F b - F a‖ ≤ ‖F b‖ + ‖F a‖ := norm_sub_le _ _
    _ = ‖lam⁻¹‖ * 1 + ‖lam⁻¹‖ * 1 := by simp only [F, norm_mul, norm_exp_pureImag]
    _ = 2 / |freq| := by rw [hnorm_lam]; ring

/-- Oscillatory integral bound for `triangleProfile r`:
`‖∫_0^1 exp(-2πi β φ_r(y)) dy‖ ≤ 1 / (2π |β|) + 4 r`. -/
theorem norm_integral_exp_triangleProfile_le {r β : ℝ} (hr0 : 0 < r) (hr : r < 1 / 8)
    (hβ : β ≠ 0) :
    ‖∫ y in (0 : ℝ)..1,
      Complex.exp (-2 * Real.pi * Complex.I * β * triangleProfile r (y : UnitAddCircle))‖ ≤
      1 / (2 * Real.pi * |β|) + 4 * r := by
  let g : ℝ → ℂ := fun y ↦
    Complex.exp (-2 * Real.pi * Complex.I * β * triangleProfile r (y : UnitAddCircle))
  have hg_cont : Continuous g :=
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (contDiff_triangleProfile_coe r).continuous))
  have hg_norm : ∀ y : ℝ, ‖g y‖ = 1 := fun y ↦ by
    dsimp only [g]
    rw [show -2 * Real.pi * Complex.I * (β : ℂ) * (triangleProfile r (y : UnitAddCircle) : ℂ) =
      ((-2 * Real.pi * β * triangleProfile r (y : UnitAddCircle) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, norm_exp_pureImag]
  have hi : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦ hg_cont.intervalIntegrable a b
  have hsplit : (∫ y in (0 : ℝ)..1, g y) = (∫ y in (0 : ℝ)..r, g y) +
      (∫ y in r..(1 / 2 - r), g y) + (∫ y in (1 / 2 - r)..(1 / 2 + r), g y) +
      (∫ y in (1 / 2 + r)..(1 - r), g y) + (∫ y in (1 - r)..1, g y) := by
    have ha : ∀ a b c : ℝ, (∫ y in a..b, g y) + (∫ y in b..c, g y) = ∫ y in a..c, g y :=
      fun a b c ↦ intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b c)
    rw [← ha 0 (1 - r) 1, ← ha 0 (1 / 2 + r) (1 - r),
      ← ha 0 (1 / 2 - r) (1 / 2 + r), ← ha 0 r (1 / 2 - r)]
  have hcorner : ∀ a b : ℝ, a ≤ b → ‖∫ y in a..b, g y‖ ≤ b - a := fun a b hab ↦ by
    simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 1) (f := g)
        (fun y _ ↦ (hg_norm y).le)
  have hf_ne : 8 * Real.pi * β ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hβ
  have hf_abs : |8 * Real.pi * β| = 8 * Real.pi * |β| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos Real.pi_pos]
  have hleft : ‖∫ y in r..(1 / 2 - r), g y‖ ≤ 1 / (4 * Real.pi * |β|) := by
    have hcongr : (∫ y in r..(1 / 2 - r), g y) = ∫ y in r..(1 / 2 - r),
        Complex.exp (((-2 * Real.pi * β + (8 * Real.pi * β) * y : ℝ) : ℂ) * Complex.I) :=
      intervalIntegral.integral_congr fun y hy ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hy
        dsimp only [g]; rw [triangleProfile_eq_left hr0 hr hy.1 hy.2]; congr 1; push_cast; ring
    rw [hcongr]; refine (norm_integral_exp_affine_le hf_ne).trans (le_of_eq ?_)
    rw [hf_abs]; field_simp [Real.pi_ne_zero, abs_ne_zero.mpr hβ]; ring
  have hright : ‖∫ y in (1 / 2 + r)..(1 - r), g y‖ ≤ 1 / (4 * Real.pi * |β|) := by
    have hcongr : (∫ y in (1 / 2 + r)..(1 - r), g y) = ∫ y in (1 / 2 + r)..(1 - r),
        Complex.exp (((6 * Real.pi * β + (-8 * Real.pi * β) * y : ℝ) : ℂ) * Complex.I) :=
      intervalIntegral.integral_congr fun y hy ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hy
        dsimp only [g]; rw [triangleProfile_eq_right hr0 hr hy.1 hy.2]; congr 1; push_cast; ring
    rw [hcongr]
    refine (norm_integral_exp_affine_le (freq := -8 * Real.pi * β)
      (by simpa [neg_mul] using neg_ne_zero.mpr hf_ne)).trans (le_of_eq ?_)
    rw [show -8 * Real.pi * β = -(8 * Real.pi * β) by ring, abs_neg, hf_abs]
    field_simp [Real.pi_ne_zero, abs_ne_zero.mpr hβ]; ring
  have hnorm_sum : ‖∫ y in (0 : ℝ)..1, g y‖ ≤ ‖∫ y in (0 : ℝ)..r, g y‖ +
      ‖∫ y in r..(1 / 2 - r), g y‖ + ‖∫ y in (1 / 2 - r)..(1 / 2 + r), g y‖ +
      ‖∫ y in (1 / 2 + r)..(1 - r), g y‖ + ‖∫ y in (1 - r)..1, g y‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)
  have hsum_inv : 1 / (4 * Real.pi * |β|) + 1 / (4 * Real.pi * |β|) = 1 / (2 * Real.pi * |β|) := by
    field_simp [Real.pi_ne_zero, abs_ne_zero.mpr hβ]; ring
  linarith [hcorner 0 r hr0.le, hcorner (1 / 2 - r) (1 / 2 + r) (by linarith),
    hcorner (1 - r) 1 (by linarith)]

/-! ### Part 2: Smooth Time Bump `timeBump` and Cumulative Profile `timeBumpInt` -/

/-- Unnormalized smooth bump supported in `(0, 1)`, equal to `1` on `[1/4, 3/4]`. -/
noncomputable def rawUnitBump (s : ℝ) : ℝ :=
  Real.smoothTransition (4 * s) * Real.smoothTransition (4 * (1 - s))

/-- Total mass of `rawUnitBump` over `[0, 1]`. -/
noncomputable def unitBumpMass : ℝ := ∫ s in (0 : ℝ)..1, rawUnitBump s

/-- Normalized smooth unit-mass bump supported in `(0, 1)`. -/
noncomputable def unitBump (s : ℝ) : ℝ := unitBumpMass⁻¹ * rawUnitBump s

/-- Smooth unit-mass time bump supported in `(a, b)`. -/
noncomputable def timeBump (a b t : ℝ) : ℝ := (b - a)⁻¹ * unitBump ((t - a) / (b - a))

/-- Cumulative integral `∫_a^t timeBump a b s ds`. -/
noncomputable def timeBumpInt (a b t : ℝ) : ℝ := ∫ s in a..t, timeBump a b s

private lemma contDiff_rawUnitBump : ContDiff ℝ (⊤ : ℕ∞) rawUnitBump :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

private lemma rawUnitBump_nonneg (s : ℝ) : 0 ≤ rawUnitBump s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma rawUnitBump_le_one (s : ℝ) : rawUnitBump s ≤ 1 := by
  rw [rawUnitBump]
  simpa using mul_le_mul (Real.smoothTransition.le_one (4 * s))
    (Real.smoothTransition.le_one (4 * (1 - s))) (Real.smoothTransition.nonneg _) zero_le_one

private lemma rawUnitBump_eq_zero_of_le_zero {s : ℝ} (hs : s ≤ 0) : rawUnitBump s = 0 := by
  rw [rawUnitBump, Real.smoothTransition.zero_of_nonpos (x := 4 * s) (by linarith), zero_mul]
private lemma rawUnitBump_eq_zero_of_one_le {s : ℝ} (hs : 1 ≤ s) : rawUnitBump s = 0 := by
  rw [rawUnitBump, Real.smoothTransition.zero_of_nonpos (x := 4 * (1 - s)) (by linarith), mul_zero]

private lemma half_le_unitBumpMass : (1 / 2 : ℝ) ≤ unitBumpMass := by
  have hi : ∀ a b : ℝ, IntervalIntegrable rawUnitBump volume a b :=
    fun a b ↦ contDiff_rawUnitBump.continuous.intervalIntegrable a b
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 / 4)) (hi (1 / 4) (3 / 4))
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hi 0 (3 / 4)) (hi (3 / 4) 1)
  have hi1 : 0 ≤ ∫ s in (0 : ℝ)..(1 / 4), rawUnitBump s :=
    intervalIntegral.integral_nonneg (by norm_num) fun s _ ↦ rawUnitBump_nonneg s
  have hi3 : 0 ≤ ∫ s in (3 / 4 : ℝ)..1, rawUnitBump s :=
    intervalIntegral.integral_nonneg (by norm_num) fun s _ ↦ rawUnitBump_nonneg s
  have hi2 : (∫ s in (1 / 4 : ℝ)..(3 / 4), rawUnitBump s) = 1 / 2 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun s hs ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at hs
        rw [rawUnitBump, Real.smoothTransition.one_of_one_le (by linarith [hs.1]),
          Real.smoothTransition.one_of_one_le (by linarith [hs.2]), one_mul],
      intervalIntegral.integral_const, smul_eq_mul]; norm_num
  rw [unitBumpMass, ← h2, ← h1]; linarith

private lemma unitBumpMass_pos : 0 < unitBumpMass := by linarith [half_le_unitBumpMass]
private lemma integral_unitBump : (∫ s in (0 : ℝ)..1, unitBump s) = 1 := by
  simp only [unitBump, intervalIntegral.integral_const_mul]
  exact inv_mul_cancel₀ unitBumpMass_pos.ne'

private lemma unitBump_le_two (s : ℝ) : unitBump s ≤ 2 := by
  have hinv : unitBumpMass⁻¹ ≤ 2 := by
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) half_le_unitBumpMass
  rw [unitBump]
  simpa using mul_le_mul hinv (rawUnitBump_le_one s) (rawUnitBump_nonneg s) (by norm_num)

/-- Smoothness of `timeBump a b`. -/
theorem contDiff_timeBump (a b : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (timeBump a b) :=
  contDiff_const.mul ((contDiff_const.mul contDiff_rawUnitBump).comp
    ((contDiff_id.sub contDiff_const).div_const (b - a)))

/-- Nonnegativity of `timeBump a b` for `a < b`. -/
theorem timeBump_nonneg {a b : ℝ} (hab : a < b) (t : ℝ) : 0 ≤ timeBump a b t :=
  mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hab).le)
    (mul_nonneg (inv_nonneg.mpr unitBumpMass_pos.le) (rawUnitBump_nonneg _))

/-- `timeBump a b t = 0` for `t ≤ a`. -/
theorem timeBump_eq_zero_of_le {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : timeBump a b t = 0 := by
  have hdiv : (t - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  simp [timeBump, unitBump, rawUnitBump_eq_zero_of_le_zero hdiv]

/-- `timeBump a b t = 0` for `b ≤ t`. -/
theorem timeBump_eq_zero_of_ge {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : timeBump a b t = 0 := by
  have hdiv : 1 ≤ (t - a) / (b - a) := (one_le_div (sub_pos.mpr hab)).mpr (by linarith)
  simp [timeBump, unitBump, rawUnitBump_eq_zero_of_one_le hdiv]

/-- Explicit upper bound `timeBump a b t ≤ 2 / (b - a)`. -/
theorem timeBump_le {a b : ℝ} (hab : a < b) (t : ℝ) : timeBump a b t ≤ 2 / (b - a) := by
  rw [timeBump, show 2 / (b - a) = (b - a)⁻¹ * 2 by ring]
  exact mul_le_mul_of_nonneg_left (unitBump_le_two _) (inv_nonneg.mpr (sub_pos.mpr hab).le)

/-- Existential upper bound for `timeBump`. -/
theorem exists_timeBump_le :
    ∃ C > 0, ∀ {a b : ℝ}, a < b → ∀ t : ℝ, timeBump a b t ≤ C / (b - a) :=
  ⟨2, by norm_num, fun hab t ↦ timeBump_le hab t⟩

/-- Fundamental theorem of calculus for `timeBumpInt`. -/
theorem hasDerivAt_timeBumpInt {a b : ℝ} (_hab : a < b) (t : ℝ) :
    HasDerivAt (timeBumpInt a b) (timeBump a b t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((contDiff_timeBump a b).continuous.intervalIntegrable (μ := volume) a t)
    ((contDiff_timeBump a b).continuous.stronglyMeasurableAtFilter volume (𝓝 t))
    (contDiff_timeBump a b).continuous.continuousAt

/-- `timeBumpInt a b a = 0`. -/
theorem timeBumpInt_left (a b : ℝ) : timeBumpInt a b a = 0 := intervalIntegral.integral_same

/-- `timeBumpInt a b b = 1` for `a < b`. -/
theorem timeBumpInt_right {a b : ℝ} (hab : a < b) : timeBumpInt a b b = 1 := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [timeBumpInt]; simp only [timeBump, intervalIntegral.integral_const_mul]
  have hsub : (∫ s in a..b, unitBump ((s - a) / (b - a))) =
      ∫ u in (0 : ℝ)..(b - a), unitBump (u / (b - a)) := by
    simpa [sub_self] using intervalIntegral.integral_comp_sub_right
      (fun u ↦ unitBump (u / (b - a))) a (a := a) (b := b)
  have hdiv : (∫ u in (0 : ℝ)..(b - a), unitBump (u / (b - a))) =
      (b - a) * ∫ v in (0 : ℝ)..1, unitBump v := by
    simpa [zero_div, div_self hba] using
      intervalIntegral.integral_comp_div (f := unitBump) (a := (0 : ℝ)) (b := b - a) hba
  rw [hsub, hdiv, integral_unitBump, mul_one, inv_mul_cancel₀ hba]

/-- `timeBumpInt a b t ∈ [0, 1]` for `t ∈ [a, b]`. -/
theorem timeBumpInt_mem_Icc {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Icc a b) :
    timeBumpInt a b t ∈ Set.Icc 0 1 := by
  refine ⟨intervalIntegral.integral_nonneg ht.1 fun s _ ↦ timeBump_nonneg hab s, ?_⟩
  rw [← timeBumpInt_right hab, timeBumpInt, timeBumpInt]
  have hc := (contDiff_timeBump a b).continuous
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) a t) (hc.intervalIntegrable (μ := volume) t b)
  have hrem : 0 ≤ ∫ s in t..b, timeBump a b s :=
    intervalIntegral.integral_nonneg ht.2 fun s _ ↦ timeBump_nonneg hab s
  linarith

/-- Smoothness of `timeBumpInt a b`. -/
theorem contDiff_timeBumpInt {a b : ℝ} (hab : a < b) : ContDiff ℝ (⊤ : ℕ∞) (timeBumpInt a b) := by
  refine contDiff_infty.mpr fun n ↦ ?_
  cases n with
  | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_timeBumpInt hab t).continuousAt)
  | succ m =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun t ↦ (hasDerivAt_timeBumpInt hab t).differentiableAt, fun h ↦ absurd h (by simp),
        ?_⟩
      rw [show deriv (timeBumpInt a b) = timeBump a b from
        funext fun t ↦ (hasDerivAt_timeBumpInt hab t).deriv]
      exact (contDiff_timeBump a b).of_le (WithTop.coe_le_coe.mpr le_top)

/-! ### Part 3: Single-Epoch Pure Shear Velocity & Exact Inviscid Shear Transport -/

/-- Single-epoch pure shear velocity pointing along coordinate `i`, modulated by `x j`. -/
noncomputable def shearVel (i j : Fin d) (a b A : ℝ) (m : ℕ) (r : ℝ)
    (t : ℝ) (x : UnitAddTorus (Fin d)) : Fin d → ℝ :=
  Pi.single i (A * timeBump a b t * triangleProfile r ((m : ℤ) • x j))

/-- Volume-preserving pure shear diffeomorphism of `UnitAddTorus (Fin d)`. -/
noncomputable def shearMap (i j : Fin d) (s : ℝ) (m : ℕ) (r : ℝ)
    (x : UnitAddTorus (Fin d)) : UnitAddTorus (Fin d) :=
  coordTranslate x i (-s * triangleProfile r ((m : ℤ) • x j))

/-- Pullback of a scalar field `f` by `shearMap i j s m r`. -/
noncomputable def shearPullback (i j : Fin d) (s : ℝ) (m : ℕ) (r : ℝ)
    (f : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) : ℝ :=
  f (shearMap i j s m r x)

/-- Exact inviscid solution of the transport equation with velocity `shearVel`. -/
@[expose] noncomputable def shearInviscidSol (i j : Fin d) (a b A : ℝ) (m : ℕ) (r : ℝ)
    (f : UnitAddTorus (Fin d) → ℝ) (t : ℝ) (x : UnitAddTorus (Fin d)) : ℝ :=
  shearPullback i j (A * timeBumpInt a b t) m r f x

private lemma zsmul_unitAddCircle_coe (m : ℕ) (y : ℝ) :
    (m : ℤ) • (y : UnitAddCircle) = (((m : ℝ) * y : ℝ) : UnitAddCircle) := by
  rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]; norm_cast

private lemma continuous_zsmul_unitAddCircle (m : ℕ) :
    Continuous (fun w : UnitAddCircle ↦ (m : ℤ) • w) := by
  rw [← QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff]
  rw [show (fun w : UnitAddCircle ↦ (m : ℤ) • w) ∘ (fun y : ℝ ↦ (y : UnitAddCircle)) =
      fun y : ℝ ↦ (((m : ℝ) * y : ℝ) : UnitAddCircle) from
    funext fun y ↦ zsmul_unitAddCircle_coe m y]
  exact QuotientAddGroup.isOpenQuotientMap_mk.continuous.comp (continuous_const.mul continuous_id)

private lemma contDiff_triangleProfile_zsmul (m : ℕ) (r : ℝ) (j : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun y : Fin d → ℝ ↦ triangleProfile r ((m : ℤ) • (mk y j))) := by
  rw [show (fun y : Fin d → ℝ ↦ triangleProfile r ((m : ℤ) • (mk y j))) =
      fun y : Fin d → ℝ ↦ triangleProfile r ((((m : ℝ) * y j : ℝ) : UnitAddCircle)) from
    funext fun y ↦ by rw [mk_apply, zsmul_unitAddCircle_coe]]
  exact (contDiff_triangleProfile_coe r).comp
    (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j))

/-- Joint spacetime smoothness of each component of `shearVel`. -/
theorem contDiff_shearVel (i j : Fin d) (a b A : ℝ) (m : ℕ) (r : ℝ) (ℓ : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin d → ℝ) ↦ shearVel i j a b A m r p.1 (mk p.2) ℓ) := by
  rcases eq_or_ne ℓ i with rfl | hne
  · simp only [shearVel, Pi.single_eq_same]
    exact (contDiff_const.mul ((contDiff_timeBump a b).comp contDiff_fst)).mul
      ((contDiff_triangleProfile_zsmul m r j).comp contDiff_snd)
  · simp only [shearVel, Pi.single_eq_of_ne hne]; exact contDiff_const

/-- `shearVel` is pointwise divergence-free whenever `i ≠ j`. -/
theorem isDivergenceFree_shearVel {i j : Fin d} (hij : i ≠ j) (a b A : ℝ) (m : ℕ) (r : ℝ)
    (t : ℝ) : IsDivergenceFree (shearVel i j a b A m r t) := by
  have hconst : ∀ ℓ x, ∃ c : ℝ,
      (fun s : ℝ ↦ shearVel i j a b A m r t (coordTranslate x ℓ s) ℓ) = fun _ ↦ c := fun ℓ x ↦ by
    rcases eq_or_ne ℓ i with rfl | hne
    · exact ⟨A * timeBump a b t * triangleProfile r ((m : ℤ) • x j),
        funext fun s ↦ by simp [shearVel, coordTranslate_def, Pi.single_eq_of_ne hij.symm]⟩
    · exact ⟨0, funext fun s ↦ by simp [shearVel, Pi.single_eq_of_ne hne]⟩
  refine isDivergenceFree_iff.mpr ⟨fun ℓ x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨c, hc⟩ := hconst ℓ x; rw [hc]; exact differentiableAt_const c
  · rw [div_def]; refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    obtain ⟨c, hc⟩ := hconst ℓ x; rw [coordPartialDeriv_def, hc, deriv_const]

/-- `shearVel` vanishes for `t ≤ a`. -/
theorem shearVel_eq_zero_of_le {a b t : ℝ} (hab : a < b) (ht : t ≤ a) (i j : Fin d) (A : ℝ)
    (m : ℕ) (r : ℝ) (x : UnitAddTorus (Fin d)) : shearVel i j a b A m r t x = 0 := by
  simp [shearVel, timeBump_eq_zero_of_le hab ht]

/-- `shearVel` vanishes for `b ≤ t`. -/
theorem shearVel_eq_zero_of_ge {a b t : ℝ} (hab : a < b) (ht : b ≤ t) (i j : Fin d) (A : ℝ)
    (m : ℕ) (r : ℝ) (x : UnitAddTorus (Fin d)) : shearVel i j a b A m r t x = 0 := by
  simp [shearVel, timeBump_eq_zero_of_ge hab ht]

/-- `shearVel` vanishes outside `(a, b)`. -/
theorem shearVel_eq_zero_of_not_mem {a b t : ℝ} (hab : a < b) (ht : t ∉ Set.Ioo a b) (i j : Fin d)
    (A : ℝ) (m : ℕ) (r : ℝ) (x : UnitAddTorus (Fin d)) : shearVel i j a b A m r t x = 0 := by
  rcases le_or_gt t a with hle | hgt
  · exact shearVel_eq_zero_of_le hab hle i j A m r x
  · exact shearVel_eq_zero_of_ge hab (not_lt.mp fun hlt ↦ ht ⟨hgt, hlt⟩) i j A m r x

/-- Uniform spatial `L^∞` bound for `shearVel`. -/
theorem norm_shearVel_le {a b : ℝ} (hab : a < b) (i j : Fin d) (A : ℝ) (m : ℕ) (r t : ℝ)
    (x : UnitAddTorus (Fin d)) : ‖shearVel i j a b A m r t x‖ ≤ |A| * timeBump a b t := by
  rw [shearVel, Pi.norm_single, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (timeBump_nonneg hab t)]
  exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg A) (timeBump_nonneg hab t))
    (abs_triangleProfile_le_one r _)

private lemma min_two_mul_le_rpow {L x : ℝ} {α : ℝ≥0} (hα : α ≤ 1) (hL : 0 < L) (hx : 0 ≤ x) :
    min 2 (L * x) ≤ 2 * L ^ (α : ℝ) * x ^ (α : ℝ) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [mul_zero, min_eq_right (by norm_num)]; positivity
  · have hLx : 0 < L * x := mul_pos hL hx_pos
    have hmul : (L * x) ^ (α : ℝ) = L ^ (α : ℝ) * x ^ (α : ℝ) := Real.mul_rpow hL.le hx
    rcases le_or_gt (L * x) 2 with hle | hgt
    · have h1 : L * x = (L * x) ^ (α : ℝ) * (L * x) ^ (1 - (α : ℝ)) := by
        rw [← Real.rpow_add hLx]; simp
      have h2 : (L * x) ^ (1 - (α : ℝ)) ≤ 2 :=
        (Real.rpow_le_rpow hLx.le hle (sub_nonneg.mpr (by exact_mod_cast hα))).trans
          ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (sub_le_self 1 α.coe_nonneg)).trans
            (by rw [Real.rpow_one]))
      calc min 2 (L * x) ≤ L * x := min_le_right _ _
        _ = (L * x) ^ (α : ℝ) * (L * x) ^ (1 - (α : ℝ)) := h1
        _ ≤ (L * x) ^ (α : ℝ) * 2 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hLx.le _)
        _ = 2 * L ^ (α : ℝ) * x ^ (α : ℝ) := by rw [hmul]; ring
    · have hge1 : 1 ≤ (L * x) ^ (α : ℝ) := Real.one_le_rpow (by linarith) α.coe_nonneg
      calc min 2 (L * x) ≤ 2 := min_le_left _ _
        _ ≤ 2 * (L * x) ^ (α : ℝ) := by linarith
        _ = 2 * L ^ (α : ℝ) * x ^ (α : ℝ) := by rw [hmul]; ring

/-- Spatial `C^α` Hölder regularity of `shearVel` for every `α ≤ 1`. -/
theorem holderWith_shearVel {α : ℝ≥0} (hα : α ≤ 1) {a b A : ℝ} (hab : a < b) (hA : 0 ≤ A)
    {m : ℕ} (hm : 1 ≤ m) (i j : Fin d) (r t : ℝ) :
    HolderWith
      ⟨A * timeBump a b t * (4 * (m : ℝ)) ^ (α : ℝ) * 2,
        mul_nonneg (mul_nonneg (mul_nonneg hA (timeBump_nonneg hab t))
          (Real.rpow_nonneg (by positivity) _)) (by norm_num)⟩
      α (shearVel i j a b A m r t) := by
  intro x y
  set C : ℝ≥0 := ⟨A * timeBump a b t * (4 * (m : ℝ)) ^ (α : ℝ) * 2,
    mul_nonneg (mul_nonneg (mul_nonneg hA (timeBump_nonneg hab t))
      (Real.rpow_nonneg (by positivity) _)) (by norm_num)⟩
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have hdist_u : dist (shearVel i j a b A m r t x) (shearVel i j a b A m r t y) =
      A * timeBump a b t *
        |triangleProfile r ((m : ℤ) • x j) - triangleProfile r ((m : ℤ) • y j)| := by
    rw [dist_eq_norm, shearVel, shearVel, ← Pi.single_sub, Pi.norm_single, Real.norm_eq_abs,
      ← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg hA (timeBump_nonneg hab t))]
  have hbound2 : |triangleProfile r ((m : ℤ) • x j) - triangleProfile r ((m : ℤ) • y j)| ≤ 2 :=
    (abs_sub _ _).trans (by
      linarith [abs_triangleProfile_le_one r ((m : ℤ) • x j),
        abs_triangleProfile_le_one r ((m : ℤ) • y j)])
  have hboundL : |triangleProfile r ((m : ℤ) • x j) - triangleProfile r ((m : ℤ) • y j)| ≤
      (4 * (m : ℝ)) * dist x y := by
    have hlip := lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_triangleProfile r)
      ((m : ℤ) • x j) ((m : ℤ) • y j)
    rw [Real.dist_eq] at hlip
    have hsmul : dist ((m : ℤ) • x j) ((m : ℤ) • y j) ≤ (m : ℝ) * dist x y := by
      rw [dist_eq_norm, ← smul_sub, natCast_zsmul]
      exact norm_nsmul_le.trans (mul_le_mul_of_nonneg_left
        (by rw [← dist_eq_norm]; exact dist_le_pi_dist x y j) (Nat.cast_nonneg m))
    calc |triangleProfile r ((m : ℤ) • x j) - triangleProfile r ((m : ℤ) • y j)|
        ≤ 4 * dist ((m : ℤ) • x j) ((m : ℤ) • y j) := by simpa using hlip
      _ ≤ (4 * (m : ℝ)) * dist x y := by linarith
  have hmin := (le_min hbound2 hboundL).trans
    (min_two_mul_le_rpow hα (by positivity : (0 : ℝ) < 4 * (m : ℝ)) dist_nonneg)
  rw [hdist_u]
  change A * timeBump a b t * _ ≤ (A * timeBump a b t * (4 * (m : ℝ)) ^ (α : ℝ) * 2) * _
  calc A * timeBump a b t *
        |triangleProfile r ((m : ℤ) • x j) - triangleProfile r ((m : ℤ) • y j)|
      ≤ A * timeBump a b t * (2 * (4 * (m : ℝ)) ^ (α : ℝ) * dist x y ^ (α : ℝ)) :=
        mul_le_mul_of_nonneg_left hmin (mul_nonneg hA (timeBump_nonneg hab t))
    _ = (A * timeBump a b t * (4 * (m : ℝ)) ^ (α : ℝ) * 2) * dist x y ^ (α : ℝ) := by ring

/-- The Hölder constant in `holderWith_shearVel` also dominates the `L^∞` norm of `shearVel`. -/
theorem norm_shearVel_le_holderConst {α : ℝ≥0} {a b A : ℝ} (hab : a < b) (hA : 0 ≤ A)
    {m : ℕ} (hm : 1 ≤ m) (i j : Fin d) (r t : ℝ) (x : UnitAddTorus (Fin d)) :
    ‖shearVel i j a b A m r t x‖ ≤ A * timeBump a b t * (4 * (m : ℝ)) ^ (α : ℝ) * 2 := by
  have h1 := norm_shearVel_le hab i j A m r t x
  rw [abs_of_nonneg hA] at h1
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hrpow : (1 : ℝ) ≤ (4 * (m : ℝ)) ^ (α : ℝ) := Real.one_le_rpow (by linarith) α.coe_nonneg
  nlinarith [mul_nonneg hA (timeBump_nonneg hab t)]

/-! ### Volume-preservation and smoothness of `shearMap` and `shearPullback` -/

private lemma continuous_triangleProfile (r : ℝ) : Continuous (triangleProfile r) :=
  (lipschitzWith_triangleProfile r).continuous

@[continuity, fun_prop]
lemma continuous_shearMap (i j : Fin d) (s : ℝ) (m : ℕ) (r : ℝ) :
    Continuous (shearMap i j s m r) :=
  (continuous_uncurry_coordTranslate i).comp
    (continuous_id.prodMk (continuous_const.mul
      ((continuous_triangleProfile r).comp
        ((continuous_zsmul_unitAddCircle m).comp (continuous_apply j)))))

lemma shearMap_comp_neg {i j : Fin d} (hij : i ≠ j) (s : ℝ) (m : ℕ) (r : ℝ)
    (x : UnitAddTorus (Fin d)) : shearMap i j s m r (shearMap i j (-s) m r x) = x := by
  have hj : shearMap i j (-s) m r x j = x j := by
    simp [shearMap, coordTranslate_def, Pi.single_eq_of_ne hij.symm]
  rw [shearMap, hj, shearMap, coordTranslate_add,
    show -(-s) * triangleProfile r ((m : ℤ) • x j) + -s * triangleProfile r ((m : ℤ) • x j) = 0
      by ring, coordTranslate_zero]

private noncomputable def shearMapEquiv {i j : Fin d} (hij : i ≠ j) (s : ℝ) (m : ℕ) (r : ℝ) :
    UnitAddTorus (Fin d) ≃ᵐ UnitAddTorus (Fin d) where
  toFun := shearMap i j s m r
  invFun := shearMap i j (-s) m r
  left_inv x := by simpa using shearMap_comp_neg hij (-s) m r x
  right_inv := shearMap_comp_neg hij s m r
  measurable_toFun := (continuous_shearMap i j s m r).measurable
  measurable_invFun := (continuous_shearMap i j (-s) m r).measurable

private lemma measurePreserving_prod_fiber_add {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [AddCommGroup α] [MeasurableAdd₂ α] (μ : Measure α) (ν : Measure β)
    [SFinite μ] [SFinite ν] [μ.IsAddRightInvariant] {g : β → α} (hg : Measurable g) :
    MeasurePreserving (fun p : α × β ↦ (p.1 + g p.2, p.2)) (μ.prod ν) (μ.prod ν) := by
  have hmeas : Measurable (fun p : α × β ↦ (p.1 + g p.2, p.2)) :=
    (measurable_fst.add (hg.comp measurable_snd)).prodMk measurable_snd
  refine ⟨hmeas, ?_⟩; ext s hs
  rw [Measure.map_apply hmeas hs, Measure.prod_apply_symm (hs.preimage hmeas),
    Measure.prod_apply_symm hs]
  exact lintegral_congr fun b ↦ (MeasureTheory.measurePreserving_add_right μ (g b)).measure_preimage
    (measurable_prodMk_right hs).nullMeasurableSet

/-- `shearMap i j s m r` preserves Haar volume on `UnitAddTorus (Fin d)` whenever `i ≠ j`. -/
theorem measurePreserving_shearMap {i j : Fin d} (hij : i ≠ j) (s : ℝ) (m : ℕ) (r : ℝ) :
    MeasurePreserving (shearMap i j s m r) volume volume := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
      obtain ⟨j₀, rfl⟩ := Fin.exists_succAbove_eq hij.symm
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ UnitAddCircle) i
      have he := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ UnitAddCircle) i
      let g : UnitAddTorus (Fin n) → UnitAddCircle :=
        fun v ↦ ((-s * triangleProfile r ((m : ℤ) • v j₀) : ℝ) : UnitAddCircle)
      have hg : Measurable g := (QuotientAddGroup.isOpenQuotientMap_mk.continuous.comp
        (continuous_const.mul ((continuous_triangleProfile r).comp
          ((continuous_zsmul_unitAddCircle m).comp (continuous_apply j₀))))).measurable
      let T : UnitAddCircle × UnitAddTorus (Fin n) → UnitAddCircle × UnitAddTorus (Fin n) :=
        fun p ↦ (p.1 + g p.2, p.2)
      have hconj : shearMap i (i.succAbove j₀) s m r = e.symm ∘ T ∘ e := by
        ext x ℓ; change shearMap i (i.succAbove j₀) s m r x ℓ = (e.symm (T (e x))) ℓ
        by_cases hℓ : ℓ = i
        · subst hℓ
          simp only [shearMap, coordTranslate_def, Pi.add_apply, Pi.single_eq_same, e, T, g,
            MeasurableEquiv.piFinSuccAbove_symm_apply, MeasurableEquiv.piFinSuccAbove_apply,
            Fin.insertNthEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
            Fin.insertNth_apply_same, Fin.removeNth_apply]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hℓ
          simp only [shearMap, coordTranslate_def, Pi.add_apply,
            Pi.single_eq_of_ne (i.succAbove_ne k), add_zero, e, T,
            MeasurableEquiv.piFinSuccAbove_symm_apply, MeasurableEquiv.piFinSuccAbove_apply,
            Fin.insertNthEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
            Fin.insertNth_apply_succAbove, Fin.removeNth_apply]
      rw [hconj]
      exact (he.symm e).comp ((measurePreserving_prod_fiber_add volume volume hg).comp he)

/-- `shearPullback` preserves `C^∞` smoothness on `UnitAddTorus (Fin d)`. -/
theorem isSmoothTorus_shearPullback (i j : Fin d) (s : ℝ) (m : ℕ) (r : ℝ)
    {f : UnitAddTorus (Fin d) → ℝ} (hf : IsSmoothTorus (⊤ : ℕ∞) f) :
    IsSmoothTorus (⊤ : ℕ∞) (shearPullback i j s m r f) := by
  rw [isSmoothTorus_iff]
  let Φ : (Fin d → ℝ) → (Fin d → ℝ) :=
    fun y ↦ y + Pi.single i (-s * triangleProfile r ((m : ℤ) • (mk y j)))
  have hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ := contDiff_id.add (contDiff_pi.mpr fun ℓ ↦ by
    rcases eq_or_ne ℓ i with rfl | hne
    · simpa only [Pi.single_eq_same] using contDiff_const.mul (contDiff_triangleProfile_zsmul m r j)
    · simpa only [Pi.single_eq_of_ne hne] using contDiff_const)
  rw [show (shearPullback i j s m r f) ∘ mk = (f ∘ mk) ∘ Φ from
    funext fun y ↦ by simp [Function.comp_def, shearPullback, shearMap, Φ, coordTranslate_mk]]
  exact hf.comp hΦ

/-- `shearPullback` preserves `L²` norm squared whenever `i ≠ j`. -/
theorem l2NormSq_shearPullback {i j : Fin d} (hij : i ≠ j) (s : ℝ) (m : ℕ) (r : ℝ)
    (f : UnitAddTorus (Fin d) → ℝ) : l2NormSq (shearPullback i j s m r f) = l2NormSq f :=
  (measurePreserving_shearMap hij s m r).integral_comp
    (shearMapEquiv hij s m r).measurableEmbedding (fun x ↦ (f x) ^ 2)

/-! ### Exact Partial Derivatives, Classical Transport PDE, and Dirichlet Energy Growth -/

lemma coordPartialDeriv_shearPullback_ne {i j ℓ : Fin d} (hℓj : ℓ ≠ j)
    (s : ℝ) (m : ℕ) (r : ℝ) (f : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    coordPartialDeriv ℓ (shearPullback i j s m r f) x =
      coordPartialDeriv ℓ f (shearMap i j s m r x) := by
  have heq : (fun h : ℝ ↦ shearPullback i j s m r f (coordTranslate x ℓ h)) =
      fun h : ℝ ↦ f (coordTranslate (shearMap i j s m r x) ℓ h) := funext fun h ↦ by
    simp only [shearPullback, shearMap]; congr 1
    rw [show (coordTranslate x ℓ h) j = x j by simp [coordTranslate_def,
      Pi.single_eq_of_ne hℓj.symm], coordTranslate_def, coordTranslate_def,
      coordTranslate_def, coordTranslate_def]; abel
  rw [coordPartialDeriv_def, heq, ← coordPartialDeriv_def]

lemma coordPartialDeriv_shearPullback_eq {i j : Fin d} (hij : i ≠ j)
    (s : ℝ) (m : ℕ) (r : ℝ) {f : UnitAddTorus (Fin d) → ℝ} (hf : IsSmoothTorus (⊤ : ℕ∞) f)
    (x : UnitAddTorus (Fin d)) :
    coordPartialDeriv j (shearPullback i j s m r f) x =
      coordPartialDeriv j f (shearMap i j s m r x) -
        s * (m : ℝ) *
          deriv (fun u : ℝ ↦ triangleProfile r (u : UnitAddCircle))
            ((m : ℝ) * (AddCircle.equivIoc (1 : ℝ) 0 (x j) : ℝ)) *
          coordPartialDeriv i f (shearMap i j s m r x) := by
  obtain ⟨y, rfl⟩ := surjective_mk x
  let α : ℝ → ℝ := fun h ↦ -s * triangleProfile r ((m : ℤ) • ((y j + h : ℝ) : UnitAddCircle))
  let γ : ℝ → Fin d → ℝ := fun h ↦ y + Pi.single j h + Pi.single i (α h)
  have hφ_shift : deriv (fun u : ℝ ↦ triangleProfile r (u : UnitAddCircle))
        ((m : ℝ) * (AddCircle.equivIoc (1 : ℝ) 0 (y j : UnitAddCircle) : ℝ)) =
      deriv (fun u : ℝ ↦ triangleProfile r (u : UnitAddCircle)) ((m : ℝ) * y j) := by
    let u₀ : ℝ := (AddCircle.equivIoc (1 : ℝ) 0 (y j : UnitAddCircle) : ℝ)
    have hcoe : (u₀ : UnitAddCircle) = (y j : UnitAddCircle) := AddCircle.coe_equivIoc
    have hper : ∀ t : ℝ, triangleProfile r ((((m : ℝ) * u₀ + t : ℝ) : UnitAddCircle)) =
        triangleProfile r ((((m : ℝ) * y j + t : ℝ) : UnitAddCircle)) := fun t ↦ by
      congr 1; rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, ← zsmul_unitAddCircle_coe,
        ← zsmul_unitAddCircle_coe, hcoe]
    have hcd : ∀ a : ℝ, HasDerivAt (fun t : ℝ ↦ triangleProfile r (((a + t : ℝ) : UnitAddCircle)))
        (deriv (fun u : ℝ ↦ triangleProfile r (u : UnitAddCircle)) a) 0 := fun a ↦ by
      have h0 := ((contDiff_triangleProfile_coe r).differentiable (by simp) (a + 0)).hasDerivAt
      simpa [Function.comp_def, add_zero] using
        h0.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add a)
    have hd1 := hcd ((m : ℝ) * u₀); simp_rw [hper] at hd1; exact hd1.unique (hcd ((m : ℝ) * y j))
  have hα_deriv : HasDerivAt α
      (-s * (m : ℝ) * deriv (fun u : ℝ ↦ triangleProfile r (u : UnitAddCircle)) ((m : ℝ) * y j))
      0 := by
    rw [show α = fun h ↦ -s * triangleProfile r ((((m : ℝ) * (y j + h) : ℝ) : UnitAddCircle)) from
      funext fun h ↦ by dsimp only [α]; rw [zsmul_unitAddCircle_coe]]
    have hlin : HasDerivAt (fun h : ℝ ↦ (m : ℝ) * (y j + h)) (m : ℝ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (y j)).const_mul (m : ℝ)
    have h0 := ((contDiff_triangleProfile_coe r).differentiable (by simp)
      ((m : ℝ) * (y j + 0))).hasDerivAt
    simpa [mul_assoc, mul_left_comm, mul_comm] using (h0.comp 0 hlin).const_mul (-s)
  have hγ_deriv : HasDerivAt γ (Pi.single j (1 : ℝ) +
      (-s * (m : ℝ) * deriv (fun u : ℝ ↦ triangleProfile r (u : UnitAddCircle)) ((m : ℝ) * y j)) •
        Pi.single i (1 : ℝ)) 0 := by
    have hsingle : ∀ (k : Fin d) (v : ℝ),
        Pi.single (M := fun _ : Fin d ↦ ℝ) k v = v • Pi.single (M := fun _ : Fin d ↦ ℝ) k (1 : ℝ) :=
      fun k v ↦ funext fun ℓ ↦ by rcases eq_or_ne ℓ k with rfl | hne <;> simp [*]
    have hj_d : HasDerivAt (fun h : ℝ ↦ Pi.single (M := fun _ : Fin d ↦ ℝ) j h)
        (Pi.single (M := fun _ : Fin d ↦ ℝ) j (1 : ℝ)) 0 := by
      rw [show (fun h : ℝ ↦ Pi.single (M := fun _ : Fin d ↦ ℝ) j h) =
          fun h ↦ h • Pi.single (M := fun _ : Fin d ↦ ℝ) j (1 : ℝ) from funext (hsingle j)]
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (M := fun _ : Fin d ↦ ℝ) j (1 : ℝ))
    have hi_d : HasDerivAt (fun h : ℝ ↦ Pi.single (M := fun _ : Fin d ↦ ℝ) i (α h))
        ((-s * (m : ℝ) *
          deriv (fun u : ℝ ↦ triangleProfile r (u : UnitAddCircle)) ((m : ℝ) * y j)) •
          Pi.single (M := fun _ : Fin d ↦ ℝ) i (1 : ℝ)) 0 := by
      rw [show (fun h : ℝ ↦ Pi.single (M := fun _ : Fin d ↦ ℝ) i (α h)) =
          fun h ↦ α h • Pi.single (M := fun _ : Fin d ↦ ℝ) i (1 : ℝ) from
        funext fun h ↦ hsingle i (α h)]
      exact hα_deriv.smul_const _
    simpa only [zero_add] using ((hasDerivAt_const (0 : ℝ) y).fun_add hj_d).fun_add hi_d
  have hmk_γ : ∀ h : ℝ, mk (γ h) = shearMap i j s m r (coordTranslate (mk y) j h) := fun h ↦ by
    ext ℓ; simp only [γ, shearMap, coordTranslate_def, mk_apply, Pi.add_apply]
    rw [show (y j : UnitAddCircle) +
        (Pi.single (M := fun _ : Fin d ↦ UnitAddCircle) j (h : UnitAddCircle)) j =
        ((y j + h : ℝ) : UnitAddCircle) by simp [QuotientAddGroup.mk_add]]
    by_cases hℓj : ℓ = j
    · subst hℓj; simp [Pi.single_eq_of_ne hij.symm, QuotientAddGroup.mk_add]
    · by_cases hℓi : ℓ = i
      · subst hℓi; simp [α, Pi.single_eq_of_ne hℓj, QuotientAddGroup.mk_add]
      · simp [Pi.single_eq_of_ne hℓj, Pi.single_eq_of_ne hℓi]
  have hcomp := (hf.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγ_deriv
  rw [show (f ∘ mk) ∘ γ = fun h : ℝ ↦ shearPullback i j s m r f (coordTranslate (mk y) j h) from
    funext fun h ↦ by simp [Function.comp_def, shearPullback, hmk_γ h]] at hcomp
  have hval := hcomp.deriv; rw [← coordPartialDeriv_def] at hval
  rw [hval, map_add, ContinuousLinearMap.map_smul, smul_eq_mul,
    ← hf.coordPartialDeriv_mk j (γ 0), ← hf.coordPartialDeriv_mk i (γ 0),
    hmk_γ 0, coordTranslate_zero, mk_apply, hφ_shift]; ring

/-- Classical PDE and regularity properties of the exact inviscid shear solution
`shearInviscidSol`. -/
theorem shearInviscidSol_classical {i j : Fin d} (hij : i ≠ j) {a b : ℝ} (hab : a < b)
    (A : ℝ) (m : ℕ) (r : ℝ) {f : UnitAddTorus (Fin d) → ℝ} (hf : IsSmoothTorus (⊤ : ℕ∞) f) :
    (∀ x, shearInviscidSol i j a b A m r f a x = f x) ∧
    (∀ x, shearInviscidSol i j a b A m r f b x = shearPullback i j A m r f x) ∧
    ContinuousOn (Function.uncurry (shearInviscidSol i j a b A m r f))
      (Set.Icc a b ×ˢ Set.univ) ∧
    (∀ t ∈ Set.Icc a b, ∀ ℓ : Fin d, DifferentiableCoord ℓ (shearInviscidSol i j a b A m r f t)) ∧
    (∀ ℓ : Fin d, ContinuousOn
      (Function.uncurry fun t x ↦ coordPartialDeriv ℓ (shearInviscidSol i j a b A m r f t) x)
      (Set.Icc a b ×ˢ Set.univ)) ∧
    (∀ t ∈ Set.Ioo a b, ∀ x,
      HasDerivAt (fun s ↦ shearInviscidSol i j a b A m r f s x)
        (-dotGrad (shearVel i j a b A m r t) (shearInviscidSol i j a b A m r f t) x) t) := by
  have hsm_all : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin d → ℝ) ↦
      shearInviscidSol i j a b A m r f p.1 (mk p.2)) := by
    let Ψ : ℝ × (Fin d → ℝ) → (Fin d → ℝ) := fun p ↦
      p.2 + Pi.single i (-(A * timeBumpInt a b p.1) * triangleProfile r ((m : ℤ) • (mk p.2 j)))
    have hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ :=
      contDiff_snd.add (contDiff_pi.mpr fun k ↦ by
        rcases eq_or_ne k i with rfl | hne
        · simp only [Pi.single_eq_same]
          exact (contDiff_const.mul ((contDiff_timeBumpInt hab).comp contDiff_fst)).neg.mul
            ((contDiff_triangleProfile_zsmul m r j).comp contDiff_snd)
        · simp only [Pi.single_eq_of_ne hne]; exact contDiff_const)
    rw [show (fun p : ℝ × (Fin d → ℝ) ↦ shearInviscidSol i j a b A m r f p.1 (mk p.2)) =
        (f ∘ mk) ∘ Ψ from funext fun p ↦ by
      simp [Function.comp_def, shearInviscidSol, shearPullback, shearMap, Ψ, coordTranslate_mk]]
    exact hf.comp hΨ
  have hquot : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) (@mk d)) :=
    IsOpenQuotientMap.id.prodMap isOpenQuotientMap_mk
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, ?_, fun t _ ℓ ↦ ?_, fun ℓ ↦ ?_, fun t _ x ↦ ?_⟩
  · simp [shearInviscidSol, shearPullback, shearMap, timeBumpInt_left]
  · simp [shearInviscidSol, timeBumpInt_right hab]
  · exact (hquot.continuous_comp_iff (g := Function.uncurry (shearInviscidSol i j a b A m r f))
      |>.mp hsm_all.continuous).continuousOn
  · exact (isSmoothTorus_shearPullback i j (A * timeBumpInt a b t) m r hf).differentiableCoord ℓ
  · have hlift : Continuous (fun p : ℝ × (Fin d → ℝ) ↦
        coordPartialDeriv ℓ (shearInviscidSol i j a b A m r f p.1) (mk p.2)) := by
      let U : ℝ × (Fin d → ℝ) → ℝ := fun q ↦ shearInviscidSol i j a b A m r f q.1 (mk q.2)
      have hderiv_eq : (fun p : ℝ × (Fin d → ℝ) ↦
          coordPartialDeriv ℓ (shearInviscidSol i j a b A m r f p.1) (mk p.2)) =
          fun p ↦ fderiv ℝ U p (0, Pi.single ℓ (1 : ℝ)) := by
        ext p
        have hline : HasDerivAt (fun h : ℝ ↦ (p.1, p.2 + h • Pi.single ℓ (1 : ℝ)))
            ((0 : ℝ), Pi.single ℓ (1 : ℝ)) 0 := by
          simpa only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, one_smul, id_eq] using
            ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), Pi.single ℓ (1 : ℝ))).const_add (p.1, p.2)
        have hfd : HasFDerivAt U (fderiv ℝ U p) (p.1, p.2 + (0 : ℝ) • Pi.single ℓ (1 : ℝ)) := by
          simpa using (hsm_all.differentiable (by simp) p).hasFDerivAt
        have heq : (fun h : ℝ ↦ U (p.1, p.2 + h • Pi.single ℓ (1 : ℝ))) =
            fun h : ℝ ↦ shearInviscidSol i j a b A m r f p.1 (coordTranslate (mk p.2) ℓ h) :=
          funext fun h ↦ by
            simp only [U]
            rw [show h • Pi.single ℓ (1 : ℝ) = Pi.single ℓ h from
              funext fun k ↦ by rcases eq_or_ne k ℓ with rfl | hne <;> simp [*], coordTranslate_mk]
        rw [coordPartialDeriv_def, ← heq]; exact (hfd.comp_hasDerivAt 0 hline).deriv
      rw [hderiv_eq]
      exact ((hsm_all.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous
    exact (hquot.continuous_comp_iff
      (g := Function.uncurry fun t x ↦ coordPartialDeriv ℓ (shearInviscidSol i j a b A m r f t) x)
      |>.mp hlift).continuousOn
  · have harg : HasDerivAt (fun s : ℝ ↦ -(A * timeBumpInt a b s) *
        triangleProfile r ((m : ℤ) • x j))
        (-(A * timeBump a b t * triangleProfile r ((m : ℤ) • x j))) t := by
      simpa [mul_assoc] using ((hasDerivAt_timeBumpInt hab t).const_mul A).neg.mul_const
        (triangleProfile r ((m : ℤ) • x j))
    have hcomp := (hasDerivAt_coordTranslate (hf.differentiableCoord i) x
      (-(A * timeBumpInt a b t) * triangleProfile r ((m : ℤ) • x j))).comp t harg
    have hdot : -dotGrad (shearVel i j a b A m r t) (shearInviscidSol i j a b A m r f t) x =
        coordPartialDeriv i f
          (coordTranslate x i (-(A * timeBumpInt a b t) * triangleProfile r ((m : ℤ) • x j))) *
          (-(A * timeBump a b t * triangleProfile r ((m : ℤ) • x j))) := by
      rw [dotGrad_def, Finset.sum_eq_single i
        (fun k _ hne ↦ by simp [shearVel, Pi.single_eq_of_ne hne])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp only [shearVel, Pi.single_eq_same]
      rw [show coordPartialDeriv i (shearInviscidSol i j a b A m r f t) x =
          coordPartialDeriv i f (shearMap i j (A * timeBumpInt a b t) m r x) from
        coordPartialDeriv_shearPullback_ne hij (A * timeBumpInt a b t) m r f x, shearMap]; ring
    rw [hdot]; exact hcomp

/-- Quantitative Dirichlet energy growth bound for `shearPullback`. -/
theorem dirichletEnergy_shearPullback_le {i j : Fin d} (hij : i ≠ j)
    (s : ℝ) (m : ℕ) (r : ℝ) {f : UnitAddTorus (Fin d) → ℝ} (hf : IsSmoothTorus (⊤ : ℕ∞) f) :
    dirichletEnergy (shearPullback i j s m r f) ≤
      (2 + 32 * (|s| * (m : ℝ)) ^ 2) * dirichletEnergy f := by
  let g := shearPullback i j s m r f
  have hg : IsSmoothTorus (⊤ : ℕ∞) g := isSmoothTorus_shearPullback i j s m r hf
  have hpt : ∀ x : UnitAddTorus (Fin d),
      gradNormSq g x ≤ (2 + 32 * (|s| * (m : ℝ)) ^ 2) * gradNormSq f (shearMap i j s m r x) := by
    intro x; let F := shearMap i j s m r x
    have hderiv_j : (coordPartialDeriv j g x) ^ 2 ≤ 2 * (coordPartialDeriv j f F) ^ 2 +
          32 * (|s| * (m : ℝ)) ^ 2 * (coordPartialDeriv i f F) ^ 2 := by
      dsimp only [g]; rw [coordPartialDeriv_shearPullback_eq hij s m r hf x]
      set c := s * (m : ℝ) * deriv (fun u : ℝ ↦ triangleProfile r (u : UnitAddCircle))
        ((m : ℝ) * (AddCircle.equivIoc (1 : ℝ) 0 (x j) : ℝ))
      have hc : |c| ≤ 4 * (|s| * (m : ℝ)) := by
        dsimp only [c]; rw [abs_mul, abs_mul, Nat.abs_cast]
        linarith [mul_le_mul_of_nonneg_left (abs_deriv_triangleProfile_le r
          ((m : ℝ) * (AddCircle.equivIoc (1 : ℝ) 0 (x j) : ℝ)))
          (mul_nonneg (abs_nonneg s) (Nat.cast_nonneg m))]
      have hcsq : c ^ 2 ≤ 16 * (|s| * (m : ℝ)) ^ 2 := by
        rw [← sq_abs c]; nlinarith [pow_le_pow_left₀ (abs_nonneg c) hc 2]
      have hsq : (coordPartialDeriv j f F - c * coordPartialDeriv i f F) ^ 2 ≤
          2 * (coordPartialDeriv j f F) ^ 2 + 2 * (c * coordPartialDeriv i f F) ^ 2 := by
        nlinarith [sq_nonneg (coordPartialDeriv j f F + c * coordPartialDeriv i f F)]
      rw [mul_pow] at hsq; nlinarith [sq_nonneg (coordPartialDeriv i f F)]
    have hi_le : (coordPartialDeriv i f F) ^ 2 ≤ gradNormSq f F := by
      rw [gradNormSq_def]
      exact Finset.single_le_sum (fun ℓ _ ↦ sq_nonneg (coordPartialDeriv ℓ f F)) (Finset.mem_univ i)
    have hsplit : ∀ (u : UnitAddTorus (Fin d) → ℝ) (z : UnitAddTorus (Fin d)), gradNormSq u z =
        (∑ ℓ ∈ Finset.univ.erase j, (coordPartialDeriv ℓ u z) ^ 2) +
          (coordPartialDeriv j u z) ^ 2 := fun u z ↦ by
      rw [gradNormSq_def, Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    have hrest : (∑ ℓ ∈ Finset.univ.erase j, (coordPartialDeriv ℓ g x) ^ 2) =
        ∑ ℓ ∈ Finset.univ.erase j, (coordPartialDeriv ℓ f F) ^ 2 :=
      Finset.sum_congr rfl fun ℓ hℓ ↦ by
        rw [coordPartialDeriv_shearPullback_ne (Finset.ne_of_mem_erase hℓ) s m r f x]
    have hrest_nn : 0 ≤ ∑ ℓ ∈ Finset.univ.erase j, (coordPartialDeriv ℓ f F) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsf := hsplit f F
    rw [hsplit g x, hrest]; nlinarith [sq_nonneg (|s| * (m : ℝ))]
  have hcont_gn : ∀ {u : UnitAddTorus (Fin d) → ℝ}, IsSmoothTorus (⊤ : ℕ∞) u →
      Continuous (gradNormSq u) := fun {u} hu ↦ by
    rw [show gradNormSq u = fun x ↦ ∑ ℓ : Fin d, (coordPartialDeriv ℓ u x) ^ 2 from
      funext (gradNormSq_def u)]
    have : ∀ ℓ : Fin d, Continuous (fun x ↦ (coordPartialDeriv ℓ u x) ^ 2) :=
      fun ℓ ↦ (hu.coordPartialDeriv ℓ).continuous.pow 2
    fun_prop
  have hint_g : Integrable (gradNormSq g) volume := integrable_of_cont (hcont_gn hg)
  have hint_f : Integrable (fun x ↦ gradNormSq f (shearMap i j s m r x)) volume :=
    integrable_of_cont ((hcont_gn hf).comp (continuous_shearMap i j s m r))
  have hint_eq := (measurePreserving_shearMap hij s m r).integral_comp
    (shearMapEquiv hij s m r).measurableEmbedding (gradNormSq f)
  calc dirichletEnergy g = ∫ x, gradNormSq g x := rfl
    _ ≤ ∫ x, (2 + 32 * (|s| * (m : ℝ)) ^ 2) * gradNormSq f (shearMap i j s m r x) :=
        integral_mono hint_g (hint_f.const_mul _) hpt
    _ = (2 + 32 * (|s| * (m : ℝ)) ^ 2) * dirichletEnergy f := by
        rw [integral_const_mul, hint_eq]; rfl

/-! ### Part 3(5): High-Frequency Energy and Mixing Transfer Lower Bound -/

/-- High-frequency `L²` energy along coordinate `ℓ` above threshold `K`. -/
@[expose] noncomputable def highFreqEnergy (ℓ : Fin d) (K : ℝ) (f : UnitAddTorus (Fin d) → ℝ) : ℝ :=
  ∑' k : Fin d → ℤ, if K ≤ |(k ℓ : ℝ)| then ‖realFourierCoeff f k‖ ^ 2 else 0

lemma highFreqEnergy_nonneg (ℓ : Fin d) (K : ℝ) (f : UnitAddTorus (Fin d) → ℝ) :
    0 ≤ highFreqEnergy ℓ K f := tsum_nonneg fun _ ↦ by split_ifs <;> positivity

private lemma summable_ite_sq {f : UnitAddTorus (Fin d) → ℝ} (hf : MemLp f 2 volume)
    (P : (Fin d → ℤ) → Prop) [DecidablePred P] :
    Summable (fun k : Fin d → ℤ ↦ if P k then ‖realFourierCoeff f k‖ ^ 2 else 0) :=
  (summable_sq_realFourierCoeff hf).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
    (fun k ↦ by by_cases h : P k <;> simp [h])

lemma highFreqEnergy_le_l2NormSq (ℓ : Fin d) (K : ℝ) {f : UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f 2 volume) : highFreqEnergy ℓ K f ≤ l2NormSq f := by
  rw [l2NormSq_eq_tsum_realFourierCoeff hf, highFreqEnergy]
  exact (summable_ite_sq hf _).tsum_le_tsum
    (fun k ↦ by by_cases h : K ≤ |(k ℓ : ℝ)| <;> simp [h]) (summable_sq_realFourierCoeff hf)

lemma highFreqEnergy_le_dirichletEnergy (ℓ : Fin d) {K : ℝ} (hK : 0 < K)
    {f : UnitAddTorus (Fin d) → ℝ} (hf : IsSmoothTorus (⊤ : ℕ∞) f) :
    (2 * Real.pi * K) ^ 2 * highFreqEnergy ℓ K f ≤ dirichletEnergy f := by
  have heq : highFreqEnergy ℓ K f =
      ∑' k : {k : Fin d → ℤ // K ≤ |(k ℓ : ℝ)|}, ‖realFourierCoeff f k.1‖ ^ 2 := by
    change (∑' k : Fin d → ℤ, if K ≤ |(k ℓ : ℝ)| then ‖realFourierCoeff f k‖ ^ 2 else 0) =
      ∑' k : ↑{k : Fin d → ℤ | K ≤ |(k ℓ : ℝ)|}, ‖realFourierCoeff f k.1‖ ^ 2
    rw [tsum_subtype {k : Fin d → ℤ | K ≤ |(k ℓ : ℝ)|} (fun k ↦ ‖realFourierCoeff f k‖ ^ 2)]
    congr 1 with k
  rw [heq]; exact tsum_sq_realFourierCoeff_high_le_dirichletEnergy hf ℓ hK

private lemma mFourierCoeff_ofReal_eq (g : UnitAddTorus (Fin d) → ℝ) (k : Fin d → ℤ) :
    mFourierCoeff (fun x ↦ (g x : ℂ)) k = realFourierCoeff g k := by
  rw [realFourierCoeff_def, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  simp [smul_eq_mul]

private lemma summable_norm_realFourierCoeff {g : UnitAddTorus (Fin d) → ℝ}
    (hg : IsSmoothTorus (⊤ : ℕ∞) g) : Summable (fun p : Fin d → ℤ ↦ ‖realFourierCoeff g p‖) := by
  have hsm : (fun x ↦ (g x : ℂ)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d) :=
    TauCeti.UnitAddTorus.mem_smoothFunctions.mpr (Complex.ofRealCLM.contDiff.comp hg)
  simpa only [pow_zero, mul_one, mFourierCoeff_ofReal_eq] using
    TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow hsm le_rfl 0

private lemma integral_unitAddCircle_eq_haar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : UnitAddCircle → E) :
    (∫ w : UnitAddCircle, h w) = ∫ w : UnitAddCircle, h w ∂AddCircle.haarAddCircle := by
  rw [show (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle by
    simp [AddCircle.volume_eq_smul_haarAddCircle]]

private lemma fourier_add_arg (n : ℤ) (w₁ w₂ : UnitAddCircle) :
    (fourier (T := (1 : ℝ)) n (w₁ + w₂) : ℂ) =
      (fourier (T := (1 : ℝ)) n w₁ : ℂ) * (fourier (T := (1 : ℝ)) n w₂ : ℂ) := by
  simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
private lemma mFourier_add_arg (p : Fin d → ℤ) (x y : UnitAddTorus (Fin d)) :
    mFourier p (x + y) = mFourier p x * mFourier p y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_add_arg, Finset.prod_mul_distrib]

private lemma integral_fourier_unitAddCircle (n : ℤ) :
    (∫ w : UnitAddCircle, (fourier (T := (1 : ℝ)) n w : ℂ)) = if n = 0 then 1 else 0 := by
  rw [integral_unitAddCircle_eq_haar]
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [hn, ite_false]
    have h1 := (orthonormal_iff_ite.mp (orthonormal_fourier (T := (1 : ℝ)))) 0 n
    simp only [Ne.symm hn, ite_false] at h1
    rw [ContinuousMap.inner_toLp] at h1; simpa [fourier_zero] using h1

private lemma integral_tsum_prob_of_summable_norm {X ι : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [Countable ι]
    (F : ι → X → ℂ) {b : ι → ℝ} (hb : Summable b) (hb_nn : ∀ i, 0 ≤ b i)
    (hF_int : ∀ i, Integrable (F i) μ) (hF_norm : ∀ i x, ‖F i x‖ ≤ b i) :
    (∫ x, ∑' i, F i x ∂μ) = ∑' i, ∫ x, F i x ∂μ := by
  refine integral_tsum (fun i ↦ (hF_int i).aestronglyMeasurable) ?_
  have hle : ∀ i, (∫⁻ x, ‖F i x‖ₑ ∂μ) ≤ ENNReal.ofReal (b i) := fun i ↦ by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF_int i)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (∫ x, ‖F i x‖ ∂μ) ≤ ∫ _ : X, b i ∂μ :=
          integral_mono (hF_int i).norm (integrable_const _) (hF_norm i)
      _ = b i := by simp
  exact ((tsum_le_tsum hle).trans_lt
    (by rw [← ENNReal.ofReal_tsum_of_nonneg hb_nn hb]; exact ENNReal.ofReal_lt_top)).ne

/-- The 1D shear phase multiplier `ψ q w = exp(-2πi q A φ_r(m w))` on `UnitAddCircle`. -/
private noncomputable def shearPhase (A : ℝ) (m : ℕ) (r : ℝ) (q : ℤ) (w : UnitAddCircle) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * ((q : ℝ) * A) * triangleProfile r ((m : ℤ) • w))

private lemma continuous_shearPhase (A : ℝ) (m : ℕ) (r : ℝ) (q : ℤ) :
    Continuous (shearPhase A m r q) :=
  Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    ((continuous_triangleProfile r).comp (continuous_zsmul_unitAddCircle m))))

private lemma norm_shearPhase (A : ℝ) (m : ℕ) (r : ℝ) (q : ℤ) (w : UnitAddCircle) :
    ‖shearPhase A m r q w‖ = 1 := by
  dsimp only [shearPhase]
  rw [show -2 * ↑Real.pi * Complex.I * (((q : ℝ) : ℂ) * (A : ℂ)) *
        (triangleProfile r ((m : ℤ) • w) : ℂ) =
      ((-2 * Real.pi * ((q : ℝ) * A) * triangleProfile r ((m : ℤ) • w) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, norm_exp_pureImag]

private lemma mFourier_shearMap (i j : Fin d) (A : ℝ) (m : ℕ) (r : ℝ)
    (p : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    mFourier p (shearMap i j A m r x) = shearPhase A m r (p i) (x j) * mFourier p x := by
  rw [shearMap, coordTranslate_def, add_comm, mFourier_add_arg]; congr 1
  simp only [mFourier, ContinuousMap.coe_mk]
  rw [Finset.prod_eq_single i (fun ℓ _ hne ↦ by simp [Pi.single_eq_of_ne hne])
    (fun hi ↦ absurd (Finset.mem_univ i) hi), Pi.single_eq_same, fourier_coe_apply, shearPhase]
  congr 1; push_cast; ring

private lemma shearPhase_add_inv {m : ℕ} (hm : 1 ≤ m) (A r : ℝ) (q : ℤ) (w : UnitAddCircle) :
    shearPhase A m r q (w + (((m : ℝ)⁻¹ : ℝ) : UnitAddCircle)) = shearPhase A m r q w := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  simp only [shearPhase]
  rw [show (m : ℤ) • (w + (((m : ℝ)⁻¹ : ℝ) : UnitAddCircle)) = (m : ℤ) • w by
    rw [smul_add, zsmul_unitAddCircle_coe, mul_inv_cancel₀ hm0, AddCircle.coe_period, add_zero]]

private lemma fourierCoeff_shearPhase_eq_zero {m : ℕ} (hm : 1 ≤ m) (A r : ℝ) (q : ℤ)
    {t : ℤ} (ht0 : t ≠ 0) (ht : |(t : ℝ)| < (m : ℝ)) :
    fourierCoeff (shearPhase A m r q) t = 0 := by
  let δ : UnitAddCircle := (((m : ℝ)⁻¹ : ℝ) : UnitAddCircle)
  have hshift : fourierCoeff (shearPhase A m r q) t =
      (fourier (T := (1 : ℝ)) (-t) δ : ℂ) * fourierCoeff (shearPhase A m r q) t := by
    simp only [fourierCoeff, smul_eq_mul, ← integral_unitAddCircle_eq_haar]
    calc (∫ w : UnitAddCircle, (fourier (T := (1 : ℝ)) (-t) w : ℂ) * shearPhase A m r q w)
        = ∫ w : UnitAddCircle, (fourier (T := (1 : ℝ)) (-t) (w + δ) : ℂ) *
            shearPhase A m r q (w + δ) :=
          (MeasureTheory.integral_add_right_eq_self (fun w : UnitAddCircle ↦
            (fourier (T := (1 : ℝ)) (-t) w : ℂ) * shearPhase A m r q w) δ).symm
      _ = (fourier (T := (1 : ℝ)) (-t) δ : ℂ) * ∫ w : UnitAddCircle,
            (fourier (T := (1 : ℝ)) (-t) w : ℂ) * shearPhase A m r q w := by
          rw [← integral_const_mul]; congr 1 with w
          rw [shearPhase_add_inv hm A r q w, fourier_add_arg]; ring
  have hne_one : (fourier (T := (1 : ℝ)) (-t) δ : ℂ) ≠ 1 := by
    rw [fourier_coe_apply]; intro heq
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp heq
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hre : -(t : ℝ) / (m : ℝ) = (k : ℝ) := by
      have h1 : (2 * Real.pi * (-(t : ℝ) / (m : ℝ)) : ℝ) * Complex.I =
          (2 * Real.pi * (k : ℝ) : ℝ) * Complex.I := by
        convert hk using 1 <;> push_cast <;> field_simp [hm_pos.ne']
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        (by exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h1)
    have hk_eq : (-t : ℤ) = k * (m : ℤ) := by exact_mod_cast (div_eq_iff hm_pos.ne').mp hre
    have hk_ne : k ≠ 0 := by
      intro hk0; subst hk0; simp only [zero_mul, neg_eq_zero] at hk_eq; exact ht0 hk_eq
    have habs_k : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
    have habs_t : |(t : ℝ)| = |(k : ℝ)| * (m : ℝ) := by
      have h1 : -(t : ℝ) = (k : ℝ) * (m : ℝ) := by exact_mod_cast hk_eq
      rw [show (t : ℝ) = -((k : ℝ) * (m : ℝ)) by linarith, abs_neg, abs_mul, abs_of_pos hm_pos]
    nlinarith
  have h0 : (1 - (fourier (T := (1 : ℝ)) (-t) δ : ℂ)) *
      fourierCoeff (shearPhase A m r q) t = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne_one.symm)

private lemma fourierCoeff_shearPhase_zero {m : ℕ} (hm : 1 ≤ m) (A r : ℝ) (q : ℤ) :
    fourierCoeff (shearPhase A m r q) 0 = ∫ y in (0 : ℝ)..1,
      Complex.exp (-2 * Real.pi * Complex.I * ((q : ℝ) * A) *
        triangleProfile r (y : UnitAddCircle)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  rw [fourierCoeff_eq_intervalIntegral _ 0 0]
  simp only [neg_zero, fourier_zero, smul_eq_mul, one_mul, zero_add, div_one]
  let h : ℝ → ℂ := fun y ↦ Complex.exp
    (-2 * Real.pi * Complex.I * ((q : ℝ) * A) * triangleProfile r (y : UnitAddCircle))
  have hh_cont : Continuous h := Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (contDiff_triangleProfile_coe r).continuous))
  have hh_per : Function.Periodic h 1 := fun y ↦ by
    simp only [h, QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
  have hcomp : (∫ y in (0 : ℝ)..1, shearPhase A m r q (y : UnitAddCircle)) =
      ∫ y in (0 : ℝ)..1, h ((m : ℝ) * y) :=
    intervalIntegral.integral_congr fun y _ ↦ by
      dsimp only [shearPhase, h]; rw [zsmul_unitAddCircle_coe]
  have hscale := intervalIntegral.integral_comp_mul_left (f := h) (a := (0 : ℝ)) (b := 1) hm_pos.ne'
  simp only [mul_zero, mul_one] at hscale
  have hper_nat : ∀ k : ℕ, (∫ u in (0 : ℝ)..(k : ℝ), h u) = (k : ℂ) * ∫ u in (0 : ℝ)..1, h u := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
        rw [Nat.cast_succ, ← intervalIntegral.integral_add_adjacent_intervals
          (hh_cont.intervalIntegrable (μ := volume) 0 (k : ℝ))
          (hh_cont.intervalIntegrable (μ := volume) (k : ℝ) ((k : ℝ) + 1)), ih,
          show (∫ u in (k : ℝ)..((k : ℝ) + 1), h u) = ∫ u in (0 : ℝ)..1, h u by
            simpa using hh_per.intervalIntegral_add_eq (k : ℝ) 0]; push_cast; ring
  rw [one_smul, hcomp, hscale, hper_nat m, Complex.real_smul]
  have hm_ne : ((m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm_pos.ne'
  calc (((m : ℝ)⁻¹ : ℝ) : ℂ) * ((m : ℂ) * ∫ u in (0 : ℝ)..1, h u)
      = (((m : ℝ) : ℂ)⁻¹ * ((m : ℝ) : ℂ)) * ∫ u in (0 : ℝ)..1, h u := by push_cast; ring
    _ = ∫ u in (0 : ℝ)..1, h u := by rw [inv_mul_cancel₀ hm_ne, one_mul]

private lemma realFourierCoeff_shearPullback_eq {i j : Fin d} (hij : i ≠ j)
    (A : ℝ) (m : ℕ) (r : ℝ) {g : UnitAddTorus (Fin d) → ℝ} (hg : IsSmoothTorus (⊤ : ℕ∞) g)
    (k : Fin d → ℤ) :
    realFourierCoeff (shearPullback i j A m r g) k =
      ∑' n : ℤ,
        realFourierCoeff g (Function.update k j n) *
          fourierCoeff (shearPhase A m r (k i)) (k j - n) := by
  have hgc_sm : (fun x ↦ (g x : ℂ)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d) :=
    TauCeti.UnitAddTorus.mem_smoothFunctions.mpr (Complex.ofRealCLM.contDiff.comp hg)
  have hpt : ∀ x : UnitAddTorus (Fin d), (shearPullback i j A m r g x : ℂ) =
      ∑' p : Fin d → ℤ, realFourierCoeff g p * (shearPhase A m r (p i) (x j) * mFourier p x) :=
    fun x ↦ by
      have hhas := Pi.hasSum.mp (TauCeti.UnitAddTorus.hasSum_mFourierCoeff_smul_mFourier hgc_sm)
        (shearMap i j A m r x)
      change (g (shearMap i j A m r x) : ℂ) = _
      rw [← hhas.tsum_eq]; congr 1 with p
      simp only [Pi.smul_apply, smul_eq_mul, mFourierCoeff_ofReal_eq, mFourier_shearMap]
  rw [realFourierCoeff_def]
  let F : (Fin d → ℤ) → UnitAddTorus (Fin d) → ℂ := fun p x ↦
    realFourierCoeff g p * (mFourier (-k) x * (shearPhase A m r (p i) (x j) * mFourier p x))
  have hmul_tsum : (fun x : UnitAddTorus (Fin d) ↦
      mFourier (-k) x * (shearPullback i j A m r g x : ℂ)) = fun x ↦ ∑' p, F p x :=
    funext fun x ↦ by rw [hpt x, ← tsum_mul_left]; congr 1 with p; dsimp only [F]; ring
  rw [hmul_tsum, integral_tsum_prob_of_summable_norm F (summable_norm_realFourierCoeff hg)
    (fun _ ↦ norm_nonneg _)
    (fun p ↦ integrable_of_cont (continuous_const.mul ((mFourier (-k)).continuous.mul
      (((continuous_shearPhase A m r (p i)).comp (continuous_apply j)).mul
        (mFourier p).continuous))))
    (fun p x ↦ by simp [F, norm_mFourier_apply, norm_shearPhase])]
  have hmode : ∀ p : Fin d → ℤ, (∫ x : UnitAddTorus (Fin d), F p x) =
      if ∀ ℓ ≠ j, p ℓ = k ℓ then
        realFourierCoeff g p * fourierCoeff (shearPhase A m r (k i)) (k j - p j)
      else 0 := fun p ↦ by
    dsimp only [F]; rw [integral_const_mul]
    let fac : Fin d → UnitAddCircle → ℂ := fun ℓ w ↦
      if ℓ = j then (fourier (T := (1 : ℝ)) (p j - k j) w : ℂ) * shearPhase A m r (p i) w
      else (fourier (T := (1 : ℝ)) (p ℓ - k ℓ) w : ℂ)
    have hprod_fn : (fun x : UnitAddTorus (Fin d) ↦
        mFourier (-k) x * (shearPhase A m r (p i) (x j) * mFourier p x)) =
        fun x ↦ ∏ ℓ : Fin d, fac ℓ (x ℓ) := by
      ext x
      rw [show mFourier (-k) x * (shearPhase A m r (p i) (x j) * mFourier p x) =
          shearPhase A m r (p i) (x j) * (mFourier p x * mFourier (-k) x) by ring,
        ← mFourier_add, ← sub_eq_add_neg, mFourier, ContinuousMap.coe_mk,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [fac, ite_true, Pi.sub_apply]
      have hrest : (∏ ℓ ∈ Finset.univ.erase j, fac ℓ (x ℓ)) =
          ∏ ℓ ∈ Finset.univ.erase j, (fourier (T := (1 : ℝ)) (p ℓ - k ℓ) (x ℓ) : ℂ) :=
        Finset.prod_congr rfl fun ℓ hℓ ↦ by simp only [fac, Finset.ne_of_mem_erase hℓ, ite_false]
      dsimp only [fac] at hrest; rw [hrest]; ring
    rw [hprod_fn, integral_fintype_prod_volume_eq_prod (f := fac)]; dsimp only [fac]
    split_ifs with hall
    · rw [Finset.prod_eq_single j (fun ℓ _ hℓj ↦ by
          simp only [hℓj, ite_false, hall ℓ hℓj, sub_self]
          rw [integral_fourier_unitAddCircle]; simp)
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
      simp only [ite_true, hall i hij]; congr 1
      rw [integral_unitAddCircle_eq_haar, fourierCoeff]; simp only [smul_eq_mul, neg_sub]
    · push Not at hall; obtain ⟨ℓ₀, hℓ₀j, hne⟩ := hall
      have hz : (∫ w : UnitAddCircle, fac ℓ₀ w) = 0 := by
        simp only [fac, hℓ₀j, ite_false]; rw [integral_fourier_unitAddCircle]
        simp only [sub_ne_zero.mpr hne, ite_false]
      dsimp only [fac] at hz; rw [Finset.prod_eq_zero (Finset.mem_univ ℓ₀) hz, mul_zero]
  simp_rw [hmode]
  let S : Set (Fin d → ℤ) := {p | ∀ ℓ ≠ j, p ℓ = k ℓ}
  have heq_sub : (∑' p : Fin d → ℤ, if ∀ ℓ ≠ j, p ℓ = k ℓ then
        realFourierCoeff g p * fourierCoeff (shearPhase A m r (k i)) (k j - p j) else 0) =
      ∑' p : S, realFourierCoeff g p.1 * fourierCoeff (shearPhase A m r (k i)) (k j - p.1 j) := by
    rw [tsum_subtype S (fun p ↦ realFourierCoeff g p *
      fourierCoeff (shearPhase A m r (k i)) (k j - p j))]
    congr 1 with p; simp [S, Set.indicator_apply]
  let e : ℤ ≃ S :=
    { toFun := fun n ↦ ⟨Function.update k j n, fun ℓ hℓ ↦ Function.update_of_ne hℓ n k⟩
      invFun := fun p ↦ p.1 j
      left_inv := fun n ↦ by simp
      right_inv := fun p ↦ by
        ext ℓ; by_cases hℓ : ℓ = j; · subst hℓ; simp
        · simp [Function.update_of_ne hℓ, p.2 ℓ hℓ] }
  rw [heq_sub, ← e.tsum_eq]; congr 1 with n; simp [e]

private lemma tsum_sq_slice_shearPullback {i j : Fin d} (hij : i ≠ j)
    (A : ℝ) (m : ℕ) (r : ℝ) {g : UnitAddTorus (Fin d) → ℝ} (hg : IsSmoothTorus (⊤ : ℕ∞) g)
    (k₀ : Fin d → ℤ) :
    (∑' l : ℤ, ‖realFourierCoeff (shearPullback i j A m r g) (Function.update k₀ j l)‖ ^ 2) =
      ∑' n : ℤ, ‖realFourierCoeff g (Function.update k₀ j n)‖ ^ 2 := by
  let q : ℤ := k₀ i
  let c : ℤ → ℂ := fun n ↦ realFourierCoeff g (Function.update k₀ j n)
  have hsum_c : Summable (fun n : ℤ ↦ ‖c n‖) :=
    (summable_norm_realFourierCoeff hg).comp_injective fun _ _ h ↦ by simpa using congrFun h j
  let h₁ : UnitAddCircle → ℂ := fun w ↦ ∑' n : ℤ, c n * (fourier (T := (1 : ℝ)) n w : ℂ)
  have hh₁_cont : Continuous h₁ :=
    continuous_tsum (fun n ↦ continuous_const.mul (fourier n).continuous) hsum_c fun n w ↦ by
      rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
  let h₂ : UnitAddCircle → ℂ := fun w ↦ h₁ w * shearPhase A m r q w
  have hh₂_cont : Continuous h₂ := hh₁_cont.mul (continuous_shearPhase A m r q)
  have hcoeff₁ : ∀ n : ℤ, fourierCoeff h₁ n = c n := fun n ↦ by
    have hhas : ∀ w : UnitAddCircle,
        HasSum (fun p : ℤ ↦ (fourier (T := (1 : ℝ)) p w : ℂ) • c p) (h₁ w) := fun w ↦
      (Summable.of_norm (by simpa [norm_mul, fourier_apply, Circle.norm_coe] using hsum_c)).hasSum
        |>.congr_fun fun p ↦ by simp [smul_eq_mul, mul_comm]
    exact congrFun (fourierCoeff_eq_of_hasSum_of_summable_norm hhas hsum_c) n
  have hcoeff₂ : ∀ l : ℤ, fourierCoeff h₂ l =
      realFourierCoeff (shearPullback i j A m r g) (Function.update k₀ j l) := fun l ↦ by
    rw [realFourierCoeff_shearPullback_eq hij A m r hg (Function.update k₀ j l)]
    have hki : Function.update k₀ j l i = q := by simp [q, Function.update_of_ne hij]
    simp only [hki, Function.update_idem, Function.update_self]
    rw [fourierCoeff, ← integral_unitAddCircle_eq_haar]
    let F : ℤ → UnitAddCircle → ℂ := fun n w ↦
      c n * ((fourier (T := (1 : ℝ)) (-(l - n)) w : ℂ) * shearPhase A m r q w)
    have hfun : (fun w : UnitAddCircle ↦ (fourier (T := (1 : ℝ)) (-l) w : ℂ) • h₂ w) =
        fun w ↦ ∑' n : ℤ, F n w := by
      ext w; dsimp only [h₂, h₁, F]; rw [smul_eq_mul, ← tsum_mul_right, ← tsum_mul_left]
      congr 1 with n
      have hf : (fourier (T := (1 : ℝ)) (-l) w : ℂ) * (fourier (T := (1 : ℝ)) n w : ℂ) =
          (fourier (T := (1 : ℝ)) (-(l - n)) w : ℂ) := by rw [← fourier_add]; congr 2; ring
      rw [show (fourier (T := (1 : ℝ)) (-l) w : ℂ) *
            (c n * (fourier (T := (1 : ℝ)) n w : ℂ) * shearPhase A m r q w) =
          c n * (((fourier (T := (1 : ℝ)) (-l) w : ℂ) * (fourier (T := (1 : ℝ)) n w : ℂ)) *
            shearPhase A m r q w) by ring, hf]
    rw [hfun, integral_tsum_prob_of_summable_norm F hsum_c (fun _ ↦ norm_nonneg _)
      (fun n ↦ integrable_of_cont (continuous_const.mul ((fourier _).continuous.mul
        (continuous_shearPhase A m r q))))
      (fun n w ↦ by simp [F, fourier_apply, Circle.norm_coe, norm_shearPhase])]
    congr 1 with n; dsimp only [F]
    rw [integral_const_mul, integral_unitAddCircle_eq_haar]
    simp only [c, fourierCoeff, smul_eq_mul]
  have hparseval : ∀ (h : UnitAddCircle → ℂ), Continuous h →
      (∑' l : ℤ, ‖fourierCoeff h l‖ ^ 2) = ∫ w : UnitAddCircle, ‖h w‖ ^ 2 := fun h hh ↦ by
    let hLp : Lp ℂ 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) :=
      ContinuousMap.toLp 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) ℂ ⟨h, hh⟩
    have hae : (hLp : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle] h :=
      ContinuousMap.coeFn_toLp _ ⟨h, hh⟩
    have hcf : ∀ l : ℤ, fourierCoeff hLp l = fourierCoeff h l := fun l ↦
      integral_congr_ae (hae.mono fun w hw ↦ by dsimp only; rw [hw])
    have hint : (∫ w : UnitAddCircle, ‖hLp w‖ ^ 2 ∂AddCircle.haarAddCircle) =
        ∫ w : UnitAddCircle, ‖h w‖ ^ 2 := by
      rw [integral_unitAddCircle_eq_haar]
      exact integral_congr_ae (hae.mono fun w hw ↦ by dsimp only; rw [hw])
    simpa only [hcf, hint] using (hasSum_sq_fourierCoeff hLp).tsum_eq
  calc (∑' l : ℤ, ‖realFourierCoeff (shearPullback i j A m r g) (Function.update k₀ j l)‖ ^ 2)
      = ∑' l : ℤ, ‖fourierCoeff h₂ l‖ ^ 2 := by simp_rw [hcoeff₂]
    _ = ∫ w : UnitAddCircle, ‖h₂ w‖ ^ 2 := hparseval h₂ hh₂_cont
    _ = ∫ w : UnitAddCircle, ‖h₁ w‖ ^ 2 := by congr 1 with w; simp [h₂, norm_shearPhase]
    _ = ∑' n : ℤ, ‖fourierCoeff h₁ n‖ ^ 2 := (hparseval h₁ hh₁_cont).symm
    _ = ∑' n : ℤ, ‖c n‖ ^ 2 := by simp_rw [hcoeff₁]

private def splitModeEquiv (j : Fin d) : (Fin d → ℤ) ≃ ({ℓ : Fin d // ℓ ≠ j} → ℤ) × ℤ where
  toFun k := (fun ℓ ↦ k ℓ.1, k j)
  invFun p ℓ := if h : ℓ = j then p.2 else p.1 ⟨ℓ, h⟩
  left_inv k := funext fun ℓ ↦ by by_cases h : ℓ = j <;> simp [h]
  right_inv p := Prod.ext (funext fun ℓ ↦ by simp [ℓ.2]) (by simp)

private lemma splitModeEquiv_symm_update (j : Fin d) (p : {ℓ : Fin d // ℓ ≠ j} → ℤ) (l : ℤ) :
    (splitModeEquiv j).symm (p, l) = Function.update ((splitModeEquiv j).symm (p, 0)) j l := by
  ext ℓ; by_cases h : ℓ = j <;> simp [splitModeEquiv, h]
private lemma splitModeEquiv_symm_ne {i j : Fin d} (hij : i ≠ j)
    (p : {ℓ : Fin d // ℓ ≠ j} → ℤ) (l : ℤ) :
    (splitModeEquiv j).symm (p, l) i = p ⟨i, hij⟩ := by simp [splitModeEquiv, hij]

private lemma highFreqEnergy_shearPullback_eq_self {i j : Fin d} (hij : i ≠ j)
    (A : ℝ) (m : ℕ) (r K : ℝ) {g : UnitAddTorus (Fin d) → ℝ} (hg : IsSmoothTorus (⊤ : ℕ∞) g) :
    highFreqEnergy i K (shearPullback i j A m r g) = highFreqEnergy i K g := by
  have hsum_split : ∀ (u : UnitAddTorus (Fin d) → ℝ), MemLp u 2 volume →
      highFreqEnergy i K u = ∑' p : ({ℓ : Fin d // ℓ ≠ j} → ℤ), if K ≤ |(p ⟨i, hij⟩ : ℝ)| then
          ∑' l : ℤ, ‖realFourierCoeff u (Function.update ((splitModeEquiv j).symm (p, 0)) j l)‖ ^ 2
        else 0 := fun u hu ↦ by
    rw [highFreqEnergy, ← (splitModeEquiv j).symm.tsum_eq]
    have hsumm : Summable (fun q : ({ℓ : Fin d // ℓ ≠ j} → ℤ) × ℤ ↦
        if K ≤ |((splitModeEquiv j).symm q i : ℝ)| then
          ‖realFourierCoeff u ((splitModeEquiv j).symm q)‖ ^ 2 else 0) :=
      (summable_ite_sq hu (fun k ↦ K ≤ |(k i : ℝ)|)).comp_injective
        (splitModeEquiv j).symm.injective
    rw [hsumm.tsum_prod]; congr 1 with p
    have hterm : ∀ l : ℤ, (if K ≤ |((splitModeEquiv j).symm (p, l) i : ℝ)| then
        ‖realFourierCoeff u ((splitModeEquiv j).symm (p, l))‖ ^ 2 else 0) =
        if K ≤ |(p ⟨i, hij⟩ : ℝ)| then
          ‖realFourierCoeff u (Function.update ((splitModeEquiv j).symm (p, 0)) j l)‖ ^ 2
        else 0 := fun l ↦ by rw [splitModeEquiv_symm_ne hij, splitModeEquiv_symm_update]
    simp_rw [hterm]; by_cases hK : K ≤ |(p ⟨i, hij⟩ : ℝ)| <;> simp [hK]
  rw [hsum_split _ ((isSmoothTorus_shearPullback i j A m r hg).memLp 2), hsum_split _ (hg.memLp 2)]
  congr 1 with p
  by_cases hK : K ≤ |(p ⟨i, hij⟩ : ℝ)|
  · simp only [hK, ite_true]
    exact tsum_sq_slice_shearPullback hij A m r hg ((splitModeEquiv j).symm (p, 0))
  · simp [hK]

/-- **High-frequency transfer lower bound** for a single-epoch smoothed triangle-wave pure shear:
energy at high frequency `|k_i| ≥ K` is transferred to high frequency `|k_j| ≥ K'` up to an
explicit oscillatory-integral leakage error and the initial `|k_j| ≥ K'` tail. -/
theorem highFreqEnergy_shearPullback_ge {i j : Fin d} (hij : i ≠ j)
    {A r K K' : ℝ} (hA : 0 < A) (hr0 : 0 < r) (hr : r < 1 / 8)
    (hK : 0 < K) (_hK' : 0 < K') {m : ℕ} (hm1 : 1 ≤ m) (hm : 2 * K' ≤ (m : ℝ))
    {f : UnitAddTorus (Fin d) → ℝ} (hf : IsSmoothTorus (⊤ : ℕ∞) f) :
    highFreqEnergy j K' (shearPullback i j A m r f) ≥
      (1 - 2 * (1 / (2 * Real.pi * K * A) + 4 * r) ^ 2) * highFreqEnergy i K f -
        2 * highFreqEnergy j K' f := by
  have hfc_sm : (fun x ↦ (f x : ℂ)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d) :=
    TauCeti.UnitAddTorus.mem_smoothFunctions.mpr (Complex.ofRealCLM.contDiff.comp hf)
  let c_low : (Fin d → ℤ) → ℂ := fun k ↦ if |(k j : ℝ)| < K' then realFourierCoeff f k else 0
  have hc_low_rapid : ∀ N : ℕ, Summable (fun k : Fin d → ℤ ↦ ‖c_low k‖ * ‖k‖ ^ N) := fun N ↦ by
    refine (TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow hfc_sm zero_le_one N)
      |>.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    have hc : ‖c_low k‖ ≤ ‖mFourierCoeff (fun x ↦ (f x : ℂ)) k‖ := by
      rw [mFourierCoeff_ofReal_eq]; dsimp only [c_low]; by_cases h : |(k j : ℝ)| < K' <;> simp [h]
    exact mul_le_mul hc (pow_le_pow_left₀ (norm_nonneg k) (by linarith) N)
      (pow_nonneg (norm_nonneg k) N) (norm_nonneg _)
  let F_low : UnitAddTorus (Fin d) → ℂ := fun x ↦ ∑' k : Fin d → ℤ, c_low k • mFourier k x
  let f_low : UnitAddTorus (Fin d) → ℝ := fun x ↦ (F_low x).re
  let f_high : UnitAddTorus (Fin d) → ℝ := fun x ↦ f x - f_low x
  have hf_low_sm : IsSmoothTorus (⊤ : ℕ∞) f_low :=
    Complex.reCLM.contDiff.comp (TauCeti.UnitAddTorus.mem_smoothFunctions.mp
      (TauCeti.UnitAddTorus.tsum_smul_mFourier_mem_smoothFunctions hc_low_rapid))
  have hf_high_sm : IsSmoothTorus (⊤ : ℕ∞) f_high := hf.sub hf_low_sm
  have hF_low_real : ∀ x : UnitAddTorus (Fin d), F_low x = (f_low x : ℂ) := fun x ↦ by
    have hsum0 : Summable (fun k : Fin d → ℤ ↦ c_low k • mFourier k x) :=
      Summable.of_norm (by simpa [norm_smul, norm_mFourier_apply] using hc_low_rapid 0)
    have hconj : starRingEnd ℂ (F_low x) = F_low x := by
      have h1 := (Complex.conjCLE.toContinuousLinearMap.hasSum hsum0.hasSum).tsum_eq.symm
      change starRingEnd ℂ (F_low x) =
        ∑' k : Fin d → ℤ, starRingEnd ℂ (c_low k • mFourier k x) at h1
      rw [h1, ← (Equiv.neg (Fin d → ℤ)).tsum_eq]; congr 1 with k
      simp only [Equiv.neg_apply, smul_eq_mul, map_mul, mFourier_neg, starRingEnd_self_apply]
      congr 1; dsimp only [c_low]; rw [show |((-k) j : ℝ)| = |(k j : ℝ)| by simp]
      split_ifs <;> simp [realFourierCoeff_neg]
    exact (Complex.conj_eq_iff_re.mp hconj).symm
  have hcoeff_low : ∀ k : Fin d → ℤ, realFourierCoeff f_low k = c_low k := fun k ↦ by
    have hsum0 : Summable (fun p : Fin d → ℤ ↦ ‖c_low p‖) := by simpa using hc_low_rapid 0
    rw [realFourierCoeff_def]
    let G : (Fin d → ℤ) → UnitAddTorus (Fin d) → ℂ := fun p x ↦
      c_low p * (mFourier (-k) x * mFourier p x)
    have hfun : (fun x : UnitAddTorus (Fin d) ↦ mFourier (-k) x * (f_low x : ℂ)) =
        fun x ↦ ∑' p, G p x := funext fun x ↦ by
      rw [← hF_low_real x, show F_low x = ∑' p : Fin d → ℤ, c_low p * mFourier p x from by
        simp [F_low, smul_eq_mul], ← tsum_mul_left]
      congr 1 with p; dsimp only [G]; ring
    rw [hfun, integral_tsum_prob_of_summable_norm G hsum0 (fun _ ↦ norm_nonneg _)
      (fun p ↦ integrable_of_cont (continuous_const.mul
        ((mFourier (-k)).continuous.mul (mFourier p).continuous)))
      (fun p x ↦ by simp [G, norm_mFourier_apply])]
    have hmode : ∀ p : Fin d → ℤ, (∫ x : UnitAddTorus (Fin d), G p x) =
        if p = k then c_low k else 0 := fun p ↦ by
      dsimp only [G]; rw [integral_const_mul]
      have hprod : (fun x : UnitAddTorus (Fin d) ↦ mFourier (-k) x * mFourier p x) =
          fun x ↦ ∏ ℓ : Fin d, (fourier (T := (1 : ℝ)) (p ℓ - k ℓ) (x ℓ) : ℂ) := by
        ext x; rw [mul_comm, ← mFourier_add, mFourier, ContinuousMap.coe_mk]; simp [sub_eq_add_neg]
      rw [hprod, integral_fintype_prod_volume_eq_prod]
      by_cases hpk : p = k
      · subst hpk; simp only [sub_self, integral_fourier_unitAddCircle, ite_true,
          Finset.prod_const_one, mul_one]
      · simp only [hpk, ite_false]; obtain ⟨ℓ₀, hℓ₀⟩ := Function.ne_iff.mp hpk
        have hz : (∫ w : UnitAddCircle, (fourier (T := (1 : ℝ)) (p ℓ₀ - k ℓ₀) w : ℂ)) = 0 := by
          rw [integral_fourier_unitAddCircle]; simp only [sub_ne_zero.mpr hℓ₀, ite_false]
        rw [Finset.prod_eq_zero (Finset.mem_univ ℓ₀) hz, mul_zero]
    simp_rw [hmode]; simp
  have hl2_high : l2NormSq f_high = highFreqEnergy j K' f := by
    rw [l2NormSq_eq_tsum_realFourierCoeff (hf_high_sm.memLp 2), highFreqEnergy]; congr 1 with k
    rw [realFourierCoeff_sub ((hf.memLp 2).integrable one_le_two)
      ((hf_low_sm.memLp 2).integrable one_le_two), hcoeff_low]
    dsimp only [c_low]; by_cases h : |(k j : ℝ)| < K' <;> simp [h, not_le.mpr, not_lt.mp]
  let S := shearPullback i j A m r
  have hS_coeff_add : ∀ k : Fin d → ℤ, realFourierCoeff (S f) k =
      realFourierCoeff (S f_low) k + realFourierCoeff (S f_high) k := fun k ↦ by
    rw [show S f = fun x ↦ S f_low x + S f_high x from funext fun _ ↦ by
      simp [S, shearPullback, f_high]]
    exact realFourierCoeff_add
      (((isSmoothTorus_shearPullback i j A m r hf_low_sm).memLp 2).integrable one_le_two)
      (((isSmoothTorus_shearPullback i j A m r hf_high_sm).memLp 2).integrable one_le_two) k
  let η : ℝ := 1 / (2 * Real.pi * K * A) + 4 * r
  have hS_low_bound : ∀ k : Fin d → ℤ, K ≤ |(k i : ℝ)| → |(k j : ℝ)| < K' →
      ‖realFourierCoeff (S f_low) k‖ ≤ η * ‖realFourierCoeff f k‖ := fun k hki hkj ↦ by
    rw [realFourierCoeff_shearPullback_eq hij A m r hf_low_sm k]
    have hterm : ∀ n : ℤ, realFourierCoeff f_low (Function.update k j n) *
          fourierCoeff (shearPhase A m r (k i)) (k j - n) =
        if n = k j then realFourierCoeff f k * fourierCoeff (shearPhase A m r (k i)) 0
        else 0 := fun n ↦ by
      rw [hcoeff_low]; dsimp only [c_low]; simp only [Function.update_self]
      by_cases hnk : n = k j
      · subst hnk; simp [hkj]
      · simp only [hnk, ite_false]
        split_ifs with hn
        · have habs : |((k j - n : ℤ) : ℝ)| < (m : ℝ) := by
            push_cast; linarith [abs_sub (k j : ℝ) (n : ℝ)]
          rw [fourierCoeff_shearPhase_eq_zero hm1 A r (k i) (sub_ne_zero.mpr (Ne.symm hnk)) habs,
            mul_zero]
        · rw [zero_mul]
    simp_rw [hterm]; rw [tsum_ite_eq, norm_mul, mul_comm ‖realFourierCoeff f k‖]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [fourierCoeff_shearPhase_zero hm1 A r (k i)]
    have hβ_ne : (k i : ℝ) * A ≠ 0 :=
      mul_ne_zero (fun h0 ↦ by rw [h0, abs_zero] at hki; linarith) hA.ne'
    have hβ_ge : K * A ≤ |(k i : ℝ) * A| := by
      rw [abs_mul, abs_of_pos hA]; exact mul_le_mul_of_nonneg_right hki hA.le
    have hfrac : 1 / (2 * Real.pi * |(k i : ℝ) * A|) ≤ 1 / (2 * Real.pi * K * A) := by
      rw [show 2 * Real.pi * K * A = 2 * Real.pi * (K * A) by ring]
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left hβ_ge (by positivity))
    have hosc' : ‖∫ y in (0 : ℝ)..1, Complex.exp
        (-2 * ↑Real.pi * Complex.I * (((k i : ℝ) : ℂ) * (A : ℂ)) *
          (triangleProfile r (y : UnitAddCircle) : ℂ))‖ ≤
        1 / (2 * Real.pi * |(k i : ℝ) * A|) + 4 * r := by
      simpa only [Complex.ofReal_mul] using
        norm_integral_exp_triangleProfile_le (β := (k i : ℝ) * A) hr0 hr hβ_ne
    exact hosc'.trans (by dsimp only [η]; linarith)
  have hSf_lp : MemLp (S f) 2 volume := (isSmoothTorus_shearPullback i j A m r hf).memLp 2
  have hSfh_lp : MemLp (S f_high) 2 volume :=
    (isSmoothTorus_shearPullback i j A m r hf_high_sm).memLp 2
  have hs1 := summable_ite_sq hSf_lp (fun k ↦ K ≤ |(k i : ℝ)| ∧ K' ≤ |(k j : ℝ)|)
  have hs2 := summable_ite_sq hSf_lp (fun k ↦ K ≤ |(k i : ℝ)| ∧ |(k j : ℝ)| < K')
  have hsj := summable_ite_sq hSf_lp (fun k ↦ K' ≤ |(k j : ℝ)|)
  have hsplit_Sf : highFreqEnergy i K (S f) = (∑' k : Fin d → ℤ,
        if K ≤ |(k i : ℝ)| ∧ K' ≤ |(k j : ℝ)| then ‖realFourierCoeff (S f) k‖ ^ 2 else 0) +
      (∑' k : Fin d → ℤ,
        if K ≤ |(k i : ℝ)| ∧ |(k j : ℝ)| < K' then ‖realFourierCoeff (S f) k‖ ^ 2 else 0) := by
    rw [← hs1.tsum_add hs2, highFreqEnergy]; congr 1 with k
    by_cases h1 : K ≤ |(k i : ℝ)| <;> by_cases h2 : K' ≤ |(k j : ℝ)| <;>
      simp [h1, h2, not_lt.mpr, not_le.mp]
  have hpart1 : (∑' k : Fin d → ℤ,
      if K ≤ |(k i : ℝ)| ∧ K' ≤ |(k j : ℝ)| then ‖realFourierCoeff (S f) k‖ ^ 2 else 0) ≤
      highFreqEnergy j K' (S f) :=
    hs1.tsum_le_tsum (fun k ↦ by
      by_cases h1 : K ≤ |(k i : ℝ)| <;> by_cases h2 : K' ≤ |(k j : ℝ)| <;> simp [h1, h2]) hsj
  have hpart2 : (∑' k : Fin d → ℤ,
      if K ≤ |(k i : ℝ)| ∧ |(k j : ℝ)| < K' then ‖realFourierCoeff (S f) k‖ ^ 2 else 0) ≤
      2 * η ^ 2 * highFreqEnergy i K f + 2 * highFreqEnergy j K' f := by
    have hsA := (summable_ite_sq (hf.memLp 2) (fun k ↦ K ≤ |(k i : ℝ)|)).mul_left (2 * η ^ 2)
    have hsB := (summable_sq_realFourierCoeff hSfh_lp).mul_left 2
    have hpt : ∀ k : Fin d → ℤ,
        (if K ≤ |(k i : ℝ)| ∧ |(k j : ℝ)| < K' then ‖realFourierCoeff (S f) k‖ ^ 2 else 0) ≤
          2 * η ^ 2 * (if K ≤ |(k i : ℝ)| then ‖realFourierCoeff f k‖ ^ 2 else 0) +
            2 * ‖realFourierCoeff (S f_high) k‖ ^ 2 := fun k ↦ by
      by_cases hk : K ≤ |(k i : ℝ)| ∧ |(k j : ℝ)| < K'
      · simp only [hk.1, hk.2, and_self, ite_true]
        have htri : ‖realFourierCoeff (S f) k‖ ^ 2 ≤
            2 * ‖realFourierCoeff (S f_low) k‖ ^ 2 +
              2 * ‖realFourierCoeff (S f_high) k‖ ^ 2 := by
          rw [hS_coeff_add k]
          exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
            (by nlinarith [sq_nonneg (‖realFourierCoeff (S f_low) k‖ -
              ‖realFourierCoeff (S f_high) k‖)])
        have hlow_sq : ‖realFourierCoeff (S f_low) k‖ ^ 2 ≤ η ^ 2 * ‖realFourierCoeff f k‖ ^ 2 := by
          simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hS_low_bound k hk.1 hk.2) 2
        nlinarith
      · simp only [hk, ite_false]; split_ifs <;> positivity
    calc (∑' k : Fin d → ℤ, if K ≤ |(k i : ℝ)| ∧ |(k j : ℝ)| < K' then
            ‖realFourierCoeff (S f) k‖ ^ 2 else 0)
        ≤ ∑' k : Fin d → ℤ, (2 * η ^ 2 * (if K ≤ |(k i : ℝ)| then
            ‖realFourierCoeff f k‖ ^ 2 else 0) + 2 * ‖realFourierCoeff (S f_high) k‖ ^ 2) :=
          hs2.tsum_le_tsum hpt (hsA.add hsB)
      _ = 2 * η ^ 2 * highFreqEnergy i K f + 2 * highFreqEnergy j K' f := by
          rw [hsA.tsum_add hsB, tsum_mul_left, tsum_mul_left,
            ← l2NormSq_eq_tsum_realFourierCoeff hSfh_lp, l2NormSq_shearPullback hij A m r f_high,
            hl2_high]; rfl
  linarith [highFreqEnergy_shearPullback_eq_self hij A m r K hf]

end PaperLib.PassiveScalarTransport
