module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_2_1P1.HardyOneBoundary

/-!
# Boundary Cauchy and Poisson Integral Representations on `H^p(ℂ_{<a})` for `1 ≤ p < ∞`

This module proves that every function `Φ : Complex.LeftHalfPlaneHardySpace a p` in the Banach
regime `1 ≤ p < ∞` (`[Fact (1 ≤ p)]`) is recovered inside `leftHalfPlane a` from its
almost-everywhere horizontal boundary trace `Complex.LeftHalfPlaneHardySpace.boundaryFun Φ` via
both the vertical-line Cauchy integral and the right half-plane Poisson integral
(Duren, *Theory of H^p Spaces*, Chapter 11, Theorem 11.2):

1. **Boundary Cauchy integral formula and exterior vanishing (`1 ≤ p < ∞`)**:
   - `integrable_div_sub_boundaryFun`: for `z.re ≠ a`,
     `y ↦ boundaryFun Φ y / (a + i y - z)` is Bochner integrable on `ℝ`.
   - `cauchy_integral_boundaryFun_of_re_lt`: for `z.re < a`,
     `(2 * Real.pi : ℂ)⁻¹ * ∫ y : ℝ, boundaryFun Φ y / (a + i y - z) = Φ z`.
   - `cauchy_integral_boundaryFun_of_re_gt`: for `a < z.re`,
     `∫ y : ℝ, boundaryFun Φ y / (a + i y - z) = 0`.
2. **Boundary Poisson integral representation (`1 ≤ p < ∞`)**:
   - `integrable_poissonKernelRight_mul_boundaryFun` &
     `eq_integral_poissonKernelRight_boundaryFun`: for `z.re < a`,
     `Φ z = ∫ y : ℝ, Real.poissonKernelRight (a - z.re) (z.im - y) • boundaryFun Φ y`.

## Main declarations

* `Complex.LeftHalfPlaneHardySpace.integrable_div_sub_boundaryFun`,
  `Complex.LeftHalfPlaneHardySpace.cauchy_integral_boundaryFun_of_re_lt`,
  `Complex.LeftHalfPlaneHardySpace.cauchy_integral_boundaryFun_of_re_gt`: vertical-line boundary
  Cauchy integral representation and exterior vanishing on `H^p(ℂ_{<a})` for all `1 ≤ p < ∞`.
* `Complex.LeftHalfPlaneHardySpace.integrable_poissonKernelRight_mul_boundaryFun`,
  `Complex.LeftHalfPlaneHardySpace.eq_integral_poissonKernelRight_boundaryFun`: boundary Poisson
  integral representation on `H^p(ℂ_{<a})` for all `1 ≤ p < ∞`.

## Source correspondence

Standalone reusable `H^p(ℂ_{<a})` (`1 ≤ p < ∞`) boundary Cauchy and Poisson representation theory.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Complex
namespace LeftHalfPlaneHardySpace

private lemma nhdsLT_neBot''' (a : ℝ) : (𝓝[<] a).NeBot := nhdsWithin_Iio_neBot (le_refl a)

private lemma isInLeftHalfPlaneHardy_of_forall_vertical_le'' {f : ℂ → ℂ} {a p M : ℝ}
    (hf : DifferentiableOn ℂ f (leftHalfPlane a))
    (hbd : ∀ {σ : ℝ}, σ < a →
      eLpNorm (fun y : ℝ ↦ f ((σ : ℂ) + (y : ℂ) * I)) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal M) : IsInLeftHalfPlaneHardy a p f :=
  ⟨hf, ne_of_lt ((iSup_le fun σ ↦ hbd σ.2).trans_lt ENNReal.ofReal_lt_top)⟩

private lemma eLpNorm_le_of_lintegral_enorm_rpow_le''' {f : ℝ → ℂ} {p M : ℝ} (hp : 0 < p)
    (hf : AEStronglyMeasurable f volume)
    (hbd : ∫⁻ y : ℝ, ‖f y‖ₑ ^ p ≤ ENNReal.ofReal M ^ p) :
    eLpNorm f (ENNReal.ofReal p) volume ≤ ENNReal.ofReal M := by
  have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top hf,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp.le]
  calc (∫⁻ y : ℝ, ‖f y‖ₑ ^ p) ^ (1 / p)
      ≤ (ENNReal.ofReal M ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hbd (by positivity)
    _ = ENNReal.ofReal M := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- Uniform vertical-line `L^r(ℝ)` bound (`r > 1`) for `y ↦ (σ + i y - (a + 1))⁻¹` (`σ < a`). -/
private lemma integrable_and_eLpNorm_inv_sub_add_one_le' (a : ℝ) {r : ℝ} (hr : 1 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {σ : ℝ}, σ < a →
      eLpNorm (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ))⁻¹)
        (ENNReal.ofReal r) volume ≤ ENNReal.ofReal C := by
  have hr_pos : 0 < r := by linarith
  have hint : Integrable (fun y : ℝ ↦ (1 + y ^ 2) ^ (-r / 2)) volume := by
    have h1 := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume)
      (by simp only [Module.finrank_self, Nat.cast_one]; exact hr : (Module.finrank ℝ ℝ : ℝ) < r)
    exact h1.congr (ae_of_all _ fun y ↦ by simp [Real.norm_eq_abs, sq_abs])
  let Ival : ℝ := ∫ y : ℝ, (1 + y ^ 2) ^ (-r / 2)
  have hIval_nn : 0 ≤ Ival := integral_nonneg fun y ↦ Real.rpow_nonneg (by positivity) _
  refine ⟨Ival ^ (1 / r), Real.rpow_nonneg hIval_nn _, fun {σ} hσ ↦ ?_⟩
  have hcont : Continuous (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ))⁻¹) := by
    refine ((by fun_prop : Continuous fun y : ℝ ↦
        (σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ)).inv₀ fun y h0 ↦ ?_)
    have hre : σ - (a + 1) = 0 := by simpa using congrArg Complex.re h0
    linarith
  refine eLpNorm_le_of_lintegral_enorm_rpow_le''' (M := Ival ^ (1 / r)) hr_pos
    hcont.aestronglyMeasurable ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hIval_nn _) hr_pos.le,
    ← Real.rpow_mul hIval_nn, one_div_mul_cancel hr_pos.ne', Real.rpow_one,
    ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (by positivity) _)]
  refine lintegral_mono fun y ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsq : 1 + y ^ 2 ≤ ‖(σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, sub_im, add_im, mul_im, zero_add, sub_zero]
    nlinarith [show (1 : ℝ) ≤ a + 1 - σ by linarith]
  calc ‖((σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ))⁻¹‖ ^ r
      = (‖(σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ)‖ ^ 2) ^ (-r / 2) := by
        rw [norm_inv, Real.inv_rpow (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _),
          ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; norm_num; ring
    _ ≤ (1 + y ^ 2) ^ (-r / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith)

private def invSubAddOneVerticalENormBound' (a : ℝ) {r : ℝ} (hr : 1 < r) : ℝ :=
  Classical.choose (integrable_and_eLpNorm_inv_sub_add_one_le' a hr)

private lemma eLpNorm_inv_sub_add_one_le' (a : ℝ) {r : ℝ} (hr : 1 < r) {σ : ℝ} (hσ : σ < a) :
    eLpNorm (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ))⁻¹)
      (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (invSubAddOneVerticalENormBound' a hr) :=
  (Classical.choose_spec (integrable_and_eLpNorm_inv_sub_add_one_le' a hr)).2 hσ

private lemma add_mul_I_sub_ne_zero {x y : ℝ} {z : ℂ} (hz : z.re ≠ x) :
    (x : ℂ) + (y : ℂ) * I - z ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re (sub_eq_zero.mp h0)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero] at hre
  exact hz hre.symm

section CauchyAndPoissonGeneral

variable {a p : ℝ}

/-- Damping `Φ ∈ H^p(ℂ_{<a})` (`1 ≤ p`) by `(s - (a + 1))⁻¹` produces an element of
`H¹(ℂ_{<a})`. -/
private def mulInvSubAddOneToHardyOne [hp : Fact (1 ≤ p)]
    (Φ : LeftHalfPlaneHardySpace a p) : LeftHalfPlaneHardySpace a 1 := by
  have hp1 : 1 ≤ p := hp.out
  have hp_pos : 0 < p := by linarith
  let F : ℂ → ℂ := fun s ↦ Φ s * (s - ((a + 1 : ℝ) : ℂ))⁻¹
  have hF_diff : DifferentiableOn ℂ F (leftHalfPlane a) := by
    refine Φ.differentiableOn.mul ((differentiableOn_id.sub (differentiableOn_const _)).inv ?_)
    intro s hs h0
    have hre : s.re - (a + 1) = 0 := by simpa using congrArg Complex.re h0
    change s.re < a at hs; linarith
  by_cases hp_eq1 : (1 : ℝ) = p
  · subst hp_eq1
    refine mkOfDifferentiableOn F hF_diff
      (isInLeftHalfPlaneHardy_of_forall_vertical_le'' hF_diff
        (M := (leftHalfPlaneHardyENorm a 1 Φ).toReal) fun {σ} hσ ↦ ?_).2
    rw [ENNReal.ofReal_toReal Φ.enorm_ne_top]
    have hpt : ∀ y : ℝ, ‖F ((σ : ℂ) + (y : ℂ) * I)‖ₑ ≤ ‖Φ ((σ : ℂ) + (y : ℂ) * I)‖ₑ := fun y ↦ by
      dsimp [F]; rw [eNorm_mul]
      refine mul_le_of_le_one_right' ?_
      rw [eNorm_inv (fun h0 ↦ by
        have hre : σ - (a + 1) = 0 := by simpa using congrArg Complex.re h0
        linarith), ← ofReal_norm, ENNReal.inv_le_one]
      refine ENNReal.one_le_ofReal.mpr ?_
      exact (show (1 : ℝ) ≤ |((σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ)).re| by
        rw [abs_of_neg (by simp; linarith)]; simp; linarith).trans (abs_re_le_norm _)
    exact (eLpNorm_mono_eNorm (hF_diff.continuousOn.comp_continuous (by fun_prop) fun y ↦ by
      simpa using hσ).aestronglyMeasurable hpt).trans
      (eLpNorm_vertical_le_leftHalfPlaneHardyENorm hσ)
  · have hp_gt1 : 1 < p := lt_of_le_of_ne hp1 hp_eq1
    set q : ℝ := p / (p - 1)
    have hq_gt1 : 1 < q := by dsimp [q]; rw [lt_div_iff₀ (by linarith)]; linarith
    refine mkOfDifferentiableOn F hF_diff
      (isInLeftHalfPlaneHardy_of_forall_vertical_le'' hF_diff
        (M := (leftHalfPlaneHardyENorm a p Φ).toReal * invSubAddOneVerticalENormBound' a hq_gt1)
        fun {σ} hσ ↦ ?_).2
    have h1 := Φ.eLpNorm_vertical_le_ofReal_toReal hσ
    have h2 := eLpNorm_inv_sub_add_one_le' a hq_gt1 hσ
    have hht : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) (ENNReal.ofReal 1) :=
      ⟨by
        rw [← ENNReal.ofReal_inv_of_pos hp_pos, ← ENNReal.ofReal_inv_of_pos (by linarith),
          ENNReal.ofReal_one, inv_one, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        dsimp [q]
        rw [inv_div]
        field_simp [hp_pos.ne']
        rw [add_sub_cancel, div_self hp_pos.ne', ENNReal.ofReal_one]⟩
    have hmul := MeasureTheory.eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm
      (μ := volume) (p := ENNReal.ofReal p) (q := ENNReal.ofReal q) (r := ENNReal.ofReal 1)
      (fun x y : ℂ ↦ x * y) 1 continuous_mul
      (Φ.continuous_vertical hσ).aestronglyMeasurable
      (by
        refine ((by fun_prop : Continuous fun y : ℝ ↦
            (σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ)).inv₀ fun y h0 ↦ ?_).aestronglyMeasurable
        have hre : σ - (a + 1) = 0 := by simpa using congrArg Complex.re h0
        linarith)
      (.of_forall fun y ↦ by simp)
    rw [ENNReal.coe_one, one_mul] at hmul
    exact hmul.trans ((mul_le_mul' h1 h2).trans_eq
      (ENNReal.ofReal_mul ENNReal.toReal_nonneg).symm)

private lemma mulInvSubAddOneToHardyOne_apply_of_mem [Fact (1 ≤ p)]
    (Φ : LeftHalfPlaneHardySpace a p) {s : ℂ} (hs : s ∈ leftHalfPlane a) :
    mulInvSubAddOneToHardyOne Φ s = Φ s * (s - ((a + 1 : ℝ) : ℂ))⁻¹ := by
  dsimp [mulInvSubAddOneToHardyOne]
  split_ifs with h
  · subst h; exact mkOfDifferentiableOn_apply_of_mem _ _ hs
  · exact mkOfDifferentiableOn_apply_of_mem _ _ hs

private lemma ae_eq_boundaryFun_mulInvSubAddOneToHardyOne [hp : Fact (1 ≤ p)]
    (Φ : LeftHalfPlaneHardySpace a p) :
    ∀ᵐ y : ℝ ∂volume,
      boundaryFun (mulInvSubAddOneToHardyOne Φ) y =
        boundaryFun Φ y * ((a : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ))⁻¹ := by
  let _ : Fact (0 < p) := ⟨lt_of_lt_of_le zero_lt_one hp.out⟩
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let Ψ := mulInvSubAddOneToHardyOne Φ
  filter_upwards [ae_tendsto_boundaryFun Ψ, ae_tendsto_boundaryFun Φ] with y hyΨ hyΦ
  have hne : (a : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ) ≠ 0 := fun h0 ↦ by
    have hre : a - (a + 1) = 0 := by simpa using congrArg Complex.re h0
    linarith
  have hc_inv : ContinuousAt (fun σ : ℝ ↦ ((σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ))⁻¹) a :=
    ((Complex.continuous_ofReal.continuousAt.add continuousAt_const).sub
      continuousAt_const).inv₀ hne
  have hlim : Tendsto (fun σ : ℝ ↦ Ψ ((σ : ℂ) + (y : ℂ) * I)) (𝓝[<] a)
      (𝓝 (boundaryFun Φ y * ((a : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ))⁻¹)) := by
    refine (hyΦ.mul (hc_inv.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (mulInvSubAddOneToHardyOne_apply_of_mem Φ (s := (σ : ℂ) + (y : ℂ) * I) (by
      simp only [mem_leftHalfPlane_iff, add_re, ofReal_re, mul_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_self, add_zero]
      exact show σ < a from hσ)).symm
  have : (𝓝[<] a).NeBot := nhdsLT_neBot''' a
  exact tendsto_nhds_unique hyΨ hlim

/-- Boundary Cauchy integrand `y ↦ boundaryFun Φ y / (a + i y - z)` is integrable on `ℝ` for
every `Φ : LeftHalfPlaneHardySpace a p` (`1 ≤ p`) and every `z : ℂ` with `z.re ≠ a`. -/
theorem integrable_div_sub_boundaryFun [hp : Fact (1 ≤ p)]
    (Φ : LeftHalfPlaneHardySpace a p) {z : ℂ} (hz : z.re ≠ a) :
    Integrable (fun y : ℝ ↦ boundaryFun Φ y / ((a : ℂ) + (y : ℂ) * I - z)) volume := by
  let _ : Fact (0 < p) := ⟨lt_of_lt_of_le zero_lt_one hp.out⟩
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let Ψ := mulInvSubAddOneToHardyOne Φ
  have hΨ_int : Integrable (boundaryFun Ψ) volume :=
    memLp_one_iff_integrable.mp (by simpa only [ENNReal.ofReal_one] using memLp_boundaryFun Ψ)
  let δ : ℝ := |a - z.re|
  have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hz.symm)
  let R : ℝ → ℂ := fun y ↦ 1 + (z - ((a + 1 : ℝ) : ℂ)) * ((a : ℂ) + (y : ℂ) * I - z)⁻¹
  have hR_cont : Continuous R :=
    continuous_const.add (continuous_const.mul
      (((continuous_const.add (continuous_ofReal.mul continuous_const)).sub continuous_const).inv₀
        fun _ ↦ add_mul_I_sub_ne_zero hz))
  have hR_bd : ∀ y : ℝ, ‖R y‖ ≤ 1 + ‖z - ((a + 1 : ℝ) : ℂ)‖ * δ⁻¹ := fun y ↦ by
    have hlow : δ ≤ ‖(a : ℂ) + (y : ℂ) * I - z‖ :=
      (by simp [δ] : δ ≤ |((a : ℂ) + (y : ℂ) * I - z).re|).trans (abs_re_le_norm _)
    calc ‖R y‖ ≤ ‖(1 : ℂ)‖ + ‖z - ((a + 1 : ℝ) : ℂ)‖ * ‖((a : ℂ) + (y : ℂ) * I - z)⁻¹‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ 1 + ‖z - ((a + 1 : ℝ) : ℂ)‖ * δ⁻¹ := by
          rw [norm_one, norm_inv]
          gcongr
  have hint_RΨ : Integrable (fun y : ℝ ↦ R y * boundaryFun Ψ y) volume :=
    hΨ_int.bdd_mul hR_cont.aestronglyMeasurable (ae_of_all _ hR_bd)
  refine hint_RΨ.congr ?_
  filter_upwards [ae_eq_boundaryFun_mulInvSubAddOneToHardyOne Φ] with y hy
  have hne1 : (a : ℂ) + (y : ℂ) * I - z ≠ 0 := add_mul_I_sub_ne_zero hz
  have hne2 : (a : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ) ≠ 0 := fun h0 ↦ by
    have hre : a - (a + 1) = 0 := by simpa using congrArg Complex.re h0
    linarith
  rw [hy]; dsimp [R]; field_simp [hne1, hne2]; ring

private lemma cauchy_integral_boundaryFun_aux [hp : Fact (1 ≤ p)]
    (Φ : LeftHalfPlaneHardySpace a p) {z : ℂ} (hz : z.re ≠ a) :
    Tendsto (fun a' : ℝ ↦
        (2 * Real.pi : ℂ)⁻¹ *
          ∫ y : ℝ, Φ ((a' : ℂ) + (y : ℂ) * I) / ((a' : ℂ) + (y : ℂ) * I - z))
      (𝓝[<] a)
      (𝓝 ((2 * Real.pi : ℂ)⁻¹ *
        ∫ y : ℝ, boundaryFun Φ y / ((a : ℂ) + (y : ℂ) * I - z))) := by
  let _ : Fact (0 < p) := ⟨lt_of_lt_of_le zero_lt_one hp.out⟩
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let Ψ := mulInvSubAddOneToHardyOne Φ
  let δ : ℝ := |a - z.re| / 2
  have hδ : 0 < δ := half_pos (abs_pos.mpr (sub_ne_zero.mpr hz.symm))
  let U : Set ℝ := Set.Ioo (a - δ) a
  have hU : U ∈ 𝓝[<] a := Ioo_mem_nhdsLT (sub_lt_self a hδ)
  have ha'_ge : ∀ a' ∈ U, δ ≤ |a' - z.re| := fun a' ha' ↦ by
    have h1 : |a - a'| < δ := by rw [abs_of_pos (sub_pos.mpr ha'.2)]; linarith [ha'.1]
    have htri := abs_add_le (a' - z.re) (a - a')
    rw [show (a' - z.re) + (a - a') = a - z.re by ring] at htri
    dsimp only [δ] at h1 ⊢; linarith
  have ha'_ne : ∀ a' ∈ U, z.re ≠ a' := fun a' ha' h0 ↦ by
    have h1 := ha'_ge a' ha'
    rw [h0, sub_self, abs_zero] at h1; linarith
  let c₀ : ℂ := z - ((a + 1 : ℝ) : ℂ)
  let R : ℝ → ℝ → ℂ := fun a' y ↦ 1 + c₀ * ((a' : ℂ) + (y : ℂ) * I - z)⁻¹
  let M_R : ℝ := 1 + ‖c₀‖ * δ⁻¹
  have hR_bd : ∀ a' ∈ U, ∀ y : ℝ, ‖R a' y‖ ≤ M_R := fun a' ha' y ↦ by
    have hlow : δ ≤ ‖(a' : ℂ) + (y : ℂ) * I - z‖ :=
      (by simpa using ha'_ge a' ha' : δ ≤ |((a' : ℂ) + (y : ℂ) * I - z).re|).trans
        (abs_re_le_norm _)
    calc ‖R a' y‖ ≤ ‖(1 : ℂ)‖ + ‖c₀‖ * ‖((a' : ℂ) + (y : ℂ) * I - z)⁻¹‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ M_R := by
          dsimp only [M_R]
          rw [norm_one, norm_inv]
          gcongr
  have hR_unif : ∀ a' ∈ U, ∀ y : ℝ, ‖R a' y - R a y‖ ≤ ‖c₀‖ * (2 * δ ^ 2)⁻¹ * |a - a'| :=
    fun a' ha' y ↦ by
      have hlow' : δ ≤ ‖(a' : ℂ) + (y : ℂ) * I - z‖ := by
        have hre : δ ≤ |((a' : ℂ) + (y : ℂ) * I - z).re| := by simpa using ha'_ge a' ha'
        exact hre.trans (abs_re_le_norm _)
      have hlow0 : 2 * δ ≤ ‖(a : ℂ) + (y : ℂ) * I - z‖ := by
        have hre : |((a : ℂ) + (y : ℂ) * I - z).re| = 2 * δ := by
          simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero, δ]
          ring
        exact hre.symm.le.trans (abs_re_le_norm _)
      have hne' : (a' : ℂ) + (y : ℂ) * I - z ≠ 0 := add_mul_I_sub_ne_zero (ha'_ne a' ha')
      have hne0 : (a : ℂ) + (y : ℂ) * I - z ≠ 0 := add_mul_I_sub_ne_zero hz
      have hdiff_eq : R a' y - R a y =
          c₀ * ((a - a' : ℝ) : ℂ) * (((a' : ℂ) + (y : ℂ) * I - z) *
            ((a : ℂ) + (y : ℂ) * I - z))⁻¹ := by
        dsimp [R]; field_simp [hne', hne0]; push_cast; ring
      rw [hdiff_eq, norm_mul, norm_mul, norm_inv, norm_mul, Complex.norm_real]
      have hden : 2 * δ ^ 2 ≤ ‖(a' : ℂ) + (y : ℂ) * I - z‖ * ‖(a : ℂ) + (y : ℂ) * I - z‖ := by
        nlinarith [mul_le_mul hlow' hlow0 (by positivity) (norm_nonneg _)]
      calc ‖c₀‖ * |a - a'| *
            (‖(a' : ℂ) + (y : ℂ) * I - z‖ * ‖(a : ℂ) + (y : ℂ) * I - z‖)⁻¹
          ≤ ‖c₀‖ * |a - a'| * (2 * δ ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hden) (by positivity)
        _ = ‖c₀‖ * (2 * δ ^ 2)⁻¹ * |a - a'| := by ring
  have hR_cont : ∀ {x : ℝ}, z.re ≠ x → Continuous (R x) := fun {x} hx ↦
    continuous_const.add (continuous_const.mul
      (((continuous_const.add (continuous_ofReal.mul continuous_const)).sub continuous_const).inv₀
        fun _ ↦ add_mul_I_sub_ne_zero hx))
  have hΨ_int : Integrable (boundaryFun Ψ) volume :=
    memLp_one_iff_integrable.mp (by simpa only [ENNReal.ofReal_one] using memLp_boundaryFun Ψ)
  have hlim1 : Tendsto (fun a' : ℝ ↦
      ∫ y : ℝ, R a' y * (Ψ ((a' : ℂ) + (y : ℂ) * I) - boundaryFun Ψ y)) (𝓝[<] a) (𝓝 0) := by
    have hprod : Tendsto (fun a' : ℝ ↦
        M_R * (eLpNorm (fun y : ℝ ↦ Ψ ((a' : ℂ) + (y : ℂ) * I) - boundaryFun Ψ y)
          (ENNReal.ofReal 1) volume).toReal) (𝓝[<] a) (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero, mul_zero] using
        ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
          (tendsto_eLpNorm_vertical_sub_boundaryFunOne Ψ)).const_mul M_R
    refine squeeze_zero_norm' ?_ hprod
    filter_upwards [hU, self_mem_nhdsWithin] with a' haU ha'
    have hsub_m : AEStronglyMeasurable
        (fun y : ℝ ↦ Ψ ((a' : ℂ) + (y : ℂ) * I) - boundaryFun Ψ y) volume :=
      (Ψ.continuous_vertical ha').aestronglyMeasurable.sub (aestronglyMeasurable_boundaryFun Ψ)
    have hsub_int : Integrable (fun y : ℝ ↦ Ψ ((a' : ℂ) + (y : ℂ) * I) - boundaryFun Ψ y) volume :=
      (memLp_one_iff_integrable.mp
        (by simpa only [ENNReal.ofReal_one] using Ψ.memLp_vertical ha')).sub hΨ_int
    calc ‖∫ y : ℝ, R a' y * (Ψ ((a' : ℂ) + (y : ℂ) * I) - boundaryFun Ψ y)‖
        ≤ ∫ y : ℝ, ‖R a' y * (Ψ ((a' : ℂ) + (y : ℂ) * I) - boundaryFun Ψ y)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, M_R * ‖Ψ ((a' : ℂ) + (y : ℂ) * I) - boundaryFun Ψ y‖ :=
          integral_mono
            ((hsub_int.norm.const_mul M_R).mono'
              ((hR_cont (ha'_ne a' haU)).aestronglyMeasurable.mul hsub_m).norm
              (ae_of_all _ fun y ↦ by
                rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
                exact mul_le_mul_of_nonneg_right (hR_bd a' haU y) (norm_nonneg _)))
            (hsub_int.norm.const_mul M_R)
            fun y ↦ by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hR_bd a' haU y) (norm_nonneg _)
      _ = M_R * (eLpNorm (fun y : ℝ ↦ Ψ ((a' : ℂ) + (y : ℂ) * I) - boundaryFun Ψ y)
            (ENNReal.ofReal 1) volume).toReal := by
          rw [integral_const_mul, ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm hsub_m,
            ← integral_norm_eq_lintegral_eNorm hsub_m]
  have hlim2 : Tendsto (fun a' : ℝ ↦
      ∫ y : ℝ, (R a' y - R a y) * boundaryFun Ψ y) (𝓝[<] a) (𝓝 0) := by
    have hprod : Tendsto (fun a' : ℝ ↦
        ‖c₀‖ * (2 * δ ^ 2)⁻¹ * |a - a'| * ∫ y : ℝ, ‖boundaryFun Ψ y‖) (𝓝[<] a) (𝓝 0) := by
      have hc_abs : ContinuousAt (fun x : ℝ ↦ |a - x|) a :=
        (continuousAt_const.sub continuousAt_id).abs
      have habs : Tendsto (fun a' : ℝ ↦ |a - a'|) (𝓝[<] a) (𝓝 0) := by
        simpa only [sub_self, abs_zero] using hc_abs.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero, zero_mul] using
        (habs.const_mul (‖c₀‖ * (2 * δ ^ 2)⁻¹)).mul_const _
    refine squeeze_zero_norm' ?_ hprod
    filter_upwards [hU] with a' haU
    have hR_m : AEStronglyMeasurable (fun y : ℝ ↦ R a' y - R a y) volume :=
      ((hR_cont (ha'_ne a' haU)).sub (hR_cont hz)).aestronglyMeasurable
    calc ‖∫ y : ℝ, (R a' y - R a y) * boundaryFun Ψ y‖
        ≤ ∫ y : ℝ, ‖(R a' y - R a y) * boundaryFun Ψ y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, (‖c₀‖ * (2 * δ ^ 2)⁻¹ * |a - a'|) * ‖boundaryFun Ψ y‖ :=
          integral_mono (hΨ_int.bdd_mul hR_m (ae_of_all _ (hR_unif a' haU))).norm
            (hΨ_int.norm.const_mul _) fun y ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hR_unif a' haU y) (norm_nonneg _)
      _ = ‖c₀‖ * (2 * δ ^ 2)⁻¹ * |a - a'| * ∫ y : ℝ, ‖boundaryFun Ψ y‖ :=
          integral_const_mul _ _
  have hsum : Tendsto (fun a' : ℝ ↦
      ∫ y : ℝ, Φ ((a' : ℂ) + (y : ℂ) * I) / ((a' : ℂ) + (y : ℂ) * I - z))
      (𝓝[<] a) (𝓝 (∫ y : ℝ, boundaryFun Φ y / ((a : ℂ) + (y : ℂ) * I - z))) := by
    have htot : Tendsto (fun a' : ℝ ↦
        (∫ y : ℝ, R a' y * (Ψ ((a' : ℂ) + (y : ℂ) * I) - boundaryFun Ψ y)) +
          ((∫ y : ℝ, (R a' y - R a y) * boundaryFun Ψ y) +
            ∫ y : ℝ, R a y * boundaryFun Ψ y))
        (𝓝[<] a) (𝓝 (∫ y : ℝ, R a y * boundaryFun Ψ y)) := by
      simpa only [zero_add] using hlim1.add (hlim2.add tendsto_const_nhds)
    have hrhs_eq : (∫ y : ℝ, R a y * boundaryFun Ψ y) =
        ∫ y : ℝ, boundaryFun Φ y / ((a : ℂ) + (y : ℂ) * I - z) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_eq_boundaryFun_mulInvSubAddOneToHardyOne Φ] with y hy
      have hne1 : (a : ℂ) + (y : ℂ) * I - z ≠ 0 := add_mul_I_sub_ne_zero hz
      have hne2 : (a : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ) ≠ 0 := fun h0 ↦ by
        have hre : a - (a + 1) = 0 := by simpa using congrArg Complex.re h0
        linarith
      rw [hy]; dsimp [R, c₀]; field_simp [hne1, hne2]; ring
    refine (hrhs_eq ▸ htot).congr' ?_
    filter_upwards [hU, self_mem_nhdsWithin] with a' haU ha'
    have hR_m' : AEStronglyMeasurable (R a') volume :=
      (hR_cont (ha'_ne a' haU)).aestronglyMeasurable
    have hR_m0 : AEStronglyMeasurable (R a) volume := (hR_cont hz).aestronglyMeasurable
    have hΨ_a' : Integrable (fun y : ℝ ↦ Ψ ((a' : ℂ) + (y : ℂ) * I)) volume :=
      memLp_one_iff_integrable.mp (by simpa only [ENNReal.ofReal_one] using Ψ.memLp_vertical ha')
    have hi1 : Integrable
        (fun y : ℝ ↦ R a' y * (Ψ ((a' : ℂ) + (y : ℂ) * I) - boundaryFun Ψ y)) volume :=
      (hΨ_a'.sub hΨ_int).bdd_mul hR_m' (ae_of_all _ (hR_bd a' haU))
    have hi2 : Integrable (fun y : ℝ ↦ (R a' y - R a y) * boundaryFun Ψ y) volume :=
      hΨ_int.bdd_mul (hR_m'.sub hR_m0) (ae_of_all _ (hR_unif a' haU))
    have hi3 : Integrable (fun y : ℝ ↦ R a y * boundaryFun Ψ y) volume :=
      hΨ_int.bdd_mul hR_m0 (ae_of_all _ fun y ↦ by
        have hlow0 : 2 * δ ≤ ‖(a : ℂ) + (y : ℂ) * I - z‖ := by
          have hre : |((a : ℂ) + (y : ℂ) * I - z).re| = 2 * δ := by
            simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
              sub_self, add_zero, δ]
            ring
          exact hre.symm.le.trans (abs_re_le_norm _)
        calc ‖R a y‖ ≤ ‖(1 : ℂ)‖ + ‖c₀‖ * ‖((a : ℂ) + (y : ℂ) * I - z)⁻¹‖ :=
              (norm_add_le _ _).trans (by rw [norm_mul])
          _ ≤ M_R := by
              dsimp only [M_R]
              rw [norm_one, norm_inv]
              have hinv : ‖(a : ℂ) + (y : ℂ) * I - z‖⁻¹ ≤ δ⁻¹ :=
                (inv_anti₀ (by positivity) hlow0).trans (inv_anti₀ hδ (by linarith))
              gcongr)
    have h23 := (integral_add hi2 hi3).symm
    have h123 := (integral_add hi1 (hi2.add hi3)).symm
    dsimp only [Pi.add_apply] at h123
    rw [← hrhs_eq, h23, h123]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hne1 : (a' : ℂ) + (y : ℂ) * I - z ≠ 0 := add_mul_I_sub_ne_zero (ha'_ne a' haU)
    have hne2 : (a' : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ) ≠ 0 := fun h0 ↦ by
      have hre : a' - (a + 1) = 0 := by simpa using congrArg Complex.re h0
      linarith [show a' < a from ha']
    have hΨ_val : Ψ ((a' : ℂ) + (y : ℂ) * I) =
        Φ ((a' : ℂ) + (y : ℂ) * I) * ((a' : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ))⁻¹ :=
      mulInvSubAddOneToHardyOne_apply_of_mem Φ (s := (a' : ℂ) + (y : ℂ) * I) (by
        simp only [mem_leftHalfPlane_iff, add_re, ofReal_re, mul_re, I_re, mul_zero,
          ofReal_im, I_im, mul_one, sub_self, add_zero]
        exact show a' < a from ha')
    have halg : R a' y * (Ψ ((a' : ℂ) + (y : ℂ) * I) - boundaryFun Ψ y) +
        ((R a' y - R a y) * boundaryFun Ψ y + R a y * boundaryFun Ψ y) =
        R a' y * Ψ ((a' : ℂ) + (y : ℂ) * I) := by ring
    dsimp only
    rw [halg, hΨ_val]; dsimp [R, c₀]; field_simp [hne1, hne2]; ring
  exact hsum.const_mul (2 * Real.pi : ℂ)⁻¹

/-- **Boundary Cauchy integral representation on `H^p(ℂ_{<a})` for ALL `1 ≤ p < ∞`**:
for `z.re < a`, `(2π)⁻¹ ∫ y, boundaryFun Φ y / (a + i y - z) = Φ z`. -/
theorem cauchy_integral_boundaryFun_of_re_lt [Fact (1 ≤ p)]
    (Φ : LeftHalfPlaneHardySpace a p) {z : ℂ} (hz : z.re < a) :
    (2 * Real.pi : ℂ)⁻¹ *
        ∫ y : ℝ, boundaryFun Φ y / ((a : ℂ) + (y : ℂ) * I - z) = Φ z := by
  have hnb : (𝓝[<] a).NeBot := nhdsLT_neBot''' a
  have hconst : Tendsto (fun a' : ℝ ↦
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ y : ℝ, Φ ((a' : ℂ) + (y : ℂ) * I) / ((a' : ℂ) + (y : ℂ) * I - z))
      (𝓝[<] a) (𝓝 (Φ z)) := tendsto_const_nhds.congr' <| by
    filter_upwards [Ioo_mem_nhdsLT hz] with a' ha'
    exact (Φ.cauchy_integral_of_lt_of_re_lt ha'.2 ha'.1).symm
  exact tendsto_nhds_unique (Φ.cauchy_integral_boundaryFun_aux hz.ne) hconst

/-- **Exterior boundary Cauchy vanishing on `H^p(ℂ_{<a})` for ALL `1 ≤ p < ∞`**:
for `a < z.re`, `∫ y, boundaryFun Φ y / (a + i y - z) = 0`. -/
theorem cauchy_integral_boundaryFun_of_re_gt [Fact (1 ≤ p)]
    (Φ : LeftHalfPlaneHardySpace a p) {z : ℂ} (hz : a < z.re) :
    ∫ y : ℝ, boundaryFun Φ y / ((a : ℂ) + (y : ℂ) * I - z) = 0 := by
  have hnb : (𝓝[<] a).NeBot := nhdsLT_neBot''' a
  have hconst : Tendsto (fun a' : ℝ ↦
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ y : ℝ, Φ ((a' : ℂ) + (y : ℂ) * I) / ((a' : ℂ) + (y : ℂ) * I - z))
      (𝓝[<] a) (𝓝 0) := tendsto_const_nhds.congr' <| by
    filter_upwards [self_mem_nhdsWithin] with a' ha'
    rw [Φ.cauchy_integral_of_lt_of_re_gt ha' (lt_trans (show a' < a from ha') hz)]
  have h0 := tendsto_nhds_unique (Φ.cauchy_integral_boundaryFun_aux hz.ne') hconst
  exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))

private lemma poissonKernelRight_eq_cauchy_diff (Φ : LeftHalfPlaneHardySpace a p)
    {z : ℂ} (hz : z.re < a) (y : ℝ) :
    (2 * Real.pi : ℂ)⁻¹ *
      (boundaryFun Φ y / ((a : ℂ) + (y : ℂ) * I - z) -
        boundaryFun Φ y /
          ((a : ℂ) + (y : ℂ) * I - (((2 * a - z.re : ℝ) : ℂ) + (z.im : ℂ) * I))) =
      Real.poissonKernelRight (a - z.re) (z.im - y) • boundaryFun Φ y := by
  let z' : ℂ := ((2 * a - z.re : ℝ) : ℂ) + (z.im : ℂ) * I
  have hz' : a < z'.re := by simp [z']; linarith
  have hne1 : (a : ℂ) + (y : ℂ) * I - z ≠ 0 := add_mul_I_sub_ne_zero hz.ne
  have hne2 : (a : ℂ) + (y : ℂ) * I - z' ≠ 0 := add_mul_I_sub_ne_zero hz'.ne'
  have hden : ((a : ℂ) + (y : ℂ) * I - z) * ((a : ℂ) + (y : ℂ) * I - z') =
      -(((a - z.re) ^ 2 + (z.im - y) ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [mul_re, sub_re, add_re, ofReal_re, mul_im, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero, add_im, sub_im, zero_add, z', neg_re, sq]
      ring
    · simp only [mul_im, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero, add_im, sub_im, zero_add, z', neg_im, sq]
      ring
  have hzz' : z - z' = ((-2 * (a - z.re) : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, z']
      ring
    · simp only [sub_im, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
        zero_add, z']
      ring
  rw [Complex.real_smul, Real.poissonKernelRight_apply]
  change (2 * Real.pi : ℂ)⁻¹ *
      (boundaryFun Φ y / ((a : ℂ) + (y : ℂ) * I - z) -
        boundaryFun Φ y / ((a : ℂ) + (y : ℂ) * I - z')) =
    ((a - z.re) / (Real.pi * ((a - z.re) ^ 2 + (z.im - y) ^ 2)) : ℝ) * boundaryFun Φ y
  calc (2 * Real.pi : ℂ)⁻¹ *
        (boundaryFun Φ y / ((a : ℂ) + (y : ℂ) * I - z) -
          boundaryFun Φ y / ((a : ℂ) + (y : ℂ) * I - z'))
      = (2 * Real.pi : ℂ)⁻¹ * boundaryFun Φ y * (z - z') *
          (((a : ℂ) + (y : ℂ) * I - z) * ((a : ℂ) + (y : ℂ) * I - z'))⁻¹ := by
        field_simp [hne1, hne2]; ring
    _ = ((a - z.re) / (Real.pi * ((a - z.re) ^ 2 + (z.im - y) ^ 2)) : ℝ) * boundaryFun Φ y := by
        rw [hden, hzz']
        push_cast
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hpos : (((a - z.re) ^ 2 + (z.im - y) ^ 2 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (by have := sub_pos.mpr hz; positivity)
        field_simp [hpi, hpos]

/-- Integrability of the boundary Poisson integrand for `z.re < a` and `1 ≤ p`. -/
theorem integrable_poissonKernelRight_mul_boundaryFun [Fact (1 ≤ p)]
    (Φ : LeftHalfPlaneHardySpace a p) {z : ℂ} (hz : z.re < a) :
    Integrable (fun y : ℝ ↦
      Real.poissonKernelRight (a - z.re) (z.im - y) • boundaryFun Φ y) volume := by
  let z' : ℂ := ((2 * a - z.re : ℝ) : ℂ) + (z.im : ℂ) * I
  have hz' : a < z'.re := by simp [z']; linarith
  have hi1 := integrable_div_sub_boundaryFun Φ hz.ne
  have hi2 := integrable_div_sub_boundaryFun Φ hz'.ne'
  exact ((hi1.sub hi2).const_mul (2 * Real.pi : ℂ)⁻¹).congr
    (ae_of_all _ fun y ↦ poissonKernelRight_eq_cauchy_diff Φ hz y)

/-- **Boundary Poisson integral representation on `H^p(ℂ_{<a})` for ALL `1 ≤ p < ∞`**:
for `z.re < a`, `Φ z = ∫ y : ℝ, Real.poissonKernelRight (a - z.re) (z.im - y) • boundaryFun Φ y`. -/
theorem eq_integral_poissonKernelRight_boundaryFun [Fact (1 ≤ p)]
    (Φ : LeftHalfPlaneHardySpace a p) {z : ℂ} (hz : z.re < a) :
    Φ z = ∫ y : ℝ, Real.poissonKernelRight (a - z.re) (z.im - y) • boundaryFun Φ y := by
  let z' : ℂ := ((2 * a - z.re : ℝ) : ℂ) + (z.im : ℂ) * I
  have hz' : a < z'.re := by simp [z']; linarith
  have hi1 := integrable_div_sub_boundaryFun Φ hz.ne
  have hi2 := integrable_div_sub_boundaryFun Φ hz'.ne'
  have hc1 := cauchy_integral_boundaryFun_of_re_lt Φ hz
  have hc2 := cauchy_integral_boundaryFun_of_re_gt Φ hz'
  have hsub : Φ z = (2 * Real.pi : ℂ)⁻¹ *
      ∫ y : ℝ, (boundaryFun Φ y / ((a : ℂ) + (y : ℂ) * I - z) -
        boundaryFun Φ y / ((a : ℂ) + (y : ℂ) * I - z')) := by
    rw [integral_sub hi1 hi2, mul_sub, hc1, hc2, mul_zero, sub_zero]
  rw [hsub, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun y ↦ poissonKernelRight_eq_cauchy_diff Φ hz y)

end CauchyAndPoissonGeneral

end LeftHalfPlaneHardySpace
end Complex
