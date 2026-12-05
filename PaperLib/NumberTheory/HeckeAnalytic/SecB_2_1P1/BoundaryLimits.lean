module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_2_1P1.HilbertHardy
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_2_1P1.SubharmonicInterior

import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor
import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.Montel.Basic
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# General `p > 0` Horizontal Boundary Limits and Uniqueness on `H^p(ℂ_{<a})`

This module extends the Hilbert-space boundary theory of `HilbertHardy` and the subharmonic
interior evaluation estimates of `SubharmonicInterior` to **all** exponents `0 < p < ∞` on the
left half-plane Hardy space `Complex.LeftHalfPlaneHardySpace a p`
(following Duren, *Theory of H^p Spaces*, Chapter 11, Corollary to Theorem 11.1):

1. **Almost-everywhere horizontal boundary limits and `L^p(ℝ)` integrability for all `p > 0`**:
   - For `p ≥ 2`, multiplying `Φ s` by `(s - (a + 1))⁻¹` lands in `LeftHalfPlaneHardySpace a 2`
     by Hölder's inequality (`1/p + (1/2 - 1/p) = 1/2`), yielding a.e. horizontal convergence
     `Φ (σ + i y) → boundaryFun Φ y` as `σ → a⁻` and
     `MemLp (boundaryFun Φ) (ENNReal.ofReal p) volume` by Fatou's lemma.
   - For `0 < p < 2`, approximating `Φ` by shifted functions `Φ_n(s) = Φ(s - δ_n)`, factoring via
     the Cayley pullback and `Complex.exists_blaschke_mul_nonvanishing`, extracting `2^k`-th roots
     `V_n` (`2^k * p ≥ 2`) on the simply connected domain `leftHalfPlane a` via
     `TauCeti.exists_differentiableOn_pow_eq`, and passing to locally uniformly convergent
     subsequences via `TauCeti.montel` decomposes `Φ = B * V ^ (2^k)` where `B` is bounded
     holomorphic (`‖B s‖ ≤ 1`) and `V ∈ LeftHalfPlaneHardySpace a (2^k * p)`. Both factors possess
     a.e. horizontal boundary limits, transferring a.e. horizontal convergence and `MemLp` to all
     `p > 0`.
2. **Almost-everywhere boundary nonvanishing and uniqueness on positive-measure sets (`p > 0`)**:
   If `Φ ≠ 0`, then `boundaryFun Φ y ≠ 0` for Lebesgue-almost every `y : ℝ`; hence vanishing on
   any set of nonzero Lebesgue measure (or any nonempty open interval) forces `Φ = 0`.

## Main declarations

* `Complex.LeftHalfPlaneHardySpace.boundaryFun`,
  `Complex.LeftHalfPlaneHardySpace.ae_tendsto_boundaryFun`,
  `Complex.LeftHalfPlaneHardySpace.memLp_boundaryFun`,
  `Complex.LeftHalfPlaneHardySpace.eLpNorm_boundaryFun_le`,
  `Complex.LeftHalfPlaneHardySpace.aestronglyMeasurable_boundaryFun`: a.e. horizontal boundary
  trace and `L^p(ℝ)` norm bound for all `p > 0`.
* `Complex.LeftHalfPlaneHardySpace.ae_ne_zero_boundaryFun`,
  `Complex.LeftHalfPlaneHardySpace.eq_zero_of_ae_eq_zero_on_pos_measure_boundaryFun`,
  `Complex.LeftHalfPlaneHardySpace.eq_zero_of_eq_zero_on_Ioo_boundaryFun`: boundary nonvanishing
  and uniqueness on positive-measure sets for all `p > 0`.

## Source correspondence

Standalone reusable `H^p(ℂ_{<a})` (`p > 0`) boundary limit and uniqueness theory
(following Duren, *Theory of H^p Spaces*, Chapter 11, Corollary to Theorem 11.1).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Complex
namespace LeftHalfPlaneHardySpace

private lemma nhdsLT_neBot' (a : ℝ) : (𝓝[<] a).NeBot := nhdsWithin_Iio_neBot (le_refl a)

private lemma lintegral_enorm_rpow_le_of_eLpNorm_le {f : ℝ → ℂ} {p : ℝ} {C : ℝ≥0∞}
    (hp : 0 < p) (hf : Continuous f) (hbd : eLpNorm f (ENNReal.ofReal p) volume ≤ C) :
    ∫⁻ y : ℝ, ‖f y‖ₑ ^ p ≤ C ^ p := by
  have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp.le] at hbd
  calc ∫⁻ y : ℝ, ‖f y‖ₑ ^ p
      = ((∫⁻ y : ℝ, ‖f y‖ₑ ^ p) ^ (1 / p)) ^ p := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
    _ ≤ C ^ p := ENNReal.rpow_le_rpow hbd hp.le

private lemma isInLeftHalfPlaneHardy_of_forall_vertical_le {f : ℂ → ℂ} {a p M : ℝ}
    (hf : DifferentiableOn ℂ f (leftHalfPlane a))
    (hbd : ∀ {σ : ℝ}, σ < a →
      eLpNorm (fun y : ℝ ↦ f ((σ : ℂ) + (y : ℂ) * I)) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal M) : IsInLeftHalfPlaneHardy a p f :=
  ⟨hf, ne_of_lt ((iSup_le fun σ ↦ hbd σ.2).trans_lt ENNReal.ofReal_lt_top)⟩

/-! ### Part 1: General `p > 0` Horizontal Boundary Trace and `L^p(ℝ)` Bound -/

section BoundaryTraceGeneral
variable {a p : ℝ}

/-- The pointwise horizontal boundary trace
`boundaryFun Φ y := limUnder (𝓝[<] a) (fun σ ↦ Φ (σ + i y))`
for any `Φ : LeftHalfPlaneHardySpace a p` (`p > 0`). -/
def boundaryFun (Φ : LeftHalfPlaneHardySpace a p) (y : ℝ) : ℂ :=
  limUnder (𝓝[<] a) (fun σ : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I))

/-- Definitional formula for `LeftHalfPlaneHardySpace.boundaryFun`. -/
theorem boundaryFun_def (Φ : LeftHalfPlaneHardySpace a p) (y : ℝ) :
    boundaryFun Φ y = limUnder (𝓝[<] a) (fun σ : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I)) := rfl

/-- Boundary trace of the zero function vanishes everywhere. -/
@[simp] theorem boundaryFun_zero (y : ℝ) :
    boundaryFun (0 : LeftHalfPlaneHardySpace a p) y = 0 := by
  have : (𝓝[<] a).NeBot := nhdsLT_neBot' a
  exact (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℂ)) (𝓝[<] a) (𝓝 0)).limUnder_eq

private lemma eLpNorm_le_of_lintegral_enorm_rpow_le' {f : ℝ → ℂ} {p M : ℝ} (hp : 0 < p)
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

/-- Uniform `L^r(ℝ)` bound for `y ↦ (σ + i y - (a + 1))⁻¹` across all `σ < a` when `1 < r`. -/
private lemma integrable_and_eLpNorm_inv_sub_add_one_le (a : ℝ) {r : ℝ} (hr : 1 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {σ : ℝ}, σ < a →
      eLpNorm (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ))⁻¹)
        (ENNReal.ofReal r) volume ≤ ENNReal.ofReal C := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hint : Integrable (fun y : ℝ ↦ (1 + y ^ 2) ^ (-r / 2)) volume := by
    have h1 := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := (volume : Measure ℝ))
      (by simp; linarith : (Module.finrank ℝ ℝ : ℝ) < r)
    simpa [Real.norm_eq_abs, sq_abs] using h1
  let Ival : ℝ := ∫ y : ℝ, (1 + y ^ 2) ^ (-r / 2)
  have hIval_nn : 0 ≤ Ival := integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  refine ⟨Ival ^ (1 / r), Real.rpow_nonneg hIval_nn _, fun {σ} hσ ↦ ?_⟩
  have hcont : Continuous (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ))⁻¹) := by
    refine ((by fun_prop : Continuous fun y : ℝ ↦
        (σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ)).inv₀ ?_)
    intro y h0
    have hre : σ - (a + 1) = 0 := by simpa using congrArg Complex.re h0
    linarith
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top
    hcont.aestronglyMeasurable, eLpNorm', ENNReal.toReal_ofReal hr_pos.le]
  have hpt : ∀ y : ℝ,
      ‖((σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ))⁻¹‖ₑ ^ r ≤
        ENNReal.ofReal ((1 + y ^ 2) ^ (-r / 2)) := fun y ↦ by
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
  have hlint : ∫⁻ y : ℝ, ‖((σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ))⁻¹‖ₑ ^ r ≤
      ENNReal.ofReal Ival := by
    calc ∫⁻ y : ℝ, ‖((σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ))⁻¹‖ₑ ^ r
        ≤ ∫⁻ y : ℝ, ENNReal.ofReal ((1 + y ^ 2) ^ (-r / 2)) := lintegral_mono hpt
      _ = ENNReal.ofReal Ival :=
          (ofReal_integral_eq_lintegral_ofReal hint
            (ae_of_all _ fun _ ↦ Real.rpow_nonneg (by positivity) _)).symm
  calc (∫⁻ y : ℝ, ‖((σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ))⁻¹‖ₑ ^ r) ^ (1 / r)
      ≤ ENNReal.ofReal Ival ^ (1 / r) := ENNReal.rpow_le_rpow hlint (by positivity)
    _ = ENNReal.ofReal (Ival ^ (1 / r)) := ENNReal.ofReal_rpow_of_nonneg hIval_nn (by positivity)

private def invSubAddOneVerticalENormBound (a : ℝ) {r : ℝ} (hr : 1 < r) : ℝ :=
  Classical.choose (integrable_and_eLpNorm_inv_sub_add_one_le a hr)

private lemma eLpNorm_inv_sub_add_one_le (a : ℝ) {r : ℝ} (hr : 1 < r) {σ : ℝ} (hσ : σ < a) :
    eLpNorm (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ))⁻¹)
      (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (invSubAddOneVerticalENormBound a hr) :=
  (Classical.choose_spec (integrable_and_eLpNorm_inv_sub_add_one_le a hr)).2 hσ

/-- For `p ≥ 2` and `Φ : LeftHalfPlaneHardySpace a p`, multiplying `Φ s` by `(s - (a + 1))⁻¹`
produces an element of `LeftHalfPlaneHardySpace a 2`. -/
private def mulInvSubAddOneToHardyTwo (hp2 : 2 ≤ p) (Φ : LeftHalfPlaneHardySpace a p) :
    LeftHalfPlaneHardySpace a 2 := by
  have hp_pos : 0 < p := by linarith
  let F : ℂ → ℂ := fun s ↦ Φ s * (s - ((a + 1 : ℝ) : ℂ))⁻¹
  have hF_diff : DifferentiableOn ℂ F (leftHalfPlane a) := by
    refine Φ.differentiableOn.mul ((differentiableOn_id.sub (differentiableOn_const _)).inv ?_)
    intro s hs h0
    have hre : s.re - (a + 1) = 0 := by simpa using congrArg Complex.re h0
    change s.re < a at hs
    linarith
  by_cases hp_eq2 : (2 : ℝ) = p
  · subst hp_eq2
    refine mkOfDifferentiableOn F hF_diff
      (isInLeftHalfPlaneHardy_of_forall_vertical_le hF_diff
        (M := (leftHalfPlaneHardyENorm a 2 Φ).toReal) fun {σ} hσ ↦ ?_).2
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
      rw [mem_leftHalfPlane_iff, add_re, ofReal_re, mul_re, ofReal_re, I_re, ofReal_im, I_im]
      linarith).aestronglyMeasurable hpt).trans (eLpNorm_vertical_le_leftHalfPlaneHardyENorm hσ)
  · have hp_gt2 : 2 < p := lt_of_le_of_ne hp2 hp_eq2
    set r : ℝ := 2 * p / (p - 2)
    have hr_gt2 : 2 < r := by dsimp [r]; rw [lt_div_iff₀ (by linarith)]; nlinarith
    have hr_gt1 : 1 < r := by linarith
    refine mkOfDifferentiableOn F hF_diff
      (isInLeftHalfPlaneHardy_of_forall_vertical_le hF_diff
        (M := (leftHalfPlaneHardyENorm a p Φ).toReal * invSubAddOneVerticalENormBound a hr_gt1)
        fun {σ} hσ ↦ ?_).2
    have h1 : eLpNorm (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I)) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (leftHalfPlaneHardyENorm a p Φ).toReal :=
      Φ.eLpNorm_vertical_le_ofReal_toReal hσ
    have h2 : eLpNorm (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ))⁻¹)
        (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (invSubAddOneVerticalENormBound a hr_gt1) :=
      eLpNorm_inv_sub_add_one_le a hr_gt1 hσ
    have hht : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal r) (ENNReal.ofReal 2) :=
      ⟨by
        rw [← ENNReal.ofReal_inv_of_pos hp_pos, ← ENNReal.ofReal_inv_of_pos (by linarith),
          ← ENNReal.ofReal_inv_of_pos zero_lt_two,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; dsimp [r]; field_simp [hp_pos.ne', (show p - 2 ≠ 0 by linarith)]; ring⟩
    have hmul := MeasureTheory.eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm
      (μ := volume) (p := ENNReal.ofReal p) (q := ENNReal.ofReal r) (r := ENNReal.ofReal 2)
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

private lemma mulInvSubAddOneToHardyTwo_apply_of_mem (hp2 : 2 ≤ p)
    (Φ : LeftHalfPlaneHardySpace a p) {s : ℂ} (hs : s ∈ leftHalfPlane a) :
    mulInvSubAddOneToHardyTwo hp2 Φ s = Φ s * (s - ((a + 1 : ℝ) : ℂ))⁻¹ := by
  dsimp [mulInvSubAddOneToHardyTwo]
  split_ifs with h
  · subst h; exact mkOfDifferentiableOn_apply_of_mem _ _ hs
  · exact mkOfDifferentiableOn_apply_of_mem _ _ hs

/-- Almost-everywhere horizontal boundary convergence for `2 ≤ p`. -/
private lemma ae_tendsto_boundaryFun_of_two_le (hp2 : 2 ≤ p) (Φ : LeftHalfPlaneHardySpace a p) :
    ∀ᵐ y : ℝ ∂volume,
      Tendsto (fun σ : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I)) (𝓝[<] a) (𝓝 (boundaryFun Φ y)) := by
  let Ψ : LeftHalfPlaneHardySpace a 2 := mulInvSubAddOneToHardyTwo hp2 Φ
  filter_upwards [Ψ.ae_tendsto_boundaryFunTwo] with y hy
  have hc_lin : ContinuousAt (fun σ : ℝ ↦ (σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ)) a :=
    (Complex.continuous_ofReal.continuousAt.add continuousAt_const).sub continuousAt_const
  have hlim_prod : Tendsto (fun σ : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I)) (𝓝[<] a)
      (𝓝 (((a : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ)) * boundaryFunTwo Ψ y)) := by
    have hm := (hc_lin.tendsto.mono_left nhdsWithin_le_nhds).mul hy
    refine hm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ_lt : σ < a := hσ
    have hsa : (σ : ℂ) + (y : ℂ) * I ∈ leftHalfPlane a := by
      rw [mem_leftHalfPlane_iff, add_re, ofReal_re, mul_re, ofReal_re, I_re, ofReal_im, I_im]
      linarith
    have hne_σ : (σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ) ≠ 0 := fun h0 ↦ by
      have hre : σ - (a + 1) = 0 := by simpa using congrArg Complex.re h0
      linarith
    have hΨ_val : Ψ ((σ : ℂ) + (y : ℂ) * I) =
        Φ ((σ : ℂ) + (y : ℂ) * I) * ((σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ))⁻¹ :=
      mulInvSubAddOneToHardyTwo_apply_of_mem hp2 Φ hsa
    rw [hΨ_val]
    field_simp [hne_σ]
  have : (𝓝[<] a).NeBot := nhdsLT_neBot' a
  rwa [boundaryFun_def, hlim_prod.limUnder_eq]

/-- Any bounded holomorphic function `f : ℂ → ℂ` on `leftHalfPlane a` (`‖f s‖ ≤ M`) has
a.e. horizontal boundary limits `limUnder (𝓝[<] a) (fun σ ↦ f (σ + i y))`. -/
private lemma ae_tendsto_of_bounded_differentiableOn {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (leftHalfPlane a)) {M : ℝ}
    (hf_bound : ∀ s ∈ leftHalfPlane a, ‖f s‖ ≤ M) :
    ∀ᵐ y : ℝ ∂volume,
      Tendsto (fun σ : ℝ ↦ f ((σ : ℂ) + (y : ℂ) * I)) (𝓝[<] a)
        (𝓝 (limUnder (𝓝[<] a) (fun σ : ℝ ↦ f ((σ : ℂ) + (y : ℂ) * I)))) := by
  have hM_nn : 0 ≤ M := (norm_nonneg (f ((a - 1 : ℝ) : ℂ))).trans (hf_bound _ (by simp))
  obtain ⟨C2, -, hC2_bound⟩ := integrable_and_eLpNorm_inv_sub_add_one_le a one_lt_two
  let g : ℂ → ℂ := fun s ↦ f s * (s - ((a + 1 : ℝ) : ℂ))⁻¹
  have hg_diff : DifferentiableOn ℂ g (leftHalfPlane a) := by
    refine hf_diff.mul ((differentiableOn_id.sub (differentiableOn_const _)).inv ?_)
    intro s hs h0
    have hre : s.re - (a + 1) = 0 := by simpa using congrArg Complex.re h0
    change s.re < a at hs; linarith
  let Ψ : LeftHalfPlaneHardySpace a 2 := mkOfDifferentiableOn g hg_diff
    (isInLeftHalfPlaneHardy_of_forall_vertical_le (M := M * C2) hg_diff
      fun {σ} hσ ↦ by
        have hg_meas : AEStronglyMeasurable
            (fun y : ℝ ↦ g ((σ : ℂ) + (y : ℂ) * I)) volume :=
          (hg_diff.continuousOn.comp_continuous (by fun_prop) fun y ↦ by
            rw [mem_leftHalfPlane_iff, add_re, ofReal_re, mul_re, ofReal_re, I_re, ofReal_im, I_im]
            linarith).aestronglyMeasurable
        rw [ENNReal.ofReal_mul hM_nn]
        have hsc := eLpNorm_const_smul (M : ℂ)
          (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ))⁻¹)
          (ENNReal.ofReal 2) volume
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hM_nn] at hsc
        refine (eLpNorm_mono_eNorm hg_meas fun y ↦ ?_).trans
          (hsc.trans_le (mul_le_mul_of_nonneg_left (hC2_bound hσ) zero_le))
        have hsa : (σ : ℂ) + (y : ℂ) * I ∈ leftHalfPlane a := by
          rw [mem_leftHalfPlane_iff, add_re, ofReal_re, mul_re, ofReal_re, I_re, ofReal_im, I_im]
          linarith
        dsimp [g]
        rw [eNorm_mul, eNorm_mul, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
          Complex.norm_real, Real.norm_of_nonneg hM_nn]
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hf_bound _ hsa)) zero_le).2
  filter_upwards [Ψ.ae_tendsto_boundaryFunTwo] with y hy
  have hc_lin : ContinuousAt (fun σ : ℝ ↦ (σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ)) a :=
    (Complex.continuous_ofReal.continuousAt.add continuousAt_const).sub continuousAt_const
  have hlim_prod : Tendsto (fun σ : ℝ ↦ f ((σ : ℂ) + (y : ℂ) * I)) (𝓝[<] a)
      (𝓝 (((a : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ)) * boundaryFunTwo Ψ y)) := by
    have hm := (hc_lin.tendsto.mono_left nhdsWithin_le_nhds).mul hy
    refine hm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ_lt : σ < a := hσ
    have hsa : (σ : ℂ) + (y : ℂ) * I ∈ leftHalfPlane a := by
      rw [mem_leftHalfPlane_iff, add_re, ofReal_re, mul_re, ofReal_re, I_re, ofReal_im, I_im]
      linarith
    have hne_σ : (σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ) ≠ 0 := fun h0 ↦ by
      have hre : σ - (a + 1) = 0 := by simpa using congrArg Complex.re h0
      linarith
    have hΨ_val : Ψ ((σ : ℂ) + (y : ℂ) * I) =
        f ((σ : ℂ) + (y : ℂ) * I) * ((σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ))⁻¹ :=
      mkOfDifferentiableOn_apply_of_mem (Φ := g) hg_diff _ hsa
    rw [hΨ_val]
    field_simp [hne_σ]
  have : (𝓝[<] a).NeBot := nhdsLT_neBot' a
  rwa [hlim_prod.limUnder_eq]

/-- Measure-class equivalence between `(-π, π)` under `θ ↦ Real.tan (θ / 2)` and `ℝ` under
`volume`. -/
private lemma ae_comp_tan_div_two_iff {P : ℝ → Prop} :
    (∀ᵐ θ ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi), P (Real.tan (θ / 2))) ↔
      ∀ᵐ y : ℝ ∂volume, P y := by
  have htan_m : Measurable (fun θ : ℝ ↦ Real.tan (θ / 2)) := by
    have : Real.tan = fun x ↦ Real.sin x / Real.cos x := funext Real.tan_eq_sin_div_cos
    rw [this]
    exact (Real.measurable_sin.div Real.measurable_cos).comp (measurable_id.div_const 2)
  have hiff : ∀ S : Set ℝ, MeasurableSet S →
      (volume.restrict (Set.Ioo (-Real.pi) Real.pi) ((fun θ : ℝ ↦ Real.tan (θ / 2)) ⁻¹' S) = 0 ↔
        volume S = 0) := fun S hS ↦ by
    let g : ℝ → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
    have hg0 : ∀ t : ℝ, 0 ≤ g t := fun t ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t
    have hg1 : ∀ t : ℝ, g t ≤ 1 := fun t ↦ by dsimp [g]; by_cases ht : t ∈ S <;> simp [ht]
    have hint_R : Integrable (fun t : ℝ ↦ Real.poissonKernelRight 1 t * g t) volume := by
      refine (Real.integrable_poissonKernelRight zero_lt_one).mono'
        ((Real.continuous_poissonKernelRight one_ne_zero).aestronglyMeasurable.mul
          (aestronglyMeasurable_const.indicator hS)) (.of_forall fun t ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.poissonKernelRight_nonneg zero_le_one t) (hg0 t))]
      exact mul_le_of_le_one_right (Real.poissonKernelRight_nonneg zero_le_one t) (hg1 t)
    have hint_Ioo : IntegrableOn (fun θ : ℝ ↦ g (Real.tan (θ / 2)))
        (Set.Ioo (-Real.pi) Real.pi) volume :=
      (integrableOn_const (C := (1 : ℝ)) (hs := by simp [Real.volume_Ioo])).mono'
        (aestronglyMeasurable_const.indicator (htan_m hS))
        (ae_of_all _ fun θ ↦ by rw [Real.norm_of_nonneg (hg0 _)]; exact hg1 _)
    have hcov : (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioo (-Real.pi) Real.pi, g (Real.tan (θ / 2)) =
        ∫ y : ℝ, Real.poissonKernelRight 1 y * g y := by
      have h1 : (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioo (-Real.pi) Real.pi, g (-1 * Real.tan (θ / 2)) =
          ∫ t : ℝ, Real.poissonKernelRight 1 t * g t := by
        simpa only [smul_eq_mul] using Real.integral_Ioo_neg_pi_pi_comp_tan zero_lt_one g
      have hneg_Ioo : ∫ θ in Set.Ioo (-Real.pi) Real.pi, g (-1 * Real.tan (θ / 2)) =
          ∫ θ in Set.Ioo (-Real.pi) Real.pi, g (Real.tan (θ / 2)) := by
        have hpre : (fun θ : ℝ ↦ -θ) ⁻¹' Set.Ioo (-Real.pi) Real.pi =
            Set.Ioo (-Real.pi) Real.pi := by
          ext θ; simp only [mem_preimage, mem_Ioo]
          constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
        rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
          (Homeomorph.neg ℝ).measurableEmbedding (fun θ : ℝ ↦ g (-1 * Real.tan (θ / 2)))
          (Set.Ioo (-Real.pi) Real.pi), hpre]
        refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
        simp only [neg_div, Real.tan_neg]
        ring_nf
      rwa [hneg_Ioo] at h1
    have hlhs : ∫ θ in Set.Ioo (-Real.pi) Real.pi, g (Real.tan (θ / 2)) = 0 ↔
        volume.restrict (Set.Ioo (-Real.pi) Real.pi)
          ((fun θ : ℝ ↦ Real.tan (θ / 2)) ⁻¹' S) = 0 := by
      rw [integral_eq_zero_iff_of_nonneg (fun θ ↦ hg0 _) hint_Ioo, Filter.EventuallyEq, ae_iff]
      have heq_set : {θ : ℝ | ¬ g (Real.tan (θ / 2)) = 0} =
          (fun θ : ℝ ↦ Real.tan (θ / 2)) ⁻¹' S := by
        ext θ; dsimp [g]; by_cases hθ : Real.tan (θ / 2) ∈ S <;> simp [hθ]
      change volume.restrict (Set.Ioo (-Real.pi) Real.pi)
          {θ : ℝ | ¬ g (Real.tan (θ / 2)) = 0} = 0 ↔
        volume.restrict (Set.Ioo (-Real.pi) Real.pi) ((fun θ : ℝ ↦ Real.tan (θ / 2)) ⁻¹' S) = 0
      rw [heq_set]
    have hrhs : ∫ y : ℝ, Real.poissonKernelRight 1 y * g y = 0 ↔ volume S = 0 := by
      rw [integral_eq_zero_iff_of_nonneg
          (fun y ↦ mul_nonneg (Real.poissonKernelRight_nonneg zero_le_one y) (hg0 y)) hint_R,
        Filter.EventuallyEq, ae_iff]
      have heq_set : {y : ℝ | ¬ Real.poissonKernelRight 1 y * g y = 0} = S := by
        ext y; dsimp [g]
        have hp := (Real.poissonKernelRight_pos zero_lt_one y).ne'
        by_cases hy : y ∈ S <;> simp [hy, hp]
      change volume {y : ℝ | ¬ Real.poissonKernelRight 1 y * g y = 0} = 0 ↔ volume S = 0
      rw [heq_set]
    rw [← hlhs, ← hrhs, ← hcov, mul_eq_zero, inv_eq_zero, or_iff_right Real.two_pi_pos.ne']
  constructor
  · intro h
    rw [ae_iff] at h ⊢
    let μI : Measure ℝ := volume.restrict (Set.Ioo (-Real.pi) Real.pi)
    let U : Set ℝ := toMeasurable μI {θ : ℝ | ¬ P (Real.tan (θ / 2))}
    have hU_meas : MeasurableSet U := measurableSet_toMeasurable μI _
    have hU0 : μI U = 0 := by dsimp [U]; rwa [measure_toMeasurable]
    let invTan : ℝ → ℝ := fun y ↦ 2 * Real.arctan y
    have hinvTan_meas : Measurable invTan :=
      (continuous_const.mul Real.continuous_arctan).measurable
    let T : Set ℝ := invTan ⁻¹' U
    have hT_meas : MeasurableSet T := hinvTan_meas hU_meas
    have hsub_T : {y : ℝ | ¬ P y} ⊆ T := by
      intro y hy
      change 2 * Real.arctan y ∈ U
      refine subset_toMeasurable μI _ ?_
      change ¬ P (Real.tan (2 * Real.arctan y / 2))
      rwa [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.tan_arctan]
    have hT_pre : μI ((fun θ : ℝ ↦ Real.tan (θ / 2)) ⁻¹' T) = 0 := by
      dsimp [μI]; rw [Measure.restrict_apply (htan_m hT_meas)]
      have hsub_U : (fun θ : ℝ ↦ Real.tan (θ / 2)) ⁻¹' T ∩ Set.Ioo (-Real.pi) Real.pi ⊆
          U ∩ Set.Ioo (-Real.pi) Real.pi := by
        rintro θ ⟨hθT, hθ1, hθ2⟩
        refine ⟨?_, hθ1, hθ2⟩
        change 2 * Real.arctan (Real.tan (θ / 2)) ∈ U at hθT
        rwa [Real.arctan_tan (by linarith) (by linarith),
          mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hθT
      have hU_inter : volume (U ∩ Set.Ioo (-Real.pi) Real.pi) = 0 := by
        dsimp [μI] at hU0; rwa [← Measure.restrict_apply hU_meas]
      exact le_antisymm ((measure_mono hsub_U).trans hU_inter.le) zero_le
    have hT0 := (hiff T hT_meas).mp hT_pre
    exact le_antisymm ((measure_mono hsub_T).trans hT0.le) zero_le
  · intro h
    rw [ae_iff] at h ⊢
    let S := toMeasurable volume {y : ℝ | ¬ P y}
    have hS0 : volume S = 0 := by rwa [measure_toMeasurable]
    have hS_pre := (hiff S (measurableSet_toMeasurable volume _)).mpr hS0
    exact le_antisymm ((measure_mono (preimage_mono (subset_toMeasurable _ _))).trans hS_pre.le)
      zero_le

/-- Transferring an `AddCircle.haarAddCircle`-a.e. property on `UnitAddCircle` to
`volume.restrict (Set.Ioo (-Real.pi) Real.pi)` via `θ ↦ (θ / (2 * Real.pi) : UnitAddCircle)`. -/
private lemma ae_Ioo_div_two_pi_of_haar {P : UnitAddCircle → Prop}
    (h : ∀ᵐ u : UnitAddCircle ∂AddCircle.haarAddCircle (T := 1), P u) :
    ∀ᵐ θ : ℝ ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi),
      P (((θ / (2 * Real.pi) : ℝ)) : UnitAddCircle) := by
  have hvol_eq : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have h1_mp := AddCircle.measurePreserving_mk (T := (1 : ℝ)) (-(1 / 2 : ℝ))
  let fdiv : ℝ → ℝ := fun θ ↦ θ / (2 * Real.pi)
  have hfdiv_meas : Measurable fdiv := measurable_id.div_const (2 * Real.pi)
  have h2_mp : MeasurePreserving fdiv
      ((ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioo (-Real.pi) Real.pi))
      (volume.restrict (Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1))) := by
    refine ⟨hfdiv_meas, ?_⟩
    rw [Measure.map_smul]
    swap
    · exact hfdiv_meas.aemeasurable
    ext s hs
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.map_apply hfdiv_meas hs,
      Measure.restrict_apply (hfdiv_meas hs),
      show Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) = Set.Ioc (-(1 / 2 : ℝ)) (1 / 2) by
        congr 1; norm_num,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
      Measure.restrict_apply hs]
    have hpre : fdiv ⁻¹' s ∩ Set.Ioo (-Real.pi) Real.pi =
        fdiv ⁻¹' (s ∩ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) := by
      ext θ; simp only [fdiv, mem_inter_iff, mem_preimage, mem_Ioo]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, (lt_div_iff₀ Real.two_pi_pos).mpr (by linarith),
          (div_lt_iff₀ Real.two_pi_pos).mpr (by linarith)⟩
      · rintro ⟨h1, h2, h3⟩
        rw [lt_div_iff₀ Real.two_pi_pos] at h2; rw [div_lt_iff₀ Real.two_pi_pos] at h3
        exact ⟨h1, by linarith, by linarith⟩
    rw [hpre]
    have hvol_fdiv : volume (fdiv ⁻¹' (s ∩ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2))) =
        ENNReal.ofReal (2 * Real.pi) * volume (s ∩ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) := by
      change volume ((fun θ : ℝ ↦ θ * (2 * Real.pi)⁻¹) ⁻¹'
          (s ∩ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2))) = _
      rw [Real.volume_preimage_mul_right (inv_ne_zero Real.two_pi_pos.ne'),
        inv_inv, abs_of_pos Real.two_pi_pos]
    rw [hvol_fdiv, ← mul_assoc, ENNReal.inv_mul_cancel
      (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top, one_mul]
  have hmp : MeasurePreserving (fun θ : ℝ ↦ ((θ / (2 * Real.pi) : ℝ) : UnitAddCircle))
      ((ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioo (-Real.pi) Real.pi))
      AddCircle.haarAddCircle := by
    rw [← hvol_eq]
    exact h1_mp.comp h2_mp
  have hae_smul := hmp.quasiMeasurePreserving.ae h
  have hc0 : (ENNReal.ofReal (2 * Real.pi))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  rw [ae_iff] at hae_smul ⊢
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_eq_zero, hc0, false_or]
    at hae_smul
  exact hae_smul

/-- If `B_disk : HInftyBanachAlg (ball 0 1)` is inner (`IsInnerElement B_disk`), then the
Cayley-pulled-back function `Bn(s) := bcfZeroExtend B_disk.1 (rightHalfPlaneCayleyInv 0 1 (a - s))`
has horizontal boundary limit of modulus `1` for Lebesgue-almost every `y : ℝ`. -/
private lemma ae_tendsto_norm_cayley_inner_one (a : ℝ)
    {B_disk : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsInnerElement B_disk) :
    ∀ᵐ y : ℝ ∂volume,
      Tendsto (fun σ : ℝ ↦
        ‖bcfZeroExtend B_disk.1
          (rightHalfPlaneCayleyInv 0 1 ((a : ℂ) - ((σ : ℂ) + (y : ℂ) * I)))‖)
        (𝓝[<] a) (𝓝 1) := by
  let invC : ℂ → ℂ := fun s ↦ rightHalfPlaneCayleyInv 0 1 ((a : ℂ) - s)
  have hinvC_maps : ∀ s ∈ leftHalfPlane a, invC s ∈ ball (0 : ℂ) 1 := fun s hs ↦
    mem_ball_zero_iff.mpr (norm_rightHalfPlaneCayleyInv_lt_one zero_lt_one
      (by simp; linarith [show s.re < a from hs]))
  have hinvC_diff : DifferentiableOn ℂ invC (leftHalfPlane a) :=
    (analyticOnNhd_rightHalfPlaneCayleyInv zero_lt_one).differentiableOn.comp
      ((differentiableOn_const _).sub differentiableOn_id)
      fun s hs ↦ by simp; linarith [show s.re < a from hs]
  let Bn : ℂ → ℂ := fun s ↦ bcfZeroExtend B_disk.1 (invC s)
  have hBn_diff : DifferentiableOn ℂ Bn (leftHalfPlane a) :=
    (isBoundedHolomorphicOn_bcfZeroExtend B_disk).1.comp hinvC_diff hinvC_maps
  have hBn_le1 : ∀ s ∈ leftHalfPlane a, ‖Bn s‖ ≤ 1 := fun s hs ↦
    (norm_bcfZeroExtend_le_norm B_disk (invC s)).trans hB.norm_le_one
  let b_R : ℝ → ℂ := fun y ↦ limUnder (𝓝[<] a) (fun σ : ℝ ↦ Bn ((σ : ℂ) + (y : ℂ) * I))
  have hae_b : ∀ᵐ y : ℝ ∂volume,
      Tendsto (fun σ : ℝ ↦ Bn ((σ : ℂ) + (y : ℂ) * I)) (𝓝[<] a) (𝓝 (b_R y)) :=
    ae_tendsto_of_bounded_differentiableOn hBn_diff hBn_le1
  obtain ⟨C2, -, hC2_bound⟩ := integrable_and_eLpNorm_inv_sub_add_one_le a one_lt_two
  let g : ℂ → ℂ := fun s ↦ Bn s * (s - ((a + 1 : ℝ) : ℂ))⁻¹
  have hg_diff : DifferentiableOn ℂ g (leftHalfPlane a) := by
    refine hBn_diff.mul ((differentiableOn_id.sub (differentiableOn_const _)).inv ?_)
    intro s hs h0
    have hre : s.re - (a + 1) = 0 := by simpa using congrArg Complex.re h0
    change s.re < a at hs; linarith
  let Ψ : LeftHalfPlaneHardySpace a 2 := mkOfDifferentiableOn g hg_diff
    (isInLeftHalfPlaneHardy_of_forall_vertical_le (M := C2) hg_diff
      fun {σ} hσ ↦ by
        have hg_meas : AEStronglyMeasurable
            (fun y : ℝ ↦ g ((σ : ℂ) + (y : ℂ) * I)) volume :=
          (hg_diff.continuousOn.comp_continuous (by fun_prop) fun y ↦ by
            rw [mem_leftHalfPlane_iff, add_re, ofReal_re, mul_re, ofReal_re, I_re, ofReal_im, I_im]
            linarith).aestronglyMeasurable
        refine (eLpNorm_mono_eNorm hg_meas fun y ↦ ?_).trans (hC2_bound hσ)
        have hsa : (σ : ℂ) + (y : ℂ) * I ∈ leftHalfPlane a := by
          rw [mem_leftHalfPlane_iff, add_re, ofReal_re, mul_re, ofReal_re, I_re, ofReal_im, I_im]
          linarith
        dsimp [g]; rw [eNorm_mul, ← ofReal_norm]
        exact mul_le_of_le_one_left (by simp) (ENNReal.ofReal_le_one.mpr (hBn_le1 _ hsa))).2
  have hbΨ_ae : ∀ᵐ y : ℝ ∂volume,
      boundaryFunTwo Ψ y = b_R y * ((a : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ))⁻¹ := by
    filter_upwards [Ψ.ae_tendsto_boundaryFunTwo, hae_b] with y hyΨ hyb
    have hne : (a : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ) ≠ 0 := fun h0 ↦ by
      have hre : a - (a + 1) = 0 := by simpa using congrArg Complex.re h0
      linarith
    have hc_inv : ContinuousAt (fun σ : ℝ ↦ ((σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ))⁻¹) a :=
      ((Complex.continuous_ofReal.continuousAt.add continuousAt_const).sub
        continuousAt_const).inv₀ hne
    have hlim : Tendsto (fun σ : ℝ ↦ Ψ ((σ : ℂ) + (y : ℂ) * I)) (𝓝[<] a)
        (𝓝 (b_R y * ((a : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ))⁻¹)) := by
      refine (hyb.mul (hc_inv.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      have hσ_lt : σ < a := hσ
      have hsa : (σ : ℂ) + (y : ℂ) * I ∈ leftHalfPlane a := by
        rw [mem_leftHalfPlane_iff, add_re, ofReal_re, mul_re, ofReal_re, I_re, ofReal_im, I_im]
        linarith
      exact (mkOfDifferentiableOn_apply_of_mem hg_diff _ hsa).symm
    have : (𝓝[<] a).NeBot := nhdsLT_neBot' a
    exact tendsto_nhds_unique hyΨ hlim
  obtain ⟨hPull, hhPull_disk, hhPull_bdy⟩ := Ψ.exists_hardySpace_pullback_leftHalfPlane zero_lt_one
  have hvol_eq : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have hB_rad : ∀ᵐ θ : ℝ ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi),
      Tendsto (fun r : ℝ ↦
        ‖bcfZeroExtend B_disk.1 ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖)
        (𝓝[<] 1) (𝓝 1) := by
    have h1 : ∀ᵐ t : UnitAddCircle ∂AddCircle.haarAddCircle,
        Tendsto (fun r : ℝ ↦ ‖bcfZeroExtend B_disk.1 ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖)
          (𝓝[<] 1) (𝓝 1) := by
      rw [← hvol_eq]; exact hB.ae_tendsto_norm_radial_one
    refine (ae_Ioo_div_two_pi_of_haar h1).mono fun θ hθ ↦ hθ.congr fun r ↦ ?_
    congr 3; rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]; congr 1
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    push_cast; field_simp [h2pi]
  obtain ⟨rs, hrs_mem, hrs_tend⟩ : ∃ rs : ℕ → ℝ,
      (∀ n, rs n ∈ Set.Ioo (0 : ℝ) 1) ∧ Tendsto rs atTop (𝓝[<] 1) := by
    refine ⟨fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2), fun n ↦ ⟨?_, ?_⟩, ?_⟩
    · have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity])
      linarith
    · exact sub_lt_self 1 (by positivity)
    · refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦
        sub_lt_self 1 (by positivity)⟩
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (p := (2 : ℝ≥0∞)) two_ne_zero
      (hPull.tendsto_eLpNorm_diskFunction_sub.comp hrs_tend)).exists_seq_tendsto_ae
  have hns_ae_Ioo : ∀ᵐ θ : ℝ ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi),
      Tendsto (fun j : ℕ ↦
        hPull.diskFunction ((rs (ns j) : ℂ) * Complex.exp ((θ : ℂ) * I)))
        atTop
        (𝓝 ((hPull : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
          (((θ / (2 * Real.pi) : ℝ)) : UnitAddCircle))) := by
    refine (ae_Ioo_div_two_pi_of_haar hns_ae).mono fun θ hθ ↦ hθ.congr fun j ↦ ?_
    congr 3; rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]; congr 1
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    push_cast; field_simp [h2pi]
  have hbΨ_Ioo : ∀ᵐ θ ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi),
      boundaryFunTwo Ψ (1 * Real.tan (θ / 2)) =
        b_R (Real.tan (θ / 2)) *
          ((a : ℂ) + (Real.tan (θ / 2) : ℂ) * I - ((a + 1 : ℝ) : ℂ))⁻¹ := by
    have h := ae_comp_tan_div_two_iff.mpr hbΨ_ae
    refine h.mono fun θ hθ ↦ by simpa only [one_mul] using hθ
  have hb_norm_Ioo : ∀ᵐ θ ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi),
      ‖b_R (Real.tan (θ / 2))‖ = 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hB_rad, hhPull_bdy, hns_ae_Ioo, hbΨ_Ioo]
      with θ ⟨hθ₁, hθ₂⟩ hBθ hPullθ hnsθ hbΨθ
    let cθ : ℂ := ((a : ℂ) + (Real.tan (θ / 2) : ℂ) * I - ((a + 1 : ℝ) : ℂ))⁻¹
    have hcθ_ne : cθ ≠ 0 := by
      dsimp [cθ]; apply inv_ne_zero; intro h0
      have hre := congrArg Complex.re h0
      simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, zero_re] at hre
      linarith
    have hlim_rhs : Tendsto (fun j : ℕ ↦
        ‖hPull.diskFunction ((rs (ns j) : ℂ) * Complex.exp ((θ : ℂ) * I))‖)
        atTop (𝓝 (‖b_R (Real.tan (θ / 2))‖ * ‖cθ‖)) := by
      have h1 := hnsθ.norm
      rw [hPullθ, hbΨθ, norm_mul] at h1
      exact h1
    have hlim_lhs : Tendsto (fun j : ℕ ↦
        ‖hPull.diskFunction ((rs (ns j) : ℂ) * Complex.exp ((θ : ℂ) * I))‖)
        atTop (𝓝 (1 * ‖cθ‖)) := by
      have hsub_t : Tendsto (fun j : ℕ ↦ rs (ns j)) atTop (𝓝[<] 1) :=
        (hrs_tend.comp hns_mono.tendsto_atTop)
      have hB_j : Tendsto (fun j : ℕ ↦
          ‖bcfZeroExtend B_disk.1 ((rs (ns j) : ℂ) * Complex.exp ((θ : ℂ) * I))‖)
          atTop (𝓝 1) := hBθ.comp hsub_t
      have hC_lim : Tendsto (fun r : ℝ ↦
          ‖((a : ℂ) - rightHalfPlaneCayley 0 1 ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) -
            ((a + 1 : ℝ) : ℂ))⁻¹‖)
          (𝓝[<] 1) (𝓝 ‖cθ‖) := by
        obtain ⟨h1ne, hcay⟩ := rightHalfPlaneCayley_exp_mul_I 0 1 hθ₁ hθ₂
        have hc_r : ContinuousAt (fun r : ℝ ↦
            ((a : ℂ) - rightHalfPlaneCayley 0 1 ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) -
              ((a + 1 : ℝ) : ℂ))⁻¹) 1 := by
          refine ContinuousAt.inv₀ ?_ ?_
          · have h1z : ContinuousAt (fun r : ℝ ↦
                1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) 1 :=
              continuousAt_const.add
                ((Complex.continuous_ofReal.continuousAt).mul continuousAt_const)
            have h1z_ne : 1 + ((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I) ≠ 0 := by
              simpa using h1ne
            rw [rightHalfPlaneCayley_def]
            refine (continuousAt_const.sub (continuousAt_const.add
              ((continuousAt_const.mul (continuousAt_const.sub
                (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))).div
                h1z h1z_ne))).sub continuousAt_const
          · have heq1 : (a : ℂ) - rightHalfPlaneCayley 0 1
                (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I)) - ((a + 1 : ℝ) : ℂ) =
                (a : ℂ) + (Real.tan (θ / 2) : ℂ) * I - ((a + 1 : ℝ) : ℂ) := by
              rw [Complex.ofReal_one, one_mul, hcay]
              push_cast; ring
            rw [heq1]; intro h0
            have hre := congrArg Complex.re h0
            simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
              sub_self, add_zero, zero_re] at hre
            linarith
        have hval1 : ‖((a : ℂ) - rightHalfPlaneCayley 0 1
              (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I)) - ((a + 1 : ℝ) : ℂ))⁻¹‖ = ‖cθ‖ := by
          congr 2
          rw [Complex.ofReal_one, one_mul, hcay]
          push_cast; ring
        rw [← hval1]
        exact (hc_r.tendsto.mono_left nhdsWithin_le_nhds).norm
      have hm := hB_j.mul (hC_lim.comp hsub_t)
      refine hm.congr fun j ↦ ?_
      have hj_ball : (rs (ns j) : ℂ) * Complex.exp ((θ : ℂ) * I) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hrs_mem (ns j)).1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact (hrs_mem (ns j)).2
      have hsa : (a : ℂ) - rightHalfPlaneCayley 0 1
          ((rs (ns j) : ℂ) * Complex.exp ((θ : ℂ) * I)) ∈ leftHalfPlane a := by
        change ((a : ℂ) - _).re < a
        simp only [sub_re, ofReal_re]
        linarith [re_rightHalfPlaneCayley_gt (σ₀ := 0) zero_lt_one hj_ball]
      rw [hhPull_disk _ hj_ball, mkOfDifferentiableOn_apply_of_mem _ _ hsa]
      dsimp [g, Bn, invC]
      have hinv_eq : rightHalfPlaneCayleyInv 0 1
          ((a : ℂ) - ((a : ℂ) - rightHalfPlaneCayley 0 1
            ((rs (ns j) : ℂ) * Complex.exp ((θ : ℂ) * I)))) =
          (rs (ns j) : ℂ) * Complex.exp ((θ : ℂ) * I) := by
        rw [sub_sub_cancel]
        exact rightHalfPlaneCayleyInv_rightHalfPlaneCayley one_ne_zero
          (one_add_ne_zero_of_mem_ball hj_ball)
      rw [hinv_eq, norm_mul]
    have heq_norm := tendsto_nhds_unique hlim_lhs hlim_rhs
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hcθ_ne) heq_norm.symm
  have hb_norm_R : ∀ᵐ y : ℝ ∂volume, ‖b_R y‖ = 1 :=
    ae_comp_tan_div_two_iff.mp hb_norm_Ioo
  filter_upwards [hae_b, hb_norm_R] with y hyb hbn
  simpa only [hbn] using hyb.norm

/-- Riesz inner-and-`2^k`-root factorization on `leftHalfPlane a` for any `p > 0`:
every `Φ : LeftHalfPlaneHardySpace a p` (`[Fact (0 < p)]`) decomposes on `leftHalfPlane a` as
`Φ s = B s * V s ^ (2 ^ k)` where `2 ≤ 2 ^ k * p`, `B` is bounded holomorphic on `leftHalfPlane a`
with `‖B s‖ ≤ 1`, and `V ∈ LeftHalfPlaneHardySpace a (2 ^ k * p)`. -/
private lemma exists_riesz_root_factorization [hp : Fact (0 < p)]
    (Φ : LeftHalfPlaneHardySpace a p) :
    ∃ (k : ℕ) (B : ℂ → ℂ) (V : LeftHalfPlaneHardySpace a ((2 : ℝ) ^ k * p)),
      2 ≤ (2 : ℝ) ^ k * p ∧
      DifferentiableOn ℂ B (leftHalfPlane a) ∧
      (∀ s ∈ leftHalfPlane a, ‖B s‖ ≤ 1) ∧
      ∀ s ∈ leftHalfPlane a, Φ s = B s * V s ^ (2 ^ k) := by
  have hp_pos : 0 < p := hp.out
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 2 ≤ (2 : ℝ) ^ k * p := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 / p) one_lt_two
    exact ⟨k, by rw [div_lt_iff₀ hp_pos] at hk; linarith⟩
  let m : ℕ := 2 ^ k
  have hm_pos : 0 < m := pow_pos (by norm_num) k
  have hm_ne : m ≠ 0 := hm_pos.ne'
  let q : ℝ := (2 : ℝ) ^ k * p
  have hq2 : 2 ≤ q := hk
  have hq1 : 1 ≤ q := by linarith
  have hq_pos : 0 < q := by linarith
  let _ : Fact (1 ≤ q) := ⟨hq1⟩
  let _ : Fact (0 < q) := ⟨hq_pos⟩
  by_cases hΦ : Φ = 0
  · subst hΦ
    exact ⟨k, fun _ ↦ 0, 0, hk, differentiableOn_const 0, fun _ _ ↦ by simp,
      fun s _ ↦ by simp⟩
  · obtain ⟨z₀, hz₀, hΦz₀⟩ : ∃ z₀ ∈ leftHalfPlane a, Φ z₀ ≠ 0 := by
      by_contra! hall
      exact hΦ (ext fun z hz ↦ by rw [hall z hz, zero_apply])
    have ha_z₀ : 0 < a - z₀.re := sub_pos.mpr hz₀
    let δ : ℕ → ℝ := fun n ↦ (a - z₀.re) / ((n : ℝ) + 2)
    have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ div_pos ha_z₀ (by positivity)
    have hδ_lt : ∀ n : ℕ, δ n < a - z₀.re := fun n ↦
      div_lt_self ha_z₀ (by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity])
    have hδ_tend : Tendsto δ atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
      simpa [δ, div_eq_mul_inv] using h1.const_mul (a - z₀.re)
    have hsc : IsSimplyConnected (leftHalfPlane a) := by
      let instC : ContractibleSpace (leftHalfPlane a) :=
        (convex_leftHalfPlane a).contractibleSpace ⟨((a - 1 : ℝ) : ℂ), by simp⟩
      exact @SimplyConnectedSpace.ofContractible _ _ instC
    have hstep : ∀ n : ℕ, ∃ (Bn : ℂ → ℂ) (Vn : LeftHalfPlaneHardySpace a q),
        DifferentiableOn ℂ Bn (leftHalfPlane a) ∧
        (∀ s ∈ leftHalfPlane a, ‖Bn s‖ ≤ 1) ∧
        (leftHalfPlaneHardyENorm a q Vn).toReal ≤
          (leftHalfPlaneHardyENorm a p Φ).toReal ^ ((1 : ℝ) / m) ∧
        ∀ s ∈ leftHalfPlane a, Φ (s - (δ n : ℂ)) = Bn s * Vn s ^ m := fun n ↦ by
      let Φn : ℂ → ℂ := fun s ↦ Φ (s - (δ n : ℂ))
      have hΦn_diff : DifferentiableOn ℂ Φn {s : ℂ | s.re < a + δ n} := by
        refine Φ.differentiableOn.comp (differentiableOn_id.sub (differentiableOn_const _))
          fun s hs ↦ ?_
        change (s - (δ n : ℂ)).re < a
        simp only [sub_re, ofReal_re]; linarith [show s.re < a + δ n from hs]
      let Mn : ℝ := (4 / (Real.pi * δ n)) ^ (1 / p) * (leftHalfPlaneHardyENorm a p Φ).toReal
      have hMn_nn : 0 ≤ Mn := mul_nonneg (Real.rpow_nonneg (by positivity) _) ENNReal.toReal_nonneg
      have hΦn_bound : ∀ s : ℂ, s.re ≤ a → ‖Φn s‖ ≤ Mn := fun s hs ↦ by
        have hmem : s - (δ n : ℂ) ∈ leftHalfPlane a := by
          change (s - (δ n : ℂ)).re < a; simp; linarith [hδ_pos n]
        have hle := Φ.norm_apply_le_of_pos hmem
        have hre_eq : a - (s - (δ n : ℂ)).re = (a - s.re) + δ n := by simp; ring
        rw [hre_eq] at hle
        refine hle.trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
        exact Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_left (by norm_num) (mul_pos Real.pi_pos (hδ_pos n))
            (by nlinarith [Real.pi_pos, show 0 ≤ a - s.re by linarith])) (by positivity)
      let hn_map : ℂ → ℂ := fun w ↦ Φn ((a : ℂ) - rightHalfPlaneCayley 0 1 w)
      have hn_bh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) hn_map := by
        refine isBoundedHolomorphicOn_iff.mpr ⟨?_, Mn, hMn_nn, fun w hw ↦ hΦn_bound _ ?_⟩
        · refine hΦn_diff.comp
            ((differentiableOn_const _).sub
              (analyticOnNhd_rightHalfPlaneCayley 0 1).differentiableOn) fun w hw ↦ ?_
          change ((a : ℂ) - rightHalfPlaneCayley 0 1 w).re < a + δ n
          simp only [sub_re, ofReal_re]
          linarith [re_rightHalfPlaneCayley_gt (σ₀ := 0) zero_lt_one hw, hδ_pos n]
        · simp only [sub_re, ofReal_re]
          linarith [re_rightHalfPlaneCayley_gt (σ₀ := 0) zero_lt_one hw]
      let hn : HInftyBanachAlg (ball (0 : ℂ) 1) := toHInftyBanachAlg hn_bh
      have hn_ne : hn ≠ 0 := fun h0 ↦ by
        let s₁ : ℂ := z₀ + (δ n : ℂ)
        let w₁ : ℂ := rightHalfPlaneCayleyInv 0 1 ((a : ℂ) - s₁)
        have hw₁ : w₁ ∈ ball (0 : ℂ) 1 :=
          mem_ball_zero_iff.mpr (norm_rightHalfPlaneCayleyInv_lt_one zero_lt_one
            (by simp [s₁]; linarith [hδ_lt n]))
        have hev : hn.1 ⟨w₁, hw₁⟩ = 0 := by rw [h0]; rfl
        rw [coe_toHInftyBanachAlg_apply] at hev
        dsimp [hn_map, w₁] at hev
        rw [rightHalfPlaneCayley_rightHalfPlaneCayleyInv one_ne_zero
          (add_sub_ne_zero_of_re_gt zero_lt_one (by simp [s₁]; linarith [hδ_lt n]))] at hev
        dsimp [Φn, s₁] at hev
        rw [sub_sub_cancel, add_sub_cancel_right] at hev
        exact hΦz₀ hev
      obtain ⟨B_disk, G_disk, hB_bl, hn_eq, hG_nz, -, -⟩ :=
        exists_blaschke_mul_nonvanishing hn_ne
      let invC : ℂ → ℂ := fun s ↦ rightHalfPlaneCayleyInv 0 1 ((a : ℂ) - s)
      have hinvC_maps : ∀ s ∈ leftHalfPlane a, invC s ∈ ball (0 : ℂ) 1 := fun s hs ↦
        mem_ball_zero_iff.mpr (norm_rightHalfPlaneCayleyInv_lt_one zero_lt_one
          (by simp; linarith [show s.re < a from hs]))
      have hinvC_diff : DifferentiableOn ℂ invC (leftHalfPlane a) :=
        (analyticOnNhd_rightHalfPlaneCayleyInv zero_lt_one).differentiableOn.comp
          ((differentiableOn_const _).sub differentiableOn_id)
          fun s hs ↦ by simp; linarith [show s.re < a from hs]
      let Bn : ℂ → ℂ := fun s ↦ bcfZeroExtend B_disk.1 (invC s)
      let Gn : ℂ → ℂ := fun s ↦ bcfZeroExtend G_disk.1 (invC s)
      have hBn_diff : DifferentiableOn ℂ Bn (leftHalfPlane a) :=
        (isBoundedHolomorphicOn_bcfZeroExtend B_disk).1.comp hinvC_diff hinvC_maps
      have hBn_le1 : ∀ s ∈ leftHalfPlane a, ‖Bn s‖ ≤ 1 := fun s hs ↦
        (norm_bcfZeroExtend_le_norm B_disk (invC s)).trans hB_bl.isInnerElement.norm_le_one
      have hGn_diff : DifferentiableOn ℂ Gn (leftHalfPlane a) :=
        (isBoundedHolomorphicOn_bcfZeroExtend G_disk).1.comp hinvC_diff hinvC_maps
      have hGn_nz : 0 ∉ Gn '' leftHalfPlane a := by
        rintro ⟨s, hs, hs0⟩
        dsimp [Gn] at hs0
        rw [bcfZeroExtend_of_mem G_disk.1 (hinvC_maps s hs)] at hs0
        exact hG_nz ⟨invC s, hinvC_maps s hs⟩ hs0
      have hΦn_prod : ∀ s ∈ leftHalfPlane a, Φn s = Bn s * Gn s := fun s hs ↦ by
        have hw : invC s ∈ ball (0 : ℂ) 1 := hinvC_maps s hs
        have h1 : hn.1 ⟨invC s, hw⟩ = B_disk.1 ⟨invC s, hw⟩ * G_disk.1 ⟨invC s, hw⟩ := by
          rw [hn_eq]; rfl
        rw [coe_toHInftyBanachAlg_apply] at h1
        dsimp [hn_map, invC] at h1
        rw [rightHalfPlaneCayley_rightHalfPlaneCayleyInv one_ne_zero
          (add_sub_ne_zero_of_re_gt zero_lt_one (by simp; linarith [show s.re < a from hs])),
          sub_sub_cancel] at h1
        dsimp [Bn, Gn, invC]
        rw [bcfZeroExtend_of_mem B_disk.1 hw, bcfZeroExtend_of_mem G_disk.1 hw]
        exact h1
      obtain ⟨Vn_fun, hVn_diff, hVn_pow⟩ := TauCeti.exists_differentiableOn_pow_eq hsc
        (isOpen_leftHalfPlane a) hGn_diff hGn_nz hm_ne
      let MV : ℝ := max ‖G_disk‖ 1
      have hMV_pos : 0 < MV := zero_lt_one.trans_le (le_max_right _ _)
      have hVn_bound : ∀ s ∈ leftHalfPlane a, ‖Vn_fun s‖ ≤ MV := fun s hs ↦ by
        have hpow_le : ‖Vn_fun s‖ ^ m ≤ MV := by
          have hpow_eq := hVn_pow hs
          dsimp only at hpow_eq
          rw [← norm_pow, hpow_eq]
          exact (norm_bcfZeroExtend_le_norm G_disk (invC s)).trans (le_max_left _ _)
        by_cases hV1 : ‖Vn_fun s‖ ≤ 1
        · exact hV1.trans (le_max_right _ _)
        · exact (le_self_pow₀ (not_le.mp hV1).le hm_ne).trans hpow_le
      let v_R : ℝ → ℂ := fun y ↦
        limUnder (𝓝[<] a) (fun σ : ℝ ↦ Vn_fun ((σ : ℂ) + (y : ℂ) * I))
      have hae_v : ∀ᵐ y : ℝ ∂volume,
          Tendsto (fun σ : ℝ ↦ Vn_fun ((σ : ℂ) + (y : ℂ) * I)) (𝓝[<] a) (𝓝 (v_R y)) :=
        ae_tendsto_of_bounded_differentiableOn hVn_diff hVn_bound
      have hv_norm_ae : ∀ᵐ y : ℝ ∂volume,
          ‖v_R y‖ ^ q = ‖Φ (((a - δ n : ℝ) : ℂ) + (y : ℂ) * I)‖ ^ p := by
        filter_upwards [hae_v, ae_tendsto_norm_cayley_inner_one a hB_bl.isInnerElement]
          with y hyv hyB
        have hc_Φn : ContinuousAt (fun σ : ℝ ↦ Φn ((σ : ℂ) + (y : ℂ) * I)) a := by
          have hc1 : ContinuousAt Φn ((a : ℂ) + (y : ℂ) * I) :=
            (hΦn_diff.analyticAt ((isOpen_lt continuous_re continuous_const).mem_nhds
              (by simp [hδ_pos n]))).continuousAt
          exact ContinuousAt.comp (f := fun σ : ℝ ↦ (σ : ℂ) + (y : ℂ) * I) (g := Φn) hc1
            ((Complex.continuous_ofReal.continuousAt (x := a)).add continuousAt_const)
        have hlim_prod : Tendsto (fun σ : ℝ ↦
            ‖Bn ((σ : ℂ) + (y : ℂ) * I)‖ * ‖Vn_fun ((σ : ℂ) + (y : ℂ) * I)‖ ^ m)
            (𝓝[<] a) (𝓝 (1 * ‖v_R y‖ ^ m)) := hyB.mul ((hyv.norm).pow m)
        have hlim_lhs : Tendsto (fun σ : ℝ ↦
            ‖Bn ((σ : ℂ) + (y : ℂ) * I)‖ * ‖Vn_fun ((σ : ℂ) + (y : ℂ) * I)‖ ^ m)
            (𝓝[<] a) (𝓝 ‖Φn ((a : ℂ) + (y : ℂ) * I)‖) := by
          refine (hc_Φn.tendsto.mono_left nhdsWithin_le_nhds).norm.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with σ hσ
          have hsa : (σ : ℂ) + (y : ℂ) * I ∈ leftHalfPlane a := by simpa using hσ
          have hpow_eq := hVn_pow hsa; dsimp only at hpow_eq
          rw [hΦn_prod _ hsa, ← hpow_eq, norm_mul, norm_pow]
        have heq_m : ‖v_R y‖ ^ m = ‖Φn ((a : ℂ) + (y : ℂ) * I)‖ := by
          simpa only [one_mul] using tendsto_nhds_unique hlim_prod hlim_lhs
        rw [show Φn ((a : ℂ) + (y : ℂ) * I) = Φ (((a - δ n : ℝ) : ℂ) + (y : ℂ) * I) by
          dsimp [Φn]; congr 1; push_cast; ring] at heq_m
        calc ‖v_R y‖ ^ q = (‖v_R y‖ ^ (m : ℝ)) ^ p := by
              rw [← Real.rpow_mul (norm_nonneg _)]; dsimp [q, m]; push_cast; ring_nf
          _ = (‖v_R y‖ ^ m) ^ p := by rw [Real.rpow_natCast]
          _ = ‖Φ (((a - δ n : ℝ) : ℂ) + (y : ℂ) * I)‖ ^ p := by rw [heq_m]
      have hslice_bound : ∀ {σ : ℝ}, σ < a →
          ∫⁻ y : ℝ, ‖Vn_fun ((σ : ℂ) + (y : ℂ) * I)‖ₑ ^ q ≤
            ENNReal.ofReal (leftHalfPlaneHardyENorm a p Φ).toReal ^ p := by
        intro σ hσ
        have hε_bound : ∀ ε : ℝ, 0 < ε →
            ∫⁻ y : ℝ,
              ‖Vn_fun ((σ : ℂ) + (y : ℂ) * I) *
                (1 + (ε : ℂ) * ((a : ℂ) - ((σ : ℂ) + (y : ℂ) * I)))⁻¹‖ₑ ^ q ≤
              ENNReal.ofReal (leftHalfPlaneHardyENorm a p Φ).toReal ^ p := by
          intro ε hε
          let D_ε : ℂ → ℂ := fun s ↦ (1 + (ε : ℂ) * ((a : ℂ) - s))⁻¹
          have hD_ne : ∀ s : ℂ, s.re ≤ a → 1 + (ε : ℂ) * ((a : ℂ) - s) ≠ 0 := fun s hs h0 ↦ by
            have hre := congrArg Complex.re h0
            simp only [add_re, one_re, mul_re, ofReal_re, sub_re, ofReal_im, sub_im, zero_mul,
              sub_zero, zero_re] at hre
            nlinarith
          have hD_le1 : ∀ s : ℂ, s.re ≤ a → ‖D_ε s‖ ≤ 1 := fun s hs ↦ by
            dsimp [D_ε]; rw [norm_inv]
            refine inv_le_one_of_one_le₀ ?_
            have hre1 : 1 ≤ (1 + (ε : ℂ) * ((a : ℂ) - s)).re := by
              simp only [add_re, one_re, mul_re, ofReal_re, sub_re, ofReal_im, sub_im, zero_mul,
                sub_zero]
              nlinarith
            exact hre1.trans ((le_abs_self _).trans (abs_re_le_norm _))
          have hD_decay : ∀ {x y : ℝ}, x ≤ a →
              ‖D_ε ((x : ℂ) + (y : ℂ) * I)‖ ≤
                (1 + (ε * y) ^ 2) ^ (-(1 / 2 : ℝ)) := fun {x} y hx ↦ by
            dsimp [D_ε]; rw [norm_inv, ← Real.rpow_neg_one]
            have hsq : 1 + (ε * y) ^ 2 ≤
                ‖1 + (ε : ℂ) * ((a : ℂ) - ((x : ℂ) + (y : ℂ) * I))‖ ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
              simp only [add_re, one_re, mul_re, ofReal_re, sub_re, ofReal_im, sub_im, mul_im,
                I_re, mul_zero, I_im, mul_one, zero_add, zero_sub, zero_mul, sub_zero, one_im,
                add_im, sub_im]
              nlinarith [show 0 ≤ ε * (a - x) by positivity]
            calc ‖1 + (ε : ℂ) * ((a : ℂ) - ((x : ℂ) + (y : ℂ) * I))‖ ^ (-1 : ℝ)
                = (‖1 + (ε : ℂ) * ((a : ℂ) - ((x : ℂ) + (y : ℂ) * I))‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
                  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
              _ ≤ (1 + (ε * y) ^ 2) ^ (-(1 / 2 : ℝ)) :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by norm_num)
          have hint_decay : Integrable (fun y : ℝ ↦ (1 + (ε * y) ^ 2) ^ (-q / 2)) volume := by
            have h1 := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume)
              (by simp; linarith : (Module.finrank ℝ ℝ : ℝ) < q)
            have h2 : Integrable (fun y : ℝ ↦ (1 + ‖ε * y‖ ^ 2) ^ (-q / 2)) volume :=
              h1.comp_mul_left' hε.ne'
            exact h2.congr (ae_of_all _ fun y ↦ by simp [Real.norm_eq_abs, mul_pow, sq_abs])
          let Cε : ℝ := (∫ y : ℝ, (1 + (ε * y) ^ 2) ^ (-q / 2)) ^ (1 / q)
          have hCε_nn : 0 ≤ Cε :=
            Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _) _
          have hW_diff : DifferentiableOn ℂ (fun s ↦ Vn_fun s * D_ε s) (leftHalfPlane a) :=
            hVn_diff.mul ((differentiableOn_const 1 |>.add ((differentiableOn_const _).mul
              ((differentiableOn_const _).sub differentiableOn_id))).inv fun s hs ↦
              hD_ne s (le_of_lt hs))
          let Wε : LeftHalfPlaneHardySpace a q :=
            mkOfDifferentiableOn (fun s ↦ Vn_fun s * D_ε s) hW_diff
              (isInLeftHalfPlaneHardy_of_forall_vertical_le (M := MV * Cε) hW_diff fun {x} hx ↦ by
                  have hcont_x : Continuous (fun y : ℝ ↦
                      Vn_fun ((x : ℂ) + (y : ℂ) * I) * D_ε ((x : ℂ) + (y : ℂ) * I)) :=
                    (hVn_diff.continuousOn.comp_continuous (by fun_prop)
                      fun y ↦ by simpa using hx).mul
                      (((by fun_prop : Continuous fun y : ℝ ↦
                        1 + (ε : ℂ) * ((a : ℂ) - ((x : ℂ) + (y : ℂ) * I))).inv₀ fun y ↦
                        hD_ne _ (by
                          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
                            mul_one, sub_self, add_zero]
                          exact hx.le)))
                  refine eLpNorm_le_of_lintegral_enorm_rpow_le' (M := MV * Cε) hq_pos
                    hcont_x.aestronglyMeasurable ?_
                  rw [ENNReal.ofReal_mul hMV_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
                    ENNReal.ofReal_rpow_of_nonneg hCε_nn hq_pos.le]
                  dsimp [Cε]
                  rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _),
                    one_div_mul_cancel hq_pos.ne', Real.rpow_one,
                    ofReal_integral_eq_lintegral_ofReal hint_decay
                      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (by positivity) _),
                    ← lintegral_const_mul' _ _
                      (ENNReal.rpow_ne_top_of_nonneg hq_pos.le ENNReal.ofReal_ne_top)]
                  refine lintegral_mono fun y ↦ ?_
                  rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]
                  refine mul_le_mul' ?_ ?_
                  · rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le,
                      ENNReal.ofReal_rpow_of_nonneg hMV_pos.le hq_pos.le]
                    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _)
                      (hVn_bound ((x : ℂ) + (y : ℂ) * I) (by
                        rw [mem_leftHalfPlane_iff, add_re, ofReal_re, mul_re, ofReal_re, I_re,
                          ofReal_im, I_im]
                        linarith)) hq_pos.le)
                  · rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
                    refine ENNReal.ofReal_le_ofReal ?_
                    calc ‖D_ε ((x : ℂ) + (y : ℂ) * I)‖ ^ q
                        ≤ ((1 + (ε * y) ^ 2) ^ (-(1 / 2 : ℝ))) ^ q :=
                          Real.rpow_le_rpow (norm_nonneg _) (hD_decay hx.le) hq_pos.le
                      _ = (1 + (ε * y) ^ 2) ^ (-q / 2) := by
                          rw [← Real.rpow_mul (by positivity)]; congr 1; ring).2
          let d : ℕ → ℝ := fun j ↦ (a - σ) / ((j : ℝ) + 2)
          have hd_pos : ∀ j : ℕ, 0 < d j := fun j ↦ div_pos (sub_pos.mpr hσ) (by positivity)
          have hd_lt : ∀ j : ℕ, d j < a - σ := fun j ↦
            div_lt_self (sub_pos.mpr hσ) (by linarith [show (0 : ℝ) ≤ (j : ℝ) by positivity])
          have hd_tend : Tendsto d atTop (𝓝 0) := by
            have h1 : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 2)) atTop (𝓝 0) :=
              (tendsto_one_div_add_atTop_nhds_zero_nat.comp
                (tendsto_add_atTop_nat 1)).congr fun j ↦ by
                simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
            simpa [d, div_eq_mul_inv] using h1.const_mul (a - σ)
          have hsub_tend : Tendsto (fun j : ℕ ↦ a - d j) atTop (𝓝[<] a) :=
            tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_const_nhds (x := a)).sub hd_tend,
              Eventually.of_forall fun j ↦ sub_lt_self a (hd_pos j)⟩
          have hW_dct : Tendsto (fun j : ℕ ↦
              ∫ y : ℝ, ‖Wε (((a - d j : ℝ) : ℂ) + (y : ℂ) * I)‖ ^ q)
              atTop (𝓝 (∫ y : ℝ, ‖v_R y * D_ε ((a : ℂ) + (y : ℂ) * I)‖ ^ q)) := by
            refine tendsto_integral_of_dominated_convergence
              (fun y : ℝ ↦ MV ^ q * (1 + (ε * y) ^ 2) ^ (-q / 2))
              (fun j ↦ ((Wε.continuous_vertical (sub_lt_self a (hd_pos j))).norm.rpow_const
                fun _ ↦ Or.inr hq_pos.le).aestronglyMeasurable)
              (hint_decay.const_mul (MV ^ q))
              (fun j ↦ Eventually.of_forall fun y ↦ ?_) ?_
            · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
              have hsa : ((a - d j : ℝ) : ℂ) + (y : ℂ) * I ∈ leftHalfPlane a := by
                simpa using sub_lt_self a (hd_pos j)
              rw [mkOfDifferentiableOn_apply_of_mem _ _ hsa, norm_mul,
                Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
              refine mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (hVn_bound _ hsa) hq_pos.le) ?_
                (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hMV_pos.le _)
              calc ‖D_ε (((a - d j : ℝ) : ℂ) + (y : ℂ) * I)‖ ^ q
                  ≤ ((1 + (ε * y) ^ 2) ^ (-(1 / 2 : ℝ))) ^ q :=
                    Real.rpow_le_rpow (norm_nonneg _)
                      (hD_decay (sub_le_self a (hd_pos j).le)) hq_pos.le
                _ = (1 + (ε * y) ^ 2) ^ (-q / 2) := by
                    rw [← Real.rpow_mul (by positivity)]; congr 1; ring
            · filter_upwards [hae_v] with y hyv
              have hcD : ContinuousAt (fun x : ℝ ↦ D_ε ((x : ℂ) + (y : ℂ) * I)) a := by
                dsimp [D_ε]
                exact (continuousAt_const.add (continuousAt_const.mul (continuousAt_const.sub
                  (Complex.continuous_ofReal.continuousAt.add continuousAt_const)))).inv₀
                  (hD_ne _ (by simp))
              have hlim_j := ((hyv.comp hsub_tend).mul
                ((hcD.tendsto.mono_left nhdsWithin_le_nhds).comp hsub_tend)).norm.rpow_const
                (Or.inr hq_pos.le)
              refine hlim_j.congr fun j ↦ ?_
              have hsa : ((a - d j : ℝ) : ℂ) + (y : ℂ) * I ∈ leftHalfPlane a := by
                simpa using sub_lt_self a (hd_pos j)
              dsimp only [Function.comp_def]
              rw [mkOfDifferentiableOn_apply_of_mem _ _ hsa]
          have hW_mono_j : ∀ j : ℕ,
              ∫ y : ℝ, ‖Wε ((σ : ℂ) + (y : ℂ) * I)‖ ^ q ≤
                ∫ y : ℝ, ‖Wε (((a - d j : ℝ) : ℂ) + (y : ℂ) * I)‖ ^ q := fun j ↦ by
            have hm := Wε.eLpNorm_vertical_mono (show σ ≤ a - d j by linarith [hd_lt j])
              (sub_lt_self a (hd_pos j))
            have hlint := lintegral_enorm_rpow_le_of_eLpNorm_le hq_pos
              (Wε.continuous_vertical hσ) hm
            rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_ne_zero_iff.mpr hq_pos) ENNReal.ofReal_ne_top
                (Wε.continuous_vertical (sub_lt_self a (hd_pos j))).aestronglyMeasurable,
              eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hq_pos.le,
              ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one] at hlint
            have hint1 : Integrable (fun y : ℝ ↦ ‖Wε ((σ : ℂ) + (y : ℂ) * I)‖ ^ q) volume := by
              simpa [ENNReal.toReal_ofReal hq_pos.le] using
                (Wε.memLp_vertical hσ).integrable_norm_rpow
                  (ENNReal.ofReal_ne_zero_iff.mpr hq_pos) ENNReal.ofReal_ne_top
            have hint2 : Integrable
                (fun y : ℝ ↦ ‖Wε (((a - d j : ℝ) : ℂ) + (y : ℂ) * I)‖ ^ q) volume := by
              simpa [ENNReal.toReal_ofReal hq_pos.le] using
                (Wε.memLp_vertical (sub_lt_self a (hd_pos j))).integrable_norm_rpow
                  (ENNReal.ofReal_ne_zero_iff.mpr hq_pos) ENNReal.ofReal_ne_top
            have hrew : ∀ (ψ : ℝ → ℂ),
                (∫⁻ y : ℝ, ENNReal.ofReal (‖ψ y‖ ^ q)) = ∫⁻ y : ℝ, ‖ψ y‖ₑ ^ q := fun ψ ↦
              lintegral_congr fun y ↦ by
                rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
            rw [← hrew, ← hrew,
              ← ofReal_integral_eq_lintegral_ofReal hint1
                (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
              ← ofReal_integral_eq_lintegral_ofReal hint2
                (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at hlint
            exact (ENNReal.ofReal_le_ofReal_iff
              (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)).mp hlint
          have hlim_le := ge_of_tendsto hW_dct (Eventually.of_forall hW_mono_j)
          have hΦ_slice_int : Integrable
              (fun y : ℝ ↦ ‖Φ (((a - δ n : ℝ) : ℂ) + (y : ℂ) * I)‖ ^ p) volume := by
            simpa [ENNReal.toReal_ofReal hp_pos.le] using
              (Φ.memLp_vertical (sub_lt_self a (hδ_pos n))).integrable_norm_rpow
                (ENNReal.ofReal_ne_zero_iff.mpr hp_pos) ENNReal.ofReal_ne_top
          have hbdy_le : ∫ y : ℝ, ‖v_R y * D_ε ((a : ℂ) + (y : ℂ) * I)‖ ^ q ≤
              (leftHalfPlaneHardyENorm a p Φ).toReal ^ p := by
            have hpt_le : (fun y : ℝ ↦ ‖v_R y * D_ε ((a : ℂ) + (y : ℂ) * I)‖ ^ q) ≤ᵐ[volume]
                fun y : ℝ ↦ ‖Φ (((a - δ n : ℝ) : ℂ) + (y : ℂ) * I)‖ ^ p := by
              filter_upwards [hv_norm_ae] with y hy
              rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), hy]
              exact mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) _)
                (Real.rpow_le_one (norm_nonneg _) (hD_le1 _ (by simp)) hq_pos.le)
            have hv_meas : AEStronglyMeasurable v_R volume := by
              let η : ℕ → ℝ := fun j ↦ ((j : ℝ) + 1)⁻¹
              have hη_pos : ∀ j : ℕ, 0 < η j := fun j ↦ inv_pos.mpr (by positivity)
              have hη_tend : Tendsto η atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
              have hη_sub : Tendsto (fun j : ℕ ↦ a - η j) atTop (𝓝[<] a) :=
                tendsto_nhdsWithin_iff.mpr
                  ⟨by simpa using (tendsto_const_nhds (x := a)).sub hη_tend,
                    Eventually.of_forall fun j ↦ sub_lt_self a (hη_pos j)⟩
              exact aestronglyMeasurable_of_tendsto_ae atTop
                (fun j ↦ (hVn_diff.continuousOn.comp_continuous
                  (by fun_prop : Continuous fun y : ℝ ↦ ((a - η j : ℝ) : ℂ) + (y : ℂ) * I)
                  fun y ↦ by simpa using sub_lt_self a (hη_pos j)).aestronglyMeasurable)
                (by filter_upwards [hae_v] with y hy using hy.comp hη_sub)
            have hint_vD : Integrable
                (fun y : ℝ ↦ ‖v_R y * D_ε ((a : ℂ) + (y : ℂ) * I)‖ ^ q) volume :=
              hΦ_slice_int.mono'
                (((Continuous.rpow_const continuous_id
                  fun _ ↦ Or.inr hq_pos.le).comp_aestronglyMeasurable
                  (hv_meas.mul (((by fun_prop : Continuous fun y : ℝ ↦
                    1 + (ε : ℂ) * ((a : ℂ) - ((a : ℂ) + (y : ℂ) * I))).inv₀ fun y ↦
                    hD_ne _ (by simp)).aestronglyMeasurable)).norm))
                (hpt_le.mono fun y hy ↦ by
                  rwa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)])
            refine (integral_mono_ae hint_vD hΦ_slice_int hpt_le).trans ?_
            have hlint_Φ := lintegral_enorm_rpow_le_of_eLpNorm_le hp_pos
              (Φ.continuous_vertical (sub_lt_self a (hδ_pos n)))
              (Φ.eLpNorm_vertical_le_ofReal_toReal (sub_lt_self a (hδ_pos n)))
            have hrew_Φ : (∫⁻ y : ℝ, ENNReal.ofReal (‖Φ (((a - δ n : ℝ) : ℂ) + (y : ℂ) * I)‖ ^ p)) =
                ∫⁻ y : ℝ, ‖Φ (((a - δ n : ℝ) : ℂ) + (y : ℂ) * I)‖ₑ ^ p :=
              lintegral_congr fun y ↦ by
                rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
            rw [← hrew_Φ, ← ofReal_integral_eq_lintegral_ofReal hΦ_slice_int
                (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at hlint_Φ
            have hfin_Φ : ENNReal.ofReal (leftHalfPlaneHardyENorm a p Φ).toReal ^ p ≠ ⊤ :=
              ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top
            have h2 := ENNReal.toReal_mono hfin_Φ hlint_Φ
            rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
              ENNReal.ofReal_rpow_of_nonneg (x := (leftHalfPlaneHardyENorm a p Φ).toReal)
                ENNReal.toReal_nonneg hp_pos.le,
              ENNReal.toReal_ofReal (Real.rpow_nonneg ENNReal.toReal_nonneg _)] at h2
            exact h2
          have hint_σ : Integrable (fun y : ℝ ↦ ‖Wε ((σ : ℂ) + (y : ℂ) * I)‖ ^ q) volume := by
            simpa [ENNReal.toReal_ofReal hq_pos.le] using
              (Wε.memLp_vertical hσ).integrable_norm_rpow
                (ENNReal.ofReal_ne_zero_iff.mpr hq_pos) ENNReal.ofReal_ne_top
          have htot_real := hlim_le.trans hbdy_le
          rw [← ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg ENNReal.toReal_nonneg _),
            ofReal_integral_eq_lintegral_ofReal hint_σ
              (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
            ← ENNReal.ofReal_rpow_of_nonneg (x := (leftHalfPlaneHardyENorm a p Φ).toReal)
              ENNReal.toReal_nonneg hp_pos.le] at htot_real
          refine (lintegral_mono fun y ↦ ?_).trans htot_real
          have hsa : (σ : ℂ) + (y : ℂ) * I ∈ leftHalfPlane a := by simpa using hσ
          rw [mkOfDifferentiableOn_apply_of_mem _ _ hsa, ← ofReal_norm,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
        -- Pass `ε = 1 / (j + 1) → 0` via Fatou's lemma!
        let εs : ℕ → ℝ := fun j ↦ ((j : ℝ) + 1)⁻¹
        have hεs_pos : ∀ j : ℕ, 0 < εs j := fun j ↦ inv_pos.mpr (by positivity)
        have hεs_tend : Tendsto εs atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hfat_pt : ∀ y : ℝ,
            ‖Vn_fun ((σ : ℂ) + (y : ℂ) * I)‖ₑ ^ q ≤
              liminf (fun j : ℕ ↦
                ‖Vn_fun ((σ : ℂ) + (y : ℂ) * I) *
                  (1 + (εs j : ℂ) * ((a : ℂ) - ((σ : ℂ) + (y : ℂ) * I)))⁻¹‖ₑ ^ q) atTop := by
          intro y
          have hc0 : ContinuousAt (fun e : ℝ ↦
              ‖Vn_fun ((σ : ℂ) + (y : ℂ) * I) *
                (1 + (e : ℂ) * ((a : ℂ) - ((σ : ℂ) + (y : ℂ) * I)))⁻¹‖ₑ ^ q) 0 :=
            (ENNReal.continuous_rpow_const (y := q)).continuousAt.comp
              (continuous_eNorm.continuousAt.comp (continuousAt_const.mul ((continuousAt_const.add
                (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)).inv₀ (by simp))))
          have hlim_y := (hc0.tendsto.comp hεs_tend).liminf_eq
          simp only [Function.comp_def, Complex.ofReal_zero, zero_mul, add_zero, inv_one,
            mul_one] at hlim_y
          exact hlim_y.ge
        refine (lintegral_mono hfat_pt).trans ?_
        refine (lintegral_liminf_le fun j ↦ ?_).trans
          (liminf_le_of_frequently_le'
            (Eventually.of_forall fun j ↦ hε_bound (εs j) (hεs_pos j)).frequently)
        have hcont_j : Continuous (fun y : ℝ ↦
            Vn_fun ((σ : ℂ) + (y : ℂ) * I) *
              (1 + (εs j : ℂ) * ((a : ℂ) - ((σ : ℂ) + (y : ℂ) * I)))⁻¹) := by
          refine (hVn_diff.continuousOn.comp_continuous (by fun_prop)
            fun y ↦ by simpa using hσ).mul ?_
          refine ((by fun_prop : Continuous fun y : ℝ ↦
              1 + (εs j : ℂ) * ((a : ℂ) - ((σ : ℂ) + (y : ℂ) * I))).inv₀ fun y h0 ↦ ?_)
          have hre := congrArg Complex.re h0
          simp only [add_re, one_re, mul_re, ofReal_re, sub_re, ofReal_im, sub_im, zero_mul,
            sub_zero, zero_re, I_re, add_zero, mul_zero] at hre
          nlinarith [hεs_pos j]
        exact (ENNReal.continuous_rpow_const.comp (continuous_eNorm.comp hcont_j)).measurable
      let Vn : LeftHalfPlaneHardySpace a q := mkOfDifferentiableOn Vn_fun hVn_diff
        (isInLeftHalfPlaneHardy_of_forall_vertical_le
          (M := (leftHalfPlaneHardyENorm a p Φ).toReal ^ ((1 : ℝ) / m)) hVn_diff fun {σ} hσ ↦ by
            have hcont_σ : Continuous (fun y : ℝ ↦ Vn_fun ((σ : ℂ) + (y : ℂ) * I)) :=
              hVn_diff.continuousOn.comp_continuous (by fun_prop) fun y ↦ by simpa using hσ
            refine eLpNorm_le_of_lintegral_enorm_rpow_le'
              (M := (leftHalfPlaneHardyENorm a p Φ).toReal ^ ((1 : ℝ) / m)) hq_pos
              hcont_σ.aestronglyMeasurable ?_
            rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) hq_pos.le,
              ← Real.rpow_mul ENNReal.toReal_nonneg,
              (by dsimp [q, m]; push_cast; field_simp : (1 : ℝ) / m * q = p),
              ← ENNReal.ofReal_rpow_of_nonneg (x := (leftHalfPlaneHardyENorm a p Φ).toReal)
                ENNReal.toReal_nonneg hp_pos.le]
            exact hslice_bound hσ).2
      have hVn_norm_le : (leftHalfPlaneHardyENorm a q Vn).toReal ≤
          (leftHalfPlaneHardyENorm a p Φ).toReal ^ ((1 : ℝ) / m) := by
        have hle_e : leftHalfPlaneHardyENorm a q Vn ≤
            ENNReal.ofReal ((leftHalfPlaneHardyENorm a p Φ).toReal ^ ((1 : ℝ) / m)) := by
          refine iSup_le fun σ ↦ ?_
          have hcont_σ : Continuous (fun y : ℝ ↦ Vn ((σ : ℂ) + (y : ℂ) * I)) :=
            Vn.continuous_vertical σ.2
          refine eLpNorm_le_of_lintegral_enorm_rpow_le'
            (M := (leftHalfPlaneHardyENorm a p Φ).toReal ^ ((1 : ℝ) / m)) hq_pos
            hcont_σ.aestronglyMeasurable ?_
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) hq_pos.le,
            ← Real.rpow_mul ENNReal.toReal_nonneg,
            (by dsimp [q, m]; push_cast; field_simp : (1 : ℝ) / m * q = p),
            ← ENNReal.ofReal_rpow_of_nonneg (x := (leftHalfPlaneHardyENorm a p Φ).toReal)
              ENNReal.toReal_nonneg hp_pos.le]
          refine (lintegral_mono fun y ↦ ?_).trans (hslice_bound σ.2)
          have hσ_lt : (σ : ℝ) < a := σ.2
          have hσa : ((σ : ℝ) : ℂ) + (y : ℂ) * I ∈ leftHalfPlane a := by
            rw [mem_leftHalfPlane_iff, add_re, ofReal_re, mul_re, ofReal_re, I_re, ofReal_im, I_im]
            linarith
          rw [mkOfDifferentiableOn_apply_of_mem _ _ hσa]
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_e
        rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg ENNReal.toReal_nonneg _)] at h1
      refine ⟨Bn, Vn, hBn_diff, hBn_le1, hVn_norm_le, fun s hs ↦ ?_⟩
      dsimp [Φn] at hΦn_prod
      rw [hΦn_prod s hs, ← hVn_pow hs, mkOfDifferentiableOn_apply_of_mem _ _ hs]
    choose Bn Vn hBn_diff hBn_le1 hVn_norm_le hΦ_step using hstep
    have hlb_B : TauCeti.IsLocallyBoundedOn (fun n s ↦ Bn n s) (leftHalfPlane a) := by
      rw [TauCeti.isLocallyBoundedOn_def]
      intro K hK _
      exact ⟨1, fun n s hs ↦ hBn_le1 n s (hK hs)⟩
    have hlb_V : TauCeti.IsLocallyBoundedOn (fun n s ↦ Vn n s) (leftHalfPlane a) := by
      rw [TauCeti.isLocallyBoundedOn_def]
      intro K hK hKc
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · exact ⟨0, fun _ _ h ↦ h.elim⟩
      · obtain ⟨s₀, hs₀, hmin⟩ :=
          hKc.exists_isMinOn hKne (continuous_const.sub Complex.continuous_re).continuousOn
        have hs₀_lt : s₀.re < a := hK hs₀
        have hs₀_pos : 0 < a - s₀.re := sub_pos.mpr hs₀_lt
        let C_K : ℝ := (4 / (Real.pi * (a - s₀.re))) ^ (1 / q) *
          (leftHalfPlaneHardyENorm a p Φ).toReal ^ ((1 : ℝ) / m)
        refine ⟨C_K, fun n s hs ↦ ?_⟩
        have hs_pos : 0 < a - s.re := sub_pos.mpr (hK hs)
        have hre_le : a - s₀.re ≤ a - s.re := by simpa using hmin hs
        have h1 := (Vn n).norm_apply_le_of_pos (hK hs)
        refine h1.trans (mul_le_mul ?_ (hVn_norm_le n) ENNReal.toReal_nonneg
          (Real.rpow_nonneg (by positivity) _))
        exact Real.rpow_le_rpow (div_nonneg zero_le_four (mul_pos Real.pi_pos hs_pos).le)
          (div_le_div_of_nonneg_left (by norm_num) (mul_pos Real.pi_pos hs₀_pos)
            (mul_le_mul_of_nonneg_left hre_le Real.pi_pos.le)) (one_div_nonneg.mpr hq_pos.le)
    obtain ⟨φ₁, B, hφ₁, hB_diff, hB_lim⟩ :=
      TauCeti.montel (isOpen_leftHalfPlane a) hBn_diff hlb_B
    obtain ⟨φ₂, V_fun, hφ₂, hV_diff, hV_lim⟩ :=
      TauCeti.montel (isOpen_leftHalfPlane a) (fun n ↦ (Vn (φ₁ n)).differentiableOn)
        (hlb_V.comp φ₁)
    have hB_lim' : TendstoLocallyUniformlyOn (fun n ↦ Bn (φ₁ (φ₂ n))) B atTop
        (leftHalfPlane a) := fun u hu x hx ↦
      let ⟨t, ht, hev⟩ := hB_lim u hu x hx; ⟨t, ht, hφ₂.tendsto_atTop.eventually hev⟩
    have hB_le1 : ∀ s ∈ leftHalfPlane a, ‖B s‖ ≤ 1 := fun s hs ↦
      le_of_tendsto (hB_lim'.tendsto_at hs).norm (Eventually.of_forall fun n ↦ hBn_le1 _ s hs)
    let V : LeftHalfPlaneHardySpace a q := mkOfDifferentiableOn V_fun hV_diff
      (isInLeftHalfPlaneHardy_of_forall_vertical_le
        (M := (leftHalfPlaneHardyENorm a p Φ).toReal ^ ((1 : ℝ) / m)) hV_diff fun {σ} hσ ↦ by
          have hcont_σ : Continuous (fun y : ℝ ↦ V_fun ((σ : ℂ) + (y : ℂ) * I)) :=
            hV_diff.continuousOn.comp_continuous (by fun_prop) fun y ↦ by simpa using hσ
          refine eLpNorm_le_of_lintegral_enorm_rpow_le'
            (M := (leftHalfPlaneHardyENorm a p Φ).toReal ^ ((1 : ℝ) / m)) hq_pos
            hcont_σ.aestronglyMeasurable ?_
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) hq_pos.le,
            ← Real.rpow_mul ENNReal.toReal_nonneg,
            (by dsimp [q, m]; push_cast; field_simp : (1 : ℝ) / m * q = p),
            ← ENNReal.ofReal_rpow_of_nonneg (x := (leftHalfPlaneHardyENorm a p Φ).toReal)
              ENNReal.toReal_nonneg hp_pos.le]
          have hfat_y : ∀ y : ℝ,
              ‖V_fun ((σ : ℂ) + (y : ℂ) * I)‖ₑ ^ q ≤
                liminf (fun n : ℕ ↦ ‖Vn (φ₁ (φ₂ n)) ((σ : ℂ) + (y : ℂ) * I)‖ₑ ^ q)
                  atTop := fun y ↦ by
            have hsa : (σ : ℂ) + (y : ℂ) * I ∈ leftHalfPlane a := by simpa using hσ
            exact (((ENNReal.continuous_rpow_const (y := q)).comp continuous_eNorm).tendsto
              (V_fun ((σ : ℂ) + (y : ℂ) * I)) |>.comp (hV_lim.tendsto_at hsa)).liminf_eq.ge
          refine (lintegral_mono hfat_y).trans ?_
          refine (lintegral_liminf_le fun n ↦ (ENNReal.continuous_rpow_const.comp
            (continuous_eNorm.comp ((Vn (φ₁ (φ₂ n))).continuous_vertical hσ))).measurable).trans ?_
          refine liminf_le_of_frequently_le' (Eventually.of_forall fun n ↦ ?_).frequently
          refine (lintegral_enorm_rpow_le_of_eLpNorm_le hq_pos
            ((Vn (φ₁ (φ₂ n))).continuous_vertical hσ)
            ((Vn (φ₁ (φ₂ n))).eLpNorm_vertical_le_ofReal_toReal hσ)).trans ?_
          rw [ENNReal.ofReal_rpow_of_nonneg
                (x := (leftHalfPlaneHardyENorm a q (Vn (φ₁ (φ₂ n)))).toReal)
                ENNReal.toReal_nonneg hq_pos.le,
            ENNReal.ofReal_rpow_of_nonneg
                (x := (leftHalfPlaneHardyENorm a p Φ).toReal)
                ENNReal.toReal_nonneg hp_pos.le]
          refine ENNReal.ofReal_le_ofReal ?_
          calc (leftHalfPlaneHardyENorm a q (Vn (φ₁ (φ₂ n)))).toReal ^ q
              ≤ ((leftHalfPlaneHardyENorm a p Φ).toReal ^ ((1 : ℝ) / m)) ^ q :=
                Real.rpow_le_rpow ENNReal.toReal_nonneg (hVn_norm_le _) hq_pos.le
            _ = (leftHalfPlaneHardyENorm a p Φ).toReal ^ p := by
                rw [← Real.rpow_mul ENNReal.toReal_nonneg]; dsimp [q, m]; push_cast
                congr 1; rw [one_div]; exact inv_mul_cancel_left₀ (pow_ne_zero k two_ne_zero) p).2
    refine ⟨k, B, V, hk, hB_diff, hB_le1, fun s hs ↦ ?_⟩
    rw [mkOfDifferentiableOn_apply_of_mem _ _ hs]
    have hc_s : ContinuousAt (fun t : ℝ ↦ Φ (s - (t : ℂ))) 0 :=
      (Φ.analyticAt hs).continuousAt.comp_of_eq
        (continuousAt_const.sub Complex.continuous_ofReal.continuousAt) (sub_zero s)
    have hlim_lhs : Tendsto (fun n : ℕ ↦ Φ (s - (δ (φ₁ (φ₂ n)) : ℂ))) atTop (𝓝 (Φ s)) := by
      simpa [Function.comp_def] using hc_s.tendsto.comp
        (hδ_tend.comp (hφ₁.tendsto_atTop.comp hφ₂.tendsto_atTop))
    exact tendsto_nhds_unique (hlim_lhs.congr fun n ↦ hΦ_step _ s hs)
      ((hB_lim'.tendsto_at hs).mul ((hV_lim.tendsto_at hs).pow m))

/-- **Almost-everywhere horizontal boundary convergence on `H^p(ℂ_{<a})` for ALL `p > 0`**
(Duren, *Theory of H^p Spaces*, Chapter 11, Corollary to Theorem 11.1):
for every `p > 0` (`[Fact (0 < p)]`) and `Φ : LeftHalfPlaneHardySpace a p`,
`Φ (σ + i y) → boundaryFun Φ y` as `σ → a⁻` for Lebesgue-almost every `y : ℝ`. -/
theorem ae_tendsto_boundaryFun [hp : Fact (0 < p)] (Φ : LeftHalfPlaneHardySpace a p) :
    ∀ᵐ y : ℝ ∂volume,
      Tendsto (fun σ : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I)) (𝓝[<] a) (𝓝 (boundaryFun Φ y)) := by
  rcases le_or_gt 2 p with hp2 | _
  · exact ae_tendsto_boundaryFun_of_two_le hp2 Φ
  · obtain ⟨k, B, V, hq2, hB_diff, hB_le1, hprod⟩ := exists_riesz_root_factorization Φ
    filter_upwards [ae_tendsto_of_bounded_differentiableOn hB_diff hB_le1,
      ae_tendsto_boundaryFun_of_two_le hq2 V] with y hyB hyV
    have hlim' : Tendsto (fun σ : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I)) (𝓝[<] a)
        (𝓝 (limUnder (𝓝[<] a) (fun σ : ℝ ↦ B ((σ : ℂ) + (y : ℂ) * I)) *
          boundaryFun V y ^ (2 ^ k))) := by
      refine (hyB.mul (hyV.pow (2 ^ k))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      exact (hprod _ (by simpa using hσ)).symm
    have : (𝓝[<] a).NeBot := nhdsLT_neBot' a
    rwa [boundaryFun_def, hlim'.limUnder_eq]

/-- Almost-everywhere strong measurability of `boundaryFun Φ` for all `p > 0`. -/
theorem aestronglyMeasurable_boundaryFun [Fact (0 < p)] (Φ : LeftHalfPlaneHardySpace a p) :
    AEStronglyMeasurable (boundaryFun Φ) volume := by
  let δ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ inv_pos.mpr (by positivity)
  have hδ_tend : Tendsto δ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsub_tend : Tendsto (fun n : ℕ ↦ a - δ n) atTop (𝓝[<] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_const_nhds (x := a)).sub hδ_tend,
      Eventually.of_forall fun n ↦ sub_lt_self a (hδ_pos n)⟩
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ (Φ.continuous_vertical (sub_lt_self a (hδ_pos n))).aestronglyMeasurable)
    (by filter_upwards [ae_tendsto_boundaryFun Φ] with y hy using hy.comp hsub_tend)

/-- **`L^p(ℝ)` boundary norm bound on `H^p(ℂ_{<a})` for ALL `p > 0`**:
`eLpNorm (boundaryFun Φ) (ENNReal.ofReal p) volume ≤ leftHalfPlaneHardyENorm a p Φ`. -/
theorem eLpNorm_boundaryFun_le [hp : Fact (0 < p)] (Φ : LeftHalfPlaneHardySpace a p) :
    eLpNorm (boundaryFun Φ) (ENNReal.ofReal p) volume ≤ leftHalfPlaneHardyENorm a p Φ := by
  have hp_pos : 0 < p := hp.out
  rw [← ENNReal.ofReal_toReal Φ.enorm_ne_top]
  refine eLpNorm_le_of_lintegral_enorm_rpow_le' hp_pos
    (aestronglyMeasurable_boundaryFun Φ) ?_
  rw [ENNReal.ofReal_toReal Φ.enorm_ne_top]
  let δ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ inv_pos.mpr (by positivity)
  have hδ_tend : Tendsto δ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsub_tend : Tendsto (fun n : ℕ ↦ a - δ n) atTop (𝓝[<] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_const_nhds (x := a)).sub hδ_tend,
      Eventually.of_forall fun n ↦ sub_lt_self a (hδ_pos n)⟩
  have hae_lim : ∀ᵐ y : ℝ ∂volume,
      ‖boundaryFun Φ y‖ₑ ^ p ≤
        liminf (fun n : ℕ ↦ ‖Φ (((a - δ n : ℝ) : ℂ) + (y : ℂ) * I)‖ₑ ^ p) atTop := by
    filter_upwards [ae_tendsto_boundaryFun Φ] with y hy
    exact (((ENNReal.continuous_rpow_const (y := p)).comp continuous_eNorm).tendsto
      (boundaryFun Φ y) |>.comp (hy.comp hsub_tend)).liminf_eq.ge
  refine (lintegral_mono_ae hae_lim).trans ?_
  refine (lintegral_liminf_le fun n ↦ (ENNReal.continuous_rpow_const.comp
    (continuous_eNorm.comp (Φ.continuous_vertical (sub_lt_self a (hδ_pos n))))).measurable).trans ?_
  exact liminf_le_of_frequently_le' (Eventually.of_forall fun n ↦
    lintegral_enorm_rpow_le_of_eLpNorm_le hp_pos
      (Φ.continuous_vertical (sub_lt_self a (hδ_pos n)))
      (eLpNorm_vertical_le_leftHalfPlaneHardyENorm (sub_lt_self a (hδ_pos n)))).frequently

/-- **`L^p(ℝ)` boundary membership on `H^p(ℂ_{<a})` for ALL `p > 0`**:
`MemLp (boundaryFun Φ) (ENNReal.ofReal p) volume`. -/
theorem memLp_boundaryFun [Fact (0 < p)] (Φ : LeftHalfPlaneHardySpace a p) :
    MemLp (boundaryFun Φ) (ENNReal.ofReal p) volume :=
  (eLpNorm_boundaryFun_le Φ).trans_lt Φ.enorm_ne_top.lt_top

/-- On `H²(ℂ_{<a})`, `boundaryFun Φ` agrees Lebesgue-almost everywhere with `boundaryFunTwo Φ`. -/
theorem boundaryFun_eq_boundaryFunTwo_ae (Φ : LeftHalfPlaneHardySpace a 2) :
    boundaryFun Φ =ᵐ[volume] boundaryFunTwo Φ := by
  let _ : Fact (0 < (2 : ℝ)) := ⟨zero_lt_two⟩
  filter_upwards [ae_tendsto_boundaryFun Φ, Φ.ae_tendsto_boundaryFunTwo] with y hy1 hy2
  have : (𝓝[<] a).NeBot := nhdsLT_neBot' a
  exact tendsto_nhds_unique hy1 hy2

end BoundaryTraceGeneral
/-! ### Part 2: Boundary Nonvanishing and Uniqueness for All `p > 0` -/
section BoundaryUniquenessGeneral
variable {a p : ℝ}

/-- **Almost-everywhere boundary nonvanishing on `H^p(ℂ_{<a})` for ALL `p > 0`**:
if `Φ ≠ 0`, then `boundaryFun Φ y ≠ 0` for Lebesgue-almost every `y : ℝ`. -/
theorem ae_ne_zero_boundaryFun [hp : Fact (0 < p)] {Φ : LeftHalfPlaneHardySpace a p}
    (hΦ : Φ ≠ 0) : ∀ᵐ y : ℝ ∂volume, boundaryFun Φ y ≠ 0 := by
  obtain ⟨k, B, V, hq2, hB_diff, hB_le1, hprod⟩ := exists_riesz_root_factorization Φ
  have hB_ne : ∃ s₀ ∈ leftHalfPlane a, B s₀ ≠ 0 := by
    by_contra! hall
    apply hΦ; ext s hs
    rw [hprod s hs, hall s hs, zero_mul, zero_apply]
  have hV_ne : V ≠ 0 := by
    intro hV0; apply hΦ; ext s hs
    rw [hprod s hs, hV0, zero_apply, zero_pow (pow_ne_zero k two_ne_zero), mul_zero, zero_apply]
  -- `s ↦ B s * (s - (a + 1))⁻¹` is a nonzero element of `LeftHalfPlaneHardySpace a 2`
  obtain ⟨C2, -, hC2_bound⟩ := integrable_and_eLpNorm_inv_sub_add_one_le a one_lt_two
  let gB : ℂ → ℂ := fun s ↦ B s * (s - ((a + 1 : ℝ) : ℂ))⁻¹
  have hgB_diff : DifferentiableOn ℂ gB (leftHalfPlane a) := by
    refine hB_diff.mul ((differentiableOn_id.sub (differentiableOn_const _)).inv ?_)
    intro s hs h0
    have hre : s.re = a + 1 := by simpa using congrArg Complex.re (sub_eq_zero.mp h0)
    change s.re < a at hs; linarith
  let ΨB : LeftHalfPlaneHardySpace a 2 := mkOfDifferentiableOn gB hgB_diff
    (isInLeftHalfPlaneHardy_of_forall_vertical_le (M := C2) hgB_diff fun {σ} hσ ↦ by
      have hgB_meas : AEStronglyMeasurable
          (fun y : ℝ ↦ gB ((σ : ℂ) + (y : ℂ) * I)) volume :=
        (hgB_diff.continuousOn.comp_continuous (by fun_prop) fun y ↦ by
          rw [mem_leftHalfPlane_iff, add_re, ofReal_re, mul_re, ofReal_re, I_re, ofReal_im, I_im]
          linarith).aestronglyMeasurable
      refine (eLpNorm_mono_eNorm hgB_meas fun y ↦ ?_).trans (hC2_bound hσ)
      have hsa : (σ : ℂ) + (y : ℂ) * I ∈ leftHalfPlane a := by
        rw [mem_leftHalfPlane_iff, add_re, ofReal_re, mul_re, ofReal_re, I_re, ofReal_im, I_im]
        linarith
      dsimp [gB]; rw [eNorm_mul, ← ofReal_norm]
      exact mul_le_of_le_one_left (by simp) (ENNReal.ofReal_le_one.mpr (hB_le1 _ hsa))).2
  have hΨB_ne : ΨB ≠ 0 := by
    obtain ⟨s₀, hs₀, hBs₀⟩ := hB_ne
    intro h0
    have hev : ΨB s₀ = 0 := by rw [h0, zero_apply]
    rw [mkOfDifferentiableOn_apply_of_mem _ _ hs₀] at hev
    exact hBs₀ (mul_eq_zero.mp hev |>.resolve_right (inv_ne_zero fun h ↦ by
      have hre : s₀.re = a + 1 := by simpa using congrArg Complex.re (sub_eq_zero.mp h)
      change s₀.re < a at hs₀; linarith))
  let ΨV : LeftHalfPlaneHardySpace a 2 := mulInvSubAddOneToHardyTwo hq2 V
  have hΨV_ne : ΨV ≠ 0 := by
    obtain ⟨s₁, hs₁, hVs₁⟩ : ∃ s₁ ∈ leftHalfPlane a, V s₁ ≠ 0 := by
      by_contra! hall; exact hV_ne (ext fun s hs ↦ by rw [hall s hs, zero_apply])
    intro h0
    have hev : ΨV s₁ = 0 := by rw [h0, zero_apply]
    rw [mulInvSubAddOneToHardyTwo_apply_of_mem hq2 V hs₁] at hev
    exact hVs₁ (mul_eq_zero.mp hev |>.resolve_right (inv_ne_zero fun h ↦ by
      have hre : s₁.re = a + 1 := by simpa using congrArg Complex.re (sub_eq_zero.mp h)
      change s₁.re < a at hs₁; linarith))
  filter_upwards [ae_tendsto_boundaryFun Φ, ΨB.ae_tendsto_boundaryFunTwo,
    ΨV.ae_tendsto_boundaryFunTwo, ΨB.ae_ne_zero_boundaryFunTwo hΨB_ne,
    ΨV.ae_ne_zero_boundaryFunTwo hΨV_ne] with y hyΦ hyΨB hyΨV hB0 hV0
  have hc_lin : ContinuousAt (fun σ : ℝ ↦ (σ : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ)) a :=
    (Complex.continuous_ofReal.continuousAt.add continuousAt_const).sub continuousAt_const
  have hlim_B : Tendsto (fun σ : ℝ ↦ B ((σ : ℂ) + (y : ℂ) * I)) (𝓝[<] a)
      (𝓝 (((a : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ)) * boundaryFunTwo ΨB y)) := by
    refine ((hc_lin.tendsto.mono_left nhdsWithin_le_nhds).mul hyΨB).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσa : σ < a := by simpa using hσ
    rw [mkOfDifferentiableOn_apply_of_mem _ _ (by simpa using hσa)]
    dsimp [gB]
    rw [mul_left_comm, mul_inv_cancel₀ fun h0 ↦ by
      have hre : σ = a + 1 := by simpa using congrArg Complex.re (sub_eq_zero.mp h0)
      linarith, mul_one]
  have hlim_V : Tendsto (fun σ : ℝ ↦ V ((σ : ℂ) + (y : ℂ) * I)) (𝓝[<] a)
      (𝓝 (((a : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ)) * boundaryFunTwo ΨV y)) := by
    refine ((hc_lin.tendsto.mono_left nhdsWithin_le_nhds).mul hyΨV).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσa : σ < a := by simpa using hσ
    rw [mulInvSubAddOneToHardyTwo_apply_of_mem hq2 V (by simpa using hσa),
      mul_left_comm, mul_inv_cancel₀ fun h0 ↦ by
        have hre : σ = a + 1 := by simpa using congrArg Complex.re (sub_eq_zero.mp h0)
        linarith, mul_one]
  have hlim_prod : Tendsto (fun σ : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I)) (𝓝[<] a)
      (𝓝 ((((a : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ)) * boundaryFunTwo ΨB y) *
        (((a : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ)) * boundaryFunTwo ΨV y) ^ (2 ^ k))) := by
    refine (hlim_B.mul (hlim_V.pow (2 ^ k))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (hprod _ (by simpa using hσ)).symm
  have : (𝓝[<] a).NeBot := nhdsLT_neBot' a
  rw [tendsto_nhds_unique hyΦ hlim_prod]
  have hne_a : (a : ℂ) + (y : ℂ) * I - ((a + 1 : ℝ) : ℂ) ≠ 0 := fun h0 ↦ by
    have hre : a = a + 1 := by simpa using congrArg Complex.re h0
    linarith
  exact mul_ne_zero (mul_ne_zero hne_a hB0) (pow_ne_zero _ (mul_ne_zero hne_a hV0))

/-- **Boundary uniqueness on sets of positive measure for ALL `p > 0`**:
if `boundaryFun Φ` vanishes a.e. on `E ⊆ ℝ` with `volume E ≠ 0`, then `Φ = 0`. -/
theorem eq_zero_of_ae_eq_zero_on_pos_measure_boundaryFun [Fact (0 < p)]
    (Φ : LeftHalfPlaneHardySpace a p) {E : Set ℝ} (hE : volume E ≠ 0)
    (hΦE : ∀ᵐ y ∂volume.restrict E, boundaryFun Φ y = 0) : Φ = 0 := by
  by_contra hΦ
  have hbot : ∀ᵐ y ∂volume.restrict E, False := by
    filter_upwards [hΦE, ae_restrict_of_ae (ae_ne_zero_boundaryFun hΦ)] with y h1 h2 using h2 h1
  rw [ae_iff] at hbot
  exact hE (by simpa [Measure.restrict_apply_univ] using hbot)

/-- **Boundary uniqueness on nonempty open intervals for ALL `p > 0`**:
if `boundaryFun Φ` vanishes on `(x₁, x₂)` with `x₁ < x₂`, then `Φ = 0`. -/
theorem eq_zero_of_eq_zero_on_Ioo_boundaryFun [Fact (0 < p)]
    (Φ : LeftHalfPlaneHardySpace a p) {x₁ x₂ : ℝ} (hx : x₁ < x₂)
    (hΦ : ∀ y ∈ Set.Ioo x₁ x₂, boundaryFun Φ y = 0) : Φ = 0 :=
  Φ.eq_zero_of_ae_eq_zero_on_pos_measure_boundaryFun
    (by rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hx)).ne')
    (ae_restrict_of_forall_mem measurableSet_Ioo hΦ)
end BoundaryUniquenessGeneral
end LeftHalfPlaneHardySpace
end Complex
