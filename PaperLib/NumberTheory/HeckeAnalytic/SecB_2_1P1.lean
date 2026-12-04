module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_2_1P1.BoundaryLimits
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_2_1P1.SchwartzBruhat

import PaperLib.NumberTheory.HeckeAnalytic.SecB_2_1P1.BoundaryRepresentations
import PaperLib.NumberTheory.HeckeAnalytic.SecB_2_1P1.MellinSemiExp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Hardy Spaces $H^p(\mathbb{C}_{<a})$ and Mellin Transforms on $\mathcal{S}(\mathbb{R}_{>0})$

This module brings together the Hardy space theory on left half-planes
$\mathbb{C}_{<a} = \{s \in \mathbb{C} \mid \mathrm{Re}(s) < a\}$ (`0 < p < ∞`),
the locally convex Schwartz--Bruhat space $\mathcal{S}(\mathbb{R}_{>0})$ and its semi-exponential
decay subspaces, and the Mellin transform theory:

1. **Hardy spaces $H^p(\mathbb{C}_{<a})$ (`0 < p < ∞`)**:
   - `HalfPlaneHardy`: `Complex.LeftHalfPlaneHardySpace a p` (`FunLike`, `@[ext]`, `AddCommGroup`,
     `Module ℂ`, vertical slice `L^p(ℝ)` membership, vertical-strip Cauchy formula, and Banach
     space structure for `1 ≤ p`).
   - `HilbertHardy`: `H^2(ℂ_{<a})` inner product space structure, isometric boundary trace
     `boundaryLpTwoIsometry`, boundary Poisson/Cauchy formulas, boundary uniqueness, and right
     half-plane pullback.
   - `SubharmonicInterior`: subharmonicity of `‖Φ‖^p` and the interior pointwise and vertical
     `L^p` bounds for ALL `0 < p < ∞` (`norm_apply_le_of_pos`, `eLpNorm_vertical_le_ofReal_toReal`).
   - `BoundaryLimits`: radial/vertical non-tangential `a.e.` boundary limits `boundaryFun Φ`,
     Fatou's lemma (`eLpNorm_boundaryFun_le`), and Lusin--Privalov boundary uniqueness for all
     `0 < p < ∞`.
   - `HardyOneBoundary`: Riesz `H^2 · H^2` square factorization of `H^1(ℂ_{<a})` and `L^1(ℝ)`
     vertical slice convergence (`exists_hardyOne_square_factorization`,
     `tendsto_eLpNorm_vertical_sub_boundaryFunOne`).
   - `BoundaryRepresentations`: boundary Cauchy and Poisson integral representations for all
     `1 ≤ p < ∞` (`cauchy_integral_boundaryFun_of_re_lt`,
     `eq_integral_poissonKernelRight_boundaryFun`).
   - `BoundaryEmbedding`: exact `L^p(ℝ)` boundary norm identity (`norm_boundaryFun_eq`), `L^p(ℝ)`
     vertical convergence (`tendsto_eLpNorm_vertical_sub_boundaryFun`), canonical `ℂ`-linear
     isometric embedding `boundaryLpIsometry`, and non-surjectivity witness
     `indicatorIccZeroOneLp_notMem_range_boundaryLpIsometry` for all `1 ≤ p < ∞`.

2. **Schwartz--Bruhat space $\mathcal{S}(\mathbb{R}_{>0})$ and Mellin transform**:
   - `SchwartzBruhat` & `SchwartzSeminorms`: seminorm family `schwartzBruhatPosSeminormFamily`,
     Fréchet locally convex `WithSeminorms` structure, topological isomorphism
     `schwartzBruhatPosEquivSchwartzCLE` with `SchwartzMap ℝ ℂ`, and continuity of Euler
     operators, multiplicative translations, and inversion.
   - `MellinSemiExp`: half-plane and entire analyticity of `mellin` on forward, backward, and
     two-sided semi-exponential decay subspaces, Euler operational identities, vertical strip
     rapid decay, vertical `L^p` bounds, and strip Cauchy integral reproduction.

3. **Mellin--Hardy bridge (`isInLeftHalfPlaneHardy_of_eq_zero_Ioo`,
   `mellinLeftHalfPlaneHardy`, `not_isInLeftHalfPlaneHardy_mellin_exp_neg_log_sq`)**:
   - If `φ` has backward semi-exponential decay (`MeasureTheory.HasBackwardSemiExpDecay φ`) and
     vanishes on `(0, 1)`, then `mellin φ` belongs to `Complex.LeftHalfPlaneHardySpace a p` for
     every `a < 0` and `1 ≤ p`, and is recovered on `Re(z) < a` as the Poisson integral of its
     boundary trace on `Re(s) = a`.
   - Conversely, the two-sided log-Gaussian `t ↦ exp(-(log t)^2)` (which has full support on
     `(0, ∞)`) has Mellin transform `s ↦ exp(s^2 / 4) * √π`, which does NOT belong to
     `Complex.IsInLeftHalfPlaneHardy a p` for ANY `a : ℝ` and ANY `p > 0`.

## Main declarations

* `MeasureTheory.HasBackwardSemiExpDecay.isInLeftHalfPlaneHardy_of_eq_zero_Ioo`: Hardy membership
  `Complex.IsInLeftHalfPlaneHardy a p (mellin φ)` (`a < 0`, `1 ≤ p`) when `φ` vanishes on `(0, 1)`.
* `MeasureTheory.HasBackwardSemiExpDecay.mellinLeftHalfPlaneHardy`: canonical lift of `mellin φ`
  into `Complex.LeftHalfPlaneHardySpace a p` (`a < 0`, `1 ≤ p`).
* `MeasureTheory.HasBackwardSemiExpDecay.mellinLeftHalfPlaneHardy_apply_of_mem`: evaluation on
  `Complex.leftHalfPlane a`.
* `MeasureTheory.HasBackwardSemiExpDecay.mellin_eq_integral_poissonKernelRight_boundaryFun`:
  boundary Poisson representation on `Re(z) < a` for Mellin transforms supported on `[1, ∞)`.
* `MeasureTheory.mellin_exp_neg_log_sq_ofReal`: explicit real-axis evaluation
  `mellin (fun t ↦ (Real.exp (-(Real.log t) ^ 2) : ℂ)) σ = Real.exp (σ ^ 2 / 4) * √π`.
* `MeasureTheory.not_isInLeftHalfPlaneHardy_mellin_exp_neg_log_sq`: non-membership of the
  log-Gaussian Mellin transform in `H^p(ℂ_{<a})` for all `a : ℝ` and `p > 0`.

## Source correspondence

Formalizes the unified Hardy-space and Mellin-transform framework on $\mathbb{C}_{<a}$ and
$\mathcal{S}(\mathbb{R}_{>0})$, connecting semi-exponential Mellin transforms with boundary
representations in $H^p(\mathbb{C}_{<a})$.
-/

@[expose] public section

open Filter Set Real Complex Asymptotics
open scoped Topology ENNReal

namespace MeasureTheory

section MellinHardyBridge

private lemma eulerHomogOp_iterate_eq_zero_Ioo {φ : ℝ → ℂ}
    (hsupp : ∀ t ∈ Ioo (0 : ℝ) 1, φ t = 0) (k : ℕ) :
    ∀ t ∈ Ioo (0 : ℝ) 1, (MeasureTheory.eulerHomogOp^[k] φ) t = 0 := by
  induction k with
  | zero => exact hsupp
  | succ k ih =>
    intro t ht
    rw [Function.iterate_succ_apply']
    have hev : MeasureTheory.eulerHomogOp^[k] φ =ᶠ[𝓝 t] 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      exact ih u hu
    rw [eulerHomogOp_apply, hev.deriv_eq, deriv_zero, Pi.zero_apply, smul_zero]

private lemma mellinL1Norm_le_of_eq_zero_Ioo {g : ℝ → ℂ}
    (hsupp : ∀ t ∈ Ioo (0 : ℝ) 1, g t = 0) {σ a : ℝ} (hσa : σ ≤ a)
    (hconv : MellinConvergent g a) :
    mellinL1Norm g σ ≤ mellinL1Norm g a := by
  rw [mellinL1Norm_def, mellinL1Norm_def]
  have hint_a : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * ‖g t‖) (Ioi 0) volume :=
    hconv.norm.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
      dsimp only
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
      simp)
  refine setIntegral_mono_of_nonneg ?_ ?_ hint_a
  · intro t ht0
    rcases lt_trichotomy t 1 with hlt | rfl | hgt
    · rw [hsupp t ⟨ht0, hlt⟩, norm_zero, mul_zero]
    · exact mul_nonneg (Real.rpow_nonneg zero_le_one _) (norm_nonneg _)
    · exact mul_nonneg (Real.rpow_nonneg ht0.le _) (norm_nonneg _)
  · intro t ht0
    rcases lt_trichotomy t 1 with hlt | rfl | hgt
    · rw [hsupp t ⟨ht0, hlt⟩, norm_zero, mul_zero, mul_zero]
    · simp
    · exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hgt.le (sub_le_sub_right hσa 1)) (norm_nonneg _)

/-- **Mellin-to-Hardy membership (`H^p(ℂ_{<a})`, `a < 0`, `1 ≤ p`)**:
if `φ : ℝ → ℂ` has backward semi-exponential decay (`HasBackwardSemiExpDecay φ`) and vanishes on
`(0, 1)`, then its Mellin transform `mellin φ` belongs to `Complex.IsInLeftHalfPlaneHardy a p`
for every `a < 0` and `1 ≤ p`. -/
theorem HasBackwardSemiExpDecay.isInLeftHalfPlaneHardy_of_eq_zero_Ioo {φ : ℝ → ℂ}
    (h : HasBackwardSemiExpDecay φ) (hsupp : ∀ t ∈ Ioo (0 : ℝ) 1, φ t = 0)
    {a p : ℝ} (ha : a < 0) (hp : 1 ≤ p) :
    Complex.IsInLeftHalfPlaneHardy a p (mellin φ) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hp_pos
  have hdiff : DifferentiableOn ℂ (mellin φ) (Complex.leftHalfPlane a) :=
    h.analyticOnNhd_mellin.differentiableOn.mono fun z hz ↦
      Complex.mem_leftHalfPlane_iff.2 ((Complex.mem_leftHalfPlane_iff.1 hz).trans ha)
  let B : ℝ := 4 * (mellinL1Norm φ a + mellinL1Norm (MeasureTheory.eulerHomogOp^[2] φ) a)
  have hB : 0 ≤ B := mul_nonneg (by positivity)
    (add_nonneg (mellinL1Norm_nonneg φ a) (mellinL1Norm_nonneg _ a))
  have hint_base : Integrable (fun t : ℝ ↦ (1 + |t|) ^ (-(2 : ℝ) * p)) volume := by
    have h1 := integrable_one_add_norm (E := ℝ) (μ := volume) (r := (2 : ℝ) * p)
      (by simpa [Module.finrank_self] using (by linarith : 1 < (2 : ℝ) * p))
    simpa only [Real.norm_eq_abs, neg_mul] using h1
  have hint_nn : 0 ≤ ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ) * p) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  let C : ℝ := B * (∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ) * p)) ^ (1 / p)
  refine ⟨hdiff, ?_⟩
  rw [Complex.leftHalfPlaneHardyENorm_def]
  refine ne_of_lt (lt_of_le_of_lt (iSup_le fun ⟨σ, hσa⟩ ↦ ?_) (ENNReal.ofReal_lt_top (r := C)))
  have hσ0 : σ < 0 := hσa.trans ha
  have hconvσ : MellinConvergent φ σ :=
    h.mellinConvergent (Complex.mem_leftHalfPlane_iff.2 (by simpa using hσ0))
  have hcont : Continuous (fun y : ℝ ↦ mellin φ ((σ : ℂ) + (y : ℂ) * I)) :=
    continuous_mellin_vertical hconvσ
  have h0_bound : ∀ y : ℝ, ‖mellin φ ((σ : ℂ) + (y : ℂ) * I)‖ ≤ mellinL1Norm φ a := by
    intro y
    have h0 := norm_pow_mul_norm_mellin_vertical_le (f := φ) (σ := σ) (n := 0)
      (fun _ hk ↦ absurd hk (Nat.not_lt_zero _))
      (fun k hk ↦ by cases Nat.le_zero.1 hk; exact hconvσ) y
    rw [pow_zero, one_mul] at h0
    exact h0.trans (mellinL1Norm_le_of_eq_zero_Ioo hsupp hσa.le
      (h.mellinConvergent (Complex.mem_leftHalfPlane_iff.2 (by simpa using ha))))
  have h2_bound : ∀ y : ℝ,
      ‖(σ : ℂ) + (y : ℂ) * I‖ ^ 2 * ‖mellin φ ((σ : ℂ) + (y : ℂ) * I)‖ ≤
        mellinL1Norm (MeasureTheory.eulerHomogOp^[2] φ) a := by
    intro y
    have h2 := norm_pow_mul_norm_mellin_vertical_le (f := φ) (σ := σ) (n := 2)
      (fun k _ ↦ ((isSchwartzBruhatPos_iff _).1
        (((hasBackwardSemiExpDecay_iff φ).1 h).1.eulerHomogOp_iterate k)).1.differentiableOn
        (by simp))
      (fun k _ ↦ h.mellinConvergent_eulerHomogOp_iterate k
        (Complex.mem_leftHalfPlane_iff.2 (by simpa using hσ0))) y
    exact h2.trans (mellinL1Norm_le_of_eq_zero_Ioo
      (eulerHomogOp_iterate_eq_zero_Ioo hsupp 2) hσa.le
      (h.mellinConvergent_eulerHomogOp_iterate 2
        (Complex.mem_leftHalfPlane_iff.2 (by simpa using ha))))
  have hpt_bound : ∀ y : ℝ, ‖mellin φ ((σ : ℂ) + (y : ℂ) * I)‖ ≤ B * (1 + |y|) ^ (-(2 : ℝ)) := by
    intro y
    have hy_norm : |y| ≤ ‖(σ : ℂ) + (y : ℂ) * I‖ := by
      have him : ((σ : ℂ) + (y : ℂ) * I).im = y := by simp
      simpa only [him] using abs_im_le_norm ((σ : ℂ) + (y : ℂ) * I)
    have h1y : 1 + |y| ≤ 2 * max 1 ‖(σ : ℂ) + (y : ℂ) * I‖ := by
      calc 1 + |y| ≤ 1 + ‖(σ : ℂ) + (y : ℂ) * I‖ := by gcongr
        _ ≤ max 1 ‖(σ : ℂ) + (y : ℂ) * I‖ + max 1 ‖(σ : ℂ) + (y : ℂ) * I‖ :=
            add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * max 1 ‖(σ : ℂ) + (y : ℂ) * I‖ := by ring
    have hmax : (max 1 ‖(σ : ℂ) + (y : ℂ) * I‖) ^ 2 ≤ 1 + ‖(σ : ℂ) + (y : ℂ) * I‖ ^ 2 := by
      rcases le_total 1 ‖(σ : ℂ) + (y : ℂ) * I‖ with hle | hle
      · rw [max_eq_right hle]; exact le_add_of_nonneg_left zero_le_one
      · rw [max_eq_left hle, one_pow]; exact le_add_of_nonneg_right (sq_nonneg _)
    have hpoly : (1 + |y|) ^ 2 * ‖mellin φ ((σ : ℂ) + (y : ℂ) * I)‖ ≤ B := by
      calc (1 + |y|) ^ 2 * ‖mellin φ ((σ : ℂ) + (y : ℂ) * I)‖
          ≤ (2 * max 1 ‖(σ : ℂ) + (y : ℂ) * I‖) ^ 2 * ‖mellin φ ((σ : ℂ) + (y : ℂ) * I)‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1y 2) (norm_nonneg _)
        _ = 4 * ((max 1 ‖(σ : ℂ) + (y : ℂ) * I‖) ^ 2 * ‖mellin φ ((σ : ℂ) + (y : ℂ) * I)‖) := by
            ring
        _ ≤ 4 * ((1 + ‖(σ : ℂ) + (y : ℂ) * I‖ ^ 2) * ‖mellin φ ((σ : ℂ) + (y : ℂ) * I)‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hmax (norm_nonneg _)) (by positivity)
        _ = 4 * (‖mellin φ ((σ : ℂ) + (y : ℂ) * I)‖ +
              ‖(σ : ℂ) + (y : ℂ) * I‖ ^ 2 * ‖mellin φ ((σ : ℂ) + (y : ℂ) * I)‖) := by ring
        _ ≤ B := mul_le_mul_of_nonneg_left (add_le_add (h0_bound y) (h2_bound y)) (by positivity)
    rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact hpoly
  have hint : Integrable (fun y : ℝ ↦ B ^ p * (1 + |y|) ^ (-(2 : ℝ) * p)) volume :=
    hint_base.const_mul (B ^ p)
  have hpt_enorm : ∀ y : ℝ,
      ‖mellin φ ((σ : ℂ) + (y : ℂ) * I)‖ₑ ^ p ≤
        ENNReal.ofReal (B ^ p * (1 + |y|) ^ (-(2 : ℝ) * p)) := fun y ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖mellin φ ((σ : ℂ) + (y : ℂ) * I)‖ ^ p
        ≤ (B * (1 + |y|) ^ (-(2 : ℝ))) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) (hpt_bound y) hp_pos.le
      _ = B ^ p * (1 + |y|) ^ (-(2 : ℝ) * p) := by
          rw [Real.mul_rpow hB (Real.rpow_nonneg (by positivity) _),
            ← Real.rpow_mul (by positivity)]
  have hlint : ∫⁻ y : ℝ, ‖mellin φ ((σ : ℂ) + (y : ℂ) * I)‖ₑ ^ p ≤
      ENNReal.ofReal (B ^ p * ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ) * p)) := by
    refine (lintegral_mono hpt_enorm).trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun _ ↦ mul_nonneg (Real.rpow_nonneg hB p)
            (Real.rpow_nonneg (by positivity) _)),
        integral_const_mul]
  rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top hcont.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp_pos.le]
  calc (∫⁻ y : ℝ, ‖mellin φ ((σ : ℂ) + (y : ℂ) * I)‖ₑ ^ p) ^ (1 / p)
      ≤ (ENNReal.ofReal (B ^ p * ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ) * p))) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hlint (by positivity)
    _ = ENNReal.ofReal ((B ^ p * ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ) * p)) ^ (1 / p)) :=
        ENNReal.ofReal_rpow_of_nonneg
          (mul_nonneg (Real.rpow_nonneg hB p) hint_nn) (by positivity)
    _ = ENNReal.ofReal C := by
        dsimp only [C]
        rw [Real.mul_rpow (Real.rpow_nonneg hB p) hint_nn,
          ← Real.rpow_mul hB, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- Canonical lift of `mellin φ` into `Complex.LeftHalfPlaneHardySpace a p` (`a < 0`, `1 ≤ p`)
when `φ` has backward semi-exponential decay and vanishes on `(0, 1)`. -/
noncomputable def HasBackwardSemiExpDecay.mellinLeftHalfPlaneHardy {φ : ℝ → ℂ}
    (h : HasBackwardSemiExpDecay φ) (hsupp : ∀ t ∈ Ioo (0 : ℝ) 1, φ t = 0)
    {a p : ℝ} (ha : a < 0) (hp : 1 ≤ p) :
    Complex.LeftHalfPlaneHardySpace a p :=
  let _ : Fact (0 < p) := ⟨zero_lt_one.trans_le hp⟩
  let hH := h.isInLeftHalfPlaneHardy_of_eq_zero_Ioo hsupp ha hp
  Complex.LeftHalfPlaneHardySpace.mkOfDifferentiableOn (mellin φ) hH.1 hH.2

/-- Evaluation of `HasBackwardSemiExpDecay.mellinLeftHalfPlaneHardy` on
`Complex.leftHalfPlane a`. -/
@[simp]
theorem HasBackwardSemiExpDecay.mellinLeftHalfPlaneHardy_apply_of_mem {φ : ℝ → ℂ}
    (h : HasBackwardSemiExpDecay φ) (hsupp : ∀ t ∈ Ioo (0 : ℝ) 1, φ t = 0)
    {a p : ℝ} (ha : a < 0) (hp : 1 ≤ p) {z : ℂ} (hz : z ∈ Complex.leftHalfPlane a) :
    h.mellinLeftHalfPlaneHardy hsupp ha hp z = mellin φ z := by
  let _ : Fact (0 < p) := ⟨zero_lt_one.trans_le hp⟩
  exact Complex.LeftHalfPlaneHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz

/-- **Boundary Poisson integral representation for Mellin transforms**:
if `φ` has backward semi-exponential decay and vanishes on `(0, 1)`, then for every `a < 0`
and `z ∈ Complex.leftHalfPlane a`, `mellin φ z` is the Poisson integral along `Re(s) = a` of the
vertical boundary trace of `h.mellinLeftHalfPlaneHardy hsupp ha le_rfl`. -/
theorem HasBackwardSemiExpDecay.mellin_eq_integral_poissonKernelRight_boundaryFun
    {φ : ℝ → ℂ} (h : HasBackwardSemiExpDecay φ) (hsupp : ∀ t ∈ Ioo (0 : ℝ) 1, φ t = 0)
    {a : ℝ} (ha : a < 0) {z : ℂ} (hz : z ∈ Complex.leftHalfPlane a) :
    mellin φ z = ∫ t : ℝ, Real.poissonKernelRight (a - z.re) (z.im - t) •
      (h.mellinLeftHalfPlaneHardy hsupp ha le_rfl).boundaryFun t := by
  let _ : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
  rw [← h.mellinLeftHalfPlaneHardy_apply_of_mem hsupp ha le_rfl hz]
  exact (h.mellinLeftHalfPlaneHardy hsupp ha le_rfl).eq_integral_poissonKernelRight_boundaryFun hz

/-- **Explicit real-axis Mellin transform of the log-Gaussian**:
`mellin (fun t ↦ exp (-(log t)^2)) σ = exp (σ^2 / 4) * √π` for every `σ : ℝ`. -/
theorem mellin_exp_neg_log_sq_ofReal (σ : ℝ) :
    mellin (fun t : ℝ ↦ (Real.exp (-(Real.log t) ^ 2) : ℂ)) σ =
      (Real.exp (σ ^ 2 / 4) * Real.sqrt Real.pi : ℂ) := by
  rw [mellin, ← integral_comp_exp]
  have hre : (fun u : ℝ ↦
      Real.exp u • ((Real.exp u : ℂ) ^ ((σ : ℂ) - 1) •
        (Real.exp (-(Real.log (Real.exp u)) ^ 2) : ℂ))) =
      fun u : ℝ ↦
        (Real.exp (σ ^ 2 / 4) : ℂ) * Complex.ofRealCLM (Real.exp (-1 * (u - σ / 2) ^ 2)) := by
    ext u
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    rw [Real.log_exp, Complex.real_smul, smul_eq_mul, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, ← Complex.ofReal_cpow hexp_pos.le,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofRealCLM_apply,
      ← Complex.ofReal_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add,
      ← Real.exp_add]
    congr 1
    ring
  have hint : Integrable (fun u : ℝ ↦ Real.exp (-1 * (u - σ / 2) ^ 2)) volume :=
    (integrable_exp_neg_mul_sq one_pos).comp_sub_right (σ / 2)
  rw [hre, integral_const_mul, Complex.ofRealCLM.integral_comp_comm hint,
    Complex.ofRealCLM_apply, integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-1 * u ^ 2)) (σ / 2),
    integral_gaussian, div_one, ← Complex.ofReal_mul]

/-- **Sharpness of half-plane support**: the Mellin transform of the two-sided log-Gaussian
`t ↦ exp(-(log t)^2)` does NOT belong to `Complex.IsInLeftHalfPlaneHardy a p` for ANY `a : ℝ`
and ANY `p > 0`. -/
theorem not_isInLeftHalfPlaneHardy_mellin_exp_neg_log_sq (a : ℝ) {p : ℝ} (hp : 0 < p) :
    ¬ Complex.IsInLeftHalfPlaneHardy a p
        (mellin (fun t : ℝ ↦ (Real.exp (-(Real.log t) ^ 2) : ℂ))) := by
  intro hH
  let _ : Fact (0 < p) := ⟨hp⟩
  let Φ : Complex.LeftHalfPlaneHardySpace a p :=
    Complex.LeftHalfPlaneHardySpace.mkOfDifferentiableOn _ hH.1 hH.2
  let M : ℝ := (Complex.leftHalfPlaneHardyENorm a p Φ).toReal
  have hbound : ∀ σ : ℝ, σ < a →
      Real.exp (σ ^ 2 / 4) * Real.sqrt Real.pi ≤
        (4 / (Real.pi * (a - σ))) ^ (1 / p) * M := by
    intro σ hσa
    have hmem : (σ : ℂ) ∈ Complex.leftHalfPlane a :=
      Complex.mem_leftHalfPlane_iff.2 (by simpa using hσa)
    have h1 := Φ.norm_apply_le_of_pos hmem
    rw [Complex.LeftHalfPlaneHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hmem,
      mellin_exp_neg_log_sq_ofReal, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _))] at h1
    simpa only [Complex.ofReal_re] using h1
  have hlhs : Tendsto (fun σ : ℝ ↦ Real.exp (σ ^ 2 / 4) * Real.sqrt Real.pi) atBot atTop := by
    have hsq : Tendsto (fun σ : ℝ ↦ σ ^ 2 / 4) atBot atTop := by
      have h1 : Tendsto (fun σ : ℝ ↦ σ ^ 2) atBot atTop := by
        rw [tendsto_atBot_atTop]
        intro b
        refine ⟨-Real.sqrt (max b 0), fun σ hσ ↦ ?_⟩
        have h0 : Real.sqrt (max b 0) ≤ -σ := le_neg_of_le_neg hσ
        calc b ≤ max b 0 := le_max_left _ _
          _ = Real.sqrt (max b 0) ^ 2 := (Real.sq_sqrt (le_max_right _ _)).symm
          _ ≤ (-σ) ^ 2 := sq_le_sq.2 (by
              rwa [abs_of_nonneg (Real.sqrt_nonneg _),
                abs_of_nonneg ((Real.sqrt_nonneg _).trans h0)])
          _ = σ ^ 2 := neg_sq σ
      exact Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 4) h1
    exact (Real.tendsto_exp_atTop.comp hsq).atTop_mul_const (Real.sqrt_pos.2 Real.pi_pos)
  have hrhs : Tendsto (fun σ : ℝ ↦ (4 / (Real.pi * (a - σ))) ^ (1 / p) * M) atBot (𝓝 0) := by
    have hsub : Tendsto (fun σ : ℝ ↦ Real.pi * (a - σ)) atBot atTop := by
      have h1 : Tendsto (fun σ : ℝ ↦ a - σ) atBot atTop := by
        have h2 := tendsto_neg_atBot_atTop.atTop_add (tendsto_const_nhds (x := a))
        exact h2.congr fun σ ↦ by ring
      exact Tendsto.const_mul_atTop Real.pi_pos h1
    have hdiv : Tendsto (fun σ : ℝ ↦ 4 / (Real.pi * (a - σ))) atBot (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsub
    have hrpow : Tendsto (fun σ : ℝ ↦ (4 / (Real.pi * (a - σ))) ^ (1 / p)) atBot (𝓝 0) := by
      have hcomp :=
        (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / p)).continuousAt.tendsto.comp hdiv
      simpa only [Function.comp_def, Real.zero_rpow (by positivity : (1 / p) ≠ 0)] using hcomp
    simpa only [zero_mul] using hrpow.mul_const M
  have hev_lhs : ∀ᶠ σ : ℝ in atBot, (1 : ℝ) ≤ Real.exp (σ ^ 2 / 4) * Real.sqrt Real.pi :=
    hlhs.eventually_ge_atTop 1
  have hev_rhs : ∀ᶠ σ : ℝ in atBot,
      (4 / (Real.pi * (a - σ))) ^ (1 / p) * M < (1 : ℝ) :=
    hrhs.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨σ, hσa, h1, h2⟩ := ((eventually_lt_atBot a).and (hev_lhs.and hev_rhs)).exists
  linarith [hbound σ hσa]

end MellinHardyBridge

end MeasureTheory
