module

public import PaperLib.Analysis.Holder.PeriodicC2
public import TauCeti.Analysis.Fredholm.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Fredholm.CompactPerturbation

/-!
# Explicit Screened Inverse, Periodic Maximum Principle, and 1D Periodic Elliptic Isomorphism

Develops the linear periodic second-order elliptic ODE theory on the `T`-periodic Hölder spaces
`PeriodicHolderSpace T β ℝ`, `PeriodicC1HolderSpace T β ℝ`, and `PeriodicC2HolderSpace T β ℝ` for
`0 < T` and `β ≤ 1`:

1. **Explicit factorization inverse of `-∂_xx + 1`**: factors `-∂_xx + 1 = (1 + ∂_x)(1 - ∂_x)`
   via `firstOrderPlusInvL` (solving `p' + p = g`) and `firstOrderMinusInvL` (solving
   `h - h' = p`), assembling them into `screenedPeriodicInvL` and `screenedPeriodicCLE`.
2. **One-dimensional periodic maximum and minimum principles**: pointwise global extrema bounds
   (`periodic_le_of_elliptic_le`, `periodic_ge_of_elliptic_ge`,
   `periodic_eq_zero_of_elliptic_eq_zero`, `periodic_abs_le_of_elliptic_le`) for
   twice-differentiable `T`-periodic functions satisfying `-u'' + b u' + c u ≤ M c` with `c > 0`,
   together with their `PeriodicC2HolderSpace` specializations.
3. **Fredholm index-zero isomorphism for variable-coefficient periodic elliptic operators**: proves
   compactness of `PeriodicC1HolderSpace.toHolderL` and `PeriodicC2HolderSpace.toC1L` up to `β ≤ 1`,
   expresses `(periodicEllipticOpL b c).comp (screenedPeriodicInvL hT hβ)` as `1 + K` with `K`
   compact, deduces Fredholmness of index `0`, and combines injectivity from the periodic maximum
   principle to build `periodicEllipticOpCLE`.
4. **Non-vacuity and sharpness witnesses**: exact cosine-mode evaluation
   `screenedPeriodicCLE_symm_cos` and failure of injectivity and surjectivity at `b = 0, c = 0`
   (`not_injective_periodicEllipticOpL_zero_zero`, `not_surjective_periodicEllipticOpL_zero_zero`).

## Main declarations

* `PaperLib.PeriodicElliptic.firstOrderPlusInvL`,
  `PaperLib.PeriodicElliptic.firstOrderMinusInvL`: explicit first-order `T`-periodic Hölder
  inverses for `1 + ∂_x` and `1 - ∂_x`.
* `PaperLib.PeriodicElliptic.screenedPeriodicInvL`,
  `PaperLib.PeriodicElliptic.screenedPeriodicCLE`: explicit two-sided inverse and continuous linear
  equivalence for `-∂_xx + 1` between `C_T^{2,β}` and `C_T^{0,β}`.
* `PaperLib.PeriodicElliptic.periodic_le_of_elliptic_le`,
  `PaperLib.PeriodicElliptic.periodic_ge_of_elliptic_ge`,
  `PaperLib.PeriodicElliptic.periodic_eq_zero_of_elliptic_eq_zero`,
  `PaperLib.PeriodicElliptic.periodic_abs_le_of_elliptic_le`: classical 1D periodic maximum,
  minimum, uniqueness, and supremum bounds.
* `PaperLib.PeriodicElliptic.periodicC2_le_of_elliptic_le`,
  `PaperLib.PeriodicElliptic.periodicC2_ge_of_elliptic_ge`,
  `PaperLib.PeriodicElliptic.periodicC2_eq_zero_of_elliptic_eq_zero`,
  `PaperLib.PeriodicElliptic.periodicC2_abs_le_of_elliptic_le`: `PeriodicC2HolderSpace`
  specializations.
* `PaperLib.PeriodicElliptic.isCompactOperator_periodicC1_toHolderL`,
  `PaperLib.PeriodicElliptic.isCompactOperator_periodicC2_toC1L`: compact embeddings for `0 < T`
  and `β ≤ 1`.
* `PaperLib.PeriodicElliptic.periodicEllipticOpL`,
  `PaperLib.PeriodicElliptic.isFredholm_periodicEllipticOpL`,
  `PaperLib.PeriodicElliptic.index_periodicEllipticOpL`,
  `PaperLib.PeriodicElliptic.periodicEllipticOpCLE`: variable-coefficient 1D periodic elliptic
  operator, Fredholm index-zero property, and isomorphism for `c ≥ c₀ > 0`.
* `PaperLib.PeriodicElliptic.screenedPeriodicCLE_symm_cos`,
  `PaperLib.PeriodicElliptic.not_injective_periodicEllipticOpL_zero_zero`,
  `PaperLib.PeriodicElliptic.not_surjective_periodicEllipticOpL_zero_zero`: active and sharpness
  witnesses.
-/

public section
noncomputable section

namespace PaperLib.PeriodicElliptic
open Filter MeasureTheory Metric Set Topology TauCeti
open scoped NNReal BoundedContinuousFunction

/-! ### 0. Internal PeriodicC2HolderSpace Component Helpers -/

section InternalHelpers
variable {T : ℝ} {β : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem c2_toHolder_eq (u : PeriodicC2HolderSpace T β E) : u.toHolder = u.toC1.toHolder :=
  PeriodicHolderSpace.ext fun t ↦ by simp

private theorem c2_derivHolder_eq (u : PeriodicC2HolderSpace T β E) :
    u.derivHolder = u.derivC1.toHolder := PeriodicHolderSpace.ext fun t ↦ by simp

private theorem c2_secondDerivHolder_eq (u : PeriodicC2HolderSpace T β E) :
    u.secondDerivHolder = u.derivC1.derivHolder :=
  PeriodicHolderSpace.ext fun t ↦ (u.hasDerivAt_deriv t).unique (by
    convert u.derivC1.hasDerivAt t using 1; exact funext fun s ↦ (u.derivC1_apply s).symm)
end InternalHelpers

/-! ### 1. Explicit Factorization Inverse of `-∂_xx + 1` -/

section ScreenedInverse
variable {T : ℝ} {β : ℝ≥0}

private theorem exp_sub_one_pos (hT : 0 < T) : 0 < Real.exp T - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr hT)

private def plusFun (T : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Real.exp T - 1)⁻¹ * ∫ t in (0 : ℝ)..T, Real.exp t * g (x + t)

private theorem periodic_plusFun (g : PeriodicHolderSpace T β ℝ) :
    Function.Periodic (plusFun T g) T := fun x ↦ by
  dsimp only [plusFun]; congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [add_right_comm, g.apply_add_period (x + t)]

private theorem abs_plusFun_le (hT : 0 < T) (g : PeriodicHolderSpace T β ℝ) (x : ℝ) :
    |plusFun T g x| ≤ ‖g‖ := by
  have hden : 0 < Real.exp T - 1 := exp_sub_one_pos hT
  have hcont : Continuous (fun t : ℝ ↦ Real.exp t * g (x + t)) :=
    Real.continuous_exp.mul (g.continuous.comp (continuous_const.add continuous_id))
  have hint_abs := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hT.le
    (f := fun t ↦ Real.exp t * g (x + t))
  have hmono : ∫ t in (0 : ℝ)..T, |Real.exp t * g (x + t)| ≤
      ∫ t in (0 : ℝ)..T, Real.exp t * ‖g‖ := by
    refine intervalIntegral.integral_mono_on hT.le (hcont.abs.intervalIntegrable _ _)
      ((Real.continuous_exp.mul continuous_const).intervalIntegrable _ _) fun t _ ↦ ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos t)]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using g.norm_apply_le (x + t))
      (Real.exp_pos t).le
  have hexp : ∫ t in (0 : ℝ)..T, Real.exp t * ‖g‖ = (Real.exp T - 1) * ‖g‖ := by
    rw [intervalIntegral.integral_mul_const, integral_exp, Real.exp_zero]
  have hle := hint_abs.trans (hmono.trans_eq hexp)
  rw [plusFun, abs_mul, abs_of_pos (inv_pos.mpr hden)]
  calc (Real.exp T - 1)⁻¹ * |∫ t in (0 : ℝ)..T, Real.exp t * g (x + t)|
      ≤ (Real.exp T - 1)⁻¹ * ((Real.exp T - 1) * ‖g‖) :=
        mul_le_mul_of_nonneg_left hle (inv_pos.mpr hden).le
    _ = ‖g‖ := by field_simp [hden.ne']

private theorem hasDerivAt_plusFun (hT : 0 < T) (g : PeriodicHolderSpace T β ℝ) (x : ℝ) :
    HasDerivAt (plusFun T g) (g x - plusFun T g x) x := by
  have hden : Real.exp T - 1 ≠ 0 := (exp_sub_one_pos hT).ne'
  let f : ℝ → ℝ := fun s ↦ Real.exp s * g s
  have hf : Continuous f := Real.continuous_exp.mul g.continuous
  let F : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, f s
  have hF : ∀ y : ℝ, HasDerivAt F (f y) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 y)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hrepr : ∀ y : ℝ,
      plusFun T g y = (Real.exp T - 1)⁻¹ * (Real.exp (-y) * (F (y + T) - F y)) := fun y ↦ by
    rw [plusFun]; congr 1
    have hshift : ∫ t in (0 : ℝ)..T, Real.exp t * g (y + t) =
        Real.exp (-y) * ∫ t in (0 : ℝ)..T, f (y + t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [f]; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel_left]
    have hcomp := intervalIntegral.integral_comp_add_left f y (a := (0 : ℝ)) (b := T)
    rw [add_zero] at hcomp
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) 0 y) (hf.intervalIntegrable (μ := volume) y (y + T))
    have hint_eq : ∫ s in y..(y + T), f s = F (y + T) - F y := by
      change F y + ∫ s in y..(y + T), f s = F (y + T) at hadj; linarith
    rw [hshift, hcomp, hint_eq]
  have hFT : HasDerivAt (fun y ↦ F (y + T)) (f (x + T)) x := by
    simpa [Function.comp_def] using (hF (x + T)).comp x ((hasDerivAt_id x).add_const T)
  have hexp_neg : HasDerivAt (fun y ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  have hprod := (hexp_neg.mul (hFT.sub (hF x))).const_mul (Real.exp T - 1)⁻¹
  have hfun_eq :
      plusFun T g = fun y ↦ (Real.exp T - 1)⁻¹ * (Real.exp (-y) * (F (y + T) - F y)) :=
    funext hrepr
  have hfT : f (x + T) - f x = (Real.exp T - 1) * (Real.exp x * g x) := by
    dsimp only [f]; rw [g.apply_add_period x, Real.exp_add]; ring
  have hexp_inv : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hderiv_val : (Real.exp T - 1)⁻¹ *
      ((-Real.exp (-x)) * (F (x + T) - F x) + Real.exp (-x) * (f (x + T) - f x)) =
      g x - (Real.exp T - 1)⁻¹ * (Real.exp (-x) * (F (x + T) - F x)) := by
    rw [hfT]
    have h1 : (Real.exp T - 1)⁻¹ * ((-Real.exp (-x)) * (F (x + T) - F x) +
        Real.exp (-x) * ((Real.exp T - 1) * (Real.exp x * g x))) =
        ((Real.exp T - 1)⁻¹ * (Real.exp T - 1)) * (Real.exp (-x) * Real.exp x) * g x -
          (Real.exp T - 1)⁻¹ * (Real.exp (-x) * (F (x + T) - F x)) := by ring
    rw [h1, inv_mul_cancel₀ hden, hexp_inv, one_mul, one_mul]
  rw [hfun_eq]; dsimp only; rw [← hderiv_val]; exact hprod

private theorem lipschitzWith_plusFun (hT : 0 < T) (g : PeriodicHolderSpace T β ℝ) :
    LipschitzWith (2 * ‖g‖₊) (plusFun T g) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun x ↦ (hasDerivAt_plusFun hT g x).differentiableAt) fun x ↦ ?_
  rw [(hasDerivAt_plusFun hT g x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mul,
    NNReal.coe_ofNat, coe_nnNorm, Real.norm_eq_abs]
  have hgx : |g x| ≤ ‖g‖ := by simpa [Real.norm_eq_abs] using g.norm_apply_le x
  exact (abs_sub _ _).trans (by linarith [abs_plusFun_le hT g x])

private theorem two_mul_norm_rpow_identity {β : ℝ≥0} (r : ℝ) (hr : 0 ≤ r) :
    (2 * r) ^ (1 - (β : ℝ)) * (2 * r) ^ (β : ℝ) = 2 * r := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · rw [mul_zero]; by_cases hβ0 : (β : ℝ) = 0 <;> simp [hβ0, Real.zero_rpow]
  · rw [← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one]

private def plusHolder (hT : 0 < T) (hβ : β ≤ 1) (g : PeriodicHolderSpace T β ℝ) :
    PeriodicHolderSpace T β ℝ :=
  let hlip := lipschitzWith_plusFun hT g
  let hM : ∀ x, ‖plusFun T g x‖ ≤ ‖g‖ := fun x ↦ by
    simpa [Real.norm_eq_abs] using abs_plusFun_le hT g x
  PeriodicHolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup (plusFun T g) hlip.continuous ‖g‖ hM)
    (by change MemHolder β (plusFun T g)
        exact (holderWith_of_lipschitzWith hβ (norm_nonneg g) hM hlip).memHolder)
    (periodic_plusFun g)

private theorem plusHolder_apply (hT : 0 < T) (hβ : β ≤ 1) (g : PeriodicHolderSpace T β ℝ)
    (x : ℝ) : plusHolder hT hβ g x = plusFun T g x :=
  PeriodicHolderSpace.ofBoundedContinuousFunction_apply _ _ _ x

private theorem norm_plusHolder_le (hT : 0 < T) (hβ : β ≤ 1) (g : PeriodicHolderSpace T β ℝ) :
    ‖plusHolder hT hβ g‖ ≤ 3 * ‖g‖ := by
  have hM : ∀ x, ‖plusFun T g x‖ ≤ ‖g‖ := fun x ↦ by
    simpa [Real.norm_eq_abs] using abs_plusFun_le hT g x
  have hcoe : (plusHolder hT hβ g : ℝ → ℝ) = plusFun T g := funext (plusHolder_apply hT hβ g)
  have hle := PeriodicHolderSpace.norm_le_of_norm_le_of_holderWith (u := plusHolder hT hβ g)
    (M := ‖g‖) (norm_nonneg g) (fun x ↦ by simpa [plusHolder_apply] using hM x)
    (hcoe ▸ holderWith_of_lipschitzWith hβ (norm_nonneg g) hM (lipschitzWith_plusFun hT g))
  refine hle.trans_eq ?_
  change ‖g‖ + (2 * ‖g‖) ^ (1 - (β : ℝ)) * (2 * ‖g‖) ^ (β : ℝ) = 3 * ‖g‖
  rw [two_mul_norm_rpow_identity ‖g‖ (norm_nonneg g)]; ring

private def plusC1 (hT : 0 < T) (hβ : β ≤ 1) (g : PeriodicHolderSpace T β ℝ) :
    PeriodicC1HolderSpace T β ℝ :=
  ⟨plusHolder hT hβ g, g - plusHolder hT hβ g, fun x ↦ by
    convert hasDerivAt_plusFun hT g x using 1
    · exact funext (plusHolder_apply hT hβ g)
    · rw [PeriodicHolderSpace.sub_apply, plusHolder_apply]⟩

private theorem plusC1_apply (hT : 0 < T) (hβ : β ≤ 1) (g : PeriodicHolderSpace T β ℝ) (x : ℝ) :
    plusC1 hT hβ g x = plusFun T g x := plusHolder_apply hT hβ g x

/-- Explicit first-order `T`-periodic Hölder inverse of `1 + ∂_x`: sends `g` to
`p x = (Real.exp T - 1)⁻¹ * ∫ t in 0..T, Real.exp t * g (x + t)`, solving `p' + p = g`. -/
def firstOrderPlusInvL (hT : 0 < T) (hβ : β ≤ 1) :
    PeriodicHolderSpace T β ℝ →L[ℝ] PeriodicC1HolderSpace T β ℝ :=
  LinearMap.mkContinuous
    { toFun := plusC1 hT hβ
      map_add' := fun g₁ g₂ ↦ PeriodicC1HolderSpace.ext fun x ↦ by
        simp only [plusC1_apply, PeriodicC1HolderSpace.add_apply, plusFun,
          PeriodicHolderSpace.add_apply, mul_add]
        have hint : ∀ w : PeriodicHolderSpace T β ℝ,
            IntervalIntegrable (fun t ↦ Real.exp t * w (x + t)) volume 0 T := fun w ↦
          (Real.continuous_exp.mul
            (w.continuous.comp (continuous_const.add continuous_id))).intervalIntegrable 0 T
        rw [intervalIntegral.integral_add (hint g₁) (hint g₂), mul_add]
      map_smul' := fun c g ↦ PeriodicC1HolderSpace.ext fun x ↦ by
        simp only [plusC1_apply, PeriodicC1HolderSpace.smul_apply, smul_eq_mul,
          RingHom.id_apply, plusFun, PeriodicHolderSpace.smul_apply]
        simp_rw [show ∀ t, Real.exp t * (c * g (x + t)) = c * (Real.exp t * g (x + t)) by
          intro t; ring]
        rw [intervalIntegral.integral_const_mul]; ring }
    7 fun g ↦ by
      change ‖plusHolder hT hβ g‖ + ‖g - plusHolder hT hβ g‖ ≤ 7 * ‖g‖
      have hp := norm_plusHolder_le hT hβ g
      have hd : ‖g - plusHolder hT hβ g‖ ≤ ‖g‖ + ‖plusHolder hT hβ g‖ := norm_sub_le _ _
      linarith

@[simp, grind =] theorem firstOrderPlusInvL_apply (hT : 0 < T) (hβ : β ≤ 1)
    (g : PeriodicHolderSpace T β ℝ) (x : ℝ) :
    firstOrderPlusInvL hT hβ g x =
      (Real.exp T - 1)⁻¹ * ∫ t in (0 : ℝ)..T, Real.exp t * g (x + t) := by
  exact plusC1_apply hT hβ g x

/-- Operator norm bound `‖firstOrderPlusInvL hT hβ‖ ≤ 7`. -/
theorem norm_firstOrderPlusInvL_le (hT : 0 < T) (hβ : β ≤ 1) :
    ‖firstOrderPlusInvL (T := T) (β := β) hT hβ‖ ≤ 7 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

/-- Right-inverse ODE identity for `firstOrderPlusInvL`: `p' + p = g`. -/
theorem derivHolder_add_toHolder_firstOrderPlusInvL (hT : 0 < T) (hβ : β ≤ 1)
    (g : PeriodicHolderSpace T β ℝ) :
    (firstOrderPlusInvL hT hβ g).derivHolder + (firstOrderPlusInvL hT hβ g).toHolder = g := by
  change (g - plusHolder hT hβ g) + plusHolder hT hβ g = g; exact sub_add_cancel g _

/-- Left-inverse identity for `firstOrderPlusInvL`: `R₊(p' + p) = p`. -/
theorem firstOrderPlusInvL_derivHolder_add_toHolder (hT : 0 < T) (hβ : β ≤ 1)
    (p : PeriodicC1HolderSpace T β ℝ) :
    firstOrderPlusInvL hT hβ (p.derivHolder + p.toHolder) = p := by
  have hden : Real.exp T - 1 ≠ 0 := (exp_sub_one_pos hT).ne'
  ext x; rw [firstOrderPlusInvL_apply]
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp s * p (x + s))
      (Real.exp t * (p.derivHolder + p.toHolder) (x + t)) t := fun t ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ p (x + s)) (p.derivHolder (x + t)) t := by
      simpa [Function.comp_def] using (p.hasDerivAt (x + t)).comp t ((hasDerivAt_id t).const_add x)
    convert (Real.hasDerivAt_exp t).mul hp using 1
    rw [PeriodicHolderSpace.add_apply, PeriodicC1HolderSpace.toHolder_apply]; ring
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ Real.exp t * (p.derivHolder + p.toHolder) (x + t)) volume 0 T :=
    (Real.continuous_exp.mul ((p.derivHolder + p.toHolder).continuous.comp
      (continuous_const.add continuous_id))).intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hint,
    Real.exp_zero, add_zero, one_mul, p.periodic x,
    show Real.exp T * p x - p x = (Real.exp T - 1) * p x by ring]
  field_simp [hden]

/-- Explicit first-order `T`-periodic Hölder inverse of `1 - ∂_x`: sends `p` to
`h x = (Real.exp T - 1)⁻¹ * ∫ t in 0..T, Real.exp t * p (x - t)`, solving `h - h' = p`. -/
def firstOrderMinusInvL (hT : 0 < T) (hβ : β ≤ 1) :
    PeriodicHolderSpace T β ℝ →L[ℝ] PeriodicC1HolderSpace T β ℝ :=
  PeriodicC1HolderSpace.reflectL.comp ((firstOrderPlusInvL hT hβ).comp PeriodicHolderSpace.reflectL)

/-- Defining reflection factorization of `firstOrderMinusInvL`. -/
theorem firstOrderMinusInvL_def (hT : 0 < T) (hβ : β ≤ 1) :
    firstOrderMinusInvL (T := T) (β := β) hT hβ =
      PeriodicC1HolderSpace.reflectL.comp
        ((firstOrderPlusInvL hT hβ).comp PeriodicHolderSpace.reflectL) := by rfl

@[simp, grind =] theorem firstOrderMinusInvL_apply (hT : 0 < T) (hβ : β ≤ 1)
    (p : PeriodicHolderSpace T β ℝ) (x : ℝ) :
    firstOrderMinusInvL hT hβ p x =
      (Real.exp T - 1)⁻¹ * ∫ t in (0 : ℝ)..T, Real.exp t * p (x - t) := by
  rw [firstOrderMinusInvL_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    PeriodicC1HolderSpace.reflectL_apply, firstOrderPlusInvL_apply]
  congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [PeriodicHolderSpace.reflectL_apply p (-x + t), show -(-x + t) = x - t by ring]

/-- Operator norm bound `‖firstOrderMinusInvL hT hβ‖ ≤ 7`. -/
theorem norm_firstOrderMinusInvL_le (hT : 0 < T) (hβ : β ≤ 1) :
    ‖firstOrderMinusInvL (T := T) (β := β) hT hβ‖ ≤ 7 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun p ↦ ?_
  rw [firstOrderMinusInvL_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    PeriodicC1HolderSpace.norm_reflectL]
  calc ‖firstOrderPlusInvL hT hβ (PeriodicHolderSpace.reflectL p)‖
      ≤ ‖firstOrderPlusInvL (T := T) (β := β) hT hβ‖ * ‖PeriodicHolderSpace.reflectL p‖ :=
        (firstOrderPlusInvL hT hβ).le_opNorm _
    _ ≤ 7 * ‖p‖ := by
        rw [PeriodicHolderSpace.norm_reflectL]
        exact mul_le_mul_of_nonneg_right (norm_firstOrderPlusInvL_le hT hβ) (norm_nonneg p)

/-- ODE identity for `firstOrderMinusInvL`: `h - h' = p`. -/
theorem toHolder_sub_derivHolder_firstOrderMinusInvL (hT : 0 < T) (hβ : β ≤ 1)
    (p : PeriodicHolderSpace T β ℝ) :
    (firstOrderMinusInvL hT hβ p).toHolder - (firstOrderMinusInvL hT hβ p).derivHolder = p := by
  rw [firstOrderMinusInvL_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    PeriodicC1HolderSpace.toHolder_reflectL, PeriodicC1HolderSpace.derivHolder_reflectL,
    sub_neg_eq_add, add_comm, ← map_add, derivHolder_add_toHolder_firstOrderPlusInvL,
    PeriodicHolderSpace.reflectL_reflectL]

/-- Left-inverse identity for `firstOrderMinusInvL`: `R₋(h - h') = h`. -/
theorem firstOrderMinusInvL_toHolder_sub_derivHolder (hT : 0 < T) (hβ : β ≤ 1)
    (h : PeriodicC1HolderSpace T β ℝ) :
    firstOrderMinusInvL hT hβ (h.toHolder - h.derivHolder) = h := by
  rw [firstOrderMinusInvL_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  set q := PeriodicC1HolderSpace.reflectL h
  have hq : PeriodicHolderSpace.reflectL (h.toHolder - h.derivHolder) =
      q.derivHolder + q.toHolder := by
    simp only [q, PeriodicC1HolderSpace.derivHolder_reflectL,
      PeriodicC1HolderSpace.toHolder_reflectL, map_sub]; abel
  rw [hq, firstOrderPlusInvL_derivHolder_add_toHolder, PeriodicC1HolderSpace.reflectL_reflectL]

private def screenedInvToC1L (hT : 0 < T) (hβ : β ≤ 1) :
    PeriodicHolderSpace T β ℝ →L[ℝ] PeriodicC1HolderSpace T β ℝ :=
  (firstOrderMinusInvL hT hβ).comp (PeriodicC1HolderSpace.toHolderL.comp (firstOrderPlusInvL hT hβ))

private theorem screenedInv_compat (hT : 0 < T) (hβ : β ≤ 1) (g : PeriodicHolderSpace T β ℝ) :
    (screenedInvToC1L hT hβ g).derivHolder =
      (screenedInvToC1L hT hβ g - firstOrderPlusInvL hT hβ g).toHolder := by
  dsimp only [screenedInvToC1L, ContinuousLinearMap.comp_apply]
  rw [PeriodicC1HolderSpace.toHolderL_apply, PeriodicC1HolderSpace.toHolder_sub]
  have hh :=
    toHolder_sub_derivHolder_firstOrderMinusInvL hT hβ (firstOrderPlusInvL hT hβ g).toHolder
  exact (sub_sub_cancel _ _).symm.trans (congrArg (_ - ·) hh)

/-- Explicit continuous linear inverse `screenedPeriodicInvL : C_T^{0,β} →L[ℝ] C_T^{2,β}` of
`-∂_xx + 1`, defined via the factorization `S₀ = R₋ ∘ R₊`. -/
def screenedPeriodicInvL (hT : 0 < T) (hβ : β ≤ 1) :
    PeriodicHolderSpace T β ℝ →L[ℝ] PeriodicC2HolderSpace T β ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ⟨screenedInvToC1L hT hβ g,
        screenedInvToC1L hT hβ g - firstOrderPlusInvL hT hβ g, screenedInv_compat hT hβ g⟩
      map_add' := fun _ _ ↦ PeriodicC2HolderSpace.toC1_injective (by simp [map_add])
      map_smul' := fun _ _ ↦ PeriodicC2HolderSpace.toC1_injective (by simp [map_smul]) }
    (‖screenedInvToC1L (T := T) (β := β) hT hβ‖ +
      ‖PeriodicC1HolderSpace.derivL.comp (screenedInvToC1L hT hβ - firstOrderPlusInvL hT hβ)‖)
    fun g ↦ by
      rw [PeriodicC2HolderSpace.norm_eq_toC1_add, add_mul]
      let u : PeriodicC2HolderSpace T β ℝ := ⟨screenedInvToC1L hT hβ g,
        screenedInvToC1L hT hβ g - firstOrderPlusInvL hT hβ g, screenedInv_compat hT hβ g⟩
      change ‖u.toC1‖ + ‖u.secondDerivHolder‖ ≤ _
      refine add_le_add ((screenedInvToC1L hT hβ).le_opNorm g) ?_
      rw [c2_secondDerivHolder_eq]
      simpa [u] using (PeriodicC1HolderSpace.derivL.comp
        (screenedInvToC1L hT hβ - firstOrderPlusInvL hT hβ)).le_opNorm g

@[simp] theorem screenedPeriodicInvL_toC1 (hT : 0 < T) (hβ : β ≤ 1)
    (g : PeriodicHolderSpace T β ℝ) :
    (screenedPeriodicInvL hT hβ g).toC1 =
      firstOrderMinusInvL hT hβ (firstOrderPlusInvL hT hβ g).toHolder := by
  change screenedInvToC1L hT hβ g = _; simp [screenedInvToC1L]

@[simp] theorem screenedPeriodicInvL_derivC1 (hT : 0 < T) (hβ : β ≤ 1)
    (g : PeriodicHolderSpace T β ℝ) :
    (screenedPeriodicInvL hT hβ g).derivC1 =
      firstOrderMinusInvL hT hβ (firstOrderPlusInvL hT hβ g).toHolder -
        firstOrderPlusInvL hT hβ g := by
  change screenedInvToC1L hT hβ g - firstOrderPlusInvL hT hβ g = _; simp [screenedInvToC1L]

@[simp, grind =] theorem screenedPeriodicInvL_apply (hT : 0 < T) (hβ : β ≤ 1)
    (g : PeriodicHolderSpace T β ℝ) (x : ℝ) :
    screenedPeriodicInvL hT hβ g x =
      firstOrderMinusInvL hT hβ (firstOrderPlusInvL hT hβ g).toHolder x := by
  rw [← PeriodicC2HolderSpace.toC1_apply, screenedPeriodicInvL_toC1]

/-- Right-inverse identity `(-∂_xx + 1) ∘ screenedPeriodicInvL = id`. -/
theorem screenedOp_comp_screenedPeriodicInvL (hT : 0 < T) (hβ : β ≤ 1) :
    (-PeriodicC2HolderSpace.secondDerivL + PeriodicC2HolderSpace.toHolderL :
      PeriodicC2HolderSpace T β ℝ →L[ℝ] PeriodicHolderSpace T β ℝ).comp
      (screenedPeriodicInvL hT hβ) = ContinuousLinearMap.id ℝ _ := by
  ext g x
  simp only [ContinuousLinearMap.comp_apply, add_apply, neg_apply,
    PeriodicC2HolderSpace.secondDerivL_apply, PeriodicC2HolderSpace.toHolderL_apply,
    ContinuousLinearMap.id_apply, PeriodicHolderSpace.add_apply,
    PeriodicHolderSpace.neg_apply, PeriodicC2HolderSpace.toHolder_apply]
  have h2 : (screenedPeriodicInvL hT hβ g).secondDerivHolder =
      (firstOrderMinusInvL hT hβ (firstOrderPlusInvL hT hβ g).toHolder).derivHolder -
        (firstOrderPlusInvL hT hβ g).derivHolder := by
    rw [c2_secondDerivHolder_eq, screenedPeriodicInvL_derivC1,
      PeriodicC1HolderSpace.derivHolder_sub]
  have hpt1 := DFunLike.congr_fun
    (toHolder_sub_derivHolder_firstOrderMinusInvL hT hβ (firstOrderPlusInvL hT hβ g).toHolder) x
  have hpt0 := DFunLike.congr_fun (derivHolder_add_toHolder_firstOrderPlusInvL hT hβ g) x
  have hpt2 := DFunLike.congr_fun h2 x
  simp only [PeriodicHolderSpace.sub_apply, PeriodicHolderSpace.add_apply,
    PeriodicC1HolderSpace.toHolder_apply] at hpt1 hpt0 hpt2
  rw [hpt2, screenedPeriodicInvL_apply]; linarith

/-- Left-inverse identity `screenedPeriodicInvL ∘ (-∂_xx + 1) = id`. -/
theorem screenedPeriodicInvL_comp_screenedOp (hT : 0 < T) (hβ : β ≤ 1) :
    (screenedPeriodicInvL hT hβ).comp
      (-PeriodicC2HolderSpace.secondDerivL + PeriodicC2HolderSpace.toHolderL :
        PeriodicC2HolderSpace T β ℝ →L[ℝ] PeriodicHolderSpace T β ℝ) =
      ContinuousLinearMap.id ℝ _ := by
  ext u x; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  let L₀ : PeriodicC2HolderSpace T β ℝ →L[ℝ] PeriodicHolderSpace T β ℝ :=
    -PeriodicC2HolderSpace.secondDerivL + PeriodicC2HolderSpace.toHolderL
  have heq : L₀ u = (u.toC1 - u.derivC1).derivHolder + (u.toC1 - u.derivC1).toHolder := by
    simp only [L₀, add_apply, neg_apply, PeriodicC2HolderSpace.secondDerivL_apply,
      PeriodicC2HolderSpace.toHolderL_apply, PeriodicC1HolderSpace.derivHolder_sub,
      PeriodicC1HolderSpace.toHolder_sub]
    rw [c2_secondDerivHolder_eq, c2_toHolder_eq, u.toC1_derivHolder_eq]; abel
  have hplus : firstOrderPlusInvL hT hβ (L₀ u) = u.toC1 - u.derivC1 := by
    rw [heq, firstOrderPlusInvL_derivHolder_add_toHolder]
  have hminus : firstOrderMinusInvL hT hβ (u.toC1 - u.derivC1).toHolder = u.toC1 := by
    rw [PeriodicC1HolderSpace.toHolder_sub, ← u.toC1_derivHolder_eq]
    exact firstOrderMinusInvL_toHolder_sub_derivHolder hT hβ u.toC1
  change (screenedPeriodicInvL hT hβ (L₀ u)) x = u x
  rw [screenedPeriodicInvL_apply, hplus, hminus, PeriodicC2HolderSpace.toC1_apply]

/-- Topological linear isomorphism `-∂_xx + 1 : C_T^{2,β}(ℝ, ℝ) ≃L[ℝ] C_T^{0,β}(ℝ, ℝ)` for
`0 < T` and `β ≤ 1`. -/
def screenedPeriodicCLE (hT : 0 < T) (hβ : β ≤ 1) :
    PeriodicC2HolderSpace T β ℝ ≃L[ℝ] PeriodicHolderSpace T β ℝ :=
  ContinuousLinearEquiv.equivOfInverse
    (-PeriodicC2HolderSpace.secondDerivL + PeriodicC2HolderSpace.toHolderL)
    (screenedPeriodicInvL hT hβ)
    (fun u ↦ by simpa [ContinuousLinearMap.comp_apply] using
      DFunLike.congr_fun (screenedPeriodicInvL_comp_screenedOp hT hβ) u)
    (fun g ↦ by simpa [ContinuousLinearMap.comp_apply] using
      DFunLike.congr_fun (screenedOp_comp_screenedPeriodicInvL hT hβ) g)

/-- Defining forward CLM of `screenedPeriodicCLE`. -/
theorem screenedPeriodicCLE_def (hT : 0 < T) (hβ : β ≤ 1) :
    (screenedPeriodicCLE (T := T) (β := β) hT hβ).toContinuousLinearMap =
      -PeriodicC2HolderSpace.secondDerivL + PeriodicC2HolderSpace.toHolderL := by rfl

@[simp, grind =] theorem screenedPeriodicCLE_apply (hT : 0 < T) (hβ : β ≤ 1)
    (u : PeriodicC2HolderSpace T β ℝ) :
    screenedPeriodicCLE hT hβ u = -u.secondDerivHolder + u.toHolder := by simp [screenedPeriodicCLE]

@[simp, grind =] theorem screenedPeriodicCLE_symm_apply (hT : 0 < T) (hβ : β ≤ 1)
    (g : PeriodicHolderSpace T β ℝ) :
    (screenedPeriodicCLE hT hβ).symm g = screenedPeriodicInvL hT hβ g := by rfl

@[simp] theorem screenedPeriodicCLE_symm_toContinuousLinearMap (hT : 0 < T) (hβ : β ≤ 1) :
    (screenedPeriodicCLE (T := T) (β := β) hT hβ).symm.toContinuousLinearMap =
      screenedPeriodicInvL hT hβ := by rfl

/-- Inverse characterization for `screenedPeriodicCLE`: `(1 - ∂_xx)⁻¹ g = u` iff
`-u.secondDerivHolder + u.toHolder = g`. -/
theorem screenedPeriodicCLE_symm_eq_iff (hT : 0 < T) (hβ : β ≤ 1)
    (g : PeriodicHolderSpace T β ℝ) (u : PeriodicC2HolderSpace T β ℝ) :
    (screenedPeriodicCLE hT hβ).symm g = u ↔ -u.secondDerivHolder + u.toHolder = g := by
  rw [(screenedPeriodicCLE hT hβ).symm_apply_eq, screenedPeriodicCLE_apply, eq_comm]
end ScreenedInverse

/-! ### 2. One-Dimensional Periodic Maximum and Minimum Principles -/

section MaximumPrinciple

private theorem exists_isLocalMax_of_periodic {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ}
    (hper : Function.Periodic u T) (hu : Continuous u) :
    ∃ x₀ : ℝ, (∀ x : ℝ, u x ≤ u x₀) ∧ IsLocalMax u x₀ := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT.le⟩ hu.continuousOn
  have hglobal : ∀ x : ℝ, u x ≤ u x₀ := fun x ↦ by
    set k : ℤ := ⌊x / T⌋
    set s : ℝ := x - (k : ℝ) * T
    have hs0 : 0 ≤ s := by linarith [(le_div_iff₀ hT).mp (Int.floor_le (x / T))]
    have hs1 : s ≤ T := by linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one (x / T))]
    have hux : u x = u s := by
      have h := hper.int_mul k s; rwa [show s + (k : ℝ) * T = x by ring] at h
    rw [hux]; exact hx₀ ⟨hs0, hs1⟩
  exact ⟨x₀, hglobal, Filter.Eventually.of_forall hglobal⟩

/-- **1D periodic maximum principle**: if `u` is `T`-periodic (`0 < T`), twice differentiable,
`c > 0` everywhere, and `-u'' + b u' + c u ≤ M c` everywhere, then `u ≤ M` everywhere. -/
theorem periodic_le_of_elliptic_le {T M : ℝ} {u u' u'' b c : ℝ → ℝ}
    (hT : 0 < T) (hper : Function.Periodic u T)
    (hu : ∀ x, HasDerivAt u (u' x) x ∧ HasDerivAt u' (u'' x) x)
    (hc : ∀ x, 0 < c x)
    (hle : ∀ x, -u'' x + b x * u' x + c x * u x ≤ M * c x) (x : ℝ) : u x ≤ M := by
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun y ↦ (hu y).1.continuousAt
  obtain ⟨x₀, hglobal, hmax⟩ := exists_isLocalMax_of_periodic hT hper hu_cont
  have h1 : u' x₀ = 0 := (hu x₀).1.deriv.symm.trans hmax.deriv_eq_zero
  have hderiv_eq : deriv u = u' := funext fun y ↦ (hu y).1.deriv
  have h2 : u'' x₀ ≤ 0 := by
    have hdd := TauCeti.deriv_deriv_nonpos_of_isLocalMax hu_cont.continuousAt hmax
    rwa [hderiv_eq, (hu x₀).2.deriv] at hdd
  have hpt : c x₀ * u x₀ ≤ M * c x₀ := by
    have hstep := hle x₀; rw [h1, mul_zero, add_zero] at hstep; linarith
  exact (hglobal x).trans (by nlinarith [hc x₀])

/-- **1D periodic minimum principle**: if `u` is `T`-periodic (`0 < T`), twice differentiable,
`c > 0` everywhere, and `m c ≤ -u'' + b u' + c u` everywhere, then `m ≤ u` everywhere. -/
theorem periodic_ge_of_elliptic_ge {T m : ℝ} {u u' u'' b c : ℝ → ℝ}
    (hT : 0 < T) (hper : Function.Periodic u T)
    (hu : ∀ x, HasDerivAt u (u' x) x ∧ HasDerivAt u' (u'' x) x)
    (hc : ∀ x, 0 < c x)
    (hge : ∀ x, m * c x ≤ -u'' x + b x * u' x + c x * u x) (x : ℝ) : m ≤ u x := by
  have hneg := periodic_le_of_elliptic_le (T := T) (M := -m) (u := -u) (u' := -u') (u'' := -u'')
    (b := b) (c := c) hT (fun y ↦ by simp [hper y]) (fun y ↦ ⟨(hu y).1.neg, (hu y).2.neg⟩)
    hc (fun y ↦ by simp only [Pi.neg_apply]; linarith [hge y]) x
  simp only [Pi.neg_apply] at hneg; linarith

/-- **1D periodic elliptic uniqueness**: if `u` is `T`-periodic (`0 < T`), twice differentiable,
`c > 0` everywhere, and `-u'' + b u' + c u = 0` everywhere, then `u = 0` everywhere. -/
theorem periodic_eq_zero_of_elliptic_eq_zero {T : ℝ} {u u' u'' b c : ℝ → ℝ}
    (hT : 0 < T) (hper : Function.Periodic u T)
    (hu : ∀ x, HasDerivAt u (u' x) x ∧ HasDerivAt u' (u'' x) x) (hc : ∀ x, 0 < c x)
    (heq : ∀ x, -u'' x + b x * u' x + c x * u x = 0) (x : ℝ) : u x = 0 :=
  le_antisymm
    (periodic_le_of_elliptic_le hT hper hu hc (fun y ↦ by rw [heq y, zero_mul]) x)
    (periodic_ge_of_elliptic_ge hT hper hu hc (fun y ↦ by rw [heq y, zero_mul]) x)

/-- **1D periodic elliptic supremum estimate**: if `0 < T`, `0 < c₀ ≤ c x` everywhere, and
`|-u'' x + b x * u' x + c x * u x| ≤ M` everywhere, then `|u x| ≤ M / c₀` everywhere. -/
theorem periodic_abs_le_of_elliptic_le {T c₀ M : ℝ} {u u' u'' b c : ℝ → ℝ}
    (hT : 0 < T) (hc₀ : 0 < c₀) (hper : Function.Periodic u T)
    (hu : ∀ x, HasDerivAt u (u' x) x ∧ HasDerivAt u' (u'' x) x) (hc : ∀ x, c₀ ≤ c x)
    (hle : ∀ x, |-u'' x + b x * u' x + c x * u x| ≤ M) (x : ℝ) : |u x| ≤ M / c₀ := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hle 0)
  have hcpos : ∀ y, 0 < c y := fun y ↦ hc₀.trans_le (hc y)
  have hupper : u x ≤ M / c₀ := periodic_le_of_elliptic_le hT hper hu hcpos (fun y ↦ by
    have h2 : M ≤ (M / c₀) * c y := by
      calc M = (M / c₀) * c₀ := by field_simp [hc₀.ne']
        _ ≤ (M / c₀) * c y := mul_le_mul_of_nonneg_left (hc y) (div_nonneg hM0 hc₀.le)
    exact (abs_le.mp (hle y)).2.trans h2) x
  have hlower : -(M / c₀) ≤ u x := periodic_ge_of_elliptic_ge hT hper hu hcpos (fun y ↦ by
    have h2 : -(M / c₀) * c y ≤ -M := by
      calc -(M / c₀) * c y ≤ -(M / c₀) * c₀ := by nlinarith [hc y, div_nonneg hM0 hc₀.le]
        _ = -M := by field_simp [hc₀.ne']
    exact h2.trans (abs_le.mp (hle y)).1) x
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- `PeriodicC2HolderSpace` maximum principle: `-u'' + b u' + c u ≤ M c` with `c > 0` implies
`u ≤ M` everywhere. -/
theorem periodicC2_le_of_elliptic_le {T M : ℝ} {β : ℝ≥0}
    (hT : 0 < T) {u : PeriodicC2HolderSpace T β ℝ} {b c : ℝ → ℝ} (hc : ∀ x, 0 < c x)
    (hle : ∀ x, -u.secondDerivHolder x + b x * u.derivHolder x + c x * u x ≤ M * c x)
    (x : ℝ) : u x ≤ M :=
  periodic_le_of_elliptic_le hT u.periodic (fun y ↦ ⟨u.hasDerivAt y, u.hasDerivAt_deriv y⟩)
    hc hle x

/-- `PeriodicC2HolderSpace` minimum principle: `m c ≤ -u'' + b u' + c u` with `c > 0` implies
`m ≤ u` everywhere. -/
theorem periodicC2_ge_of_elliptic_ge {T m : ℝ} {β : ℝ≥0}
    (hT : 0 < T) {u : PeriodicC2HolderSpace T β ℝ} {b c : ℝ → ℝ} (hc : ∀ x, 0 < c x)
    (hge : ∀ x, m * c x ≤ -u.secondDerivHolder x + b x * u.derivHolder x + c x * u x)
    (x : ℝ) : m ≤ u x :=
  periodic_ge_of_elliptic_ge hT u.periodic (fun y ↦ ⟨u.hasDerivAt y, u.hasDerivAt_deriv y⟩)
    hc hge x

/-- `PeriodicC2HolderSpace` elliptic uniqueness: `-u'' + b u' + c u = 0` with `c > 0` implies
`u = 0`. -/
theorem periodicC2_eq_zero_of_elliptic_eq_zero {T : ℝ} {β : ℝ≥0}
    (hT : 0 < T) {u : PeriodicC2HolderSpace T β ℝ} {b c : ℝ → ℝ} (hc : ∀ x, 0 < c x)
    (heq : ∀ x, -u.secondDerivHolder x + b x * u.derivHolder x + c x * u x = 0) : u = 0 :=
  PeriodicC2HolderSpace.ext fun x ↦
    periodic_eq_zero_of_elliptic_eq_zero hT u.periodic
      (fun y ↦ ⟨u.hasDerivAt y, u.hasDerivAt_deriv y⟩) hc heq x

/-- `PeriodicC2HolderSpace` supremum estimate: `c₀ ≤ c x` (`0 < c₀`) and
`|-u'' + b u' + c u| ≤ M` imply `|u x| ≤ M / c₀`. -/
theorem periodicC2_abs_le_of_elliptic_le {T c₀ M : ℝ} {β : ℝ≥0}
    (hT : 0 < T) (hc₀ : 0 < c₀) {u : PeriodicC2HolderSpace T β ℝ} {b c : ℝ → ℝ}
    (hc : ∀ x, c₀ ≤ c x)
    (hle : ∀ x, |-u.secondDerivHolder x + b x * u.derivHolder x + c x * u x| ≤ M)
    (x : ℝ) : |u x| ≤ M / c₀ :=
  periodic_abs_le_of_elliptic_le hT hc₀ u.periodic
    (fun y ↦ ⟨u.hasDerivAt y, u.hasDerivAt_deriv y⟩) hc hle x
end MaximumPrinciple

/-! ### 3. Compact Embeddings up to `β ≤ 1` and Variable-Coefficient Elliptic Isomorphism -/

section CompactEmbeddingsLeOne

private def restrictIcc {T : ℝ} {β : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : PeriodicHolderSpace T β E) : (Set.Icc (0 : ℝ) T) →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : Set.Icc (0 : ℝ) T ↦ u x.1)
    (u.continuous.comp continuous_subtype_val) ‖u.toBoundedContinuousFunction‖ fun x ↦ by
      simpa only [PeriodicHolderSpace.toBoundedContinuousFunction_apply] using
        u.toBoundedContinuousFunction.norm_coe_le_norm x.1

private theorem norm_restrictIcc_eq {T : ℝ} {β : ℝ≥0} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hT : 0 < T) (u : PeriodicHolderSpace T β E) :
    ‖restrictIcc u‖ = ‖u.toBoundedContinuousFunction‖ := by
  refine le_antisymm ((BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x ↦ by
    change ‖u x.1‖ ≤ _; simpa only [PeriodicHolderSpace.toBoundedContinuousFunction_apply] using
      u.toBoundedContinuousFunction.norm_coe_le_norm x.1)
    ((BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun t ↦ ?_)
  set k : ℤ := ⌊t / T⌋
  set s : ℝ := t - (k : ℝ) * T
  have hs0 : 0 ≤ s := by linarith [(le_div_iff₀ hT).mp (Int.floor_le (t / T))]
  have hs1 : s ≤ T := by linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))]
  rw [PeriodicHolderSpace.toBoundedContinuousFunction_apply, show u t = u s from by
    have h := u.periodic.int_mul k s; rwa [show s + (k : ℝ) * T = t by ring] at h]
  exact (restrictIcc u).norm_coe_le_norm ⟨s, hs0, hs1⟩

private theorem totallyBounded_restrictIcc_of_lipschitz {T : ℝ} {β : ℝ≥0} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {S : Set (PeriodicHolderSpace T β E)} (hnorm : ∀ w ∈ S, ‖w‖ ≤ 1)
    (hlip : ∀ w ∈ S, LipschitzWith 1 (w : ℝ → E)) : TotallyBounded (restrictIcc '' S) := by
  have : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  refine (BoundedContinuousFunction.arzela_ascoli (closedBall (0 : E) 1)
    (isCompact_closedBall _ _) (restrictIcc '' S) ?_ ?_).totallyBounded.subset subset_closure
  · rintro _ x ⟨w, hw, rfl⟩; rw [mem_closedBall_zero_iff]
    exact (w.norm_apply_le x.1).trans (hnorm w hw)
  · refine Metric.equicontinuous_of_continuity_modulus (fun t : ℝ ↦ t)
      continuousAt_id.tendsto _ fun x y ↦ ?_
    rintro ⟨_, w, hw, rfl⟩; change dist (w x.1) (w y.1) ≤ dist x.1 y.1
    simpa only [NNReal.coe_one, one_mul] using (hlip w hw).dist_le_mul x.1 y.1

private theorem isCompactOperator_periodicC1_toHolderL_one {T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] (hT : 0 < T) :
    IsCompactOperator (PeriodicC1HolderSpace.toHolderL (T := T) (β := 1) (E := E)) := by
  refine (isCompactOperator_iff_totallyBounded_image_closedBall
    (PeriodicC1HolderSpace.toHolderL (T := T) (β := 1) (E := E) :
      PeriodicC1HolderSpace T 1 E →ₗ[ℝ] PeriodicHolderSpace T 1 E) one_pos).2 ?_
  set B : Set (PeriodicC1HolderSpace T 1 E) := closedBall 0 1
  have hlip₀ : ∀ u ∈ B, LipschitzWith 1 (u.toHolder : ℝ → E) := fun u hu ↦ by
    have hcoe : (u.toHolder : ℝ → E) = u := funext fun s ↦ u.toHolder_apply s
    refine lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hcoe ▸ u.hasDerivAt t).differentiableAt)
      fun t ↦ ?_
    rw [hcoe, u.deriv_eq, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
    have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 hu
    exact (u.derivHolder.norm_apply_le t).trans
      (by rw [PeriodicC1HolderSpace.norm_def] at hu1; linarith [norm_nonneg u.toHolder])
  have hlip₁ : ∀ u ∈ B, LipschitzWith 1 (u.derivHolder : ℝ → E) := fun u hu ↦ by
    have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 hu
    have hd1 : (nnHolderNorm 1 (u.derivHolder : ℝ → E) : ℝ) ≤ 1 := by
      have h2 := u.derivHolder.nnHolderNorm_le
      rw [PeriodicC1HolderSpace.norm_def] at hu1; linarith [norm_nonneg u.toHolder]
    exact (holderWith_one.1 u.derivHolder.holderWith).weaken (NNReal.coe_le_coe.mp hd1)
  have hA₀ := totallyBounded_restrictIcc_of_lipschitz (S := PeriodicC1HolderSpace.toHolder '' B)
    (fun _ ⟨u, hu, hwu⟩ ↦ hwu ▸ by
      have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 hu
      rw [PeriodicC1HolderSpace.norm_def] at hu1; linarith [norm_nonneg u.derivHolder])
    (fun _ ⟨u, hu, hwu⟩ ↦ hwu ▸ hlip₀ u hu)
  have hA₁ := totallyBounded_restrictIcc_of_lipschitz (S := PeriodicC1HolderSpace.derivHolder '' B)
    (fun _ ⟨u, hu, hwu⟩ ↦ hwu ▸ by
      have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 hu
      rw [PeriodicC1HolderSpace.norm_def] at hu1; linarith [norm_nonneg u.toHolder])
    (fun _ ⟨u, hu, hwu⟩ ↦ hwu ▸ hlip₁ u hu)
  rw [Metric.totallyBounded_iff]; intro ε hε
  obtain ⟨t₀, _, ht₀fin, hc₀⟩ := Metric.finite_approx_of_totallyBounded hA₀ (ε / 4) (by linarith)
  obtain ⟨t₁, _, ht₁fin, hc₁⟩ := Metric.finite_approx_of_totallyBounded hA₁ (ε / 4) (by linarith)
  classical
  let P (p : (Set.Icc (0 : ℝ) T →ᵇ E) × (Set.Icc (0 : ℝ) T →ᵇ E)) : Prop :=
    ∃ v ∈ B, restrictIcc v.toHolder ∈ ball p.1 (ε / 4) ∧
      restrictIcc v.derivHolder ∈ ball p.2 (ε / 4)
  let pick p := if h : P p then h.choose else (0 : PeriodicC1HolderSpace T 1 E)
  refine ⟨(PeriodicC1HolderSpace.toHolderL ∘ pick) '' (t₀ ×ˢ t₁),
    (ht₀fin.prod ht₁fin).image _, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨y₀, hy₀t, hy₀⟩ := mem_iUnion₂.1 (hc₀ (mem_image_of_mem _ (mem_image_of_mem _ hu)))
  obtain ⟨y₁, hy₁t, hy₁⟩ := mem_iUnion₂.1 (hc₁ (mem_image_of_mem _ (mem_image_of_mem _ hu)))
  have hex : P (y₀, y₁) := ⟨u, hu, hy₀, hy₁⟩
  set v := pick (y₀, y₁)
  have hv₀ : restrictIcc v.toHolder ∈ ball y₀ (ε / 4) := by simpa [v, pick, hex] using
    hex.choose_spec.2.1
  have hv₁ : restrictIcc v.derivHolder ∈ ball y₁ (ε / 4) := by simpa [v, pick, hex] using
    hex.choose_spec.2.2
  refine mem_iUnion₂.2 ⟨PeriodicC1HolderSpace.toHolderL v, mem_image_of_mem _ ⟨hy₀t, hy₁t⟩, ?_⟩
  have hsup₀ : ‖(u.toHolder - v.toHolder).toBoundedContinuousFunction‖ < ε / 2 := by
    rw [← norm_restrictIcc_eq hT, show restrictIcc (u.toHolder - v.toHolder) =
      restrictIcc u.toHolder - restrictIcc v.toHolder from by ext x; rfl, ← dist_eq_norm]
    exact (dist_triangle_right _ _ y₀).trans_lt (by linarith [mem_ball.1 hy₀, mem_ball.1 hv₀])
  have hsup₁ : ‖(u.derivHolder - v.derivHolder).toBoundedContinuousFunction‖ < ε / 2 := by
    rw [← norm_restrictIcc_eq hT, show restrictIcc (u.derivHolder - v.derivHolder) =
      restrictIcc u.derivHolder - restrictIcc v.derivHolder from by ext x; rfl, ← dist_eq_norm]
    exact (dist_triangle_right _ _ y₁).trans_lt (by linarith [mem_ball.1 hy₁, mem_ball.1 hv₁])
  have hderiv_uv : ∀ t : ℝ, HasDerivAt ((u.toHolder - v.toHolder : PeriodicHolderSpace T 1 E) :
      ℝ → E) ((u.derivHolder - v.derivHolder) t) t := fun t ↦ by
    convert (u.hasDerivAt t).sub (v.hasDerivAt t) using 1 <;> simp [funext_iff]
  have hlip_uv : LipschitzWith ‖(u.derivHolder - v.derivHolder).toBoundedContinuousFunction‖₊
      ((u.toHolder - v.toHolder : PeriodicHolderSpace T 1 E) : ℝ → E) := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hderiv_uv t).differentiableAt) fun t ↦ ?_
    rw [(hderiv_uv t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm,
      ← PeriodicHolderSpace.toBoundedContinuousFunction_apply]
    exact (u.derivHolder - v.derivHolder).toBoundedContinuousFunction.norm_coe_le_norm t
  have hhold_uv :
      (nnHolderNorm 1 ((u.toHolder - v.toHolder : PeriodicHolderSpace T 1 E) : ℝ → E) : ℝ) ≤
      ‖(u.derivHolder - v.derivHolder).toBoundedContinuousFunction‖ := by
    exact_mod_cast (holderWith_one.2 hlip_uv).nnholderNorm_le
  rw [mem_ball, dist_eq_norm, ContinuousLinearMap.coe_coe, ← map_sub,
    PeriodicC1HolderSpace.toHolderL_apply, PeriodicC1HolderSpace.toHolder_sub,
    PeriodicHolderSpace.norm_def]
  exact (add_lt_add_of_lt_of_le hsup₀ hhold_uv).trans (by linarith)

private theorem isCompactOperator_periodicC2_toC1L_of_toHolderL {T : ℝ} {β : ℝ≥0} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hC1 : IsCompactOperator (PeriodicC1HolderSpace.toHolderL (T := T) (β := β) (E := E))) :
    IsCompactOperator (PeriodicC2HolderSpace.toC1L (T := T) (β := β) (E := E)) := by
  refine (isCompactOperator_iff_totallyBounded_image_closedBall
    (PeriodicC2HolderSpace.toC1L (T := T) (β := β) (E := E) :
      PeriodicC2HolderSpace T β E →ₗ[ℝ] PeriodicC1HolderSpace T β E) one_pos).2 ?_
  have hC1' := (isCompactOperator_iff_totallyBounded_image_closedBall
    (PeriodicC1HolderSpace.toHolderL (T := T) (β := β) (E := E) :
      PeriodicC1HolderSpace T β E →ₗ[ℝ] PeriodicHolderSpace T β E) one_pos).1 hC1
  set B : Set (PeriodicC2HolderSpace T β E) := closedBall 0 1
  set S : Set (PeriodicHolderSpace T β E) :=
    PeriodicC1HolderSpace.toHolderL '' closedBall (0 : PeriodicC1HolderSpace T β E) 1
  rw [Metric.totallyBounded_iff] at hC1' ⊢; intro ε hε
  obtain ⟨t, htfin, hcover⟩ := hC1' (ε / 4) (by linarith)
  classical
  let P (p : PeriodicHolderSpace T β E × PeriodicHolderSpace T β E) : Prop :=
    ∃ w ∈ PeriodicC2HolderSpace.toC1L '' B,
      w.toHolder ∈ ball p.1 (ε / 4) ∧ w.derivHolder ∈ ball p.2 (ε / 4)
  let pick (p : PeriodicHolderSpace T β E × PeriodicHolderSpace T β E) :=
    if h : P p then h.choose else (0 : PeriodicC1HolderSpace T β E)
  refine ⟨pick '' (t ×ˢ t), (htfin.prod htfin).image pick, ?_⟩
  rintro w ⟨u, hu, rfl⟩
  have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 hu
  have hw0 : (PeriodicC2HolderSpace.toC1L u).toHolder ∈ S := by
    refine ⟨u.toC1, mem_closedBall_zero_iff.2 ?_, by simp⟩
    rw [PeriodicC2HolderSpace.norm_eq_toC1_add] at hu1; linarith [norm_nonneg u.secondDerivHolder]
  have hw1 : (PeriodicC2HolderSpace.toC1L u).derivHolder ∈ S := by
    refine ⟨u.derivC1, mem_closedBall_zero_iff.2 ?_, by simp [u.toC1_derivHolder_eq]⟩
    rw [PeriodicC2HolderSpace.norm_def] at hu1
    rw [PeriodicC1HolderSpace.norm_def, ← c2_derivHolder_eq, ← c2_secondDerivHolder_eq]
    linarith [norm_nonneg u.toHolder]
  obtain ⟨y₀, hy₀t, hy₀⟩ := mem_iUnion₂.1 (hcover hw0)
  obtain ⟨y₁, hy₁t, hy₁⟩ := mem_iUnion₂.1 (hcover hw1)
  have hex : P (y₀, y₁) := ⟨PeriodicC2HolderSpace.toC1L u, ⟨u, hu, rfl⟩, hy₀, hy₁⟩
  refine mem_iUnion₂.2 ⟨pick (y₀, y₁), mem_image_of_mem pick ⟨hy₀t, hy₁t⟩, ?_⟩
  rw [show pick (y₀, y₁) = hex.choose by simp [pick, hex]]
  have ⟨_, hc0, hc1⟩ := hex.choose_spec
  rw [mem_ball, dist_eq_norm, PeriodicC1HolderSpace.norm_def,
    PeriodicC1HolderSpace.toHolder_sub, PeriodicC1HolderSpace.derivHolder_sub,
    ContinuousLinearMap.coe_coe]
  have d0 : dist (PeriodicC2HolderSpace.toC1L u).toHolder hex.choose.toHolder < ε / 2 :=
    (dist_triangle_right _ _ y₀).trans_lt (by linarith [mem_ball.1 hy₀, mem_ball.1 hc0])
  have d1 : dist (PeriodicC2HolderSpace.toC1L u).derivHolder hex.choose.derivHolder < ε / 2 :=
    (dist_triangle_right _ _ y₁).trans_lt (by linarith [mem_ball.1 hy₁, mem_ball.1 hc1])
  rw [dist_eq_norm] at d0 d1; linarith

/-- Compact embedding `C_T^{1,β}(ℝ, E) ↪ C_T^{0,β}(ℝ, E)` for `0 < T`, `β ≤ 1`, and proper `E`. -/
theorem isCompactOperator_periodicC1_toHolderL {T : ℝ} {β : ℝ≥0} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] (hT : 0 < T) (hβ : β ≤ 1) :
    IsCompactOperator (PeriodicC1HolderSpace.toHolderL (T := T) (β := β) (E := E)) := by
  rcases lt_or_eq_of_le hβ with hlt | rfl
  · exact PeriodicC1HolderSpace.isCompactOperator_toHolderL hT hlt
  · exact isCompactOperator_periodicC1_toHolderL_one hT

/-- Compact embedding `C_T^{2,β}(ℝ, E) ↪ C_T^{1,β}(ℝ, E)` for `0 < T`, `β ≤ 1`, and proper `E`. -/
theorem isCompactOperator_periodicC2_toC1L {T : ℝ} {β : ℝ≥0} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] (hT : 0 < T) (hβ : β ≤ 1) :
    IsCompactOperator (PeriodicC2HolderSpace.toC1L (T := T) (β := β) (E := E)) := by
  rcases lt_or_eq_of_le hβ with hlt | rfl
  · exact PeriodicC2HolderSpace.isCompactOperator_toC1L hT hlt
  · exact isCompactOperator_periodicC2_toC1L_of_toHolderL
      (isCompactOperator_periodicC1_toHolderL_one hT)
end CompactEmbeddingsLeOne

section VariableElliptic
variable {T : ℝ} {β : ℝ≥0}

/-- Variable-coefficient 1D periodic second-order elliptic operator
`u ↦ -u.secondDerivHolder + b * u.toC1.derivHolder + c * u.toHolder` from
`PeriodicC2HolderSpace T β ℝ` to `PeriodicHolderSpace T β ℝ`. -/
def periodicEllipticOpL (b c : PeriodicHolderSpace T β ℝ) :
    PeriodicC2HolderSpace T β ℝ →L[ℝ] PeriodicHolderSpace T β ℝ :=
  -PeriodicC2HolderSpace.secondDerivL +
    (ContinuousLinearMap.mul ℝ (PeriodicHolderSpace T β ℝ) b).comp
      (PeriodicC1HolderSpace.derivL.comp PeriodicC2HolderSpace.toC1L) +
    (ContinuousLinearMap.mul ℝ (PeriodicHolderSpace T β ℝ) c).comp
      PeriodicC2HolderSpace.toHolderL

/-- Defining formula for `periodicEllipticOpL`. -/
theorem periodicEllipticOpL_def (b c : PeriodicHolderSpace T β ℝ) :
    periodicEllipticOpL b c =
      -PeriodicC2HolderSpace.secondDerivL +
        (ContinuousLinearMap.mul ℝ (PeriodicHolderSpace T β ℝ) b).comp
          (PeriodicC1HolderSpace.derivL.comp PeriodicC2HolderSpace.toC1L) +
        (ContinuousLinearMap.mul ℝ (PeriodicHolderSpace T β ℝ) c).comp
          PeriodicC2HolderSpace.toHolderL := by rfl

@[simp, grind =] theorem periodicEllipticOpL_apply (b c : PeriodicHolderSpace T β ℝ)
    (u : PeriodicC2HolderSpace T β ℝ) :
    periodicEllipticOpL b c u =
      -u.secondDerivHolder + b * u.toC1.derivHolder + c * u.toHolder := by
  simp [periodicEllipticOpL_def]

/-- Pointwise evaluation of `periodicEllipticOpL b c u` at `x : ℝ`. -/
theorem periodicEllipticOpL_eval (b c : PeriodicHolderSpace T β ℝ)
    (u : PeriodicC2HolderSpace T β ℝ) (x : ℝ) :
    periodicEllipticOpL b c u x = -u.secondDerivHolder x + b x * u.derivHolder x + c x * u x := by
  rw [periodicEllipticOpL_apply]; simp [u.toC1_derivHolder_eq]

private def periodicEllipticPerturbL (b c : PeriodicHolderSpace T β ℝ) :
    PeriodicC1HolderSpace T β ℝ →L[ℝ] PeriodicHolderSpace T β ℝ :=
  (ContinuousLinearMap.mul ℝ (PeriodicHolderSpace T β ℝ) b).comp PeriodicC1HolderSpace.derivL +
    (ContinuousLinearMap.mul ℝ (PeriodicHolderSpace T β ℝ) (c - 1)).comp
      PeriodicC1HolderSpace.toHolderL

private theorem periodicEllipticOpL_eq_screened_add (b c : PeriodicHolderSpace T β ℝ) :
    periodicEllipticOpL b c =
      (-PeriodicC2HolderSpace.secondDerivL + PeriodicC2HolderSpace.toHolderL) +
        (periodicEllipticPerturbL b c).comp PeriodicC2HolderSpace.toC1L := by
  ext u x
  simp only [periodicEllipticOpL_eval, add_apply, neg_apply, ContinuousLinearMap.comp_apply,
    PeriodicC2HolderSpace.secondDerivL_apply, PeriodicC2HolderSpace.toHolderL_apply,
    PeriodicC2HolderSpace.toC1L_apply, periodicEllipticPerturbL,
    PeriodicC1HolderSpace.derivL_apply, PeriodicC1HolderSpace.toHolderL_apply,
    ContinuousLinearMap.mul_apply', PeriodicHolderSpace.add_apply,
    PeriodicHolderSpace.neg_apply, PeriodicHolderSpace.mul_apply,
    PeriodicHolderSpace.sub_apply, PeriodicHolderSpace.one_apply,
    PeriodicC2HolderSpace.toHolder_apply, PeriodicC1HolderSpace.toHolder_apply,
    PeriodicC2HolderSpace.toC1_apply, u.toC1_derivHolder_eq, PeriodicC2HolderSpace.derivC1_apply]
  ring

private theorem periodicEllipticOpL_comp_screenedPeriodicInvL_eq
    (hT : 0 < T) (hβ : β ≤ 1) (b c : PeriodicHolderSpace T β ℝ) :
    (periodicEllipticOpL b c).comp (screenedPeriodicInvL hT hβ) =
      1 + (periodicEllipticPerturbL b c).comp
        (PeriodicC2HolderSpace.toC1L.comp (screenedPeriodicInvL hT hβ)) := by
  rw [periodicEllipticOpL_eq_screened_add, ContinuousLinearMap.add_comp,
    screenedOp_comp_screenedPeriodicInvL, ContinuousLinearMap.comp_assoc]; rfl

/-- Compactness of `(periodicEllipticOpL b c).comp (screenedPeriodicInvL hT hβ) - 1`
for `0 < T` and `β ≤ 1`. -/
theorem isCompactOperator_periodicEllipticOpL_comp_screenedPeriodicInvL_sub_one
    (hT : 0 < T) (hβ : β ≤ 1) (b c : PeriodicHolderSpace T β ℝ) :
    IsCompactOperator (((periodicEllipticOpL b c).comp (screenedPeriodicInvL hT hβ) - 1 :
      PeriodicHolderSpace T β ℝ →L[ℝ] PeriodicHolderSpace T β ℝ)) := by
  rw [periodicEllipticOpL_comp_screenedPeriodicInvL_eq hT hβ b c, add_sub_cancel_left]
  exact ((isCompactOperator_periodicC2_toC1L hT hβ).comp_clm
    (screenedPeriodicInvL hT hβ)).clm_comp (periodicEllipticPerturbL b c)

/-- Parametrix decomposition `(periodicEllipticOpL b c).comp (screenedPeriodicInvL hT hβ) = 1 + K`
with `K` a compact operator on `PeriodicHolderSpace T β ℝ`. -/
theorem exists_isCompactOperator_periodicEllipticOpL_comp_screenedPeriodicInvL
    (hT : 0 < T) (hβ : β ≤ 1) (b c : PeriodicHolderSpace T β ℝ) :
    ∃ K : PeriodicHolderSpace T β ℝ →L[ℝ] PeriodicHolderSpace T β ℝ, IsCompactOperator K ∧
      (periodicEllipticOpL b c).comp (screenedPeriodicInvL hT hβ) = 1 + K :=
  ⟨(periodicEllipticPerturbL b c).comp
      (PeriodicC2HolderSpace.toC1L.comp (screenedPeriodicInvL hT hβ)),
    ((isCompactOperator_periodicC2_toC1L hT hβ).comp_clm
      (screenedPeriodicInvL hT hβ)).clm_comp (periodicEllipticPerturbL b c),
    periodicEllipticOpL_comp_screenedPeriodicInvL_eq hT hβ b c⟩

/-- `(periodicEllipticOpL b c).comp (screenedPeriodicInvL hT hβ)` is a Fredholm operator. -/
theorem isFredholm_periodicEllipticOpL_comp_screenedPeriodicInvL
    (hT : 0 < T) (hβ : β ≤ 1) (b c : PeriodicHolderSpace T β ℝ) :
    ((periodicEllipticOpL b c).comp (screenedPeriodicInvL hT hβ)).IsFredholm := by
  obtain ⟨K, hK, heq⟩ :=
    exists_isCompactOperator_periodicEllipticOpL_comp_screenedPeriodicInvL hT hβ b c
  rw [heq]; exact TauCeti.isFredholm_one_add hK

/-- `(periodicEllipticOpL b c).comp (screenedPeriodicInvL hT hβ)` has Fredholm index `0`. -/
theorem index_periodicEllipticOpL_comp_screenedPeriodicInvL
    (hT : 0 < T) (hβ : β ≤ 1) (b c : PeriodicHolderSpace T β ℝ) :
    ((periodicEllipticOpL b c).comp (screenedPeriodicInvL hT hβ)).index = 0 := by
  obtain ⟨K, hK, heq⟩ :=
    exists_isCompactOperator_periodicEllipticOpL_comp_screenedPeriodicInvL hT hβ b c
  rw [heq]; exact ContinuousLinearMap.index_one_add_eq_zero hK

/-- Every 1D periodic variable-coefficient operator `periodicEllipticOpL b c` (`0 < T`, `β ≤ 1`)
is Fredholm. -/
theorem isFredholm_periodicEllipticOpL (hT : 0 < T) (hβ : β ≤ 1)
    (b c : PeriodicHolderSpace T β ℝ) : (periodicEllipticOpL b c).IsFredholm := by
  have hfred := isFredholm_periodicEllipticOpL_comp_screenedPeriodicInvL hT hβ b c
  rw [← screenedPeriodicCLE_symm_toContinuousLinearMap hT hβ] at hfred
  have hcomp := hfred.comp_equiv (screenedPeriodicCLE hT hβ)
  have hid : ((periodicEllipticOpL b c).comp
      (screenedPeriodicCLE hT hβ).symm.toContinuousLinearMap).comp
      (screenedPeriodicCLE hT hβ).toContinuousLinearMap = periodicEllipticOpL b c :=
    ContinuousLinearMap.ext fun u ↦
      congrArg (periodicEllipticOpL b c) ((screenedPeriodicCLE hT hβ).symm_apply_apply u)
  rwa [hid] at hcomp

/-- Every 1D periodic variable-coefficient operator `periodicEllipticOpL b c` (`0 < T`, `β ≤ 1`)
has Fredholm index `0`. -/
theorem index_periodicEllipticOpL (hT : 0 < T) (hβ : β ≤ 1)
    (b c : PeriodicHolderSpace T β ℝ) : (periodicEllipticOpL b c).index = 0 := by
  have hidx := index_periodicEllipticOpL_comp_screenedPeriodicInvL hT hβ b c
  rwa [← screenedPeriodicCLE_symm_toContinuousLinearMap hT hβ,
    ContinuousLinearMap.index_comp_equiv] at hidx

/-- Injectivity of `periodicEllipticOpL b c` when `0 < T` and `0 < c x` everywhere. -/
theorem injective_periodicEllipticOpL (hT : 0 < T) {b c : PeriodicHolderSpace T β ℝ}
    (hc : ∀ x, 0 < c x) : Function.Injective (periodicEllipticOpL b c) := by
  refine (injective_iff_map_eq_zero _).mpr fun u hu ↦ ?_
  refine periodicC2_eq_zero_of_elliptic_eq_zero hT (b := b) hc fun x ↦ ?_
  rw [← periodicEllipticOpL_eval b c u x, hu, PeriodicHolderSpace.zero_apply]

/-- Invertibility of `periodicEllipticOpL b c` (`ContinuousLinearMap.IsInvertible`) when
`0 < T`, `β ≤ 1`, and `0 < c x` everywhere. -/
theorem isInvertible_periodicEllipticOpL (hT : 0 < T) (hβ : β ≤ 1)
    {b c : PeriodicHolderSpace T β ℝ} (hc : ∀ x, 0 < c x) :
    (periodicEllipticOpL b c).IsInvertible :=
  (isFredholm_periodicEllipticOpL hT hβ b c).isInvertible_of_injective_of_index_eq_zero
    (injective_periodicEllipticOpL hT hc) (index_periodicEllipticOpL hT hβ b c)

/-- **Variable-coefficient 1D periodic elliptic isomorphism**: for `0 < T`, `β ≤ 1`,
`b c : PeriodicHolderSpace T β ℝ`, and `0 < c₀ ≤ c x` everywhere, `periodicEllipticOpL b c` is a
continuous linear equivalence `PeriodicC2HolderSpace T β ℝ ≃L[ℝ] PeriodicHolderSpace T β ℝ`. -/
def periodicEllipticOpCLE (hT : 0 < T) (hβ : β ≤ 1) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (b c : PeriodicHolderSpace T β ℝ) (hc : ∀ x, c₀ ≤ c x) :
    PeriodicC2HolderSpace T β ℝ ≃L[ℝ] PeriodicHolderSpace T β ℝ :=
  have hinv : (periodicEllipticOpL b c).IsInvertible :=
    isInvertible_periodicEllipticOpL hT hβ fun x ↦ hc₀.trans_le (hc x)
  ContinuousLinearEquiv.equivOfInverse (periodicEllipticOpL b c) (periodicEllipticOpL b c).inverse
    (fun u ↦ hinv.inverse_apply_self u) (fun g ↦ hinv.self_apply_inverse g)

/-- Defining forward CLM of `periodicEllipticOpCLE`. -/
theorem periodicEllipticOpCLE_def (hT : 0 < T) (hβ : β ≤ 1) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (b c : PeriodicHolderSpace T β ℝ) (hc : ∀ x, c₀ ≤ c x) :
    (periodicEllipticOpCLE hT hβ hc₀ b c hc).toContinuousLinearMap = periodicEllipticOpL b c := by
  rfl

@[simp, grind =] theorem periodicEllipticOpCLE_apply (hT : 0 < T) (hβ : β ≤ 1) {c₀ : ℝ}
    (hc₀ : 0 < c₀) (b c : PeriodicHolderSpace T β ℝ) (hc : ∀ x, c₀ ≤ c x)
    (u : PeriodicC2HolderSpace T β ℝ) :
    periodicEllipticOpCLE hT hβ hc₀ b c hc u = periodicEllipticOpL b c u := by rfl

@[simp, grind =] theorem periodicEllipticOpCLE_symm_apply (hT : 0 < T) (hβ : β ≤ 1) {c₀ : ℝ}
    (hc₀ : 0 < c₀) (b c : PeriodicHolderSpace T β ℝ) (hc : ∀ x, c₀ ≤ c x)
    (g : PeriodicHolderSpace T β ℝ) :
    (periodicEllipticOpCLE hT hβ hc₀ b c hc).symm g = (periodicEllipticOpL b c).inverse g := by rfl

@[simp] theorem periodicEllipticOpCLE_symm_toContinuousLinearMap (hT : 0 < T) (hβ : β ≤ 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (b c : PeriodicHolderSpace T β ℝ) (hc : ∀ x, c₀ ≤ c x) :
    (periodicEllipticOpCLE hT hβ hc₀ b c hc).symm.toContinuousLinearMap =
      (periodicEllipticOpL b c).inverse := by rfl

/-- Inverse characterization for `periodicEllipticOpCLE`: `L⁻¹ g = u` iff `L u = g`. -/
theorem periodicEllipticOpCLE_symm_eq_iff (hT : 0 < T) (hβ : β ≤ 1) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (b c : PeriodicHolderSpace T β ℝ) (hc : ∀ x, c₀ ≤ c x) (g : PeriodicHolderSpace T β ℝ)
    (u : PeriodicC2HolderSpace T β ℝ) :
    (periodicEllipticOpCLE hT hβ hc₀ b c hc).symm g = u ↔ periodicEllipticOpL b c u = g := by
  rw [(periodicEllipticOpCLE hT hβ hc₀ b c hc).symm_apply_eq, periodicEllipticOpCLE_apply, eq_comm]

/-- Uniform supremum estimate for `(periodicEllipticOpCLE ...).symm`:
`‖((periodicEllipticOpCLE ...).symm g).toHolder.toBoundedContinuousFunction‖ ≤
‖g.toBoundedContinuousFunction‖ / c₀`. -/
theorem norm_toBoundedContinuousFunction_periodicEllipticOpCLE_symm_le (hT : 0 < T) (hβ : β ≤ 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (b c : PeriodicHolderSpace T β ℝ) (hc : ∀ x, c₀ ≤ c x)
    (g : PeriodicHolderSpace T β ℝ) :
    ‖((periodicEllipticOpCLE hT hβ hc₀ b c hc).symm g).toHolder.toBoundedContinuousFunction‖ ≤
      ‖g.toBoundedContinuousFunction‖ / c₀ := by
  set u := (periodicEllipticOpCLE hT hβ hc₀ b c hc).symm g
  have hu : periodicEllipticOpL b c u = g :=
    (periodicEllipticOpCLE hT hβ hc₀ b c hc).apply_symm_apply g
  refine (BoundedContinuousFunction.norm_le (div_nonneg (norm_nonneg _) hc₀.le)).2 fun x ↦ ?_
  rw [PeriodicHolderSpace.toBoundedContinuousFunction_apply, PeriodicC2HolderSpace.toHolder_apply,
    Real.norm_eq_abs]
  refine periodicC2_abs_le_of_elliptic_le hT hc₀ (b := b) hc (fun y ↦ ?_) x
  rw [← periodicEllipticOpL_eval b c u y, hu,
    ← PeriodicHolderSpace.toBoundedContinuousFunction_apply, ← Real.norm_eq_abs]
  exact g.toBoundedContinuousFunction.norm_coe_le_norm y
end VariableElliptic

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses
/-- Active witness: `(screenedPeriodicCLE Real.two_pi_pos hβ).symm` sends `cos x`
(`cosModeL hβ 1 1`) to `(1 / 2) • cos x` (`(1 / 2 : ℝ) • PeriodicC2HolderSpace.cosModeC2L hβ 1 1`).
-/
theorem screenedPeriodicCLE_symm_cos {β : ℝ≥0} (hβ : β ≤ 1) :
    (screenedPeriodicCLE Real.two_pi_pos hβ).symm (PeriodicHolderSpace.cosModeL hβ 1 1) =
      (1 / 2 : ℝ) • PeriodicC2HolderSpace.cosModeC2L hβ 1 1 := by
  refine (screenedPeriodicCLE_symm_eq_iff Real.two_pi_pos hβ _ _).mpr ?_
  rw [PeriodicC2HolderSpace.secondDerivHolder_smul, ← PeriodicC2HolderSpace.secondDerivL_apply,
    PeriodicC2HolderSpace.secondDerivL_cosModeC2L]
  ext t
  simp only [PeriodicHolderSpace.add_apply, PeriodicHolderSpace.neg_apply,
    PeriodicHolderSpace.smul_apply, PeriodicC2HolderSpace.toHolder_apply,
    PeriodicC2HolderSpace.smul_apply, smul_eq_mul, Nat.cast_one, one_pow, neg_smul,
    PeriodicC2HolderSpace.cosModeC2L_apply, PeriodicHolderSpace.cosModeL_apply]
  ring

/-- Sharpness witness: at `b = 0, c = 0`, `PeriodicC2HolderSpace.const 1 ≠ 0` lies in the kernel
of `periodicEllipticOpL 0 0`, showing strict positivity `0 < c₀` cannot be relaxed to `0 ≤ c₀`. -/
theorem not_injective_periodicEllipticOpL_zero_zero {T : ℝ} {β : ℝ≥0} :
    let u := PeriodicC2HolderSpace.const (T := T) (β := β) (1 : ℝ)
    u ≠ 0 ∧ periodicEllipticOpL (0 : PeriodicHolderSpace T β ℝ) 0 u = 0 ∧
      ¬Function.Injective (periodicEllipticOpL (0 : PeriodicHolderSpace T β ℝ) 0) := by
  intro u
  have hne : u ≠ 0 := fun h ↦ by have h0 := DFunLike.congr_fun h 0; simp [u] at h0
  have h1 : ∀ y, u.derivHolder y = 0 := fun y ↦ by
    rw [← u.deriv_eq, show (u : ℝ → ℝ) = fun _ ↦ (1 : ℝ) from
      funext fun z ↦ PeriodicC2HolderSpace.const_apply 1 z, deriv_const]
  have hop : periodicEllipticOpL (0 : PeriodicHolderSpace T β ℝ) 0 u = 0 := by
    ext x
    have h2 : u.secondDerivHolder x = 0 := by
      rw [← u.deriv_deriv_eq, show (u.derivHolder : ℝ → ℝ) = fun _ ↦ (0 : ℝ) from
        funext h1, deriv_const]
    rw [periodicEllipticOpL_eval]; simp [h1 x, h2]
  exact ⟨hne, hop, fun hinj ↦ hne (hinj (hop.trans (map_zero _).symm))⟩

/-- Sharpness witness for surjectivity: when `0 < T`, at `b = 0, c = 0`, the constant function `1`
does not belong to the range of `periodicEllipticOpL 0 0`, so `periodicEllipticOpL 0 0` is not
surjective. -/
theorem not_surjective_periodicEllipticOpL_zero_zero {T : ℝ} {β : ℝ≥0} (hT : 0 < T) :
    let oneH : PeriodicHolderSpace T β ℝ := PeriodicHolderSpace.const 1
    oneH ∉ Set.range (periodicEllipticOpL (0 : PeriodicHolderSpace T β ℝ) 0) ∧
      ¬Function.Surjective (periodicEllipticOpL (0 : PeriodicHolderSpace T β ℝ) 0) := by
  intro oneH
  have hnot : oneH ∉ Set.range (periodicEllipticOpL (0 : PeriodicHolderSpace T β ℝ) 0) := by
    rintro ⟨u, hu⟩
    have hint : ∫ x in (0 : ℝ)..T, (-u.secondDerivHolder x) = 0 := by
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ u.hasDerivAt_deriv x) (u.secondDerivHolder.continuous.intervalIntegrable _ _)]
      have hper : u.derivHolder T = u.derivHolder 0 := by
        rw [c2_derivHolder_eq]; simpa using u.derivC1.toHolder.apply_add_period 0
      rw [hper, sub_self, neg_zero]
    have heq : ∀ x, (-u.secondDerivHolder x) = 1 := fun x ↦ by
      have hx := DFunLike.congr_fun hu x; rw [periodicEllipticOpL_eval] at hx; simpa [oneH] using hx
    have hT0 : ∫ _ in (0 : ℝ)..T, (1 : ℝ) = 0 := by simpa [heq] using hint
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hT0; linarith
  exact ⟨hnot, fun hsurj ↦ hnot (hsurj oneH)⟩
end Witnesses

end PaperLib.PeriodicElliptic

end
