module

public import PaperLib.Analysis.ODE.VolterraIntegroDiff.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Symmetric Bielecki Contractions, Global Lipschitz Well-Posedness, and Uniqueness for VIDEs

This module develops global existence and uniqueness on arbitrary compact intervals `Icc tmin tmax`
containing the anchor time `t₀` for both nonlinear Volterra integral equations and nonlinear
Volterra integro-differential equations (VIDEs) under Lipschitz hypotheses in a real Banach space
`E`.

The core analytic tool is the **symmetric Bielecki exponentially weighted norm**
$$\|y\|_{\lambda, t_0} := \sup_{t \in [t_{\min}, t_{\max}]} e^{-\lambda |t - t_0|} \|y(t)\|$$
on `C(Icc tmin tmax, E)`. For every `s ∈ uIcc t₀ t`, the triangle-equality identities
`|s - t₀| ≤ |t - t₀|` and `|t - t₀| - |s - t₀| = |t - s|` hold regardless of whether `t ≥ t₀` or
`t ≤ t₀`, so a single contraction argument covers forward intervals `[t₀, t₀ + a]`, backward
intervals `[t₀ - a, t₀]`, and symmetric two-sided intervals `[t₀ - a, t₀ + a]` simultaneously.

## Main definitions

- `PaperLib.MeasureTheory.toSymBielecki`, `PaperLib.MeasureTheory.fromSymBielecki`,
  `PaperLib.MeasureTheory.symBieleckiNorm`: symmetric Bielecki weight conjugation and norm on
  `C(Icc tmin tmax, E)`.

## Main results

- `PaperLib.MeasureTheory.norm_intervalIntegral_le_of_norm_le_mul_exp_abs_sub`: two-sided symmetric
  Bielecki exponential integral bound on `uIcc t₀ t`.
- `PaperLib.MeasureTheory.eqOn_of_isVolterraIntegralSolOn_of_lipschitz`,
  `PaperLib.MeasureTheory.existsUnique_isVolterraIntegralSolOn_Icc_of_lipschitz`,
  `PaperLib.MeasureTheory.existsUnique_isVolterraIntegralSolOn_Icc_symmetric_of_lipschitz`: global
  existence and uniqueness on `Icc tmin tmax` and `Icc (t₀ - a) (t₀ + a)` for nonlinear Volterra
  integral equations.
- `PaperLib.MeasureTheory.eqOn_of_isVolterraIntegroDiffSolOn_of_lipschitz`,
  `PaperLib.MeasureTheory.existsUnique_isVolterraIntegroDiffSolOn_Icc_of_lipschitz`,
  `PaperLib.MeasureTheory.existsUnique_isVolterraIntegroDiffSolOn_Icc_symmetric_of_lipschitz`:
  uniqueness and global existence/uniqueness on `Icc tmin tmax` and `Icc (t₀ - a) (t₀ + a)` for
  nonlinear VIDEs.
- `PaperLib.MeasureTheory.not_lipschitzWith_three_mul_rpow_two_thirds`: sharpness counterexample
  showing that `y ↦ 3 |y|^{2/3}` is continuous on `ℝ` yet fails global Lipschitz continuity.

## References

- G. Gripenberg, S. O. Londen, and O. Staffans, *Volterra Integral and Functional Equations*,
  Cambridge University Press, 1990, DOI `10.1017/cbo9780511662805`.
- P. Linz, *Analytical and Numerical Methods for Volterra Equations*, Society for Industrial and
  Applied Mathematics, 1985, DOI `10.1137/1.9781611970852`.
- I. Gohberg and M. Krein, *Theory and Applications of Volterra Operators in Hilbert Space*,
  Translations of Mathematical Monographs, American Mathematical Society, 2004,
  DOI `10.1090/mmono/024`.
- J. A. Nohel, *Some problems in nonlinear Volterra integral equations*, Bull. Amer. Math. Soc.
  **68** (1962), 323–329, DOI `10.1090/s0002-9904-1962-10790-3`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped NNReal Topology

namespace PaperLib.MeasureTheory

/-! ## Symmetric Bielecki Norm and Exponential Integral Estimate -/

section SymBielecki

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Multiplication by the symmetric decaying Bielecki weight `exp (-lam * |t - t₀|)` on
`C(Icc tmin tmax, E)`. -/
noncomputable def toSymBielecki (lam t₀ : ℝ) {tmin tmax : ℝ} (y : C(Icc tmin tmax, E)) :
    C(Icc tmin tmax, E) where
  toFun t := Real.exp (-lam * |t.1 - t₀|) • y t
  continuous_toFun := by fun_prop

/-- Multiplication by the inverse growing Bielecki weight `exp (lam * |t - t₀|)` on
`C(Icc tmin tmax, E)`. -/
noncomputable def fromSymBielecki (lam t₀ : ℝ) {tmin tmax : ℝ} (w : C(Icc tmin tmax, E)) :
    C(Icc tmin tmax, E) where
  toFun t := Real.exp (lam * |t.1 - t₀|) • w t
  continuous_toFun := by fun_prop

/-- Pointwise evaluation of `PaperLib.MeasureTheory.toSymBielecki`. -/
@[simp, grind =]
theorem toSymBielecki_apply (lam t₀ : ℝ) {tmin tmax : ℝ} (y : C(Icc tmin tmax, E))
    (t : Icc tmin tmax) :
    toSymBielecki lam t₀ y t = Real.exp (-lam * |t.1 - t₀|) • y t := by
  rfl

/-- Pointwise evaluation of `PaperLib.MeasureTheory.fromSymBielecki`. -/
@[simp, grind =]
theorem fromSymBielecki_apply (lam t₀ : ℝ) {tmin tmax : ℝ} (w : C(Icc tmin tmax, E))
    (t : Icc tmin tmax) :
    fromSymBielecki lam t₀ w t = Real.exp (lam * |t.1 - t₀|) • w t := by
  rfl

/-- Inverse cancellation `toSymBielecki ∘ fromSymBielecki = id`. -/
@[simp, grind =]
theorem toSymBielecki_fromSymBielecki (lam t₀ : ℝ) {tmin tmax : ℝ}
    (w : C(Icc tmin tmax, E)) :
    toSymBielecki lam t₀ (fromSymBielecki lam t₀ w) = w := by
  ext t
  simp [smul_smul, ← Real.exp_add]

/-- Inverse cancellation `fromSymBielecki ∘ toSymBielecki = id`. -/
@[simp, grind =]
theorem fromSymBielecki_toSymBielecki (lam t₀ : ℝ) {tmin tmax : ℝ}
    (y : C(Icc tmin tmax, E)) :
    fromSymBielecki lam t₀ (toSymBielecki lam t₀ y) = y := by
  ext t
  simp [smul_smul, ← Real.exp_add]

/-- The **symmetric Bielecki exponentially weighted supremum norm** on `C(Icc tmin tmax, E)`:
`‖y‖_{lam, t₀} = ‖t ↦ exp (-lam * |t - t₀|) • y t‖_∞`. -/
noncomputable def symBieleckiNorm (lam t₀ : ℝ) {tmin tmax : ℝ} (y : C(Icc tmin tmax, E)) : ℝ :=
  ‖toSymBielecki lam t₀ y‖

/-- Definitional equation for `PaperLib.MeasureTheory.symBieleckiNorm`. -/
theorem symBieleckiNorm_def (lam t₀ : ℝ) {tmin tmax : ℝ} (y : C(Icc tmin tmax, E)) :
    symBieleckiNorm lam t₀ y = ‖toSymBielecki lam t₀ y‖ := by
  rfl

@[simp, grind =]
theorem symBieleckiNorm_zero (lam t₀ : ℝ) {tmin tmax : ℝ} :
    symBieleckiNorm lam t₀ (0 : C(Icc tmin tmax, E)) = 0 := by
  have h0 : toSymBielecki lam t₀ (0 : C(Icc tmin tmax, E)) = 0 := by ext t; simp
  simp [symBieleckiNorm_def, h0]

/-- Nonnegativity of the symmetric Bielecki weighted norm `symBieleckiNorm`. -/
theorem symBieleckiNorm_nonneg (lam t₀ : ℝ) {tmin tmax : ℝ} (y : C(Icc tmin tmax, E)) :
    0 ≤ symBieleckiNorm lam t₀ y := by
  rw [symBieleckiNorm_def]
  exact norm_nonneg _

/-- Pointwise weighted norm bound `exp (-lam * |t - t₀|) * ‖y t‖ ≤ symBieleckiNorm lam t₀ y`. -/
theorem exp_neg_mul_norm_le_symBieleckiNorm (lam t₀ : ℝ) {tmin tmax : ℝ}
    (y : C(Icc tmin tmax, E)) (t : Icc tmin tmax) :
    Real.exp (-lam * |t.1 - t₀|) * ‖y t‖ ≤ symBieleckiNorm lam t₀ y := by
  have h := (toSymBielecki lam t₀ y).norm_coe_le_norm t
  simpa [symBieleckiNorm_def, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] using h

/-- Pointwise upper bound `‖y t‖ ≤ exp (lam * |t - t₀|) * symBieleckiNorm lam t₀ y`. -/
theorem norm_le_exp_mul_symBieleckiNorm (lam t₀ : ℝ) {tmin tmax : ℝ}
    (y : C(Icc tmin tmax, E)) (t : Icc tmin tmax) :
    ‖y t‖ ≤ Real.exp (lam * |t.1 - t₀|) * symBieleckiNorm lam t₀ y := by
  have h := mul_le_mul_of_nonneg_left (exp_neg_mul_norm_le_symBieleckiNorm lam t₀ y t)
    (Real.exp_pos (lam * |t.1 - t₀|)).le
  rw [← mul_assoc, ← Real.exp_add, show lam * |t.1 - t₀| + -lam * |t.1 - t₀| = 0 by ring,
    Real.exp_zero, one_mul] at h
  exact h

/-- For nonnegative exponential weight `0 ≤ lam`, `symBieleckiNorm lam t₀ y ≤ ‖y‖`. -/
theorem symBieleckiNorm_le_norm {lam : ℝ} (hlam : 0 ≤ lam) (t₀ : ℝ) {tmin tmax : ℝ}
    (y : C(Icc tmin tmax, E)) :
    symBieleckiNorm lam t₀ y ≤ ‖y‖ := by
  rw [symBieleckiNorm_def, ContinuousMap.norm_le _ (norm_nonneg _)]
  intro t
  rw [toSymBielecki_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hexp : Real.exp (-lam * |t.1 - t₀|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (t.1 - t₀)])
  calc Real.exp (-lam * |t.1 - t₀|) * ‖y t‖
      ≤ 1 * ‖y t‖ := by gcongr
    _ = ‖y t‖ := one_mul _
    _ ≤ ‖y‖ := y.norm_coe_le_norm t

/-- **Two-sided symmetric Bielecki exponential integral estimate**: for `0 < lam`, `0 ≤ C`, and
any interval-integrable `g : ℝ → E` on `t₀..t` satisfying `‖g s‖ ≤ C * exp (lam * |s - t₀|)` on
`uIcc t₀ t`, we have `‖∫ s in t₀..t, g s‖ ≤ (C / lam) * (exp (lam * |t - t₀|) - 1)`. Works
simultaneously for `t ≥ t₀` and `t ≤ t₀`. -/
theorem norm_intervalIntegral_le_of_norm_le_mul_exp_abs_sub {g : ℝ → E} {t₀ t C lam : ℝ}
    (hlam : 0 < lam) (hg : IntervalIntegrable g volume t₀ t)
    (hbound : ∀ s ∈ uIcc t₀ t, ‖g s‖ ≤ C * Real.exp (lam * |s - t₀|)) :
    ‖∫ s in t₀..t, g s‖ ≤ (C / lam) * (Real.exp (lam * |t - t₀|) - 1) := by
  rcases le_total t₀ t with ht | ht
  · have hint_exp : IntervalIntegrable (fun s ↦ C * Real.exp (lam * (s - t₀))) volume t₀ t :=
      (by fun_prop : Continuous fun s ↦ C * Real.exp (lam * (s - t₀))).intervalIntegrable _ _
    have hderiv : ∀ s ∈ uIcc t₀ t,
        HasDerivAt (fun x ↦ (C / lam) * Real.exp (lam * (x - t₀)))
          (C * Real.exp (lam * (s - t₀))) s := fun s _ ↦ by
      have hd := ((((hasDerivAt_id s).sub_const t₀).const_mul lam).exp).const_mul (C / lam)
      have heq : (C / lam) * (Real.exp (lam * (s - t₀)) * (lam * 1)) =
          C * Real.exp (lam * (s - t₀)) := by
        field_simp [hlam.ne']
      exact heq ▸ hd
    have heval : ∫ s in t₀..t, C * Real.exp (lam * (s - t₀)) =
        (C / lam) * (Real.exp (lam * (t - t₀)) - 1) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_exp]
      simp only [sub_self, mul_zero, Real.exp_zero, mul_sub, mul_one]
    calc ‖∫ s in t₀..t, g s‖
        ≤ ∫ s in t₀..t, ‖g s‖ := intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ s in t₀..t, C * Real.exp (lam * (s - t₀)) := by
          refine intervalIntegral.integral_mono_on ht hg.norm hint_exp fun s hs ↦ ?_
          have hsu : s ∈ uIcc t₀ t := uIcc_of_le ht ▸ hs
          simpa only [abs_of_nonneg (sub_nonneg.mpr hs.1)] using hbound s hsu
      _ = (C / lam) * (Real.exp (lam * |t - t₀|) - 1) := by
          rwa [abs_of_nonneg (sub_nonneg.mpr ht)]
  · have hint_exp : IntervalIntegrable (fun s ↦ C * Real.exp (lam * (t₀ - s))) volume t t₀ :=
      (by fun_prop : Continuous fun s ↦ C * Real.exp (lam * (t₀ - s))).intervalIntegrable _ _
    have hderiv : ∀ s ∈ uIcc t t₀,
        HasDerivAt (fun x ↦ -(C / lam) * Real.exp (lam * (t₀ - x)))
          (C * Real.exp (lam * (t₀ - s))) s := fun s _ ↦ by
      have hd := ((((hasDerivAt_const s t₀).sub (hasDerivAt_id s)).const_mul lam).exp).const_mul
        (-(C / lam))
      have heq : -(C / lam) * (Real.exp (lam * (t₀ - s)) * (lam * (0 - 1))) =
          C * Real.exp (lam * (t₀ - s)) := by
        field_simp [hlam.ne']
        ring
      exact heq ▸ hd
    have heval : ∫ s in t..t₀, C * Real.exp (lam * (t₀ - s)) =
        (C / lam) * (Real.exp (lam * (t₀ - t)) - 1) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_exp]
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
      ring
    calc ‖∫ s in t₀..t, g s‖
        = ‖∫ s in t..t₀, g s‖ := by rw [intervalIntegral.integral_symm, norm_neg]
      _ ≤ ∫ s in t..t₀, ‖g s‖ := intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ s in t..t₀, C * Real.exp (lam * (t₀ - s)) := by
          refine intervalIntegral.integral_mono_on ht hg.symm.norm hint_exp fun s hs ↦ ?_
          have hsu : s ∈ uIcc t₀ t := uIcc_comm t₀ t ▸ (uIcc_of_le ht ▸ hs)
          simpa only [abs_sub_comm s t₀, abs_of_nonneg (sub_nonneg.mpr hs.2)] using hbound s hsu
      _ = (C / lam) * (Real.exp (lam * |t - t₀|) - 1) := by
          rwa [abs_sub_comm t t₀, abs_of_nonneg (sub_nonneg.mpr ht)]

/-- Relaxed exponential bound dropping `-1` from
`PaperLib.MeasureTheory.norm_intervalIntegral_le_of_norm_le_mul_exp_abs_sub`. -/
theorem norm_intervalIntegral_le_div_mul_exp_abs_sub {g : ℝ → E} {t₀ t C lam : ℝ}
    (hlam : 0 < lam) (hC : 0 ≤ C) (hg : IntervalIntegrable g volume t₀ t)
    (hbound : ∀ s ∈ uIcc t₀ t, ‖g s‖ ≤ C * Real.exp (lam * |s - t₀|)) :
    ‖∫ s in t₀..t, g s‖ ≤ (C / lam) * Real.exp (lam * |t - t₀|) :=
  (norm_intervalIntegral_le_of_norm_le_mul_exp_abs_sub hlam hg hbound).trans <|
    mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (div_nonneg hC hlam.le)

end SymBielecki

/-! ## Global Existence and Uniqueness for Nonlinear Volterra Integral Equations -/

section VolterraIntegralLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private lemma intervalIntegrable_volterraKernel_of_continuousOn {K : ℝ → ℝ → E → E}
    {t₀ tmin tmax t : ℝ} {y : ℝ → E} (ht₀ : t₀ ∈ Icc tmin tmax) (ht : t ∈ Icc tmin tmax)
    (hK : ContinuousOn (fun p : (ℝ × ℝ) × E ↦ K p.1.1 p.1.2 p.2)
      ((Icc tmin tmax ×ˢ Icc tmin tmax) ×ˢ univ))
    (hy : ContinuousOn y (Icc tmin tmax)) :
    IntervalIntegrable (fun s ↦ K t s (y s)) volume t₀ t := by
  have hsub : uIcc t₀ t ⊆ Icc tmin tmax := uIcc_subset_Icc ht₀ ht
  have hcont : ContinuousOn (fun s ↦ K t s (y s)) (Icc tmin tmax) :=
    hK.comp ((continuousOn_const.prodMk continuousOn_id).prodMk hy) fun s hs ↦
      ⟨⟨ht, hs⟩, mem_univ _⟩
  exact (hcont.mono hsub).intervalIntegrable

/-- **Uniqueness for Lipschitz nonlinear Volterra integral equations on `Icc tmin tmax`** via
the symmetric Bielecki weighted norm (covering forward, backward, and two-sided intervals around
`t₀` simultaneously). -/
theorem eqOn_of_isVolterraIntegralSolOn_of_lipschitz {K : ℝ → ℝ → E → E} {f : ℝ → E}
    {t₀ tmin tmax : ℝ} {L : ℝ≥0} (ht₀ : t₀ ∈ Icc tmin tmax)
    (hK : ContinuousOn (fun p : (ℝ × ℝ) × E ↦ K p.1.1 p.1.2 p.2)
      ((Icc tmin tmax ×ˢ Icc tmin tmax) ×ˢ univ))
    (hK_lip : ∀ t ∈ Icc tmin tmax, ∀ s ∈ uIcc t₀ t, LipschitzWith L (K t s))
    {y₁ y₂ : ℝ → E} (hy₁ : IsVolterraIntegralSolOn K f t₀ (Icc tmin tmax) y₁)
    (hy₂ : IsVolterraIntegralSolOn K f t₀ (Icc tmin tmax) y₂) :
    EqOn y₁ y₂ (Icc tmin tmax) := by
  let lam : ℝ := 2 * (L : ℝ) + 2
  have hlam : 0 < lam := by positivity
  let w : C(Icc tmin tmax, E) :=
    { toFun := fun t ↦ Real.exp (-lam * |t.1 - t₀|) • (y₁ t.1 - y₂ t.1)
      continuous_toFun := by
        have hexp : Continuous (fun t : Icc tmin tmax ↦ Real.exp (-lam * |t.1 - t₀|)) := by fun_prop
        exact hexp.smul ((hy₁.continuousOn.sub hy₂.continuousOn).comp_continuous
          continuous_subtype_val fun t ↦ t.2) }
  have hw_le : ‖w‖ ≤ (1 / 2 : ℝ) * ‖w‖ := by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro t
    have hi₁ := intervalIntegrable_volterraKernel_of_continuousOn ht₀ t.2 hK hy₁.continuousOn
    have hi₂ := intervalIntegrable_volterraKernel_of_continuousOn ht₀ t.2 hK hy₂.continuousOn
    have hdiff : y₁ t.1 - y₂ t.1 = ∫ s in t₀..t.1, (K t.1 s (y₁ s) - K t.1 s (y₂ s)) := by
      rw [hy₁.apply_eq t.2, hy₂.apply_eq t.2, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub hi₁ hi₂]
    have hbound : ∀ s ∈ uIcc t₀ t.1,
        ‖K t.1 s (y₁ s) - K t.1 s (y₂ s)‖ ≤ ((L : ℝ) * ‖w‖) * Real.exp (lam * |s - t₀|) := by
      intro s hs
      have hsI : s ∈ Icc tmin tmax := uIcc_subset_Icc ht₀ t.2 hs
      have hws : ‖y₁ s - y₂ s‖ ≤ Real.exp (lam * |s - t₀|) * ‖w‖ := by
        have hle := w.norm_coe_le_norm ⟨s, hsI⟩
        have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (lam * |s - t₀|)).le
        simpa [w, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc,
          ← Real.exp_add] using hmul
      calc ‖K t.1 s (y₁ s) - K t.1 s (y₂ s)‖
          ≤ (L : ℝ) * ‖y₁ s - y₂ s‖ := (hK_lip t.1 t.2 s hs).norm_sub_le (y₁ s) (y₂ s)
        _ ≤ (L : ℝ) * (Real.exp (lam * |s - t₀|) * ‖w‖) := by gcongr
        _ = ((L : ℝ) * ‖w‖) * Real.exp (lam * |s - t₀|) := by ring
    have hint := norm_intervalIntegral_le_div_mul_exp_abs_sub hlam (by positivity) (hi₁.sub hi₂)
      hbound
    have hratio : (L : ℝ) / lam ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hlam (by norm_num : (0 : ℝ) < 2)]
      linarith
    dsimp only [w]
    rw [ContinuousMap.coe_mk, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hdiff]
    calc Real.exp (-lam * |t.1 - t₀|) * ‖∫ s in t₀..t.1, (K t.1 s (y₁ s) - K t.1 s (y₂ s))‖
        ≤ Real.exp (-lam * |t.1 - t₀|) * (((L : ℝ) * ‖w‖ / lam) * Real.exp (lam * |t.1 - t₀|)) :=
          mul_le_mul_of_nonneg_left hint (Real.exp_pos _).le
      _ = ((L : ℝ) / lam) * ‖w‖ *
            (Real.exp (-lam * |t.1 - t₀|) * Real.exp (lam * |t.1 - t₀|)) := by ring
      _ = ((L : ℝ) / lam) * ‖w‖ := by
          rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ (1 / 2 : ℝ) * ‖w‖ := by gcongr
  have hw0 : ‖w‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  intro t ht
  have hwt : ‖w ⟨t, ht⟩‖ = 0 := le_antisymm (hw0 ▸ w.norm_coe_le_norm ⟨t, ht⟩) (norm_nonneg _)
  dsimp only [w] at hwt
  rw [ContinuousMap.coe_mk, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_eq_zero,
    or_iff_right (Real.exp_pos _).ne', norm_eq_zero, sub_eq_zero] at hwt
  exact hwt

variable [CompleteSpace E]

private noncomputable def volterraIntegralWeightedOp {K : ℝ → ℝ → E → E} {f : ℝ → E}
    {t₀ tmin tmax : ℝ} (ht₀ : t₀ ∈ Icc tmin tmax) (hf : ContinuousOn f (Icc tmin tmax))
    (hK : ContinuousOn (fun p : (ℝ × ℝ) × E ↦ K p.1.1 p.1.2 p.2)
      ((Icc tmin tmax ×ˢ Icc tmin tmax) ×ˢ univ))
    (lam : ℝ) (w : C(Icc tmin tmax, E)) : C(Icc tmin tmax, E) where
  toFun t :=
    let hle : tmin ≤ tmax := ht₀.1.trans ht₀.2
    let y : ℝ → E := fun s ↦ fromSymBielecki lam t₀ w (Set.projIcc tmin tmax hle s)
    Real.exp (-lam * |t.1 - t₀|) • (f t.1 + ∫ s in t₀..t.1, K t.1 s (y s))
  continuous_toFun := by
    have hle : tmin ≤ tmax := ht₀.1.trans ht₀.2
    let y : ℝ → E := fun s ↦ fromSymBielecki lam t₀ w (Set.projIcc tmin tmax hle s)
    have hy_cont : Continuous y := (fromSymBielecki lam t₀ w).continuous.comp continuous_projIcc
    have hint_cont : ContinuousOn (fun τ ↦ ∫ s in t₀..τ, K τ s (y s)) (Icc tmin tmax) :=
      continuousOn_volterraIntegral_Icc ht₀ hK hy_cont.continuousOn fun _ _ ↦ mem_univ _
    have hfull : ContinuousOn
        (fun τ ↦ Real.exp (-lam * |τ - t₀|) • (f τ + ∫ s in t₀..τ, K τ s (y s)))
        (Icc tmin tmax) := by
      refine Continuous.continuousOn ?_ |>.smul (hf.add hint_cont)
      fun_prop
    exact hfull.comp_continuous continuous_subtype_val fun t ↦ t.2

omit [CompleteSpace E] in
private lemma contractingWith_volterraIntegralWeightedOp {K : ℝ → ℝ → E → E} {f : ℝ → E}
    {t₀ tmin tmax : ℝ} {L : ℝ≥0} (ht₀ : t₀ ∈ Icc tmin tmax)
    (hf : ContinuousOn f (Icc tmin tmax))
    (hK : ContinuousOn (fun p : (ℝ × ℝ) × E ↦ K p.1.1 p.1.2 p.2)
      ((Icc tmin tmax ×ˢ Icc tmin tmax) ×ˢ univ))
    (hK_lip : ∀ t ∈ Icc tmin tmax, ∀ s ∈ uIcc t₀ t, LipschitzWith L (K t s)) :
    ContractingWith (1 / 2 : ℝ≥0)
      (volterraIntegralWeightedOp ht₀ hf hK (2 * (L : ℝ) + 2)) := by
  let lam : ℝ := 2 * (L : ℝ) + 2
  have hlam : 0 < lam := by positivity
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
  have hcast : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [hcast, ContinuousMap.dist_le (by positivity)]
  intro t
  have hle : tmin ≤ tmax := ht₀.1.trans ht₀.2
  let y₁ : ℝ → E := fun s ↦ fromSymBielecki lam t₀ w₁ (Set.projIcc tmin tmax hle s)
  let y₂ : ℝ → E := fun s ↦ fromSymBielecki lam t₀ w₂ (Set.projIcc tmin tmax hle s)
  have hy₁ : Continuous y₁ := (fromSymBielecki lam t₀ w₁).continuous.comp continuous_projIcc
  have hy₂ : Continuous y₂ := (fromSymBielecki lam t₀ w₂).continuous.comp continuous_projIcc
  have hi₁ := intervalIntegrable_volterraKernel_of_continuousOn ht₀ t.2 hK hy₁.continuousOn
  have hi₂ := intervalIntegrable_volterraKernel_of_continuousOn ht₀ t.2 hK hy₂.continuousOn
  have hsub : volterraIntegralWeightedOp ht₀ hf hK lam w₁ t -
        volterraIntegralWeightedOp ht₀ hf hK lam w₂ t =
      Real.exp (-lam * |t.1 - t₀|) • ∫ s in t₀..t.1, (K t.1 s (y₁ s) - K t.1 s (y₂ s)) := by
    simp only [volterraIntegralWeightedOp, ContinuousMap.coe_mk]
    rw [← smul_sub, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi₁ hi₂]
  have hbound : ∀ s ∈ uIcc t₀ t.1,
      ‖K t.1 s (y₁ s) - K t.1 s (y₂ s)‖ ≤ ((L : ℝ) * dist w₁ w₂) * Real.exp (lam * |s - t₀|) := by
    intro s hs
    have hsI : s ∈ Icc tmin tmax := uIcc_subset_Icc ht₀ t.2 hs
    have hproj : Set.projIcc tmin tmax hle s = ⟨s, hsI⟩ := Set.projIcc_of_mem hle hsI
    have hys : ‖y₁ s - y₂ s‖ ≤ Real.exp (lam * |s - t₀|) * dist w₁ w₂ := by
      have hdist_s : ‖w₁ ⟨s, hsI⟩ - w₂ ⟨s, hsI⟩‖ ≤ dist w₁ w₂ := by
        rw [← dist_eq_norm]
        exact ContinuousMap.dist_apply_le_dist (⟨s, hsI⟩ : Icc tmin tmax)
      simp only [y₁, y₂, hproj, fromSymBielecki_apply, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left hdist_s (Real.exp_pos _).le
    calc ‖K t.1 s (y₁ s) - K t.1 s (y₂ s)‖
        ≤ (L : ℝ) * ‖y₁ s - y₂ s‖ := (hK_lip t.1 t.2 s hs).norm_sub_le (y₁ s) (y₂ s)
      _ ≤ (L : ℝ) * (Real.exp (lam * |s - t₀|) * dist w₁ w₂) := by gcongr
      _ = ((L : ℝ) * dist w₁ w₂) * Real.exp (lam * |s - t₀|) := by ring
  have hint := norm_intervalIntegral_le_div_mul_exp_abs_sub hlam (by positivity) (hi₁.sub hi₂)
    hbound
  have hratio : (L : ℝ) / lam ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hlam (by norm_num : (0 : ℝ) < 2)]
    linarith
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (-lam * |t.1 - t₀|) * ‖∫ s in t₀..t.1, (K t.1 s (y₁ s) - K t.1 s (y₂ s))‖
      ≤ Real.exp (-lam * |t.1 - t₀|) *
          (((L : ℝ) * dist w₁ w₂ / lam) * Real.exp (lam * |t.1 - t₀|)) :=
        mul_le_mul_of_nonneg_left hint (Real.exp_pos _).le
    _ = ((L : ℝ) / lam) * dist w₁ w₂ *
          (Real.exp (-lam * |t.1 - t₀|) * Real.exp (lam * |t.1 - t₀|)) := by ring
    _ = ((L : ℝ) / lam) * dist w₁ w₂ := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ (1 / 2 : ℝ) * dist w₁ w₂ := by gcongr

/-- **Global existence and uniqueness for Lipschitz nonlinear Volterra integral equations** on
`Icc tmin tmax` (`ht₀ : t₀ ∈ Icc tmin tmax`): given continuous forcing `f` on `Icc tmin tmax`,
jointly continuous kernel `K` on `(Icc tmin tmax ×ˢ Icc tmin tmax) ×ˢ univ`, and uniform
causal Lipschitz bound `∀ t ∈ Icc tmin tmax, ∀ s ∈ uIcc t₀ t, LipschitzWith L (K t s)`, there
exists a continuous solution `y : ℝ → E` of `IsVolterraIntegralSolOn K f t₀ (Icc tmin tmax) y`,
unique on `Icc tmin tmax`. -/
theorem existsUnique_isVolterraIntegralSolOn_Icc_of_lipschitz
    {K : ℝ → ℝ → E → E} {f : ℝ → E} {t₀ tmin tmax : ℝ} {L : ℝ≥0} (ht₀ : t₀ ∈ Icc tmin tmax)
    (hf : ContinuousOn f (Icc tmin tmax))
    (hK : ContinuousOn (fun p : (ℝ × ℝ) × E ↦ K p.1.1 p.1.2 p.2)
      ((Icc tmin tmax ×ˢ Icc tmin tmax) ×ˢ univ))
    (hK_lip : ∀ t ∈ Icc tmin tmax, ∀ s ∈ uIcc t₀ t, LipschitzWith L (K t s)) :
    ∃ y : ℝ → E, Continuous y ∧ IsVolterraIntegralSolOn K f t₀ (Icc tmin tmax) y ∧
      ∀ z : ℝ → E, IsVolterraIntegralSolOn K f t₀ (Icc tmin tmax) z →
        EqOn z y (Icc tmin tmax) := by
  let lam : ℝ := 2 * (L : ℝ) + 2
  have hle : tmin ≤ tmax := ht₀.1.trans ht₀.2
  let _ : Nonempty (Icc tmin tmax) := ⟨⟨t₀, ht₀⟩⟩
  let hcontr := contractingWith_volterraIntegralWeightedOp ht₀ hf hK hK_lip
  let w : C(Icc tmin tmax, E) := ContractingWith.fixedPoint _ hcontr
  let y : ℝ → E := fun s ↦ fromSymBielecki lam t₀ w (Set.projIcc tmin tmax hle s)
  have hy_cont : Continuous y := (fromSymBielecki lam t₀ w).continuous.comp continuous_projIcc
  have hy_sol : IsVolterraIntegralSolOn K f t₀ (Icc tmin tmax) y := by
    rw [isVolterraIntegralSolOn_iff]
    refine ⟨hy_cont.continuousOn, fun t ht ↦ ?_⟩
    have hfix : volterraIntegralWeightedOp ht₀ hf hK lam w ⟨t, ht⟩ = w ⟨t, ht⟩ :=
      DFunLike.congr_fun (ContractingWith.fixedPoint_isFixedPt hcontr) ⟨t, ht⟩
    simp only [volterraIntegralWeightedOp, ContinuousMap.coe_mk] at hfix
    have hyt : y t = Real.exp (lam * |t - t₀|) • w ⟨t, ht⟩ := by
      simp [y, Set.projIcc_of_mem hle ht]
    rw [hyt, ← hfix, smul_smul, ← Real.exp_add, show lam * |t - t₀| + -lam * |t - t₀| = 0 by ring,
      Real.exp_zero, one_smul]
  exact ⟨y, hy_cont, hy_sol, fun z hz ↦
    eqOn_of_isVolterraIntegralSolOn_of_lipschitz ht₀ hK hK_lip hz hy_sol⟩

/-- Symmetric two-sided interval `Icc (t₀ - a) (t₀ + a)` (`0 ≤ a`) specialization of
`PaperLib.MeasureTheory.existsUnique_isVolterraIntegralSolOn_Icc_of_lipschitz`. -/
theorem existsUnique_isVolterraIntegralSolOn_Icc_symmetric_of_lipschitz
    {K : ℝ → ℝ → E → E} {f : ℝ → E} {t₀ a : ℝ} {L : ℝ≥0} (ha : 0 ≤ a)
    (hf : ContinuousOn f (Icc (t₀ - a) (t₀ + a)))
    (hK : ContinuousOn (fun p : (ℝ × ℝ) × E ↦ K p.1.1 p.1.2 p.2)
      ((Icc (t₀ - a) (t₀ + a) ×ˢ Icc (t₀ - a) (t₀ + a)) ×ˢ univ))
    (hK_lip : ∀ t ∈ Icc (t₀ - a) (t₀ + a), ∀ s ∈ uIcc t₀ t, LipschitzWith L (K t s)) :
    ∃ y : ℝ → E, Continuous y ∧ IsVolterraIntegralSolOn K f t₀ (Icc (t₀ - a) (t₀ + a)) y ∧
      ∀ z : ℝ → E, IsVolterraIntegralSolOn K f t₀ (Icc (t₀ - a) (t₀ + a)) z →
        EqOn z y (Icc (t₀ - a) (t₀ + a)) :=
  existsUnique_isVolterraIntegralSolOn_Icc_of_lipschitz ⟨by linarith, by linarith⟩ hf hK hK_lip

end VolterraIntegralLipschitz

/-! ## Uniqueness and Global Existence for Nonlinear VIDEs -/

section VIDELipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma eqOn_Icc_forward_of_isVolterraIntegroDiffSolOn_of_lipschitz
    {f : ℝ → E → E} {K : ℝ → ℝ → E → E} {t₀ tmin tmax : ℝ} {y₀ : E} {L₁ L₂ : ℝ≥0}
    (ht₀ : t₀ ∈ Icc tmin tmax)
    (hK : ContinuousOn (fun p : (ℝ × ℝ) × E ↦ K p.1.1 p.1.2 p.2)
      ((Icc tmin tmax ×ˢ Icc tmin tmax) ×ˢ univ))
    (hf_lip : ∀ t ∈ Icc tmin tmax, LipschitzWith L₁ (f t))
    (hK_lip : ∀ t ∈ Icc tmin tmax, ∀ s ∈ uIcc t₀ t, LipschitzWith L₂ (K t s))
    {y₁ y₂ : ℝ → E} (hy₁ : IsVolterraIntegroDiffSolOn f K t₀ y₀ (Icc tmin tmax) y₁)
    (hy₂ : IsVolterraIntegroDiffSolOn f K t₀ y₀ (Icc tmin tmax) y₂) :
    EqOn y₁ y₂ (Icc t₀ tmax) := by
  by_contra hne
  let w : ℝ → E := fun t ↦ y₁ t - y₂ t
  let A : Set ℝ := {t ∈ Icc t₀ tmax | w t ≠ 0}
  have hA_ne : A.Nonempty := by
    rw [EqOn] at hne
    push Not at hne
    obtain ⟨t, ht, hne_t⟩ := hne
    exact ⟨t, ht, sub_ne_zero.mpr hne_t⟩
  have hA_bdd : BddBelow A := ⟨t₀, fun _ h ↦ h.1.1⟩
  let a : ℝ := sInf A
  have ha_ge : t₀ ≤ a := le_csInf hA_ne fun _ h ↦ h.1.1
  have ha_le : a ≤ tmax := (csInf_le hA_bdd hA_ne.some_mem).trans hA_ne.some_mem.1.2
  have ha_mem : a ∈ Icc t₀ tmax := ⟨ha_ge, ha_le⟩
  have hzero_before : ∀ s ∈ Ico t₀ a, w s = 0 := by
    intro s hs
    by_contra hws
    exact (not_le_of_gt hs.2) (csInf_le hA_bdd ⟨⟨hs.1, hs.2.le.trans ha_le⟩, hws⟩)
  have hwa : w a = 0 := by
    rcases eq_or_lt_of_le ha_ge with h_eq | hlt
    · rw [← h_eq]
      simp [w, hy₁.apply_initial, hy₂.apply_initial]
    · have hw_cont : ContinuousOn w (Icc t₀ tmax) :=
        (hy₁.continuousOn.sub hy₂.continuousOn).mono (Icc_subset_Icc_left ht₀.1)
      have hnhds : Tendsto w (𝓝[Ico t₀ a] a) (𝓝 (w a)) :=
        (hw_cont a ha_mem).mono_left (nhdsWithin_mono _ Ico_subset_Icc_self |>.trans
          (nhdsWithin_mono _ (Icc_subset_Icc_right ha_le)))
      have hnebot : (𝓝[Ico t₀ a] a).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hlt.ne]
        exact ⟨hlt.le, le_rfl⟩
      exact tendsto_nhds_unique hnhds (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall
        fun s hs ↦ (hzero_before s hs).symm))
  have hzero_le : ∀ s ∈ Icc t₀ a, w s = 0 := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact hwa
    · exact hzero_before s ⟨hs.1, hlt⟩
  have ha_lt : a < tmax := by
    refine lt_of_le_of_ne ha_le fun heq ↦ ?_
    obtain ⟨t, ht, hne_t⟩ := hA_ne
    have hta : tmax ≤ t := heq ▸ csInf_le hA_bdd ⟨ht, hne_t⟩
    have ht_eq : t = tmax := le_antisymm ht.2 hta
    exact hne_t (ht_eq ▸ heq ▸ hwa)
  let δ : ℝ := min 1 (1 / (2 * ((L₁ : ℝ) + (L₂ : ℝ) + 1)))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  let b : ℝ := min tmax (a + δ)
  have hab : a < b := lt_min ha_lt (by linarith)
  have hba : b - a ≤ δ := by linarith [min_le_right tmax (a + δ)]
  have hb_le : b ≤ tmax := min_le_left _ _
  have hsub_ab : Icc a b ⊆ Icc tmin tmax := Icc_subset_Icc (ht₀.1.trans ha_ge) hb_le
  obtain ⟨t_nz, ht_nzA, ht_nz_lt⟩ := (csInf_lt_iff hA_bdd hA_ne).mp hab
  have ht_nz_mem : t_nz ∈ Icc a b := ⟨csInf_le hA_bdd ht_nzA, ht_nz_lt.le⟩
  have hw_cont_ab : ContinuousOn (fun s ↦ ‖w s‖) (Icc a b) :=
    (hy₁.continuousOn.sub hy₂.continuousOn).norm.mono hsub_ab
  obtain ⟨t_max, ht_max_mem, ht_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab.le⟩ hw_cont_ab
  let M : ℝ := ‖w t_max‖
  have hM_pos : 0 < M := (norm_pos_iff.mpr ht_nzA.2).trans_le (ht_max ht_nz_mem)
  let w' : ℝ → E := fun s ↦ (f s (y₁ s) - f s (y₂ s)) +
      ((∫ r in t₀..s, K s r (y₁ r)) - (∫ r in t₀..s, K s r (y₂ r)))
  have hw'_deriv : ∀ s ∈ Icc a b, HasDerivWithinAt w (w' s) (Icc a b) s := by
    intro s hs
    have hsI : s ∈ Icc tmin tmax := hsub_ab hs
    have hd1 := (hy₁.hasDerivWithinAt hsI).mono hsub_ab
    have hd2 := (hy₂.hasDerivWithinAt hsI).mono hsub_ab
    refine (hd1.sub hd2).congr_deriv ?_
    dsimp only [w']
    module
  have hw'_bound : ∀ s ∈ Icc a b, ‖w' s‖ ≤ ((L₁ : ℝ) + (L₂ : ℝ) * δ) * M := by
    intro s hs
    have hsI : s ∈ Icc tmin tmax := hsub_ab hs
    have hi₁ := intervalIntegrable_volterraKernel_of_continuousOn ht₀ hsI hK hy₁.continuousOn
    have hi₂ := intervalIntegrable_volterraKernel_of_continuousOn ht₀ hsI hK hy₂.continuousOn
    have haI : a ∈ Icc tmin tmax := hsub_ab ⟨le_rfl, hab.le⟩
    have hK_slice : ∀ (y : ℝ → E), ContinuousOn y (Icc tmin tmax) →
        ContinuousOn (fun r ↦ K s r (y r)) (Icc tmin tmax) := fun y hy ↦
      hK.comp ((continuousOn_const.prodMk continuousOn_id).prodMk hy)
        fun r hr ↦ ⟨⟨hsI, hr⟩, mem_univ _⟩
    have hi_as₁ : IntervalIntegrable (fun r ↦ K s r (y₁ r)) volume a s :=
      ((hK_slice y₁ hy₁.continuousOn).mono (uIcc_subset_Icc haI hsI)).intervalIntegrable
    have hi_as₂ : IntervalIntegrable (fun r ↦ K s r (y₂ r)) volume a s :=
      ((hK_slice y₂ hy₂.continuousOn).mono (uIcc_subset_Icc haI hsI)).intervalIntegrable
    have hi_t₀a₁ : IntervalIntegrable (fun r ↦ K s r (y₁ r)) volume t₀ a :=
      ((hK_slice y₁ hy₁.continuousOn).mono (uIcc_subset_Icc ht₀ haI)).intervalIntegrable
    have hi_t₀a₂ : IntervalIntegrable (fun r ↦ K s r (y₂ r)) volume t₀ a :=
      ((hK_slice y₂ hy₂.continuousOn).mono (uIcc_subset_Icc ht₀ haI)).intervalIntegrable
    have hzero_int : ∫ r in t₀..a, (K s r (y₁ r) - K s r (y₂ r)) = 0 := by
      refine (intervalIntegral.integral_congr fun r hr ↦ ?_).trans intervalIntegral.integral_zero
      have hrI : r ∈ Icc t₀ a := by rwa [uIcc_of_le ha_ge] at hr
      have heq : y₁ r = y₂ r := sub_eq_zero.mp (hzero_le r hrI)
      simp [heq]
    have hint_eq : (∫ r in t₀..s, K s r (y₁ r)) - (∫ r in t₀..s, K s r (y₂ r)) =
        ∫ r in a..s, (K s r (y₁ r) - K s r (y₂ r)) := by
      rw [← intervalIntegral.integral_sub hi₁ hi₂,
        ← intervalIntegral.integral_add_adjacent_intervals (hi_t₀a₁.sub hi_t₀a₂)
          (hi_as₁.sub hi_as₂), hzero_int, zero_add]
    have hK_bd : ‖∫ r in a..s, (K s r (y₁ r) - K s r (y₂ r))‖ ≤ (L₂ : ℝ) * M * δ := by
      calc ‖∫ r in a..s, (K s r (y₁ r) - K s r (y₂ r))‖
          ≤ ((L₂ : ℝ) * M) * |s - a| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ ?_
            have hras : r ∈ Icc a s := Ioc_subset_Icc_self (by rwa [uIoc_of_le hs.1] at hr)
            have hr_ab : r ∈ Icc a b := ⟨hras.1, hras.2.trans hs.2⟩
            have hr_u : r ∈ uIcc t₀ s := by
              rw [uIcc_of_le (ha_ge.trans hs.1)]
              exact ⟨ha_ge.trans hras.1, hras.2⟩
            calc ‖K s r (y₁ r) - K s r (y₂ r)‖
                ≤ (L₂ : ℝ) * ‖w r‖ := (hK_lip s hsI r hr_u).norm_sub_le (y₁ r) (y₂ r)
              _ ≤ (L₂ : ℝ) * M := by gcongr; exact ht_max hr_ab
        _ ≤ (L₂ : ℝ) * M * δ := by
            rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
            gcongr
            linarith [hs.2]
    have hf_bd : ‖f s (y₁ s) - f s (y₂ s)‖ ≤ (L₁ : ℝ) * M := by
      calc ‖f s (y₁ s) - f s (y₂ s)‖
          ≤ (L₁ : ℝ) * ‖w s‖ := (hf_lip s hsI).norm_sub_le (y₁ s) (y₂ s)
        _ ≤ (L₁ : ℝ) * M := by gcongr; exact ht_max hs
    dsimp only [w']
    calc ‖(f s (y₁ s) - f s (y₂ s)) +
            ((∫ r in t₀..s, K s r (y₁ r)) - (∫ r in t₀..s, K s r (y₂ r)))‖
        ≤ ‖f s (y₁ s) - f s (y₂ s)‖ +
            ‖(∫ r in t₀..s, K s r (y₁ r)) - (∫ r in t₀..s, K s r (y₂ r))‖ :=
          norm_add_le _ _
      _ ≤ (L₁ : ℝ) * M + (L₂ : ℝ) * M * δ := by rw [hint_eq]; exact add_le_add hf_bd hK_bd
      _ = ((L₁ : ℝ) + (L₂ : ℝ) * δ) * M := by ring
  have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    hw'_deriv hw'_bound ⟨le_rfl, hab.le⟩ ht_max_mem
  rw [hwa, sub_zero, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht_max_mem.1)] at hmvt
  have hstep : ((L₁ : ℝ) + (L₂ : ℝ) * δ) * δ ≤ 1 / 2 := by
    have hsum_pos : (0 : ℝ) < (L₁ : ℝ) + (L₂ : ℝ) + 1 := by positivity
    have hle_sum : (L₁ : ℝ) + (L₂ : ℝ) * δ ≤ (L₁ : ℝ) + (L₂ : ℝ) + 1 := by
      nlinarith [L₂.coe_nonneg, hδ_le1]
    calc ((L₁ : ℝ) + (L₂ : ℝ) * δ) * δ
        ≤ ((L₁ : ℝ) + (L₂ : ℝ) + 1) * δ := mul_le_mul_of_nonneg_right hle_sum hδ_pos.le
      _ ≤ ((L₁ : ℝ) + (L₂ : ℝ) + 1) * (1 / (2 * ((L₁ : ℝ) + (L₂ : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hsum_pos.le
      _ = 1 / 2 := by field_simp [hsum_pos.ne']
  have hM_le : M ≤ (1 / 2 : ℝ) * M := by
    have hcoef_nn : 0 ≤ ((L₁ : ℝ) + (L₂ : ℝ) * δ) * M :=
      mul_nonneg (add_nonneg L₁.coe_nonneg (mul_nonneg L₂.coe_nonneg hδ_pos.le)) hM_pos.le
    calc M ≤ ((L₁ : ℝ) + (L₂ : ℝ) * δ) * M * (t_max - a) := hmvt
      _ ≤ ((L₁ : ℝ) + (L₂ : ℝ) * δ) * M * δ :=
          mul_le_mul_of_nonneg_left (by linarith [ht_max_mem.2]) hcoef_nn
      _ = (((L₁ : ℝ) + (L₂ : ℝ) * δ) * δ) * M := by ring
      _ ≤ (1 / 2 : ℝ) * M := mul_le_mul_of_nonneg_right hstep hM_pos.le
  linarith

private lemma isVolterraIntegroDiffSolOn_neg_time {f : ℝ → E → E} {K : ℝ → ℝ → E → E}
    {t₀ tmin tmax : ℝ} {y₀ : E} {y : ℝ → E}
    (hy : IsVolterraIntegroDiffSolOn f K t₀ y₀ (Icc tmin tmax) y) :
    IsVolterraIntegroDiffSolOn (fun t x ↦ -f (-t) x) (fun t s x ↦ K (-t) (-s) x)
      (-t₀) y₀ (Icc (-tmax) (-tmin)) (fun t ↦ y (-t)) := by
  have hmaps : MapsTo Neg.neg (Icc (-tmax) (-tmin)) (Icc tmin tmax) :=
    fun _ hs ↦ ⟨le_neg.mp hs.2, neg_le.mp hs.1⟩
  rw [isVolterraIntegroDiffSolOn_iff]
  refine ⟨hy.continuousOn.comp continuousOn_neg hmaps, by simpa using hy.apply_initial, ?_⟩
  intro t ht
  have hd := (hy.hasDerivWithinAt (hmaps ht)).scomp t (hasDerivAt_neg t).hasDerivWithinAt hmaps
  have hint_neg : ∫ r in (-t₀)..t, K (-t) (-r) (y (-r)) =
      -∫ s in t₀..(-t), K (-t) s (y s) := by
    rw [intervalIntegral.integral_comp_neg (f := fun s ↦ K (-t) s (y s)), neg_neg,
      intervalIntegral.integral_symm]
  have hval : (-1 : ℝ) • (f (-t) (y (-t)) + ∫ s in t₀..(-t), K (-t) s (y s)) =
      -f (-t) (y (-t)) + ∫ r in (-t₀)..t, K (-t) (-r) (y (-r)) := by
    rw [hint_neg, neg_one_smul, neg_add]
  simpa only [Function.comp_def, smul_eq_mul, hval] using hd

/-- **Uniqueness for Lipschitz nonlinear Volterra integro-differential equations** on
`Icc tmin tmax` (`ht₀ : t₀ ∈ Icc tmin tmax`): any two solutions on `Icc tmin tmax` with the same
initial value `y₀` at `t₀` coincide on all of `Icc tmin tmax` (both forward and backward in
time). -/
theorem eqOn_of_isVolterraIntegroDiffSolOn_of_lipschitz
    {f : ℝ → E → E} {K : ℝ → ℝ → E → E} {t₀ tmin tmax : ℝ} {y₀ : E} {L₁ L₂ : ℝ≥0}
    (ht₀ : t₀ ∈ Icc tmin tmax)
    (hK : ContinuousOn (fun p : (ℝ × ℝ) × E ↦ K p.1.1 p.1.2 p.2)
      ((Icc tmin tmax ×ˢ Icc tmin tmax) ×ˢ univ))
    (hf_lip : ∀ t ∈ Icc tmin tmax, LipschitzWith L₁ (f t))
    (hK_lip : ∀ t ∈ Icc tmin tmax, ∀ s ∈ Icc tmin tmax, LipschitzWith L₂ (K t s))
    {y₁ y₂ : ℝ → E} (hy₁ : IsVolterraIntegroDiffSolOn f K t₀ y₀ (Icc tmin tmax) y₁)
    (hy₂ : IsVolterraIntegroDiffSolOn f K t₀ y₀ (Icc tmin tmax) y₂) :
    EqOn y₁ y₂ (Icc tmin tmax) := by
  have hfwd := eqOn_Icc_forward_of_isVolterraIntegroDiffSolOn_of_lipschitz ht₀ hK hf_lip
    (fun t ht s hs ↦ hK_lip t ht s (uIcc_subset_Icc ht₀ ht hs)) hy₁ hy₂
  have hK_neg : ContinuousOn (fun p : (ℝ × ℝ) × E ↦ K (-p.1.1) (-p.1.2) p.2)
      ((Icc (-tmax) (-tmin) ×ˢ Icc (-tmax) (-tmin)) ×ˢ univ) := by
    refine hK.comp (by fun_prop : Continuous fun p : (ℝ × ℝ) × E ↦
      ((-p.1.1, -p.1.2), p.2)).continuousOn ?_
    rintro ⟨⟨t, s⟩, x⟩ ⟨⟨ht, hs⟩, _⟩
    exact ⟨⟨⟨le_neg.mp ht.2, neg_le.mp ht.1⟩, ⟨le_neg.mp hs.2, neg_le.mp hs.1⟩⟩, mem_univ _⟩
  have hbwd := eqOn_Icc_forward_of_isVolterraIntegroDiffSolOn_of_lipschitz
    (f := fun t x ↦ -f (-t) x) (K := fun t s x ↦ K (-t) (-s) x)
    (t₀ := -t₀) (tmin := -tmax) (tmax := -tmin) (y₀ := y₀) (L₁ := L₁) (L₂ := L₂)
    ⟨neg_le_neg ht₀.2, neg_le_neg ht₀.1⟩ hK_neg
    (fun t ht ↦ (hf_lip (-t) ⟨le_neg.mp ht.2, neg_le.mp ht.1⟩).neg)
    (fun t ht s hs ↦ by
      have ht' : -t ∈ Icc tmin tmax := ⟨le_neg.mp ht.2, neg_le.mp ht.1⟩
      have hs' : -s ∈ Icc tmin tmax := by
        have hsub := uIcc_subset_Icc ⟨neg_le_neg ht₀.2, neg_le_neg ht₀.1⟩ ht hs
        exact ⟨le_neg.mp hsub.2, neg_le.mp hsub.1⟩
      exact hK_lip (-t) ht' (-s) hs')
    (isVolterraIntegroDiffSolOn_neg_time hy₁) (isVolterraIntegroDiffSolOn_neg_time hy₂)
  intro t ht
  rcases le_total t₀ t with ht₀t | htt₀
  · exact hfwd ⟨ht₀t, ht.2⟩
  · have hmt : -t ∈ Icc (-t₀) (-tmin) := ⟨neg_le_neg htt₀, neg_le_neg ht.1⟩
    simpa only [neg_neg] using hbwd hmt

variable [CompleteSpace E]

private noncomputable def videWeightedOp {f : ℝ → E → E} {K : ℝ → ℝ → E → E}
    {t₀ tmin tmax : ℝ} (ht₀ : t₀ ∈ Icc tmin tmax)
    (hf : ContinuousOn (uncurry f) (Icc tmin tmax ×ˢ univ))
    (hK : ContinuousOn (fun p : (ℝ × ℝ) × E ↦ K p.1.1 p.1.2 p.2)
      ((Icc tmin tmax ×ˢ Icc tmin tmax) ×ˢ univ))
    (y₀ : E) (lam : ℝ) (w : C(Icc tmin tmax, E)) : C(Icc tmin tmax, E) where
  toFun t :=
    let hle : tmin ≤ tmax := ht₀.1.trans ht₀.2
    let y : ℝ → E := fun s ↦ fromSymBielecki lam t₀ w (Set.projIcc tmin tmax hle s)
    Real.exp (-lam * |t.1 - t₀|) •
      (y₀ + ∫ τ in t₀..t.1, (f τ (y τ) + ∫ s in t₀..τ, K τ s (y s)))
  continuous_toFun := by
    have hle : tmin ≤ tmax := ht₀.1.trans ht₀.2
    let y : ℝ → E := fun s ↦ fromSymBielecki lam t₀ w (Set.projIcc tmin tmax hle s)
    have hy_cont : Continuous y := (fromSymBielecki lam t₀ w).continuous.comp continuous_projIcc
    have hrhs := continuousOn_volterraIntegroDiffRHS_Icc ht₀ hf hK hy_cont.continuousOn
      fun _ _ ↦ mem_univ _
    have hprim : ContinuousOn
        (fun t ↦ ∫ τ in t₀..t, (f τ (y τ) + ∫ s in t₀..τ, K τ s (y s))) (Icc tmin tmax) := by
      have hint_ab : IntervalIntegrable
          (fun τ ↦ f τ (y τ) + ∫ s in t₀..τ, K τ s (y s)) volume tmin tmax :=
        hrhs.intervalIntegrable_of_Icc hle
      have h1 := intervalIntegral.continuousOn_primitive_interval'
        (a := t₀) (b₁ := tmin) (b₂ := tmax) hint_ab (by rwa [uIcc_of_le hle])
      rwa [uIcc_of_le hle] at h1
    have hfull : ContinuousOn
        (fun t ↦ Real.exp (-lam * |t - t₀|) •
          (y₀ + ∫ τ in t₀..t, (f τ (y τ) + ∫ s in t₀..τ, K τ s (y s))))
        (Icc tmin tmax) :=
      (show Continuous (fun t : ℝ ↦ Real.exp (-lam * |t - t₀|)) by fun_prop).continuousOn.smul
        (continuousOn_const.add hprim)
    exact hfull.comp_continuous continuous_subtype_val fun t ↦ t.2

omit [CompleteSpace E] in
private lemma contractingWith_videWeightedOp {f : ℝ → E → E} {K : ℝ → ℝ → E → E}
    {t₀ tmin tmax : ℝ} {y₀ : E} {L₁ L₂ : ℝ≥0} (ht₀ : t₀ ∈ Icc tmin tmax)
    (hf : ContinuousOn (uncurry f) (Icc tmin tmax ×ˢ univ))
    (hK : ContinuousOn (fun p : (ℝ × ℝ) × E ↦ K p.1.1 p.1.2 p.2)
      ((Icc tmin tmax ×ˢ Icc tmin tmax) ×ˢ univ))
    (hf_lip : ∀ t ∈ Icc tmin tmax, LipschitzWith L₁ (f t))
    (hK_lip : ∀ t ∈ Icc tmin tmax, ∀ s ∈ Icc tmin tmax, LipschitzWith L₂ (K t s)) :
    ContractingWith (1 / 2 : ℝ≥0)
      (videWeightedOp ht₀ hf hK y₀ (2 * (L₁ : ℝ) + (L₂ : ℝ) + 2)) := by
  let lam : ℝ := 2 * (L₁ : ℝ) + (L₂ : ℝ) + 2
  have hlam : 0 < lam := by positivity
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
  have hcast : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [hcast, ContinuousMap.dist_le (by positivity)]
  intro t
  have hle : tmin ≤ tmax := ht₀.1.trans ht₀.2
  let y₁ : ℝ → E := fun s ↦ fromSymBielecki lam t₀ w₁ (Set.projIcc tmin tmax hle s)
  let y₂ : ℝ → E := fun s ↦ fromSymBielecki lam t₀ w₂ (Set.projIcc tmin tmax hle s)
  have hy₁ : Continuous y₁ := (fromSymBielecki lam t₀ w₁).continuous.comp continuous_projIcc
  have hy₂ : Continuous y₂ := (fromSymBielecki lam t₀ w₂).continuous.comp continuous_projIcc
  let g₁ : ℝ → E := fun τ ↦ f τ (y₁ τ) + ∫ s in t₀..τ, K τ s (y₁ s)
  let g₂ : ℝ → E := fun τ ↦ f τ (y₂ τ) + ∫ s in t₀..τ, K τ s (y₂ s)
  have hg₁_cont : ContinuousOn g₁ (Icc tmin tmax) :=
    continuousOn_volterraIntegroDiffRHS_Icc ht₀ hf hK hy₁.continuousOn fun _ _ ↦ mem_univ _
  have hg₂_cont : ContinuousOn g₂ (Icc tmin tmax) :=
    continuousOn_volterraIntegroDiffRHS_Icc ht₀ hf hK hy₂.continuousOn fun _ _ ↦ mem_univ _
  have hgi₁ : IntervalIntegrable g₁ volume t₀ t.1 :=
    (hg₁_cont.mono (uIcc_subset_Icc ht₀ t.2)).intervalIntegrable
  have hgi₂ : IntervalIntegrable g₂ volume t₀ t.1 :=
    (hg₂_cont.mono (uIcc_subset_Icc ht₀ t.2)).intervalIntegrable
  have hsub : videWeightedOp ht₀ hf hK y₀ lam w₁ t - videWeightedOp ht₀ hf hK y₀ lam w₂ t =
      Real.exp (-lam * |t.1 - t₀|) • ∫ τ in t₀..t.1, (g₁ τ - g₂ τ) := by
    simp only [videWeightedOp, ContinuousMap.coe_mk]
    rw [← smul_sub, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hgi₁ hgi₂]
  have hy_bound : ∀ s ∈ Icc tmin tmax,
      ‖y₁ s - y₂ s‖ ≤ Real.exp (lam * |s - t₀|) * dist w₁ w₂ := fun s hs ↦ by
    have hproj : Set.projIcc tmin tmax hle s = ⟨s, hs⟩ := Set.projIcc_of_mem hle hs
    have hdist_s : ‖w₁ ⟨s, hs⟩ - w₂ ⟨s, hs⟩‖ ≤ dist w₁ w₂ := by
      rw [← dist_eq_norm]
      exact ContinuousMap.dist_apply_le_dist (⟨s, hs⟩ : Icc tmin tmax)
    simp only [y₁, y₂, hproj, fromSymBielecki_apply, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left hdist_s (Real.exp_pos _).le
  have hbound : ∀ τ ∈ uIcc t₀ t.1,
      ‖g₁ τ - g₂ τ‖ ≤ (((L₁ : ℝ) + (L₂ : ℝ) / lam) * dist w₁ w₂) *
        Real.exp (lam * |τ - t₀|) := by
    intro τ hτ
    have hτI : τ ∈ Icc tmin tmax := uIcc_subset_Icc ht₀ t.2 hτ
    have hi₁ := intervalIntegrable_volterraKernel_of_continuousOn ht₀ hτI hK hy₁.continuousOn
    have hi₂ := intervalIntegrable_volterraKernel_of_continuousOn ht₀ hτI hK hy₂.continuousOn
    have hK_bound : ∀ s ∈ uIcc t₀ τ,
        ‖K τ s (y₁ s) - K τ s (y₂ s)‖ ≤ ((L₂ : ℝ) * dist w₁ w₂) * Real.exp (lam * |s - t₀|) := by
      intro s hs
      have hsI : s ∈ Icc tmin tmax := uIcc_subset_Icc ht₀ hτI hs
      calc ‖K τ s (y₁ s) - K τ s (y₂ s)‖
          ≤ (L₂ : ℝ) * ‖y₁ s - y₂ s‖ := (hK_lip τ hτI s hsI).norm_sub_le (y₁ s) (y₂ s)
        _ ≤ (L₂ : ℝ) * (Real.exp (lam * |s - t₀|) * dist w₁ w₂) := by gcongr; exact hy_bound s hsI
        _ = ((L₂ : ℝ) * dist w₁ w₂) * Real.exp (lam * |s - t₀|) := by ring
    have hint_K := norm_intervalIntegral_le_div_mul_exp_abs_sub hlam (by positivity) (hi₁.sub hi₂)
      hK_bound
    have hf_bd : ‖f τ (y₁ τ) - f τ (y₂ τ)‖ ≤
        ((L₁ : ℝ) * dist w₁ w₂) * Real.exp (lam * |τ - t₀|) := by
      calc ‖f τ (y₁ τ) - f τ (y₂ τ)‖
          ≤ (L₁ : ℝ) * ‖y₁ τ - y₂ τ‖ := (hf_lip τ hτI).norm_sub_le (y₁ τ) (y₂ τ)
        _ ≤ (L₁ : ℝ) * (Real.exp (lam * |τ - t₀|) * dist w₁ w₂) := by gcongr; exact hy_bound τ hτI
        _ = ((L₁ : ℝ) * dist w₁ w₂) * Real.exp (lam * |τ - t₀|) := by ring
    have hdiff_g : g₁ τ - g₂ τ =
        (f τ (y₁ τ) - f τ (y₂ τ)) + ∫ s in t₀..τ, (K τ s (y₁ s) - K τ s (y₂ s)) := by
      have hint_sub : (∫ s in t₀..τ, K τ s (y₁ s)) - (∫ s in t₀..τ, K τ s (y₂ s)) =
          ∫ s in t₀..τ, (K τ s (y₁ s) - K τ s (y₂ s)) :=
        (intervalIntegral.integral_sub hi₁ hi₂).symm
      dsimp only [g₁, g₂]
      rw [← hint_sub]
      module
    calc ‖g₁ τ - g₂ τ‖
        ≤ ‖f τ (y₁ τ) - f τ (y₂ τ)‖ +
            ‖∫ s in t₀..τ, (K τ s (y₁ s) - K τ s (y₂ s))‖ := hdiff_g ▸ norm_add_le _ _
      _ ≤ ((L₁ : ℝ) * dist w₁ w₂) * Real.exp (lam * |τ - t₀|) +
            ((L₂ : ℝ) * dist w₁ w₂ / lam) * Real.exp (lam * |τ - t₀|) := add_le_add hf_bd hint_K
      _ = (((L₁ : ℝ) + (L₂ : ℝ) / lam) * dist w₁ w₂) * Real.exp (lam * |τ - t₀|) := by ring
  have hint_g := norm_intervalIntegral_le_div_mul_exp_abs_sub hlam (by positivity) (hgi₁.sub hgi₂)
    hbound
  have hratio : (L₁ : ℝ) / lam + (L₂ : ℝ) / lam ^ 2 ≤ 1 / 2 := by
    have hlam2 : 0 < 2 * lam ^ 2 := by positivity
    rw [← sub_nonneg]
    have hnum : 2 * ((L₁ : ℝ) * lam + (L₂ : ℝ)) ≤ lam ^ 2 := by
      nlinarith [L₁.coe_nonneg, L₂.coe_nonneg]
    have heq : 1 / 2 - ((L₁ : ℝ) / lam + (L₂ : ℝ) / lam ^ 2) =
        (lam ^ 2 - 2 * ((L₁ : ℝ) * lam + (L₂ : ℝ))) / (2 * lam ^ 2) := by
      field_simp [hlam.ne']
    rw [heq]
    exact div_nonneg (sub_nonneg.mpr hnum) hlam2.le
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (-lam * |t.1 - t₀|) * ‖∫ τ in t₀..t.1, (g₁ τ - g₂ τ)‖
      ≤ Real.exp (-lam * |t.1 - t₀|) *
          ((((L₁ : ℝ) + (L₂ : ℝ) / lam) * dist w₁ w₂ / lam) *
            Real.exp (lam * |t.1 - t₀|)) :=
        mul_le_mul_of_nonneg_left hint_g (Real.exp_pos _).le
    _ = ((L₁ : ℝ) / lam + (L₂ : ℝ) / lam ^ 2) * dist w₁ w₂ *
          (Real.exp (-lam * |t.1 - t₀|) * Real.exp (lam * |t.1 - t₀|)) := by
        field_simp [hlam.ne']
    _ = ((L₁ : ℝ) / lam + (L₂ : ℝ) / lam ^ 2) * dist w₁ w₂ := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ (1 / 2 : ℝ) * dist w₁ w₂ := by gcongr

/-- **Global existence and uniqueness for Lipschitz nonlinear Volterra integro-differential
equations** on `Icc tmin tmax` (`ht₀ : t₀ ∈ Icc tmin tmax`): given jointly continuous
`f` and `K` on `Icc tmin tmax ×ˢ univ` and `(Icc tmin tmax ×ˢ Icc tmin tmax) ×ˢ univ` that are
globally Lipschitz in the state variable on `Icc tmin tmax`, there exists a continuous solution
`y : ℝ → E` of `IsVolterraIntegroDiffSolOn f K t₀ y₀ (Icc tmin tmax) y`, unique on
`Icc tmin tmax`. -/
theorem existsUnique_isVolterraIntegroDiffSolOn_Icc_of_lipschitz
    {f : ℝ → E → E} {K : ℝ → ℝ → E → E} {t₀ tmin tmax : ℝ} {y₀ : E} {L₁ L₂ : ℝ≥0}
    (ht₀ : t₀ ∈ Icc tmin tmax)
    (hf : ContinuousOn (uncurry f) (Icc tmin tmax ×ˢ univ))
    (hK : ContinuousOn (fun p : (ℝ × ℝ) × E ↦ K p.1.1 p.1.2 p.2)
      ((Icc tmin tmax ×ˢ Icc tmin tmax) ×ˢ univ))
    (hf_lip : ∀ t ∈ Icc tmin tmax, LipschitzWith L₁ (f t))
    (hK_lip : ∀ t ∈ Icc tmin tmax, ∀ s ∈ Icc tmin tmax, LipschitzWith L₂ (K t s)) :
    ∃ y : ℝ → E, Continuous y ∧ IsVolterraIntegroDiffSolOn f K t₀ y₀ (Icc tmin tmax) y ∧
      ∀ z : ℝ → E, IsVolterraIntegroDiffSolOn f K t₀ y₀ (Icc tmin tmax) z →
        EqOn z y (Icc tmin tmax) := by
  let lam : ℝ := 2 * (L₁ : ℝ) + (L₂ : ℝ) + 2
  have hle : tmin ≤ tmax := ht₀.1.trans ht₀.2
  let _ : Nonempty (Icc tmin tmax) := ⟨⟨t₀, ht₀⟩⟩
  let hcontr := contractingWith_videWeightedOp ht₀ hf hK hf_lip hK_lip (y₀ := y₀)
  let w : C(Icc tmin tmax, E) := ContractingWith.fixedPoint _ hcontr
  let y : ℝ → E := fun s ↦ fromSymBielecki lam t₀ w (Set.projIcc tmin tmax hle s)
  have hy_cont : Continuous y := (fromSymBielecki lam t₀ w).continuous.comp continuous_projIcc
  have hy_int : ∀ t ∈ Icc tmin tmax,
      y t = y₀ + ∫ τ in t₀..t, (f τ (y τ) + ∫ s in t₀..τ, K τ s (y s)) := by
    intro t ht
    have hfix : videWeightedOp ht₀ hf hK y₀ lam w ⟨t, ht⟩ = w ⟨t, ht⟩ :=
      DFunLike.congr_fun (ContractingWith.fixedPoint_isFixedPt hcontr) ⟨t, ht⟩
    simp only [videWeightedOp, ContinuousMap.coe_mk] at hfix
    have hyt : y t = Real.exp (lam * |t - t₀|) • w ⟨t, ht⟩ := by
      simp [y, Set.projIcc_of_mem hle ht]
    rw [hyt, ← hfix, smul_smul, ← Real.exp_add, show lam * |t - t₀| + -lam * |t - t₀| = 0 by ring,
      Real.exp_zero, one_smul]
  have hy_sol : IsVolterraIntegroDiffSolOn f K t₀ y₀ (Icc tmin tmax) y :=
    (isVolterraIntegroDiffSolOn_iff_integral ht₀ hf hK fun _ _ ↦ mem_univ _).mpr
      ⟨hy_cont.continuousOn, hy_int⟩
  exact ⟨y, hy_cont, hy_sol, fun z hz ↦
    eqOn_of_isVolterraIntegroDiffSolOn_of_lipschitz ht₀ hK hf_lip hK_lip hz hy_sol⟩

/-- Symmetric two-sided interval `Icc (t₀ - a) (t₀ + a)` (`0 ≤ a`) specialization of
`PaperLib.MeasureTheory.existsUnique_isVolterraIntegroDiffSolOn_Icc_of_lipschitz`. -/
theorem existsUnique_isVolterraIntegroDiffSolOn_Icc_symmetric_of_lipschitz
    {f : ℝ → E → E} {K : ℝ → ℝ → E → E} {t₀ a : ℝ} {y₀ : E} {L₁ L₂ : ℝ≥0} (ha : 0 ≤ a)
    (hf : ContinuousOn (uncurry f) (Icc (t₀ - a) (t₀ + a) ×ˢ univ))
    (hK : ContinuousOn (fun p : (ℝ × ℝ) × E ↦ K p.1.1 p.1.2 p.2)
      ((Icc (t₀ - a) (t₀ + a) ×ˢ Icc (t₀ - a) (t₀ + a)) ×ˢ univ))
    (hf_lip : ∀ t ∈ Icc (t₀ - a) (t₀ + a), LipschitzWith L₁ (f t))
    (hK_lip : ∀ t ∈ Icc (t₀ - a) (t₀ + a), ∀ s ∈ Icc (t₀ - a) (t₀ + a), LipschitzWith L₂ (K t s)) :
    ∃ y : ℝ → E, Continuous y ∧
      IsVolterraIntegroDiffSolOn f K t₀ y₀ (Icc (t₀ - a) (t₀ + a)) y ∧
      ∀ z : ℝ → E, IsVolterraIntegroDiffSolOn f K t₀ y₀ (Icc (t₀ - a) (t₀ + a)) z →
        EqOn z y (Icc (t₀ - a) (t₀ + a)) :=
  existsUnique_isVolterraIntegroDiffSolOn_Icc_of_lipschitz ⟨by linarith, by linarith⟩
    hf hK hf_lip hK_lip

end VIDELipschitz

/-! ## Positive Uniqueness Witnesses and Non-Lipschitz Counterexamples on `ℝ` -/

section Witnesses

-- Positive witness for Volterra integral equations: `y(t) = Real.exp t` is the unique
-- continuous solution of `y(t) = 1 + ∫ s in 0..t, y(s)` on any `Icc tmin tmax` containing `0`.
example {tmin tmax : ℝ} (h0 : (0 : ℝ) ∈ Icc tmin tmax) :
    IsVolterraIntegralSolOn (fun _ _ y ↦ y) (fun _ ↦ (1 : ℝ)) 0 (Icc tmin tmax) Real.exp ∧
      ∀ z : ℝ → ℝ, IsVolterraIntegralSolOn (fun _ _ y ↦ y) (fun _ ↦ (1 : ℝ)) 0
        (Icc tmin tmax) z → EqOn z Real.exp (Icc tmin tmax) := by
  have hsol : IsVolterraIntegralSolOn (fun _ _ y ↦ y) (fun _ ↦ (1 : ℝ)) 0
      (Icc tmin tmax) Real.exp := by
    rw [isVolterraIntegralSolOn_iff]
    refine ⟨Real.continuous_exp.continuousOn, fun t _ ↦ ?_⟩
    rw [integral_exp, Real.exp_zero]
    ring
  refine ⟨hsol, fun z hz ↦ ?_⟩
  exact eqOn_of_isVolterraIntegralSolOn_of_lipschitz (L := 1) h0
    (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ ↦ p.2).continuousOn
    (fun _ _ _ _ ↦ LipschitzWith.id) hz hsol

-- Positive witness for Volterra integro-differential equations: `y(t) = Real.cos t` is the
-- unique solution of `y'(t) = ∫ s in 0..t, (-y(s))`, `y(0) = 1` on any `Icc tmin tmax`
-- containing `0`.
example {tmin tmax : ℝ} (h0 : (0 : ℝ) ∈ Icc tmin tmax) :
    IsVolterraIntegroDiffSolOn (fun _ _ ↦ (0 : ℝ)) (fun _ _ y ↦ -y) 0 1
        (Icc tmin tmax) Real.cos ∧
      ∀ z : ℝ → ℝ, IsVolterraIntegroDiffSolOn (fun _ _ ↦ (0 : ℝ)) (fun _ _ y ↦ -y) 0 1
        (Icc tmin tmax) z → EqOn z Real.cos (Icc tmin tmax) := by
  have hsol : IsVolterraIntegroDiffSolOn (fun _ _ ↦ (0 : ℝ)) (fun _ _ y ↦ -y) 0 1
      (Icc tmin tmax) Real.cos := by
    rw [isVolterraIntegroDiffSolOn_iff]
    refine ⟨Real.continuous_cos.continuousOn, Real.cos_zero, fun t _ ↦ ?_⟩
    have hint : ∫ s in (0 : ℝ)..t, (-Real.cos s) = -Real.sin t := by
      rw [intervalIntegral.integral_neg, integral_cos, Real.sin_zero, sub_zero]
    rw [zero_add, hint]
    exact (Real.hasDerivAt_cos t).hasDerivWithinAt
  refine ⟨hsol, fun z hz ↦ ?_⟩
  exact eqOn_of_isVolterraIntegroDiffSolOn_of_lipschitz (L₁ := 0) (L₂ := 1) h0
    (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ ↦ -p.2).continuousOn
    (fun _ _ ↦ LipschitzWith.const 0)
    (fun _ _ _ _ ↦ LipschitzWith.id.neg) hz hsol

-- Negative/non-uniqueness witness when Lipschitz fails: the continuous non-Lipschitz field
-- `f(t, y) = 3 * |y| ^ (2 / 3 : ℝ)` with `K = 0` and `y(0) = 0` admits two distinct solutions
-- `y₁(t) = 0` and `y₂(t) = t ^ 3` on `[0, 1]`.
example :
    ∃ y₁ y₂ : ℝ → ℝ,
      IsVolterraIntegroDiffSolOn (fun _ y ↦ 3 * |y| ^ (2 / 3 : ℝ)) (fun _ _ _ ↦ 0)
        0 0 (Icc 0 1) y₁ ∧
      IsVolterraIntegroDiffSolOn (fun _ y ↦ 3 * |y| ^ (2 / 3 : ℝ)) (fun _ _ _ ↦ 0)
        0 0 (Icc 0 1) y₂ ∧
      ¬ EqOn y₁ y₂ (Icc 0 1) := by
  refine ⟨fun _ ↦ 0, fun t ↦ t ^ 3, ?_, ?_, ?_⟩
  · rw [isVolterraIntegroDiffSolOn_iff]
    refine ⟨continuousOn_const, rfl, fun t _ ↦ ?_⟩
    simp [hasDerivWithinAt_const]
  · rw [isVolterraIntegroDiffSolOn_iff]
    refine ⟨(continuous_pow 3).continuousOn, by norm_num, fun t _ ↦ ?_⟩
    have hpow : 3 * |t ^ 3| ^ (2 / 3 : ℝ) + ∫ _ in (0 : ℝ)..t, (0 : ℝ) = 3 * t ^ 2 := by
      rw [intervalIntegral.integral_zero, add_zero, abs_pow, ← Real.rpow_natCast |t| 3,
        ← Real.rpow_mul (abs_nonneg t)]
      norm_num [sq_abs]
    rw [hpow]
    simpa using ((hasDerivAt_pow 3 t).hasDerivWithinAt (s := Icc 0 1))
  · intro heq
    have h1 := heq ⟨zero_le_one, le_rfl⟩
    norm_num at h1

/-- Sharpness counterexample for the non-Lipschitz VIDE `y'(t) = 3 * |y(t)| ^ (2 / 3 : ℝ)`:
the map `y ↦ 3 * |y| ^ (2 / 3 : ℝ)` is continuous on `ℝ` yet fails `LipschitzWith L` for every
`L : ℝ≥0`. -/
theorem not_lipschitzWith_three_mul_rpow_two_thirds (L : ℝ≥0) :
    Continuous (fun y : ℝ ↦ 3 * |y| ^ (2 / 3 : ℝ)) ∧
      ¬ LipschitzWith L (fun y : ℝ ↦ 3 * |y| ^ (2 / 3 : ℝ)) := by
  refine ⟨by fun_prop, fun hlip ↦ ?_⟩
  let δ : ℝ := 1 / ((L : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  let y : ℝ := δ ^ 3
  have hy_pos : 0 < y := pow_pos hδ_pos 3
  have hdist := hlip.dist_le_mul y 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_zero, Real.zero_rpow (by norm_num), mul_zero,
    sub_zero, abs_of_pos (by positivity), abs_of_pos hy_pos] at hdist
  have hrpow : (δ ^ 3) ^ (2 / 3 : ℝ) = δ ^ 2 := by
    rw [← Real.rpow_natCast δ 3, ← Real.rpow_mul hδ_pos.le]
    norm_num
  rw [hrpow] at hdist
  have hcancel : 3 * δ ^ 2 ≤ (L : ℝ) * δ ^ 3 ↔ 3 ≤ (L : ℝ) * δ := by
    have hsq : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
    constructor
    · intro h
      have h1 : 3 * δ ^ 2 ≤ ((L : ℝ) * δ) * δ ^ 2 := by
        linarith [h, show δ ^ 3 = δ * δ ^ 2 by ring]
      exact le_of_mul_le_mul_right h1 hsq
    · intro h
      nlinarith [h, show δ ^ 3 = δ * δ ^ 2 by ring]
  have hbad := hcancel.mp hdist
  have hlt : (L : ℝ) * δ < 1 := by
    dsimp [δ]
    rw [mul_one_div, div_lt_one (by positivity : (0 : ℝ) < (L : ℝ) + 1)]
    linarith
  linarith

end Witnesses

end PaperLib.MeasureTheory

