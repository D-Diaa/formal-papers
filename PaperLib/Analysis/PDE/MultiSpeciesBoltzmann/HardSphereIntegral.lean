module

public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics

/-!
# Hard-Sphere Gaussian-Error-Function Integrals

Exact 1D incomplete quartic and shifted Gaussian-error-function integrals, 2D radial polar
reduction on $\mathbb{R} \times \mathbb{R}$ and $\mathbb{R}^2$, and evaluation, strict
positivity, and small-velocity asymptotics of the 3D hard-sphere momentum-weighted Gaussian
integral $\int_{\mathbb{R}^3} \lVert w \rVert \exp(-\lVert w - \nu \rVert^2 / \gamma) w \, dw$.
All declarations use only standard Lean axioms.

## Main declarations

- 1D Gaussian & `erfc` integrals:
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.erfc_le_exp_neg_sq`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integrable_pow_mul_exp_neg_sq`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integrable_sub_pow_four_mul_exp_neg_sq`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integral_Ioi_sub_pow_four_mul_exp_neg_sq`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integral_Ioi_sqrt_add_mul_exp_neg`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integral_Ioi_sq_mul_exp_neg_sub_sq`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integral_Ioi_linear_mul_exp_neg_sub_sq`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integral_Ioi_mul_exp_mul_erfc`.
- 2D polar reductions:
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integral_prod_radial_sq`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integrable_prod_radial_sq_iff`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integral_euclideanSpace_fin_two_radial_sq`.
- 3D hard-sphere integral, positivity & limit:
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.hardSphereScalarAux`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.hardSphereDragFactor`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.hardSphereDragFactor_of_ne_zero_eq`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integrable_norm_smul_exp_neg_sub_sq_fin_three`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integral_norm_smul_exp_neg_sub_sq_fin_three`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.hardSphereScalarAux_pos`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.hardSphereDragFactor_pos`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.tendsto_hardSphereScalarAux_nhdsWithin_zero`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.tendsto_hardSphereDragFactor_nhds_zero`.
-/

public section

open Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology

namespace PaperLib.Analysis.PDE.MultiSpeciesBoltzmann

/-! ### Section 1: One-Dimensional Gaussian-Error-Function Integrals -/

section OneDimGaussianIntegrals

private lemma tendsto_pow_mul_exp_neg_sub_sq_atTop (n : ℕ) (u : ℝ) :
    Tendsto (fun t : ℝ ↦ t ^ n * Real.exp (-(t - u) ^ 2)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n)
  filter_upwards [eventually_ge_atTop (max (2 * |u| + 1) 1)] with t ht
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
  have h1 : t * u ≤ |u| * t := by rw [mul_comm t u]; gcongr; exact le_abs_self u
  have hmul : 2 * |u| * t ≤ (t - 1) * t :=
    mul_le_mul_of_nonneg_right (by linarith [(le_max_left _ _).trans ht]) (by positivity)
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u]))
    (pow_nonneg (by positivity) _)

private lemma hasDerivAt_exp_neg_sub_sq (z u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-(t - u) ^ 2))
      (-2 * (z - u) * Real.exp (-(z - u) ^ 2)) z := by
  have hs : HasDerivAt (fun t : ℝ ↦ t - u) 1 z := by simpa using (hasDerivAt_id z).sub_const u
  refine ((((hasDerivAt_pow 2 (z - u)).neg).exp).comp z hs).congr_deriv ?_
  simp only [Pi.neg_apply]; ring

private lemma hasDerivAt_erfc_sub (z u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ TauCeti.Real.erfc (t - u))
      (-(2 / Real.sqrt Real.pi * Real.exp (-(z - u) ^ 2))) z := by
  have hs : HasDerivAt (fun t : ℝ ↦ t - u) 1 z := by simpa using (hasDerivAt_id z).sub_const u
  simpa [Function.comp_def] using (TauCeti.Real.hasDerivAt_erfc (z - u)).comp z hs

private lemma integral_Ioi_linear_erfc_ftc (a b c u : ℝ) {f : ℝ → ℝ}
    (hint : IntegrableOn f (Set.Ioi 0))
    (hderiv : ∀ z ∈ Set.Ici (0 : ℝ), HasDerivAt (fun t : ℝ ↦
      (a * t + b) * Real.exp (-(t - u) ^ 2) - c * TauCeti.Real.erfc (t - u)) (f z) z) :
    ∫ z in Set.Ioi (0 : ℝ), f z = -b * Real.exp (-u ^ 2) + c * TauCeti.Real.erfc (-u) := by
  have h1 : Tendsto (fun z : ℝ ↦ (a * z + b) * Real.exp (-(z - u) ^ 2)) atTop (𝓝 0) := by
    rw [show (fun z : ℝ ↦ (a * z + b) * Real.exp (-(z - u) ^ 2)) = fun z : ℝ ↦
        a * (z ^ 1 * Real.exp (-(z - u) ^ 2)) + b * (z ^ 0 * Real.exp (-(z - u) ^ 2)) by
      ext z; simp only [pow_one, pow_zero, one_mul]; ring]
    simpa using ((tendsto_pow_mul_exp_neg_sub_sq_atTop 1 u).const_mul a).add
      ((tendsto_pow_mul_exp_neg_sub_sq_atTop 0 u).const_mul b)
  have h2 : Tendsto (fun z : ℝ ↦ c * TauCeti.Real.erfc (z - u)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using (TauCeti.Real.tendsto_erfc_atTop.comp
      ((tendsto_id.atTop_add (tendsto_const_nhds (x := -u))).congr
        fun z ↦ (sub_eq_add_neg z u).symm)).const_mul c
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint (by simpa using h1.sub h2), zero_sub,
    mul_zero, zero_add, zero_sub, neg_sq]; ring

/-- Gaussian tail bound `TauCeti.Real.erfc x ≤ Real.exp (-x ^ 2)` for every `0 ≤ x`. -/
theorem erfc_le_exp_neg_sq {x : ℝ} (hx : 0 ≤ x) :
    TauCeti.Real.erfc x ≤ Real.exp (-x ^ 2) := by
  have hshift : ∫ t in Set.Ioi x, Real.exp (-t ^ 2) =
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(s + x) ^ 2) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self (fun t ↦ (Set.Ioi x).indicator
        (fun s ↦ Real.exp (-s ^ 2)) t) x]
    congr 1; ext s; by_cases hs : 0 < s <;> simp [Set.indicator, hs, add_comm]
  have hexp : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (b := 1) one_pos).congr (Eventually.of_forall fun _ ↦ by simp)
  have hle : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(s + x) ^ 2) ≤
      Real.sqrt Real.pi / 2 * Real.exp (-x ^ 2) := by
    have h1 : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(s + x) ^ 2) ≤
        ∫ s in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2) * Real.exp (-s ^ 2) :=
      setIntegral_mono_on (hexp.comp_add_right x).integrableOn (hexp.const_mul _).integrableOn
        measurableSet_Ioi fun s hs ↦ by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [le_of_lt hs])
    rwa [integral_const_mul, TauCeti.Real.integral_Ioi_exp_neg_sq 0,
      TauCeti.Real.erfc_zero, mul_one, mul_comm] at h1
  exact le_of_mul_le_mul_left ((TauCeti.Real.integral_Ioi_exp_neg_sq x).symm.le.trans
    (hshift.le.trans hle)) (by positivity : 0 < Real.sqrt Real.pi / 2)

/-- Every monomial-weighted Gaussian `t ↦ t ^ k * Real.exp (-t ^ 2)` is integrable on `ℝ`. -/
theorem integrable_pow_mul_exp_neg_sq (k : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ k * Real.exp (-t ^ 2)) volume := by
  simpa [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos
    (by linarith [Nat.cast_nonneg (α := ℝ) k] : (-1 : ℝ) < (k : ℝ))

private lemma integrable_quad_mul_exp_neg_sub_sq (a b c u : ℝ) :
    Integrable (fun z : ℝ ↦ (a * z ^ 2 + b * z + c) * Real.exp (-(z - u) ^ 2)) volume :=
  ((((integrable_pow_mul_exp_neg_sq 2).const_mul a).comp_sub_right u).add
    (((integrable_pow_mul_exp_neg_sq 1).const_mul (2 * a * u + b)).comp_sub_right u)).add
    (((integrable_pow_mul_exp_neg_sq 0).const_mul (a * u ^ 2 + b * u + c)).comp_sub_right u)
    |>.congr (Eventually.of_forall fun _ ↦ by simp; ring)

/-- The shifted quartic Gaussian `t ↦ (t - α) ^ 4 * Real.exp (-t ^ 2)` is integrable on `ℝ`. -/
theorem integrable_sub_pow_four_mul_exp_neg_sq (α : ℝ) :
    Integrable (fun t : ℝ ↦ (t - α) ^ 4 * Real.exp (-t ^ 2)) volume :=
  ((((integrable_pow_mul_exp_neg_sq 4).sub
      ((integrable_pow_mul_exp_neg_sq 3).const_mul (4 * α))).add
      ((integrable_pow_mul_exp_neg_sq 2).const_mul (6 * α ^ 2))).sub
      ((integrable_pow_mul_exp_neg_sq 1).const_mul (4 * α ^ 3))).add
      ((integrable_pow_mul_exp_neg_sq 0).const_mul (α ^ 4)) |>.congr
    (Eventually.of_forall fun _ ↦ by simp; ring)

/-- Exact 1D incomplete quartic Gaussian integral on `(α, ∞)`. -/
theorem integral_Ioi_sub_pow_four_mul_exp_neg_sq (α : ℝ) :
    ∫ t in Set.Ioi α, (t - α) ^ 4 * Real.exp (-t ^ 2) =
      (1 / 8 : ℝ) * Real.sqrt Real.pi * (3 + 12 * α ^ 2 + 4 * α ^ 4) * TauCeti.Real.erfc α -
        (1 / 4 : ℝ) * α * Real.exp (-α ^ 2) * (5 + 2 * α ^ 2) := by
  let P : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) * t ^ 3 - 2 * α * t ^ 2 + (3 * α ^ 2 + 3 / 4) * t - (2 * α ^ 3 + 2 * α)
  let C : ℝ := (1 / 8 : ℝ) * Real.sqrt Real.pi * (3 + 12 * α ^ 2 + 4 * α ^ 4)
  let F : ℝ → ℝ := fun t ↦ -P t * Real.exp (-t ^ 2) - C * TauCeti.Real.erfc t
  have hderiv : ∀ t ∈ Set.Ici α, HasDerivAt F ((t - α) ^ 4 * Real.exp (-t ^ 2)) t := fun t _ ↦ by
    have hP : HasDerivAt P ((3 / 2 : ℝ) * t ^ 2 - 4 * α * t + (3 * α ^ 2 + 3 / 4)) t :=
      ((((hasDerivAt_pow 3 t).const_mul (1 / 2 : ℝ)).sub
        ((hasDerivAt_pow 2 t).const_mul (2 * α))).add
        ((hasDerivAt_id t).const_mul (3 * α ^ 2 + 3 / 4))).sub
        (hasDerivAt_const t _) |>.congr_deriv (by ring)
    refine ((hP.neg.mul (by simpa using hasDerivAt_exp_neg_sub_sq t 0)).sub
      ((TauCeti.Real.hasDerivAt_erfc t).const_mul C)).congr_deriv ?_
    dsimp [P, C]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']; ring
  have htop : Tendsto F atTop (𝓝 0) := by
    have hpoly : Tendsto (fun t : ℝ ↦ -P t * Real.exp (-t ^ 2)) atTop (𝓝 0) := by
      rw [show (fun t : ℝ ↦ -P t * Real.exp (-t ^ 2)) = fun t : ℝ ↦
          -(1 / 2 : ℝ) * (t ^ 3 * Real.exp (-t ^ 2)) + 2 * α * (t ^ 2 * Real.exp (-t ^ 2)) -
            (3 * α ^ 2 + 3 / 4) * (t ^ 1 * Real.exp (-t ^ 2)) +
            (2 * α ^ 3 + 2 * α) * (t ^ 0 * Real.exp (-t ^ 2)) by ext t; dsimp [P]; ring]
      simpa using ((((tendsto_pow_mul_exp_neg_sub_sq_atTop 3 0).const_mul (-(1 / 2 : ℝ))).add
        ((tendsto_pow_mul_exp_neg_sub_sq_atTop 2 0).const_mul (2 * α))).sub
        ((tendsto_pow_mul_exp_neg_sub_sq_atTop 1 0).const_mul (3 * α ^ 2 + 3 / 4))).add
        ((tendsto_pow_mul_exp_neg_sub_sq_atTop 0 0).const_mul (2 * α ^ 3 + 2 * α))
    simpa [F] using hpoly.sub (TauCeti.Real.tendsto_erfc_atTop.const_mul C)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrable_sub_pow_four_mul_exp_neg_sq α).integrableOn htop]; dsimp [F, P, C]; ring

/-- Exact 1D shifted square-root exponential integral on `(0, ∞)`. -/
theorem integral_Ioi_sqrt_add_mul_exp_neg (z : ℝ) :
    ∫ s in Set.Ioi (0 : ℝ), Real.sqrt (z ^ 2 + s) * Real.exp (-s) =
      |z| + Real.sqrt Real.pi / 2 * Real.exp (z ^ 2) * TauCeti.Real.erfc |z| := by
  let c : ℝ := Real.sqrt Real.pi / 2 * Real.exp (z ^ 2)
  let F : ℝ → ℝ := fun s ↦
    -Real.sqrt (z ^ 2 + s) * Real.exp (-s) - c * TauCeti.Real.erfc (Real.sqrt (z ^ 2 + s))
  have hsqrt_le : ∀ s : ℝ, 0 ≤ s → Real.sqrt (z ^ 2 + s) ≤ |z| + 1 + s := fun s hs ↦ by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [sq_abs z, abs_nonneg z]
  have hderiv : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt F (Real.sqrt (z ^ 2 + s) * Real.exp (-s)) s := fun s hs ↦ by
    have hpos : 0 < z ^ 2 + s := by linarith [sq_nonneg z, Set.mem_Ioi.mp hs]
    have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (z ^ 2 + t))
        (1 / (2 * Real.sqrt (z ^ 2 + s))) s := by
      simpa using ((hasDerivAt_id s).const_add (z ^ 2)).sqrt hpos.ne'
    refine ((hsqrt.neg.mul (by simpa using (hasDerivAt_id s).neg.exp)).sub
      (((TauCeti.Real.hasDerivAt_erfc _).comp s hsqrt).const_mul c)).congr_deriv ?_
    dsimp [c]; rw [Real.sq_sqrt hpos.le, show -(z ^ 2 + s) = -z ^ 2 + -s by ring, Real.exp_add]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hpos).ne']
    rw [show Real.exp (z ^ 2) * Real.exp (-z ^ 2) = 1 by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]]; ring
  have hint : IntegrableOn (fun s : ℝ ↦ Real.sqrt (z ^ 2 + s) * Real.exp (-s)) (Set.Ioi 0) := by
    have hexp0 : IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Set.Ioi 0) := by
      simpa using Real.GammaIntegral_convergent (s := 1) one_pos
    have hexp1 : IntegrableOn (fun s : ℝ ↦ s * Real.exp (-s)) (Set.Ioi 0) :=
      (Real.GammaIntegral_convergent (s := 2) two_pos).congr_fun
        (fun s _ ↦ by simp [show (2 : ℝ) - 1 = 1 by norm_num, mul_comm]) measurableSet_Ioi
    have hdom : IntegrableOn (fun s : ℝ ↦ (|z| + 1 + s) * Real.exp (-s)) (Set.Ioi 0) :=
      ((hexp0.const_mul (|z| + 1)).add hexp1).congr
        (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)
    refine hdom.mono' (by fun_prop : Continuous fun s : ℝ ↦
      Real.sqrt (z ^ 2 + s) * Real.exp (-s)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (hsqrt_le s hs.le) (Real.exp_pos _).le
  have htop : Tendsto F atTop (𝓝 0) := by
    have hlim : Tendsto (fun s : ℝ ↦ (|z| + 1) * Real.exp (-s) + s * Real.exp (-s))
        atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (|z| + 1)).add
        (by simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
    have ht1 : Tendsto (fun s : ℝ ↦ -Real.sqrt (z ^ 2 + s) * Real.exp (-s)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      rw [norm_mul, norm_neg, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg (Real.exp_pos _).le]; nlinarith [hsqrt_le s hs, Real.exp_pos (-s)]
    simpa [F] using ht1.sub ((TauCeti.Real.tendsto_erfc_atTop.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_const_nhds.add_atTop tendsto_id))).const_mul c)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (by fun_prop : Continuous F).continuousWithinAt
    hderiv hint htop, zero_sub]
  dsimp [F, c]; rw [add_zero, Real.sqrt_sq_eq_abs, neg_zero, Real.exp_zero]; ring

/-- Exact 1D shifted second Gaussian moment on `(0, ∞)` for any `u : ℝ`. -/
theorem integral_Ioi_sq_mul_exp_neg_sub_sq (u : ℝ) :
    ∫ z in Set.Ioi (0 : ℝ), z ^ 2 * Real.exp (-(z - u) ^ 2) =
      u / 2 * Real.exp (-u ^ 2) +
        (u ^ 2 / 2 + 1 / 4) * Real.sqrt Real.pi * TauCeti.Real.erfc (-u) := by
  let c : ℝ := (u ^ 2 / 2 + 1 / 4) * Real.sqrt Real.pi
  rw [integral_Ioi_linear_erfc_ftc (-(1 / 2)) (-(u / 2)) c u
    ((integrable_quad_mul_exp_neg_sub_sq 1 0 0 u).congr
      (Eventually.of_forall fun _ ↦ by simp)).integrableOn fun z _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * t + -(u / 2)) (-(1 / 2 : ℝ)) z := by
      simpa using ((hasDerivAt_id z).const_mul (-(1 / 2 : ℝ))).add_const (-(u / 2))
    refine ((hlin.mul (hasDerivAt_exp_neg_sub_sq z u)).sub
      ((hasDerivAt_erfc_sub z u).const_mul c)).congr_deriv ?_
    dsimp [c]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']; ring]; dsimp [c]; ring

/-- Exact 1D shifted linear Gaussian integral on `(0, ∞)` for any `u : ℝ`. -/
theorem integral_Ioi_linear_mul_exp_neg_sub_sq (u : ℝ) :
    ∫ z in Set.Ioi (0 : ℝ), (2 * u * z - 1) * Real.exp (-(z - u) ^ 2) =
      u * Real.exp (-u ^ 2) +
        (u ^ 2 - 1 / 2) * Real.sqrt Real.pi * TauCeti.Real.erfc (-u) := by
  let c : ℝ := (u ^ 2 - 1 / 2) * Real.sqrt Real.pi
  rw [integral_Ioi_linear_erfc_ftc 0 (-u) c u
    ((integrable_quad_mul_exp_neg_sub_sq 0 (2 * u) (-1) u).congr
      (Eventually.of_forall fun _ ↦ by simp [← sub_eq_add_neg])).integrableOn fun z _ ↦ by
    have h0 : HasDerivAt (fun t : ℝ ↦ (0 : ℝ) * t + (-u)) 0 z := by
      simpa using hasDerivAt_const z (-u)
    refine ((h0.mul (hasDerivAt_exp_neg_sub_sq z u)).sub
      ((hasDerivAt_erfc_sub z u).const_mul c)).congr_deriv ?_
    dsimp [c]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']; ring]; dsimp [c]; ring

private lemma integrableOn_Ioi_mul_exp_linear_sub_sq (a : ℝ) :
    IntegrableOn (fun z : ℝ ↦ z * Real.exp (a * z) * TauCeti.Real.erfc z) (Set.Ioi 0) := by
  have hdom : IntegrableOn (fun z : ℝ ↦ z * Real.exp (a * z - z ^ 2)) (Set.Ioi 0) :=
    (((integrable_quad_mul_exp_neg_sub_sq 0 1 0 (a / 2)).const_mul (Real.exp (a ^ 2 / 4))).congr
      (Eventually.of_forall fun z ↦ by
        simp only [zero_mul, one_mul, zero_add, add_zero]
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)).integrableOn
  refine hdom.mono' (by fun_prop : Continuous fun z : ℝ ↦
    z * Real.exp (a * z) * TauCeti.Real.erfc z).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (TauCeti.Real.erfc_pos z).le)]
  calc z * Real.exp (a * z) * TauCeti.Real.erfc z
      ≤ z * Real.exp (a * z) * Real.exp (-z ^ 2) :=
        mul_le_mul_of_nonneg_left (erfc_le_exp_neg_sq hz.le) (by positivity)
    _ = z * Real.exp (a * z - z ^ 2) := by rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg]

private lemma integrableOn_Ioi_linear_exp_linear_sub_sq (a : ℝ) :
    IntegrableOn (fun z : ℝ ↦ (a * z - 1) * Real.exp (a * z - z ^ 2)) (Set.Ioi 0) :=
  (((integrable_quad_mul_exp_neg_sub_sq 0 a (-1) (a / 2)).const_mul (Real.exp (a ^ 2 / 4))).congr
    (Eventually.of_forall fun z ↦ by
      simp only [zero_mul, zero_add, ← sub_eq_add_neg]
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)).integrableOn

/-- Integration-by-parts identity on `(0, ∞)` for `z ↦ z * Real.exp (a * z) * erfc z`. -/
theorem integral_Ioi_mul_exp_mul_erfc {a : ℝ} (ha : a ≠ 0) :
    ∫ z in Set.Ioi (0 : ℝ), z * Real.exp (a * z) * TauCeti.Real.erfc z =
      1 / a ^ 2 + 2 / (Real.sqrt Real.pi * a ^ 2) *
        ∫ z in Set.Ioi (0 : ℝ), (a * z - 1) * Real.exp (a * z - z ^ 2) := by
  let c : ℝ := 2 / (Real.sqrt Real.pi * a ^ 2)
  let F : ℝ → ℝ := fun z ↦ (a * z - 1) / a ^ 2 * Real.exp (a * z) * TauCeti.Real.erfc z
  let f : ℝ → ℝ := fun z ↦
    z * Real.exp (a * z) * TauCeti.Real.erfc z - c * ((a * z - 1) * Real.exp (a * z - z ^ 2))
  have hderiv : ∀ z ∈ Set.Ici (0 : ℝ), HasDerivAt F (f z) z := fun z _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ (a * t - 1) / a ^ 2) (1 / a) z :=
      ((((hasDerivAt_id z).const_mul a).sub_const 1).div_const (a ^ 2)).congr_deriv
        (by field_simp [ha])
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (a * t)) (a * Real.exp (a * z)) z := by
      simpa [mul_comm] using ((hasDerivAt_id z).const_mul a).exp
    refine ((hlin.mul hexp).mul (TauCeti.Real.hasDerivAt_erfc z)).congr_deriv ?_
    dsimp [f, c]
    calc _ = z * Real.exp (a * z) * TauCeti.Real.erfc z - 2 / (Real.sqrt Real.pi * a ^ 2) *
            ((a * z - 1) * (Real.exp (a * z) * Real.exp (-z ^ 2))) := by
          field_simp [ha, (Real.sqrt_pos.mpr Real.pi_pos).ne']; ring
      _ = _ := by rw [← Real.exp_add, ← sub_eq_add_neg]
  have hint1 := integrableOn_Ioi_mul_exp_linear_sub_sq a
  have hint2 := integrableOn_Ioi_linear_exp_linear_sub_sq a
  have hlim : Tendsto (fun z : ℝ ↦ Real.exp (a ^ 2 / 4) / a ^ 2 *
      (|a| * (z ^ 1 * Real.exp (-(z - a / 2) ^ 2)) +
        z ^ 0 * Real.exp (-(z - a / 2) ^ 2))) atTop (𝓝 0) := by
    simpa using (((tendsto_pow_mul_exp_neg_sub_sq_atTop 1 (a / 2)).const_mul |a|).add
      (tendsto_pow_mul_exp_neg_sub_sq_atTop 0 (a / 2))).const_mul (Real.exp (a ^ 2 / 4) / a ^ 2)
  have htop : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
      abs_of_pos (sq_pos_of_ne_zero ha), abs_of_pos (TauCeti.Real.erfc_pos z)]
    have htri : |a * z - 1| ≤ |a| * z + 1 :=
      (abs_sub (a * z) 1).trans (by rw [abs_mul, abs_of_nonneg hz, abs_one])
    calc |a * z - 1| / a ^ 2 * Real.exp (a * z) * TauCeti.Real.erfc z
        ≤ (|a| * z + 1) / a ^ 2 * Real.exp (a * z) * TauCeti.Real.erfc z := by
          gcongr; exact (TauCeti.Real.erfc_pos z).le
      _ ≤ (|a| * z + 1) / a ^ 2 * Real.exp (a * z) * Real.exp (-z ^ 2) :=
          mul_le_mul_of_nonneg_left (erfc_le_exp_neg_sq hz) (by positivity)
      _ = _ := by
          rw [mul_assoc _ (Real.exp (a * z)) (Real.exp (-z ^ 2)), ← Real.exp_add,
            show a * z + -z ^ 2 = a ^ 2 / 4 + -(z - a / 2) ^ 2 by ring, Real.exp_add,
            pow_one, pow_zero]; ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.sub (hint2.const_mul c)) htop
  rw [show ∫ z in Set.Ioi (0 : ℝ), f z =
      (∫ z in Set.Ioi (0 : ℝ), z * Real.exp (a * z) * TauCeti.Real.erfc z) -
        c * ∫ z in Set.Ioi (0 : ℝ), (a * z - 1) * Real.exp (a * z - z ^ 2) by
      dsimp [f]; rw [integral_sub hint1 (hint2.const_mul c), integral_const_mul],
    show F 0 = -(1 / a ^ 2) by
      dsimp [F]; rw [mul_zero, zero_sub, Real.exp_zero, TauCeti.Real.erfc_zero]; ring] at hftc
  linarith

end OneDimGaussianIntegrals

/-! ### Section 2: Two-Dimensional Radial Fubini / Polar Identity -/

section TwoDimRadialPolar

private lemma volume_preserving_euclideanFinTwo :
    MeasurePreserving
      ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow)
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) (volume : Measure (ℝ × ℝ)) :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private lemma norm_sq_euclideanFinTwo (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

/-- Two-dimensional radial polar-coordinate identity on `ℝ × ℝ`. -/
theorem integral_prod_radial_sq (F : ℝ → ℝ) :
    (∫ p : ℝ × ℝ, F (p.1 ^ 2 + p.2 ^ 2)) = Real.pi * ∫ s in Set.Ioi (0 : ℝ), F s := by
  rw [← integral_comp_polarCoord_symm (fun p : ℝ × ℝ ↦ F (p.1 ^ 2 + p.2 ^ 2))]
  have hcongr : (∫ p in polarCoord.target,
      p.1 • F ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2)) =
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        (fun r : ℝ ↦ r * F (r ^ 2)) p.1 * (fun _ : ℝ ↦ (1 : ℝ)) p.2
        ∂(volume : Measure ℝ).prod (volume : Measure ℝ) := by
    rw [polarCoord_target, ← Measure.volume_eq_prod]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p _ ↦ ?_
    simp only [polarCoord_symm_apply, smul_eq_mul, mul_one]
    rw [show (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 =
        p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) by ring, Real.cos_sq_add_sin_sq, mul_one]
  have htheta : (∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2 * Real.pi := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]; simp; ring
  have hrpow : (∫ s in Set.Ioi (0 : ℝ), F s) = 2 * ∫ r in Set.Ioi (0 : ℝ), r * F (r ^ 2) := by
    rw [← integral_comp_rpow_Ioi_of_pos (g := F) (p := 2) zero_lt_two, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_; simp only [smul_eq_mul]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  rw [hcongr, setIntegral_prod_mul (L := ℝ) (fun r : ℝ ↦ r * F (r ^ 2))
    (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi (0 : ℝ)) (Set.Ioo (-Real.pi) Real.pi), htheta, hrpow]; ring

/-- Integrability equivalence for radial functions on `ℝ × ℝ`. -/
theorem integrable_prod_radial_sq_iff (F : ℝ → ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ F (p.1 ^ 2 + p.2 ^ 2)) volume ↔ IntegrableOn F (Set.Ioi 0) := by
  have heucl : Integrable (fun p : ℝ × ℝ ↦ F (p.1 ^ 2 + p.2 ^ 2)) volume ↔
      Integrable (fun v : EuclideanSpace ℝ (Fin 2) ↦ F (‖v‖ ^ 2)) volume := by
    rw [← volume_preserving_euclideanFinTwo.integrable_comp_emb
      (MeasurableEquiv.measurableEmbedding _)]
    exact integrable_congr (Eventually.of_forall fun _ ↦ by simp [norm_sq_euclideanFinTwo])
  rw [heucl, integrable_fun_norm_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (f := fun y : ℝ ↦ F (y ^ 2))]
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, pow_one, smul_eq_mul]
  refine Iff.trans ?_ (integrableOn_Ioi_comp_rpow_iff' F (p := 2) two_ne_zero)
  refine integrableOn_congr_fun (fun r _ ↦ ?_) measurableSet_Ioi; simp only [smul_eq_mul]
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Two-dimensional radial polar-coordinate identity on `EuclideanSpace ℝ (Fin 2)`. -/
theorem integral_euclideanSpace_fin_two_radial_sq (F : ℝ → ℝ) :
    (∫ v : EuclideanSpace ℝ (Fin 2), F (‖v‖ ^ 2)) = Real.pi * ∫ s in Set.Ioi (0 : ℝ), F s := by
  rw [← integral_prod_radial_sq F, ← volume_preserving_euclideanFinTwo.integral_comp
    (MeasurableEquiv.measurableEmbedding _)]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [norm_sq_euclideanFinTwo])

end TwoDimRadialPolar

/-! ### Section 3: Three-Dimensional Hard-Sphere Momentum-Weighted Gaussian Integral -/

section ThreeDimHardSphereIntegral

/-- Dimensionless scalar auxiliary function $\Phi(u)$ in the 3D hard-sphere Gaussian integral. -/
noncomputable def hardSphereScalarAux (u : ℝ) : ℝ :=
  Real.exp (-u ^ 2) * (1 + 1 / (2 * u ^ 2)) +
    Real.sqrt Real.pi * (u + 1 / u - 1 / (4 * u ^ 3)) * TauCeti.Real.erf u

/-- Unfolding identity for `hardSphereScalarAux`. -/
theorem hardSphereScalarAux_def :
    hardSphereScalarAux = fun u ↦
      Real.exp (-u ^ 2) * (1 + 1 / (2 * u ^ 2)) +
        Real.sqrt Real.pi * (u + 1 / u - 1 / (4 * u ^ 3)) * TauCeti.Real.erf u := by rfl

/-- Pointwise evaluation formula for `hardSphereScalarAux`. -/
@[simp, grind =]
lemma hardSphereScalarAux_apply (u : ℝ) :
    hardSphereScalarAux u =
      Real.exp (-u ^ 2) * (1 + 1 / (2 * u ^ 2)) +
        Real.sqrt Real.pi * (u + 1 / u - 1 / (4 * u ^ 3)) * TauCeti.Real.erf u := by rfl

/-- Drag scalar factor $D(\gamma, \nu)$ in
$\int_{\mathbb{R}^3} \lVert w \rVert e^{-\lVert w - \nu \rVert^2 / \gamma} w \, dw =
D(\gamma, \nu)\nu$. -/
noncomputable def hardSphereDragFactor (γ : ℝ) (ν : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if ν = 0 then (8 / 3 : ℝ) * Real.pi * γ ^ 2
  else Real.pi * γ ^ 2 * hardSphereScalarAux (‖ν‖ / Real.sqrt γ)

/-- Unfolding identity for `hardSphereDragFactor`. -/
theorem hardSphereDragFactor_def :
    hardSphereDragFactor = fun γ ν ↦
      if ν = 0 then (8 / 3 : ℝ) * Real.pi * γ ^ 2
      else Real.pi * γ ^ 2 * hardSphereScalarAux (‖ν‖ / Real.sqrt γ) := by rfl

/-- Pointwise evaluation formula for `hardSphereDragFactor`. -/
@[simp, grind =]
lemma hardSphereDragFactor_apply (γ : ℝ) (ν : EuclideanSpace ℝ (Fin 3)) :
    hardSphereDragFactor γ ν =
      if ν = 0 then (8 / 3 : ℝ) * Real.pi * γ ^ 2
      else Real.pi * γ ^ 2 * hardSphereScalarAux (‖ν‖ / Real.sqrt γ) := by rfl

/-- Value of `hardSphereDragFactor` at $\nu = 0$. -/
lemma hardSphereDragFactor_zero (γ : ℝ) :
    hardSphereDragFactor γ 0 = (8 / 3 : ℝ) * Real.pi * γ ^ 2 := by simp

/-- Value of `hardSphereDragFactor` for $\nu \neq 0$. -/
lemma hardSphereDragFactor_of_ne_zero {γ : ℝ} {ν : EuclideanSpace ℝ (Fin 3)} (hν : ν ≠ 0) :
    hardSphereDragFactor γ ν = Real.pi * γ ^ 2 * hardSphereScalarAux (‖ν‖ / Real.sqrt γ) := by
  simp [hν]

/-- Expanded fractional-power representation of `hardSphereDragFactor` for $\gamma > 0$ and
$\nu \neq 0$. -/
theorem hardSphereDragFactor_of_ne_zero_eq {γ : ℝ} (hγ : 0 < γ)
    {ν : EuclideanSpace ℝ (Fin 3)} (hν : ν ≠ 0) :
    hardSphereDragFactor γ ν =
      Real.pi * (Real.exp (-‖ν‖ ^ 2 / γ) * (γ ^ 2 + γ ^ 3 / (2 * ‖ν‖ ^ 2)) +
        Real.sqrt Real.pi * (‖ν‖ * γ ^ (3 / 2 : ℝ) + γ ^ (5 / 2 : ℝ) / ‖ν‖ -
          γ ^ (7 / 2 : ℝ) / (4 * ‖ν‖ ^ 3)) * TauCeti.Real.erf (‖ν‖ / Real.sqrt γ)) := by
  have hr3 : γ ^ (3 / 2 : ℝ) = γ * Real.sqrt γ := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hγ,
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hr5 : γ ^ (5 / 2 : ℝ) = γ ^ 2 * Real.sqrt γ := by
    rw [show (5 / 2 : ℝ) = ((2 : ℕ) : ℝ) + 1 / 2 by norm_num, Real.rpow_add hγ,
      Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hr7 : γ ^ (7 / 2 : ℝ) = γ ^ 3 * Real.sqrt γ := by
    rw [show (7 / 2 : ℝ) = ((3 : ℕ) : ℝ) + 1 / 2 by norm_num, Real.rpow_add hγ,
      Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hsq2 : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
  have hsq3 : Real.sqrt γ ^ 3 = γ * Real.sqrt γ := by rw [pow_succ, hsq2]
  have hsq4 : Real.sqrt γ ^ 4 = γ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  rw [hardSphereDragFactor_of_ne_zero hν, hardSphereScalarAux_apply, hr3, hr5, hr7,
    show -(‖ν‖ / Real.sqrt γ) ^ 2 = -‖ν‖ ^ 2 / γ by rw [div_pow, hsq2]; ring]
  field_simp [norm_ne_zero_iff.mpr hν, (Real.sqrt_pos.mpr hγ).ne', hγ.ne']
  ring_nf at *; simp only [hsq2, hsq3, hsq4]; ring

private noncomputable def finThreeEquivRealProd : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow))

private lemma volume_preserving_finThreeEquivRealProd :
    MeasurePreserving finThreeEquivRealProd
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) (volume : Measure (ℝ × (ℝ × ℝ))) :=
  ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).comp
      (PiLp.volume_preserving_ofLp (Fin 3)))

private lemma norm_sq_finThreeEquiv (y : EuclideanSpace ℝ (Fin 3)) :
    ‖y‖ ^ 2 = (y 0) ^ 2 + ((y 1) ^ 2 + (y 2) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs, add_assoc]

private lemma norm_sub_single_sq_finThree (y : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    ‖y - u • EuclideanSpace.single 0 (1 : ℝ)‖ ^ 2 =
      (y 0 - u) ^ 2 + ((y 1) ^ 2 + (y 2) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs, add_assoc]

/-- Integrability of the 3D hard-sphere momentum-weighted Gaussian vector integrand. -/
theorem integrable_norm_smul_exp_neg_sub_sq_fin_three {γ : ℝ} (hγ : 0 < γ)
    (ν : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
      (‖w‖ * Real.exp (-‖w - ν‖ ^ 2 / γ)) • w) volume := by
  have ha : 0 < (Real.sqrt γ)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hγ)
  have hunit : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (2 * γ * ‖x‖ ^ 2 + 2 * ‖ν‖ ^ 2) * Real.exp (-‖x‖ ^ 2)) volume := by
    rw [← volume_preserving_finThreeEquivRealProd.symm.integrable_comp_emb
      finThreeEquivRealProd.symm.measurableEmbedding]
    have h0 : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (b := 1) one_pos).congr (Eventually.of_forall fun _ ↦ by simp)
    have h2 := integrable_pow_mul_exp_neg_sq 2
    refine ((((h2.mul_prod (h0.mul_prod h0)).const_mul (2 * γ)).add
      ((h0.mul_prod (h2.mul_prod h0)).const_mul (2 * γ))).add
      ((h0.mul_prod (h0.mul_prod h2)).const_mul (2 * γ))).add
      ((h0.mul_prod (h0.mul_prod h0)).const_mul (2 * ‖ν‖ ^ 2)) |>.congr
      (Eventually.of_forall fun p ↦ ?_)
    have hp : ‖finThreeEquivRealProd.symm p‖ ^ 2 = p.1 ^ 2 + (p.2.1 ^ 2 + p.2.2 ^ 2) :=
      norm_sq_finThreeEquiv _
    simp only [Function.comp_apply, Pi.add_apply, hp]
    rw [show -(p.1 ^ 2 + (p.2.1 ^ 2 + p.2.2 ^ 2)) =
      -p.1 ^ 2 + (-p.2.1 ^ 2 + -p.2.2 ^ 2) by ring, Real.exp_add, Real.exp_add]; ring
  have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦
      (2 * ‖y‖ ^ 2 + 2 * ‖ν‖ ^ 2) * Real.exp (-‖y‖ ^ 2 / γ)) volume := by
    convert hunit.comp_smul ha.ne' using 1; ext y
    simp [norm_smul, Real.norm_of_nonneg ha.le, mul_pow, Real.sq_sqrt hγ.le]; field_simp [hγ.ne']
  refine (hdom.comp_sub_right ν).mono' (by fun_prop : Continuous fun w : EuclideanSpace ℝ
    (Fin 3) ↦ (‖w‖ * Real.exp (-‖w - ν‖ ^ 2 / γ)) • w).aestronglyMeasurable
    (Eventually.of_forall fun w ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have htri : ‖w‖ ≤ ‖w - ν‖ + ‖ν‖ := by simpa [sub_add_cancel] using norm_add_le (w - ν) ν
  have hsq : ‖w‖ ^ 2 ≤ 2 * ‖w - ν‖ ^ 2 + 2 * ‖ν‖ ^ 2 := by
    nlinarith [sq_nonneg (‖w - ν‖ - ‖ν‖), norm_nonneg w]
  calc _ = ‖w‖ ^ 2 * Real.exp (-‖w - ν‖ ^ 2 / γ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le

private noncomputable def coordFlip (k : Fin 3) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun y := WithLp.toLp 2 (fun i ↦ if i = k then -y i else y i)
  invFun y := WithLp.toLp 2 (fun i ↦ if i = k then -y i else y i)
  map_add' x y := by ext i; by_cases hi : i = k <;> simp [hi]; ring
  map_smul' c x := by ext i; by_cases hi : i = k <;> simp [hi]
  left_inv y := by ext i; by_cases hi : i = k <;> simp [hi]
  right_inv y := by ext i; by_cases hi : i = k <;> simp [hi]
  norm_map' y := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hi : i = k <;> simp [hi]

private lemma integrable_axis_scalar (u : ℝ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦
      ‖y‖ * y 0 * Real.exp (-‖y - u • EuclideanSpace.single 0 (1 : ℝ)‖ ^ 2)) volume := by
  have hint_vec : Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦
      (‖y‖ * Real.exp (-‖y - u • EuclideanSpace.single 0 (1 : ℝ)‖ ^ 2)) • y) volume := by
    simpa only [div_one] using integrable_norm_smul_exp_neg_sub_sq_fin_three (γ := 1) one_pos
      (u • EuclideanSpace.single 0 (1 : ℝ))
  refine ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).integrable_comp hint_vec).congr
    (Eventually.of_forall fun y ↦ ?_)
  change (‖y‖ * Real.exp (-‖y - u • EuclideanSpace.single 0 (1 : ℝ)‖ ^ 2)) * y 0 = _; ring

private lemma integral_Ioi_mul_exp_two_mul_erfc {v : ℝ} (hv : v ≠ 0) :
    ∫ z in Set.Ioi (0 : ℝ), z * Real.exp (2 * v * z) * TauCeti.Real.erfc z =
      1 / (4 * v ^ 2) + 1 / (2 * Real.sqrt Real.pi * v) +
        (1 / 2 - 1 / (4 * v ^ 2)) * Real.exp (v ^ 2) * TauCeti.Real.erfc (-v) := by
  have hexp_eq : (fun z : ℝ ↦ (2 * v * z - 1) * Real.exp (2 * v * z - z ^ 2)) =
      fun z : ℝ ↦ Real.exp (v ^ 2) * ((2 * v * z - 1) * Real.exp (-(z - v) ^ 2)) := by
    ext z; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hcancel : Real.exp (v ^ 2) * (v * Real.exp (-v ^ 2)) = v := by
    rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [integral_Ioi_mul_exp_mul_erfc (a := 2 * v) (mul_ne_zero two_ne_zero hv), hexp_eq,
    integral_const_mul, integral_Ioi_linear_mul_exp_neg_sub_sq v, mul_add, hcancel]
  field_simp [hv, (Real.sqrt_pos.mpr Real.pi_pos).ne']; ring

private lemma integral_axis_unit_eq (u : ℝ) :
    (∫ y : EuclideanSpace ℝ (Fin 3),
        (‖y‖ * Real.exp (-‖y - u • EuclideanSpace.single 0 (1 : ℝ)‖ ^ 2)) • y) =
      (∫ y : EuclideanSpace ℝ (Fin 3),
          ‖y‖ * y 0 * Real.exp (-‖y - u • EuclideanSpace.single 0 (1 : ℝ)‖ ^ 2)) •
        EuclideanSpace.single 0 (1 : ℝ) := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  let I : EuclideanSpace ℝ (Fin 3) :=
    ∫ y : EuclideanSpace ℝ (Fin 3), (‖y‖ * Real.exp (-‖y - u • e₀‖ ^ 2)) • y
  have hint' : Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦
      (‖y‖ * Real.exp (-‖y - u • e₀‖ ^ 2)) • y) volume := by
    simpa only [div_one] using
      integrable_norm_smul_exp_neg_sub_sq_fin_three (γ := 1) one_pos (u • e₀)
  have hzero : ∀ k : Fin 3, k ≠ 0 → I k = 0 := fun k hk ↦ by
    let S := coordFlip k
    have hS_e0 : S (u • e₀) = u • e₀ := by
      ext i; by_cases hi : i = k <;> simp [S, coordFlip, e₀, hi, hk]
    have hS_int : I = S I := by
      change _ = S.toContinuousLinearMap I
      rw [← ContinuousLinearMap.integral_comp_comm (μ := volume) S.toContinuousLinearMap hint',
        ← S.measurePreserving.integral_comp S.toHomeomorph.measurableEmbedding]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
      have hnorm : ‖S y - u • e₀‖ = ‖y - u • e₀‖ := by
        conv_lhs => rw [← hS_e0, ← S.map_sub, S.norm_map]
      have hSS : S (S y) = y := by ext i; by_cases hi : i = k <;> simp [S, coordFlip, hi]
      simp only [norm_map, map_smul, LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toLinearEquiv, hnorm]; rw [hSS]
    have hIk : I k = -I k := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v k) hS_int
      simpa [S, coordFlip] using h
    linarith
  have h0 : I 0 = ∫ y : EuclideanSpace ℝ (Fin 3), ‖y‖ * y 0 * Real.exp (-‖y - u • e₀‖ ^ 2) := by
    change (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) I = _
    rw [← ContinuousLinearMap.integral_comp_comm (μ := volume)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) hint']
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      change (‖y‖ * Real.exp (-‖y - u • e₀‖ ^ 2)) * y 0 = _; ring)
  ext i; fin_cases i
  · simp [I, e₀, h0]
  · simp [I, e₀, hzero 1 (by decide)]
  · simp [I, e₀, hzero 2 (by decide)]

private lemma integral_eq_Ioi_add_neg {F : ℝ → ℝ} (hF : Integrable F volume) :
    ∫ z : ℝ, F z = (∫ z in Set.Ioi (0 : ℝ), F z) + ∫ z in Set.Ioi (0 : ℝ), F (-z) := by
  rw [← integral_add_compl measurableSet_Ioi hF, compl_Ioi, ← neg_zero,
    ← integral_comp_neg_Ioi (0 : ℝ), neg_zero]

private lemma integral_axis_scalar_eq {u : ℝ} (hu : 0 < u) :
    (∫ y : EuclideanSpace ℝ (Fin 3),
        ‖y‖ * y 0 * Real.exp (-‖y - u • EuclideanSpace.single 0 (1 : ℝ)‖ ^ 2)) =
      Real.pi * u * hardSphereScalarAux u := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ ‖y‖ * y 0 * Real.exp (-‖y - u • e₀‖ ^ 2)
  let fa : ℝ → ℝ := fun z ↦ z * |z| * Real.exp (-(z - u) ^ 2)
  let fb : ℝ → ℝ := fun z ↦ z * Real.exp (-(z - u) ^ 2) *
    (Real.sqrt Real.pi / 2 * Real.exp (z ^ 2) * TauCeti.Real.erfc |z|)
  have hfub : ∫ y : EuclideanSpace ℝ (Fin 3), g y = ∫ z : ℝ, Real.pi * (fa z + fb z) := by
    rw [← volume_preserving_finThreeEquivRealProd.symm.integral_comp
      finThreeEquivRealProd.symm.measurableEmbedding]
    have hint_prod : Integrable (fun p : ℝ × (ℝ × ℝ) ↦ g (finThreeEquivRealProd.symm p)) volume :=
      (volume_preserving_finThreeEquivRealProd.symm.integrable_comp_emb
        finThreeEquivRealProd.symm.measurableEmbedding).mpr (integrable_axis_scalar u)
    rw [Measure.volume_eq_prod, integral_prod _ hint_prod]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_); dsimp only
    have hcongr : (∫ p : ℝ × ℝ, g (finThreeEquivRealProd.symm (z, p))) =
        ∫ p : ℝ × ℝ, Real.sqrt (z ^ 2 + (p.1 ^ 2 + p.2 ^ 2)) * z *
          Real.exp (-((z - u) ^ 2 + (p.1 ^ 2 + p.2 ^ 2))) := by
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      have hn : ‖finThreeEquivRealProd.symm (z, p)‖ =
          Real.sqrt (z ^ 2 + (p.1 ^ 2 + p.2 ^ 2)) := by
        rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _), norm_sq_finThreeEquiv]
        rfl
      have hsub : ‖finThreeEquivRealProd.symm (z, p) - u • e₀‖ ^ 2 =
          (z - u) ^ 2 + (p.1 ^ 2 + p.2 ^ 2) := norm_sub_single_sq_finThree _ u
      simp only [g, hn, hsub]; rfl
    rw [hcongr, integral_prod_radial_sq (fun s ↦ Real.sqrt (z ^ 2 + s) * z *
      Real.exp (-((z - u) ^ 2 + s))),
      show (fun s : ℝ ↦ Real.sqrt (z ^ 2 + s) * z * Real.exp (-((z - u) ^ 2 + s))) =
        fun s : ℝ ↦ (z * Real.exp (-(z - u) ^ 2)) * (Real.sqrt (z ^ 2 + s) * Real.exp (-s)) by
      ext s; rw [show -((z - u) ^ 2 + s) = -(z - u) ^ 2 + -s by ring, Real.exp_add]; ring,
      integral_const_mul, integral_Ioi_sqrt_add_mul_exp_neg z]; dsimp [fa, fb]; ring
  have hint_a : Integrable fa volume := by
    have hdom : Integrable (fun z : ℝ ↦ z ^ 2 * Real.exp (-(z - u) ^ 2)) volume :=
      (integrable_quad_mul_exp_neg_sub_sq 1 0 0 u).congr
        (Eventually.of_forall fun _ ↦ by simp only [one_mul, zero_mul, add_zero])
    refine hdom.mono' (by fun_prop : Continuous fa).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp [fa]
    rw [abs_mul, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _), ← sq, sq_abs]
  have hint_b : Integrable fb volume := by
    refine (((integrable_quad_mul_exp_neg_sub_sq 1 0 1 u).congr
        (Eventually.of_forall fun _ ↦ by dsimp only)).const_mul
        (Real.sqrt Real.pi / 2)).mono'
      (by fun_prop : Continuous fb).aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    have herfc_bd : Real.exp (z ^ 2) * TauCeti.Real.erfc |z| ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left (erfc_le_exp_neg_sq (abs_nonneg z))
        (Real.exp_pos (z ^ 2)).le
      rwa [sq_abs, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
    rw [Real.norm_eq_abs]; dsimp [fb]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : 0 < Real.sqrt Real.pi / 2),
      abs_of_pos (TauCeti.Real.erfc_pos _)]
    have hpow1 : |z| ≤ 1 * z ^ 2 + 0 * z + 1 := by nlinarith [sq_abs z, sq_nonneg (|z| - 1)]
    calc _ = Real.sqrt Real.pi / 2 * (|z| * Real.exp (-(z - u) ^ 2)) *
            (Real.exp (z ^ 2) * TauCeti.Real.erfc |z|) := by ring
      _ ≤ Real.sqrt Real.pi / 2 * (|z| * Real.exp (-(z - u) ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left herfc_bd (by positivity)
      _ ≤ _ := by rw [mul_one]; gcongr
  have herfc_diff : TauCeti.Real.erfc (-u) - TauCeti.Real.erfc u = 2 * TauCeti.Real.erf u := by
    rw [TauCeti.Real.erfc_neg, TauCeti.Real.erfc_def]; ring
  have hterm1 : ∫ z : ℝ, fa z =
      u * Real.exp (-u ^ 2) + (u ^ 2 + 1 / 2) * Real.sqrt Real.pi * TauCeti.Real.erf u := by
    rw [integral_eq_Ioi_add_neg hint_a,
      show (∫ z in Set.Ioi (0 : ℝ), fa z) =
          ∫ z in Set.Ioi (0 : ℝ), z ^ 2 * Real.exp (-(z - u) ^ 2) from
        setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ by dsimp [fa]; rw [abs_of_pos hz, ← sq],
      show (∫ z in Set.Ioi (0 : ℝ), fa (-z)) =
          -∫ z in Set.Ioi (0 : ℝ), z ^ 2 * Real.exp (-(z - (-u)) ^ 2) by
        rw [← integral_neg]; refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
        dsimp [fa]; rw [abs_neg, abs_of_pos hz, show -z * z = -(z ^ 2) by ring,
          show -z - u = -(z - -u) by ring, neg_sq]; ring,
      integral_Ioi_sq_mul_exp_neg_sub_sq u, integral_Ioi_sq_mul_exp_neg_sub_sq (-u), neg_neg,
      neg_sq]
    linear_combination (u ^ 2 / 2 + 1 / 4) * Real.sqrt Real.pi * herfc_diff
  have hterm2 : ∫ z : ℝ, fb z = 1 / (2 * u) * Real.exp (-u ^ 2) +
      (1 / 2 - 1 / (4 * u ^ 2)) * Real.sqrt Real.pi * TauCeti.Real.erf u := by
    let c : ℝ := Real.sqrt Real.pi / 2 * Real.exp (-u ^ 2)
    have heq : ∀ z : ℝ, fb z = c * (z * Real.exp (2 * u * z) * TauCeti.Real.erfc |z|) := fun z ↦ by
      calc fb z = Real.sqrt Real.pi / 2 * (Real.exp (-(z - u) ^ 2) * Real.exp (z ^ 2)) *
              (z * TauCeti.Real.erfc |z|) := by dsimp [fb]; ring
        _ = _ := by
          rw [← Real.exp_add, show -(z - u) ^ 2 + z ^ 2 = -u ^ 2 + 2 * u * z by ring,
            Real.exp_add]; dsimp [c]; ring
    rw [integral_eq_Ioi_add_neg hint_b,
      show (∫ z in Set.Ioi (0 : ℝ), fb z) =
          c * ∫ z in Set.Ioi (0 : ℝ), z * Real.exp (2 * u * z) * TauCeti.Real.erfc z by
        rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ by
          rw [heq z, abs_of_pos hz],
      show (∫ z in Set.Ioi (0 : ℝ), fb (-z)) =
          -c * ∫ z in Set.Ioi (0 : ℝ), z * Real.exp (2 * (-u) * z) * TauCeti.Real.erfc z by
        rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ by
          rw [heq (-z), abs_neg, abs_of_pos hz, show 2 * u * -z = 2 * -u * z by ring]; ring,
      integral_Ioi_mul_exp_two_mul_erfc hu.ne',
      integral_Ioi_mul_exp_two_mul_erfc (neg_ne_zero.mpr hu.ne'), neg_sq, neg_neg]
    dsimp [c]; have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    calc _ = (Real.sqrt Real.pi / (Real.sqrt Real.pi * (2 * u))) * Real.exp (-u ^ 2) +
            Real.sqrt Real.pi / 2 * (1 / 2 - 1 / (4 * u ^ 2)) *
              (Real.exp (-u ^ 2) * Real.exp (u ^ 2)) *
              (TauCeti.Real.erfc (-u) - TauCeti.Real.erfc u) := by
          field_simp [hu.ne', hpi]; ring
      _ = _ := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, herfc_diff, div_mul_cancel_left₀ hpi]
          ring
  change ∫ y : EuclideanSpace ℝ (Fin 3), g y = _ at hfub
  rw [hfub, integral_const_mul, integral_add hint_a hint_b, hterm1, hterm2,
    hardSphereScalarAux_apply]; field_simp [hu.ne']; ring

/-- Exact 3D hard-sphere momentum-weighted Gaussian vector integral:
$\int_{\mathbb{R}^3} \lVert w \rVert e^{-\lVert w - \nu \rVert^2 / \gamma} w \, dw =
D(\gamma, \nu) \nu$. -/
theorem integral_norm_smul_exp_neg_sub_sq_fin_three {γ : ℝ} (hγ : 0 < γ)
    (ν : EuclideanSpace ℝ (Fin 3)) :
    (∫ w : EuclideanSpace ℝ (Fin 3), (‖w‖ * Real.exp (-‖w - ν‖ ^ 2 / γ)) • w) =
      hardSphereDragFactor γ ν • ν := by
  by_cases hν : ν = 0
  · subst hν
    let I : EuclideanSpace ℝ (Fin 3) :=
      ∫ w : EuclideanSpace ℝ (Fin 3), (‖w‖ * Real.exp (-‖w‖ ^ 2 / γ)) • w
    have hneg : I = -I := by
      conv_lhs =>
        rw [show I = ∫ w : EuclideanSpace ℝ (Fin 3), (‖w‖ * Real.exp (-‖w‖ ^ 2 / γ)) • w from rfl,
          ← (Measure.measurePreserving_neg
            (volume : Measure (EuclideanSpace ℝ (Fin 3)))).integral_comp
            (MeasurableEquiv.neg _).measurableEmbedding]
      rw [← integral_neg]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [norm_neg, smul_neg])
    have h2 : (2 : ℝ) • I = 0 := by rw [two_smul]; nth_rw 2 [hneg]; simp
    simpa only [I, sub_zero, smul_zero] using (smul_eq_zero.mp h2).resolve_left two_ne_zero
  · let a : ℝ := Real.sqrt γ
    have ha : 0 < a := Real.sqrt_pos.mpr hγ
    have ha_sq : a ^ 2 = γ := Real.sq_sqrt hγ.le
    let u : ℝ := ‖ν‖ / a
    let e : EuclideanSpace ℝ (Fin 3) := ‖ν‖⁻¹ • ν
    have he_norm : ‖e‖ = 1 := by
      simp [e, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hν)]
    have hν_eq : ν = (a * u) • e := by
      simp only [u, e, smul_smul]
      rw [mul_div_cancel₀ _ ha.ne', mul_inv_cancel₀ (norm_ne_zero_iff.mpr hν), one_smul]
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
    let R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      Submodule.reflection (ℝ ∙ (e₀ - e))ᗮ
    have hR_e0 : R e₀ = e := Submodule.reflection_sub (by simp [e₀, he_norm])
    have hscale : (∫ w : EuclideanSpace ℝ (Fin 3),
        (‖w‖ * Real.exp (-‖w - ν‖ ^ 2 / γ)) • w) =
        a ^ 5 • ∫ y : EuclideanSpace ℝ (Fin 3), (‖y‖ * Real.exp (-‖y - u • e‖ ^ 2)) • y := by
      have hcomp := Measure.integral_comp_smul_of_nonneg
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))))
        (fun w : EuclideanSpace ℝ (Fin 3) ↦ (‖w‖ * Real.exp (-‖w - ν‖ ^ 2 / γ)) • w) a
        (hR := ha.le)
      rw [finrank_euclideanSpace_fin] at hcomp
      rw [show (∫ w : EuclideanSpace ℝ (Fin 3), (‖w‖ * Real.exp (-‖w - ν‖ ^ 2 / γ)) • w) =
          a ^ 3 • ∫ y : EuclideanSpace ℝ (Fin 3),
            (‖a • y‖ * Real.exp (-‖a • y - ν‖ ^ 2 / γ)) • (a • y) by
        rw [hcomp, smul_smul, mul_inv_cancel₀ (pow_ne_zero 3 ha.ne'), one_smul]]
      rw [← integral_smul, ← integral_smul]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
      rw [show a • y - ν = a • (y - u • e) by rw [smul_sub, smul_smul, hν_eq],
        norm_smul, norm_smul, Real.norm_of_nonneg ha.le, mul_pow, ha_sq,
        show -(γ * ‖y - u • e‖ ^ 2) / γ = -‖y - u • e‖ ^ 2 by field_simp [hγ.ne']]
      simp only [smul_smul]; congr 1; ring
    have hrot : (∫ y : EuclideanSpace ℝ (Fin 3), (‖y‖ * Real.exp (-‖y - u • e‖ ^ 2)) • y) =
        R (∫ y : EuclideanSpace ℝ (Fin 3), (‖y‖ * Real.exp (-‖y - u • e₀‖ ^ 2)) • y) := by
      have hint_e0' : Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦
          (‖y‖ * Real.exp (-‖y - u • e₀‖ ^ 2)) • y) volume := by
        simpa only [div_one] using
          integrable_norm_smul_exp_neg_sub_sq_fin_three (γ := 1) one_pos (u • e₀)
      rw [← R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding]
      change _ = R.toContinuousLinearMap _
      rw [← ContinuousLinearMap.integral_comp_comm (μ := volume) R.toContinuousLinearMap hint_e0']
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
      change _ = R ((‖y‖ * Real.exp (-‖y - u • e₀‖ ^ 2)) • y)
      rw [R.norm_map, show R y - u • e = R (y - u • e₀) by rw [R.map_sub, R.map_smul, hR_e0],
        R.norm_map, R.map_smul]
    rw [hscale, hrot, integral_axis_unit_eq u,
      integral_axis_scalar_eq (div_pos (norm_pos_iff.mpr hν) ha),
      R.map_smul, hR_e0, smul_smul, smul_smul, hardSphereDragFactor_of_ne_zero hν]
    congr 1
    rw [show a ^ 5 = γ ^ 2 * a by
      rw [show (5 : ℕ) = 2 * 2 + 1 by norm_num, pow_add, pow_mul, ha_sq, pow_one]]
    change γ ^ 2 * a * (Real.pi * (‖ν‖ / a) * hardSphereScalarAux (‖ν‖ / a)) * ‖ν‖⁻¹ = _
    field_simp [ha.ne', norm_ne_zero_iff.mpr hν]; rfl

/-- Strict positivity of `hardSphereScalarAux u` for all `u > 0`. -/
theorem hardSphereScalarAux_pos {u : ℝ} (hu : 0 < u) : 0 < hardSphereScalarAux u := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ ‖y‖ * y 0 * Real.exp (-‖y - u • e₀‖ ^ 2)
  let S := coordFlip 0
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ f y + f (S y)
  have hf_int : Integrable f volume := integrable_axis_scalar u
  have hS_e0 : S (u • e₀) = -(u • e₀) := by ext i; fin_cases i <;> simp [S, coordFlip, e₀]
  have hg_eq : ∀ y : EuclideanSpace ℝ (Fin 3), g y =
      ‖y‖ * y 0 * (Real.exp (-‖y - u • e₀‖ ^ 2) - Real.exp (-‖y + u • e₀‖ ^ 2)) := fun y ↦ by
    have hnorm : ‖S y - u • e₀‖ = ‖y + u • e₀‖ := by
      rw [show S y - u • e₀ = S (y + u • e₀) by rw [S.map_add, hS_e0, sub_eq_add_neg], S.norm_map]
    dsimp [g, f]; rw [S.norm_map, show S y 0 = -y 0 by simp [S, coordFlip], hnorm]; ring
  have hg_nn : ∀ y : EuclideanSpace ℝ (Fin 3), 0 ≤ g y := fun y ↦ by
    rw [hg_eq]
    have hdiff_sq : ‖y + u • e₀‖ ^ 2 - ‖y - u • e₀‖ ^ 2 = 4 * u * y 0 := by
      have hp := norm_sub_single_sq_finThree y (-u)
      rw [neg_smul, sub_neg_eq_add] at hp; rw [hp, norm_sub_single_sq_finThree y u]; ring
    rcases lt_trichotomy (y 0) 0 with hy | hy | hy
    · exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hy.le)
        (sub_nonpos.mpr (Real.exp_le_exp.mpr
          (by linarith [mul_neg_of_pos_of_neg (by positivity : 0 < 4 * u) hy])))
    · simp [hy]
    · exact mul_nonneg (mul_nonneg (norm_nonneg _) hy.le) (sub_nonneg.mpr (Real.exp_le_exp.mpr
        (by linarith [mul_pos (by positivity : 0 < 4 * u) hy])))
  have hfS_int : Integrable (f ∘ S) volume :=
    (S.measurePreserving.integrable_comp_emb S.toHomeomorph.measurableEmbedding).mpr hf_int
  have hg_e0 : 0 < g e₀ := by
    rw [hg_eq]
    have hp := norm_sub_single_sq_finThree e₀ (-u)
    rw [neg_smul, sub_neg_eq_add] at hp
    have hdiff_sq : ‖e₀ - u • e₀‖ ^ 2 < ‖e₀ + u • e₀‖ ^ 2 := by
      rw [hp, norm_sub_single_sq_finThree e₀ u]; simp [e₀]; nlinarith
    simpa [e₀] using sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  have hg_pos_int : 0 < ∫ y : EuclideanSpace ℝ (Fin 3), g y := by
    rw [integral_pos_iff_support_of_nonneg hg_nn (hf_int.add hfS_int)]
    exact (isOpen_ne_fun ((by fun_prop : Continuous f).add
      ((by fun_prop : Continuous f).comp S.continuous)) continuous_const).measure_pos volume
      ⟨e₀, hg_e0.ne'⟩
  have hdouble : ∫ y : EuclideanSpace ℝ (Fin 3), g y =
      2 * ∫ y : EuclideanSpace ℝ (Fin 3), f y := by
    have hadd := integral_add hf_int hfS_int; dsimp only [Function.comp_def] at hadd
    rwa [S.measurePreserving.integral_comp S.toHomeomorph.measurableEmbedding f,
      ← two_mul] at hadd
  have hf_pos : 0 < ∫ y : EuclideanSpace ℝ (Fin 3), f y := by linarith
  rw [integral_axis_scalar_eq hu] at hf_pos
  exact (mul_pos_iff_of_pos_left (mul_pos Real.pi_pos hu)).mp hf_pos

/-- Strict positivity of `hardSphereDragFactor γ ν` for all `γ > 0` and `ν ∈ ℝ³`. -/
theorem hardSphereDragFactor_pos {γ : ℝ} (hγ : 0 < γ) (ν : EuclideanSpace ℝ (Fin 3)) :
    0 < hardSphereDragFactor γ ν := by
  by_cases hν : ν = 0
  · subst hν; rw [hardSphereDragFactor_zero]; positivity
  · rw [hardSphereDragFactor_of_ne_zero hν]
    exact mul_pos (by positivity) (hardSphereScalarAux_pos
      (div_pos (norm_pos_iff.mpr hν) (Real.sqrt_pos.mpr hγ)))

private lemma abs_exp_neg_sq_sub_le {t : ℝ} (ht1 : |t| ≤ 1) :
    |Real.exp (-t ^ 2) - (1 - t ^ 2)| ≤ 3 / 4 * t ^ 4 := by
  have ht2 : t ^ 2 ≤ 1 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
  have hb := Real.exp_bound (by rwa [abs_neg, abs_of_nonneg (sq_nonneg t)] : |-t ^ 2| ≤ 1)
    (n := 2) zero_lt_two
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hb
  simp only [pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one,
    Nat.succ_eq_add_one, Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat] at hb
  rwa [abs_neg, abs_of_nonneg (sq_nonneg t), show 1 + -(t ^ 2) = 1 - t ^ 2 by ring,
    show (t ^ 2) ^ 2 * (3 / (2 * 2)) = 3 / 4 * t ^ 4 by ring] at hb

private lemma abs_hardSphereScalarAux_sub_limit {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    |hardSphereScalarAux u - 8 / 3| ≤ 10 * u ^ 2 := by
  let δe : ℝ := Real.exp (-u ^ 2) - (1 - u ^ 2)
  let δf : ℝ := Real.sqrt Real.pi * TauCeti.Real.erf u - (2 * u - 2 / 3 * u ^ 3)
  have hδe : |δe| ≤ 3 / 4 * u ^ 4 := abs_exp_neg_sq_sub_le (by rwa [abs_of_pos hu])
  have hc2 : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2) := by fun_prop
  have hc1 : Continuous fun t : ℝ ↦ 1 - t ^ 2 := by fun_prop
  have hδf_eq : δf = 2 * ∫ t in (0 : ℝ)..u, (Real.exp (-t ^ 2) - (1 - t ^ 2)) := by
    have herf : Real.sqrt Real.pi * TauCeti.Real.erf u =
        2 * ∫ t in (0 : ℝ)..u, Real.exp (-t ^ 2) := by
      rw [TauCeti.Real.erf_def]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
    have hpoly : ∫ t in (0 : ℝ)..u, (1 - t ^ 2) = u - u ^ 3 / 3 := by
      have hsub : (∫ t in (0 : ℝ)..u, (1 - t ^ 2)) =
          (∫ _ in (0 : ℝ)..u, (1 : ℝ)) - ∫ t in (0 : ℝ)..u, t ^ 2 :=
        intervalIntegral.integral_sub intervalIntegrable_const
          ((continuous_pow 2 : Continuous fun t : ℝ ↦ t ^ 2).intervalIntegrable 0 u)
      rw [hsub, intervalIntegral.integral_const, smul_eq_mul, integral_pow 2]; norm_num
    have hsub : (∫ t in (0 : ℝ)..u, (Real.exp (-t ^ 2) - (1 - t ^ 2))) =
        (∫ t in (0 : ℝ)..u, Real.exp (-t ^ 2)) - ∫ t in (0 : ℝ)..u, (1 - t ^ 2) :=
      intervalIntegral.integral_sub (hc2.intervalIntegrable 0 u) (hc1.intervalIntegrable 0 u)
    dsimp [δf]; rw [herf, hsub, hpoly]; ring
  have hδf : |δf| ≤ 3 / 10 * u ^ 5 := by
    have h1 : |∫ t in (0 : ℝ)..u, (Real.exp (-t ^ 2) - (1 - t ^ 2))| ≤
        ∫ t in (0 : ℝ)..u, (3 / 4 * t ^ 4) :=
      (intervalIntegral.abs_integral_le_integral_abs hu.le).trans
        (intervalIntegral.integral_mono_on hu.le
          ((hc2.sub hc1).abs.intervalIntegrable 0 u)
          ((by fun_prop : Continuous fun t : ℝ ↦ 3 / 4 * t ^ 4).intervalIntegrable 0 u)
          fun t ht ↦ abs_exp_neg_sq_sub_le (by rw [abs_of_nonneg ht.1]; exact ht.2.trans hu1))
    rw [intervalIntegral.integral_const_mul, integral_pow 4] at h1
    rw [hδf_eq, abs_mul, abs_of_pos two_pos]; linarith
  have hdiff_eq : hardSphereScalarAux u - 8 / 3 =
      ((2 * u * (2 * u ^ 2 + 1)) * δe + (4 * u ^ 4 + 4 * u ^ 2 - 1) * δf +
        (4 / 3 * u ^ 5 - 8 / 3 * u ^ 7)) / (4 * u ^ 3) := by
    rw [hardSphereScalarAux_apply]; dsimp [δe, δf]; field_simp [hu.ne']; ring
  have hu2 : u ^ 2 ≤ 1 := by nlinarith
  have hu4 : u ^ 4 ≤ 1 := by nlinarith
  have hu5 : 0 ≤ u ^ 5 := pow_nonneg hu.le 5
  have h1 : |(2 * u * (2 * u ^ 2 + 1)) * δe| ≤ 5 * u ^ 5 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * u * (2 * u ^ 2 + 1))]
    have : 2 * u * (2 * u ^ 2 + 1) ≤ 6 * u := by nlinarith
    nlinarith [abs_nonneg δe]
  have h2 : |(4 * u ^ 4 + 4 * u ^ 2 - 1) * δf| ≤ 3 * u ^ 5 := by
    rw [abs_mul]
    exact (mul_le_mul (abs_le.mpr ⟨by nlinarith, by nlinarith⟩ : |4 * u ^ 4 + 4 * u ^ 2 - 1| ≤ 10)
      hδf (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have h3 : |4 / 3 * u ^ 5 - 8 / 3 * u ^ 7| ≤ 4 * u ^ 5 := by
    have hu7 : u ^ 7 ≤ u ^ 5 := by nlinarith
    exact abs_le.mpr ⟨by linarith [pow_nonneg hu.le 7], by linarith [pow_nonneg hu.le 7]⟩
  have hnum_le : |(2 * u * (2 * u ^ 2 + 1)) * δe + (4 * u ^ 4 + 4 * u ^ 2 - 1) * δf +
      (4 / 3 * u ^ 5 - 8 / 3 * u ^ 7)| ≤ 40 * u ^ 5 :=
    (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (by linarith))
  rw [hdiff_eq, abs_div, abs_of_pos (by positivity : 0 < 4 * u ^ 3), div_le_iff₀ (by positivity)]
  linarith [show 40 * u ^ 5 = 10 * u ^ 2 * (4 * u ^ 3) by ring]

/-- Small-velocity limit of `hardSphereScalarAux u` as `u → 0⁺`. -/
theorem tendsto_hardSphereScalarAux_nhdsWithin_zero :
    Tendsto hardSphereScalarAux (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (8 / 3 : ℝ)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ (((continuous_const.mul (continuous_pow 2)).continuousAt.tendsto
    |>.mono_left nhdsWithin_le_nhds).trans (by simp) :
    Tendsto (fun u : ℝ ↦ 10 * u ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0))
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with u hu_ball hu_pos
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu_pos] at hu_ball
  simpa [Real.norm_eq_abs] using abs_hardSphereScalarAux_sub_limit hu_pos hu_ball.le

/-- Continuity of `hardSphereDragFactor γ` at `ν = 0` for any `γ > 0`. -/
theorem tendsto_hardSphereDragFactor_nhds_zero {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (hardSphereDragFactor γ) (𝓝 0) (𝓝 ((8 / 3 : ℝ) * Real.pi * γ ^ 2)) := by
  have hu_tend : Tendsto (fun ν : EuclideanSpace ℝ (Fin 3) ↦ ‖ν‖ / Real.sqrt γ) (𝓝 0) (𝓝 0) := by
    simpa [norm_zero, zero_div] using ((continuous_norm : Continuous
      (fun ν : EuclideanSpace ℝ (Fin 3) ↦ ‖ν‖)).div_const (Real.sqrt γ)).continuousAt (x := 0)
      |>.tendsto
  rw [Metric.tendsto_nhds]; intro ε hε
  have hlim := (Metric.tendsto_nhds.mp tendsto_hardSphereScalarAux_nhdsWithin_zero)
    (ε / (Real.pi * γ ^ 2)) (div_pos hε (by positivity))
  rw [eventually_nhdsWithin_iff] at hlim
  filter_upwards [hu_tend.eventually hlim] with ν hν
  by_cases h0 : ν = 0
  · subst h0; simpa [hardSphereDragFactor_zero] using hε
  · rw [Real.dist_eq, hardSphereDragFactor_of_ne_zero h0,
      show Real.pi * γ ^ 2 * hardSphereScalarAux (‖ν‖ / Real.sqrt γ) - 8 / 3 * Real.pi * γ ^ 2 =
        Real.pi * γ ^ 2 * (hardSphereScalarAux (‖ν‖ / Real.sqrt γ) - 8 / 3) by ring,
      abs_mul, abs_of_pos (by positivity : 0 < Real.pi * γ ^ 2)]
    exact (mul_lt_mul_of_pos_left
      (hν (div_pos (norm_pos_iff.mpr h0) (Real.sqrt_pos.mpr hγ))) (by positivity)).trans_eq
      (mul_div_cancel₀ ε (by positivity))

end ThreeDimHardSphereIntegral

end PaperLib.Analysis.PDE.MultiSpeciesBoltzmann
