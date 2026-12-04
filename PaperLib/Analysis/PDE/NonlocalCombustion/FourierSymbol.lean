module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import TauCeti.Analysis.SpecialFunctions.Integrals.CosinePower

/-!
# Fourier Symbol and Linear Propagator of Nonlocal Operators

Pointwise, analytical, and small-frequency asymptotic theory on `ℝ` for the Fourier symbol
`W_J(ξ) = ∫ y, (cos (ξ * y) - 1) * J y` and the real Fourier propagator
`G_J(t, x) = (2π)⁻¹ ∫ ξ, exp (W_J(ξ) * t) * cos (x * ξ)` associated with symmetric nonlocal
dispersion operators `D_J[u](x) = P.V. ∫ (u(y) - u(x)) J(x - y) dy`:

1. **Nonlocal Fourier symbol (`nonlocalFourierSymbol`)**: vanishing at zero frequency, evenness,
   and global nonpositivity for nonnegative jump kernels.
2. **Elementary cosine bounds, global integrability, and continuity**: quadratic near-origin and
   bounded far-field estimates (`one_sub_cos_le_sq_div_two`, `abs_cos_sub_one_le_sq_div_two`,
   `abs_cos_sub_one_le_two`), Lebesgue integrability `integrable_cos_sub_one_mul` under finite
   second inner moment and integrable tail, and continuity `continuous_nonlocalFourierSymbol` via
   dominated convergence on bounded frequency balls.
3. **Canonical convolution and pure fractional specializations**: unit-mass integrable convolution
   identity `nonlocalFourierSymbol_of_integrable_integral_eq_one` (`W_J(ξ) = Ĵ(ξ) - 1`) and exact
   homogeneous scaling `nonlocalFourierSymbol_pure_fractional` (`W_J(ξ) = -c_s |ξ|^{2s}`) with
   strictly positive Lévy–Khintchine constant `fractionalSymbolConst`.
4. **Two-sided small-frequency asymptotics (`W_J(ξ) ≍ -|ξ|^{2s}` for `0 < s ≤ 1 / 2`)**: spatial
   scale decomposition `nonlocalFourierSymbol_split_R₀`, explicit quadratic lower bound
   `nonlocalFourierSymbol_inner_ge` on `[-R₀, R₀]`, and two-sided power-law comparison
   `exists_two_sided_nonlocalFourierSymbol_bounds` on `|ξ| ≤ 1 / R₀`, together with concrete
   intended-domain verification `exists_two_sided_bounds_pure_fractional` on the pure fractional
   kernel.
5. **Real Fourier propagator (`nonlocalLinearGreen`)**: spatial parity `nonlocalLinearGreen_neg_x`,
   origin evaluation `nonlocalLinearGreen_zero_x`, and uniform `L^∞` bound
   `abs_nonlocalLinearGreen_le`.

## Main declarations

* `PaperLib.NonlocalCombustion.nonlocalFourierSymbol`: Fourier symbol
  `∫ y, (cos (ξ * y) - 1) * J y` of a jump kernel `J : ℝ → ℝ`.
* `PaperLib.NonlocalCombustion.one_sub_cos_le_sq_div_two`,
  `PaperLib.NonlocalCombustion.abs_cos_sub_one_le_sq_div_two`,
  `PaperLib.NonlocalCombustion.abs_cos_sub_one_le_two`: quadratic and uniform bounds for
  `cos x - 1`.
* `PaperLib.NonlocalCombustion.integrable_cos_sub_one_mul`,
  `PaperLib.NonlocalCombustion.continuous_nonlocalFourierSymbol`:
  integrability of `(cos (ξ * y) - 1) * J y` and continuity of `nonlocalFourierSymbol J`.
* `PaperLib.NonlocalCombustion.nonlocalFourierSymbol_of_integrable_integral_eq_one`:
  convolution-kernel symbol reduction `W_J(ξ) = (∫ y, cos (ξ * y) * J y) - 1`.
* `PaperLib.NonlocalCombustion.fractionalSymbolConst`,
  `PaperLib.NonlocalCombustion.integrable_one_sub_cos_div_abs_rpow`,
  `PaperLib.NonlocalCombustion.fractionalSymbolConst_pos`,
  `PaperLib.NonlocalCombustion.nonlocalFourierSymbol_pure_fractional`:
  pure fractional Lévy–Khintchine constant and exact `-c_s |ξ|^{2s}` symbol identity for
  `0 < s < 1`.
* `PaperLib.NonlocalCombustion.nonlocalFourierSymbol_split_R₀`,
  `PaperLib.NonlocalCombustion.nonlocalFourierSymbol_inner_ge`,
  `PaperLib.NonlocalCombustion.exists_two_sided_nonlocalFourierSymbol_bounds`,
  `PaperLib.NonlocalCombustion.exists_two_sided_bounds_pure_fractional`: scale decomposition, inner
  quadratic estimate, and two-sided small-frequency asymptotic bounds `W_J(ξ) ≍ -|ξ|^{2s}` for
  `0 < s ≤ 1 / 2`.
* `PaperLib.NonlocalCombustion.nonlocalLinearGreen`,
  `PaperLib.NonlocalCombustion.abs_nonlocalLinearGreen_le`: real Fourier propagator (linearized
  Green's function) and uniform `L^∞` bound.
-/

public section

noncomputable section

namespace PaperLib.NonlocalCombustion

open Filter MeasureTheory Set
open scoped Pointwise Topology

/-! ### 1. Nonlocal Fourier Symbol and Basic Symmetry / Sign Properties -/

/-- The real Fourier symbol `W_J(ξ) = ∫ y, (cos (ξ * y) - 1) * J y` associated with a jump kernel
`J : ℝ → ℝ`. -/
def nonlocalFourierSymbol (J : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ∫ y : ℝ, (Real.cos (ξ * y) - 1) * J y

/-- Definitional integral formula for `nonlocalFourierSymbol`. -/
theorem nonlocalFourierSymbol_def (J : ℝ → ℝ) (ξ : ℝ) :
    nonlocalFourierSymbol J ξ = ∫ y : ℝ, (Real.cos (ξ * y) - 1) * J y := by
  rfl

/-- The nonlocal Fourier symbol vanishes at zero frequency. -/
@[simp, grind =]
theorem nonlocalFourierSymbol_zero (J : ℝ → ℝ) : nonlocalFourierSymbol J 0 = 0 := by
  simp [nonlocalFourierSymbol_def]

/-- The nonlocal Fourier symbol is an even function of the frequency `ξ`. -/
@[simp, grind =]
theorem nonlocalFourierSymbol_neg (J : ℝ → ℝ) (ξ : ℝ) :
    nonlocalFourierSymbol J (-ξ) = nonlocalFourierSymbol J ξ := by
  simp only [nonlocalFourierSymbol_def, neg_mul, Real.cos_neg]

/-- For every pointwise nonnegative kernel `J`, the Fourier symbol `nonlocalFourierSymbol J ξ` is
nonpositive at all frequencies `ξ : ℝ`. -/
theorem nonlocalFourierSymbol_nonpos {J : ℝ → ℝ} (hJ : ∀ y, 0 ≤ J y) (ξ : ℝ) :
    nonlocalFourierSymbol J ξ ≤ 0 := by
  rw [nonlocalFourierSymbol_def]
  exact integral_nonpos fun y ↦
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.cos_le_one (ξ * y))) (hJ y)

/-! ### 2. Elementary Cosine Bounds, Integrability, and Continuity -/

/-- For every real `x`, `1 - cos x ≤ x ^ 2 / 2`. -/
theorem one_sub_cos_le_sq_div_two (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

/-- For every real `x`, `|cos x - 1| ≤ x ^ 2 / 2`. -/
theorem abs_cos_sub_one_le_sq_div_two (x : ℝ) : |Real.cos x - 1| ≤ x ^ 2 / 2 := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one x))]
  exact one_sub_cos_le_sq_div_two x

/-- For every real `x`, `|cos x - 1| ≤ 2`. -/
theorem abs_cos_sub_one_le_two (x : ℝ) : |Real.cos x - 1| ≤ 2 :=
  abs_le.mpr ⟨by linarith [Real.neg_one_le_cos x], by linarith [Real.cos_le_one x]⟩

private def symbolDomBound (J : ℝ → ℝ) (R y : ℝ) : ℝ :=
  (Icc (-1 : ℝ) 1).indicator (fun z ↦ R ^ 2 / 2 * (J z * z ^ 2)) y +
    {z : ℝ | 1 < |z|}.indicator (fun z ↦ 2 * J z) y

private lemma measurableSet_one_lt_abs : MeasurableSet {y : ℝ | 1 < |y|} :=
  (isOpen_lt continuous_const continuous_abs).measurableSet

private lemma integrable_symbolDomBound {J : ℝ → ℝ}
    (hJ_inner : IntegrableOn (fun y ↦ J y * y ^ 2) (Icc (-1) 1) volume)
    (hJ_outer : IntegrableOn J {y | 1 ≤ |y|} volume) (R : ℝ) :
    Integrable (symbolDomBound J R) volume := by
  have h1 : Integrable ((Icc (-1 : ℝ) 1).indicator (fun z ↦ R ^ 2 / 2 * (J z * z ^ 2))) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (hJ_inner.const_mul (R ^ 2 / 2))
  have hsub : {z : ℝ | 1 < |z|} ⊆ {y : ℝ | 1 ≤ |y|} := fun y hy ↦ by
    rw [Set.mem_ofPred_eq] at hy ⊢
    exact hy.le
  have h2 : Integrable ({z : ℝ | 1 < |z|}.indicator (fun z ↦ 2 * J z)) volume :=
    (integrable_indicator_iff measurableSet_one_lt_abs).mpr ((hJ_outer.mono_set hsub).const_mul 2)
  exact h1.add h2

private lemma norm_cos_sub_one_mul_le_symbolDomBound {J : ℝ → ℝ} (hJ_nonneg : ∀ y, 0 ≤ J y)
    {ξ R : ℝ} (hξ : |ξ| ≤ R) (y : ℝ) :
    ‖(Real.cos (ξ * y) - 1) * J y‖ ≤ symbolDomBound J R y := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ_nonneg y)]
  by_cases hy : y ∈ Icc (-1 : ℝ) 1
  · have hy_abs : |y| ≤ 1 := abs_le.mpr hy
    have hy_not : y ∉ {z : ℝ | 1 < |z|} := by
      rw [Set.mem_ofPred_eq]; exact not_lt.mpr hy_abs
    simp only [symbolDomBound, indicator_of_mem hy, indicator_of_notMem hy_not, add_zero]
    have hξ2 : ξ ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg ξ) hξ 2
    calc
      |Real.cos (ξ * y) - 1| * J y ≤ (ξ * y) ^ 2 / 2 * J y :=
        mul_le_mul_of_nonneg_right (abs_cos_sub_one_le_sq_div_two (ξ * y)) (hJ_nonneg y)
      _ = ξ ^ 2 / 2 * (J y * y ^ 2) := by ring
      _ ≤ R ^ 2 / 2 * (J y * y ^ 2) := by
        refine mul_le_mul_of_nonneg_right (by linarith) ?_
        exact mul_nonneg (hJ_nonneg y) (sq_nonneg y)
  · have hy_gt : 1 < |y| := not_le.mp fun h ↦ hy (abs_le.mp h)
    have hy_mem : y ∈ {z : ℝ | 1 < |z|} := by rw [Set.mem_ofPred_eq]; exact hy_gt
    simp only [symbolDomBound, indicator_of_notMem hy, indicator_of_mem hy_mem, zero_add]
    exact mul_le_mul_of_nonneg_right (abs_cos_sub_one_le_two (ξ * y)) (hJ_nonneg y)

private lemma aestronglyMeasurable_cos_sub_one_mul {J : ℝ → ℝ}
    (hJ_meas : AEStronglyMeasurable J volume) (ξ : ℝ) :
    AEStronglyMeasurable (fun y ↦ (Real.cos (ξ * y) - 1) * J y) volume := by
  have hcos : Continuous fun y : ℝ ↦ Real.cos (ξ * y) - 1 := by fun_prop
  exact hcos.aestronglyMeasurable.mul hJ_meas

/-- If `J ≥ 0` is a.e. strongly measurable with integrable second moment on `[-1, 1]` and
integrable tail on `{|y| ≥ 1}`, then `y ↦ (cos (ξ * y) - 1) * J y` is Lebesgue integrable on `ℝ`
for every frequency `ξ : ℝ`. -/
theorem integrable_cos_sub_one_mul {J : ℝ → ℝ} (hJ_meas : AEStronglyMeasurable J volume)
    (hJ_nonneg : ∀ y, 0 ≤ J y)
    (hJ_inner : IntegrableOn (fun y ↦ J y * y ^ 2) (Icc (-1) 1) volume)
    (hJ_outer : IntegrableOn J {y | 1 ≤ |y|} volume) (ξ : ℝ) :
    Integrable (fun y ↦ (Real.cos (ξ * y) - 1) * J y) volume :=
  (integrable_symbolDomBound hJ_inner hJ_outer |ξ|).mono'
    (aestronglyMeasurable_cos_sub_one_mul hJ_meas ξ)
    (ae_of_all _ (norm_cos_sub_one_mul_le_symbolDomBound hJ_nonneg le_rfl))

/-- Under finite inner second moment on `[-1, 1]` and integrable outer tail on `{|y| ≥ 1}`, the
Fourier symbol `nonlocalFourierSymbol J` is continuous on `ℝ`. -/
theorem continuous_nonlocalFourierSymbol {J : ℝ → ℝ} (hJ_meas : AEStronglyMeasurable J volume)
    (hJ_nonneg : ∀ y, 0 ≤ J y)
    (hJ_inner : IntegrableOn (fun y ↦ J y * y ^ 2) (Icc (-1) 1) volume)
    (hJ_outer : IntegrableOn J {y | 1 ≤ |y|} volume) :
    Continuous (nonlocalFourierSymbol J) := by
  rw [continuous_iff_continuousAt]
  intro ξ₀
  refine continuousAt_of_dominated
    (bound := symbolDomBound J (|ξ₀| + 1)) ?_ ?_
    (integrable_symbolDomBound hJ_inner hJ_outer (|ξ₀| + 1)) ?_
  · exact Eventually.of_forall fun ξ ↦ aestronglyMeasurable_cos_sub_one_mul hJ_meas ξ
  · filter_upwards [Metric.ball_mem_nhds ξ₀ zero_lt_one] with ξ hξ
    have hξ_le : |ξ| ≤ |ξ₀| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hξ
      linarith [abs_sub_abs_le_abs_sub ξ ξ₀]
    exact ae_of_all _ (norm_cos_sub_one_mul_le_symbolDomBound hJ_nonneg hξ_le)
  · refine ae_of_all _ fun y ↦ ?_
    exact (by fun_prop : Continuous fun ξ : ℝ ↦ (Real.cos (ξ * y) - 1) * J y).continuousAt

/-! ### 3. Canonical Convolution and Pure Fractional Specializations -/

/-- For an integrable kernel `J` of unit total mass `∫ y, J y = 1`, the Fourier symbol simplifies
to `(∫ y, cos (ξ * y) * J y) - 1`. -/
theorem nonlocalFourierSymbol_of_integrable_integral_eq_one {J : ℝ → ℝ}
    (hJ : Integrable J volume) (hJ_mass : ∫ y, J y = 1) (ξ : ℝ) :
    nonlocalFourierSymbol J ξ = (∫ y, Real.cos (ξ * y) * J y) - 1 := by
  have hcos_meas : Continuous fun y : ℝ ↦ Real.cos (ξ * y) := by fun_prop
  have hcosJ : Integrable (fun y ↦ Real.cos (ξ * y) * J y) volume := by
    refine hJ.norm.mono' (hcos_meas.aestronglyMeasurable.mul hJ.aestronglyMeasurable) ?_
    exact ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg (J y)) (Real.abs_cos_le_one _)
  have heq : (fun y ↦ (Real.cos (ξ * y) - 1) * J y) =
      fun y ↦ Real.cos (ξ * y) * J y - J y := by
    funext y; ring
  rw [nonlocalFourierSymbol_def, heq, integral_sub hcosJ hJ, hJ_mass]

/-- The normalization constant `∫ u, (1 - cos u) / |u| ^ (1 + 2 * s)` appearing in the Fourier
symbol of the one-dimensional fractional Laplacian kernel `|y| ^ (-(1 + 2 * s))`. -/
def fractionalSymbolConst (s : ℝ) : ℝ :=
  ∫ u : ℝ, (1 - Real.cos u) / |u| ^ (1 + 2 * s)

/-- Definitional integral formula for `fractionalSymbolConst`. -/
theorem fractionalSymbolConst_def (s : ℝ) :
    fractionalSymbolConst s = ∫ u : ℝ, (1 - Real.cos u) / |u| ^ (1 + 2 * s) := by
  rfl

private lemma integrable_and_integral_even_of_integrableOn_Ioi {f : ℝ → ℝ}
    (hf_even : ∀ x, f (-x) = f x) (hf_ioi : IntegrableOn f (Ioi 0) volume) :
    Integrable f volume ∧ ∫ x : ℝ, f x = 2 * ∫ x in Ioi (0 : ℝ), f x := by
  have hf_ioi_neg0 : IntegrableOn f (Ioi (-0)) volume := by
    simpa only [neg_zero] using hf_ioi
  have hf_iio : IntegrableOn f (Iio 0) volume := by
    refine hf_ioi_neg0.comp_neg_Iio.congr_fun (fun x _ ↦ ?_) measurableSet_Iio
    exact hf_even x
  have hf_iic : IntegrableOn f (Iic 0) volume :=
    Iff.mpr integrableOn_Iic_iff_integrableOn_Iio hf_iio
  have hf_int : Integrable f volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hf_iic.union hf_ioi
  refine ⟨hf_int, ?_⟩
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hf_iic hf_ioi]
  have hsymm : ∫ x in Iic (0 : ℝ), f x = ∫ x in Ioi (0 : ℝ), f x := by
    have h := integral_comp_neg_Ioi (E := ℝ) (c := (0 : ℝ)) (f := f)
    simpa only [neg_zero, hf_even] using h.symm
  rw [hsymm, two_mul]

private lemma integrableOn_Ioi_one_sub_cos_div_abs_rpow {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ξ : ℝ) :
    IntegrableOn (fun u : ℝ ↦ (1 - Real.cos (ξ * u)) / |u| ^ (1 + 2 * s)) (Ioi 0) volume := by
  have h := TauCeti.integrableOn_rpow_neg_mul_one_sub_cos (q := 2 * s) (t := ξ)
    (by linarith) (by linarith)
  refine h.congr_fun (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [abs_of_pos hu, div_eq_mul_inv, ← Real.rpow_neg hu.le]
  ring_nf

private lemma integral_Ioi_one_sub_cos_div_abs_rpow {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ξ : ℝ) :
    ∫ u in Ioi (0 : ℝ), (1 - Real.cos (ξ * u)) / |u| ^ (1 + 2 * s) =
      |ξ| ^ (2 * s) *
        (Real.pi / (2 * Real.Gamma (2 * s + 1) * Real.sin (Real.pi * (2 * s) / 2))) := by
  rw [← TauCeti.integral_Ioi_rpow_neg_mul_one_sub_cos (q := 2 * s) (by linarith) (by linarith) ξ]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  rw [abs_of_pos hu, div_eq_mul_inv, ← Real.rpow_neg hu.le]
  ring_nf

/-- For `0 < s < 1`, the singular Lévy–Khintchine integrand `u ↦ (1 - cos u) / |u| ^ (1 + 2 * s)`
is Lebesgue integrable over `ℝ`. -/
theorem integrable_one_sub_cos_div_abs_rpow {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Integrable (fun u : ℝ ↦ (1 - Real.cos u) / |u| ^ (1 + 2 * s)) volume := by
  refine (integrable_and_integral_even_of_integrableOn_Ioi
    (fun u ↦ by simp [Real.cos_neg]) ?_).1
  simpa only [one_mul] using integrableOn_Ioi_one_sub_cos_div_abs_rpow hs0 hs1 1

private lemma fractionalSymbolConst_eq_closed_form {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    fractionalSymbolConst s =
      Real.pi / (Real.Gamma (2 * s + 1) * Real.sin (Real.pi * s)) := by
  have heven := integrable_and_integral_even_of_integrableOn_Ioi
    (f := fun u : ℝ ↦ (1 - Real.cos (1 * u)) / |u| ^ (1 + 2 * s))
    (fun u ↦ by simp [Real.cos_neg]) (integrableOn_Ioi_one_sub_cos_div_abs_rpow hs0 hs1 1)
  have h1 : fractionalSymbolConst s =
      2 * ∫ u in Ioi (0 : ℝ), (1 - Real.cos (1 * u)) / |u| ^ (1 + 2 * s) := by
    simpa only [fractionalSymbolConst_def, one_mul] using heven.2
  rw [h1, integral_Ioi_one_sub_cos_div_abs_rpow hs0 hs1 1, abs_one, Real.one_rpow, one_mul]
  have harg : Real.pi * (2 * s) / 2 = Real.pi * s := by ring
  rw [harg]
  ring

/-- For `0 < s < 1`, the fractional symbol constant `fractionalSymbolConst s` is strictly
positive. -/
theorem fractionalSymbolConst_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    0 < fractionalSymbolConst s := by
  rw [fractionalSymbolConst_eq_closed_form hs0 hs1]
  have hGamma : 0 < Real.Gamma (2 * s + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hsin : 0 < Real.sin (Real.pi * s) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs0)
      (mul_lt_of_lt_one_right Real.pi_pos hs1)
  exact div_pos Real.pi_pos (mul_pos hGamma hsin)

/-- For `0 < s < 1`, the Fourier symbol of the pure fractional kernel
`y ↦ if y = 0 then 0 else |y| ^ (-(1 + 2 * s))` equals `-fractionalSymbolConst s * |ξ| ^ (2 * s)`
for every `ξ : ℝ`. -/
theorem nonlocalFourierSymbol_pure_fractional {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ξ : ℝ) :
    nonlocalFourierSymbol (fun y ↦ if y = 0 then 0 else |y| ^ (-(1 + 2 * s))) ξ =
      -fractionalSymbolConst s * |ξ| ^ (2 * s) := by
  have hfun : (fun y : ℝ ↦ (Real.cos (ξ * y) - 1) *
      (if y = 0 then 0 else |y| ^ (-(1 + 2 * s)))) =
        fun y ↦ -((1 - Real.cos (ξ * y)) / |y| ^ (1 + 2 * s)) := by
    funext y
    by_cases hy : y = 0
    · simp [hy]
    · simp only [hy, ↓reduceIte, Real.rpow_neg (abs_nonneg y), div_eq_mul_inv]
      ring
  rw [nonlocalFourierSymbol_def, hfun, integral_neg]
  have heven := integrable_and_integral_even_of_integrableOn_Ioi
    (f := fun y : ℝ ↦ (1 - Real.cos (ξ * y)) / |y| ^ (1 + 2 * s))
    (fun y ↦ by simp [mul_neg, Real.cos_neg])
    (integrableOn_Ioi_one_sub_cos_div_abs_rpow hs0 hs1 ξ)
  rw [heven.2, integral_Ioi_one_sub_cos_div_abs_rpow hs0 hs1 ξ,
    fractionalSymbolConst_eq_closed_form hs0 hs1]
  have harg : Real.pi * (2 * s) / 2 = Real.pi * s := by ring
  rw [harg]
  ring

/-! ### 4. Two-Sided Small-Frequency Asymptotics (`W_J(ξ) ≍ -|ξ|^{2s}`) -/

private lemma integrableOn_abs_ge_one_div_rpow {s : ℝ} (hs0 : 0 < s) :
    IntegrableOn (fun y : ℝ ↦ 1 / |y| ^ (1 + 2 * s)) {y | 1 ≤ |y|} volume := by
  have hioi_raw : IntegrableOn (fun y : ℝ ↦ y ^ (-(1 + 2 * s))) (Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  have hioi : IntegrableOn (fun y : ℝ ↦ 1 / |y| ^ (1 + 2 * s)) (Ioi 1) volume := by
    refine hioi_raw.congr_fun (fun y (hy : 1 < y) ↦ ?_) measurableSet_Ioi
    dsimp only
    have hy0 : 0 < y := zero_lt_one.trans hy
    rw [abs_of_pos hy0, one_div, Real.rpow_neg hy0.le]
  have hici : IntegrableOn (fun y : ℝ ↦ 1 / |y| ^ (1 + 2 * s)) (Ici 1) volume :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hioi
  have hiic : IntegrableOn (fun y : ℝ ↦ 1 / |y| ^ (1 + 2 * s)) (Iic (-1)) volume := by
    have hioi_neg : IntegrableOn (fun y : ℝ ↦ 1 / |y| ^ (1 + 2 * s)) (Ioi (-(-1))) volume := by
      simpa only [neg_neg] using hioi
    have hiio : IntegrableOn (fun y : ℝ ↦ 1 / |y| ^ (1 + 2 * s)) (Iio (-1)) volume := by
      refine hioi_neg.comp_neg_Iio.congr_fun (fun y _ ↦ ?_) measurableSet_Iio
      dsimp only
      rw [abs_neg]
    exact Iff.mpr integrableOn_Iic_iff_integrableOn_Iio hiio
  have hset : {y : ℝ | 1 ≤ |y|} = Iic (-1) ∪ Ici 1 := by
    ext y
    simp only [Set.mem_ofPred_eq, mem_union, mem_Iic, mem_Ici, le_abs]
    constructor <;> intro h <;> rcases h with h | h
    · exact Or.inr h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
    · exact Or.inl h
  rw [hset]
  exact hiic.union hici

private lemma integrableOn_outer_of_upper {s J₀ : ℝ} {J : ℝ → ℝ} (hs0 : 0 < s)
    (hJ_meas : AEStronglyMeasurable J volume) (hJ_nonneg : ∀ y, 0 ≤ J y)
    (hJ_upper : ∀ y, 1 ≤ |y| → J y ≤ J₀ / |y| ^ (1 + 2 * s)) :
    IntegrableOn J {y | 1 ≤ |y|} volume := by
  have hdom : IntegrableOn (fun y : ℝ ↦ J₀ * (1 / |y| ^ (1 + 2 * s))) {y | 1 ≤ |y|} volume :=
    (integrableOn_abs_ge_one_div_rpow hs0).const_mul J₀
  have hmeas_set : MeasurableSet {y : ℝ | 1 ≤ |y|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  refine hdom.mono' hJ_meas.restrict ?_
  filter_upwards [ae_restrict_mem hmeas_set] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (hJ_nonneg y), mul_one_div]
  exact hJ_upper y hy

/-- Spatial scale decomposition of `nonlocalFourierSymbol J ξ` at any cutoff scale `R₀ : ℝ` into
the inner integral over `[-R₀, R₀]` and the outer tail integral over `{|y| > R₀}`. -/
theorem nonlocalFourierSymbol_split_R₀ {s J₀ : ℝ} {J : ℝ → ℝ} (hs0 : 0 < s)
    (hJ_meas : AEStronglyMeasurable J volume) (hJ_nonneg : ∀ y, 0 ≤ J y)
    (hJ_inner : IntegrableOn (fun y ↦ J y * y ^ 2) (Icc (-1) 1) volume)
    (hJ_upper : ∀ y, 1 ≤ |y| → J y ≤ J₀ / |y| ^ (1 + 2 * s)) (R₀ ξ : ℝ) :
    nonlocalFourierSymbol J ξ =
      (∫ y in Icc (-R₀) R₀, (Real.cos (ξ * y) - 1) * J y) +
        ∫ y in {y | R₀ < |y|}, (Real.cos (ξ * y) - 1) * J y := by
  have hJ_outer := integrableOn_outer_of_upper hs0 hJ_meas hJ_nonneg hJ_upper
  have hint := integrable_cos_sub_one_mul hJ_meas hJ_nonneg hJ_inner hJ_outer ξ
  have hunion : Icc (-R₀) R₀ ∪ {y : ℝ | R₀ < |y|} = univ := by
    ext y
    simp only [mem_union, mem_Icc, Set.mem_ofPred_eq, mem_univ, iff_true]
    rcases le_or_gt |y| R₀ with h | h
    · exact Or.inl (abs_le.mp h)
    · exact Or.inr h
  have hdisj : Disjoint (Icc (-R₀) R₀) {y : ℝ | R₀ < |y|} :=
    Set.disjoint_left.mpr fun y hy1 hy2 ↦ not_lt_of_ge (abs_le.mpr hy1) hy2
  have hmeas_out : MeasurableSet {y : ℝ | R₀ < |y|} :=
    (isOpen_lt continuous_const continuous_abs).measurableSet
  rw [nonlocalFourierSymbol_def, ← setIntegral_univ, ← hunion]
  exact setIntegral_union hdisj hmeas_out hint.integrableOn hint.integrableOn

private lemma integrableOn_annulus_right {s J₀ : ℝ} {J : ℝ → ℝ} (R₀ : ℝ)
    (hJ_meas : AEStronglyMeasurable J volume) (hJ_nonneg : ∀ y, 0 ≤ J y)
    (hJ_upper : ∀ y, 1 ≤ |y| → J y ≤ J₀ / |y| ^ (1 + 2 * s)) :
    IntegrableOn (fun y ↦ J y * y ^ 2) (Ioc 1 R₀) volume ∧
      IntegrableOn (fun y ↦ J₀ * y ^ (1 - 2 * s)) (Ioc 1 R₀) volume := by
  have hpow : IntegrableOn (fun y : ℝ ↦ J₀ * y ^ (1 - 2 * s)) (Ioc 1 R₀) volume := by
    refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Ioc_subset_Icc_self
    refine continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun y hy ↦ ?_)
    left; linarith [hy.1]
  refine ⟨?_, hpow⟩
  have hmeas : AEStronglyMeasurable (fun y ↦ J y * y ^ 2) (volume.restrict (Ioc 1 R₀)) :=
    hJ_meas.restrict.mul (by fun_prop : Continuous fun y : ℝ ↦ y ^ 2).aestronglyMeasurable
  refine hpow.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  have hy1 : 1 ≤ |y| := by rw [abs_of_pos (zero_lt_one.trans hy.1)]; exact hy.1.le
  have hy0 : 0 < y := zero_lt_one.trans hy.1
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hJ_nonneg y) (sq_nonneg y))]
  calc
    J y * y ^ 2 ≤ (J₀ / |y| ^ (1 + 2 * s)) * y ^ 2 :=
      mul_le_mul_of_nonneg_right (hJ_upper y hy1) (sq_nonneg y)
    _ = J₀ * y ^ (1 - 2 * s) := by
      rw [abs_of_pos hy0, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hy0.le,
        ← Real.rpow_natCast y 2, ← Real.rpow_add hy0]
      congr 2; ring

private lemma integral_sq_moment_Ioc_le {s J₀ R₀ : ℝ} {J : ℝ → ℝ}
    (hs1 : s ≤ 1 / 2) (hJ₀ : 0 < J₀) (hR₀ : 1 ≤ R₀)
    (hJ_meas : AEStronglyMeasurable J volume) (hJ_nonneg : ∀ y, 0 ≤ J y)
    (hJ_upper : ∀ y, 1 ≤ |y| → J y ≤ J₀ / |y| ^ (1 + 2 * s)) :
    ∫ y in Ioc 1 R₀, J y * y ^ 2 ≤ J₀ * R₀ ^ (2 - 2 * s) / (2 - 2 * s) := by
  obtain ⟨hintJ, hintP⟩ := integrableOn_annulus_right R₀ hJ_meas hJ_nonneg hJ_upper
  have hmono : ∫ y in Ioc 1 R₀, J y * y ^ 2 ≤ ∫ y in Ioc 1 R₀, J₀ * y ^ (1 - 2 * s) := by
    refine setIntegral_mono_on hintJ hintP measurableSet_Ioc fun y hy ↦ ?_
    have hy0 : 0 < y := zero_lt_one.trans hy.1
    have hy1 : 1 ≤ |y| := by rw [abs_of_pos hy0]; exact hy.1.le
    calc
      J y * y ^ 2 ≤ (J₀ / |y| ^ (1 + 2 * s)) * y ^ 2 :=
        mul_le_mul_of_nonneg_right (hJ_upper y hy1) (sq_nonneg y)
      _ = J₀ * y ^ (1 - 2 * s) := by
        rw [abs_of_pos hy0, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hy0.le,
          ← Real.rpow_natCast y 2, ← Real.rpow_add hy0]
        congr 2; ring
  have heval : ∫ y in Ioc 1 R₀, J₀ * y ^ (1 - 2 * s) =
      J₀ * (R₀ ^ (2 - 2 * s) - 1) / (2 - 2 * s) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hR₀,
      integral_rpow (Or.inl (by linarith))]
    have hexp : 1 - 2 * s + 1 = 2 - 2 * s := by ring
    rw [hexp, Real.one_rpow]
    ring
  have hsub : J₀ * (R₀ ^ (2 - 2 * s) - 1) / (2 - 2 * s) ≤
      J₀ * R₀ ^ (2 - 2 * s) / (2 - 2 * s) := by
    have hden : 0 < 2 - 2 * s := by linarith
    exact div_le_div_of_nonneg_right (by linarith) hden.le
  exact hmono.trans (heval.trans_le hsub)

/-- Explicit quadratic lower bound on the inner integral `∫ y in [-R₀, R₀], (cos (ξ * y) - 1) * J y`
under finite second moment on `[-1, 1]` and fractional upper bound on `{|y| ≥ 1}`. -/
theorem nonlocalFourierSymbol_inner_ge {s J₀ J₁ R₀ : ℝ} {J : ℝ → ℝ}
    (hs1 : s ≤ 1 / 2) (hJ₀ : 0 < J₀) (hR₀ : 1 ≤ R₀)
    (hJ_meas : AEStronglyMeasurable J volume) (hJ_nonneg : ∀ y, 0 ≤ J y)
    (hJ_inner : IntegrableOn (fun y ↦ J y * y ^ 2) (Icc (-1) 1) volume)
    (hJ_mom : ∫ y in Icc (-1) 1, J y * y ^ 2 ≤ 2 * J₁)
    (hJ_upper : ∀ y, 1 ≤ |y| → J y ≤ J₀ / |y| ^ (1 + 2 * s)) (ξ : ℝ) :
    -(J₁ + J₀ * R₀ ^ (2 - 2 * s) / (2 - 2 * s)) * ξ ^ 2 ≤
      ∫ y in Icc (-R₀) R₀, (Real.cos (ξ * y) - 1) * J y := by
  have h_right_int := (integrableOn_annulus_right R₀ hJ_meas hJ_nonneg hJ_upper).1
  have h_right_le := integral_sq_moment_Ioc_le hs1 hJ₀ hR₀ hJ_meas hJ_nonneg hJ_upper
  have hJ_sym_meas : AEStronglyMeasurable (fun y ↦ J (-y)) volume :=
    hJ_meas.comp_quasiMeasurePreserving
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving
  have hJ_sym_nonneg : ∀ y, 0 ≤ J (-y) := fun y ↦ hJ_nonneg (-y)
  have hJ_sym_upper : ∀ y, 1 ≤ |y| → J (-y) ≤ J₀ / |y| ^ (1 + 2 * s) := fun y hy ↦ by
    simpa only [abs_neg] using hJ_upper (-y) (by simpa only [abs_neg] using hy)
  have hpre_ioc : (fun y : ℝ ↦ -y) ⁻¹' Ioc 1 R₀ = Ico (-R₀) (-1) := by
    ext y
    simp only [mem_preimage, mem_Ioc, mem_Ico]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have h_left_ioc_int : IntegrableOn (fun y ↦ J y * y ^ 2) (Ico (-R₀) (-1)) volume := by
    have h1 := (integrableOn_annulus_right R₀ hJ_sym_meas hJ_sym_nonneg hJ_sym_upper).1
    have h2 : IntegrableOn (fun y ↦ J (-(-y)) * (-y) ^ 2) (Ico (-R₀) (-1)) volume := by
      rw [← hpre_ioc]
      exact (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding |>.mpr h1
    simpa only [neg_neg, even_two.neg_pow] using h2
  have h_left_le : ∫ y in Ico (-R₀) (-1), J y * y ^ 2 ≤
      J₀ * R₀ ^ (2 - 2 * s) / (2 - 2 * s) := by
    have h1 := integral_sq_moment_Ioc_le hs1 hJ₀ hR₀ hJ_sym_meas hJ_sym_nonneg hJ_sym_upper
    have heq : ∫ y in Ico (-R₀) (-1), J y * y ^ 2 = ∫ y in Ioc 1 R₀, J (-y) * y ^ 2 := by
      have hmp := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding (fun y ↦ J (-y) * y ^ 2) (Ioc 1 R₀)
      rw [hpre_ioc] at hmp
      simpa only [neg_neg, even_two.neg_pow] using hmp
    exact heq.trans_le h1
  have hunion1 : Ico (-R₀) (-1) ∪ Icc (-1) 1 = Icc (-R₀) 1 :=
    Ico_union_Icc_eq_Icc (by linarith) (by norm_num)
  have hunion2 : Icc (-R₀) 1 ∪ Ioc 1 R₀ = Icc (-R₀) R₀ :=
    Icc_union_Ioc_eq_Icc (by linarith) hR₀
  have hdisj1 : Disjoint (Ico (-R₀) (-1)) (Icc (-1) 1) :=
    Set.disjoint_left.mpr fun _ hy1 hy2 ↦ hy1.2.not_ge hy2.1
  have hdisj2 : Disjoint (Icc (-R₀) 1) (Ioc 1 R₀) :=
    Set.disjoint_left.mpr fun _ hy1 hy2 ↦ hy2.1.not_ge hy1.2
  have hint_icc1 : IntegrableOn (fun y ↦ J y * y ^ 2) (Icc (-R₀) 1) volume := by
    rw [← hunion1]; exact h_left_ioc_int.union hJ_inner
  have hint_all : IntegrableOn (fun y ↦ J y * y ^ 2) (Icc (-R₀) R₀) volume := by
    rw [← hunion2]; exact hint_icc1.union h_right_int
  have hmom_all : ∫ y in Icc (-R₀) R₀, J y * y ^ 2 ≤
      2 * (J₁ + J₀ * R₀ ^ (2 - 2 * s) / (2 - 2 * s)) := by
    rw [← hunion2, setIntegral_union hdisj2 measurableSet_Ioc hint_icc1 h_right_int,
      ← hunion1, setIntegral_union hdisj1 measurableSet_Icc h_left_ioc_int hJ_inner]
    linarith
  have hcos_int : IntegrableOn (fun y ↦ (Real.cos (ξ * y) - 1) * J y) (Icc (-R₀) R₀) volume := by
    refine (hint_all.const_mul (ξ ^ 2 / 2)).mono'
      (aestronglyMeasurable_cos_sub_one_mul hJ_meas ξ).restrict ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ_nonneg y)]
    calc
      |Real.cos (ξ * y) - 1| * J y ≤ (ξ * y) ^ 2 / 2 * J y :=
        mul_le_mul_of_nonneg_right (abs_cos_sub_one_le_sq_div_two (ξ * y)) (hJ_nonneg y)
      _ = ξ ^ 2 / 2 * (J y * y ^ 2) := by ring
  have hdom_int : IntegrableOn (fun y ↦ -(ξ ^ 2 / 2) * (J y * y ^ 2)) (Icc (-R₀) R₀) volume :=
    hint_all.const_mul (-(ξ ^ 2 / 2))
  have hcmp : ∫ y in Icc (-R₀) R₀, -(ξ ^ 2 / 2) * (J y * y ^ 2) ≤
      ∫ y in Icc (-R₀) R₀, (Real.cos (ξ * y) - 1) * J y := by
    refine setIntegral_mono_on hdom_int hcos_int measurableSet_Icc fun y _ ↦ ?_
    have hcos := one_sub_cos_le_sq_div_two (ξ * y)
    have h1 : -((ξ * y) ^ 2 / 2) ≤ Real.cos (ξ * y) - 1 := by linarith
    calc
      -(ξ ^ 2 / 2) * (J y * y ^ 2) = -((ξ * y) ^ 2 / 2) * J y := by ring
      _ ≤ (Real.cos (ξ * y) - 1) * J y := mul_le_mul_of_nonneg_right h1 (hJ_nonneg y)
  rw [integral_const_mul] at hcmp
  have hmul : -(J₁ + J₀ * R₀ ^ (2 - 2 * s) / (2 - 2 * s)) * ξ ^ 2 ≤
      -(ξ ^ 2 / 2) * ∫ y in Icc (-R₀) R₀, J y * y ^ 2 := by
    have h2 : ξ ^ 2 / 2 * ∫ y in Icc (-R₀) R₀, J y * y ^ 2 ≤
        ξ ^ 2 / 2 * (2 * (J₁ + J₀ * R₀ ^ (2 - 2 * s) / (2 - 2 * s))) :=
      mul_le_mul_of_nonneg_left hmom_all (by positivity)
    linarith
  exact hmul.trans hcmp

private lemma setIntegral_one_lt_abs_one_sub_cos_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    0 < ∫ u in {u : ℝ | 1 < |u|}, (1 - Real.cos u) / |u| ^ (1 + 2 * s) := by
  let a : ℝ := Real.pi * (3 / 4)
  let b : ℝ := Real.pi
  have hab : a < b := by
    dsimp [a, b]
    linarith [Real.pi_pos]
  have ha1 : 1 < a := by
    dsimp [a]
    linarith [Real.two_le_pi]
  have hsub : Icc a b ⊆ {u : ℝ | 1 < |u|} := fun u hu ↦ by
    rw [Set.mem_ofPred_eq]
    have hu_pos : 0 < u := by linarith [hu.1]
    rw [abs_of_pos hu_pos]
    linarith [hu.1]
  have hint_all := integrable_one_sub_cos_div_abs_rpow hs0 hs1
  have hnonneg : 0 ≤ᵐ[volume.restrict {u : ℝ | 1 < |u|}]
      fun u : ℝ ↦ (1 - Real.cos u) / |u| ^ (1 + 2 * s) :=
    ae_of_all _ fun u ↦ div_nonneg (sub_nonneg.mpr (Real.cos_le_one u))
      (Real.rpow_nonneg (abs_nonneg u) _)
  have hmono_set : ∫ u in Icc a b, (1 - Real.cos u) / |u| ^ (1 + 2 * s) ≤
      ∫ u in {u : ℝ | 1 < |u|}, (1 - Real.cos u) / |u| ^ (1 + 2 * s) :=
    setIntegral_mono_set hint_all.integrableOn hnonneg hsub.eventuallySubset
  let c : ℝ := 1 / b ^ (1 + 2 * s)
  have hc_pos : 0 < c := div_pos one_pos (Real.rpow_pos_of_pos Real.pi_pos _)
  have hconst_le : ∫ _ in Icc a b, c ≤
      ∫ u in Icc a b, (1 - Real.cos u) / |u| ^ (1 + 2 * s) := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      hint_all.integrableOn measurableSet_Icc fun u hu ↦ ?_
    have hu_pos : 0 < u := by linarith [hu.1]
    have hcos_neg : Real.cos u < 0 := by
      refine Real.cos_neg_of_pi_div_two_lt_of_lt ?_ ?_
      · dsimp [a] at hu; linarith [hu.1, Real.pi_pos]
      · dsimp [b] at hu; linarith [hu.2, Real.pi_pos]
    have hnum : 1 ≤ 1 - Real.cos u := by linarith
    have hden : |u| ^ (1 + 2 * s) ≤ b ^ (1 + 2 * s) := by
      rw [abs_of_pos hu_pos]
      exact Real.rpow_le_rpow hu_pos.le hu.2 (by positivity)
    calc
      c = 1 / b ^ (1 + 2 * s) := rfl
      _ ≤ 1 / |u| ^ (1 + 2 * s) :=
        one_div_le_one_div_of_le (Real.rpow_pos_of_pos (abs_pos.mpr hu_pos.ne') _) hden
      _ ≤ (1 - Real.cos u) / |u| ^ (1 + 2 * s) :=
        div_le_div_of_nonneg_right hnum (Real.rpow_nonneg (abs_nonneg u) _)
  have hconst_pos : 0 < ∫ _ in Icc a b, c := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le hab.le, smul_eq_mul]
    exact mul_pos (sub_pos.mpr hab) hc_pos
  exact hconst_pos.trans_le (hconst_le.trans hmono_set)

private def pureFracKernel (s y : ℝ) : ℝ :=
  if y = 0 then 0 else |y| ^ (-(1 + 2 * s))

private lemma cos_sub_one_mul_pureFracKernel_eq {s ξ : ℝ} (hξ0 : ξ ≠ 0) (y : ℝ) :
    (Real.cos (ξ * y) - 1) * pureFracKernel s y =
      -(|ξ| ^ (1 + 2 * s) * ((1 - Real.cos (ξ * y)) / |ξ * y| ^ (1 + 2 * s))) := by
  by_cases hy : y = 0
  · simp [pureFracKernel, hy]
  · have hξy : 0 < |ξ| ^ (1 + 2 * s) := Real.rpow_pos_of_pos (abs_pos.mpr hξ0) _
    simp only [pureFracKernel, hy, ↓reduceIte, abs_mul,
      Real.mul_rpow (abs_nonneg ξ) (abs_nonneg y), Real.rpow_neg (abs_nonneg y)]
    field_simp [hξy.ne']
    ring

private lemma integrable_cos_sub_one_mul_pureFracKernel {s ξ : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hξ0 : ξ ≠ 0) :
    Integrable (fun y ↦ (Real.cos (ξ * y) - 1) * pureFracKernel s y) volume := by
  let f : ℝ → ℝ := fun u ↦ (1 - Real.cos u) / |u| ^ (1 + 2 * s)
  have hf_int : Integrable f volume := integrable_one_sub_cos_div_abs_rpow hs0 hs1
  have hcomp : Integrable (fun y ↦ f (ξ • y)) volume :=
    (integrable_comp_smul_iff volume f hξ0).mpr hf_int
  have h1 := (hcomp.const_mul (|ξ| ^ (1 + 2 * s))).neg
  refine h1.congr (ae_of_all _ fun y ↦ ?_)
  simpa only [Pi.neg_apply, smul_eq_mul, f] using (cos_sub_one_mul_pureFracKernel_eq hξ0 y).symm

private lemma setIntegral_outer_ge_pure_fractional {s J₀ R₀ : ℝ} {J : ℝ → ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hJ₀ : 0 < J₀) (hR₀ : 1 ≤ R₀)
    (hint_J : ∀ ξ, Integrable (fun y ↦ (Real.cos (ξ * y) - 1) * J y) volume)
    (hJ_upper : ∀ y, 1 ≤ |y| → J y ≤ J₀ / |y| ^ (1 + 2 * s))
    {ξ : ℝ} (hξ0 : ξ ≠ 0) :
    -J₀ * fractionalSymbolConst s * |ξ| ^ (2 * s) ≤
      ∫ y in {y | R₀ < |y|}, (Real.cos (ξ * y) - 1) * J y := by
  have hmeas_R₀ : MeasurableSet {y : ℝ | R₀ < |y|} :=
    (isOpen_lt continuous_const continuous_abs).measurableSet
  have hfrac_int := integrable_cos_sub_one_mul_pureFracKernel hs0 hs1 hξ0
  have houter_cmp : ∫ y in {y | R₀ < |y|}, J₀ * ((Real.cos (ξ * y) - 1) * pureFracKernel s y) ≤
      ∫ y in {y | R₀ < |y|}, (Real.cos (ξ * y) - 1) * J y := by
    refine setIntegral_mono_on (hfrac_int.integrableOn.const_mul J₀) (hint_J ξ).integrableOn
      hmeas_R₀ fun y (hy : R₀ < |y|) ↦ ?_
    have hy1 : 1 ≤ |y| := hR₀.trans hy.le
    have hy0 : y ≠ 0 := fun h ↦ by simp [h] at hy1; linarith
    have hJ_le : J y ≤ J₀ * pureFracKernel s y := by
      simp only [pureFracKernel, hy0, ↓reduceIte, Real.rpow_neg (abs_nonneg y)]
      simpa [div_eq_mul_inv] using hJ_upper y hy1
    have hcos_nonpos : Real.cos (ξ * y) - 1 ≤ 0 := sub_nonpos.mpr (Real.cos_le_one _)
    calc
      J₀ * ((Real.cos (ξ * y) - 1) * pureFracKernel s y) =
          (Real.cos (ξ * y) - 1) * (J₀ * pureFracKernel s y) := by ring
      _ ≤ (Real.cos (ξ * y) - 1) * J y := mul_le_mul_of_nonpos_left hJ_le hcos_nonpos
  have hfrac_set_ge : ∫ y, (Real.cos (ξ * y) - 1) * pureFracKernel s y ≤
      ∫ y in {y | R₀ < |y|}, (Real.cos (ξ * y) - 1) * pureFracKernel s y := by
    have hneg_le : ∫ y in {y | R₀ < |y|}, -((Real.cos (ξ * y) - 1) * pureFracKernel s y) ≤
        ∫ y, -((Real.cos (ξ * y) - 1) * pureFracKernel s y) := by
      refine setIntegral_le_integral hfrac_int.neg (ae_of_all _ fun y ↦ ?_)
      simp only [Pi.zero_apply]
      have hJ_frac_nonneg : 0 ≤ pureFracKernel s y := by
        dsimp [pureFracKernel]; split_ifs <;> positivity
      have hcos_nonpos : Real.cos (ξ * y) - 1 ≤ 0 := sub_nonpos.mpr (Real.cos_le_one _)
      linarith [mul_nonpos_of_nonpos_of_nonneg hcos_nonpos hJ_frac_nonneg]
    rw [integral_neg, integral_neg] at hneg_le
    linarith
  have hpure := nonlocalFourierSymbol_pure_fractional hs0 hs1 ξ
  rw [nonlocalFourierSymbol_def] at hpure
  have hpure' : ∫ y, (Real.cos (ξ * y) - 1) * pureFracKernel s y =
      -fractionalSymbolConst s * |ξ| ^ (2 * s) := hpure
  rw [integral_const_mul] at houter_cmp
  have hm := mul_le_mul_of_nonneg_left (hpure'.symm.trans_le hfrac_set_ge) hJ₀.le
  linarith

private lemma setIntegral_outer_le_scaled {s J₀ R₀ : ℝ} {J : ℝ → ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hJ₀ : 0 < J₀) (hR₀ : 1 ≤ R₀)
    (hint_J : ∀ ξ, Integrable (fun y ↦ (Real.cos (ξ * y) - 1) * J y) volume)
    (hJ_lower : ∀ y, R₀ ≤ |y| → J₀⁻¹ / |y| ^ (1 + 2 * s) ≤ J y)
    {ξ : ℝ} (hξ0 : ξ ≠ 0) (hξR : |ξ| ≤ 1 / R₀) :
    ∫ y in {y | R₀ < |y|}, (Real.cos (ξ * y) - 1) * J y ≤
      -(J₀⁻¹ * ∫ u in {u : ℝ | 1 < |u|}, (1 - Real.cos u) / |u| ^ (1 + 2 * s)) *
        |ξ| ^ (2 * s) := by
  have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ0
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans_le hR₀
  have hmeas_R₀ : MeasurableSet {y : ℝ | R₀ < |y|} :=
    (isOpen_lt continuous_const continuous_abs).measurableSet
  let f : ℝ → ℝ := fun u ↦ (1 - Real.cos u) / |u| ^ (1 + 2 * s)
  have hf_int : Integrable f volume := integrable_one_sub_cos_div_abs_rpow hs0 hs1
  have hfrac_int := integrable_cos_sub_one_mul_pureFracKernel hs0 hs1 hξ0
  have houter_le : ∫ y in {y | R₀ < |y|}, (Real.cos (ξ * y) - 1) * J y ≤
      ∫ y in {y | R₀ < |y|}, J₀⁻¹ * ((Real.cos (ξ * y) - 1) * pureFracKernel s y) := by
    refine setIntegral_mono_on (hint_J ξ).integrableOn (hfrac_int.integrableOn.const_mul J₀⁻¹)
      hmeas_R₀ fun y (hy : R₀ < |y|) ↦ ?_
    have hy0 : y ≠ 0 := fun h ↦ by simp [h] at hy; linarith
    have hJ_ge : J₀⁻¹ * pureFracKernel s y ≤ J y := by
      simp only [pureFracKernel, hy0, ↓reduceIte, Real.rpow_neg (abs_nonneg y)]
      simpa [div_eq_mul_inv] using hJ_lower y hy.le
    have hcos_nonpos : Real.cos (ξ * y) - 1 ≤ 0 := sub_nonpos.mpr (Real.cos_le_one _)
    calc
      (Real.cos (ξ * y) - 1) * J y ≤ (Real.cos (ξ * y) - 1) * (J₀⁻¹ * pureFracKernel s y) :=
        mul_le_mul_of_nonpos_left hJ_ge hcos_nonpos
      _ = J₀⁻¹ * ((Real.cos (ξ * y) - 1) * pureFracKernel s y) := by ring
  have hscale : ∫ y in {y | R₀ < |y|}, (Real.cos (ξ * y) - 1) * pureFracKernel s y =
      -|ξ| ^ (2 * s) * ∫ u in ξ • {y : ℝ | R₀ < |y|}, f u := by
    have hcongr : ∫ y in {y | R₀ < |y|}, (Real.cos (ξ * y) - 1) * pureFracKernel s y =
        ∫ y in {y | R₀ < |y|}, -(|ξ| ^ (1 + 2 * s) * f (ξ • y)) :=
      setIntegral_congr_fun hmeas_R₀ fun y _ ↦ by
        simpa only [smul_eq_mul, f] using cos_sub_one_mul_pureFracKernel_eq hξ0 y
    rw [hcongr, integral_neg, integral_const_mul,
      Measure.setIntegral_comp_smul volume f {y : ℝ | R₀ < |y|} hξ0]
    simp only [Module.finrank_self, pow_one, abs_inv, smul_eq_mul]
    have hpow : |ξ| ^ (1 + 2 * s) * |ξ|⁻¹ = |ξ| ^ (2 * s) := by
      rw [Real.rpow_add hξ_pos 1 (2 * s), Real.rpow_one, mul_right_comm,
        mul_inv_cancel₀ hξ_pos.ne', one_mul]
    calc
      -(|ξ| ^ (1 + 2 * s) * (|ξ|⁻¹ * ∫ u in ξ • {y : ℝ | R₀ < |y|}, f u)) =
          -(|ξ| ^ (1 + 2 * s) * |ξ|⁻¹ * ∫ u in ξ • {y : ℝ | R₀ < |y|}, f u) := by ring
      _ = -|ξ| ^ (2 * s) * ∫ u in ξ • {y : ℝ | R₀ < |y|}, f u := by rw [hpow]; ring
  have hset_sub : {u : ℝ | 1 < |u|} ⊆ ξ • {y : ℝ | R₀ < |y|} := by
    intro u hu
    rw [Set.mem_ofPred_eq] at hu
    rw [mem_smul_set_iff_inv_smul_mem₀ hξ0]
    simp only [smul_eq_mul, Set.mem_ofPred_eq, abs_mul, abs_inv]
    have hRξ : R₀ * |ξ| ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_left hξR hR₀_pos.le
      rwa [mul_one_div_cancel hR₀_pos.ne'] at hm
    have hlt : R₀ * |ξ| < |u| := hRξ.trans_lt hu
    calc
      R₀ = R₀ * |ξ| * |ξ|⁻¹ := by rw [mul_inv_cancel_right₀ hξ_pos.ne']
      _ < |u| * |ξ|⁻¹ := mul_lt_mul_of_pos_right hlt (inv_pos.mpr hξ_pos)
      _ = |ξ|⁻¹ * |u| := mul_comm _ _
  have hI₁_le : ∫ u in {u : ℝ | 1 < |u|}, f u ≤ ∫ u in ξ • {y : ℝ | R₀ < |y|}, f u := by
    refine setIntegral_mono_set hf_int.integrableOn ?_ hset_sub.eventuallySubset
    exact ae_of_all _ fun u ↦ div_nonneg (sub_nonneg.mpr (Real.cos_le_one u))
      (Real.rpow_nonneg (abs_nonneg u) _)
  rw [integral_const_mul, hscale] at houter_le
  have hm : J₀⁻¹ * |ξ| ^ (2 * s) * ∫ u in {u : ℝ | 1 < |u|}, f u ≤
      J₀⁻¹ * |ξ| ^ (2 * s) * ∫ u in ξ • {y : ℝ | R₀ < |y|}, f u :=
    mul_le_mul_of_nonneg_left hI₁_le
      (mul_nonneg (inv_nonneg.mpr hJ₀.le) (Real.rpow_nonneg hξ_pos.le _))
  dsimp [f] at houter_le hm
  linarith

/-- **Two-sided small-frequency asymptotic estimate (`W_J(ξ) ≍ -|ξ|^{2s}`)**: for `0 < s ≤ 1 / 2`
and any nonnegative jump kernel `J` with bounded inner second moment on `[-1, 1]`, fractional
upper bound `J(y) ≤ J₀ / |y|^{1+2s}` on `{|y| ≥ 1}`, and fractional lower bound
`J₀⁻¹ / |y|^{1+2s} ≤ J(y)` on `{|y| ≥ R₀}` (`R₀ ≥ 1`), there exist constants `c₁ > 0` and `c₂ > 0`
such that `-c₂ |ξ|^{2s} ≤ W_J(ξ) ≤ -c₁ |ξ|^{2s}` for all `|ξ| ≤ 1 / R₀`. -/
theorem exists_two_sided_nonlocalFourierSymbol_bounds {s J₀ J₁ R₀ : ℝ} {J : ℝ → ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1 / 2) (hJ₀ : 0 < J₀) (hJ₁ : 0 < J₁) (hR₀ : 1 ≤ R₀)
    (hJ_meas : AEStronglyMeasurable J volume) (hJ_nonneg : ∀ y, 0 ≤ J y)
    (hJ_inner : IntegrableOn (fun y ↦ J y * y ^ 2) (Icc (-1) 1) volume)
    (hJ_mom : ∫ y in Icc (-1) 1, J y * y ^ 2 ≤ 2 * J₁)
    (hJ_upper : ∀ y, 1 ≤ |y| → J y ≤ J₀ / |y| ^ (1 + 2 * s))
    (hJ_lower : ∀ y, R₀ ≤ |y| → J₀⁻¹ / |y| ^ (1 + 2 * s) ≤ J y) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ ξ, |ξ| ≤ 1 / R₀ →
      -c₂ * |ξ| ^ (2 * s) ≤ nonlocalFourierSymbol J ξ ∧
        nonlocalFourierSymbol J ξ ≤ -c₁ * |ξ| ^ (2 * s) := by
  have hs_lt_one : s < 1 := by linarith
  let I₁ : ℝ := ∫ u in {u : ℝ | 1 < |u|}, (1 - Real.cos u) / |u| ^ (1 + 2 * s)
  have hI₁_pos : 0 < I₁ := setIntegral_one_lt_abs_one_sub_cos_pos hs0 hs_lt_one
  let c₁ : ℝ := J₀⁻¹ * I₁
  let c₂ : ℝ := J₀ * fractionalSymbolConst s + J₁ + J₀ * R₀ ^ (2 - 2 * s) / (2 - 2 * s)
  have hc₁_pos : 0 < c₁ := mul_pos (inv_pos.mpr hJ₀) hI₁_pos
  have hc₂_pos : 0 < c₂ := by
    have h1 : 0 < J₀ * fractionalSymbolConst s :=
      mul_pos hJ₀ (fractionalSymbolConst_pos hs0 hs_lt_one)
    have h3 : 0 ≤ J₀ * R₀ ^ (2 - 2 * s) / (2 - 2 * s) :=
      div_nonneg (mul_nonneg hJ₀.le (Real.rpow_nonneg (by positivity) _)) (by linarith)
    linarith
  have hJ_outer := integrableOn_outer_of_upper hs0 hJ_meas hJ_nonneg hJ_upper
  have hint_J : ∀ ξ, Integrable (fun y ↦ (Real.cos (ξ * y) - 1) * J y) volume :=
    integrable_cos_sub_one_mul hJ_meas hJ_nonneg hJ_inner hJ_outer
  refine ⟨c₁, hc₁_pos, c₂, hc₂_pos, fun ξ hξR ↦ ?_⟩
  by_cases hξ0 : ξ = 0
  · subst hξ0
    simp [Real.zero_rpow (by positivity : (2 * s : ℝ) ≠ 0)]
  have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ0
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans_le hR₀
  have hsplit := nonlocalFourierSymbol_split_R₀ hs0 hJ_meas hJ_nonneg hJ_inner hJ_upper R₀ ξ
  constructor
  · have hinner := nonlocalFourierSymbol_inner_ge hs1 hJ₀ hR₀ hJ_meas hJ_nonneg hJ_inner
      hJ_mom hJ_upper ξ
    have hξ1 : |ξ| ≤ 1 := hξR.trans (div_le_one_of_le₀ hR₀ hR₀_pos.le)
    have hsq_le : ξ ^ 2 ≤ |ξ| ^ (2 * s) := by
      calc
        ξ ^ 2 = |ξ| ^ (2 : ℕ) := (sq_abs ξ).symm
        _ = |ξ| ^ (2 : ℝ) := (Real.rpow_natCast |ξ| 2).symm
        _ ≤ |ξ| ^ (2 * s) := Real.rpow_le_rpow_of_exponent_ge hξ_pos hξ1 (by linarith)
    have hcoef_pos : 0 ≤ J₁ + J₀ * R₀ ^ (2 - 2 * s) / (2 - 2 * s) := by
      have h3 : 0 ≤ J₀ * R₀ ^ (2 - 2 * s) / (2 - 2 * s) :=
        div_nonneg (mul_nonneg hJ₀.le (Real.rpow_nonneg hR₀_pos.le _)) (by linarith)
      linarith
    have hm := mul_le_mul_of_nonneg_left hsq_le hcoef_pos
    have houter := setIntegral_outer_ge_pure_fractional hs0 hs_lt_one hJ₀ hR₀ hint_J hJ_upper hξ0
    rw [hsplit]
    dsimp [c₂]
    linarith
  · have hinner_nonpos : ∫ y in Icc (-R₀) R₀, (Real.cos (ξ * y) - 1) * J y ≤ 0 :=
      integral_nonpos fun y ↦
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.cos_le_one _)) (hJ_nonneg y)
    have houter := setIntegral_outer_le_scaled hs0 hs_lt_one hJ₀ hR₀ hint_J hJ_lower hξ0 hξR
    rw [hsplit]
    dsimp [c₁, I₁]
    linarith

/-- Intended-domain verification: for every `0 < s ≤ 1 / 2`, the pure fractional Laplacian kernel
`y ↦ if y = 0 then 0 else |y| ^ (-(1 + 2 * s))` satisfies all hypotheses of
`exists_two_sided_nonlocalFourierSymbol_bounds` at `J₀ = 1`, `J₁ = 1`, and `R₀ = 1`. -/
theorem exists_two_sided_bounds_pure_fractional {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 2) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ ξ, |ξ| ≤ 1 →
      -c₂ * |ξ| ^ (2 * s) ≤
          nonlocalFourierSymbol (fun y ↦ if y = 0 then 0 else |y| ^ (-(1 + 2 * s))) ξ ∧
        nonlocalFourierSymbol (fun y ↦ if y = 0 then 0 else |y| ^ (-(1 + 2 * s))) ξ ≤
          -c₁ * |ξ| ^ (2 * s) := by
  let J_frac : ℝ → ℝ := fun y ↦ if y = 0 then 0 else |y| ^ (-(1 + 2 * s))
  have hmeas : AEStronglyMeasurable J_frac volume := by
    refine Measurable.aestronglyMeasurable ?_
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (by fun_prop : Measurable fun y : ℝ ↦ |y| ^ (-(1 + 2 * s)))
  have hnonneg : ∀ y, 0 ≤ J_frac y := fun y ↦ by
    dsimp [J_frac]; split_ifs <;> positivity
  have hle_one : ∀ y ∈ Icc (-1 : ℝ) 1, J_frac y * y ^ 2 ≤ 1 := by
    intro y hy
    by_cases hy0 : y = 0
    · simp [J_frac, hy0]
    · have hy_pos : 0 < |y| := abs_pos.mpr hy0
      have hy_abs : |y| ≤ 1 := abs_le.mpr hy
      have heq : J_frac y * y ^ 2 = |y| ^ (1 - 2 * s) := by
        simp only [J_frac, hy0, ↓reduceIte]
        rw [← sq_abs, ← Real.rpow_natCast |y| 2, ← Real.rpow_add hy_pos]
        congr 1; ring
      rw [heq]
      exact Real.rpow_le_one hy_pos.le hy_abs (by linarith)
  have hinner : IntegrableOn (fun y ↦ J_frac y * y ^ 2) (Icc (-1) 1) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
      (hmeas.restrict.mul (by fun_prop : Continuous fun y : ℝ ↦ y ^ 2).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnonneg y) (sq_nonneg y))]
    exact hle_one y hy
  have hmom : ∫ y in Icc (-1) 1, J_frac y * y ^ 2 ≤ 2 * (1 : ℝ) := by
    have hm := setIntegral_mono_on hinner
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))
      measurableSet_Icc hle_one
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      smul_eq_mul] at hm
    linarith
  have hupper : ∀ y, 1 ≤ |y| → J_frac y ≤ (1 : ℝ) / |y| ^ (1 + 2 * s) := by
    intro y hy
    have hy0 : y ≠ 0 := fun h ↦ by simp [h] at hy; linarith
    simp only [J_frac, hy0, ↓reduceIte, Real.rpow_neg (abs_nonneg y), one_div]
    exact le_rfl
  have hlower : ∀ y, (1 : ℝ) ≤ |y| → (1 : ℝ)⁻¹ / |y| ^ (1 + 2 * s) ≤ J_frac y := by
    intro y hy
    have hy0 : y ≠ 0 := fun h ↦ by simp [h] at hy; linarith
    simp only [J_frac, hy0, ↓reduceIte, Real.rpow_neg (abs_nonneg y), inv_one, one_div]
    exact le_rfl
  simpa only [div_one] using exists_two_sided_nonlocalFourierSymbol_bounds hs0 hs1 one_pos
    one_pos le_rfl hmeas hnonneg hinner hmom hupper hlower

/-! ### 5. Real Fourier Propagator (Linearized Green's Function) -/

/-- The real Fourier propagator (linearized Green's function)
`G_J(t, x) = (1 / (2π)) ∫ ξ, exp (W_J(ξ) * t) * cos (x * ξ)` associated with the nonlocal
dispersion symbol `W_J = nonlocalFourierSymbol J`. -/
def nonlocalLinearGreen (J : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ ξ : ℝ, Real.exp (nonlocalFourierSymbol J ξ * t) * Real.cos (x * ξ)

/-- Definitional Fourier-inversion formula for `nonlocalLinearGreen`. -/
theorem nonlocalLinearGreen_def (J : ℝ → ℝ) (t x : ℝ) :
    nonlocalLinearGreen J t x =
      (1 / (2 * Real.pi)) *
        ∫ ξ : ℝ, Real.exp (nonlocalFourierSymbol J ξ * t) * Real.cos (x * ξ) := by
  rfl

/-- The real Fourier propagator is symmetric in the spatial variable `x`. -/
@[simp, grind =]
theorem nonlocalLinearGreen_neg_x (J : ℝ → ℝ) (t x : ℝ) :
    nonlocalLinearGreen J t (-x) = nonlocalLinearGreen J t x := by
  simp only [nonlocalLinearGreen_def, neg_mul, Real.cos_neg]

/-- Evaluation of the real Fourier propagator at the spatial origin `x = 0`. -/
@[simp, grind =]
theorem nonlocalLinearGreen_zero_x (J : ℝ → ℝ) (t : ℝ) :
    nonlocalLinearGreen J t 0 =
      (1 / (2 * Real.pi)) * ∫ ξ : ℝ, Real.exp (nonlocalFourierSymbol J ξ * t) := by
  simp [nonlocalLinearGreen_def]

/-- When `ξ ↦ exp (W_J(ξ) * t)` is integrable on `ℝ`, the propagator `nonlocalLinearGreen J t x` is
uniformly bounded in magnitude by `(1 / (2π)) ∫ ξ, exp (W_J(ξ) * t)`. -/
theorem abs_nonlocalLinearGreen_le {J : ℝ → ℝ} {t : ℝ}
    (h_int : Integrable (fun ξ ↦ Real.exp (nonlocalFourierSymbol J ξ * t)) volume) (x : ℝ) :
    |nonlocalLinearGreen J t x| ≤
      (1 / (2 * Real.pi)) * ∫ ξ : ℝ, Real.exp (nonlocalFourierSymbol J ξ * t) := by
  rw [nonlocalLinearGreen_def, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hcos_meas : Continuous fun ξ : ℝ ↦ Real.cos (x * ξ) := by fun_prop
  have hprod_int : Integrable (fun ξ ↦
      Real.exp (nonlocalFourierSymbol J ξ * t) * Real.cos (x * ξ)) volume := by
    refine h_int.mono' (h_int.aestronglyMeasurable.mul hcos_meas.aestronglyMeasurable) ?_
    exact ae_of_all _ fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  calc
    |∫ ξ : ℝ, Real.exp (nonlocalFourierSymbol J ξ * t) * Real.cos (x * ξ)| ≤
        ∫ ξ : ℝ, |Real.exp (nonlocalFourierSymbol J ξ * t) * Real.cos (x * ξ)| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ ξ : ℝ, Real.exp (nonlocalFourierSymbol J ξ * t) := by
      refine integral_mono hprod_int.abs h_int fun ξ ↦ ?_
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

end PaperLib.NonlocalCombustion
