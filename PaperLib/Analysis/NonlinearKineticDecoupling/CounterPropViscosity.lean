module

public import PaperLib.Analysis.NonlinearKineticDecoupling.CounterPropRiemann
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Parabolic Viscosity Energy Estimates and Uniqueness for the Counter-Propagating System

Under standard Lean axioms, parabolic energy theory and pointwise uniqueness for classical
viscosity approximations
$\partial_t u^\varepsilon + \partial_x F(u^\varepsilon) = \varepsilon \partial_{xx} u^\varepsilon$
of the $2 \times 2$ counter-propagating linear hyperbolic system `counterPropFlux`.

## Main declarations

- `norm_sub_le_of_continuous_distributionalTV_le`: pointwise oscillation bound
  $\lVert v(x_1) - v(x_2) \rVert \le \delta$ for continuous vector profiles on $\mathbb{R}$ with
  `distributionalTV` bounded by $\delta$.
- `heatCauchyWeight`, `stdUnitBump`, `heatCutoffWeight`, `heatCutoffWeight_deriv2_bound`:
  smooth Cauchy weight $\psi(x) = (1 + x^2)^{-1}$, compactly supported truncations $\Phi_R$,
  and uniform second-derivative self-bounds $|\Phi_R''(x)| \le K_0 \psi(x)$ for $R \ge 1$.
- `integrable_sq_mul_heatCauchyWeight`, `heatCutoffEnergy_sub_le`, `heatCauchyEnergy_sub_le`,
  `eq_zero_of_heat_pde_bdd`: truncated and full-line Cauchy-weighted $L^2$ energy increment bounds
  and weighted-$L^2$ uniqueness for bounded $C^2$ solutions of the $1\mathrm{D}$ heat equation.
- `norm_viscousSolutionOn_le_on_Ioc`, `tendsto_heatCauchyEnergy_zero_of_tendsto_L1_loc`,
  `shifted_coord_heat_pde_of_counterProp`, `eq_of_viscousSolutionOn_counterPropFlux`: uniform
  sup-norm bounds for bounded-$\mathrm{BV}$ viscous solutions, $L^1_{\mathrm{loc}} \to 0$ weighted
  energy decay, characteristic-shifted heat equation reduction, and unconditional pointwise
  parabolic uniqueness for `IsViscousConservationSolutionOn counterPropFlux`.
- `isViscousConservationSolutionOn_const`, `eq_const_of_viscousSolutionOn_counterPropFlux`:
  constant equilibrium viscous solutions and equilibrium uniqueness specialization.
-/

@[expose] public section

open scoped RealInnerProductSpace ENNReal ContDiff Convolution Topology

namespace MeasureTheory

/-! ### Section 1: Continuous $\mathrm{BV}$ Pointwise Oscillation Bound -/

section ContinuousBVOscillation

private lemma integral_inner_sliding_sub_le_of_tv {n : ℕ}
    {v : ℝ → EuclideanSpace ℝ (Fin n)} {δ C h : ℝ} (hδ : 0 ≤ δ) (hC : 0 < C)
    (hh : 0 < h) (htv : distributionalTV v ≤ ENNReal.ofReal δ)
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} (hξ_cd : ContDiff ℝ 1 ξ)
    (hξ_cs : HasCompactSupport ξ) (hξ_int : ∀ y : ℝ, ‖∫ z in y..(y + h), ξ z‖ ≤ C) :
    ∫ y : ℝ, inner ℝ (v y) (ξ (y + h) - ξ y) ≤ δ * C := by
  let Φ : ℝ → EuclideanSpace ℝ (Fin n) := fun y ↦ C⁻¹ • ∫ z in y..(y + h), ξ z
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mp
    hξ_cs.isCompact.isBounded
  have hΦ_cs : HasCompactSupport Φ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(max R 0 + h + 1)) (b := max R 0 + h + 1)) fun y hy ↦ by
      by_contra hout; apply hy; dsimp only [Φ]
      rw [intervalIntegral.integral_of_le (by linarith),
        setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_, smul_zero]
      by_contra hnz; have hzR := hR (subset_tsupport ξ hnz)
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hzR
      rcases not_and_or.mp hout with hlt | hgt <;> linarith [le_max_left R 0, hz.1, hz.2]
  have hξ_cont := hξ_cd.continuous
  have hdΦ : ∀ y, HasDerivAt Φ (C⁻¹ • (ξ (y + h) - ξ y)) y := fun y ↦
    (((((hξ_cont.integral_hasStrictDerivAt 0 (y + h)).hasDerivAt.scomp y
      ((hasDerivAt_id' y).add_const h)).congr_deriv (one_smul ℝ _)).sub
      (hξ_cont.integral_hasStrictDerivAt 0 y).hasDerivAt).const_smul
      C⁻¹).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦
        congrArg (C⁻¹ • ·) (by
          dsimp only [Pi.sub_apply, Function.comp_apply]
          rw [eq_sub_iff_add_eq, add_comm, intervalIntegral.integral_add_adjacent_intervals
            (hξ_cont.intervalIntegrable _ _) (hξ_cont.intervalIntegrable _ _)]))
  have hd_eq : deriv Φ = fun y ↦ C⁻¹ • (ξ (y + h) - ξ y) :=
    funext fun y ↦ (hdΦ y).deriv
  have hΦ_adm : IsAdmissibleTVTest Φ := isAdmissibleTVTest_iff.mpr
    ⟨contDiff_one_iff_deriv.mpr
      ⟨fun y ↦ (hdΦ y).differentiableAt, by rw [hd_eq]; fun_prop⟩,
      hΦ_cs, fun y ↦ by
        dsimp only [Φ]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hC.le)]
        exact (inv_mul_le_iff₀ hC).mpr (by linarith [hξ_int y])⟩
  have hle : ENNReal.ofReal (∫ y : ℝ, inner ℝ (v y) (deriv Φ y)) ≤ distributionalTV v := by
    rw [distributionalTV_apply]; exact le_sSup ⟨Φ, hΦ_adm, rfl⟩
  rw [show ∫ y : ℝ, inner ℝ (v y) (ξ (y + h) - ξ y) =
      C * ∫ y : ℝ, inner ℝ (v y) (deriv Φ y) by
    simp_rw [hd_eq, real_inner_smul_right, integral_const_mul, ← mul_assoc,
      mul_inv_cancel₀ hC.ne', one_mul], mul_comm δ C]
  exact mul_le_mul_of_nonneg_left ((ENNReal.ofReal_le_ofReal_iff hδ).mp (hle.trans htv)) hC.le

private noncomputable def viscBumpSeq (k : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨((k : ℝ) + 2)⁻¹, 2 * ((k : ℝ) + 2)⁻¹, by positivity,
    by linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 2)]⟩

private lemma tendsto_viscBumpSeq_rOut :
    Filter.Tendsto (fun k ↦ (viscBumpSeq k).rOut) Filter.atTop (nhds 0) := by
  simpa [viscBumpSeq] using (tendsto_inv_atTop_zero.comp
    (Filter.tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop)).const_mul 2

/-- Pointwise oscillation bound $\lVert v(x_1) - v(x_2) \rVert \le \delta$ for continuous vector
profiles on $\mathbb{R}$ with `distributionalTV` bounded by $\delta$. -/
theorem norm_sub_le_of_continuous_distributionalTV_le {n : ℕ}
    {v : ℝ → EuclideanSpace ℝ (Fin n)} {δ : ℝ} (hδ : 0 ≤ δ) (hv : Continuous v)
    (htv : distributionalTV v ≤ ENNReal.ofReal δ) (x₁ x₂ : ℝ) :
    ‖v x₁ - v x₂‖ ≤ δ := by
  have hlt : ∀ {a b : ℝ}, a < b → ‖v a - v b‖ ≤ δ := fun {a b} hab ↦ by
    set u := v a - v b
    by_cases hu : u = 0
    · simp [hu, hδ]
    · let w := ‖u‖⁻¹ • u
      have hw : ‖w‖ ≤ 1 := by simp [w, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
      have hconv : ∀ z : ℝ, Filter.Tendsto (fun k : ℕ ↦
          ∫ y : ℝ, inner ℝ (v y) (((viscBumpSeq k).normed volume (z - y)) • w))
          Filter.atTop (nhds (inner ℝ (v z) w)) := fun z ↦ by
        have ht := (innerSL ℝ w).continuous.tendsto (v z) |>.comp
          (ContDiffBump.convolution_tendsto_right_of_continuous (μ := (volume : Measure ℝ))
            tendsto_viscBumpSeq_rOut hv z)
        rw [innerSL_apply_apply, real_inner_comm] at ht
        refine ht.congr fun k ↦ ?_
        dsimp only [Function.comp_apply]; rw [MeasureTheory.convolution_eq_swap]
        dsimp only [MeasureTheory.convolution, ContinuousLinearMap.lsmul_apply]
        have hχ_cs : HasCompactSupport (fun y : ℝ ↦ (viscBumpSeq k).normed volume (z - y)) :=
          ((viscBumpSeq k).hasCompactSupport_normed (μ := volume)).comp_homeomorph
            (Homeomorph.subLeft z)
        have hint : Integrable (fun y ↦ (viscBumpSeq k).normed volume (z - y) • v y) volume :=
          hv.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
            (((viscBumpSeq k).contDiff_normed (n := 1)).continuous.comp
              (continuous_const.sub continuous_id)) hχ_cs
        have hcomm := (innerSL ℝ w).integral_comp_comm hint
        simp only [innerSL_apply_apply] at hcomm
        rw [innerSL_apply_apply, ← hcomm]; congr 1; ext y
        rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm]
      have hdiff := (hconv a).sub (hconv b)
      have htarget : inner ℝ (v a) w - inner ℝ (v b) w = ‖u‖ := by
        rw [← inner_sub_left]; dsimp only [u, w]
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
          inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hu)]
      rw [htarget] at hdiff
      refine le_of_tendsto hdiff (Filter.Eventually.of_forall fun k ↦ ?_)
      let ξ : ℝ → EuclideanSpace ℝ (Fin n) :=
        fun y ↦ (viscBumpSeq k).normed volume (b - y) • w
      have hξ_cd : ContDiff ℝ 1 ξ :=
        (((viscBumpSeq k).contDiff_normed (n := 1)).comp (contDiff_const.sub contDiff_id)).smul
          contDiff_const
      have hξ_cs : HasCompactSupport ξ :=
        (((viscBumpSeq k).hasCompactSupport_normed (μ := volume)).comp_homeomorph
          (Homeomorph.subLeft b)).smul_right
      have hχ_int : Integrable (fun y ↦ (viscBumpSeq k).normed volume (b - y)) volume :=
        (((viscBumpSeq k).contDiff_normed (n := 1)).continuous.comp
          (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
          (((viscBumpSeq k).hasCompactSupport_normed (μ := volume)).comp_homeomorph
            (Homeomorph.subLeft b))
      have hχ_int1 : ∫ y : ℝ, (viscBumpSeq k).normed volume (b - y) = 1 :=
        (integral_sub_left_eq_self ((viscBumpSeq k).normed volume) volume b).trans
          ((viscBumpSeq k).integral_normed (μ := volume))
      have hint_ξ : ∀ c : ℝ, Integrable (fun y ↦ inner ℝ (v y) (ξ (y + c))) volume :=
        fun c ↦
          (continuous_inner.comp (hv.prodMk (hξ_cd.continuous.comp
            (continuous_id.add continuous_const)))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact
              (hξ_cs.comp_homeomorph (Homeomorph.addRight c)).isCompact fun y hy ↦
                subset_tsupport _ fun h0 ↦ hy (by
                  have h0' : ξ (y + c) = 0 := h0; simp [h0']))
      have hsub_eq : (∫ y : ℝ, inner ℝ (v y) ((viscBumpSeq k).normed volume (a - y) • w)) -
          ∫ y : ℝ, inner ℝ (v y) ((viscBumpSeq k).normed volume (b - y) • w) =
          ∫ y : ℝ, inner ℝ (v y) (ξ (y + (b - a)) - ξ y) := by
        have hba : ∀ y, (viscBumpSeq k).normed volume (a - y) • w = ξ (y + (b - a)) :=
          fun y ↦ by dsimp only [ξ]; congr 2; ring
        have hbb : ∀ y, (viscBumpSeq k).normed volume (b - y) • w = ξ y := fun _ ↦ rfl
        simp_rw [hba, hbb]
        rw [← integral_sub (hint_ξ (b - a)) (by simpa using hint_ξ 0)]
        simp_rw [inner_sub_right]
      rw [hsub_eq]
      simpa [mul_one] using integral_inner_sliding_sub_le_of_tv (C := 1) (h := b - a) hδ
        zero_lt_one (sub_pos.mpr hab) htv hξ_cd hξ_cs fun y ↦ by
          rw [intervalIntegral.integral_of_le (by linarith)]
          refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
            (hχ_int.smul_const w).norm.integrableOn hχ_int.integrableOn
            (Filter.Eventually.of_forall fun z ↦ by
              dsimp only [ξ]
              rw [norm_smul, Real.norm_of_nonneg ((viscBumpSeq k).nonneg_normed _)]
              exact mul_le_of_le_one_right ((viscBumpSeq k).nonneg_normed _) hw)).trans ?_)
          exact hχ_int1 ▸ setIntegral_le_integral hχ_int
            (Filter.Eventually.of_forall fun z ↦ (viscBumpSeq k).nonneg_normed _)
  rcases lt_trichotomy x₁ x₂ with h | rfl | h
  · exact hlt h
  · simp [hδ]
  · rw [norm_sub_rev]; exact hlt h

end ContinuousBVOscillation

/-! ### Section 2: Cauchy-Weighted $L^2$ Energy Monotonicity and Heat Equation Uniqueness -/

section ParabolicEnergyUniqueness

/-- Cauchy quadratic weight $\psi(x) = (1 + x^2)^{-1}$ for $1\mathrm{D}$ parabolic $L^2$ energy
uniqueness. -/
noncomputable def heatCauchyWeight (x : ℝ) : ℝ := (1 + x ^ 2)⁻¹

/-- Definitional equation for `heatCauchyWeight`. -/
lemma heatCauchyWeight_def : heatCauchyWeight = fun x ↦ (1 + x ^ 2)⁻¹ := rfl

/-- Evaluation of `heatCauchyWeight` at $0$ equals $1$. -/
@[simp]
lemma heatCauchyWeight_zero : heatCauchyWeight 0 = 1 := by simp [heatCauchyWeight]

/-- Even symmetry of `heatCauchyWeight`. -/
@[simp]
lemma heatCauchyWeight_neg (x : ℝ) : heatCauchyWeight (-x) = heatCauchyWeight x := by
  simp [heatCauchyWeight]

/-- Strict positivity of `heatCauchyWeight` at every $x \in \mathbb{R}$. -/
lemma heatCauchyWeight_pos (x : ℝ) : 0 < heatCauchyWeight x := by
  dsimp only [heatCauchyWeight]; positivity

/-- Nonnegativity of `heatCauchyWeight` at every $x \in \mathbb{R}$. -/
lemma heatCauchyWeight_nonneg (x : ℝ) : 0 ≤ heatCauchyWeight x := (heatCauchyWeight_pos x).le

/-- Pointwise upper bound $\psi(x) \le 1$ on `heatCauchyWeight`. -/
lemma heatCauchyWeight_le_one (x : ℝ) : heatCauchyWeight x ≤ 1 := by
  rw [heatCauchyWeight]; exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg x])

/-- Lebesgue integrability of `heatCauchyWeight` on $\mathbb{R}$. -/
lemma integrable_heatCauchyWeight : Integrable heatCauchyWeight volume :=
  integrable_inv_one_add_sq

/-- First derivative formula $\psi'(x) = -2x / (1 + x^2)^2$ for `heatCauchyWeight`. -/
lemma hasDerivAt_heatCauchyWeight (x : ℝ) :
    HasDerivAt heatCauchyWeight (-(2 * x) / (1 + x ^ 2) ^ 2) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add 1
  exact (hd.inv (by positivity)).congr_deriv (by ring)

/-- Second derivative formula $\psi''(x) = (6x^2 - 2) / (1 + x^2)^3$ for `heatCauchyWeight`. -/
lemma hasDerivAt_deriv_heatCauchyWeight (x : ℝ) :
    HasDerivAt (deriv heatCauchyWeight) ((6 * x ^ 2 - 2) / (1 + x ^ 2) ^ 3) x := by
  have h1 : deriv heatCauchyWeight = fun y ↦ -(2 * y) / (1 + y ^ 2) ^ 2 :=
    funext fun y ↦ (hasDerivAt_heatCauchyWeight y).deriv
  rw [h1]
  have hn : HasDerivAt (fun y : ℝ ↦ -(2 * y)) (-2) x :=
    (((hasDerivAt_id' x).const_mul 2).fun_neg).congr_deriv (by ring)
  have hsq : HasDerivAt (fun y : ℝ ↦ (1 + y ^ 2) ^ 2) (2 * (1 + x ^ 2) * (2 * x)) x := by
    have hd : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add 1
    exact (hd.fun_pow 2).congr_deriv (by ring)
  refine (hn.div hsq (by positivity)).congr_deriv ?_
  have hp : 1 + x ^ 2 ≠ 0 := by positivity
  field_simp; ring

/-- Pointwise first-derivative self-bound $|\psi'(x)| \le \psi(x)$ for `heatCauchyWeight`. -/
lemma abs_deriv_heatCauchyWeight_le (x : ℝ) :
    |deriv heatCauchyWeight x| ≤ heatCauchyWeight x := by
  rw [(hasDerivAt_heatCauchyWeight x).deriv, heatCauchyWeight, abs_div,
    abs_of_pos (by positivity : 0 < (1 + x ^ 2) ^ 2), abs_neg, abs_mul, abs_two]
  have h2x : 2 * |x| ≤ 1 + x ^ 2 := by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
  rw [div_le_iff₀ (by positivity)]
  have hp : 0 < 1 + x ^ 2 := by positivity
  calc 2 * |x| ≤ 1 + x ^ 2 := h2x
    _ = (1 + x ^ 2)⁻¹ * (1 + x ^ 2) ^ 2 := by field_simp

/-- Pointwise second-derivative self-bound $|\psi''(x)| \le 6 \psi(x)$ for `heatCauchyWeight`. -/
lemma abs_deriv2_heatCauchyWeight_le (x : ℝ) :
    |deriv (deriv heatCauchyWeight) x| ≤ 6 * heatCauchyWeight x := by
  rw [(hasDerivAt_deriv_heatCauchyWeight x).deriv, heatCauchyWeight, abs_div,
    abs_of_pos (by positivity : 0 < (1 + x ^ 2) ^ 3)]
  have hnum : |6 * x ^ 2 - 2| ≤ 6 * (1 + x ^ 2) ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
  rw [div_le_iff₀ (by positivity)]
  have hp : 0 < 1 + x ^ 2 := by positivity
  calc |6 * x ^ 2 - 2| ≤ 6 * (1 + x ^ 2) ^ 2 := hnum
    _ = 6 * (1 + x ^ 2)⁻¹ * (1 + x ^ 2) ^ 3 := by field_simp

/-- Global $C^2$ smoothness of `heatCauchyWeight` on $\mathbb{R}$. -/
lemma contDiff_heatCauchyWeight : ContDiff ℝ 2 heatCauchyWeight :=
  (contDiff_const.add (contDiff_id.pow 2)).inv fun x ↦ by positivity

/-- Standard unit bump function on $\mathbb{R}$ equal to $1$ on $[-1, 1]$ and supported in
$(-2, 2)$. -/
noncomputable def stdUnitBump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- Definitional equation for `stdUnitBump`. -/
lemma stdUnitBump_def : stdUnitBump = ⟨1, 2, zero_lt_one, one_lt_two⟩ := rfl

/-- Inner radius of `stdUnitBump` equals $1$. -/
@[simp]
lemma stdUnitBump_rIn : stdUnitBump.rIn = 1 := rfl

/-- Outer radius of `stdUnitBump` equals $2$. -/
@[simp]
lemma stdUnitBump_rOut : stdUnitBump.rOut = 2 := rfl

private lemma stdUnitBump_zero : stdUnitBump 0 = 1 :=
  stdUnitBump.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)

/-- Truncated Cauchy weight $\Phi_R(x) = b(x / R) (1 + x^2)^{-1}$ supported inside $(-2R, 2R)$. -/
noncomputable def heatCutoffWeight (R x : ℝ) : ℝ :=
  stdUnitBump (x / R) * heatCauchyWeight x

/-- Definitional equation for `heatCutoffWeight`. -/
lemma heatCutoffWeight_def :
    heatCutoffWeight = fun R x ↦ stdUnitBump (x / R) * heatCauchyWeight x := rfl

/-- Evaluation of `heatCutoffWeight R` at $x = 0$ equals $1$. -/
@[simp]
lemma heatCutoffWeight_zero_right (R : ℝ) : heatCutoffWeight R 0 = 1 := by
  rw [heatCutoffWeight, zero_div, stdUnitBump_zero, heatCauchyWeight_zero, mul_one]

/-- At cutoff radius $R = 0$, `heatCutoffWeight` equals `heatCauchyWeight`. -/
@[simp]
lemma heatCutoffWeight_zero_left (x : ℝ) : heatCutoffWeight 0 x = heatCauchyWeight x := by
  rw [heatCutoffWeight, div_zero, stdUnitBump_zero, one_mul]

/-- Even symmetry of `heatCutoffWeight` in the cutoff radius $R$. -/
@[simp]
lemma heatCutoffWeight_neg_left (R x : ℝ) : heatCutoffWeight (-R) x = heatCutoffWeight R x := by
  rw [heatCutoffWeight, heatCutoffWeight, div_neg, stdUnitBump.neg]

/-- Even symmetry of `heatCutoffWeight` in the spatial variable $x$. -/
@[simp]
lemma heatCutoffWeight_neg_right (R x : ℝ) : heatCutoffWeight R (-x) = heatCutoffWeight R x := by
  rw [heatCutoffWeight, heatCutoffWeight, neg_div, stdUnitBump.neg, heatCauchyWeight_neg]

/-- Global $C^2$ smoothness of `heatCutoffWeight R` on $\mathbb{R}$. -/
lemma contDiff_heatCutoffWeight (R : ℝ) : ContDiff ℝ 2 (heatCutoffWeight R) :=
  ((stdUnitBump.contDiff : ContDiff ℝ 2 (stdUnitBump : ℝ → ℝ)).comp
    (contDiff_id.div_const R)).mul contDiff_heatCauchyWeight

/-- Vanishing of `heatCutoffWeight R z` outside $[-2R, 2R]$ for $R > 0$. -/
lemma heatCutoffWeight_eq_zero_of_lt_abs {R z : ℝ} (hR : 0 < R) (hz : 2 * R < |z|) :
    heatCutoffWeight R z = 0 := by
  have hzR : 2 < |z / R| := by
    rw [abs_div, abs_of_pos hR]; exact (lt_div_iff₀ hR).mpr hz
  have h0 : stdUnitBump (z / R) = 0 :=
    stdUnitBump.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hzR.le)
  simp [heatCutoffWeight, h0]

/-- Vanishing of the derivative of `heatCutoffWeight R` for $|z| \ge 3R$ and $R > 0$. -/
lemma deriv_heatCutoffWeight_eq_zero_of_le_abs {R z : ℝ} (hR : 0 < R) (hz : 3 * R ≤ |z|) :
    deriv (heatCutoffWeight R) z = 0 := by
  have hz2 : 2 * R < |z| := by linarith
  have hev : heatCutoffWeight R =ᶠ[nhds z] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hz2] with w hw
      using heatCutoffWeight_eq_zero_of_lt_abs hR hw
  simpa using hev.deriv_eq

/-- Agreement `heatCutoffWeight R z = heatCauchyWeight z` on $[-R, R]$ for $R > 0$. -/
lemma heatCutoffWeight_eq_of_abs_le {R z : ℝ} (hR : 0 < R) (hz : |z| ≤ R) :
    heatCutoffWeight R z = heatCauchyWeight z := by
  have hb1 : stdUnitBump (z / R) = 1 := stdUnitBump.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hR]
    exact (div_le_one hR).mpr hz)
  simp [heatCutoffWeight, hb1]

/-- Nonnegativity of `heatCutoffWeight R x` for all $R, x \in \mathbb{R}$. -/
lemma heatCutoffWeight_nonneg (R x : ℝ) : 0 ≤ heatCutoffWeight R x :=
  mul_nonneg stdUnitBump.nonneg (heatCauchyWeight_nonneg x)

/-- Pointwise domination `heatCutoffWeight R x ≤ heatCauchyWeight x`. -/
lemma heatCutoffWeight_le_heatCauchyWeight (R x : ℝ) :
    heatCutoffWeight R x ≤ heatCauchyWeight x :=
  mul_le_of_le_one_left (heatCauchyWeight_nonneg x) stdUnitBump.le_one

/-- Uniform second-derivative bound $|\Phi_R''(x)| \le K_0 \psi(x)$ for all $R \ge 1$ and
$x \in \mathbb{R}$. -/
theorem heatCutoffWeight_deriv2_bound :
    ∃ K₀ > (0 : ℝ), ∀ {R : ℝ}, 1 ≤ R → ∀ x : ℝ,
      |deriv (deriv (heatCutoffWeight R)) x| ≤ K₀ * heatCauchyWeight x := by
  have hb_inf : ContDiff ℝ ∞ (stdUnitBump : ℝ → ℝ) := stdUnitBump.contDiff
  have hdb_inf : ContDiff ℝ ∞ (deriv (stdUnitBump : ℝ → ℝ)) := hb_inf.deriv'
  have hddb_inf : ContDiff ℝ ∞ (deriv (deriv (stdUnitBump : ℝ → ℝ))) := hdb_inf.deriv'
  obtain ⟨C₁, hC₁⟩ := stdUnitBump.hasCompactSupport.deriv.exists_bound_of_continuous
    hdb_inf.continuous
  obtain ⟨C₂, hC₂⟩ := stdUnitBump.hasCompactSupport.deriv.deriv.exists_bound_of_continuous
    hddb_inf.continuous
  refine ⟨6 + 2 * max C₁ 0 + max C₂ 0 + 1, by positivity, fun {R} hR x ↦ ?_⟩
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  let χ : ℝ → ℝ := fun y ↦ stdUnitBump (y / R)
  have hdχ1 : ∀ y, HasDerivAt χ (R⁻¹ * deriv stdUnitBump (y / R)) y := fun y ↦ by
    have hc := (hb_inf.differentiable (by simp) (y / R)).hasDerivAt.comp y
      ((hasDerivAt_id' y).div_const R)
    exact hc.congr_deriv (by ring)
  have hχ'_eq : deriv χ = fun y ↦ R⁻¹ * deriv stdUnitBump (y / R) :=
    funext fun y ↦ (hdχ1 y).deriv
  have hdχ2 : ∀ y, HasDerivAt (deriv χ) (R⁻¹ ^ 2 * deriv (deriv stdUnitBump) (y / R)) y :=
    fun y ↦ by
      rw [hχ'_eq]
      have hc := ((hdb_inf.differentiable (by simp) (y / R)).hasDerivAt.comp y
        ((hasDerivAt_id' y).div_const R)).const_mul R⁻¹
      exact hc.congr_deriv (by ring)
  have hdΦ1 : ∀ y, HasDerivAt (heatCutoffWeight R)
      (deriv χ y * heatCauchyWeight y + χ y * deriv heatCauchyWeight y) y := fun y ↦
    ((hdχ1 y).mul (hasDerivAt_heatCauchyWeight y)).congr_deriv
      (by rw [(hdχ1 y).deriv, (hasDerivAt_heatCauchyWeight y).deriv])
  have hΦ'_eq : deriv (heatCutoffWeight R) =
      fun y ↦ deriv χ y * heatCauchyWeight y + χ y * deriv heatCauchyWeight y :=
    funext fun y ↦ (hdΦ1 y).deriv
  have hdΦ2 : HasDerivAt (deriv (heatCutoffWeight R))
      (deriv (deriv χ) x * heatCauchyWeight x + 2 * deriv χ x * deriv heatCauchyWeight x +
        χ x * deriv (deriv heatCauchyWeight) x) x := by
    rw [hΦ'_eq]
    exact (((hdχ2 x).mul (hasDerivAt_heatCauchyWeight x)).add
      ((hdχ1 x).mul (hasDerivAt_deriv_heatCauchyWeight x))).congr_deriv (by
        rw [(hdχ2 x).deriv, (hasDerivAt_heatCauchyWeight x).deriv, (hdχ1 x).deriv,
          (hasDerivAt_deriv_heatCauchyWeight x).deriv]; ring)
  rw [hdΦ2.deriv]
  have hR1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  have hR2 : R⁻¹ ^ 2 ≤ 1 := by nlinarith [inv_nonneg.mpr hR0.le]
  have hd1_le : |deriv χ x| ≤ max C₁ 0 := by
    rw [hχ'_eq, abs_mul, abs_of_pos (inv_pos.mpr hR0)]
    have hc1 : |deriv stdUnitBump (x / R)| ≤ max C₁ 0 := by
      rw [← Real.norm_eq_abs]; exact (hC₁ (x / R)).trans (le_max_left _ _)
    exact (mul_le_of_le_one_left (abs_nonneg _) hR1).trans hc1
  have hd2_le : |deriv (deriv χ) x| ≤ max C₂ 0 := by
    rw [(hdχ2 x).deriv, abs_mul, abs_of_pos (by positivity)]
    have hc2 : |deriv (deriv stdUnitBump) (x / R)| ≤ max C₂ 0 := by
      rw [← Real.norm_eq_abs]; exact (hC₂ (x / R)).trans (le_max_left _ _)
    exact (mul_le_of_le_one_left (abs_nonneg _) hR2).trans hc2
  have hψ_pos : 0 ≤ heatCauchyWeight x := heatCauchyWeight_nonneg x
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg hψ_pos,
    abs_of_nonneg (stdUnitBump.nonneg : 0 ≤ χ x)]
  have t1 := mul_le_mul_of_nonneg_right hd2_le hψ_pos
  have t2 := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd1_le zero_le_two)
    (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left (abs_deriv_heatCauchyWeight_le x)
      (by positivity))
  have t3 := (mul_le_of_le_one_left (abs_nonneg _) (stdUnitBump.le_one : χ x ≤ 1)).trans
    (abs_deriv2_heatCauchyWeight_le x)
  nlinarith

private lemma contDiff_slice_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi (0 : ℝ) ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) : ContDiff ℝ 2 (f t) :=
  hf.comp_contDiff (contDiff_const.prodMk contDiff_id) fun _ ↦ ⟨ht, trivial⟩

private lemma hasDerivAt_fst_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : ℝ × ℝ → E} (hU : ContDiffOn ℝ 2 U (Set.Ioi (0 : ℝ) ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s ↦ U (s, x)) (fderiv ℝ U (t, x) (1, 0)) t := by
  have hx : (t, x) ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ) := ⟨ht, trivial⟩
  exact ((hU.differentiableOn (by simp)).differentiableAt
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds hx)).hasFDerivAt.comp_hasDerivAt
      t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

/-- Weighted-$L^2$ integrability of any bounded continuous profile against `heatCauchyWeight`. -/
lemma integrable_sq_mul_heatCauchyWeight {g : ℝ → ℝ} (hg : Continuous g) {B : ℝ}
    (hB : 0 ≤ B) (hbd : ∀ x : ℝ, |g x| ≤ B) :
    Integrable (fun x ↦ g x ^ 2 * heatCauchyWeight x) volume :=
  Integrable.mono' (integrable_heatCauchyWeight.const_mul (B ^ 2))
    ((hg.pow 2).mul contDiff_heatCauchyWeight.continuous).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      have hψ := heatCauchyWeight_nonneg x
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hψ)]
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq.mpr (by rw [abs_of_nonneg hB]; exact hbd x)) hψ)

private lemma heatCutoff_spatial_ibp_le {ε R K₀ M B : ℝ} (hε : 0 < ε) (hR : 1 ≤ R)
    (hK₀ : 0 ≤ K₀) (hB : 0 ≤ B) {g gₜ : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hgₜ : Continuous gₜ) (hpde : ∀ x : ℝ, gₜ x = ε * deriv (deriv g) x)
    (hΦ : ∀ x : ℝ, |deriv (deriv (heatCutoffWeight R)) x| ≤ K₀ * heatCauchyWeight x)
    (hbd : ∀ x : ℝ, |g x| ≤ B) (hE_le : ∫ x : ℝ, g x ^ 2 * heatCauchyWeight x ≤ M) :
    ∫ x in Set.Ioc (-3 * R) (3 * R), 2 * g x * gₜ x * heatCutoffWeight R x ≤
      ε * K₀ * M := by
  let I_R := Set.Ioc (-3 * R) (3 * R)
  have hΦ_cd : ContDiff ℝ 2 (heatCutoffWeight R) := contDiff_heatCutoffWeight R
  rcases contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) g from hg) with ⟨_, _, hg1'⟩
  rcases contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (1 + 1) (heatCutoffWeight R) from hΦ_cd) with ⟨_, _, hΦ1'⟩
  let G : ℝ → ℝ := fun x ↦
    2 * g x * deriv g x * heatCutoffWeight R x - g x ^ 2 * deriv (heatCutoffWeight R) x
  have hdG : ∀ x : ℝ, HasDerivAt G ((2 * deriv g x ^ 2 * heatCutoffWeight R x +
      2 * g x * deriv (deriv g) x * heatCutoffWeight R x) -
      g x ^ 2 * deriv (deriv (heatCutoffWeight R)) x) x := fun x ↦ by
    have hdg1 := (hg.differentiable (by simp) x).hasDerivAt
    have hdg2 := (hg1'.differentiable one_ne_zero x).hasDerivAt
    have hdΦ1 := (hΦ_cd.differentiable (by simp) x).hasDerivAt
    have hdΦ2 := (hΦ1'.differentiable one_ne_zero x).hasDerivAt
    exact ((((hdg1.const_mul 2).mul hdg2).mul hdΦ1).sub
      ((hdg1.fun_pow 2).mul hdΦ2)).congr_deriv (by dsimp; ring)
  have hG'_cont : Continuous (deriv G) := by
    rw [funext fun x ↦ (hdG x).deriv]
    exact ((((continuous_const.mul ((hg.continuous_deriv (by simp)).pow 2)).mul
      hΦ_cd.continuous).add (((continuous_const.mul hg.continuous).mul
        (hg1'.continuous_deriv le_rfl)).mul hΦ_cd.continuous)).sub
          ((hg.continuous.pow 2).mul (hΦ1'.continuous_deriv le_rfl)))
  have hintG : IntegrableOn (deriv G) I_R volume := hG'_cont.integrableOn_Ioc
  have hftc : ∫ x in I_R, deriv G x = 0 := by
    have hR0 : 0 < R := zero_lt_one.trans_le hR
    rw [← intervalIntegral.integral_of_le (by linarith : -3 * R ≤ 3 * R),
      intervalIntegral.integral_deriv_eq_sub' G rfl (fun x _ ↦ (hdG x).differentiableAt)
        hG'_cont.continuousOn]
    have h23 : 2 * R < 3 * R := by linarith
    have hpos_le : 3 * R ≤ |3 * R| := by rw [abs_of_pos (by linarith)]
    have hneg_le : 3 * R ≤ |-3 * R| := by
      rw [show (-3 * R : ℝ) = -(3 * R) by ring, abs_neg, abs_of_pos (by linarith)]
    simp only [G, heatCutoffWeight_eq_zero_of_lt_abs hR0 (h23.trans_le hpos_le),
      deriv_heatCutoffWeight_eq_zero_of_le_abs hR0 hpos_le,
      heatCutoffWeight_eq_zero_of_lt_abs hR0 (h23.trans_le hneg_le),
      deriv_heatCutoffWeight_eq_zero_of_le_abs hR0 hneg_le]
    ring
  have hpw : ∀ x : ℝ, 2 * g x * gₜ x * heatCutoffWeight R x ≤
      ε * deriv G x + ε * K₀ * (g x ^ 2 * heatCauchyWeight x) := fun x ↦ by
    rw [hpde x, (hdG x).deriv]
    have hΦ0 : 0 ≤ heatCutoffWeight R x := heatCutoffWeight_nonneg R x
    have hΦ2 : deriv (deriv (heatCutoffWeight R)) x ≤ K₀ * heatCauchyWeight x :=
      (le_abs_self _).trans (hΦ x)
    have hsq1 : 0 ≤ 2 * ε * deriv g x ^ 2 * heatCutoffWeight R x := by positivity
    have hsq2 : ε * (g x ^ 2 * deriv (deriv (heatCutoffWeight R)) x) ≤
        ε * K₀ * (g x ^ 2 * heatCauchyWeight x) := by
      have h1 := mul_le_mul_of_nonneg_left hΦ2 (sq_nonneg (g x))
      have h2 := mul_le_mul_of_nonneg_left h1 hε.le
      linarith
    linarith
  have hint_ψ := integrable_sq_mul_heatCauchyWeight hg.continuous hB hbd
  have hint_lhs : IntegrableOn (fun x ↦ 2 * g x * gₜ x * heatCutoffWeight R x) I_R volume :=
    (((continuous_const.mul hg.continuous).mul hgₜ).mul hΦ_cd.continuous).integrableOn_Ioc
  calc ∫ x in I_R, 2 * g x * gₜ x * heatCutoffWeight R x
      ≤ ∫ x in I_R, (ε * deriv G x + ε * K₀ * (g x ^ 2 * heatCauchyWeight x)) :=
        integral_mono hint_lhs ((hintG.const_mul ε).add (hint_ψ.integrableOn.const_mul _)) hpw
    _ = ε * (∫ x in I_R, deriv G x) +
          ε * K₀ * ∫ x in I_R, g x ^ 2 * heatCauchyWeight x := by
        rw [integral_add (hintG.const_mul ε) (hint_ψ.integrableOn.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ ε * K₀ * M := by
        rw [hftc, mul_zero, zero_add]
        exact mul_le_mul_of_nonneg_left ((setIntegral_le_integral hint_ψ
          (Filter.Eventually.of_forall fun x ↦
            mul_nonneg (sq_nonneg _) (heatCauchyWeight_nonneg x))).trans hE_le) (by positivity)

/-- Truncated spatial energy inequality for a $C^2$ solution of $\partial_t f = \varepsilon
\partial_{xx} f$ on $(0, \infty) \times \mathbb{R}$. -/
theorem heatCutoffEnergy_sub_le {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi (0 : ℝ) ×ˢ Set.univ))
    (hpde : ∀ t > 0, ∀ x : ℝ, deriv (fun s ↦ f s x) t = ε * deriv (deriv (f t)) x)
    {R : ℝ} (hR : 1 ≤ R) {K₀ : ℝ}
    (hΦ : ∀ x : ℝ, |deriv (deriv (heatCutoffWeight R)) x| ≤ K₀ * heatCauchyWeight x)
    {M B t₀ t₁ : ℝ} (hB : 0 ≤ B)
    (hbd : ∀ s ∈ Set.Icc t₀ t₁, ∀ x : ℝ, |f s x| ≤ B)
    (hE_le : ∀ s ∈ Set.Icc t₀ t₁, ∫ x : ℝ, f s x ^ 2 * heatCauchyWeight x ≤ M)
    (hK₀ : 0 ≤ K₀) (ht₀ : 0 < t₀) (ht₁ : t₀ ≤ t₁) :
    (∫ x in Set.Ioc (-3 * R) (3 * R), f t₁ x ^ 2 * heatCutoffWeight R x) -
        ∫ x in Set.Ioc (-3 * R) (3 * R), f t₀ x ^ 2 * heatCutoffWeight R x ≤
      ε * K₀ * M * (t₁ - t₀) := by
  have hΦ_cd : ContDiff ℝ 2 (heatCutoffWeight R) := contDiff_heatCutoffWeight R
  have hS_open : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hf_diff : ∀ s > 0, ContDiff ℝ 2 (f s) := fun _ hs ↦ contDiff_slice_of_contDiffOn hf hs
  have hft_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ f τ p.2) p.1)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    ((hf.continuousOn_fderiv_of_isOpen hS_open (by simp)).clm_apply continuousOn_const).congr
      fun p hp ↦ (hasDerivAt_fst_of_contDiffOn hf hp.1 p.2).deriv
  let I_R := Set.Ioc (-3 * R) (3 * R)
  let E_R : ℝ → ℝ := fun s ↦ ∫ x in I_R, f s x ^ 2 * heatCutoffWeight R x
  let E_R' : ℝ → ℝ := fun s ↦
    ∫ x in I_R, 2 * f s x * deriv (fun τ ↦ f τ x) s * heatCutoffWeight R x
  have hdE : ∀ s ∈ Set.Icc t₀ t₁, HasDerivAt E_R (E_R' s) s := fun s hs ↦ by
    have hs0 : 0 < s := ht₀.trans_le hs.1
    let J := Set.Icc (s / 2) (s + 1)
    have hJ_nhds : J ∈ nhds s := Icc_mem_nhds (by linarith) (by linarith)
    have hsub : J ×ˢ Set.Icc (-3 * R) (3 * R) ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ :=
      fun p hp ↦ by
        have hp1 : s / 2 ≤ p.1 := hp.1.1
        exact ⟨Set.mem_Ioi.mpr (by linarith), trivial⟩
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      ((((continuousOn_const.mul (hf.continuousOn.mono hsub)).mul (hft_cont.mono hsub)).mul
        (hΦ_cd.continuous.comp continuous_snd).continuousOn) : ContinuousOn
          (fun p : ℝ × ℝ ↦
            2 * f p.1 p.2 * deriv (fun τ ↦ f τ p.2) p.1 * heatCutoffWeight R p.2)
          (J ×ˢ Set.Icc (-3 * R) (3 * R)))
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict I_R)
      (bound := fun _ ↦ max C 0) hJ_nhds
      (Filter.mem_of_superset (Ioi_mem_nhds hs0) fun τ (hτ : 0 < τ) ↦
        (((hf_diff τ hτ).continuous.pow 2).mul hΦ_cd.continuous).aestronglyMeasurable)
      ((((hf_diff s hs0).continuous.pow 2).mul hΦ_cd.continuous).integrableOn_Ioc)
      ((((continuous_const.mul (hf_diff s hs0).continuous).mul
        (hft_cont.comp_continuous (continuous_const.prodMk continuous_id)
          fun x ↦ ⟨hs0, trivial⟩)).mul hΦ_cd.continuous).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx τ hτ ↦
        (hC (τ, x) ⟨hτ, hx.1.le, hx.2⟩).trans (le_max_left _ _))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      ((ae_restrict_mem measurableSet_Ioc).mono fun x _ τ hτ ↦ by
        have hτs : s / 2 ≤ τ := hτ.1
        have hτ0 : 0 < τ := by linarith
        have hdτ : HasDerivAt (fun r ↦ f r x) (deriv (fun r ↦ f r x) τ) τ :=
          (hasDerivAt_fst_of_contDiffOn hf hτ0 x).differentiableAt.hasDerivAt
        exact ((hdτ.fun_pow 2).mul_const (heatCutoffWeight R x)).congr_deriv
          (by dsimp; ring))).2
  have hE'_le : ∀ s ∈ Set.Icc t₀ t₁, E_R' s ≤ ε * K₀ * M := fun s hs ↦
    heatCutoff_spatial_ibp_le hε hR hK₀ hB (hf_diff s (ht₀.trans_le hs.1))
      (hft_cont.comp_continuous (continuous_const.prodMk continuous_id)
        fun _ ↦ ⟨ht₀.trans_le hs.1, trivial⟩)
      (hpde s (ht₀.trans_le hs.1)) hΦ (hbd s hs) (hE_le s hs)
  exact (convex_Icc t₀ t₁).image_sub_le_mul_sub_of_deriv_le
    (fun s hs ↦ (hdE s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hdE s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hdE s (interior_subset hs)).deriv ▸ hE'_le s (interior_subset hs))
    t₀ (Set.left_mem_Icc.mpr ht₁) t₁ (Set.right_mem_Icc.mpr ht₁) ht₁

/-- Full-line `heatCauchyWeight`-weighted $L^2$ energy increment bound for bounded $C^2$ solutions
of $\partial_t f = \varepsilon \partial_{xx} f$ on $[t_0, t_1] \subset (0, \infty)$. -/
theorem heatCauchyEnergy_sub_le {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi (0 : ℝ) ×ˢ Set.univ))
    (hpde : ∀ t > 0, ∀ x : ℝ, deriv (fun s ↦ f s x) t = ε * deriv (deriv (f t)) x)
    {K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hΦ : ∀ {R : ℝ}, 1 ≤ R → ∀ x : ℝ,
      |deriv (deriv (heatCutoffWeight R)) x| ≤ K₀ * heatCauchyWeight x)
    {M B t₀ t₁ : ℝ} (hB : 0 ≤ B)
    (hbd : ∀ s ∈ Set.Icc t₀ t₁, ∀ x : ℝ, |f s x| ≤ B)
    (hE_le : ∀ s ∈ Set.Icc t₀ t₁, ∫ x : ℝ, f s x ^ 2 * heatCauchyWeight x ≤ M)
    (ht₀ : 0 < t₀) (ht₁ : t₀ ≤ t₁) :
    (∫ x : ℝ, f t₁ x ^ 2 * heatCauchyWeight x) -
        ∫ x : ℝ, f t₀ x ^ 2 * heatCauchyWeight x ≤ ε * K₀ * M * (t₁ - t₀) := by
  have hfc : ∀ s ∈ Set.Icc t₀ t₁, Continuous (f s) := fun _ hs ↦
    (contDiff_slice_of_contDiffOn hf (ht₀.trans_le hs.1)).continuous
  have hint1 := integrable_sq_mul_heatCauchyWeight
    (hfc t₁ (Set.right_mem_Icc.mpr ht₁)) hB (hbd t₁ (Set.right_mem_Icc.mpr ht₁))
  have hint0 := integrable_sq_mul_heatCauchyWeight
    (hfc t₀ (Set.left_mem_Icc.mpr ht₁)) hB (hbd t₀ (Set.left_mem_Icc.mpr ht₁))
  let Sm : ℕ → Set ℝ := fun m ↦ Set.Ioc (-((m : ℝ) + 1)) ((m : ℝ) + 1)
  have htend : Filter.Tendsto (fun m : ℕ ↦
      ∫ x : ℝ, Set.indicator (Sm m) (fun y ↦ f t₁ y ^ 2 * heatCauchyWeight y) x)
      Filter.atTop (nhds (∫ x : ℝ, f t₁ x ^ 2 * heatCauchyWeight x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ f t₁ x ^ 2 * heatCauchyWeight x)
      (fun m ↦ hint1.aestronglyMeasurable.indicator measurableSet_Ioc) hint1
      (fun m ↦ Filter.Eventually.of_forall fun x ↦ by
        have hψ := heatCauchyWeight_nonneg x
        by_cases hx : x ∈ Sm m
        · rw [Set.indicator_of_mem hx, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (sq_nonneg _) hψ)]
        · rw [Set.indicator_of_notMem hx, norm_zero]; exact mul_nonneg (sq_nonneg _) hψ)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt |x|
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ hm⟩] with m hm
    have hmR : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
    have hmem : x ∈ Sm m := ⟨by linarith [(abs_lt.mp hN).1], by linarith [(abs_lt.mp hN).2]⟩
    exact (Set.indicator_of_mem hmem (fun y ↦ f t₁ y ^ 2 * heatCauchyWeight y)).symm
  have hle_m : ∀ m : ℕ, (∫ x : ℝ, Set.indicator (Sm m)
      (fun y ↦ f t₁ y ^ 2 * heatCauchyWeight y) x) ≤
      (∫ x : ℝ, f t₀ x ^ 2 * heatCauchyWeight x) + ε * K₀ * M * (t₁ - t₀) :=
    fun m ↦ by
    let R : ℝ := (m : ℝ) + 1
    have hR : 1 ≤ R := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hR0 : 0 < R := zero_lt_one.trans_le hR
    have hΦ_cd : ContDiff ℝ 2 (heatCutoffWeight R) := contDiff_heatCutoffWeight R
    have hcut := heatCutoffEnergy_sub_le hε hf hpde hR (hΦ hR) hB hbd hE_le hK₀ ht₀ ht₁
    rw [integral_indicator measurableSet_Ioc]
    have hlhs : ∫ x in Sm m, f t₁ x ^ 2 * heatCauchyWeight x ≤
        ∫ x in Set.Ioc (-3 * R) (3 * R), f t₁ x ^ 2 * heatCutoffWeight R x := by
      have hsub : Sm m ⊆ Set.Ioc (-3 * R) (3 * R) :=
        fun z hz ↦ ⟨by dsimp [Sm, R] at hz ⊢; linarith [hz.1],
          by dsimp [Sm, R] at hz ⊢; linarith [hz.2]⟩
      have heq : ∀ x ∈ Sm m,
          f t₁ x ^ 2 * heatCauchyWeight x = f t₁ x ^ 2 * heatCutoffWeight R x := fun x hx ↦ by
        rw [heatCutoffWeight_eq_of_abs_le hR0 (abs_le.mpr ⟨hx.1.le, hx.2⟩)]
      rw [setIntegral_congr_fun measurableSet_Ioc heq]
      exact setIntegral_mono_set
        (((hfc t₁ (Set.right_mem_Icc.mpr ht₁)).pow 2).mul hΦ_cd.continuous).integrableOn_Ioc
        (Filter.Eventually.of_forall fun x ↦
          mul_nonneg (sq_nonneg _) (heatCutoffWeight_nonneg R x))
        hsub.eventuallySubset
    have hrhs : ∫ x in Set.Ioc (-3 * R) (3 * R), f t₀ x ^ 2 * heatCutoffWeight R x ≤
        ∫ x : ℝ, f t₀ x ^ 2 * heatCauchyWeight x :=
      (integral_mono
        (((hfc t₀ (Set.left_mem_Icc.mpr ht₁)).pow 2).mul hΦ_cd.continuous).integrableOn_Ioc
        hint0.integrableOn (fun x ↦
          mul_le_mul_of_nonneg_left (heatCutoffWeight_le_heatCauchyWeight R x)
            (sq_nonneg _))).trans
        (setIntegral_le_integral hint0 (Filter.Eventually.of_forall fun x ↦
          mul_nonneg (sq_nonneg _) (heatCauchyWeight_nonneg x)))
    linarith
  linarith [le_of_tendsto htend (Filter.Eventually.of_forall hle_m)]

/-- Weighted-$L^2$ uniqueness for the one-dimensional heat equation: any uniformly bounded
classical $C^2$ solution $f$ of $\partial_t f = \varepsilon \partial_{xx} f$ on
$(0, \infty) \times \mathbb{R}$ with $\varepsilon > 0$ whose `heatCauchyWeight`-weighted $L^2$
energy tends to $0$ as $t \to 0^+$ vanishes identically on $(0, T] \times \mathbb{R}$. -/
theorem eq_zero_of_heat_pde_bdd {ε T B : ℝ} (hε : 0 < ε) (hT : 0 < T) (hB : 0 ≤ B)
    {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi (0 : ℝ) ×ˢ Set.univ))
    (hpde : ∀ t > 0, ∀ x : ℝ, deriv (fun s ↦ f s x) t = ε * deriv (deriv (f t)) x)
    (hbd : ∀ t ∈ Set.Ioc 0 T, ∀ x : ℝ, |f t x| ≤ B)
    (ht0 : Filter.Tendsto (fun t ↦ ∫ x : ℝ, f t x ^ 2 * heatCauchyWeight x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    ∀ t ∈ Set.Ioc 0 T, ∀ x : ℝ, f t x = 0 := by
  obtain ⟨K₀, hK₀, hΦ⟩ := heatCutoffWeight_deriv2_bound
  let E : ℝ → ℝ := fun t ↦ ∫ x : ℝ, f t x ^ 2 * heatCauchyWeight x
  have hE_nonneg : ∀ t > 0, 0 ≤ E t := fun t _ ↦
    integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (heatCauchyWeight_nonneg x)
  have hE_ub : ∀ t ∈ Set.Ioc 0 T, E t ≤ B ^ 2 * ∫ x : ℝ, heatCauchyWeight x :=
    fun t ht ↦ by
      have hfc : Continuous (f t) := (contDiff_slice_of_contDiffOn hf ht.1).continuous
      rw [← integral_const_mul]
      exact integral_mono (integrable_sq_mul_heatCauchyWeight hfc hB (hbd t ht))
        (integrable_heatCauchyWeight.const_mul (B ^ 2)) fun x ↦
          mul_le_mul_of_nonneg_right
            (sq_le_sq.mpr (by rw [abs_of_nonneg hB]; exact hbd t ht x))
            (heatCauchyWeight_nonneg x)
  let δ : ℝ := (2 * (ε * K₀ + 1))⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hεKδ : ε * K₀ * δ ≤ 2⁻¹ := by
    dsimp [δ]; rw [← div_eq_mul_inv]; exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hstep : ∀ k : ℕ, ∀ t ∈ Set.Ioc 0 (min T ((k : ℝ) * δ)), E t = 0 := by
    intro k; induction k with
    | zero => intro t ht; simp at ht
    | succ k ih =>
      intro t ht
      let a := min T ((k : ℝ) * δ)
      let b := min T (((k + 1 : ℕ) : ℝ) * δ)
      by_cases hta : t ≤ a
      · exact ih t ⟨ht.1, hta⟩
      · push Not at hta
        have ha0 : 0 ≤ a := le_min hT.le (by positivity)
        have hbT : b ≤ T := min_le_left _ _
        have hab : b - a ≤ δ := by
          dsimp [a, b]; rw [Nat.cast_add, Nat.cast_one]
          rcases le_total T ((k : ℝ) * δ) with hTk | hTk
          · rw [min_eq_left hTk, min_eq_left (by linarith)]; linarith
          · rw [min_eq_right hTk]; linarith [min_le_right T (((k : ℝ) + 1) * δ)]
        let S_ab := E '' Set.Ioc a b
        have hne : S_ab.Nonempty := ⟨E t, t, ⟨hta, ht.2⟩, rfl⟩
        have hbdd : BddAbove S_ab := ⟨B ^ 2 * ∫ x : ℝ, heatCauchyWeight x, by
          rintro _ ⟨s, hs, rfl⟩; exact hE_ub s ⟨ha0.trans_lt hs.1, hs.2.trans hbT⟩⟩
        let M := sSup S_ab
        have hM_nonneg : 0 ≤ M :=
          (hE_nonneg t ht.1).trans (le_csSup hbdd ⟨t, ⟨hta, ht.2⟩, rfl⟩)
        have hmul : ∀ d ≤ δ, ε * K₀ * M * d ≤ 2⁻¹ * M := fun d hd ↦
          calc ε * K₀ * M * d = (ε * K₀ * d) * M := by ring
            _ ≤ (ε * K₀ * δ) * M := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hd (by positivity)) hM_nonneg
            _ ≤ 2⁻¹ * M := mul_le_mul_of_nonneg_right hεKδ hM_nonneg
        have hle_half : ∀ s ∈ Set.Ioc a b, E s ≤ 2⁻¹ * M := fun s hs ↦ by
          rcases ha0.eq_or_lt with ha_eq | ha_pos
          · have hs0 : 0 < s := ha_eq ▸ hs.1
            have hlim : Filter.Tendsto (fun t₀ ↦ E t₀ + ε * K₀ * M * (s - t₀))
                (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 + ε * K₀ * M * (s - 0))) :=
              ht0.add ((continuous_const.mul (continuous_const.sub continuous_id)).continuousAt
                |>.continuousWithinAt)
            have hev : ∀ᶠ t₀ in nhdsWithin 0 (Set.Ioi 0),
                E s ≤ E t₀ + ε * K₀ * M * (s - t₀) := by
              rw [eventually_nhdsWithin_iff]
              filter_upwards [Iio_mem_nhds hs0] with t₀ ht₀_lt ht₀_pos
              have hsub := heatCauchyEnergy_sub_le (M := M) hε hf hpde hK₀.le hΦ hB
                (fun r hr ↦ hbd r ⟨ht₀_pos.trans_le hr.1, hr.2.trans (hs.2.trans hbT)⟩)
                (fun r hr ↦ le_csSup hbdd ⟨r, ⟨ha_eq.symm ▸ ht₀_pos.trans_le hr.1,
                  hr.2.trans hs.2⟩, rfl⟩)
                ht₀_pos ht₀_lt.le
              dsimp [E] at hsub ⊢; linarith
            linarith [ge_of_tendsto hlim hev, hmul s (by linarith [hs.2, hab])]
          · have hEa : E a = 0 := ih a ⟨ha_pos, le_rfl⟩
            have hsub := heatCauchyEnergy_sub_le (M := M) hε hf hpde hK₀.le hΦ hB
              (fun r hr ↦ hbd r ⟨ha_pos.trans_le hr.1, hr.2.trans (hs.2.trans hbT)⟩)
              (fun r hr ↦ by
                rcases hr.1.eq_or_lt with rfl | hlt
                · dsimp [E] at hEa; linarith
                · exact le_csSup hbdd ⟨r, ⟨hlt, hr.2.trans hs.2⟩, rfl⟩)
              ha_pos hs.1.le
            dsimp [E] at hsub hEa ⊢
            linarith [hmul (s - a) (by linarith [hs.2, hab])]
        have hM_le : M ≤ 2⁻¹ * M :=
          csSup_le hne fun _ ⟨s, hs, hEq⟩ ↦ hEq ▸ hle_half s hs
        have hM0 : M = 0 := le_antisymm (by linarith) hM_nonneg
        exact le_antisymm
          ((le_csSup hbdd ⟨t, ⟨hta, ht.2⟩, rfl⟩).trans_eq hM0) (hE_nonneg t ht.1)
  intro t ht x
  obtain ⟨k, hk⟩ := exists_nat_gt (T / δ)
  have hEt : E t = 0 :=
    hstep k t ⟨ht.1, le_min ht.2 (ht.2.trans ((div_le_iff₀ hδ).mp hk.le))⟩
  have hfc : Continuous (f t) := (contDiff_slice_of_contDiffOn hf ht.1).continuous
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun y ↦ mul_nonneg (sq_nonneg _) (heatCauchyWeight_nonneg y))
    (integrable_sq_mul_heatCauchyWeight hfc hB (hbd t ht))).mp hEt
  have hcont_prod : Continuous (fun y ↦ f t y ^ 2 * heatCauchyWeight y) :=
    (hfc.pow 2).mul contDiff_heatCauchyWeight.continuous
  have h0 : f t x ^ 2 * heatCauchyWeight x = 0 :=
    congrFun ((Continuous.ae_eq_iff_eq volume hcont_prod continuous_const).mp hae) x
  rcases mul_eq_zero.mp h0 with hsq | hψ0
  · exact sq_eq_zero_iff.mp hsq
  · linarith [heatCauchyWeight_pos x]

end ParabolicEnergyUniqueness

/-! ### Section 3: Uniform Bounds and Uniqueness for Counter-Propagating Viscous Solutions -/

section CounterPropViscosityUniqueness

/-- Uniform sup-norm bound on $(0, T] \times \mathbb{R}$ for a classical viscous conservation
solution with uniformly bounded spatial total variation and locally integrable initial datum. -/
theorem norm_viscousSolutionOn_le_on_Ioc {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ε C T : ℝ}
    {u₀ : ℝ → EuclideanSpace ℝ (Fin n)} {uε : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    (hu₀ : LocallyIntegrable u₀ volume) (hu : IsViscousConservationSolutionOn F ε u₀ uε)
    (hC : 0 ≤ C) (htv : ∀ t > 0, distributionalTV (uε t) ≤ ENNReal.ofReal C) (hT : 0 < T) :
    ∃ B ≥ 0, ∀ t ∈ Set.Ioc 0 T, ∀ x : ℝ, ‖uε t x‖ ≤ B := by
  have hcont_t : ∀ t > 0, Continuous (uε t) := fun _ ht ↦ (hu.contDiff_slice ht).continuous
  have ht0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (hu.tendsto_zero (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
  rw [ENNReal.toReal_zero] at ht0
  have hev := ht0.eventually (gt_mem_nhds zero_lt_one)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, _, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  let t_mid := min (T / 2) (δ / 2)
  have ht_mid : 0 < t_mid := lt_min (by positivity) (by positivity)
  have hsub_K : Set.Icc t_mid T ×ˢ ({0} : Set ℝ) ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ :=
    fun p hp ↦ ⟨ht_mid.trans_le hp.1.1, trivial⟩
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc.prod isCompact_singleton).exists_bound_of_continuousOn
    (hu.contDiffOn.continuousOn.mono hsub_K)
  let I01 := Set.Icc (0 : ℝ) 1
  have hu₀_int : IntegrableOn u₀ I01 volume := hu₀.integrableOn_isCompact isCompact_Icc
  let B₀ : ℝ := C + (∫ y in I01, ‖u₀ y‖) + 1 + max B₁ 0
  have h0_int : 0 ≤ ∫ y in I01, ‖u₀ y‖ := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨B₀, by dsimp [B₀]; positivity, fun t ht x ↦ ?_⟩
  have hosc : ∀ y : ℝ, ‖uε t x - uε t y‖ ≤ C :=
    norm_sub_le_of_continuous_distributionalTV_le hC (hcont_t t ht.1) (htv t ht.1) x
  by_cases hlt : t ≤ t_mid
  · have ht_δ : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact hlt.trans_lt ((min_le_right _ _).trans_lt (by linarith))
    have hdiff_lt : (eLpNorm (fun y ↦ uε t y - u₀ y) 1 (volume.restrict I01)).toReal < 1 :=
      hδ ht_δ ht.1
    have hint_u : IntegrableOn (uε t) I01 volume := (hcont_t t ht.1).integrableOn_Icc
    have hint_sub : IntegrableOn (fun y ↦ uε t y - u₀ y) I01 volume := hint_u.sub hu₀_int
    have hdiff_int : ∫ y in I01, ‖uε t y - u₀ y‖ ≤ 1 := by
      rw [eLpNorm_one_eq_lintegral_eNorm hint_sub.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hint_sub,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)] at hdiff_lt
      exact hdiff_lt.le
    have hconst_C : IntegrableOn (fun _ : ℝ ↦ C) I01 volume := continuous_const.integrableOn_Icc
    have hconst_x : IntegrableOn (fun _ : ℝ ↦ ‖uε t x‖) I01 volume :=
      continuous_const.integrableOn_Icc
    have hconst_le : ∫ y in I01, ‖uε t x‖ ≤
        ∫ y in I01, (C + (‖uε t y - u₀ y‖ + ‖u₀ y‖)) :=
      integral_mono hconst_x (hconst_C.add (hint_sub.norm.add hu₀_int.norm)) fun y ↦ by
        have h3 := norm_add_le (uε t x - uε t y) (uε t y)
        have h4 := norm_add_le (uε t y - u₀ y) (u₀ y)
        rw [sub_add_cancel] at h3 h4; linarith [hosc y]
    have hadd1 := integral_add hconst_C (hint_sub.norm.add hu₀_int.norm)
    have hadd2 := integral_add hint_sub.norm hu₀_int.norm
    dsimp only [Pi.add_apply] at hadd1 hadd2
    rw [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_smul,
      hadd1, setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_smul,
      hadd2] at hconst_le
    dsimp [B₀] at hconst_le ⊢; linarith [le_max_right B₁ 0]
  · push Not at hlt
    have h0_le : ‖uε t 0‖ ≤ max B₁ 0 :=
      (hB₁ (t, 0) ⟨⟨hlt.le, ht.2⟩, rfl⟩).trans (le_max_left _ _)
    have htr := norm_add_le (uε t x - uε t 0) (uε t 0)
    rw [sub_add_cancel] at htr
    dsimp [B₀]; linarith [hosc 0]

/-- Vanishing of the characteristic-shifted `heatCauchyWeight`-weighted $L^2$ energy as $t \to 0^+$
for any uniformly bounded profile converging to $0$ in $L^1_{\mathrm{loc}}(\mathbb{R})$. -/
theorem tendsto_heatCauchyEnergy_zero_of_tendsto_L1_loc {B c : ℝ} (hB : 0 ≤ B)
    {w : ℝ → ℝ → ℝ} (hwc : ∀ t > 0, Continuous (w t))
    (hbd : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ x : ℝ, |w t x| ≤ B)
    (hl1 : ∀ K : Set ℝ, IsCompact K →
      Filter.Tendsto (fun t ↦ eLpNorm (w t) 1 (volume.restrict K))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    Filter.Tendsto (fun t ↦ ∫ x : ℝ, w t (x + c * t) ^ 2 * heatCauchyWeight x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
  let dom : ℝ → ℝ := fun y ↦ B ^ 2 * heatCauchyWeight y
  let Sm : ℕ → Set ℝ := fun m ↦ Set.Ioc (-((m : ℝ) + 1)) ((m : ℝ) + 1)
  have hdom : Integrable dom volume := integrable_heatCauchyWeight.const_mul (B ^ 2)
  have ht_tail : Filter.Tendsto (fun m : ℕ ↦ ∫ x : ℝ, Set.indicator (Sm m)ᶜ dom x)
      Filter.atTop (nhds 0) := by
    have ht := tendsto_integral_of_dominated_convergence (bound := dom)
      (fun _ ↦ hdom.aestronglyMeasurable.indicator measurableSet_Ioc.compl) hdom
      (fun m ↦ Filter.Eventually.of_forall fun x ↦ by
        have hψ : 0 ≤ dom x := mul_nonneg (sq_nonneg _) (heatCauchyWeight_nonneg x)
        by_cases hx : x ∈ (Sm m)ᶜ
        · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg hψ]
        · rw [Set.indicator_of_notMem hx, norm_zero]; exact hψ)
      (Filter.Eventually.of_forall fun x ↦ by
        obtain ⟨N, hN⟩ := exists_nat_gt |x|
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ hm⟩] with m hm
        have hmR : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
        have hmem : x ∈ Sm m :=
          ⟨by linarith [(abs_lt.mp hN).1], by linarith [(abs_lt.mp hN).2]⟩
        exact (Set.indicator_of_notMem (not_not.mpr hmem) dom).symm)
    simpa only [integral_zero] using ht
  obtain ⟨m, hm⟩ :=
    (ht_tail.eventually (Metric.ball_mem_nhds 0 (half_pos hη))).exists_forall_of_atTop
  let R : ℝ := (m : ℝ) + 1
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have htail_lt : ∫ x in (Sm m)ᶜ, dom x < η / 2 := by
    have hm0 := hm m le_rfl
    rw [Real.dist_eq, sub_zero] at hm0
    rw [← integral_indicator measurableSet_Ioc.compl]
    exact (le_abs_self _).trans_lt hm0
  let K : Set ℝ := Set.Icc (-(R + |c|)) (R + |c|)
  have hl1_K := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hl1 K isCompact_Icc)
  rw [ENNReal.toReal_zero] at hl1_K
  have hev_K := hl1_K.eventually
    (gt_mem_nhds (div_pos (half_pos hη) (add_pos_of_nonneg_of_pos hB zero_lt_one)))
  rw [eventually_nhdsWithin_iff] at hev_K ⊢
  filter_upwards [hev_K, Iio_mem_nhds zero_lt_one] with t ht_K ht_lt1 ht_pos
  have ht0 : 0 < t := ht_pos
  have ht1 : t < 1 := ht_lt1
  have ht_Ioc : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht0, ht1.le⟩
  have hfc : Continuous (fun x ↦ w t (x + c * t)) :=
    (hwc t ht0).comp (continuous_id.add continuous_const)
  have hint := integrable_sq_mul_heatCauchyWeight hfc hB fun x ↦ hbd t ht_Ioc (x + c * t)
  have hnonneg : 0 ≤ ∫ x : ℝ, w t (x + c * t) ^ 2 * heatCauchyWeight x :=
    integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (heatCauchyWeight_nonneg x)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg,
    ← integral_add_compl (s := Sm m) measurableSet_Ioc hint]
  have h2 : ∫ x in (Sm m)ᶜ, w t (x + c * t) ^ 2 * heatCauchyWeight x ≤
      ∫ x in (Sm m)ᶜ, dom x :=
    integral_mono hint.integrableOn hdom.integrableOn fun x ↦
      mul_le_mul_of_nonneg_right
        (sq_le_sq.mpr (by rw [abs_of_nonneg hB]; exact hbd t ht_Ioc (x + c * t)))
        (heatCauchyWeight_nonneg x)
  have h1 : ∫ x in Sm m, w t (x + c * t) ^ 2 * heatCauchyWeight x ≤
      (B + 1) * (eLpNorm (w t) 1 (volume.restrict K)).toReal := by
    have hwK : IntegrableOn (w t) K volume := (hwc t ht0).integrableOn_Icc
    rw [eLpNorm_one_eq_lintegral_eNorm hwK.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hwK,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hpw : ∀ x : ℝ, w t (x + c * t) ^ 2 * heatCauchyWeight x ≤
        (B + 1) * |w t (x + c * t)| := fun x ↦
      calc w t (x + c * t) ^ 2 * heatCauchyWeight x
          ≤ w t (x + c * t) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left (heatCauchyWeight_le_one x) (sq_nonneg _)
        _ = |w t (x + c * t)| * |w t (x + c * t)| := by rw [mul_one, ← sq_abs, sq]
        _ ≤ (B + 1) * |w t (x + c * t)| := mul_le_mul_of_nonneg_right
            (by linarith [hbd t ht_Ioc (x + c * t)]) (abs_nonneg _)
    refine (integral_mono hint.integrableOn
      ((hfc.abs.const_mul (B + 1)).integrableOn_Ioc) hpw).trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    dsimp only [Sm, R, Real.norm_eq_abs]
    rw [← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_add_right (fun y ↦ |w t y|) (c * t),
      intervalIntegral.integral_of_le (by linarith)]
    have hsub_K : Set.Ioc (-R + c * t) (R + c * t) ⊆ K := fun y hy ↦ by
      have hc1 : -|c| ≤ c * t := by nlinarith [neg_abs_le c, abs_nonneg c]
      have hc2 : c * t ≤ |c| := by nlinarith [le_abs_self c, abs_nonneg c]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact setIntegral_mono_set hwK.norm (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      hsub_K.eventuallySubset
  have hB_lt : (B + 1) * (eLpNorm (w t) 1 (volume.restrict K)).toReal < η / 2 :=
    (mul_lt_mul_of_pos_left (ht_K ht_pos) (by positivity : 0 < B + 1)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  linarith

/-- Along characteristic-shifted spatial coordinates $z \mapsto z + c t$ with $c = -1$ on
coordinate $0$ and $c = 1$ on coordinate $1$, the difference of two classical viscous solutions of
`counterPropFlux` satisfies the scalar heat equation $\partial_t f = \varepsilon \partial_{zz} f$
for $t > 0$. -/
theorem shifted_coord_heat_pde_of_counterProp {ε : ℝ}
    {u₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {u₁ u₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu₁ : IsViscousConservationSolutionOn counterPropFlux ε u₀ u₁)
    (hu₂ : IsViscousConservationSolutionOn counterPropFlux ε u₀ u₂)
    (i : Fin 2) {c : ℝ} (hc : c = if i = 0 then -1 else 1) {t : ℝ} (ht : 0 < t) (z : ℝ) :
    deriv (fun s ↦ u₁ s (z + c * s) i - u₂ s (z + c * s) i) t =
      ε * deriv (deriv (fun y ↦ u₁ t (y + c * t) i - u₂ t (y + c * t) i)) z := by
  let f : ℝ → ℝ → ℝ := fun s y ↦ u₁ s (y + c * s) i - u₂ s (y + c * s) i
  change deriv (fun s ↦ f s z) t = ε * deriv (deriv (f t)) z
  let pi := EuclideanSpace.proj (𝕜 := ℝ) i
  have hopen : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  let W : ℝ × ℝ → ℝ := fun p ↦ pi (Function.uncurry u₁ p - Function.uncurry u₂ p)
  have hW_cd : ContDiffOn ℝ 2 W (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    pi.contDiff.comp_contDiffOn (hu₁.contDiffOn.sub hu₂.contDiffOn)
  let x := z + c * t
  have hx_mem : (t, x) ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ) := ⟨ht, trivial⟩
  have hW_diff : DifferentiableAt ℝ W (t, x) :=
    (hW_cd.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hx_mem)
  have hdt_curve : HasDerivAt (fun s : ℝ ↦ (s, z + c * s)) (1, c) t :=
    (hasDerivAt_id' t).prodMk (((hasDerivAt_const t z).add
      ((hasDerivAt_id' t).const_mul c)).congr_deriv (by ring))
  have hdf_t : deriv (fun s ↦ f s z) t = fderiv ℝ W (t, x) (1, c) := by
    have heq : (fun s ↦ f s z) = W ∘ fun s ↦ (s, z + c * s) :=
      funext fun s ↦ by simp [f, W, pi]
    rw [heq]; exact (hW_diff.hasFDerivAt.comp_hasDerivAt t hdt_curve).deriv
  have hW_t : fderiv ℝ W (t, x) (1, 0) =
      deriv (fun s ↦ u₁ s x) t i - deriv (fun s ↦ u₂ s x) t i := by
    have hd1 : HasDerivAt (fun s ↦ u₁ s x) _ t :=
      hasDerivAt_fst_of_contDiffOn hu₁.contDiffOn ht x
    have hd2 : HasDerivAt (fun s ↦ u₂ s x) _ t :=
      hasDerivAt_fst_of_contDiffOn hu₂.contDiffOn ht x
    have hdc : HasDerivAt (fun s ↦ W (s, x)) _ t := hasDerivAt_fst_of_contDiffOn hW_cd ht x
    have hpi : HasDerivAt (fun s ↦ W (s, x)) _ t := pi.hasFDerivAt.comp_hasDerivAt t (hd1.sub hd2)
    rw [← hdc.deriv, hpi.deriv, ← hd1.deriv, ← hd2.deriv]; simp [pi]
  have hW_x : fderiv ℝ W (t, x) (0, 1) = deriv (fun y ↦ W (t, y)) x :=
    (hW_diff.hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))).deriv.symm
  have hlin : (1, c) = ((1 : ℝ), (0 : ℝ)) + c • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hdf_t, hlin, map_add, map_smul, smul_eq_mul, hW_t, hW_x]
  have hu1_t : ContDiff ℝ 2 (u₁ t) := hu₁.contDiff_slice ht
  have hu2_t : ContDiff ℝ 2 (u₂ t) := hu₂.contDiff_slice ht
  have hflux_i : ∀ (v : ℝ → EuclideanSpace ℝ (Fin 2)), ContDiff ℝ 2 v →
      deriv (fun y ↦ counterPropFlux (v y)) x i = c * deriv (fun y ↦ pi (v y)) x :=
    fun v hv ↦ by
    have hdv := (hv.differentiable (by simp) x).hasDerivAt
    have hdF : HasDerivAt (fun y ↦ counterPropFlux (v y))
        (fderiv ℝ counterPropFlux (v x) (deriv v x)) x :=
      (hasFDerivAt_counterPropFlux (v x)).differentiableAt.hasFDerivAt.comp_hasDerivAt x hdv
    have hdpi : HasDerivAt (fun y ↦ pi (v y)) (pi (deriv v x)) x :=
      pi.hasFDerivAt.comp_hasDerivAt x hdv
    rw [hdF.deriv, hdpi.deriv, fderiv_counterPropFlux_apply, hc]
    fin_cases i <;> simp [pi]
  have hpde1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) (hu₁.pde_eq ht x)
  have hpde2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) (hu₂.pde_eq ht x)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hpde1 hpde2
  have hd_pi : ∀ (v : ℝ → EuclideanSpace ℝ (Fin 2)), ContDiff ℝ 2 v →
      deriv (deriv (fun y ↦ pi (v y))) x = deriv (deriv v) x i := fun v hv ↦ by
    rcases contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) v from hv) with ⟨_, _, hv1⟩
    have h1 : deriv (fun y ↦ pi (v y)) = fun y ↦ pi (deriv v y) :=
      funext fun y ↦ (pi.hasFDerivAt.comp_hasDerivAt y
        (hv.differentiable (by simp) y).hasDerivAt).deriv
    rw [h1]
    exact (pi.hasFDerivAt.comp_hasDerivAt x
      (hv1.differentiable one_ne_zero x).hasDerivAt).deriv
  have hw_d1 : deriv (fun y ↦ W (t, y)) =
      fun y ↦ deriv (fun r ↦ pi (u₁ t r)) y - deriv (fun r ↦ pi (u₂ t r)) y :=
    funext fun y ↦ (((pi.contDiff.comp hu1_t).differentiable (by simp) y).hasDerivAt.sub
      ((pi.contDiff.comp hu2_t).differentiable (by simp) y).hasDerivAt).deriv
  have hf_eq : f t = fun y ↦ W (t, y + c * t) := funext fun y ↦ by simp [f, W, pi]
  have hf_d1 : deriv (f t) = fun y ↦ deriv (fun r ↦ W (t, r)) (y + c * t) := by
    rw [hf_eq]; ext y
    have h1 := ((pi.contDiff.comp (hu1_t.sub hu2_t)).differentiable (by simp)
      (y + c * t)).hasDerivAt.comp y ((hasDerivAt_id' y).add_const (c * t))
    exact (h1.congr_deriv (mul_one _)).deriv
  have hf_d2 : deriv (deriv (f t)) z =
      deriv (deriv (u₁ t)) x i - deriv (deriv (u₂ t)) x i := by
    rcases contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) (fun r ↦ W (t, r)) from
        pi.contDiff.comp (hu1_t.sub hu2_t)) with ⟨_, _, hW2⟩
    have hsh2 : deriv (deriv (f t)) z = deriv (deriv (fun r ↦ W (t, r))) x := by
      rw [hf_d1]
      have h2 := (hW2.differentiable one_ne_zero x).hasDerivAt.comp z
        ((hasDerivAt_id' z).add_const (c * t))
      exact (h2.congr_deriv (mul_one _)).deriv
    have hsub2 : deriv (deriv (fun r ↦ W (t, r))) x =
        deriv (deriv (fun r ↦ pi (u₁ t r))) x - deriv (deriv (fun r ↦ pi (u₂ t r))) x := by
      rw [hw_d1]
      rcases contDiff_succ_iff_deriv.mp
        (show ContDiff ℝ (1 + 1) _ from pi.contDiff.comp hu1_t) with ⟨_, _, hc1⟩
      rcases contDiff_succ_iff_deriv.mp
        (show ContDiff ℝ (1 + 1) _ from pi.contDiff.comp hu2_t) with ⟨_, _, hc2⟩
      exact ((hc1.differentiable one_ne_zero x).hasDerivAt.sub
        (hc2.differentiable one_ne_zero x).hasDerivAt).deriv
    rw [hsh2, hsub2, hd_pi (u₁ t) hu1_t, hd_pi (u₂ t) hu2_t]
  rw [hf_d2, congrFun hw_d1 x]
  linarith [hflux_i (u₁ t) hu1_t, hflux_i (u₂ t) hu2_t]

/-- Pointwise parabolic uniqueness for classical viscosity solutions of `counterPropFlux` with
uniformly bounded spatial total variation and locally integrable initial datum. -/
theorem eq_of_viscousSolutionOn_counterPropFlux {ε C₁ C₂ : ℝ}
    {u₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {u₁ u₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu₀ : LocallyIntegrable u₀ volume)
    (hu₁ : IsViscousConservationSolutionOn counterPropFlux ε u₀ u₁)
    (hu₂ : IsViscousConservationSolutionOn counterPropFlux ε u₀ u₂)
    (hC₁ : 0 ≤ C₁) (htv₁ : ∀ t > 0, distributionalTV (u₁ t) ≤ ENNReal.ofReal C₁)
    (hC₂ : 0 ≤ C₂) (htv₂ : ∀ t > 0, distributionalTV (u₂ t) ≤ ENNReal.ofReal C₂) :
    ∀ t > 0, ∀ x : ℝ, u₁ t x = u₂ t x := by
  intro t₀ ht₀ x₀; ext i
  let T := max t₀ 1
  have hT : 0 < T := lt_max_of_lt_left ht₀
  obtain ⟨B₁, hB₁0, hB₁⟩ := norm_viscousSolutionOn_le_on_Ioc hu₀ hu₁ hC₁ htv₁ hT
  obtain ⟨B₂, hB₂0, hB₂⟩ := norm_viscousSolutionOn_le_on_Ioc hu₀ hu₂ hC₂ htv₂ hT
  let c : ℝ := if i = 0 then -1 else 1
  have hf_cd : ContDiffOn ℝ 2
      (Function.uncurry fun t z ↦ u₁ t (z + c * t) i - u₂ t (z + c * t) i)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
    let hsh : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2 + c * p.1)
    have hhsh : ContDiff ℝ 2 hsh :=
      contDiff_fst.prodMk (contDiff_snd.add (contDiff_const.mul contDiff_fst))
    have hfeq : (Function.uncurry fun t z ↦ u₁ t (z + c * t) i - u₂ t (z + c * t) i) =
        ((EuclideanSpace.proj (𝕜 := ℝ) i ∘
          (Function.uncurry u₁ - Function.uncurry u₂)) ∘ hsh) := by
      ext ⟨t, z⟩; simp [hsh]
    rw [hfeq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
      (hu₁.contDiffOn.sub hu₂.contDiffOn)).comp hhsh.contDiffOn fun p hp ↦ ⟨hp.1, trivial⟩
  have hbd_w : ∀ t ∈ Set.Ioc 0 T, ∀ y : ℝ, |u₁ t y i - u₂ t y i| ≤ B₁ + B₂ :=
    fun t ht y ↦ by
      rw [← Real.norm_eq_abs, ← PiLp.sub_apply]
      exact ((PiLp.norm_apply_le (u₁ t y - u₂ t y) i).trans (norm_sub_le _ _)).trans
        (add_le_add (hB₁ t ht y) (hB₂ t ht y))
  have hf_cont : ∀ t > 0, Continuous (fun y ↦ u₁ t y i - u₂ t y i) := fun t ht ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (hu₁.contDiff_slice ht).continuous).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (hu₂.contDiff_slice ht).continuous)
  have hl1_w : ∀ K : Set ℝ, IsCompact K →
      Filter.Tendsto (fun t ↦ eLpNorm (fun y ↦ u₁ t y i - u₂ t y i) 1 (volume.restrict K))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := fun K hK ↦ by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hu₁.tendsto_zero hK).add (hu₂.tendsto_zero hK))
      (Filter.Eventually.of_forall fun _ ↦ bot_le) ?_
    rw [eventually_nhdsWithin_iff]
    filter_upwards with t (ht : 0 < t)
    have hmono : eLpNorm (fun y ↦ u₁ t y i - u₂ t y i) 1 (volume.restrict K) ≤
        eLpNorm (fun y ↦ u₁ t y - u₂ t y) 1 (volume.restrict K) :=
      eLpNorm_mono_ae (p := 1) (μ := volume.restrict K)
        (hf_cont t ht).aestronglyMeasurable.restrict
        (Filter.Eventually.of_forall fun y ↦ by
          rw [← PiLp.sub_apply]
          exact PiLp.norm_apply_le (u₁ t y - u₂ t y) i)
    have htri_eq : (fun y ↦ u₁ t y - u₂ t y) =
        (fun y ↦ u₁ t y - u₀ y) - fun y ↦ u₂ t y - u₀ y :=
      funext fun y ↦ (sub_sub_sub_cancel_right (u₁ t y) (u₂ t y) (u₀ y)).symm
    rw [htri_eq] at hmono
    exact hmono.trans (eLpNorm_sub_le (p := 1) (μ := volume.restrict K) le_rfl)
  have hf0 := eq_zero_of_heat_pde_bdd
    (f := fun t z ↦ u₁ t (z + c * t) i - u₂ t (z + c * t) i)
    hu₁.epsilon_pos hT (add_nonneg hB₁0 hB₂0) hf_cd
    (fun t ht z ↦ shifted_coord_heat_pde_of_counterProp hu₁ hu₂ i rfl ht z)
    (fun t ht z ↦ hbd_w t ht (z + c * t))
    (tendsto_heatCauchyEnergy_zero_of_tendsto_L1_loc
      (w := fun t y ↦ u₁ t y i - u₂ t y i) (c := c) (add_nonneg hB₁0 hB₂0) hf_cont
      (fun t ht y ↦ hbd_w t ⟨ht.1, ht.2.trans (le_max_right _ _)⟩ y) hl1_w)
    t₀ ⟨ht₀, le_max_left _ _⟩ (x₀ - c * t₀)
  simp only [sub_add_cancel] at hf0
  exact sub_eq_zero.mp hf0

/-- Every constant state $c \in E$ defines a classical parabolic viscosity solution for any flux
$F : E \to E$ and viscosity parameter $\varepsilon > 0$. -/
theorem isViscousConservationSolutionOn_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) {ε : ℝ} (hε : 0 < ε) (c : E) :
    IsViscousConservationSolutionOn F ε (fun _ ↦ c) (fun _ _ ↦ c) := by
  refine isViscousConservationSolutionOn_iff.mpr ⟨hε, contDiffOn_const, Filter.EventuallyEq.rfl,
    fun _ _ ↦ by simp, fun t _ x ↦ ?_⟩
  rw [deriv_const t c, deriv_const x (F c), show deriv (fun _ : ℝ ↦ c) = fun _ ↦ (0 : E) from
    funext fun y ↦ deriv_const y c, deriv_const x (0 : E), add_zero, smul_zero]

/-- Any bounded-$\mathrm{BV}$ classical viscosity solution of `counterPropFlux` with constant
initial datum $u_0 \equiv c$ coincides identically with $c$ for all $t > 0$ and
$x \in \mathbb{R}$. -/
theorem eq_const_of_viscousSolutionOn_counterPropFlux {ε C : ℝ}
    {c : EuclideanSpace ℝ (Fin 2)} {uε : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : IsViscousConservationSolutionOn counterPropFlux ε (fun _ ↦ c) uε)
    (hC : 0 ≤ C) (htv : ∀ t > 0, distributionalTV (uε t) ≤ ENNReal.ofReal C) :
    ∀ t > 0, ∀ x : ℝ, uε t x = c := by
  have htv_c : distributionalTV (fun _ : ℝ ↦ c) ≤ ENNReal.ofReal 0 := by
    rw [distributionalTV_apply]
    refine sSup_le ?_
    rintro _ ⟨φ, hφ, rfl⟩
    let ψ : ℝ → ℝ := fun x ↦ inner ℝ c (φ x)
    have hψ_cd : ContDiff ℝ 1 ψ := (innerSL ℝ c).contDiff.comp hφ.contDiff
    have hψ_cs : HasCompactSupport ψ :=
      HasCompactSupport.comp_left hφ.hasCompactSupport (inner_zero_right c)
    have hψ_deriv : ∀ x : ℝ, deriv ψ x = inner ℝ c (deriv φ x) := fun x ↦
      ((innerSL ℝ c).hasFDerivAt.comp_hasDerivAt x
        (hφ.contDiff.differentiable one_ne_zero x).hasDerivAt).deriv
    have h0 : ∫ x : ℝ, inner ℝ c (deriv φ x) = 0 := by
      simp_rw [← hψ_deriv]
      exact integral_deriv_eq_zero_of_hasCompactSupport hψ_cd hψ_cs
    simp [h0]
  exact eq_of_viscousSolutionOn_counterPropFlux (locallyIntegrable_const c) hu
    (isViscousConservationSolutionOn_const counterPropFlux hu.epsilon_pos c) hC htv le_rfl
    fun _ _ ↦ htv_c

end CounterPropViscosityUniqueness

end MeasureTheory
