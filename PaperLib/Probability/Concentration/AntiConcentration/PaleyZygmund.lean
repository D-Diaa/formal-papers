/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Concentration.SubgaussianMomentClass

import Mathlib.Probability.Independence.Integration
import PaperLib.Probability.Moments.Cantelli

/-!
# Fourth-Moment Paley–Zygmund and Symmetrized Sub-Gaussian Window Bounds

Parameterized fourth-moment Paley–Zygmund lower bounds on truncated absolute-value windows
`{ω | a < |Z ω| ∧ |Z ω| < b}` and `{ω | a ≤ |Z ω| ∧ |Z ω| ≤ b}`, together with their
symmetrized specialization to differences `X - Y` of independent unit-variance sub-Gaussian
random variables in `PaperLib.ProbabilityTheory.IsSubgaussianUnitVar`. All results are proved
under standard Lean axioms.

## Main results

* `PaperLib.ProbabilityTheory.measureReal_abs_mem_Ioo_ge_of_integral_pow_four_le`,
  `PaperLib.ProbabilityTheory.measureReal_abs_mem_Icc_ge_of_integral_pow_four_le`: parameterized
  fourth-moment Paley–Zygmund truncation window bounds combining fourth-moment Paley–Zygmund
  anti-concentration with Markov's inequality on `Z ^ 2`.
* `PaperLib.ProbabilityTheory.IsSubgaussianUnitVar.measureReal_symm_mem_Ioo_ge`,
  `PaperLib.ProbabilityTheory.IsSubgaussianUnitVar.measureReal_symm_mem_Icc_ge`,
  `PaperLib.ProbabilityTheory.measureReal_symm_mem_Ioo_ge_of_hasLaw`,
  `PaperLib.ProbabilityTheory.measureReal_symm_mem_Icc_ge_of_hasLaw`: symmetrized window bounds
  for independent `IsSubgaussianUnitVar` random variables with `v₂ = 2` and `M₄ = 32 * B ^ 4 + 6`.

## References

* Roman Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge University Press, 2018. DOI: `10.1017/9781108231596`.
* Stéphane Boucheron, Gábor Lugosi, and Pascal Massart, *Concentration Inequalities: A
  Nonasymptotic Theory of Independence*, Oxford University Press, 2013.
  DOI: `10.1093/acprof:oso/9780199535255.001.0001`.
* Mark Rudelson and Roman Vershynin, "The Littlewood–Offord problem and invertibility of random
  matrices", *Advances in Mathematics* (2008). DOI: `10.1016/j.aim.2008.01.010`.
* Mark Rudelson and Roman Vershynin, "Smallest singular value of a random rectangular matrix",
  *Communications on Pure and Applied Mathematics* (2009). DOI: `10.1002/cpa.20294`.
-/

open MeasureTheory ProbabilityTheory Real Set

namespace PaperLib.ProbabilityTheory

section FourthMomentWindow

/-- **Parameterized fourth-moment Paley–Zygmund window bound (open interval)**: for a random
variable `Z ∈ L^4(P)` on a probability space with `∫ ω, Z ω ^ 2 ∂P = v₂ > 0` and
`∫ ω, Z ω ^ 4 ∂P ≤ M₄` (`0 < M₄`), every `θ ∈ (0, 1)`, `a ≥ 0` with `a ^ 2 ≤ θ * v₂`, and
`b > 0` satisfy
`(1 - θ) ^ 2 * v₂ ^ 2 / M₄ - v₂ / b ^ 2 ≤ P.real {ω | a < |Z ω| ∧ |Z ω| < b}`. -/
public theorem measureReal_abs_mem_Ioo_ge_of_integral_pow_four_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ4 : MemLp Z 4 P) {v₂ M₄ a b θ : ℝ}
    (hv₂_pos : 0 < v₂) (hv₂ : ∫ ω, Z ω ^ 2 ∂P = v₂)
    (hM₄_pos : 0 < M₄) (hM₄ : ∫ ω, Z ω ^ 4 ∂P ≤ M₄)
    (ha : 0 ≤ a) (hθ0 : 0 < θ) (hθ1 : θ < 1) (ha_le : a ^ 2 ≤ θ * v₂) (hb : 0 < b) :
    (1 - θ) ^ 2 * v₂ ^ 2 / M₄ - v₂ / b ^ 2 ≤ P.real {ω | a < |Z ω| ∧ |Z ω| < b} := by
  let Z₀ : Ω → ℝ := hZ4.aemeasurable.mk Z
  have hZ_ae : Z =ᵐ[P] Z₀ := hZ4.aemeasurable.ae_eq_mk
  have hZ₀4 : MemLp Z₀ 4 P := hZ4.ae_eq hZ_ae
  have hZ₀2_eq : ∫ ω, Z₀ ω ^ 2 ∂P = v₂ := by
    rw [← hv₂]
    exact integral_congr_ae (hZ_ae.symm.mono fun _ hω ↦ by simp only [hω])
  have hZ₀4_le : ∫ ω, Z₀ ω ^ 4 ∂P ≤ M₄ :=
    (le_of_eq (integral_congr_ae (hZ_ae.symm.mono fun _ hω ↦ by simp only [hω]))).trans hM₄
  have hZ₀4_pos : 0 < ∫ ω, Z₀ ω ^ 4 ∂P := by
    have hc := pow_three_integral_sq_le_sq_integral_abs_mul_integral_pow_four hZ₀4
    rw [hZ₀2_eq] at hc
    exact pos_of_mul_pos_right ((pow_pos hv₂_pos 3).trans_le hc) (sq_nonneg _)
  have hpz := paley_zygmund_pow_four_gt_of_integral_pow_four_pos
    hZ4.aemeasurable.measurable_mk hZ₀4 hθ0.le hθ1.le hZ₀4_pos
  rw [hZ₀2_eq] at hpz
  have hset_pz : P.real {ω | θ * v₂ < Z₀ ω ^ 2} ≤ P.real {ω | a < |Z ω|} := by
    rw [measureReal_def, measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
    filter_upwards [hZ_ae] with ω hω hlt
    rw [hω]
    refine (sq_lt_sq₀ ha (abs_nonneg (Z₀ ω))).mp ?_
    rw [sq_abs]
    exact ha_le.trans_lt hlt
  have hdiv_pz : (1 - θ) ^ 2 * v₂ ^ 2 / M₄ ≤ P.real {ω | a < |Z ω|} := by
    have hnum : (1 - θ) ^ 2 * v₂ ^ 2 / M₄ ≤ (1 - θ) ^ 2 * v₂ ^ 2 / ∫ ω, Z₀ ω ^ 4 ∂P := by
      rw [div_le_div_iff₀ hM₄_pos hZ₀4_pos]
      exact mul_le_mul_of_nonneg_left hZ₀4_le (by positivity)
    exact hnum.trans (hpz.trans hset_pz)
  have hZ2 : MemLp Z 2 P := hZ4.mono_exponent (by norm_num)
  have hZ_sq_int : Integrable (fun ω ↦ Z ω ^ 2) P := by
    simpa only [Real.norm_eq_abs, sq_abs] using hZ2.integrable_norm_pow two_ne_zero
  have hmarkov : P.real {ω | b ≤ |Z ω|} ≤ v₂ / b ^ 2 := by
    have hmul : b ^ 2 * P.real {ω | b ^ 2 ≤ Z ω ^ 2} ≤ v₂ := by
      rw [← hv₂]
      exact mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω ↦ sq_nonneg (Z ω))
        hZ_sq_int (b ^ 2)
    have hsub_sq : {ω | b ≤ |Z ω|} ⊆ {ω | b ^ 2 ≤ Z ω ^ 2} := by
      intro ω hω
      change b ^ 2 ≤ Z ω ^ 2
      simpa only [sq_abs] using pow_le_pow_left₀ hb.le hω 2
    have hmeas_le : P.real {ω | b ≤ |Z ω|} ≤ P.real {ω | b ^ 2 ≤ Z ω ^ 2} :=
      measureReal_mono hsub_sq (measure_ne_top P _)
    exact hmeas_le.trans ((le_div_iff₀' (pow_pos hb 2)).mpr hmul)
  have hsub : {ω | a < |Z ω|} ⊆ {ω | a < |Z ω| ∧ |Z ω| < b} ∪ {ω | b ≤ |Z ω|} :=
    fun ω hω ↦ (lt_or_ge |Z ω| b).imp (fun hlt ↦ ⟨hω, hlt⟩) id
  have hunion := (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
  linarith

/-- **Parameterized fourth-moment Paley–Zygmund window bound (closed interval)**: for a random
variable `Z ∈ L^4(P)` on a probability space with `∫ ω, Z ω ^ 2 ∂P = v₂ > 0` and
`∫ ω, Z ω ^ 4 ∂P ≤ M₄` (`0 < M₄`), every `θ ∈ (0, 1)`, `a ≥ 0` with `a ^ 2 ≤ θ * v₂`, and
`b > 0` satisfy
`(1 - θ) ^ 2 * v₂ ^ 2 / M₄ - v₂ / b ^ 2 ≤ P.real {ω | a ≤ |Z ω| ∧ |Z ω| ≤ b}`. -/
public theorem measureReal_abs_mem_Icc_ge_of_integral_pow_four_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ4 : MemLp Z 4 P) {v₂ M₄ a b θ : ℝ}
    (hv₂_pos : 0 < v₂) (hv₂ : ∫ ω, Z ω ^ 2 ∂P = v₂)
    (hM₄_pos : 0 < M₄) (hM₄ : ∫ ω, Z ω ^ 4 ∂P ≤ M₄)
    (ha : 0 ≤ a) (hθ0 : 0 < θ) (hθ1 : θ < 1) (ha_le : a ^ 2 ≤ θ * v₂) (hb : 0 < b) :
    (1 - θ) ^ 2 * v₂ ^ 2 / M₄ - v₂ / b ^ 2 ≤ P.real {ω | a ≤ |Z ω| ∧ |Z ω| ≤ b} :=
  (measureReal_abs_mem_Ioo_ge_of_integral_pow_four_le hZ4 hv₂_pos hv₂ hM₄_pos hM₄ ha hθ0 hθ1
    ha_le hb).trans (measureReal_mono (fun _ ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩) (measure_ne_top P _))

end FourthMomentWindow

section SymmetrizedPaleyZygmund

private lemma IsSubgaussianUnitVar.integrable_pow_of_le_four {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} {B : ℝ}
    (hX : IsSubgaussianUnitVar X P B) {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    Integrable (fun ω ↦ X ω ^ k) P := by
  have hk_mem : MemLp X (k : ENNReal) P :=
    hX.memLp_four.mono_exponent (by exact_mod_cast hk4)
  have hnorm : Integrable (fun ω ↦ ‖X ω‖ ^ k) P :=
    hk_mem.integrable_norm_pow (by omega)
  exact hnorm.mono' (hX.integrable.aestronglyMeasurable.pow k)
    (ae_of_all P fun ω ↦ by simp [Real.norm_eq_abs])

private lemma IsSubgaussianUnitVar.integral_pow_four_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {B : ℝ} (hX : IsSubgaussianUnitVar X P B) :
    ∫ ω, X ω ^ 4 ∂P ≤ 16 * B ^ 4 := by
  have h1 := hX.isSubgaussianMomentBounded.integral_abs_rpow_le (p := 4) (by norm_num)
  have hfun : (fun ω ↦ |X ω| ^ (4 : ℝ)) = fun ω ↦ X ω ^ 4 := by
    ext ω
    have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
    rw [h4, Real.rpow_natCast, (by decide : Even 4).pow_abs]
  rw [hfun] at h1
  have hpow : (B * Real.sqrt 4) ^ (4 : ℝ) = 16 * B ^ 4 := by
    rw [show (B * Real.sqrt 4) ^ (4 : ℝ) = (B * Real.sqrt 4) ^ (4 : ℕ) from
        Real.rpow_natCast (B * Real.sqrt 4) 4,
      mul_pow, show (Real.sqrt 4) ^ 4 = ((Real.sqrt 4) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by norm_num)]
    ring
  exact h1.trans_eq hpow

/-- **Symmetrized Paley–Zygmund window bound (open interval)**: if `X, Y : Ω → ℝ` are independent
on a probability space with `X, Y ∈ Γ_B`, then for every `θ ∈ (0, 1)`, `a ≥ 0` with
`a ^ 2 ≤ 2 * θ`, and `b > 0`, `4 * (1 - θ) ^ 2 / (32 * B ^ 4 + 6) - 2 / b ^ 2 ≤
P.real {ω | a < |X ω - Y ω| ∧ |X ω - Y ω| < b}`. -/
public theorem IsSubgaussianUnitVar.measureReal_symm_mem_Ioo_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} {B : ℝ} (hX : IsSubgaussianUnitVar X P B) (hY : IsSubgaussianUnitVar Y P B)
    (hind : IndepFun X Y P) {a b θ : ℝ}
    (ha : 0 ≤ a) (hθ0 : 0 < θ) (hθ1 : θ < 1) (ha_le : a ^ 2 ≤ 2 * θ) (hb : 0 < b) :
    4 * (1 - θ) ^ 2 / (32 * B ^ 4 + 6) - 2 / b ^ 2 ≤
      P.real {ω | a < |X ω - Y ω| ∧ |X ω - Y ω| < b} := by
  let Z : Ω → ℝ := fun ω ↦ X ω - Y ω
  have hZ4 : MemLp Z 4 P := hX.memLp_four.sub hY.memLp_four
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) P := hX.integrable_pow_of_le_four (by omega) (by omega)
  have hY2 : Integrable (fun ω ↦ Y ω ^ 2) P := hY.integrable_pow_of_le_four (by omega) (by omega)
  have hX3 : Integrable (fun ω ↦ X ω ^ 3) P := hX.integrable_pow_of_le_four (by omega) (by omega)
  have hY3 : Integrable (fun ω ↦ Y ω ^ 3) P := hY.integrable_pow_of_le_four (by omega) (by omega)
  have hX4 : Integrable (fun ω ↦ X ω ^ 4) P := hX.integrable_pow_of_le_four (by omega) (by omega)
  have hY4 : Integrable (fun ω ↦ Y ω ^ 4) P := hY.integrable_pow_of_le_four (by omega) (by omega)
  have hXY : Integrable (fun ω ↦ X ω * Y ω) P := hind.integrable_mul hX.integrable hY.integrable
  have hZ2_eq : ∫ ω, Z ω ^ 2 ∂P = 2 := by
    have hsub2 : Integrable (fun ω ↦ X ω ^ 2 - 2 * (X ω * Y ω)) P := hX2.sub (hXY.const_mul 2)
    rw [show (fun ω ↦ Z ω ^ 2) = fun ω ↦ (X ω ^ 2 - 2 * (X ω * Y ω)) + Y ω ^ 2 by
        ext ω; dsimp [Z]; ring,
      integral_add hsub2 hY2, integral_sub hX2 (hXY.const_mul 2), integral_const_mul,
      hind.integral_fun_mul_eq_mul_integral hX.integrable.aestronglyMeasurable
        hY.integrable.aestronglyMeasurable,
      hX.integral_eq_zero, hY.integral_eq_zero, hX.integral_sq_eq_one, hY.integral_sq_eq_one]
    ring
  have hZ4_le : ∫ ω, Z ω ^ 4 ∂P ≤ 32 * B ^ 4 + 6 := by
    have hind31 : IndepFun (fun ω ↦ X ω ^ 3) Y P :=
      hind.comp (by fun_prop : Measurable fun x : ℝ ↦ x ^ 3) measurable_id
    have hind22 : IndepFun (fun ω ↦ X ω ^ 2) (fun ω ↦ Y ω ^ 2) P :=
      hind.comp (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2)
        (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2)
    have hind13 : IndepFun X (fun ω ↦ Y ω ^ 3) P :=
      hind.comp measurable_id (by fun_prop : Measurable fun x : ℝ ↦ x ^ 3)
    have hi31 : Integrable (fun ω ↦ X ω ^ 3 * Y ω) P := hind31.integrable_mul hX3 hY.integrable
    have hi22 : Integrable (fun ω ↦ X ω ^ 2 * Y ω ^ 2) P := hind22.integrable_mul hX2 hY2
    have hi13 : Integrable (fun ω ↦ X ω * Y ω ^ 3) P := hind13.integrable_mul hX.integrable hY3
    have hA1 : Integrable (fun ω ↦ X ω ^ 4 - 4 * (X ω ^ 3 * Y ω)) P :=
      hX4.sub (hi31.const_mul 4)
    have hA2 : Integrable (fun ω ↦ (X ω ^ 4 - 4 * (X ω ^ 3 * Y ω)) + 6 * (X ω ^ 2 * Y ω ^ 2)) P :=
      hA1.add (hi22.const_mul 6)
    have hA3 : Integrable (fun ω ↦
        ((X ω ^ 4 - 4 * (X ω ^ 3 * Y ω)) + 6 * (X ω ^ 2 * Y ω ^ 2)) -
          4 * (X ω * Y ω ^ 3)) P :=
      hA2.sub (hi13.const_mul 4)
    rw [show (fun ω ↦ Z ω ^ 4) = fun ω ↦ (((X ω ^ 4 - 4 * (X ω ^ 3 * Y ω)) +
        6 * (X ω ^ 2 * Y ω ^ 2)) - 4 * (X ω * Y ω ^ 3)) + Y ω ^ 4 by ext ω; dsimp [Z]; ring,
      integral_add hA3 hY4, integral_sub hA2 (hi13.const_mul 4),
      integral_add hA1 (hi22.const_mul 6), integral_sub hX4 (hi31.const_mul 4),
      integral_const_mul, integral_const_mul, integral_const_mul,
      hind31.integral_fun_mul_eq_mul_integral hX3.aestronglyMeasurable
        hY.integrable.aestronglyMeasurable,
      hind22.integral_fun_mul_eq_mul_integral hX2.aestronglyMeasurable hY2.aestronglyMeasurable,
      hind13.integral_fun_mul_eq_mul_integral hX.integrable.aestronglyMeasurable
        hY3.aestronglyMeasurable,
      hX.integral_eq_zero, hY.integral_eq_zero, hX.integral_sq_eq_one, hY.integral_sq_eq_one]
    have hbX := hX.integral_pow_four_le
    have hbY := hY.integral_pow_four_le
    linarith
  have hM₄_pos : 0 < 32 * B ^ 4 + 6 := by positivity
  have hmain := measureReal_abs_mem_Ioo_ge_of_integral_pow_four_le hZ4 (v₂ := 2)
    (M₄ := 32 * B ^ 4 + 6) two_pos hZ2_eq hM₄_pos hZ4_le ha hθ0 hθ1
    (by simpa only [mul_comm 2 θ] using ha_le) hb
  refine hmain.trans_eq' ?_
  ring

/-- **Symmetrized Paley–Zygmund window bound (closed interval)**: if `X, Y : Ω → ℝ` are
independent on a probability space with `X, Y ∈ Γ_B`, then for every `θ ∈ (0, 1)`, `a ≥ 0` with
`a ^ 2 ≤ 2 * θ`, and `b > 0`, `4 * (1 - θ) ^ 2 / (32 * B ^ 4 + 6) - 2 / b ^ 2 ≤
P.real {ω | a ≤ |X ω - Y ω| ∧ |X ω - Y ω| ≤ b}`. -/
public theorem IsSubgaussianUnitVar.measureReal_symm_mem_Icc_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} {B : ℝ} (hX : IsSubgaussianUnitVar X P B) (hY : IsSubgaussianUnitVar Y P B)
    (hind : IndepFun X Y P) {a b θ : ℝ}
    (ha : 0 ≤ a) (hθ0 : 0 < θ) (hθ1 : θ < 1) (ha_le : a ^ 2 ≤ 2 * θ) (hb : 0 < b) :
    4 * (1 - θ) ^ 2 / (32 * B ^ 4 + 6) - 2 / b ^ 2 ≤
      P.real {ω | a ≤ |X ω - Y ω| ∧ |X ω - Y ω| ≤ b} :=
  (hX.measureReal_symm_mem_Ioo_ge hY hind ha hθ0 hθ1 ha_le hb).trans
    (measureReal_mono (fun _ ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩) (measure_ne_top P _))

/-- Identically-distributed `ProbabilityTheory.HasLaw` form of the open-interval symmetrized
Paley–Zygmund window bound. -/
public theorem measureReal_symm_mem_Ioo_ge_of_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} {B : ℝ} (hX : HasLaw X μ P) (hY : HasLaw Y μ P)
    (hind : IndepFun X Y P) (hμ : IsSubgaussianUnitVar id μ B) {a b θ : ℝ}
    (ha : 0 ≤ a) (hθ0 : 0 < θ) (hθ1 : θ < 1) (ha_le : a ^ 2 ≤ 2 * θ) (hb : 0 < b) :
    4 * (1 - θ) ^ 2 / (32 * B ^ 4 + 6) - 2 / b ^ 2 ≤
      P.real {ω | a < |X ω - Y ω| ∧ |X ω - Y ω| < b} := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  exact ((HasLaw.isSubgaussianUnitVar_iff hX).mpr hμ).measureReal_symm_mem_Ioo_ge
    ((HasLaw.isSubgaussianUnitVar_iff hY).mpr hμ) hind ha hθ0 hθ1 ha_le hb

/-- Identically-distributed `ProbabilityTheory.HasLaw` form of the closed-interval symmetrized
Paley–Zygmund window bound. -/
public theorem measureReal_symm_mem_Icc_ge_of_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} {B : ℝ} (hX : HasLaw X μ P) (hY : HasLaw Y μ P)
    (hind : IndepFun X Y P) (hμ : IsSubgaussianUnitVar id μ B) {a b θ : ℝ}
    (ha : 0 ≤ a) (hθ0 : 0 < θ) (hθ1 : θ < 1) (ha_le : a ^ 2 ≤ 2 * θ) (hb : 0 < b) :
    4 * (1 - θ) ^ 2 / (32 * B ^ 4 + 6) - 2 / b ^ 2 ≤
      P.real {ω | a ≤ |X ω - Y ω| ∧ |X ω - Y ω| ≤ b} := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  exact ((HasLaw.isSubgaussianUnitVar_iff hX).mpr hμ).measureReal_symm_mem_Icc_ge
    ((HasLaw.isSubgaussianUnitVar_iff hY).mpr hμ) hind ha hθ0 hθ1 ha_le hb

example :
    0 < ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
      {ω : ℝ × ℝ | 1 ≤ |ω.fst - ω.snd| ∧ |ω.fst - ω.snd| ≤ 64} := by
  let μ : Measure ℝ := gaussianReal 0 1
  let P : Measure (ℝ × ℝ) := μ.prod μ
  have hfst : HasLaw Prod.fst μ P := ⟨measurable_fst.aemeasurable, by simp [P]⟩
  have hsnd : HasLaw Prod.snd μ P := ⟨measurable_snd.aemeasurable, by simp [P]⟩
  have hind : IndepFun Prod.fst Prod.snd P :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr (by simp [P])
  have hbound := measureReal_symm_mem_Icc_ge_of_hasLaw hfst hsnd hind
    isSubgaussianUnitVar_gaussianReal_zero_one (a := 1) (b := 64) (θ := 1 / 2)
    zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpos : (0 : ℝ) < 4 * (1 - (1 / 2 : ℝ)) ^ 2 / (32 * (2 : ℝ) ^ 4 + 6) - 2 / 64 ^ 2 := by
    norm_num
  exact hpos.trans_le hbound

example :
    ¬ (4 * (1 - (1 / 2 : ℝ)) ^ 2 / (32 * (2 : ℝ) ^ 4 + 6) - 2 / 64 ^ 2 ≤
        (gaussianReal 0 1).real {x : ℝ | 1 ≤ |x - x| ∧ |x - x| ≤ 64}) := by
  have hempty : ({x : ℝ | 1 ≤ |x - x| ∧ |x - x| ≤ 64} : Set ℝ) = ∅ := by
    ext x; simp
  rw [hempty, measureReal_empty]
  norm_num

end SymmetrizedPaleyZygmund

end PaperLib.ProbabilityTheory
