/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Diffusion.FellerDiffusion

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Iterated-Potential Eigenfunctions and D'Alembert Fundamental Solutions on Natural Scale

On natural scale `StieltjesFunction.id` with strictly increasing speed `v : StieltjesFunction ℝ`,
this module constructs the strictly positive symmetric eigenfunction `fellerEigenPhi v lam` of
$D_v D_{\mathrm{id}} \phi = \lambda \phi$ ($\lambda > 0$) via iterated Feller potentials, proves
global Lebesgue integrability of $\phi_\lambda^{-2}$, and obtains the antitone and monotone
fundamental solutions `fellerPsiDown` and `fellerPsiUp` by D'Alembert reduction of order together
with their constant positive Wronskian right-derivative package under standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.fellerEigenPhi`: symmetric eigenfunction
  $\phi_\lambda(x) = \sum_{n=0}^\infty \lambda^n \Psi_n(x)$ anchored at $0$.
* `PaperLib.ProbabilityTheory.fellerPsiDown`, `PaperLib.ProbabilityTheory.fellerPsiUp`:
  antitone and monotone fundamental solutions of $D_v D_{\mathrm{id}} \psi = \lambda \psi$ via
  D'Alembert reduction of order.

## Main results

* `PaperLib.ProbabilityTheory.fellerIteratedPotential_id_le`,
  `PaperLib.ProbabilityTheory.hasFellerGen_fellerEigenPhi`,
  `PaperLib.ProbabilityTheory.integrable_inv_sq_fellerEigenPhi`:
  factorial upper bound on iterated potentials, generator identity $D_v D_{\mathrm{id}} \phi_\lambda
  = \lambda \phi_\lambda$, and integrability of $\phi_\lambda^{-2}$ on $\mathbb{R}$.
* `PaperLib.ProbabilityTheory.hasFellerGen_fellerPsiDown_and_antitone`,
  `PaperLib.ProbabilityTheory.hasFellerGen_fellerPsiUp_and_monotone`,
  `PaperLib.ProbabilityTheory.exists_wronskian_derivs_fellerPsi`:
  monotonicity/antitonicity of fundamental solutions and constant positive Wronskian package.

## References

* [W. Feller, *The parabolic differential equations and the associated semi-groups of
  transformations*][feller1952] (1952), Ann. of Math. (2) **55**, 468–519, doi:10.2307/1969644.
* [P. Mandl, *Analytical Treatment of One-Dimensional Markov Processes*][mandl1968] (1968),
  Grundlehren der mathematischen Wissenschaften **151**, Springer, Ch. II,
  ISBN 978-3-642-65023-2.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), 3rd ed., Springer,
  Theorem 33.12, doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61870-4.

## Tags

Feller diffusion, eigenfunction, Wronskian, D'Alembert reduction of order
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open _root_.ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Stieltjes and right-derivative fundamental theorem helpers -/

section AnalyticHelpers

private lemma id_measure_eq_volume : (StieltjesFunction.id).measure = (volume : Measure ℝ) :=
  Real.volume_eq_stieltjes_id.symm

private lemma isFiniteMeasure_stieltjes_Ioc (w : StieltjesFunction ℝ) (a b : ℝ) :
    IsFiniteMeasure (w.measure.restrict (Ioc a b)) := ⟨by simp [StieltjesFunction.measure_Ioc]⟩

private lemma stieltjes_measure_Ioc_ne_top (w : StieltjesFunction ℝ) (a b : ℝ) :
    w.measure (Ioc a b) ≠ ⊤ := by simp [StieltjesFunction.measure_Ioc]

private lemma integral_const_stieltjes_Ioc (w : StieltjesFunction ℝ) {a b : ℝ} (hab : a ≤ b)
    (c : ℝ) : ∫ _ in Ioc a b, c ∂w.measure = (w b - w a) * c := by
  rw [setIntegral_const, smul_eq_mul, Measure.real, StieltjesFunction.measure_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (w.mono hab))]

private lemma integrableOn_Ioc_of_continuous (w : StieltjesFunction ℝ) {g : ℝ → ℝ}
    (hg : Continuous g) (a b : ℝ) : IntegrableOn g (Ioc a b) w.measure :=
  (hg.continuousOn.integrableOn_Icc (μ := w.measure)).mono_set Ioc_subset_Icc_self

private lemma integrableOn_Ioc_of_meas_bdd (w : StieltjesFunction ℝ) {g : ℝ → ℝ}
    (hmeas : Measurable g) (a b M : ℝ) (hM : ∀ x ∈ Ioc a b, |g x| ≤ M) :
    IntegrableOn g (Ioc a b) w.measure := by
  have := isFiniteMeasure_stieltjes_Ioc w a b
  refine Integrable.of_bound hmeas.aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simpa [Real.norm_eq_abs] using hM x hx

private lemma integrableOn_Ioc_of_monotone (w : StieltjesFunction ℝ) {g : ℝ → ℝ}
    (hg : Monotone g) (a b : ℝ) : IntegrableOn g (Ioc a b) w.measure :=
  integrableOn_Ioc_of_meas_bdd w hg.measurable a b (max |g a| |g b|) fun _ hx ↦
    abs_le.mpr ⟨by linarith [hg hx.1.le, neg_abs_le (g a), le_max_left |g a| |g b|],
      by linarith [hg hx.2, le_abs_self (g b), le_max_right |g a| |g b|]⟩

private lemma stieltjes_integral_Ioc_add (w : StieltjesFunction ℝ) {g : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hg1 : IntegrableOn g (Ioc a b) w.measure)
    (hg2 : IntegrableOn g (Ioc b c) w.measure) :
    (∫ x in Ioc a b, g x ∂w.measure) + ∫ x in Ioc b c, g x ∂w.measure =
      ∫ x in Ioc a c, g x ∂w.measure := by
  rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hg1 hg2,
    Ioc_union_Ioc_eq_Ioc hab hbc]

private noncomputable def signedStieltjes (w : StieltjesFunction ℝ) (g : ℝ → ℝ) (x₀ y : ℝ) : ℝ :=
  if x₀ ≤ y then ∫ z in Ioc x₀ y, g z ∂w.measure else -(∫ z in Ioc y x₀, g z ∂w.measure)

private lemma signedStieltjes_sub (w : StieltjesFunction ℝ) {g : ℝ → ℝ} (x₀ : ℝ)
    (hg : ∀ c d, IntegrableOn g (Ioc c d) w.measure) {a b : ℝ} (hab : a ≤ b) :
    signedStieltjes w g x₀ b - signedStieltjes w g x₀ a = ∫ z in Ioc a b, g z ∂w.measure := by
  dsimp only [signedStieltjes]; split_ifs with hb ha ha
  · linarith [stieltjes_integral_Ioc_add w ha hab (hg x₀ a) (hg a b)]
  · push Not at ha; linarith [stieltjes_integral_Ioc_add w ha.le hb (hg a x₀) (hg x₀ b)]
  · exfalso; exact hb (ha.trans hab)
  · push Not at ha hb; linarith [stieltjes_integral_Ioc_add w hab hb.le (hg a b) (hg b x₀)]

private lemma signedStieltjes_mono (w : StieltjesFunction ℝ) {g : ℝ → ℝ} (x₀ : ℝ)
    (hg : ∀ c d, IntegrableOn g (Ioc c d) w.measure) (hgnn : ∀ z, 0 ≤ g z) :
    Monotone (signedStieltjes w g x₀) := fun a b hab ↦ by
  have hnn := setIntegral_nonneg (μ := w.measure) (s := Ioc a b) measurableSet_Ioc fun z _ ↦ hgnn z
  linarith [signedStieltjes_sub w x₀ hg hab]

private lemma rightContinuous_signedStieltjes (v : StieltjesFunction ℝ) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (x₀ x : ℝ) :
    ContinuousWithinAt (signedStieltjes v g x₀) (Ici x) x := by
  obtain ⟨M, hM_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg_cont.continuousOn (s := Icc x (x + 1)))
  have hM : ∀ y ∈ Icc x (x + 1), |g y| ≤ M := fun y hy ↦ by
    simpa [Real.norm_eq_abs] using hM_raw y hy
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x ⟨le_rfl, by linarith⟩)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousWithinAt_iff.mp (v.right_continuous x) (ε / (M + 1)) (by positivity)
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun y hy hd ↦ ?_⟩
  have hy1 : y ≤ x + 1 := by
    have hlt : |y - x| < 1 := by simpa [Real.dist_eq] using hd.trans_le (min_le_right _ _)
    linarith [(abs_lt.mp hlt).2]
  have hdw : |v y - v x| < ε / (M + 1) := by
    simpa [Real.dist_eq] using hδ hy (hd.trans_le (min_le_left _ _))
  rw [Real.dist_eq, signedStieltjes_sub v x₀
    (fun c d ↦ integrableOn_Ioc_of_continuous v hg_cont c d) hy]
  have hle : |∫ z in Ioc x y, g z ∂v.measure| ≤ M * (v y - v x) :=
    abs_integral_le_integral_abs.trans <|
      (setIntegral_mono_on (integrableOn_Ioc_of_continuous v hg_cont x y).abs
        (integrableOn_const (stieltjes_measure_Ioc_ne_top v x y)) measurableSet_Ioc
        fun z hz ↦ hM z ⟨hz.1.le, hz.2.trans hy1⟩).trans_eq
        (by rw [integral_const_stieltjes_Ioc v hy]; ring)
  rw [abs_of_nonneg (sub_nonneg.mpr (v.mono hy))] at hdw
  have hmul : (M + 1) * (v y - v x) < ε :=
    (mul_lt_mul_of_pos_left hdw (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
  nlinarith [v.mono hy]

private lemma measurable_signedStieltjes_of_continuous (v : StieltjesFunction ℝ) {g : ℝ → ℝ}
    (hg : Continuous g) (a : ℝ) : Measurable (signedStieltjes v g a) := by
  have hp := fun c d ↦ integrableOn_Ioc_of_continuous v (g := fun z ↦ max (g z) 0)
    (hg.max continuous_const) c d
  have hn := fun c d ↦ integrableOn_Ioc_of_continuous v (g := fun z ↦ max (-g z) 0)
    (hg.neg.max continuous_const) c d
  have hsplit : ∀ c d, (∫ z in Ioc c d, g z ∂v.measure) =
      (∫ z in Ioc c d, max (g z) 0 ∂v.measure) - ∫ z in Ioc c d, max (-g z) 0 ∂v.measure :=
    fun c d ↦ (setIntegral_congr_fun measurableSet_Ioc fun z _ ↦
      (max_zero_sub_eq_self (g z)).symm).trans (integral_sub (hp c d) (hn c d))
  have hEq : signedStieltjes v g a = fun y ↦
      signedStieltjes v (fun z ↦ max (g z) 0) a y -
        signedStieltjes v (fun z ↦ max (-g z) 0) a y := funext fun y ↦ by
    dsimp only [signedStieltjes]; split_ifs <;> [rw [hsplit]; (rw [hsplit]; ring)]
  rw [hEq]
  exact (signedStieltjes_mono v a hp fun _ ↦ le_max_right _ _).measurable.sub
    (signedStieltjes_mono v a hn fun _ ↦ le_max_right _ _).measurable

/-- Right-derivative formula for a Lebesgue primitive with right-continuous integrand. -/
private lemma hasDerivWithinAt_Ioi_of_integral_Ioc {F D : ℝ → ℝ}
    (hFD : ∀ a b, a ≤ b → IntegrableOn D (Ioc a b) volume ∧ F b - F a = ∫ t in Ioc a b, D t)
    {x : ℝ} (hrc : ContinuousWithinAt D (Ici x) x) :
    HasDerivWithinAt F (D x) (Ioi x) x := by
  rw [hasDerivWithinAt_iff_tendsto, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hrc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun y hy hdist ↦ ?_⟩
  have hxy : x < y := hy; have hyx_pos : 0 < y - x := sub_pos.mpr hxy
  rw [Real.dist_eq, abs_of_pos hyx_pos] at hdist
  obtain ⟨hint, hsub⟩ := hFD x y hxy.le
  have hconst : (y - x) • D x = ∫ _ in Ioc x y, D x := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hxy.le, smul_eq_mul]
  have hdiff : F y - F x - (y - x) • D x = ∫ t in Ioc x y, (D t - D x) := by
    rw [hsub, hconst, ← integral_sub hint (integrableOn_const measure_Ioc_lt_top.ne)]
  have hbound : |∫ t in Ioc x y, (D t - D x)| ≤ (ε / 2) * (y - x) := by
    refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on (g := fun _ ↦ ε / 2)
      (hint.sub (integrableOn_const measure_Ioc_lt_top.ne)).abs
      (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc fun t ht ↦ ?_).trans_eq ?_)
    · have ht_dist : dist t x < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
        exact (sub_le_sub_right ht.2 x).trans_lt hdist
      simpa only [Pi.abs_apply, Pi.sub_apply, Real.dist_eq] using (hδ ht.1.le ht_dist).le
    · rw [setIntegral_const, Real.volume_real_Ioc_of_le hxy.le, smul_eq_mul, mul_comm]
  have hnorm_eq :
      dist (‖y - x‖⁻¹ * ‖F y - F x - (y - x) • D x‖) 0 =
        (y - x)⁻¹ * |∫ t in Ioc x y, (D t - D x)| := by
    rw [dist_zero_right, hdiff, Real.norm_eq_abs (y - x), abs_of_pos hyx_pos,
      Real.norm_eq_abs (∫ t in Ioc x y, (D t - D x)), Real.norm_eq_abs,
      abs_mul, abs_of_pos (inv_pos.mpr hyx_pos), abs_abs]
  rw [hnorm_eq]
  calc (y - x)⁻¹ * |∫ t in Ioc x y, (D t - D x)|
      ≤ (y - x)⁻¹ * ((ε / 2) * (y - x)) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hyx_pos.le)
    _ = ε / 2 := by field_simp [hyx_pos.ne']
    _ < ε := half_lt_self hε

end AnalyticHelpers

/-! ### 2. Iterated potentials and symmetric eigenfunction `fellerEigenPhi` -/

section Eigenfunction

private lemma continuous_fellerIteratedPotential_id (v : StieltjesFunction ℝ) :
    ∀ n : ℕ, Continuous (fellerIteratedPotential StieltjesFunction.id v 0 n)
  | 0 => continuous_const
  | n + 1 => (hasFellerGen_fellerIteratedPotential_succ continuous_id v 0 n).continuous
      continuous_id

/-- **Factorial growth bound on natural-scale iterated Feller potentials**: on `[-R, R]` (`R ≥ 0`),
`Ψ_n(x) ≤ (v R - v (-R))^n * |x|^n / n!`. -/
theorem fellerIteratedPotential_id_le {v : StieltjesFunction ℝ} {R : ℝ} (hR : 0 ≤ R) :
    ∀ (n : ℕ) {x : ℝ}, x ∈ Icc (-R) R →
      fellerIteratedPotential StieltjesFunction.id v 0 n x ≤
        (v R - v (-R)) ^ n * |x| ^ n / (n.factorial : ℝ)
  | 0, x, _ => by simp
  | n + 1, x, hx => by
    let VR : ℝ := v R - v (-R)
    have hVR : 0 ≤ VR := sub_nonneg.mpr (v.mono (by linarith))
    have hcont_n := continuous_fellerIteratedPotential_id v n
    rw [fellerIteratedPotential_succ_def, id_measure_eq_volume]
    split_ifs with hx0
    · have h_inner : ∀ y ∈ Ioc 0 x,
          (∫ z in Ioc 0 y, fellerIteratedPotential StieltjesFunction.id v 0 n z ∂v.measure) ≤
            VR ^ (n + 1) * y ^ n / (n.factorial : ℝ) := fun y hy ↦ by
        have hy_nn : 0 ≤ y := hy.1.le
        have hle_z : ∀ z ∈ Ioc 0 y,
            fellerIteratedPotential StieltjesFunction.id v 0 n z ≤
              VR ^ n * y ^ n / (n.factorial : ℝ) := fun z hz ↦ by
          have hz_mem : z ∈ Icc (-R) R := ⟨by linarith [hz.1], hz.2.trans (hy.2.trans hx.2)⟩
          refine (fellerIteratedPotential_id_le hR n hz_mem).trans ?_
          rw [abs_of_pos hz.1]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.1.le hz.2 n) (pow_nonneg hVR n))
            (Nat.cast_nonneg _)
        have hint := integrableOn_Ioc_of_continuous v hcont_n 0 y
        have h1 := setIntegral_mono_on (g := fun _ ↦ VR ^ n * y ^ n / (n.factorial : ℝ)) hint
          (integrableOn_const (stieltjes_measure_Ioc_ne_top v 0 y)) measurableSet_Ioc hle_z
        rw [integral_const_stieltjes_Ioc v hy_nn] at h1
        have hvy : v y - v 0 ≤ VR :=
          sub_le_sub (v.mono (hy.2.trans hx.2)) (v.mono (neg_nonpos.mpr hR))
        refine h1.trans ?_
        calc (v y - v 0) * (VR ^ n * y ^ n / (n.factorial : ℝ))
            ≤ VR * (VR ^ n * y ^ n / (n.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_right hvy (by positivity)
          _ = VR ^ (n + 1) * y ^ n / (n.factorial : ℝ) := by rw [pow_succ']; ring
      have h_outer_int : IntegrableOn
          (fun y ↦ ∫ z in Ioc 0 y, fellerIteratedPotential StieltjesFunction.id v 0 n z ∂v.measure)
          (Ioc 0 x) volume := by
        simpa only [id_measure_eq_volume] using integrableOn_Ioc_of_monotone StieltjesFunction.id
          (fun y₁ y₂ hy ↦ setIntegral_mono_set
            (integrableOn_Ioc_of_continuous v hcont_n 0 y₂)
            (.of_forall fun z ↦ fellerIteratedPotential_nonneg StieltjesFunction.id v 0 n z)
            (.of_forall (Ioc_subset_Ioc_right hy))) 0 x
      have h_rhs_cont : Continuous (fun y : ℝ ↦ VR ^ (n + 1) * y ^ n / (n.factorial : ℝ)) := by
        continuity
      have h2 := setIntegral_mono_on h_outer_int
        (h_rhs_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        measurableSet_Ioc h_inner
      have hprim : ∫ y in (0 : ℝ)..x, (VR ^ (n + 1) * y ^ n / (n.factorial : ℝ)) =
          VR ^ (n + 1) * |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        have hd : ∀ y ∈ uIcc (0 : ℝ) x,
            HasDerivAt (fun y : ℝ ↦ VR ^ (n + 1) * y ^ (n + 1) / ((n + 1).factorial : ℝ))
              (VR ^ (n + 1) * y ^ n / (n.factorial : ℝ)) y := fun y _ ↦ by
          have hp := ((hasDerivAt_pow (n + 1) y).const_mul (VR ^ (n + 1))).div_const
            ((n + 1).factorial : ℝ)
          have hd_eq : VR ^ (n + 1) * (((n + 1 : ℕ) : ℝ) * y ^ (n + 1 - 1)) /
              ((n + 1).factorial : ℝ) = VR ^ (n + 1) * y ^ n / (n.factorial : ℝ) := by
            simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
              Nat.cast_one]
            have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            field_simp [hpos.ne', Nat.factorial_ne_zero n]
          exact hd_eq ▸ hp
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (h_rhs_cont.intervalIntegrable 0 x),
          zero_pow (Nat.succ_ne_zero n), mul_zero, zero_div, sub_zero, abs_of_nonneg hx0]
      rw [intervalIntegral.integral_of_le hx0] at hprim
      exact h2.trans_eq hprim
    · push Not at hx0
      have h_inner : ∀ y ∈ Ioc x 0,
          (∫ z in Ioc y 0, fellerIteratedPotential StieltjesFunction.id v 0 n z ∂v.measure) ≤
            VR ^ (n + 1) * (-y) ^ n / (n.factorial : ℝ) := fun y hy ↦ by
        have hle_z : ∀ z ∈ Ioc y 0,
            fellerIteratedPotential StieltjesFunction.id v 0 n z ≤
              VR ^ n * (-y) ^ n / (n.factorial : ℝ) := fun z hz ↦ by
          have hz_mem : z ∈ Icc (-R) R := ⟨hx.1.trans (hy.1.le.trans hz.1.le), hz.2.trans hR⟩
          refine (fellerIteratedPotential_id_le hR n hz_mem).trans ?_
          have habs : |z| ≤ -y := by rw [abs_of_nonpos hz.2]; linarith [hz.1]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) habs n) (pow_nonneg hVR n))
            (Nat.cast_nonneg _)
        have hint := integrableOn_Ioc_of_continuous v hcont_n y 0
        have h1 := setIntegral_mono_on (g := fun _ ↦ VR ^ n * (-y) ^ n / (n.factorial : ℝ)) hint
          (integrableOn_const (stieltjes_measure_Ioc_ne_top v y 0)) measurableSet_Ioc hle_z
        rw [integral_const_stieltjes_Ioc v hy.2] at h1
        have hvy : v 0 - v y ≤ VR := sub_le_sub (v.mono hR) (v.mono (hx.1.trans hy.1.le))
        refine h1.trans ?_
        calc (v 0 - v y) * (VR ^ n * (-y) ^ n / (n.factorial : ℝ))
            ≤ VR * (VR ^ n * (-y) ^ n / (n.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_right hvy
                (div_nonneg (mul_nonneg (pow_nonneg hVR n)
                  (pow_nonneg (neg_nonneg.mpr hy.2) n)) (Nat.cast_nonneg _))
          _ = VR ^ (n + 1) * (-y) ^ n / (n.factorial : ℝ) := by rw [pow_succ']; ring
      have h_anti : Antitone (fun y ↦
          ∫ z in Ioc y 0, fellerIteratedPotential StieltjesFunction.id v 0 n z ∂v.measure) :=
        fun y₁ y₂ hy ↦ setIntegral_mono_set
          (integrableOn_Ioc_of_continuous v hcont_n y₁ 0)
          (.of_forall fun z ↦ fellerIteratedPotential_nonneg StieltjesFunction.id v 0 n z)
          (.of_forall (Ioc_subset_Ioc_left hy))
      have h_outer_int : IntegrableOn
          (fun y ↦ ∫ z in Ioc y 0, fellerIteratedPotential StieltjesFunction.id v 0 n z ∂v.measure)
          (Ioc x 0) volume := by
        have hm := integrableOn_Ioc_of_monotone StieltjesFunction.id
          (g := fun y ↦ -(∫ z in Ioc y 0,
            fellerIteratedPotential StieltjesFunction.id v 0 n z ∂v.measure))
          (fun _ _ h ↦ neg_le_neg (h_anti h)) x 0
        simpa [id_measure_eq_volume] using hm.neg
      have h_rhs_cont : Continuous (fun y : ℝ ↦ VR ^ (n + 1) * (-y) ^ n / (n.factorial : ℝ)) := by
        continuity
      have h2 := setIntegral_mono_on h_outer_int
        (h_rhs_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        measurableSet_Ioc h_inner
      have hprim : ∫ y in x..(0 : ℝ), (VR ^ (n + 1) * (-y) ^ n / (n.factorial : ℝ)) =
          VR ^ (n + 1) * |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        have hd : ∀ y ∈ uIcc x (0 : ℝ),
            HasDerivAt (fun y : ℝ ↦ -(VR ^ (n + 1) * (-y) ^ (n + 1) / ((n + 1).factorial : ℝ)))
              (VR ^ (n + 1) * (-y) ^ n / (n.factorial : ℝ)) y := fun y _ ↦ by
          have hp := (((hasDerivAt_id y).neg.pow (n + 1)).const_mul (VR ^ (n + 1))
            |>.div_const ((n + 1).factorial : ℝ)).neg
          have hd_eq : -(VR ^ (n + 1) * (((n + 1 : ℕ) : ℝ) * (-id y) ^ (n + 1 - 1) * -1) /
              ((n + 1).factorial : ℝ)) = VR ^ (n + 1) * (-y) ^ n / (n.factorial : ℝ) := by
            simp only [id_eq, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
              Nat.cast_one]
            have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            field_simp [hpos.ne', Nat.factorial_ne_zero n]
          exact hd_eq ▸ hp
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (h_rhs_cont.intervalIntegrable x 0),
          neg_zero, zero_pow (Nat.succ_ne_zero n), mul_zero, zero_div, neg_zero, zero_sub, neg_neg,
          abs_of_neg hx0]
      rw [intervalIntegral.integral_of_le hx0.le] at hprim
      exact h2.trans_eq hprim

/-- Symmetric eigenfunction $\phi_\lambda(x) = \sum_{n=0}^\infty \lambda^n \Psi_n(x)$ of
$D_v D_{\mathrm{id}} \phi = \lambda \phi$ anchored at $0$. -/
@[expose] noncomputable def fellerEigenPhi (v : StieltjesFunction ℝ) (lam x : ℝ) : ℝ :=
  ∑' n : ℕ, lam ^ n * fellerIteratedPotential StieltjesFunction.id v 0 n x

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.fellerEigenPhi`. -/
lemma fellerEigenPhi_def (v : StieltjesFunction ℝ) (lam x : ℝ) :
    fellerEigenPhi v lam x =
      ∑' n : ℕ, lam ^ n * fellerIteratedPotential StieltjesFunction.id v 0 n x := rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.fellerEigenPhi`. -/
@[simp, grind =]
lemma fellerEigenPhi_apply (v : StieltjesFunction ℝ) (lam x : ℝ) :
    fellerEigenPhi v lam x =
      ∑' n : ℕ, lam ^ n * fellerIteratedPotential StieltjesFunction.id v 0 n x := rfl

private lemma summable_fellerEigenPhi_bound (v : StieltjesFunction ℝ) {lam R : ℝ}
    (hlam : 0 ≤ lam) (hR : 0 ≤ R) :
    Summable (fun n : ℕ ↦ (lam * (v R - v (-R)) * R) ^ n / (n.factorial : ℝ)) ∧
      ∀ n : ℕ, ∀ x ∈ Icc (-R) R,
        ‖lam ^ n * fellerIteratedPotential StieltjesFunction.id v 0 n x‖ ≤
          (lam * (v R - v (-R)) * R) ^ n / (n.factorial : ℝ) := by
  refine ⟨Real.summable_pow_div_factorial _, fun n x hx ↦ ?_⟩
  have hnn := mul_nonneg (pow_nonneg hlam n)
    (fellerIteratedPotential_nonneg StieltjesFunction.id v 0 n x)
  rw [Real.norm_of_nonneg hnn]
  have hle := fellerIteratedPotential_id_le (v := v) hR n hx
  have habs : |x| ≤ R := abs_le.mpr hx
  have hVR : 0 ≤ v R - v (-R) := sub_nonneg.mpr (v.mono (by linarith))
  calc lam ^ n * fellerIteratedPotential StieltjesFunction.id v 0 n x
      ≤ lam ^ n * ((v R - v (-R)) ^ n * |x| ^ n / (n.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hle (pow_nonneg hlam n)
    _ ≤ lam ^ n * ((v R - v (-R)) ^ n * R ^ n / (n.factorial : ℝ)) := by
        gcongr
    _ = (lam * (v R - v (-R)) * R) ^ n / (n.factorial : ℝ) := by
        rw [mul_pow, mul_pow]; ring

private lemma summable_fellerEigenPhi (v : StieltjesFunction ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (x : ℝ) :
    Summable (fun n : ℕ ↦ lam ^ n * fellerIteratedPotential StieltjesFunction.id v 0 n x) := by
  obtain ⟨hsum, hbd⟩ := summable_fellerEigenPhi_bound v hlam (abs_nonneg x)
  exact hsum.of_norm_bounded fun n ↦ hbd n x (abs_le.mp le_rfl)

/-- **Continuity, lower bound, and eigenfunction equation for `fellerEigenPhi`**: for `lam > 0`,
`fellerEigenPhi v lam` is continuous, satisfies `fellerEigenPhi v lam 0 = 1` and
`1 + lam * fellerPotential id v 0 x ≤ fellerEigenPhi v lam x`, and solves
`HasFellerGen StieltjesFunction.id v (fellerEigenPhi v lam) (lam • fellerEigenPhi v lam)`. -/
theorem hasFellerGen_fellerEigenPhi (v : StieltjesFunction ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Continuous (fellerEigenPhi v lam) ∧
      fellerEigenPhi v lam 0 = 1 ∧
      (∀ x, 1 + lam * fellerPotential StieltjesFunction.id v 0 x ≤ fellerEigenPhi v lam x) ∧
      HasFellerGen StieltjesFunction.id v (fellerEigenPhi v lam) (lam • fellerEigenPhi v lam) := by
  let ϕ := fellerEigenPhi v lam
  have hcont_on (R : ℝ) (hR : 0 ≤ R) : ContinuousOn ϕ (Icc (-R) R) := by
    obtain ⟨hsum, hbd⟩ := summable_fellerEigenPhi_bound v hlam.le hR
    exact continuousOn_tsum
      (fun n ↦ (continuous_const.mul (continuous_fellerIteratedPotential_id v n)).continuousOn)
      hsum hbd
  have hϕ_cont : Continuous ϕ := continuous_iff_continuousAt.mpr fun x ↦ by
    let R := |x| + 1
    have hx_in : Icc (-R) R ∈ 𝓝 x :=
      Icc_mem_nhds (by dsimp [R]; linarith [neg_abs_le x]) (by dsimp [R]; linarith [le_abs_self x])
    exact (hcont_on R (by positivity)).continuousAt hx_in
  have hϕ0 : ϕ 0 = 1 := by
    dsimp [ϕ, fellerEigenPhi]
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp
  have hϕ_lb (x : ℝ) : 1 + lam * fellerPotential StieltjesFunction.id v 0 x ≤ ϕ x := by
    have hsum := summable_fellerEigenPhi v hlam.le x
    have hle := hsum.sum_le_tsum ({0, 1} : Finset ℕ)
      (fun n _ ↦ mul_nonneg (pow_nonneg hlam.le n)
        (fellerIteratedPotential_nonneg StieltjesFunction.id v 0 n x))
    dsimp only [ϕ, fellerEigenPhi]
    simpa [Finset.sum_pair zero_ne_one] using hle
  let Dϕ : ℝ → ℝ := signedStieltjes v (fun z ↦ lam * ϕ z) 0
  have hlam_cont : Continuous (fun z ↦ lam * ϕ z) := continuous_const.mul hϕ_cont
  have hD_mono : Monotone Dϕ := signedStieltjes_mono v 0
    (fun c d ↦ integrableOn_Ioc_of_continuous v hlam_cont c d)
    (fun z ↦ mul_nonneg hlam.le (by
      linarith [hϕ_lb z,
        mul_nonneg hlam.le (fellerPotential_nonneg StieltjesFunction.id v 0 z)]))
  have hD_int_u : ∀ a b, IntegrableOn Dϕ (Ioc a b) (StieltjesFunction.id).measure :=
    fun a b ↦ integrableOn_Ioc_of_monotone StieltjesFunction.id hD_mono a b
  have hhas_v (a b : ℝ) :
      HasSum (fun n : ℕ ↦ lam ^ (n + 1) *
          ∫ z in Ioc a b, fellerIteratedPotential StieltjesFunction.id v 0 n z ∂v.measure)
        (∫ z in Ioc a b, (lam * ϕ z) ∂v.measure) := by
    by_cases hab : a ≤ b
    · let R := max |a| |b| + 1
      obtain ⟨hsum_bd, hbd⟩ := summable_fellerEigenPhi_bound v hlam.le (by positivity : 0 ≤ R)
      have hsub_R : Ioc a b ⊆ Icc (-R) R := fun z hz ↦
        ⟨by dsimp [R]; linarith [hz.1, neg_abs_le a, le_max_left |a| |b|],
         by dsimp [R]; linarith [hz.2, le_abs_self b, le_max_right |a| |b|]⟩
      have := isFiniteMeasure_stieltjes_Ioc v a b
      have hhas := MeasureTheory.hasSum_integral_of_dominated_convergence
        (μ := v.measure.restrict (Ioc a b))
        (F := fun n z ↦ lam ^ (n + 1) * fellerIteratedPotential StieltjesFunction.id v 0 n z)
        (f := fun z ↦ lam * ϕ z)
        (fun n _ ↦ lam * ((lam * (v R - v (-R)) * R) ^ n / (n.factorial : ℝ)))
        (fun n ↦ (continuous_const.mul
          (continuous_fellerIteratedPotential_id v n)).measurable.aestronglyMeasurable)
        (fun n ↦ by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
          have h1 := hbd n z (hsub_R hz)
          rw [pow_succ', mul_assoc, norm_mul, Real.norm_of_nonneg hlam.le]
          exact mul_le_mul_of_nonneg_left h1 hlam.le)
        (.of_forall fun _ ↦ hsum_bd.mul_left lam)
        (integrable_const _)
        (.of_forall fun z ↦ by
          have hs := (summable_fellerEigenPhi v hlam.le z).hasSum.mul_left lam
          dsimp only [ϕ, fellerEigenPhi]
          simpa only [pow_succ', mul_assoc] using hs)
      simpa only [integral_const_mul] using hhas
    · push Not at hab
      simp [Ioc_eq_empty_of_le hab.le]
  have hϕ_eq_signed (x : ℝ) : ϕ x - 1 = signedStieltjes StieltjesFunction.id Dϕ 0 x := by
    let R := |x| + 1
    obtain ⟨hsum_bd, hbd⟩ := summable_fellerEigenPhi_bound v hlam.le (by positivity : 0 ≤ R)
    have hshift : ϕ x - 1 =
        ∑' n : ℕ, lam ^ (n + 1) *
          fellerIteratedPotential StieltjesFunction.id v 0 (n + 1) x := by
      have hs := summable_fellerEigenPhi v hlam.le x
      have heq := hs.sum_add_tsum_nat_add 1
      simp only [Finset.sum_range_one, pow_zero, fellerIteratedPotential_zero, mul_one] at heq
      change ϕ x - 1 = _
      dsimp [ϕ, fellerEigenPhi]
      linarith
    have hbd_nn (n : ℕ) : 0 ≤ (lam * (v R - v (-R)) * R) ^ n / (n.factorial : ℝ) :=
      (norm_nonneg _).trans (hbd n 0
        ⟨by dsimp [R]; linarith [abs_nonneg x], by dsimp [R]; linarith [abs_nonneg x]⟩)
    rw [hshift]; dsimp only [signedStieltjes]; split_ifs with hx0
    · have := isFiniteMeasure_stieltjes_Ioc StieltjesFunction.id 0 x
      have hfn_meas (n : ℕ) : AEStronglyMeasurable
          (fun y ↦ lam ^ (n + 1) *
            ∫ z in Ioc 0 y, fellerIteratedPotential StieltjesFunction.id v 0 n z ∂v.measure)
          ((StieltjesFunction.id).measure.restrict (Ioc 0 x)) := by
        have hm : Monotone (fun y ↦
            ∫ z in Ioc 0 y, fellerIteratedPotential StieltjesFunction.id v 0 n z ∂v.measure) :=
          fun y₁ y₂ hy ↦ setIntegral_mono_set
            (integrableOn_Ioc_of_continuous v (continuous_fellerIteratedPotential_id v n) 0 y₂)
            (.of_forall fun _ ↦ fellerIteratedPotential_nonneg StieltjesFunction.id v 0 n _)
            (.of_forall (Ioc_subset_Ioc_right hy))
        exact (hm.measurable.const_mul _).aestronglyMeasurable
      have hdom (n : ℕ) : ∀ᵐ y ∂((StieltjesFunction.id).measure.restrict (Ioc 0 x)),
          ‖lam ^ (n + 1) *
            ∫ z in Ioc 0 y, fellerIteratedPotential StieltjesFunction.id v 0 n z ∂v.measure‖ ≤
          lam * (v R - v (-R)) * ((lam * (v R - v (-R)) * R) ^ n / (n.factorial : ℝ)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        have hnn : 0 ≤ ∫ z in Ioc 0 y,
            fellerIteratedPotential StieltjesFunction.id v 0 n z ∂v.measure :=
          setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
            fellerIteratedPotential_nonneg StieltjesFunction.id v 0 n _
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hlam.le _) hnn)]
        have hle_z : ∀ z ∈ Ioc 0 y,
            lam ^ n * fellerIteratedPotential StieltjesFunction.id v 0 n z ≤
              (lam * (v R - v (-R)) * R) ^ n / (n.factorial : ℝ) := fun z hz ↦ by
          have hzR : z ∈ Icc (-R) R :=
            ⟨by dsimp [R]; linarith [hz.1, abs_nonneg x],
             by dsimp [R]; linarith [hz.2, hy.2, le_abs_self x]⟩
          simpa [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hlam.le n)
            (fellerIteratedPotential_nonneg StieltjesFunction.id v 0 n z))] using hbd n z hzR
        have hint := integrableOn_Ioc_of_continuous v
          (g := fun z ↦ lam ^ n * fellerIteratedPotential StieltjesFunction.id v 0 n z)
          (continuous_const.mul (continuous_fellerIteratedPotential_id v n)) 0 y
        have h1 := setIntegral_mono_on hint
          (integrableOn_const (stieltjes_measure_Ioc_ne_top v 0 y)) measurableSet_Ioc hle_z
        rw [integral_const_mul, integral_const_stieltjes_Ioc v hy.1.le] at h1
        have hvy : v y - v 0 ≤ v R - v (-R) :=
          sub_le_sub (v.mono (by dsimp [R]; linarith [hy.2, le_abs_self x]))
            (v.mono (by dsimp [R]; linarith [abs_nonneg x]))
        calc lam ^ (n + 1) * ∫ z in Ioc 0 y,
                fellerIteratedPotential StieltjesFunction.id v 0 n z ∂v.measure
            = lam * (lam ^ n * ∫ z in Ioc 0 y,
                fellerIteratedPotential StieltjesFunction.id v 0 n z ∂v.measure) := by
              rw [pow_succ']; ring
          _ ≤ lam * ((v y - v 0) * ((lam * (v R - v (-R)) * R) ^ n / (n.factorial : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 hlam.le
          _ ≤ lam * ((v R - v (-R)) * ((lam * (v R - v (-R)) * R) ^ n / (n.factorial : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hvy (hbd_nn n)) hlam.le
          _ = lam * (v R - v (-R)) *
                ((lam * (v R - v (-R)) * R) ^ n / (n.factorial : ℝ)) := by ring
      have hhas := MeasureTheory.hasSum_integral_of_dominated_convergence
        (μ := (StieltjesFunction.id).measure.restrict (Ioc 0 x))
        (F := fun n y ↦ lam ^ (n + 1) *
          ∫ z in Ioc 0 y, fellerIteratedPotential StieltjesFunction.id v 0 n z ∂v.measure)
        (f := Dϕ)
        (fun n _ ↦
          lam * (v R - v (-R)) * ((lam * (v R - v (-R)) * R) ^ n / (n.factorial : ℝ)))
        hfn_meas hdom (.of_forall fun _ ↦ hsum_bd.mul_left _) (integrable_const _)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
          have hDy : Dϕ y = ∫ z in Ioc 0 y, (lam * ϕ z) ∂v.measure := by
            dsimp [Dϕ, signedStieltjes]; simp only [hy.1.le, ↓reduceIte]
          rw [hDy]
          exact hhas_v 0 y)
      have hterm (n : ℕ) :
          ∫ y in Ioc 0 x, (lam ^ (n + 1) *
              ∫ z in Ioc 0 y, fellerIteratedPotential StieltjesFunction.id v 0 n z ∂v.measure)
            ∂(StieltjesFunction.id).measure =
            lam ^ (n + 1) *
              fellerIteratedPotential StieltjesFunction.id v 0 (n + 1) x := by
        rw [integral_const_mul, fellerIteratedPotential_succ_def]
        simp only [hx0, ↓reduceIte]
      simpa only [hterm] using hhas.tsum_eq
    · push Not at hx0
      have := isFiniteMeasure_stieltjes_Ioc StieltjesFunction.id x 0
      have hD_neg : ∀ y ∈ Ioc x 0,
          -Dϕ y = ∫ z in Ioc y 0, (lam * ϕ z) ∂v.measure := fun y hy ↦ by
        dsimp [Dϕ, signedStieltjes]
        split_ifs with hy0
        · have hy_eq : y = 0 := le_antisymm hy.2 hy0
          subst hy_eq; simp
        · ring
      have hfn_meas (n : ℕ) : AEStronglyMeasurable
          (fun y ↦ lam ^ (n + 1) *
            ∫ z in Ioc y 0, fellerIteratedPotential StieltjesFunction.id v 0 n z ∂v.measure)
          ((StieltjesFunction.id).measure.restrict (Ioc x 0)) := by
        have hanti : Antitone (fun y ↦
            ∫ z in Ioc y 0, fellerIteratedPotential StieltjesFunction.id v 0 n z ∂v.measure) :=
          fun y₁ y₂ hy ↦ setIntegral_mono_set
            (integrableOn_Ioc_of_continuous v (continuous_fellerIteratedPotential_id v n) y₁ 0)
            (.of_forall fun _ ↦ fellerIteratedPotential_nonneg StieltjesFunction.id v 0 n _)
            (.of_forall (Ioc_subset_Ioc_left hy))
        exact (hanti.measurable.const_mul _).aestronglyMeasurable
      have hdom (n : ℕ) : ∀ᵐ y ∂((StieltjesFunction.id).measure.restrict (Ioc x 0)),
          ‖lam ^ (n + 1) *
            ∫ z in Ioc y 0, fellerIteratedPotential StieltjesFunction.id v 0 n z ∂v.measure‖ ≤
          lam * (v R - v (-R)) * ((lam * (v R - v (-R)) * R) ^ n / (n.factorial : ℝ)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        have hnn : 0 ≤ ∫ z in Ioc y 0,
            fellerIteratedPotential StieltjesFunction.id v 0 n z ∂v.measure :=
          setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
            fellerIteratedPotential_nonneg StieltjesFunction.id v 0 n _
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hlam.le _) hnn)]
        have hle_z : ∀ z ∈ Ioc y 0,
            lam ^ n * fellerIteratedPotential StieltjesFunction.id v 0 n z ≤
              (lam * (v R - v (-R)) * R) ^ n / (n.factorial : ℝ) := fun z hz ↦ by
          have hzR : z ∈ Icc (-R) R :=
            ⟨by dsimp [R]; linarith [hz.1, hy.1, neg_abs_le x],
             by dsimp [R]; linarith [hz.2, abs_nonneg x]⟩
          simpa [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hlam.le n)
            (fellerIteratedPotential_nonneg StieltjesFunction.id v 0 n z))] using hbd n z hzR
        have hint := integrableOn_Ioc_of_continuous v
          (g := fun z ↦ lam ^ n * fellerIteratedPotential StieltjesFunction.id v 0 n z)
          (continuous_const.mul (continuous_fellerIteratedPotential_id v n)) y 0
        have h1 := setIntegral_mono_on hint
          (integrableOn_const (stieltjes_measure_Ioc_ne_top v y 0)) measurableSet_Ioc hle_z
        rw [integral_const_mul, integral_const_stieltjes_Ioc v hy.2] at h1
        have hvy : v 0 - v y ≤ v R - v (-R) :=
          sub_le_sub (v.mono (by dsimp [R]; linarith [abs_nonneg x]))
            (v.mono (by dsimp [R]; linarith [hy.1, neg_abs_le x]))
        calc lam ^ (n + 1) * ∫ z in Ioc y 0,
                fellerIteratedPotential StieltjesFunction.id v 0 n z ∂v.measure
            = lam * (lam ^ n * ∫ z in Ioc y 0,
                fellerIteratedPotential StieltjesFunction.id v 0 n z ∂v.measure) := by
              rw [pow_succ']; ring
          _ ≤ lam * ((v 0 - v y) * ((lam * (v R - v (-R)) * R) ^ n / (n.factorial : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 hlam.le
          _ ≤ lam * ((v R - v (-R)) * ((lam * (v R - v (-R)) * R) ^ n / (n.factorial : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hvy (hbd_nn n)) hlam.le
          _ = lam * (v R - v (-R)) *
                ((lam * (v R - v (-R)) * R) ^ n / (n.factorial : ℝ)) := by ring
      have hhas := MeasureTheory.hasSum_integral_of_dominated_convergence
        (μ := (StieltjesFunction.id).measure.restrict (Ioc x 0))
        (F := fun n y ↦ lam ^ (n + 1) *
          ∫ z in Ioc y 0, fellerIteratedPotential StieltjesFunction.id v 0 n z ∂v.measure)
        (f := fun y ↦ -Dϕ y)
        (fun n _ ↦
          lam * (v R - v (-R)) * ((lam * (v R - v (-R)) * R) ^ n / (n.factorial : ℝ)))
        hfn_meas hdom (.of_forall fun _ ↦ hsum_bd.mul_left _) (integrable_const _)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
          rw [hD_neg y hy]
          exact hhas_v y 0)
      have hterm (n : ℕ) :
          ∫ y in Ioc x 0, (lam ^ (n + 1) *
              ∫ z in Ioc y 0, fellerIteratedPotential StieltjesFunction.id v 0 n z ∂v.measure)
            ∂(StieltjesFunction.id).measure =
            lam ^ (n + 1) *
              fellerIteratedPotential StieltjesFunction.id v 0 (n + 1) x := by
        rw [integral_const_mul, fellerIteratedPotential_succ_def]
        simp only [not_le.mpr hx0, ↓reduceIte]
      have hrhs : ∫ y in Ioc x 0, (-Dϕ y) ∂(StieltjesFunction.id).measure =
          -(∫ y in Ioc x 0, Dϕ y ∂(StieltjesFunction.id).measure) := integral_neg _
      rw [← hrhs]
      simpa only [hterm] using hhas.tsum_eq
  refine ⟨hϕ_cont, hϕ0, hϕ_lb, ?_⟩
  rw [hasFellerGen_iff]
  refine ⟨Dϕ, rightContinuous_signedStieltjes v hlam_cont 0, fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
  · exact ⟨integrableOn_Ioc_of_continuous v hlam_cont a b,
      signedStieltjes_sub v 0 (fun c d ↦ integrableOn_Ioc_of_continuous v hlam_cont c d) hab⟩
  · refine ⟨hD_int_u a b, ?_⟩
    have hsub := signedStieltjes_sub StieltjesFunction.id 0 hD_int_u hab
    linarith [hϕ_eq_signed a, hϕ_eq_signed b]

/-- **Square-reciprocal integrability of `fellerEigenPhi`**: when `v` is strictly increasing and
`lam > 0`, `x ↦ (fellerEigenPhi v lam x)⁻¹ ^ 2` is Lebesgue integrable on `ℝ` with strictly
positive integral. -/
theorem integrable_inv_sq_fellerEigenPhi {v : StieltjesFunction ℝ} (hv : StrictMono v)
    {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun x ↦ (fellerEigenPhi v lam x)⁻¹ ^ 2) volume ∧
      0 < ∫ x, (fellerEigenPhi v lam x)⁻¹ ^ 2 := by
  let ϕ := fellerEigenPhi v lam
  obtain ⟨hϕ_cont, _, hϕ_lb, _⟩ := hasFellerGen_fellerEigenPhi v hlam
  have hϕ_ge_one (x : ℝ) : 1 ≤ ϕ x := by
    linarith [hϕ_lb x, mul_nonneg hlam.le (fellerPotential_nonneg StieltjesFunction.id v 0 x)]
  let c : ℝ := min (v 1 - v 0) (v 0 - v (-1))
  have hc : 0 < c := lt_min (sub_pos.mpr (hv zero_lt_one)) (sub_pos.mpr (hv (by norm_num)))
  have hpot_lb : ∀ x, 2 ≤ |x| → (c / 2) * |x| ≤ fellerPotential StieltjesFunction.id v 0 x := by
    intro x hx
    rw [fellerPotential_def, id_measure_eq_volume]
    split_ifs with hx0
    · rw [abs_of_nonneg hx0] at hx ⊢
      have hint : IntegrableOn (fun y ↦ v y - v 0) (Ioc 0 x) volume := by
        simpa only [id_measure_eq_volume] using integrableOn_Ioc_of_monotone StieltjesFunction.id
          (fun _ _ h ↦ sub_le_sub_right (v.mono h) _) 0 x
      have hsub : Ioc (1 : ℝ) x ⊆ Ioc 0 x := Ioc_subset_Ioc_left zero_le_one
      have h1 : ∫ y in Ioc (1 : ℝ) x, (v y - v 0) ≤ ∫ y in Ioc 0 x, (v y - v 0) :=
        setIntegral_mono_set hint
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
              exact sub_nonneg.mpr (v.mono hy.1.le))
          (.of_forall hsub)
      have h2 : ∫ _ in Ioc (1 : ℝ) x, c ≤ ∫ y in Ioc (1 : ℝ) x, (v y - v 0) :=
        setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne) (hint.mono_set hsub)
          measurableSet_Ioc fun y hy ↦ (min_le_left _ _).trans (sub_le_sub_right (v.mono hy.1.le) _)
      rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul] at h2
      nlinarith
    · push Not at hx0
      rw [abs_of_neg hx0] at hx ⊢
      have hint_pos : IntegrableOn (fun y ↦ v y - v 0) (Ioc x 0) volume := by
        simpa only [id_measure_eq_volume] using integrableOn_Ioc_of_monotone StieltjesFunction.id
          (fun _ _ h ↦ sub_le_sub_right (v.mono h) _) x 0
      have hint : IntegrableOn (fun y ↦ v 0 - v y) (Ioc x 0) volume :=
        hint_pos.neg.congr_fun (fun y _ ↦ by simp only [Pi.neg_apply]; ring) measurableSet_Ioc
      have hsub : Ioc x (-1 : ℝ) ⊆ Ioc x 0 := Ioc_subset_Ioc_right (by norm_num)
      have h1 : ∫ y in Ioc x (-1 : ℝ), (v 0 - v y) ≤ ∫ y in Ioc x 0, (v 0 - v y) :=
        setIntegral_mono_set hint
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
              exact sub_nonneg.mpr (v.mono hy.2))
          (.of_forall hsub)
      have h2 : ∫ _ in Ioc x (-1 : ℝ), c ≤ ∫ y in Ioc x (-1 : ℝ), (v 0 - v y) :=
        setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne) (hint.mono_set hsub)
          measurableSet_Ioc fun y hy ↦ (min_le_right _ _).trans (sub_le_sub_left (v.mono hy.2) _)
      rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul] at h2
      nlinarith
  let κ : ℝ := min (1 / 5 : ℝ) (lam ^ 2 * c ^ 2 / 8)
  have hκ_pos : 0 < κ := lt_min (by norm_num) (by positivity)
  have hsq_lb (x : ℝ) : κ * (1 + x ^ 2) ≤ (ϕ x) ^ 2 := by
    rcases lt_or_ge (|x|) 2 with hx2 | hx2
    · have h1 : x ^ 2 ≤ 4 := by nlinarith [sq_abs x, abs_nonneg x]
      have h2 : κ ≤ 1 / 5 := min_le_left _ _
      have h3 : 1 ≤ (ϕ x) ^ 2 := by nlinarith [hϕ_ge_one x]
      nlinarith
    · have hϕ_lin : (lam * c / 2) * |x| ≤ ϕ x := by
        have hp := hpot_lb x hx2
        have hmul := mul_le_mul_of_nonneg_left hp hlam.le
        linarith [hϕ_lb x]
      have hϕ_sq : (lam ^ 2 * c ^ 2 / 4) * x ^ 2 ≤ (ϕ x) ^ 2 := by
        have hnn : 0 ≤ (lam * c / 2) * |x| := by positivity
        have hsq := mul_self_le_mul_self hnn hϕ_lin
        calc (lam ^ 2 * c ^ 2 / 4) * x ^ 2
            = ((lam * c / 2) * |x|) * ((lam * c / 2) * |x|) := by
              rw [← sq, mul_pow, sq_abs]; ring
          _ ≤ ϕ x * ϕ x := hsq
          _ = (ϕ x) ^ 2 := (sq _).symm
      have hx_sq : 4 ≤ x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
      have h1x : 1 + x ^ 2 ≤ 2 * x ^ 2 := by linarith
      have hκ_le : κ ≤ lam ^ 2 * c ^ 2 / 8 := min_le_right _ _
      calc κ * (1 + x ^ 2)
          ≤ (lam ^ 2 * c ^ 2 / 8) * (2 * x ^ 2) :=
            mul_le_mul hκ_le h1x (by positivity) (by positivity)
        _ = (lam ^ 2 * c ^ 2 / 4) * x ^ 2 := by ring
        _ ≤ (ϕ x) ^ 2 := hϕ_sq
  have hw_cont : Continuous (fun x ↦ (ϕ x)⁻¹ ^ 2) :=
    (hϕ_cont.inv₀ fun x ↦ by linarith [hϕ_ge_one x]).pow 2
  have hw_int : Integrable (fun x ↦ (ϕ x)⁻¹ ^ 2) volume := by
    refine (integrable_inv_one_add_sq.const_mul κ⁻¹).mono' hw_cont.aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    have hpos1 : 0 < 1 + x ^ 2 := by positivity
    rw [Real.norm_of_nonneg (sq_nonneg _), inv_pow]
    have hinv := inv_anti₀ (mul_pos hκ_pos hpos1) (hsq_lb x)
    rwa [mul_inv] at hinv
  refine ⟨hw_int, ?_⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hϕ_cont.continuousOn (s := Icc 0 1))
  let B : ℝ := max M 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hle_B : ∀ x ∈ Ioc (0 : ℝ) 1, B⁻¹ ^ 2 ≤ (ϕ x)⁻¹ ^ 2 := fun x hx ↦ by
    have hϕx_pos : 0 < ϕ x := lt_of_lt_of_le zero_lt_one (hϕ_ge_one x)
    have hϕx_le : ϕ x ≤ B := by
      have hm := hM x ⟨hx.1.le, hx.2⟩
      rw [Real.norm_of_nonneg hϕx_pos.le] at hm
      exact hm.trans (le_max_left _ _)
    exact pow_le_pow_left₀ (inv_nonneg.mpr hB_pos.le) (inv_anti₀ hϕx_pos hϕx_le) 2
  have h1 : ∫ _ in Ioc (0 : ℝ) 1, B⁻¹ ^ 2 ≤ ∫ x in Ioc (0 : ℝ) 1, (ϕ x)⁻¹ ^ 2 :=
    setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne) hw_int.integrableOn
      measurableSet_Ioc hle_B
  have h2 : ∫ x in Ioc (0 : ℝ) 1, (ϕ x)⁻¹ ^ 2 ≤ ∫ x, (ϕ x)⁻¹ ^ 2 :=
    setIntegral_le_integral hw_int (.of_forall fun _ ↦ sq_nonneg _)
  rw [setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_smul] at h1
  have hB2_pos : 0 < B⁻¹ ^ 2 := by positivity
  linarith

end Eigenfunction

/-! ### 3. D'Alembert fundamental solutions and Wronskian Green resolvent -/

section FundamentalSolutions

private lemma fellerEigenPhi_ge_one_and_pos (v : StieltjesFunction ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Continuous (fellerEigenPhi v lam) ∧
      (∀ x, 1 ≤ fellerEigenPhi v lam x) ∧
      (∀ x, 0 < fellerEigenPhi v lam x) ∧
      HasFellerGen StieltjesFunction.id v (fellerEigenPhi v lam)
        (lam • fellerEigenPhi v lam) := by
  obtain ⟨hϕ_cont, _, hϕ_lb, hfg_ϕ⟩ := hasFellerGen_fellerEigenPhi v hlam
  have hge (x : ℝ) : 1 ≤ fellerEigenPhi v lam x := by
    linarith [hϕ_lb x, mul_nonneg hlam.le (fellerPotential_nonneg StieltjesFunction.id v 0 x)]
  exact ⟨hϕ_cont, hge, fun x ↦ lt_of_lt_of_le zero_lt_one (hge x), hfg_ϕ⟩

/-- Antitone D'Alembert fundamental solution
$\psi_\downarrow(x) = \phi_\lambda(x) \int_{(x, \infty)} \phi_\lambda(y)^{-2}\,\mathrm{d}y$ of
$D_v D_{\mathrm{id}} \psi = \lambda \psi$. -/
@[expose] noncomputable def fellerPsiDown (v : StieltjesFunction ℝ) (lam x : ℝ) : ℝ :=
  fellerEigenPhi v lam x * ∫ y in Ioi x, (fellerEigenPhi v lam y)⁻¹ ^ 2

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.fellerPsiDown`. -/
lemma fellerPsiDown_def (v : StieltjesFunction ℝ) (lam x : ℝ) :
    fellerPsiDown v lam x =
      fellerEigenPhi v lam x * ∫ y in Ioi x, (fellerEigenPhi v lam y)⁻¹ ^ 2 := rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.fellerPsiDown`. -/
@[simp, grind =]
lemma fellerPsiDown_apply (v : StieltjesFunction ℝ) (lam x : ℝ) :
    fellerPsiDown v lam x =
      fellerEigenPhi v lam x * ∫ y in Ioi x, (fellerEigenPhi v lam y)⁻¹ ^ 2 := rfl

/-- Monotone D'Alembert fundamental solution
$\psi_\uparrow(x) = \phi_\lambda(x) \int_{(-\infty, x]} \phi_\lambda(y)^{-2}\,\mathrm{d}y$ of
$D_v D_{\mathrm{id}} \psi = \lambda \psi$. -/
@[expose] noncomputable def fellerPsiUp (v : StieltjesFunction ℝ) (lam x : ℝ) : ℝ :=
  fellerEigenPhi v lam x * ∫ y in Iic x, (fellerEigenPhi v lam y)⁻¹ ^ 2

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.fellerPsiUp`. -/
lemma fellerPsiUp_def (v : StieltjesFunction ℝ) (lam x : ℝ) :
    fellerPsiUp v lam x =
      fellerEigenPhi v lam x * ∫ y in Iic x, (fellerEigenPhi v lam y)⁻¹ ^ 2 := rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.fellerPsiUp`. -/
@[simp, grind =]
lemma fellerPsiUp_apply (v : StieltjesFunction ℝ) (lam x : ℝ) :
    fellerPsiUp v lam x =
      fellerEigenPhi v lam x * ∫ y in Iic x, (fellerEigenPhi v lam y)⁻¹ ^ 2 := rfl

/-- Lebesgue–Stieltjes integration by parts on `(a, b]` when `F` has Lebesgue density `D` (hence no
atoms) and `G` has Stieltjes density `h` against `v.measure` with continuous `h`. -/
private lemma integral_leb_stieltjes_ibp (v : StieltjesFunction ℝ) {F D G h : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hF_cont : Continuous F) (hD_meas : Measurable D)
    {MD : ℝ} (hD_bdd : ∀ y ∈ Ioc a b, |D y| ≤ MD)
    (hFD : ∀ p q, p ≤ q → F q - F p = ∫ y in Ioc p q, D y)
    (hh_cont : Continuous h)
    (hGh : ∀ p q, p ≤ q → G q - G p = ∫ z in Ioc p q, h z ∂v.measure) :
    ∫ y in Ioc a b, D y * G y =
      F b * G b - F a * G a - ∫ z in Ioc a b, F z * h z ∂v.measure := by
  have := isFiniteMeasure_stieltjes_Ioc v a b
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp⟩
  obtain ⟨Mh_raw, hMh_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hh_cont.continuousOn (s := Icc a b))
  let Mh := max Mh_raw 0
  have hMh : ∀ z ∈ Ioc a b, |h z| ≤ Mh := fun z hz ↦
    (by simpa [Real.norm_eq_abs] using hMh_raw z ⟨hz.1.le, hz.2⟩ : |h z| ≤ Mh_raw).trans
      (le_max_left _ _)
  let MD' := max MD 0
  have hMD' : ∀ y ∈ Ioc a b, |D y| ≤ MD' := fun y hy ↦ (hD_bdd y hy).trans (le_max_left _ _)
  let K : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ p.1 then D p.1 * h p.2 else 0
  have hK_meas : Measurable K :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      ((hD_meas.comp measurable_fst).mul (hh_cont.measurable.comp measurable_snd))
      (measurable_const (a := (0 : ℝ)))
  have hK_int : Integrable K ((volume.restrict (Ioc a b)).prod (v.measure.restrict (Ioc a b))) := by
    refine Integrable.of_bound hK_meas.aestronglyMeasurable (MD' * Mh) ?_
    have hae1 : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioc a b)).prod (v.measure.restrict (Ioc a b)),
        p.1 ∈ Ioc a b :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    have hae2 : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioc a b)).prod (v.measure.restrict (Ioc a b)),
        p.2 ∈ Ioc a b :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae1, hae2] with p hp1 hp2
    change |if p.2 ≤ p.1 then D p.1 * h p.2 else 0| ≤ MD' * Mh
    split_ifs
    · rw [abs_mul]
      exact mul_le_mul (hMD' p.1 hp1) (hMh p.2 hp2) (abs_nonneg _) (le_max_right _ _)
    · rw [abs_zero]
      exact mul_nonneg (le_max_right _ _) (le_max_right _ _)
  have hswap := integral_integral_swap (f := fun y z ↦ K (y, z)) hK_int
  have hleft_pt : ∀ y ∈ Ioc a b,
      D y * G y = D y * G a + ∫ z in Ioc a b, K (y, z) ∂v.measure := fun y hy ↦ by
    have hGy : G y = G a + ∫ z in Ioc a y, h z ∂v.measure := by linarith [hGh a y hy.1.le]
    have hIoc_eq : ∫ z in Ioc a b, K (y, z) ∂v.measure = D y * ∫ z in Ioc a y, h z ∂v.measure := by
      have h1 : (fun z ↦ K (y, z)) = (Iic y).indicator (fun z ↦ D y * h z) := by
        ext z; dsimp [K]; by_cases hzy : z ≤ y <;> simp [hzy]
      have hinter : Ioc a b ∩ Iic y = Ioc a y := by
        ext z; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hy.2⟩, h2⟩⟩
      rw [h1, setIntegral_indicator measurableSet_Iic, hinter, integral_const_mul]
    rw [hGy, hIoc_eq]; ring
  have hD_int : IntegrableOn D (Ioc a b) volume := by
    simpa only [id_measure_eq_volume] using
      integrableOn_Ioc_of_meas_bdd StieltjesFunction.id hD_meas a b MD hD_bdd
  have hDG_int : IntegrableOn (fun y ↦ D y * G a) (Ioc a b) volume := hD_int.mul_const (G a)
  have hK_y_int : IntegrableOn (fun y ↦ ∫ z in Ioc a b, K (y, z) ∂v.measure) (Ioc a b) volume :=
    hK_int.integral_prod_left
  have hlhs : ∫ y in Ioc a b, D y * G y =
      (F b - F a) * G a + ∫ y in Ioc a b, (∫ z in Ioc a b, K (y, z) ∂v.measure) := by
    rw [setIntegral_congr_fun measurableSet_Ioc hleft_pt, integral_add hDG_int hK_y_int,
      integral_mul_const, hFD a b hab]
  have hright_pt : ∀ z ∈ Ioc a b,
      (∫ y in Ioc a b, K (y, z)) = (F b - F z) * h z := fun z hz ↦ by
    have h1 : (fun y ↦ K (y, z)) = (Ici z).indicator (fun y ↦ D y * h z) := by
      ext y; dsimp [K]; by_cases hzy : z ≤ y <;> simp [hzy]
    have hinter : Ioc a b ∩ Ici z = Icc z b := by
      ext y; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hz.1.trans_le h1, h2⟩, h1⟩⟩
    rw [h1, setIntegral_indicator measurableSet_Ici, hinter, integral_mul_const,
      MeasureTheory.integral_Icc_eq_integral_Ioc, hFD z b hz.2]
  have hrhs : ∫ z in Ioc a b, (∫ y in Ioc a b, K (y, z)) ∂v.measure =
      F b * (G b - G a) - ∫ z in Ioc a b, F z * h z ∂v.measure := by
    rw [setIntegral_congr_fun measurableSet_Ioc hright_pt]
    have hsub_fn : (fun z ↦ (F b - F z) * h z) = fun z ↦ F b * h z - F z * h z :=
      funext fun _ ↦ sub_mul _ _ _
    rw [hsub_fn, integral_sub
      (integrableOn_Ioc_of_continuous v (g := fun z ↦ F b * h z)
        (continuous_const.mul hh_cont) a b)
      (integrableOn_Ioc_of_continuous v (g := fun z ↦ F z * h z) (hF_cont.mul hh_cont) a b),
      integral_const_mul, hGh a b hab]
  linarith [hlhs, hswap, hrhs]

private lemma setIntegral_Ioi_sub_eq {w : ℝ → ℝ} (hw_int : Integrable w volume) {a b : ℝ}
    (hab : a ≤ b) :
    (∫ y in Ioi a, w y) - ∫ y in Ioi b, w y = ∫ y in Ioc a b, w y := by
  have hunion : Ioi a = Ioc a b ∪ Ioi b := by
    ext y; simp only [mem_Ioi, mem_union, mem_Ioc]
    exact ⟨fun h ↦ (le_or_gt y b).imp (fun h2 ↦ ⟨h, h2⟩) id,
      fun h ↦ h.elim And.left (hab.trans_lt)⟩
  have hdisj : Disjoint (Ioc a b) (Ioi b) :=
    disjoint_left.mpr fun _ hy1 hy2 ↦ not_lt_of_ge hy1.2 hy2
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi hw_int.integrableOn hw_int.integrableOn]
  ring

private lemma hasDerivWithinAt_Ioi_setIntegral_Ioi {w : ℝ → ℝ} (hw_cont : Continuous w)
    (hw_int : Integrable w volume) (x : ℝ) :
    HasDerivWithinAt (fun u ↦ ∫ y in Ioi u, w y) (-w x) (Ioi x) x :=
  hasDerivWithinAt_Ioi_of_integral_Ioc (F := fun u ↦ ∫ y in Ioi u, w y)
    (D := fun u ↦ -w u) (x := x)
    (fun a b hab ↦ ⟨(Continuous.neg hw_cont).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self, by rw [integral_neg]; linarith [setIntegral_Ioi_sub_eq hw_int hab]⟩)
    ((show Continuous (fun u ↦ -w u) from hw_cont.neg).continuousWithinAt)

private lemma continuous_setIntegral_Ioi {w : ℝ → ℝ} (hw_cont : Continuous w)
    (hw_int : Integrable w volume) : Continuous (fun x ↦ ∫ y in Ioi x, w y) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hw_cont.continuousOn (s := Icc (x - 1) (x + 1)))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x ⟨by linarith, by linarith⟩)
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min 1 (ε / (M + 1)), lt_min zero_lt_one (by positivity), fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hy1 : |y - x| < 1 := hy.trans_le (min_le_left _ _)
  have hyε : |y - x| < ε / (M + 1) := hy.trans_le (min_le_right _ _)
  rcases le_total x y with hxy | hyx
  · rw [show (∫ t in Ioi y, w t) - ∫ t in Ioi x, w t = -(∫ t in Ioc x y, w t) by
      linarith [setIntegral_Ioi_sub_eq hw_int hxy], abs_neg]
    have hle : |∫ t in Ioc x y, w t| ≤ M * (y - x) :=
      abs_integral_le_integral_abs.trans <|
        (setIntegral_mono_on (g := fun _ ↦ M) hw_int.integrableOn.abs
          (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc fun t ht ↦ by
            simpa [Real.norm_eq_abs] using hM t
              ⟨by linarith [ht.1], by linarith [ht.2, (abs_lt.mp hy1).2]⟩).trans_eq
          (by rw [setIntegral_const, Real.volume_real_Ioc_of_le hxy, smul_eq_mul, mul_comm])
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hyε
    have hmul : (M + 1) * (y - x) < ε :=
      (mul_lt_mul_of_pos_left hyε (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
    nlinarith
  · rw [setIntegral_Ioi_sub_eq hw_int hyx]
    have hle : |∫ t in Ioc y x, w t| ≤ M * (x - y) :=
      abs_integral_le_integral_abs.trans <|
        (setIntegral_mono_on (g := fun _ ↦ M) hw_int.integrableOn.abs
          (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc fun t ht ↦ by
            simpa [Real.norm_eq_abs] using hM t
              ⟨by linarith [ht.1, (abs_lt.mp hy1).1], by linarith [ht.2]⟩).trans_eq
          (by rw [setIntegral_const, Real.volume_real_Ioc_of_le hyx, smul_eq_mul, mul_comm])
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)] at hyε
    have hmul : (M + 1) * (x - y) < ε :=
      (mul_lt_mul_of_pos_left hyε (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
    nlinarith

/-- **Continuity, positivity, antitonicity, and eigenfunction equation for `fellerPsiDown`**. -/
theorem hasFellerGen_fellerPsiDown_and_antitone {v : StieltjesFunction ℝ} (hv : StrictMono v)
    {lam : ℝ} (hlam : 0 < lam) :
    Continuous (fellerPsiDown v lam) ∧
      (∀ x, 0 < fellerPsiDown v lam x) ∧
      Antitone (fellerPsiDown v lam) ∧
      HasFellerGen StieltjesFunction.id v (fellerPsiDown v lam)
        (lam • fellerPsiDown v lam) := by
  let ϕ := fellerEigenPhi v lam
  obtain ⟨hϕ_cont, hϕ_ge_one, hϕ_pos, hfg_ϕ⟩ := fellerEigenPhi_ge_one_and_pos v hlam
  let w : ℝ → ℝ := fun y ↦ (ϕ y)⁻¹ ^ 2
  have hw_cont : Continuous w := (hϕ_cont.inv₀ fun y ↦ (hϕ_pos y).ne').pow 2
  obtain ⟨hw_int, _⟩ := integrable_inv_sq_fellerEigenPhi hv hlam
  let Iplus : ℝ → ℝ := fun x ↦ ∫ y in Ioi x, w y
  have hIplus_cont : Continuous Iplus := continuous_setIntegral_Ioi hw_cont hw_int
  have hψ_cont : Continuous (fellerPsiDown v lam) := hϕ_cont.mul hIplus_cont
  have hIplus_pos (x : ℝ) : 0 < Iplus x := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hϕ_cont.continuousOn (s := Icc x (x + 1)))
    let B := max M 1
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have h1 : ∫ _ in Ioc x (x + 1), B⁻¹ ^ 2 ≤ ∫ y in Ioc x (x + 1), w y :=
      setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne) hw_int.integrableOn
        measurableSet_Ioc fun y hy ↦ by
          have hm := hM y ⟨hy.1.le, hy.2⟩
          rw [Real.norm_of_nonneg (hϕ_pos y).le] at hm
          exact pow_le_pow_left₀ (inv_nonneg.mpr hB_pos.le)
            (inv_anti₀ (hϕ_pos y) (hm.trans (le_max_left _ _))) 2
    have h2 : ∫ y in Ioc x (x + 1), w y ≤ Iplus x :=
      setIntegral_mono_set hw_int.integrableOn (.of_forall fun _ ↦ sq_nonneg _)
        (.of_forall fun y hy ↦ hy.1)
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), add_sub_cancel_left,
      one_smul] at h1
    have : 0 < B⁻¹ ^ 2 := by positivity
    linarith
  have hψ_pos (x : ℝ) : 0 < fellerPsiDown v lam x := mul_pos (hϕ_pos x) (hIplus_pos x)
  obtain ⟨Dϕ, hDϕ_rc, hDϕ_v, hDϕ_u⟩ := hasFellerGen_iff.mp hfg_ϕ
  have hDϕ_mono : Monotone Dϕ := fun a b hab ↦ by
    have hnn := setIntegral_nonneg (μ := v.measure) (s := Ioc a b)
      (f := lam • fellerEigenPhi v lam) measurableSet_Ioc
      fun z _ ↦ mul_nonneg hlam.le (hϕ_pos z).le
    linarith [(hDϕ_v a b hab).2]
  have hϕ_rderiv (x : ℝ) : HasDerivWithinAt ϕ (Dϕ x) (Ioi x) x :=
    hasDerivWithinAt_Ioi_of_integral_Ioc
      (fun a b hab ↦ by simpa only [id_measure_eq_volume] using hDϕ_u a b hab) (hDϕ_rc x)
  let Ddown : ℝ → ℝ := fun x ↦ Dϕ x * Iplus x - (ϕ x)⁻¹
  have hDdown_rc (x : ℝ) : ContinuousWithinAt Ddown (Ici x) x :=
    ((hDϕ_rc x).mul hIplus_cont.continuousWithinAt).sub
      ((hϕ_cont.inv₀ fun y ↦ (hϕ_pos y).ne').continuousWithinAt)
  have hDdown_meas : Measurable Ddown :=
    (hDϕ_mono.measurable.mul hIplus_cont.measurable).sub
      (hϕ_cont.inv₀ fun y ↦ (hϕ_pos y).ne').measurable
  have hψ_rderiv (x : ℝ) : HasDerivWithinAt (fellerPsiDown v lam) (Ddown x) (Ioi x) x := by
    have hp := (hϕ_rderiv x).mul (hasDerivWithinAt_Ioi_setIntegral_Ioi hw_cont hw_int x)
    have hd_eq : Dϕ x * Iplus x + ϕ x * -w x = Ddown x := by
      dsimp [Ddown, w]; have hne : ϕ x ≠ 0 := (hϕ_pos x).ne'; field_simp [hne]; ring
    exact hd_eq ▸ (hp : HasDerivWithinAt (fellerPsiDown v lam) _ (Ioi x) x)
  have hinv_rderiv (x : ℝ) :
      HasDerivWithinAt (fun y ↦ -(ϕ y)⁻¹) (Dϕ x * w x) (Ioi x) x := by
    have hp := ((hϕ_rderiv x).inv (hϕ_pos x).ne').neg
    have hd_eq : -(-(Dϕ x) / ϕ x ^ 2) = Dϕ x * w x := by dsimp [w]; ring
    exact hd_eq ▸ (hp : HasDerivWithinAt (fun y ↦ -(ϕ y)⁻¹) _ (Ioi x) x)
  have hDdown_bdd_on (a b : ℝ) : ∃ MD, ∀ y ∈ Ioc a b, |Ddown y| ≤ MD := by
    obtain ⟨MI, hMI⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hIplus_cont.continuousOn (s := Icc a b))
    let MD0 := max |Dϕ a| |Dϕ b|
    refine ⟨MD0 * max MI 0 + 1, fun y hy ↦ ?_⟩
    have hDy : |Dϕ y| ≤ MD0 := abs_le.mpr
      ⟨by linarith [hDϕ_mono hy.1.le, neg_abs_le (Dϕ a), le_max_left |Dϕ a| |Dϕ b|],
       by linarith [hDϕ_mono hy.2, le_abs_self (Dϕ b), le_max_right |Dϕ a| |Dϕ b|]⟩
    have hIy : |Iplus y| ≤ max MI 0 :=
      (by simpa [Real.norm_eq_abs] using hMI y ⟨hy.1.le, hy.2⟩ : |Iplus y| ≤ MI).trans
        (le_max_left _ _)
    have hinv_le : |(ϕ y)⁻¹| ≤ 1 := by
      rw [abs_of_pos (inv_pos.mpr (hϕ_pos y))]
      exact inv_le_one_of_one_le₀ (hϕ_ge_one y)
    calc |Ddown y|
        ≤ |Dϕ y * Iplus y| + |(ϕ y)⁻¹| := abs_sub _ _
      _ = |Dϕ y| * |Iplus y| + |(ϕ y)⁻¹| := by rw [abs_mul]
      _ ≤ MD0 * max MI 0 + 1 :=
          add_le_add (mul_le_mul hDy hIy (abs_nonneg _) (by positivity)) hinv_le
  have hDdown_int_leb (a b : ℝ) : IntegrableOn Ddown (Ioc a b) volume := by
    obtain ⟨MD, hMD⟩ := hDdown_bdd_on a b
    simpa only [id_measure_eq_volume] using
      integrableOn_Ioc_of_meas_bdd StieltjesFunction.id hDdown_meas a b MD hMD
  have hψ_sub (a b : ℝ) (hab : a ≤ b) :
      fellerPsiDown v lam b - fellerPsiDown v lam a = ∫ y in Ioc a b, Ddown y := by
    rw [← intervalIntegral.integral_of_le hab]
    exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hψ_cont.continuousOn
      (fun y _ ↦ hψ_rderiv y)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hDdown_int_leb a b))).symm
  have hinv_sub (a b : ℝ) (hab : a ≤ b) :
      (ϕ a)⁻¹ - (ϕ b)⁻¹ = ∫ y in Ioc a b, w y * Dϕ y := by
    have hDw_int : IntegrableOn (fun y ↦ Dϕ y * w y) (Ioc a b) volume := by
      obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hw_cont.continuousOn (s := Icc a b))
      let MD0 := max |Dϕ a| |Dϕ b|
      simpa only [id_measure_eq_volume] using integrableOn_Ioc_of_meas_bdd StieltjesFunction.id
        (g := fun y ↦ Dϕ y * w y)
        (hDϕ_mono.measurable.mul hw_cont.measurable) a b (MD0 * max Mw 0) fun y hy ↦ by
          rw [abs_mul]
          refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
          · exact abs_le.mpr
              ⟨by linarith [hDϕ_mono hy.1.le, neg_abs_le (Dϕ a), le_max_left |Dϕ a| |Dϕ b|],
               by linarith [hDϕ_mono hy.2, le_abs_self (Dϕ b), le_max_right |Dϕ a| |Dϕ b|]⟩
          · exact (by simpa [Real.norm_eq_abs] using hMw y ⟨hy.1.le, hy.2⟩ : |w y| ≤ Mw).trans
              (le_max_left _ _)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
      ((show Continuous (fun y ↦ -(ϕ y)⁻¹) from
        (hϕ_cont.inv₀ fun y ↦ (hϕ_pos y).ne').neg).continuousOn)
      (fun y _ ↦ hinv_rderiv y)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hDw_int)
    rw [intervalIntegral.integral_of_le hab] at hftc
    have hcomm : ∫ y in Ioc a b, w y * Dϕ y = ∫ y in Ioc a b, Dϕ y * w y :=
      setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ mul_comm _ _
    linarith
  have hDdown_sub (a b : ℝ) (hab : a ≤ b) :
      Ddown b - Ddown a = ∫ z in Ioc a b, (lam * fellerPsiDown v lam z) ∂v.measure := by
    obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hw_cont.continuousOn (s := Icc a b))
    have hibp := integral_leb_stieltjes_ibp v (F := fun y ↦ -Iplus y) (D := w) (G := Dϕ)
      (h := fun z ↦ lam * ϕ z) hab hIplus_cont.neg hw_cont.measurable
      (MD := max Mw 0)
      (fun y hy ↦ (by simpa [Real.norm_eq_abs] using hMw y ⟨hy.1.le, hy.2⟩ : |w y| ≤ Mw).trans
        (le_max_left _ _))
      (fun p q hpq ↦ by linarith [setIntegral_Ioi_sub_eq hw_int hpq])
      (continuous_const.mul hϕ_cont)
      (fun p q hpq ↦ (hDϕ_v p q hpq).2)
    have hcongr : ∫ z in Ioc a b, (-Iplus z) * (lam * ϕ z) ∂v.measure =
        -(∫ z in Ioc a b, (lam * fellerPsiDown v lam z) ∂v.measure) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ ?_
      change -Iplus z * (lam * ϕ z) = -(lam * (ϕ z * Iplus z))
      ring
    rw [hcongr] at hibp
    change Ddown b - Ddown a = ∫ z in Ioc a b, (lam * fellerPsiDown v lam z) ∂v.measure
    dsimp only [Ddown]
    linarith [hinv_sub a b hab, hibp, mul_comm (Iplus b) (Dϕ b), mul_comm (Iplus a) (Dϕ a)]
  have hDdown_nonpos (x : ℝ) : Ddown x ≤ 0 := by
    rcases le_or_gt (Dϕ x) 0 with hDx | hDx
    · have : Dϕ x * Iplus x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hDx (hIplus_pos x).le
      have : 0 < (ϕ x)⁻¹ := inv_pos.mpr (hϕ_pos x)
      dsimp [Ddown]; linarith
    · have hϕ_lin : ∀ y ≥ x, ϕ x + Dϕ x * (y - x) ≤ ϕ y := fun y hy ↦ by
        have hsub : ϕ y - ϕ x = ∫ t in Ioc x y, Dϕ t := by
          simpa only [id_measure_eq_volume] using (hDϕ_u x y hy).2
        have hmono : ∫ _ in Ioc x y, Dϕ x ≤ ∫ t in Ioc x y, Dϕ t :=
          setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
            (by simpa only [id_measure_eq_volume] using (hDϕ_u x y hy).1)
            measurableSet_Ioc fun t ht ↦ hDϕ_mono ht.1.le
        rw [setIntegral_const, Real.volume_real_Ioc_of_le hy, smul_eq_mul, mul_comm] at hmono
        linarith
      have htrunc : ∀ n : ℕ, ∫ y in Ioc x (x + n), w y ≤ (Dϕ x * ϕ x)⁻¹ := fun n ↦ by
        let g : ℝ → ℝ := fun y ↦ (ϕ x + Dϕ x * (y - x))⁻¹ ^ 2
        have hg_pos : ∀ y ∈ Icc x (x + n), 0 < ϕ x + Dϕ x * (y - x) := fun y hy ↦ by
          nlinarith [hϕ_pos x, hy.1]
        have hg_cont : ContinuousOn g (Icc x (x + n)) :=
          ((continuousOn_const.add (continuousOn_const.mul
            (continuousOn_id.sub continuousOn_const))).inv₀ fun y hy ↦ (hg_pos y hy).ne').pow 2
        have hle_on : ∀ y ∈ Ioc x (x + n), w y ≤ g y := fun y hy ↦ by
          have hp := hg_pos y ⟨hy.1.le, hy.2⟩
          exact pow_le_pow_left₀ (inv_nonneg.mpr (hϕ_pos y).le)
            (inv_anti₀ hp (hϕ_lin y hy.1.le)) 2
        have hle_xn : x ≤ x + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have h1 : ∫ y in Ioc x (x + n), w y ≤ ∫ y in Ioc x (x + n), g y :=
          setIntegral_mono_on hw_int.integrableOn
            (hg_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc hle_on
        rw [← intervalIntegral.integral_of_le hle_xn,
          ← intervalIntegral.integral_of_le hle_xn] at h1
        let P : ℝ → ℝ := fun y ↦ -(Dϕ x * (ϕ x + Dϕ x * (y - x)))⁻¹
        have hP_cont : ContinuousOn P (Icc x (x + n)) :=
          ((continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul
            (continuousOn_id.sub continuousOn_const)))).inv₀ fun y hy ↦
              (mul_pos hDx (hg_pos y hy)).ne').neg
        have hP_deriv : ∀ y ∈ Ioo x (x + n), HasDerivWithinAt P (g y) (Ioi y) y := fun y hy ↦ by
          have hlin_d : HasDerivAt (fun u ↦ Dϕ x * (ϕ x + Dϕ x * (u - x))) (Dϕ x ^ 2) y := by
            have hd := (((hasDerivAt_id y).sub_const x).const_mul (Dϕ x)).const_add (ϕ x)
              |>.const_mul (Dϕ x)
            have hd0 : Dϕ x * (Dϕ x * (1 : ℝ)) = Dϕ x ^ 2 := by ring
            exact hd0 ▸ (hd : HasDerivAt (fun u ↦ Dϕ x * (ϕ x + Dϕ x * (u - x))) _ y)
          have hp := ((hlin_d.inv (mul_pos hDx (hg_pos y ⟨hy.1.le, hy.2.le⟩)).ne').neg)
            |>.hasDerivWithinAt (s := Ioi y)
          have hd_eq : -(-(Dϕ x ^ 2) / (Dϕ x * (ϕ x + Dϕ x * (y - x))) ^ 2) = g y := by
            dsimp [g]
            have hne1 : Dϕ x ≠ 0 := hDx.ne'
            have hne2 : ϕ x + Dϕ x * (y - x) ≠ 0 := (hg_pos y ⟨hy.1.le, hy.2.le⟩).ne'
            field_simp [hne1, hne2]
          exact hd_eq ▸ (hp : HasDerivWithinAt P _ (Ioi y) y)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
          hle_xn hP_cont hP_deriv
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle_xn).mpr
            (hg_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self))
        rw [hftc, intervalIntegral.integral_of_le hle_xn] at h1
        have hPx : P x = -(Dϕ x * ϕ x)⁻¹ := by dsimp [P]; ring_nf
        have hPn : P (x + n) ≤ 0 :=
          neg_nonpos.mpr (inv_nonneg.mpr (mul_pos hDx (hg_pos (x + n) ⟨hle_xn, le_rfl⟩)).le)
        linarith
      have hlim : Tendsto (fun n : ℕ ↦ ∫ y, (Ioc x (x + n)).indicator w y) atTop
          (𝓝 (∫ y, (Ioi x).indicator w y)) :=
        tendsto_integral_of_dominated_convergence w
          (fun n ↦ (hw_cont.measurable.indicator measurableSet_Ioc).aestronglyMeasurable) hw_int
          (fun n ↦ .of_forall fun y ↦ by
            by_cases hy : y ∈ Ioc x (x + n)
            · rw [indicator_of_mem hy, Real.norm_of_nonneg (sq_nonneg _)]
            · rw [indicator_of_notMem hy, norm_zero]; exact sq_nonneg _)
          (.of_forall fun y ↦ by
            by_cases hy : x < y
            · rw [indicator_of_mem hy]
              obtain ⟨N, hN⟩ := exists_nat_ge (y - x)
              refine tendsto_const_nhds.congr' ?_
              filter_upwards [eventually_ge_atTop N] with n hn
              have hmem : y ∈ Ioc x (x + n) := ⟨hy, by linarith [(Nat.cast_le (α := ℝ)).mpr hn]⟩
              rw [indicator_of_mem hmem]
            · rw [indicator_of_notMem hy]
              have h0 : ∀ n : ℕ, (Ioc x (x + n)).indicator w y = 0 := fun n ↦
                indicator_of_notMem (fun (hm : y ∈ Ioc x (x + n)) ↦ hy hm.1) w
              simp [h0])
      simp_rw [integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioi] at hlim
      have hI_le : Iplus x ≤ (Dϕ x * ϕ x)⁻¹ := le_of_tendsto' hlim htrunc
      have hmul := mul_le_mul_of_nonneg_left hI_le hDx.le
      have hcancel : Dϕ x * (Dϕ x * ϕ x)⁻¹ = (ϕ x)⁻¹ := by
        have hne1 : Dϕ x ≠ 0 := hDx.ne'
        have hne2 : ϕ x ≠ 0 := (hϕ_pos x).ne'
        field_simp [hne1, hne2]
      dsimp [Ddown]; linarith
  have hψ_anti : Antitone (fellerPsiDown v lam) := fun a b hab ↦ by
    have hnonpos : ∫ y in Ioc a b, Ddown y ≤ 0 := by
      have h := setIntegral_mono_on (hDdown_int_leb a b)
        (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc fun y _ ↦ hDdown_nonpos y
      simpa using h
    linarith [hψ_sub a b hab]
  refine ⟨hψ_cont, hψ_pos, hψ_anti, ?_⟩
  rw [hasFellerGen_iff]
  refine ⟨Ddown, hDdown_rc, fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
  · exact ⟨integrableOn_Ioc_of_continuous v (continuous_const.mul hψ_cont) a b,
      hDdown_sub a b hab⟩
  · simpa only [id_measure_eq_volume] using ⟨hDdown_int_leb a b, hψ_sub a b hab⟩

/-- **Continuity, positivity, monotonicity, and eigenfunction equation for `fellerPsiUp`**. -/
theorem hasFellerGen_fellerPsiUp_and_monotone {v : StieltjesFunction ℝ} (hv : StrictMono v)
    {lam : ℝ} (hlam : 0 < lam) :
    Continuous (fellerPsiUp v lam) ∧
      (∀ x, 0 < fellerPsiUp v lam x) ∧
      Monotone (fellerPsiUp v lam) ∧
      HasFellerGen StieltjesFunction.id v (fellerPsiUp v lam)
        (lam • fellerPsiUp v lam) := by
  let ϕ := fellerEigenPhi v lam
  obtain ⟨hϕ_cont, hϕ_ge_one, hϕ_pos, hfg_ϕ⟩ := fellerEigenPhi_ge_one_and_pos v hlam
  let w : ℝ → ℝ := fun y ↦ (ϕ y)⁻¹ ^ 2
  obtain ⟨hw_int_raw, _⟩ := integrable_inv_sq_fellerEigenPhi hv hlam
  have hw_int : Integrable w volume := hw_int_raw
  let W : ℝ := ∫ y, w y
  obtain ⟨hψd_cont, _, _, hfg_d⟩ := hasFellerGen_fellerPsiDown_and_antitone hv hlam
  have hsum_I (x : ℝ) : (∫ y in Iic x, w y) + ∫ y in Ioi x, w y = W := by
    have hcompl : (Iic x)ᶜ = Ioi x := compl_Iic
    simpa only [hcompl] using integral_add_compl (s := Iic x) measurableSet_Iic hw_int
  have hψu_eq : fellerPsiUp v lam = fun x ↦ W * ϕ x - fellerPsiDown v lam x := funext fun x ↦ by
    change ϕ x * (∫ y in Iic x, w y) = W * ϕ x - ϕ x * (∫ y in Ioi x, w y)
    rw [← hsum_I x]
    ring
  have hψu_cont : Continuous (fellerPsiUp v lam) := by
    rw [hψu_eq]; exact (continuous_const.mul hϕ_cont).sub hψd_cont
  have hIminus_pos (x : ℝ) : 0 < ∫ y in Iic x, w y := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hϕ_cont.continuousOn (s := Icc (x - 1) x))
    let B := max M 1
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have h1 : ∫ _ in Ioc (x - 1) x, B⁻¹ ^ 2 ≤ ∫ y in Ioc (x - 1) x, w y :=
      setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne) hw_int.integrableOn
        measurableSet_Ioc fun y hy ↦ by
          have hm := hM y ⟨hy.1.le, hy.2⟩
          rw [Real.norm_of_nonneg (hϕ_pos y).le] at hm
          exact pow_le_pow_left₀ (inv_nonneg.mpr hB_pos.le)
            (inv_anti₀ (hϕ_pos y) (hm.trans (le_max_left _ _))) 2
    have h2 : ∫ y in Ioc (x - 1) x, w y ≤ ∫ y in Iic x, w y :=
      setIntegral_mono_set hw_int.integrableOn (.of_forall fun _ ↦ sq_nonneg _)
        (.of_forall fun y hy ↦ hy.2)
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), sub_sub_cancel,
      one_smul] at h1
    have : 0 < B⁻¹ ^ 2 := by positivity
    linarith
  have hψu_pos (x : ℝ) : 0 < fellerPsiUp v lam x := mul_pos (hϕ_pos x) (hIminus_pos x)
  have hfg_u : HasFellerGen StieltjesFunction.id v (fellerPsiUp v lam)
      (lam • fellerPsiUp v lam) := by
    have hlin := (hfg_ϕ.smul W).add (hfg_d.smul (-1 : ℝ))
    convert hlin using 1
    · ext x
      rw [hψu_eq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ϕ, fellerEigenPhi_apply,
        fellerPsiDown_apply]
      ring
    · ext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hψu_eq]
      simp only [ϕ, fellerEigenPhi_apply, fellerPsiDown_apply]
      ring
  obtain ⟨Dϕ, hDϕ_rc, hDϕ_v, hDϕ_u⟩ := hasFellerGen_iff.mp hfg_ϕ
  have hDϕ_mono : Monotone Dϕ := fun a b hab ↦ by
    have hnn := setIntegral_nonneg (μ := v.measure) (s := Ioc a b)
      (f := lam • fellerEigenPhi v lam) measurableSet_Ioc
      fun z _ ↦ mul_nonneg hlam.le (hϕ_pos z).le
    linarith [(hDϕ_v a b hab).2]
  have hϕ_rderiv (x : ℝ) : HasDerivWithinAt ϕ (Dϕ x) (Ioi x) x :=
    hasDerivWithinAt_Ioi_of_integral_Ioc
      (fun a b hab ↦ by simpa only [id_measure_eq_volume] using hDϕ_u a b hab) (hDϕ_rc x)
  have hw_cont : Continuous w := (hϕ_cont.inv₀ fun y ↦ (hϕ_pos y).ne').pow 2
  let Iminus : ℝ → ℝ := fun x ↦ ∫ y in Iic x, w y
  let Dup : ℝ → ℝ := fun x ↦ Dϕ x * Iminus x + (ϕ x)⁻¹
  have hIminus_eq : Iminus = fun x ↦ W - ∫ y in Ioi x, w y := funext fun x ↦ by
    linarith [hsum_I x]
  have hIminus_cont : Continuous Iminus := by
    rw [hIminus_eq]; exact continuous_const.sub (continuous_setIntegral_Ioi hw_cont hw_int)
  have hψu_rderiv (x : ℝ) : HasDerivWithinAt (fellerPsiUp v lam) (Dup x) (Ioi x) x := by
    have hIm_d : HasDerivWithinAt Iminus (w x) (Ioi x) x := by
      rw [hIminus_eq]
      have hd := (hasDerivWithinAt_const x (Ioi x) W).sub
        (hasDerivWithinAt_Ioi_setIntegral_Ioi hw_cont hw_int x)
      have hd0 : (0 : ℝ) - -w x = w x := by ring
      exact hd0 ▸ (hd : HasDerivWithinAt (fun u ↦ W - ∫ y in Ioi u, w y) _ (Ioi x) x)
    have hp := (hϕ_rderiv x).mul hIm_d
    have hd_eq : Dϕ x * Iminus x + ϕ x * w x = Dup x := by
      dsimp [Dup, w]; have hne : ϕ x ≠ 0 := (hϕ_pos x).ne'; field_simp [hne]
    exact hd_eq ▸ (hp : HasDerivWithinAt (fellerPsiUp v lam) _ (Ioi x) x)
  have hDup_nonneg (x : ℝ) : 0 ≤ Dup x := by
    rcases le_or_gt 0 (Dϕ x) with hDx | hDx
    · have : 0 ≤ Dϕ x * Iminus x := mul_nonneg hDx (hIminus_pos x).le
      have : 0 < (ϕ x)⁻¹ := inv_pos.mpr (hϕ_pos x)
      dsimp [Dup]; linarith
    · let s : ℝ := -Dϕ x
      have hs_pos : 0 < s := neg_pos.mpr hDx
      have hϕ_lin : ∀ y ≤ x, ϕ x + s * (x - y) ≤ ϕ y := fun y hy ↦ by
        have hsub : ϕ x - ϕ y = ∫ t in Ioc y x, Dϕ t := by
          simpa only [id_measure_eq_volume] using (hDϕ_u y x hy).2
        have hmono : ∫ t in Ioc y x, Dϕ t ≤ ∫ _ in Ioc y x, Dϕ x :=
          setIntegral_mono_on (by simpa only [id_measure_eq_volume] using (hDϕ_u y x hy).1)
            (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc fun t ht ↦ hDϕ_mono ht.2
        rw [setIntegral_const, Real.volume_real_Ioc_of_le hy, smul_eq_mul, mul_comm] at hmono
        dsimp [s]; linarith
      have htrunc : ∀ n : ℕ, ∫ y in Ioc (x - n) x, w y ≤ (s * ϕ x)⁻¹ := fun n ↦ by
        let g : ℝ → ℝ := fun y ↦ (ϕ x + s * (x - y))⁻¹ ^ 2
        have hg_pos : ∀ y ∈ Icc (x - n) x, 0 < ϕ x + s * (x - y) := fun y hy ↦ by
          nlinarith [hϕ_pos x, hy.2]
        have hg_cont : ContinuousOn g (Icc (x - n) x) :=
          ((continuousOn_const.add (continuousOn_const.mul
            (continuousOn_const.sub continuousOn_id))).inv₀ fun y hy ↦ (hg_pos y hy).ne').pow 2
        have hle_on : ∀ y ∈ Ioc (x - n) x, w y ≤ g y := fun y hy ↦
          pow_le_pow_left₀ (inv_nonneg.mpr (hϕ_pos y).le)
            (inv_anti₀ (hg_pos y ⟨hy.1.le, hy.2⟩) (hϕ_lin y hy.2)) 2
        have hle_xn : x - (n : ℝ) ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have h1 : ∫ y in Ioc (x - n) x, w y ≤ ∫ y in Ioc (x - n) x, g y :=
          setIntegral_mono_on hw_int.integrableOn
            (hg_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc hle_on
        rw [← intervalIntegral.integral_of_le hle_xn,
          ← intervalIntegral.integral_of_le hle_xn] at h1
        let P : ℝ → ℝ := fun y ↦ (s * (ϕ x + s * (x - y)))⁻¹
        have hP_cont : ContinuousOn P (Icc (x - n) x) :=
          ((continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul
            (continuousOn_const.sub continuousOn_id)))).inv₀ fun y hy ↦
              (mul_pos hs_pos (hg_pos y hy)).ne')
        have hP_deriv : ∀ y ∈ Ioo (x - n) x, HasDerivWithinAt P (g y) (Ioi y) y := fun y hy ↦ by
          have hlin_d : HasDerivAt (fun u ↦ s * (ϕ x + s * (x - u))) (-(s ^ 2)) y := by
            have hd := (((hasDerivAt_const y x).sub (hasDerivAt_id y)).const_mul s).const_add (ϕ x)
              |>.const_mul s
            have hd0 : s * (s * ((0 : ℝ) - 1)) = -(s ^ 2) := by ring
            exact hd0 ▸ (hd : HasDerivAt (fun u ↦ s * (ϕ x + s * (x - u))) _ y)
          have hp := (hlin_d.inv (mul_pos hs_pos (hg_pos y ⟨hy.1.le, hy.2.le⟩)).ne')
            |>.hasDerivWithinAt (s := Ioi y)
          have hd_eq : -(-(s ^ 2)) / (s * (ϕ x + s * (x - y))) ^ 2 = g y := by
            dsimp [g]
            have hne1 : s ≠ 0 := hs_pos.ne'
            have hne2 : ϕ x + s * (x - y) ≠ 0 := (hg_pos y ⟨hy.1.le, hy.2.le⟩).ne'
            field_simp [hne1, hne2]
          exact hd_eq ▸ (hp : HasDerivWithinAt P _ (Ioi y) y)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hle_xn
          hP_cont hP_deriv
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle_xn).mpr
            (hg_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self))
        rw [hftc, intervalIntegral.integral_of_le hle_xn] at h1
        have hPx : P x = (s * ϕ x)⁻¹ := by dsimp [P]; ring_nf
        have hPn : 0 ≤ P (x - n) :=
          inv_nonneg.mpr (mul_pos hs_pos (hg_pos (x - n) ⟨le_rfl, hle_xn⟩)).le
        linarith
      have hlim : Tendsto (fun n : ℕ ↦ ∫ y, (Ioc (x - n) x).indicator w y) atTop
          (𝓝 (∫ y, (Iic x).indicator w y)) :=
        tendsto_integral_of_dominated_convergence w
          (fun n ↦ (hw_cont.measurable.indicator measurableSet_Ioc).aestronglyMeasurable) hw_int
          (fun n ↦ .of_forall fun y ↦ by
            by_cases hy : y ∈ Ioc (x - n) x
            · rw [indicator_of_mem hy, Real.norm_of_nonneg (sq_nonneg _)]
            · rw [indicator_of_notMem hy, norm_zero]; exact sq_nonneg _)
          (.of_forall fun y ↦ by
            by_cases hy : y ≤ x
            · rw [indicator_of_mem hy]
              obtain ⟨N, hN⟩ := exists_nat_gt (x - y)
              refine tendsto_const_nhds.congr' ?_
              filter_upwards [eventually_ge_atTop N] with n hn
              have hmem : y ∈ Ioc (x - n) x :=
                ⟨by linarith [(Nat.cast_le (α := ℝ)).mpr hn], hy⟩
              rw [indicator_of_mem hmem]
            · rw [indicator_of_notMem hy]
              have h0 : ∀ n : ℕ, (Ioc (x - n) x).indicator w y = 0 := fun n ↦
                indicator_of_notMem (fun (hm : y ∈ Ioc (x - n) x) ↦ hy hm.2) w
              simp [h0])
      simp_rw [integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Iic] at hlim
      have hI_le : Iminus x ≤ (s * ϕ x)⁻¹ := le_of_tendsto' hlim htrunc
      have hmul := mul_le_mul_of_nonneg_left hI_le hs_pos.le
      have hcancel : s * (s * ϕ x)⁻¹ = (ϕ x)⁻¹ := by
        have hne1 : s ≠ 0 := hs_pos.ne'
        have hne2 : ϕ x ≠ 0 := (hϕ_pos x).ne'
        field_simp [hne1, hne2]
      dsimp [Dup, s] at hmul ⊢; linarith
  have hψu_mono : Monotone (fellerPsiUp v lam) := fun a b hab ↦ by
    have hDup_int : IntegrableOn Dup (Ioc a b) volume := by
      obtain ⟨MI, hMI⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hIminus_cont.continuousOn (s := Icc a b))
      let MD0 := max |Dϕ a| |Dϕ b|
      simpa only [id_measure_eq_volume] using integrableOn_Ioc_of_meas_bdd StieltjesFunction.id
        (g := Dup)
        ((hDϕ_mono.measurable.mul hIminus_cont.measurable).add
          (hϕ_cont.inv₀ fun y ↦ (hϕ_pos y).ne').measurable)
        a b (MD0 * max MI 0 + 1) fun y hy ↦ by
          have hDy : |Dϕ y| ≤ MD0 := abs_le.mpr
            ⟨by linarith [hDϕ_mono hy.1.le, neg_abs_le (Dϕ a), le_max_left |Dϕ a| |Dϕ b|],
             by linarith [hDϕ_mono hy.2, le_abs_self (Dϕ b), le_max_right |Dϕ a| |Dϕ b|]⟩
          have hIy : |Iminus y| ≤ max MI 0 :=
            (by simpa [Real.norm_eq_abs] using hMI y ⟨hy.1.le, hy.2⟩ : |Iminus y| ≤ MI).trans
              (le_max_left _ _)
          have hinv_le : |(ϕ y)⁻¹| ≤ 1 := by
            rw [abs_of_pos (inv_pos.mpr (hϕ_pos y))]
            exact inv_le_one_of_one_le₀ (hϕ_ge_one y)
          calc |Dup y|
              ≤ |Dϕ y * Iminus y| + |(ϕ y)⁻¹| := abs_add_le _ _
            _ = |Dϕ y| * |Iminus y| + |(ϕ y)⁻¹| := by rw [abs_mul]
            _ ≤ MD0 * max MI 0 + 1 :=
                add_le_add (mul_le_mul hDy hIy (abs_nonneg _) (by positivity)) hinv_le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
      hψu_cont.continuousOn (fun y _ ↦ hψu_rderiv y)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hDup_int)
    rw [intervalIntegral.integral_of_le hab] at hftc
    have hnn : 0 ≤ ∫ x in Ioc a b, Dup x :=
      setIntegral_nonneg measurableSet_Ioc fun y _ ↦ hDup_nonneg y
    linarith
  exact ⟨hψu_cont, hψu_pos, hψu_mono, hfg_u⟩


/-- **Wronskian right-derivative package for `fellerPsiDown` and `fellerPsiUp`**: there exist
monotone right-continuous functions `Dd, Du : ℝ → ℝ` witnessing the generator equations of
`fellerPsiDown` and `fellerPsiUp` whose Wronskian equals `∫ y, (fellerEigenPhi v lam y)⁻¹ ^ 2`
everywhere on `ℝ`. -/
theorem exists_wronskian_derivs_fellerPsi {v : StieltjesFunction ℝ} (hv : StrictMono v)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ Dd Du : ℝ → ℝ,
      Monotone Dd ∧ Monotone Du ∧
      (∀ x, ContinuousWithinAt Dd (Ici x) x) ∧
      (∀ x, ContinuousWithinAt Du (Ici x) x) ∧
      (∀ a b, a ≤ b → Dd b - Dd a = ∫ z in Ioc a b, (lam * fellerPsiDown v lam z) ∂v.measure) ∧
      (∀ a b, a ≤ b → Du b - Du a = ∫ z in Ioc a b, (lam * fellerPsiUp v lam z) ∂v.measure) ∧
      (∀ a b, a ≤ b → fellerPsiDown v lam b - fellerPsiDown v lam a = ∫ y in Ioc a b, Dd y) ∧
      (∀ a b, a ≤ b → fellerPsiUp v lam b - fellerPsiUp v lam a = ∫ y in Ioc a b, Du y) ∧
      ∀ x, fellerPsiDown v lam x * Du x - fellerPsiUp v lam x * Dd x =
        ∫ y, (fellerEigenPhi v lam y)⁻¹ ^ 2 := by
  let ϕ := fellerEigenPhi v lam
  obtain ⟨hϕ_cont, _, hϕ_pos, hfg_ϕ⟩ := fellerEigenPhi_ge_one_and_pos v hlam
  let w : ℝ → ℝ := fun y ↦ (ϕ y)⁻¹ ^ 2
  have hw_cont : Continuous w := (hϕ_cont.inv₀ fun y ↦ (hϕ_pos y).ne').pow 2
  obtain ⟨hw_int_raw, _⟩ := integrable_inv_sq_fellerEigenPhi hv hlam
  have hw_int : Integrable w volume := hw_int_raw
  let W : ℝ := ∫ y, w y
  let ψd := fellerPsiDown v lam
  let ψu := fellerPsiUp v lam
  obtain ⟨_, hψd_pos, _, hfg_d⟩ := hasFellerGen_fellerPsiDown_and_antitone hv hlam
  obtain ⟨_, hψu_pos, _, hfg_u⟩ := hasFellerGen_fellerPsiUp_and_monotone hv hlam
  obtain ⟨Dϕ, hDϕ_rc, _, hDϕ_u⟩ := hasFellerGen_iff.mp hfg_ϕ
  obtain ⟨Dd, hDd_rc, hDd_v, hDd_u⟩ := hasFellerGen_iff.mp hfg_d
  obtain ⟨Du, hDu_rc, hDu_v, hDu_u⟩ := hasFellerGen_iff.mp hfg_u
  have hsum_I (x : ℝ) : (∫ y in Iic x, w y) + ∫ y in Ioi x, w y = W := by
    simpa only [compl_Iic] using integral_add_compl (s := Iic x) measurableSet_Iic hw_int
  have hDd_eq (x : ℝ) : Dd x = Dϕ x * (∫ y in Ioi x, w y) - (ϕ x)⁻¹ := by
    have hd1 := hasDerivWithinAt_Ioi_of_integral_Ioc
      (fun a b hab ↦ by simpa only [id_measure_eq_volume] using hDd_u a b hab) (hDd_rc x)
    have hd2 : HasDerivWithinAt ψd (Dϕ x * (∫ y in Ioi x, w y) - (ϕ x)⁻¹) (Ioi x) x := by
      have hp := (hasDerivWithinAt_Ioi_of_integral_Ioc
        (fun a b hab ↦ by simpa only [id_measure_eq_volume] using hDϕ_u a b hab) (hDϕ_rc x)).mul
        (hasDerivWithinAt_Ioi_setIntegral_Ioi hw_cont hw_int x)
      have hd_eq : Dϕ x * (∫ y in Ioi x, w y) + ϕ x * -w x =
          Dϕ x * (∫ y in Ioi x, w y) - (ϕ x)⁻¹ := by
        dsimp [w]; have hne : ϕ x ≠ 0 := (hϕ_pos x).ne'; field_simp [hne]; ring
      exact hd_eq ▸ (hp : HasDerivWithinAt ψd _ (Ioi x) x)
    exact UniqueDiffWithinAt.eq_deriv (Ioi x) (uniqueDiffWithinAt_Ioi x) hd1 hd2
  have hDu_eq (x : ℝ) : Du x = Dϕ x * (∫ y in Iic x, w y) + (ϕ x)⁻¹ := by
    have hd1 := hasDerivWithinAt_Ioi_of_integral_Ioc
      (fun a b hab ↦ by simpa only [id_measure_eq_volume] using hDu_u a b hab) (hDu_rc x)
    have hIm_eq : (fun u ↦ ∫ y in Iic u, w y) = fun u ↦ W - ∫ y in Ioi u, w y :=
      funext fun u ↦ by linarith [hsum_I u]
    have hd_Im : HasDerivWithinAt (fun u ↦ ∫ y in Iic u, w y) (w x) (Ioi x) x := by
      rw [hIm_eq]
      have hd := (hasDerivWithinAt_const x (Ioi x) W).sub
        (hasDerivWithinAt_Ioi_setIntegral_Ioi hw_cont hw_int x)
      have hd0 : (0 : ℝ) - -w x = w x := by ring
      exact hd0 ▸ (hd : HasDerivWithinAt (fun u ↦ W - ∫ y in Ioi u, w y) _ (Ioi x) x)
    have hd2 : HasDerivWithinAt ψu (Dϕ x * (∫ y in Iic x, w y) + (ϕ x)⁻¹) (Ioi x) x := by
      have hp := (hasDerivWithinAt_Ioi_of_integral_Ioc
        (fun a b hab ↦ by simpa only [id_measure_eq_volume] using hDϕ_u a b hab) (hDϕ_rc x)).mul
        hd_Im
      have hd_eq : Dϕ x * (∫ y in Iic x, w y) + ϕ x * w x =
          Dϕ x * (∫ y in Iic x, w y) + (ϕ x)⁻¹ := by
        dsimp [w]; have hne : ϕ x ≠ 0 := (hϕ_pos x).ne'; field_simp [hne]
      exact hd_eq ▸ (hp : HasDerivWithinAt ψu _ (Ioi x) x)
    exact UniqueDiffWithinAt.eq_deriv (Ioi x) (uniqueDiffWithinAt_Ioi x) hd1 hd2
  have hDd_mono : Monotone Dd := fun a b hab ↦ by
    have hnn := setIntegral_nonneg (μ := v.measure) (s := Ioc a b)
      (f := lam • fellerPsiDown v lam) measurableSet_Ioc
      fun z _ ↦ mul_nonneg hlam.le (hψd_pos z).le
    linarith [(hDd_v a b hab).2]
  have hDu_mono : Monotone Du := fun a b hab ↦ by
    have hnn := setIntegral_nonneg (μ := v.measure) (s := Ioc a b)
      (f := lam • fellerPsiUp v lam) measurableSet_Ioc
      fun z _ ↦ mul_nonneg hlam.le (hψu_pos z).le
    linarith [(hDu_v a b hab).2]
  refine ⟨Dd, Du, hDd_mono, hDu_mono, hDd_rc, hDu_rc,
    fun a b hab ↦ (hDd_v a b hab).2, fun a b hab ↦ (hDu_v a b hab).2,
    fun a b hab ↦ by simpa only [id_measure_eq_volume] using (hDd_u a b hab).2,
    fun a b hab ↦ by simpa only [id_measure_eq_volume] using (hDu_u a b hab).2, fun x ↦ ?_⟩
  rw [hDd_eq x, hDu_eq x]
  dsimp [ψd, ψu, fellerPsiDown, fellerPsiUp, ϕ]
  have hne : fellerEigenPhi v lam x ≠ 0 := (hϕ_pos x).ne'
  calc (fellerEigenPhi v lam x * ∫ y in Ioi x, w y) *
          (Dϕ x * (∫ y in Iic x, w y) + (fellerEigenPhi v lam x)⁻¹) -
        (fellerEigenPhi v lam x * ∫ y in Iic x, w y) *
          (Dϕ x * (∫ y in Ioi x, w y) - (fellerEigenPhi v lam x)⁻¹)
      = (fellerEigenPhi v lam x * (fellerEigenPhi v lam x)⁻¹) *
          ((∫ y in Iic x, w y) + ∫ y in Ioi x, w y) := by ring
    _ = W := by rw [mul_inv_cancel₀ hne, one_mul, hsum_I x]

end FundamentalSolutions

end PaperLib.ProbabilityTheory
