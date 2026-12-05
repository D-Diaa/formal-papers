/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support

import PaperLib.Analysis.Complex.MeasureCauchyTransform.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The Szegő Curve and Szegő Equilibrium Probability Measure

Complex-analytic geometry, polar parametrization, and logarithmic potential theory of the **Szegő
curve** $\Gamma_{\mathrm{Sz}} = \{z \in \mathbb{C} : |z e^{1 - z}| = 1,\ |z| \le 1\}$ and the
**Szegő probability measure** $d\mu_{\mathrm{Sz}}(z) = \frac{1}{2\pi\mathrm{i}}\frac{1 - z}{z}\,dz$
on $\Gamma_{\mathrm{Sz}}$ (G. Szegő, *Sitzungsber. Berliner Math. Ges.* **23**, 50–64, 1924).

## Main declarations

* `Complex.szegoMap`, `Complex.szegoCurve`, `Complex.szegoInterior`, `Complex.szegoExterior`:
  the map $z \mapsto z e^{1 - z}$ and the trichotomous partition of $\mathbb{C}$.
* `Complex.szegoRadius`, `Complex.szegoParam`, `Complex.lipschitzWith_one_szegoRadius`,
  `Complex.lipschitzWith_szegoParam`, `Complex.volume_szegoCurve`,
  `Complex.isPreconnected_szegoInterior`, `Complex.isPreconnected_szegoExterior`:
  polar radius $\rho(\theta) \in [e^{-2}, 1]$, Lipschitz bounds, planar measure zero, connectedness.
* `Complex.szegoPhase`, `Complex.szegoDensity`, `Complex.szegoMeasure`,
  `Complex.integral_szegoMeasure_eq_contour`, `Complex.integral_pow_szegoMeasure`,
  `Complex.integral_inv_szegoMeasure`, `Complex.integral_zpow_neg_szegoMeasure`,
  `Complex.integral_log_norm_szegoMeasure`,
  `Complex.integral_inv_sub_szegoMeasure_of_mem_szegoInterior`,
  `Complex.integral_inv_sub_szegoMeasure_of_mem_szegoExterior`,
  `Complex.integral_log_norm_sub_szegoMeasure_of_mem_szegoInterior`,
  `Complex.integral_log_norm_sub_szegoMeasure_of_mem_szegoExterior`:
  Szegő measure, contour integral, Laurent moments, Cauchy transform, and logarithmic potential.
-/

public section
namespace Complex
open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-! ### 1. The Szegő map and domain partition -/

/-- The Szegő map $z \mapsto z e^{1 - z}$ on $\mathbb{C}$. -/
noncomputable def szegoMap (z : ℂ) : ℂ := z * Complex.exp (1 - z)

theorem szegoMap_def (z : ℂ) : szegoMap z = z * Complex.exp (1 - z) := by rfl

@[simp, grind =] theorem szegoMap_apply (z : ℂ) : szegoMap z = z * Complex.exp (1 - z) := by rfl

/-- Modulus of the Szegő map: $\|z e^{1 - z}\| = \|z\| e^{1 - \mathrm{Re}\, z}$. -/
theorem norm_szegoMap (z : ℂ) : ‖szegoMap z‖ = ‖z‖ * Real.exp (1 - z.re) := by
  rw [szegoMap_def, norm_mul, Complex.norm_exp, sub_re, one_re]

/-- The Szegő curve $\Gamma_{\mathrm{Sz}} = \{z : \|z e^{1 - z}\| = 1,\ \|z\| \le 1\}$. -/
def szegoCurve : Set ℂ := {z : ℂ | ‖z * Complex.exp (1 - z)‖ = 1 ∧ ‖z‖ ≤ 1}

theorem szegoCurve_def : szegoCurve = {z : ℂ | ‖z * Complex.exp (1 - z)‖ = 1 ∧ ‖z‖ ≤ 1} := by rfl

@[simp, grind =] theorem mem_szegoCurve_iff {z : ℂ} :
    z ∈ szegoCurve ↔ ‖z * Complex.exp (1 - z)‖ = 1 ∧ ‖z‖ ≤ 1 := by rfl

/-- The bounded interior $D_{\mathrm{Sz}} = \{z : \|z\| \le 1,\ \|z e^{1 - z}\| < 1\}$. -/
def szegoInterior : Set ℂ := {z : ℂ | ‖z‖ ≤ 1 ∧ ‖z * Complex.exp (1 - z)‖ < 1}

theorem szegoInterior_def :
    szegoInterior = {z : ℂ | ‖z‖ ≤ 1 ∧ ‖z * Complex.exp (1 - z)‖ < 1} := by rfl

@[simp, grind =] theorem mem_szegoInterior_iff {z : ℂ} :
    z ∈ szegoInterior ↔ ‖z‖ ≤ 1 ∧ ‖z * Complex.exp (1 - z)‖ < 1 := by rfl

/-- The unbounded exterior $\Omega_{\mathrm{Sz}} = \{z : 1 < \|z\| \lor 1 < \|z e^{1 - z}\|\}$. -/
def szegoExterior : Set ℂ := {z : ℂ | 1 < ‖z‖ ∨ 1 < ‖z * Complex.exp (1 - z)‖}

theorem szegoExterior_def :
    szegoExterior = {z : ℂ | 1 < ‖z‖ ∨ 1 < ‖z * Complex.exp (1 - z)‖} := by rfl

@[simp, grind =] theorem mem_szegoExterior_iff {z : ℂ} :
    z ∈ szegoExterior ↔ 1 < ‖z‖ ∨ 1 < ‖z * Complex.exp (1 - z)‖ := by rfl

private lemma continuous_norm_mul_exp : Continuous (fun z : ℂ ↦ ‖z * Complex.exp (1 - z)‖) :=
  continuous_norm.comp (continuous_id.mul
    (Complex.continuous_exp.comp (continuous_const.sub continuous_id)))

/-- Every point of `szegoInterior` satisfies `‖z‖ < 1`. -/
theorem norm_lt_one_of_mem_szegoInterior {z : ℂ} (hz : z ∈ szegoInterior) : ‖z‖ < 1 := by
  rcases hz.1.lt_or_eq with hlt | heq; · exact hlt
  have hre : z.re ≤ 1 := (Complex.re_le_norm z).trans_eq heq
  have hmod : 1 ≤ ‖z * Complex.exp (1 - z)‖ := by
    rw [norm_mul, Complex.norm_exp, sub_re, one_re, heq, one_mul]
    exact Real.one_le_exp (by linarith)
  linarith [hz.2]

/-- `Complex.szegoInterior` is open in `ℂ`. -/
theorem isOpen_szegoInterior : IsOpen szegoInterior := by
  have heq : szegoInterior = {z : ℂ | ‖z‖ < 1 ∧ ‖z * Complex.exp (1 - z)‖ < 1} := Set.ext fun _ ↦
    ⟨fun hz ↦ ⟨norm_lt_one_of_mem_szegoInterior hz, hz.2⟩, fun hz ↦ ⟨hz.1.le, hz.2⟩⟩
  exact heq ▸ (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_norm_mul_exp continuous_const)

/-- The origin lies in `Complex.szegoInterior`. -/
theorem zero_mem_szegoInterior : (0 : ℂ) ∈ szegoInterior := by simp

/-- `Complex.szegoExterior` is open in `ℂ`. -/
theorem isOpen_szegoExterior : IsOpen szegoExterior :=
  (isOpen_lt continuous_const continuous_norm).union
    (isOpen_lt continuous_const continuous_norm_mul_exp)

/-- `szegoInterior` and `szegoCurve` are disjoint. -/
theorem disjoint_szegoInterior_szegoCurve : Disjoint szegoInterior szegoCurve :=
  Set.disjoint_left.mpr fun _ hzI hzC ↦ hzI.2.ne hzC.1

/-- `szegoInterior` and `szegoExterior` are disjoint. -/
theorem disjoint_szegoInterior_szegoExterior : Disjoint szegoInterior szegoExterior :=
  Set.disjoint_left.mpr fun _ hzI hzE ↦ hzE.elim (not_lt_of_ge hzI.1) (not_lt_of_ge hzI.2.le)

/-- `szegoCurve` and `szegoExterior` are disjoint. -/
theorem disjoint_szegoCurve_szegoExterior : Disjoint szegoCurve szegoExterior :=
  Set.disjoint_left.mpr fun _ hzC hzE ↦
    hzE.elim (not_lt_of_ge hzC.2) (by rw [hzC.1]; exact lt_irrefl 1)

/-- Trichotomy: `szegoInterior`, `szegoCurve`, and `szegoExterior` cover `ℂ`. -/
theorem szegoInterior_union_szegoCurve_union_szegoExterior :
    szegoInterior ∪ szegoCurve ∪ szegoExterior = Set.univ := by
  ext z; simp only [Set.mem_union, Set.mem_univ, iff_true, mem_szegoInterior_iff,
    mem_szegoCurve_iff, mem_szegoExterior_iff]
  rcases lt_or_ge 1 ‖z‖ with hgt | hle; · exact Or.inr (Or.inl hgt)
  rcases lt_trichotomy ‖z * Complex.exp (1 - z)‖ 1 with hlt | heq | hgt
  · exact Or.inl (Or.inl ⟨hle, hlt⟩)
  · exact Or.inl (Or.inr ⟨heq, hle⟩)
  · exact Or.inr (Or.inr hgt)

/-- `Complex.szegoCurve` is closed in `ℂ`. -/
theorem isClosed_szegoCurve : IsClosed szegoCurve :=
  (isClosed_eq continuous_norm_mul_exp continuous_const).inter
    (isClosed_le continuous_norm continuous_const)

/-- `Complex.szegoCurve` is compact in `ℂ`. -/
theorem isCompact_szegoCurve : IsCompact szegoCurve :=
  (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_szegoCurve fun _ hz ↦
    Metric.mem_closedBall.mpr (by simpa using hz.2)

/-- The origin does not belong to `Complex.szegoCurve`. -/
theorem zero_notMem_szegoCurve : (0 : ℂ) ∉ szegoCurve := by simp

/-- Uniform inner-radius lower bound on $\Gamma_{\mathrm{Sz}}$: $e^{-2} \le \|z\|$. -/
theorem exp_neg_two_le_norm_of_mem_szegoCurve {z : ℂ} (hz : z ∈ szegoCurve) :
    Real.exp (-2) ≤ ‖z‖ := by
  have hmod : ‖z‖ * Real.exp (1 - z.re) = 1 := (norm_szegoMap z).symm.trans hz.1
  have hre : -1 ≤ z.re := neg_le_of_abs_le ((Complex.abs_re_le_norm z).trans hz.2)
  have hle : 1 ≤ ‖z‖ * Real.exp 2 := hmod.symm.trans_le
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg z))
  exact Real.exp_neg 2 ▸
    (inv_le_iff_one_le_mul₀ (Real.exp_pos 2)).mpr (by simpa [mul_comm] using hle)

/-- Defining harmonic identity on $\Gamma_{\mathrm{Sz}}$: $\log \|z\| = \mathrm{Re}\, z - 1$. -/
theorem log_norm_of_mem_szegoCurve {z : ℂ} (hz : z ∈ szegoCurve) : Real.log ‖z‖ = z.re - 1 := by
  have hmod : ‖z‖ * Real.exp (1 - z.re) = 1 := (norm_szegoMap z).symm.trans hz.1
  have hnorm_eq : ‖z‖ = Real.exp (z.re - 1) := mul_right_cancel₀ (Real.exp_pos (1 - z.re)).ne'
    (by rw [hmod, ← Real.exp_add]; ring_nf; exact Real.exp_zero.symm)
  rw [hnorm_eq, Real.log_exp]

/-- The corner point `1` lies on `Complex.szegoCurve`. -/
theorem one_mem_szegoCurve : (1 : ℂ) ∈ szegoCurve := by simp

/-- On $\Gamma_{\mathrm{Sz}}$, $z = 1$ is the unique point of modulus $1$. -/
theorem eq_one_iff_norm_eq_one_of_mem_szegoCurve {z : ℂ} (hz : z ∈ szegoCurve) :
    z = 1 ↔ ‖z‖ = 1 := by
  refine ⟨fun h ↦ by simp [h], fun hnorm ↦ ?_⟩
  have hmod := (norm_szegoMap z).symm.trans hz.1; rw [hnorm, one_mul, Real.exp_eq_one_iff] at hmod
  have hre : z.re = 1 := by linarith
  have hsq : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hnorm, one_pow]
  exact Complex.ext (by simp [hre]) (by simp [sq_eq_zero_iff.mp (by nlinarith : z.im ^ 2 = 0)])

/-- Every point $z \in \Gamma_{\mathrm{Sz}} \setminus \{1\}$ satisfies $\mathrm{Re}\, z < 1$. -/
theorem re_lt_one_of_mem_szegoCurve_of_ne_one {z : ℂ} (hz : z ∈ szegoCurve) (hne : z ≠ 1) :
    z.re < 1 := ((Complex.re_le_norm z).trans hz.2).lt_of_ne fun hre ↦ hne
  ((eq_one_iff_norm_eq_one_of_mem_szegoCurve hz).mpr
    (le_antisymm hz.2 (hre ▸ Complex.re_le_norm z)))

/-! ### 2. Polar parametrization, Lipschitz regularity, measure zero, and connectedness -/

/-- For $\theta \in \mathbb{R}$, $\rho \mapsto \rho e^{1 - \rho \cos\theta}$ is strictly
increasing on $[0, 1]$. -/
theorem strictMonoOn_mul_exp_one_sub_mul_cos (θ : ℝ) :
    StrictMonoOn (fun ρ : ℝ ↦ ρ * Real.exp (1 - ρ * Real.cos θ)) (Set.Icc 0 1) := by
  have hderiv : ∀ ρ : ℝ, HasDerivAt (fun r : ℝ ↦ r * Real.exp (1 - r * Real.cos θ))
      ((1 - ρ * Real.cos θ) * Real.exp (1 - ρ * Real.cos θ)) ρ := fun ρ ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ 1 - r * Real.cos θ) (-Real.cos θ) ρ :=
      ((hasDerivAt_const ρ (1 : ℝ)).sub ((hasDerivAt_id' ρ).mul_const (Real.cos θ))).congr_deriv
        (by ring)
    exact ((hasDerivAt_id' ρ).mul hlin.exp).congr_deriv (by ring)
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (by fun_prop) fun ρ hρ ↦ ?_
  rw [interior_Icc] at hρ; rw [(hderiv ρ).deriv]
  exact mul_pos (by linarith [hρ.2, mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hρ.1.le])
    (Real.exp_pos _)

private lemma exists_szegoRadius (θ : ℝ) :
    ∃ ρ ∈ Set.Icc (0 : ℝ) 1, ρ * Real.exp (1 - ρ * Real.cos θ) = 1 :=
  intermediate_value_Icc zero_le_one (by fun_prop)
    ⟨by simp, by rw [one_mul]; exact Real.one_le_exp (by linarith [Real.cos_le_one θ])⟩

/-- The polar radius $\rho(\theta) \in [e^{-2}, 1]$ of $\Gamma_{\mathrm{Sz}}$ at angle $\theta$. -/
noncomputable def szegoRadius (θ : ℝ) : ℝ := (exists_szegoRadius θ).choose

/-- Defining implicit equation of `Complex.szegoRadius`. -/
theorem szegoRadius_spec (θ : ℝ) :
    szegoRadius θ * Real.exp (1 - szegoRadius θ * Real.cos θ) = 1 :=
  (exists_szegoRadius θ).choose_spec.2

private lemma szegoRadius_mem_Icc_zero_one (θ : ℝ) : szegoRadius θ ∈ Set.Icc (0 : ℝ) 1 :=
  (exists_szegoRadius θ).choose_spec.1

/-- Uniqueness of `Complex.szegoRadius` on $[0, 1]$. -/
theorem eq_szegoRadius_of_mem_Icc {θ ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (heq : ρ * Real.exp (1 - ρ * Real.cos θ) = 1) : ρ = szegoRadius θ :=
  (strictMonoOn_mul_exp_one_sub_mul_cos θ).injOn hρ (szegoRadius_mem_Icc_zero_one θ)
    (heq.trans (szegoRadius_spec θ).symm)

/-- Range bounds $e^{-2} \le \rho(\theta) \le 1$ for `Complex.szegoRadius`. -/
theorem szegoRadius_mem_Icc (θ : ℝ) : szegoRadius θ ∈ Set.Icc (Real.exp (-2)) 1 := by
  obtain ⟨h0, h1⟩ := szegoRadius_mem_Icc_zero_one θ
  have hprod : -1 ≤ szegoRadius θ * Real.cos θ := by nlinarith [Real.neg_one_le_cos θ]
  have hle : 1 ≤ szegoRadius θ * Real.exp 2 := (szegoRadius_spec θ).symm.trans_le
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) h0)
  exact ⟨Real.exp_neg 2 ▸
    (inv_le_iff_one_le_mul₀ (Real.exp_pos 2)).mpr (by simpa [mul_comm] using hle), h1⟩

/-- `Complex.szegoRadius` is everywhere strictly positive. -/
theorem szegoRadius_pos (θ : ℝ) : 0 < szegoRadius θ :=
  (Real.exp_pos (-2)).trans_le (szegoRadius_mem_Icc θ).1

/-- Logarithmic form of the defining equation: $\log \rho(\theta) = \rho(\theta)\cos\theta - 1$. -/
theorem log_szegoRadius (θ : ℝ) : Real.log (szegoRadius θ) = szegoRadius θ * Real.cos θ - 1 := by
  have heq : szegoRadius θ = Real.exp (szegoRadius θ * Real.cos θ - 1) :=
    mul_right_cancel₀ (Real.exp_pos (1 - szegoRadius θ * Real.cos θ)).ne'
      (by rw [szegoRadius_spec θ, ← Real.exp_add]; ring_nf; exact Real.exp_zero.symm)
  conv_lhs => rw [heq]
  exact Real.log_exp _

/-- Evaluation of `Complex.szegoRadius` at `0`. -/
@[simp, grind =] theorem szegoRadius_zero : szegoRadius 0 = 1 :=
  (eq_szegoRadius_of_mem_Icc ⟨zero_le_one, le_rfl⟩ (by simp)).symm

/-- $2\pi$-periodicity of `Complex.szegoRadius`. -/
theorem szegoRadius_add_two_pi (θ : ℝ) : szegoRadius (θ + 2 * Real.pi) = szegoRadius θ :=
  (eq_szegoRadius_of_mem_Icc (szegoRadius_mem_Icc_zero_one θ)
    (by simpa [Real.cos_add_two_pi] using szegoRadius_spec θ)).symm

/-- Evenness of `Complex.szegoRadius`. -/
@[simp, grind =] theorem szegoRadius_neg (θ : ℝ) : szegoRadius (-θ) = szegoRadius θ :=
  (eq_szegoRadius_of_mem_Icc (szegoRadius_mem_Icc_zero_one θ)
    (by simpa [Real.cos_neg] using szegoRadius_spec θ)).symm

/-- Characterization of the corner point: $\rho(\theta) = 1 \iff \cos\theta = 1$. -/
theorem szegoRadius_eq_one_iff {θ : ℝ} : szegoRadius θ = 1 ↔ Real.cos θ = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ (eq_szegoRadius_of_mem_Icc ⟨zero_le_one, le_rfl⟩ (by simp [h])).symm⟩
  have hspec := szegoRadius_spec θ; rw [h, one_mul, Real.exp_eq_one_iff] at hspec; linarith

private lemma one_sub_szegoRadius_mul_cos_pos {θ : ℝ} (hθ : Real.cos θ ≠ 1) :
    0 < 1 - szegoRadius θ * Real.cos θ := by
  linarith [(szegoRadius_mem_Icc θ).2,
    mul_lt_mul_of_pos_left ((Real.cos_le_one θ).lt_of_ne hθ) (szegoRadius_pos θ)]

/-- Global continuity of `Complex.szegoRadius`. -/
theorem continuous_szegoRadius : Continuous szegoRadius := by
  rw [continuous_iff_continuousAt]; intro θ₀; rw [ContinuousAt, tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rcases lt_or_ge a 0 with ha0 | ha0
    · exact Eventually.of_forall fun θ ↦ ha0.trans (szegoRadius_pos θ)
    · have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0, ha.le.trans (szegoRadius_mem_Icc θ₀).2⟩
      have hlt0 : a * Real.exp (1 - a * Real.cos θ₀) < 1 := by
        conv_rhs => rw [← szegoRadius_spec θ₀]
        exact strictMonoOn_mul_exp_one_sub_mul_cos θ₀ ha_mem (szegoRadius_mem_Icc_zero_one θ₀) ha
      filter_upwards [(by fun_prop : ContinuousAt (fun θ ↦ a * Real.exp (1 - a * Real.cos θ))
        θ₀).eventually (gt_mem_nhds hlt0)] with θ hθ
      by_contra! hle; linarith [(strictMonoOn_mul_exp_one_sub_mul_cos θ).monotoneOn
        (szegoRadius_mem_Icc_zero_one θ) ha_mem hle, szegoRadius_spec θ]
  · rcases lt_or_ge 1 b with hb1 | hb1
    · exact Eventually.of_forall fun θ ↦ (szegoRadius_mem_Icc θ).2.trans_lt hb1
    · have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := ⟨(szegoRadius_pos θ₀).le.trans hb.le, hb1⟩
      have hgt0 : 1 < b * Real.exp (1 - b * Real.cos θ₀) := by
        conv_lhs => rw [← szegoRadius_spec θ₀]
        exact strictMonoOn_mul_exp_one_sub_mul_cos θ₀ (szegoRadius_mem_Icc_zero_one θ₀) hb_mem hb
      filter_upwards [(by fun_prop : ContinuousAt (fun θ ↦ b * Real.exp (1 - b * Real.cos θ))
        θ₀).eventually (lt_mem_nhds hgt0)] with θ hθ
      by_contra! hge; linarith [(strictMonoOn_mul_exp_one_sub_mul_cos θ).monotoneOn
        hb_mem (szegoRadius_mem_Icc_zero_one θ) hge, szegoRadius_spec θ]

/-- Away from $\cos\theta = 1$, `Complex.szegoRadius` has derivative
$-\rho(\theta)^2 \sin\theta / (1 - \rho(\theta)\cos\theta)$. -/
theorem hasDerivAt_szegoRadius {θ : ℝ} (hθ : Real.cos θ ≠ 1) :
    HasDerivAt szegoRadius
      (-szegoRadius θ ^ 2 * Real.sin θ / (1 - szegoRadius θ * Real.cos θ)) θ := by
  set ρ₀ := szegoRadius θ with hρ₀_def; have hρ₀_pos : 0 < ρ₀ := szegoRadius_pos θ
  have hden_pos : 0 < 1 - ρ₀ * Real.cos θ := one_sub_szegoRadius_mul_cos_pos hθ
  let q : ℝ → ℝ := fun r ↦ if r = ρ₀ then ρ₀⁻¹ else slope Real.log ρ₀ r
  have hq_lim : Tendsto q (𝓝 ρ₀) (𝓝 ρ₀⁻¹) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp
      (hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_log hρ₀_pos.ne')) ε hε)] with r hr
    by_cases hrr : r = ρ₀ <;> [simpa [q, hrr] using hε; simpa [q, hrr] using hr hrr]
  let A : ℝ → ℝ := fun τ ↦ q (szegoRadius τ) - Real.cos τ
  have hq_mul : ∀ τ : ℝ, A τ * (szegoRadius τ - ρ₀) = ρ₀ * (Real.cos τ - Real.cos θ) := fun τ ↦ by
    have hlog : Real.log (szegoRadius τ) - Real.log ρ₀ =
        (szegoRadius τ - ρ₀) * Real.cos τ + ρ₀ * (Real.cos τ - Real.cos θ) := by
      linarith [log_szegoRadius τ, log_szegoRadius θ]
    by_cases hτ : szegoRadius τ = ρ₀; · dsimp [A]; rw [hτ] at hlog ⊢; linarith
    have hqm : q (szegoRadius τ) * (szegoRadius τ - ρ₀) =
        Real.log (szegoRadius τ) - Real.log ρ₀ := by
      simp only [q, hτ, ↓reduceIte, slope_def_field]; exact div_mul_cancel₀ _ (sub_ne_zero.mpr hτ)
    dsimp [A]; linarith
  have hA0_ne : (1 - ρ₀ * Real.cos θ) / ρ₀ ≠ 0 := div_ne_zero hden_pos.ne' hρ₀_pos.ne'
  have hA_nhds : Tendsto A (𝓝[≠] θ) (𝓝 ((1 - ρ₀ * Real.cos θ) / ρ₀)) := by
    have hval : ρ₀⁻¹ - Real.cos θ = (1 - ρ₀ * Real.cos θ) / ρ₀ := by field_simp [hρ₀_pos.ne']
    exact (hval ▸ (hq_lim.comp continuous_szegoRadius.continuousAt).sub
      Real.continuous_cos.continuousAt).mono_left nhdsWithin_le_nhds
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim : Tendsto (fun τ ↦ ρ₀ / A τ * slope Real.cos θ τ) (𝓝[≠] θ)
      (𝓝 (-ρ₀ ^ 2 * Real.sin θ / (1 - ρ₀ * Real.cos θ))) := by
    have hval : ρ₀ / ((1 - ρ₀ * Real.cos θ) / ρ₀) * -Real.sin θ =
        -ρ₀ ^ 2 * Real.sin θ / (1 - ρ₀ * Real.cos θ) := by field_simp [hρ₀_pos.ne', hden_pos.ne']
    exact hval ▸ ((tendsto_const_nhds (x := ρ₀)).div hA_nhds hA0_ne).mul
      (hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_cos θ))
  refine hlim.congr' ?_
  filter_upwards [hA_nhds.eventually_ne hA0_ne, self_mem_nhdsWithin] with τ hAτ hτne
  simp only [Set.mem_compl_singleton_iff] at hτne; simp only [slope_def_field]
  rw [div_mul_div_comm, ← hq_mul τ, ← hρ₀_def]; field_simp [hAτ, sub_ne_zero.mpr hτne]

private lemma szegoRadius_mul_abs_sin_le {θ : ℝ} :
    szegoRadius θ * |Real.sin θ| ≤ 1 - szegoRadius θ * Real.cos θ := by
  set ρ := szegoRadius θ; set t := 1 - ρ * Real.cos θ
  have hρ_pos : 0 < ρ := szegoRadius_pos θ; have hρ_le1 : ρ ≤ 1 := (szegoRadius_mem_Icc θ).2
  have ht_nonneg : 0 ≤ t := by linarith [mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hρ_pos.le]
  have hquad : ρ ≤ 1 - t + t ^ 2 / 2 := by
    have hρ_eq : ρ = Real.exp (-t) := by
      rw [show -t = Real.log ρ by linarith [log_szegoRadius θ], Real.exp_log hρ_pos]
    let h : ℝ → ℝ := fun s ↦ 1 - s + s ^ 2 / 2 - Real.exp (-s)
    have hd : ∀ s : ℝ, HasDerivAt h (-1 + s + Real.exp (-s)) s := fun s ↦ by
      have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) s s :=
        ((hasDerivAt_pow 2 s).div_const (2 : ℝ)).congr_deriv (by ring)
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2) (-1 + s) s :=
        (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).add hp).congr_deriv (by ring)
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-s)) s :=
        ((hasDerivAt_neg' s).exp).congr_deriv (by ring)
      exact (h1.sub h2).congr_deriv (by ring)
    have h0 := monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt)
      (fun s _ ↦ by rw [(hd s).deriv]; linarith [Real.add_one_le_exp (-s)])
      (le_rfl : (0 : ℝ) ≤ 0) ht_nonneg ht_nonneg
    dsimp [h] at h0; rw [hρ_eq]; linarith [Real.exp_zero]
  have h1 : ρ * (1 - Real.cos θ) ≤ t ^ 2 / 2 := by linarith
  have h1p : ρ * (1 + Real.cos θ) ≤ 2 := by nlinarith [Real.cos_le_one θ, Real.neg_one_le_cos θ]
  refine le_of_sq_le_sq ?_ ht_nonneg
  calc (ρ * |Real.sin θ|) ^ 2 = (ρ * (1 + Real.cos θ)) * (ρ * (1 - Real.cos θ)) := by
        rw [mul_pow, sq_abs, show Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 by
          linarith [Real.sin_sq_add_cos_sq θ]]; ring
    _ ≤ 2 * (t ^ 2 / 2) :=
        mul_le_mul h1p h1 (mul_nonneg hρ_pos.le (by linarith [Real.cos_le_one θ])) zero_le_two
    _ = t ^ 2 := by ring

private lemma cos_ne_one_of_mem_Ioo_two_pi_mul (k : ℤ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo ((k : ℝ) * (2 * Real.pi)) (((k + 1 : ℤ) : ℝ) * (2 * Real.pi))) :
    Real.cos θ ≠ 1 := by
  rw [ne_eq, Real.cos_eq_one_iff]; rintro ⟨m, rfl⟩; have h2pi : 0 < 2 * Real.pi := by positivity
  have := Int.cast_lt.mp ((mul_lt_mul_iff_left₀ h2pi).mp hθ.1)
  have := Int.cast_lt.mp ((mul_lt_mul_iff_left₀ h2pi).mp hθ.2); omega

private lemma lipschitzWith_of_periodic_deriv_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {C : ℝ≥0} (hcont : Continuous f)
    (hderiv : ∀ θ : ℝ, Real.cos θ ≠ 1 → DifferentiableAt ℝ f θ ∧ ‖deriv f θ‖ ≤ C) :
    LipschitzWith C f := by
  have hstep : ∀ (k : ℤ) {a b : ℝ}, (k : ℝ) * (2 * Real.pi) ≤ a → a ≤ b →
      b ≤ ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) → ‖f b - f a‖ ≤ (C : ℝ) * (b - a) :=
    fun k a b hka hab hbk ↦ by
      rcases hab.eq_or_lt with rfl | hlt; · simp
      let an : ℕ → ℝ := fun n ↦ a + (b - a) / ((n : ℝ) + 3)
      let bn : ℕ → ℝ := fun n ↦ b - (b - a) / ((n : ℝ) + 3)
      have hbound_n : ∀ n : ℕ, ‖f (bn n) - f (an n)‖ ≤ (C : ℝ) * (b - a) := fun n ↦ by
        have hn3 : (2 : ℝ) < (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hpos : 0 < (b - a) / ((n : ℝ) + 3) := div_pos (sub_pos.mpr hlt) (by linarith)
        have hlt2 := div_lt_div_of_pos_left (sub_pos.mpr hlt) zero_lt_two hn3
        let s := Set.Ioo ((k : ℝ) * (2 * Real.pi)) (((k + 1 : ℤ) : ℝ) * (2 * Real.pi))
        have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
          (fun x hx ↦ (hderiv x (cos_ne_one_of_mem_Ioo_two_pi_mul k hx)).1)
          (fun x hx ↦ (hderiv x (cos_ne_one_of_mem_Ioo_two_pi_mul k hx)).2) (convex_Ioo _ _)
          (⟨by dsimp [an]; linarith, by dsimp [an]; linarith⟩ : an n ∈ s)
          (⟨by dsimp [bn]; linarith, by dsimp [bn]; linarith⟩ : bn n ∈ s)
        rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [an, bn]; linarith)] at hmvt
        exact hmvt.trans (mul_le_mul_of_nonneg_left (by dsimp [an, bn]; linarith) C.coe_nonneg)
      have hdiv0 : Tendsto (fun n : ℕ ↦ (b - a) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact le_of_tendsto'
        (((hcont.continuousAt.tendsto.comp (by simpa [bn] using tendsto_const_nhds.sub hdiv0)).sub
          (hcont.continuousAt.tendsto.comp
            (by simpa [an] using tendsto_const_nhds.add hdiv0))).norm) hbound_n
  have hind : ∀ (n : ℕ) (k : ℤ) {a b : ℝ}, (k : ℝ) * (2 * Real.pi) ≤ a → a ≤ b →
      b ≤ ((k + n : ℤ) : ℝ) * (2 * Real.pi) → ‖f b - f a‖ ≤ (C : ℝ) * (b - a) := by
    intro n; induction n with
    | zero =>
      intro k a b hka hab hbk
      exact hstep k hka hab
        (hbk.trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)))
    | succ n ih =>
      intro k a b hka hab hbk; set m : ℝ := ((k + n : ℤ) : ℝ) * (2 * Real.pi)
      have hbk' : b ≤ (((k + n) + 1 : ℤ) : ℝ) * (2 * Real.pi) := by simpa [add_assoc] using hbk
      by_cases hbm : b ≤ m; · exact ih k hka hab hbm
      by_cases ham : m ≤ a; · exact hstep (k + n) ham hab hbk'
      exact (norm_sub_le_norm_sub_add_norm_sub _ (f m) _).trans
        ((add_le_add (hstep (k + n) le_rfl (le_of_not_ge hbm) hbk')
          (ih k hka (le_of_not_ge ham) le_rfl)).trans_eq (by ring))
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x y]; exact this y x (le_of_not_ge hxy)
  have h2pi : 0 < 2 * Real.pi := by positivity
  set k : ℤ := ⌊x / (2 * Real.pi)⌋; set m : ℤ := ⌊y / (2 * Real.pi)⌋ + 1
  have hkx : (k : ℝ) * (2 * Real.pi) ≤ x := (le_div_iff₀ h2pi).mp (Int.floor_le _)
  have hym : y ≤ (m : ℝ) * (2 * Real.pi) :=
    (div_le_iff₀ h2pi).mp (by push_cast [m]; exact (Int.lt_floor_add_one _).le)
  obtain ⟨n, hn⟩ := Int.le.dest
    (Int.cast_le.mp ((mul_le_mul_iff_left₀ h2pi).mp ((hkx.trans hxy).trans hym)))
  rw [dist_comm (f x) (f y), dist_eq_norm, dist_comm x y, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr hxy)]
  exact hind n k hkx hxy (hn ▸ hym)

/-- Global $1$-Lipschitz regularity of `Complex.szegoRadius` on $\mathbb{R}$. -/
theorem lipschitzWith_one_szegoRadius : LipschitzWith 1 szegoRadius := by
  refine lipschitzWith_of_periodic_deriv_le continuous_szegoRadius fun θ hθ ↦ ?_
  have hd := hasDerivAt_szegoRadius hθ; refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.deriv, Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_pow,
    abs_of_pos (szegoRadius_pos θ), abs_of_pos (one_sub_szegoRadius_mul_cos_pos hθ),
    NNReal.coe_one, div_le_one (one_sub_szegoRadius_mul_cos_pos hθ)]
  exact (show szegoRadius θ ^ 2 * |Real.sin θ| = szegoRadius θ * (szegoRadius θ * |Real.sin θ|) by
    ring).trans_le ((mul_le_mul (szegoRadius_mem_Icc θ).2 szegoRadius_mul_abs_sin_le
      (mul_nonneg (szegoRadius_pos θ).le (abs_nonneg _)) zero_le_one).trans_eq (one_mul _))

/-- Polar parametrization $\gamma(\theta) = \rho(\theta) e^{\mathrm{i}\theta}$ of
$\Gamma_{\mathrm{Sz}}$. -/
noncomputable def szegoParam (θ : ℝ) : ℂ := (szegoRadius θ : ℂ) * Complex.exp (θ * Complex.I)

theorem szegoParam_def (θ : ℝ) :
    szegoParam θ = (szegoRadius θ : ℂ) * Complex.exp (θ * Complex.I) := by rfl

/-- Global continuity of `Complex.szegoParam`. -/
theorem continuous_szegoParam : Continuous szegoParam :=
  (Complex.continuous_ofReal.comp continuous_szegoRadius).mul
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))

/-- Evaluation of `Complex.szegoParam` at `0`. -/
@[simp, grind =] theorem szegoParam_zero : szegoParam 0 = 1 := by simp [szegoParam_def]

/-- Modulus of `Complex.szegoParam`: $\|\gamma(\theta)\| = \rho(\theta)$. -/
theorem norm_szegoParam (θ : ℝ) : ‖szegoParam θ‖ = szegoRadius θ := by
  rw [szegoParam_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (szegoRadius_pos θ).le,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Real part of `Complex.szegoParam`: $\mathrm{Re}\,\gamma(\theta) = \rho(\theta)\cos\theta$. -/
theorem szegoParam_re (θ : ℝ) : (szegoParam θ).re = szegoRadius θ * Real.cos θ := by
  rw [szegoParam_def, Complex.exp_mul_I, mul_add]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]

/-- Imaginary part of `Complex.szegoParam`:
$\mathrm{Im}\,\gamma(\theta) = \rho(\theta)\sin\theta$. -/
theorem szegoParam_im (θ : ℝ) : (szegoParam θ).im = szegoRadius θ * Real.sin θ := by
  rw [szegoParam_def, Complex.exp_mul_I, mul_add, ← mul_assoc]
  simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]

/-- Every point `szegoParam θ` lies on `Complex.szegoCurve`. -/
theorem szegoParam_mem_szegoCurve (θ : ℝ) : szegoParam θ ∈ szegoCurve := by
  rw [mem_szegoCurve_iff, norm_mul, Complex.norm_exp, sub_re, one_re, norm_szegoParam,
    szegoParam_re]
  exact ⟨szegoRadius_spec θ, (szegoRadius_mem_Icc θ).2⟩

/-- Periodicity of `Complex.szegoParam` at $\pm \pi$. -/
theorem szegoParam_neg_pi_eq_pi : szegoParam (-Real.pi) = szegoParam Real.pi := by
  have hrad : szegoRadius (-Real.pi) = szegoRadius Real.pi := by
    have := szegoRadius_add_two_pi (-Real.pi); ring_nf at this ⊢; exact this.symm
  simp [szegoParam_def, hrad, Complex.exp_mul_I]

/-- The polar parametrization maps $[-\pi, \pi]$ onto $\Gamma_{\mathrm{Sz}}$. -/
theorem image_szegoParam_Icc : szegoParam '' Set.Icc (-Real.pi) Real.pi = szegoCurve := by
  refine Set.Subset.antisymm
    (by rintro _ ⟨θ, -, rfl⟩; exact szegoParam_mem_szegoCurve θ) fun z hz ↦ ?_
  have hzne : z ≠ 0 := fun h ↦ zero_notMem_szegoCurve (h ▸ hz)
  refine ⟨z.arg, Set.Ioc_subset_Icc_self (Complex.arg_mem_Ioc z), ?_⟩
  have hre : z.re = ‖z‖ * Real.cos z.arg := by
    rw [Complex.cos_arg hzne, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hzne)]
  have hspec : ‖z‖ * Real.exp (1 - ‖z‖ * Real.cos z.arg) = 1 := by
    have h1 := hz.1; rwa [norm_mul, Complex.norm_exp, sub_re, one_re, hre] at h1
  rw [szegoParam_def, ← eq_szegoRadius_of_mem_Icc ⟨norm_nonneg z, hz.2⟩ hspec]
  exact Complex.norm_mul_exp_arg_mul_I z

/-- Derivative of `Complex.szegoParam` away from $\cos\theta = 1$. -/
theorem hasDerivAt_szegoParam {θ : ℝ} (hθ : Real.cos θ ≠ 1) :
    HasDerivAt szegoParam
      ((((-szegoRadius θ ^ 2 * Real.sin θ / (1 - szegoRadius θ * Real.cos θ) : ℝ) : ℂ) +
        Complex.I * (szegoRadius θ : ℂ)) * Complex.exp (θ * Complex.I)) θ := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (t * Complex.I))
      (Complex.exp (θ * Complex.I) * Complex.I) θ :=
    (((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).congr_deriv (by simp)).cexp
  exact ((hasDerivAt_szegoRadius hθ).ofReal_comp.mul hexp).congr_deriv (by ring)

/-- Global $\sqrt{2}$-Lipschitz regularity of `Complex.szegoParam` on $\mathbb{R}$. -/
theorem lipschitzWith_szegoParam : LipschitzWith (Real.nnabs (Real.sqrt 2)) szegoParam := by
  refine lipschitzWith_of_periodic_deriv_le continuous_szegoParam fun θ hθ ↦ ?_
  have hd := hasDerivAt_szegoParam hθ; refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.deriv, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Real.coe_nnabs,
    abs_of_nonneg (Real.sqrt_nonneg 2)]
  set d := -szegoRadius θ ^ 2 * Real.sin θ / (1 - szegoRadius θ * Real.cos θ)
  have hnsq : ‖(d : ℂ) + Complex.I * (szegoRadius θ : ℂ)‖ ^ 2 = d ^ 2 + szegoRadius θ ^ 2 := by
    rw [show (d : ℂ) + Complex.I * (szegoRadius θ : ℂ) = ⟨d, szegoRadius θ⟩ from
      Complex.ext (by simp) (by simp), Complex.sq_norm, Complex.normSq_mk]; ring
  have hd_abs : |d| ≤ 1 := by
    have hlip :=
      norm_deriv_le_of_lipschitz (𝕜 := ℝ) (F := ℝ) (x₀ := θ) lipschitzWith_one_szegoRadius
    rwa [(hasDerivAt_szegoRadius hθ).deriv, Real.norm_eq_abs, NNReal.coe_one] at hlip
  have hd_sq : d ^ 2 ≤ 1 := by nlinarith [abs_le.mp hd_abs]
  have hr_sq : szegoRadius θ ^ 2 ≤ 1 := by nlinarith [szegoRadius_pos θ, (szegoRadius_mem_Icc θ).2]
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- Uniform tangent-speed bound $\|\gamma'(\theta)\| \le \sqrt{2}$ on $\mathbb{R}$. -/
theorem norm_deriv_szegoParam_le (θ : ℝ) : ‖deriv szegoParam θ‖ ≤ Real.sqrt 2 := by
  have h := norm_deriv_le_of_lipschitz (𝕜 := ℝ) (F := ℂ) (x₀ := θ) lipschitzWith_szegoParam
  rwa [Real.coe_nnabs, abs_of_nonneg (Real.sqrt_nonneg 2)] at h

/-- The Szegő curve has planar ($2$-dimensional Lebesgue) measure zero in $\mathbb{C}$. -/
theorem volume_szegoCurve : MeasureTheory.volume szegoCurve = 0 := by
  have hlip2 : ∀ x y : ℝ, ‖szegoParam x - szegoParam y‖ ≤ 2 * |x - y| := fun x y ↦ by
    have h := lipschitzWith_szegoParam.dist_le_mul x y
    rw [dist_eq_norm, Real.dist_eq, Real.coe_nnabs, abs_of_nonneg (Real.sqrt_nonneg 2)] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_sq zero_le_two ▸ Real.sqrt_le_sqrt (by norm_num)) (abs_nonneg _))
  have hbound : ∀ n : ℕ, MeasureTheory.volume szegoCurve ≤
      ENNReal.ofReal (12 * Real.pi ^ 3 / ((n : ℝ) + 1)) := fun n ↦ by
    let N : ℕ := n + 1; have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    let h : ℝ := Real.pi / (N : ℝ); have hh_pos : 0 < h := by positivity
    let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    have hcov : szegoCurve ⊆ ⋃ m ∈ S, Metric.closedBall (szegoParam ((m : ℝ) * h)) (2 * h) := by
      rw [← image_szegoParam_Icc]; rintro _ ⟨θ, hθ, rfl⟩; let m : ℤ := ⌊θ / h⌋
      have hm_lo : -(N : ℤ) ≤ m := Int.le_floor.mpr <| (le_div_iff₀ hh_pos).mpr <| by
        dsimp [h]; push_cast; rw [neg_mul, mul_div_cancel₀ _ hN_pos.ne']; exact hθ.1
      have hm_hi : m ≤ (N : ℤ) := Int.floor_le_iff.mpr <| by
        have : θ / h ≤ (N : ℝ) := (div_le_iff₀ hh_pos).mpr <| by
          dsimp [h]; rw [mul_comm, div_mul_cancel₀ _ hN_pos.ne']; exact hθ.2
        push_cast; linarith
      refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩) ?_
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hd1 : 0 ≤ θ - (m : ℝ) * h := sub_nonneg.mpr ((le_div_iff₀ hh_pos).mp (Int.floor_le _))
      have hd2 : θ - (m : ℝ) * h ≤ h := by
        linarith [(div_lt_iff₀ hh_pos).mp (Int.lt_floor_add_one (θ / h))]
      exact (hlip2 θ ((m : ℝ) * h)).trans
        (mul_le_mul_of_nonneg_left (by rwa [abs_of_nonneg hd1]) zero_le_two)
    have hcard : (S.card : ℝ) ≤ 3 * (N : ℝ) := by
      rw [show S.card = 2 * (n + 1) + 1 by simp [S, N]; omega]; dsimp [N]; push_cast; linarith
    calc MeasureTheory.volume szegoCurve
        ≤ ∑ m ∈ S, MeasureTheory.volume (Metric.closedBall (szegoParam ((m : ℝ) * h)) (2 * h)) :=
          (measure_mono hcov).trans (measure_biUnion_finset_le S _)
      _ = ∑ _m ∈ S, ENNReal.ofReal (4 * h ^ 2 * Real.pi) := Finset.sum_congr rfl fun _ _ ↦ by
          rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow (by positivity),
            show (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi from ENNReal.ofReal_coe_nnreal.symm,
            ← ENNReal.ofReal_mul (by positivity)]; ring_nf
      _ = ENNReal.ofReal ((S.card : ℝ) * (4 * h ^ 2 * Real.pi)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (12 * Real.pi ^ 3 / ((n : ℝ) + 1)) := ENNReal.ofReal_le_ofReal <|
          (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq
            (by dsimp [h, N]; push_cast; field_simp; ring)
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (12 * Real.pi ^ 3 / ((n : ℝ) + 1)))
      atTop (𝓝 0) := ENNReal.ofReal_zero ▸ ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto' hlim hbound)

private lemma isPreconnected_of_basepoint {s : Set ℂ} {z₀ : ℂ} (hz₀ : z₀ ∈ s)
    (hconn : ∀ z ∈ s, ∃ t ⊆ s, IsPreconnected t ∧ z₀ ∈ t ∧ z ∈ t) : IsPreconnected s := by
  intro u v hu hv hsu ⟨a, has, hau⟩ ⟨b, hbs, hbv⟩
  by_cases hz₀u : z₀ ∈ u
  · obtain ⟨t, hts, htconn, hzt, hbt⟩ := hconn b hbs
    obtain ⟨w, hwt, hwu, hwv⟩ := htconn u v hu hv (hts.trans hsu) ⟨z₀, hzt, hz₀u⟩ ⟨b, hbt, hbv⟩
    exact ⟨w, hts hwt, hwu, hwv⟩
  · obtain ⟨t, hts, htconn, hzt, hat⟩ := hconn a has
    obtain ⟨w, hwt, hwu, hwv⟩ := htconn u v hu hv (hts.trans hsu) ⟨a, hat, hau⟩
      ⟨z₀, hzt, (hsu hz₀).resolve_left hz₀u⟩
    exact ⟨w, hts hwt, hwu, hwv⟩

/-- `Complex.szegoInterior` is preconnected (star-shaped around `0`). -/
theorem isPreconnected_szegoInterior : IsPreconnected szegoInterior := by
  refine isPreconnected_of_basepoint zero_mem_szegoInterior fun z hz ↦
    ⟨(fun t : ℝ ↦ (t : ℂ) * z) '' Set.Icc 0 1, ?_, isPreconnected_Icc.image _ (by fun_prop),
      ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩⟩
  rintro _ ⟨t, ht, rfl⟩; by_cases hz0 : z = 0; · simp [hz0]
  have hntz : ‖(t : ℂ) * z‖ = t * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
  refine ⟨hntz ▸ by nlinarith [ht.1, ht.2, hz.1, norm_nonneg z], ?_⟩
  have hre_z : z.re = ‖z‖ * Real.cos z.arg := by
    rw [Complex.cos_arg hz0, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz0)]
  rw [norm_mul, Complex.norm_exp, sub_re, one_re, hntz, mul_re, ofReal_re, ofReal_im, zero_mul,
    sub_zero, hre_z, ← mul_assoc]
  have hz_mod : ‖z‖ * Real.exp (1 - ‖z‖ * Real.cos z.arg) < 1 := by
    have h2 := hz.2; rwa [norm_mul, Complex.norm_exp, sub_re, one_re, hre_z] at h2
  exact ((strictMonoOn_mul_exp_one_sub_mul_cos z.arg).monotoneOn
    ⟨mul_nonneg ht.1 (norm_nonneg z), by nlinarith [ht.2, hz.1, norm_nonneg z]⟩
    ⟨norm_nonneg z, hz.1⟩ (mul_le_of_le_one_left (norm_nonneg z) ht.2)).trans_lt hz_mod

/-- `Complex.szegoExterior` is preconnected. -/
theorem isPreconnected_szegoExterior : IsPreconnected szegoExterior := by
  let C2 : Set ℂ := Set.range (fun θ : ℝ ↦ (2 : ℂ) * Complex.exp (θ * Complex.I))
  have hC2_sub : C2 ⊆ szegoExterior := by
    rintro _ ⟨θ, rfl⟩; refine Or.inl ?_; rw [norm_mul, Complex.norm_exp_ofReal_mul_I]; norm_num
  refine isPreconnected_of_basepoint (Or.inl (by norm_num) : (2 : ℂ) ∈ szegoExterior) fun z hz ↦ ?_
  have hz0 : z ≠ 0 := fun h ↦
    Set.disjoint_left.mp disjoint_szegoInterior_szegoExterior (h ▸ zero_mem_szegoInterior) hz
  let ray : ℝ → ℂ := fun r ↦ (r : ℂ) * Complex.exp (z.arg * Complex.I)
  let seg : Set ℂ := ray '' Set.uIcc ‖z‖ 2
  have hmeet : (seg ∩ C2).Nonempty :=
    ⟨ray 2, ⟨2, right_mem_uIcc, rfl⟩, ⟨z.arg, rfl⟩⟩
  have hseg_sub : seg ⊆ szegoExterior := by
    rintro _ ⟨r, hr, rfl⟩; rw [Set.mem_uIcc] at hr
    have hr_pos : 0 < r := by
      rcases hr with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (norm_pos_iff.mpr hz0).trans_le h1
      · linarith
    have hnr : ‖ray r‖ = r := by
      dsimp [ray]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rcases lt_or_ge 1 r with hr1 | hr1; · exact Or.inl (by rwa [hnr])
    have hzr : ‖z‖ ≤ r := hr.elim And.left fun ⟨h2, _⟩ ↦ absurd hr1 (by linarith)
    have hre_z : z.re = ‖z‖ * Real.cos z.arg := by
      rw [Complex.cos_arg hz0, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz0)]
    have hz_mod : 1 < ‖z‖ * Real.exp (1 - ‖z‖ * Real.cos z.arg) :=
      hz.elim (fun h1 ↦ absurd h1 (not_lt_of_ge (hzr.trans hr1)))
        fun h2 ↦ by rwa [norm_mul, Complex.norm_exp, sub_re, one_re, hre_z] at h2
    have hre_r : (ray r).re = r * Real.cos z.arg := by
      dsimp [ray]; rw [Complex.exp_mul_I, mul_add]
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    refine Or.inr ?_; rw [norm_mul, Complex.norm_exp, sub_re, one_re, hnr, hre_r]
    exact hz_mod.trans_le ((strictMonoOn_mul_exp_one_sub_mul_cos z.arg).monotoneOn
      ⟨norm_nonneg z, hzr.trans hr1⟩ ⟨hr_pos.le, hr1⟩ hzr)
  exact ⟨seg ∪ C2, Set.union_subset hseg_sub hC2_sub,
    (isPreconnected_uIcc.image _ (by fun_prop)).union' hmeet (isPreconnected_range (by fun_prop)),
    Or.inr ⟨0, by simp⟩, Or.inl ⟨‖z‖, left_mem_uIcc, Complex.norm_mul_exp_arg_mul_I z⟩⟩

/-! ### 3. Szegő probability measure, contour integrals, moments, and potential theory -/

/-- Monotone angular phase $\psi(\theta) = \theta - \rho(\theta)\sin\theta$. -/
noncomputable def szegoPhase (θ : ℝ) : ℝ := θ - szegoRadius θ * Real.sin θ

theorem szegoPhase_def (θ : ℝ) : szegoPhase θ = θ - szegoRadius θ * Real.sin θ := by rfl

@[simp, grind =] theorem szegoPhase_apply (θ : ℝ) :
    szegoPhase θ = θ - szegoRadius θ * Real.sin θ := by rfl

/-- Angular probability density of `Complex.szegoMeasure` on $(-\pi, \pi]$. -/
noncomputable def szegoDensity (θ : ℝ) : ℝ :=
  if Real.cos θ = 1 then 0 else (2 * Real.pi)⁻¹ * (‖1 - szegoParam θ‖ ^ 2 / (1 - (szegoParam θ).re))

theorem szegoDensity_def (θ : ℝ) : szegoDensity θ = if Real.cos θ = 1 then 0
    else (2 * Real.pi)⁻¹ * (‖1 - szegoParam θ‖ ^ 2 / (1 - (szegoParam θ).re)) := by rfl

private lemma norm_one_sub_szegoParam_sq (θ : ℝ) : ‖1 - szegoParam θ‖ ^ 2 =
    (1 - szegoRadius θ * Real.cos θ) ^ 2 + (szegoRadius θ * Real.sin θ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, sub_re, one_re, sub_im, one_im, szegoParam_re,
    szegoParam_im]; ring

/-- Away from $\cos\theta = 1$, $\psi'(\theta) = 2\pi \, \mathrm{szegoDensity}(\theta)$. -/
theorem hasDerivAt_szegoPhase {θ : ℝ} (hθ : Real.cos θ ≠ 1) :
    HasDerivAt szegoPhase (2 * Real.pi * szegoDensity θ) θ := by
  refine ((hasDerivAt_id' θ).sub
    ((hasDerivAt_szegoRadius hθ).mul (Real.hasDerivAt_sin θ))).congr_deriv ?_
  simp only [szegoDensity_def, hθ, ↓reduceIte, norm_one_sub_szegoParam_sq, szegoParam_re]
  field_simp [Real.pi_ne_zero, (one_sub_szegoRadius_mul_cos_pos hθ).ne']; ring

/-- Nonnegativity of `Complex.szegoDensity`. -/
theorem szegoDensity_nonneg (θ : ℝ) : 0 ≤ szegoDensity θ := by
  rw [szegoDensity_def]; split_ifs with hθ; · exact le_rfl
  have := one_sub_szegoRadius_mul_cos_pos hθ; rw [szegoParam_re]; positivity

/-- Uniform upper bound $\mathrm{szegoDensity}(\theta) \le \pi^{-1}$ on $\mathbb{R}$. -/
theorem szegoDensity_le_inv_pi (θ : ℝ) : szegoDensity θ ≤ Real.pi⁻¹ := by
  rw [szegoDensity_def]; split_ifs with hθ; · positivity
  have hden : 0 < 1 - szegoRadius θ * Real.cos θ := one_sub_szegoRadius_mul_cos_pos hθ
  have hnum : ‖1 - szegoParam θ‖ ^ 2 ≤ 2 * (1 - szegoRadius θ * Real.cos θ) := by
    rw [norm_one_sub_szegoParam_sq]
    have : szegoRadius θ ^ 2 ≤ 1 := by nlinarith [szegoRadius_pos θ, (szegoRadius_mem_Icc θ).2]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [szegoParam_re]
  exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ hden).mpr hnum) (by positivity)).trans_eq
    (by field_simp [Real.pi_ne_zero])

/-- Contour-Jacobian identity on $\Gamma_{\mathrm{Sz}} \setminus \{1\}$:
$\frac{1}{2\pi\mathrm{i}} \frac{1 - \gamma(\theta)}{\gamma(\theta)} \gamma'(\theta) =
\mathrm{szegoDensity}(\theta)$. -/
theorem contourFactor_mul_deriv_szegoParam {θ : ℝ} (hθ : Real.cos θ ≠ 1) :
    (2 * Real.pi * Complex.I)⁻¹ * ((1 - szegoParam θ) / szegoParam θ) * deriv szegoParam θ =
      (szegoDensity θ : ℂ) := by
  rw [(hasDerivAt_szegoParam hθ).deriv]
  have hρ_ne : (szegoRadius θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (szegoRadius_pos θ).ne'
  have hu_ne : 1 - szegoRadius θ * Real.cos θ ≠ 0 := (one_sub_szegoRadius_mul_cos_pos hθ).ne'
  have hexp_ne : Complex.exp (θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hcore : (1 - szegoParam θ) *
      ((((-szegoRadius θ ^ 2 * Real.sin θ / (1 - szegoRadius θ * Real.cos θ) : ℝ) : ℂ) +
        Complex.I * (szegoRadius θ : ℂ))) = Complex.I * (szegoRadius θ : ℂ) *
          ((‖1 - szegoParam θ‖ ^ 2 / (1 - szegoRadius θ * Real.cos θ) : ℝ) : ℂ) := by
    rw [norm_one_sub_szegoParam_sq]; apply Complex.ext
    · simp only [mul_re, sub_re, one_re, szegoParam_re, add_re, ofReal_re, I_re, zero_mul,
        ofReal_im, I_im, one_mul, sub_zero, add_zero, sub_im, one_im, szegoParam_im, zero_sub,
        add_im, mul_im, mul_zero]; field_simp [hu_ne]; ring
    · simp only [mul_im, sub_re, one_re, szegoParam_re, add_im, ofReal_im, I_re, zero_mul,
        ofReal_re, I_im, one_mul, add_zero, zero_add, sub_im, one_im, szegoParam_im, zero_sub,
        add_re, mul_re, sub_zero]; field_simp [hu_ne]
  have hsimp : ((1 - szegoParam θ) / szegoParam θ) *
      ((((-szegoRadius θ ^ 2 * Real.sin θ / (1 - szegoRadius θ * Real.cos θ) : ℝ) : ℂ) +
        Complex.I * (szegoRadius θ : ℂ)) * Complex.exp (θ * Complex.I)) =
      ((1 - szegoParam θ) * (((-szegoRadius θ ^ 2 * Real.sin θ /
        (1 - szegoRadius θ * Real.cos θ) : ℝ) : ℂ) + Complex.I * (szegoRadius θ : ℂ))) /
          (szegoRadius θ : ℂ) := by simp only [szegoParam_def]; field_simp [hρ_ne, hexp_ne]
  rw [mul_assoc, hsimp, hcore]; simp only [szegoDensity_def, hθ, ↓reduceIte, szegoParam_re]
  push_cast; field_simp [hρ_ne, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]

private lemma measurable_szegoDensity : Measurable szegoDensity :=
  Measurable.ite (isClosed_eq Real.continuous_cos continuous_const).measurableSet measurable_const
    (measurable_const.mul (((continuous_const.sub continuous_szegoParam).norm.pow 2).measurable.div
      (continuous_const.sub (Complex.continuous_re.comp continuous_szegoParam)).measurable))

private lemma intervalIntegrable_szegoDensity_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} (hg : Continuous g) (a b : ℝ) :
    IntervalIntegrable (fun θ ↦ szegoDensity θ • g θ) volume a b := by
  rw [intervalIntegrable_iff]
  have : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  obtain ⟨M, hM⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn hg.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg (g a)).trans (hM a left_mem_uIcc)
  refine (integrable_const (Real.pi⁻¹ * M)).mono'
    (measurable_szegoDensity.aestronglyMeasurable.smul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
  rw [norm_smul, Real.norm_of_nonneg (szegoDensity_nonneg θ)]
  exact mul_le_mul (szegoDensity_le_inv_pi θ) (hM θ (uIoc_subset_uIcc hθ))
    (norm_nonneg _) (by positivity)

private lemma intervalIntegral_neg_pi_pi_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F g : ℝ → E} (hF : Continuous F)
    (hg1 : IntervalIntegrable g volume (-Real.pi) 0) (hg2 : IntervalIntegrable g volume 0 Real.pi)
    (hd : ∀ θ : ℝ, Real.cos θ ≠ 1 → HasDerivAt F (g θ) θ) :
    ∫ θ in (-Real.pi)..Real.pi, g θ = F Real.pi - F (-Real.pi) := by
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (neg_nonpos.mpr Real.pi_pos.le)
    hF.continuousOn (fun θ hθ ↦ hd θ (cos_ne_one_of_mem_Ioo_two_pi_mul (-1)
      ⟨by push_cast; linarith [Real.pi_pos, hθ.1], by push_cast; linarith [hθ.2]⟩)) hg1
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le hF.continuousOn
    (fun θ hθ ↦ hd θ (cos_ne_one_of_mem_Ioo_two_pi_mul 0
      ⟨by push_cast; linarith [hθ.1], by push_cast; linarith [Real.pi_pos, hθ.2]⟩)) hg2
  rw [← intervalIntegral.integral_add_adjacent_intervals hg1 hg2, h1, h2]; abel

/-- Total mass of `Complex.szegoDensity` over $[-\pi, \pi]$ equals $1$. -/
theorem integral_szegoDensity : ∫ θ in (-Real.pi)..Real.pi, szegoDensity θ = 1 := by
  have hcont : Continuous (fun θ : ℝ ↦ (2 * Real.pi)⁻¹ * szegoPhase θ) :=
    continuous_const.mul (continuous_id.sub (continuous_szegoRadius.mul Real.continuous_sin))
  have hint : ∀ a b : ℝ, IntervalIntegrable szegoDensity volume a b := fun a b ↦ by
    simpa using intervalIntegrable_szegoDensity_smul (continuous_const (y := (1 : ℝ))) a b
  rw [intervalIntegral_neg_pi_pi_of_hasDerivAt hcont (hint (-Real.pi) 0) (hint 0 Real.pi)
    fun θ hθ ↦ ((hasDerivAt_szegoPhase hθ).const_mul (2 * Real.pi)⁻¹).congr_deriv
      (by field_simp [Real.pi_ne_zero])]
  simp only [szegoPhase_def, Real.sin_pi, Real.sin_neg, mul_zero, sub_zero, neg_zero]
  field_simp [Real.pi_ne_zero]; ring

private noncomputable def szegoParamMeasure : Measure ℝ :=
  (volume.restrict (Set.Ioc (-Real.pi) Real.pi)).withDensity
    (fun θ ↦ ENNReal.ofReal (szegoDensity θ))

private lemma isProbabilityMeasure_szegoParamMeasure : IsProbabilityMeasure szegoParamMeasure := by
  constructor; dsimp [szegoParamMeasure]
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : IntegrableOn szegoDensity (Set.Ioc (-Real.pi) Real.pi) volume := by
    rw [← Set.uIoc_of_le (neg_le_self Real.pi_pos.le), ← intervalIntegrable_iff]
    simpa using intervalIntegrable_szegoDensity_smul (continuous_const (y := (1 : ℝ)))
      (-Real.pi) Real.pi
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall szegoDensity_nonneg),
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_szegoDensity,
    ENNReal.ofReal_one]

/-- The **Szegő probability measure** $\mu_{\mathrm{Sz}}$ on $\mathbb{C}$. -/
noncomputable def szegoMeasure : ProbabilityMeasure ℂ :=
  ⟨szegoParamMeasure.map szegoParam, ⟨by
    rw [Measure.map_apply continuous_szegoParam.measurable MeasurableSet.univ]
    exact isProbabilityMeasure_szegoParamMeasure.measure_univ⟩⟩

/-- Underlying Borel measure of `Complex.szegoMeasure`. -/
theorem coe_szegoMeasure : (szegoMeasure : Measure ℂ) =
    ((volume.restrict (Set.Ioc (-Real.pi) Real.pi)).withDensity
      (fun θ ↦ ENNReal.ofReal (szegoDensity θ))).map szegoParam := by rfl

/-- `Complex.szegoMeasure` assigns measure zero to $\Gamma_{\mathrm{Sz}}^c$. -/
theorem szegoMeasure_compl_szegoCurve : (szegoMeasure : Measure ℂ) szegoCurveᶜ = 0 := by
  rw [coe_szegoMeasure, Measure.map_apply continuous_szegoParam.measurable
    isClosed_szegoCurve.isOpen_compl.measurableSet]
  have hemp : szegoParam ⁻¹' szegoCurveᶜ = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun θ hθ ↦ hθ (szegoParam_mem_szegoCurve θ)
  simp [hemp]

/-- The closed support of `Complex.szegoMeasure` is contained in $\Gamma_{\mathrm{Sz}}$. -/
theorem support_szegoMeasure_subset_szegoCurve :
    (szegoMeasure : Measure ℂ).support ⊆ szegoCurve := fun z hz ↦
  by_contra fun hnot ↦ ((Measure.mem_support_iff_forall z).mp hz szegoCurveᶜ
    (isClosed_szegoCurve.isOpen_compl.mem_nhds hnot)).ne' szegoMeasure_compl_szegoCurve

private lemma integral_szegoMeasure_of_continuousOn {f : ℂ → ℂ} (hf : ContinuousOn f szegoCurve) :
    ∫ z, f z ∂(szegoMeasure : Measure ℂ) =
      ∫ θ in (-Real.pi)..Real.pi, (szegoDensity θ : ℂ) * f (szegoParam θ) := by
  let g : ℂ → ℂ := szegoCurve.indicator f
  have hg_eq : ∫ z, g z ∂(szegoMeasure : Measure ℂ) = ∫ z, f z ∂(szegoMeasure : Measure ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [mem_ae_iff.mpr szegoMeasure_compl_szegoCurve] with z hz
    exact Set.indicator_of_mem hz f
  have hg_meas : AEStronglyMeasurable g (szegoMeasure : Measure ℂ) :=
    (aestronglyMeasurable_indicator_iff isClosed_szegoCurve.measurableSet).mpr
      (hf.aestronglyMeasurable isClosed_szegoCurve.measurableSet)
  rw [← hg_eq, coe_szegoMeasure, integral_map continuous_szegoParam.measurable.aemeasurable
    (coe_szegoMeasure ▸ hg_meas), integral_withDensity_eq_integral_toReal_smul
    measurable_szegoDensity.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
  rw [ENNReal.toReal_ofReal (szegoDensity_nonneg θ), Complex.real_smul]
  simp [g, Set.indicator_of_mem (szegoParam_mem_szegoCurve θ)]

/-- **Counterclockwise contour-integral representation** of `Complex.szegoMeasure`. -/
theorem integral_szegoMeasure_eq_contour {f : ℂ → ℂ} (hf : Continuous f) :
    ∫ z, f z ∂(szegoMeasure : Measure ℂ) = (2 * Real.pi * Complex.I)⁻¹ *
      ∫ θ in (-Real.pi)..Real.pi,
        f (szegoParam θ) * ((1 - szegoParam θ) / szegoParam θ) * deriv szegoParam θ := by
  rw [integral_szegoMeasure_of_continuousOn hf.continuousOn, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with θ hθ0 hθ_mem
  rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ_mem
  have hcos : Real.cos θ ≠ 1 := by
    rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hθ0) with hneg | hpos
    · exact cos_ne_one_of_mem_Ioo_two_pi_mul (-1)
        ⟨by push_cast; linarith [Real.pi_pos, hθ_mem.1], by push_cast; linarith [hneg]⟩
    · rcases hθ_mem.2.lt_or_eq with hlt | rfl
      · exact cos_ne_one_of_mem_Ioo_two_pi_mul 0
          ⟨by push_cast; linarith [hpos], by push_cast; linarith [Real.pi_pos, hlt]⟩
      · rw [Real.cos_pi]; norm_num
  rw [← contourFactor_mul_deriv_szegoParam hcos]; ring

private lemma integral_szegoMeasure_eq_antideriv {f : ℂ → ℂ} (hf : ContinuousOn f szegoCurve)
    {F : ℝ → ℂ} (hF : Continuous F) (hd : ∀ θ : ℝ, Real.cos θ ≠ 1 → HasDerivAt F
      (f (szegoParam θ) * ((1 - szegoParam θ) / szegoParam θ) * deriv szegoParam θ) θ) :
    ∫ z, f z ∂(szegoMeasure : Measure ℂ) =
      (2 * Real.pi * Complex.I)⁻¹ * (F Real.pi - F (-Real.pi)) := by
  rw [integral_szegoMeasure_of_continuousOn hf]
  have hf_cont : Continuous (fun θ : ℝ ↦ f (szegoParam θ)) :=
    hf.comp_continuous continuous_szegoParam szegoParam_mem_szegoCurve
  have hint : ∀ a b : ℝ, IntervalIntegrable
      (fun θ ↦ (szegoDensity θ : ℂ) * f (szegoParam θ)) volume a b := fun a b ↦ by
    simpa [Complex.real_smul] using intervalIntegrable_szegoDensity_smul hf_cont a b
  have hG : Continuous (fun θ : ℝ ↦ (2 * Real.pi * Complex.I)⁻¹ * F θ) := continuous_const.mul hF
  rw [intervalIntegral_neg_pi_pi_of_hasDerivAt hG (hint (-Real.pi) 0) (hint 0 Real.pi)
    fun θ hθ ↦ (((hd θ hθ).const_mul (2 * Real.pi * Complex.I)⁻¹).congr_deriv
      (by rw [← contourFactor_mul_deriv_szegoParam hθ]; ring))]; ring

private lemma szegoParam_ne_zero (θ : ℝ) : szegoParam θ ≠ 0 :=
  fun h ↦ zero_notMem_szegoCurve (h ▸ szegoParam_mem_szegoCurve θ)

private lemma hasDerivAt_log_szegoParam {θ : ℝ} (hθ : Real.cos θ ≠ 1) :
    HasDerivAt (fun t : ℝ ↦ (Real.log (szegoRadius t) : ℂ) + (t : ℂ) * Complex.I)
      (deriv szegoParam θ / szegoParam θ) θ := by
  have hρ_ne : (szegoRadius θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (szegoRadius_pos θ).ne'
  have h2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I θ :=
    ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).congr_deriv (by simp)
  exact (((hasDerivAt_szegoRadius hθ).log (szegoRadius_pos θ).ne').ofReal_comp.add h2).congr_deriv
    (by rw [(hasDerivAt_szegoParam hθ).deriv, szegoParam_def]
        push_cast; field_simp [hρ_ne, Complex.exp_ne_zero (θ * Complex.I)])

private lemma integral_zpow_szegoMeasure_eq_zero {n : ℤ} (hn0 : n ≠ 0) (hn1 : n + 1 ≠ 0) :
    ∫ z, z ^ n ∂(szegoMeasure : Measure ℂ) = 0 := by
  let F : ℝ → ℂ := fun θ ↦
    szegoParam θ ^ n / (n : ℂ) - szegoParam θ ^ (n + 1) / ((n + 1 : ℤ) : ℂ)
  have hcont_zpow : ∀ m : ℤ, Continuous (fun θ : ℝ ↦ szegoParam θ ^ m) := fun m ↦
    continuous_iff_continuousAt.mpr fun θ ↦
      continuous_szegoParam.continuousAt.zpow₀ m (Or.inl (szegoParam_ne_zero θ))
  have hF : Continuous F := ((hcont_zpow n).div_const _).sub ((hcont_zpow (n + 1)).div_const _)
  have hf : ContinuousOn (fun z : ℂ ↦ z ^ n) szegoCurve := fun z hz ↦
    (continuousAt_id.zpow₀ n (Or.inl fun h0 ↦ zero_notMem_szegoCurve (h0 ▸ hz))).continuousWithinAt
  rw [integral_szegoMeasure_eq_antideriv hf hF]
  · dsimp [F]; simp [szegoParam_neg_pi_eq_pi]
  · intro θ hθ; have hγ := hasDerivAt_szegoParam hθ; have hne := szegoParam_ne_zero θ
    have hcn0 : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn0
    have hcn1 : ((n + 1 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn1
    have hd1 : HasDerivAt (fun t ↦ szegoParam t ^ n / (n : ℂ))
        (szegoParam θ ^ (n - 1) * deriv szegoParam θ) θ :=
      (((hasDerivAt_zpow n (szegoParam θ) (Or.inl hne)).comp θ hγ).div_const (n : ℂ)).congr_deriv
        (by rw [hγ.deriv]; field_simp [hcn0])
    have hd2 : HasDerivAt (fun t ↦ szegoParam t ^ (n + 1) / ((n + 1 : ℤ) : ℂ))
        (szegoParam θ ^ n * deriv szegoParam θ) θ :=
      (((hasDerivAt_zpow (n + 1) (szegoParam θ) (Or.inl hne)).comp θ hγ).div_const
        ((n + 1 : ℤ) : ℂ)).congr_deriv (by rw [add_sub_cancel_right, hγ.deriv]; field_simp [hcn1])
    refine (hd1.sub hd2).congr_deriv ?_
    rw [zpow_sub_one₀ hne]; field_simp [hne]

/-- Vanishing of positive integer moments: $\int z^m \, d\mu_{\mathrm{Sz}}(z) = 0$ for $m \ge 1$. -/
theorem integral_pow_szegoMeasure {m : ℕ} (hm : 1 ≤ m) :
    ∫ z, z ^ m ∂(szegoMeasure : Measure ℂ) = 0 := by
  simpa only [zpow_natCast] using
    integral_zpow_szegoMeasure_eq_zero (n := (m : ℤ)) (by omega) (by omega)

/-- First negative moment: $\int z^{-1} \, d\mu_{\mathrm{Sz}}(z) = -1$. -/
theorem integral_inv_szegoMeasure : ∫ z, z⁻¹ ∂(szegoMeasure : Measure ℂ) = -1 := by
  let F : ℝ → ℂ := fun θ ↦
    -(szegoParam θ)⁻¹ - ((Real.log (szegoRadius θ) : ℂ) + (θ : ℂ) * Complex.I)
  have hF : Continuous F := (continuous_szegoParam.inv₀ szegoParam_ne_zero).neg.sub
    ((Complex.continuous_ofReal.comp (continuous_szegoRadius.log fun θ ↦
      (szegoRadius_pos θ).ne')).add (Complex.continuous_ofReal.mul continuous_const))
  have hinv_cont : ContinuousOn (fun z : ℂ ↦ z⁻¹) szegoCurve :=
    continuousOn_id.inv₀ fun z hz h0 ↦ zero_notMem_szegoCurve (h0 ▸ hz)
  rw [integral_szegoMeasure_eq_antideriv hinv_cont hF]
  · have hrad : szegoRadius (-Real.pi) = szegoRadius Real.pi := by
      have := szegoRadius_add_two_pi (-Real.pi); ring_nf at this ⊢; exact this.symm
    have hdiff : F Real.pi - F (-Real.pi) = -(2 * (Real.pi : ℂ) * Complex.I) := by
      dsimp [F]; rw [szegoParam_neg_pi_eq_pi, hrad]; push_cast; ring
    rw [hdiff]; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]
  · intro θ hθ; have hγ := hasDerivAt_szegoParam hθ; have hne := szegoParam_ne_zero θ
    have hd_inv :
        HasDerivAt (fun t ↦ -(szegoParam t)⁻¹) (deriv szegoParam θ / szegoParam θ ^ 2) θ :=
      (hγ.inv hne).neg.congr_deriv (by rw [hγ.deriv]; ring)
    exact (hd_inv.sub (hasDerivAt_log_szegoParam hθ)).congr_deriv (by field_simp [hne])

/-- Higher negative moments vanish: $\int z^{-k} \, d\mu_{\mathrm{Sz}}(z) = 0$ for $k \ge 2$. -/
theorem integral_zpow_neg_szegoMeasure {k : ℕ} (hk : 2 ≤ k) :
    ∫ z, z ^ (-(k : ℤ)) ∂(szegoMeasure : Measure ℂ) = 0 :=
  integral_zpow_szegoMeasure_eq_zero (by omega) (by omega)

/-- Logarithmic moment at the origin: $\int \log \|z\| \, d\mu_{\mathrm{Sz}}(z) = -1$. -/
theorem integral_log_norm_szegoMeasure : ∫ z, Real.log ‖z‖ ∂(szegoMeasure : Measure ℂ) = -1 := by
  have hcongr : ∫ z, Real.log ‖z‖ ∂(szegoMeasure : Measure ℂ) =
      ∫ z, (z.re - 1) ∂(szegoMeasure : Measure ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [mem_ae_iff.mpr szegoMeasure_compl_szegoCurve] with z hz
    exact log_norm_of_mem_szegoCurve hz
  have hint_id : Integrable (fun z : ℂ ↦ z) (szegoMeasure : Measure ℂ) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) measurable_id.aestronglyMeasurable ?_
    filter_upwards [mem_ae_iff.mpr szegoMeasure_compl_szegoCurve] with z hz; exact hz.2
  have hint_re : Integrable (fun z : ℂ ↦ z.re) (szegoMeasure : Measure ℂ) :=
    Complex.reCLM.integrable_comp hint_id
  rw [hcongr, integral_sub hint_re (integrable_const 1)]
  have hp1 := integral_pow_szegoMeasure (le_rfl : 1 ≤ 1); simp only [pow_one] at hp1
  have hre0 : ∫ z, z.re ∂(szegoMeasure : Measure ℂ) = 0 := by
    simpa [hp1] using Complex.reCLM.integral_comp_comm hint_id
  rw [hre0, integral_const]; simp

/-- Complex analyticity of $z \mapsto \int (z - w)^{-1} \, d\mu_{\mathrm{Sz}}(w)$ on
`Complex.szegoInterior`. -/
theorem analyticOnNhd_cauchy_szegoInterior :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ ∫ w, (z - w)⁻¹ ∂(szegoMeasure : Measure ℂ)) szegoInterior :=
  (funext fun z ↦ (MeasureTheory.complexCauchyTransform_eq_integral _ z).symm) ▸
    (MeasureTheory.analyticOnNhd_complexCauchyTransform _).mono fun _ hz hs ↦
      Set.disjoint_left.mp disjoint_szegoInterior_szegoCurve hz
        (support_szegoMeasure_subset_szegoCurve hs)

/-- Complex analyticity of $z \mapsto \int (z - w)^{-1} \, d\mu_{\mathrm{Sz}}(w)$ on
`Complex.szegoExterior`. -/
theorem analyticOnNhd_cauchy_szegoExterior :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ ∫ w, (z - w)⁻¹ ∂(szegoMeasure : Measure ℂ)) szegoExterior :=
  (funext fun z ↦ (MeasureTheory.complexCauchyTransform_eq_integral _ z).symm) ▸
    (MeasureTheory.analyticOnNhd_complexCauchyTransform _).mono fun _ hz hs ↦
      Set.disjoint_right.mp disjoint_szegoCurve_szegoExterior hz
        (support_szegoMeasure_subset_szegoCurve hs)

private lemma integral_inv_sub_eq_one_of_norm_lt {z : ℂ} (hz0 : z ≠ 0)
    (hz : ‖z‖ < Real.exp (-2)) : ∫ w, (z - w)⁻¹ ∂(szegoMeasure : Measure ℂ) = 1 := by
  have hslit : ∀ θ : ℝ, 1 - z / szegoParam θ ∈ Complex.slitPlane := fun θ ↦ Or.inl <| by
    have hlt : ‖z / szegoParam θ‖ < 1 := by
      rw [norm_div, norm_szegoParam]
      exact (div_lt_one (szegoRadius_pos θ)).mpr (hz.trans_le (szegoRadius_mem_Icc θ).1)
    have hre := Complex.abs_re_le_norm (z / szegoParam θ)
    rw [sub_re, one_re]; linarith [(le_abs_self _).trans hre]
  let F : ℝ → ℂ := fun θ ↦ ((Real.log (szegoRadius θ) : ℂ) + (θ : ℂ) * Complex.I) -
    ((1 - z) / z) * Complex.log (1 - z / szegoParam θ)
  have hlog_c : Continuous (fun θ : ℝ ↦ Complex.log (1 - z / szegoParam θ)) :=
    continuous_iff_continuousAt.mpr fun θ ↦
      ContinuousAt.comp (f := fun t : ℝ ↦ 1 - z / szegoParam t)
        (Complex.hasDerivAt_log (hslit θ)).continuousAt
        (continuousAt_const.sub (continuousAt_const.div continuous_szegoParam.continuousAt
          (szegoParam_ne_zero θ)))
  have hF : Continuous F :=
    ((Complex.continuous_ofReal.comp (continuous_szegoRadius.log fun θ ↦
      (szegoRadius_pos θ).ne')).add (Complex.continuous_ofReal.mul continuous_const)).sub
        (continuous_const.mul hlog_c)
  have hf : ContinuousOn (fun w : ℂ ↦ (z - w)⁻¹) szegoCurve :=
    (continuousOn_const.sub continuousOn_id).inv₀ fun w hw heq ↦ by
      dsimp at heq
      exact hz.not_ge ((sub_eq_zero.mp heq) ▸ exp_neg_two_le_norm_of_mem_szegoCurve hw)
  rw [integral_szegoMeasure_eq_antideriv hf hF]
  · have hrad : szegoRadius (-Real.pi) = szegoRadius Real.pi := by
      have := szegoRadius_add_two_pi (-Real.pi); ring_nf at this ⊢; exact this.symm
    have hdiff : F Real.pi - F (-Real.pi) = 2 * (Real.pi : ℂ) * Complex.I := by
      dsimp [F]; rw [szegoParam_neg_pi_eq_pi, hrad]; push_cast; ring
    rw [hdiff]; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]
  · intro θ hθ; have hγ := hasDerivAt_szegoParam hθ; have hne := szegoParam_ne_zero θ
    have hrat : HasDerivAt (fun t ↦ 1 - z / szegoParam t)
        (z * deriv szegoParam θ / szegoParam θ ^ 2) θ :=
      ((hasDerivAt_const θ (1 : ℂ)).sub ((hγ.inv hne).const_mul z)).congr_deriv
        (by rw [div_eq_mul_inv]; rw [hγ.deriv]; ring)
    have hd_clog : HasDerivAt (fun t ↦ ((1 - z) / z) * Complex.log (1 - z / szegoParam t))
        (((1 - z) / z) * ((1 - z / szegoParam θ)⁻¹ *
          (z * deriv szegoParam θ / szegoParam θ ^ 2))) θ :=
      ((Complex.hasDerivAt_log (hslit θ)).comp θ hrat).const_mul ((1 - z) / z)
    have hzw_ne : z - szegoParam θ ≠ 0 := fun heq ↦
      hz.not_ge ((sub_eq_zero.mp heq) ▸ exp_neg_two_le_norm_of_mem_szegoCurve
        (szegoParam_mem_szegoCurve θ))
    have hwz_ne : szegoParam θ - z ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hzw_ne))
    have h1z_eq : 1 - z / szegoParam θ = (szegoParam θ - z) / szegoParam θ := by field_simp [hne]
    exact ((hasDerivAt_log_szegoParam hθ).sub hd_clog).congr_deriv
      (by rw [h1z_eq]; field_simp [hne, hz0, hzw_ne, hwz_ne]; ring)

/-- On `Complex.szegoInterior`, the Cauchy transform of `Complex.szegoMeasure` equals $1$. -/
theorem integral_inv_sub_szegoMeasure_of_mem_szegoInterior {z : ℂ} (hz : z ∈ szegoInterior) :
    ∫ w, (z - w)⁻¹ ∂(szegoMeasure : Measure ℂ) = 1 := by
  let z₀ : ℂ := Real.exp (-3)
  have hz₀_pos : 0 < Real.exp (-3) := Real.exp_pos (-3)
  have hz₀_lt : Real.exp (-3) < Real.exp (-2) := Real.exp_lt_exp.mpr (by norm_num)
  have hz₀_mem : z₀ ∈ szegoInterior := by
    have hnorm : ‖z₀‖ = Real.exp (-3) := by
      dsimp [z₀]; rw [Complex.norm_real, Real.norm_of_nonneg hz₀_pos.le]
    refine ⟨hnorm.trans_le (Real.exp_le_one_iff.mpr (by norm_num)), ?_⟩
    rw [norm_mul, hnorm, Complex.norm_exp, sub_re, one_re, ofReal_re, ← Real.exp_add]
    exact Real.exp_lt_one_iff.mpr (by linarith [hz₀_pos])
  refine (analyticOnNhd_cauchy_szegoInterior.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const isPreconnected_szegoInterior hz₀_mem ?_) hz
  let δ := min (Real.exp (-3) / 2) ((Real.exp (-2) - Real.exp (-3)) / 2)
  have hδ : 0 < δ := lt_min (half_pos hz₀_pos) (half_pos (sub_pos.mpr hz₀_lt))
  filter_upwards [Metric.ball_mem_nhds z₀ hδ] with u hu
  rw [Metric.mem_ball, dist_eq_norm] at hu
  have h1 : ‖u - z₀‖ < Real.exp (-3) / 2 := hu.trans_le (min_le_left _ _)
  have h2 : ‖u - z₀‖ < (Real.exp (-2) - Real.exp (-3)) / 2 := hu.trans_le (min_le_right _ _)
  have hnz0 : ‖z₀‖ = Real.exp (-3) := by
    dsimp [z₀]; rw [Complex.norm_real, Real.norm_of_nonneg hz₀_pos.le]
  have hu0 : u ≠ 0 := norm_pos_iff.mp <| by
    have := norm_sub_norm_le z₀ u; rw [norm_sub_rev] at this; linarith
  exact integral_inv_sub_eq_one_of_norm_lt hu0
    (by have := norm_sub_norm_le u z₀; linarith)

/-- On `Complex.szegoExterior`, the Cauchy transform of `Complex.szegoMeasure` equals $z^{-1}$. -/
theorem integral_inv_sub_szegoMeasure_of_mem_szegoExterior {z : ℂ} (hz : z ∈ szegoExterior) :
    ∫ w, (z - w)⁻¹ ∂(szegoMeasure : Measure ℂ) = z⁻¹ := by
  have hinv_an : AnalyticOnNhd ℂ (fun u : ℂ ↦ u⁻¹) szegoExterior := fun u hu ↦
    analyticAt_id.inv fun (h0 : u = 0) ↦
      Set.disjoint_left.mp disjoint_szegoInterior_szegoExterior (h0 ▸ zero_mem_szegoInterior) hu
  refine (analyticOnNhd_cauchy_szegoExterior.eqOn_of_preconnected_of_eventuallyEq hinv_an
    isPreconnected_szegoExterior (Or.inl (by norm_num) : (2 : ℂ) ∈ szegoExterior) ?_) hz
  filter_upwards [continuous_norm.continuousAt.eventually
    (lt_mem_nhds (by norm_num : (1 : ℝ) < ‖(2 : ℂ)‖))] with u hu
  have hsupp : (szegoMeasure : Measure ℂ).support ⊆ Metric.closedBall 0 1 :=
    support_szegoMeasure_subset_szegoCurve.trans fun _ hw ↦
      Metric.mem_closedBall.mpr (by simpa using hw.2)
  have hsum := MeasureTheory.hasSum_complexCauchyTransform hsupp hu
  rw [MeasureTheory.complexCauchyTransform_eq_integral] at hsum; refine hsum.unique ?_
  convert hasSum_single (0 : ℕ) (f := fun k : ℕ ↦
      MeasureTheory.complexMoment (szegoMeasure : Measure ℂ) k / u ^ (k + 1)) ?_ using 1
  · rw [MeasureTheory.complexMoment_zero_right]; simp
  · intro k hk
    rw [MeasureTheory.complexMoment_def,
      integral_pow_szegoMeasure (Nat.one_le_iff_ne_zero.mpr hk), zero_div]

private noncomputable def logGradCLM (u : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ) u)

private lemma hasFDerivAt_log_norm_sub {z w : ℂ} (hzw : z ≠ w) :
    HasFDerivAt (fun x : ℂ ↦ Real.log ‖x - w‖) (logGradCLM (z - w)⁻¹) z := by
  set u₀ := z - w; have hu₀_ne : u₀ ≠ 0 := sub_ne_zero.mpr hzw
  have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
  have hlin : HasDerivAt (fun x : ℂ ↦ (x - w) / u₀) u₀⁻¹ z :=
    (((hasDerivAt_id' z).sub_const w).div_const u₀).congr_deriv (by simp)
  have hclog : HasDerivAt (fun x : ℂ ↦ Complex.log ((x - w) / u₀)) u₀⁻¹ z := by
    have hc : HasDerivAt (fun x ↦ Complex.log ((x - w) / u₀)) (((z - w) / u₀)⁻¹ * u₀⁻¹) z := by
      simpa [Function.comp_def] using
        (Complex.hasDerivAt_log (div_self hu₀_ne ▸ Or.inl zero_lt_one)).comp z hlin
    exact hc.congr_deriv (by rw [div_self hu₀_ne, inv_one, one_mul])
  have hfderiv : HasFDerivAt
      (fun x : ℂ ↦ (Complex.log ((x - w) / u₀)).re + Real.log ‖u₀‖) (logGradCLM u₀⁻¹) z :=
    ((Complex.reCLM.hasFDerivAt.comp z (hclog.hasFDerivAt.restrictScalars ℝ)).add
      (hasFDerivAt_const (Real.log ‖u₀‖) z)).congr_fderiv (by ext v; simp [logGradCLM, mul_comm])
  refine hfderiv.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds z hu₀_pos] with x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hrat_pos : 0 < ‖(x - w) / u₀‖ := by
    have h1 : ‖(x - w) / u₀ - 1‖ < 1 := by
      rw [show (x - w) / u₀ - 1 = (x - z) / u₀ by dsimp [u₀]; field_simp [hu₀_ne]; ring, norm_div]
      exact (div_lt_one hu₀_pos).mpr hx
    have := norm_sub_norm_le (1 : ℂ) ((x - w) / u₀); rw [norm_one, norm_sub_rev] at this; linarith
  rw [show ‖x - w‖ = ‖(x - w) / u₀‖ * ‖u₀‖ by rw [norm_div, div_mul_cancel₀ _ hu₀_pos.ne'],
    Real.log_mul hrat_pos.ne' hu₀_pos.ne', Complex.log_re]

private lemma norm_logGradCLM_le (u : ℂ) : ‖logGradCLM u‖ ≤ ‖u‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun v ↦ by
    simp only [logGradCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
      Complex.reCLM_apply, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm (u * v)).trans_eq (norm_mul u v)

private lemma hasFDerivAt_integral_log_norm_sub {z₀ : ℂ} (hz₀ : z₀ ∉ szegoCurve) :
    HasFDerivAt (fun z : ℂ ↦ ∫ w, Real.log ‖z - w‖ ∂(szegoMeasure : Measure ℂ))
      (logGradCLM (∫ w, (z₀ - w)⁻¹ ∂(szegoMeasure : Measure ℂ))) z₀ := by
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isClosed_szegoCurve.isOpen_compl z₀ hz₀
  set δ := r / 2; have hδ_pos : 0 < δ := half_pos hr_pos
  have hdist : ∀ z ∈ Metric.ball z₀ δ, ∀ w ∈ szegoCurve, δ ≤ ‖z - w‖ := fun z hz w hw ↦ by
    have hzw0 : r ≤ ‖z₀ - w‖ := by
      by_contra! hlt; exact hball (by rwa [Metric.mem_ball, dist_comm, dist_eq_norm]) hw
    rw [Metric.mem_ball, dist_eq_norm] at hz; have htri := norm_sub_norm_le (z₀ - w) (z₀ - z)
    rw [show (z₀ - w) - (z₀ - z) = z - w by abel, norm_sub_rev z₀ z] at htri
    dsimp [δ] at hz ⊢; linarith
  have hint_log : Integrable (fun w : ℂ ↦ Real.log ‖z₀ - w‖) (szegoMeasure : Measure ℂ) := by
    refine Integrable.mono' (integrable_const (max |Real.log δ| |Real.log (‖z₀‖ + 2)|))
      (by fun_prop : Measurable fun w : ℂ ↦ Real.log ‖z₀ - w‖).aestronglyMeasurable ?_
    filter_upwards [mem_ae_iff.mpr szegoMeasure_compl_szegoCurve] with w hw
    have hlo : δ ≤ ‖z₀ - w‖ := hdist z₀ (Metric.mem_ball_self hδ_pos) w hw
    have hl1 := Real.log_le_log hδ_pos hlo
    have hl2 := Real.log_le_log (hδ_pos.trans_le hlo)
      ((norm_sub_le z₀ w).trans (by linarith [hw.2] : ‖z₀‖ + ‖w‖ ≤ ‖z₀‖ + 2))
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le (Real.log δ), le_max_left |Real.log δ| |Real.log (‖z₀‖ + 2)|],
      by linarith [le_abs_self (Real.log (‖z₀‖ + 2)),
        le_max_right |Real.log δ| |Real.log (‖z₀‖ + 2)|]⟩
  have hmeas_grad : Measurable (fun w : ℂ ↦ logGradCLM (z₀ - w)⁻¹) :=
    ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.reCLM).comp
      (ContinuousLinearMap.mul ℝ ℂ)).continuous.measurable.comp
        ((measurable_const.sub measurable_id).inv)
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun z w ↦ Real.log ‖z - w‖)
    (F' := fun z w ↦ logGradCLM (z - w)⁻¹) (bound := fun _ ↦ δ⁻¹) (Metric.ball_mem_nhds z₀ hδ_pos)
    (Eventually.of_forall fun z ↦
      (by fun_prop : Measurable fun w : ℂ ↦ Real.log ‖z - w‖).aestronglyMeasurable)
    hint_log hmeas_grad.aestronglyMeasurable
    (by filter_upwards [mem_ae_iff.mpr szegoMeasure_compl_szegoCurve] with w hw z hz
        exact (norm_logGradCLM_le _).trans
          (by rw [norm_inv]; exact inv_anti₀ hδ_pos (hdist z hz w hw)))
    (integrable_const δ⁻¹)
    (by filter_upwards [mem_ae_iff.mpr szegoMeasure_compl_szegoCurve] with w hw z hz
        exact hasFDerivAt_log_norm_sub
          (sub_ne_zero.mp (norm_pos_iff.mp (hδ_pos.trans_le (hdist z hz w hw)))))).congr_fderiv ?_
  have hint_ker : Integrable (fun w : ℂ ↦ (z₀ - w)⁻¹) (szegoMeasure : Measure ℂ) :=
    MeasureTheory.integrable_inv_sub_of_notMem_support
      fun hs ↦ hz₀ (support_szegoMeasure_subset_szegoCurve hs)
  have hint_clm : Integrable (fun w : ℂ ↦ logGradCLM (z₀ - w)⁻¹) (szegoMeasure : Measure ℂ) := by
    refine Integrable.mono' (integrable_const δ⁻¹) hmeas_grad.aestronglyMeasurable ?_
    filter_upwards [mem_ae_iff.mpr szegoMeasure_compl_szegoCurve] with w hw
    exact (norm_logGradCLM_le _).trans
      (by rw [norm_inv]; exact inv_anti₀ hδ_pos (hdist z₀ (Metric.mem_ball_self hδ_pos) w hw))
  ext v; have heval := (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hint_clm
  simp only [ContinuousLinearMap.apply_apply] at heval; rw [← heval]
  simp only [logGradCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
  rw [Complex.reCLM.integral_comp_comm (hint_ker.mul_const v), integral_mul_const]

/-- **Interior logarithmic potential of `Complex.szegoMeasure`**: for $z \in D_{\mathrm{Sz}}$,
$\int \log \|z - w\| \, d\mu_{\mathrm{Sz}}(w) = \mathrm{Re}\, z - 1$. -/
theorem integral_log_norm_sub_szegoMeasure_of_mem_szegoInterior {z : ℂ} (hz : z ∈ szegoInterior) :
    ∫ w, Real.log ‖z - w‖ ∂(szegoMeasure : Measure ℂ) = z.re - 1 := by
  let g : ℂ → ℝ := fun u ↦ (∫ w, Real.log ‖u - w‖ ∂(szegoMeasure : Measure ℂ)) - (u.re - 1)
  have hg_fderiv : ∀ u ∈ szegoInterior, HasFDerivAt g 0 u := fun u hu ↦ by
    have h1 := hasFDerivAt_integral_log_norm_sub
      (Set.disjoint_left.mp disjoint_szegoInterior_szegoCurve hu)
    rw [integral_inv_sub_szegoMeasure_of_mem_szegoInterior hu] at h1
    have h2 : HasFDerivAt (fun x : ℂ ↦ x.re - 1) Complex.reCLM u :=
      (Complex.reCLM.hasFDerivAt.sub (hasFDerivAt_const (1 : ℝ) u)).congr_fderiv (by simp)
    exact (h1.sub h2).congr_fderiv (by ext v; simp [logGradCLM])
  have hconst := isOpen_szegoInterior.is_const_of_fderiv_eq_zero isPreconnected_szegoInterior
    (fun u hu ↦ (hg_fderiv u hu).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ (hg_fderiv u hu).fderiv) hz zero_mem_szegoInterior
  have hg0 : g 0 = 0 := by dsimp [g]; simp [integral_log_norm_szegoMeasure]
  linarith [show g z = g 0 from hconst]

/-- **Exterior logarithmic potential of `Complex.szegoMeasure`**:
for $z \in \Omega_{\mathrm{Sz}}$, $\int \log \|z - w\| \, d\mu_{\mathrm{Sz}}(w) = \log \|z\|$. -/
theorem integral_log_norm_sub_szegoMeasure_of_mem_szegoExterior {z : ℂ} (hz : z ∈ szegoExterior) :
    ∫ w, Real.log ‖z - w‖ ∂(szegoMeasure : Measure ℂ) = Real.log ‖z‖ := by
  let g : ℂ → ℝ := fun u ↦ (∫ w, Real.log ‖u - w‖ ∂(szegoMeasure : Measure ℂ)) - Real.log ‖u‖
  have hg_fderiv : ∀ u ∈ szegoExterior, HasFDerivAt g 0 u := fun u hu ↦ by
    have hu0 : u ≠ 0 := fun h0 ↦
      Set.disjoint_left.mp disjoint_szegoInterior_szegoExterior (h0 ▸ zero_mem_szegoInterior) hu
    have h1 := hasFDerivAt_integral_log_norm_sub
      (Set.disjoint_right.mp disjoint_szegoCurve_szegoExterior hu)
    rw [integral_inv_sub_szegoMeasure_of_mem_szegoExterior hu] at h1
    exact (h1.sub (by simpa using hasFDerivAt_log_norm_sub (w := 0) hu0)).congr_fderiv (sub_self _)
  have hg_bound : ∀ R : ℝ, 2 < R → |g z| ≤ (R - 1)⁻¹ := fun R hR ↦ by
    have hR_pos : 0 < R := by linarith
    have hR1_pos : 0 < R - 1 := by linarith
    have hg_eq : g z = g (R : ℂ) :=
      isOpen_szegoExterior.is_const_of_fderiv_eq_zero isPreconnected_szegoExterior
        (fun u hu ↦ (hg_fderiv u hu).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ (hg_fderiv u hu).fderiv) hz
        (Or.inl (by rw [Complex.norm_real, Real.norm_of_nonneg hR_pos.le]; linarith))
    have hae : ∀ᵐ w ∂(szegoMeasure : Measure ℂ),
        ‖Real.log ‖(R : ℂ) - w‖ - Real.log R‖ ≤ (R - 1)⁻¹ := by
      filter_upwards [mem_ae_iff.mpr szegoMeasure_compl_szegoCurve] with w hw
      have h1 := norm_sub_norm_le (R : ℂ) w; have h2 := norm_sub_le (R : ℂ) w
      rw [Complex.norm_real, Real.norm_of_nonneg hR_pos.le] at h1 h2
      have hlo : R - 1 ≤ ‖(R : ℂ) - w‖ := by linarith [hw.2]
      have hhi : ‖(R : ℂ) - w‖ ≤ R + 1 := by linarith [hw.2]
      have hzw_pos : 0 < ‖(R : ℂ) - w‖ := hR1_pos.trans_le hlo
      rw [Real.norm_eq_abs, abs_le]
      have hup : Real.log ‖(R : ℂ) - w‖ - Real.log R ≤ (R - 1)⁻¹ := by
        rw [← Real.log_div hzw_pos.ne' hR_pos.ne']
        calc Real.log (‖(R : ℂ) - w‖ / R)
            ≤ ‖(R : ℂ) - w‖ / R - 1 := Real.log_le_sub_one_of_pos (div_pos hzw_pos hR_pos)
          _ ≤ R⁻¹ := by
              rw [sub_le_iff_le_add, div_le_iff₀ hR_pos]; field_simp [hR_pos.ne']; linarith
          _ ≤ (R - 1)⁻¹ := inv_anti₀ hR1_pos (by linarith)
      have hdn : -(R - 1)⁻¹ ≤ Real.log ‖(R : ℂ) - w‖ - Real.log R := by
        have : Real.log R - Real.log ‖(R : ℂ) - w‖ ≤ (R - 1)⁻¹ := by
          rw [← Real.log_div hR_pos.ne' hzw_pos.ne']
          calc Real.log (R / ‖(R : ℂ) - w‖)
              ≤ R / ‖(R : ℂ) - w‖ - 1 := Real.log_le_sub_one_of_pos (div_pos hR_pos hzw_pos)
            _ ≤ R / (R - 1) - 1 :=
                sub_le_sub_right (div_le_div_of_nonneg_left hR_pos.le hR1_pos hlo) 1
            _ = (R - 1)⁻¹ := by field_simp [hR1_pos.ne']; ring
        linarith
      exact ⟨hdn, hup⟩
    have hmeas_d : Measurable (fun w : ℂ ↦ Real.log ‖(R : ℂ) - w‖ - Real.log R) := by fun_prop
    have hint_diff : Integrable (fun w : ℂ ↦ Real.log ‖(R : ℂ) - w‖ - Real.log R)
        (szegoMeasure : Measure ℂ) :=
      Integrable.mono' (integrable_const (R - 1)⁻¹) hmeas_d.aestronglyMeasurable hae
    have hint_log : Integrable (fun w : ℂ ↦ Real.log ‖(R : ℂ) - w‖) (szegoMeasure : Measure ℂ) :=
      (hint_diff.add (integrable_const (Real.log R))).congr
        (Eventually.of_forall fun _ ↦ sub_add_cancel _ _)
    rw [hg_eq]; dsimp [g]; rw [Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
      show (∫ w, Real.log ‖(R : ℂ) - w‖ ∂(szegoMeasure : Measure ℂ)) - Real.log R =
        ∫ w, (Real.log ‖(R : ℂ) - w‖ - Real.log R) ∂(szegoMeasure : Measure ℂ) by
          rw [integral_sub hint_log (integrable_const _), integral_const]; simp,
      ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae hint_diff.norm (integrable_const _) hae).trans (by simp))
  have hgz0 : g z = 0 := by
    by_contra hne; have hpos : 0 < |g z| := abs_pos.mpr hne
    have hq : 0 < 2 / |g z| := div_pos zero_lt_two hpos
    have hb := hg_bound (2 + 2 / |g z|) (by linarith)
    have hlt : (2 + 2 / |g z| - 1)⁻¹ < |g z| :=
      (inv_lt_comm₀ (by linarith) hpos).mpr (by field_simp [hpos.ne']; linarith)
    linarith
  dsimp [g] at hgz0; linarith

/-- Concrete evaluations on `Complex.szegoCurve`, `Complex.szegoInterior`, and
`Complex.szegoExterior` for the Cauchy and logarithmic potentials of `Complex.szegoMeasure`. -/
theorem szegoMeasure_potential_at_zero_and_two :
    (1 : ℂ) ∈ szegoCurve ∧ (0 : ℂ) ∈ szegoInterior ∧
      (2 : ℂ) ∈ szegoExterior ∧ (-1 : ℂ) ∈ szegoExterior ∧
      ∫ w, ((0 : ℂ) - w)⁻¹ ∂(szegoMeasure : Measure ℂ) = 1 ∧
      ∫ w, ((2 : ℂ) - w)⁻¹ ∂(szegoMeasure : Measure ℂ) = (2 : ℂ)⁻¹ ∧
      ∫ w, Real.log ‖(2 : ℂ) - w‖ ∂(szegoMeasure : Measure ℂ) = Real.log 2 := by
  have h2 : (2 : ℂ) ∈ szegoExterior := Or.inl (by norm_num)
  have hm1 : (-1 : ℂ) ∈ szegoExterior := Or.inr <| by
    rw [norm_mul, norm_neg, norm_one, one_mul, Complex.norm_exp,
      show ((1 : ℂ) - (-1 : ℂ)).re = 2 by norm_num]
    exact Real.one_lt_exp_iff.mpr zero_lt_two
  exact ⟨one_mem_szegoCurve, zero_mem_szegoInterior, h2, hm1,
    integral_inv_sub_szegoMeasure_of_mem_szegoInterior zero_mem_szegoInterior,
    integral_inv_sub_szegoMeasure_of_mem_szegoExterior h2,
    by simpa using integral_log_norm_sub_szegoMeasure_of_mem_szegoExterior h2⟩

end Complex
