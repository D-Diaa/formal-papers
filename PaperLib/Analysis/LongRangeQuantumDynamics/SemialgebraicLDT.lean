module

public import PaperLib.Analysis.LongRangeQuantumDynamics.Basic
public import PaperLib.Geometry.RealAlgebraic.SemialgebraicCovering
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Complex.Liouville
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Analysis.Analytic.Complexification.Neighborhood
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Real-Analytic Periodic Functions, Complexified LDT, and Semialgebraic Bad-Set Reduction

Theory (under standard Lean axioms) bridging real-analytic $\mathbb{Z}^b$-periodic potentials on
$\mathbb{R}^b$, dynamically-defined complexified large deviation theorems (LDT), and
degree-bounded closed semialgebraic bad-set reductions on $[0, 1]^b$.

## Main declarations

- `IsRealAnalyticPeriodic`, `isRealAnalyticPeriodic_def`, `isRealAnalyticPeriodic_iff`,
  `IsRealAnalyticPeriodic.analyticOnNhd`, `IsRealAnalyticPeriodic.periodic`,
  `IsRealAnalyticPeriodic.continuous`, `IsRealAnalyticPeriodic.contDiff`,
  `IsRealAnalyticPeriodic.bddAbove_abs`, `IsRealAnalyticPeriodic.exists_forall_abs_le`,
  `isRealAnalyticPeriodic_const`, `IsRealAnalyticPeriodic.add`, `IsRealAnalyticPeriodic.smul`,
  `isRealAnalyticPeriodic_cos_two_pi`, `not_isRealAnalyticPeriodic_proj`,
  `IsRealAnalyticPeriodic.exists_holomorphic_strip_extension`,
  `IsRealAnalyticPeriodic.exists_mvPolynomial_approx_on_box`,
  `IsRealAnalyticPeriodic.exists_orbit_mvPolynomial_approx_of_poly`.
- `HasComplexLDT`, `hasComplexLDT_def`, `hasComplexLDT_iff`,
  `hasComplexLDT_zero_const_two`, `not_hasComplexLDT_zero_zero`.
- `norm_greenEntry_sub_le_norm_greenOp_sub`, `not_bad_approx_of_stronglyGood_of_params`,
  `stronglyGood_of_not_bad_approx_of_params`, `exists_semialgebraic_badSet_of_hasComplexLDT`.
-/

public section
noncomputable section

open Filter Set Topology MeasureTheory Metric
open scoped ENNReal ContDiff

namespace Dynamics

/-! ### 1. Real-Analytic Periodic Functions on `ℝ^b` -/

/-- A real-valued function `v : (Fin b → ℝ) → ℝ` is real-analytic and `ℤ^b`-periodic. -/
def IsRealAnalyticPeriodic (b : ℕ) (v : (Fin b → ℝ) → ℝ) : Prop :=
  AnalyticOnNhd ℝ v Set.univ ∧
    ∀ (x : Fin b → ℝ) (k : Fin b → ℤ), v (fun i ↦ x i + (k i : ℝ)) = v x

lemma isRealAnalyticPeriodic_def (b : ℕ) (v : (Fin b → ℝ) → ℝ) :
    IsRealAnalyticPeriodic b v = (AnalyticOnNhd ℝ v Set.univ ∧
      ∀ (x : Fin b → ℝ) (k : Fin b → ℤ), v (fun i ↦ x i + (k i : ℝ)) = v x) := by rfl

@[simp, grind =]
lemma isRealAnalyticPeriodic_iff {b : ℕ} {v : (Fin b → ℝ) → ℝ} :
    IsRealAnalyticPeriodic b v ↔ AnalyticOnNhd ℝ v Set.univ ∧
      ∀ (x : Fin b → ℝ) (k : Fin b → ℤ), v (fun i ↦ x i + (k i : ℝ)) = v x := by rfl

theorem IsRealAnalyticPeriodic.analyticOnNhd {b : ℕ} {v : (Fin b → ℝ) → ℝ}
    (hv : IsRealAnalyticPeriodic b v) : AnalyticOnNhd ℝ v Set.univ := hv.1

theorem IsRealAnalyticPeriodic.periodic {b : ℕ} {v : (Fin b → ℝ) → ℝ}
    (hv : IsRealAnalyticPeriodic b v) (x : Fin b → ℝ) (k : Fin b → ℤ) :
    v (fun i ↦ x i + (k i : ℝ)) = v x := hv.2 x k

/-- Every real-analytic `ℤ^b`-periodic function is continuous. -/
theorem IsRealAnalyticPeriodic.continuous {b : ℕ} {v : (Fin b → ℝ) → ℝ}
    (hv : IsRealAnalyticPeriodic b v) : Continuous v := continuousOn_univ.1 hv.1.continuousOn

/-- Every real-analytic `ℤ^b`-periodic function is smooth (`C^∞`). -/
theorem IsRealAnalyticPeriodic.contDiff {b : ℕ} {v : (Fin b → ℝ) → ℝ}
    (hv : IsRealAnalyticPeriodic b v) : ContDiff ℝ ∞ v :=
  contDiffOn_univ.1 (hv.1.contDiffOn uniqueDiffOn_univ)

/-- Every real-analytic `ℤ^b`-periodic function is globally bounded in absolute value. -/
theorem IsRealAnalyticPeriodic.bddAbove_abs {b : ℕ} {v : (Fin b → ℝ) → ℝ}
    (hv : IsRealAnalyticPeriodic b v) : BddAbove (Set.range fun x ↦ |v x|) := by
  obtain ⟨M, hM⟩ := ((isCompact_univ_pi fun _ : Fin b ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).image
    (continuous_abs.comp hv.continuous)).bddAbove
  refine ⟨M, ?_⟩; rintro _ ⟨x, rfl⟩
  have hyK : (fun i ↦ x i + ((-⌊x i⌋ : ℤ) : ℝ)) ∈
      Set.univ.pi (fun _ : Fin b ↦ Set.Icc (0 : ℝ) 1) := fun i _ ↦ by
    simp only [Int.cast_neg, ← sub_eq_add_neg, Set.mem_Icc]
    exact ⟨sub_nonneg.2 (Int.floor_le _), (sub_lt_iff_lt_add'.2 (Int.lt_floor_add_one _)).le⟩
  dsimp only; rw [← hv.2 x (fun i ↦ -⌊x i⌋)]; exact hM ⟨_, hyK, rfl⟩

/-- Every real-analytic `ℤ^b`-periodic function admits a uniform nonnegative bound `M`. -/
theorem IsRealAnalyticPeriodic.exists_forall_abs_le {b : ℕ} {v : (Fin b → ℝ) → ℝ}
    (hv : IsRealAnalyticPeriodic b v) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |v x| ≤ M :=
  let ⟨M, hM⟩ := hv.bddAbove_abs
  ⟨max M 0, le_max_right _ _, fun x ↦ (hM ⟨x, rfl⟩).trans (le_max_left _ _)⟩

/-- Constant functions are real-analytic and `ℤ^b`-periodic. -/
theorem isRealAnalyticPeriodic_const (b : ℕ) (c : ℝ) : IsRealAnalyticPeriodic b (fun _ ↦ c) :=
  ⟨analyticOnNhd_const, fun _ _ ↦ rfl⟩

/-- Sum of two real-analytic `ℤ^b`-periodic functions is real-analytic and `ℤ^b`-periodic. -/
theorem IsRealAnalyticPeriodic.add {b : ℕ} {v₁ v₂ : (Fin b → ℝ) → ℝ}
    (hv₁ : IsRealAnalyticPeriodic b v₁) (hv₂ : IsRealAnalyticPeriodic b v₂) :
    IsRealAnalyticPeriodic b (v₁ + v₂) :=
  ⟨hv₁.1.add hv₂.1, fun x k ↦ by simp only [Pi.add_apply, hv₁.2 x k, hv₂.2 x k]⟩

/-- Scalar multiple of a real-analytic `ℤ^b`-periodic function is real-analytic and `ℤ^b`-periodic.
-/
theorem IsRealAnalyticPeriodic.smul {b : ℕ} {v : (Fin b → ℝ) → ℝ}
    (hv : IsRealAnalyticPeriodic b v) (c : ℝ) : IsRealAnalyticPeriodic b (c • v) :=
  ⟨analyticOnNhd_const.mul hv.1, fun x k ↦ by simp only [Pi.smul_apply, smul_eq_mul, hv.2 x k]⟩

/-- Positive `[Nontrivial]` witness: `x ↦ cos (2 * π * x 0)` is real-analytic and `ℤ^b`-periodic. -/
theorem isRealAnalyticPeriodic_cos_two_pi {b : ℕ} [NeZero b] :
    IsRealAnalyticPeriodic b (fun x ↦ Real.cos (2 * Real.pi * x ⟨0, NeZero.pos b⟩)) := by
  refine ⟨fun x _ ↦ Real.analyticAt_cos.comp (analyticAt_const.mul
    ((ContinuousLinearMap.proj (R := ℝ) ⟨0, NeZero.pos b⟩).analyticAt x)), fun x k ↦ ?_⟩
  dsimp only; rw [show 2 * Real.pi * (x ⟨0, NeZero.pos b⟩ + (k ⟨0, NeZero.pos b⟩ : ℝ)) =
    2 * Real.pi * x ⟨0, NeZero.pos b⟩ + (k ⟨0, NeZero.pos b⟩ : ℤ) * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi]

/-- Negative `[Nontrivial]` witness: `x ↦ x 0` is not `ℤ^b`-periodic for any `b ≥ 1`. -/
theorem not_isRealAnalyticPeriodic_proj {b : ℕ} [NeZero b] :
    ¬ IsRealAnalyticPeriodic b (fun x ↦ x ⟨0, NeZero.pos b⟩) := fun hv ↦ by
  have h := hv.2 (fun _ ↦ 0) (fun _ ↦ 1); norm_num at h

/-! ### 2. Complex Strip Extension and Uniform Multivariate Polynomial Approximation -/

private lemma complexification_shift_eq {b : ℕ} {v : (Fin b → ℝ) → ℝ}
    (hv : IsRealAnalyticPeriodic b v) {W : Set (Fin b → ℂ)} {F : (Fin b → ℂ) → ℂ} {ρ : ℝ}
    (hρpos : 0 < ρ) (hFana : AnalyticOnNhd ℂ F W)
    (hFreal : ∀ x : Fin b → ℝ, F (fun i ↦ (x i : ℂ)) = (v x : ℂ))
    (hB_sub : Set.univ.pi (fun _ : Fin b ↦
      {z : ℂ | z.re ∈ Set.Icc (-1 : ℝ) 2 ∧ z.im ∈ Set.Icc (-ρ) ρ}) ⊆ W)
    (e : Fin b → ℤ) (he : ∀ i, |e i| ≤ 1) (u : Fin b → ℂ)
    (hu : ∀ i, (u i).re ∈ Set.Ioo (-1 : ℝ) 2 ∧
      (u i).re + (e i : ℝ) ∈ Set.Ioo (-1 : ℝ) 2 ∧ |(u i).im| < ρ) :
    F (fun i ↦ u i + (e i : ℂ)) = F u := by
  let D : Set (Fin b → ℂ) := Set.univ.pi fun i ↦
    {z : ℂ | z.re ∈ Set.Ioo (-1 : ℝ) 2 ∧
      z.re ∈ Set.Ioo (-1 - (e i : ℝ)) (2 - (e i : ℝ)) ∧ |z.im| < ρ}
  have hIm_conv : Convex ℝ {z : ℂ | |z.im| < ρ} := by
    rw [show {z : ℂ | |z.im| < ρ} = Complex.imCLM.toLinearMap ⁻¹' Set.Ioo (-ρ) ρ by
      ext z; simp [abs_lt]]
    exact (convex_Ioo (-ρ) ρ).linear_preimage Complex.imCLM.toLinearMap
  have hD_conv : Convex ℝ D := convex_pi fun i _ ↦
    ((convex_Ioo (-1 : ℝ) 2).linear_preimage Complex.reCLM.toLinearMap).inter
      (((convex_Ioo (-1 - (e i : ℝ)) (2 - (e i : ℝ))).linear_preimage
        Complex.reCLM.toLinearMap).inter hIm_conv)
  let c : Fin b → ℂ := fun _ ↦ Complex.ofReal (1 / 2)
  have hcD : c ∈ D := fun i _ ↦ by
    have h1 : (-1 : ℝ) ≤ (e i : ℝ) := by exact_mod_cast (abs_le.1 (he i)).1
    have h2 : (e i : ℝ) ≤ 1 := by exact_mod_cast (abs_le.1 (he i)).2
    simpa [c] using ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩, hρpos⟩
  have hF1 : AnalyticOnNhd ℂ (fun w : Fin b → ℂ ↦ F (fun i ↦ w i + (e i : ℂ))) D := fun w hw ↦
    (hFana _ (hB_sub fun i _ ↦ by
      rcases hw i trivial with ⟨-, ⟨h2a, h2b⟩, h3⟩
      refine ⟨?_, by simp only [Complex.add_im, Complex.intCast_im, add_zero]; exact abs_le.1 h3.le⟩
      simp only [Complex.add_re, Complex.intCast_re, Set.mem_Icc]; exact ⟨by linarith, by linarith⟩
    )).comp (analyticAt_id.add analyticAt_const)
  have hF2 : AnalyticOnNhd ℂ F D := hFana.mono fun w hw ↦ hB_sub fun i _ ↦ by
    rcases hw i trivial with ⟨h1, -, h3⟩; exact ⟨⟨h1.1.le, h1.2.le⟩, abs_le.1 h3.le⟩
  have hEv : (fun w : Fin b → ℂ ↦ F (fun i ↦ w i + (e i : ℂ))) =ᶠ[𝓝 c] F :=
    (hF1 c hcD).eventuallyEq_of_eventually_real (hF2 c hcD) <| Eventually.of_forall fun y ↦ by
      rw [show (fun i ↦ ((y i : ℂ) + (e i : ℂ))) = fun i ↦ ((y i + (e i : ℝ) : ℝ) : ℂ) by
        ext i; push_cast; rfl, hFreal, hFreal, hv.2 y e]
  exact hF1.eqOn_of_preconnected_of_eventuallyEq hF2 hD_conv.isPreconnected hcD hEv fun i _ ↦ by
    rcases hu i with ⟨h1, ⟨h2a, h2b⟩, h3⟩; exact ⟨h1, ⟨by linarith, by linarith⟩, h3⟩

/-- **Complex Strip Extension Lemma**: every real-analytic `ℤ^b`-periodic function `v` extends to
a bounded, `ℤ^b`-periodic holomorphic function `V` on `{w | ∀ i, |(w i).im| < ρ}` (`ρ > 0`). -/
theorem IsRealAnalyticPeriodic.exists_holomorphic_strip_extension {b : ℕ} {v : (Fin b → ℝ) → ℝ}
    (hv : IsRealAnalyticPeriodic b v) :
    ∃ (ρ M : ℝ) (V : (Fin b → ℂ) → ℂ),
      0 < ρ ∧ 0 ≤ M ∧ DifferentiableOn ℂ V {w : Fin b → ℂ | ∀ i, |(w i).im| < ρ} ∧
      (∀ w : Fin b → ℂ, (∀ i, |(w i).im| < ρ) → ‖V w‖ ≤ M) ∧
      (∀ x : Fin b → ℝ, V (fun i ↦ (x i : ℂ)) = (v x : ℂ)) ∧
      (∀ (w : Fin b → ℂ) (k : Fin b → ℤ),
        (∀ i, |(w i).im| < ρ) → V (fun i ↦ w i + (k i : ℂ)) = V w) := by
  obtain ⟨W, hWopen, hWreal, -, F, hFana, hFreal, -⟩ := hv.1.exists_complexification isOpen_univ
  obtain ⟨δ, hδpos, hthick⟩ := ((isCompact_univ_pi fun _ : Fin b ↦ isCompact_Icc (a := (-1 : ℝ))
    (b := 2)).image (continuous_pi fun i ↦ Complex.continuous_ofReal.comp
      (continuous_apply i))).exists_thickening_subset_open hWopen
    (by rintro _ ⟨x, -, rfl⟩; exact (hWreal x).2 trivial)
  let ρ : ℝ := δ / 2; have hρpos : 0 < ρ := half_pos hδpos
  let B : Set (Fin b → ℂ) := Set.univ.pi fun _ ↦
    {z : ℂ | z.re ∈ Set.Icc (-1 : ℝ) 2 ∧ z.im ∈ Set.Icc (-ρ) ρ}
  have hB_sub_W : B ⊆ W := fun w hw ↦ hthick <| Metric.mem_thickening_iff.2
    ⟨fun i ↦ ((w i).re : ℂ), ⟨fun i ↦ (w i).re, fun i _ ↦ (hw i trivial).1, rfl⟩,
      (dist_pi_lt_iff hδpos).2 fun i ↦ by
        have him : |(w i).im| ≤ δ / 2 := abs_le.2 (hw i trivial).2
        rw [Complex.dist_eq, show w i - ((w i).re : ℂ) = ((w i).im : ℂ) * Complex.I by
          apply Complex.ext <;> simp, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs]; linarith⟩
  have hB_comp : IsCompact B := isCompact_univ_pi fun _ ↦ by
    rw [show {z : ℂ | z.re ∈ Set.Icc (-1 : ℝ) 2 ∧ z.im ∈ Set.Icc (-ρ) ρ} =
      Complex.equivRealProdCLM.symm '' (Set.Icc (-1 : ℝ) 2 ×ˢ Set.Icc (-ρ) ρ) by
        ext z; exact ⟨fun hz ↦ ⟨(z.re, z.im), hz, by apply Complex.ext <;> simp⟩,
          by rintro ⟨⟨a, c⟩, ⟨ha, hc⟩, rfl⟩; simpa using And.intro ha hc⟩]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  obtain ⟨M₀, hM₀⟩ := (hB_comp.image_of_continuousOn
    (continuous_norm.comp_continuousOn (hFana.continuousOn.mono hB_sub_W))).bddAbove
  let V : (Fin b → ℂ) → ℂ := fun w ↦ F (fun i ↦ w i - (⌊(w i).re⌋ : ℂ))
  have hshift_B (w : Fin b → ℂ) (hw : ∀ i, |(w i).im| < ρ) :
      (fun i ↦ w i - (⌊(w i).re⌋ : ℂ)) ∈ B := fun i _ ↦
    ⟨by simp only [Complex.sub_re, Complex.intCast_re, Set.mem_Icc]
        exact ⟨by linarith [Int.floor_le (w i).re], by linarith [Int.lt_floor_add_one (w i).re]⟩,
      by simp only [Complex.sub_im, Complex.intCast_im, sub_zero]; exact abs_le.1 (hw i).le⟩
  refine ⟨ρ, max M₀ 0, V, hρpos, le_max_right _ _, ?_,
    fun w hw ↦ (hM₀ ⟨_, hshift_B w hw, rfl⟩).trans (le_max_left _ _), ?_, ?_⟩
  · intro w₀ hw₀
    obtain ⟨r₀, hr₀pos, hr₀half, hr₀im⟩ :
        ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 2 ∧ ∀ i : Fin b, |(w₀ i).im| + r₀ < ρ := by
      by_cases hb : b = 0
      · subst hb; exact ⟨1 / 2, by norm_num, le_rfl, fun i ↦ i.elim0⟩
      · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |(w₀ i).im|)
          ⟨⟨0, Nat.pos_of_ne_zero hb⟩, Finset.mem_univ _⟩
        refine ⟨min (1 / 2) ((ρ - |(w₀ i₀).im|) / 2), lt_min (by norm_num)
          (half_pos (sub_pos.2 (hw₀ i₀))), min_le_left _ _, fun i ↦ ?_⟩
        linarith [hi₀ i (Finset.mem_univ i), hw₀ i₀,
          min_le_right (1 / 2 : ℝ) ((ρ - |(w₀ i₀).im|) / 2)]
    let m₀ : Fin b → ℤ := fun i ↦ ⌊(w₀ i).re⌋
    have hV_eq : V =ᶠ[𝓝 w₀] fun w ↦ F (fun i ↦ w i - (m₀ i : ℂ)) := by
      filter_upwards [Metric.ball_mem_nhds w₀ hr₀pos] with w hw
      have hdist (i) : ‖w i - w₀ i‖ < r₀ := by
        simpa only [dist_eq_norm] using (dist_pi_lt_iff hr₀pos).1 hw i
      have hre_d (i) : |(w i).re - (w₀ i).re| < r₀ := by
        simpa [Complex.sub_re] using (Complex.abs_re_le_norm (w i - w₀ i)).trans_lt (hdist i)
      let e : Fin b → ℤ := fun i ↦ m₀ i - ⌊(w i).re⌋
      have he : ∀ i, |e i| ≤ 1 := fun i ↦ by
        have hab := abs_lt.1 (hre_d i)
        have h1 : ⌊(w i).re⌋ < m₀ i + 2 := by
          exact_mod_cast (show (⌊(w i).re⌋ : ℝ) < (m₀ i : ℝ) + 2 by
            linarith [Int.floor_le (w i).re, Int.lt_floor_add_one (w₀ i).re])
        have h2 : m₀ i - 2 < ⌊(w i).re⌋ := by
          exact_mod_cast (show (m₀ i : ℝ) - 2 < (⌊(w i).re⌋ : ℝ) by
            linarith [Int.floor_le (w₀ i).re, Int.lt_floor_add_one (w i).re])
        rw [abs_le]; dsimp only [e]; omega
      dsimp only [V]; rw [show (fun i ↦ w i - (⌊(w i).re⌋ : ℂ)) =
        fun i ↦ (w i - (m₀ i : ℂ)) + (e i : ℂ) by ext i; dsimp only [e]; push_cast; ring]
      refine complexification_shift_eq hv hρpos hFana (fun x ↦ hFreal x trivial) hB_sub_W e he _
        fun i ↦ ⟨?_, ?_, ?_⟩
      · have hab := abs_lt.1 (hre_d i); simp only [Complex.sub_re, Complex.intCast_re, Set.mem_Ioo]
        exact ⟨by linarith [Int.floor_le (w₀ i).re], by linarith [Int.lt_floor_add_one (w₀ i).re]⟩
      · rw [show (w i - (m₀ i : ℂ)).re + (e i : ℝ) = (w i).re - (⌊(w i).re⌋ : ℝ) by
          dsimp only [e]; simp, Set.mem_Ioo]
        exact ⟨by linarith [Int.floor_le (w i).re], by linarith [Int.lt_floor_add_one (w i).re]⟩
      · simp only [Complex.sub_im, Complex.intCast_im, sub_zero]
        have him : |(w i).im - (w₀ i).im| < r₀ := by
          simpa [Complex.sub_im] using (Complex.abs_im_le_norm (w i - w₀ i)).trans_lt (hdist i)
        have htri := abs_add_le (w₀ i).im ((w i).im - (w₀ i).im)
        rw [add_sub_cancel] at htri; linarith [hr₀im i]
    exact (((hFana _ (hB_sub_W (hshift_B w₀ hw₀))).differentiableAt.comp w₀
      (differentiableAt_id.sub (differentiableAt_const _))).congr_of_eventuallyEq
      hV_eq).differentiableWithinAt
  · intro x; dsimp only [V]
    rw [show (fun i ↦ (x i : ℂ) - (⌊((x i : ℂ)).re⌋ : ℂ)) =
      fun i ↦ ((x i + ((-⌊x i⌋ : ℤ) : ℝ) : ℝ) : ℂ) by ext i; simp [sub_eq_add_neg],
      hFreal _ trivial, hv.2 x (fun i ↦ -⌊x i⌋)]
  · intro w k _; dsimp only [V]; congr 1; ext i
    rw [show (w i + (k i : ℂ)).re = (w i).re + (k i : ℝ) by simp, Int.floor_add_intCast]
    push_cast; ring

private lemma iteratedDeriv_comp_ofReal {r : ℝ} (hr : 0 < r) :
    ∀ (k : ℕ) (g : ℂ → ℂ), DifferentiableOn ℂ g (Metric.ball 0 r) →
      ∀ t : ℝ, |t| < r → iteratedDeriv k (fun s : ℝ ↦ g (s : ℂ)) t = iteratedDeriv k g (t : ℂ)
  | 0, _, _, _, _ => by simp
  | k + 1, g, hg, t, ht => by
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hEq : deriv (fun s : ℝ ↦ g (s : ℂ)) =ᶠ[𝓝 t] fun s : ℝ ↦ deriv g (s : ℂ) := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht] with s hs
      exact (hg.differentiableAt (Metric.isOpen_ball.mem_nhds (by
        simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real,
          Real.norm_eq_abs] using hs))).hasDerivAt.comp_ofReal.deriv
    rw [hEq.iteratedDeriv_eq]
    exact iteratedDeriv_comp_ofReal hr k (deriv g) (hg.deriv Metric.isOpen_ball) t ht

private lemma iteratedFDeriv_apply_eq_iteratedDeriv_line {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : ContDiff ℝ ∞ f) (w : E) :
    ∀ (k : ℕ) (x : E),
      iteratedFDeriv ℝ k f x (fun _ ↦ w) = iteratedDeriv k (fun t : ℝ ↦ f (x + t • w)) 0
  | 0, x => by simp
  | k + 1, x => by
    rw [iteratedDeriv_succ, iteratedFDeriv_succ_apply_left]
    have hcd := hf.iteratedFDeriv_right (m := (1 : ℕ∞)) (i := k) (by simp)
    have hpath : HasDerivAt (fun t : ℝ ↦ x + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
    have hcomp := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E) F
      (fun _ ↦ w)).hasFDerivAt.comp (x + (0 : ℝ) • w)
        (hcd.differentiable (by simp) (x + (0 : ℝ) • w)).hasFDerivAt).comp_hasDerivAt 0 hpath
    simp only [zero_smul, add_zero] at hcomp
    rw [show iteratedDeriv k (fun s : ℝ ↦ f (x + s • w)) =
        fun t : ℝ ↦ iteratedFDeriv ℝ k f (x + t • w) (fun _ ↦ w) by
      ext t; rw [iteratedFDeriv_apply_eq_iteratedDeriv_line hf w k (x + t • w),
        show (fun s : ℝ ↦ f ((x + t • w) + s • w)) = fun s : ℝ ↦ f (x + (s + t) • w) by
          ext s; rw [add_smul, add_assoc, add_comm (s • w)],
        iteratedDeriv_comp_add_const k (fun s : ℝ ↦ f (x + s • w)) t]; simp]
    exact hcomp.deriv.symm

private lemma IsRealAnalyticPeriodic.exists_mFourierCoeff_exp_decay {b : ℕ} {v : (Fin b → ℝ) → ℝ}
    (hv : IsRealAnalyticPeriodic b v) :
    ∃ (fT : C(UnitAddTorus (Fin b), ℂ)) (M c : ℝ), 0 ≤ M ∧ 0 < c ∧
      (∀ x : Fin b → ℝ, fT (fun i ↦ (x i : UnitAddCircle)) = (v x : ℂ)) ∧
      Summable (UnitAddTorus.mFourierCoeff fT) ∧
      (∀ n : Fin b → ℤ, ‖UnitAddTorus.mFourierCoeff fT n‖ ≤ 2 * M * Real.exp (-c * ‖n‖)) := by
  classical
  obtain ⟨ρ, M, V, hρpos, hM0, hVdiff, hVbound, hVreal, -⟩ := hv.exists_holomorphic_strip_extension
  obtain ⟨gT, hgTcont, hgTeq⟩ := TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq
    (Complex.continuous_ofReal.comp hv.continuous) fun m x ↦ congrArg Complex.ofReal (hv.2 x m)
  let fT : C(UnitAddTorus (Fin b), ℂ) := ⟨gT, hgTcont⟩; let c_f := UnitAddTorus.mFourierCoeff fT
  have hvc_smooth : ContDiff ℝ ∞ fun y : Fin b → ℝ ↦ (v y : ℂ) :=
    Complex.ofRealCLM.contDiff.comp hv.contDiff
  have hfT_smooth : ContDiff ℝ ∞ fun x : Fin b → ℝ ↦ fT (fun i ↦ (x i : UnitAddCircle)) := by
    rwa [show (fun x : Fin b → ℝ ↦ fT (fun i ↦ (x i : UnitAddCircle))) = fun x ↦ (v x : ℂ) from
      funext hgTeq]
  have hsum_coeff : Summable c_f := (TauCeti.UnitAddTorus.summable_norm_mFourierCoeff (k := b + 1)
    (by simp) (hfT_smooth.of_le (by exact_mod_cast le_top))).of_norm
  let r : ℝ := ρ / 2; have hrpos : 0 < r := half_pos hρpos; let c : ℝ := Real.pi * r
  refine ⟨fT, M, c, hM0, mul_pos Real.pi_pos hrpos, hgTeq, hsum_coeff, fun n ↦ ?_⟩
  have hterm (k : ℕ) : ‖c_f n‖ * ((c * ‖n‖) ^ k / (k.factorial : ℝ)) ≤ M * (1 / 2 : ℝ) ^ k := by
    by_cases hn0 : n = 0
    · subst hn0; rcases k with _ | k
      · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
        exact TauCeti.UnitAddTorus.norm_mFourierCoeff_le (fun z ↦ by
          obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
          change ‖gT (fun i ↦ (x i : UnitAddCircle))‖ ≤ M; rw [hgTeq x]
          change ‖(v x : ℂ)‖ ≤ M; rw [← hVreal x]; exact hVbound _ fun i ↦ by simp [hρpos]) 0
      · simp only [norm_zero, mul_zero, zero_pow (Nat.succ_ne_zero k), zero_div]; positivity
    · have hb_ne : (Finset.univ : Finset (Fin b)).Nonempty := by
        by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
        exact hn0 (@Subsingleton.elim _ (have : IsEmpty (Fin b) :=
          ⟨fun i ↦ by simpa [h] using Finset.mem_univ i⟩; inferInstance) n 0)
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hb_ne fun i ↦ ‖n i‖₊
      have hni : ‖n‖ = |(n i : ℝ)| := by
        rw [← coe_nnNorm, Pi.nnNorm_def, hi, coe_nnNorm, Int.norm_eq_abs]
      let eᵢ : Fin b → ℝ := Pi.single i 1
      obtain ⟨g, -, hg⟩ := TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq_iteratedFDeriv fT
        (hfT_smooth.continuous_iteratedFDeriv (by simp)) (fun _ : Fin k ↦ eᵢ)
      have hcoeff := TauCeti.UnitAddTorus.mFourierCoeff_eq_prod_smul_of_iteratedFDeriv
        (hfT_smooth.of_le (by exact_mod_cast le_top)) (fun _ : Fin k ↦ eᵢ) hg n
      rw [show ∑ j : Fin b, (n j : ℂ) * ((eᵢ j : ℝ) : ℂ) = (n i : ℂ) by
          rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [eᵢ, hj]) (by simp)]; simp [eᵢ],
        Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hcoeff
      have hg_bound (z : UnitAddTorus (Fin b)) : ‖g z‖ ≤ (k.factorial : ℝ) * M / r ^ k := by
        obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
        rw [hg, show (fun y : Fin b → ℝ ↦ fT (fun j ↦ (y j : UnitAddCircle))) = fun y ↦ (v y : ℂ)
            from funext hgTeq, iteratedFDeriv_apply_eq_iteratedDeriv_line hvc_smooth]
        let slice : ℂ → ℂ := fun ζ ↦ V (fun j ↦ (x j : ℂ) + ζ * ((eᵢ j : ℝ) : ℂ))
        have him_b (ζ : ℂ) (hζ : ‖ζ‖ < ρ) (j : Fin b) :
            |((x j : ℂ) + ζ * ((eᵢ j : ℝ) : ℂ)).im| < ρ := by
          have hej : |eᵢ j| ≤ 1 := by by_cases hji : j = i <;> simp [eᵢ, hji]
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            mul_zero, zero_add, abs_mul]
          exact ((mul_le_mul_of_nonneg_left hej (abs_nonneg _)).trans
            ((mul_one _).trans_le (Complex.abs_im_le_norm ζ))).trans_lt hζ
        have hslice_diff : DifferentiableOn ℂ slice (Metric.ball 0 ρ) := fun ζ hζ ↦ by
          have hmem := him_b ζ (by simpa [Metric.mem_ball, dist_zero_right] using hζ)
          have hopen : IsOpen {w : Fin b → ℂ | ∀ j, |(w j).im| < ρ} := by
            rw [show {w : Fin b → ℂ | ∀ j, |(w j).im| < ρ} =
              Set.univ.pi fun _ ↦ {ζ : ℂ | |ζ.im| < ρ} by ext w; simp]
            exact isOpen_set_pi Set.finite_univ fun _ _ ↦
              isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
          exact ((hVdiff _ hmem).differentiableAt (hopen.mem_nhds hmem)).comp ζ
            (differentiableAt_pi.2 fun j ↦ (differentiableAt_const _).add
              (differentiableAt_id.mul (differentiableAt_const _))) |>.differentiableWithinAt
        rw [show (fun t : ℝ ↦ (v (x + t • eᵢ) : ℂ)) = fun t : ℝ ↦ slice (t : ℂ) by
          ext t; dsimp only [slice]; rw [← hVreal]; congr 1; ext j; simp,
          iteratedDeriv_comp_ofReal hρpos k slice hslice_diff 0 (by simpa using hρpos)]
        exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hrpos
          (hslice_diff.mono (Metric.closure_ball_subset_closedBall.trans
            (Metric.closedBall_subset_ball (by dsimp only [r]; linarith)))).diffContOnCl
          fun ζ hζ ↦ hVbound _ (him_b ζ (by
            have : ‖ζ‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
            dsimp only [r] at this; linarith))
      have hbound := TauCeti.UnitAddTorus.norm_mFourierCoeff_le hg_bound n
      rw [hcoeff, norm_smul, norm_pow, show ‖(2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ))‖ =
        2 * Real.pi * ‖n‖ by rw [hni, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Complex.norm_I, Complex.norm_intCast, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos, mul_one]] at hbound
      have hmul := mul_le_mul_of_nonneg_right hbound
        (by positivity : 0 ≤ r ^ k / ((2 : ℝ) ^ k * (k.factorial : ℝ)))
      have h2k : ((2 : ℝ) ^ k) ≠ 0 := by positivity
      have hfk : ((k.factorial : ℝ)) ≠ 0 := by positivity
      rwa [show (2 * Real.pi * ‖n‖) ^ k * ‖c_f n‖ * (r ^ k / ((2 : ℝ) ^ k * (k.factorial : ℝ))) =
            ‖c_f n‖ * ((c * ‖n‖) ^ k / (k.factorial : ℝ)) by
          dsimp only [c]; rw [mul_pow, mul_pow, mul_pow, mul_pow]; field_simp [h2k, hfk],
        show (k.factorial : ℝ) * M / r ^ k * (r ^ k / ((2 : ℝ) ^ k * (k.factorial : ℝ))) =
            M * (1 / 2 : ℝ) ^ k by rw [one_div_pow]; field_simp [(pow_pos hrpos k).ne', hfk, h2k]]
        at hmul
  have hexp_sum : HasSum (fun k : ℕ ↦ ‖c_f n‖ * ((c * ‖n‖) ^ k / (k.factorial : ℝ)))
      (‖c_f n‖ * Real.exp (c * ‖n‖)) := by
    rw [Real.exp_eq_exp_ℝ]; exact (NormedSpace.expSeries_div_hasSum_exp (c * ‖n‖)).mul_left _
  have hgeo_sum : HasSum (fun k : ℕ ↦ M * (1 / 2 : ℝ) ^ k) (2 * M) := by
    convert (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left M using 1; ring
  exact (by rw [mul_assoc, ← Real.exp_add, show c * ‖n‖ + -c * ‖n‖ = 0 by ring, Real.exp_zero,
    mul_one] : ‖c_f n‖ = (‖c_f n‖ * Real.exp (c * ‖n‖)) * Real.exp (-c * ‖n‖)).trans_le <|
    mul_le_mul_of_nonneg_right (hasSum_le hterm hexp_sum hgeo_sum) (Real.exp_pos _).le

private lemma norm_cexp_I_sub_taylor_le {t T : ℝ} {D : ℕ} (ht : |t| ≤ T)
    (hD : 4 * T + 1 ≤ (D : ℝ)) :
    ‖Complex.exp (Complex.I * (t : ℂ)) -
      ∑ m ∈ Finset.range D, (Complex.I * (t : ℂ)) ^ m / (m.factorial : ℂ)‖ ≤
        2 * Real.exp (4 * T - (D : ℝ)) := by
  have hT0 : 0 ≤ T := (abs_nonneg t).trans ht
  have harg : ‖Complex.I * (t : ℂ)‖ ≤ T := by
    simpa [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs] using ht
  have hbd := Complex.exp_bound' (n := D) (x := Complex.I * (t : ℂ)) (by
    rw [div_le_iff₀ (Nat.cast_pos.2 (Nat.succ_pos D))]; push_cast; linarith)
  have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
    have hsq : Real.exp (1 / 2 : ℝ) ≤ 2 := (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).1
      (by rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))])
    simpa using Real.log_le_log (Real.exp_pos 1) <|
      (by rw [← Real.exp_add]; norm_num : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2)).trans_le
        ((mul_le_mul hsq hsq (Real.exp_pos _).le (by norm_num)).trans_eq (by norm_num))
  have hquarter : (1 / 4 : ℝ) ^ D ≤ Real.exp (-(D : ℝ)) :=
    (by conv_lhs => rw [one_div, inv_pow, ← Real.exp_log (by norm_num : (0 : ℝ) < 4),
          ← Real.exp_nat_mul, ← Real.exp_neg, ← neg_mul] :
      (1 / 4 : ℝ) ^ D = Real.exp (-(D : ℝ) * Real.log 4)).trans_le
      (Real.exp_le_exp.2 (by nlinarith [Nat.cast_nonneg (α := ℝ) D]))
  have h3 : T ^ D / (D.factorial : ℝ) = (1 / 4 : ℝ) ^ D * ((4 * T) ^ D / (D.factorial : ℝ)) := by
    rw [mul_pow, one_div_pow]; field_simp [(pow_pos (by norm_num : (0 : ℝ) < 4) D).ne']
  have h1 := pow_le_pow_left₀ (norm_nonneg _) harg D
  have h2 := Real.pow_div_factorial_le_exp (4 * T) (by positivity) D
  exact hbd.trans <| (by gcongr : ‖Complex.I * (t : ℂ)‖ ^ D / (D.factorial : ℝ) * 2 ≤
    T ^ D / (D.factorial : ℝ) * 2).trans <| (by rw [h3]; ring : T ^ D / (D.factorial : ℝ) * 2 =
    2 * ((1 / 4 : ℝ) ^ D * ((4 * T) ^ D / (D.factorial : ℝ)))).trans_le <|
    ((by gcongr : 2 * ((1 / 4 : ℝ) ^ D * ((4 * T) ^ D / (D.factorial : ℝ))) ≤
      2 * (Real.exp (-(D : ℝ)) * Real.exp (4 * T))).trans_eq
      (by rw [← Real.exp_add]; congr 2; ring))

/-- **Uniform Multivariate Polynomial Approximation Lemma**: for every real-analytic
`ℤ^b`-periodic function `v`, there exists `C > 0` such that on every box `[-R, R]^b` (`R ≥ 1`)
and for every `0 < δ ≤ 1`, there is `P : MvPolynomial (Fin b) ℝ` of total degree at most
`C * R * (log (1 / δ) + 1)` uniformly approximating `v` within `δ`. -/
theorem IsRealAnalyticPeriodic.exists_mvPolynomial_approx_on_box {b : ℕ} {v : (Fin b → ℝ) → ℝ}
    (hv : IsRealAnalyticPeriodic b v) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R δ : ℝ), 1 ≤ R → 0 < δ → δ ≤ 1 →
      ∃ P : MvPolynomial (Fin b) ℝ,
        (P.totalDegree : ℝ) ≤ C * R * (Real.log (1 / δ) + 1) ∧
        ∀ x : Fin b → ℝ, (∀ i, |x i| ≤ R) → |v x - MvPolynomial.eval x P| ≤ δ := by classical
  obtain ⟨fT, M, c, hM0, hcpos, hfT_eq, hsum_coeff, hdecay⟩ := hv.exists_mFourierCoeff_exp_decay
  let c_f := UnitAddTorus.mFourierCoeff fT; have hc2 : 0 < c / 2 := half_pos hcpos
  have hsum_half := summable_exp_neg_mul_norm (d := b) hc2
  let S₀ : ℝ := ∑' n : Fin b → ℤ, Real.exp (-(c / 2) * ‖n‖)
  have hS₀ : 0 ≤ S₀ := tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  let A₀ : ℝ := 2 * M * S₀ + 1; have hA₀ : 0 < A₀ := by dsimp only [A₀]; positivity
  have hlog4A : 0 ≤ Real.log (4 * A₀) := Real.log_nonneg (by dsimp only [A₀]; nlinarith)
  let C₁ : ℝ := 2 / c + (2 / c) * Real.log (4 * A₀) + 1
  let C : ℝ := 8 * Real.pi * (b : ℝ) * C₁ + 1 + Real.log (4 * A₀) + 2
  refine ⟨C, by dsimp only [C, C₁]; positivity, fun R δ hR hδpos hδle ↦ ?_⟩
  have hlogδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_one_div hδpos hδle)
  let K : ℕ := Nat.ceil ((2 / c) * (Real.log (1 / δ) + Real.log (4 * A₀)))
  have hK_ge : (2 / c) * (Real.log (1 / δ) + Real.log (4 * A₀)) ≤ (K : ℝ) := Nat.le_ceil _
  have hK_le : (K : ℝ) ≤ C₁ * (Real.log (1 / δ) + 1) := (Nat.ceil_lt_add_one (by positivity :
    0 ≤ (2 / c) * (Real.log (1 / δ) + Real.log (4 * A₀)))).le.trans (by
      have : 0 ≤ 2 / c := by positivity
      have : 0 ≤ (2 / c) * Real.log (4 * A₀) * Real.log (1 / δ) := by positivity
      dsimp only [C₁]; nlinarith)
  let T : ℝ := 2 * Real.pi * (b : ℝ) * (K : ℝ) * R
  let D : ℕ := Nat.ceil (4 * T + Real.log (1 / δ) + Real.log (4 * A₀) + 1)
  have hD_ge : 4 * T + Real.log (1 / δ) + Real.log (4 * A₀) + 1 ≤ (D : ℝ) := Nat.le_ceil _
  have hD_le : (D : ℝ) ≤ C * R * (Real.log (1 / δ) + 1) := by
    have hlt := (Nat.ceil_lt_add_one (by dsimp only [T]; positivity :
      0 ≤ 4 * T + Real.log (1 / δ) + Real.log (4 * A₀) + 1)).le
    have h4T : 4 * T ≤ 8 * Real.pi * (b : ℝ) * C₁ * R * (Real.log (1 / δ) + 1) := by
      dsimp only [T]; nlinarith [mul_le_mul_of_nonneg_right hK_le (by linarith : 0 ≤ R),
        show 0 ≤ 8 * Real.pi * (b : ℝ) by positivity]
    have hrest : Real.log (1 / δ) + Real.log (4 * A₀) + 2 ≤
        (1 + Real.log (4 * A₀) + 2) * R * (Real.log (1 / δ) + 1) := by
      have : Real.log (1 / δ) + Real.log (4 * A₀) + 2 ≤
          (1 + Real.log (4 * A₀) + 2) * (Real.log (1 / δ) + 1) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hR
        (by positivity : 0 ≤ (1 + Real.log (4 * A₀) + 2) * (Real.log (1 / δ) + 1))]
    dsimp only [C, D] at *; linarith
  let L (n : Fin b → ℤ) : MvPolynomial (Fin b) ℝ :=
    ∑ i : Fin b, MvPolynomial.C (2 * Real.pi * (n i : ℝ)) * MvPolynomial.X i
  let P : MvPolynomial (Fin b) ℝ := ∑ n ∈ latticeBox b K, ∑ m ∈ Finset.range D,
    MvPolynomial.C ((c_f n * Complex.I ^ m).re / (m.factorial : ℝ)) * (L n) ^ m
  have hP_deg : P.totalDegree ≤ D := (MvPolynomial.totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun n _ ↦ (MvPolynomial.totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun m hm ↦ (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_C, zero_add]
        have hL : (L n).totalDegree ≤ 1 := (MvPolynomial.totalDegree_finsetSum _ _).trans
          (Finset.sup_le fun i _ ↦ (MvPolynomial.totalDegree_mul _ _).trans (by
            rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]))
        exact (MvPolynomial.totalDegree_pow (L n) m).trans
          ((Nat.mul_le_mul_left m hL).trans (by simpa using (Finset.mem_range.1 hm).le)))))
  refine ⟨P, (Nat.cast_le.2 hP_deg).trans hD_le, fun x hx ↦ ?_⟩
  let eL (n : Fin b → ℤ) := MvPolynomial.eval x (L n)
  let eI (n : Fin b → ℤ) := Complex.exp (Complex.I * (eL n : ℂ))
  have hL_eval (n) : eL n = 2 * Real.pi * ∑ i : Fin b, (n i : ℝ) * x i := by
    simp only [eL, L, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  let S_trunc : ℂ := ∑ n ∈ latticeBox b K, c_f n * eI n
  let S_poly : ℂ := ∑ n ∈ latticeBox b K, c_f n *
    ∑ m ∈ Finset.range D, (Complex.I * (eL n : ℂ)) ^ m / (m.factorial : ℂ)
  have hP_eval : MvPolynomial.eval x P = S_poly.re := by
    simp only [P, S_poly, eL, map_sum, map_mul, MvPolynomial.eval_C, map_pow, Complex.re_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show c_f n * ((Complex.I * (MvPolynomial.eval x (L n) : ℂ)) ^ m / (m.factorial : ℂ)) =
        (c_f n * Complex.I ^ m) * (((MvPolynomial.eval x (L n) ^ m / (m.factorial : ℝ) : ℝ) : ℂ)) by
        rw [mul_pow]; push_cast; ring]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; ring
  have hfour_eq : (v x : ℂ) = ∑' n : Fin b → ℤ, c_f n * eI n := by
    have hhs := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum_coeff
      (fun i ↦ (x i : UnitAddCircle))
    rw [hfT_eq x] at hhs; rw [← hhs.tsum_eq]; exact tsum_congr fun n ↦ by
      rw [smul_eq_mul, TauCeti.UnitAddTorus.mFourier_coe_apply, show eI n =
        Complex.exp (Complex.I * (eL n : ℂ)) from rfl, hL_eval n]; congr 2; push_cast; ring
  have hsum_full : Summable fun n : Fin b → ℤ ↦ c_f n * eI n :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]) hsum_coeff.norm)
  have hexp_log : Real.exp (-(Real.log (1 / δ) + Real.log (4 * A₀))) = δ / (4 * A₀) := by
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (one_div_pos.2 hδpos),
      Real.exp_log (by positivity)]; field_simp [hδpos.ne', hA₀.ne']
  have htail : ‖(v x : ℂ) - S_trunc‖ ≤ δ / 2 := by
    rw [hfour_eq, sub_eq_of_eq_add' (hsum_full.sum_add_tsum_subtype_compl (latticeBox b K)).symm]
    have hbound_sub (n : {n : Fin b → ℤ // n ∉ latticeBox b K}) : ‖c_f n.1 * eI n.1‖ ≤
        (2 * M * Real.exp (-(c / 2) * (K : ℝ))) * Real.exp (-(c / 2) * ‖n.1‖) := by
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
      have hgt : (K : ℝ) < ‖n.1‖ := not_le.1 (mt mem_latticeBox_iff_norm_le.2 n.2)
      exact (hdecay n.1).trans <| (show 2 * M * Real.exp (-c * ‖n.1‖) =
          2 * M * Real.exp (-(c / 2) * ‖n.1‖) * Real.exp (-(c / 2) * ‖n.1‖) by
          rw [mul_assoc (2 * M), ← Real.exp_add]; congr 2; ring).trans_le <|
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by positivity))
          (Real.exp_pos _).le
    have hexp_K : Real.exp (-(c / 2) * (K : ℝ)) ≤ δ / (4 * A₀) := by
      have hmul := mul_le_mul_of_nonneg_left hK_ge hc2.le
      rw [← mul_assoc, show (c / 2) * (2 / c) = 1 by field_simp [hcpos.ne'], one_mul] at hmul
      exact (Real.exp_le_exp.2 (by linarith)).trans_eq hexp_log
    have hstep1 : ‖∑' n : {n : Fin b → ℤ // n ∉ latticeBox b K}, c_f n.1 * eI n.1‖ ≤
        (2 * M * Real.exp (-(c / 2) * (K : ℝ))) * S₀ :=
      ((norm_tsum_le_tsum_norm (hsum_full.subtype _).norm).trans (Summable.tsum_le_tsum hbound_sub
        (hsum_full.subtype _).norm ((hsum_half.subtype _).mul_left _))).trans <| by
          rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (Summable.tsum_subtype_le _
            {n | n ∉ latticeBox b K} (fun _ ↦ (Real.exp_pos _).le) hsum_half) (by positivity)
    exact (hstep1.trans <| (by ring : (2 * M * Real.exp (-(c / 2) * (K : ℝ))) * S₀ =
      (2 * M * S₀) * Real.exp (-(c / 2) * (K : ℝ))).trans_le <| mul_le_mul
      (by dsimp only [A₀]; linarith) hexp_K (Real.exp_pos _).le hA₀.le).trans <|
      (by field_simp [hA₀.ne'] : A₀ * (δ / (4 * A₀)) = δ / 4).trans_le (by linarith)
  have htaylor : ‖S_trunc - S_poly‖ ≤ δ / 2 := by
    have hcoeff_sum : ∑ n ∈ latticeBox b K, ‖c_f n‖ ≤ A₀ :=
      ((Finset.sum_le_sum fun n _ ↦ (hdecay n).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by nlinarith [norm_nonneg n])) (by positivity))).trans_eq
        (Finset.mul_sum ..).symm).trans ((mul_le_mul_of_nonneg_left
        (hsum_half.sum_le_tsum _ fun _ _ ↦ (Real.exp_pos _).le) (by positivity)).trans
        (by dsimp only [A₀]; linarith))
    rw [show S_trunc - S_poly = ∑ n ∈ latticeBox b K, c_f n *
        (eI n - ∑ m ∈ Finset.range D, (Complex.I * (eL n : ℂ)) ^ m / (m.factorial : ℂ)) by
      dsimp only [S_trunc, S_poly]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)).trans
      ((Finset.sum_mul ..).symm.trans_le ((mul_le_mul_of_nonneg_right hcoeff_sum (by positivity) :
        _ ≤ A₀ * (δ / (2 * A₀))).trans_eq (by field_simp [hA₀.ne'])))
    rw [norm_mul]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have ht : |eL n| ≤ T := by
      rw [hL_eval n, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      have hsum_le : |∑ i : Fin b, (n i : ℝ) * x i| ≤ (b : ℝ) * (K : ℝ) * R :=
        (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum
          (g := fun _ : Fin b ↦ (K : ℝ) * R) fun i _ ↦ by
            rw [abs_mul]; have hni := (mem_latticeBox_iff.1 hn) i
            exact mul_le_mul (abs_le.2 ⟨by exact_mod_cast hni.1, by exact_mod_cast hni.2⟩)
              (hx i) (abs_nonneg _) (Nat.cast_nonneg K)).trans_eq (by simp [mul_assoc])
      dsimp only [T]; linarith [mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 2 * Real.pi)]
    exact (norm_cexp_I_sub_taylor_le ht (by linarith)).trans <|
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith :
        4 * T - (D : ℝ) ≤ -(Real.log (1 / δ) + Real.log (4 * A₀)))) (by norm_num)).trans_eq
        (by rw [hexp_log]; field_simp [hA₀.ne']; ring)
  rw [show v x - MvPolynomial.eval x P = ((v x : ℂ) - S_poly).re by
    rw [Complex.sub_re, Complex.ofReal_re, hP_eval]]
  exact ((Complex.abs_re_le_norm _).trans_eq (by congr 1; ring :
    ‖(v x : ℂ) - S_poly‖ = ‖((v x : ℂ) - S_trunc) + (S_trunc - S_poly)‖)).trans
    (((norm_add_le _ _).trans (add_le_add htail htaylor)).trans_eq (add_halves δ))

/-! ### 3. Dynamically-Defined Large Deviation Theorem (`HasComplexLDT`) -/

/-- Dynamically-defined large deviation theorem (LDT) in complexified energies for the family of
long-range lattice operators `H_x = A + v(f(·, x))` on `ℓ²(ℤ^d; ℂ)`. -/
def HasComplexLDT {d b : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ)
    (f : (Fin d → ℤ) → (Fin b → ℝ) → (Fin b → ℝ)) (v : (Fin b → ℝ) → ℝ)
    (σ₁ σ₂ c₂ K ε₀ : ℝ) (N₀ : ℕ) : Prop :=
  0 < σ₁ ∧ σ₁ < 1 ∧ 0 < σ₂ ∧ 0 < c₂ ∧ 0 < K ∧ 0 < ε₀ ∧
    ∀ (E ε : ℝ), |E| ≤ K → 0 < ε → ε ≤ ε₀ → ∀ N : ℕ, N₀ ≤ N →
      ∃ X ⊆ Set.pi Set.univ (fun _ : Fin b ↦ Set.Icc (0 : ℝ) 1),
        volume X ≤ ENNReal.ofReal (Real.exp (-((N : ℝ) ^ σ₂))) ∧
        ∀ x : Fin b → ℝ, (∀ k : Fin b → ℤ, (fun i ↦ x i - (k i : ℝ)) ∉ X) →
          ∀ Q ∈ centeredElementaryRegions d N,
            IsStronglyGoodRegion c₂ σ₁ (longRangeOp A (fun n ↦ v (f n x)))
              (E + ε * Complex.I) N Q

lemma hasComplexLDT_def {d b : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ)
    (f : (Fin d → ℤ) → (Fin b → ℝ) → (Fin b → ℝ)) (v : (Fin b → ℝ) → ℝ)
    (σ₁ σ₂ c₂ K ε₀ : ℝ) (N₀ : ℕ) :
    HasComplexLDT A f v σ₁ σ₂ c₂ K ε₀ N₀ = (0 < σ₁ ∧ σ₁ < 1 ∧ 0 < σ₂ ∧ 0 < c₂ ∧ 0 < K ∧ 0 < ε₀ ∧
      ∀ (E ε : ℝ), |E| ≤ K → 0 < ε → ε ≤ ε₀ → ∀ N : ℕ, N₀ ≤ N →
        ∃ X ⊆ Set.pi Set.univ (fun _ : Fin b ↦ Set.Icc (0 : ℝ) 1),
          volume X ≤ ENNReal.ofReal (Real.exp (-((N : ℝ) ^ σ₂))) ∧
          ∀ x : Fin b → ℝ, (∀ k : Fin b → ℤ, (fun i ↦ x i - (k i : ℝ)) ∉ X) →
            ∀ Q ∈ centeredElementaryRegions d N,
              IsStronglyGoodRegion c₂ σ₁ (longRangeOp A (fun n ↦ v (f n x)))
                (E + ε * Complex.I) N Q) := by rfl

@[simp, grind =]
lemma hasComplexLDT_iff {d b : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    {f : (Fin d → ℤ) → (Fin b → ℝ) → (Fin b → ℝ)} {v : (Fin b → ℝ) → ℝ}
    {σ₁ σ₂ c₂ K ε₀ : ℝ} {N₀ : ℕ} :
    HasComplexLDT A f v σ₁ σ₂ c₂ K ε₀ N₀ ↔ 0 < σ₁ ∧ σ₁ < 1 ∧ 0 < σ₂ ∧ 0 < c₂ ∧ 0 < K ∧ 0 < ε₀ ∧
      ∀ (E ε : ℝ), |E| ≤ K → 0 < ε → ε ≤ ε₀ → ∀ N : ℕ, N₀ ≤ N →
        ∃ X ⊆ Set.pi Set.univ (fun _ : Fin b ↦ Set.Icc (0 : ℝ) 1),
          volume X ≤ ENNReal.ofReal (Real.exp (-((N : ℝ) ^ σ₂))) ∧
          ∀ x : Fin b → ℝ, (∀ k : Fin b → ℤ, (fun i ↦ x i - (k i : ℝ)) ∉ X) →
            ∀ Q ∈ centeredElementaryRegions d N,
              IsStronglyGoodRegion c₂ σ₁ (longRangeOp A (fun n ↦ v (f n x)))
                (E + ε * Complex.I) N Q := by rfl

private lemma int_shift_eq_zero_of_mem_Ioo_Icc {b : ℕ} {x : Fin b → ℝ} {k : Fin b → ℤ}
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) (hk : ∀ i, x i - (k i : ℝ) ∈ Set.Icc (0 : ℝ) 1) :
    k = 0 := funext fun i ↦ by
  have h1 : k i < 1 := by exact_mod_cast (by linarith [(hk i).1, (hx i).2] : (k i : ℝ) < 1)
  have h2 : -1 < k i := by exact_mod_cast (by linarith [(hk i).2, (hx i).1] : (-1 : ℝ) < (k i : ℝ))
  simp only [Pi.zero_apply]; omega

private lemma greenOp_zero_const_apply {d : ℕ} (c : ℝ) (Λ : Set (Fin d → ℤ)) {z : ℂ}
    (hz : z.im ≠ 0) (u : lp (fun _ : Λ ↦ ℂ) 2) :
    greenOp (longRangeOp (fun _ _ ↦ (0 : ℂ)) (fun _ ↦ c)) Λ z u = ((c : ℂ) - z)⁻¹ • u := by
  have hA0 := isLongRangeKernel_zero d
  have hne : (c : ℂ) - z ≠ 0 := fun h ↦ hz (by simpa using congrArg Complex.im h)
  have hact : (restrictedOp (longRangeOp (fun _ _ ↦ (0 : ℂ)) (fun _ ↦ c)) Λ -
      z • ContinuousLinearMap.id ℂ (lp (fun _ : Λ ↦ ℂ) 2)) (((c : ℂ) - z)⁻¹ • u) = u := by
    ext x
    rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, restrictedOp_apply, lp.coeFn_sub,
      Pi.sub_apply, latticeRestriction_apply,
      longRangeOp_apply hA0 ⟨|c|, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩]
    simp only [zero_mul, tsum_zero, zero_add, latticeSubspaceIncl_apply_of_mem _ x.2,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rw [← sub_mul, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  conv_lhs => rw [greenOp_def, ← hact]
  exact saResolvent_sub_apply (isSelfAdjoint_restrictedOp (isSelfAdjoint_longRangeOp hA0 _) Λ) hz _

/-- Positive `[Nontrivial]` witness: zero hopping `A = 0` and constant potential `v = 2`
satisfy `HasComplexLDT` on `|E| ≤ 1`, `0 < ε ≤ 1` with empty bad set. -/
theorem hasComplexLDT_zero_const_two {d b : ℕ}
    (f : (Fin d → ℤ) → (Fin b → ℝ) → (Fin b → ℝ)) :
    HasComplexLDT (fun _ _ ↦ (0 : ℂ)) f (fun _ ↦ (2 : ℝ)) (1 / 2) 1 1 1 1 1 := by classical
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun E ε hE hε _ N hN ↦ ⟨∅, Set.empty_subset _, by simp, fun x _ Q _ ↦
      isStronglyGoodRegion_iff.2 ⟨?_, ?_⟩⟩⟩
  · have hnorm_ge : (1 : ℝ) ≤ ‖((2 : ℝ) : ℂ) - ((E : ℂ) + (ε : ℂ) * Complex.I)‖ := by
      have hre : (((2 : ℝ) : ℂ) - ((E : ℂ) + (ε : ℂ) * Complex.I)).re = 2 - E := by simp
      have := abs_le.1 hE
      exact (by rw [abs_of_nonneg (by linarith)]; linarith : (1 : ℝ) ≤ |2 - E|).trans
        (hre ▸ Complex.abs_re_le_norm _)
    refine (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_).trans
      (Real.one_le_exp (by positivity))
    rw [greenOp_zero_const_apply 2 _ (by simp [hε.ne']) u, norm_smul, norm_inv, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg u) (inv_le_one_of_one_le₀ hnorm_ge)
  · intro n hn n' hn' hdist
    have hne : (⟨n, Finset.mem_coe.2 hn⟩ : (Q : Set (Fin d → ℤ))) ≠ ⟨n', Finset.mem_coe.2 hn'⟩ :=
      fun h ↦ by
        have heq : n = n' := congrArg Subtype.val h; rw [heq, sub_self, norm_zero] at hdist
        linarith [show (0 : ℝ) < (N : ℝ) from Nat.cast_pos.2 hN]
    rw [greenEntry_apply_of_mem _ _ (Finset.mem_coe.2 hn) (Finset.mem_coe.2 hn'),
      greenOp_zero_const_apply 2 _ (by simp [hε.ne']), lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.single_apply_ne _ _ _ hne, mul_zero, norm_zero]; positivity

/-- Negative `[Nontrivial]` witness: zero hopping `A = 0` and zero potential `v = 0` fail
`HasComplexLDT` for every parameter tuple since `‖G_Q(i ε)‖ = ε⁻¹` diverges as `ε → 0⁺`. -/
theorem not_hasComplexLDT_zero_zero {d b : ℕ}
    (f : (Fin d → ℤ) → (Fin b → ℝ) → (Fin b → ℝ)) (σ₁ σ₂ c₂ K ε₀ : ℝ) (N₀ : ℕ) :
    ¬ HasComplexLDT (fun _ _ ↦ (0 : ℂ)) f (fun _ ↦ (0 : ℝ)) σ₁ σ₂ c₂ K ε₀ N₀ := by classical
  rintro ⟨hσ₁, -, hσ₂, -, hK, hε₀, hLDT⟩
  let N : ℕ := max N₀ 1; have hN1 : 1 ≤ N := le_max_right _ _
  let ε : ℝ := min ε₀ (Real.exp (-((N : ℝ) ^ σ₁)) / 2)
  have hεpos : 0 < ε := lt_min hε₀ (by positivity)
  obtain ⟨X, hXsub, hXvol, hgood⟩ := hLDT 0 ε (by simpa using hK.le) hεpos (min_le_left _ _)
    N (le_max_left _ _)
  let U : Set (Fin b → ℝ) := Set.univ.pi fun _ : Fin b ↦ Set.Ioo (0 : ℝ) 1
  have hXlt : volume X < volume U := by
    rw [show volume U = 1 by rw [MeasureTheory.volume_pi_pi]; simp [Real.volume_Ioo]]
    exact hXvol.trans_lt (ENNReal.ofReal_lt_one.2 (Real.exp_lt_one_iff.2
      (neg_lt_zero.2 (Real.rpow_pos_of_pos (Nat.cast_pos.2 hN1) σ₂))))
  obtain ⟨x, hxU, hxnotX⟩ : (U \ X).Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
    exact hXlt.not_ge (measure_mono h)
  have hxshift : ∀ k : Fin b → ℤ, (fun i ↦ x i - (k i : ℝ)) ∉ X := fun k hk ↦ by
    have hk0 := int_shift_eq_zero_of_mem_Ioo_Icc (fun i ↦ hxU i trivial)
      (fun i ↦ hXsub hk i trivial)
    subst hk0; exact hxnotX (by simpa using hk)
  have hsg := (isStronglyGoodRegion_iff.1 (hgood x hxshift (latticeBox d N)
    (by rw [centeredElementaryRegions_def]; split_ifs <;> simp))).1
  have h0 : (0 : Fin d → ℤ) ∈ (latticeBox d N : Set (Fin d → ℤ)) := by simp
  let e₀ : lp (fun _ : (latticeBox d N : Set (Fin d → ℤ)) ↦ ℂ) 2 := lp.single 2 ⟨0, h0⟩ 1
  have he₀ : ‖e₀‖ = 1 := by rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
  have happ : ‖greenOp (longRangeOp (fun _ _ ↦ (0 : ℂ)) (fun _ ↦ (0 : ℝ)))
      (latticeBox d N : Set (Fin d → ℤ)) ((0 : ℝ) + (ε : ℂ) * Complex.I) e₀‖ = ε⁻¹ := by
    rw [greenOp_zero_const_apply 0 _ (by simp [hεpos.ne']) e₀, norm_smul, he₀, mul_one, norm_inv]
    simp [abs_of_pos hεpos]
  have hinv_le : ε⁻¹ ≤ Real.exp ((N : ℝ) ^ σ₁) :=
    happ.symm.trans_le (((greenOp _ _ _).le_opNorm e₀).trans_eq (by rw [he₀, mul_one]) |>.trans hsg)
  have hgt : 2 * Real.exp ((N : ℝ) ^ σ₁) ≤ ε⁻¹ :=
    (le_inv_comm₀ (by positivity) hεpos).2 <| (min_le_right _ _).trans_eq
      (by rw [Real.exp_neg, div_eq_mul_inv, mul_inv, mul_comm])
  linarith [Real.exp_pos ((N : ℝ) ^ σ₁)]

/-! ### 4. Analytic-to-Semialgebraic LDT Reduction -/

private lemma card_latticeBox (d N : ℕ) : (latticeBox d N).card = (2 * N + 1) ^ d := by
  rw [latticeBox_def, Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; congr 1; omega

private lemma card_coe_finset {α : Type*} (Q : Finset α) :
    Fintype.card (Q : Set α) = Q.card := by classical simp

private lemma bddAbove_abs_ite_finset {α : Type*} [DecidableEq α] (s : Finset α) (g : α → ℝ) :
    BddAbove (Set.range fun n ↦ |if n ∈ s then g n else 0|) := by classical
  let t := insert (0 : ℝ) (s.image fun n ↦ |g n|); refine ⟨t.max' (Finset.insert_nonempty _ _), ?_⟩
  rintro _ ⟨n, rfl⟩; by_cases hn : n ∈ s
  · simp only [hn, ↓reduceIte]
    exact Finset.le_max' t _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨n, hn, rfl⟩))
  · simp only [hn, ↓reduceIte, abs_zero]; exact Finset.le_max' t _ (Finset.mem_insert_self _ _)

private lemma lp_sum_norm_sq_eq {ι : Type*} [Fintype ι] (u : lp (fun _ : ι ↦ ℂ) 2) :
    ∑ i : ι, ‖u i‖ ^ 2 = ‖u‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, tsum_fintype] using
    (lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) u).symm

/-- Resolvent norm and difference bounds under a small potential perturbation on `Q`. -/
lemma greenOp_perturbation_bounds {d : ℕ} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    {V₁ V₂ : (Fin d → ℤ) → ℝ} (hV₁ : BddAbove (Set.range fun n ↦ |V₁ n|))
    (hV₂ : BddAbove (Set.range fun n ↦ |V₂ n|)) (Q : Finset (Fin d → ℤ)) {z : ℂ} (hz : z.im ≠ 0)
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (h1 : ‖greenOp (longRangeOp A V₁) (Q : Set (Fin d → ℤ)) z‖ ≤ M)
    (hclose : ∀ n ∈ Q, |V₂ n - V₁ n| ≤ δ) (hsmall : δ * M ≤ 1 / 2) :
    ‖greenOp (longRangeOp A V₂) (Q : Set (Fin d → ℤ)) z‖ ≤ 2 * M ∧
      ‖greenOp (longRangeOp A V₂) (Q : Set (Fin d → ℤ)) z -
        greenOp (longRangeOp A V₁) (Q : Set (Fin d → ℤ)) z‖ ≤ 2 * M ^ 2 * δ := by
  let Qs := (Q : Set (Fin d → ℤ))
  let T₁ := restrictedOp (longRangeOp A V₁) Qs; let T₂ := restrictedOp (longRangeOp A V₂) Qs
  have hdiff : ‖T₂ - T₁‖ ≤ δ := by
    refine ContinuousLinearMap.opNorm_le_bound _ hδ fun u ↦
      lp.norm_le_of_forall_sum_le (by norm_num) (mul_nonneg hδ (norm_nonneg u)) fun s ↦ ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hterm : ∀ x ∈ s, ‖((T₂ - T₁) u) x‖ ^ 2 ≤ δ ^ 2 * ‖u x‖ ^ 2 := fun x _ ↦ by
      rw [show ((T₂ - T₁) u) x = ((V₂ x.1 - V₁ x.1 : ℝ) : ℂ) * u x by
        rw [sub_apply, lp.coeFn_sub, Pi.sub_apply, restrictedOp_apply, restrictedOp_apply,
          latticeRestriction_apply, latticeRestriction_apply, longRangeOp_apply hA hV₂,
          longRangeOp_apply hA hV₁, latticeSubspaceIncl_apply_of_mem _ x.2]; push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (hclose x.1 (Finset.mem_coe.1 x.2)) 2) (sq_nonneg _)
    have hu2 : ∑ x ∈ s, ‖u x‖ ^ 2 ≤ ‖u‖ ^ 2 :=
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq (lp_sum_norm_sq_eq u)
    exact ((Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum ..).symm).trans
      ((mul_le_mul_of_nonneg_left hu2 (sq_nonneg δ)).trans_eq (mul_pow δ ‖u‖ 2).symm)
  have hT₁ := isSelfAdjoint_restrictedOp (isSelfAdjoint_longRangeOp hA V₁) Qs
  have hT₂ := isSelfAdjoint_restrictedOp (isSelfAdjoint_longRangeOp hA V₂) Qs
  simp only [greenOp_def] at h1 ⊢
  have hdiff_le : ‖saResolvent T₂ z - saResolvent T₁ z‖ ≤ ‖saResolvent T₂ z‖ * δ * M := by
    rw [saResolvent_sub_saResolvent_op hT₂ hT₁ hz]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (by rwa [norm_sub_rev]) (norm_nonneg _)) h1
        (norm_nonneg _) (mul_nonneg (norm_nonneg _) hδ))
  have hR₂ : ‖saResolvent T₂ z‖ ≤ 2 * M := by
    have htri := norm_add_le (saResolvent T₁ z) (saResolvent T₂ z - saResolvent T₁ z)
    rw [add_sub_cancel] at htri
    have hhalf := mul_le_mul_of_nonneg_right hsmall (norm_nonneg (saResolvent T₂ z))
    linarith
  exact ⟨hR₂, hdiff_le.trans <| (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hR₂ hδ) hM).trans_eq (by ring)⟩

/-- Matrix-entry perturbation of Green's function is bounded by the Green-operator difference. -/
lemma norm_greenEntry_sub_le_norm_greenOp_sub {d : ℕ}
    (H₁ H₂ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (Λ : Set (Fin d → ℤ)) (z : ℂ) {a c : Fin d → ℤ} (ha : a ∈ Λ) (hc : c ∈ Λ) :
    ‖greenEntry H₁ Λ z a c - greenEntry H₂ Λ z a c‖ ≤ ‖greenOp H₁ Λ z - greenOp H₂ Λ z‖ := by
  classical
  rw [greenEntry_apply_of_mem _ _ ha hc, greenEntry_apply_of_mem _ _ ha hc]
  let e : lp (fun _ : Λ ↦ ℂ) 2 := lp.single 2 ⟨c, hc⟩ 1
  change ‖((greenOp H₁ Λ z - greenOp H₂ Λ z) e) ⟨a, ha⟩‖ ≤ _
  exact (lp.norm_apply_le_norm (by norm_num) _ _).trans (((greenOp H₁ Λ z -
    greenOp H₂ Λ z).le_opNorm e).trans_eq
      (by rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, mul_one]))

/-- Squared Hilbert–Schmidt norm of a bounded linear operator on `ℓ²(Q)`. -/
def hilbertSchmidtSq {d : ℕ} (Q : Finset (Fin d → ℤ))
    (T : lp (fun _ : (Q : Set (Fin d → ℤ)) ↦ ℂ) 2 →L[ℂ]
      lp (fun _ : (Q : Set (Fin d → ℤ)) ↦ ℂ) 2) : ℝ := by classical
  exact ∑ a : (Q : Set (Fin d → ℤ)), ∑ b : (Q : Set (Fin d → ℤ)),
    ‖T (lp.single (E := fun _ : (Q : Set (Fin d → ℤ)) ↦ ℂ) 2 b 1) a‖ ^ 2

/-- The squared operator norm on `ℓ²(Q)` is bounded above by `hilbertSchmidtSq Q T`. -/
lemma opNorm_sq_le_hilbertSchmidt {d : ℕ} (Q : Finset (Fin d → ℤ))
    (T : lp (fun _ : (Q : Set (Fin d → ℤ)) ↦ ℂ) 2 →L[ℂ]
      lp (fun _ : (Q : Set (Fin d → ℤ)) ↦ ℂ) 2) : ‖T‖ ^ 2 ≤ hilbertSchmidtSq Q T := by classical
  let Qs := (Q : Set (Fin d → ℤ)); let HS : ℝ := Real.sqrt (hilbertSchmidtSq Q T)
  have hHS_sq : HS ^ 2 = hilbertSchmidtSq Q T := Real.sq_sqrt
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hle : ‖T‖ ≤ HS := ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦ by
    have hu_exp : u = ∑ b : Qs, u b • lp.single (E := fun _ : Qs ↦ ℂ) 2 b 1 := by
      ext a; rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single a (fun b _ hba ↦ by
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply_ne _ _ _ hba.symm, mul_zero])
        (by simp)]; simp
    refine lp.norm_le_of_forall_sum_le (by norm_num)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u)) fun s ↦ ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hrow (a : Qs) : ‖T u a‖ ^ 2 ≤
        (∑ b : Qs, ‖T (lp.single (E := fun _ : Qs ↦ ℂ) 2 b 1) a‖ ^ 2) * ‖u‖ ^ 2 := by
      rw [show T u a = ∑ b : Qs, u b * T (lp.single (E := fun _ : Qs ↦ ℂ) 2 b 1) a by
        conv_lhs => rw [hu_exp]
        rw [map_sum, lp.coeFn_sum, Finset.sum_apply]; exact Finset.sum_congr rfl fun b _ ↦ by
          rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]]
      have htri : ‖∑ b : Qs, u b * T (lp.single (E := fun _ : Qs ↦ ℂ) 2 b 1) a‖ ≤
          ∑ b : Qs, ‖T (lp.single (E := fun _ : Qs ↦ ℂ) 2 b 1) a‖ * ‖u b‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ by rw [norm_mul, mul_comm])
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
        ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq (by rw [lp_sum_norm_sq_eq u]))
    exact ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans
      (Finset.sum_le_sum fun a _ ↦ hrow a)).trans_eq (by
        rw [← Finset.sum_mul, mul_pow, hHS_sq]; rfl)
  exact (pow_le_pow_left₀ (norm_nonneg T) hle 2).trans_eq hHS_sq

/-- `hilbertSchmidtSq Q T` is bounded above by `(|Q| · ‖T‖)^2`. -/
lemma hilbertSchmidt_le_card_mul_opNorm {d : ℕ} (Q : Finset (Fin d → ℤ))
    (T : lp (fun _ : (Q : Set (Fin d → ℤ)) ↦ ℂ) 2 →L[ℂ]
      lp (fun _ : (Q : Set (Fin d → ℤ)) ↦ ℂ) 2) :
    hilbertSchmidtSq Q T ≤ (Q.card : ℝ) ^ 2 * ‖T‖ ^ 2 := by classical
  let Qs := (Q : Set (Fin d → ℤ))
  have hentry (a b : Qs) : ‖T (lp.single (E := fun _ : Qs ↦ ℂ) 2 b 1) a‖ ≤ ‖T‖ :=
    (lp.norm_apply_le_norm (by norm_num) _ _).trans ((T.le_opNorm _).trans_eq
      (by rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, mul_one]))
  exact (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (hentry a b) 2).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Qs, card_coe_finset]; ring)

private lemma greenMat_cramer_identity {d : ℕ} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    {V : (Fin d → ℤ) → ℝ} (hV : BddAbove (Set.range fun n ↦ |V n|))
    (Q : Finset (Fin d → ℤ)) {z : ℂ} (hz : z.im ≠ 0) :
    let Qs := (Q : Set (Fin d → ℤ))
    let M : Matrix Qs Qs ℂ := fun a b ↦ A a.1 b.1 + if a = b then (V a.1 : ℂ) - z else 0
    M.det ≠ 0 ∧ ∀ a b : Qs,
      M.det * (greenOp (longRangeOp A V) Qs z (lp.single (E := fun _ : Qs ↦ ℂ) 2 b 1) a) =
        M.adjugate a b := by classical
  intro Qs M; let Gmat : Matrix Qs Qs ℂ := fun a b ↦
    greenOp (longRangeOp A V) Qs z (lp.single (E := fun _ : Qs ↦ ℂ) 2 b 1) a
  have hMG : M * Gmat = 1 := by
    ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
    let u := greenOp (longRangeOp A V) Qs z (lp.single (E := fun _ : Qs ↦ ℂ) 2 b 1)
    have hres := congrArg (fun f : lp (fun _ : Qs ↦ ℂ) 2 ↦ f a)
      (sub_apply_saResolvent (isSelfAdjoint_restrictedOp (isSelfAdjoint_longRangeOp hA V) Qs) hz
        (lp.single (E := fun _ : Qs ↦ ℂ) 2 b 1))
    rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, lp.coeFn_sub, Pi.sub_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, restrictedOp_apply, latticeRestriction_apply,
      longRangeOp_apply hA hV, latticeSubspaceIncl_apply_of_mem _ a.2, Subtype.eta,
      ← greenOp_def] at hres
    have htsum_eq : ∑' n' : Fin d → ℤ, A a.1 n' * latticeSubspaceIncl Qs u n' =
        ∑ c : Qs, A a.1 c.1 * u c := by
      rw [show (fun n' : Fin d → ℤ ↦ A a.1 n' * latticeSubspaceIncl Qs u n') =
          Qs.indicator (fun n' ↦ A a.1 n' * latticeSubspaceIncl Qs u n') by
        ext n'; by_cases hn' : n' ∈ Qs
        · rw [Set.indicator_of_mem hn']
        · rw [Set.indicator_of_notMem hn', latticeSubspaceIncl_apply_of_notMem _ hn', mul_zero],
        ← tsum_subtype, tsum_fintype]
      exact Finset.sum_congr rfl fun c _ ↦ by rw [latticeSubspaceIncl_apply_of_mem _ c.2]
    have hsum_M : ∑ c : Qs, M a c * Gmat c b =
        (∑ c : Qs, A a.1 c.1 * u c) + ((V a.1 : ℂ) - z) * u a := by
      simp only [M, Gmat, u, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hsing : lp.single (E := fun _ : Qs ↦ ℂ) 2 b (1 : ℂ) a = if a = b then 1 else 0 := by
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    rw [hsum_M, ← htsum_eq, ← hsing, ← hres]; ring
  refine ⟨fun h0 ↦ zero_ne_one <| by
      have h1 := congrArg Matrix.det hMG; rwa [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1,
    fun a b ↦ congrFun (congrFun (by
      rw [show M.det • Gmat = (M.det • (1 : Matrix Qs Qs ℂ)) * Gmat by simp,
        ← Matrix.adjugate_mul, Matrix.mul_assoc, hMG, Matrix.mul_one] :
      M.det • Gmat = M.adjugate) a) b⟩

private def mapCoeffReal {b : ℕ} (L : ℂ →ₗ[ℝ] ℝ) (q : MvPolynomial (Fin b) ℂ) :
    MvPolynomial (Fin b) ℝ := ∑ s ∈ q.support, MvPolynomial.monomial s (L (q.coeff s))

private def normSqPoly {b : ℕ} (q : MvPolynomial (Fin b) ℂ) : MvPolynomial (Fin b) ℝ :=
  (mapCoeffReal Complex.reCLM.toLinearMap q) ^ 2 + (mapCoeffReal Complex.imCLM.toLinearMap q) ^ 2

private lemma eval_mapCoeffReal {b : ℕ} (L : ℂ →ₗ[ℝ] ℝ) (q : MvPolynomial (Fin b) ℂ)
    (x : Fin b → ℝ) :
    MvPolynomial.eval x (mapCoeffReal L q) = L (MvPolynomial.aeval (fun i ↦ (x i : ℂ)) q) := by
  dsimp only [mapCoeffReal]; conv_rhs => rw [q.as_sum]
  simp only [map_sum, MvPolynomial.eval_monomial, MvPolynomial.aeval_monomial]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hp : (∏ i ∈ s.support, ((x i : ℂ)) ^ s i) = ((∏ i ∈ s.support, x i ^ s i : ℝ) : ℂ) := by
    push_cast; rfl
  change L (q.coeff s) * (∏ i ∈ s.support, x i ^ s i) =
    L (q.coeff s * (∏ i ∈ s.support, ((x i : ℂ)) ^ s i))
  rw [hp, mul_comm (q.coeff s), ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]

private lemma eval_normSqPoly {b : ℕ} (q : MvPolynomial (Fin b) ℂ) (x : Fin b → ℝ) :
    MvPolynomial.eval x (normSqPoly q) = ‖MvPolynomial.aeval (fun i ↦ (x i : ℂ)) q‖ ^ 2 := by
  dsimp only [normSqPoly]; rw [map_add, map_pow, map_pow, eval_mapCoeffReal, eval_mapCoeffReal,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  change (MvPolynomial.aeval (fun i ↦ (x i : ℂ)) q).re ^ 2 +
    (MvPolynomial.aeval (fun i ↦ (x i : ℂ)) q).im ^ 2 = _; ring

private lemma totalDegree_normSqPoly_le {b : ℕ} (q : MvPolynomial (Fin b) ℂ) :
    (normSqPoly q).totalDegree ≤ 2 * q.totalDegree := by
  have hL (L : ℂ →ₗ[ℝ] ℝ) : (mapCoeffReal L q).totalDegree ≤ q.totalDegree :=
    (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦
      (MvPolynomial.totalDegree_monomial_le s _).trans (MvPolynomial.le_totalDegree hs))
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le
    ((MvPolynomial.totalDegree_pow _ 2).trans (Nat.mul_le_mul_left 2 (hL _)))
    ((MvPolynomial.totalDegree_pow _ 2).trans (Nat.mul_le_mul_left 2 (hL _))))

private lemma totalDegree_map_le {b : ℕ} (f : ℝ →+* ℂ) (p : MvPolynomial (Fin b) ℝ) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum]; rw [map_sum]
  exact (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ by
    rw [MvPolynomial.map_monomial]
    exact (MvPolynomial.totalDegree_monomial_le s _).trans (MvPolynomial.le_totalDegree hs))

private lemma totalDegree_bind₁_le {b d_orb : ℕ} (g : Fin b → MvPolynomial (Fin b) ℝ)
    (hg : ∀ i, (g i).totalDegree ≤ d_orb) (p : MvPolynomial (Fin b) ℝ) :
    (MvPolynomial.bind₁ g p).totalDegree ≤ d_orb * p.totalDegree := by
  conv_lhs => rw [p.as_sum]; rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  rw [MvPolynomial.bind₁_monomial]; refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  change (∏ i ∈ m.support, g i ^ m i).totalDegree ≤ d_orb * p.totalDegree
  exact (MvPolynomial.totalDegree_finsetProd _ _).trans <|
    ((Finset.sum_le_sum fun i _ ↦ (MvPolynomial.totalDegree_pow (g i) (m i)).trans
      (Nat.mul_le_mul_left (m i) (hg i))).trans_eq (Finset.sum_mul ..).symm).trans
      ((Nat.mul_le_mul_right d_orb (MvPolynomial.le_totalDegree hm)).trans_eq (Nat.mul_comm _ _))

private lemma totalDegree_det_le {b : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial (Fin b) ℂ)) {D : ℕ} (hM : ∀ i j, (M i j).totalDegree ≤ D) :
    M.det.totalDegree ≤ Fintype.card ι * D := by
  rw [Matrix.det_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ ↦ ?_)
  have hsmul : ((Equiv.Perm.sign σ : ℤ) • ∏ i : ι, M (σ i) i).totalDegree ≤
      (∏ i : ι, M (σ i) i).totalDegree := by
    rw [show (Equiv.Perm.sign σ : ℤ) • ∏ i : ι, M (σ i) i =
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : ι, M (σ i) i by
        rw [zsmul_eq_mul, MvPolynomial.C_eq_algebraMap, map_intCast]]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add])
  exact hsmul.trans ((MvPolynomial.totalDegree_finsetProd _ _).trans <|
    (Finset.sum_le_sum fun i _ ↦ hM (σ i) i).trans_eq (by simp))

private lemma totalDegree_adjugate_le {b : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial (Fin b) ℂ)) {D : ℕ} (hM : ∀ i j, (M i j).totalDegree ≤ D)
    (a c : ι) : (M.adjugate a c).totalDegree ≤ Fintype.card ι * D := by
  rw [Matrix.adjugate_apply]; refine totalDegree_det_le _ fun i j ↦ ?_
  by_cases hi : i = c
  · subst hi; simp only [Matrix.updateRow_self]; by_cases hja : j = a <;> simp [hja]
  · rw [Matrix.updateRow_ne hi]; exact hM i j

private lemma isSemialgebraicOfDegree_unitCube_inter_iUnion_le {b k D : ℕ}
    (F : Fin k → MvPolynomial (Fin b) ℝ) (hdeg : ∀ j, (F j).totalDegree ≤ D) :
    MvPolynomial.IsSemialgebraicOfDegree b ((2 * b + k) * max 1 D)
      ((Set.univ.pi fun _ : Fin b ↦ Set.Icc (0 : ℝ) 1) ∩
        ⋃ j : Fin k, {x : Fin b → ℝ | MvPolynomial.eval x (F j) ≤ 0}) := by
  let P_cube (ℓ : Fin (2 * b)) : MvPolynomial (Fin b) ℝ :=
    if h : ℓ.1 < b then MvPolynomial.X ⟨ℓ.1, h⟩ else MvPolynomial.X ⟨ℓ.1 - b, by omega⟩ - 1
  let P : Fin (2 * b + k) → MvPolynomial (Fin b) ℝ := Fin.addCases P_cube F
  let cl (j : Fin k) : Finset (Fin (2 * b + k)) :=
    insert (Fin.natAdd (2 * b) j) ((Finset.univ : Finset (Fin (2 * b))).map (Fin.castAddEmb k))
  let cd : Fin k → Fin (2 * b + k) → MvPolynomial.WeakSignCond := fun _ ↦
    Fin.addCases (fun ℓ ↦ if ℓ.1 < b then .geZero else .leZero) (fun _ ↦ .leZero)
  refine ⟨2 * b + k, max 1 D, k, P, cl, cd, le_rfl, fun ℓ ↦ ?_, ?_⟩
  · refine Fin.addCases (motive := fun ℓ ↦ (P ℓ).totalDegree ≤ max 1 D) (fun ℓ₀ ↦ ?_) (fun j ↦ ?_) ℓ
    · simp only [P, Fin.addCases_left, P_cube]; split_ifs
      · exact (by simp : (MvPolynomial.X _ : MvPolynomial (Fin b) ℝ).totalDegree ≤ 1).trans
          (le_max_left 1 D)
      · exact ((MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp))).trans
          (le_max_left 1 D)
    · simp only [P, Fin.addCases_right]; exact (hdeg j).trans (le_max_right 1 D)
  · ext x; simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies,
      Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hcube, j, hj⟩ ↦ ⟨j, fun ℓ hℓ ↦ ?_⟩, fun ⟨j, hj⟩ ↦ ⟨fun i ↦ ?_, j, ?_⟩⟩
    · rcases Finset.mem_insert.1 hℓ with rfl | hmem
      · simpa [P, cd] using hj
      · obtain ⟨ℓ₀, -, rfl⟩ := Finset.mem_map.1 hmem
        simp only [P, cd, Fin.castAddEmb_apply, Fin.addCases_left, P_cube]; split_ifs with hlt
        · simpa using (hcube ⟨ℓ₀.1, hlt⟩).1
        · simpa [sub_nonpos] using (hcube ⟨ℓ₀.1 - b, by omega⟩).2
    · have hcast (ℓ₀ : Fin (2 * b)) :
          (if ℓ₀.1 < b then MvPolynomial.WeakSignCond.geZero else .leZero).eval
            (MvPolynomial.eval x (P_cube ℓ₀)) := by
        have h := hj (Fin.castAdd k ℓ₀)
          (Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨ℓ₀, Finset.mem_univ _, rfl⟩))
        rwa [show P (Fin.castAdd k ℓ₀) = P_cube ℓ₀ from Fin.addCases_left ..,
          show cd j (Fin.castAdd k ℓ₀) = (if ℓ₀.1 < b then .geZero else .leZero) from
            Fin.addCases_left ..] at h
      have h1 := hcast ⟨i.1, by omega⟩; have h2 := hcast ⟨i.1 + b, by omega⟩
      have hlt : i.1 < b := i.2; have hge : ¬ (i.1 + b < b) := by omega
      exact ⟨by simpa [P_cube, hlt] using h1,
        by simpa [P_cube, hge, Nat.add_sub_cancel, sub_nonpos] using h2⟩
    · simpa [P, cd] using hj (Fin.natAdd (2 * b) j) (Finset.mem_insert_self _ _)

/-- Periodic `ℤ^b`-shifts of `X ⊆ [0, 1]^b` intersect `[0, 1]^b` in measure at most `volume X`. -/
lemma volume_periodicShiftBadSet_le {b : ℕ} {X : Set (Fin b → ℝ)}
    (hX : X ⊆ Set.univ.pi fun _ : Fin b ↦ Set.Icc (0 : ℝ) 1) :
    volume {x : Fin b → ℝ | x ∈ (Set.univ.pi fun _ : Fin b ↦ Set.Icc (0 : ℝ) 1) ∧
      ∃ k : Fin b → ℤ, (fun i ↦ x i - (k i : ℝ)) ∈ X} ≤ volume X := by
  let cube : Set (Fin b → ℝ) := Set.univ.pi fun _ : Fin b ↦ Set.Icc (0 : ℝ) 1
  let face (i : Fin b) (c : ℝ) : Set (Fin b → ℝ) :=
    Set.univ.pi (Function.update (fun _ : Fin b ↦ Set.Icc (0 : ℝ) 1) i {c})
  have hface0 (i : Fin b) (c : ℝ) : volume (face i c) = 0 := by
    rw [MeasureTheory.volume_pi_pi]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  let bdry : Set (Fin b → ℝ) := ⋃ i : Fin b, (face i 0 ∪ face i 1)
  have hbdry0 : volume bdry = 0 := le_antisymm ((measure_iUnion_le _).trans <| by
    have h0 (i : Fin b) : volume (face i 0 ∪ face i 1) = 0 := le_antisymm
      ((measure_union_le _ _).trans_eq (by rw [hface0 i 0, hface0 i 1, add_zero])) bot_le
    simp [h0]) bot_le
  have hsub : {x : Fin b → ℝ | x ∈ cube ∧ ∃ k : Fin b → ℤ, (fun i ↦ x i - (k i : ℝ)) ∈ X} ⊆
      X ∪ bdry := by
    rintro x ⟨hxcube, k, hkX⟩; by_cases hbd : x ∈ bdry
    · exact Or.inr hbd
    · refine Or.inl ?_
      have hxIoo (i : Fin b) : x i ∈ Set.Ioo (0 : ℝ) 1 := by
        have hmem_face (c : ℝ) (hc : x i = c) : x ∈ face i c := fun j _ ↦ by
          by_cases hji : j = i
          · subst hji; simp [hc]
          · simp [Function.update_of_ne hji, hxcube j trivial]
        exact ⟨lt_of_le_of_ne (hxcube i trivial).1 fun h0 ↦
            hbd (Set.mem_iUnion.2 ⟨i, Or.inl (hmem_face 0 h0.symm)⟩),
          lt_of_le_of_ne (hxcube i trivial).2 fun h1 ↦
            hbd (Set.mem_iUnion.2 ⟨i, Or.inr (hmem_face 1 h1)⟩)⟩
      have hk0 := int_shift_eq_zero_of_mem_Ioo_Icc hxIoo fun i ↦ hX hkX i trivial
      subst hk0; simpa using hkX
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hbdry0, add_zero]))

private lemma exists_threshold_semialgebraic_ldt (d : ℕ) {σ₁ c₂ : ℝ} (hσ₁ : 0 < σ₁)
    (hσ₁lt : σ₁ < 1) (hc₂ : 0 < c₂) :
    let σ₁' := (1 + σ₁) / 2
    ∃ N_as : ℕ, 1 ≤ N_as ∧ ∀ N : ℕ, N_as ≤ N →
      2 * (N : ℝ) ^ σ₁' + 2 ≤ (N : ℝ) ∧
      4 * ((2 * (N : ℝ) + 1) ^ d) * Real.exp ((N : ℝ) ^ σ₁) < Real.exp ((N : ℝ) ^ σ₁') ∧
      (5 / 4 : ℝ) * Real.exp (-(c₂ / 2) * ((N : ℝ) / 10)) < 1 / 2 := by
  intro σ₁'; have hσ₁'_pos : 0 < σ₁' := by dsimp only [σ₁']; linarith
  have hgap1 : 0 < 1 - σ₁' := by dsimp only [σ₁']; linarith
  have hgap2 : 0 < σ₁' - σ₁ := by dsimp only [σ₁']; linarith
  let k : ℕ := Nat.ceil (((d : ℝ) + 1) / σ₁') + 1; have hk_ge : (d : ℝ) + 1 ≤ (k : ℝ) * σ₁' :=
    (div_le_iff₀ hσ₁'_pos).1 ((Nat.le_ceil _).trans (by dsimp only [k]; push_cast; linarith))
  let M_poly : ℝ := 4 * (3 : ℝ) ^ d * (2 : ℝ) ^ k * (k.factorial : ℝ) + 1
  let N_a := max 4 (Nat.ceil ((4 : ℝ) ^ (1 / (1 - σ₁'))))
  let N_b := max 1 (Nat.ceil ((2 : ℝ) ^ (1 / (σ₁' - σ₁))))
  let N_c := Nat.ceil M_poly + 1; let N_d := Nat.ceil ((20 / c₂) * Real.log 3) + 1
  refine ⟨max (max N_a N_b) (max N_c N_d), le_trans (by omega : 1 ≤ N_a)
    (le_trans (le_max_left _ _) (le_max_left _ _)), fun N hN ↦ ?_⟩
  simp only [N_a, N_b, max_le_iff] at hN; obtain ⟨⟨⟨hNa1, hNa2⟩, ⟨_, hNb2⟩⟩, ⟨hNc, hNd⟩⟩ := hN
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNa1
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hrpow (a e : ℝ) (ha : 0 ≤ a) (he : 0 < e) (hle : (Nat.ceil (a ^ (1 / e)) : ℝ) ≤ (N : ℝ)) :
      a ≤ (N : ℝ) ^ e := by
    have h2 := Real.rpow_le_rpow (by positivity) ((Nat.le_ceil _).trans hle) he.le
    rwa [← Real.rpow_mul ha, one_div_mul_cancel he.ne', Real.rpow_one] at h2
  refine ⟨?_, ?_, ?_⟩
  · have h4le := hrpow 4 (1 - σ₁') (by norm_num) hgap1 (by exact_mod_cast hNa2)
    linarith [(mul_le_mul_of_nonneg_right h4le (Real.rpow_pos_of_pos hNpos _).le).trans_eq
      (by rw [← Real.rpow_add hNpos, sub_add_cancel, Real.rpow_one])]
  · have h2le := hrpow 2 (σ₁' - σ₁) (by norm_num) hgap2 (by exact_mod_cast hNb2)
    have hdiff_ge : (N : ℝ) ^ σ₁' / 2 ≤ (N : ℝ) ^ σ₁' - (N : ℝ) ^ σ₁ := by
      linarith [(mul_le_mul_of_nonneg_right h2le (Real.rpow_pos_of_pos hNpos _).le).trans_eq
        (by rw [← Real.rpow_add hNpos, sub_add_cancel])]
    have hM_lt : M_poly < (N : ℝ) := by
      have : (Nat.ceil M_poly : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hNc
      linarith [Nat.le_ceil M_poly]
    have hpow_le : (2 * (N : ℝ) + 1) ^ d ≤ (3 : ℝ) ^ d * (N : ℝ) ^ d := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) d
    have hstep : 4 * ((3 : ℝ) ^ d * (N : ℝ) ^ d) < ((N : ℝ) ^ σ₁' / 2) ^ k / (k.factorial : ℝ) := by
      rw [div_pow, div_div, lt_div_iff₀ (by positivity)]
      exact (by ring : 4 * ((3 : ℝ) ^ d * (N : ℝ) ^ d) * ((2 : ℝ) ^ k * (k.factorial : ℝ)) =
        (4 * (3 : ℝ) ^ d * (2 : ℝ) ^ k * (k.factorial : ℝ)) * (N : ℝ) ^ d).trans_lt <|
        (mul_lt_mul_of_pos_right (by dsimp only [M_poly] at hM_lt; linarith)
          (pow_pos hNpos d)).trans_le ((by rw [Real.rpow_add hNpos, Real.rpow_natCast,
            Real.rpow_one, mul_comm] : (N : ℝ) * (N : ℝ) ^ d = (N : ℝ) ^ ((d : ℝ) + 1)).trans_le <|
          by rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, mul_comm]
             exact Real.rpow_le_rpow_of_exponent_le (by linarith) hk_ge)
    have hexp_dom := ((mul_le_mul_of_nonneg_left hpow_le (by norm_num)).trans_lt hstep).trans_le
      (Real.pow_div_factorial_le_exp _ (by positivity) k)
    exact ((mul_lt_mul_of_pos_right hexp_dom (Real.exp_pos _)).trans_eq
      (Real.exp_add _ _).symm).trans_le (Real.exp_le_exp.2 (by linarith))
  · have hlog3_lt : Real.log 3 < (c₂ / 2) * ((N : ℝ) / 10) := by
      have h2 : (Nat.ceil ((20 / c₂) * Real.log 3) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hNd
      have hmul := mul_lt_mul_of_pos_left
        (by linarith [Nat.le_ceil ((20 / c₂) * Real.log 3)] : (20 / c₂) * Real.log 3 < (N : ℝ))
        (by positivity : 0 < c₂ / 20)
      rw [show (c₂ / 20) * ((20 / c₂) * Real.log 3) = Real.log 3 by field_simp [hc₂.ne'],
        show (c₂ / 20) * (N : ℝ) = (c₂ / 2) * ((N : ℝ) / 10) by ring] at hmul; exact hmul
    have hexp_lt : Real.exp (-(c₂ / 2) * ((N : ℝ) / 10)) < 1 / 3 := by
      rw [show -(c₂ / 2) * ((N : ℝ) / 10) = -((c₂ / 2) * ((N : ℝ) / 10)) by ring, Real.exp_neg,
        one_div, inv_lt_inv₀ (Real.exp_pos _) (by norm_num)]
      simpa [Real.exp_log (by norm_num : (0 : ℝ) < 3)] using Real.exp_lt_exp.2 hlog3_lt
    linarith

private lemma norm_sub_le_two_mul_of_mem_centered {d N : ℕ} {Q : Finset (Fin d → ℤ)}
    (hQ : Q ∈ centeredElementaryRegions d N) {a c : Fin d → ℤ} (ha : a ∈ Q) (hc : c ∈ Q) :
    ‖a - c‖ ≤ 2 * (N : ℝ) := (norm_sub_le a c).trans <| by
  have hQsub := subset_latticeBox_of_mem_centeredElementaryRegions hQ
  linarith [mem_latticeBox_iff_norm_le.1 (hQsub ha), mem_latticeBox_iff_norm_le.1 (hQsub hc)]

/-- Degree-bounded semialgebraic bad set for a polynomial potential on `latticeBox d N`. -/
lemma exists_semialgebraic_badSet_for_approx {d b N D_N : ℕ} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    (vtildePoly : (Fin d → ℤ) → MvPolynomial (Fin b) ℝ)
    (hvdeg : ∀ n ∈ latticeBox d N, (vtildePoly n).totalDegree ≤ D_N)
    (z : ℂ) (hzim : z.im ≠ 0) (M_mid : ℝ) (θ_mid : (Fin d → ℤ) → (Fin d → ℤ) → ℝ)
    (hθpos : ∀ a c, 0 ≤ θ_mid a c) :
    let cube : Set (Fin b → ℝ) := Set.univ.pi fun _ : Fin b ↦ Set.Icc (0 : ℝ) 1
    let vtilde : (Fin b → ℝ) → (Fin d → ℤ) → ℝ := fun x n ↦
      if n ∈ latticeBox d N then MvPolynomial.eval x (vtildePoly n) else 0
    ∃ S ⊆ cube, MvPolynomial.IsSemialgebraicOfDegree b
        ((2 * b + (3 ^ d + 1) * (1 + 3 ^ (2 * d) * (N + 1) ^ (2 * d))) *
          max 1 (2 * (3 ^ d * (N + 1) ^ d) * D_N)) S ∧
      ∀ x ∈ cube, x ∈ S ↔ ∃ Q ∈ centeredElementaryRegions d N,
        M_mid ^ 2 ≤ hilbertSchmidtSq Q (greenOp (longRangeOp A (vtilde x)) (Q : Set (Fin d → ℤ)) z)
        ∨ ∃ a ∈ Q, ∃ c ∈ Q, (N : ℝ) / 10 ≤ ‖a - c‖ ∧
          θ_mid a c ≤ ‖greenEntry (longRangeOp A (vtilde x)) (Q : Set (Fin d → ℤ)) z a c‖ := by
  classical
  intro cube vtilde
  let Qs (Q : Finset (Fin d → ℤ)) := (Q : Set (Fin d → ℤ)); let H x := longRangeOp A (vtilde x)
  have hvtilde_bdd (x) : BddAbove (Set.range fun n ↦ |vtilde x n|) :=
    bddAbove_abs_ite_finset (latticeBox d N) fun n ↦ MvPolynomial.eval x (vtildePoly n)
  have hQ_card : ∀ Q ∈ centeredElementaryRegions d N, Q.card ≤ 3 ^ d * (N + 1) ^ d := fun Q hQ ↦
    ((Finset.card_le_card (subset_latticeBox_of_mem_centeredElementaryRegions hQ)).trans_eq
      (card_latticeBox d N)).trans ((Nat.pow_le_pow_left (by omega) d).trans_eq (Nat.mul_pow ..))
  let M_poly (Q : Finset (Fin d → ℤ)) : Matrix (Qs Q) (Qs Q) (MvPolynomial (Fin b) ℂ) := fun a c ↦
    MvPolynomial.C (A a.1 c.1) +
      if a = c then MvPolynomial.map Complex.ofRealHom (vtildePoly a.1) - MvPolynomial.C z else 0
  have hM_deg : ∀ Q ∈ centeredElementaryRegions d N, ∀ a c : Qs Q,
      (M_poly Q a c).totalDegree ≤ D_N := fun Q hQ a c ↦ by
    dsimp only [M_poly]; refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    split_ifs
    · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le ((totalDegree_map_le _ _).trans
        (hvdeg a.1 (subset_latticeBox_of_mem_centeredElementaryRegions hQ a.2))) (by simp))
    · simp
  let D_poly (Q : Finset (Fin d → ℤ)) := normSqPoly (M_poly Q).det
  let N_poly (Q : Finset (Fin d → ℤ)) (a c : Qs Q) := normSqPoly ((M_poly Q).adjugate a c)
  let F_HS (Q : Finset (Fin d → ℤ)) :=
    MvPolynomial.C (M_mid ^ 2) * D_poly Q - ∑ a : Qs Q, ∑ c : Qs Q, N_poly Q a c
  let F_off (Q : Finset (Fin d → ℤ)) (a c : Qs Q) :=
    MvPolynomial.C ((θ_mid a.1 c.1) ^ 2) * D_poly Q - N_poly Q a c
  let D_max := 2 * (3 ^ d * (N + 1) ^ d) * D_N
  have hQ_mul : ∀ Q ∈ centeredElementaryRegions d N, 2 * (Fintype.card (Qs Q) * D_N) ≤ D_max :=
    fun Q hQ ↦ by rw [show Fintype.card (Qs Q) = Q.card from card_coe_finset Q, ← Nat.mul_assoc]
                  exact Nat.mul_le_mul_right D_N (Nat.mul_le_mul_left 2 (hQ_card Q hQ))
  have hD_deg : ∀ Q ∈ centeredElementaryRegions d N, (D_poly Q).totalDegree ≤ D_max := fun Q hQ ↦
    (totalDegree_normSqPoly_le _).trans
      ((Nat.mul_le_mul_left 2 (totalDegree_det_le (M_poly Q) (hM_deg Q hQ))).trans (hQ_mul Q hQ))
  have hN_deg : ∀ Q ∈ centeredElementaryRegions d N, ∀ a c : Qs Q,
      (N_poly Q a c).totalDegree ≤ D_max := fun Q hQ a c ↦ (totalDegree_normSqPoly_le _).trans
    ((Nat.mul_le_mul_left 2 (totalDegree_adjugate_le (M_poly Q) (hM_deg Q hQ) a c)).trans
      (hQ_mul Q hQ))
  let offPairs (Q : Finset (Fin d → ℤ)) : Finset (Qs Q × Qs Q) :=
    Finset.univ.filter fun p ↦ (N : ℝ) / 10 ≤ ‖p.1.1 - p.2.1‖
  let polyList : Finset (MvPolynomial (Fin b) ℝ) :=
    (centeredElementaryRegions d N).biUnion fun Q ↦
      insert (F_HS Q) ((offPairs Q).image fun p ↦ F_off Q p.1 p.2)
  have hcard_poly : polyList.card ≤ (3 ^ d + 1) * (1 + 3 ^ (2 * d) * (N + 1) ^ (2 * d)) :=
    Finset.card_biUnion_le.trans (((Finset.sum_le_sum fun Q hQ ↦ (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (((Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans_eq
        (by rw [Finset.card_univ, Fintype.card_prod, show Fintype.card (Qs Q) = Q.card from
          card_coe_finset Q, sq])).trans ((Nat.pow_le_pow_left (hQ_card Q hQ) 2).trans_eq
        (by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm d 2]))) 1)).trans_eq
      (by simp [add_comm])).trans (Nat.mul_le_mul_right _ (card_centeredElementaryRegions_le d N)))
  have hdeg_poly : ∀ p ∈ polyList, p.totalDegree ≤ D_max := by
    intro p hp; obtain ⟨Q, hQ, hpQ⟩ := Finset.mem_biUnion.1 hp
    have hCD (c : ℝ) : (MvPolynomial.C c * D_poly Q).totalDegree ≤ D_max :=
      (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_C, zero_add]; exact hD_deg Q hQ)
    rcases Finset.mem_insert.1 hpQ with rfl | himg
    · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (hCD _)
        ((MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ ↦
          (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun c _ ↦
            hN_deg Q hQ a c))))
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 himg
      exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (hCD _) (hN_deg Q hQ _ _))
  let ePoly := (Finset.equivFin polyList).symm; let F_fam (j : Fin polyList.card) := (ePoly j).1
  refine ⟨cube ∩ ⋃ j : Fin polyList.card, {x : Fin b → ℝ | MvPolynomial.eval x (F_fam j) ≤ 0},
    Set.inter_subset_left, (isSemialgebraicOfDegree_unitCube_inter_iUnion_le F_fam fun j ↦
      hdeg_poly _ (ePoly j).2).mono_degree (Nat.mul_le_mul_right _
        (Nat.add_le_add_left hcard_poly _)), fun x hx ↦ ?_⟩
  have hcramer : ∀ Q ∈ centeredElementaryRegions d N,
      0 < MvPolynomial.eval x (D_poly Q) ∧ ∀ a c : Qs Q,
        MvPolynomial.eval x (N_poly Q a c) = MvPolynomial.eval x (D_poly Q) *
          ‖greenOp (H x) (Qs Q) z (lp.single (E := fun _ : Qs Q ↦ ℂ) 2 c 1) a‖ ^ 2 := fun Q hQ ↦ by
    obtain ⟨hdet, hadj⟩ := greenMat_cramer_identity hA (hvtilde_bdd x) Q hzim
    let M_x : Matrix (Qs Q) (Qs Q) ℂ :=
      fun a c ↦ A a.1 c.1 + if a = c then (vtilde x a.1 : ℂ) - z else 0
    let ev := MvPolynomial.aeval (R := ℂ) (fun i ↦ (x i : ℂ))
    have hmap_M : (M_poly Q).map ev.toRingHom = M_x := by
      ext a c; have ha_box := subset_latticeBox_of_mem_centeredElementaryRegions hQ a.2
      change ev (M_poly Q a c) = _; dsimp only [M_poly, M_x]
      rw [map_add, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]; congr 1
      split_ifs
      · rw [map_sub, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
          show ev (MvPolynomial.map Complex.ofRealHom (vtildePoly a.1)) =
            ((MvPolynomial.eval x (vtildePoly a.1) : ℝ) : ℂ) by
            dsimp only [ev]; rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
              Algebra.algebraMap_self, RingHom.id_comp]
            exact (MvPolynomial.hom_eval₂ (vtildePoly a.1) (RingHom.id ℝ) Complex.ofRealHom x).symm,
          show vtilde x a.1 = MvPolynomial.eval x (vtildePoly a.1) from ite_eq_left ha_box]
      · simp
    have hdet_ev : ev (M_poly Q).det = M_x.det := by rw [← hmap_M]; exact ev.toRingHom.map_det _
    have hD_val : MvPolynomial.eval x (D_poly Q) = ‖ev (M_poly Q).det‖ ^ 2 := eval_normSqPoly _ x
    refine ⟨by rw [hD_val, hdet_ev]; exact sq_pos_of_pos (norm_pos_iff.2 hdet), fun a c ↦ ?_⟩
    have hadj_ev : ev ((M_poly Q).adjugate a c) = M_x.adjugate a c := by
      rw [← hmap_M]; exact congrFun (congrFun (ev.toRingHom.map_adjugate (M_poly Q)) a) c
    rw [eval_normSqPoly, hD_val, hadj_ev, ← hadj a c, norm_mul, mul_pow, hdet_ev]
  have hHS_iff : ∀ Q ∈ centeredElementaryRegions d N, MvPolynomial.eval x (F_HS Q) ≤ 0 ↔
      M_mid ^ 2 ≤ hilbertSchmidtSq Q (greenOp (H x) (Qs Q) z) := fun Q hQ ↦ by
    obtain ⟨hDpos, hNval⟩ := hcramer Q hQ
    dsimp only [F_HS, hilbertSchmidtSq]; rw [map_sub, map_mul, MvPolynomial.eval_C, map_sum,
      sub_nonpos]; simp_rw [map_sum, hNval, ← Finset.mul_sum]; rw [mul_comm (M_mid ^ 2)]
    exact mul_le_mul_iff_right₀ hDpos
  have hoff_iff : ∀ Q ∈ centeredElementaryRegions d N, ∀ a c : Qs Q,
      MvPolynomial.eval x (F_off Q a c) ≤ 0 ↔
        θ_mid a.1 c.1 ≤ ‖greenEntry (H x) (Qs Q) z a.1 c.1‖ := fun Q hQ a c ↦ by
    obtain ⟨hDpos, hNval⟩ := hcramer Q hQ; dsimp only [F_off]
    rw [map_sub, map_mul, MvPolynomial.eval_C, hNval, sub_nonpos, mul_comm ((θ_mid a.1 c.1) ^ 2),
      mul_le_mul_iff_right₀ hDpos, greenEntry_apply_of_mem _ _ a.2 c.2]
    exact ⟨fun h ↦ by have := Real.sqrt_le_sqrt h; rwa [Real.sqrt_sq (hθpos a.1 c.1),
      Real.sqrt_sq (norm_nonneg _)] at this, fun h ↦ pow_le_pow_left₀ (hθpos a.1 c.1) h 2⟩
  simp only [Set.mem_inter_iff, hx, true_and, Set.mem_iUnion, Set.mem_ofPred_eq]; constructor
  · rintro ⟨j, hj⟩; obtain ⟨Q, hQ, hpQ⟩ := Finset.mem_biUnion.1 (ePoly j).2
    rcases Finset.mem_insert.1 hpQ with hEq | himg
    · exact ⟨Q, hQ, Or.inl ((hHS_iff Q hQ).1 (by rwa [← hEq]))⟩
    · obtain ⟨⟨a, c⟩, hq, hEq⟩ := Finset.mem_image.1 himg
      exact ⟨Q, hQ, Or.inr ⟨a.1, a.2, c.1, c.2, (Finset.mem_filter.1 hq).2,
        (hoff_iff Q hQ a c).1 (hEq.symm ▸ hj)⟩⟩
  · rintro ⟨Q, hQ, hHS | ⟨a, ha, c, hc, hdist, hoff⟩⟩
    · exact ⟨ePoly.symm ⟨F_HS Q, Finset.mem_biUnion.2 ⟨Q, hQ, Finset.mem_insert_self _ _⟩⟩,
        by simpa [F_fam] using (hHS_iff Q hQ).2 hHS⟩
    · let a' : Qs Q := ⟨a, ha⟩; let c' : Qs Q := ⟨c, hc⟩
      have hmem : F_off Q a' c' ∈ polyList := Finset.mem_biUnion.2 ⟨Q, hQ, Finset.mem_insert_of_mem
        (Finset.mem_image.2 ⟨(a', c'), Finset.mem_filter.2 ⟨Finset.mem_univ _, hdist⟩, rfl⟩)⟩
      exact ⟨ePoly.symm ⟨_, hmem⟩, by simpa [F_fam] using (hoff_iff Q hQ a' c').2 hoff⟩

/-- If `Q` is `(c₂, σ₁)`-strongly good for `V` and `Vtilde` is `δ`-close to `V` on `Q`, then
`Vtilde` avoids the intermediate Hilbert–Schmidt and off-diagonal bad conditions at
`(c_new, σ_new)`. -/
lemma not_bad_approx_of_stronglyGood_of_params {d N : ℕ} {C₁ c₁ σ₁ σ_new c₂ c_new δ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    {V Vtilde : (Fin d → ℤ) → ℝ} (hV : BddAbove (Set.range fun n ↦ |V n|))
    (hVt : BddAbove (Set.range fun n ↦ |Vtilde n|)) {z : ℂ} (hz : z.im ≠ 0)
    (hN1 : 1 ≤ N) (hσ₁_le : σ₁ ≤ σ_new) (hc₂ : 0 < c₂) (hc_new_lt : c_new < c₂) (hδ0 : 0 ≤ δ)
    {Q : Finset (Fin d → ℤ)} (hQ : Q ∈ centeredElementaryRegions d N)
    (hclose : ∀ n ∈ Q, |Vtilde n - V n| ≤ δ)
    (hgood : IsStronglyGoodRegion c₂ σ₁ (longRangeOp A V) z N Q)
    (hsmall : δ * Real.exp ((N : ℝ) ^ σ₁) ≤ 1 / 2)
    (herr : 2 * (Real.exp ((N : ℝ) ^ σ_new)) ^ 2 * δ ≤
      (1 / 4 : ℝ) * Real.exp (-2 * c₂ * (N : ℝ)))
    (hExp2 : 4 * ((2 * (N : ℝ) + 1) ^ d) * Real.exp ((N : ℝ) ^ σ₁) < Real.exp ((N : ℝ) ^ σ_new))
    (hExp3 : (5 / 4 : ℝ) * Real.exp (-(c₂ - c_new) * ((N : ℝ) / 10)) < 1 / 2) :
    ¬ (((1 / 2 : ℝ) * Real.exp ((N : ℝ) ^ σ_new)) ^ 2 ≤
        hilbertSchmidtSq Q (greenOp (longRangeOp A Vtilde) (Q : Set (Fin d → ℤ)) z) ∨
      ∃ a ∈ Q, ∃ c ∈ Q, (N : ℝ) / 10 ≤ ‖a - c‖ ∧
        (1 / 2 : ℝ) * Real.exp (-c_new * ‖a - c‖) ≤
          ‖greenEntry (longRangeOp A Vtilde) (Q : Set (Fin d → ℤ)) z a c‖) := by classical
  let Qs := (Q : Set (Fin d → ℤ)); let H := longRangeOp A V; let Ht := longRangeOp A Vtilde
  obtain ⟨hgnorm, hgoff⟩ := isStronglyGoodRegion_iff.1 hgood
  obtain ⟨hGt_norm, hGt_diff⟩ := greenOp_perturbation_bounds hA hV hVt Q hz (Real.exp_pos _).le
    hδ0 hgnorm hclose hsmall
  rintro (hHS_ge | ⟨a, ha, c, hc, hdist, hoff_ge⟩)
  · have hcard : (Q.card : ℝ) ≤ (2 * (N : ℝ) + 1) ^ d := by exact_mod_cast (Finset.card_le_card
      (subset_latticeBox_of_mem_centeredElementaryRegions hQ)).trans_eq (card_latticeBox d N)
    have hprod_lt : (Q.card : ℝ) * ‖greenOp Ht Qs z‖ < (1 / 2 : ℝ) * Real.exp ((N : ℝ) ^ σ_new) :=
      (mul_le_mul hcard hGt_norm (norm_nonneg _) (by positivity)).trans_lt (by linarith)
    exact ((hilbertSchmidt_le_card_mul_opNorm Q _).trans_lt (by
      rw [← mul_pow]; exact pow_lt_pow_left₀ hprod_lt (by positivity) (by norm_num))).not_ge hHS_ge
  · have hdist_le := norm_sub_le_two_mul_of_mem_centered hQ ha hc
    have hpow : Real.exp ((N : ℝ) ^ σ₁) ≤ Real.exp ((N : ℝ) ^ σ_new) :=
      Real.exp_le_exp.2 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) hσ₁_le)
    have hdiff_e : ‖greenEntry Ht Qs z a c - greenEntry H Qs z a c‖ ≤
        (1 / 4 : ℝ) * Real.exp (-c₂ * ‖a - c‖) :=
      (((norm_greenEntry_sub_le_norm_greenOp_sub Ht H Qs z ha hc).trans hGt_diff).trans
        (by gcongr)).trans (herr.trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by norm_num)))
    have htri : ‖greenEntry Ht Qs z a c‖ ≤ (5 / 4 : ℝ) * Real.exp (-c₂ * ‖a - c‖) := by
      have h1 := norm_add_le (greenEntry H Qs z a c)
        (greenEntry Ht Qs z a c - greenEntry H Qs z a c)
      rw [add_sub_cancel] at h1; linarith [hgoff a ha c hc hdist, hdiff_e]
    exact ((htri.trans_eq (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring :
      (5 / 4 : ℝ) * Real.exp (-c₂ * ‖a - c‖) =
        ((5 / 4 : ℝ) * Real.exp (-(c₂ - c_new) * ‖a - c‖)) * Real.exp (-c_new * ‖a - c‖))).trans_lt
      <| (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by nlinarith)) (by norm_num)) (Real.exp_pos _).le).trans_lt
        (mul_lt_mul_of_pos_right hExp3 (Real.exp_pos _))).not_ge hoff_ge

/-- If `Vtilde` avoids the intermediate bad conditions at `(c_new, σ_new)` and is `δ`-close to
`V` on `Q`, then `Q` is `(c_new, σ_new)`-strongly good for `V`. -/
lemma stronglyGood_of_not_bad_approx_of_params {d N : ℕ} {C₁ c₁ σ_new c_new δ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    {V Vtilde : (Fin d → ℤ) → ℝ} (hV : BddAbove (Set.range fun n ↦ |V n|))
    (hVt : BddAbove (Set.range fun n ↦ |Vtilde n|)) {z : ℂ} (hz : z.im ≠ 0)
    (hc_new : 0 < c_new) (hδ0 : 0 ≤ δ) {Q : Finset (Fin d → ℤ)}
    (hQ : Q ∈ centeredElementaryRegions d N) (hclose : ∀ n ∈ Q, |Vtilde n - V n| ≤ δ)
    (hsmall : δ * ((1 / 2 : ℝ) * Real.exp ((N : ℝ) ^ σ_new)) ≤ 1 / 2)
    (herr : 2 * (Real.exp ((N : ℝ) ^ σ_new)) ^ 2 * δ ≤
      (1 / 4 : ℝ) * Real.exp (-2 * c_new * (N : ℝ)))
    (hHS_lt : hilbertSchmidtSq Q (greenOp (longRangeOp A Vtilde) (Q : Set (Fin d → ℤ)) z) <
      ((1 / 2 : ℝ) * Real.exp ((N : ℝ) ^ σ_new)) ^ 2)
    (hoff_lt : ∀ a ∈ Q, ∀ c ∈ Q, (N : ℝ) / 10 ≤ ‖a - c‖ →
      ‖greenEntry (longRangeOp A Vtilde) (Q : Set (Fin d → ℤ)) z a c‖ <
        (1 / 2 : ℝ) * Real.exp (-c_new * ‖a - c‖)) :
    IsStronglyGoodRegion c_new σ_new (longRangeOp A V) z N Q := by classical
  let Qs := (Q : Set (Fin d → ℤ)); let H := longRangeOp A V; let Ht := longRangeOp A Vtilde
  have hGt_le : ‖greenOp Ht Qs z‖ ≤ (1 / 2 : ℝ) * Real.exp ((N : ℝ) ^ σ_new) := by
    have hrt := Real.sqrt_le_sqrt ((opNorm_sq_le_hilbertSchmidt Q _).trans hHS_lt.le)
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hrt
  obtain ⟨hG_norm, hG_diff⟩ := greenOp_perturbation_bounds hA hVt hV Q hz (by positivity) hδ0
    hGt_le (fun n hn ↦ by rw [abs_sub_comm]; exact hclose n hn) hsmall
  refine isStronglyGoodRegion_iff.2 ⟨by linarith, fun a ha c hc hdist ↦ ?_⟩
  have hdist_le := norm_sub_le_two_mul_of_mem_centered hQ ha hc
  have hdiff_e : ‖greenEntry H Qs z a c - greenEntry Ht Qs z a c‖ ≤
      (1 / 2 : ℝ) * Real.exp (-c_new * ‖a - c‖) := by
    have h2 : 2 * ((1 / 2 : ℝ) * Real.exp ((N : ℝ) ^ σ_new)) ^ 2 * δ ≤
        2 * (Real.exp ((N : ℝ) ^ σ_new)) ^ 2 * δ := by
      rw [mul_pow]; nlinarith [sq_nonneg (Real.exp ((N : ℝ) ^ σ_new)), hδ0]
    have h3 : (1 / 4 : ℝ) * Real.exp (-2 * c_new * (N : ℝ)) ≤
        (1 / 2 : ℝ) * Real.exp (-c_new * ‖a - c‖) := by
      have := Real.exp_le_exp.2 (by nlinarith [norm_nonneg (a - c)] :
        -2 * c_new * (N : ℝ) ≤ -c_new * ‖a - c‖)
      nlinarith [Real.exp_pos (-c_new * ‖a - c‖)]
    exact (((norm_greenEntry_sub_le_norm_greenOp_sub H Ht Qs z ha hc).trans hG_diff).trans h2).trans
      (herr.trans h3)
  have htri := norm_add_le (greenEntry Ht Qs z a c) (greenEntry H Qs z a c - greenEntry Ht Qs z a c)
  rw [add_sub_cancel] at htri; linarith [hoff_lt a ha c hc hdist, hdiff_e]

/-- Uniform polynomial approximability on `[0, 1]^b` for `x ↦ v (f n x)` along a polynomial orbit
family `f(n, x) = eval x (fPoly n)` of degree at most `d_orb` and polynomial growth. -/
theorem IsRealAnalyticPeriodic.exists_orbit_mvPolynomial_approx_of_poly {d b d_orb : ℕ} {C_f : ℝ}
    {v : (Fin b → ℝ) → ℝ} (hv : IsRealAnalyticPeriodic b v)
    {f : (Fin d → ℤ) → (Fin b → ℝ) → (Fin b → ℝ)}
    (fPoly : (Fin d → ℤ) → Fin b → MvPolynomial (Fin b) ℝ)
    (hdeg_f : ∀ n i, (fPoly n i).totalDegree ≤ d_orb)
    (heval_f : ∀ n x i, f n x i = MvPolynomial.eval x (fPoly n i))
    (hbound_f : ∀ n x i, x ∈ Set.pi Set.univ (fun _ : Fin b ↦ Set.Icc (0 : ℝ) 1) →
      |f n x i| ≤ C_f * (1 + ‖n‖) ^ d_orb) :
    ∃ C_p : ℕ, ∀ (N : ℕ) (B : ℝ), 1 ≤ B →
      ∃ P : (Fin d → ℤ) → MvPolynomial (Fin b) ℝ,
        (∀ n ∈ latticeBox d N, (P n).totalDegree ≤ C_p * (N + 1) ^ d_orb * (Nat.ceil B + 1)) ∧
        (∀ n ∈ latticeBox d N, ∀ x ∈ Set.pi Set.univ (fun _ : Fin b ↦ Set.Icc (0 : ℝ) 1),
          |v (f n x) - MvPolynomial.eval x (P n)| ≤ Real.exp (-B)) := by
  obtain ⟨C_v, hCv_pos, happrox⟩ := hv.exists_mvPolynomial_approx_on_box
  let M_f : ℝ := max C_f 1
  refine ⟨d_orb * Nat.ceil (C_v * M_f), fun N B hB ↦ ?_⟩
  obtain ⟨Q, hQ_deg, hQ_approx⟩ := happrox (M_f * (1 + (N : ℝ)) ^ d_orb) (Real.exp (-B))
    (one_le_mul_of_one_le_of_one_le (le_max_right _ _)
      (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])))
    (Real.exp_pos _) (Real.exp_le_one_iff.2 (by linarith))
  have hQ_nat : Q.totalDegree ≤ Nat.ceil (C_v * M_f) * (N + 1) ^ d_orb * (Nat.ceil B + 1) :=
    (Nat.cast_le (α := ℝ)).1 <| by
      rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp] at hQ_deg; push_cast
      have h1 : C_v * (M_f * (1 + (N : ℝ)) ^ d_orb) * (B + 1) =
          (C_v * M_f) * ((N : ℝ) + 1) ^ d_orb * (B + 1) := by ring
      exact (hQ_deg.trans_eq h1).trans <| mul_le_mul (mul_le_mul_of_nonneg_right
        (Nat.le_ceil _) (by positivity)) (by linarith [Nat.le_ceil B]) (by linarith) (by positivity)
  refine ⟨fun n ↦ MvPolynomial.bind₁ (fPoly n) Q, fun n _ ↦ ((totalDegree_bind₁_le _
    (hdeg_f n) Q).trans (Nat.mul_le_mul_left d_orb hQ_nat)).trans_eq (by ring), fun n hn x hx ↦ ?_⟩
  rw [show MvPolynomial.eval x (MvPolynomial.bind₁ (fPoly n) Q) =
      MvPolynomial.eval (f n x) Q from by
    change MvPolynomial.aeval x _ = _; rw [MvPolynomial.aeval_bind₁]
    exact congrArg (fun y ↦ MvPolynomial.eval y Q) (funext fun i ↦ (heval_f n x i).symm)]
  exact hQ_approx (f n x) fun i ↦ (hbound_f n x i hx).trans <| mul_le_mul (le_max_left _ _)
    (pow_le_pow_left₀ (by positivity) (by linarith [mem_latticeBox_iff_norm_le.1 hn]) d_orb)
    (by positivity) (by dsimp only [M_f]; positivity)

/-- **Analytic-to-Semialgebraic LDT Reduction**: given `A`, real-analytic periodic `v`, uniform
polynomial approximability of `x ↦ v (f n x)` on `[0, 1]^b`, and `HasComplexLDT`, produces uniform
closed semialgebraic bad sets `S ⊆ [0, 1]^b` of degree `≤ C_deg * (N + 1) ^ C_exp` and volume
`≤ exp (-N ^ σ₂)`, off which all `Q ∈ centeredElementaryRegions d N` are `(c₂ / 2, (1 + σ₁) / 2)`
strongly good. -/
theorem exists_semialgebraic_badSet_of_hasComplexLDT {d b : ℕ} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    {v : (Fin b → ℝ) → ℝ} (hv : IsRealAnalyticPeriodic b v)
    {f : (Fin d → ℤ) → (Fin b → ℝ) → (Fin b → ℝ)}
    (C_p C_e : ℕ)
    (happrox : ∀ (N : ℕ) (B : ℝ), 1 ≤ B →
      ∃ P : (Fin d → ℤ) → MvPolynomial (Fin b) ℝ,
        (∀ n ∈ latticeBox d N, (P n).totalDegree ≤ C_p * (N + 1) ^ C_e * (Nat.ceil B + 1)) ∧
        (∀ n ∈ latticeBox d N, ∀ x ∈ Set.pi Set.univ (fun _ : Fin b ↦ Set.Icc (0 : ℝ) 1),
          |v (f n x) - MvPolynomial.eval x (P n)| ≤ Real.exp (-B)))
    {σ₁ σ₂ c₂ K ε₀ : ℝ} {N₀ : ℕ} (hLDT : HasComplexLDT A f v σ₁ σ₂ c₂ K ε₀ N₀) :
    ∃ (C_deg C_exp N₁ : ℕ),
      ∀ (E ε : ℝ), |E| ≤ K → 0 < ε → ε ≤ ε₀ → ∀ N : ℕ, N₁ ≤ N →
        ∃ S ⊆ Set.pi Set.univ (fun _ : Fin b ↦ Set.Icc (0 : ℝ) 1),
          MvPolynomial.IsSemialgebraicOfDegree b (C_deg * (N + 1) ^ C_exp) S ∧
          volume S ≤ ENNReal.ofReal (Real.exp (-((N : ℝ) ^ σ₂))) ∧
          ∀ x ∈ Set.pi Set.univ (fun _ : Fin b ↦ Set.Icc (0 : ℝ) 1) \ S,
            ∀ Q ∈ centeredElementaryRegions d N,
              IsStronglyGoodRegion (c₂ / 2) ((1 + σ₁) / 2)
                (longRangeOp A (fun n ↦ v (f n x))) (E + ε * Complex.I) N Q := by classical
  rcases hLDT with ⟨hσ₁, hσ₁lt, hσ₂, hc₂, hK, hε₀, hLDT_all⟩
  obtain ⟨N_as, hNas1, hAsym⟩ := exists_threshold_semialgebraic_ldt d hσ₁ hσ₁lt hc₂
  let C_B : ℕ := Nat.ceil (3 * c₂ + 6); let C_s : ℕ := 2 * b + (3 ^ d + 1) * (1 + 3 ^ (2 * d))
  let C_d : ℕ := max 1 (2 * 3 ^ d * (C_p * C_B))
  refine ⟨C_s * C_d, 3 * d + C_e + 1, max N₀ N_as, fun E ε hE hεpos hεle N hN ↦ ?_⟩
  have hNas : N_as ≤ N := le_trans (le_max_right _ _) hN; have hN1 : 1 ≤ N := le_trans hNas1 hNas
  obtain ⟨hExp1, hExp2, hExp3⟩ := hAsym N hNas
  obtain ⟨X, hXsub, hXvol, hXgood⟩ := hLDT_all E ε hE hεpos hεle N (le_trans (le_max_left _ _) hN)
  let z : ℂ := (E : ℂ) + (ε : ℂ) * Complex.I; have hzim : z.im ≠ 0 := by simp [z, hεpos.ne']
  let B_N : ℝ := (3 * c₂ + 3) * (N : ℝ) + 4; let δ_N : ℝ := Real.exp (-B_N)
  obtain ⟨vtildePoly, hvdeg, hvapprox⟩ := happrox N B_N (by dsimp only [B_N]; nlinarith)
  have hBN_ceil : Nat.ceil B_N + 1 ≤ C_B * (N + 1) := (Nat.cast_le (α := ℝ)).1 <| by
    push_cast; have := (Nat.ceil_lt_add_one (by dsimp only [B_N]; positivity : 0 ≤ B_N)).le
    exact (by dsimp only [B_N] at this ⊢; nlinarith :
      (Nat.ceil B_N : ℝ) + 1 ≤ (3 * c₂ + 6) * ((N : ℝ) + 1)).trans
      (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  let M_mid : ℝ := (1 / 2 : ℝ) * Real.exp ((N : ℝ) ^ ((1 + σ₁) / 2))
  let θ_mid (a c : Fin d → ℤ) : ℝ := (1 / 2 : ℝ) * Real.exp (-(c₂ / 2) * ‖a - c‖)
  obtain ⟨S, hSsub, hSdeg, hSiff⟩ := exists_semialgebraic_badSet_for_approx (N := N) hA vtildePoly
    hvdeg z hzim M_mid θ_mid fun _ _ ↦ by positivity
  let vtilde (x : Fin b → ℝ) (n : Fin d → ℤ) : ℝ :=
    if n ∈ latticeBox d N then MvPolynomial.eval x (vtildePoly n) else 0
  have hvtilde_bdd (x) := bddAbove_abs_ite_finset (latticeBox d N) fun n ↦
    MvPolynomial.eval x (vtildePoly n)
  have hv_bdd (x) : BddAbove (Set.range fun n ↦ |v (f n x)|) :=
    let ⟨M, hM⟩ := hv.bddAbove_abs; ⟨M, by rintro _ ⟨n, rfl⟩; exact hM ⟨f n x, rfl⟩⟩
  have hvtilde_close : ∀ x ∈ Set.univ.pi (fun _ : Fin b ↦ Set.Icc (0 : ℝ) 1),
      ∀ n ∈ latticeBox d N, |vtilde x n - v (f n x)| ≤ δ_N := fun x hx n hn ↦ by
    simp only [vtilde, hn, ↓reduceIte]; rw [abs_sub_comm]; exact hvapprox n hn x hx
  have hsmall1 : δ_N * Real.exp ((N : ℝ) ^ σ₁) ≤ 1 / 2 := by
    have hpow := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1 : (1 : ℝ) ≤ N)
      (by linarith : σ₁ ≤ (1 + σ₁) / 2)
    exact ((Real.exp_add _ _).symm.trans_le (Real.exp_le_exp.2 (by dsimp only [B_N]; nlinarith :
      -B_N + (N : ℝ) ^ σ₁ ≤ -1))).trans <| by
        rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.add_one_le_exp (1 : ℝ)]
  have hsmall2 : δ_N * M_mid ≤ 1 / 2 := (by dsimp only [M_mid, δ_N]; rw [← mul_assoc,
    mul_comm (Real.exp _), mul_assoc, ← Real.exp_add] : δ_N * M_mid = (1 / 2 : ℝ) *
      Real.exp (-B_N + (N : ℝ) ^ ((1 + σ₁) / 2))).trans_le ((mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by dsimp only [B_N]; nlinarith :
          -B_N + (N : ℝ) ^ ((1 + σ₁) / 2) ≤ 0)) (by norm_num)).trans_eq (by simp))
  have herr_bound : 2 * (Real.exp ((N : ℝ) ^ ((1 + σ₁) / 2))) ^ 2 * δ_N ≤
      (1 / 4 : ℝ) * Real.exp (-2 * c₂ * (N : ℝ)) := by
    have hexp4 : Real.exp (-4 : ℝ) ≤ 1 / 8 := by
      have h4 : (16 : ℝ) ≤ Real.exp 4 := (by norm_num : (16 : ℝ) = 2 ^ 4).trans_le <|
        (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)] :
          (2 : ℝ) ≤ Real.exp 1) 4).trans_eq (by rw [← Real.exp_nat_mul]; norm_num)
      rw [Real.exp_neg, show (1 / 8 : ℝ) = (8 : ℝ)⁻¹ by norm_num]
      exact (inv_le_inv₀ (Real.exp_pos 4) (by norm_num)).2 (by linarith)
    exact (by dsimp only [δ_N, B_N]; rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, mul_assoc,
        ← Real.exp_add]; congr 2; push_cast; ring :
      2 * (Real.exp ((N : ℝ) ^ ((1 + σ₁) / 2))) ^ 2 * δ_N = (2 * Real.exp (-4)) *
        Real.exp (2 * (N : ℝ) ^ ((1 + σ₁) / 2) - (3 * c₂ + 3) * (N : ℝ))).trans_le <|
      mul_le_mul (by linarith) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (by norm_num)
  refine ⟨S, hSsub, hSdeg.mono_degree ?_, ?_, ?_⟩
  · have hpow2d := Nat.one_le_pow (2 * d) (N + 1) (Nat.succ_pos N)
    have hs_le : 2 * b + (3 ^ d + 1) * (1 + 3 ^ (2 * d) * (N + 1) ^ (2 * d)) ≤
        C_s * (N + 1) ^ (2 * d) := (Nat.add_le_add (Nat.le_mul_of_pos_right _ hpow2d)
      (Nat.mul_le_mul_left _ ((Nat.add_le_add_right hpow2d _).trans_eq (by ring :
        (N + 1) ^ (2 * d) + 3 ^ (2 * d) * (N + 1) ^ (2 * d) =
          (1 + 3 ^ (2 * d)) * (N + 1) ^ (2 * d))))).trans_eq (by dsimp only [C_s]; ring)
    have hd_le : max 1 (2 * (3 ^ d * (N + 1) ^ d) * (C_p * (N + 1) ^ C_e * (Nat.ceil B_N + 1))) ≤
        C_d * (N + 1) ^ (d + C_e + 1) := max_le (le_trans (le_max_left 1 _)
      (Nat.le_mul_of_pos_right _ (Nat.one_le_pow (d + C_e + 1) (N + 1) (Nat.succ_pos N))))
      (((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hBN_ceil)).trans_eq (by
        rw [pow_add, pow_add, pow_one]; ring)).trans (Nat.mul_le_mul_right _ (le_max_right 1 _)))
    exact (Nat.mul_le_mul hs_le hd_le).trans_eq (by
      rw [show 3 * d + C_e + 1 = 2 * d + (d + C_e + 1) by omega, pow_add]; ring)
  · refine ((measure_mono ?_).trans (volume_periodicShiftBadSet_le hXsub)).trans hXvol
    intro x hxS; refine ⟨hSsub hxS, ?_⟩; by_contra hno; push Not at hno
    obtain ⟨Q, hQ, hbad⟩ := (hSiff x (hSsub hxS)).1 hxS
    exact not_bad_approx_of_stronglyGood_of_params hA (hv_bdd x) (hvtilde_bdd x) hzim hN1
      (by linarith) hc₂ (half_lt_self hc₂) (Real.exp_pos _).le hQ (fun n hn ↦ hvtilde_close x
        (hSsub hxS) n (subset_latticeBox_of_mem_centeredElementaryRegions hQ hn))
      (hXgood x hno Q hQ) hsmall1 herr_bound hExp2 (by rwa [sub_half]) hbad
  · rintro x ⟨hxcube, hxnotS⟩ Q hQ
    have hnot := mt (fun h ↦ (hSiff x hxcube).2 ⟨Q, hQ, h⟩) hxnotS; push Not at hnot
    exact stronglyGood_of_not_bad_approx_of_params hA (hv_bdd x) (hvtilde_bdd x) hzim
      (half_pos hc₂) (Real.exp_pos _).le hQ (fun n hn ↦ hvtilde_close x hxcube n
        (subset_latticeBox_of_mem_centeredElementaryRegions hQ hn))
      hsmall2 (herr_bound.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by nlinarith)) (by norm_num))) hnot.1 hnot.2

end Dynamics
