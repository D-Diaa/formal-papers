module

public import PaperLib.Probability.SingularSPDE.KpzColeHopf.HeatKernel

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Periodic 1D Heat Flow: Gaussian Representation, Smoothness, and Classical PDE

Under standard Lean axioms, analytic properties of the periodic 1D heat semigroup
`torusHeatFlow1D` on
$\mathbb{T}^1 = \mathbb{R}/\mathbb{Z}$:

1. **Algebraic, order, and semigroup properties**: unit-interval integration identity
   `integral_torus1D_eq_Ioc`, monotonicity, supremum contraction, strict positivity preservation,
   linearity, and the Chapman–Kolmogorov semigroup identity `torusHeatFlow1D_semigroup`.
2. **Gaussian pushforward and uniform $t \downarrow 0$ convergence**: exact identity
   `integral_torusQuotient_gaussianReal` relating `torusHeatFlow1D` to `gaussianReal 0 (2 * t)`,
   uniform convergence `torusHeatFlow1D_tendsto_uniform`, and joint continuity
   `continuousOn_torusHeatFlow1D`.
3. **Fourier series, $C^\infty$ regularity, and the classical heat equation**: Fourier
   diagonalization `torusHeatFlow1D_fourier_eq`, joint $(t, x)$ smoothness
   `torusHeatFlow1D_contDiffOn` (and `torusHeatKernel1D_contDiffOn`), exact heat PDE
   `hasDerivAt_torusHeatFlow1D`, and classical solution certificate
   `isClassicalLinearHeatSolution_torusHeatFlow1D`.

## Main declarations

* `ProbabilityTheory.integral_torus1D_eq_Ioc`,
  `ProbabilityTheory.torusHeatFlow1D_nonneg`, `ProbabilityTheory.torusHeatFlow1D_pos`,
  `ProbabilityTheory.torusHeatFlow1D_mono`, `ProbabilityTheory.abs_torusHeatFlow1D_le`,
  `ProbabilityTheory.torusHeatFlow1D_add`, `ProbabilityTheory.torusHeatFlow1D_smul`,
  `ProbabilityTheory.torusHeatFlow1D_semigroup`,
  `ProbabilityTheory.integral_torusQuotient_gaussianReal`,
  `ProbabilityTheory.torusHeatFlow1D_tendsto_uniform`,
  `ProbabilityTheory.continuousOn_torusHeatFlow1D`,
  `ProbabilityTheory.torusHeatFlow1D_fourier_eq`,
  `ProbabilityTheory.torusHeatKernel1D_contDiffOn`,
  `ProbabilityTheory.torusHeatFlow1D_contDiffOn`,
  `ProbabilityTheory.torusHeatFlow1D_contDiff_space`,
  `ProbabilityTheory.hasDerivAt_torusHeatFlow1D`,
  `ProbabilityTheory.isClassicalLinearHeatSolution_torusHeatFlow1D`.
-/

@[expose] public section

open scoped ENNReal NNReal Topology ContDiff
open MeasureTheory Set Filter Function

namespace ProbabilityTheory

/-! ### Section 1: Algebraic, order, and semigroup properties -/

section HeatFlowBasic

/-- Integral of a function on $\mathbb{T}^1$ equals the Lebesgue integral over any unit interval
$(a, a + 1] \subset \mathbb{R}$. -/
theorem integral_torus1D_eq_Ioc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : UnitAddTorus (Fin 1) → E) (a : ℝ) :
    ∫ x : UnitAddTorus (Fin 1), f x =
      ∫ y in Ioc a (a + 1), f (torusQuotient 1 fun _ ↦ y) := by
  have h1 : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  have hi : ∫ x : UnitAddTorus (Fin 1), f x
      ∂Measure.pi (fun _ : Fin 1 ↦ AddCircle.haarAddCircle) =
      ∫ u : AddCircle (1 : ℝ), f (fun _ ↦ u) ∂AddCircle.haarAddCircle := by
    have hrew : (fun x : UnitAddTorus (Fin 1) ↦ f x) =
        fun x : UnitAddTorus (Fin 1) ↦
          (fun u : AddCircle (1 : ℝ) ↦ f (fun _ ↦ u)) (x 0) :=
      funext fun x ↦ congrArg f (funext fun i ↦ by
        have hi : i = 0 := Subsingleton.elim i 0; subst hi; rfl)
    rw [hrew]
    exact (MeasureTheory.measurePreserving_funUnique
      (AddCircle.haarAddCircle (T := (1 : ℝ))) (Fin 1)).integral_comp'
      (g := fun u : AddCircle (1 : ℝ) ↦ f (fun _ ↦ u))
  rw [hi]
  have hvol : (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  rw [← hvol, ← UnitAddCircle.integral_preimage a
    (fun u : AddCircle (1 : ℝ) ↦ f (fun _ ↦ u))]
  rfl

/-- Explicit integral formula for `torusHeatFlow1D` at positive time $t > 0$. -/
lemma torusHeatFlow1D_of_pos (w₀ : UnitAddTorus (Fin 1) → ℝ) {t : ℝ} (ht : 0 < t)
    (x : UnitAddTorus (Fin 1)) :
    torusHeatFlow1D w₀ t x =
      ∫ y : UnitAddTorus (Fin 1), torusHeatKernel1D t (x - y) * w₀ y :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)

private lemma integrable_torusHeatKernel1D_mul {t : ℝ} (ht : 0 < t) (x : UnitAddTorus (Fin 1))
    {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Integrable w₀ volume) :
    Integrable (fun y : UnitAddTorus (Fin 1) ↦ torusHeatKernel1D t (x - y) * w₀ y) volume := by
  have hcont : Continuous fun y : UnitAddTorus (Fin 1) ↦ torusHeatKernel1D t (x - y) :=
    (continuous_torusHeatKernel1D ht).comp (continuous_const.sub continuous_id)
  refine (hw₀.norm.const_mul (1 + (2 * Real.sqrt (Real.pi * t))⁻¹)).mono'
    (hcont.aestronglyMeasurable.mul hw₀.aestronglyMeasurable) (.of_forall fun y ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (torusHeatKernel1D_nonneg t _)]
  exact mul_le_mul_of_nonneg_right (torusHeatKernel1D_le ht _) (norm_nonneg _)

/-- Nonnegativity preservation for `torusHeatFlow1D`. -/
theorem torusHeatFlow1D_nonneg {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : ∀ y, 0 ≤ w₀ y)
    (t : ℝ) (x : UnitAddTorus (Fin 1)) : 0 ≤ torusHeatFlow1D w₀ t x := by
  by_cases ht : t ≤ 0
  · rw [torusHeatFlow1D_of_nonpos w₀ ht]; exact hw₀ x
  · rw [torusHeatFlow1D_of_pos w₀ (not_le.mp ht)]
    exact integral_nonneg fun y ↦ mul_nonneg (torusHeatKernel1D_nonneg t _) (hw₀ y)

/-- Order monotonicity of `torusHeatFlow1D` on integrable data. -/
theorem torusHeatFlow1D_mono {w₁ w₂ : UnitAddTorus (Fin 1) → ℝ}
    (hw₁ : Integrable w₁ volume) (hw₂ : Integrable w₂ volume)
    (hle : ∀ y, w₁ y ≤ w₂ y) (t : ℝ) (x : UnitAddTorus (Fin 1)) :
    torusHeatFlow1D w₁ t x ≤ torusHeatFlow1D w₂ t x := by
  by_cases ht : t ≤ 0
  · rw [torusHeatFlow1D_of_nonpos w₁ ht, torusHeatFlow1D_of_nonpos w₂ ht]; exact hle x
  · have htp : 0 < t := not_le.mp ht
    rw [torusHeatFlow1D_of_pos w₁ htp, torusHeatFlow1D_of_pos w₂ htp]
    exact integral_mono (integrable_torusHeatKernel1D_mul htp x hw₁)
      (integrable_torusHeatKernel1D_mul htp x hw₂)
      fun y ↦ mul_le_mul_of_nonneg_left (hle y) (torusHeatKernel1D_nonneg t _)

/-- Strict positivity preservation of `torusHeatFlow1D` for continuous strictly positive data. -/
theorem torusHeatFlow1D_pos {w₀ : UnitAddTorus (Fin 1) → ℝ} (hcont : Continuous w₀)
    (hpos : ∀ y, 0 < w₀ y) (t : ℝ) (x : UnitAddTorus (Fin 1)) :
    0 < torusHeatFlow1D w₀ t x := by
  obtain ⟨y₀, _, hy₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcont.continuousOn
  have hle : ∀ y, w₀ y₀ ≤ w₀ y := fun y ↦ hy₀ (mem_univ y)
  have hmono := torusHeatFlow1D_mono (integrable_const (w₀ y₀))
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hle t x
  rw [torusHeatFlow1D_const] at hmono
  exact (hpos y₀).trans_le hmono

/-- Uniform $L^\infty$ contraction of `torusHeatFlow1D`. -/
theorem abs_torusHeatFlow1D_le {w₀ : UnitAddTorus (Fin 1) → ℝ} {M : ℝ}
    (hw₀ : Integrable w₀ volume) (hM : ∀ y, |w₀ y| ≤ M)
    (t : ℝ) (x : UnitAddTorus (Fin 1)) :
    |torusHeatFlow1D w₀ t x| ≤ M := by
  have hupper := torusHeatFlow1D_mono hw₀ (integrable_const M)
    (fun y ↦ (le_abs_self (w₀ y)).trans (hM y)) t x
  have hlower := torusHeatFlow1D_mono (integrable_const (-M)) hw₀
    (fun y ↦ neg_le_of_abs_le (hM y)) t x
  rw [torusHeatFlow1D_const] at hupper hlower
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- Additivity of `torusHeatFlow1D` on integrable data. -/
theorem torusHeatFlow1D_add {w₁ w₂ : UnitAddTorus (Fin 1) → ℝ}
    (hw₁ : Integrable w₁ volume) (hw₂ : Integrable w₂ volume)
    (t : ℝ) (x : UnitAddTorus (Fin 1)) :
    torusHeatFlow1D (w₁ + w₂) t x = torusHeatFlow1D w₁ t x + torusHeatFlow1D w₂ t x := by
  by_cases ht : t ≤ 0
  · simp only [torusHeatFlow1D_of_nonpos _ ht, Pi.add_apply]
  · have htp : 0 < t := not_le.mp ht
    rw [torusHeatFlow1D_of_pos _ htp, torusHeatFlow1D_of_pos _ htp, torusHeatFlow1D_of_pos _ htp,
      ← integral_add (integrable_torusHeatKernel1D_mul htp x hw₁)
        (integrable_torusHeatKernel1D_mul htp x hw₂)]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [Pi.add_apply, mul_add])

/-- Scalar homogeneity of `torusHeatFlow1D`. -/
theorem torusHeatFlow1D_smul (c : ℝ) (w₀ : UnitAddTorus (Fin 1) → ℝ) (t : ℝ)
    (x : UnitAddTorus (Fin 1)) :
    torusHeatFlow1D (c • w₀) t x = c * torusHeatFlow1D w₀ t x := by
  by_cases ht : t ≤ 0
  · simp only [torusHeatFlow1D_of_nonpos _ ht, Pi.smul_apply, smul_eq_mul]
  · have htp : 0 < t := not_le.mp ht
    rw [torusHeatFlow1D_of_pos _ htp, torusHeatFlow1D_of_pos _ htp, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y ↦ by
      dsimp only; simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Spatial continuity of `torusHeatFlow1D w₀ t` for any integrable datum $w_0$ and $t > 0$. -/
theorem continuous_torusHeatFlow1D_space {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : Integrable w₀ volume) {t : ℝ} (ht : 0 < t) :
    Continuous (torusHeatFlow1D w₀ t) := by
  rw [show torusHeatFlow1D w₀ t = fun x ↦
      ∫ y : UnitAddTorus (Fin 1), torusHeatKernel1D t (x - y) * w₀ y from
    funext fun x ↦ torusHeatFlow1D_of_pos w₀ ht x]
  refine continuous_of_dominated (bound := fun y ↦
      (1 + (2 * Real.sqrt (Real.pi * t))⁻¹) * ‖w₀ y‖) ?_ ?_ (hw₀.norm.const_mul _) ?_
  · intro x
    exact ((continuous_torusHeatKernel1D ht).comp (continuous_const.sub continuous_id)
      |>.aestronglyMeasurable).mul hw₀.aestronglyMeasurable
  · intro x
    exact .of_forall fun y ↦ by
      rw [norm_mul, Real.norm_of_nonneg (torusHeatKernel1D_nonneg t _)]
      exact mul_le_mul_of_nonneg_right (torusHeatKernel1D_le ht _) (norm_nonneg _)
  · exact .of_forall fun y ↦
      ((continuous_torusHeatKernel1D ht).comp (continuous_id.sub continuous_const)).mul_const _

/-- Semigroup property $P_t (P_s w_0) = P_{s+t} w_0$ of `torusHeatFlow1D` for $s, t \ge 0$. -/
theorem torusHeatFlow1D_semigroup {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : Integrable w₀ volume) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x : UnitAddTorus (Fin 1)) :
    torusHeatFlow1D (torusHeatFlow1D w₀ s) t x = torusHeatFlow1D w₀ (s + t) x := by
  rcases eq_or_lt_of_le hs with rfl | hsp
  · rw [zero_add]
    have h0 : torusHeatFlow1D w₀ 0 = w₀ :=
      funext fun y ↦ torusHeatFlow1D_of_nonpos w₀ le_rfl y
    rw [h0]
  rcases eq_or_lt_of_le ht with rfl | htp
  · rw [add_zero, torusHeatFlow1D_of_nonpos _ le_rfl]
  rw [torusHeatFlow1D_of_pos _ htp, torusHeatFlow1D_of_pos _ (add_pos hsp htp)]
  have hinner : ∀ y : UnitAddTorus (Fin 1),
      torusHeatKernel1D t (x - y) * torusHeatFlow1D w₀ s y =
        ∫ z : UnitAddTorus (Fin 1),
          torusHeatKernel1D t (x - y) * (torusHeatKernel1D s (y - z) * w₀ z) := fun y ↦ by
    rw [torusHeatFlow1D_of_pos w₀ hsp y, integral_const_mul]
  simp_rw [hinner]
  let F : UnitAddTorus (Fin 1) × UnitAddTorus (Fin 1) → ℝ := fun p ↦
    torusHeatKernel1D t (x - p.1) * (torusHeatKernel1D s (p.1 - p.2) * w₀ p.2)
  have hF_int : Integrable F ((volume : Measure (UnitAddTorus (Fin 1))).prod volume) := by
    let Ct : ℝ := 1 + (2 * Real.sqrt (Real.pi * t))⁻¹
    let Cs : ℝ := 1 + (2 * Real.sqrt (Real.pi * s))⁻¹
    have hcont_k : Continuous fun p : UnitAddTorus (Fin 1) × UnitAddTorus (Fin 1) ↦
        torusHeatKernel1D t (x - p.1) * torusHeatKernel1D s (p.1 - p.2) :=
      ((continuous_torusHeatKernel1D htp).comp (continuous_const.sub continuous_fst)).mul
        ((continuous_torusHeatKernel1D hsp).comp (continuous_fst.sub continuous_snd))
    have hmeas : AEStronglyMeasurable F
        ((volume : Measure (UnitAddTorus (Fin 1))).prod volume) := by
      have heq : F = fun p ↦
          (torusHeatKernel1D t (x - p.1) * torusHeatKernel1D s (p.1 - p.2)) * w₀ p.2 :=
        funext fun p ↦ by dsimp only [F]; ring
      rw [heq]
      exact hcont_k.aestronglyMeasurable.mul hw₀.aestronglyMeasurable.comp_snd
    have hdom : Integrable (fun p : UnitAddTorus (Fin 1) × UnitAddTorus (Fin 1) ↦
        (Ct * Cs) * ‖w₀ p.2‖) ((volume : Measure (UnitAddTorus (Fin 1))).prod volume) :=
      (hw₀.norm.comp_snd volume).const_mul (Ct * Cs)
    refine hdom.mono' hmeas (.of_forall fun p ↦ ?_)
    dsimp only [F]
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (torusHeatKernel1D_nonneg t _),
      Real.norm_of_nonneg (torusHeatKernel1D_nonneg s _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (torusHeatKernel1D_le htp _) (torusHeatKernel1D_le hsp _)
        (torusHeatKernel1D_nonneg s _) (by positivity)) (norm_nonneg _)
  rw [integral_integral_swap hF_int]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  have hfact : (fun y : UnitAddTorus (Fin 1) ↦
      torusHeatKernel1D t (x - y) * (torusHeatKernel1D s (y - z) * w₀ z)) =
      fun y ↦ (torusHeatKernel1D t (x - y) * torusHeatKernel1D s (y - z)) * w₀ z :=
    funext fun y ↦ by ring
  rw [hfact, integral_mul_const]
  congr 1
  have hshift := integral_add_right_eq_self (μ := (volume : Measure (UnitAddTorus (Fin 1))))
    (fun u : UnitAddTorus (Fin 1) ↦
      torusHeatKernel1D t (x - (u + z)) * torusHeatKernel1D s ((u + z) - z)) (-z)
  have hrew : (fun y : UnitAddTorus (Fin 1) ↦
      torusHeatKernel1D t (x - y) * torusHeatKernel1D s (y - z)) =
      fun y ↦ torusHeatKernel1D t (x - ((y + -z) + z)) *
        torusHeatKernel1D s (((y + -z) + z) - z) :=
    funext fun y ↦ by simp only [neg_add_cancel_right]
  rw [hrew, hshift]
  have hsimp : (fun u : UnitAddTorus (Fin 1) ↦
      torusHeatKernel1D t (x - (u + z)) * torusHeatKernel1D s ((u + z) - z)) =
      fun u ↦ torusHeatKernel1D t ((x - z) - u) * torusHeatKernel1D s u :=
    funext fun u ↦ by rw [add_sub_cancel_right, sub_add_eq_sub_sub_swap]
  rw [hsimp, torusHeatKernel1D_semigroup htp hsp (x - z), add_comm]

end HeatFlowBasic

/-! ### Section 2: Gaussian pushforward, uniform convergence, and joint continuity -/

section GaussianAndContinuity

private lemma integral_sq_gaussianReal_zero (v : ℝ≥0) :
    ∫ y : ℝ, y ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
  have hvar := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  simpa only [sub_zero] using hvar

private lemma torusQuotient_add_int (u : ℝ) (m : ℤ) :
    torusQuotient 1 (fun _ ↦ u + (m : ℝ)) = torusQuotient 1 (fun _ ↦ u) := by
  ext i
  have hi : i = 0 := Subsingleton.elim i 0; subst hi
  simp only [torusQuotient_apply]
  have hm : ((m : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff]
    exact ⟨m, by simp⟩
  rw [QuotientAddGroup.mk_add, hm, add_zero]

/-- Exact Gaussian pushforward representation of `torusHeatFlow1D`:
$(P_t f)(x) = \int_{\mathbb{R}} f(x + y \bmod 1)\,\mathcal{N}(0, 2t)(\mathrm{d}y)$ for $t > 0$
and continuous $f \in C(\mathbb{T}^1, \mathbb{R})$. -/
theorem integral_torusQuotient_gaussianReal {t : ℝ} (ht : 0 < t)
    {f : UnitAddTorus (Fin 1) → ℝ} (hf : Continuous f) (x : UnitAddTorus (Fin 1)) :
    ∫ y : ℝ, f (x + torusQuotient 1 fun _ ↦ y) ∂gaussianReal 0 ⟨2 * t, by positivity⟩ =
      torusHeatFlow1D f t x := by
  let v : ℝ≥0 := ⟨2 * t, by positivity⟩
  have hv : v ≠ 0 := by
    intro h
    have hv0 : (v : ℝ) = 0 := congrArg NNReal.toReal h
    change 2 * t = 0 at hv0
    linarith
  rw [integral_gaussianReal_eq_integral_smul hv]
  let g : ℝ → ℝ := fun y ↦ gaussianPDFReal 0 v y * f (x + torusQuotient 1 fun _ ↦ y)
  change ∫ y : ℝ, g y = torusHeatFlow1D f t x
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hcont_pdf : Continuous (gaussianPDFReal 0 v) := by
    rw [gaussianPDFReal_def]; fun_prop
  have hg_cont : Continuous g :=
    hcont_pdf.mul
      (hf.comp (continuous_const.add
        ((isOpenQuotientMap_torusQuotient 1).continuous.comp
          (continuous_pi fun _ ↦ continuous_id))))
  have hg_int : Integrable g volume := by
    have hpdf_int : Integrable (gaussianPDFReal 0 v) volume :=
      integrable_gaussianPDFReal 0 v
    refine (hpdf_int.const_mul M).mono' hg_cont.aestronglyMeasurable (.of_forall fun y ↦ ?_)
    dsimp only [g]
    rw [norm_mul, Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 v y), mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _ (mem_univ _)) (gaussianPDFReal_nonneg 0 v y)
  have hdisj : Pairwise (Disjoint on fun m : ℤ ↦ Ioc (m : ℝ) ((m : ℝ) + 1)) := by
    intro m n hmn
    refine Set.disjoint_left.mpr fun y hym hyn ↦ ?_
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have h1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      linarith [hym.2, hyn.1]
    · have h1 : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      linarith [hyn.2, hym.1]
  have hunion : (⋃ m : ℤ, Ioc (m : ℝ) ((m : ℝ) + 1)) = univ := by
    ext y; simp only [mem_iUnion, mem_Ioc, mem_univ, iff_true]
    refine ⟨⌈y⌉ - 1, ?_, ?_⟩
    · rw [Int.cast_sub, Int.cast_one]
      linarith [Int.ceil_lt_add_one y]
    · rw [Int.cast_sub, Int.cast_one, sub_add_cancel]
      exact Int.le_ceil y
  have hsplit : ∫ y : ℝ, g y = ∑' m : ℤ, ∫ y in Ioc (m : ℝ) ((m : ℝ) + 1), g y := by
    rw [← setIntegral_univ, ← hunion]
    exact integral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj hg_int.integrableOn
  have hshift : ∀ m : ℤ, ∫ y in Ioc (m : ℝ) ((m : ℝ) + 1), g y =
      ∫ u in Ioc (0 : ℝ) 1, g (u + (m : ℝ)) := fun m ↦ by
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
      ← integral_add_right_eq_self
        (fun y ↦ (Ioc (m : ℝ) ((m : ℝ) + 1)).indicator g y) (m : ℝ)]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    by_cases hu : u ∈ Ioc (0 : ℝ) 1
    · have hm : u + (m : ℝ) ∈ Ioc (m : ℝ) ((m : ℝ) + 1) :=
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [indicator_of_mem hm, indicator_of_mem hu]
    · have hm : u + (m : ℝ) ∉ Ioc (m : ℝ) ((m : ℝ) + 1) := fun h ↦
        hu ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [indicator_of_notMem hm, indicator_of_notMem hu]
  rw [hsplit]
  simp_rw [hshift]
  let F : ℤ → ℝ → ℝ := fun m u ↦ g (u + (m : ℝ))
  have hF_int : ∀ m : ℤ, IntegrableOn (F m) (Ioc (0 : ℝ) 1) volume := fun m ↦
    (hg_cont.comp (continuous_id.add continuous_const)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hF_norm_sum : Summable fun m : ℤ ↦ ∫ u in Ioc (0 : ℝ) 1, ‖F m u‖ := by
    have hnorm_eq : ∀ m : ℤ, ∫ u in Ioc (0 : ℝ) 1, ‖F m u‖ =
        ∫ y in Ioc (m : ℝ) ((m : ℝ) + 1), ‖g y‖ := fun m ↦ by
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
        ← integral_add_right_eq_self
          (fun y ↦ (Ioc (m : ℝ) ((m : ℝ) + 1)).indicator (fun z ↦ ‖g z‖) y) (m : ℝ)]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      dsimp only
      by_cases hu : u ∈ Ioc (0 : ℝ) 1
      · have hm : u + (m : ℝ) ∈ Ioc (m : ℝ) ((m : ℝ) + 1) :=
          ⟨by linarith [hu.1], by linarith [hu.2]⟩
        rw [indicator_of_mem hm, indicator_of_mem hu]
      · have hm : u + (m : ℝ) ∉ Ioc (m : ℝ) ((m : ℝ) + 1) := fun h ↦
          hu ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [indicator_of_notMem hm, indicator_of_notMem hu]
    simp_rw [hnorm_eq]
    have hhs := hasSum_integral_iUnion (μ := volume) (f := fun y ↦ ‖g y‖)
      (fun _ ↦ measurableSet_Ioc) hdisj hg_int.norm.integrableOn
    exact hhs.summable
  rw [integral_tsum_of_summable_integral_norm hF_int hF_norm_sum]
  have hpt : ∀ u : ℝ, ∑' m : ℤ, F m u =
      torusHeatKernel1D t (torusQuotient 1 fun _ ↦ u) *
        f (x + torusQuotient 1 fun _ ↦ u) := fun u ↦ by
    have hterm : ∀ m : ℤ, F m u =
        ((Real.sqrt (4 * Real.pi * t))⁻¹ *
          Real.exp (-(((-m : ℤ) : ℝ) - u) ^ 2 / (4 * t))) *
            f (x + torusQuotient 1 fun _ ↦ u) := fun m ↦ by
      dsimp only [F, g]
      rw [torusQuotient_add_int u m, gaussianPDFReal_def]
      congr 1
      dsimp only
      have hv_val : (v : ℝ) = 2 * t := rfl
      rw [hv_val, sub_zero]
      congr 1
      · congr 1; congr 1; ring
      · congr 1; push_cast; ring
    simp_rw [hterm]
    rw [tsum_mul_right, tsum_mul_left,
      show (∑' m : ℤ, Real.exp (-(((-m : ℤ) : ℝ) - u) ^ 2 / (4 * t))) =
        ∑' m : ℤ, Real.exp (-((m : ℝ) - u) ^ 2 / (4 * t)) from
        (Equiv.neg ℤ).tsum_eq (fun m : ℤ ↦ Real.exp (-((m : ℝ) - u) ^ 2 / (4 * t))),
      ← torusHeatKernel1D_poisson ht u]
  have hcongr : ∫ u in Ioc (0 : ℝ) 1, ∑' m : ℤ, F m u =
      ∫ u in Ioc (0 : ℝ) 1,
        torusHeatKernel1D t (torusQuotient 1 fun _ ↦ u) *
          f (x + torusQuotient 1 fun _ ↦ u) :=
    integral_congr_ae (.of_forall hpt)
  rw [hcongr]
  have hIoc := integral_torus1D_eq_Ioc
    (fun z : UnitAddTorus (Fin 1) ↦ torusHeatKernel1D t z * f (x + z)) 0
  rw [zero_add] at hIoc
  rw [← hIoc, torusHeatFlow1D_of_pos f ht x]
  have hshift := integral_add_right_eq_self (μ := (volume : Measure (UnitAddTorus (Fin 1))))
    (fun z : UnitAddTorus (Fin 1) ↦ torusHeatKernel1D t z * f (x + z)) (-x)
  rw [← hshift]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [show y + -x = -(x - y) by abel, torusHeatKernel1D_neg,
    show x + -(x - y) = y by abel]

/-- Uniform convergence $P_t w_0 \to w_0$ on $\mathbb{T}^1$ as $t \downarrow 0$ for any continuous
initial profile $w_0 \in C(\mathbb{T}^1, \mathbb{R})$. -/
theorem torusHeatFlow1D_tendsto_uniform {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : Continuous w₀) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x : UnitAddTorus (Fin 1),
      |torusHeatFlow1D w₀ t x - w₀ x| < δ := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hw₀.continuousOn
  have hMnn : 0 ≤ M := (norm_nonneg (w₀ 0)).trans (hM 0 (mem_univ 0))
  have hq_cont : Continuous (torusQuotient 1) := (isOpenQuotientMap_torusQuotient 1).continuous
  have hcont_diff : Continuous fun p : UnitAddTorus (Fin 1) × ℝ ↦
      |w₀ (p.1 + torusQuotient 1 fun _ ↦ p.2) - w₀ p.1| :=
    ((hw₀.comp (continuous_fst.add (hq_cont.comp
      (continuous_pi fun _ ↦ continuous_snd)))).sub (hw₀.comp continuous_fst)).abs
  have hopen : IsOpen {p : UnitAddTorus (Fin 1) × ℝ |
      |w₀ (p.1 + torusQuotient 1 fun _ ↦ p.2) - w₀ p.1| < δ / 2} :=
    isOpen_lt hcont_diff continuous_const
  have hloc : ∀ x : UnitAddTorus (Fin 1),
      ∃ V : Set (UnitAddTorus (Fin 1)), IsOpen V ∧ x ∈ V ∧
        ∃ r : ℝ, 0 < r ∧ ∀ x' ∈ V, ∀ y : ℝ, |y| < r →
          |w₀ (x' + torusQuotient 1 fun _ ↦ y) - w₀ x'| < δ / 2 := fun x ↦ by
    have hmem : (x, (0 : ℝ)) ∈ {p : UnitAddTorus (Fin 1) × ℝ |
        |w₀ (p.1 + torusQuotient 1 fun _ ↦ p.2) - w₀ p.1| < δ / 2} := by
      have h0 : torusQuotient 1 (fun _ : Fin 1 ↦ (0 : ℝ)) = 0 := by
        ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
        exact QuotientAddGroup.mk_zero _
      simp only [mem_ofPred_eq, h0, add_zero, sub_self, abs_zero]
      exact half_pos hδ
    rw [isOpen_iff_mem_nhds] at hopen
    rcases mem_nhds_prod_iff.mp (hopen (x, 0) hmem) with ⟨U₁, hU₁, U₂, hU₂, hsub⟩
    rcases mem_nhds_iff.mp hU₁ with ⟨V, hVU₁, hVopen, hxV⟩
    rcases Metric.mem_nhds_iff.mp hU₂ with ⟨r, hr, hball⟩
    refine ⟨V, hVopen, hxV, r, hr, fun x' hx' y hy ↦ ?_⟩
    have hy_ball : y ∈ Metric.ball (0 : ℝ) r := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hy
    exact hsub (mk_mem_prod (hVU₁ hx') (hball hy_ball))
  choose V hVopen hxV r hr hVr using hloc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hVopen
    fun x _ ↦ mem_iUnion.mpr ⟨x, hxV x⟩
  have hs_ne : s.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : (0 : UnitAddTorus (Fin 1)) ∈ ⋃ x ∈ s, V x := hs (mem_univ 0)
    simp only [hempty, Finset.notMem_empty, iUnion_of_empty, iUnion_empty,
      mem_empty_iff_false] at h0
  let η : ℝ := s.inf' hs_ne r
  have hη : 0 < η := (Finset.lt_inf'_iff hs_ne).mpr fun x _ ↦ hr x
  have hmod : ∀ x : UnitAddTorus (Fin 1), ∀ y : ℝ, |y| < η →
      |w₀ (x + torusQuotient 1 fun _ ↦ y) - w₀ x| < δ / 2 := fun x y hy ↦ by
    have hx_mem : x ∈ ⋃ a ∈ s, V a := hs (mem_univ x)
    rcases mem_iUnion₂.mp hx_mem with ⟨a, ha, hxa⟩
    exact hVr a x hxa y (hy.trans_le (Finset.inf'_le r ha))
  let t₀ : ℝ := δ * η ^ 2 / (8 * (M + 1))
  have ht₀ : 0 < t₀ := by positivity
  refine Filter.mem_of_superset (Ioo_mem_nhdsGT ht₀) fun t ht x ↦ ?_
  have htp : 0 < t := ht.1
  let v : ℝ≥0 := ⟨2 * t, by positivity⟩
  have hdiff_eq : torusHeatFlow1D w₀ t x - w₀ x =
      ∫ y : ℝ, (w₀ (x + torusQuotient 1 fun _ ↦ y) - w₀ x) ∂gaussianReal 0 v := by
    rw [← integral_torusQuotient_gaussianReal htp hw₀ x]
    have hint1 : Integrable (fun y : ℝ ↦ w₀ (x + torusQuotient 1 fun _ ↦ y))
        (gaussianReal 0 v) := by
      refine (integrable_const M).mono'
        (hw₀.comp (continuous_const.add (hq_cont.comp
          (continuous_pi fun _ ↦ continuous_id)))).aestronglyMeasurable
        (.of_forall fun y ↦ hM _ (mem_univ _))
    rw [integral_sub hint1 (integrable_const (w₀ x)), integral_const, probReal_univ, one_smul]
  have hpt_le : ∀ y : ℝ, |w₀ (x + torusQuotient 1 fun _ ↦ y) - w₀ x| ≤
      δ / 2 + (2 * M / η ^ 2) * y ^ 2 := fun y ↦ by
    by_cases hy : |y| < η
    · have h1 := (hmod x y hy).le
      have h2 : 0 ≤ (2 * M / η ^ 2) * y ^ 2 := by positivity
      linarith
    · push Not at hy
      have hsq : η ^ 2 ≤ y ^ 2 := by
        rw [← sq_abs y]
        exact pow_le_pow_left₀ hη.le hy 2
      have h1 : 1 ≤ y ^ 2 / η ^ 2 := (one_le_div (sq_pos_of_pos hη)).mpr hsq
      have habs : |w₀ (x + torusQuotient 1 fun _ ↦ y) - w₀ x| ≤ 2 * M := by
        calc |w₀ (x + torusQuotient 1 fun _ ↦ y) - w₀ x|
            ≤ |w₀ (x + torusQuotient 1 fun _ ↦ y)| + |w₀ x| := abs_sub _ _
          _ ≤ M + M := add_le_add (hM _ (mem_univ _)) (hM x (mem_univ x))
          _ = 2 * M := by ring
      have h2 : 2 * M ≤ (2 * M / η ^ 2) * y ^ 2 := by
        rw [show (2 * M / η ^ 2) * y ^ 2 = (2 * M) * (y ^ 2 / η ^ 2) by ring]
        exact le_mul_of_one_le_right (by positivity) h1
      linarith [half_pos hδ]
  have hint_sq : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hint_rhs : Integrable (fun y : ℝ ↦ δ / 2 + (2 * M / η ^ 2) * y ^ 2)
      (gaussianReal 0 v) :=
    (integrable_const (δ / 2)).add (hint_sq.const_mul _)
  have hint_lhs : Integrable (fun y : ℝ ↦ |w₀ (x + torusQuotient 1 fun _ ↦ y) - w₀ x|)
      (gaussianReal 0 v) := by
    refine (integrable_const (2 * M)).mono'
      (((hw₀.comp (continuous_const.add (hq_cont.comp
        (continuous_pi fun _ ↦ continuous_id)))).sub continuous_const).abs).aestronglyMeasurable
      (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    calc |w₀ (x + torusQuotient 1 fun _ ↦ y) - w₀ x|
        ≤ |w₀ (x + torusQuotient 1 fun _ ↦ y)| + |w₀ x| := abs_sub _ _
      _ ≤ M + M := add_le_add (hM _ (mem_univ _)) (hM x (mem_univ x))
      _ = 2 * M := by ring
  have hbound : |torusHeatFlow1D w₀ t x - w₀ x| ≤
      δ / 2 + (2 * M / η ^ 2) * (2 * t) := by
    rw [hdiff_eq, ← Real.norm_eq_abs]
    calc ‖∫ y : ℝ, (w₀ (x + torusQuotient 1 fun _ ↦ y) - w₀ x) ∂gaussianReal 0 v‖
        ≤ ∫ y : ℝ, |w₀ (x + torusQuotient 1 fun _ ↦ y) - w₀ x| ∂gaussianReal 0 v :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, (δ / 2 + (2 * M / η ^ 2) * y ^ 2) ∂gaussianReal 0 v :=
          integral_mono hint_lhs hint_rhs hpt_le
      _ = δ / 2 + (2 * M / η ^ 2) * (2 * t) := by
          rw [integral_add (integrable_const _) (hint_sq.const_mul _), integral_const,
            probReal_univ, one_smul, integral_const_mul, integral_sq_gaussianReal_zero]
          rfl
  have hsmall : (2 * M / η ^ 2) * (2 * t) < δ / 2 := by
    have ht_lt : t < δ * η ^ 2 / (8 * (M + 1)) := ht.2
    have h4 : (2 * M / η ^ 2) * (2 * t) = 4 * M * t / η ^ 2 := by ring
    rw [h4, div_lt_iff₀ (sq_pos_of_pos hη)]
    have hlt1 : 4 * M * t ≤ 4 * (M + 1) * t := by nlinarith
    have hlt2 : 4 * (M + 1) * t < δ / 2 * η ^ 2 := by
      have hpos8 : (0 : ℝ) < 8 * (M + 1) := by positivity
      have hm := (lt_div_iff₀ hpos8).mp ht_lt
      linarith
    linarith
  linarith

end GaussianAndContinuity

/-! ### Section 3: Fourier expansion, $C^\infty$ smoothness, and classical heat PDE -/

section SmoothnessAndPDE

/-- Complex Fourier-series heat flow driven by bounded Fourier coefficients $a : \mathbb{Z} \to
\mathbb{C}$: $U(t, x) = \mathrm{Re} \sum_{k \in \mathbb{Z}} a_k e^{-4\pi^2 k^2 t}
e^{2\pi i k x}$. -/
noncomputable def torusHeatSeries (a : ℤ → ℂ) (t : ℝ) (x : UnitAddTorus (Fin 1)) : ℝ :=
  (∑' k : ℤ, a k * (Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) : ℂ) *
    (fourier k (x 0) : ℂ)).re

/-- Exact Fourier series expansion of `torusHeatFlow1D w₀ t x` for integrable $w_0$ and
$t > 0$. -/
theorem torusHeatFlow1D_fourier_eq {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : Integrable w₀ volume) {t : ℝ} (ht : 0 < t) (x : UnitAddTorus (Fin 1)) :
    torusHeatFlow1D w₀ t x =
      torusHeatSeries
        (fun k ↦ ∫ y : UnitAddTorus (Fin 1), (w₀ y : ℂ) * (fourier (-k) (y 0) : ℂ))
        t x := by
  rw [torusHeatFlow1D_of_pos w₀ ht x, torusHeatSeries]
  have hint_c : Integrable (fun y : UnitAddTorus (Fin 1) ↦
      (torusHeatKernel1D t (x - y) : ℂ) * (w₀ y : ℂ)) volume := by
    have hre : (fun y : UnitAddTorus (Fin 1) ↦
        (torusHeatKernel1D t (x - y) : ℂ) * (w₀ y : ℂ)) =
        fun y ↦ Complex.ofRealCLM (torusHeatKernel1D t (x - y) * w₀ y) :=
      funext fun y ↦ by simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul]
    rw [hre]
    exact Complex.ofRealCLM.integrable_comp (integrable_torusHeatKernel1D_mul ht x hw₀)
  have hre_int : ∫ y : UnitAddTorus (Fin 1), torusHeatKernel1D t (x - y) * w₀ y =
      (∫ y : UnitAddTorus (Fin 1), (torusHeatKernel1D t (x - y) : ℂ) * (w₀ y : ℂ)).re := by
    rw [show (∫ y : UnitAddTorus (Fin 1),
          (torusHeatKernel1D t (x - y) : ℂ) * (w₀ y : ℂ)).re =
        Complex.reCLM (∫ y : UnitAddTorus (Fin 1),
          (torusHeatKernel1D t (x - y) : ℂ) * (w₀ y : ℂ)) from rfl,
      ← Complex.reCLM.integral_comp_comm hint_c]
    exact integral_congr_ae (.of_forall fun y ↦ by
      dsimp only
      simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero])
  rw [hre_int]
  congr 1
  let F : ℤ → UnitAddTorus (Fin 1) → ℂ := fun k y ↦
    ((Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) : ℂ) * (fourier k (x 0) : ℂ)) *
      ((w₀ y : ℂ) * (fourier (-k) (y 0) : ℂ))
  have hpt : ∀ y : UnitAddTorus (Fin 1),
      (torusHeatKernel1D t (x - y) : ℂ) * (w₀ y : ℂ) = ∑' k : ℤ, F k y := fun y ↦ by
    rw [torusHeatKernel1D_complex_eq ht, ← tsum_mul_right]
    refine tsum_congr fun k ↦ ?_
    dsimp only [F]
    rw [Pi.sub_apply, fourier_apply_sub]
    ring
  have hF_int : ∀ k : ℤ, Integrable (F k) volume := fun k ↦ by
    have hc : Continuous fun y : UnitAddTorus (Fin 1) ↦ (fourier (-k) (y 0) : ℂ) :=
      (fourier (-k)).continuous.comp (continuous_apply (0 : Fin 1))
    have h1 : Integrable (fun y : UnitAddTorus (Fin 1) ↦
        (w₀ y : ℂ) * (fourier (-k) (y 0) : ℂ)) volume := by
      refine hw₀.norm.mono'
        ((Complex.ofRealCLM.integrable_comp hw₀).aestronglyMeasurable.mul
          hc.aestronglyMeasurable) (.of_forall fun y ↦ ?_)
      rw [norm_mul, Complex.norm_real, fourier_apply, Circle.norm_coe, mul_one]
    exact h1.const_mul _
  have hsum0 : Summable fun k : ℤ ↦ Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) := by
    simpa only [pow_zero, one_mul] using summable_exp_heat1D_poly ht 0
  have hns : Summable fun k : ℤ ↦ ∫ y : UnitAddTorus (Fin 1), ‖F k y‖ := by
    refine (hsum0.mul_right (∫ y : UnitAddTorus (Fin 1), ‖w₀ y‖)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hle : ∀ y : UnitAddTorus (Fin 1),
        ‖F k y‖ ≤ Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) * ‖w₀ y‖ := by
      intro y
      dsimp only [F]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, fourier_apply, fourier_apply,
        Circle.norm_coe, Circle.norm_coe, mul_one, mul_one]
    exact (integral_mono (hF_int k).norm (hw₀.norm.const_mul _) hle).trans_eq
      (integral_const_mul _ _)
  simp_rw [hpt]
  rw [← integral_tsum_of_summable_integral_norm hF_int hns]
  refine tsum_congr fun k ↦ ?_
  dsimp only [F]
  rw [integral_const_mul]
  ring

private lemma hasDerivAt_const_mul_ofReal (c : ℂ) (x : ℝ) :
    HasDerivAt (fun r : ℝ ↦ c * (r : ℂ)) c x := by
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
    (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c

private lemma iteratedDeriv_cexp_const_mul (c : ℂ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun r : ℝ ↦ Complex.exp (c * (r : ℂ))) x =
      c ^ n * Complex.exp (c * (x : ℂ)) := by
  induction n generalizing x with
  | zero => simp only [iteratedDeriv_zero, pow_zero, one_mul]
  | succ n ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv n (fun r : ℝ ↦ Complex.exp (c * (r : ℂ))) =
      fun r : ℝ ↦ c ^ n * Complex.exp (c * (r : ℂ)) from funext ih]
    have hd : HasDerivAt (fun r : ℝ ↦ c ^ n * Complex.exp (c * (r : ℂ)))
        (c ^ n * (Complex.exp (c * (x : ℂ)) * c)) x :=
      ((hasDerivAt_const_mul_ofReal c x).cexp).const_mul (c ^ n)
    rw [hd.deriv]; ring

private lemma norm_iteratedFDeriv_comp_clm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : E →L[ℝ] ℝ) (hg : ‖g‖ ≤ 1) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (n : ℕ) (z : E) :
    ‖iteratedFDeriv ℝ n (f ∘ g) z‖ ≤ ‖iteratedDeriv n f (g z)‖ := by
  rw [g.iteratedFDeriv_comp_right hf z (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg g) hg)

private lemma contDiff_cexp_const_mul (c : ℂ) :
    ContDiff ℝ ∞ fun r : ℝ ↦ Complex.exp (c * (r : ℂ)) :=
  ((Complex.contDiff_exp (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ).comp
    (contDiff_const.mul Complex.ofRealCLM.contDiff)

/-- Joint $(t, y) \in (0, \infty) \times \mathbb{R}$ smoothness of `torusHeatSeries a` for any
bounded Fourier coefficient sequence $a : \mathbb{Z} \to \mathbb{C}$. -/
theorem torusHeatSeries_contDiffOn {a : ℤ → ℂ} {C : ℝ} (hC : ∀ k : ℤ, ‖a k‖ ≤ C) :
    ContDiffOn ℝ ∞
      (fun z : ℝ × (Fin 1 → ℝ) ↦ torusHeatSeries a z.1 (torusQuotient 1 z.2))
      (Ioi (0 : ℝ) ×ˢ univ) := by
  have hCnn : 0 ≤ C := (norm_nonneg (a 0)).trans (hC 0)
  intro z₀ hz₀
  have ht₀ : 0 < z₀.1 := hz₀.1
  let b : ContDiffBump z₀.1 := ⟨z₀.1 / 4, z₀.1 / 2, by positivity, by linarith⟩
  let p₁ : ℝ × (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Fin 1 → ℝ)
  let p₂ : ℝ × (Fin 1 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin 1 → ℝ))
  have hp₁ : ‖p₁‖ ≤ 1 :=
    p₁.opNorm_le_bound zero_le_one fun z ↦ by
      change ‖z.1‖ ≤ 1 * ‖z‖
      rw [Prod.norm_def, one_mul]
      exact le_max_left ‖z.1‖ ‖z.2‖
  have hp₂ : ‖p₂‖ ≤ 1 :=
    p₂.opNorm_le_bound zero_le_one fun z ↦ by
      change ‖z.2 0‖ ≤ 1 * ‖z‖
      rw [Prod.norm_def, one_mul]
      exact (norm_le_pi_norm z.2 (0 : Fin 1)).trans (le_max_right ‖z.1‖ ‖z.2‖)
  have hb_cd : ContDiff ℝ ∞ (fun t : ℝ ↦ (b t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  have hb_bound : ∀ l : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ t : ℝ, ‖iteratedDeriv l (fun s : ℝ ↦ (b s : ℂ)) t‖ ≤ B := fun l ↦ by
    have hcont_l : Continuous fun t : ℝ ↦
        ‖iteratedDeriv l (fun s : ℝ ↦ (b s : ℂ)) t‖ :=
      (hb_cd.continuous_iteratedDeriv l (by simp)).norm
    obtain ⟨B, hB⟩ := (isCompact_closedBall z₀.1 b.rOut).exists_bound_of_continuousOn
      hcont_l.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun t ↦ ?_⟩
    by_cases ht : t ∈ Metric.closedBall z₀.1 b.rOut
    · have h1 := hB t ht
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left _ _)
    · have hopen_out : IsOpen (Metric.closedBall z₀.1 b.rOut)ᶜ :=
        Metric.isClosed_closedBall.isOpen_compl
      have hevq : (fun s : ℝ ↦ (b s : ℂ)) =ᶠ[𝓝 t] 0 := by
        refine Filter.mem_of_superset (hopen_out.mem_nhds ht) fun s hs ↦ ?_
        have hdist : b.rOut ≤ dist s z₀.1 := by
          rw [mem_compl_iff, Metric.mem_closedBall, not_le] at hs
          exact hs.le
        change (b s : ℂ) = 0
        rw [b.zero_of_le_dist hdist, Complex.ofReal_zero]
      have hzero : iteratedDeriv l (fun s : ℝ ↦ (b s : ℂ)) t = 0 := by
        rw [hevq.iteratedDeriv_eq l]
        simp only [iteratedDeriv_const_zero]
      rw [hzero, norm_zero]
      exact le_max_right _ _
  choose B hBnn hB using hb_bound
  let f : ℤ → ℝ → ℂ := fun k t ↦
    (b t : ℂ) * Complex.exp ((-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 : ℂ) * (t : ℂ))
  let g : ℤ → ℝ → ℂ := fun k r ↦
    Complex.exp ((2 * Real.pi * Complex.I * (k : ℂ)) * (r : ℂ))
  let F : ℤ → ℝ × (Fin 1 → ℝ) → ℂ := fun k z ↦ a k * f k (p₁ z) * g k (p₂ z)
  have hf_cd : ∀ k : ℤ, ContDiff ℝ ∞ (f k) := fun k ↦
    hb_cd.mul (contDiff_cexp_const_mul _)
  have hg_cd : ∀ k : ℤ, ContDiff ℝ ∞ (g k) := fun k ↦ contDiff_cexp_const_mul _
  have hF_cd : ∀ k : ℤ, ContDiff ℝ ∞ (F k) := fun k ↦
    (contDiff_const.mul ((hf_cd k).comp p₁.contDiff)).mul ((hg_cd k).comp p₂.contDiff)
  have hf_bound : ∀ (i : ℕ) (k : ℤ) (t : ℝ),
      ‖iteratedDeriv i (f k) t‖ ≤
        (∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) * B l *
          (4 * Real.pi ^ 2 * (k : ℝ) ^ 2) ^ (i - l)) *
          Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (z₀.1 / 2)) := fun i k t ↦ by
    have hcoeff_nn : 0 ≤ 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 := by positivity
    by_cases ht : t ∈ Metric.closedBall z₀.1 b.rOut
    · have ht_ge : z₀.1 / 2 ≤ t := by
        rw [Metric.mem_closedBall, Real.dist_eq] at ht
        have hsub : -(z₀.1 / 2) ≤ t - z₀.1 := neg_le_of_abs_le ht
        linarith
      rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      refine (norm_iteratedFDeriv_mul_le hb_cd (contDiff_cexp_const_mul _) t (by simp)).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        iteratedDeriv_cexp_const_mul, norm_mul, norm_pow]
      have hnorm_c : ‖(-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 : ℂ)‖ =
          4 * Real.pi ^ 2 * (k : ℝ) ^ 2 := by
        have hcast : (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 : ℂ) =
            ((-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hcast, Complex.norm_real, Real.norm_eq_abs,
          show -4 * Real.pi ^ 2 * (k : ℝ) ^ 2 = -(4 * Real.pi ^ 2 * (k : ℝ) ^ 2) by ring,
          abs_neg, abs_of_nonneg hcoeff_nn]
      have hnorm_e : ‖Complex.exp ((-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 : ℂ) * (t : ℂ))‖ ≤
          Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (z₀.1 / 2)) := by
        have hcast : (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 : ℂ) * (t : ℂ) =
            ((-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t : ℝ) : ℂ) := by push_cast; ring
        rw [hcast, ← Complex.ofReal_exp, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (by nlinarith [hcoeff_nn, ht_ge])
      rw [hnorm_c]
      have h1 := mul_le_mul_of_nonneg_left (hB l t) (Nat.cast_nonneg (α := ℝ) (i.choose l))
      have h2 := mul_le_mul_of_nonneg_left hnorm_e (pow_nonneg hcoeff_nn (i - l))
      have hB_l_nn : 0 ≤ B l := hBnn l
      calc (i.choose l : ℝ) * ‖iteratedDeriv l (fun s : ℝ ↦ (b s : ℂ)) t‖ *
              ((4 * Real.pi ^ 2 * (k : ℝ) ^ 2) ^ (i - l) *
                ‖Complex.exp ((-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 : ℂ) * (t : ℂ))‖)
          ≤ ((i.choose l : ℝ) * B l) *
              ((4 * Real.pi ^ 2 * (k : ℝ) ^ 2) ^ (i - l) *
                Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (z₀.1 / 2))) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (i.choose l : ℝ) * B l * (4 * Real.pi ^ 2 * (k : ℝ) ^ 2) ^ (i - l) *
              Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (z₀.1 / 2)) := by ring
    · have hopen_out : IsOpen (Metric.closedBall z₀.1 b.rOut)ᶜ :=
        Metric.isClosed_closedBall.isOpen_compl
      have hevq : f k =ᶠ[𝓝 t] 0 := by
        refine Filter.mem_of_superset (hopen_out.mem_nhds ht) fun s hs ↦ ?_
        have hdist : b.rOut ≤ dist s z₀.1 := by
          rw [mem_compl_iff, Metric.mem_closedBall, not_le] at hs
          exact hs.le
        change (b s : ℂ) * Complex.exp ((-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 : ℂ) * (s : ℂ)) = 0
        rw [b.zero_of_le_dist hdist, Complex.ofReal_zero, zero_mul]
      rw [hevq.iteratedDeriv_eq i, iteratedDeriv_const_zero, norm_zero]
      exact mul_nonneg (Finset.sum_nonneg fun l _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (hBnn l)) (pow_nonneg hcoeff_nn _)) (Real.exp_pos _).le
  have hg_bound : ∀ (j : ℕ) (k : ℤ) (r : ℝ),
      ‖iteratedDeriv j (g k) r‖ = (2 * Real.pi * |(k : ℝ)|) ^ j := fun j k r ↦ by
    rw [iteratedDeriv_cexp_const_mul, norm_mul, norm_pow]
    have hnorm_c : ‖(2 * Real.pi * Complex.I * (k : ℂ))‖ = 2 * Real.pi * |(k : ℝ)| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast]
    have hnorm_e : ‖Complex.exp ((2 * Real.pi * Complex.I * (k : ℂ)) * (r : ℂ))‖ = 1 := by
      have hre : ((2 * Real.pi * Complex.I * (k : ℂ)) * (r : ℂ)).re = 0 := by
        have heq : (2 * Real.pi * Complex.I * (k : ℂ)) * (r : ℂ) =
            ((2 * Real.pi * (k : ℝ) * r : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      rw [Complex.norm_exp, hre, Real.exp_zero]
    rw [hnorm_c, hnorm_e, mul_one]
  let v : ℕ → ℤ → ℝ := fun n k ↦
    C * (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
      (∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) * B l *
        (4 * Real.pi ^ 2 * (k : ℝ) ^ 2) ^ (i - l)) *
      (2 * Real.pi * |(k : ℝ)|) ^ (n - i)) *
      Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (z₀.1 / 2))
  have hv_sum : ∀ n : ℕ, Summable (v n) := fun n ↦ by
    have hv_eq : v n = fun k : ℤ ↦
        ∑ i ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (i + 1),
          (C * (n.choose i : ℝ) * (i.choose l : ℝ) * B l *
            (4 * Real.pi ^ 2) ^ (i - l) * (2 * Real.pi) ^ (n - i)) *
            (|(k : ℝ)| ^ (2 * (i - l) + (n - i)) *
              Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (z₀.1 / 2))) := funext fun k ↦ by
      dsimp only [v]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [mul_pow, mul_pow, ← sq_abs (k : ℝ), ← pow_mul, pow_add]
      ring
    rw [hv_eq]
    refine summable_sum fun i _ ↦ summable_sum fun l _ ↦ ?_
    exact (summable_exp_heat1D_poly (half_pos ht₀) _).mul_left _
  have hF_bound : ∀ (n : ℕ) (k : ℤ) (z : ℝ × (Fin 1 → ℝ)),
      ‖iteratedFDeriv ℝ n (F k) z‖ ≤ v n k := fun n k z ↦ by
    have hrew : F k = fun w ↦ (a k * (f k ∘ p₁) w) * (g k ∘ p₂) w := rfl
    rw [hrew]
    refine (norm_iteratedFDeriv_mul_le (contDiff_const.mul ((hf_cd k).comp p₁.contDiff))
      ((hg_cd k).comp p₂.contDiff) z (by simp)).trans ?_
    have hfactor : v n k = ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) *
          (C * ((∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) * B l *
            (4 * Real.pi ^ 2 * (k : ℝ) ^ 2) ^ (i - l)) *
            Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (z₀.1 / 2)))) *
          (2 * Real.pi * |(k : ℝ)|) ^ (n - i) := by
      dsimp only [v]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfactor]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hleft : ‖iteratedFDeriv ℝ i (fun w ↦ a k * (f k ∘ p₁) w) z‖ ≤
        C * ((∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) * B l *
          (4 * Real.pi ^ 2 * (k : ℝ) ^ 2) ^ (i - l)) *
          Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (z₀.1 / 2))) := by
      have hsmul : (fun w ↦ a k * (f k ∘ p₁) w) = a k • (f k ∘ p₁) := rfl
      rw [hsmul, iteratedFDeriv_const_smul_apply
        (((hf_cd k).comp p₁.contDiff).contDiffAt.of_le (by simp)), norm_smul]
      exact mul_le_mul (hC k)
        ((norm_iteratedFDeriv_comp_clm_le p₁ hp₁ (hf_cd k) i z).trans (hf_bound i k (p₁ z)))
        (norm_nonneg _) hCnn
    have hright : ‖iteratedFDeriv ℝ (n - i) (g k ∘ p₂) z‖ ≤
        (2 * Real.pi * |(k : ℝ)|) ^ (n - i) :=
      (norm_iteratedFDeriv_comp_clm_le p₂ hp₂ (hg_cd k) (n - i) z).trans_eq
        (hg_bound (n - i) k (p₂ z))
    have hsum_nn : 0 ≤ ∑ l ∈ Finset.range (i + 1),
        (i.choose l : ℝ) * B l * (4 * Real.pi ^ 2 * (k : ℝ) ^ 2) ^ (i - l) :=
      Finset.sum_nonneg fun l _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hBnn l))
        (pow_nonneg (by positivity) _)
    have hmul_nn : 0 ≤ (n.choose i : ℝ) *
        (C * ((∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) * B l *
          (4 * Real.pi ^ 2 * (k : ℝ) ^ 2) ^ (i - l)) *
          Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (z₀.1 / 2)))) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCnn (mul_nonneg hsum_nn (Real.exp_pos _).le))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hleft (Nat.cast_nonneg _)) hright
      (norm_nonneg _) hmul_nn
  have hsum_cd : ContDiff ℝ ∞ fun z : ℝ × (Fin 1 → ℝ) ↦ (∑' k : ℤ, F k z).re :=
    Complex.reCLM.contDiff.comp (contDiff_tsum hF_cd (fun n _ ↦ hv_sum n) fun n k z _ ↦
      hF_bound n k z)
  have hnhds : Metric.ball z₀.1 b.rIn ×ˢ (univ : Set (Fin 1 → ℝ)) ∈ 𝓝 z₀ :=
    prod_mem_nhds (Metric.ball_mem_nhds z₀.1 b.rIn_pos) univ_mem
  have hevq : (fun z : ℝ × (Fin 1 → ℝ) ↦
      torusHeatSeries a z.1 (torusQuotient 1 z.2)) =ᶠ[𝓝 z₀]
      fun z : ℝ × (Fin 1 → ℝ) ↦ (∑' k : ℤ, F k z).re := by
    refine Filter.mem_of_superset hnhds fun z hz ↦ ?_
    have hb1 : b z.1 = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hz.1)
    change (∑' k : ℤ, a k * (Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * z.1) : ℂ) *
      (fourier k ((torusQuotient 1 z.2) 0) : ℂ)).re = (∑' k : ℤ, F k z).re
    congr 1
    refine tsum_congr fun k ↦ ?_
    have hp1z : p₁ z = z.1 := rfl
    have hp2z : p₂ z = z.2 0 := rfl
    dsimp only [F, f, g]
    rw [hp1z, hp2z, hb1, Complex.ofReal_one, one_mul, torusQuotient_apply, fourier_coe_apply,
      Complex.ofReal_one, div_one]
    congr 1
    congr 1
    rw [Complex.ofReal_exp]
    congr 1; push_cast; ring
  exact (hsum_cd.contDiffAt.congr_of_eventuallyEq hevq).contDiffWithinAt

/-- Joint $(t, y) \in (0, \infty) \times \mathbb{R}$ smoothness of `torusHeatKernel1D`. -/
theorem torusHeatKernel1D_contDiffOn :
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 1 → ℝ) ↦
      torusHeatKernel1D z.1 (torusQuotient 1 z.2)) (Ioi (0 : ℝ) ×ˢ univ) := by
  have h1 := torusHeatSeries_contDiffOn (a := fun _ : ℤ ↦ (1 : ℂ)) (C := 1)
    (fun _ ↦ by simp only [norm_one, le_refl])
  refine h1.congr fun z hz ↦ ?_
  have hcmplx := torusHeatKernel1D_complex_eq hz.1 (torusQuotient 1 z.2)
  have hre := congrArg Complex.re hcmplx
  simpa only [Complex.ofReal_re, torusHeatSeries, one_mul] using hre

/-- Joint $(t, y) \in (0, \infty) \times \mathbb{R}$ smoothness of `torusHeatFlow1D w₀` for any
integrable datum $w_0$. -/
theorem torusHeatFlow1D_contDiffOn {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : Integrable w₀ volume) :
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 1 → ℝ) ↦
      torusHeatFlow1D w₀ z.1 (torusQuotient 1 z.2)) (Ioi (0 : ℝ) ×ˢ univ) := by
  let a : ℤ → ℂ := fun k ↦
    ∫ y : UnitAddTorus (Fin 1), (w₀ y : ℂ) * (fourier (-k) (y 0) : ℂ)
  have ha_bound : ∀ k : ℤ,
      ‖a k‖ ≤ ∫ y : UnitAddTorus (Fin 1), ‖w₀ y‖ := fun k ↦ by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (.of_forall fun _ ↦ norm_nonneg _) hw₀.norm (.of_forall fun y ↦ ?_))
    dsimp only
    rw [norm_mul, Complex.norm_real, fourier_apply, Circle.norm_coe, mul_one]
  exact (torusHeatSeries_contDiffOn ha_bound).congr fun z hz ↦
    torusHeatFlow1D_fourier_eq hw₀ hz.1 (torusQuotient 1 z.2)

/-- Spatial smoothness of `torusHeatFlow1D w₀ t` at every positive time $t > 0$. -/
theorem torusHeatFlow1D_contDiff_space {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : Integrable w₀ volume) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ torusHeatFlow1D w₀ t (torusQuotient 1 y) :=
  (torusHeatFlow1D_contDiffOn hw₀).comp_contDiff (contDiff_const.prodMk contDiff_id)
    fun _ ↦ ⟨ht, mem_univ _⟩

/-- Joint continuity of `torusHeatFlow1D w₀` on $[0, \infty) \times \mathbb{T}^1$ for any
continuous initial datum $w_0 \in C(\mathbb{T}^1, \mathbb{R})$. -/
theorem continuousOn_torusHeatFlow1D {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : Continuous w₀) :
    ContinuousOn (fun z : ℝ × UnitAddTorus (Fin 1) ↦ torusHeatFlow1D w₀ z.1 z.2)
      (Ici (0 : ℝ) ×ˢ univ) := by
  have hw₀_int : Integrable w₀ volume :=
    hw₀.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcont_pos : ContinuousOn
      (fun z : ℝ × UnitAddTorus (Fin 1) ↦ torusHeatFlow1D w₀ z.1 z.2)
      (Ioi (0 : ℝ) ×ˢ univ) := by
    have hq : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) (torusQuotient 1)) :=
      IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_torusQuotient 1)
    have hcont_lift : ContinuousOn
        (fun z : ℝ × (Fin 1 → ℝ) ↦ torusHeatFlow1D w₀ z.1 (torusQuotient 1 z.2))
        (Ioi (0 : ℝ) ×ˢ univ) :=
      (torusHeatFlow1D_contDiffOn hw₀_int).continuousOn
    intro p hp
    obtain ⟨y, hy⟩ := hq.surjective p
    have hy_mem : y ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (Fin 1 → ℝ)) := by
      refine ⟨?_, mem_univ _⟩
      have h1 : y.1 = p.1 := congrArg Prod.fst hy
      rw [h1]; exact hp.1
    have hcat : ContinuousAt
        (fun z : ℝ × (Fin 1 → ℝ) ↦ torusHeatFlow1D w₀ z.1 (torusQuotient 1 z.2)) y :=
      hcont_lift.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hy_mem)
    have hcat_p : ContinuousAt
        (fun z : ℝ × UnitAddTorus (Fin 1) ↦ torusHeatFlow1D w₀ z.1 z.2) p := by
      rw [ContinuousAt, ← hy, ← hq.map_nhds_eq y, Filter.tendsto_map'_iff]
      exact hcat
    exact hcat_p.continuousWithinAt
  intro p hp
  rcases eq_or_lt_of_le hp.1 with h0 | hpos
  · rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨t₁, ht₁, huni⟩ := Filter.eventually_iff_exists_mem.mp
      (torusHeatFlow1D_tendsto_uniform hw₀ (half_pos hε))
    rcases mem_nhdsGT_iff_exists_Ioo_subset.mp ht₁ with ⟨r, hr, hrsub⟩
    have hV : {x : UnitAddTorus (Fin 1) | |w₀ x - w₀ p.2| < ε / 2} ∈ 𝓝 p.2 := by
      have hopen : IsOpen {x : UnitAddTorus (Fin 1) | |w₀ x - w₀ p.2| < ε / 2} :=
        isOpen_lt (hw₀.sub continuous_const).abs continuous_const
      refine hopen.mem_nhds ?_
      simp only [mem_ofPred_eq, sub_self, abs_zero]
      exact half_pos hε
    have hnhds : Iio r ×ˢ {x : UnitAddTorus (Fin 1) | |w₀ x - w₀ p.2| < ε / 2} ∈
        𝓝 p := by
      refine prod_mem_nhds (isOpen_Iio.mem_nhds ?_) hV
      change p.1 < r; linarith [h0, hr.out]
    refine Filter.mem_of_superset
      (inter_mem_nhdsWithin (Ici (0 : ℝ) ×ˢ univ) hnhds) fun z hz ↦ ?_
    rcases hz with ⟨⟨hz0, _⟩, hzr, hzx⟩
    have hp_val : torusHeatFlow1D w₀ p.1 p.2 = w₀ p.2 :=
      torusHeatFlow1D_of_nonpos w₀ (by linarith [h0]) p.2
    change dist (torusHeatFlow1D w₀ z.1 z.2) (torusHeatFlow1D w₀ p.1 p.2) < ε
    rw [Real.dist_eq, hp_val]
    have h1 : |torusHeatFlow1D w₀ z.1 z.2 - w₀ z.2| < ε / 2 := by
      rcases eq_or_lt_of_le hz0 with hz_eq | hz_pos
      · rw [← hz_eq, torusHeatFlow1D_of_nonpos w₀ le_rfl, sub_self, abs_zero]
        exact half_pos hε
      · exact huni z.1 (hrsub ⟨hz_pos, hzr⟩) z.2
    have h2 : |w₀ z.2 - w₀ p.2| < ε / 2 := hzx
    calc |torusHeatFlow1D w₀ z.1 z.2 - w₀ p.2|
        ≤ |torusHeatFlow1D w₀ z.1 z.2 - w₀ z.2| + |w₀ z.2 - w₀ p.2| := abs_sub_le _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  · have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (UnitAddTorus (Fin 1)))) :=
      isOpen_Ioi.prod isOpen_univ
    exact (hcont_pos.continuousAt (hopen.mem_nhds ⟨hpos, mem_univ _⟩)).continuousWithinAt

/-- Heat PDE $\partial_t U = \partial_{xx} U$ for `torusHeatSeries a` at every $t > 0$ when
$a : \mathbb{Z} \to \mathbb{C}$ is bounded. -/
theorem hasDerivAt_torusHeatSeries {a : ℤ → ℂ} {C : ℝ} (hC : ∀ k : ℤ, ‖a k‖ ≤ C)
    {t : ℝ} (ht : 0 < t) (x : UnitAddTorus (Fin 1)) :
    HasDerivAt (fun s : ℝ ↦ torusHeatSeries a s x)
      (torusFunLaplacian (torusHeatSeries a t) x) t := by
  have hCnn : 0 ≤ C := (norm_nonneg (a 0)).trans (hC 0)
  let x₀ : ℝ := torusLift x 0
  have hx_eq : x = torusQuotient 1 (fun _ ↦ x₀) := by
    ext i
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    rw [torusQuotient_apply]
    simpa only [torusQuotient_apply] using
      congrFun (torusQuotient_torusLift x).symm (0 : Fin 1)
  have hupd : ∀ r : ℝ,
      Function.update x 0 (x 0 + (r : AddCircle (1 : ℝ))) =
        torusQuotient 1 (fun _ ↦ x₀ + r) := fun r ↦ by
    ext i
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    rw [Function.update_self, torusQuotient_apply, QuotientAddGroup.mk_add]
    have h0 : x 0 = (x₀ : AddCircle (1 : ℝ)) := by
      simpa only [torusQuotient_apply] using congrFun hx_eq (0 : Fin 1)
    rw [h0]
  have hsum_poly : ∀ p : ℕ, Summable fun k : ℤ ↦
      |(k : ℝ)| ^ p * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (t / 2)) :=
    fun p ↦ summable_exp_heat1D_poly (half_pos ht) p
  -- 1. Time derivative via `hasDerivAt_tsum_of_isPreconnected` on `Ioi (t / 2)`.
  let ft : ℤ → ℝ → ℂ := fun k s ↦
    a k * Complex.exp ((-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 : ℂ) * (s : ℂ)) *
      (fourier k (x 0) : ℂ)
  let ft' : ℤ → ℝ → ℂ := fun k s ↦
    a k * ((-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 : ℂ) *
      Complex.exp ((-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 : ℂ) * (s : ℂ))) * (fourier k (x 0) : ℂ)
  have hft_deriv : ∀ k : ℤ, ∀ s ∈ Ioi (t / 2),
      HasDerivAt (ft k) (ft' k s) s := fun k s _ ↦ by
    have h1 := hasDerivAt_const_mul_ofReal (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 : ℂ) s
    have h2 := ((h1.cexp).const_mul (a k)).mul_const (fourier k (x 0) : ℂ)
    exact h2.congr_deriv (by dsimp only [ft']; ring)
  have hft_bound : ∀ k : ℤ, ∀ s ∈ Ioi (t / 2),
      ‖ft' k s‖ ≤ (C * (4 * Real.pi ^ 2)) *
        (|(k : ℝ)| ^ 2 * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (t / 2))) := by
    intro k s hs
    dsimp only [ft']
    have hcoeff_nn : 0 ≤ 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 := by positivity
    rw [norm_mul, norm_mul, norm_mul, fourier_apply, Circle.norm_coe, mul_one]
    have hnc : ‖(-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 : ℂ)‖ =
        4 * Real.pi ^ 2 * |(k : ℝ)| ^ 2 := by
      have hcast : (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 : ℂ) =
          ((-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs,
        show -4 * Real.pi ^ 2 * (k : ℝ) ^ 2 = -(4 * Real.pi ^ 2 * (k : ℝ) ^ 2) by ring,
        abs_neg, abs_of_nonneg hcoeff_nn, sq_abs]
    have hne : ‖Complex.exp ((-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 : ℂ) * (s : ℂ))‖ ≤
        Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (t / 2)) := by
      have hcast : (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 : ℂ) * (s : ℂ) =
          ((-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * s : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, ← Complex.ofReal_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hs_gt : t / 2 < s := hs
      exact Real.exp_le_exp.mpr (by nlinarith [hcoeff_nn, hs_gt])
    rw [hnc]
    calc ‖a k‖ * (4 * Real.pi ^ 2 * |(k : ℝ)| ^ 2 *
            ‖Complex.exp ((-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 : ℂ) * (s : ℂ))‖)
        ≤ C * (4 * Real.pi ^ 2 * |(k : ℝ)| ^ 2 *
            Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (t / 2))) :=
          mul_le_mul (hC k) (mul_le_mul_of_nonneg_left hne (by positivity))
            (by positivity) hCnn
      _ = (C * (4 * Real.pi ^ 2)) *
            (|(k : ℝ)| ^ 2 * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (t / 2))) := by ring
  have hft0 : Summable fun k : ℤ ↦ ft k t := by
    refine Summable.of_norm_bounded ((hsum_poly 0).mul_left C) fun k ↦ ?_
    dsimp only [ft]
    have hcoeff_nn : 0 ≤ 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 := by positivity
    rw [norm_mul, norm_mul, fourier_apply, Circle.norm_coe, mul_one, pow_zero, one_mul]
    have hcast : (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 : ℂ) * (t : ℂ) =
        ((-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (hC k) (Real.exp_le_exp.mpr (by nlinarith [hcoeff_nn, ht]))
      (Real.exp_pos _).le hCnn
  have ht_mem : t ∈ Ioi (t / 2) := by change t / 2 < t; linarith
  have hderiv_t_c : HasDerivAt (fun s : ℝ ↦ ∑' k : ℤ, ft k s) (∑' k : ℤ, ft' k t) t :=
    hasDerivAt_tsum_of_isPreconnected ((hsum_poly 2).mul_left (C * (4 * Real.pi ^ 2)))
      isOpen_Ioi isPreconnected_Ioi hft_deriv hft_bound ht_mem hft0 ht_mem
  have hderiv_t : HasDerivAt (fun s : ℝ ↦ torusHeatSeries a s x)
      (∑' k : ℤ, ft' k t).re t := by
    have hreal : HasDerivAt (fun s : ℝ ↦ (∑' k : ℤ, ft k s).re)
        (∑' k : ℤ, ft' k t).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hderiv_t_c
    refine hreal.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
    dsimp only [torusHeatSeries, ft]
    congr 1; refine tsum_congr fun k ↦ ?_
    congr 1; congr 1
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  -- 2. Spatial first and second derivatives via `hasDerivAt_tsum`.
  let gx : ℤ → ℝ → ℂ := fun k r ↦
    a k * (Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) : ℂ) *
      Complex.exp ((2 * Real.pi * Complex.I * (k : ℂ)) * (r : ℂ))
  let gx' : ℤ → ℝ → ℂ := fun k r ↦
    a k * (Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) : ℂ) *
      ((2 * Real.pi * Complex.I * (k : ℂ)) *
        Complex.exp ((2 * Real.pi * Complex.I * (k : ℂ)) * (r : ℂ)))
  let gx'' : ℤ → ℝ → ℂ := fun k r ↦
    a k * (Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) : ℂ) *
      ((2 * Real.pi * Complex.I * (k : ℂ)) ^ 2 *
        Complex.exp ((2 * Real.pi * Complex.I * (k : ℂ)) * (r : ℂ)))
  have hnorm_e_ir : ∀ (k : ℤ) (r : ℝ),
      ‖Complex.exp ((2 * Real.pi * Complex.I * (k : ℂ)) * (r : ℂ))‖ = 1 := fun k r ↦ by
    have heq : (2 * Real.pi * Complex.I * (k : ℂ)) * (r : ℂ) =
        ((2 * Real.pi * (k : ℝ) * r : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    simp only [mul_zero, mul_one, sub_zero, Real.exp_zero]
  have hnorm_ik : ∀ k : ℤ,
      ‖(2 * Real.pi * Complex.I * (k : ℂ))‖ = 2 * Real.pi * |(k : ℝ)| := fun k ↦ by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast]
  have hexp_half : ∀ k : ℤ,
      Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) ≤
        Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (t / 2)) := fun k ↦ by
    have hcoeff_nn : 0 ≤ 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 := by positivity
    exact Real.exp_le_exp.mpr (by nlinarith [hcoeff_nn, ht])
  have hgx_deriv : ∀ (k : ℤ) (r : ℝ), HasDerivAt (gx k) (gx' k r) r := fun k r ↦ by
    have h1 := hasDerivAt_const_mul_ofReal (2 * Real.pi * Complex.I * (k : ℂ)) r
    exact ((h1.cexp).const_mul _).congr_deriv (by dsimp only [gx']; ring)
  have hgx'_deriv : ∀ (k : ℤ) (r : ℝ), HasDerivAt (gx' k) (gx'' k r) r := fun k r ↦ by
    have h1 := hasDerivAt_const_mul_ofReal (2 * Real.pi * Complex.I * (k : ℂ)) r
    have h2 : HasDerivAt (fun u : ℝ ↦
        (a k * (Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) : ℂ) *
          (2 * Real.pi * Complex.I * (k : ℂ))) *
          Complex.exp ((2 * Real.pi * Complex.I * (k : ℂ)) * (u : ℂ)))
        ((a k * (Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) : ℂ) *
          (2 * Real.pi * Complex.I * (k : ℂ))) *
          (Complex.exp ((2 * Real.pi * Complex.I * (k : ℂ)) * (r : ℂ)) *
            (2 * Real.pi * Complex.I * (k : ℂ)))) r :=
      (h1.cexp).const_mul _
    have hfun : gx' k = fun u : ℝ ↦
        (a k * (Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) : ℂ) *
          (2 * Real.pi * Complex.I * (k : ℂ))) *
          Complex.exp ((2 * Real.pi * Complex.I * (k : ℂ)) * (u : ℂ)) :=
      funext fun u ↦ by dsimp only [gx']; ring
    rw [hfun]
    exact h2.congr_deriv (by dsimp only [gx'']; ring)
  have hgx'_bound : ∀ (k : ℤ) (r : ℝ),
      ‖gx' k r‖ ≤ (C * (2 * Real.pi)) *
        (|(k : ℝ)| ^ 1 * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (t / 2))) := fun k r ↦ by
    dsimp only [gx']
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      hnorm_ik, hnorm_e_ir, mul_one, pow_one]
    calc ‖a k‖ * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) * (2 * Real.pi * |(k : ℝ)|)
        ≤ C * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (t / 2)) *
            (2 * Real.pi * |(k : ℝ)|) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (hC k) (hexp_half k) (Real.exp_pos _).le hCnn) (by positivity)
      _ = (C * (2 * Real.pi)) *
            (|(k : ℝ)| * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (t / 2))) := by ring
  have hgx''_bound : ∀ (k : ℤ) (r : ℝ),
      ‖gx'' k r‖ ≤ (C * (4 * Real.pi ^ 2)) *
        (|(k : ℝ)| ^ 2 * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (t / 2))) := fun k r ↦ by
    dsimp only [gx'']
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      norm_pow, hnorm_ik, hnorm_e_ir, mul_one]
    calc ‖a k‖ * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) *
            (2 * Real.pi * |(k : ℝ)|) ^ 2
        ≤ C * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (t / 2)) *
            (2 * Real.pi * |(k : ℝ)|) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (hC k) (hexp_half k) (Real.exp_pos _).le hCnn) (by positivity)
      _ = (C * (4 * Real.pi ^ 2)) *
            (|(k : ℝ)| ^ 2 * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (t / 2))) := by ring
  have hgx0 : Summable fun k : ℤ ↦ gx k 0 := by
    refine Summable.of_norm_bounded ((hsum_poly 0).mul_left C) fun k ↦ ?_
    dsimp only [gx]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      hnorm_e_ir, mul_one, pow_zero, one_mul]
    exact mul_le_mul (hC k) (hexp_half k) (Real.exp_pos _).le hCnn
  have hgx'0 : Summable fun k : ℤ ↦ gx' k 0 :=
    Summable.of_norm_bounded ((hsum_poly 1).mul_left (C * (2 * Real.pi))) fun k ↦ hgx'_bound k 0
  have hgx_eq : ∀ r : ℝ,
      torusHeatSeries a t (torusQuotient 1 fun _ ↦ r) = (∑' k : ℤ, gx k r).re := fun r ↦ by
    dsimp only [torusHeatSeries, gx]
    congr 1; refine tsum_congr fun k ↦ ?_
    simp only [torusQuotient_apply, fourier_coe_apply, Complex.ofReal_one, div_one]
  have hpd1 : ∀ r : ℝ,
      torusPartialDeriv 0 (torusHeatSeries a t) (torusQuotient 1 fun _ ↦ r) =
        (∑' k : ℤ, gx' k r).re := fun r ↦ by
    rw [torusPartialDeriv_apply]
    have hfun : (fun u : ℝ ↦ torusHeatSeries a t
        (Function.update (torusQuotient 1 fun _ ↦ r) 0
          ((torusQuotient 1 fun _ ↦ r) 0 + (u : AddCircle (1 : ℝ))))) =
        fun u : ℝ ↦ (∑' k : ℤ, gx k (r + u)).re := funext fun u ↦ by
      have hu : Function.update (torusQuotient 1 fun _ ↦ r) 0
          ((torusQuotient 1 fun _ ↦ r) 0 + (u : AddCircle (1 : ℝ))) =
          torusQuotient 1 fun _ ↦ r + u := by
        ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
        simp only [Function.update_self, torusQuotient_apply, QuotientAddGroup.mk_add]
      rw [hu, hgx_eq]
    rw [hfun]
    have hshift : HasDerivAt (fun u : ℝ ↦ r + u) 1 0 :=
      (hasDerivAt_id' (0 : ℝ)).const_add r
    have hre_d : HasDerivAt (fun s : ℝ ↦ (∑' k : ℤ, gx k s).re)
        (∑' k : ℤ, gx' k (r + 0)).re (r + 0) :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt (r + 0)
        (hasDerivAt_tsum ((hsum_poly 1).mul_left (C * (2 * Real.pi))) hgx_deriv hgx'_bound hgx0
          (r + 0))
    have hd : HasDerivAt (fun u : ℝ ↦ (∑' k : ℤ, gx k (r + u)).re)
        ((∑' k : ℤ, gx' k (r + 0)).re * 1) 0 := hre_d.comp 0 hshift
    simpa only [add_zero, mul_one] using hd.deriv
  have hlap : torusFunLaplacian (torusHeatSeries a t) x = (∑' k : ℤ, gx'' k x₀).re := by
    rw [torusFunLaplacian_apply, Fin.sum_univ_one, torusPartialDeriv_apply]
    have hfun : (fun u : ℝ ↦ torusPartialDeriv 0 (torusHeatSeries a t)
        (Function.update x 0 (x 0 + (u : AddCircle (1 : ℝ))))) =
        fun u : ℝ ↦ (∑' k : ℤ, gx' k (x₀ + u)).re := funext fun u ↦ by
      rw [hupd u, hpd1 (x₀ + u)]
    rw [hfun]
    have hshift : HasDerivAt (fun u : ℝ ↦ x₀ + u) 1 0 :=
      (hasDerivAt_id' (0 : ℝ)).const_add x₀
    have hre_d : HasDerivAt (fun s : ℝ ↦ (∑' k : ℤ, gx' k s).re)
        (∑' k : ℤ, gx'' k (x₀ + 0)).re (x₀ + 0) :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt (x₀ + 0)
        (hasDerivAt_tsum ((hsum_poly 2).mul_left (C * (4 * Real.pi ^ 2))) hgx'_deriv hgx''_bound
          hgx'0 (x₀ + 0))
    have hd : HasDerivAt (fun u : ℝ ↦ (∑' k : ℤ, gx' k (x₀ + u)).re)
        ((∑' k : ℤ, gx'' k (x₀ + 0)).re * 1) 0 := hre_d.comp 0 hshift
    simpa only [add_zero, mul_one] using hd.deriv
  have hmatch : (∑' k : ℤ, ft' k t) = ∑' k : ℤ, gx'' k x₀ := by
    refine tsum_congr fun k ↦ ?_
    dsimp only [ft', gx'']
    have hx0 : (fourier k (x 0) : ℂ) =
        Complex.exp ((2 * Real.pi * Complex.I * (k : ℂ)) * (x₀ : ℂ)) := by
      have h0 : x 0 = (x₀ : AddCircle (1 : ℝ)) := by
        simpa only [torusQuotient_apply] using congrFun hx_eq (0 : Fin 1)
      rw [h0, fourier_coe_apply, Complex.ofReal_one, div_one]
    have hexp_t : Complex.exp ((-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 : ℂ) * (t : ℂ)) =
        (Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have hsq_ik : (2 * Real.pi * Complex.I * (k : ℂ)) ^ 2 =
        (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 : ℂ) := by
      have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
      calc (2 * Real.pi * Complex.I * (k : ℂ)) ^ 2
          = 4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2 * Complex.I ^ 2 := by ring
        _ = 4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2 * (-1) := by rw [hi2]
        _ = (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 : ℂ) := by push_cast; ring
    rw [hx0, hexp_t, hsq_ik]
    ring
  rw [hlap, ← hmatch]
  exact hderiv_t

/-- Exact classical heat equation $\partial_t (P_t w_0) = \partial_{xx} (P_t w_0)$ at every
$t > 0$ for any integrable initial datum $w_0$. -/
theorem hasDerivAt_torusHeatFlow1D {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : Integrable w₀ volume) {t : ℝ} (ht : 0 < t) (x : UnitAddTorus (Fin 1)) :
    HasDerivAt (fun s : ℝ ↦ torusHeatFlow1D w₀ s x)
      (torusFunLaplacian (torusHeatFlow1D w₀ t) x) t := by
  let a : ℤ → ℂ := fun k ↦
    ∫ y : UnitAddTorus (Fin 1), (w₀ y : ℂ) * (fourier (-k) (y 0) : ℂ)
  have ha_bound : ∀ k : ℤ,
      ‖a k‖ ≤ ∫ y : UnitAddTorus (Fin 1), ‖w₀ y‖ := fun k ↦ by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (.of_forall fun _ ↦ norm_nonneg _) hw₀.norm (.of_forall fun y ↦ ?_))
    dsimp only
    rw [norm_mul, Complex.norm_real, fourier_apply, Circle.norm_coe, mul_one]
  have hd := hasDerivAt_torusHeatSeries ha_bound ht x
  have hevq : (fun s : ℝ ↦ torusHeatFlow1D w₀ s x) =ᶠ[𝓝 t]
      fun s : ℝ ↦ torusHeatSeries a s x :=
    Filter.mem_of_superset (isOpen_Ioi.mem_nhds ht) fun s hs ↦
      torusHeatFlow1D_fourier_eq hw₀ hs x
  have hfun_t : torusHeatFlow1D w₀ t = torusHeatSeries a t :=
    funext fun y ↦ torusHeatFlow1D_fourier_eq hw₀ ht y
  rw [hfun_t]
  exact hd.congr_of_eventuallyEq hevq

/-- For any continuous initial profile $w_0 \in C(\mathbb{T}^1, \mathbb{R})$ and horizon $T$,
the periodic heat flow $(t, x) \mapsto (P_t w_0)(x)$ is a classical linear heat solution to
$\partial_t w = \partial_{xx} w$ with $w(0, \cdot) = w_0$. -/
theorem isClassicalLinearHeatSolution_torusHeatFlow1D (T : ℝ)
    {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀) :
    IsClassicalLinearHeatSolution T 0 0 w₀ (fun z ↦ torusHeatFlow1D w₀ z.1 z.2) := by
  have hw₀_int : Integrable w₀ volume :=
    hw₀.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨(continuousOn_torusHeatFlow1D hw₀).mono (prod_mono Icc_subset_Ici_self Subset.rfl),
    (torusHeatFlow1D_contDiffOn hw₀_int).mono (prod_mono Ioc_subset_Ioi_self Subset.rfl),
    fun x ↦ torusHeatFlow1D_of_nonpos w₀ le_rfl x, fun t ht x ↦ ?_⟩
  have hd := (hasDerivAt_torusHeatFlow1D hw₀_int ht.1 x).hasDerivWithinAt (s := Ioc 0 T)
  simpa only [Pi.zero_apply, sub_zero, zero_mul, add_zero] using hd

end SmoothnessAndPDE

end ProbabilityTheory
