module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-!
# Lévy Concentration, Polynomial Small-Ball Bounds, and Toeplitz Quantitative Invertibility

This module develops the Lévy concentration function, small-ball bounds for monic polynomials and
randomly diagonally perturbed matrices (including random Toeplitz matrices), and unconditional base
cases and sharpness witnesses for the Rudelson–Vershynin linear-form small-ball inequality and the
Carbery–Wright polynomial anti-concentration inequality under standard Lean axioms.

## Main declarations

- `PaperLib.ProbabilityTheory.levyConcentration`,
  `PaperLib.ProbabilityTheory.levyConcentration_le_iff`: the Lévy concentration function
  $\sup_{t \in E} \mu(\{\omega : \|X(\omega) - t\| < \delta\})$, together with its upper-bound
  characterization, monotonicity, bounds, real–complex invariance, Dirac witness, and standard
  Gaussian bounds.
- `PaperLib.ProbabilityTheory.measureReal_norm_eval_lt_le`,
  `PaperLib.ProbabilityTheory.measureReal_norm_eval_ofReal_lt_le`,
  `PaperLib.ProbabilityTheory.measureReal_abs_eval_lt_le`: small-ball bounds for monic polynomials
  evaluated at complex or real random variables.
- `PaperLib.Matrix.finToeplitz`,
  `PaperLib.ProbabilityTheory.measureReal_det_smul_one_add_lt_le`,
  `PaperLib.ProbabilityTheory.measureReal_abs_det_smul_one_add_lt_le`,
  `PaperLib.ProbabilityTheory.measureReal_norm_det_toeplitz_lt_le`,
  `PaperLib.ProbabilityTheory.measureReal_abs_det_toeplitz_lt_le`: finite Toeplitz matrices,
  diagonal-perturbation small-ball bounds, and random Toeplitz quantitative invertibility bounds.
- `PaperLib.ProbabilityTheory.rudelsonVershyninSmallBall_one`,
  `PaperLib.ProbabilityTheory.exists_gaussianReal_smallBall_gt_of_le_zero`,
  `PaperLib.ProbabilityTheory.carberyWrightPolynomialAntiConc_of_dirac`,
  `PaperLib.ProbabilityTheory.carberyWrightPolynomialAntiConc_of_totalDegree_zero`,
  `PaperLib.ProbabilityTheory.exists_nonLogConcave_violates_carberyWright`: unconditional base cases
  and constant/log-concavity sharpness witnesses for linear-form and polynomial anti-concentration.

## References

- C.-G. Esseen, *On the concentration function of a sum of independent random variables*,
  Z. Wahrsch. Verw. Gebiete **9** (1968), 290–308, DOI: `10.1007/bf00531753`.
- M. Rudelson and R. Vershynin, *Smallest singular value of a random rectangular matrix*,
  Comm. Pure Appl. Math. **62** (2009), no. 12, 1707–1739, DOI: `10.1002/cpa.20294`.
- M. Rudelson and R. Vershynin, *Small ball probabilities for linear images of high-dimensional
  distributions*, Int. Math. Res. Not. IMRN **2015** (2015), no. 19, 9594–9617,
  DOI: `10.1093/imrn/rnu243`.
- A. Carbery and J. Wright, *Distributional and $L^q$ norm inequalities for polynomials over
  convex bodies in $\mathbb{R}^n$*, Math. Res. Lett. **8** (2001), no. 3, 233–248,
  DOI: `10.4310/mrl.2001.v8.n3.a1`.
- R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data Science*,
  Cambridge University Press, 2018, DOI: `10.1017/9781108231596`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Polynomial

namespace PaperLib.ProbabilityTheory

/-! ### 1. Lévy Concentration Function -/

section LevyConcentration

variable {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]

/-- The Lévy concentration function of a map `X : Ω → E` under `μ` at radius `δ`:
$\sup_{t \in E} \mu(\{\omega : \|X(\omega) - t\| < \delta\})$. -/
@[expose]
def levyConcentration (μ : Measure Ω) (X : Ω → E) (δ : ℝ) : ℝ :=
  ⨆ t : E, μ.real {ω | ‖X ω - t‖ < δ}

/-- The Lévy concentration function is always nonnegative. -/
theorem levyConcentration_nonneg (μ : Measure Ω) (X : Ω → E) (δ : ℝ) :
    0 ≤ levyConcentration μ X δ :=
  Real.iSup_nonneg fun _ ↦ measureReal_nonneg

/-- For a finite measure, `levyConcentration μ X δ` is bounded above by `μ.real Set.univ`. -/
theorem levyConcentration_le_univ (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → E) (δ : ℝ) :
    levyConcentration μ X δ ≤ μ.real Set.univ :=
  ciSup_le fun _ ↦ measureReal_mono (Set.subset_univ _)

/-- For a probability measure, `levyConcentration μ X δ ≤ 1`. -/
theorem levyConcentration_le_one (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → E) (δ : ℝ) :
    levyConcentration μ X δ ≤ 1 := by
  simpa using levyConcentration_le_univ μ X δ

/-- Every ball probability `μ.real {ω | ‖X ω - t‖ < δ}` is at most `levyConcentration μ X δ`. -/
theorem measureReal_norm_sub_lt_le_levyConcentration (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Ω → E) (t : E) (δ : ℝ) :
    μ.real {ω | ‖X ω - t‖ < δ} ≤ levyConcentration μ X δ :=
  le_ciSup (f := fun s : E ↦ μ.real {ω | ‖X ω - s‖ < δ})
    ⟨μ.real Set.univ, Set.forall_mem_range.mpr fun _ ↦ measureReal_mono (Set.subset_univ _)⟩ t

/-- Every centered ball probability `μ.real {ω | ‖X ω‖ < δ}` is at most
`levyConcentration μ X δ`. -/
theorem measureReal_norm_lt_le_levyConcentration (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Ω → E) (δ : ℝ) :
    μ.real {ω | ‖X ω‖ < δ} ≤ levyConcentration μ X δ := by
  simpa using measureReal_norm_sub_lt_le_levyConcentration μ X 0 δ

/-- Monotonicity of `levyConcentration` in the radius `δ`. -/
theorem levyConcentration_mono (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → E)
    {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    levyConcentration μ X δ₁ ≤ levyConcentration μ X δ₂ :=
  ciSup_le fun t ↦ (measureReal_mono fun _ h ↦ lt_of_lt_of_le h hδ).trans
    (measureReal_norm_sub_lt_le_levyConcentration μ X t δ₂)

/-- For nonpositive radius `δ ≤ 0`, `levyConcentration μ X δ = 0`. -/
@[simp]
theorem levyConcentration_nonpos (μ : Measure Ω) (X : Ω → E) {δ : ℝ} (hδ : δ ≤ 0) :
    levyConcentration μ X δ = 0 := by
  have hempty : ∀ t : E, {ω | ‖X ω - t‖ < δ} = ∅ := fun t ↦ by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact hδ.trans (norm_nonneg _)
  simp [levyConcentration, hempty]

/-- Upper-bound characterization of `PaperLib.ProbabilityTheory.levyConcentration`: for a finite
measure `μ`, `levyConcentration μ X δ ≤ b` holds if and only if every open ball of radius `δ` has
`μ.real`-measure at most `b`. -/
theorem levyConcentration_le_iff (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → E)
    (δ b : ℝ) :
    levyConcentration μ X δ ≤ b ↔ ∀ t : E, μ.real {ω | ‖X ω - t‖ < δ} ≤ b :=
  ciSup_le_iff
    ⟨μ.real Set.univ, Set.forall_mem_range.mpr fun _ ↦ measureReal_mono (Set.subset_univ _)⟩

/-- Closed-ball bound from a family of open-ball `levyConcentration` upper bounds. -/
theorem measureReal_norm_sub_le_le_of_levyConcentration (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Ω → E) {t : E} {δ b : ℝ}
    (hb : ∀ η : ℝ, 0 < η → levyConcentration μ X (δ + η) ≤ b) :
    μ.real {ω | ‖X ω - t‖ ≤ δ} ≤ b := by
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  have h1 : μ.real {ω | ‖X ω - t‖ ≤ δ} ≤ μ.real {ω | ‖X ω - t‖ < δ + η} :=
    measureReal_mono fun _ hx ↦ lt_of_le_of_lt hx (lt_add_of_pos_right δ hη)
  have h2 := h1.trans (measureReal_norm_sub_lt_le_levyConcentration μ X t (δ + η))
  have h3 := h2.trans (hb η hη)
  linarith

/-- Viewing a real random variable as complex does not increase its Lévy concentration. -/
theorem levyConcentration_ofReal_le (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → ℝ) (δ : ℝ) :
    levyConcentration μ (fun ω ↦ (X ω : ℂ)) δ ≤ levyConcentration μ X δ := by
  refine ciSup_le fun t ↦ ?_
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (measureReal_norm_sub_lt_le_levyConcentration μ X t.re δ)
  have hre : |X ω - t.re| ≤ ‖(X ω : ℂ) - t‖ := by
    simpa [Complex.sub_re, Complex.ofReal_re] using
      Complex.abs_re_le_norm ((X ω : ℂ) - t)
  exact lt_of_le_of_lt hre hω

/-- Viewing a real random variable as complex preserves its Lévy concentration exactly. -/
theorem levyConcentration_ofReal_eq (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → ℝ) (δ : ℝ) :
    levyConcentration μ (fun ω ↦ (X ω : ℂ)) δ = levyConcentration μ X δ := by
  refine le_antisymm (levyConcentration_ofReal_le μ X δ) (ciSup_le fun t ↦ ?_)
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (measureReal_norm_sub_lt_le_levyConcentration μ (fun ω ↦ (X ω : ℂ)) (t : ℂ) δ)
  simpa [← Complex.ofReal_sub, Complex.norm_real] using hω

/-- Dirac measures have Lévy concentration `1` at every positive radius. -/
theorem levyConcentration_dirac (c : Ω) (X : Ω → E) {δ : ℝ} (hδ : 0 < δ) :
    levyConcentration (Measure.dirac c) X δ = 1 := by
  refine le_antisymm (levyConcentration_le_one _ _ _) ?_
  have h1 : (Measure.dirac c).real {ω | ‖X ω - X c‖ < δ} = 1 := by
    simp [measureReal_def, hδ]
  rw [← h1]
  exact measureReal_norm_sub_lt_le_levyConcentration (Measure.dirac c) X (X c) δ

/-- The standard normal distribution satisfies `levyConcentration (gaussianReal 0 1) id δ ≤
(2 / √(2π)) * δ` for all `δ ≥ 0`. -/
theorem levyConcentration_gaussianReal_le_mul {δ : ℝ} (hδ : 0 ≤ δ) :
    levyConcentration (gaussianReal 0 1) id δ ≤ (2 / Real.sqrt (2 * Real.pi)) * δ := by
  refine ciSup_le fun t ↦ ?_
  have hset : {x : ℝ | ‖id x - t‖ < δ} = Set.Ioo (t - δ) (t + δ) := by
    ext x
    simp only [Set.mem_ofPred_eq, id_eq, Real.norm_eq_abs, abs_sub_lt_iff, Set.mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [hset, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun x _ ↦
      gaussianPDFReal_nonneg 0 1 x)]
  have hbound : ∀ x ∈ Set.Ioo (t - δ) (t + δ),
      gaussianPDFReal 0 1 x ≤ (Real.sqrt (2 * Real.pi))⁻¹ := fun x _ ↦ by
    rw [gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x))
        (by norm_num)))
  calc ∫ x in Set.Ioo (t - δ) (t + δ), gaussianPDFReal 0 1 x
      ≤ ∫ _ in Set.Ioo (t - δ) (t + δ), (Real.sqrt (2 * Real.pi))⁻¹ :=
        setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
          (integrableOn_const (by simp)) measurableSet_Ioo hbound
    _ = (volume.real (Set.Ioo (t - δ) (t + δ))) * (Real.sqrt (2 * Real.pi))⁻¹ := by
        simp [smul_eq_mul]
    _ = (2 / Real.sqrt (2 * Real.pi)) * δ := by
        rw [Real.volume_real_Ioo, show (t + δ) - (t - δ) = 2 * δ by ring,
          max_eq_left (by linarith)]
        ring

/-- For every radius `δ : ℝ`, the standard normal distribution satisfies
`levyConcentration (gaussianReal 0 1) id δ < 1`. -/
theorem levyConcentration_gaussianReal_lt_one (δ : ℝ) :
    levyConcentration (gaussianReal 0 1) id δ < 1 := by
  by_cases hδ : δ ≤ 0
  · rw [levyConcentration_nonpos _ _ hδ]
    norm_num
  push Not at hδ
  let μ : Measure ℝ := gaussianReal 0 1
  have hpos_int : ∀ a b : ℝ, a < b → 0 < μ.real (Set.Ioo a b) := fun a b hab ↦ by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun x _ ↦
        gaussianPDFReal_nonneg 0 1 x)]
    refine (integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun x ↦ gaussianPDFReal_nonneg 0 1 x)
      (integrable_gaussianPDFReal 0 1).integrableOn).mpr ?_
    have hsub : Set.Ioo a b ⊆ Function.support (gaussianPDFReal 0 1) := fun x _ ↦
      (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
    rw [Measure.restrict_apply' measurableSet_Ioo, Set.inter_eq_self_of_subset_right hsub]
    simp [hab]
  let c : ℝ := min (μ.real (Set.Ioo (-δ - 1) (-δ))) (μ.real (Set.Ioo δ (δ + 1)))
  have hc : 0 < c := lt_min (hpos_int (-δ - 1) (-δ) (by linarith))
    (hpos_int δ (δ + 1) (by linarith))
  suffices hle : levyConcentration μ id δ ≤ 1 - c from lt_of_le_of_lt hle (by linarith)
  refine ciSup_le fun t ↦ ?_
  have hcomp : ∀ s : Set ℝ, MeasurableSet s → Disjoint {x : ℝ | ‖id x - t‖ < δ} s →
      μ.real {x : ℝ | ‖id x - t‖ < δ} ≤ 1 - μ.real s := fun s hs hdisj ↦ by
    have hsum : μ.real ({x : ℝ | ‖id x - t‖ < δ} ∪ s) =
        μ.real {x : ℝ | ‖id x - t‖ < δ} + μ.real s :=
      measureReal_union hdisj hs (measure_ne_top μ _) (measure_ne_top μ _)
    have hle1 : μ.real ({x : ℝ | ‖id x - t‖ < δ} ∪ s) ≤ 1 := by
      simp
    linarith
  by_cases ht : 0 ≤ t
  · have hdisj : Disjoint {x : ℝ | ‖id x - t‖ < δ} (Set.Ioo (-δ - 1) (-δ)) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
        simp only [Set.mem_ofPred_eq, id_eq, Real.norm_eq_abs, abs_sub_lt_iff] at hx1
        linarith [hx2.2]
    have hle := hcomp _ measurableSet_Ioo hdisj
    have hmin : c ≤ μ.real (Set.Ioo (-δ - 1) (-δ)) := min_le_left _ _
    linarith
  · have hdisj : Disjoint {x : ℝ | ‖id x - t‖ < δ} (Set.Ioo δ (δ + 1)) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
        simp only [Set.mem_ofPred_eq, id_eq, Real.norm_eq_abs, abs_sub_lt_iff] at hx1
        linarith [hx2.1]
    have hle := hcomp _ measurableSet_Ioo hdisj
    have hmin : c ≤ μ.real (Set.Ioo δ (δ + 1)) := min_le_right _ _
    linarith

end LevyConcentration

/-! ### 2. Small Polynomial Values -/

section SmallPolynomialValues

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Small-ball bound for a monic complex polynomial evaluated at a complex random variable:
$\mu(\{\omega : \|P(X(\omega))\| < \varepsilon^{\deg P}\}) \le
(\deg P)\,\mathcal{L}(X, \varepsilon)$. -/
theorem measureReal_norm_eval_lt_le (μ : Measure Ω) [IsFiniteMeasure μ]
    {P : ℂ[X]} (hP : P.Monic) (X : Ω → ℂ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ‖P.eval (X ω)‖ < ε ^ P.natDegree} ≤
      (P.natDegree : ℝ) * levyConcentration μ X ε := by
  have hsplits : P.Splits := IsAlgClosed.splits P
  have hsub : {ω | ‖P.eval (X ω)‖ < ε ^ P.natDegree} ⊆
      ⋃ r ∈ P.roots.toFinset, {ω | ‖X ω - r‖ < ε} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, Multiset.mem_toFinset, Set.mem_ofPred_eq, not_exists,
      not_lt] at hnot
    have hprod_le : ∀ s : Multiset ℂ, (∀ r ∈ s, ε ≤ ‖X ω - r‖) →
        ε ^ s.card ≤ (s.map fun r ↦ ‖X ω - r‖).prod := fun s hs ↦ by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
        have ha : ε ≤ ‖X ω - a‖ := hs a (Multiset.mem_cons_self a s)
        have hrest : ε ^ s.card ≤ (s.map fun r ↦ ‖X ω - r‖).prod :=
          ih fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr)
        exact mul_le_mul ha hrest (by positivity) (norm_nonneg _)
    have hnorm_prod : ∀ s : Multiset ℂ,
        ‖(s.map fun r ↦ X ω - r).prod‖ = (s.map fun r ↦ ‖X ω - r‖).prod := fun s ↦ by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih => simp [ih]
    have hprod := hprod_le P.roots hnot
    have heval : ‖P.eval (X ω)‖ = (P.roots.map fun r ↦ ‖X ω - r‖).prod := by
      rw [hsplits.eval_eq_prod_roots_of_monic hP (X ω)]
      exact hnorm_prod P.roots
    rw [← hsplits.natDegree_eq_card_roots] at hprod
    rw [← heval] at hprod
    exact not_le_of_gt hω hprod
  have hmeas_union : μ.real {ω | ‖P.eval (X ω)‖ < ε ^ P.natDegree} ≤
      ∑ r ∈ P.roots.toFinset, μ.real {ω | ‖X ω - r‖ < ε} :=
    (measureReal_mono hsub (measure_ne_top μ _)).trans
      (measureReal_biUnion_finset_le P.roots.toFinset fun r ↦ {ω | ‖X ω - r‖ < ε})
  have hsum_le : ∑ r ∈ P.roots.toFinset, μ.real {ω | ‖X ω - r‖ < ε} ≤
      (P.roots.toFinset.card : ℝ) * levyConcentration μ X ε := by
    calc ∑ r ∈ P.roots.toFinset, μ.real {ω | ‖X ω - r‖ < ε}
        ≤ ∑ _r ∈ P.roots.toFinset, levyConcentration μ X ε :=
          Finset.sum_le_sum fun r _ ↦ measureReal_norm_sub_lt_le_levyConcentration μ X r ε
      _ = (P.roots.toFinset.card : ℝ) * levyConcentration μ X ε := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hcard_le : (P.roots.toFinset.card : ℝ) ≤ P.natDegree := by
    exact_mod_cast (Multiset.toFinset_card_le P.roots).trans hsplits.natDegree_eq_card_roots.symm.le
  exact hmeas_union.trans (hsum_le.trans (mul_le_mul_of_nonneg_right hcard_le
    (levyConcentration_nonneg μ X ε)))

/-- Small-ball bound for a monic complex polynomial evaluated at a real random variable. -/
theorem measureReal_norm_eval_ofReal_lt_le (μ : Measure Ω) [IsFiniteMeasure μ]
    {P : ℂ[X]} (hP : P.Monic) (X : Ω → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ‖P.eval (X ω : ℂ)‖ < ε ^ P.natDegree} ≤
      (P.natDegree : ℝ) * levyConcentration μ X ε := by
  refine (measureReal_norm_eval_lt_le μ hP (fun ω ↦ (X ω : ℂ)) hε).trans ?_
  exact mul_le_mul_of_nonneg_left (levyConcentration_ofReal_le μ X ε) (Nat.cast_nonneg _)

/-- Small-ball bound for a monic real polynomial evaluated at a real random variable. -/
theorem measureReal_abs_eval_lt_le (μ : Measure Ω) [IsFiniteMeasure μ]
    {P : ℝ[X]} (hP : P.Monic) (X : Ω → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | |P.eval (X ω)| < ε ^ P.natDegree} ≤
      (P.natDegree : ℝ) * levyConcentration μ X ε := by
  let Pc : ℂ[X] := P.map Complex.ofRealHom
  have hPc : Pc.Monic := hP.map Complex.ofRealHom
  have hdeg : Pc.natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective P
  have hset : {ω | |P.eval (X ω)| < ε ^ P.natDegree} =
      {ω | ‖Pc.eval (X ω : ℂ)‖ < ε ^ Pc.natDegree} := by
    ext ω
    have hev : Pc.eval (X ω : ℂ) = ((P.eval (X ω) : ℝ) : ℂ) := by
      simpa [Pc, Polynomial.eval_map] using
        (Polynomial.hom_eval₂ P (RingHom.id ℝ) Complex.ofRealHom (X ω)).symm
    simp only [Set.mem_ofPred_eq, hdeg, hev, Complex.norm_real, Real.norm_eq_abs]
  rw [hset, ← hdeg]
  exact measureReal_norm_eval_ofReal_lt_le μ hPc X hε

end SmallPolynomialValues

end PaperLib.ProbabilityTheory

/-! ### 3. Random Matrix Diagonal Perturbations and Toeplitz Determinants -/

namespace PaperLib.Matrix

section ToeplitzMatrix

/-- The $n \times n$ Toeplitz matrix built from a sequence $a_0, \dots, a_{2n-2}$, with $(i, j)$
entry $a_{n - 1 + i - j}$ and constant main diagonal $a_{n - 1}$. -/
@[expose]
def finToeplitz {R : Type*} (n : ℕ) (a : Fin (2 * n - 1) → R) :
    _root_.Matrix (Fin n) (Fin n) R :=
  _root_.Matrix.of fun i j ↦ a ⟨n - 1 + i.1 - j.1, by omega⟩

/-- Entrywise evaluation of `PaperLib.Matrix.finToeplitz`. -/
@[simp, grind =]
theorem finToeplitz_apply {R : Type*} (n : ℕ) (a : Fin (2 * n - 1) → R)
    (i j : Fin n) :
    finToeplitz n a i j = a ⟨n - 1 + i.1 - j.1, by omega⟩ :=
  rfl

/-- Mapping a function over the entries of a Toeplitz matrix commutes with
`PaperLib.Matrix.finToeplitz`. -/
theorem finToeplitz_map {R S : Type*} (n : ℕ) (a : Fin (2 * n - 1) → R)
    (f : R → S) :
    (finToeplitz n a).map f = finToeplitz n (f ∘ a) := by
  ext i j
  rfl

/-- Diagonal/off-diagonal decomposition of a Toeplitz matrix for `1 ≤ n`. -/
theorem finToeplitz_eq_smul_one_add {R : Type*} [Ring R] {n : ℕ} (hn : 1 ≤ n)
    (a : Fin (2 * n - 1) → R) :
    finToeplitz n a = a ⟨n - 1, by omega⟩ • (1 : _root_.Matrix (Fin n) (Fin n) R) +
      _root_.Matrix.of fun i j : Fin n ↦
        if i = j then 0 else a ⟨n - 1 + i.1 - j.1, by omega⟩ := by
  ext i j
  by_cases hij : i = j
  · subst hij
    have hi : i.1 < n := i.isLt
    have hidx : (⟨n - 1 + i.1 - i.1, by omega⟩ : Fin (2 * n - 1)) = ⟨n - 1, by omega⟩ := by
      apply Fin.ext
      dsimp only
      omega
    simp only [finToeplitz_apply, hidx, _root_.Matrix.add_apply, _root_.Matrix.smul_apply,
      _root_.Matrix.one_apply_eq, smul_eq_mul, mul_one, _root_.Matrix.of_apply, ite_true, add_zero]
  · simp [hij]

end ToeplitzMatrix

end PaperLib.Matrix

namespace PaperLib.ProbabilityTheory

section RandomMatrixDeterminant

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Quantitative invertibility / small-ball bound for the determinant of `X ω • 1 + B ω` over `ℂ`,
when `X` and `B` are independent. -/
theorem measureReal_det_smul_one_add_lt_le {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Ω → ℂ} (hX : Measurable X) {B : Ω → Matrix (Fin n) (Fin n) ℂ} (hB : Measurable B)
    (hXB : IndepFun X B μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ‖(X ω • (1 : Matrix (Fin n) (Fin n) ℂ) + B ω).det‖ < ε ^ n} ≤
      (n : ℝ) * levyConcentration μ X ε := by
  let S : Set (ℂ × Matrix (Fin n) (Fin n) ℂ) :=
    {p | ‖(p.1 • (1 : Matrix (Fin n) (Fin n) ℂ) + p.2).det‖ < ε ^ n}
  have hS_cont : Continuous fun p : ℂ × Matrix (Fin n) (Fin n) ℂ ↦
      ‖(p.1 • (1 : Matrix (Fin n) (Fin n) ℂ) + p.2).det‖ :=
    ((continuous_fst.smul continuous_const).add continuous_snd).matrix_det.norm
  have hS_meas : MeasurableSet S :=
    (isOpen_lt hS_cont continuous_const).measurableSet
  have hpre : {ω | ‖(X ω • (1 : Matrix (Fin n) (Fin n) ℂ) + B ω).det‖ < ε ^ n} =
      (fun ω ↦ (X ω, B ω)) ⁻¹' S := rfl
  have hmap_eq : μ.map (fun ω ↦ (X ω, B ω)) = (μ.map X).prod (μ.map B) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hB.aemeasurable).mp hXB
  have hmeas_pair : Measurable (fun ω ↦ (X ω, B ω)) := hX.prodMk hB
  have hmeas_eq : μ {ω | ‖(X ω • (1 : Matrix (Fin n) (Fin n) ℂ) + B ω).det‖ < ε ^ n} =
      ((μ.map X).prod (μ.map B)) S := by
    rw [hpre, ← Measure.map_apply hmeas_pair hS_meas, hmap_eq]
  have hprod_eval : ((μ.map X).prod (μ.map B)) S =
      ∫⁻ b, (μ.map X) {x | (x, b) ∈ S} ∂(μ.map B) := by
    rw [Measure.prod_apply_symm hS_meas]
    rfl
  have hslice_le : ∀ b : Matrix (Fin n) (Fin n) ℂ,
      (μ.map X) {x | (x, b) ∈ S} ≤ ENNReal.ofReal ((n : ℝ) * levyConcentration μ X ε) := by
    intro b
    have hpre_b : MeasurableSet {x : ℂ | (x, b) ∈ S} :=
      hS_meas.preimage (measurable_id.prodMk measurable_const)
    rw [Measure.map_apply hX hpre_b]
    have hset_eq : X ⁻¹' {x : ℂ | (x, b) ∈ S} =
        {ω | ‖(-b).charpoly.eval (X ω)‖ < ε ^ (-b).charpoly.natDegree} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, Matrix.eval_charpoly,
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, sub_neg_eq_add]
      have hmat : X ω • (1 : Matrix (Fin n) (Fin n) ℂ) + b = Matrix.scalar (Fin n) (X ω) + b := by
        ext i j
        by_cases hij : i = j <;> simp [hij]
      rw [hmat]
    rw [hset_eq]
    have hbound := measureReal_norm_eval_lt_le μ (-b).charpoly_monic X hε
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hbound
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] using hbound)
  have hle_enn : μ {ω | ‖(X ω • (1 : Matrix (Fin n) (Fin n) ℂ) + B ω).det‖ < ε ^ n} ≤
      ENNReal.ofReal ((n : ℝ) * levyConcentration μ X ε) := by
    rw [hmeas_eq, hprod_eval]
    calc ∫⁻ b, (μ.map X) {x | (x, b) ∈ S} ∂(μ.map B)
        ≤ ∫⁻ _b, ENNReal.ofReal ((n : ℝ) * levyConcentration μ X ε) ∂(μ.map B) :=
          lintegral_mono hslice_le
      _ = ENNReal.ofReal ((n : ℝ) * levyConcentration μ X ε) * (μ.map B) Set.univ := by
          simp
      _ = ENNReal.ofReal ((n : ℝ) * levyConcentration μ X ε) := by
          have hmapB : (μ.map B) Set.univ = 1 := by
            rw [Measure.map_apply hB MeasurableSet.univ, Set.preimage_univ, measure_univ]
          rw [hmapB, mul_one]
  rw [measureReal_def, ← ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg n)
    (levyConcentration_nonneg μ X ε))]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn

/-- Quantitative invertibility / small-ball bound for the determinant of `X ω • 1 + B ω` over `ℝ`,
when `X` and `B` are independent. -/
theorem measureReal_abs_det_smul_one_add_lt_le {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Ω → ℝ} (hX : Measurable X) {B : Ω → Matrix (Fin n) (Fin n) ℝ} (hB : Measurable B)
    (hXB : IndepFun X B μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | |(X ω • (1 : Matrix (Fin n) (Fin n) ℝ) + B ω).det| < ε ^ n} ≤
      (n : ℝ) * levyConcentration μ X ε := by
  let X' : Ω → ℂ := Complex.ofReal ∘ X
  let B' : Ω → Matrix (Fin n) (Fin n) ℂ := (fun M : Matrix (Fin n) (Fin n) ℝ ↦
    M.map Complex.ofReal) ∘ B
  have hX' : Measurable X' := Complex.continuous_ofReal.measurable.comp hX
  have hB' : Measurable B' := by
    rw [Matrix.measurable_iff]
    intro i j
    exact Complex.continuous_ofReal.measurable.comp hB.eval_matrix
  have hXB' : IndepFun X' B' μ := by
    refine hXB.comp Complex.continuous_ofReal.measurable ?_
    rw [Matrix.measurable_iff]
    intro i j
    exact Complex.continuous_ofReal.measurable.comp Matrix.measurable_apply
  have hset : {ω | |(X ω • (1 : Matrix (Fin n) (Fin n) ℝ) + B ω).det| < ε ^ n} =
      {ω | ‖(X' ω • (1 : Matrix (Fin n) (Fin n) ℂ) + B' ω).det‖ < ε ^ n} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Function.comp_apply, X', B']
    have hmap : (X ω • (1 : Matrix (Fin n) (Fin n) ℝ) + B ω).map Complex.ofReal =
        (X ω : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + (B ω).map Complex.ofReal := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    have hdet : ‖((X ω : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + (B ω).map Complex.ofReal).det‖ =
        |(X ω • (1 : Matrix (Fin n) (Fin n) ℝ) + B ω).det| := by
      rw [← hmap]
      have hring : ((X ω • (1 : Matrix (Fin n) (Fin n) ℝ) + B ω).map Complex.ofReal).det =
          Complex.ofRealHom (X ω • (1 : Matrix (Fin n) (Fin n) ℝ) + B ω).det :=
        (RingHom.map_det Complex.ofRealHom _).symm
      rw [hring]
      simp [Complex.norm_real]
    rw [hdet]
  rw [hset]
  exact (measureReal_det_smul_one_add_lt_le hX' hB' hXB' hε).trans
    (mul_le_mul_of_nonneg_left (levyConcentration_ofReal_le μ X ε) (Nat.cast_nonneg n))

private theorem indepFun_coord_toeplitzOffDiag {R : Type*} [Zero R] [MeasurableSpace R]
    {μ : Measure Ω} {n : ℕ} (hn : 1 ≤ n)
    (a : Fin (2 * n - 1) → Ω → R) (ha : ∀ k, Measurable (a k)) (hind : iIndepFun a μ) :
    IndepFun (a ⟨n - 1, by omega⟩)
      (fun ω ↦ Matrix.of fun i j : Fin n ↦
        if i = j then 0 else a ⟨n - 1 + i.1 - j.1, by omega⟩ ω) μ := by
  let k₀ : Fin (2 * n - 1) := ⟨n - 1, by omega⟩
  let S : Finset (Fin (2 * n - 1)) := {k₀}
  let T : Finset (Fin (2 * n - 1)) := Finset.univ.erase k₀
  have hdisj : Disjoint S T := by
    simp [S, T]
  have hind_fin := hind.indepFun_finset S T hdisj ha
  have hmemT : ∀ (i j : Fin n), i ≠ j → ⟨n - 1 + i.1 - j.1, by omega⟩ ∈ T := by
    intro i j h
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro heq
    have hval := congrArg Fin.val heq
    dsimp only [k₀] at hval
    have hi : i.1 < n := i.isLt
    have hj : j.1 < n := j.isLt
    exact h (Fin.ext (by omega))
  let f₁ : (S → R) → R := fun v ↦ v ⟨k₀, Finset.mem_singleton_self k₀⟩
  let f₂ : (T → R) → Matrix (Fin n) (Fin n) R := fun v ↦
    Matrix.of fun i j : Fin n ↦
      if h : i = j then 0
      else v ⟨⟨n - 1 + i.1 - j.1, by omega⟩, hmemT i j h⟩
  have hf₁ : Measurable f₁ := measurable_pi_apply _
  have hf₂ : Measurable f₂ := by
    rw [Matrix.measurable_iff]
    intro i j
    by_cases h : i = j
    · simp [f₂, h]
    · have hfun : (fun v : T → R ↦ f₂ v i j) =
          fun v ↦ v ⟨⟨n - 1 + i.1 - j.1, by omega⟩, hmemT i j h⟩ := by
        ext v
        simp [f₂, h]
      rw [hfun]
      exact measurable_pi_apply _
  have hcomp := hind_fin.comp hf₁ hf₂
  have heq₁ : (f₁ ∘ fun ω (i : S) ↦ a i.1 ω) = a k₀ := rfl
  have heq₂ : (f₂ ∘ fun ω (i : T) ↦ a i.1 ω) =
      (fun ω ↦ Matrix.of fun i j : Fin n ↦
        if i = j then 0 else a ⟨n - 1 + i.1 - j.1, by omega⟩ ω) := by
    ext ω i j
    by_cases h : i = j <;> simp [f₂, h]
  rwa [heq₁, heq₂] at hcomp

/-- **Quantitative invertibility of random complex Toeplitz matrices**: for independent coordinates
$a_0, \dots, a_{2n-2}$ ($n \ge 1$) and $\varepsilon \ge 0$,
$\mathbb{P}(\|\det T(a)\| < \varepsilon^n) \le n\,\mathcal{L}(a_{n-1}, \varepsilon)$. -/
theorem measureReal_norm_det_toeplitz_lt_le {μ : Measure Ω} {n : ℕ} (hn : 1 ≤ n)
    (a : Fin (2 * n - 1) → Ω → ℂ) (ha : ∀ k, Measurable (a k)) (hind : iIndepFun a μ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ‖(PaperLib.Matrix.finToeplitz n fun k ↦ a k ω).det‖ < ε ^ n} ≤
      (n : ℝ) * levyConcentration μ (a ⟨n - 1, by omega⟩) ε := by
  have hprob : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let B : Ω → Matrix (Fin n) (Fin n) ℂ := fun ω ↦
    Matrix.of fun i j : Fin n ↦ if i = j then 0 else a ⟨n - 1 + i.1 - j.1, by omega⟩ ω
  have hB : Measurable B := by
    rw [Matrix.measurable_iff]
    intro i j
    by_cases hij : i = j
    · simp [B, hij]
    · simp [B, hij, ha]
  have hXB : IndepFun (a ⟨n - 1, by omega⟩) B μ :=
    indepFun_coord_toeplitzOffDiag hn a ha hind
  have hset : {ω | ‖(PaperLib.Matrix.finToeplitz n fun k ↦ a k ω).det‖ < ε ^ n} =
      {ω | ‖(a ⟨n - 1, by omega⟩ ω • (1 : Matrix (Fin n) (Fin n) ℂ) + B ω).det‖ < ε ^ n} := by
    ext ω
    simp [PaperLib.Matrix.finToeplitz_eq_smul_one_add hn, B]
  rw [hset]
  exact measureReal_det_smul_one_add_lt_le (ha _) hB hXB hε

/-- **Quantitative invertibility of random real Toeplitz matrices**: for independent coordinates
$a_0, \dots, a_{2n-2}$ ($n \ge 1$) and $\varepsilon \ge 0$,
$\mathbb{P}(|\det T(a)| < \varepsilon^n) \le n\,\mathcal{L}(a_{n-1}, \varepsilon)$. -/
theorem measureReal_abs_det_toeplitz_lt_le {μ : Measure Ω} {n : ℕ} (hn : 1 ≤ n)
    (a : Fin (2 * n - 1) → Ω → ℝ) (ha : ∀ k, Measurable (a k)) (hind : iIndepFun a μ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | |(PaperLib.Matrix.finToeplitz n fun k ↦ a k ω).det| < ε ^ n} ≤
      (n : ℝ) * levyConcentration μ (a ⟨n - 1, by omega⟩) ε := by
  have hprob : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let B : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω ↦
    Matrix.of fun i j : Fin n ↦ if i = j then 0 else a ⟨n - 1 + i.1 - j.1, by omega⟩ ω
  have hB : Measurable B := by
    rw [Matrix.measurable_iff]
    intro i j
    by_cases hij : i = j
    · simp [B, hij]
    · simp [B, hij, ha]
  have hXB : IndepFun (a ⟨n - 1, by omega⟩) B μ :=
    indepFun_coord_toeplitzOffDiag hn a ha hind
  have hset : {ω | |(PaperLib.Matrix.finToeplitz n fun k ↦ a k ω).det| < ε ^ n} =
      {ω | |(a ⟨n - 1, by omega⟩ ω • (1 : Matrix (Fin n) (Fin n) ℝ) + B ω).det| < ε ^ n} := by
    ext ω
    simp [PaperLib.Matrix.finToeplitz_eq_smul_one_add hn, B]
  rw [hset]
  exact measureReal_abs_det_smul_one_add_lt_le (ha _) hB hXB hε

end RandomMatrixDeterminant

/-! ### 4. Unconditional Anti-Concentration Base Cases and Sharpness -/

section AntiConcentrationBaseCases

/-- Unconditional `n = 1` base case of the Rudelson–Vershynin small-ball inequality: for any
unit vector `u : Fin 1 → ℝ`, and `a : Fin 1 → Ω → ℝ` with
`levyConcentration μ (a 0) δ ≤ K * δ` for all `δ > 0`,
$\mu(\{\omega : |a_0(\omega) u_0| \le \varepsilon\}) \le K \varepsilon$. -/
theorem rudelsonVershyninSmallBall_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (a : Fin 1 → Ω → ℝ) {K : ℝ}
    (hlevy : ∀ δ : ℝ, 0 < δ → levyConcentration μ (a 0) δ ≤ K * δ)
    {u : Fin 1 → ℝ} (hu : ∑ j, u j ^ 2 = 1) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | |∑ j, a j ω * u j| ≤ ε} ≤ K * ε := by
  have hu0_sq : u 0 ^ 2 = 1 := by simpa using hu
  have hu0_abs : |u 0| = 1 := by
    rcases sq_eq_one_iff.mp hu0_sq with h | h <;> simp [h]
  have hK : 0 ≤ K := by
    have h1 := (levyConcentration_nonneg μ (a 0) 1).trans (hlevy 1 one_pos)
    linarith
  have hset : {ω | |∑ j, a j ω * u j| ≤ ε} = {ω | ‖a 0 ω - 0‖ ≤ ε} := by
    ext ω
    simp [abs_mul, hu0_abs, Real.norm_eq_abs]
  rw [hset]
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  have hr : 0 < η / (K + 1) := div_pos hη (by positivity)
  have h1 : μ.real {ω | ‖a 0 ω - 0‖ ≤ ε} ≤ μ.real {ω | ‖a 0 ω - 0‖ < ε + η / (K + 1)} :=
    measureReal_mono fun _ hx ↦ lt_of_le_of_lt hx (lt_add_of_pos_right ε hr)
  have h2 : μ.real {ω | ‖a 0 ω - 0‖ < ε + η / (K + 1)} ≤
      levyConcentration μ (a 0) (ε + η / (K + 1)) :=
    measureReal_norm_sub_lt_le_levyConcentration μ (a 0) 0 (ε + η / (K + 1))
  have h3 : levyConcentration μ (a 0) (ε + η / (K + 1)) ≤ K * (ε + η / (K + 1)) :=
    hlevy (ε + η / (K + 1)) (by positivity)
  have hlt : K * (ε + η / (K + 1)) < K * ε + η := by
    have hk : K / (K + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    calc K * (ε + η / (K + 1)) = K * ε + (K / (K + 1)) * η := by ring
      _ < K * ε + 1 * η := by gcongr
      _ = K * ε + η := by rw [one_mul]
  exact (h1.trans (h2.trans h3)).trans_lt hlt

/-- Constant-sharpness witness for linear small-ball bounds: no constant `C ≤ 0` can bound
$\mu(\{\omega : |\sum_j a_j(\omega) u_j| \le \varepsilon\}) \le C K \varepsilon$ even at
`K = 1`, witnessed by the standard normal distribution `gaussianReal 0 1` in dimension `n = 1`. -/
theorem exists_gaussianReal_smallBall_gt_of_le_zero (C : ℝ) (hC : C ≤ 0) :
    ∃ (n : ℕ) (a : Fin n → ℝ → ℝ)
      (_hind : iIndepFun a (gaussianReal 0 1))
      (_hiso : ∀ j, Measurable (a j) ∧ ∫ x, a j x ∂gaussianReal 0 1 = 0 ∧
        ∫ x, a j x ^ 2 ∂gaussianReal 0 1 = 1)
      (_hlevy : ∀ j δ, 0 < δ → levyConcentration (gaussianReal 0 1) (a j) δ ≤ 1 * δ)
      (u : Fin n → ℝ) (_hu : ∑ j, u j ^ 2 = 1) (ε : ℝ) (_hε : 0 < ε),
      C * 1 * ε < (gaussianReal 0 1).real {x | |∑ j, a j x * u j| ≤ ε} := by
  let μ : Measure ℝ := gaussianReal 0 1
  let a : Fin 1 → ℝ → ℝ := fun _ x ↦ x
  let u : Fin 1 → ℝ := fun _ ↦ 1
  have hind : iIndepFun a μ := by
    rw [iIndepFun_iff]
    intro s f _
    by_cases hs : (0 : Fin 1) ∈ s
    · have hs_eq : s = {0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hs, fun x _ ↦
        Fin.eq_zero x⟩
      subst hs_eq
      simp
    · have hs_eq : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        hs (Fin.eq_zero x ▸ hx)
      subst hs_eq
      simp
  have hiso : ∀ j : Fin 1, Measurable (a j) ∧ ∫ x, a j x ∂μ = 0 ∧ ∫ x, a j x ^ 2 ∂μ = 1 := by
    intro j
    refine ⟨measurable_id, integral_id_gaussianReal, ?_⟩
    have hvar : Var[fun x ↦ x; μ] = 1 := by simp [μ]
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
    simpa [a] using hvar
  have hlevy : ∀ (j : Fin 1) (δ : ℝ), 0 < δ → levyConcentration μ (a j) δ ≤ 1 * δ := by
    intro j δ hδ
    refine (levyConcentration_gaussianReal_le_mul hδ.le).trans ?_
    have h2pi : 2 < Real.sqrt (2 * Real.pi) := by
      have : (2 : ℝ) ^ 2 < 2 * Real.pi := by nlinarith [Real.pi_gt_three]
      exact (Real.lt_sqrt (by norm_num)).mpr this
    have hdiv : 2 / Real.sqrt (2 * Real.pi) ≤ 1 := (div_le_one (by positivity)).mpr h2pi.le
    nlinarith
  have hu : ∑ j : Fin 1, u j ^ 2 = 1 := by simp [u]
  refine ⟨1, a, hind, hiso, hlevy, u, hu, 2, by norm_num, ?_⟩
  have hcheb : (3 : ℝ) / 4 ≤ μ.real {x | |∑ j : Fin 1, a j x * u j| ≤ 2} := by
    have hge : {x : ℝ | |x| < 2} ⊆ {x : ℝ | |∑ j : Fin 1, a j x * u j| ≤ 2} := fun x hx ↦ by
      simpa [a, u] using hx.le
    have htail : μ.real {x : ℝ | 2 ≤ |x|} ≤ 1 / 4 := by
      have hvar := meas_ge_le_variance_div_sq (X := id) (μ := μ)
        (memLp_id_gaussianReal 2) (by norm_num : (0 : ℝ) < 2)
      simp only [μ, integral_id_gaussianReal, sub_zero, variance_id_gaussianReal,
        NNReal.coe_one, id_eq] at hvar
      norm_num at hvar
      rw [measureReal_def]
      calc (gaussianReal 0 1 {x | 2 ≤ |x|}).toReal
          ≤ (ENNReal.ofReal (1 / 4)).toReal := ENNReal.toReal_mono (by simp) hvar
        _ = 1 / 4 := by norm_num
    have hcomp : μ.real {x : ℝ | |x| < 2} = 1 - μ.real {x : ℝ | 2 ≤ |x|} := by
      have hm : MeasurableSet {x : ℝ | |x| < 2} :=
        measurableSet_lt measurable_id.norm measurable_const
      have hcompl : {x : ℝ | 2 ≤ |x|} = {x : ℝ | |x| < 2}ᶜ := by
        ext x
        simp
      rw [hcompl, measureReal_compl hm]
      simp
    have h34 : (3 : ℝ) / 4 ≤ μ.real {x : ℝ | |x| < 2} := by linarith
    exact h34.trans (measureReal_mono hge)
  have hrhs : C * 1 * 2 ≤ 0 := by linarith
  linarith

/-- Unconditional Dirac base case of the Carbery–Wright inequality: for any `1 ≤ d`,
point `x₀ : EuclideanSpace ℝ (Fin N)`, polynomial `P`, and `ε > 0`,
$(\mathbb{E}_{\delta_{x_0}}[|P|])^{1/d}\,\delta_{x_0}(\{x : |P(x)|^{1/d} \le \varepsilon\})
\le \varepsilon$. -/
theorem carberyWrightPolynomialAntiConc_of_dirac {N d : ℕ} (hd : 1 ≤ d)
    (x₀ : EuclideanSpace ℝ (Fin N)) (P : MvPolynomial (Fin N) ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    (∫ x, |MvPolynomial.eval (⇑x) P| ∂Measure.dirac x₀) ^ ((d : ℝ)⁻¹) *
      (Measure.dirac x₀).real {x | |MvPolynomial.eval (⇑x) P| ^ ((d : ℝ)⁻¹) ≤ ε} ≤ ε := by
  rw [integral_dirac]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hle_iff : |MvPolynomial.eval (⇑x₀) P| ^ ((d : ℝ)⁻¹) ≤ ε ↔
      |MvPolynomial.eval (⇑x₀) P| ≤ ε ^ d := by
    simpa [Real.rpow_natCast] using
      Real.rpow_inv_le_iff_of_pos (abs_nonneg (MvPolynomial.eval (⇑x₀) P)) hε.le hd0
  by_cases hval : |MvPolynomial.eval (⇑x₀) P| ≤ ε ^ d
  · have hval' : |MvPolynomial.eval (⇑x₀) P| ^ ((d : ℝ)⁻¹) ≤ ε := hle_iff.mpr hval
    have hmeas :
        (Measure.dirac x₀).real {x | |MvPolynomial.eval (⇑x) P| ^ ((d : ℝ)⁻¹) ≤ ε} = 1 := by
      simp [measureReal_def, hval']
    rw [hmeas, mul_one]
    exact hval'
  · have hgt : ¬ |MvPolynomial.eval (⇑x₀) P| ^ ((d : ℝ)⁻¹) ≤ ε := fun h ↦ hval (hle_iff.mp h)
    have hmeas :
        (Measure.dirac x₀).real {x | |MvPolynomial.eval (⇑x) P| ^ ((d : ℝ)⁻¹) ≤ ε} = 0 := by
      simp [measureReal_def, hgt]
    rw [hmeas, mul_zero]
    exact hε.le

/-- Unconditional constant-polynomial base case of the Carbery–Wright inequality: for any `1 ≤ d`,
probability measure `μ`, polynomial `P` of total degree `0`, and `ε > 0`,
$(\mathbb{E}_\mu[|P|])^{1/d}\,\mu(\{x : |P(x)|^{1/d} \le \varepsilon\}) \le \varepsilon$. -/
theorem carberyWrightPolynomialAntiConc_of_totalDegree_zero {N d : ℕ} (hd : 1 ≤ d)
    (μ : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure μ]
    {P : MvPolynomial (Fin N) ℝ} (hP : P.totalDegree = 0)
    {ε : ℝ} (hε : 0 < ε) :
    (∫ x, |MvPolynomial.eval (⇑x) P| ∂μ) ^ ((d : ℝ)⁻¹) *
      μ.real {x | |MvPolynomial.eval (⇑x) P| ^ ((d : ℝ)⁻¹) ≤ ε} ≤ ε := by
  have hc : P = MvPolynomial.C (P.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hP
  rw [hc]
  set c : ℝ := P.coeff 0
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hint :
      ∫ _x : EuclideanSpace ℝ (Fin N), |MvPolynomial.eval (⇑_x) (MvPolynomial.C c)| ∂μ = |c| := by
    simp
  rw [hint]
  have hle_iff : |c| ^ ((d : ℝ)⁻¹) ≤ ε ↔ |c| ≤ ε ^ d := by
    simpa [Real.rpow_natCast] using Real.rpow_inv_le_iff_of_pos (abs_nonneg c) hε.le hd0
  by_cases hval : |c| ≤ ε ^ d
  · have hval' : |c| ^ ((d : ℝ)⁻¹) ≤ ε := hle_iff.mpr hval
    have hle1 : μ.real {x : EuclideanSpace ℝ (Fin N) |
        |MvPolynomial.eval (⇑x) (MvPolynomial.C c)| ^ ((d : ℝ)⁻¹) ≤ ε} ≤ 1 := by
      simp
    calc |c| ^ ((d : ℝ)⁻¹) *
          μ.real {x : EuclideanSpace ℝ (Fin N) |
            |MvPolynomial.eval (⇑x) (MvPolynomial.C c)| ^ ((d : ℝ)⁻¹) ≤ ε}
        ≤ |c| ^ ((d : ℝ)⁻¹) * 1 := by gcongr
      _ = |c| ^ ((d : ℝ)⁻¹) := mul_one _
      _ ≤ ε := hval'
  · have hgt : ¬ |c| ^ ((d : ℝ)⁻¹) ≤ ε := fun h ↦ hval (hle_iff.mp h)
    have hempty : {x : EuclideanSpace ℝ (Fin N) |
        |MvPolynomial.eval (⇑x) (MvPolynomial.C c)| ^ ((d : ℝ)⁻¹) ≤ ε} = ∅ := by
      ext x
      simp [hgt]
    rw [hempty]
    simp only [measureReal_empty, mul_zero]
    exact hε.le

/-- Hypothesis-sharpness witness for Carbery–Wright: dropping log-concavity allows a two-point
symmetric probability measure on `EuclideanSpace ℝ (Fin 1)` to violate the Carbery–Wright
inequality for every constant `C`. -/
theorem exists_nonLogConcave_violates_carberyWright (C : ℝ) :
    ∃ (N d : ℕ) (_hd : 1 ≤ d) (μ : Measure (EuclideanSpace ℝ (Fin N)))
      (_hμ : IsProbabilityMeasure μ) (P : MvPolynomial (Fin N) ℝ) (_hP : P.totalDegree ≤ d)
      (ε : ℝ) (_hε : 0 < ε),
      C * d * ε < (∫ x, |MvPolynomial.eval (⇑x) P| ∂μ) ^ ((d : ℝ)⁻¹) *
        μ.real {x | |MvPolynomial.eval (⇑x) P| ^ ((d : ℝ)⁻¹) ≤ ε} := by
  let xpos : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 1)
  let xneg : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ -1)
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac xpos + (1 / 2 : ℝ≥0∞) • Measure.dirac xneg
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp [μ, add_apply, smul_apply, ENNReal.inv_two_add_inv_two]⟩
  let P : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0 - 1
  have hP : P.totalDegree ≤ 1 := by
    rw [show P = MvPolynomial.X 0 + (-1) from sub_eq_add_neg _ _]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_X 0).le
    · have hneg1 : (-1 : MvPolynomial (Fin 1) ℝ) = MvPolynomial.C (-1) := by simp
      rw [hneg1, MvPolynomial.totalDegree_C]
      norm_num
  let ε : ℝ := 1 / (4 * (max C 1))
  have hε : 0 < ε := by positivity
  refine ⟨1, 1, le_rfl, μ, hμ, P, hP, ε, hε, ?_⟩
  have hint_pos : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ |MvPolynomial.eval (⇑x) P|)
      ((1 / 2 : ℝ≥0∞) • Measure.dirac xpos) :=
    (integrable_dirac (by norm_num)).smul_measure (by norm_num)
  have hint_neg : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ |MvPolynomial.eval (⇑x) P|)
      ((1 / 2 : ℝ≥0∞) • Measure.dirac xneg) :=
    (integrable_dirac (by norm_num)).smul_measure (by norm_num)
  have hxpos0 : (⇑xpos) 0 = 1 := rfl
  have hxneg0 : (⇑xneg) 0 = -1 := rfl
  have hint_eq : ∫ x : EuclideanSpace ℝ (Fin 1), |MvPolynomial.eval (⇑x) P| ∂μ = 1 := by
    rw [integral_add_measure hint_pos hint_neg, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp only [P, map_sub, MvPolynomial.eval_X, map_one, hxpos0, hxneg0, sub_self, abs_zero,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
    norm_num
  have hmeas_ge : (1 / 2 : ℝ) ≤ μ.real {x : EuclideanSpace ℝ (Fin 1) |
      |MvPolynomial.eval (⇑x) P| ^ ((1 : ℝ)⁻¹) ≤ ε} := by
    have hmem : xpos ∈ {x : EuclideanSpace ℝ (Fin 1) |
        |MvPolynomial.eval (⇑x) P| ^ ((1 : ℝ)⁻¹) ≤ ε} := by
      simp [P, hxpos0, hε.le]
    have hsub : {xpos} ⊆ {x : EuclideanSpace ℝ (Fin 1) |
        |MvPolynomial.eval (⇑x) P| ^ ((1 : ℝ)⁻¹) ≤ ε} := Set.singleton_subset_iff.mpr hmem
    refine le_trans ?_ (measureReal_mono hsub)
    rw [measureReal_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton xpos)]
    simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply, mul_one]
    have hadd : (1 / 2 : ℝ≥0∞) ≤
        1 / 2 + 1 / 2 * (Measure.dirac xneg) {xpos} := le_self_add
    calc (1 / 2 : ℝ) = ((1 / 2 : ℝ≥0∞)).toReal := by norm_num
      _ ≤ (1 / 2 + 1 / 2 * (Measure.dirac xneg) {xpos}).toReal :=
          ENNReal.toReal_mono (by finiteness) hadd
  rw [hint_eq]
  simp only [Nat.cast_one, inv_one, Real.rpow_one, one_mul, mul_one]
  have hCε : C * ε ≤ 1 / 4 := by
    have hmax : C ≤ max C 1 := le_max_left C 1
    have hmpos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    calc C * ε ≤ max C 1 * (1 / (4 * max C 1)) := by gcongr
      _ = 1 / 4 := by field_simp
  have hset_pow : {x : EuclideanSpace ℝ (Fin 1) |
      |MvPolynomial.eval (⇑x) P| ^ ((1 : ℝ)⁻¹) ≤ ε} =
      {x : EuclideanSpace ℝ (Fin 1) | |MvPolynomial.eval (⇑x) P| ≤ ε} := by
    simp
  rw [← hset_pow]
  linarith

end AntiConcentrationBaseCases

end PaperLib.ProbabilityTheory
