module

public import PaperLib.Combinatorics.SignCube
public import PaperLib.Probability.Combinatorics.LittlewoodOfford
public import PaperLib.Probability.Concentration.LevyConcentration
public import Mathlib.Probability.Distributions.Bernoulli

import PaperLib.Combinatorics.Polytope.CubeCover.BangEscape
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Variance
import TauCeti.Data.Nat.Choose.Central
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Biased Product Measures on the Sign Hypercube and Biased Littlewood–Offord Bounds

This module develops biased product probability measures on the Boolean/sign hypercube
$\{\pm 1\}^\iota$, Chernoff–Hoeffding tail bounds for biased Rademacher linear forms, sublinear
dilation of Lévy concentration, and the biased Littlewood–Offord anti-concentration inequality
under the uniform bias bound $\|p\|_\infty \le 1/2$.

## Main declarations

- `ProbabilityTheory.signCoordMeasure`, `ProbabilityTheory.signCoordMeasure_def`,
  `ProbabilityTheory.instIsProbabilityMeasureSignCoordMeasure`,
  `ProbabilityTheory.signCoordMeasure_real_singleton_true`,
  `ProbabilityTheory.signCoordMeasure_real_singleton_false`,
  `ProbabilityTheory.integral_vertex_signCoordMeasure`: biased single-coordinate Bernoulli measure
  on `Bool` with expectation `q` for `|q| ≤ 1`.
- `ProbabilityTheory.signCubeBiasMeasure`, `ProbabilityTheory.signCubeBiasMeasure_def`,
  `ProbabilityTheory.instIsProbabilityMeasureSignCubeBiasMeasure`,
  `ProbabilityTheory.signCubeBiasMeasure_zero`,
  `ProbabilityTheory.iIndepFun_eval_signCubeBiasMeasure`,
  `ProbabilityTheory.integral_vertex_signCubeBiasMeasure`: product measure on `ι → Bool`
  realizing independent biased Rademacher signs with coordinate means `p i`.
- `ProbabilityTheory.biasedLinearForm`, `ProbabilityTheory.biasedLinearForm_def`,
  `ProbabilityTheory.biasedLinearForm_apply`,
  `ProbabilityTheory.integral_biasedLinearForm_signCubeBiasMeasure`,
  `ProbabilityTheory.measureReal_abs_biasedLinearForm_sub_gt_le`: biased linear forms
  $\sum_{i \in \iota} v_i \varepsilon_i$ and their two-sided Chernoff–Hoeffding tail inequality.
- `ProbabilityTheory.levyConcentration_nat_mul_le`: sublinear dilation inequality
  $\mathcal{L}(X, k \alpha) \le k\,\mathcal{L}(X, \alpha)$ for $k \ge 1$.
- `ProbabilityTheory.levyConcentration_biasedLinearForm_zero_le`,
  `ProbabilityTheory.littlewoodBiasedConst`, `ProbabilityTheory.littlewoodBiasedConst_ge_one`,
  `ProbabilityTheory.levyConcentration_biasedLinearForm_le`,
  `ProbabilityTheory.exists_littlewoodBiasedConst`: unbiased ball anti-concentration via Sperner's
  theorem and biased Littlewood–Offord anti-concentration for $\|p\|_\infty \le 1/2$ via
  lazy-Rademacher mixture conditioning and Chebyshev's inequality.
- `ProbabilityTheory.biased_hoeffding_fin2_witness`,
  `ProbabilityTheory.biased_littlewood_offord_fin2_witness`,
  `ProbabilityTheory.biased_littlewood_offord_fin49_sharpness_witness`: concrete `[Nontrivial]`
  `Fin 2` positive witnesses and `Fin 49` deterministic sharpness counterexample for `p = 1`.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory PaperLib.ProbabilityTheory
open scoped ENNReal Finset

/-! ### 1. Biased Product Measure on the Sign Hypercube -/

section BiasedProductMeasure

/-- Biased probability measure on `Bool` assigning mass `(1 + q) / 2` to `true` and `(1 - q) / 2`
to `false` when `|q| ≤ 1` (clamping `q` to `[-1, 1]` outside this interval). -/
noncomputable def signCoordMeasure (q : ℝ) : Measure Bool :=
  bernoulliMeasure true false
    ⟨(1 + max (-1 : ℝ) (min 1 q)) / 2, by
      constructor <;> linarith [le_max_left (-1 : ℝ) (min 1 q),
        max_le (by norm_num : (-1 : ℝ) ≤ 1) (min_le_left 1 q)]⟩

/-- Definitional unfolding of `ProbabilityTheory.signCoordMeasure`. -/
theorem signCoordMeasure_def (q : ℝ) :
    signCoordMeasure q = bernoulliMeasure true false
      ⟨(1 + max (-1 : ℝ) (min 1 q)) / 2, by
        constructor <;> linarith [le_max_left (-1 : ℝ) (min 1 q),
          max_le (by norm_num : (-1 : ℝ) ≤ 1) (min_le_left 1 q)]⟩ :=
  rfl

/-- `ProbabilityTheory.signCoordMeasure q` is a probability measure for every `q : ℝ`. -/
instance instIsProbabilityMeasureSignCoordMeasure (q : ℝ) :
    IsProbabilityMeasure (signCoordMeasure q) := by
  rw [signCoordMeasure_def]
  infer_instance

private lemma max_neg_one_min_one_eq {q : ℝ} (hq : |q| ≤ 1) :
    max (-1 : ℝ) (min 1 q) = q := by
  rw [min_eq_right (abs_le.mp hq).2, max_eq_right (abs_le.mp hq).1]

/-- Under `signCoordMeasure q` with `|q| ≤ 1`, `true` has real probability `(1 + q) / 2`. -/
@[simp]
theorem signCoordMeasure_real_singleton_true {q : ℝ} (hq : |q| ≤ 1) :
    (signCoordMeasure q).real {true} = (1 + q) / 2 := by
  rw [signCoordMeasure_def, bernoulliMeasure_real_apply_of_mem_of_notMem _
    (measurableSet_singleton true) rfl (by simp)]
  simp [max_neg_one_min_one_eq hq]

/-- Under `signCoordMeasure q` with `|q| ≤ 1`, `false` has real probability `(1 - q) / 2`. -/
@[simp]
theorem signCoordMeasure_real_singleton_false {q : ℝ} (hq : |q| ≤ 1) :
    (signCoordMeasure q).real {false} = (1 - q) / 2 := by
  rw [signCoordMeasure_def, bernoulliMeasure_real_apply_of_notMem_of_mem _
    (measurableSet_singleton false) (by simp) rfl]
  dsimp only
  rw [max_neg_one_min_one_eq hq]
  ring

/-- Under `signCoordMeasure q` with `|q| ≤ 1`, `true` has `ℝ≥0∞`-mass
`ENNReal.ofReal ((1 + q) / 2)`. -/
@[simp]
theorem signCoordMeasure_singleton_true {q : ℝ} (hq : |q| ≤ 1) :
    signCoordMeasure q {true} = ENNReal.ofReal ((1 + q) / 2) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top (signCoordMeasure q) _), ← measureReal_def,
    signCoordMeasure_real_singleton_true hq]

/-- Under `signCoordMeasure q` with `|q| ≤ 1`, `false` has `ℝ≥0∞`-mass
`ENNReal.ofReal ((1 - q) / 2)`. -/
@[simp]
theorem signCoordMeasure_singleton_false {q : ℝ} (hq : |q| ≤ 1) :
    signCoordMeasure q {false} = ENNReal.ofReal ((1 - q) / 2) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top (signCoordMeasure q) _), ← measureReal_def,
    signCoordMeasure_real_singleton_false hq]

/-- The expectation of the sign map `b ↦ if b then 1 else -1` under `signCoordMeasure q` equals
`q` whenever `|q| ≤ 1`. -/
theorem integral_vertex_signCoordMeasure {q : ℝ} (hq : |q| ≤ 1) :
    ∫ b : Bool, (if b then (1 : ℝ) else -1) ∂signCoordMeasure q = q := by
  rw [signCoordMeasure_def, integral_bernoulliMeasure]
  simp only [↓reduceIte, Bool.false_eq_true, smul_eq_mul]
  rw [max_neg_one_min_one_eq hq]
  ring

private lemma signCoordMeasure_zero :
    signCoordMeasure 0 = Measure.uniformOfFinset (Finset.univ : Finset Bool) := by
  rw [Measure.ext_iff_singleton]
  intro b
  cases b
  · rw [signCoordMeasure_singleton_false (by norm_num)]
    simp [Measure.uniformOfFinset_apply_singleton]
  · rw [signCoordMeasure_singleton_true (by norm_num)]
    simp [Measure.uniformOfFinset_apply_singleton]

/-- Biased product probability measure on `ι → Bool` whose `i`-th coordinate follows
`signCoordMeasure (p i)`. -/
noncomputable def signCubeBiasMeasure {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    Measure (ι → Bool) :=
  Measure.pi fun i ↦ signCoordMeasure (p i)

/-- Definitional unfolding of `ProbabilityTheory.signCubeBiasMeasure`. -/
theorem signCubeBiasMeasure_def {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    signCubeBiasMeasure p = Measure.pi fun i ↦ signCoordMeasure (p i) :=
  rfl

/-- `ProbabilityTheory.signCubeBiasMeasure p` is a probability measure on `ι → Bool`. -/
instance instIsProbabilityMeasureSignCubeBiasMeasure {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    IsProbabilityMeasure (signCubeBiasMeasure p) := by
  rw [signCubeBiasMeasure_def]
  infer_instance

/-- At `p = 0`, `signCubeBiasMeasure` coincides with `uniformBoolCubeMeasure ι`. -/
theorem signCubeBiasMeasure_zero {ι : Type*} [Fintype ι] :
    signCubeBiasMeasure (fun _ : ι ↦ (0 : ℝ)) = uniformBoolCubeMeasure ι := by
  rw [signCubeBiasMeasure_def, uniformBoolCubeMeasure_def]
  simp_rw [signCoordMeasure_zero]

/-- Singleton `ℝ≥0∞`-mass under `signCubeBiasMeasure p`. -/
theorem signCubeBiasMeasure_singleton {ι : Type*} [Fintype ι] (p : ι → ℝ) (x : ι → Bool) :
    signCubeBiasMeasure p {x} = ∏ i : ι, signCoordMeasure (p i) {x i} := by
  rw [signCubeBiasMeasure_def, Measure.pi_singleton]

/-- Singleton real probability under `signCubeBiasMeasure p`. -/
theorem signCubeBiasMeasure_real_singleton {ι : Type*} [Fintype ι] (p : ι → ℝ) (x : ι → Bool) :
    (signCubeBiasMeasure p).real {x} = ∏ i : ι, (signCoordMeasure (p i)).real {x i} := by
  simp [measureReal_def, signCubeBiasMeasure_singleton, ENNReal.toReal_prod]

/-- Every function on `ι → Bool` is integrable with respect to `signCubeBiasMeasure p`. -/
theorem integrable_signCubeBiasMeasure {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (p : ι → ℝ) (f : (ι → Bool) → E) :
    Integrable f (signCubeBiasMeasure p) :=
  Integrable.of_finite

/-- The coordinate projections `x ↦ x i` are mutually independent under
`signCubeBiasMeasure p`. -/
theorem iIndepFun_eval_signCubeBiasMeasure {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    iIndepFun (fun (i : ι) (x : ι → Bool) ↦ x i) (signCubeBiasMeasure p) := by
  rw [signCubeBiasMeasure_def]
  exact iIndepFun_pi fun _ ↦ aemeasurable_id

/-- Under `signCubeBiasMeasure p` with `∀ i, |p i| ≤ 1`, the `i`-th sign coordinate
`SignCube.vertex x i` has expectation `p i`. -/
theorem integral_vertex_signCubeBiasMeasure {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ i, |p i| ≤ 1) (i : ι) :
    ∫ x, SignCube.vertex x i ∂signCubeBiasMeasure p = p i := by
  have hm : AEMeasurable (fun x : ι → Bool ↦ x i) (Measure.pi fun k ↦ signCoordMeasure (p k)) :=
    (measurable_pi_apply i).aemeasurable
  have hasm : AEStronglyMeasurable (fun b : Bool ↦ if b then (1 : ℝ) else -1)
      ((Measure.pi fun k ↦ signCoordMeasure (p k)).map (fun x : ι → Bool ↦ x i)) :=
    .of_discrete
  rw [signCubeBiasMeasure_def]
  change ∫ x : ι → Bool, (fun b : Bool ↦ if b then (1 : ℝ) else -1) (x i)
    ∂(Measure.pi fun k ↦ signCoordMeasure (p k)) = p i
  rw [← integral_map hm hasm, (measurePreserving_eval _ i).map_eq]
  exact integral_vertex_signCoordMeasure (hp i)

end BiasedProductMeasure

/-! ### 2. Biased Linear Forms and Chernoff–Hoeffding Inequality -/

section BiasedLinearForm

/-- Weighted linear form $\sum_{i \in \iota} v_i \varepsilon_i$ evaluated at sign-cube vertices
$\varepsilon = \mathrm{vertex}(x) \in \{\pm 1\}^\iota$. -/
def biasedLinearForm {ι : Type*} [Fintype ι] (v : ι → ℝ) (x : ι → Bool) : ℝ :=
  ∑ i : ι, v i * SignCube.vertex x i

/-- Definitional unfolding of `ProbabilityTheory.biasedLinearForm`. -/
theorem biasedLinearForm_def {ι : Type*} [Fintype ι] (v : ι → ℝ) (x : ι → Bool) :
    biasedLinearForm v x = ∑ i : ι, v i * SignCube.vertex x i :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.biasedLinearForm`. -/
@[simp, grind =]
theorem biasedLinearForm_apply {ι : Type*} [Fintype ι] (v : ι → ℝ) (x : ι → Bool) :
    biasedLinearForm v x = ∑ i : ι, v i * SignCube.vertex x i :=
  rfl

/-- Expectation of `biasedLinearForm v` under `signCubeBiasMeasure p` when `∀ i, |p i| ≤ 1`. -/
theorem integral_biasedLinearForm_signCubeBiasMeasure {ι : Type*} [Fintype ι]
    (v : ι → ℝ) {p : ι → ℝ} (hp : ∀ i, |p i| ≤ 1) :
    ∫ x, biasedLinearForm v x ∂signCubeBiasMeasure p = ∑ i : ι, v i * p i := by
  simp_rw [biasedLinearForm_apply]
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_signCubeBiasMeasure p _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_vertex_signCubeBiasMeasure hp i]

/-- **Chernoff–Hoeffding tail inequality** for biased Rademacher linear forms: for `∀ i, |p i| ≤ 1`
and `σ ≥ 0`,
`P(|∑ i, v i * ε_i - ∑ i, v i * p i| > σ * √(∑ i, v i ^ 2)) ≤ 2 * exp (-σ ^ 2 / 2)`. -/
theorem measureReal_abs_biasedLinearForm_sub_gt_le {ι : Type*} [Fintype ι]
    (v : ι → ℝ) {p : ι → ℝ} (hp : ∀ i, |p i| ≤ 1) {σ : ℝ} (hσ : 0 ≤ σ) :
    (signCubeBiasMeasure p).real
        {x | σ * Real.sqrt (∑ i, v i ^ 2) < |biasedLinearForm v x - ∑ i, v i * p i|} ≤
      2 * Real.exp (-σ ^ 2 / 2) := by
  by_cases hsum0 : ∑ i : ι, v i ^ 2 = 0
  · have hv0 : ∀ i : ι, v i = 0 := fun i ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        sq_nonneg (v j)).mp hsum0 i (Finset.mem_univ i))
    have hempty :
        {x : ι → Bool |
          σ * Real.sqrt (∑ i, v i ^ 2) < |biasedLinearForm v x - ∑ i, v i * p i|} = ∅ := by
      ext x
      simp [hv0]
    rw [hempty]
    simp only [measureReal_empty]
    positivity
  · have hsum_pos : 0 < ∑ i : ι, v i ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i)) (Ne.symm hsum0)
    let Z : ι → (ι → Bool) → ℝ := fun i x ↦ v i * (SignCube.vertex x i - p i)
    let a : ι → ℝ := fun i ↦ min (v i * (-1 - p i)) (v i * (1 - p i))
    let b : ι → ℝ := fun i ↦ max (v i * (-1 - p i)) (v i * (1 - p i))
    have hsub :
        {x : ι → Bool |
          σ * Real.sqrt (∑ i, v i ^ 2) < |biasedLinearForm v x - ∑ i, v i * p i|} ⊆
          {x : ι → Bool | σ * Real.sqrt (∑ i, v i ^ 2) ≤ |∑ i : ι, Z i x|} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      have hsumZ : ∑ i : ι, Z i x = biasedLinearForm v x - ∑ i, v i * p i := by
        simp only [Z, biasedLinearForm_apply, mul_sub, Finset.sum_sub_distrib]
      rw [hsumZ]
      exact hx.le
    have hind : iIndepFun Z (signCubeBiasMeasure p) := by
      have hZ_eq : Z = fun i x ↦ v i * ((if x i then (1 : ℝ) else -1) - p i) := by
        ext i x
        simp [Z, SignCube.vertex_apply]
      rw [hZ_eq]
      exact (iIndepFun_eval_signCubeBiasMeasure p).comp
        (fun i (b : Bool) ↦ v i * ((if b then (1 : ℝ) else -1) - p i))
        fun _ ↦ Measurable.of_discrete
    have hmeas : ∀ i : ι, AEMeasurable (Z i) (signCubeBiasMeasure p) :=
      fun _ ↦ Measurable.of_discrete.aemeasurable
    have hmean : ∀ i : ι, ∫ x, Z i x ∂signCubeBiasMeasure p = 0 := fun i ↦ by
      simp_rw [Z, mul_sub]
      rw [integral_sub (integrable_signCubeBiasMeasure p _) (integrable_const _),
        integral_const_mul, integral_vertex_signCubeBiasMeasure hp i, integral_const]
      simp [sub_self]
    have hbdd : ∀ i : ι, ∀ᵐ x ∂signCubeBiasMeasure p, Z i x ∈ Set.Icc (a i) (b i) := by
      intro i
      refine Filter.Eventually.of_forall fun x ↦ ?_
      cases hx : x i
      · simp only [Z, a, b, SignCube.vertex_apply, hx, Bool.false_eq_true, ↓reduceIte, Set.mem_Icc]
        exact ⟨min_le_left _ _, le_max_left _ _⟩
      · simp only [Z, a, b, SignCube.vertex_apply, hx, ↓reduceIte, Set.mem_Icc]
        exact ⟨min_le_right _ _, le_max_right _ _⟩
    have hhoef :=
      PaperLib.ProbabilityTheory.iIndepFun.measureReal_abs_fintype_sum_ge_le_of_mem_Icc
        hind (t := σ * Real.sqrt (∑ i, v i ^ 2)) hmeas hmean hbdd
        (mul_nonneg hσ (Real.sqrt_nonneg _))
    have hdenom : ∑ i : ι, (b i - a i) ^ 2 = 4 * ∑ i : ι, v i ^ 2 := by
      have hterm : ∀ i : ι, (b i - a i) ^ 2 = 4 * v i ^ 2 := fun i ↦ by
        dsimp only [a, b]
        rcases le_total (v i * (-1 - p i)) (v i * (1 - p i)) with hle | hle
        · rw [max_eq_right hle, min_eq_left hle]; ring
        · rw [max_eq_left hle, min_eq_right hle]; ring
      simp_rw [hterm, ← Finset.mul_sum]
    have hexp :
        -2 * (σ * Real.sqrt (∑ i, v i ^ 2)) ^ 2 / ∑ i : ι, (b i - a i) ^ 2 = -σ ^ 2 / 2 := by
      rw [hdenom, mul_pow, Real.sq_sqrt hsum_pos.le]
      field_simp
      ring
    exact (measureReal_mono hsub).trans (hhoef.trans_eq (by rw [hexp]))

end BiasedLinearForm

/-! ### 3. Lévy Concentration Dilation -/

section LevyConcentrationDilation

/-- **Sublinear dilation of Lévy concentration**: for any finite measure `μ`, real map `X`,
integer `k ≥ 1`, and radius `α : ℝ`,
`levyConcentration μ X (k * α) ≤ k * levyConcentration μ X α`. -/
theorem levyConcentration_nat_mul_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (X : Ω → ℝ) {k : ℕ} (hk : 1 ≤ k) (α : ℝ) :
    levyConcentration μ X ((k : ℝ) * α) ≤ (k : ℝ) * levyConcentration μ X α := by
  by_cases hα : α ≤ 0
  · have hkα : (k : ℝ) * α ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hα
    rw [levyConcentration_nonpos μ X hkα, levyConcentration_nonpos μ X hα, mul_zero]
  push Not at hα
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [levyConcentration_le_iff]
  intro t
  let r : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1) / ((m : ℝ) + 2)
  have hr_pos : ∀ m : ℕ, 0 < r m := fun m ↦ by positivity
  have hr_lt : ∀ m : ℕ, r m < 1 := fun m ↦ (div_lt_one (by positivity)).mpr (by linarith)
  have hr_mono : Monotone r := by
    refine monotone_nat_of_le_succ fun m ↦ ?_
    dsimp [r]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith
  let E : ℕ → Set Ω := fun m ↦ {ω | ‖X ω - t‖ < (k : ℝ) * (α * r m)}
  have hE_mono : Monotone E := fun m₁ m₂ hm ω hω ↦
    lt_of_lt_of_le hω (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hr_mono hm) hα.le) hk_pos.le)
  have hE_union : {ω | ‖X ω - t‖ < (k : ℝ) * α} = ⋃ m : ℕ, E m := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E, Real.norm_eq_abs]
    refine ⟨fun hω ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
    · have hgap : 0 < (k : ℝ) * α - |X ω - t| := sub_pos.mpr hω
      obtain ⟨m, hm⟩ := exists_nat_gt (((k : ℝ) * α) / ((k : ℝ) * α - |X ω - t|))
      refine ⟨m, ?_⟩
      have hm2 : ((k : ℝ) * α) / ((k : ℝ) * α - |X ω - t|) < (m : ℝ) + 2 := by linarith
      have hmul : (k : ℝ) * α < ((m : ℝ) + 2) * ((k : ℝ) * α - |X ω - t|) :=
        (div_lt_iff₀ hgap).mp hm2
      dsimp [r]
      rw [← mul_assoc, mul_div_assoc', lt_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 2)]
      nlinarith
    · exact hm.trans (mul_lt_mul_of_pos_left
        ((mul_lt_iff_lt_one_right hα).mpr (hr_lt m)) hk_pos)
  have hlevel : ∀ m : ℕ, μ.real (E m) ≤ (k : ℝ) * levyConcentration μ X α := by
    intro m
    let αm : ℝ := α * r m
    have hαm_pos : 0 < αm := mul_pos hα (hr_pos m)
    have hαm_lt : αm < α := (mul_lt_iff_lt_one_right hα).mpr (hr_lt m)
    let c : Fin k → ℝ := fun j ↦ t - (k : ℝ) * αm + (2 * (j : ℝ) + 1) * αm
    have hcov : E m ⊆ ⋃ j : Fin k, {ω | ‖X ω - c j‖ < α} := by
      intro ω hω
      simp only [E, Set.mem_ofPred_eq, Real.norm_eq_abs, abs_sub_lt_iff] at hω
      let u : ℝ := (X ω - (t - (k : ℝ) * αm)) / (2 * αm)
      have hu_pos : 0 < u := div_pos (by linarith [hω.2]) (by positivity)
      have hu_lt : u < (k : ℝ) := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * αm)).mpr (by
        linarith [hω.1])
      let z : ℤ := ⌊u⌋
      have hz_nonneg : 0 ≤ z := Int.floor_nonneg.mpr hu_pos.le
      have hz_lt : z < (k : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hu_lt)
      let j : Fin k := ⟨z.toNat, by omega⟩
      have hj_eq : (j : ℝ) = (z : ℝ) := by
        simp only [j]
        exact_mod_cast Int.toNat_of_nonneg hz_nonneg
      have hle_u : (j : ℝ) ≤ u := hj_eq ▸ Int.floor_le u
      have hu_lt1 : u < (j : ℝ) + 1 := hj_eq ▸ Int.lt_floor_add_one u
      have hlow : 2 * (j : ℝ) * αm ≤ X ω - (t - (k : ℝ) * αm) := by
        have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * αm)).mp hle_u
        linarith
      have hhigh : X ω - (t - (k : ℝ) * αm) < 2 * ((j : ℝ) + 1) * αm := by
        have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * αm)).mp hu_lt1
        linarith
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_sub_lt_iff, c]
      constructor <;> linarith
    calc μ.real (E m)
        ≤ μ.real (⋃ j : Fin k, {ω | ‖X ω - c j‖ < α}) := measureReal_mono hcov
      _ ≤ ∑ j : Fin k, μ.real {ω | ‖X ω - c j‖ < α} := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _j : Fin k, levyConcentration μ X α :=
          Finset.sum_le_sum fun j _ ↦ measureReal_norm_sub_lt_le_levyConcentration μ X (c j) α
      _ = (k : ℝ) * levyConcentration μ X α := by simp [Finset.sum_const, nsmul_eq_mul]
  have hmeas_union :
      μ {ω | ‖X ω - t‖ < (k : ℝ) * α} ≤ ENNReal.ofReal ((k : ℝ) * levyConcentration μ X α) := by
    rw [hE_union, hE_mono.measure_iUnion]
    refine iSup_le fun m ↦ ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (E m)), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal (hlevel m)
  rw [measureReal_def, ← ENNReal.toReal_ofReal
    (mul_nonneg hk_pos.le (levyConcentration_nonneg μ X α))]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_union

end LevyConcentrationDilation

/-! ### 4. Biased Littlewood–Offord Anti-Concentration Inequality -/

section BiasedLittlewoodOfford

private lemma biasedLinearForm_sub_of_subset {ι : Type*} [Fintype ι]
    (v : ι → ℝ) {S : Finset ι} {α : ℝ} (hα : 0 < α) (hv : ∀ i ∈ S, α ≤ |v i|)
    {x₁ x₂ : ι → Bool} (hout : ∀ j ∉ S, x₁ j = x₂ j)
    (hsub : Finset.univ.filter (fun j : S ↦ if 0 < v j.1 then x₁ j.1 else !x₁ j.1) ⊂
      Finset.univ.filter (fun j : S ↦ if 0 < v j.1 then x₂ j.1 else !x₂ j.1)) :
    2 * α ≤ biasedLinearForm v x₂ - biasedLinearForm v x₁ := by
  classical
  let A := Finset.univ.filter (fun j : S ↦ if 0 < v j.1 then x₁ j.1 else !x₁ j.1)
  let B := Finset.univ.filter (fun j : S ↦ if 0 < v j.1 then x₂ j.1 else !x₂ j.1)
  change A ⊂ B at hsub
  have hdiff : biasedLinearForm v x₂ - biasedLinearForm v x₁ =
      ∑ j : S, v j.1 * (SignCube.vertex x₂ j.1 - SignCube.vertex x₁ j.1) := by
    simp only [biasedLinearForm_apply, ← Finset.sum_sub_distrib]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
    have hzero : ∑ j ∈ Finset.univ.filter (· ∉ S),
        (v j * SignCube.vertex x₂ j - v j * SignCube.vertex x₁ j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hx : x₁ j = x₂ j := hout j (Finset.mem_filter.mp hj).2
      simp [hx]
    rw [hzero, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hdiff]
  have hterm : ∀ j : S,
      v j.1 * (SignCube.vertex x₂ j.1 - SignCube.vertex x₁ j.1) =
        if j ∈ B \ A then 2 * |v j.1| else 0 := by
    intro j
    have hv_abs : α ≤ |v j.1| := hv j.1 j.2
    have hvne : v j.1 ≠ 0 := abs_pos.mp (hα.trans_le hv_abs)
    have hjAB : j ∈ A → j ∈ B := fun h ↦ hsub.subset h
    by_cases hpos : 0 < v j.1
    · have hjA : j ∈ A ↔ x₁ j.1 = true := by simp [A, hpos]
      have hjB : j ∈ B ↔ x₂ j.1 = true := by simp [B, hpos]
      cases hx₁ : x₁ j.1 <;> cases hx₂ : x₂ j.1
      · simp [hjA, hjB, hx₁, hx₂]
      · simp [hjA, hjB, hx₁, hx₂, abs_of_pos hpos]
        ring
      · exfalso; exact absurd (hjAB (hjA.mpr hx₁)) (by simp [hjB, hx₂])
      · simp [hjA, hjB, hx₁, hx₂]
    · have hneg : v j.1 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hvne
      have hjA : j ∈ A ↔ x₁ j.1 = false := by simp [A, hpos]
      have hjB : j ∈ B ↔ x₂ j.1 = false := by simp [B, hpos]
      cases hx₁ : x₁ j.1 <;> cases hx₂ : x₂ j.1
      · simp [hjA, hjB, hx₁, hx₂]
      · exfalso; exact absurd (hjAB (hjA.mpr hx₁)) (by simp [hjB, hx₂])
      · simp [hjA, hjB, hx₁, hx₂, abs_of_neg hneg]
        ring
      · simp [hjA, hjB, hx₁, hx₂]
  simp_rw [hterm, ← Finset.sum_filter]
  obtain ⟨j₀, hj₀B, hj₀A⟩ := (Finset.ssubset_iff_of_subset hsub.subset).mp hsub
  have hj₀_mem : j₀ ∈ B \ A := Finset.mem_sdiff.mpr ⟨hj₀B, hj₀A⟩
  have hfilter : Finset.univ.filter (· ∈ B \ A) = B \ A := by ext j; simp
  rw [hfilter]
  calc 2 * α
      ≤ 2 * |v j₀.1| := mul_le_mul_of_nonneg_left (hv j₀.1 j₀.2) (by norm_num)
    _ ≤ ∑ j ∈ B \ A, 2 * |v j.1| :=
        Finset.single_le_sum (f := fun j : S ↦ 2 * |v j.1|)
          (fun j _ ↦ mul_nonneg (by norm_num) (abs_nonneg (v j.1))) hj₀_mem

/-- **Unbiased sign-cube Lévy concentration ball bound**: for any weight vector `v : ι → ℝ`,
nonempty subset `S : Finset ι` (`1 ≤ S.card`), and radius `α : ℝ` with `∀ i ∈ S, α ≤ |v i|`,
`levyConcentration (uniformBoolCubeMeasure ι) (biasedLinearForm v) α ≤ 1 / √|S|`. -/
theorem levyConcentration_biasedLinearForm_zero_le {ι : Type*} [Fintype ι]
    (v : ι → ℝ) {S : Finset ι} (hS : 1 ≤ S.card) {α : ℝ}
    (hv : ∀ i ∈ S, α ≤ |v i|) :
    levyConcentration (uniformBoolCubeMeasure ι) (biasedLinearForm v) α ≤
      1 / Real.sqrt S.card := by
  classical
  by_cases hα : α ≤ 0
  · rw [levyConcentration_nonpos _ _ hα]
    positivity
  push Not at hα
  rw [levyConcentration_le_iff]
  intro t
  let T : Finset (ι → Bool) :=
    Finset.univ.filter (fun x ↦ |biasedLinearForm v x - t| < α)
  have hTset : {x : ι → Bool | ‖biasedLinearForm v x - t‖ < α} = (T : Set (ι → Bool)) := by
    ext x
    simp [T, Real.norm_eq_abs]
  rw [hTset, uniformBoolCubeMeasure_real_finset]
  let outside : (ι → Bool) → ({j : ι // j ∉ S} → Bool) := fun x j ↦ x j.1
  let toSubset : (ι → Bool) → Finset S :=
    fun x ↦ Finset.univ.filter (fun j : S ↦ if 0 < v j.1 then x j.1 else !x j.1)
  have hfiber : ∀ y : {j : ι // j ∉ S} → Bool,
      (T.filter (fun x ↦ outside x = y)).card ≤ S.card.choose (S.card / 2) := by
    intro y
    let Ty := T.filter (fun x ↦ outside x = y)
    have hinj : Set.InjOn toSubset (Ty : Set (ι → Bool)) := by
      intro x₁ hx₁ x₂ hx₂ hEq
      ext j
      by_cases hj : j ∈ S
      · have hjmem := Finset.ext_iff.mp hEq ⟨j, hj⟩
        simp only [toSubset, Finset.mem_filter, Finset.mem_univ, true_and] at hjmem
        split_ifs at hjmem with hpos
        · cases hx₁ : x₁ j <;> cases hx₂ : x₂ j <;> simp_all
        · exact Bool.not_inj (by simpa using hjmem)
      · have hy₁ : outside x₁ = y := (Finset.mem_filter.mp hx₁).2
        have hy₂ : outside x₂ = y := (Finset.mem_filter.mp hx₂).2
        exact congrFun (hy₁.trans hy₂.symm) ⟨j, hj⟩
    have hanti :
        IsAntichain (· ⊆ ·) ((Ty.image toSubset : Finset (Finset S)) : Set (Finset S)) := by
      intro A hA B hB hne hAB
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
        T, Ty] at hA hB
      obtain ⟨x₁, ⟨⟨_, hx₁ball⟩, hy₁⟩, rfl⟩ := hA
      obtain ⟨x₂, ⟨⟨_, hx₂ball⟩, hy₂⟩, rfl⟩ := hB
      have hout : ∀ j ∉ S, x₁ j = x₂ j := fun j hj ↦ congrFun (hy₁.trans hy₂.symm) ⟨j, hj⟩
      have hdiff := biasedLinearForm_sub_of_subset v hα hv hout (lt_of_le_of_ne hAB hne)
      have htri : biasedLinearForm v x₂ - biasedLinearForm v x₁ < 2 * α := by
        have h1 := abs_sub_lt_iff.mp hx₁ball
        have h2 := abs_sub_lt_iff.mp hx₂ball
        linarith
      linarith
    rw [← Finset.card_image_of_injOn hinj]
    simpa [Fintype.card_coe] using hanti.sperner
  have hTcard : T.card ≤ 2 ^ (Fintype.card ι - S.card) * S.card.choose (S.card / 2) := by
    calc T.card
        = ∑ y : {j : ι // j ∉ S} → Bool, (T.filter (fun x ↦ outside x = y)).card := by
          rw [← Finset.card_eq_sum_card_fiberwise (fun x _ ↦ Finset.mem_univ (outside x))]
      _ ≤ ∑ _ : {j : ι // j ∉ S} → Bool, S.card.choose (S.card / 2) :=
          Finset.sum_le_sum fun y _ ↦ hfiber y
      _ = 2 ^ (Fintype.card ι - S.card) * S.card.choose (S.card / 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, smul_eq_mul]
          have hcard_compl : Fintype.card {j : ι // j ∉ S} = Fintype.card ι - S.card := by
            rw [Fintype.card_subtype_compl, Fintype.card_coe]
          rw [hcard_compl]
  have hS_le : S.card ≤ Fintype.card ι := Finset.card_le_univ S
  have hTcard_real : (T.card : ℝ) ≤
      2 ^ (Fintype.card ι - S.card) * (S.card.choose (S.card / 2) : ℝ) := by
    exact_mod_cast hTcard
  have hbinom : (S.card.choose (S.card / 2) : ℝ) * Real.sqrt (S.card + 1) ≤ 2 ^ S.card :=
    Nat.choose_middle_mul_sqrt_le_two_pow S.card
  have hmul_le : Real.sqrt S.card * (T.card : ℝ) ≤ 2 ^ Fintype.card ι := by
    calc Real.sqrt S.card * (T.card : ℝ)
        ≤ Real.sqrt (S.card + 1) * (T.card : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (Nat.cast_nonneg _)
      _ ≤ Real.sqrt (S.card + 1) *
            (2 ^ (Fintype.card ι - S.card) * (S.card.choose (S.card / 2) : ℝ)) :=
          mul_le_mul_of_nonneg_left hTcard_real (Real.sqrt_nonneg _)
      _ = 2 ^ (Fintype.card ι - S.card) *
            ((S.card.choose (S.card / 2) : ℝ) * Real.sqrt (S.card + 1)) := by ring
      _ ≤ 2 ^ (Fintype.card ι - S.card) * 2 ^ S.card :=
          mul_le_mul_of_nonneg_left hbinom (by positivity)
      _ = 2 ^ Fintype.card ι := by rw [← pow_add, Nat.sub_add_cancel hS_le]
  have hsqrt_pos : 0 < Real.sqrt S.card := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hS)
  rw [div_le_div_iff₀ (by positivity) hsqrt_pos]
  simpa [one_mul, mul_comm] using hmul_le

private lemma map_coordCouple_bernoulli_prod_uniform {q : ℝ} (hq : |q| ≤ 1) :
    ((bernoulliMeasure true false ⟨|q|, abs_nonneg q, hq⟩).prod
      (Measure.uniformOfFinset (Finset.univ : Finset Bool))).map
        (fun b : Bool × Bool ↦ if b.1 then decide (0 ≤ q) else b.2) =
      signCoordMeasure q := by
  let qAbs : unitInterval := ⟨|q|, abs_nonneg q, hq⟩
  let f : Bool × Bool → Bool := fun b ↦ if b.1 then decide (0 ≤ q) else b.2
  rw [Measure.ext_iff_singleton]
  intro c
  have hf_meas : Measurable f := Measurable.of_discrete
  rw [Measure.map_apply hf_meas (measurableSet_singleton c),
    Measure.prod_apply (hf_meas (measurableSet_singleton c))]
  have hpre : ∀ b₁ : Bool, Prod.mk b₁ ⁻¹' (f ⁻¹' {c}) =
      if b₁ then {b₂ : Bool | decide (0 ≤ q) = c} else {c} := by
    intro b₁
    ext b₂
    cases b₁ <;> simp [f]
  simp_rw [hpre]
  have hber_t : bernoulliMeasure true false qAbs {true} = ENNReal.ofReal |q| := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
      bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)]
  have hber_f : bernoulliMeasure true false qAbs {false} = ENNReal.ofReal (1 - |q|) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
      bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl]
  have hlint : ∫⁻ b₁ : Bool,
      (Measure.uniformOfFinset (Finset.univ : Finset Bool))
        (if b₁ then {b₂ : Bool | decide (0 ≤ q) = c} else {c})
      ∂bernoulliMeasure true false qAbs =
      ENNReal.ofReal |q| *
          (Measure.uniformOfFinset (Finset.univ : Finset Bool)) {b₂ : Bool | decide (0 ≤ q) = c} +
        ENNReal.ofReal (1 - |q|) *
          (Measure.uniformOfFinset (Finset.univ : Finset Bool)) {c} := by
    rw [bernoulliMeasure_def, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
    simp only [ite_true, Bool.false_eq_true, ite_false, ENNReal.smul_def, smul_eq_mul,
      ENNReal.coe_nnreal_eq]
    rfl
  rw [hlint]
  have hν_single :
      (Measure.uniformOfFinset (Finset.univ : Finset Bool)) {c} = ENNReal.ofReal (1 / 2) := by
    simp [Measure.uniformOfFinset_apply_singleton]
  have hν_univ :
      (Measure.uniformOfFinset (Finset.univ : Finset Bool)) Set.univ = 1 := measure_univ
  have hq_ge : -1 ≤ q := (abs_le.mp hq).1
  have hq_le : q ≤ 1 := (abs_le.mp hq).2
  by_cases hq0 : 0 ≤ q <;> cases c
  · have hset : {b₂ : Bool | decide (0 ≤ q) = false} = ∅ := by ext; simp [hq0]
    rw [hset, measure_empty, mul_zero, zero_add, hν_single,
      signCoordMeasure_singleton_false hq, abs_of_nonneg hq0, ← ENNReal.ofReal_mul (by linarith)]
    ring_nf
  · have hset : {b₂ : Bool | decide (0 ≤ q) = true} = Set.univ := by ext; simp [hq0]
    rw [hset, hν_univ, mul_one, hν_single, signCoordMeasure_singleton_true hq, abs_of_nonneg hq0,
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add hq0 (by linarith)]
    ring_nf
  · have hset : {b₂ : Bool | decide (0 ≤ q) = false} = Set.univ := by ext; simp [hq0]
    have habs : |q| = -q := abs_of_neg (lt_of_not_ge hq0)
    rw [hset, hν_univ, mul_one, hν_single, signCoordMeasure_singleton_false hq, habs,
      ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add (neg_nonneg.mpr (le_of_not_ge hq0)) (by linarith)]
    ring_nf
  · have hset : {b₂ : Bool | decide (0 ≤ q) = true} = ∅ := by ext; simp [hq0]
    have habs : |q| = -q := abs_of_neg (lt_of_not_ge hq0)
    rw [hset, measure_empty, mul_zero, zero_add, hν_single,
      signCoordMeasure_singleton_true hq, habs, ← ENNReal.ofReal_mul (by linarith)]
    ring_nf

private lemma map_prod_bias_uniform_eq_signCubeBiasMeasure {ι : Type*} [Fintype ι]
    {p : ι → ℝ} (hp : ∀ i, |p i| ≤ 1) :
    ((Measure.pi fun i : ι ↦
        bernoulliMeasure true false ⟨|p i|, abs_nonneg (p i), hp i⟩).prod
      (uniformBoolCubeMeasure ι)).map
        (fun q : (ι → Bool) × (ι → Bool) ↦ fun i : ι ↦
          if q.1 i then decide (0 ≤ p i) else q.2 i) =
      signCubeBiasMeasure p := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow Bool Bool ι
  have hprod_eq :
      (Measure.pi fun i : ι ↦
        (bernoulliMeasure true false ⟨|p i|, abs_nonneg (p i), hp i⟩).prod
          (Measure.uniformOfFinset (Finset.univ : Finset Bool))).map e =
      (Measure.pi fun i : ι ↦
        bernoulliMeasure true false ⟨|p i|, abs_nonneg (p i), hp i⟩).prod
        (Measure.pi fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)) :=
    (measurePreserving_arrowProdEquivProdArrow Bool Bool ι _ _).map_eq
  rw [uniformBoolCubeMeasure_def, ← hprod_eq,
    Measure.map_map Measurable.of_discrete e.measurable]
  let g : ι → (Bool × Bool) → Bool := fun i b ↦ if b.1 then decide (0 ≤ p i) else b.2
  have hcomp :
      ((fun q : (ι → Bool) × (ι → Bool) ↦ fun i : ι ↦
        if q.1 i then decide (0 ≤ p i) else q.2 i) ∘ e) =
      fun f : ι → Bool × Bool ↦ fun i : ι ↦ g i (f i) := rfl
  rw [hcomp, Measure.pi_map_pi (f := g) fun _ ↦ Measurable.of_discrete.aemeasurable]
  refine congr_arg Measure.pi (funext fun i ↦ ?_)
  exact map_coordCouple_bernoulli_prod_uniform (hp i)

/-- Constant `6` in the biased Littlewood–Offord anti-concentration inequality for
`‖p‖_∞ ≤ 1 / 2`. -/
def littlewoodBiasedConst : ℝ := 6

/-- Definitional unfolding of `ProbabilityTheory.littlewoodBiasedConst`. -/
theorem littlewoodBiasedConst_def : littlewoodBiasedConst = 6 := rfl

/-- `ProbabilityTheory.littlewoodBiasedConst` satisfies `1 ≤ littlewoodBiasedConst`. -/
theorem littlewoodBiasedConst_ge_one : 1 ≤ littlewoodBiasedConst := by
  rw [littlewoodBiasedConst_def]
  norm_num

/-- **Biased Littlewood–Offord anti-concentration inequality**: for any weight vector `v : ι → ℝ`,
bias vector `p : ι → ℝ` satisfying `|p i| ≤ 1 / 2` for all `i`, nonempty subset `S : Finset ι`
(`1 ≤ S.card`), and radius `α : ℝ` with `∀ i ∈ S, α ≤ |v i|`,
`levyConcentration (signCubeBiasMeasure p) (biasedLinearForm v) α ≤ littlewoodBiasedConst / √|S|`.
-/
theorem levyConcentration_biasedLinearForm_le {ι : Type*} [Fintype ι]
    (v : ι → ℝ) {p : ι → ℝ} (hp : ∀ i, |p i| ≤ 1 / 2)
    {S : Finset ι} (hS : 1 ≤ S.card) {α : ℝ}
    (hv : ∀ i ∈ S, α ≤ |v i|) :
    levyConcentration (signCubeBiasMeasure p) (biasedLinearForm v) α ≤
      littlewoodBiasedConst / Real.sqrt S.card := by
  classical
  by_cases hα : α ≤ 0
  · rw [levyConcentration_nonpos _ _ hα, littlewoodBiasedConst_def]
    positivity
  push Not at hα
  have hp1 : ∀ i, |p i| ≤ 1 := fun i ↦ (hp i).trans (by norm_num)
  let μξ : Measure (ι → Bool) :=
    Measure.pi fun i ↦ bernoulliMeasure true false ⟨|p i|, abs_nonneg (p i), hp1 i⟩
  let μη : Measure (ι → Bool) := uniformBoolCubeMeasure ι
  let Φ : (ι → Bool) × (ι → Bool) → (ι → Bool) := fun q i ↦
    if q.1 i then decide (0 ≤ p i) else q.2 i
  have hmap : (μξ.prod μη).map Φ = signCubeBiasMeasure p :=
    map_prod_bias_uniform_eq_signCubeBiasMeasure hp1
  let G : Set (ι → Bool) :=
    {ξ | S.card ≤ 4 * (S.filter (fun i ↦ ξ i = false)).card}
  have hbad : μξ Gᶜ ≤ ENNReal.ofReal (4 / (S.card : ℝ)) := by
    let Y : ι → (ι → Bool) → ℝ := fun i ξ ↦ if ξ i = false then 1 else 0
    let Ysum : (ι → Bool) → ℝ := fun ξ ↦ ∑ i ∈ S, Y i ξ
    have hY_memLp : ∀ i ∈ S, MemLp (Y i) 2 μξ := fun i _ ↦
      MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ξ ↦ by
          dsimp [Y]
          split_ifs <;> norm_num)
    have hYsum_memLp : MemLp Ysum 2 μξ := by
      have hEq : Ysum = ∑ i ∈ S, Y i := by ext ξ; simp [Ysum]
      rw [hEq]
      exact memLp_finsetSum' S hY_memLp
    have hind : iIndepFun Y μξ := by
      have hY_eq : Y = fun i ξ ↦ (fun b : Bool ↦ if b = false then (1 : ℝ) else 0) (ξ i) := rfl
      rw [hY_eq]
      exact (iIndepFun_pi fun _ ↦ aemeasurable_id).comp
        (fun _ (b : Bool) ↦ if b = false then (1 : ℝ) else 0)
        fun _ ↦ Measurable.of_discrete
    have hvar_sum : Var[Ysum; μξ] ≤ (S.card : ℝ) / 4 := by
      have hEq : Ysum = ∑ i ∈ S, Y i := by ext ξ; simp [Ysum]
      rw [hEq, IndepFun.variance_sum hY_memLp (fun i _ j _ hij ↦ hind.indepFun hij)]
      have hvar_each : ∀ i ∈ S, Var[Y i; μξ] ≤ 1 / 4 := fun i _ ↦ by
        have hbdd : ∀ᵐ ξ ∂μξ, Y i ξ ∈ Set.Icc (0 : ℝ) 1 :=
          Filter.Eventually.of_forall fun ξ ↦ by
            dsimp [Y]
            split_ifs <;> simp
        calc Var[Y i; μξ]
            ≤ ((1 - 0) / 2) ^ 2 :=
              variance_le_sq_of_bounded hbdd Measurable.of_discrete.aemeasurable
          _ = 1 / 4 := by norm_num
      calc ∑ i ∈ S, Var[Y i; μξ]
          ≤ ∑ _i ∈ S, (1 / 4 : ℝ) := Finset.sum_le_sum hvar_each
        _ = (S.card : ℝ) / 4 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hmean_sum : (S.card : ℝ) / 2 ≤ ∫ ξ, Ysum ξ ∂μξ := by
      have hmean_each : ∀ i : ι, ∫ ξ, Y i ξ ∂μξ = 1 - |p i| := fun i ↦ by
        have hm : AEMeasurable (fun ξ : ι → Bool ↦ ξ i) μξ :=
          (measurable_pi_apply i).aemeasurable
        have hasm : AEStronglyMeasurable (fun b : Bool ↦ if b = false then (1 : ℝ) else 0)
            (μξ.map (fun ξ : ι → Bool ↦ ξ i)) := .of_discrete
        change ∫ ξ : ι → Bool, (fun b : Bool ↦ if b = false then (1 : ℝ) else 0) (ξ i) ∂μξ =
          1 - |p i|
        rw [← integral_map hm hasm, (measurePreserving_eval _ i).map_eq, integral_bernoulliMeasure]
        simp
      have hInt : ∫ ξ, Ysum ξ ∂μξ = ∑ i ∈ S, (1 - |p i|) := by
        dsimp [Ysum]
        rw [integral_finsetSum S fun _ _ ↦ Integrable.of_finite]
        exact Finset.sum_congr rfl fun i _ ↦ hmean_each i
      rw [hInt]
      calc (S.card : ℝ) / 2
          = ∑ _i ∈ S, (1 / 2 : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ i ∈ S, (1 - |p i|) :=
            Finset.sum_le_sum fun i _ ↦ by linarith [hp i]
    have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS
    have hc_pos : (0 : ℝ) < (S.card : ℝ) / 4 := by positivity
    have hsub_bad : Gᶜ ⊆ {ξ | (S.card : ℝ) / 4 ≤ |Ysum ξ - ∫ ξ', Ysum ξ' ∂μξ|} := by
      intro ξ hξ
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, G] at hξ
      simp only [Set.mem_ofPred_eq]
      have hY_lt : 4 * Ysum ξ < (S.card : ℝ) := by
        have hboole : Ysum ξ = ((S.filter (fun i ↦ ξ i = false)).card : ℝ) := by
          simp [Ysum, Y, Finset.sum_boole]
        rw [hboole]
        exact_mod_cast hξ
      have hdiff : (S.card : ℝ) / 4 ≤ (∫ ξ', Ysum ξ' ∂μξ) - Ysum ξ := by linarith
      exact hdiff.trans ((le_abs_self _).trans_eq (abs_sub_comm _ _))
    have hcheb := meas_ge_le_variance_div_sq hYsum_memLp hc_pos
    have hdiv_le : Var[Ysum; μξ] / ((S.card : ℝ) / 4) ^ 2 ≤ 4 / (S.card : ℝ) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hc_pos) hS_pos]
      calc Var[Ysum; μξ] * (S.card : ℝ)
          ≤ ((S.card : ℝ) / 4) * (S.card : ℝ) :=
            mul_le_mul_of_nonneg_right hvar_sum hS_pos.le
        _ = 4 * ((S.card : ℝ) / 4) ^ 2 := by ring
    exact (measure_mono hsub_bad).trans
      (hcheb.trans (ENNReal.ofReal_le_ofReal hdiv_le))
  rw [levyConcentration_le_iff]
  intro t
  let E : Set ((ι → Bool) × (ι → Bool)) :=
    {q | ‖biasedLinearForm v (Φ q) - t‖ < α}
  have hgood : ∀ ξ ∈ G,
      μη (Prod.mk ξ ⁻¹' E) ≤ ENNReal.ofReal (2 / Real.sqrt S.card) := by
    intro ξ hξ
    simp only [Set.mem_ofPred_eq, G] at hξ
    let Sfair : Finset ι := S.filter (fun i ↦ ξ i = false)
    have hSfair_pos : 1 ≤ Sfair.card := by
      change S.card ≤ 4 * Sfair.card at hξ
      omega
    let vξ : ι → ℝ := fun i ↦ if ξ i then 0 else v i
    let cξ : ℝ := ∑ i : ι, if ξ i then v i * (if 0 ≤ p i then (1 : ℝ) else -1) else 0
    have hform : ∀ η : ι → Bool,
        biasedLinearForm v (Φ (ξ, η)) = biasedLinearForm vξ η + cξ := fun η ↦ by
      simp only [biasedLinearForm_apply, Φ, vξ, cξ, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases hξi : ξ i
      · simp [hξi]
      · by_cases hpi : 0 ≤ p i
        · simp [hξi, hpi, SignCube.vertex_apply]
        · simp [hξi, hpi, SignCube.vertex_apply]
    have hpre_eq : Prod.mk ξ ⁻¹' E = {η : ι → Bool | ‖biasedLinearForm vξ η - (t - cξ)‖ < α} := by
      ext η
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, hform η]
      have harith : (biasedLinearForm vξ η + cξ) - t = biasedLinearForm vξ η - (t - cξ) := by
        ring
      rw [harith]
    have hvξ : ∀ i ∈ Sfair, α ≤ |vξ i| := fun i hi ↦ by
      have hiS : i ∈ S := (Finset.mem_filter.mp hi).1
      have hξf : ξ i = false := (Finset.mem_filter.mp hi).2
      simpa [vξ, hξf] using hv i hiS
    have hconc := levyConcentration_biasedLinearForm_zero_le vξ hSfair_pos hvξ
    have hball : μη.real (Prod.mk ξ ⁻¹' E) ≤ 1 / Real.sqrt Sfair.card := by
      rw [hpre_eq]
      exact (measureReal_norm_sub_lt_le_levyConcentration μη (biasedLinearForm vξ) (t - cξ) α).trans
        hconc
    have hsqrt_cmp : 1 / Real.sqrt Sfair.card ≤ 2 / Real.sqrt S.card := by
      have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS
      have hSfair_real_pos : (0 : ℝ) < Sfair.card := Nat.cast_pos.mpr hSfair_pos
      have hsqrt_le : Real.sqrt S.card ≤ 2 * Real.sqrt Sfair.card := by
        calc Real.sqrt S.card
            ≤ Real.sqrt (4 * (Sfair.card : ℝ)) :=
              Real.sqrt_le_sqrt (by exact_mod_cast hξ)
          _ = Real.sqrt (2 ^ 2 * (Sfair.card : ℝ)) := by norm_num
          _ = 2 * Real.sqrt Sfair.card := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hSfair_real_pos) (Real.sqrt_pos.mpr hS_pos)]
      linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top μη _), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal (hball.trans hsqrt_cmp)
  have hpoint : ∀ ξ : ι → Bool,
      μη (Prod.mk ξ ⁻¹' E) ≤ ENNReal.ofReal (2 / Real.sqrt S.card) + Gᶜ.indicator 1 ξ := by
    intro ξ
    by_cases hξ : ξ ∈ G
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hξ), add_zero]
      exact hgood ξ hξ
    · rw [Set.indicator_of_mem (Set.mem_compl hξ)]
      exact (measure_mono (Set.subset_univ _)).trans (measure_univ.le.trans le_add_self)
  have hmeas_E : (μξ.prod μη) E ≤
      ENNReal.ofReal (2 / Real.sqrt S.card) + ENNReal.ofReal (4 / (S.card : ℝ)) := by
    rw [Measure.prod_apply MeasurableSet.of_discrete]
    calc ∫⁻ ξ, μη (Prod.mk ξ ⁻¹' E) ∂μξ
        ≤ ∫⁻ ξ, (ENNReal.ofReal (2 / Real.sqrt S.card) + Gᶜ.indicator 1 ξ) ∂μξ :=
          lintegral_mono hpoint
      _ = (∫⁻ _ξ, ENNReal.ofReal (2 / Real.sqrt S.card) ∂μξ) + ∫⁻ ξ, Gᶜ.indicator 1 ξ ∂μξ :=
          lintegral_add_left measurable_const _
      _ = ENNReal.ofReal (2 / Real.sqrt S.card) + μξ Gᶜ := by
          rw [lintegral_const, measure_univ, mul_one,
            lintegral_indicator_one MeasurableSet.of_discrete]
      _ ≤ ENNReal.ofReal (2 / Real.sqrt S.card) + ENNReal.ofReal (4 / (S.card : ℝ)) := by
          gcongr
  have hreal_E : (signCubeBiasMeasure p).real {x | ‖biasedLinearForm v x - t‖ < α} ≤
      2 / Real.sqrt S.card + 4 / (S.card : ℝ) := by
    rw [← hmap, measureReal_def, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    change ((μξ.prod μη) E).toReal ≤ 2 / Real.sqrt S.card + 4 / (S.card : ℝ)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hmeas_E
    rw [← ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 / Real.sqrt S.card + 4 / (S.card : ℝ))]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_E
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS
  have hsqrt_pos : 0 < Real.sqrt S.card := Real.sqrt_pos.mpr hS_pos
  have hsqrt_le_card : Real.sqrt S.card ≤ (S.card : ℝ) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt S.card :=
      Real.one_le_sqrt.mpr (by exact_mod_cast hS)
    calc Real.sqrt S.card
        = Real.sqrt S.card * 1 := (mul_one _).symm
      _ ≤ Real.sqrt S.card * Real.sqrt S.card :=
          mul_le_mul_of_nonneg_left h1 hsqrt_pos.le
      _ = (S.card : ℝ) := Real.mul_self_sqrt hS_pos.le
  have h4_le : 4 / (S.card : ℝ) ≤ 4 / Real.sqrt S.card :=
    div_le_div_of_nonneg_left (by norm_num) hsqrt_pos hsqrt_le_card
  calc (signCubeBiasMeasure p).real {x | ‖biasedLinearForm v x - t‖ < α}
      ≤ 2 / Real.sqrt S.card + 4 / (S.card : ℝ) := hreal_E
    _ ≤ 2 / Real.sqrt S.card + 4 / Real.sqrt S.card := by gcongr
    _ = littlewoodBiasedConst / Real.sqrt S.card := by
        rw [littlewoodBiasedConst_def]
        ring

/-- Existence of a universal constant `C ≥ 1` for the biased Littlewood–Offord anti-concentration
inequality under `‖p‖_∞ ≤ 1 / 2`. -/
theorem exists_littlewoodBiasedConst.{u} :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {ι : Type u} [Fintype ι] (v : ι → ℝ) {p : ι → ℝ},
        (∀ i, |p i| ≤ 1 / 2) →
        ∀ {S : Finset ι}, 1 ≤ S.card →
        ∀ {α : ℝ}, (∀ i ∈ S, α ≤ |v i|) →
        levyConcentration (signCubeBiasMeasure p) (biasedLinearForm v) α ≤
          C / Real.sqrt S.card := by
  refine ⟨littlewoodBiasedConst, littlewoodBiasedConst_ge_one, ?_⟩
  intro ι _ v p hp S hS α hv
  exact levyConcentration_biasedLinearForm_le v hp hS hv

end BiasedLittlewoodOfford

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` positive witness on `Fin 2` for
`measureReal_abs_biasedLinearForm_sub_gt_le`: for `v = ![1, 1]`, `p = ![1 / 2, -1 / 2]`, and
`σ = 1`, the tail event `{x | √2 < |v ⬝ ε(x) - 0|}` has probability `3 / 8 ≤ 2 * exp (-1 / 2)`. -/
theorem biased_hoeffding_fin2_witness :
    let v : Fin 2 → ℝ := ![1, 1]
    let p : Fin 2 → ℝ := ![1 / 2, -1 / 2]
    (∀ i : Fin 2, |p i| ≤ 1) ∧
      (signCubeBiasMeasure p).real
          {x | 1 * Real.sqrt (∑ i, v i ^ 2) < |biasedLinearForm v x - ∑ i, v i * p i|} = 3 / 8 ∧
      (signCubeBiasMeasure p).real
          {x | 1 * Real.sqrt (∑ i, v i ^ 2) < |biasedLinearForm v x - ∑ i, v i * p i|} ≤
        2 * Real.exp (-(1 : ℝ) ^ 2 / 2) := by
  intro v p
  have hp : ∀ i : Fin 2, |p i| ≤ 1 := fun i ↦ by
    fin_cases i <;> simp [p] <;> norm_num
  have hmean : ∑ i : Fin 2, v i * p i = 0 := by
    simp [Fin.sum_univ_two, v, p]
    norm_num
  have hnorm : ∑ i : Fin 2, v i ^ 2 = 2 := by
    simp [Fin.sum_univ_two, v]
    norm_num
  have hsqrt_lt : Real.sqrt 2 < 2 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hevent :
      {x : Fin 2 → Bool |
        1 * Real.sqrt (∑ i, v i ^ 2) < |biasedLinearForm v x - ∑ i, v i * p i|} =
      ({![true, true], ![false, false]} : Finset (Fin 2 → Bool)) := by
    ext x
    simp only [hmean, sub_zero, hnorm, one_mul, biasedLinearForm_apply, Fin.sum_univ_two,
      SignCube.vertex_apply, Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    cases hx0 : x 0 <;> cases hx1 : x 1
    · constructor
      · intro _; right; ext j; fin_cases j <;> simp [hx0, hx1]
      · intro _
        simp [v]
        linarith [abs_of_neg (by norm_num : (-1 : ℝ) + -1 < 0)]
    · constructor
      · intro h; simp [v] at h; linarith [Real.sqrt_nonneg 2]
      · rintro (h | h) <;> have h1 := congrFun h 1 <;> simp_all
    · constructor
      · intro h; simp [v] at h; linarith [Real.sqrt_nonneg 2]
      · rintro (h | h) <;> have h0 := congrFun h 0 <;> simp_all
    · constructor
      · intro _; left; ext j; fin_cases j <;> simp [hx0, hx1]
      · intro _
        simp [v]
        linarith [abs_of_pos (by norm_num : (0 : ℝ) < 1 + 1)]
  have hprob :
      (signCubeBiasMeasure p).real
          {x | 1 * Real.sqrt (∑ i, v i ^ 2) < |biasedLinearForm v x - ∑ i, v i * p i|} =
        3 / 8 := by
    rw [hevent]
    have hdisj : Disjoint ({![true, true]} : Set (Fin 2 → Bool)) {![false, false]} := by
      rw [Set.disjoint_singleton]
      intro h
      have h0 := congrFun h 0
      simp at h0
    have hcoe : (({![true, true], ![false, false]} : Finset (Fin 2 → Bool)) :
        Set (Fin 2 → Bool)) =
        ({![true, true]} : Set (Fin 2 → Bool)) ∪ {![false, false]} := by
      ext x
      simp [or_comm]
    rw [hcoe, measureReal_union hdisj MeasurableSet.of_discrete
      (measure_ne_top _ _) (measure_ne_top _ _)]
    rw [signCubeBiasMeasure_real_singleton, signCubeBiasMeasure_real_singleton,
      Fin.prod_univ_two, Fin.prod_univ_two]
    simp [p]
    norm_num
  refine ⟨hp, hprob, ?_⟩
  exact measureReal_abs_biasedLinearForm_sub_gt_le v hp (by norm_num)

/-- Concrete `[Nontrivial]` positive witness on `Fin 2` for
`levyConcentration_biasedLinearForm_le`: for `v = ![1, 1]` and `p = ![1 / 2, 1 / 2]`, the
Lévy concentration at radius `α = 1` is `9 / 16 ≤ 6 / √2`. -/
theorem biased_littlewood_offord_fin2_witness :
    let v : Fin 2 → ℝ := ![1, 1]
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let S : Finset (Fin 2) := Finset.univ
    (∀ i : Fin 2, |p i| ≤ 1 / 2) ∧
      1 ≤ S.card ∧
      (∀ i ∈ S, (1 : ℝ) ≤ |v i|) ∧
      levyConcentration (signCubeBiasMeasure p) (biasedLinearForm v) 1 = 9 / 16 ∧
      levyConcentration (signCubeBiasMeasure p) (biasedLinearForm v) 1 ≤
        littlewoodBiasedConst / Real.sqrt S.card := by
  intro v p S
  have hp : ∀ i : Fin 2, |p i| ≤ 1 / 2 := fun i ↦ by
    fin_cases i <;> simp [p]
  have hS : 1 ≤ S.card := by simp [S]
  have hv : ∀ i ∈ S, (1 : ℝ) ≤ |v i| := fun i _ ↦ by
    fin_cases i <;> simp [v]
  have hsingle : ∀ x : Fin 2 → Bool,
      (signCubeBiasMeasure p).real {x} =
        if x = ![true, true] then 9 / 16
        else if x = ![false, false] then 1 / 16
        else 3 / 16 := by
    intro x
    rw [signCubeBiasMeasure_real_singleton, Fin.prod_univ_two]
    cases hx0 : x 0 <;> cases hx1 : x 1
    · have heq2 : x = ![false, false] := by ext j; fin_cases j <;> simp [hx0, hx1]
      subst heq2
      simp [p]
      norm_num
    · have hneq1 : x ≠ ![true, true] := fun h ↦ by have := congrFun h 0; simp_all
      have hneq2 : x ≠ ![false, false] := fun h ↦ by have := congrFun h 1; simp_all
      simp [hneq1, hneq2, p]
      norm_num
    · have hneq1 : x ≠ ![true, true] := fun h ↦ by have := congrFun h 1; simp_all
      have hneq2 : x ≠ ![false, false] := fun h ↦ by have := congrFun h 0; simp_all
      simp [hneq1, hneq2, p]
      norm_num
    · have heq1 : x = ![true, true] := by ext j; fin_cases j <;> simp [hx0, hx1]
      subst heq1
      simp [p]
      norm_num
  have hval : ∀ x : Fin 2 → Bool,
      biasedLinearForm v x =
        if x = ![true, true] then 2
        else if x = ![false, false] then -2
        else 0 := by
    intro x
    simp only [biasedLinearForm_apply, Fin.sum_univ_two, SignCube.vertex_apply]
    cases hx0 : x 0 <;> cases hx1 : x 1
    · have heq2 : x = ![false, false] := by ext j; fin_cases j <;> simp [hx0, hx1]
      subst heq2
      simp [v]
      norm_num
    · have hneq1 : x ≠ ![true, true] := fun h ↦ by have := congrFun h 0; simp_all
      have hneq2 : x ≠ ![false, false] := fun h ↦ by have := congrFun h 1; simp_all
      simp [hneq1, hneq2, v]
    · have hneq1 : x ≠ ![true, true] := fun h ↦ by have := congrFun h 1; simp_all
      have hneq2 : x ≠ ![false, false] := fun h ↦ by have := congrFun h 0; simp_all
      simp [hneq1, hneq2, v]
    · have heq1 : x = ![true, true] := by ext j; fin_cases j <;> simp [hx0, hx1]
      subst heq1
      simp [v]
      norm_num
  have hball_le : ∀ t : ℝ,
      (signCubeBiasMeasure p).real {x | ‖biasedLinearForm v x - t‖ < 1} ≤ 9 / 16 := by
    intro t
    have hsum_meas : (signCubeBiasMeasure p).real {x | ‖biasedLinearForm v x - t‖ < 1} =
        ∑ x ∈ Finset.univ.filter (fun x ↦ |biasedLinearForm v x - t| < 1),
          (signCubeBiasMeasure p).real {x} := by
      let F := Finset.univ.filter (fun x : Fin 2 → Bool ↦ |biasedLinearForm v x - t| < 1)
      have hF : {x : Fin 2 → Bool | ‖biasedLinearForm v x - t‖ < 1} =
          ⋃ x ∈ F, ({x} : Set (Fin 2 → Bool)) := by
        ext x; simp [F, Real.norm_eq_abs]
      rw [hF, measureReal_biUnion_finset (fun x _ y _ hxy ↦ by simp [hxy])
        (fun _ _ ↦ MeasurableSet.of_discrete)]
    rw [hsum_meas]
    let xTT : Fin 2 → Bool := ![true, true]
    let xTF : Fin 2 → Bool := ![true, false]
    let xFT : Fin 2 → Bool := ![false, true]
    let xFF : Fin 2 → Bool := ![false, false]
    have hsub_cases :
        Finset.univ.filter (fun x : Fin 2 → Bool ↦ |biasedLinearForm v x - t| < 1) ⊆ {xTT} ∨
        Finset.univ.filter (fun x : Fin 2 → Bool ↦ |biasedLinearForm v x - t| < 1) ⊆ {xTF, xFT} ∨
        Finset.univ.filter (fun x : Fin 2 → Bool ↦ |biasedLinearForm v x - t| < 1) ⊆ {xFF} := by
      by_cases ht1 : 1 ≤ t
      · left
        intro x hx
        have hlt := (Finset.mem_filter.mp hx).2
        rw [hval x] at hlt
        split_ifs at hlt with h1 h2
        · simp [xTT, h1]
        · exfalso; linarith [abs_sub_lt_iff.mp hlt]
        · exfalso; linarith [abs_sub_lt_iff.mp hlt]
      · by_cases ht2 : t ≤ -1
        · right; right
          intro x hx
          have hlt := (Finset.mem_filter.mp hx).2
          rw [hval x] at hlt
          split_ifs at hlt with h1 h2
          · exfalso; linarith [abs_sub_lt_iff.mp hlt]
          · simp [xFF, h2]
          · exfalso; linarith [abs_sub_lt_iff.mp hlt]
        · right; left
          intro x hx
          have hlt := (Finset.mem_filter.mp hx).2
          rw [hval x] at hlt
          split_ifs at hlt with h1 h2
          · exfalso; linarith [abs_sub_lt_iff.mp hlt]
          · exfalso; linarith [abs_sub_lt_iff.mp hlt]
          · simp only [Finset.mem_insert, Finset.mem_singleton]
            cases hx0 : x 0 <;> cases hx1 : x 1
            · exfalso; apply h2; ext j; fin_cases j <;> simp [hx0, hx1]
            · right; ext j; fin_cases j <;> simp [xFT, hx0, hx1]
            · left; ext j; fin_cases j <;> simp [xTF, hx0, hx1]
            · exfalso; apply h1; ext j; fin_cases j <;> simp [hx0, hx1]
    have hpos_m : ∀ x, 0 ≤ (signCubeBiasMeasure p).real {x} := fun _ ↦ measureReal_nonneg
    rcases hsub_cases with h | h | h
    · calc ∑ x ∈ Finset.univ.filter _, (signCubeBiasMeasure p).real {x}
          ≤ ∑ x ∈ ({xTT} : Finset _), (signCubeBiasMeasure p).real {x} :=
            Finset.sum_le_sum_of_subset_of_nonneg h fun x _ _ ↦ hpos_m x
        _ = 9 / 16 := by simp [hsingle xTT, xTT]
    · have hne : xTF ≠ xFT := fun h0 ↦ by have := congrFun h0 0; simp [xTF, xFT] at h0
      have hxTF1 : xTF ≠ ![true, true] := fun h0 ↦ by have := congrFun h0 1; simp [xTF] at h0
      have hxTF2 : xTF ≠ ![false, false] := fun h0 ↦ by have := congrFun h0 0; simp [xTF] at h0
      have hxFT1 : xFT ≠ ![true, true] := fun h0 ↦ by have := congrFun h0 0; simp [xFT] at h0
      have hxFT2 : xFT ≠ ![false, false] := fun h0 ↦ by have := congrFun h0 1; simp [xFT] at h0
      calc ∑ x ∈ Finset.univ.filter _, (signCubeBiasMeasure p).real {x}
          ≤ ∑ x ∈ ({xTF, xFT} : Finset _), (signCubeBiasMeasure p).real {x} :=
            Finset.sum_le_sum_of_subset_of_nonneg h fun x _ _ ↦ hpos_m x
        _ = 6 / 16 := by
            rw [Finset.sum_pair hne, hsingle xTF, hsingle xFT]
            simp [hxTF1, hxTF2, hxFT1, hxFT2]
            norm_num
        _ ≤ 9 / 16 := by norm_num
    · calc ∑ x ∈ Finset.univ.filter _, (signCubeBiasMeasure p).real {x}
          ≤ ∑ x ∈ ({xFF} : Finset _), (signCubeBiasMeasure p).real {x} :=
            Finset.sum_le_sum_of_subset_of_nonneg h fun x _ _ ↦ hpos_m x
        _ = 1 / 16 := by simp [hsingle xFF, xFF]
        _ ≤ 9 / 16 := by norm_num
  have hconc_eq : levyConcentration (signCubeBiasMeasure p) (biasedLinearForm v) 1 = 9 / 16 := by
    refine le_antisymm ((levyConcentration_le_iff _ _ _ _).mpr hball_le) ?_
    have hmem : ![true, true] ∈ {x : Fin 2 → Bool | ‖biasedLinearForm v x - 2‖ < 1} := by
      simp [biasedLinearForm_apply, Fin.sum_univ_two, SignCube.vertex_apply, v]
      norm_num
    have h1 : (9 / 16 : ℝ) ≤ (signCubeBiasMeasure p).real {x | ‖biasedLinearForm v x - 2‖ < 1} := by
      have hs := hsingle ![true, true]
      simp at hs
      calc (9 / 16 : ℝ)
          = (signCubeBiasMeasure p).real {![true, true]} := hs.symm
        _ ≤ (signCubeBiasMeasure p).real {x | ‖biasedLinearForm v x - 2‖ < 1} :=
            measureReal_mono (Set.singleton_subset_iff.mpr hmem)
    exact h1.trans (measureReal_norm_sub_lt_le_levyConcentration _ _ 2 1)
  refine ⟨hp, hS, hv, hconc_eq, ?_⟩
  exact levyConcentration_biasedLinearForm_le v hp hS hv

/-- Sharpness witness on `Fin 49`: when `p = fun _ ↦ 1` (violating `|p i| ≤ 1 / 2`), the
biased product measure concentrates mass `1` on the all-`true` vertex, giving Lévy concentration
`1 > littlewoodBiasedConst / √49 = 6 / 7`. -/
theorem biased_littlewood_offord_fin49_sharpness_witness :
    let v : Fin 49 → ℝ := fun _ ↦ 1
    let p : Fin 49 → ℝ := fun _ ↦ 1
    let S : Finset (Fin 49) := Finset.univ
    1 ≤ S.card ∧
      (∀ i ∈ S, (1 : ℝ) ≤ |v i|) ∧
      levyConcentration (signCubeBiasMeasure p) (biasedLinearForm v) 1 = 1 ∧
      littlewoodBiasedConst / Real.sqrt S.card <
        levyConcentration (signCubeBiasMeasure p) (biasedLinearForm v) 1 := by
  intro v p S
  have hS : 1 ≤ S.card := by simp [S]
  have hv : ∀ i ∈ S, (1 : ℝ) ≤ |v i| := fun i _ ↦ by simp [v]
  let xAllTrue : Fin 49 → Bool := fun _ ↦ true
  have hx_prob : (signCubeBiasMeasure p).real {xAllTrue} = 1 := by
    rw [signCubeBiasMeasure_real_singleton]
    have h1 : ∀ i : Fin 49, (signCoordMeasure (p i)).real {xAllTrue i} = 1 := fun i ↦ by
      simp [p, xAllTrue]
    simp [h1]
  have hx_mem : xAllTrue ∈ {x : Fin 49 → Bool | ‖biasedLinearForm v x - 49‖ < 1} := by
    simp [biasedLinearForm_apply, v, xAllTrue]
  have hconc_eq : levyConcentration (signCubeBiasMeasure p) (biasedLinearForm v) 1 = 1 := by
    refine le_antisymm (levyConcentration_le_one _ _ _) ?_
    have h1 : (1 : ℝ) ≤ (signCubeBiasMeasure p).real
        {x : Fin 49 → Bool | ‖biasedLinearForm v x - 49‖ < 1} := by
      calc (1 : ℝ)
          = (signCubeBiasMeasure p).real {xAllTrue} := hx_prob.symm
        _ ≤ (signCubeBiasMeasure p).real
              {x : Fin 49 → Bool | ‖biasedLinearForm v x - 49‖ < 1} :=
            measureReal_mono (Set.singleton_subset_iff.mpr hx_mem)
    exact h1.trans (measureReal_norm_sub_lt_le_levyConcentration _ _ 49 1)
  have hsqrt49 : Real.sqrt S.card = 7 := by
    have hcard : (S.card : ℝ) = 7 ^ 2 := by
      simp [S]
      norm_num
    rw [hcard, Real.sqrt_sq (by norm_num)]
  refine ⟨hS, hv, hconc_eq, ?_⟩
  rw [hconc_eq, hsqrt49, littlewoodBiasedConst_def]
  norm_num

end Witnesses

end ProbabilityTheory
