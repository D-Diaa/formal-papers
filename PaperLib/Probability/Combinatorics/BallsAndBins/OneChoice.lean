module

public import PaperLib.Probability.Distributions.PoissonApprox

import PaperLib.Probability.Concentration.BoundedDifferences
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Multinomial.Marginal
import TauCeti.Probability.Distributions.Multinomial.Moments
import TauCeti.Probability.Distributions.Multinomial.Sampling
import TauCeti.Probability.Distributions.Poisson.StochasticOrder
import TauCeti.Probability.Distributions.Poisson.Tail

/-!
# One-Choice Balls-into-Bins Allocation: Quadratic Potential and Maximum Load

Reusable finite-sample and asymptotic concentration bounds for the One-Choice balls-into-bins
process `multinomialMeasure m (uniformStdSimplex ι)` over a nonempty finite bin type `ι`:

1. **Quadratic potential and exact expectation**:
   `PaperLib.ProbabilityTheory.oneChoiceQuadraticPotential` (`∑ i, (w i : ℝ) ^ 2`), monotonicity,
   Cauchy–Schwarz, and uniform expectation `m + m * (m - 1) / |ι|` (`≤ 2 * |ι|` for `m ≤ |ι|`).
2. **Quadratic-potential concentration (`lem:one_choice_upsilon`)**: ball-count monotonicity,
   truncated McDiarmid + Poisson max-load tail bound, asymptotic decay `≤ n ^ (-c)` for `t ≤ n`,
   and Cauchy–Schwarz sharpness at `t = 2 * |ι|`.
3. **Max-load lower bound (`lem:one_choice_cnlogn`)**: Poisson rate monotonicity, `⌈√r⌉`-block
   lower bound, and uniform-in-`c` lower bound
   `1 - n ^ (-2 : ℤ) ≤ P {w | ∃ i, (c + θ * √c) * log n ≤ w i}` (`θ ∈ (0, 1 / 2]`,
   `c ≥ 1 / log n`, `m ≥ c * n * log n`).
4. **Concrete `[Nontrivial]` witness on `Fin 2`**: private witness for `m = 2` balls into `2` bins.

## Main declarations

All public declarations live in `namespace PaperLib.ProbabilityTheory`:

- `oneChoiceQuadraticPotential`, `oneChoiceQuadraticPotential_def`,
  `oneChoiceQuadraticPotential_zero`, `oneChoiceQuadraticPotential_piSingle`
- `integral_sum_sq_multinomialMeasure_uniform`, `integral_oneChoiceQuadraticPotential_uniform`,
  `integral_sum_sq_multinomialMeasure_uniform_le`
- `multinomialMeasure_uniform_real_sum_sq_mono_balls`,
  `multinomialMeasure_uniform_real_sum_sq_gt_le`,
  `multinomialMeasure_uniform_real_sum_sq_gt_le_of_le`,
  `exists_oneChoice_quadraticPotential_gt_le_rpow`,
  `eventually_oneChoice_quadraticPotential_gt_le_rpow`,
  `multinomialMeasure_uniform_two_mul_sum_sq_le_eq_zero`
- `poissonMeasure_real_Ici_mono_rate`, `poissonMeasure_real_Ici_ge_of_le`,
  `poissonMeasure_real_Ici_ge_oneChoice`,
  `multinomialMeasure_uniform_real_maxLoad_mono_balls`,
  `exists_oneChoice_maxLoad_ge`, `oneChoice_maxLoad_ge_eventually`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Nat

namespace PaperLib.ProbabilityTheory

/-! ### 1. Quadratic Potential and Exact Uniform Multinomial Expectation -/

section QuadraticPotential

/-- The quadratic bin-load potential `∑ i : ι, (w i : ℝ) ^ 2` of a bin-count vector
`w : ι → ℕ`. -/
def oneChoiceQuadraticPotential {ι : Type*} [Fintype ι] (w : ι → ℕ) : ℝ :=
  ∑ i : ι, (w i : ℝ) ^ 2

/-- Defining formula for `PaperLib.ProbabilityTheory.oneChoiceQuadraticPotential`. -/
lemma oneChoiceQuadraticPotential_def {ι : Type*} [Fintype ι] (w : ι → ℕ) :
    oneChoiceQuadraticPotential w = ∑ i : ι, (w i : ℝ) ^ 2 := by
  rfl

/-- The quadratic potential of the zero count vector vanishes. -/
@[simp]
theorem oneChoiceQuadraticPotential_zero {ι : Type*} [Fintype ι] :
    oneChoiceQuadraticPotential (0 : ι → ℕ) = 0 := by
  simp [oneChoiceQuadraticPotential_def]

/-- The quadratic potential of a single-bin load `Pi.single i k` equals `(k : ℝ) ^ 2`. -/
@[simp]
theorem oneChoiceQuadraticPotential_piSingle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (k : ℕ) :
    oneChoiceQuadraticPotential (Pi.single i k) = (k : ℝ) ^ 2 := by
  rw [oneChoiceQuadraticPotential_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Pointwise nonnegativity of `PaperLib.ProbabilityTheory.oneChoiceQuadraticPotential`. -/
theorem oneChoiceQuadraticPotential_nonneg {ι : Type*} [Fintype ι] (w : ι → ℕ) :
    0 ≤ oneChoiceQuadraticPotential w :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Coordinatewise monotonicity of `PaperLib.ProbabilityTheory.oneChoiceQuadraticPotential`. -/
theorem oneChoiceQuadraticPotential_mono {ι : Type*} [Fintype ι] :
    Monotone (oneChoiceQuadraticPotential (ι := ι)) := fun _ _ huv ↦
  Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (huv i)) 2

/-- Cauchy–Schwarz inequality for the quadratic bin-load potential:
`(∑ i, (w i : ℝ)) ^ 2 ≤ Fintype.card ι * oneChoiceQuadraticPotential w`. -/
theorem sq_sum_le_card_mul_oneChoiceQuadraticPotential {ι : Type*} [Fintype ι] (w : ι → ℕ) :
    (∑ i : ι, (w i : ℝ)) ^ 2 ≤ (Fintype.card ι : ℝ) * oneChoiceQuadraticPotential w := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun _ ↦ (1 : ℝ)) (fun i ↦ (w i : ℝ))
  simpa [oneChoiceQuadraticPotential_def] using hcs

/-- Exact second raw moment of a single bin load under uniform multinomial allocation. -/
theorem integral_sq_eval_multinomialMeasure_uniform {ι : Type*} [Fintype ι] [Nonempty ι]
    (m : ℕ) (i : ι) :
    ∫ w : ι → ℕ, (w i : ℝ) ^ 2 ∂multinomialMeasure m (uniformStdSimplex ι) =
      (m : ℝ) / (Fintype.card ι : ℝ) +
        (m : ℝ) * ((m : ℝ) - 1) / (Fintype.card ι : ℝ) ^ 2 := by
  let p := uniformStdSimplex ι; let q := p.multinomialCellProbability i
  have hlaw : HasLaw (fun w : ι → ℕ ↦ (w i : ℝ)) Bin(ℝ, m, q) (multinomialMeasure m p) :=
    (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
      HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, m, q) Bin(m, q)).fun_comp
        ⟨(measurable_pi_apply i).aemeasurable, map_eval_multinomialMeasure m p i⟩
  have hsq : ∫ w : ι → ℕ, (w i : ℝ) ^ 2 ∂multinomialMeasure m p =
      ∫ x : ℝ, x ^ 2 ∂Bin(ℝ, m, q) := by
    rw [← hlaw.map_eq, integral_map hlaw.aemeasurable (by fun_prop)]
  rw [hsq, integral_sq_id_map_cast_binomial, show (q : ℝ) = (Fintype.card ι : ℝ)⁻¹ by
    simp [q, p, Convexity.StdSimplex.coe_multinomialCellProbability, uniformStdSimplex_weights]]
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hn]; ring

/-- Exact expectation of the quadratic bin-load sum `∑ i, (w i : ℝ) ^ 2` under uniform multinomial
allocation of `m` balls into `|ι|` bins: `m + m * (m - 1) / |ι|`. -/
theorem integral_sum_sq_multinomialMeasure_uniform {ι : Type*} [Fintype ι] [Nonempty ι]
    (m : ℕ) :
    ∫ w : ι → ℕ, (∑ i : ι, (w i : ℝ) ^ 2) ∂multinomialMeasure m (uniformStdSimplex ι) =
      (m : ℝ) + (m : ℝ) * ((m : ℝ) - 1) / (Fintype.card ι : ℝ) := by
  have hint : ∀ i ∈ (Finset.univ : Finset ι),
      Integrable (fun w : ι → ℕ ↦ (w i : ℝ) ^ 2) (multinomialMeasure m (uniformStdSimplex ι)) :=
    fun i _ ↦ integrable_multinomialMeasure _ m _
  rw [integral_finsetSum Finset.univ hint]
  simp_rw [integral_sq_eval_multinomialMeasure_uniform, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

/-- Exact expectation of `PaperLib.ProbabilityTheory.oneChoiceQuadraticPotential` under uniform
multinomial allocation of `m` balls into `|ι|` bins. -/
theorem integral_oneChoiceQuadraticPotential_uniform {ι : Type*} [Fintype ι] [Nonempty ι]
    (m : ℕ) :
    ∫ w : ι → ℕ, oneChoiceQuadraticPotential w ∂multinomialMeasure m (uniformStdSimplex ι) =
      (m : ℝ) + (m : ℝ) * ((m : ℝ) - 1) / (Fintype.card ι : ℝ) := by
  simp_rw [oneChoiceQuadraticPotential_def]; exact integral_sum_sq_multinomialMeasure_uniform m

/-- Whenever `m ≤ Fintype.card ι`, the expected quadratic potential under `multinomialMeasure m`
is at most `2 * Fintype.card ι`. -/
theorem integral_sum_sq_multinomialMeasure_uniform_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {m : ℕ} (hm : m ≤ Fintype.card ι) :
    ∫ w : ι → ℕ, (∑ i : ι, (w i : ℝ) ^ 2) ∂multinomialMeasure m (uniformStdSimplex ι) ≤
      2 * (Fintype.card ι : ℝ) := by
  rw [integral_sum_sq_multinomialMeasure_uniform]
  have hm_real : (m : ℝ) ≤ Fintype.card ι := Nat.cast_le.mpr hm
  rcases Nat.eq_zero_or_pos m with rfl | _
  · simp
  · have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hdiv : (m : ℝ) * ((m : ℝ) - 1) / (Fintype.card ι : ℝ) ≤ (m : ℝ) :=
      (div_le_iff₀ hn).mpr (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m))
    linarith

end QuadraticPotential

/-! ### 2. Quadratic-Potential Concentration (`lem:one_choice_upsilon`) -/

section QuadraticConcentration

/-- Sample-size monotonicity for the quadratic-potential upper tail `{w | a < ∑ i, (w i : ℝ) ^ 2}`
under uniform multinomial allocation. -/
theorem multinomialMeasure_uniform_real_sum_sq_mono_balls {ι : Type*} [Fintype ι] [Nonempty ι]
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (a : ℝ) :
    (multinomialMeasure t₁ (uniformStdSimplex ι)).real
        {w : ι → ℕ | a < ∑ i, (w i : ℝ) ^ 2} ≤
      (multinomialMeasure t₂ (uniformStdSimplex ι)).real
        {w : ι → ℕ | a < ∑ i, (w i : ℝ) ^ 2} :=
  multinomialMeasure_real_le_of_le_of_monotone (uniformStdSimplex ι)
    (fun _ _ hxy hx ↦ lt_of_lt_of_le hx (oneChoiceQuadraticPotential_mono hxy)) ht

private lemma min_succ_sq_sub_min_sq_bounds (m k : ℕ) :
    0 ≤ min (((m + 1 : ℕ) : ℝ) ^ 2) ((k : ℝ) ^ 2) - min ((m : ℝ) ^ 2) ((k : ℝ) ^ 2) ∧
      min (((m + 1 : ℕ) : ℝ) ^ 2) ((k : ℝ) ^ 2) -
          min ((m : ℝ) ^ 2) ((k : ℝ) ^ 2) ≤ 2 * (k : ℝ) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hsq_mono : (m : ℝ) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
  refine ⟨sub_nonneg.mpr (min_le_min_right _ hsq_mono), ?_⟩
  by_cases hmk : k ≤ m
  · have hkm : (k : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg k) (Nat.cast_le.mpr hmk) 2
    rw [min_eq_right (hkm.trans hsq_mono), min_eq_right hkm, sub_self]; positivity
  · have hm1_le_k : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hmk
    rw [min_eq_left (pow_le_pow_left₀ hm0 (by linarith) 2)]
    have hstep := min_le_left (((m + 1 : ℕ) : ℝ) ^ 2) ((k : ℝ) ^ 2)
    push_cast at hstep ⊢; nlinarith

private lemma hasBoundedDifferences_truncSumSq_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t k : ℕ) :
    HasBoundedDifferences
      (fun x : Fin t → ι ↦
        ∑ i : ι, min ((((Finset.univ.filter fun j : Fin t ↦ x j = i).card : ℕ) : ℝ) ^ 2)
          ((k : ℝ) ^ 2))
      (fun _ : Fin t ↦ 2 * (k : ℝ)) := by
  rw [hasBoundedDifferences_iff]
  intro j₀ x x' hxx'
  let s₀ : Finset (Fin t) := Finset.univ.erase j₀
  let c : ι → ℕ := fun i ↦ (s₀.filter fun j ↦ x j = i).card
  have hc' : ∀ i, (s₀.filter fun j ↦ x' j = i).card = c i := fun i ↦
    congrArg Finset.card (Finset.filter_congr fun j hj ↦ by rw [hxx' j (Finset.mem_erase.mp hj).1])
  have hcount : ∀ (y : Fin t → ι) (i : ι),
      (Finset.univ.filter fun j : Fin t ↦ y j = i).card =
        (s₀.filter fun j ↦ y j = i).card + (if y j₀ = i then 1 else 0) := by
    intro y i
    have huniv : (Finset.univ : Finset (Fin t)) = insert j₀ s₀ :=
      (Finset.insert_erase (Finset.mem_univ j₀)).symm
    by_cases hy : y j₀ = i
    · rw [huniv, Finset.filter_insert, ite_eq_left hy, Finset.card_insert_of_notMem, ite_eq_left hy]
      exact fun hmem ↦ Finset.notMem_erase j₀ Finset.univ (Finset.mem_filter.mp hmem).1
    · rw [huniv, Finset.filter_insert, ite_eq_right hy, ite_eq_right hy, add_zero]
  let g : ℕ → ℝ := fun m ↦ min ((m : ℝ) ^ 2) ((k : ℝ) ^ 2)
  have hdiff_i : ∀ i : ι,
      g (Finset.univ.filter fun j : Fin t ↦ x j = i).card -
          g (Finset.univ.filter fun j : Fin t ↦ x' j = i).card =
        (if x j₀ = i then g (c i + 1) - g (c i) else 0) -
          (if x' j₀ = i then g (c i + 1) - g (c i) else 0) := fun i ↦ by
    have hcx : (s₀.filter fun j ↦ x j = i).card = c i := rfl
    rw [hcount x i, hcount x' i, hc' i, hcx]
    by_cases h1 : x j₀ = i <;> by_cases h2 : x' j₀ = i <;> simp [h1, h2]
  have hsum_single : ∀ a : ι,
      (∑ i : ι, if a = i then g (c i + 1) - g (c i) else 0) = g (c a + 1) - g (c a) := fun a ↦
    (Finset.sum_eq_single a (fun i _ hi ↦ by simp [Ne.symm hi])
      (fun hi ↦ absurd (Finset.mem_univ _) hi)).trans (by simp)
  change |(_ : ℝ) - (_ : ℝ)| ≤ 2 * (k : ℝ)
  rw [show (∑ i : ι, g (Finset.univ.filter fun j : Fin t ↦ x j = i).card) -
      (∑ i : ι, g (Finset.univ.filter fun j : Fin t ↦ x' j = i).card) =
      (g (c (x j₀) + 1) - g (c (x j₀))) - (g (c (x' j₀) + 1) - g (c (x' j₀))) by
    rw [← Finset.sum_sub_distrib]; simp_rw [hdiff_i, Finset.sum_sub_distrib, hsum_single]]
  have hA := min_succ_sq_sub_min_sq_bounds (c (x j₀)) k
  have hB := min_succ_sq_sub_min_sq_bounds (c (x' j₀)) k
  exact abs_le.mpr ⟨by linarith [hA.1, hB.2], by linarith [hA.2, hB.1]⟩

/-- **Non-asymptotic quadratic-potential tail bound (`lem:one_choice_upsilon`)**: for every
nonempty finite bin type `ι` of size `n = Fintype.card ι`, ball count `t ≤ n`, and truncation
threshold `1 ≤ k`,
`(multinomialMeasure t (uniformStdSimplex ι)).real {w | 3 * n < ∑ i, (w i : ℝ) ^ 2} ≤
  exp (-2 * n ^ 2 / (t * (2 * k) ^ 2)) + 2 * n * (t * exp 1 / (k * n)) ^ k`. -/
theorem multinomialMeasure_uniform_real_sum_sq_gt_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {t k : ℕ} (ht : t ≤ Fintype.card ι) (hk : 1 ≤ k) :
    (multinomialMeasure t (uniformStdSimplex ι)).real
        {w : ι → ℕ | 3 * (Fintype.card ι : ℝ) < ∑ i, (w i : ℝ) ^ 2} ≤
      Real.exp (-2 * (Fintype.card ι : ℝ) ^ 2 / ((t : ℝ) * (2 * (k : ℝ)) ^ 2)) +
        2 * (Fintype.card ι : ℝ) *
          ((t : ℝ) * Real.exp 1 / ((k : ℝ) * (Fintype.card ι : ℝ))) ^ k := by
  classical
  let _ : MeasurableSpace ι := ⊤; have : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  let _ := isProbabilityMeasure_multinomialMeasure t (uniformStdSimplex ι)
  let n : ℕ := Fintype.card ι; let μ := multinomialMeasure t (uniformStdSimplex ι)
  let trunc : (ι → ℕ) → ℝ := fun w ↦ ∑ i : ι, min ((w i : ℝ) ^ 2) ((k : ℝ) ^ 2)
  let E : ℝ := ∫ w : ι → ℕ, trunc w ∂μ
  have hE_le : E ≤ 2 * (n : ℝ) :=
    (integral_mono (integrable_multinomialMeasure trunc t _)
      (integrable_multinomialMeasure _ t _) fun _ ↦
        Finset.sum_le_sum fun _ _ ↦ min_le_left _ _).trans
      (integral_sum_sq_multinomialMeasure_uniform_le ht)
  have hsub : {w : ι → ℕ | 3 * (n : ℝ) < ∑ i, (w i : ℝ) ^ 2} ⊆
      {w : ι → ℕ | (n : ℝ) ≤ trunc w - E} ∪ {w : ι → ℕ | ∃ i, k ≤ w i} := by
    intro w hw; rw [Set.mem_ofPred_eq] at hw
    by_cases hmax : ∃ i, k ≤ w i
    · exact Or.inr hmax
    · left; push Not at hmax
      have htrunc_eq : trunc w = ∑ i : ι, (w i : ℝ) ^ 2 := Finset.sum_congr rfl fun i _ ↦
        min_eq_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (hmax i).le) 2)
      rw [Set.mem_ofPred_eq, htrunc_eq]; linarith
  have hunion := (measureReal_mono hsub).trans (measureReal_union_le
    (μ := μ) {w : ι → ℕ | (n : ℝ) ≤ trunc w - E} {w : ι → ℕ | ∃ i, k ≤ w i})
  let P : Measure (Fin t → ι) :=
    Measure.pi fun _ : Fin t ↦ categoricalMeasure (uniformStdSimplex ι)
  let count : (Fin t → ι) → (ι → ℕ) := fun x i ↦ (Finset.univ.filter fun j : Fin t ↦ x j = i).card
  have hmap : P.map count = μ := by
    simpa [P, count, μ, Fintype.card_fin] using
      TauCeti.Probability.map_card_filter_pi_categoricalMeasure (J := Fin t) (uniformStdSimplex ι)
  have hcount_meas : Measurable count := measurable_of_finite count
  have hE_eq : E = ∫ x : Fin t → ι, trunc (count x) ∂P := by
    dsimp [E]; rw [← hmap,
      integral_map hcount_meas.aemeasurable (measurable_of_countable trunc).aestronglyMeasurable]
  have hmcd : μ.real {w : ι → ℕ | (n : ℝ) ≤ trunc w - E} ≤
      Real.exp (-2 * (n : ℝ) ^ 2 / ((t : ℝ) * (2 * (k : ℝ)) ^ 2)) := by
    have hprob_eq : μ.real {w : ι → ℕ | (n : ℝ) ≤ trunc w - E} =
        P.real {x : Fin t → ι | (n : ℝ) ≤ trunc (count x) - ∫ y, trunc (count y) ∂P} := by
      rw [← hE_eq, ← hmap, measureReal_def,
        Measure.map_apply hcount_meas (Set.to_countable _).measurableSet, ← measureReal_def]
      rfl
    rw [hprob_eq]
    simpa [P, trunc, count] using
      (hasBoundedDifferences_truncSumSq_count (ι := ι) t k).measureReal_sub_integral_ge_le
        (fun _ ↦ categoricalMeasure (uniformStdSimplex ι))
        (measurable_of_finite _) (Nat.cast_nonneg n)
  have hmax_tail : μ.real {w : ι → ℕ | ∃ i, k ≤ w i} ≤
      2 * (n : ℝ) * ((t : ℝ) * Real.exp 1 / ((k : ℝ) * (n : ℝ))) ^ k := by
    have htail := poissonMeasure_real_Ici_le_pow (r := (t : ℝ≥0) / Fintype.card ι) hk
    rw [show (((t : ℝ≥0) / Fintype.card ι : ℝ≥0) : ℝ) = (t : ℝ) / (n : ℝ) by simp [n],
      show ((t : ℝ) / (n : ℝ) * Real.exp 1 / (k : ℝ)) ^ k =
        ((t : ℝ) * Real.exp 1 / ((k : ℝ) * (n : ℝ))) ^ k by congr 1; ring] at htail
    exact (multinomialMeasure_uniform_real_exists_le_le (ι := ι) t k).trans
      (mul_le_mul_of_nonneg_left htail (by positivity))
  exact hunion.trans (add_le_add hmcd hmax_tail)

/-- Sample-size-free non-asymptotic quadratic-potential tail bound valid for every `t ≤ |ι|` and
`1 ≤ k`. -/
theorem multinomialMeasure_uniform_real_sum_sq_gt_le_of_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {t k : ℕ} (ht : t ≤ Fintype.card ι) (hk : 1 ≤ k) :
    (multinomialMeasure t (uniformStdSimplex ι)).real
        {w : ι → ℕ | 3 * (Fintype.card ι : ℝ) < ∑ i, (w i : ℝ) ^ 2} ≤
      Real.exp (-(Fintype.card ι : ℝ) / (2 * (k : ℝ) ^ 2)) +
        2 * (Fintype.card ι : ℝ) * (Real.exp 1 / (k : ℝ)) ^ k := by
  refine (multinomialMeasure_uniform_real_sum_sq_mono_balls ht _).trans ?_
  have hfull := multinomialMeasure_uniform_real_sum_sq_gt_le (ι := ι) le_rfl hk
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have h1 : -2 * (Fintype.card ι : ℝ) ^ 2 / ((Fintype.card ι : ℝ) * (2 * (k : ℝ)) ^ 2) =
      -(Fintype.card ι : ℝ) / (2 * (k : ℝ) ^ 2) := by field_simp [hn, hk0]
  have h2 : (Fintype.card ι : ℝ) * Real.exp 1 / ((k : ℝ) * (Fintype.card ι : ℝ)) =
      Real.exp 1 / (k : ℝ) := by field_simp [hn, hk0]
  rwa [h1, h2] at hfull

/-- Super-polynomial decay of the One-Choice quadratic-potential tail (`lem:one_choice_upsilon`):
for every exponent `c : ℝ`, there is a bin threshold `N₀ : ℕ` above which
`(multinomialMeasure t (uniformStdSimplex ι)).real {w | 3 * |ι| < ∑ i, (w i : ℝ) ^ 2} ≤ |ι| ^ (-c)`
uniformly for all `t ≤ |ι|`. -/
theorem exists_oneChoice_quadraticPotential_gt_le_rpow (c : ℝ) :
    ∃ N₀ : ℕ, ∀ {ι : Type*} [Fintype ι] [Nonempty ι], N₀ ≤ Fintype.card ι →
      ∀ t ≤ Fintype.card ι,
        (multinomialMeasure t (uniformStdSimplex ι)).real
            {w : ι → ℕ | 3 * (Fintype.card ι : ℝ) < ∑ i, (w i : ℝ) ^ 2} ≤
          (Fintype.card ι : ℝ) ^ (-c) := by
  let c' : ℝ := max c 0 + 1
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      max 9 (Real.exp (c' + 3)) ≤ Real.log (n : ℝ) ∧ (512 * (1 + c')) ^ 4 ≤ (n : ℝ) :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop _)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N₀, fun {ι} _ _ hn t ht ↦ ?_⟩
  obtain ⟨hlog_ge, hpow_ge⟩ := hN₀ (Fintype.card ι) hn
  let n : ℕ := Fintype.card ι; let L : ℝ := Real.log (n : ℝ)
  have hL9 : 9 ≤ L := (le_max_left _ _).trans hlog_ge
  have hLexp : Real.exp (c' + 3) ≤ L := (le_max_right _ _).trans hlog_ge
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr Fintype.card_pos
  let k : ℕ := Nat.ceil L
  have hk_ge_L : L ≤ (k : ℝ) := Nat.le_ceil L
  have hk_lt : (k : ℝ) < L + 1 := Nat.ceil_lt_add_one (by linarith)
  have hk1 : 1 ≤ k := by exact_mod_cast (show (1 : ℝ) ≤ (k : ℝ) by linarith)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  let y : ℝ := (n : ℝ) ^ (1 / 4 : ℝ); have hy_pos : 0 < y := by positivity
  have hy4 : y ^ 4 = (n : ℝ) := by
    dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hy_ge : 512 * (1 + c') ≤ y := by
    rw [← pow_le_pow_iff_left₀ (by positivity) hy_pos.le (by norm_num : 4 ≠ 0), hy4]; exact hpow_ge
  have hL_le : L ≤ 4 * y := by
    have hlog4 : L = 4 * Real.log y := by dsimp [L]; rw [← hy4, Real.log_pow]; ring
    linarith [Real.log_le_sub_one_of_pos hy_pos]
  have hc'1 : 1 ≤ c' := by simp [c']
  have hnum_le : 2 * (k : ℝ) ^ 2 * (1 + c' * L) ≤ (n : ℝ) := by
    have hk_sq : (k : ℝ) ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ hk_pos.le (by linarith) 2
    have hL3 : L ^ 3 ≤ (4 * y) ^ 3 := pow_le_pow_left₀ (by linarith) hL_le 3
    calc 2 * (k : ℝ) ^ 2 * (1 + c' * L)
        ≤ 2 * (2 * L) ^ 2 * ((1 + c') * L) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hk_sq zero_le_two) (by nlinarith)
            (by positivity) (by positivity)
      _ = 8 * (1 + c') * L ^ 3 := by ring
      _ ≤ 512 * (1 + c') * y ^ 3 := by
          have : 8 * (1 + c') * L ^ 3 ≤ 8 * (1 + c') * (4 * y) ^ 3 := by gcongr
          linarith
      _ ≤ y * y ^ 3 := mul_le_mul_of_nonneg_right hy_ge (by positivity)
      _ = (n : ℝ) := by rw [← pow_succ', hy4]
  have hexp_half : Real.exp (-1 - c' * L) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-c') := by
    rw [Real.rpow_def_of_pos hn_pos, sub_eq_add_neg, Real.exp_add,
      show Real.exp (Real.log (n : ℝ) * -c') = Real.exp (-(c' * L)) by congr 1; dsimp [L]; ring]
    exact mul_le_mul_of_nonneg_right (le_of_lt Real.exp_neg_one_lt_half) (Real.exp_nonneg _)
  have hterm1 : Real.exp (-(n : ℝ) / (2 * (k : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-c') := by
    have hdiv : 1 + c' * L ≤ (n : ℝ) / (2 * (k : ℝ) ^ 2) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    rw [neg_div]; exact (Real.exp_le_exp.mpr (by linarith)).trans hexp_half
  have hterm2 : 2 * (n : ℝ) * (Real.exp 1 / (k : ℝ)) ^ k ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-c') := by
    have hlog_k : c' + 3 ≤ Real.log (k : ℝ) :=
      (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) (hLexp.trans hk_ge_L))
    have h2c : (2 + c') * L ≤ (Real.log (k : ℝ) - 1) * (k : ℝ) :=
      mul_le_mul (by linarith) hk_ge_L (by linarith) (by linarith)
    have hid : Real.exp 1 * (n : ℝ) * (Real.exp 1 / (k : ℝ)) ^ k =
        Real.exp (1 + L + (k : ℝ) * (1 - Real.log (k : ℝ))) := by
      rw [show Real.exp 1 / (k : ℝ) = Real.exp (1 - Real.log (k : ℝ)) by
            rw [Real.exp_sub, Real.exp_log hk_pos],
        ← Real.exp_nat_mul, ← Real.exp_log hn_pos, ← Real.exp_add, ← Real.exp_add]
    have h2e : 2 * (n : ℝ) * (Real.exp 1 / (k : ℝ)) ^ k ≤
        Real.exp 1 * (n : ℝ) * (Real.exp 1 / (k : ℝ)) ^ k :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_of_lt Real.exp_one_gt_two) hn_pos.le) (by positivity)
    calc 2 * (n : ℝ) * (Real.exp 1 / (k : ℝ)) ^ k
        ≤ Real.exp 1 * (n : ℝ) * (Real.exp 1 / (k : ℝ)) ^ k := h2e
      _ = Real.exp (1 + L + (k : ℝ) * (1 - Real.log (k : ℝ))) := hid
      _ ≤ Real.exp (-1 - c' * L) := Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-c') := hexp_half
  have hc_le : c ≤ c' := (le_max_left c 0).trans (by linarith)
  exact (multinomialMeasure_uniform_real_sum_sq_gt_le_of_le (ι := ι) ht hk1).trans
    ((add_le_add hterm1 hterm2).trans (by
      linarith [Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith : -c' ≤ -c)]))

/-- Filter-`atTop` form of
`PaperLib.ProbabilityTheory.exists_oneChoice_quadraticPotential_gt_le_rpow` for `Fin n`
(`lem:one_choice_upsilon`). -/
theorem eventually_oneChoice_quadraticPotential_gt_le_rpow (c : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ [NeZero n], ∀ t ≤ n,
      (multinomialMeasure t (uniformStdSimplex (Fin n))).real
          {w : Fin n → ℕ | 3 * (n : ℝ) < ∑ i, (w i : ℝ) ^ 2} ≤
        (n : ℝ) ^ (-c) := by
  obtain ⟨N₀, hN₀⟩ := exists_oneChoice_quadraticPotential_gt_le_rpow c
  exact Filter.eventually_atTop.mpr ⟨N₀, fun n hn _ t ht ↦ by
    simpa only [Fintype.card_fin] using
      hN₀ (ι := Fin n) (by simpa using hn) t (by simpa only [Fintype.card_fin] using ht)⟩

/-- **Deterministic Cauchy–Schwarz sharpness at `t = 2 * |ι|`**: under
`multinomialMeasure (2 * Fintype.card ι) (uniformStdSimplex ι)`, every configuration in the
support satisfies `4 * |ι| ≤ ∑ i, (w i : ℝ) ^ 2`, so `{w | ∑ i, (w i : ℝ) ^ 2 ≤ 3 * |ι|}` has
measure `0`. -/
theorem multinomialMeasure_uniform_two_mul_sum_sq_le_eq_zero {ι : Type*} [Fintype ι]
    [Nonempty ι] :
    (multinomialMeasure (2 * Fintype.card ι) (uniformStdSimplex ι)).real
        {w : ι → ℕ | ∑ i, (w i : ℝ) ^ 2 ≤ 3 * (Fintype.card ι : ℝ)} = 0 := by
  classical
  let _ := isProbabilityMeasure_multinomialMeasure (2 * Fintype.card ι) (uniformStdSimplex ι)
  let n : ℕ := Fintype.card ι; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hsupp : (multinomialMeasure (2 * n) (uniformStdSimplex ι))
      {w : ι → ℕ | ∑ i, w i = 2 * n}ᶜ = 0 :=
    (prob_compl_eq_zero_iff (Set.to_countable _).measurableSet).mpr
      (multinomialMeasure_sum_eq (2 * n) (uniformStdSimplex ι))
  have hsub : {w : ι → ℕ | ∑ i, (w i : ℝ) ^ 2 ≤ 3 * (n : ℝ)} ⊆
      {w : ι → ℕ | ∑ i, w i = 2 * n}ᶜ := by
    intro w hw hsum; rw [Set.mem_ofPred_eq] at hw hsum
    have hcs := sq_sum_le_card_mul_oneChoiceQuadraticPotential w
    rw [oneChoiceQuadraticPotential_def, ← Nat.cast_sum, hsum] at hcs
    have hmul : (n : ℝ) * (4 * (n : ℝ)) ≤ (n : ℝ) * ∑ i, (w i : ℝ) ^ 2 := by
      push_cast at hcs; linarith
    linarith [le_of_mul_le_mul_left hmul hn_pos]
  rw [measureReal_def, measure_mono_null hsub hsupp, ENNReal.toReal_zero]

end QuadraticConcentration

/-! ### 3. High-Probability `(c + θ √c) log n` Max-Load Lower Bound (`lem:one_choice_cnlogn`) -/

section MaxLoadLowerBound

/-- Increasing the Poisson rate increases every upper-tail probability `Po(r).real (Set.Ici k)`. -/
theorem poissonMeasure_real_Ici_mono_rate {r s : ℝ≥0} (hrs : r ≤ s) (k : ℕ) :
    Po(r).real (Set.Ici k) ≤ Po(s).real (Set.Ici k) := by
  rcases k with _ | m
  · have huniv : Set.Ici (0 : ℕ) = Set.univ := by ext j; simp
    rw [huniv, probReal_univ, probReal_univ]
  · have hcompl : Set.Ici (m + 1) = (Set.Iic m)ᶜ := by
      ext j; simp only [Set.mem_Ici, Set.mem_compl_iff, Set.mem_Iic]; omega
    rw [hcompl, probReal_compl_eq_one_sub measurableSet_Iic,
      probReal_compl_eq_one_sub measurableSet_Iic]
    have hcdf : ∀ t : ℝ≥0, Po(t).real (Set.Iic m) = cdf Po(ℝ, t) (m : ℝ) := fun t ↦ by
      rw [cdf_map_cast_poissonMeasure t (Nat.cast_nonneg m), Nat.floor_natCast,
        poissonMeasure_real_Iic]
    rw [hcdf r, hcdf s]; linarith [cdf_map_cast_poissonMeasure_le hrs (m : ℝ)]

/-- Sample-size monotonicity for the One-Choice maximum load tail `{w | ∃ i, a ≤ (w i : ℝ)}`. -/
theorem multinomialMeasure_uniform_real_maxLoad_mono_balls {ι : Type*} [Fintype ι] [Nonempty ι]
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (a : ℝ) :
    (multinomialMeasure t₁ (uniformStdSimplex ι)).real {w : ι → ℕ | ∃ i, a ≤ (w i : ℝ)} ≤
      (multinomialMeasure t₂ (uniformStdSimplex ι)).real {w : ι → ℕ | ∃ i, a ≤ (w i : ℝ)} := by
  refine multinomialMeasure_real_le_of_le_of_monotone (uniformStdSimplex ι) ?_ ht
  rintro x y hxy ⟨i, hi⟩; exact ⟨i, hi.trans (Nat.cast_le.mpr (hxy i))⟩

/-- **Non-asymptotic `⌈√r⌉`-block Poisson upper-tail lower bound**: for any rate `r ≥ 1` and
integer threshold `k ≥ r`, summing `⌈√r⌉` consecutive Poisson point masses `{k}, …, {k + ⌈√r⌉ - 1}`
cancels the Stirling `√k` denominator and yields
`exp (-((k + √r - r) ^ 2 / r)) / (exp 1 * √((k + √r) / r)) ≤ Po(r).real (Set.Ici k)`. -/
theorem poissonMeasure_real_Ici_ge_of_le {r : ℝ≥0} (hr : 1 ≤ (r : ℝ)) {k : ℕ}
    (hk : (r : ℝ) ≤ (k : ℝ)) :
    Real.exp (-(((k : ℝ) + Real.sqrt (r : ℝ) - (r : ℝ)) ^ 2 / (r : ℝ))) /
        (Real.exp 1 * Real.sqrt (((k : ℝ) + Real.sqrt (r : ℝ)) / (r : ℝ))) ≤
      Po(r).real (Set.Ici k) := by
  let K : ℕ := Nat.ceil (Real.sqrt (r : ℝ)); have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hK_ge : Real.sqrt (r : ℝ) ≤ (K : ℝ) := Nat.le_ceil _
  let M : ℝ := (k : ℝ) + Real.sqrt (r : ℝ); have hM_pos : 0 < M := by positivity
  have hsub : (⋃ j ∈ Finset.range K, ({k + j} : Set ℕ)) ⊆ Set.Ici k := by
    intro x hx; simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_singleton_iff] at hx
    rcases hx with ⟨j, _, rfl⟩; exact Nat.le_add_right k j
  have hdisj : (↑(Finset.range K) : Set ℕ).PairwiseDisjoint (fun j : ℕ ↦ ({k + j} : Set ℕ)) :=
    fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr (by omega)
  have hsum_eq : Po(r).real (⋃ j ∈ Finset.range K, ({k + j} : Set ℕ)) =
      ∑ j ∈ Finset.range K, Po(r).real {k + j} :=
    measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _)
  have hterm : ∀ j ∈ Finset.range K,
      Real.exp (-((M - (r : ℝ)) ^ 2 / (r : ℝ))) / (Real.exp 1 * Real.sqrt M) ≤
        Po(r).real {k + j} := by
    intro j hj
    have hj_lt : (j : ℝ) < Real.sqrt (r : ℝ) := Nat.lt_ceil.mp (Finset.mem_range.mp hj)
    have hm1 : 1 ≤ k + j := by
      exact_mod_cast (show (1 : ℝ) ≤ ((k + j : ℕ) : ℝ) by push_cast; linarith)
    have hm_ge_r : (r : ℝ) ≤ ((k + j : ℕ) : ℝ) := by push_cast; linarith
    have hm_lt_M : ((k + j : ℕ) : ℝ) < M := by dsimp [M]; push_cast; linarith
    let d : ℝ := ((k + j : ℕ) : ℝ) - (r : ℝ)
    have hdiv_le_exp : ((k + j : ℕ) : ℝ) / (r : ℝ) ≤ Real.exp (d / (r : ℝ)) := by
      have hid : ((k + j : ℕ) : ℝ) / (r : ℝ) = d / (r : ℝ) + 1 := by
        dsimp [d]; field_simp [hr_pos.ne']; ring
      exact hid ▸ Real.add_one_le_exp (d / (r : ℝ))
    have hinv_ge : Real.exp (-(d / (r : ℝ))) ≤ (r : ℝ) / ((k + j : ℕ) : ℝ) := by
      rw [Real.exp_neg]; exact (inv_anti₀ (by positivity) hdiv_le_exp).trans_eq (inv_div _ _)
    have hpow_ge : Real.exp (-((k + j : ℕ) : ℝ) * (d / (r : ℝ))) ≤
        ((r : ℝ) / ((k + j : ℕ) : ℝ)) ^ (k + j) := by
      have h := pow_le_pow_left₀ (Real.exp_nonneg _) hinv_ge (k + j)
      rw [← Real.exp_nat_mul] at h; convert h using 2; ring
    have hexp_prod : Real.exp (-((M - (r : ℝ)) ^ 2 / (r : ℝ))) ≤
        Real.exp (-(r : ℝ)) * ((r : ℝ) * Real.exp 1 / ((k + j : ℕ) : ℝ)) ^ (k + j) := by
      have hid1 : Real.exp (-(r : ℝ)) * ((r : ℝ) * Real.exp 1 / ((k + j : ℕ) : ℝ)) ^ (k + j) =
          Real.exp d * ((r : ℝ) / ((k + j : ℕ) : ℝ)) ^ (k + j) := by
        rw [mul_comm (r : ℝ) (Real.exp 1), mul_div_assoc, mul_pow, ← Real.exp_nat_mul, mul_one,
          ← mul_assoc, ← Real.exp_add]; congr 2; dsimp [d]; push_cast; ring
      have hid2 : d + -((k + j : ℕ) : ℝ) * (d / (r : ℝ)) = -(d ^ 2 / (r : ℝ)) := by
        dsimp [d]; push_cast; field_simp [hr_pos.ne']; ring
      have hd_sq : d ^ 2 / (r : ℝ) ≤ (M - (r : ℝ)) ^ 2 / (r : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hm_ge_r) (by linarith) 2)
          hr_pos.le
      calc Real.exp (-((M - (r : ℝ)) ^ 2 / (r : ℝ)))
          ≤ Real.exp (-(d ^ 2 / (r : ℝ))) := Real.exp_le_exp.mpr (neg_le_neg hd_sq)
        _ = Real.exp d * Real.exp (-((k + j : ℕ) : ℝ) * (d / (r : ℝ))) := by
            rw [← Real.exp_add, hid2]
        _ ≤ Real.exp d * ((r : ℝ) / ((k + j : ℕ) : ℝ)) ^ (k + j) :=
            mul_le_mul_of_nonneg_left hpow_ge (Real.exp_nonneg _)
        _ = _ := hid1.symm
    have hfrac : Real.exp (-((M - (r : ℝ)) ^ 2 / (r : ℝ))) / (Real.exp 1 * Real.sqrt M) ≤
        Real.exp (-(r : ℝ)) / (Real.exp 1 * Real.sqrt ((k + j : ℕ) : ℝ)) *
          ((r : ℝ) * Real.exp 1 / ((k + j : ℕ) : ℝ)) ^ (k + j) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div₀ (by positivity) hexp_prod (by positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm_lt_M.le) (Real.exp_nonneg _))
    exact hfrac.trans (poissonMeasure_real_singleton_ge (r := r) hm1)
  have hsum_ge : (K : ℝ) * (Real.exp (-((M - (r : ℝ)) ^ 2 / (r : ℝ))) /
      (Real.exp 1 * Real.sqrt M)) ≤ Po(r).real (Set.Ici k) := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      (Finset.sum_le_sum hterm).trans (hsum_eq.symm.trans_le (measureReal_mono hsub))
  have hid_lhs :
      Real.exp (-((M - (r : ℝ)) ^ 2 / (r : ℝ))) / (Real.exp 1 * Real.sqrt (M / (r : ℝ))) =
        Real.sqrt (r : ℝ) *
          (Real.exp (-((M - (r : ℝ)) ^ 2 / (r : ℝ))) / (Real.exp 1 * Real.sqrt M)) := by
    rw [Real.sqrt_div hM_pos.le]
    field_simp [(Real.sqrt_pos.mpr hr_pos).ne', (Real.sqrt_pos.mpr hM_pos).ne']
  rw [hid_lhs]; exact (mul_le_mul_of_nonneg_right hK_ge (by positivity)).trans hsum_ge

/-- Non-asymptotic uniform-in-`c` Poisson tail lower bound at threshold
`⌈(c + θ * √c) * log n⌉₊` for all `c ≥ 1 / log n` (`1 ≤ log n`, `0 < θ`). -/
theorem poissonMeasure_real_Ici_ge_oneChoice {n : ℕ} (hn : 1 ≤ Real.log (n : ℝ)) {c θ : ℝ}
    (hc : 1 / Real.log (n : ℝ) ≤ c) (hθ : 0 < θ) :
    Real.exp (-((θ * Real.sqrt (Real.log (n : ℝ)) + 2) ^ 2)) /
        (Real.exp 1 * Real.sqrt (θ * Real.sqrt (Real.log (n : ℝ)) + 3)) ≤
      Po(⟨c * Real.log (n : ℝ), mul_nonneg (le_trans (by positivity) hc) (by linarith)⟩).real
        (Set.Ici (Nat.ceil ((c + θ * Real.sqrt c) * Real.log (n : ℝ)))) := by
  let L : ℝ := Real.log (n : ℝ); have hL_pos : 0 < L := by linarith
  have hc_pos : 0 < c := lt_of_lt_of_le (one_div_pos.mpr hL_pos) hc
  let r : ℝ≥0 := ⟨c * L, mul_nonneg hc_pos.le hL_pos.le⟩
  have hr_val : (r : ℝ) = c * L := rfl
  have hr1 : 1 ≤ (r : ℝ) := by
    rw [hr_val]; calc (1 : ℝ) = (1 / L) * L := by field_simp [hL_pos.ne']
      _ ≤ c * L := mul_le_mul_of_nonneg_right hc hL_pos.le
  let k : ℕ := Nat.ceil ((c + θ * Real.sqrt c) * L)
  have hk_ge_r : (r : ℝ) ≤ (k : ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    have h0 : 0 ≤ θ * Real.sqrt c * L :=
      mul_nonneg (mul_nonneg hθ.le (Real.sqrt_nonneg c)) hL_pos.le
    rw [hr_val]; linarith
  have hk_lt : (k : ℝ) < (c + θ * Real.sqrt c) * L + 1 := Nat.ceil_lt_add_one (by positivity)
  have hsqrt_eq : Real.sqrt c * L = Real.sqrt (r : ℝ) * Real.sqrt L := by
    rw [hr_val, Real.sqrt_mul hc_pos.le, mul_assoc, Real.mul_self_sqrt hL_pos.le]
  have hsqrt_r : 1 ≤ Real.sqrt (r : ℝ) := Real.one_le_sqrt.mpr hr1
  have hdiff_le : (k : ℝ) + Real.sqrt (r : ℝ) - (r : ℝ) ≤
      Real.sqrt (r : ℝ) * (θ * Real.sqrt L + 2) := by
    have hstep : (k : ℝ) + Real.sqrt (r : ℝ) - (r : ℝ) ≤
        θ * (Real.sqrt c * L) + 1 + Real.sqrt (r : ℝ) := by rw [hr_val]; linarith
    rw [hsqrt_eq] at hstep; nlinarith
  have hnum_le : ((k : ℝ) + Real.sqrt (r : ℝ) - (r : ℝ)) ^ 2 / (r : ℝ) ≤
      (θ * Real.sqrt L + 2) ^ 2 := by
    have hsq := pow_le_pow_left₀
      (by linarith : 0 ≤ (k : ℝ) + Real.sqrt (r : ℝ) - (r : ℝ)) hdiff_le 2
    rw [mul_pow, Real.sq_sqrt (by linarith)] at hsq
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hratio_le : ((k : ℝ) + Real.sqrt (r : ℝ)) / (r : ℝ) ≤ θ * Real.sqrt L + 3 := by
    have hid : ((k : ℝ) + Real.sqrt (r : ℝ)) / (r : ℝ) =
        1 + ((k : ℝ) + Real.sqrt (r : ℝ) - (r : ℝ)) / (r : ℝ) := by
      field_simp [show (r : ℝ) ≠ 0 by linarith]; ring
    have hr_sqrt : Real.sqrt (r : ℝ) ≤ (r : ℝ) := by
      have hsq := le_mul_of_one_le_left (Real.sqrt_nonneg (r : ℝ)) hsqrt_r
      rwa [Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ (r : ℝ))] at hsq
    have hdiv_le : ((k : ℝ) + Real.sqrt (r : ℝ) - (r : ℝ)) / (r : ℝ) ≤ θ * Real.sqrt L + 2 := by
      refine (div_le_iff₀ (by linarith)).mpr (hdiff_le.trans ?_)
      rw [mul_comm (θ * Real.sqrt L + 2) (r : ℝ)]
      exact mul_le_mul_of_nonneg_right hr_sqrt (by positivity)
    linarith
  have hfrac := div_le_div₀ (Real.exp_nonneg _)
    (Real.exp_le_exp.mpr (neg_le_neg hnum_le)) (by positivity)
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hratio_le) (Real.exp_nonneg 1))
  exact hfrac.trans (poissonMeasure_real_Ici_ge_of_le hr1 hk_ge_r)

/-- **Uniform-in-`c` One-Choice max-load lower bound (`lem:one_choice_cnlogn`)**: for any
`θ ∈ (0, 1 / 2]`, there exists `N₀ : ℕ` such that for every nonempty finite bin type `ι` of
size `n = Fintype.card ι ≥ N₀`, every `c ≥ 1 / log n`, and every `m ≥ c * n * log n`,
`1 - n ^ (-2 : ℤ) ≤ P {w | ∃ i, (c + θ * √c) * log n ≤ w i}`. -/
theorem exists_oneChoice_maxLoad_ge {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2) :
    ∃ N₀ : ℕ, ∀ {ι : Type*} [Fintype ι] [Nonempty ι], N₀ ≤ Fintype.card ι →
      ∀ {c : ℝ}, 1 / Real.log (Fintype.card ι : ℝ) ≤ c →
      ∀ {m : ℕ}, c * (Fintype.card ι : ℝ) * Real.log (Fintype.card ι : ℝ) ≤ (m : ℝ) →
        1 - (Fintype.card ι : ℝ) ^ (-2 : ℤ) ≤
          (multinomialMeasure m (uniformStdSimplex ι)).real
            {w : ι → ℕ |
              ∃ i, (c + θ * Real.sqrt c) * Real.log (Fintype.card ι : ℝ) ≤ (w i : ℝ)} := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (9216 : ℝ))
  refine ⟨N₀, fun {ι} _ _ hn {c} hc {m} hm ↦ ?_⟩
  let n : ℕ := Fintype.card ι; let L : ℝ := Real.log (n : ℝ)
  have hL : 9216 ≤ L := hN₀ n hn; have hL1 : 1 ≤ L := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hc_pos : 0 < c := lt_of_lt_of_le (one_div_pos.mpr (by linarith)) hc
  have hn343 : (343 : ℝ) ≤ (n : ℝ) := by
    by_contra hlt; push Not at hlt
    linarith [(Real.log_le_sub_one_of_pos hn_pos).trans (by linarith : (n : ℝ) - 1 ≤ 342)]
  let r₀ : ℝ≥0 := ⟨c * L, mul_nonneg hc_pos.le (by linarith)⟩
  let k : ℕ := Nat.ceil ((c + θ * Real.sqrt c) * L)
  have hr₀_le : r₀ ≤ (m : ℝ≥0) / n := by
    change (c * L : ℝ) ≤ (m : ℝ) / (n : ℝ); rw [le_div_iff₀ hn_pos]; linarith
  have hsqrtL_ge : 96 ≤ Real.sqrt L := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hsqrtL_le : Real.sqrt L ≤ L := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hden_le : Real.exp 1 * Real.sqrt (θ * Real.sqrt L + 3) ≤ Real.exp (L / 24) := by
    have h2 : Real.sqrt (θ * Real.sqrt L + 3) ≤ L + 3 :=
      (Real.sqrt_le_sqrt (by nlinarith)).trans (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
    have h3 : Real.exp 1 * Real.sqrt (θ * Real.sqrt L + 3) ≤ 4 * L := by
      nlinarith [le_of_lt Real.exp_one_lt_three, Real.sqrt_nonneg (θ * Real.sqrt L + 3)]
    have h5 : (1 + L / 48) ^ 2 ≤ Real.exp (L / 24) := by
      have hpow := pow_le_pow_left₀ (by linarith)
        (by linarith [Real.add_one_le_exp (L / 48)] : 1 + L / 48 ≤ Real.exp (L / 48)) 2
      rw [← Real.exp_nat_mul] at hpow; exact hpow.trans_eq (by congr 1; ring)
    exact h3.trans ((by nlinarith : 4 * L ≤ (1 + L / 48) ^ 2).trans h5)
  have hnum_le : (θ * Real.sqrt L + 2) ^ 2 + L / 24 ≤ L / 3 := by
    have hs1 : (θ * Real.sqrt L + 2) ^ 2 ≤ ((1 / 2 : ℝ) * Real.sqrt L + 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith [Real.sqrt_nonneg L]) 2
    have hs2 : ((1 / 2 : ℝ) * Real.sqrt L + 2) ^ 2 = L / 4 + 2 * Real.sqrt L + 4 := by
      rw [add_pow_two, mul_pow, Real.sq_sqrt (by linarith)]; ring
    nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ L)]
  have hpoiss_lb : (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ Po((m : ℝ≥0) / n).real (Set.Ici k) := by
    have hrpow : (n : ℝ) ^ (-(1 / 3 : ℝ)) = Real.exp (-(L / 3)) := by
      rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
    have hfrac : Real.exp (-(L / 3)) ≤
        Real.exp (-((θ * Real.sqrt L + 2) ^ 2)) / (Real.exp 1 * Real.sqrt (θ * Real.sqrt L + 3)) :=
      calc Real.exp (-(L / 3)) ≤ Real.exp (-((θ * Real.sqrt L + 2) ^ 2) - L / 24) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (-((θ * Real.sqrt L + 2) ^ 2)) / Real.exp (L / 24) := Real.exp_sub _ _
        _ ≤ _ := div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) hden_le
    exact hrpow ▸ hfrac.trans ((poissonMeasure_real_Ici_ge_oneChoice hL1 hc hθ0).trans
      (poissonMeasure_real_Ici_mono_rate hr₀_le k))
  have hmul_lb : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) * Po((m : ℝ≥0) / n).real (Set.Ici k) := by
    have h1 : (n : ℝ) ^ ((1 : ℝ) + -(1 / 3 : ℝ)) = (n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
      rw [Real.rpow_add hn_pos, Real.rpow_one]
    rw [show (2 / 3 : ℝ) = 1 + -(1 / 3 : ℝ) by norm_num, h1]
    exact mul_le_mul_of_nonneg_left hpoiss_lb hn_pos.le
  let x : ℝ := (n : ℝ) ^ (1 / 3 : ℝ); have hx_pos : 0 < x := by positivity
  have hx3 : x ^ 3 = (n : ℝ) := by
    dsimp [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hx2 : x ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by
    dsimp [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hx7 : 7 ≤ x := by
    rw [← pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 7) hx_pos.le (by norm_num : 3 ≠ 0), hx3]
    linarith
  have hlogx : 2 * L + 1 ≤ x ^ 2 := by
    have hL3 : L = 3 * Real.log x := by dsimp [L]; rw [← hx3, Real.log_pow]; ring
    nlinarith [Real.log_le_sub_one_of_pos hx_pos]
  have hexp_ub :
      2 * Real.exp (-(n : ℝ) * Po((m : ℝ≥0) / n).real (Set.Ici k)) ≤ (n : ℝ) ^ (-2 : ℤ) := by
    have hrpow_neg2 : (n : ℝ) ^ (-2 : ℤ) = Real.exp (-2 * L) := by
      rw [← Real.rpow_intCast (n : ℝ) (-2), Real.rpow_def_of_pos hn_pos]; push_cast; dsimp [L]
      ring_nf
    calc 2 * Real.exp (-(n : ℝ) * Po((m : ℝ≥0) / n).real (Set.Ici k))
        ≤ Real.exp 1 * Real.exp (-((n : ℝ) ^ (2 / 3 : ℝ))) :=
          mul_le_mul (le_of_lt Real.exp_one_gt_two) (Real.exp_le_exp.mpr (by linarith))
            (Real.exp_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (1 - x ^ 2) := by rw [← Real.exp_add, hx2, sub_eq_add_neg]
      _ ≤ Real.exp (-2 * L) := Real.exp_le_exp.mpr (by linarith)
      _ = (n : ℝ) ^ (-2 : ℤ) := hrpow_neg2.symm
  have hcomp_lt := (multinomialMeasure_uniform_real_forall_lt_le_exp (ι := ι) m k).trans hexp_ub
  let _ := isProbabilityMeasure_multinomialMeasure m (uniformStdSimplex ι)
  let E : Set (ι → ℕ) := {w | ∃ i, (c + θ * Real.sqrt c) * L ≤ (w i : ℝ)}
  have hcompl : Eᶜ = {w : ι → ℕ | ∀ i, w i < k} := by
    ext w; simp only [Set.mem_compl_iff, E, Set.mem_ofPred_eq, not_exists, not_le, k]
    exact forall_congr' fun i ↦ by rw [← not_le, ← not_le, not_iff_not]; exact Nat.ceil_le.symm
  have hE_compl := probReal_compl_eq_one_sub (μ := multinomialMeasure m (uniformStdSimplex ι))
    (Set.to_countable E).measurableSet
  rw [hcompl] at hE_compl; linarith

/-- Filter-`atTop` form of `PaperLib.ProbabilityTheory.exists_oneChoice_maxLoad_ge` on `Fin n`
(`lem:one_choice_cnlogn`). -/
theorem oneChoice_maxLoad_ge_eventually {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ [NeZero n], ∀ {c : ℝ}, 1 / Real.log (n : ℝ) ≤ c →
      ∀ {m : ℕ}, c * (n : ℝ) * Real.log (n : ℝ) ≤ (m : ℝ) →
        1 - (n : ℝ) ^ (-2 : ℤ) ≤
          (multinomialMeasure m (uniformStdSimplex (Fin n))).real
            {w : Fin n → ℕ | ∃ i, (c + θ * Real.sqrt c) * Real.log (n : ℝ) ≤ (w i : ℝ)} := by
  obtain ⟨N₀, hN₀⟩ := exists_oneChoice_maxLoad_ge hθ0 hθ1
  exact Filter.eventually_atTop.mpr ⟨N₀, fun n hn _ c hc m hm ↦ by
    simpa only [Fintype.card_fin] using hN₀ (ι := Fin n) (by simpa using hn)
      (by simpa only [Fintype.card_fin] using hc) (by simpa only [Fintype.card_fin] using hm)⟩

end MaxLoadLowerBound

/-! ### 4. Concrete `[Nontrivial]` Witness on `Fin 2` -/

section Witness

/-- **Concrete `[Nontrivial]` witness on `Fin 2`** (`m = 2` balls, `2` bins):
`oneChoiceQuadraticPotential` separates `![1, 1]` (`2`) from `![2, 0]` (`4`), has expectation
`3`, and satisfies `P(3 < pot) = 1 / 2` and `P(6 < pot) = 0`. -/
private theorem oneChoiceQuadraticPotential_fin_two_witness :
    let μ := multinomialMeasure 2 (uniformStdSimplex (Fin 2))
    oneChoiceQuadraticPotential (![1, 1] : Fin 2 → ℕ) = 2 ∧
      oneChoiceQuadraticPotential (![2, 0] : Fin 2 → ℕ) = 4 ∧
      (∫ w : Fin 2 → ℕ, oneChoiceQuadraticPotential w ∂μ) = 3 ∧
      μ.real {w : Fin 2 → ℕ | 3 < oneChoiceQuadraticPotential w} = 1 / 2 ∧
      μ.real {w : Fin 2 → ℕ | 6 < oneChoiceQuadraticPotential w} = 0 := by
  intro μ
  let _ := isProbabilityMeasure_multinomialMeasure 2 (uniformStdSimplex (Fin 2))
  have h11 : oneChoiceQuadraticPotential (![1, 1] : Fin 2 → ℕ) = 2 := by
    simp [oneChoiceQuadraticPotential_def, Fin.sum_univ_two]; norm_num
  have h20 : oneChoiceQuadraticPotential (![2, 0] : Fin 2 → ℕ) = 4 := by
    simp [oneChoiceQuadraticPotential_def, Fin.sum_univ_two]; norm_num
  have hexp : (∫ w : Fin 2 → ℕ, oneChoiceQuadraticPotential w ∂μ) = 3 := by
    rw [integral_oneChoiceQuadraticPotential_uniform (ι := Fin 2) 2, Fintype.card_fin]; norm_num
  have hsupp : μ {w : Fin 2 → ℕ | ∑ i, w i = 2}ᶜ = 0 :=
    (prob_compl_eq_zero_iff (Set.to_countable _).measurableSet).mpr
      (multinomialMeasure_sum_eq 2 (uniformStdSimplex (Fin 2)))
  let w20 : Fin 2 → ℕ := ![2, 0]; let w02 : Fin 2 → ℕ := ![0, 2]
  have hne : w20 ≠ w02 := fun h ↦ absurd (congrFun h 0) (by decide)
  have htail : μ.real {w : Fin 2 → ℕ | 3 < oneChoiceQuadraticPotential w} = 1 / 2 := by
    let E : Set (Fin 2 → ℕ) := {w | 3 < oneChoiceQuadraticPotential w}
    have hsub_pair : ({w20} ∪ {w02} : Set (Fin 2 → ℕ)) ⊆ E := by
      rintro w (rfl | rfl) <;>
        · simp [E, oneChoiceQuadraticPotential_def, w20, w02, Fin.sum_univ_two]; norm_num
    have hdiff_zero : μ (E \ ({w20} ∪ {w02})) = 0 := by
      refine measure_mono_null (fun w hw ↦ ?_) hsupp
      intro hsum; rw [Set.mem_ofPred_eq, Fin.sum_univ_two] at hsum
      have hgt : 3 < (w 0 : ℝ) ^ 2 + (w 1 : ℝ) ^ 2 := by
        simpa [E, oneChoiceQuadraticPotential_def, Fin.sum_univ_two] using hw.1
      have hnot11 : ¬ (w 0 = 1 ∧ w 1 = 1) := by
        rintro ⟨h0, h1⟩; rw [h0, h1] at hgt; norm_num at hgt
      apply hw.2
      rcases (by omega : (w 0 = 2 ∧ w 1 = 0) ∨ (w 0 = 0 ∧ w 1 = 2)) with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · left; ext i; fin_cases i <;> simp [w20, h0, h1]
      · right; ext i; fin_cases i <;> simp [w02, h0, h1]
    have hmeas_E : μ E = μ ({w20} ∪ {w02}) := by
      rw [← Set.union_sdiff_cancel hsub_pair,
        measure_union disjoint_sdiff_self_right (Set.to_countable _).measurableSet,
        hdiff_zero, add_zero]
    rw [measureReal_def, hmeas_E, measure_union (Set.disjoint_singleton.mpr hne)
      (measurableSet_singleton _), ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ← measureReal_def, ← measureReal_def, multinomialMeasure_real_singleton,
      multinomialMeasure_real_singleton,
      ite_eq_left (by simp [w20, Fin.sum_univ_two] : ∑ i : Fin 2, w20 i = 2),
      ite_eq_left (by simp [w02, Fin.sum_univ_two] : ∑ i : Fin 2, w02 i = 2)]
    simp [w20, w02, Fin.prod_univ_two, uniformStdSimplex_weights]; norm_num
  have hzero : μ.real {w : Fin 2 → ℕ | 6 < oneChoiceQuadraticPotential w} = 0 := by
    rw [measureReal_def, measure_mono_null (fun w hw ↦ ?_) hsupp, ENNReal.toReal_zero]
    intro hsum; rw [Set.mem_ofPred_eq, Fin.sum_univ_two] at hsum
    have hgt : 6 < (w 0 : ℝ) ^ 2 + (w 1 : ℝ) ^ 2 := by
      simpa [oneChoiceQuadraticPotential_def, Fin.sum_univ_two] using hw
    have h01 : (w 0 : ℝ) + (w 1 : ℝ) = 2 := by exact_mod_cast hsum
    nlinarith [Nat.cast_nonneg (α := ℝ) (w 0), Nat.cast_nonneg (α := ℝ) (w 1)]
  exact ⟨h11, h20, hexp, htail, hzero⟩

end Witness

end PaperLib.ProbabilityTheory

end
