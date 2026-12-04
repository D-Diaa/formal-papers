module

import PaperLib.Statistics.Nonparametric.DvoretzkyKieferWolfowitz
public import PaperLib.Probability.EmpiricalProcess.ThresholdChaining
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Dvoretzky--Kiefer--Wolfowitz--Massart Empirical CDF Inequality

Finite-sample uniform deviation bounds for the empirical cumulative distribution function over
$\mathbb{R}$, combining unconditional dimension-free empirical-process concentration, the exact
$n = 1$ base case, sharpness and non-i.i.d. counterexamples, and the sharp
Dvoretzky--Kiefer--Wolfowitz--Massart inequality under strictly standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `ProbabilityTheory.empiricalSupDiscrepancy_real_Iic_eq_rat`,
  `ProbabilityTheory.measurable_empiricalSupDiscrepancy_real_Iic`,
  `ProbabilityTheory.empiricalSupDiscrepancy_real_Iic_const_sample`: countable rational threshold
  reduction, Borel measurability, and exact constant-sample formula on $\mathbb{R}^\kappa$.
- `ProbabilityTheory.measureReal_pi_empiricalSupDiscrepancy_real_Iic_ge_le`,
  `ProbabilityTheory.measureReal_empiricalSupDiscrepancy_real_Iic_ge_le`: unconditional
  finite-sample tail bounds $\exp(-2 |\kappa| (\varepsilon - 48 / \sqrt{|\kappa|})^2)$ for
  $\varepsilon \ge 48 / \sqrt{|\kappa|}$ via binary-chain Dudley chaining and McDiarmid's
  inequality.
- `ProbabilityTheory.measureReal_empiricalSupDiscrepancy_real_Iic_gt_le_one`: unconditional $n = 1$
  base-case bound $\mathbb{P}(D_1 > \varepsilon) \le 2 e^{-2 \varepsilon^2}$ for arbitrary Borel
  probability measures on $\mathbb{R}$ and $\varepsilon \ge 0$.
- `ProbabilityTheory.exists_dkw_sharpness_and_non_iid_witness`: sharpness witness on
  $\mathrm{Unif}(0, 1)$ at $n = 1, \varepsilon = 1/2$ refuting exponent constants $c > 4 \log 2$,
  together with a non-i.i.d. counterexample on `Fin 4` at $\varepsilon = 1/3$ violating the
  DKW--Massart bound when independence is dropped.
- `ProbabilityTheory.empiricalSupDiscrepancy_real_Iic_dkw_massart`,
  `ProbabilityTheory.empiricalSupDiscrepancy_real_Iic_dkw_massart_le`,
  `ProbabilityTheory.empiricalSupDiscrepancy_real_Iic_dkw_massart_pi`: tight
  Dvoretzky--Kiefer--Wolfowitz--Massart inequality
  $\mathbb{P}(D_\kappa > \varepsilon) \le 2 e^{-2 |\kappa| \varepsilon^2}$, non-strict exceedance
  $\{ \varepsilon \le D_\kappa \}$, and product-measure $P^{\otimes \kappa}$ formulations deduced
  under standard Lean axioms from `PaperLib.Statistics.Nonparametric.DvoretzkyKieferWolfowitz`.
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Rational Threshold Reduction, Measurability, and Constant-Sample Formula -/

section RationalReduction

private noncomputable def ratSeqAbove (y : ℝ) :
    ∀ n : ℕ, {q : ℚ // y < (q : ℝ) ∧ (q : ℝ) < y + 1 / ((n : ℝ) + 1)}
  | 0 =>
    let h := exists_rat_btwn (lt_add_one y)
    ⟨h.choose, h.choose_spec.1, by linarith [h.choose_spec.2]⟩
  | n + 1 =>
    let prev := ratSeqAbove y n
    let h := exists_rat_btwn (lt_min prev.2.1 (lt_add_of_pos_right y (by positivity :
      (0 : ℝ) < 1 / (((n + 1 : ℕ) : ℝ) + 1))))
    ⟨h.choose, h.choose_spec.1, lt_of_lt_of_le h.choose_spec.2 (min_le_right _ _)⟩

private lemma ratSeqAbove_strictAnti (y : ℝ) :
    StrictAnti (fun n ↦ (ratSeqAbove y n : ℚ)) :=
  strictAnti_nat_of_succ_lt fun n ↦ by
    have hlt := (exists_rat_btwn (lt_min (ratSeqAbove y n).2.1
      (lt_add_of_pos_right y (by positivity :
        (0 : ℝ) < 1 / (((n + 1 : ℕ) : ℝ) + 1))))).choose_spec.2
    exact Rat.cast_lt.mp (lt_of_lt_of_le hlt (min_le_left _ _))

private lemma ratSeqAbove_lt_add (y : ℝ) (n : ℕ) :
    ((ratSeqAbove y n : ℚ) : ℝ) < y + 1 / ((n : ℝ) + 1) :=
  (ratSeqAbove y n).2.2

private lemma abs_empiricalExpectation_sub_Iic_le_one {κ : Type*} [Fintype κ]
    (P : Measure ℝ) [IsProbabilityMeasure P] (x : κ → ℝ) (y : ℝ) :
    |empiricalExpectation x ((Set.Iic y).indicator (1 : ℝ → ℝ)) -
      ∫ a, (Set.Iic y).indicator (1 : ℝ → ℝ) a ∂P| ≤ 1 := by
  have hbin : ∀ a : ℝ, (Set.Iic y).indicator (1 : ℝ → ℝ) a = 0 ∨
      (Set.Iic y).indicator (1 : ℝ → ℝ) a = 1 := fun a ↦ by
    by_cases ha : a ∈ Set.Iic y <;> simp [ha]
  have he0 := empiricalExpectation_nonneg_of_binary x hbin
  have he1 := empiricalExpectation_le_one_of_binary x hbin
  have hint : ∫ a, (Set.Iic y).indicator (1 : ℝ → ℝ) a ∂P = P.real (Set.Iic y) :=
    integral_indicator_one measurableSet_Iic
  rw [hint]
  have hp0 : 0 ≤ P.real (Set.Iic y) := measureReal_nonneg
  have hp1 : P.real (Set.Iic y) ≤ 1 := measureReal_le_one
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Countable rational threshold reduction on $\mathbb{R}^\kappa$: the empirical supremum
discrepancy over all closed left half-rays $\mathbf{1}_{(-\infty, y]}$ ($y \in \mathbb{R}$)
coincides pointwise with the supremum over rational thresholds $q \in \mathbb{Q}$. -/
theorem empiricalSupDiscrepancy_real_Iic_eq_rat {κ : Type*} [Fintype κ]
    (P : Measure ℝ) [IsProbabilityMeasure P] (x : κ → ℝ) :
    empiricalSupDiscrepancy P
        (Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ)) x =
      empiricalSupDiscrepancy P
        (Set.range fun q : ℚ ↦ (Set.Iic (q : ℝ)).indicator (1 : ℝ → ℝ)) x := by
  let ℱ : Set (ℝ → ℝ) := Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ)
  let ℱℚ : Set (ℝ → ℝ) := Set.range fun q : ℚ ↦ (Set.Iic (q : ℝ)).indicator (1 : ℝ → ℝ)
  have hsub : ℱℚ ⊆ ℱ := by rintro _ ⟨q, rfl⟩; exact ⟨(q : ℝ), rfl⟩
  have hbdd_ℱ : BddAbove ((fun f ↦ |empiricalExpectation x f - ∫ a, f a ∂P|) '' ℱ) :=
    ⟨1, by rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩; exact abs_empiricalExpectation_sub_Iic_le_one P x y⟩
  have hbdd_ℱℚ : BddAbove ((fun f ↦ |empiricalExpectation x f - ∫ a, f a ∂P|) '' ℱℚ) :=
    hbdd_ℱ.mono (Set.image_mono hsub)
  refine le_antisymm ?_ (empiricalSupDiscrepancy_mono hsub hbdd_ℱ)
  rw [empiricalSupDiscrepancy_le_iff (empiricalSupDiscrepancy_nonneg P ℱℚ x) hbdd_ℱ]
  rintro _ ⟨y, rfl⟩
  let q : ℕ → ℚ := fun n ↦ (ratSeqAbove y n : ℚ)
  have hq_gt : ∀ n : ℕ, y < (q n : ℝ) := fun n ↦ (ratSeqAbove y n).2.1
  have hq_anti : Antitone (fun n ↦ (q n : ℝ)) := fun m n hmn ↦
    Rat.cast_le.mpr ((ratSeqAbove_strictAnti y).antitone hmn)
  have h_inter : (⋂ n : ℕ, Set.Iic (q n : ℝ)) = Set.Iic y := by
    ext a; simp only [Set.mem_iInter, Set.mem_Iic]
    refine ⟨fun ha ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_, fun ha n ↦ ha.trans (hq_gt n).le⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact (ha N).trans (by linarith [ratSeqAbove_lt_add y N])
  have htend_emp : Tendsto
      (fun n ↦ empiricalExpectation x ((Set.Iic (q n : ℝ)).indicator (1 : ℝ → ℝ)))
      atTop (𝓝 (empiricalExpectation x ((Set.Iic y).indicator (1 : ℝ → ℝ)))) := by
    refine tendsto_const_nhds.congr' ?_
    have hcoord : ∀ i : κ, ∀ᶠ n : ℕ in atTop,
        (Set.Iic (q n : ℝ)).indicator (1 : ℝ → ℝ) (x i) =
          (Set.Iic y).indicator (1 : ℝ → ℝ) (x i) := fun i ↦ by
      rcases le_or_gt (x i) y with hxy | hyx
      · exact Eventually.of_forall fun n ↦ by
          rw [Set.indicator_of_mem (hxy.trans (hq_gt n).le), Set.indicator_of_mem hxy]
      · obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hyx)
        refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
        have hq_lt_x : (q n : ℝ) < x i := (ratSeqAbove_lt_add y n).trans_le <| by
          have hinv : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
          linarith
        rw [Set.indicator_of_notMem (not_le.mpr hq_lt_x),
          Set.indicator_of_notMem (not_le.mpr hyx)]
    filter_upwards [(Filter.eventually_all.mpr hcoord)] with n hn
    rw [empiricalExpectation_def, empiricalExpectation_def]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ (hn i).symm)
  have htend_int : Tendsto
      (fun n ↦ ∫ a, (Set.Iic (q n : ℝ)).indicator (1 : ℝ → ℝ) a ∂P)
      atTop (𝓝 (∫ a, (Set.Iic y).indicator (1 : ℝ → ℝ) a ∂P)) := by
    simp_rw [integral_indicator_one measurableSet_Iic, measureReal_def]
    have hmeas_tend : Tendsto (P ∘ fun n : ℕ ↦ Set.Iic (q n : ℝ)) atTop
        (𝓝 (P (Set.Iic y))) := by
      simpa only [h_inter] using tendsto_measure_iInter_atTop
        (fun _ ↦ measurableSet_Iic.nullMeasurableSet)
        (fun m n hmn ↦ Set.Iic_subset_Iic.mpr (hq_anti hmn)) ⟨0, measure_ne_top P _⟩
    exact (ENNReal.tendsto_toReal (measure_ne_top P (Set.Iic y))).comp hmeas_tend
  exact le_of_tendsto ((htend_emp.sub htend_int).abs)
    (Eventually.of_forall fun n ↦ abs_sub_le_empiricalSupDiscrepancy hbdd_ℱℚ ⟨q n, rfl⟩)

/-- Borel measurability on $\mathbb{R}^\kappa$ of the empirical CDF supremum discrepancy over
closed left half-rays $\mathbf{1}_{(-\infty, y]}$. -/
theorem measurable_empiricalSupDiscrepancy_real_Iic {κ : Type*} [Fintype κ]
    (P : Measure ℝ) [IsProbabilityMeasure P] :
    Measurable (empiricalSupDiscrepancy P
      (Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ)) : (κ → ℝ) → ℝ) := by
  have hfun : (empiricalSupDiscrepancy P
      (Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ)) : (κ → ℝ) → ℝ) =
      empiricalSupDiscrepancy P
        (Set.range fun q : ℚ ↦ (Set.Iic (q : ℝ)).indicator (1 : ℝ → ℝ)) :=
    funext (empiricalSupDiscrepancy_real_Iic_eq_rat P)
  rw [hfun]
  exact measurable_empiricalSupDiscrepancy P (Set.countable_range _)
    (by rintro _ ⟨q, rfl⟩; exact measurable_one.indicator measurableSet_Iic)

/-- Exact empirical CDF discrepancy at a constant sample `fun _ : κ ↦ z`:
$\sup_{y \in \mathbb{R}} |\mathbf{1}_{z \le y} - P(-\infty, y]| =
\max\bigl(P(-\infty, z),\, 1 - P(-\infty, z]\bigr)$. -/
theorem empiricalSupDiscrepancy_real_Iic_const_sample {κ : Type*} [Fintype κ] [Nonempty κ]
    (P : Measure ℝ) [IsProbabilityMeasure P] (z : ℝ) :
    empiricalSupDiscrepancy P
        (Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ)) (fun _ : κ ↦ z) =
      max (P.real (Set.Iio z)) (1 - P.real (Set.Iic z)) := by
  let ℱ : Set (ℝ → ℝ) := Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ)
  have hbdd : BddAbove ((fun f ↦ |empiricalExpectation (fun _ : κ ↦ z) f - ∫ a, f a ∂P|) '' ℱ) :=
    ⟨1, by rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩; exact abs_empiricalExpectation_sub_Iic_le_one P _ y⟩
  have hnonneg : 0 ≤ max (P.real (Set.Iio z)) (1 - P.real (Set.Iic z)) :=
    le_max_of_le_left measureReal_nonneg
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [empiricalSupDiscrepancy_le_iff hnonneg hbdd]
    rintro _ ⟨y, rfl⟩
    rw [empiricalExpectation_const_sample, integral_indicator_one measurableSet_Iic]
    dsimp only
    rcases le_or_gt z y with hzy | hyz
    · have hind : (Set.Iic y).indicator (1 : ℝ → ℝ) z = 1 := Set.indicator_of_mem hzy _
      have hsub : P.real (Set.Iic z) ≤ P.real (Set.Iic y) :=
        measureReal_mono (Set.Iic_subset_Iic.mpr hzy)
      rw [hind, abs_of_nonneg (sub_nonneg.mpr measureReal_le_one)]
      exact le_max_of_le_right (by linarith)
    · have hind : (Set.Iic y).indicator (1 : ℝ → ℝ) z = 0 :=
        Set.indicator_of_notMem (not_le.mpr hyz) _
      have hsub : P.real (Set.Iic y) ≤ P.real (Set.Iio z) :=
        measureReal_mono (fun a ha ↦ lt_of_le_of_lt ha hyz)
      rw [hind, zero_sub, abs_neg, abs_of_nonneg measureReal_nonneg]
      exact le_max_of_le_left hsub
  · have h_union : (⋃ n : ℕ, Set.Iic (z - 1 / ((n : ℝ) + 1))) = Set.Iio z := by
      ext a; simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_Iio]
      refine ⟨fun ⟨n, hn⟩ ↦ lt_of_le_of_lt hn (sub_lt_self z (by positivity)), fun ha ↦ ?_⟩
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr ha)
      exact ⟨N, by linarith⟩
    have hmeas_tend : Tendsto (P ∘ fun n : ℕ ↦ Set.Iic (z - 1 / ((n : ℝ) + 1))) atTop
        (𝓝 (P (Set.Iio z))) := by
      have hmono : Monotone (fun n : ℕ ↦ Set.Iic (z - 1 / ((n : ℝ) + 1))) := fun m n hmn ↦
        Set.Iic_subset_Iic.mpr (by
          have hinv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
          linarith)
      simpa only [h_union] using tendsto_measure_iUnion_atTop hmono
    have htend : Tendsto (fun n : ℕ ↦ P.real (Set.Iic (z - 1 / ((n : ℝ) + 1)))) atTop
        (𝓝 (P.real (Set.Iio z))) := by
      simpa only [Function.comp_def, measureReal_def] using
        (ENNReal.tendsto_toReal (measure_ne_top P (Set.Iio z))).comp hmeas_tend
    refine le_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
    have hlt : z - 1 / ((n : ℝ) + 1) < z := sub_lt_self z (by positivity)
    have hmem := abs_sub_le_empiricalSupDiscrepancy hbdd ⟨z - 1 / ((n : ℝ) + 1), rfl⟩
    dsimp only at hmem
    rw [empiricalExpectation_const_sample, integral_indicator_one measurableSet_Iic,
      Set.indicator_of_notMem (not_le.mpr hlt), zero_sub, abs_neg,
      abs_of_nonneg measureReal_nonneg] at hmem
    exact hmem
  · have hmem := abs_sub_le_empiricalSupDiscrepancy hbdd ⟨z, rfl⟩
    dsimp only at hmem
    rwa [empiricalExpectation_const_sample, integral_indicator_one measurableSet_Iic,
      Set.indicator_of_mem (le_refl z), Pi.one_apply,
      abs_of_nonneg (sub_nonneg.mpr measureReal_le_one)] at hmem

end RationalReduction

/-! ### 2. Unconditional Finite-Sample Concentration via Dudley Chaining and McDiarmid -/

section ChainingConcentration

private lemma measureReal_map_pi_preimage {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {μ : Measure Ω} {P : Measure ℝ} {Y : κ → Ω → ℝ}
    (hY_meas : ∀ i, Measurable (Y i)) (hY_law : ∀ i, μ.map (Y i) = P)
    (hY_indep : iIndepFun Y μ) {S : Set (κ → ℝ)} (hS : MeasurableSet S) :
    μ.real ((fun ω i ↦ Y i ω) ⁻¹' S) = (Measure.pi fun _ : κ ↦ P).real S := by
  have hφ : Measurable (fun ω i ↦ Y i ω) := Measurable.of_eval hY_meas
  have hmap : μ.map (fun ω i ↦ Y i ω) = Measure.pi fun _ : κ ↦ P := by
    rw [hY_indep.map_fun_eq_pi_map fun i ↦ (hY_meas i).aemeasurable]
    simp_rw [hY_law]
  rw [← hmap, measureReal_def, measureReal_def, Measure.map_apply hφ hS]

/-- **Unconditional empirical CDF concentration on $P^{\otimes \kappa}$** (under standard Lean
axioms): combining the $48 / \sqrt{|\kappa|}$ threshold-chaining expectation bound with McDiarmid's
bounded-differences inequality on the countable rational reduction yields
$$P^{\otimes \kappa}\!\left(\varepsilon \le \sup_{y \in \mathbb{R}}
\bigl|\hat{P}_X(-\infty, y] - P(-\infty, y]\bigr|\right) \le
\exp\!\left(-2 |\kappa| \left(\varepsilon - \frac{48}{\sqrt{|\kappa|}}\right)^2\right)$$
for every Borel probability measure $P$ on $\mathbb{R}$, nonempty finite $\kappa$, and
$\varepsilon \ge 48 / \sqrt{|\kappa|}$. -/
theorem measureReal_pi_empiricalSupDiscrepancy_real_Iic_ge_le {κ : Type*} [Fintype κ] [Nonempty κ]
    (P : Measure ℝ) [IsProbabilityMeasure P] {ε : ℝ}
    (hε : 48 / Real.sqrt (Fintype.card κ : ℝ) ≤ ε) :
    (Measure.pi fun _ : κ ↦ P).real {x : κ → ℝ | ε ≤ empiricalSupDiscrepancy P
      (Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ)) x} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) *
        (ε - 48 / Real.sqrt (Fintype.card κ : ℝ)) ^ 2) := by
  let ℱ : Set (ℝ → ℝ) := Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ)
  let ℱℚ : Set (ℝ → ℝ) := Set.range fun q : ℚ ↦ (Set.Iic (q : ℝ)).indicator (1 : ℝ → ℝ)
  let μπ : Measure (κ → ℝ) := Measure.pi fun _ : κ ↦ P
  have hbinℚ : IsBinaryChain ℱℚ :=
    isBinaryChain_range_indicator_Iic.mono (by rintro _ ⟨q, rfl⟩; exact ⟨(q : ℝ), rfl⟩)
  have hmeasℚ : ∀ f ∈ ℱℚ, Measurable f := by
    rintro _ ⟨q, rfl⟩; exact measurable_one.indicator measurableSet_Iic
  have hintℚ : ∀ f ∈ ℱℚ, Integrable f P := by
    rintro _ ⟨q, rfl⟩; exact (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have heq_int : ∫ y, empiricalSupDiscrepancy P ℱℚ y ∂μπ =
      ∫ y, empiricalSupDiscrepancy P ℱ y ∂μπ :=
    integral_congr_ae (ae_of_all _ fun y ↦ (empiricalSupDiscrepancy_real_Iic_eq_rat P y).symm)
  have hmean_le : ∫ y, empiricalSupDiscrepancy P ℱℚ y ∂μπ ≤
      48 / Real.sqrt (Fintype.card κ : ℝ) :=
    heq_int.symm ▸ integral_empiricalSupDiscrepancy_real_Iic_le P
  let t : ℝ := ε - 48 / Real.sqrt (Fintype.card κ : ℝ)
  have ht : 0 ≤ t := sub_nonneg.mpr hε
  have hsub_set :
      {x : κ → ℝ | ε ≤ empiricalSupDiscrepancy P ℱ x} ⊆
        {x : κ → ℝ | t ≤ empiricalSupDiscrepancy P ℱℚ x -
          ∫ y, empiricalSupDiscrepancy P ℱℚ y ∂μπ} := fun x hx ↦ by
    have hdx : empiricalSupDiscrepancy P ℱ x = empiricalSupDiscrepancy P ℱℚ x :=
      empiricalSupDiscrepancy_real_Iic_eq_rat P x
    change ε ≤ empiricalSupDiscrepancy P ℱ x at hx
    change t ≤ empiricalSupDiscrepancy P ℱℚ x - ∫ y, empiricalSupDiscrepancy P ℱℚ y ∂μπ
    dsimp only [t]
    linarith [hmean_le, hdx]
  have hmcd := measureReal_empiricalSupDiscrepancy_sub_ge_le_of_osc (κ := κ) P
    (Set.countable_range _) hmeasℚ hintℚ zero_lt_one
    (fun f hf a b ↦ hbinℚ.abs_sub_le_one hf a b) ht
  simp only [one_pow, div_one] at hmcd
  exact (measureReal_mono hsub_set).trans hmcd

/-- **Unconditional empirical CDF concentration for general i.i.d. real random variables**
(under standard Lean axioms): for any Borel probability measure $P$ on $\mathbb{R}$, nonempty
finite index type $\kappa$, i.i.d. sample $Y : \kappa \to \Omega \to \mathbb{R}$ with marginal law
$P$, and $\varepsilon \ge 48 / \sqrt{|\kappa|}$,
$$\mu\!\left(\varepsilon \le \sup_{y \in \mathbb{R}}
\bigl|\hat{P}_Y(-\infty, y] - P(-\infty, y]\bigr|\right) \le
\exp\!\left(-2 |\kappa| \left(\varepsilon - \frac{48}{\sqrt{|\kappa|}}\right)^2\right).$$ -/
theorem measureReal_empiricalSupDiscrepancy_real_Iic_ge_le
    {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]
    {μ : Measure Ω} {P : Measure ℝ} [IsProbabilityMeasure P]
    {Y : κ → Ω → ℝ} (hY_meas : ∀ i, Measurable (Y i))
    (hY_law : ∀ i, μ.map (Y i) = P) (hY_indep : iIndepFun Y μ)
    {ε : ℝ} (hε : 48 / Real.sqrt (Fintype.card κ : ℝ) ≤ ε) :
    μ.real {ω : Ω | ε ≤ empiricalSupDiscrepancy P
      (Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ)) (fun i ↦ Y i ω)} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) *
        (ε - 48 / Real.sqrt (Fintype.card κ : ℝ)) ^ 2) := by
  have hS : MeasurableSet {x : κ → ℝ | ε ≤ empiricalSupDiscrepancy P
      (Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ)) x} :=
    measurableSet_le measurable_const (measurable_empiricalSupDiscrepancy_real_Iic P)
  rw [show {ω : Ω | ε ≤ empiricalSupDiscrepancy P
      (Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ)) (fun i ↦ Y i ω)} =
      (fun ω i ↦ Y i ω) ⁻¹' {x : κ → ℝ | ε ≤ empiricalSupDiscrepancy P
        (Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ)) x} from rfl,
    measureReal_map_pi_preimage hY_meas hY_law hY_indep hS]
  exact measureReal_pi_empiricalSupDiscrepancy_real_Iic_ge_le P hε

end ChainingConcentration

/-! ### 3. Unconditional `n = 1` Base-Case DKW Bound -/

section BaseCaseOne

private lemma one_sub_le_exp_neg_two_sq {x : ℝ} (hx : 0 ≤ x) :
    1 - x ≤ Real.exp (-2 * x ^ 2) := by
  let g : ℝ → ℝ := fun t ↦ (1 - t) * Real.exp (2 * t ^ 2)
  have hderiv : ∀ t : ℝ, HasDerivAt g (-(2 * t - 1) ^ 2 * Real.exp (2 * t ^ 2)) t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := (hasDerivAt_id t).const_sub 1
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (2 * u ^ 2))
        (Real.exp (2 * t ^ 2) * (4 * t)) t := by
      have hp : HasDerivAt (fun u : ℝ ↦ 2 * u ^ 2) (4 * t) t := by
        convert (hasDerivAt_pow 2 t).const_mul (2 : ℝ) using 1
        ring
      exact hp.exp
    convert h1.mul h2 using 1
    ring
  have hanti : Antitone g := antitone_of_deriv_nonpos
    (fun t ↦ (hderiv t).differentiableAt) fun t ↦ by
      rw [(hderiv t).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (Real.exp_pos _).le
  have hgx : g x ≤ g 0 := hanti hx
  have hg0 : g 0 = 1 := by simp [g]
  rw [hg0] at hgx
  have hmul := mul_le_mul_of_nonneg_right hgx (Real.exp_pos (-2 * x ^ 2)).le
  dsimp only [g] at hmul
  rw [mul_assoc, ← Real.exp_add, show 2 * x ^ 2 + -2 * x ^ 2 = 0 by ring, Real.exp_zero,
    mul_one, one_mul] at hmul
  exact hmul

private lemma measureReal_Iio_gt_le (P : Measure ℝ) [IsProbabilityMeasure P]
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    P.real {y : ℝ | ε < P.real (Set.Iio y)} ≤ 1 - ε := by
  rcases eq_or_lt_of_le hε0 with rfl | hε_pos
  · simp [measureReal_le_one]
  let S : Set ℝ := {y : ℝ | ε < P.real (Set.Iio y)}
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · rw [show {y : ℝ | ε < P.real (Set.Iio y)} = ∅ from hS_empty, measureReal_empty]
    linarith
  have hbdd : BddBelow S := by
    have h_inter : (⋂ n : ℕ, Set.Iio (-(n : ℝ))) = ∅ := by
      ext a; simp only [Set.mem_iInter, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_forall,
        not_lt]
      obtain ⟨N, hN⟩ := exists_nat_ge (-a)
      exact ⟨N, by linarith⟩
    have hmeas_tend : Tendsto (P ∘ fun n : ℕ ↦ Set.Iio (-(n : ℝ))) atTop (𝓝 0) := by
      have hanti : Antitone (fun n : ℕ ↦ Set.Iio (-(n : ℝ))) := fun m n hmn ↦
        Set.Iio_subset_Iio (neg_le_neg (Nat.cast_le.mpr hmn))
      simpa only [h_inter, measure_empty] using tendsto_measure_iInter_atTop
        (fun _ ↦ measurableSet_Iio.nullMeasurableSet) hanti ⟨0, measure_ne_top P _⟩
    have htend : Tendsto (fun n : ℕ ↦ P.real (Set.Iio (-(n : ℝ)))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal (by simp)).comp hmeas_tend
    obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε_pos)).exists
    refine ⟨-(N : ℝ), fun y hy ↦ le_of_not_gt fun hlt ↦ ?_⟩
    have hle : P.real (Set.Iio y) ≤ P.real (Set.Iio (-(N : ℝ))) :=
      measureReal_mono (Set.Iio_subset_Iio hlt.le)
    exact not_lt_of_ge (hle.trans hN.le) hy
  let y₀ : ℝ := sInf S
  have hy₀_not_mem : y₀ ∉ S := by
    intro hy₀
    have hlt : ε < P.real (Set.Iio y₀) := hy₀
    have h_union : (⋃ n : ℕ, Set.Iio (y₀ - 1 / ((n : ℝ) + 1))) = Set.Iio y₀ := by
      ext a; simp only [Set.mem_iUnion, Set.mem_Iio]
      refine ⟨fun ⟨n, hn⟩ ↦ lt_trans hn (sub_lt_self y₀ (by positivity)), fun ha ↦ ?_⟩
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr ha)
      exact ⟨N, by linarith⟩
    have hmeas_tend : Tendsto (P ∘ fun n : ℕ ↦ Set.Iio (y₀ - 1 / ((n : ℝ) + 1))) atTop
        (𝓝 (P (Set.Iio y₀))) := by
      have hmono : Monotone (fun n : ℕ ↦ Set.Iio (y₀ - 1 / ((n : ℝ) + 1))) := fun m n hmn ↦
        Set.Iio_subset_Iio (by
          have hinv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
          linarith)
      simpa only [h_union] using tendsto_measure_iUnion_atTop hmono
    have htend : Tendsto (fun n : ℕ ↦ P.real (Set.Iio (y₀ - 1 / ((n : ℝ) + 1)))) atTop
        (𝓝 (P.real (Set.Iio y₀))) := by
      simpa only [Function.comp_def, measureReal_def] using
        (ENNReal.tendsto_toReal (measure_ne_top P (Set.Iio y₀))).comp hmeas_tend
    obtain ⟨N, hN⟩ := (htend.eventually (lt_mem_nhds hlt)).exists
    have hle := csInf_le hbdd hN
    have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
    linarith
  have hS_sub : S ⊆ Set.Ioi y₀ := fun y hy ↦
    lt_of_le_of_ne (csInf_le hbdd hy) fun heq ↦ hy₀_not_mem (heq ▸ hy)
  have hIic_ge : ε ≤ P.real (Set.Iic y₀) := by
    have h_inter : (⋂ n : ℕ, Set.Iic (y₀ + 1 / ((n : ℝ) + 1))) = Set.Iic y₀ := by
      ext a; simp only [Set.mem_iInter, Set.mem_Iic]
      refine ⟨fun ha ↦ le_of_forall_pos_le_add fun δ hδ ↦ ?_, fun ha n ↦
        ha.trans (le_add_of_nonneg_right (by positivity))⟩
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      exact (ha N).trans (by linarith)
    have hmeas_tend : Tendsto (P ∘ fun n : ℕ ↦ Set.Iic (y₀ + 1 / ((n : ℝ) + 1))) atTop
        (𝓝 (P (Set.Iic y₀))) := by
      have hanti : Antitone (fun n : ℕ ↦ Set.Iic (y₀ + 1 / ((n : ℝ) + 1))) := fun m n hmn ↦
        Set.Iic_subset_Iic.mpr (by
          have hinv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
          linarith)
      simpa only [h_inter] using tendsto_measure_iInter_atTop
        (fun _ ↦ measurableSet_Iic.nullMeasurableSet) hanti ⟨0, measure_ne_top P _⟩
    have htend : Tendsto (fun n : ℕ ↦ P.real (Set.Iic (y₀ + 1 / ((n : ℝ) + 1)))) atTop
        (𝓝 (P.real (Set.Iic y₀))) := by
      simpa only [Function.comp_def, measureReal_def] using
        (ENNReal.tendsto_toReal (measure_ne_top P (Set.Iic y₀))).comp hmeas_tend
    refine ge_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
    obtain ⟨y, hyS, hy_lt⟩ := (csInf_lt_iff hbdd hS_ne).mp
      (lt_add_of_pos_right y₀ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    have hle : P.real (Set.Iio y) ≤ P.real (Set.Iic (y₀ + 1 / ((n : ℝ) + 1))) :=
      measureReal_mono (fun a ha ↦ (ha.trans hy_lt).le)
    exact (hyS.trans_le hle).le
  have hIoi : P.real (Set.Ioi y₀) = 1 - P.real (Set.Iic y₀) := by
    rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  exact (measureReal_mono hS_sub).trans (by linarith)

private lemma measureReal_one_sub_Iic_gt_le (P : Measure ℝ) [IsProbabilityMeasure P]
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    P.real {y : ℝ | ε < 1 - P.real (Set.Iic y)} ≤ 1 - ε := by
  let Q : Measure ℝ := P.map Neg.neg
  have _ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have hQ_eq : ∀ y : ℝ, Q.real (Set.Iio (-y)) = 1 - P.real (Set.Iic y) := fun y ↦ by
    have hpre : Neg.neg ⁻¹' Set.Iio (-y) = (Set.Iic y)ᶜ := by
      ext a; simp only [Set.mem_preimage, Set.mem_Iio, neg_lt_neg_iff, Set.mem_compl_iff,
        Set.mem_Iic, not_le]
    rw [measureReal_def, Measure.map_apply measurable_neg measurableSet_Iio, hpre,
      ← measureReal_def, probReal_compl_eq_one_sub measurableSet_Iic]
  have hset : {y : ℝ | ε < 1 - P.real (Set.Iic y)} =
      Neg.neg ⁻¹' {z : ℝ | ε < Q.real (Set.Iio z)} := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_preimage, hQ_eq]
  have hmono : Monotone (fun z : ℝ ↦ Q.real (Set.Iio z)) := fun _ _ h ↦
    measureReal_mono (Set.Iio_subset_Iio h)
  have hmeas : MeasurableSet {z : ℝ | ε < Q.real (Set.Iio z)} :=
    measurableSet_lt measurable_const hmono.measurable
  rw [hset, measureReal_def, ← Measure.map_apply measurable_neg hmeas, ← measureReal_def]
  exact measureReal_Iio_gt_le Q hε0 hε1

/-- **Unconditional $n = 1$ Dvoretzky--Kiefer--Wolfowitz base case** (under standard Lean axioms):
when $|\kappa| = 1$, for every Borel probability measure $P$ on $\mathbb{R}$, every measurable
random variable $Y : \kappa \to \Omega \to \mathbb{R}$ with marginal law $P$, and every
$\varepsilon \ge 0$,
$$\mu\!\left(\varepsilon < \sup_{y \in \mathbb{R}}
\bigl|\hat{P}_Y(-\infty, y] - P(-\infty, y]\bigr|\right) \le 2 e^{-2 \varepsilon^2}.$$ -/
theorem measureReal_empiricalSupDiscrepancy_real_Iic_gt_le_one
    {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {μ : Measure Ω} {P : Measure ℝ} [IsProbabilityMeasure P]
    {Y : κ → Ω → ℝ} (hY_meas : ∀ i, Measurable (Y i)) (hY_law : ∀ i, μ.map (Y i) = P)
    (hcard : Fintype.card κ = 1) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω : Ω | ε < empiricalSupDiscrepancy P
      (Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ)) (fun i ↦ Y i ω)} ≤
      2 * Real.exp (-2 * ε ^ 2) := by
  obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hcard
  have _ : Nonempty κ := ⟨i₀⟩
  have _ : IsProbabilityMeasure μ := ⟨by
    rw [← Set.preimage_univ (f := Y i₀), ← Measure.map_apply (hY_meas i₀) MeasurableSet.univ,
      hY_law i₀, measure_univ]⟩
  let ℱ : Set (ℝ → ℝ) := Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ)
  rcases le_or_gt 1 ε with hε1 | hε1
  · have h_empty : {ω : Ω | ε < empiricalSupDiscrepancy P ℱ (fun i ↦ Y i ω)} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro ω hω
      have hle : empiricalSupDiscrepancy P ℱ (fun i ↦ Y i ω) ≤ 1 := by
        refine empiricalSupDiscrepancy_le_of_osc P ?_ zero_le_one ?_ (fun i ↦ Y i ω)
        · rintro _ ⟨y, rfl⟩; exact (integrable_const (1 : ℝ)).indicator measurableSet_Iic
        · rintro _ ⟨y, rfl⟩ a b
          exact isBinaryChain_range_indicator_Iic.abs_sub_le_one ⟨y, rfl⟩ a b
      exact not_lt_of_ge (hle.trans hε1) hω
    rw [show {ω : Ω | ε < empiricalSupDiscrepancy P
        (Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ)) (fun i ↦ Y i ω)} = ∅ from
        h_empty, measureReal_empty]
    positivity
  · have hEq : ∀ ω : Ω, empiricalSupDiscrepancy P ℱ (fun i ↦ Y i ω) =
        max (P.real (Set.Iio (Y i₀ ω))) (1 - P.real (Set.Iic (Y i₀ ω))) := fun ω ↦ by
      have hconst : (fun i : κ ↦ Y i ω) = fun _ : κ ↦ Y i₀ ω :=
        funext fun i ↦ by rw [hi₀ i]
      rw [hconst, empiricalSupDiscrepancy_real_Iic_const_sample]
    have hset : {ω : Ω | ε < empiricalSupDiscrepancy P ℱ (fun i ↦ Y i ω)} =
        Y i₀ ⁻¹' ({y : ℝ | ε < P.real (Set.Iio y)} ∪
          {y : ℝ | ε < 1 - P.real (Set.Iic y)}) := by
      ext ω; simp only [Set.mem_ofPred_eq, hEq ω, lt_sup_iff, Set.mem_preimage, Set.mem_union]
    have hm1 : MeasurableSet {y : ℝ | ε < P.real (Set.Iio y)} := by
      have hmono : Monotone (fun y : ℝ ↦ P.real (Set.Iio y)) := fun _ _ h ↦
        measureReal_mono (Set.Iio_subset_Iio h)
      exact measurableSet_lt measurable_const hmono.measurable
    have hm2 : MeasurableSet {y : ℝ | ε < 1 - P.real (Set.Iic y)} := by
      have hanti : Antitone (fun y : ℝ ↦ 1 - P.real (Set.Iic y)) := fun _ _ h ↦
        sub_le_sub_left (measureReal_mono (Set.Iic_subset_Iic.mpr h)) 1
      exact measurableSet_lt measurable_const hanti.measurable
    rw [show {ω : Ω | ε < empiricalSupDiscrepancy P
        (Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ)) (fun i ↦ Y i ω)} =
        Y i₀ ⁻¹' ({y : ℝ | ε < P.real (Set.Iio y)} ∪
          {y : ℝ | ε < 1 - P.real (Set.Iic y)}) from hset,
      measureReal_def, ← Measure.map_apply (hY_meas i₀) (hm1.union hm2), hY_law i₀,
      ← measureReal_def]
    refine (measureReal_union_le _ _).trans ?_
    have h1 := measureReal_Iio_gt_le P hε hε1
    have h2 := measureReal_one_sub_Iic_gt_le P hε hε1
    have hexp := one_sub_le_exp_neg_two_sq hε
    linarith

end BaseCaseOne

/-! ### 4. Sharpness and Non-i.i.d. Counterexamples -/

section Witnesses

private lemma empiricalSupDiscrepancy_uniform_zero_one_const {κ : Type*} [Fintype κ] [Nonempty κ]
    {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    empiricalSupDiscrepancy (TauCeti.Probability.uniformMeasure 0 1)
        (Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ)) (fun _ : κ ↦ u) =
      max u (1 - u) := by
  rw [empiricalSupDiscrepancy_real_Iic_const_sample]
  have hIio : (TauCeti.Probability.uniformMeasure 0 1).real (Set.Iio u) = u := by
    rw [measureReal_def, TauCeti.Probability.uniformMeasure_Iio zero_lt_one hu.2, sub_zero,
      sub_zero, div_one, ENNReal.toReal_ofReal hu.1.le]
  have hIic : (TauCeti.Probability.uniformMeasure 0 1).real (Set.Iic u) = u := by
    rw [← cdf_eq_real, TauCeti.Probability.cdf_uniformMeasure zero_lt_one u]
    have hnot0 : ¬ u ≤ 0 := not_le.mpr hu.1
    simp only [hnot0, ↓reduceIte, sub_zero, div_one]
    split_ifs with h1
    · exact (le_antisymm hu.2 h1).symm
    · rfl
  rw [hIio, hIic]

/-- **Sharpness and independence-necessity witnesses for the DKW--Massart inequality** (under
standard Lean axioms), realized on `TauCeti.Probability.uniformMeasure 0 1`:
1. With sample size $n = 1$ (`Fin 1`) and $\varepsilon = 1/2$, the uniform coordinate map satisfies
   all i.i.d. hypotheses and achieves $\mathbb{P}(D_1 > 1/2) = 1$, refuting any exponential
   constant $c > 4 \log 2$ in place of $2$ in $2 \exp(-c n \varepsilon^2)$.
2. Dropping `iIndepFun` via identical coordinates on `Fin 4` at $\varepsilon = 1/3$ preserves
   measurability and identical `uniformMeasure 0 1` marginals while yielding
   $\mathbb{P}(D_4 > 1/3) = 1 > 2 e^{-8/9}$. -/
theorem exists_dkw_sharpness_and_non_iid_witness :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P)
      (Y₁ : Fin 1 → ℝ → ℝ) (Y₂ : Fin 4 → ℝ → ℝ),
      (∀ i, Measurable (Y₁ i)) ∧
      (∀ i, P.map (Y₁ i) = P) ∧
      iIndepFun Y₁ P ∧
      P.real {u : ℝ | (1 / 2 : ℝ) < empiricalSupDiscrepancy P
        (Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ))
        (fun i ↦ Y₁ i u)} = 1 ∧
      (∀ c : ℝ, 4 * Real.log 2 < c →
        2 * Real.exp (-c * (1 / 2 : ℝ) ^ 2 * (Fintype.card (Fin 1) : ℝ)) <
          P.real {u : ℝ | (1 / 2 : ℝ) < empiricalSupDiscrepancy P
            (Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ))
            (fun i ↦ Y₁ i u)}) ∧
      (∀ i, Measurable (Y₂ i)) ∧
      (∀ i, P.map (Y₂ i) = P) ∧
      ¬ iIndepFun Y₂ P ∧
      P.real {u : ℝ | (1 / 3 : ℝ) < empiricalSupDiscrepancy P
        (Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ))
        (fun i ↦ Y₂ i u)} = 1 ∧
      2 * Real.exp (-2 * (1 / 3 : ℝ) ^ 2 * (Fintype.card (Fin 4) : ℝ)) <
        P.real {u : ℝ | (1 / 3 : ℝ) < empiricalSupDiscrepancy P
          (Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ))
          (fun i ↦ Y₂ i u)} := by
  let P : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let Y₁ : Fin 1 → ℝ → ℝ := fun _ u ↦ u
  let Y₂ : Fin 4 → ℝ → ℝ := fun _ u ↦ u
  have hP_half_null : P {(1 / 2 : ℝ)} = 0 := by
    rw [show P = TauCeti.Probability.uniformMeasure 0 1 from rfl,
      TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
    exact measure_mono_null Set.inter_subset_left (by simp)
  have hae_ne_half : ∀ᵐ u ∂P, u ≠ (1 / 2 : ℝ) :=
    ae_iff.mpr (by convert hP_half_null using 2; ext a; simp)
  have hae_half : ∀ᵐ u ∂P, (1 / 2 : ℝ) < empiricalSupDiscrepancy P
      (Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ)) (fun i ↦ Y₁ i u) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure, hae_ne_half] with u hu hne
    rw [show (fun i : Fin 1 ↦ Y₁ i u) = fun _ : Fin 1 ↦ u from rfl,
      empiricalSupDiscrepancy_uniform_zero_one_const hu]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact lt_max_of_lt_right (by linarith)
    · exact lt_max_of_lt_left hgt
  have hprob₁ : P.real {u : ℝ | (1 / 2 : ℝ) < empiricalSupDiscrepancy P
      (Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ)) (fun i ↦ Y₁ i u)} = 1 := by
    have hae_univ : ({u : ℝ | (1 / 2 : ℝ) < empiricalSupDiscrepancy P
        (Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ)) (fun i ↦ Y₁ i u)} : Set ℝ)
        =ᵐ[P] Set.univ :=
      ae_eq_univ.mpr hae_half
    rw [measureReal_congr hae_univ, probReal_univ]
  have hsharp : ∀ c : ℝ, 4 * Real.log 2 < c →
      2 * Real.exp (-c * (1 / 2 : ℝ) ^ 2 * (Fintype.card (Fin 1) : ℝ)) < 1 := by
    intro c hc
    have hlt : -c * (1 / 2 : ℝ) ^ 2 * (Fintype.card (Fin 1) : ℝ) < -Real.log 2 := by
      simp only [Fintype.card_fin, Nat.cast_one, mul_one]
      linarith
    calc 2 * Real.exp (-c * (1 / 2 : ℝ) ^ 2 * (Fintype.card (Fin 1) : ℝ))
        < 2 * Real.exp (-Real.log 2) :=
          mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hlt) zero_lt_two
      _ = 1 := by rw [Real.exp_neg, Real.exp_log zero_lt_two]; norm_num
  have hnot_indep : ¬ iIndepFun Y₂ P := by
    intro hind
    have hind01 : Y₂ 0 ⟂ᵢ[P] Y₂ 1 := hind.indepFun (by decide : (0 : Fin 4) ≠ 1)
    have hinter := hind01.measure_inter_preimage_eq_mul (Set.Iic (1 / 2 : ℝ))
      (Set.Iic (1 / 2 : ℝ)) measurableSet_Iic measurableSet_Iic
    have hpre : (Y₂ 0 ⁻¹' Set.Iic (1 / 2 : ℝ)) = Set.Iic (1 / 2 : ℝ) := rfl
    rw [hpre, Set.inter_self] at hinter
    have hval := congrArg ENNReal.toReal hinter
    have hhalf : P.real (Set.Iic (1 / 2 : ℝ)) = 1 / 2 := by
      rw [← cdf_eq_real, show P = TauCeti.Probability.uniformMeasure 0 1 from rfl,
        TauCeti.Probability.cdf_uniformMeasure zero_lt_one (1 / 2)]
      norm_num
    rw [ENNReal.toReal_mul, ← measureReal_def, hhalf] at hval
    norm_num at hval
  have hae_third : ∀ᵐ u ∂P, (1 / 3 : ℝ) < empiricalSupDiscrepancy P
      (Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ)) (fun i ↦ Y₂ i u) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with u hu
    rw [show (fun i : Fin 4 ↦ Y₂ i u) = fun _ : Fin 4 ↦ u from rfl,
      empiricalSupDiscrepancy_uniform_zero_one_const hu]
    rcases le_or_gt u (1 / 2 : ℝ) with hle | hgt
    · exact lt_max_of_lt_right (by linarith)
    · exact lt_max_of_lt_left (by linarith)
  have hprob₂ : P.real {u : ℝ | (1 / 3 : ℝ) < empiricalSupDiscrepancy P
      (Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ)) (fun i ↦ Y₂ i u)} = 1 := by
    have hae_univ : ({u : ℝ | (1 / 3 : ℝ) < empiricalSupDiscrepancy P
        (Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ)) (fun i ↦ Y₂ i u)} : Set ℝ)
        =ᵐ[P] Set.univ :=
      ae_eq_univ.mpr hae_third
    rw [measureReal_congr hae_univ, probReal_univ]
  have hbreak : 2 * Real.exp (-2 * (1 / 3 : ℝ) ^ 2 * (Fintype.card (Fin 4) : ℝ)) < 1 := by
    have hlog : Real.log 2 < 8 / 9 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hlt : -2 * (1 / 3 : ℝ) ^ 2 * (Fintype.card (Fin 4) : ℝ) < -Real.log 2 := by
      simp only [Fintype.card_fin, Nat.cast_ofNat]
      linarith
    calc 2 * Real.exp (-2 * (1 / 3 : ℝ) ^ 2 * (Fintype.card (Fin 4) : ℝ))
        < 2 * Real.exp (-Real.log 2) :=
          mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hlt) zero_lt_two
      _ = 1 := by rw [Real.exp_neg, Real.exp_log zero_lt_two]; norm_num
  refine ⟨P, inferInstance, Y₁, Y₂, fun _ ↦ measurable_id, fun _ ↦ Measure.map_id,
    iIndepFun.of_subsingleton, hprob₁, fun c hc ↦ (hsharp c hc).trans_eq hprob₁.symm,
    fun _ ↦ measurable_id, fun _ ↦ Measure.map_id, hnot_indep, hprob₂,
    hbreak.trans_eq hprob₂.symm⟩

end Witnesses

/-! ### 5. Dvoretzky--Kiefer--Wolfowitz--Massart Inequality -/

section DKWMassart

/-- **Dvoretzky--Kiefer--Wolfowitz--Massart inequality (non-strict)** (Dvoretzky, Kiefer, and
Wolfowitz, *Ann. Math. Statist.* 27 (1956), 642--669; Massart, *Ann. Probab.* 18(3) (1990),
1269--1283): for every Borel probability measure $P$ on $\mathbb{R}$, nonempty finite index
type $\kappa$, i.i.d. sample $Y : \kappa \to \Omega \to \mathbb{R}$ with law $P$, and
$\varepsilon \ge 0$,
$$\mu\!\left(\varepsilon \le \sup_{y \in \mathbb{R}}
\bigl|\hat{P}_Y(-\infty, y] - P(-\infty, y]\bigr|\right) \le
2 \exp\!\left(-2 \varepsilon^2 |\kappa|\right),$$
proved strictly under standard Lean axioms via
`PaperLib.Statistics.Nonparametric.DvoretzkyKieferWolfowitz`. -/
theorem empiricalSupDiscrepancy_real_Iic_dkw_massart_le
    {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure ℝ} [IsProbabilityMeasure P]
    {Y : κ → Ω → ℝ} (hY_meas : ∀ i, Measurable (Y i))
    (hY_law : ∀ i, μ.map (Y i) = P) (hY_indep : iIndepFun Y μ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω : Ω | ε ≤ empiricalSupDiscrepancy P
      (Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ)) (fun i ↦ Y i ω)} ≤
      2 * Real.exp (-2 * ε ^ 2 * (Fintype.card κ : ℝ)) := by
  have heq : ∀ ω : Ω, empiricalSupDiscrepancy P
      (Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ)) (fun i ↦ Y i ω) =
      kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ Y i ω) : Measure ℝ) P := by
    intro ω
    rw [empiricalSupDiscrepancy_def, kolmogorovSmirnovDist_def, ← Set.range_comp]
    refine congrArg sSup ?_
    ext r
    simp only [Set.mem_range]
    refine exists_congr fun y ↦ ?_
    dsimp only [Function.comp_apply]
    have hemp : empiricalExpectation (fun i ↦ Y i ω)
        ((Set.Iic y).indicator (1 : ℝ → ℝ)) =
        cdf (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ Y i ω) : Measure ℝ) y := by
      rw [← empiricalCdfOfFintype_def, empiricalCdfOfFintype_apply, empiricalExpectation_def]
    rw [hemp, integral_indicator_one measurableSet_Iic, cdf_eq_real P y]
  simp_rw [heq]
  have hks := dvoretzkyKieferWolfowitz_massart hY_meas hY_indep hY_law hε
  have hexp : -2 * (Fintype.card κ : ℝ) * ε ^ 2 = -2 * ε ^ 2 * (Fintype.card κ : ℝ) := by ring
  rwa [hexp] at hks

/-- **Dvoretzky--Kiefer--Wolfowitz--Massart inequality (strict)** (Dvoretzky, Kiefer, and Wolfowitz
1956; Massart 1990): for every Borel probability measure $P$ on $\mathbb{R}$, nonempty finite index
type $\kappa$, i.i.d. sample $Y : \kappa \to \Omega \to \mathbb{R}$ with law $P$, and
$\varepsilon \ge 0$,
$$\mu\!\left(\varepsilon < \sup_{y \in \mathbb{R}}
\bigl|\hat{P}_Y(-\infty, y] - P(-\infty, y]\bigr|\right) \le
2 \exp\!\left(-2 \varepsilon^2 |\kappa|\right).$$ -/
theorem empiricalSupDiscrepancy_real_Iic_dkw_massart
    {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure ℝ} [IsProbabilityMeasure P]
    {Y : κ → Ω → ℝ} (hY_meas : ∀ i, Measurable (Y i))
    (hY_law : ∀ i, μ.map (Y i) = P) (hY_indep : iIndepFun Y μ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω : Ω | ε < empiricalSupDiscrepancy P
      (Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ)) (fun i ↦ Y i ω)} ≤
      2 * Real.exp (-2 * ε ^ 2 * (Fintype.card κ : ℝ)) := by
  have hsub : {ω : Ω | ε < empiricalSupDiscrepancy P
      (Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ)) (fun i ↦ Y i ω)} ⊆
      {ω : Ω | ε ≤ empiricalSupDiscrepancy P
        (Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ)) (fun i ↦ Y i ω)} :=
    fun _ (h : ε < _) ↦ le_of_lt h
  exact (measureReal_mono hsub).trans
    (empiricalSupDiscrepancy_real_Iic_dkw_massart_le hY_meas hY_law hY_indep hε)

/-- Product-measure specialization of `empiricalSupDiscrepancy_real_Iic_dkw_massart` on
$P^{\otimes \kappa}$. -/
theorem empiricalSupDiscrepancy_real_Iic_dkw_massart_pi
    {κ : Type*} [Fintype κ] [Nonempty κ] (P : Measure ℝ) [IsProbabilityMeasure P]
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : κ ↦ P).real {x : κ → ℝ | ε < empiricalSupDiscrepancy P
      (Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ)) x} ≤
      2 * Real.exp (-2 * ε ^ 2 * (Fintype.card κ : ℝ)) :=
  empiricalSupDiscrepancy_real_Iic_dkw_massart
    (fun i ↦ measurable_pi_apply i)
    (fun i ↦ (measurePreserving_eval (fun _ : κ ↦ P) i).map_eq)
    (iIndepFun_pi (μ := fun _ : κ ↦ P) fun _ ↦ aemeasurable_id) hε

end DKWMassart

end ProbabilityTheory
