module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Samuels' Functional, Prefix Bounds, and Two-Point Zero-Atom Reduction

This module develops the probabilistic foundations of Samuels' Chebyshev-type inequality for finite
sums of independent nonnegative random variables:
1. **Canonical definitions & universal independent-RV lower bound**: `ProbabilityTheory.samuelsInf`
   $P(\mu_1, \dots, \mu_l)$, subset and prefix products `ProbabilityTheory.samuelsQSubset` and
   `ProbabilityTheory.samuelsQ` $Q_t(\mu_1, \dots, \mu_l)$, `ProbabilityTheory.samuelsMinQ`,
   the canonical open conjecture `ProbabilityTheory.SamuelsConjecture` /
   `ProbabilityTheory.SamuelsConjectureFor`, and the universe-polymorphic lower bound
   `samuelsInf_le_measureReal_sum_lt_one` for arbitrary probability spaces and `iIndepFun` tuples.
2. **Two-point survival laws & upper bound**: explicit 2-point Borel probability measures
   `twoPointMeasure`, exact product survival expansion `measureReal_pi_twoPointMeasure_sum_lt`,
   and the upper bound `samuelsInf_le_samuelsQSubset` / `samuelsInf_le_samuelsMinQ`.
3. **Affine-product log-concavity, prefix attainment & equal-mean regime**: weighted AM-GM
   endpoint minimization, sorted prefix attainment `samuelsMinQ_le_samuelsQSubset`, equal-mean
   closed form `samuelsMinQ_const_eq` ($\min_{0 \le t < l} Q_t(x, \dots, x) = (1 - x)^l$ for
   $0 \le x \le \frac{1}{l + 1}$).
4. **General-to-zero-atom reduction**: unit-interval truncation, one-dimensional affine
   supporting-line reduction to 2-point laws on $[0, 1]$, and zero-atom rescaling with corner
   monotonicity (`samuelsMinQ_le_samuelsInf_of_zeroAtom`).

## Main declarations

- `ProbabilityTheory.samuelsInf`, `ProbabilityTheory.samuelsQSubset`,
  `ProbabilityTheory.samuelsQ`, `ProbabilityTheory.samuelsMinQ`: Samuels' infimum functional and
  subset/prefix target products.
- `ProbabilityTheory.SamuelsConjectureFor`, `ProbabilityTheory.SamuelsConjecture`: canonical open
  Samuels conjecture.
- `ProbabilityTheory.samuelsInf_le_measureReal_sum_lt_one`,
  `ProbabilityTheory.samuelsInf_le_samuelsQ`,
  `ProbabilityTheory.samuelsInf_le_samuelsMinQ`: universal lower bound on independent nonnegative
  sums and constructive 2-point upper bound.
- `ProbabilityTheory.samuelsMinQ_le_samuelsQSubset`,
  `ProbabilityTheory.samuelsMinQ_const_eq`: sorted prefix attainment and equal-mean formula.
- `ProbabilityTheory.zeroAtomSurvival`,
  `ProbabilityTheory.samuelsMinQ_le_samuelsInf_of_zeroAtom`: zero-atom Bernoulli survival
  polynomial and exact reduction of Samuels' lower bound to zero-atom laws.
-/

@[expose] public section

open Finset MeasureTheory ENNReal
open scoped BigOperators

namespace ProbabilityTheory

/-! ### 1. Samuels' functional, prefix products, and universal independent-RV bound -/

section Definitions

/-- **Samuels' infimum functional** $P(\mu_1, \dots, \mu_l)$: the infimum of
$\mathbb{P}(X_1 + \dots + X_l < 1)$ over all tuples of $l$ independent nonnegative integrable real
random variables with expectations $\mu_1, \dots, \mu_l$. -/
noncomputable def samuelsInf {l : ℕ} (μ : Fin l → ℝ) : ℝ :=
  sInf {p : ℝ | ∃ ν : Fin l → Measure ℝ,
    (∀ i, IsProbabilityMeasure (ν i)) ∧
    (∀ i, ν i (Set.Iio 0) = 0) ∧
    (∀ i, Integrable id (ν i)) ∧
    (∀ i, ∫ x, x ∂(ν i) = μ i) ∧
    (Measure.pi ν).real {x : Fin l → ℝ | ∑ i, x i < 1} = p}

/-- Subset form of Samuels' target product:
$Q_T(\mu) = \prod_{i \notin T} \left(1 - \frac{\mu_i}{1 - \sum_{j \in T} \mu_j}\right)$. -/
noncomputable def samuelsQSubset {l : ℕ} (μ : Fin l → ℝ) (T : Finset (Fin l)) : ℝ :=
  ∏ i ∈ univ \ T, (1 - μ i / (1 - ∑ j ∈ T, μ j))

lemma samuelsQSubset_def {l : ℕ} (μ : Fin l → ℝ) (T : Finset (Fin l)) :
    samuelsQSubset μ T = ∏ i ∈ univ \ T, (1 - μ i / (1 - ∑ j ∈ T, μ j)) := rfl

/-- Prefix form of Samuels' target product ($0 \le t < l$):
$Q_t(\mu_1, \dots, \mu_l) =
\prod_{i = t + 1}^l \left(1 - \frac{\mu_i}{1 - \sum_{j = 1}^t \mu_j}\right)$. -/
noncomputable def samuelsQ {l : ℕ} (μ : Fin l → ℝ) (t : ℕ) : ℝ :=
  samuelsQSubset μ (univ.filter fun j : Fin l ↦ j.1 < t)

lemma samuelsQ_def {l : ℕ} (μ : Fin l → ℝ) (t : ℕ) :
    samuelsQ μ t =
      ∏ i ∈ univ.filter (fun i : Fin l ↦ t ≤ i.1),
        (1 - μ i / (1 - ∑ j ∈ univ.filter (fun j : Fin l ↦ j.1 < t), μ j)) := by
  rw [samuelsQ, samuelsQSubset]
  congr 1; ext i
  simp only [mem_sdiff, mem_univ, true_and, mem_filter, not_lt]

/-- Minimum of $Q_t(\mu)$ over $0 \le t < l$ (`1` when $l = 0$). -/
noncomputable def samuelsMinQ {l : ℕ} (μ : Fin l → ℝ) : ℝ :=
  if h : ((range l).image (samuelsQ μ)).Nonempty then
    ((range l).image (samuelsQ μ)).min' h
  else 1

/-- Every candidate survival product `samuelsQ μ t` (`t < l`) upper-bounds `samuelsMinQ μ`. -/
theorem samuelsMinQ_le_samuelsQ {l : ℕ} (μ : Fin l → ℝ) {t : ℕ} (ht : t < l) :
    samuelsMinQ μ ≤ samuelsQ μ t := by
  have hne : ((range l).image (samuelsQ μ)).Nonempty :=
    ⟨samuelsQ μ t, mem_image_of_mem _ (mem_range.mpr ht)⟩
  unfold samuelsMinQ
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  exact min'_le _ _ (mem_image_of_mem _ (mem_range.mpr ht))

theorem le_samuelsMinQ_iff {l : ℕ} (hl : 1 ≤ l) {μ : Fin l → ℝ} {c : ℝ} :
    c ≤ samuelsMinQ μ ↔ ∀ t < l, c ≤ samuelsQ μ t := by
  have hne : ((range l).image (samuelsQ μ)).Nonempty :=
    (nonempty_range_iff.mpr (by omega)).image _
  unfold samuelsMinQ
  rw [dite_eq_left_of_eq_true (eq_true hne), le_min'_iff]
  simp only [mem_image, mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- For `1 ≤ l`, `samuelsMinQ μ` is attained at some index `t < l`. -/
theorem exists_lt_and_samuelsQ_eq_samuelsMinQ {l : ℕ} (hl : 1 ≤ l) (μ : Fin l → ℝ) :
    ∃ t < l, samuelsQ μ t = samuelsMinQ μ := by
  have hne : ((range l).image (samuelsQ μ)).Nonempty :=
    (nonempty_range_iff.mpr (by omega)).image _
  unfold samuelsMinQ
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  rcases mem_image.mp (min'_mem _ hne) with ⟨t, ht, hEq⟩
  exact ⟨t, mem_range.mp ht, hEq⟩

/-- **Samuels' Conjecture** at a specific mean vector `μ : Fin l → ℝ`:
$P(\mu_1, \dots, \mu_l) = \min_{0 \le t < l} Q_t(\mu_1, \dots, \mu_l)$. -/
def SamuelsConjectureFor {l : ℕ} (μ : Fin l → ℝ) : Prop :=
  samuelsInf μ = samuelsMinQ μ

lemma samuelsConjectureFor_def {l : ℕ} (μ : Fin l → ℝ) :
    SamuelsConjectureFor μ ↔ samuelsInf μ = samuelsMinQ μ := Iff.rfl

/-- Global **Samuels' Conjecture**: holds for all $l \ge 1$ and all admissible mean vectors
$0 \le \mu_1 \le \dots \le \mu_l$ with $\sum_{i = 1}^l \mu_i < 1$. -/
def SamuelsConjecture : Prop :=
  ∀ (l : ℕ) (μ : Fin l → ℝ),
    1 ≤ l → (∀ i, 0 ≤ μ i) → Monotone μ → ∑ i, μ i < 1 → SamuelsConjectureFor μ

lemma samuelsConjecture_def :
    SamuelsConjecture ↔
      ∀ (l : ℕ) (μ : Fin l → ℝ),
        1 ≤ l → (∀ i, 0 ≤ μ i) → Monotone μ → ∑ i, μ i < 1 → SamuelsConjectureFor μ := Iff.rfl

private lemma bddBelow_samuelsInf_set {l : ℕ} (μ : Fin l → ℝ) :
    BddBelow {p : ℝ | ∃ ν : Fin l → Measure ℝ,
      (∀ i, IsProbabilityMeasure (ν i)) ∧
      (∀ i, ν i (Set.Iio 0) = 0) ∧
      (∀ i, Integrable id (ν i)) ∧
      (∀ i, ∫ x, x ∂(ν i) = μ i) ∧
      (Measure.pi ν).real {x : Fin l → ℝ | ∑ i, x i < 1} = p} :=
  ⟨0, fun _ ⟨_, _, _, _, _, hEq⟩ ↦ hEq ▸ measureReal_nonneg⟩

private lemma measurableSet_sum_lt {l : ℕ} (B : ℝ) :
    MeasurableSet {x : Fin l → ℝ | ∑ i, x i < B} :=
  measurableSet_lt (Finset.measurable_sum univ fun i _ ↦ measurable_pi_apply i) measurable_const

/-- **Universal Independent-Sum Lower Bound**: on any probability space `(Ω, P)` in any universe,
if `X : Fin l → Ω → ℝ` is a mutually independent tuple of a.e.-nonnegative integrable random
variables with expectations `μ i`, then `samuelsInf μ ≤ P.real {ω | ∑ i, X i ω < 1}`. -/
theorem samuelsInf_le_measureReal_sum_lt_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {l : ℕ} {μ : Fin l → ℝ} {X : Fin l → Ω → ℝ}
    (hmeas : ∀ i, AEMeasurable (X i) P) (hindep : iIndepFun X P)
    (hnn : ∀ i, 0 ≤ᵐ[P] X i) (hint : ∀ i, Integrable (X i) P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = μ i) :
    samuelsInf μ ≤ P.real {ω | ∑ i, X i ω < 1} := by
  let ν : Fin l → Measure ℝ := fun i ↦ P.map (X i)
  have hprob : ∀ i, IsProbabilityMeasure (ν i) := fun _ ↦ inferInstance
  have hsupp : ∀ i, ν i (Set.Iio 0) = 0 := fun i ↦ by
    rw [Measure.map_apply_of_aemeasurable (hmeas i) measurableSet_Iio]
    have hpre : X i ⁻¹' Set.Iio (0 : ℝ) = {ω | ¬ 0 ≤ X i ω} := by ext ω; simp
    rw [hpre]
    exact ae_iff.mp (hnn i)
  have hint_id : ∀ i, Integrable id (ν i) := fun i ↦
    (integrable_map_measure aestronglyMeasurable_id (hmeas i)).mpr (hint i)
  have hexp : ∀ i, ∫ x, x ∂(ν i) = μ i := fun i ↦ by
    dsimp only [ν]
    have h := integral_map (hmeas i) aestronglyMeasurable_id
    simpa using h.trans (hmean i)
  have hmap_pi : P.map (fun ω i ↦ X i ω) = Measure.pi ν := hindep.map_fun_eq_pi_map hmeas
  have hmeas_vec : AEMeasurable (fun ω i ↦ X i ω) P := AEMeasurable.of_eval hmeas
  have hEq : (Measure.pi ν).real {x : Fin l → ℝ | ∑ i, x i < 1} =
      P.real {ω | ∑ i, X i ω < 1} := by
    rw [← hmap_pi, measureReal_def,
      Measure.map_apply_of_aemeasurable hmeas_vec (measurableSet_sum_lt 1), measureReal_def]
    rfl
  exact csInf_le (bddBelow_samuelsInf_set μ) ⟨ν, hprob, hsupp, hint_id, hexp, hEq⟩

end Definitions

/-! ### 2. Two-point Borel laws, product survival expansion, and upper bound -/

section TwoPointMeasures

/-- Two-point Borel measure `(1 - p) δ_u + p δ_w` on `ℝ`. -/
noncomputable def twoPointMeasure (p u w : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • Measure.dirac u + ENNReal.ofReal p • Measure.dirac w

private lemma isProbabilityMeasure_twoPointMeasure {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (u w : ℝ) : IsProbabilityMeasure (twoPointMeasure p u w) := by
  constructor
  simp only [twoPointMeasure, add_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hp.2) hp.1, sub_add_cancel, ENNReal.ofReal_one]

private lemma twoPointMeasure_Iio_zero {p u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) :
    twoPointMeasure p u w (Set.Iio 0) = 0 := by
  simp [twoPointMeasure, Measure.dirac_apply' _ measurableSet_Iio, hu, hw]

private lemma integrable_twoPointMeasure {f : ℝ → ℝ} (p u w : ℝ) :
    Integrable f (twoPointMeasure p u w) := by
  refine Integrable.add_measure ?_ ?_
  · exact (integrable_dirac (a := u) eNorm_lt_top).smul_measure ENNReal.ofReal_lt_top.ne
  · exact (integrable_dirac (a := w) eNorm_lt_top).smul_measure ENNReal.ofReal_lt_top.ne

private lemma integral_twoPointMeasure (f : ℝ → ℝ) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (u w : ℝ) :
    ∫ x, f x ∂(twoPointMeasure p u w) = (1 - p) * f u + p * f w := by
  have h1 : Integrable f (ENNReal.ofReal (1 - p) • Measure.dirac u) :=
    (integrable_dirac (a := u) eNorm_lt_top).smul_measure ENNReal.ofReal_lt_top.ne
  have h2 : Integrable f (ENNReal.ofReal p • Measure.dirac w) :=
    (integrable_dirac (a := w) eNorm_lt_top).smul_measure ENNReal.ofReal_lt_top.ne
  rw [twoPointMeasure, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2), ENNReal.toReal_ofReal hp.1]

/-- Single-coordinate Fubini disintegration of `(Measure.pi ν).real {x | ∑ r, x r < B}` along
coordinate `i : Fin (n + 1)`. -/
private lemma measureReal_pi_sum_lt_eq_integral_succAbove {n : ℕ}
    (ν : Fin (n + 1) → Measure ℝ) [∀ r, IsProbabilityMeasure (ν r)]
    (i : Fin (n + 1)) (B : ℝ) :
    (Measure.pi ν).real {x : Fin (n + 1) → ℝ | ∑ r, x r < B} =
      ∫ t, (Measure.pi fun j : Fin n ↦ ν (i.succAbove j)).real
        {y : Fin n → ℝ | t + ∑ j, y j < B} ∂(ν i) := by
  let ν' : Measure (Fin n → ℝ) := Measure.pi fun j : Fin n ↦ ν (i.succAbove j)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  have hmp := measurePreserving_piFinSuccAbove ν i
  let E_prod : Set (ℝ × (Fin n → ℝ)) := {p | p.1 + ∑ j, p.2 j < B}
  have hE_meas : MeasurableSet E_prod :=
    measurableSet_lt (measurable_fst.add
      (Finset.measurable_sum univ fun j _ ↦ (measurable_pi_apply j).comp measurable_snd))
      measurable_const
  have hpre : e ⁻¹' E_prod = {x : Fin (n + 1) → ℝ | ∑ r, x r < B} := by
    ext x
    change ((Fin.insertNthEquiv (fun _ ↦ ℝ) i).symm x).1 +
        ∑ j, ((Fin.insertNthEquiv (fun _ ↦ ℝ) i).symm x).2 j < B ↔
      ∑ r, x r < B
    rw [Fin.insertNthEquiv_symm_apply, Fin.sum_univ_succAbove _ i]
    rfl
  have hpi_eq : Measure.pi ν {x : Fin (n + 1) → ℝ | ∑ r, x r < B} = ((ν i).prod ν') E_prod := by
    rw [← hpre, ← hmp.measure_preimage hE_meas.nullMeasurableSet]
  have hanti : Antitone (fun t : ℝ ↦ ν' (Prod.mk t ⁻¹' E_prod)) := fun t₁ t₂ hle ↦
    measure_mono fun y (hy : t₂ + ∑ j, y j < B) ↦ (by linarith : t₁ + ∑ j, y j < B)
  rw [measureReal_def, hpi_eq, Measure.prod_apply hE_meas,
    ← integral_toReal hanti.measurable.aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
  rfl

/-- Exact product survival probability of `l` independent 2-point measures. -/
theorem measureReal_pi_twoPointMeasure_sum_lt {l : ℕ}
    (p u w : Fin l → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (B : ℝ) :
    (Measure.pi fun i ↦ twoPointMeasure (p i) (u i) (w i)).real
        {x : Fin l → ℝ | ∑ i, x i < B} =
      ∑ S : Finset (Fin l),
        if ∑ i ∈ S, w i + ∑ i ∈ univ \ S, u i < B then
          (∏ i ∈ S, p i) * (∏ i ∈ univ \ S, (1 - p i))
        else 0 := by
  classical
  induction l generalizing B with
  | zero =>
      have hprob : ∀ i : Fin 0, IsProbabilityMeasure (twoPointMeasure (p i) (u i) (w i)) :=
        fun i ↦ Fin.elim0 i
      have huniv0 : (univ : Finset (Finset (Fin 0))) = {∅} := by
        ext S; exact ⟨fun _ ↦ mem_singleton.mpr (eq_empty_of_isEmpty S), fun _ ↦ mem_univ S⟩
      by_cases hB : (0 : ℝ) < B
      · have hset : {x : Fin 0 → ℝ | ∑ i, x i < B} = Set.univ := by ext x; simp [hB]
        rw [hset, probReal_univ, huniv0, sum_singleton]
        simp [hB]
      · have hset : {x : Fin 0 → ℝ | ∑ i, x i < B} = ∅ := by ext x; simp [hB]
        rw [hset, measureReal_empty, huniv0, sum_singleton]
        simp [hB]
  | succ n ih =>
      let ν : Fin (n + 1) → Measure ℝ := fun i ↦ twoPointMeasure (p i) (u i) (w i)
      have hprob : ∀ i, IsProbabilityMeasure (ν i) :=
        fun i ↦ isProbabilityMeasure_twoPointMeasure (hp i) (u i) (w i)
      rw [measureReal_pi_sum_lt_eq_integral_succAbove ν 0 B]
      let f : ℝ → ℝ := fun t ↦
        (Measure.pi fun j : Fin n ↦ ν (Fin.succ j)).real {y : Fin n → ℝ | t + ∑ j, y j < B}
      change ∫ t, f t ∂(twoPointMeasure (p 0) (u 0) (w 0)) = _
      rw [integral_twoPointMeasure f (hp 0) (u 0) (w 0)]
      have hf_eval : ∀ t : ℝ, f t =
          (Measure.pi fun j : Fin n ↦
            twoPointMeasure (p (Fin.succ j)) (u (Fin.succ j)) (w (Fin.succ j))).real
            {y : Fin n → ℝ | ∑ j, y j < B - t} := fun t ↦ by
        dsimp only [f, ν]
        congr 1; ext y
        change t + ∑ j, y j < B ↔ ∑ j, y j < B - t
        constructor <;> intro h <;> linarith
      rw [hf_eval (u 0), hf_eval (w 0),
        ih (fun j ↦ p (Fin.succ j)) (fun j ↦ u (Fin.succ j)) (fun j ↦ w (Fin.succ j))
          (fun j ↦ hp (Fin.succ j)) (B - u 0),
        ih (fun j ↦ p (Fin.succ j)) (fun j ↦ u (Fin.succ j)) (fun j ↦ w (Fin.succ j))
          (fun j ↦ hp (Fin.succ j)) (B - w 0),
        mul_sum, mul_sum]
      let term (S : Finset (Fin (n + 1))) : ℝ :=
        if ∑ i ∈ S, w i + ∑ i ∈ univ \ S, u i < B then
          (∏ i ∈ S, p i) * (∏ i ∈ univ \ S, (1 - p i))
        else 0
      change _ = ∑ S : Finset (Fin (n + 1)), term S
      rw [← sum_filter_add_sum_filter_not univ (0 ∉ ·) term]
      congr 1
      · refine sum_bij (fun T _ ↦ T.map (Fin.succEmb n))
          (fun T _ ↦ mem_filter.mpr ⟨mem_univ _, by simp⟩)
          (fun _ _ _ _ hEq ↦ map_injective (Fin.succEmb n) hEq)
          (fun S hS ↦ ?_) (fun T _ ↦ ?_)
        · have h0notS := (mem_filter.mp hS).2
          let T : Finset (Fin n) := univ.filter fun j ↦ Fin.succ j ∈ S
          refine ⟨T, mem_univ T, ?_⟩
          ext r; cases r using Fin.cases with
          | zero => simp [h0notS]
          | succ j => simp [T]
        · dsimp only [term]
          have hsdiff : (univ : Finset (Fin (n + 1))) \ T.map (Fin.succEmb n) =
              insert 0 ((univ \ T).map (Fin.succEmb n)) := by
            ext r; cases r using Fin.cases <;> simp
          have h0not : (0 : Fin (n + 1)) ∉ (univ \ T).map (Fin.succEmb n) := by simp
          have hcond_iff : (∑ j ∈ T, w (Fin.succ j)) + ∑ j ∈ univ \ T, u (Fin.succ j) < B - u 0 ↔
              (∑ i ∈ T.map (Fin.succEmb n), w i) +
                ∑ i ∈ univ \ T.map (Fin.succEmb n), u i < B := by
            rw [sum_map, hsdiff, sum_insert h0not, sum_map]
            change (∑ j ∈ T, w (Fin.succ j)) + ∑ j ∈ univ \ T, u (Fin.succ j) < B - u 0 ↔
              (∑ j ∈ T, w (Fin.succ j)) + (u 0 + ∑ j ∈ univ \ T, u (Fin.succ j)) < B
            constructor <;> intro h <;> linarith
          by_cases h1 : (∑ j ∈ T, w (Fin.succ j)) + ∑ j ∈ univ \ T, u (Fin.succ j) < B - u 0
          · have h2 := hcond_iff.mp h1
            simp only [h1, h2, ↓reduceIte]
            rw [prod_map, hsdiff, prod_insert h0not, prod_map]
            change (1 - p 0) * ((∏ j ∈ T, p (Fin.succ j)) * ∏ j ∈ univ \ T, (1 - p (Fin.succ j))) =
              (∏ j ∈ T, p (Fin.succ j)) * ((1 - p 0) * ∏ j ∈ univ \ T, (1 - p (Fin.succ j)))
            ring
          · have h2 : ¬ ((∑ i ∈ T.map (Fin.succEmb n), w i) +
                ∑ i ∈ univ \ T.map (Fin.succEmb n), u i < B) := fun h ↦ h1 (hcond_iff.mpr h)
            simp only [h1, h2, ↓reduceIte, mul_zero]
      · refine sum_bij (fun T _ ↦ insert 0 (T.map (Fin.succEmb n)))
          (fun T _ ↦ mem_filter.mpr ⟨mem_univ _, not_not.mpr (mem_insert_self 0 _)⟩)
          (fun T₁ _ T₂ _ hEq ↦ by
            ext j
            have h := congrArg (fun S ↦ Fin.succ j ∈ S) hEq
            simpa using h)
          (fun S hS ↦ ?_) (fun T _ ↦ ?_)
        · have h0S : 0 ∈ S := of_not_not (mem_filter.mp hS).2
          let T : Finset (Fin n) := univ.filter fun j ↦ Fin.succ j ∈ S
          refine ⟨T, mem_univ T, ?_⟩
          ext r; cases r using Fin.cases with
          | zero => simp [h0S]
          | succ j => simp [T]
        · dsimp only [term]
          have h0not : (0 : Fin (n + 1)) ∉ T.map (Fin.succEmb n) := by simp
          have hsdiff : (univ : Finset (Fin (n + 1))) \ insert 0 (T.map (Fin.succEmb n)) =
              (univ \ T).map (Fin.succEmb n) := by
            ext r; cases r using Fin.cases <;> simp
          have hcond_iff : (∑ j ∈ T, w (Fin.succ j)) + ∑ j ∈ univ \ T, u (Fin.succ j) < B - w 0 ↔
              (∑ i ∈ insert 0 (T.map (Fin.succEmb n)), w i) +
                ∑ i ∈ univ \ insert 0 (T.map (Fin.succEmb n)), u i < B := by
            rw [sum_insert h0not, sum_map, hsdiff, sum_map]
            change (∑ j ∈ T, w (Fin.succ j)) + ∑ j ∈ univ \ T, u (Fin.succ j) < B - w 0 ↔
              (w 0 + ∑ j ∈ T, w (Fin.succ j)) + ∑ j ∈ univ \ T, u (Fin.succ j) < B
            constructor <;> intro h <;> linarith
          by_cases h1 : (∑ j ∈ T, w (Fin.succ j)) + ∑ j ∈ univ \ T, u (Fin.succ j) < B - w 0
          · have h2 := hcond_iff.mp h1
            simp only [h1, h2, ↓reduceIte]
            rw [prod_insert h0not, prod_map, hsdiff, prod_map]
            change p 0 * ((∏ j ∈ T, p (Fin.succ j)) * ∏ j ∈ univ \ T, (1 - p (Fin.succ j))) =
              (p 0 * ∏ j ∈ T, p (Fin.succ j)) * ∏ j ∈ univ \ T, (1 - p (Fin.succ j))
            ring
          · have h2 : ¬ ((∑ i ∈ insert 0 (T.map (Fin.succEmb n)), w i) +
                ∑ i ∈ univ \ insert 0 (T.map (Fin.succEmb n)), u i < B) :=
              fun h ↦ h1 (hcond_iff.mpr h)
            simp only [h1, h2, ↓reduceIte, mul_zero]

/-- **Constructive 2-Point Upper Bound**: for every proper subset `T ⊂ univ` (`#T < l`),
if `∀ i, 0 ≤ μ i` and `∑ i, μ i < 1`, then `samuelsInf μ ≤ samuelsQSubset μ T`. -/
theorem samuelsInf_le_samuelsQSubset {l : ℕ} {μ : Fin l → ℝ}
    (hnn : ∀ i, 0 ≤ μ i) (hsum : ∑ i, μ i < 1) {T : Finset (Fin l)} (hT : #T < l) :
    samuelsInf μ ≤ samuelsQSubset μ T := by
  classical
  let A : ℝ := 1 - ∑ j ∈ T, μ j
  have hsum_split : (∑ j ∈ T, μ j) + ∑ j ∈ univ \ T, μ j = ∑ i, μ i := by
    have h := sum_add_sum_compl T μ
    rwa [compl_eq_univ_sdiff] at h
  have hA_gt : ∀ i ∈ univ \ T, μ i < A := fun i hi ↦ by
    have hle : μ i ≤ ∑ j ∈ univ \ T, μ j := single_le_sum (fun j _ ↦ hnn j) hi
    dsimp only [A]; linarith
  have hcompl_ne : (univ \ T).Nonempty := by
    rw [sdiff_nonempty]
    intro huniv
    have hc := card_le_card huniv
    rw [card_univ, Fintype.card_fin] at hc; omega
  rcases hcompl_ne with ⟨i₀, hi₀⟩
  have hA_pos : 0 < A := (hnn i₀).trans_lt (hA_gt i₀ hi₀)
  let p : Fin l → ℝ := fun i ↦ if i ∈ T then 0 else μ i / A
  let u : Fin l → ℝ := fun i ↦ if i ∈ T then μ i else 0
  let w : Fin l → ℝ := fun i ↦ if i ∈ T then μ i else A
  have hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    dsimp only [p]
    split_ifs with hi
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨div_nonneg (hnn i) hA_pos.le,
        (div_le_one hA_pos).mpr (hA_gt i (mem_sdiff.mpr ⟨mem_univ i, hi⟩)).le⟩
  let ν : Fin l → Measure ℝ := fun i ↦ twoPointMeasure (p i) (u i) (w i)
  have hprob : ∀ i, IsProbabilityMeasure (ν i) :=
    fun i ↦ isProbabilityMeasure_twoPointMeasure (hp i) (u i) (w i)
  have hsupp : ∀ i, ν i (Set.Iio 0) = 0 := fun i ↦ by
    refine twoPointMeasure_Iio_zero ?_ ?_
    · dsimp only [u]; split_ifs <;> [exact hnn i; exact le_rfl]
    · dsimp only [w]; split_ifs <;> [exact hnn i; exact hA_pos.le]
  have hint : ∀ i, Integrable id (ν i) := fun i ↦ integrable_twoPointMeasure (p i) (u i) (w i)
  have hexp : ∀ i, ∫ x, x ∂(ν i) = μ i := fun i ↦ by
    dsimp only [ν]
    have h := integral_twoPointMeasure id (hp i) (u i) (w i)
    dsimp only [id, p, u, w] at h ⊢
    rw [h]
    split_ifs with hi
    · ring
    · simp only [mul_zero, zero_add, div_mul_cancel₀ _ hA_pos.ne']
  have heval : (Measure.pi ν).real {x : Fin l → ℝ | ∑ i, x i < 1} = samuelsQSubset μ T := by
    dsimp only [ν]
    rw [measureReal_pi_twoPointMeasure_sum_lt p u w hp 1]
    have hzero : ∀ S : Finset (Fin l), S ≠ ∅ →
        (if ∑ i ∈ S, w i + ∑ i ∈ univ \ S, u i < 1 then
          (∏ i ∈ S, p i) * (∏ i ∈ univ \ S, (1 - p i)) else 0) = 0 := by
      intro S hSne
      split_ifs with hcond
      · rcases nonempty_iff_ne_empty.mpr hSne with ⟨r, hrS⟩
        by_cases hrT : r ∈ T
        · have hp0 : p r = 0 := by dsimp only [p]; simp [hrT]
          rw [prod_eq_zero hrS hp0, zero_mul]
        · exfalso
          have hT_part : ∑ j ∈ T, μ j ≤ (∑ i ∈ S ∩ T, w i) + ∑ i ∈ (univ \ S) ∩ T, u i := by
            have hu_eq : ∀ i ∈ (univ \ S) ∩ T, u i = μ i := fun i hi ↦ by
              dsimp only [u]; simp [(mem_inter.mp hi).2]
            have hw_eq : ∀ i ∈ S ∩ T, w i = μ i := fun i hi ↦ by
              dsimp only [w]; simp [(mem_inter.mp hi).2]
            rw [sum_congr rfl hw_eq, sum_congr rfl hu_eq, ← sum_union
              (disjoint_sdiff_self_left.mono inter_subset_left inter_subset_left).symm]
            have hunion : (S ∩ T) ∪ ((univ \ S) ∩ T) = T := by
              ext x; simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
            rw [hunion]
          have hr_mem : r ∈ S \ T := mem_sdiff.mpr ⟨hrS, hrT⟩
          have hw_r : A ≤ ∑ i ∈ S \ T, w i := by
            have hwr : w r = A := by dsimp only [w]; simp [hrT]
            rw [← hwr]
            exact single_le_sum (fun i _ ↦ by
              dsimp only [w]; split_ifs <;> [exact hnn i; exact hA_pos.le]) hr_mem
          have hS_split : ∑ i ∈ S, w i = (∑ i ∈ S ∩ T, w i) + ∑ i ∈ S \ T, w i := by
            have hun : (S ∩ T) ∪ (S \ T) = S := by
              ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
            have hdisj : Disjoint (S ∩ T) (S \ T) := by
              rw [Finset.disjoint_left]
              intro x hx1 hx2; exact (mem_sdiff.mp hx2).2 (mem_inter.mp hx1).2
            conv_lhs => rw [← hun]
            exact sum_union hdisj
          have hu_ge : ∑ i ∈ (univ \ S) ∩ T, u i ≤ ∑ i ∈ univ \ S, u i :=
            sum_le_sum_of_subset_of_nonneg inter_subset_left fun i _ _ ↦ by
              dsimp only [u]; split_ifs <;> [exact hnn i; exact le_rfl]
          dsimp only [A] at hw_r; linarith
      · rfl
    rw [Fintype.sum_eq_single ∅ hzero]
    have hempty_lt : ∑ i ∈ (∅ : Finset (Fin l)), w i + ∑ i ∈ univ \ ∅, u i < 1 := by
      simp only [sum_empty, zero_add, sdiff_empty]
      have hsum_u : ∑ i : Fin l, u i = ∑ j ∈ T, μ j := by
        rw [← sum_filter_add_sum_filter_not univ (· ∈ T) u]
        have h1 : univ.filter (· ∈ T) = T := by ext i; simp
        have h2 : ∑ i ∈ T, u i = ∑ i ∈ T, μ i := sum_congr rfl fun i hi ↦ by
          dsimp only [u]; simp [hi]
        have h3 : ∑ i ∈ univ.filter (· ∉ T), u i = 0 := sum_eq_zero fun i hi ↦ by
          dsimp only [u]; simp [(mem_filter.mp hi).2]
        rw [h1, h2, h3, add_zero]
      rw [hsum_u]
      have : 0 ≤ ∑ j ∈ univ \ T, μ j := sum_nonneg fun j _ ↦ hnn j
      linarith
    simp only [hempty_lt, ↓reduceIte]
    simp only [prod_empty, one_mul, sdiff_empty, samuelsQSubset]
    rw [← prod_filter_mul_prod_filter_not univ (· ∈ T) (fun i ↦ 1 - p i)]
    have hp1 : ∏ i ∈ univ.filter (· ∈ T), (1 - p i) = 1 :=
      prod_eq_one fun i hi ↦ by dsimp only [p]; simp [(mem_filter.mp hi).2]
    have hfilt : univ.filter (· ∉ T) = univ \ T := by ext i; simp
    rw [hp1, one_mul, hfilt]
    exact prod_congr rfl fun i hi ↦ by dsimp only [p, A]; simp [(mem_sdiff.mp hi).2]
  exact csInf_le (bddBelow_samuelsInf_set μ) ⟨ν, hprob, hsupp, hint, hexp, heval⟩

/-- Prefix specialization: for `∀ i, 0 ≤ μ i`, `∑ i, μ i < 1`, and `t < l`,
`samuelsInf μ ≤ samuelsQ μ t`. -/
theorem samuelsInf_le_samuelsQ {l : ℕ} {μ : Fin l → ℝ}
    (hnn : ∀ i, 0 ≤ μ i) (hsum : ∑ i, μ i < 1) {t : ℕ} (ht : t < l) :
    samuelsInf μ ≤ samuelsQ μ t := by
  refine samuelsInf_le_samuelsQSubset hnn hsum ?_
  have hbij : #(univ.filter fun j : Fin l ↦ j.1 < t) = #(range t) := by
    refine card_bij (fun j _ ↦ j.1) (fun j hj ↦ mem_range.mpr (mem_filter.mp hj).2)
      (fun j₁ _ j₂ _ h ↦ Fin.ext h) fun m hm ↦ ?_
    have hmt : m < t := mem_range.mp hm
    exact ⟨⟨m, hmt.trans ht⟩, mem_filter.mpr ⟨mem_univ _, hmt⟩, rfl⟩
  rw [hbij, card_range]; exact ht

/-- For `1 ≤ l`, `∀ i, 0 ≤ μ i`, and `∑ i, μ i < 1`, `samuelsInf μ ≤ samuelsMinQ μ`. -/
theorem samuelsInf_le_samuelsMinQ {l : ℕ} (hl : 1 ≤ l) {μ : Fin l → ℝ}
    (hnn : ∀ i, 0 ≤ μ i) (hsum : ∑ i, μ i < 1) :
    samuelsInf μ ≤ samuelsMinQ μ := by
  rcases exists_lt_and_samuelsQ_eq_samuelsMinQ hl μ with ⟨t, ht, hEq⟩
  rw [← hEq]; exact samuelsInf_le_samuelsQ hnn hsum ht

end TwoPointMeasures

/-! ### 3. Affine-product log-concavity, prefix attainment, and equal-mean regime -/

section PrefixAndEqualMean

private lemma affine_prod_ge_min_endpoints {ι : Type*} (R : Finset ι) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (d : ι → ℝ) {w₁ w w₂ : ℝ} (hw₁ : 0 ≤ w₁) (h1 : w₁ ≤ w) (h2 : w ≤ w₂)
    (hd1 : ∀ j ∈ R, 0 ≤ 1 - d j * w₁) (hd2 : ∀ j ∈ R, 0 ≤ 1 - d j * w₂) :
    min (c₀ * w₁ * ∏ j ∈ R, (1 - d j * w₁)) (c₀ * w₂ * ∏ j ∈ R, (1 - d j * w₂)) ≤
      c₀ * w * ∏ j ∈ R, (1 - d j * w) := by
  by_cases hw_eq : w₁ = w₂
  · have hw' : w = w₁ := le_antisymm (h2.trans_eq hw_eq.symm) h1
    subst hw_eq hw'; exact min_le_left _ _
  · have hw_lt : w₁ < w₂ := lt_of_le_of_ne (h1.trans h2) hw_eq
    let θ : ℝ := (w - w₁) / (w₂ - w₁)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr h1) (sub_pos.mpr hw_lt).le
    have hθ1 : 0 ≤ 1 - θ := by
      have : θ ≤ 1 := (div_le_one (sub_pos.mpr hw_lt)).mpr (sub_le_sub_right h2 w₁)
      linarith
    have hsum_θ : (1 - θ) + θ = 1 := sub_add_cancel 1 θ
    have hw_conv : (1 - θ) * w₁ + θ * w₂ = w := by
      dsimp only [θ]
      have hne : w₂ - w₁ ≠ 0 := (sub_pos.mpr hw_lt).ne'
      field_simp; ring
    have h0_amgm : (c₀ * w₁) ^ (1 - θ) * (c₀ * w₂) ^ θ ≤ c₀ * w := by
      calc (c₀ * w₁) ^ (1 - θ) * (c₀ * w₂) ^ θ
          ≤ (1 - θ) * (c₀ * w₁) + θ * (c₀ * w₂) :=
            Real.geom_mean_le_arith_mean2_weighted hθ1 hθ0
              (mul_nonneg hc₀ hw₁) (mul_nonneg hc₀ (hw₁.trans hw_lt.le)) hsum_θ
        _ = c₀ * ((1 - θ) * w₁ + θ * w₂) := by ring
        _ = c₀ * w := by rw [hw_conv]
    have hprod_amgm : (∏ j ∈ R, (1 - d j * w₁)) ^ (1 - θ) * (∏ j ∈ R, (1 - d j * w₂)) ^ θ ≤
        ∏ j ∈ R, (1 - d j * w) := by
      rw [← Real.finsetProd_rpow _ _ hd1, ← Real.finsetProd_rpow _ _ hd2, ← prod_mul_distrib]
      have hprod_le : ∀ (S : Finset ι), (∀ j ∈ S, 0 ≤ 1 - d j * w₁) →
          (∀ j ∈ S, 0 ≤ 1 - d j * w₂) →
          (∀ j ∈ S, (1 - d j * w₁) ^ (1 - θ) * (1 - d j * w₂) ^ θ ≤ 1 - d j * w) →
          ∏ j ∈ S, ((1 - d j * w₁) ^ (1 - θ) * (1 - d j * w₂) ^ θ) ≤ ∏ j ∈ S, (1 - d j * w) := by
        classical
        intro S
        induction S using Finset.induction_on with
        | empty => intros; simp
        | insert a S haS ih =>
            intro h1S h2S hleS
            rw [prod_insert haS, prod_insert haS]
            have ha0 : 0 ≤ (1 - d a * w₁) ^ (1 - θ) * (1 - d a * w₂) ^ θ :=
              mul_nonneg (Real.rpow_nonneg (h1S a (mem_insert_self a S)) _)
                (Real.rpow_nonneg (h2S a (mem_insert_self a S)) _)
            have hS0 : 0 ≤ ∏ j ∈ S, ((1 - d j * w₁) ^ (1 - θ) * (1 - d j * w₂) ^ θ) :=
              prod_nonneg fun j hj ↦ mul_nonneg
                (Real.rpow_nonneg (h1S j (mem_insert_of_mem hj)) _)
                (Real.rpow_nonneg (h2S j (mem_insert_of_mem hj)) _)
            have ha_le := hleS a (mem_insert_self a S)
            exact mul_le_mul ha_le
              (ih (fun j hj ↦ h1S j (mem_insert_of_mem hj))
                (fun j hj ↦ h2S j (mem_insert_of_mem hj))
                (fun j hj ↦ hleS j (mem_insert_of_mem hj)))
              hS0 (ha0.trans ha_le)
      refine hprod_le R hd1 hd2 fun j hj ↦ ?_
      calc (1 - d j * w₁) ^ (1 - θ) * (1 - d j * w₂) ^ θ
          ≤ (1 - θ) * (1 - d j * w₁) + θ * (1 - d j * w₂) :=
            Real.geom_mean_le_arith_mean2_weighted hθ1 hθ0 (hd1 j hj) (hd2 j hj) hsum_θ
        _ = 1 - d j * ((1 - θ) * w₁ + θ * w₂) := by ring
        _ = 1 - d j * w := by rw [hw_conv]
    let F₁ := c₀ * w₁ * ∏ j ∈ R, (1 - d j * w₁)
    let F₂ := c₀ * w₂ * ∏ j ∈ R, (1 - d j * w₂)
    have hF₁_nn : 0 ≤ F₁ := mul_nonneg (mul_nonneg hc₀ hw₁) (prod_nonneg hd1)
    have hF₂_nn : 0 ≤ F₂ := mul_nonneg (mul_nonneg hc₀ (hw₁.trans hw_lt.le)) (prod_nonneg hd2)
    have hM_nn : 0 ≤ min F₁ F₂ := le_min hF₁_nn hF₂_nn
    calc min F₁ F₂
        = (min F₁ F₂) ^ ((1 - θ) + θ) := by rw [hsum_θ, Real.rpow_one]
      _ = (min F₁ F₂) ^ (1 - θ) * (min F₁ F₂) ^ θ := Real.rpow_add_of_nonneg hM_nn hθ1 hθ0
      _ ≤ F₁ ^ (1 - θ) * F₂ ^ θ :=
          mul_le_mul (Real.rpow_le_rpow hM_nn (min_le_left _ _) hθ1)
            (Real.rpow_le_rpow hM_nn (min_le_right _ _) hθ0)
            (Real.rpow_nonneg hM_nn _) (Real.rpow_nonneg hF₁_nn _)
      _ = ((c₀ * w₁) ^ (1 - θ) * (c₀ * w₂) ^ θ) *
            ((∏ j ∈ R, (1 - d j * w₁)) ^ (1 - θ) * (∏ j ∈ R, (1 - d j * w₂)) ^ θ) := by
          dsimp only [F₁, F₂]
          rw [Real.mul_rpow (mul_nonneg hc₀ hw₁) (prod_nonneg hd1),
            Real.mul_rpow (mul_nonneg hc₀ (hw₁.trans hw_lt.le)) (prod_nonneg hd2)]
          ring
      _ ≤ (c₀ * w) * ∏ j ∈ R, (1 - d j * w) :=
          mul_le_mul h0_amgm hprod_amgm
            (mul_nonneg (Real.rpow_nonneg (prod_nonneg hd1) _)
              (Real.rpow_nonneg (prod_nonneg hd2) _))
            (mul_nonneg hc₀ (hw₁.trans h1))

private lemma samuelsQSubset_swap_or_insert_le {l : ℕ} {μ : Fin l → ℝ}
    (hnn : ∀ i, 0 ≤ μ i) (hsum : ∑ i, μ i < 1) {S : Finset (Fin l)}
    {a b : Fin l} (haS : a ∉ S) (hbS : b ∈ S) (hab_ne : a ≠ b) (hμab : μ a ≤ μ b) :
    samuelsQSubset μ (insert a (S.erase b)) ≤ samuelsQSubset μ S ∨
      (#(insert a S) < l ∧ samuelsQSubset μ (insert a S) ≤ samuelsQSubset μ S) := by
  let T₀ := S.erase b
  have haT₀ : a ∉ T₀ := fun h ↦ haS (mem_of_mem_erase h)
  have hbT₀ : b ∉ T₀ := notMem_erase b S
  let S_a := insert a T₀
  let S₀_val : ℝ := 1 - ∑ j ∈ T₀, μ j
  let R : Finset (Fin l) := univ \ insert a S
  have hsum_all : (∑ j ∈ T₀, μ j) + μ a + μ b + ∑ j ∈ R, μ j = ∑ i, μ i := by
    have hpart : insert a S = insert a (insert b T₀) := by rw [insert_erase hbS]
    have hsum_ins : ∑ j ∈ insert a S, μ j = μ a + μ b + ∑ j ∈ T₀, μ j := by
      rw [hpart, sum_insert (by simp [hab_ne, haT₀]), sum_insert hbT₀]; ring
    have hsc := sum_add_sum_compl (insert a S) μ
    rw [compl_eq_univ_sdiff] at hsc; dsimp only [R]; linarith
  have hc₀_pos : 0 < S₀_val - μ a - μ b := by
    have hR_nn : 0 ≤ ∑ j ∈ R, μ j := sum_nonneg fun j _ ↦ hnn j
    dsimp only [S₀_val]; linarith
  have hden_a : 0 < S₀_val - μ a := by have := hnn b; linarith
  have hden_b : 0 < S₀_val - μ b := by have := hnn a; linarith
  have hQ_Sa : samuelsQSubset μ S_a =
      (S₀_val - μ a - μ b) * (1 / (S₀_val - μ a)) *
        ∏ j ∈ R, (1 - μ j * (1 / (S₀_val - μ a))) := by
    rw [samuelsQSubset]
    have hcompl : univ \ S_a = insert b R := by
      ext x; simp only [S_a, T₀, R, mem_sdiff, mem_univ, true_and, mem_insert, mem_erase]
      by_cases hxb : x = b
      · rw [hxb]; simp [hab_ne.symm]
      · by_cases hxa : x = a <;> simp [hxa, hxb, hab_ne]
    have hbR : b ∉ R := by simp [R, hbS]
    have hsum_Sa : 1 - ∑ j ∈ S_a, μ j = S₀_val - μ a := by
      dsimp only [S_a, S₀_val]; rw [sum_insert haT₀]; ring
    rw [hcompl, prod_insert hbR, hsum_Sa]
    have h1 : 1 - μ b / (S₀_val - μ a) = (S₀_val - μ a - μ b) * (1 / (S₀_val - μ a)) := by
      field_simp
    rw [h1]; congr 1; exact prod_congr rfl fun j _ ↦ by ring
  have hQ_Sb : samuelsQSubset μ S =
      (S₀_val - μ a - μ b) * (1 / (S₀_val - μ b)) *
        ∏ j ∈ R, (1 - μ j * (1 / (S₀_val - μ b))) := by
    rw [samuelsQSubset]
    have hcompl : univ \ S = insert a R := by
      ext x; simp only [R, mem_sdiff, mem_univ, true_and, mem_insert]
      by_cases hxa : x = a <;> simp [hxa, haS]
    have haR : a ∉ R := by simp [R]
    have hsum_Sb : 1 - ∑ j ∈ S, μ j = S₀_val - μ b := by
      dsimp only [S₀_val]; conv_lhs => rw [← insert_erase hbS]
      rw [sum_insert hbT₀]; ring
    rw [hcompl, prod_insert haR, hsum_Sb]
    have h1 : 1 - μ a / (S₀_val - μ b) = (S₀_val - μ a - μ b) * (1 / (S₀_val - μ b)) := by
      field_simp; ring
    rw [h1]; congr 1; exact prod_congr rfl fun j _ ↦ by ring
  by_cases hR_empty : R = ∅
  · left
    rw [hQ_Sa, hQ_Sb, hR_empty, prod_empty, prod_empty, mul_one, mul_one]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hden_b (by linarith)) hc₀_pos.le
  · let S_ab := insert a S
    have hSab_lt : #S_ab < l := by
      rcases nonempty_iff_ne_empty.mpr hR_empty with ⟨x, hxR⟩
      have hsub : S_ab ⊆ univ.erase x := fun y hy ↦
        mem_erase.mpr ⟨fun hEq ↦ (mem_sdiff.mp (hEq ▸ hxR)).2 hy, mem_univ y⟩
      have hc := card_le_card hsub
      have hl_pos : 0 < l := x.pos
      have hc1 := Fintype.card_fin l
      rw [card_erase_of_mem (mem_univ x), card_univ, hc1] at hc
      omega
    have hQ_Sab : samuelsQSubset μ S_ab =
        (S₀_val - μ a - μ b) * (1 / (S₀_val - μ a - μ b)) *
          ∏ j ∈ R, (1 - μ j * (1 / (S₀_val - μ a - μ b))) := by
      rw [samuelsQSubset]
      have hsum_Sab : 1 - ∑ j ∈ S_ab, μ j = S₀_val - μ a - μ b := by
        dsimp only [S_ab, S₀_val]
        rw [sum_insert haS, ← insert_erase hbS, sum_insert hbT₀]; ring
      rw [mul_one_div_cancel hc₀_pos.ne', one_mul]
      change ∏ j ∈ R, (1 - μ j / (1 - ∑ k ∈ S_ab, μ k)) = _
      rw [hsum_Sab]; exact prod_congr rfl fun j _ ↦ by ring
    have hmin := affine_prod_ge_min_endpoints R hc₀_pos.le μ
      (one_div_nonneg.mpr hden_a.le)
      (one_div_le_one_div_of_le hden_b (by linarith))
      (one_div_le_one_div_of_le hc₀_pos (by have := hnn a; linarith))
      (fun j hj ↦ by
        have hj_le : μ j ≤ ∑ k ∈ R, μ k := single_le_sum (fun k _ ↦ hnn k) hj
        have hlt : μ j < S₀_val - μ a := by have := hnn b; dsimp only [S₀_val]; linarith
        have : μ j * (1 / (S₀_val - μ a)) ≤ 1 := by
          rw [mul_one_div]; exact (div_le_one hden_a).mpr hlt.le
        linarith)
      (fun j hj ↦ by
        have hj_le : μ j ≤ ∑ k ∈ R, μ k := single_le_sum (fun k _ ↦ hnn k) hj
        have hlt : μ j < S₀_val - μ a - μ b := by dsimp only [S₀_val]; linarith
        have : μ j * (1 / (S₀_val - μ a - μ b)) ≤ 1 := by
          rw [mul_one_div]; exact (div_le_one hc₀_pos).mpr hlt.le
        linarith)
    rw [← hQ_Sa, ← hQ_Sb, ← hQ_Sab] at hmin
    rcases min_cases (samuelsQSubset μ S_a) (samuelsQSubset μ S_ab) with ⟨hEq, _⟩ | ⟨hEq, _⟩
    · left; rwa [hEq] at hmin
    · right; exact ⟨hSab_lt, by rwa [hEq] at hmin⟩

/-- **Sorted Prefix Attainment**: when `Monotone μ`, `∀ i, 0 ≤ μ i`, and `∑ i, μ i < 1`, every
proper subset `T ⊂ univ` (`#T < l`) satisfies `samuelsMinQ μ ≤ samuelsQSubset μ T`. -/
theorem samuelsMinQ_le_samuelsQSubset {l : ℕ} {μ : Fin l → ℝ}
    (hnn : ∀ i, 0 ≤ μ i) (hmono : Monotone μ) (hsum : ∑ i, μ i < 1)
    {T : Finset (Fin l)} (hT : #T < l) :
    samuelsMinQ μ ≤ samuelsQSubset μ T := by
  let score (S : Finset (Fin l)) : ℕ := (l - #S) * l ^ 2 + ∑ i ∈ S, i.1
  suffices hall : ∀ (m : ℕ) (S : Finset (Fin l)), #S < l → score S = m →
      samuelsMinQ μ ≤ samuelsQSubset μ S from hall (score T) T hT rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hSl rfl
    by_cases hpref : S = univ.filter (fun j : Fin l ↦ j.1 < #S)
    · rw [hpref]; exact samuelsMinQ_le_samuelsQ μ hSl
    · let P_set : Finset (Fin l) := univ.filter fun j : Fin l ↦ j.1 < #S
      have hP_card : #P_set = #S := by
        have hbij : #P_set = #(range #S) := by
          refine card_bij (fun j _ ↦ j.1) (fun j hj ↦ mem_range.mpr (mem_filter.mp hj).2)
            (fun j₁ _ j₂ _ h ↦ Fin.ext h) fun r hr ↦ ?_
          have hrS : r < #S := mem_range.mp hr
          exact ⟨⟨r, hrS.trans hSl⟩, mem_filter.mpr ⟨mem_univ _, hrS⟩, rfl⟩
        rw [hbij, card_range]
      have hnot_sub1 : ¬ P_set ⊆ S := fun hsub ↦
        hpref (eq_of_subset_of_card_le hsub (le_of_eq hP_card.symm)).symm
      have hnot_sub2 : ¬ S ⊆ P_set := fun hsub ↦
        hpref (eq_of_subset_of_card_le hsub (le_of_eq hP_card))
      rcases not_subset.mp hnot_sub1 with ⟨a, haP, haS⟩
      rcases not_subset.mp hnot_sub2 with ⟨b, hbS, hbP⟩
      have hab_lt : a.1 < b.1 := by
        have h1 : a.1 < #S := (mem_filter.mp haP).2
        have h2 : ¬ b.1 < #S := fun h ↦ hbP (mem_filter.mpr ⟨mem_univ b, h⟩)
        omega
      have hμab : μ a ≤ μ b := hmono (Fin.le_def.mpr hab_lt.le)
      let T₀ := S.erase b
      have haT₀ : a ∉ T₀ := fun h ↦ haS (mem_of_mem_erase h)
      have hbT₀ : b ∉ T₀ := notMem_erase b S
      let S_a := insert a T₀
      have hSa_card : #S_a = #S := by
        rw [card_insert_of_notMem haT₀, card_erase_of_mem hbS,
          Nat.sub_add_cancel (card_pos.mpr ⟨b, hbS⟩)]
      have hSa_score : score S_a < score S := by
        dsimp only [score]; rw [hSa_card]
        have hsum_a : ∑ i ∈ S_a, i.1 = a.1 + ∑ i ∈ T₀, i.1 := sum_insert haT₀
        have hsum_b : ∑ i ∈ S, i.1 = b.1 + ∑ i ∈ T₀, i.1 := by
          conv_lhs => rw [← insert_erase hbS]
          exact sum_insert hbT₀
        omega
      have hab_ne : a ≠ b := fun h ↦ hab_lt.ne (congrArg Fin.val h)
      rcases samuelsQSubset_swap_or_insert_le hnn hsum haS hbS hab_ne hμab with
        hle_ab | ⟨hSab_lt, hle_Sab⟩
      · exact (ih (score S_a) hSa_score S_a (hSa_card ▸ hSl) rfl).trans hle_ab
      · have hSab_score : score (insert a S) < score S := by
          dsimp only [score]
          rw [card_insert_of_notMem haS, sum_insert haS]
          have hal : a.1 < l := a.2
          have h1 : (l - (#S + 1)) * l ^ 2 + l ^ 2 = (l - #S) * l ^ 2 := by
            have : l - #S = (l - (#S + 1)) + 1 := by omega
            rw [this, add_mul, one_mul]
          have hl1 : 1 ≤ l := by omega
          have hal_sq : a.1 < l ^ 2 := lt_of_lt_of_le hal (by nlinarith)
          omega
        exact (ih (score (insert a S)) hSab_score (insert a S) hSab_lt rfl).trans hle_Sab

/-- Closed-form evaluation of `samuelsQ` on a constant vector at prefix index `t < l`. -/
theorem samuelsQ_const_eq {l : ℕ} {t : ℕ} (ht : t < l) (x : ℝ)
    (hden : 1 - (t : ℝ) * x ≠ 0) :
    samuelsQ (fun _ : Fin l ↦ x) t =
      ((1 - ((t : ℝ) + 1) * x) / (1 - (t : ℝ) * x)) ^ (l - t) := by
  rw [samuelsQ_def]
  have hc1 : #(univ.filter fun j : Fin l ↦ j.1 < t) = t := by
    have hbij : #(univ.filter fun j : Fin l ↦ j.1 < t) = #(range t) := by
      refine card_bij (fun j _ ↦ j.1) (fun j hj ↦ mem_range.mpr (mem_filter.mp hj).2)
        (fun j₁ _ j₂ _ h ↦ Fin.ext h) fun m hm ↦ ?_
      have hmt : m < t := mem_range.mp hm
      exact ⟨⟨m, hmt.trans ht⟩, mem_filter.mpr ⟨mem_univ _, hmt⟩, rfl⟩
    rw [hbij, card_range]
  have hc2 : #(univ.filter fun i : Fin l ↦ t ≤ i.1) = l - t := by
    have hp := card_filter_add_card_filter_not (s := (univ : Finset (Fin l)))
      (fun j : Fin l ↦ j.1 < t)
    simp only [not_lt, card_univ, Fintype.card_fin, hc1] at hp; omega
  simp only [sum_const, hc1, nsmul_eq_mul, prod_const, hc2]
  congr 1
  have hden' : 1 - x * (t : ℝ) ≠ 0 := by rw [mul_comm]; exact hden
  field_simp; ring

/-- **Equal-Mean Attainment Formula**: for all `1 ≤ l` and `0 ≤ x ≤ 1 / (l + 1)`,
$\min_{0 \le t < l} Q_t(x, \dots, x) = Q_0(x, \dots, x) = (1 - x)^l$. -/
theorem samuelsMinQ_const_eq {l : ℕ} (hl : 1 ≤ l) {x : ℝ}
    (hx0 : 0 ≤ x) (hxl : x ≤ 1 / ((l : ℝ) + 1)) :
    samuelsMinQ (fun _ : Fin l ↦ x) = (1 - x) ^ l := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hx_lt_inv : x * ((l : ℝ) + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp hxl
  have hQ0 : samuelsQ (fun _ : Fin l ↦ x) 0 = (1 - x) ^ l := by
    simp [samuelsQ_def, card_univ, Fintype.card_fin]
  apply le_antisymm
  · rw [← hQ0]; exact samuelsMinQ_le_samuelsQ _ hl
  · rw [le_samuelsMinQ_iff hl]
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; rw [hQ0]
    · have ht_lt_l : (t : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt ht)
      have hden1 : 0 < 1 - (t : ℝ) * x := by nlinarith
      have hden2 : 0 < 1 - ((t : ℝ) + 1) * x := by nlinarith
      have h1x_pos : 0 < 1 - x := by nlinarith
      rw [samuelsQ_const_eq ht x hden1.ne']
      let r : ℝ := (1 - (t : ℝ) * x) / (1 - ((t : ℝ) + 1) * x)
      have hr_pos : 0 < r := div_pos hden1 hden2
      have hmean_le : ((t : ℝ) / (l : ℝ)) * 1 + ((((l - t : ℕ) : ℝ)) / (l : ℝ)) * r ≤
          1 / (1 - x) := by
        dsimp only [r]
        rw [Nat.cast_sub ht.le, le_div_iff₀ h1x_pos]
        have hdiff : (l : ℝ) * (1 - ((t : ℝ) + 1) * x) -
            ((t : ℝ) * (1 - ((t : ℝ) + 1) * x) + ((l : ℝ) - (t : ℝ)) * (1 - (t : ℝ) * x)) *
              (1 - x) = (t : ℝ) * x * (1 - x * ((l : ℝ) + 1)) := by ring
        have hnn_diff : 0 ≤ (t : ℝ) * x * (1 - x * ((l : ℝ) + 1)) :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg t) hx0) (by linarith)
        have hnum_le : ((t : ℝ) * (1 - ((t : ℝ) + 1) * x) +
            ((l : ℝ) - (t : ℝ)) * (1 - (t : ℝ) * x)) * (1 - x) ≤
            (l : ℝ) * (1 - ((t : ℝ) + 1) * x) := by linarith
        have hd := div_le_div_of_nonneg_right hnum_le (mul_pos hl_pos hden2).le
        have hlhs : (((t : ℝ) * (1 - ((t : ℝ) + 1) * x) +
            ((l : ℝ) - (t : ℝ)) * (1 - (t : ℝ) * x)) * (1 - x)) /
            ((l : ℝ) * (1 - ((t : ℝ) + 1) * x)) =
            (((t : ℝ) / (l : ℝ)) * 1 + (((l : ℝ) - (t : ℝ)) / (l : ℝ)) *
            ((1 - (t : ℝ) * x) / (1 - ((t : ℝ) + 1) * x))) * (1 - x) := by field_simp
        rw [hlhs, div_self (mul_pos hl_pos hden2).ne'] at hd
        exact hd
      have hamgm : r ^ ((((l - t : ℕ) : ℝ)) / (l : ℝ)) ≤ 1 / (1 - x) := by
        have hw1 : 0 ≤ (t : ℝ) / (l : ℝ) := div_nonneg (Nat.cast_nonneg t) hl_pos.le
        have hw2 : 0 ≤ (((l - t : ℕ) : ℝ)) / (l : ℝ) :=
          div_nonneg (Nat.cast_nonneg _) hl_pos.le
        have hw_sum : (t : ℝ) / (l : ℝ) + (((l - t : ℕ) : ℝ)) / (l : ℝ) = 1 := by
          rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le ht.le, div_self hl_pos.ne']
        have hg := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 zero_le_one hr_pos.le hw_sum
        rw [Real.one_rpow, one_mul] at hg
        exact hg.trans hmean_le
      have hpow_le : r ^ (l - t) ≤ (1 / (1 - x)) ^ l := by
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hr_pos.le _) hamgm hl_pos.le
        rw [← Real.rpow_mul hr_pos.le, div_mul_cancel₀ _ hl_pos.ne',
          Real.rpow_natCast, Real.rpow_natCast] at h1
        exact h1
      have hinv_r : ((1 - ((t : ℝ) + 1) * x) / (1 - (t : ℝ) * x)) ^ (l - t) =
          1 / (r ^ (l - t)) := by dsimp only [r]; rw [← one_div_pow, one_div_div]
      have hinv_x : (1 - x) ^ l = 1 / ((1 / (1 - x)) ^ l) := by
        rw [← one_div_pow, one_div_one_div]
      rw [hinv_x, hinv_r]
      exact one_div_le_one_div_of_le (pow_pos hr_pos _) hpow_le

end PrefixAndEqualMean

/-! ### 4. Truncation, 1D affine supporting-line reduction, and zero-atom rescaling -/

section ZeroAtomReduction

/-- Zero-atom Bernoulli survival polynomial: the probability $\mathbb{P}(\sum_{i \in S} v_i < 1)$
when $S \subseteq \mathrm{Fin}\, l$ includes each $i$ independently with probability $q_i$. -/
noncomputable def zeroAtomSurvival {l : ℕ} (q v : Fin l → ℝ) : ℝ := by
  classical
  exact ∑ S : Finset (Fin l),
    if ∑ i ∈ S, v i < 1 then (∏ i ∈ S, q i) * (∏ i ∈ univ \ S, (1 - q i)) else 0

/-- If-then-else expansion of `zeroAtomSurvival q v` over all subsets `S : Finset (Fin l)`. -/
lemma zeroAtomSurvival_eq_sum {l : ℕ} (q v : Fin l → ℝ)
    [DecidablePred fun S : Finset (Fin l) ↦ ∑ i ∈ S, v i < 1] :
    zeroAtomSurvival q v =
      ∑ S : Finset (Fin l),
        if ∑ i ∈ S, v i < 1 then (∏ i ∈ S, q i) * (∏ i ∈ univ \ S, (1 - q i)) else 0 := by
  unfold zeroAtomSurvival
  congr 1; ext S; split_ifs <;> rfl

/-- Single-coordinate 2-point affine separation on `[0, ∞)`: for any Borel probability measure `ρ`
on `[0, ∞)` with integrable identity and mean `m ∈ [0, 1)`, any antitone function `f : ℝ → ℝ`
(`0 ≤ f ≤ 1`) vanishing on `[1, ∞)`, and any `ε > 0`, there exist `p ∈ [0, 1]` and
`0 ≤ u ≤ m ≤ w ≤ 1` with `(1 - p) u + p w = m` and `(1 - p) f u + p f w ≤ ∫ t, f t ∂ρ + ε`. -/
private lemma exists_twoPoint_integral_le_add_eps (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hsupp : ρ (Set.Iio 0) = 0) (hint : Integrable id ρ) {m : ℝ}
    (hm_eq : ∫ t, t ∂ρ = m) (hm0 : 0 ≤ m) (hm1 : m < 1)
    {f : ℝ → ℝ} (hf_anti : Antitone f) (hf_nn : ∀ t, 0 ≤ f t) (hf_le1 : ∀ t, f t ≤ 1)
    (hf_ge1 : ∀ t, 1 ≤ t → f t = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ p u w : ℝ, p ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ u ∧ u ≤ m ∧ m ≤ w ∧ w ≤ 1 ∧
      (1 - p) * u + p * w = m ∧ (1 - p) * f u + p * f w ≤ ∫ t, f t ∂ρ + ε := by
  have hae_nn : (fun _ : ℝ ↦ (0 : ℝ)) ≤ᵐ[ρ] id :=
    ae_iff.mpr (by
      have hset : {t : ℝ | ¬ (0 : ℝ) ≤ id t} = Set.Iio 0 := by ext t; simp [id]
      rwa [hset])
  have hf_int : Integrable f ρ :=
    (integrable_const (1 : ℝ)).mono' hf_anti.measurable.aestronglyMeasurable
      (ae_of_all _ fun t ↦ by rw [Real.norm_of_nonneg (hf_nn t)]; exact hf_le1 t)
  have hint_nn : 0 ≤ ∫ t, f t ∂ρ := integral_nonneg hf_nn
  rcases eq_or_lt_of_le hm0 with rfl | hm_pos
  · -- When `m = 0`, `t = 0` a.e. under `ρ`, so `(p, u, w) = (0, 0, 0)` works with `0` error.
    have hae0 : id =ᵐ[ρ] 0 := (integral_eq_zero_iff_of_nonneg_ae hae_nn hint).mp hm_eq
    have hf_ae : f =ᵐ[ρ] fun _ ↦ f 0 := by
      filter_upwards [hae0] with t ht
      have ht' : t = 0 := ht
      rw [ht']
    have hint0 : ∫ t, f t ∂ρ = f 0 := by
      rw [integral_congr_ae hf_ae, integral_const, probReal_univ, one_smul]
    exact ⟨0, 0, 0, ⟨le_rfl, zero_le_one⟩, le_rfl, le_rfl, le_rfl, zero_le_one, by ring,
      by simp [hint0]; linarith⟩
  · -- When `0 < m < 1`, take `S` to be all 2-point expectations `(1 - p) f u + p f w` on `[0, 1]`.
    let S : Set ℝ := {val : ℝ | ∃ p u w : ℝ, p ∈ Set.Icc (0 : ℝ) 1 ∧
      0 ≤ u ∧ u ≤ m ∧ m ≤ w ∧ w ≤ 1 ∧ (1 - p) * u + p * w = m ∧
      (1 - p) * f u + p * f w = val}
    have hSne : S.Nonempty :=
      ⟨f m, 0, m, m, ⟨le_rfl, zero_le_one⟩, hm_pos.le, le_rfl, le_rfl, hm1.le, by ring, by ring⟩
    have hSbdd : BddBelow S := ⟨0, by
      rintro _ ⟨p, u, w, hp, _, _, _, _, _, rfl⟩
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) (hf_nn u)) (mul_nonneg hp.1 (hf_nn w))⟩
    let I_star : ℝ := sInf S
    by_cases hI_small : I_star < ε
    · rcases exists_lt_of_csInf_lt hSne hI_small with ⟨val, ⟨p, u, w, hp, hu0, hum, hmw, hw1,
        hmean, rfl⟩, hlt⟩
      exact ⟨p, u, w, hp, hu0, hum, hmw, hw1, hmean, by linarith⟩
    · push Not at hI_small
      let y₀ : ℝ := I_star - ε / 2
      have hy₀_pos : 0 < y₀ := by dsimp only [y₀]; linarith
      have hy₀_lt_fm : y₀ < f m := by
        have hfm_mem : f m ∈ S :=
          ⟨0, m, m, ⟨le_rfl, zero_le_one⟩, hm_pos.le, le_rfl, le_rfl, hm1.le, by ring, by ring⟩
        have := csInf_le hSbdd hfm_mem
        dsimp only [y₀, I_star] at *; linarith
      -- Slope separation: for all `u ∈ [0, m)` and `v ∈ (m, 1]`,
      -- `(y₀ - f v) / (v - m) < (f u - y₀) / (m - u)`.
      have hsep : ∀ u ∈ Set.Ico (0 : ℝ) m, ∀ v ∈ Set.Ioc m 1,
          (y₀ - f v) / (v - m) < (f u - y₀) / (m - u) := by
        intro u ⟨hu0, hum⟩ v ⟨hmv, hv1⟩
        have hvu : 0 < v - u := by linarith
        have hmu : 0 < m - u := by linarith
        have hvm : 0 < v - m := by linarith
        let p : ℝ := (m - u) / (v - u)
        have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hmu.le hvu.le, (div_le_one hvu).mpr (by linarith)⟩
        have h1p : 1 - p = (v - m) / (v - u) := by dsimp only [p]; field_simp; ring
        have hmem : (1 - p) * f u + p * f v ∈ S :=
          ⟨p, u, v, hp_mem, hu0, hum.le, hmv.le, hv1,
            by rw [h1p]; dsimp only [p]; field_simp; ring, rfl⟩
        have hge : y₀ < (1 - p) * f u + p * f v := by
          have := csInf_le hSbdd hmem; dsimp only [y₀, I_star] at *; linarith
        rw [h1p] at hge
        dsimp only [p] at hge
        rw [div_lt_div_iff₀ hvm hmu]
        have hmul := (lt_div_iff₀ hvu).mp (by
          have heq : (v - m) / (v - u) * f u + (m - u) / (v - u) * f v =
              ((v - m) * f u + (m - u) * f v) / (v - u) := by ring
          rwa [heq] at hge)
        nlinarith
      let L_slopes : Set ℝ := (fun v ↦ (y₀ - f v) / (v - m)) '' Set.Ioc m 1
      have hL_ne : L_slopes.Nonempty := ⟨(y₀ - f 1) / (1 - m), 1, ⟨hm1, le_rfl⟩, rfl⟩
      have hL_bdd : BddAbove L_slopes := ⟨(f 0 - y₀) / (m - 0), by
        rintro _ ⟨v, hv, rfl⟩
        exact (hsep 0 ⟨le_rfl, hm_pos⟩ v hv).le⟩
      let c : ℝ := sSup L_slopes
      let β : ℝ := -c
      have hline_at_one : y₀ + β * (1 - m) ≤ 0 := by
        have hc_ge : (y₀ - f 1) / (1 - m) ≤ c :=
          le_csSup hL_bdd ⟨1, ⟨hm1, le_rfl⟩, rfl⟩
        have hf1 : f 1 = 0 := hf_ge1 1 le_rfl
        rw [hf1, sub_zero] at hc_ge
        have h1m : 0 < 1 - m := by linarith
        have := (div_le_iff₀ h1m).mp hc_ge
        dsimp only [β]; linarith
      have hβ_neg : β < 0 := by
        have h1m : 0 < 1 - m := by linarith
        nlinarith
      have hline_le : ∀ t : ℝ, 0 ≤ t → y₀ + β * (t - m) ≤ f t := by
        intro t ht0
        rcases lt_trichotomy t m with htm | rfl | hmt
        · have hc_le : c ≤ (f t - y₀) / (m - t) :=
            csSup_le hL_ne (by rintro _ ⟨v, hv, rfl⟩; exact (hsep t ⟨ht0, htm⟩ v hv).le)
          have hmt_pos : 0 < m - t := by linarith
          have := (le_div_iff₀ hmt_pos).mp hc_le
          dsimp only [β]; linarith
        · simp [hy₀_lt_fm.le]
        · by_cases ht1 : t ≤ 1
          · have hc_ge : (y₀ - f t) / (t - m) ≤ c :=
              le_csSup hL_bdd ⟨t, ⟨hmt, ht1⟩, rfl⟩
            have htm_pos : 0 < t - m := by linarith
            have := (div_le_iff₀ htm_pos).mp hc_ge
            dsimp only [β]; linarith
          · push Not at ht1
            rw [hf_ge1 t ht1.le]
            have : y₀ + β * (t - m) = (y₀ + β * (1 - m)) + β * (t - 1) := by ring
            rw [this]; nlinarith
      have haff_int : Integrable (fun t : ℝ ↦ y₀ + β * (t - m)) ρ :=
        (integrable_const y₀).add ((hint.sub (integrable_const m)).const_mul β)
      have hint_ge : y₀ ≤ ∫ t, f t ∂ρ := by
        have hmono_ae : (fun t ↦ y₀ + β * (t - m)) ≤ᵐ[ρ] f := by
          filter_upwards [hae_nn] with t ht; exact hline_le t ht
        have h1 := integral_mono_ae haff_int hf_int hmono_ae
        have h2 : ∫ t, (y₀ + β * (t - m)) ∂ρ = y₀ := by
          have htm : Integrable (fun t : ℝ ↦ t - m) ρ := hint.sub (integrable_const m)
          have hsub_eq : ∫ t, (t - m) ∂ρ = 0 := by
            have h := integral_sub (μ := ρ) (f := fun t : ℝ ↦ t) (g := fun _ : ℝ ↦ m)
              hint (integrable_const m)
            rw [h, integral_const, probReal_univ, one_smul, hm_eq, sub_self]
          change ∫ t, ((fun _ ↦ y₀) t + β * (fun x ↦ x - m) t) ∂ρ = y₀
          rw [integral_add (integrable_const y₀) (htm.const_mul β),
            integral_const, probReal_univ, one_smul, integral_const_mul, hsub_eq, mul_zero,
            add_zero]
        linarith
      rcases exists_lt_of_csInf_lt hSne (by linarith : I_star < I_star + ε / 2) with
        ⟨val, ⟨p, u, w, hp, hu0, hum, hmw, hw1, hmean, rfl⟩, hlt⟩
      exact ⟨p, u, w, hp, hu0, hum, hmw, hw1, hmean, by dsimp only [y₀] at hint_ge; linarith⟩

/-- Coordinate-by-coordinate reduction from an arbitrary admissible product measure `ν` on `[0, ∞)`
to an independent 2-point product measure on `[0, 1]` with the same expectations and survival
probability at most `(Measure.pi ν).real {x | ∑ i, x i < 1} + ε`. -/
private lemma measureReal_pi_tail_sum_eq_zero_of_ge_one {n : ℕ}
    (μ_rest : Fin n → Measure ℝ) [∀ j, IsProbabilityMeasure (μ_rest j)]
    (hsupp_rest : ∀ j, μ_rest j (Set.Iio 0) = 0)
    {t : ℝ} (ht1 : 1 ≤ t) :
    (Measure.pi μ_rest).real {y : Fin n → ℝ | t + ∑ j, y j < 1} = 0 := by
  rw [measureReal_def]
  have hsub : {y : Fin n → ℝ | t + ∑ j, y j < 1} ⊆
      ⋃ j : Fin n, {y : Fin n → ℝ | y j < 0} := by
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy
    by_contra hnone
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnone
    have hsum_nn : 0 ≤ ∑ j : Fin n, y j := sum_nonneg fun j _ ↦ hnone j
    linarith
  have hzero_j : ∀ j : Fin n, (Measure.pi μ_rest) {y : Fin n → ℝ | y j < 0} = 0 := fun j ↦ by
    have hmp := MeasureTheory.measurePreserving_eval μ_rest j
    have hpre : ((fun y : Fin n → ℝ ↦ y j) ⁻¹' Set.Iio (0 : ℝ)) =
        {y : Fin n → ℝ | y j < 0} := rfl
    rw [← hpre, hmp.measure_preimage measurableSet_Iio.nullMeasurableSet]
    exact hsupp_rest j
  have hle0 : (Measure.pi μ_rest) {y : Fin n → ℝ | t + ∑ j, y j < 1} ≤ 0 :=
    (measure_mono hsub).trans ((measure_iUnion_le _).trans (by simp [hzero_j]))
  rw [nonpos_iff_eq_zero.mp hle0, ENNReal.toReal_zero]

private lemma twoPoint_coord_replace_step {n k : ℕ} (hk : k < n + 1) {μ : Fin (n + 1) → ℝ}
    (hnn : ∀ i, 0 ≤ μ i) (hμ_lt1 : ∀ i, μ i < 1)
    (ν : Fin (n + 1) → Measure ℝ) (hprob : ∀ i, IsProbabilityMeasure (ν i))
    (hsupp : ∀ i, ν i (Set.Iio 0) = 0) (hint : ∀ i, Integrable id (ν i))
    (hexp : ∀ i, ∫ x, x ∂(ν i) = μ i) {δ : ℝ} (hδ_pos : 0 < δ)
    {p u w : Fin (n + 1) → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (huw : ∀ i, 0 ≤ u i ∧ u i ≤ μ i ∧ μ i ≤ w i ∧ w i ≤ 1)
    (hmean_k : ∀ i, i.1 < k → (1 - p i) * u i + p i * w i = μ i)
    (hbound_k : (Measure.pi fun i : Fin (n + 1) ↦
      if i.1 < k then twoPointMeasure (p i) (u i) (w i) else ν i).real
        {x : Fin (n + 1) → ℝ | ∑ i, x i < 1} ≤
      (Measure.pi ν).real {x : Fin (n + 1) → ℝ | ∑ i, x i < 1} + (k : ℝ) * δ) :
    ∃ p' u' w' : Fin (n + 1) → ℝ,
      (∀ i, p' i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, 0 ≤ u' i ∧ u' i ≤ μ i ∧ μ i ≤ w' i ∧ w' i ≤ 1) ∧
      (∀ i, i.1 < k + 1 → (1 - p' i) * u' i + p' i * w' i = μ i) ∧
      (Measure.pi fun i : Fin (n + 1) ↦
        if i.1 < k + 1 then twoPointMeasure (p' i) (u' i) (w' i) else ν i).real
          {x : Fin (n + 1) → ℝ | ∑ i, x i < 1} ≤
        (Measure.pi ν).real {x : Fin (n + 1) → ℝ | ∑ i, x i < 1} + ((k + 1 : ℕ) : ℝ) * δ := by
  let i₀ : Fin (n + 1) := ⟨k, hk⟩
  let ν_cur : Fin (n + 1) → Measure ℝ := fun i ↦
    if i.1 < k then twoPointMeasure (p i) (u i) (w i) else ν i
  have hprob_cur : ∀ i, IsProbabilityMeasure (ν_cur i) := fun i ↦ by
    dsimp only [ν_cur]; split_ifs
    · exact isProbabilityMeasure_twoPointMeasure (hp i) (u i) (w i)
    · exact hprob i
  have hsupp_cur : ∀ i, ν_cur i (Set.Iio 0) = 0 := fun i ↦ by
    dsimp only [ν_cur]; split_ifs
    · exact twoPointMeasure_Iio_zero (huw i).1 ((huw i).1.trans
        ((huw i).2.1.trans (huw i).2.2.1))
    · exact hsupp i
  let ν_rest : Measure (Fin n → ℝ) := Measure.pi fun j : Fin n ↦ ν_cur (i₀.succAbove j)
  let f : ℝ → ℝ := fun t ↦ ν_rest.real {y : Fin n → ℝ | t + ∑ j, y j < 1}
  have hf_anti : Antitone f := fun t₁ t₂ hle ↦
    measureReal_mono fun y (hy : t₂ + ∑ j, y j < 1) ↦ (by linarith : t₁ + ∑ j, y j < 1)
  have hf_nn : ∀ t, 0 ≤ f t := fun _ ↦ measureReal_nonneg
  have hf_le1 : ∀ t, f t ≤ 1 := fun _ ↦
    (measureReal_mono (Set.subset_univ _)).trans (by simp)
  have hf_ge1 : ∀ t, 1 ≤ t → f t = 0 := fun t ht1 ↦
    measureReal_pi_tail_sum_eq_zero_of_ge_one _ (fun j ↦ hsupp_cur (i₀.succAbove j)) ht1
  have hi₀_eq : ν_cur i₀ = ν i₀ := by dsimp only [ν_cur, i₀]; simp
  rcases exists_twoPoint_integral_le_add_eps (ν i₀) (hsupp i₀) (hint i₀) (hexp i₀)
    (hnn i₀) (hμ_lt1 i₀) hf_anti hf_nn hf_le1 hf_ge1 hδ_pos with
    ⟨p₀, u₀, w₀, hp₀, hu₀0, hu₀m, hmw₀, hw₀1, hmean₀, hint_le⟩
  let p' := Function.update p i₀ p₀
  let u' := Function.update u i₀ u₀
  let w' := Function.update w i₀ w₀
  refine ⟨p', u', w', ?_, ?_, ?_, ?_⟩
  · intro i; by_cases hi : i = i₀
    · subst hi; simpa [p'] using hp₀
    · simpa [p', hi] using hp i
  · intro i; by_cases hi : i = i₀
    · subst hi; simpa [u', w'] using ⟨hu₀0, hu₀m, hmw₀, hw₀1⟩
    · simpa [u', w', hi] using huw i
  · intro i hik
    by_cases hi : i = i₀
    · subst hi; simpa [p', u', w'] using hmean₀
    · have hik' : i.1 < k := by
        have hne : i.1 ≠ k := fun h ↦ hi (Fin.ext h)
        omega
      simpa [p', u', w', hi] using hmean_k i hik'
  · let ν_next : Fin (n + 1) → Measure ℝ := fun i ↦
      if i.1 < k + 1 then twoPointMeasure (p' i) (u' i) (w' i) else ν i
    have hprob_next : ∀ i, IsProbabilityMeasure (ν_next i) := fun i ↦ by
      dsimp only [ν_next]; split_ifs
      · refine isProbabilityMeasure_twoPointMeasure ?_ _ _
        by_cases hi : i = i₀
        · subst hi; simpa [p'] using hp₀
        · simpa [p', hi] using hp i
      · exact hprob i
    have hsuccAbove_eq : (fun j : Fin n ↦ ν_next (i₀.succAbove j)) =
        fun j : Fin n ↦ ν_cur (i₀.succAbove j) := by
      ext j : 1
      have hne : i₀.succAbove j ≠ i₀ := Fin.succAbove_ne i₀ j
      have hval_ne : (i₀.succAbove j).1 ≠ k := fun h ↦ hne (Fin.ext h)
      dsimp only [ν_next, ν_cur]
      by_cases hlt : (i₀.succAbove j).1 < k
      · have hlt' : (i₀.succAbove j).1 < k + 1 := by omega
        simp [hlt, hlt', p', u', w', hne]
      · have hlt' : ¬ (i₀.succAbove j).1 < k + 1 := by omega
        simp [hlt, hlt']
    have hdis_cur := measureReal_pi_sum_lt_eq_integral_succAbove ν_cur i₀ 1
    have hdis_next := measureReal_pi_sum_lt_eq_integral_succAbove ν_next i₀ 1
    have hnext_i₀ : ν_next i₀ = twoPointMeasure p₀ u₀ w₀ := by
      have hi₀_lt : i₀.1 < k + 1 := by dsimp only [i₀]; omega
      change (if i₀.1 < k + 1 then twoPointMeasure (p' i₀) (u' i₀) (w' i₀) else ν i₀) = _
      simp only [hi₀_lt, ↓reduceIte]; simp [p', u', w']
    change (Measure.pi ν_next).real {x | ∑ i, x i < 1} ≤ _
    rw [hdis_next, hsuccAbove_eq, hnext_i₀]
    change ∫ t, f t ∂(twoPointMeasure p₀ u₀ w₀) ≤ _
    rw [integral_twoPointMeasure f hp₀ u₀ w₀]
    have hcur_eq : ∫ t, f t ∂(ν i₀) =
        (Measure.pi ν_cur).real {x | ∑ i, x i < 1} := by rw [hdis_cur, hi₀_eq]
    rw [hcur_eq] at hint_le; push_cast; linarith

private lemma exists_twoPoint_tuple_le_measureReal_add_eps {l : ℕ} {μ : Fin l → ℝ}
    (hnn : ∀ i, 0 ≤ μ i) (hsum : ∑ i, μ i < 1)
    (ν : Fin l → Measure ℝ) (hprob : ∀ i, IsProbabilityMeasure (ν i))
    (hsupp : ∀ i, ν i (Set.Iio 0) = 0) (hint : ∀ i, Integrable id (ν i))
    (hexp : ∀ i, ∫ x, x ∂(ν i) = μ i) {ε : ℝ} (hε : 0 < ε) :
    ∃ p u w : Fin l → ℝ,
      (∀ i, p i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, 0 ≤ u i ∧ u i ≤ μ i ∧ μ i ≤ w i ∧ w i ≤ 1) ∧
      (∀ i, (1 - p i) * u i + p i * w i = μ i) ∧
      (Measure.pi fun i ↦ twoPointMeasure (p i) (u i) (w i)).real
        {x : Fin l → ℝ | ∑ i, x i < 1} ≤
        (Measure.pi ν).real {x : Fin l → ℝ | ∑ i, x i < 1} + ε := by
  by_cases hl0 : l = 0
  · subst hl0
    exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, by
        have hset : {x : Fin 0 → ℝ | ∑ i, x i < 1} = Set.univ := by ext x; simp
        have h0p : ∀ i : Fin 0,
            IsProbabilityMeasure (twoPointMeasure (Fin.elim0 i) (Fin.elim0 i) (Fin.elim0 i)) :=
          fun i ↦ Fin.elim0 i
        have : IsProbabilityMeasure (Measure.pi fun i : Fin 0 ↦
            twoPointMeasure (Fin.elim0 i) (Fin.elim0 i) (Fin.elim0 i)) := inferInstance
        have : IsProbabilityMeasure (Measure.pi ν) := inferInstance
        rw [hset, probReal_univ, probReal_univ]; linarith⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl0
    have hμ_lt1 : ∀ i : Fin (n + 1), μ i < 1 := fun i ↦ by
      have : μ i ≤ ∑ j, μ j := single_le_sum (fun j _ ↦ hnn j) (mem_univ i)
      linarith
    let δ : ℝ := ε / ((n : ℝ) + 1)
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    -- Induct on `k ≤ n + 1`: replace coordinates `< k` by `twoPointMeasure`.
    have hind : ∀ k : ℕ, k ≤ n + 1 →
        ∃ p u w : Fin (n + 1) → ℝ,
          (∀ i, p i ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ i, 0 ≤ u i ∧ u i ≤ μ i ∧ μ i ≤ w i ∧ w i ≤ 1) ∧
          (∀ i, i.1 < k → (1 - p i) * u i + p i * w i = μ i) ∧
          (Measure.pi fun i : Fin (n + 1) ↦
            if i.1 < k then twoPointMeasure (p i) (u i) (w i) else ν i).real
              {x : Fin (n + 1) → ℝ | ∑ i, x i < 1} ≤
            (Measure.pi ν).real {x : Fin (n + 1) → ℝ | ∑ i, x i < 1} + (k : ℝ) * δ := by
      intro k
      induction k with
      | zero =>
          intro _
          exact ⟨fun _ ↦ 0, μ, μ, fun _ ↦ ⟨le_rfl, zero_le_one⟩,
            fun i ↦ ⟨hnn i, le_rfl, le_rfl, (hμ_lt1 i).le⟩,
            fun _ h ↦ absurd h (Nat.not_lt_zero _), by simp⟩
      | succ k ih =>
          intro hk
          rcases ih (by omega) with ⟨p, u, w, hp, huw, hmean_k, hbound_k⟩
          exact twoPoint_coord_replace_step hk hnn hμ_lt1 ν hprob hsupp hint hexp hδ_pos
            hp huw hmean_k hbound_k
    rcases hind (n + 1) le_rfl with ⟨p, u, w, hp, huw, hmean_all, hbound_all⟩
    have hν_eq : (fun i : Fin (n + 1) ↦
        if i.1 < n + 1 then twoPointMeasure (p i) (u i) (w i) else ν i) =
        fun i : Fin (n + 1) ↦ twoPointMeasure (p i) (u i) (w i) := by
      ext i : 1; simp [i.2]
    rw [hν_eq] at hbound_all
    have hmul_δ : ((n + 1 : ℕ) : ℝ) * δ = ε := by
      dsimp only [δ]; push_cast; exact mul_div_cancel₀ ε (by positivity)
    rw [hmul_δ] at hbound_all
    exact ⟨p, u, w, hp, huw, fun i ↦ hmean_all i i.2, hbound_all⟩

private lemma rescaled_prod_zero_or_insert_le {l : ℕ} {μ v : Fin l → ℝ}
    (hv0 : ∀ i, 0 ≤ v i) (hvμ : ∀ i, v i ≤ μ i) (hsum : ∑ i, μ i < 1)
    {S : Finset (Fin l)} {r : Fin l} (hr_compl : r ∈ univ \ S) :
    let v₀ := Function.update v r 0
    (∏ j ∈ univ \ S, (1 - (μ j - v₀ j) / (1 - ∑ i ∈ S, μ i - ∑ k ∈ univ \ S, v₀ k)) ≤
      ∏ j ∈ univ \ S, (1 - (μ j - v j) / (1 - ∑ i ∈ S, μ i - ∑ k ∈ univ \ S, v k))) ∨
    (#(insert r S) < l ∧
      ∏ j ∈ univ \ insert r S,
        (1 - (μ j - v j) / (1 - ∑ i ∈ insert r S, μ i - ∑ k ∈ univ \ insert r S, v k)) ≤
      ∏ j ∈ univ \ S, (1 - (μ j - v j) / (1 - ∑ i ∈ S, μ i - ∑ k ∈ univ \ S, v k))) := by
  intro v₀
  have hrS : r ∉ S := (mem_sdiff.mp hr_compl).2
  let R : Finset (Fin l) := (univ \ S).erase r
  have hrR : r ∉ R := notMem_erase r _
  have hcompl_eq : univ \ S = insert r R := (insert_erase hr_compl).symm
  let S' : ℝ := 1 - ∑ i ∈ S, μ i - ∑ k ∈ R, v k
  have hsum_bound : (∑ i ∈ S, μ i) + μ r + ∑ k ∈ R, μ k = ∑ i, μ i := by
    have h1 := sum_add_sum_compl S μ
    rw [compl_eq_univ_sdiff, hcompl_eq, sum_insert hrR] at h1; linarith
  have hS'_gt_μr : μ r < S' := by
    have hR_le : ∑ k ∈ R, v k ≤ ∑ k ∈ R, μ k := sum_le_sum fun k _ ↦ hvμ k
    dsimp only [S']; linarith
  have hS'_pos : 0 < S' := (hv0 r |>.trans (hvμ r)).trans_lt hS'_gt_μr
  have hS'_vr_pos : 0 < S' - v r := by have := hvμ r; linarith
  have hS'_μr_pos : 0 < S' - μ r := by linarith
  have hprod_cur :
      ∏ j ∈ univ \ S, (1 - (μ j - v j) / (1 - ∑ i ∈ S, μ i - ∑ k ∈ univ \ S, v k)) =
        (S' - μ r) * (1 / (S' - v r)) * ∏ j ∈ R, (1 - (μ j - v j) * (1 / (S' - v r))) := by
    have hden : 1 - ∑ i ∈ S, μ i - ∑ k ∈ univ \ S, v k = S' - v r := by
      rw [hcompl_eq, sum_insert hrR]; dsimp only [S']; ring
    rw [hden, hcompl_eq, prod_insert hrR]
    have h1 : 1 - (μ r - v r) / (S' - v r) = (S' - μ r) * (1 / (S' - v r)) := by field_simp; ring
    rw [h1]; congr 1; exact prod_congr rfl fun j _ ↦ by ring
  have hprod_v₀ :
      ∏ j ∈ univ \ S, (1 - (μ j - v₀ j) / (1 - ∑ i ∈ S, μ i - ∑ k ∈ univ \ S, v₀ k)) =
        (S' - μ r) * (1 / S') * ∏ j ∈ R, (1 - (μ j - v j) * (1 / S')) := by
    have hsum_v₀ : ∑ k ∈ univ \ S, v₀ k = ∑ k ∈ R, v k := by
      rw [hcompl_eq, sum_insert hrR]
      have h0 : v₀ r = 0 := by simp [v₀]
      have hR : ∑ k ∈ R, v₀ k = ∑ k ∈ R, v k := sum_congr rfl fun k hk ↦ by
        have hkr : k ≠ r := fun h ↦ hrR (h ▸ hk); simp [v₀, hkr]
      rw [h0, zero_add, hR]
    have hden : 1 - ∑ i ∈ S, μ i - ∑ k ∈ univ \ S, v₀ k = S' := by rw [hsum_v₀]
    rw [hden, hcompl_eq, prod_insert hrR]
    have h1 : 1 - (μ r - v₀ r) / S' = (S' - μ r) * (1 / S') := by
      have h0 : v₀ r = 0 := by simp [v₀]
      rw [h0, sub_zero]; field_simp
    rw [h1]; congr 1
    refine prod_congr rfl fun j hj ↦ ?_
    have hjr : j ≠ r := fun h ↦ hrR (h ▸ hj)
    simp only [v₀, Function.update_of_ne hjr]; ring
  by_cases hR_empty : R = ∅
  · left
    rw [hprod_v₀, hprod_cur, hR_empty, prod_empty, prod_empty, mul_one, mul_one]
    exact mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le hS'_vr_pos (by have := hv0 r; linarith)) hS'_μr_pos.le
  · let S_ins := insert r S
    have hSins_lt : #S_ins < l := by
      rcases nonempty_iff_ne_empty.mpr hR_empty with ⟨x, hxR⟩
      have hx_not : x ∉ S_ins := by
        simp only [S_ins, mem_insert]; rintro (rfl | hxS)
        · exact hrR hxR
        · exact (mem_sdiff.mp (mem_of_mem_erase hxR)).2 hxS
      have hsub : S_ins ⊆ univ.erase x := fun y hy ↦
        mem_erase.mpr ⟨fun hEq ↦ hx_not (hEq ▸ hy), mem_univ y⟩
      have hc := card_le_card hsub
      have hl_pos : 0 < l := x.pos
      have hc1 := Fintype.card_fin l
      rw [card_erase_of_mem (mem_univ x), card_univ, hc1] at hc
      omega
    have hprod_ins :
        ∏ j ∈ univ \ S_ins,
          (1 - (μ j - v j) / (1 - ∑ i ∈ S_ins, μ i - ∑ k ∈ univ \ S_ins, v k)) =
          (S' - μ r) * (1 / (S' - μ r)) *
            ∏ j ∈ R, (1 - (μ j - v j) * (1 / (S' - μ r))) := by
      have hcompl_ins : univ \ S_ins = R := by
        ext x; simp only [S_ins, R, mem_sdiff, mem_univ, true_and, mem_insert, mem_erase]; tauto
      have hden : 1 - ∑ i ∈ S_ins, μ i - ∑ k ∈ R, v k = S' - μ r := by
        dsimp only [S_ins, S']; rw [sum_insert hrS]; ring
      rw [hcompl_ins, hden, mul_one_div_cancel hS'_μr_pos.ne', one_mul]
      exact prod_congr rfl fun j _ ↦ by ring
    have hmin := affine_prod_ge_min_endpoints R hS'_μr_pos.le (fun j ↦ μ j - v j)
      (one_div_nonneg.mpr hS'_pos.le)
      (one_div_le_one_div_of_le hS'_vr_pos (by have := hv0 r; linarith))
      (one_div_le_one_div_of_le hS'_μr_pos (by have := hvμ r; linarith))
      (fun j hj ↦ by
        have hj_le : μ j - v j ≤ S' - μ r := by
          have h1 : (μ j - v j) ≤ ∑ k ∈ R, (μ k - v k) :=
            single_le_sum (fun k _ ↦ sub_nonneg.mpr (hvμ k)) hj
          rw [sum_sub_distrib] at h1; dsimp only [S']; linarith
        have : (μ j - v j) * (1 / S') ≤ 1 := by
          rw [mul_one_div]
          exact (div_le_one hS'_pos).mpr (by have := (hv0 r).trans (hvμ r); linarith)
        linarith)
      (fun j hj ↦ by
        have hj_le : μ j - v j ≤ S' - μ r := by
          have h1 : (μ j - v j) ≤ ∑ k ∈ R, (μ k - v k) :=
            single_le_sum (fun k _ ↦ sub_nonneg.mpr (hvμ k)) hj
          rw [sum_sub_distrib] at h1; dsimp only [S']; linarith
        have : (μ j - v j) * (1 / (S' - μ r)) ≤ 1 := by
          rw [mul_one_div]; exact (div_le_one hS'_μr_pos).mpr hj_le
        linarith)
    rw [← hprod_v₀, ← hprod_cur, ← hprod_ins] at hmin
    rcases min_cases
      (∏ j ∈ univ \ S, (1 - (μ j - v₀ j) / (1 - ∑ i ∈ S, μ i - ∑ k ∈ univ \ S, v₀ k)))
      (∏ j ∈ univ \ S_ins,
        (1 - (μ j - v j) / (1 - ∑ i ∈ S_ins, μ i - ∑ k ∈ univ \ S_ins, v k))) with
      ⟨hEq, _⟩ | ⟨hEq, _⟩
    · left; rwa [hEq] at hmin
    · right; exact ⟨hSins_lt, by rwa [hEq] at hmin⟩

/-- Corner monotonicity under zero-atom rescaling: if `0 ≤ u i ≤ μ i`, `∑ i, μ i < 1`, and `#T < l`,
then for `μ_tilde i = (μ i - u i) / (1 - ∑ r, u r)` there exists `T' ⊇ T` with `#T' < l` and
`samuelsQSubset μ T' ≤ samuelsQSubset μ_tilde T`. -/
private lemma exists_superset_samuelsQSubset_le_rescaled {l : ℕ} {μ u : Fin l → ℝ}
    (hu0 : ∀ i, 0 ≤ u i) (huμ : ∀ i, u i ≤ μ i) (hsum : ∑ i, μ i < 1)
    {T : Finset (Fin l)} (hT : #T < l) :
    let U := ∑ r, u r
    ∃ T' : Finset (Fin l), T ⊆ T' ∧ #T' < l ∧
      samuelsQSubset μ T' ≤ samuelsQSubset (fun i ↦ (μ i - u i) / (1 - U)) T := by
  intro U
  have hU_le : U ≤ ∑ i, μ i := sum_le_sum fun i _ ↦ huμ i
  have h1U_pos : 0 < 1 - U := by linarith
  -- Notice `(1 - U)` cancels from numerator and denominator of `samuelsQSubset`:
  have hcancel : ∀ (v : Fin l → ℝ) (S : Finset (Fin l)),
      (∀ i, 0 ≤ v i) → (∀ i, v i ≤ μ i) → #S < l →
      samuelsQSubset (fun i ↦ (μ i - v i) / (1 - ∑ r, v r)) S =
        ∏ j ∈ univ \ S, (1 - (μ j - v j) / (1 - ∑ i ∈ S, μ i - ∑ k ∈ univ \ S, v k)) := by
    intro v S hv0 hvμ hSl
    have hV_lt1 : ∑ r, v r < 1 := (sum_le_sum fun i _ ↦ hvμ i).trans_lt hsum
    have h1V : 1 - ∑ r, v r ≠ 0 := (sub_pos.mpr hV_lt1).ne'
    rw [samuelsQSubset]
    refine prod_congr rfl fun j _ ↦ ?_
    have hden_eq : 1 - ∑ i ∈ S, (μ i - v i) / (1 - ∑ r, v r) =
        (1 - ∑ i ∈ S, μ i - ∑ k ∈ univ \ S, v k) / (1 - ∑ r, v r) := by
      have hv_split : ∑ r, v r = (∑ i ∈ S, v i) + ∑ k ∈ univ \ S, v k := by
        have h := (sum_add_sum_compl S v).symm; rwa [compl_eq_univ_sdiff] at h
      rw [← Finset.sum_div, sum_sub_distrib]
      field_simp
      linarith
    rw [hden_eq, div_div_div_cancel_right₀ h1V]
  -- Induct on `#((univ \ T).filter fun r ↦ u r ≠ 0)` across all `(u, T)`!
  suffices hall : ∀ (m : ℕ) (v : Fin l → ℝ) (S : Finset (Fin l)),
      (∀ i, 0 ≤ v i) → (∀ i, v i ≤ μ i) → #S < l →
      #((univ \ S).filter fun r ↦ v r ≠ 0) = m →
      ∃ T' : Finset (Fin l), S ⊆ T' ∧ #T' < l ∧
        samuelsQSubset μ T' ≤
          ∏ j ∈ univ \ S, (1 - (μ j - v j) / (1 - ∑ i ∈ S, μ i - ∑ k ∈ univ \ S, v k)) by
    rcases hall _ u T hu0 huμ hT rfl with ⟨T', hsub, hlt, hle⟩
    exact ⟨T', hsub, hlt, hle.trans_eq (hcancel u T hu0 huμ hT).symm⟩
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro v S hv0 hvμ hSl hm
    by_cases hex : ∃ r ∈ univ \ S, v r ≠ 0
    · rcases hex with ⟨r, hr_compl, hvr_ne⟩
      let v₀ : Fin l → ℝ := Function.update v r 0
      rcases rescaled_prod_zero_or_insert_le hv0 hvμ hsum hr_compl with
        hle_zero | ⟨hSins_lt, hle_ins⟩
      · have hv₀0 : ∀ i, 0 ≤ v₀ i := fun i ↦ by
          by_cases hi : i = r
          · rw [hi]; simp [v₀]
          · simpa [v₀, hi] using hv0 i
        have hv₀μ : ∀ i, v₀ i ≤ μ i := fun i ↦ by
          by_cases hi : i = r
          · rw [hi]; simp [v₀, (hv0 r).trans (hvμ r)]
          · simpa [v₀, hi] using hvμ i
        have hm₀ : #((univ \ S).filter fun x ↦ v₀ x ≠ 0) < m := by
          rw [← hm]
          refine card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
          · rcases mem_filter.mp hx with ⟨hxS, hne⟩
            have hxr : x ≠ r := fun h ↦ by subst h; simp [v₀] at hne
            exact mem_filter.mpr ⟨hxS, by simpa [v₀, hxr] using hne⟩
          · have hr_in : r ∈ (univ \ S).filter (fun x ↦ v x ≠ 0) :=
              mem_filter.mpr ⟨hr_compl, hvr_ne⟩
            have := (mem_filter.mp (hsub hr_in)).2
            simp [v₀] at this
        rcases ih _ hm₀ v₀ S hv₀0 hv₀μ hSl rfl with ⟨T', hsub, hlt, hT'⟩
        exact ⟨T', hsub, hlt, hT'.trans hle_zero⟩
      · have hm_ins : #((univ \ insert r S).filter fun x ↦ v x ≠ 0) < m := by
          rw [← hm]
          refine card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
          · rcases mem_filter.mp hx with ⟨hxS, hne⟩
            exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,
              fun h ↦ (mem_sdiff.mp hxS).2 (mem_insert_of_mem h)⟩, hne⟩
          · have hr_in : r ∈ (univ \ S).filter (fun x ↦ v x ≠ 0) :=
              mem_filter.mpr ⟨hr_compl, hvr_ne⟩
            exact (mem_sdiff.mp (mem_filter.mp (hsub hr_in)).1).2 (mem_insert_self r S)
        rcases ih _ hm_ins v (insert r S) hv0 hvμ hSins_lt rfl with ⟨T', hsub, hlt, hT'⟩
        exact ⟨T', (subset_insert r S).trans hsub, hlt, hT'.trans hle_ins⟩
    · push Not at hex
      have hzero_compl : ∑ k ∈ univ \ S, v k = 0 :=
        sum_eq_zero fun r hr ↦ hex r hr
      refine ⟨S, Subset.rfl, hSl, le_of_eq ?_⟩
      rw [samuelsQSubset, hzero_compl, sub_zero]
      exact prod_congr rfl fun j hj ↦ by rw [hex j hj, sub_zero]

/-- **Zero-Atom Reduction Theorem**: to prove `samuelsMinQ μ ≤ samuelsInf μ` for a given `l ≥ 1`
and `μ : Fin l → ℝ` (`∀ i, 0 ≤ μ i`, `Monotone μ`, `∑ i, μ i < 1`), it suffices to prove that
every zero-atom law `(q, v)` (`q i ∈ [0, 1]`, `0 ≤ v i`, `∑ i, q i * v i < 1`) satisfies
`samuelsQSubset (fun i ↦ q i * v i) T ≤ zeroAtomSurvival q v` for some proper subset `T` (`#T < l`).
-/
theorem samuelsMinQ_le_samuelsInf_of_zeroAtom {l : ℕ} {μ : Fin l → ℝ}
    (hnn : ∀ i, 0 ≤ μ i) (hmono : Monotone μ) (hsum : ∑ i, μ i < 1)
    (hzero : ∀ (q v : Fin l → ℝ),
      (∀ i, q i ∈ Set.Icc (0 : ℝ) 1) → (∀ i, 0 ≤ v i) → ∑ i, q i * v i < 1 →
      ∃ T : Finset (Fin l), #T < l ∧
        samuelsQSubset (fun i ↦ q i * v i) T ≤ zeroAtomSurvival q v) :
    samuelsMinQ μ ≤ samuelsInf μ := by
  have hne : {p : ℝ | ∃ ν : Fin l → Measure ℝ,
      (∀ i, IsProbabilityMeasure (ν i)) ∧
      (∀ i, ν i (Set.Iio 0) = 0) ∧
      (∀ i, Integrable id (ν i)) ∧
      (∀ i, ∫ x, x ∂(ν i) = μ i) ∧
      (Measure.pi ν).real {x : Fin l → ℝ | ∑ i, x i < 1} = p}.Nonempty := by
    let ν₀ : Fin l → Measure ℝ := fun i ↦ Measure.dirac (μ i)
    refine ⟨(Measure.pi ν₀).real {x | ∑ i, x i < 1}, ν₀, fun _ ↦ inferInstance,
      fun i ↦ by simp [ν₀, Measure.dirac_apply' _ measurableSet_Iio, hnn i],
      fun i ↦ integrable_dirac (a := μ i) eNorm_lt_top,
      fun i ↦ by simp [ν₀], rfl⟩
  refine le_csInf hne ?_
  rintro _ ⟨ν, hprob, hsupp, hint, hexp, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases exists_twoPoint_tuple_le_measureReal_add_eps hnn hsum ν hprob hsupp hint hexp hε with
    ⟨p, u, w, hp, huw, hmean_2pt, hle_eps⟩
  let U : ℝ := ∑ r, u r
  have hU_lt1 : U < 1 := (sum_le_sum fun i _ ↦ (huw i).2.1).trans_lt hsum
  have h1U_pos : 0 < 1 - U := sub_pos.mpr hU_lt1
  let v : Fin l → ℝ := fun i ↦ (w i - u i) / (1 - U)
  have hv_nn : ∀ i, 0 ≤ v i := fun i ↦
    div_nonneg (sub_nonneg.mpr ((huw i).2.1.trans (huw i).2.2.1)) h1U_pos.le
  have hqv_eq : (fun i ↦ p i * v i) = fun i ↦ (μ i - u i) / (1 - U) := by
    ext i
    dsimp only [v]
    have hm := hmean_2pt i
    have hpu : p i * (w i - u i) = μ i - u i := by linarith
    rw [← mul_div_assoc, hpu]
  have hsum_qv : ∑ i, p i * v i < 1 := by
    rw [hqv_eq, ← Finset.sum_div, sum_sub_distrib]
    exact (div_lt_one h1U_pos).mpr (by dsimp only [U]; linarith)
  rcases hzero p v hp hv_nn hsum_qv with ⟨T, hT_lt, hT_le⟩
  rw [hqv_eq] at hT_le
  rcases exists_superset_samuelsQSubset_le_rescaled
    (fun i ↦ (huw i).1) (fun i ↦ (huw i).2.1) hsum hT_lt with ⟨T', _, hT'_lt, hT'_le⟩
  have hsurv_eq : zeroAtomSurvival p v =
      (Measure.pi fun i ↦ twoPointMeasure (p i) (u i) (w i)).real
        {x : Fin l → ℝ | ∑ i, x i < 1} := by
    classical
    rw [measureReal_pi_twoPointMeasure_sum_lt p u w hp 1, zeroAtomSurvival_eq_sum]
    refine sum_congr rfl fun S _ ↦ ?_
    have hsplit : (∑ i ∈ S, w i) + ∑ i ∈ univ \ S, u i = U + ∑ i ∈ S, (w i - u i) := by
      have hU : U = (∑ i ∈ S, u i) + ∑ i ∈ univ \ S, u i := by
        have h := (sum_add_sum_compl S u).symm; rwa [compl_eq_univ_sdiff] at h
      rw [hU, sum_sub_distrib]; ring
    have hsum_v : ∑ i ∈ S, v i = (∑ i ∈ S, (w i - u i)) / (1 - U) := by
      dsimp only [v]; rw [← Finset.sum_div]
    have hiff : ∑ i ∈ S, v i < 1 ↔ (∑ i ∈ S, w i) + ∑ i ∈ univ \ S, u i < 1 := by
      rw [hsplit, hsum_v, div_lt_one h1U_pos]
      constructor <;> intro h <;> linarith
    by_cases h1 : ∑ i ∈ S, v i < 1
    · have h2 := hiff.mp h1
      simp only [h1, h2, ↓reduceIte]
    · have h2 : ¬ ((∑ i ∈ S, w i) + ∑ i ∈ univ \ S, u i < 1) := fun h ↦ h1 (hiff.mpr h)
      simp only [h1, h2, ↓reduceIte]
  calc samuelsMinQ μ
      ≤ samuelsQSubset μ T' := samuelsMinQ_le_samuelsQSubset hnn hmono hsum hT'_lt
    _ ≤ samuelsQSubset (fun i ↦ (μ i - u i) / (1 - U)) T := hT'_le
    _ ≤ zeroAtomSurvival p v := hT_le
    _ = (Measure.pi fun i ↦ twoPointMeasure (p i) (u i) (w i)).real
          {x : Fin l → ℝ | ∑ i, x i < 1} := hsurv_eq
    _ ≤ (Measure.pi ν).real {x : Fin l → ℝ | ∑ i, x i < 1} + ε := hle_eps

end ZeroAtomReduction

/-- At `T = univ`, the empty survival product `samuelsQSubset μ univ` equals `1`. -/
@[simp]
theorem samuelsQSubset_univ {l : ℕ} (μ : Fin l → ℝ) :
    samuelsQSubset μ univ = 1 := by
  simp [samuelsQSubset]

end ProbabilityTheory
