module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.InformationTheory.Renyi.Divergence
public import PaperLib.InformationTheory.Renyi.Entropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.InformationTheory.Renyi.Monotonicity
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Variational Distances, Base-$q$ Rényi Metrics, and Divergence Bridges

This module defines total variation ($\ell_1$) distance `PaperLib.InformationTheory.tvDistPMF` and
$p$-variational distance `PaperLib.InformationTheory.pVarDist` on finite probability mass
functions, first-coordinate conditional distributions `PaperLib.InformationTheory.condFstPMF`,
base-$q$ Rényi entropy `PaperLib.InformationTheory.renyiEntropyBase`, base-$q$ Rényi divergence
`PaperLib.InformationTheory.renyiDivBase`, base-$q$ Kullback–Leibler divergence
`PaperLib.InformationTheory.klDivBase`, and base-$q$ mutual information
`PaperLib.InformationTheory.mutualInfoBase` and `PaperLib.InformationTheory.mutualInfoRVBase`, and
proves the quantitative metric and divergence bridges (`prop:lhs-bridges`).

## Main declarations

- `PaperLib.InformationTheory.tvDistPMF`, `PaperLib.InformationTheory.tvDistPMF_def`,
  `PaperLib.InformationTheory.tvDistPMF_self`, `PaperLib.InformationTheory.tvDistPMF_comm`,
  `PaperLib.InformationTheory.tvDistPMF_nonneg`, `PaperLib.InformationTheory.tvDistPMF_triangle`:
  $\ell_1$ total variation distance on finite `PMF`s.
- `PaperLib.InformationTheory.pVarDist`, `PaperLib.InformationTheory.pVarDist_def`,
  `PaperLib.InformationTheory.pVarDist_self`, `PaperLib.InformationTheory.pVarDist_comm`,
  `PaperLib.InformationTheory.pVarDist_nonneg`,
  `PaperLib.InformationTheory.pVarDist_rpow_eq_of_pos`,
  `PaperLib.InformationTheory.pVarDist_pow_nat_eq`: $p$-variational distance
  $\mathbb{V}_p(p_1, p_2)$ and its $p$-th power identities.
- `PaperLib.InformationTheory.condFstPMF`, `PaperLib.InformationTheory.condFstPMF_def`,
  `PaperLib.InformationTheory.condFstPMF_apply`,
  `PaperLib.InformationTheory.toReal_condFstPMF_apply`,
  `PaperLib.InformationTheory.support_condFstPMF`: conditional distribution of the first
  coordinate given a supported second-coordinate outcome.
- `PaperLib.InformationTheory.renyiEntropyBase`, `PaperLib.InformationTheory.renyiEntropyBase_def`,
  `PaperLib.InformationTheory.renyiEntropyBase_fintype`,
  `PaperLib.InformationTheory.renyiDivBase`, `PaperLib.InformationTheory.renyiDivBase_def`,
  `PaperLib.InformationTheory.renyiDivBase_fintype_of_ac`,
  `PaperLib.InformationTheory.renyiDivBase_ofReal_fintype_of_ac`,
  `PaperLib.InformationTheory.klDivBase`, `PaperLib.InformationTheory.klDivBase_def`,
  `PaperLib.InformationTheory.klDivBase_eq`,
  `PaperLib.InformationTheory.klDivBase_fintype_of_ac`,
  `PaperLib.InformationTheory.mutualInfoBase`, `PaperLib.InformationTheory.mutualInfoBase_def`,
  `PaperLib.InformationTheory.mutualInfoRVBase`,
  `PaperLib.InformationTheory.mutualInfoRVBase_def`,
  `PaperLib.InformationTheory.mutualInfoRVBase_pmf_eq`: base-$q$ entropies, divergences, and
  mutual information.
- `PaperLib.InformationTheory.tvDistPMF_le_pVarDist`: $\ell_1$--$\ell_p$ comparison
  $\mathbb{V}(p_1, p_2) \le \mathbb{V}_p(p_1, p_2)$ for $p \ge 1$.
- `PaperLib.InformationTheory.klDivBase_le_renyiDivBase`,
  `PaperLib.InformationTheory.renyiEntropyBase_le_shannon_of_ne_top`,
  `PaperLib.InformationTheory.renyiEntropyBase_le_shannon`: order monotonicity
  $\mathbb{D}^{(q)}(p_1 \Vert p_2) \le \mathbb{D}_\alpha^{(q)}(p_1 \Vert p_2)$ and
  $H_\alpha^{(q)}(p) \le H_1^{(q)}(p)$ for $\alpha \ge 1$.
- `PaperLib.InformationTheory.tvDistPMF_le_sqrt_two_mul_log_mul_klDivBase`: Pinsker inequality
  $\mathbb{V}(p_1, p_2) \le \sqrt{2 (\ln q)\, \mathbb{D}^{(q)}(p_1 \Vert p_2)}$.
- `PaperLib.InformationTheory.renyiDiv_uniform_ne_top`,
  `PaperLib.InformationTheory.renyiDivBase_uniform_le_of_pVarDist_le`: uniform-reference
  $\mathbb{V}_p$-to-$\mathbb{D}_p^{(q)}$ bridge
  $\mathbb{D}_p^{(q)}(p_1 \Vert U_X) \le \frac{p}{p - 1} \log_q(1 + \delta)$.
- `PaperLib.InformationTheory.mutualInfoBase_le_of_forall_pVarDist_le`,
  `PaperLib.InformationTheory.mutualInfoRVBase_le_of_forall_pVarDist_le`: conditional
  $p$-variational smoothing bound on base-$q$ mutual information.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace PaperLib.InformationTheory

section VariationalDistances

/-- Total variation ($\ell_1$) distance $\sum_{x \in X} |p_1(x) - p_2(x)|$ between two
probability mass functions on a finite type `X`. -/
noncomputable def tvDistPMF {X : Type*} [Fintype X] (p₁ p₂ : PMF X) : ℝ :=
  ∑ x : X, |(p₁ x).toReal - (p₂ x).toReal|

/-- Definitional unfolding of `tvDistPMF`. -/
theorem tvDistPMF_def {X : Type*} [Fintype X] (p₁ p₂ : PMF X) :
    tvDistPMF p₁ p₂ = ∑ x : X, |(p₁ x).toReal - (p₂ x).toReal| := by
  rfl

/-- Total variation distance from a probability mass function to itself vanishes. -/
@[simp, grind =]
theorem tvDistPMF_self {X : Type*} [Fintype X] (p : PMF X) :
    tvDistPMF p p = 0 := by
  simp [tvDistPMF_def]

/-- Symmetry of total variation distance `tvDistPMF`. -/
theorem tvDistPMF_comm {X : Type*} [Fintype X] (p₁ p₂ : PMF X) :
    tvDistPMF p₁ p₂ = tvDistPMF p₂ p₁ := by
  simp only [tvDistPMF_def, abs_sub_comm]

/-- Total variation distance `tvDistPMF` is nonnegative. -/
theorem tvDistPMF_nonneg {X : Type*} [Fintype X] (p₁ p₂ : PMF X) :
    0 ≤ tvDistPMF p₁ p₂ :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Triangle inequality for total variation distance `tvDistPMF`. -/
theorem tvDistPMF_triangle {X : Type*} [Fintype X] (p₁ p₂ p₃ : PMF X) :
    tvDistPMF p₁ p₃ ≤ tvDistPMF p₁ p₂ + tvDistPMF p₂ p₃ := by
  rw [tvDistPMF_def, tvDistPMF_def, tvDistPMF_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ abs_sub_le _ _ _

/-- The $p$-variational distance
$\mathbb{V}_p(p_1, p_2) = |X| \left(|X|^{-1} \sum_{x \in X} |p_1(x) - p_2(x)|^p\right)^{1/p}$
between two probability mass functions on a finite type `X`. -/
noncomputable def pVarDist {X : Type*} [Fintype X] (p : ℝ) (p₁ p₂ : PMF X) : ℝ :=
  (Fintype.card X : ℝ) *
    (((Fintype.card X : ℝ)⁻¹ * ∑ x : X, |(p₁ x).toReal - (p₂ x).toReal| ^ p) ^ p⁻¹)

/-- Definitional unfolding of `pVarDist`. -/
theorem pVarDist_def {X : Type*} [Fintype X] (p : ℝ) (p₁ p₂ : PMF X) :
    pVarDist p p₁ p₂ =
      (Fintype.card X : ℝ) *
        (((Fintype.card X : ℝ)⁻¹ * ∑ x : X, |(p₁ x).toReal - (p₂ x).toReal| ^ p) ^ p⁻¹) := by
  rfl

/-- For `p ≠ 0`, the $p$-variational distance from a probability mass function to itself
vanishes. -/
@[simp, grind =]
theorem pVarDist_self {X : Type*} [Fintype X] {p : ℝ} (hp : p ≠ 0) (p₁ : PMF X) :
    pVarDist p p₁ p₁ = 0 := by
  simp [pVarDist_def, Real.zero_rpow hp, Real.zero_rpow (inv_ne_zero hp)]

/-- Symmetry of $p$-variational distance `pVarDist`. -/
theorem pVarDist_comm {X : Type*} [Fintype X] (p : ℝ) (p₁ p₂ : PMF X) :
    pVarDist p p₁ p₂ = pVarDist p p₂ p₁ := by
  simp only [pVarDist_def, abs_sub_comm]

/-- The $p$-variational distance `pVarDist` is nonnegative for all real exponents `p`. -/
theorem pVarDist_nonneg {X : Type*} [Fintype X] (p : ℝ) (p₁ p₂ : PMF X) :
    0 ≤ pVarDist p p₁ p₂ := by
  rw [pVarDist_def]
  positivity

/-- Real power identity for `pVarDist`: for nonempty finite `X` and `0 < p`,
$\mathbb{V}_p(p_1, p_2)^p = |X|^{p - 1} \sum_{x \in X} |p_1(x) - p_2(x)|^p$. -/
theorem pVarDist_rpow_eq_of_pos {X : Type*} [Fintype X] [Nonempty X] {p : ℝ} (hp : 0 < p)
    (p₁ p₂ : PMF X) :
    pVarDist p p₁ p₂ ^ p =
      (Fintype.card X : ℝ) ^ (p - 1) *
        ∑ x : X, |(p₁ x).toReal - (p₂ x).toReal| ^ p := by
  set N : ℝ := (Fintype.card X : ℝ)
  set S : ℝ := ∑ x : X, |(p₁ x).toReal - (p₂ x).toReal| ^ p
  have hN_pos : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hbase_nn : 0 ≤ N⁻¹ * S := mul_nonneg (inv_nonneg.2 hN_pos.le) hS_nn
  rw [pVarDist_def, Real.mul_rpow hN_pos.le (Real.rpow_nonneg hbase_nn _),
    ← Real.rpow_mul hbase_nn, inv_mul_cancel₀ hp.ne', Real.rpow_one, ← mul_assoc]
  congr 1
  rw [← Real.rpow_neg_one N, ← Real.rpow_add hN_pos, sub_eq_add_neg]

/-- Natural power identity for `pVarDist`: for nonempty finite `X` and natural `p ≥ 1`,
$\mathbb{V}_p(p_1, p_2)^p = |X|^{p - 1} \sum_{x \in X} |p_1(x) - p_2(x)|^p$. -/
theorem pVarDist_pow_nat_eq {X : Type*} [Fintype X] [Nonempty X] {p : ℕ} (hp : 1 ≤ p)
    (p₁ p₂ : PMF X) :
    pVarDist p p₁ p₂ ^ p =
      (Fintype.card X : ℝ) ^ (p - 1) * ∑ x : X, |(p₁ x).toReal - (p₂ x).toReal| ^ p := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one hp)
  have h := pVarDist_rpow_eq_of_pos hp_pos p₁ p₂
  rw [Real.rpow_natCast, ← Nat.cast_pred hp, Real.rpow_natCast] at h
  refine h.trans ?_
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ Real.rpow_natCast _ p

end VariationalDistances

section ConditionalPMF

/-- Conditional probability mass function of the first coordinate given `Prod.snd = y`,
defined for `y ∈ (pXY.map Prod.snd).support` by filtering `pXY` on `{z : X × Y | z.2 = y}` and
mapping by `Prod.fst`. -/
noncomputable def condFstPMF {X Y : Type*} (pXY : PMF (X × Y)) (y : Y)
    (hy : y ∈ (pXY.map Prod.snd).support) : PMF X :=
  (pXY.filter {z : X × Y | z.2 = y} (by
    obtain ⟨z, hz, hzy⟩ := (PMF.mem_support_map_iff Prod.snd pXY y).1 hy
    exact ⟨z, hzy, hz⟩)).map Prod.fst

/-- Definitional unfolding of `condFstPMF`. -/
theorem condFstPMF_def {X Y : Type*} (pXY : PMF (X × Y)) (y : Y)
    (hy : y ∈ (pXY.map Prod.snd).support) :
    condFstPMF pXY y hy =
      (pXY.filter {z : X × Y | z.2 = y} (by
        obtain ⟨z, hz, hzy⟩ := (PMF.mem_support_map_iff Prod.snd pXY y).1 hy
        exact ⟨z, hzy, hz⟩)).map Prod.fst := by
  rfl

/-- Pointwise evaluation of `condFstPMF pXY y hy` at `x : X`. -/
@[simp, grind =]
theorem condFstPMF_apply {X Y : Type*} (pXY : PMF (X × Y)) (y : Y)
    (hy : y ∈ (pXY.map Prod.snd).support) (x : X) :
    condFstPMF pXY y hy x = pXY (x, y) / (pXY.map Prod.snd) y := by
  classical
  have hmem : ∃ z ∈ {z : X × Y | z.2 = y}, z ∈ pXY.support := by
    obtain ⟨z, hz, hzy⟩ := (PMF.mem_support_map_iff Prod.snd pXY y).1 hy
    exact ⟨z, hzy, hz⟩
  rw [condFstPMF_def, PMF.map_apply, tsum_eq_single (x, y) fun z hz ↦ by
    by_cases hx : x = z.1
    · have hzy : z.2 ≠ y := fun h ↦ hz (Prod.ext hx.symm h)
      simp [hzy]
    · simp [hx]]
  rw [PMF.filter_apply, Set.indicator_of_mem (rfl : (x, y).2 = y), div_eq_mul_inv]
  have hden : (∑' a', ({z : X × Y | z.2 = y}).indicator pXY a') = (pXY.map Prod.snd) y := by
    rw [PMF.map_apply]
    refine tsum_congr fun z ↦ ?_
    by_cases hzy : z.2 = y
    · simp [hzy]
    · simp [hzy, Ne.symm hzy]
  simp [hden]

/-- Real-valued pointwise evaluation of `condFstPMF pXY y hy` at `x : X`. -/
theorem toReal_condFstPMF_apply {X Y : Type*} (pXY : PMF (X × Y)) (y : Y)
    (hy : y ∈ (pXY.map Prod.snd).support) (x : X) :
    (condFstPMF pXY y hy x).toReal = (pXY (x, y)).toReal / ((pXY.map Prod.snd) y).toReal := by
  rw [condFstPMF_apply, ENNReal.toReal_div]

/-- The support of `condFstPMF pXY y hy` is `{x : X | (x, y) ∈ pXY.support}`. -/
@[simp]
theorem support_condFstPMF {X Y : Type*} (pXY : PMF (X × Y)) (y : Y)
    (hy : y ∈ (pXY.map Prod.snd).support) :
    (condFstPMF pXY y hy).support = {x : X | (x, y) ∈ pXY.support} := by
  ext x
  rw [PMF.mem_support_iff, condFstPMF_apply, ne_eq, ENNReal.div_eq_zero_iff, not_or,
    Set.mem_ofPred_eq, PMF.mem_support_iff]
  exact and_iff_left ((pXY.map Prod.snd).apply_ne_top y)

end ConditionalPMF

section BaseQMeasures

/-- Base-`q` Rényi entropy $H_\alpha^{(q)}(p) = \frac{1}{\ln q} H_\alpha(p)$ of a probability
mass function `p`. -/
noncomputable def renyiEntropyBase {X : Type*} (q : ℝ) (α : ℝ≥0∞) (p : PMF X) : ℝ :=
  (pmfRenyiEntropy α p).toReal / Real.log q

/-- Definitional unfolding of `renyiEntropyBase`. -/
theorem renyiEntropyBase_def {X : Type*} (q : ℝ) (α : ℝ≥0∞) (p : PMF X) :
    renyiEntropyBase q α p = (pmfRenyiEntropy α p).toReal / Real.log q := by
  rfl

/-- Finite-type sum formula for base-`q` Rényi entropy of order `α ∉ {0, 1, ∞}`:
$H_\alpha^{(q)}(p) = \frac{1}{1 - \alpha} \log_q \left(\sum_{x \in X} p(x)^\alpha\right)$. -/
theorem renyiEntropyBase_fintype {X : Type*} [Fintype X] (q : ℝ) {α : ℝ≥0∞}
    (h0 : α ≠ 0) (h1 : α ≠ 1) (htop : α ≠ ∞) (p : PMF X) :
    renyiEntropyBase q α p =
      (1 - α.toReal)⁻¹ * Real.logb q (∑ x : X, (p x).toReal ^ α.toReal) := by
  have hr0 : 0 < α.toReal := ENNReal.toReal_pos h0 htop
  have hr1 : α.toReal ≠ 1 := fun h ↦ h1 ((ENNReal.toReal_eq_one_iff α).1 h)
  obtain ⟨a, ha⟩ := p.support_nonempty
  have hS_pos : 0 < ∑ x : X, (p x).toReal ^ α.toReal :=
    (Real.rpow_pos_of_pos (ENNReal.toReal_pos ((p.mem_support_iff a).1 ha) (p.apply_ne_top a))
      α.toReal).trans_le (Finset.single_le_sum
        (fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _) (Finset.mem_univ a))
  have hnonneg : 0 ≤ (1 - α.toReal)⁻¹ * Real.log (∑ x : X, (p x).toReal ^ α.toReal) := by
    rcases lt_or_gt_of_ne hr1 with hlt | hgt
    · have hge1 : 1 ≤ ∑ x : X, (p x).toReal ^ α.toReal := by
        rw [← p.sum_toReal_eq_one]
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rcases eq_or_ne (p x).toReal 0 with hpx | hpx
        · simp [hpx, Real.zero_rpow hr0.ne']
        · have hle := Real.rpow_le_rpow_of_exponent_ge
            (lt_of_le_of_ne ENNReal.toReal_nonneg hpx.symm)
            (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)) hlt.le
          simpa using hle
      exact mul_nonneg (inv_nonneg.2 (sub_nonneg.2 hlt.le)) (Real.log_nonneg hge1)
    · have hle1 : ∑ x : X, (p x).toReal ^ α.toReal ≤ 1 := by
        rw [← p.sum_toReal_eq_one]
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rcases eq_or_ne (p x).toReal 0 with hpx | hpx
        · simp [hpx, Real.zero_rpow hr0.ne']
        · have hle := Real.rpow_le_rpow_of_exponent_ge
            (lt_of_le_of_ne ENNReal.toReal_nonneg hpx.symm)
            (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)) hgt.le
          simpa using hle
      exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 (sub_nonpos.2 hgt.le))
        (Real.log_nonpos hS_pos.le hle1)
  rw [renyiEntropyBase_def, pmfRenyiEntropy_fintype h0 h1 htop p,
    ENNReal.toReal_ofReal hnonneg, mul_div_assoc, Real.log_div_log]

/-- Base-`q` Rényi divergence $\mathbb{D}_\alpha^{(q)}(p_1 \Vert p_2) =
\frac{1}{\ln q} D_\alpha(p_1 \Vert p_2)$ between two probability mass functions on a measurable
space `X`. -/
noncomputable def renyiDivBase {X : Type*} [MeasurableSpace X] (q : ℝ) (α : ℝ≥0∞)
    (p₁ p₂ : PMF X) : ℝ :=
  (renyiDiv α p₁.toMeasure p₂.toMeasure).toReal / Real.log q

/-- Definitional unfolding of `renyiDivBase`. -/
theorem renyiDivBase_def {X : Type*} [MeasurableSpace X] (q : ℝ) (α : ℝ≥0∞)
    (p₁ p₂ : PMF X) :
    renyiDivBase q α p₁ p₂ = (renyiDiv α p₁.toMeasure p₂.toMeasure).toReal / Real.log q := by
  rfl

/-- Finite-type summation formula for base-`q` Rényi divergence of order `α ∈ (1, ∞)` under
absolute continuity:
$\mathbb{D}_\alpha^{(q)}(p_1 \Vert p_2) =
\frac{1}{\alpha - 1} \log_q \left(\sum_{x \in X} p_1(x)^\alpha p_2(x)^{1 - \alpha}\right)$. -/
theorem renyiDivBase_fintype_of_ac {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (q : ℝ) {α : ℝ≥0∞} (hα : 1 < α) (hαtop : α ≠ ∞)
    {p₁ p₂ : PMF X} (hac : ∀ x : X, p₂ x = 0 → p₁ x = 0) :
    renyiDivBase q α p₁ p₂ =
      (α.toReal - 1)⁻¹ *
        Real.logb q (∑ x : X, (p₁ x).toReal ^ α.toReal * (p₂ x).toReal ^ (1 - α.toReal)) := by
  classical
  have hα₀ : α ≠ 0 := (zero_lt_one.trans hα).ne'
  have hα₁ : α ≠ 1 := hα.ne'
  have hr1 : 1 < α.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hαtop).2 hα
  have hr0 : 0 < α.toReal := zero_lt_one.trans hr1
  have hmeas_ac : ∀ x : X, p₂.toMeasure {x} = 0 → p₁.toMeasure {x} = 0 := fun x hx ↦ by
    rw [p₂.toMeasure_apply_singleton x (measurableSet_singleton x)] at hx
    rw [p₁.toMeasure_apply_singleton x (measurableSet_singleton x), hac x hx]
  have hsum_nn : 0 ≤ ∑ x : X, (p₁ x).toReal ^ α.toReal * (p₂ x).toReal ^ (1 - α.toReal) :=
    Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hhell : hellingerIntegral α.toReal p₁.toMeasure p₂.toMeasure =
      ENNReal.ofReal (∑ x : X, (p₁ x).toReal ^ α.toReal * (p₂ x).toReal ^ (1 - α.toReal)) := by
    rw [hellingerIntegral_fintype_of_one_lt p₁.toMeasure hr1, ite_eq_left hmeas_ac,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
        mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
          (Real.rpow_nonneg ENNReal.toReal_nonneg _),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : X ↦ p₂ x ≠ 0)]
    have hzero : ∑ x ∈ Finset.univ.filter (fun x : X ↦ ¬ p₂ x ≠ 0),
        ENNReal.ofReal ((p₁ x).toReal ^ α.toReal * (p₂ x).toReal ^ (1 - α.toReal)) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hp₂0 : p₂ x = 0 := not_not.1 (Finset.mem_filter.1 hx).2
        simp [hac x hp₂0, Real.zero_rpow hr0.ne']
    rw [hzero, add_zero]
    have hfilt : Finset.univ.filter (fun x : X ↦ 0 < p₂.toMeasure {x}) =
        Finset.univ.filter (fun x : X ↦ p₂ x ≠ 0) := by
      ext x
      simp [pos_iff_ne_zero]
    rw [hfilt]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hp₂0 : p₂ x ≠ 0 := (Finset.mem_filter.1 hx).2
    have hp₁_nn : 0 ≤ (p₁ x).toReal := ENNReal.toReal_nonneg
    have hp₂_pos : 0 < (p₂ x).toReal := ENNReal.toReal_pos hp₂0 (p₂.apply_ne_top x)
    rw [p₁.toMeasure_apply_singleton x (measurableSet_singleton x),
      p₂.toMeasure_apply_singleton x (measurableSet_singleton x),
      ← ENNReal.ofReal_toReal (p₁.apply_ne_top x), ← ENNReal.ofReal_toReal (p₂.apply_ne_top x),
      ENNReal.ofReal_rpow_of_nonneg hp₁_nn hr0.le,
      ENNReal.ofReal_rpow_of_pos hp₂_pos,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hp₁_nn _),
      ENNReal.toReal_ofReal hp₁_nn, ENNReal.toReal_ofReal hp₂_pos.le]
  have hH_ge1 : 1 ≤ hellingerIntegral α.toReal p₁.toMeasure p₂.toMeasure :=
    one_le_hellingerIntegral hr1
  have hsum_ge1 : 1 ≤ ∑ x : X, (p₁ x).toReal ^ α.toReal * (p₂ x).toReal ^ (1 - α.toReal) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hhell ▸ hH_ge1)
    simpa [ENNReal.toReal_ofReal hsum_nn] using h1
  have hsum_pos : 0 < ∑ x : X, (p₁ x).toReal ^ α.toReal * (p₂ x).toReal ^ (1 - α.toReal) :=
    zero_lt_one.trans_le hsum_ge1
  have hdiv_nn : 0 ≤ (α.toReal - 1)⁻¹ *
      Real.log (∑ x : X, (p₁ x).toReal ^ α.toReal * (p₂ x).toReal ^ (1 - α.toReal)) :=
    mul_nonneg (inv_nonneg.2 (sub_nonneg.2 hr1.le)) (Real.log_nonneg hsum_ge1)
  rw [renyiDivBase_def, renyiDiv_of_ne hα₀ hα₁ hαtop, hhell,
    ENNReal.log_ofReal_of_pos hsum_pos, ← EReal.coe_mul, EReal.real_coe_toENNReal,
    ENNReal.toReal_ofReal hdiv_nn, mul_div_assoc, Real.log_div_log]

/-- Real-order specialization of `renyiDivBase_fintype_of_ac` for `1 < p`:
$\mathbb{D}_p^{(q)}(p_1 \Vert p_2) =
\frac{1}{p - 1} \log_q \left(\sum_{x \in X} p_1(x)^p p_2(x)^{1 - p}\right)$. -/
theorem renyiDivBase_ofReal_fintype_of_ac {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (q : ℝ) {p : ℝ} (hp : 1 < p) {p₁ p₂ : PMF X}
    (hac : ∀ x : X, p₂ x = 0 → p₁ x = 0) :
    renyiDivBase q (ENNReal.ofReal p) p₁ p₂ =
      (p - 1)⁻¹ * Real.logb q (∑ x : X, (p₁ x).toReal ^ p * (p₂ x).toReal ^ (1 - p)) := by
  have hp0 : 0 ≤ p := (zero_lt_one.trans hp).le
  rw [renyiDivBase_fintype_of_ac q (ENNReal.one_lt_ofReal.2 hp) ENNReal.ofReal_ne_top hac,
    ENNReal.toReal_ofReal hp0]

/-- Base-`q` Kullback–Leibler divergence $\mathbb{D}^{(q)}(p_1 \Vert p_2) =
\frac{1}{\ln q} D_{\mathrm{KL}}(p_1 \Vert p_2)$ between two probability mass functions. -/
noncomputable def klDivBase {X : Type*} [MeasurableSpace X] (q : ℝ) (p₁ p₂ : PMF X) : ℝ :=
  renyiDivBase q 1 p₁ p₂

/-- Definitional unfolding of `klDivBase` as `renyiDivBase q 1 p₁ p₂`. -/
theorem klDivBase_def {X : Type*} [MeasurableSpace X] (q : ℝ) (p₁ p₂ : PMF X) :
    klDivBase q p₁ p₂ = renyiDivBase q 1 p₁ p₂ := by
  rfl

/-- Evaluation of `klDivBase` in terms of `klDiv`:
$\mathbb{D}^{(q)}(p_1 \Vert p_2) = \frac{1}{\ln q} D_{\mathrm{KL}}(p_1 \Vert p_2)$. -/
theorem klDivBase_eq {X : Type*} [MeasurableSpace X] (q : ℝ) (p₁ p₂ : PMF X) :
    klDivBase q p₁ p₂ = (klDiv p₁.toMeasure p₂.toMeasure).toReal / Real.log q := by
  rw [klDivBase_def, renyiDivBase_def, renyiDiv_one]

/-- Finite-type summation formula for base-`q` Kullback–Leibler divergence when `p₂` charges every
singleton of `X`:
$\mathbb{D}^{(q)}(p_1 \Vert p_2) = \sum_{x \in X} p_1(x) \log_q \frac{p_1(x)}{p_2(x)}$. -/
theorem klDivBase_fintype_of_ac {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (q : ℝ) {p₁ p₂ : PMF X} (hp₂ : ∀ x : X, p₂ x ≠ 0) :
    klDivBase q p₁ p₂ =
      ∑ x : X, (p₁ x).toReal * Real.logb q ((p₁ x).toReal / (p₂ x).toReal) := by
  have hmeas : ∀ x : X, p₂.toMeasure {x} ≠ 0 := fun x ↦ by
    rw [p₂.toMeasure_apply_singleton x (measurableSet_singleton x)]
    exact hp₂ x
  rw [klDivBase_eq, TauCeti.klDiv_eq_ofReal_sum_log_singleton hmeas]
  have huniv₁ : p₁.toMeasure.real Set.univ = 1 := by simp [Measure.real]
  have huniv₂ : p₂.toMeasure.real Set.univ = 1 := by simp [Measure.real]
  rw [huniv₁, huniv₂, add_sub_cancel_right]
  have hsum_eq : (∑ x : X, p₁.toMeasure.real {x} *
      Real.log (p₁.toMeasure.real {x} / p₂.toMeasure.real {x})) =
      ∑ x : X, (p₁ x).toReal * Real.log ((p₁ x).toReal / (p₂ x).toReal) :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [Measure.real, Measure.real,
        p₁.toMeasure_apply_singleton x (measurableSet_singleton x),
        p₂.toMeasure_apply_singleton x (measurableSet_singleton x)]
  rw [hsum_eq]
  have hnonneg : 0 ≤ ∑ x : X, (p₁ x).toReal * Real.log ((p₁ x).toReal / (p₂ x).toReal) := by
    have hterm : ∀ x : X,
        (p₁ x).toReal - (p₂ x).toReal ≤ (p₁ x).toReal * Real.log ((p₁ x).toReal / (p₂ x).toReal) :=
      fun x ↦ by
        have hp₂_pos : 0 < (p₂ x).toReal := ENNReal.toReal_pos (hp₂ x) (p₂.apply_ne_top x)
        rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p₁ x)) with hp₁0 | hp₁_pos
        · simp [← hp₁0, hp₂_pos.le]
        · have hlog := Real.log_le_sub_one_of_pos (div_pos hp₂_pos hp₁_pos)
          have hmul := mul_le_mul_of_nonneg_left hlog hp₁_pos.le
          rw [mul_sub, mul_one, mul_div_cancel₀ _ hp₁_pos.ne',
            ← inv_div (p₁ x).toReal (p₂ x).toReal, Real.log_inv] at hmul
          linarith
    calc
      (0 : ℝ) = ∑ x : X, ((p₁ x).toReal - (p₂ x).toReal) := by
            rw [Finset.sum_sub_distrib, p₁.sum_toReal_eq_one, p₂.sum_toReal_eq_one, sub_self]
      _ ≤ ∑ x : X, (p₁ x).toReal * Real.log ((p₁ x).toReal / (p₂ x).toReal) :=
            Finset.sum_le_sum fun x _ ↦ hterm x
  rw [ENNReal.toReal_ofReal hnonneg, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_div_assoc, Real.log_div_log]

/-- Base-`q` mutual information $I^{(q)}(p_{XY}) = \frac{1}{\ln q} I(p_{XY})$ of a joint
probability mass function on `X × Y`. -/
noncomputable def mutualInfoBase {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (q : ℝ) (pXY : PMF (X × Y)) : ℝ :=
  (mutualInfo pXY.toMeasure).toReal / Real.log q

/-- Definitional unfolding of `mutualInfoBase`. -/
theorem mutualInfoBase_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (q : ℝ) (pXY : PMF (X × Y)) :
    mutualInfoBase q pXY = (mutualInfo pXY.toMeasure).toReal / Real.log q := by
  rfl

/-- Base-`q` mutual information $I_P^{(q)}(X; Y) = \frac{1}{\ln q} I_P(X; Y)$ of two random
variables under a measure `P`. -/
noncomputable def mutualInfoRVBase {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] (q : ℝ) (Xrv : Ω → X) (Yrv : Ω → Y) (P : Measure Ω) : ℝ :=
  (mutualInfoRV Xrv Yrv P).toReal / Real.log q

/-- Definitional unfolding of `mutualInfoRVBase`. -/
theorem mutualInfoRVBase_def {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] (q : ℝ) (Xrv : Ω → X) (Yrv : Ω → Y) (P : Measure Ω) :
    mutualInfoRVBase q Xrv Yrv P = (mutualInfoRV Xrv Yrv P).toReal / Real.log q := by
  rfl

/-- On a finite measurable singleton space `Ω`, base-`q` mutual information of random variables
under `P.toMeasure` agrees with `mutualInfoBase` of the joint pushforward `PMF`. -/
theorem mutualInfoRVBase_pmf_eq {Ω X Y : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (q : ℝ) (Xrv : Ω → X) (Yrv : Ω → Y) (P : PMF Ω) :
    mutualInfoRVBase q Xrv Yrv P.toMeasure =
      mutualInfoBase q (P.map fun ω ↦ (Xrv ω, Yrv ω)) := by
  have hmeas : Measurable (fun ω ↦ (Xrv ω, Yrv ω)) :=
    fun s _ ↦ (Set.toFinite _).measurableSet
  rw [mutualInfoRVBase_def, mutualInfoBase_def, mutualInfoRV_def, PMF.toMeasure_map _ P hmeas]

end BaseQMeasures

section DivergenceBridges

/-- **$\ell_1$--$\ell_p$ variational comparison**: for all probability mass functions `p₁, p₂` on a
finite type `X` and all `p ≥ 1`, $\mathbb{V}(p_1, p_2) \le \mathbb{V}_p(p_1, p_2)$. -/
theorem tvDistPMF_le_pVarDist {X : Type*} [Fintype X] {p : ℝ} (hp : 1 ≤ p) (p₁ p₂ : PMF X) :
    tvDistPMF p₁ p₂ ≤ pVarDist p p₁ p₂ := by
  have hne : Nonempty X := p₁.support_nonempty.nonempty
  set N : ℝ := (Fintype.card X : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have hmean := Real.arith_mean_le_rpow_mean Finset.univ (fun _ ↦ N⁻¹)
    (fun x ↦ |(p₁ x).toReal - (p₂ x).toReal|)
    (fun _ _ ↦ inv_nonneg.2 hN_pos.le)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hN_pos.ne'])
    (fun _ _ ↦ abs_nonneg _) hp
  simp_rw [← Finset.mul_sum, one_div] at hmean
  have hmul := mul_le_mul_of_nonneg_left hmean hN_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul] at hmul
  exact hmul

/-- **Order monotonicity of base-`q` Rényi divergence**: for `q > 1` and `α ≥ 1`,
$\mathbb{D}^{(q)}(p_1 \Vert p_2) \le \mathbb{D}_\alpha^{(q)}(p_1 \Vert p_2)$ whenever
$D_\alpha(p_1 \Vert p_2) < \infty$. -/
theorem klDivBase_le_renyiDivBase {X : Type*} [MeasurableSpace X] {q : ℝ} (hq : 1 < q)
    {α : ℝ≥0∞} (hα : 1 ≤ α) {p₁ p₂ : PMF X}
    (hfin : renyiDiv α p₁.toMeasure p₂.toMeasure ≠ ⊤) :
    klDivBase q p₁ p₂ ≤ renyiDivBase q α p₁ p₂ := by
  rw [klDivBase_def, renyiDivBase_def, renyiDivBase_def]
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono hfin (renyiDiv_mono hα))
    (Real.log_pos hq).le

/-- **Order monotonicity of base-`q` Rényi entropy** when Shannon entropy is finite: for `q > 1`
and `α ≥ 1`, $H_\alpha^{(q)}(p) \le H_1^{(q)}(p)$. -/
theorem renyiEntropyBase_le_shannon_of_ne_top {X : Type*} {q : ℝ} (hq : 1 < q)
    {α : ℝ≥0∞} (hα : 1 ≤ α) {p : PMF X} (hfin : pmfShannonEntropy p ≠ ⊤) :
    renyiEntropyBase q α p ≤ renyiEntropyBase q 1 p := by
  rw [renyiEntropyBase_def, renyiEntropyBase_def]
  have h1 : pmfRenyiEntropy 1 p ≠ ⊤ := by simpa using hfin
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono h1 (pmfRenyiEntropy_anti p hα))
    (Real.log_pos hq).le

/-- **Order monotonicity of base-`q` Rényi entropy on finite types**: for `q > 1` and `α ≥ 1`,
$H_\alpha^{(q)}(p) \le H_1^{(q)}(p)$. -/
theorem renyiEntropyBase_le_shannon {X : Type*} [Finite X] {q : ℝ} (hq : 1 < q)
    {α : ℝ≥0∞} (hα : 1 ≤ α) (p : PMF X) :
    renyiEntropyBase q α p ≤ renyiEntropyBase q 1 p := by
  cases nonempty_fintype X
  exact renyiEntropyBase_le_shannon_of_ne_top hq hα
    (pmfShannonEntropy_fintype p ▸ ENNReal.ofReal_ne_top)

/-- **Pinsker inequality in base `q`**: for `q > 1` and finite `D_KL(p₁ ‖ p₂)`,
$\mathbb{V}(p_1, p_2) \le \sqrt{2 (\ln q)\, \mathbb{D}^{(q)}(p_1 \Vert p_2)}$. -/
theorem tvDistPMF_le_sqrt_two_mul_log_mul_klDivBase {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {q : ℝ} (hq : 1 < q) {p₁ p₂ : PMF X}
    (hfin : klDiv p₁.toMeasure p₂.toMeasure ≠ ⊤) :
    tvDistPMF p₁ p₂ ≤ Real.sqrt (2 * Real.log q * klDivBase q p₁ p₂) := by
  classical
  let A : Set X := {x : X | (p₂ x).toReal ≤ (p₁ x).toReal}
  have hA : MeasurableSet A := (Set.toFinite A).measurableSet
  have hreal_apply : ∀ p : PMF X,
      p.toMeasure.real A = ∑ x : X, A.indicator (fun y ↦ (p y).toReal) x := fun p ↦ by
    rw [Measure.real, p.toMeasure_apply hA, tsum_fintype,
      ENNReal.toReal_sum fun x _ ↦ by by_cases hx : x ∈ A <;> simp [hx, p.apply_ne_top x]]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ A <;> simp [hx]
  have hdiff : p₁.toMeasure.real A - p₂.toMeasure.real A = 2⁻¹ * tvDistPMF p₁ p₂ := by
    have hsum0 : ∑ x : X, ((p₁ x).toReal - (p₂ x).toReal) = 0 := by
      rw [Finset.sum_sub_distrib, p₁.sum_toReal_eq_one, p₂.sum_toReal_eq_one, sub_self]
    have hpoint : ∀ x : X, 2 * (A.indicator (fun y ↦ (p₁ y).toReal) x -
        A.indicator (fun y ↦ (p₂ y).toReal) x) =
        |(p₁ x).toReal - (p₂ x).toReal| + ((p₁ x).toReal - (p₂ x).toReal) := fun x ↦ by
      by_cases hx : x ∈ A
      · have hle : (p₂ x).toReal ≤ (p₁ x).toReal := hx
        simp only [Set.indicator_of_mem hx, abs_of_nonneg (sub_nonneg.2 hle)]; ring
      · have hlt : (p₁ x).toReal < (p₂ x).toReal := not_le.1 hx
        simp only [Set.indicator_of_notMem hx, sub_zero, mul_zero, abs_of_neg (sub_neg.2 hlt)]
        ring
    have hmul2 : 2 * (p₁.toMeasure.real A - p₂.toMeasure.real A) = tvDistPMF p₁ p₂ := by
      rw [hreal_apply p₁, hreal_apply p₂, ← Finset.sum_sub_distrib, Finset.mul_sum]
      simp_rw [hpoint, Finset.sum_add_distrib, hsum0, add_zero, tvDistPMF_def]
    linarith
  have hpinsker := TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := p₁.toMeasure)
    (ν := p₂.toMeasure) hA
  rw [hdiff] at hpinsker
  have hle_real : 2⁻¹ * tvDistPMF p₁ p₂ ^ 2 ≤ (klDiv p₁.toMeasure p₂.toMeasure).toReal := by
    have h := ENNReal.toReal_mono hfin hpinsker
    rw [ENNReal.toReal_ofReal (by positivity)] at h; linarith
  have hkl_eq : (klDiv p₁.toMeasure p₂.toMeasure).toReal = Real.log q * klDivBase q p₁ p₂ := by
    rw [klDivBase_eq, mul_div_cancel₀ _ (Real.log_pos hq).ne']
  exact Real.le_sqrt_of_sq_le (by linarith)

private lemma renyiDiv_ne_top_of_ac {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {α : ℝ≥0∞} (hα : 1 < α) (hαtop : α ≠ ∞)
    {p₁ p₂ : PMF X} (hac : ∀ x : X, p₂ x = 0 → p₁ x = 0) :
    renyiDiv α p₁.toMeasure p₂.toMeasure ≠ ⊤ := by
  cases nonempty_fintype X
  have hα₀ : α ≠ 0 := (zero_lt_one.trans hα).ne'
  have hα₁ : α ≠ 1 := hα.ne'
  have hr1 : 1 < α.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hαtop).2 hα
  have hmeas_ac : ∀ x : X, p₂.toMeasure {x} = 0 → p₁.toMeasure {x} = 0 := fun x hx ↦ by
    rw [p₂.toMeasure_apply_singleton x (measurableSet_singleton x)] at hx
    rw [p₁.toMeasure_apply_singleton x (measurableSet_singleton x), hac x hx]
  have hH_ne0 : hellingerIntegral α.toReal p₁.toMeasure p₂.toMeasure ≠ 0 :=
    (zero_lt_one.trans_le (one_le_hellingerIntegral hr1)).ne'
  have hH_ne_top : hellingerIntegral α.toReal p₁.toMeasure p₂.toMeasure ≠ ⊤ := by
    rw [hellingerIntegral_fintype_of_one_lt p₁.toMeasure hr1, ite_eq_left hmeas_ac]
    refine ne_of_lt (ENNReal.sum_lt_top.2 fun x hx ↦ ENNReal.mul_lt_top ?_ ?_)
    · exact ENNReal.rpow_lt_top_of_nonneg (zero_le_one.trans hr1.le) (measure_ne_top p₁.toMeasure _)
    · have hpos : p₂.toMeasure {x} ≠ 0 := (Finset.mem_filter.1 hx).2.ne'
      have hp₂_pos : 0 < (p₂ x).toReal :=
        ENNReal.toReal_pos (by simpa [p₂.toMeasure_apply_singleton x (measurableSet_singleton x)]
          using hpos) (p₂.apply_ne_top x)
      rw [p₂.toMeasure_apply_singleton x (measurableSet_singleton x),
        ← ENNReal.ofReal_toReal (p₂.apply_ne_top x), ENNReal.ofReal_rpow_of_pos hp₂_pos]
      exact ENNReal.ofReal_lt_top
  rw [renyiDiv_of_ne hα₀ hα₁ hαtop, ENNReal.log_pos_real hH_ne0 hH_ne_top,
    ← EReal.coe_mul, EReal.real_coe_toENNReal]
  exact ENNReal.ofReal_ne_top

/-- Finiteness of supercritical Rényi divergence `renyiDiv (ENNReal.ofReal p)` (`1 < p`) against
the uniform distribution `PMF.uniformFintype X` on a finite nonempty type `X`. -/
theorem renyiDiv_uniform_ne_top {X : Type*} [Fintype X] [Nonempty X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p : ℝ} (hp : 1 < p) (p₁ : PMF X) :
    renyiDiv (ENNReal.ofReal p) p₁.toMeasure (PMF.uniformFintype X).toMeasure ≠ ⊤ := by
  refine renyiDiv_ne_top_of_ac (ENNReal.one_lt_ofReal.2 hp) ENNReal.ofReal_ne_top fun x hx ↦ ?_
  simp [PMF.uniformFintype_apply, ENNReal.natCast_ne_top] at hx

private lemma sum_rpow_uniform_le {X : Type*} [Fintype X] [Nonempty X] {p : ℝ} (hp : 1 < p)
    (p₁ : PMF X) :
    ∑ x : X, (p₁ x).toReal ^ p * (PMF.uniformFintype X x).toReal ^ (1 - p) ≤
      (1 + pVarDist p p₁ (PMF.uniformFintype X)) ^ p := by
  set N : ℝ := (Fintype.card X : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have hp_pos : 0 < p := zero_lt_one.trans hp
  let f : X → ℝ := fun _ ↦ N ^ (-(1 / p))
  let g : X → ℝ := fun x ↦ N ^ (1 - 1 / p) * ((p₁ x).toReal - N⁻¹)
  have hfg : ∀ x : X, f x + g x = N ^ (1 - 1 / p) * (p₁ x).toReal := fun x ↦ by
    dsimp [f, g]
    have hpow : N ^ (1 - 1 / p) * N⁻¹ = N ^ (-(1 / p)) := by
      rw [← Real.rpow_neg_one N, ← Real.rpow_add hN_pos]
      congr 1
      ring
    linarith
  have hterm_lhs : ∀ x : X,
      (p₁ x).toReal ^ p * (PMF.uniformFintype X x).toReal ^ (1 - p) = |f x + g x| ^ p :=
    fun x ↦ by
      rw [hfg x, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hN_pos.le _) ENNReal.toReal_nonneg),
        Real.mul_rpow (Real.rpow_nonneg hN_pos.le _) ENNReal.toReal_nonneg,
        ← Real.rpow_mul hN_pos.le,
        show (1 - 1 / p) * p = p - 1 by field_simp [hp_pos.ne'],
        PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ← Real.rpow_neg_one N, ← Real.rpow_mul hN_pos.le,
        show (-1 : ℝ) * (1 - p) = p - 1 by ring, mul_comm]
  have hf_norm : (∑ x : X, |f x| ^ p) ^ (1 / p) = 1 := by
    have hsum : ∑ x : X, |f x| ^ p = 1 := by
      have hterm : ∀ x : X, |f x| ^ p = N⁻¹ := fun x ↦ by
        dsimp [f]
        rw [abs_of_nonneg (Real.rpow_nonneg hN_pos.le _), ← Real.rpow_mul hN_pos.le,
          show -(1 / p) * p = -1 by field_simp [hp_pos.ne'], Real.rpow_neg_one N]
      rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_inv_cancel₀ hN_pos.ne']
    rw [hsum, Real.one_rpow]
  have hg_norm : (∑ x : X, |g x| ^ p) ^ (1 / p) = pVarDist p p₁ (PMF.uniformFintype X) := by
    have hsum : ∑ x : X, |g x| ^ p = pVarDist p p₁ (PMF.uniformFintype X) ^ p := by
      rw [pVarDist_rpow_eq_of_pos hp_pos, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [g, N]
      rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        abs_mul, abs_of_nonneg (Real.rpow_nonneg hN_pos.le _),
        Real.mul_rpow (Real.rpow_nonneg hN_pos.le _) (abs_nonneg _),
        ← Real.rpow_mul hN_pos.le,
        show (1 - 1 / p) * p = p - 1 by field_simp [hp_pos.ne']]
    rw [hsum, ← Real.rpow_mul (pVarDist_nonneg p p₁ (PMF.uniformFintype X)),
      mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hmink := Real.Lp_add_le Finset.univ f g hp.le
  rw [hf_norm, hg_norm] at hmink
  simp_rw [hterm_lhs]
  have hsum_nn : 0 ≤ ∑ x : X, |f x + g x| ^ p :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  calc
    ∑ x : X, |f x + g x| ^ p
        = ((∑ x : X, |f x + g x| ^ p) ^ (1 / p)) ^ p := by
          rw [← Real.rpow_mul hsum_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    _ ≤ (1 + pVarDist p p₁ (PMF.uniformFintype X)) ^ p :=
          Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn _) hmink hp_pos.le

private lemma uniformFintype_toReal_pos {X : Type*} [Fintype X] [Nonempty X] (x : X) :
    0 < (PMF.uniformFintype X x).toReal := by
  rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  exact inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)

private lemma logb_sum_le_div_mul_logb {q p δ S : ℝ} (hq : 1 < q) (hp : 1 < p) (hδ : 0 ≤ δ)
    (hS_pos : 0 < S) (hS_le : S ≤ (1 + δ) ^ p) :
    (p - 1)⁻¹ * Real.logb q S ≤ (p / (p - 1)) * Real.logb q (1 + δ) := by
  have hlog_le : Real.logb q S ≤ Real.logb q ((1 + δ) ^ p) :=
    Real.logb_le_logb_of_le hq hS_pos hS_le
  have hlog_rpow : Real.logb q ((1 + δ) ^ p) = p * Real.logb q (1 + δ) := by
    rw [← Real.log_div_log, Real.log_rpow (by linarith : 0 < 1 + δ), mul_div_assoc,
      Real.log_div_log]
  rw [hlog_rpow] at hlog_le
  calc
    (p - 1)⁻¹ * Real.logb q S
        ≤ (p - 1)⁻¹ * (p * Real.logb q (1 + δ)) :=
          mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.2 (sub_pos.2 hp).le)
    _ = (p / (p - 1)) * Real.logb q (1 + δ) := by ring

/-- **Uniform-reference $\mathbb{V}_p$-to-$\mathbb{D}_p^{(q)}$ bridge**: for `q > 1`, `p > 1`, and
`δ ≥ 0`, if $\mathbb{V}_p(p_1, U_X) \le \delta$, then
$\mathbb{D}_p^{(q)}(p_1 \Vert U_X) \le \frac{p}{p - 1} \log_q(1 + \delta)$. -/
theorem renyiDivBase_uniform_le_of_pVarDist_le {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {q p δ : ℝ} (hq : 1 < q) (hp : 1 < p)
    (hδ : 0 ≤ δ) (p₁ : PMF X) (hpVar : pVarDist p p₁ (PMF.uniformFintype X) ≤ δ) :
    renyiDivBase q (ENNReal.ofReal p) p₁ (PMF.uniformFintype X) ≤
      (p / (p - 1)) * Real.logb q (1 + δ) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hac : ∀ x : X, PMF.uniformFintype X x = 0 → p₁ x = 0 := fun x hx ↦ by
    simp [PMF.uniformFintype_apply, ENNReal.natCast_ne_top] at hx
  rw [renyiDivBase_ofReal_fintype_of_ac q hp hac]
  set S : ℝ := ∑ x : X, (p₁ x).toReal ^ p * (PMF.uniformFintype X x).toReal ^ (1 - p)
  obtain ⟨a, ha⟩ := p₁.support_nonempty
  have hS_pos : 0 < S := by
    have ha_pos : 0 < (p₁ a).toReal :=
      ENNReal.toReal_pos ((p₁.mem_support_iff a).1 ha) (p₁.apply_ne_top a)
    exact (mul_pos (Real.rpow_pos_of_pos ha_pos p)
      (Real.rpow_pos_of_pos (uniformFintype_toReal_pos a) (1 - p))).trans_le
      (Finset.single_le_sum (fun _ _ ↦ mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        (Real.rpow_nonneg ENNReal.toReal_nonneg _)) (Finset.mem_univ a))
  have hS_le : S ≤ (1 + δ) ^ p :=
    (sum_rpow_uniform_le hp p₁).trans
      (Real.rpow_le_rpow (by linarith [pVarDist_nonneg p p₁ (PMF.uniformFintype X)])
        (by linarith) hp_pos.le)
  exact logb_sum_le_div_mul_logb hq hp hδ hS_pos hS_le

private lemma toMeasure_prod_pmf {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (p : PMF X) (q : PMF Y) :
    (p.prod q).toMeasure = p.toMeasure.prod q.toMeasure := by
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [(p.prod q).toMeasure_apply (hs.prod ht), p.toMeasure_apply hs, q.toMeasure_apply ht,
    _root_.tsum_prod']
  have hpoint : ∀ x y, (s ×ˢ t).indicator (p.prod q) (x, y) =
      s.indicator p x * t.indicator q y := fun x y ↦ by
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ t <;> simp [hx, hy]
  simp_rw [hpoint, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

/-- **Conditional $p$-variational smoothing bound on base-`q` mutual information**: if for every
$y \in \mathrm{supp}(p_Y)$, the conditional distribution $p_{X \mid Y = y}$ satisfies
$\mathbb{V}_p(p_{X \mid Y = y}, U_X) \le \delta$, then
$I^{(q)}(p_{XY}) \le \frac{p}{p - 1} \log_q(1 + \delta)$. -/
theorem mutualInfoBase_le_of_forall_pVarDist_le {X Y : Type*} [Fintype X] [Nonempty X]
    [Finite Y] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {q p δ : ℝ} (hq : 1 < q) (hp : 1 < p)
    (hδ : 0 ≤ δ) (pXY : PMF (X × Y))
    (hpVar : ∀ (y : Y) (hy : y ∈ (pXY.map Prod.snd).support),
      pVarDist p (condFstPMF pXY y hy) (PMF.uniformFintype X) ≤ δ) :
    mutualInfoBase q pXY ≤ (p / (p - 1)) * Real.logb q (1 + δ) := by
  classical
  cases nonempty_fintype Y
  set u : PMF X := PMF.uniformFintype X
  set pY : PMF Y := pXY.map Prod.snd
  have hsnd_eq : pXY.toMeasure.snd = pY.toMeasure :=
    PMF.toMeasure_map Prod.snd pXY measurable_snd
  have hmi_le_kl : mutualInfo pXY.toMeasure ≤ klDiv pXY.toMeasure (u.prod pY).toMeasure := by
    rw [toMeasure_prod_pmf u pY, ← hsnd_eq, klDiv_prod_snd_eq_mutualInfo_add]
    exact le_self_add
  have hkl_le_renyi : klDiv pXY.toMeasure (u.prod pY).toMeasure ≤
      renyiDiv (ENNReal.ofReal p) pXY.toMeasure (u.prod pY).toMeasure := by
    rw [← renyiDiv_one]
    exact renyiDiv_mono (ENNReal.one_le_ofReal.2 hp.le)
  have hac_prod : ∀ z : X × Y, (u.prod pY) z = 0 → pXY z = 0 := by
    rintro ⟨x, y⟩ hz
    rw [PMF.prod_apply, mul_eq_zero] at hz
    rcases hz with hu0 | hy0
    · simp [u, PMF.uniformFintype_apply, ENNReal.natCast_ne_top] at hu0
    · have hsum_y : pY y = ∑ x' : X, pXY (x', y) := pXY.map_snd_apply_fintype y
      rw [hsum_y, Finset.sum_eq_zero_iff] at hy0
      exact hy0 x (Finset.mem_univ x)
  have hne_top : renyiDiv (ENNReal.ofReal p) pXY.toMeasure (u.prod pY).toMeasure ≠ ⊤ :=
    renyiDiv_ne_top_of_ac (ENNReal.one_lt_ofReal.2 hp) ENNReal.ofReal_ne_top hac_prod
  have hmi_le_base : mutualInfoBase q pXY ≤ renyiDivBase q (ENNReal.ofReal p) pXY (u.prod pY) := by
    rw [mutualInfoBase_def, renyiDivBase_def]
    exact div_le_div_of_nonneg_right
      (ENNReal.toReal_mono hne_top (hmi_le_kl.trans hkl_le_renyi)) (Real.log_pos hq).le
  rw [renyiDivBase_ofReal_fintype_of_ac q hp hac_prod] at hmi_le_base
  have hp_pos : 0 < p := zero_lt_one.trans hp
  set S : ℝ := ∑ z : X × Y, (pXY z).toReal ^ p * ((u.prod pY) z).toReal ^ (1 - p)
  obtain ⟨⟨x₀, y₀⟩, hz₀⟩ := pXY.support_nonempty
  have hS_pos : 0 < S := by
    have hz₀_pos : 0 < (pXY (x₀, y₀)).toReal :=
      ENNReal.toReal_pos ((pXY.mem_support_iff (x₀, y₀)).1 hz₀) (pXY.apply_ne_top (x₀, y₀))
    have hy₀_pos : 0 < (pY y₀).toReal :=
      ENNReal.toReal_pos ((pY.mem_support_iff y₀).1
        ((PMF.mem_support_map_iff Prod.snd pXY y₀).2 ⟨(x₀, y₀), hz₀, rfl⟩))
        (pY.apply_ne_top y₀)
    have hprod_pos : 0 < ((u.prod pY) (x₀, y₀)).toReal := by
      rw [PMF.prod_apply, ENNReal.toReal_mul]
      exact mul_pos (uniformFintype_toReal_pos x₀) hy₀_pos
    exact (mul_pos (Real.rpow_pos_of_pos hz₀_pos p)
      (Real.rpow_pos_of_pos hprod_pos (1 - p))).trans_le
      (Finset.single_le_sum (fun _ _ ↦ mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        (Real.rpow_nonneg ENNReal.toReal_nonneg _)) (Finset.mem_univ (x₀, y₀)))
  have hS_le : S ≤ (1 + δ) ^ p := by
    have hS_eq : S = ∑ y : Y, ∑ x : X,
        (pXY (x, y)).toReal ^ p * ((u x).toReal * (pY y).toReal) ^ (1 - p) := by
      dsimp only [S]; rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      rw [PMF.prod_apply, ENNReal.toReal_mul]
    rw [hS_eq]
    calc
      ∑ y : Y, ∑ x : X, (pXY (x, y)).toReal ^ p * ((u x).toReal * (pY y).toReal) ^ (1 - p)
          ≤ ∑ y : Y, (pY y).toReal * (1 + δ) ^ p := by
            refine Finset.sum_le_sum fun y _ ↦ ?_
            by_cases hy : y ∈ pY.support
            · have hy_pos : 0 < (pY y).toReal :=
                ENNReal.toReal_pos ((pY.mem_support_iff y).1 hy) (pY.apply_ne_top y)
              have hinner_eq : (∑ x : X,
                  (pXY (x, y)).toReal ^ p * ((u x).toReal * (pY y).toReal) ^ (1 - p)) =
                  (pY y).toReal * ∑ x : X,
                    (condFstPMF pXY y hy x).toReal ^ p * (u x).toReal ^ (1 - p) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                have hpxy : (pXY (x, y)).toReal =
                    (pY y).toReal * (condFstPMF pXY y hy x).toReal := by
                  rw [toReal_condFstPMF_apply, mul_div_cancel₀ _ hy_pos.ne']
                rw [hpxy, Real.mul_rpow hy_pos.le ENNReal.toReal_nonneg,
                  Real.mul_rpow ENNReal.toReal_nonneg hy_pos.le]
                have hy_pow : (pY y).toReal ^ p * (pY y).toReal ^ (1 - p) = (pY y).toReal := by
                  rw [← Real.rpow_add hy_pos, add_sub_cancel, Real.rpow_one]
                calc
                  ((pY y).toReal ^ p * (condFstPMF pXY y hy x).toReal ^ p) *
                      ((u x).toReal ^ (1 - p) * (pY y).toReal ^ (1 - p))
                      = ((pY y).toReal ^ p * (pY y).toReal ^ (1 - p)) *
                          ((condFstPMF pXY y hy x).toReal ^ p * (u x).toReal ^ (1 - p)) := by ring
                  _ = (pY y).toReal *
                        ((condFstPMF pXY y hy x).toReal ^ p * (u x).toReal ^ (1 - p)) := by
                        rw [hy_pow]
              rw [hinner_eq]
              refine mul_le_mul_of_nonneg_left ?_ hy_pos.le
              exact (sum_rpow_uniform_le hp (condFstPMF pXY y hy)).trans
                (Real.rpow_le_rpow (by linarith [pVarDist_nonneg p (condFstPMF pXY y hy) u])
                  (by linarith [hpVar y hy]) hp_pos.le)
            · have hy0 : pY y = 0 := (pY.apply_eq_zero_iff y).2 hy
              have hxy0 : ∀ x : X, pXY (x, y) = 0 := fun x ↦ by
                have hsum_y : pY y = ∑ x' : X, pXY (x', y) := pXY.map_snd_apply_fintype y
                rw [hy0, eq_comm, Finset.sum_eq_zero_iff] at hsum_y
                exact hsum_y x (Finset.mem_univ x)
              simp [hy0, hxy0, Real.zero_rpow hp_pos.ne']
      _ = (1 + δ) ^ p := by rw [← Finset.sum_mul, pY.sum_toReal_eq_one, one_mul]
  exact hmi_le_base.trans (logb_sum_le_div_mul_logb hq hp hδ hS_pos hS_le)

/-- **Conditional $p$-variational smoothing bound for random variables**: for random variables
`Xrv : Ω → X` and `Yrv : Ω → Y` under `P : PMF Ω`, if every conditional law given `Yrv = y` is
within `δ` of `PMF.uniformFintype X` in `pVarDist`, then
$I_P^{(q)}(X; Y) \le \frac{p}{p - 1} \log_q(1 + \delta)$. -/
theorem mutualInfoRVBase_le_of_forall_pVarDist_le {Ω X Y : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype X] [Nonempty X] [Finite Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {q p δ : ℝ} (hq : 1 < q) (hp : 1 < p)
    (hδ : 0 ≤ δ) (Xrv : Ω → X) (Yrv : Ω → Y) (P : PMF Ω)
    (hpVar : ∀ (y : Y) (hy : y ∈ ((P.map fun ω ↦ (Xrv ω, Yrv ω)).map Prod.snd).support),
      pVarDist p (condFstPMF (P.map fun ω ↦ (Xrv ω, Yrv ω)) y hy)
        (PMF.uniformFintype X) ≤ δ) :
    mutualInfoRVBase q Xrv Yrv P.toMeasure ≤ (p / (p - 1)) * Real.logb q (1 + δ) := by
  rw [mutualInfoRVBase_pmf_eq]
  exact mutualInfoBase_le_of_forall_pVarDist_le hq hp hδ _ hpVar

end DivergenceBridges

section Witnesses

/-- Concrete non-vacuity and bridge sharpness witness on `Bool` and `Bool × Bool`:
exhibits a non-uniform binary distribution $p_1$ with exact $\mathbb{V}(p_1, U_{\mathrm{Bool}}) =
\mathbb{V}_2(p_1, U_{\mathrm{Bool}}) = \frac{1}{2}$ and strictly positive base-2 Rényi
divergence satisfying $0 < \mathbb{D}_2^{(2)}(p_1 \Vert U_{\mathrm{Bool}}) \le
2 \log_2(3/2)$, together with a correlated joint binary distribution satisfying the conditional
$2$-variational smoothing bound. -/
private theorem exists_bool_lhs_distance_bridges_witness :
    ∃ (p₁ : PMF Bool) (pXY : PMF (Bool × Bool)),
      tvDistPMF p₁ (PMF.uniformFintype Bool) = 1 / 2 ∧
      pVarDist 2 p₁ (PMF.uniformFintype Bool) = 1 / 2 ∧
      0 < renyiDivBase 2 (ENNReal.ofReal 2) p₁ (PMF.uniformFintype Bool) ∧
      renyiDivBase 2 (ENNReal.ofReal 2) p₁ (PMF.uniformFintype Bool) ≤
        (2 / (2 - 1 : ℝ)) * Real.logb 2 (1 + 1 / 2) ∧
      0 < mutualInfoBase 2 pXY ∧
      mutualInfoBase 2 pXY ≤ (2 / (2 - 1 : ℝ)) * Real.logb 2 (1 + 1 / 2) := by
  let w₁ : Bool → ℝ≥0∞ := fun b ↦ ENNReal.ofReal (if b then 3 / 4 else 1 / 4)
  have hw₁ : ∑ b : Bool, w₁ b = 1 := by
    rw [Fintype.sum_bool]; dsimp [w₁]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  let p₁ : PMF Bool := PMF.ofFintype w₁ hw₁
  have hp₁_true : (p₁ true).toReal = 3 / 4 := by
    dsimp [p₁, w₁]; rw [ENNReal.toReal_ofReal (by norm_num)]
  have hp₁_false : (p₁ false).toReal = 1 / 4 := by
    dsimp [p₁, w₁]; rw [ENNReal.toReal_ofReal (by norm_num)]
  have hu_apply : ∀ b : Bool, (PMF.uniformFintype Bool b).toReal = 1 / 2 := fun b ↦ by
    rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_bool]
    norm_num
  have htv : tvDistPMF p₁ (PMF.uniformFintype Bool) = 1 / 2 := by
    rw [tvDistPMF_def, Fintype.sum_bool, hp₁_true, hp₁_false, hu_apply true, hu_apply false]
    norm_num
  have hpvar : pVarDist 2 p₁ (PMF.uniformFintype Bool) = 1 / 2 := by
    rw [pVarDist_def, Fintype.sum_bool, Fintype.card_bool, hp₁_true, hp₁_false,
      hu_apply true, hu_apply false]
    norm_num
  have hdiv_pos : 0 < renyiDivBase 2 (ENNReal.ofReal 2) p₁ (PMF.uniformFintype Bool) := by
    have hac : ∀ b : Bool, PMF.uniformFintype Bool b = 0 → p₁ b = 0 := fun b hb ↦ by
      simp [PMF.uniformFintype_apply] at hb
    rw [renyiDivBase_ofReal_fintype_of_ac 2 one_lt_two hac, Fintype.sum_bool,
      hp₁_true, hp₁_false, hu_apply true, hu_apply false]
    norm_num
    exact Real.logb_pos one_lt_two (by norm_num)
  have hdiv_le : renyiDivBase 2 (ENNReal.ofReal 2) p₁ (PMF.uniformFintype Bool) ≤
      (2 / (2 - 1 : ℝ)) * Real.logb 2 (1 + 1 / 2) :=
    renyiDivBase_uniform_le_of_pVarDist_le one_lt_two one_lt_two (by norm_num) p₁ hpvar.le
  let wXY : Bool × Bool → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (if z.1 = z.2 then 3 / 8 else 1 / 8)
  have hhalf_eq : ENNReal.ofReal (3 / 8) + ENNReal.ofReal (1 / 8) = ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hwXY : ∑ z : Bool × Bool, wXY z = 1 := by
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_bool]; dsimp [wXY]
    rw [hhalf_eq, add_comm (ENNReal.ofReal (1 / 8)), hhalf_eq,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  let pXY : PMF (Bool × Bool) := PMF.ofFintype wXY hwXY
  have hpX_val : ∀ x : Bool, (pXY.map Prod.fst) x = ENNReal.ofReal (1 / 2) := fun x ↦ by
    rw [pXY.map_fst_apply_fintype, Fintype.sum_bool]
    cases x <;> dsimp [pXY, wXY] <;> [rw [add_comm]; skip] <;> exact hhalf_eq
  have hpY_val : ∀ y : Bool, (pXY.map Prod.snd) y = ENNReal.ofReal (1 / 2) := fun y ↦ by
    rw [pXY.map_snd_apply_fintype, Fintype.sum_bool]
    cases y <;> dsimp [pXY, wXY] <;> [rw [add_comm]; skip] <;> exact hhalf_eq
  have hcond_pvar : ∀ (y : Bool) (hy : y ∈ (pXY.map Prod.snd).support),
      pVarDist 2 (condFstPMF pXY y hy) (PMF.uniformFintype Bool) ≤ 1 / 2 := fun y hy ↦ by
    rw [pVarDist_def, Fintype.sum_bool, Fintype.card_bool, toReal_condFstPMF_apply,
      toReal_condFstPMF_apply, hpY_val y, ENNReal.toReal_ofReal (by norm_num),
      hu_apply true, hu_apply false]
    cases y <;> simp [pXY, wXY] <;> norm_num
  have hmi_le : mutualInfoBase 2 pXY ≤ (2 / (2 - 1 : ℝ)) * Real.logb 2 (1 + 1 / 2) :=
    mutualInfoBase_le_of_forall_pVarDist_le one_lt_two one_lt_two (by norm_num) pXY hcond_pvar
  have hmi_pos : 0 < mutualInfoBase 2 pXY := by
    rw [mutualInfoBase_def]; refine div_pos ?_ (Real.log_pos one_lt_two)
    have hfst : ∀ x : Bool, pXY.toMeasure (Prod.fst ⁻¹' {x}) = ENNReal.ofReal (1 / 2) := fun x ↦ by
      rw [← Measure.map_apply measurable_fst (measurableSet_singleton x),
        PMF.toMeasure_map Prod.fst pXY measurable_fst,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), hpX_val x]
    have hsnd : ∀ y : Bool, pXY.toMeasure (Prod.snd ⁻¹' {y}) = ENNReal.ofReal (1 / 2) := fun y ↦ by
      rw [← Measure.map_apply measurable_snd (measurableSet_singleton y),
        PMF.toMeasure_map Prod.snd pXY measurable_snd,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), hpY_val y]
    have hac : pXY.toMeasure ≪ (pXY.toMeasure.fst.prod pXY.toMeasure.snd) := by
      refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
      rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
      refine Finset.sum_eq_zero fun ⟨x, y⟩ hz ↦ ?_
      have h0 := measure_mono_null (Set.singleton_subset_iff.2 ((Set.toFinite s).mem_toFinset.1 hz))
        hs
      rw [← Set.singleton_prod_singleton, Measure.prod_prod,
        Measure.fst_apply (measurableSet_singleton x),
        Measure.snd_apply (measurableSet_singleton y), hfst x, hsnd y,
        ← ENNReal.ofReal_mul (by norm_num)] at h0
      simp at h0
    refine ENNReal.toReal_pos (fun h0 ↦ ?_)
      (by rw [mutualInfo_def]; exact klDiv_ne_top hac Integrable.of_finite)
    rw [mutualInfo_eq_zero_iff] at h0
    have hdiag := congrArg (fun m : Measure (Bool × Bool) ↦ m ({true} ×ˢ {true})) h0
    rw [Measure.prod_prod, Measure.fst_apply (measurableSet_singleton _),
      Measure.snd_apply (measurableSet_singleton _), Set.singleton_prod_singleton,
      pXY.toMeasure_apply_singleton _ (measurableSet_singleton _), hfst true, hsnd true,
      ← ENNReal.ofReal_mul (by norm_num)] at hdiag
    have hdiag_real := congrArg ENNReal.toReal hdiag
    dsimp [pXY, wXY] at hdiag_real
    rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)] at hdiag_real
    norm_num at hdiag_real
  exact ⟨p₁, pXY, htv, hpvar, hdiv_pos, hdiv_le, hmi_pos, hmi_le⟩

end Witnesses

end PaperLib.InformationTheory
