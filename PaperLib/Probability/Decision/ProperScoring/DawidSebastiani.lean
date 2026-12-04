/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Decision.ProperScoring.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Dawid–Sebastiani and Marginal Dawid–Sebastiani Scoring Rules

Properness and mean–variance identifiability of the Dawid–Sebastiani score (DSS) on `ℝ` and its
coordinatewise marginal version `ProbabilityTheory.marginalDSS` on `EuclideanSpace ℝ ι`, together
with Gaussian strict properness and explicit `ℝ` and `EuclideanSpace ℝ (Fin 2)` examples.

## Main definitions

- `ProbabilityTheory.dawidSebastianiScoreReal`, `ProbabilityTheory.dawidSebastianiScore`,
  `ProbabilityTheory.marginalDSS`: parametric, univariate, and coordinate-marginal Dawid–Sebastiani
  scoring rules.

## Main results

- `ProbabilityTheory.integral_dawidSebastianiScoreReal`,
  `ProbabilityTheory.dawidSebastianiScore_proper`, `ProbabilityTheory.dawidSebastianiScore_eq_iff`,
  `ProbabilityTheory.dawidSebastianiScore_self_le`,
  `ProbabilityTheory.dawidSebastianiScore_expected_eq_iff`,
  `ProbabilityTheory.isStrictlyProperScoringRuleReal_dawidSebastianiScore_gaussian`: exact expected
  score, properness, mean–variance uniqueness, and Gaussian strict properness.
- `ProbabilityTheory.integral_marginalDSS`, `ProbabilityTheory.marginalDSS_self_le`,
  `ProbabilityTheory.marginalDSS_expected_eq_iff`: marginal expected score, properness, and
  coordinatewise mean–variance recovery on `EuclideanSpace ℝ ι`.
- `ProbabilityTheory.dawidSebastianiScore_gaussianReal_strict_lt`,
  `ProbabilityTheory.marginalDSS_fin2_strict_lt`: Gaussian and `Fin 2` strict-gap examples.

## References

* A. P. Dawid and P. Sebastiani, *Coherent dispersion criteria for optimal experimental design*,
  Annals of Statistics **27** (1999), no. 1, 65–81.
* T. Gneiting and A. E. Raftery, *Strictly proper scoring rules, prediction, and estimation*,
  Journal of the American Statistical Association **102** (2007), no. 477, 359–378,
  doi:10.1198/016214506000001437.
-/

public section

open MeasureTheory
open scoped NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Dawid–Sebastiani Score and Marginal DSS -/

section DawidSebastiani

/-- Pointwise Dawid–Sebastiani score `log σ² + (x - μ)² / σ²` for mean `μ` and variance `σsq`. -/
@[expose] noncomputable def dawidSebastianiScoreReal (μ σsq x : ℝ) : ℝ :=
  Real.log σsq + (x - μ) ^ 2 / σsq

/-- Unfolding formula for `ProbabilityTheory.dawidSebastianiScoreReal`. -/
lemma dawidSebastianiScoreReal_def (μ σsq x : ℝ) :
    dawidSebastianiScoreReal μ σsq x = Real.log σsq + (x - μ) ^ 2 / σsq := rfl

/-- Evaluation of `dawidSebastianiScoreReal` at the mean `μ`. -/
@[simp, grind =] lemma dawidSebastianiScoreReal_self (μ σsq : ℝ) :
    dawidSebastianiScoreReal μ σsq μ = Real.log σsq := by simp [dawidSebastianiScoreReal_def]

/-- Dawid–Sebastiani scoring rule `S(Q, x)` on `Measure ℝ` using mean and variance of `Q`. -/
@[expose] noncomputable def dawidSebastianiScore (Q : Measure ℝ) (x : ℝ) : ℝ :=
  dawidSebastianiScoreReal (∫ y, y ∂Q) (Var[id; Q]) x

/-- Unfolding formula for `ProbabilityTheory.dawidSebastianiScore`. -/
lemma dawidSebastianiScore_def (Q : Measure ℝ) (x : ℝ) :
    dawidSebastianiScore Q x = dawidSebastianiScoreReal (∫ y, y ∂Q) (Var[id; Q]) x := rfl

/-- Coordinate-marginal Dawid–Sebastiani scoring rule `S_i(Q, x)` on `EuclideanSpace ℝ ι`. -/
@[expose] noncomputable def marginalDSS {ι : Type*} (i : ι) (Q : Measure (EuclideanSpace ℝ ι))
    (x : EuclideanSpace ℝ ι) : ℝ :=
  dawidSebastianiScoreReal (∫ y, y i ∂Q) (Var[fun y : EuclideanSpace ℝ ι ↦ y i; Q]) (x i)

/-- Unfolding formula for `ProbabilityTheory.marginalDSS`. -/
lemma marginalDSS_def {ι : Type*} (i : ι) (Q : Measure (EuclideanSpace ℝ ι))
    (x : EuclideanSpace ℝ ι) : marginalDSS i Q x =
      dawidSebastianiScoreReal (∫ y, y i ∂Q) (Var[fun y : EuclideanSpace ℝ ι ↦ y i; Q]) (x i) :=
  rfl

/-- Integrability of `dawidSebastianiScoreReal μ σsq` under finite `P` with `MemLp id 2 P`. -/
@[fun_prop]
lemma integrable_dawidSebastianiScoreReal {P : Measure ℝ} [IsFiniteMeasure P]
    (hP : MemLp id 2 P) (μ σsq : ℝ) : Integrable (dawidSebastianiScoreReal μ σsq) P :=
  (integrable_const (Real.log σsq)).add ((hP.sub (memLp_const μ)).integrable_sq.div_const σsq)

/-- Exact expected-score identity for `dawidSebastianiScoreReal` under `P` with `MemLp id 2 P`. -/
theorem integral_dawidSebastianiScoreReal {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (μ σsq : ℝ) : ∫ x, dawidSebastianiScoreReal μ σsq x ∂P =
      Real.log σsq + (Var[id; P] + (∫ x, x ∂P - μ) ^ 2) / σsq := by
  set m := ∫ x, x ∂P
  have hcent_lp : MemLp (fun x ↦ x - m) 2 P := hP.sub (memLp_const m)
  have hcross_int : Integrable (fun x ↦ 2 * (m - μ) * (x - m)) P :=
    (hcent_lp.integrable one_le_two).const_mul _
  have hcross_zero : ∫ x, 2 * (m - μ) * (x - m) ∂P = 0 := by
    have hsub : ∫ x, x - m ∂P = (∫ x, x ∂P) - ∫ _ : ℝ, m ∂P :=
      integral_sub (hP.integrable one_le_two) (integrable_const m)
    rw [integral_const_mul, hsub, integral_const, probReal_univ, smul_eq_mul, one_mul]
    simp [m]
  have hint_sq : ∫ x, (x - μ) ^ 2 ∂P = Var[id; P] + (m - μ) ^ 2 := by
    have hadd1 := integral_add hcent_lp.integrable_sq
      (hcross_int.add (integrable_const ((m - μ) ^ 2)))
    have hadd2 := integral_add hcross_int (integrable_const ((m - μ) ^ 2))
    simp only [Pi.add_apply] at hadd1 hadd2
    rw [show (fun x ↦ (x - μ) ^ 2) = fun x ↦ (x - m) ^ 2 + (2 * (m - μ) * (x - m) + (m - μ) ^ 2)
        from funext fun _ ↦ by ring, hadd1, hadd2, hcross_zero, zero_add, integral_const,
      probReal_univ, smul_eq_mul, one_mul, variance_eq_integral measurable_id.aemeasurable]
    rfl
  have hadd_top : ∫ x, Real.log σsq + (x - μ) ^ 2 / σsq ∂P =
      (∫ _ : ℝ, Real.log σsq ∂P) + ∫ x, (x - μ) ^ 2 / σsq ∂P :=
    integral_add (integrable_const _) ((hP.sub (memLp_const μ)).integrable_sq.div_const σsq)
  simp only [dawidSebastianiScoreReal_def]
  rw [hadd_top, integral_const, probReal_univ, smul_eq_mul, one_mul, integral_div, hint_sq]

/-- Properness of `dawidSebastianiScoreReal` in parameter form for `0 < Var[id; P]`, `0 < σsq`. -/
theorem dawidSebastianiScore_proper {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (hvar : 0 < Var[id; P]) (μ : ℝ) {σsq : ℝ} (hσ : 0 < σsq) :
    Real.log (Var[id; P]) + 1 ≤ ∫ x, dawidSebastianiScoreReal μ σsq x ∂P := by
  rw [integral_dawidSebastianiScoreReal hP μ σsq, add_div]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hvar hσ)
  rw [Real.log_div hvar.ne' hσ.ne'] at hlog
  have hsq : 0 ≤ (∫ x, x ∂P - μ) ^ 2 / σsq := div_nonneg (sq_nonneg _) hσ.le
  linarith

/-- Strict mean–variance identifiability for `dawidSebastianiScoreReal` in parameter form. -/
theorem dawidSebastianiScore_eq_iff {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (hvar : 0 < Var[id; P]) (μ : ℝ) {σsq : ℝ} (hσ : 0 < σsq) :
    ∫ x, dawidSebastianiScoreReal μ σsq x ∂P = Real.log (Var[id; P]) + 1 ↔
      μ = ∫ x, x ∂P ∧ σsq = Var[id; P] := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by
    rw [h.1, h.2, integral_dawidSebastianiScoreReal hP _ _, sub_self, zero_pow two_ne_zero,
      add_zero, div_self hvar.ne']⟩
  rw [integral_dawidSebastianiScoreReal hP μ σsq, add_div] at heq
  have hlog_le := Real.log_le_sub_one_of_pos (div_pos hvar hσ)
  rw [Real.log_div hvar.ne' hσ.ne'] at hlog_le
  have hsq_nn : 0 ≤ (∫ x, x ∂P - μ) ^ 2 / σsq := div_nonneg (sq_nonneg _) hσ.le
  have hgap_sq : (∫ x, x ∂P - μ) ^ 2 / σsq = 0 := by linarith
  have hdiv_eq : Var[id; P] / σsq = 1 := by
    by_contra hne
    have hlt := Real.log_lt_sub_one_of_pos (div_pos hvar hσ) hne
    rw [Real.log_div hvar.ne' hσ.ne'] at hlt
    linarith
  exact ⟨(div_eq_zero_iff.mp hgap_sq).elim
    (fun h ↦ (sub_eq_zero.mp (sq_eq_zero_iff.mp h)).symm) fun h ↦ absurd h hσ.ne',
    ((div_eq_one_iff_eq hσ.ne').mp hdiv_eq).symm⟩

private lemma dawidSebastianiScore_self_eq {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hQvar : 0 < Var[id; Q]) :
    expectedScoreReal dawidSebastianiScore Q Q = Real.log (Var[id; Q]) + 1 :=
  (dawidSebastianiScore_eq_iff (memLp_two_of_variance_ne_zero
    measurable_id.aestronglyMeasurable hQvar.ne') hQvar (∫ y, y ∂Q) hQvar).mpr ⟨rfl, rfl⟩

/-- Properness of `dawidSebastianiScore` across any two measures `P, Q : Measure ℝ` with positive
variances (`Q` a probability measure). -/
theorem dawidSebastianiScore_self_le (P : Measure ℝ) {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hPvar : 0 < Var[id; P]) (hQvar : 0 < Var[id; Q]) :
    expectedScoreReal dawidSebastianiScore Q Q ≤ expectedScoreReal dawidSebastianiScore P Q := by
  have hQlp := memLp_two_of_variance_ne_zero measurable_id.aestronglyMeasurable hQvar.ne'
  rw [dawidSebastianiScore_self_eq hQvar, expectedScoreReal_def]
  exact dawidSebastianiScore_proper hQlp hQvar (∫ y, y ∂P) hPvar

/-- Mean–variance equality characterization for `dawidSebastianiScore`. -/
theorem dawidSebastianiScore_expected_eq_iff (P : Measure ℝ) {Q : Measure ℝ}
    [IsProbabilityMeasure Q] (hPvar : 0 < Var[id; P]) (hQvar : 0 < Var[id; Q]) :
    expectedScoreReal dawidSebastianiScore P Q = expectedScoreReal dawidSebastianiScore Q Q ↔
      (∫ y, y ∂P) = (∫ y, y ∂Q) ∧ Var[id; P] = Var[id; Q] := by
  have hQlp := memLp_two_of_variance_ne_zero measurable_id.aestronglyMeasurable hQvar.ne'
  rw [dawidSebastianiScore_self_eq hQvar, expectedScoreReal_def]
  exact dawidSebastianiScore_eq_iff hQlp hQvar (∫ y, y ∂P) hPvar

/-- On non-degenerate real Gaussian distributions (`0 < v`), `dawidSebastianiScore` is strictly
proper. -/
theorem isStrictlyProperScoringRuleReal_dawidSebastianiScore_gaussian :
    IsStrictlyProperScoringRuleReal
      {P : Measure ℝ | ∃ (μ : ℝ) (v : ℝ≥0), 0 < v ∧ P = gaussianReal μ v}
      dawidSebastianiScore := by
  refine ⟨?_, ?_⟩
  · rintro P ⟨μP, vP, hvP, rfl⟩ Q ⟨μQ, vQ, hvQ, rfl⟩
    exact dawidSebastianiScore_self_le _
      (by simpa using NNReal.coe_pos.mpr hvP) (by simpa using NNReal.coe_pos.mpr hvQ)
  · rintro P ⟨μP, vP, hvP, rfl⟩ Q ⟨μQ, vQ, hvQ, rfl⟩ heq
    have hm := (dawidSebastianiScore_expected_eq_iff _
      (by simpa using NNReal.coe_pos.mpr hvP) (by simpa using NNReal.coe_pos.mpr hvQ)).mp heq
    simp only [integral_id_gaussianReal, variance_id_gaussianReal, NNReal.coe_inj] at hm
    rw [hm.1, hm.2]

private lemma measurable_euclideanCoord {ι : Type*} (i : ι) :
    Measurable fun y : EuclideanSpace ℝ ι ↦ y i :=
  (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (ι → ℝ))

private lemma memLp_map_euclideanCoord {ι : Type*} (i : ι) {Q : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure Q] (hQvar : 0 < Var[fun y : EuclideanSpace ℝ ι ↦ y i; Q]) :
    IsProbabilityMeasure (Q.map fun y : EuclideanSpace ℝ ι ↦ y i) ∧
      MemLp id 2 (Q.map fun y : EuclideanSpace ℝ ι ↦ y i) := by
  have hcoord := measurable_euclideanCoord i
  have hmap_prob : IsProbabilityMeasure (Q.map fun y ↦ y i) :=
    (Measure.isProbabilityMeasure_map_iff hcoord.aemeasurable).mpr inferInstance
  have hQlp := memLp_two_of_variance_ne_zero hcoord.aestronglyMeasurable hQvar.ne'
  exact ⟨hmap_prob, (memLp_map_measure_iff measurable_id.aestronglyMeasurable
    hcoord.aemeasurable).mpr hQlp⟩

private lemma expectedScoreReal_marginalDSS_eq {ι : Type*} (i : ι)
    (P Q : Measure (EuclideanSpace ℝ ι)) :
    expectedScoreReal (marginalDSS i) P Q =
      ∫ t, dawidSebastianiScoreReal (∫ y, y i ∂P)
        (Var[fun y : EuclideanSpace ℝ ι ↦ y i; P]) t ∂(Q.map fun y ↦ y i) := by
  rw [expectedScoreReal_def, integral_map (measurable_euclideanCoord i).aemeasurable]
  · simp [marginalDSS_def]
  · exact ((continuous_const.add ((continuous_id.sub continuous_const).pow 2 |>.div_const
      _)).measurable).aestronglyMeasurable

/-- Exact expected-score identity for `marginalDSS i` on `EuclideanSpace ℝ ι`. -/
theorem integral_marginalDSS {ι : Type*} (i : ι) (P Q : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure Q] (hQvar : 0 < Var[fun y : EuclideanSpace ℝ ι ↦ y i; Q]) :
    expectedScoreReal (marginalDSS i) P Q =
      Real.log (Var[fun y : EuclideanSpace ℝ ι ↦ y i; P]) +
        (Var[fun y : EuclideanSpace ℝ ι ↦ y i; Q] + ((∫ y, y i ∂Q) - (∫ y, y i ∂P)) ^ 2) /
          Var[fun y : EuclideanSpace ℝ ι ↦ y i; P] := by
  obtain ⟨_, hmap_lp⟩ := memLp_map_euclideanCoord i hQvar
  have hcoord := measurable_euclideanCoord i
  rw [expectedScoreReal_marginalDSS_eq, integral_dawidSebastianiScoreReal hmap_lp,
    variance_id_map hcoord.aemeasurable,
    integral_map hcoord.aemeasurable measurable_id'.aestronglyMeasurable]

private lemma marginalDSS_self_eq {ι : Type*} (i : ι) {Q : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure Q] (hQvar : 0 < Var[fun y : EuclideanSpace ℝ ι ↦ y i; Q]) :
    expectedScoreReal (marginalDSS i) Q Q =
      Real.log (Var[fun y : EuclideanSpace ℝ ι ↦ y i; Q]) + 1 := by
  rw [integral_marginalDSS i Q Q hQvar, sub_self, zero_pow two_ne_zero, add_zero,
    div_self hQvar.ne']

/-- Properness of `marginalDSS i` on `EuclideanSpace ℝ ι` for positive `i`-th variance. -/
theorem marginalDSS_self_le {ι : Type*} (i : ι) (P : Measure (EuclideanSpace ℝ ι))
    {Q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure Q]
    (hPvar : 0 < Var[fun y : EuclideanSpace ℝ ι ↦ y i; P])
    (hQvar : 0 < Var[fun y : EuclideanSpace ℝ ι ↦ y i; Q]) :
    expectedScoreReal (marginalDSS i) Q Q ≤ expectedScoreReal (marginalDSS i) P Q := by
  obtain ⟨_, hmap_lp⟩ := memLp_map_euclideanCoord i hQvar
  rw [marginalDSS_self_eq i hQvar, expectedScoreReal_marginalDSS_eq]
  have hprop := dawidSebastianiScore_proper hmap_lp
    (by rwa [variance_id_map (measurable_euclideanCoord i).aemeasurable]) (∫ y, y i ∂P) hPvar
  rwa [variance_id_map (measurable_euclideanCoord i).aemeasurable] at hprop

/-- Marginal mean–variance identifiability for `marginalDSS i` on `EuclideanSpace ℝ ι`. -/
theorem marginalDSS_expected_eq_iff {ι : Type*} (i : ι) (P : Measure (EuclideanSpace ℝ ι))
    {Q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure Q]
    (hPvar : 0 < Var[fun y : EuclideanSpace ℝ ι ↦ y i; P])
    (hQvar : 0 < Var[fun y : EuclideanSpace ℝ ι ↦ y i; Q]) :
    expectedScoreReal (marginalDSS i) P Q = expectedScoreReal (marginalDSS i) Q Q ↔
      (∫ y, y i ∂P) = (∫ y, y i ∂Q) ∧
        Var[fun y : EuclideanSpace ℝ ι ↦ y i; P] = Var[fun y : EuclideanSpace ℝ ι ↦ y i; Q] := by
  obtain ⟨_, hmap_lp⟩ := memLp_map_euclideanCoord i hQvar
  have hcoord := measurable_euclideanCoord i
  rw [marginalDSS_self_eq i hQvar, expectedScoreReal_marginalDSS_eq]
  have heq := dawidSebastianiScore_eq_iff hmap_lp
    (by rwa [variance_id_map hcoord.aemeasurable]) (∫ y, y i ∂P) hPvar
  rwa [variance_id_map hcoord.aemeasurable,
    integral_map hcoord.aemeasurable measurable_id'.aestronglyMeasurable] at heq

end DawidSebastiani

/-! ### Explicit Examples -/

section Examples

/-- Strict properness gap for `dawidSebastianiScore` on `gaussianReal 0 1` vs
`gaussianReal 1 2`. -/
theorem dawidSebastianiScore_gaussianReal_strict_lt :
    let Q := gaussianReal 0 1; let P := gaussianReal 1 2
    expectedScoreReal dawidSebastianiScore Q Q = 1 ∧
      expectedScoreReal dawidSebastianiScore P Q = Real.log 2 + 1 ∧
      expectedScoreReal dawidSebastianiScore Q Q < expectedScoreReal dawidSebastianiScore P Q := by
  intro Q P
  have hQQ : expectedScoreReal dawidSebastianiScore Q Q = 1 := by
    simp_rw [expectedScoreReal_def, dawidSebastianiScore_def]
    rw [integral_dawidSebastianiScoreReal (memLp_id_gaussianReal 2)]; simp [Q]
  have hPQ : expectedScoreReal dawidSebastianiScore P Q = Real.log 2 + 1 := by
    simp_rw [expectedScoreReal_def, dawidSebastianiScore_def]
    rw [integral_dawidSebastianiScoreReal (memLp_id_gaussianReal 2)]; simp [P]
  exact ⟨hQQ, hPQ, by rw [hQQ, hPQ]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]⟩

/-- Strict properness gap for `marginalDSS 0` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem marginalDSS_fin2_strict_lt :
    let emb : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, 0]
    let Q : Measure (EuclideanSpace ℝ (Fin 2)) := (gaussianReal 0 1).map emb
    let P : Measure (EuclideanSpace ℝ (Fin 2)) := (gaussianReal 1 2).map emb
    expectedScoreReal (marginalDSS 0) Q Q < expectedScoreReal (marginalDSS 0) P Q := by
  intro emb Q P
  have hemb : Measurable emb := (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp
    (measurable_pi_iff.mpr fun j ↦ by fin_cases j <;> [exact measurable_id; exact measurable_const])
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hemb.aemeasurable).mpr inferInstance
  have hcoord := measurable_euclideanCoord (ι := Fin 2) 0
  have hcomp : (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) ∘ emb = id := by ext t; simp [emb]
  have hvar : ∀ (μ : ℝ) (v : ℝ≥0),
      Var[fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0; (gaussianReal μ v).map emb] = v := fun μ v ↦ by
    rw [variance_map hcoord.aemeasurable hemb.aemeasurable, hcomp, variance_id_gaussianReal]
  have hne : (∫ y, y 0 ∂P) ≠ (∫ y, y 0 ∂Q) := by
    rw [integral_map hemb.aemeasurable hcoord.aestronglyMeasurable,
      integral_map hemb.aemeasurable hcoord.aestronglyMeasurable]; simp [emb]
  exact lt_of_le_of_ne (marginalDSS_self_le 0 P (by rw [hvar]; norm_num) (by rw [hvar]; norm_num))
    fun heq ↦ hne ((marginalDSS_expected_eq_iff 0 P
      (by rw [hvar]; norm_num) (by rw [hvar]; norm_num)).mp heq.symm).1

end Examples

end ProbabilityTheory
