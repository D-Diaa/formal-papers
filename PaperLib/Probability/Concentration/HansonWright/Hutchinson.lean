module

public import PaperLib.Probability.Concentration.HansonWright.Basic

import PaperLib.Probability.Concentration.HansonWright.Decoupling
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Unconditional Hutchinson Trace Estimation and Sample Complexity

Stochastic trace estimation via quadratic forms `hutchinsonEst` and `hutchinsonSampleEst`, proved
unconditionally from Gaussian and Rademacher Hanson–Wright inequalities:

1. **Definitions and moments**: `ProbabilityTheory.hutchinsonEst`,
   `ProbabilityTheory.hutchinsonSampleEst`, unbiasedness for general, Rademacher, and Gaussian
   probing vectors, and exact Rademacher variance (general and symmetric).
2. **Unconditional tail and sample complexity**: finite-sample tail bounds and `(ε, δ)` sample
   complexity for both Rademacher and Gaussian Hutchinson estimators, with zero external MGF
   hypotheses.
3. **Non-vacuity witness**: concrete `Fin 2` Rademacher witness confirming unbiasedness and exact
   variance `16`.

## Main declarations

* `ProbabilityTheory.hutchinsonEst`, `ProbabilityTheory.hutchinsonEst_def`,
  `ProbabilityTheory.hutchinsonEst_zero_matrix`, `ProbabilityTheory.hutchinsonSampleEst`,
  `ProbabilityTheory.hutchinsonSampleEst_def`, `ProbabilityTheory.hutchinsonSampleEst_zero`,
  `ProbabilityTheory.hutchinsonSampleEst_one`, `ProbabilityTheory.hutchinsonSampleEst_zero_matrix`,
  `ProbabilityTheory.hutchinsonSampleEst_sub_trace`.
* `ProbabilityTheory.integral_hutchinsonEst_eq_trace`,
  `ProbabilityTheory.integral_hutchinsonEst_eq_trace_rademacher`,
  `ProbabilityTheory.integral_hutchinsonEst_eq_trace_gaussian`,
  `ProbabilityTheory.variance_hutchinsonEst_rademacher_general`,
  `ProbabilityTheory.variance_hutchinsonEst_rademacher`.
* `ProbabilityTheory.measureReal_abs_hutchinsonSampleEst_sub_trace_ge_le_rademacher`,
  `ProbabilityTheory.measureReal_abs_hutchinsonSampleEst_sub_trace_ge_le_gaussian`,
  `ProbabilityTheory.measureReal_abs_hutchinsonSampleEst_sub_trace_ge_le_delta_rademacher`,
  `ProbabilityTheory.measureReal_abs_hutchinsonSampleEst_sub_trace_ge_le_delta_gaussian`,
  `ProbabilityTheory.exists_nontrivial_hansonWright_and_hutchinson_witness`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator

namespace ProbabilityTheory

variable {Ω n : Type*}

private lemma sum_sq_nonneg [Fintype n] (A : Matrix n n ℝ) : 0 ≤ ∑ i : n, ∑ j : n, A i j ^ 2 :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-! ### Unconditional Hutchinson trace estimation and sample complexity -/

section Hutchinson

/-- Single-sample Hutchinson trace estimator `ω ↦ quadForm A X ω`. -/
def hutchinsonEst [Fintype n] (A : Matrix n n ℝ) (X : n → Ω → ℝ) (ω : Ω) : ℝ := quadForm A X ω

/-- Definitional unfolding of `hutchinsonEst`. -/
lemma hutchinsonEst_def [Fintype n] (A : Matrix n n ℝ) (X : n → Ω → ℝ) (ω : Ω) :
    hutchinsonEst A X ω = quadForm A X ω := by rfl

/-- The single-sample Hutchinson estimator of the zero matrix vanishes identically. -/
@[simp, grind =] lemma hutchinsonEst_zero_matrix [Fintype n] (X : n → Ω → ℝ) (ω : Ω) :
    hutchinsonEst (0 : Matrix n n ℝ) X ω = 0 := by rw [hutchinsonEst_def, quadForm_zero]

/-- Multi-sample Hutchinson trace estimator averaging `m` probing quadratic forms. -/
noncomputable def hutchinsonSampleEst [Fintype n] (A : Matrix n n ℝ) (m : ℕ)
    (X : Fin m → n → Ω → ℝ) (ω : Ω) : ℝ :=
  (m : ℝ)⁻¹ * ∑ q : Fin m, hutchinsonEst A (X q) ω

/-- Definitional unfolding of `hutchinsonSampleEst`. -/
lemma hutchinsonSampleEst_def [Fintype n] (A : Matrix n n ℝ) (m : ℕ)
    (X : Fin m → n → Ω → ℝ) (ω : Ω) :
    hutchinsonSampleEst A m X ω = (m : ℝ)⁻¹ * ∑ q : Fin m, hutchinsonEst A (X q) ω := by rfl

/-- With `m = 0` samples, the multi-sample Hutchinson estimator vanishes. -/
@[simp, grind =] lemma hutchinsonSampleEst_zero [Fintype n] (A : Matrix n n ℝ)
    (X : Fin 0 → n → Ω → ℝ) (ω : Ω) : hutchinsonSampleEst A 0 X ω = 0 := by
  simp [hutchinsonSampleEst_def]

/-- With `m = 1` sample, the multi-sample Hutchinson estimator reduces to `hutchinsonEst`. -/
@[simp, grind =] lemma hutchinsonSampleEst_one [Fintype n] (A : Matrix n n ℝ)
    (X : Fin 1 → n → Ω → ℝ) (ω : Ω) :
    hutchinsonSampleEst A 1 X ω = hutchinsonEst A (X 0) ω := by
  simp [hutchinsonSampleEst_def]

/-- The multi-sample Hutchinson estimator of the zero matrix vanishes identically. -/
@[simp, grind =] lemma hutchinsonSampleEst_zero_matrix [Fintype n] (m : ℕ)
    (X : Fin m → n → Ω → ℝ) (ω : Ω) : hutchinsonSampleEst (0 : Matrix n n ℝ) m X ω = 0 := by
  simp [hutchinsonSampleEst_def]

/-- Centered multi-sample Hutchinson error as the average of `m` centered single-sample errors for
`0 < m`. -/
lemma hutchinsonSampleEst_sub_trace [Fintype n] (A : Matrix n n ℝ) {m : ℕ} (hm : 0 < m)
    (X : Fin m → n → Ω → ℝ) (ω : Ω) :
    hutchinsonSampleEst A m X ω - A.trace =
      (m : ℝ)⁻¹ * ∑ q : Fin m, (hutchinsonEst A (X q) ω - A.trace) := by
  rw [hutchinsonSampleEst_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_sub, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_mul]

section HutchinsonStats

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- **Unbiasedness of `hutchinsonEst`**: for independent integrable centered coordinates with
unit second moment, `∫ ω, hutchinsonEst A X ω ∂P = A.trace`. -/
theorem integral_hutchinsonEst_eq_trace [Fintype n] (A : Matrix n n ℝ) {X : n → Ω → ℝ}
    (hindep : iIndepFun X P) (hint : ∀ i, Integrable (X i) P)
    (hsq : ∀ i, Integrable (fun ω ↦ X i ω ^ 2) P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, X i ω ^ 2 ∂P = 1) : ∫ ω, hutchinsonEst A X ω ∂P = A.trace := by
  simp_rw [hutchinsonEst_def]
  rw [integral_quadForm_eq_sum_diag A hindep hint hsq hmean]; simp [hvar, Matrix.trace, Matrix.diag]

/-- Unbiasedness of `hutchinsonEst` for Rademacher probing vectors. -/
theorem integral_hutchinsonEst_eq_trace_rademacher [Fintype n] (A : Matrix n n ℝ) {ε : n → Ω → ℝ}
    (hindep : iIndepFun ε P) (hε : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P) :
    ∫ ω, hutchinsonEst A ε ω ∂P = A.trace :=
  integral_hutchinsonEst_eq_trace A hindep
    (fun i ↦ (hε i).integrable_comp (TauCeti.Probability.integrable_rademacherMeasure id))
    (fun i ↦ (hε i).integrable_comp (TauCeti.Probability.integrable_pow_rademacherMeasure 2))
    (fun i ↦ by rw [(hε i).integral_eq, TauCeti.Probability.integral_id_rademacherMeasure])
    (fun i ↦ by
      change ∫ ω, ((fun x : ℝ ↦ x ^ 2) ∘ ε i) ω ∂P = 1
      rw [(hε i).integral_comp (by fun_prop), TauCeti.Probability.integral_pow_rademacherMeasure 2]
      simp)

/-- Unbiasedness of `hutchinsonEst` for standard Gaussian probing vectors. -/
theorem integral_hutchinsonEst_eq_trace_gaussian [Fintype n] (A : Matrix n n ℝ) {Z : n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) :
    ∫ ω, hutchinsonEst A Z ω ∂P = A.trace := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hsub (i : n) := hasSubgaussianMGF_of_hasLaw_gaussianReal (hZ i)
  refine integral_hutchinsonEst_eq_trace A hindep (fun i ↦ (hsub i).integrable)
    (fun i ↦ ((hsub i).memLp 2).integrable_sq) (fun i ↦ (hsub i).integral_eq_zero) (fun i ↦ ?_)
  have hsq : HasLaw (fun ω ↦ Z i ω ^ 2) (TauCeti.Probability.chiSquaredMeasure 1) P := by
    simpa [Function.comp_def] using
      (HasLaw.mk (by fun_prop) TauCeti.Probability.gaussianReal_map_sq).comp (hZ i)
  rw [hsq.integral_eq, TauCeti.Probability.integral_id_chiSquaredMeasure zero_le_one]

private lemma ae_quadForm_sub_trace_eq_offDiag_rademacher [Fintype n] [DecidableEq n]
    {ε : n → Ω → ℝ} (hε : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    (A : Matrix n n ℝ) :
    (fun ω ↦ quadForm A ε ω - A.trace) =ᵐ[P] quadForm A.offDiagPart ε := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hε i).map_eq]
    with ω hω
  rw [quadForm_eq_diag_add_offDiag A ε ω, show ∑ i : n, A i i * ε i ω ^ 2 = A.trace by
    simp only [Matrix.trace, Matrix.diag]
    exact Finset.sum_congr rfl fun i _ ↦ by rcases hω i with h | h <;> simp [h]]; ring

private lemma rademacher_four_factor_integral [DecidableEq n] {ε : n → Ω → ℝ}
    (hindep : iIndepFun ε P) (hε : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    {i j i' j' : n} (hij : i ≠ j) :
    ∫ ω, (ε i ω * ε j ω) * (ε i' ω * ε j' ω) ∂P =
      if (i = i' ∧ j = j') ∨ (i = j' ∧ j = i') then 1 else 0 := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hsq (k : n) : ∀ᵐ ω ∂P, ε k ω * ε k ω = 1 :=
    (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hε k).map_eq).mono
      fun _ hω ↦ by rcases hω with h | h <;> simp [h]
  have hmean (k : n) : ∫ ω, ε k ω ∂P = 0 := by
    rw [(hε k).integral_eq, TauCeti.Probability.integral_id_rademacherMeasure]
  have hcancel {a b : n} (hab : a ≠ b) : ∫ ω, (ε i ω * ε i ω) * (ε a ω * ε b ω) ∂P = 0 := by
    rw [integral_congr_ae ((hsq i).mono fun _ hi ↦ by rw [hi, one_mul]),
      IndepFun.integral_fun_mul_eq_mul_integral (hindep.indepFun hab)
        (hε a).aemeasurable.aestronglyMeasurable (hε b).aemeasurable.aestronglyMeasurable,
      hmean a, zero_mul]
  split_ifs with hmatch
  · rw [integral_congr_ae ((hsq i).and (hsq j) |>.mono fun ω ⟨hi, hj⟩ ↦ by
        rw [show (ε i ω * ε j ω) * (ε i' ω * ε j' ω) = (ε i ω * ε i ω) * (ε j ω * ε j ω) by
          rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring, hi, hj, mul_one]),
      integral_const, probReal_univ, one_smul]
  · push Not at hmatch
    by_cases hii' : i = i'
    · subst hii'; simpa [mul_assoc, mul_left_comm, mul_comm] using hcancel (hmatch.1 rfl)
    · by_cases hij' : i = j'
      · subst hij'; simpa [mul_assoc, mul_left_comm, mul_comm] using hcancel (hmatch.2 rfl)
      · let S : Finset n := {i}; let T : Finset n := {j, i', j'}
        have hind : IndepFun (ε i) (fun ω ↦ ε j ω * (ε i' ω * ε j' ω)) P :=
          (hindep.indepFun_finset₀ S T (by simp [S, T, hij, hii', hij'])
            fun k ↦ (hε k).aemeasurable).comp (measurable_pi_apply (⟨i, by simp [S]⟩ : S))
            ((measurable_pi_apply (⟨j, by simp [T]⟩ : T)).mul
              ((measurable_pi_apply (⟨i', by simp [T]⟩ : T)).mul
                (measurable_pi_apply (⟨j', by simp [T]⟩ : T))))
        have hsm (k : n) := (hε k).aemeasurable.aestronglyMeasurable
        rw [show (fun ω ↦ (ε i ω * ε j ω) * (ε i' ω * ε j' ω)) =
            fun ω ↦ ε i ω * (ε j ω * (ε i' ω * ε j' ω)) by funext ω; ring,
          IndepFun.integral_fun_mul_eq_mul_integral hind (hsm i)
            ((hsm j).mul ((hsm i').mul (hsm j'))), hmean i, zero_mul]

/-- **General exact variance of the Rademacher Hutchinson estimator** for any matrix `A`. -/
theorem variance_hutchinsonEst_rademacher_general [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    {ε : n → Ω → ℝ} (hindep : iIndepFun ε P)
    (hε : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P) :
    variance (hutchinsonEst A ε) P =
      ∑ i : n, ∑ j : n, A.offDiagPart i j * (A.offDiagPart i j + A.offDiagPart j i) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hae_all := ae_all_iff.mpr fun k ↦
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hε k).map_eq
  have hmeas : AEMeasurable (fun ω ↦ hutchinsonEst A ε ω) P := by
    simp_rw [hutchinsonEst_def, quadForm_def]
    exact Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
        ((hε i).aemeasurable.const_mul (A i j)).mul (hε j).aemeasurable
  rw [variance_eq_integral hmeas, integral_hutchinsonEst_eq_trace_rademacher A hindep hε]
  have hsub : (fun ω ↦ (hutchinsonEst A ε ω - A.trace) ^ 2) =ᵐ[P]
      fun ω ↦ ∑ p : n × n, ∑ q : n × n, (A.offDiagPart p.1 p.2 * A.offDiagPart q.1 q.2) *
          ((ε p.1 ω * ε p.2 ω) * (ε q.1 ω * ε q.2 ω)) := by
    filter_upwards [ae_quadForm_sub_trace_eq_offDiag_rademacher hε A] with ω hω
    rw [hutchinsonEst_def, hω, quadForm_def, sq, ← Fintype.sum_prod_type']
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint4 (p q : n × n) : Integrable (fun ω ↦ (A.offDiagPart p.1 p.2 * A.offDiagPart q.1 q.2) *
      ((ε p.1 ω * ε p.2 ω) * (ε q.1 ω * ε q.2 ω))) P :=
    Integrable.of_bound (((((hε p.1).aemeasurable.mul (hε p.2).aemeasurable).mul
        ((hε q.1).aemeasurable.mul (hε q.2).aemeasurable)).const_mul _).aestronglyMeasurable)
      |A.offDiagPart p.1 p.2 * A.offDiagPart q.1 q.2| (hae_all.mono fun ω hω ↦ by
        have habs (k : n) : |ε k ω| = 1 := by rcases hω k with h | h <;> simp [h]
        simp [Real.norm_eq_abs, abs_mul, habs])
  rw [integral_congr_ae hsub, integral_finsetSum Finset.univ fun p _ ↦
      integrable_finsetSum Finset.univ fun q _ ↦ hint4 p q, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun q _ ↦ hint4 (i, j) q]
  by_cases hp : i = j
  · simp [hp]
  · simp_rw [integral_const_mul, rademacher_four_factor_integral hindep hε hp]
    rw [Finset.sum_eq_add (i, j) (j, i) (fun h ↦ hp (Prod.mk.inj h).1)
      (fun ⟨q1, q2⟩ _ ⟨hq1, hq2⟩ ↦ by
        have hne : ¬(i = q1 ∧ j = q2 ∨ i = q2 ∧ j = q1) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [hq1 rfl, hq2 rfl]
        simp [hne])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [true_and, true_or, or_true, ↓reduceIte, mul_one]; ring

/-- **Exact variance of the Rademacher Hutchinson estimator for symmetric matrices**:
`variance (hutchinsonEst A ε) P = 2 * ∑ i, ∑ j, A.offDiagPart i j ^ 2`. -/
theorem variance_hutchinsonEst_rademacher [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsSymm) {ε : n → Ω → ℝ} (hindep : iIndepFun ε P)
    (hε : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P) :
    variance (hutchinsonEst A ε) P = 2 * ∑ i : n, ∑ j : n, A.offDiagPart i j ^ 2 := by
  rw [variance_hutchinsonEst_rademacher_general A hindep hε, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · rw [Matrix.offDiagPart_apply_of_ne A hij, Matrix.offDiagPart_apply_of_ne A (Ne.symm hij),
      show A j i = A i j by simpa [Matrix.IsSymm] using congr_fun (congr_fun hA i) j]; ring

private lemma iIndepFun_blocks {m : Type*} [Finite m] [Finite n] {X : m → n → Ω → ℝ}
    (hindep : iIndepFun (fun p : m × n ↦ X p.1 p.2) P) (hmeas : ∀ q i, AEMeasurable (X q i) P) :
    iIndepFun (fun q ω i ↦ X q i ω) P := by
  cases nonempty_fintype m; cases nonempty_fintype n
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun q ↦ AEMeasurable.of_eval fun i ↦ hmeas q i)]
  let e : (m × n → ℝ) ≃ᵐ (m → n → ℝ) :=
    ⟨Equiv.curry m n ℝ, measurable_pi_iff.mpr fun q ↦ measurable_pi_iff.mpr fun i ↦
      measurable_pi_apply (q, i),
      measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)⟩
  have he_map : (Measure.pi fun q : m ↦ Measure.pi fun i : n ↦ P.map (X q i)).map e.symm =
      Measure.pi fun p : m × n ↦ P.map (X p.1 p.2) := by
    have (q : m) (i : n) : IsProbabilityMeasure (P.map (X q i)) :=
      ⟨by rw [Measure.map_apply_of_aemeasurable (hmeas q i) .univ, Set.preimage_univ, measure_univ]⟩
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply e.symm.measurable (.univ_pi hs), show e.symm ⁻¹' (Set.univ.pi s) =
      Set.univ.pi fun q : m ↦ Set.univ.pi fun i : n ↦ s (q, i) by
        ext f; simp [e, Equiv.curry, Set.mem_pi], Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type fun p : m × n ↦ P.map (X p.1 p.2) (s p)).symm
  rw [show P.map (fun ω q i ↦ X q i ω) = (P.map (fun (ω : Ω) (p : m × n) ↦ X p.1 p.2 ω)).map e by
      rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
        (AEMeasurable.of_eval fun p ↦ hmeas p.1 p.2)]; rfl,
    show P.map (fun (ω : Ω) (p : m × n) ↦ X p.1 p.2 ω) = Measure.pi fun p ↦ P.map (X p.1 p.2) from
      hindep.map_fun_eq_pi_map fun p ↦ hmeas p.1 p.2, ← he_map,
    Measure.map_map e.measurable e.symm.measurable]
  simp only [MeasurableEquiv.self_comp_symm, Measure.map_id]; congr 1; funext q
  exact ((hindep.precomp (g := fun i ↦ (q, i))
    (fun _ _ h ↦ (Prod.mk.inj h).2)).map_fun_eq_pi_map fun i ↦ hmeas q i).symm

private lemma measureReal_abs_hutchinsonSampleEst_of_single [Fintype n] (A : Matrix n n ℝ) {m : ℕ}
    (hm : 0 < m) {X : Fin m → n → Ω → ℝ} {v c : ℝ≥0}
    (hindep : iIndepFun (fun p : Fin m × n ↦ X p.1 p.2) P)
    (hmeas : ∀ q i, AEMeasurable (X q i) P)
    (hsingle : ∀ q, HasTwoSidedSubGammaMGF (fun ω ↦ hutchinsonEst A (X q) ω - A.trace) v c P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |hutchinsonSampleEst A m X ω - A.trace|} ≤
      2 * Real.exp (-((m : ℝ) * t ^ 2) / (2 * ((v : ℝ) + (c : ℝ) * t))) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hind_est : iIndepFun (fun q ω ↦ hutchinsonEst A (X q) ω - A.trace) P := by
    simp_rw [hutchinsonEst_def, quadForm_def]
    exact (iIndepFun_blocks hindep hmeas).comp
      (fun _ x ↦ (∑ i : n, ∑ j : n, A i j * x i * x j) - A.trace) (fun _ ↦ by fun_prop)
  have hscaled := (HasTwoSidedSubGammaMGF.sum_of_iIndepFun hind_est (v := fun _ ↦ v)
    (c := fun _ ↦ c) (s := Finset.univ) (fun q _ ↦ hsingle q)).const_mul ((m : ℝ)⁻¹)
  have hmr : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hinv : ‖(m : ℝ)⁻¹‖ = (m : ℝ)⁻¹ :=
    by rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hm))]
  rw [show (fun ω ↦ (m : ℝ)⁻¹ * ∑ q : Fin m, (hutchinsonEst A (X q) ω - A.trace)) =
      fun ω ↦ hutchinsonSampleEst A m X ω - A.trace from
    funext fun ω ↦ (hutchinsonSampleEst_sub_trace A hm X ω).symm] at hscaled
  exact ((hscaled.mono (v' := v / (m : ℝ≥0)) (c' := c / (m : ℝ≥0))
    (by change ((‖(m : ℝ)⁻¹‖₊ ^ 2 * ∑ _q : Fin m, v : ℝ≥0) : ℝ) ≤ ((v / (m : ℝ≥0) : ℝ≥0) : ℝ)
        push_cast; rw [hinv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact le_of_eq (by field_simp [hmr]))
    (by change ((‖(m : ℝ)⁻¹‖₊ * Finset.univ.sup (fun _ : Fin m ↦ c) : ℝ≥0) : ℝ) ≤
          ((c / (m : ℝ≥0) : ℝ≥0) : ℝ)
        rw [Finset.sup_const ⟨⟨0, hm⟩, Finset.mem_univ _⟩]; push_cast; rw [hinv]
        exact le_of_eq (by field_simp [hmr]))).measureReal_abs_ge_le ht).trans_eq
    (by congr 2; push_cast; field_simp [hmr])

/-- **Unconditional Rademacher Hutchinson tail bound** (`m > 0`, `t ≥ 0`), proved directly from
Rademacher Hanson–Wright with zero external MGF hypotheses. -/
theorem measureReal_abs_hutchinsonSampleEst_sub_trace_ge_le_rademacher [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {m : ℕ} (hm : 0 < m) {ε : Fin m → n → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin m × n ↦ ε p.1 p.2) P)
    (hε : ∀ q i, HasLaw (ε q i) TauCeti.Probability.rademacherMeasure P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |hutchinsonSampleEst A m ε ω - A.trace|} ≤
      2 * Real.exp (-((m : ℝ) * t ^ 2) /
        (2 * (16 * (∑ i : n, ∑ j : n, A.offDiagPart i j ^ 2) + 4 * ‖A.offDiagPart‖ * t))) :=
  (measureReal_abs_hutchinsonSampleEst_of_single A hm hindep (fun q i ↦ (hε q i).aemeasurable)
    (fun q ↦ hasTwoSidedSubGammaMGF_quadForm_sub_trace_rademacher
      (hindep.precomp (g := fun i ↦ (q, i)) (fun _ _ h ↦ (Prod.mk.inj h).2)) (hε q) A) ht).trans_eq
    (by congr 2; push_cast; rw [Real.coe_toNNReal _ (sum_sq_nonneg A.offDiagPart)])

/-- **Unconditional Gaussian Hutchinson tail bound** (`m > 0`, `t ≥ 0`), proved directly from
Gaussian Hanson–Wright with zero external MGF hypotheses. -/
theorem measureReal_abs_hutchinsonSampleEst_sub_trace_ge_le_gaussian [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {m : ℕ} (hm : 0 < m) {Z : Fin m → n → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin m × n ↦ Z p.1 p.2) P)
    (hZ : ∀ q i, HasLaw (Z q i) (gaussianReal 0 1) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |hutchinsonSampleEst A m Z ω - A.trace|} ≤
      2 * Real.exp (-((m : ℝ) * t ^ 2) /
        (2 * (32 * (∑ i : n, ∑ j : n, A i j ^ 2) + 8 * ‖A‖ * t))) :=
  (measureReal_abs_hutchinsonSampleEst_of_single A hm hindep (fun q i ↦ (hZ q i).aemeasurable)
    (fun q ↦ hasTwoSidedSubGammaMGF_quadForm_sub_trace_gaussian
      (hindep.precomp (g := fun i ↦ (q, i)) (fun _ _ h ↦ (Prod.mk.inj h).2)) (hZ q) A) ht).trans_eq
    (by congr 2; push_cast; rw [Real.coe_toNNReal _ (sum_sq_nonneg A)])

private lemma two_mul_exp_neg_le_delta {m : ℕ} {D ε δ : ℝ} (hD : 0 < D) (hε : 0 < ε)
    (hδ : 0 < δ) (hm_ge : D * Real.log (2 / δ) / ε ^ 2 ≤ (m : ℝ)) :
    2 * Real.exp (-((m : ℝ) * ε ^ 2) / D) ≤ δ := by
  have h1 : Real.log (2 / δ) ≤ (m : ℝ) * ε ^ 2 / D :=
    (le_div_iff₀ hD).mpr (by linarith [(div_le_iff₀ (sq_pos_of_pos hε)).mp hm_ge])
  have h2 : Real.exp (-((m : ℝ) * ε ^ 2) / D) ≤ δ / 2 := by
    rw [neg_div, Real.exp_neg, ← inv_div (2 : ℝ) δ]
    exact inv_anti₀ (div_pos two_pos hδ)
      ((Real.exp_log (div_pos two_pos hδ)).symm.trans_le (Real.exp_le_exp.mpr h1))
  linarith

/-- **Unconditional Rademacher Hutchinson sample complexity** (`A.offDiagPart ≠ 0`, `ε > 0`,
`δ > 0`). -/
theorem measureReal_abs_hutchinsonSampleEst_sub_trace_ge_le_delta_rademacher [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (hA : A.offDiagPart ≠ 0) {m : ℕ} (hm : 0 < m)
    {ε_vec : Fin m → n → Ω → ℝ} (hindep : iIndepFun (fun p : Fin m × n ↦ ε_vec p.1 p.2) P)
    (hε : ∀ q i, HasLaw (ε_vec q i) TauCeti.Probability.rademacherMeasure P) {ε δ : ℝ}
    (hε_pos : 0 < ε) (hδ_pos : 0 < δ)
    (hm_ge : 2 * (16 * (∑ i : n, ∑ j : n, A.offDiagPart i j ^ 2) +
        4 * ‖A.offDiagPart‖ * ε) * Real.log (2 / δ) / ε ^ 2 ≤ (m : ℝ)) :
    P.real {ω | ε ≤ |hutchinsonSampleEst A m ε_vec ω - A.trace|} ≤ δ := by
  have := norm_pos_iff.mpr hA; have := sum_sq_nonneg A.offDiagPart
  exact (measureReal_abs_hutchinsonSampleEst_sub_trace_ge_le_rademacher A hm hindep hε
    hε_pos.le).trans (two_mul_exp_neg_le_delta (by positivity) hε_pos hδ_pos hm_ge)

/-- **Unconditional Gaussian Hutchinson sample complexity** (`A ≠ 0`, `ε > 0`, `δ > 0`). -/
theorem measureReal_abs_hutchinsonSampleEst_sub_trace_ge_le_delta_gaussian [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (hA : A ≠ 0) {m : ℕ} (hm : 0 < m) {Z : Fin m → n → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin m × n ↦ Z p.1 p.2) P)
    (hZ : ∀ q i, HasLaw (Z q i) (gaussianReal 0 1) P) {ε δ : ℝ} (hε_pos : 0 < ε) (hδ_pos : 0 < δ)
    (hm_ge : 2 * (32 * (∑ i : n, ∑ j : n, A i j ^ 2) + 8 * ‖A‖ * ε) *
        Real.log (2 / δ) / ε ^ 2 ≤ (m : ℝ)) :
    P.real {ω | ε ≤ |hutchinsonSampleEst A m Z ω - A.trace|} ≤ δ := by
  have := norm_pos_iff.mpr hA; have := sum_sq_nonneg A
  exact (measureReal_abs_hutchinsonSampleEst_sub_trace_ge_le_gaussian A hm hindep hZ
    hε_pos.le).trans (two_mul_exp_neg_le_delta (by positivity) hε_pos hδ_pos hm_ge)

end HutchinsonStats

/-- Concrete nontrivial `Fin 2` witness confirming non-vacuity of the Hanson–Wright and Hutchinson
trace estimation theorems on the product Rademacher space `Fin 2 → ℝ`. -/
theorem exists_nontrivial_hansonWright_and_hutchinson_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : Fin 2 → Ω → ℝ),
      IsProbabilityMeasure P ∧ A.IsSymm ∧ A ≠ 0 ∧ A.trace = 2 ∧
        iIndepFun ε P ∧ (∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P) ∧
        ∫ ω, hutchinsonEst A ε ω ∂P = 2 ∧ variance (hutchinsonEst A ε) P = 16 := by
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 2
  let ε : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
  have hsymm : A.IsSymm := by ext i j; simp [Matrix.transpose_apply, A, eq_comm]
  have htr : A.trace = 2 := by simp [Matrix.trace, Matrix.diag, A]
  have hind : iIndepFun ε P := iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hlaw (i : Fin 2) : HasLaw (ε i) TauCeti.Probability.rademacherMeasure P :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  exact ⟨Fin 2 → ℝ, inferInstance, inferInstance, P, A, ε, inferInstance, hsymm,
    fun h ↦ by have := congr_fun (congr_fun h 0) 0; simp [A] at this, htr, hind, hlaw,
    by rw [integral_hutchinsonEst_eq_trace_rademacher A hind hlaw, htr],
    by rw [variance_hutchinsonEst_rademacher hsymm hind hlaw]
       simp [Fin.sum_univ_two, Matrix.offDiagPart_def, A]; norm_num⟩

end Hutchinson

end ProbabilityTheory
