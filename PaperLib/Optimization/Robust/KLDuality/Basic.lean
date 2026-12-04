module

public import PaperLib.Probability.LargeDeviations.Sanov
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Finite Kullback–Leibler Balls, Worst-Case Expectation, and Exact Dual Attainment

Foundational theory of finite-alphabet Kullback–Leibler (KL) divergence, KL ambiguity balls,
worst-case linear expectations, and exact one-dimensional convex duality:

1. **Finite KL divergence (`PaperLib.Optimization.KLDuality.finKLDiv`)**: bridges real-valued
   distributions `ProbabilityTheory.IsProbDist` directly to `InformationTheory.klDiv` on
   `PMF.toMeasure` and `TauCeti.Probability.sanovRate`, establishing finite-sum formulas,
   Gibbs vanishing iff equality, right and joint convexity via
   `InformationTheory.klDiv_smul_add_smul_right_le`, continuity of `toReal`, joint lower
   semicontinuity via `TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure`, and the
   strict-to-weak sublevel closure inclusion
   `PaperLib.Optimization.KLDuality.closure_klDiv_gt_subset_ge`.
2. **KL ambiguity balls and worst-case expectations (`PaperLib.Optimization.KLDuality.klBall`,
   `PaperLib.Optimization.KLDuality.klBallSup`)**: convexity, closedness, compactness, attainment,
   translation/scaling invariances, radius monotonicity, joint continuity on
   `{p | IsProbDist p} × (ι → ℝ)` for fixed `0 < r`, and convergence to the simplex supremum.
3. **One-dimensional dual minimization and strong duality
   (`PaperLib.Optimization.KLDuality.klDualObj`, `PaperLib.Optimization.KLDuality.klDualDeriv`,
   `PaperLib.Optimization.KLDuality.klDualDeriv2`)**: weak duality, strict dual convexity, unique
   interior dual root existence `PaperLib.Optimization.KLDuality.existsUnique_klDualOptAlpha`,
   strong duality, and tilted primal attainment on the sphere `D(p ‖ q⋆) = r`.
4. **Nontrivial binary witnesses**: private `Fin 2` witnesses for KL balls, strict worst-case
   expectation separation, and boundary singularity `⊤`.

## Main declarations

- `PaperLib.Optimization.KLDuality.finKLDiv`, `PaperLib.Optimization.KLDuality.finKLDiv_def`,
  `PaperLib.Optimization.KLDuality.finKLDiv_eq_klDiv`,
  `PaperLib.Optimization.KLDuality.finKLDiv_eq_sanovRate`,
  `PaperLib.Optimization.KLDuality.finKLDiv_eq_ofReal_sum_log`,
  `PaperLib.Optimization.KLDuality.finKLDiv_eq_top_of_pos_zero`,
  `PaperLib.Optimization.KLDuality.finKLDiv_self`,
  `PaperLib.Optimization.KLDuality.finKLDiv_eq_zero_iff`,
  `PaperLib.Optimization.KLDuality.finKLDiv_convex_right`,
  `PaperLib.Optimization.KLDuality.continuousOn_toReal_finKLDiv_right`,
  `PaperLib.Optimization.KLDuality.lowerSemicontinuous_finKLDiv`,
  `PaperLib.Optimization.KLDuality.closure_klDiv_gt_subset_ge`.
- `PaperLib.Optimization.KLDuality.klBall`, `PaperLib.Optimization.KLDuality.klBall_def`,
  `PaperLib.Optimization.KLDuality.mem_klBall_iff`,
  `PaperLib.Optimization.KLDuality.mem_klBall_self`,
  `PaperLib.Optimization.KLDuality.convex_klBall`,
  `PaperLib.Optimization.KLDuality.isClosed_klBall`,
  `PaperLib.Optimization.KLDuality.isCompact_klBall`.
- `PaperLib.Optimization.KLDuality.klBallSup`, `PaperLib.Optimization.KLDuality.klBallSup_def`,
  `PaperLib.Optimization.KLDuality.isGreatest_klBall`,
  `PaperLib.Optimization.KLDuality.exists_mem_klBall_sum_eq_klBallSup`,
  `PaperLib.Optimization.KLDuality.sum_mul_le_klBallSup`,
  `PaperLib.Optimization.KLDuality.le_klBallSup`,
  `PaperLib.Optimization.KLDuality.klBallSup_const`,
  `PaperLib.Optimization.KLDuality.klBallSup_add_const`,
  `PaperLib.Optimization.KLDuality.klBallSup_smul_pos`,
  `PaperLib.Optimization.KLDuality.klBallSup_mono_radius`,
  `PaperLib.Optimization.KLDuality.continuous_klBallSup`,
  `PaperLib.Optimization.KLDuality.iSup_pos_klBallSup_eq_sup_simplex`.
- `PaperLib.Optimization.KLDuality.klDualObj`, `PaperLib.Optimization.KLDuality.klDualDeriv`,
  `PaperLib.Optimization.KLDuality.klDualDeriv2`,
  `PaperLib.Optimization.KLDuality.sum_mul_le_klDualObj`,
  `PaperLib.Optimization.KLDuality.klDualDeriv2_pos`,
  `PaperLib.Optimization.KLDuality.existsUnique_klDualOptAlpha`,
  `PaperLib.Optimization.KLDuality.klBallSup_eq_klDualObj`.
-/

public section

open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.Optimization.KLDuality

/-! ### 1. Simplex Geometry Helpers and Finite KL Divergence -/

section SimplexHelpers

variable {ι : Type*} [Fintype ι]

private lemma setOf_isProbDist_eq_range_weights :
    {p : ι → ℝ | IsProbDist p} =
      Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ (t.weights : ι → ℝ)) := by
  ext p; exact isProbDist_iff_mem_stdSimplex

private lemma convex_isProbDist : Convex ℝ {p : ι → ℝ | IsProbDist p} := by
  rw [setOf_isProbDist_eq_range_weights]
  exact Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ ι

private lemma isCompact_isProbDist : IsCompact {p : ι → ℝ | IsProbDist p} := by
  rw [setOf_isProbDist_eq_range_weights]
  exact isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous

private lemma isClosed_isProbDist : IsClosed {p : ι → ℝ | IsProbDist p} :=
  isCompact_isProbDist.isClosed

end SimplexHelpers

private lemma measurableSpace_eq_top_of_finite {ι : Type*} [Finite ι] [m : MeasurableSpace ι]
    [MeasurableSingletonClass ι] : m = ⊤ := by ext s; simp [MeasurableSet.of_discrete]

section FinKLDiv

variable {ι : Type*} [Fintype ι]

/-- Finite Kullback–Leibler divergence $D(p \Vert q) \in [0, \infty]$ between real-valued
distributions $p, q : \iota \to \mathbb{R}$, defined via `InformationTheory.klDiv` on
`IsProbDist.toPMF.toMeasure` when both $p$ and $q$ are probability distributions and `⊤`
otherwise. -/
@[expose] noncomputable def finKLDiv (p q : ι → ℝ) : ℝ≥0∞ :=
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  @dite ℝ≥0∞ (IsProbDist p) (Classical.propDecidable _) (fun hp ↦
    @dite ℝ≥0∞ (IsProbDist q) (Classical.propDecidable _)
      (fun hq ↦ klDiv hp.toPMF.toMeasure hq.toPMF.toMeasure) (fun _ ↦ ⊤))
    (fun _ ↦ ⊤)

/-- Unfolding formula for `PaperLib.Optimization.KLDuality.finKLDiv`. -/
lemma finKLDiv_def (p q : ι → ℝ) :
    finKLDiv p q =
      let _ : MeasurableSpace ι := ⊤
      have _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
      @dite ℝ≥0∞ (IsProbDist p) (Classical.propDecidable _) (fun hp ↦
        @dite ℝ≥0∞ (IsProbDist q) (Classical.propDecidable _)
          (fun hq ↦ klDiv hp.toPMF.toMeasure hq.toPMF.toMeasure) (fun _ ↦ ⊤))
        (fun _ ↦ ⊤) := rfl

lemma finKLDiv_of_not_isProbDist_left {p q : ι → ℝ} (hp : ¬ IsProbDist p) :
    finKLDiv p q = ⊤ := by
  rw [finKLDiv_def, dite_eq_right hp]

lemma finKLDiv_of_not_isProbDist_right {p q : ι → ℝ} (hq : ¬ IsProbDist q) :
    finKLDiv p q = ⊤ := by
  rw [finKLDiv_def]
  by_cases hp : IsProbDist p
  · rw [dite_eq_left hp, dite_eq_right hq]
  · rw [dite_eq_right hp]

/-- Bridge from `PaperLib.Optimization.KLDuality.finKLDiv` to `InformationTheory.klDiv` on any
finite measurable space with measurable singletons. -/
theorem finKLDiv_eq_klDiv [m : MeasurableSpace ι] [MeasurableSingletonClass ι]
    {p q : ι → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    finKLDiv p q = klDiv hp.toPMF.toMeasure hq.toPMF.toMeasure := by
  rw [finKLDiv_def, dite_eq_left hp, dite_eq_left hq]
  have hm : m = ⊤ := measurableSpace_eq_top_of_finite
  subst hm; rfl

/-- Bridge from `PaperLib.Optimization.KLDuality.finKLDiv` to `TauCeti.Probability.sanovRate`. -/
theorem finKLDiv_eq_sanovRate [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {p q : ι → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    finKLDiv p q = TauCeti.Probability.sanovRate hq.toPMF.toMeasure.toProbabilityMeasure
      hp.toPMF.toMeasure.toProbabilityMeasure := by
  rw [finKLDiv_eq_klDiv hp hq, TauCeti.Probability.sanovRate_def]; rfl

private lemma ac_toPMF_toMeasure_iff [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {p q : ι → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    hp.toPMF.toMeasure ≪ hq.toPMF.toMeasure ↔ ∀ i, q i = 0 → p i = 0 := by
  have hreal_eq : ∀ (r : ι → ℝ) (hr : IsProbDist r) (i : ι),
      hr.toPMF.toMeasure {i} = ENNReal.ofReal (r i) := fun r hr i ↦ by
    rw [hr.toPMF.toMeasure_apply_singleton i (measurableSet_singleton i), hr.toPMF_apply]
  refine ⟨fun hac i hqi ↦ ?_, fun habs ↦ Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_⟩
  · have hq0 : hq.toPMF.toMeasure {i} = 0 := by rw [hreal_eq q hq i, hqi, ENNReal.ofReal_zero]
    have hp0 := hac hq0
    rw [hreal_eq p hp i, ENNReal.ofReal_eq_zero] at hp0
    exact le_antisymm hp0 (hp.nonneg i)
  · rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hqi_meas : hq.toPMF.toMeasure {i} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hi)) hs
    rw [hreal_eq q hq i, ENNReal.ofReal_eq_zero] at hqi_meas
    rw [hreal_eq p hp i, habs i (le_antisymm hqi_meas (hq.nonneg i)), ENNReal.ofReal_zero]

/-- Nonnegativity of the finite KL sum $\sum_i p_i \log(p_i / q_i)$ for probability
distributions with $q_i = 0 \implies p_i = 0$. -/
theorem sum_mul_log_div_nonneg {p q : ι → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (habs : ∀ i, q i = 0 → p i = 0) : 0 ≤ ∑ i, p i * Real.log (p i / q i) := by
  classical
  let s : Finset ι := Finset.univ.filter fun i ↦ 0 < q i
  have hs_ne : s.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := hq.exists_pos
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  have hsum_p : ∑ i ∈ s, p i = 1 := by
    rw [← hp.sum_eq_one, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 0 < q i)]
    have hz : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ 0 < q i), p i = 0 := Finset.sum_eq_zero fun i hi ↦
      habs i (le_antisymm (not_lt.mp (Finset.mem_filter.mp hi).2) (hq.nonneg i))
    linarith
  have hsum_q : ∑ i ∈ s, q i = 1 := by
    rw [← hq.sum_eq_one, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 0 < q i)]
    have hz : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ 0 < q i), q i = 0 := Finset.sum_eq_zero fun i hi ↦
      le_antisymm (not_lt.mp (Finset.mem_filter.mp hi).2) (hq.nonneg i)
    linarith
  have hls := InformationTheory.sum_mul_log_div_le hs_ne (fun i _ ↦ hp.nonneg i)
    (fun i hi ↦ (Finset.mem_filter.mp hi).2)
  rw [hsum_p, hsum_q, div_one, Real.log_one, mul_zero] at hls
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 0 < q i)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ 0 < q i), p i * Real.log (p i / q i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      simp [habs i (le_antisymm (not_lt.mp (Finset.mem_filter.mp hi).2) (hq.nonneg i))]
  linarith

/-- Exact finite-sum log-ratio formula for `finKLDiv` under absolute continuity
`∀ i, q i = 0 → p i = 0`. -/
theorem finKLDiv_eq_ofReal_sum_log {p q : ι → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (habs : ∀ i, q i = 0 → p i = 0) :
    finKLDiv p q = ENNReal.ofReal (∑ i, p i * Real.log (p i / q i)) := by
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  rw [finKLDiv_eq_klDiv hp hq]
  let μ := hp.toPMF.toMeasure
  let ν := hq.toPMF.toMeasure
  have hreal_eq : ∀ (r : ι → ℝ) (hr : IsProbDist r) (i : ι), hr.toPMF.toMeasure.real {i} = r i :=
    fun r hr i ↦ by
      rw [Measure.real, hr.toPMF.toMeasure_apply_singleton i (measurableSet_singleton i),
        hr.toReal_toPMF_apply]
  have hac : μ ≪ ν := (ac_toPMF_toMeasure_iff hp hq).mpr habs
  rw [klDiv_of_ac_of_integrable hac Integrable.of_finite,
    integral_fintype (f := llr μ ν) (μ := μ) Integrable.of_finite,
    probReal_univ, probReal_univ, add_sub_cancel_right]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hqi : q i = 0
  · simp only [smul_eq_mul]
    rw [hreal_eq p hp i, habs i hqi, hqi, div_zero, Real.log_zero, mul_zero, zero_mul]
  · have hνne : ν {i} ≠ 0 := fun h0 ↦
      hqi (by rw [← hreal_eq q hq i, Measure.real, h0, ENNReal.toReal_zero])
    simp only [smul_eq_mul]
    rw [Measure.llr_eq_log_real_div_real_singleton μ ν i hνne (measure_ne_top ν _),
      hreal_eq p hp i, hreal_eq q hq i]

/-- Real-valued finite-sum log-ratio formula for `(finKLDiv p q).toReal` under absolute
continuity `∀ i, q i = 0 → p i = 0`. -/
theorem toReal_finKLDiv_eq_sum_log {p q : ι → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (habs : ∀ i, q i = 0 → p i = 0) :
    (finKLDiv p q).toReal = ∑ i, p i * Real.log (p i / q i) := by
  rw [finKLDiv_eq_ofReal_sum_log hp hq habs,
    ENNReal.toReal_ofReal (sum_mul_log_div_nonneg hp hq habs)]

/-- Infinite divergence when `0 < p i` and `q i = 0`. -/
theorem finKLDiv_eq_top_of_pos_zero {p q : ι → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    {i : ι} (hpi : 0 < p i) (hqi : q i = 0) : finKLDiv p q = ⊤ := by
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  rw [finKLDiv_eq_klDiv hp hq]
  apply klDiv_of_not_ac
  rw [ac_toPMF_toMeasure_iff hp hq]; push Not; exact ⟨i, hqi, hpi.ne'⟩

/-- Characterization of finiteness of `finKLDiv`. -/
theorem finKLDiv_ne_top_iff {p q : ι → ℝ} :
    finKLDiv p q ≠ ⊤ ↔ IsProbDist p ∧ IsProbDist q ∧ ∀ i, q i = 0 → p i = 0 := by
  constructor
  · intro hne
    by_cases hp : IsProbDist p
    · by_cases hq : IsProbDist q
      · refine ⟨hp, hq, fun i hqi ↦ by_contra fun hpi ↦ hne ?_⟩
        exact finKLDiv_eq_top_of_pos_zero hp hq (lt_of_le_of_ne (hp.nonneg i) (Ne.symm hpi)) hqi
      · exact absurd (finKLDiv_of_not_isProbDist_right hq) hne
    · exact absurd (finKLDiv_of_not_isProbDist_left hp) hne
  · rintro ⟨hp, hq, habs⟩; rw [finKLDiv_eq_ofReal_sum_log hp hq habs]; exact ENNReal.ofReal_ne_top

/-- Self-divergence of any probability distribution vanishes. -/
@[grind =]
theorem finKLDiv_self {p : ι → ℝ} (hp : IsProbDist p) : finKLDiv p p = 0 := by
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  rw [finKLDiv_eq_klDiv hp hp, klDiv_self]

/-- For probability distributions $p, q$, $D(p \Vert q) = 0$ if and only if $p = q$. -/
@[grind =]
theorem finKLDiv_eq_zero_iff {p q : ι → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    finKLDiv p q = 0 ↔ p = q := by
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  rw [finKLDiv_eq_klDiv hp hq, klDiv_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  simpa [IsProbDist.toProbDist_toPMF] using congrArg PMF.toProbDist (PMF.toMeasure_injective h)

private lemma toPMF_toMeasure_convex_comb [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {p₁ p₂ : ι → ℝ} (hp₁ : IsProbDist p₁) (hp₂ : IsProbDist p₂) {a b : ℝ≥0} (hab : a + b = 1) :
    (convex_isProbDist hp₁ hp₂ a.coe_nonneg b.coe_nonneg (by exact_mod_cast hab) :
      IsProbDist ((a : ℝ) • p₁ + (b : ℝ) • p₂)).toPMF.toMeasure =
      a • hp₁.toPMF.toMeasure + b • hp₂.toPMF.toMeasure := by
  refine Measure.ext_of_singleton fun i ↦ ?_
  have hc : IsProbDist ((a : ℝ) • p₁ + (b : ℝ) • p₂) :=
    convex_isProbDist hp₁ hp₂ a.coe_nonneg b.coe_nonneg (by exact_mod_cast hab)
  simp only [add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul,
    hc.toPMF.toMeasure_apply_singleton i (measurableSet_singleton i),
    hp₁.toPMF.toMeasure_apply_singleton i (measurableSet_singleton i),
    hp₂.toPMF.toMeasure_apply_singleton i (measurableSet_singleton i),
    hc.toPMF_apply, hp₁.toPMF_apply, hp₂.toPMF_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [ENNReal.ofReal_add (mul_nonneg a.coe_nonneg (hp₁.nonneg i))
    (mul_nonneg b.coe_nonneg (hp₂.nonneg i)), ENNReal.ofReal_mul a.coe_nonneg,
    ENNReal.ofReal_mul b.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

/-- Joint convexity of `finKLDiv` on probability distributions. -/
theorem finKLDiv_convex_joint {p₁ p₂ q₁ q₂ : ι → ℝ}
    (hp₁ : IsProbDist p₁) (hp₂ : IsProbDist p₂) (hq₁ : IsProbDist q₁) (hq₂ : IsProbDist q₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    finKLDiv (a • p₁ + b • p₂) (a • q₁ + b • q₂) ≤
      ENNReal.ofReal a * finKLDiv p₁ q₁ + ENNReal.ofReal b * finKLDiv p₂ q₂ := by
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  let a' : ℝ≥0 := ⟨a, ha⟩; let b' : ℝ≥0 := ⟨b, hb⟩
  have hab' : a' + b' = 1 := by ext; exact hab
  have hp : IsProbDist ((a' : ℝ) • p₁ + (b' : ℝ) • p₂) := convex_isProbDist hp₁ hp₂ ha hb hab
  have hq : IsProbDist ((a' : ℝ) • q₁ + (b' : ℝ) • q₂) := convex_isProbDist hq₁ hq₂ ha hb hab
  change finKLDiv ((a' : ℝ) • p₁ + (b' : ℝ) • p₂) ((a' : ℝ) • q₁ + (b' : ℝ) • q₂) ≤
    ENNReal.ofReal a' * finKLDiv p₁ q₁ + ENNReal.ofReal b' * finKLDiv p₂ q₂
  rw [finKLDiv_eq_klDiv hp hq, finKLDiv_eq_klDiv hp₁ hq₁, finKLDiv_eq_klDiv hp₂ hq₂,
    toPMF_toMeasure_convex_comb hp₁ hp₂ hab', toPMF_toMeasure_convex_comb hq₁ hq₂ hab',
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  exact klDiv_smul_add_smul_le_add (μ₁ := hp₁.toPMF.toMeasure) (μ₂ := hp₂.toPMF.toMeasure)
    (ν₁ := hq₁.toPMF.toMeasure) (ν₂ := hq₂.toPMF.toMeasure) hab'

/-- Convexity of `finKLDiv` in its second (reference) distribution via
`InformationTheory.klDiv_smul_add_smul_right_le`. -/
theorem finKLDiv_convex_right {p q₁ q₂ : ι → ℝ}
    (hp : IsProbDist p) (hq₁ : IsProbDist q₁) (hq₂ : IsProbDist q₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    finKLDiv p (a • q₁ + b • q₂) ≤
      ENNReal.ofReal a * finKLDiv p q₁ + ENNReal.ofReal b * finKLDiv p q₂ := by
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  let a' : ℝ≥0 := ⟨a, ha⟩; let b' : ℝ≥0 := ⟨b, hb⟩
  have hab' : a' + b' = 1 := by ext; exact hab
  have hq : IsProbDist ((a' : ℝ) • q₁ + (b' : ℝ) • q₂) := convex_isProbDist hq₁ hq₂ ha hb hab
  change finKLDiv p ((a' : ℝ) • q₁ + (b' : ℝ) • q₂) ≤
    ENNReal.ofReal a' * finKLDiv p q₁ + ENNReal.ofReal b' * finKLDiv p q₂
  rw [finKLDiv_eq_klDiv hp hq, finKLDiv_eq_klDiv hp hq₁, finKLDiv_eq_klDiv hp hq₂,
    toPMF_toMeasure_convex_comb hq₁ hq₂ hab', ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  exact klDiv_smul_add_smul_right_le (μ := hp.toPMF.toMeasure)
    (ν₁ := hq₁.toPMF.toMeasure) (ν₂ := hq₂.toPMF.toMeasure) hab'

private lemma toReal_finKLDiv_eq_sum_sub_of_pos {p q : ι → ℝ} (hp : IsProbDist p)
    (hq : IsProbDist q) (hq_pos : ∀ i, 0 < q i) :
    (finKLDiv p q).toReal = ∑ i, (p i * Real.log (p i) - p i * Real.log (q i)) := by
  rw [toReal_finKLDiv_eq_sum_log hp hq fun i hi ↦ False.elim ((hq_pos i).ne' hi)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases (hp.nonneg i).eq_or_lt with hpi0 | hpi_pos
  · simp [← hpi0]
  · rw [Real.log_div hpi_pos.ne' (hq_pos i).ne']; ring

/-- Joint continuity of `(q, p) ↦ (finKLDiv q p).toReal` on
`{q | IsProbDist q} ×ˢ {p | IsProbDist p ∧ ∀ i, 0 < p i}`. -/
theorem continuousOn_toReal_finKLDiv :
    ContinuousOn (fun qp : (ι → ℝ) × (ι → ℝ) ↦ (finKLDiv qp.1 qp.2).toReal)
      ({q : ι → ℝ | IsProbDist q} ×ˢ {p : ι → ℝ | IsProbDist p ∧ ∀ i, 0 < p i}) := by
  refine ContinuousOn.congr ?_ fun qp hqp ↦ toReal_finKLDiv_eq_sum_sub_of_pos hqp.1 hqp.2.1 hqp.2.2
  refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
  exact ((Real.continuous_mul_log.comp ((continuous_apply i).comp continuous_fst)).continuousOn).sub
    (((continuous_apply i).comp continuous_fst).continuousOn.mul
      (((continuous_apply i).comp continuous_snd).continuousOn.log fun qp hqp ↦ (hqp.2.2 i).ne'))

/-- Continuity of `q ↦ (finKLDiv p q).toReal` on `{q | IsProbDist q ∧ ∀ i, 0 < q i}` for fixed
`IsProbDist p`. -/
theorem continuousOn_toReal_finKLDiv_right {p : ι → ℝ} (hp : IsProbDist p) :
    ContinuousOn (fun q ↦ (finKLDiv p q).toReal) {q : ι → ℝ | IsProbDist q ∧ ∀ i, 0 < q i} :=
  continuousOn_toReal_finKLDiv.comp (continuousOn_const.prodMk continuousOn_id)
    fun _ hq ↦ ⟨hp, hq⟩

/-- Continuity of `q ↦ (finKLDiv q p).toReal` on `{q | IsProbDist q}` when `∀ i, 0 < p i`. -/
theorem continuousOn_toReal_finKLDiv_left {p : ι → ℝ} (hp : IsProbDist p)
    (hp_pos : ∀ i, 0 < p i) :
    ContinuousOn (fun q ↦ (finKLDiv q p).toReal) {q : ι → ℝ | IsProbDist q} :=
  continuousOn_toReal_finKLDiv.comp (continuousOn_id.prodMk continuousOn_const)
    fun _ hq ↦ ⟨hq, hp, hp_pos⟩

/-- Joint lower semicontinuity of `finKLDiv` on `(ι → ℝ) × (ι → ℝ)`, bridged from
`TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure`. -/
theorem lowerSemicontinuous_finKLDiv :
    LowerSemicontinuous (Function.uncurry (finKLDiv : (ι → ℝ) → (ι → ℝ) → ℝ≥0∞)) := by
  let _ : TopologicalSpace ι := ⊥
  have _ : DiscreteTopology ι := ⟨rfl⟩
  let _ : MeasurableSpace ι := ⊤
  have _ : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  let toPM : {p : ι → ℝ // IsProbDist p} → ProbabilityMeasure ι :=
    fun p ↦ p.2.toPMF.toMeasure.toProbabilityMeasure
  have hcont_toPM : Continuous toPM := by
    rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]; intro f
    have hint : (fun p : {p : ι → ℝ // IsProbDist p} ↦ ∫ x, f x ∂(toPM p : Measure ι)) =
        fun p ↦ ∑ x : ι, p.1 x * f x := by
      ext p; change ∫ x, f x ∂p.2.toPMF.toMeasure = _
      rw [integral_fintype Integrable.of_finite]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Measure.real, p.2.toPMF.toMeasure_apply_singleton x (measurableSet_singleton x),
        p.2.toReal_toPMF_apply x, smul_eq_mul]
    rw [hint]
    exact continuous_finsetSum Finset.univ fun x _ ↦
      ((continuous_apply x).comp continuous_subtype_val).mul continuous_const
  have hlsc_sub :
      LowerSemicontinuous (fun pq : {p : ι → ℝ // IsProbDist p} × {q : ι → ℝ // IsProbDist q} ↦
        finKLDiv pq.1.1 pq.2.1) := by
    have heq : (fun pq : {p : ι → ℝ // IsProbDist p} × {q : ι → ℝ // IsProbDist q} ↦
        finKLDiv pq.1.1 pq.2.1) =
        fun pq ↦ klDiv (toPM pq.1 : Measure ι) (toPM pq.2 : Measure ι) := by
      ext ⟨p, q⟩; exact finKLDiv_eq_klDiv p.2 q.2
    rw [heq]
    exact TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp (hcont_toPM.prodMap hcont_toPM)
  rw [lowerSemicontinuous_iff_isClosed_preimage] at hlsc_sub ⊢
  intro c; rcases eq_or_ne c ⊤ with rfl | hc
  · simp [Set.preimage]
  have hsub_eq : Function.uncurry (finKLDiv : (ι → ℝ) → (ι → ℝ) → ℝ≥0∞) ⁻¹' Set.Iic c =
      Prod.map Subtype.val Subtype.val ''
        ((fun pq : {p : ι → ℝ // IsProbDist p} × {q : ι → ℝ // IsProbDist q} ↦
          finKLDiv pq.1.1 pq.2.1) ⁻¹' Set.Iic c) := by
    ext ⟨p, q⟩
    simp only [Set.mem_preimage, Function.uncurry_apply_pair, Set.mem_Iic, Set.mem_image,
      Prod.exists, Subtype.exists]
    constructor
    · intro hle
      obtain ⟨hp, hq, -⟩ := finKLDiv_ne_top_iff.mp (ne_top_of_le_ne_top hc hle)
      exact ⟨p, hp, q, hq, hle, rfl⟩
    · rintro ⟨_, _, _, _, hle, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
      exact hle
  rw [hsub_eq]
  have hemb : Topology.IsClosedEmbedding
      (Prod.map (Subtype.val : {p : ι → ℝ // IsProbDist p} → ι → ℝ)
        (Subtype.val : {q : ι → ℝ // IsProbDist q} → ι → ℝ)) :=
    isClosed_isProbDist.isClosedEmbedding_subtypeVal.prodMap
      isClosed_isProbDist.isClosedEmbedding_subtypeVal
  exact hemb.isClosed_iff_image_isClosed.mp (hlsc_sub c)

/-- Lower semicontinuity of `q ↦ finKLDiv p q`. -/
theorem lowerSemicontinuous_finKLDiv_right (p : ι → ℝ) :
    LowerSemicontinuous (fun q ↦ finKLDiv p q) :=
  lowerSemicontinuous_finKLDiv.comp (Continuous.prodMk (continuous_const (y := p)) continuous_id)

/-- Lower semicontinuity of `p ↦ finKLDiv p q`. -/
theorem lowerSemicontinuous_finKLDiv_left (q : ι → ℝ) :
    LowerSemicontinuous (fun p ↦ finKLDiv p q) :=
  lowerSemicontinuous_finKLDiv.comp (Continuous.prodMk continuous_id (continuous_const (y := q)))

/-- For an interior distribution $p$ (`∀ i, 0 < p i`) and any radius $r \in \mathbb{R}$,
$\overline{\{q \in \Delta : r < D(q \Vert p)\}} \subseteq \{q \in \Delta : r \le D(q \Vert p)\}$. -/
theorem closure_klDiv_gt_subset_ge {p : ι → ℝ} (hp : IsProbDist p) (hp_pos : ∀ i, 0 < p i)
    (r : ℝ) :
    closure {q : ι → ℝ | IsProbDist q ∧ ENNReal.ofReal r < finKLDiv q p} ⊆
      {q : ι → ℝ | IsProbDist q ∧ ENNReal.ofReal r ≤ finKLDiv q p} := by
  let g : (ι → ℝ) → ℝ := fun q ↦ ∑ i, (q i * Real.log (q i) - q i * Real.log (p i))
  have hg_cont : Continuous g := continuous_finsetSum Finset.univ fun i _ ↦
    (Real.continuous_mul_log.comp (continuous_apply i)).sub
      ((continuous_apply i).mul continuous_const)
  have hg_eq : ∀ q : ι → ℝ, IsProbDist q → finKLDiv q p = ENNReal.ofReal (g q) := fun q hq ↦ by
    change finKLDiv q p = ENNReal.ofReal (∑ i, (q i * Real.log (q i) - q i * Real.log (p i)))
    rw [← toReal_finKLDiv_eq_sum_sub_of_pos hq hp hp_pos, ENNReal.ofReal_toReal]
    exact finKLDiv_ne_top_iff.mpr ⟨hq, hp, fun i hi ↦ False.elim ((hp_pos i).ne' hi)⟩
  have hclosed : IsClosed {q : ι → ℝ | IsProbDist q ∧ ENNReal.ofReal r ≤ ENNReal.ofReal (g q)} :=
    isClosed_isProbDist.inter (isClosed_Ici.preimage (ENNReal.continuous_ofReal.comp hg_cont))
  have hsub : {q : ι → ℝ | IsProbDist q ∧ ENNReal.ofReal r < finKLDiv q p} ⊆
      {q : ι → ℝ | IsProbDist q ∧ ENNReal.ofReal r ≤ ENNReal.ofReal (g q)} := fun q ⟨hq, hlt⟩ ↦
    ⟨hq, (hg_eq q hq ▸ hlt).le⟩
  intro q hq_cl
  have hmem := closure_minimal hsub hclosed hq_cl
  exact ⟨hmem.1, hg_eq q hmem.1 ▸ hmem.2⟩

end FinKLDiv

/-! ### 2. KL Ambiguity Balls and Worst-Case Linear Expectation -/

section KLBallAndSup

variable {ι : Type*} [Fintype ι]

/-- The Kullback–Leibler divergence ball $\{q \in \Delta_\iota : D(p \Vert q) \le r\}$ centered at
$p : \iota \to \mathbb{R}$ of radius $r \in \mathbb{R}$. -/
@[expose] def klBall (p : ι → ℝ) (r : ℝ) : Set (ι → ℝ) :=
  {q : ι → ℝ | IsProbDist q ∧ finKLDiv p q ≤ ENNReal.ofReal r}

/-- Unfolding formula for `PaperLib.Optimization.KLDuality.klBall`. -/
lemma klBall_def (p : ι → ℝ) (r : ℝ) :
    klBall p r = {q : ι → ℝ | IsProbDist q ∧ finKLDiv p q ≤ ENNReal.ofReal r} := rfl

/-- Membership characterization for `PaperLib.Optimization.KLDuality.klBall`. -/
@[simp, grind =]
lemma mem_klBall_iff {p q : ι → ℝ} {r : ℝ} :
    q ∈ klBall p r ↔ IsProbDist q ∧ finKLDiv p q ≤ ENNReal.ofReal r := Iff.rfl

/-- Any probability distribution belongs to its own KL ball of nonnegative radius. -/
lemma mem_klBall_self {p : ι → ℝ} (hp : IsProbDist p) {r : ℝ} (_hr : 0 ≤ r) :
    p ∈ klBall p r := ⟨hp, by rw [finKLDiv_self hp]; exact bot_le⟩

/-- Convexity of `klBall p r`. -/
theorem convex_klBall (p : ι → ℝ) (r : ℝ) : Convex ℝ (klBall p r) := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  by_cases hp : IsProbDist p
  · refine ⟨convex_isProbDist hq₁.1 hq₂.1 ha hb hab, ?_⟩
    calc finKLDiv p (a • q₁ + b • q₂)
        ≤ ENNReal.ofReal a * finKLDiv p q₁ + ENNReal.ofReal b * finKLDiv p q₂ :=
          finKLDiv_convex_right hp hq₁.1 hq₂.1 ha hb hab
      _ ≤ ENNReal.ofReal a * ENNReal.ofReal r + ENNReal.ofReal b * ENNReal.ofReal r := by
          gcongr <;> [exact hq₁.2; exact hq₂.2]
      _ = ENNReal.ofReal r := by
          rw [← add_mul, ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one, one_mul]
  · simp [klBall_def, finKLDiv_of_not_isProbDist_left hp] at hq₁

/-- Closedness of `klBall p r`. -/
theorem isClosed_klBall (p : ι → ℝ) (r : ℝ) : IsClosed (klBall p r) :=
  isClosed_isProbDist.inter
    ((lowerSemicontinuous_iff_isClosed_preimage.mp (lowerSemicontinuous_finKLDiv_right p))
      (ENNReal.ofReal r))

/-- Compactness of `klBall p r`. -/
theorem isCompact_klBall (p : ι → ℝ) (r : ℝ) : IsCompact (klBall p r) :=
  isCompact_isProbDist.of_isClosed_subset (isClosed_klBall p r) fun _ h ↦ h.1

/-- Worst-case linear expectation $\sup_{q \in B_{\mathrm{KL}}(p, r)} \sum_{i} q_i \ell_i$ over
the KL ambiguity ball around $p$ of radius $r$. -/
@[expose] noncomputable def klBallSup (p ℓ : ι → ℝ) (r : ℝ) : ℝ :=
  sSup ((fun q ↦ ∑ i, q i * ℓ i) '' klBall p r)

/-- Unfolding formula for `PaperLib.Optimization.KLDuality.klBallSup`. -/
lemma klBallSup_def (p ℓ : ι → ℝ) (r : ℝ) :
    klBallSup p ℓ r = sSup ((fun q ↦ ∑ i, q i * ℓ i) '' klBall p r) := rfl

private lemma continuous_sum_mul_left (ℓ : ι → ℝ) :
    Continuous (fun q : ι → ℝ ↦ ∑ i, q i * ℓ i) :=
  continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).mul continuous_const

/-- Attainment of the worst-case linear expectation `klBallSup p ℓ r` as a maximum over
`klBall p r`. -/
theorem isGreatest_klBall {p : ι → ℝ} (hp : IsProbDist p) (ℓ : ι → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    IsGreatest ((fun q ↦ ∑ i, q i * ℓ i) '' klBall p r) (klBallSup p ℓ r) :=
  ((isCompact_klBall p r).image (continuous_sum_mul_left ℓ)).isGreatest_sSup
    ⟨∑ i, p i * ℓ i, p, mem_klBall_self hp hr, rfl⟩

/-- Existence of a worst-case distribution $q \in B_{\mathrm{KL}}(p, r)$ attaining
`klBallSup p ℓ r`. -/
theorem exists_mem_klBall_sum_eq_klBallSup {p : ι → ℝ} (hp : IsProbDist p) (ℓ : ι → ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ q ∈ klBall p r, ∑ i, q i * ℓ i = klBallSup p ℓ r :=
  (isGreatest_klBall hp ℓ hr).1

/-- Any $q \in B_{\mathrm{KL}}(p, r)$ satisfies
$\sum_i q_i \ell_i \le \mathrm{klBallSup}(p, \ell, r)$. -/
theorem sum_mul_le_klBallSup {p q ℓ : ι → ℝ} {r : ℝ} (hq : q ∈ klBall p r) :
    ∑ i, q i * ℓ i ≤ klBallSup p ℓ r :=
  le_csSup ((isCompact_klBall p r).image (continuous_sum_mul_left ℓ)).bddAbove ⟨q, hq, rfl⟩

/-- Nominal lower bound $\sum_i p_i \ell_i \le \mathrm{klBallSup}(p, \ell, r)$ for
$p \in \Delta_\iota$ and $r \ge 0$. -/
theorem le_klBallSup {p : ι → ℝ} (hp : IsProbDist p) (ℓ : ι → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∑ i, p i * ℓ i ≤ klBallSup p ℓ r :=
  sum_mul_le_klBallSup (mem_klBall_self hp hr)

/-- Worst-case expectation of a constant loss equals that constant. -/
theorem klBallSup_const {p : ι → ℝ} (hp : IsProbDist p) (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    klBallSup p (fun _ ↦ c) r = c := by
  obtain ⟨q, hq, hsum⟩ := exists_mem_klBall_sum_eq_klBallSup hp (fun _ ↦ c) hr
  rw [← hsum, ← Finset.sum_mul, hq.1.sum_eq_one, one_mul]

private lemma klBallSup_map_affine {p ℓ₁ ℓ₂ : ι → ℝ} (hp : IsProbDist p) {r : ℝ} (hr : 0 ≤ r)
    {g : ℝ → ℝ} (hg : Monotone g)
    (heq : ∀ q ∈ klBall p r, ∑ i, q i * ℓ₂ i = g (∑ i, q i * ℓ₁ i)) :
    klBallSup p ℓ₂ r = g (klBallSup p ℓ₁ r) := by
  have himg : (fun q ↦ ∑ i, q i * ℓ₂ i) '' klBall p r =
      g '' ((fun q ↦ ∑ i, q i * ℓ₁ i) '' klBall p r) := by
    ext y; simp only [Set.mem_image]; constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨∑ i, q i * ℓ₁ i, ⟨q, hq, rfl⟩, (heq q hq).symm⟩
    · rintro ⟨z, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q, hq, heq q hq⟩
  rw [klBallSup_def, himg]
  exact (hg.map_isGreatest (isGreatest_klBall hp ℓ₁ hr)).csSup_eq

/-- Translation invariance of `klBallSup` under adding a constant to the loss vector. -/
theorem klBallSup_add_const {p : ι → ℝ} (hp : IsProbDist p) (ℓ : ι → ℝ) (c : ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    klBallSup p (fun i ↦ ℓ i + c) r = klBallSup p ℓ r + c :=
  klBallSup_map_affine hp hr (monotone_id.add_const c) fun q hq ↦ by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hq.1.sum_eq_one, one_mul]
    rfl

/-- Positive scaling homogeneity of `klBallSup`: for $c \ge 0$,
$\mathrm{klBallSup}(p, c \cdot \ell, r) = c \cdot \mathrm{klBallSup}(p, \ell, r)$. -/
theorem klBallSup_smul_pos {p : ι → ℝ} (hp : IsProbDist p) (ℓ : ι → ℝ) {c r : ℝ}
    (hc : 0 ≤ c) (hr : 0 ≤ r) :
    klBallSup p (c • ℓ) r = c * klBallSup p ℓ r :=
  klBallSup_map_affine hp hr (monotone_mul_left_of_nonneg hc) fun q _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr 1; ext i; ring

/-- Monotonicity of `klBallSup` in the radius $r$. -/
theorem klBallSup_mono_radius {p : ι → ℝ} (hp : IsProbDist p) (ℓ : ι → ℝ) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hrr : r₁ ≤ r₂) :
    klBallSup p ℓ r₁ ≤ klBallSup p ℓ r₂ := by
  obtain ⟨q, hq, hsum⟩ := exists_mem_klBall_sum_eq_klBallSup hp ℓ hr₁
  exact hsum ▸ sum_mul_le_klBallSup ⟨hq.1, hq.2.trans (ENNReal.ofReal_le_ofReal hrr)⟩

/-- Upper bound by the maximum coordinate of `ℓ`. -/
theorem klBallSup_le_sup' {p : ι → ℝ} (hp : IsProbDist p) (ℓ : ι → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    klBallSup p ℓ r ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hp.nonempty) ℓ := by
  obtain ⟨q, hq, hsum⟩ := exists_mem_klBall_sum_eq_klBallSup hp ℓ hr
  rw [← hsum]
  calc ∑ i, q i * ℓ i
      ≤ ∑ i, q i * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hp.nonempty) ℓ :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (Finset.le_sup' ℓ (Finset.mem_univ i))
          (hq.1.nonneg i)
    _ = _ := by rw [← Finset.sum_mul, hq.1.sum_eq_one, one_mul]

private lemma tendsto_radial_kl_term {p₀ q₀ : ι → ℝ} (hp₀ : IsProbDist p₀) (hq₀ : IsProbDist q₀)
    (hfin : finKLDiv p₀ q₀ ≠ ⊤) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (i : ι) :
    Tendsto (fun p : ι → ℝ ↦ p i * Real.log (p i / ((1 - t) * q₀ i + t * p i)))
      (𝓝[{p : ι → ℝ | IsProbDist p}] p₀)
      (𝓝 (p₀ i * Real.log (p₀ i / ((1 - t) * q₀ i + t * p₀ i)))) := by
  have hc : Tendsto (fun p : ι → ℝ ↦ p i) (𝓝[{p : ι → ℝ | IsProbDist p}] p₀) (𝓝 (p₀ i)) :=
    (continuous_apply i).continuousWithinAt
  have habs := (finKLDiv_ne_top_iff.mp hfin).2.2
  have hd : Tendsto (fun p : ι → ℝ ↦ (1 - t) * q₀ i + t * p i)
      (𝓝[{p : ι → ℝ | IsProbDist p}] p₀) (𝓝 ((1 - t) * q₀ i + t * p₀ i)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hc)
  rcases (hp₀.nonneg i).eq_or_lt with hpi0 | hpi_pos
  · rw [show p₀ i * Real.log (p₀ i / ((1 - t) * q₀ i + t * p₀ i)) = 0 by simp [← hpi0]]
    rcases (hq₀.nonneg i).eq_or_lt with hqi0 | hqi_pos
    · have hev : ∀ᶠ p in 𝓝[{p : ι → ℝ | IsProbDist p}] p₀,
          p i * Real.log (p i / ((1 - t) * q₀ i + t * p i)) = p i * Real.log (1 / t) := by
        filter_upwards [self_mem_nhdsWithin] with p hp
        rcases (hp.nonneg i).eq_or_lt with hp0 | hpp
        · simp [← hp0]
        · have htne := ht0.ne'; have hpne := hpp.ne'
          rw [← hqi0, mul_zero, zero_add, show p i / (t * p i) = 1 / t by field_simp]
      refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
      have hmul := hc.mul (tendsto_const_nhds (x := Real.log (1 / t)))
      simpa [← hpi0] using hmul
    · have hdp : 0 < (1 - t) * q₀ i + t * p₀ i :=
        add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht1) hqi_pos)
          (mul_nonneg ht0.le (hp₀.nonneg i))
      have hev : ∀ᶠ p in 𝓝[{p : ι → ℝ | IsProbDist p}] p₀,
          p i * Real.log (p i / ((1 - t) * q₀ i + t * p i)) =
            p i * Real.log (p i) - p i * Real.log ((1 - t) * q₀ i + t * p i) := by
        filter_upwards [self_mem_nhdsWithin, (tendsto_order.mp hd).1 0 hdp] with p hp hpos
        rcases (hp.nonneg i).eq_or_lt with hp0 | hpp
        · simp [← hp0]
        · rw [Real.log_div hpp.ne' hpos.ne']; ring
      refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
      have h1 : Tendsto (fun p : ι → ℝ ↦ p i * Real.log (p i))
          (𝓝[{p : ι → ℝ | IsProbDist p}] p₀) (𝓝 0) := by
        have hcomp := (Real.continuous_mul_log.tendsto (p₀ i)).comp hc
        simpa [Function.comp_def, ← hpi0] using hcomp
      have h2 : Tendsto (fun p : ι → ℝ ↦ p i * Real.log ((1 - t) * q₀ i + t * p i))
          (𝓝[{p : ι → ℝ | IsProbDist p}] p₀) (𝓝 0) := by
        simpa [← hpi0] using hc.mul ((Real.continuousAt_log hdp.ne').tendsto.comp hd)
      simpa using h1.sub h2
  · have hqi_pos : 0 < q₀ i := by
      by_contra hle; push Not at hle
      exact hpi_pos.ne' (habs i (le_antisymm hle (hq₀.nonneg i)))
    have hdp : 0 < (1 - t) * q₀ i + t * p₀ i :=
      add_pos (mul_pos (sub_pos.mpr ht1) hqi_pos) (mul_pos ht0 hpi_pos)
    exact hc.mul ((Real.continuousAt_log (div_pos hpi_pos hdp).ne').tendsto.comp
      (hc.div hd hdp.ne'))

private lemma upper_semicontinuous_klBallSup {r : ℝ} (hr : 0 ≤ r) {p₀ ℓ₀ : ι → ℝ}
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ pℓ : (ι → ℝ) × (ι → ℝ) in 𝓝[{p : ι → ℝ | IsProbDist p} ×ˢ Set.univ] (p₀, ℓ₀),
      klBallSup pℓ.1 pℓ.2 r ≤ klBallSup p₀ ℓ₀ r + ε := by
  by_contra hnot
  have hnot_nhds : ∀ n : ℕ, ∃ pℓ ∈ Metric.ball (p₀, ℓ₀) (1 / ((n : ℝ) + 1)) ∩
      ({p : ι → ℝ | IsProbDist p} ×ˢ Set.univ),
      klBallSup p₀ ℓ₀ r + ε < klBallSup pℓ.1 pℓ.2 r := fun n ↦ by
    by_contra hall; push Not at hall; apply hnot; rw [eventually_nhdsWithin_iff]
    exact Filter.eventually_of_mem (Metric.ball_mem_nhds (p₀, ℓ₀) (by positivity :
      (0 : ℝ) < 1 / ((n : ℝ) + 1))) fun pℓ hpℓ hm ↦ hall pℓ ⟨hpℓ, hm⟩
  choose pℓ hpℓ_mem hpℓ_gt using hnot_nhds
  choose q hq_ball hq_eq using fun n ↦
    exists_mem_klBall_sum_eq_klBallSup (hpℓ_mem n).2.1 (pℓ n).2 hr
  obtain ⟨q₀, hq₀_prob, φ, hφ_mono, hq_lim⟩ :=
    isCompact_isProbDist.isSeqCompact fun n ↦ (hq_ball n).1
  have hpℓ_lim : Tendsto (fun n ↦ pℓ (φ n)) atTop (𝓝 (p₀, ℓ₀)) := by
    rw [Metric.tendsto_atTop]; intro δ hδ; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn ↦ (Metric.mem_ball.mp (hpℓ_mem (φ n)).1).trans_le ?_ |>.trans hN⟩
    gcongr; exact_mod_cast hn.trans (hφ_mono.id_le n)
  have hq₀_kl : finKLDiv p₀ q₀ ≤ ENNReal.ofReal r := by
    have hclosed : IsClosed {pq : (ι → ℝ) × (ι → ℝ) | finKLDiv pq.1 pq.2 ≤ ENNReal.ofReal r} :=
      lowerSemicontinuous_iff_isClosed_preimage.mp lowerSemicontinuous_finKLDiv (ENNReal.ofReal r)
    exact hclosed.mem_of_tendsto ((continuous_fst.continuousAt.tendsto.comp hpℓ_lim).prodMk_nhds
      hq_lim) (Eventually.of_forall fun n ↦ (hq_ball (φ n)).2)
  have hsum_lim : Tendsto (fun n ↦ ∑ i, q (φ n) i * (pℓ (φ n)).2 i) atTop
      (𝓝 (∑ i, q₀ i * ℓ₀ i)) :=
    tendsto_finsetSum Finset.univ fun i _ ↦
      ((continuous_apply i).continuousAt.tendsto.comp hq_lim).mul
        ((continuous_apply i).continuousAt.tendsto.comp
          (continuous_snd.continuousAt.tendsto.comp hpℓ_lim))
  have hsup_le : klBallSup p₀ ℓ₀ r + ε ≤ ∑ i, q₀ i * ℓ₀ i :=
    ge_of_tendsto hsum_lim (Eventually.of_forall fun n ↦ (hq_eq (φ n)) ▸ (hpℓ_gt (φ n)).le)
  linarith [sum_mul_le_klBallSup (ℓ := ℓ₀) ⟨hq₀_prob, hq₀_kl⟩]

private lemma lower_semicontinuous_klBallSup {r : ℝ} (hr : 0 < r) {p₀ ℓ₀ : ι → ℝ}
    (hp₀ : IsProbDist p₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ pℓ : (ι → ℝ) × (ι → ℝ) in 𝓝[{p : ι → ℝ | IsProbDist p} ×ˢ Set.univ] (p₀, ℓ₀),
      klBallSup p₀ ℓ₀ r - ε ≤ klBallSup pℓ.1 pℓ.2 r := by
  obtain ⟨q₀, hq₀_ball, hq₀_sum⟩ := exists_mem_klBall_sum_eq_klBallSup hp₀ ℓ₀ hr.le
  have hq₀_prob : IsProbDist q₀ := hq₀_ball.1
  have hq₀_fin : finKLDiv p₀ q₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq₀_ball.2
  let M : ℝ := ∑ i, |q₀ i * ℓ₀ i| + ∑ i, |p₀ i * ℓ₀ i| + 1
  let t : ℝ := min (1 / 2) (ε / (4 * M))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_lt : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let qt : (ι → ℝ) → (ι → ℝ) := fun p ↦ (1 - t) • q₀ + t • p
  have hqt_prob : ∀ p, IsProbDist p → IsProbDist (qt p) := fun p hp ↦
    convex_isProbDist hq₀_prob hp (sub_nonneg.mpr ht_lt.le) ht_pos.le (sub_add_cancel 1 t)
  have hqt_abs : ∀ p, IsProbDist p → ∀ i, qt p i = 0 → p i = 0 := fun p hp i hqi ↦ by
    have h1 : 0 ≤ (1 - t) * q₀ i := mul_nonneg (sub_nonneg.mpr ht_lt.le) (hq₀_prob.nonneg i)
    have h2 : 0 ≤ t * p i := mul_nonneg ht_pos.le (hp.nonneg i)
    have hsum0 : (1 - t) * q₀ i + t * p i = 0 := by simpa [qt] using hqi
    exact (mul_eq_zero.mp (by linarith : t * p i = 0)).resolve_left ht_pos.ne'
  have hqt_lt_r : (finKLDiv p₀ (qt p₀)).toReal < r := by
    have hcvx := finKLDiv_convex_right hp₀ hq₀_prob hp₀ (sub_nonneg.mpr ht_lt.le) ht_pos.le
      (sub_add_cancel 1 t)
    rw [finKLDiv_self hp₀, mul_zero, add_zero] at hcvx
    have hle : finKLDiv p₀ (qt p₀) ≤ ENNReal.ofReal ((1 - t) * r) := by
      refine hcvx.trans ?_
      rw [ENNReal.ofReal_mul (sub_nonneg.mpr ht_lt.le)]
      exact mul_le_mul_of_nonneg_left hq₀_ball.2 bot_le
    have h1 := ENNReal.toReal_le_of_le_ofReal (mul_nonneg (sub_nonneg.mpr ht_lt.le) hr.le) hle
    exact h1.trans_lt (by nlinarith)
  have hqt_lim : Tendsto (fun p : ι → ℝ ↦ (finKLDiv p (qt p)).toReal)
      (𝓝[{p : ι → ℝ | IsProbDist p}] p₀) (𝓝 ((finKLDiv p₀ (qt p₀)).toReal)) := by
    have hsum := tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_radial_kl_term hp₀ hq₀_prob hq₀_fin ht_pos ht_lt i
    have hlim_eq : (∑ i, p₀ i * Real.log (p₀ i / ((1 - t) * q₀ i + t * p₀ i))) =
        (finKLDiv p₀ (qt p₀)).toReal := by
      rw [toReal_finKLDiv_eq_sum_log hp₀ (hqt_prob p₀ hp₀) (hqt_abs p₀ hp₀)]
      rfl
    rw [hlim_eq] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (toReal_finKLDiv_eq_sum_log hp (hqt_prob p hp) (hqt_abs p hp)).symm
  have hev_kl : ∀ᶠ p : ι → ℝ in 𝓝[{p : ι → ℝ | IsProbDist p}] p₀, qt p ∈ klBall p r := by
    filter_upwards [self_mem_nhdsWithin, (tendsto_order.mp hqt_lim).2 r hqt_lt_r] with p hp hlt
    refine ⟨hqt_prob p hp, ?_⟩
    rw [← ENNReal.ofReal_toReal (finKLDiv_ne_top_iff.mpr ⟨hp, hqt_prob p hp, hqt_abs p hp⟩)]
    exact ENNReal.ofReal_le_ofReal hlt.le
  have hobj_lim : Tendsto (fun pℓ : (ι → ℝ) × (ι → ℝ) ↦ ∑ i, qt pℓ.1 i * pℓ.2 i)
      (𝓝[{p : ι → ℝ | IsProbDist p} ×ˢ Set.univ] (p₀, ℓ₀)) (𝓝 (∑ i, qt p₀ i * ℓ₀ i)) :=
    (continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_const.add (continuous_const.mul ((continuous_apply i).comp continuous_fst))).mul
        ((continuous_apply i).comp continuous_snd)).continuousWithinAt
  have hgap : klBallSup p₀ ℓ₀ r - ε / 2 ≤ ∑ i, qt p₀ i * ℓ₀ i := by
    have hdiff : ∑ i, qt p₀ i * ℓ₀ i - ∑ i, q₀ i * ℓ₀ i =
        t * (∑ i, p₀ i * ℓ₀ i - ∑ i, q₀ i * ℓ₀ i) := by
      simp only [qt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
      have hs1 : ∑ i, (1 - t) * q₀ i * ℓ₀ i = (1 - t) * ∑ i, q₀ i * ℓ₀ i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hs2 : ∑ i, t * p₀ i * ℓ₀ i = t * ∑ i, p₀ i * ℓ₀ i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hs1, hs2]; ring
    have hbound : |∑ i, p₀ i * ℓ₀ i - ∑ i, q₀ i * ℓ₀ i| ≤ M := by
      calc |∑ i, p₀ i * ℓ₀ i - ∑ i, q₀ i * ℓ₀ i|
          ≤ |∑ i, p₀ i * ℓ₀ i| + |∑ i, q₀ i * ℓ₀ i| := abs_sub _ _
        _ ≤ (∑ i, |p₀ i * ℓ₀ i|) + (∑ i, |q₀ i * ℓ₀ i|) :=
            add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ M := by dsimp [M]; linarith
    have hM_pos : 0 < M := by
      have h1 : 0 ≤ ∑ i, |q₀ i * ℓ₀ i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have h2 : 0 ≤ ∑ i, |p₀ i * ℓ₀ i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      dsimp [M]; linarith
    have htM : t * M ≤ ε / 4 := (mul_le_mul_of_nonneg_right (min_le_right _ _) hM_pos.le).trans_eq
      (by field_simp)
    have hneg := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hbound) ht_pos.le
    linarith [hq₀_sum]
  have hfst : Tendsto Prod.fst (𝓝[{p : ι → ℝ | IsProbDist p} ×ˢ Set.univ] (p₀, ℓ₀))
      (𝓝[{p : ι → ℝ | IsProbDist p}] p₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨continuous_fst.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with pℓ hpℓ
    exact hpℓ.1
  filter_upwards [hfst.eventually hev_kl,
    (tendsto_order.mp hobj_lim).1 (klBallSup p₀ ℓ₀ r - ε) (by linarith)] with pℓ hm hl
  exact hl.le.trans (sum_mul_le_klBallSup hm)

/-- Joint continuity of `(p, ℓ) ↦ klBallSup p ℓ r` on `{p | IsProbDist p} × (ι → ℝ)` for any
fixed strictly positive radius `0 < r`. -/
theorem continuousOn_klBallSup {r : ℝ} (hr : 0 < r) :
    ContinuousOn (fun pℓ : (ι → ℝ) × (ι → ℝ) ↦ klBallSup pℓ.1 pℓ.2 r)
      ({p : ι → ℝ | IsProbDist p} ×ˢ Set.univ) := by
  rintro ⟨p₀, ℓ₀⟩ ⟨hp₀, -⟩
  rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
  filter_upwards [upper_semicontinuous_klBallSup hr.le (half_pos hε),
    lower_semicontinuous_klBallSup hr hp₀ (half_pos hε)] with pℓ hup hlo
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Subtype form of joint continuity of `(p, ℓ) ↦ klBallSup p.1 ℓ r` on
`{p : ι → ℝ // IsProbDist p} × (ι → ℝ)` for `0 < r`. -/
theorem continuous_klBallSup {r : ℝ} (hr : 0 < r) :
    Continuous (fun pℓ : {p : ι → ℝ // IsProbDist p} × (ι → ℝ) ↦ klBallSup pℓ.1.1 pℓ.2 r) := by
  rw [continuous_iff_continuousAt]; rintro ⟨⟨p₀, hp₀⟩, ℓ₀⟩
  exact ((continuousOn_klBallSup (ι := ι) hr).comp_continuous
    (continuous_subtype_val.prodMap continuous_id)
    fun pℓ ↦ ⟨pℓ.1.2, Set.mem_univ pℓ.2⟩).continuousAt

/-- Convergence of `klBallSup p ℓ r` to the simplex maximum $\max_{i \in \iota} \ell_i$ as
$r \to +\infty$ for interior distributions (`∀ i, 0 < p i`). -/
theorem tendsto_klBallSup_atTop {p : ι → ℝ} (hp : IsProbDist p) (hp_pos : ∀ i, 0 < p i)
    (ℓ : ι → ℝ) :
    Tendsto (fun r ↦ klBallSup p ℓ r) atTop
      (𝓝 (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hp.nonempty) ℓ)) := by
  classical
  let hne := Finset.univ_nonempty_iff.mpr hp.nonempty
  let M : ℝ := Finset.univ.sup' hne ℓ
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne ℓ
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ : ℝ := min (1 / 2) (ε / (2 * (|M| + |∑ i, p i * ℓ i| + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_lt : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let e : ι → ℝ := fun i ↦ if i = i₀ then 1 else 0
  let q : ι → ℝ := (1 - δ) • e + δ • p
  have hq_prob : IsProbDist q :=
    convex_isProbDist (isProbDist_ite_eq i₀) hp (sub_nonneg.mpr hδ_lt.le) hδ_pos.le
      (sub_add_cancel 1 δ)
  have hq_pos : ∀ i, 0 < q i := fun i ↦ add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr hδ_lt.le) ((isProbDist_ite_eq i₀).nonneg i))
    (mul_pos hδ_pos (hp_pos i))
  have hfin : finKLDiv p q ≠ ⊤ :=
    finKLDiv_ne_top_iff.mpr ⟨hp, hq_prob, fun i hqi ↦ False.elim ((hq_pos i).ne' hqi)⟩
  refine ⟨max (finKLDiv p q).toReal 0, fun r hr ↦ ?_⟩
  have hq_ball : q ∈ klBall p r := ⟨hq_prob, by
    rw [← ENNReal.ofReal_toReal hfin]; exact ENNReal.ofReal_le_ofReal ((le_max_left _ 0).trans hr)⟩
  have hq_sum : ∑ i, q i * ℓ i = (1 - δ) * M + δ * ∑ i, p i * ℓ i := by
    have he : ∑ i, e i * ℓ i = M := by simp only [e]; simp [← hi₀]; rfl
    calc ∑ i, q i * ℓ i = (1 - δ) * ∑ i, e i * ℓ i + δ * ∑ i, p i * ℓ i := by
          simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
            Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
      _ = _ := by rw [he]
  have hden_pos : 0 < |M| + |∑ i, p i * ℓ i| + 1 := by positivity
  have hgap : M - ∑ i, q i * ℓ i ≤ ε / 2 := by
    have hbd : M - ∑ i, p i * ℓ i ≤ |M| + |∑ i, p i * ℓ i| + 1 := by
      linarith [le_abs_self M, neg_le_abs (∑ i, p i * ℓ i)]
    calc M - ∑ i, q i * ℓ i = δ * (M - ∑ i, p i * ℓ i) := by rw [hq_sum]; ring
      _ ≤ δ * (|M| + |∑ i, p i * ℓ i| + 1) := mul_le_mul_of_nonneg_left hbd hδ_pos.le
      _ ≤ ε / 2 := (mul_le_mul_of_nonneg_right (min_le_right _ _) hden_pos.le).trans_eq
          (by field_simp)
  have hsup_le : klBallSup p ℓ r ≤ M := klBallSup_le_sup' hp ℓ ((le_max_right _ 0).trans hr)
  have hle_sup := sum_mul_le_klBallSup (ℓ := ℓ) hq_ball
  rw [show Finset.univ.sup' hne ℓ = M from rfl, Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The supremum over all positive KL ball radii $r \in (0, \infty)$ equals the simplex
supremum $\max_{i \in \iota} \ell_i$ when $p$ has full support (`∀ i, 0 < p i`). -/
theorem iSup_pos_klBallSup_eq_sup_simplex {p : ι → ℝ} (hp : IsProbDist p)
    (hp_pos : ∀ i, 0 < p i) (ℓ : ι → ℝ) :
    (⨆ r : Set.Ioi (0 : ℝ), klBallSup p ℓ r.1) =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hp.nonempty) ℓ := by
  let hne := Finset.univ_nonempty_iff.mpr hp.nonempty
  have hbdd : BddAbove (Set.range fun r : Set.Ioi (0 : ℝ) ↦ klBallSup p ℓ r.1) :=
    ⟨Finset.univ.sup' hne ℓ, by rintro _ ⟨r, rfl⟩; exact klBallSup_le_sup' hp ℓ r.2.le⟩
  refine le_antisymm (ciSup_le fun r ↦ klBallSup_le_sup' hp ℓ r.2.le)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp (tendsto_klBallSup_atTop hp hp_pos ℓ)) (ε / 2)
    (half_pos hε)
  have hr₀_dist := hR (max R 1) (le_max_left R 1)
  have hle_iSup : klBallSup p ℓ (max R 1) ≤ ⨆ r : Set.Ioi (0 : ℝ), klBallSup p ℓ r.1 :=
    le_ciSup hbdd ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right R 1)⟩
  rw [Real.dist_eq, abs_lt] at hr₀_dist; linarith

end KLBallAndSup

/-! ### 3. Dual Objective, Weak Duality, Strict Convexity, and Strong Duality -/

section DualTheory

variable {ι : Type*} [Fintype ι]

/-- One-dimensional KL dual objective
$f(p, \ell, r, \alpha) = \alpha - e^{-r} \exp\!\big(\sum_i p_i \log(\alpha - \ell_i)\big)$. -/
@[expose] noncomputable def klDualObj (p ℓ : ι → ℝ) (r α : ℝ) : ℝ :=
  α - Real.exp (-r) * Real.exp (∑ i, p i * Real.log (α - ℓ i))

/-- Unfolding formula for `PaperLib.Optimization.KLDuality.klDualObj`. -/
lemma klDualObj_def (p ℓ : ι → ℝ) (r α : ℝ) :
    klDualObj p ℓ r α = α - Real.exp (-r) * Real.exp (∑ i, p i * Real.log (α - ℓ i)) := rfl

/-- First derivative of `α ↦ klDualObj p ℓ r α` on $\{\alpha : \forall i, \ell_i < \alpha\}$. -/
@[expose] noncomputable def klDualDeriv (p ℓ : ι → ℝ) (r α : ℝ) : ℝ :=
  1 - Real.exp (-r) * Real.exp (∑ i, p i * Real.log (α - ℓ i)) * ∑ i, p i / (α - ℓ i)

/-- Unfolding formula for `PaperLib.Optimization.KLDuality.klDualDeriv`. -/
lemma klDualDeriv_def (p ℓ : ι → ℝ) (r α : ℝ) :
    klDualDeriv p ℓ r α =
      1 - Real.exp (-r) * Real.exp (∑ i, p i * Real.log (α - ℓ i)) * ∑ i, p i / (α - ℓ i) :=
  rfl

/-- Second derivative of `α ↦ klDualObj p ℓ r α` on $\{\alpha : \forall i, \ell_i < \alpha\}$. -/
@[expose] noncomputable def klDualDeriv2 (p ℓ : ι → ℝ) (r α : ℝ) : ℝ :=
  Real.exp (-r) * Real.exp (∑ i, p i * Real.log (α - ℓ i)) *
    (∑ i, p i / (α - ℓ i) ^ 2 - (∑ i, p i / (α - ℓ i)) ^ 2)

/-- Unfolding formula for `PaperLib.Optimization.KLDuality.klDualDeriv2`. -/
lemma klDualDeriv2_def (p ℓ : ι → ℝ) (r α : ℝ) :
    klDualDeriv2 p ℓ r α =
      Real.exp (-r) * Real.exp (∑ i, p i * Real.log (α - ℓ i)) *
        (∑ i, p i / (α - ℓ i) ^ 2 - (∑ i, p i / (α - ℓ i)) ^ 2) := rfl

private lemma hasDerivAt_sum_mul_log_sub (p ℓ : ι → ℝ) {α : ℝ} (hα : ∀ i, ℓ i < α) :
    HasDerivAt (fun a ↦ ∑ i, p i * Real.log (a - ℓ i)) (∑ i, p i / (α - ℓ i)) α :=
  HasDerivAt.fun_sum fun i _ ↦ by
    simpa [div_eq_mul_inv] using
      (((hasDerivAt_id α).sub_const (ℓ i)).log (sub_pos.mpr (hα i)).ne').const_mul (p i)

/-- First derivative of `α ↦ klDualObj p ℓ r α` whenever `∀ i, ℓ i < α`. -/
theorem hasDerivAt_klDualObj (p ℓ : ι → ℝ) (r : ℝ) {α : ℝ} (hα : ∀ i, ℓ i < α) :
    HasDerivAt (fun a ↦ klDualObj p ℓ r a) (klDualDeriv p ℓ r α) α := by
  refine ((hasDerivAt_id α).sub
    ((hasDerivAt_sum_mul_log_sub p ℓ hα).exp.const_mul (Real.exp (-r)))).congr_deriv ?_
  simp only [klDualDeriv_def]; ring

/-- Second derivative of `α ↦ klDualObj p ℓ r α` whenever `∀ i, ℓ i < α`. -/
theorem hasDerivAt_klDualDeriv (p ℓ : ι → ℝ) (r : ℝ) {α : ℝ} (hα : ∀ i, ℓ i < α) :
    HasDerivAt (fun a ↦ klDualDeriv p ℓ r a) (klDualDeriv2 p ℓ r α) α := by
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun a ↦ p i / (a - ℓ i)) (-(p i / (α - ℓ i) ^ 2)) α := fun i _ ↦ by
    have hi := (((hasDerivAt_id α).sub_const (ℓ i)).inv (sub_pos.mpr (hα i)).ne').const_mul (p i)
    refine (hi.congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun a ↦ (div_eq_mul_inv (p i) (a - ℓ i)).symm)
    simp only [id_eq]; ring
  have hinv : HasDerivAt (fun a ↦ ∑ i, p i / (a - ℓ i)) (-∑ i, p i / (α - ℓ i) ^ 2) α := by
    simpa [Finset.sum_neg_distrib] using HasDerivAt.fun_sum hterm
  have hd := (hasDerivAt_const α (1 : ℝ)).sub
    (((hasDerivAt_sum_mul_log_sub p ℓ hα).exp.const_mul (Real.exp (-r))).mul hinv)
  refine hd.congr_deriv ?_; simp only [klDualDeriv2_def]; ring

/-- **KL weak duality**: for every $q \in B_{\mathrm{KL}}(p, r)$ with $r \ge 0$ and every
$\alpha > \max_i \ell_i$,
$\sum_i q_i \ell_i \le \mathrm{klDualObj}(p, \ell, r, \alpha)$. -/
theorem sum_mul_le_klDualObj {p q ℓ : ι → ℝ} {r α : ℝ} (hp : IsProbDist p)
    (hq : q ∈ klBall p r) (hr : 0 ≤ r) (hα : ∀ i, ℓ i < α) :
    ∑ i, q i * ℓ i ≤ klDualObj p ℓ r α := by
  have habs : ∀ i, q i = 0 → p i = 0 := fun i hqi ↦ by_contra fun hpi ↦ by
    have hle := hq.2
    rw [finKLDiv_eq_top_of_pos_zero hp hq.1 (lt_of_le_of_ne (hp.nonneg i) (Ne.symm hpi)) hqi] at hle
    exact ENNReal.top_ne_ofReal (top_le_iff.mp hle).symm
  have hkl : ∑ i, p i * Real.log (p i / q i) ≤ r := by
    rw [← toReal_finKLDiv_eq_sum_log hp hq.1 habs]
    exact ENNReal.toReal_le_of_le_ofReal hr hq.2
  let u : ι → ℝ := fun i ↦ α - ℓ i
  have hu_pos : ∀ i, 0 < u i := fun i ↦ sub_pos.mpr (hα i)
  let C : ℝ := ∑ i, q i * u i
  have hC_eq : C = α - ∑ i, q i * ℓ i := by
    simp only [C, u, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq.1.sum_eq_one, one_mul]
  have hC_pos : 0 < C := by
    obtain ⟨i₀, hi₀⟩ := hq.1.exists_pos
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hq.1.nonneg i) (hu_pos i).le)
      ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (hu_pos i₀)⟩
  have hterm : ∀ i, p i * Real.log (u i) - p i * Real.log (p i / q i) - p i * Real.log C ≤
      q i * u i / C - p i := fun i ↦ by
    rcases (hp.nonneg i).eq_or_lt with hpi0 | hpi_pos
    · simp only [← hpi0, zero_mul, sub_self, sub_zero]
      exact div_nonneg (mul_nonneg (hq.1.nonneg i) (hu_pos i).le) hC_pos.le
    · have hqi_pos : 0 < q i := by
        by_contra hle; push Not at hle
        exact hpi_pos.ne' (habs i (le_antisymm hle (hq.1.nonneg i)))
      have hlog_le := Real.log_le_sub_one_of_pos
        (div_pos (mul_pos hqi_pos (hu_pos i)) (mul_pos hpi_pos hC_pos))
      have hlog_eq : Real.log (q i * u i / (p i * C)) =
          Real.log (u i) - Real.log (p i / q i) - Real.log C := by
        rw [Real.log_div (mul_pos hqi_pos (hu_pos i)).ne' (mul_pos hpi_pos hC_pos).ne',
          Real.log_mul hqi_pos.ne' (hu_pos i).ne', Real.log_mul hpi_pos.ne' hC_pos.ne',
          Real.log_div hpi_pos.ne' hqi_pos.ne']; ring
      have hmul := mul_le_mul_of_nonneg_left (hlog_eq ▸ hlog_le) hpi_pos.le
      have hcancel : p i * (q i * u i / (p i * C) - 1) = q i * u i / C - p i := by
        have hpne := hpi_pos.ne'; field_simp
      linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, hp.sum_eq_one, one_mul, ← Finset.sum_div]
    at hsum
  change ∑ i, p i * Real.log (u i) - ∑ i, p i * Real.log (p i / q i) - Real.log C ≤
    C / C - 1 at hsum
  rw [div_self hC_pos.ne', sub_self] at hsum
  have hexp : Real.exp (-r) * Real.exp (∑ i, p i * Real.log (u i)) ≤ C := by
    rw [← Real.exp_add]
    exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log hC_pos)
  rw [klDualObj_def]; linarith [hC_eq]

/-- Dual upper bound on `klBallSup`: for $p \in \Delta_\iota$, $r \ge 0$, and
$\alpha > \max_i \ell_i$,
$\mathrm{klBallSup}(p, \ell, r) \le \mathrm{klDualObj}(p, \ell, r, \alpha)$. -/
theorem klBallSup_le_klDualObj {p ℓ : ι → ℝ} (hp : IsProbDist p) {r α : ℝ} (hr : 0 ≤ r)
    (hα : ∀ i, ℓ i < α) : klBallSup p ℓ r ≤ klDualObj p ℓ r α := by
  obtain ⟨q, hq, hsum⟩ := exists_mem_klBall_sum_eq_klBallSup hp ℓ hr
  exact hsum ▸ sum_mul_le_klDualObj hp hq hr hα

private lemma sum_mul_sq_sub_sq_sum_mul_eq (p x : ι → ℝ) (hp_sum : ∑ i, p i = 1) :
    (∑ i, p i * x i ^ 2) - (∑ i, p i * x i) ^ 2 =
      (1 / 2 : ℝ) * ∑ i, ∑ j, p i * p j * (x i - x j) ^ 2 := by
  have ht : ∀ i j, p i * p j * (x i - x j) ^ 2 =
      p i * (p j * x j ^ 2) + p j * (p i * x i ^ 2) - 2 * (p i * x i) * (p j * x j) := fun _ _ ↦ by
    ring
  simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ i, ∑ j, p i * (p j * x j ^ 2)) = ∑ j, p j * x j ^ 2 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hp_sum, one_mul]
  have h2 : (∑ i, ∑ j, p j * (p i * x i ^ 2)) = ∑ i, p i * x i ^ 2 := by
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hp_sum, one_mul]
  have h3 : (∑ i, ∑ j, 2 * (p i * x i) * (p j * x j)) = 2 * (∑ i, p i * x i) ^ 2 := by
    have h4 : ∀ i j, 2 * (p i * x i) * (p j * x j) = 2 * ((p i * x i) * (p j * x j)) :=
      fun _ _ ↦ by ring
    simp_rw [h4, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [h1, h2, h3]; ring

/-- Nonnegativity of `klDualDeriv2` when $p \in \Delta_\iota$. -/
theorem klDualDeriv2_nonneg {p ℓ : ι → ℝ} (hp : IsProbDist p) (r α : ℝ) :
    0 ≤ klDualDeriv2 p ℓ r α := by
  rw [klDualDeriv2_def]
  refine mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) ?_
  have hsq : ∑ i, p i / (α - ℓ i) ^ 2 - (∑ i, p i / (α - ℓ i)) ^ 2 =
      (∑ i, p i * ((α - ℓ i)⁻¹) ^ 2) - (∑ i, p i * (α - ℓ i)⁻¹) ^ 2 := by
    simp [div_eq_mul_inv]
  rw [hsq, sum_mul_sq_sub_sq_sum_mul_eq p _ hp.sum_eq_one]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (hp.nonneg i) (hp.nonneg j)) (sq_nonneg _))

/-- Strict positivity of `klDualDeriv2` when $p \in \Delta_\iota$ has full support
`∀ i, 0 < p i`, $\ell$ is nonconstant, and `∀ i, ℓ i < α`. -/
theorem klDualDeriv2_pos {p ℓ : ι → ℝ} (hp : IsProbDist p) (hp_pos : ∀ i, 0 < p i)
    (hℓ : ∃ i j, ℓ i ≠ ℓ j) (r : ℝ) {α : ℝ} (hα : ∀ i, ℓ i < α) :
    0 < klDualDeriv2 p ℓ r α := by
  rw [klDualDeriv2_def]
  refine mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) ?_
  let x : ι → ℝ := fun i ↦ (α - ℓ i)⁻¹
  have hsq : ∑ i, p i / (α - ℓ i) ^ 2 - (∑ i, p i / (α - ℓ i)) ^ 2 =
      (∑ i, p i * x i ^ 2) - (∑ i, p i * x i) ^ 2 := by simp [x, div_eq_mul_inv]
  rw [hsq, sum_mul_sq_sub_sq_sum_mul_eq p x hp.sum_eq_one]
  obtain ⟨i₀, j₀, hij⟩ := hℓ
  have hne : x i₀ ≠ x j₀ := fun h ↦ by
    have hinv : α - ℓ i₀ = α - ℓ j₀ := inv_inj.mp h
    have hpos₁ : 0 < α - ℓ i₀ := sub_pos.mpr (hα i₀)
    have hpos₂ : 0 < α - ℓ j₀ := sub_pos.mpr (hα j₀)
    exact hij (by linarith)
  have hterm_pos : 0 < p i₀ * p j₀ * (x i₀ - x j₀) ^ 2 :=
    mul_pos (mul_pos (hp_pos i₀) (hp_pos j₀)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  have hsum_pos : 0 < ∑ i, ∑ j, p i * p j * (x i - x j) ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (hp.nonneg i) (hp.nonneg j)) (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun j _ ↦ mul_nonneg (mul_nonneg (hp.nonneg i₀)
        (hp.nonneg j)) (sq_nonneg _)) ⟨j₀, Finset.mem_univ j₀, hterm_pos⟩⟩
  linarith

/-- Strict monotonicity of $\alpha \mapsto \mathrm{klDualDeriv}(p, \ell, r, \alpha)$ on
$\{\alpha : \forall i, \ell_i < \alpha\}$ when $p \in \Delta_\iota$ has full support and $\ell$ is
nonconstant. -/
theorem strictMonoOn_klDualDeriv {p ℓ : ι → ℝ} (hp : IsProbDist p) (hp_pos : ∀ i, 0 < p i)
    (hℓ : ∃ i j, ℓ i ≠ ℓ j) (r : ℝ) :
    StrictMonoOn (fun α ↦ klDualDeriv p ℓ r α) {α : ℝ | ∀ i, ℓ i < α} := by
  let D : Set ℝ := {α : ℝ | ∀ i, ℓ i < α}
  have hD_conv : Convex ℝ D := fun x hx y hy a b ha hb hab i ↦ by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using hy i
    · have h1 := mul_lt_mul_of_pos_left (hx i) ha_pos
      have h2 := mul_le_mul_of_nonneg_left (hy i).le hb
      have hs : (a + b) * ℓ i = ℓ i := by rw [hab, one_mul]
      dsimp [smul_eq_mul]; linarith
  have hD_open : IsOpen D := by
    rw [show D = ⋂ i : ι, {α : ℝ | ℓ i < α} by ext α; simp [D]]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi
  have hint : ∀ α ∈ interior D, ∀ i, ℓ i < α := fun α ha ↦ by
    rw [hD_open.interior_eq] at ha; exact ha
  refine strictMonoOn_of_hasDerivWithinAt_pos hD_conv
    (fun α hα ↦ (hasDerivAt_klDualDeriv p ℓ r hα).continuousAt.continuousWithinAt)
    (fun α hα ↦ (hasDerivAt_klDualDeriv p ℓ r (hint α hα)).hasDerivWithinAt)
    (fun α hα ↦ klDualDeriv2_pos hp hp_pos hℓ r (hint α hα))

private lemma exists_klDualDeriv_neg {p ℓ : ι → ℝ} (hp : IsProbDist p) (hp_pos : ∀ i, 0 < p i)
    (hℓ : ∃ i j, ℓ i ≠ ℓ j) (r : ℝ) :
    ∃ α₁ : ℝ, (∀ i, ℓ i < α₁) ∧ klDualDeriv p ℓ r α₁ < 0 := by
  classical
  let hne := Finset.univ_nonempty_iff.mpr hp.nonempty
  let γ : ℝ := Finset.univ.sup' hne ℓ
  let M : Finset ι := Finset.univ.filter fun i ↦ ℓ i = γ
  let Mc : Finset ι := Finset.univ.filter fun i ↦ ℓ i ≠ γ
  obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup' hne ℓ
  have hM_ne : M.Nonempty := ⟨i_max, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_max.symm⟩⟩
  have hMc_ne : Mc.Nonempty := by
    obtain ⟨i₁, i₂, hne12⟩ := hℓ
    by_cases h1 : ℓ i₁ = γ
    · exact ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h2 ↦ hne12 (h1.trans h2.symm)⟩⟩
    · exact ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
  let pM : ℝ := ∑ i ∈ M, p i
  have hpM_pos : 0 < pM := Finset.sum_pos (fun i _ ↦ hp_pos i) hM_ne
  have hpMc_pos : 0 < ∑ i ∈ Mc, p i := Finset.sum_pos (fun i _ ↦ hp_pos i) hMc_ne
  have hpM_add : pM + ∑ i ∈ Mc, p i = 1 := by
    rw [← hp.sum_eq_one]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ ℓ i = γ) p
  have hpM_lt : pM < 1 := by linarith
  let δ : ℝ := Mc.inf' hMc_ne fun i ↦ γ - ℓ i
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun i hi ↦
    sub_pos.mpr (lt_of_le_of_ne (Finset.le_sup' ℓ (Finset.mem_univ i)) (Finset.mem_filter.mp hi).2)
  let K : ℝ := (r + (1 - pM) * |Real.log δ| + |Real.log pM| + 2) / (1 - pM)
  let ε : ℝ := Real.exp (-K)
  have hε_pos : 0 < ε := Real.exp_pos (-K)
  refine ⟨γ + ε, fun i ↦ lt_of_le_of_lt (Finset.le_sup' ℓ (Finset.mem_univ i))
    (lt_add_of_pos_right γ hε_pos), ?_⟩
  have hsum_log : pM * Real.log ε + (1 - pM) * Real.log δ ≤
      ∑ i, p i * Real.log (γ + ε - ℓ i) := by
    have hsplit : (∑ i ∈ M, p i * Real.log (γ + ε - ℓ i)) +
        ∑ i ∈ Mc, p i * Real.log (γ + ε - ℓ i) = ∑ i, p i * Real.log (γ + ε - ℓ i) :=
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ ℓ i = γ)
        (fun i ↦ p i * Real.log (γ + ε - ℓ i))
    have h1 : ∑ i ∈ M, p i * Real.log (γ + ε - ℓ i) = pM * Real.log ε := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [(Finset.mem_filter.mp hi).2]
    have h2 : (1 - pM) * Real.log δ ≤ ∑ i ∈ Mc, p i * Real.log (γ + ε - ℓ i) := by
      rw [show 1 - pM = ∑ i ∈ Mc, p i by linarith, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
        (Real.log_le_log hδ_pos (by have := Finset.inf'_le (fun j ↦ γ - ℓ j) hi; linarith))
        (hp_pos i).le
    linarith
  have hsum_inv : pM / ε ≤ ∑ i, p i / (γ + ε - ℓ i) := by
    have hsub := Finset.sum_le_univ_sum_of_nonneg (s := M) fun i ↦ div_nonneg (hp_pos i).le
      (sub_pos.mpr (lt_of_le_of_lt (Finset.le_sup' ℓ (Finset.mem_univ i))
        (lt_add_of_pos_right γ hε_pos))).le
    have heq : ∑ i ∈ M, p i / (γ + ε - ℓ i) = pM / ε := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [(Finset.mem_filter.mp hi).2]
    linarith
  have hexp_ge : Real.exp (1 : ℝ) ≤
      Real.exp (-r) * Real.exp (pM * Real.log ε + (1 - pM) * Real.log δ) * (pM / ε) := by
    have hcomb : Real.exp (-r) * Real.exp (pM * Real.log ε + (1 - pM) * Real.log δ) * (pM / ε) =
        Real.exp (-r + pM * (-K) + (1 - pM) * Real.log δ + Real.log pM + K) := by
      conv_lhs => rw [← Real.exp_log hpM_pos, div_eq_mul_inv, show ε = Real.exp (-K) from rfl,
        Real.log_exp (-K), ← Real.exp_neg, neg_neg]
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_log hpM_pos]
      congr 1; ring
    rw [hcomb]; refine Real.exp_le_exp.mpr ?_
    have hK_eq : (1 - pM) * K = r + (1 - pM) * |Real.log δ| + |Real.log pM| + 2 := by
      dsimp [K]; have hne_p := (sub_pos.mpr hpM_lt).ne'; field_simp
    have hmul1 : -(1 - pM) * |Real.log δ| ≤ (1 - pM) * Real.log δ := by
      nlinarith [sub_pos.mpr hpM_lt, neg_abs_le (Real.log δ)]
    linarith [neg_abs_le (Real.log pM)]
  have h1 : Real.exp (-r) * Real.exp (pM * Real.log ε + (1 - pM) * Real.log δ) * (pM / ε) ≤
      Real.exp (-r) * Real.exp (∑ i, p i * Real.log (γ + ε - ℓ i)) * (pM / ε) := by gcongr
  have h2 : Real.exp (-r) * Real.exp (∑ i, p i * Real.log (γ + ε - ℓ i)) * (pM / ε) ≤
      Real.exp (-r) * Real.exp (∑ i, p i * Real.log (γ + ε - ℓ i)) *
        ∑ i, p i / (γ + ε - ℓ i) := by gcongr
  have hgt_one : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  rw [klDualDeriv_def]; linarith [hexp_ge.trans (h1.trans h2)]

private lemma exists_klDualDeriv_pos {p ℓ : ι → ℝ} (hp : IsProbDist p) (hp_pos : ∀ i, 0 < p i)
    {r : ℝ} (hr : 0 < r) :
    ∃ α₂ : ℝ, (∀ i, ℓ i < α₂) ∧ 0 < klDualDeriv p ℓ r α₂ := by
  let hne := Finset.univ_nonempty_iff.mpr hp.nonempty
  let γ : ℝ := Finset.univ.sup' hne ℓ
  let m : ℝ := Finset.univ.inf' hne ℓ
  let A : ℝ := max 1 (2 * (γ - m) / (Real.exp r - 1))
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hgt : ∀ i, ℓ i < γ + A := fun i ↦
    lt_of_le_of_lt (Finset.le_sup' ℓ (Finset.mem_univ i)) (lt_add_of_pos_right γ hA_pos)
  refine ⟨γ + A, hgt, ?_⟩
  have hlog_le : ∑ i, p i * Real.log (γ + A - ℓ i) ≤ Real.log (γ - m + A) := by
    have hle := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ mul_le_mul_of_nonneg_left
      (show Real.log (γ + A - ℓ i) ≤ Real.log (γ - m + A) from
        Real.log_le_log (sub_pos.mpr (hgt i)) (by
          have hmi : m ≤ ℓ i := Finset.inf'_le ℓ (Finset.mem_univ i)
          exact (sub_le_sub_left hmi (γ + A)).trans_eq (by ring)))
      (hp_pos i).le
    simpa only [← Finset.sum_mul, hp.sum_eq_one, one_mul] using hle
  have hinv_le : ∑ i, p i / (γ + A - ℓ i) ≤ 1 / A := by
    have hle := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ div_le_div_of_nonneg_left
      (hp_pos i).le hA_pos (show A ≤ γ + A - ℓ i from by
        have hgi : ℓ i ≤ γ := Finset.le_sup' ℓ (Finset.mem_univ i)
        exact (sub_le_sub_left hgi (γ + A)).trans_eq' (by ring))
    simpa only [← Finset.sum_div, hp.sum_eq_one] using hle
  have her : 0 < Real.exp r - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hr)
  have hgm : 0 ≤ γ - m := sub_nonneg.mpr
    ((Finset.inf'_le ℓ hne.choose_spec).trans (Finset.le_sup' ℓ hne.choose_spec))
  have hratio : (γ - m) / A ≤ (Real.exp r - 1) / 2 := by
    have hA_ge : 2 * (γ - m) / (Real.exp r - 1) ≤ A := le_max_right _ _
    rw [div_le_iff₀ her] at hA_ge; rw [div_le_div_iff₀ hA_pos zero_lt_two]; linarith
  have hprod1 : Real.exp (∑ i, p i * Real.log (γ + A - ℓ i)) * ∑ i, p i / (γ + A - ℓ i) ≤
      1 + (γ - m) / A := by
    have hm := mul_le_mul ((Real.exp_le_exp.mpr hlog_le).trans_eq (Real.exp_log (by linarith)))
      hinv_le (Finset.sum_nonneg fun i _ ↦ div_nonneg (hp_pos i).le (sub_pos.mpr (hgt i)).le)
      (by linarith)
    have hA_ne := hA_pos.ne'
    exact hm.trans_eq (by rw [show γ - m + A = A + (γ - m) by ring]; field_simp)
  have hprod4 : Real.exp (-r) * ((1 + Real.exp r) / 2) = (Real.exp (-r) + 1) / 2 := by
    rw [mul_div_assoc', mul_add, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hbound : Real.exp (-r) * Real.exp (∑ i, p i * Real.log (γ + A - ℓ i)) *
      ∑ i, p i / (γ + A - ℓ i) ≤ (Real.exp (-r) + 1) / 2 := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hprod1.trans (by linarith)) (Real.exp_pos _).le).trans_eq
      hprod4
  have hexp_lt : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)
  rw [klDualDeriv_def]; linarith

/-- **Existence and uniqueness of the interior dual minimizer**: when $p \in \Delta_\iota$ has
full support `∀ i, 0 < p i`, $r > 0$, and $\ell$ is nonconstant, there exists a unique
$\alpha^\star > \max_i \ell_i$ solving $\mathrm{klDualDeriv}(p, \ell, r, \alpha^\star) = 0$. -/
theorem existsUnique_klDualOptAlpha {p ℓ : ι → ℝ} (hp : IsProbDist p) (hp_pos : ∀ i, 0 < p i)
    {r : ℝ} (hr : 0 < r) (hℓ : ∃ i j, ℓ i ≠ ℓ j) :
    ∃! α : ℝ, (∀ i, ℓ i < α) ∧ klDualDeriv p ℓ r α = 0 := by
  obtain ⟨α₁, hα₁_gt, hα₁_neg⟩ := exists_klDualDeriv_neg hp hp_pos hℓ r
  obtain ⟨α₂, hα₂_gt, hα₂_pos⟩ := exists_klDualDeriv_pos hp hp_pos hr
  have hmono := strictMonoOn_klDualDeriv hp hp_pos hℓ r
  have hα₁₂ : α₁ < α₂ := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith
    · linarith [hmono hα₂_gt hα₁_gt hlt]
  have hcont : ContinuousOn (fun α ↦ klDualDeriv p ℓ r α) (Set.Icc α₁ α₂) := fun α hα ↦
    (hasDerivAt_klDualDeriv p ℓ r fun i ↦ lt_of_lt_of_le (hα₁_gt i)
      hα.1).continuousAt.continuousWithinAt
  obtain ⟨αStar, hαStar_mem, hαStar_zero⟩ :=
    intermediate_value_Icc hα₁₂.le hcont ⟨hα₁_neg.le, hα₂_pos.le⟩
  have hαStar_gt : ∀ i, ℓ i < αStar := fun i ↦ lt_of_lt_of_le (hα₁_gt i) hαStar_mem.1
  refine ⟨αStar, ⟨hαStar_gt, hαStar_zero⟩, fun α' ⟨hα'_gt, hα'_zero⟩ ↦ by_contra fun hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hmono hα'_gt hαStar_gt hlt]
  · linarith [hmono hαStar_gt hα'_gt hgt]

/-- **Strong duality and tilted primal attainment**: at a stationary multiplier $\alpha^\star >
\max_i \ell_i$ with $\mathrm{klDualDeriv}(p, \ell, r, \alpha^\star) = 0$, the worst-case
expectation `klBallSup p ℓ r` equals `klDualObj p ℓ r αStar` and is attained by the
exponentially tilted distribution $q^\star_i = e^{-r}\exp(\sum_j p_j \log(\alpha^\star - \ell_j))
\frac{p_i}{\alpha^\star - \ell_i}$ on the sphere $D(p \Vert q^\star) = r$. -/
theorem klBallSup_eq_klDualObj {p ℓ : ι → ℝ} (hp : IsProbDist p) (hp_pos : ∀ i, 0 < p i)
    {r : ℝ} (hr : 0 < r) {αStar : ℝ}
    (hα_lt : ∀ i, ℓ i < αStar) (hderiv : klDualDeriv p ℓ r αStar = 0) :
    klBallSup p ℓ r = klDualObj p ℓ r αStar ∧
      ∃ qStar ∈ klBall p r,
        (∀ i, qStar i =
          Real.exp (-r) * Real.exp (∑ j, p j * Real.log (αStar - ℓ j)) *
            p i / (αStar - ℓ i)) ∧
        finKLDiv p qStar = ENNReal.ofReal r ∧ ∑ i, qStar i * ℓ i = klBallSup p ℓ r := by
  let Z : ℝ := Real.exp (-r) * Real.exp (∑ j, p j * Real.log (αStar - ℓ j))
  have hZ_pos : 0 < Z := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  let qStar : ι → ℝ := fun i ↦ Z * p i / (αStar - ℓ i)
  have hqStar_pos : ∀ i, 0 < qStar i := fun i ↦
    div_pos (mul_pos hZ_pos (hp_pos i)) (sub_pos.mpr (hα_lt i))
  have hqStar_sum : ∑ i, qStar i = 1 := by
    rw [show ∑ i, qStar i = Z * ∑ i, p i / (αStar - ℓ i) by
      simp only [qStar, mul_div_assoc, ← Finset.mul_sum]]
    rw [klDualDeriv_def] at hderiv; change 1 - Z * ∑ i, p i / (αStar - ℓ i) = 0 at hderiv; linarith
  have hqStar_prob : IsProbDist qStar := ⟨fun i ↦ (hqStar_pos i).le, hqStar_sum⟩
  have hkl_eq : finKLDiv p qStar = ENNReal.ofReal r := by
    rw [finKLDiv_eq_ofReal_sum_log hp hqStar_prob fun i hi ↦ False.elim ((hqStar_pos i).ne' hi)]
    congr 1
    have hlogZ : Real.log Z = -r + ∑ j, p j * Real.log (αStar - ℓ j) := by
      dsimp [Z]; rw [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp,
        Real.log_exp]
    have hterm : ∀ i, p i * Real.log (p i / qStar i) =
        p i * Real.log (αStar - ℓ i) - p i * Real.log Z := fun i ↦ by
      have hdiv : p i / qStar i = (αStar - ℓ i) / Z := by
        dsimp [qStar]; have hpne := (hp_pos i).ne'; have hZne := hZ_pos.ne'
        have hane := (sub_pos.mpr (hα_lt i)).ne'; field_simp
      rw [hdiv, Real.log_div (sub_pos.mpr (hα_lt i)).ne' hZ_pos.ne']; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.sum_eq_one, one_mul, hlogZ]; ring
  have hqStar_ball : qStar ∈ klBall p r := ⟨hqStar_prob, hkl_eq.le⟩
  have hqStar_obj : ∑ i, qStar i * ℓ i = klDualObj p ℓ r αStar := by
    have hdiff : ∑ i, qStar i * (αStar - ℓ i) = Z := by
      have hterm : ∀ i, qStar i * (αStar - ℓ i) = Z * p i := fun i ↦
        div_mul_cancel₀ _ (sub_pos.mpr (hα_lt i)).ne'
      simp_rw [hterm, ← Finset.mul_sum, hp.sum_eq_one, mul_one]
    have hsplit : ∑ i, qStar i * (αStar - ℓ i) = αStar - ∑ i, qStar i * ℓ i := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hqStar_prob.sum_eq_one, one_mul]
    rw [klDualObj_def]; change ∑ i, qStar i * ℓ i = αStar - Z; linarith
  have hsup_eq : klBallSup p ℓ r = klDualObj p ℓ r αStar :=
    le_antisymm (klBallSup_le_klDualObj hp hr.le hα_lt)
      (hqStar_obj ▸ sum_mul_le_klBallSup hqStar_ball)
  exact ⟨hsup_eq, qStar, hqStar_ball, fun _ ↦ rfl, hkl_eq, hqStar_obj.trans hsup_eq.symm⟩

/-- Global minimality of the stationary multiplier $\alpha^\star$ among all dual variables
$\alpha > \max_i \ell_i$, giving $\mathrm{klBallSup}(p, \ell, r) =
\inf_{\alpha > \max_i \ell_i} \mathrm{klDualObj}(p, \ell, r, \alpha)$. -/
theorem klBallSup_eq_iInf_klDualObj {p ℓ : ι → ℝ} (hp : IsProbDist p) (hp_pos : ∀ i, 0 < p i)
    {r : ℝ} (hr : 0 < r) (hℓ : ∃ i j, ℓ i ≠ ℓ j) :
    (⨅ α : {α : ℝ // ∀ i, ℓ i < α}, klDualObj p ℓ r α.1) = klBallSup p ℓ r := by
  obtain ⟨αStar, ⟨hα_lt, hderiv⟩, -⟩ := existsUnique_klDualOptAlpha hp hp_pos hr hℓ
  have hstrong := (klBallSup_eq_klDualObj hp hp_pos hr hα_lt hderiv).1
  have : Nonempty {α : ℝ // ∀ i, ℓ i < α} := ⟨⟨αStar, hα_lt⟩⟩
  have hbdd : BddBelow (Set.range fun α : {α : ℝ // ∀ i, ℓ i < α} ↦ klDualObj p ℓ r α.1) :=
    ⟨klBallSup p ℓ r, by rintro _ ⟨α, rfl⟩; exact klBallSup_le_klDualObj hp hr.le α.2⟩
  refine le_antisymm ?_ (le_ciInf fun α ↦ klBallSup_le_klDualObj hp hr.le α.2)
  exact hstrong ▸ ciInf_le hbdd ⟨αStar, hα_lt⟩

end DualTheory

/-! ### 4. Nontrivial Binary Witnesses -/

section Witnesses

/-- Positive active witness on $\mathrm{Fin}\,2$: `binaryPrior (1 / 4)` belongs to
`klBall (binaryPrior (1 / 2)) 1` with strictly positive finite KL divergence. -/
private theorem klBall_finTwo_witness :
    binaryPrior (1 / 4) ∈ klBall (binaryPrior (1 / 2)) 1 ∧
      0 < finKLDiv (binaryPrior (1 / 2)) (binaryPrior (1 / 4)) ∧
      finKLDiv (binaryPrior (1 / 2)) (binaryPrior (1 / 4)) < ⊤ := by
  have hp : IsProbDist (binaryPrior (1 / 2)) := isProbDist_binaryPrior (by norm_num) (by norm_num)
  have hq : IsProbDist (binaryPrior (1 / 4)) := isProbDist_binaryPrior (by norm_num) (by norm_num)
  have habs : ∀ i : Fin 2, binaryPrior (1 / 4) i = 0 → binaryPrior (1 / 2) i = 0 := by
    intro i hi
    fin_cases i
    · simp at hi
    · simp at hi; norm_num at hi
  have hsum : ∑ i : Fin 2, binaryPrior (1 / 2) i *
      Real.log (binaryPrior (1 / 2) i / binaryPrior (1 / 4) i) =
      (1 / 2 : ℝ) * Real.log (4 / 3) := by
    rw [Fin.sum_univ_two, binaryPrior_zero, binaryPrior_one, binaryPrior_zero, binaryPrior_one]
    have hlog : Real.log ((1 / 2 : ℝ) / (1 / 4)) + Real.log ((1 - 1 / 2 : ℝ) / (1 - 1 / 4)) =
        Real.log (4 / 3) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    linarith
  have hkl : finKLDiv (binaryPrior (1 / 2)) (binaryPrior (1 / 4)) =
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (4 / 3)) := by
    rw [finKLDiv_eq_ofReal_sum_log hp hq habs, hsum]
  have hle_one : (1 / 2 : ℝ) * Real.log (4 / 3) ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
  refine ⟨⟨hq, hkl ▸ ENNReal.ofReal_le_ofReal hle_one⟩, ?_, ?_⟩
  · rw [hkl, ENNReal.ofReal_pos]
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  · rw [hkl]; exact ENNReal.ofReal_lt_top

/-- Strict worst-case separation witness on $\mathrm{Fin}\,2$: for `p = binaryPrior (1 / 2)` and
loss $\ell = (0, 1)$, `klBallSup p ℓ 1` strictly exceeds the nominal expectation `1 / 2`. -/
private theorem klBallSup_finTwo_strict_witness :
    let p := binaryPrior (1 / 2)
    let ℓ : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
    ∑ i, p i * ℓ i < klBallSup p ℓ 1 := by
  intro p ℓ
  have hle := sum_mul_le_klBallSup (ℓ := ℓ) klBall_finTwo_witness.1
  have hp_sum : ∑ i, p i * ℓ i = 1 / 2 := by
    rw [Fin.sum_univ_two]; simp [p, ℓ]; norm_num
  have hq_sum : ∑ i, binaryPrior (1 / 4) i * ℓ i = 3 / 4 := by
    rw [Fin.sum_univ_two]; simp [ℓ]; norm_num
  linarith

/-- Boundary singularity negative witness on $\mathrm{Fin}\,2$: `binaryPrior 0` has infinite KL
divergence from `binaryPrior (1 / 2)` and therefore does not belong to
`klBall (binaryPrior (1 / 2)) 1`. -/
private theorem finKLDiv_boundary_top_witness :
    finKLDiv (binaryPrior (1 / 2)) (binaryPrior 0) = ⊤ ∧
      binaryPrior 0 ∉ klBall (binaryPrior (1 / 2)) 1 := by
  have hp : IsProbDist (binaryPrior (1 / 2)) := isProbDist_binaryPrior (by norm_num) (by norm_num)
  have hq : IsProbDist (binaryPrior 0) := isProbDist_binaryPrior (by norm_num) (by norm_num)
  have htop := finKLDiv_eq_top_of_pos_zero hp hq (i := 0) (by norm_num) (by simp)
  exact ⟨htop, fun hmem ↦ ENNReal.top_ne_ofReal (top_le_iff.mp (htop ▸ hmem.2)).symm⟩

end Witnesses

end PaperLib.Optimization.KLDuality
