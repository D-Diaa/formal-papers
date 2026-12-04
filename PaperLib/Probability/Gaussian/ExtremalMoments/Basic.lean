module

public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.HasLaw

/-!
# Gaussian Extremal Moments: Argmax Index, Bridges, and Exact Identities

Canonical least-index argmax `PaperLib.ProbabilityTheory.extremeIndex` on `Fin n → ℝ`, almost-sure
tie-freeness and uniform `1 / n` equidistribution under i.i.d. standard Gaussians, canonical
extremal and non-extremal moments (`μ_n`, `s_n`, `w_n`, `v_n`), general `iIndepFun` / `HasLaw`
and conditional expectation bridges, exact algebraic identities, and `n = 1, 2` evaluations.

## Main definitions

- `PaperLib.ProbabilityTheory.extremeIndex`: canonical least-index argmax on `Fin n → ℝ`.
- `PaperLib.ProbabilityTheory.iidStdGaussian`: `n`-fold i.i.d. standard Gaussian measure.
- `PaperLib.ProbabilityTheory.gaussianExtremeMean`,
  `PaperLib.ProbabilityTheory.gaussianExtremeSqMoment`,
  `PaperLib.ProbabilityTheory.gaussianNonExtremeSqMoment`,
  `PaperLib.ProbabilityTheory.gaussianExtremeCrossMoment`: canonical extremal and non-extremal
  moments (`μ_n`, `s_n`, `w_n`, `v_n`).

## Main results

- `PaperLib.ProbabilityTheory.ae_pairwise_ne_of_iIndepFun_gaussianReal`,
  `PaperLib.ProbabilityTheory.ae_pairwise_ne_iidStdGaussian`,
  `PaperLib.ProbabilityTheory.ae_unique_max_iidStdGaussian`,
  `PaperLib.ProbabilityTheory.measureReal_extremeIndex_eq`: almost-sure uniqueness and uniform
  `1 / n` equidistribution of the argmax index.
- `PaperLib.ProbabilityTheory.integral_apply_extremeIndex_eq`,
  `PaperLib.ProbabilityTheory.integral_sq_apply_extremeIndex_eq`,
  `PaperLib.ProbabilityTheory.integral_sum_erase_extremeIndex_eq`,
  `PaperLib.ProbabilityTheory.cond_integral_ne_extremeIndex`,
  `PaperLib.ProbabilityTheory.cond_integral_sq_ne_extremeIndex`,
  `PaperLib.ProbabilityTheory.cond_integral_extreme_mul_ne_extremeIndex`: `iIndepFun` / `HasLaw`
  and conditional expectation bridges.
- `PaperLib.ProbabilityTheory.gaussianExtremeCrossMoment_eq`,
  `PaperLib.ProbabilityTheory.gaussianNonExtremeSqMoment_eq_add_one`,
  `PaperLib.ProbabilityTheory.gaussianNonExtremeSqMoment_eq_sub_div`,
  `PaperLib.ProbabilityTheory.gaussianExtremeMean_one`,
  `PaperLib.ProbabilityTheory.gaussianExtremeSqMoment_one`,
  `PaperLib.ProbabilityTheory.gaussianExtremeSqMoment_two`,
  `PaperLib.ProbabilityTheory.gaussianExtremeCrossMoment_two`,
  `PaperLib.ProbabilityTheory.gaussianNonExtremeSqMoment_two`,
  `PaperLib.ProbabilityTheory.gaussianExtremeMean_two`: exact identities and `n = 1, 2` evaluations.

## References

- Svante Janson, *Gaussian Hilbert Spaces*, Cambridge University Press, 1997
  (DOI: 10.1017/cbo9780511526169).
- Stéphane Boucheron, Gábor Lugosi, and Pascal Massart, *Concentration Inequalities: A
  Nonasymptotic Theory of Independence*, Oxford University Press, 2013
  (DOI: 10.1093/acprof:oso/9780199535255.001.0001).
- Uffe Haagerup, *The best constants in the Khintchine inequality*, Studia Mathematica 70 (1981),
  231–283 (DOI: 10.4064/sm-70-3-231-283).
- Rafał Latała, *Estimates of moments and tails of Gaussian chaoses*, The Annals of Probability 34
  (2006), 2315–2331 (DOI: 10.1214/009117906000000421).
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Canonical Argmax Index and Equidistribution -/

section ExtremeIndex

/-- Canonical least index `i : Fin n` attaining the coordinatewise maximum
`Finset.univ.sup' Finset.univ_nonempty x`. -/
def extremeIndex {n : ℕ} [NeZero n] (x : Fin n → ℝ) : Fin n :=
  (@Finset.filter (Fin n) (fun i ↦ x i = Finset.univ.sup' Finset.univ_nonempty x)
    (Classical.decPred _) Finset.univ).min' (by
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩⟩)

/-- Definitional formula for `PaperLib.ProbabilityTheory.extremeIndex`. -/
theorem extremeIndex_def {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    extremeIndex x =
      (@Finset.filter (Fin n) (fun i ↦ x i = Finset.univ.sup' Finset.univ_nonempty x)
        (Classical.decPred _) Finset.univ).min' (by
          obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩⟩) := by
  rfl

/-- The coordinate at `PaperLib.ProbabilityTheory.extremeIndex x` equals the maximum of `x`. -/
theorem apply_extremeIndex_eq_sup' {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    x (extremeIndex x) = Finset.univ.sup' Finset.univ_nonempty x := by
  classical
  have hmem := Finset.min'_mem
    (@Finset.filter (Fin n) (fun i ↦ x i = Finset.univ.sup' Finset.univ_nonempty x)
      (Classical.decPred _) Finset.univ)
    (by
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩⟩)
  exact (Finset.mem_filter.mp hmem).2

/-- Every coordinate of `x` is bounded above by `x (extremeIndex x)`. -/
theorem le_apply_extremeIndex {n : ℕ} [NeZero n] (x : Fin n → ℝ) (i : Fin n) :
    x i ≤ x (extremeIndex x) := by
  rw [apply_extremeIndex_eq_sup' x]; exact Finset.le_sup' x (Finset.mem_univ i)

/-- Any index attaining the supremum of `x` is at least
`PaperLib.ProbabilityTheory.extremeIndex x`. -/
theorem extremeIndex_le_of_eq_sup' {n : ℕ} [NeZero n] {x : Fin n → ℝ} {i : Fin n}
    (hi : x i = Finset.univ.sup' Finset.univ_nonempty x) : extremeIndex x ≤ i := by
  classical
  exact Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- Every coordinate strictly preceding `PaperLib.ProbabilityTheory.extremeIndex x` is strictly
smaller than `x (extremeIndex x)`. -/
theorem lt_apply_extremeIndex_of_lt {n : ℕ} [NeZero n] {x : Fin n → ℝ} {i : Fin n}
    (hi : i < extremeIndex x) : x i < x (extremeIndex x) := by
  refine lt_of_le_of_ne (le_apply_extremeIndex x i) fun h ↦ ?_
  exact absurd ((extremeIndex_le_of_eq_sup' (h.trans (apply_extremeIndex_eq_sup' x))).trans_lt hi)
    (lt_irrefl _)

/-- Characterization of `PaperLib.ProbabilityTheory.extremeIndex x = j`: strict inequality before
`j` and non-strict maximality everywhere. -/
theorem extremeIndex_eq_iff {n : ℕ} [NeZero n] (x : Fin n → ℝ) (j : Fin n) :
    extremeIndex x = j ↔ (∀ i < j, x i < x j) ∧ ∀ i, x i ≤ x j := by
  refine ⟨fun h ↦ h ▸ ⟨fun _ hi ↦ lt_apply_extremeIndex_of_lt hi, le_apply_extremeIndex x⟩,
    fun ⟨hlt, hle⟩ ↦ ?_⟩
  have hsup : x j = Finset.univ.sup' Finset.univ_nonempty x :=
    le_antisymm (Finset.le_sup' x (Finset.mem_univ j)) (Finset.sup'_le _ _ fun i _ ↦ hle i)
  refine le_antisymm (extremeIndex_le_of_eq_sup' hsup) (le_of_not_gt fun hlt_j ↦ ?_)
  have hlt_x := hlt (extremeIndex x) hlt_j
  rw [apply_extremeIndex_eq_sup' x, ← hsup] at hlt_x
  exact (lt_irrefl _) hlt_x

/-- If `j` is the unique strict maximizer of `x`, then
`PaperLib.ProbabilityTheory.extremeIndex x = j`. -/
theorem extremeIndex_eq_of_strict_max {n : ℕ} [NeZero n] {x : Fin n → ℝ} {j : Fin n}
    (hj : ∀ i, i ≠ j → x i < x j) : extremeIndex x = j := by
  refine (extremeIndex_eq_iff x j).mpr ⟨fun i hi ↦ hj i hi.ne, fun i ↦ ?_⟩
  by_cases h : i = j
  · exact h ▸ le_rfl
  · exact (hj i h).le

/-- On a 1-element vector, `PaperLib.ProbabilityTheory.extremeIndex` is always `0`. -/
@[simp, grind =]
theorem extremeIndex_fin_one (x : Fin 1 → ℝ) : extremeIndex x = 0 := Subsingleton.elim _ _

/-- `PaperLib.ProbabilityTheory.extremeIndex` is measurable from `Fin n → ℝ` to `Fin n`. -/
@[fun_prop]
theorem measurable_extremeIndex {n : ℕ} [NeZero n] : Measurable (extremeIndex (n := n)) := by
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion s.toFinite.countable fun j _ ↦ ?_
  have hpre : (extremeIndex (n := n)) ⁻¹' {j} =
      (⋂ i : {i : Fin n // i < j}, {x : Fin n → ℝ | x i.1 < x j}) ∩
        (⋂ i : Fin n, {x : Fin n → ℝ | x i ≤ x j}) := by
    ext x; simp [extremeIndex_eq_iff]
  rw [hpre]
  have h1 : MeasurableSet (⋂ i : {i : Fin n // i < j}, {x : Fin n → ℝ | x i.1 < x j}) :=
    MeasurableSet.iInter fun i ↦
      measurableSet_lt (measurable_pi_apply i.1) (measurable_pi_apply j)
  exact h1.inter (MeasurableSet.iInter fun i ↦
    measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j))

/-- Canonical `n`-dimensional i.i.d. standard Gaussian product law on `Fin n → ℝ`. -/
def iidStdGaussian (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ gaussianReal 0 1

/-- Definitional formula for `PaperLib.ProbabilityTheory.iidStdGaussian`. -/
theorem iidStdGaussian_def (n : ℕ) :
    iidStdGaussian n = Measure.pi fun _ : Fin n ↦ gaussianReal 0 1 := by
  rfl

instance instIsProbabilityMeasureIidStdGaussian (n : ℕ) :
    IsProbabilityMeasure (iidStdGaussian n) := by rw [iidStdGaussian_def]; infer_instance

/-- Each coordinate evaluation `x ↦ x i` has standard normal law under
`PaperLib.ProbabilityTheory.iidStdGaussian n`. -/
theorem hasLaw_eval_iidStdGaussian (n : ℕ) (i : Fin n) :
    HasLaw (fun x : Fin n → ℝ ↦ x i) (gaussianReal 0 1) (iidStdGaussian n) := by
  rw [iidStdGaussian_def]
  exact (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).hasLaw

/-- Coordinate evaluations are jointly independent under
`PaperLib.ProbabilityTheory.iidStdGaussian n`. -/
theorem iIndepFun_eval_iidStdGaussian (n : ℕ) :
    iIndepFun (fun i (x : Fin n → ℝ) ↦ x i) (iidStdGaussian n) := by
  rw [iidStdGaussian_def]; exact iIndepFun_pi fun _ ↦ aemeasurable_id

private lemma hasLaw_neg_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : HasLaw Y (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ -Y ω) (gaussianReal 0 1) P := by
  refine ⟨hY.aemeasurable.neg, ?_⟩
  have hcomp : P.map ((fun x : ℝ ↦ -x) ∘ Y) = (P.map Y).map (fun x : ℝ ↦ -x) :=
    (AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hY.aemeasurable).symm
  change P.map ((fun x : ℝ ↦ -x) ∘ Y) = gaussianReal 0 1
  rw [hcomp, hY.map_eq]
  simpa using gaussianReal_map_neg (μ := 0) (v := 1)

/-- Almost-everywhere pairwise distinctness of independent standard Gaussian random variables. -/
theorem ae_pairwise_ne_of_iIndepFun_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P, Pairwise fun i j : Fin n ↦ X i ω ≠ X j ω := by
  have hprob : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have heq_null (i j : Fin n) (hij : i ≠ j) : P {ω | X i ω = X j ω} = 0 := by
    have hind : IndepFun (X i) (fun ω ↦ -X j ω) P :=
      (hindep.indepFun hij).comp measurable_id measurable_neg
    have h2 : (1 : ℝ≥0) + 1 = 2 := by norm_num
    have hmap : P.map (fun ω ↦ X i ω - X j ω) = gaussianReal 0 2 := by
      have h := gaussianReal_add_gaussianReal_of_indepFun hind (hlaw i)
        (hasLaw_neg_stdGaussian (hlaw j))
      simpa [Pi.add_def, sub_eq_add_neg, h2] using h
    have hnull : NullSingletonClass (gaussianReal 0 2) :=
      nullSingletonClass_gaussianReal two_ne_zero
    have h0 : P ((fun ω ↦ X i ω - X j ω) ⁻¹' {0}) = 0 := by
      have hsub := Measure.map_apply_of_aemeasurable
        ((hlaw i).aemeasurable.sub (hlaw j).aemeasurable) (measurableSet_singleton (0 : ℝ))
      change (P.map (fun ω ↦ X i ω - X j ω)) {0} = P ((fun ω ↦ X i ω - X j ω) ⁻¹' {0}) at hsub
      rw [← hsub, hmap]
      exact measure_singleton 0
    refine measure_mono_null (fun ω (hω : X i ω = X j ω) ↦ ?_) h0
    simp [hω]
  have hall : ∀ᵐ ω ∂P, ∀ i j : Fin n, i ≠ j → X i ω ≠ X j ω := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · exact ae_of_all _ fun _ h ↦ absurd hij h
    · have hne0 : P {ω | ¬X i ω ≠ X j ω} = 0 := by simpa only [not_not] using heq_null i j hij
      filter_upwards [ae_iff.mpr hne0] with ω hω _ using hω
  filter_upwards [hall] with ω hω i j hij using hω i j hij

/-- Almost-everywhere pairwise distinctness of coordinates under
`PaperLib.ProbabilityTheory.iidStdGaussian`. -/
theorem ae_pairwise_ne_iidStdGaussian (n : ℕ) :
    ∀ᵐ x ∂iidStdGaussian n, Pairwise fun i j : Fin n ↦ x i ≠ x j :=
  ae_pairwise_ne_of_iIndepFun_gaussianReal (iIndepFun_eval_iidStdGaussian n)
    (hasLaw_eval_iidStdGaussian n)

/-- Almost-everywhere strict uniqueness of the maximum coordinate under
`PaperLib.ProbabilityTheory.iidStdGaussian`. -/
theorem ae_unique_max_iidStdGaussian (n : ℕ) [NeZero n] :
    ∀ᵐ x ∂iidStdGaussian n, ∀ i : Fin n, i ≠ extremeIndex x → x i < x (extremeIndex x) := by
  filter_upwards [ae_pairwise_ne_iidStdGaussian n] with x hpair i hi
  exact lt_of_le_of_ne (le_apply_extremeIndex x i) (hpair hi)

private lemma extremeIndex_comp_perm_of_pairwise {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hpair : Pairwise fun i j ↦ x i ≠ x j) (σ : Equiv.Perm (Fin n)) :
    extremeIndex (fun i ↦ x (σ i)) = σ.symm (extremeIndex x) := by
  refine extremeIndex_eq_of_strict_max fun i hi ↦ ?_
  have hne : σ i ≠ extremeIndex x := fun h ↦ hi (by rw [← h, Equiv.symm_apply_apply])
  simpa only [Equiv.apply_symm_apply] using
    lt_of_le_of_ne (le_apply_extremeIndex x (σ i)) (hpair hne)

private lemma measurePreserving_piCongrLeft_iidStdGaussian {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ)
      (iidStdGaussian n) (iidStdGaussian n) := by
  rw [iidStdGaussian_def]; exact measurePreserving_piCongrLeft (fun _ : Fin n ↦ gaussianReal 0 1) σ

private lemma piCongrLeft_symm_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ).symm x = fun i ↦ x (σ i) := rfl

/-- Uniform `1 / n` argmax probability under `PaperLib.ProbabilityTheory.iidStdGaussian n`. -/
theorem measureReal_extremeIndex_iidStdGaussian {n : ℕ} [NeZero n] (j : Fin n) :
    (iidStdGaussian n).real {x | extremeIndex x = j} = (n : ℝ)⁻¹ := by
  have heq (k : Fin n) :
      (iidStdGaussian n).real {x | extremeIndex x = j} =
        (iidStdGaussian n).real {x | extremeIndex x = k} := by
    let σ : Equiv.Perm (Fin n) := Equiv.swap j k
    have hmp := (measurePreserving_piCongrLeft_iidStdGaussian σ).symm
    have hcongr : (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ).symm ⁻¹'
        {x | extremeIndex x = j} =ᵐ[iidStdGaussian n] {x | extremeIndex x = k} := by
      filter_upwards [ae_pairwise_ne_iidStdGaussian n] with x hpair
      simp only [mem_preimage, mem_ofPred_eq, piCongrLeft_symm_eq]
      rw [extremeIndex_comp_perm_of_pairwise hpair σ, Equiv.symm_apply_eq]
      simp [σ]
    calc (iidStdGaussian n).real {x | extremeIndex x = j}
        = ((iidStdGaussian n).map
            (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ).symm).real
            {x | extremeIndex x = j} := by rw [hmp.map_eq]
      _ = (iidStdGaussian n).real ((MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ).symm ⁻¹'
            {x | extremeIndex x = j}) :=
          map_measureReal_apply hmp.measurable (measurable_extremeIndex (measurableSet_singleton j))
      _ = (iidStdGaussian n).real {x | extremeIndex x = k} := measureReal_congr hcongr
  have hsum : ∑ k : Fin n, (iidStdGaussian n).real {x | extremeIndex x = k} = 1 := by
    have hdisj : Pairwise fun k l : Fin n ↦
        Disjoint {x : Fin n → ℝ | extremeIndex x = k} {x | extremeIndex x = l} :=
      fun k l hkl ↦ Set.disjoint_iff.mpr fun _ ⟨hk, hl⟩ ↦ hkl (hk.symm.trans hl)
    have hunion : (⋃ k : Fin n, {x : Fin n → ℝ | extremeIndex x = k}) = Set.univ := by ext x; simp
    rw [← measureReal_iUnion_fintype hdisj
      fun k ↦ measurable_extremeIndex (measurableSet_singleton k), hunion, probReal_univ]
  have hmul : (n : ℝ) * (iidStdGaussian n).real {x | extremeIndex x = j} = 1 := by
    calc (n : ℝ) * (iidStdGaussian n).real {x | extremeIndex x = j}
        = ∑ _k : Fin n, (iidStdGaussian n).real {x | extremeIndex x = j} := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ k : Fin n, (iidStdGaussian n).real {x | extremeIndex x = k} :=
          Finset.sum_congr rfl fun k _ ↦ heq k
      _ = 1 := hsum
  exact eq_inv_of_mul_eq_one_right (by linarith)

/-- **Uniform argmax equidistribution**: for `n` i.i.d. standard Gaussian random variables, each
coordinate index `j : Fin n` is selected as `extremeIndex` with probability `1 / n`. -/
theorem measureReal_extremeIndex_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} [NeZero n] {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (j : Fin n) :
    P.real {ω | extremeIndex (fun i ↦ X i ω) = j} = (n : ℝ)⁻¹ := by
  have hpi := hindep.hasLaw_pi hlaw; rw [← iidStdGaussian_def n] at hpi
  rw [← measureReal_extremeIndex_iidStdGaussian j]
  exact hpi.measureReal_eq (measurable_extremeIndex (measurableSet_singleton j))

end ExtremeIndex

/-! ### 2. Canonical Gaussian Extremal Moments and Bridges -/

section ExtremalMoments

/-- Canonical extremal mean `μ_n = 𝔼[X_{ξ*}]` for `n` i.i.d. standard Gaussians (`0` if `n = 0`). -/
def gaussianExtremeMean : ℕ → ℝ
  | 0 => 0
  | n + 1 => ∫ x, x (extremeIndex x) ∂iidStdGaussian (n + 1)

/-- Definitional formula for `PaperLib.ProbabilityTheory.gaussianExtremeMean`. -/
theorem gaussianExtremeMean_def (n : ℕ) :
    gaussianExtremeMean n = match n with
      | 0 => 0
      | k + 1 => ∫ x, x (extremeIndex x) ∂iidStdGaussian (k + 1) := by
  rfl

/-- At `n = 0`, `PaperLib.ProbabilityTheory.gaussianExtremeMean` vanishes. -/
@[simp, grind =] theorem gaussianExtremeMean_zero : gaussianExtremeMean 0 = 0 := by rfl

/-- Integral formula for `PaperLib.ProbabilityTheory.gaussianExtremeMean n` when `NeZero n`. -/
theorem gaussianExtremeMean_eq (n : ℕ) [NeZero n] :
    gaussianExtremeMean n = ∫ x, x (extremeIndex x) ∂iidStdGaussian n := by
  cases n with | zero => exact absurd rfl (NeZero.ne 0) | succ _ => rfl

/-- Supremum formula for `PaperLib.ProbabilityTheory.gaussianExtremeMean n` when `NeZero n`. -/
theorem gaussianExtremeMean_eq_integral_sup' (n : ℕ) [NeZero n] :
    gaussianExtremeMean n = ∫ x, Finset.univ.sup' Finset.univ_nonempty x ∂iidStdGaussian n := by
  rw [gaussianExtremeMean_eq]
  exact integral_congr_ae (ae_of_all _ fun x ↦ apply_extremeIndex_eq_sup' x)

/-- Canonical extremal second moment `s_n = 𝔼[X_{ξ*}^2]` for `n` i.i.d. standard Gaussians
(`0` if `n = 0`). -/
def gaussianExtremeSqMoment : ℕ → ℝ
  | 0 => 0
  | n + 1 => ∫ x, (x (extremeIndex x)) ^ 2 ∂iidStdGaussian (n + 1)

/-- Definitional formula for `PaperLib.ProbabilityTheory.gaussianExtremeSqMoment`. -/
theorem gaussianExtremeSqMoment_def (n : ℕ) :
    gaussianExtremeSqMoment n = match n with
      | 0 => 0
      | k + 1 => ∫ x, (x (extremeIndex x)) ^ 2 ∂iidStdGaussian (k + 1) := by
  rfl

/-- At `n = 0`, `PaperLib.ProbabilityTheory.gaussianExtremeSqMoment` vanishes. -/
@[simp, grind =] theorem gaussianExtremeSqMoment_zero : gaussianExtremeSqMoment 0 = 0 := by rfl

/-- Integral formula for `PaperLib.ProbabilityTheory.gaussianExtremeSqMoment n` when `NeZero n`. -/
theorem gaussianExtremeSqMoment_eq (n : ℕ) [NeZero n] :
    gaussianExtremeSqMoment n = ∫ x, (x (extremeIndex x)) ^ 2 ∂iidStdGaussian n := by
  cases n with | zero => exact absurd rfl (NeZero.ne 0) | succ _ => rfl

/-- Canonical non-extremal second moment `w_n = (n - 1)⁻¹ 𝔼[∑_{j ≠ ξ*} X_j^2]` for `n` i.i.d.
standard Gaussians (`0` if `n ≤ 1`). -/
def gaussianNonExtremeSqMoment : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | n + 2 => ((n + 1 : ℝ))⁻¹ *
      ∫ x, (∑ j ∈ Finset.univ.erase (extremeIndex x), x j ^ 2) ∂iidStdGaussian (n + 2)

/-- Definitional formula for `PaperLib.ProbabilityTheory.gaussianNonExtremeSqMoment`. -/
theorem gaussianNonExtremeSqMoment_def (n : ℕ) :
    gaussianNonExtremeSqMoment n = match n with
      | 0 => 0
      | 1 => 0
      | k + 2 => ((k + 1 : ℝ))⁻¹ *
          ∫ x, (∑ j ∈ Finset.univ.erase (extremeIndex x), x j ^ 2) ∂iidStdGaussian (k + 2) := by
  rfl

/-- At `n = 0`, `PaperLib.ProbabilityTheory.gaussianNonExtremeSqMoment` vanishes. -/
@[simp, grind =] theorem gaussianNonExtremeSqMoment_zero : gaussianNonExtremeSqMoment 0 = 0 := by
  rfl

/-- At `n = 1`, `PaperLib.ProbabilityTheory.gaussianNonExtremeSqMoment` vanishes. -/
@[simp, grind =] theorem gaussianNonExtremeSqMoment_one : gaussianNonExtremeSqMoment 1 = 0 := by
  rfl

/-- Integral formula for `PaperLib.ProbabilityTheory.gaussianNonExtremeSqMoment n` when `2 ≤ n`. -/
theorem gaussianNonExtremeSqMoment_eq_integral {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    gaussianNonExtremeSqMoment n = ((n : ℝ) - 1)⁻¹ *
      ∫ x, (∑ j ∈ Finset.univ.erase (extremeIndex x), x j ^ 2) ∂iidStdGaussian n := by
  rcases n with _ | _ | k
  · omega
  · omega
  · simp only [gaussianNonExtremeSqMoment_def, Nat.cast_add]; ring_nf

/-- Canonical extremal cross-moment `v_n = (n - 1)⁻¹ 𝔼[∑_{j ≠ ξ*} X_{ξ*} X_j]` for `n` i.i.d.
standard Gaussians (`0` if `n ≤ 1`). -/
def gaussianExtremeCrossMoment : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | n + 2 => ((n + 1 : ℝ))⁻¹ *
      ∫ x, (∑ j ∈ Finset.univ.erase (extremeIndex x), x (extremeIndex x) * x j)
        ∂iidStdGaussian (n + 2)

/-- Definitional formula for `PaperLib.ProbabilityTheory.gaussianExtremeCrossMoment`. -/
theorem gaussianExtremeCrossMoment_def (n : ℕ) :
    gaussianExtremeCrossMoment n = match n with
      | 0 => 0
      | 1 => 0
      | k + 2 => ((k + 1 : ℝ))⁻¹ *
          ∫ x, (∑ j ∈ Finset.univ.erase (extremeIndex x), x (extremeIndex x) * x j)
            ∂iidStdGaussian (k + 2) := by
  rfl

/-- At `n = 0`, `PaperLib.ProbabilityTheory.gaussianExtremeCrossMoment` vanishes. -/
@[simp, grind =] theorem gaussianExtremeCrossMoment_zero : gaussianExtremeCrossMoment 0 = 0 := by
  rfl

/-- At `n = 1`, `PaperLib.ProbabilityTheory.gaussianExtremeCrossMoment` vanishes. -/
@[simp, grind =] theorem gaussianExtremeCrossMoment_one : gaussianExtremeCrossMoment 1 = 0 := by
  rfl

/-- Integral formula for `PaperLib.ProbabilityTheory.gaussianExtremeCrossMoment n` when `2 ≤ n`. -/
theorem gaussianExtremeCrossMoment_eq_integral {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    gaussianExtremeCrossMoment n = ((n : ℝ) - 1)⁻¹ *
      ∫ x, (∑ j ∈ Finset.univ.erase (extremeIndex x), x (extremeIndex x) * x j)
        ∂iidStdGaussian n := by
  rcases n with _ | _ | k
  · omega
  · omega
  · simp only [gaussianExtremeCrossMoment_def, Nat.cast_add]; ring_nf

/-- Each coordinate evaluation belongs to `L^p` for every finite `p` under
`PaperLib.ProbabilityTheory.iidStdGaussian n`. -/
theorem memLp_eval_iidStdGaussian (n : ℕ) (i : Fin n) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun x : Fin n → ℝ ↦ x i) p (iidStdGaussian n) :=
  (hasLaw_eval_iidStdGaussian n i).memLp (memLp_id_gaussianReal' p hp)

/-- The coordinatewise maximum is integrable under `PaperLib.ProbabilityTheory.iidStdGaussian n`. -/
theorem integrable_sup'_iidStdGaussian (n : ℕ) [NeZero n] :
    Integrable (fun x : Fin n → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty x)
      (iidStdGaussian n) := by
  refine Integrable.mono'
    (integrable_finsetSum Finset.univ fun i _ ↦
      ((memLp_eval_iidStdGaussian n i 1 ENNReal.one_ne_top).integrable le_rfl).norm)
    (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
      continuous_apply i).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  rw [Real.norm_eq_abs, hi₀]
  exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (x i)) (Finset.mem_univ i₀)

/-- The coordinatewise maximum belongs to `L^2` under
`PaperLib.ProbabilityTheory.iidStdGaussian n`. -/
theorem memLp_two_sup'_iidStdGaussian (n : ℕ) [NeZero n] :
    MemLp (fun x : Fin n → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty x) 2 (iidStdGaussian n) := by
  have hsum : ∀ s : Finset (Fin n),
      MemLp (fun x : Fin n → ℝ ↦ ∑ i ∈ s, |x i|) 2 (iidStdGaussian n) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
        have hadd := ((memLp_eval_iidStdGaussian n i 2 ENNReal.ofNat_ne_top).abs).add ih
        convert hadd using 1; ext x; simp [Finset.sum_insert hi]
  refine (hsum Finset.univ).mono
    (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
      continuous_apply i).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  rw [Real.norm_eq_abs, hi₀, Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i))]
  exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (x i)) (Finset.mem_univ i₀)

/-- The extremal coordinate is integrable under `PaperLib.ProbabilityTheory.iidStdGaussian n`. -/
theorem integrable_apply_extremeIndex_iidStdGaussian (n : ℕ) [NeZero n] :
    Integrable (fun x : Fin n → ℝ ↦ x (extremeIndex x)) (iidStdGaussian n) := by
  simpa only [apply_extremeIndex_eq_sup'] using integrable_sup'_iidStdGaussian n

/-- The squared extremal coordinate is integrable under
`PaperLib.ProbabilityTheory.iidStdGaussian n`. -/
theorem integrable_sq_apply_extremeIndex_iidStdGaussian (n : ℕ) [NeZero n] :
    Integrable (fun x : Fin n → ℝ ↦ (x (extremeIndex x)) ^ 2) (iidStdGaussian n) := by
  have h := (memLp_two_sup'_iidStdGaussian n).integrable_sq
  simpa only [apply_extremeIndex_eq_sup'] using h

private lemma integrable_apply_extremeIndex_mul_iidStdGaussian (n : ℕ) [NeZero n] (j : Fin n) :
    Integrable (fun x : Fin n → ℝ ↦ x (extremeIndex x) * x j) (iidStdGaussian n) := by
  have h1 : MemLp (fun x : Fin n → ℝ ↦ x (extremeIndex x)) 2 (iidStdGaussian n) := by
    simpa only [apply_extremeIndex_eq_sup'] using memLp_two_sup'_iidStdGaussian n
  exact h1.integrable_mul (memLp_eval_iidStdGaussian n j 2 ENNReal.ofNat_ne_top)

private lemma measurable_apply_extremeIndex {n : ℕ} [NeZero n] :
    Measurable (fun x : Fin n → ℝ ↦ x (extremeIndex x)) := by
  have heq : (fun x : Fin n → ℝ ↦ x (extremeIndex x)) =
      fun x ↦ Finset.univ.sup' Finset.univ_nonempty x := by
    ext x; exact apply_extremeIndex_eq_sup' x
  rw [heq]
  exact (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ continuous_apply i).measurable

/-- Bridge for the extremal mean: for any `n` i.i.d. standard Gaussian variables `X`,
`𝔼[X_{ξ*}] = gaussianExtremeMean n`. -/
theorem integral_apply_extremeIndex_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} [NeZero n] {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) :
    ∫ ω, X (extremeIndex fun i ↦ X i ω) ω ∂P = gaussianExtremeMean n := by
  have hpi := hindep.hasLaw_pi hlaw; rw [← iidStdGaussian_def n] at hpi; rw [gaussianExtremeMean_eq]
  exact hpi.integral_comp (f := fun x : Fin n → ℝ ↦ x (extremeIndex x))
    measurable_apply_extremeIndex.aestronglyMeasurable

/-- Bridge for the extremal second moment: for any `n` i.i.d. standard Gaussian variables `X`,
`𝔼[X_{ξ*}^2] = gaussianExtremeSqMoment n`. -/
theorem integral_sq_apply_extremeIndex_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} [NeZero n] {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) :
    ∫ ω, (X (extremeIndex fun i ↦ X i ω) ω) ^ 2 ∂P = gaussianExtremeSqMoment n := by
  have hpi := hindep.hasLaw_pi hlaw; rw [← iidStdGaussian_def n] at hpi
  rw [gaussianExtremeSqMoment_eq]
  exact hpi.integral_comp (f := fun x : Fin n → ℝ ↦ (x (extremeIndex x)) ^ 2)
    (measurable_apply_extremeIndex.pow_const 2).aestronglyMeasurable

/-- Signed non-extremal first-moment sum identity:
`𝔼[∑_{j ≠ ξ*} X_j] = -gaussianExtremeMean n`. -/
theorem integral_sum_erase_extremeIndex_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} [NeZero n] {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) :
    ∫ ω, (∑ j ∈ Finset.univ.erase (extremeIndex fun i ↦ X i ω), X j ω) ∂P =
      -gaussianExtremeMean n := by
  have hsum_eq (ω : Ω) :
      ∑ j ∈ Finset.univ.erase (extremeIndex fun i ↦ X i ω), X j ω =
        (∑ j : Fin n, X j ω) - X (extremeIndex fun i ↦ X i ω) ω := by
    linarith [Finset.add_sum_erase Finset.univ (fun j ↦ X j ω)
      (Finset.mem_univ (extremeIndex fun i ↦ X i ω))]
  have hint_id : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  have hint_sum : Integrable (fun ω ↦ ∑ j : Fin n, X j ω) P :=
    integrable_finsetSum Finset.univ fun j _ ↦ (hlaw j).integrable hint_id
  have hint_max : Integrable (fun ω ↦ X (extremeIndex fun i ↦ X i ω) ω) P := by
    have hpi := hindep.hasLaw_pi hlaw; rw [← iidStdGaussian_def n] at hpi
    exact hpi.integrable_comp (integrable_apply_extremeIndex_iidStdGaussian n)
  simp_rw [hsum_eq]
  rw [integral_sub hint_sum hint_max,
    integral_finsetSum Finset.univ fun j _ ↦ (hlaw j).integrable hint_id,
    integral_apply_extremeIndex_eq hindep hlaw]
  have hzero (j : Fin n) : ∫ ω, X j ω ∂P = 0 := by
    rw [(hlaw j).integral_eq, integral_id_gaussianReal]
  simp_rw [hzero]; norm_num

/-- Normalized non-extremal first-moment sum identity for `2 ≤ n`:
`(n - 1)⁻¹ 𝔼[∑_{j ≠ ξ*} X_j] = -gaussianExtremeMean n / (n - 1)`. -/
theorem inv_sub_one_mul_integral_sum_erase_extremeIndex_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} [NeZero n] (_hn : 2 ≤ n) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) :
    ((n : ℝ) - 1)⁻¹ *
        ∫ ω, (∑ j ∈ Finset.univ.erase (extremeIndex fun i ↦ X i ω), X j ω) ∂P =
      -gaussianExtremeMean n / ((n : ℝ) - 1) := by
  rw [integral_sum_erase_extremeIndex_eq hindep hlaw, div_eq_inv_mul, mul_comm]

/-- Measurability of `{x : Fin n → ℝ | j ≠ extremeIndex x}`. -/
theorem measurableSet_ne_extremeIndex {n : ℕ} [NeZero n] (j : Fin n) :
    MeasurableSet {x : Fin n → ℝ | j ≠ extremeIndex x} := by
  have h : {x : Fin n → ℝ | j ≠ extremeIndex x} = (extremeIndex ⁻¹' {j})ᶜ := by
    ext x; simp [ne_comm]
  rw [h]; exact (measurable_extremeIndex (measurableSet_singleton j)).compl

private lemma setIntegral_ne_extremeIndex_const_of_perm {n : ℕ} [NeZero n]
    (g : Fin n → (Fin n → ℝ) → ℝ) (hg_meas : ∀ j, Measurable (g j))
    (hg_perm : ∀ (j k : Fin n) (x : Fin n → ℝ), Pairwise (fun a b ↦ x a ≠ x b) →
      g j (fun i ↦ x (Equiv.swap j k i)) = g k x) (j k : Fin n) :
    ∫ x in {x : Fin n → ℝ | j ≠ extremeIndex x}, g j x ∂iidStdGaussian n =
      ∫ x in {x : Fin n → ℝ | k ≠ extremeIndex x}, g k x ∂iidStdGaussian n := by
  let σ : Equiv.Perm (Fin n) := Equiv.swap j k
  have hmp := (measurePreserving_piCongrLeft_iidStdGaussian σ).symm
  have hset : (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ).symm ⁻¹'
      {x | j ≠ extremeIndex x} =ᵐ[iidStdGaussian n] {x | k ≠ extremeIndex x} := by
    filter_upwards [ae_pairwise_ne_iidStdGaussian n] with x hpair
    simp only [mem_preimage, mem_ofPred_eq, piCongrLeft_symm_eq]
    rw [extremeIndex_comp_perm_of_pairwise hpair σ]
    simp only [σ, ne_eq, Equiv.symm_swap]
    rw [eq_comm, Equiv.swap_apply_eq_iff, eq_comm]
    simp
  calc ∫ x in {x : Fin n → ℝ | j ≠ extremeIndex x}, g j x ∂iidStdGaussian n
      = ∫ x in {x : Fin n → ℝ | j ≠ extremeIndex x}, g j x
          ∂((iidStdGaussian n).map
            (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ).symm) := by rw [hmp.map_eq]
    _ = ∫ x in (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ).symm ⁻¹'
            {x | j ≠ extremeIndex x},
          g j ((MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ).symm x)
            ∂iidStdGaussian n :=
        setIntegral_map (measurableSet_ne_extremeIndex j) (hg_meas j).aestronglyMeasurable
          hmp.measurable.aemeasurable
    _ = ∫ x in {x : Fin n → ℝ | k ≠ extremeIndex x}, g k x ∂iidStdGaussian n := by
        rw [setIntegral_congr_set hset]
        refine setIntegral_congr_ae (measurableSet_ne_extremeIndex k) ?_
        filter_upwards [ae_pairwise_ne_iidStdGaussian n] with x hpair _
        rw [piCongrLeft_symm_eq]; exact hg_perm j k x hpair

private lemma cond_integral_ne_extremeIndex_of_symm {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (g : Fin n → (Fin n → ℝ) → ℝ) (hg_meas : ∀ j, Measurable (g j))
    (hg_int : ∀ j, Integrable (g j) (iidStdGaussian n))
    (hg_perm : ∀ (j k : Fin n) (x : Fin n → ℝ), Pairwise (fun a b ↦ x a ≠ x b) →
      g j (fun i ↦ x (Equiv.swap j k i)) = g k x)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (j₀ : Fin n) :
    ∫ ω, g j₀ (fun i ↦ X i ω) ∂(P[| {ω | j₀ ≠ extremeIndex fun i ↦ X i ω}]) =
      ((n : ℝ) - 1)⁻¹ *
        ∫ x, (∑ j ∈ Finset.univ.erase (extremeIndex x), g j x) ∂iidStdGaussian n := by
  have hprob : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hpi := hindep.hasLaw_pi hlaw; rw [← iidStdGaussian_def n] at hpi
  have hbr := (hpi.cond (measurableSet_ne_extremeIndex j₀)).integral_comp (f := g j₀)
    (hg_meas j₀).aestronglyMeasurable
  have hbr' :
      ∫ ω, g j₀ (fun i ↦ X i ω) ∂(P[| {ω | j₀ ≠ extremeIndex fun i ↦ X i ω}]) =
        ∫ x, g j₀ x ∂((iidStdGaussian n)[| {x | j₀ ≠ extremeIndex x}]) := by
    simpa [Function.comp_def] using hbr
  rw [hbr']
  have htoNN := (iidStdGaussian n).toNNReal_smul_integral_cond_eq_setIntegral
    {x : Fin n → ℝ | j₀ ≠ extremeIndex x} (g j₀) (measure_ne_top _ _)
  have hprob_ne : (iidStdGaussian n).real {x | j₀ ≠ extremeIndex x} = ((n : ℝ) - 1) / n := by
    have hcomp : {x : Fin n → ℝ | j₀ ≠ extremeIndex x} = (extremeIndex ⁻¹' {j₀})ᶜ := by
      ext x; simp [ne_comm]
    have hpre : extremeIndex ⁻¹' ({j₀} : Set (Fin n)) = {x : Fin n → ℝ | extremeIndex x = j₀} := rfl
    rw [hcomp, measureReal_compl (measurable_extremeIndex (measurableSet_singleton j₀)),
      probReal_univ, hpre, measureReal_extremeIndex_iidStdGaussian j₀]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    field_simp
  have hsmul_real :
      ((iidStdGaussian n).real {x | j₀ ≠ extremeIndex x}) *
          ∫ x, g j₀ x ∂((iidStdGaussian n)[| {x | j₀ ≠ extremeIndex x}]) =
        ∫ x in {x | j₀ ≠ extremeIndex x}, g j₀ x ∂iidStdGaussian n := by
    have hcoe : ((iidStdGaussian n).real {x | j₀ ≠ extremeIndex x}) =
        (((iidStdGaussian n) {x | j₀ ≠ extremeIndex x}).toNNReal : ℝ) := rfl
    simpa [hcoe, NNReal.smul_def, smul_eq_mul] using htoNN
  have hsum_int :
      (n : ℝ) * ∫ x in {x | j₀ ≠ extremeIndex x}, g j₀ x ∂iidStdGaussian n =
        ∫ x, (∑ j ∈ Finset.univ.erase (extremeIndex x), g j x) ∂iidStdGaussian n := by
    calc (n : ℝ) * ∫ x in {x | j₀ ≠ extremeIndex x}, g j₀ x ∂iidStdGaussian n
        = ∑ _j : Fin n, ∫ x in {x | j₀ ≠ extremeIndex x}, g j₀ x ∂iidStdGaussian n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ j : Fin n, ∫ x in {x | j ≠ extremeIndex x}, g j x ∂iidStdGaussian n :=
          Finset.sum_congr rfl fun j _ ↦
            setIntegral_ne_extremeIndex_const_of_perm g hg_meas hg_perm j₀ j
      _ = ∑ j : Fin n,
            ∫ x, ({x : Fin n → ℝ | j ≠ extremeIndex x}.indicator (g j)) x ∂iidStdGaussian n :=
          Finset.sum_congr rfl fun j _ ↦ (integral_indicator (measurableSet_ne_extremeIndex j)).symm
      _ = ∫ x, (∑ j : Fin n, {x : Fin n → ℝ | j ≠ extremeIndex x}.indicator (g j) x)
            ∂iidStdGaussian n :=
          (integral_finsetSum Finset.univ fun j _ ↦
            (hg_int j).indicator (measurableSet_ne_extremeIndex j)).symm
      _ = ∫ x, (∑ j ∈ Finset.univ.erase (extremeIndex x), g j x) ∂iidStdGaussian n := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          simp only [Set.indicator_apply, mem_ofPred_eq]
          rw [← Finset.sum_filter]
          exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hn1 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
  have hmul_eq : ((n : ℝ) - 1) *
      ∫ x, g j₀ x ∂((iidStdGaussian n)[| {x | j₀ ≠ extremeIndex x}]) =
      ∫ x, (∑ j ∈ Finset.univ.erase (extremeIndex x), g j x) ∂iidStdGaussian n := by
    rw [← hsum_int, ← hsmul_real, hprob_ne]; field_simp
  exact (eq_inv_mul_iff_mul_eq₀ hn1).mpr hmul_eq

/-- Conditional expectation of a non-extremal coordinate `X_j` given `{j ≠ ξ*}` for `2 ≤ n`. -/
theorem cond_integral_ne_extremeIndex {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (j : Fin n) :
    ∫ ω, X j ω ∂(P[| {ω | j ≠ extremeIndex fun i ↦ X i ω}]) =
      -gaussianExtremeMean n / ((n : ℝ) - 1) := by
  have h := cond_integral_ne_extremeIndex_of_symm hn (fun k x ↦ x k) (fun k ↦ measurable_pi_apply k)
    (fun k ↦ (memLp_eval_iidStdGaussian n k 1 ENNReal.one_ne_top).integrable le_rfl)
    (fun j k x _ ↦ by simp) hindep hlaw j
  rw [h, integral_sum_erase_extremeIndex_eq (iIndepFun_eval_iidStdGaussian n)
    (hasLaw_eval_iidStdGaussian n), div_eq_inv_mul, mul_comm]

/-- Conditional second moment bridge: for `2 ≤ n` and any `j : Fin n`,
`𝔼[X_j^2 | j ≠ ξ*] = gaussianNonExtremeSqMoment n`. -/
theorem cond_integral_sq_ne_extremeIndex {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (j : Fin n) :
    ∫ ω, (X j ω) ^ 2 ∂(P[| {ω | j ≠ extremeIndex fun i ↦ X i ω}]) =
      gaussianNonExtremeSqMoment n := by
  have h := cond_integral_ne_extremeIndex_of_symm hn (fun k x ↦ x k ^ 2)
    (fun k ↦ (measurable_pi_apply k).pow_const 2)
    (fun k ↦ (memLp_eval_iidStdGaussian n k 2 ENNReal.ofNat_ne_top).integrable_sq)
    (fun j k x _ ↦ by simp) hindep hlaw j
  simpa only [gaussianNonExtremeSqMoment_eq_integral hn] using h

/-- Conditional cross-moment bridge: for `2 ≤ n` and any `j : Fin n`,
`𝔼[X_{ξ*} X_j | j ≠ ξ*] = gaussianExtremeCrossMoment n`. -/
theorem cond_integral_extreme_mul_ne_extremeIndex {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (j : Fin n) :
    ∫ ω, X (extremeIndex fun i ↦ X i ω) ω * X j ω
        ∂(P[| {ω | j ≠ extremeIndex fun i ↦ X i ω}]) =
      gaussianExtremeCrossMoment n := by
  have h := cond_integral_ne_extremeIndex_of_symm hn (fun k x ↦ x (extremeIndex x) * x k)
    (fun k ↦ measurable_apply_extremeIndex.mul (measurable_pi_apply k))
    (fun k ↦ integrable_apply_extremeIndex_mul_iidStdGaussian n k)
    (fun j k x hpair ↦ by rw [extremeIndex_comp_perm_of_pairwise hpair (Equiv.swap j k)]; simp)
    hindep hlaw j
  simpa only [gaussianExtremeCrossMoment_eq_integral hn] using h

end ExtremalMoments

/-! ### 3. Exact Identities and Small-`n` Evaluations -/

section ExactIdentities

private lemma integrable_mul_gaussianPDFReal :
    Integrable (fun x : ℝ ↦ x * gaussianPDFReal 0 1 x) := by
  have h := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    one_ne_zero (μ := 0) (g := fun x : ℝ ↦ x)).mp
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl)
  simpa [smul_eq_mul, mul_comm] using h

private lemma integrable_sq_mul_gaussianPDFReal :
    Integrable (fun x : ℝ ↦ x ^ 2 * gaussianPDFReal 0 1 x) := by
  have h := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    one_ne_zero (μ := 0) (g := fun x : ℝ ↦ x ^ 2)).mp
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq)
  simpa [smul_eq_mul, mul_comm] using h

private lemma integral_Iic_mul_gaussianPDFReal (m : ℝ) :
    ∫ x in Iic m, x * gaussianPDFReal 0 1 x = -gaussianPDFReal 0 1 m := by
  let f : ℝ → ℝ := fun x ↦ -gaussianPDFReal 0 1 x
  have hderiv : ∀ x ∈ Iic m, HasDerivAt f (x * gaussianPDFReal 0 1 x) x := fun x _ ↦ by
    have hd := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x
    simp only [sub_zero, NNReal.coe_one, div_one] at hd
    exact hd.neg.congr_deriv (by ring)
  have hf_int : IntegrableOn f (Iic m) := by
    simpa [f] using (integrable_gaussianPDFReal 0 1).fun_neg.integrableOn
  have hf'_int : IntegrableOn (fun x : ℝ ↦ x * gaussianPDFReal 0 1 x) (Iic m) :=
    integrable_mul_gaussianPDFReal.integrableOn
  simpa [f] using integral_Iic_of_hasDerivAt_of_tendsto' hderiv hf'_int
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Iic hderiv hf'_int hf_int)

private lemma integral_Ioi_sq_mul_gaussianPDFReal (m : ℝ) :
    ∫ x in Ioi m, x ^ 2 * gaussianPDFReal 0 1 x =
      m * gaussianPDFReal 0 1 m + (1 - cdf (gaussianReal 0 1) m) := by
  let g : ℝ → ℝ := fun x ↦ -x * gaussianPDFReal 0 1 x
  have hderiv : ∀ x ∈ Ici m, HasDerivAt g ((x ^ 2 - 1) * gaussianPDFReal 0 1 x) x := fun x _ ↦ by
    have hd := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x
    refine ((hasDerivAt_id x).neg.mul hd).congr_deriv ?_; simp; ring
  have hg_int : IntegrableOn g (Ioi m) := by
    simpa [g] using integrable_mul_gaussianPDFReal.fun_neg.integrableOn
  have hsq_int : IntegrableOn (fun x : ℝ ↦ x ^ 2 * gaussianPDFReal 0 1 x) (Ioi m) :=
    integrable_sq_mul_gaussianPDFReal.integrableOn
  have hpdf_int : IntegrableOn (gaussianPDFReal 0 1) (Ioi m) :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hg'_int : IntegrableOn (fun x : ℝ ↦ (x ^ 2 - 1) * gaussianPDFReal 0 1 x) (Ioi m) := by
    simpa [sub_mul] using hsq_int.fun_sub hpdf_int
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hg'_int
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun x hx ↦ hderiv x hx.le) hg'_int hg_int)
  have hcdf : ∫ x in Ioi m, gaussianPDFReal 0 1 x = 1 - cdf (gaussianReal 0 1) m := by
    rw [TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero m,
      zero_sub, NNReal.coe_one, Real.sqrt_one, div_one,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  have hsub : ∫ x in Ioi m, (x ^ 2 - 1) * gaussianPDFReal 0 1 x =
      (∫ x in Ioi m, x ^ 2 * gaussianPDFReal 0 1 x) - ∫ x in Ioi m, gaussianPDFReal 0 1 x := by
    simpa [sub_mul] using integral_sub hsq_int hpdf_int
  rw [hsub, hcdf] at hftc; dsimp only [g] at hftc; linarith

private lemma sup'_insertNth_zero {m : ℕ} [NeZero m] (x₀ : ℝ) (y : Fin m → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (Fin.insertNth 0 x₀ y) =
      max x₀ (Finset.univ.sup' Finset.univ_nonempty y) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    cases i using Fin.cases with
    | zero => simp
    | succ k =>
        have hk : Fin.insertNth (α := fun _ : Fin (m + 1) ↦ ℝ) 0 x₀ y k.succ = y k := by
          simp
        rw [hk]
        exact (Finset.le_sup' y (Finset.mem_univ k)).trans (le_max_right _ _)
  · refine max_le ?_ (Finset.sup'_le _ _ fun k _ ↦ ?_)
    · have h0 : Fin.insertNth (α := fun _ : Fin (m + 1) ↦ ℝ) 0 x₀ y 0 = x₀ :=
        Fin.insertNth_apply_same (α := fun _ : Fin (m + 1) ↦ ℝ) 0 x₀ y
      rw [← h0]; exact Finset.le_sup' (Fin.insertNth 0 x₀ y) (Finset.mem_univ 0)
    · have hk : Fin.insertNth (α := fun _ : Fin (m + 1) ↦ ℝ) 0 x₀ y k.succ = y k := by
        simp
      rw [← hk]; exact Finset.le_sup' (Fin.insertNth 0 x₀ y) (Finset.mem_univ k.succ)

private lemma integral_max_mul_id_gaussianReal (r : ℝ) :
    ∫ x₀ : ℝ, max x₀ r * x₀ ∂gaussianReal 0 1 = 1 - cdf (gaussianReal 0 1) r := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hsplit (x₀ : ℝ) :
      max x₀ r * x₀ = (Ioi r).indicator (fun z ↦ z ^ 2) x₀ +
        (Iic r).indicator (fun z ↦ r * z) x₀ := by
    by_cases h : r < x₀
    · simp [max_eq_left h.le, h, not_le.mpr h, sq]
    · simp [h, not_lt.mp h]
  have h1 : Integrable ((Ioi r).indicator fun z : ℝ ↦ z ^ 2) γ :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq).indicator measurableSet_Ioi
  have h2 : Integrable ((Iic r).indicator fun z : ℝ ↦ r * z) γ :=
    (((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).const_mul r).indicator
      measurableSet_Iic
  simp_rw [hsplit]
  rw [integral_add h1 h2, integral_indicator measurableSet_Ioi,
    integral_indicator measurableSet_Iic, MeasureTheory.integral_const_mul,
    ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iic,
    integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hi1 : (∫ x₀, gaussianPDFReal 0 1 x₀ • (Ioi r).indicator (fun z : ℝ ↦ z ^ 2) x₀) =
      ∫ x₀ in Ioi r, x₀ ^ 2 * gaussianPDFReal 0 1 x₀ := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun x₀ ↦ ?_)
    by_cases hx : x₀ ∈ Ioi r <;> simp [hx, smul_eq_mul, mul_comm]
  have hi2 : (∫ x₀, gaussianPDFReal 0 1 x₀ • (Iic r).indicator (fun z : ℝ ↦ z) x₀) =
      ∫ x₀ in Iic r, x₀ * gaussianPDFReal 0 1 x₀ := by
    rw [← integral_indicator measurableSet_Iic]
    refine integral_congr_ae (ae_of_all _ fun x₀ ↦ ?_)
    by_cases hx : x₀ ∈ Iic r <;> simp [hx, smul_eq_mul, mul_comm]
  rw [hi1, hi2, integral_Ioi_sq_mul_gaussianPDFReal, integral_Iic_mul_gaussianPDFReal]; ring

private lemma integral_apply_extremeIndex_mul_zero_iidStdGaussian (m : ℕ) [NeZero m] :
    ∫ x : Fin (m + 1) → ℝ, x (extremeIndex x) * x 0 ∂iidStdGaussian (m + 1) =
      ((m + 1 : ℕ) : ℝ)⁻¹ := by
  let γ : Measure ℝ := gaussianReal 0 1
  let μm : Measure (Fin m → ℝ) := iidStdGaussian m
  let e : ℝ × (Fin m → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
  have hmp : MeasurePreserving e (γ.prod μm) (iidStdGaussian (m + 1)) := by
    simpa [e, γ, μm, iidStdGaussian_def] using
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ γ) 0).symm
  have he_eq (p : ℝ × (Fin m → ℝ)) : e p = Fin.insertNth 0 p.1 p.2 := rfl
  let M : (Fin m → ℝ) → ℝ := fun y ↦ Finset.univ.sup' Finset.univ_nonempty y
  have hM_meas : Measurable M :=
    (Continuous.finset_sup'_apply Finset.univ_nonempty fun k _ ↦ continuous_apply k).measurable
  have h_prod_int : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ max p.1 (M p.2) * p.1) (γ.prod μm) := by
    have hp1 : MemLp (fun p : ℝ × (Fin m → ℝ) ↦ p.1) 2 (γ.prod μm) :=
      (memLp_id_gaussianReal 2).comp_fst μm
    have hpM : MemLp (fun p : ℝ × (Fin m → ℝ) ↦ M p.2) 2 (γ.prod μm) :=
      (memLp_two_sup'_iidStdGaussian m).comp_snd γ
    have hmax : MemLp (fun p : ℝ × (Fin m → ℝ) ↦ max p.1 (M p.2)) 2 (γ.prod μm) := by
      refine (hp1.abs.add hpM.abs).mono
        ((measurable_fst.max (hM_meas.comp measurable_snd)).aestronglyMeasurable)
        (ae_of_all _ fun p ↦ ?_)
      change |max p.1 (M p.2)| ≤ |(|p.1| + |M p.2|)|
      have hnn : 0 ≤ |p.1| + |M p.2| := add_nonneg (abs_nonneg _) (abs_nonneg _)
      rw [abs_of_nonneg hnn]
      rcases max_choice p.1 (M p.2) with h | h <;> rw [h]
      · exact le_add_of_nonneg_right (abs_nonneg _)
      · exact le_add_of_nonneg_left (abs_nonneg _)
    exact hmax.integrable_mul hp1
  have h_pull :
      ∫ x : Fin (m + 1) → ℝ, x (extremeIndex x) * x 0 ∂iidStdGaussian (m + 1) =
        ∫ p : ℝ × (Fin m → ℝ), max p.1 (M p.2) * p.1 ∂(γ.prod μm) := by
    rw [← hmp.map_eq]
    rw [integral_map (f := fun x : Fin (m + 1) → ℝ ↦ x (extremeIndex x) * x 0)
      hmp.measurable.aemeasurable
      ((measurable_apply_extremeIndex.mul (measurable_pi_apply 0)).aestronglyMeasurable)]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    rw [he_eq, apply_extremeIndex_eq_sup' (Fin.insertNth 0 p.1 p.2), sup'_insertNth_zero,
      Fin.insertNth_apply_same (α := fun _ : Fin (m + 1) ↦ ℝ)]
  let S : Set (ℝ × (Fin m → ℝ)) := {p | M p.2 < p.1}
  have hS_meas : MeasurableSet S := measurableSet_lt (hM_meas.comp measurable_snd) measurable_fst
  have h_cond_id :
      (∫ y : Fin m → ℝ, (1 - cdf γ (M y)) ∂μm) =
        ∫ y : Fin m → ℝ, (∫ x₀ : ℝ, S.indicator (fun _ ↦ (1 : ℝ)) (x₀, y) ∂γ) ∂μm := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
    rw [← gaussianQ_eq_one_sub_cdf, gaussianQ_eq_measureReal_Ioi,
      ← mul_one (γ.real (Ioi (M y))), ← smul_eq_mul, ← setIntegral_const,
      ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun x₀ ↦ ?_)
    by_cases hx : M y < x₀ <;> simp [S, hx]
  calc ∫ x : Fin (m + 1) → ℝ, x (extremeIndex x) * x 0 ∂iidStdGaussian (m + 1)
      = ∫ p : ℝ × (Fin m → ℝ), max p.1 (M p.2) * p.1 ∂(γ.prod μm) := h_pull
    _ = ∫ y : Fin m → ℝ, (∫ x₀ : ℝ, max x₀ (M y) * x₀ ∂γ) ∂μm := integral_prod_symm _ h_prod_int
    _ = ∫ y : Fin m → ℝ, (1 - cdf γ (M y)) ∂μm :=
        integral_congr_ae (ae_of_all _ fun y ↦ integral_max_mul_id_gaussianReal (M y))
    _ = ∫ y : Fin m → ℝ, (∫ x₀ : ℝ, S.indicator (fun _ ↦ (1 : ℝ)) (x₀, y) ∂γ) ∂μm := h_cond_id
    _ = ∫ p : ℝ × (Fin m → ℝ), S.indicator (fun _ ↦ (1 : ℝ)) p ∂(γ.prod μm) :=
        (integral_prod_symm _ ((integrable_const (1 : ℝ)).indicator hS_meas)).symm
    _ = (γ.prod μm).real S := by
        rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_one]
    _ = (iidStdGaussian (m + 1)).real {x : Fin (m + 1) → ℝ | M (fun k ↦ x k.succ) < x 0} := by
        have hmeas_evt :
            MeasurableSet {x : Fin (m + 1) → ℝ | M (fun k ↦ x k.succ) < x 0} :=
          measurableSet_lt (hM_meas.comp (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.succ))
            (measurable_pi_apply 0)
        have hpre : e ⁻¹' {x : Fin (m + 1) → ℝ | M (fun k ↦ x k.succ) < x 0} = S := by
          ext ⟨x₀, y⟩
          have hk : (fun k : Fin m ↦ e (x₀, y) k.succ) = y := funext fun k ↦ by
            rw [he_eq]; simp
          have h0 : e (x₀, y) 0 = x₀ := by
            rw [he_eq]; exact Fin.insertNth_apply_same (α := fun _ : Fin (m + 1) ↦ ℝ) 0 x₀ y
          simp only [mem_preimage, mem_ofPred_eq, S, h0, hk]
        rw [← hmp.map_eq, map_measureReal_apply hmp.measurable hmeas_evt, hpre]
    _ = (iidStdGaussian (m + 1)).real {x : Fin (m + 1) → ℝ | extremeIndex x = 0} := by
        refine measureReal_congr ?_
        filter_upwards [ae_pairwise_ne_iidStdGaussian (m + 1)] with x hpair
        simp only [M, Finset.sup'_lt_iff, Finset.mem_univ, forall_true_left]
        refine ⟨fun hlt ↦ extremeIndex_eq_of_strict_max fun i hi ↦ ?_,
          fun heq k ↦ ?_⟩
        · cases i using Fin.cases with
          | zero => exact absurd rfl hi
          | succ k => exact hlt k
        · have hk : k.succ ≠ extremeIndex x := by
            intro h; rw [heq] at h; exact Fin.succ_ne_zero k h
          have hk' := hpair hk
          rw [heq] at hk'
          have hle := le_apply_extremeIndex x k.succ
          rw [heq] at hle
          exact lt_of_le_of_ne hle hk'
    _ = ((m + 1 : ℕ) : ℝ)⁻¹ := measureReal_extremeIndex_iidStdGaussian 0

private lemma integral_apply_extremeIndex_mul_iidStdGaussian {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (j : Fin n) :
    ∫ x : Fin n → ℝ, x (extremeIndex x) * x j ∂iidStdGaussian n = (n : ℝ)⁻¹ := by
  let σ : Equiv.Perm (Fin n) := Equiv.swap 0 j
  have hmp := (measurePreserving_piCongrLeft_iidStdGaussian σ).symm
  have heq :
      ∫ x : Fin n → ℝ, x (extremeIndex x) * x j ∂iidStdGaussian n =
        ∫ x : Fin n → ℝ, x (extremeIndex x) * x 0 ∂iidStdGaussian n := by
    calc ∫ x : Fin n → ℝ, x (extremeIndex x) * x j ∂iidStdGaussian n
        = ∫ x : Fin n → ℝ, x (extremeIndex x) * x j
            ∂((iidStdGaussian n).map
              (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ).symm) := by rw [hmp.map_eq]
      _ = ∫ x : Fin n → ℝ,
            (fun y : Fin n → ℝ ↦ y (extremeIndex y) * y j)
              ((MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ).symm x)
              ∂iidStdGaussian n :=
          integral_map hmp.measurable.aemeasurable
            (measurable_apply_extremeIndex.mul (measurable_pi_apply j)).aestronglyMeasurable
      _ = ∫ x : Fin n → ℝ, x (extremeIndex x) * x 0 ∂iidStdGaussian n := by
          refine integral_congr_ae ?_
          filter_upwards [ae_pairwise_ne_iidStdGaussian n] with x hpair
          rw [piCongrLeft_symm_eq, extremeIndex_comp_perm_of_pairwise hpair σ]; simp [σ]
  rw [heq]
  rcases n with _ | m
  · omega
  · have hm : NeZero m := ⟨by omega⟩; exact integral_apply_extremeIndex_mul_zero_iidStdGaussian m

/-- Exact cross-moment identity: for every `n ≥ 2`, `v_n = (1 - s_n) / (n - 1)`. -/
theorem gaussianExtremeCrossMoment_eq {n : ℕ} (hn : 2 ≤ n) :
    gaussianExtremeCrossMoment n = (1 - gaussianExtremeSqMoment n) / ((n : ℝ) - 1) := by
  have hne : NeZero n := ⟨by omega⟩
  have hsum (x : Fin n → ℝ) :
      ∑ j : Fin n, x (extremeIndex x) * x j =
        (x (extremeIndex x)) ^ 2 +
          ∑ j ∈ Finset.univ.erase (extremeIndex x), x (extremeIndex x) * x j := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ x (extremeIndex x) * x j) (Finset.mem_univ _),
      sq]
  have hint_prod (j : Fin n) := integrable_apply_extremeIndex_mul_iidStdGaussian n j
  have hint_erase :
      Integrable (fun x : Fin n → ℝ ↦
        ∑ j ∈ Finset.univ.erase (extremeIndex x), x (extremeIndex x) * x j) (iidStdGaussian n) := by
    have hrew : (fun x : Fin n → ℝ ↦
        ∑ j ∈ Finset.univ.erase (extremeIndex x), x (extremeIndex x) * x j) =
        fun x ↦ (∑ j : Fin n, x (extremeIndex x) * x j) - (x (extremeIndex x)) ^ 2 := by
      ext x; linarith [hsum x]
    rw [hrew]
    exact (integrable_finsetSum Finset.univ fun j _ ↦ hint_prod j).sub
      (integrable_sq_apply_extremeIndex_iidStdGaussian n)
  have hint_eq :
      ∑ j : Fin n, ∫ x : Fin n → ℝ, x (extremeIndex x) * x j ∂iidStdGaussian n =
        gaussianExtremeSqMoment n + ((n : ℝ) - 1) * gaussianExtremeCrossMoment n := by
    rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_prod j]
    simp_rw [hsum]
    rw [integral_add (integrable_sq_apply_extremeIndex_iidStdGaussian n) hint_erase,
      ← gaussianExtremeSqMoment_eq n, gaussianExtremeCrossMoment_eq_integral hn]
    have hn1 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
    rw [← mul_assoc, mul_inv_cancel₀ hn1, one_mul]
  have hlhs : ∑ j : Fin n, ∫ x : Fin n → ℝ, x (extremeIndex x) * x j ∂iidStdGaussian n = 1 := by
    simp_rw [integral_apply_extremeIndex_mul_iidStdGaussian hn]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn0]
  rw [hlhs] at hint_eq
  exact eq_div_of_mul_eq (sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))) (by linarith)

/-- Exact non-extremal second-moment identity in terms of the cross-moment: for `n ≥ 2`,
`w_n = v_n + 1`. -/
theorem gaussianNonExtremeSqMoment_eq_add_one {n : ℕ} (hn : 2 ≤ n) :
    gaussianNonExtremeSqMoment n = gaussianExtremeCrossMoment n + 1 := by
  have hne : NeZero n := ⟨by omega⟩
  have hsum (x : Fin n → ℝ) :
      ∑ j : Fin n, x j ^ 2 =
        (x (extremeIndex x)) ^ 2 + ∑ j ∈ Finset.univ.erase (extremeIndex x), x j ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ x j ^ 2) (Finset.mem_univ _)]
  have hint_sq (j : Fin n) : Integrable (fun x : Fin n → ℝ ↦ x j ^ 2) (iidStdGaussian n) :=
    (memLp_eval_iidStdGaussian n j 2 ENNReal.ofNat_ne_top).integrable_sq
  have hint_erase :
      Integrable (fun x : Fin n → ℝ ↦ ∑ j ∈ Finset.univ.erase (extremeIndex x), x j ^ 2)
        (iidStdGaussian n) := by
    have hrew : (fun x : Fin n → ℝ ↦ ∑ j ∈ Finset.univ.erase (extremeIndex x), x j ^ 2) =
        fun x ↦ (∑ j : Fin n, x j ^ 2) - (x (extremeIndex x)) ^ 2 := by
      ext x; linarith [hsum x]
    rw [hrew]
    exact (integrable_finsetSum Finset.univ fun j _ ↦ hint_sq j).sub
      (integrable_sq_apply_extremeIndex_iidStdGaussian n)
  have hint_eq :
      ∑ j : Fin n, ∫ x : Fin n → ℝ, x j ^ 2 ∂iidStdGaussian n =
        gaussianExtremeSqMoment n + ((n : ℝ) - 1) * gaussianNonExtremeSqMoment n := by
    rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_sq j]
    simp_rw [hsum]
    rw [integral_add (integrable_sq_apply_extremeIndex_iidStdGaussian n) hint_erase,
      ← gaussianExtremeSqMoment_eq n, gaussianNonExtremeSqMoment_eq_integral hn]
    have hn1 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
    rw [← mul_assoc, mul_inv_cancel₀ hn1, one_mul]
  have hlhs : ∑ j : Fin n, ∫ x : Fin n → ℝ, x j ^ 2 ∂iidStdGaussian n = n := by
    have h1 (j : Fin n) : ∫ x : Fin n → ℝ, x j ^ 2 ∂iidStdGaussian n = 1 := by
      have h := (hasLaw_eval_iidStdGaussian n j).integral_comp (f := fun z : ℝ ↦ z ^ 2)
        (continuous_id.pow 2).aestronglyMeasurable
      rw [TauCeti.Probability.integral_sq_gaussianReal 0 1] at h
      simpa using h
    simp [h1]
  rw [hlhs] at hint_eq; rw [gaussianExtremeCrossMoment_eq hn]
  have hn1 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
  field_simp [hn1]; linarith

/-- Exact non-extremal second-moment identity in terms of `s_n`: for `n ≥ 2`,
`w_n = (n - s_n) / (n - 1)`. -/
theorem gaussianNonExtremeSqMoment_eq_sub_div {n : ℕ} (hn : 2 ≤ n) :
    gaussianNonExtremeSqMoment n = ((n : ℝ) - gaussianExtremeSqMoment n) / ((n : ℝ) - 1) := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
  rw [gaussianNonExtremeSqMoment_eq_add_one hn, gaussianExtremeCrossMoment_eq hn]
  field_simp [hn1]; ring

/-- At `n = 1`, `PaperLib.ProbabilityTheory.gaussianExtremeMean 1 = 0`. -/
@[simp, grind =]
theorem gaussianExtremeMean_one : gaussianExtremeMean 1 = 0 := by
  rw [gaussianExtremeMean_eq 1]
  have heq : (fun x : Fin 1 → ℝ ↦ x (extremeIndex x)) = fun x ↦ x 0 := by ext x; simp
  rw [heq, (hasLaw_eval_iidStdGaussian 1 0).integral_eq]; exact integral_id_gaussianReal

/-- At `n = 1`, `PaperLib.ProbabilityTheory.gaussianExtremeSqMoment 1 = 1`. -/
@[simp, grind =]
theorem gaussianExtremeSqMoment_one : gaussianExtremeSqMoment 1 = 1 := by
  rw [gaussianExtremeSqMoment_eq 1]
  have heq : (fun x : Fin 1 → ℝ ↦ (x (extremeIndex x)) ^ 2) = fun x ↦ x 0 ^ 2 := by ext x; simp
  rw [heq]
  have h := (hasLaw_eval_iidStdGaussian 1 0).integral_comp (f := fun z : ℝ ↦ z ^ 2)
    (continuous_id.pow 2).aestronglyMeasurable
  rw [TauCeti.Probability.integral_sq_gaussianReal 0 1] at h
  simpa using h

/-- At `n = 2`, `PaperLib.ProbabilityTheory.gaussianExtremeSqMoment 2 = 1`. -/
@[simp, grind =]
theorem gaussianExtremeSqMoment_two : gaussianExtremeSqMoment 2 = 1 := by
  have hneg1 : MeasurePreserving (fun z : ℝ ↦ -z) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, by simpa using gaussianReal_map_neg (μ := 0) (v := 1)⟩
  have hneg_mp : MeasurePreserving (fun (x : Fin 2 → ℝ) (i : Fin 2) ↦ -x i)
      (iidStdGaussian 2) (iidStdGaussian 2) := by
    rw [iidStdGaussian_def]; exact measurePreserving_pi _ _ fun _ ↦ hneg1
  have hcont : Continuous (fun x : Fin 2 → ℝ ↦ (Finset.univ.sup' Finset.univ_nonempty x) ^ 2) :=
    (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ continuous_apply i).pow 2
  have hmin_eq :
      ∫ x : Fin 2 → ℝ, (Finset.univ.inf' Finset.univ_nonempty x) ^ 2 ∂iidStdGaussian 2 =
        gaussianExtremeSqMoment 2 := by
    rw [gaussianExtremeSqMoment_eq 2]; simp_rw [apply_extremeIndex_eq_sup']
    have hneg_inf (x : Fin 2 → ℝ) :
        Finset.univ.inf' Finset.univ_nonempty x ^ 2 =
          Finset.univ.sup' Finset.univ_nonempty (fun i ↦ -x i) ^ 2 := by
      have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ -x i) =
          -(Finset.univ.inf' Finset.univ_nonempty x) := by
        refine le_antisymm
          (Finset.sup'_le _ _ fun i _ ↦ neg_le_neg (Finset.inf'_le x (Finset.mem_univ i))) ?_
        rw [neg_le]
        exact Finset.le_inf' _ _ fun i _ ↦
          neg_le.mp (Finset.le_sup' (fun j ↦ -x j) (Finset.mem_univ i))
      rw [hsup, neg_sq]
    simp_rw [hneg_inf]
    calc ∫ x : Fin 2 → ℝ, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ -x i) ^ 2
            ∂iidStdGaussian 2
        = ∫ x : Fin 2 → ℝ, Finset.univ.sup' Finset.univ_nonempty x ^ 2
            ∂((iidStdGaussian 2).map (fun x i ↦ -x i)) :=
          (integral_map hneg_mp.measurable.aemeasurable hcont.aestronglyMeasurable).symm
      _ = ∫ x : Fin 2 → ℝ, Finset.univ.sup' Finset.univ_nonempty x ^ 2 ∂iidStdGaussian 2 := by
          rw [hneg_mp.map_eq]
  have hpt (x : Fin 2 → ℝ) :
      (x (extremeIndex x)) ^ 2 + (Finset.univ.inf' Finset.univ_nonempty x) ^ 2 =
        x 0 ^ 2 + x 1 ^ 2 := by
    rw [apply_extremeIndex_eq_sup' x]
    have hmax : Finset.univ.sup' Finset.univ_nonempty x = max (x 0) (x 1) :=
      le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp)
        (max_le (Finset.le_sup' x (Finset.mem_univ 0)) (Finset.le_sup' x (Finset.mem_univ 1)))
    have hmin : Finset.univ.inf' Finset.univ_nonempty x = min (x 0) (x 1) :=
      le_antisymm
        (le_min (Finset.inf'_le x (Finset.mem_univ 0)) (Finset.inf'_le x (Finset.mem_univ 1)))
        (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> simp)
    rw [hmax, hmin]; rcases le_total (x 0) (x 1) with h | h <;> simp [h, add_comm]
  have hint_inf :
      Integrable (fun x : Fin 2 → ℝ ↦ (Finset.univ.inf' Finset.univ_nonempty x) ^ 2)
        (iidStdGaussian 2) := by
    have hrew : (fun x : Fin 2 → ℝ ↦ (Finset.univ.inf' Finset.univ_nonempty x) ^ 2) =
        fun x ↦ x 0 ^ 2 + x 1 ^ 2 - (x (extremeIndex x)) ^ 2 := by ext x; linarith [hpt x]
    rw [hrew]
    exact ((memLp_eval_iidStdGaussian 2 0 2 ENNReal.ofNat_ne_top).integrable_sq.add
      (memLp_eval_iidStdGaussian 2 1 2 ENNReal.ofNat_ne_top).integrable_sq).sub
      (integrable_sq_apply_extremeIndex_iidStdGaussian 2)
  have hsq_eval (i : Fin 2) : ∫ x : Fin 2 → ℝ, x i ^ 2 ∂iidStdGaussian 2 = 1 := by
    have h := (hasLaw_eval_iidStdGaussian 2 i).integral_comp (f := fun z : ℝ ↦ z ^ 2)
      (continuous_id.pow 2).aestronglyMeasurable
    rw [TauCeti.Probability.integral_sq_gaussianReal 0 1] at h
    simpa using h
  have hsum : gaussianExtremeSqMoment 2 + gaussianExtremeSqMoment 2 = 1 + 1 := by
    calc gaussianExtremeSqMoment 2 + gaussianExtremeSqMoment 2
        = (∫ x : Fin 2 → ℝ, (x (extremeIndex x)) ^ 2 ∂iidStdGaussian 2) +
            ∫ x : Fin 2 → ℝ, (Finset.univ.inf' Finset.univ_nonempty x) ^ 2 ∂iidStdGaussian 2 := by
          rw [← gaussianExtremeSqMoment_eq 2, hmin_eq]
      _ = ∫ x : Fin 2 → ℝ,
            ((x (extremeIndex x)) ^ 2 + (Finset.univ.inf' Finset.univ_nonempty x) ^ 2)
              ∂iidStdGaussian 2 :=
          (integral_add (integrable_sq_apply_extremeIndex_iidStdGaussian 2) hint_inf).symm
      _ = ∫ x : Fin 2 → ℝ, (x 0 ^ 2 + x 1 ^ 2) ∂iidStdGaussian 2 := by simp_rw [hpt]
      _ = (∫ x : Fin 2 → ℝ, x 0 ^ 2 ∂iidStdGaussian 2) +
            ∫ x : Fin 2 → ℝ, x 1 ^ 2 ∂iidStdGaussian 2 :=
          integral_add (memLp_eval_iidStdGaussian 2 0 2 ENNReal.ofNat_ne_top).integrable_sq
            (memLp_eval_iidStdGaussian 2 1 2 ENNReal.ofNat_ne_top).integrable_sq
      _ = 1 + 1 := by rw [hsq_eval 0, hsq_eval 1]
  linarith

/-- At `n = 2`, `PaperLib.ProbabilityTheory.gaussianExtremeCrossMoment 2 = 0`. -/
@[simp, grind =]
theorem gaussianExtremeCrossMoment_two : gaussianExtremeCrossMoment 2 = 0 := by
  rw [gaussianExtremeCrossMoment_eq (by norm_num), gaussianExtremeSqMoment_two]; norm_num

/-- At `n = 2`, `PaperLib.ProbabilityTheory.gaussianNonExtremeSqMoment 2 = 1`. -/
@[simp, grind =]
theorem gaussianNonExtremeSqMoment_two : gaussianNonExtremeSqMoment 2 = 1 := by
  rw [gaussianNonExtremeSqMoment_eq_add_one (by norm_num), gaussianExtremeCrossMoment_two]; norm_num

/-- Exact value of the extremal mean at `n = 2`: `μ_2 = (√π)⁻¹`. -/
theorem gaussianExtremeMean_two : gaussianExtremeMean 2 = 1 / Real.sqrt Real.pi := by
  rw [gaussianExtremeMean_eq_integral_sup' 2]
  have hmax (x : Fin 2 → ℝ) :
      Finset.univ.sup' Finset.univ_nonempty x = (x 0 + x 1 + |x 0 - x 1|) / 2 := by
    have hsup : Finset.univ.sup' Finset.univ_nonempty x = max (x 0) (x 1) :=
      le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp)
        (max_le (Finset.le_sup' x (Finset.mem_univ 0)) (Finset.le_sup' x (Finset.mem_univ 1)))
    rw [hsup, max_def]
    split_ifs with h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]; ring
  have hind : IndepFun (fun x : Fin 2 → ℝ ↦ x 0) (fun x : Fin 2 → ℝ ↦ -x 1) (iidStdGaussian 2) :=
    ((iIndepFun_eval_iidStdGaussian 2).indepFun (by decide : (0 : Fin 2) ≠ 1)).comp
      measurable_id measurable_neg
  have hlaw_diff :
      HasLaw (fun x : Fin 2 → ℝ ↦ x 0 - x 1) (gaussianReal 0 2) (iidStdGaussian 2) := by
    refine ⟨((measurable_pi_apply 0).sub (measurable_pi_apply 1)).aemeasurable, ?_⟩
    have h := gaussianReal_add_gaussianReal_of_indepFun hind
      (hasLaw_eval_iidStdGaussian 2 0) (hasLaw_neg_stdGaussian (hasLaw_eval_iidStdGaussian 2 1))
    have h2 : (1 : ℝ≥0) + 1 = 2 := by norm_num
    simpa [Pi.add_def, sub_eq_add_neg, h2] using h
  have h0 : ∫ x : Fin 2 → ℝ, x 0 ∂iidStdGaussian 2 = 0 := by
    rw [(hasLaw_eval_iidStdGaussian 2 0).integral_eq]; exact integral_id_gaussianReal
  have h1 : ∫ x : Fin 2 → ℝ, x 1 ∂iidStdGaussian 2 = 0 := by
    rw [(hasLaw_eval_iidStdGaussian 2 1).integral_eq]; exact integral_id_gaussianReal
  have habs : ∫ x : Fin 2 → ℝ, |x 0 - x 1| ∂iidStdGaussian 2 = 2 / Real.sqrt Real.pi := by
    have h := hlaw_diff.integral_comp (f := fun z : ℝ ↦ |z|) continuous_abs.aestronglyMeasurable
    rw [TauCeti.Probability.integral_abs_gaussianReal 2] at h
    have h' : ∫ x : Fin 2 → ℝ, |x 0 - x 1| ∂iidStdGaussian 2 = √(2 * ↑(2 : ℝ≥0) / Real.pi) := by
      simpa using h
    rw [h', NNReal.coe_ofNat, show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_div (by positivity),
      Real.sqrt_sq zero_le_two]
  have hint0 := (memLp_eval_iidStdGaussian 2 0 1 ENNReal.one_ne_top).integrable le_rfl
  have hint1 := (memLp_eval_iidStdGaussian 2 1 1 ENNReal.one_ne_top).integrable le_rfl
  have hint_sum : Integrable (fun x : Fin 2 → ℝ ↦ x 0 + x 1) (iidStdGaussian 2) := hint0.add hint1
  have hint_abs : Integrable (fun x : Fin 2 → ℝ ↦ |x 0 - x 1|) (iidStdGaussian 2) :=
    (hint0.sub hint1).abs
  simp_rw [hmax, div_eq_inv_mul]
  rw [integral_const_mul, integral_add hint_sum hint_abs, integral_add hint0 hint1, h0, h1, habs]
  ring

end ExactIdentities

end PaperLib.ProbabilityTheory

end
