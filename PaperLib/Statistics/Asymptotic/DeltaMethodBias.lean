module

public import PaperLib.Probability.Concentration.EmpiricalBernstein
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Independence.Integration

/-!
# Second-Order Delta-Method Bias, Bias Correction, and Jensen Upward Bias

Finite-sample second-order delta-method bias theory for sample means of i.i.d. real random
variables, the second-order bias-corrected plug-in estimator, and strict Jensen upward bias for
inverse and negative-power functionals (under standard Lean axioms):

  1. `ProbabilityTheory.sampleVarOfMean` (`unbiasedSampleVariance x / (Fintype.card ι : ℝ)`),
   with invariances, measurability, `variance_sampleMean_eq_div`, and exact unbiasedness.
2. Higher central moments of `sampleMean` and `sampleVarOfMean`: exact third-moment identity,
   fourth-moment bounds, third absolute moment bound, second-moment bounds on
   `sampleVarOfMean`, and exact covariance identity.
3. `ProbabilityTheory.deltaMethodBiasCorrected`, `O(m⁻¹)` uncorrected bound, `O(m⁻³/²)` Taylor
   expansion and `C³` bias-correction bound, and `O(m⁻²)` `C⁴` bias-correction bound.
4. Jensen upward bias `integral_inv_add_ge`, `integral_inv_add_strict_lt_of_variance_pos`,
   `integral_rpow_neg_add_ge`, `integral_rpow_neg_add_strict_lt_of_variance_pos`, and the
   two-point witness `exists_twoPoint_inv_bias_strict`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Sample variance of the sample mean -/

section SampleVarOfMean

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- Unbiased estimator of the variance of the sample mean,
$\widehat{V}(\bar{x}) := s_x^2 / |\iota| =
(|\iota|(|\iota| - 1))^{-1} \sum_{i \in \iota} (x_i - \bar{x})^2$,
totalized to $0$ when $|\iota| \le 1$. -/
@[expose] noncomputable def sampleVarOfMean (x : ι → ℝ) : ℝ :=
  unbiasedSampleVariance x / (Fintype.card ι : ℝ)

/-- Unapplied definitional unfolding of `ProbabilityTheory.sampleVarOfMean`. -/
lemma sampleVarOfMean_def : (sampleVarOfMean : (ι → ℝ) → ℝ) =
    fun x ↦ unbiasedSampleVariance x / (Fintype.card ι : ℝ) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.sampleVarOfMean`. -/
@[simp, grind =]
lemma sampleVarOfMean_apply (x : ι → ℝ) :
    sampleVarOfMean x = unbiasedSampleVariance x / (Fintype.card ι : ℝ) := rfl

/-- Over an empty index type, `sampleVarOfMean` equals `0`. -/
lemma sampleVarOfMean_of_isEmpty [IsEmpty ι] (x : ι → ℝ) : sampleVarOfMean x = 0 := by
  simp [sampleVarOfMean_apply]

/-- Over a subsingleton index type, `sampleVarOfMean` equals `0`. -/
lemma sampleVarOfMean_of_subsingleton [Subsingleton ι] (x : ι → ℝ) : sampleVarOfMean x = 0 := by
  simp [sampleVarOfMean_apply, unbiasedSampleVariance_of_subsingleton]

/-- `sampleVarOfMean x` is unconditionally nonnegative. -/
theorem sampleVarOfMean_nonneg (x : ι → ℝ) : 0 ≤ sampleVarOfMean x :=
  div_nonneg (unbiasedSampleVariance_nonneg x) (Nat.cast_nonneg _)

/-- Every constant vector has zero `sampleVarOfMean`. -/
lemma sampleVarOfMean_const (c : ℝ) : sampleVarOfMean (fun _ : ι ↦ c) = 0 := by
  simp [sampleVarOfMean_apply]

/-- Reindexing along a bijection preserves `sampleVarOfMean`. -/
lemma sampleVarOfMean_comp_equiv (e : ι' ≃ ι) (x : ι → ℝ) :
    sampleVarOfMean (x ∘ e) = sampleVarOfMean x := by
  simp [sampleVarOfMean_apply, Fintype.card_congr e]

/-- Shifting every coordinate by a constant leaves `sampleVarOfMean` invariant. -/
lemma sampleVarOfMean_add_const (x : ι → ℝ) (c : ℝ) :
    sampleVarOfMean (fun i ↦ x i + c) = sampleVarOfMean x := by simp [sampleVarOfMean_apply]

/-- Quadratic scaling equivariance of `sampleVarOfMean`. -/
theorem sampleVarOfMean_const_mul (c : ℝ) (x : ι → ℝ) :
    sampleVarOfMean (fun i ↦ c * x i) = c ^ 2 * sampleVarOfMean x := by
  simp [sampleVarOfMean_apply, unbiasedSampleVariance_const_mul, mul_div_assoc]

/-- Negation invariance of `sampleVarOfMean`. -/
lemma sampleVarOfMean_neg (x : ι → ℝ) : sampleVarOfMean (-x) = sampleVarOfMean x := by
  simp [sampleVarOfMean_apply]

/-- `sampleVarOfMean` is Borel measurable on `ι → ℝ`. -/
@[fun_prop]
theorem measurable_sampleVarOfMean : Measurable (sampleVarOfMean : (ι → ℝ) → ℝ) := by
  simpa only [sampleVarOfMean_def] using measurable_unbiasedSampleVariance.div_const _

/-- Explicit sum-of-squares formula for `sampleVarOfMean`. -/
theorem sampleVarOfMean_eq_sum_div (x : ι → ℝ) :
    sampleVarOfMean x = (∑ i : ι, (x i - sampleMean x) ^ 2) /
      ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) := by
  rw [sampleVarOfMean_apply, unbiasedSampleVariance_def, div_div, mul_comm]

/-- Variance of the sample mean of mutually independent `L²` random variables. -/
theorem variance_sampleMean_eq_sum_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) (hL2 : ∀ i, MemLp (X i) 2 P) :
    variance (fun ω ↦ sampleMean (fun j ↦ X j ω)) P =
      (∑ i : ι, variance (X i) P) / (Fintype.card ι : ℝ) ^ 2 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h0 : (fun ω ↦ sampleMean (fun j ↦ X j ω)) = 0 := funext fun _ ↦ sampleMean_of_isEmpty _
    rw [h0, variance_zero]; simp
  have hmean_eq : (fun ω ↦ sampleMean (fun j ↦ X j ω)) =
      fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * (∑ j : ι, X j) ω := by
    ext ω; simp [sampleMean_apply, Finset.sum_apply, div_eq_inv_mul]
  have hpair : Set.Pairwise (↑(Finset.univ : Finset ι)) fun i j ↦ X i ⟂ᵢ[P] X j :=
    fun _ _ _ _ hij ↦ h_indep.indepFun hij
  rw [hmean_eq, variance_const_mul, IndepFun.variance_sum (fun i _ ↦ hL2 i) hpair, inv_pow,
    inv_mul_eq_div]

/-- Variance of the sample mean of i.i.d. `L²` random variables equals `Var[X i₀] / |ι|`. -/
theorem variance_sampleMean_eq_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Nonempty ι] {X : ι → Ω → ℝ} (i₀ : ι) (h_indep : iIndepFun X P)
    (h_ident : ∀ i, IdentDistrib (X i) (X i₀) P P) (hL2 : MemLp (X i₀) 2 P) :
    variance (fun ω ↦ sampleMean (fun j ↦ X j ω)) P =
      variance (X i₀) P / (Fintype.card ι : ℝ) := by
  have hL2' : ∀ i, MemLp (X i) 2 P := fun i ↦ (h_ident i).symm.memLp_snd hL2
  rw [variance_sampleMean_eq_sum_div h_indep hL2']
  have hsum : ∑ i : ι, variance (X i) P = (Fintype.card ι : ℝ) * variance (X i₀) P := by
    simp [fun i ↦ (h_ident i).variance_eq]
  rw [hsum, sq, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Exact unbiasedness of `sampleVarOfMean` for the variance of the sample mean when `|ι| ≥ 2`. -/
theorem integral_sampleVarOfMean_eq_variance_sampleMean {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hcard : 2 ≤ Fintype.card ι)
    (i₀ : ι) (h_indep : iIndepFun X P) (h_ident : ∀ i, IdentDistrib (X i) (X i₀) P P)
    (hL2 : MemLp (X i₀) 2 P) :
    ∫ ω, sampleVarOfMean (fun j ↦ X j ω) ∂P =
      variance (fun ω ↦ sampleMean (fun j ↦ X j ω)) P := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  simp_rw [sampleVarOfMean_apply]
  rw [integral_div, integral_unbiasedSampleVariance_eq_variance hcard i₀ h_indep h_ident hL2,
    variance_sampleMean_eq_div i₀ h_indep h_ident hL2]

end SampleVarOfMean

/-! ### 2. Finite-sample higher moments of sample mean and `sampleVarOfMean` -/

section HigherMoments

private lemma int_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) : Integrable (fun ω ↦ f ω + g ω) P := hf.add hg

private lemma integrable_pow_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {k : ℕ} (hk : k ≠ 0) (hf : MemLp f k P) :
    Integrable (fun ω ↦ f ω ^ k) P := by
  refine (hf.integrable_norm_pow hk).mono'
    (hf.aestronglyMeasurable.aemeasurable.pow_const k).aestronglyMeasurable ?_
  filter_upwards with ω; simp [Real.norm_eq_abs]

private lemma memLp_sq_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : MemLp Z 4 P) : MemLp (fun ω ↦ Z ω ^ 2) 2 P := by
  refine (memLp_two_iff_integrable_sq (hZ.aestronglyMeasurable.pow 2)).2 ?_
  simpa only [Pi.pow_apply, show ∀ ω, (Z ω ^ 2) ^ 2 = Z ω ^ 4 from fun _ ↦ by ring] using
    integrable_pow_of_memLp (by norm_num) hZ

private lemma memLp_abs_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : MemLp Z 2 P) : MemLp (fun ω ↦ |Z ω|) 2 P :=
  hZ.abs.ae_eq (Eventually.of_forall fun _ ↦ rfl)

private lemma integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf_nn : 0 ≤ᵐ[P] f) (hg_nn : 0 ≤ᵐ[P] g)
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ ω, f ω * g ω ∂P ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) * Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  have h2 : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
    ⟨by norm_num, by norm_num, by norm_num⟩ hf_nn hg_nn (h2 ▸ hf) (h2 ▸ hg)
  have hr : ∀ h : Ω → ℝ,
      (∫ ω, h ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) = Real.sqrt (∫ ω, h ω ^ 2 ∂P) := fun h ↦ by
    rw [Real.sqrt_eq_rpow]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_); norm_cast
  calc ∫ ω, f ω * g ω ∂P ≤ (∫ ω, f ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) *
        (∫ ω, g ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) := hcs
    _ = Real.sqrt (∫ ω, f ω ^ 2 ∂P) * Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by rw [hr f, hr g]

private lemma sampleMean_sub_eq_sum_div {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) (c : ℝ) : sampleMean x - c = (∑ j : ι, (x j - c)) / (Fintype.card ι : ℝ) := by
  have hm : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [sampleMean_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hm]

private lemma iIndepFun_sub_const {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} (h : iIndepFun X P) (c : ℝ) : iIndepFun (fun j ω ↦ X j ω - c) P :=
  h.comp (fun _ x ↦ x - c) (fun _ ↦ measurable_id.sub_const c)

private lemma integral_sub_const_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Integrable Z P) {μ : ℝ}
    (hmean : ∫ ω, Z ω ∂P = μ) : ∫ ω, (Z ω - μ) ∂P = 0 := by
  rw [integral_sub hZ (integrable_const μ), integral_const, probReal_univ, smul_eq_mul, one_mul,
    hmean, sub_self]

private lemma memLp_sampleMean_sub {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ι → Ω → ℝ} {p : ℝ≥0∞}
    (hLp : ∀ j, MemLp (X j) p P) (μX : ℝ) :
    MemLp (fun ω ↦ sampleMean (fun j ↦ X j ω) - μX) p P := by
  have hsum : MemLp (fun ω ↦ (∑ j : ι, X j ω) / (Fintype.card ι : ℝ)) p P := by
    simp_rw [div_eq_inv_mul]; exact (memLp_finsetSum Finset.univ fun j _ ↦ hLp j).const_mul _
  exact (hsum.sub (memLp_const μX)).ae_eq
    (Eventually.of_forall fun _ ↦ by simp [sampleMean_apply])

private lemma integral_sampleMean_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {X : ι → Ω → ℝ} {μX : ℝ} (hInt : ∀ j, Integrable (X j) P)
    (hmean : ∀ j, ∫ ω, X j ω ∂P = μX) : ∫ ω, sampleMean (fun j ↦ X j ω) ∂P = μX := by
  have hm : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [sampleMean_apply]; rw [integral_div, integral_finsetSum _ fun j _ ↦ hInt j]
  simp [hmean, mul_div_cancel_left₀ _ hm]

private lemma integral_sampleMean_sub_eq_zero {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {μX : ℝ}
    (hInt : ∀ j, Integrable (X j) P) (hmean : ∀ j, ∫ ω, X j ω ∂P = μX) :
    ∫ ω, (sampleMean (fun j ↦ X j ω) - μX) ∂P = 0 :=
  integral_sub_const_eq_zero (by simp_rw [sampleMean_apply]; exact
    (integrable_finsetSum Finset.univ fun j _ ↦ hInt j).div_const _)
    (integral_sampleMean_eq hInt hmean)

private lemma integral_sampleMean_sub_sq_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (i₀ : ι)
    (h_indep : iIndepFun X P) (h_ident : ∀ i, IdentDistrib (X i) (X i₀) P P)
    (hL2 : MemLp (X i₀) 2 P) :
    ∫ ω, (sampleMean (fun j ↦ X j ω) - ∫ ω', X i₀ ω' ∂P) ^ 2 ∂P =
      variance (X i₀) P / (Fintype.card ι : ℝ) := by
  have hL2' : ∀ j, MemLp (X j) 2 P := fun j ↦ (h_ident j).symm.memLp_snd hL2
  have hbar_L2 : MemLp (fun ω ↦ sampleMean (fun j ↦ X j ω)) 2 P := by
    simp_rw [sampleMean_apply, div_eq_inv_mul]
    exact (memLp_finsetSum Finset.univ fun j _ ↦ hL2' j).const_mul _
  have hv := variance_eq_integral hbar_L2.aemeasurable
  rw [integral_sampleMean_eq (fun j ↦ (hL2' j).integrable one_le_two)
      (fun j ↦ (h_ident j).integral_eq),
    variance_sampleMean_eq_div i₀ h_indep h_ident hL2] at hv; exact hv.symm

private lemma indepFun_pow_mul_pow_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (j k : ℕ) (hInd : IndepFun f g P)
    (hf : Integrable (fun ω ↦ f ω ^ j) P) (hg : Integrable (fun ω ↦ g ω ^ k) P)
    (hzero : ∫ ω, f ω ^ j ∂P = 0 ∨ ∫ ω, g ω ^ k ∂P = 0) :
    Integrable (fun ω ↦ f ω ^ j * g ω ^ k) P ∧ ∫ ω, f ω ^ j * g ω ^ k ∂P = 0 := by
  have hInd' : (fun ω ↦ f ω ^ j) ⟂ᵢ[P] (fun ω ↦ g ω ^ k) :=
    hInd.comp (measurable_id.pow_const j) (measurable_id.pow_const k)
  refine ⟨hInd'.integrable_mul hf hg, ?_⟩
  rw [hInd'.integral_fun_mul_eq_mul_integral hf.aestronglyMeasurable hg.aestronglyMeasurable]
  rcases hzero with h | h <;> simp [h]

private lemma indepFun_insert_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ι → Ω → ℝ} (h_indep : iIndepFun Y P) (hmeas : ∀ j, AEMeasurable (Y j) P)
    {a : ι} {s : Finset ι} (ha : a ∉ s) : IndepFun (Y a) (fun ω ↦ ∑ j ∈ s, Y j ω) P :=
  (h_indep.indepFun_finsetSum_of_notMem₀ hmeas ha).symm.congr
    EventuallyEq.rfl (Eventually.of_forall fun ω ↦ by simp [Finset.sum_apply])

private lemma sum_centered_pow_three_eq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ι → Ω → ℝ} (h_indep : iIndepFun Y P)
    (hL3 : ∀ j, MemLp (Y j) 3 P) (hmean : ∀ j, ∫ ω, Y j ω ∂P = 0) :
    ∀ s : Finset ι, ∫ ω, (∑ j ∈ s, Y j ω) ^ 3 ∂P = ∑ j ∈ s, ∫ ω, Y j ω ^ 3 ∂P := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    let S : Ω → ℝ := fun ω ↦ ∑ j ∈ s, Y j ω
    have hS3 : MemLp S 3 P := memLp_finsetSum s fun j _ ↦ hL3 j
    have hS1 : Integrable (fun ω ↦ S ω ^ 1) P := by simpa using hS3.integrable (by norm_num)
    have hY1 : Integrable (fun ω ↦ Y a ω ^ 1) P := by simpa using (hL3 a).integrable (by norm_num)
    have hS0 : ∫ ω, S ω ^ 1 ∂P = 0 := by
      simp only [pow_one]
      rw [integral_finsetSum s fun j _ ↦ (hL3 j).integrable (by norm_num)]; simp [hmean]
    have hY0 : ∫ ω, Y a ω ^ 1 ∂P = 0 := by simpa using hmean a
    have hInd := indepFun_insert_sum h_indep
      (fun j ↦ (hL3 j).aestronglyMeasurable.aemeasurable) ha
    have hS2 := integrable_pow_of_memLp (k := 2) (by norm_num) (hS3.mono_exponent (by norm_num))
    have hY2 := integrable_pow_of_memLp (k := 2) (by norm_num)
      ((hL3 a).mono_exponent (by norm_num))
    have hS3i := integrable_pow_of_memLp (k := 3) (by norm_num) hS3
    have hY3i := integrable_pow_of_memLp (k := 3) (by norm_num) (hL3 a)
    obtain ⟨h21i, h21⟩ := indepFun_pow_mul_pow_eq_zero 2 1 hInd hY2 hS1 (Or.inr hS0)
    obtain ⟨h12i, h12⟩ := indepFun_pow_mul_pow_eq_zero 1 2 hInd hY1 hS2 (Or.inl hY0)
    have hexp : ∀ ω, (Y a ω + S ω) ^ 3 =
        ((Y a ω ^ 3 + 3 * (Y a ω ^ 2 * S ω ^ 1)) + 3 * (Y a ω ^ 1 * S ω ^ 2)) + S ω ^ 3 :=
      fun _ ↦ by ring
    simp_rw [Finset.sum_insert ha]; change ∫ ω, (Y a ω + S ω) ^ 3 ∂P = _
    simp_rw [hexp]
    rw [integral_add (int_add (int_add hY3i (h21i.const_mul 3)) (h12i.const_mul 3)) hS3i,
      integral_add (int_add hY3i (h21i.const_mul 3)) (h12i.const_mul 3),
      integral_add hY3i (h21i.const_mul 3), integral_const_mul, integral_const_mul, h21, h12, ih]
    ring

/-- Exact finite-sample third central moment identity for the sample mean of independent `L³`
random variables with common mean `μX`. -/
theorem integral_sampleMean_sub_pow_three_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {μX : ℝ}
    (h_indep : iIndepFun X P) (hL3 : ∀ j, MemLp (X j) 3 P)
    (hmean : ∀ j, ∫ ω, X j ω ∂P = μX) :
    ∫ ω, (sampleMean (fun j ↦ X j ω) - μX) ^ 3 ∂P =
      (∑ j : ι, ∫ ω, (X j ω - μX) ^ 3 ∂P) / (Fintype.card ι : ℝ) ^ 3 := by
  let Y : ι → Ω → ℝ := fun j ω ↦ X j ω - μX
  have hsub : (fun ω ↦ (sampleMean (fun j ↦ X j ω) - μX) ^ 3) =
      fun ω ↦ (∑ j : ι, Y j ω) ^ 3 / (Fintype.card ι : ℝ) ^ 3 := by
    ext ω; rw [sampleMean_sub_eq_sum_div, div_pow]
  rw [hsub, integral_div, sum_centered_pow_three_eq (iIndepFun_sub_const h_indep μX)
    (fun j ↦ (hL3 j).sub (memLp_const μX))
    (fun j ↦ integral_sub_const_eq_zero ((hL3 j).integrable (by norm_num)) (hmean j)) Finset.univ]

private lemma sum_centered_sq_and_pow_four_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ι → Ω → ℝ} {σsq M4 : ℝ} (h_indep : iIndepFun Y P)
    (hL4 : ∀ j, MemLp (Y j) 4 P) (hmean : ∀ j, ∫ ω, Y j ω ∂P = 0)
    (hvar : ∀ j, ∫ ω, Y j ω ^ 2 ∂P ≤ σsq) (hM4 : ∀ j, ∫ ω, Y j ω ^ 4 ∂P ≤ M4) :
    ∀ s : Finset ι,
      ∫ ω, (∑ j ∈ s, Y j ω) ^ 2 ∂P ≤ (s.card : ℝ) * σsq ∧
        ∫ ω, (∑ j ∈ s, Y j ω) ^ 4 ∂P ≤
          (s.card : ℝ) * M4 + 3 * (s.card : ℝ) * ((s.card : ℝ) - 1) * σsq ^ 2 := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rcases ih with ⟨ih2, ih4⟩
    let S : Ω → ℝ := fun ω ↦ ∑ j ∈ s, Y j ω
    have hS4 : MemLp S 4 P := memLp_finsetSum s fun j _ ↦ hL4 j
    have hS1 : Integrable (fun ω ↦ S ω ^ 1) P := by simpa using hS4.integrable (by norm_num)
    have hY1 : Integrable (fun ω ↦ Y a ω ^ 1) P := by simpa using (hL4 a).integrable (by norm_num)
    have hS0 : ∫ ω, S ω ^ 1 ∂P = 0 := by
      simp only [pow_one]
      rw [integral_finsetSum s fun j _ ↦ (hL4 j).integrable (by norm_num)]; simp [hmean]
    have hY0 : ∫ ω, Y a ω ^ 1 ∂P = 0 := by simpa using hmean a
    have hInd := indepFun_insert_sum h_indep
      (fun j ↦ (hL4 j).aestronglyMeasurable.aemeasurable) ha
    have hS2 := integrable_pow_of_memLp (k := 2) (by norm_num) (hS4.mono_exponent (by norm_num))
    have hY2 := integrable_pow_of_memLp (k := 2) (by norm_num)
      ((hL4 a).mono_exponent (by norm_num))
    have hS3 := integrable_pow_of_memLp (k := 3) (by norm_num) (hS4.mono_exponent (by norm_num))
    have hY3 := integrable_pow_of_memLp (k := 3) (by norm_num)
      ((hL4 a).mono_exponent (by norm_num))
    have hS4i := integrable_pow_of_memLp (k := 4) (by norm_num) hS4
    have hY4i := integrable_pow_of_memLp (k := 4) (by norm_num) (hL4 a)
    obtain ⟨h11i, h11⟩ := indepFun_pow_mul_pow_eq_zero 1 1 hInd hY1 hS1 (Or.inl hY0)
    obtain ⟨h31i, h31⟩ := indepFun_pow_mul_pow_eq_zero 3 1 hInd hY3 hS1 (Or.inr hS0)
    obtain ⟨h13i, h13⟩ := indepFun_pow_mul_pow_eq_zero 1 3 hInd hY1 hS3 (Or.inl hY0)
    have h22_ind : (fun ω ↦ Y a ω ^ 2) ⟂ᵢ[P] (fun ω ↦ S ω ^ 2) :=
      hInd.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    have h22i : Integrable (fun ω ↦ Y a ω ^ 2 * S ω ^ 2) P := h22_ind.integrable_mul hY2 hS2
    have h22 : ∫ ω, Y a ω ^ 2 * S ω ^ 2 ∂P = (∫ ω, Y a ω ^ 2 ∂P) * ∫ ω, S ω ^ 2 ∂P :=
      h22_ind.integral_fun_mul_eq_mul_integral hY2.aestronglyMeasurable hS2.aestronglyMeasurable
    simp_rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    constructor
    · have hexp2 : ∀ ω, (Y a ω + S ω) ^ 2 = (Y a ω ^ 2 + 2 * (Y a ω ^ 1 * S ω ^ 1)) + S ω ^ 2 :=
        fun _ ↦ by ring
      have h2_eq : ∫ ω, (Y a ω + S ω) ^ 2 ∂P = ∫ ω, Y a ω ^ 2 ∂P + ∫ ω, S ω ^ 2 ∂P := by
        simp_rw [hexp2]
        rw [integral_add (int_add hY2 (h11i.const_mul 2)) hS2,
          integral_add hY2 (h11i.const_mul 2), integral_const_mul, h11]; ring
      change ∫ ω, (Y a ω + S ω) ^ 2 ∂P ≤ ((s.card : ℝ) + 1) * σsq; linarith [hvar a, ih2]
    · have hexp4 : ∀ ω, (Y a ω + S ω) ^ 4 =
          (((Y a ω ^ 4 + 4 * (Y a ω ^ 3 * S ω ^ 1)) + 6 * (Y a ω ^ 2 * S ω ^ 2)) +
            4 * (Y a ω ^ 1 * S ω ^ 3)) + S ω ^ 4 := fun _ ↦ by ring
      have h4_eq : ∫ ω, (Y a ω + S ω) ^ 4 ∂P =
          ∫ ω, Y a ω ^ 4 ∂P + 6 * ((∫ ω, Y a ω ^ 2 ∂P) * ∫ ω, S ω ^ 2 ∂P) +
            ∫ ω, S ω ^ 4 ∂P := by
        simp_rw [hexp4]
        rw [integral_add (int_add (int_add (int_add hY4i (h31i.const_mul 4))
              (h22i.const_mul 6)) (h13i.const_mul 4)) hS4i,
          integral_add (int_add (int_add hY4i (h31i.const_mul 4)) (h22i.const_mul 6))
            (h13i.const_mul 4),
          integral_add (int_add hY4i (h31i.const_mul 4)) (h22i.const_mul 6),
          integral_add hY4i (h31i.const_mul 4), integral_const_mul, integral_const_mul,
          integral_const_mul, h31, h13, h22]
        ring
      have hprod_le : (∫ ω, Y a ω ^ 2 ∂P) * ∫ ω, S ω ^ 2 ∂P ≤ (s.card : ℝ) * σsq ^ 2 :=
        (mul_le_mul (hvar a) ih2 (integral_nonneg fun _ ↦ sq_nonneg _)
          ((integral_nonneg fun _ ↦ sq_nonneg _).trans (hvar a))).trans_eq (by ring)
      change ∫ ω, (Y a ω + S ω) ^ 4 ∂P ≤
        ((s.card : ℝ) + 1) * M4 + 3 * ((s.card : ℝ) + 1) * (((s.card : ℝ) + 1) - 1) * σsq ^ 2
      nlinarith [hM4 a, hprod_le, ih4, h4_eq]

/-- Finite-sample fourth central moment bound for the sample mean in terms of variance bound
`σsq` and fourth-moment bound `M4`. -/
theorem integral_sampleMean_sub_pow_four_le_of_variance_le {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    {μX σsq M4 : ℝ} (h_indep : iIndepFun X P) (hL4 : ∀ j, MemLp (X j) 4 P)
    (hmean : ∀ j, ∫ ω, X j ω ∂P = μX) (hvar : ∀ j, variance (X j) P ≤ σsq)
    (hM4 : ∀ j, ∫ ω, (X j ω - μX) ^ 4 ∂P ≤ M4) :
    ∫ ω, (sampleMean (fun j ↦ X j ω) - μX) ^ 4 ∂P ≤
      ((Fintype.card ι : ℝ) * M4 +
        3 * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * σsq ^ 2) /
      (Fintype.card ι : ℝ) ^ 4 := by
  let Y : ι → Ω → ℝ := fun j ω ↦ X j ω - μX
  have hY_var : ∀ j, ∫ ω, Y j ω ^ 2 ∂P ≤ σsq := fun j ↦ by
    have hv := variance_eq_integral
      ((hL4 j).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).aemeasurable
    rw [hmean j] at hv; simpa [Y, ← hv] using hvar j
  have hsub : (fun ω ↦ (sampleMean (fun j ↦ X j ω) - μX) ^ 4) =
      fun ω ↦ (∑ j : ι, Y j ω) ^ 4 / (Fintype.card ι : ℝ) ^ 4 := by
    ext ω; rw [sampleMean_sub_eq_sum_div, div_pow]
  rw [hsub, integral_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simpa only [Finset.card_univ] using (sum_centered_sq_and_pow_four_le
    (iIndepFun_sub_const h_indep μX) (fun j ↦ (hL4 j).sub (memLp_const μX))
    (fun j ↦ integral_sub_const_eq_zero ((hL4 j).integrable (by norm_num)) (hmean j))
    hY_var hM4 Finset.univ).2

private lemma sq_integral_sq_le_integral_pow_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : MemLp Z 4 P) :
    (∫ ω, Z ω ^ 2 ∂P) ^ 2 ≤ ∫ ω, Z ω ^ 4 ∂P := by
  have hcs := integral_mul_le_sqrt_mul_sqrt (Eventually.of_forall fun _ ↦ zero_le_one)
    (Eventually.of_forall fun _ ↦ sq_nonneg _) (memLp_const (1 : ℝ)) (memLp_sq_of_memLp_four hZ)
  have hle : ∫ ω, Z ω ^ 2 ∂P ≤ Real.sqrt (∫ ω, Z ω ^ 4 ∂P) := by
    simpa [one_mul, integral_const, probReal_univ,
      show ∀ ω, (Z ω ^ 2) ^ 2 = Z ω ^ 4 from fun _ ↦ by ring] using hcs
  calc (∫ ω, Z ω ^ 2 ∂P) ^ 2 ≤ (Real.sqrt (∫ ω, Z ω ^ 4 ∂P)) ^ 2 :=
        pow_le_pow_left₀ (integral_nonneg fun _ ↦ sq_nonneg _) hle 2
    _ = ∫ ω, Z ω ^ 4 ∂P := Real.sq_sqrt (integral_nonneg fun _ ↦ by positivity)

/-- Order-`m⁻²` fourth central moment bound for the sample mean of independent `L⁴` random
variables with common mean `μX`. -/
theorem integral_sampleMean_sub_pow_four_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {μX M4 : ℝ}
    (h_indep : iIndepFun X P) (hL4 : ∀ j, MemLp (X j) 4 P)
    (hmean : ∀ j, ∫ ω, X j ω ∂P = μX) (hM4 : ∀ j, ∫ ω, (X j ω - μX) ^ 4 ∂P ≤ M4) :
    ∫ ω, (sampleMean (fun j ↦ X j ω) - μX) ^ 4 ∂P ≤
      3 * M4 / (Fintype.card ι : ℝ) ^ 2 := by
  have hM4_nn : 0 ≤ M4 :=
    (integral_nonneg fun _ ↦ by positivity).trans (hM4 (Classical.arbitrary ι))
  have hvar : ∀ j, variance (X j) P ≤ Real.sqrt M4 := fun j ↦ by
    have hv := variance_eq_integral
      ((hL4 j).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).aemeasurable
    rw [hmean j] at hv
    have hle := (sq_integral_sq_le_integral_pow_four ((hL4 j).sub (memLp_const μX))).trans (hM4 j)
    change (∫ ω, (X j ω - μX) ^ 2 ∂P) ^ 2 ≤ M4 at hle
    rw [← hv] at hle; exact Real.le_sqrt_of_sq_le hle
  have hbase := integral_sampleMean_sub_pow_four_le_of_variance_le h_indep hL4 hmean hvar hM4
  rw [Real.sq_sqrt hM4_nn] at hbase
  have hm_ge : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  refine hbase.trans ?_; rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (Fintype.card ι : ℝ), show 0 ≤ 2 * (Fintype.card ι : ℝ) * M4 by positivity]

/-- Order-`m⁻³/²` third absolute central moment bound for the sample mean via Cauchy--Schwarz. -/
theorem integral_abs_sampleMean_sub_pow_three_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {μX σsq M4 : ℝ}
    (h_indep : iIndepFun X P) (hL4 : ∀ j, MemLp (X j) 4 P)
    (hmean : ∀ j, ∫ ω, X j ω ∂P = μX) (hvar : ∀ j, variance (X j) P ≤ σsq)
    (hM4 : ∀ j, ∫ ω, (X j ω - μX) ^ 4 ∂P ≤ M4) :
    ∫ ω, |sampleMean (fun j ↦ X j ω) - μX| ^ 3 ∂P ≤
      Real.sqrt (3 * σsq * M4) / (Fintype.card ι : ℝ) ^ (3 / 2 : ℝ) := by
  let D : Ω → ℝ := fun ω ↦ sampleMean (fun j ↦ X j ω) - μX
  have hD_L4 : MemLp D 4 P := memLp_sampleMean_sub hL4 μX
  have hcs := integral_mul_le_sqrt_mul_sqrt (Eventually.of_forall fun _ ↦ abs_nonneg _)
    (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (memLp_abs_two (hD_L4.mono_exponent (by norm_num))) (memLp_sq_of_memLp_four hD_L4)
  have hD_mean := integral_sampleMean_eq (fun j ↦ (hL4 j).integrable (by norm_num)) hmean
  have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hD_sq_le : ∫ ω, D ω ^ 2 ∂P ≤ σsq / (Fintype.card ι : ℝ) := by
    have hL2 : ∀ j, MemLp (X j) 2 P := fun j ↦ (hL4 j).mono_exponent (by norm_num)
    have hmean_L2 : MemLp (fun ω ↦ sampleMean (fun j ↦ X j ω)) 2 P := by
      simp_rw [sampleMean_apply, div_eq_inv_mul]
      exact (memLp_finsetSum Finset.univ fun j _ ↦ hL2 j).const_mul _
    have hv := variance_eq_integral hmean_L2.aemeasurable
    rw [hD_mean, variance_sampleMean_eq_sum_div h_indep hL2] at hv; rw [← hv]
    have hsum : ∑ i : ι, variance (X i) P ≤ (Fintype.card ι : ℝ) * σsq :=
      (Finset.sum_le_sum fun i _ ↦ hvar i).trans_eq (by simp)
    calc (∑ i : ι, variance (X i) P) / (Fintype.card ι : ℝ) ^ 2
          ≤ ((Fintype.card ι : ℝ) * σsq) / (Fintype.card ι : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hsum (by positivity)
      _ = σsq / (Fintype.card ι : ℝ) := by rw [sq, mul_div_mul_left _ _ hm_pos.ne']
  have h2_nn : 0 ≤ ∫ ω, D ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hσ_nn : 0 ≤ σsq :=
    (div_nonneg_iff.mp (h2_nn.trans hD_sq_le)).elim (fun h ↦ h.1)
      (fun h ↦ (not_le_of_gt hm_pos h.2).elim)
  have hM4_nn : 0 ≤ M4 :=
    (integral_nonneg fun _ ↦ by positivity).trans (hM4 (Classical.arbitrary ι))
  change ∫ ω, |D ω| ^ 3 ∂P ≤ _
  rw [show (fun ω ↦ |D ω| ^ 3) = fun ω ↦ |D ω| * D ω ^ 2 from
    funext fun ω ↦ by rw [pow_succ', sq_abs]]
  refine hcs.trans ?_
  simp_rw [sq_abs, show ∀ ω, (D ω ^ 2) ^ 2 = D ω ^ 4 from fun _ ↦ by ring]
  rw [← Real.sqrt_mul h2_nn]
  have hprod : (∫ ω, D ω ^ 2 ∂P) * ∫ ω, D ω ^ 4 ∂P ≤
      (3 * σsq * M4) / (Fintype.card ι : ℝ) ^ 3 := by
    calc (∫ ω, D ω ^ 2 ∂P) * ∫ ω, D ω ^ 4 ∂P
          ≤ (σsq / (Fintype.card ι : ℝ)) * (3 * M4 / (Fintype.card ι : ℝ) ^ 2) :=
        mul_le_mul hD_sq_le (integral_sampleMean_sub_pow_four_le h_indep hL4 hmean hM4)
          (integral_nonneg fun _ ↦ by positivity) (by positivity)
      _ = (3 * σsq * M4) / (Fintype.card ι : ℝ) ^ 3 := by ring
  refine (Real.sqrt_le_sqrt hprod).trans_eq ?_
  rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow ((Fintype.card ι : ℝ) ^ 3),
    ← Real.rpow_natCast (Fintype.card ι : ℝ) 3, ← Real.rpow_mul hm_pos.le]
  norm_num

private lemma sampleVarOfMean_sq_le_sum_pow_four {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) (x : ι → ℝ) (μ : ℝ) :
    (sampleVarOfMean x) ^ 2 ≤
      (∑ j : ι, (x j - μ) ^ 4) / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) ^ 2) := by
  have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
    linarith
  have hsum_le : ∑ j : ι, (x j - sampleMean x) ^ 2 ≤ ∑ j : ι, (x j - μ) ^ 2 := by
    have hsum_c : ∑ j : ι, (x j - sampleMean x) = 0 := by
      simpa [centerVec_apply] using sum_centerVec x
    have hid : ∑ j : ι, (x j - μ) ^ 2 =
        ∑ j : ι, (x j - sampleMean x) ^ 2 + (Fintype.card ι : ℝ) * (sampleMean x - μ) ^ 2 := by
      have hexp : ∀ j : ι, (x j - μ) ^ 2 = (x j - sampleMean x) ^ 2 +
          2 * (sampleMean x - μ) * (x j - sampleMean x) + (sampleMean x - μ) ^ 2 := fun _ ↦ by
        ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_c, mul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith [show 0 ≤ (Fintype.card ι : ℝ) * (sampleMean x - μ) ^ 2 by positivity]
  rw [sampleVarOfMean_eq_sum_div, div_pow]
  have h2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_le 2
  have hcs : (∑ j : ι, (x j - μ) ^ 2) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ j : ι, (x j - μ) ^ 4 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι))
      (f := fun j ↦ (x j - μ) ^ 2)
    rw [Finset.card_univ] at h
    refine h.trans_eq ?_; congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
  calc (∑ j : ι, (x j - sampleMean x) ^ 2) ^ 2 /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) ^ 2
        ≤ ((Fintype.card ι : ℝ) * ∑ j : ι, (x j - μ) ^ 4) /
          ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) ^ 2 :=
      div_le_div_of_nonneg_right (h2.trans hcs) (by positivity)
    _ = (∑ j : ι, (x j - μ) ^ 4) /
          ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) ^ 2) := by
      field_simp [hm_pos.ne', hm1_pos.ne']

private lemma memLp_sampleVarOfMean_two {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ι → Ω → ℝ} (hcard : 2 ≤ Fintype.card ι)
    (hL4 : ∀ j, MemLp (X j) 4 P) (μX : ℝ) :
    MemLp (fun ω ↦ sampleVarOfMean (fun j ↦ X j ω)) 2 P := by
  have hV_aem : AEStronglyMeasurable (fun ω ↦ sampleVarOfMean (fun j ↦ X j ω)) P :=
    (measurable_sampleVarOfMean.comp_aemeasurable (aemeasurable_pi_iff.mpr fun j ↦
      (hL4 j).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hV_aem).2 ?_
  have hint_dom : Integrable (fun ω ↦ (∑ j : ι, (X j ω - μX) ^ 4) /
      ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) ^ 2)) P :=
    (integrable_finsetSum Finset.univ fun j _ ↦
      integrable_pow_of_memLp (k := 4) (by norm_num) ((hL4 j).sub (memLp_const μX))).div_const _
  refine hint_dom.mono' (hV_aem.pow 2) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sampleVarOfMean_sq_le_sum_pow_four hcard (fun j ↦ X j ω) μX

/-- Second-moment bound for `sampleVarOfMean` in terms of the fourth central moment `M4`. -/
theorem integral_sampleVarOfMean_sq_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {μX M4 : ℝ}
    (hcard : 2 ≤ Fintype.card ι) (hL4 : ∀ j, MemLp (X j) 4 P)
    (hM4 : ∀ j, ∫ ω, (X j ω - μX) ^ 4 ∂P ≤ M4) :
    ∫ ω, (sampleVarOfMean (fun j ↦ X j ω)) ^ 2 ∂P ≤
      M4 / ((Fintype.card ι : ℝ) - 1) ^ 2 := by
  have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
    linarith
  have hint4 : ∀ j, Integrable (fun ω ↦ (X j ω - μX) ^ 4) P := fun j ↦
    integrable_pow_of_memLp (k := 4) (by norm_num) ((hL4 j).sub (memLp_const μX))
  have hint_rhs : Integrable (fun ω ↦ (∑ j : ι, (X j ω - μX) ^ 4) /
      ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) ^ 2)) P :=
    (integrable_finsetSum Finset.univ fun j _ ↦ hint4 j).div_const _
  have hint_lhs : Integrable (fun ω ↦ (sampleVarOfMean (fun j ↦ X j ω)) ^ 2) P :=
    (memLp_sampleVarOfMean_two hcard hL4 μX).integrable_sq
  have hsum_le : ∑ j : ι, ∫ ω, (X j ω - μX) ^ 4 ∂P ≤ (Fintype.card ι : ℝ) * M4 :=
    (Finset.sum_le_sum fun j _ ↦ hM4 j).trans_eq (by simp)
  calc ∫ ω, (sampleVarOfMean (fun j ↦ X j ω)) ^ 2 ∂P
        ≤ ∫ ω, (∑ j : ι, (X j ω - μX) ^ 4) /
            ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) ^ 2) ∂P :=
      integral_mono hint_lhs hint_rhs fun ω ↦ sampleVarOfMean_sq_le_sum_pow_four hcard _ μX
    _ = (∑ j : ι, ∫ ω, (X j ω - μX) ^ 4 ∂P) /
          ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) ^ 2) := by
      rw [integral_div, integral_finsetSum _ fun j _ ↦ hint4 j]
    _ ≤ ((Fintype.card ι : ℝ) * M4) /
          ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) ^ 2) :=
      div_le_div_of_nonneg_right hsum_le (by positivity)
    _ = M4 / ((Fintype.card ι : ℝ) - 1) ^ 2 := by field_simp [hm_pos.ne', hm1_pos.ne']

/-- Order-`m⁻²` second-moment bound for `sampleVarOfMean` when `|ι| ≥ 2`. -/
theorem integral_sampleVarOfMean_sq_le_four_div {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {μX M4 : ℝ}
    (hcard : 2 ≤ Fintype.card ι) (hL4 : ∀ j, MemLp (X j) 4 P)
    (hM4 : ∀ j, ∫ ω, (X j ω - μX) ^ 4 ∂P ≤ M4) :
    ∫ ω, (sampleVarOfMean (fun j ↦ X j ω)) ^ 2 ∂P ≤ 4 * M4 / (Fintype.card ι : ℝ) ^ 2 := by
  have hbase := integral_sampleVarOfMean_sq_le hcard hL4 hM4
  have j₀ : ι := (Fintype.card_pos_iff.mp (by omega)).some
  have hM4_nn : 0 ≤ M4 := (integral_nonneg fun _ ↦ by positivity).trans (hM4 j₀)
  have hm2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hm1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by linarith
  have hden : (Fintype.card ι : ℝ) ^ 2 ≤ 4 * ((Fintype.card ι : ℝ) - 1) ^ 2 := by nlinarith
  refine hbase.trans ?_; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

/-- Exact covariance identity between `sampleMean - μX` and `sampleVarOfMean` for independent `L³`
random variables with common mean `μX`. -/
theorem integral_sub_sampleMean_mul_sampleVarOfMean_eq {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {μX : ℝ}
    (hcard : 2 ≤ Fintype.card ι) (h_indep : iIndepFun X P)
    (hL3 : ∀ j, MemLp (X j) 3 P) (hmean : ∀ j, ∫ ω, X j ω ∂P = μX) :
    ∫ ω, (sampleMean (fun j ↦ X j ω) - μX) * sampleVarOfMean (fun j ↦ X j ω) ∂P =
      (∑ j : ι, ∫ ω, (X j ω - μX) ^ 3 ∂P) / (Fintype.card ι : ℝ) ^ 3 := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hm1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
    linarith
  let Y : ι → Ω → ℝ := fun j ω ↦ X j ω - μX
  have hY_indep := iIndepFun_sub_const h_indep μX
  have hY_L3 : ∀ j, MemLp (Y j) 3 P := fun j ↦ (hL3 j).sub (memLp_const μX)
  have hY_mean : ∀ j, ∫ ω, Y j ω ∂P = 0 :=
    fun j ↦ integral_sub_const_eq_zero ((hL3 j).integrable (by norm_num)) (hmean j)
  let Ybar : Ω → ℝ := fun ω ↦ sampleMean (fun j ↦ Y j ω)
  have hYbar_eq : ∀ ω, Ybar ω = sampleMean (fun j ↦ X j ω) - μX := fun ω ↦ by
    simpa only [Ybar, sampleMean_apply, Y] using
      (sampleMean_sub_eq_sum_div (fun j ↦ X j ω) μX).symm
  have hV_eq : ∀ ω, sampleVarOfMean (fun j ↦ X j ω) =
      ((∑ j : ι, Y j ω ^ 2) - (Fintype.card ι : ℝ) * Ybar ω ^ 2) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) := fun ω ↦ by
    have hshift := sampleVarOfMean_add_const (fun j ↦ X j ω) (-μX)
    have hY_sample : (fun j ↦ X j ω + -μX) = fun j ↦ Y j ω :=
      funext fun _ ↦ (sub_eq_add_neg _ _).symm
    rw [← hshift, hY_sample, sampleVarOfMean_eq_sum_div]; congr 1
    change ∑ j : ι, (Y j ω - Ybar ω) ^ 2 = _
    have hsum_y : ∑ j : ι, Y j ω = (Fintype.card ι : ℝ) * Ybar ω := by
      simp [Ybar, sampleMean_apply, mul_div_cancel₀ _ hm_pos.ne']
    have hexp : ∀ j : ι, (Y j ω - Ybar ω) ^ 2 = Y j ω ^ 2 - 2 * Ybar ω * Y j ω + Ybar ω ^ 2 :=
      fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_y,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hYbar3_int := integrable_pow_of_memLp (k := 3) (by norm_num)
    ((memLp_sampleMean_sub hL3 μX).ae_eq (Eventually.of_forall fun ω ↦ (hYbar_eq ω).symm))
  have hterm_eq : ∀ j : ι, Integrable (fun ω ↦ Ybar ω * Y j ω ^ 2) P ∧
      ∫ ω, Ybar ω * Y j ω ^ 2 ∂P = (∫ ω, Y j ω ^ 3 ∂P) / (Fintype.card ι : ℝ) := fun j ↦ by
    let S : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.univ.erase j, Y i ω
    have hS1 : Integrable (fun ω ↦ S ω ^ 1) P := by
      simpa [S] using integrable_finsetSum (Finset.univ.erase j) fun i _ ↦
        (hY_L3 i).integrable (by norm_num)
    have hS_mean : ∫ ω, S ω ^ 1 ∂P = 0 := by
      simp only [pow_one, S]
      rw [integral_finsetSum _ fun i _ ↦ (hY_L3 i).integrable (by norm_num)]
      exact Finset.sum_eq_zero fun i _ ↦ hY_mean i
    have hInd : IndepFun S (Y j) P :=
      (hY_indep.indepFun_finsetSum_of_notMem₀
        (fun i ↦ (hY_L3 i).aestronglyMeasurable.aemeasurable)
        (Finset.notMem_erase j Finset.univ)).congr
        (Eventually.of_forall fun ω ↦ by rw [Finset.sum_apply]) EventuallyEq.rfl
    have hYj2_int := integrable_pow_of_memLp (k := 2) (by norm_num)
      ((hY_L3 j).mono_exponent (by norm_num))
    have hYj3_int := integrable_pow_of_memLp (k := 3) (by norm_num) (hY_L3 j)
    obtain ⟨hSY2_int, hSY2_eq⟩ := indepFun_pow_mul_pow_eq_zero 1 2 hInd hS1 hYj2_int
      (Or.inl hS_mean)
    simp only [pow_one] at hSY2_int hSY2_eq
    have hdecomp : (fun ω ↦ Ybar ω * Y j ω ^ 2) =
        fun ω ↦ (Y j ω ^ 3 + S ω * Y j ω ^ 2) / (Fintype.card ι : ℝ) := by
      ext ω
      have hsplit : ∑ i : ι, Y i ω = Y j ω + S ω :=
        (Finset.add_sum_erase Finset.univ (fun i ↦ Y i ω) (Finset.mem_univ j)).symm
      simp only [Ybar, sampleMean_apply, hsplit]; ring
    refine ⟨by rw [hdecomp]; exact (hYj3_int.add hSY2_int).div_const _, by
      rw [hdecomp, integral_div, integral_add hYj3_int hSY2_int, hSY2_eq, add_zero]⟩
  have hsum_int : Integrable (fun ω ↦ ∑ j : ι, Ybar ω * Y j ω ^ 2) P :=
    integrable_finsetSum Finset.univ fun j _ ↦ (hterm_eq j).1
  have hrew : (fun ω ↦ (sampleMean (fun j ↦ X j ω) - μX) * sampleVarOfMean (fun j ↦ X j ω)) =
      fun ω ↦ ((∑ j : ι, Ybar ω * Y j ω ^ 2) - (Fintype.card ι : ℝ) * Ybar ω ^ 3) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) := by
    ext ω; rw [← hYbar_eq ω, hV_eq ω, mul_div_assoc', mul_sub, Finset.mul_sum]; ring
  rw [hrew, integral_div, integral_sub hsum_int (hYbar3_int.const_mul _),
    integral_finsetSum _ fun j _ ↦ (hterm_eq j).1, integral_const_mul]
  have hsum_eq : ∑ j : ι, ∫ ω, Ybar ω * Y j ω ^ 2 ∂P =
      (∑ j : ι, ∫ ω, Y j ω ^ 3 ∂P) / (Fintype.card ι : ℝ) := by
    simp_rw [fun j ↦ (hterm_eq j).2, Finset.sum_div]
  have hcube_eq : ∫ ω, Ybar ω ^ 3 ∂P =
      (∑ j : ι, ∫ ω, Y j ω ^ 3 ∂P) / (Fintype.card ι : ℝ) ^ 3 := by
    simpa only [hYbar_eq] using integral_sampleMean_sub_pow_three_eq h_indep hL3 hmean
  rw [hsum_eq, hcube_eq]; field_simp [hm_pos.ne', hm1_pos.ne']; ring

end HigherMoments

/-! ### 3. Second-order delta-method bias expansion and correction -/

section DeltaMethodBias

/-- Second-order delta-method bias-corrected estimator
$T(\bar{x}) - \frac{1}{2} T''(\bar{x})\,\widehat{V}(\bar{x})$. -/
@[expose] noncomputable def deltaMethodBiasCorrected {ι : Type*} [Fintype ι] (T T'' : ℝ → ℝ)
    (x : ι → ℝ) : ℝ :=
  T (sampleMean x) - (1 / 2 : ℝ) * T'' (sampleMean x) * sampleVarOfMean x

/-- Unapplied definitional unfolding of `ProbabilityTheory.deltaMethodBiasCorrected`. -/
lemma deltaMethodBiasCorrected_def {ι : Type*} [Fintype ι] (T T'' : ℝ → ℝ) :
    (deltaMethodBiasCorrected T T'' : (ι → ℝ) → ℝ) =
      fun x ↦ T (sampleMean x) - (1 / 2 : ℝ) * T'' (sampleMean x) * sampleVarOfMean x := rfl

/-- Pointwise evaluation of `ProbabilityTheory.deltaMethodBiasCorrected`. -/
@[simp, grind =]
lemma deltaMethodBiasCorrected_apply {ι : Type*} [Fintype ι] (T T'' : ℝ → ℝ) (x : ι → ℝ) :
    deltaMethodBiasCorrected T T'' x =
      T (sampleMean x) - (1 / 2 : ℝ) * T'' (sampleMean x) * sampleVarOfMean x := rfl

private lemma iteratedDerivWithin_add_nat (k m : ℕ) (f : ℝ → ℝ) (I : Set ℝ) :
    iteratedDerivWithin k (iteratedDerivWithin m f I) I = iteratedDerivWithin (k + m) f I := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedDerivWithin_succ, ih, Nat.succ_add, iteratedDerivWithin_succ]

private lemma contDiffOn_iteratedDerivWithin_of_add {I : Set ℝ} (hU : UniqueDiffOn ℝ I)
    {f : ℝ → ℝ} {m r : ℕ} (hf : ContDiffOn ℝ (m + r : ℕ) f I) :
    ContDiffOn ℝ r (iteratedDerivWithin m f I) I := by
  rw [contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hU]
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [iteratedDerivWithin_add_nat]
    exact hf.continuousOn_iteratedDerivWithin (by norm_cast; omega) hU
  · rw [iteratedDerivWithin_add_nat]
    exact hf.differentiableOn_iteratedDerivWithin (by norm_cast; omega) hU

private lemma iteratedDerivWithin_subset_eq {I J : Set ℝ} {k n : ℕ} (hIJ : J ⊆ I)
    (hUJ : UniqueDiffOn ℝ J) (hUI : UniqueDiffOn ℝ I) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ n f I) (hkn : k ≤ n) {x : ℝ} (hx : x ∈ J) :
    iteratedDerivWithin k f J x = iteratedDerivWithin k f I x := by
  have h := iteratedFDerivWithin_subset (n := k) hIJ hUJ hUI (hf.of_le (by norm_cast)) hx
  simpa only [iteratedDerivWithin_eq_iteratedFDerivWithin] using
    congrArg (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ℝ) ℝ ↦ L fun _ ↦ 1) h

private lemma abs_sub_taylor_sum_le {I : Set ℝ} (hI : Convex ℝ I) (hU : UniqueDiffOn ℝ I)
    {f : ℝ → ℝ} {n : ℕ} (hf : ContDiffOn ℝ (n + 1 : ℕ) f I) {M μ y : ℝ}
    (hμ : μ ∈ I) (hy : y ∈ I) (hM : ∀ z ∈ I, |iteratedDerivWithin (n + 1) f I z| ≤ M) :
    |f y - ∑ k ∈ Finset.range (n + 1),
        iteratedDerivWithin k f I μ * (y - μ) ^ k / (Nat.factorial k : ℝ)| ≤
      M * |y - μ| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
  rcases eq_or_ne μ y with rfl | hne
  · simp [Finset.sum_range_succ']
  have hsub : uIcc μ y ⊆ I := hI.ordConnected.uIcc_subset hμ hy
  have hUxy : UniqueDiffOn ℝ (uIcc μ y) := uniqueDiffOn_uIcc hne
  have hf_uIcc : ContDiffOn ℝ (n + 1 : ℕ) f (uIcc μ y) := hf.mono hsub
  have hf_n : ContDiffOn ℝ n f (uIcc μ y) := hf_uIcc.of_le (by norm_cast; exact Nat.le_succ n)
  have hf'_n : DifferentiableOn ℝ (iteratedDerivWithin n f (uIcc μ y)) (uIoo μ y) :=
    (hf_uIcc.differentiableOn_iteratedDerivWithin (by norm_cast; exact Nat.lt_succ_self n)
      hUxy).mono Ioo_subset_Icc_self
  obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange hne hf_n hf'_n
  have hpoly : taylorWithinEval f n (uIcc μ y) μ y = ∑ k ∈ Finset.range (n + 1),
      iteratedDerivWithin k f I μ * (y - μ) ^ k / (Nat.factorial k : ℝ) := by
    rw [taylor_within_apply]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n + 1 := by rw [Finset.mem_range] at hk; omega
    rw [smul_eq_mul, iteratedDerivWithin_subset_eq hsub hUxy hU hf hk_le left_mem_uIcc]; ring
  rw [hpoly] at hrem
  rw [hrem, iteratedDerivWithin_subset_eq hsub hUxy hU hf le_rfl (Ioo_subset_Icc_self hx'),
    abs_div, abs_mul, abs_pow, Nat.abs_cast]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hM x' (hsub (Ioo_subset_Icc_self hx'))) (by positivity))
    (Nat.cast_nonneg _)

private lemma abs_sub_taylor_one_le {I : Set ℝ} (hI : Convex ℝ I) (hU : UniqueDiffOn ℝ I)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f I) {M2 μ y : ℝ} (hμ : μ ∈ I) (hy : y ∈ I)
    (hM2 : ∀ z ∈ I, |iteratedDerivWithin 2 f I z| ≤ M2) :
    |f y - (f μ + iteratedDerivWithin 1 f I μ * (y - μ))| ≤ M2 * (y - μ) ^ 2 / 2 := by
  have h := abs_sub_taylor_sum_le hI hU hf hμ hy hM2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iteratedDerivWithin_zero,
    pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one, pow_one, Nat.factorial_one] at h
  rwa [show (Nat.factorial (1 + 1) : ℝ) = 2 by norm_num, sq_abs] at h

/-- Second-order Taylor remainder bound on an arbitrary convex set `I ⊆ ℝ` with unique
derivatives, valid for both `y < μ` and `μ ≤ y`. -/
private theorem abs_sub_taylor_two_le {I : Set ℝ} (hI : Convex ℝ I) (hU : UniqueDiffOn ℝ I)
    {T : ℝ → ℝ} (hT : ContDiffOn ℝ 3 T I) {M3 μ y : ℝ} (hμ : μ ∈ I) (hy : y ∈ I)
    (hM3 : ∀ z ∈ I, |iteratedDerivWithin 3 T I z| ≤ M3) :
    |T y - (T μ + iteratedDerivWithin 1 T I μ * (y - μ) +
      (1 / 2 : ℝ) * iteratedDerivWithin 2 T I μ * (y - μ) ^ 2)| ≤ M3 * |y - μ| ^ 3 / 6 := by
  have h := abs_sub_taylor_sum_le hI hU hT hμ hy hM3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iteratedDerivWithin_zero,
    pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one, pow_one,
    Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h
  rw [show (Nat.factorial (2 + 1) : ℝ) = 6 by norm_num] at h; convert h using 3; ring

private lemma abs_sub_taylor_three_le {I : Set ℝ} (hI : Convex ℝ I) (hU : UniqueDiffOn ℝ I)
    {T : ℝ → ℝ} (hT : ContDiffOn ℝ 4 T I) {K4 μ y : ℝ} (hμ : μ ∈ I) (hy : y ∈ I)
    (hK4 : ∀ z ∈ I, |iteratedDerivWithin 4 T I z| ≤ K4) :
    |T y - (T μ + iteratedDerivWithin 1 T I μ * (y - μ) +
      (1 / 2 : ℝ) * iteratedDerivWithin 2 T I μ * (y - μ) ^ 2 +
      (1 / 6 : ℝ) * iteratedDerivWithin 3 T I μ * (y - μ) ^ 3)| ≤ K4 * (y - μ) ^ 4 / 24 := by
  have h := abs_sub_taylor_sum_le hI hU hT hμ hy hK4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iteratedDerivWithin_zero,
    pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one, pow_one,
    Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h
  rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num,
    show (Nat.factorial (3 + 1) : ℝ) = 24 by norm_num,
    show |y - μ| ^ 4 = (y - μ) ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
    at h
  convert h using 3; ring

private lemma aestronglyMeasurable_comp_continuousOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {I : Set ℝ} (hIc : IsClosed I) {f : ℝ → ℝ} (hf : ContinuousOn f I)
    {g : Ω → ℝ} (hg : AEMeasurable g P) (hmem : ∀ᵐ ω ∂P, g ω ∈ I) :
    AEStronglyMeasurable (fun ω ↦ f (g ω)) P := by
  classical
  let f₀ : ℝ → ℝ := Set.piecewise I f (fun _ ↦ 0)
  have hf₀_meas : Measurable f₀ := by
    refine measurable_of_isOpen fun t ht ↦ ?_
    obtain ⟨u, hu_open, hu⟩ := continuousOn_iff'.mp hf t ht
    rw [Set.piecewise_preimage, Set.ite, hu]
    exact (hu_open.measurableSet.inter hIc.measurableSet).union
      ((measurable_const ht.measurableSet).diff hIc.measurableSet)
  refine (hf₀_meas.comp_aemeasurable hg).aestronglyMeasurable.congr ?_
  filter_upwards [hmem] with ω hω; simp [f₀, Set.piecewise_eq_of_mem _ _ _ hω]

private lemma ae_sampleMean_mem_convex {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {P : Measure Ω} {I : Set ℝ} (hI : Convex ℝ I) {X : ι → Ω → ℝ}
    (hmem : ∀ j, ∀ᵐ ω ∂P, X j ω ∈ I) : ∀ᵐ ω ∂P, sampleMean (fun j ↦ X j ω) ∈ I := by
  filter_upwards [ae_all_iff.mpr hmem] with ω hω
  have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : sampleMean (fun j ↦ X j ω) =
      ∑ j ∈ (Finset.univ : Finset ι), (Fintype.card ι : ℝ)⁻¹ • X j ω := by
    simp [sampleMean_apply, Finset.mul_sum, div_eq_inv_mul]
  rw [hsum]; refine hI.sum_mem (fun _ _ ↦ by positivity) ?_ (fun j _ ↦ hω j)
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hm_pos.ne']

private lemma integrable_comp_sampleMean_of_contDiff {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {I : Set ℝ}
    (hIc : IsClosed I) (hI : Convex ℝ I) (hU : UniqueDiffOn ℝ I) {T : ℝ → ℝ} {n : ℕ}
    (hT : ContDiffOn ℝ (n + 1 : ℕ) T I) {M : ℝ}
    (hM : ∀ z ∈ I, |iteratedDerivWithin (n + 1) T I z| ≤ M) {X : ι → Ω → ℝ}
    (hmem : ∀ j, ∀ᵐ ω ∂P, X j ω ∈ I) {μX : ℝ} (hμX : μX ∈ I)
    (hLp : ∀ j, MemLp (X j) (n + 1 : ℕ) P) :
    Integrable (fun ω ↦ T (sampleMean (fun j ↦ X j ω))) P := by
  have hD_Lp := memLp_sampleMean_sub hLp μX
  have hbar_aem : AEMeasurable (fun ω ↦ sampleMean (fun j ↦ X j ω)) P := by
    simpa [sub_add_cancel] using hD_Lp.aestronglyMeasurable.aemeasurable.add_const μX
  have hbar_mem := ae_sampleMean_mem_convex hI hmem
  have hT_meas := aestronglyMeasurable_comp_continuousOn hIc hT.continuousOn hbar_aem hbar_mem
  have hpow_int : ∀ k ≤ n + 1, Integrable (fun ω ↦ |sampleMean (fun j ↦ X j ω) - μX| ^ k) P :=
    fun k hk ↦ by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · simpa [abs_pow] using (hD_Lp.mono_exponent (by exact_mod_cast hk)).integrable_norm_pow hk0
  have hdom : Integrable (fun ω ↦ (∑ k ∈ Finset.range (n + 1),
        (|iteratedDerivWithin k T I μX| / (Nat.factorial k : ℝ)) *
          |sampleMean (fun j ↦ X j ω) - μX| ^ k) +
      (M / (Nat.factorial (n + 1) : ℝ)) * |sampleMean (fun j ↦ X j ω) - μX| ^ (n + 1)) P :=
    ((integrable_finsetSum (Finset.range (n + 1)) fun k hk ↦
      (hpow_int k (by rw [Finset.mem_range] at hk; omega)).const_mul _)).add
      ((hpow_int (n + 1) le_rfl).const_mul _)
  refine hdom.mono' hT_meas ?_
  filter_upwards [hbar_mem] with ω hω
  set y : ℝ := sampleMean (fun j ↦ X j ω)
  have hb := abs_sub_taylor_sum_le hI hU hT hμX hω hM
  set p := ∑ k ∈ Finset.range (n + 1),
    iteratedDerivWithin k T I μX * (y - μX) ^ k / (Nat.factorial k : ℝ)
  have htri : |T y| ≤ |T y - p| + |p| := by
    calc |T y| = |(T y - p) + p| := by ring_nf
      _ ≤ |T y - p| + |p| := abs_add_le _ _
  have hpoly : |p| ≤ ∑ k ∈ Finset.range (n + 1),
      (|iteratedDerivWithin k T I μX| / (Nat.factorial k : ℝ)) * |y - μX| ^ k := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_div, abs_mul, abs_pow, Nat.abs_cast]; exact le_of_eq (by ring)
  rw [Real.norm_eq_abs]; change |T y| ≤ _
  linarith [show M * |y - μX| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) =
    (M / (Nat.factorial (n + 1) : ℝ)) * |y - μX| ^ (n + 1) by ring]

/-- Order-`m⁻¹` uncorrected delta-method bias bound for `C²` transformations of the sample mean of
i.i.d. `L²` random variables. -/
theorem abs_integral_comp_sampleMean_sub_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {I : Set ℝ}
    (hIc : IsClosed I) (hI : Convex ℝ I) (hU : UniqueDiffOn ℝ I) {T : ℝ → ℝ}
    (hT : ContDiffOn ℝ 2 T I) {M2 : ℝ} (hM2 : ∀ z ∈ I, |iteratedDerivWithin 2 T I z| ≤ M2)
    {X : ι → Ω → ℝ} (i₀ : ι) (h_indep : iIndepFun X P)
    (h_ident : ∀ i, IdentDistrib (X i) (X i₀) P P) (hL2 : MemLp (X i₀) 2 P)
    (hmem : ∀ j, ∀ᵐ ω ∂P, X j ω ∈ I) :
    |(∫ ω, T (sampleMean (fun j ↦ X j ω)) ∂P) - T (∫ ω, X i₀ ω ∂P)| ≤
      M2 * variance (X i₀) P / (2 * (Fintype.card ι : ℝ)) := by
  have hL2' : ∀ j, MemLp (X j) 2 P := fun j ↦ (h_ident j).symm.memLp_snd hL2
  have hmean_eq : ∀ j, ∫ ω, X j ω ∂P = ∫ ω, X i₀ ω ∂P := fun j ↦ (h_ident j).integral_eq
  set μX : ℝ := ∫ ω, X i₀ ω ∂P
  have hμX_mem : μX ∈ I := hI.integral_mem hIc (hmem i₀) (hL2.integrable one_le_two)
  have hbar_L2 := memLp_sampleMean_sub hL2' μX
  have hD1_int := hbar_L2.integrable one_le_two
  have hD2_int := integrable_pow_of_memLp (k := 2) (by norm_num) hbar_L2
  have hT_int := integrable_comp_sampleMean_of_contDiff hIc hI hU hT hM2 hmem hμX_mem hL2'
  have hD1_eq := integral_sampleMean_sub_eq_zero (fun j ↦ (hL2' j).integrable one_le_two) hmean_eq
  have hlin_int : Integrable
      (fun ω ↦ T μX + iteratedDerivWithin 1 T I μX * (sampleMean (fun j ↦ X j ω) - μX)) P :=
    int_add (integrable_const _) (hD1_int.const_mul _)
  have hlin_eq : ∫ ω, (T μX + iteratedDerivWithin 1 T I μX *
      (sampleMean (fun j ↦ X j ω) - μX)) ∂P = T μX := by
    rw [integral_add (integrable_const _) (hD1_int.const_mul _), integral_const_mul, hD1_eq,
      mul_zero, add_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [← hlin_eq, ← integral_sub hT_int hlin_int]
  calc |∫ ω, (T (sampleMean (fun j ↦ X j ω)) -
        (T μX + iteratedDerivWithin 1 T I μX * (sampleMean (fun j ↦ X j ω) - μX))) ∂P|
        ≤ ∫ ω, |T (sampleMean (fun j ↦ X j ω)) - (T μX + iteratedDerivWithin 1 T I μX *
            (sampleMean (fun j ↦ X j ω) - μX))| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, M2 * (sampleMean (fun j ↦ X j ω) - μX) ^ 2 / 2 ∂P := by
      refine integral_mono_ae (hT_int.sub hlin_int).abs ((hD2_int.const_mul M2).div_const 2) ?_
      filter_upwards [ae_sampleMean_mem_convex hI hmem] with ω hω
      exact abs_sub_taylor_one_le hI hU hT hμX_mem hω hM2
    _ = M2 * (∫ ω, (sampleMean (fun j ↦ X j ω) - μX) ^ 2 ∂P) / 2 := by
      rw [integral_div, integral_const_mul]
    _ = M2 * variance (X i₀) P / (2 * (Fintype.card ι : ℝ)) := by
      rw [integral_sampleMean_sub_sq_eq i₀ h_indep h_ident hL2]; ring

private lemma integral_pow_four_iid_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} {i₀ : ι} (h_ident : ∀ i, IdentDistrib (X i) (X i₀) P P) {M4 : ℝ}
    (hM4 : ∫ ω, (X i₀ ω - ∫ ω', X i₀ ω' ∂P) ^ 4 ∂P ≤ M4) :
    ∀ j, ∫ ω, (X j ω - ∫ ω', X i₀ ω' ∂P) ^ 4 ∂P ≤ M4 := fun j ↦ by
  rw [(((h_ident j).sub_const _).pow (n := 4)).integral_eq]; exact hM4

private lemma integral_taylor_poly_two_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (i₀ : ι)
    (h_indep : iIndepFun X P) (h_ident : ∀ i, IdentDistrib (X i) (X i₀) P P)
    (hL2 : MemLp (X i₀) 2 P) (a b c : ℝ) :
    Integrable (fun ω ↦ (a + b * (sampleMean (fun j ↦ X j ω) - ∫ ω', X i₀ ω' ∂P)) +
        c * (sampleMean (fun j ↦ X j ω) - ∫ ω', X i₀ ω' ∂P) ^ 2) P ∧
      ∫ ω, (a + b * (sampleMean (fun j ↦ X j ω) - ∫ ω', X i₀ ω' ∂P)) +
          c * (sampleMean (fun j ↦ X j ω) - ∫ ω', X i₀ ω' ∂P) ^ 2 ∂P =
        a + c * (variance (X i₀) P / (Fintype.card ι : ℝ)) := by
  have hL2' : ∀ j, MemLp (X j) 2 P := fun j ↦ (h_ident j).symm.memLp_snd hL2
  have hD_L2 := memLp_sampleMean_sub hL2' (∫ ω', X i₀ ω' ∂P)
  have hD1 := hD_L2.integrable one_le_two
  have hD2 := integrable_pow_of_memLp (k := 2) (by norm_num) hD_L2
  refine ⟨int_add (int_add (integrable_const a) (hD1.const_mul b)) (hD2.const_mul c), ?_⟩
  rw [integral_add (int_add (integrable_const a) (hD1.const_mul b)) (hD2.const_mul c),
    integral_add (integrable_const a) (hD1.const_mul b), integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_sampleMean_sub_eq_zero (fun j ↦ (hL2' j).integrable one_le_two)
      (fun j ↦ (h_ident j).integral_eq),
    integral_sampleMean_sub_sq_eq i₀ h_indep h_ident hL2]; ring

/-- Order-`m⁻³/²` second-order Taylor bias expansion for `C³` transformations of the sample mean
of i.i.d. `L⁴` random variables. -/
theorem abs_integral_comp_sampleMean_sub_taylor_le {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {I : Set ℝ}
    (hIc : IsClosed I) (hI : Convex ℝ I) (hU : UniqueDiffOn ℝ I) {T : ℝ → ℝ}
    (hT : ContDiffOn ℝ 3 T I) {M3 : ℝ} (hM3 : ∀ z ∈ I, |iteratedDerivWithin 3 T I z| ≤ M3)
    {X : ι → Ω → ℝ} (i₀ : ι) (h_indep : iIndepFun X P)
    (h_ident : ∀ i, IdentDistrib (X i) (X i₀) P P) (hL4 : MemLp (X i₀) 4 P)
    (hmem : ∀ j, ∀ᵐ ω ∂P, X j ω ∈ I) {M4 : ℝ}
    (hM4 : ∫ ω, (X i₀ ω - ∫ ω', X i₀ ω' ∂P) ^ 4 ∂P ≤ M4) :
    |(∫ ω, T (sampleMean (fun j ↦ X j ω)) ∂P) -
        (T (∫ ω, X i₀ ω ∂P) + (1 / 2 : ℝ) * iteratedDerivWithin 2 T I (∫ ω, X i₀ ω ∂P) *
            variance (X i₀) P / (Fintype.card ι : ℝ))| ≤
      M3 * Real.sqrt (3 * variance (X i₀) P * M4) / (6 * (Fintype.card ι : ℝ) ^ (3 / 2 : ℝ)) := by
  have hL4' : ∀ j, MemLp (X j) 4 P := fun j ↦ (h_ident j).symm.memLp_snd hL4
  set μX : ℝ := ∫ ω, X i₀ ω ∂P
  have hμX_mem : μX ∈ I := hI.integral_mem hIc (hmem i₀) (hL4.integrable (by norm_num))
  have hD_L4 := memLp_sampleMean_sub hL4' μX
  have hD3_abs_int : Integrable (fun ω ↦ |sampleMean (fun j ↦ X j ω) - μX| ^ 3) P := by
    simpa [abs_pow] using
      (hD_L4.mono_exponent (by norm_num : (3 : ℝ≥0∞) ≤ 4)).integrable_norm_pow (by norm_num)
  have hT_int := integrable_comp_sampleMean_of_contDiff hIc hI hU hT hM3 hmem hμX_mem
    (fun j ↦ (hL4' j).mono_exponent (by norm_num))
  obtain ⟨hpoly_int, hpoly_eq⟩ := integral_taylor_poly_two_eq i₀ h_indep h_ident
    (hL4.mono_exponent (by norm_num)) (T μX) (iteratedDerivWithin 1 T I μX)
    ((1 / 2 : ℝ) * iteratedDerivWithin 2 T I μX)
  rw [show T μX + (1 / 2 : ℝ) * iteratedDerivWithin 2 T I μX * variance (X i₀) P /
      (Fintype.card ι : ℝ) = T μX + (1 / 2 : ℝ) * iteratedDerivWithin 2 T I μX *
        (variance (X i₀) P / (Fintype.card ι : ℝ)) by ring,
    ← hpoly_eq, ← integral_sub hT_int hpoly_int]
  have h3_le := integral_abs_sampleMean_sub_pow_three_le h_indep hL4'
    (fun j ↦ (h_ident j).integral_eq) (fun j ↦ (h_ident j).variance_eq.le)
    (integral_pow_four_iid_le h_ident hM4)
  have hM3_nn : 0 ≤ M3 := (abs_nonneg _).trans (hM3 μX hμX_mem)
  calc |∫ ω, (T (sampleMean (fun j ↦ X j ω)) - ((T μX + iteratedDerivWithin 1 T I μX *
        (sampleMean (fun j ↦ X j ω) - μX)) + (1 / 2 : ℝ) * iteratedDerivWithin 2 T I μX *
        (sampleMean (fun j ↦ X j ω) - μX) ^ 2)) ∂P|
        ≤ ∫ ω, |T (sampleMean (fun j ↦ X j ω)) - ((T μX + iteratedDerivWithin 1 T I μX *
            (sampleMean (fun j ↦ X j ω) - μX)) + (1 / 2 : ℝ) * iteratedDerivWithin 2 T I μX *
            (sampleMean (fun j ↦ X j ω) - μX) ^ 2)| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, M3 * |sampleMean (fun j ↦ X j ω) - μX| ^ 3 / 6 ∂P := by
      refine integral_mono_ae (hT_int.sub hpoly_int).abs ((hD3_abs_int.const_mul M3).div_const 6)
        ?_
      filter_upwards [ae_sampleMean_mem_convex hI hmem] with ω hω
      simpa only [add_assoc] using abs_sub_taylor_two_le hI hU hT hμX_mem hω hM3
    _ = (M3 / 6) * ∫ ω, |sampleMean (fun j ↦ X j ω) - μX| ^ 3 ∂P := by
      rw [integral_div, integral_const_mul]; ring
    _ ≤ (M3 / 6) * (Real.sqrt (3 * variance (X i₀) P * M4) / (Fintype.card ι : ℝ) ^ (3 / 2 : ℝ))
      := mul_le_mul_of_nonneg_left h3_le (by positivity)
    _ = M3 * Real.sqrt (3 * variance (X i₀) P * M4) /
          (6 * (Fintype.card ι : ℝ) ^ (3 / 2 : ℝ)) := by ring

private lemma integrable_comp_mul_sampleVarOfMean {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {I : Set ℝ}
    (hIc : IsClosed I) (hI : Convex ℝ I) {g : ℝ → ℝ} (hg : ContinuousOn g I)
    {X : ι → Ω → ℝ} (hcard : 2 ≤ Fintype.card ι) (hL4 : ∀ j, MemLp (X j) 4 P)
    (hmem : ∀ j, ∀ᵐ ω ∂P, X j ω ∈ I) (μX c0 c1 c2 : ℝ)
    (hbound : ∀ y ∈ I, |g y| ≤ c0 + c1 * |y - μX| + c2 * (y - μX) ^ 2) :
    Integrable (fun ω ↦ g (sampleMean (fun j ↦ X j ω)) * sampleVarOfMean (fun j ↦ X j ω)) P := by
  have hD_L4 := memLp_sampleMean_sub hL4 μX
  have hV_L2 := memLp_sampleVarOfMean_two hcard hL4 μX
  have hbar_aem : AEMeasurable (fun ω ↦ sampleMean (fun j ↦ X j ω)) P := by
    simpa [sub_add_cancel] using hD_L4.aestronglyMeasurable.aemeasurable.add_const μX
  have hV_aem : AEStronglyMeasurable (fun ω ↦ sampleVarOfMean (fun j ↦ X j ω)) P :=
    (measurable_sampleVarOfMean.comp_aemeasurable (aemeasurable_pi_iff.mpr fun j ↦
      (hL4 j).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  have hbar_mem := ae_sampleMean_mem_convex hI hmem
  have hgV_meas := (aestronglyMeasurable_comp_continuousOn hIc hg hbar_aem hbar_mem).mul hV_aem
  have hV_int := hV_L2.integrable one_le_two
  have hDV_int := (memLp_abs_two (hD_L4.mono_exponent (by norm_num))).integrable_mul hV_L2
  have hD2V_int := (memLp_sq_of_memLp_four hD_L4).integrable_mul hV_L2
  refine (int_add (int_add (hV_int.const_mul c0) (hDV_int.const_mul c1))
      (hD2V_int.const_mul c2)).mono' hgV_meas ?_
  filter_upwards [hbar_mem] with ω hω
  have hVnn : 0 ≤ sampleVarOfMean (fun j ↦ X j ω) := sampleVarOfMean_nonneg _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hVnn]
  have hle := mul_le_mul_of_nonneg_right (hbound _ hω) hVnn
  change _ ≤ c0 * sampleVarOfMean (fun j ↦ X j ω) +
      c1 * (|sampleMean (fun j ↦ X j ω) - μX| * sampleVarOfMean (fun j ↦ X j ω)) +
      c2 * ((sampleMean (fun j ↦ X j ω) - μX) ^ 2 * sampleVarOfMean (fun j ↦ X j ω))
  linarith

private lemma sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma integral_abs_sub_mul_sampleVarOfMean_le {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] (hcard : 2 ≤ Fintype.card ι)
    {X : ι → Ω → ℝ} (i₀ : ι) (h_indep : iIndepFun X P)
    (h_ident : ∀ i, IdentDistrib (X i) (X i₀) P P) (hL4 : ∀ j, MemLp (X j) 4 P) {M4 : ℝ}
    (hM4 : ∫ ω, (X i₀ ω - ∫ ω', X i₀ ω' ∂P) ^ 4 ∂P ≤ M4) :
    ∫ ω, |sampleMean (fun j ↦ X j ω) - ∫ ω', X i₀ ω' ∂P| *
        sampleVarOfMean (fun j ↦ X j ω) ∂P ≤
      2 * Real.sqrt (variance (X i₀) P * M4) / (Fintype.card ι : ℝ) ^ (3 / 2 : ℝ) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  set μX : ℝ := ∫ ω, X i₀ ω ∂P
  have hcs := integral_mul_le_sqrt_mul_sqrt (Eventually.of_forall fun _ ↦ abs_nonneg _)
    (Eventually.of_forall fun _ ↦ sampleVarOfMean_nonneg _)
    (memLp_abs_two ((memLp_sampleMean_sub hL4 μX).mono_exponent (by norm_num)))
    (memLp_sampleVarOfMean_two hcard hL4 μX)
  have hD2_eq := integral_sampleMean_sub_sq_eq i₀ h_indep h_ident
    ((hL4 i₀).mono_exponent (by norm_num))
  have hV_sq_le := integral_sampleVarOfMean_sq_le_four_div hcard hL4
    (integral_pow_four_iid_le h_ident hM4)
  have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hM4_nn : 0 ≤ M4 := (integral_nonneg fun _ ↦ by positivity).trans hM4
  have hvar_nn : 0 ≤ variance (X i₀) P := variance_nonneg _ _
  simp_rw [sq_abs] at hcs; rw [hD2_eq] at hcs
  refine hcs.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hV_sq_le)
    (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [← Real.sqrt_mul (by positivity),
    show (variance (X i₀) P / (Fintype.card ι : ℝ)) * (4 * M4 / (Fintype.card ι : ℝ) ^ 2) =
      4 * (variance (X i₀) P * M4) / (Fintype.card ι : ℝ) ^ 3 by ring,
    Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), sqrt_four,
    Real.sqrt_eq_rpow ((Fintype.card ι : ℝ) ^ 3),
    ← Real.rpow_natCast (Fintype.card ι : ℝ) 3, ← Real.rpow_mul hm_pos.le]
  norm_num

private lemma integral_sub_sq_mul_sampleVarOfMean_le {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] (hcard : 2 ≤ Fintype.card ι)
    {X : ι → Ω → ℝ} (i₀ : ι) (h_indep : iIndepFun X P)
    (h_ident : ∀ i, IdentDistrib (X i) (X i₀) P P) (hL4 : ∀ j, MemLp (X j) 4 P) {M4 : ℝ}
    (hM4 : ∫ ω, (X i₀ ω - ∫ ω', X i₀ ω' ∂P) ^ 4 ∂P ≤ M4) :
    ∫ ω, (sampleMean (fun j ↦ X j ω) - ∫ ω', X i₀ ω' ∂P) ^ 2 *
        sampleVarOfMean (fun j ↦ X j ω) ∂P ≤
      2 * Real.sqrt 3 * M4 / (Fintype.card ι : ℝ) ^ 2 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  set μX : ℝ := ∫ ω, X i₀ ω ∂P
  have hcs := integral_mul_le_sqrt_mul_sqrt (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall fun _ ↦ sampleVarOfMean_nonneg _)
    (memLp_sq_of_memLp_four (memLp_sampleMean_sub hL4 μX))
    (memLp_sampleVarOfMean_two hcard hL4 μX)
  have hM4' := integral_pow_four_iid_le h_ident hM4
  have hD4_le := integral_sampleMean_sub_pow_four_le h_indep hL4
    (fun j ↦ (h_ident j).integral_eq) hM4'
  have hV_sq_le := integral_sampleVarOfMean_sq_le_four_div hcard hL4 hM4'
  have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hM4_nn : 0 ≤ M4 := (integral_nonneg fun _ ↦ by positivity).trans hM4
  simp_rw [show ∀ ω, ((sampleMean (fun j ↦ X j ω) - μX) ^ 2) ^ 2 =
    (sampleMean (fun j ↦ X j ω) - μX) ^ 4 from fun _ ↦ by ring] at hcs
  refine hcs.trans ((mul_le_mul (Real.sqrt_le_sqrt hD4_le) (Real.sqrt_le_sqrt hV_sq_le)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity), Real.sqrt_sq hm_pos.le,
    Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num), sqrt_four]
  calc Real.sqrt 3 * Real.sqrt M4 / (Fintype.card ι : ℝ) *
        (2 * Real.sqrt M4 / (Fintype.card ι : ℝ))
        = 2 * Real.sqrt 3 * (Real.sqrt M4 * Real.sqrt M4) / (Fintype.card ι : ℝ) ^ 2 := by ring
    _ = 2 * Real.sqrt 3 * M4 / (Fintype.card ι : ℝ) ^ 2 := by rw [Real.mul_self_sqrt hM4_nn]

/-- Order-`m⁻³/²` bias bound for the second-order bias-corrected estimator
`deltaMethodBiasCorrected` under `C³` regularity. -/
theorem abs_integral_deltaMethodBiasCorrected_sub_le {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] {I : Set ℝ}
    (hcard : 2 ≤ Fintype.card ι) (hIc : IsClosed I) (hI : Convex ℝ I) (hU : UniqueDiffOn ℝ I)
    {T : ℝ → ℝ} (hT : ContDiffOn ℝ 3 T I) {M3 : ℝ}
    (hM3 : ∀ z ∈ I, |iteratedDerivWithin 3 T I z| ≤ M3)
    {X : ι → Ω → ℝ} (i₀ : ι) (h_indep : iIndepFun X P)
    (h_ident : ∀ i, IdentDistrib (X i) (X i₀) P P) (hL4 : MemLp (X i₀) 4 P)
    (hmem : ∀ j, ∀ᵐ ω ∂P, X j ω ∈ I) {M4 : ℝ}
    (hM4 : ∫ ω, (X i₀ ω - ∫ ω', X i₀ ω' ∂P) ^ 4 ∂P ≤ M4) :
    |(∫ ω, deltaMethodBiasCorrected T (iteratedDerivWithin 2 T I)
          (fun j ↦ X j ω) ∂P) - T (∫ ω, X i₀ ω ∂P)| ≤
      M3 * Real.sqrt (variance (X i₀) P * M4) * (Real.sqrt 3 / 6 + 1) /
        (Fintype.card ι : ℝ) ^ (3 / 2 : ℝ) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hL4' : ∀ j, MemLp (X j) 4 P := fun j ↦ (h_ident j).symm.memLp_snd hL4
  have hL2 : MemLp (X i₀) 2 P := hL4.mono_exponent (by norm_num)
  set μX : ℝ := ∫ ω, X i₀ ω ∂P
  set T'' : ℝ → ℝ := iteratedDerivWithin 2 T I
  have hμX_mem : μX ∈ I := hI.integral_mem hIc (hmem i₀) (hL4.integrable (by norm_num))
  have hbar_mem := ae_sampleMean_mem_convex hI hmem
  have hV_L2 := memLp_sampleVarOfMean_two hcard hL4' μX
  have hT''_C1 : ContDiffOn ℝ 1 T'' I :=
    contDiffOn_iteratedDerivWithin_of_add hU (by simpa using hT)
  have hT''_lip : ∀ y ∈ I, |T'' y - T'' μX| ≤ M3 * |y - μX| := fun y hy ↦ by
    have h := abs_sub_taylor_sum_le hI hU hT''_C1 hμX_mem hy fun z hz ↦ by
      change |iteratedDerivWithin 1 (iteratedDerivWithin 2 T I) I z| ≤ M3
      rw [iteratedDerivWithin_add_nat]; exact hM3 z hz
    simpa [T''] using h
  have hT_int := integrable_comp_sampleMean_of_contDiff hIc hI hU hT hM3 hmem hμX_mem
    (fun j ↦ (hL4' j).mono_exponent (by norm_num))
  have hT''V_int := integrable_comp_mul_sampleVarOfMean hIc hI hT''_C1.continuousOn hcard hL4'
    hmem μX |T'' μX| M3 0 fun y hy ↦ by
      have h1 := abs_sub_le (T'' y) (T'' μX) 0
      simp only [sub_zero] at h1; linarith [hT''_lip y hy]
  have hDV_int := (memLp_abs_two ((memLp_sampleMean_sub hL4' μX).mono_exponent
    (by norm_num))).integrable_mul hV_L2
  have hV_mean : ∫ ω, sampleVarOfMean (fun j ↦ X j ω) ∂P =
      variance (X i₀) P / (Fintype.card ι : ℝ) := by
    rw [integral_sampleVarOfMean_eq_variance_sampleMean hcard i₀ h_indep h_ident hL2,
      variance_sampleMean_eq_div i₀ h_indep h_ident hL2]
  have hsub_eq : (fun ω ↦ (T'' (sampleMean (fun j ↦ X j ω)) - T'' μX) *
      sampleVarOfMean (fun j ↦ X j ω)) =
      fun ω ↦ T'' (sampleMean (fun j ↦ X j ω)) * sampleVarOfMean (fun j ↦ X j ω) -
        T'' μX * sampleVarOfMean (fun j ↦ X j ω) := funext fun _ ↦ by ring
  have hsub_int : Integrable (fun ω ↦ (T'' (sampleMean (fun j ↦ X j ω)) - T'' μX) *
      sampleVarOfMean (fun j ↦ X j ω)) P := by
    rw [hsub_eq]; exact hT''V_int.sub ((hV_L2.integrable one_le_two).const_mul _)
  have hcorr_eq :
      (∫ ω, deltaMethodBiasCorrected T T'' (fun j ↦ X j ω) ∂P) - T μX =
        ((∫ ω, T (sampleMean (fun j ↦ X j ω)) ∂P) -
          (T μX + (1 / 2 : ℝ) * T'' μX * variance (X i₀) P / (Fintype.card ι : ℝ))) -
        (1 / 2 : ℝ) * ∫ ω, (T'' (sampleMean (fun j ↦ X j ω)) - T'' μX) *
          sampleVarOfMean (fun j ↦ X j ω) ∂P := by
    have hdiff : ∫ ω, (T'' (sampleMean (fun j ↦ X j ω)) - T'' μX) *
        sampleVarOfMean (fun j ↦ X j ω) ∂P =
        (∫ ω, T'' (sampleMean (fun j ↦ X j ω)) * sampleVarOfMean (fun j ↦ X j ω) ∂P) -
          T'' μX * variance (X i₀) P / (Fintype.card ι : ℝ) := by
      rw [hsub_eq, integral_sub hT''V_int ((hV_L2.integrable one_le_two).const_mul _),
        integral_const_mul, hV_mean]; ring
    simp_rw [deltaMethodBiasCorrected_apply, mul_assoc]
    rw [integral_sub hT_int (hT''V_int.const_mul (1 / 2 : ℝ)), integral_const_mul, hdiff]; ring
  have hrem1 := abs_integral_comp_sampleMean_sub_taylor_le hIc hI hU hT hM3 i₀ h_indep h_ident
    hL4 hmem hM4
  have hDV_le := integral_abs_sub_mul_sampleVarOfMean_le hcard i₀ h_indep h_ident hL4' hM4
  have hM3_nn : 0 ≤ M3 := (abs_nonneg _).trans (hM3 μX hμX_mem)
  have hrem2 : |(1 / 2 : ℝ) * ∫ ω, (T'' (sampleMean (fun j ↦ X j ω)) - T'' μX) *
      sampleVarOfMean (fun j ↦ X j ω) ∂P| ≤
      M3 * Real.sqrt (variance (X i₀) P * M4) / (Fintype.card ι : ℝ) ^ (3 / 2 : ℝ) := by
    rw [abs_mul, abs_of_pos (by norm_num)]
    calc (1 / 2 : ℝ) * |∫ ω, (T'' (sampleMean (fun j ↦ X j ω)) - T'' μX) *
          sampleVarOfMean (fun j ↦ X j ω) ∂P|
          ≤ (1 / 2 : ℝ) * ∫ ω, |(T'' (sampleMean (fun j ↦ X j ω)) - T'' μX) *
              sampleVarOfMean (fun j ↦ X j ω)| ∂P :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ∫ ω, M3 *
            (|sampleMean (fun j ↦ X j ω) - μX| * sampleVarOfMean (fun j ↦ X j ω)) ∂P := by
        refine mul_le_mul_of_nonneg_left
          (integral_mono_ae hsub_int.abs (hDV_int.const_mul M3) ?_) (by norm_num)
        filter_upwards [hbar_mem] with ω hω
        have hVnn : 0 ≤ sampleVarOfMean (fun j ↦ X j ω) := sampleVarOfMean_nonneg _
        rw [abs_mul, abs_of_nonneg hVnn]
        linarith [mul_le_mul_of_nonneg_right (hT''_lip _ hω) hVnn]
      _ = (1 / 2 : ℝ) * M3 * ∫ ω, |sampleMean (fun j ↦ X j ω) - μX| *
            sampleVarOfMean (fun j ↦ X j ω) ∂P := by rw [integral_const_mul]; ring
      _ ≤ (1 / 2 : ℝ) * M3 *
            (2 * Real.sqrt (variance (X i₀) P * M4) / (Fintype.card ι : ℝ) ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hDV_le (by positivity)
      _ = M3 * Real.sqrt (variance (X i₀) P * M4) / (Fintype.card ι : ℝ) ^ (3 / 2 : ℝ) := by ring
  rw [hcorr_eq]
  have htri := abs_sub ((∫ ω, T (sampleMean (fun j ↦ X j ω)) ∂P) -
    (T μX + (1 / 2 : ℝ) * T'' μX * variance (X i₀) P / (Fintype.card ι : ℝ)))
    ((1 / 2 : ℝ) * ∫ ω, (T'' (sampleMean (fun j ↦ X j ω)) - T'' μX) *
      sampleVarOfMean (fun j ↦ X j ω) ∂P)
  rw [show Real.sqrt (3 * variance (X i₀) P * M4) =
    Real.sqrt 3 * Real.sqrt (variance (X i₀) P * M4) by
      rw [mul_assoc, Real.sqrt_mul (by norm_num)]] at hrem1
  linarith [show M3 * (Real.sqrt 3 * Real.sqrt (variance (X i₀) P * M4)) /
      (6 * (Fintype.card ι : ℝ) ^ (3 / 2 : ℝ)) +
      M3 * Real.sqrt (variance (X i₀) P * M4) / (Fintype.card ι : ℝ) ^ (3 / 2 : ℝ) =
      M3 * Real.sqrt (variance (X i₀) P * M4) * (Real.sqrt 3 / 6 + 1) /
        (Fintype.card ι : ℝ) ^ (3 / 2 : ℝ) by ring]

private lemma abs_integral_pow_three_le_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : MemLp Z 4 P) (hmean : ∫ ω, Z ω ∂P = 0)
    {M4 : ℝ} (hM4 : ∫ ω, Z ω ^ 4 ∂P ≤ M4) :
    |∫ ω, Z ω ^ 3 ∂P| ≤ Real.sqrt (variance Z P * M4) := by
  have hZ2 := hZ.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hcs := integral_mul_le_sqrt_mul_sqrt (Eventually.of_forall fun _ ↦ abs_nonneg _)
    (Eventually.of_forall fun _ ↦ sq_nonneg _) (memLp_abs_two hZ2) (memLp_sq_of_memLp_four hZ)
  have hv := variance_eq_integral hZ2.aemeasurable
  rw [hmean] at hv; simp only [sub_zero] at hv
  simp_rw [sq_abs, show ∀ ω, (Z ω ^ 2) ^ 2 = Z ω ^ 4 from fun _ ↦ by ring] at hcs
  rw [← hv] at hcs
  calc |∫ ω, Z ω ^ 3 ∂P| ≤ ∫ ω, |Z ω ^ 3| ∂P := abs_integral_le_integral_abs
    _ = ∫ ω, |Z ω| ^ 3 ∂P := by simp_rw [abs_pow]
    _ = ∫ ω, |Z ω| * Z ω ^ 2 ∂P := by congr 1; ext ω; rw [pow_succ', sq_abs]
    _ ≤ Real.sqrt (variance Z P) * Real.sqrt (∫ ω, Z ω ^ 4 ∂P) := hcs
    _ ≤ Real.sqrt (variance Z P) * Real.sqrt M4 :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hM4) (Real.sqrt_nonneg _)
    _ = Real.sqrt (variance Z P * M4) := (Real.sqrt_mul (variance_nonneg Z P) M4).symm

/-- Order-`m⁻²` bias bound for the second-order bias-corrected estimator
`deltaMethodBiasCorrected` under `C⁴` regularity. -/
theorem abs_integral_deltaMethodBiasCorrected_sub_le_of_contDiff_four {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] {I : Set ℝ}
    (hcard : 2 ≤ Fintype.card ι) (hIc : IsClosed I) (hI : Convex ℝ I) (hU : UniqueDiffOn ℝ I)
    {T : ℝ → ℝ} (hT : ContDiffOn ℝ 4 T I) {K3 K4 : ℝ}
    (hK3 : ∀ z ∈ I, |iteratedDerivWithin 3 T I z| ≤ K3)
    (hK4 : ∀ z ∈ I, |iteratedDerivWithin 4 T I z| ≤ K4)
    {X : ι → Ω → ℝ} (i₀ : ι) (h_indep : iIndepFun X P)
    (h_ident : ∀ i, IdentDistrib (X i) (X i₀) P P) (hL4 : MemLp (X i₀) 4 P)
    (hmem : ∀ j, ∀ᵐ ω ∂P, X j ω ∈ I) {M4 : ℝ}
    (hM4 : ∫ ω, (X i₀ ω - ∫ ω', X i₀ ω' ∂P) ^ 4 ∂P ≤ M4) :
    |(∫ ω, deltaMethodBiasCorrected T (iteratedDerivWithin 2 T I)
          (fun j ↦ X j ω) ∂P) - T (∫ ω, X i₀ ω ∂P)| ≤
      ((1 / 3 : ℝ) * K3 * Real.sqrt (variance (X i₀) P * M4) +
        (1 / 8 + Real.sqrt 3 / 2) * K4 * M4) / (Fintype.card ι : ℝ) ^ 2 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hL4' : ∀ j, MemLp (X j) 4 P := fun j ↦ (h_ident j).symm.memLp_snd hL4
  have hL3' : ∀ j, MemLp (X j) 3 P := fun j ↦ (hL4' j).mono_exponent (by norm_num)
  have hL2 : MemLp (X i₀) 2 P := hL4.mono_exponent (by norm_num)
  have hmean_eq : ∀ j, ∫ ω, X j ω ∂P = ∫ ω, X i₀ ω ∂P := fun j ↦ (h_ident j).integral_eq
  set μX : ℝ := ∫ ω, X i₀ ω ∂P
  set T' : ℝ → ℝ := iteratedDerivWithin 1 T I
  set T'' : ℝ → ℝ := iteratedDerivWithin 2 T I
  set T''' : ℝ → ℝ := iteratedDerivWithin 3 T I
  have hμX_mem : μX ∈ I := hI.integral_mem hIc (hmem i₀) (hL4.integrable (by norm_num))
  have hbar_mem := ae_sampleMean_mem_convex hI hmem
  have hD_L4 := memLp_sampleMean_sub hL4' μX
  have hD_L2 := hD_L4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hV_L2 := memLp_sampleVarOfMean_two hcard hL4' μX
  have hD3_int := integrable_pow_of_memLp (k := 3) (by norm_num)
    (hD_L4.mono_exponent (by norm_num))
  have hD4_int := integrable_pow_of_memLp (k := 4) (by norm_num) hD_L4
  have hT''_C2 : ContDiffOn ℝ 2 T'' I :=
    contDiffOn_iteratedDerivWithin_of_add hU (by simpa using hT)
  have hT''_rem : ∀ y ∈ I, |T'' y - (T'' μX + T''' μX * (y - μX))| ≤ K4 * (y - μX) ^ 2 / 2 :=
    fun y hy ↦ by
      have hid1 : iteratedDerivWithin 1 T'' I μX = T''' μX := by
        change iteratedDerivWithin 1 (iteratedDerivWithin 2 T I) I μX = _
        rw [iteratedDerivWithin_add_nat]
      rw [← hid1]; refine abs_sub_taylor_one_le hI hU hT''_C2 hμX_mem hy fun z hz ↦ ?_
      change |iteratedDerivWithin 2 (iteratedDerivWithin 2 T I) I z| ≤ K4
      rw [iteratedDerivWithin_add_nat]; exact hK4 z hz
  have hT_int := integrable_comp_sampleMean_of_contDiff hIc hI hU hT hK4 hmem hμX_mem hL4'
  have hT''V_int := integrable_comp_mul_sampleVarOfMean hIc hI hT''_C2.continuousOn hcard hL4'
    hmem μX |T'' μX| |T''' μX| (K4 / 2) fun y hy ↦ by
      have h1 := abs_sub_le (T'' y) (T'' μX + T''' μX * (y - μX)) 0
      have ha := abs_add_le (T'' μX) (T''' μX * (y - μX))
      rw [abs_mul] at ha; simp only [sub_zero] at h1; linarith [hT''_rem y hy]
  have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hV_mean : ∫ ω, sampleVarOfMean (fun j ↦ X j ω) ∂P =
      variance (X i₀) P / (Fintype.card ι : ℝ) := by
    rw [integral_sampleVarOfMean_eq_variance_sampleMean hcard i₀ h_indep h_ident hL2,
      variance_sampleMean_eq_div i₀ h_indep h_ident hL2]
  have hsum3 : ∑ j : ι, ∫ ω, (X j ω - μX) ^ 3 ∂P =
      (Fintype.card ι : ℝ) * ∫ ω, (X i₀ ω - μX) ^ 3 ∂P := by
    simp [fun j ↦ (((h_ident j).sub_const μX).pow (n := 3)).integral_eq]
  have hD3_eq : ∫ ω, (sampleMean (fun j ↦ X j ω) - μX) ^ 3 ∂P =
      (∫ ω, (X i₀ ω - μX) ^ 3 ∂P) / (Fintype.card ι : ℝ) ^ 2 := by
    rw [integral_sampleMean_sub_pow_three_eq h_indep hL3' hmean_eq, hsum3]
    field_simp [hm_pos.ne']
  have hDV_eq : ∫ ω, (sampleMean (fun j ↦ X j ω) - μX) * sampleVarOfMean (fun j ↦ X j ω) ∂P =
      (∫ ω, (X i₀ ω - μX) ^ 3 ∂P) / (Fintype.card ι : ℝ) ^ 2 := by
    rw [integral_sub_sampleMean_mul_sampleVarOfMean_eq hcard h_indep hL3' hmean_eq, hsum3]
    field_simp [hm_pos.ne']
  obtain ⟨hP1a_int, hP1a_eq⟩ := integral_taylor_poly_two_eq i₀ h_indep h_ident hL2 (T μX)
    (T' μX) ((1 / 2 : ℝ) * T'' μX)
  let P1 : Ω → ℝ := fun ω ↦ ((T μX + T' μX * (sampleMean (fun j ↦ X j ω) - μX)) +
    (1 / 2 : ℝ) * T'' μX * (sampleMean (fun j ↦ X j ω) - μX) ^ 2) +
    (1 / 6 : ℝ) * T''' μX * (sampleMean (fun j ↦ X j ω) - μX) ^ 3
  let P2 : Ω → ℝ := fun ω ↦ T'' μX * sampleVarOfMean (fun j ↦ X j ω) +
    T''' μX * ((sampleMean (fun j ↦ X j ω) - μX) * sampleVarOfMean (fun j ↦ X j ω))
  have hP1_int : Integrable P1 P := int_add hP1a_int (hD3_int.const_mul ((1 / 6 : ℝ) * T''' μX))
  have hP2_int : Integrable P2 P :=
    int_add ((hV_L2.integrable one_le_two).const_mul _) ((hD_L2.integrable_mul hV_L2).const_mul _)
  have hR1_int : Integrable (fun ω ↦ T (sampleMean (fun j ↦ X j ω)) - P1 ω) P :=
    hT_int.sub hP1_int
  have hR2_int : Integrable (fun ω ↦
      T'' (sampleMean (fun j ↦ X j ω)) * sampleVarOfMean (fun j ↦ X j ω) - P2 ω) P :=
    hT''V_int.sub hP2_int
  have hP1_eq : ∫ ω, P1 ω ∂P = T μX + (1 / 2 : ℝ) * T'' μX * (variance (X i₀) P /
      (Fintype.card ι : ℝ)) + (1 / 6 : ℝ) * T''' μX *
      ((∫ ω, (X i₀ ω - μX) ^ 3 ∂P) / (Fintype.card ι : ℝ) ^ 2) := by
    dsimp only [P1]
    rw [integral_add hP1a_int (hD3_int.const_mul _), hP1a_eq, integral_const_mul, hD3_eq]
  have hP2_eq : ∫ ω, P2 ω ∂P = T'' μX * (variance (X i₀) P / (Fintype.card ι : ℝ)) +
      T''' μX * ((∫ ω, (X i₀ ω - μX) ^ 3 ∂P) / (Fintype.card ι : ℝ) ^ 2) := by
    have hV_m : Integrable (fun ω ↦ T'' μX * sampleVarOfMean (fun j ↦ X j ω)) P :=
      (hV_L2.integrable one_le_two).const_mul _
    have hDV_m : Integrable (fun ω ↦
        T''' μX * ((sampleMean (fun j ↦ X j ω) - μX) * sampleVarOfMean (fun j ↦ X j ω))) P :=
      (hD_L2.integrable_mul hV_L2).const_mul _
    dsimp only [P2]
    rw [integral_add hV_m hDV_m, integral_const_mul, integral_const_mul, hV_mean, hDV_eq]
  have h1_sub : ∫ ω, T (sampleMean (fun j ↦ X j ω)) ∂P =
      (∫ ω, T (sampleMean (fun j ↦ X j ω)) - P1 ω ∂P) + ∫ ω, P1 ω ∂P :=
    eq_add_of_sub_eq (integral_sub hT_int hP1_int).symm
  have h2_sub : ∫ ω, T'' (sampleMean (fun j ↦ X j ω)) * sampleVarOfMean (fun j ↦ X j ω) ∂P =
      (∫ ω, T'' (sampleMean (fun j ↦ X j ω)) * sampleVarOfMean (fun j ↦ X j ω) - P2 ω ∂P) +
        ∫ ω, P2 ω ∂P := eq_add_of_sub_eq (integral_sub hT''V_int hP2_int).symm
  have hdecomp : (∫ ω, deltaMethodBiasCorrected T T'' (fun j ↦ X j ω) ∂P) - T μX =
      (-(1 / 3 : ℝ) * T''' μX * (∫ ω, (X i₀ ω - μX) ^ 3 ∂P) / (Fintype.card ι : ℝ) ^ 2) +
        (∫ ω, T (sampleMean (fun j ↦ X j ω)) - P1 ω ∂P) - (1 / 2 : ℝ) *
        (∫ ω, T'' (sampleMean (fun j ↦ X j ω)) * sampleVarOfMean (fun j ↦ X j ω) - P2 ω ∂P) := by
    simp_rw [deltaMethodBiasCorrected_apply, mul_assoc]
    rw [integral_sub hT_int (hT''V_int.const_mul (1 / 2 : ℝ)), integral_const_mul,
      h1_sub, h2_sub, hP1_eq, hP2_eq]; ring
  have h3_bound : |∫ ω, (X i₀ ω - μX) ^ 3 ∂P| ≤ Real.sqrt (variance (X i₀) P * M4) := by
    have hm0 := integral_sub_const_eq_zero (hL4.integrable (by norm_num)) (rfl : μX = μX)
    have hZ := abs_integral_pow_three_le_sqrt (hL4.sub (memLp_const μX)) hm0 hM4
    rwa [← variance_sub_const hL4.aestronglyMeasurable μX]
  have hD4_le := integral_sampleMean_sub_pow_four_le h_indep hL4' hmean_eq
    (integral_pow_four_iid_le h_ident hM4)
  have hK4_nn : 0 ≤ K4 := (abs_nonneg _).trans (hK4 μX hμX_mem)
  have hK3_nn : 0 ≤ K3 := (abs_nonneg _).trans (hK3 μX hμX_mem)
  have hR1_le : |∫ ω, T (sampleMean (fun j ↦ X j ω)) - P1 ω ∂P| ≤
      (1 / 8 : ℝ) * K4 * M4 / (Fintype.card ι : ℝ) ^ 2 :=
    calc |∫ ω, T (sampleMean (fun j ↦ X j ω)) - P1 ω ∂P|
          ≤ ∫ ω, |T (sampleMean (fun j ↦ X j ω)) - P1 ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, K4 * (sampleMean (fun j ↦ X j ω) - μX) ^ 4 / 24 ∂P := by
        refine integral_mono_ae hR1_int.abs ((hD4_int.const_mul K4).div_const 24) ?_
        filter_upwards [hbar_mem] with ω hω
        simpa only [P1, add_assoc] using abs_sub_taylor_three_le hI hU hT hμX_mem hω hK4
      _ = K4 * (∫ ω, (sampleMean (fun j ↦ X j ω) - μX) ^ 4 ∂P) / 24 := by
        rw [integral_div, integral_const_mul]
      _ ≤ K4 * (3 * M4 / (Fintype.card ι : ℝ) ^ 2) / 24 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD4_le hK4_nn) (by norm_num)
      _ = (1 / 8 : ℝ) * K4 * M4 / (Fintype.card ι : ℝ) ^ 2 := by ring
  have hD2V_le := integral_sub_sq_mul_sampleVarOfMean_le hcard i₀ h_indep h_ident hL4' hM4
  have hR2_le : (1 / 2 : ℝ) * |∫ ω, T'' (sampleMean (fun j ↦ X j ω)) *
      sampleVarOfMean (fun j ↦ X j ω) - P2 ω ∂P| ≤
      (Real.sqrt 3 / 2) * K4 * M4 / (Fintype.card ι : ℝ) ^ 2 := by
    have ha : |∫ ω, T'' (sampleMean (fun j ↦ X j ω)) * sampleVarOfMean (fun j ↦ X j ω) -
        P2 ω ∂P| ≤ (K4 / 2) * ∫ ω, (sampleMean (fun j ↦ X j ω) - μX) ^ 2 *
          sampleVarOfMean (fun j ↦ X j ω) ∂P := by
      calc |∫ ω, T'' (sampleMean (fun j ↦ X j ω)) * sampleVarOfMean (fun j ↦ X j ω) - P2 ω ∂P|
            ≤ ∫ ω, |T'' (sampleMean (fun j ↦ X j ω)) * sampleVarOfMean (fun j ↦ X j ω) -
                P2 ω| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ ω, (K4 / 2) * ((sampleMean (fun j ↦ X j ω) - μX) ^ 2 *
              sampleVarOfMean (fun j ↦ X j ω)) ∂P := by
          refine integral_mono_ae hR2_int.abs
            (((memLp_sq_of_memLp_four hD_L4).integrable_mul hV_L2).const_mul _) ?_
          filter_upwards [hbar_mem] with ω hω
          have hVnn : 0 ≤ sampleVarOfMean (fun j ↦ X j ω) := sampleVarOfMean_nonneg _
          rw [show T'' (sampleMean (fun j ↦ X j ω)) * sampleVarOfMean (fun j ↦ X j ω) - P2 ω =
              (T'' (sampleMean (fun j ↦ X j ω)) - (T'' μX + T''' μX *
                (sampleMean (fun j ↦ X j ω) - μX))) * sampleVarOfMean (fun j ↦ X j ω) from by
              simp only [P2]; ring, abs_mul, abs_of_nonneg hVnn]
          linarith [mul_le_mul_of_nonneg_right (hT''_rem _ hω) hVnn]
        _ = (K4 / 2) * ∫ ω, (sampleMean (fun j ↦ X j ω) - μX) ^ 2 *
              sampleVarOfMean (fun j ↦ X j ω) ∂P := integral_const_mul _ _
    refine (mul_le_mul_of_nonneg_left ha (by norm_num)).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD2V_le (by positivity))
      (by norm_num)).trans_eq (by ring)
  have hT'''_le : |-(1 / 3 : ℝ) * T''' μX * (∫ ω, (X i₀ ω - μX) ^ 3 ∂P) /
      (Fintype.card ι : ℝ) ^ 2| ≤
      (1 / 3 : ℝ) * K3 * Real.sqrt (variance (X i₀) P * M4) / (Fintype.card ι : ℝ) ^ 2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < (Fintype.card ι : ℝ) ^ 2), abs_mul, abs_mul,
      abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    exact div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left (hK3 μX hμX_mem)
      (by norm_num)) h3_bound (abs_nonneg _) (by positivity)) (by positivity)
  rw [hdecomp]
  have htri1 := abs_sub ((-(1 / 3 : ℝ) * T''' μX * (∫ ω, (X i₀ ω - μX) ^ 3 ∂P) /
    (Fintype.card ι : ℝ) ^ 2) + ∫ ω, T (sampleMean (fun j ↦ X j ω)) - P1 ω ∂P)
    ((1 / 2 : ℝ) * ∫ ω, T'' (sampleMean (fun j ↦ X j ω)) *
      sampleVarOfMean (fun j ↦ X j ω) - P2 ω ∂P)
  have htri2 := abs_add_le (-(1 / 3 : ℝ) * T''' μX * (∫ ω, (X i₀ ω - μX) ^ 3 ∂P) /
    (Fintype.card ι : ℝ) ^ 2) (∫ ω, T (sampleMean (fun j ↦ X j ω)) - P1 ω ∂P)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri1
  linarith [show (1 / 3 : ℝ) * K3 * Real.sqrt (variance (X i₀) P * M4) /
      (Fintype.card ι : ℝ) ^ 2 + (1 / 8 : ℝ) * K4 * M4 / (Fintype.card ι : ℝ) ^ 2 +
      (Real.sqrt 3 / 2) * K4 * M4 / (Fintype.card ι : ℝ) ^ 2 =
      ((1 / 3 : ℝ) * K3 * Real.sqrt (variance (X i₀) P * M4) +
        (1 / 8 + Real.sqrt 3 / 2) * K4 * M4) / (Fintype.card ι : ℝ) ^ 2 by ring]

end DeltaMethodBias

/-! ### 4. Convexity, Jensen upward inverse bias, and two-point witness -/

section JensenUpwardBias

private lemma strictConvexOn_rpow_neg_add_Ici {α lam0 : ℝ} (hα : 0 < α) (hlam : 0 < lam0) :
    StrictConvexOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ (x + lam0) ^ (-α)) := by
  have hIoi : StrictConvexOn ℝ (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ (-α)) := by
    refine strictConvexOn_of_deriv2_pos (convex_Ioi 0)
      (fun x (hx : 0 < x) ↦
        (Real.continuousAt_rpow_const x (-α) (Or.inl hx.ne')).continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Ioi] at hx; have hx0 : (x : ℝ) ≠ 0 := hx.ne'
    simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp,
      Function.comp_apply, Real.deriv_rpow_const', deriv_const_mul_field, Real.deriv_rpow_const]
    rw [← mul_assoc]
    exact mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (Real.rpow_pos_of_pos hx _)
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have h := hIoi.2 (show 0 < x + lam0 by linarith [mem_Ici.mp hx])
    (show 0 < y + lam0 by linarith [mem_Ici.mp hy]) (fun h ↦ hxy (by linarith)) ha hb hab
  simpa only [smul_eq_mul, show a * (x + lam0) + b * (y + lam0) =
    (a * x + b * y) + lam0 by linear_combination lam0 * hab] using h

private lemma integrable_rpow_neg_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {α lam0 : ℝ} (hα : 0 < α) (hlam : 0 < lam0)
    (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω) (hX_int : Integrable X P) :
    ContinuousOn (fun x : ℝ ↦ (x + lam0) ^ (-α)) (Ici 0) ∧
      Integrable (fun ω ↦ (X ω + lam0) ^ (-α)) P := by
  refine ⟨(continuousOn_id.add continuousOn_const).rpow_const fun x hx ↦ Or.inl ?_, ?_⟩
  · simp only [Pi.add_apply, id_eq]; linarith [mem_Ici.mp hx]
  · refine (integrable_const (lam0 ^ (-α))).mono'
      ((hX_int.aestronglyMeasurable.aemeasurable.add_const lam0).pow_const
        (-α)).aestronglyMeasurable ?_
    filter_upwards [hX_nonneg] with ω hω
    have hpos : 0 < X ω + lam0 := by linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
    exact Real.rpow_le_rpow_of_nonpos hlam (by linarith) (by linarith)

/-- Non-strict Jensen upward bias for negative powers `(x + λ₀) ^ (-α)` (`α > 0`, `λ₀ > 0`,
`X ≥ 0` a.e.). -/
theorem integral_rpow_neg_add_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {α lam0 : ℝ} (hα : 0 < α) (hlam : 0 < lam0)
    (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω) (hX_int : Integrable X P) :
    ((∫ ω, X ω ∂P) + lam0) ^ (-α) ≤ ∫ ω, (X ω + lam0) ^ (-α) ∂P := by
  rcases integrable_rpow_neg_add hα hlam hX_nonneg hX_int with ⟨hgc, hint⟩
  exact (strictConvexOn_rpow_neg_add_Ici hα hlam).convexOn.map_integral_le hgc isClosed_Ici
    hX_nonneg hX_int hint

/-- Strict Jensen upward bias for negative powers `(x + λ₀) ^ (-α)` whenever `Var[X; P] > 0`. -/
theorem integral_rpow_neg_add_strict_lt_of_variance_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {α lam0 : ℝ} (hα : 0 < α)
    (hlam : 0 < lam0) (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω) (hX_int : Integrable X P)
    (hvar : 0 < variance X P) :
    ((∫ ω, X ω ∂P) + lam0) ^ (-α) < ∫ ω, (X ω + lam0) ^ (-α) ∂P := by
  rcases integrable_rpow_neg_add hα hlam hX_nonneg hX_int with ⟨hgc, hint⟩
  have hstrict := (strictConvexOn_rpow_neg_add_Ici hα hlam).ae_eq_const_or_map_average_lt
    hgc isClosed_Ici hX_nonneg hX_int hint
  simp only [average_eq_integral] at hstrict
  refine hstrict.resolve_left fun hconst ↦ ?_
  have h0 : variance X P = 0 := by rw [variance_congr hconst]; simp [variance, evariance]
  linarith

/-- Non-strict Jensen upward bias for `(x + λ₀)⁻¹` (`λ₀ > 0`, `X ≥ 0` a.e.). -/
theorem integral_inv_add_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {lam0 : ℝ} (hlam : 0 < lam0)
    (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω) (hX_int : Integrable X P) :
    ((∫ ω, X ω ∂P) + lam0)⁻¹ ≤ ∫ ω, (X ω + lam0)⁻¹ ∂P := by
  simpa only [Real.rpow_neg_one] using
    integral_rpow_neg_add_ge (by norm_num : (0 : ℝ) < 1) hlam hX_nonneg hX_int

/-- Strict Jensen upward bias for `(x + λ₀)⁻¹` whenever `Var[X; P] > 0`. -/
theorem integral_inv_add_strict_lt_of_variance_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {lam0 : ℝ} (hlam : 0 < lam0)
    (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω) (hX_int : Integrable X P) (hvar : 0 < variance X P) :
    ((∫ ω, X ω ∂P) + lam0)⁻¹ < ∫ ω, (X ω + lam0)⁻¹ ∂P := by
  simpa only [Real.rpow_neg_one] using integral_rpow_neg_add_strict_lt_of_variance_pos
    (by norm_num : (0 : ℝ) < 1) hlam hX_nonneg hX_int hvar

/-- Explicit two-point witness on `{0.5, 1.5}` demonstrating strict Jensen upward inverse bias:
`E[p] = 1`, `E[1 / p] = 4 / 3`, and `(E[p])⁻¹ < E[1 / p]`. -/
theorem exists_twoPoint_inv_bias_strict :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (p : Ω → ℝ),
      (∀ ω, 0 < p ω) ∧ Integrable p P ∧ Integrable (fun ω ↦ (p ω)⁻¹) P ∧
      ∫ ω, p ω ∂P = 1 ∧ ∫ ω, (p ω)⁻¹ ∂P = 4 / 3 ∧ (∫ ω, p ω ∂P)⁻¹ < ∫ ω, (p ω)⁻¹ ∂P := by
  let P : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
  have hP : IsProbabilityMeasure P := ⟨by simp [P, ENNReal.inv_two_add_inv_two]⟩
  have hF0 : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
  have hF1 : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
  let p : Bool → ℝ := fun b ↦ if b then 3 / 2 else 1 / 2
  have hp_eq : ∫ ω, p ω ∂P = 1 := by
    dsimp only [P]; rw [integral_add_measure .of_finite .of_finite, integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]; norm_num [p]
  have hpinv_eq : ∫ ω, (p ω)⁻¹ ∂P = 4 / 3 := by
    dsimp only [P]; rw [integral_add_measure .of_finite .of_finite, integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]; norm_num [p]
  refine ⟨Bool, inferInstance, P, hP, p, ?_, .of_finite, .of_finite, hp_eq, hpinv_eq, ?_⟩
  · intro b; cases b <;> norm_num [p]
  · rw [hp_eq, hpinv_eq]; norm_num

end JensenUpwardBias

end ProbabilityTheory
