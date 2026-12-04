module

import Mathlib.Tactic
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.TraceForm
import Mathlib.Algebra.Lie.Matrix
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.Basic
public import PaperLib.Probability.RandomMatrix.WignerSemicircleRigidityCore1

/-!
# Wigner Semicircle Exterior Tails, Bulk Eigenvalue Rigidity, and GUE/GOE Invariance

Building on `PaperLib.Probability.RandomMatrix.WignerSemicircleRigidityCore1`, this module
formalizes three core components of random matrix theory for `m × m` GUE (complex Hermitian)
and GOE (real symmetric) ensembles under standard Lean axioms:

1. **Exterior spectral exclusion and extreme eigenvalue tail bounds**:
   The deterministic Stieltjes exterior spectral exclusion criterion
   `no_eigenvalue_in_interval_of_im_empiricalStieltjes_lt` and sub-Gaussian exponential exterior
   tail bounds for the largest, smallest, and maximum-modulus eigenvalues
   (`maxEigenvalue_exterior_tail_bound`, `extreme_eigenvalues_exterior_tail_bound`).
2. **Semicircle CDF, bulk eigenvalue rigidity, and Bernstein counting bounds**:
   The eigenvalue counting function `eigCount`, empirical and semicircle CDFs (`empCDF`,
   `semicircleCDF`), continuity/monotonicity/support/bulk growth bounds for `semicircleCDF`,
   deterministic and probabilistic bulk eigenvalue rigidity
   (`bulk_eigenvalue_rigidity_deterministic`, `bulk_eigenvalue_rigidity_prob_bound`), and
   Bernstein-type sub-gamma counting bounds (`bernstein_subgamma_tail_bound`,
   `eigCount_bernstein_tail_bound`).
3. **Haar/unitary invariance and the Killing form of `su(m)`**:
   Unitary and orthogonal invariance of GUE/GOE densities, uniqueness of left-invariant
   probability measures on `U(m)` as normalized Haar measure, the real Lie algebras `u(m)` and
   `su(m)`, explicit evaluation of the Killing form `B(X, Y) = 2 m Re Tr(X Y)`, negative
   definiteness, and `Ad`-invariance under `U(m)`.
-/

public section

namespace PaperLib.Probability.RandomMatrix.WignerSemicircleRigidity

open scoped BigOperators Matrix ComplexConjugate NNReal ENNReal
open MeasureTheory ProbabilityTheory Polynomial

/-! ## Section 1: Exterior Spectral Exclusion and Extreme Eigenvalue Tail Bounds -/

/-- Deterministic Stieltjes exterior spectral exclusion criterion:
if `Im s_m(E + iη) < (2 m η)⁻¹` for `η > 0`, then no eigenvalue lies in `[E - η, E + η]`. -/
lemma no_eigenvalue_in_interval_of_im_empiricalStieltjes_lt {m : ℕ} (hm : 0 < m)
    (lam : Fin m → ℝ) {E η : ℝ} (hη : 0 < η)
    (him : (empiricalStieltjes lam (Complex.mk E η)).im < (2 * (m : ℝ) * η)⁻¹) :
    ∀ i : Fin m, η < |lam i - E| := by
  intro i
  by_contra h
  push Not at h
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsq : (lam i - E) ^ 2 ≤ η ^ 2 := by
    have h1 : |lam i - E| ^ 2 ≤ η ^ 2 := by gcongr
    simpa [sq_abs] using h1
  have hterm : (2 * η)⁻¹ ≤ η / ((lam i - E) ^ 2 + η ^ 2) := by
    have hden_pos : 0 < (lam i - E) ^ 2 + η ^ 2 := by positivity
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hden_pos]
    nlinarith
  have him_eq : (empiricalStieltjes lam (Complex.mk E η)).im =
      (m : ℝ)⁻¹ * ∑ j : Fin m, η / ((lam j - E) ^ 2 + η ^ 2) :=
    im_empiricalStieltjes_eq lam (Complex.mk E η)
  have hsum : η / ((lam i - E) ^ 2 + η ^ 2) ≤
      ∑ j : Fin m, η / ((lam j - E) ^ 2 + η ^ 2) :=
    Finset.single_le_sum (f := fun j => η / ((lam j - E) ^ 2 + η ^ 2))
      (fun j _ => by positivity) (Finset.mem_univ i)
  have hle : (2 * (m : ℝ) * η)⁻¹ ≤ (empiricalStieltjes lam (Complex.mk E η)).im := by
    rw [him_eq]
    have h1 : (m : ℝ)⁻¹ * (2 * η)⁻¹ ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, η / ((lam j - E) ^ 2 + η ^ 2) := by
      gcongr
      exact hterm.trans hsum
    have h2 : (2 * (m : ℝ) * η)⁻¹ = (m : ℝ)⁻¹ * (2 * η)⁻¹ := by
      field_simp
    linarith
  linarith

/-- Upper-edge exponential exterior tail bound for the largest eigenvalue under sub-Gaussian
concentration around its mean `μ ≤ 2 + δ` with variance proxy `σ² / m`. -/
lemma maxEigenvalue_exterior_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m)
    (lam : Ω → Fin m → ℝ) {σsq : ℝ≥0} (hσ : 0 < σsq)
    {μ δ t : ℝ} (hμ : μ ≤ 2 + δ) (hδt : δ ≤ t)
    (hsg : HasSubgaussianMGF (fun ω => maxEigenvalue hm (lam ω) - μ)
      (σsq / (m : ℝ≥0)) P) :
    P.real {ω | 2 + t ≤ maxEigenvalue hm (lam ω)} ≤
      Real.exp (-(m : ℝ) * (t - δ) ^ 2 / (2 * (σsq : ℝ))) := by
  have hsub : {ω | 2 + t ≤ maxEigenvalue hm (lam ω)} ⊆
      {ω | t - δ ≤ maxEigenvalue hm (lam ω) - μ} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    linarith
  calc
    P.real {ω | 2 + t ≤ maxEigenvalue hm (lam ω)}
        ≤ P.real {ω | t - δ ≤ maxEigenvalue hm (lam ω) - μ} := measureReal_mono hsub
    _ ≤ Real.exp (-(t - δ) ^ 2 / (2 * ((σsq / (m : ℝ≥0) : ℝ≥0) : ℝ))) :=
        hsg.measure_ge_le (sub_nonneg.mpr hδt)
    _ = Real.exp (-(m : ℝ) * (t - δ) ^ 2 / (2 * (σsq : ℝ))) := by
        congr 1
        push_cast
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        have hσ0 : (σsq : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hσ.ne'
        field_simp

/-- Two-sided exponential exterior tail bound for extreme eigenvalues:
`P(∃ i, |λ_i| ≥ 2 + t) ≤ 2 exp(-m (t - δ)² / (2 σ²))`. -/
theorem extreme_eigenvalues_exterior_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m)
    (lam : Ω → Fin m → ℝ) {σsq : ℝ≥0} (hσ : 0 < σsq)
    {μmax μmin δ t : ℝ} (hμmax : μmax ≤ 2 + δ) (hμmin : -2 - δ ≤ μmin) (hδt : δ ≤ t)
    (hsg_max : HasSubgaussianMGF (fun ω => maxEigenvalue hm (lam ω) - μmax)
      (σsq / (m : ℝ≥0)) P)
    (hsg_min : HasSubgaussianMGF (fun ω => μmin - minEigenvalue hm (lam ω))
      (σsq / (m : ℝ≥0)) P) :
    P.real {ω | 2 + t ≤ spectralRadius hm (lam ω)} ≤
      2 * Real.exp (-(m : ℝ) * (t - δ) ^ 2 / (2 * (σsq : ℝ))) := by
  have h_neg : ∀ ω, maxEigenvalue hm (fun i => -lam ω i) = -minEigenvalue hm (lam ω) := by
    intro ω
    apply le_antisymm
    · refine maxEigenvalue_le hm _ fun i => ?_
      exact neg_le_neg (minEigenvalue_le hm (lam ω) i)
    · rw [neg_le]
      refine le_minEigenvalue hm _ fun i => ?_
      have h := le_maxEigenvalue hm (fun j => -lam ω j) i
      linarith
  have hsg_neg : HasSubgaussianMGF (fun ω => maxEigenvalue hm (fun i => -lam ω i) - (-μmin))
      (σsq / (m : ℝ≥0)) P := by
    convert hsg_min using 1
    ext ω
    rw [h_neg ω]
    ring
  have h_upper := maxEigenvalue_exterior_tail_bound hm lam hσ hμmax hδt hsg_max
  have h_lower : P.real {ω | 2 + t ≤ -minEigenvalue hm (lam ω)} ≤
      Real.exp (-(m : ℝ) * (t - δ) ^ 2 / (2 * (σsq : ℝ))) := by
    have h := maxEigenvalue_exterior_tail_bound hm (fun ω i => -lam ω i) hσ
      (by linarith : -μmin ≤ 2 + δ) hδt hsg_neg
    convert h using 2
    ext ω
    simp only [Set.mem_ofPred_eq, h_neg ω]
  have hsub : {ω | 2 + t ≤ spectralRadius hm (lam ω)} ⊆
      {ω | 2 + t ≤ maxEigenvalue hm (lam ω)} ∪ {ω | 2 + t ≤ -minEigenvalue hm (lam ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, spectralRadius_eq_max, le_max_iff] at hω
    simpa only [Set.mem_union, Set.mem_ofPred_eq] using hω
  calc
    P.real {ω | 2 + t ≤ spectralRadius hm (lam ω)}
        ≤ P.real ({ω | 2 + t ≤ maxEigenvalue hm (lam ω)} ∪
            {ω | 2 + t ≤ -minEigenvalue hm (lam ω)}) :=
          measureReal_mono hsub
    _ ≤ P.real {ω | 2 + t ≤ maxEigenvalue hm (lam ω)} +
          P.real {ω | 2 + t ≤ -minEigenvalue hm (lam ω)} :=
          measureReal_union_le _ _
    _ ≤ Real.exp (-(m : ℝ) * (t - δ) ^ 2 / (2 * (σsq : ℝ))) +
          Real.exp (-(m : ℝ) * (t - δ) ^ 2 / (2 * (σsq : ℝ))) :=
          add_le_add h_upper h_lower
    _ = 2 * Real.exp (-(m : ℝ) * (t - δ) ^ 2 / (2 * (σsq : ℝ))) := by ring

/-! ## Section 2: Semicircle CDF, Bulk Eigenvalue Rigidity, and Bernstein Counting Bounds -/

/-- Number of eigenvalues of `lam : Fin m → ℝ` lying in a set `I ⊆ ℝ`. -/
noncomputable def eigCount {m : ℕ} (lam : Fin m → ℝ) (I : Set ℝ) : ℕ :=
  (@Finset.filter (Fin m) (fun i : Fin m => lam i ∈ I) (Classical.decPred _) Finset.univ).card

@[simp]
lemma eigCount_empty {m : ℕ} (lam : Fin m → ℝ) : eigCount lam ∅ = 0 := by
  simp [eigCount]

/-- Normalized empirical cumulative distribution function of `lam : Fin m → ℝ`. -/
noncomputable def empCDF {m : ℕ} (lam : Fin m → ℝ) (x : ℝ) : ℝ :=
  (eigCount lam (Set.Iic x) : ℝ) / (m : ℝ)

/-- Cumulative distribution function of the standard Wigner semicircle law. -/
noncomputable def semicircleCDF (x : ℝ) : ℝ :=
  ∫ t in Set.Iic x, wignerSemicircleDensity t

lemma semicircleCDF_mono : Monotone semicircleCDF := by
  intro x y hxy
  exact setIntegral_mono_set integrable_wignerSemicircleDensity.integrableOn
    (Filter.Eventually.of_forall wignerSemicircleDensity_nonneg)
    (Filter.Eventually.of_forall fun t ht => le_trans ht hxy)

@[fun_prop, continuity]
lemma continuous_semicircleCDF : Continuous semicircleCDF := by
  have hzero : ∀ t ≤ -2, wignerSemicircleDensity t = 0 := fun t ht =>
    wignerSemicircleDensity_eq_zero_of_abs_ge (by rw [abs_of_nonpos (by linarith)]; linarith)
  have h_eq : semicircleCDF = fun x => ∫ t in (-2 : ℝ)..x, wignerSemicircleDensity t := by
    ext x
    unfold semicircleCDF
    rcases le_total x (-2) with hx | hx
    · have h1 : ∫ t in Set.Iic x, wignerSemicircleDensity t = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun t ht => hzero t (ht.trans hx)
      have h2 : ∫ t in (-2 : ℝ)..x, wignerSemicircleDensity t = 0 := by
        rw [intervalIntegral.integral_of_ge hx]
        simp only [neg_eq_zero]
        exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => hzero t ht.2
      rw [h1, h2]
    · rw [intervalIntegral.integral_of_le hx]
      have hsplit : Set.Iic x = Set.Iic (-2 : ℝ) ∪ Set.Ioc (-2 : ℝ) x :=
        (Set.Iic_union_Ioc_eq_Iic hx).symm
      rw [hsplit, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
      · have h1 : ∫ t in Set.Iic (-2 : ℝ), wignerSemicircleDensity t = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun t ht => hzero t ht
        rw [h1, zero_add]
      · refine (integrableOn_zero (μ := volume) (s := Set.Iic (-2 : ℝ))).congr_fun ?_
          measurableSet_Iic
        intro t ht
        exact (hzero t ht).symm
      · exact continuous_wignerSemicircleDensity.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [h_eq]
  exact intervalIntegral.continuous_primitive
    (fun a b => continuous_wignerSemicircleDensity.intervalIntegrable a b) (-2)

lemma semicircleCDF_nonneg (x : ℝ) : 0 ≤ semicircleCDF x := by
  exact setIntegral_nonneg measurableSet_Iic (fun t _ => wignerSemicircleDensity_nonneg t)

lemma semicircleCDF_le_one (x : ℝ) : semicircleCDF x ≤ 1 := by
  calc
    semicircleCDF x = ∫ t in Set.Iic x, wignerSemicircleDensity t := rfl
    _ ≤ ∫ t : ℝ, wignerSemicircleDensity t :=
      setIntegral_le_integral integrable_wignerSemicircleDensity
        (Filter.Eventually.of_forall wignerSemicircleDensity_nonneg)
    _ = 1 := integral_wignerSemicircleDensity

lemma semicircleCDF_eq_zero_of_le {x : ℝ} (hx : x ≤ -2) : semicircleCDF x = 0 := by
  unfold semicircleCDF
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Iic (g := fun _ => 0)]
  · simp
  · intro t ht
    have ht2 : t ≤ -2 := le_trans ht hx
    exact wignerSemicircleDensity_eq_zero_of_abs_ge (by rw [abs_of_nonpos (by linarith)]; linarith)

@[simp]
lemma semicircleCDF_neg_two : semicircleCDF (-2) = 0 :=
  semicircleCDF_eq_zero_of_le le_rfl

lemma semicircleCDF_eq_one_of_ge {x : ℝ} (hx : 2 ≤ x) : semicircleCDF x = 1 := by
  unfold semicircleCDF
  rw [← integral_wignerSemicircleDensity, ← integral_indicator measurableSet_Iic]
  congr 1
  ext t
  simp only [Set.indicator, Set.mem_Iic]
  split_ifs with ht
  · rfl
  · symm
    apply wignerSemicircleDensity_eq_zero_of_gt
    exact lt_of_lt_of_le (lt_of_le_of_lt hx (not_le.mp ht)) (le_abs_self t)

@[simp]
lemma semicircleCDF_two : semicircleCDF 2 = 1 :=
  semicircleCDF_eq_one_of_ge le_rfl

/-- Uniform lower bound for the Wigner semicircle density in the bulk `[-2 + κ, 2 - κ]`. -/
lemma wignerSemicircleDensity_bulk_lower_bound {κ x : ℝ}
    (hκ0 : 0 < κ) (_hκ2 : κ ≤ 2) (hx : |x| ≤ 2 - κ) :
    Real.sqrt (κ * (4 - κ)) / (2 * Real.pi) ≤ wignerSemicircleDensity x := by
  rw [wignerSemicircleDensity_eq_of_abs_le (by linarith)]
  gcongr
  nlinarith [abs_le.mp hx]

/-- Quantitative strict monotonicity of `semicircleCDF` in the bulk `[-2 + κ, 2 - κ]`:
for `a ≤ b` in `[-2 + κ, 2 - κ]`, `F_sc(b) - F_sc(a) ≥ c_bulk(κ) * (b - a)`. -/
lemma semicircleCDF_sub_ge_bulk {κ a b : ℝ}
    (hκ0 : 0 < κ) (hκ2 : κ ≤ 2) (ha : |a| ≤ 2 - κ) (hb : |b| ≤ 2 - κ) (hab : a ≤ b) :
    (Real.sqrt (κ * (4 - κ)) / (2 * Real.pi)) * (b - a) ≤
      semicircleCDF b - semicircleCDF a := by
  have hint := integrable_wignerSemicircleDensity
  have hsub : semicircleCDF b - semicircleCDF a = ∫ t in a..b, wignerSemicircleDensity t := by
    rw [semicircleCDF, semicircleCDF, intervalIntegral.integral_of_le hab,
      ← Set.Iic_union_Ioc_eq_Iic hab,
      setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hint.integrableOn hint.integrableOn]
    ring
  rw [hsub]
  have hmono :
      (∫ _ in a..b, Real.sqrt (κ * (4 - κ)) / (2 * Real.pi)) ≤
        ∫ t in a..b, wignerSemicircleDensity t := by
    apply intervalIntegral.integral_mono_on hab intervalIntegrable_const hint.intervalIntegrable
    intro t ht
    apply wignerSemicircleDensity_bulk_lower_bound hκ0 hκ2
    rw [abs_le] at ha hb ⊢
    exact ⟨by linarith [ha.1, ht.1], by linarith [hb.2, ht.2]⟩
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  linarith

/-- Deterministic CDF-to-rigidity transfer in the bulk:
if `lam` is nondecreasing, `γ_k` is the `k`-th classical semicircle quantile
(`semicircleCDF γ_k = (k + 1/2) / m`), both `lam k` and `γ_k` lie in the bulk
`[-2 + κ, 2 - κ]`, and the empirical CDF differs from `semicircleCDF` by at most `ε`
everywhere, then `|lam k - γ_k| ≤ (ε + (2m)⁻¹) / c_bulk(κ)`. -/
lemma bulk_eigenvalue_rigidity_deterministic {m : ℕ} (hm : 0 < m)
    {lam : Fin m → ℝ} (hmono : Monotone lam) (k : Fin m)
    {γ κ ε : ℝ} (hκ0 : 0 < κ) (hκ2 : κ ≤ 2)
    (hγ_cdf : semicircleCDF γ = ((k.val : ℝ) + 1 / 2) / (m : ℝ))
    (hγ_bulk : |γ| ≤ 2 - κ) (hlam_bulk : |lam k| ≤ 2 - κ)
    (hcdf : ∀ x : ℝ, |empCDF lam x - semicircleCDF x| ≤ ε) :
    |lam k - γ| ≤
      (ε + (2 * (m : ℝ))⁻¹) / (Real.sqrt (κ * (4 - κ)) / (2 * Real.pi)) := by
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hc : 0 < Real.sqrt (κ * (4 - κ)) / (2 * Real.pi) :=
    div_pos (Real.sqrt_pos.mpr (mul_pos hκ0 (by linarith))) (by positivity)
  rw [le_div_iff₀ hc]
  have hm_inv : 0 ≤ (2 * (m : ℝ))⁻¹ := by positivity
  rcases le_total (lam k) γ with hle | hle
  · have hcard_ge : k.val + 1 ≤ eigCount lam (Set.Iic (lam k)) := by
      unfold eigCount
      let f : Fin (k.val + 1) → Fin m := fun j => ⟨j.val, by omega⟩
      have hf : Function.Injective f := fun a b h =>
        Fin.ext (by simpa [f] using congrArg Fin.val h)
      calc k.val + 1 = (Finset.univ : Finset (Fin (k.val + 1))).card := by simp
        _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf).symm
        _ ≤ _ := Finset.card_le_card fun i hi => by
          rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Iic]
          exact hmono (show f j ≤ k by change j.val ≤ k.val; omega)
    have hemp_ge : ((k.val : ℝ) + 1) / (m : ℝ) ≤ empCDF lam (lam k) := by
      unfold empCDF
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_ge) hm'.le
    have hdiff_cdf : empCDF lam (lam k) - semicircleCDF (lam k) ≤ ε :=
      (abs_le.mp (hcdf (lam k))).2
    have hbulk := semicircleCDF_sub_ge_bulk hκ0 hκ2 hlam_bulk hγ_bulk hle
    have habs : |lam k - γ| = γ - lam k := by
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    have halg : ((k.val : ℝ) + 1 / 2) / (m : ℝ) - ((k.val : ℝ) + 1) / (m : ℝ) =
        -(2 * (m : ℝ))⁻¹ := by
      field_simp
      ring
    rw [habs, mul_comm]
    linarith
  · have hupper : semicircleCDF (lam k) ≤ (k.val : ℝ) / (m : ℝ) + ε := by
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      rcases Metric.continuous_iff.mp continuous_semicircleCDF (lam k) δ hδ with ⟨η, hη, hη_dist⟩
      let y : ℝ := lam k - η / 2
      have hy_lt : y < lam k := by simp [y]; linarith
      have hy_dist : dist y (lam k) < η := by
        rw [Real.dist_eq]
        simp only [y, sub_sub_cancel_left, abs_neg]
        rw [abs_of_pos (by linarith)]
        linarith
      have hsc_dist : |semicircleCDF y - semicircleCDF (lam k)| < δ := by
        simpa [Real.dist_eq] using hη_dist y hy_dist
      have hcard_le : eigCount lam (Set.Iic y) ≤ k.val := by
        unfold eigCount
        have hsub : (Finset.univ.filter (fun i : Fin m => lam i ∈ Set.Iic y)).image Fin.val ⊆
            Finset.range k.val := by
          intro n hn
          rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Iic] at hi
          rw [Finset.mem_range]
          by_contra hge
          push Not at hge
          linarith [hmono (show k ≤ i from hge)]
        calc (Finset.univ.filter (fun i : Fin m => lam i ∈ Set.Iic y)).card
            = ((Finset.univ.filter (fun i : Fin m => lam i ∈ Set.Iic y)).image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (Finset.range k.val).card := Finset.card_le_card hsub
          _ = k.val := Finset.card_range k.val
      have hemp_le : empCDF lam y ≤ (k.val : ℝ) / (m : ℝ) := by
        unfold empCDF
        exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) hm'.le
      have hdiff_cdf : semicircleCDF y - empCDF lam y ≤ ε := by
        linarith [(abs_le.mp (hcdf y)).1]
      linarith [(abs_lt.mp hsc_dist).1]
    have hbulk := semicircleCDF_sub_ge_bulk hκ0 hκ2 hγ_bulk hlam_bulk hle
    have habs : |lam k - γ| = lam k - γ := abs_of_nonneg (sub_nonneg.mpr hle)
    have halg : (k.val : ℝ) / (m : ℝ) - ((k.val : ℝ) + 1 / 2) / (m : ℝ) =
        -(2 * (m : ℝ))⁻¹ := by
      field_simp
      ring
    rw [habs, mul_comm]
    linarith

/-- Bernstein-type sub-gamma tail inequality:
if a centered random variable `X` satisfies the Bernstein MGF bound
`∫ exp(t X) dP ≤ exp(v t² / (2 (1 - c t)))` for all `0 ≤ t < c⁻¹` (with `v ≥ 0, c > 0`),
then `P(X ≥ u) ≤ exp(-u² / (2 (v + c u)))` for every `u ≥ 0`. -/
lemma bernstein_subgamma_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {v c u : ℝ} (hv : 0 ≤ v) (hc : 0 < c) (hu : 0 ≤ u)
    (hmgf : ∀ t : ℝ, 0 ≤ t → t < c⁻¹ →
      Integrable (fun ω => Real.exp (t * X ω)) P ∧
      ∫ ω, Real.exp (t * X ω) ∂P ≤ Real.exp (v * t ^ 2 / (2 * (1 - c * t)))) :
    P.real {ω | u ≤ X ω} ≤ Real.exp (-u ^ 2 / (2 * (v + c * u))) := by
  by_cases hu0 : u = 0
  · subst hu0
    simp only [neg_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, Real.exp_zero]
    calc P.real {ω | 0 ≤ X ω}
        ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _) (measure_ne_top P _)
      _ = 1 := by simp
  have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
  have hchernoff : ∀ t : ℝ, 0 ≤ t → t < c⁻¹ →
      P.real {ω | u ≤ X ω} ≤ Real.exp (-t * u + v * t ^ 2 / (2 * (1 - c * t))) := by
    intro t ht htc
    obtain ⟨hint, hbound⟩ := hmgf t ht htc
    have hsub : {ω | u ≤ X ω} ⊆ {ω | Real.exp (t * u) ≤ Real.exp (t * X ω)} := by
      intro ω hω
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω ht)
    have hmarkov : Real.exp (t * u) * P.real {ω | u ≤ X ω} ≤ ∫ ω, Real.exp (t * X ω) ∂P := by
      calc Real.exp (t * u) * P.real {ω | u ≤ X ω}
          ≤ Real.exp (t * u) * P.real {ω | Real.exp (t * u) ≤ Real.exp (t * X ω)} :=
            mul_le_mul_of_nonneg_left
              (measureReal_mono hsub (measure_ne_top P _)) (Real.exp_nonneg _)
        _ ≤ ∫ ω, Real.exp (t * X ω) ∂P :=
            mul_meas_ge_le_integral_of_nonneg
              (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _) hint _
    have hle : Real.exp (t * u) * P.real {ω | u ≤ X ω} ≤
        Real.exp (v * t ^ 2 / (2 * (1 - c * t))) := hmarkov.trans hbound
    calc P.real {ω | u ≤ X ω}
        = Real.exp (-t * u) * (Real.exp (t * u) * P.real {ω | u ≤ X ω}) := by
          rw [← mul_assoc, ← Real.exp_add]
          simp
      _ ≤ Real.exp (-t * u) * Real.exp (v * t ^ 2 / (2 * (1 - c * t))) := by
          gcongr
      _ = Real.exp (-t * u + v * t ^ 2 / (2 * (1 - c * t))) := by
          rw [← Real.exp_add]
  rcases hv.eq_or_lt with rfl | hv_pos
  · have ht0 : (0 : ℝ) ≤ (2 * c)⁻¹ := by positivity
    have htc : (2 * c)⁻¹ < c⁻¹ := by
      rw [inv_lt_inv₀ (by positivity) hc]
      linarith
    have h := hchernoff (2 * c)⁻¹ ht0 htc
    convert h using 2
    simp only [zero_mul, zero_div, add_zero, zero_add]
    field_simp
  · set t := u / (v + c * u)
    have hden : 0 < v + c * u := by positivity
    have ht0 : 0 ≤ t := by positivity
    have htc : t < c⁻¹ := by
      rw [div_lt_iff₀ hden, inv_mul_eq_div, lt_div_iff₀ hc]
      linarith
    have h := hchernoff t ht0 htc
    convert h using 2
    have h1ct : 1 - c * t = v / (v + c * u) := by
      dsimp only [t]
      field_simp
      ring
    rw [h1ct]
    dsimp only [t]
    field_simp
    ring

/-- Two-sided Bernstein-type concentration bound for the eigenvalue counting function
`eigCount (lam ω) I` around its mean `μ`. -/
theorem eigCount_bernstein_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    (lam : Ω → Fin m → ℝ) (I : Set ℝ) {μ v c u : ℝ}
    (hv : 0 ≤ v) (hc : 0 < c) (hu : 0 ≤ u)
    (hmgf_pos : ∀ t : ℝ, 0 ≤ t → t < c⁻¹ →
      Integrable (fun ω => Real.exp (t * ((eigCount (lam ω) I : ℝ) - μ))) P ∧
      ∫ ω, Real.exp (t * ((eigCount (lam ω) I : ℝ) - μ)) ∂P ≤
        Real.exp (v * t ^ 2 / (2 * (1 - c * t))))
    (hmgf_neg : ∀ t : ℝ, 0 ≤ t → t < c⁻¹ →
      Integrable (fun ω => Real.exp (t * (μ - (eigCount (lam ω) I : ℝ)))) P ∧
      ∫ ω, Real.exp (t * (μ - (eigCount (lam ω) I : ℝ))) ∂P ≤
        Real.exp (v * t ^ 2 / (2 * (1 - c * t)))) :
    P.real {ω | u ≤ |(eigCount (lam ω) I : ℝ) - μ|} ≤
      2 * Real.exp (-u ^ 2 / (2 * (v + c * u))) := by
  have hsub :
      {ω | u ≤ |(eigCount (lam ω) I : ℝ) - μ|} ⊆
        {ω | u ≤ (eigCount (lam ω) I : ℝ) - μ} ∪
          {ω | u ≤ μ - (eigCount (lam ω) I : ℝ)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs.mp hω with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hpos := bernstein_subgamma_tail_bound hv hc hu hmgf_pos
  have hneg := bernstein_subgamma_tail_bound hv hc hu hmgf_neg
  calc
    P.real {ω | u ≤ |(eigCount (lam ω) I : ℝ) - μ|}
        ≤ P.real ({ω | u ≤ (eigCount (lam ω) I : ℝ) - μ} ∪
            {ω | u ≤ μ - (eigCount (lam ω) I : ℝ)}) := measureReal_mono hsub
    _ ≤ P.real {ω | u ≤ (eigCount (lam ω) I : ℝ) - μ} +
          P.real {ω | u ≤ μ - (eigCount (lam ω) I : ℝ)} := measureReal_union_le _ _
    _ ≤ Real.exp (-u ^ 2 / (2 * (v + c * u))) +
          Real.exp (-u ^ 2 / (2 * (v + c * u))) := add_le_add hpos hneg
    _ = 2 * Real.exp (-u ^ 2 / (2 * (v + c * u))) := by ring

/-- Probabilistic bulk eigenvalue rigidity bound:
combines uniform empirical CDF concentration and bulk localization with the deterministic
CDF-to-rigidity transfer to bound the probability that `|λ_k - γ_k|` exceeds the rigidity
scale `(ε + (2m)⁻¹) / c_bulk(κ)`. -/
theorem bulk_eigenvalue_rigidity_prob_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m)
    (lam : Ω → Fin m → ℝ) (hmono : ∀ ω, Monotone (lam ω)) (k : Fin m)
    {γ κ ε p_cdf p_bulk : ℝ} (hκ0 : 0 < κ) (hκ2 : κ ≤ 2)
    (hγ_cdf : semicircleCDF γ = ((k.val : ℝ) + 1 / 2) / (m : ℝ))
    (hγ_bulk : |γ| ≤ 2 - κ)
    (hprob_cdf : P.real {ω | ∃ x : ℝ, ε < |empCDF (lam ω) x - semicircleCDF x|} ≤ p_cdf)
    (hprob_bulk : P.real {ω | 2 - κ < |lam ω k|} ≤ p_bulk) :
    P.real {ω | (ε + (2 * (m : ℝ))⁻¹) / (Real.sqrt (κ * (4 - κ)) / (2 * Real.pi)) <
        |lam ω k - γ|} ≤ p_cdf + p_bulk := by
  have hsub :
      {ω | (ε + (2 * (m : ℝ))⁻¹) / (Real.sqrt (κ * (4 - κ)) / (2 * Real.pi)) <
          |lam ω k - γ|} ⊆
        {ω | ∃ x : ℝ, ε < |empCDF (lam ω) x - semicircleCDF x|} ∪
          {ω | 2 - κ < |lam ω k|} := by
    intro ω hω
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_lt] at h
    have hdet := bulk_eigenvalue_rigidity_deterministic hm (hmono ω) k hκ0 hκ2 hγ_cdf hγ_bulk
      h.2 h.1
    exact not_lt.mpr hdet hω
  calc
    P.real {ω | (ε + (2 * (m : ℝ))⁻¹) / (Real.sqrt (κ * (4 - κ)) / (2 * Real.pi)) <
        |lam ω k - γ|}
      ≤ P.real ({ω | ∃ x : ℝ, ε < |empCDF (lam ω) x - semicircleCDF x|} ∪
          {ω | 2 - κ < |lam ω k|}) := measureReal_mono hsub
    _ ≤ P.real {ω | ∃ x : ℝ, ε < |empCDF (lam ω) x - semicircleCDF x|} +
          P.real {ω | 2 - κ < |lam ω k|} := measureReal_union_le _ _
    _ ≤ p_cdf + p_bulk := add_le_add hprob_cdf hprob_bulk

/-! ## Section 3: Haar/Unitary Invariance and the Killing Form of `su(m)` -/

/-- A measure `μ` on `m × m` complex matrices is unitarily invariant if it is preserved
under conjugation `H ↦ U H U*` for every `U ∈ U(m)`. -/
@[expose] def IsUnitaryInvariant {m : ℕ} [MeasurableSpace (Matrix (Fin m) (Fin m) ℂ)]
    (μ : Measure (Matrix (Fin m) (Fin m) ℂ)) : Prop :=
  ∀ U : Matrix.unitaryGroup (Fin m) ℂ,
    μ.map (fun H => (U : Matrix (Fin m) (Fin m) ℂ) * H *
      star (U : Matrix (Fin m) (Fin m) ℂ)) = μ

/-- A measure `μ` on `m × m` real matrices is orthogonally invariant if it is preserved
under conjugation `H ↦ O H Oᵀ` for every `O ∈ O(m)`. -/
@[expose] def IsOrthogonalInvariant {m : ℕ} [MeasurableSpace (Matrix (Fin m) (Fin m) ℝ)]
    (μ : Measure (Matrix (Fin m) (Fin m) ℝ)) : Prop :=
  ∀ O : Matrix.orthogonalGroup (Fin m) ℝ,
    μ.map (fun H => (O : Matrix (Fin m) (Fin m) ℝ) * H *
      (O : Matrix (Fin m) (Fin m) ℝ)ᵀ) = μ

/-- Unnormalized GUE Gaussian weight `exp(-(m/2) Re Tr(H H*))` on `m × m` complex matrices. -/
noncomputable def gueDensityWeight (m : ℕ) (H : Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  Real.exp (-((m : ℝ) / 2) * ((H * star H).trace).re)

/-- Unnormalized GOE Gaussian weight `exp(-(m/4) Tr(H Hᵀ))` on `m × m` real matrices. -/
noncomputable def goeDensityWeight (m : ℕ) (H : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  Real.exp (-((m : ℝ) / 4) * (H * Hᵀ).trace)

/-- Unitary conjugation invariance of the GUE Gaussian density weight. -/
@[simp]
lemma gueDensityWeight_conj_unitary (m : ℕ) (U : Matrix.unitaryGroup (Fin m) ℂ)
    (H : Matrix (Fin m) (Fin m) ℂ) :
    gueDensityWeight m ((U : Matrix (Fin m) (Fin m) ℂ) * H *
      star (U : Matrix (Fin m) (Fin m) ℂ)) = gueDensityWeight m H := by
  unfold gueDensityWeight
  congr 3
  have hU : star (U : Matrix (Fin m) (Fin m) ℂ) * (U : Matrix (Fin m) (Fin m) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  calc
    ((U : Matrix (Fin m) (Fin m) ℂ) * H * star (U : Matrix (Fin m) (Fin m) ℂ) *
        star ((U : Matrix (Fin m) (Fin m) ℂ) * H * star (U : Matrix (Fin m) (Fin m) ℂ))).trace
      = (((U : Matrix (Fin m) (Fin m) ℂ) * (H * (star (U : Matrix (Fin m) (Fin m) ℂ) *
          (U : Matrix (Fin m) (Fin m) ℂ)) * star H)) *
          star (U : Matrix (Fin m) (Fin m) ℂ)).trace := by
          simp only [star_mul, star_star, mul_assoc]
    _ = (((U : Matrix (Fin m) (Fin m) ℂ) * (H * star H)) *
          star (U : Matrix (Fin m) (Fin m) ℂ)).trace := by
          rw [hU, mul_one]
    _ = (star (U : Matrix (Fin m) (Fin m) ℂ) *
          ((U : Matrix (Fin m) (Fin m) ℂ) * (H * star H))).trace := by
          rw [Matrix.trace_mul_comm]
    _ = ((star (U : Matrix (Fin m) (Fin m) ℂ) * (U : Matrix (Fin m) (Fin m) ℂ)) *
          (H * star H)).trace := by
          rw [mul_assoc]
    _ = (H * star H).trace := by
          rw [hU, one_mul]

/-- Orthogonal conjugation invariance of the GOE Gaussian density weight. -/
@[simp]
lemma goeDensityWeight_conj_orthogonal (m : ℕ) (O : Matrix.orthogonalGroup (Fin m) ℝ)
    (H : Matrix (Fin m) (Fin m) ℝ) :
    goeDensityWeight m ((O : Matrix (Fin m) (Fin m) ℝ) * H *
      (O : Matrix (Fin m) (Fin m) ℝ)ᵀ) = goeDensityWeight m H := by
  unfold goeDensityWeight
  congr 2
  have hO2 : (O : Matrix (Fin m) (Fin m) ℝ)ᵀ * (O : Matrix (Fin m) (Fin m) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp O.2
  calc
    (((O : Matrix (Fin m) (Fin m) ℝ) * H * (O : Matrix (Fin m) (Fin m) ℝ)ᵀ) *
        ((O : Matrix (Fin m) (Fin m) ℝ) * H * (O : Matrix (Fin m) (Fin m) ℝ)ᵀ)ᵀ).trace
      = ((O : Matrix (Fin m) (Fin m) ℝ) * H *
          ((O : Matrix (Fin m) (Fin m) ℝ)ᵀ * (O : Matrix (Fin m) (Fin m) ℝ)) *
          Hᵀ * (O : Matrix (Fin m) (Fin m) ℝ)ᵀ).trace := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = ((O : Matrix (Fin m) (Fin m) ℝ) * (H * Hᵀ) *
          (O : Matrix (Fin m) (Fin m) ℝ)ᵀ).trace := by
        rw [hO2, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = ((O : Matrix (Fin m) (Fin m) ℝ)ᵀ * (O : Matrix (Fin m) (Fin m) ℝ) *
          (H * Hᵀ)).trace := Matrix.trace_mul_cycle _ _ _
    _ = (H * Hᵀ).trace := by rw [hO2, Matrix.one_mul]

/-- Uniqueness of left-invariant probability measures on the compact group `U(m)`:
any left-invariant Borel probability measure `ν` on `U(m)` (such as the eigenvector law
of a unitarily invariant ensemble) coincides with the normalized Haar probability measure
`μ` on `U(m)`. -/
theorem leftInvariant_probMeasure_eq_haarMeasure_unitaryGroup (m : ℕ)
    [MeasurableSpace (Matrix.unitaryGroup (Fin m) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin m) ℂ)]
    (ν μ : Measure (Matrix.unitaryGroup (Fin m) ℂ))
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    [Measure.IsHaarMeasure μ] [Measure.IsMulLeftInvariant ν] :
    ν = μ := by
  have : LocallyCompactSpace (Matrix (Fin m) (Fin m) ℂ) :=
    inferInstanceAs (LocallyCompactSpace (Fin m → Fin m → ℂ))
  have : SecondCountableTopology (Matrix (Fin m) (Fin m) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin m → Fin m → ℂ))
  have hstar : Continuous (star : Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ) :=
    continuous_pi fun i => continuous_pi fun j =>
      continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
  have hinv : ∀ U : Matrix.unitaryGroup (Fin m) ℂ,
      ((U⁻¹ : Matrix.unitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) =
        star (U : Matrix (Fin m) (Fin m) ℂ) := by
    intro U
    have h1 : ((U⁻¹ : Matrix.unitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) *
        (U : Matrix (Fin m) (Fin m) ℂ) = 1 := by
      simp
    have h2 : (U : Matrix (Fin m) (Fin m) ℂ) * star (U : Matrix (Fin m) (Fin m) ℂ) = 1 :=
      U.2.2
    calc ((U⁻¹ : Matrix.unitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)
        = ((U⁻¹ : Matrix.unitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) *
            ((U : Matrix (Fin m) (Fin m) ℂ) * star (U : Matrix (Fin m) (Fin m) ℂ)) := by
          rw [h2, mul_one]
      _ = (((U⁻¹ : Matrix.unitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) *
            (U : Matrix (Fin m) (Fin m) ℂ)) * star (U : Matrix (Fin m) (Fin m) ℂ) := by
          rw [mul_assoc]
      _ = star (U : Matrix (Fin m) (Fin m) ℂ) := by
          rw [h1, one_mul]
  have : ContinuousMul (Matrix.unitaryGroup (Fin m) ℂ) :=
    ⟨continuous_induced_rng.mpr <|
      (continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd)⟩
  have : ContinuousInv (Matrix.unitaryGroup (Fin m) ℂ) :=
    ⟨continuous_induced_rng.mpr <| by
      change Continuous (fun U : Matrix.unitaryGroup (Fin m) ℂ =>
        ((U⁻¹ : Matrix.unitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ))
      simp_rw [hinv]
      exact hstar.comp continuous_subtype_val⟩
  have : IsTopologicalGroup (Matrix.unitaryGroup (Fin m) ℂ) := {}
  have hclosed : IsClosed (Matrix.unitaryGroup (Fin m) ℂ : Set (Matrix (Fin m) (Fin m) ℂ)) := by
    have hset : (Matrix.unitaryGroup (Fin m) ℂ : Set (Matrix (Fin m) (Fin m) ℂ)) =
        {A | star A * A = 1} ∩ {A | A * star A = 1} := by
      ext A
      exact Iff.rfl
    rw [hset]
    exact (isClosed_eq (hstar.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul hstar) continuous_const)
  have : LocallyCompactSpace (Matrix.unitaryGroup (Fin m) ℂ) :=
    hclosed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology (Matrix.unitaryGroup (Fin m) ℂ) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have h : ν = Measure.haarScalarFactor ν μ • μ := Measure.isMulLeftInvariant_eq_smul ν μ
  have h1 : (Measure.haarScalarFactor ν μ • μ) Set.univ = ν Set.univ := by rw [← h]
  simp only [smul_apply, measure_univ, ENNReal.smul_one, ENNReal.coe_eq_one] at h1
  rw [h, h1, one_smul]

section SpecialUnitaryLie

attribute [local instance] LieRing.ofAssociativeRing

/-- The real Lie algebra `u(m)` of `m × m` skew-Hermitian complex matrices. -/
def skewHermitianLieAlgebra (m : ℕ) : LieSubalgebra ℝ (Matrix (Fin m) (Fin m) ℂ) where
  carrier := {X | star X = -X}
  add_mem' := by
    intro X Y hX hY
    simp only [Set.mem_ofPred_eq] at hX hY ⊢
    rw [star_add, hX, hY, neg_add]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, star_zero, neg_zero]
  smul_mem' := by
    intro c X hX
    simp only [Set.mem_ofPred_eq] at hX ⊢
    rw [star_smul, star_trivial, hX, smul_neg]
  lie_mem' := by
    intro X Y hX hY
    simp only [Set.mem_ofPred_eq] at hX hY ⊢
    rw [Ring.lie_def, star_sub, star_mul, star_mul, hX, hY, neg_mul, mul_neg, neg_neg,
      neg_mul, mul_neg, neg_neg, neg_sub]

@[simp]
lemma mem_skewHermitianLieAlgebra_iff (m : ℕ) (X : Matrix (Fin m) (Fin m) ℂ) :
    X ∈ skewHermitianLieAlgebra m ↔ star X = -X :=
  Iff.rfl

/-- The real Lie algebra `su(m)` of traceless `m × m` skew-Hermitian complex matrices. -/
def specialUnitaryLieAlgebra (m : ℕ) : LieSubalgebra ℝ (Matrix (Fin m) (Fin m) ℂ) where
  carrier := {X | star X = -X ∧ X.trace = 0}
  add_mem' := by
    intro X Y ⟨hX1, hX2⟩ ⟨hY1, hY2⟩
    refine ⟨?_, ?_⟩
    · rw [star_add, hX1, hY1, neg_add]
    · rw [Matrix.trace_add, hX2, hY2, add_zero]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, star_zero, neg_zero, Matrix.trace_zero, and_self]
  smul_mem' := by
    intro c X ⟨hX1, hX2⟩
    refine ⟨?_, ?_⟩
    · rw [star_smul, star_trivial, hX1, smul_neg]
    · rw [Matrix.trace_smul, hX2, smul_zero]
  lie_mem' := by
    intro X Y ⟨hX1, _⟩ ⟨hY1, _⟩
    refine ⟨?_, ?_⟩
    · rw [Ring.lie_def, star_sub, star_mul, star_mul, hX1, hY1, neg_mul, mul_neg, neg_neg,
        neg_mul, mul_neg, neg_neg, neg_sub]
    · rw [Ring.lie_def, Matrix.trace_sub, Matrix.trace_mul_comm X Y, sub_self]

lemma mem_specialUnitaryLieAlgebra_iff (m : ℕ) (X : Matrix (Fin m) (Fin m) ℂ) :
    X ∈ specialUnitaryLieAlgebra m ↔ star X = -X ∧ X.trace = 0 :=
  Iff.rfl

/-- Adjoint action `X ↦ U X U*` of `U(m)` on `su(m)`. -/
def conjUnitaryLie {m : ℕ} (U : Matrix.unitaryGroup (Fin m) ℂ)
    (X : specialUnitaryLieAlgebra m) : specialUnitaryLieAlgebra m :=
  ⟨(U : Matrix (Fin m) (Fin m) ℂ) * (X : Matrix (Fin m) (Fin m) ℂ) *
      star (U : Matrix (Fin m) (Fin m) ℂ), by
    refine ⟨?_, ?_⟩
    · have hX : star (X : Matrix (Fin m) (Fin m) ℂ) = -(X : Matrix (Fin m) (Fin m) ℂ) :=
        X.2.1
      simp only [star_mul, star_star, hX, mul_neg, neg_mul, Matrix.mul_assoc]
    · have hU : star (U : Matrix (Fin m) (Fin m) ℂ) * (U : Matrix (Fin m) (Fin m) ℂ) = 1 :=
        (Matrix.mem_unitaryGroup_iff').mp U.2
      rw [Matrix.trace_mul_cycle, hU, one_mul, X.2.2]⟩

@[simp]
lemma coe_conjUnitaryLie {m : ℕ} (U : Matrix.unitaryGroup (Fin m) ℂ)
    (X : specialUnitaryLieAlgebra m) :
    (conjUnitaryLie U X : Matrix (Fin m) (Fin m) ℂ) =
      (U : Matrix (Fin m) (Fin m) ℂ) * (X : Matrix (Fin m) (Fin m) ℂ) *
        star (U : Matrix (Fin m) (Fin m) ℂ) := by
  unfold conjUnitaryLie
  rfl

/-- For `X ∈ su(m)`, `Re Tr(X²) = -∑_{i,j} ‖X_{ij}‖² ≤ 0`. -/
lemma trace_sq_re_specialUnitaryLieAlgebra (m : ℕ) (X : specialUnitaryLieAlgebra m) :
    (((X : Matrix (Fin m) (Fin m) ℂ) * (X : Matrix (Fin m) (Fin m) ℂ)).trace).re =
      -∑ i : Fin m, ∑ j : Fin m, ‖(X : Matrix (Fin m) (Fin m) ℂ) i j‖ ^ 2 := by
  have hmul : (X : Matrix (Fin m) (Fin m) ℂ) * (X : Matrix (Fin m) (Fin m) ℂ) =
      -((X : Matrix (Fin m) (Fin m) ℂ) * star (X : Matrix (Fin m) (Fin m) ℂ)) := by
    rw [X.2.1, mul_neg, neg_neg]
  rw [hmul, Matrix.trace_neg, Complex.neg_re]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
    Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- The trace of `ad X ∘ ad Y` on the complex matrix algebra `M_m(ℂ)` is
`2 m Tr(X Y) - 2 Tr(X) Tr(Y)`. -/
lemma trace_ad_comp_ad_matrix_complex (m : ℕ) (X Y : Matrix (Fin m) (Fin m) ℂ) :
    LinearMap.trace ℂ (Matrix (Fin m) (Fin m) ℂ)
      (LieAlgebra.ad ℂ (Matrix (Fin m) (Fin m) ℂ) X ∘ₗ
        LieAlgebra.ad ℂ (Matrix (Fin m) (Fin m) ℂ) Y) =
      2 * (m : ℂ) * (X * Y).trace - 2 * X.trace * Y.trace := by
  let b := Matrix.stdBasis ℂ (Fin m) (Fin m)
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Fintype.sum_prod_type,
    LinearMap.comp_apply, LieAlgebra.ad_apply, Ring.lie_def]
  have hterm : ∀ i j : Fin m,
      b.repr (X * (Y * b (i, j) - b (i, j) * Y) - (Y * b (i, j) - b (i, j) * Y) * X) (i, j) =
        (X * Y) i i - X i i * Y j j - Y i i * X j j + (Y * X) j j := by
    intro i j
    have hrepr : ∀ M : Matrix (Fin m) (Fin m) ℂ, b.repr M (i, j) = M i j := fun _ => rfl
    rw [hrepr, Matrix.stdBasis_eq_single]
    simp only [mul_sub, sub_mul, Matrix.sub_apply, Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.single_apply, mul_ite, ite_mul, mul_zero, zero_mul,
      mul_one, one_mul, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  have hcomm : ∑ i : Fin m, (Y * X) i i = ∑ i : Fin m, (X * Y) i i :=
    Matrix.trace_mul_comm Y X
  rw [hcomm]
  ring

/-- For a `ℂ`-linear endomorphism `f` of a finite-dimensional complex vector space `E`,
the real trace of `f` equals `2 Re(Tr_ℂ f)`. -/
lemma trace_restrictScalars_eq_two_mul_re_trace {E : Type*} [AddCommGroup E] [Module ℂ E]
    [Module ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] (f : E →ₗ[ℂ] E) :
    LinearMap.trace ℝ E (f.restrictScalars ℝ) = 2 * (LinearMap.trace ℂ E f).re := by
  let b := Module.finBasis ℂ E
  let B := Complex.basisOneI.smulTower b
  rw [LinearMap.trace_eq_matrix_trace ℝ B, LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Complex.re_sum, Finset.mul_sum, B, Module.Basis.smulTower_apply,
    Module.Basis.smulTower_repr_mk, LinearMap.coe_restrictScalars, Complex.coe_basisOneI,
    Complex.coe_basisOneI_repr, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, ← Finset.sum_add_distrib, two_mul]

/-- Relating the real trace of `ad X ∘ ad Y` on `u(m)` to its trace on `M_m(ℂ)` via
`M_m(ℂ) = u(m) ⊕ i u(m)`. -/
lemma trace_ad_comp_ad_skewHermitian (m : ℕ) (X Y : skewHermitianLieAlgebra m) :
    killingForm ℝ (skewHermitianLieAlgebra m) X Y =
      2 * (m : ℝ) * (((X : Matrix (Fin m) (Fin m) ℂ) *
        (Y : Matrix (Fin m) (Fin m) ℂ)).trace).re -
        2 * ((X : Matrix (Fin m) (Fin m) ℂ).trace *
          (Y : Matrix (Fin m) (Fin m) ℂ).trace).re := by
  let U := skewHermitianLieAlgebra m
  let e : (U × U) ≃ₗ[ℝ] Matrix (Fin m) (Fin m) ℂ :=
    { toFun := fun p =>
        (p.1 : Matrix (Fin m) (Fin m) ℂ) + Complex.I • (p.2 : Matrix (Fin m) (Fin m) ℂ)
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, AddMemClass.coe_add, smul_add]
        abel
      map_smul' := fun r p => by
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply, smul_add,
          smul_comm r Complex.I]
      invFun := fun A =>
        (⟨(1 / 2 : ℝ) • (A - star A), by
            change star ((1 / 2 : ℝ) • (A - star A)) = -((1 / 2 : ℝ) • (A - star A))
            rw [star_smul, star_trivial, star_sub, star_star, ← smul_neg, neg_sub]⟩,
         ⟨(1 / 2 : ℝ) • ((-Complex.I) • (A + star A)), by
            change star ((1 / 2 : ℝ) • ((-Complex.I) • (A + star A))) =
              -((1 / 2 : ℝ) • ((-Complex.I) • (A + star A)))
            rw [star_smul, star_trivial, star_smul, star_neg, Complex.star_def, Complex.conj_I,
              neg_neg, star_add, star_star, add_comm (star A) A, ← smul_neg, neg_smul, neg_neg]⟩)
      left_inv := fun ⟨u, v⟩ => by
        ext1
        · ext1
          change (1 / 2 : ℝ) • (((u : Matrix (Fin m) (Fin m) ℂ) +
              Complex.I • (v : Matrix (Fin m) (Fin m) ℂ)) -
            star ((u : Matrix (Fin m) (Fin m) ℂ) +
              Complex.I • (v : Matrix (Fin m) (Fin m) ℂ))) = (u : Matrix (Fin m) (Fin m) ℂ)
          have hu : star (u : Matrix (Fin m) (Fin m) ℂ) = -(u : Matrix (Fin m) (Fin m) ℂ) := u.2
          have hv : star (v : Matrix (Fin m) (Fin m) ℂ) = -(v : Matrix (Fin m) (Fin m) ℂ) := v.2
          rw [star_add, star_smul, Complex.star_def, Complex.conj_I, hu, hv, neg_smul, smul_neg,
            neg_neg]
          ext i j
          simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
            Complex.real_smul]
          push_cast
          ring
        · ext1
          change (1 / 2 : ℝ) • ((-Complex.I) • (((u : Matrix (Fin m) (Fin m) ℂ) +
              Complex.I • (v : Matrix (Fin m) (Fin m) ℂ)) +
            star ((u : Matrix (Fin m) (Fin m) ℂ) +
              Complex.I • (v : Matrix (Fin m) (Fin m) ℂ)))) = (v : Matrix (Fin m) (Fin m) ℂ)
          have hu : star (u : Matrix (Fin m) (Fin m) ℂ) = -(u : Matrix (Fin m) (Fin m) ℂ) := u.2
          have hv : star (v : Matrix (Fin m) (Fin m) ℂ) = -(v : Matrix (Fin m) (Fin m) ℂ) := v.2
          rw [star_add, star_smul, Complex.star_def, Complex.conj_I, hu, hv]
          ext i j
          simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Complex.real_smul,
            smul_eq_mul]
          push_cast
          have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
          linear_combination -((v : Matrix (Fin m) (Fin m) ℂ) i j) * hI
      right_inv := fun A => by
        change (1 / 2 : ℝ) • (A - star A) +
          Complex.I • ((1 / 2 : ℝ) • ((-Complex.I) • (A + star A))) = A
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul,
          smul_eq_mul]
        push_cast
        have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination -(1 / 2 : ℂ) * (A i j + (star A) i j) * hI }
  let f : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ :=
    LieAlgebra.ad ℂ (Matrix (Fin m) (Fin m) ℂ) (X : Matrix (Fin m) (Fin m) ℂ) ∘ₗ
      LieAlgebra.ad ℂ (Matrix (Fin m) (Fin m) ℂ) (Y : Matrix (Fin m) (Fin m) ℂ)
  let g : U →ₗ[ℝ] U :=
    LieAlgebra.ad ℝ U X ∘ₗ LieAlgebra.ad ℝ U Y
  have hfg : ∀ u : U, (g u : Matrix (Fin m) (Fin m) ℂ) = f (u : Matrix (Fin m) (Fin m) ℂ) := by
    intro u
    rfl
  have hconj : e.conj (g.prodMap g) = f.restrictScalars ℝ := by
    apply LinearMap.ext
    intro A
    have hA : A = e (e.symm A) := (e.apply_symm_apply A).symm
    conv_rhs => rw [hA]
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.prodMap_apply, LinearMap.restrictScalars_apply]
    change (g (e.symm A).1 : Matrix (Fin m) (Fin m) ℂ) +
        Complex.I • (g (e.symm A).2 : Matrix (Fin m) (Fin m) ℂ) =
      f ((e.symm A).1 + Complex.I • (e.symm A).2)
    rw [map_add, map_smul, hfg, hfg]
  have htr : LinearMap.trace ℝ (Matrix (Fin m) (Fin m) ℂ) (f.restrictScalars ℝ) =
      2 * LinearMap.trace ℝ U g := by
    rw [← hconj, LinearMap.trace_conj', LinearMap.trace_prodMap', two_mul]
  have htr_c : LinearMap.trace ℝ (Matrix (Fin m) (Fin m) ℂ) (f.restrictScalars ℝ) =
      2 * (LinearMap.trace ℂ (Matrix (Fin m) (Fin m) ℂ) f).re :=
    trace_restrictScalars_eq_two_mul_re_trace f
  have hk : killingForm ℝ U X Y = LinearMap.trace ℝ U g := rfl
  have hlin : LinearMap.trace ℝ U g = (LinearMap.trace ℂ (Matrix (Fin m) (Fin m) ℂ) f).re := by
    linarith
  rw [show killingForm ℝ (skewHermitianLieAlgebra m) X Y = LinearMap.trace ℝ U g from hk, hlin,
    trace_ad_comp_ad_matrix_complex]
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, zero_mul, add_zero]
  ring

/-- Explicit formula for the Killing form of `su(m)`:
`B_{su(m)}(X, Y) = 2 m Re Tr(X Y)`. -/
theorem killingForm_specialUnitaryLieAlgebra_apply (m : ℕ)
    (X Y : specialUnitaryLieAlgebra m) :
    killingForm ℝ (specialUnitaryLieAlgebra m) X Y =
      2 * (m : ℝ) * (((X : Matrix (Fin m) (Fin m) ℂ) *
        (Y : Matrix (Fin m) (Fin m) ℂ)).trace).re := by
  by_cases hm : m = 0
  · subst hm
    have hX : X = 0 := Subsingleton.elim X 0
    simp [hX]
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  let X' : skewHermitianLieAlgebra m := ⟨X.1, X.2.1⟩
  let Y' : skewHermitianLieAlgebra m := ⟨Y.1, Y.2.1⟩
  have h_skew := trace_ad_comp_ad_skewHermitian m X' Y'
  have hXtr : (X' : Matrix (Fin m) (Fin m) ℂ).trace = 0 := X.2.2
  rw [hXtr, zero_mul, Complex.zero_re, mul_zero, sub_zero] at h_skew
  rw [← h_skew]
  have htrace_re : ∀ Z : skewHermitianLieAlgebra m, (Z.1.trace).re = 0 := by
    intro Z
    have h1 : star Z.1.trace = -Z.1.trace := by
      rw [← Matrix.trace_conjTranspose, ← Matrix.star_eq_conjTranspose, Z.2, Matrix.trace_neg]
    have h2 : (star Z.1.trace).re = (-Z.1.trace).re := congrArg Complex.re h1
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h2
    linarith
  have htrace_eq : ∀ Z : skewHermitianLieAlgebra m,
      Z.1.trace = (Z.1.trace.im : ℂ) * Complex.I := by
    intro Z
    apply Complex.ext
    · simp [htrace_re Z]
    · simp
  have hstar_cI : ∀ r : ℝ, star ((r : ℂ) * Complex.I) = -((r : ℂ) * Complex.I) := by
    intro r
    simp [Complex.conj_I, Complex.conj_ofReal]
  let ι : specialUnitaryLieAlgebra m →ₗ[ℝ] skewHermitianLieAlgebra m :=
    { toFun := fun W => ⟨W.1, W.2.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let π : skewHermitianLieAlgebra m →ₗ[ℝ] specialUnitaryLieAlgebra m :=
    { toFun := fun Z =>
        ⟨Z.1 - (((Z.1.trace.im / (m : ℝ) : ℝ) : ℂ) * Complex.I) • (1 : Matrix (Fin m) (Fin m) ℂ),
          by
            refine ⟨?_, ?_⟩
            · rw [star_sub, star_smul, star_one, Z.2, hstar_cI, neg_smul]
              abel
            · rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
                smul_eq_mul]
              nth_rw 1 [htrace_eq Z]
              push_cast
              field_simp [hmC]
              ring⟩
      map_add' := fun Z₁ Z₂ => by
        apply Subtype.ext
        change Z₁.1 + Z₂.1 -
            ((((Z₁.1 + Z₂.1).trace.im / (m : ℝ) : ℝ) : ℂ) * Complex.I) • 1 =
          (Z₁.1 - (((Z₁.1.trace.im / (m : ℝ) : ℝ) : ℂ) * Complex.I) • 1) +
          (Z₂.1 - (((Z₂.1.trace.im / (m : ℝ) : ℝ) : ℂ) * Complex.I) • 1)
        rw [Matrix.trace_add, Complex.add_im, add_div]
        push_cast
        rw [add_mul, add_smul]
        abel
      map_smul' := fun r Z => by
        apply Subtype.ext
        change (r • Z.1) -
            ((((r • Z.1).trace.im / (m : ℝ) : ℝ) : ℂ) * Complex.I) • 1 =
          r • (Z.1 - (((Z.1.trace.im / (m : ℝ) : ℝ) : ℂ) * Complex.I) • 1)
        rw [Matrix.trace_smul, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, mul_div_assoc]
        rw [smul_sub]
        congr 1
        rw [← smul_assoc, Complex.real_smul]
        congr 1
        push_cast
        ring }
  have hπι : π ∘ₗ ι = LinearMap.id := by
    apply LinearMap.ext
    intro W
    apply Subtype.ext
    change W.1 - (((W.1.trace.im / (m : ℝ) : ℝ) : ℂ) * Complex.I) • 1 = W.1
    rw [W.2.2]
    simp
  have hcomp :
      LieAlgebra.ad ℝ (skewHermitianLieAlgebra m) X' ∘ₗ
        LieAlgebra.ad ℝ (skewHermitianLieAlgebra m) Y' =
      ι ∘ₗ ((LieAlgebra.ad ℝ (specialUnitaryLieAlgebra m) X ∘ₗ
        LieAlgebra.ad ℝ (specialUnitaryLieAlgebra m) Y) ∘ₗ π) := by
    apply LinearMap.ext
    intro Z
    apply Subtype.ext
    simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, ι, π, LinearMap.coe_mk,
      AddHom.coe_mk, LieSubalgebra.coe_bracket, Ring.lie_def, X', Y']
    simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      mul_one, one_mul, sub_sub_sub_cancel_right]
  rw [killingForm_apply_apply, killingForm_apply_apply, hcomp]
  rw [LinearMap.trace_comp_comm' _ ι]
  rw [LinearMap.comp_assoc, hπι, LinearMap.comp_id]

/-- Negative definiteness of the Killing form of `su(m)` for `m ≥ 1`:
`B_{su(m)}(X, X) < 0` for every nonzero `X ∈ su(m)`. -/
theorem killingForm_specialUnitaryLieAlgebra_self_neg {m : ℕ} (hm : 0 < m)
    {X : specialUnitaryLieAlgebra m} (hX : X ≠ 0) :
    killingForm ℝ (specialUnitaryLieAlgebra m) X X < 0 := by
  rw [killingForm_specialUnitaryLieAlgebra_apply, trace_sq_re_specialUnitaryLieAlgebra]
  have hne : ∃ i j : Fin m, (X : Matrix (Fin m) (Fin m) ℂ) i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hX (Subtype.ext (Matrix.ext fun i j => h i j))
  rcases hne with ⟨i₀, j₀, hij⟩
  have hsum : 0 < ∑ i : Fin m, ∑ j : Fin m, ‖(X : Matrix (Fin m) (Fin m) ℂ) i j‖ ^ 2 := by
    have hinner : 0 < ∑ j : Fin m, ‖(X : Matrix (Fin m) (Fin m) ℂ) i₀ j‖ ^ 2 :=
      lt_of_lt_of_le (by positivity)
        (Finset.single_le_sum (f := fun j => ‖(X : Matrix (Fin m) (Fin m) ℂ) i₀ j‖ ^ 2)
          (fun _ _ => by positivity) (Finset.mem_univ j₀))
    exact lt_of_lt_of_le hinner
      (Finset.single_le_sum (f := fun i => ∑ j : Fin m, ‖(X : Matrix (Fin m) (Fin m) ℂ) i j‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i₀))
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  nlinarith

/-- `Ad`-invariance of the Killing form of `su(m)` under conjugation by `U ∈ U(m)`. -/
@[simp]
lemma killingForm_specialUnitaryLieAlgebra_conj_unitary (m : ℕ)
    (U : Matrix.unitaryGroup (Fin m) ℂ) (X Y : specialUnitaryLieAlgebra m) :
    killingForm ℝ (specialUnitaryLieAlgebra m)
        (conjUnitaryLie U X) (conjUnitaryLie U Y) =
      killingForm ℝ (specialUnitaryLieAlgebra m) X Y := by
  rw [killingForm_specialUnitaryLieAlgebra_apply, killingForm_specialUnitaryLieAlgebra_apply]
  have hU : star (U : Matrix (Fin m) (Fin m) ℂ) * (U : Matrix (Fin m) (Fin m) ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp U.2
  have hmul :
      ((conjUnitaryLie U X : Matrix (Fin m) (Fin m) ℂ) *
        (conjUnitaryLie U Y : Matrix (Fin m) (Fin m) ℂ)) =
      (U : Matrix (Fin m) (Fin m) ℂ) *
        ((X : Matrix (Fin m) (Fin m) ℂ) * (Y : Matrix (Fin m) (Fin m) ℂ)) *
        star (U : Matrix (Fin m) (Fin m) ℂ) := by
    simp only [conjUnitaryLie, Matrix.mul_assoc]
    calc
      (U : Matrix (Fin m) (Fin m) ℂ) * ((X : Matrix (Fin m) (Fin m) ℂ) *
          (star (U : Matrix (Fin m) (Fin m) ℂ) * ((U : Matrix (Fin m) (Fin m) ℂ) *
            ((Y : Matrix (Fin m) (Fin m) ℂ) * star (U : Matrix (Fin m) (Fin m) ℂ)))))
          = (U : Matrix (Fin m) (Fin m) ℂ) * ((X : Matrix (Fin m) (Fin m) ℂ) *
              ((star (U : Matrix (Fin m) (Fin m) ℂ) * (U : Matrix (Fin m) (Fin m) ℂ)) *
                ((Y : Matrix (Fin m) (Fin m) ℂ) * star (U : Matrix (Fin m) (Fin m) ℂ)))) := by
            simp only [Matrix.mul_assoc]
      _ = (U : Matrix (Fin m) (Fin m) ℂ) * ((X : Matrix (Fin m) (Fin m) ℂ) *
            ((Y : Matrix (Fin m) (Fin m) ℂ) * star (U : Matrix (Fin m) (Fin m) ℂ))) := by
            rw [hU, one_mul]
  rw [hmul, Matrix.trace_mul_cycle, hU, one_mul]

end SpecialUnitaryLie

end PaperLib.Probability.RandomMatrix.WignerSemicircleRigidity
