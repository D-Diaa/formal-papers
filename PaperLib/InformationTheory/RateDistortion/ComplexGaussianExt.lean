module

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.Probability.Gaussian.ComplexEstimation.Gaussian
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# Vector Complex Gaussian Rate-Distortion: Reverse Waterfilling and Converse

Rate-distortion theory under squared Euclidean error for proper (circularly symmetric) complex
Gaussian random vectors, covering:

1. Exact identification of `PaperLib.ProbabilityTheory.circularComplexGaussian` with
   `TauCeti.Probability.properComplexGaussianMeasure`.
2. Eigenvalue reverse waterfilling functions `complexGaussianRateAtLevel`,
   `complexGaussianDistAtLevel`, `complexGaussianWaterLevel`, `complexGaussianReverseWaterLevel`,
   `complexGaussianDistortionRate`, and `complexGaussianRateDistortion`, together with existence and
   uniqueness of positive water levels and Karush–Kuhn–Tucker global optimality.
3. The vector complex Gaussian rate-distortion converse via unitary spectral diagonalization,
   non-atomicity of positive-variance complex Gaussian marginals, and the Donsker–Varadhan
   variational bound.

## Main declarations

- `InformationTheory.circularComplexGaussian_eq_properComplexGaussianMeasure`
- `InformationTheory.complexGaussianRateAtLevel`, `InformationTheory.complexGaussianDistAtLevel`,
  `InformationTheory.complexGaussianWaterLevel`,
  `InformationTheory.complexGaussianReverseWaterLevel`,
  `InformationTheory.complexGaussianDistortionRateFromEig`,
  `InformationTheory.complexGaussianRateDistortionFromEig`,
  `InformationTheory.complexGaussianDistortionRate`,
  `InformationTheory.complexGaussianRateDistortion`
- `InformationTheory.existsUnique_complexGaussianWaterLevel_eq`,
  `InformationTheory.existsUnique_complexGaussianReverseWaterLevel_eq`,
  `InformationTheory.complexGaussianDistortionRateFromEig_le_sum_of_rate_le`,
  `InformationTheory.complexGaussianRateDistortionFromEig_le_of_sum_le`
- `InformationTheory.le_mutualInfo_of_properComplexGaussian`,
  `InformationTheory.le_mutualInfo_div_log_two_of_properComplexGaussian`,
  `InformationTheory.complexGaussianDistortionRate_le_of_mutualInfo_le`,
  `InformationTheory.complexGaussianDistortionRate_le_of_toReal_mutualInfo_le`,
  `InformationTheory.complexGaussianRateDistortion_le_of_dist_le`

## References

- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006,
  Chapter 10.3 (Rate distortion for a Gaussian source and reverse water-filling).
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal Topology

namespace InformationTheory

/-! ### Section 1: Bridge between circular and proper complex Gaussian laws -/

section GaussianBridge

/-- Exact equality between `PaperLib.ProbabilityTheory.circularComplexGaussian` and
`TauCeti.Probability.properComplexGaussianMeasure` for arbitrary finite index types, means, and
covariance matrices. -/
theorem circularComplexGaussian_eq_properComplexGaussianMeasure
    {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → ℂ) (C : Matrix ι ι ℂ) :
    PaperLib.ProbabilityTheory.circularComplexGaussian μ C =
      TauCeti.Probability.properComplexGaussianMeasure μ C := by
  have hmean : WithLp.toLp 2 (PaperLib.ProbabilityTheory.realifyMean μ) =
      TauCeti.complexToRealEuclidean ι μ := by
    ext (i | i) <;> simp
  have hcov : PaperLib.ProbabilityTheory.realifyCovMatrix C =
      TauCeti.Probability.complexGaussianRealCovariance C := by
    ext (i | i) (j | j) <;> simp [div_eq_mul_inv, mul_comm]
  have hmap : ((MeasurableEquiv.toLp 2 ((ι ⊕ ι) → ℝ)).symm.trans
      (PaperLib.ProbabilityTheory.complexPiMeasurableEquiv ι).symm :
        EuclideanSpace ℝ (ι ⊕ ι) → ι → ℂ) = (TauCeti.complexToRealEuclidean ι).symm := by
    funext x; ext i; simp [TauCeti.complexToRealEuclidean_symm_apply, Complex.ext_iff]
  rw [PaperLib.ProbabilityTheory.circularComplexGaussian_def,
    TauCeti.Probability.properComplexGaussianMeasure_def, hmean, hcov, hmap]

end GaussianBridge

/-! ### Section 2: Reverse waterfilling functions and KKT optimization -/

section ReverseWaterfilling

variable {ι : Type*} [Fintype ι]

private lemma log_two_pos_cg : 0 < Real.log 2 := Real.log_pos one_lt_two

private lemma ite_pos_logb_nonneg (x γ : ℝ) :
    0 ≤ if 0 < x then max 0 (Real.logb 2 (x / γ)) else 0 := by split_ifs <;> simp

omit [Fintype ι] in
private lemma continuousOn_sum_cg {s : Finset ι} {f : ι → ℝ → ℝ} {t : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Reverse-waterfilling rate at threshold `γ` (in bits):
$\sum_i \mathbf{1}_{\lambda_i > 0} \max(0, \log_2(\lambda_i / \gamma))$ for `0 < γ`, else `0`. -/
def complexGaussianRateAtLevel (eig : ι → ℝ) (γ : ℝ) : ℝ :=
  if 0 < γ then ∑ i : ι, if 0 < eig i then max 0 (Real.logb 2 (eig i / γ)) else 0 else 0

/-- Definitional unfolding of `complexGaussianRateAtLevel`. -/
lemma complexGaussianRateAtLevel_def (eig : ι → ℝ) (γ : ℝ) :
    complexGaussianRateAtLevel eig γ =
      if 0 < γ then ∑ i : ι, if 0 < eig i then max 0 (Real.logb 2 (eig i / γ)) else 0 else 0 := by
  rfl

/-- Evaluation of `complexGaussianRateAtLevel` at `0 < γ`. -/
@[simp, grind =]
theorem complexGaussianRateAtLevel_apply_of_pos (eig : ι → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    complexGaussianRateAtLevel eig γ =
      ∑ i : ι, if 0 < eig i then max 0 (Real.logb 2 (eig i / γ)) else 0 := by
  simp [complexGaussianRateAtLevel_def, hγ]

/-- Evaluation of `complexGaussianRateAtLevel` at `γ ≤ 0`. -/
@[simp, grind =]
theorem complexGaussianRateAtLevel_of_nonpos (eig : ι → ℝ) {γ : ℝ} (hγ : γ ≤ 0) :
    complexGaussianRateAtLevel eig γ = 0 := by
  simp [complexGaussianRateAtLevel_def, not_lt.mpr hγ]

/-- `complexGaussianRateAtLevel eig γ` is always nonnegative. -/
theorem complexGaussianRateAtLevel_nonneg (eig : ι → ℝ) (γ : ℝ) :
    0 ≤ complexGaussianRateAtLevel eig γ := by
  rw [complexGaussianRateAtLevel_def]; split_ifs
  · exact Finset.sum_nonneg fun i _ ↦ ite_pos_logb_nonneg (eig i) γ
  · exact le_rfl

/-- `complexGaussianRateAtLevel eig γ` vanishes when all eigenvalues are nonpositive. -/
theorem complexGaussianRateAtLevel_eq_zero_of_nonpos_eig {eig : ι → ℝ}
    (heig : ∀ i, eig i ≤ 0) (γ : ℝ) : complexGaussianRateAtLevel eig γ = 0 := by
  rw [complexGaussianRateAtLevel_def]; split_ifs
  · exact Finset.sum_eq_zero fun i _ ↦ by simp [not_lt.mpr (heig i)]
  · rfl

/-- `complexGaussianRateAtLevel eig` vanishes for `γ` at or above every eigenvalue (`0 < γ`). -/
theorem complexGaussianRateAtLevel_eq_zero_of_le {eig : ι → ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hle : ∀ i, eig i ≤ γ) : complexGaussianRateAtLevel eig γ = 0 := by
  rw [complexGaussianRateAtLevel_apply_of_pos eig hγ]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  split_ifs with hi
  · exact max_eq_left (Real.logb_nonpos one_lt_two (div_pos hi hγ).le ((div_le_one hγ).mpr (hle i)))
  · rfl

/-- Characterization of vanishing `complexGaussianRateAtLevel eig γ` at `0 < γ`. -/
theorem complexGaussianRateAtLevel_eq_zero_iff {eig : ι → ℝ} {γ : ℝ} (hγ : 0 < γ) :
    complexGaussianRateAtLevel eig γ = 0 ↔ ∀ i, eig i ≤ γ := by
  rw [complexGaussianRateAtLevel_apply_of_pos eig hγ,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ ite_pos_logb_nonneg (eig i) γ]
  refine ⟨fun h i ↦ ?_, fun hle i _ ↦ ?_⟩
  · by_cases hi : 0 < eig i
    · have hi0 := h i (Finset.mem_univ i); simp only [hi, ↓reduceIte, max_eq_left_iff] at hi0
      by_contra hgt; push Not at hgt
      linarith [Real.logb_pos one_lt_two ((one_lt_div hγ).mpr hgt)]
    · exact (not_lt.mp hi).trans hγ.le
  · split_ifs with hi
    · exact max_eq_left (Real.logb_nonpos one_lt_two (div_pos hi hγ).le
        ((div_le_one hγ).mpr (hle i)))
    · rfl

/-- On `(0, ∞)`, `γ ↦ complexGaussianRateAtLevel eig γ` is antitone. -/
theorem complexGaussianRateAtLevel_antitoneOn (eig : ι → ℝ) :
    AntitoneOn (complexGaussianRateAtLevel eig) (Set.Ioi 0) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hle
  rw [complexGaussianRateAtLevel_apply_of_pos eig hγ₁,
    complexGaussianRateAtLevel_apply_of_pos eig hγ₂]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with hi
  · exact max_le_max_left 0 (Real.logb_le_logb_of_le one_lt_two (div_pos hi hγ₂)
      (div_le_div_of_nonneg_left hi.le hγ₁ hle))
  · exact le_rfl

private lemma complexGaussianRateAtLevel_strictAnti_of_pos {eig : ι → ℝ} {γ₁ γ₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hlt : γ₁ < γ₂) (hpos : 0 < complexGaussianRateAtLevel eig γ₂) :
    complexGaussianRateAtLevel eig γ₂ < complexGaussianRateAtLevel eig γ₁ := by
  have hγ₂ := hγ₁.trans hlt
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, γ₂ < eig i₀ := by
    by_contra hnone; push Not at hnone
    linarith [complexGaussianRateAtLevel_eq_zero_of_le hγ₂ hnone]
  have hi₀_pos := hγ₂.trans hi₀
  rw [complexGaussianRateAtLevel_apply_of_pos eig hγ₁,
    complexGaussianRateAtLevel_apply_of_pos eig hγ₂]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · split_ifs with hi
    · exact max_le_max_left 0 (Real.logb_le_logb_of_le one_lt_two (div_pos hi hγ₂)
        (div_le_div_of_nonneg_left hi.le hγ₁ hlt.le))
    · exact le_rfl
  · simp only [hi₀_pos, ↓reduceIte]
    have hlog2 := Real.logb_pos one_lt_two ((one_lt_div hγ₂).mpr hi₀)
    have hlt2 := Real.logb_lt_logb one_lt_two (div_pos hi₀_pos hγ₂)
      (div_lt_div_of_pos_left hi₀_pos hγ₁ hlt)
    rw [max_eq_right hlog2.le, max_eq_right (hlog2.le.trans hlt2.le)]; exact hlt2

private lemma continuousOn_complexGaussianRateAtLevel (eig : ι → ℝ) :
    ContinuousOn (complexGaussianRateAtLevel eig) (Set.Ioi 0) := by
  refine ContinuousOn.congr (continuousOn_sum_cg fun i _ ↦ ?_)
    fun γ hγ ↦ complexGaussianRateAtLevel_apply_of_pos eig hγ
  by_cases hi : 0 < eig i
  · simp only [hi, ↓reduceIte]; refine ContinuousOn.sup continuousOn_const ?_
    change ContinuousOn (fun γ ↦ Real.log (eig i / γ) / Real.log 2) (Set.Ioi 0)
    exact ((continuousOn_const.div continuousOn_id fun _ hγ ↦ ne_of_gt hγ).log
      fun _ hγ ↦ ne_of_gt (div_pos hi hγ)).div_const _
  · simp only [hi, ↓reduceIte]; exact continuousOn_const

/-- Reverse-waterfilling distortion at threshold `γ`:
$\sum_i \min(\max(0, \gamma), \max(0, \lambda_i))$. -/
def complexGaussianDistAtLevel (eig : ι → ℝ) (γ : ℝ) : ℝ :=
  ∑ i : ι, min (max 0 γ) (max 0 (eig i))

/-- Definitional unfolding of `complexGaussianDistAtLevel`. -/
lemma complexGaussianDistAtLevel_def (eig : ι → ℝ) (γ : ℝ) :
    complexGaussianDistAtLevel eig γ = ∑ i : ι, min (max 0 γ) (max 0 (eig i)) := by rfl

/-- Pointwise evaluation of `complexGaussianDistAtLevel`. -/
@[simp, grind =]
theorem complexGaussianDistAtLevel_apply (eig : ι → ℝ) (γ : ℝ) :
    complexGaussianDistAtLevel eig γ = ∑ i : ι, min (max 0 γ) (max 0 (eig i)) := by rfl

/-- Evaluation of `complexGaussianDistAtLevel` when `0 ≤ γ` and all `eig i ≥ 0`. -/
theorem complexGaussianDistAtLevel_eq_sum_min {eig : ι → ℝ} (heig : ∀ i, 0 ≤ eig i)
    {γ : ℝ} (hγ : 0 ≤ γ) : complexGaussianDistAtLevel eig γ = ∑ i : ι, min γ (eig i) := by
  rw [complexGaussianDistAtLevel_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [max_eq_right hγ, max_eq_right (heig i)]

/-- `complexGaussianDistAtLevel eig γ` is always nonnegative. -/
theorem complexGaussianDistAtLevel_nonneg (eig : ι → ℝ) (γ : ℝ) :
    0 ≤ complexGaussianDistAtLevel eig γ :=
  complexGaussianDistAtLevel_def eig γ ▸
    Finset.sum_nonneg fun _ _ ↦ le_min (le_max_left _ _) (le_max_left _ _)

/-- `complexGaussianDistAtLevel eig γ` vanishes for `γ ≤ 0`. -/
theorem complexGaussianDistAtLevel_of_nonpos (eig : ι → ℝ) {γ : ℝ} (hγ : γ ≤ 0) :
    complexGaussianDistAtLevel eig γ = 0 := by
  rw [complexGaussianDistAtLevel_def]
  exact Finset.sum_eq_zero fun _ _ ↦ by rw [max_eq_left hγ]; exact min_eq_left (le_max_left _ _)

/-- `complexGaussianDistAtLevel eig γ` vanishes when all eigenvalues are nonpositive. -/
theorem complexGaussianDistAtLevel_eq_zero_of_nonpos_eig {eig : ι → ℝ}
    (heig : ∀ i, eig i ≤ 0) (γ : ℝ) : complexGaussianDistAtLevel eig γ = 0 := by
  rw [complexGaussianDistAtLevel_def]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [max_eq_left (heig i)]; exact min_eq_right (le_max_left _ _)

/-- `complexGaussianDistAtLevel eig` is continuous everywhere on `ℝ`. -/
theorem continuous_complexGaussianDistAtLevel (eig : ι → ℝ) :
    Continuous (complexGaussianDistAtLevel eig) := by
  have heq : complexGaussianDistAtLevel eig =
      fun γ ↦ ∑ i : ι, min (max 0 γ) (max 0 (eig i)) :=
    funext (complexGaussianDistAtLevel_def eig)
  rw [heq]
  exact continuous_finsetSum Finset.univ fun _ _ ↦
    (continuous_const.max continuous_id).min continuous_const

/-- `complexGaussianDistAtLevel eig` is monotone everywhere on `ℝ`. -/
theorem monotone_complexGaussianDistAtLevel (eig : ι → ℝ) :
    Monotone (complexGaussianDistAtLevel eig) := fun _ _ hle ↦
  Finset.sum_le_sum fun _ _ ↦ min_le_min_right _ (max_le_max_left 0 hle)

/-- `complexGaussianDistAtLevel eig γ` never exceeds `∑ i, max 0 (eig i)`. -/
theorem complexGaussianDistAtLevel_le_sum (eig : ι → ℝ) (γ : ℝ) :
    complexGaussianDistAtLevel eig γ ≤ ∑ i : ι, max 0 (eig i) :=
  complexGaussianDistAtLevel_def eig γ ▸ Finset.sum_le_sum fun _ _ ↦ min_le_right _ _

private lemma complexGaussianDistAtLevel_strictMono_of_lt_sum {eig : ι → ℝ} {γ₁ γ₂ : ℝ}
    (hγ₁ : 0 ≤ γ₁) (hlt : γ₁ < γ₂)
    (hsum : complexGaussianDistAtLevel eig γ₁ < ∑ i : ι, max 0 (eig i)) :
    complexGaussianDistAtLevel eig γ₁ < complexGaussianDistAtLevel eig γ₂ := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, γ₁ < max 0 (eig i₀) := by
    by_contra hnone; push Not at hnone
    have heq : complexGaussianDistAtLevel eig γ₁ = ∑ i : ι, max 0 (eig i) :=
      complexGaussianDistAtLevel_def eig γ₁ ▸ Finset.sum_congr rfl fun i _ ↦
        min_eq_right ((hnone i).trans (le_max_right 0 γ₁))
    linarith
  rw [complexGaussianDistAtLevel_def, complexGaussianDistAtLevel_def]
  refine Finset.sum_lt_sum (fun _ _ ↦ min_le_min_right _ (max_le_max_left 0 hlt.le))
    ⟨i₀, Finset.mem_univ i₀, ?_⟩
  rw [max_eq_right hγ₁, max_eq_right (hγ₁.trans hlt.le), min_eq_left hi₀.le]; exact lt_min hlt hi₀

/-- **Existence and uniqueness of the forward reverse-waterfilling level**: when `0 < R` and at
least one eigenvalue is strictly positive, there is a unique `γ > 0` satisfying
`complexGaussianRateAtLevel eig γ = R`. -/
theorem existsUnique_complexGaussianWaterLevel_eq (eig : ι → ℝ) (heig : ∃ i, 0 < eig i)
    {R : ℝ} (hR : 0 < R) : ∃! γ : ℝ, 0 < γ ∧ complexGaussianRateAtLevel eig γ = R := by
  obtain ⟨i₀, hi₀⟩ := heig
  let a : ℝ := eig i₀ / (2 : ℝ) ^ (R + 1)
  have ha_pos : 0 < a := div_pos hi₀ (Real.rpow_pos_of_pos zero_lt_two _)
  let b : ℝ := 1 + ∑ i : ι, max 0 (eig i)
  have hb_pos : 0 < b := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)
  have ha_rate : R ≤ complexGaussianRateAtLevel eig a := by
    rw [complexGaussianRateAtLevel_apply_of_pos eig ha_pos]
    have hdiv : eig i₀ / a = (2 : ℝ) ^ (R + 1) := by dsimp [a]; field_simp [hi₀.ne']
    have hterm : R ≤ if 0 < eig i₀ then max 0 (Real.logb 2 (eig i₀ / a)) else 0 := by
      simp only [hi₀, ↓reduceIte, hdiv, Real.logb_rpow zero_lt_two (by norm_num : (2 : ℝ) ≠ 1)]
      exact (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
    exact hterm.trans (Finset.single_le_sum (fun i _ ↦ ite_pos_logb_nonneg (eig i) a)
      (Finset.mem_univ i₀))
  have hb_rate : complexGaussianRateAtLevel eig b = 0 :=
    complexGaussianRateAtLevel_eq_zero_of_le hb_pos fun i ↦ (le_max_right (0 : ℝ) (eig i)).trans
      ((Finset.single_le_sum (fun _ _ ↦ le_max_left _ _) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one))
  have hab : a ≤ b := by
    by_contra hba; push Not at hba
    linarith [complexGaussianRateAtLevel_antitoneOn eig hb_pos ha_pos hba.le]
  obtain ⟨γ, hγ_mem, hγ_eq⟩ := intermediate_value_Icc' hab
    ((continuousOn_complexGaussianRateAtLevel eig).mono fun _ hx ↦ ha_pos.trans_le hx.1)
    ⟨hb_rate.le.trans hR.le, ha_rate⟩
  refine ⟨γ, ⟨ha_pos.trans_le hγ_mem.1, hγ_eq⟩, fun γ' ⟨hγ'_pos, hγ'_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy γ' γ with hlt | rfl | hgt
  · exact False.elim ((complexGaussianRateAtLevel_strictAnti_of_pos hγ'_pos hlt
      (hγ_eq.symm ▸ hR)).ne (hγ_eq.trans hγ'_eq.symm))
  · rfl
  · exact False.elim ((complexGaussianRateAtLevel_strictAnti_of_pos (ha_pos.trans_le hγ_mem.1) hgt
      (hγ'_eq.symm ▸ hR)).ne (hγ'_eq.trans hγ_eq.symm))

/-- Canonical forward reverse-waterfilling level `sInf {γ | 0 < γ ∧ rate eig γ ≤ R}`. -/
def complexGaussianWaterLevel (eig : ι → ℝ) (R : ℝ) : ℝ :=
  sInf {γ : ℝ | 0 < γ ∧ complexGaussianRateAtLevel eig γ ≤ R}

/-- Definitional unfolding of `complexGaussianWaterLevel`. -/
lemma complexGaussianWaterLevel_def (eig : ι → ℝ) (R : ℝ) :
    complexGaussianWaterLevel eig R =
      sInf {γ : ℝ | 0 < γ ∧ complexGaussianRateAtLevel eig γ ≤ R} := by rfl

private lemma waterLevel_zero_eq_sup' {eig : ι → ℝ} (heig : ∃ i, 0 < eig i) :
    ∃ i₀, 0 < eig i₀ ∧
      complexGaussianWaterLevel eig 0 = Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ eig := by
  obtain ⟨i₀, hi₀⟩ := heig
  let γ₀ : ℝ := Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ eig
  have hγ₀_pos : 0 < γ₀ := hi₀.trans_le (Finset.le_sup' eig (Finset.mem_univ i₀))
  have hS_eq : {γ : ℝ | 0 < γ ∧ complexGaussianRateAtLevel eig γ ≤ 0} = Set.Ici γ₀ := by
    ext γ; simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    refine ⟨fun ⟨hγ, hrate⟩ ↦ Finset.sup'_le _ _ fun i _ ↦
        (complexGaussianRateAtLevel_eq_zero_iff hγ).mp
          (le_antisymm hrate (complexGaussianRateAtLevel_nonneg eig γ)) i,
      fun hle ↦ ⟨hγ₀_pos.trans_le hle, (complexGaussianRateAtLevel_eq_zero_of_le
        (hγ₀_pos.trans_le hle) fun i ↦ (Finset.le_sup' eig (Finset.mem_univ i)).trans hle).le⟩⟩
  exact ⟨i₀, hi₀, by rw [complexGaussianWaterLevel_def, hS_eq, csInf_Ici]⟩

/-- Uniqueness characterization for `complexGaussianWaterLevel`: if `0 < R`, `0 < γ₀`, and
`complexGaussianRateAtLevel eig γ₀ = R`, then `complexGaussianWaterLevel eig R = γ₀`. -/
theorem complexGaussianWaterLevel_unique {eig : ι → ℝ} {R γ₀ : ℝ}
    (hR : 0 < R) (hγ₀_pos : 0 < γ₀) (hγ₀_rate : complexGaussianRateAtLevel eig γ₀ = R) :
    complexGaussianWaterLevel eig R = γ₀ := by
  have hS_eq : {γ : ℝ | 0 < γ ∧ complexGaussianRateAtLevel eig γ ≤ R} = Set.Ici γ₀ := by
    ext γ; simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    refine ⟨fun ⟨hγ_pos, hγ_rate⟩ ↦ ?_, fun hle ↦ ⟨hγ₀_pos.trans_le hle,
      (complexGaussianRateAtLevel_antitoneOn eig hγ₀_pos (hγ₀_pos.trans_le hle) hle).trans_eq
        hγ₀_rate⟩⟩
    by_contra hlt; push Not at hlt
    linarith [complexGaussianRateAtLevel_strictAnti_of_pos hγ_pos hlt (hγ₀_rate.symm ▸ hR)]
  rw [complexGaussianWaterLevel_def, hS_eq, csInf_Ici]

/-- When `0 ≤ R` and `∃ i, 0 < eig i`, `0 < complexGaussianWaterLevel eig R`. -/
theorem complexGaussianWaterLevel_pos {eig : ι → ℝ} (heig : ∃ i, 0 < eig i)
    {R : ℝ} (hR : 0 ≤ R) : 0 < complexGaussianWaterLevel eig R := by
  rcases hR.eq_or_lt with rfl | hR_pos
  · obtain ⟨i₀, hi₀, heq⟩ := waterLevel_zero_eq_sup' heig
    rw [heq]; exact hi₀.trans_le (Finset.le_sup' eig (Finset.mem_univ i₀))
  · obtain ⟨γ₀, ⟨hγ₀_pos, hγ₀_rate⟩, _⟩ := existsUnique_complexGaussianWaterLevel_eq eig heig hR_pos
    rwa [complexGaussianWaterLevel_unique hR_pos hγ₀_pos hγ₀_rate]

/-- At `R = 0` with `∃ i, 0 < eig i`, `eig i ≤ complexGaussianWaterLevel eig 0`. -/
theorem le_complexGaussianWaterLevel_zero {eig : ι → ℝ} (heig : ∃ i, 0 < eig i) (i : ι) :
    eig i ≤ complexGaussianWaterLevel eig 0 := by
  obtain ⟨_, _, heq⟩ := waterLevel_zero_eq_sup' heig
  rw [heq]; exact Finset.le_sup' eig (Finset.mem_univ i)

/-- At `0 < R` with `∃ i, 0 < eig i`, `complexGaussianWaterLevel eig R` achieves rate `R`. -/
theorem complexGaussianRateAtLevel_waterLevel {eig : ι → ℝ} (heig : ∃ i, 0 < eig i)
    {R : ℝ} (hR : 0 < R) :
    complexGaussianRateAtLevel eig (complexGaussianWaterLevel eig R) = R := by
  obtain ⟨γ₀, ⟨hγ₀_pos, hγ₀_rate⟩, _⟩ := existsUnique_complexGaussianWaterLevel_eq eig heig hR
  rwa [complexGaussianWaterLevel_unique hR hγ₀_pos hγ₀_rate]

/-- When `∀ i, eig i ≤ 0` and `0 ≤ R`, `complexGaussianWaterLevel eig R = 0`. -/
theorem complexGaussianWaterLevel_eq_zero_of_nonpos_eig {eig : ι → ℝ}
    (heig : ∀ i, eig i ≤ 0) {R : ℝ} (hR : 0 ≤ R) : complexGaussianWaterLevel eig R = 0 := by
  have hS_eq : {γ : ℝ | 0 < γ ∧ complexGaussianRateAtLevel eig γ ≤ R} = Set.Ioi 0 := by
    ext γ; simp [complexGaussianRateAtLevel_eq_zero_of_nonpos_eig heig γ, hR]
  rw [complexGaussianWaterLevel_def, hS_eq, csInf_Ioi]

/-- `complexGaussianWaterLevel eig R` is always nonnegative. -/
theorem complexGaussianWaterLevel_nonneg (eig : ι → ℝ) (R : ℝ) :
    0 ≤ complexGaussianWaterLevel eig R := by
  rw [complexGaussianWaterLevel_def]
  by_cases hne : {γ : ℝ | 0 < γ ∧ complexGaussianRateAtLevel eig γ ≤ R}.Nonempty
  · exact le_csInf hne fun _ h ↦ h.1.le
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- Eigenvalue-parameterized reverse-waterfilling distortion-rate function
`complexGaussianDistAtLevel eig (complexGaussianWaterLevel eig R)`. -/
def complexGaussianDistortionRateFromEig (eig : ι → ℝ) (R : ℝ) : ℝ :=
  complexGaussianDistAtLevel eig (complexGaussianWaterLevel eig R)

/-- Definitional unfolding of `complexGaussianDistortionRateFromEig`. -/
lemma complexGaussianDistortionRateFromEig_def (eig : ι → ℝ) (R : ℝ) :
    complexGaussianDistortionRateFromEig eig R =
      complexGaussianDistAtLevel eig (complexGaussianWaterLevel eig R) := by rfl

/-- `complexGaussianDistortionRateFromEig eig R` is always nonnegative. -/
theorem complexGaussianDistortionRateFromEig_nonneg (eig : ι → ℝ) (R : ℝ) :
    0 ≤ complexGaussianDistortionRateFromEig eig R := complexGaussianDistAtLevel_nonneg eig _

/-- `complexGaussianDistortionRateFromEig eig R` never exceeds `∑ i, max 0 (eig i)`. -/
theorem complexGaussianDistortionRateFromEig_le_sum (eig : ι → ℝ) (R : ℝ) :
    complexGaussianDistortionRateFromEig eig R ≤ ∑ i : ι, max 0 (eig i) :=
  complexGaussianDistAtLevel_le_sum eig _

/-- At `R = 0`, `complexGaussianDistortionRateFromEig eig 0 = ∑ i, max 0 (eig i)`. -/
theorem complexGaussianDistortionRateFromEig_zero (eig : ι → ℝ) :
    complexGaussianDistortionRateFromEig eig 0 = ∑ i : ι, max 0 (eig i) := by
  rw [complexGaussianDistortionRateFromEig_def]
  by_cases heig : ∃ i, 0 < eig i
  · rw [complexGaussianDistAtLevel_def]
    have hγ := (complexGaussianWaterLevel_pos heig le_rfl).le
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [max_eq_right hγ]
      exact min_eq_right (max_le hγ (le_complexGaussianWaterLevel_zero heig i))
  · push Not at heig
    rw [complexGaussianDistAtLevel_eq_zero_of_nonpos_eig heig]
    exact (Finset.sum_eq_zero fun i _ ↦ max_eq_left (heig i)).symm

/-- `complexGaussianDistortionRateFromEig eig` is antitone on `[0, ∞)`. -/
theorem complexGaussianDistortionRateFromEig_antiOn (eig : ι → ℝ) :
    AntitoneOn (complexGaussianDistortionRateFromEig eig) (Set.Ici 0) := by
  intro R₁ hR₁ R₂ hR₂ hle
  by_cases heig : ∃ i, 0 < eig i
  · have hγ₁ := complexGaussianWaterLevel_pos heig hR₁
    have hmem : complexGaussianWaterLevel eig R₁ ∈
        {γ : ℝ | 0 < γ ∧ complexGaussianRateAtLevel eig γ ≤ R₂} := by
      rcases (Set.mem_Ici.mp hR₁).eq_or_lt with rfl | hR₁_pos
      · exact ⟨hγ₁, (complexGaussianRateAtLevel_eq_zero_of_le hγ₁
          (le_complexGaussianWaterLevel_zero heig)).trans_le hR₂⟩
      · exact ⟨hγ₁, (complexGaussianRateAtLevel_waterLevel heig hR₁_pos).trans_le hle⟩
    exact monotone_complexGaussianDistAtLevel eig (csInf_le ⟨0, fun _ h ↦ h.1.le⟩ hmem)
  · push Not at heig
    simp_rw [complexGaussianDistortionRateFromEig_def,
      complexGaussianDistAtLevel_eq_zero_of_nonpos_eig heig]
    exact le_rfl

/-- **Existence and uniqueness of the backward reverse-waterfilling level**: when `0 < D` and
`D < ∑ i, max 0 (eig i)`, there is a unique `γ > 0` satisfying
`complexGaussianDistAtLevel eig γ = D`. -/
theorem existsUnique_complexGaussianReverseWaterLevel_eq (eig : ι → ℝ)
    {D : ℝ} (hD0 : 0 < D) (hD_lt : D < ∑ i : ι, max 0 (eig i)) :
    ∃! γ : ℝ, 0 < γ ∧ complexGaussianDistAtLevel eig γ = D := by
  let b : ℝ := 1 + ∑ i : ι, max 0 (eig i)
  have hb_nonneg : 0 ≤ b := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)
  have hlow : complexGaussianDistAtLevel eig 0 ≤ D := by
    rw [complexGaussianDistAtLevel_of_nonpos eig le_rfl]; exact hD0.le
  have hhigh : D ≤ complexGaussianDistAtLevel eig b := by
    have hbeq : complexGaussianDistAtLevel eig b = ∑ i : ι, max 0 (eig i) := by
      rw [complexGaussianDistAtLevel_def]
      exact Finset.sum_congr rfl fun i _ ↦ min_eq_right
        ((Finset.single_le_sum (fun _ _ ↦ le_max_left _ _) (Finset.mem_univ i)).trans
          ((le_add_of_nonneg_left zero_le_one).trans (le_max_right 0 b)))
    exact hD_lt.le.trans_eq hbeq.symm
  obtain ⟨γ, hγ_mem, hγ_eq⟩ := intermediate_value_Icc hb_nonneg
    (continuous_complexGaussianDistAtLevel eig).continuousOn ⟨hlow, hhigh⟩
  have hγ_pos : 0 < γ := lt_of_le_of_ne hγ_mem.1 fun h0 ↦ by
    rw [← h0, complexGaussianDistAtLevel_of_nonpos eig le_rfl] at hγ_eq; linarith
  refine ⟨γ, ⟨hγ_pos, hγ_eq⟩, fun γ' ⟨hγ'_pos, hγ'_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy γ' γ with hlt | rfl | hgt
  · exact False.elim ((complexGaussianDistAtLevel_strictMono_of_lt_sum hγ'_pos.le hlt
      (hγ'_eq.symm ▸ hD_lt)).ne (hγ'_eq.trans hγ_eq.symm))
  · rfl
  · exact False.elim ((complexGaussianDistAtLevel_strictMono_of_lt_sum hγ_pos.le hgt
      (hγ_eq.symm ▸ hD_lt)).ne (hγ_eq.trans hγ'_eq.symm))

/-- Canonical backward reverse-waterfilling level `sSup {γ | 0 < γ ∧ dist eig γ ≤ D}`. -/
def complexGaussianReverseWaterLevel (eig : ι → ℝ) (D : ℝ) : ℝ :=
  sSup {γ : ℝ | 0 < γ ∧ complexGaussianDistAtLevel eig γ ≤ D}

/-- Definitional unfolding of `complexGaussianReverseWaterLevel`. -/
lemma complexGaussianReverseWaterLevel_def (eig : ι → ℝ) (D : ℝ) :
    complexGaussianReverseWaterLevel eig D =
      sSup {γ : ℝ | 0 < γ ∧ complexGaussianDistAtLevel eig γ ≤ D} := by rfl

/-- Uniqueness characterization for `complexGaussianReverseWaterLevel`. -/
theorem complexGaussianReverseWaterLevel_unique {eig : ι → ℝ} {D γ₀ : ℝ}
    (hD_lt : D < ∑ i : ι, max 0 (eig i))
    (hγ₀_pos : 0 < γ₀) (hγ₀_dist : complexGaussianDistAtLevel eig γ₀ = D) :
    complexGaussianReverseWaterLevel eig D = γ₀ := by
  have hS_eq : {γ : ℝ | 0 < γ ∧ complexGaussianDistAtLevel eig γ ≤ D} = Set.Ioc 0 γ₀ := by
    ext γ; simp only [Set.mem_ofPred_eq, Set.mem_Ioc, and_congr_right_iff]
    refine fun _ ↦ ⟨fun hdist ↦ ?_, fun hle ↦
      (monotone_complexGaussianDistAtLevel eig hle).trans_eq hγ₀_dist⟩
    by_contra hlt; push Not at hlt
    linarith [complexGaussianDistAtLevel_strictMono_of_lt_sum hγ₀_pos.le hlt
      (hγ₀_dist.symm ▸ hD_lt)]
  rw [complexGaussianReverseWaterLevel_def, hS_eq, csSup_Ioc hγ₀_pos]

/-- When `0 < D < ∑ i, max 0 (eig i)`, `0 < complexGaussianReverseWaterLevel eig D`. -/
theorem complexGaussianReverseWaterLevel_pos {eig : ι → ℝ} {D : ℝ}
    (hD0 : 0 < D) (hD_lt : D < ∑ i : ι, max 0 (eig i)) :
    0 < complexGaussianReverseWaterLevel eig D := by
  obtain ⟨γ₀, ⟨hγ₀_pos, hγ₀_dist⟩, _⟩ :=
    existsUnique_complexGaussianReverseWaterLevel_eq eig hD0 hD_lt
  rwa [complexGaussianReverseWaterLevel_unique hD_lt hγ₀_pos hγ₀_dist]

/-- When `0 < D < ∑ i, max 0 (eig i)`, `complexGaussianDistAtLevel` at the reverse water level
equals `D`. -/
theorem complexGaussianDistAtLevel_reverseWaterLevel {eig : ι → ℝ} {D : ℝ}
    (hD0 : 0 < D) (hD_lt : D < ∑ i : ι, max 0 (eig i)) :
    complexGaussianDistAtLevel eig (complexGaussianReverseWaterLevel eig D) = D := by
  obtain ⟨γ₀, ⟨hγ₀_pos, hγ₀_dist⟩, _⟩ :=
    existsUnique_complexGaussianReverseWaterLevel_eq eig hD0 hD_lt
  rwa [complexGaussianReverseWaterLevel_unique hD_lt hγ₀_pos hγ₀_dist]

/-- When `∑ i, max 0 (eig i) ≤ D`, `complexGaussianReverseWaterLevel eig D = 0`. -/
theorem complexGaussianReverseWaterLevel_eq_zero_of_sum_le {eig : ι → ℝ} {D : ℝ}
    (hD : ∑ i : ι, max 0 (eig i) ≤ D) : complexGaussianReverseWaterLevel eig D = 0 := by
  have hS_eq : {γ : ℝ | 0 < γ ∧ complexGaussianDistAtLevel eig γ ≤ D} = Set.Ioi 0 := by
    ext γ; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, and_iff_left_iff_imp]
    exact fun _ ↦ (complexGaussianDistAtLevel_le_sum eig γ).trans hD
  rw [complexGaussianReverseWaterLevel_def, hS_eq]
  exact Real.sSup_of_not_bddAbove fun ⟨b, hb⟩ ↦ by
    have hle := hb (lt_of_lt_of_le zero_lt_one (le_max_left 1 (b + 1)))
    linarith [le_max_right 1 (b + 1)]

/-- Eigenvalue-parameterized reverse-waterfilling rate-distortion function (in bits). -/
def complexGaussianRateDistortionFromEig (eig : ι → ℝ) (D : ℝ) : ℝ :=
  complexGaussianRateAtLevel eig (complexGaussianReverseWaterLevel eig D)

/-- Definitional unfolding of `complexGaussianRateDistortionFromEig`. -/
lemma complexGaussianRateDistortionFromEig_def (eig : ι → ℝ) (D : ℝ) :
    complexGaussianRateDistortionFromEig eig D =
      complexGaussianRateAtLevel eig (complexGaussianReverseWaterLevel eig D) := by rfl

/-- `complexGaussianRateDistortionFromEig eig D` is always nonnegative. -/
theorem complexGaussianRateDistortionFromEig_nonneg (eig : ι → ℝ) (D : ℝ) :
    0 ≤ complexGaussianRateDistortionFromEig eig D := complexGaussianRateAtLevel_nonneg eig _

/-- When `∑ i, max 0 (eig i) ≤ D`, `complexGaussianRateDistortionFromEig eig D = 0`. -/
theorem complexGaussianRateDistortionFromEig_eq_zero_of_sum_le {eig : ι → ℝ} {D : ℝ}
    (hD : ∑ i : ι, max 0 (eig i) ≤ D) : complexGaussianRateDistortionFromEig eig D = 0 := by
  rw [complexGaussianRateDistortionFromEig_def,
    complexGaussianReverseWaterLevel_eq_zero_of_sum_le hD,
    complexGaussianRateAtLevel_of_nonpos eig le_rfl]

/-- `complexGaussianRateDistortionFromEig eig` is antitone on `(0, ∞)`. -/
theorem complexGaussianRateDistortionFromEig_antiOn (eig : ι → ℝ) :
    AntitoneOn (complexGaussianRateDistortionFromEig eig) (Set.Ioi 0) := by
  intro D₁ hD₁ D₂ hD₂ hle
  rcases le_or_gt (∑ i : ι, max 0 (eig i)) D₂ with hsum₂ | hsum₂
  · rw [complexGaussianRateDistortionFromEig_eq_zero_of_sum_le hsum₂]
    exact complexGaussianRateDistortionFromEig_nonneg eig D₁
  · have hsum₁ := hle.trans_lt hsum₂
    have hγ₁ := complexGaussianReverseWaterLevel_pos hD₁ hsum₁
    have hγ₂ := complexGaussianReverseWaterLevel_pos hD₂ hsum₂
    have hD₂_eq := complexGaussianDistAtLevel_reverseWaterLevel hD₂ hsum₂
    have hγ_le : complexGaussianReverseWaterLevel eig D₁ ≤
        complexGaussianReverseWaterLevel eig D₂ := by
      rw [complexGaussianReverseWaterLevel_def, complexGaussianReverseWaterLevel_def]
      refine csSup_le ⟨complexGaussianReverseWaterLevel eig D₁, hγ₁,
        (complexGaussianDistAtLevel_reverseWaterLevel hD₁ hsum₁).le⟩ ?_
      rintro γ ⟨hγ_pos, hdist⟩
      refine le_csSup ⟨complexGaussianReverseWaterLevel eig D₂, fun γ' ⟨_, hdist'⟩ ↦ ?_⟩
        ⟨hγ_pos, hdist.trans hle⟩
      by_contra hlt; push Not at hlt
      linarith [complexGaussianDistAtLevel_strictMono_of_lt_sum hγ₂.le hlt (hD₂_eq.symm ▸ hsum₂)]
    exact complexGaussianRateAtLevel_antitoneOn eig hγ₁ hγ₂ hγ_le

private lemma kkt_scalar_ineq {γ lam d : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) (hd : 0 < d) :
    γ * (max 0 (Real.log (lam / γ)) - max 0 (Real.log (lam / d))) ≤ d - min γ lam := by
  rcases le_or_gt lam γ with hlam_γ | hγ_lam
  · rw [min_eq_right hlam_γ, max_eq_left (Real.log_nonpos (div_pos hlam hγ).le
      ((div_le_one hγ).mpr hlam_γ)), zero_sub]
    rcases le_or_gt lam d with hlam_d | hd_lam
    · rw [max_eq_left (Real.log_nonpos (div_pos hlam hd).le ((div_le_one hd).mpr hlam_d)),
        neg_zero, mul_zero]; linarith
    · have hlog2 := max_eq_right (Real.log_nonneg ((one_le_div hd).mpr hd_lam.le))
      have hsub1 := Real.log_le_sub_one_of_pos (div_pos hd hlam)
      rw [← inv_div lam d, Real.log_inv, inv_div] at hsub1
      have hmul : lam - d ≤ γ * Real.log (lam / d) := calc
        lam - d = lam * (1 - d / lam) := by field_simp [hlam.ne']
        _ ≤ lam * Real.log (lam / d) := mul_le_mul_of_nonneg_left (by linarith) hlam.le
        _ ≤ γ * Real.log (lam / d) :=
            mul_le_mul_of_nonneg_right hlam_γ (Real.log_nonneg ((one_le_div hd).mpr hd_lam.le))
      rw [hlog2]; linarith
  · have hlog1 := max_eq_right (Real.log_nonneg ((one_le_div hγ).mpr hγ_lam.le))
    have hdiff_le : Real.log (lam / γ) - max 0 (Real.log (lam / d)) ≤ Real.log (d / γ) := by
      have hsub : Real.log (lam / γ) - Real.log (lam / d) = Real.log (d / γ) := by
        rw [Real.log_div hlam.ne' hγ.ne', Real.log_div hlam.ne' hd.ne',
          Real.log_div hd.ne' hγ.ne']; ring
      linarith [le_max_right (0 : ℝ) (Real.log (lam / d))]
    have hmul_le : γ * Real.log (d / γ) ≤ d - γ := by
      have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hd hγ)) hγ.le
      have h2 : γ * (d / γ - 1) = d - γ := by field_simp [hγ.ne']
      linarith
    rw [min_eq_left hγ_lam.le, hlog1]
    exact (mul_le_mul_of_nonneg_left hdiff_le hγ.le).trans hmul_le

private lemma kkt_sum_ineq {eig d : ι → ℝ} (hd_nn : ∀ i, 0 ≤ d i)
    (hd_pos : ∀ i, 0 < eig i → 0 < d i) {γ : ℝ} (hγ : 0 < γ) :
    γ * Real.log 2 *
      (complexGaussianRateAtLevel eig γ -
        ∑ i : ι, if 0 < eig i then max 0 (Real.logb 2 (eig i / d i)) else 0) ≤
      (∑ i : ι, d i) - complexGaussianDistAtLevel eig γ := by
  rw [complexGaussianRateAtLevel_apply_of_pos eig hγ, complexGaussianDistAtLevel_def,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : 0 < eig i
  · simp only [hi, ↓reduceIte, max_eq_right hi.le, max_eq_right hγ.le]
    have hmul_max (x : ℝ) : Real.log 2 * max 0 (x / Real.log 2) = max 0 x := by
      rw [mul_max_of_nonneg _ _ log_two_pos_cg.le, mul_zero,
        mul_div_cancel₀ _ log_two_pos_cg.ne']
    rw [mul_assoc, Real.logb, Real.logb, mul_sub, hmul_max, hmul_max]
    exact kkt_scalar_ineq hγ hi (hd_pos i hi)
  · simp only [hi, ↓reduceIte, sub_self, mul_zero, max_eq_left (not_lt.mp hi),
      min_eq_right (le_max_left 0 γ), sub_zero]
    exact hd_nn i

/-- **KKT global optimality for forward reverse waterfilling**: any coordinate distortion profile
`d` satisfying rate constraint `R` has total distortion at least
`complexGaussianDistortionRateFromEig eig R`. -/
theorem complexGaussianDistortionRateFromEig_le_sum_of_rate_le {eig d : ι → ℝ}
    (hd_nn : ∀ i, 0 ≤ d i) (hd_pos : ∀ i, 0 < eig i → 0 < d i) {R : ℝ} (hR : 0 ≤ R)
    (h_rate : (∑ i : ι, if 0 < eig i then max 0 (Real.logb 2 (eig i / d i)) else 0) ≤ R) :
    complexGaussianDistortionRateFromEig eig R ≤ ∑ i : ι, d i := by
  by_cases heig : ∃ i, 0 < eig i
  · rcases hR.eq_or_lt with rfl | hR_pos
    · rw [complexGaussianDistortionRateFromEig_zero]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : 0 < eig i
      · have hs := (Finset.single_le_sum (fun j _ ↦ ite_pos_logb_nonneg (eig j) (d j))
          (Finset.mem_univ i)).trans h_rate
        simp only [hi, ↓reduceIte] at hs
        have hle := (Real.logb_nonpos_iff one_lt_two (div_pos hi (hd_pos i hi))).mp
          (max_eq_left_iff.mp (le_antisymm hs (le_max_left _ _)))
        rw [div_le_one (hd_pos i hi)] at hle; exact (max_eq_right hi.le).trans_le hle
      · rw [max_eq_left (not_lt.mp hi)]; exact hd_nn i
    · have hγ := complexGaussianWaterLevel_pos heig hR
      have hkkt := kkt_sum_ineq hd_nn hd_pos hγ
      rw [complexGaussianRateAtLevel_waterLevel heig hR_pos] at hkkt
      have hnn := mul_nonneg (mul_nonneg hγ.le log_two_pos_cg.le) (sub_nonneg.mpr h_rate)
      rw [complexGaussianDistortionRateFromEig_def]; linarith
  · push Not at heig
    rw [complexGaussianDistortionRateFromEig_def,
      complexGaussianDistAtLevel_eq_zero_of_nonpos_eig heig]
    exact Finset.sum_nonneg fun i _ ↦ hd_nn i

/-- **KKT global optimality for backward reverse waterfilling**: any coordinate distortion profile
`d` with `∑ i, d i ≤ D` has rate at least `complexGaussianRateDistortionFromEig eig D`
(for `0 < D`, or for all `0 ≤ D` when `∀ i, eig i ≤ 0`). -/
theorem complexGaussianRateDistortionFromEig_le_of_sum_le {eig d : ι → ℝ}
    (hd_nn : ∀ i, 0 ≤ d i) (hd_pos : ∀ i, 0 < eig i → 0 < d i)
    {D : ℝ} (hD : 0 < D ∨ ∀ i, eig i ≤ 0) (h_sum : ∑ i : ι, d i ≤ D) :
    complexGaussianRateDistortionFromEig eig D ≤
      ∑ i : ι, if 0 < eig i then max 0 (Real.logb 2 (eig i / d i)) else 0 := by
  rcases le_or_gt (∑ i : ι, max 0 (eig i)) D with hbig | hD_lt
  · rw [complexGaussianRateDistortionFromEig_eq_zero_of_sum_le hbig]
    exact Finset.sum_nonneg fun i _ ↦ ite_pos_logb_nonneg (eig i) (d i)
  · have hD_pos : 0 < D := hD.elim id fun hnp ↦ by
      have hs0 : ∑ i : ι, max 0 (eig i) = 0 := Finset.sum_eq_zero fun i _ ↦ max_eq_left (hnp i)
      have hsum_nn : 0 ≤ ∑ i : ι, d i := Finset.sum_nonneg fun i _ ↦ hd_nn i
      linarith
    set γ := complexGaussianReverseWaterLevel eig D
    have hγ := complexGaussianReverseWaterLevel_pos hD_pos hD_lt
    have hkkt := kkt_sum_ineq hd_nn hd_pos hγ
    rw [complexGaussianDistAtLevel_reverseWaterLevel hD_pos hD_lt] at hkkt
    have hnp : γ * Real.log 2 * (complexGaussianRateAtLevel eig γ -
        ∑ i : ι, if 0 < eig i then max 0 (Real.logb 2 (eig i / d i)) else 0) ≤ 0 := by linarith
    have hdiv := nonpos_of_mul_nonpos_right hnp (mul_pos hγ log_two_pos_cg)
    rw [complexGaussianRateDistortionFromEig_def]; linarith

private lemma sum_comp_eq_of_map_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {f₁ : ι₁ → ℝ} {f₂ : ι₂ → ℝ} (h : Finset.univ.val.map f₁ = Finset.univ.val.map f₂)
    (g : ℝ → ℝ) : ∑ i : ι₁, g (f₁ i) = ∑ j : ι₂, g (f₂ j) := by
  have hm := congrArg (Multiset.map g) h
  rw [Multiset.map_map, Multiset.map_map] at hm
  simpa only [Finset.sum_eq_multiset_sum, Function.comp_apply] using congrArg Multiset.sum hm

/-- Multiset invariance of `complexGaussianRateAtLevel`. -/
theorem complexGaussianRateAtLevel_eq_of_map_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {eig₁ : ι₁ → ℝ} {eig₂ : ι₂ → ℝ}
    (h : Finset.univ.val.map eig₁ = Finset.univ.val.map eig₂) (γ : ℝ) :
    complexGaussianRateAtLevel eig₁ γ = complexGaussianRateAtLevel eig₂ γ := by
  rw [complexGaussianRateAtLevel_def, complexGaussianRateAtLevel_def]; split_ifs
  · exact sum_comp_eq_of_map_eq h fun x ↦ if 0 < x then max 0 (Real.logb 2 (x / γ)) else 0
  · rfl

/-- Multiset invariance of `complexGaussianDistAtLevel`. -/
theorem complexGaussianDistAtLevel_eq_of_map_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {eig₁ : ι₁ → ℝ} {eig₂ : ι₂ → ℝ}
    (h : Finset.univ.val.map eig₁ = Finset.univ.val.map eig₂) (γ : ℝ) :
    complexGaussianDistAtLevel eig₁ γ = complexGaussianDistAtLevel eig₂ γ :=
  sum_comp_eq_of_map_eq h fun x ↦ min (max 0 γ) (max 0 x)

/-- Multiset invariance of `complexGaussianWaterLevel`. -/
theorem complexGaussianWaterLevel_eq_of_map_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {eig₁ : ι₁ → ℝ} {eig₂ : ι₂ → ℝ}
    (h : Finset.univ.val.map eig₁ = Finset.univ.val.map eig₂) (R : ℝ) :
    complexGaussianWaterLevel eig₁ R = complexGaussianWaterLevel eig₂ R := by
  simp_rw [complexGaussianWaterLevel_def, complexGaussianRateAtLevel_eq_of_map_eq h]

/-- Multiset invariance of `complexGaussianDistortionRateFromEig`. -/
theorem complexGaussianDistortionRateFromEig_eq_of_map_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {eig₁ : ι₁ → ℝ} {eig₂ : ι₂ → ℝ}
    (h : Finset.univ.val.map eig₁ = Finset.univ.val.map eig₂) (R : ℝ) :
    complexGaussianDistortionRateFromEig eig₁ R = complexGaussianDistortionRateFromEig eig₂ R := by
  rw [complexGaussianDistortionRateFromEig_def, complexGaussianDistortionRateFromEig_def,
    complexGaussianWaterLevel_eq_of_map_eq h, complexGaussianDistAtLevel_eq_of_map_eq h]

/-- Multiset invariance of `complexGaussianReverseWaterLevel`. -/
theorem complexGaussianReverseWaterLevel_eq_of_map_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {eig₁ : ι₁ → ℝ} {eig₂ : ι₂ → ℝ}
    (h : Finset.univ.val.map eig₁ = Finset.univ.val.map eig₂) (D : ℝ) :
    complexGaussianReverseWaterLevel eig₁ D = complexGaussianReverseWaterLevel eig₂ D := by
  simp_rw [complexGaussianReverseWaterLevel_def, complexGaussianDistAtLevel_eq_of_map_eq h]

/-- Multiset invariance of `complexGaussianRateDistortionFromEig`. -/
theorem complexGaussianRateDistortionFromEig_eq_of_map_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {eig₁ : ι₁ → ℝ} {eig₂ : ι₂ → ℝ}
    (h : Finset.univ.val.map eig₁ = Finset.univ.val.map eig₂) (D : ℝ) :
    complexGaussianRateDistortionFromEig eig₁ D = complexGaussianRateDistortionFromEig eig₂ D := by
  rw [complexGaussianRateDistortionFromEig_def, complexGaussianRateDistortionFromEig_def,
    complexGaussianReverseWaterLevel_eq_of_map_eq h, complexGaussianRateAtLevel_eq_of_map_eq h]

section MatrixRateDistortion

variable [DecidableEq ι]

private lemma re_trace_eq_sum_max_zero_eigenvalues {C : Matrix ι ι ℂ} (hC : C.PosSemidef) :
    ∑ i : ι, max 0 (hC.isHermitian.eigenvalues i) = C.trace.re := by
  have htr : C.trace = ∑ i : ι, (hC.isHermitian.eigenvalues i : ℂ) := by
    simpa using hC.isHermitian.trace_pow_eq_sum_eigenvalues_pow 1
  have hre : C.trace.re = ∑ i : ι, hC.isHermitian.eigenvalues i := by
    simpa [Complex.re_sum] using congrArg Complex.re htr
  rw [hre]; exact Finset.sum_congr rfl fun i _ ↦ max_eq_right (hC.eigenvalues_nonneg i)

/-- Matrix-level complex Gaussian distortion-rate function `D(C, R)` (mean-square error) for
covariance `C : Matrix ι ι ℂ` and rate `R : ℝ` (in bits). -/
def complexGaussianDistortionRate (C : Matrix ι ι ℂ) (R : ℝ) : ℝ :=
  @dite ℝ C.PosSemidef (Classical.propDecidable _)
    (fun hC ↦ complexGaussianDistortionRateFromEig hC.isHermitian.eigenvalues R)
    (fun _ ↦ 0)

/-- Definitional unfolding of `complexGaussianDistortionRate`. -/
lemma complexGaussianDistortionRate_def (C : Matrix ι ι ℂ) (R : ℝ) :
    complexGaussianDistortionRate C R =
      @dite ℝ C.PosSemidef (Classical.propDecidable _)
        (fun hC ↦ complexGaussianDistortionRateFromEig hC.isHermitian.eigenvalues R)
        (fun _ ↦ 0) := by rfl

/-- Evaluation of `complexGaussianDistortionRate` on a positive-semidefinite covariance matrix. -/
theorem complexGaussianDistortionRate_of_posSemidef {C : Matrix ι ι ℂ} (hC : C.PosSemidef)
    (R : ℝ) : complexGaussianDistortionRate C R =
      complexGaussianDistortionRateFromEig hC.isHermitian.eigenvalues R := by
  rw [complexGaussianDistortionRate_def]; split_ifs; rfl

/-- Evaluation of `complexGaussianDistortionRate` when `¬ C.PosSemidef`. -/
theorem complexGaussianDistortionRate_of_not_posSemidef {C : Matrix ι ι ℂ} (hC : ¬ C.PosSemidef)
    (R : ℝ) : complexGaussianDistortionRate C R = 0 := by
  rw [complexGaussianDistortionRate_def]; split_ifs; rfl

/-- `complexGaussianDistortionRate 0 R = 0` for all `R`. -/
@[simp, grind =]
theorem complexGaussianDistortionRate_zero (R : ℝ) :
    complexGaussianDistortionRate (0 : Matrix ι ι ℂ) R = 0 := by
  rw [complexGaussianDistortionRate_of_posSemidef Matrix.PosSemidef.zero,
    complexGaussianDistortionRateFromEig_def]
  exact complexGaussianDistAtLevel_eq_zero_of_nonpos_eig (fun i ↦ by
    simpa using ((Matrix.PosSemidef.zero (n := ι) (R := ℂ)).isHermitian.eigenvalues_eq i).le) _

/-- `complexGaussianDistortionRate C R` is always nonnegative. -/
theorem complexGaussianDistortionRate_nonneg (C : Matrix ι ι ℂ) (R : ℝ) :
    0 ≤ complexGaussianDistortionRate C R := by
  by_cases hC : C.PosSemidef
  · rw [complexGaussianDistortionRate_of_posSemidef hC]
    exact complexGaussianDistortionRateFromEig_nonneg _ _
  · rw [complexGaussianDistortionRate_of_not_posSemidef hC]

/-- For `C.PosSemidef`, `complexGaussianDistortionRate C R ≤ C.trace.re`. -/
theorem complexGaussianDistortionRate_le_trace {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (R : ℝ) :
    complexGaussianDistortionRate C R ≤ C.trace.re := by
  rw [complexGaussianDistortionRate_of_posSemidef hC, ← re_trace_eq_sum_max_zero_eigenvalues hC]
  exact complexGaussianDistortionRateFromEig_le_sum _ _

/-- At zero rate `R = 0`, `complexGaussianDistortionRate C 0 = C.trace.re` for `C.PosSemidef`. -/
@[simp, grind =]
theorem complexGaussianDistortionRate_at_zero_rate {C : Matrix ι ι ℂ} (hC : C.PosSemidef) :
    complexGaussianDistortionRate C 0 = C.trace.re := by
  rw [complexGaussianDistortionRate_of_posSemidef hC, complexGaussianDistortionRateFromEig_zero,
    re_trace_eq_sum_max_zero_eigenvalues hC]

/-- `complexGaussianDistortionRate C` is antitone on `[0, ∞)`. -/
theorem complexGaussianDistortionRate_antiOn (C : Matrix ι ι ℂ) :
    AntitoneOn (complexGaussianDistortionRate C) (Set.Ici 0) := by
  intro R₁ hR₁ R₂ hR₂ hle
  by_cases hC : C.PosSemidef
  · rw [complexGaussianDistortionRate_of_posSemidef hC,
      complexGaussianDistortionRate_of_posSemidef hC]
    exact complexGaussianDistortionRateFromEig_antiOn _ hR₁ hR₂ hle
  · rw [complexGaussianDistortionRate_of_not_posSemidef hC,
      complexGaussianDistortionRate_of_not_posSemidef hC]

/-- Matrix-level complex Gaussian rate-distortion function `R(C, D)` (in bits). -/
def complexGaussianRateDistortion (C : Matrix ι ι ℂ) (D : ℝ) : ℝ :=
  @dite ℝ C.PosSemidef (Classical.propDecidable _)
    (fun hC ↦ complexGaussianRateDistortionFromEig hC.isHermitian.eigenvalues D)
    (fun _ ↦ 0)

/-- Definitional unfolding of `complexGaussianRateDistortion`. -/
lemma complexGaussianRateDistortion_def (C : Matrix ι ι ℂ) (D : ℝ) :
    complexGaussianRateDistortion C D =
      @dite ℝ C.PosSemidef (Classical.propDecidable _)
        (fun hC ↦ complexGaussianRateDistortionFromEig hC.isHermitian.eigenvalues D)
        (fun _ ↦ 0) := by rfl

/-- Evaluation of `complexGaussianRateDistortion` on a positive-semidefinite covariance matrix. -/
theorem complexGaussianRateDistortion_of_posSemidef {C : Matrix ι ι ℂ} (hC : C.PosSemidef)
    (D : ℝ) : complexGaussianRateDistortion C D =
      complexGaussianRateDistortionFromEig hC.isHermitian.eigenvalues D := by
  rw [complexGaussianRateDistortion_def]; split_ifs; rfl

/-- Evaluation of `complexGaussianRateDistortion` when `¬ C.PosSemidef`. -/
theorem complexGaussianRateDistortion_of_not_posSemidef {C : Matrix ι ι ℂ} (hC : ¬ C.PosSemidef)
    (D : ℝ) : complexGaussianRateDistortion C D = 0 := by
  rw [complexGaussianRateDistortion_def]; split_ifs; rfl

/-- `complexGaussianRateDistortion 0 D = 0` for all `D`. -/
@[simp, grind =]
theorem complexGaussianRateDistortion_zero (D : ℝ) :
    complexGaussianRateDistortion (0 : Matrix ι ι ℂ) D = 0 := by
  rw [complexGaussianRateDistortion_of_posSemidef Matrix.PosSemidef.zero,
    complexGaussianRateDistortionFromEig_def, complexGaussianRateAtLevel_eq_zero_of_nonpos_eig
      fun i ↦ by simpa using ((Matrix.PosSemidef.zero (n := ι) (R := ℂ)).isHermitian.eigenvalues_eq
        i).le]

/-- `complexGaussianRateDistortion C D` is always nonnegative. -/
theorem complexGaussianRateDistortion_nonneg (C : Matrix ι ι ℂ) (D : ℝ) :
    0 ≤ complexGaussianRateDistortion C D := by
  by_cases hC : C.PosSemidef
  · rw [complexGaussianRateDistortion_of_posSemidef hC]
    exact complexGaussianRateDistortionFromEig_nonneg _ _
  · rw [complexGaussianRateDistortion_of_not_posSemidef hC]

/-- When `C.PosSemidef` and `C.trace.re ≤ D`, `complexGaussianRateDistortion C D = 0`. -/
theorem complexGaussianRateDistortion_eq_zero_of_trace_le {C : Matrix ι ι ℂ} (hC : C.PosSemidef)
    {D : ℝ} (hD : C.trace.re ≤ D) : complexGaussianRateDistortion C D = 0 := by
  rw [complexGaussianRateDistortion_of_posSemidef hC]
  exact complexGaussianRateDistortionFromEig_eq_zero_of_sum_le
    ((re_trace_eq_sum_max_zero_eigenvalues hC).trans_le hD)

/-- `complexGaussianRateDistortion C` is antitone on `(0, ∞)`. -/
theorem complexGaussianRateDistortion_antiOn (C : Matrix ι ι ℂ) :
    AntitoneOn (complexGaussianRateDistortion C) (Set.Ioi 0) := by
  intro D₁ hD₁ D₂ hD₂ hle
  by_cases hC : C.PosSemidef
  · rw [complexGaussianRateDistortion_of_posSemidef hC,
      complexGaussianRateDistortion_of_posSemidef hC]
    exact complexGaussianRateDistortionFromEig_antiOn _ hD₁ hD₂ hle
  · rw [complexGaussianRateDistortion_of_not_posSemidef hC,
      complexGaussianRateDistortion_of_not_posSemidef hC]

end MatrixRateDistortion

end ReverseWaterfilling

/-! ### Section 3: Vector complex Gaussian rate-distortion converse -/

section Converse

private def unitaryMulVecEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1) : (ι → ℂ) ≃ᵐ (ι → ℂ) where
  toFun z := U *ᵥ z
  invFun z := Uᴴ *ᵥ z
  left_inv z := by dsimp only; rw [Matrix.mulVec_mulVec, hU₂, Matrix.one_mulVec]
  right_inv z := by dsimp only; rw [Matrix.mulVec_mulVec, hU₁, Matrix.one_mulVec]
  measurable_toFun := (continuous_pi fun _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
    continuous_const.mul (continuous_apply j)).measurable
  measurable_invFun := (continuous_pi fun _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
    continuous_const.mul (continuous_apply j)).measurable

private lemma sum_norm_sq_mulVec_of_conjTranspose_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (z : ι → ℂ) :
    ∑ i : ι, ‖(U *ᵥ z) i‖ ^ 2 = ∑ i : ι, ‖z i‖ ^ 2 := by
  have hre (w : ι → ℂ) : ∑ i : ι, ‖w i‖ ^ 2 = (star w ⬝ᵥ w).re := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_sq_eq_re_mul_star, mul_comm]
  have hquad : star (U *ᵥ z) ⬝ᵥ (U *ᵥ z) = star z ⬝ᵥ ((Uᴴ * U) *ᵥ z) := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  rw [hre, hre, hquad, hU, Matrix.one_mulVec]

private lemma klDiv_map_measurableEquiv_cg {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma mutualInfo_map_prodCongr_cg {α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    (ρ : Measure (α₁ × α₂)) [IsProbabilityMeasure ρ] (e₁ : α₁ ≃ᵐ β₁) (e₂ : α₂ ≃ᵐ β₂) :
    mutualInfo (ρ.map (e₁.prodCongr e₂)) = mutualInfo ρ := by
  have hfst : (ρ.map (e₁.prodCongr e₂)).fst = ρ.fst.map e₁ := by
    rw [Measure.fst, Measure.map_map measurable_fst (e₁.prodCongr e₂).measurable]
    change ρ.map (e₁ ∘ Prod.fst) = (ρ.map Prod.fst).map e₁
    rw [Measure.map_map e₁.measurable measurable_fst]
  have hsnd : (ρ.map (e₁.prodCongr e₂)).snd = ρ.snd.map e₂ := by
    rw [Measure.snd, Measure.map_map measurable_snd (e₁.prodCongr e₂).measurable]
    change ρ.map (e₂ ∘ Prod.snd) = (ρ.map Prod.snd).map e₂
    rw [Measure.map_map e₂.measurable measurable_snd]
  rw [mutualInfo_def, mutualInfo_def, hfst, hsnd,
    Measure.map_prod_map _ _ e₁.measurable e₂.measurable]
  exact klDiv_map_measurableEquiv_cg ρ (ρ.fst.prod ρ.snd) (e₁.prodCongr e₂)

private lemma exists_pos_eigenvalue_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (hC0 : C ≠ 0) :
    ∃ i : ι, 0 < hC.isHermitian.eigenvalues i := by
  by_contra hnone; push Not at hnone
  apply hC0
  have heq : (RCLike.ofReal ∘ hC.isHermitian.eigenvalues : ι → ℂ) = 0 := by
    ext i; simp [le_antisymm (hnone i) (hC.eigenvalues_nonneg i)]
  have hspec := hC.isHermitian.spectral_theorem
  rw [heq] at hspec; simpa using hspec

private lemma map_conjTranspose_eigenvectorUnitary_properComplex {ι : Type*} [Fintype ι]
    [DecidableEq ι] {C : Matrix ι ι ℂ} (hC : C.PosSemidef) :
    (TauCeti.Probability.properComplexGaussianMeasure 0 C).map
        (fun z ↦ (hC.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ z) =
      TauCeti.Probability.properComplexGaussianMeasure 0
        (Matrix.diagonal fun i ↦ (hC.isHermitian.eigenvalues i : ℂ)) := by
  let U : Matrix ι ι ℂ := hC.isHermitian.eigenvectorUnitary
  have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure (0 : ι → ℂ) hC Uᴴ 0
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hC.isHermitian.eigenvectorUnitary
  have hcov : Uᴴ * C * Uᴴᴴ = Matrix.diagonal fun i ↦ (hC.isHermitian.eigenvalues i : ℂ) := by
    have hspec := hC.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    conv_lhs => rw [hspec]
    rw [Matrix.conjTranspose_conjTranspose]
    calc Uᴴ * (U * Matrix.diagonal (RCLike.ofReal ∘ hC.isHermitian.eigenvalues) * Uᴴ) * U
        = (Uᴴ * U) * Matrix.diagonal (RCLike.ofReal ∘ hC.isHermitian.eigenvalues) * (Uᴴ * U) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal fun i ↦ (hC.isHermitian.eigenvalues i : ℂ) := by
          rw [hU, Matrix.one_mul, Matrix.mul_one]; rfl
  simpa only [Matrix.mulVec_zero, add_zero, hcov] using haff

private lemma eigCoord_zero_dist_imp_mutualInfo_top {ι : Type*} [Fintype ι] [DecidableEq ι]
    {eig : ι → ℝ} (heig : ∀ i, 0 ≤ eig i)
    {ρ : Measure ((ι → ℂ) × (ι → ℂ))} [IsProbabilityMeasure ρ]
    (h_fst : ρ.fst = TauCeti.Probability.properComplexGaussianMeasure 0
      (Matrix.diagonal fun i ↦ (eig i : ℂ)))
    {i₀ : ι} (hi₀ : 0 < eig i₀)
    (hint : Integrable (fun p : (ι → ℂ) × (ι → ℂ) ↦ ‖p.1 i₀ - p.2 i₀‖ ^ 2) ρ)
    (h0 : ∫ p : (ι → ℂ) × (ι → ℂ), ‖p.1 i₀ - p.2 i₀‖ ^ 2 ∂ρ = 0) :
    mutualInfo ρ = ⊤ := by
  have hae : ∀ᵐ p ∂ρ, ‖p.1 i₀ - p.2 i₀‖ ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp h0
  have hae_re : ∀ᵐ p ∂ρ, (p.1 i₀).re = (p.2 i₀).re := hae.mono fun p hp ↦ by
    have hz : p.1 i₀ = p.2 i₀ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hp))
    rw [hz]
  let proj : (ι → ℂ) → ℝ := fun z ↦ (z i₀).re
  have hproj : Measurable proj := Complex.continuous_re.measurable.comp (measurable_pi_apply i₀)
  let σ : Measure (ℝ × ℝ) := ρ.map (Prod.map proj proj)
  have hdiag : MeasurableSet ({q : ℝ × ℝ | q.1 = q.2}) :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hσ_diag : σ {q : ℝ × ℝ | q.1 = q.2} = 1 := by
    rw [Measure.map_apply (hproj.prodMap hproj) hdiag]
    have hset : (Prod.map proj proj ⁻¹' {q : ℝ × ℝ | q.1 = q.2}) =ᵐ[ρ] Set.univ :=
      Filter.eventuallyEqSet_iff.mpr (hae_re.mono fun p hp ↦ by simpa [proj] using hp)
    rw [measure_congr hset, measure_univ]
  let D : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ (eig i : ℂ)
  have hD : D.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ Complex.zero_le_real.mpr (heig i)
  have hσ_fst : σ.fst = gaussianReal 0 (eig i₀ / 2).toNNReal := by
    have h1 := TauCeti.Probability.map_re_im_sub_eval_properComplexGaussianMeasure 0 hD i₀
    have h2 := congrArg (Measure.map Prod.fst) h1
    rw [Measure.map_map measurable_fst (by fun_prop), Measure.map_fst_prod, measure_univ,
      one_smul] at h2
    have hfst : σ.fst = ρ.fst.map proj := by
      rw [Measure.fst, Measure.map_map measurable_fst (hproj.prodMap hproj)]
      change ρ.map (proj ∘ Prod.fst) = (ρ.map Prod.fst).map proj
      rw [Measure.map_map hproj measurable_fst]
    rw [hfst, h_fst]
    simpa [proj, D, Function.comp_def] using h2
  have hv : (eig i₀ / 2).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; positivity
  have hσ_fst_sing : ∀ y : ℝ, σ.fst {y} = 0 := fun y ↦ by
    rw [hσ_fst, ProbabilityTheory.gaussianReal_apply 0 hv,
      Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure]
  have hprod_diag : (σ.fst.prod σ.snd) {q : ℝ × ℝ | q.1 = q.2} = 0 := by
    rw [Measure.prod_apply_symm hdiag]
    refine lintegral_eq_zero_iff' (measurable_measure_prodMk_right hdiag).aemeasurable |>.mpr
      (ae_of_all _ fun y ↦ ?_)
    have hpre : ((fun x : ℝ ↦ (x, y)) ⁻¹' {q : ℝ × ℝ | q.1 = q.2}) = {y} := by ext x; simp
    dsimp only
    rw [hpre, hσ_fst_sing y, Pi.zero_apply]
  have hnot_ac : ¬ σ ≪ σ.fst.prod σ.snd := fun hac ↦ by
    have h := hac hprod_diag; rw [hσ_diag] at h; exact one_ne_zero h
  have htop : mutualInfo σ = ⊤ := by rw [mutualInfo_def, klDiv_of_not_ac hnot_ac]
  exact top_le_iff.mp (htop.symm.trans_le (mutualInfo_map_prodMap_le ρ hproj hproj))

private lemma eigCoord_rate_le_mutualInfo {ι : Type*} [Fintype ι] [DecidableEq ι]
    {eig : ι → ℝ} (heig : ∀ i, 0 ≤ eig i)
    {ρ : Measure ((ι → ℂ) × (ι → ℂ))} [IsProbabilityMeasure ρ]
    (h_fst : ρ.fst = TauCeti.Probability.properComplexGaussianMeasure 0
      (Matrix.diagonal fun i ↦ (eig i : ℂ)))
    (hint : Integrable (fun p : (ι → ℂ) × (ι → ℂ) ↦ ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2) ρ)
    (hfin : mutualInfo ρ ≠ ⊤) :
    let d : ι → ℝ := fun i ↦ ∫ p : (ι → ℂ) × (ι → ℂ), ‖p.1 i - p.2 i‖ ^ 2 ∂ρ
    (∀ i, 0 ≤ d i) ∧ (∀ i, 0 < eig i → 0 < d i) ∧
      (∑ i : ι, d i = ∫ p : (ι → ℂ) × (ι → ℂ), ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2 ∂ρ) ∧
      (∑ i : ι, if 0 < eig i then max 0 (Real.logb 2 (eig i / d i)) else 0) ≤
        (mutualInfo ρ).toReal / Real.log 2 := by
  intro d
  have hint_coord : ∀ i : ι, Integrable (fun p : (ι → ℂ) × (ι → ℂ) ↦ ‖p.1 i - p.2 i‖ ^ 2) ρ := by
    intro i
    refine hint.mono' ?_ (ae_of_all _ fun p ↦ ?_)
    · exact ((continuous_apply i).comp continuous_fst |>.sub
        ((continuous_apply i).comp continuous_snd) |>.norm.pow 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact Finset.single_le_sum (f := fun j ↦ ‖p.1 j - p.2 j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hd_nn : ∀ i, 0 ≤ d i := fun i ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hd_pos : ∀ i, 0 < eig i → 0 < d i := fun i hi ↦
    lt_of_le_of_ne (hd_nn i) fun h0 ↦
      hfin (eigCoord_zero_dist_imp_mutualInfo_top heig h_fst hi (hint_coord i) h0.symm)
  have hd_sum : ∑ i : ι, d i = ∫ p : (ι → ℂ) × (ι → ℂ), ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2 ∂ρ :=
    (integral_finsetSum Finset.univ fun i _ ↦ hint_coord i).symm
  refine ⟨hd_nn, hd_pos, hd_sum, ?_⟩
  let S : Type _ := {i : ι // 0 < eig i ∧ d i < eig i}
  by_cases hS : IsEmpty S
  · have hzero : (∑ i : ι, if 0 < eig i then max 0 (Real.logb 2 (eig i / d i)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs with hi
      · have hle : eig i ≤ d i := by
          by_contra hlt; push Not at hlt; exact hS.false ⟨i, hi, hlt⟩
        exact max_eq_left (Real.logb_nonpos one_lt_two (div_pos hi (hd_pos i hi)).le
          ((div_le_one (hd_pos i hi)).mpr hle))
      · rfl
    rw [hzero]; exact div_nonneg ENNReal.toReal_nonneg log_two_pos_cg.le
  · let πS : (ι → ℂ) → (S → ℂ) := fun z i ↦ z i.1
    have hπS : Measurable πS := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    let ρS : Measure ((S → ℂ) × (S → ℂ)) := ρ.map (Prod.map πS πS)
    have hρS_fst : ρS.fst = TauCeti.Probability.properComplexGaussianMeasure 0
        (Matrix.diagonal fun i : S ↦ (eig i.1 : ℂ)) := by
      have hfst : ρS.fst = ρ.fst.map πS := by
        rw [Measure.fst, Measure.map_map measurable_fst (hπS.prodMap hπS)]
        change ρ.map (πS ∘ Prod.fst) = (ρ.map Prod.fst).map πS
        rw [Measure.map_map hπS measurable_fst]
      have hD : (Matrix.diagonal fun i : ι ↦ (eig i : ℂ)).PosSemidef :=
        Matrix.PosSemidef.diagonal fun i ↦ Complex.zero_le_real.mpr (heig i)
      rw [hfst, h_fst]
      change (TauCeti.Probability.properComplexGaussianMeasure 0 _).map (fun z ↦ z ∘ Subtype.val) =
        _
      rw [TauCeti.Probability.map_comp_properComplexGaussianMeasure 0 hD Subtype.val]
      congr 1; ext i j
      simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, Subtype.coe_inj]
    let CS : Matrix S S ℂ := Matrix.diagonal fun i : S ↦ (eig i.1 : ℂ)
    let CD : Matrix S S ℂ := Matrix.diagonal fun i : S ↦ (d i.1 : ℂ)
    have hCS : CS.PosDef := Matrix.PosDef.diagonal fun i ↦ Complex.zero_lt_real.mpr i.2.1
    have hCD : CD.PosDef := Matrix.PosDef.diagonal fun i ↦
      Complex.zero_lt_real.mpr (hd_pos i.1 i.2.1)
    let f : (S → ℂ) × (S → ℂ) → ℝ := fun q ↦
      ∑ i : S, (Real.log (eig i.1 / d i.1) + ‖q.1 i‖ ^ 2 / eig i.1 -
        ‖q.1 i - q.2 i‖ ^ 2 / d i.1)
    have hf_cont : Continuous f := by
      refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
      exact ((continuous_const.add (((continuous_apply i).comp continuous_fst).norm.pow 2
        |>.div_const _)).sub ((((continuous_apply i).comp continuous_fst).sub
        ((continuous_apply i).comp continuous_snd)).norm.pow 2 |>.div_const _))
    have hef_meas : Measurable fun q ↦ Real.exp (f q) :=
      (Real.continuous_exp.comp hf_cont).measurable
    have hquad_re {v : S → ℝ} (hv : ∀ i, v i ≠ 0) (z : S → ℂ) :
        (star z ⬝ᵥ (Matrix.diagonal fun i : S ↦ (v i : ℂ))⁻¹ *ᵥ z).re =
          ∑ i : S, ‖z i‖ ^ 2 / v i := by
      have hinv : (Matrix.diagonal fun i : S ↦ (v i : ℂ))⁻¹ =
          Matrix.diagonal fun i : S ↦ ((v i)⁻¹ : ℂ) := Matrix.inv_eq_right_inv (by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs with hij
        · exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hv i))
        · rfl)
      rw [hinv]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum, div_eq_mul_inv]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, mul_comm (star (z i)) _, mul_assoc, ← Complex.ofReal_inv,
        Complex.re_ofReal_mul, mul_comm (star (z i)) (z i), ← norm_sq_eq_re_mul_star, mul_comm]
    have hdet_re (v : S → ℝ) :
        (Matrix.diagonal fun i : S ↦ (v i : ℂ)).det.re = ∏ i : S, v i := by
      rw [Matrix.det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re]
    have hpdf_eq (w wHat : S → ℂ) :
        TauCeti.Probability.properComplexGaussianPDFReal 0 CS w * Real.exp (f (w, wHat)) =
          TauCeti.Probability.properComplexGaussianPDFReal wHat CD w := by
      rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef 0 w hCS,
        TauCeti.Probability.properComplexGaussianPDFReal_of_posDef wHat w hCD, sub_zero,
        hquad_re (fun i ↦ i.2.1.ne') w, hquad_re (fun i ↦ (hd_pos i.1 i.2.1).ne') (w - wHat),
        hdet_re, hdet_re]
      have hf_split : f (w, wHat) = (∑ i : S, Real.log (eig i.1 / d i.1)) +
          (∑ i : S, ‖w i‖ ^ 2 / eig i.1) + -(∑ i : S, ‖w i - wHat i‖ ^ 2 / d i.1) := by
        simp only [f, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
      have hexp_log : Real.exp (∑ i : S, Real.log (eig i.1 / d i.1)) =
          (∏ i : S, eig i.1) / (∏ i : S, d i.1) := by
        rw [Real.exp_sum, ← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ Real.exp_log (div_pos i.2.1 (hd_pos i.1 i.2.1))
      have hprod_pos : 0 < ∏ i : S, eig i.1 := Finset.prod_pos fun i _ ↦ i.2.1
      have hprod_d_pos : 0 < ∏ i : S, d i.1 := Finset.prod_pos fun i _ ↦ hd_pos i.1 i.2.1
      have hcancel : Real.exp (-(∑ i : S, ‖w i‖ ^ 2 / eig i.1)) *
          (Real.exp (∑ i : S, ‖w i‖ ^ 2 / eig i.1) *
            Real.exp (-(∑ i : S, ‖w i - wHat i‖ ^ 2 / d i.1))) =
          Real.exp (-(∑ i : S, ‖w i - wHat i‖ ^ 2 / d i.1)) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      have hpref : (1 / (Real.pi ^ Fintype.card S * ∏ i : S, eig i.1)) *
          ((∏ i : S, eig i.1) / ∏ i : S, d i.1) =
          1 / (Real.pi ^ Fintype.card S * ∏ i : S, d i.1) := by
        field_simp [Real.pi_pos.ne', hprod_pos.ne', hprod_d_pos.ne']
      rw [hf_split, Real.exp_add, Real.exp_add, hexp_log]
      simp only [Pi.sub_apply]
      calc Real.exp (-(∑ i : S, ‖w i‖ ^ 2 / eig i.1)) /
            (Real.pi ^ Fintype.card S * ∏ i : S, eig i.1) *
            (((∏ i : S, eig i.1) / ∏ i : S, d i.1) *
              Real.exp (∑ i : S, ‖w i‖ ^ 2 / eig i.1) *
              Real.exp (-(∑ i : S, ‖w i - wHat i‖ ^ 2 / d i.1)))
          = ((1 / (Real.pi ^ Fintype.card S * ∏ i : S, eig i.1)) *
              ((∏ i : S, eig i.1) / ∏ i : S, d i.1)) *
              (Real.exp (-(∑ i : S, ‖w i‖ ^ 2 / eig i.1)) *
                (Real.exp (∑ i : S, ‖w i‖ ^ 2 / eig i.1) *
                  Real.exp (-(∑ i : S, ‖w i - wHat i‖ ^ 2 / d i.1)))) := by ring
        _ = Real.exp (-(∑ i : S, ‖w i - wHat i‖ ^ 2 / d i.1)) /
              (Real.pi ^ Fintype.card S * ∏ i : S, d i.1) := by rw [hpref, hcancel]; ring
    have hlint_exp : ∫⁻ q, ENNReal.ofReal (Real.exp (f q)) ∂(ρS.fst.prod ρS.snd) = 1 := by
      rw [lintegral_prod_symm _ hef_meas.ennreal_ofReal.aemeasurable]
      have hinner (wHat : S → ℂ) :
          ∫⁻ w, ENNReal.ofReal (Real.exp (f (w, wHat))) ∂ρS.fst = 1 := by
        have hslice : Measurable fun w ↦ ENNReal.ofReal (Real.exp (f (w, wHat))) :=
          (hef_meas.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
        rw [hρS_fst, TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0 hCS,
          lintegral_withDensity_eq_lintegral_mul _
            (TauCeti.Probability.measurable_properComplexGaussianPDF 0 CS) hslice]
        have hcongr : (fun w ↦ TauCeti.Probability.properComplexGaussianPDF 0 CS w *
            ENNReal.ofReal (Real.exp (f (w, wHat)))) =
            TauCeti.Probability.properComplexGaussianPDF wHat CD := funext fun w ↦ by
          rw [TauCeti.Probability.properComplexGaussianPDF_eq_ofReal,
            TauCeti.Probability.properComplexGaussianPDF_eq_ofReal,
            ← ENNReal.ofReal_mul (TauCeti.Probability.properComplexGaussianPDFReal_nonneg 0 CS w),
            hpdf_eq w wHat]
        rw [show (TauCeti.Probability.properComplexGaussianPDF 0 CS *
            fun w ↦ ENNReal.ofReal (Real.exp (f (w, wHat)))) = _ from hcongr]
        exact TauCeti.Probability.lintegral_properComplexGaussianPDF_eq_one wHat hCD
      simp_rw [hinner]; rw [lintegral_const, measure_univ, mul_one]
    have hef_int : Integrable (fun q ↦ Real.exp (f q)) (ρS.fst.prod ρS.snd) := by
      refine ⟨hef_meas.aestronglyMeasurable, ?_⟩
      change ∫⁻ q, ‖Real.exp (f q)‖ₑ ∂(ρS.fst.prod ρS.snd) < ⊤
      rw [lintegral_eNorm_of_nonneg fun q ↦ (Real.exp_pos (f q)).le, hlint_exp]
      exact ENNReal.one_lt_top
    have hef_integral : ∫ q, Real.exp (f q) ∂(ρS.fst.prod ρS.snd) = 1 := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun q ↦ (Real.exp_pos (f q)).le)
        hef_meas.aestronglyMeasurable, hlint_exp, ENNReal.toReal_one]
    have hint_w : ∀ i : S, Integrable (fun q : (S → ℂ) × (S → ℂ) ↦ ‖q.1 i‖ ^ 2) ρS := fun i ↦ by
      have hi1 :=
        TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure 0 CS i
      rw [← hρS_fst, Measure.fst] at hi1
      have hmeas : AEStronglyMeasurable (fun z : S → ℂ ↦ ‖z i - (0 : S → ℂ) i‖ ^ 2)
          (Measure.map Prod.fst ρS) :=
        (((continuous_apply i).sub continuous_const).norm.pow 2).aestronglyMeasurable
      rw [integrable_map_measure hmeas measurable_fst.aemeasurable] at hi1
      simpa only [Function.comp_def, Pi.zero_apply, sub_zero] using hi1
    have hint_diff : ∀ i : S,
        Integrable (fun q : (S → ℂ) × (S → ℂ) ↦ ‖q.1 i - q.2 i‖ ^ 2) ρS := fun i ↦ by
      have hmeas : AEStronglyMeasurable (fun q : (S → ℂ) × (S → ℂ) ↦ ‖q.1 i - q.2 i‖ ^ 2) ρS :=
        (((continuous_apply i).comp continuous_fst |>.sub
          ((continuous_apply i).comp continuous_snd)).norm.pow 2).aestronglyMeasurable
      rw [integrable_map_measure hmeas (hπS.prodMap hπS).aemeasurable]
      exact hint_coord i.1
    have hint_term (i : S) : Integrable (fun q : (S → ℂ) × (S → ℂ) ↦
        Real.log (eig i.1 / d i.1) + ‖q.1 i‖ ^ 2 / eig i.1 -
          ‖q.1 i - q.2 i‖ ^ 2 / d i.1) ρS :=
      ((integrable_const _).add ((hint_w i).div_const _)).sub ((hint_diff i).div_const _)
    have hf_int : Integrable f ρS := integrable_finsetSum Finset.univ fun i _ ↦ hint_term i
    have hint_w_eq : ∀ i : S, ∫ q : (S → ℂ) × (S → ℂ), ‖q.1 i‖ ^ 2 ∂ρS = eig i.1 := fun i ↦ by
      have hi1 :=
        TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
          0 hCS.posSemidef i
      rw [← hρS_fst, Measure.fst] at hi1
      have hmeas : AEStronglyMeasurable (fun z : S → ℂ ↦ ‖z i - (0 : S → ℂ) i‖ ^ 2)
          (Measure.map Prod.fst ρS) :=
        (((continuous_apply i).sub continuous_const).norm.pow 2).aestronglyMeasurable
      rw [integral_map measurable_fst.aemeasurable hmeas] at hi1
      simpa [CS] using hi1
    have hint_diff_eq : ∀ i : S,
        ∫ q : (S → ℂ) × (S → ℂ), ‖q.1 i - q.2 i‖ ^ 2 ∂ρS = d i.1 := fun i ↦ by
      have hmeas : AEStronglyMeasurable (fun q : (S → ℂ) × (S → ℂ) ↦ ‖q.1 i - q.2 i‖ ^ 2) ρS :=
        (((continuous_apply i).comp continuous_fst |>.sub
          ((continuous_apply i).comp continuous_snd)).norm.pow 2).aestronglyMeasurable
      rw [integral_map (hπS.prodMap hπS).aemeasurable hmeas]; rfl
    have hf_integral : ∫ q, f q ∂ρS = ∑ i : S, Real.log (eig i.1 / d i.1) := by
      dsimp only [f]
      rw [integral_finsetSum Finset.univ fun i _ ↦ hint_term i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : Integrable (fun q : (S → ℂ) × (S → ℂ) ↦
          Real.log (eig i.1 / d i.1) + ‖q.1 i‖ ^ 2 / eig i.1) ρS :=
        (integrable_const _).add ((hint_w i).div_const _)
      have h2 : Integrable (fun q : (S → ℂ) × (S → ℂ) ↦ ‖q.1 i - q.2 i‖ ^ 2 / d i.1) ρS :=
        (hint_diff i).div_const _
      rw [integral_sub h1 h2, integral_add (integrable_const _) ((hint_w i).div_const _),
        integral_const, probReal_univ, one_smul, integral_div, integral_div,
        hint_w_eq i, hint_diff_eq i, div_self i.2.1.ne', div_self (hd_pos i.1 i.2.1).ne']
      ring
    have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hf_int hef_int
    rw [hf_integral, hef_integral, Real.log_one, sub_zero, ← mutualInfo_def] at hdv
    have hle_mi : ENNReal.ofReal (∑ i : S, Real.log (eig i.1 / d i.1)) ≤ mutualInfo ρ :=
      hdv.trans (mutualInfo_map_prodMap_le ρ hπS hπS)
    have htoReal : ∑ i : S, Real.log (eig i.1 / d i.1) ≤ (mutualInfo ρ).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hfin).mp hle_mi
    have hsum_eq : (∑ i : ι, if 0 < eig i then max 0 (Real.logb 2 (eig i / d i)) else 0) *
        Real.log 2 = ∑ i : S, Real.log (eig i.1 / d i.1) := by
      rw [Finset.sum_mul]
      have hterm (i : ι) :
          (if 0 < eig i then max 0 (Real.logb 2 (eig i / d i)) else 0) * Real.log 2 =
            if 0 < eig i ∧ d i < eig i then Real.log (eig i / d i) else 0 := by
        by_cases hi : 0 < eig i
        · by_cases hlt : d i < eig i
          · have hpos_log := Real.log_pos ((one_lt_div (hd_pos i hi)).mpr hlt)
            simp only [hi, hlt, and_self, ↓reduceIte, Real.logb,
              max_eq_right (div_nonneg hpos_log.le log_two_pos_cg.le),
              div_mul_cancel₀ _ log_two_pos_cg.ne']
          · have hle : eig i ≤ d i := not_lt.mp hlt
            have hnp := Real.logb_nonpos one_lt_two (div_pos hi (hd_pos i hi)).le
              ((div_le_one (hd_pos i hi)).mpr hle)
            simp [hi, hlt, max_eq_left hnp]
        · simp [hi]
      simp_rw [hterm, ← Finset.sum_filter]
      rw [← Finset.sum_subtype (Finset.univ.filter fun i : ι ↦ 0 < eig i ∧ d i < eig i)
        (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
        (fun i ↦ Real.log (eig i / d i))]
    exact (le_div_iff₀ log_two_pos_cg).mpr (hsum_eq.symm ▸ htoReal)

private lemma eigCoord_rate_le_mutualInfo_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) {ρ : Measure ((ι → ℂ) × (ι → ℂ))}
    [IsProbabilityMeasure ρ]
    (h_fst : ρ.fst = TauCeti.Probability.properComplexGaussianMeasure 0 C)
    (hint : Integrable (fun p : (ι → ℂ) × (ι → ℂ) ↦ ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2) ρ)
    (hfin : mutualInfo ρ ≠ ⊤) :
    ∃ d : ι → ℝ,
      (∀ i, 0 ≤ d i) ∧
      (∀ i, 0 < hC.isHermitian.eigenvalues i → 0 < d i) ∧
      (∑ i : ι, d i = ∫ p : (ι → ℂ) × (ι → ℂ), ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2 ∂ρ) ∧
      (∑ i : ι, if 0 < hC.isHermitian.eigenvalues i
        then max 0 (Real.logb 2 (hC.isHermitian.eigenvalues i / d i)) else 0) ≤
        (mutualInfo ρ).toReal / Real.log 2 := by
  let U : Matrix ι ι ℂ := hC.isHermitian.eigenvectorUnitary
  have hU₁ : U * Uᴴ = 1 := Unitary.coe_mul_star_self hC.isHermitian.eigenvectorUnitary
  have hU₂ : Uᴴ * U = 1 := Unitary.coe_star_mul_self hC.isHermitian.eigenvectorUnitary
  let eU := unitaryMulVecEquiv U hU₁ hU₂
  let ρ' : Measure ((ι → ℂ) × (ι → ℂ)) := ρ.map (eU.symm.prodCongr eU.symm)
  have hmi_eq : mutualInfo ρ' = mutualInfo ρ := mutualInfo_map_prodCongr_cg ρ eU.symm eU.symm
  have hfst' : ρ'.fst = TauCeti.Probability.properComplexGaussianMeasure 0
      (Matrix.diagonal fun i ↦ (hC.isHermitian.eigenvalues i : ℂ)) := by
    have h1 : ρ'.fst = ρ.fst.map eU.symm := by
      rw [Measure.fst, Measure.map_map measurable_fst (eU.symm.prodCongr eU.symm).measurable]
      change ρ.map (eU.symm ∘ Prod.fst) = (ρ.map Prod.fst).map eU.symm
      rw [Measure.map_map eU.symm.measurable measurable_fst]
    rw [h1, h_fst]; exact map_conjTranspose_eigenvectorUnitary_properComplex hC
  have hnorm_eq : ∀ p : (ι → ℂ) × (ι → ℂ),
      ∑ i : ι, ‖(eU.symm p.1) i - (eU.symm p.2) i‖ ^ 2 = ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2 := by
    intro p
    have hsub : ∀ i, (eU.symm p.1) i - (eU.symm p.2) i = (Uᴴ *ᵥ (p.1 - p.2)) i := fun i ↦ by
      change (Uᴴ *ᵥ p.1) i - (Uᴴ *ᵥ p.2) i = (Uᴴ *ᵥ (p.1 - p.2)) i
      rw [Matrix.mulVec_sub, Pi.sub_apply]
    simp_rw [hsub]
    exact sum_norm_sq_mulVec_of_conjTranspose_mul
      (by rw [Matrix.conjTranspose_conjTranspose]; exact hU₁) _
  have hmeas_sum : AEStronglyMeasurable
      (fun q : (ι → ℂ) × (ι → ℂ) ↦ ∑ i : ι, ‖q.1 i - q.2 i‖ ^ 2) ρ' :=
    (continuous_finsetSum Finset.univ fun i _ ↦ (((continuous_apply i).comp continuous_fst).sub
      ((continuous_apply i).comp continuous_snd)).norm.pow 2).aestronglyMeasurable
  have hint' : Integrable (fun q : (ι → ℂ) × (ι → ℂ) ↦ ∑ i : ι, ‖q.1 i - q.2 i‖ ^ 2) ρ' := by
    rw [integrable_map_measure hmeas_sum (eU.symm.prodCongr eU.symm).measurable.aemeasurable]
    refine hint.congr (ae_of_all _ fun p ↦ ?_)
    change ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2 = ∑ i : ι, ‖(eU.symm p.1) i - (eU.symm p.2) i‖ ^ 2
    exact (hnorm_eq p).symm
  have hdist_eq : ∫ q : (ι → ℂ) × (ι → ℂ), ∑ i : ι, ‖q.1 i - q.2 i‖ ^ 2 ∂ρ' =
      ∫ p : (ι → ℂ) × (ι → ℂ), ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2 ∂ρ := by
    rw [integral_map_equiv]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    change ∑ i : ι, ‖(eU.symm p.1) i - (eU.symm p.2) i‖ ^ 2 = ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2
    exact hnorm_eq p
  obtain ⟨hd_nn, hd_pos, hd_sum, hrate_le⟩ :=
    eigCoord_rate_le_mutualInfo hC.eigenvalues_nonneg hfst' hint' (hmi_eq ▸ hfin)
  exact ⟨_, hd_nn, hd_pos, hd_sum.trans hdist_eq, hrate_le.trans_eq (by rw [hmi_eq])⟩

/-- **Vector complex Gaussian rate-distortion converse (`ℝ≥0∞`-valued)**: for any joint
probability measure `ρ` with first marginal `properComplexGaussianMeasure 0 C` (`C.PosSemidef`)
and integrable total squared error `≤ D` (with `0 < D ∨ C = 0`),
`ENNReal.ofReal (complexGaussianRateDistortion C D * Real.log 2) ≤ mutualInfo ρ`. -/
theorem le_mutualInfo_of_properComplexGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) {ρ : Measure ((ι → ℂ) × (ι → ℂ))}
    [IsProbabilityMeasure ρ] (h_fst : ρ.fst = TauCeti.Probability.properComplexGaussianMeasure 0 C)
    {D : ℝ} (hD : 0 < D ∨ C = 0)
    (hint : Integrable (fun p : (ι → ℂ) × (ι → ℂ) ↦ ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2) ρ)
    (hdist : ∫ p : (ι → ℂ) × (ι → ℂ), ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2 ∂ρ ≤ D) :
    ENNReal.ofReal (complexGaussianRateDistortion C D * Real.log 2) ≤ mutualInfo ρ := by
  by_cases hfin : mutualInfo ρ = ⊤
  · rw [hfin]; exact le_top
  · obtain ⟨d, hd_nn, hd_pos, hd_sum, hrate_le⟩ :=
      eigCoord_rate_le_mutualInfo_of_posSemidef hC h_fst hint hfin
    have hD' : 0 < D ∨ ∀ i, hC.isHermitian.eigenvalues i ≤ 0 := hD.elim Or.inl fun hC0 ↦
      Or.inr fun i ↦ by
        simpa [hC0] using
          ((Matrix.PosSemidef.zero (n := ι) (R := ℂ)).isHermitian.eigenvalues_eq i).le
    have hkkt := (complexGaussianRateDistortionFromEig_le_of_sum_le hd_nn hd_pos hD'
      (hd_sum.trans_le hdist)).trans hrate_le
    rw [← complexGaussianRateDistortion_of_posSemidef hC] at hkkt
    exact ENNReal.ofReal_le_of_le_toReal ((le_div_iff₀ log_two_pos_cg).mp hkkt)

/-- **Vector complex Gaussian rate-distortion converse (bits, at realized distortion)**: for any
joint probability measure `ρ` with `ρ.fst = properComplexGaussianMeasure 0 C` (`C.PosSemidef`),
integrable squared error, and `mutualInfo ρ ≠ ⊤`,
`complexGaussianRateDistortion C D_ρ ≤ I(ρ) / log 2`. -/
theorem le_mutualInfo_div_log_two_of_properComplexGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) {ρ : Measure ((ι → ℂ) × (ι → ℂ))}
    [IsProbabilityMeasure ρ] (h_fst : ρ.fst = TauCeti.Probability.properComplexGaussianMeasure 0 C)
    (hint : Integrable (fun p : (ι → ℂ) × (ι → ℂ) ↦ ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2) ρ)
    (hfin : mutualInfo ρ ≠ ⊤) :
    complexGaussianRateDistortion C
        (∫ p : (ι → ℂ) × (ι → ℂ), ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2 ∂ρ) ≤
      (mutualInfo ρ).toReal / Real.log 2 := by
  by_cases hC0 : C = 0
  · subst hC0; rw [complexGaussianRateDistortion_zero]
    exact div_nonneg ENNReal.toReal_nonneg log_two_pos_cg.le
  · obtain ⟨i₀, hi₀⟩ := exists_pos_eigenvalue_of_ne_zero hC hC0
    obtain ⟨d, hd_nn, hd_pos, hd_sum, _⟩ :=
      eigCoord_rate_le_mutualInfo_of_posSemidef hC h_fst hint hfin
    have hD_pos : 0 < ∫ p : (ι → ℂ) × (ι → ℂ), ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2 ∂ρ := by
      rw [← hd_sum]
      exact lt_of_lt_of_le (hd_pos i₀ hi₀)
        (Finset.single_le_sum (fun i _ ↦ hd_nn i) (Finset.mem_univ i₀))
    have hle := le_mutualInfo_of_properComplexGaussian hC h_fst (Or.inl hD_pos) hint le_rfl
    exact (le_div_iff₀ log_two_pos_cg).mpr ((ENNReal.ofReal_le_iff_le_toReal hfin).mp hle)

/-- **Distortion-rate converse (`toReal` hypothesis)**: if `(mutualInfo ρ).toReal / Real.log 2 ≤ R`,
then `complexGaussianDistortionRate C R ≤ ∫ p, ∑ i, ‖p.1 i - p.2 i‖ ^ 2 ∂ρ`. -/
theorem complexGaussianDistortionRate_le_of_toReal_mutualInfo_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] {C : Matrix ι ι ℂ} (hC : C.PosSemidef) {ρ : Measure ((ι → ℂ) × (ι → ℂ))}
    [IsProbabilityMeasure ρ] (h_fst : ρ.fst = TauCeti.Probability.properComplexGaussianMeasure 0 C)
    {R : ℝ} (hR : 0 ≤ R)
    (hint : Integrable (fun p : (ι → ℂ) × (ι → ℂ) ↦ ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2) ρ)
    (hfin : mutualInfo ρ ≠ ⊤) (hMI : (mutualInfo ρ).toReal / Real.log 2 ≤ R) :
    complexGaussianDistortionRate C R ≤
      ∫ p : (ι → ℂ) × (ι → ℂ), ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2 ∂ρ := by
  obtain ⟨d, hd_nn, hd_pos, hd_sum, hrate_le⟩ :=
    eigCoord_rate_le_mutualInfo_of_posSemidef hC h_fst hint hfin
  rw [complexGaussianDistortionRate_of_posSemidef hC, ← hd_sum]
  exact complexGaussianDistortionRateFromEig_le_sum_of_rate_le hd_nn hd_pos hR (hrate_le.trans hMI)

/-- **Distortion-rate converse (`ℝ≥0∞` hypothesis)**: if
`mutualInfo ρ ≤ ENNReal.ofReal (R * Real.log 2)`, then
`complexGaussianDistortionRate C R ≤ ∫ p, ∑ i, ‖p.1 i - p.2 i‖ ^ 2 ∂ρ`. -/
theorem complexGaussianDistortionRate_le_of_mutualInfo_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) {ρ : Measure ((ι → ℂ) × (ι → ℂ))}
    [IsProbabilityMeasure ρ] (h_fst : ρ.fst = TauCeti.Probability.properComplexGaussianMeasure 0 C)
    {R : ℝ} (hR : 0 ≤ R)
    (hint : Integrable (fun p : (ι → ℂ) × (ι → ℂ) ↦ ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2) ρ)
    (hMI : mutualInfo ρ ≤ ENNReal.ofReal (R * Real.log 2)) :
    complexGaussianDistortionRate C R ≤
      ∫ p : (ι → ℂ) × (ι → ℂ), ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2 ∂ρ := by
  have hfin : mutualInfo ρ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hMI
  have htoReal : (mutualInfo ρ).toReal / Real.log 2 ≤ R :=
    (div_le_iff₀ log_two_pos_cg).mpr
      (ENNReal.toReal_le_of_le_ofReal (mul_nonneg hR log_two_pos_cg.le) hMI)
  exact complexGaussianDistortionRate_le_of_toReal_mutualInfo_le hC h_fst hR hint hfin htoReal

/-- **Rate-distortion converse (`D` upper bound)**: if `∫ p, ∑ i, ‖p.1 i - p.2 i‖ ^ 2 ∂ρ ≤ D`
(with `0 < D ∨ C = 0`) and `mutualInfo ρ ≠ ⊤`, then
`complexGaussianRateDistortion C D ≤ (mutualInfo ρ).toReal / Real.log 2`. -/
theorem complexGaussianRateDistortion_le_of_dist_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) {ρ : Measure ((ι → ℂ) × (ι → ℂ))}
    [IsProbabilityMeasure ρ] (h_fst : ρ.fst = TauCeti.Probability.properComplexGaussianMeasure 0 C)
    {D : ℝ} (hD : 0 < D ∨ C = 0)
    (hint : Integrable (fun p : (ι → ℂ) × (ι → ℂ) ↦ ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2) ρ)
    (hfin : mutualInfo ρ ≠ ⊤)
    (hdist : ∫ p : (ι → ℂ) × (ι → ℂ), ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2 ∂ρ ≤ D) :
    complexGaussianRateDistortion C D ≤ (mutualInfo ρ).toReal / Real.log 2 :=
  (le_div_iff₀ log_two_pos_cg).mpr
    ((ENNReal.ofReal_le_iff_le_toReal hfin).mp
      (le_mutualInfo_of_properComplexGaussian hC h_fst hD hint hdist))

end Converse

end InformationTheory

end
