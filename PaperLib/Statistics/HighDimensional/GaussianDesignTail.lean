module

public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import PaperLib.Statistics.HighDimensional.RestrictedCurvature
public import TauCeti.Probability.Distributions.MatrixNormal.Basic

import PaperLib.Probability.Concentration.HansonWright.Basic
import PaperLib.Probability.Concentration.SubGamma
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Universal Constants and Small-Sample/1D Gaussian Design RSC/RSM Tail Bounds

This module defines the universal Raskutti–Wainwright–Yu constants `gaussianRSCExpRate`
($c_0 = (49 \cdot 36^{48})^{-1}$) and `gaussianRSCPenaltyConst` ($c_1 = 20000$), proves the
$\Sigma^{1/2}$ right-multiplication law for `stdGaussianMatrix`, and establishes the
high-probability RSC/RSM bounds in both the one-dimensional (`d = 1`, all `N ≥ 1`) and
small-sample (`d ≥ 2`, `1 ≤ N < 6000`) regimes.

## Main declarations

* `ProbabilityTheory.gaussianRSCExpRate`, `ProbabilityTheory.gaussianRSCPenaltyConst`: universal
  positive exponential rate and $\ell_1$-penalty constants.
* `ProbabilityTheory.map_mul_sqrt_stdGaussianMatrix`: pushforward of `stdGaussianMatrix N d` under
  `G ↦ G * CFC.sqrt Cov` equals `matrixNormalMeasure 0 1 Cov`.
* `ProbabilityTheory.stdGaussianMatrix_one_dim_rsc_rsm`: 1D (`d = 1`, `N ≥ 1`) RSC/RSM bound with
  probability `> 1 - exp(-c₀ N)`.
* `ProbabilityTheory.stdGaussianMatrix_smallN_rsc_rsm`: small-sample (`d ≥ 2`, `1 ≤ N < 6000`)
  column sub-gamma RSC/RSM bound with probability `> 1 - exp(-c₀ N)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators InnerProductSpace Matrix MatrixOrder NNReal

namespace ProbabilityTheory

/-! ### 1. Universal Constants and Covariance Square-Root Pushforward -/

/-- Universal exponential concentration rate constant $c_0 = (49 \cdot 36^{48})^{-1} > 0$. -/
def gaussianRSCExpRate : ℝ := 1 / (49 * 36 ^ 48)

/-- Definitional unfolding of `ProbabilityTheory.gaussianRSCExpRate`. -/
lemma gaussianRSCExpRate_def : gaussianRSCExpRate = 1 / (49 * 36 ^ 48) := rfl

/-- Positivity of `ProbabilityTheory.gaussianRSCExpRate`. -/
lemma gaussianRSCExpRate_pos : 0 < gaussianRSCExpRate := by
  rw [gaussianRSCExpRate_def]; positivity

/-- Universal $\ell_1$-penalty constant $c_1 = 20000 > 0$ for Gaussian RSC/RSM. -/
def gaussianRSCPenaltyConst : ℝ := 20000

/-- Definitional unfolding of `ProbabilityTheory.gaussianRSCPenaltyConst`. -/
lemma gaussianRSCPenaltyConst_def : gaussianRSCPenaltyConst = 20000 := rfl

/-- Positivity of `ProbabilityTheory.gaussianRSCPenaltyConst`. -/
lemma gaussianRSCPenaltyConst_pos : 0 < gaussianRSCPenaltyConst := by
  rw [gaussianRSCPenaltyConst_def]; positivity

section CovarianceFinHelpers

private lemma transpose_sqrt_fin {d : ℕ} (Cov : Matrix (Fin d) (Fin d) ℝ) :
    (CFC.sqrt Cov)ᵀ = CFC.sqrt Cov := by
  have hh : (CFC.sqrt Cov).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Cov)).isHermitian
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hh.eq

private lemma sqrt_mul_sqrt_fin {d : ℕ} {Cov : Matrix (Fin d) (Fin d) ℝ}
    (hCov : Cov.PosSemidef) : CFC.sqrt Cov * CFC.sqrt Cov = Cov :=
  CFC.sqrt_mul_sqrt_self Cov hCov.nonneg

private lemma col_sq_sum_sqrt_fin {d : ℕ} {Cov : Matrix (Fin d) (Fin d) ℝ}
    (hCov : Cov.PosSemidef) (j : Fin d) :
    ∑ k : Fin d, (CFC.sqrt Cov k j) ^ 2 = Cov j j := by
  have hmul : (CFC.sqrt Cov * CFC.sqrt Cov) j j = Cov j j := by
    rw [sqrt_mul_sqrt_fin hCov]
  rw [Matrix.mul_apply] at hmul
  rw [← hmul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have htr : CFC.sqrt Cov j k = CFC.sqrt Cov k j := by
    simpa only [Matrix.transpose_apply] using
      (congr_fun (congr_fun (transpose_sqrt_fin Cov) j) k).symm
  rw [htr, sq]

/-- Pushing `stdGaussianMatrix N d` forward by right-multiplying by `CFC.sqrt Cov` produces
`matrixNormalMeasure 0 1 Cov`. -/
theorem map_mul_sqrt_stdGaussianMatrix (N d : ℕ) {Cov : Matrix (Fin d) (Fin d) ℝ}
    (hCov : Cov.PosSemidef) :
    (TauCeti.Probability.stdGaussianMatrix N d).map (fun G ↦ G * CFC.sqrt Cov) =
      TauCeti.Probability.matrixNormalMeasure 0 1 Cov := by
  let Iₙ : Matrix (Fin N) (Fin N) ℝ := 1
  have hfn : (fun G : Matrix (Fin N) (Fin d) ℝ ↦ G * CFC.sqrt Cov) =
      fun G ↦ Iₙ * G * CFC.sqrt Cov + 0 := by
    funext G; simp [Iₙ]
  rw [TauCeti.Probability.stdGaussianMatrix_def, hfn,
    TauCeti.Probability.map_mul_mul_add_matrixNormalMeasure 0 Matrix.PosSemidef.one
      Matrix.PosSemidef.one Iₙ (CFC.sqrt Cov) 0]
  have hcov : (CFC.sqrt Cov)ᵀ * CFC.sqrt Cov = Cov := by
    rw [transpose_sqrt_fin Cov, sqrt_mul_sqrt_fin hCov]
  simp [Iₙ, hcov]

private lemma iIndepFun_comp_hasLaw {Ω Ω' ι : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {μ : Measure Ω} {ν : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {β : ι → Type*}
    [mβ : ∀ i, MeasurableSpace (β i)] [Finite ι] {T : Ω → Ω'} {f : ∀ i, Ω' → β i}
    (hT : Measurable T) (hlaw : μ.map T = ν) (hf : iIndepFun f ν)
    (hf_meas : ∀ i, Measurable (f i)) : iIndepFun (fun i ω ↦ f i (T ω)) μ := by
  let := Fintype.ofFinite ι
  rw [iIndepFun_iff_map_fun_eq_pi_map (f := fun i ω ↦ f i (T ω))
    fun i ↦ ((hf_meas i).comp hT).aemeasurable]
  have hmap_all : μ.map (fun ω i ↦ f i (T ω)) = ν.map (fun y i ↦ f i y) := by
    rw [← hlaw, Measure.map_map (measurable_pi_iff.mpr hf_meas) hT]; rfl
  rw [hmap_all, (iIndepFun_iff_map_fun_eq_pi_map (f := f)
    fun i ↦ (hf_meas i).aemeasurable).mp hf]
  refine congrArg Measure.pi (funext fun i ↦ ?_)
  rw [← hlaw, Measure.map_map (hf_meas i) hT]; rfl

end CovarianceFinHelpers

/-! ### 2. One-Dimensional and Small-Sample Gaussian Design RSC/RSM -/

section GaussianOneDimAndSmallN

private lemma iIndepFun_col0_stdGaussianMatrix (N : ℕ) :
    iIndepFun (fun i : Fin N ↦ fun G : Matrix (Fin N) (Fin 1) ℝ ↦ G i 0)
      (TauCeti.Probability.stdGaussianMatrix N 1) := by
  let μπ : Measure (Fin N × Fin 1 → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  have hmp := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix N 1
  have hind_pi : iIndepFun (fun i : Fin N ↦ fun x : Fin N × Fin 1 → ℝ ↦ x (i, 0)) μπ := by
    have hall : iIndepFun (fun p : Fin N × Fin 1 ↦ fun x : Fin N × Fin 1 → ℝ ↦ x p) μπ :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    exact hall.precomp fun a b hab ↦ by simpa using congrArg Prod.fst hab
  exact iIndepFun_comp_hasLaw hmp.measurable hmp.map_eq hind_pi fun i ↦ measurable_pi_apply (i, 0)

private lemma hasLaw_col0_stdGaussianMatrix (N : ℕ) (i : Fin N) :
    HasLaw (fun G : Matrix (Fin N) (Fin 1) ℝ ↦ G i 0) (gaussianReal 0 1)
      (TauCeti.Probability.stdGaussianMatrix N 1) := by
  have hmp := (measurePreserving_eval (fun _ : Fin N × Fin 1 ↦ gaussianReal 0 1) (i, 0)).comp
    (TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix N 1)
  exact ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩

private lemma real_Ioo_one_five_fourths_gaussianReal_gt :
    (1 / 36 : ℝ) < (gaussianReal 0 1).real (Set.Ioo (1 : ℝ) (5 / 4)) := by
  have hc : (gaussianReal 0 1).real (Set.Ioo (1 : ℝ) (5 / 4)) =
      cdf (gaussianReal 0 1) (5 / 4) - cdf (gaussianReal 0 1) 1 := by
    simpa using TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one (0 : ℝ)
      (v := (1 : ℝ≥0)) one_ne_zero (by norm_num) subset_rfl Set.Ioo_subset_Icc_self
  rw [hc]
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (cdf (gaussianReal 0 1))
    (fun x ↦ gaussianPDFReal 0 1 x) (by norm_num : (1 : ℝ) < 5 / 4)
    (fun x _ ↦ (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0
      one_ne_zero x).continuousAt.continuousWithinAt)
    (fun x _ ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x)
  have heq : cdf (gaussianReal 0 1) (5 / 4) - cdf (gaussianReal 0 1) 1 =
      (1 / 4 : ℝ) * gaussianPDFReal 0 1 ξ := by
    rw [eq_div_iff (by norm_num : (5 / 4 : ℝ) - 1 ≠ 0)] at hslope
    linarith
  rw [heq, gaussianPDFReal_def]
  simp only [NNReal.coe_one, sub_zero, mul_one, one_div]
  have hξ_sq : ξ ^ 2 / 2 < 1 := by
    have h1 := hξ.1; have h2 := hξ.2
    nlinarith
  have hexp : (1 / 3 : ℝ) < Real.exp (-(ξ ^ 2 / (2 : ℝ))) := by
    have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hexp_neg : (1 / 3 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ (Real.exp_pos 1) he3
    exact lt_trans hexp_neg (Real.exp_strictMono (by linarith))
  have hsqrt : Real.sqrt (2 * Real.pi) < 3 := by
    refine Real.sqrt_lt' (by norm_num) |>.mpr ?_
    have hpi := Real.pi_lt_d2
    linarith
  have hinv : (1 / 3 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [one_div]
    exact inv_strictAnti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt
  have hmul : (1 / 9 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(ξ ^ 2 / 2)) := by
    nlinarith
  have hfin : (1 / 36 : ℝ) < (1 / 4 : ℝ) *
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(ξ ^ 2 / 2))) := by linarith
  simpa [neg_div, mul_comm, mul_left_comm, mul_assoc] using hfin

/-- **One-dimensional Gaussian RSC/RSM bound**: for every `1 ≤ N` and `1 × 1` positive
semidefinite covariance `Cov`, `(G * CFC.sqrt Cov)` satisfies the quadratic RSC/RSM inequalities
on `Fin 1 → ℝ` with probability greater than `1 - exp(-c₀ N)` under `stdGaussianMatrix N 1`. -/
theorem stdGaussianMatrix_one_dim_rsc_rsm {N : ℕ} (hN : 1 ≤ N)
    (Cov : Matrix (Fin 1) (Fin 1) ℝ) (hCov : Cov.PosSemidef) :
    1 - Real.exp (-gaussianRSCExpRate * N) <
      (TauCeti.Probability.stdGaussianMatrix N 1).real
        { G : Matrix (Fin N) (Fin 1) ℝ |
          (∀ u : Fin 1 → ℝ, (1 / 2 : ℝ) * (u ⬝ᵥ (Cov *ᵥ u)) ≤
              PaperLib.Matrix.designNormSq (G * CFC.sqrt Cov) u) ∧
          (∀ u : Fin 1 → ℝ, PaperLib.Matrix.designNormSq (G * CFC.sqrt Cov) u ≤
              2 * (u ⬝ᵥ (Cov *ᵥ u))) } := by
  let S := CFC.sqrt Cov
  let bad : Set (Matrix (Fin N) (Fin 1) ℝ) :=
    { G | ¬ ((1 / 2 : ℝ) ≤ (1 / N : ℝ) * ∑ i : Fin N, (G i 0) ^ 2 ∧
              (1 / N : ℝ) * ∑ i : Fin N, (G i 0) ^ 2 ≤ 2) }
  let good : Set (Matrix (Fin N) (Fin 1) ℝ) :=
    { G | (∀ u : Fin 1 → ℝ, (1 / 2 : ℝ) * (u ⬝ᵥ (Cov *ᵥ u)) ≤
              PaperLib.Matrix.designNormSq (G * S) u) ∧
          (∀ u : Fin 1 → ℝ, PaperLib.Matrix.designNormSq (G * S) u ≤ 2 * (u ⬝ᵥ (Cov *ᵥ u))) }
  have hgood_meas : MeasurableSet good := by
    have hmap := Matrix.measurableSet_rsc_rsm (M := Fin N) (J := Fin 1) Cov (0 : ℝ)
    simpa [good, S, Real.log_one] using
      hmap.preimage (continuous_id.matrix_mul continuous_const).measurable
  have hsub_compl : badᶜ ⊆ good := by
    intro G hG
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, bad] at hG
    have hcov00 : S 0 0 ^ 2 = Cov 0 0 := by
      simpa using col_sq_sum_sqrt_fin hCov 0
    have heq (u : Fin 1 → ℝ) :
        PaperLib.Matrix.designNormSq (G * S) u =
            (u 0 ^ 2 * Cov 0 0) * ((1 / N : ℝ) * ∑ i : Fin N, (G i 0) ^ 2) ∧
        u ⬝ᵥ (Cov *ᵥ u) = u 0 ^ 2 * Cov 0 0 := by
      have hdesign : PaperLib.Matrix.designNormSq (G * S) u =
          (u 0 ^ 2 * S 0 0 ^ 2) * ((1 / N : ℝ) * ∑ i : Fin N, (G i 0) ^ 2) := by
        rw [PaperLib.Matrix.designNormSq_def]
        simp only [Fintype.card_fin, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
          Matrix.mul_apply]
        have hterm (i : Fin N) : ((G i 0 * S 0 0) * u 0) ^ 2 =
            G i 0 ^ 2 * (S 0 0 ^ 2 * u 0 ^ 2) := by ring
        simp_rw [hterm, ← Finset.sum_mul]
        ring
      rw [hcov00] at hdesign
      refine ⟨hdesign, ?_⟩
      simp [dotProduct, Matrix.mulVec]; ring
    refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
    · rcases heq u with ⟨hd, hq⟩
      rw [hd, hq]
      have hnn : 0 ≤ u 0 ^ 2 * Cov 0 0 :=
        mul_nonneg (sq_nonneg _) (hCov.diag_nonneg (i := 0))
      nlinarith [hG.1]
    · rcases heq u with ⟨hd, hq⟩
      rw [hd, hq]
      have hnn : 0 ≤ u 0 ^ 2 * Cov 0 0 :=
        mul_nonneg (sq_nonneg _) (hCov.diag_nonneg (i := 0))
      nlinarith [hG.2]
  have hbad_lt : (TauCeti.Probability.stdGaussianMatrix N 1).real bad <
      Real.exp (-gaussianRSCExpRate * N) := by
    by_cases hN48 : 48 ≤ N
    · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      let X : Fin N → Matrix (Fin N) (Fin 1) ℝ → ℝ := fun i G ↦ (G i 0) ^ 2 - 1
      have hindep : iIndepFun X (TauCeti.Probability.stdGaussianMatrix N 1) :=
        (iIndepFun_col0_stdGaussianMatrix N).comp (fun _ t ↦ t ^ 2 - 1) fun _ ↦
          (continuous_id.pow 2 |>.sub continuous_const).measurable
      have hsg_each (i : Fin N) : HasTwoSidedSubGammaMGF (X i) 2 2
          (TauCeti.Probability.stdGaussianMatrix N 1) :=
        hasTwoSidedSubGammaMGF_sq_sub_one_gaussianReal (hasLaw_col0_stdGaussianMatrix N i)
      have hneN : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
      have hsup_c : (Finset.univ : Finset (Fin N)).sup (fun _ ↦ (2 : ℝ≥0)) = 2 :=
        Finset.sup_const Finset.univ_nonempty 2
      have hsum_v : ∑ _i : Fin N, (2 : ℝ≥0) = (2 * N : ℝ≥0) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hsum_sg : HasTwoSidedSubGammaMGF (fun G ↦ ∑ i : Fin N, X i G)
          (2 * N : ℝ≥0) 2 (TauCeti.Probability.stdGaussianMatrix N 1) := by
        have h := HasTwoSidedSubGammaMGF.sum_of_iIndepFun hindep (s := Finset.univ)
          fun i _ ↦ hsg_each i
        rwa [hsum_v, hsup_c] at h
      have hscaled := hsum_sg.const_mul (1 / (N : ℝ))
      have hstat : (fun G ↦ (1 / (N : ℝ)) * ∑ i : Fin N, X i G) =
          fun G ↦ ((1 / (N : ℝ)) * ∑ i : Fin N, (G i 0) ^ 2) - 1 := by
        funext G
        simp only [X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, mul_sub]
        rw [mul_comm (1 / (N : ℝ)) (N : ℝ), mul_one_div_cancel hNpos.ne']
      rw [hstat] at hscaled
      let v0 : ℝ≥0 := (2 : ℝ≥0) / (N : ℝ≥0)
      let c0 : ℝ≥0 := (2 : ℝ≥0) / (N : ℝ≥0)
      have hv_eq : ‖(1 / (N : ℝ))‖₊ ^ 2 * (2 * (N : ℝ≥0)) = v0 := by
        apply NNReal.coe_injective
        simp only [NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm,
          Real.norm_of_nonneg (one_div_nonneg.mpr hNpos.le), NNReal.coe_ofNat, NNReal.coe_natCast,
          v0, NNReal.coe_div]
        field_simp [hNpos.ne']
      have hc_eq : ‖(1 / (N : ℝ))‖₊ * (2 : ℝ≥0) = c0 := by
        apply NNReal.coe_injective
        simp only [NNReal.coe_mul, coe_nnNorm, Real.norm_of_nonneg (one_div_nonneg.mpr hNpos.le),
          NNReal.coe_ofNat, c0, NNReal.coe_div, NNReal.coe_natCast]
        ring
      rw [hv_eq, hc_eq] at hscaled
      have htail := hscaled.measureReal_abs_ge_le (t := (1 / 2 : ℝ)) (by norm_num)
      have hsub_bad : bad ⊆
          { G | (1 / 2 : ℝ) ≤ |(1 / (N : ℝ)) * ∑ i : Fin N, (G i 0) ^ 2 - 1| } := by
        intro G hG
        by_contra hlt
        simp only [Set.mem_ofPred_eq, not_le, abs_lt] at hlt
        exact hG ⟨by linarith, by linarith⟩
      have hbad_le_tail : (TauCeti.Probability.stdGaussianMatrix N 1).real bad ≤
          2 * Real.exp (-(N : ℝ) / 24) := by
        refine (measureReal_mono hsub_bad).trans (htail.trans_eq ?_)
        congr 2
        simp only [v0, c0, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_natCast]
        field_simp [hNpos.ne']
        ring
      have hN48' : (48 : ℝ) ≤ N := by exact_mod_cast hN48
      have hc0_le : gaussianRSCExpRate ≤ 1 / 48 := by
        rw [gaussianRSCExpRate_def]
        have hbig : (48 : ℝ) ≤ 49 * 36 ^ 48 := by norm_num
        exact one_div_le_one_div_of_le (by norm_num) hbig
      have hdiff : (1 : ℝ) ≤ (N : ℝ) / 24 - gaussianRSCExpRate * N := by
        have hm := mul_le_mul_of_nonneg_right hc0_le hNpos.le
        linarith
      have h2lt : (2 : ℝ) < Real.exp ((N : ℝ) / 24 - gaussianRSCExpRate * N) := by
        have he2 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
        exact he2.trans_le (Real.exp_le_exp.mpr hdiff)
      have hfinal : 2 * Real.exp (-(N : ℝ) / 24) < Real.exp (-gaussianRSCExpRate * N) := by
        rw [show Real.exp (-gaussianRSCExpRate * N) =
            Real.exp ((N : ℝ) / 24 - gaussianRSCExpRate * N) * Real.exp (-(N : ℝ) / 24) by
          rw [← Real.exp_add]; congr 1; ring]
        exact mul_lt_mul_of_pos_right h2lt (Real.exp_pos _)
      exact hbad_le_tail.trans_lt hfinal
    · have hNlt : N < 48 := Nat.lt_of_not_le hN48
      let cyl : Set (Matrix (Fin N) (Fin 1) ℝ) :=
        { G | ∀ i : Fin N, G i 0 ∈ Set.Ioo (1 : ℝ) (5 / 4) }
      have hcyl_sub : cyl ⊆ badᶜ := by
        intro G hG
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, bad]
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have hlo : (N : ℝ) * 1 ≤ ∑ i : Fin N, (G i 0) ^ 2 := by
          have := Finset.sum_le_sum (s := Finset.univ)
            (f := fun _ : Fin N ↦ (1 : ℝ)) (g := fun i : Fin N ↦ (G i 0) ^ 2) fun i _ ↦ by
              have hi := (hG i).1; nlinarith
          simpa [Finset.sum_const, nsmul_eq_mul] using this
        have hhi : ∑ i : Fin N, (G i 0) ^ 2 ≤ (N : ℝ) * 2 := by
          have := Finset.sum_le_sum (s := Finset.univ)
            (f := fun i : Fin N ↦ (G i 0) ^ 2) (g := fun _ : Fin N ↦ (2 : ℝ)) fun i _ ↦ by
              have hi := (hG i).2; nlinarith [(hG i).1]
          simpa [Finset.sum_const, nsmul_eq_mul] using this
        constructor
        · have : (1 : ℝ) ≤ (1 / (N : ℝ)) * ∑ i : Fin N, (G i 0) ^ 2 := by
            rw [one_div, inv_mul_eq_div, le_div_iff₀ hNpos]; linarith
          linarith
        · rw [one_div, inv_mul_eq_div, div_le_iff₀ hNpos]; linarith
      have hcyl_eq : cyl = ⋂ i : Fin N,
          (fun G : Matrix (Fin N) (Fin 1) ℝ ↦ G i 0) ⁻¹' Set.Ioo (1 : ℝ) (5 / 4) := by
        ext G; simp [cyl]
      have hcyl_meas : MeasurableSet cyl := by
        rw [hcyl_eq]
        exact MeasurableSet.iInter fun i ↦ measurableSet_Ioo.preimage (by fun_prop)
      let p : ℝ := (gaussianReal 0 1).real (Set.Ioo (1 : ℝ) (5 / 4))
      have hp_eq : (TauCeti.Probability.stdGaussianMatrix N 1).real cyl = p ^ N := by
        have hmp := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix N 1
        have hcyl_pre : cyl =
            (fun G : Matrix (Fin N) (Fin 1) ℝ ↦ fun q : Fin N × Fin 1 ↦ G q.1 q.2) ⁻¹'
              (Set.pi Set.univ fun _ : Fin N × Fin 1 ↦ Set.Ioo (1 : ℝ) (5 / 4)) := by
          ext G; simp [cyl, Set.mem_pi, Fin.forall_fin_one]
        rw [hcyl_pre, Measure.real_def, hmp.measure_preimage
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet,
          Measure.pi_pi]
        simp [p, Measure.real_def, Finset.prod_const, Finset.card_univ]
      have hp_gt : (1 / 36 : ℝ) < p := real_Ioo_one_five_fourths_gaussianReal_gt
      have hpN_gt : gaussianRSCExpRate * N < p ^ N := by
        have hpow : (1 / 36 : ℝ) ^ (47 : ℕ) ≤ p ^ N := by
          have h36_le_p : (1 / 36 : ℝ) ≤ p := hp_gt.le
          have h1 : (1 / 36 : ℝ) ^ (47 : ℕ) ≤ (1 / 36 : ℝ) ^ N :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          exact h1.trans (pow_le_pow_left₀ (by norm_num) h36_le_p N)
        have hcN_lt : gaussianRSCExpRate * N < (1 / 36 : ℝ) ^ (47 : ℕ) := by
          rw [gaussianRSCExpRate_def]
          have hN_le : (N : ℝ) ≤ 47 := by exact_mod_cast (by omega : N ≤ 47)
          calc (1 / (49 * 36 ^ 48 : ℝ)) * N
              ≤ (1 / (49 * 36 ^ 48 : ℝ)) * 47 := by gcongr
            _ < (1 / 36 : ℝ) ^ (47 : ℕ) := by norm_num
        exact hcN_lt.trans_le hpow
      have hbad_le : (TauCeti.Probability.stdGaussianMatrix N 1).real bad ≤ 1 - p ^ N := by
        have hbad_compl : (TauCeti.Probability.stdGaussianMatrix N 1).real bad ≤
            (TauCeti.Probability.stdGaussianMatrix N 1).real cylᶜ :=
          measureReal_mono (Set.subset_compl_comm.mp hcyl_sub)
        rwa [probReal_compl_eq_one_sub hcyl_meas, hp_eq] at hbad_compl
      have hpN_pos : 0 < p ^ N := pow_pos (lt_trans (by norm_num) hp_gt) N
      have h1sub : 1 - p ^ N < Real.exp (-(p ^ N)) := by
        linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hpN_pos.ne')]
      have hexp_lt : Real.exp (-(p ^ N)) < Real.exp (-gaussianRSCExpRate * N) :=
        Real.exp_strictMono (by linarith)
      exact hbad_le.trans_lt (h1sub.trans hexp_lt)
  have hgood_compl : (TauCeti.Probability.stdGaussianMatrix N 1).real goodᶜ ≤
      (TauCeti.Probability.stdGaussianMatrix N 1).real bad :=
    measureReal_mono fun G hG ↦ by_contra fun hn ↦ hG (hsub_compl hn)
  have hcompl_lt : (TauCeti.Probability.stdGaussianMatrix N 1).real goodᶜ <
      Real.exp (-gaussianRSCExpRate * N) := hgood_compl.trans_lt hbad_lt
  rw [probReal_compl_eq_one_sub hgood_meas] at hcompl_lt
  linarith

private lemma hasLaw_col_div_sqrt_diag_stdGaussianMatrix {N d : ℕ} {Cov : Matrix (Fin d) (Fin d) ℝ}
    (hCov : Cov.PosSemidef) {j : Fin d} (hj : 0 < Cov j j) :
    HasLaw (fun G : Matrix (Fin N) (Fin d) ℝ ↦
        Matrix.of fun i (_ : Fin 1) ↦ (Cov j j).sqrt⁻¹ * (G * CFC.sqrt Cov) i j)
      (TauCeti.Probability.stdGaussianMatrix N 1) (TauCeti.Probability.stdGaussianMatrix N d) := by
  let S := CFC.sqrt Cov
  let w : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun k _ ↦ (Cov j j).sqrt⁻¹ * S k j
  have hfn : (fun G : Matrix (Fin N) (Fin d) ℝ ↦
      Matrix.of fun i (_ : Fin 1) ↦ (Cov j j).sqrt⁻¹ * (G * S) i j) =
      fun G ↦ (1 : Matrix (Fin N) (Fin N) ℝ) * G * w + 0 := by
    funext G; ext i a; fin_cases a
    simp only [Matrix.one_mul, add_zero, Matrix.of_apply, Matrix.mul_apply, w, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hwTw : wᵀ * (1 : Matrix (Fin d) (Fin d) ℝ) * w = 1 := by
    ext a b; fin_cases a; fin_cases b
    simp only [Matrix.mul_one, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply_eq, w]
    calc ∑ k : Fin d, ((Cov j j).sqrt⁻¹ * S k j) * ((Cov j j).sqrt⁻¹ * S k j)
        = (Cov j j).sqrt⁻¹ ^ 2 * ∑ k : Fin d, (S k j) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (Cov j j)⁻¹ * Cov j j := by
          rw [col_sq_sum_sqrt_fin hCov j, inv_pow, Real.sq_sqrt hj.le]
      _ = 1 := inv_mul_cancel₀ hj.ne'
  refine ⟨by fun_prop, ?_⟩
  rw [hfn, TauCeti.Probability.stdGaussianMatrix_def,
    TauCeti.Probability.map_mul_mul_add_matrixNormalMeasure 0 Matrix.PosSemidef.one
      Matrix.PosSemidef.one 1 w 0]
  rw [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.mul_one, Matrix.transpose_one,
    Matrix.mul_one, hwTw, TauCeti.Probability.stdGaussianMatrix_def]

private lemma small_N_log_ineq {d N : ℕ} (hd : 2 ≤ d) (hN1 : 1 ≤ N) (hN6000 : N < 6000) :
    let x : ℝ := Real.log d / N
    1 / 2 ≤ gaussianRSCPenaltyConst * x ∧
      1 + Real.sqrt (16 * x) + 8 * x ≤ gaussianRSCPenaltyConst * x := by
  intro x
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hNle : (N : ℝ) ≤ 6000 := by exact_mod_cast hN6000.le
  have h2d : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog_ge : Real.log 2 ≤ Real.log d := Real.log_le_log (by norm_num) h2d
  have hlog2 : (0.693 : ℝ) < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
  have hx_ge : (0.693 : ℝ) / 6000 ≤ x := by
    dsimp [x]
    calc (0.693 : ℝ) / 6000 ≤ Real.log 2 / 6000 := by gcongr
      _ ≤ Real.log d / 6000 := by gcongr
      _ ≤ Real.log d / N := by gcongr
  have hx_nn : 0 ≤ x := le_trans (by norm_num) hx_ge
  have hsqrt_le : Real.sqrt (16 * x) ≤ 1 + 4 * x := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    nlinarith [sq_nonneg (1 - 4 * x)]
  rw [gaussianRSCPenaltyConst_def]
  constructor <;> linarith

/-- **Small-sample Gaussian RSC/RSM bound**: whenever `2 ≤ d` and `1 ≤ N < 6000`, for every `d × d`
positive semidefinite covariance `Cov`, `(G * CFC.sqrt Cov)` satisfies the quadratic RSC/RSM
inequalities with penalty `c₁ ζ (log d / N)` and probability greater than `1 - exp(-c₀ N)` under
`stdGaussianMatrix N d`. -/
theorem stdGaussianMatrix_smallN_rsc_rsm {N d : ℕ} (hd : 2 ≤ d) (hN1 : 1 ≤ N)
    (hN6000 : N < 6000) (Cov : Matrix (Fin d) (Fin d) ℝ) (hCov : Cov.PosSemidef) :
    let ζ : ℝ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun j ↦ Cov j j
    1 - Real.exp (-gaussianRSCExpRate * N) <
      (TauCeti.Probability.stdGaussianMatrix N d).real
        { G : Matrix (Fin N) (Fin d) ℝ |
          (∀ u : Fin d → ℝ, (1 / 2 : ℝ) * (u ⬝ᵥ (Cov *ᵥ u)) -
              gaussianRSCPenaltyConst * ζ * (Real.log d / N) * (PaperLib.Matrix.vecL1Norm u) ^ 2 ≤
              PaperLib.Matrix.designNormSq (G * CFC.sqrt Cov) u) ∧
          (∀ u : Fin d → ℝ, PaperLib.Matrix.designNormSq (G * CFC.sqrt Cov) u ≤
              2 * (u ⬝ᵥ (Cov *ᵥ u)) +
              gaussianRSCPenaltyConst * ζ * (Real.log d / N) *
                (PaperLib.Matrix.vecL1Norm u) ^ 2) } := by
  intro ζ
  have hne : NeZero d := ⟨by omega⟩
  have hnon : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let S := CFC.sqrt Cov
  let badCol : Fin d → Set (Matrix (Fin N) (Fin d) ℝ) := fun j ↦
    { G | Cov j j ≠ 0 ∧ (gaussianRSCPenaltyConst * Real.log d / N) * Cov j j <
        (1 / N : ℝ) * ∑ i : Fin N, ((G * S) i j) ^ 2 }
  let good : Set (Matrix (Fin N) (Fin d) ℝ) :=
    { G | (∀ u : Fin d → ℝ, (1 / 2 : ℝ) * (u ⬝ᵥ (Cov *ᵥ u)) -
              gaussianRSCPenaltyConst * ζ * (Real.log d / N) * (PaperLib.Matrix.vecL1Norm u) ^ 2 ≤
              PaperLib.Matrix.designNormSq (G * S) u) ∧
          (∀ u : Fin d → ℝ, PaperLib.Matrix.designNormSq (G * S) u ≤ 2 * (u ⬝ᵥ (Cov *ᵥ u)) +
              gaussianRSCPenaltyConst * ζ * (Real.log d / N) *
                (PaperLib.Matrix.vecL1Norm u) ^ 2) }
  have hgood_meas : MeasurableSet good := by
    have hmap := Matrix.measurableSet_rsc_rsm (M := Fin N) (J := Fin d) Cov
      (gaussianRSCPenaltyConst * ζ * (Real.log d / N))
    exact hmap.preimage (continuous_id.matrix_mul continuous_const).measurable
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hζ_nn : 0 ≤ ζ :=
    (hCov.diag_nonneg (i := 0)).trans (Finset.le_sup' (fun j ↦ Cov j j) (Finset.mem_univ _))
  have hineq := small_N_log_ineq hd hN1 hN6000
  have hsub_compl : (⋃ j : Fin d, badCol j)ᶜ ⊆ good := by
    intro G hG
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_and,
      not_lt, badCol] at hG
    refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
    · have hquad := Matrix.dotProduct_mulVec_le_supDiag_mul_vecL1Norm_sq hCov u
      have h1 : (1 / 2 : ℝ) * (u ⬝ᵥ (Cov *ᵥ u)) ≤
          gaussianRSCPenaltyConst * ζ * (Real.log d / N) * (PaperLib.Matrix.vecL1Norm u) ^ 2 := by
        calc (1 / 2 : ℝ) * (u ⬝ᵥ (Cov *ᵥ u))
            ≤ (1 / 2 : ℝ) * (ζ * (PaperLib.Matrix.vecL1Norm u) ^ 2) :=
              mul_le_mul_of_nonneg_left hquad (by norm_num)
          _ ≤ (gaussianRSCPenaltyConst * (Real.log d / N)) *
                (ζ * (PaperLib.Matrix.vecL1Norm u) ^ 2) :=
              mul_le_mul_of_nonneg_right hineq.1 (mul_nonneg hζ_nn (sq_nonneg _))
          _ = gaussianRSCPenaltyConst * ζ * (Real.log d / N) *
                (PaperLib.Matrix.vecL1Norm u) ^ 2 := by ring
      linarith [PaperLib.Matrix.designNormSq_nonneg (G * S) u]
    · have hcol_bound (j : Fin d) :
          (1 / N : ℝ) * ∑ i : Fin N, ((G * S) i j) ^ 2 ≤
            gaussianRSCPenaltyConst * ζ * (Real.log d / N) := by
        by_cases hjj : Cov j j = 0
        · have hS0 : ∀ k, S k j = 0 := fun k ↦ by
            have hsum := col_sq_sum_sqrt_fin hCov j
            rw [hjj] at hsum
            exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ sq_nonneg _).mp
              hsum k (Finset.mem_univ k))
          have hGS0 : ∀ i, (G * S) i j = 0 := fun i ↦ by
            simp [Matrix.mul_apply, hS0]
          simp only [hGS0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            Finset.sum_const_zero, mul_zero]
          have hlog_nn : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
          exact mul_nonneg (mul_nonneg gaussianRSCPenaltyConst_pos.le hζ_nn)
            (div_nonneg hlog_nn hNpos.le)
        · have hbj := hG j hjj
          have hjj_le : Cov j j ≤ ζ := Finset.le_sup' (fun k ↦ Cov k k) (Finset.mem_univ j)
          have hlog_nn : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
          have hc_nn : 0 ≤ gaussianRSCPenaltyConst * (Real.log d / N) :=
            mul_nonneg gaussianRSCPenaltyConst_pos.le (div_nonneg hlog_nn hNpos.le)
          calc (1 / N : ℝ) * ∑ i : Fin N, ((G * S) i j) ^ 2
              ≤ (gaussianRSCPenaltyConst * Real.log d / N) * Cov j j := hbj
            _ = (gaussianRSCPenaltyConst * (Real.log d / N)) * Cov j j := by ring
            _ ≤ (gaussianRSCPenaltyConst * (Real.log d / N)) * ζ :=
                mul_le_mul_of_nonneg_left hjj_le hc_nn
            _ = gaussianRSCPenaltyConst * ζ * (Real.log d / N) := by ring
      let col : Fin d → EuclideanSpace ℝ (Fin N) := fun j ↦ WithLp.toLp 2 fun i ↦ (G * S) i j
      have hvec : WithLp.toLp 2 ((G * S).mulVec u) = ∑ j : Fin d, u j • col j := by
        ext i
        simp [col, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      let C : ℝ := Real.sqrt (N * (gaussianRSCPenaltyConst * ζ * (Real.log d / N)))
      have hcol_norm (j : Fin d) : ‖col j‖ ≤ C := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        refine Real.sqrt_le_sqrt ?_
        have hsq : ‖col j‖ ^ 2 = ∑ i : Fin N, ((G * S) i j) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [col, Real.norm_eq_abs, sq_abs]
        rw [hsq]
        have := mul_le_mul_of_nonneg_left (hcol_bound j) hNpos.le
        rwa [← mul_assoc, mul_one_div_cancel hNpos.ne', one_mul] at this
      have hnorm_vec : ‖WithLp.toLp 2 ((G * S).mulVec u)‖ ≤ C * PaperLib.Matrix.vecL1Norm u := by
        rw [hvec]
        calc ‖∑ j : Fin d, u j • col j‖
            ≤ ∑ j : Fin d, ‖u j • col j‖ := norm_sum_le Finset.univ _
          _ = ∑ j : Fin d, |u j| * ‖col j‖ :=
              Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ∑ j : Fin d, |u j| * C :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hcol_norm j) (abs_nonneg _)
          _ = C * PaperLib.Matrix.vecL1Norm u := by
              rw [← Finset.sum_mul, mul_comm, PaperLib.Matrix.vecL1Norm_def]
      have hdesign : PaperLib.Matrix.designNormSq (G * S) u ≤
          gaussianRSCPenaltyConst * ζ * (Real.log d / N) * (PaperLib.Matrix.vecL1Norm u) ^ 2 := by
        rw [PaperLib.Matrix.designNormSq_def, Fintype.card_fin]
        have hsum_sq : ∑ i : Fin N, ((G * S).mulVec u i) ^ 2 =
            ‖WithLp.toLp 2 ((G * S).mulVec u)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
        rw [hsum_sq]
        have hlog_nn : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
        have hC_sq : C ^ 2 = N * (gaussianRSCPenaltyConst * ζ * (Real.log d / N)) :=
          Real.sq_sqrt (mul_nonneg hNpos.le (mul_nonneg (mul_nonneg gaussianRSCPenaltyConst_pos.le
            hζ_nn) (div_nonneg hlog_nn hNpos.le)))
        calc (1 / (N : ℝ)) * ‖WithLp.toLp 2 ((G * S).mulVec u)‖ ^ 2
            ≤ (1 / (N : ℝ)) * (C * PaperLib.Matrix.vecL1Norm u) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_vec 2)
                (one_div_nonneg.mpr hNpos.le)
          _ = (1 / (N : ℝ)) * (C ^ 2 * (PaperLib.Matrix.vecL1Norm u) ^ 2) := by rw [mul_pow]
          _ = gaussianRSCPenaltyConst * ζ * (Real.log d / N) *
                (PaperLib.Matrix.vecL1Norm u) ^ 2 := by
              rw [hC_sq]; field_simp [hNpos.ne']
      have hq_nn : 0 ≤ 2 * (u ⬝ᵥ (Cov *ᵥ u)) :=
        mul_nonneg (by norm_num) (hCov.dotProduct_mulVec_nonneg u)
      linarith
  have hcol_tail (j : Fin d) :
      (TauCeti.Probability.stdGaussianMatrix N d).real (badCol j) ≤
        Real.exp (-4 * Real.log d) := by
    by_cases hjj : Cov j j = 0
    · have hempty : badCol j = ∅ := by ext G; simp [badCol, hjj]
      rw [hempty, measureReal_empty]
      exact (Real.exp_pos _).le
    · have hj_pos : 0 < Cov j j := lt_of_le_of_ne (hCov.diag_nonneg (i := j)) (Ne.symm hjj)
      let T : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin 1) ℝ :=
        fun G ↦ Matrix.of fun i _ ↦ (Cov j j).sqrt⁻¹ * (G * S) i j
      have hT_meas : Measurable T := by dsimp [T]; fun_prop
      have hlaw := hasLaw_col_div_sqrt_diag_stdGaussianMatrix (N := N) hCov hj_pos
      let X : Fin N → Matrix (Fin N) (Fin d) ℝ → ℝ := fun i G ↦ (T G i 0) ^ 2 - 1
      have hind_T : iIndepFun (fun i : Fin N ↦ fun G ↦ T G i 0)
          (TauCeti.Probability.stdGaussianMatrix N d) :=
        iIndepFun_comp_hasLaw hT_meas hlaw.map_eq (iIndepFun_col0_stdGaussianMatrix N)
          fun _ ↦ by fun_prop
      have hindep : iIndepFun X (TauCeti.Probability.stdGaussianMatrix N d) :=
        hind_T.comp (fun _ t ↦ t ^ 2 - 1) fun _ ↦
          (continuous_id.pow 2 |>.sub continuous_const).measurable
      have hlaw_i (i : Fin N) : HasLaw (fun G ↦ T G i 0) (gaussianReal 0 1)
          (TauCeti.Probability.stdGaussianMatrix N d) := by
        have h0 := hasLaw_col0_stdGaussianMatrix N i
        have hcol_m : Measurable (fun M : Matrix (Fin N) (Fin 1) ℝ ↦ M i 0) := by fun_prop
        refine ⟨(hcol_m.comp hT_meas).aemeasurable, ?_⟩
        change Measure.map ((fun M : Matrix (Fin N) (Fin 1) ℝ ↦ M i 0) ∘ T)
          (TauCeti.Probability.stdGaussianMatrix N d) = gaussianReal 0 1
        rw [← Measure.map_map hcol_m hT_meas, hlaw.map_eq, h0.map_eq]
      have hsg_each (i : Fin N) : HasTwoSidedSubGammaMGF (X i) 2 2
          (TauCeti.Probability.stdGaussianMatrix N d) :=
        hasTwoSidedSubGammaMGF_sq_sub_one_gaussianReal (hlaw_i i)
      have hneN : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
      have hsup_c : (Finset.univ : Finset (Fin N)).sup (fun _ ↦ (2 : ℝ≥0)) = 2 :=
        Finset.sup_const Finset.univ_nonempty 2
      have hsum_v : ∑ _i : Fin N, (2 : ℝ≥0) = 2 * (N : ℝ≥0) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hsum_sg : HasTwoSidedSubGammaMGF (fun G ↦ ∑ i : Fin N, X i G)
          (2 * (N : ℝ≥0)) 2 (TauCeti.Probability.stdGaussianMatrix N d) := by
        have h := HasTwoSidedSubGammaMGF.sum_of_iIndepFun hindep (s := Finset.univ)
          fun i _ ↦ hsg_each i
        rwa [hsum_v, hsup_c] at h
      have hscaled := hsum_sg.const_mul (1 / (N : ℝ))
      let Zbar : Matrix (Fin N) (Fin d) ℝ → ℝ := fun G ↦ (1 / (N : ℝ)) * ∑ i : Fin N, (T G i 0) ^ 2
      have hstat : (fun G ↦ (1 / (N : ℝ)) * ∑ i : Fin N, X i G) = fun G ↦ Zbar G - 1 := by
        funext G
        simp only [X, Zbar, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, mul_sub]
        rw [mul_comm (1 / (N : ℝ)) (N : ℝ), mul_one_div_cancel hNpos.ne']
      rw [hstat] at hscaled
      let v0 : ℝ≥0 := (2 : ℝ≥0) / (N : ℝ≥0)
      let c0 : ℝ≥0 := (2 : ℝ≥0) / (N : ℝ≥0)
      have hv_eq : ‖(1 / (N : ℝ))‖₊ ^ 2 * (2 * (N : ℝ≥0)) = v0 := by
        apply NNReal.coe_injective
        simp only [NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm,
          Real.norm_of_nonneg (one_div_nonneg.mpr hNpos.le), NNReal.coe_ofNat, NNReal.coe_natCast,
          v0, NNReal.coe_div]
        field_simp [hNpos.ne']
      have hc_eq : ‖(1 / (N : ℝ))‖₊ * (2 : ℝ≥0) = c0 := by
        apply NNReal.coe_injective
        simp only [NNReal.coe_mul, coe_nnNorm, Real.norm_of_nonneg (one_div_nonneg.mpr hNpos.le),
          NNReal.coe_ofNat, c0, NNReal.coe_div, NNReal.coe_natCast]
        ring
      rw [hv_eq, hc_eq] at hscaled
      have hc0_pos : 0 < c0 := by
        dsimp [c0]; exact div_pos (by norm_num) (Nat.cast_pos.mpr hN1)
      have hs_nn : 0 ≤ 4 * Real.log d :=
        mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d)))
      have htail := hscaled.right.measureReal_ge_quantile_le (Or.inr hc0_pos) hs_nn
      have hbad_sub : badCol j ⊆
          { G | Real.sqrt (2 * (v0 : ℝ) * (4 * Real.log d)) + (c0 : ℝ) * (4 * Real.log d) ≤
              Zbar G - 1 } := by
        intro G hG
        simp only [Set.mem_ofPred_eq, badCol] at hG ⊢
        have hZ_eq : Zbar G = ((1 / (N : ℝ)) * ∑ i : Fin N, ((G * S) i j) ^ 2) / Cov j j := by
          simp only [Zbar, T, Matrix.of_apply, mul_pow, inv_pow, Real.sq_sqrt hj_pos.le,
            ← Finset.mul_sum]
          ring
        have hZ_gt : gaussianRSCPenaltyConst * (Real.log d / N) < Zbar G := by
          rw [hZ_eq, lt_div_iff₀ hj_pos]
          linarith [hG.2, show gaussianRSCPenaltyConst * Real.log d / N * Cov j j =
            gaussianRSCPenaltyConst * (Real.log d / N) * Cov j j by ring]
        have hv_eq' : 2 * (v0 : ℝ) * (4 * Real.log d) = 16 * (Real.log d / N) := by
          simp only [v0, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_natCast]; ring
        have hc_eq' : (c0 : ℝ) * (4 * Real.log d) = 8 * (Real.log d / N) := by
          simp only [c0, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_natCast]; ring
        rw [hv_eq', hc_eq']
        linarith [hineq.2]
      refine (measureReal_mono hbad_sub).trans (htail.trans_eq ?_)
      congr 1; ring
  have hunion : (TauCeti.Probability.stdGaussianMatrix N d).real (⋃ j : Fin d, badCol j) ≤
      1 / 8 := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hlog_eq : Real.exp (-4 * Real.log d) = ((d : ℝ) ^ 4)⁻¹ := by
      rw [show (-4 * Real.log d) = Real.log ((d : ℝ) ^ (-4 : ℤ)) by
          rw [Real.log_zpow (d : ℝ) (-4)]; push_cast; ring,
        Real.exp_log (zpow_pos hd_pos (-4)),
        show (-4 : ℤ) = -(4 : ℕ) by rfl, zpow_neg, zpow_natCast]
    calc (TauCeti.Probability.stdGaussianMatrix N d).real (⋃ j : Fin d, badCol j)
        ≤ ∑ _j : Fin d, Real.exp (-4 * Real.log d) :=
          (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun j _ ↦ hcol_tail j)
      _ = (d : ℝ) * ((d : ℝ) ^ 4)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hlog_eq]
      _ = ((d : ℝ) ^ 3)⁻¹ := by
          field_simp [hd_pos.ne']
      _ ≤ (1 / 8 : ℝ) := by
          have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
          have hd3 : (8 : ℝ) ≤ (d : ℝ) ^ 3 :=
            calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
              _ ≤ (d : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hd2 3
          rw [one_div]; exact inv_anti₀ (by norm_num) hd3
  have hexp_gt : (1 / 8 : ℝ) < Real.exp (-gaussianRSCExpRate * N) := by
    have hc0_le : gaussianRSCExpRate * N ≤ 1 / 2 := by
      rw [gaussianRSCExpRate_def]
      have hN_le : (N : ℝ) ≤ 6000 := by exact_mod_cast hN6000.le
      calc (1 / (49 * 36 ^ 48 : ℝ)) * N
          ≤ (1 / (49 * 36 ^ 48 : ℝ)) * 6000 := by gcongr
        _ ≤ 1 / 2 := by norm_num
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-gaussianRSCExpRate * N) := by
      have := Real.add_one_le_exp (-gaussianRSCExpRate * N)
      linarith
    linarith
  have hgood_compl : (TauCeti.Probability.stdGaussianMatrix N d).real goodᶜ ≤
      (TauCeti.Probability.stdGaussianMatrix N d).real (⋃ j : Fin d, badCol j) :=
    measureReal_mono fun G hG ↦ by_contra fun hn ↦ hG (hsub_compl hn)
  rw [probReal_compl_eq_one_sub hgood_meas] at hgood_compl
  linarith

end GaussianOneDimAndSmallN

end ProbabilityTheory
