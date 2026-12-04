/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.WassersteinCLT.Basic

import PaperLib.Probability.CentralLimitTheorem.WassersteinCLT.SteinAveraging
import PaperLib.Probability.CentralLimitTheorem.WassersteinCLT.MehlerSteinVariance
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Mikulincer's Quadratic Wasserstein Central Limit Theorem for Wishart Symmetric Tensors

Proves under standard Lean axioms Dan Mikulincer's non-asymptotic quadratic Wasserstein central
limit theorem for centered higher-order Gaussian Wishart symmetric tensors on
$\mathrm{Sym}_d(\mathbb{R}^n)$ (D. Mikulincer, *Int. Math. Res. Not.* **2022**, no. 18,
14139–14169, Theorems 2 and 5, combined with the Stein--transport inequality of M. Ledoux,
I. Nourdin, and G. Peccati, *Geom. Funct. Anal.* **25** (2015), no. 1, 256–306), together with its
degree-$d$ exponential prefactor corollary for $d \ge 2$, isometric Hilbert-space transfer
corollary, unconditional degree-$1$ exact Gaussian base case, and $k = 0$ sample-size sharpness
counterexample.

## Main declarations

- `ProbabilityTheory.mikulincer_wishart_tensor_wasserstein_clt`: proves
  $W_2^2(W_{n,d,k}, \mathcal{N}(0, \Sigma_{n,d})) \le (d + 1)^{C d} \|\Sigma_{n,d}\|_{\mathrm{op}}
  \|\Sigma_{n,d}^{-1}\|_{\mathrm{op}}^2 (n^{2d - 1} / k)$ for $n \ge 2, d \ge 1, k \ge 1$ under
  standard Lean axioms via the Mehler--Ornstein--Uhlenbeck Stein kernel, independent sample
  averaging, and the dynamical transport--Stein inequality.
- `ProbabilityTheory.mikulincer_wishart_tensor_wasserstein_clt_two_le_deg`: $d^{C' d}$ prefactor
  formulation for tensor degrees $d \ge 2$.
- `ProbabilityTheory.mikulincer_wishart_tensor_wasserstein_clt_isometric`: isometric transfer along
  any linear isometric equivalence $e \colon \mathrm{Sym}_d(\mathbb{R}^n) \to H$, recording
  Gaussianity of the pushed-forward target measure.
- `ProbabilityTheory.wassersteinEDist_wishartSymTensorLaw_deg_one_eq_zero`: degree-$1$ exact
  Gaussian identity $W_2^2(W_{n,1,k}, \mathcal{N}(0, \Sigma_{n,1})) = 0$.
- `ProbabilityTheory.not_mikulincer_wishart_bound_zero_samples`: refutation of omitting $1 \le k$
  at $n = 2, d = 1, k = 0$ for every $C \in \mathbb{R}$.
-/

public section

open MeasureTheory Filter Set Real
open scoped ENNReal RealInnerProductSpace Nat Matrix

namespace ProbabilityTheory

/-! ### Private auxiliary bounds: Gaussian moments, covariance positivity, and Mehler Gram bound -/

section WishartProofHelpers

/-- Elementary upper bound `(2m - 1)‼ ≤ (2m)^m` for all `m : ℕ`. -/
private lemma doubleFactorial_two_mul_sub_one_le (m : ℕ) :
    ((2 * m - 1 : ℕ)‼ : ℝ) ≤ (2 * (m : ℝ)) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => norm_num [Nat.doubleFactorial]
    | succ m' =>
      have hstep : 2 * (m' + 2) - 1 = (2 * (m' + 1) - 1) + 2 := by omega
      rw [hstep, Nat.doubleFactorial_add_two]
      push_cast at ih ⊢
      have hle1 : (2 * (m' : ℝ) + 1 + 2) ≤ 2 * ((m' : ℝ) + 1 + 1) := by linarith
      have hle2 : (2 * ((m' : ℝ) + 1)) ^ (m' + 1) ≤ (2 * ((m' : ℝ) + 1 + 1)) ^ (m' + 1) :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      have hcast : ((2 * (m' + 1) - 1 : ℕ) : ℝ) = 2 * (m' : ℝ) + 1 := by
        rw [show 2 * (m' + 1) - 1 = 2 * m' + 1 by omega]; push_cast; ring
      calc
        (((2 * (m' + 1) - 1 : ℕ) : ℝ) + 2) * ((2 * (m' + 1) - 1 : ℕ)‼ : ℝ)
          = (2 * (m' : ℝ) + 1 + 2) * ((2 * (m' + 1) - 1 : ℕ)‼ : ℝ) := by rw [hcast]
        _ ≤ (2 * ((m' : ℝ) + 1 + 1)) * (2 * ((m' : ℝ) + 1)) ^ (m' + 1) :=
              mul_le_mul hle1 ih (by positivity) (by positivity)
        _ ≤ (2 * ((m' : ℝ) + 1 + 1)) * (2 * ((m' : ℝ) + 1 + 1)) ^ (m' + 1) :=
              mul_le_mul_of_nonneg_left hle2 (by positivity)
        _ = (2 * ((m' : ℝ) + 1 + 1)) ^ (m' + 2) := by rw [← pow_succ']

/-- Power-mean inequality `(∑ i, f i)^m ≤ (card ι)^(m - 1) * ∑ i, (f i)^m` for `f ≥ 0` and
`m ≥ 1`. -/
private lemma pow_sum_le_card_mul_sum_pow {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) {m : ℕ} (hm : 1 ≤ m) :
    (∑ i : ι, f i) ^ m ≤ (Fintype.card ι : ℝ) ^ (m - 1) * ∑ i : ι, (f i) ^ m := by
  by_cases hcard : Fintype.card ι = 0
  · have hemp : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    have huniv : (Finset.univ : Finset ι) = ∅ := Finset.univ_eq_empty_iff.mpr hemp
    rw [huniv]
    simp [zero_pow (by omega : m ≠ 0)]
  · have hc_pos : (0 : ℝ) < (Fintype.card ι : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    have hconv := (convexOn_pow m).map_sum_le
      (t := Finset.univ) (w := fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) (p := f)
      (fun _ _ ↦ inv_nonneg.mpr hc_pos.le)
      (by simp [Finset.sum_const, nsmul_eq_mul, hc_pos.ne'])
      (fun i _ ↦ hf i)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hconv
    rw [mul_pow, inv_pow] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv (pow_nonneg hc_pos.le m)
    have h1 : (Fintype.card ι : ℝ) ^ m *
        (((Fintype.card ι : ℝ) ^ m)⁻¹ * (∑ i, f i) ^ m) = (∑ i, f i) ^ m := by
      field_simp [hc_pos.ne']
    have h2 : (Fintype.card ι : ℝ) ^ m * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, f i ^ m) =
        (Fintype.card ι : ℝ) ^ (m - 1) * ∑ i, f i ^ m := by
      have hm1 : (Fintype.card ι : ℝ) ^ m =
          (Fintype.card ι : ℝ) ^ (m - 1) * (Fintype.card ι : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel hm]
      rw [hm1]
      field_simp [hc_pos.ne']
    linarith

/-- Even Euclidean norm moment bound under the standard Gaussian measure `γ_n`:
`∫ ‖w‖^(2m) ∂γ_n ≤ n^m * (2m)^m` for all `m ≥ 1`. -/
private lemma integral_norm_pow_two_mul_stdGaussian_le {n m : ℕ} (hm : 1 ≤ m) :
    ∫ w : EuclideanSpace ℝ (Fin n), ‖w‖ ^ (2 * m)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
      (n : ℝ) ^ m * (2 * (m : ℝ)) ^ m := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  have hnorm_le (w : EuclideanSpace ℝ (Fin n)) :
      ‖w‖ ^ (2 * m) ≤ (n : ℝ) ^ (m - 1) * ∑ r : Fin n, (w.ofLp r) ^ (2 * m) := by
    have hsq : ‖w‖ ^ 2 = ∑ r : Fin n, (w.ofLp r) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine Finset.sum_congr rfl fun r _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    rw [pow_mul, hsq]
    have hpm := pow_sum_le_card_mul_sum_pow (f := fun r : Fin n ↦ (w.ofLp r) ^ 2)
      (fun _ ↦ sq_nonneg _) hm
    simp only [Fintype.card_fin, ← pow_mul] at hpm
    exact hpm
  have hint_coord (r : Fin n) : Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦
      (w.ofLp r) ^ (2 * m)) γ := by
    have hmp : MeasurePreserving (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp r) γ
        (gaussianReal 0 1) := by
      have h := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin n)))
        Matrix.PosSemidef.one (i := r)
      simpa [multivariateGaussian_zero_one] using h
    have h1 : Integrable (fun x : ℝ ↦ x ^ (2 * m)) (gaussianReal 0 1) := by
      have hm_lp : MemLp (id : ℝ → ℝ) ((2 * m : ℕ) : ℝ≥0∞) (gaussianReal 0 1) :=
        IsGaussian.memLp_id (gaussianReal 0 1) _ (ENNReal.natCast_ne_top _)
      have hint_abs := hm_lp.integrable_norm_rpow (by positivity) (ENNReal.natCast_ne_top _)
      refine hint_abs.mono' ((continuous_pow (2 * m)).aestronglyMeasurable)
        (.of_forall fun x ↦ ?_)
      simp only [id_eq, Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast, abs_pow,
        le_rfl]
    exact hmp.integrable_comp_of_integrable h1
  have hint_norm : Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w‖ ^ (2 * m)) γ := by
    refine ((integrable_finsetSum Finset.univ fun r _ ↦ hint_coord r).const_mul
      ((n : ℝ) ^ (m - 1))).mono'
      ((continuous_norm.pow (2 * m)).aestronglyMeasurable) (.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) _)]
    exact hnorm_le w
  have hcoord_eq (r : Fin n) : ∫ w : EuclideanSpace ℝ (Fin n), (w.ofLp r) ^ (2 * m) ∂γ =
      ((2 * m - 1 : ℕ)‼ : ℝ) := by
    have hmp : MeasurePreserving (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp r) γ
        (gaussianReal 0 1) := by
      have h := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin n)))
        Matrix.PosSemidef.one (i := r)
      simpa [multivariateGaussian_zero_one] using h
    calc
      ∫ w : EuclideanSpace ℝ (Fin n), (w.ofLp r) ^ (2 * m) ∂γ
        = ∫ x : ℝ, x ^ (2 * m) ∂(γ.map (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp r)) :=
          (integral_map ((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.measurable).aemeasurable
            ((continuous_pow (2 * m)).aestronglyMeasurable)).symm
      _ = ∫ x : ℝ, x ^ (2 * m) ∂gaussianReal 0 1 := by rw [hmp.map_eq]
      _ = ((2 * m - 1 : ℕ)‼ : ℝ) := by
          simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 m
  calc
    ∫ w, ‖w‖ ^ (2 * m) ∂γ
      ≤ ∫ w, (n : ℝ) ^ (m - 1) * ∑ r : Fin n, (w.ofLp r) ^ (2 * m) ∂γ :=
          integral_mono hint_norm
            ((integrable_finsetSum _ fun r _ ↦ hint_coord r).const_mul _) hnorm_le
    _ = (n : ℝ) ^ (m - 1) * ∑ r : Fin n, ∫ w, (w.ofLp r) ^ (2 * m) ∂γ := by
          rw [integral_const_mul, integral_finsetSum _ fun r _ ↦ hint_coord r]
    _ = (n : ℝ) ^ (m - 1) * ((n : ℝ) * ((2 * m - 1 : ℕ)‼ : ℝ)) := by
          simp_rw [hcoord_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (n : ℝ) ^ m * ((2 * m - 1 : ℕ)‼ : ℝ) := by
          rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hm]
    _ ≤ (n : ℝ) ^ m * (2 * (m : ℝ)) ^ m :=
          mul_le_mul_of_nonneg_left (doubleFactorial_two_mul_sub_one_le m) (by positivity)

/-- Strict positive definiteness of the Gaussian symmetric tensor covariance matrix `Σ_{n,d}`
for all degrees `d ≥ 1`. -/
private lemma posDef_gaussianSymTensorCovMatrix {n d : ℕ} (hd : 1 ≤ d) :
    (gaussianSymTensorCovMatrix n d).PosDef := by
  set S := gaussianSymTensorCovMatrix n d
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  set F : EuclideanSpace ℝ (Fin n) → SymEuclideanTensor n d :=
    fun w ↦ symEuclideanTensorPower n d w - gaussianSymTensorMean n d
  have hpsd : S.PosSemidef := posSemidef_gaussianSymTensorCovMatrix n d
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hpsd.isHermitian, fun v hv ↦ ?_⟩
  have hnonneg : 0 ≤ star v ⬝ᵥ S *ᵥ v := hpsd.dotProduct_mulVec_nonneg v
  refine lt_of_le_of_ne' hnonneg fun hzero ↦ hv ?_
  have hF_meas : Measurable F := (measurable_symEuclideanTensorPower n d).sub measurable_const
  have hF_cont : Continuous F := (continuous_symEuclideanTensorPower n d).sub continuous_const
  have hF2 : MemLp F 2 γ :=
    (memLp_symEuclideanTensorPower_stdGaussian n d (p := 2) ENNReal.ofNat_ne_top).sub
      (memLp_const _)
  have hF_mean : ∫ w, F w ∂γ = 0 := by
    have h1 : Integrable (symEuclideanTensorPower n d) γ :=
      (memLp_symEuclideanTensorPower_stdGaussian n d (p := 1) ENNReal.one_ne_top).integrable le_rfl
    rw [integral_sub h1 (integrable_const _), integral_const, probReal_univ, one_smul,
      gaussianSymTensorMean_eq_integral, sub_self]
  have hcoord2 (I : SymMultiIndex n d) : MemLp (fun w ↦ (F w).ofLp I) 2 γ := by
    simpa [EuclideanSpace.coe_proj] using
      hF2.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj (𝕜 := ℝ) I)
  have hcoord_mean (I : SymMultiIndex n d) : ∫ w, (F w).ofLp I ∂γ = 0 := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) I).integral_comp_comm (hF2.integrable one_le_two)
    simp only [EuclideanSpace.coe_proj, hF_mean, map_zero] at h
    exact h
  have hlaw : γ.map F = centeredGaussianSymTensorLaw n d := by
    rw [centeredGaussianSymTensorLaw_def, gaussianSymTensorLaw_def,
      Measure.map_map (continuous_sub_right _).measurable (measurable_symEuclideanTensorPower n d)]
    rfl
  have hS_entry (I J : SymMultiIndex n d) : S I J = ∫ w, (F w).ofLp I * (F w).ofLp J ∂γ := by
    dsimp only [S]
    rw [← covMatrix_centeredGaussianSymTensorLaw n d, ← hlaw, TauCeti.covMatrix_apply]
    change cov[⇑(EuclideanSpace.proj (𝕜 := ℝ) I),
      ⇑(EuclideanSpace.proj (𝕜 := ℝ) J); γ.map F] = _
    rw [covariance_map (EuclideanSpace.proj (𝕜 := ℝ) I).continuous.aestronglyMeasurable
      (EuclideanSpace.proj (𝕜 := ℝ) J).continuous.aestronglyMeasurable hF_meas.aemeasurable]
    change cov[fun w ↦ (F w).ofLp I, fun w ↦ (F w).ofLp J; γ] = _
    rw [covariance_eq_sub (hcoord2 I) (hcoord2 J), hcoord_mean I, hcoord_mean J, mul_zero, sub_zero]
    rfl
  have hint_prod (I J : SymMultiIndex n d) :
      Integrable (fun w ↦ v I * v J * ((F w).ofLp I * (F w).ofLp J)) γ :=
    ((hcoord2 I).integrable_mul (hcoord2 J)).const_mul (v I * v J)
  have hquad : star v ⬝ᵥ S *ᵥ v =
      ∫ w, (∑ I : SymMultiIndex n d, v I * (F w).ofLp I) ^ 2 ∂γ := by
    have hsum_eq (w : EuclideanSpace ℝ (Fin n)) :
        (∑ I : SymMultiIndex n d, v I * (F w).ofLp I) ^ 2 =
          ∑ I : SymMultiIndex n d, ∑ J : SymMultiIndex n d,
            v I * v J * ((F w).ofLp I * (F w).ofLp J) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ ↦ by ring
    simp_rw [hsum_eq]
    rw [integral_finsetSum _ fun I _ ↦ integrable_finsetSum _ fun J _ ↦ hint_prod I J]
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [integral_finsetSum _ fun J _ ↦ hint_prod I J]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [integral_const_mul, ← hS_entry I J]
    ring
  rw [hquad] at hzero
  have hint_sq : Integrable (fun w ↦ (∑ I : SymMultiIndex n d, v I * (F w).ofLp I) ^ 2) γ := by
    have heq : (fun w ↦ (∑ I : SymMultiIndex n d, v I * (F w).ofLp I) ^ 2) =
        fun w ↦ ∑ I, ∑ J, v I * v J * ((F w).ofLp I * (F w).ofLp J) := funext fun w ↦ by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun J _ ↦ by ring
    rw [heq]
    exact integrable_finsetSum _ fun I _ ↦ integrable_finsetSum _ fun J _ ↦ hint_prod I J
  have hae_sq : (fun w ↦ (∑ I : SymMultiIndex n d, v I * (F w).ofLp I) ^ 2) =ᵐ[γ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hint_sq).mp hzero
  have hae_γ : ∀ᵐ w ∂γ, ∑ I : SymMultiIndex n d, v I * (F w).ofLp I = 0 := by
    filter_upwards [hae_sq] with w hw
    exact sq_eq_zero_iff.mp hw
  -- Pull back to `Measure.pi (gaussianReal 0 1)` and then to `volume` on `Fin n → ℝ`.
  set μπ : Measure (Fin n → ℝ) :=
    Measure.pi (fun _ : Fin n ↦ (gaussianReal 0 1 : Measure ℝ))
  set toE : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := WithLp.toLp 2
  have hmap : μπ.map toE = γ := map_pi_eq_stdGaussian
  let g : (Fin n → ℝ) → ℝ := fun x ↦ ∑ I : SymMultiIndex n d, v I * (F (toE x)).ofLp I
  have hg_cont : Continuous g := by
    have hcoord (I : SymMultiIndex n d) :
        Continuous (fun x : Fin n → ℝ ↦ (F (toE x)).ofLp I) :=
      (EuclideanSpace.proj (𝕜 := ℝ) I).continuous.comp
        (hF_cont.comp (PiLp.continuous_toLp 2 _))
    fun_prop
  have hae_π : ∀ᵐ x ∂μπ, g x = 0 := by
    have hcont_w : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦
        ∑ I : SymMultiIndex n d, v I * (F w).ofLp I) := by
      have hcoord (I : SymMultiIndex n d) : Continuous (fun w ↦ (F w).ofLp I) :=
        (EuclideanSpace.proj (𝕜 := ℝ) I).continuous.comp hF_cont
      fun_prop
    have hmset : MeasurableSet {w : EuclideanSpace ℝ (Fin n) |
        ∑ I : SymMultiIndex n d, v I * (F w).ofLp I = 0} :=
      (isClosed_eq hcont_w continuous_const).measurableSet
    rw [← hmap, ae_map_iff (PiLp.continuous_toLp 2 _).measurable.aemeasurable hmset] at hae_γ
    exact hae_γ
  have hae_vol : ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)), g x = 0 :=
    (TauCeti.Probability.pi_volume_absolutelyContinuous_pi_gaussianReal (Fin n)).ae_le hae_π
  have hg_zero : ∀ x : Fin n → ℝ, g x = 0 := by
    intro x
    by_contra hne
    have hopen : IsOpen (g ⁻¹' {0}ᶜ) := isOpen_compl_singleton.preimage hg_cont
    have hpos : 0 < (volume : Measure (Fin n → ℝ)) (g ⁻¹' {0}ᶜ) :=
      hopen.measure_pos volume ⟨x, hne⟩
    have hnull : (volume : Measure (Fin n → ℝ)) (g ⁻¹' {0}ᶜ) = 0 := by
      have : g ⁻¹' {0}ᶜ = {y | ¬ g y = 0} := rfl
      rw [this]
      exact ae_iff.mp hae_vol
    exact hpos.ne' hnull
  -- Evaluate at `x = 0` to eliminate the mean constant.
  have hmean_zero : ∑ I : SymMultiIndex n d, v I * (gaussianSymTensorMean n d).ofLp I = 0 := by
    have h0 := hg_zero 0
    have hP0 (I : SymMultiIndex n d) : (symEuclideanTensorPower n d (toE 0)).ofLp I = 0 := by
      rw [symEuclideanTensorPower_apply]
      have hsum_d : ∑ r : Fin n, I.1 r = d := Finset.mem_finAntidiagonal.mp I.2
      have hex : ∃ r : Fin n, I.1 r ≠ 0 := by
        by_contra! hall
        simp [hall] at hsum_d
        omega
      obtain ⟨r, hr⟩ := hex
      have hprod0 : ∏ i : Fin n, ((toE 0).ofLp i) ^ I.1 i = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r) (by simp [toE, zero_pow hr])
      rw [hprod0, mul_zero]
    have hF0 (I : SymMultiIndex n d) :
        (F (toE 0)).ofLp I = -(gaussianSymTensorMean n d).ofLp I := by
      change (EuclideanSpace.proj (𝕜 := ℝ) I) (symEuclideanTensorPower n d (toE 0) -
        gaussianSymTensorMean n d) = _
      rw [map_sub, EuclideanSpace.coe_proj]
      dsimp only
      rw [hP0 I, zero_sub]
    simp only [g, hF0, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] at h0
    exact h0
  have hpoly_zero (x : Fin n → ℝ) :
      ∑ I : SymMultiIndex n d,
        (v I * Real.sqrt (Nat.multinomial Finset.univ I.1 : ℝ)) *
          ∏ r : Fin n, (x r) ^ I.1 r = 0 := by
    have hx := hg_zero x
    have hsplit : g x = (∑ I : SymMultiIndex n d,
        (v I * Real.sqrt (Nat.multinomial Finset.univ I.1 : ℝ)) *
          ∏ r : Fin n, (x r) ^ I.1 r) -
        ∑ I : SymMultiIndex n d, v I * (gaussianSymTensorMean n d).ofLp I := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      have hsub : (F (toE x)).ofLp I =
          (symEuclideanTensorPower n d (toE x)).ofLp I - (gaussianSymTensorMean n d).ofLp I := by
        change (EuclideanSpace.proj (𝕜 := ℝ) I) (symEuclideanTensorPower n d (toE x) -
          gaussianSymTensorMean n d) = _
        simp [map_sub]
      rw [hsub, symEuclideanTensorPower_apply]
      change v I * (Real.sqrt (Nat.multinomial Finset.univ I.1 : ℝ) *
        ∏ r : Fin n, (x r) ^ I.1 r - (gaussianSymTensorMean n d).ofLp I) = _
      ring
    rw [hsplit, hmean_zero, sub_zero] at hx
    exact hx
  -- Identify as a multivariate polynomial and extract every coefficient.
  let P : MvPolynomial (Fin n) ℝ := ∑ I : SymMultiIndex n d,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm I.1)
      (v I * Real.sqrt (Nat.multinomial Finset.univ I.1 : ℝ))
  have hP_eval (x : Fin n → ℝ) : MvPolynomial.eval x P = MvPolynomial.eval x 0 := by
    rw [map_zero, map_sum]
    have hterm (I : SymMultiIndex n d) :
        MvPolynomial.eval x (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm I.1)
          (v I * Real.sqrt (Nat.multinomial Finset.univ I.1 : ℝ))) =
          (v I * Real.sqrt (Nat.multinomial Finset.univ I.1 : ℝ)) *
            ∏ r : Fin n, (x r) ^ I.1 r := by
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      rfl
    simp_rw [hterm]
    exact hpoly_zero x
  have hP_zero : P = 0 := MvPolynomial.funext hP_eval
  funext I
  have hcoeff : P.coeff (Finsupp.equivFunOnFinite.symm I.1) = 0 := by
    rw [hP_zero]; simp
  rw [MvPolynomial.coeff_sum] at hcoeff
  simp_rw [MvPolynomial.coeff_monomial] at hcoeff
  rw [Finset.sum_eq_single I (fun J _ hJI ↦ by simp [hJI])
      (fun hI ↦ absurd (Finset.mem_univ I) hI)] at hcoeff
  simp only [↓reduceIte] at hcoeff
  have hsqrt_pos : 0 < Real.sqrt (Nat.multinomial Finset.univ I.1 : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.multinomial_pos _ _))
  exact (mul_eq_zero.mp hcoeff).resolve_right hsqrt_pos.ne'

/-- Predicate bundling `C^2` regularity and polynomial growth of `f, Df, D²f` for scalar maps. -/
private def PolyGrowth2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ x : E,
    ‖f x‖ ≤ C * (1 + ‖x‖) ^ m ∧
    ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖) ^ m ∧
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C * (1 + ‖x‖) ^ m

private lemma polyGrowth2_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ) :
    PolyGrowth2 (fun _ : E ↦ c) := by
  refine ⟨contDiff_const, ‖c‖, 0, norm_nonneg c, fun x ↦ ?_⟩
  have hf1 : fderiv ℝ (fun _ : E ↦ c) = fun _ ↦ 0 := funext fun _ ↦ fderiv_const_apply c
  simp [hf1]

private lemma polyGrowth2_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) : PolyGrowth2 (fun x : E ↦ L x) := by
  refine ⟨L.contDiff, ‖L‖, 1, norm_nonneg L, fun x ↦ ?_⟩
  have hf1 : fderiv ℝ (fun y : E ↦ L y) = fun _ ↦ L := funext fun _ ↦ L.fderiv
  have hf2 : fderiv ℝ (fderiv ℝ (fun y : E ↦ L y)) x = 0 := by
    rw [hf1]; exact fderiv_const_apply L
  rw [hf2, L.fderiv, pow_one]
  refine ⟨(L.le_opNorm x).trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg L)),
    le_mul_of_one_le_right (norm_nonneg L) (by linarith [norm_nonneg x]),
    by rw [norm_zero]; positivity⟩

private lemma polyGrowth2_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : PolyGrowth2 f) (hg : PolyGrowth2 g) :
    PolyGrowth2 (fun x : E ↦ f x * g x) := by
  rcases hf with ⟨hf2, Cf, mf, hCf, hfb⟩
  rcases hg with ⟨hg2, Cg, mg, hCg, hgb⟩
  refine ⟨hf2.mul hg2, 4 * Cf * Cg, mf + mg, by positivity, fun x ↦ ?_⟩
  have hf1 : ContDiff ℝ 1 f := hf2.of_le one_le_two
  have hg1 : ContDiff ℝ 1 g := hg2.of_le one_le_two
  have hfg_deriv (y : E) :
      fderiv ℝ (fun z ↦ f z * g z) y = f y • fderiv ℝ g y + g y • fderiv ℝ f y := by
    have h : HasFDerivAt (fun z ↦ f z * g z)
        (f y • fderiv ℝ g y + g y • fderiv ℝ f y) y :=
      ((hf1.differentiable one_ne_zero y).hasFDerivAt).mul
        ((hg1.differentiable one_ne_zero y).hasFDerivAt)
    exact h.fderiv
  have hmul_bd {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
      (hfa : a ≤ Cf * (1 + ‖x‖) ^ mf) (hgb' : b ≤ Cg * (1 + ‖x‖) ^ mg) :
      a * b ≤ Cf * Cg * (1 + ‖x‖) ^ (mf + mg) := by
    calc
      a * b ≤ (Cf * (1 + ‖x‖) ^ mf) * (Cg * (1 + ‖x‖) ^ mg) :=
          mul_le_mul hfa hgb' hb (by positivity)
      _ = Cf * Cg * (1 + ‖x‖) ^ (mf + mg) := by rw [pow_add]; ring
  have hnn : 0 ≤ Cf * Cg * (1 + ‖x‖) ^ (mf + mg) := by positivity
  have h0 : ‖f x * g x‖ ≤ 4 * Cf * Cg * (1 + ‖x‖) ^ (mf + mg) := by
    rw [norm_mul]
    have h := hmul_bd (norm_nonneg _) (norm_nonneg _) (hfb x).1 (hgb x).1
    linarith
  have h1 : ‖fderiv ℝ (fun z ↦ f z * g z) x‖ ≤
      4 * Cf * Cg * (1 + ‖x‖) ^ (mf + mg) := by
    rw [hfg_deriv x]
    have ha : ‖f x • fderiv ℝ g x‖ ≤ Cf * Cg * (1 + ‖x‖) ^ (mf + mg) := by
      rw [norm_smul]; exact hmul_bd (norm_nonneg _) (norm_nonneg _) (hfb x).1 (hgb x).2.1
    have hb : ‖g x • fderiv ℝ f x‖ ≤ Cf * Cg * (1 + ‖x‖) ^ (mf + mg) := by
      rw [norm_smul, mul_comm]
      exact hmul_bd (norm_nonneg _) (norm_nonneg _) (hfb x).2.1 (hgb x).1
    have hle := (norm_add_le _ _).trans (add_le_add ha hb)
    linarith
  have h2 : ‖fderiv ℝ (fderiv ℝ (fun z ↦ f z * g z)) x‖ ≤
      4 * Cf * Cg * (1 + ‖x‖) ^ (mf + mg) := by
    have hfeq : fderiv ℝ (fun z ↦ f z * g z) =
        fun y ↦ f y • fderiv ℝ g y + g y • fderiv ℝ f y := funext hfg_deriv
    rw [hfeq]
    have hd_f : HasFDerivAt f (fderiv ℝ f x) x := (hf1.differentiable one_ne_zero x).hasFDerivAt
    have hd_g : HasFDerivAt g (fderiv ℝ g x) x := (hg1.differentiable one_ne_zero x).hasFDerivAt
    have hd_df : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
      ((hf2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
    have hd_dg : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) x :=
      ((hg2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
    have hsum : HasFDerivAt (fun y ↦ f y • fderiv ℝ g y + g y • fderiv ℝ f y)
        ((f x • fderiv ℝ (fderiv ℝ g) x + (fderiv ℝ f x).smulRight (fderiv ℝ g x)) +
          (g x • fderiv ℝ (fderiv ℝ f) x + (fderiv ℝ g x).smulRight (fderiv ℝ f x))) x :=
      (hd_f.smul hd_dg).add (hd_g.smul hd_df)
    rw [hsum.fderiv]
    have hsmulRight (a b : E →L[ℝ] ℝ) : ‖a.smulRight b‖ ≤ ‖a‖ * ‖b‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
        simp only [ContinuousLinearMap.smulRight_apply, norm_smul]
        calc
          ‖a v‖ * ‖b‖ ≤ (‖a‖ * ‖v‖) * ‖b‖ :=
              mul_le_mul_of_nonneg_right (a.le_opNorm v) (norm_nonneg _)
          _ = ‖a‖ * ‖b‖ * ‖v‖ := by ring
    have ha1 : ‖f x • fderiv ℝ (fderiv ℝ g) x‖ ≤
        Cf * Cg * (1 + ‖x‖) ^ (mf + mg) := by
      rw [norm_smul]; exact hmul_bd (norm_nonneg _) (norm_nonneg _) (hfb x).1 (hgb x).2.2
    have ha2 : ‖(fderiv ℝ f x).smulRight (fderiv ℝ g x)‖ ≤
        Cf * Cg * (1 + ‖x‖) ^ (mf + mg) :=
      (hsmulRight _ _).trans (hmul_bd (norm_nonneg _) (norm_nonneg _) (hfb x).2.1 (hgb x).2.1)
    have ha3 : ‖g x • fderiv ℝ (fderiv ℝ f) x‖ ≤
        Cf * Cg * (1 + ‖x‖) ^ (mf + mg) := by
      rw [norm_smul, mul_comm]
      exact hmul_bd (norm_nonneg _) (norm_nonneg _) (hfb x).2.2 (hgb x).1
    have ha4 : ‖(fderiv ℝ g x).smulRight (fderiv ℝ f x)‖ ≤
        Cf * Cg * (1 + ‖x‖) ^ (mf + mg) := by
      refine (hsmulRight _ _).trans ?_
      rw [mul_comm]
      exact hmul_bd (norm_nonneg _) (norm_nonneg _) (hfb x).2.1 (hgb x).2.1
    have htot := (norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ha1 ha2))
        ((norm_add_le _ _).trans (add_le_add ha3 ha4)))
    linarith
  exact ⟨h0, h1, h2⟩

private lemma polyGrowth2_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : PolyGrowth2 f) (k : ℕ) : PolyGrowth2 (fun x : E ↦ (f x) ^ k) := by
  induction k with
  | zero => simpa using polyGrowth2_const (E := E) 1
  | succ k ih =>
    simpa [pow_succ] using polyGrowth2_mul ih hf

private lemma polyGrowth2_sub_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : PolyGrowth2 f) (c : ℝ) : PolyGrowth2 (fun x : E ↦ f x - c) := by
  rcases hf with ⟨hf2, C, m, hC, hfb⟩
  refine ⟨hf2.sub contDiff_const, C + ‖c‖, m, by positivity, fun x ↦ ?_⟩
  have h1x : 1 ≤ (1 + ‖x‖) ^ m := one_le_pow₀ (by linarith [norm_nonneg x])
  have hd1 : fderiv ℝ (fun y : E ↦ f y - c) = fderiv ℝ f := funext fun y ↦ by
    have h : HasFDerivAt (fun y : E ↦ f y - c) (fderiv ℝ f y) y := by
      simpa using ((hf2.of_le one_le_two).differentiable one_ne_zero y).hasFDerivAt.sub_const c
    exact h.fderiv
  rw [hd1]
  refine ⟨?_, ?_, ?_⟩
  · have hle := norm_sub_le (f x) c
    have hc : ‖c‖ ≤ ‖c‖ * (1 + ‖x‖) ^ m := le_mul_of_one_le_right (norm_nonneg c) h1x
    linarith [(hfb x).1]
  · nlinarith [(hfb x).2.1, norm_nonneg c, h1x]
  · nlinarith [(hfb x).2.2, norm_nonneg c, h1x]

/-- `C^2` regularity and polynomial growth of `F w = w^{\otimes d} - \mathbb{E}[w^{\otimes d}]`
and its first two derivatives. -/
private lemma contDiff_and_polyGrowth_centeredSymTensor (n d : ℕ) :
    ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin n) ↦
        symEuclideanTensorPower n d w - gaussianSymTensorMean n d) ∧
      ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ w : EuclideanSpace ℝ (Fin n),
        ‖symEuclideanTensorPower n d w - gaussianSymTensorMean n d‖ ≤
          C * (1 + ‖w‖) ^ m ∧
        ‖fderiv ℝ (fun u ↦ symEuclideanTensorPower n d u - gaussianSymTensorMean n d) w‖ ≤
          C * (1 + ‖w‖) ^ m ∧
        ‖fderiv ℝ (fderiv ℝ (fun u ↦ symEuclideanTensorPower n d u -
            gaussianSymTensorMean n d)) w‖ ≤ C * (1 + ‖w‖) ^ m := by
  let E := EuclideanSpace ℝ (Fin n)
  let V := SymEuclideanTensor n d
  set F : E → V := fun w ↦ symEuclideanTensorPower n d w - gaussianSymTensorMean n d
  have hcoord (I : SymMultiIndex n d) : PolyGrowth2 (fun w : E ↦ (F w).ofLp I) := by
    have heq : (fun w : E ↦ (F w).ofLp I) =
        fun w : E ↦ Real.sqrt (Nat.multinomial Finset.univ I.1 : ℝ) *
          (∏ r : Fin n, (w.ofLp r) ^ I.1 r) - (gaussianSymTensorMean n d).ofLp I := by
      funext w
      change (EuclideanSpace.proj (𝕜 := ℝ) I) (symEuclideanTensorPower n d w -
        gaussianSymTensorMean n d) = _
      rw [map_sub, EuclideanSpace.coe_proj]
      dsimp only
      rw [symEuclideanTensorPower_apply]
    rw [heq]
    refine polyGrowth2_sub_const (polyGrowth2_mul (polyGrowth2_const _) ?_) _
    have hprod_eq : (fun w : E ↦ ∏ r : Fin n, (w.ofLp r) ^ I.1 r) =
        ∏ r : Fin n, fun w : E ↦ (w.ofLp r) ^ I.1 r :=
      funext fun w ↦
        (Finset.prod_apply w Finset.univ (fun (r : Fin n) (u : E) ↦ (u.ofLp r) ^ I.1 r)).symm
    rw [hprod_eq]
    refine Finset.prod_induction (f := fun r : Fin n ↦ fun w : E ↦ (w.ofLp r) ^ I.1 r)
      (p := fun g : E → ℝ ↦ PolyGrowth2 g)
      (fun _ _ ha hb ↦ polyGrowth2_mul ha hb) (polyGrowth2_const 1) fun r _ ↦ ?_
    exact polyGrowth2_pow (polyGrowth2_clm (EuclideanSpace.proj (𝕜 := ℝ) r)) (I.1 r)
  choose hc2 hC hm hC0 hbd using fun I : SymMultiIndex n d ↦ hcoord I
  let M : ℕ := Finset.univ.sup hm
  let Ctot : ℝ := ∑ I : SymMultiIndex n d, hC I
  let L : SymMultiIndex n d → (ℝ →L[ℝ] V) := fun I ↦
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single I (1 : ℝ))
  have hL_norm (I : SymMultiIndex n d) : ‖L I‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ by
      simp only [L, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, norm_smul, one_mul]
      have hsingle : ‖EuclideanSpace.single I (1 : ℝ)‖ = 1 := by
        have h := PiLp.norm_single (p := 2) (β := fun _ : SymMultiIndex n d ↦ ℝ) I (1 : ℝ)
        rw [norm_one] at h; exact h
      rw [hsingle, mul_one]
  have hF_eq : F = fun w : E ↦ ∑ I : SymMultiIndex n d, L I ((F w).ofLp I) :=
    funext fun w ↦ by
    ext I
    change (F w).ofLp I =
      (EuclideanSpace.proj (𝕜 := ℝ) I) (∑ J : SymMultiIndex n d, L J ((F w).ofLp J))
    rw [map_sum]
    simp only [EuclideanSpace.coe_proj, L, ContinuousLinearMap.smulRight_apply, one_apply_eq_self]
    rw [Finset.sum_eq_single I (fun J _ hJI ↦ by
      change ((F w).ofLp J • (PiLp.single 2 J (1 : ℝ) : V)).ofLp I = 0
      simp [hJI.symm]) (fun hI ↦ absurd (Finset.mem_univ I) hI)]
    change (F w).ofLp I = ((F w).ofLp I • (PiLp.single 2 I (1 : ℝ) : V)).ofLp I
    simp
  have hF_c2 : ContDiff ℝ 2 F := by
    rw [hF_eq]
    exact ContDiff.sum fun I _ ↦ (L I).contDiff.comp (hc2 I)
  refine ⟨hF_c2, Ctot, M, Finset.sum_nonneg fun I _ ↦ hC0 I, fun w ↦ ?_⟩
  have hpow_le (I : SymMultiIndex n d) : (1 + ‖w‖) ^ hm I ≤ (1 + ‖w‖) ^ M :=
    pow_le_pow_right₀ (by linarith [norm_nonneg w]) (Finset.le_sup (Finset.mem_univ I))
  have h0 : ‖F w‖ ≤ Ctot * (1 + ‖w‖) ^ M := by
    rw [hF_eq, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ ↦ ?_)
    calc
      ‖L I ((F w).ofLp I)‖ ≤ ‖L I‖ * ‖(F w).ofLp I‖ := (L I).le_opNorm _
      _ ≤ 1 * (hC I * (1 + ‖w‖) ^ hm I) :=
          mul_le_mul (hL_norm I) (hbd I w).1 (norm_nonneg _) zero_le_one
      _ ≤ hC I * (1 + ‖w‖) ^ M := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left (hpow_le I) (hC0 I)
  have hf1_eq (u : E) : fderiv ℝ F u =
      ∑ I : SymMultiIndex n d, (L I).comp (fderiv ℝ (fun z ↦ (F z).ofLp I) u) := by
    have hd : HasFDerivAt (fun w : E ↦ ∑ I : SymMultiIndex n d, L I ((F w).ofLp I))
        (∑ I : SymMultiIndex n d, (L I).comp (fderiv ℝ (fun z ↦ (F z).ofLp I) u)) u :=
      HasFDerivAt.fun_sum fun I _ ↦ (L I).hasFDerivAt.comp u
        (((hc2 I).of_le one_le_two).differentiable one_ne_zero u).hasFDerivAt
    rw [← hF_eq] at hd
    exact hd.fderiv
  have h1 : ‖fderiv ℝ F w‖ ≤ Ctot * (1 + ‖w‖) ^ M := by
    rw [hf1_eq w, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ ↦ ?_)
    calc
      ‖(L I).comp (fderiv ℝ (fun z ↦ (F z).ofLp I) w)‖
        ≤ ‖L I‖ * ‖fderiv ℝ (fun z ↦ (F z).ofLp I) w‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (hC I * (1 + ‖w‖) ^ hm I) :=
          mul_le_mul (hL_norm I) (hbd I w).2.1 (norm_nonneg _) zero_le_one
      _ ≤ hC I * (1 + ‖w‖) ^ M := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left (hpow_le I) (hC0 I)
  have h2 : ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ Ctot * (1 + ‖w‖) ^ M := by
    let compI (I : SymMultiIndex n d) : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] V) :=
      ContinuousLinearMap.compL ℝ E ℝ V (L I)
    have hcompI_norm (I : SymMultiIndex n d) : ‖compI I‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ by
        simpa [compI] using (ContinuousLinearMap.opNorm_comp_le (L I) T).trans
          (mul_le_of_le_one_left (norm_nonneg T) (hL_norm I))
    have hd2 : HasFDerivAt (fderiv ℝ F)
        (∑ I : SymMultiIndex n d, (compI I).comp
          (fderiv ℝ (fderiv ℝ (fun z ↦ (F z).ofLp I)) w)) w := by
      have hfun : fderiv ℝ F = fun u ↦ ∑ I : SymMultiIndex n d,
          compI I (fderiv ℝ (fun z ↦ (F z).ofLp I) u) := funext hf1_eq
      rw [hfun]
      exact HasFDerivAt.fun_sum fun I _ ↦ (compI I).hasFDerivAt.comp w
        (((hc2 I).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero w).hasFDerivAt
    rw [hd2.fderiv, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ ↦ ?_)
    calc
      ‖(compI I).comp (fderiv ℝ (fderiv ℝ (fun z ↦ (F z).ofLp I)) w)‖
        ≤ ‖compI I‖ * ‖fderiv ℝ (fderiv ℝ (fun z ↦ (F z).ofLp I)) w‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (hC I * (1 + ‖w‖) ^ hm I) :=
          mul_le_mul (hcompI_norm I) (hbd I w).2.2 (norm_nonneg _) zero_le_one
      _ ≤ hC I * (1 + ‖w‖) ^ M := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left (hpow_le I) (hC0 I)
  exact ⟨h0, h1, h2⟩

/-- Explicit Gram matrix of partial derivatives of the symmetric tensor power map for `d ≥ 2`:
`⟪∂_r(v^{\otimes d}), ∂_s(v^{\otimes d})⟫ = d ‖v‖^{2(d-1)} δ_{rs} + d(d-1) ‖v‖^{2(d-2)} v_r v_s`.
-/
private lemma inner_fderiv_symEuclideanTensorPower {n d : ℕ} (hd : 2 ≤ d)
    (v : EuclideanSpace ℝ (Fin n)) (r s : Fin n) :
    ⟪fderiv ℝ (symEuclideanTensorPower n d) v (EuclideanSpace.single r 1),
      fderiv ℝ (symEuclideanTensorPower n d) v (EuclideanSpace.single s 1)⟫ =
      (d : ℝ) * ‖v‖ ^ (2 * (d - 1)) * (if r = s then 1 else 0) +
      (d : ℝ) * ((d - 1 : ℕ) : ℝ) * ‖v‖ ^ (2 * (d - 2)) * (v.ofLp r * v.ofLp s) := by
  let E := EuclideanSpace ℝ (Fin n)
  let P := symEuclideanTensorPower n d
  let er : E := EuclideanSpace.single r 1
  let es : E := EuclideanSpace.single s 1
  have hP_diff : Differentiable ℝ P := by
    have hc2 := (contDiff_and_polyGrowth_centeredSymTensor n d).1
    have hP2 : ContDiff ℝ 2 P := by
      simpa [P] using hc2.add (contDiff_const (c := gaussianSymTensorMean n d))
    exact (hP2.of_le one_le_two).differentiable one_ne_zero
  have hinner_single_left (k : Fin n) (x : E) :
      ⟪EuclideanSpace.single k (1 : ℝ), x⟫ = x.ofLp k := by
    simp [EuclideanSpace.inner_single_left]
  have hinner_single (x : E) (k : Fin n) :
      ⟪x, EuclideanSpace.single k (1 : ℝ)⟫ = x.ofLp k := by
    rw [real_inner_comm]
    exact hinner_single_left k x
  have hinner_er_es : ⟪er, es⟫ = if r = s then 1 else 0 := by
    rw [hinner_single_left]
    change (PiLp.single 2 s (1 : ℝ) : E).ofLp r = _
    by_cases hrs : r = s
    · subst hrs; simp
    · simp [hrs]
  -- Step 1: Differentiate `t ↦ ⟪P (v + t • er), P (v + u • es)⟫` at `t = 0`.
  have hstep1 (u : ℝ) :
      ⟪fderiv ℝ P v er, P (v + u • es)⟫ =
        (d : ℝ) * (‖v‖ ^ 2 + u * v.ofLp s) ^ (d - 1) *
          (v.ofLp r + u * (if r = s then 1 else 0)) := by
    have hlhs : HasDerivAt (fun t : ℝ ↦ ⟪P (v + t • er), P (v + u • es)⟫)
        ⟪fderiv ℝ P v er, P (v + u • es)⟫ 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ v + t • er) er 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const er).const_add v
      have hP_at : HasFDerivAt P (fderiv ℝ P v) (v + (0 : ℝ) • er) := by
        simpa using (hP_diff v).hasFDerivAt
      have hPl : HasDerivAt (fun t : ℝ ↦ P (v + t • er)) (fderiv ℝ P v er) 0 :=
        hP_at.comp_hasDerivAt 0 hline
      have hcomp := (innerSL ℝ (P (v + u • es))).hasFDerivAt.comp_hasDerivAt 0 hPl
      have heq : (fun t : ℝ ↦ ⟪P (v + t • er), P (v + u • es)⟫) =
          (innerSL ℝ (P (v + u • es))) ∘ fun t : ℝ ↦ P (v + t • er) :=
        funext fun t ↦ by
        simp only [Function.comp_apply, innerSL_apply_apply, real_inner_comm]
      rw [heq]
      exact hcomp.congr_deriv (by rw [innerSL_apply_apply, real_inner_comm])
    have hrhs_eq (t : ℝ) : ⟪P (v + t • er), P (v + u • es)⟫ =
        ((‖v‖ ^ 2 + u * v.ofLp s) + t * (v.ofLp r + u * (if r = s then 1 else 0))) ^ d := by
      rw [inner_symEuclideanTensorPower]
      congr 1
      rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hinner_single,
        hinner_single_left, hinner_er_es]
      simp only [conj_trivial]
      ring
    have hrhs : HasDerivAt (fun t : ℝ ↦ ⟪P (v + t • er), P (v + u • es)⟫)
        ((d : ℝ) * (‖v‖ ^ 2 + u * v.ofLp s) ^ (d - 1) *
          (v.ofLp r + u * (if r = s then 1 else 0))) 0 := by
      simp_rw [hrhs_eq]
      have hlin : HasDerivAt (fun t : ℝ ↦
          (‖v‖ ^ 2 + u * v.ofLp s) + t * (v.ofLp r + u * (if r = s then 1 else 0)))
          (v.ofLp r + u * (if r = s then 1 else 0)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
          (v.ofLp r + u * (if r = s then 1 else 0))).const_add (‖v‖ ^ 2 + u * v.ofLp s)
      simpa using hlin.fun_pow d
    exact hlhs.unique hrhs
  -- Step 2: Differentiate `u ↦ ⟪fderiv ℝ P v er, P (v + u • es)⟫` at `u = 0`.
  have hlhs2 : HasDerivAt (fun u : ℝ ↦ ⟪fderiv ℝ P v er, P (v + u • es)⟫)
      ⟪fderiv ℝ P v er, fderiv ℝ P v es⟫ 0 := by
    have hline : HasDerivAt (fun u : ℝ ↦ v + u • es) es 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const es).const_add v
    have hP_at : HasFDerivAt P (fderiv ℝ P v) (v + (0 : ℝ) • es) := by
      simpa using (hP_diff v).hasFDerivAt
    have hPl : HasDerivAt (fun u : ℝ ↦ P (v + u • es)) (fderiv ℝ P v es) 0 :=
      hP_at.comp_hasDerivAt 0 hline
    have hcomp := (innerSL ℝ (fderiv ℝ P v er)).hasFDerivAt.comp_hasDerivAt 0 hPl
    have heq : (fun u : ℝ ↦ ⟪fderiv ℝ P v er, P (v + u • es)⟫) =
        (innerSL ℝ (fderiv ℝ P v er)) ∘ fun u : ℝ ↦ P (v + u • es) :=
      funext fun u ↦ by simp only [Function.comp_apply, innerSL_apply_apply]
    rw [heq]
    exact hcomp.congr_deriv (innerSL_apply_apply ℝ _ _)
  have hrhs2 : HasDerivAt (fun u : ℝ ↦ ⟪fderiv ℝ P v er, P (v + u • es)⟫)
      ((d : ℝ) * ‖v‖ ^ (2 * (d - 1)) * (if r = s then 1 else 0) +
        (d : ℝ) * ((d - 1 : ℕ) : ℝ) * ‖v‖ ^ (2 * (d - 2)) * (v.ofLp r * v.ofLp s)) 0 := by
    simp_rw [hstep1]
    have ha : HasDerivAt (fun u : ℝ ↦ (‖v‖ ^ 2 + u * v.ofLp s) ^ (d - 1))
        (((d - 1 : ℕ) : ℝ) * (‖v‖ ^ 2) ^ (d - 2) * v.ofLp s) 0 := by
      have hlin : HasDerivAt (fun u : ℝ ↦ ‖v‖ ^ 2 + u * v.ofLp s) (v.ofLp s) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v.ofLp s)).const_add (‖v‖ ^ 2)
      have hp := hlin.fun_pow (d - 1)
      have hsub : d - 1 - 1 = d - 2 := by omega
      rw [hsub] at hp
      simpa using hp
    have hb : HasDerivAt (fun u : ℝ ↦ v.ofLp r + u * (if r = s then 1 else 0))
        (if r = s then 1 else 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
        (if r = s then (1 : ℝ) else 0)).const_add (v.ofLp r)
    have hmul := (ha.const_mul (d : ℝ)).mul hb
    refine hmul.congr_deriv ?_
    simp only [zero_mul, add_zero, ← pow_mul]
    ring
  exact hlhs2.unique hrhs2

section FrobeniusBounds

open scoped Matrix.Norms.Frobenius

private lemma frobenius_sq_eq_sum {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    ‖A‖ ^ 2 = ∑ i : ι, ∑ j : ι, (A i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  simp only [Nat.cast_ofNat, one_div,
    inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), Real.rpow_one]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- Pointwise Hilbert--Schmidt norm bound on the Mehler kernel for `F w = w^{\otimes d} - m_{n,d}`:
for `n ≥ 2` and `d ≥ 2`,
`‖mehlerKernel F w v‖_{HS}^2 ≤ n * d^4 * ‖v‖^{2(d-1)} * ‖w‖^{2(d-1)}`. -/
private lemma frobenius_sq_mehlerKernel_symTensor_le {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    (w v : EuclideanSpace ℝ (Fin n)) :
    ‖PaperLib.Probability.mehlerKernel
        (fun u ↦ symEuclideanTensorPower n d u - gaussianSymTensorMean n d) w v‖ ^ 2 ≤
      (n : ℝ) * (d : ℝ) ^ 4 * (‖v‖ ^ (2 * (d - 1)) * ‖w‖ ^ (2 * (d - 1))) := by
  set F : EuclideanSpace ℝ (Fin n) → SymEuclideanTensor n d :=
    fun u ↦ symEuclideanTensorPower n d u - gaussianSymTensorMean n d
  set P := symEuclideanTensorPower n d
  have hF_fderiv (u : EuclideanSpace ℝ (Fin n)) : fderiv ℝ F u = fderiv ℝ P u := by
    have hc2 := (contDiff_and_polyGrowth_centeredSymTensor n d).1
    have hP_diff : DifferentiableAt ℝ P u := by
      have hP2 : ContDiff ℝ 2 P := by
        simpa [P] using hc2.add (contDiff_const (c := gaussianSymTensorMean n d))
      exact (hP2.of_le one_le_two).differentiable one_ne_zero u
    exact (hP_diff.hasFDerivAt.sub_const (gaussianSymTensorMean n d)).fderiv
  -- Gram-matrix factorization: `‖mehlerKernel F w v‖_HS^2 = ∑ r, ∑ s, G(v)_rs * G(w)_rs`.
  let G (u : EuclideanSpace ℝ (Fin n)) (r s : Fin n) : ℝ :=
    ⟪fderiv ℝ P u (EuclideanSpace.single r 1), fderiv ℝ P u (EuclideanSpace.single s 1)⟫
  have hgram : ‖PaperLib.Probability.mehlerKernel F w v‖ ^ 2 =
      ∑ r : Fin n, ∑ s : Fin n, G v r s * G w r s := by
    rw [frobenius_sq_eq_sum]
    have hterm (I J : SymMultiIndex n d) :
        (PaperLib.Probability.mehlerKernel F w v I J) ^ 2 =
          ∑ r : Fin n, ∑ s : Fin n,
            ((fderiv ℝ P v (EuclideanSpace.single r 1)).ofLp I *
              (fderiv ℝ P v (EuclideanSpace.single s 1)).ofLp I) *
            ((fderiv ℝ P w (EuclideanSpace.single r 1)).ofLp J *
              (fderiv ℝ P w (EuclideanSpace.single s 1)).ofLp J) := by
      simp only [PaperLib.Probability.mehlerKernel_apply, hF_fderiv, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    simp_rw [hterm]
    -- Swap `(I, J)` sums inside `(r, s)` sums.
    trans ∑ I : SymMultiIndex n d, ∑ r : Fin n, ∑ s : Fin n, ∑ J : SymMultiIndex n d,
        ((fderiv ℝ P v (EuclideanSpace.single r 1)).ofLp I *
          (fderiv ℝ P v (EuclideanSpace.single s 1)).ofLp I) *
        ((fderiv ℝ P w (EuclideanSpace.single r 1)).ofLp J *
          (fderiv ℝ P w (EuclideanSpace.single s 1)).ofLp J)
    · refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    congr 1 <;>
    · dsimp only [G]
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun I _ ↦ by simp [RCLike.inner_apply, mul_comm]
  rw [hgram]
  -- Evaluate `∑ r, ∑ s, G v r s * G w r s` via `inner_fderiv_symEuclideanTensorPower`.
  set Av : ℝ := (d : ℝ) * ‖v‖ ^ (2 * (d - 1))
  set Bv : ℝ := (d : ℝ) * ((d - 1 : ℕ) : ℝ) * ‖v‖ ^ (2 * (d - 2))
  set Aw : ℝ := (d : ℝ) * ‖w‖ ^ (2 * (d - 1))
  set Bw : ℝ := (d : ℝ) * ((d - 1 : ℕ) : ℝ) * ‖w‖ ^ (2 * (d - 2))
  have hGv (r s : Fin n) : G v r s = Av * (if r = s then 1 else 0) + Bv * (v.ofLp r * v.ofLp s) :=
    inner_fderiv_symEuclideanTensorPower hd v r s
  have hGw (r s : Fin n) : G w r s = Aw * (if r = s then 1 else 0) + Bw * (w.ofLp r * w.ofLp s) :=
    inner_fderiv_symEuclideanTensorPower hd w r s
  have hnorm_sq (u : EuclideanSpace ℝ (Fin n)) : ∑ r : Fin n, (u.ofLp r) ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hinner_vw : ∑ r : Fin n, v.ofLp r * w.ofLp r = ⟪v, w⟫ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [RCLike.inner_apply, mul_comm]
  have hexpand : ∑ r : Fin n, ∑ s : Fin n, G v r s * G w r s =
      (n : ℝ) * Av * Aw + Av * Bw * ‖w‖ ^ 2 +
        Bv * Aw * ‖v‖ ^ 2 + Bv * Bw * ⟪v, w⟫ ^ 2 := by
    simp_rw [hGv, hGw, add_mul, mul_add, Finset.sum_add_distrib]
    have hs1 : ∑ r : Fin n, ∑ s : Fin n,
        Av * (if r = s then (1 : ℝ) else 0) * (Aw * (if r = s then 1 else 0)) =
        (n : ℝ) * Av * Aw := by
      have hinner (r : Fin n) : ∑ s : Fin n,
          Av * (if r = s then (1 : ℝ) else 0) * (Aw * (if r = s then 1 else 0)) = Av * Aw := by
        rw [Finset.sum_eq_single r (fun s _ hsr ↦ by simp [hsr.symm])
          (fun hr ↦ absurd (Finset.mem_univ r) hr)]
        simp
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hs2 : ∑ r : Fin n, ∑ s : Fin n,
        Av * (if r = s then (1 : ℝ) else 0) * (Bw * (w.ofLp r * w.ofLp s)) =
        Av * Bw * ‖w‖ ^ 2 := by
      have hinner (r : Fin n) : ∑ s : Fin n,
          Av * (if r = s then (1 : ℝ) else 0) * (Bw * (w.ofLp r * w.ofLp s)) =
          Av * Bw * (w.ofLp r) ^ 2 := by
        rw [Finset.sum_eq_single r (fun s _ hsr ↦ by simp [hsr.symm])
          (fun hr ↦ absurd (Finset.mem_univ r) hr)]
        simp; ring
      simp_rw [hinner, ← Finset.mul_sum, hnorm_sq]
    have hs3 : ∑ r : Fin n, ∑ s : Fin n,
        Bv * (v.ofLp r * v.ofLp s) * (Aw * (if r = s then (1 : ℝ) else 0)) =
        Bv * Aw * ‖v‖ ^ 2 := by
      have hinner (r : Fin n) : ∑ s : Fin n,
          Bv * (v.ofLp r * v.ofLp s) * (Aw * (if r = s then (1 : ℝ) else 0)) =
          Bv * Aw * (v.ofLp r) ^ 2 := by
        rw [Finset.sum_eq_single r (fun s _ hsr ↦ by simp [hsr.symm])
          (fun hr ↦ absurd (Finset.mem_univ r) hr)]
        simp; ring
      simp_rw [hinner, ← Finset.mul_sum, hnorm_sq]
    have hs4 : ∑ r : Fin n, ∑ s : Fin n,
        Bv * (v.ofLp r * v.ofLp s) * (Bw * (w.ofLp r * w.ofLp s)) =
        Bv * Bw * ⟪v, w⟫ ^ 2 := by
      have hrew (r s : Fin n) : Bv * (v.ofLp r * v.ofLp s) * (Bw * (w.ofLp r * w.ofLp s)) =
          Bv * Bw * ((v.ofLp r * w.ofLp r) * (v.ofLp s * w.ofLp s)) := by ring
      simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_mul, hinner_vw, sq]
    rw [hs1, hs2, hs3, hs4]
    ring
  rw [hexpand]
  have hcs : ⟪v, w⟫ ^ 2 ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
    have h := abs_real_inner_le_norm v w
    have hsq := sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr h
    simpa [sq_abs, mul_pow] using hsq
  have hBv_norm : Bv * ‖v‖ ^ 2 = ((d - 1 : ℕ) : ℝ) * Av := by
    simp only [Bv, Av]
    have hexp : 2 * (d - 2) + 2 = 2 * (d - 1) := by omega
    calc
      (d : ℝ) * ((d - 1 : ℕ) : ℝ) * ‖v‖ ^ (2 * (d - 2)) * ‖v‖ ^ 2
        = ((d - 1 : ℕ) : ℝ) * ((d : ℝ) * (‖v‖ ^ (2 * (d - 2)) * ‖v‖ ^ 2)) := by ring
      _ = ((d - 1 : ℕ) : ℝ) * ((d : ℝ) * ‖v‖ ^ (2 * (d - 1))) := by rw [← pow_add, hexp]
  have hBw_norm : Bw * ‖w‖ ^ 2 = ((d - 1 : ℕ) : ℝ) * Aw := by
    simp only [Bw, Aw]
    have hexp : 2 * (d - 2) + 2 = 2 * (d - 1) := by omega
    calc
      (d : ℝ) * ((d - 1 : ℕ) : ℝ) * ‖w‖ ^ (2 * (d - 2)) * ‖w‖ ^ 2
        = ((d - 1 : ℕ) : ℝ) * ((d : ℝ) * (‖w‖ ^ (2 * (d - 2)) * ‖w‖ ^ 2)) := by ring
      _ = ((d - 1 : ℕ) : ℝ) * ((d : ℝ) * ‖w‖ ^ (2 * (d - 1))) := by rw [← pow_add, hexp]
  have hcoef : (n : ℝ) + 2 * ((d - 1 : ℕ) : ℝ) + ((d - 1 : ℕ) : ℝ) ^ 2 ≤
      (n : ℝ) * (d : ℝ) ^ 2 := by
    have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hd1]
    nlinarith
  calc
    (n : ℝ) * Av * Aw + Av * Bw * ‖w‖ ^ 2 + Bv * Aw * ‖v‖ ^ 2 + Bv * Bw * ⟪v, w⟫ ^ 2
      ≤ (n : ℝ) * Av * Aw + Av * (Bw * ‖w‖ ^ 2) + (Bv * ‖v‖ ^ 2) * Aw +
          (Bv * ‖v‖ ^ 2) * (Bw * ‖w‖ ^ 2) := by
          have h4 : Bv * Bw * ⟪v, w⟫ ^ 2 ≤ (Bv * ‖v‖ ^ 2) * (Bw * ‖w‖ ^ 2) := by
            have h := mul_le_mul_of_nonneg_left hcs (mul_nonneg (by positivity : 0 ≤ Bv)
              (by positivity : 0 ≤ Bw))
            linarith
          linarith
    _ = ((n : ℝ) + 2 * ((d - 1 : ℕ) : ℝ) + ((d - 1 : ℕ) : ℝ) ^ 2) * (Av * Aw) := by
          rw [hBv_norm, hBw_norm]; ring
    _ ≤ ((n : ℝ) * (d : ℝ) ^ 2) * (Av * Aw) :=
          mul_le_mul_of_nonneg_right hcoef (mul_nonneg (by positivity) (by positivity))
    _ = (n : ℝ) * (d : ℝ) ^ 4 * (‖v‖ ^ (2 * (d - 1)) * ‖w‖ ^ (2 * (d - 1))) := by
          simp only [Av, Aw]; ring

/-- Integrated Frobenius-variance bound on the Mehler Stein kernel for centered symmetric tensor
powers: for `n ≥ 2` and `d ≥ 2`,
`∫ ‖mehlerSteinKernel F w - Σ_{n,d}‖_{HS}^2 ∂γ_n ≤ (d + 1)^{12 d} * n^{2d - 1}`. -/
private lemma integral_frobenius_sq_mehlerSteinKernel_symTensor_le {n d : ℕ}
    (hn : 2 ≤ n) (hd : 2 ≤ d) :
    ∫ w : EuclideanSpace ℝ (Fin n),
        ‖PaperLib.Probability.mehlerSteinKernel
            (fun u ↦ symEuclideanTensorPower n d u - gaussianSymTensorMean n d) w -
          gaussianSymTensorCovMatrix n d‖ ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
      ((d + 1 : ℝ) ^ (12 * (d : ℝ))) * (n : ℝ) ^ (2 * (d : ℝ) - 1) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  set F : EuclideanSpace ℝ (Fin n) → SymEuclideanTensor n d :=
    fun u ↦ symEuclideanTensorPower n d u - gaussianSymTensorMean n d
  have ⟨hF2, hF_poly⟩ := contDiff_and_polyGrowth_centeredSymTensor n d
  have hF0 : ∫ w, F w ∂γ = 0 := by
    have h1 : Integrable (symEuclideanTensorPower n d) γ :=
      (memLp_symEuclideanTensorPower_stdGaussian n d (p := 1) ENNReal.one_ne_top).integrable le_rfl
    rw [integral_sub h1 (integrable_const _), integral_const, probReal_univ, one_smul,
      gaussianSymTensorMean_eq_integral, sub_self]
  have hlaw : γ.map F = centeredGaussianSymTensorLaw n d := by
    rw [centeredGaussianSymTensorLaw_def, gaussianSymTensorLaw_def,
      Measure.map_map (continuous_sub_right _).measurable (measurable_symEuclideanTensorPower n d)]
    rfl
  have hcov : TauCeti.covMatrix (γ.map F) = gaussianSymTensorCovMatrix n d := by
    rw [hlaw, covMatrix_centeredGaussianSymTensorLaw]
  have hbase := PaperLib.Probability.integral_frobenius_sq_mehlerSteinKernel_le hF2 hF0 hF_poly
  dsimp only at hbase
  rw [hcov] at hbase
  -- Pointwise bound on `‖mehlerKernel F q.1 (e^{-t} q.1 + √(1 - e^{-2t}) q.2)‖^2`.
  set m : ℕ := 2 * (d - 1)
  have hm_ge : 1 ≤ m := by omega
  have hpt (t : ℝ) (ht : 0 < t) (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
      ‖PaperLib.Probability.mehlerKernel F q.1
          (Real.exp (-t) • q.1 + Real.sqrt (1 - Real.exp (-2 * t)) • q.2)‖ ^ 2 ≤
        (n : ℝ) * (d : ℝ) ^ 4 *
          ((2 : ℝ) ^ (2 * m) * (‖q.1‖ ^ (2 * m) + ‖q.2‖ ^ (2 * m))) := by
    set vt := Real.exp (-t) • q.1 + Real.sqrt (1 - Real.exp (-2 * t)) • q.2
    have hvt_norm : ‖vt‖ ≤ ‖q.1‖ + ‖q.2‖ := by
      have h1 : ‖Real.exp (-t) • q.1‖ ≤ ‖q.1‖ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
      have h2 : ‖Real.sqrt (1 - Real.exp (-2 * t)) • q.2‖ ≤ ‖q.2‖ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        exact Real.sqrt_le_one.mpr (by linarith [Real.exp_pos (-2 * t)])
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    have hprod_le : ‖vt‖ ^ (2 * (d - 1)) * ‖q.1‖ ^ (2 * (d - 1)) ≤
        (2 : ℝ) ^ (2 * m) * (‖q.1‖ ^ (2 * m) + ‖q.2‖ ^ (2 * m)) := by
      have hamgm : ‖vt‖ ^ m * ‖q.1‖ ^ m ≤
          (‖vt‖ ^ (2 * m) + ‖q.1‖ ^ (2 * m)) / 2 := by
        have hsq : 0 ≤ (‖vt‖ ^ m - ‖q.1‖ ^ m) ^ 2 := sq_nonneg _
        have h1 : (‖vt‖ ^ m) ^ 2 = ‖vt‖ ^ (2 * m) := by rw [← pow_mul, mul_comm]
        have h2 : (‖q.1‖ ^ m) ^ 2 = ‖q.1‖ ^ (2 * m) := by rw [← pow_mul, mul_comm]
        nlinarith
      have hadd_pow : (‖q.1‖ + ‖q.2‖) ^ (2 * m) ≤
          (2 : ℝ) ^ (2 * m) * (‖q.1‖ ^ (2 * m) + ‖q.2‖ ^ (2 * m)) := by
        have hpm := pow_sum_le_card_mul_sum_pow
          (f := fun b : Bool ↦ if b then ‖q.1‖ else ‖q.2‖)
          (fun b ↦ by cases b <;> exact norm_nonneg _) (by omega : 1 ≤ 2 * m)
        simp only [Fintype.card_bool, Fintype.sum_bool, Nat.cast_ofNat] at hpm
        refine hpm.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hvt_pow : ‖vt‖ ^ (2 * m) ≤
          (2 : ℝ) ^ (2 * m) * (‖q.1‖ ^ (2 * m) + ‖q.2‖ ^ (2 * m)) :=
        (pow_le_pow_left₀ (norm_nonneg _) hvt_norm (2 * m)).trans hadd_pow
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * m) := one_le_pow₀ (by norm_num)
      have hq1_le : ‖q.1‖ ^ (2 * m) ≤
          (2 : ℝ) ^ (2 * m) * (‖q.1‖ ^ (2 * m) + ‖q.2‖ ^ (2 * m)) := by
        nlinarith [pow_nonneg (norm_nonneg q.1) (2 * m), pow_nonneg (norm_nonneg q.2) (2 * m)]
      calc
        ‖vt‖ ^ (2 * (d - 1)) * ‖q.1‖ ^ (2 * (d - 1))
          = ‖vt‖ ^ m * ‖q.1‖ ^ m := rfl
        _ ≤ (‖vt‖ ^ (2 * m) + ‖q.1‖ ^ (2 * m)) / 2 := hamgm
        _ ≤ (2 : ℝ) ^ (2 * m) * (‖q.1‖ ^ (2 * m) + ‖q.2‖ ^ (2 * m)) := by linarith
    exact (frobenius_sq_mehlerKernel_symTensor_le hn hd q.1 vt).trans
      (mul_le_mul_of_nonneg_left hprod_le (by positivity))
  -- Integrate the bound over `(q.1, q.2) ~ γ × γ` and `t ∈ (0, ∞)`.
  have hint_norm2m : Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w‖ ^ (2 * m)) γ := by
    have hm_lp : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        ((2 * m : ℕ) : ℝ≥0∞) γ :=
      IsGaussian.memLp_id γ _ (ENNReal.natCast_ne_top _)
    have h := hm_lp.integrable_norm_rpow (by positivity) (ENNReal.natCast_ne_top _)
    simpa only [id_eq, ENNReal.toReal_natCast, Real.rpow_natCast] using h
  have hint_sum_q : Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (n : ℝ) * (d : ℝ) ^ 4 *
        ((2 : ℝ) ^ (2 * m) * (‖q.1‖ ^ (2 * m) + ‖q.2‖ ^ (2 * m))))
      (γ.prod γ) :=
    ((hint_norm2m.comp_fst γ).add (hint_norm2m.comp_snd γ)).const_mul _ |>.const_mul _
  have hint_lhs_q (t : ℝ) (ht : 0 < t) : Integrable (fun q :
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖PaperLib.Probability.mehlerKernel F q.1
        (Real.exp (-t) • q.1 + Real.sqrt (1 - Real.exp (-2 * t)) • q.2)‖ ^ 2)
      (γ.prod γ) := by
    have hDF_cont : Continuous (fderiv ℝ F) :=
      (hF2.of_le one_le_two).continuous_fderiv one_ne_zero
    have hcont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖PaperLib.Probability.mehlerKernel F q.1
          (Real.exp (-t) • q.1 + Real.sqrt (1 - Real.exp (-2 * t)) • q.2)‖ ^ 2) := by
      have hsq : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ‖PaperLib.Probability.mehlerKernel F q.1
            (Real.exp (-t) • q.1 + Real.sqrt (1 - Real.exp (-2 * t)) • q.2)‖ ^ 2) =
          fun q ↦ ∑ I : SymMultiIndex n d, ∑ J : SymMultiIndex n d,
            (PaperLib.Probability.mehlerKernel F q.1
              (Real.exp (-t) • q.1 + Real.sqrt (1 - Real.exp (-2 * t)) • q.2) I J) ^ 2 :=
        funext fun q ↦ frobenius_sq_eq_sum _
      rw [hsq]
      have hent (I J : SymMultiIndex n d) :
          Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            PaperLib.Probability.mehlerKernel F q.1
              (Real.exp (-t) • q.1 + Real.sqrt (1 - Real.exp (-2 * t)) • q.2) I J) := by
        have h1 (r : Fin n) : Continuous (fun q :
            EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            (fderiv ℝ F (Real.exp (-t) • q.1 + Real.sqrt (1 - Real.exp (-2 * t)) • q.2)
              (EuclideanSpace.single r 1)).ofLp I) :=
          (EuclideanSpace.proj (𝕜 := ℝ) I).continuous.comp
            ((hDF_cont.comp (by fun_prop)).clm_apply continuous_const)
        have h2 (r : Fin n) : Continuous (fun q :
            EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            (fderiv ℝ F q.1 (EuclideanSpace.single r 1)).ofLp J) :=
          (EuclideanSpace.proj (𝕜 := ℝ) J).continuous.comp
            ((hDF_cont.comp continuous_fst).clm_apply continuous_const)
        simp_rw [PaperLib.Probability.mehlerKernel_apply]
        fun_prop
      fun_prop
    refine hint_sum_q.mono' hcont.aestronglyMeasurable (.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt t ht q
  set Mbound : ℝ := (n : ℝ) * (d : ℝ) ^ 4 * ((2 : ℝ) ^ (2 * m) *
      (2 * ((n : ℝ) ^ m * (2 * (m : ℝ)) ^ m)))
  have hinner_bd (t : ℝ) (ht : 0 < t) :
      ∫ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ‖PaperLib.Probability.mehlerKernel F q.1
          (Real.exp (-t) • q.1 + Real.sqrt (1 - Real.exp (-2 * t)) • q.2)‖ ^ 2
        ∂(γ.prod γ) ≤
        Mbound := by
    have h1 := integral_mono (hint_lhs_q t ht) hint_sum_q (hpt t ht)
    have h2 : ∫ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        (n : ℝ) * (d : ℝ) ^ 4 *
          ((2 : ℝ) ^ (2 * m) * (‖q.1‖ ^ (2 * m) + ‖q.2‖ ^ (2 * m)))
        ∂(γ.prod γ) =
        (n : ℝ) * (d : ℝ) ^ 4 * ((2 : ℝ) ^ (2 * m) *
          (2 * ∫ w : EuclideanSpace ℝ (Fin n), ‖w‖ ^ (2 * m) ∂γ)) := by
      rw [integral_const_mul, integral_const_mul,
        integral_add (hint_norm2m.comp_fst γ) (hint_norm2m.comp_snd γ),
        integral_fun_fst (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w‖ ^ (2 * m)),
        integral_fun_snd (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w‖ ^ (2 * m))]
      simp only [probReal_univ, smul_eq_mul, one_mul]
      ring
    rw [h2] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (integral_norm_pow_two_mul_stdGaussian_le hm_ge) (by norm_num))
      (by positivity)) (by positivity))
  have houter_le : ∫ t in Ioi (0 : ℝ), Real.exp (-t) *
      ∫ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ‖PaperLib.Probability.mehlerKernel F q.1
          (Real.exp (-t) • q.1 + Real.sqrt (1 - Real.exp (-2 * t)) • q.2)‖ ^ 2
        ∂(γ.prod γ) ≤
      Mbound := by
    have hdom : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * Mbound) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).mul_const Mbound
    have hlhs_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) *
        ∫ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          ‖PaperLib.Probability.mehlerKernel F q.1
            (Real.exp (-t) • q.1 + Real.sqrt (1 - Real.exp (-2 * t)) • q.2)‖ ^ 2
          ∂(γ.prod γ))
        (Ioi 0) := by
      -- Dominated by `e^{-t} * Mbound`; strong measurability follows from continuity in `(t, q)`.
      have hDF_cont : Continuous (fderiv ℝ F) :=
        (hF2.of_le one_le_two).continuous_fderiv one_ne_zero
      have hjoint_cont : Continuous (fun z : ℝ × (EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n)) ↦
          ‖PaperLib.Probability.mehlerKernel F z.2.1
            (Real.exp (-z.1) • z.2.1 +
              Real.sqrt (1 - Real.exp (-2 * z.1)) • z.2.2)‖ ^ 2) := by
        have hsq : (fun z : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
            ‖PaperLib.Probability.mehlerKernel F z.2.1
              (Real.exp (-z.1) • z.2.1 + Real.sqrt (1 - Real.exp (-2 * z.1)) • z.2.2)‖ ^ 2) =
            fun z ↦ ∑ I : SymMultiIndex n d, ∑ J : SymMultiIndex n d,
              (PaperLib.Probability.mehlerKernel F z.2.1
                (Real.exp (-z.1) • z.2.1 +
                  Real.sqrt (1 - Real.exp (-2 * z.1)) • z.2.2) I J) ^ 2 :=
          funext fun z ↦ frobenius_sq_eq_sum _
        rw [hsq]
        have hwt : Continuous (fun z : ℝ × (EuclideanSpace ℝ (Fin n) ×
            EuclideanSpace ℝ (Fin n)) ↦
            Real.exp (-z.1) • z.2.1 +
              Real.sqrt (1 - Real.exp (-2 * z.1)) • z.2.2) := by fun_prop
        have hent (I J : SymMultiIndex n d) : Continuous (fun z :
            ℝ × (EuclideanSpace ℝ (Fin n) ×
            EuclideanSpace ℝ (Fin n)) ↦
            PaperLib.Probability.mehlerKernel F z.2.1
              (Real.exp (-z.1) • z.2.1 + Real.sqrt (1 - Real.exp (-2 * z.1)) • z.2.2) I J) := by
          have h1 (r : Fin n) : Continuous (fun z : ℝ × (EuclideanSpace ℝ (Fin n) ×
              EuclideanSpace ℝ (Fin n)) ↦
              (fderiv ℝ F (Real.exp (-z.1) • z.2.1 +
                Real.sqrt (1 - Real.exp (-2 * z.1)) • z.2.2)
                (EuclideanSpace.single r 1)).ofLp I) :=
            (EuclideanSpace.proj (𝕜 := ℝ) I).continuous.comp
              ((hDF_cont.comp hwt).clm_apply continuous_const)
          have h2 (r : Fin n) : Continuous (fun z : ℝ × (EuclideanSpace ℝ (Fin n) ×
              EuclideanSpace ℝ (Fin n)) ↦
              (fderiv ℝ F z.2.1 (EuclideanSpace.single r 1)).ofLp J) :=
            (EuclideanSpace.proj (𝕜 := ℝ) J).continuous.comp
              ((hDF_cont.comp (continuous_fst.comp continuous_snd)).clm_apply continuous_const)
          simp_rw [PaperLib.Probability.mehlerKernel_apply]
          fun_prop
        fun_prop
      have hmeas_inner : StronglyMeasurable (fun t : ℝ ↦
          ∫ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
            ‖PaperLib.Probability.mehlerKernel F q.1
              (Real.exp (-t) • q.1 + Real.sqrt (1 - Real.exp (-2 * t)) • q.2)‖ ^ 2
          ∂(γ.prod γ)) :=
        hjoint_cont.stronglyMeasurable.integral_prod_right
      refine hdom.mono' ((Real.continuous_exp.comp continuous_neg).stronglyMeasurable.mul
        hmeas_inner |>.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (integral_nonneg fun _ ↦ sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hinner_bd t ht) (Real.exp_pos _).le
    calc
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) *
          ∫ q, ‖PaperLib.Probability.mehlerKernel F q.1
            (Real.exp (-t) • q.1 + Real.sqrt (1 - Real.exp (-2 * t)) • q.2)‖ ^ 2
          ∂(γ.prod γ)
        ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-t) * Mbound :=
            setIntegral_mono_on hlhs_int hdom measurableSet_Ioi fun t ht ↦
              mul_le_mul_of_nonneg_left (hinner_bd t ht) (Real.exp_pos _).le
      _ = (∫ t in Ioi (0 : ℝ), Real.exp (-t)) * Mbound := integral_mul_const _ _
      _ = Mbound := by rw [integral_exp_neg_Ioi_zero, one_mul]
  -- Bound `Mbound ≤ (d + 1)^{12 d} * n^{2d - 1}`.
  have hMbound_le : Mbound ≤
      ((d + 1 : ℝ) ^ (12 * (d : ℝ))) * (n : ℝ) ^ (2 * (d : ℝ) - 1) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hnpow : (n : ℝ) * (n : ℝ) ^ m = (n : ℝ) ^ (2 * (d : ℝ) - 1) := by
      have hexp : ((1 + m : ℕ) : ℝ) = 2 * (d : ℝ) - 1 := by
        have hnat : 1 + m = 2 * d - 1 := by omega
        rw [hnat, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [← hexp, Real.rpow_natCast, pow_add, pow_one]
    have hMrew : Mbound = ((d : ℝ) ^ 4 * (2 : ℝ) ^ (2 * m + 1) * (2 * (m : ℝ)) ^ m) *
        ((n : ℝ) * (n : ℝ) ^ m) := by
      simp only [Mbound, pow_succ]; ring
    rw [hMrew, hnpow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h2m_le : (2 * (m : ℝ)) ≤ 4 * (d : ℝ) := by
      have hm_le : (m : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast (show m ≤ 2 * d by omega)
      linarith
    have h3 : (2 : ℝ) ≤ (d + 1 : ℝ) := by linarith
    have h4 : (4 : ℝ) ≤ (d + 1 : ℝ) ^ 2 := by nlinarith
    have hp1 : (d : ℝ) ^ 4 ≤ (d + 1 : ℝ) ^ (2 * d) := by
      calc
        (d : ℝ) ^ 4 ≤ (d + 1 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
        _ ≤ (d + 1 : ℝ) ^ (2 * d) := pow_le_pow_right₀ (by linarith) (by omega)
    have hp2 : (2 : ℝ) ^ (2 * m + 1) ≤ (d + 1 : ℝ) ^ (4 * d) := by
      calc
        (2 : ℝ) ^ (2 * m + 1) ≤ (d + 1 : ℝ) ^ (2 * m + 1) :=
            pow_le_pow_left₀ (by positivity) h3 _
        _ ≤ (d + 1 : ℝ) ^ (4 * d) := pow_le_pow_right₀ (by linarith) (by omega)
    have hp3 : (2 * (m : ℝ)) ^ m ≤ (d + 1 : ℝ) ^ (6 * d) := by
      calc
        (2 * (m : ℝ)) ^ m ≤ (4 * (d : ℝ)) ^ m := pow_le_pow_left₀ (by positivity) h2m_le m
        _ = (4 : ℝ) ^ m * (d : ℝ) ^ m := mul_pow _ _ _
        _ ≤ ((d + 1 : ℝ) ^ 2) ^ m * (d + 1 : ℝ) ^ m :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) h4 m)
              (pow_le_pow_left₀ (by positivity) (by linarith) m) (by positivity) (by positivity)
        _ = (d + 1 : ℝ) ^ (3 * m) := by rw [← pow_mul, ← pow_add]; congr 1; omega
        _ ≤ (d + 1 : ℝ) ^ (6 * d) := pow_le_pow_right₀ (by linarith) (by omega)
    calc
      (d : ℝ) ^ 4 * (2 : ℝ) ^ (2 * m + 1) * (2 * (m : ℝ)) ^ m
        ≤ (d + 1 : ℝ) ^ (2 * d) * (d + 1 : ℝ) ^ (4 * d) * (d + 1 : ℝ) ^ (6 * d) :=
            mul_le_mul (mul_le_mul hp1 hp2 (by positivity) (by positivity)) hp3
              (by positivity) (by positivity)
      _ = (d + 1 : ℝ) ^ (12 * d) := by rw [← pow_add, ← pow_add]; congr 1; omega
      _ = (d + 1 : ℝ) ^ (12 * (d : ℝ)) := by
            rw [← Real.rpow_natCast]; congr 1; push_cast; ring
  exact hbase.trans (houter_le.trans hMbound_le)

end FrobeniusBounds

end WishartProofHelpers

/-! ### Main theorem: Mikulincer's Wishart symmetric tensor $W_2$ CLT -/

open scoped Matrix.Norms.L2Operator

/-- **Mikulincer's Wishart Symmetric Tensor Quadratic Wasserstein Central Limit Theorem**
(D. Mikulincer, *Int. Math. Res. Not.* **2022**, no. 18, 14139–14169, Theorems 2 and 5, combined
with M. Ledoux, I. Nourdin, and G. Peccati, *Geom. Funct. Anal.* **25** (2015), no. 1, 256–306):
there exists a universal constant $C > 0$ such that for all integers $n \ge 2$, $d \ge 1$, and
$k \ge 1$, the centered $k$-sample Gaussian Wishart symmetric tensor law $W_{n,d,k}$ and
single-sample covariance matrix $\Sigma_{n,d} = \mathrm{Cov}(\gamma_{n,d})$ on
`SymEuclideanTensor n d` satisfy
$$W_2\bigl(W_{n,d,k}, \mathcal{N}(0, \Sigma_{n,d})\bigr)^2 \le
  (d + 1)^{C d}\,\|\Sigma_{n,d}\|_{\mathrm{op}}\,\|\Sigma_{n,d}^{-1}\|_{\mathrm{op}}^2\,
  \frac{n^{2d - 1}}{k},$$
where matrix norms denote the $\ell^2$ operator norm (`Matrix.Norms.L2Operator`).
-/
theorem mikulincer_wishart_tensor_wasserstein_clt :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n d k : ℕ), 2 ≤ n → 1 ≤ d → 1 ≤ k →
        TauCeti.wassersteinEDist 2 (wishartSymTensorLaw n d k)
            (multivariateGaussian 0 (gaussianSymTensorCovMatrix n d)) ^ (2 : ℝ) ≤
          ENNReal.ofReal (((d + 1 : ℝ) ^ (C * (d : ℝ))) *
            ‖gaussianSymTensorCovMatrix n d‖ *
            ‖(gaussianSymTensorCovMatrix n d)⁻¹‖ ^ 2 *
            ((n : ℝ) ^ (2 * (d : ℝ) - 1) / (k : ℝ))) := by
  refine ⟨12, by norm_num, fun n d k hn hd hk ↦ ?_⟩
  by_cases hd1 : d = 1
  · subst hd1
    rw [wishartSymTensorLaw_one_eq_multivariateGaussian hk, TauCeti.wassersteinEDist_self,
      ENNReal.zero_rpow_of_pos two_pos]
    exact bot_le
  have hd2 : 2 ≤ d := by omega
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  set F : EuclideanSpace ℝ (Fin n) → SymEuclideanTensor n d :=
    fun u ↦ symEuclideanTensorPower n d u - gaussianSymTensorMean n d
  set S := gaussianSymTensorCovMatrix n d
  have ⟨hF2, hF_poly⟩ := contDiff_and_polyGrowth_centeredSymTensor n d
  have hF0 : ∫ w, F w ∂γ = 0 := by
    have h1 : Integrable (symEuclideanTensorPower n d) γ :=
      (memLp_symEuclideanTensorPower_stdGaussian n d (p := 1) ENNReal.one_ne_top).integrable le_rfl
    rw [integral_sub h1 (integrable_const _), integral_const, probReal_univ, one_smul,
      gaussianSymTensorMean_eq_integral, sub_self]
  have hF_meas : Measurable F := (measurable_symEuclideanTensorPower n d).sub measurable_const
  have hF1 : Integrable F γ :=
    ((memLp_symEuclideanTensorPower_stdGaussian n d (p := 1) ENNReal.one_ne_top).integrable
      le_rfl).sub (integrable_const _)
  have hlaw : γ.map F = centeredGaussianSymTensorLaw n d := by
    rw [centeredGaussianSymTensorLaw_def, gaussianSymTensorLaw_def,
      Measure.map_map (continuous_sub_right _).measurable (measurable_symEuclideanTensorPower n d)]
    rfl
  have hS_pos : S.PosDef := posDef_gaussianSymTensorCovMatrix hd
  have hTm : Measurable (PaperLib.Probability.mehlerSteinKernel F) :=
    PaperLib.Probability.measurable_mehlerSteinKernel hF2
  have hT2 := PaperLib.Probability.integrable_frobenius_sq_mehlerSteinKernel_sub hF2
    (by obtain ⟨C, m, hC, hp⟩ := hF_poly; exact ⟨C, m, hC, fun w ↦ (hp w).2.1⟩) S
  have hTmean (I J : SymMultiIndex n d) :
      ∫ w, PaperLib.Probability.mehlerSteinKernel F w I J ∂γ = S I J := by
    rw [PaperLib.Probability.integral_mehlerSteinKernel_eq_covMatrix hF2 hF0 hF_poly I J, hlaw,
      covMatrix_centeredGaussianSymTensorLaw]
  have hStein : PaperLib.Probability.HasSteinKernel γ F
      (PaperLib.Probability.mehlerSteinKernel F) :=
    PaperLib.Probability.hasSteinKernel_mehler_gaussian hF2 hF0 hF_poly
  have hclt := PaperLib.Probability.wassersteinEDist_two_sq_iidScaledSumLaw_le_of_hasSteinKernel
    hS_pos hF_meas hTm hF1 hT2 hTmean hStein hk
  rw [hlaw, ← wishartSymTensorLaw_def] at hclt
  refine hclt.trans (ENNReal.ofReal_le_ofReal ?_)
  have hnorm_S : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S‖ = ‖S‖ :=
    Matrix.l2_opNorm_toEuclideanCLM S
  have hnorm_Sinv : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹‖ = ‖S⁻¹‖ :=
    Matrix.l2_opNorm_toEuclideanCLM S⁻¹
  rw [hnorm_S, hnorm_Sinv]
  have hvar := integral_frobenius_sq_mehlerSteinKernel_symTensor_le hn hd2
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  calc
    ‖S‖ * ‖S⁻¹‖ ^ 2 *
        ((∫ w, @Norm.norm _ Matrix.frobeniusNormedAddCommGroup.toNorm
            (PaperLib.Probability.mehlerSteinKernel F w - S) ^ 2 ∂γ) / (k : ℝ))
      ≤ ‖S‖ * ‖S⁻¹‖ ^ 2 *
          ((((d + 1 : ℝ) ^ (12 * (d : ℝ))) * (n : ℝ) ^ (2 * (d : ℝ) - 1)) / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hvar hk_pos.le) (by positivity)
    _ = ((d + 1 : ℝ) ^ (12 * (d : ℝ))) * ‖S‖ * ‖S⁻¹‖ ^ 2 *
          ((n : ℝ) ^ (2 * (d : ℝ) - 1) / (k : ℝ)) := by ring

/-! ### Corollaries of Mikulincer's theorem -/

/-- Degree-$d$ exponential prefactor formulation of Mikulincer's Wishart symmetric tensor $W_2$
central limit theorem for tensor degrees $d \ge 2$ (`\label{cor:wclt-wishart-deg-ge-two}`). -/
theorem mikulincer_wishart_tensor_wasserstein_clt_two_le_deg :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ (n d k : ℕ), 2 ≤ n → 2 ≤ d → 1 ≤ k →
        TauCeti.wassersteinEDist 2 (wishartSymTensorLaw n d k)
            (multivariateGaussian 0 (gaussianSymTensorCovMatrix n d)) ^ (2 : ℝ) ≤
          ENNReal.ofReal (((d : ℝ) ^ (C' * (d : ℝ))) *
            ‖gaussianSymTensorCovMatrix n d‖ *
            ‖(gaussianSymTensorCovMatrix n d)⁻¹‖ ^ 2 *
            ((n : ℝ) ^ (2 * (d : ℝ) - 1) / (k : ℝ))) := by
  obtain ⟨C, hC, hmik⟩ := mikulincer_wishart_tensor_wasserstein_clt
  refine ⟨2 * C, by positivity, fun n d k hn hd hk ↦ ?_⟩
  have hd1 : 1 ≤ d := by omega
  refine (hmik n d k hn hd1 hk).trans (ENNReal.ofReal_le_ofReal ?_)
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hbase : (d : ℝ) + 1 ≤ (d : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    nlinarith
  have hpow : ((d : ℝ) + 1) ^ (C * (d : ℝ)) ≤ (d : ℝ) ^ (2 * C * (d : ℝ)) := by
    calc
      ((d : ℝ) + 1) ^ (C * (d : ℝ))
        ≤ ((d : ℝ) ^ (2 : ℝ)) ^ (C * (d : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hbase (by positivity)
      _ = (d : ℝ) ^ (2 * C * (d : ℝ)) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg d), mul_assoc]
  have htail : 0 ≤ ‖gaussianSymTensorCovMatrix n d‖ *
      ‖(gaussianSymTensorCovMatrix n d)⁻¹‖ ^ 2 *
      ((n : ℝ) ^ (2 * (d : ℝ) - 1) / (k : ℝ)) := by
    positivity
  calc
    ((d + 1 : ℝ) ^ (C * (d : ℝ))) * ‖gaussianSymTensorCovMatrix n d‖ *
        ‖(gaussianSymTensorCovMatrix n d)⁻¹‖ ^ 2 *
        ((n : ℝ) ^ (2 * (d : ℝ) - 1) / (k : ℝ))
      = ((d + 1 : ℝ) ^ (C * (d : ℝ))) *
          (‖gaussianSymTensorCovMatrix n d‖ * ‖(gaussianSymTensorCovMatrix n d)⁻¹‖ ^ 2 *
            ((n : ℝ) ^ (2 * (d : ℝ) - 1) / (k : ℝ))) := by ring
    _ ≤ ((d : ℝ) ^ (2 * C * (d : ℝ))) *
          (‖gaussianSymTensorCovMatrix n d‖ * ‖(gaussianSymTensorCovMatrix n d)⁻¹‖ ^ 2 *
            ((n : ℝ) ^ (2 * (d : ℝ) - 1) / (k : ℝ))) :=
          mul_le_mul_of_nonneg_right hpow htail
    _ = ((d : ℝ) ^ (2 * C * (d : ℝ))) * ‖gaussianSymTensorCovMatrix n d‖ *
          ‖(gaussianSymTensorCovMatrix n d)⁻¹‖ ^ 2 *
          ((n : ℝ) ^ (2 * (d : ℝ) - 1) / (k : ℝ)) := by ring

universe u

/-- Isometric Hilbert-space transfer of Mikulincer's Wishart symmetric tensor $W_2$ central limit
theorem along any linear isometric equivalence $e \colon \mathrm{Sym}_d(\mathbb{R}^n) \to H$,
together with Gaussianity of the pushed-forward target law (`\label{cor:wclt-wishart-hilbert}`). -/
theorem mikulincer_wishart_tensor_wasserstein_clt_isometric :
    ∃ C : ℝ, 0 < C ∧
      ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
        [BorelSpace H] [SecondCountableTopology H] (n d k : ℕ)
        (e : SymEuclideanTensor n d ≃ₗᵢ[ℝ] H),
        2 ≤ n → 1 ≤ d → 1 ≤ k →
        IsGaussian ((multivariateGaussian 0 (gaussianSymTensorCovMatrix n d)).map e) ∧
          TauCeti.wassersteinEDist 2 ((wishartSymTensorLaw n d k).map e)
              ((multivariateGaussian 0 (gaussianSymTensorCovMatrix n d)).map e) ^ (2 : ℝ) ≤
            ENNReal.ofReal (((d + 1 : ℝ) ^ (C * (d : ℝ))) *
              ‖gaussianSymTensorCovMatrix n d‖ *
              ‖(gaussianSymTensorCovMatrix n d)⁻¹‖ ^ 2 *
              ((n : ℝ) ^ (2 * (d : ℝ) - 1) / (k : ℝ))) := by
  obtain ⟨C, hC, hmik⟩ := mikulincer_wishart_tensor_wasserstein_clt
  refine ⟨C, hC, fun {H} _ _ _ _ _ n d k e hn hd hk ↦ ⟨?_, ?_⟩⟩
  · let L : SymEuclideanTensor n d →L[ℝ] H := e.toContinuousLinearEquiv.toContinuousLinearMap
    change IsGaussian ((multivariateGaussian 0 (gaussianSymTensorCovMatrix n d)).map L)
    infer_instance
  · rw [wassersteinEDist_two_sq_map_linearIsometryEquiv e]
    exact hmik n d k hn hd hk

/-! ### Unconditional base-case and hypothesis-sharpness theorems (under standard Lean axioms) -/

/-- **Degree-$1$ Exact Gaussian Base Case** (`\label{prop:wclt-wishart-deg-one-base}`): for all
$n \in \mathbb{N}$ and $k \ge 1$, the degree-$1$ Wishart symmetric tensor law $W_{n,1,k}$ coincides
with $\mathcal{N}(0, \Sigma_{n,1})$ and hence lies at zero squared $2$-Wasserstein distance. -/
theorem wassersteinEDist_wishartSymTensorLaw_deg_one_eq_zero (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.wassersteinEDist 2 (wishartSymTensorLaw n 1 k)
        (multivariateGaussian 0 (gaussianSymTensorCovMatrix n 1)) ^ (2 : ℝ) = 0 := by
  rw [wishartSymTensorLaw_one_eq_multivariateGaussian hk, TauCeti.wassersteinEDist_self,
    ENNReal.zero_rpow_of_pos two_pos]

/-- **Sharpness of $k \ge 1$ for Wishart Symmetric Tensors**
(`\label{prop:wclt-wishart-sharp-samples}`): for every $C \in \mathbb{R}$, omitting the hypothesis
$1 \le k$ falsifies the bound in `mikulincer_wishart_tensor_wasserstein_clt` at
$n = 2, d = 1, k = 0$. -/
theorem not_mikulincer_wishart_bound_zero_samples (C : ℝ) :
    ¬ ∀ (n d k : ℕ), 2 ≤ n → 1 ≤ d →
        TauCeti.wassersteinEDist 2 (wishartSymTensorLaw n d k)
            (multivariateGaussian 0 (gaussianSymTensorCovMatrix n d)) ^ (2 : ℝ) ≤
          ENNReal.ofReal (((d + 1 : ℝ) ^ (C * (d : ℝ))) *
            ‖gaussianSymTensorCovMatrix n d‖ *
            ‖(gaussianSymTensorCovMatrix n d)⁻¹‖ ^ 2 *
            ((n : ℝ) ^ (2 * (d : ℝ) - 1) / (k : ℝ))) := by
  intro hall
  have hle := hall 2 1 0 (by norm_num) (by norm_num)
  rw [Nat.cast_zero, div_zero, mul_zero, ENNReal.ofReal_zero, wishartSymTensorLaw_zero,
    gaussianSymTensorCovMatrix_one, multivariateGaussian_zero_one] at hle
  have hsq0 : TauCeti.wassersteinEDist 2 (Measure.dirac 0)
      (stdGaussian (SymEuclideanTensor 2 1)) ^ (2 : ℝ) = 0 :=
    nonpos_iff_eq_zero.mp hle
  have hW0 : TauCeti.wassersteinEDist 2 (Measure.dirac 0)
      (stdGaussian (SymEuclideanTensor 2 1)) = 0 := by
    rcases ENNReal.rpow_eq_zero_iff.mp hsq0 with ⟨h0, -⟩ | ⟨-, hneg⟩
    · exact h0
    · linarith
  have heq : (Measure.dirac 0 : Measure (SymEuclideanTensor 2 1)) =
      stdGaussian (SymEuclideanTensor 2 1) :=
    (TauCeti.wassersteinEDist_eq_zero_iff (p := 2) two_ne_zero ENNReal.ofNat_ne_top _ _).mp hW0
  let e := (symEuclideanTensorOneEquiv 2).symm
  have heq_fin2 : (Measure.dirac 0 : Measure (EuclideanSpace ℝ (Fin 2))) =
      stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
    calc
      (Measure.dirac 0 : Measure (EuclideanSpace ℝ (Fin 2)))
        = (Measure.dirac (0 : SymEuclideanTensor 2 1)).map e := by simp
      _ = (stdGaussian (SymEuclideanTensor 2 1)).map e := by rw [heq]
      _ = stdGaussian (EuclideanSpace ℝ (Fin 2)) := stdGaussian_map e
  let proj0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x.ofLp 0
  have hproj_meas : Measurable proj0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
  have hdirac_real : (Measure.dirac (0 : ℝ)) = gaussianReal 0 1 := by
    have hmp := (measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin 2)))
      Matrix.PosSemidef.one (i := (0 : Fin 2))).map_eq
    simp only [PiLp.zero_apply, Matrix.one_apply_eq, Real.toNNReal_one,
      multivariateGaussian_zero_one] at hmp
    calc
      Measure.dirac (0 : ℝ)
        = (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))).map proj0 := by
            rw [Measure.map_dirac' hproj_meas]; rfl
      _ = (stdGaussian (EuclideanSpace ℝ (Fin 2))).map proj0 := by rw [heq_fin2]
      _ = gaussianReal 0 1 := hmp
  have h1 : (Measure.dirac (0 : ℝ)) {(0 : ℝ)} = 1 := by simp
  have h2 : gaussianReal 0 1 {(0 : ℝ)} = 0 := by
    have : NullSingletonClass (gaussianReal 0 1) :=
      nullSingletonClass_gaussianReal (by norm_num)
    exact measure_singleton (0 : ℝ)
  rw [hdirac_real, h2] at h1
  exact zero_ne_one h1

end ProbabilityTheory
