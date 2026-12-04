module

public import PaperLib.InformationTheory.ChannelCapacity.GaussianMIMO.Channel
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.Dist
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.MeasureTheory.Function.SpecialFunctions.GramSchmidt
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Sums

/-!
# Ergodic Complex Gaussian MIMO Capacity and High-SNR Asymptotics

This module develops ergodic capacity and exact high-SNR asymptotics for coherent i.i.d.
Rayleigh-fading complex Gaussian multiple-input multiple-output (MIMO) channels on top of
`PaperLib.InformationTheory.ChannelCapacity.GaussianMIMO.Channel`:

1. **Ergodic MIMO capacity** (`PaperLib.InformationTheory.mimoErgodicCapacity`): defined as the
   expectation of instantaneous bit capacity
   `mimoInstCapacity (((snr * ξ) / nT) • (G * Gᴴ))` under `complexGaussianMatrixMeasure nR nT`,
   together with integrability (`PaperLib.InformationTheory.integrable_mimoInstCapacity`) for
   `0 ≤ ξ` and `0 ≤ snr`.
2. **High-SNR chi-squared log-expectation sum**
   (`PaperLib.InformationTheory.mimoHighSNRChiSqSum`): defined as
   `∑ i ∈ Finset.Icc (Nat.dist nT nR + 1) (max nT nR), ∫ x, Real.logb 2 x ∂χ²_{2i}`, with
   antenna-swap symmetry (`PaperLib.InformationTheory.mimoHighSNRChiSqSum_comm`).
3. **Exact high-SNR asymptotic expansion**
   (`PaperLib.InformationTheory.tendsto_mimoErgodicCapacity_sub_logb`,
   `PaperLib.InformationTheory.isBigO_mimoErgodicCapacity_highSNR`): proved via Gram–Schmidt /
   Bartlett chi-squared decomposition of `Real.log (G * Gᴴ).det.re` and dominated convergence,
   showing `mimoErgodicCapacity nR nT ξ snr - (min nT nR * Real.logb 2 (snr / nT) +`
   `mimoHighSNRChiSqSum nR nT) → min nT nR * Real.logb 2 (ξ / 2)` as `snr → atTop` and the
   corresponding `O(1)` expansion.

## References

* E. Telatar, *Capacity of multi-antenna Gaussian channels*, European Transactions on
  Telecommunications 10 (1999), 585–595.
* D. Tse and P. Viswanath, *Fundamentals of Wireless Communication*, Cambridge University Press,
  2005, Chapter 8 and Appendix A.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ComplexOrder ENNReal Filter InnerProductSpace Matrix NNReal Topology

namespace PaperLib.InformationTheory

private def matrixOfCurryHomeomorph (nR nT : ℕ) :
    (Fin nR × Fin nT → ℂ) ≃ₜ Matrix (Fin nR) (Fin nT) ℂ where
  toFun := Matrix.of ∘ Equiv.curry (Fin nR) (Fin nT) ℂ
  invFun G p := G p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_matrix fun i j ↦ continuous_apply (i, j)
  continuous_invFun := continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1)

private theorem continuous_conjTranspose (nR nT : ℕ) :
    Continuous (Matrix.conjTranspose :
      Matrix (Fin nR) (Fin nT) ℂ → Matrix (Fin nT) (Fin nR) ℂ) :=
  continuous_matrix fun i j ↦ continuous_star.comp ((continuous_apply i).comp (continuous_apply j))

private theorem posSemidef_mul_conjTranspose {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℂ) :
    (G * Gᴴ).PosSemidef := by simpa using Matrix.PosSemidef.one.mul_mul_conjTranspose_same G

/-- Ergodic capacity (in bits) of a coherent i.i.d. Rayleigh-fading complex Gaussian MIMO channel
with `nR` receive antennas, `nT` transmit antennas, channel gain `ξ`, and total SNR `snr`:
`∫ G, mimoInstCapacity (((snr * ξ) / nT) • (G * Gᴴ)) ∂complexGaussianMatrixMeasure nR nT`. -/
def mimoErgodicCapacity (nR nT : ℕ) (ξ snr : ℝ) : ℝ :=
  ∫ G : Matrix (Fin nR) (Fin nT) ℂ,
    mimoInstCapacity (((snr * ξ) / nT) • (G * Gᴴ)) ∂complexGaussianMatrixMeasure nR nT

/-- Definitional expansion of `mimoErgodicCapacity`. -/
theorem mimoErgodicCapacity_def (nR nT : ℕ) (ξ snr : ℝ) :
    mimoErgodicCapacity nR nT ξ snr =
      ∫ G : Matrix (Fin nR) (Fin nT) ℂ,
        mimoInstCapacity (((snr * ξ) / nT) • (G * Gᴴ))
          ∂complexGaussianMatrixMeasure nR nT := by rfl

private theorem mimoInstCapacityNats_le_re_trace {nR : ℕ} {Γ : Matrix (Fin nR) (Fin nR) ℂ}
    (hΓ : Γ.PosSemidef) : mimoInstCapacityNats Γ ≤ Complex.re Γ.trace := by
  rw [mimoInstCapacityNats_eq_sum_eigenvalues hΓ]
  have htr : Complex.re Γ.trace = ∑ i : Fin nR, hΓ.isHermitian.eigenvalues i := by
    have h := hΓ.isHermitian.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_eq_complex_ofReal] at h
    rw [h, ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [htr]
  exact Finset.sum_le_sum fun i _ ↦ by
    linarith [Real.log_le_sub_one_of_pos (by linarith [hΓ.eigenvalues_nonneg i] :
      0 < 1 + hΓ.isHermitian.eigenvalues i)]

/-- Integrability of instantaneous MIMO capacity under `complexGaussianMatrixMeasure nR nT`
for any `0 ≤ ξ` and `0 ≤ snr`. -/
theorem integrable_mimoInstCapacity (nR nT : ℕ) {ξ snr : ℝ} (hξ : 0 ≤ ξ) (hsnr : 0 ≤ snr) :
    Integrable
      (fun G : Matrix (Fin nR) (Fin nT) ℂ ↦ mimoInstCapacity (((snr * ξ) / nT) • (G * Gᴴ)))
      (complexGaussianMatrixMeasure nR nT) := by
  let c : ℝ := (snr * ξ) / nT
  have hc : 0 ≤ c := by positivity
  have hmeas : AEStronglyMeasurable
      (fun G : Matrix (Fin nR) (Fin nT) ℂ ↦ mimoInstCapacity (c • (G * Gᴴ)))
      (complexGaussianMatrixMeasure nR nT) := by
    simp_rw [mimoInstCapacity_def, Real.logb]
    exact ((Real.measurable_log.comp (by fun_prop)).div_const (Real.log 2)).aestronglyMeasurable
  have hdom : Integrable
      (fun G : Matrix (Fin nR) (Fin nT) ℂ ↦
        (Real.log 2)⁻¹ * (c * ∑ i : Fin nR, ∑ j : Fin nT, ‖G i j‖ ^ 2))
      (complexGaussianMatrixMeasure nR nT) := by
    refine Integrable.const_mul (Integrable.const_mul ?_ c) (Real.log 2)⁻¹
    refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
    rw [complexGaussianMatrixMeasure_def]
    change Integrable (fun G : Matrix (Fin nR) (Fin nT) ℂ ↦ ‖G i j‖ ^ 2)
      ((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin nR × Fin nT → ℂ) 1).map
        (matrixOfCurryHomeomorph nR nT))
    have hmeas_sq : Measurable (fun G : Matrix (Fin nR) (Fin nT) ℂ ↦ ‖G i j‖ ^ 2) := by fun_prop
    rw [integrable_map_measure hmeas_sq.aestronglyMeasurable
      (matrixOfCurryHomeomorph nR nT).continuous.measurable.aemeasurable]
    convert TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Fin nR × Fin nT → ℂ) 1 (i, j) using 1
    ext z; simp [matrixOfCurryHomeomorph]
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun G ↦ ?_)
  have hΓ : (c • (G * Gᴴ)).PosSemidef := (posSemidef_mul_conjTranspose G).smul hc
  rw [Real.norm_of_nonneg (mimoInstCapacity_nonneg hΓ), mimoInstCapacity_eq_div_log,
    div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.log_nonneg one_le_two))
  refine (mimoInstCapacityNats_le_re_trace hΓ).trans_eq ?_
  have htr : (c • (G * Gᴴ)).trace =
      ((c * ∑ i : Fin nR, ∑ j : Fin nT, ‖G i j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.real_smul, Finset.mul_sum]; push_cast
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [htr, Complex.ofReal_re]

/-- High-SNR chi-squared log-expectation sum for an `nR × nT` MIMO channel:
`∑ i ∈ Finset.Icc (Nat.dist nT nR + 1) (max nT nR),`
`∫ x, Real.logb 2 x ∂TauCeti.Probability.chiSquaredMeasure (2 * i)`. -/
def mimoHighSNRChiSqSum (nR nT : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc (Nat.dist nT nR + 1) (max nT nR),
    ∫ x, Real.logb 2 x ∂TauCeti.Probability.chiSquaredMeasure (2 * i)

/-- Definitional expansion of `mimoHighSNRChiSqSum`. -/
theorem mimoHighSNRChiSqSum_def (nR nT : ℕ) :
    mimoHighSNRChiSqSum nR nT =
      ∑ i ∈ Finset.Icc (Nat.dist nT nR + 1) (max nT nR),
        ∫ x, Real.logb 2 x ∂TauCeti.Probability.chiSquaredMeasure (2 * i) := by rfl

/-- Symmetry of `mimoHighSNRChiSqSum` under exchanging transmit and receive antenna counts. -/
theorem mimoHighSNRChiSqSum_comm (nR nT : ℕ) :
    mimoHighSNRChiSqSum nR nT = mimoHighSNRChiSqSum nT nR := by
  rw [mimoHighSNRChiSqSum_def, mimoHighSNRChiSqSum_def, Nat.dist_comm, max_comm]

private theorem integrable_log_chiSquaredMeasure {k : ℝ} (hk : 1 < k) :
    Integrable Real.log (TauCeti.Probability.chiSquaredMeasure k) := by
  have hk0 : 0 < k := by linarith
  let q : ℝ := (k - 1) / 4
  have hq : 0 < q := by dsimp [q]; linarith
  have h1 := (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hk0 1).mpr (by linarith)
  have h2 := ((TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hk0 (-q)).mpr
    (by dsimp [q]; linarith)).const_mul q⁻¹
  refine (h1.add h2).mono' Real.measurable_log.aestronglyMeasurable ?_
  filter_upwards [TauCeti.Probability.ae_pos_chiSquaredMeasure hk0] with x hx
  simp only [Real.rpow_one, Real.norm_eq_abs, Pi.add_apply]
  have hq_nonneg : 0 ≤ q⁻¹ * x ^ (-q) :=
    mul_nonneg (inv_nonneg.mpr hq.le) (Real.rpow_nonneg hx.le _)
  rcases le_or_gt 1 x with hx1 | hx1
  · rw [abs_of_nonneg (Real.log_nonneg hx1)]; linarith [Real.log_le_sub_one_of_pos hx]
  · rw [abs_of_neg (Real.log_neg hx hx1)]
    have hlog_le : Real.log ((x⁻¹) ^ q) ≤ (x⁻¹) ^ q := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (inv_pos.mpr hx) q)]
    rw [Real.log_rpow (inv_pos.mpr hx), Real.log_inv, Real.inv_rpow hx.le,
      ← Real.rpow_neg hx.le] at hlog_le
    have hmul : -Real.log x ≤ q⁻¹ * x ^ (-q) := by
      calc -Real.log x = q⁻¹ * (q * -Real.log x) := by field_simp [hq.ne']
        _ ≤ q⁻¹ * x ^ (-q) := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hq.le)
    linarith

private def rowEuclid {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℂ) (i : Fin m) :
    EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (G i)

private def gsRow {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℂ) (i : Fin m) :
    EuclideanSpace ℂ (Fin n) := InnerProductSpace.gramSchmidt ℂ (rowEuclid G) i

@[fun_prop]
private theorem measurable_gsRow {m n : ℕ} (i : Fin m) :
    Measurable (fun G : Matrix (Fin m) (Fin n) ℂ ↦ gsRow G i) :=
  Measurable.gramSchmidt (𝕜 := ℂ) (fun _ ↦ (WithLp.measurable_toLp 2 (Fin n → ℂ)).comp
    (Measurable.of_eval fun _ ↦ Matrix.measurable_apply)) i

private theorem det_mul_conjTranspose_eq_prod_norm_sq_gramSchmidt {m n : ℕ}
    (G : Matrix (Fin m) (Fin n) ℂ) :
    (G * Gᴴ).det = ((∏ i : Fin m, ‖gsRow G i‖ ^ 2 : ℝ) : ℂ) := by
  let L : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j ↦
    if j < i then inner ℂ (gsRow G j) (rowEuclid G i) / (‖gsRow G j‖ : ℂ) ^ 2
    else if j = i then 1 else 0
  let E : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun i c ↦ (gsRow G i).ofLp c
  have hG : G = L * E := by
    ext i c; rw [Matrix.mul_apply]
    let eL := WithLp.linearEquiv 2 ℂ (Fin n → ℂ)
    have hgs := congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ eL v c)
      (InnerProductSpace.gramSchmidt_def'' ℂ (rowEuclid G) i)
    rw [map_add, map_sum, Pi.add_apply, Finset.sum_apply] at hgs
    change G i c = (gsRow G i).ofLp c +
      ∑ x ∈ Finset.Iio i,
        (inner ℂ (gsRow G x) (rowEuclid G i) / ((‖gsRow G x‖ : ℂ) ^ 2)) *
          (gsRow G x).ofLp c at hgs
    rw [hgs, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      show L i i = 1 from by simp [L], one_mul]
    congr 1
    have hsplit : Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := by
      ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_Iio, Finset.mem_Ioi]; exact ne_iff_lt_or_gt
    have hlow : ∑ j ∈ Finset.Iio i, L i j * E j c = ∑ x ∈ Finset.Iio i,
        (inner ℂ (gsRow G x) (rowEuclid G i) / ((‖gsRow G x‖ : ℂ) ^ 2)) * (gsRow G x).ofLp c :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hji : j < i := Finset.mem_Iio.mp hj
        simp [L, E, hji]
    have hhigh : ∑ j ∈ Finset.Ioi i, L i j * E j c = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hij : i < j := Finset.mem_Ioi.mp hj
        simp [L, E, not_lt_of_gt hij, hij.ne']
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦
        lt_asymm (Finset.mem_Iio.mp hj1) (Finset.mem_Ioi.mp hj2)), hlow, hhigh, add_zero]
  have hEE : E * Eᴴ = Matrix.diagonal (fun i : Fin m ↦ ((‖gsRow G i‖ ^ 2 : ℝ) : ℂ)) := by
    ext i j
    rw [Matrix.mul_apply, show ∑ c : Fin n, E i c * Eᴴ c j = ⟪gsRow G j, gsRow G i⟫_ℂ by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [E, Matrix.of_apply, Matrix.conjTranspose_apply, RCLike.inner_apply]; rfl]
    by_cases hij : i = j
    · subst hij; simp [inner_self_eq_norm_sq_to_K]
    · rw [Matrix.diagonal_apply_ne _ hij]
      exact InnerProductSpace.gramSchmidt_orthogonal ℂ (rowEuclid G) (Ne.symm hij)
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L (fun i j hij ↦ by
      have hij' : i < j := hij
      simp [L, not_lt_of_gt hij', hij'.ne'])]
    simp [L]
  rw [show G * Gᴴ = L * (E * Eᴴ) * Lᴴ by
      rw [hG, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc],
    Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hL_det, one_mul, star_one, mul_one,
    hEE, Matrix.det_diagonal, Complex.ofReal_prod]

private def snocRow (k nT : ℕ) :
    Matrix (Fin k) (Fin nT) ℂ × (Fin nT → ℂ) → Matrix (Fin (k + 1)) (Fin nT) ℂ :=
  fun p ↦ Matrix.of (Fin.snoc (fun i j ↦ p.1 i j) p.2)

@[fun_prop]
private theorem continuous_snocRow (k nT : ℕ) : Continuous (snocRow k nT) := by
  refine continuous_matrix fun i j ↦ ?_
  induction i using Fin.lastCases with
  | last =>
    simp only [snocRow, Matrix.of_apply, Fin.snoc_last]
    exact (continuous_apply j).comp continuous_snd
  | cast i =>
    simp only [snocRow, Matrix.of_apply, Fin.snoc_castSucc]
    exact (continuous_apply j).comp (continuous_pi_iff.mp continuous_fst i)

private def splitLastRow (k nT : ℕ) :
    Matrix (Fin (k + 1)) (Fin nT) ℂ → Matrix (Fin k) (Fin nT) ℂ × (Fin nT → ℂ) :=
  fun G ↦ (Matrix.of (fun i j ↦ G i.castSucc j), fun j ↦ G (Fin.last k) j)

@[fun_prop]
private theorem continuous_splitLastRow (k nT : ℕ) : Continuous (splitLastRow k nT) :=
  (continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i.castSucc)).prodMk
    (continuous_pi fun j ↦ (continuous_apply j).comp (continuous_apply (Fin.last k)))

private theorem snocRow_splitLastRow {k nT : ℕ} (G : Matrix (Fin (k + 1)) (Fin nT) ℂ) :
    snocRow k nT (splitLastRow k nT G) = G := by
  ext i j; induction i using Fin.lastCases <;> simp [snocRow, splitLastRow]

private theorem map_splitLastRow_complexGaussianMatrixMeasure (k nT : ℕ) :
    (complexGaussianMatrixMeasure (k + 1) nT).map (splitLastRow k nT) =
      (complexGaussianMatrixMeasure k nT).prod
        (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin nT → ℂ) 1) := by
  let X₁ : Matrix (Fin (k + 1)) (Fin nT) ℂ → Matrix (Fin k) (Fin nT) ℂ :=
    fun G ↦ (splitLastRow k nT G).1
  let X₂ : Matrix (Fin (k + 1)) (Fin nT) ℂ → (Fin nT → ℂ) :=
    fun G ↦ (splitLastRow k nT G).2
  have hX₁_meas : Measurable X₁ := (continuous_fst.comp (continuous_splitLastRow k nT)).measurable
  have hX₂_meas : Measurable X₂ := (continuous_snd.comp (continuous_splitLastRow k nT)).measurable
  have hX₁_law : HasLaw X₁ (complexGaussianMatrixMeasure k nT)
      (complexGaussianMatrixMeasure (k + 1) nT) := by
    refine ⟨hX₁_meas.aemeasurable, ?_⟩
    rw [complexGaussianMatrixMeasure_def, complexGaussianMatrixMeasure_def]
    change ((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin (k + 1) × Fin nT → ℂ) 1).map
        (matrixOfCurryHomeomorph (k + 1) nT)).map X₁ =
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin k × Fin nT → ℂ) 1).map
        (matrixOfCurryHomeomorph k nT)
    rw [Measure.map_map hX₁_meas (matrixOfCurryHomeomorph (k + 1) nT).continuous.measurable]
    let f₁ : Fin k × Fin nT → Fin (k + 1) × Fin nT := fun p ↦ (p.1.castSucc, p.2)
    have hf₁_inj : Function.Injective f₁ := by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
      have hfst := congrArg Prod.fst h
      have hsnd := congrArg Prod.snd h
      exact Prod.ext (Fin.castSucc_injective k hfst) hsnd
    rw [show X₁ ∘ (matrixOfCurryHomeomorph (k + 1) nT) =
        (matrixOfCurryHomeomorph k nT) ∘ (fun z ↦ z ∘ f₁) from rfl,
      ← Measure.map_map (matrixOfCurryHomeomorph k nT).continuous.measurable (by fun_prop),
      TauCeti.Probability.map_comp_properComplexGaussianMeasure 0 Matrix.PosSemidef.one f₁]
    congr 2; ext p q; simp [Matrix.submatrix, hf₁_inj.eq_iff, Matrix.one_apply]
  have hX₂_law : HasLaw X₂
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin nT → ℂ) 1)
      (complexGaussianMatrixMeasure (k + 1) nT) := by
    refine ⟨hX₂_meas.aemeasurable, ?_⟩
    rw [complexGaussianMatrixMeasure_def]
    change ((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin (k + 1) × Fin nT → ℂ) 1).map
        (matrixOfCurryHomeomorph (k + 1) nT)).map X₂ =
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin nT → ℂ) 1
    rw [Measure.map_map hX₂_meas (matrixOfCurryHomeomorph (k + 1) nT).continuous.measurable]
    let f₂ : Fin nT → Fin (k + 1) × Fin nT := fun j ↦ (Fin.last k, j)
    have hf₂_inj : Function.Injective f₂ := fun j₁ j₂ h ↦ congrArg Prod.snd h
    rw [show X₂ ∘ (matrixOfCurryHomeomorph (k + 1) nT) = fun z ↦ z ∘ f₂ from rfl,
      TauCeti.Probability.map_comp_properComplexGaussianMeasure 0 Matrix.PosSemidef.one f₂]
    congr 1; ext a b; simp [Matrix.submatrix, hf₂_inj.eq_iff, Matrix.one_apply]
  have hind : IndepFun X₁ X₂ (complexGaussianMatrixMeasure (k + 1) nT) := by
    let S₁ : Finset (Fin (k + 1) × Fin nT) :=
      Finset.univ.image (fun p : Fin k × Fin nT ↦ (p.1.castSucc, p.2))
    let S₂ : Finset (Fin (k + 1) × Fin nT) :=
      Finset.univ.image (fun j : Fin nT ↦ (Fin.last k, j))
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨⟨i, j⟩, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j', _, h⟩
      exact Fin.castSucc_ne_last i (congrArg Prod.fst h).symm
    have hind_sub := (iIndepFun_apply_complexGaussianMatrixMeasure (k + 1) nT).indepFun_finset
      S₁ S₂ hdisj (fun _ ↦ by fun_prop)
    let φ₁ : (↥S₁ → ℂ) → Matrix (Fin k) (Fin nT) ℂ := fun u ↦ Matrix.of fun i j ↦
      u ⟨(i.castSucc, j), Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩⟩
    let φ₂ : (↥S₂ → ℂ) → (Fin nT → ℂ) := fun u j ↦
      u ⟨(Fin.last k, j), Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
    change IndepFun (φ₁ ∘ fun G (ij : S₁) ↦ G ij.1.1 ij.1.2)
      (φ₂ ∘ fun G (ij : S₂) ↦ G ij.1.1 ij.1.2) (complexGaussianMatrixMeasure (k + 1) nT)
    exact hind_sub.comp (Measurable.of_eval_matrix _ fun _ _ ↦ measurable_pi_apply _)
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  exact (hind.hasLaw_prod hX₁_law hX₂_law).map_eq

private theorem gsRow_snocRow_castSucc {k nT : ℕ}
    (p : Matrix (Fin k) (Fin nT) ℂ × (Fin nT → ℂ)) (i : Fin k) :
    gsRow (snocRow k nT p) i.castSucc = gsRow p.1 i := by
  have hstrong : ∀ (m : ℕ) (i : Fin k),
      i.1 = m → gsRow (snocRow k nT p) i.castSucc = gsRow p.1 i := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro i him
      rw [gsRow, gsRow, InnerProductSpace.gramSchmidt_def, InnerProductSpace.gramSchmidt_def,
        show rowEuclid (snocRow k nT p) i.castSucc = rowEuclid p.1 i by
          ext c; simp [rowEuclid, snocRow]]
      congr 1
      have hIio : Finset.Iio i.castSucc = (Finset.Iio i).map Fin.castSuccEmb := by
        ext x; simp only [Finset.mem_Iio, Finset.mem_map, Fin.coe_castSuccEmb]
        exact ⟨fun hx ↦ ⟨⟨x.1, lt_trans hx i.2⟩, hx, Fin.ext rfl⟩, fun ⟨_, hy, h⟩ ↦ h ▸ hy⟩
      rw [hIio, Finset.sum_map]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j.1 < m := (Fin.lt_def.mp (Finset.mem_Iio.mp hj)).trans_eq him
      have ihj : InnerProductSpace.gramSchmidt ℂ (rowEuclid (snocRow k nT p)) j.castSucc =
          InnerProductSpace.gramSchmidt ℂ (rowEuclid p.1) j := ih j.1 hj_lt j rfl
      simp only [Fin.coe_castSuccEmb, ihj]
  exact hstrong i.1 i rfl

private def gsResidual {k nT : ℕ} (G' : Matrix (Fin k) (Fin nT) ℂ) (v : Fin nT → ℂ) :
    EuclideanSpace ℂ (Fin nT) :=
  WithLp.toLp 2 v -
    ∑ i : Fin k, (inner ℂ (gsRow G' i) (WithLp.toLp 2 v) / ((‖gsRow G' i‖ : ℂ) ^ 2)) • gsRow G' i

@[fun_prop]
private theorem measurable_gsResidual {k nT : ℕ} :
    Measurable (fun p : Matrix (Fin k) (Fin nT) ℂ × (Fin nT → ℂ) ↦ gsResidual p.1 p.2) := by
  have hw : Measurable (fun p : Matrix (Fin k) (Fin nT) ℂ × (Fin nT → ℂ) ↦ WithLp.toLp 2 p.2) :=
    (WithLp.measurable_toLp 2 (Fin nT → ℂ)).comp measurable_snd
  refine hw.sub (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
  have h1 : Measurable (fun p : Matrix (Fin k) (Fin nT) ℂ × (Fin nT → ℂ) ↦ gsRow p.1 i) :=
    (measurable_gsRow i).comp measurable_fst
  exact ((h1.inner hw).div
    ((Complex.continuous_ofReal.measurable.comp h1.norm).pow_const 2)).smul h1

@[fun_prop]
private theorem measurable_gsResidual_snd {k nT : ℕ} (G' : Matrix (Fin k) (Fin nT) ℂ) :
    Measurable (gsResidual G') :=
  measurable_gsResidual.comp (measurable_const.prodMk measurable_id)

private theorem gsRow_snocRow_last {k nT : ℕ}
    (p : Matrix (Fin k) (Fin nT) ℂ × (Fin nT → ℂ)) :
    gsRow (snocRow k nT p) (Fin.last k) = gsResidual p.1 p.2 := by
  rw [gsRow, InnerProductSpace.gramSchmidt_def, gsResidual,
    show rowEuclid (snocRow k nT p) (Fin.last k) = WithLp.toLp 2 p.2 by
      ext c; simp [rowEuclid, snocRow]]
  change WithLp.toLp 2 p.2 -
      ∑ x ∈ Finset.Iio (Fin.last k),
        (ℂ ∙ gsRow (snocRow k nT p) x).starProjection (WithLp.toLp 2 p.2) =
    WithLp.toLp 2 p.2 -
      ∑ i : Fin k,
        (inner ℂ (gsRow p.1 i) (WithLp.toLp 2 p.2) / ((‖gsRow p.1 i‖ : ℂ) ^ 2)) • gsRow p.1 i
  have hIio : Finset.Iio (Fin.last k) = Finset.univ.map Fin.castSuccEmb := by
    ext x; simp only [Finset.mem_Iio, Fin.lt_def, Fin.val_last, Finset.mem_map, Finset.mem_univ,
      Fin.coe_castSuccEmb, true_and]
    exact ⟨fun hx ↦ ⟨⟨x.1, hx⟩, Fin.ext rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩
  rw [hIio, Finset.sum_map]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.coe_castSuccEmb, gsRow_snocRow_castSucc, Submodule.starProjection_singleton,
    RCLike.ofReal_pow]; rfl

private theorem re_det_snocRow_mul_conjTranspose {k nT : ℕ}
    (p : Matrix (Fin k) (Fin nT) ℂ × (Fin nT → ℂ)) :
    Complex.re ((snocRow k nT p) * (snocRow k nT p)ᴴ).det =
      Complex.re (p.1 * p.1ᴴ).det * ‖gsResidual p.1 p.2‖ ^ 2 := by
  rw [det_mul_conjTranspose_eq_prod_norm_sq_gramSchmidt (snocRow k nT p),
    det_mul_conjTranspose_eq_prod_norm_sq_gramSchmidt p.1,
    Complex.ofReal_re, Complex.ofReal_re, Fin.prod_univ_castSucc, gsRow_snocRow_last]
  congr 1; exact Finset.prod_congr rfl fun i _ ↦ by rw [gsRow_snocRow_castSucc]

private theorem map_norm_sq_gsResidual {k nT : ℕ} (hk : k + 1 ≤ nT)
    {G' : Matrix (Fin k) (Fin nT) ℂ} (hdet : 0 < Complex.re (G' * G'ᴴ).det) :
    (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin nT → ℂ) 1).map
        (fun v : Fin nT → ℂ ↦ ‖gsResidual G' v‖ ^ 2) =
      (TauCeti.Probability.chiSquaredMeasure (2 * (nT - k : ℕ))).map (fun x : ℝ ↦ x / 2) := by
  have hprod_pos : 0 < ∏ i : Fin k, ‖gsRow G' i‖ ^ 2 := by
    rw [det_mul_conjTranspose_eq_prod_norm_sq_gramSchmidt, Complex.ofReal_re] at hdet; exact hdet
  have hgs_ne : ∀ i : Fin k, gsRow G' i ≠ 0 := fun i hi ↦ by
    have h0 : ∏ j : Fin k, ‖gsRow G' j‖ ^ 2 = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    linarith
  let u : Fin k → EuclideanSpace ℂ (Fin nT) := fun i ↦ ((‖gsRow G' i‖⁻¹ : ℝ) : ℂ) • gsRow G' i
  have hu_ortho : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]; intro i j
    simp only [u, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    split_ifs with hij
    · subst hij
      have hn : ‖gsRow G' i‖ ≠ 0 := norm_ne_zero_iff.mpr (hgs_ne i)
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
      norm_cast; field_simp [hn]
    · change ((‖gsRow G' j‖⁻¹ : ℝ) : ℂ) * (((‖gsRow G' i‖⁻¹ : ℝ) : ℂ) *
        inner ℂ (InnerProductSpace.gramSchmidt ℂ (rowEuclid G') i)
          (InnerProductSpace.gramSchmidt ℂ (rowEuclid G') j)) = 0
      rw [InnerProductSpace.gramSchmidt_orthogonal ℂ (rowEuclid G') hij, mul_zero, mul_zero]
  let s : Set (Fin nT) := {j : Fin nT | j.1 < k}
  let v₀ : Fin nT → EuclideanSpace ℂ (Fin nT) := fun j ↦
    if hj : j.1 < k then u ⟨j.1, hj⟩ else 0
  have hv₀ : Orthonormal ℂ (s.domRestrict v₀) := by
    rw [orthonormal_iff_ite]; rintro ⟨a, ha⟩ ⟨b, hb⟩
    have ha' : a.1 < k := ha
    have hb' : b.1 < k := hb
    simp only [Set.domRestrict_apply, v₀, ha', hb', dite_true]
    convert (orthonormal_iff_ite.mp hu_ortho) ⟨a.1, ha'⟩ ⟨b.1, hb'⟩ using 2
    simp [Subtype.ext_iff, Fin.ext_iff]
  obtain ⟨b, hb⟩ := hv₀.exists_orthonormalBasis_extension_of_card_eq
    ((finrank_euclideanSpace_fin (𝕜 := ℂ) (n := nT)).trans (Fintype.card_fin nT).symm)
  let fLow : Fin k → Fin nT := fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩
  let fHigh : Fin (nT - k) → Fin nT := fun m ↦ ⟨k + m.1, by omega⟩
  have hbu (i : Fin k) : b (fLow i) = u i := by
    have h := hb (fLow i) i.2
    simp only [v₀, fLow, i.2, dite_true] at h
    exact h
  have hproj (i : Fin k) (w : EuclideanSpace ℂ (Fin nT)) :
      (inner ℂ (gsRow G' i) w / ((‖gsRow G' i‖ : ℂ) ^ 2)) • gsRow G' i = ⟪u i, w⟫_ℂ • u i := by
    have hn : (‖gsRow G' i‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hgs_ne i))
    simp only [u, inner_smul_left, Complex.conj_ofReal, smul_smul]
    rw [Complex.ofReal_inv]; congr 1; field_simp [hn]
  have hres (v : Fin nT → ℂ) :
      gsResidual G' v = ∑ m : Fin (nT - k), ⟪b (fHigh m), WithLp.toLp 2 v⟫_ℂ • b (fHigh m) := by
    let w := WithLp.toLp 2 v
    have hsplit : ∑ j : Fin nT, ⟪b j, w⟫_ℂ • b j =
        (∑ i : Fin k, ⟪b (fLow i), w⟫_ℂ • b (fLow i)) +
          ∑ m : Fin (nT - k), ⟪b (fHigh m), w⟫_ℂ • b (fHigh m) := by
      let e : Fin k ⊕ Fin (nT - k) ≃ Fin nT :=
        { toFun := Sum.elim fLow fHigh
          invFun := fun j ↦ if hj : j.1 < k then Sum.inl ⟨j.1, hj⟩ else Sum.inr ⟨j.1 - k, by omega⟩
          left_inv := by
            rintro (i | m)
            · simp [fLow, i.2]
            · simp [fHigh]
          right_inv := by
            intro j; by_cases hj : (j : ℕ) < k
            · simp [hj, fLow]
            · ext; simp [hj, fHigh]; omega }
      rw [← Fintype.sum_equiv e (fun x ↦ ⟪b (e x), w⟫_ℂ • b (e x))
        (fun y ↦ ⟪b y, w⟫_ℂ • b y) (fun _ ↦ rfl), Fintype.sum_sum_type]; rfl
    have hw_repr : w = (∑ i : Fin k, ⟪b (fLow i), w⟫_ℂ • b (fLow i)) +
        ∑ m : Fin (nT - k), ⟪b (fHigh m), w⟫_ℂ • b (fHigh m) := by
      rw [← hsplit, b.sum_repr' w]
    rw [gsResidual]
    change w - ∑ i : Fin k, (inner ℂ (gsRow G' i) w / ((‖gsRow G' i‖ : ℂ) ^ 2)) • gsRow G' i = _
    simp_rw [hproj, ← hbu]
    conv_lhs => arg 1; rw [hw_repr]
    exact add_sub_cancel_left _ _
  have hnorm_res (v : Fin nT → ℂ) :
      ‖gsResidual G' v‖ ^ 2 = ∑ m : Fin (nT - k), ‖⟪b (fHigh m), WithLp.toLp 2 v⟫_ℂ‖ ^ 2 := by
    rw [hres v]
    have hb_high : Orthonormal ℂ (fun m : Fin (nT - k) ↦ b (fHigh m)) :=
      b.orthonormal.comp fHigh (fun m₁ m₂ h ↦ Fin.ext (Nat.add_left_cancel (Fin.ext_iff.mp h)))
    have hsq :
        ((‖∑ m : Fin (nT - k), ⟪b (fHigh m), WithLp.toLp 2 v⟫_ℂ • b (fHigh m)‖ ^ 2 : ℝ) : ℂ) =
        ∑ m : Fin (nT - k), ((‖⟪b (fHigh m), WithLp.toLp 2 v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      simp_rw [← RCLike.ofReal_eq_complex_ofReal]
      rw [← inner_self_eq_norm_sq_to_K, hb_high.inner_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [RCLike.conj_mul]
    exact_mod_cast hsq
  simp_rw [hnorm_res]
  let L : Matrix (Fin (nT - k)) (Fin nT) ℂ :=
    Matrix.of fun m c ↦ star ((b (fHigh m)).ofLp c)
  have hL_mulVec (v : Fin nT → ℂ) (m : Fin (nT - k)) :
      (L *ᵥ v) m = ⟪b (fHigh m), WithLp.toLp 2 v⟫_ℂ := by
    rw [Matrix.mulVec, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun c _ ↦ by simp [L, mul_comm]
  have hL_orth : L * Lᴴ = 1 := by
    ext m₁ m₂
    rw [Matrix.mul_apply, show ∑ c : Fin nT, L m₁ c * Lᴴ c m₂ = ⟪b (fHigh m₁), b (fHigh m₂)⟫_ℂ by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun c _ ↦ by simp [L, mul_comm]]
    by_cases hm : m₁ = m₂
    · subst hm; simp [b.orthonormal.1]
    · have hne : fHigh m₁ ≠ fHigh m₂ :=
        fun h ↦ hm (Fin.ext (Nat.add_left_cancel (Fin.ext_iff.mp h)))
      rw [Matrix.one_apply_ne hm]; exact b.orthonormal.2 hne
  have hmapL : (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin nT → ℂ) 1).map
      (fun v ↦ L *ᵥ v) =
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin (nT - k) → ℂ) 1 := by
    simpa [Matrix.mulVec_zero, add_zero, Matrix.mul_one, hL_orth] using
      TauCeti.Probability.map_affine_properComplexGaussianMeasure
        (0 : Fin nT → ℂ) Matrix.PosSemidef.one L 0
  rw [show (fun v : Fin nT → ℂ ↦ ∑ m : Fin (nT - k), ‖⟪b (fHigh m), WithLp.toLp 2 v⟫_ℂ‖ ^ 2) =
      (fun z : Fin (nT - k) → ℂ ↦ ∑ m : Fin (nT - k), ‖z m‖ ^ 2) ∘ (fun v ↦ L *ᵥ v) by
        ext v; simp [hL_mulVec],
    ← Measure.map_map (by fun_prop) (by fun_prop), hmapL]
  let ν := (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map (fun w ↦ w 0)
  have hmeas_sq : Measurable (fun w : ℂ ↦ ‖w‖ ^ 2) := (continuous_norm.pow 2).measurable
  have hν_sq : ν.map (fun w : ℂ ↦ ‖w‖ ^ 2) = expMeasure 1 := by
    dsimp only [ν]
    rw [Measure.map_map hmeas_sq (measurable_pi_apply 0)]
    simpa [Function.comp_def] using
      TauCeti.Probability.map_norm_sq_sub_eval_properComplexGaussianMeasure
        (0 : Fin 1 → ℂ) Matrix.PosSemidef.one 0
  have hpi_sq : (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin (nT - k) → ℂ) 1).map
      (fun z : Fin (nT - k) → ℂ ↦ fun m ↦ ‖z m‖ ^ 2) =
      Measure.pi (fun _ : Fin (nT - k) ↦ expMeasure 1) := by
    rw [properComplexGaussianMeasure_zero_one_eq_pi]
    change (Measure.pi fun _ : Fin (nT - k) ↦ ν).map (fun z m ↦ ‖z m‖ ^ 2) = _
    rw [Measure.pi_map_pi (μ := fun _ : Fin (nT - k) ↦ ν) (f := fun _ (w : ℂ) ↦ ‖w‖ ^ 2)
      (fun _ ↦ hmeas_sq.aemeasurable)]
    simp only [hν_sq]
  let _ : Nonempty (Fin (nT - k)) := ⟨⟨0, Nat.sub_pos_of_lt hk⟩⟩
  rw [show (fun z : Fin (nT - k) → ℂ ↦ ∑ m : Fin (nT - k), ‖z m‖ ^ 2) =
      (fun x : Fin (nT - k) → ℝ ↦ ∑ m, x m) ∘ (fun z m ↦ ‖z m‖ ^ 2) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), hpi_sq,
    TauCeti.Probability.map_sum_pi_expMeasure one_pos, Fintype.card_fin]
  have hscale := TauCeti.Probability.gammaMeasure_map_const_mul
    (a := ((nT - k : ℕ) : ℝ)) (r := (1 : ℝ) / 2) one_half_pos
  rw [div_self one_half_pos.ne'] at hscale
  rw [TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure
      (mul_pos two_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk))),
    show (2 * ((nT - k : ℕ) : ℝ)) / 2 = ((nT - k : ℕ) : ℝ) by ring,
    show (fun x : ℝ ↦ x / 2) = ((1 : ℝ) / 2 * ·) by ext x; ring]
  exact hscale.symm

private theorem ae_pos_re_det_and_integral_log_mul_conjTranspose {nR nT : ℕ} (hle : nR ≤ nT) :
    (∀ᵐ G ∂complexGaussianMatrixMeasure nR nT, 0 < Complex.re (G * Gᴴ).det) ∧
      Integrable (fun G : Matrix (Fin nR) (Fin nT) ℂ ↦ Real.log (Complex.re (G * Gᴴ).det))
        (complexGaussianMatrixMeasure nR nT) ∧
      ∫ G : Matrix (Fin nR) (Fin nT) ℂ, Real.log (Complex.re (G * Gᴴ).det)
        ∂complexGaussianMatrixMeasure nR nT =
        -(nR : ℝ) * Real.log 2 +
          ∑ k ∈ Finset.range nR,
            ∫ x, Real.log x ∂TauCeti.Probability.chiSquaredMeasure (2 * (nT - k)) := by
  induction nR with
  | zero =>
    refine ⟨Filter.Eventually.of_forall fun G ↦ by simp, ?_, by simp⟩
    simp only [Matrix.det_eq_one_of_card_eq_zero (Fintype.card_fin 0), Complex.one_re, Real.log_one]
    exact integrable_zero _ _ _
  | succ k ih =>
    obtain ⟨ih_ae, ih_int, ih_eq⟩ := ih (Nat.le_of_succ_le hle)
    let μk := complexGaussianMatrixMeasure k nT
    let ν := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin nT → ℂ) 1
    let χ := TauCeti.Probability.chiSquaredMeasure (2 * (nT - k : ℕ))
    have hχ_gt : (1 : ℝ) < 2 * (nT - k : ℕ) := by
      have : 1 ≤ nT - k := Nat.sub_pos_of_lt hle
      exact_mod_cast (by omega : 1 < 2 * (nT - k))
    have hχ_pos_deg : (0 : ℝ) < 2 * (nT - k : ℕ) := by linarith
    have : IsProbabilityMeasure χ :=
      TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hχ_pos_deg.le
    have hlog_χ_int : Integrable Real.log χ := integrable_log_chiSquaredMeasure hχ_gt
    have hsnoc_map : (μk.prod ν).map (snocRow k nT) = complexGaussianMatrixMeasure (k + 1) nT := by
      rw [← map_splitLastRow_complexGaussianMatrixMeasure k nT,
        Measure.map_map (by fun_prop) (by fun_prop),
        show snocRow k nT ∘ splitLastRow k nT = id from funext snocRow_splitLastRow, Measure.map_id]
    have hmeas_det1 : Measurable (fun G : Matrix (Fin (k + 1)) (Fin nT) ℂ ↦
        Complex.re (G * Gᴴ).det) := by fun_prop
    have hmeas_det0 : Measurable (fun G : Matrix (Fin k) (Fin nT) ℂ ↦
        Complex.re (G * Gᴴ).det) := by fun_prop
    have hmeas_log1 : Measurable (fun G : Matrix (Fin (k + 1)) (Fin nT) ℂ ↦
        Real.log (Complex.re (G * Gᴴ).det)) := Real.measurable_log.comp hmeas_det1
    have hae_prod : ∀ᵐ p ∂(μk.prod ν),
        0 < Complex.re (p.1 * p.1ᴴ).det ∧ 0 < ‖gsResidual p.1 p.2‖ ^ 2 := by
      have h1 : ∀ᵐ p ∂(μk.prod ν), 0 < Complex.re (p.1 * p.1ᴴ).det := by
        refine (ae_map_iff measurable_fst.aemeasurable
          (measurableSet_lt measurable_const hmeas_det0)).mp ?_
        simpa [Measure.map_fst_prod] using ih_ae
      have h2 : ∀ᵐ p ∂(μk.prod ν), 0 < ‖gsResidual p.1 p.2‖ ^ 2 := by
        rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const (by fun_prop))]
        filter_upwards [ih_ae] with G' hG'
        have hae_χ : ∀ᵐ x ∂χ, 0 < x / 2 :=
          (TauCeti.Probability.ae_pos_chiSquaredMeasure hχ_pos_deg).mono fun x hx ↦ half_pos hx
        have hmeas_div : AEMeasurable (fun x : ℝ ↦ x / 2) χ :=
          (by fun_prop : Measurable _).aemeasurable
        have hmeas_res : AEMeasurable (fun v : Fin nT → ℂ ↦ ‖gsResidual G' v‖ ^ 2) ν :=
          (by fun_prop : Measurable _).aemeasurable
        have hae_map :=
          (ae_map_iff hmeas_div (measurableSet_lt measurable_const measurable_id)).mpr hae_χ
        rw [← map_norm_sq_gsResidual hle hG'] at hae_map
        exact (ae_map_iff hmeas_res (measurableSet_lt measurable_const measurable_id)).mp hae_map
      exact h1.and h2
    have h_ae : ∀ᵐ G ∂complexGaussianMatrixMeasure (k + 1) nT, 0 < Complex.re (G * Gᴴ).det := by
      rw [← hsnoc_map, ae_map_iff (by fun_prop) (measurableSet_lt measurable_const hmeas_det1)]
      filter_upwards [hae_prod] with p ⟨hp1, hp2⟩
      rw [re_det_snocRow_mul_conjTranspose]; exact mul_pos hp1 hp2
    have hinner_meas : Measurable (fun p : Matrix (Fin k) (Fin nT) ℂ × (Fin nT → ℂ) ↦
        Real.log (‖gsResidual p.1 p.2‖ ^ 2)) := Real.measurable_log.comp (by fun_prop)
    have hlog_res_prod_int : Integrable (fun p : Matrix (Fin k) (Fin nT) ℂ × (Fin nT → ℂ) ↦
        Real.log (‖gsResidual p.1 p.2‖ ^ 2)) (μk.prod ν) := by
      refine ⟨hinner_meas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod _ hinner_meas.eNorm.aemeasurable]
      have hconst_fin : ∫⁻ x : ℝ, ‖Real.log (x / 2)‖ₑ ∂χ < ⊤ := by
        have hae : (fun x : ℝ ↦ Real.log (x / 2)) =ᵐ[χ] fun x : ℝ ↦ Real.log x - Real.log 2 := by
          filter_upwards [TauCeti.Probability.ae_pos_chiSquaredMeasure hχ_pos_deg] with x hx
          exact Real.log_div hx.ne' two_ne_zero
        exact ((hlog_χ_int.sub (integrable_const (Real.log 2))).congr hae.symm).hasFiniteIntegral
      have hae_lin : ∀ᵐ G' ∂μk,
          (∫⁻ v : Fin nT → ℂ, ‖Real.log (‖gsResidual G' v‖ ^ 2)‖ₑ ∂ν) =
            ∫⁻ x : ℝ, ‖Real.log (x / 2)‖ₑ ∂χ := by
        filter_upwards [ih_ae] with G' hG'
        rw [← lintegral_map (Real.measurable_log.eNorm) (by fun_prop),
          map_norm_sq_gsResidual hle hG', lintegral_map (Real.measurable_log.eNorm) (by fun_prop)]
      rw [lintegral_congr_ae hae_lin, lintegral_const, measure_univ, mul_one]; exact hconst_fin
    have hprod_int : Integrable (fun p : Matrix (Fin k) (Fin nT) ℂ × (Fin nT → ℂ) ↦
        Real.log (Complex.re ((snocRow k nT p) * (snocRow k nT p)ᴴ).det)) (μk.prod ν) := by
      have hae_eq : (fun p : Matrix (Fin k) (Fin nT) ℂ × (Fin nT → ℂ) ↦
            Real.log (Complex.re ((snocRow k nT p) * (snocRow k nT p)ᴴ).det)) =ᵐ[μk.prod ν]
          fun p ↦
            Real.log (Complex.re (p.1 * p.1ᴴ).det) + Real.log (‖gsResidual p.1 p.2‖ ^ 2) := by
        filter_upwards [hae_prod] with p ⟨hp1, hp2⟩
        rw [re_det_snocRow_mul_conjTranspose, Real.log_mul hp1.ne' hp2.ne']
      exact ((ih_int.comp_fst (ν := ν)).add hlog_res_prod_int).congr hae_eq.symm
    have h_int : Integrable (fun G : Matrix (Fin (k + 1)) (Fin nT) ℂ ↦
        Real.log (Complex.re (G * Gᴴ).det)) (complexGaussianMatrixMeasure (k + 1) nT) := by
      rw [← hsnoc_map]
      exact (integrable_map_measure hmeas_log1.aestronglyMeasurable
        (continuous_snocRow k nT).measurable.aemeasurable).mpr hprod_int
    have hinner_int (G' : Matrix (Fin k) (Fin nT) ℂ) (hG' : 0 < Complex.re (G' * G'ᴴ).det) :
        ∫ v : Fin nT → ℂ, Real.log (‖gsResidual G' v‖ ^ 2) ∂ν =
          -Real.log 2 + ∫ x : ℝ, Real.log x ∂χ := by
      rw [← integral_map (by fun_prop) Real.measurable_log.aestronglyMeasurable,
        map_norm_sq_gsResidual hle hG',
        integral_map (by fun_prop) Real.measurable_log.aestronglyMeasurable]
      have hae : (fun x : ℝ ↦ Real.log (x / 2)) =ᵐ[χ] fun x : ℝ ↦ Real.log x - Real.log 2 := by
        filter_upwards [TauCeti.Probability.ae_pos_chiSquaredMeasure hχ_pos_deg] with x hx
        exact Real.log_div hx.ne' two_ne_zero
      rw [integral_congr_ae hae, integral_sub hlog_χ_int (integrable_const _),
        integral_const, probReal_univ, one_smul]; ring
    have h_eq : ∫ G : Matrix (Fin (k + 1)) (Fin nT) ℂ,
        Real.log (Complex.re (G * Gᴴ).det) ∂complexGaussianMatrixMeasure (k + 1) nT =
        -((k + 1 : ℕ) : ℝ) * Real.log 2 +
          ∑ j ∈ Finset.range (k + 1),
            ∫ x, Real.log x ∂TauCeti.Probability.chiSquaredMeasure (2 * (nT - j)) := by
      rw [← hsnoc_map]
      change ∫ G : Matrix (Fin (k + 1)) (Fin nT) ℂ,
          (fun M : Matrix (Fin (k + 1)) (Fin nT) ℂ ↦ Real.log (Complex.re (M * Mᴴ).det)) G
          ∂((μk.prod ν).map (snocRow k nT)) = _
      rw [integral_map (continuous_snocRow k nT).measurable.aemeasurable
        hmeas_log1.aestronglyMeasurable]
      have hae_eq : (fun p : Matrix (Fin k) (Fin nT) ℂ × (Fin nT → ℂ) ↦
            Real.log (Complex.re ((snocRow k nT p) * (snocRow k nT p)ᴴ).det)) =ᵐ[μk.prod ν]
          fun p ↦
            Real.log (Complex.re (p.1 * p.1ᴴ).det) + Real.log (‖gsResidual p.1 p.2‖ ^ 2) := by
        filter_upwards [hae_prod] with p ⟨hp1, hp2⟩
        rw [re_det_snocRow_mul_conjTranspose, Real.log_mul hp1.ne' hp2.ne']
      rw [integral_congr_ae hae_eq, integral_add (ih_int.comp_fst (ν := ν)) hlog_res_prod_int,
        integral_prod _ (ih_int.comp_fst (ν := ν))]
      simp only [integral_const, probReal_univ, one_smul]
      rw [ih_eq, integral_prod _ hlog_res_prod_int]
      have hae_outer : (fun G' : Matrix (Fin k) (Fin nT) ℂ ↦
          ∫ v : Fin nT → ℂ, Real.log (‖gsResidual G' v‖ ^ 2) ∂ν) =ᵐ[μk]
          fun _ ↦ -Real.log 2 + ∫ x : ℝ, Real.log x ∂χ := by
        filter_upwards [ih_ae] with G' hG'; exact hinner_int G' hG'
      rw [integral_congr_ae hae_outer, integral_const, probReal_univ, one_smul,
        Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      dsimp only [χ]; rw [Nat.cast_sub (Nat.le_of_lt hle)]; ring_nf
    exact ⟨h_ae, h_int, h_eq⟩

private theorem integral_logb_re_det_mul_conjTranspose {nR nT : ℕ} (hle : nR ≤ nT) :
    Integrable (fun G : Matrix (Fin nR) (Fin nT) ℂ ↦ Real.logb 2 (Complex.re (G * Gᴴ).det))
      (complexGaussianMatrixMeasure nR nT) ∧
    ∫ G : Matrix (Fin nR) (Fin nT) ℂ, Real.logb 2 (Complex.re (G * Gᴴ).det)
      ∂complexGaussianMatrixMeasure nR nT =
      -(nR : ℝ) + mimoHighSNRChiSqSum nR nT := by
  obtain ⟨_, hint, heq⟩ := ae_pos_re_det_and_integral_log_mul_conjTranspose hle
  refine ⟨by simp_rw [Real.logb, div_eq_inv_mul]; exact hint.const_mul _, ?_⟩
  simp_rw [Real.logb, div_eq_inv_mul]
  rw [integral_const_mul, heq, mul_add]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [show (Real.log 2)⁻¹ * (-(nR : ℝ) * Real.log 2) = -(nR : ℝ) by field_simp [hlog2],
    Finset.mul_sum]
  congr 1
  rw [mimoHighSNRChiSqSum_def, Nat.dist_eq_sub_of_le_right hle, max_eq_left hle]
  refine Finset.sum_bij' (fun k _ ↦ nT - k) (fun i _ ↦ nT - i)
    (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
    (fun i hi ↦ by rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega)
    (fun k hk ↦ by rw [Finset.mem_range] at hk; omega)
    (fun i hi ↦ by rw [Finset.mem_Icc] at hi; omega)
    (fun k hk ↦ ?_)
  rw [Finset.mem_range] at hk
  simp_rw [Real.logb, div_eq_inv_mul, integral_const_mul, Nat.cast_sub (by omega : k ≤ nT)]

private theorem eigenvalues_pos_of_posSemidef {nR : ℕ} {W : Matrix (Fin nR) (Fin nR) ℂ}
    (hW : W.PosSemidef) (hdet : 0 < Complex.re W.det) (i : Fin nR) :
    0 < hW.isHermitian.eigenvalues i := by
  have hW_det : Complex.re W.det = ∏ j : Fin nR, hW.isHermitian.eigenvalues j := by
    have h := hW.isHermitian.det_eq_prod_eigenvalues
    simp only [RCLike.ofReal_eq_complex_ofReal] at h
    rw [h, ← Complex.ofReal_prod, Complex.ofReal_re]
  by_contra hi
  have h0 : hW.isHermitian.eigenvalues i = 0 :=
    le_antisymm (not_lt.mp hi) (hW.eigenvalues_nonneg i)
  have hdet0 : Complex.re W.det = 0 := by
    rw [hW_det]; exact Finset.prod_eq_zero (Finset.mem_univ i) h0
  linarith

private theorem logb_one_add_smul_sub_logb_smul_eq {nR : ℕ} {W : Matrix (Fin nR) (Fin nR) ℂ}
    (hW : W.PosSemidef) (hlam_pos : ∀ i : Fin nR, 0 < hW.isHermitian.eigenvalues i)
    {c : ℝ} (hc : 0 < c) :
    mimoInstCapacity (c • W) - Real.logb 2 (Complex.re (c • W).det) =
      ∑ i : Fin nR, Real.logb 2 (1 + (c * hW.isHermitian.eigenvalues i)⁻¹) := by
  have hW_det : Complex.re W.det = ∏ i : Fin nR, hW.isHermitian.eigenvalues i := by
    have h := hW.isHermitian.det_eq_prod_eigenvalues
    simp only [RCLike.ofReal_eq_complex_ofReal] at h
    rw [h, ← Complex.ofReal_prod, Complex.ofReal_re]
  have hdet_one_add :
      Complex.re (1 + c • W).det = ∏ i : Fin nR, (1 + c * hW.isHermitian.eigenvalues i) := by
    have hpencil : (1 : Matrix (Fin nR) (Fin nR) ℂ) + c • W = 1 - (-c : ℂ) • W := by
      ext i j; simp [Complex.real_smul]
    rw [hpencil, hW.isHermitian.det_one_sub_smul]
    simp only [RCLike.ofReal_eq_complex_ofReal]
    have hprod : (∏ i : Fin nR, (1 - (-c : ℂ) * (hW.isHermitian.eigenvalues i : ℂ))) =
        ((∏ i : Fin nR, (1 + c * hW.isHermitian.eigenvalues i) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by push_cast; ring
    rw [hprod, Complex.ofReal_re]
  have hdet_smul :
      Complex.re (c • W).det = ∏ i : Fin nR, (c * hW.isHermitian.eigenvalues i) := by
    have hsm : (c • W).det = (c : ℂ) ^ nR * W.det := by
      rw [show c • W = (c : ℂ) • W by ext i j; simp [Complex.real_smul],
        Matrix.det_smul, Fintype.card_fin]
    have hprod_c : c ^ nR * ∏ i : Fin nR, hW.isHermitian.eigenvalues i =
        ∏ i : Fin nR, (c * hW.isHermitian.eigenvalues i) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hsm, ← Complex.ofReal_pow, Complex.re_ofReal_mul, hW_det, hprod_c]
  rw [mimoInstCapacity_def, hdet_one_add, hdet_smul,
    Real.logb_prod _ _ (fun i _ ↦ (add_pos one_pos (mul_pos hc (hlam_pos i))).ne'),
    Real.logb_prod _ _ (fun i _ ↦ mul_ne_zero hc.ne' (hlam_pos i).ne'),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hx : 0 < c * hW.isHermitian.eigenvalues i := mul_pos hc (hlam_pos i)
  rw [← Real.logb_div (add_pos one_pos hx).ne' hx.ne', add_div, div_self hx.ne', one_div, add_comm]

private theorem tendsto_mimoErgodicCapacity_sub_logb_of_le {nR nT : ℕ} {ξ : ℝ}
    (hle : nR ≤ nT) (hnT : 0 < nT) (hξ : 0 < ξ) :
    Filter.Tendsto
      (fun snr : ℝ ↦ mimoErgodicCapacity nR nT ξ snr -
        (((min nT nR : ℕ) : ℝ) * Real.logb 2 (snr / nT) + mimoHighSNRChiSqSum nR nT))
      Filter.atTop (nhds (((min nT nR : ℕ) : ℝ) * Real.logb 2 (ξ / 2))) := by
  rw [min_eq_right hle]
  let α : ℝ → ℝ := fun snr ↦ (snr * ξ) / nT
  obtain ⟨hae_pos, _, _⟩ := ae_pos_re_det_and_integral_log_mul_conjTranspose hle
  obtain ⟨hlogb_int, hlogb_eq⟩ := integral_logb_re_det_mul_conjTranspose hle
  let F : ℝ → Matrix (Fin nR) (Fin nT) ℂ → ℝ := fun snr G ↦
    mimoInstCapacity (α snr • (G * Gᴴ)) - Real.logb 2 (Complex.re (α snr • (G * Gᴴ)).det)
  let bound : Matrix (Fin nR) (Fin nT) ℂ → ℝ := fun G ↦
    mimoInstCapacity (G * Gᴴ) - Real.logb 2 (Complex.re (G * Gᴴ).det)
  have hbound_int : Integrable bound (complexGaussianMatrixMeasure nR nT) := by
    have h1 : Integrable (fun G : Matrix (Fin nR) (Fin nT) ℂ ↦ mimoInstCapacity (G * Gᴴ))
        (complexGaussianMatrixMeasure nR nT) := by
      convert integrable_mimoInstCapacity nR nT zero_le_one (Nat.cast_nonneg nT) using 1
      ext G; rw [mul_one, div_self (Nat.cast_ne_zero.mpr hnT.ne'), one_smul]
    exact h1.sub hlogb_int
  have hF_meas : ∀ᶠ snr in Filter.atTop,
      AEStronglyMeasurable (F snr) (complexGaussianMatrixMeasure nR nT) := by
    refine Filter.Eventually.of_forall fun snr ↦ Measurable.aestronglyMeasurable ?_
    simp_rw [F, mimoInstCapacity_def, Real.logb]
    exact ((Real.measurable_log.comp (by fun_prop)).div_const (Real.log 2)).sub
      ((Real.measurable_log.comp (by fun_prop)).div_const (Real.log 2))
  have hα_lim : Filter.Tendsto α Filter.atTop Filter.atTop :=
    (Filter.Tendsto.atTop_mul_const hξ Filter.tendsto_id).atTop_div_const (Nat.cast_pos.mpr hnT)
  have hα_ge_one : ∀ᶠ snr in Filter.atTop, 1 ≤ α snr := hα_lim (Filter.mem_atTop 1)
  have hF_bound : ∀ᶠ snr in Filter.atTop,
      ∀ᵐ G ∂complexGaussianMatrixMeasure nR nT, ‖F snr G‖ ≤ bound G := by
    filter_upwards [hα_ge_one] with snr hsnr
    have hα_pos : 0 < α snr := lt_of_lt_of_le zero_lt_one hsnr
    filter_upwards [hae_pos] with G hG
    have hW : (G * Gᴴ).PosSemidef := posSemidef_mul_conjTranspose G
    have hlam_pos := eigenvalues_pos_of_posSemidef hW hG
    have hF_eq := logb_one_add_smul_sub_logb_smul_eq hW hlam_pos hα_pos
    have hb_eq : bound G =
        ∑ i : Fin nR, Real.logb 2 (1 + (hW.isHermitian.eigenvalues i)⁻¹) := by
      have h := logb_one_add_smul_sub_logb_smul_eq hW hlam_pos zero_lt_one
      simpa [bound] using h
    have hF_nonneg : 0 ≤ F snr G := by
      change 0 ≤ mimoInstCapacity (α snr • (G * Gᴴ)) -
        Real.logb 2 (Complex.re (α snr • (G * Gᴴ)).det)
      rw [hF_eq]
      exact Finset.sum_nonneg fun i _ ↦
        Real.logb_nonneg one_lt_two (by linarith [inv_pos.mpr (mul_pos hα_pos (hlam_pos i))])
    rw [Real.norm_of_nonneg hF_nonneg]
    change mimoInstCapacity (α snr • (G * Gᴴ)) -
        Real.logb 2 (Complex.re (α snr • (G * Gᴴ)).det) ≤ bound G
    rw [hF_eq, hb_eq]
    refine Finset.sum_le_sum fun i _ ↦ Real.logb_le_logb_of_le one_lt_two
      (by linarith [inv_pos.mpr (mul_pos hα_pos (hlam_pos i))]) ?_
    linarith [inv_anti₀ (hlam_pos i) (le_mul_of_one_le_left (hW.eigenvalues_nonneg i) hsnr)]
  have hF_lim : ∀ᵐ G ∂complexGaussianMatrixMeasure nR nT,
      Filter.Tendsto (fun snr ↦ F snr G) Filter.atTop (nhds 0) := by
    filter_upwards [hae_pos] with G hG
    have hW : (G * Gᴴ).PosSemidef := posSemidef_mul_conjTranspose G
    have hlam_pos := eigenvalues_pos_of_posSemidef hW hG
    have hev_eq : ∀ᶠ snr in Filter.atTop,
        F snr G = ∑ i : Fin nR, Real.logb 2 (1 + (α snr * hW.isHermitian.eigenvalues i)⁻¹) := by
      filter_upwards [hα_ge_one] with snr hsnr
      exact logb_one_add_smul_sub_logb_smul_eq hW hlam_pos (lt_of_lt_of_le zero_lt_one hsnr)
    rw [Filter.tendsto_congr' hev_eq]
    have hsum : ∀ s : Finset (Fin nR), Filter.Tendsto
        (fun snr ↦ ∑ i ∈ s, Real.logb 2 (1 + (α snr * hW.isHermitian.eigenvalues i)⁻¹))
        Filter.atTop (nhds 0) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert i s his ih =>
        have hterm : Filter.Tendsto
            (fun snr ↦ Real.logb 2 (1 + (α snr * hW.isHermitian.eigenvalues i)⁻¹))
            Filter.atTop (nhds 0) := by
          have h1 : Filter.Tendsto (fun snr ↦ (1 : ℝ) + (α snr * hW.isHermitian.eigenvalues i)⁻¹)
              Filter.atTop (nhds (1 + 0)) :=
            tendsto_const_nhds.add
              (tendsto_inv_atTop_zero.comp (hα_lim.atTop_mul_const (hlam_pos i)))
          rw [add_zero] at h1
          simpa only [Function.comp_def, Real.logb_one] using
            (Real.continuousAt_logb (b := 2) (x := 1) one_ne_zero).tendsto.comp h1
        rw [← zero_add (0 : ℝ)]
        exact Filter.Tendsto.congr (fun snr ↦ (Finset.sum_insert his).symm) (hterm.add ih)
    exact hsum Finset.univ
  have hdom_lim := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    bound hF_meas hF_bound hbound_int hF_lim
  have hev_sub : ∀ᶠ snr in Filter.atTop,
      mimoErgodicCapacity nR nT ξ snr -
        ((nR : ℝ) * Real.logb 2 (snr / nT) + mimoHighSNRChiSqSum nR nT) =
      (∫ G, F snr G ∂complexGaussianMatrixMeasure nR nT) + (nR : ℝ) * Real.logb 2 (ξ / 2) := by
    filter_upwards [hα_ge_one] with snr hsnr
    have hα_pos : 0 < α snr := lt_of_lt_of_le zero_lt_one hsnr
    have hsnr_pos : 0 < snr := by
      by_contra h
      have hα0 : α snr ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hξ.le) (Nat.cast_nonneg nT)
      linarith
    have hcap_int : Integrable (fun G : Matrix (Fin nR) (Fin nT) ℂ ↦
        mimoInstCapacity (α snr • (G * Gᴴ))) (complexGaussianMatrixMeasure nR nT) :=
      integrable_mimoInstCapacity nR nT hξ.le hsnr_pos.le
    have hdet_eq : (fun G : Matrix (Fin nR) (Fin nT) ℂ ↦
        Real.logb 2 (Complex.re (α snr • (G * Gᴴ)).det)) =ᵐ[complexGaussianMatrixMeasure nR nT]
        fun G ↦ (nR : ℝ) * Real.logb 2 (α snr) + Real.logb 2 (Complex.re (G * Gᴴ).det) := by
      filter_upwards [hae_pos] with G hG
      have hsm : (α snr • (G * Gᴴ)).det = (α snr : ℂ) ^ nR * (G * Gᴴ).det := by
        rw [show α snr • (G * Gᴴ) = (α snr : ℂ) • (G * Gᴴ) by ext i j; simp [Complex.real_smul],
          Matrix.det_smul, Fintype.card_fin]
      rw [hsm, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
        Real.logb_mul (pow_pos hα_pos nR).ne' hG.ne', Real.logb_pow]
    have hdet_int : Integrable (fun G : Matrix (Fin nR) (Fin nT) ℂ ↦
        Real.logb 2 (Complex.re (α snr • (G * Gᴴ)).det)) (complexGaussianMatrixMeasure nR nT) :=
      ((integrable_const _).add hlogb_int).congr hdet_eq.symm
    have hint_det : ∫ G : Matrix (Fin nR) (Fin nT) ℂ,
        Real.logb 2 (Complex.re (α snr • (G * Gᴴ)).det) ∂complexGaussianMatrixMeasure nR nT =
        (nR : ℝ) * Real.logb 2 (snr / nT) + mimoHighSNRChiSqSum nR nT +
          (nR : ℝ) * Real.logb 2 (ξ / 2) := by
      rw [integral_congr_ae hdet_eq, integral_add (integrable_const _) hlogb_int,
        integral_const, probReal_univ, one_smul, hlogb_eq]
      have hα_split : Real.logb 2 (α snr) = Real.logb 2 (snr / nT) + Real.logb 2 ξ := by
        rw [show α snr = (snr / nT) * ξ by dsimp [α]; ring]
        exact Real.logb_mul (div_pos hsnr_pos (Nat.cast_pos.mpr hnT)).ne' hξ.ne'
      have hξ_split : Real.logb 2 (ξ / 2) = Real.logb 2 ξ - 1 := by
        rw [Real.logb_div hξ.ne' two_ne_zero, Real.logb_self_eq_one one_lt_two]
      rw [hα_split, hξ_split]; ring
    rw [mimoErgodicCapacity_def]; simp_rw [F]; rw [integral_sub hcap_int hdet_int, hint_det]; ring
  rw [Filter.tendsto_congr' hev_sub]
  simpa using hdom_lim.add_const ((nR : ℝ) * Real.logb 2 (ξ / 2))

/-- Exact high-SNR asymptotic limit of ergodic MIMO capacity: for `0 < nR`, `0 < nT`, and
`0 < ξ`,
`mimoErgodicCapacity nR nT ξ snr - (min nT nR * Real.logb 2 (snr / nT) +`
`mimoHighSNRChiSqSum nR nT) → min nT nR * Real.logb 2 (ξ / 2)` as `snr → atTop`. -/
theorem tendsto_mimoErgodicCapacity_sub_logb {nR nT : ℕ} {ξ : ℝ}
    (hnR : 0 < nR) (hnT : 0 < nT) (hξ : 0 < ξ) :
    Filter.Tendsto
      (fun snr : ℝ ↦ mimoErgodicCapacity nR nT ξ snr -
        (((min nT nR : ℕ) : ℝ) * Real.logb 2 (snr / nT) + mimoHighSNRChiSqSum nR nT))
      Filter.atTop (nhds (((min nT nR : ℕ) : ℝ) * Real.logb 2 (ξ / 2))) := by
  rcases le_total nR nT with hle | hle
  · exact tendsto_mimoErgodicCapacity_sub_logb_of_le hle hnT hξ
  · let ξ' : ℝ := (nR : ℝ) / nT * ξ
    have hξ' : 0 < ξ' := by positivity
    have hsymm (snr : ℝ) : mimoErgodicCapacity nR nT ξ snr = mimoErgodicCapacity nT nR ξ' snr := by
      rw [mimoErgodicCapacity_def, mimoErgodicCapacity_def,
        ← map_conjTranspose_complexGaussianMatrixMeasure nR nT]
      change ∫ G : Matrix (Fin nR) (Fin nT) ℂ, mimoInstCapacity (((snr * ξ) / nT) • (G * Gᴴ))
          ∂complexGaussianMatrixMeasure nR nT =
        ∫ G : Matrix (Fin nT) (Fin nR) ℂ,
          (fun M : Matrix (Fin nT) (Fin nR) ℂ ↦ mimoInstCapacity (((snr * ξ') / nR) • (M * Mᴴ))) G
          ∂((complexGaussianMatrixMeasure nR nT).map Matrix.conjTranspose)
      have hmeas_cap : Measurable (fun M : Matrix (Fin nT) (Fin nR) ℂ ↦
          mimoInstCapacity (((snr * ξ') / nR) • (M * Mᴴ))) := by
        simp_rw [mimoInstCapacity_def, Real.logb]
        exact (Real.measurable_log.comp (by fun_prop)).div_const (Real.log 2)
      rw [integral_map (continuous_conjTranspose nR nT).measurable.aemeasurable
        hmeas_cap.aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun G ↦ ?_)
      have hscale : (snr * ξ') / nR = (snr * ξ) / nT := by
        dsimp [ξ']; field_simp [Nat.cast_ne_zero.mpr hnR.ne', Nat.cast_ne_zero.mpr hnT.ne']
      dsimp only
      rw [hscale, Matrix.conjTranspose_conjTranspose, mimoInstCapacity_smul_mul_conjTranspose]
    have hlim := tendsto_mimoErgodicCapacity_sub_logb_of_le hle hnR hξ'
    have heq : ∀ᶠ snr in Filter.atTop,
        mimoErgodicCapacity nR nT ξ snr -
          (((min nT nR : ℕ) : ℝ) * Real.logb 2 (snr / nT) + mimoHighSNRChiSqSum nR nT) =
        (mimoErgodicCapacity nT nR ξ' snr -
          (((min nR nT : ℕ) : ℝ) * Real.logb 2 (snr / nR) + mimoHighSNRChiSqSum nT nR)) -
          (((min nR nT : ℕ) : ℝ) * Real.logb 2 ((nR : ℝ) / nT)) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with snr hsnr
      rw [hsymm snr, min_comm nT nR, mimoHighSNRChiSqSum_comm nR nT]
      have hlog : Real.logb 2 (snr / nT) =
          Real.logb 2 (snr / nR) + Real.logb 2 ((nR : ℝ) / nT) := by
        rw [← Real.logb_mul (div_pos hsnr (Nat.cast_pos.mpr hnR)).ne'
          (div_pos (Nat.cast_pos.mpr hnR) (Nat.cast_pos.mpr hnT)).ne']
        congr 1; field_simp [Nat.cast_ne_zero.mpr hnR.ne']
      rw [hlog]; ring
    rw [Filter.tendsto_congr' heq]
    have htarget :
        ((min nR nT : ℕ) : ℝ) * Real.logb 2 (ξ' / 2) -
          ((min nR nT : ℕ) : ℝ) * Real.logb 2 ((nR : ℝ) / nT) =
          ((min nT nR : ℕ) : ℝ) * Real.logb 2 (ξ / 2) := by
      rw [min_comm nT nR, ← mul_sub, ← Real.logb_div (half_pos hξ').ne'
        (div_pos (Nat.cast_pos.mpr hnR) (Nat.cast_pos.mpr hnT)).ne']
      congr 2; dsimp [ξ']
      field_simp [Nat.cast_ne_zero.mpr hnR.ne', Nat.cast_ne_zero.mpr hnT.ne']
    rw [← htarget]
    exact hlim.sub_const (((min nR nT : ℕ) : ℝ) * Real.logb 2 ((nR : ℝ) / nT))

/-- High-SNR Big-O asymptotic expansion of ergodic MIMO capacity:
`mimoErgodicCapacity nR nT ξ snr - (min nT nR * Real.logb 2 (snr / nT) +`
`mimoHighSNRChiSqSum nR nT) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))`. -/
theorem isBigO_mimoErgodicCapacity_highSNR {nR nT : ℕ} {ξ : ℝ}
    (hnR : 0 < nR) (hnT : 0 < nT) (hξ : 0 < ξ) :
    (fun snr : ℝ ↦ mimoErgodicCapacity nR nT ξ snr -
      (((min nT nR : ℕ) : ℝ) * Real.logb 2 (snr / nT) + mimoHighSNRChiSqSum nR nT))
      =O[Filter.atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
  (tendsto_mimoErgodicCapacity_sub_logb hnR hnT hξ).isBigO_one ℝ

end PaperLib.InformationTheory
