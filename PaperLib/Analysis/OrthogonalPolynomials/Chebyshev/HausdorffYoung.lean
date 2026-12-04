module

public import TauCeti.Analysis.InnerProductSpace.L2.Product
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Parseval

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Cosine.Transfer
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Integral.RieszPotential
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Univariate Chebyshev Hausdorff–Young and Hardy–Littlewood–Sobolev Inequalities

This module develops the bivariate tensor Chebyshev Hilbert basis infrastructure and the two
univariate harmonic-analytic `L^q(measureT)` embeddings (`2 ≤ q < ∞`) for expansions in the
orthonormal Chebyshev polynomials of the first kind:

1. **Bivariate tensor Chebyshev Hilbert basis and Fourier–Chebyshev coefficients**:
   `PaperLib.MeasureTheory.bivarChebyshevBasis` and `PaperLib.MeasureTheory.bivarChebyshevCoeff`,
   together with linearity, orthonormal coordinate evaluation, integral representation, Parseval's
   identity, and `L²` series reconstruction.
2. **Univariate Chebyshev Hausdorff–Young inequality**: complex Riesz–Thorin interpolation of the
   Chebyshev synthesis operator between `ℓ¹ → L^∞` (norm `√(2 / π)`) and `ℓ² → L²` (norm `1`).
3. **Univariate Chebyshev Hardy–Littlewood–Sobolev inequality**: fractional Riesz-potential
   domination on the angular interval `(0, π]` via Abel summation by parts, bounding `L^q` norms by
   weighted `ℓ²` norms with clamped frequency weights `(max 1 k) ^ (1 - 2 / q)`.

## Main definitions

* `PaperLib.MeasureTheory.bivarChebyshevBasis`: tensor product Hilbert basis of
  `L²(measureT × measureT)`.
* `PaperLib.MeasureTheory.bivarChebyshevCoeff`: bivariate Fourier–Chebyshev coefficients.

## Main results

* Bivariate basis and coefficients: `PaperLib.MeasureTheory.bivarChebyshevBasis_def`,
  `PaperLib.MeasureTheory.bivarChebyshevBasis_apply`,
  `PaperLib.MeasureTheory.coeFn_bivarChebyshevBasis`,
  `PaperLib.MeasureTheory.bivarChebyshevCoeff_def`,
  `PaperLib.MeasureTheory.bivarChebyshevCoeff_basis`,
  `PaperLib.MeasureTheory.bivarChebyshevCoeff_eq_integral`,
  `PaperLib.MeasureTheory.summable_sq_bivarChebyshevCoeff`,
  `PaperLib.MeasureTheory.tsum_sq_bivarChebyshevCoeff`,
  `PaperLib.MeasureTheory.hasSum_bivarChebyshevBasis`.
* Univariate Hausdorff–Young: `PaperLib.MeasureTheory.eLpNorm_sum_normalizedChebyshevT_le`,
  `PaperLib.MeasureTheory.eLpNorm_univarChebyshev_hausdorffYoung`.
* Univariate Hardy–Littlewood–Sobolev:
  `PaperLib.MeasureTheory.exists_eLpNorm_sum_normalizedChebyshevT_hls`,
  `PaperLib.MeasureTheory.exists_eLpNorm_univarChebyshev_hls`.

## References

* Elliott H. Lieb and Michael Loss, *Analysis*, Graduate Studies in Mathematics 14, AMS, 2001,
  DOI `10.1090/gsm/014`.
* Loukas Grafakos, *Classical Fourier Analysis*, Springer, 2014,
  DOI `10.1007/978-1-4939-1194-3`.
* Wenjie Liu, Li-Lian Wang, and Huiyuan Li, *Optimal error estimates for Chebyshev approximations
  of functions with limited regularity in fractional Sobolev-type spaces*, Math. Comp. 88 (2019),
  no. 320, 2857–2895, DOI `10.1090/mcom/3456`.
* Bernard Russo, *On the Hausdorff-Young theorem for integral operators*, Pacific J. Math. 68
  (1977), no. 1, 241–253, DOI `10.2140/pjm.1977.68.241`.
-/

public section

open Filter _root_.MeasureTheory Polynomial Polynomial.Chebyshev Set TauCeti
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Bivariate Tensor Chebyshev Hilbert Basis & Coefficients -/

/-- Orthonormal Hilbert basis of `L²(measureT × measureT)` formed by tensor products of univariate
normalized Chebyshev polynomials of the first kind. -/
noncomputable def bivarChebyshevBasis :
    HilbertBasis (ℕ × ℕ) ℝ (Lp ℝ 2 (measureT.prod measureT)) :=
  HilbertBasis.prod (chebyshevTHilbertBasis ℝ) (chebyshevTHilbertBasis ℝ)

/-- Defining equation for `PaperLib.MeasureTheory.bivarChebyshevBasis`. -/
theorem bivarChebyshevBasis_def :
    bivarChebyshevBasis =
      HilbertBasis.prod (chebyshevTHilbertBasis ℝ) (chebyshevTHilbertBasis ℝ) := by
  rfl

/-- Evaluation of `PaperLib.MeasureTheory.bivarChebyshevBasis` on `(i, j)` as the tensor product
`Lp.prodMul`. -/
theorem bivarChebyshevBasis_apply (ij : ℕ × ℕ) :
    bivarChebyshevBasis ij =
      Lp.prodMul (normalizedChebyshevTLp ℝ ij.1) (normalizedChebyshevTLp ℝ ij.2) := by
  simp [bivarChebyshevBasis_def]

/-- Almost-everywhere pointwise evaluation of the `(i, j)` bivariate Chebyshev basis element as the
tensor product `normalizedChebyshevT i p.1 * normalizedChebyshevT j p.2`. -/
theorem coeFn_bivarChebyshevBasis (ij : ℕ × ℕ) :
    ⇑(bivarChebyshevBasis ij) =ᵐ[measureT.prod measureT]
      fun p : ℝ × ℝ ↦ normalizedChebyshevT ij.1 p.1 * normalizedChebyshevT ij.2 p.2 := by
  rw [bivarChebyshevBasis_apply]
  filter_upwards [Lp.coeFn_prodMul (normalizedChebyshevTLp ℝ ij.1) (normalizedChebyshevTLp ℝ ij.2),
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
      (coeFn_normalizedChebyshevTLp (𝕜 := ℝ) ij.1),
    Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
      (coeFn_normalizedChebyshevTLp (𝕜 := ℝ) ij.2)] with p hp h1 h2
  simp [hp, h1, h2]

/-- Fourier–Chebyshev coefficient `⟨T_{k, l}, g⟩` of `g ∈ L²(measureT × measureT)` with respect to
the bivariate tensor Chebyshev Hilbert basis. -/
noncomputable def bivarChebyshevCoeff (g : Lp ℝ 2 (measureT.prod measureT)) (kl : ℕ × ℕ) : ℝ :=
  bivarChebyshevBasis.repr g kl

/-- Defining equation for `PaperLib.MeasureTheory.bivarChebyshevCoeff`. -/
theorem bivarChebyshevCoeff_def (g : Lp ℝ 2 (measureT.prod measureT)) (kl : ℕ × ℕ) :
    bivarChebyshevCoeff g kl = bivarChebyshevBasis.repr g kl := by
  rfl

@[simp, grind =]
theorem bivarChebyshevCoeff_zero (kl : ℕ × ℕ) :
    bivarChebyshevCoeff 0 kl = 0 := by
  simp [bivarChebyshevCoeff_def]

@[simp, grind =]
theorem bivarChebyshevCoeff_add (g₁ g₂ : Lp ℝ 2 (measureT.prod measureT)) (kl : ℕ × ℕ) :
    bivarChebyshevCoeff (g₁ + g₂) kl =
      bivarChebyshevCoeff g₁ kl + bivarChebyshevCoeff g₂ kl := by
  simp [bivarChebyshevCoeff_def]

@[simp, grind =]
theorem bivarChebyshevCoeff_sub (g₁ g₂ : Lp ℝ 2 (measureT.prod measureT)) (kl : ℕ × ℕ) :
    bivarChebyshevCoeff (g₁ - g₂) kl =
      bivarChebyshevCoeff g₁ kl - bivarChebyshevCoeff g₂ kl := by
  simp [bivarChebyshevCoeff_def]

@[simp, grind =]
theorem bivarChebyshevCoeff_neg (g : Lp ℝ 2 (measureT.prod measureT)) (kl : ℕ × ℕ) :
    bivarChebyshevCoeff (-g) kl = -bivarChebyshevCoeff g kl := by
  simp [bivarChebyshevCoeff_def]

@[simp, grind =]
theorem bivarChebyshevCoeff_smul (c : ℝ) (g : Lp ℝ 2 (measureT.prod measureT)) (kl : ℕ × ℕ) :
    bivarChebyshevCoeff (c • g) kl = c * bivarChebyshevCoeff g kl := by
  simp [bivarChebyshevCoeff_def]

@[simp, grind =]
theorem bivarChebyshevCoeff_basis (ij kl : ℕ × ℕ) :
    bivarChebyshevCoeff (bivarChebyshevBasis ij) kl = if ij = kl then 1 else 0 := by
  rw [bivarChebyshevCoeff_def, bivarChebyshevBasis.repr_apply_apply,
    orthonormal_iff_ite.mp bivarChebyshevBasis.orthonormal kl ij]
  by_cases h : ij = kl <;> simp [h, eq_comm]

/-- Integral representation of the `(k, l)` bivariate Fourier–Chebyshev coefficient against
`measureT × measureT`. -/
theorem bivarChebyshevCoeff_eq_integral (g : Lp ℝ 2 (measureT.prod measureT)) (kl : ℕ × ℕ) :
    bivarChebyshevCoeff g kl =
      ∫ p : ℝ × ℝ, g p * (normalizedChebyshevT kl.1 p.1 * normalizedChebyshevT kl.2 p.2)
        ∂(measureT.prod measureT) := by
  rw [bivarChebyshevCoeff_def, bivarChebyshevBasis.repr_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_bivarChebyshevBasis kl] with p hp
  rw [hp, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]

/-- Square-summability of the bivariate Fourier–Chebyshev coefficients of any
`g ∈ L²(measureT × measureT)`. -/
theorem summable_sq_bivarChebyshevCoeff (g : Lp ℝ 2 (measureT.prod measureT)) :
    Summable fun kl : ℕ × ℕ ↦ (bivarChebyshevCoeff g kl) ^ 2 := by
  have h := bivarChebyshevBasis.summable_norm_sq_inner g
  refine h.congr fun kl ↦ ?_
  rw [bivarChebyshevCoeff_def, bivarChebyshevBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs]

/-- Parseval's identity for the bivariate Chebyshev Hilbert basis on `L²(measureT × measureT)`. -/
theorem tsum_sq_bivarChebyshevCoeff (g : Lp ℝ 2 (measureT.prod measureT)) :
    (∑' kl : ℕ × ℕ, (bivarChebyshevCoeff g kl) ^ 2) = ‖g‖ ^ 2 := by
  rw [← bivarChebyshevBasis.tsum_norm_sq_inner g]
  refine tsum_congr fun kl ↦ ?_
  rw [bivarChebyshevCoeff_def, bivarChebyshevBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs]

/-- Unconditional `L²(measureT × measureT)` expansion of `g` in the bivariate Chebyshev Hilbert
basis. -/
theorem hasSum_bivarChebyshevBasis (g : Lp ℝ 2 (measureT.prod measureT)) :
    HasSum (fun kl : ℕ × ℕ ↦ bivarChebyshevCoeff g kl • bivarChebyshevBasis kl) g := by
  simpa [bivarChebyshevCoeff_def] using bivarChebyshevBasis.hasSum_repr g

/-! ### 2. Univariate Chebyshev Hausdorff–Young Inequality (`2 ≤ q < ∞`) -/

private lemma abs_normalizedChebyshevT_le_of_mem_Icc (k : ℕ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    |normalizedChebyshevT k t| ≤ Real.sqrt (2 / Real.pi) := by
  have hcos : (T ℝ k).eval t = Real.cos ((k : ℝ) * Real.arccos t) := by
    have h := eval_T_real_cos_eq_chebyshevCosine k (Real.arccos t)
    rw [chebyshevCosine_def, Real.cos_arccos ht.1 ht.2] at h
    exact h
  rw [normalizedChebyshevT_def, abs_div, hcos, abs_of_nonneg (Real.sqrt_nonneg _)]
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [Nat.cast_zero, zero_mul, Real.cos_zero, abs_one, chebyshevTNormSq_zero]
    rw [one_div, ← Real.sqrt_inv]
    refine Real.sqrt_le_sqrt ?_
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by norm_num) Real.pi_pos.le
  · rw [chebyshevTNormSq_of_ne_zero hk, Real.sqrt_div Real.pi_pos.le, div_div_eq_mul_div,
      mul_div_assoc, ← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)

private lemma coeFn_sum_chebyshevBasis {𝕜 : Type*} [RCLike 𝕜] (s : Finset ℕ) (a : ℕ → 𝕜) :
    ⇑(∑ k ∈ s, a k • chebyshevTHilbertBasis 𝕜 k) =ᵐ[measureT]
      fun t : ℝ ↦ ∑ k ∈ s, a k * (algebraMap ℝ 𝕜) (normalizedChebyshevT k t) := by
  have hsum := Lp.coeFn_finsetSum s (fun k ↦ a k • chebyshevTHilbertBasis 𝕜 k)
  have hterm : ∀ k : ℕ, ⇑(a k • chebyshevTHilbertBasis 𝕜 k) =ᵐ[measureT]
      fun t : ℝ ↦ a k * (algebraMap ℝ 𝕜) (normalizedChebyshevT k t) := fun k ↦ by
    rw [coe_chebyshevTHilbertBasis]
    filter_upwards [Lp.coeFn_smul (a k) (normalizedChebyshevTLp 𝕜 k),
      coeFn_normalizedChebyshevTLp (𝕜 := 𝕜) k] with t hsm hn
    rw [hsm, Pi.smul_apply, smul_eq_mul, hn]
  have hall : ∀ᵐ t ∂measureT, ∀ k ∈ s,
      (a k • chebyshevTHilbertBasis 𝕜 k) t =
        a k * (algebraMap ℝ 𝕜) (normalizedChebyshevT k t) :=
    (eventually_all_finset s).2 fun k _ ↦ hterm k
  filter_upwards [hsum, hall] with t ht hk
  rw [ht, Finset.sum_apply]
  exact Finset.sum_congr rfl hk

/-- Linear isometry identifying `Lp ℂ 2 (Measure.count : Measure ℕ)` with `lp (fun _ : ℕ ↦ ℂ) 2`. -/
private noncomputable def countL2ToSeq :
    Lp ℂ 2 (Measure.count : Measure ℕ) →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun c := ⟨⇑c, (memℓp_iff_eLpNorm_count_lt_top two_ne_zero).2 (Lp.memLp c).eLpNorm_lt_top⟩
  map_add' c₁ c₂ := by ext k; exact Measure.ae_count_iff.mp (Lp.coeFn_add c₁ c₂) k
  map_smul' z c := by ext k; exact Measure.ae_count_iff.mp (Lp.coeFn_smul z c) k
  norm_map' c := by
    set s : lp (fun _ : ℕ ↦ ℂ) 2 :=
      ⟨⇑c, (memℓp_iff_eLpNorm_count_lt_top two_ne_zero).2 (Lp.memLp c).eLpNorm_lt_top⟩
    have he : ‖s‖ₑ = ‖c‖ₑ := by rw [← lp.eLpNorm_count s, Lp.eNorm_def]
    exact (toReal_eNorm s) ▸ (toReal_eNorm c) ▸ congrArg ENNReal.toReal he

/-- Complex Chebyshev synthesis operator `c ↦ ∑' k, c k • chebyshevTHilbertBasis ℂ k`. -/
private noncomputable def chebyshevSynthesisCLM :
    Lp ℂ 2 (Measure.count : Measure ℕ) →L[ℂ] Lp ℂ 2 measureT :=
  ((chebyshevTHilbertBasis ℂ).repr.symm.toLinearIsometry.comp countL2ToSeq).toContinuousLinearMap

private lemma norm_chebyshevSynthesisCLM_le : ‖chebyshevSynthesisCLM‖ ≤ (1 : ℝ≥0) :=
  LinearIsometry.norm_toContinuousLinearMap_le _

private lemma eLpNorm_chebyshevSynthesisCLM_top_le (c : Lp ℂ 2 (Measure.count : Measure ℕ)) :
    eLpNorm (chebyshevSynthesisCLM c) ∞ measureT ≤
      ENNReal.ofReal (Real.sqrt (2 / Real.pi)) * eLpNorm c 1 Measure.count := by
  set M₀ : ℝ≥0 := ⟨Real.sqrt (2 / Real.pi), Real.sqrt_nonneg _⟩
  have hM₀ : (M₀ : ℝ≥0∞) = ENNReal.ofReal (Real.sqrt (2 / Real.pi)) :=
    ENNReal.ofReal_coe_nnreal.symm
  rw [← hM₀]
  set P : ℕ → Lp ℂ 2 measureT := fun N ↦
    ∑ k ∈ Finset.range N, (c k) • chebyshevTHilbertBasis ℂ k
  have hhas : HasSum (fun k : ℕ ↦ (c k) • chebyshevTHilbertBasis ℂ k)
      (chebyshevSynthesisCLM c) := by
    simpa [chebyshevSynthesisCLM, countL2ToSeq] using
      (chebyshevTHilbertBasis ℂ).hasSum_repr_symm (countL2ToSeq c)
  refine eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall fun N ↦ ?_)
    (tendstoInMeasure_of_tendsto_Lp hhas.tendsto_sum_nat) (fun N ↦ Lp.aestronglyMeasurable (P N))
  have haesm : AEStronglyMeasurable
      (fun t : ℝ ↦ ∑ k ∈ Finset.range N, c k * (algebraMap ℝ ℂ) (normalizedChebyshevT k t))
      measureT :=
    Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦
      (Continuous.const_mul (Complex.continuous_ofReal.comp (continuous_normalizedChebyshevT k))
        (c k)).aestronglyMeasurable
  rw [eLpNorm_congr_ae (coeFn_sum_chebyshevBasis (Finset.range N) c), eLpNorm_exponent_top haesm]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  filter_upwards [ae_mem_Icc_measureT] with t ht
  calc
    ‖∑ k ∈ Finset.range N, c k * (algebraMap ℝ ℂ) (normalizedChebyshevT k t)‖ₑ ≤
        ∑ k ∈ Finset.range N, ‖c k * (algebraMap ℝ ℂ) (normalizedChebyshevT k t)‖ₑ :=
      eNorm_sum_le (Finset.range N) _
    _ ≤ ∑ k ∈ Finset.range N, (M₀ : ℝ≥0∞) * ‖c k‖ₑ := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [eNorm_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ bot_le
      rw [← ofReal_norm, hM₀, RCLike.norm_ofReal]
      exact ENNReal.ofReal_le_ofReal (abs_normalizedChebyshevT_le_of_mem_Icc k ht)
    _ = (M₀ : ℝ≥0∞) * ∑ k ∈ Finset.range N, ‖c k‖ₑ := (Finset.mul_sum _ _ _).symm
    _ ≤ (M₀ : ℝ≥0∞) * ∑' k : ℕ, ‖c k‖ₑ := by gcongr; exact sum_le_tsum (Finset.range N)
    _ = (M₀ : ℝ≥0∞) * eLpNorm c 1 Measure.count := by
      rw [eLpNorm_count_eq_tsum one_ne_zero ENNReal.one_ne_top]
      simp

/-- **Univariate Chebyshev Hausdorff–Young inequality on finite sums**: for `2 ≤ q`, the
`L^q(measureT)` norm of a finite linear combination of normalized Chebyshev modes is bounded by
`(√(2 / π)) ^ (1 - 2 / q)` times the conjugate `ℓ^{q / (q - 1)}` norm of its coefficients. -/
theorem eLpNorm_sum_normalizedChebyshevT_le {q : ℝ} (hq : 2 ≤ q) (s : Finset ℕ) (a : ℕ → ℝ) :
    eLpNorm (fun t ↦ ∑ k ∈ s, a k * normalizedChebyshevT k t) (ENNReal.ofReal q) measureT ≤
      ENNReal.ofReal ((Real.sqrt (2 / Real.pi)) ^ (1 - 2 / q)) *
        (∑ k ∈ s, ENNReal.ofReal (|a k| ^ (q / (q - 1)))) ^ ((q - 1) / q) := by
  classical
  have hq_pos : 0 < q := by linarith
  have hq1 : 1 < q := by linarith
  have hq_sub : 0 < q - 1 := sub_pos.mpr hq1
  set q_enn : ℝ≥0∞ := ENNReal.ofReal q
  have hq_ge_two : 2 ≤ q_enn := by simpa [q_enn] using ENNReal.ofReal_le_ofReal hq
  set p_enn : ℝ≥0∞ := q_enn.conjExponent
  let _ : p_enn.HolderConjugate q_enn :=
    (ENNReal.HolderConjugate.conjExponent (one_le_two.trans hq_ge_two)).symm
  have hp_eq : p_enn = ENNReal.ofReal (q / (q - 1)) := by
    have hconj : Real.HolderConjugate (q / (q - 1)) q := by
      rw [Real.holderConjugate_iff]
      refine ⟨by rw [lt_div_iff₀ hq_sub]; linarith, ?_⟩
      field_simp [hq_pos.ne', hq_sub.ne']
      ring
    have henn : (ENNReal.ofReal (q / (q - 1))).HolderConjugate q_enn := by
      rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos (div_pos hq_pos hq_sub),
        ← ENNReal.ofReal_inv_of_pos hq_pos, ← ENNReal.ofReal_add (by positivity) (by positivity),
        hconj.inv_add_inv_eq_one, ENNReal.ofReal_one]
    exact ENNReal.HolderTriple.unique_of_ne_zero q_enn p_enn (ENNReal.ofReal (q / (q - 1)))
      one_ne_zero
  set c : ℕ → ℂ := fun k ↦ if k ∈ s then (a k : ℂ) else 0
  have hfin_c (r : ℝ≥0∞) : MemLp c r Measure.count := by
    rw [memLp_iff]
    rcases eq_or_ne r 0 with rfl | hr0
    · simp [eLpNorm_exponent_zero (Measurable.of_discrete.aestronglyMeasurable)]
    rcases eq_or_ne r ∞ with rfl | hrtop
    · rw [eLpNorm_count_top]
      have hb : ∀ k : ℕ, ‖c k‖ₑ ≤ ∑ j ∈ s, ‖(a j : ℂ)‖ₑ := fun k ↦ by
        by_cases hks : k ∈ s
        · simp only [c, hks, ↓reduceIte]
          exact Finset.single_le_sum (fun j _ ↦ show (0 : ℝ≥0∞) ≤ ‖(a j : ℂ)‖ₑ from bot_le) hks
        · simp [c, hks]
      exact (iSup_le hb).trans_lt (ENNReal.sum_lt_top.2 fun _ _ ↦ eNorm_lt_top)
    · have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
      rw [eLpNorm_count_eq_tsum hr0 hrtop,
        tsum_eq_sum fun k hk ↦ by
          have hns : k ∉ s := fun h ↦ hk (Finset.mem_coe.2 h)
          simp [c, hns, ENNReal.zero_rpow_of_pos hrpos]]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (ENNReal.sum_lt_top.2 fun _ _ ↦ ENNReal.rpow_lt_top_of_nonneg hrpos.le eNorm_lt_top.ne).ne
  set cLp : Lp ℂ 2 (Measure.count : Measure ℕ) := (hfin_c 2).toLp c
  have hcLp_coe : ⇑cLp = c := funext (Measure.ae_count_iff.mp ((hfin_c 2).coeFn_toLp))
  have hTc : ⇑(chebyshevSynthesisCLM cLp) =ᵐ[measureT]
      fun t : ℝ ↦ ((∑ k ∈ s, a k * normalizedChebyshevT k t : ℝ) : ℂ) := by
    have hsum : chebyshevSynthesisCLM cLp =
        ∑ k ∈ s, (a k : ℂ) • chebyshevTHilbertBasis ℂ k := by
      have hhas : HasSum (fun k : ℕ ↦ (cLp k) • chebyshevTHilbertBasis ℂ k)
          (chebyshevSynthesisCLM cLp) := by
        simpa [chebyshevSynthesisCLM, countL2ToSeq] using
          (chebyshevTHilbertBasis ℂ).hasSum_repr_symm (countL2ToSeq cLp)
      rw [← hhas.tsum_eq, hcLp_coe, tsum_eq_sum fun k hk ↦ by
        have hns : k ∉ s := fun h ↦ hk (Finset.mem_coe.2 h)
        simp [c, hns]]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [c, hk]
    rw [hsum]
    filter_upwards [coeFn_sum_chebyshevBasis s (fun k ↦ (a k : ℂ))] with t ht
    rw [ht, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [RCLike.algebraMap_eq_ofReal, Complex.ofReal_mul]
    rfl
  set M₀ : ℝ≥0 := ⟨Real.sqrt (2 / Real.pi), Real.sqrt_nonneg _⟩
  have hM₀_top : ∀ f : Lp ℂ 2 (Measure.count : Measure ℕ),
      Integrable f Measure.count →
        eLpNorm (chebyshevSynthesisCLM f) ∞ measureT ≤ (M₀ : ℝ≥0∞) * eLpNorm f 1 Measure.count :=
    fun f _ ↦ (eLpNorm_chebyshevSynthesisCLM_top_le f).trans_eq
      (by rw [← ENNReal.ofReal_coe_nnreal]; rfl)
  have hrt := ContinuousLinearMap.eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm chebyshevSynthesisCLM
    hM₀_top norm_chebyshevSynthesisCLM_le
    (p := p_enn) (q := q_enn) hq_ge_two cLp (by rw [hcLp_coe]; exact hfin_c p_enn)
  have hlhs : eLpNorm (chebyshevSynthesisCLM cLp) q_enn measureT =
      eLpNorm (fun t ↦ ∑ k ∈ s, a k * normalizedChebyshevT k t) q_enn measureT := by
    rw [eLpNorm_congr_ae hTc]
    have haesm1 : AEStronglyMeasurable
        (fun t : ℝ ↦ ((∑ k ∈ s, a k * normalizedChebyshevT k t : ℝ) : ℂ)) measureT :=
      (Complex.continuous_ofReal.comp
        (continuous_finsetSum s fun k _ ↦
          (continuous_normalizedChebyshevT k).const_mul (a k))).aestronglyMeasurable
    have haesm2 : AEStronglyMeasurable
        (fun t : ℝ ↦ ∑ k ∈ s, a k * normalizedChebyshevT k t) measureT :=
      Finset.aestronglyMeasurable_fun_sum s fun k _ ↦
        (continuous_normalizedChebyshevT k).const_mul (a k) |>.aestronglyMeasurable
    exact eLpNorm_congr_eNorm_ae haesm1 haesm2 (Eventually.of_forall fun t ↦ by
      rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real])
  have hconst : (((M₀ ^ (1 - 2 * (q_enn⁻¹).toReal) *
      (1 : ℝ≥0) ^ (2 * (q_enn⁻¹).toReal)) : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal ((Real.sqrt (2 / Real.pi)) ^ (1 - 2 / q)) := by
    have hqinv : (q_enn⁻¹).toReal = q⁻¹ := by
      simp [q_enn, ENNReal.toReal_inv, ENNReal.toReal_ofReal hq_pos.le]
    rw [hqinv, NNReal.one_rpow, mul_one, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_rpow,
      div_eq_mul_inv]
    rfl
  have hrhs : eLpNorm cLp p_enn Measure.count =
      (∑ k ∈ s, ENNReal.ofReal (|a k| ^ (q / (q - 1)))) ^ ((q - 1) / q) := by
    have hp0 : p_enn ≠ 0 := by
      rw [hp_eq]
      exact ENNReal.ofReal_ne_zero_iff.2 (div_pos hq_pos hq_sub)
    have hptop : p_enn ≠ ∞ := by rw [hp_eq]; exact ENNReal.ofReal_ne_top
    have hptoreal : p_enn.toReal = q / (q - 1) := by
      rw [hp_eq, ENNReal.toReal_ofReal (div_pos hq_pos hq_sub).le]
    rw [hcLp_coe, eLpNorm_count_eq_tsum hp0 hptop, hptoreal, one_div_div,
      tsum_eq_sum fun k hk ↦ by
        have hns : k ∉ s := fun h ↦ hk (Finset.mem_coe.2 h)
        simp [c, hns, ENNReal.zero_rpow_of_pos (div_pos hq_pos hq_sub)]]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [c, hk, ↓reduceIte, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (div_pos hq_pos hq_sub).le]
  rw [hlhs, hconst, hrhs] at hrt
  exact hrt

private lemma eLpNorm_univar_le_of_finset_bound {q : ℝ} (w : ℕ → ℝ) (C : ℝ) (r : ℝ)
    (hr : 0 ≤ r) (h : Lp ℝ 2 measureT)
    (hfin : ∀ M : ℕ,
      eLpNorm (fun t ↦ ∑ k ∈ Finset.range M,
          ((chebyshevTHilbertBasis ℝ).repr h k) * normalizedChebyshevT k t)
          (ENNReal.ofReal q) measureT ≤
        ENNReal.ofReal C * (∑ k ∈ Finset.range M, ENNReal.ofReal (w k)) ^ r) :
    eLpNorm h (ENNReal.ofReal q) measureT ≤
      ENNReal.ofReal C * (∑' k : ℕ, ENNReal.ofReal (w k)) ^ r := by
  set a : ℕ → ℝ := fun k ↦ (chebyshevTHilbertBasis ℝ).repr h k
  set S : ℕ → Lp ℝ 2 measureT := fun M ↦ ∑ k ∈ Finset.range M, a k • chebyshevTHilbertBasis ℝ k
  refine eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall fun M ↦ ?_)
    (tendstoInMeasure_of_tendsto_Lp ((chebyshevTHilbertBasis ℝ).hasSum_repr h).tendsto_sum_nat)
    (fun M ↦ Lp.aestronglyMeasurable (S M))
  have hcoe : ⇑(S M) =ᵐ[measureT]
      fun t ↦ ∑ k ∈ Finset.range M, a k * normalizedChebyshevT k t := by
    simpa only [RCLike.algebraMap_eq_ofReal, Algebra.algebraMap_self, RingHom.id_apply] using
      coeFn_sum_chebyshevBasis (Finset.range M) a
  rw [eLpNorm_congr_ae hcoe]
  refine (hfin M).trans ?_
  gcongr
  exact sum_le_tsum (Finset.range M)

/-- **Univariate Chebyshev Hausdorff–Young inequality on `L²(measureT)`**: for `2 ≤ q` and
`h ∈ L²(measureT)`, the `L^q(measureT)` norm of `h` is bounded by `(√(2 / π)) ^ (1 - 2 / q)` times
the `ℓ^{q / (q - 1)}` norm of its Chebyshev coordinates. -/
theorem eLpNorm_univarChebyshev_hausdorffYoung {q : ℝ} (hq : 2 ≤ q) (h : Lp ℝ 2 measureT) :
    eLpNorm h (ENNReal.ofReal q) measureT ≤
      ENNReal.ofReal ((Real.sqrt (2 / Real.pi)) ^ (1 - 2 / q)) *
        (∑' k : ℕ, ENNReal.ofReal
          (|(chebyshevTHilbertBasis ℝ).repr h k| ^ (q / (q - 1)))) ^ ((q - 1) / q) :=
  eLpNorm_univar_le_of_finset_bound
    (fun k ↦ |(chebyshevTHilbertBasis ℝ).repr h k| ^ (q / (q - 1)))
    _ _ (div_nonneg (by linarith) (by linarith)) h
    (fun M ↦ eLpNorm_sum_normalizedChebyshevT_le hq (Finset.range M) _)

/-! ### 3. Univariate Chebyshev Hardy–Littlewood–Sobolev Inequality (`2 ≤ q < ∞`) -/

/-- Dirichlet cosine partial sum `D m ψ = ∑ j ∈ Finset.Icc 1 m, Real.cos (j * ψ)`. -/
private noncomputable def dirichletCosSum (m : ℕ) (ψ : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 m, Real.cos ((j : ℝ) * ψ)

private lemma abs_dirichletCosSum_le {m : ℕ} {ψ : ℝ} (hψ0 : 0 < ψ) (hψπ : ψ ≤ Real.pi) :
    |dirichletCosSum m ψ| ≤ Real.pi / ψ := by
  have hsin_lower : ψ / Real.pi ≤ Real.sin (ψ / 2) :=
    (show ψ / Real.pi = 2 / Real.pi * (ψ / 2) by ring).trans_le
      (Real.mul_le_sin (x := ψ / 2) (by positivity) (by linarith))
  have hsin_pos : 0 < Real.sin (ψ / 2) := lt_of_lt_of_le (div_pos hψ0 Real.pi_pos) hsin_lower
  have htele : 2 * Real.sin (ψ / 2) * dirichletCosSum m ψ =
      Real.sin (((m : ℝ) + 1 / 2) * ψ) - Real.sin (ψ / 2) := by
    rw [dirichletCosSum, Finset.mul_sum]
    have hstep : ∀ j ∈ Finset.Icc 1 m,
        2 * Real.sin (ψ / 2) * Real.cos ((j : ℝ) * ψ) =
          Real.sin (((j : ℝ) + 1 / 2) * ψ) - Real.sin (((j - 1 : ℕ) : ℝ) * ψ + ψ / 2) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
      rw [Nat.cast_sub hj1, Nat.cast_one, Real.two_mul_sin_mul_cos]
      have h1 : ψ / 2 + (j : ℝ) * ψ = ((j : ℝ) + 1 / 2) * ψ := by ring
      have h2 : ψ / 2 - (j : ℝ) * ψ = -(((j : ℝ) - 1) * ψ + ψ / 2) := by ring
      rw [h1, h2, Real.sin_neg]
      ring
    calc
      ∑ j ∈ Finset.Icc 1 m, 2 * Real.sin (ψ / 2) * Real.cos ((j : ℝ) * ψ) =
          ∑ j ∈ Finset.range m,
            (Real.sin (((j + 1 : ℕ) : ℝ) * ψ + ψ / 2) - Real.sin ((j : ℝ) * ψ + ψ / 2)) := by
        refine (Finset.sum_congr rfl hstep).trans ?_
        refine Finset.sum_bij (fun j _ ↦ j - 1)
          (fun j hj ↦ Finset.mem_range.2 (by have := Finset.mem_Icc.1 hj; omega))
          (fun j₁ hj₁ j₂ hj₂ h ↦ by
            have := Finset.mem_Icc.1 hj₁; have := Finset.mem_Icc.1 hj₂; omega)
          (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.2 ⟨by omega, Finset.mem_range.1 hk⟩, by omega⟩)
          (fun j hj ↦ by
            have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
            rw [Nat.sub_add_cancel hj1]
            ring_nf)
      _ = Real.sin (((m : ℝ) + 1 / 2) * ψ) - Real.sin (ψ / 2) := by
        have hs := Finset.sum_range_sub (fun j : ℕ ↦ Real.sin ((j : ℝ) * ψ + ψ / 2)) m
        rw [hs]
        simp [add_mul]
        ring_nf
  have hprod_abs : |2 * Real.sin (ψ / 2) * dirichletCosSum m ψ| ≤ 2 := by
    rw [htele]
    have h1 := Real.abs_sin_le_one (((m : ℝ) + 1 / 2) * ψ)
    have h2 := Real.abs_sin_le_one (ψ / 2)
    have htri := abs_sub (Real.sin (((m : ℝ) + 1 / 2) * ψ)) (Real.sin (ψ / 2))
    linarith
  rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hsin_pos] at hprod_abs
  have h1 : Real.sin (ψ / 2) * |dirichletCosSum m ψ| ≤ 1 := by linarith
  exact ((le_div_iff₀' hsin_pos).2 h1).trans
    (div_le_div_of_nonneg_left zero_le_one (div_pos hψ0 Real.pi_pos) hsin_lower) |>.trans_eq
    (one_div_div ψ Real.pi)

/-- Abel summation bound on `Ico a b` (`1 ≤ a ≤ b`) for a nonincreasing nonnegative sequence `w`. -/
private lemma abs_abel_sum_cos_le {w : ℕ → ℝ} (hw_nonneg : ∀ k, 0 ≤ w k)
    (hw_anti : ∀ {i j}, 1 ≤ i → i ≤ j → w j ≤ w i) {ψ : ℝ} (hψ0 : 0 < ψ) (hψπ : ψ ≤ Real.pi)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    |∑ k ∈ Finset.Ico a b, w k * Real.cos ((k : ℝ) * ψ)| ≤ 2 * w a * (Real.pi / ψ) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [Finset.Ico_self, Finset.sum_empty, abs_zero]
    exact mul_nonneg (mul_nonneg zero_le_two (hw_nonneg a)) (div_nonneg Real.pi_pos.le hψ0.le)
  let g : ℕ → ℝ := fun k ↦ if k = 0 then 0 else Real.cos ((k : ℝ) * ψ)
  have hG : ∀ k, 1 ≤ k → (∑ i ∈ Finset.range k, g i) = dirichletCosSum (k - 1) ψ := fun k hk ↦ by
    cases k with
    | zero => omega
    | succ m =>
      rw [Nat.add_sub_cancel, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]
      simp only [g, ↓reduceIte, zero_add, dirichletCosSum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj0 : j ≠ 0 := by have := (Finset.mem_Icc.1 hj).1; omega
      simp [hj0]
  have hsum_eq : ∑ k ∈ Finset.Ico a b, w k * Real.cos ((k : ℝ) * ψ) =
      ∑ k ∈ Finset.Ico a b, w k • g k :=
    Finset.sum_congr rfl fun k hk ↦ by
      simp [g, show k ≠ 0 by have := (Finset.mem_Ico.1 hk).1; omega]
  rw [hsum_eq, Finset.sum_Ico_by_parts w g hlt, hG b (ha.trans hlt.le), hG a ha]
  have hD : ∀ m, |dirichletCosSum m ψ| ≤ Real.pi / ψ := fun m ↦ abs_dirichletCosSum_le hψ0 hψπ
  have hsum_le :
      |∑ i ∈ Finset.Ico a (b - 1), (w (i + 1) - w i) • ∑ j ∈ Finset.range (i + 1), g j| ≤
        (w a - w (b - 1)) * (Real.pi / ψ) := by
    calc
      |∑ i ∈ Finset.Ico a (b - 1), (w (i + 1) - w i) • ∑ j ∈ Finset.range (i + 1), g j| ≤
          ∑ i ∈ Finset.Ico a (b - 1), |(w (i + 1) - w i) * dirichletCosSum i ψ| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [smul_eq_mul, hG (i + 1) (Nat.succ_pos i), Nat.add_sub_cancel]
      _ ≤ ∑ i ∈ Finset.Ico a (b - 1), (w i - w (i + 1)) * (Real.pi / ψ) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hanti : w (i + 1) ≤ w i := hw_anti (ha.trans (Finset.mem_Ico.1 hi).1) (Nat.le_succ i)
        rw [abs_mul, abs_of_nonpos (sub_nonpos.2 hanti), neg_sub]
        exact mul_le_mul_of_nonneg_left (hD i) (sub_nonneg.2 hanti)
      _ = (∑ i ∈ Finset.Ico a (b - 1), (w i - w (i + 1))) * (Real.pi / ψ) :=
        (Finset.sum_mul _ _ _).symm
      _ = (w a - w (b - 1)) * (Real.pi / ψ) := by
        congr 1
        have htel := Finset.sum_Ico_sub (fun i ↦ -w i) (m := a) (n := b - 1) (by omega)
        simpa [sub_eq_add_neg, add_comm] using htel
  have h1 : |w (b - 1) • dirichletCosSum (b - 1) ψ| ≤ w (b - 1) * (Real.pi / ψ) := by
    rw [smul_eq_mul, abs_mul, abs_of_nonneg (hw_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hD _) (hw_nonneg _)
  have h2 : |w a • dirichletCosSum (a - 1) ψ| ≤ w a * (Real.pi / ψ) := by
    rw [smul_eq_mul, abs_mul, abs_of_nonneg (hw_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hD _) (hw_nonneg _)
  have habs_tri :
      |w (b - 1) • dirichletCosSum (b - 1) ψ - w a • dirichletCosSum (a - 1) ψ -
          ∑ i ∈ Finset.Ico a (b - 1), (w (i + 1) - w i) • ∑ j ∈ Finset.range (i + 1), g j| ≤
        |w (b - 1) • dirichletCosSum (b - 1) ψ| + |w a • dirichletCosSum (a - 1) ψ| +
          |∑ i ∈ Finset.Ico a (b - 1), (w (i + 1) - w i) • ∑ j ∈ Finset.range (i + 1), g j| :=
    (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  calc
    |w (b - 1) • dirichletCosSum (b - 1) ψ - w a • dirichletCosSum (a - 1) ψ -
        ∑ i ∈ Finset.Ico a (b - 1), (w (i + 1) - w i) • ∑ j ∈ Finset.range (i + 1), g j| ≤
        w (b - 1) * (Real.pi / ψ) + w a * (Real.pi / ψ) + (w a - w (b - 1)) * (Real.pi / ψ) :=
      habs_tri.trans (add_le_add (add_le_add h1 h2) hsum_le)
    _ = 2 * w a * (Real.pi / ψ) := by ring

private lemma sum_Icc_rpow_neg_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-α) ≤ (1 + 1 / (1 - α)) * (N : ℝ) ^ (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.2 hα1
  have hstep : ∀ k ∈ Finset.Icc 2 N,
      (k : ℝ) ^ (-α) ≤ ((k : ℝ) ^ (1 - α) - ((k - 1 : ℕ) : ℝ) ^ (1 - α)) / (1 - α) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.1 hk).1
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hkm1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hle : (k : ℝ) - 1 ≤ (k : ℝ) := by linarith
    have hint : ∫ _ in ((k : ℝ) - 1)..(k : ℝ), (k : ℝ) ^ (-α) ≤
        ∫ x in ((k : ℝ) - 1)..(k : ℝ), x ^ (-α) := by
      refine intervalIntegral.integral_mono_on hle intervalIntegrable_const ?_ fun x hx ↦ ?_
      · exact intervalIntegral.intervalIntegrable_rpow (Or.inr fun h0 ↦ by
          rw [Set.uIcc_of_le hle] at h0; linarith [h0.1, hkm1_cast ▸ hkm1_pos])
      · exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1, hkm1_cast ▸ hkm1_pos])
          hx.2 (neg_nonpos.2 hα0.le)
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show (k : ℝ) - ((k : ℝ) - 1) = 1 from by ring, one_mul,
      integral_rpow (Or.inl (by linarith))] at hint
    rw [hkm1_cast, show (1 : ℝ) - α = -α + 1 from by ring]
    exact hint
  have hsum2 : ∑ k ∈ Finset.Icc 2 N, (k : ℝ) ^ (-α) ≤ ((N : ℝ) ^ (1 - α) - 1) / (1 - α) := by
    calc
      ∑ k ∈ Finset.Icc 2 N, (k : ℝ) ^ (-α) ≤
          (∑ k ∈ Finset.Ico 2 (N + 1), ((k : ℝ) ^ (1 - α) - ((k - 1 : ℕ) : ℝ) ^ (1 - α))) /
            (1 - α) := by
        rw [Finset.sum_div]
        exact Finset.sum_le_sum hstep
      _ = ((N : ℝ) ^ (1 - α) - 1) / (1 - α) := by
        congr 1
        rcases eq_or_lt_of_le hN with rfl | _
        · simp
        · have hsub : ∑ k ∈ Finset.Ico 2 (N + 1),
              ((k : ℝ) ^ (1 - α) - ((k - 1 : ℕ) : ℝ) ^ (1 - α)) =
              ∑ k ∈ Finset.Ico 1 N, (((k + 1 : ℕ) : ℝ) ^ (1 - α) - (k : ℝ) ^ (1 - α)) := by
            refine Finset.sum_bij (fun k _ ↦ k - 1)
              (fun k hk ↦ Finset.mem_Ico.2 ⟨by have := Finset.mem_Ico.1 hk; omega,
                by have := Finset.mem_Ico.1 hk; omega⟩)
              (fun k₁ hk₁ k₂ hk₂ h ↦ by
                have := Finset.mem_Ico.1 hk₁; have := Finset.mem_Ico.1 hk₂; omega)
              (fun m hm ↦ ⟨m + 1, Finset.mem_Ico.2 ⟨by have := Finset.mem_Ico.1 hm; omega,
                by have := Finset.mem_Ico.1 hm; omega⟩, by omega⟩)
              (fun k hk ↦ by rw [Nat.sub_add_cancel (by have := Finset.mem_Ico.1 hk; omega)])
          rw [hsub, Finset.sum_Ico_sub (fun k : ℕ ↦ (k : ℝ) ^ (1 - α)) hN]
          simp
  rw [← Finset.add_sum_Ioc_eq_sum_Icc (a := 1) (b := N) hN,
    show Finset.Ioc 1 N = Finset.Icc 2 N from by ext k; simp; omega]
  have hNrpow : 1 ≤ (N : ℝ) ^ (1 - α) := Real.one_le_rpow (by exact_mod_cast hN) h1α.le
  calc
    ((1 : ℕ) : ℝ) ^ (-α) + ∑ k ∈ Finset.Icc 2 N, (k : ℝ) ^ (-α) ≤
        1 + ((N : ℝ) ^ (1 - α) - 1) / (1 - α) := by
      simpa using add_le_add_left hsum2 1
    _ ≤ (N : ℝ) ^ (1 - α) + (N : ℝ) ^ (1 - α) / (1 - α) :=
      add_le_add hNrpow (div_le_div_of_nonneg_right (by linarith) h1α.le)
    _ = (1 + 1 / (1 - α)) * (N : ℝ) ^ (1 - α) := by ring

private noncomputable def chebyshevRieszKernel (α : ℝ) (M : ℕ) (ψ : ℝ) : ℝ :=
  (1 / Real.pi) * ∑ k ∈ Finset.Ico 1 M, (k : ℝ) ^ (-α) * Real.cos ((k : ℝ) * ψ)

private lemma chebyshevRieszKernel_neg (α : ℝ) (M : ℕ) (ψ : ℝ) :
    chebyshevRieszKernel α M (-ψ) = chebyshevRieszKernel α M ψ := by
  simp [chebyshevRieszKernel, mul_neg, Real.cos_neg]

private lemma abs_chebyshevRieszKernel_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (M : ℕ)
    {ψ : ℝ} (hψ0 : ψ ≠ 0) (hψπ : |ψ| ≤ Real.pi) :
    |chebyshevRieszKernel α M ψ| ≤
      ((1 + 1 / (1 - α)) * Real.pi ^ (-α) + 2) * |ψ| ^ (α - 1) := by
  wlog hψ_pos : 0 < ψ generalizing ψ
  · have hneg : 0 < -ψ := neg_pos.2 (lt_of_le_of_ne (not_lt.1 hψ_pos) hψ0)
    rw [← chebyshevRieszKernel_neg, ← abs_neg ψ]
    exact this (neg_ne_zero.2 hψ0) (by rwa [abs_neg]) hneg
  rw [abs_of_pos hψ_pos] at hψπ ⊢
  set N : ℕ := max 1 ⌊1 / ψ⌋₊
  have hN1 : 1 ≤ N := le_max_left 1 _
  have hN_le : (N : ℝ) ≤ Real.pi / ψ := by
    have hfl : (⌊1 / ψ⌋₊ : ℝ) ≤ 1 / ψ := Nat.floor_le (by positivity)
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le ((one_le_div hψ_pos).2 hψπ)
      (hfl.trans (div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) hψ_pos.le))
  have hN_gt : 1 / ψ < (N : ℝ) + 1 := by
    have hlt := Nat.lt_floor_add_one (1 / ψ)
    have hle : (⌊1 / ψ⌋₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right 1 ⌊1 / ψ⌋₊
    linarith
  set w : ℕ → ℝ := fun k ↦ (k : ℝ) ^ (-α)
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _
  have hw_anti : ∀ {i j}, 1 ≤ i → i ≤ j → w j ≤ w i := fun {i j} hi hij ↦
    Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (by omega : 0 < i))
      (by exact_mod_cast hij) (neg_nonpos.2 hα0.le)
  rcases le_or_gt M 1 with hM1 | hM1
  · have : Finset.Ico 1 M = ∅ := Finset.Ico_eq_empty_of_le hM1
    simp only [chebyshevRieszKernel, this, Finset.sum_empty, mul_zero, abs_zero]
    have _h1 : 0 < 1 - α := sub_pos.2 hα1
    positivity
  have hsplit : ∑ k ∈ Finset.Ico 1 M, w k * Real.cos ((k : ℝ) * ψ) =
      (∑ k ∈ Finset.Ico 1 (min M (N + 1)), w k * Real.cos ((k : ℝ) * ψ)) +
        ∑ k ∈ Finset.Ico (min M (N + 1)) M, w k * Real.cos ((k : ℝ) * ψ) :=
    (Finset.sum_Ico_consecutive _ (Nat.le_min.2 ⟨hM1.le, by omega⟩) (Nat.min_le_left _ _)).symm
  have hlow : |∑ k ∈ Finset.Ico 1 (min M (N + 1)), w k * Real.cos ((k : ℝ) * ψ)| ≤
      (1 + 1 / (1 - α)) * Real.pi ^ (1 - α) * ψ ^ (α - 1) := by
    calc
      |∑ k ∈ Finset.Ico 1 (min M (N + 1)), w k * Real.cos ((k : ℝ) * ψ)| ≤
          ∑ k ∈ Finset.Ico 1 (min M (N + 1)), w k := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (hw_nn k)]
        exact mul_le_of_le_one_right (hw_nn k) (Real.abs_cos_le_one _)
      _ ≤ ∑ k ∈ Finset.Ico 1 (N + 1), w k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (Nat.min_le_right _ _))
          (fun k _ _ ↦ hw_nn k)
      _ ≤ (1 + 1 / (1 - α)) * (N : ℝ) ^ (1 - α) := sum_Icc_rpow_neg_le hα0 hα1 N hN1
      _ ≤ (1 + 1 / (1 - α)) * (Real.pi / ψ) ^ (1 - α) := by gcongr
      _ = (1 + 1 / (1 - α)) * Real.pi ^ (1 - α) * ψ ^ (α - 1) := by
        rw [Real.div_rpow Real.pi_pos.le hψ_pos.le, div_eq_mul_inv, Real.rpow_sub hψ_pos,
          Real.rpow_one, Real.rpow_sub hψ_pos, Real.rpow_one]
        have hψne : ψ ^ α ≠ 0 := (Real.rpow_pos_of_pos hψ_pos α).ne'
        field_simp [hψ_pos.ne', hψne]
  have hhigh : |∑ k ∈ Finset.Ico (min M (N + 1)) M, w k * Real.cos ((k : ℝ) * ψ)| ≤
      2 * Real.pi * ψ ^ (α - 1) := by
    rcases le_or_gt M (N + 1) with hMN | hMN
    · rw [Nat.min_eq_left hMN, Finset.Ico_self, Finset.sum_empty, abs_zero]
      positivity
    · rw [Nat.min_eq_right hMN.le]
      refine (abs_abel_sum_cos_le hw_nn hw_anti hψ_pos hψπ (by omega) hMN.le).trans ?_
      have hw_bound : w (N + 1) ≤ ψ ^ α := by
        rw [show w (N + 1) = ((N + 1 : ℕ) : ℝ) ^ (-α) from rfl, Nat.cast_succ]
        calc
          ((N : ℝ) + 1) ^ (-α) ≤ (1 / ψ) ^ (-α) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hN_gt.le (neg_nonpos.2 hα0.le)
          _ = ψ ^ α := by rw [one_div, Real.inv_rpow hψ_pos.le, Real.rpow_neg hψ_pos.le, inv_inv]
      calc
        2 * w (N + 1) * (Real.pi / ψ) ≤ 2 * ψ ^ α * (Real.pi / ψ) := by gcongr
        _ = 2 * Real.pi * ψ ^ (α - 1) := by rw [Real.rpow_sub hψ_pos, Real.rpow_one]; ring
  rw [chebyshevRieszKernel, abs_mul, abs_of_pos (one_div_pos.2 Real.pi_pos), hsplit]
  calc
    (1 / Real.pi) * |(∑ k ∈ Finset.Ico 1 (min M (N + 1)), w k * Real.cos ((k : ℝ) * ψ)) +
        ∑ k ∈ Finset.Ico (min M (N + 1)) M, w k * Real.cos ((k : ℝ) * ψ)| ≤
        (1 / Real.pi) * ((1 + 1 / (1 - α)) * Real.pi ^ (1 - α) * ψ ^ (α - 1) +
          2 * Real.pi * ψ ^ (α - 1)) := by
      gcongr
      exact (abs_add_le _ _).trans (add_le_add hlow hhigh)
    _ = ((1 + 1 / (1 - α)) * Real.pi ^ (-α) + 2) * ψ ^ (α - 1) := by
      have hpi : Real.pi⁻¹ * Real.pi ^ (1 - α) = Real.pi ^ (-α) := by
        rw [Real.rpow_sub Real.pi_pos, Real.rpow_one, div_eq_mul_inv, ← mul_assoc,
          inv_mul_cancel₀ Real.pi_pos.ne', one_mul, ← Real.rpow_neg Real.pi_pos.le]
      calc
        (1 / Real.pi) * ((1 + 1 / (1 - α)) * Real.pi ^ (1 - α) * ψ ^ (α - 1) +
            2 * Real.pi * ψ ^ (α - 1)) =
            ((1 + 1 / (1 - α)) * (Real.pi⁻¹ * Real.pi ^ (1 - α)) +
              2 * (Real.pi / Real.pi)) * ψ ^ (α - 1) := by ring
        _ = ((1 + 1 / (1 - α)) * Real.pi ^ (-α) + 2) * ψ ^ (α - 1) := by
          rw [hpi, div_self Real.pi_pos.ne', mul_one]

private lemma integral_neg_pi_pi_cos_mul_cos {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ∫ φ in (-Real.pi)..Real.pi, Real.cos ((k : ℝ) * φ) * Real.cos ((m : ℝ) * φ) =
      if k = m then Real.pi else 0 := by
  have hc : Continuous fun φ : ℝ ↦ Real.cos ((k : ℝ) * φ) * Real.cos ((m : ℝ) * φ) := by fun_prop
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (a := -Real.pi) (b := 0) (c := Real.pi) (μ := volume)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm
  have hneg : ∫ φ in (-Real.pi)..0, Real.cos ((k : ℝ) * φ) * Real.cos ((m : ℝ) * φ) =
      ∫ φ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * φ) * Real.cos ((m : ℝ) * φ) := by
    have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi)
      (fun φ ↦ Real.cos ((k : ℝ) * φ) * Real.cos ((m : ℝ) * φ))
    simpa [mul_neg, Real.cos_neg] using this.symm
  rw [hsplit, hneg, ← two_mul]
  have hcos := integral_chebyshevCosine_mul_chebyshevCosine_eq_ite k m
  simp only [chebyshevCosine_def] at hcos
  rw [hcos]
  by_cases hkm : k = m
  · subst hkm
    rw [ite_eq_left rfl, ite_eq_left rfl, chebyshevTNormSq_of_ne_zero (by omega)]
    ring
  · simp [hkm]

private lemma integral_neg_pi_pi_sin_mul_cos (k m : ℕ) :
    ∫ φ in (-Real.pi)..Real.pi, Real.sin ((k : ℝ) * φ) * Real.cos ((m : ℝ) * φ) = 0 := by
  have hc : Continuous fun φ : ℝ ↦ Real.sin ((k : ℝ) * φ) * Real.cos ((m : ℝ) * φ) := by fun_prop
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (a := -Real.pi) (b := 0) (c := Real.pi) (μ := volume)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm
  have hneg : ∫ φ in (-Real.pi)..0, Real.sin ((k : ℝ) * φ) * Real.cos ((m : ℝ) * φ) =
      -(∫ φ in (0 : ℝ)..Real.pi, Real.sin ((k : ℝ) * φ) * Real.cos ((m : ℝ) * φ)) := by
    have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi)
      (fun φ ↦ Real.sin ((k : ℝ) * φ) * Real.cos ((m : ℝ) * φ))
    simpa [mul_neg, Real.sin_neg, Real.cos_neg] using this.symm
  linarith

private lemma sum_normalizedChebyshevCosine_eq_integral_chebyshevRieszKernel
    (α : ℝ) (M : ℕ) (a : ℕ → ℝ) (θ : ℝ) :
    ∑ k ∈ Finset.Ico 1 M, a k * normalizedChebyshevCosine k θ =
      ∫ φ in (θ - Real.pi)..(θ + Real.pi),
        chebyshevRieszKernel α M (θ - φ) *
          (∑ m ∈ Finset.Ico 1 M, (m : ℝ) ^ α * a m * normalizedChebyshevCosine m φ) := by
  set H : ℝ → ℝ := fun φ ↦ ∑ m ∈ Finset.Ico 1 M, (m : ℝ) ^ α * a m * normalizedChebyshevCosine m φ
  have hper : Function.Periodic (fun φ ↦ chebyshevRieszKernel α M (θ - φ) * H φ) (2 * Real.pi) := by
    intro φ
    have hK : chebyshevRieszKernel α M (θ - (φ + 2 * Real.pi)) =
        chebyshevRieszKernel α M (θ - φ) := by
      refine congrArg (1 / Real.pi * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      have harg : (k : ℝ) * (θ - (φ + 2 * Real.pi)) =
          (k : ℝ) * (θ - φ) + (-k : ℤ) * (2 * Real.pi) := by push_cast; ring
      rw [harg, Real.cos_add_int_mul_two_pi]
    have hH : H (φ + 2 * Real.pi) = H φ := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm0 : m ≠ 0 := by have := (Finset.mem_Ico.1 hm).1; omega
      simp only [normalizedChebyshevCosine_of_ne_zero hm0]
      have harg : (m : ℝ) * (φ + 2 * Real.pi) = (m : ℝ) * φ + (m : ℤ) * (2 * Real.pi) := by
        push_cast; ring
      rw [harg, Real.cos_add_int_mul_two_pi]
    dsimp only
    rw [hK, hH]
  have hint_per := hper.intervalIntegral_add_eq (θ - Real.pi) (-Real.pi)
  rw [show θ - Real.pi + 2 * Real.pi = θ + Real.pi from by ring,
    show -Real.pi + 2 * Real.pi = Real.pi from by ring] at hint_per
  rw [hint_per]
  have hexp : (fun φ : ℝ ↦ chebyshevRieszKernel α M (θ - φ) * H φ) =
      fun φ ↦ ∑ k ∈ Finset.Ico 1 M, ∑ m ∈ Finset.Ico 1 M,
        (1 / Real.pi) * (k : ℝ) ^ (-α) * ((m : ℝ) ^ α * a m / Real.sqrt (Real.pi / 2)) *
          (Real.cos ((k : ℝ) * θ) * (Real.cos ((k : ℝ) * φ) * Real.cos ((m : ℝ) * φ)) +
            Real.sin ((k : ℝ) * θ) * (Real.sin ((k : ℝ) * φ) * Real.cos ((m : ℝ) * φ))) := by
    ext φ
    simp only [chebyshevRieszKernel, H, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
    have hm0 : m ≠ 0 := by have := (Finset.mem_Ico.1 hm).1; omega
    rw [normalizedChebyshevCosine_of_ne_zero hm0]
    have hcos_sub : Real.cos ((k : ℝ) * (θ - φ)) =
        Real.cos ((k : ℝ) * θ) * Real.cos ((k : ℝ) * φ) +
          Real.sin ((k : ℝ) * θ) * Real.sin ((k : ℝ) * φ) := by
      rw [mul_sub, Real.cos_sub]
    rw [hcos_sub]
    ring
  have hc_term : ∀ k m : ℕ, Continuous fun φ : ℝ ↦
      (1 / Real.pi) * (k : ℝ) ^ (-α) * ((m : ℝ) ^ α * a m / Real.sqrt (Real.pi / 2)) *
        (Real.cos ((k : ℝ) * θ) * (Real.cos ((k : ℝ) * φ) * Real.cos ((m : ℝ) * φ)) +
          Real.sin ((k : ℝ) * θ) * (Real.sin ((k : ℝ) * φ) * Real.cos ((m : ℝ) * φ))) :=
    fun k m ↦ by fun_prop
  rw [hexp, intervalIntegral.integral_finsetSum fun k _ ↦
      (continuous_finsetSum _ fun m _ ↦ hc_term k m).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Ico.1 hk).1
  rw [intervalIntegral.integral_finsetSum fun m _ ↦ (hc_term k m).intervalIntegrable _ _]
  have hterm : ∀ m ∈ Finset.Ico 1 M,
      ∫ φ in (-Real.pi)..Real.pi,
        (1 / Real.pi) * (k : ℝ) ^ (-α) * ((m : ℝ) ^ α * a m / Real.sqrt (Real.pi / 2)) *
          (Real.cos ((k : ℝ) * θ) * (Real.cos ((k : ℝ) * φ) * Real.cos ((m : ℝ) * φ)) +
            Real.sin ((k : ℝ) * θ) * (Real.sin ((k : ℝ) * φ) * Real.cos ((m : ℝ) * φ))) =
        if m = k then a k * normalizedChebyshevCosine k θ else 0 := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Ico.1 hm).1
    have hcos_c : Continuous fun φ : ℝ ↦
        Real.cos ((k : ℝ) * θ) * (Real.cos ((k : ℝ) * φ) * Real.cos ((m : ℝ) * φ)) := by fun_prop
    have hsin_c : Continuous fun φ : ℝ ↦
        Real.sin ((k : ℝ) * θ) * (Real.sin ((k : ℝ) * φ) * Real.cos ((m : ℝ) * φ)) := by fun_prop
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (hcos_c.intervalIntegrable _ _) (hsin_c.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_neg_pi_pi_cos_mul_cos hk1 hm1, integral_neg_pi_pi_sin_mul_cos k m,
      mul_zero, add_zero]
    by_cases hmk : m = k
    · subst hmk
      rw [ite_eq_left rfl, ite_eq_left rfl, normalizedChebyshevCosine_of_ne_zero (by omega)]
      have hpow : (m : ℝ) ^ (-α) * (m : ℝ) ^ α = 1 := by
        rw [← Real.rpow_add (by exact_mod_cast hk1), neg_add_cancel, Real.rpow_zero]
      calc
        1 / Real.pi * (m : ℝ) ^ (-α) * ((m : ℝ) ^ α * a m / Real.sqrt (Real.pi / 2)) *
            (Real.cos ((m : ℝ) * θ) * Real.pi) =
            (Real.pi / Real.pi) * ((m : ℝ) ^ (-α) * (m : ℝ) ^ α) *
              (a m * (Real.cos ((m : ℝ) * θ) / Real.sqrt (Real.pi / 2))) := by ring
        _ = a m * (Real.cos ((m : ℝ) * θ) / Real.sqrt (Real.pi / 2)) := by
          rw [div_self Real.pi_pos.ne', hpow, one_mul, one_mul]
    · simp [hmk, Ne.symm hmk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hk]

private lemma eLpNorm_H_ext_two_eq {q : ℝ} (α : ℝ) (h2α : α + α = 1 - 2 / q) (M : ℕ) (a : ℕ → ℝ) :
    eLpNorm ((Icc (-Real.pi) (2 * Real.pi)).indicator
        (fun φ ↦ ∑ k ∈ Finset.Ico 1 M, (k : ℝ) ^ α * a k * normalizedChebyshevCosine k φ))
        2 volume =
      ENNReal.ofReal (Real.sqrt 3) *
        (∑ k ∈ Finset.Ico 1 M,
          ENNReal.ofReal (((max 1 k : ℕ) : ℝ) ^ (1 - 2 / q) * |a k| ^ 2)) ^ (1 / 2 : ℝ) := by
  set H : ℝ → ℝ := fun φ ↦ ∑ k ∈ Finset.Ico 1 M, (k : ℝ) ^ α * a k * normalizedChebyshevCosine k φ
  set H_ext : ℝ → ℝ := (Icc (-Real.pi) (2 * Real.pi)).indicator H
  have hH_cont : Continuous H :=
    continuous_finsetSum _ fun k _ ↦
      (continuous_normalizedChebyshevCosine k).const_mul _
  have hH_per : Function.Periodic (fun φ ↦ (H φ) ^ 2) (2 * Real.pi) := fun φ ↦ by
    dsimp only
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by have := (Finset.mem_Ico.1 hk).1; omega
    simp only [normalizedChebyshevCosine_of_ne_zero hk0]
    have harg : (k : ℝ) * (φ + 2 * Real.pi) = (k : ℝ) * φ + (k : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  have hH_even : ∀ φ : ℝ, (H (-φ)) ^ 2 = (H φ) ^ 2 := fun φ ↦ by
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by have := (Finset.mem_Ico.1 hk).1; omega
    simp [normalizedChebyshevCosine_of_ne_zero hk0, mul_neg, Real.cos_neg]
  have hH_int_zero_pi : ∫ φ in (0 : ℝ)..Real.pi, (H φ) ^ 2 =
      ∑ k ∈ Finset.Ico 1 M, ((k : ℝ) ^ (1 - 2 / q) * |a k| ^ 2) := by
    have hexp_sq : (fun φ : ℝ ↦ (H φ) ^ 2) =
        fun φ ↦ ∑ k ∈ Finset.Ico 1 M, ∑ m ∈ Finset.Ico 1 M,
          ((k : ℝ) ^ α * a k) * ((m : ℝ) ^ α * a m) *
            (normalizedChebyshevCosine k φ * normalizedChebyshevCosine m φ) := by
      ext φ; rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    have hc_prod : ∀ k m : ℕ, Continuous fun φ : ℝ ↦
        ((k : ℝ) ^ α * a k) * ((m : ℝ) ^ α * a m) *
          (normalizedChebyshevCosine k φ * normalizedChebyshevCosine m φ) := fun k m ↦
      continuous_const.mul
        ((continuous_normalizedChebyshevCosine k).mul (continuous_normalizedChebyshevCosine m))
    rw [hexp_sq, intervalIntegral.integral_finsetSum fun k _ ↦
        (continuous_finsetSum _ fun m _ ↦ hc_prod k m).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun m _ ↦ (hc_prod k m).intervalIntegrable _ _]
    have hterm : ∀ m ∈ Finset.Ico 1 M,
        ∫ φ in (0 : ℝ)..Real.pi,
          ((k : ℝ) ^ α * a k) * ((m : ℝ) ^ α * a m) *
            (normalizedChebyshevCosine k φ * normalizedChebyshevCosine m φ) =
          if m = k then (k : ℝ) ^ (1 - 2 / q) * |a k| ^ 2 else 0 := by
      intro m _
      rw [intervalIntegral.integral_const_mul,
        integral_normalizedChebyshevCosine_mul_normalizedChebyshevCosine_eq_ite k m]
      by_cases hmk : m = k
      · subst hmk
        rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
        have hkpos : (0 : ℝ) < m := by exact_mod_cast (Finset.mem_Ico.1 hk).1
        calc
          (m : ℝ) ^ α * a m * ((m : ℝ) ^ α * a m) = ((m : ℝ) ^ α * (m : ℝ) ^ α) * (a m) ^ 2 := by
            ring
          _ = (m : ℝ) ^ (1 - 2 / q) * |a m| ^ 2 := by
            rw [← Real.rpow_add hkpos, h2α, sq_abs]
      · simp [hmk, Ne.symm hmk]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hk]
  have hH_ext_int : ∫ φ : ℝ, (H_ext φ) ^ 2 = 3 * ∫ φ in (0 : ℝ)..Real.pi, (H φ) ^ 2 := by
    have hind_sq : (fun φ : ℝ ↦ (H_ext φ) ^ 2) =
        (Icc (-Real.pi) (2 * Real.pi)).indicator (fun φ ↦ (H φ) ^ 2) := by
      ext φ; by_cases h : φ ∈ Icc (-Real.pi) (2 * Real.pi) <;> simp [H_ext, h]
    rw [hind_sq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ 2 * Real.pi)]
    have hleft : ∫ φ in (-Real.pi)..0, (H φ) ^ 2 = ∫ φ in (0 : ℝ)..Real.pi, (H φ) ^ 2 := by
      have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi) (fun φ ↦ (H φ) ^ 2)
      simpa [hH_even] using this.symm
    have hright : ∫ φ in Real.pi..(2 * Real.pi), (H φ) ^ 2 =
        ∫ φ in (0 : ℝ)..Real.pi, (H φ) ^ 2 := by
      have hshift : ∫ φ in (-Real.pi)..0, (H φ) ^ 2 =
          ∫ φ in Real.pi..(2 * Real.pi), (H φ) ^ 2 := by
        have := intervalIntegral.integral_comp_add_right (a := -Real.pi) (b := 0)
          (fun φ ↦ (H φ) ^ 2) (2 * Real.pi)
        have hper_fn : (fun φ ↦ (H (φ + 2 * Real.pi)) ^ 2) = fun φ ↦ (H φ) ^ 2 := funext hH_per
        rw [hper_fn, show -Real.pi + 2 * Real.pi = Real.pi from by ring, zero_add] at this
        exact this
      rw [← hshift, hleft]
    have h12 : ∫ φ in (-Real.pi)..(2 * Real.pi), (H φ) ^ 2 =
        (∫ φ in (-Real.pi)..0, (H φ) ^ 2) + (∫ φ in (0 : ℝ)..Real.pi, (H φ) ^ 2) +
          ∫ φ in Real.pi..(2 * Real.pi), (H φ) ^ 2 := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (a := -Real.pi) (b := 0) (c := Real.pi) (μ := volume)
        ((hH_cont.pow 2).intervalIntegrable (-Real.pi) 0)
        ((hH_cont.pow 2).intervalIntegrable 0 Real.pi)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (a := -Real.pi) (b := Real.pi) (c := 2 * Real.pi) (μ := volume)
        ((hH_cont.pow 2).intervalIntegrable (-Real.pi) Real.pi)
        ((hH_cont.pow 2).intervalIntegrable Real.pi (2 * Real.pi))
      exact h2.symm.trans (congrArg (· + ∫ φ in Real.pi..(2 * Real.pi), (H φ) ^ 2) h1.symm)
    rw [h12, hleft, hright]
    ring
  have hint_sq : Integrable (fun φ : ℝ ↦ (H_ext φ) ^ 2) volume := by
    have : (fun φ : ℝ ↦ (H_ext φ) ^ 2) =
        (Icc (-Real.pi) (2 * Real.pi)).indicator (fun φ ↦ (H φ) ^ 2) := by
      ext φ; by_cases h : φ ∈ Icc (-Real.pi) (2 * Real.pi) <;> simp [H_ext, h]
    rw [this]
    exact ((hH_cont.pow 2).integrableOn_Icc).integrable_indicator measurableSet_Icc
  have he2 : eLpNorm H_ext 2 volume = ENNReal.ofReal (Real.sqrt (∫ φ : ℝ, (H_ext φ) ^ 2)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (hH_cont.aestronglyMeasurable.indicator measurableSet_Icc),
      ENNReal.toReal_ofNat, one_div]
    have hlint : ∫⁻ φ : ℝ, ‖H_ext φ‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ φ : ℝ, (H_ext φ) ^ 2) := by
      calc
        ∫⁻ φ : ℝ, ‖H_ext φ‖ₑ ^ (2 : ℝ) = ∫⁻ φ : ℝ, ENNReal.ofReal ((H_ext φ) ^ 2) := by
          refine lintegral_congr fun φ ↦ ?_
          rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.rpow_two, sq,
            ← ENNReal.ofReal_mul (abs_nonneg _), ← sq, sq_abs]
        _ = ENNReal.ofReal (∫ φ : ℝ, (H_ext φ) ^ 2) :=
          (ofReal_integral_eq_lintegral_ofReal hint_sq
            (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
    rw [hlint, Real.sqrt_eq_rpow, ← one_div,
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num)]
  have hs_nn : 0 ≤ ∑ k ∈ Finset.Ico 1 M, (k : ℝ) ^ (1 - 2 / q) * |a k| ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hs_rpow :
      ENNReal.ofReal ((∑ k ∈ Finset.Ico 1 M,
          (k : ℝ) ^ (1 - 2 / q) * |a k| ^ 2) ^ (1 / 2 : ℝ)) =
        (∑ k ∈ Finset.Ico 1 M,
          ENNReal.ofReal ((k : ℝ) ^ (1 - 2 / q) * |a k| ^ 2)) ^ (1 / 2 : ℝ) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hs_nn (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  rw [he2, hH_ext_int, hH_int_zero_pi, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),
    ENNReal.ofReal_mul (Real.sqrt_nonneg 3), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, hs_rpow]
  congr 2
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Nat.max_eq_right (Finset.mem_Ico.1 hk).1]

/-- **Univariate Chebyshev Hardy–Littlewood–Sobolev inequality on finite sums**: for `2 ≤ q`, there
exists `C > 0` depending only on `q` such that for every `M : ℕ` and `a : ℕ → ℝ`,
`‖∑ k < M, a k T_k‖_{L^q(measureT)} ≤ C (∑ k < M, (max 1 k)^{1 - 2/q} |a k|^2)^{1/2}`. -/
theorem exists_eLpNorm_sum_normalizedChebyshevT_hls {q : ℝ} (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (a : ℕ → ℝ),
      eLpNorm (fun t ↦ ∑ k ∈ Finset.range M, a k * normalizedChebyshevT k t)
          (ENNReal.ofReal q) measureT ≤
        ENNReal.ofReal C *
          (∑ k ∈ Finset.range M,
            ENNReal.ofReal (((max 1 k : ℕ) : ℝ) ^ (1 - 2 / q) * |a k| ^ 2)) ^ (1 / 2 : ℝ) := by
  rcases hq.eq_or_lt with rfl | hq2
  · refine ⟨1, one_pos, fun M a ↦ ?_⟩
    have hnorm : ‖∑ k ∈ Finset.range M, a k • normalizedChebyshevTLp ℝ k‖ ^ 2 =
        ∑ k ∈ Finset.range M, |a k| ^ 2 := by
      rw [@norm_sq_eq_re_inner ℝ, orthonormal_normalizedChebyshevTLp_real.inner_sum]
      simp [sq]
    have hcoe : ⇑(∑ k ∈ Finset.range M, a k • normalizedChebyshevTLp ℝ k) =ᵐ[measureT]
        fun t ↦ ∑ k ∈ Finset.range M, a k * normalizedChebyshevT k t := by
      simpa only [coe_chebyshevTHilbertBasis, RCLike.algebraMap_eq_ofReal,
        Algebra.algebraMap_self, RingHom.id_apply] using
        coeFn_sum_chebyshevBasis (Finset.range M) a
    have hsum_Lp :
        eLpNorm (fun t ↦ ∑ k ∈ Finset.range M, a k * normalizedChebyshevT k t)
            (ENNReal.ofReal 2) measureT =
          (∑ k ∈ Finset.range M, ENNReal.ofReal (|a k| ^ 2)) ^ (1 / 2 : ℝ) := by
      rw [show ENNReal.ofReal 2 = 2 from by norm_num, ← eLpNorm_congr_ae hcoe,
        ← Lp.eNorm_def, ← ofReal_norm, ← Real.sqrt_sq (norm_nonneg _), hnorm,
        Real.sqrt_eq_rpow,
        ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num),
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    rw [hsum_Lp, ENNReal.ofReal_one, one_mul]
    simp
  -- Case `2 < q`: apply 1D Hardy–Littlewood–Sobolev via Riesz potential on `(0, π]`.
  have hq_pos : 0 < q := by linarith
  set α : ℝ := 1 / 2 - 1 / q
  have hα0 : 0 < α := by
    simp only [α, sub_pos, one_div]; exact inv_strictAnti₀ zero_lt_two hq2
  have hα1 : α < 1 := by simp only [α]; linarith [one_div_pos.2 hq_pos]
  set q_nn : ℝ≥0 := q.toNNReal
  have hpq : (q_nn : ℝ)⁻¹ = ((2 : ℝ≥0) : ℝ)⁻¹ - α / Module.finrank ℝ ℝ := by
    rw [Real.coe_toNNReal q hq_pos.le, Module.finrank_self]
    simp only [α, NNReal.coe_ofNat, one_div]
    ring
  obtain ⟨C_hls, hC_hls⟩ :=
    TauCeti.exists_eLpNorm_rieszPotential_le (E := ℝ) (F := ℝ) volume hα0
      (p := 2) (q := q_nn) (by norm_num) hpq
  set C_K : ℝ := (1 + 1 / (1 - α)) * Real.pi ^ (-α) + 2
  have hC_K_pos : 0 < C_K := by have := sub_pos.2 hα1; positivity
  set C : ℝ := 1 + C_K * (C_hls : ℝ) * Real.sqrt 3
  refine ⟨C, by positivity, fun M a ↦ ?_⟩
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  have hM1 : 1 ≤ M := Nat.pos_iff_ne_zero.2 hM
  have haesm_sum : AEStronglyMeasurable
      (fun t ↦ ∑ k ∈ Finset.range M, a k * normalizedChebyshevT k t) measureT :=
    Finset.aestronglyMeasurable_fun_sum (Finset.range M) fun k _ ↦
      (continuous_normalizedChebyshevT k).const_mul (a k) |>.aestronglyMeasurable
  rw [← eLpNorm_comp_measurePreserving haesm_sum measurePreserving_cos_chebyshev]
  have htrans : eLpNorm ((fun t ↦ ∑ k ∈ Finset.range M, a k * normalizedChebyshevT k t) ∘ Real.cos)
      (ENNReal.ofReal q) chebyshevAngleMeasure =
      eLpNorm (fun θ ↦ ∑ k ∈ Finset.range M, a k * normalizedChebyshevCosine k θ)
        (ENNReal.ofReal q) chebyshevAngleMeasure := by
    refine eLpNorm_congr_ae (Eventually.of_forall fun θ ↦ Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [normalizedChebyshevT_def, normalized_eval_T_real_cos_eq_normalizedChebyshevCosine]
  rw [htrans]
  set f₀ : ℝ → ℝ := fun θ ↦ a 0 * normalizedChebyshevCosine 0 θ
  set G : ℝ → ℝ := fun θ ↦ ∑ k ∈ Finset.Ico 1 M, a k * normalizedChebyshevCosine k θ
  have hsplit_fun : (fun θ ↦ ∑ k ∈ Finset.range M, a k * normalizedChebyshevCosine k θ) =
      f₀ + G := by
    ext θ
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hM1, Pi.add_apply]
  have htri : eLpNorm (f₀ + G) (ENNReal.ofReal q) chebyshevAngleMeasure ≤
      eLpNorm f₀ (ENNReal.ofReal q) chebyshevAngleMeasure +
        eLpNorm G (ENNReal.ofReal q) chebyshevAngleMeasure :=
    eLpNorm_add_le (by simpa using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ q))
  have hf₀_bound : eLpNorm f₀ (ENNReal.ofReal q) chebyshevAngleMeasure ≤ ENNReal.ofReal |a 0| := by
    have hf₀_eq : f₀ = fun _ ↦ a 0 / Real.sqrt Real.pi := by
      ext θ; simp [f₀, normalizedChebyshevCosine_zero, div_eq_mul_inv]
    have hmeas_ne : chebyshevAngleMeasure ≠ 0 := by
      intro h0
      have hvol : chebyshevAngleMeasure Set.univ = ENNReal.ofReal Real.pi := by
        rw [chebyshevAngleMeasure_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
      rw [h0, FunLike.coe_zero, Pi.zero_apply] at hvol
      exact (ENNReal.ofReal_pos.2 Real.pi_pos).ne' hvol.symm
    rw [hf₀_eq, eLpNorm_const (a 0 / Real.sqrt Real.pi)
      (ENNReal.ofReal_ne_zero_iff.2 hq_pos) hmeas_ne]
    have hmeas_univ : chebyshevAngleMeasure Set.univ = ENNReal.ofReal Real.pi := by
      rw [chebyshevAngleMeasure_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    rw [hmeas_univ, ENNReal.toReal_ofReal hq_pos.le,
      ← ofReal_norm, Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.2 Real.pi_pos),
      one_div]
    rw [ENNReal.ofReal_rpow_of_nonneg Real.pi_pos.le (inv_nonneg.2 hq_pos.le),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpi_le : Real.pi ^ q⁻¹ ≤ Real.sqrt Real.pi := by
      rw [Real.sqrt_eq_rpow, one_div]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three])
        (inv_anti₀ zero_lt_two hq2.le)
    calc
      |a 0| / Real.sqrt Real.pi * Real.pi ^ q⁻¹ ≤
          |a 0| / Real.sqrt Real.pi * Real.sqrt Real.pi := by gcongr
      _ = |a 0| := div_mul_cancel₀ _ (Real.sqrt_pos.2 Real.pi_pos).ne'
  set H : ℝ → ℝ := fun φ ↦ ∑ k ∈ Finset.Ico 1 M, (k : ℝ) ^ α * a k * normalizedChebyshevCosine k φ
  set H_ext : ℝ → ℝ := (Icc (-Real.pi) (2 * Real.pi)).indicator H
  have hG_pw : ∀ θ ∈ Ioc (0 : ℝ) Real.pi,
      ‖G θ‖ₑ ≤ ENNReal.ofReal C_K * TauCeti.rieszPotential volume α H_ext θ := by
    intro θ hθ
    rw [show G θ = ∫ φ in (θ - Real.pi)..(θ + Real.pi),
        chebyshevRieszKernel α M (θ - φ) * H φ from
      sum_normalizedChebyshevCosine_eq_integral_chebyshevRieszKernel α M a θ,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    calc
      ‖∫ φ in Ioc (θ - Real.pi) (θ + Real.pi), chebyshevRieszKernel α M (θ - φ) * H φ‖ₑ ≤
          ∫⁻ φ in Ioc (θ - Real.pi) (θ + Real.pi),
            ‖chebyshevRieszKernel α M (θ - φ) * H φ‖ₑ :=
        eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ φ in Ioc (θ - Real.pi) (θ + Real.pi),
            ENNReal.ofReal C_K * (‖θ - φ‖ₑ ^ (α - Module.finrank ℝ ℝ) * ‖H_ext φ‖ₑ) := by
        refine setLIntegral_mono_ae ?_ ?_
        · have hk : Measurable fun φ : ℝ ↦ ‖θ - φ‖ₑ ^ (α - Module.finrank ℝ ℝ) := by fun_prop
          have hHm : Measurable H_ext :=
            (continuous_finsetSum _ fun k _ ↦
              (continuous_normalizedChebyshevCosine k).const_mul _).measurable.indicator
              measurableSet_Icc
          exact (measurable_const.mul (hk.mul hHm.eNorm)).aemeasurable
        · have hne : ∀ᵐ φ ∂volume, φ ≠ θ := by
            rw [ae_iff]
            simp [measure_singleton]
          filter_upwards [hne] with φ hφne hφIoc
          have hdiff_ne : θ - φ ≠ 0 := sub_ne_zero.2 (Ne.symm hφne)
          have hdiff_abs : |θ - φ| ≤ Real.pi :=
            abs_le.2 ⟨by linarith [hφIoc.2], by linarith [hφIoc.1]⟩
          have hφ_in_box : φ ∈ Icc (-Real.pi) (2 * Real.pi) :=
            ⟨by linarith [hθ.1, hφIoc.1], by linarith [hθ.2, hφIoc.2]⟩
          have hH_eq : H_ext φ = H φ := Set.indicator_of_mem hφ_in_box H
          rw [eNorm_mul, hH_eq]
          have hK_enorm : ‖chebyshevRieszKernel α M (θ - φ)‖ₑ ≤
              ENNReal.ofReal C_K * ‖θ - φ‖ₑ ^ (α - Module.finrank ℝ ℝ) := by
            rw [← ofReal_norm, Real.norm_eq_abs, Module.finrank_self, Nat.cast_one]
            refine (ENNReal.ofReal_le_ofReal
              (abs_chebyshevRieszKernel_le hα0 hα1 M hdiff_ne hdiff_abs)).trans_eq ?_
            rw [ENNReal.ofReal_mul hC_K_pos.le, ← ofReal_norm, Real.norm_eq_abs,
              ENNReal.ofReal_rpow_of_pos (abs_pos.2 hdiff_ne)]
          calc
            ‖chebyshevRieszKernel α M (θ - φ)‖ₑ * ‖H φ‖ₑ ≤
                (ENNReal.ofReal C_K * ‖θ - φ‖ₑ ^ (α - Module.finrank ℝ ℝ)) * ‖H φ‖ₑ := by gcongr
            _ = ENNReal.ofReal C_K * (‖θ - φ‖ₑ ^ (α - Module.finrank ℝ ℝ) * ‖H φ‖ₑ) := by ring
      _ = ENNReal.ofReal C_K *
            ∫⁻ φ in Ioc (θ - Real.pi) (θ + Real.pi),
              ‖θ - φ‖ₑ ^ (α - Module.finrank ℝ ℝ) * ‖H_ext φ‖ₑ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal C_K * TauCeti.rieszPotential volume α H_ext θ := by
        rw [TauCeti.rieszPotential_def]
        exact mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) bot_le
  have hG_norm : eLpNorm G (ENNReal.ofReal q) chebyshevAngleMeasure ≤
      ENNReal.ofReal (C_K * (C_hls : ℝ)) * eLpNorm H_ext 2 volume := by
    have h1 : eLpNorm G (ENNReal.ofReal q) chebyshevAngleMeasure ≤
        eLpNorm (fun θ ↦ ENNReal.ofReal C_K * TauCeti.rieszPotential volume α H_ext θ)
          (ENNReal.ofReal q) chebyshevAngleMeasure := by
      refine eLpNorm_mono_eNorm_ae
        (Finset.aestronglyMeasurable_fun_sum (Finset.Ico 1 M) fun k _ ↦
          (continuous_normalizedChebyshevCosine k).const_mul (a k) |>.aestronglyMeasurable) ?_
      rw [chebyshevAngleMeasure_def]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      simpa [eNorm_eq_self] using hG_pw θ hθ
    have h2 : eLpNorm (fun θ ↦ ENNReal.ofReal C_K * TauCeti.rieszPotential volume α H_ext θ)
        (ENNReal.ofReal q) chebyshevAngleMeasure ≤
        ENNReal.ofReal C_K *
          eLpNorm (TauCeti.rieszPotential volume α H_ext) (q_nn : ℝ≥0∞) volume := by
      have haesm_rp : AEStronglyMeasurable (TauCeti.rieszPotential volume α H_ext) volume := by
        refine (TauCeti.aemeasurable_rieszPotential ?_).aestronglyMeasurable
        exact ((continuous_finsetSum _ fun k _ ↦
          (continuous_normalizedChebyshevCosine k).const_mul _).aestronglyMeasurable.indicator
          measurableSet_Icc).eNorm
      rw [eLpNorm_const_mul_ennreal (haesm_rp.mono_measure (by
          rw [chebyshevAngleMeasure_def]; exact Measure.restrict_le_self)),
        show (q_nn : ℝ≥0∞) = ENNReal.ofReal q from rfl]
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      rw [chebyshevAngleMeasure_def]
      exact eLpNorm_mono_measure _ Measure.restrict_le_self
    calc
      eLpNorm G (ENNReal.ofReal q) chebyshevAngleMeasure ≤
          ENNReal.ofReal C_K * eLpNorm (TauCeti.rieszPotential volume α H_ext) q_nn volume :=
        h1.trans h2
      _ ≤ ENNReal.ofReal C_K * ((C_hls : ℝ≥0∞) * eLpNorm H_ext 2 volume) := by
        gcongr; exact hC_hls H_ext
      _ = ENNReal.ofReal (C_K * (C_hls : ℝ)) * eLpNorm H_ext 2 volume := by
        rw [← mul_assoc, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hC_K_pos.le]
  have hH_ext_norm := eLpNorm_H_ext_two_eq α (by simp [α]; ring) M a
  set S_tot : ℝ≥0∞ :=
    ∑ k ∈ Finset.range M, ENNReal.ofReal (((max 1 k : ℕ) : ℝ) ^ (1 - 2 / q) * |a k| ^ 2)
  have h0_le : ENNReal.ofReal |a 0| ≤ S_tot ^ (1 / 2 : ℝ) := by
    have hterm0 : ENNReal.ofReal (((max 1 0 : ℕ) : ℝ) ^ (1 - 2 / q) * |a 0| ^ 2) ≤ S_tot :=
      Finset.single_le_sum (f := fun k ↦
        ENNReal.ofReal (((max 1 k : ℕ) : ℝ) ^ (1 - 2 / q) * |a k| ^ 2))
        (fun _ _ ↦ bot_le) (Finset.mem_range.2 hM1)
    have h0_eq : ENNReal.ofReal |a 0| =
        (ENNReal.ofReal (((max 1 0 : ℕ) : ℝ) ^ (1 - 2 / q) * |a 0| ^ 2)) ^ (1 / 2 : ℝ) := by
      have hsub : |a 0| = (|a 0| ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (abs_nonneg _)]
      calc
        ENNReal.ofReal |a 0| = ENNReal.ofReal ((|a 0| ^ 2) ^ (1 / 2 : ℝ)) :=
          congrArg ENNReal.ofReal hsub
        _ = (ENNReal.ofReal (|a 0| ^ 2)) ^ (1 / 2 : ℝ) :=
          (ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm
        _ = (ENNReal.ofReal (((max 1 0 : ℕ) : ℝ) ^ (1 - 2 / q) * |a 0| ^ 2)) ^ (1 / 2 : ℝ) := by
          simp
    rw [h0_eq]
    exact ENNReal.rpow_le_rpow hterm0 (by norm_num)
  have hIco_le :
      (∑ k ∈ Finset.Ico 1 M,
        ENNReal.ofReal (((max 1 k : ℕ) : ℝ) ^ (1 - 2 / q) * |a k| ^ 2)) ^ (1 / 2 : ℝ) ≤
      S_tot ^ (1 / 2 : ℝ) :=
    ENNReal.rpow_le_rpow
      (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hk).2)
        fun _ _ _ ↦ bot_le)
      (by norm_num)
  rw [hsplit_fun]
  calc
    eLpNorm (f₀ + G) (ENNReal.ofReal q) chebyshevAngleMeasure ≤
        eLpNorm f₀ (ENNReal.ofReal q) chebyshevAngleMeasure +
          eLpNorm G (ENNReal.ofReal q) chebyshevAngleMeasure := htri
    _ ≤ ENNReal.ofReal |a 0| +
          ENNReal.ofReal (C_K * (C_hls : ℝ)) * (ENNReal.ofReal (Real.sqrt 3) *
            (∑ k ∈ Finset.Ico 1 M,
              ENNReal.ofReal (((max 1 k : ℕ) : ℝ) ^ (1 - 2 / q) * |a k| ^ 2)) ^ (1 / 2 : ℝ)) := by
      gcongr
      exact hG_norm.trans_eq (by rw [hH_ext_norm])
    _ ≤ 1 * S_tot ^ (1 / 2 : ℝ) +
          ENNReal.ofReal (C_K * (C_hls : ℝ) * Real.sqrt 3) * S_tot ^ (1 / 2 : ℝ) := by
      rw [one_mul, ← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hC_K_pos.le (NNReal.coe_nonneg _))]
      exact add_le_add h0_le (by gcongr)
    _ = ENNReal.ofReal C * S_tot ^ (1 / 2 : ℝ) := by
      rw [← add_mul, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]

/-- **Univariate Chebyshev Hardy–Littlewood–Sobolev inequality on `L²(measureT)`**: for `2 ≤ q`,
there exists `C > 0` depending only on `q` such that every `h ∈ L²(measureT)` satisfies
`‖h‖_{L^q(measureT)} ≤ C (∑' k, (max 1 k)^{1 - 2/q} |⟨T_k, h⟩|^2)^{1/2}`. -/
theorem exists_eLpNorm_univarChebyshev_hls {q : ℝ} (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : Lp ℝ 2 measureT,
      eLpNorm h (ENNReal.ofReal q) measureT ≤
        ENNReal.ofReal C *
          (∑' k : ℕ, ENNReal.ofReal
            (((max 1 k : ℕ) : ℝ) ^ (1 - 2 / q) *
              |(chebyshevTHilbertBasis ℝ).repr h k| ^ 2)) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hCpos, hC⟩ := exists_eLpNorm_sum_normalizedChebyshevT_hls hq
  exact ⟨C, hCpos, fun h ↦ eLpNorm_univar_le_of_finset_bound
    (fun k ↦ ((max 1 k : ℕ) : ℝ) ^ (1 - 2 / q) * |(chebyshevTHilbertBasis ℝ).repr h k| ^ 2)
    C (1 / 2) (by norm_num) h (fun M ↦ hC M _)⟩

end PaperLib.MeasureTheory
