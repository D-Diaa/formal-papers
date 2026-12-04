/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.MicroscopicUndercrowdingCore

import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Unconditional Inverse Singular-Value Moments and Spectral Distortion Bounds

Building on the unconditional dyadic backward-induction undercrowding theorem in
`PaperLib.Probability.RandomMatrix.MicroscopicUndercrowdingCore`, this module establishes under
standard Lean axioms (with zero `HasMicroESYCounting` hypotheses and independent of eigenvector
delocalization):

1. **Unconditional inverse-singular-value undercrowding tail**:
   `ProbabilityTheory.HasSymmEntryLaw.measureReal_inv_singularValues_ge_le_uncond` across all
   indices $1 \le k \le n$ and scales $C_B \le s$, $s k \le n$.
2. **Unconditional bulk singular-value and inverse-singular-value $p$-th moments**:
   `ProbabilityTheory.HasSymmEntryLaw.integral_singularValues_sub_rpow_le_uncond` and
   `ProbabilityTheory.HasSymmEntryLaw.integral_inv_singularValues_rpow_le_uncond` for all
   $1 \le k \le n$ and all real $p > 0$.
3. **Spectral distortion $p$-th moments parameterized by overcrowding**:
   `ProbabilityTheory.HasSymmEntryLaw.integral_spectralDistortionNorm_inv_of_inv_le` and
   `ProbabilityTheory.HasSymmEntryLaw.integral_spectralDistortionNorm_inv_rpow_le`, bounding
   $\mathbb{E}[(\|A^{-1}\|_\ast / \sigma_0(A^{-1}))^p]$ uniformly in $n$ from `HasSymmEntryLaw`,
   `IsSubgaussianUnitVar`, and the complementary overcrowding tail at
   $k / (C_{\mathrm{ov}} \sqrt{n})$.
4. **`[Nontrivial]` positive and hypothesis-sharpness witnesses**:
   Rademacher and Gaussian product-measure moment witnesses plus a singular diagonal matrix
   witness demonstrating non-unit inverse degeneration.

## Main declarations

* `ProbabilityTheory.HasSymmEntryLaw.measureReal_inv_singularValues_ge_le_uncond`
* `ProbabilityTheory.HasSymmEntryLaw.integral_singularValues_sub_rpow_le_uncond`
* `ProbabilityTheory.HasSymmEntryLaw.integral_inv_singularValues_rpow_le_uncond`
* `ProbabilityTheory.HasSymmEntryLaw.integral_spectralDistortionNorm_inv_of_inv_le`
* `ProbabilityTheory.HasSymmEntryLaw.integral_spectralDistortionNorm_inv_rpow_le`
* `ProbabilityTheory.rademacher_symm_inv_singularValues_moment_witness`
* `ProbabilityTheory.gaussian_symm_inv_singularValues_moment_witness`
* `ProbabilityTheory.singular_diag_inv_singularValues_zero`
-/

public section
noncomputable section

open PaperLib.ProbabilityTheory
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### 1. Unconditional inverse-singular-value undercrowding and bulk $p$-th moments -/

section UnconditionalBulkMoments

open MeasureTheory TauCeti.Probability

private lemma matrix_inv_eq_zero_of_not_isUnit_aux {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (h : ¬ IsUnit M) : M⁻¹ = 0 := by
  have hdet : ¬ IsUnit M.det := fun hd ↦ h ((Matrix.isUnit_iff_isUnit_det M).mpr hd)
  rw [Matrix.inv_def, Ring.inverse_non_unit _ hdet, zero_smul]

private lemma inv_singularValues_le_singularValues_sub {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    Real.sqrt n / ((M⁻¹).toEuclideanLin.singularValues (k - 1) * k) ≤
      M.toEuclideanLin.singularValues (n - k) * Real.sqrt n / k := by
  by_cases hunit : IsUnit M
  · let i : Fin n := ⟨k - 1, by omega⟩
    have hinv_eq := Matrix.singularValues_inv_apply hunit i
    have hirev : (i.rev : ℕ) = n - k := by simp only [i, Fin.val_rev]; omega
    rw [show (k - 1 : ℕ) = (i : ℕ) from rfl, hinv_eq, hirev]
    have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hunit
    have hpos : 0 < M.toEuclideanLin.singularValues (n - k) := by
      refine (LinearMap.injective_iff_forall_lt_finrank_singularValues_pos _).mp (fun x y hxy ↦ ?_)
        (n - k) (by rw [finrank_euclideanSpace_fin]; omega)
      have hm := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ M⁻¹ *ᵥ v.ofLp) hxy
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec] at hm
      exact WithLp.ofLp_injective 2 hm
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    field_simp [hpos.ne', hk_ne]; exact le_rfl
  · have hinv0 : (M⁻¹).toEuclideanLin.singularValues (k - 1) = 0 := by
      rw [matrix_inv_eq_zero_of_not_isUnit_aux hunit]
      exact le_antisymm ((Matrix.singularValues_le_l2_opNorm 0 ⟨k - 1, by omega⟩).trans_eq
        norm_zero) (LinearMap.singularValues_nonneg _ _)
    rw [hinv0, zero_mul, div_zero]
    exact div_nonneg (mul_nonneg (LinearMap.singularValues_nonneg _ _) (Real.sqrt_nonneg _))
      (Nat.cast_nonneg _)

/-- **Unconditional inverse-singular-value undercrowding tail**: for every sub-Gaussian parameter
$B \in \mathbb{R}$, there exist constants $C > 0$, $C_0 > 0$, and $c > 0$ (depending only on $B$)
such that for every $1 \le k \le n$, $s \ge C$, $s k \le n$, and $A \sim \mathrm{Sym}_n(\mu)$ with
$\mu \in \Gamma_B$,
$\mathbb{P}(\sqrt{n} / (\sigma_{k-1}(A^{-1}) k) \ge s) \le C_0 \exp(-c \sqrt{s k})$. -/
theorem HasSymmEntryLaw.measureReal_inv_singularValues_ge_le_uncond (B : ℝ) :
    ∃ C > 0, ∃ C₀ > 0, ∃ c > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ},
      1 ≤ k → k ≤ n →
      ∀ {A : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} {P : Measure Ω},
      HasSymmEntryLaw A μ P → IsSubgaussianUnitVar id μ B →
      ∀ {s : ℝ}, C ≤ s → s * k ≤ n →
      P.real {ω | s ≤ Real.sqrt n / (((A ω)⁻¹).toEuclideanLin.singularValues (k - 1) * k)} ≤
        C₀ * Real.exp (-(c * Real.sqrt (s * k))) := by
  obtain ⟨C, hC, C₀, hC₀, c, hc, hbd⟩ :=
    HasSymmEntryLaw.measureReal_singularValues_sub_ge_le_uncond B
  refine ⟨C, hC, C₀, hC₀, c, hc, fun {Ω} _ {n k} hk1 hkn {A μ P} hA hμ {s} hs hsk ↦ ?_⟩
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hk1.trans hkn)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsub : {ω | s ≤ Real.sqrt n / (((A ω)⁻¹).toEuclideanLin.singularValues (k - 1) * k)} ⊆
      {ω | s * k / Real.sqrt n ≤ (A ω).toEuclideanLin.singularValues (n - k)} := fun ω hω ↦ by
    have h1 := hω.trans (inv_singularValues_le_singularValues_sub hk1 hkn (A ω))
    rw [Set.mem_ofPred_eq, div_le_iff₀ hsqrt_pos]
    linarith [(le_div_iff₀ hk_pos).mp h1]
  exact (measureReal_mono hsub (measure_ne_top P _)).trans (hbd hk1 hkn hA hμ hs hsk)

private lemma integral_singularValues_sub_rpow_le_of_tail
    {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} {P : Measure Ω} {B : ℝ}
    (hA : HasSymmEntryLaw A μ P) (hμ : IsSubgaussianUnitVar id μ B)
    {p C C₀ c₁ : ℝ} (hp : 0 < p) (hC : 4 ≤ C) (hC₀ : 0 < C₀) (hc₁ : 0 < c₁)
    (htail : ∀ s : ℝ, C ≤ s → s * k ≤ n →
      P.real {ω | s * k / Real.sqrt n ≤ (A ω).toEuclideanLin.singularValues (n - k)} ≤
        C₀ * Real.exp (-(c₁ * Real.sqrt (s * k)))) :
    Integrable (fun ω ↦ ((A ω).toEuclideanLin.singularValues (n - k) * Real.sqrt n / k) ^ p) P ∧
      ∫ ω, ((A ω).toEuclideanLin.singularValues (n - k) * Real.sqrt n / k) ^ p ∂P ≤
        max (C ^ p * (2 * Real.exp 4 * Real.Gamma (p / 2 + 1) * (64 * B) ^ p))
          ((C ^ p + max C₀ (Real.exp (c₁ * Real.sqrt C)) * Real.Gamma (2 * p + 1) / c₁ ^ (2 * p)) +
            Real.sqrt (2 * Real.exp 4 * Real.Gamma (p + 1) * (64 * B) ^ (2 * p)) *
              Real.sqrt C₀ * ((Nat.ceil (2 * p)).factorial / (c₁ / 2) ^ (Nat.ceil (2 * p)))) := by
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  have hB_pos : 0 < B := hμ.pos_bound
  have hk_real : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hk1.trans hkn)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hC_pos : 0 < C := by linarith
  let M1 : ℝ := 2 * Real.exp 4 * Real.Gamma (p / 2 + 1) * (64 * B) ^ p
  let M2 : ℝ := 2 * Real.exp 4 * Real.Gamma (p + 1) * (64 * B) ^ (2 * p)
  have hM2 : 0 ≤ M2 := by positivity
  let B₂ : ℝ := max C₀ (Real.exp (c₁ * Real.sqrt C))
  let m : ℕ := Nat.ceil (2 * p)
  let Y : Ω → ℝ := fun ω ↦ (A ω).toEuclideanLin.singularValues (n - k) * Real.sqrt n / k
  have hY_nn (ω : Ω) : 0 ≤ Y ω :=
    div_nonneg (mul_nonneg (LinearMap.singularValues_nonneg _ _) hsqrt_pos.le) (Nat.cast_nonneg _)
  have hY_meas : Measurable Y :=
    (((Matrix.measurable_singularValues_apply (n - k)).comp hA.measurable).mul measurable_const).div
      measurable_const
  have hY_le_op (ω : Ω) : Y ω ≤ Real.sqrt n * ‖A ω‖ / k := by
    have hsing : (A ω).toEuclideanLin.singularValues (n - k) ≤ ‖A ω‖ :=
      Matrix.singularValues_le_l2_opNorm (A ω) ⟨n - k, by omega⟩
    dsimp only [Y]; rw [mul_comm (Real.sqrt n) ‖A ω‖]; gcongr
  have hYp_int : Integrable (fun ω ↦ Y ω ^ p) P := by
    refine ((HasSymmEntryLaw.integrable_l2_opNorm_rpow hA hμ hp).const_mul
      ((Real.sqrt n / k) ^ p)).mono'
      (hY_meas.pow_const p).aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hY_nn ω) p),
      ← Real.mul_rpow (by positivity) (norm_nonneg _)]
    exact Real.rpow_le_rpow (hY_nn ω) ((hY_le_op ω).trans_eq (by ring)) hp.le
  refine ⟨hYp_int, ?_⟩
  by_cases hkn_C : (n : ℝ) < C * k
  · have hY_bd (ω : Ω) : Y ω ^ p ≤ (C / Real.sqrt n) ^ p * ‖A ω‖ ^ p := by
      have h1 : Y ω ≤ (C / Real.sqrt n) * ‖A ω‖ := by
        have hnk : (n : ℝ) / k ≤ C := (div_le_iff₀ hk_pos).mpr hkn_C.le
        have hrw : Real.sqrt n * ‖A ω‖ / k = ((n : ℝ) / k) / Real.sqrt n * ‖A ω‖ := by
          field_simp [hsqrt_pos.ne']; rw [Real.sq_sqrt hn_pos.le]; ring
        exact (hY_le_op ω).trans (by rw [hrw]; gcongr)
      calc Y ω ^ p ≤ ((C / Real.sqrt n) * ‖A ω‖) ^ p := Real.rpow_le_rpow (hY_nn ω) h1 hp.le
        _ = (C / Real.sqrt n) ^ p * ‖A ω‖ ^ p := Real.mul_rpow (by positivity) (norm_nonneg _)
    have hint_le : ∫ ω, Y ω ^ p ∂P ≤ (C / Real.sqrt n) ^ p * ∫ ω, ‖A ω‖ ^ p ∂P := by
      rw [← integral_const_mul]
      exact integral_mono hYp_int
        ((HasSymmEntryLaw.integrable_l2_opNorm_rpow hA hμ hp).const_mul _) hY_bd
    have hmul_le : (C / Real.sqrt n) ^ p * (M1 * (n : ℝ) ^ (p / 2)) = C ^ p * M1 := by
      rw [Real.div_rpow hC_pos.le hsqrt_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le,
        show (1 / 2 : ℝ) * p = p / 2 by ring]
      have hnp : (n : ℝ) ^ (p / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      field_simp [hnp]
    exact (hint_le.trans (mul_le_mul_of_nonneg_left
      (HasSymmEntryLaw.integral_l2_opNorm_rpow_le hA hμ hp)
      (by positivity))).trans_eq hmul_le |>.trans (le_max_left _ _)
  · push Not at hkn_C
    let Z₂ : Ω → ℝ := fun ω ↦ if C < Y ω ∧ Y ω ≤ (n : ℝ) / k then Y ω else 0
    let E₃ : Set Ω := {ω | (n : ℝ) / k < Y ω}
    have hZ₂_nn (ω : Ω) : 0 ≤ Z₂ ω := by dsimp only [Z₂]; split_ifs; exacts [hY_nn ω, le_rfl]
    have hZ₂_meas : Measurable Z₂ := hY_meas.ite ((measurableSet_lt measurable_const hY_meas).inter
      (measurableSet_le hY_meas measurable_const)) measurable_const
    have hE₃_meas : MeasurableSet E₃ := measurableSet_lt measurable_const hY_meas
    have hZ₂_int : Integrable (fun ω ↦ Z₂ ω ^ p) P :=
      hYp_int.mono' (hZ₂_meas.pow_const p).aestronglyMeasurable (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hZ₂_nn ω) p)]
        refine Real.rpow_le_rpow (hZ₂_nn ω) ?_ hp.le
        dsimp only [Z₂]; split_ifs; exacts [le_rfl, hY_nn ω])
    have hE₃_int : Integrable (E₃.indicator (fun ω ↦ Y ω ^ p)) P := hYp_int.indicator hE₃_meas
    have hsplit (ω : Ω) : Y ω ^ p ≤ C ^ p + Z₂ ω ^ p + E₃.indicator (fun ω ↦ Y ω ^ p) ω := by
      have h0a := Real.rpow_nonneg (hZ₂_nn ω) p
      have h0b : 0 ≤ E₃.indicator (fun ω ↦ Y ω ^ p) ω :=
        Set.indicator_nonneg (fun (x : Ω) _ ↦ Real.rpow_nonneg (hY_nn x) p) ω
      have hCp : 0 ≤ C ^ p := by positivity
      by_cases h1 : Y ω ≤ C
      · have := Real.rpow_le_rpow (hY_nn ω) h1 hp.le; linarith
      · push Not at h1
        by_cases h2 : Y ω ≤ (n : ℝ) / k
        · have hZ : Z₂ ω = Y ω := by
            dsimp only [Z₂]; split_ifs with hc; exacts [rfl, False.elim (hc ⟨h1, h2⟩)]
          rw [hZ]; linarith
        · push Not at h2; rw [Set.indicator_of_mem h2]; linarith
    have hint_split : ∫ ω, Y ω ^ p ∂P ≤
        C ^ p + (∫ ω, Z₂ ω ^ p ∂P) + ∫ ω, E₃.indicator (fun ω ↦ Y ω ^ p) ω ∂P := by
      have h1 := integral_mono hYp_int (((integrable_const (C ^ p)).add hZ₂_int).add hE₃_int) hsplit
      have hadd1 := integral_add ((integrable_const (C ^ p)).add hZ₂_int) hE₃_int
      have hadd2 := integral_add (integrable_const (C ^ p)) hZ₂_int
      simp only [Pi.add_apply, integral_const, smul_eq_mul, Measure.real, measure_univ,
        ENNReal.toReal_one, one_mul] at h1 hadd1 hadd2 ⊢
      linarith
    let W₂ : Ω → ℂ := fun ω ↦ ((c₁ ^ 2 * Z₂ ω : ℝ) : ℂ)
    have hW₂_meas : AEMeasurable W₂ P :=
      (Complex.continuous_ofReal.measurable.comp (measurable_const.mul hZ₂_meas)).aemeasurable
    have hW₂_tail : HasSubexpTail W₂ P (1 / 2) B₂ := by
      refine (hasSubexpTail_def _ _ _ _).mpr ⟨by norm_num, by positivity, fun t ht ↦ ?_⟩
      have hnormW (ω : Ω) : ‖W₂ ω‖ = c₁ ^ 2 * Z₂ ω := by
        simp only [W₂, Complex.norm_real, Real.norm_eq_abs]
        exact abs_of_nonneg (mul_nonneg (sq_nonneg c₁) (hZ₂_nn ω))
      let s : ℝ := t / c₁ ^ 2
      have hsqrt_eq : c₁ * Real.sqrt s = t ^ ((1 : ℝ) / 2) := by
        dsimp only [s]; rw [Real.sqrt_div ht, Real.sqrt_sq hc₁.le, mul_div_cancel₀ _ hc₁.ne',
          Real.sqrt_eq_rpow]
      by_cases hsC : s ≤ C
      · calc P.real {ω | t ≤ ‖W₂ ω‖} ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _)
          _ = Real.exp (c₁ * Real.sqrt C) * Real.exp (-(c₁ * Real.sqrt C)) := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]; simp [Measure.real, measure_univ]
          _ ≤ B₂ * Real.exp (-(t ^ ((1 : ℝ) / 2))) := by
              rw [← hsqrt_eq]
              exact mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (neg_le_neg
                (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsC) hc₁.le)))
                (Real.exp_pos _).le (by positivity)
      · push Not at hsC
        by_cases hsnk : s ≤ (n : ℝ) / k
        · have hsub : {ω | t ≤ ‖W₂ ω‖} ⊆
              {ω | s * k / Real.sqrt n ≤ (A ω).toEuclideanLin.singularValues (n - k)} := by
            intro ω hω; rw [Set.mem_ofPred_eq, hnormW] at hω
            have hsZ : s ≤ Z₂ ω := (div_le_iff₀' (sq_pos_of_pos hc₁)).mpr hω
            have hsY : s ≤ Y ω := by
              dsimp only [Z₂] at hsZ; split_ifs at hsZ; exacts [hsZ, by linarith]
            dsimp only [Y] at hsY; rw [Set.mem_ofPred_eq, div_le_iff₀ hsqrt_pos]
            have := (le_div_iff₀ hk_pos).mp hsY; linarith
          refine (measureReal_mono hsub (measure_ne_top P _)).trans
            ((htail s hsC.le ((le_div_iff₀ hk_pos).mp hsnk)).trans ?_)
          rw [← hsqrt_eq]
          have hsk_ge : s ≤ s * k := le_mul_of_one_le_right (div_nonneg ht (sq_nonneg _)) hk_real
          exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (neg_le_neg
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsk_ge) hc₁.le)))
            (Real.exp_pos _).le (by positivity)
        · push Not at hsnk
          have hempty : {ω | t ≤ ‖W₂ ω‖} = ∅ := by
            ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hnormW]
            have hZ_le : Z₂ ω ≤ (n : ℝ) / k := by
              dsimp only [Z₂]; split_ifs with hc; exacts [hc.2, by positivity]
            exact (lt_div_iff₀' (sq_pos_of_pos hc₁)).mp (hZ_le.trans_lt hsnk)
          rw [hempty, measureReal_empty]; positivity
    have hW₂_mom := hW₂_tail.integral_norm_rpow_le hW₂_meas hp
    have hW₂_eq : ∫ ω, ‖W₂ ω‖ ^ p ∂P = c₁ ^ (2 * p) * ∫ ω, Z₂ ω ^ p ∂P := by
      have hfun : (fun ω ↦ ‖W₂ ω‖ ^ p) = fun ω ↦ c₁ ^ (2 * p) * Z₂ ω ^ p := by
        ext ω; simp only [W₂, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (sq_nonneg c₁) (hZ₂_nn ω))]
        rw [Real.mul_rpow (sq_nonneg c₁) (hZ₂_nn ω), ← Real.rpow_natCast c₁ 2,
          ← Real.rpow_mul hc₁.le]; norm_num
      rw [hfun, integral_const_mul]
    rw [hW₂_eq, show p / ((1 : ℝ) / 2) + 1 = 2 * p + 1 by ring] at hW₂_mom
    have hZ₂_bound : ∫ ω, Z₂ ω ^ p ∂P ≤ B₂ * Real.Gamma (2 * p + 1) / c₁ ^ (2 * p) :=
      (le_div_iff₀' (Real.rpow_pos_of_pos hc₁ _)).mpr hW₂_mom
    have hE₃_prob : P.real E₃ ≤ C₀ * Real.exp (-(c₁ * Real.sqrt n)) := by
      have hsub : E₃ ⊆
          {ω | (n : ℝ) / Real.sqrt n ≤ (A ω).toEuclideanLin.singularValues (n - k)} := by
        intro ω hω; rw [Set.mem_ofPred_eq] at hω ⊢
        have h2 := (le_div_iff₀ hk_pos).mp (show (n : ℝ) / k ≤ Y ω from hω.le)
        rw [div_mul_cancel₀ _ hk_pos.ne'] at h2
        rw [div_le_iff₀ hsqrt_pos]; exact h2
      have hcon := htail ((n : ℝ) / k) ((le_div_iff₀ hk_pos).mpr hkn_C)
        (by rw [div_mul_cancel₀ _ hk_pos.ne'])
      rw [div_mul_cancel₀ _ hk_pos.ne'] at hcon
      exact (measureReal_mono hsub (measure_ne_top P _)).trans hcon
    have hE₃_bound : ∫ ω, E₃.indicator (fun ω ↦ Y ω ^ p) ω ∂P ≤
        Real.sqrt M2 * Real.sqrt C₀ * ((m.factorial : ℝ) / (c₁ / 2) ^ m) := by
      have hpt (ω : Ω) : ENNReal.ofReal (E₃.indicator (fun ω ↦ Y ω ^ p) ω) ≤
          ENNReal.ofReal ((n : ℝ) ^ (p / 2)) *
            (ENNReal.ofReal (‖A ω‖ ^ p) * E₃.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) := by
        by_cases hω : ω ∈ E₃
        · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, mul_one,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hn_pos.le _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : Y ω ≤ Real.sqrt n * ‖A ω‖ :=
            (hY_le_op ω).trans (div_le_self (by positivity) hk_real)
          calc Y ω ^ p ≤ (Real.sqrt n * ‖A ω‖) ^ p := Real.rpow_le_rpow (hY_nn ω) h1 hp.le
            _ = (n : ℝ) ^ (p / 2) * ‖A ω‖ ^ p := by
                rw [Real.mul_rpow hsqrt_pos.le (norm_nonneg _), Real.sqrt_eq_rpow,
                  ← Real.rpow_mul hn_pos.le, show (1 / 2 : ℝ) * p = p / 2 by ring]
        · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, ENNReal.ofReal_zero,
            mul_zero, mul_zero]
      have hf_meas : Measurable (fun ω ↦ ENNReal.ofReal (‖A ω‖ ^ p)) :=
        ((Matrix.measurable_l2_opNorm.comp hA.measurable).pow_const p).ennreal_ofReal
      have hg_meas : Measurable (E₃.indicator (fun _ : Ω ↦ (1 : ℝ≥0∞))) :=
        measurable_const.indicator hE₃_meas
      have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
        hf_meas.aemeasurable hg_meas.aemeasurable
      have hf2 : ∫⁻ ω, ENNReal.ofReal (‖A ω‖ ^ p) ^ (2 : ℝ) ∂P ≤
          ENNReal.ofReal (M2 * (n : ℝ) ^ p) := by
        have hfun : (fun ω ↦ ENNReal.ofReal (‖A ω‖ ^ p) ^ (2 : ℝ)) =
            fun ω ↦ ENNReal.ofReal (‖A ω‖ ^ (2 * p)) := by
          ext ω; rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.rpow_nonneg (norm_nonneg _) p) 2,
            ← Real.rpow_natCast (_ ^ p) 2, ← Real.rpow_mul (norm_nonneg _),
            show p * ((2 : ℕ) : ℝ) = 2 * p by push_cast; ring]
        rw [hfun, ← ofReal_integral_eq_lintegral_ofReal
          (HasSymmEntryLaw.integrable_l2_opNorm_rpow hA hμ (by positivity))
          (ae_of_all P fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
        exact ENNReal.ofReal_le_ofReal (by
          simpa [show (2 * p) / 2 = p by ring] using
            HasSymmEntryLaw.integral_l2_opNorm_rpow_le hA hμ (q := 2 * p) (by positivity))
      have hg2 : ∫⁻ ω, (E₃.indicator (fun _ : Ω ↦ (1 : ℝ≥0∞)) ω) ^ (2 : ℝ) ∂P ≤
          ENNReal.ofReal (C₀ * Real.exp (-(c₁ * Real.sqrt n))) := by
        have hfun : (fun ω ↦ (E₃.indicator (fun _ : Ω ↦ (1 : ℝ≥0∞)) ω) ^ (2 : ℝ)) =
            E₃.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
          ext ω; by_cases hω : ω ∈ E₃ <;> simp [hω]
        rw [hfun, lintegral_indicator hE₃_meas, setLIntegral_const, one_mul,
          ← ENNReal.ofReal_toReal (measure_ne_top P E₃)]
        exact ENNReal.ofReal_le_ofReal hE₃_prob
      have hprod_nn : 0 ≤ Real.sqrt (M2 * (n : ℝ) ^ p) *
          Real.sqrt (C₀ * Real.exp (-(c₁ * Real.sqrt n))) * (n : ℝ) ^ (p / 2) := by positivity
      have hlint : ∫⁻ ω, ENNReal.ofReal (E₃.indicator (fun ω ↦ Y ω ^ p) ω) ∂P ≤
          ENNReal.ofReal (Real.sqrt (M2 * (n : ℝ) ^ p) *
            Real.sqrt (C₀ * Real.exp (-(c₁ * Real.sqrt n))) * (n : ℝ) ^ (p / 2)) := by
        calc ∫⁻ ω, ENNReal.ofReal (E₃.indicator (fun ω ↦ Y ω ^ p) ω) ∂P
            ≤ ∫⁻ ω, ENNReal.ofReal ((n : ℝ) ^ (p / 2)) *
                (ENNReal.ofReal (‖A ω‖ ^ p) * E₃.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) ∂P :=
              lintegral_mono hpt
          _ = ENNReal.ofReal ((n : ℝ) ^ (p / 2)) *
                ∫⁻ ω, ENNReal.ofReal (‖A ω‖ ^ p) * E₃.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P :=
              lintegral_const_mul _ (hf_meas.mul hg_meas)
          _ ≤ ENNReal.ofReal ((n : ℝ) ^ (p / 2)) *
                ((∫⁻ ω, ENNReal.ofReal (‖A ω‖ ^ p) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) *
                  (∫⁻ ω, (E₃.indicator (fun _ : Ω ↦ (1 : ℝ≥0∞)) ω) ^ (2 : ℝ) ∂P) ^
                    (1 / 2 : ℝ)) := by gcongr; exact hholder
          _ ≤ ENNReal.ofReal ((n : ℝ) ^ (p / 2)) *
                ((ENNReal.ofReal (M2 * (n : ℝ) ^ p)) ^ (1 / 2 : ℝ) *
                  (ENNReal.ofReal (C₀ * Real.exp (-(c₁ * Real.sqrt n)))) ^ (1 / 2 : ℝ)) := by gcongr
          _ = ENNReal.ofReal (Real.sqrt (M2 * (n : ℝ) ^ p) *
                Real.sqrt (C₀ * Real.exp (-(c₁ * Real.sqrt n))) * (n : ℝ) ^ (p / 2)) := by
              have hr1 : (ENNReal.ofReal (M2 * (n : ℝ) ^ p)) ^ (1 / 2 : ℝ) =
                  ENNReal.ofReal (Real.sqrt (M2 * (n : ℝ) ^ p)) := by
                rw [Real.sqrt_eq_rpow,
                  ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
              have hr2 : (ENNReal.ofReal (C₀ * Real.exp (-(c₁ * Real.sqrt n)))) ^ (1 / 2 : ℝ) =
                  ENNReal.ofReal (Real.sqrt (C₀ * Real.exp (-(c₁ * Real.sqrt n)))) := by
                rw [Real.sqrt_eq_rpow (C₀ * _),
                  ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
              rw [hr1, hr2, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
                ← ENNReal.ofReal_mul (Real.rpow_nonneg hn_pos.le _)]; congr 1; ring
      have hreal : ∫ ω, E₃.indicator (fun ω ↦ Y ω ^ p) ω ∂P ≤
          Real.sqrt (M2 * (n : ℝ) ^ p) *
            Real.sqrt (C₀ * Real.exp (-(c₁ * Real.sqrt n))) * (n : ℝ) ^ (p / 2) := by
        rw [integral_eq_lintegral_of_nonneg_ae
          (ae_of_all P fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (hY_nn _) p) _)
          hE₃_int.aestronglyMeasurable]
        simpa [ENNReal.toReal_ofReal hprod_nn] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
      have hsqrt_prod : Real.sqrt (M2 * (n : ℝ) ^ p) *
            Real.sqrt (C₀ * Real.exp (-(c₁ * Real.sqrt n))) * (n : ℝ) ^ (p / 2) =
          Real.sqrt M2 * Real.sqrt C₀ *
            ((n : ℝ) ^ p * Real.exp (-((c₁ / 2) * Real.sqrt n))) := by
        rw [Real.sqrt_mul hM2, Real.sqrt_mul hC₀.le, Real.sqrt_eq_rpow ((n : ℝ) ^ p),
          ← Real.rpow_mul hn_pos.le, show p * (1 / 2 : ℝ) = p / 2 by ring,
          Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul]
        have hnp : (n : ℝ) ^ (p / 2) * (n : ℝ) ^ (p / 2) = (n : ℝ) ^ p := by
          rw [← Real.rpow_add hn_pos]; ring_nf
        rw [show -(c₁ * Real.sqrt n) * (1 / 2 : ℝ) = -((c₁ / 2) * Real.sqrt n) by ring]
        calc Real.sqrt M2 * (n : ℝ) ^ (p / 2) *
              (Real.sqrt C₀ * Real.exp (-((c₁ / 2) * Real.sqrt n))) * (n : ℝ) ^ (p / 2)
            = Real.sqrt M2 * Real.sqrt C₀ * (((n : ℝ) ^ (p / 2) * (n : ℝ) ^ (p / 2)) *
                Real.exp (-((c₁ / 2) * Real.sqrt n))) := by ring
          _ = _ := by rw [hnp]
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (hk1.trans hkn)
      calc ∫ ω, E₃.indicator (fun ω ↦ Y ω ^ p) ω ∂P
          ≤ Real.sqrt M2 * Real.sqrt C₀ * ((n : ℝ) ^ p * Real.exp (-((c₁ / 2) * Real.sqrt n))) :=
            hreal.trans_eq hsqrt_prod
        _ ≤ Real.sqrt M2 * Real.sqrt C₀ * ((m.factorial : ℝ) / (c₁ / 2) ^ m) := by
            gcongr; exact rpow_mul_exp_neg_sqrt_le p (c₁ / 2) (by positivity) hn1
    calc ∫ ω, Y ω ^ p ∂P
        ≤ C ^ p + (∫ ω, Z₂ ω ^ p ∂P) + ∫ ω, E₃.indicator (fun ω ↦ Y ω ^ p) ω ∂P := hint_split
      _ ≤ (C ^ p + B₂ * Real.Gamma (2 * p + 1) / c₁ ^ (2 * p)) +
            Real.sqrt M2 * Real.sqrt C₀ * ((m.factorial : ℝ) / (c₁ / 2) ^ m) := by
          linarith [hZ₂_bound, hE₃_bound]
      _ ≤ _ := le_max_right _ _

/-- **Unconditional bulk singular-value moment bound**: for every $B \in \mathbb{R}$ and $p > 0$,
there exists $C_p > 0$ (depending only on $B$ and $p$, independent of $n$ and $k$) such that for
all $1 \le k \le n$ and $A \sim \mathrm{Sym}_n(\mu)$ ($\mu \in \Gamma_B$),
$(\sigma_{n-k}(A) \sqrt{n} / k)^p$ is integrable and
$\mathbb{E}[(\sigma_{n-k}(A) \sqrt{n} / k)^p] \le C_p$. -/
theorem HasSymmEntryLaw.integral_singularValues_sub_rpow_le_uncond {B p : ℝ} (hp : 0 < p) :
    ∃ C_p > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ},
      1 ≤ k → k ≤ n →
      ∀ {A : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} {P : Measure Ω},
      HasSymmEntryLaw A μ P → IsSubgaussianUnitVar id μ B →
      Integrable (fun ω ↦ ((A ω).toEuclideanLin.singularValues (n - k) * Real.sqrt n / k) ^ p) P ∧
        ∫ ω, ((A ω).toEuclideanLin.singularValues (n - k) * Real.sqrt n / k) ^ p ∂P ≤ C_p := by
  by_cases hB : 0 < B
  · obtain ⟨C_u, hC_u, C₀, hC₀, c₁, hc₁, htail⟩ :=
      HasSymmEntryLaw.measureReal_singularValues_sub_ge_le_uncond B
    let C : ℝ := max C_u 4
    refine ⟨max (C ^ p * (2 * Real.exp 4 * Real.Gamma (p / 2 + 1) * (64 * B) ^ p))
        ((C ^ p + max C₀ (Real.exp (c₁ * Real.sqrt C)) * Real.Gamma (2 * p + 1) / c₁ ^ (2 * p)) +
          Real.sqrt (2 * Real.exp 4 * Real.Gamma (p + 1) * (64 * B) ^ (2 * p)) *
            Real.sqrt C₀ * ((Nat.ceil (2 * p)).factorial / (c₁ / 2) ^ (Nat.ceil (2 * p)))) + 1,
      by positivity, fun {Ω} _ {n k} hk1 hkn {A μ P} hA hμ ↦ ?_⟩
    obtain ⟨hint, hbd⟩ := integral_singularValues_sub_rpow_le_of_tail hk1 hkn hA hμ hp
      (C := C) (C₀ := C₀) (c₁ := c₁) (le_max_right _ _) hC₀ hc₁
      (fun s hs hsk ↦ htail hk1 hkn hA hμ ((le_max_left _ _).trans hs) hsk)
    exact ⟨hint, hbd.trans (by linarith)⟩
  · exact ⟨1, one_pos, fun {_} _ {_ _} _ _ {_ _ _} _ hμ ↦ absurd hμ.pos_bound hB⟩

/-- **Unconditional bulk inverse-singular-value moment bound**: for every $B \in \mathbb{R}$ and
$p > 0$, there exists $C_p > 0$ (depending only on $B$ and $p$, independent of $n$ and $k$) such
that for all $1 \le k \le n$ and $A \sim \mathrm{Sym}_n(\mu)$ ($\mu \in \Gamma_B$),
$(\sqrt{n} / (\sigma_{k-1}(A^{-1}) k))^p$ is integrable and
$\mathbb{E}[(\sqrt{n} / (\sigma_{k-1}(A^{-1}) k))^p] \le C_p$. -/
theorem HasSymmEntryLaw.integral_inv_singularValues_rpow_le_uncond {B p : ℝ} (hp : 0 < p) :
    ∃ C_p > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ},
      1 ≤ k → k ≤ n →
      ∀ {A : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} {P : Measure Ω},
      HasSymmEntryLaw A μ P → IsSubgaussianUnitVar id μ B →
      Integrable
        (fun ω ↦ (Real.sqrt n / (((A ω)⁻¹).toEuclideanLin.singularValues (k - 1) * k)) ^ p) P ∧
      ∫ ω, (Real.sqrt n / (((A ω)⁻¹).toEuclideanLin.singularValues (k - 1) * k)) ^ p ∂P ≤ C_p := by
  obtain ⟨C_p, hC_p_pos, hbd⟩ := HasSymmEntryLaw.integral_singularValues_sub_rpow_le_uncond
    (B := B) hp
  refine ⟨C_p, hC_p_pos, fun {Ω} _ {n k} hk1 hkn {A μ P} hA hμ ↦ ?_⟩
  obtain ⟨hg_int, hg_bd⟩ := hbd hk1 hkn hA hμ
  have hf_int := HasSymmEntryLaw.integrable_inv_singularValues_rpow hk1 hkn hA hμ hp
  have hle (ω : Ω) :
      (Real.sqrt n / (((A ω)⁻¹).toEuclideanLin.singularValues (k - 1) * k)) ^ p ≤
        ((A ω).toEuclideanLin.singularValues (n - k) * Real.sqrt n / k) ^ p :=
    Real.rpow_le_rpow
      (div_nonneg (Real.sqrt_nonneg _) (mul_nonneg (LinearMap.singularValues_nonneg _ _)
        (Nat.cast_nonneg _))) (inv_singularValues_le_singularValues_sub hk1 hkn (A ω)) hp.le
  exact ⟨hf_int, (integral_mono hf_int hg_int hle).trans hg_bd⟩

end UnconditionalBulkMoments

/-! ### 2. Spectral distortion $p$-th moments parameterized by overcrowding -/

section OvercrowdingSpectralDistortion

open MeasureTheory TauCeti.Probability

private lemma toReal_eLpNorm_of_nonneg_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω) (hf_meas : Measurable f)
    {q : ℝ} (hq : 0 < q) (hf_mem : MemLp f (ENNReal.ofReal q) P) :
    (eLpNorm f (ENNReal.ofReal q) P).toReal = (∫ ω, f ω ^ q ∂P) ^ (1 / q) := by
  have hne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hnetop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_eLpNorm' hne0 hnetop hf_meas.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hq.le]
  have hfin := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hne0 hnetop
    hf_meas.aestronglyMeasurable).mp hf_mem.eLpNorm_lt_top
  rw [ENNReal.toReal_ofReal hq.le] at hfin
  have heq : (fun ω ↦ ‖f ω‖ₑ ^ q) = fun ω ↦ ENNReal.ofReal (f ω ^ q) := by
    ext ω; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn ω),
      ENNReal.ofReal_rpow_of_nonneg (hf_nn ω) hq.le]
  have hf_int : Integrable (fun ω ↦ f ω ^ q) P := by
    refine ⟨(hf_meas.pow_const q).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hf_nn _) q), heq] using hfin
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hf_int
    (ae_of_all P fun ω ↦ Real.rpow_nonneg (hf_nn ω) q),
    ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ Real.rpow_nonneg (hf_nn ω) q)]

private lemma log_two_add_sq_div_sq_le_aux (k : ℕ) :
    Real.log ((k + 2 : ℕ) : ℝ) ^ 2 / ((k : ℝ) + 1) ^ 2 ≤
      32 * ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
  have hcast : ((k + 2 : ℕ) : ℝ) = 2 + (k : ℝ) := by push_cast; ring
  rw [hcast]
  let u : ℝ := (2 + (k : ℝ)) ^ ((1 : ℝ) / 4)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) _
  have hu4 : u ^ (4 : ℝ) = 2 + (k : ℝ) := by
    dsimp only [u]; rw [← Real.rpow_mul (by linarith [Nat.cast_nonneg (α := ℝ) k])]; norm_num
  have hlog : Real.log (2 + (k : ℝ)) ≤ 4 * u := by
    calc Real.log (2 + (k : ℝ)) = Real.log (u ^ (4 : ℝ)) := by rw [hu4]
      _ = 4 * Real.log u := by rw [Real.log_rpow hu_pos]
      _ ≤ 4 * (u - 1) := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu_pos) (by norm_num)
      _ ≤ 4 * u := by linarith
  have hlog_sq : Real.log (2 + (k : ℝ)) ^ 2 ≤ 16 * (2 + (k : ℝ)) ^ ((1 : ℝ) / 2) := by
    have hlog_nn : 0 ≤ Real.log (2 + (k : ℝ)) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
    calc Real.log (2 + (k : ℝ)) ^ 2 ≤ (4 * u) ^ 2 := pow_le_pow_left₀ hlog_nn hlog 2
      _ = 16 * u ^ 2 := by ring
      _ = 16 * (2 + (k : ℝ)) ^ ((1 : ℝ) / 2) := by
          dsimp only [u]
          rw [← Real.rpow_natCast (_ ^ _),
            ← Real.rpow_mul (by linarith [Nat.cast_nonneg (α := ℝ) k])]; norm_num
  have h2k : (2 + (k : ℝ)) ^ ((1 : ℝ) / 2) ≤ 2 * ((k : ℝ) + 1) ^ ((1 : ℝ) / 2) := by
    have h1 := Real.rpow_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k])
      (by linarith : 2 + (k : ℝ) ≤ 2 * ((k : ℝ) + 1)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [Real.mul_rpow (by norm_num) (by linarith)] at h1
    have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 := by
      rw [← Real.sqrt_eq_rpow]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact h1.trans (mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg (by linarith) _))
  have hdiv : Real.log (2 + (k : ℝ)) ^ 2 / ((k : ℝ) + 1) ^ 2 ≤
      32 * ((k : ℝ) + 1) ^ ((1 : ℝ) / 2) / ((k : ℝ) + 1) ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine hdiv.trans_eq ?_
  rw [mul_div_assoc, ← Real.rpow_natCast ((k : ℝ) + 1) 2,
    ← Real.rpow_sub (by linarith [Nat.cast_nonneg (α := ℝ) k])]; norm_num

private lemma spectralDistortionNorm_inv_div_bounded {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA_meas : Measurable A) {p : ℝ} (hp : 0 < p) :
    Measurable (fun ω ↦ (A ω)⁻¹.spectralDistortionNorm /
        ((A ω)⁻¹).toEuclideanLin.singularValues 0) ∧
      (∀ ω, 0 ≤ (A ω)⁻¹.spectralDistortionNorm /
        ((A ω)⁻¹).toEuclideanLin.singularValues 0) ∧
      (∀ ω, (A ω)⁻¹.spectralDistortionNorm /
        ((A ω)⁻¹).toEuclideanLin.singularValues 0 ≤
          Real.sqrt (∑ k : Fin n, Real.log ((k.val + 2 : ℕ) : ℝ) ^ 2)) ∧
      Integrable (fun ω ↦ ((A ω)⁻¹.spectralDistortionNorm /
        ((A ω)⁻¹).toEuclideanLin.singularValues 0) ^ p) P := by
  let X : Ω → ℝ := fun ω ↦
    (A ω)⁻¹.spectralDistortionNorm / ((A ω)⁻¹).toEuclideanLin.singularValues 0
  have hX_meas : Measurable X :=
    (Matrix.measurable_spectralDistortionNorm.comp (Matrix.measurable_inv.comp hA_meas)).div
      ((Matrix.measurable_singularValues_apply 0).comp (Matrix.measurable_inv.comp hA_meas))
  have hX_nn (ω : Ω) : 0 ≤ X ω :=
    div_nonneg (Matrix.spectralDistortionNorm_nonneg _) (LinearMap.singularValues_nonneg _ _)
  let Bd : ℝ := Real.sqrt (∑ k : Fin n, Real.log ((k.val + 2 : ℕ) : ℝ) ^ 2)
  have hX_le (ω : Ω) : X ω ≤ Bd := by
    dsimp only [X]
    by_cases h0 : ((A ω)⁻¹).toEuclideanLin.singularValues 0 = 0
    · rw [h0, div_zero]; exact Real.sqrt_nonneg _
    · have hpos0 : 0 < ((A ω)⁻¹).toEuclideanLin.singularValues 0 :=
        lt_of_le_of_ne (LinearMap.singularValues_nonneg _ _) (Ne.symm h0)
      refine (sq_le_sq₀ (div_nonneg (Matrix.spectralDistortionNorm_nonneg _) hpos0.le)
        (Real.sqrt_nonneg _)).mp ?_
      rw [div_pow, Matrix.sq_spectralDistortionNorm,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_div]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [div_le_iff₀ (sq_pos_of_pos hpos0)]
      have hsq : (((A ω)⁻¹).toEuclideanLin.singularValues k) ^ 2 ≤
          (((A ω)⁻¹).toEuclideanLin.singularValues 0) ^ 2 :=
        pow_le_pow_left₀ (LinearMap.singularValues_nonneg _ _)
          (((A ω)⁻¹).toEuclideanLin.singularValues_antitone (Nat.zero_le _)) 2
      nlinarith [sq_nonneg (Real.log ((k.val + 2 : ℕ) : ℝ))]
  have hX_int : Integrable (fun ω ↦ X ω ^ p) P :=
    (integrable_const (Bd ^ p)).mono' (hX_meas.pow_const p).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hX_nn ω) p)]
        exact Real.rpow_le_rpow (hX_nn ω) (hX_le ω) hp.le)
  exact ⟨hX_meas, hX_nn, hX_le, hX_int⟩

private lemma integral_spectralDistortionNorm_inv_of_inv_le_two_le
    {B p C_ov C_ov' c_ov : ℝ} (hp : 2 ≤ p) (hC_ov : 0 < C_ov) (hC_ov' : 0 < C_ov')
    (hc_ov : 0 < c_ov) :
    ∃ C_p > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
      {A : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} {P : Measure Ω},
      HasSymmEntryLaw A μ P → IsSubgaussianUnitVar id μ B →
      (∀ k : ℕ, 1 ≤ k → k ≤ n →
        P.real {ω | C_ov * Real.sqrt n / k ≤ ((A ω)⁻¹).toEuclideanLin.singularValues (k - 1)} ≤
          C_ov' * Real.exp (-(c_ov * Real.sqrt k))) →
      ∫ ω, ((A ω)⁻¹.spectralDistortionNorm /
        ((A ω)⁻¹).toEuclideanLin.singularValues 0) ^ p ∂P ≤ C_p := by
  obtain ⟨M_p, hM_pos, hM⟩ := HasSymmEntryLaw.integral_inv_singularValues_rpow_le_uncond
    (B := B) (by linarith : 0 < p)
  let m : ℕ := Nat.ceil (2 * p)
  let A_p : ℝ := C_ov ^ p * M_p + C_ov' * ((m.factorial : ℝ) / c_ov ^ m)
  have hA_p_pos : 0 < A_p := by positivity
  let S_inf : ℝ := ∑' r : ℕ, (r : ℝ) ^ (-(3 / 2 : ℝ))
  have hS_summ : Summable fun r : ℕ ↦ (r : ℝ) ^ (-(3 / 2 : ℝ)) := by
    simpa only [Real.rpow_neg (Nat.cast_nonneg _)] using
      (Real.summable_nat_rpow_inv (p := (3 / 2 : ℝ))).mpr (by norm_num)
  have hS_nn : 0 ≤ S_inf := tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨(A_p ^ (2 / p) * (32 * S_inf)) ^ (p / 2) + 1, by positivity, ?_⟩
  intro Ω _ n A μ P hA hμ hov
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hA0 (ω : Ω) : ((A ω)⁻¹.spectralDistortionNorm /
        ((A ω)⁻¹).toEuclideanLin.singularValues 0) ^ p = 0 := by
      have : (A ω)⁻¹ = 0 := Matrix.ext fun i _ ↦ Fin.elim0 i
      simp [this, Real.zero_rpow (by linarith : p ≠ 0)]
    simp_rw [hA0, integral_zero]; positivity
  have hq : 1 ≤ p / 2 := by linarith
  have hq_pos : 0 < p / 2 := by linarith
  have hp_pos : 0 < p := by linarith
  let sv : ℕ → Ω → ℝ := fun k ω ↦ ((A ω)⁻¹).toEuclideanLin.singularValues k
  have hsv_meas (k : ℕ) : Measurable (sv k) :=
    (Matrix.measurable_singularValues_apply k).comp (Matrix.measurable_inv.comp hA.measurable)
  let ratioSq : Fin n → Ω → ℝ := fun k ω ↦
    (sv k.1 ω / sv 0 ω) ^ 2 * Real.log ((k.val + 2 : ℕ) : ℝ) ^ 2
  have hratio_meas (k : Fin n) : Measurable (ratioSq k) :=
    (((hsv_meas k.1).div (hsv_meas 0)).pow_const 2).mul measurable_const
  have hratio_nn (k : Fin n) (ω : Ω) : 0 ≤ ratioSq k ω := by positivity
  have hratio_le (k : Fin n) (ω : Ω) : ratioSq k ω ≤ Real.log ((k.val + 2 : ℕ) : ℝ) ^ 2 := by
    have h01 : sv k.1 ω / sv 0 ω ≤ 1 := by
      by_cases h0 : sv 0 ω = 0
      · simp [h0]
      · exact (div_le_one (lt_of_le_of_ne (LinearMap.singularValues_nonneg _ _) (Ne.symm h0))).mpr
          (((A ω)⁻¹).toEuclideanLin.singularValues_antitone (Nat.zero_le _))
    have hsq1 : (sv k.1 ω / sv 0 ω) ^ 2 ≤ 1 := by
      nlinarith [div_nonneg (LinearMap.singularValues_nonneg ((A ω)⁻¹).toEuclideanLin k.1)
        (LinearMap.singularValues_nonneg ((A ω)⁻¹).toEuclideanLin 0)]
    exact (mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _)).trans_eq (one_mul _)
  have hratio_mem (k : Fin n) : MemLp (ratioSq k) (ENNReal.ofReal (p / 2)) P :=
    MemLp.of_bound (hratio_meas k).aestronglyMeasurable (Real.log ((k.val + 2 : ℕ) : ℝ) ^ 2)
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hratio_nn k ω)]; exact hratio_le k ω)
  let sumRatio : Ω → ℝ := fun ω ↦ ∑ k : Fin n, ratioSq k ω
  have hsum_mem : MemLp sumRatio (ENNReal.ofReal (p / 2)) P :=
    memLp_finsetSum Finset.univ fun k _ ↦ hratio_mem k
  have hstar_eq (ω : Ω) : ((A ω)⁻¹.spectralDistortionNorm / sv 0 ω) ^ 2 = sumRatio ω := by
    dsimp only [sumRatio]
    by_cases h0 : sv 0 ω = 0
    · have hall (k : Fin n) : sv k.1 ω = 0 :=
        le_antisymm (h0 ▸ ((A ω)⁻¹).toEuclideanLin.singularValues_antitone (Nat.zero_le _))
          (LinearMap.singularValues_nonneg _ _)
      have hstar0 : (A ω)⁻¹.spectralDistortionNorm = 0 := by
        rw [Matrix.spectralDistortionNorm_def, show ∑ i : Fin n,
          (((A ω)⁻¹).toEuclideanLin.singularValues i) ^ 2 *
            Real.log ((i.val + 2 : ℕ) : ℝ) ^ 2 = 0 from Finset.sum_eq_zero fun k _ ↦ by
              change sv k.1 ω ^ 2 * _ = 0; rw [hall k, zero_pow two_ne_zero, zero_mul],
          Real.sqrt_zero]
      simp [hstar0, h0, ratioSq]
    · rw [div_pow, Matrix.sq_spectralDistortionNorm, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [ratioSq, sv]; ring
  have hsum_eq_lhs : (fun ω ↦ ((A ω)⁻¹.spectralDistortionNorm / sv 0 ω) ^ p) =
      fun ω ↦ sumRatio ω ^ (p / 2) := by
    ext ω
    have hnn : 0 ≤ (A ω)⁻¹.spectralDistortionNorm / sv 0 ω :=
      div_nonneg (Matrix.spectralDistortionNorm_nonneg _) (LinearMap.singularValues_nonneg _ _)
    rw [← hstar_eq ω, ← Real.rpow_natCast (_ / _) 2, ← Real.rpow_mul hnn]; ring_nf
  have htri : eLpNorm sumRatio (ENNReal.ofReal (p / 2)) P ≤
      ∑ k : Fin n, eLpNorm (ratioSq k) (ENNReal.ofReal (p / 2)) P := by
    rw [show sumRatio = ∑ k : Fin n, ratioSq k from by ext ω; simp [sumRatio]]
    exact eLpNorm_sum_le (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq)
  have htri_toReal : (eLpNorm sumRatio (ENNReal.ofReal (p / 2)) P).toReal ≤
      ∑ k : Fin n, (eLpNorm (ratioSq k) (ENNReal.ofReal (p / 2)) P).toReal := by
    have hfin : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        eLpNorm (ratioSq k) (ENNReal.ofReal (p / 2)) P < ⊤ :=
      fun k _ ↦ (hratio_mem k).eLpNorm_lt_top
    exact ((ENNReal.toReal_le_toReal hsum_mem.eLpNorm_lt_top.ne
      (ENNReal.sum_lt_top.mpr hfin).ne).mpr htri).trans_eq
      (ENNReal.toReal_sum fun k hk ↦ (hfin k hk).ne)
  have hsum_meas : Measurable sumRatio := Finset.measurable_sum _ fun k _ ↦ hratio_meas k
  have hsum_nn (ω : Ω) : 0 ≤ sumRatio ω := Finset.sum_nonneg fun k _ ↦ hratio_nn k ω
  rw [toReal_eLpNorm_of_nonneg_aux hsum_nn hsum_meas hq_pos hsum_mem] at htri_toReal
  have hk_term (k : Fin n) : (eLpNorm (ratioSq k) (ENNReal.ofReal (p / 2)) P).toReal ≤
      A_p ^ (2 / p) * (32 * ((k.1 : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
    rw [toReal_eLpNorm_of_nonneg_aux (hratio_nn k) (hratio_meas k) hq_pos (hratio_mem k)]
    have hk2_pos : (0 : ℝ) < (k.1 : ℝ) + 1 := by positivity
    have hlog_nn : 0 ≤ Real.log ((k.val + 2 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k.val + 2))
    have hrpow_eq : (fun ω ↦ ratioSq k ω ^ (p / 2)) =
        fun ω ↦ (sv k.1 ω / sv 0 ω) ^ p * Real.log ((k.val + 2 : ℕ) : ℝ) ^ p := by
      ext ω; dsimp only [ratioSq]
      have hdiv_nn : 0 ≤ sv k.1 ω / sv 0 ω :=
        div_nonneg (LinearMap.singularValues_nonneg _ _) (LinearMap.singularValues_nonneg _ _)
      rw [Real.mul_rpow (sq_nonneg _) (sq_nonneg _), ← Real.rpow_natCast (_ / _) 2,
        ← Real.rpow_mul hdiv_nn, ← Real.rpow_natCast (Real.log _) 2, ← Real.rpow_mul hlog_nn]
      ring_nf
    rw [hrpow_eq, integral_mul_const, Real.mul_rpow (integral_nonneg fun _ ↦
      Real.rpow_nonneg (div_nonneg (LinearMap.singularValues_nonneg _ _)
        (LinearMap.singularValues_nonneg _ _)) _) (Real.rpow_nonneg hlog_nn _),
      ← Real.rpow_mul hlog_nn, show p * (1 / (p / 2)) = 2 by field_simp [hp_pos.ne'],
      Real.rpow_two]
    have hsplit_k (ω : Ω) : (sv k.1 ω / sv 0 ω) ^ p ≤
        (C_ov / ((k.1 : ℝ) + 1)) ^ p * (Real.sqrt n / (sv 0 ω * 1)) ^ p +
          {ω | C_ov * Real.sqrt n / (k.1 + 1 : ℕ) ≤ sv k.1 ω}.indicator (fun _ ↦ (1 : ℝ)) ω := by
      have hdiv_nn : 0 ≤ sv k.1 ω / sv 0 ω :=
        div_nonneg (LinearMap.singularValues_nonneg _ _) (LinearMap.singularValues_nonneg _ _)
      by_cases hlt : sv k.1 ω < C_ov * Real.sqrt n / (k.1 + 1 : ℕ)
      · have h01 : 0 ≤ {ω | C_ov * Real.sqrt n / (k.1 + 1 : ℕ) ≤ sv k.1 ω}.indicator
            (fun _ ↦ (1 : ℝ)) ω := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        have hle1 : sv k.1 ω / sv 0 ω ≤
            (C_ov / ((k.1 : ℝ) + 1)) * (Real.sqrt n / (sv 0 ω * 1)) := by
          have hcast : ((k.1 + 1 : ℕ) : ℝ) = (k.1 : ℝ) + 1 := by push_cast; ring
          rw [hcast] at hlt
          rw [mul_one, div_mul_div_comm, show C_ov * Real.sqrt n / (((k.1 : ℝ) + 1) * sv 0 ω) =
            (C_ov * Real.sqrt n / ((k.1 : ℝ) + 1)) / sv 0 ω from (div_div _ _ _).symm]
          exact div_le_div_of_nonneg_right hlt.le (LinearMap.singularValues_nonneg _ _)
        calc (sv k.1 ω / sv 0 ω) ^ p
            ≤ ((C_ov / ((k.1 : ℝ) + 1)) * (Real.sqrt n / (sv 0 ω * 1))) ^ p :=
              Real.rpow_le_rpow hdiv_nn hle1 hp_pos.le
          _ = (C_ov / ((k.1 : ℝ) + 1)) ^ p * (Real.sqrt n / (sv 0 ω * 1)) ^ p :=
              Real.mul_rpow (by positivity) (div_nonneg (Real.sqrt_nonneg _)
                (mul_nonneg (LinearMap.singularValues_nonneg _ _) zero_le_one))
          _ ≤ _ := by linarith
      · push Not at hlt; rw [Set.indicator_of_mem hlt]
        have hle1 : sv k.1 ω / sv 0 ω ≤ 1 := by
          by_cases h0 : sv 0 ω = 0
          · simp [h0]
          · exact (div_le_one (lt_of_le_of_ne (LinearMap.singularValues_nonneg _ _)
              (Ne.symm h0))).mpr (((A ω)⁻¹).toEuclideanLin.singularValues_antitone (Nat.zero_le _))
        have hpow1 : (sv k.1 ω / sv 0 ω) ^ p ≤ 1 := Real.rpow_le_one hdiv_nn hle1 hp_pos.le
        have hnn_first : 0 ≤ (C_ov / ((k.1 : ℝ) + 1)) ^ p * (Real.sqrt n / (sv 0 ω * 1)) ^ p :=
          mul_nonneg (by positivity) (Real.rpow_nonneg (div_nonneg (Real.sqrt_nonneg _)
            (mul_nonneg (LinearMap.singularValues_nonneg _ _) zero_le_one)) p)
        linarith
    have hE_meas : MeasurableSet {ω | C_ov * Real.sqrt n / (k.1 + 1 : ℕ) ≤ sv k.1 ω} :=
      measurableSet_le measurable_const (hsv_meas k.1)
    have hint_lhs : Integrable (fun ω ↦ (sv k.1 ω / sv 0 ω) ^ p) P := by
      refine (integrable_const (1 : ℝ)).mono'
        (((hsv_meas k.1).div (hsv_meas 0)).pow_const p).aestronglyMeasurable
        (ae_of_all P fun ω ↦ ?_)
      have hdiv_nn : 0 ≤ sv k.1 ω / sv 0 ω :=
        div_nonneg (LinearMap.singularValues_nonneg _ _) (LinearMap.singularValues_nonneg _ _)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hdiv_nn p)]
      by_cases h0 : sv 0 ω = 0
      · simp [h0, Real.zero_rpow hp_pos.ne']
      · exact Real.rpow_le_one hdiv_nn ((div_le_one (lt_of_le_of_ne
          (LinearMap.singularValues_nonneg _ _) (Ne.symm h0))).mpr
            (((A ω)⁻¹).toEuclideanLin.singularValues_antitone (Nat.zero_le _))) hp_pos.le
    have hint_first : Integrable (fun ω ↦ (C_ov / ((k.1 : ℝ) + 1)) ^ p *
        (Real.sqrt n / (sv 0 ω * 1)) ^ p) P := by
      simpa only [Nat.cast_one, Nat.sub_self] using
        (HasSymmEntryLaw.integrable_inv_singularValues_rpow le_rfl hn hA hμ hp_pos).const_mul
          ((C_ov / ((k.1 : ℝ) + 1)) ^ p)
    have hint_ind : Integrable ({ω | C_ov * Real.sqrt n / (k.1 + 1 : ℕ) ≤ sv k.1 ω}.indicator
        (fun _ ↦ (1 : ℝ))) P := (integrable_const (1 : ℝ)).indicator hE_meas
    have hint_k : ∫ ω, (sv k.1 ω / sv 0 ω) ^ p ∂P ≤ A_p * ((k.1 : ℝ) + 1) ^ (-p) := by
      have h1 : ∫ ω, (sv k.1 ω / sv 0 ω) ^ p ∂P ≤
          (C_ov / ((k.1 : ℝ) + 1)) ^ p * ∫ ω, (Real.sqrt n / (sv 0 ω * 1)) ^ p ∂P +
            P.real {ω | C_ov * Real.sqrt n / (k.1 + 1 : ℕ) ≤ sv k.1 ω} := by
        have hm := integral_mono hint_lhs (hint_first.add hint_ind) hsplit_k
        have ha := integral_add hint_first hint_ind
        have hc := integral_const_mul (μ := P) ((C_ov / ((k.1 : ℝ) + 1)) ^ p)
          (fun ω ↦ (Real.sqrt n / (sv 0 ω * 1)) ^ p)
        have hi := integral_indicator_const (μ := P) (1 : ℝ) hE_meas
        simp only [Pi.add_apply, smul_eq_mul, mul_one] at hm ha hc hi ⊢
        linarith
      have hM_bd := (hM (k := 1) le_rfl hn hA hμ).2
      simp only [Nat.sub_self, Nat.cast_one] at hM_bd
      have hcl := hov (k.1 + 1) (by omega) k.isLt
      simp only [Nat.add_sub_cancel] at hcl
      have hexp_bound : Real.exp (-(c_ov * Real.sqrt ((k.1 + 1 : ℕ) : ℝ))) ≤
          ((m.factorial : ℝ) / c_ov ^ m) * ((k.1 : ℝ) + 1) ^ (-p) := by
        have hrm := rpow_mul_exp_neg_sqrt_le p c_ov hc_ov
          (Nat.one_le_cast.mpr (by omega : 1 ≤ k.1 + 1))
        have hcast : ((k.1 + 1 : ℕ) : ℝ) = (k.1 : ℝ) + 1 := by push_cast; ring
        rw [hcast] at hrm ⊢
        rw [Real.rpow_neg hk2_pos.le, ← div_eq_mul_inv,
          le_div_iff₀ (Real.rpow_pos_of_pos hk2_pos p)]
        linarith
      have hdiv_pow : (C_ov / ((k.1 : ℝ) + 1)) ^ p * M_p =
          C_ov ^ p * M_p * ((k.1 : ℝ) + 1) ^ (-p) := by
        rw [Real.div_rpow hC_ov.le hk2_pos.le, Real.rpow_neg hk2_pos.le, div_eq_mul_inv]; ring
      calc ∫ ω, (sv k.1 ω / sv 0 ω) ^ p ∂P
          ≤ (C_ov / ((k.1 : ℝ) + 1)) ^ p * ∫ ω, (Real.sqrt n / (sv 0 ω * 1)) ^ p ∂P +
              P.real {ω | C_ov * Real.sqrt n / (k.1 + 1 : ℕ) ≤ sv k.1 ω} := h1
        _ ≤ (C_ov / ((k.1 : ℝ) + 1)) ^ p * M_p +
              C_ov' * Real.exp (-(c_ov * Real.sqrt ((k.1 + 1 : ℕ) : ℝ))) := by gcongr
        _ ≤ C_ov ^ p * M_p * ((k.1 : ℝ) + 1) ^ (-p) +
              C_ov' * (((m.factorial : ℝ) / c_ov ^ m) * ((k.1 : ℝ) + 1) ^ (-p)) := by
            rw [hdiv_pow]; gcongr
        _ = A_p * ((k.1 : ℝ) + 1) ^ (-p) := by dsimp only [A_p]; ring
    have hrpow_k : (∫ ω, (sv k.1 ω / sv 0 ω) ^ p ∂P) ^ (1 / (p / 2)) ≤
        A_p ^ (2 / p) * ((k.1 : ℝ) + 1) ^ (-2 : ℝ) := by
      have h1 : (∫ ω, (sv k.1 ω / sv 0 ω) ^ p ∂P) ^ (1 / (p / 2)) ≤
          (A_p * ((k.1 : ℝ) + 1) ^ (-p)) ^ (2 / p) := by
        rw [show (1 : ℝ) / (p / 2) = 2 / p by ring]
        exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg
          (div_nonneg (LinearMap.singularValues_nonneg _ _)
            (LinearMap.singularValues_nonneg _ _)) _) hint_k (by positivity)
      refine h1.trans_eq ?_
      rw [Real.mul_rpow hA_p_pos.le (Real.rpow_nonneg hk2_pos.le _),
        ← Real.rpow_mul hk2_pos.le, show -p * (2 / p) = (-2 : ℝ) by field_simp [hp_pos.ne']]
    calc (∫ ω, (sv k.1 ω / sv 0 ω) ^ p ∂P) ^ (1 / (p / 2)) *
          Real.log ((k.val + 2 : ℕ) : ℝ) ^ 2
        ≤ (A_p ^ (2 / p) * ((k.1 : ℝ) + 1) ^ (-2 : ℝ)) *
            Real.log ((k.val + 2 : ℕ) : ℝ) ^ 2 := by gcongr
      _ = A_p ^ (2 / p) * (Real.log ((k.val + 2 : ℕ) : ℝ) ^ 2 / ((k.1 : ℝ) + 1) ^ 2) := by
          rw [Real.rpow_neg hk2_pos.le, Real.rpow_two, div_eq_mul_inv]; ring
      _ ≤ A_p ^ (2 / p) * (32 * ((k.1 : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
          gcongr; exact log_two_add_sq_div_sq_le_aux k.1
  have hsum_bound :
      (∫ ω, sumRatio ω ^ (p / 2) ∂P) ^ (1 / (p / 2)) ≤ A_p ^ (2 / p) * (32 * S_inf) := by
    calc (∫ ω, sumRatio ω ^ (p / 2) ∂P) ^ (1 / (p / 2))
        ≤ ∑ k : Fin n, (eLpNorm (ratioSq k) (ENNReal.ofReal (p / 2)) P).toReal := htri_toReal
      _ ≤ ∑ k : Fin n, A_p ^ (2 / p) * (32 * ((k.1 : ℝ) + 1) ^ (-(3 / 2 : ℝ))) :=
          Finset.sum_le_sum fun k _ ↦ hk_term k
      _ = A_p ^ (2 / p) * (32 * ∑ k : Fin n, ((k.1 : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ A_p ^ (2 / p) * (32 * S_inf) := by
          gcongr
          have hinj : Function.Injective (fun k : Fin n ↦ k.1 + 1) :=
            fun _ _ h ↦ Fin.ext (Nat.succ.inj h)
          calc ∑ k : Fin n, ((k.1 : ℝ) + 1) ^ (-(3 / 2 : ℝ))
              = ∑ r ∈ Finset.univ.image (fun k : Fin n ↦ k.1 + 1), (r : ℝ) ^ (-(3 / 2 : ℝ)) := by
                rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]; simp
            _ ≤ S_inf := hS_summ.sum_le_tsum _ fun r _ ↦ Real.rpow_nonneg (Nat.cast_nonneg r) _
  have hfinal := Real.rpow_le_rpow
    (Real.rpow_nonneg (integral_nonneg fun ω ↦ Real.rpow_nonneg (hsum_nn ω) _) _)
    hsum_bound hq_pos.le
  rw [← Real.rpow_mul (integral_nonneg fun ω ↦ Real.rpow_nonneg (hsum_nn ω) _),
    one_div_mul_cancel hq_pos.ne', Real.rpow_one] at hfinal
  rw [hsum_eq_lhs]; exact hfinal.trans (by linarith)

/-- **Spectral distortion $p$-th moment bound from inverse-singular-value overcrowding**: for
$p > 0$ and $B \in \mathbb{R}$, $C_{\mathrm{ov}}, C_{\mathrm{ov}}', c_{\mathrm{ov}} > 0$, there
exists $C_p > 0$ (independent of $n$) such that for every $A \sim \mathrm{Sym}_n(\mu)$
($\mu \in \Gamma_B$) satisfying
$\mathbb{P}(\sigma_{k-1}(A^{-1}) \ge C_{\mathrm{ov}} \sqrt{n} / k) \le
C_{\mathrm{ov}}' \exp(-c_{\mathrm{ov}} \sqrt{k})$
for all $1 \le k \le n$, $(\|A^{-1}\|_\ast / \sigma_0(A^{-1}))^p$ is integrable and
$\mathbb{E}[(\|A^{-1}\|_\ast / \sigma_0(A^{-1}))^p] \le C_p$. -/
theorem HasSymmEntryLaw.integral_spectralDistortionNorm_inv_of_inv_le
    {B p C_ov C_ov' c_ov : ℝ} (hp : 0 < p) (hC_ov : 0 < C_ov) (hC_ov' : 0 < C_ov')
    (hc_ov : 0 < c_ov) :
    ∃ C_p > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
      {A : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} {P : Measure Ω},
      HasSymmEntryLaw A μ P → IsSubgaussianUnitVar id μ B →
      (∀ k : ℕ, 1 ≤ k → k ≤ n →
        P.real {ω | C_ov * Real.sqrt n / k ≤ ((A ω)⁻¹).toEuclideanLin.singularValues (k - 1)} ≤
          C_ov' * Real.exp (-(c_ov * Real.sqrt k))) →
      Integrable (fun ω ↦ ((A ω)⁻¹.spectralDistortionNorm /
        ((A ω)⁻¹).toEuclideanLin.singularValues 0) ^ p) P ∧
      ∫ ω, ((A ω)⁻¹.spectralDistortionNorm /
        ((A ω)⁻¹).toEuclideanLin.singularValues 0) ^ p ∂P ≤ C_p := by
  by_cases hp2 : 2 ≤ p
  · obtain ⟨C_p, hC_p, hbd⟩ := integral_spectralDistortionNorm_inv_of_inv_le_two_le
      (B := B) hp2 hC_ov hC_ov' hc_ov
    refine ⟨C_p, hC_p, fun {Ω} _ {n A μ P} hA hμ hov ↦ ?_⟩
    have : IsProbabilityMeasure P := hA.isProbabilityMeasure
    exact ⟨(spectralDistortionNorm_inv_div_bounded hA.measurable hp).2.2.2, hbd hA hμ hov⟩
  · push Not at hp2
    obtain ⟨C2, hC2_pos, hC2⟩ := integral_spectralDistortionNorm_inv_of_inv_le_two_le
      (B := B) (p := 2) le_rfl hC_ov hC_ov' hc_ov
    refine ⟨C2 ^ (p / 2) + 1, by positivity, fun {Ω} _ {n A μ P} hA hμ hov ↦ ?_⟩
    have : IsProbabilityMeasure P := hA.isProbabilityMeasure
    obtain ⟨hX_meas, hX_nn, hX_le, hX_int⟩ :=
      spectralDistortionNorm_inv_div_bounded (P := P) hA.measurable hp
    refine ⟨hX_int, ?_⟩
    let X : Ω → ℝ := fun ω ↦
      (A ω)⁻¹.spectralDistortionNorm / ((A ω)⁻¹).toEuclideanLin.singularValues 0
    let Bd : ℝ := Real.sqrt (∑ k : Fin n, Real.log ((k.val + 2 : ℕ) : ℝ) ^ 2)
    have hX_memp : MemLp X (ENNReal.ofReal p) P := MemLp.of_bound hX_meas.aestronglyMeasurable Bd
      (ae_of_all P fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hX_nn ω)]; exact hX_le ω)
    have hX_mem2 : MemLp X (ENNReal.ofReal 2) P := MemLp.of_bound hX_meas.aestronglyMeasurable Bd
      (ae_of_all P fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hX_nn ω)]; exact hX_le ω)
    have hexp_r : (eLpNorm X (ENNReal.ofReal p) P).toReal ≤
        (eLpNorm X (ENNReal.ofReal 2) P).toReal :=
      (ENNReal.toReal_le_toReal hX_memp.eLpNorm_lt_top.ne hX_mem2.eLpNorm_lt_top.ne).mpr
        (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hp2.le))
    rw [toReal_eLpNorm_of_nonneg_aux hX_nn hX_meas hp hX_memp,
      toReal_eLpNorm_of_nonneg_aux hX_nn hX_meas zero_lt_two hX_mem2] at hexp_r
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (integral_nonneg fun ω ↦ Real.rpow_nonneg (hX_nn ω) _) _) hexp_r hp.le
    rw [← Real.rpow_mul (integral_nonneg fun ω ↦ Real.rpow_nonneg (hX_nn ω) _),
      one_div_mul_cancel hp.ne', Real.rpow_one,
      ← Real.rpow_mul (integral_nonneg fun ω ↦ Real.rpow_nonneg (hX_nn ω) _),
      show (1 / 2 : ℝ) * p = p / 2 by ring] at hpow
    have hC2_bd : ∫ ω, X ω ^ (2 : ℝ) ∂P ≤ C2 := hC2 hA hμ hov
    have hC2_rpow : (∫ ω, X ω ^ (2 : ℝ) ∂P) ^ (p / 2) ≤ C2 ^ (p / 2) :=
      Real.rpow_le_rpow (integral_nonneg fun ω ↦ Real.rpow_nonneg (hX_nn ω) _)
        hC2_bd (by positivity)
    exact (hpow.trans hC2_rpow).trans (by linarith)

/-- **Spectral distortion $p$-th moment bound from complementary singular-value overcrowding**:
for $p > 0$ and $B \in \mathbb{R}$, $C_{\mathrm{ov}}, C_{\mathrm{ov}}', c_{\mathrm{ov}} > 0$,
there exists $C_p > 0$ (independent of $n$) such that for every $A \sim \mathrm{Sym}_n(\mu)$
($\mu \in \Gamma_B$) satisfying the overcrowding tail
$\mathbb{P}(\sigma_{n-k}(A) \le k / (C_{\mathrm{ov}} \sqrt{n})) \le
C_{\mathrm{ov}}' \exp(-c_{\mathrm{ov}} \sqrt{k})$
for all $1 \le k \le n$, $(\|A^{-1}\|_\ast / \sigma_0(A^{-1}))^p$ is integrable and
$\mathbb{E}[(\|A^{-1}\|_\ast / \sigma_0(A^{-1}))^p] \le C_p$. -/
theorem HasSymmEntryLaw.integral_spectralDistortionNorm_inv_rpow_le
    {B p C_ov C_ov' c_ov : ℝ} (hp : 0 < p) (hC_ov : 0 < C_ov) (hC_ov' : 0 < C_ov')
    (hc_ov : 0 < c_ov) :
    ∃ C_p > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
      {A : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} {P : Measure Ω},
      HasSymmEntryLaw A μ P → IsSubgaussianUnitVar id μ B →
      (∀ k : ℕ, 1 ≤ k → k ≤ n →
        P.real {ω | (A ω).toEuclideanLin.singularValues (n - k) ≤ k / (C_ov * Real.sqrt n)} ≤
          C_ov' * Real.exp (-(c_ov * Real.sqrt k))) →
      Integrable (fun ω ↦ ((A ω)⁻¹.spectralDistortionNorm /
        ((A ω)⁻¹).toEuclideanLin.singularValues 0) ^ p) P ∧
      ∫ ω, ((A ω)⁻¹.spectralDistortionNorm /
        ((A ω)⁻¹).toEuclideanLin.singularValues 0) ^ p ∂P ≤ C_p := by
  obtain ⟨C_p, hC_p, hbd⟩ := HasSymmEntryLaw.integral_spectralDistortionNorm_inv_of_inv_le
    (B := B) hp hC_ov hC_ov' hc_ov
  refine ⟨C_p, hC_p, fun {Ω} _ {n A μ P} hA hμ hov ↦ hbd hA hμ fun k hk1 hkn ↦ ?_⟩
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hk1.trans hkn)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hsub : {ω | C_ov * Real.sqrt n / k ≤ ((A ω)⁻¹).toEuclideanLin.singularValues (k - 1)} ⊆
      {ω | (A ω).toEuclideanLin.singularValues (n - k) ≤ k / (C_ov * Real.sqrt n)} := by
    intro ω hω
    have hinv_pos : 0 < ((A ω)⁻¹).toEuclideanLin.singularValues (k - 1) :=
      lt_of_lt_of_le (by positivity) hω
    have h1 : (C_ov * Real.sqrt n / k) * (A ω).toEuclideanLin.singularValues (n - k) ≤
        ((A ω)⁻¹).toEuclideanLin.singularValues (k - 1) *
          (A ω).toEuclideanLin.singularValues (n - k) :=
      mul_le_mul_of_nonneg_right hω (LinearMap.singularValues_nonneg _ _)
    have h2 : ((A ω)⁻¹).toEuclideanLin.singularValues (k - 1) *
        (A ω).toEuclideanLin.singularValues (n - k) = 1 := by
      have hunit : IsUnit (A ω) := by
        by_contra hnu
        rw [matrix_inv_eq_zero_of_not_isUnit_aux hnu] at hinv_pos
        have h0 : ((0 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.singularValues (k - 1)) = 0 :=
          le_antisymm ((Matrix.singularValues_le_l2_opNorm 0 ⟨k - 1, by omega⟩).trans_eq
            norm_zero) (LinearMap.singularValues_nonneg _ _)
        linarith
      let i : Fin n := ⟨k - 1, by omega⟩
      have hirev : (i.rev : ℕ) = n - k := by simp only [i, Fin.val_rev]; omega
      rw [show (k - 1 : ℕ) = (i : ℕ) from rfl, Matrix.singularValues_inv_apply hunit i, hirev]
      have hpos_s : 0 < (A ω).toEuclideanLin.singularValues (n - k) := by
        by_contra hle; push Not at hle
        have h0 := le_antisymm hle (LinearMap.singularValues_nonneg _ _)
        rw [show (k - 1 : ℕ) = (i : ℕ) from rfl, Matrix.singularValues_inv_apply hunit i, hirev,
          h0, inv_zero] at hinv_pos
        linarith
      exact inv_mul_cancel₀ hpos_s.ne'
    rw [h2] at h1
    have h1' : C_ov * Real.sqrt n * (A ω).toEuclideanLin.singularValues (n - k) ≤ k := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos, one_mul] at h1; exact h1
    rw [Set.mem_ofPred_eq, le_div_iff₀ (by positivity)]
    linarith
  exact (measureReal_mono hsub (measure_ne_top P _)).trans (hov k hk1 hkn)

end OvercrowdingSpectralDistortion

/-! ### 3. `[Nontrivial]` Rademacher, Gaussian, and singular-matrix witnesses -/

section Witnesses

open MeasureTheory TauCeti.Probability

/-- Positive `[Nontrivial]` witness: `symmMatrixOfUpperTri` on the Rademacher product space
satisfies the unconditional bulk inverse-singular-value moment bound across all $1 \le k \le n$
and $p > 0$. -/
theorem rademacher_symm_inv_singularValues_moment_witness {p : ℝ} (hp : 0 < p) :
    ∃ C_p > 0, ∀ {n k : ℕ}, 1 ≤ k → k ≤ n →
      let P := Measure.pi fun _ : {ij : Fin n × Fin n // ij.1 ≤ ij.2} ↦ rademacherMeasure
      Integrable (fun u ↦ (Real.sqrt n /
        (((symmMatrixOfUpperTri u)⁻¹).toEuclideanLin.singularValues (k - 1) * k)) ^ p) P ∧
      ∫ u, (Real.sqrt n /
        (((symmMatrixOfUpperTri u)⁻¹).toEuclideanLin.singularValues (k - 1) * k)) ^ p ∂P ≤ C_p := by
  obtain ⟨C_p, hC_p, hbd⟩ := HasSymmEntryLaw.integral_inv_singularValues_rpow_le_uncond
    (B := 1) hp
  exact ⟨C_p, hC_p, fun {n k} hk1 hkn ↦
    hbd hk1 hkn (hasSymmEntryLaw_symmMatrixOfUpperTri_pi rademacherMeasure)
      isSubgaussianUnitVar_rademacherMeasure⟩

/-- Positive `[Nontrivial]` witness: `symmMatrixOfUpperTri` on the standard Gaussian product space
satisfies the unconditional bulk inverse-singular-value moment bound across all $1 \le k \le n$
and $p > 0$. -/
theorem gaussian_symm_inv_singularValues_moment_witness {p : ℝ} (hp : 0 < p) :
    ∃ C_p > 0, ∀ {n k : ℕ}, 1 ≤ k → k ≤ n →
      let P := Measure.pi fun _ : {ij : Fin n × Fin n // ij.1 ≤ ij.2} ↦ gaussianReal 0 1
      Integrable (fun u ↦ (Real.sqrt n /
        (((symmMatrixOfUpperTri u)⁻¹).toEuclideanLin.singularValues (k - 1) * k)) ^ p) P ∧
      ∫ u, (Real.sqrt n /
        (((symmMatrixOfUpperTri u)⁻¹).toEuclideanLin.singularValues (k - 1) * k)) ^ p ∂P ≤ C_p := by
  obtain ⟨C_p, hC_p, hbd⟩ := HasSymmEntryLaw.integral_inv_singularValues_rpow_le_uncond
    (B := 2) hp
  exact ⟨C_p, hC_p, fun {n k} hk1 hkn ↦
    hbd hk1 hkn (hasSymmEntryLaw_symmMatrixOfUpperTri_pi (gaussianReal 0 1))
      isSubgaussianUnitVar_gaussianReal_zero_one⟩

/-- Hypothesis-sharpness witness: for the non-invertible real symmetric matrix
`Matrix.diagonal ![1, (0 : ℝ)]`, Ring.inverse totalization maps `(M⁻¹)` to `0`, so
`(M⁻¹).toEuclideanLin.singularValues 0 = 0` and `(M⁻¹).spectralDistortionNorm = 0`, showing why
singular-value inversion duality `Matrix.singularValues_inv_apply` requires `IsUnit`. -/
theorem singular_diag_inv_singularValues_zero :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (0 : ℝ)]
    ¬ IsUnit M ∧ (M⁻¹).toEuclideanLin.singularValues 0 = 0 ∧
      (M⁻¹).spectralDistortionNorm = 0 := by
  intro M
  have hnot : ¬ IsUnit M := by
    intro hu
    have hdet : M.det = 0 := by simp [M]
    exact not_isUnit_zero (hdet ▸ (Matrix.isUnit_iff_isUnit_det M).mp hu)
  have hinv : M⁻¹ = 0 := matrix_inv_eq_zero_of_not_isUnit_aux hnot
  refine ⟨hnot, ?_, by simp [hinv]⟩
  rw [hinv]
  exact le_antisymm ((Matrix.singularValues_le_l2_opNorm 0 ⟨0, by omega⟩).trans_eq norm_zero)
    (LinearMap.singularValues_nonneg _ _)

end Witnesses

end ProbabilityTheory
