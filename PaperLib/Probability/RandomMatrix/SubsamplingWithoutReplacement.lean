module

public import PaperLib.Probability.Concentration.HoeffdingSubsampling
public import PaperLib.Probability.RandomMatrix.SubdictionarySampling

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Subsampling Without Replacement: Subdictionary and Hollow-Matrix Moment Bounds

Transfers Tropp's column/row subdictionary spectral moment bounds (Theorem 8 of Tropp 2008) and
hollow-matrix decoupling inequality (Theorem 9 of Tropp 2008) from uniform coordinate sampling with
replacement to uniform coordinate sampling without replacement on injective tuples
`{ω : Fin m → Fin N // Function.Injective ω}`.

## Main declarations

- `Matrix.column_subsampling_opNorm_moment_le_inj`: without-replacement column subsampling
  `p`-th spectral moment bound with constant `3` for all `p ≥ 1` and `m ≤ N`.
- `Matrix.row_subsampling_opNorm_moment_le_inj`: without-replacement row subsampling `p`-th
  spectral moment bound for all `p ≥ 1` and `m ≤ N`.
- `Matrix.exists_submatrix_hollow_subsampling_moment_le_inj`: without-replacement hollow-matrix
  decoupling inequality for `Even N`, `2 ≤ m ≤ N`, and `p ≥ 1`.
-/

public section

open scoped InnerProductSpace Matrix ENNReal
open MeasureTheory

namespace Matrix

section SubdictionaryWithoutReplacement

private def colOuter {d N : ℕ} (A : Matrix (Fin d) (Fin N) ℝ) (k : Fin N) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j ↦ A i k * A j k

private lemma mul_coordSelector_gram_eq_sum {d N m : ℕ}
    (A : Matrix (Fin d) (Fin N) ℝ) (ω : Fin m → Fin N) :
    (A * (coordSelector ω)ᵀ) * (A * (coordSelector ω)ᵀ)ᵀ =
      ∑ s : Fin m, colOuter A (ω s) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.transpose_apply, coordSelector_apply, Matrix.sum_apply, colOuter]

private lemma convexOn_opNorm_rpow {d : ℕ} {q : ℝ} (hq : 1 ≤ q) :
    ConvexOn ℝ Set.univ
      (fun X : Matrix (Fin d) (Fin d) ℝ ↦ ‖X.toEuclideanLin.toContinuousLinearMap‖ ^ q) := by
  have hq0 : 0 ≤ q := le_trans zero_le_one hq
  refine ⟨convex_univ, fun X _ Y _ a b ha hb hab ↦ ?_⟩
  have hlin : (a • X + b • Y).toEuclideanLin.toContinuousLinearMap =
      a • X.toEuclideanLin.toContinuousLinearMap + b • Y.toEuclideanLin.toContinuousLinearMap := by
    ext v
    simp [Matrix.toLpLin_apply]
  have hnorm : ‖(a • X + b • Y).toEuclideanLin.toContinuousLinearMap‖ ≤
      a * ‖X.toEuclideanLin.toContinuousLinearMap‖ +
        b * ‖Y.toEuclideanLin.toContinuousLinearMap‖ := by
    rw [hlin]
    calc ‖a • X.toEuclideanLin.toContinuousLinearMap + b • Y.toEuclideanLin.toContinuousLinearMap‖
        ≤ ‖a • X.toEuclideanLin.toContinuousLinearMap‖ +
            ‖b • Y.toEuclideanLin.toContinuousLinearMap‖ := norm_add_le _ _
      _ = a * ‖X.toEuclideanLin.toContinuousLinearMap‖ +
            b * ‖Y.toEuclideanLin.toContinuousLinearMap‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  calc ‖(a • X + b • Y).toEuclideanLin.toContinuousLinearMap‖ ^ q
      ≤ (a * ‖X.toEuclideanLin.toContinuousLinearMap‖ +
          b * ‖Y.toEuclideanLin.toContinuousLinearMap‖) ^ q :=
        Real.rpow_le_rpow (norm_nonneg _) hnorm hq0
    _ ≤ a * ‖X.toEuclideanLin.toContinuousLinearMap‖ ^ q +
          b * ‖Y.toEuclideanLin.toContinuousLinearMap‖ ^ q := by
        simpa [smul_eq_mul] using
          (convexOn_rpow hq).2
            (Set.mem_Ici.mpr (norm_nonneg X.toEuclideanLin.toContinuousLinearMap))
            (Set.mem_Ici.mpr (norm_nonneg Y.toEuclideanLin.toContinuousLinearMap)) ha hb hab

private lemma opNorm_sq_eq_opNorm_mul_transpose {d m : ℕ} (B : Matrix (Fin d) (Fin m) ℝ) :
    ‖B.toEuclideanLin.toContinuousLinearMap‖ ^ 2 =
      ‖(B * Bᵀ).toEuclideanLin.toContinuousLinearMap‖ :=
  le_antisymm (opNorm_sq_le_opNorm_mul_transpose B) (opNorm_mul_transpose_le_opNorm_sq B)

private lemma column_subsampling_opNorm_moment_le_inj_two_le
    {d N m : ℕ} [NeZero N] [NeZero m] (hmN : m ≤ N)
    (A : Matrix (Fin d) (Fin N) ℝ) {p : ℝ} (hp2 : 2 ≤ p) :
    (∫ ω, ‖(A * (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
      ∂ProbabilityTheory.uniformInjSampleMeasure m N) ^ (1 / p) ≤
      Real.sqrt ((m : ℝ) / (N : ℝ)) *
        ‖A.toEuclideanLin.toContinuousLinearMap‖ +
      3 * Real.sqrt (max (2 * Real.log m) (p / 2)) * A.inducedOneTwoNorm := by
  have hp_pos : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hconv := convexOn_opNorm_rpow (d := d) (q := p / 2) (by linarith)
  have hhoeff := ProbabilityTheory.hoeffding_convex_sum_le hmN hconv (colOuter A)
  have hrew : ∀ ω : Fin m → Fin N,
      ‖(∑ i : Fin m, colOuter A (ω i)).toEuclideanLin.toContinuousLinearMap‖ ^ (p / 2) =
        ‖(A * (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p := by
    intro ω
    rw [← mul_coordSelector_gram_eq_sum A ω, ← opNorm_sq_eq_opNorm_mul_transpose,
      ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  have hleft :
      ∫ ω, ‖(A * (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
        ∂ProbabilityTheory.uniformInjSampleMeasure m N =
      ((Nat.descFactorial N m : ℝ))⁻¹ *
        ∑ x : {ω : Fin m → Fin N // Function.Injective ω},
          ‖(∑ i : Fin m, colOuter A (x.1 i)).toEuclideanLin.toContinuousLinearMap‖ ^ (p / 2) := by
    rw [ProbabilityTheory.integral_uniformInjSampleMeasure]
    congr 1
    exact Finset.sum_congr rfl fun x _ ↦ (hrew x.1).symm
  have hright :
      ((N ^ m : ℝ))⁻¹ *
        ∑ y : Fin m → Fin N,
          ‖(∑ i : Fin m, colOuter A (y i)).toEuclideanLin.toContinuousLinearMap‖ ^ (p / 2) =
      ∫ ω, ‖(A * (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
        ∂ProbabilityTheory.uniformCoordSampleMeasure m N := by
    rw [ProbabilityTheory.integral_uniformCoordSampleMeasure]
    congr 1
    exact Finset.sum_congr rfl fun y _ ↦ hrew y
  rw [hleft]
  calc (((Nat.descFactorial N m : ℝ))⁻¹ *
          ∑ x : {ω : Fin m → Fin N // Function.Injective ω},
            ‖(∑ i : Fin m, colOuter A (x.1 i)).toEuclideanLin.toContinuousLinearMap‖ ^
              (p / 2)) ^ (1 / p)
      ≤ (((N ^ m : ℝ))⁻¹ *
          ∑ y : Fin m → Fin N,
            ‖(∑ i : Fin m, colOuter A (y i)).toEuclideanLin.toContinuousLinearMap‖ ^
              (p / 2)) ^ (1 / p) :=
        Real.rpow_le_rpow (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))
          hhoeff (by positivity)
    _ = (∫ ω, ‖(A * (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
          ∂ProbabilityTheory.uniformCoordSampleMeasure m N) ^ (1 / p) := by rw [hright]
    _ ≤ Real.sqrt ((m : ℝ) / (N : ℝ)) *
          ‖A.toEuclideanLin.toContinuousLinearMap‖ +
        3 * Real.sqrt (max (2 * Real.log m) (p / 2)) * A.inducedOneTwoNorm :=
        column_subsampling_opNorm_moment_le A hp1

private lemma two_mul_log_ge_one_of_two_le {m : ℕ} (hm2 : 2 ≤ m) :
    1 ≤ 2 * Real.log (m : ℝ) := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  have hlogm : Real.log 2 ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hm2)
  linarith

private lemma card_inj_eq_descFactorial (m N : ℕ) :
    Fintype.card {ω : Fin m → Fin N // Function.Injective ω} = Nat.descFactorial N m := by
  classical
  rw [Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin m) (Fin N)),
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

private lemma opNorm_fin_one_le_inducedOneTwoNorm {d : ℕ} (B : Matrix (Fin d) (Fin 1) ℝ) :
    ‖B.toEuclideanLin.toContinuousLinearMap‖ ≤ B.inducedOneTwoNorm := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inducedOneTwoNorm_nonneg B) fun x ↦ ?_
  have h1 := norm_toLp_mulVec_le_inducedOneTwoNorm_mul_l1 B x.ofLp
  have h2 : (∑ j : Fin 1, ‖x.ofLp j‖) = ‖x‖ := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  rw [h2] at h1
  exact h1

/-- **Without-replacement column subsampling spectral moment bound** (Tropp 2008, Theorem 8 +
Hoeffding 1963, Theorem 4): for `A ∈ ℝ^{d × N}`, `1 ≤ m ≤ N`, and `p ≥ 1`,
`(𝔼_{inj} ‖A S(ω)ᵀ‖₂^p)^{1/p} ≤ √(m / N) ‖A‖₂ + 3 √(max (2 log m) (p / 2)) ‖A‖_{1,2}`. -/
theorem column_subsampling_opNorm_moment_le_inj
    {d N m : ℕ} [NeZero N] [NeZero m] (hmN : m ≤ N)
    (A : Matrix (Fin d) (Fin N) ℝ) {p : ℝ} (hp : 1 ≤ p) :
    (∫ ω, ‖(A * (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
      ∂ProbabilityTheory.uniformInjSampleMeasure m N) ^ (1 / p) ≤
      Real.sqrt ((m : ℝ) / (N : ℝ)) *
        ‖A.toEuclideanLin.toContinuousLinearMap‖ +
      3 * Real.sqrt (max (2 * Real.log m) (p / 2)) * A.inducedOneTwoNorm := by
  by_cases hp2 : 2 ≤ p
  · exact column_subsampling_opNorm_moment_le_inj_two_le hmN A hp2
  · push Not at hp2
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
    have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
    by_cases hm_eq1 : m = 1
    · subst hm_eq1
      have hdesc1 : Nat.descFactorial N 1 = N := Nat.descFactorial_one N
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
      have hconst : (1 : ℝ) ≤ 3 * Real.sqrt (max (2 * Real.log (1 : ℕ)) (p / 2)) := by
        have hsq : (1 : ℝ) ^ 2 ≤ (3 * Real.sqrt (max (2 * Real.log (1 : ℕ)) (p / 2))) ^ 2 := by
          have hnn : 0 ≤ max (2 * Real.log (1 : ℕ)) (p / 2) :=
            le_trans (by linarith : 0 ≤ p / 2) (le_max_right _ _)
          rw [mul_pow, Real.sq_sqrt hnn]
          have hle : p / 2 ≤ max (2 * Real.log (1 : ℕ)) (p / 2) := le_max_right _ _
          nlinarith
        exact le_of_sq_le_sq hsq (by positivity)
      set C : ℝ := 3 * Real.sqrt (max (2 * Real.log (1 : ℕ)) (p / 2)) * A.inducedOneTwoNorm
      have hC_nn : 0 ≤ C :=
        mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (inducedOneTwoNorm_nonneg A)
      have hpt : ∀ ω : {ω : Fin 1 → Fin N // Function.Injective ω},
          ‖(A * (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p ≤ C ^ p :=
        fun ω ↦ by
        refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp_pos.le
        have h3 : (A * (coordSelector ω.1)ᵀ) = A.submatrix id ω.1 := by
          ext i j
          rw [mul_coordSelector_transpose_apply, submatrix_apply, id_eq]
        have h1' : ‖(A.submatrix id ω.1).toEuclideanLin.toContinuousLinearMap‖ ≤
            A.inducedOneTwoNorm :=
          (opNorm_fin_one_le_inducedOneTwoNorm (A.submatrix id ω.1)).trans
            (inducedOneTwoNorm_submatrix_le A Function.injective_id ω.1)
        rw [← h3] at h1'
        exact h1'.trans (le_mul_of_one_le_left (inducedOneTwoNorm_nonneg A) hconst)
      rw [ProbabilityTheory.integral_uniformInjSampleMeasure, hdesc1]
      have hcard_fin :
          Fintype.card {ω : Fin 1 → Fin N // Function.Injective ω} = N := by
        rw [card_inj_eq_descFactorial, hdesc1]
      have hsum_le : (N : ℝ)⁻¹ * ∑ ω : {ω : Fin 1 → Fin N // Function.Injective ω},
          ‖(A * (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p ≤ C ^ p := by
        calc (N : ℝ)⁻¹ * ∑ ω : {ω : Fin 1 → Fin N // Function.Injective ω},
              ‖(A * (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
            ≤ (N : ℝ)⁻¹ * ∑ _ω : {ω : Fin 1 → Fin N // Function.Injective ω}, C ^ p :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ ↦ hpt ω) (by positivity)
          _ = C ^ p := by
              rw [Finset.sum_const, Finset.card_univ, hcard_fin, nsmul_eq_mul,
                inv_mul_cancel_left₀ hN_pos.ne']
      have hroot :
          ((N : ℝ)⁻¹ * ∑ ω : {ω : Fin 1 → Fin N // Function.Injective ω},
            ‖(A * (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p) ^ (1 / p) ≤ C :=
        (Real.rpow_le_rpow (by positivity) hsum_le (by positivity)).trans_eq (by
          rw [← Real.rpow_mul hC_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one])
      exact hroot.trans (le_add_of_nonneg_left (by positivity))
    · have hm2 : 2 ≤ m := by omega
      have hdesc_pos : 0 < Nat.descFactorial N m := Nat.descFactorial_pos.mpr hmN
      let w : {ω : Fin m → Fin N // Function.Injective ω} → ℝ :=
        fun _ ↦ ((Nat.descFactorial N m : ℝ))⁻¹
      have hw_nn : ∀ ω ∈ (Finset.univ :
          Finset {ω : Fin m → Fin N // Function.Injective ω}), 0 ≤ w ω := fun _ _ ↦ by
        dsimp [w]; positivity
      have hw_sum : ∑ ω ∈ (Finset.univ :
          Finset {ω : Fin m → Fin N // Function.Injective ω}), w ω = 1 := by
        simp only [w, Finset.sum_const, Finset.card_univ, card_inj_eq_descFactorial, nsmul_eq_mul]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hdesc_pos.ne')
      have hconv_pow : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ (2 / p)) :=
        convexOn_rpow (by rw [le_div_iff₀ hp_pos]; linarith)
      have hjensen := hconv_pow.map_sum_le hw_nn hw_sum
        (p := fun ω : {ω : Fin m → Fin N // Function.Injective ω} ↦
          ‖(A * (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p)
        (fun ω _ ↦ Set.mem_Ici.mpr (Real.rpow_nonneg (norm_nonneg _) p))
      simp only [w, smul_eq_mul, ← Finset.mul_sum] at hjensen
      have hpow_simp : ∀ ω : {ω : Fin m → Fin N // Function.Injective ω},
          (‖(A * (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p) ^ (2 / p) =
            ‖(A * (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ (2 : ℝ) := by
        intro ω
        rw [← Real.rpow_mul
          (norm_nonneg (A * (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap),
          mul_div_cancel₀ _ hp_pos.ne']
      simp_rw [hpow_simp] at hjensen
      have hmom_le :
          (∫ ω, ‖(A * (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
            ∂ProbabilityTheory.uniformInjSampleMeasure m N) ^ (1 / p) ≤
          (∫ ω, ‖(A * (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ (2 : ℝ)
            ∂ProbabilityTheory.uniformInjSampleMeasure m N) ^ ((1 : ℝ) / 2) := by
        rw [ProbabilityTheory.integral_uniformInjSampleMeasure,
          ProbabilityTheory.integral_uniformInjSampleMeasure]
        have h1 :
            (((Nat.descFactorial N m : ℝ))⁻¹ *
                ∑ ω : {ω : Fin m → Fin N // Function.Injective ω},
                  ‖(A * (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p) ^ (1 / p) =
              ((((Nat.descFactorial N m : ℝ))⁻¹ *
                  ∑ ω : {ω : Fin m → Fin N // Function.Injective ω},
                    ‖(A * (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p) ^
                  (2 / p)) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_mul
            (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))]
          congr 1
          field_simp [hp_pos.ne']
        rw [h1]
        exact Real.rpow_le_rpow (Real.rpow_nonneg
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)) _) hjensen
          (by positivity)
      have h2_bound := column_subsampling_opNorm_moment_le_inj_two_le hmN A (p := 2) le_rfl
      have hlog_ge1 := two_mul_log_ge_one_of_two_le hm2
      have hmax_eq : max (2 * Real.log (m : ℝ)) ((2 : ℝ) / 2) =
          max (2 * Real.log (m : ℝ)) (p / 2) := by
        have h1 : max (2 * Real.log (m : ℝ)) ((2 : ℝ) / 2) = 2 * Real.log (m : ℝ) :=
          max_eq_left (by linarith)
        have h2 : max (2 * Real.log (m : ℝ)) (p / 2) = 2 * Real.log (m : ℝ) :=
          max_eq_left (by linarith)
        rw [h1, h2]
      rw [hmax_eq] at h2_bound
      exact hmom_le.trans h2_bound

/-- **Without-replacement row subsampling spectral moment bound** (Tropp 2008, Theorem 8 +
Hoeffding 1963, Theorem 4). -/
theorem row_subsampling_opNorm_moment_le_inj
    {N d m : ℕ} [NeZero N] [NeZero m] (hmN : m ≤ N)
    (B : Matrix (Fin N) (Fin d) ℝ) {p : ℝ} (hp : 1 ≤ p) :
    (∫ ω, ‖(coordSelector ω.1 * B).toEuclideanLin.toContinuousLinearMap‖ ^ p
      ∂ProbabilityTheory.uniformInjSampleMeasure m N) ^ (1 / p) ≤
      Real.sqrt ((m : ℝ) / (N : ℝ)) *
        ‖B.toEuclideanLin.toContinuousLinearMap‖ +
      3 * Real.sqrt (max (2 * Real.log m) (p / 2)) * Bᵀ.inducedOneTwoNorm := by
  have hsub_norm : ∀ ω : {ω : Fin m → Fin N // Function.Injective ω},
      ‖(coordSelector ω.1 * B).toEuclideanLin.toContinuousLinearMap‖ =
        ‖(Bᵀ * (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ := fun ω ↦ by
    have heq : (coordSelector ω.1 * B)ᵀ = Bᵀ * (coordSelector ω.1)ᵀ := transpose_mul _ _
    rw [← heq, opNorm_transpose_eq]
  have hint_eq :
      (∫ ω, ‖(coordSelector ω.1 * B).toEuclideanLin.toContinuousLinearMap‖ ^ p
        ∂ProbabilityTheory.uniformInjSampleMeasure m N) =
      (∫ ω, ‖(Bᵀ * (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
        ∂ProbabilityTheory.uniformInjSampleMeasure m N) :=
    MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [hsub_norm ω])
  rw [hint_eq, ← opNorm_transpose_eq B]
  exact column_subsampling_opNorm_moment_le_inj hmN Bᵀ hp

end SubdictionaryWithoutReplacement

section HollowDecouplingWithoutReplacement

private def injCutMatrix {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (T : Finset (Fin N)) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun i j ↦ if (i ∈ T ∧ j ∉ T) ∨ (i ∉ T ∧ j ∈ T) then M i j else 0

private lemma inj_rpow_integral_sum_le {ι α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (s : Finset ι)
    (μ : Measure α) [IsProbabilityMeasure μ] (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, ∀ ω, 0 ≤ f i ω) {p : ℝ} (hp : 1 ≤ p) :
    (∫ ω, (∑ i ∈ s, f i ω) ^ p ∂μ) ^ (1 / p) ≤
      ∑ i ∈ s, (∫ ω, f i ω ^ p ∂μ) ^ (1 / p) := by
  classical
  have := Fintype.ofFinite α
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Real.zero_rpow hp_pos.ne', integral_zero,
      Real.zero_rpow (one_div_ne_zero hp_pos.ne'), le_refl]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha_nn : ∀ ω, 0 ≤ f a ω := hf a (Finset.mem_insert_self a s)
    have hs_nn : ∀ ω, 0 ≤ ∑ i ∈ s, f i ω := fun ω ↦
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi) ω
    have hconv : ∀ g : α → ℝ, (∀ ω, 0 ≤ g ω) →
        (∫ ω, g ω ^ p ∂μ) ^ (1 / p) =
          (∑ ω : α, |μ.real {ω} ^ (1 / p) * g ω| ^ p) ^ (1 / p) := by
      intro g hg
      congr 1
      rw [integral_fintype (f := fun ω ↦ g ω ^ p) (.of_finite)]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      have hw : 0 ≤ μ.real {ω} := measureReal_nonneg
      rw [smul_eq_mul, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hw _) (hg ω)),
        Real.mul_rpow (Real.rpow_nonneg hw _) (hg ω),
        ← Real.rpow_mul hw, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have hlp := Real.Lp_add_le Finset.univ
      (fun ω ↦ μ.real {ω} ^ (1 / p) * f a ω)
      (fun ω ↦ μ.real {ω} ^ (1 / p) * ∑ i ∈ s, f i ω) hp
    simp_rw [← mul_add] at hlp
    rw [← hconv (fun ω ↦ ∑ i ∈ s, f i ω) hs_nn] at hlp
    rw [hconv (fun ω ↦ f a ω + ∑ i ∈ s, f i ω) (fun ω ↦ add_nonneg (ha_nn ω) (hs_nn ω)),
      hconv (f a) ha_nn]
    exact hlp.trans (add_le_add le_rfl (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma opNorm_injReindex {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℝ) (e : m ≃ n) :
    ‖(toEuclideanLin (𝕜 := ℝ) (A.reindex e e)).toContinuousLinearMap‖ =
      ‖(toEuclideanLin (𝕜 := ℝ) A).toContinuousLinearMap‖ := by
  let U : EuclideanSpace ℝ m ≃ₗᵢ[ℝ] EuclideanSpace ℝ n :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun j ↦ x.ofLp (e.symm j))
      invFun := fun y ↦ WithLp.toLp 2 (fun i ↦ y.ofLp (e i))
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun y ↦ by ext j; simp
      map_add' := fun x y ↦ by ext j; rfl
      map_smul' := fun c x ↦ by ext j; rfl
      norm_map' := fun x ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq]
        change (∑ j : n, ‖x.ofLp (e.symm j)‖ ^ 2) = ∑ i : m, ‖x.ofLp i‖ ^ 2
        exact Equiv.sum_comp e.symm fun i ↦ ‖x.ofLp i‖ ^ 2 }
  have hconj : ∀ y : EuclideanSpace ℝ n,
      (toEuclideanLin (𝕜 := ℝ) (A.reindex e e)) y = U ((toEuclideanLin (𝕜 := ℝ) A) (U.symm y)) :=
    fun y ↦ by
      ext j
      simp only [U, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
        toLpLin_apply, Matrix.reindex_apply, Matrix.submatrix_apply, mulVec, dotProduct]
      change (∑ i : n, A (e.symm j) (e.symm i) * y.ofLp i) = ∑ i : m, A (e.symm j) i * y.ofLp (e i)
      simpa only [Equiv.apply_symm_apply] using
        Equiv.sum_comp e.symm fun i ↦ A (e.symm j) i * y.ofLp (e i)
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    rw [LinearMap.coe_toContinuousLinearMap', hconj y, U.norm_map]
    calc ‖(toEuclideanLin (𝕜 := ℝ) A) (U.symm y)‖
        ≤ ‖(toEuclideanLin (𝕜 := ℝ) A).toContinuousLinearMap‖ * ‖U.symm y‖ :=
          ContinuousLinearMap.le_opNorm (toEuclideanLin (𝕜 := ℝ) A).toContinuousLinearMap (U.symm y)
      _ = ‖(toEuclideanLin (𝕜 := ℝ) A).toContinuousLinearMap‖ * ‖y‖ := by rw [U.symm.norm_map]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hx : (toEuclideanLin (𝕜 := ℝ) A) x =
        U.symm ((toEuclideanLin (𝕜 := ℝ) (A.reindex e e)) (U x)) := by
      rw [hconj (U x), U.symm_apply_apply, U.symm_apply_apply]
    rw [LinearMap.coe_toContinuousLinearMap', hx, U.symm.norm_map]
    calc ‖(toEuclideanLin (𝕜 := ℝ) (A.reindex e e)) (U x)‖
        ≤ ‖(toEuclideanLin (𝕜 := ℝ) (A.reindex e e)).toContinuousLinearMap‖ * ‖U x‖ :=
          ContinuousLinearMap.le_opNorm
            (toEuclideanLin (𝕜 := ℝ) (A.reindex e e)).toContinuousLinearMap (U x)
      _ = ‖(toEuclideanLin (𝕜 := ℝ) (A.reindex e e)).toContinuousLinearMap‖ * ‖x‖ := by
          rw [U.norm_map]

private lemma inj_choose_two_mul_mul_sq (k : ℕ) (hk : 1 ≤ k) :
    Nat.choose (2 * k) k * (k * k) =
      Nat.choose (2 * k - 2) (k - 1) * (2 * k * (2 * k - 1)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h1 : Nat.choose (2 * r + 2) (r + 1) * (r + 1) =
      Nat.choose (2 * r + 1) r * (2 * r + 2) := by
    have hpas := Nat.choose_succ_succ (2 * r + 1) r
    have hsr := Nat.choose_succ_right_eq (2 * r + 1) r
    have hsub : 2 * r + 1 - r = r + 1 := by omega
    rw [hsub] at hsr
    calc Nat.choose (2 * r + 2) (r + 1) * (r + 1)
        = (Nat.choose (2 * r + 1) r + Nat.choose (2 * r + 1) (r + 1)) * (r + 1) := by rw [hpas]
      _ = Nat.choose (2 * r + 1) r * (r + 1) + Nat.choose (2 * r + 1) (r + 1) * (r + 1) := by ring
      _ = Nat.choose (2 * r + 1) r * (2 * r + 2) := by rw [hsr]; ring
  have h2 : Nat.choose (2 * r + 1) r * (r + 1) =
      Nat.choose (2 * r) r * (2 * r + 1) := by
    have hpas := Nat.choose_succ_succ (2 * r) r
    have hsr := Nat.choose_succ_right_eq (2 * r) r
    have hsub : 2 * r - r = r := by omega
    rw [hsub] at hsr
    calc Nat.choose (2 * r + 1) r * (r + 1)
        = Nat.choose (2 * r + 1) (r + 1) * (r + 1) := by
            rw [Nat.choose_symm_of_eq_add (by omega : 2 * r + 1 = r + (r + 1))]
      _ = (Nat.choose (2 * r) r + Nat.choose (2 * r) (r + 1)) * (r + 1) := by rw [hpas]
      _ = Nat.choose (2 * r) r * (r + 1) + Nat.choose (2 * r) (r + 1) * (r + 1) := by ring
      _ = Nat.choose (2 * r) r * (2 * r + 1) := by rw [hsr]; ring
  simp only [Nat.succ_sub_one, show 2 * r.succ = 2 * r + 2 by omega, Nat.add_sub_cancel]
  calc Nat.choose (2 * r + 2) (r + 1) * ((r + 1) * (r + 1))
      = (Nat.choose (2 * r + 2) (r + 1) * (r + 1)) * (r + 1) := by ring
    _ = (Nat.choose (2 * r + 1) r * (r + 1)) * (2 * r + 2) := by rw [h1]; ring
    _ = Nat.choose (2 * r) r * ((2 * r + 2) * (2 * r + 1)) := by rw [h2]; ring

private lemma inj_card_powersetCard_mem_notMem {N k : ℕ} (hk : 1 ≤ k) {i j : Fin N}
    (hij : i ≠ j) :
    (((Finset.univ : Finset (Fin N)).powersetCard k).filter fun T ↦ i ∈ T ∧ j ∉ T).card =
      Nat.choose (N - 2) (k - 1) := by
  classical
  set U := ((Finset.univ : Finset (Fin N)).erase i).erase j
  have hU_card : U.card = N - 2 := by
    have hi : i ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ i
    have hj : j ∈ (Finset.univ : Finset (Fin N)).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi, Finset.card_univ,
      Fintype.card_fin]
    omega
  rw [← hU_card, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun T _ ↦ T.erase i) ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx ↦ ?_, by rw [Finset.card_erase_of_mem hT.2.1, hT.1.2]⟩
    rcases Finset.mem_erase.mp hx with ⟨hxi, hxT⟩
    exact Finset.mem_erase.mpr ⟨fun hxj ↦ hT.2.2 (hxj ▸ hxT),
      Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ x⟩⟩
  · intro T₁ hT₁ T₂ hT₂ heq
    simp only [Finset.mem_filter] at hT₁ hT₂
    rw [← Finset.insert_erase hT₁.2.1, ← Finset.insert_erase hT₂.2.1, heq]
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    refine ⟨insert i S, ?_, ?_⟩
    · have hiS : i ∉ S := fun hi ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hS.1 hi)).2).1 rfl
      have hjS : j ∉ S := fun hj ↦ (Finset.mem_erase.mp (hS.1 hj)).1 rfl
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self i S, ?_⟩
      · rw [Finset.card_insert_of_notMem hiS, hS.2]; omega
      · simp [hij.symm, hjS]
    · have hiS : i ∉ S := fun hi ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hS.1 hi)).2).1 rfl
      exact Finset.erase_insert hiS

private lemma vandermonde_descFactorial_sum {N m : ℕ} (hNeven : Even N) :
    (∑ J : Finset (Fin m),
        ((Nat.descFactorial (N / 2) J.card * Nat.descFactorial (N / 2) (m - J.card) : ℝ))) ≤
      (Nat.descFactorial N m : ℝ) := by
  classical
  have hcast :
      (∑ J : Finset (Fin m),
          (Nat.descFactorial (N / 2) J.card * Nat.descFactorial (N / 2) (m - J.card))) =
        Nat.descFactorial N m := by
    calc ∑ J : Finset (Fin m),
          Nat.descFactorial (N / 2) J.card * Nat.descFactorial (N / 2) (m - J.card)
        = ∑ k ∈ Finset.range (m + 1),
            ∑ _J ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
              Nat.descFactorial (N / 2) k * Nat.descFactorial (N / 2) (m - k) := by
          rw [← Finset.sum_fiberwise_of_maps_to
            (g := fun J : Finset (Fin m) ↦ J.card)
            (f := fun J ↦ Nat.descFactorial (N / 2) J.card *
              Nat.descFactorial (N / 2) (m - J.card))
            (s := Finset.univ) (t := Finset.range (m + 1))
            (fun J _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
              ((Finset.card_le_univ J).trans_eq (Fintype.card_fin m))))]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hfilt : (Finset.univ : Finset (Fin m)).powersetCard k =
              Finset.univ.filter fun J : Finset (Fin m) ↦ J.card = k := by
            ext J
            simp
          rw [hfilt]
          exact Finset.sum_congr rfl fun J hJ ↦ by rw [(Finset.mem_filter.mp hJ).2]
      _ = ∑ k ∈ Finset.range (m + 1),
            Nat.choose m k * (Nat.descFactorial (N / 2) k * Nat.descFactorial (N / 2) (m - k)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
      _ = ∑ k ∈ Finset.range (m + 1),
            Nat.factorial m * (Nat.choose (N / 2) k * Nat.choose (N / 2) (m - k)) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [Nat.descFactorial_eq_factorial_mul_choose (N / 2) k,
            Nat.descFactorial_eq_factorial_mul_choose (N / 2) (m - k)]
          have hch := Nat.add_choose_mul_factorial_mul_factorial k (m - k)
          rw [Nat.add_sub_cancel' hkm] at hch
          calc Nat.choose m k * ((Nat.factorial k * Nat.choose (N / 2) k) *
                (Nat.factorial (m - k) * Nat.choose (N / 2) (m - k)))
              = (Nat.choose m (m - k) * Nat.factorial k * Nat.factorial (m - k)) *
                  (Nat.choose (N / 2) k * Nat.choose (N / 2) (m - k)) := by
                rw [Nat.choose_symm hkm]; ring
            _ = Nat.factorial m * (Nat.choose (N / 2) k * Nat.choose (N / 2) (m - k)) := by
                rw [hch]
      _ = Nat.factorial m * ∑ k ∈ Finset.range (m + 1),
            Nat.choose (N / 2) k * Nat.choose (N / 2) (m - k) := (Finset.mul_sum _ _ _).symm
      _ = Nat.factorial m * Nat.choose (N / 2 + N / 2) m := by
          congr 1
          rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      _ = Nat.descFactorial N m := by
          obtain ⟨k, rfl⟩ := hNeven
          rw [show (k + k) / 2 + (k + k) / 2 = k + k by omega,
            Nat.descFactorial_eq_factorial_mul_choose]
  exact le_of_eq (by exact_mod_cast hcast)

private lemma half_idx_mem_filter {N m : ℕ} (hNeven : Even N) (hm2 : 2 ≤ m) (hmN : m ≤ N) :
    ⟨m / 2 - 1, by omega⟩ ∈ (Finset.univ : Finset (Fin (m - 1))).filter
      (fun idx : Fin (m - 1) ↦ idx.1 + 1 ≤ N / 2 ∧ m - (idx.1 + 1) ≤ N / 2) := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  simp only
  obtain ⟨k, rfl⟩ := hNeven
  omega

private lemma cutMatrix_inj_subsampling_moment_le
    {N m : ℕ} (hN2 : 2 ≤ N) (hNeven : Even N) (hm2 : 2 ≤ m) (hmN : m ≤ N)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian)
    {T : Finset (Fin N)} (hT : T.card = N / 2) {p : ℝ} (hp : 1 ≤ p) :
    ∃ (f g : Fin (N / 2) ↪ Fin N),
      (∫ ω, ‖(coordSelector ω.1 * injCutMatrix M T *
          (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
          ∂ProbabilityTheory.uniformInjSampleMeasure m N) ^ (1 / p) ≤
        ((Finset.univ : Finset (Fin (m - 1))).filter
          (fun idx : Fin (m - 1) ↦ idx.1 + 1 ≤ N / 2 ∧ m - (idx.1 + 1) ≤ N / 2) |>.sup'
          ⟨⟨m / 2 - 1, by omega⟩, half_idx_mem_filter hNeven hm2 hmN⟩
          fun idx : Fin (m - 1) ↦
          let m₁ := idx.1 + 1
          let m₂ := m - m₁
          (∫ pω : {ω₁ : Fin m₁ → Fin (N / 2) // Function.Injective ω₁} ×
              {ω₂ : Fin m₂ → Fin (N / 2) // Function.Injective ω₂},
            ‖(coordSelector pω.1.1 * (M.submatrix f g) *
              (coordSelector pω.2.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
            ∂((ProbabilityTheory.uniformInjSampleMeasure m₁ (N / 2)).prod
              (ProbabilityTheory.uniformInjSampleMeasure m₂ (N / 2)))) ^ (1 / p)) := by
  classical
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hN_pos : 0 < N := by omega
  have hTc_card : (Finset.univ \ T).card = N / 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hT]
    obtain ⟨k, rfl⟩ := hNeven; omega
  let eT : Fin (N / 2) ≃ ↥T := (T.orderIsoOfFin hT).toEquiv
  let eTc : Fin (N / 2) ≃ ↥(Finset.univ \ T) :=
    ((Finset.univ \ T).orderIsoOfFin hTc_card).toEquiv
  let f : Fin (N / 2) ↪ Fin N := ⟨fun i ↦ (eT i).1, fun a b h ↦ eT.injective (Subtype.ext h)⟩
  let g : Fin (N / 2) ↪ Fin N := ⟨fun j ↦ (eTc j).1, fun a b h ↦ eTc.injective (Subtype.ext h)⟩
  refine ⟨f, g, ?_⟩
  let mask : (Fin m → Fin N) → Finset (Fin m) := fun ω ↦ Finset.univ.filter fun s ↦ ω s ∈ T
  let filtIdx : Finset (Fin (m - 1)) := (Finset.univ : Finset (Fin (m - 1))).filter
    fun idx ↦ idx.1 + 1 ≤ N / 2 ∧ m - (idx.1 + 1) ≤ N / 2
  have hfilt_ne : filtIdx.Nonempty := ⟨⟨m / 2 - 1, by omega⟩, half_idx_mem_filter hNeven hm2 hmN⟩
  set S_sup : ℝ := filtIdx.sup' hfilt_ne fun idx : Fin (m - 1) ↦
    let m₁ := idx.1 + 1
    let m₂ := m - m₁
    (∫ pω : {ω₁ : Fin m₁ → Fin (N / 2) // Function.Injective ω₁} ×
        {ω₂ : Fin m₂ → Fin (N / 2) // Function.Injective ω₂},
      ‖(coordSelector pω.1.1 * (M.submatrix f g) *
        (coordSelector pω.2.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
      ∂((ProbabilityTheory.uniformInjSampleMeasure m₁ (N / 2)).prod
        (ProbabilityTheory.uniformInjSampleMeasure m₂ (N / 2)))) ^ (1 / p)
  have hS_sup_nn : 0 ≤ S_sup := by
    obtain ⟨idx₀, hidx₀⟩ := hfilt_ne
    have hnn : 0 ≤
        (∫ pω : {ω₁ : Fin (idx₀.1 + 1) → Fin (N / 2) // Function.Injective ω₁} ×
            {ω₂ : Fin (m - (idx₀.1 + 1)) → Fin (N / 2) // Function.Injective ω₂},
          ‖(coordSelector pω.1.1 * (M.submatrix f g) *
            (coordSelector pω.2.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
          ∂((ProbabilityTheory.uniformInjSampleMeasure (idx₀.1 + 1) (N / 2)).prod
            (ProbabilityTheory.uniformInjSampleMeasure (m - (idx₀.1 + 1)) (N / 2)))) ^ (1 / p) :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _
    exact hnn.trans (Finset.le_sup' (f := fun idx : Fin (m - 1) ↦
      let m₁ := idx.1 + 1
      let m₂ := m - m₁
      (∫ pω : {ω₁ : Fin m₁ → Fin (N / 2) // Function.Injective ω₁} ×
          {ω₂ : Fin m₂ → Fin (N / 2) // Function.Injective ω₂},
        ‖(coordSelector pω.1.1 * (M.submatrix f g) *
          (coordSelector pω.2.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
        ∂((ProbabilityTheory.uniformInjSampleMeasure m₁ (N / 2)).prod
          (ProbabilityTheory.uniformInjSampleMeasure m₂ (N / 2)))) ^ (1 / p)) hidx₀)
  have hsplit_sum :
      ∫ ω, ‖(coordSelector ω.1 * injCutMatrix M T *
          (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
          ∂ProbabilityTheory.uniformInjSampleMeasure m N =
        ((Nat.descFactorial N m : ℝ))⁻¹ * ∑ J : Finset (Fin m),
          ∑ ω ∈ Finset.univ.filter
              (fun ω : {ω : Fin m → Fin N // Function.Injective ω} ↦ mask ω.1 = J),
            ‖(coordSelector ω.1 * injCutMatrix M T *
              (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p := by
    rw [ProbabilityTheory.integral_uniformInjSampleMeasure,
      ← Finset.sum_fiberwise (Finset.univ : Finset {ω : Fin m → Fin N // Function.Injective ω})
        (fun ω ↦ mask ω.1)]
  rw [hsplit_sum]
  suffices hgoal :
      ((Nat.descFactorial N m : ℝ))⁻¹ * ∑ J : Finset (Fin m),
          ∑ ω ∈ Finset.univ.filter
              (fun ω : {ω : Fin m → Fin N // Function.Injective ω} ↦ mask ω.1 = J),
            ‖(coordSelector ω.1 * injCutMatrix M T *
              (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p ≤ S_sup ^ p by
    have hint_nn : 0 ≤ ((Nat.descFactorial N m : ℝ))⁻¹ * ∑ J : Finset (Fin m),
        ∑ ω ∈ Finset.univ.filter
            (fun ω : {ω : Fin m → Fin N // Function.Injective ω} ↦ mask ω.1 = J),
          ‖(coordSelector ω.1 * injCutMatrix M T *
            (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
        positivity)
    calc (((Nat.descFactorial N m : ℝ))⁻¹ * ∑ J : Finset (Fin m), _) ^ (1 / p)
        ≤ (S_sup ^ p) ^ (1 / p) := Real.rpow_le_rpow hint_nn hgoal (by positivity)
      _ = S_sup := by
          rw [← Real.rpow_mul hS_sup_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hJ_bound : ∀ J : Finset (Fin m),
      ∑ ω ∈ Finset.univ.filter
          (fun ω : {ω : Fin m → Fin N // Function.Injective ω} ↦ mask ω.1 = J),
        ‖(coordSelector ω.1 * injCutMatrix M T *
          (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p ≤
        ((Nat.descFactorial (N / 2) J.card * Nat.descFactorial (N / 2) (m - J.card) : ℝ)) *
          S_sup ^ p := by
    intro J
    by_cases hJ0 : J.card = 0
    · have hzero : ∀ ω ∈ Finset.univ.filter
          (fun ω : {ω : Fin m → Fin N // Function.Injective ω} ↦ mask ω.1 = J),
          ‖(coordSelector ω.1 * injCutMatrix M T *
            (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p = 0 := by
        intro ω hω
        have hmω : mask ω.1 = J := (Finset.mem_filter.mp hω).2
        have hmat0 : coordSelector ω.1 * injCutMatrix M T * (coordSelector ω.1)ᵀ = 0 := by
          ext s₁ s₂
          have hs₁ : ω.1 s₁ ∉ T := fun hmem ↦ by
            have : s₁ ∈ mask ω.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
            rw [hmω] at this
            exact absurd (Finset.card_pos.mpr ⟨s₁, this⟩) (by omega)
          have hs₂ : ω.1 s₂ ∉ T := fun hmem ↦ by
            have : s₂ ∈ mask ω.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
            rw [hmω] at this
            exact absurd (Finset.card_pos.mpr ⟨s₂, this⟩) (by omega)
          rw [coordSelector_mul_mul_transpose_apply]
          simp [injCutMatrix, hs₁, hs₂]
        simp [hmat0, Real.zero_rpow hp_pos.ne']
      rw [Finset.sum_eq_zero hzero]
      positivity
    by_cases hJm : J.card = m
    · have hzero : ∀ ω ∈ Finset.univ.filter
          (fun ω : {ω : Fin m → Fin N // Function.Injective ω} ↦ mask ω.1 = J),
          ‖(coordSelector ω.1 * injCutMatrix M T *
            (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p = 0 := by
        intro ω hω
        have hmω : mask ω.1 = J := (Finset.mem_filter.mp hω).2
        have hJ_univ : J = Finset.univ :=
          Finset.eq_univ_of_card J (by rw [Fintype.card_fin]; exact hJm)
        have hs₁ : ∀ s : Fin m, ω.1 s ∈ T := fun s ↦ by
          have : s ∈ mask ω.1 := by rw [hmω, hJ_univ]; exact Finset.mem_univ s
          exact (Finset.mem_filter.mp this).2
        have hmat0 : coordSelector ω.1 * injCutMatrix M T * (coordSelector ω.1)ᵀ = 0 := by
          ext s₁ s₂
          rw [coordSelector_mul_mul_transpose_apply]
          simp [injCutMatrix, hs₁ s₁, hs₁ s₂]
        simp [hmat0, Real.zero_rpow hp_pos.ne']
      rw [Finset.sum_eq_zero hzero]
      positivity
    by_cases hJ_half : N / 2 < J.card ∨ N / 2 < m - J.card
    · have hempty : Finset.univ.filter
          (fun ω : {ω : Fin m → Fin N // Function.Injective ω} ↦ mask ω.1 = J) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ω _ hmω
        rcases hJ_half with h1 | h2
        · have hsub : J.image ω.1 ⊆ T := by
            intro n hn
            obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hn
            rw [← hmω] at hs
            exact (Finset.mem_filter.mp hs).2
          have hle := (Finset.card_image_of_injective J ω.2).symm.trans_le
            ((Finset.card_le_card hsub).trans_eq hT)
          omega
        · have hJc_card : (Finset.univ \ J).card = m - J.card := by
            simp [Finset.card_sdiff]
          have hsub : (Finset.univ \ J).image ω.1 ⊆ Finset.univ \ T := by
            intro n hn
            obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hn
            have hs' := (Finset.mem_sdiff.mp hs).2
            rw [← hmω] at hs'
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hT' ↦ ?_⟩
            exact hs' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT'⟩)
          have hle := hJc_card.symm.trans_le ((Finset.card_image_of_injective _ ω.2).symm.trans_le
            ((Finset.card_le_card hsub).trans_eq hTc_card))
          omega
      rw [hempty, Finset.sum_empty]
      positivity
    push Not at hJ_half
    have hJ_lt : J.card < m := lt_of_le_of_ne (le_trans (Finset.card_le_univ J) (by simp)) hJm
    set m₁ : ℕ := J.card
    set m₂ : ℕ := m - m₁
    have hm₁_pos : 1 ≤ m₁ := Nat.one_le_iff_ne_zero.mpr hJ0
    have hm₂_pos : 1 ≤ m₂ := by omega
    have hm₁_half : m₁ ≤ N / 2 := hJ_half.1
    have hm₂_half : m₂ ≤ N / 2 := hJ_half.2
    have hJc_card : (Finset.univ \ J).card = m₂ := by simp [Finset.card_sdiff, m₁, m₂]
    let eCompl : ↥(Finset.univ \ J) ≃ ↥((J : Set (Fin m))ᶜ) :=
      Equiv.subtypeEquivRight fun x ↦ by simp [Finset.mem_sdiff]
    let eJ : Fin m₁ ⊕ Fin m₂ ≃ Fin m :=
      ((J.orderIsoOfFin rfl).toEquiv.sumCongr
        (((Finset.univ \ J).orderIsoOfFin hJc_card).toEquiv.trans eCompl)).trans
        (Equiv.Set.sumCompl (J : Set (Fin m)))
    have heJ_inl : ∀ a : Fin m₁, eJ (Sum.inl a) = ((J.orderIsoOfFin rfl) a : Fin m) := fun _ ↦ rfl
    have heJ_inr : ∀ b : Fin m₂,
        eJ (Sum.inr b) = (((Finset.univ \ J).orderIsoOfFin hJc_card) b : Fin m) := fun _ ↦ rfl
    let φFun : (Fin m₁ → Fin (N / 2)) × (Fin m₂ → Fin (N / 2)) → (Fin m → Fin N) :=
      fun pω s ↦ match eJ.symm s with
        | Sum.inl a => f (pω.1 a)
        | Sum.inr b => g (pω.2 b)
    have hφ_inj_fn : ∀ pω : {ω₁ : Fin m₁ → Fin (N / 2) // Function.Injective ω₁} ×
        {ω₂ : Fin m₂ → Fin (N / 2) // Function.Injective ω₂},
        Function.Injective (φFun (pω.1.1, pω.2.1)) := by
      intro pω s₁ s₂ heq
      dsimp only [φFun] at heq
      cases h1 : eJ.symm s₁ with
      | inl a₁ =>
        cases h2 : eJ.symm s₂ with
        | inl a₂ =>
          rw [h1, h2] at heq
          dsimp only at heq
          have ha : a₁ = a₂ := pω.1.2 (f.injective heq)
          exact eJ.symm.injective (by rw [h1, h2, ha])
        | inr b₂ =>
          rw [h1, h2] at heq
          dsimp only at heq
          have ha₁ : f (pω.1.1 a₁) ∈ T := (eT (pω.1.1 a₁)).2
          have hb₂ : g (pω.2.1 b₂) ∉ T := (Finset.mem_sdiff.mp (eTc (pω.2.1 b₂)).2).2
          rw [heq] at ha₁
          exact absurd ha₁ hb₂
      | inr b₁ =>
        cases h2 : eJ.symm s₂ with
        | inl a₂ =>
          rw [h1, h2] at heq
          dsimp only at heq
          have ha₂ : f (pω.1.1 a₂) ∈ T := (eT (pω.1.1 a₂)).2
          have hb₁ : g (pω.2.1 b₁) ∉ T := (Finset.mem_sdiff.mp (eTc (pω.2.1 b₁)).2).2
          rw [← heq] at ha₂
          exact absurd ha₂ hb₁
        | inr b₂ =>
          rw [h1, h2] at heq
          dsimp only at heq
          have hb : b₁ = b₂ := pω.2.2 (g.injective heq)
          exact eJ.symm.injective (by rw [h1, h2, hb])
    let φ : {ω₁ : Fin m₁ → Fin (N / 2) // Function.Injective ω₁} ×
        {ω₂ : Fin m₂ → Fin (N / 2) // Function.Injective ω₂} →
        {ω : Fin m → Fin N // Function.Injective ω} :=
      fun pω ↦ ⟨φFun (pω.1.1, pω.2.1), hφ_inj_fn pω⟩
    have hφ_mem : ∀ pω, φ pω ∈ Finset.univ.filter
        (fun ω : {ω : Fin m → Fin N // Function.Injective ω} ↦ mask ω.1 = J) := by
      intro pω
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      ext s
      simp only [mask, Finset.mem_filter, Finset.mem_univ, true_and, φ, φFun]
      cases h : eJ.symm s with
      | inl a =>
        have hs : s ∈ J := by
          have := eJ.apply_symm_apply s
          rw [h, heJ_inl] at this
          rw [← this]
          exact ((J.orderIsoOfFin rfl) a).2
        refine ⟨fun _ ↦ hs, fun _ ↦ (eT (pω.1.1 a)).2⟩
      | inr b =>
        have hs : s ∉ J := by
          have := eJ.apply_symm_apply s
          rw [h, heJ_inr] at this
          rw [← this]
          exact (Finset.mem_sdiff.mp (((Finset.univ \ J).orderIsoOfFin hJc_card) b).2).2
        have hnotT : g (pω.2.1 b) ∉ T := (Finset.mem_sdiff.mp (eTc (pω.2.1 b)).2).2
        exact ⟨fun hT' ↦ absurd hT' hnotT, fun hJ' ↦ absurd hJ' hs⟩
    have hφ_inj : Set.InjOn φ Set.univ := by
      intro pω₁ _ pω₂ _ heq
      have hfn := congrArg Subtype.val heq
      refine Prod.ext (Subtype.ext (funext fun a ↦ ?_)) (Subtype.ext (funext fun b ↦ ?_))
      · have h1 := congrFun hfn (eJ (Sum.inl a))
        simp only [φ, φFun, Equiv.symm_apply_apply] at h1
        exact f.injective h1
      · have h2 := congrFun hfn (eJ (Sum.inr b))
        simp only [φ, φFun, Equiv.symm_apply_apply] at h2
        exact g.injective h2
    have hφ_surj : ∀ ω ∈ Finset.univ.filter
        (fun ω : {ω : Fin m → Fin N // Function.Injective ω} ↦ mask ω.1 = J),
        ∃ pω ∈ Finset.univ, φ pω = ω := by
      intro ω hω
      have hmω : mask ω.1 = J := (Finset.mem_filter.mp hω).2
      have hmemT : ∀ a : Fin m₁, ω.1 (eJ (Sum.inl a)) ∈ T := fun a ↦ by
        have hs : eJ (Sum.inl a) ∈ J := by
          rw [heJ_inl]; exact ((J.orderIsoOfFin rfl) a).2
        rw [← hmω] at hs
        exact (Finset.mem_filter.mp hs).2
      have hmemTc : ∀ b : Fin m₂, ω.1 (eJ (Sum.inr b)) ∈ Finset.univ \ T := fun b ↦ by
        have hs : eJ (Sum.inr b) ∈ Finset.univ \ J := by
          rw [heJ_inr]; exact ((Finset.univ \ J).orderIsoOfFin hJc_card b).2
        rw [← hmω] at hs
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hT' ↦ ?_⟩
        exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT'⟩)
      let ω₁ : Fin m₁ → Fin (N / 2) := fun a ↦ eT.symm ⟨ω.1 (eJ (Sum.inl a)), hmemT a⟩
      let ω₂ : Fin m₂ → Fin (N / 2) := fun b ↦ eTc.symm ⟨ω.1 (eJ (Sum.inr b)), hmemTc b⟩
      have hω₁_inj : Function.Injective ω₁ := fun a₁ a₂ ha ↦ by
        have := congrArg (fun k ↦ (eT k).1) ha
        simp only [ω₁, Equiv.apply_symm_apply] at this
        exact Sum.inl.inj (eJ.injective (ω.2 this))
      have hω₂_inj : Function.Injective ω₂ := fun b₁ b₂ hb ↦ by
        have := congrArg (fun k ↦ (eTc k).1) hb
        simp only [ω₂, Equiv.apply_symm_apply] at this
        exact Sum.inr.inj (eJ.injective (ω.2 this))
      refine ⟨(⟨ω₁, hω₁_inj⟩, ⟨ω₂, hω₂_inj⟩), Finset.mem_univ _, Subtype.ext (funext fun s ↦ ?_)⟩
      cases h : eJ.symm s with
      | inl a =>
        simp only [φ, φFun, h]
        have hs : eJ (Sum.inl a) = s := by rw [← h, eJ.apply_symm_apply]
        rw [← hs]
        have happ := eT.apply_symm_apply ⟨ω.1 (eJ (Sum.inl a)), hmemT a⟩
        exact congrArg Subtype.val happ
      | inr b =>
        simp only [φ, φFun, h]
        have hs : eJ (Sum.inr b) = s := by rw [← h, eJ.apply_symm_apply]
        rw [← hs]
        have happ := eTc.apply_symm_apply ⟨ω.1 (eJ (Sum.inr b)), hmemTc b⟩
        exact congrArg Subtype.val happ
    rw [← Finset.sum_bij (fun pω _ ↦ φ pω) (fun pω _ ↦ hφ_mem pω)
      (fun pω₁ _ pω₂ _ h ↦ hφ_inj trivial trivial h)
      (fun ω hω ↦ let ⟨pω, hpω, h⟩ := hφ_surj ω hω; ⟨pω, hpω, h⟩)
      (fun _ _ ↦ rfl)]
    have hnorm_eq : ∀ pω : {ω₁ : Fin m₁ → Fin (N / 2) // Function.Injective ω₁} ×
        {ω₂ : Fin m₂ → Fin (N / 2) // Function.Injective ω₂},
        ‖(coordSelector (φ pω).1 * injCutMatrix M T *
          (coordSelector (φ pω).1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ =
        ‖(coordSelector pω.1.1 * (M.submatrix f g) *
          (coordSelector pω.2.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ := by
      intro pω
      set B := coordSelector pω.1.1 * (M.submatrix f g) * (coordSelector pω.2.1)ᵀ
      have hreidx : (coordSelector (φ pω).1 * injCutMatrix M T *
          (coordSelector (φ pω).1)ᵀ).reindex eJ.symm eJ.symm =
          Matrix.fromBlocks (0 : Matrix (Fin m₁) (Fin m₁) ℝ) B Bᵀ
            (0 : Matrix (Fin m₂) (Fin m₂) ℝ) := by
        ext u v
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, coordSelector_mul_mul_transpose_apply]
        cases u with
        | inl a₁ =>
          cases v with
          | inl a₂ =>
            have ha₁ : f (pω.1.1 a₁) ∈ T := (eT (pω.1.1 a₁)).2
            have ha₂ : f (pω.1.1 a₂) ∈ T := (eT (pω.1.1 a₂)).2
            simp [φ, φFun, injCutMatrix, ha₁, ha₂]
          | inr b₂ =>
            have ha₁ : f (pω.1.1 a₁) ∈ T := (eT (pω.1.1 a₁)).2
            have hb₂ : g (pω.2.1 b₂) ∉ T := (Finset.mem_sdiff.mp (eTc (pω.2.1 b₂)).2).2
            simp [φ, φFun, injCutMatrix, B, ha₁, hb₂]
        | inr b₁ =>
          cases v with
          | inl a₂ =>
            have hb₁ : g (pω.2.1 b₁) ∉ T := (Finset.mem_sdiff.mp (eTc (pω.2.1 b₁)).2).2
            have ha₂ : f (pω.1.1 a₂) ∈ T := (eT (pω.1.1 a₂)).2
            have hsym : M (g (pω.2.1 b₁)) (f (pω.1.1 a₂)) =
                M (f (pω.1.1 a₂)) (g (pω.2.1 b₁)) := by
              have := congrFun (congrFun hM (f (pω.1.1 a₂))) (g (pω.2.1 b₁))
              simpa only [Matrix.conjTranspose_apply, RCLike.star_def, star_trivial] using this
            simp [φ, φFun, injCutMatrix, B, hb₁, ha₂, hsym]
          | inr b₂ =>
            have hb₁ : g (pω.2.1 b₁) ∉ T := (Finset.mem_sdiff.mp (eTc (pω.2.1 b₁)).2).2
            have hb₂ : g (pω.2.1 b₂) ∉ T := (Finset.mem_sdiff.mp (eTc (pω.2.1 b₂)).2).2
            simp [φ, φFun, injCutMatrix, hb₁, hb₂]
      change ‖(toEuclideanLin (𝕜 := ℝ)
        (coordSelector (φ pω).1 * injCutMatrix M T *
          (coordSelector (φ pω).1)ᵀ)).toContinuousLinearMap‖ =
        ‖(toEuclideanLin (𝕜 := ℝ) B).toContinuousLinearMap‖
      rw [← opNorm_injReindex _ eJ.symm, hreidx]
      exact opNorm_fromBlocks_antiDiag B
    simp_rw [hnorm_eq]
    let idx : Fin (m - 1) := ⟨m₁ - 1, by omega⟩
    have hm₁_idx : idx.1 + 1 = m₁ := by dsimp [idx]; omega
    have hidx_mem : idx ∈ filtIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [hm₁_idx]; exact ⟨hm₁_half, hm₂_half⟩⟩
    have hidx_le :
        (∫ pω : {ω₁ : Fin m₁ → Fin (N / 2) // Function.Injective ω₁} ×
            {ω₂ : Fin m₂ → Fin (N / 2) // Function.Injective ω₂},
          ‖(coordSelector pω.1.1 * (M.submatrix f g) *
            (coordSelector pω.2.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
          ∂((ProbabilityTheory.uniformInjSampleMeasure m₁ (N / 2)).prod
            (ProbabilityTheory.uniformInjSampleMeasure m₂ (N / 2)))) ≤ S_sup ^ p := by
      have hle := Finset.le_sup' (f := fun idx' : Fin (m - 1) ↦
        let m₁' := idx'.1 + 1
        let m₂' := m - m₁'
        (∫ pω : {ω₁ : Fin m₁' → Fin (N / 2) // Function.Injective ω₁} ×
            {ω₂ : Fin m₂' → Fin (N / 2) // Function.Injective ω₂},
          ‖(coordSelector pω.1.1 * (M.submatrix f g) *
            (coordSelector pω.2.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
          ∂((ProbabilityTheory.uniformInjSampleMeasure m₁' (N / 2)).prod
            (ProbabilityTheory.uniformInjSampleMeasure m₂' (N / 2)))) ^ (1 / p))
        hidx_mem
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (integral_nonneg fun _ ↦
        Real.rpow_nonneg (norm_nonneg _) p) _) hle hp_pos.le
      rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
        one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hpow
      have hm₁_eq : idx.1 + 1 = m₁ := hm₁_idx
      generalize idx.1 + 1 = r at hpow hm₁_eq
      subst hm₁_eq
      exact hpow
    have hprod_int :
        (∫ pω : {ω₁ : Fin m₁ → Fin (N / 2) // Function.Injective ω₁} ×
            {ω₂ : Fin m₂ → Fin (N / 2) // Function.Injective ω₂},
          ‖(coordSelector pω.1.1 * (M.submatrix f g) *
            (coordSelector pω.2.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
          ∂((ProbabilityTheory.uniformInjSampleMeasure m₁ (N / 2)).prod
            (ProbabilityTheory.uniformInjSampleMeasure m₂ (N / 2)))) =
        ((Nat.descFactorial (N / 2) m₁ * Nat.descFactorial (N / 2) m₂ : ℝ))⁻¹ *
          ∑ pω : {ω₁ : Fin m₁ → Fin (N / 2) // Function.Injective ω₁} ×
              {ω₂ : Fin m₂ → Fin (N / 2) // Function.Injective ω₂},
            ‖(coordSelector pω.1.1 * (M.submatrix f g) *
              (coordSelector pω.2.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p := by
      have hm1_prob := ProbabilityTheory.isProbabilityMeasure_uniformInjSampleMeasure hm₁_half
      have hm2_prob := ProbabilityTheory.isProbabilityMeasure_uniformInjSampleMeasure hm₂_half
      rw [integral_prod _ (.of_finite)]
      simp_rw [ProbabilityTheory.integral_uniformInjSampleMeasure, ← Finset.mul_sum, ← mul_assoc,
        mul_inv, Fintype.sum_prod_type]
    rw [hprod_int] at hidx_le
    have hdesc_pos1 : 0 < Nat.descFactorial (N / 2) m₁ := Nat.descFactorial_pos.mpr hm₁_half
    have hdesc_pos2 : 0 < Nat.descFactorial (N / 2) m₂ := Nat.descFactorial_pos.mpr hm₂_half
    have hprod_pos :
        (0 : ℝ) < (Nat.descFactorial (N / 2) m₁ * Nat.descFactorial (N / 2) m₂ : ℝ) :=
      mul_pos (Nat.cast_pos.mpr hdesc_pos1) (Nat.cast_pos.mpr hdesc_pos2)
    rwa [inv_mul_le_iff₀ hprod_pos] at hidx_le
  have hdesc_pos : 0 < Nat.descFactorial N m := Nat.descFactorial_pos.mpr hmN
  calc ((Nat.descFactorial N m : ℝ))⁻¹ * ∑ J : Finset (Fin m),
          ∑ ω ∈ Finset.univ.filter
              (fun ω : {ω : Fin m → Fin N // Function.Injective ω} ↦ mask ω.1 = J),
            ‖(coordSelector ω.1 * injCutMatrix M T *
              (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
      ≤ ((Nat.descFactorial N m : ℝ))⁻¹ * ∑ J : Finset (Fin m),
          ((Nat.descFactorial (N / 2) J.card * Nat.descFactorial (N / 2) (m - J.card) : ℝ)) *
            S_sup ^ p :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun J _ ↦ hJ_bound J) (by positivity)
    _ = ((Nat.descFactorial N m : ℝ))⁻¹ *
          ((∑ J : Finset (Fin m),
            (Nat.descFactorial (N / 2) J.card * Nat.descFactorial (N / 2) (m - J.card) : ℝ)) *
            S_sup ^ p) := by rw [← Finset.sum_mul]
    _ ≤ ((Nat.descFactorial N m : ℝ))⁻¹ * ((Nat.descFactorial N m : ℝ) * S_sup ^ p) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (vandermonde_descFactorial_sum hNeven) (by positivity))
          (by positivity)
    _ = S_sup ^ p := inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hdesc_pos.ne') _

/-- **Without-replacement hollow-matrix decoupling** (Tropp 2008, Theorem 9 + Hoeffding /
Vandermonde): for an even integer `N ≥ 2`, a hollow symmetric matrix `M ∈ ℝ^{N × N}`, `2 ≤ m ≤ N`,
and `p ≥ 1`, there exist injective embeddings `f, g : Fin (N / 2) ↪ Fin N` defining an
`(N / 2) × (N / 2)` submatrix `M.submatrix f g` such that
`(𝔼_{inj} ‖S M Sᵀ‖₂^p)^{1/p} ≤ 2 max_{m₁+m₂=m, 1 ≤ m₁,m₂ ≤ N/2} (𝔼_{inj} ‖S₁ (M.submatrix f g)
S₂ᵀ‖₂^p)^{1/p}`. -/
theorem exists_submatrix_hollow_subsampling_moment_le_inj
    {N m : ℕ} (hN2 : 2 ≤ N) (hNeven : Even N) (hm2 : 2 ≤ m) (hmN : m ≤ N)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian) (hdiag : ∀ i, M i i = 0)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ (f g : Fin (N / 2) ↪ Fin N),
      (∫ ω, ‖(coordSelector ω.1 * M *
          (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
          ∂ProbabilityTheory.uniformInjSampleMeasure m N) ^ (1 / p) ≤
        2 * ((Finset.univ : Finset (Fin (m - 1))).filter
          (fun idx : Fin (m - 1) ↦ idx.1 + 1 ≤ N / 2 ∧ m - (idx.1 + 1) ≤ N / 2) |>.sup'
          ⟨⟨m / 2 - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp only; obtain ⟨k, rfl⟩ := hNeven; omega⟩⟩
          fun idx : Fin (m - 1) ↦
          let m₁ := idx.1 + 1
          let m₂ := m - m₁
          (∫ pω : {ω₁ : Fin m₁ → Fin (N / 2) // Function.Injective ω₁} ×
              {ω₂ : Fin m₂ → Fin (N / 2) // Function.Injective ω₂},
            ‖(coordSelector pω.1.1 * (M.submatrix f g) *
              (coordSelector pω.2.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
            ∂((ProbabilityTheory.uniformInjSampleMeasure m₁ (N / 2)).prod
              (ProbabilityTheory.uniformInjSampleMeasure m₂ (N / 2)))) ^ (1 / p)) := by
  classical
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  obtain ⟨k, hkN⟩ := hNeven
  have hN_eq : N = 2 * k := by omega
  have hk1 : 1 ≤ k := by omega
  have hk_eq : N / 2 = k := by omega
  have hk_pos : 0 < k := by omega
  set P : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard k
  have hP_card : P.card = Nat.choose (2 * k) k := by simp [P, hN_eq]
  have hP_ne : P.Nonempty := by
    rw [← Finset.card_pos, hP_card]
    exact Nat.choose_pos (by omega)
  set c_num : ℕ := 2 * Nat.choose (2 * k - 2) (k - 1)
  have hc_num_pos : 0 < c_num := by
    have : 0 < Nat.choose (2 * k - 2) (k - 1) := Nat.choose_pos (by omega)
    omega
  have hsum_Msplit : ∀ i j : Fin N, ∑ T ∈ P, injCutMatrix M T i j = (c_num : ℝ) * M i j := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [injCutMatrix, hdiag i]
    · have hfilter : ∑ T ∈ P, injCutMatrix M T i j =
          ((P.filter fun T ↦ (i ∈ T ∧ j ∉ T) ∨ (i ∉ T ∧ j ∈ T)).card : ℝ) * M i j := by
        simp only [injCutMatrix]
        rw [← Finset.sum_filter]
        simp
      rw [hfilter]; congr 2
      have hdisj : Disjoint (P.filter fun T ↦ i ∈ T ∧ j ∉ T)
          (P.filter fun T ↦ j ∈ T ∧ i ∉ T) := by
        rw [Finset.disjoint_filter]; intro T _ h1 h2; exact h1.2 h2.1
      have hunion : (P.filter fun T ↦ (i ∈ T ∧ j ∉ T) ∨ (i ∉ T ∧ j ∈ T)) =
          (P.filter fun T ↦ i ∈ T ∧ j ∉ T) ∪ (P.filter fun T ↦ j ∈ T ∧ i ∉ T) := by
        ext T; simp only [Finset.mem_filter, Finset.mem_union]; tauto
      rw [hunion, Finset.card_union_of_disjoint hdisj,
        inj_card_powersetCard_mem_notMem hk1 hij,
        inj_card_powersetCard_mem_notMem hk1 (Ne.symm hij), hN_eq]
      omega
  set scale : ℝ := (P.card : ℝ) / (c_num : ℝ)
  have hscale_nonneg : 0 ≤ scale := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hscale_le_two : scale ≤ 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hc_num_pos)]
    have hbin := inj_choose_two_mul_mul_sq k hk1
    have h4k : (2 * k) * (2 * k - 1) ≤ (2 * k) * (2 * k) := Nat.mul_le_mul_left _ (by omega)
    have hmul_le : Nat.choose (2 * k) k * (k * k) ≤ (2 * c_num) * (k * k) := by
      dsimp [c_num]; nlinarith
    have hnat : P.card ≤ 2 * c_num := by
      rw [hP_card]; exact Nat.le_of_mul_le_mul_right hmul_le (Nat.mul_pos hk_pos hk_pos)
    exact_mod_cast hnat
  have hM_decomp : ∀ ω : {ω : Fin m → Fin N // Function.Injective ω},
      coordSelector ω.1 * M * (coordSelector ω.1)ᵀ =
        (scale / (P.card : ℝ)) • ∑ T ∈ P,
          coordSelector ω.1 * injCutMatrix M T * (coordSelector ω.1)ᵀ := by
    intro ω; ext i j
    simp only [Matrix.smul_apply, Matrix.sum_apply, coordSelector_mul_mul_transpose_apply,
      smul_eq_mul, hsum_Msplit]
    have hP0 : (P.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hP_ne)
    have hc0 : (c_num : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc_num_pos.ne'
    dsimp [scale]; field_simp
  have hm_prob := ProbabilityTheory.isProbabilityMeasure_uniformInjSampleMeasure hmN
  have havg_bound :
      (∫ ω, ‖(coordSelector ω.1 * M *
          (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
          ∂ProbabilityTheory.uniformInjSampleMeasure m N) ^ (1 / p) ≤
        2 * ((P.card : ℝ)⁻¹ * ∑ T ∈ P,
          (∫ ω, ‖(coordSelector ω.1 * injCutMatrix M T *
            (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
            ∂ProbabilityTheory.uniformInjSampleMeasure m N) ^ (1 / p)) := by
    have hP_pos : (0 : ℝ) < P.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hP_ne)
    have hpt : ∀ ω : {ω : Fin m → Fin N // Function.Injective ω},
        ‖(coordSelector ω.1 * M *
          (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ≤
          ∑ T ∈ P, (scale / (P.card : ℝ)) *
            ‖(coordSelector ω.1 * injCutMatrix M T *
              (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ := by
      intro ω
      have hlin :
          ((scale / (P.card : ℝ)) • ∑ T ∈ P,
            coordSelector ω.1 * injCutMatrix M T *
              (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap =
          (scale / (P.card : ℝ)) • ∑ T ∈ P,
            (coordSelector ω.1 * injCutMatrix M T *
              (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap := by
        ext x; simp
      rw [hM_decomp ω, hlin, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hscale_nonneg hP_pos.le), ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _)
        (div_nonneg hscale_nonneg hP_pos.le)
    have hmono :
        (∫ ω, ‖(coordSelector ω.1 * M *
            (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
            ∂ProbabilityTheory.uniformInjSampleMeasure m N) ^ (1 / p) ≤
          (∫ ω, (∑ T ∈ P, (scale / (P.card : ℝ)) *
            ‖(coordSelector ω.1 * injCutMatrix M T *
              (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖) ^ p
            ∂ProbabilityTheory.uniformInjSampleMeasure m N) ^ (1 / p) := by
      refine Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
        (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
          (.of_finite) (ae_of_all _ fun ω ↦
            Real.rpow_le_rpow (norm_nonneg _) (hpt ω) hp_pos.le))
        (one_div_nonneg.mpr hp_pos.le)
    have hmink := inj_rpow_integral_sum_le P (ProbabilityTheory.uniformInjSampleMeasure m N)
      (fun T ω ↦ (scale / (P.card : ℝ)) *
        ‖(coordSelector ω.1 * injCutMatrix M T *
          (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖)
      (fun _ _ _ ↦ mul_nonneg (div_nonneg hscale_nonneg hP_pos.le) (norm_nonneg _)) hp
    have hterm : ∑ T ∈ P,
        (∫ ω, ((scale / (P.card : ℝ)) *
          ‖(coordSelector ω.1 * injCutMatrix M T *
            (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖) ^ p
          ∂ProbabilityTheory.uniformInjSampleMeasure m N) ^ (1 / p) =
        scale * ((P.card : ℝ)⁻¹ * ∑ T ∈ P,
          (∫ ω, ‖(coordSelector ω.1 * injCutMatrix M T *
            (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
            ∂ProbabilityTheory.uniformInjSampleMeasure m N) ^ (1 / p)) := by
      rw [← mul_assoc, mul_comm scale, mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      have hc0 : 0 ≤ scale / (P.card : ℝ) := div_nonneg hscale_nonneg hP_pos.le
      simp_rw [Real.mul_rpow hc0 (norm_nonneg _)]
      rw [integral_const_mul, Real.mul_rpow (Real.rpow_nonneg hc0 p)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
        ← Real.rpow_mul hc0, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      ring
    calc (∫ ω, ‖(coordSelector ω.1 * M *
            (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
            ∂ProbabilityTheory.uniformInjSampleMeasure m N) ^ (1 / p)
        ≤ _ := hmono
      _ ≤ _ := hmink
      _ = scale * ((P.card : ℝ)⁻¹ * ∑ T ∈ P, _) := hterm
      _ ≤ 2 * ((P.card : ℝ)⁻¹ * ∑ T ∈ P, _) :=
          mul_le_mul_of_nonneg_right hscale_le_two
            (mul_nonneg (inv_nonneg.mpr hP_pos.le) (Finset.sum_nonneg fun _ _ ↦
              Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _))
  obtain ⟨T, hTP, hT_max⟩ := Finset.exists_max_image P
    (fun T ↦ (∫ ω, ‖(coordSelector ω.1 * injCutMatrix M T *
      (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
      ∂ProbabilityTheory.uniformInjSampleMeasure m N) ^ (1 / p)) hP_ne
  have hT_ge_avg : (P.card : ℝ)⁻¹ * ∑ T' ∈ P,
      (∫ ω, ‖(coordSelector ω.1 * injCutMatrix M T' *
        (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
        ∂ProbabilityTheory.uniformInjSampleMeasure m N) ^ (1 / p) ≤
      (∫ ω, ‖(coordSelector ω.1 * injCutMatrix M T *
        (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
        ∂ProbabilityTheory.uniformInjSampleMeasure m N) ^ (1 / p) := by
    rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hP_ne))]
    calc ∑ T' ∈ P, (∫ ω, ‖(coordSelector ω.1 * injCutMatrix M T' *
          (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
          ∂ProbabilityTheory.uniformInjSampleMeasure m N) ^ (1 / p)
        ≤ ∑ _T' ∈ P, (∫ ω, ‖(coordSelector ω.1 * injCutMatrix M T *
            (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
            ∂ProbabilityTheory.uniformInjSampleMeasure m N) ^ (1 / p) :=
          Finset.sum_le_sum hT_max
      _ = (P.card : ℝ) * (∫ ω, ‖(coordSelector ω.1 * injCutMatrix M T *
            (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
            ∂ProbabilityTheory.uniformInjSampleMeasure m N) ^ (1 / p) := by simp
  have hT_card : T.card = N / 2 := (Finset.mem_powersetCard.mp hTP).2.trans hk_eq.symm
  obtain ⟨f, g, hfg⟩ := cutMatrix_inj_subsampling_moment_le hN2 ⟨k, hkN⟩ hm2 hmN hM hT_card hp
  exact ⟨f, g, havg_bound.trans (mul_le_mul_of_nonneg_left (hT_ge_avg.trans hfg) zero_le_two)⟩

end HollowDecouplingWithoutReplacement

section Witnesses

/-- Non-vacuity witness on `N = 2, m = 2`: without-replacement decoupling holds on the hollow
symmetric matrix `Matrix.of ![![0, 1], ![1, 0]]` with `p = 1`. -/
theorem subsamplingWithoutReplacement_fin_two_witness :
    ∃ (f g : Fin 1 ↪ Fin 2),
      (∫ ω, ‖(coordSelector ω.1 * (Matrix.of ![![(0 : ℝ), 1], ![1, 0]]) *
          (coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ (1 : ℝ)
          ∂ProbabilityTheory.uniformInjSampleMeasure 2 2) ^ (1 / (1 : ℝ)) ≤
        2 * ((Finset.univ : Finset (Fin 1)).filter
          (fun idx : Fin 1 ↦ idx.1 + 1 ≤ 1 ∧ 2 - (idx.1 + 1) ≤ 1) |>.sup'
          ⟨⟨0, Nat.zero_lt_one⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
          fun idx : Fin 1 ↦
          let m₁ := idx.1 + 1
          let m₂ := 2 - m₁
          (∫ pω : {ω₁ : Fin m₁ → Fin 1 // Function.Injective ω₁} ×
              {ω₂ : Fin m₂ → Fin 1 // Function.Injective ω₂},
            ‖(coordSelector pω.1.1 *
              ((Matrix.of ![![(0 : ℝ), 1], ![1, 0]]).submatrix f g) *
              (coordSelector pω.2.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ (1 : ℝ)
            ∂((ProbabilityTheory.uniformInjSampleMeasure m₁ 1).prod
              (ProbabilityTheory.uniformInjSampleMeasure m₂ 1))) ^ (1 / (1 : ℝ))) :=
  exists_submatrix_hollow_subsampling_moment_le_inj le_rfl ⟨1, rfl⟩ le_rfl le_rfl
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    (fun i ↦ by fin_cases i <;> rfl) le_rfl

end Witnesses

end Matrix
