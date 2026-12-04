module

public import PaperLib.Analysis.Matrix.HermitianTracePowers
public import PaperLib.Probability.RandomMatrix.HollowMatrixDecoupling
public import PaperLib.Probability.RandomMatrix.RademacherMatrixMoments

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Spectral Moment Bounds for Uniform Subdictionary Sampling

Proves Tropp's subdictionary spectral-norm moment bounds (Theorem 8 of Tropp, *On the conditioning
of random subdictionaries*, Appl. Comput. Harmon. Anal. 25 (2008), 1–24): for a matrix
`A ∈ ℝ^{d × N}` and a uniform random coordinate selector `S(ω) ∈ ℝ^{m × N}` (`ω ~ ℙ_{m, N}`),
`(𝔼 ‖A S(ω)ᵀ‖₂^p)^{1/p} ≤ √(m / N) ‖A‖₂ + 3 √(max (2 log m) (p / 2)) ‖A‖_{1,2}`, together with
the transposed row-sampling bound `(𝔼 ‖S(ω) B‖₂^p)^{1/p}`.

## Main declarations

- `Matrix.column_subsampling_opNorm_moment_le`: column subsampling spectral-norm `L^p` bound.
- `Matrix.row_subsampling_opNorm_moment_le`: row subsampling spectral-norm `L^p` bound.
- `Matrix.subdictionarySampling_fin_one_witness`: non-vacuity witness on `1 × 1` identity.
-/

public section

open MeasureTheory ComplexOrder

namespace Matrix

section SmallSampleHelpers

/-- Euclidean operator norm of a real matrix `A ∈ ℝ^{d × m}` is at most `√m * ‖A‖_{1,2}`. -/
private lemma opNorm_le_sqrt_card_mul_inducedOneTwoNorm {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ Real.sqrt m * A.inducedOneTwoNorm := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Real.sqrt_nonneg _) (inducedOneTwoNorm_nonneg A)) fun x ↦ ?_
  have h1 := norm_toLp_mulVec_le_inducedOneTwoNorm_mul_l1 A x.ofLp
  have hcs : ∑ j : Fin m, |x.ofLp j| ≤ Real.sqrt m * ‖x‖ := by
    have hsq := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin m))
      (fun _ ↦ (1 : ℝ)) (fun j ↦ |x.ofLp j|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at hsq
    have hnorm : Real.sqrt (∑ j : Fin m, x.ofLp j ^ 2) = ‖x‖ := by
      rw [← Real.sqrt_sq (norm_nonneg x), EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rwa [hnorm] at hsq
  calc ‖A.toEuclideanLin x‖
      ≤ A.inducedOneTwoNorm * ∑ j : Fin m, |x.ofLp j| := h1
    _ ≤ A.inducedOneTwoNorm * (Real.sqrt m * ‖x‖) :=
        mul_le_mul_of_nonneg_left hcs (inducedOneTwoNorm_nonneg A)
    _ = Real.sqrt m * A.inducedOneTwoNorm * ‖x‖ := by ring

/-- Every subsampled column matrix `A * (coordSelector ω)ᵀ` has `‖·‖_{1,2} ≤ ‖A‖_{1,2}`. -/
private lemma inducedOneTwoNorm_mul_coordSelector_transpose_le {d N m : ℕ}
    (A : Matrix (Fin d) (Fin N) ℝ) (ω : Fin m → Fin N) :
    (A * (coordSelector ω)ᵀ).inducedOneTwoNorm ≤ A.inducedOneTwoNorm := by
  by_cases hm0 : m = 0
  · subst hm0
    have hzero : A * (coordSelector ω)ᵀ = 0 := Subsingleton.elim _ _
    rw [hzero, inducedOneTwoNorm_def]
    have hempty : (Set.range fun j : Fin 0 ↦
        ‖WithLp.toLp 2 fun i : Fin d ↦ (0 : Matrix (Fin d) (Fin 0) ℝ) i j‖) = ∅ := by
      ext x; simp
    rw [hempty, Real.sSup_empty]
    exact inducedOneTwoNorm_nonneg A
  · have : NeZero m := ⟨hm0⟩
    rw [inducedOneTwoNorm_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨j, rfl⟩
    have hcol : (WithLp.toLp 2 fun i : Fin d ↦ (A * (coordSelector ω)ᵀ) i j) =
        WithLp.toLp 2 fun i : Fin d ↦ A i (ω j) := by
      congr 1
      funext i
      exact mul_coordSelector_transpose_apply A ω i j
    dsimp only
    rw [hcol]
    exact inducedOneTwoNorm_col_le A (ω j)

/-- Deterministic constant check for `1 ≤ m ≤ 60`: `√m ≤ 3 √(max (2 log m) (p / 2))`. -/
private lemma sqrt_le_three_sqrt_max_two_log {m : ℕ} (hm1 : 1 ≤ m) (hm60 : m ≤ 60)
    {p : ℝ} (hp : 1 ≤ p) :
    Real.sqrt m ≤ 3 * Real.sqrt (max (2 * Real.log m) (p / 2)) := by
  by_cases hmEq1 : m = 1
  · subst hmEq1
    have hmax : (1 / 2 : ℝ) ≤ max (2 * Real.log (1 : ℕ)) (p / 2) :=
      le_max_of_le_right (by linarith)
    have hsq : Real.sqrt (1 / 2 : ℝ) ≤ Real.sqrt (max (2 * Real.log (1 : ℕ)) (p / 2)) :=
      Real.sqrt_le_sqrt hmax
    have h1 : (1 : ℝ) ≤ 3 * Real.sqrt (1 / 2 : ℝ) := by
      rw [← sq_le_sq₀ zero_le_one (by positivity), mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    simpa using h1.trans (mul_le_mul_of_nonneg_left hsq zero_le_three)
  · have hm2 : 2 ≤ m := by omega
    have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hpow_log : ∀ k : ℕ, 2 ^ k ≤ m → (k : ℝ) * Real.log 2 ≤ Real.log (m : ℝ) := fun k hk ↦ by
      have hk_real : ((2 : ℝ) ^ k) ≤ (m : ℝ) := by exact_mod_cast hk
      calc (k : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ k) := by rw [Real.log_pow]
        _ ≤ Real.log (m : ℝ) := Real.log_le_log (by positivity) hk_real
    have hm_le_log : (m : ℝ) ≤ 9 * (2 * Real.log (m : ℝ)) := by
      by_cases h4 : m < 4
      · have hm_le : (m : ℝ) ≤ 3 := by exact_mod_cast (by omega : m ≤ 3)
        have hl := hpow_log 1 (by omega)
        push_cast at hl
        linarith
      · by_cases h8 : m < 8
        · have hm_le : (m : ℝ) ≤ 7 := by exact_mod_cast (by omega : m ≤ 7)
          have hl := hpow_log 2 (by omega)
          push_cast at hl
          linarith
        · by_cases h16 : m < 16
          · have hm_le : (m : ℝ) ≤ 15 := by exact_mod_cast (by omega : m ≤ 15)
            have hl := hpow_log 3 (by omega)
            push_cast at hl
            linarith
          · by_cases h32 : m < 32
            · have hm_le : (m : ℝ) ≤ 31 := by exact_mod_cast (by omega : m ≤ 31)
              have hl := hpow_log 4 (by omega)
              push_cast at hl
              linarith
            · have hm_le : (m : ℝ) ≤ 60 := by exact_mod_cast hm60
              have hl := hpow_log 5 (by omega)
              push_cast at hl
              linarith
    have hmax : 2 * Real.log (m : ℝ) ≤ max (2 * Real.log (m : ℝ)) (p / 2) := le_max_left _ _
    calc Real.sqrt (m : ℝ)
        ≤ Real.sqrt (9 * (2 * Real.log (m : ℝ))) := Real.sqrt_le_sqrt hm_le_log
      _ = 3 * Real.sqrt (2 * Real.log (m : ℝ)) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9),
            show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq zero_le_three]
      _ ≤ 3 * Real.sqrt (max (2 * Real.log (m : ℝ)) (p / 2)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmax) zero_le_three

end SmallSampleHelpers

section SubdictionaryMomentBounds

/-- Weighted Jensen inequality for concave powers `x ↦ x ^ r` (`0 < r ≤ 1`):
`∑ i ∈ s, w i * x i ^ r ≤ (∑ i ∈ s, w i * x i) ^ r` when `w i ≥ 0`, `x i ≥ 0`, and `∑ w i = 1`. -/
private lemma weighted_rpow_sum_le {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hx : ∀ i ∈ s, 0 ≤ x i) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∑ i ∈ s, w i * x i ^ r ≤ (∑ i ∈ s, w i * x i) ^ r := by
  set S : ℝ := ∑ i ∈ s, w i * x i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (hx i hi)
  by_cases hS0 : S = 0
  · have hzero : ∀ i ∈ s, w i * x i ^ r = 0 := fun i hi ↦ by
      have hprod : w i * x i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ mul_nonneg (hw j hj) (hx j hj)).mp hS0 i hi
      rcases mul_eq_zero.mp hprod with hw0 | hx0
      · simp [hw0]
      · simp [hx0, Real.zero_rpow hr0.ne']
    rw [Finset.sum_eq_zero hzero, hS0, Real.zero_rpow hr0.ne']
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    by_cases hr_eq1 : r = 1
    · subst hr_eq1; simp [S]
    · have h1r_pos : 0 < 1 - r := sub_pos.mpr (lt_of_le_of_ne hr1 hr_eq1)
      have hpt : ∀ i ∈ s, w i * x i ^ r ≤
          S ^ r * (r * (w i * x i / S) + (1 - r) * w i) := fun i hi ↦ by
        have hgm := Real.geom_mean_le_arith_mean2_weighted hr0.le h1r_pos.le
          (div_nonneg (hx i hi) hS_nn) zero_le_one (add_sub_cancel r 1)
        rw [Real.one_rpow, mul_one, Real.div_rpow (hx i hi) hS_nn,
          div_le_iff₀ (Real.rpow_pos_of_pos hS_pos r)] at hgm
        calc w i * x i ^ r
            ≤ w i * ((r * (x i / S) + (1 - r) * 1) * S ^ r) :=
              mul_le_mul_of_nonneg_left hgm (hw i hi)
          _ = S ^ r * (r * (w i * x i / S) + (1 - r) * w i) := by ring
      calc ∑ i ∈ s, w i * x i ^ r
          ≤ ∑ i ∈ s, S ^ r * (r * (w i * x i / S) + (1 - r) * w i) := Finset.sum_le_sum hpt
        _ = S ^ r * (r * ((∑ i ∈ s, w i * x i) / S) + (1 - r) * ∑ i ∈ s, w i) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              ← Finset.sum_div]
        _ = S ^ r := by
            rw [hw_sum]
            change S ^ r * (r * (S / S) + (1 - r) * 1) = S ^ r
            rw [div_self hS_pos.ne']
            ring

/-- Rank-one outer product `a_j a_jᵀ` of column `j` of `A`. -/
private def colOuter {d N : ℕ} (A : Matrix (Fin d) (Fin N) ℝ) (j : Fin N) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun r c ↦ A r j * A c j

private lemma colOuter_isHermitian {d N : ℕ} (A : Matrix (Fin d) (Fin N) ℝ) (j : Fin N) :
    (colOuter A j).IsHermitian := by
  ext r c
  simp [colOuter, mul_comm]

private lemma colOuter_posSemidef {d N : ℕ} (A : Matrix (Fin d) (Fin N) ℝ) (j : Fin N) :
    (colOuter A j).PosSemidef := by
  refine ⟨colOuter_isHermitian A j, fun x ↦ ?_⟩
  have hsq : (∑ r : Fin d, x r * A r j) ^ 2 =
      x.sum fun r xr ↦ x.sum fun c xc ↦ star xr * colOuter A j r c * xc := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [star_trivial, colOuter]
    ring
  rw [← hsq]
  exact sq_nonneg _

private lemma colOuter_rank_le_one {d N : ℕ} (A : Matrix (Fin d) (Fin N) ℝ) (j : Fin N) :
    (colOuter A j).rank ≤ 1 := by
  have heq : colOuter A j = Matrix.vecMulVec (fun r ↦ A r j) (fun c ↦ A c j) := by
    ext r c; rfl
  rw [heq]
  exact Matrix.rank_vecMulVec_le _ _

private lemma colOuter_sq_le_inducedOneTwoNorm {d N : ℕ} (A : Matrix (Fin d) (Fin N) ℝ)
    (j : Fin N) :
    ((A.inducedOneTwoNorm ^ 2) • colOuter A j - colOuter A j ^ 2).PosSemidef := by
  have hsq : colOuter A j ^ 2 = (∑ k : Fin d, A k j ^ 2) • colOuter A j := by
    ext r c
    simp only [sq, Matrix.mul_apply, colOuter, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsq, ← sub_smul]
  have hcol_le : ∑ k : Fin d, A k j ^ 2 ≤ A.inducedOneTwoNorm ^ 2 := by
    have h1 := inducedOneTwoNorm_col_le A j
    have hsq1 : ‖WithLp.toLp 2 (fun i : Fin d ↦ A i j)‖ ^ 2 ≤ A.inducedOneTwoNorm ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [EuclideanSpace.norm_sq_eq] at hsq1
    simpa [Real.norm_eq_abs, sq_abs] using hsq1
  exact posSemidef_smul_nonneg (colOuter_posSemidef A j) (sub_nonneg.mpr hcol_le)

/-- Sample covariance matrix `Y(ω) = (A S(ω)ᵀ)(A S(ω)ᵀ)ᵀ = ∑ i, a_{ω_i} a_{ω_i}ᵀ`. -/
private def sampleCov {d N m : ℕ} (A : Matrix (Fin d) (Fin N) ℝ) (ω : Fin m → Fin N) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ i : Fin m, colOuter A (ω i)

private lemma sampleCov_eq_mul_transpose {d N m : ℕ} (A : Matrix (Fin d) (Fin N) ℝ)
    (ω : Fin m → Fin N) :
    sampleCov A ω = (A * (coordSelector ω)ᵀ) * (A * (coordSelector ω)ᵀ)ᵀ := by
  ext r c
  dsimp [sampleCov]
  rw [Matrix.sum_apply]
  simp [colOuter, Matrix.mul_apply, transpose_apply]

private lemma sampleCov_isHermitian {d N m : ℕ} (A : Matrix (Fin d) (Fin N) ℝ) (ω : Fin m → Fin N) :
    (sampleCov A ω).IsHermitian := by
  classical
  dsimp [sampleCov]
  refine Finset.induction_on Finset.univ (by simp) fun i s _ ih ↦ ?_
  rw [Finset.sum_insert ‹i ∉ s›]
  exact (colOuter_isHermitian A (ω i)).add ih

/-- Sum of `sampleCov A ω` over all `ω : Fin m → Fin N` equals `(N^(m-1) * m) • (A * Aᵀ)`. -/
private lemma sum_sampleCov_eq {d N m : ℕ} (A : Matrix (Fin d) (Fin N) ℝ) :
    ∑ ω : Fin m → Fin N, sampleCov A ω = ((N ^ (m - 1) * m : ℕ) : ℝ) • (A * Aᵀ) := by
  by_cases hm : m = 0
  · subst hm
    simp [sampleCov]
  · ext r c
    have hlhs : (∑ ω : Fin m → Fin N, sampleCov A ω) r c =
        ∑ i : Fin m, ∑ ω : Fin m → Fin N, A r (ω i) * A c (ω i) := by
      dsimp [sampleCov]
      rw [Matrix.sum_apply]
      simp_rw [Matrix.sum_apply]
      rw [Finset.sum_comm]
      rfl
    rw [hlhs]
    have hcoord : ∀ i : Fin m, ∑ ω : Fin m → Fin N, A r (ω i) * A c (ω i) =
        ((N ^ (m - 1) : ℕ) : ℝ) * ∑ j : Fin N, A r j * A c j := fun i ↦ by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω : Fin m → Fin N ↦ ω i)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      have hfib : ∀ j ∈ (Finset.univ : Finset (Fin N)),
          (∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Fin N ↦ ω i = j), A r (ω i) * A c (ω i)) =
            ((N ^ (m - 1) : ℕ) : ℝ) * (A r j * A c j) := fun j _ ↦ by
        have hconst : ∀ ω ∈ Finset.univ.filter (fun ω : Fin m → Fin N ↦ ω i = j),
            A r (ω i) * A c (ω i) = A r j * A c j := fun ω hω ↦ by
          rw [(Finset.mem_filter.mp hω).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard : (Finset.univ.filter (fun ω : Fin m → Fin N ↦ ω i = j)).card = N ^ (m - 1) := by
          have hbij : (Finset.univ.filter (fun ω : Fin m → Fin N ↦ ω i = j)).card =
              Fintype.card ({k : Fin m // k ≠ i} → Fin N) := by
            refine Finset.card_bij (fun ω _ k ↦ ω k.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
            · intro ω₁ hω₁ ω₂ hω₂ heq
              funext k
              by_cases hki : k = i
              · rw [hki, (Finset.mem_filter.mp hω₁).2, (Finset.mem_filter.mp hω₂).2]
              · exact congr_fun heq ⟨k, hki⟩
            · intro f _
              refine ⟨fun k ↦ if hki : k = i then j else f ⟨k, hki⟩, ?_, ?_⟩
              · simp
              · ext ⟨k, hki⟩
                simp [hki]
          rw [hbij, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
            Fintype.card_fin, Fintype.card_unique]
        exact_mod_cast hcard
      rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun i _ ↦ hcoord i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, transpose_apply, Nat.cast_mul]
    ring

/-- Expectation of `sampleCov A ω` is `(m / N) • (A * Aᵀ)`. -/
private lemma expectation_sampleCov_eq {d N m : ℕ} [NeZero N] (A : Matrix (Fin d) (Fin N) ℝ) :
    ((N : ℝ)⁻¹ ^ m) • ∑ ω : Fin m → Fin N, sampleCov A ω =
      (((m : ℝ) / (N : ℝ)) • (A * Aᵀ)) := by
  rw [sum_sampleCov_eq, smul_smul]
  congr 1
  by_cases hm : m = 0
  · subst hm; simp
  · have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hm_eq : m = (m - 1) + 1 := by omega
    have hpow : (N : ℝ)⁻¹ ^ m * ((N ^ (m - 1) * m : ℕ) : ℝ) = (m : ℝ) / (N : ℝ) := by
      conv_lhs => rw [hm_eq, pow_succ, inv_pow, Nat.cast_mul, Nat.cast_pow]
      have hsub : (m - 1 + 1 - 1 : ℕ) = m - 1 := Nat.add_sub_cancel _ 1
      rw [hsub, ← hm_eq]
      field_simp
    exact hpow

/-- Symmetrization of `∑ ω, Tr((sampleCov A ω - (m / N) • (A * Aᵀ)) ^ (2 * s))` via independent
copy `ω'` and Rademacher signs `ε : Fin m → Bool`. -/
private lemma symmetrize_sampleCov_trace {d N m : ℕ} [NeZero N]
    (A : Matrix (Fin d) (Fin N) ℝ) {s : ℕ} (hs : 1 ≤ s) :
    (N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N,
        ((sampleCov A ω - ((m : ℝ) / (N : ℝ)) • (A * Aᵀ)) ^ (2 * s)).trace ≤
      (N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N,
        (N : ℝ)⁻¹ ^ m * ∑ ω' : Fin m → Fin N,
          (2⁻¹ : ℝ) ^ m * ∑ ε : Fin m → Bool,
            ((rademacherSum (fun i ↦ colOuter A (ω i) - colOuter A (ω' i)) ε ^ (2 * s)).trace) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hNm_pos : (0 : ℝ) < (N : ℝ) ^ m := pow_pos hN_pos m
  have hsum_w : ∑ _ω' : Fin m → Fin N, ((N : ℝ)⁻¹ ^ m) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, inv_pow, mul_inv_cancel₀ hNm_pos.ne']
  have hconv := convexOn_isHermitian_trace_pow_two_mul (d := d) hs
  have hjensen : ∀ ω : Fin m → Fin N,
      ((sampleCov A ω - ((m : ℝ) / (N : ℝ)) • (A * Aᵀ)) ^ (2 * s)).trace ≤
        (N : ℝ)⁻¹ ^ m * ∑ ω' : Fin m → Fin N,
          ((sampleCov A ω - sampleCov A ω') ^ (2 * s)).trace := by
    intro ω
    have hmean : sampleCov A ω - ((m : ℝ) / (N : ℝ)) • (A * Aᵀ) =
        ∑ ω' : Fin m → Fin N, ((N : ℝ)⁻¹ ^ m) • (sampleCov A ω - sampleCov A ω') := by
      rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun]
      simp only [Fintype.card_fin]
      rw [smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_pow,
        expectation_sampleCov_eq, inv_pow, inv_mul_cancel₀ hNm_pos.ne', one_smul]
    rw [hmean]
    have hstep := hconv.map_sum_le (t := Finset.univ)
      (w := fun _ : Fin m → Fin N ↦ ((N : ℝ)⁻¹ ^ m))
      (p := fun ω' : Fin m → Fin N ↦ sampleCov A ω - sampleCov A ω')
      (fun _ _ ↦ by positivity) hsum_w
      (fun ω' _ ↦ (sampleCov_isHermitian A ω).sub (sampleCov_isHermitian A ω'))
    simpa [smul_eq_mul, Finset.mul_sum] using hstep
  have hrad_inv : ∀ ε : Fin m → Bool,
      ∑ ω : Fin m → Fin N, ∑ ω' : Fin m → Fin N,
        ((rademacherSum (fun i ↦ colOuter A (ω i) - colOuter A (ω' i)) ε ^ (2 * s)).trace) =
      ∑ ω : Fin m → Fin N, ∑ ω' : Fin m → Fin N,
        ((sampleCov A ω - sampleCov A ω') ^ (2 * s)).trace := by
    intro ε
    let swap : (Fin m → Fin N) × (Fin m → Fin N) → (Fin m → Fin N) × (Fin m → Fin N) :=
      fun p ↦ (fun i ↦ if ε i then p.1 i else p.2 i, fun i ↦ if ε i then p.2 i else p.1 i)
    have hswap_inv : ∀ p, swap (swap p) = p := fun p ↦ by
      ext i <;> dsimp [swap] <;> cases ε i <;> rfl
    have hbij : ∑ p : (Fin m → Fin N) × (Fin m → Fin N),
          ((sampleCov A (swap p).1 - sampleCov A (swap p).2) ^ (2 * s)).trace =
        ∑ p : (Fin m → Fin N) × (Fin m → Fin N),
          ((sampleCov A p.1 - sampleCov A p.2) ^ (2 * s)).trace :=
      Fintype.sum_bijective swap
        ⟨fun p₁ p₂ h ↦ by rw [← hswap_inv p₁, ← hswap_inv p₂, h],
         fun p ↦ ⟨swap p, hswap_inv p⟩⟩ _ _ fun _ ↦ rfl
    have hterm : ∀ p : (Fin m → Fin N) × (Fin m → Fin N),
        rademacherSum (fun i ↦ colOuter A (p.1 i) - colOuter A (p.2 i)) ε =
          sampleCov A (swap p).1 - sampleCov A (swap p).2 := fun p ↦ by
      rw [rademacherSum_def]
      dsimp [sampleCov, swap]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases ε i <;> simp
    simp_rw [← Fintype.sum_prod_type', hterm]
    exact hbij
  calc (N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N,
          ((sampleCov A ω - ((m : ℝ) / (N : ℝ)) • (A * Aᵀ)) ^ (2 * s)).trace
      ≤ (N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N,
          (N : ℝ)⁻¹ ^ m * ∑ ω' : Fin m → Fin N,
            ((sampleCov A ω - sampleCov A ω') ^ (2 * s)).trace := by
          gcongr with ω _
          exact hjensen ω
    _ = (N : ℝ)⁻¹ ^ m * ((N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N, ∑ ω' : Fin m → Fin N,
          ((sampleCov A ω - sampleCov A ω') ^ (2 * s)).trace) := by
          rw [← Finset.mul_sum]
    _ = (N : ℝ)⁻¹ ^ m * ((N : ℝ)⁻¹ ^ m * ((2⁻¹ : ℝ) ^ m * ∑ ε : Fin m → Bool,
          ∑ ω : Fin m → Fin N, ∑ ω' : Fin m → Fin N,
            ((rademacherSum
              (fun i ↦ colOuter A (ω i) - colOuter A (ω' i)) ε ^ (2 * s)).trace))) := by
          simp_rw [hrad_inv]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          congr 2
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
    _ = (N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N,
          (N : ℝ)⁻¹ ^ m * ∑ ω' : Fin m → Fin N,
            (2⁻¹ : ℝ) ^ m * ∑ ε : Fin m → Bool,
              ((rademacherSum
                (fun i ↦ colOuter A (ω i) - colOuter A (ω' i)) ε ^ (2 * s)).trace) := by
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          rw [Finset.sum_comm]

/-- Bound on `∑ i, (colOuter A (ω i) - colOuter A (ω' i)) ^ 2`: rank `≤ 2 * m` and operator norm
`≤ 2 * ‖A‖_{1,2}^2 * (‖sampleCov A ω‖₂ + ‖sampleCov A ω'‖₂)`. -/
private lemma diff_colOuter_sq_sum_props {d N m : ℕ} (A : Matrix (Fin d) (Fin N) ℝ)
    (ω ω' : Fin m → Fin N) :
    let B : Fin m → Matrix (Fin d) (Fin d) ℝ := fun i ↦ colOuter A (ω i) - colOuter A (ω' i)
    (∀ i, (B i).IsHermitian) ∧
    (∑ i : Fin m, B i ^ 2).rank ≤ 2 * m ∧
    ‖(∑ i : Fin m, B i ^ 2).toEuclideanLin.toContinuousLinearMap‖ ≤
      2 * A.inducedOneTwoNorm ^ 2 *
        (‖(sampleCov A ω).toEuclideanLin.toContinuousLinearMap‖ +
          ‖(sampleCov A ω').toEuclideanLin.toContinuousLinearMap‖) := by
  intro B
  refine ⟨fun i ↦ (colOuter_isHermitian A (ω i)).sub (colOuter_isHermitian A (ω' i)), ?_, ?_⟩
  · have hterm_rank : ∀ i : Fin m, (B i ^ 2).rank ≤ 2 := fun i ↦ by
      rw [sq]
      calc ((colOuter A (ω i) - colOuter A (ω' i)) * B i).rank
          ≤ (colOuter A (ω i) - colOuter A (ω' i)).rank := Matrix.rank_mul_le_left _ _
        _ = (colOuter A (ω i) + (-colOuter A (ω' i))).rank := by rw [sub_eq_add_neg]
        _ ≤ (colOuter A (ω i)).rank + (-colOuter A (ω' i)).rank := Matrix.rank_add_le _ _
        _ = (colOuter A (ω i)).rank + (colOuter A (ω' i)).rank := by
            congr 1; exact Matrix.rank_neg _
        _ ≤ 1 + 1 := add_le_add (colOuter_rank_le_one A (ω i)) (colOuter_rank_le_one A (ω' i))
        _ = 2 := rfl
    classical
    have hsum_rank : ∀ s : Finset (Fin m), (∑ i ∈ s, B i ^ 2).rank ≤ 2 * s.card := by
      intro s
      refine Finset.induction_on s (by simp) fun i s hi ih ↦ ?_
      rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
      calc (B i ^ 2 + ∑ j ∈ s, B j ^ 2).rank
          ≤ (B i ^ 2).rank + (∑ j ∈ s, B j ^ 2).rank := Matrix.rank_add_le _ _
        _ ≤ 2 + 2 * s.card := add_le_add (hterm_rank i) ih
        _ = 2 * (s.card + 1) := by ring
    simpa using hsum_rank Finset.univ
  · have hQ_psd : (∑ i : Fin m, B i ^ 2).PosSemidef := by
      refine posSemidef_sum Finset.univ fun i _ ↦ ?_
      have hB_i : (B i).IsHermitian :=
        (colOuter_isHermitian A (ω i)).sub (colOuter_isHermitian A (ω' i))
      have hsq : B i ^ 2 = (B i)ᴴ * B i := by rw [sq, hB_i.eq]
      rw [hsq]
      exact posSemidef_conjTranspose_mul_self (B i)
    set M_dom : Matrix (Fin d) (Fin d) ℝ :=
      (2 * A.inducedOneTwoNorm ^ 2) • (sampleCov A ω + sampleCov A ω')
    have hdiff_psd : (M_dom - ∑ i : Fin m, B i ^ 2).PosSemidef := by
      have heq : M_dom - ∑ i : Fin m, B i ^ 2 =
          ∑ i : Fin m, ((2 * A.inducedOneTwoNorm ^ 2) • (colOuter A (ω i) + colOuter A (ω' i)) -
            B i ^ 2) := by
        dsimp [M_dom, sampleCov]
        rw [← Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_sub_distrib]
      rw [heq]
      refine posSemidef_sum Finset.univ fun i _ ↦ ?_
      set U : Matrix (Fin d) (Fin d) ℝ := colOuter A (ω i)
      set V : Matrix (Fin d) (Fin d) ℝ := colOuter A (ω' i)
      have hU_herm : U.IsHermitian := colOuter_isHermitian A (ω i)
      have hV_herm : V.IsHermitian := colOuter_isHermitian A (ω' i)
      have hUV_sq : ((2 : ℝ) • (U ^ 2 + V ^ 2) - (U - V) ^ 2).PosSemidef := by
        have hid : (2 : ℝ) • (U ^ 2 + V ^ 2) - (U - V) ^ 2 = (U + V) ^ 2 := by
          rw [two_smul, sq, sq, sq, sq]
          noncomm_ring
        rw [hid]
        have hsum_h : (U + V).IsHermitian := hU_herm.add hV_herm
        have hsq : (U + V) ^ 2 = (U + V)ᴴ * (U + V) := by rw [sq, hsum_h.eq]
        rw [hsq]
        exact posSemidef_conjTranspose_mul_self (U + V)
      have hU_dom : ((A.inducedOneTwoNorm ^ 2) • U - U ^ 2).PosSemidef :=
        colOuter_sq_le_inducedOneTwoNorm A (ω i)
      have hV_dom : ((A.inducedOneTwoNorm ^ 2) • V - V ^ 2).PosSemidef :=
        colOuter_sq_le_inducedOneTwoNorm A (ω' i)
      have hsplit : (2 * A.inducedOneTwoNorm ^ 2) • (U + V) - B i ^ 2 =
          (2 : ℝ) • (((A.inducedOneTwoNorm ^ 2) • U - U ^ 2) +
            ((A.inducedOneTwoNorm ^ 2) • V - V ^ 2)) +
          ((2 : ℝ) • (U ^ 2 + V ^ 2) - (U - V) ^ 2) := by
        ext r c
        change ((2 * A.inducedOneTwoNorm ^ 2) • (U + V) - (U - V) ^ 2) r c = _
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hsplit]
      exact (posSemidef_smul_nonneg (hU_dom.add hV_dom) zero_le_two).add hUV_sq
    have hop_le := PosSemidef.opNorm_le_of_sub_posSemidef hQ_psd hdiff_psd
    have hM_norm : ‖M_dom.toEuclideanLin.toContinuousLinearMap‖ ≤
        2 * A.inducedOneTwoNorm ^ 2 *
          (‖(sampleCov A ω).toEuclideanLin.toContinuousLinearMap‖ +
            ‖(sampleCov A ω').toEuclideanLin.toContinuousLinearMap‖) := by
      dsimp [M_dom]
      have hlin :
          ((2 * A.inducedOneTwoNorm ^ 2) •
            (sampleCov A ω + sampleCov A ω')).toEuclideanLin.toContinuousLinearMap =
          (2 * A.inducedOneTwoNorm ^ 2) •
            ((sampleCov A ω).toEuclideanLin.toContinuousLinearMap +
              (sampleCov A ω').toEuclideanLin.toContinuousLinearMap) := by
        ext x
        simp [Matrix.toLpLin_apply]
      rw [hlin, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    exact hop_le.trans hM_norm

/-- Numerical constant check for `m ≥ 61`:
`(2√2 * m)^{1/(2s)} * √(8s / e) ≤ 3 * √(max (2 log m) (p / 2))` where
`s = ⌈max (log m) (p / 4)⌉_+`. -/
private lemma large_sample_constant_le {m : ℕ} (hm61 : 61 ≤ m) (p : ℝ) :
    let M : ℝ := max (Real.log m) (p / 4)
    let s : ℕ := Nat.ceil M
    ((2 * Real.sqrt 2 * (m : ℝ)) ^ ((1 : ℝ) / (2 * (s : ℝ)))) *
        Real.sqrt (8 * (s : ℝ) / Real.exp 1) ≤
      3 * Real.sqrt (max (2 * Real.log m) (p / 2)) := by
  intro M s
  have hm_ge61 : (61 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm61
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlog2 : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_m_gt4 : 4 < Real.log (m : ℝ) := by
    have hpow : (2 : ℝ) ^ 29 ≤ (m : ℝ) ^ 5 := by
      have : (2 : ℝ) ^ 29 ≤ (61 : ℝ) ^ 5 := by norm_num
      exact this.trans (pow_le_pow_left₀ (by norm_num) hm_ge61 5)
    have hlog_pow := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ 29) hpow
    rw [Real.log_pow, Real.log_pow] at hlog_pow
    push_cast at hlog_pow
    linarith
  have hM_gt4 : 4 < M := lt_of_lt_of_le hlog_m_gt4 (le_max_left _ _)
  have hs_ge_M : M ≤ (s : ℝ) := Nat.le_ceil M
  have hs_lt_M1 : (s : ℝ) < M + 1 := Nat.ceil_lt_add_one (by linarith)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  have hs_ge5 : 5 ≤ s := Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by exact_mod_cast hM_gt4))
  have hc_le : (2 * Real.sqrt 2) ^ ((1 : ℝ) / (2 * (s : ℝ))) ≤ (9 / 8 : ℝ) := by
    have hc_ge1 : (1 : ℝ) ≤ 2 * Real.sqrt 2 := by
      have : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
      linarith
    have hexp_le : (1 : ℝ) / (2 * (s : ℝ)) ≤ (1 / 10 : ℝ) := by
      have hs5 : (5 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge5
      rw [one_div, inv_le_comm₀ (by positivity) (by norm_num)]
      linarith
    have hrpow_mono : (2 * Real.sqrt 2) ^ ((1 : ℝ) / (2 * (s : ℝ))) ≤
        (2 * Real.sqrt 2) ^ ((1 / 10 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hc_ge1 hexp_le
    have h10 : (2 * Real.sqrt 2) ^ ((1 / 10 : ℝ)) ≤ (9 / 8 : ℝ) := by
      refine le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) (by norm_num) ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
      have h2s2_le3 : 2 * Real.sqrt 2 ≤ (3 : ℝ) := by
        refine le_of_sq_le_sq ?_ (by positivity)
        have : (2 * Real.sqrt 2) ^ 2 = 8 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        linarith
      exact h2s2_le3.trans (by norm_num)
    exact hrpow_mono.trans h10
  have hm_rpow : (m : ℝ) ^ ((1 : ℝ) / (2 * (s : ℝ))) ≤ Real.exp (1 / 2 : ℝ) := by
    rw [Real.rpow_def_of_pos hm_pos]
    refine Real.exp_le_exp.mpr ?_
    have hlogm_le : Real.log (m : ℝ) ≤ (s : ℝ) := (le_max_left _ _).trans hs_ge_M
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have h2m_rpow : (2 * Real.sqrt 2 * (m : ℝ)) ^ ((1 : ℝ) / (2 * (s : ℝ))) ≤
      (9 / 8 : ℝ) * Real.exp (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (by positivity) hm_pos.le]
    exact mul_le_mul hc_le hm_rpow (by positivity) (by positivity)
  have hsqrt_e : Real.sqrt (Real.exp 1) = Real.exp (1 / 2 : ℝ) := by
    have he2 : Real.exp 1 = Real.exp (1 / 2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he2, Real.sqrt_sq (Real.exp_pos _).le]
  have hsqrt_8s : Real.sqrt (8 * (s : ℝ) / Real.exp 1) ≤
      (2 * Real.sqrt (5 / 4) / Real.exp (1 / 2 : ℝ)) *
        Real.sqrt (max (2 * Real.log (m : ℝ)) (p / 2)) := by
    have hmax_eq : max (2 * Real.log (m : ℝ)) (p / 2) = 2 * M := by
      dsimp [M]
      rw [mul_max_of_nonneg _ _ zero_le_two]
      congr 1
      ring
    have h2s_le : 2 * (s : ℝ) ≤ (5 / 4 : ℝ) * (2 * M) := by linarith
    have hsqrt_2s : Real.sqrt (2 * (s : ℝ)) ≤
        Real.sqrt (5 / 4) * Real.sqrt (max (2 * Real.log (m : ℝ)) (p / 2)) := by
      rw [hmax_eq]
      calc Real.sqrt (2 * (s : ℝ))
          ≤ Real.sqrt ((5 / 4 : ℝ) * (2 * M)) := Real.sqrt_le_sqrt h2s_le
        _ = Real.sqrt (5 / 4) * Real.sqrt (2 * M) := Real.sqrt_mul (by norm_num) _
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [Real.sqrt_div (by positivity), hsqrt_e,
      show (8 * (s : ℝ)) = 4 * (2 * (s : ℝ)) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]
    calc (2 * Real.sqrt (2 * (s : ℝ))) / Real.exp (1 / 2 : ℝ)
        ≤ (2 * (Real.sqrt (5 / 4) * Real.sqrt (max (2 * Real.log (m : ℝ)) (p / 2)))) /
            Real.exp (1 / 2 : ℝ) := by gcongr
      _ = (2 * Real.sqrt (5 / 4) / Real.exp (1 / 2 : ℝ)) *
            Real.sqrt (max (2 * Real.log (m : ℝ)) (p / 2)) := by ring
  have hnum_le : (9 / 8 : ℝ) * (2 * Real.sqrt (5 / 4)) ≤ 3 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  calc ((2 * Real.sqrt 2 * (m : ℝ)) ^ ((1 : ℝ) / (2 * (s : ℝ)))) *
        Real.sqrt (8 * (s : ℝ) / Real.exp 1)
      ≤ ((9 / 8 : ℝ) * Real.exp (1 / 2 : ℝ)) *
          ((2 * Real.sqrt (5 / 4) / Real.exp (1 / 2 : ℝ)) *
            Real.sqrt (max (2 * Real.log (m : ℝ)) (p / 2))) :=
        mul_le_mul h2m_rpow hsqrt_8s (Real.sqrt_nonneg _) (by positivity)
    _ = ((9 / 8 : ℝ) * (2 * Real.sqrt (5 / 4))) *
          Real.sqrt (max (2 * Real.log (m : ℝ)) (p / 2)) := by
        have he_ne : Real.exp (1 / 2 : ℝ) ≠ 0 := (Real.exp_pos _).ne'
        field_simp [he_ne]
    _ ≤ 3 * Real.sqrt (max (2 * Real.log (m : ℝ)) (p / 2)) :=
        mul_le_mul_of_nonneg_right hnum_le (Real.sqrt_nonneg _)

/-- Quadratic inequality solver: if `0 ≤ a`, `0 ≤ b`, and `x^2 ≤ a^2 + b * x`, then `x ≤ a + b`. -/
private lemma sq_le_sq_add_mul_imp_le {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : x ^ 2 ≤ a ^ 2 + b * x) : x ≤ a + b := by
  have hsq : (x - b / 2) ^ 2 ≤ (a + b / 2) ^ 2 := by nlinarith
  have habs := abs_le_of_sq_le_sq' hsq (by linarith)
  linarith [habs.2]

/-- Large-sample (`61 ≤ m`) branch of `column_subsampling_opNorm_moment_le`. -/
private lemma column_subsampling_opNorm_moment_le_large {d N m : ℕ} [NeZero N]
    (A : Matrix (Fin d) (Fin N) ℝ) (hm61 : 61 ≤ m) {p : ℝ} (hp : 1 ≤ p) :
    (∫ ω, ‖(A * (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
      ∂ProbabilityTheory.uniformCoordSampleMeasure m N) ^ (1 / p) ≤
      Real.sqrt ((m : ℝ) / (N : ℝ)) *
        ‖A.toEuclideanLin.toContinuousLinearMap‖ +
      3 * Real.sqrt (max (2 * Real.log m) (p / 2)) * A.inducedOneTwoNorm := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hNm_pos : (0 : ℝ) < (N : ℝ) ^ m := pow_pos hN_pos m
  have hsum_w : ∑ _ω : Fin m → Fin N, ((N : ℝ)⁻¹ ^ m) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, inv_pow, mul_inv_cancel₀ hNm_pos.ne']
  set M : ℝ := max (Real.log m) (p / 4)
  set s : ℕ := Nat.ceil M
  have hm_ge61 : (61 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm61
  have hlog2 : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_m_gt4 : 4 < Real.log (m : ℝ) := by
    have hpow : (2 : ℝ) ^ 29 ≤ (m : ℝ) ^ 5 := by
      have : (2 : ℝ) ^ 29 ≤ (61 : ℝ) ^ 5 := by norm_num
      exact this.trans (pow_le_pow_left₀ (by norm_num) hm_ge61 5)
    have hlog_pow := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ 29) hpow
    rw [Real.log_pow, Real.log_pow] at hlog_pow
    push_cast at hlog_pow
    linarith
  have hM_gt4 : 4 < M := lt_of_lt_of_le hlog_m_gt4 (le_max_left _ _)
  have hs_ge5 : 5 ≤ s := Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by exact_mod_cast hM_gt4))
  have hs_pos : 1 ≤ s := by omega
  have h4s_ge_p : p ≤ (4 * s : ℝ) := by
    have hp4 : p / 4 ≤ M := le_max_right _ _
    have hsM : M ≤ (s : ℝ) := Nat.le_ceil M
    linarith
  let normY : (Fin m → Fin N) → ℝ := fun ω ↦
    ‖(sampleCov A ω).toEuclideanLin.toContinuousLinearMap‖
  set Es : ℝ :=
    ((N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N, normY ω ^ (2 * s)) ^ ((1 : ℝ) / (4 * (s : ℝ)))
  have hEs_nn : 0 ≤ Es := Real.rpow_nonneg (by positivity) _
  have hEs_sq : Es ^ 2 =
      ((N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N, normY ω ^ (2 * s)) ^ ((1 : ℝ) / (2 * (s : ℝ))) := by
    dsimp [Es]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    field_simp
    norm_num
  -- Step 1: reduce L^p norm moment to E_s via ‖A S(ω)ᵀ‖^2 ≤ normY(ω) and Jensen
  have hstep1 : (∫ ω, ‖(A * (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
      ∂ProbabilityTheory.uniformCoordSampleMeasure m N) ^ (1 / p) ≤ Es := by
    rw [ProbabilityTheory.integral_uniformCoordSampleMeasure, ← inv_pow]
    have hpt_le : ∀ ω : Fin m → Fin N,
        ‖(A * (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p ≤
          normY ω ^ (p / 2) := fun ω ↦ by
      have hsq := opNorm_sq_le_opNorm_mul_transpose (A * (coordSelector ω)ᵀ)
      rw [← sampleCov_eq_mul_transpose] at hsq
      calc ‖(A * (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
          = (‖(A * (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ 2) ^ (p / 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
              congr 1; push_cast; ring
        _ ≤ normY ω ^ (p / 2) := Real.rpow_le_rpow (sq_nonneg _) hsq (by positivity)
    have hr_pos : 0 < p / (4 * (s : ℝ)) := by positivity
    have hr_le1 : p / (4 * (s : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr h4s_ge_p
    have hmap := weighted_rpow_sum_le Finset.univ
      (fun _ : Fin m → Fin N ↦ ((N : ℝ)⁻¹ ^ m))
      (fun ω : Fin m → Fin N ↦ normY ω ^ (2 * s))
      (fun _ _ ↦ by positivity) hsum_w (fun _ _ ↦ by positivity) hr_pos hr_le1
    have hrew : ∀ ω : Fin m → Fin N,
        (normY ω ^ (2 * s)) ^ (p / (4 * (s : ℝ))) = normY ω ^ (p / 2) := fun ω ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), Nat.cast_mul, Nat.cast_ofNat]
      congr 1
      field_simp
      norm_num
    have havg_le : ((N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N,
          ‖(A * (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p) ≤
        ((N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N, normY ω ^ (2 * s)) ^ (p / (4 * (s : ℝ))) := by
      calc ((N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N,
            ‖(A * (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p)
          ≤ ((N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N, normY ω ^ (p / 2)) := by
            gcongr with ω _
            exact hpt_le ω
        _ ≤ ((N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N, normY ω ^ (2 * s)) ^ (p / (4 * (s : ℝ))) := by
            simpa [Finset.mul_sum, hrew] using hmap
    calc ((N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N,
          ‖(A * (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p) ^ (1 / p)
        ≤ (((N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N, normY ω ^ (2 * s)) ^
            (p / (4 * (s : ℝ)))) ^ (1 / p) :=
          Real.rpow_le_rpow (by positivity) havg_le (by positivity)
      _ = Es := by
          dsimp [Es]
          rw [← Real.rpow_mul (by positivity)]
          congr 1
          field_simp
  -- Step 2: L^{2s} Minkowski splitting Y(ω) = (m/N) A Aᵀ + (Y(ω) - (m/N) A Aᵀ)
  let meanY : Matrix (Fin d) (Fin d) ℝ := ((m : ℝ) / (N : ℝ)) • (A * Aᵀ)
  let devNorm : (Fin m → Fin N) → ℝ := fun ω ↦
    ‖(sampleCov A ω - meanY).toEuclideanLin.toContinuousLinearMap‖
  have hmean_le : ‖meanY.toEuclideanLin.toContinuousLinearMap‖ ≤
      ((m : ℝ) / (N : ℝ)) * ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
    dsimp [meanY]
    have hlin : (((m : ℝ) / (N : ℝ)) • (A * Aᵀ)).toEuclideanLin.toContinuousLinearMap =
        ((m : ℝ) / (N : ℝ)) • (A * Aᵀ).toEuclideanLin.toContinuousLinearMap := by
      ext x; simp [Matrix.toLpLin_apply]
    rw [hlin, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (opNorm_mul_transpose_le_opNorm_sq A) (by positivity)
  have hmink : Es ^ 2 ≤ ‖meanY.toEuclideanLin.toContinuousLinearMap‖ +
      ((N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N, devNorm ω ^ (2 * s)) ^ ((1 : ℝ) / (2 * (s : ℝ))) := by
    rw [hEs_sq]
    have h2s_ge1 : (1 : ℝ) ≤ (2 * s : ℝ) := by
      have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
      linarith
    have hlp := Real.Lp_add_le (s := (Finset.univ : Finset (Fin m → Fin N)))
      (f := fun _ : Fin m → Fin N ↦ ‖meanY.toEuclideanLin.toContinuousLinearMap‖)
      (g := devNorm) h2s_ge1
    have hpt_tri : ∀ ω : Fin m → Fin N, normY ω ≤
        ‖meanY.toEuclideanLin.toContinuousLinearMap‖ + devNorm ω := fun ω ↦ by
      dsimp [normY, devNorm]
      have heq : (sampleCov A ω).toEuclideanLin.toContinuousLinearMap =
          meanY.toEuclideanLin.toContinuousLinearMap +
            (sampleCov A ω - meanY).toEuclideanLin.toContinuousLinearMap := by
        ext x; simp [Matrix.toLpLin_apply]
      rw [heq]
      exact norm_add_le _ _
    have hsum_mono : (∑ ω : Fin m → Fin N, normY ω ^ (2 * s)) ^ ((1 : ℝ) / (2 * (s : ℝ))) ≤
        (∑ ω : Fin m → Fin N,
          (‖meanY.toEuclideanLin.toContinuousLinearMap‖ + devNorm ω) ^ (2 * s)) ^
            ((1 : ℝ) / (2 * (s : ℝ))) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      gcongr with ω _
      exact hpt_tri ω
    have hlp_nat : (∑ ω : Fin m → Fin N,
          (‖meanY.toEuclideanLin.toContinuousLinearMap‖ + devNorm ω) ^ (2 * s)) ^
            ((1 : ℝ) / (2 * (s : ℝ))) ≤
        (∑ _ω : Fin m → Fin N,
          ‖meanY.toEuclideanLin.toContinuousLinearMap‖ ^ (2 * s)) ^ ((1 : ℝ) / (2 * (s : ℝ))) +
        (∑ ω : Fin m → Fin N, devNorm ω ^ (2 * s)) ^ ((1 : ℝ) / (2 * (s : ℝ))) := by
      have habs1 : ∀ ω : Fin m → Fin N,
          |‖meanY.toEuclideanLin.toContinuousLinearMap‖ + devNorm ω| =
            ‖meanY.toEuclideanLin.toContinuousLinearMap‖ + devNorm ω := fun ω ↦
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
      have habs2 : ∀ ω : Fin m → Fin N, |devNorm ω| = devNorm ω := fun ω ↦
        abs_of_nonneg (norm_nonneg _)
      have habs3 : |‖meanY.toEuclideanLin.toContinuousLinearMap‖| =
          ‖meanY.toEuclideanLin.toContinuousLinearMap‖ := abs_of_nonneg (norm_nonneg _)
      have hpow_eq : ∀ y : ℝ, y ^ ((2 : ℝ) * (s : ℝ)) = y ^ (2 * s) := fun y ↦ by
        rw [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
      simp only [habs1, habs2, habs3, one_div, hpow_eq] at hlp
      simp only [one_div]
      exact hlp
    have hfactor : ∀ (f : (Fin m → Fin N) → ℝ), (∀ ω, 0 ≤ f ω) →
        ((N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N, f ω) ^ ((1 : ℝ) / (2 * (s : ℝ))) =
        ((N : ℝ)⁻¹ ^ m) ^ ((1 : ℝ) / (2 * (s : ℝ))) *
          (∑ ω : Fin m → Fin N, f ω) ^ ((1 : ℝ) / (2 * (s : ℝ))) := fun f hf ↦
      Real.mul_rpow (by positivity) (Finset.sum_nonneg fun ω _ ↦ hf ω)
    rw [hfactor _ (fun _ ↦ by positivity), hfactor _ (fun _ ↦ by positivity)]
    have hconst_term : ((N : ℝ)⁻¹ ^ m) ^ ((1 : ℝ) / (2 * (s : ℝ))) *
        (∑ _ω : Fin m → Fin N,
          ‖meanY.toEuclideanLin.toContinuousLinearMap‖ ^ (2 * s)) ^ ((1 : ℝ) / (2 * (s : ℝ))) =
        ‖meanY.toEuclideanLin.toContinuousLinearMap‖ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]
      rw [Real.mul_rpow (by positivity) (by positivity), ← mul_assoc,
        ← Real.mul_rpow (by positivity) (by positivity), inv_pow,
        inv_mul_cancel₀ hNm_pos.ne', Real.one_rpow, one_mul, ← Real.rpow_natCast,
        ← Real.rpow_mul (norm_nonneg _), Nat.cast_mul, Nat.cast_ofNat,
        mul_one_div_cancel (by positivity : (2 * (s : ℝ)) ≠ 0), Real.rpow_one]
    calc ((N : ℝ)⁻¹ ^ m) ^ ((1 : ℝ) / (2 * (s : ℝ))) *
          (∑ ω : Fin m → Fin N, normY ω ^ (2 * s)) ^ ((1 : ℝ) / (2 * (s : ℝ)))
        ≤ ((N : ℝ)⁻¹ ^ m) ^ ((1 : ℝ) / (2 * (s : ℝ))) *
            ((∑ _ω : Fin m → Fin N,
              ‖meanY.toEuclideanLin.toContinuousLinearMap‖ ^ (2 * s)) ^ ((1 : ℝ) / (2 * (s : ℝ))) +
            (∑ ω : Fin m → Fin N, devNorm ω ^ (2 * s)) ^ ((1 : ℝ) / (2 * (s : ℝ)))) :=
          mul_le_mul_of_nonneg_left (hsum_mono.trans hlp_nat) (by positivity)
      _ = ‖meanY.toEuclideanLin.toContinuousLinearMap‖ +
            ((N : ℝ)⁻¹ ^ m) ^ ((1 : ℝ) / (2 * (s : ℝ))) *
              (∑ ω : Fin m → Fin N, devNorm ω ^ (2 * s)) ^ ((1 : ℝ) / (2 * (s : ℝ))) := by
          rw [mul_add, hconst_term]
  -- Step 3: bound deviation moment via symmetrization + Rudelson Rademacher trace bound + Stirling
  set β : ℝ := ((2 * Real.sqrt 2 * (m : ℝ)) ^ ((1 : ℝ) / (2 * (s : ℝ)))) *
    Real.sqrt (8 * (s : ℝ) / Real.exp 1) * A.inducedOneTwoNorm
  have hβ_nn : 0 ≤ β := by
    dsimp [β]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.sqrt_nonneg _))
      (inducedOneTwoNorm_nonneg A)
  have hdev_bound :
      ((N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N, devNorm ω ^ (2 * s)) ^ ((1 : ℝ) / (2 * (s : ℝ))) ≤
        β * Es := by
    have htr_le : (N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N, devNorm ω ^ (2 * s) ≤
        (N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N,
          ((sampleCov A ω - meanY) ^ (2 * s)).trace := by
      gcongr with ω _
      exact opNorm_pow_two_mul_le_trace_of_isHermitian
        ((sampleCov_isHermitian A ω).sub ((isHermitian_mul_conjTranspose_self A).smul
          (star_trivial ((m : ℝ) / (N : ℝ))))) hs_pos
    have hsymm := symmetrize_sampleCov_trace (m := m) A hs_pos
    have hrud : ∀ ω ω' : Fin m → Fin N,
        (2⁻¹ : ℝ) ^ m * ∑ ε : Fin m → Bool,
          ((rademacherSum (fun i ↦ colOuter A (ω i) - colOuter A (ω' i)) ε ^ (2 * s)).trace) ≤
        ((2 * m : ℕ) : ℝ) * Real.sqrt 2 * ((2 * (s : ℝ) / Real.exp 1) *
          (2 * A.inducedOneTwoNorm ^ 2 * (normY ω + normY ω'))) ^ s := fun ω ω' ↦ by
      obtain ⟨hB_herm, hB_rank, hB_norm⟩ := diff_colOuter_sq_sum_props A ω ω'
      have h1 := rademacher_trace_pow_two_mul_le hB_herm hB_rank hs_pos
      have hdf := doubleFactorial_odd_le_sqrt_two_mul_pow hs_pos
      have hpow_le :
          ‖(∑ i : Fin m,
            (colOuter A (ω i) - colOuter A (ω' i)) ^ 2).toEuclideanLin.toContinuousLinearMap‖ ^ s ≤
            (2 * A.inducedOneTwoNorm ^ 2 * (normY ω + normY ω')) ^ s :=
        pow_le_pow_left₀ (norm_nonneg _) hB_norm s
      calc (2⁻¹ : ℝ) ^ m * ∑ ε : Fin m → Bool,
            ((rademacherSum (fun i ↦ colOuter A (ω i) - colOuter A (ω' i)) ε ^ (2 * s)).trace)
          ≤ ((2 * m : ℕ) : ℝ) * ((Nat.doubleFactorial (2 * s - 1) : ℝ) *
              ‖(∑ i : Fin m,
                (colOuter A (ω i) - colOuter A (ω' i)) ^ 2).toEuclideanLin.toContinuousLinearMap‖ ^
                s) := h1
        _ ≤ ((2 * m : ℕ) : ℝ) * ((Real.sqrt 2 * (2 * (s : ℝ) / Real.exp 1) ^ s) *
              (2 * A.inducedOneTwoNorm ^ 2 * (normY ω + normY ω')) ^ s) := by gcongr
        _ = ((2 * m : ℕ) : ℝ) * Real.sqrt 2 *
              ((2 * (s : ℝ) / Real.exp 1) ^ s *
                (2 * A.inducedOneTwoNorm ^ 2 * (normY ω + normY ω')) ^ s) := by ring
        _ = ((2 * m : ℕ) : ℝ) * Real.sqrt 2 * ((2 * (s : ℝ) / Real.exp 1) *
              (2 * A.inducedOneTwoNorm ^ 2 * (normY ω + normY ω'))) ^ s := by rw [← mul_pow]
    have hpair_avg : (N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N,
        (N : ℝ)⁻¹ ^ m * ∑ ω' : Fin m → Fin N, (normY ω + normY ω') ^ s ≤
        (2 * Es ^ 2) ^ s := by
      have hsum_w2 :
          ∑ _p : (Fin m → Fin N) × (Fin m → Fin N), ((N : ℝ)⁻¹ ^ m * (N : ℝ)⁻¹ ^ m) = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
        calc ((N : ℝ) ^ m * (N : ℝ) ^ m) * ((N : ℝ)⁻¹ ^ m * (N : ℝ)⁻¹ ^ m)
            = ((N : ℝ) ^ m * (N : ℝ)⁻¹ ^ m) * ((N : ℝ) ^ m * (N : ℝ)⁻¹ ^ m) := by ring
          _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hN_pos.ne', one_pow, mul_one]
      have hcs := weighted_rpow_sum_le Finset.univ
        (fun _ : (Fin m → Fin N) × (Fin m → Fin N) ↦ (N : ℝ)⁻¹ ^ m * (N : ℝ)⁻¹ ^ m)
        (fun p : (Fin m → Fin N) × (Fin m → Fin N) ↦ (normY p.1 + normY p.2) ^ (2 * s))
        (fun _ _ ↦ by positivity) hsum_w2 (fun _ _ ↦ by positivity)
        (by norm_num : (0 : ℝ) < (1 : ℝ) / 2) (by norm_num : (1 : ℝ) / 2 ≤ 1)
      have hrew_p : ∀ p : (Fin m → Fin N) × (Fin m → Fin N),
          ((normY p.1 + normY p.2) ^ (2 * s)) ^ ((1 : ℝ) / 2) =
            (normY p.1 + normY p.2) ^ s := fun p ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_mul, Nat.cast_ofNat,
          show (2 : ℝ) * (s : ℝ) * ((1 : ℝ) / 2) = (s : ℝ) by ring, Real.rpow_natCast]
      have h2s_ge1 : (1 : ℝ) ≤ (2 * s : ℝ) := by
        have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
        linarith
      have hlp2 := Real.Lp_add_le (s := (Finset.univ : Finset ((Fin m → Fin N) × (Fin m → Fin N))))
        (f := fun p : (Fin m → Fin N) × (Fin m → Fin N) ↦ normY p.1)
        (g := fun p : (Fin m → Fin N) × (Fin m → Fin N) ↦ normY p.2) h2s_ge1
      have hlp2_nat : (∑ p : (Fin m → Fin N) × (Fin m → Fin N),
            (normY p.1 + normY p.2) ^ (2 * s)) ^ ((1 : ℝ) / (2 * (s : ℝ))) ≤
          (∑ p : (Fin m → Fin N) × (Fin m → Fin N),
            normY p.1 ^ (2 * s)) ^ ((1 : ℝ) / (2 * (s : ℝ))) +
          (∑ p : (Fin m → Fin N) × (Fin m → Fin N),
            normY p.2 ^ (2 * s)) ^ ((1 : ℝ) / (2 * (s : ℝ))) := by
        have habs_normY : ∀ ω : Fin m → Fin N, |normY ω| = normY ω := fun ω ↦
          abs_of_nonneg (norm_nonneg _)
        have habs_sum : ∀ p : (Fin m → Fin N) × (Fin m → Fin N),
            |normY p.1 + normY p.2| = normY p.1 + normY p.2 := fun p ↦
          abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
        have hpow_eq : ∀ y : ℝ, y ^ ((2 : ℝ) * (s : ℝ)) = y ^ (2 * s) := fun y ↦ by
          rw [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
        simp only [habs_sum, habs_normY, one_div, hpow_eq] at hlp2
        simp only [one_div]
        exact hlp2
      have hmarg1 : (∑ p : (Fin m → Fin N) × (Fin m → Fin N), normY p.1 ^ (2 * s)) =
          ((N : ℝ) ^ m) * ∑ ω : Fin m → Fin N, normY ω ^ (2 * s) := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum]
      have hmarg2 : (∑ p : (Fin m → Fin N) × (Fin m → Fin N), normY p.2 ^ (2 * s)) =
          ((N : ℝ) ^ m) * ∑ ω : Fin m → Fin N, normY ω ^ (2 * s) := by
        rw [Fintype.sum_prod_type_right]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum]
      have hprod_sum : (N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N,
          (N : ℝ)⁻¹ ^ m * ∑ ω' : Fin m → Fin N, (normY ω + normY ω') ^ s =
          ∑ p : (Fin m → Fin N) × (Fin m → Fin N),
            ((N : ℝ)⁻¹ ^ m * (N : ℝ)⁻¹ ^ m) * (normY p.1 + normY p.2) ^ s := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω' _ ↦ by ring
      have h2s_bound : (∑ p : (Fin m → Fin N) × (Fin m → Fin N),
          ((N : ℝ)⁻¹ ^ m * (N : ℝ)⁻¹ ^ m) * (normY p.1 + normY p.2) ^ (2 * s)) ^
            ((1 : ℝ) / (2 * (s : ℝ))) ≤ 2 * Es ^ 2 := by
        rw [← Finset.mul_sum, Real.mul_rpow (by positivity) (by positivity)]
        refine (mul_le_mul_of_nonneg_left hlp2_nat (by positivity)).trans ?_
        rw [hmarg1, hmarg2, ← two_mul,
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity), hEs_sq]
        have hcancel : (((N : ℝ)⁻¹ ^ m) ^ ((1 : ℝ) / (2 * (s : ℝ))) *
            ((N : ℝ)⁻¹ ^ m) ^ ((1 : ℝ) / (2 * (s : ℝ)))) *
            ((N : ℝ) ^ m) ^ ((1 : ℝ) / (2 * (s : ℝ))) =
            ((N : ℝ)⁻¹ ^ m) ^ ((1 : ℝ) / (2 * (s : ℝ))) := by
          rw [← Real.mul_rpow (by positivity) (by positivity),
            ← Real.mul_rpow (by positivity) (by positivity)]
          congr 1
          calc ((N : ℝ)⁻¹ ^ m * (N : ℝ)⁻¹ ^ m) * (N : ℝ) ^ m
              = (N : ℝ)⁻¹ ^ m * ((N : ℝ)⁻¹ ^ m * (N : ℝ) ^ m) := by ring
            _ = (N : ℝ)⁻¹ ^ m := by
                rw [← mul_pow, inv_mul_cancel₀ hN_pos.ne', one_pow, mul_one]
        refine le_of_eq ?_
        calc (((N : ℝ)⁻¹ ^ m) ^ ((1 : ℝ) / (2 * (s : ℝ))) *
              ((N : ℝ)⁻¹ ^ m) ^ ((1 : ℝ) / (2 * (s : ℝ)))) *
              (2 * (((N : ℝ) ^ m) ^ ((1 : ℝ) / (2 * (s : ℝ))) *
                (∑ ω : Fin m → Fin N, normY ω ^ (2 * s)) ^ ((1 : ℝ) / (2 * (s : ℝ)))))
            = 2 * ((((N : ℝ)⁻¹ ^ m) ^ ((1 : ℝ) / (2 * (s : ℝ))) *
                ((N : ℝ)⁻¹ ^ m) ^ ((1 : ℝ) / (2 * (s : ℝ)))) *
                ((N : ℝ) ^ m) ^ ((1 : ℝ) / (2 * (s : ℝ)))) *
              (∑ ω : Fin m → Fin N, normY ω ^ (2 * s)) ^ ((1 : ℝ) / (2 * (s : ℝ))) := by ring
          _ = 2 * (((N : ℝ)⁻¹ ^ m) ^ ((1 : ℝ) / (2 * (s : ℝ))) *
                (∑ ω : Fin m → Fin N, normY ω ^ (2 * s)) ^ ((1 : ℝ) / (2 * (s : ℝ)))) := by
              rw [hcancel]; ring
          _ = 2 * ((N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N, normY ω ^ (2 * s)) ^
                ((1 : ℝ) / (2 * (s : ℝ))) := by
              rw [← Real.mul_rpow (by positivity) (by positivity)]
      rw [hprod_sum]
      have hcs' : ∑ p : (Fin m → Fin N) × (Fin m → Fin N),
          ((N : ℝ)⁻¹ ^ m * (N : ℝ)⁻¹ ^ m) * (normY p.1 + normY p.2) ^ s ≤
          (∑ p : (Fin m → Fin N) × (Fin m → Fin N),
            ((N : ℝ)⁻¹ ^ m * (N : ℝ)⁻¹ ^ m) * (normY p.1 + normY p.2) ^ (2 * s)) ^
              ((1 : ℝ) / 2) := by
        simp only [hrew_p] at hcs
        exact hcs
      calc ∑ p : (Fin m → Fin N) × (Fin m → Fin N),
            ((N : ℝ)⁻¹ ^ m * (N : ℝ)⁻¹ ^ m) * (normY p.1 + normY p.2) ^ s
          ≤ (∑ p : (Fin m → Fin N) × (Fin m → Fin N),
              ((N : ℝ)⁻¹ ^ m * (N : ℝ)⁻¹ ^ m) * (normY p.1 + normY p.2) ^ (2 * s)) ^
                ((1 : ℝ) / 2) := hcs'
        _ = ((∑ p : (Fin m → Fin N) × (Fin m → Fin N),
              ((N : ℝ)⁻¹ ^ m * (N : ℝ)⁻¹ ^ m) * (normY p.1 + normY p.2) ^ (2 * s)) ^
                ((1 : ℝ) / (2 * (s : ℝ)))) ^ s := by
            conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            congr 1
            field_simp
        _ ≤ (2 * Es ^ 2) ^ s := pow_le_pow_left₀ (by positivity) h2s_bound s
    have hcomb_mom : (N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N, devNorm ω ^ (2 * s) ≤
        (β * Es) ^ (2 * s) := by
      have h1 := htr_le.trans hsymm
      have h2 : (N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N,
          (N : ℝ)⁻¹ ^ m * ∑ ω' : Fin m → Fin N,
            (2⁻¹ : ℝ) ^ m * ∑ ε : Fin m → Bool,
              ((rademacherSum (fun i ↦ colOuter A (ω i) - colOuter A (ω' i)) ε ^ (2 * s)).trace) ≤
          (N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N,
            (N : ℝ)⁻¹ ^ m * ∑ ω' : Fin m → Fin N,
              ((2 * m : ℕ) : ℝ) * Real.sqrt 2 * ((2 * (s : ℝ) / Real.exp 1) *
                (2 * A.inducedOneTwoNorm ^ 2 * (normY ω + normY ω'))) ^ s :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ ↦
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω' _ ↦ hrud ω ω') (by positivity))
          (by positivity)
      have h3 : (N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N,
          (N : ℝ)⁻¹ ^ m * ∑ ω' : Fin m → Fin N,
            ((2 * m : ℕ) : ℝ) * Real.sqrt 2 * ((2 * (s : ℝ) / Real.exp 1) *
              (2 * A.inducedOneTwoNorm ^ 2 * (normY ω + normY ω'))) ^ s =
          ((2 * Real.sqrt 2 * (m : ℝ)) *
            ((2 * (s : ℝ) / Real.exp 1) * (2 * A.inducedOneTwoNorm ^ 2)) ^ s) *
            ((N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N,
              (N : ℝ)⁻¹ ^ m * ∑ ω' : Fin m → Fin N, (normY ω + normY ω') ^ s) := by
        simp_rw [mul_pow, ← mul_assoc, ← Finset.mul_sum]
        push_cast
        ring
      have h4 : ((2 * Real.sqrt 2 * (m : ℝ)) *
          ((2 * (s : ℝ) / Real.exp 1) * (2 * A.inducedOneTwoNorm ^ 2)) ^ s) *
          (2 * Es ^ 2) ^ s = (β * Es) ^ (2 * s) := by
        dsimp [β]
        have hsqrt_pow : Real.sqrt (8 * (s : ℝ) / Real.exp 1) ^ (2 * s) =
            (8 * (s : ℝ) / Real.exp 1) ^ s := by
          rw [pow_mul, Real.sq_sqrt (by positivity)]
        have h2m_pow :
            ((2 * Real.sqrt 2 * (m : ℝ)) ^ ((1 : ℝ) / (2 * (s : ℝ)))) ^ (2 * s) =
              2 * Real.sqrt 2 * (m : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_mul, Nat.cast_ofNat,
            one_div_mul_cancel (by positivity : (2 * (s : ℝ)) ≠ 0), Real.rpow_one]
        have hβEs : (((2 * Real.sqrt 2 * (m : ℝ)) ^ ((1 : ℝ) / (2 * (s : ℝ))) *
            Real.sqrt (8 * (s : ℝ) / Real.exp 1) * A.inducedOneTwoNorm) * Es) ^ (2 * s) =
            (((2 * Real.sqrt 2 * (m : ℝ)) ^ ((1 : ℝ) / (2 * (s : ℝ)))) ^ (2 * s)) *
              (Real.sqrt (8 * (s : ℝ) / Real.exp 1) ^ (2 * s)) *
              (A.inducedOneTwoNorm ^ (2 * s)) * (Es ^ (2 * s)) := by
          simp only [mul_pow]
        rw [hβEs, h2m_pow, hsqrt_pow]
        calc (2 * Real.sqrt 2 * (m : ℝ)) *
              ((2 * (s : ℝ) / Real.exp 1) * (2 * A.inducedOneTwoNorm ^ 2)) ^ s *
              (2 * Es ^ 2) ^ s
            = (2 * Real.sqrt 2 * (m : ℝ)) *
                ((2 * (s : ℝ) / Real.exp 1) ^ s * (2 ^ s * (A.inducedOneTwoNorm ^ 2) ^ s)) *
                (2 ^ s * (Es ^ 2) ^ s) := by simp only [mul_pow]
          _ = (2 * Real.sqrt 2 * (m : ℝ)) *
                ((2 * (s : ℝ) / Real.exp 1 * 2 * 2) ^ s) *
                ((A.inducedOneTwoNorm ^ 2) ^ s * (Es ^ 2) ^ s) := by
                simp_rw [mul_pow]
                ring
          _ = (2 * Real.sqrt 2 * (m : ℝ)) * (8 * (s : ℝ) / Real.exp 1) ^ s *
                A.inducedOneTwoNorm ^ (2 * s) * Es ^ (2 * s) := by
                rw [← pow_mul, ← pow_mul]
                have hdiv8 : 2 * (s : ℝ) / Real.exp 1 * 2 * 2 = 8 * (s : ℝ) / Real.exp 1 := by ring
                rw [hdiv8]
                ring
      have hcoeff_nn :
          0 ≤ (2 * Real.sqrt 2 * (m : ℝ)) *
            ((2 * (s : ℝ) / Real.exp 1) * (2 * A.inducedOneTwoNorm ^ 2)) ^ s := by
        positivity
      calc (N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N, devNorm ω ^ (2 * s)
          ≤ (N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N,
              (N : ℝ)⁻¹ ^ m * ∑ ω' : Fin m → Fin N,
                ((2 * m : ℕ) : ℝ) * Real.sqrt 2 * ((2 * (s : ℝ) / Real.exp 1) *
                  (2 * A.inducedOneTwoNorm ^ 2 * (normY ω + normY ω'))) ^ s := h1.trans h2
        _ = ((2 * Real.sqrt 2 * (m : ℝ)) *
              ((2 * (s : ℝ) / Real.exp 1) * (2 * A.inducedOneTwoNorm ^ 2)) ^ s) *
              ((N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N,
                (N : ℝ)⁻¹ ^ m * ∑ ω' : Fin m → Fin N, (normY ω + normY ω') ^ s) := h3
        _ ≤ ((2 * Real.sqrt 2 * (m : ℝ)) *
              ((2 * (s : ℝ) / Real.exp 1) * (2 * A.inducedOneTwoNorm ^ 2)) ^ s) *
              (2 * Es ^ 2) ^ s := mul_le_mul_of_nonneg_left hpair_avg hcoeff_nn
        _ = (β * Es) ^ (2 * s) := h4
    calc ((N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N, devNorm ω ^ (2 * s)) ^ ((1 : ℝ) / (2 * (s : ℝ)))
        ≤ ((β * Es) ^ (2 * s)) ^ ((1 : ℝ) / (2 * (s : ℝ))) :=
          Real.rpow_le_rpow (by positivity) hcomb_mom (by positivity)
      _ = β * Es := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hβ_nn hEs_nn),
            Nat.cast_mul, Nat.cast_ofNat,
            mul_one_div_cancel (by positivity : (2 * (s : ℝ)) ≠ 0), Real.rpow_one]
  -- Step 4: quadratic inequality Es^2 ≤ α^2 + β * Es ⟹ Es ≤ α + β
  set α : ℝ := Real.sqrt ((m : ℝ) / (N : ℝ)) * ‖A.toEuclideanLin.toContinuousLinearMap‖
  have hα_nn : 0 ≤ α := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hquad : Es ^ 2 ≤ α ^ 2 + β * Es := by
    have hα_sq : α ^ 2 = ((m : ℝ) / (N : ℝ)) * ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
      dsimp [α]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc Es ^ 2
        ≤ ‖meanY.toEuclideanLin.toContinuousLinearMap‖ +
            ((N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N, devNorm ω ^ (2 * s)) ^
              ((1 : ℝ) / (2 * (s : ℝ))) := hmink
      _ ≤ ((m : ℝ) / (N : ℝ)) * ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2 + β * Es :=
            add_le_add hmean_le hdev_bound
      _ = α ^ 2 + β * Es := by rw [hα_sq]
  have hβ_le : β ≤ 3 * Real.sqrt (max (2 * Real.log m) (p / 2)) * A.inducedOneTwoNorm :=
    mul_le_mul_of_nonneg_right (large_sample_constant_le hm61 p) (inducedOneTwoNorm_nonneg A)
  have hEs_le : Es ≤ α + β := sq_le_sq_add_mul_imp_le hα_nn hβ_nn hquad
  have hfinal : Es ≤ Real.sqrt ((m : ℝ) / (N : ℝ)) * ‖A.toEuclideanLin.toContinuousLinearMap‖ +
      3 * Real.sqrt (max (2 * Real.log m) (p / 2)) * A.inducedOneTwoNorm := by
    have h1 := hEs_le.trans (add_le_add_right hβ_le α)
    dsimp [α] at h1
    exact h1
  exact hstep1.trans hfinal

/-- Tropp's column subsampling spectral moment bound (Theorem 8 of Tropp 2008):
for `A ∈ ℝ^{d × N}` (`N ≥ 1`), `m ≥ 1`, and `p ≥ 1`,
`(𝔼 ‖A S(ω)ᵀ‖₂^p)^{1/p} ≤ √(m / N) ‖A‖₂ + 3 √(max (2 log m) (p / 2)) ‖A‖_{1,2}`. -/
theorem column_subsampling_opNorm_moment_le {d N m : ℕ} [NeZero N] [NeZero m]
    (A : Matrix (Fin d) (Fin N) ℝ) {p : ℝ} (hp : 1 ≤ p) :
    (∫ ω, ‖(A * (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
      ∂ProbabilityTheory.uniformCoordSampleMeasure m N) ^ (1 / p) ≤
      Real.sqrt ((m : ℝ) / (N : ℝ)) *
        ‖A.toEuclideanLin.toContinuousLinearMap‖ +
      3 * Real.sqrt (max (2 * Real.log m) (p / 2)) * A.inducedOneTwoNorm := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hNm_pos : (0 : ℝ) < (N : ℝ) ^ m := pow_pos hN_pos m
  by_cases hm60 : m ≤ 60
  · set C : ℝ := 3 * Real.sqrt (max (2 * Real.log m) (p / 2)) * A.inducedOneTwoNorm
    have hC_nn : 0 ≤ C :=
      mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (inducedOneTwoNorm_nonneg A)
    have hpt : ∀ ω : Fin m → Fin N,
        ‖(A * (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p ≤ C ^ p := fun ω ↦ by
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp_pos.le
      calc ‖(A * (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖
          ≤ Real.sqrt m * (A * (coordSelector ω)ᵀ).inducedOneTwoNorm :=
            opNorm_le_sqrt_card_mul_inducedOneTwoNorm _
        _ ≤ Real.sqrt m * A.inducedOneTwoNorm :=
            mul_le_mul_of_nonneg_left (inducedOneTwoNorm_mul_coordSelector_transpose_le A ω)
              (Real.sqrt_nonneg _)
        _ ≤ C :=
            mul_le_mul_of_nonneg_right (sqrt_le_three_sqrt_max_two_log hm_pos hm60 hp)
              (inducedOneTwoNorm_nonneg A)
    rw [ProbabilityTheory.integral_uniformCoordSampleMeasure, ← inv_pow]
    have hsum_le : (N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N,
        ‖(A * (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p ≤ C ^ p := by
      calc (N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N,
            ‖(A * (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
          ≤ (N : ℝ)⁻¹ ^ m * ∑ _ω : Fin m → Fin N, C ^ p :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ ↦ hpt ω) (by positivity)
        _ = C ^ p := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hN_pos.ne',
              one_pow, one_mul]
    have hroot : ((N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N,
          ‖(A * (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p) ^ (1 / p) ≤ C := by
      calc ((N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N,
            ‖(A * (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p) ^ (1 / p)
          ≤ (C ^ p) ^ (1 / p) := Real.rpow_le_rpow (by positivity) hsum_le (by positivity)
        _ = C := by
            rw [← Real.rpow_mul hC_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    change ((N : ℝ)⁻¹ ^ m * ∑ ω : Fin m → Fin N,
          ‖(A * (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p) ^ (1 / p) ≤
        Real.sqrt ((m : ℝ) / (N : ℝ)) * ‖A.toEuclideanLin.toContinuousLinearMap‖ + C
    linarith [mul_nonneg (Real.sqrt_nonneg ((m : ℝ) / (N : ℝ)))
      (norm_nonneg A.toEuclideanLin.toContinuousLinearMap)]
  · push Not at hm60
    exact column_subsampling_opNorm_moment_le_large A (by omega) hp

/-- Transposed row subsampling spectral moment bound (Theorem 8 of Tropp 2008). -/
theorem row_subsampling_opNorm_moment_le {N d m : ℕ} [NeZero N] [NeZero m]
    (B : Matrix (Fin N) (Fin d) ℝ) {p : ℝ} (hp : 1 ≤ p) :
    (∫ ω, ‖(coordSelector ω * B).toEuclideanLin.toContinuousLinearMap‖ ^ p
      ∂ProbabilityTheory.uniformCoordSampleMeasure m N) ^ (1 / p) ≤
      Real.sqrt ((m : ℝ) / (N : ℝ)) *
        ‖B.toEuclideanLin.toContinuousLinearMap‖ +
      3 * Real.sqrt (max (2 * Real.log m) (p / 2)) * Bᵀ.inducedOneTwoNorm := by
  have hsub_norm : ∀ ω : Fin m → Fin N,
      ‖(coordSelector ω * B).toEuclideanLin.toContinuousLinearMap‖ =
        ‖(Bᵀ * (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ := fun ω ↦ by
    have heq : (coordSelector ω * B)ᵀ = Bᵀ * (coordSelector ω)ᵀ := transpose_mul _ _
    rw [← heq, opNorm_transpose_eq]
  have hint_eq :
      (∫ ω, ‖(coordSelector ω * B).toEuclideanLin.toContinuousLinearMap‖ ^ p
        ∂ProbabilityTheory.uniformCoordSampleMeasure m N) =
      (∫ ω, ‖(Bᵀ * (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
        ∂ProbabilityTheory.uniformCoordSampleMeasure m N) :=
    MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [hsub_norm ω])
  rw [hint_eq, ← opNorm_transpose_eq B]
  exact column_subsampling_opNorm_moment_le Bᵀ hp

/-- Non-vacuity witness for `column_subsampling_opNorm_moment_le` on `I₁ ∈ ℝ^{1 × 1}` with
`m = 1` and `p = 2`. -/
theorem subdictionarySampling_fin_one_witness :
    (∫ ω, ‖((1 : Matrix (Fin 1) (Fin 1) ℝ) *
        (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ (2 : ℝ)
      ∂ProbabilityTheory.uniformCoordSampleMeasure 1 1) ^ ((1 : ℝ) / 2) ≤
      Real.sqrt ((1 : ℝ) / (1 : ℝ)) *
        ‖(1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin.toContinuousLinearMap‖ +
      3 * Real.sqrt (max (2 * Real.log (1 : ℕ)) ((2 : ℝ) / 2)) *
        (1 : Matrix (Fin 1) (Fin 1) ℝ).inducedOneTwoNorm := by
  simpa using column_subsampling_opNorm_moment_le (m := 1) (1 : Matrix (Fin 1) (Fin 1) ℝ) one_le_two

end SubdictionaryMomentBounds

end Matrix
