module

public import PaperLib.Probability.MatrixSampling.OrderStatistics
public import PaperLib.Probability.MatrixSampling.RademacherMatrix

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spectral-Norm Submatrix Decay under Bernoulli Coordinate Sampling

For a real matrix `A : Matrix m n ℝ` under `Matrix.Norms.L2Operator`, passing to a random column
submatrix `A * diagonal ξ` (or row submatrix `diagonal ξ * A`) with independent `Bernoulli(q / |n|)`
indicators combines global operator-norm decay `√(q / |n|) ‖A‖_2` with local column-length order
statistics `√(log q) ‖A‖_{(k), col}` at `k = ⌊|n| / q⌋₊`.

This module develops:
1. **Column Euclidean Norms, Nonincreasing Rearrangement, and Top-`k` Column-Norm Averages**:
   `Matrix.colEuclideanNorm`, `Matrix.sortedColNorms`, and `Matrix.topColAvgNorm`, together with
   antitonicity, nonnegativity, permutation realization, and spectral-norm domination.
2. **Symmetric Positive-Semidefinite Square-Root Symmetrization**:
   Using a top unit eigenvector of `M x = ∑ t, x_t v_t v_tᵀ` to bound Rayleigh quotients of an
   independent copy `M y` and combining coordinate-swap Rademacher symmetrization with rank-one
   matrix Khintchine and log-weighted Bernoulli order statistics yields the self-bounding inequality
   `E ≤ a √E + b`, proving `Matrix.expected_mul_diag_l2OpNorm_le`,
   `Matrix.expected_diag_mul_l2OpNorm_le`, `Matrix.expected_colSubmatrix_l2OpNorm_le`, and
   `Matrix.expected_rowSubmatrix_l2OpNorm_le` with explicit constant `32768`.

## Main declarations

* `Matrix.colEuclideanNorm`, `Matrix.sortedColNorms`, `Matrix.topColAvgNorm`
* `Matrix.l2OpNorm_colSubmatrix_eq_mul_diagonal`, `Matrix.l2OpNorm_rowSubmatrix_eq_diagonal_mul`
* `Matrix.expected_mul_diag_l2OpNorm_le`, `Matrix.expected_diag_mul_l2OpNorm_le`
* `Matrix.expected_colSubmatrix_l2OpNorm_le`, `Matrix.expected_rowSubmatrix_l2OpNorm_le`
* `Matrix.exists_submatrix_spectral_decay_witness`
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Matrix Matrix.Norms.L2Operator MatrixOrder

namespace Matrix

/-! ### 1. Column Euclidean Norms, Sorted Column Norms, and Top-`k` Averages -/

section ColNormOrderStats

variable {m n : Type*} [Fintype m]

/-- The Euclidean (`ℓ₂`) norm of column `j` of a real matrix `A : Matrix m n ℝ`. -/
noncomputable def colEuclideanNorm (A : Matrix m n ℝ) (j : n) : ℝ :=
  ‖WithLp.toLp 2 (fun i : m ↦ A i j)‖

/-- Unfolding identity for `Matrix.colEuclideanNorm`. -/
theorem colEuclideanNorm_def (A : Matrix m n ℝ) (j : n) :
    A.colEuclideanNorm j = ‖WithLp.toLp 2 (fun i : m ↦ A i j)‖ := by rfl

/-- Column Euclidean norms are nonnegative. -/
theorem colEuclideanNorm_nonneg (A : Matrix m n ℝ) (j : n) : 0 ≤ A.colEuclideanNorm j :=
  norm_nonneg _

/-- Squared Euclidean norm of column `j` equals the sum of squared entries in column `j`. -/
theorem colEuclideanNorm_sq (A : Matrix m n ℝ) (j : n) :
    A.colEuclideanNorm j ^ 2 = ∑ i : m, A i j ^ 2 := by
  rw [colEuclideanNorm_def]
  simpa [Real.norm_eq_abs, sq_abs] using
    PiLp.norm_sq_eq_of_L2 (fun _ : m ↦ ℝ) (WithLp.toLp 2 fun i : m ↦ A i j)

/-- Every column's Euclidean norm is bounded above by the Euclidean operator norm `‖A‖_2`. -/
theorem colEuclideanNorm_le_l2OpNorm [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (j : n) : A.colEuclideanNorm j ≤ ‖A‖ := by
  have h := A.l2_opNorm_mulVec (EuclideanSpace.basisFun n ℝ j)
  rw [(EuclideanSpace.basisFun n ℝ).norm_eq_one j, mul_one, EuclideanSpace.basisFun_apply] at h
  have hcol : A *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp = fun i : m ↦ A i j := by
    have hs : (EuclideanSpace.single j (1 : ℝ)).ofLp = Pi.single j 1 := rfl
    rw [hs, mulVec_single_one]
    rfl
  rw [colEuclideanNorm_def, ← hcol]
  exact h

/-- Nonincreasing rearrangement of the Euclidean column lengths of `A : Matrix m n ℝ`, indexed by
`Fin (Fintype.card n)`. -/
noncomputable def sortedColNorms [Fintype n] (A : Matrix m n ℝ) : Fin (Fintype.card n) → ℝ :=
  let e := Fintype.equivFin n
  (fun t ↦ A.colEuclideanNorm (e.symm t)) ∘
    Tuple.sortDesc (fun t ↦ A.colEuclideanNorm (e.symm t))

/-- Unfolding identity for `Matrix.sortedColNorms`. -/
theorem sortedColNorms_def [Fintype n] (A : Matrix m n ℝ) :
    A.sortedColNorms =
      (fun t ↦ A.colEuclideanNorm ((Fintype.equivFin n).symm t)) ∘
        Tuple.sortDesc (fun t ↦ A.colEuclideanNorm ((Fintype.equivFin n).symm t)) := by rfl

/-- `A.sortedColNorms` is nonincreasing (`Antitone`). -/
theorem sortedColNorms_antitone [Fintype n] (A : Matrix m n ℝ) : Antitone A.sortedColNorms := by
  rw [sortedColNorms_def]
  exact Tuple.antitone_sortDesc _

/-- Entries of `A.sortedColNorms` are nonnegative. -/
theorem sortedColNorms_nonneg [Fintype n] (A : Matrix m n ℝ) (t : Fin (Fintype.card n)) :
    0 ≤ A.sortedColNorms t := by
  rw [sortedColNorms_def]
  exact A.colEuclideanNorm_nonneg _

/-- Existence of a bijection `σ : Fin (Fintype.card n) ≃ n` realizing `A.sortedColNorms` as the
Euclidean column norms of `A` in nonincreasing order. -/
theorem exists_equiv_sortedColNorms [Fintype n] (A : Matrix m n ℝ) :
    ∃ σ : Fin (Fintype.card n) ≃ n, ∀ t, A.sortedColNorms t = A.colEuclideanNorm (σ t) := by
  let e := Fintype.equivFin n
  refine ⟨(Tuple.sortDesc (fun t ↦ A.colEuclideanNorm (e.symm t))).trans e.symm, fun t ↦ ?_⟩
  rw [sortedColNorms_def]
  rfl

/-- Average of the `k` largest Euclidean column lengths of `A : Matrix m n ℝ` (equal to `0` at
`k = 0`). -/
noncomputable def topColAvgNorm [Fintype n] (A : Matrix m n ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else (1 / (k : ℝ)) *
    ∑ t ∈ Finset.univ.filter (fun t : Fin (Fintype.card n) ↦ (t : ℕ) < k), A.sortedColNorms t

/-- Unfolding identity for `Matrix.topColAvgNorm`. -/
theorem topColAvgNorm_def [Fintype n] (A : Matrix m n ℝ) (k : ℕ) :
    A.topColAvgNorm k = if k = 0 then 0 else (1 / (k : ℝ)) *
      ∑ t ∈ Finset.univ.filter (fun t : Fin (Fintype.card n) ↦ (t : ℕ) < k),
        A.sortedColNorms t := by rfl

/-- At `k = 0`, `A.topColAvgNorm 0 = 0`. -/
@[simp]
theorem topColAvgNorm_zero [Fintype n] (A : Matrix m n ℝ) : A.topColAvgNorm 0 = 0 := by
  rw [topColAvgNorm_def]; simp

/-- `A.topColAvgNorm k` is always nonnegative. -/
theorem topColAvgNorm_nonneg [Fintype n] (A : Matrix m n ℝ) (k : ℕ) : 0 ≤ A.topColAvgNorm k := by
  rw [topColAvgNorm_def]
  split_ifs with hk
  · exact le_rfl
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ A.sortedColNorms_nonneg t)

/-- For `k ≥ 1`, the sum of the `k` largest column lengths equals `k * A.topColAvgNorm k`. -/
theorem sum_sortedColNorms_lt_eq_mul_topColAvgNorm [Fintype n] (A : Matrix m n ℝ) {k : ℕ}
    (hk : 1 ≤ k) :
    (∑ t ∈ Finset.univ.filter (fun t : Fin (Fintype.card n) ↦ (t : ℕ) < k), A.sortedColNorms t) =
      (k : ℝ) * A.topColAvgNorm k := by
  have hk0 : k ≠ 0 := by omega
  have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  rw [topColAvgNorm_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk0,
    ← mul_assoc, mul_one_div_cancel hkr, one_mul]

end ColNormOrderStats

/-! ### 2. Submatrix vs. Diagonal-Projection Operator-Norm Identities -/

section SubmatrixDiag

private lemma l2OpNorm_mul_transpose_self_sp {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] (B : Matrix p q ℝ) : ‖B * Bᵀ‖ = ‖B‖ ^ 2 := by
  have h := l2_opNorm_conjTranspose_mul_self Bᵀ
  rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at h
  have ht : ‖Bᵀ‖ = ‖B‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose B
  rw [h, ht, sq]

/-- Restricting `A` to columns in `s : Finset n` preserves the Euclidean operator norm of
right-multiplying by the `{0, 1}` coordinate projection `diagonal (fun j ↦ if j ∈ s then 1 else 0)`.
-/
theorem l2OpNorm_colSubmatrix_eq_mul_diagonal {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (s : Finset n) :
    ‖A.submatrix id (fun j : s ↦ (j : n))‖ =
      ‖A * diagonal (fun j : n ↦ if j ∈ s then (1 : ℝ) else 0)‖ := by
  classical
  let B : Matrix m s ℝ := A.submatrix id (fun j : s ↦ (j : n))
  let C : Matrix m n ℝ := A * diagonal (fun j : n ↦ if j ∈ s then (1 : ℝ) else 0)
  have hgram : B * Bᵀ = C * Cᵀ := by
    refine Matrix.ext fun i₁ i₂ ↦ ?_
    have hC_entry (i : m) (j : n) : C i j = A i j * (if j ∈ s then (1 : ℝ) else 0) := by
      dsimp only [C]
      rw [Matrix.mul_apply, Finset.sum_eq_single j
        (fun k _ hkj ↦ by simp [diagonal_apply_ne _ hkj])
        (fun hj ↦ absurd (Finset.mem_univ j) hj), diagonal_apply_eq]
    simp only [B, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, hC_entry]
    rw [Finset.sum_coe_sort s (fun j ↦ A i₁ j * A i₂ j)]
    have hterm (j : n) :
        (A i₁ j * if j ∈ s then (1 : ℝ) else 0) * (A i₂ j * if j ∈ s then (1 : ℝ) else 0) =
          if j ∈ s then A i₁ j * A i₂ j else 0 := by
      split_ifs <;> ring
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hsq : ‖B‖ ^ 2 = ‖C‖ ^ 2 := by
    rw [← l2OpNorm_mul_transpose_self_sp B, ← l2OpNorm_mul_transpose_self_sp C, hgram]
  exact (sq_eq_sq₀ (norm_nonneg B) (norm_nonneg C)).mp hsq

/-- Restricting `A` to rows in `s : Finset m` preserves the Euclidean operator norm of
left-multiplying by the `{0, 1}` coordinate projection `diagonal (fun i ↦ if i ∈ s then 1 else 0)`.
-/
theorem l2OpNorm_rowSubmatrix_eq_diagonal_mul {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (s : Finset m) :
    ‖A.submatrix (fun i : s ↦ (i : m)) id‖ =
      ‖diagonal (fun i : m ↦ if i ∈ s then (1 : ℝ) else 0) * A‖ := by
  let B := A.submatrix (fun i : s ↦ (i : m)) id
  let D : Matrix m m ℝ := diagonal (fun i : m ↦ if i ∈ s then (1 : ℝ) else 0)
  have hBt : ‖B‖ = ‖Bᵀ‖ := by
    symm; simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose B
  have hDt : ‖D * A‖ = ‖(D * A)ᵀ‖ := by
    symm; simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose (D * A)
  have hsub : Bᵀ = Aᵀ.submatrix id (fun i : s ↦ (i : m)) := rfl
  have hmul : (D * A)ᵀ = Aᵀ * D := by
    rw [transpose_mul, diagonal_transpose]
  rw [hBt, hDt, hsub, hmul]
  exact l2OpNorm_colSubmatrix_eq_mul_diagonal Aᵀ s

end SubmatrixDiag

/-! ### 3. PSD Square-Root Symmetrization and Self-Bounding Helpers -/

section SpectralDecayHelpers

private lemma integrable_sum_sp {ι α E : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) ν) : Integrable (fun a ↦ ∑ i ∈ s, f i a) ν := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s' hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s')).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_sum_sp {ι α E : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) ν) :
    ∫ a, (∑ i ∈ s, f i a) ∂ν = ∑ i ∈ s, ∫ a, f i a ∂ν := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s' hi ih =>
    simp_rw [Finset.sum_insert hi]
    have h1 := hf i (Finset.mem_insert_self i s')
    have h2 := integrable_sum_sp s' fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [integral_add h1 h2, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma measurable_sup'_sp {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (hs : s.Nonempty) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun a ↦ s.sup' hs (fun i ↦ f i a)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa [Finset.sup'_singleton] using hf i (Finset.mem_singleton_self i)
  | cons i t hit hne ih =>
    simp_rw [Finset.sup'_cons hne]
    exact (hf i (Finset.mem_cons_self i t)).max
      (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

private lemma posSemidef_sum_sp {ι m : Type*}
    (s : Finset ι) {f : ι → Matrix m m ℝ} (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => simp [PosSemidef.zero]
  | @insert i s' hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s')).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma isSymm_sum_sp {ι m : Type*}
    (s : Finset ι) {f : ι → Matrix m m ℝ} (hf : ∀ i ∈ s, (f i).IsSymm) :
    (∑ i ∈ s, f i).IsSymm := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s' hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s')).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma self_bounding_sqrt_le {E a b : ℝ} (hE : 0 ≤ E)
    (hle : E ≤ a * Real.sqrt E + b) :
    E ≤ 2 * a ^ 2 + 2 * b := by
  have hsq : 0 ≤ (Real.sqrt E - a) ^ 2 := sq_nonneg _
  have hE_sq : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE
  nlinarith

private lemma sqrt_add_le_sqrt_add_sqrt {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.sqrt (u + v) ≤ Real.sqrt u + Real.sqrt v := by
  have hnn : 0 ≤ Real.sqrt u + Real.sqrt v := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hnn]
  refine Real.sqrt_le_sqrt ?_
  have hprod : 0 ≤ 2 * (Real.sqrt u * Real.sqrt v) := by positivity
  nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv]

private lemma integral_sqrt_mul_le_sp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ}
    (hf_nn : ∀ᵐ ω ∂μ, 0 ≤ f ω) (hg_nn : ∀ᵐ ω ∂μ, 0 ≤ g ω)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ)
    (hfg_int : Integrable (fun ω ↦ Real.sqrt (f ω * g ω)) μ) :
    ∫ ω, Real.sqrt (f ω * g ω) ∂μ ≤
      Real.sqrt (∫ ω, f ω ∂μ) * Real.sqrt (∫ ω, g ω ∂μ) := by
  set a : ℝ := ∫ ω, f ω ∂μ
  set b : ℝ := ∫ ω, g ω ∂μ
  have ha0 : 0 ≤ a := integral_nonneg_of_ae hf_nn
  have hb0 : 0 ≤ b := integral_nonneg_of_ae hg_nn
  rcases ha0.eq_or_lt with ha_eq | ha_pos
  · have hf0 : f =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hf_nn hf_int).mp ha_eq.symm
    have hfg0 : (fun ω ↦ Real.sqrt (f ω * g ω)) =ᵐ[μ] 0 := by
      filter_upwards [hf0] with ω hω; simp [hω]
    rw [integral_congr_ae hfg0, ← ha_eq]; simp
  · rcases hb0.eq_or_lt with hb_eq | hb_pos
    · have hg0 : g =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hg_nn hg_int).mp hb_eq.symm
      have hfg0 : (fun ω ↦ Real.sqrt (f ω * g ω)) =ᵐ[μ] 0 := by
        filter_upwards [hg0] with ω hω; simp [hω]
      rw [integral_congr_ae hfg0, ← hb_eq]; simp
    · set c : ℝ := Real.sqrt (b / a)
      have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hb_pos ha_pos)
      have hpt : ∀ᵐ ω ∂μ, Real.sqrt (f ω * g ω) ≤ (c / 2) * f ω + (1 / (2 * c)) * g ω := by
        filter_upwards [hf_nn, hg_nn] with ω hfw hgw
        rw [Real.sqrt_mul hfw]
        have hsq : 0 ≤ (Real.sqrt c * Real.sqrt (f ω) -
            (1 / Real.sqrt c) * Real.sqrt (g ω)) ^ 2 := sq_nonneg _
        have hc1 : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc_pos.le
        have hc2 : (1 / Real.sqrt c) ^ 2 = 1 / c := by
          rw [div_pow, one_pow, Real.sq_sqrt hc_pos.le]
        have hc3 : Real.sqrt c * (1 / Real.sqrt c) = 1 :=
          mul_one_div_cancel (Real.sqrt_pos.mpr hc_pos).ne'
        have hexp : (Real.sqrt c * Real.sqrt (f ω) - (1 / Real.sqrt c) * Real.sqrt (g ω)) ^ 2 =
            c * f ω + (1 / c) * g ω - 2 * (Real.sqrt (f ω) * √(g ω)) := by
          calc (Real.sqrt c * Real.sqrt (f ω) - (1 / Real.sqrt c) * Real.sqrt (g ω)) ^ 2
              = Real.sqrt c ^ 2 * Real.sqrt (f ω) ^ 2 +
                  (1 / Real.sqrt c) ^ 2 * Real.sqrt (g ω) ^ 2 -
                  2 * (Real.sqrt c * (1 / Real.sqrt c)) *
                    (Real.sqrt (f ω) * Real.sqrt (g ω)) := by ring
            _ = c * f ω + (1 / c) * g ω - 2 * (Real.sqrt (f ω) * Real.sqrt (g ω)) := by
                rw [hc1, hc2, hc3, Real.sq_sqrt hfw, Real.sq_sqrt hgw, mul_one]
        have hdiv2 : (1 / (2 * c)) * g ω = (1 / 2 : ℝ) * ((1 / c) * g ω) := by ring
        linarith
      have hr_int : Integrable (fun ω ↦ (c / 2) * f ω + (1 / (2 * c)) * g ω) μ :=
        (hf_int.const_mul _).add (hg_int.const_mul _)
      have hint := integral_mono_ae hfg_int hr_int hpt
      rw [integral_add (hf_int.const_mul _) (hg_int.const_mul _),
        integral_const_mul, integral_const_mul] at hint
      have hcalc : (c / 2) * a + (1 / (2 * c)) * b = Real.sqrt a * Real.sqrt b := by
        have hc_def : c = Real.sqrt b / Real.sqrt a := Real.sqrt_div hb0 a
        have hra : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
        have hrb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb_pos).ne'
        rw [hc_def]
        field_simp [hra, hrb]
        rw [Real.sq_sqrt ha0, Real.sq_sqrt hb0]
        ring
      linarith

private lemma expect_sqrt_le_sqrt_expect {α : Type*} [Fintype α] [Nonempty α]
    (g : α → ℝ) (hg : ∀ a, 0 ≤ g a) :
    (𝔼 a : α, Real.sqrt (g a)) ≤ Real.sqrt (𝔼 a : α, g a) := by
  have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  set w : α → ℝ := fun _ ↦ (Fintype.card α : ℝ)⁻¹
  have hw0 : ∀ a ∈ (univ : Finset α), 0 ≤ w a := fun _ _ ↦ inv_nonneg.mpr hcard_pos.le
  have hw1 : ∑ a : α, w a = 1 := by simp [w]
  have hmean := Real.rpow_arith_mean_le_arith_mean_rpow univ w (fun a ↦ Real.sqrt (g a))
    hw0 hw1 (fun a _ ↦ Real.sqrt_nonneg _) one_le_two
  have hlhs : ∑ a : α, w a * Real.sqrt (g a) = 𝔼 a, Real.sqrt (g a) := by
    rw [← mul_sum, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  have hrhs : ∑ a : α, w a * Real.sqrt (g a) ^ (2 : ℝ) = 𝔼 a, g a := by
    have hsq (a : α) : Real.sqrt (g a) ^ (2 : ℝ) = g a := by
      rw [Real.rpow_two, Real.sq_sqrt (hg a)]
    simp_rw [hsq]
    rw [← mul_sum, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  rw [hlhs, hrhs, Real.rpow_two] at hmean
  have hnn : 0 ≤ 𝔼 a, Real.sqrt (g a) := by
    rw [Fintype.expect_eq_sum_div_card]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hmean

private lemma measurePreserving_prodFourSwap_sp {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] (μA : Measure A) (μB : Measure B) [SigmaFinite μA] [SigmaFinite μB] :
    ∃ eSwap : ((A × B) × (A × B)) ≃ᵐ ((A × B) × (A × B)),
      (∀ a₁ b₁ a₂ b₂, eSwap ((a₁, b₁), (a₂, b₂)) = ((a₂, b₁), (a₁, b₂))) ∧
      MeasurePreserving eSwap ((μA.prod μB).prod (μA.prod μB))
        ((μA.prod μB).prod (μA.prod μB)) := by
  let e1 : ((A × B) × (A × B)) ≃ᵐ (A × (B × (A × B))) := MeasurableEquiv.prodAssoc
  let e2 : (B × (A × B)) ≃ᵐ (A × (B × B)) :=
    MeasurableEquiv.prodAssoc.symm.trans
      ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl B)).trans
        MeasurableEquiv.prodAssoc)
  let eRearr : ((A × B) × (A × B)) ≃ᵐ ((A × A) × (B × B)) :=
    e1.trans (((MeasurableEquiv.refl A).prodCongr e2).trans MeasurableEquiv.prodAssoc.symm)
  let eCore : ((A × A) × (B × B)) ≃ᵐ ((A × A) × (B × B)) :=
    MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl (B × B))
  let eSwap := eRearr.trans (eCore.trans eRearr.symm)
  have hmp1 : MeasurePreserving e1 ((μA.prod μB).prod (μA.prod μB))
      (μA.prod (μB.prod (μA.prod μB))) :=
    measurePreserving_prodAssoc μA μB (μA.prod μB)
  have hmp2 : MeasurePreserving e2 (μB.prod (μA.prod μB)) (μA.prod (μB.prod μB)) :=
    (measurePreserving_prodAssoc μA μB μB).comp
      (((Measure.measurePreserving_swap (μ := μB) (ν := μA)).prod (MeasurePreserving.id μB)).comp
        (measurePreserving_prodAssoc μB μA μB).symm)
  have hmpRearr : MeasurePreserving eRearr ((μA.prod μB).prod (μA.prod μB))
      ((μA.prod μA).prod (μB.prod μB)) :=
    (measurePreserving_prodAssoc μA μA (μB.prod μB)).symm.comp
      (((MeasurePreserving.id μA).prod hmp2).comp hmp1)
  have hmpCore : MeasurePreserving eCore ((μA.prod μA).prod (μB.prod μB))
      ((μA.prod μA).prod (μB.prod μB)) :=
    (Measure.measurePreserving_swap (μ := μA) (ν := μA)).prod (MeasurePreserving.id _)
  refine ⟨eSwap, fun a₁ b₁ a₂ b₂ ↦ rfl, hmpRearr.symm.comp (hmpCore.comp hmpRearr)⟩

private def swapCoordAt_sp {d : ℕ} {E : Type*} (k : Fin (d + 1))
    (q : (Fin (d + 1) → E) × (Fin (d + 1) → E)) : (Fin (d + 1) → E) × (Fin (d + 1) → E) :=
  (Function.update q.1 k (q.2 k), Function.update q.2 k (q.1 k))

private lemma measurePreserving_swapCoordAt_sp {d : ℕ} {E : Type*} [MeasurableSpace E]
    (ν : Fin (d + 1) → Measure E) [∀ i, IsProbabilityMeasure (ν i)] (k : Fin (d + 1)) :
    MeasurePreserving (swapCoordAt_sp k) ((Measure.pi ν).prod (Measure.pi ν))
      ((Measure.pi ν).prod (Measure.pi ν)) := by
  let π' := Measure.pi (fun j : Fin d ↦ ν (k.succAbove j))
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ E) k
  have hmp_e : MeasurePreserving e (Measure.pi ν) ((ν k).prod π') :=
    measurePreserving_piFinSuccAbove ν k
  obtain ⟨eSwap, heSwap, hmp_mid⟩ := measurePreserving_prodFourSwap_sp (ν k) π'
  have htot : MeasurePreserving
      (fun q : (Fin (d + 1) → E) × (Fin (d + 1) → E) ↦
        (e.symm (eSwap (e q.1, e q.2)).1, e.symm (eSwap (e q.1, e q.2)).2))
      ((Measure.pi ν).prod (Measure.pi ν)) ((Measure.pi ν).prod (Measure.pi ν)) :=
    (hmp_e.symm.prod hmp_e.symm).comp (hmp_mid.comp (hmp_e.prod hmp_e))
  have heq : (swapCoordAt_sp k : ((Fin (d + 1) → E) × (Fin (d + 1) → E)) → _) =
      fun q ↦ (e.symm (eSwap (e q.1, e q.2)).1, e.symm (eSwap (e q.1, e q.2)).2) := by
    ext ⟨x, y⟩ i <;> simp only [heSwap, swapCoordAt_sp]
    · by_cases hik : i = k
      · subst hik; simp [e]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik; simp [e, Fin.succAbove_ne]; rfl
    · by_cases hik : i = k
      · subst hik; simp [e]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik; simp [e, Fin.succAbove_ne]; rfl
  rwa [heq]

private def flipCoordSet_sp {d : ℕ} {E : Type*} (s : Finset (Fin d))
    (q : (Fin d → E) × (Fin d → E)) : (Fin d → E) × (Fin d → E) :=
  (fun i ↦ if i ∈ s then q.2 i else q.1 i, fun i ↦ if i ∈ s then q.1 i else q.2 i)

private lemma measurePreserving_flipCoordSet_sp {d : ℕ} {E : Type*} [MeasurableSpace E]
    (ν : Fin d → Measure E) [∀ i, IsProbabilityMeasure (ν i)] (s : Finset (Fin d)) :
    MeasurePreserving (flipCoordSet_sp s) ((Measure.pi ν).prod (Measure.pi ν))
      ((Measure.pi ν).prod (Measure.pi ν)) := by
  rcases d with _ | d'
  · have hs : s = ∅ := Finset.eq_empty_of_isEmpty s
    subst hs
    have heq : (flipCoordSet_sp (∅ : Finset (Fin 0)) : ((Fin 0 → E) × (Fin 0 → E)) → _) = id := by
      ext ⟨x, y⟩ i <;> exact Fin.elim0 i
    rw [heq]; exact MeasurePreserving.id _
  · classical
    induction s using Finset.induction with
    | empty =>
      have heq : (flipCoordSet_sp (∅ : Finset (Fin (d' + 1))) :
          ((Fin (d' + 1) → E) × (Fin (d' + 1) → E)) → _) = id := by
        ext ⟨x, y⟩ i <;> simp [flipCoordSet_sp]
      rw [heq]; exact MeasurePreserving.id _
    | @insert k s' hk ih =>
      have heq : flipCoordSet_sp (insert k s') =
          (swapCoordAt_sp k : ((Fin (d' + 1) → E) × _) → _) ∘ flipCoordSet_sp s' := by
        ext ⟨x, y⟩ i <;> simp only [Function.comp_apply, flipCoordSet_sp, swapCoordAt_sp,
          Finset.mem_insert]
        · by_cases hik : i = k <;> [subst hik; skip] <;> simp [*]
        · by_cases hik : i = k <;> [subst hik; skip] <;> simp [*]
      rw [heq]
      exact (measurePreserving_swapCoordAt_sp ν k).comp ih

/-- Top-eigenvector Rayleigh comparison for a positive-semidefinite rank-one sum: if `M x > 0`,
there exists a unit vector `u` with `‖M x‖ ≤ u ⬝ᵥ (M y *ᵥ u) + ‖M x - M y‖` for all `y` and
`u ⬝ᵥ (S₀ *ᵥ u) ≤ ‖S₀‖`. -/
private lemma exists_top_eigenvector_rayleigh_sp {m : Type*} [Fintype m] [DecidableEq m]
    {r : ℕ} (v : Fin r → m → ℝ) {x : Fin r → ℝ} (hx : ∀ t, x t = 0 ∨ x t = 1)
    (ha_pos : 0 < ‖∑ t : Fin r, x t • vecMulVec (v t) (v t)‖) :
    let M : (Fin r → ℝ) → Matrix m m ℝ := fun z ↦ ∑ t : Fin r, z t • vecMulVec (v t) (v t)
    let S₀ : Matrix m m ℝ := ∑ t : Fin r, vecMulVec (v t) (v t)
    ‖M x‖ ≤ ‖S₀‖ ∧
    ∃ u : m → ℝ, (∀ t, 0 ≤ u ⬝ᵥ (vecMulVec (v t) (v t) *ᵥ u)) ∧
      u ⬝ᵥ (S₀ *ᵥ u) ≤ ‖S₀‖ ∧
      ∀ y : Fin r → ℝ, ‖M x‖ ≤ (∑ t : Fin r, y t * (u ⬝ᵥ (vecMulVec (v t) (v t) *ᵥ u))) +
        ‖M x - M y‖ := by
  intro M S₀
  have hne_m : Nonempty m := by
    by_contra hem
    rw [not_nonempty_iff] at hem
    have h0 : ∑ t : Fin r, x t • vecMulVec (v t) (v t) = 0 := Matrix.ext fun i _ ↦ hem.elim i
    rw [h0, norm_zero] at ha_pos; exact lt_irrefl 0 ha_pos
  have hV_psd (t : Fin r) : (vecMulVec (v t) (v t)).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star (v t)
  have hMx_psd : (M x).PosSemidef :=
    posSemidef_sum_sp _ fun t _ ↦ (hV_psd t).smul (by rcases hx t with h | h <;> linarith)
  have hS₀_psd : S₀.PosSemidef := posSemidef_sum_sp _ fun t _ ↦ hV_psd t
  have hS_le : S₀ ≤ ‖S₀‖ • (1 : Matrix m m ℝ) :=
    (hS₀_psd.isHermitian.lambdaMax_le_iff_le_smul_one ‖S₀‖).mp hS₀_psd.lambdaMax_eq_norm.le
  have hMx_le_S₀ : ‖M x‖ ≤ ‖S₀‖ := by
    have hrem_psd : (S₀ - M x).PosSemidef := by
      have heq : S₀ - M x = ∑ t : Fin r, (1 - x t) • vecMulVec (v t) (v t) := by
        dsimp only [S₀, M]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun t _ ↦ by rw [sub_smul, one_smul]
      rw [heq]
      exact posSemidef_sum_sp _ fun t _ ↦ (hV_psd t).smul
        (by rcases hx t with h | h <;> linarith)
    have hlam := (hMx_psd.isHermitian.lambdaMax_le_iff_le_smul_one ‖S₀‖).mpr
      ((Matrix.le_iff.mpr hrem_psd).trans hS_le)
    rwa [hMx_psd.lambdaMax_eq_norm] at hlam
  have hH : (M x).IsHermitian := hMx_psd.isHermitian
  obtain ⟨i₀, hi₀⟩ := hH.exists_eigenvalues_eq_lambdaMax
  rw [hMx_psd.lambdaMax_eq_norm] at hi₀
  let u : m → ℝ := WithLp.ofLp (hH.eigenvectorBasis i₀)
  have hu_norm : u ⬝ᵥ u = 1 := by
    have hi := inner_self_eq_norm_sq_to_K (𝕜 := ℝ) (hH.eigenvectorBasis i₀)
    rw [EuclideanSpace.inner_eq_star_dotProduct, hH.eigenvectorBasis.norm_eq_one i₀] at hi
    simpa only [one_pow, RCLike.ofReal_real_eq_id, id_eq, star_trivial] using hi
  have hu_eig : u ⬝ᵥ (M x *ᵥ u) = ‖M x‖ := by
    have hev : M x *ᵥ u = hH.eigenvalues i₀ • u := by
      simpa only [RCLike.real_smul_eq_coe_smul] using hH.mulVec_eigenvectorBasis i₀
    rw [hev, hi₀, dotProduct_smul, smul_eq_mul, hu_norm, mul_one]
  refine ⟨hMx_le_S₀, u, fun t ↦ by simpa using (hV_psd t).re_dotProduct_nonneg u, ?_, fun y ↦ ?_⟩
  · have hq := (Matrix.le_iff.mp hS_le).re_dotProduct_nonneg u
    simp only [RCLike.re_to_real, star_trivial, sub_mulVec, smul_mulVec, one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hu_norm, mul_one] at hq
    linarith
  · have hsymm : (M x - M y).IsSymm :=
      (isHermitian_iff_isSymm.mp hH).sub
        (isSymm_sum_sp _ fun t _ ↦ (isHermitian_iff_isSymm.mp (hV_psd t).isHermitian).smul (y t))
    have hle1 : M x - M y ≤ ‖M x - M y‖ • (1 : Matrix m m ℝ) :=
      (hsymm.lambdaMax_le_iff_le_smul_one _).mp hsymm.lambdaMax_le_norm
    have hq := (Matrix.le_iff.mp hle1).re_dotProduct_nonneg u
    have hMy : u ⬝ᵥ (M y *ᵥ u) = ∑ t : Fin r, y t * (u ⬝ᵥ (vecMulVec (v t) (v t) *ᵥ u)) := by
      dsimp only [M]; rw [sum_mulVec, dotProduct_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    simp only [RCLike.re_to_real, star_trivial, sub_mulVec, smul_mulVec, one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hu_norm, mul_one, hu_eig, hMy] at hq
    linarith

/-- Pointwise top-eigenvector Rayleigh comparison integrated over an independent Bernoulli copy. -/
private lemma sqrt_psd_le_add_two_integral_diff {m : Type*} [Fintype m] [DecidableEq m]
    {r : ℕ} (v : Fin r → m → ℝ) {δ : ℝ} (hδ0 : 0 < δ)
    (ν : Fin r → Measure ℝ) [∀ t, IsProbabilityMeasure (ν t)]
    (hν_01 : ∀ t, ∀ᵐ u ∂(ν t), u = 0 ∨ u = 1)
    (hν_mean : ∀ t, ∫ u, u ∂(ν t) = δ)
    {x : Fin r → ℝ} (hx : ∀ t, x t = 0 ∨ x t = 1) :
    let piM := Measure.pi ν
    let M : (Fin r → ℝ) → Matrix m m ℝ := fun z ↦ ∑ t : Fin r, z t • vecMulVec (v t) (v t)
    let S₀ : Matrix m m ℝ := ∑ t : Fin r, vecMulVec (v t) (v t)
    Real.sqrt ‖M x‖ ≤ Real.sqrt (2 * (δ * ‖S₀‖)) +
      2 * ∫ y, Real.sqrt ‖M x - M y‖ ∂piM := by
  intro piM M S₀
  set m₀ : ℝ := δ * ‖S₀‖
  have hy_01 : ∀ᵐ y ∂piM, ∀ t : Fin r, y t = 0 ∨ y t = 1 :=
    ae_all_iff.mpr fun t ↦
      (measurePreserving_eval ν t).quasiMeasurePreserving.tendsto_ae.eventually (hν_01 t)
  have hZ_meas : Measurable (fun y : Fin r → ℝ ↦ Real.sqrt ‖M x - M y‖) := by fun_prop
  have hZ_int : Integrable (fun y : Fin r → ℝ ↦ Real.sqrt ‖M x - M y‖) piM := by
    refine Integrable.of_bound hZ_meas.aestronglyMeasurable
      (Real.sqrt (∑ t : Fin r, ‖vecMulVec (v t) (v t)‖)) ?_
    filter_upwards [hy_01] with y hy
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hdiff : M x - M y = ∑ t : Fin r, (x t - y t) • vecMulVec (v t) (v t) := by
      dsimp only [M]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ (sub_smul _ _ _).symm
    rw [hdiff]
    refine Real.sqrt_le_sqrt ((norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_))
    rw [norm_smul, Real.norm_eq_abs]
    have habs : |x t - y t| ≤ 1 := by
      rcases hx t with h1 | h1 <;> rcases hy t with h2 | h2 <;> norm_num [h1, h2]
    exact mul_le_of_le_one_left (norm_nonneg _) habs
  have hint_nn : 0 ≤ ∫ y, Real.sqrt ‖M x - M y‖ ∂piM :=
    integral_nonneg fun _ ↦ Real.sqrt_nonneg _
  rcases le_or_gt ‖M x‖ (2 * m₀) with hle | hgt
  · linarith [Real.sqrt_le_sqrt hle]
  · have hm₀_nn : 0 ≤ m₀ := mul_nonneg hδ0.le (norm_nonneg S₀)
    have ha_pos : 0 < ‖M x‖ := lt_of_le_of_lt (by positivity) hgt
    obtain ⟨hMx_le_S₀, u, hc_nn, huS₀, hrayleigh⟩ :=
      exists_top_eigenvector_rayleigh_sp v hx ha_pos
    have hm₀_pos : 0 < m₀ := mul_pos hδ0 (lt_of_lt_of_le ha_pos hMx_le_S₀)
    let c : Fin r → ℝ := fun t ↦ u ⬝ᵥ (vecMulVec (v t) (v t) *ᵥ u)
    let Y : (Fin r → ℝ) → ℝ := fun y ↦ ∑ t : Fin r, y t * c t
    have hcoord_int (t : Fin r) : Integrable (fun y : Fin r → ℝ ↦ y t) piM := by
      refine Integrable.of_bound (measurable_pi_apply t).aestronglyMeasurable 1 ?_
      filter_upwards [hy_01] with y hy
      rcases hy t with h | h <;> simp [h]
    have hcoord_mean (t : Fin r) : ∫ y, y t ∂piM = δ := by
      have hmp := measurePreserving_eval ν t
      have h1 := integral_map (μ := piM) (measurable_pi_apply t).aemeasurable
        (f := id) aestronglyMeasurable_id
      rw [show piM.map (Function.eval t) = ν t from hmp.map_eq] at h1
      simpa [hν_mean t] using h1.symm
    have hY_int : Integrable Y piM :=
      integrable_sum_sp _ fun t _ ↦ (hcoord_int t).mul_const (c t)
    have hY_mean_le : ∫ y, Y y ∂piM ≤ m₀ := by
      dsimp only [Y]
      rw [integral_sum_sp _ fun t _ ↦ (hcoord_int t).mul_const (c t)]
      simp_rw [integral_mul_const, hcoord_mean, ← Finset.mul_sum]
      have hsum_c : ∑ t : Fin r, c t = u ⬝ᵥ (S₀ *ᵥ u) := by
        dsimp only [c, S₀]; rw [sum_mulVec, dotProduct_sum]
      rw [hsum_c]
      exact mul_le_mul_of_nonneg_left huS₀ hδ0.le
    set d : ℝ := Real.sqrt ‖M x‖ - Real.sqrt (2 * m₀)
    have hd_pos : 0 < d := sub_pos.mpr (Real.sqrt_lt_sqrt (by positivity) hgt)
    have hpt : ∀ᵐ y ∂piM, d ≤ Real.sqrt ‖M x - M y‖ + (d / (2 * m₀)) * Y y := by
      filter_upwards [hy_01] with y hy
      have hY_nn : 0 ≤ Y y := Finset.sum_nonneg fun t _ ↦
        mul_nonneg (by rcases hy t with h | h <;> linarith) (hc_nn t)
      have hray : ‖M x‖ ≤ Y y + ‖M x - M y‖ := hrayleigh y
      rcases le_or_gt (Y y) (2 * m₀) with hY_lo | hY_hi
      · have h1 : Real.sqrt ‖M x‖ ≤ Real.sqrt (2 * m₀ + ‖M x - M y‖) :=
          Real.sqrt_le_sqrt (by linarith)
        have h2 := sqrt_add_le_sqrt_add_sqrt (u := 2 * m₀) (by positivity)
          (norm_nonneg (M x - M y))
        have h3 : 0 ≤ (d / (2 * m₀)) * Y y := mul_nonneg (by positivity) hY_nn
        linarith
      · have h1 : 1 < Y y / (2 * m₀) := (one_lt_div (by positivity)).mpr hY_hi
        have h2 : d < (d / (2 * m₀)) * Y y := by
          have := mul_lt_mul_of_pos_left h1 hd_pos
          linarith [show d * (Y y / (2 * m₀)) = (d / (2 * m₀)) * Y y by ring]
        linarith [Real.sqrt_nonneg ‖M x - M y‖]
    have hr_int : Integrable (fun y ↦ Real.sqrt ‖M x - M y‖ + (d / (2 * m₀)) * Y y) piM :=
      hZ_int.add (hY_int.const_mul _)
    have hint := integral_mono_ae (integrable_const d) hr_int hpt
    rw [integral_const, probReal_univ, one_smul,
      integral_add hZ_int (hY_int.const_mul _), integral_const_mul] at hint
    have hm_bound : (d / (2 * m₀)) * ∫ y, Y y ∂piM ≤ d / 2 := by
      calc (d / (2 * m₀)) * ∫ y, Y y ∂piM
          ≤ (d / (2 * m₀)) * m₀ := mul_le_mul_of_nonneg_left hY_mean_le (by positivity)
        _ = d / 2 := by field_simp [hm₀_pos.ne']
    linarith

/-- Product-space coordinate-swap symmetrization for square-root operator norms. -/
private lemma integral_prod_sqrt_diff_le_rademacher {m : Type*} [Fintype m] [DecidableEq m]
    {r : ℕ} (v : Fin r → m → ℝ)
    (ν : Fin r → Measure ℝ) [∀ t, IsProbabilityMeasure (ν t)]
    (hν_01 : ∀ t, ∀ᵐ u ∂(ν t), u = 0 ∨ u = 1) :
    let piM := Measure.pi ν
    let V : Fin r → Matrix m m ℝ := fun t ↦ vecMulVec (v t) (v t)
    ∫ q : (Fin r → ℝ) × (Fin r → ℝ),
        Real.sqrt ‖∑ t : Fin r, (q.1 t - q.2 t) • V t‖ ∂(piM.prod piM) ≤
      2 * ∫ x : Fin r → ℝ,
        Real.sqrt (𝔼 ε : Fin r → ℤˣ, ‖∑ t : Fin r, (ε t : ℝ) • (x t • V t)‖) ∂piM := by
  intro piM V
  have hx_01 : ∀ᵐ x ∂piM, ∀ t : Fin r, x t = 0 ∨ x t = 1 :=
    ae_all_iff.mpr fun t ↦
      (measurePreserving_eval ν t).quasiMeasurePreserving.tendsto_ae.eventually (hν_01 t)
  have hprod_01 : ∀ᵐ q : (Fin r → ℝ) × (Fin r → ℝ) ∂(piM.prod piM),
      (∀ t, q.1 t = 0 ∨ q.1 t = 1) ∧ (∀ t, q.2 t = 0 ∨ q.2 t = 1) :=
    Filter.Eventually.and
      ((MeasureTheory.measurePreserving_fst (μ := piM)
        (ν := piM)).quasiMeasurePreserving.tendsto_ae.eventually hx_01)
      ((MeasureTheory.measurePreserving_snd (μ := piM)
        (ν := piM)).quasiMeasurePreserving.tendsto_ae.eventually hx_01)
  set Bsum : ℝ := ∑ t : Fin r, ‖V t‖
  have hprod_meas : Measurable (fun q : (Fin r → ℝ) × (Fin r → ℝ) ↦
      Real.sqrt ‖∑ t : Fin r, (q.1 t - q.2 t) • V t‖) := by fun_prop
  have hprod_int : Integrable (fun q : (Fin r → ℝ) × (Fin r → ℝ) ↦
      Real.sqrt ‖∑ t : Fin r, (q.1 t - q.2 t) • V t‖) (piM.prod piM) := by
    refine Integrable.of_bound hprod_meas.aestronglyMeasurable (Real.sqrt Bsum) ?_
    filter_upwards [hprod_01] with q ⟨hx, hy⟩
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt ((norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_))
    rw [norm_smul, Real.norm_eq_abs]
    have habs : |q.1 t - q.2 t| ≤ 1 := by
      rcases hx t with h1 | h1 <;> rcases hy t with h2 | h2 <;> norm_num [h1, h2]
    exact mul_le_of_le_one_left (norm_nonneg _) habs
  have hrad_int (ε : Fin r → ℤˣ) : Integrable (fun x : Fin r → ℝ ↦
      Real.sqrt ‖∑ t : Fin r, (ε t : ℝ) • (x t • V t)‖) piM := by
    have hm : Measurable (fun x : Fin r → ℝ ↦
        Real.sqrt ‖∑ t : Fin r, (ε t : ℝ) • (x t • V t)‖) := by fun_prop
    refine Integrable.of_bound hm.aestronglyMeasurable (Real.sqrt Bsum) ?_
    filter_upwards [hx_01] with x hx
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt ((norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have heps : |(ε t : ℝ)| = 1 := by rcases Int.units_eq_one_or (ε t) with h | h <;> simp [h]
    have hxt : |x t| ≤ 1 := by rcases hx t with h | h <;> norm_num [h]
    rw [heps, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hxt
  have hper_eps (ε : Fin r → ℤˣ) :
      ∫ q : (Fin r → ℝ) × (Fin r → ℝ),
          Real.sqrt ‖∑ t : Fin r, (q.1 t - q.2 t) • V t‖ ∂(piM.prod piM) ≤
        2 * ∫ x : Fin r → ℝ, Real.sqrt ‖∑ t : Fin r, (ε t : ℝ) • (x t • V t)‖ ∂piM := by
    classical
    let s : Finset (Fin r) := Finset.univ.filter fun t ↦ ε t = -1
    have hmp := measurePreserving_flipCoordSet_sp ν s
    have hmap := integral_map (μ := piM.prod piM) hmp.measurable.aemeasurable
      hprod_meas.aestronglyMeasurable
    rw [hmp.map_eq] at hmap
    have heq_sum (q : (Fin r → ℝ) × (Fin r → ℝ)) :
        ∑ t : Fin r, ((flipCoordSet_sp s q).1 t - (flipCoordSet_sp s q).2 t) • V t =
          ∑ t : Fin r, (ε t : ℝ) • ((q.1 t - q.2 t) • V t) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rcases Int.units_eq_one_or (ε t) with h | h <;>
        simp [flipCoordSet_sp, s, h, neg_smul, sub_smul, neg_sub]
    have hlhs_eq : ∫ q, Real.sqrt ‖∑ t, (q.1 t - q.2 t) • V t‖ ∂(piM.prod piM) =
        ∫ q, Real.sqrt ‖∑ t, (ε t : ℝ) • ((q.1 t - q.2 t) • V t)‖ ∂(piM.prod piM) := by
      rw [hmap]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
      dsimp only; rw [heq_sum q]
    rw [hlhs_eq]
    have hl_int : Integrable (fun q : (Fin r → ℝ) × (Fin r → ℝ) ↦
        Real.sqrt ‖∑ t, (ε t : ℝ) • ((q.1 t - q.2 t) • V t)‖) (piM.prod piM) := by
      refine (hmp.integrable_comp_of_integrable hprod_int).congr
        (Filter.Eventually.of_forall fun q ↦ ?_)
      dsimp only [Function.comp_apply]; rw [heq_sum q]
    have hr1 : Integrable (fun q : (Fin r → ℝ) × (Fin r → ℝ) ↦
        Real.sqrt ‖∑ t, (ε t : ℝ) • (q.1 t • V t)‖) (piM.prod piM) :=
      Integrable.comp_fst (hrad_int ε) piM
    have hr2 : Integrable (fun q : (Fin r → ℝ) × (Fin r → ℝ) ↦
        Real.sqrt ‖∑ t, (ε t : ℝ) • (q.2 t • V t)‖) (piM.prod piM) :=
      Integrable.comp_snd (hrad_int ε) piM
    have hpt (q : (Fin r → ℝ) × (Fin r → ℝ)) :
        Real.sqrt ‖∑ t, (ε t : ℝ) • ((q.1 t - q.2 t) • V t)‖ ≤
          Real.sqrt ‖∑ t, (ε t : ℝ) • (q.1 t • V t)‖ +
            Real.sqrt ‖∑ t, (ε t : ℝ) • (q.2 t • V t)‖ := by
      have htri : ‖∑ t, (ε t : ℝ) • ((q.1 t - q.2 t) • V t)‖ ≤
          ‖∑ t, (ε t : ℝ) • (q.1 t • V t)‖ + ‖∑ t, (ε t : ℝ) • (q.2 t • V t)‖ := by
        simp_rw [sub_smul, smul_sub, Finset.sum_sub_distrib]
        exact norm_sub_le _ _
      exact (Real.sqrt_le_sqrt htri).trans
        (sqrt_add_le_sqrt_add_sqrt (norm_nonneg _) (norm_nonneg _))
    have hint := integral_mono hl_int (hr1.add hr2) hpt
    dsimp only [Pi.add_apply] at hint
    have hfst : ∫ q : (Fin r → ℝ) × (Fin r → ℝ),
        Real.sqrt ‖∑ t, (ε t : ℝ) • (q.1 t • V t)‖ ∂(piM.prod piM) =
      ∫ x, Real.sqrt ‖∑ t, (ε t : ℝ) • (x t • V t)‖ ∂piM := by
      rw [MeasureTheory.integral_prod _ hr1]
      simp [probReal_univ]
    have hsnd : ∫ q : (Fin r → ℝ) × (Fin r → ℝ),
        Real.sqrt ‖∑ t, (ε t : ℝ) • (q.2 t • V t)‖ ∂(piM.prod piM) =
      ∫ x, Real.sqrt ‖∑ t, (ε t : ℝ) • (x t • V t)‖ ∂piM := by
      rw [MeasureTheory.integral_prod _ hr2]
      simp [probReal_univ]
    rw [integral_add hr1 hr2, hfst, hsnd] at hint
    linarith
  have hexp_le : ∫ q, Real.sqrt ‖∑ t, (q.1 t - q.2 t) • V t‖ ∂(piM.prod piM) ≤
      𝔼 ε : Fin r → ℤˣ,
        (2 * ∫ x, Real.sqrt ‖∑ t, (ε t : ℝ) • (x t • V t)‖ ∂piM) := by
    have hc := Finset.expect_const (ι := Fin r → ℤˣ) Finset.univ_nonempty
      (∫ q, Real.sqrt ‖∑ t, (q.1 t - q.2 t) • V t‖ ∂(piM.prod piM))
    rw [← hc]
    exact Finset.expect_le_expect fun ε _ ↦ hper_eps ε
  have hexp_swap : (𝔼 ε : Fin r → ℤˣ,
      (2 * ∫ x, Real.sqrt ‖∑ t, (ε t : ℝ) • (x t • V t)‖ ∂piM)) =
      2 * ∫ x, (𝔼 ε : Fin r → ℤˣ, Real.sqrt ‖∑ t, (ε t : ℝ) • (x t • V t)‖) ∂piM := by
    simp only [Fintype.expect_eq_sum_div_card]
    rw [← Finset.mul_sum, ← integral_sum_sp _ fun ε _ ↦ hrad_int ε]
    simp_rw [integral_div]
    ring
  have hrhs_int : Integrable (fun x : Fin r → ℝ ↦
      Real.sqrt (𝔼 ε : Fin r → ℤˣ, ‖∑ t, (ε t : ℝ) • (x t • V t)‖)) piM := by
    have hm : Measurable (fun x : Fin r → ℝ ↦
        Real.sqrt (𝔼 ε : Fin r → ℤˣ, ‖∑ t, (ε t : ℝ) • (x t • V t)‖)) := by
      simp only [Fintype.expect_eq_sum_div_card]; fun_prop
    refine Integrable.of_bound hm.aestronglyMeasurable (Real.sqrt Bsum) ?_
    filter_upwards [hx_01] with x hx
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have hc := Finset.expect_const (ι := Fin r → ℤˣ) Finset.univ_nonempty Bsum
    rw [← hc]
    refine Finset.expect_le_expect fun ε _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have heps : |(ε t : ℝ)| = 1 := by rcases Int.units_eq_one_or (ε t) with h | h <;> simp [h]
    have hxt : |x t| ≤ 1 := by rcases hx t with h | h <;> norm_num [h]
    rw [heps, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hxt
  have hl_exp_int : Integrable (fun x : Fin r → ℝ ↦
      𝔼 ε : Fin r → ℤˣ, Real.sqrt ‖∑ t, (ε t : ℝ) • (x t • V t)‖) piM := by
    simp only [Fintype.expect_eq_sum_div_card]
    exact (integrable_sum_sp _ fun ε _ ↦ hrad_int ε).div_const _
  have hmono := integral_mono hl_exp_int hrhs_int fun x ↦
    expect_sqrt_le_sqrt_expect _ fun _ ↦ norm_nonneg _
  exact hexp_le.trans (hexp_swap.trans_le (mul_le_mul_of_nonneg_left hmono zero_le_two))

/-- Pointwise rank-one matrix Khintchine bound on `{0, 1}`-masked vectors: for `x ∈ {0, 1}^r`,
the square root of the Rademacher expectation is bounded by `16` times the geometric mean of the
log-weighted maximum norm and `√‖∑ x_t v_t v_tᵀ‖`. -/
private lemma rademacher_sqrt_masked_vecMulVec_le {m : Type*} [Fintype m] [DecidableEq m]
    {r : ℕ} [NeZero r] (v : Fin r → m → ℝ)
    {x : Fin r → ℝ} (hx : ∀ t, x t = 0 ∨ x t = 1) :
    let a : Fin r → ℝ := fun t ↦ ‖WithLp.toLp 2 (v t)‖
    Real.sqrt (𝔼 ε : Fin r → ℤˣ, ‖∑ t : Fin r, (ε t : ℝ) • (x t • vecMulVec (v t) (v t))‖) ≤
      16 * Real.sqrt (Real.sqrt (Real.log (Real.exp 1 + ∑ t : Fin r, x t)) *
        (Finset.univ.sup' Finset.univ_nonempty fun t : Fin r ↦ x t * a t) *
        Real.sqrt ‖∑ t : Fin r, x t • vecMulVec (v t) (v t)‖) := by
  intro a
  classical
  let Q : Finset (Fin r) := Finset.univ.filter fun t ↦ x t = 1
  by_cases hQ : Q.Nonempty
  · have hne_Q : Nonempty Q := hQ.to_subtype
    let e : (Q → ℤˣ) × ({t : Fin r // t ∉ Q} → ℤˣ) ≃ (Fin r → ℤˣ) :=
      { toFun := fun p t ↦ if ht : t ∈ Q then p.1 ⟨t, ht⟩ else p.2 ⟨t, ht⟩
        invFun := fun ε ↦ (fun i ↦ ε i.1, fun j ↦ ε j.1)
        left_inv := fun ⟨p₁, p₂⟩ ↦ by ext ⟨t, ht⟩ <;> simp [ht]
        right_inv := fun ε ↦ by ext t; by_cases ht : t ∈ Q <;> simp [ht] }
    have hsum_restrict (ε : Fin r → ℤˣ) :
        ∑ t : Fin r, (ε t : ℝ) • (x t • vecMulVec (v t) (v t)) =
          ∑ i : Q, (ε i.1 : ℝ) • vecMulVec (v i.1) (v i.1) := by
      rw [Finset.sum_coe_sort Q (fun t ↦ (ε t : ℝ) • vecMulVec (v t) (v t)),
        ← Finset.sum_subset (Finset.subset_univ Q)]
      · refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [(Finset.mem_filter.mp ht).2, one_smul]
      · intro t _ htQ
        rw [(hx t).resolve_right (by simpa [Q] using htQ), zero_smul, smul_zero]
    have hsum_unmasked : ∑ t : Fin r, x t • vecMulVec (v t) (v t) =
        ∑ i : Q, vecMulVec (v i.1) (v i.1) := by
      rw [Finset.sum_coe_sort Q (fun t ↦ vecMulVec (v t) (v t)),
        ← Finset.sum_subset (Finset.subset_univ Q)]
      · refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [(Finset.mem_filter.mp ht).2, one_smul]
      · intro t _ htQ
        rw [(hx t).resolve_right (by simpa [Q] using htQ), zero_smul]
    have hexp_eq : (𝔼 ε : Fin r → ℤˣ,
        ‖∑ t : Fin r, (ε t : ℝ) • (x t • vecMulVec (v t) (v t))‖) =
        𝔼 ε₁ : Q → ℤˣ, ‖∑ i : Q, (ε₁ i : ℝ) • vecMulVec (v i.1) (v i.1)‖ := by
      simp_rw [hsum_restrict]
      let φ : (Fin r → ℤˣ) → ℝ := fun ε ↦ ‖∑ i : Q, (ε i.1 : ℝ) • vecMulVec (v i.1) (v i.1)‖
      change (𝔼 ε : Fin r → ℤˣ, φ ε) = _
      rw [← Fintype.expect_equiv e (fun p ↦ φ (e p)) φ (fun _ ↦ rfl),
        ← Finset.univ_product_univ, Finset.expect_product]
      refine Finset.expect_congr rfl fun ε₁ _ ↦ ?_
      have hconst (ε₂ : {t : Fin r // t ∉ Q} → ℤˣ) :
          φ (e (ε₁, ε₂)) = ‖∑ i : Q, (ε₁ i : ℝ) • vecMulVec (v i.1) (v i.1)‖ := by
        dsimp only [φ, e]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
      simp_rw [hconst]
      exact Finset.expect_const Finset.univ_nonempty _
    have hkh := rademacher_lp_vecMulVec_sum_le_card_index
      (fun i : Q ↦ WithLp.toLp 2 (v i.1)) (p := 1) le_rfl
    simp only [one_div_one, Real.rpow_one, Fintype.card_coe] at hkh
    rw [← hsum_unmasked] at hkh
    rw [hexp_eq]
    have hcard_eq : (Q.card : ℝ) = ∑ t : Fin r, x t := by
      have h1 : ∑ t : Fin r, x t = ∑ t ∈ Q, (1 : ℝ) := by
        rw [← Finset.sum_subset (Finset.subset_univ Q)]
        · exact Finset.sum_congr rfl fun t ht ↦ (Finset.mem_filter.mp ht).2
        · intro t _ htQ; exact (hx t).resolve_right (by simpa [Q] using htQ)
      rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_pos : (0 : ℝ) < Q.card := Nat.cast_pos.mpr hQ.card_pos
    have hlog_le : 1 + Real.log (Q.card : ℝ) ≤
        2 * Real.log (Real.exp 1 + ∑ t : Fin r, x t) := by
      have h1 : 1 + Real.log (Q.card : ℝ) = Real.log (Real.exp 1 * Q.card) := by
        rw [Real.log_mul (Real.exp_pos 1).ne' hcard_pos.ne', Real.log_exp]
      have h2 : Real.exp 1 * Q.card ≤ (Real.exp 1 + ∑ t : Fin r, x t) ^ 2 := by
        rw [← hcard_eq]; nlinarith [Real.exp_pos 1]
      have h3 : Real.log ((Real.exp 1 + ∑ t : Fin r, x t) ^ 2) =
          2 * Real.log (Real.exp 1 + ∑ t : Fin r, x t) := by
        rw [Real.log_pow]; norm_num
      rw [h1, ← h3]
      exact Real.log_le_log (by positivity) h2
    have hsup_le : (Finset.univ.sup' Finset.univ_nonempty fun i : Q ↦ ‖WithLp.toLp 2 (v i.1)‖) ≤
        Finset.univ.sup' Finset.univ_nonempty fun t : Fin r ↦ x t * a t := by
      refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      have hx1 : x i.1 = 1 := (Finset.mem_filter.mp i.2).2
      have hval : ‖WithLp.toLp 2 (v i.1)‖ = x i.1 * a i.1 := by rw [hx1, one_mul]
      rw [hval]
      exact Finset.le_sup' (fun t : Fin r ↦ x t * a t) (Finset.mem_univ i.1)
    let i₀ : Q := ⟨hQ.choose, hQ.choose_spec⟩
    have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
        fun i : Q ↦ ‖WithLp.toLp 2 (v i.1)‖ :=
      le_trans (norm_nonneg _)
        (Finset.le_sup' (fun i : Q ↦ ‖WithLp.toLp 2 (v i.1)‖) (Finset.mem_univ i₀))
    have hconst_le : 64 * Real.sqrt (1 + Real.log (Q.card : ℝ)) ≤
        256 * Real.sqrt (Real.log (Real.exp 1 + ∑ t : Fin r, x t)) := by
      have hsq1 : Real.sqrt (1 + Real.log (Q.card : ℝ)) ≤
          Real.sqrt 2 * Real.sqrt (Real.log (Real.exp 1 + ∑ t : Fin r, x t)) :=
        (Real.sqrt_le_sqrt hlog_le).trans_eq (Real.sqrt_mul zero_le_two _)
      have hrt2 : Real.sqrt 2 ≤ 4 := by
        rw [show (4 : ℝ) = Real.sqrt 16 by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg (Real.log (Real.exp 1 + ∑ t : Fin r, x t))]
    have htot : (𝔼 ε₁ : Q → ℤˣ, ‖∑ i : Q, (ε₁ i : ℝ) • vecMulVec (v i.1) (v i.1)‖) ≤
        256 * (Real.sqrt (Real.log (Real.exp 1 + ∑ t : Fin r, x t)) *
          (Finset.univ.sup' Finset.univ_nonempty fun t : Fin r ↦ x t * a t) *
          Real.sqrt ‖∑ t : Fin r, x t • vecMulVec (v t) (v t)‖) := by
      refine hkh.trans ?_
      have hmul1 : 64 * Real.sqrt (1 + Real.log (Q.card : ℝ)) *
          (Finset.univ.sup' Finset.univ_nonempty fun i : Q ↦ ‖WithLp.toLp 2 (v i.1)‖) ≤
          256 * Real.sqrt (Real.log (Real.exp 1 + ∑ t : Fin r, x t)) *
            (Finset.univ.sup' Finset.univ_nonempty fun t : Fin r ↦ x t * a t) :=
        mul_le_mul hconst_le hsup_le hsup_nn
          (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      exact (mul_le_mul_of_nonneg_right hmul1 (Real.sqrt_nonneg _)).trans_eq (by ring)
    have h16 : (16 : ℝ) = Real.sqrt 256 := by
      rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h16, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt htot
  · rw [Finset.not_nonempty_iff_eq_empty] at hQ
    have hx0 (t : Fin r) : x t = 0 := (hx t).resolve_right fun h1 ↦ by
      have : t ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ t, h1⟩
      rw [hQ] at this; exact Finset.notMem_empty t this
    have hlhs : (𝔼 ε : Fin r → ℤˣ,
        ‖∑ t : Fin r, (ε t : ℝ) • (x t • vecMulVec (v t) (v t))‖) = 0 := by
      simp [hx0]
    rw [hlhs, Real.sqrt_zero]
    positivity

/-- Core product-measure self-bounding spectral decay inequality for sorted vectors `v`. -/
private lemma pi_bernoulli_rademacher_sqrt_le {m : Type*} [Fintype m] [DecidableEq m]
    {r : ℕ} [NeZero r] (v : Fin r → m → ℝ)
    (ha_anti : Antitone (fun t : Fin r ↦ ‖WithLp.toLp 2 (v t)‖))
    (ν : Fin r → Measure ℝ) [∀ t, IsProbabilityMeasure (ν t)]
    (hx_01 : ∀ᵐ x ∂(Measure.pi ν), ∀ t : Fin r, x t = 0 ∨ x t = 1)
    (hM_meas : Measurable (fun x : Fin r → ℝ ↦
      Real.sqrt ‖∑ t : Fin r, x t • vecMulVec (v t) (v t)‖))
    (hM_int : Integrable (fun x : Fin r → ℝ ↦
      Real.sqrt ‖∑ t : Fin r, x t • vecMulVec (v t) (v t)‖) (Measure.pi ν)) :
    let piM := Measure.pi ν
    let a : Fin r → ℝ := fun t ↦ ‖WithLp.toLp 2 (v t)‖
    let U : (Fin r → ℝ) → ℝ := fun x ↦
      Real.sqrt (Real.log (Real.exp 1 + ∑ t : Fin r, x t)) *
        (Finset.univ.sup' Finset.univ_nonempty fun t : Fin r ↦ x t * a t)
    let E : ℝ := ∫ x, Real.sqrt ‖∑ t : Fin r, x t • vecMulVec (v t) (v t)‖ ∂piM
    ∫ x : Fin r → ℝ,
        Real.sqrt (𝔼 ε : Fin r → ℤˣ,
          ‖∑ t : Fin r, (ε t : ℝ) • (x t • vecMulVec (v t) (v t))‖) ∂piM ≤
      16 * (Real.sqrt (∫ x, U x ∂piM) * Real.sqrt E) := by
  intro piM a U E
  let M : (Fin r → ℝ) → Matrix m m ℝ := fun x ↦ ∑ t : Fin r, x t • vecMulVec (v t) (v t)
  let Bsum : ℝ := ∑ t : Fin r, ‖vecMulVec (v t) (v t)‖
  have ha_nn (t : Fin r) : 0 ≤ a t := norm_nonneg _
  have hU_bdd_ae : ∀ᵐ x ∂piM, 0 ≤ U x ∧ U x ≤ Real.sqrt (Real.log (Real.exp 1 + r)) * a 0 := by
    filter_upwards [hx_01] with x hx
    have hsum_nn : 0 ≤ ∑ t : Fin r, x t :=
      Finset.sum_nonneg fun t _ ↦ by rcases hx t with h | h <;> linarith
    have hsum_le : ∑ t : Fin r, x t ≤ r := by
      calc ∑ t : Fin r, x t ≤ ∑ _t : Fin r, (1 : ℝ) :=
            Finset.sum_le_sum fun t _ ↦ by rcases hx t with h | h <;> linarith
        _ = r := by simp
    have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun t : Fin r ↦ x t * a t :=
      le_trans (mul_nonneg (by rcases hx 0 with h | h <;> linarith) (ha_nn 0))
        (Finset.le_sup' (fun t : Fin r ↦ x t * a t) (Finset.mem_univ 0))
    have hsup_le : (Finset.univ.sup' Finset.univ_nonempty fun t : Fin r ↦ x t * a t) ≤ a 0 :=
      Finset.sup'_le Finset.univ_nonempty _ fun t _ ↦ by
        have ht0 : a t ≤ a 0 := ha_anti (Fin.zero_le t)
        rcases hx t with h | h
        · rw [h, zero_mul]; exact ha_nn 0
        · rw [h, one_mul]; exact ht0
    exact ⟨mul_nonneg (Real.sqrt_nonneg _) hsup_nn,
      mul_le_mul (Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by linarith)))
        hsup_le hsup_nn (Real.sqrt_nonneg _)⟩
  have hU_meas : Measurable U :=
    (Real.continuous_sqrt.measurable.comp (Real.measurable_log.comp
      ((Finset.measurable_sum _ fun t _ ↦ measurable_pi_apply t).const_add (Real.exp 1)))).mul
      (measurable_sup'_sp Finset.univ Finset.univ_nonempty fun t _ ↦ by fun_prop)
  have hU_int : Integrable U piM := by
    refine Integrable.of_bound hU_meas.aestronglyMeasurable
      (Real.sqrt (Real.log (Real.exp 1 + r)) * a 0) ?_
    filter_upwards [hU_bdd_ae] with x ⟨h0, h1⟩
    rwa [Real.norm_of_nonneg h0]
  have hUV_int : Integrable (fun x : Fin r → ℝ ↦ Real.sqrt (U x * Real.sqrt ‖M x‖)) piM := by
    have hm : Measurable (fun x : Fin r → ℝ ↦ Real.sqrt (U x * Real.sqrt ‖M x‖)) :=
      Real.continuous_sqrt.measurable.comp (hU_meas.mul hM_meas)
    refine Integrable.of_bound hm.aestronglyMeasurable
      (Real.sqrt (Real.sqrt (Real.log (Real.exp 1 + r)) * a 0 * Real.sqrt Bsum)) ?_
    filter_upwards [hx_01, hU_bdd_ae] with x hx ⟨_, hU1⟩
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt (mul_le_mul hU1 ?_ (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (ha_nn 0)))
    refine Real.sqrt_le_sqrt ((norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_))
    rw [norm_smul, Real.norm_eq_abs]
    have hxt : |x t| ≤ 1 := by rcases hx t with h | h <;> norm_num [h]
    exact mul_le_of_le_one_left (norm_nonneg _) hxt
  have hstep3 : ∫ x : Fin r → ℝ,
        Real.sqrt (𝔼 ε : Fin r → ℤˣ,
          ‖∑ t : Fin r, (ε t : ℝ) • (x t • vecMulVec (v t) (v t))‖) ∂piM ≤
      16 * (Real.sqrt (∫ x, U x ∂piM) * Real.sqrt E) := by
    have hrad_int : Integrable (fun x : Fin r → ℝ ↦
        Real.sqrt (𝔼 ε : Fin r → ℤˣ,
          ‖∑ t : Fin r, (ε t : ℝ) • (x t • vecMulVec (v t) (v t))‖)) piM := by
      have hm : Measurable (fun x : Fin r → ℝ ↦
          Real.sqrt (𝔼 ε : Fin r → ℤˣ,
            ‖∑ t : Fin r, (ε t : ℝ) • (x t • vecMulVec (v t) (v t))‖)) := by
        simp only [Fintype.expect_eq_sum_div_card]; fun_prop
      refine Integrable.of_bound hm.aestronglyMeasurable (Real.sqrt Bsum) ?_
      filter_upwards [hx_01] with x hx
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      have hc := Finset.expect_const (ι := Fin r → ℤˣ) Finset.univ_nonempty Bsum
      rw [← hc]
      refine Finset.expect_le_expect fun ε _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have heps : |(ε t : ℝ)| = 1 := by rcases Int.units_eq_one_or (ε t) with h | h <;> simp [h]
      have hxt : |x t| ≤ 1 := by rcases hx t with h | h <;> norm_num [h]
      rw [heps, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hxt
    have hpt : ∀ᵐ x ∂piM, Real.sqrt (𝔼 ε : Fin r → ℤˣ,
          ‖∑ t : Fin r, (ε t : ℝ) • (x t • vecMulVec (v t) (v t))‖) ≤
        16 * Real.sqrt (U x * Real.sqrt ‖M x‖) := by
      filter_upwards [hx_01] with x hx
      exact rademacher_sqrt_masked_vecMulVec_le v hx
    have hint := (integral_mono_ae hrad_int (hUV_int.const_mul 16) hpt).trans_eq
      (integral_const_mul 16 _)
    have hcs := integral_sqrt_mul_le_sp (hU_bdd_ae.mono fun _ h ↦ h.1)
      (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) hU_int hM_int hUV_int
    exact hint.trans (mul_le_mul_of_nonneg_left hcs (by norm_num))
  exact hstep3

private lemma pi_bernoulli_sqrt_psd_sum_le {m : Type*} [Fintype m] [DecidableEq m]
    {r : ℕ} [NeZero r] (v : Fin r → m → ℝ)
    (ha_anti : Antitone (fun t : Fin r ↦ ‖WithLp.toLp 2 (v t)‖))
    {δ : ℝ} (hδ_lo : 2 / (r : ℝ) < δ) (hδ_hi : δ ≤ 1)
    (ν : Fin r → Measure ℝ) [∀ t, IsProbabilityMeasure (ν t)]
    (hν_01 : ∀ t, ∀ᵐ u ∂(ν t), u = 0 ∨ u = 1)
    (hν_mean : ∀ t, ∫ u, u ∂(ν t) = δ) :
    let piM := Measure.pi ν
    let a : Fin r → ℝ := fun t ↦ ‖WithLp.toLp 2 (v t)‖
    let S₀ : Matrix m m ℝ := ∑ t : Fin r, vecMulVec (v t) (v t)
    ∫ x : Fin r → ℝ, Real.sqrt ‖∑ t : Fin r, x t • vecMulVec (v t) (v t)‖ ∂piM ≤
      32768 * (Real.sqrt δ * Real.sqrt ‖S₀‖ +
        δ * Real.sqrt (Real.log (δ * r)) *
          ∑ t ∈ Finset.univ.filter (fun t : Fin r ↦ (t : ℕ) < ⌊1 / δ⌋₊), a t) := by
  intro piM a S₀
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne r))
  have hδ0 : 0 < δ := lt_trans (by positivity) hδ_lo
  let M : (Fin r → ℝ) → Matrix m m ℝ := fun x ↦ ∑ t : Fin r, x t • vecMulVec (v t) (v t)
  set E : ℝ := ∫ x, Real.sqrt ‖M x‖ ∂piM
  have hE_nn : 0 ≤ E := integral_nonneg fun _ ↦ Real.sqrt_nonneg _
  have hx_01 : ∀ᵐ x ∂piM, ∀ t : Fin r, x t = 0 ∨ x t = 1 :=
    ae_all_iff.mpr fun t ↦
      (measurePreserving_eval ν t).quasiMeasurePreserving.tendsto_ae.eventually (hν_01 t)
  set Bsum : ℝ := ∑ t : Fin r, ‖vecMulVec (v t) (v t)‖
  have hM_meas : Measurable (fun x : Fin r → ℝ ↦ Real.sqrt ‖M x‖) := by fun_prop
  have hM_int : Integrable (fun x : Fin r → ℝ ↦ Real.sqrt ‖M x‖) piM := by
    refine Integrable.of_bound hM_meas.aestronglyMeasurable (Real.sqrt Bsum) ?_
    filter_upwards [hx_01] with x hx
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt ((norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_))
    rw [norm_smul, Real.norm_eq_abs]
    have hxt : |x t| ≤ 1 := by rcases hx t with h | h <;> norm_num [h]
    exact mul_le_of_le_one_left (norm_nonneg _) hxt
  have hprod_int : Integrable (fun p : (Fin r → ℝ) × (Fin r → ℝ) ↦
      Real.sqrt ‖M p.1 - M p.2‖) (piM.prod piM) := by
    have hm : Measurable (fun p : (Fin r → ℝ) × (Fin r → ℝ) ↦ Real.sqrt ‖M p.1 - M p.2‖) := by
      fun_prop
    have hprod_01 : ∀ᵐ p : (Fin r → ℝ) × (Fin r → ℝ) ∂(piM.prod piM),
        (∀ t, p.1 t = 0 ∨ p.1 t = 1) ∧ (∀ t, p.2 t = 0 ∨ p.2 t = 1) :=
      Filter.Eventually.and
        ((MeasureTheory.measurePreserving_fst (μ := piM)
          (ν := piM)).quasiMeasurePreserving.tendsto_ae.eventually hx_01)
        ((MeasureTheory.measurePreserving_snd (μ := piM)
          (ν := piM)).quasiMeasurePreserving.tendsto_ae.eventually hx_01)
    refine Integrable.of_bound hm.aestronglyMeasurable (Real.sqrt Bsum) ?_
    filter_upwards [hprod_01] with p ⟨hx, hy⟩
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hdiff : M p.1 - M p.2 = ∑ t, (p.1 t - p.2 t) • vecMulVec (v t) (v t) := by
      dsimp only [M]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ (sub_smul _ _ _).symm
    rw [hdiff]
    refine Real.sqrt_le_sqrt ((norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_))
    rw [norm_smul, Real.norm_eq_abs]
    have habs : |p.1 t - p.2 t| ≤ 1 := by
      rcases hx t with h1 | h1 <;> rcases hy t with h2 | h2 <;> norm_num [h1, h2]
    exact mul_le_of_le_one_left (norm_nonneg _) habs
  have hstep1 : E ≤ Real.sqrt (2 * δ) * Real.sqrt ‖S₀‖ +
      2 * ∫ p : (Fin r → ℝ) × (Fin r → ℝ), Real.sqrt ‖M p.1 - M p.2‖ ∂(piM.prod piM) := by
    have hpt : ∀ᵐ x ∂piM, Real.sqrt ‖M x‖ ≤ Real.sqrt (2 * (δ * ‖S₀‖)) +
        2 * ∫ y, Real.sqrt ‖M x - M y‖ ∂piM := by
      filter_upwards [hx_01] with x hx
      exact sqrt_psd_le_add_two_integral_diff v hδ0 ν hν_01 hν_mean hx
    have hleft_int := Integrable.integral_prod_left hprod_int
    have hr_int : Integrable (fun x ↦ Real.sqrt (2 * (δ * ‖S₀‖)) +
        2 * ∫ y, Real.sqrt ‖M x - M y‖ ∂piM) piM :=
      (integrable_const _).add (hleft_int.const_mul 2)
    have hint := integral_mono_ae hM_int hr_int hpt
    rw [integral_add (integrable_const _) (hleft_int.const_mul 2),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      ← integral_prod _ hprod_int, ← mul_assoc, Real.sqrt_mul (by positivity)] at hint
    exact hint
  have hstep2 : ∫ p : (Fin r → ℝ) × (Fin r → ℝ), Real.sqrt ‖M p.1 - M p.2‖ ∂(piM.prod piM) ≤
      2 * ∫ x : Fin r → ℝ,
        Real.sqrt (𝔼 ε : Fin r → ℤˣ,
          ‖∑ t : Fin r, (ε t : ℝ) • (x t • vecMulVec (v t) (v t))‖) ∂piM := by
    have hdiff_eq (p : (Fin r → ℝ) × (Fin r → ℝ)) :
        M p.1 - M p.2 = ∑ t : Fin r, (p.1 t - p.2 t) • vecMulVec (v t) (v t) := by
      dsimp only [M]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ (sub_smul _ _ _).symm
    simp_rw [hdiff_eq]
    exact integral_prod_sqrt_diff_le_rademacher v ν hν_01
  let U : (Fin r → ℝ) → ℝ := fun x ↦
    Real.sqrt (Real.log (Real.exp 1 + ∑ t : Fin r, x t)) *
      (Finset.univ.sup' Finset.univ_nonempty fun t : Fin r ↦ x t * a t)
  have ha_nn (t : Fin r) : 0 ≤ a t := norm_nonneg _
  have hstep3 := pi_bernoulli_rademacher_sqrt_le v ha_anti ν hx_01 hM_meas hM_int
  have hpi_mean (t : Fin r) : ∫ x, x t ∂piM = δ := by
    have hmp := measurePreserving_eval ν t
    have h1 := integral_map (μ := piM) (measurable_pi_apply t).aemeasurable
      (f := id) aestronglyMeasurable_id
    rw [show piM.map (Function.eval t) = ν t from hmp.map_eq] at h1
    simpa [hν_mean t] using h1.symm
  have hos := bernoulli_weighted_log_max_le ha_anti ha_nn hδ_lo hδ_hi
    (iIndepFun_pi fun _ ↦ aemeasurable_id) measurable_pi_apply
    (fun t ↦ (measurePreserving_eval ν t).quasiMeasurePreserving.tendsto_ae.eventually (hν_01 t))
    hpi_mean
  set T : ℝ := δ * Real.sqrt (Real.log (δ * r)) *
    ∑ t ∈ Finset.univ.filter (fun t : Fin r ↦ (t : ℕ) < ⌊1 / δ⌋₊), a t
  have hT_nn : 0 ≤ T := mul_nonneg (mul_nonneg hδ0.le (Real.sqrt_nonneg _))
    (Finset.sum_nonneg fun t _ ↦ ha_nn t)
  have hsqrtU : Real.sqrt (∫ x, U x ∂piM) ≤ 2 * Real.sqrt T := by
    have h1 : Real.sqrt (∫ x, U x ∂piM) ≤ Real.sqrt (4 * T) :=
      Real.sqrt_le_sqrt (hos.trans_eq (by dsimp only [T]; ring))
    have h2 : Real.sqrt (4 * T) = 2 * Real.sqrt T := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    exact h1.trans_eq h2
  have hE_self : E ≤ (128 * Real.sqrt T) * Real.sqrt E +
      Real.sqrt (2 * δ) * Real.sqrt ‖S₀‖ := by
    have hcomb := mul_le_mul_of_nonneg_right hsqrtU (Real.sqrt_nonneg E)
    linarith [hstep1, hstep2, hstep3]
  have hself := self_bounding_sqrt_le hE_nn hE_self
  have ha_sq : 2 * (128 * Real.sqrt T) ^ 2 = 32768 * T := by
    rw [mul_pow, Real.sq_sqrt hT_nn]; ring
  have hb_le : 2 * (Real.sqrt (2 * δ) * Real.sqrt ‖S₀‖) ≤
      32768 * (Real.sqrt δ * Real.sqrt ‖S₀‖) := by
    rw [Real.sqrt_mul zero_le_two]
    have hrt2 : Real.sqrt 2 ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith [mul_nonneg (Real.sqrt_nonneg δ) (Real.sqrt_nonneg ‖S₀‖)]
  linarith

end SpectralDecayHelpers

/-! ### 4. Main Spectral-Norm Submatrix Decay Theorems -/

section MainSpectralDecay

/-- **Spectral-norm decay of random column-masked matrices.** For `q ∈ (2, |n|]` and mutually
independent `Bernoulli(q / |n|)` indicators `ξ : n → Ω → ℝ`,
`∫ ω, ‖A * diagonal (fun j ↦ ξ j ω)‖_2 ∂μ ≤
  32768 * (√(q / |n|) ‖A‖_2 + √(log q) A.topColAvgNorm ⌊|n| / q⌋₊)`. -/
theorem expected_mul_diag_l2OpNorm_le {m n Ω : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix m n ℝ)
    {q : ℝ} (hq_lo : 2 < q) (hq_hi : q ≤ Fintype.card n)
    {ξ : n → Ω → ℝ} (hξ_ind : iIndepFun ξ μ) (hξ_meas : ∀ j, Measurable (ξ j))
    (hξ_01 : ∀ j, ∀ᵐ ω ∂μ, ξ j ω = 0 ∨ ξ j ω = 1)
    (hξ_mean : ∀ j, ∫ ω, ξ j ω ∂μ = q / (Fintype.card n : ℝ)) :
    ∫ ω, ‖A * diagonal (fun j ↦ ξ j ω)‖ ∂μ ≤
      32768 * (Real.sqrt (q / (Fintype.card n : ℝ)) * ‖A‖ +
        Real.sqrt (Real.log q) * A.topColAvgNorm ⌊(Fintype.card n : ℝ) / q⌋₊) := by
  classical
  let r : ℕ := Fintype.card n
  have hn : 3 ≤ r := by
    have hlt : (2 : ℝ) < (r : ℝ) := hq_lo.trans_le hq_hi
    have hlt_nat : 2 < r := by exact_mod_cast hlt
    omega
  have hne_r : NeZero r := ⟨by omega⟩
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  set δ : ℝ := q / (r : ℝ)
  have hδ_lo : 2 / (r : ℝ) < δ := (div_lt_div_iff_of_pos_right hr_pos).mpr hq_lo
  have hδ_hi : δ ≤ 1 := (div_le_one hr_pos).mpr hq_hi
  have hδ0 : 0 < δ := lt_trans (by positivity) hδ_lo
  have hδr : δ * (r : ℝ) = q := div_mul_cancel₀ q hr_pos.ne'
  obtain ⟨σ, hσ⟩ := A.exists_equiv_sortedColNorms
  let v : Fin r → m → ℝ := fun t i ↦ A i (σ t)
  have ha_eq : (fun t : Fin r ↦ ‖WithLp.toLp 2 (v t)‖) = A.sortedColNorms := by
    ext t; rw [hσ t, colEuclideanNorm_def]
  have ha_anti : Antitone (fun t : Fin r ↦ ‖WithLp.toLp 2 (v t)‖) := by
    rw [ha_eq]; exact A.sortedColNorms_antitone
  let η : Fin r → Ω → ℝ := fun t ω ↦ ξ (σ t) ω
  have hη_ind : iIndepFun η μ := hξ_ind.precomp σ.injective
  have hη_meas (t : Fin r) : Measurable (η t) := hξ_meas (σ t)
  have hη_01 (t : Fin r) : ∀ᵐ ω ∂μ, η t ω = 0 ∨ η t ω = 1 := hξ_01 (σ t)
  let ν : Fin r → Measure ℝ := fun t ↦ μ.map (η t)
  have hν_prob : ∀ t, IsProbabilityMeasure (ν t) := fun t ↦
    (Measure.isProbabilityMeasure_map_iff (hη_meas t).aemeasurable).mpr inferInstance
  let piM : Measure (Fin r → ℝ) := Measure.pi ν
  have hvec_m : Measurable (fun ω (t : Fin r) ↦ η t ω) := measurable_pi_iff.mpr hη_meas
  have hmap : μ.map (fun ω (t : Fin r) ↦ η t ω) = piM :=
    hη_ind.map_fun_eq_pi_map fun t ↦ (hη_meas t).aemeasurable
  have hν_01 (t : Fin r) : ∀ᵐ u ∂(ν t), u = 0 ∨ u = 1 := by
    have hms : MeasurableSet {u : ℝ | u = 0 ∨ u = 1} :=
      (measurableSet_singleton 0).union (measurableSet_singleton 1)
    rw [ae_map_iff (hη_meas t).aemeasurable hms]
    exact hη_01 t
  have hν_mean (t : Fin r) : ∫ u, u ∂(ν t) = δ := by
    dsimp only [ν]
    have h1 := integral_map (μ := μ) (hη_meas t).aemeasurable (f := fun u : ℝ ↦ u)
      aestronglyMeasurable_id
    exact h1.trans (hξ_mean (σ t))
  let M : (Fin r → ℝ) → Matrix m m ℝ := fun x ↦ ∑ t : Fin r, x t • vecMulVec (v t) (v t)
  let S₀ : Matrix m m ℝ := ∑ t : Fin r, vecMulVec (v t) (v t)
  have hS₀_eq : S₀ = A * Aᵀ := by
    refine Matrix.ext fun i₁ i₂ ↦ ?_
    simp only [S₀, Matrix.sum_apply, vecMulVec_apply, Matrix.mul_apply, transpose_apply]
    exact σ.sum_comp (fun j ↦ A i₁ j * A i₂ j)
  have hS₀_sqrt : Real.sqrt ‖S₀‖ = ‖A‖ := by
    rw [hS₀_eq, l2OpNorm_mul_transpose_self_sp A, Real.sqrt_sq (norm_nonneg A)]
  have hnorm_mask (ω : Ω) (hω : ∀ t : Fin r, η t ω = 0 ∨ η t ω = 1) :
      ‖A * diagonal (fun j ↦ ξ j ω)‖ = Real.sqrt ‖M (fun t ↦ η t ω)‖ := by
    let C := A * diagonal (fun j ↦ ξ j ω)
    have hC_entry (i : m) (j : n) : C i j = A i j * ξ j ω := by
      dsimp only [C]
      rw [Matrix.mul_apply, Finset.sum_eq_single j
        (fun k _ hkj ↦ by simp [diagonal_apply_ne _ hkj])
        (fun hj ↦ absurd (Finset.mem_univ j) hj), diagonal_apply_eq]
    have hsq_eq : C * Cᵀ = M (fun t ↦ η t ω) := by
      refine Matrix.ext fun i₁ i₂ ↦ ?_
      simp only [Matrix.mul_apply, transpose_apply, hC_entry, M, Matrix.sum_apply,
        Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
      rw [← σ.sum_comp (fun j ↦ (A i₁ j * ξ j ω) * (A i₂ j * ξ j ω))]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hidem : ξ (σ t) ω * ξ (σ t) ω = η t ω := by
        change η t ω * η t ω = η t ω
        rcases hω t with h | h <;> norm_num [h]
      calc (A i₁ (σ t) * ξ (σ t) ω) * (A i₂ (σ t) * ξ (σ t) ω)
          = (ξ (σ t) ω * ξ (σ t) ω) * (A i₁ (σ t) * A i₂ (σ t)) := by ring
        _ = η t ω * (v t i₁ * v t i₂) := by rw [hidem]
    have hC_sq : ‖C‖ ^ 2 = ‖M (fun t ↦ η t ω)‖ := by
      rw [← l2OpNorm_mul_transpose_self_sp C, hsq_eq]
    rw [← hC_sq, Real.sqrt_sq (norm_nonneg C)]
  have hM_meas : Measurable (fun x : Fin r → ℝ ↦ Real.sqrt ‖M x‖) := by fun_prop
  have hE_eq : ∫ ω, ‖A * diagonal (fun j ↦ ξ j ω)‖ ∂μ = ∫ x, Real.sqrt ‖M x‖ ∂piM := by
    have hcongr : (fun ω ↦ ‖A * diagonal (fun j ↦ ξ j ω)‖) =ᵐ[μ]
        fun ω ↦ Real.sqrt ‖M (fun t ↦ η t ω)‖ := by
      filter_upwards [ae_all_iff.mpr hη_01] with ω hω
      exact hnorm_mask ω hω
    rw [integral_congr_ae hcongr, ← hmap,
      integral_map hvec_m.aemeasurable hM_meas.aestronglyMeasurable]
  rw [hE_eq]
  have hcore := pi_bernoulli_sqrt_psd_sum_le v ha_anti hδ_lo hδ_hi ν hν_01 hν_mean
  dsimp only at hcore
  have hinv_eq : 1 / δ = (r : ℝ) / q := one_div_div q (r : ℝ)
  set k : ℕ := ⌊(r : ℝ) / q⌋₊
  have hk_ge1 : 1 ≤ k :=
    (Nat.le_floor_iff (by positivity)).mpr (by simpa using (one_le_div (by linarith)).mpr hq_hi)
  rw [hS₀_sqrt, hδr, hinv_eq, ha_eq, A.sum_sortedColNorms_lt_eq_mul_topColAvgNorm hk_ge1] at hcore
  refine hcore.trans ?_
  have hkδ : δ * (k : ℝ) ≤ 1 := by
    have hk_le : (k : ℝ) ≤ (r : ℝ) / q := Nat.floor_le (by positivity)
    calc δ * (k : ℝ) ≤ (q / (r : ℝ)) * ((r : ℝ) / q) :=
          mul_le_mul_of_nonneg_left hk_le hδ0.le
      _ = 1 := by field_simp [hr_pos.ne', (show q ≠ 0 by linarith)]
  have hterm : δ * Real.sqrt (Real.log q) * ((k : ℝ) * A.topColAvgNorm k) ≤
      Real.sqrt (Real.log q) * A.topColAvgNorm k := by
    calc δ * Real.sqrt (Real.log q) * ((k : ℝ) * A.topColAvgNorm k)
        = (δ * (k : ℝ)) * (Real.sqrt (Real.log q) * A.topColAvgNorm k) := by ring
      _ ≤ 1 * (Real.sqrt (Real.log q) * A.topColAvgNorm k) :=
          mul_le_mul_of_nonneg_right hkδ
            (mul_nonneg (Real.sqrt_nonneg _) (A.topColAvgNorm_nonneg k))
      _ = Real.sqrt (Real.log q) * A.topColAvgNorm k := one_mul _
  linarith

/-- **Spectral-norm decay of random row-masked matrices.** Dual of
`Matrix.expected_mul_diag_l2OpNorm_le` for left-multiplying by `diagonal (fun i ↦ ξ i ω)`,
governed by `Aᵀ.topColAvgNorm ⌊|m| / q⌋₊` (the average of the `k` largest row lengths of `A`). -/
theorem expected_diag_mul_l2OpNorm_le {m n Ω : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix m n ℝ)
    {q : ℝ} (hq_lo : 2 < q) (hq_hi : q ≤ Fintype.card m)
    {ξ : m → Ω → ℝ} (hξ_ind : iIndepFun ξ μ) (hξ_meas : ∀ i, Measurable (ξ i))
    (hξ_01 : ∀ i, ∀ᵐ ω ∂μ, ξ i ω = 0 ∨ ξ i ω = 1)
    (hξ_mean : ∀ i, ∫ ω, ξ i ω ∂μ = q / (Fintype.card m : ℝ)) :
    ∫ ω, ‖diagonal (fun i ↦ ξ i ω) * A‖ ∂μ ≤
      32768 * (Real.sqrt (q / (Fintype.card m : ℝ)) * ‖A‖ +
        Real.sqrt (Real.log q) * Aᵀ.topColAvgNorm ⌊(Fintype.card m : ℝ) / q⌋₊) := by
  have hnorm_eq (ω : Ω) :
      ‖diagonal (fun i ↦ ξ i ω) * A‖ = ‖Aᵀ * diagonal (fun i ↦ ξ i ω)‖ := by
    have ht : (diagonal (fun i ↦ ξ i ω) * A)ᵀ = Aᵀ * diagonal (fun i ↦ ξ i ω) := by
      rw [transpose_mul, diagonal_transpose]
    rw [← ht]
    symm
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      l2_opNorm_conjTranspose (diagonal (fun i ↦ ξ i ω) * A)
  have hAt : ‖Aᵀ‖ = ‖A‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose A
  simp_rw [hnorm_eq]
  rw [← hAt]
  exact expected_mul_diag_l2OpNorm_le Aᵀ hq_lo hq_hi hξ_ind hξ_meas hξ_01 hξ_mean

/-- **Spectral-norm decay of random column submatrices.** Finset formulation of
`Matrix.expected_mul_diag_l2OpNorm_le` for `A.submatrix id (fun j : Q ω ↦ (j : n))`. -/
theorem expected_colSubmatrix_l2OpNorm_le {m n Ω : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix m n ℝ)
    {q : ℝ} (hq_lo : 2 < q) (hq_hi : q ≤ Fintype.card n)
    {Q : Ω → Finset n}
    (hQ_ind : iIndepFun (fun j ω ↦ if j ∈ Q ω then (1 : ℝ) else 0) μ)
    (hQ_meas : ∀ j, Measurable (fun ω ↦ if j ∈ Q ω then (1 : ℝ) else 0))
    (hQ_mean : ∀ j, ∫ ω, (if j ∈ Q ω then (1 : ℝ) else 0) ∂μ = q / (Fintype.card n : ℝ)) :
    ∫ ω, ‖A.submatrix id (fun j : Q ω ↦ (j : n))‖ ∂μ ≤
      32768 * (Real.sqrt (q / (Fintype.card n : ℝ)) * ‖A‖ +
        Real.sqrt (Real.log q) * A.topColAvgNorm ⌊(Fintype.card n : ℝ) / q⌋₊) := by
  simp_rw [l2OpNorm_colSubmatrix_eq_mul_diagonal]
  have h01 (j : n) : ∀ᵐ ω ∂μ, (if j ∈ Q ω then (1 : ℝ) else 0) = 0 ∨
      (if j ∈ Q ω then (1 : ℝ) else 0) = 1 :=
    Filter.Eventually.of_forall fun ω ↦ by split_ifs <;> simp
  exact expected_mul_diag_l2OpNorm_le A hq_lo hq_hi hQ_ind hQ_meas h01 hQ_mean

/-- **Spectral-norm decay of random row submatrices.** Finset formulation of
`Matrix.expected_diag_mul_l2OpNorm_le` for `A.submatrix (fun i : Q ω ↦ (i : m)) id`. -/
theorem expected_rowSubmatrix_l2OpNorm_le {m n Ω : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix m n ℝ)
    {q : ℝ} (hq_lo : 2 < q) (hq_hi : q ≤ Fintype.card m)
    {Q : Ω → Finset m}
    (hQ_ind : iIndepFun (fun i ω ↦ if i ∈ Q ω then (1 : ℝ) else 0) μ)
    (hQ_meas : ∀ i, Measurable (fun ω ↦ if i ∈ Q ω then (1 : ℝ) else 0))
    (hQ_mean : ∀ i, ∫ ω, (if i ∈ Q ω then (1 : ℝ) else 0) ∂μ = q / (Fintype.card m : ℝ)) :
    ∫ ω, ‖A.submatrix (fun i : Q ω ↦ (i : m)) id‖ ∂μ ≤
      32768 * (Real.sqrt (q / (Fintype.card m : ℝ)) * ‖A‖ +
        Real.sqrt (Real.log q) * Aᵀ.topColAvgNorm ⌊(Fintype.card m : ℝ) / q⌋₊) := by
  simp_rw [l2OpNorm_rowSubmatrix_eq_diagonal_mul]
  have h01 (i : m) : ∀ᵐ ω ∂μ, (if i ∈ Q ω then (1 : ℝ) else 0) = 0 ∨
      (if i ∈ Q ω then (1 : ℝ) else 0) = 1 :=
    Filter.Eventually.of_forall fun ω ↦ by split_ifs <;> simp
  exact expected_diag_mul_l2OpNorm_le A hq_lo hq_hi hQ_ind hQ_meas h01 hQ_mean

/-- Concrete non-vacuity witness on nontrivial `Matrix (Fin 3) (Fin 3) ℝ` verifying positive
operator norm, positive top column-length average, and both column and row submatrix spectral-norm
decay bounds at `q = 3`. -/
theorem exists_submatrix_spectral_decay_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (μ : Measure (Fin 3 → Bool))
      (Q : (Fin 3 → Bool) → Finset (Fin 3)),
      Nontrivial (Matrix (Fin 3) (Fin 3) ℝ) ∧
      IsProbabilityMeasure μ ∧
      0 < ‖A‖ ∧
      0 < A.topColAvgNorm 1 ∧
      ∫ ω, ‖A.submatrix id (fun j : Q ω ↦ (j : Fin 3))‖ ∂μ ≤
        32768 * (‖A‖ + Real.sqrt (Real.log 3) * A.topColAvgNorm 1) ∧
      ∫ ω, ‖A.submatrix (fun i : Q ω ↦ (i : Fin 3)) id‖ ∂μ ≤
        32768 * (‖A‖ + Real.sqrt (Real.log 3) * Aᵀ.topColAvgNorm 1) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := 1
  let μ : Measure (Fin 3 → Bool) := Measure.pi fun _ ↦ Measure.dirac true
  let Q : (Fin 3 → Bool) → Finset (Fin 3) := fun ω ↦ Finset.univ.filter fun i ↦ ω i = true
  have hA_norm : ‖A‖ = 1 := by
    apply le_antisymm l2_opNorm_one_le
    have h1 := (PosDef.one (n := Fin 3) (R := ℝ)).posSemidef.lambdaMax_eq_norm
    rw [lambdaMax_one] at h1
    linarith
  have hcol1 (j : Fin 3) : A.colEuclideanNorm j = 1 := by
    have hsq := A.colEuclideanNorm_sq j
    have hnn := A.colEuclideanNorm_nonneg j
    have h1 : ∑ i : Fin 3, A i j ^ 2 = 1 := by
      fin_cases j <;> simp [A, Fin.sum_univ_three]
    rw [h1] at hsq
    nlinarith
  have hsort1 (t : Fin (Fintype.card (Fin 3))) : A.sortedColNorms t = 1 := by
    obtain ⟨σ, hσ⟩ := A.exists_equiv_sortedColNorms
    rw [hσ t, hcol1]
  have htop1 : A.topColAvgNorm 1 = 1 := by
    rw [A.topColAvgNorm_def, ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero]
    have hf : (Finset.univ.filter fun t : Fin (Fintype.card (Fin 3)) ↦ (t : ℕ) < 1) =
        {⟨0, by simp⟩} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hf, Finset.sum_singleton, hsort1]
    norm_num
  have hQ_ind : iIndepFun (fun i ω ↦ if i ∈ Q ω then (1 : ℝ) else 0) μ := by
    have heq : (fun i (ω : Fin 3 → Bool) ↦ if i ∈ Q ω then (1 : ℝ) else 0) =
        fun i (ω : Fin 3 → Bool) ↦ (fun b : Bool ↦ if b = true then (1 : ℝ) else 0) (ω i) := by
      ext i ω; simp [Q]
    rw [heq]
    exact (iIndepFun_pi fun _ ↦ aemeasurable_id).comp _
      (fun _ ↦ Measurable.ite (measurableSet_singleton true) measurable_const measurable_const)
  have hQ_meas (i : Fin 3) : Measurable (fun ω ↦ if i ∈ Q ω then (1 : ℝ) else 0) := by
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
      measurable_const measurable_const
  have hQ_mean (i : Fin 3) :
      ∫ ω, (if i ∈ Q ω then (1 : ℝ) else 0) ∂μ = (3 : ℝ) / (Fintype.card (Fin 3) : ℝ) := by
    have hmp := measurePreserving_eval (fun _ : Fin 3 ↦ Measure.dirac true) i
    have h1 := integral_map (μ := μ) (measurable_pi_apply i).aemeasurable
      (f := fun b : Bool ↦ if b = true then (1 : ℝ) else 0)
      (Measurable.ite (measurableSet_singleton true)
        measurable_const measurable_const).aestronglyMeasurable
    rw [show μ.map (Function.eval i) = Measure.dirac true from hmp.map_eq, integral_dirac] at h1
    simpa [Q] using h1.symm
  have hc := expected_colSubmatrix_l2OpNorm_le A (q := 3) (by norm_num) (by simp)
    hQ_ind hQ_meas hQ_mean
  have hr := expected_rowSubmatrix_l2OpNorm_le A (q := 3) (by norm_num) (by simp)
    hQ_ind hQ_meas hQ_mean
  have hfl : ⌊((Fintype.card (Fin 3) : ℕ) : ℝ) / 3⌋₊ = 1 := by simp
  have hdiv : (3 : ℝ) / (Fintype.card (Fin 3) : ℝ) = 1 := by simp
  rw [hfl, hdiv, Real.sqrt_one, one_mul] at hc hr
  exact ⟨A, μ, Q, inferInstance, inferInstance, by linarith, by linarith, hc, hr⟩

end MainSpectralDecay

end Matrix

end
