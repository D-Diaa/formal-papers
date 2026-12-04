module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.Matrix.Normed

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Stable Rank (Numerical Effective Rank) of Real Matrices

This module defines and develops the stable rank (numerical effective rank)
$$\mathrm{sr}(A) = \frac{\|A\|_F^2}{\|A\|_2^2} = \frac{\sum_i \sigma_i(A)^2}{\sigma_1(A)^2}$$
for finite real rectangular matrices `A : Matrix m n ℝ` (returning `0` when `A = 0`).

## Main declarations

* `Matrix.stableRank`, `Matrix.stableRank_def`, `Matrix.stableRank_zero`,
  `Matrix.stableRank_nonneg`, `Matrix.stableRank_eq_zero_iff`, `Matrix.stableRank_neg`,
  `Matrix.stableRank_smul`, `Matrix.stableRank_transpose`: definition and basic algebraic and
  invariance properties.
* `Matrix.stableRank_eq_sum_sq_singularValues_div`,
  `Matrix.stableRank_eq_trace_transpose_mul_div_spectralNorm_sq`: singular-value and Gram-trace
  characterizations.
* `Matrix.one_le_stableRank`, `Matrix.stableRank_le_rank`,
  `Matrix.stableRank_eq_one_of_rank_eq_one`, `Matrix.stableRank_le_card_rows`,
  `Matrix.stableRank_le_card_cols`, `Matrix.stableRank_one`: sharp spectral and rank bounds.
* `Matrix.stableRank_harmonic_lower_bound_of_inner_nonneg`, `Matrix.stableRank_add_le_of_bounds`,
  `Matrix.stableRank_witness_fin_two_three`: two-matrix sum stable-rank bounds and non-vacuity
  witnesses.
-/

public section

namespace Matrix

open scoped Matrix.Norms.Frobenius

section Basic

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The stable rank (numerical effective rank) `‖A‖_F ^ 2 / spectralNorm A ^ 2` of a finite
real matrix `A : Matrix m n ℝ` (taking the value `0` when `A = 0` by real division convention). -/
@[expose] noncomputable def stableRank [DecidableEq n] (A : Matrix m n ℝ) : ℝ :=
  ‖A‖ ^ 2 / spectralNorm A ^ 2

/-- Definitional formula for `Matrix.stableRank`. -/
theorem stableRank_def [DecidableEq n] (A : Matrix m n ℝ) :
    stableRank A = ‖A‖ ^ 2 / spectralNorm A ^ 2 :=
  rfl

/-- The stable rank of the zero matrix is `0`. -/
@[simp, grind =]
theorem stableRank_zero [DecidableEq n] : stableRank (0 : Matrix m n ℝ) = 0 := by
  simp [stableRank_def]

/-- The stable rank of any matrix is nonnegative. -/
theorem stableRank_nonneg [DecidableEq n] (A : Matrix m n ℝ) : 0 ≤ stableRank A := by
  rw [stableRank_def]
  positivity

/-- Negation preserves `Matrix.stableRank`. -/
@[simp, grind =]
theorem stableRank_neg [DecidableEq n] (A : Matrix m n ℝ) :
    stableRank (-A) = stableRank A := by
  rw [stableRank_def, stableRank_def, norm_neg, spectralNorm_neg]

/-- Scaling a matrix by any nonzero real scalar preserves `Matrix.stableRank`. -/
theorem stableRank_smul [DecidableEq n] {c : ℝ} (hc : c ≠ 0) (A : Matrix m n ℝ) :
    stableRank (c • A) = stableRank A := by
  rw [stableRank_def, stableRank_def, norm_smul, spectralNorm_smul, Real.norm_eq_abs,
    mul_pow, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (abs_ne_zero.mpr hc))

private lemma frobenius_norm_transpose_aux (A : Matrix m n ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  rw [frobenius_norm_def, frobenius_norm_def]
  congr 1
  rw [Finset.sum_comm]
  simp [transpose_apply]

/-- Transposing a real matrix preserves `Matrix.stableRank`. -/
@[simp, grind =]
theorem stableRank_transpose [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    stableRank Aᵀ = stableRank A := by
  rw [stableRank_def, stableRank_def, frobenius_norm_transpose_aux, spectralNorm_transpose]

/-- For a nonzero matrix `A`, `1 ≤ stableRank A`. -/
theorem one_le_stableRank [DecidableEq n] {A : Matrix m n ℝ} (hA : A ≠ 0) :
    1 ≤ stableRank A := by
  have hsp : 0 < spectralNorm A :=
    (spectralNorm_nonneg A).lt_of_ne' (mt (spectralNorm_eq_zero_iff A).mp hA)
  have hsp2 : 0 < spectralNorm A ^ 2 := sq_pos_of_pos hsp
  rw [stableRank_def, one_le_div hsp2]
  exact pow_le_pow_left₀ (spectralNorm_nonneg A) (spectralNorm_le_frobenius_norm A) 2

/-- `Matrix.stableRank A = 0` if and only if `A = 0`. -/
theorem stableRank_eq_zero_iff [DecidableEq n] (A : Matrix m n ℝ) :
    stableRank A = 0 ↔ A = 0 := by
  constructor
  · intro h
    by_contra hne
    have h1 := one_le_stableRank hne
    linarith
  · intro h
    subst h
    exact stableRank_zero

/-- Singular-value formula for `Matrix.stableRank`: `(∑ i, σ_i(A)^2) / σ_0(A)^2`. -/
theorem stableRank_eq_sum_sq_singularValues_div [DecidableEq n] (A : Matrix m n ℝ) :
    stableRank A =
      (∑ i : Fin (Fintype.card n), A.singularValue i.1 ^ 2) / A.singularValue 0 ^ 2 := by
  rw [stableRank_def, singularValue_zero_eq_spectralNorm]
  congr 1
  simpa only [singularValue_def] using frobenius_norm_sq_eq_sum_sq_singularValues A

/-- Gram-trace characterization of `Matrix.stableRank`: `(Aᵀ * A).trace / spectralNorm A ^ 2`. -/
theorem stableRank_eq_trace_transpose_mul_div_spectralNorm_sq [DecidableEq n] (A : Matrix m n ℝ) :
    stableRank A = (Aᵀ * A).trace / spectralNorm A ^ 2 := by
  rw [stableRank_def, frobenius_norm_sq_eq_trace_transpose_mul_self]

/-- The stable rank of any matrix is bounded above by its algebraic rank:
`stableRank A ≤ (A.rank : ℝ)`. -/
theorem stableRank_le_rank [DecidableEq n] (A : Matrix m n ℝ) :
    stableRank A ≤ (A.rank : ℝ) := by
  by_cases hA : A = 0
  · subst hA
    simp
  have hsp_pos : 0 < spectralNorm A :=
    (spectralNorm_nonneg A).lt_of_ne' (mt (spectralNorm_eq_zero_iff A).mp hA)
  have hsp2 : 0 < spectralNorm A ^ 2 := sq_pos_of_pos hsp_pos
  rw [stableRank_def, div_le_iff₀ hsp2, frobenius_norm_sq_eq_sum_sq_singularValues]
  let S : Finset (Fin (Fintype.card n)) :=
    Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ i.1 < A.rank)
  have hsum_eq :
      (∑ i : Fin (Fintype.card n), A.toEuclideanLin.singularValues i.1 ^ 2) =
        ∑ i ∈ S, A.toEuclideanLin.singularValues i.1 ^ 2 := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_).symm
    have hge : A.rank ≤ i.1 := by simpa [S] using hi
    have h0 : A.singularValue i.1 = 0 := singularValue_eq_zero_of_rank_le hge
    simp [singularValue_def] at h0
    simp [h0]
  have hterm :
      ∀ i ∈ S, A.toEuclideanLin.singularValues i.1 ^ 2 ≤ spectralNorm A ^ 2 := by
    intro i _
    have hle : A.singularValue i.1 ≤ A.singularValue 0 :=
      singularValue_antitone A (Nat.zero_le i.1)
    rw [singularValue_zero_eq_spectralNorm, singularValue_def] at hle
    exact pow_le_pow_left₀ (A.toEuclideanLin.singularValues_nonneg i.1) hle 2
  have hcard : S.card ≤ A.rank := by
    have hinj : ∀ a ∈ S, a.1 ∈ Finset.range A.rank := fun a ha ↦
      Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
    have hle := Finset.card_le_card_of_injOn (fun a : Fin (Fintype.card n) ↦ a.1) hinj
      fun a _ b _ hab ↦ Fin.ext hab
    simpa [Finset.card_range] using hle
  calc
    (∑ i : Fin (Fintype.card n), A.toEuclideanLin.singularValues i.1 ^ 2)
        = ∑ i ∈ S, A.toEuclideanLin.singularValues i.1 ^ 2 := hsum_eq
    _ ≤ ∑ _i ∈ S, spectralNorm A ^ 2 := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * spectralNorm A ^ 2 := by simp
    _ ≤ (A.rank : ℝ) * spectralNorm A ^ 2 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hsp2.le

/-- Any matrix of algebraic rank `1` has stable rank `1`. -/
theorem stableRank_eq_one_of_rank_eq_one [DecidableEq n] {A : Matrix m n ℝ} (hr : A.rank = 1) :
    stableRank A = 1 := by
  have hA : A ≠ 0 := by
    intro h0
    subst h0
    simp at hr
  have h1 := one_le_stableRank hA
  have h2 := stableRank_le_rank A
  rw [hr, Nat.cast_one] at h2
  exact le_antisymm h2 h1

/-- The stable rank is at most the number of rows. -/
theorem stableRank_le_card_rows [DecidableEq n] (A : Matrix m n ℝ) :
    stableRank A ≤ Fintype.card m := by
  refine (stableRank_le_rank A).trans ?_
  have hle : A.rank ≤ Fintype.card m := by
    classical
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact (Submodule.finrank_le _).trans_eq (by simp)
  exact_mod_cast hle

/-- The stable rank is at most the number of columns. -/
theorem stableRank_le_card_cols [DecidableEq n] (A : Matrix m n ℝ) :
    stableRank A ≤ Fintype.card n := by
  refine (stableRank_le_rank A).trans ?_
  have hle : A.rank ≤ Fintype.card n := by
    classical
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact (LinearMap.finrank_range_le _).trans_eq (by simp)
  exact_mod_cast hle

/-- On a nonempty finite index type `n`, the stable rank of the identity matrix equals
`Fintype.card n`. -/
theorem stableRank_one [DecidableEq n] [Nonempty n] :
    stableRank (1 : Matrix n n ℝ) = Fintype.card n := by
  have hsp : spectralNorm (1 : Matrix n n ℝ) = 1 := by
    refine le_antisymm ((spectralNorm_le_iff zero_le_one).mpr fun x ↦ ?_) ?_
    · rw [one_mul]
      refine le_of_eq ?_
      congr 1
      ext i
      simp [Matrix.toEuclideanLin]
    · let i0 : n := Classical.arbitrary n
      let e0 : EuclideanSpace ℝ n := WithLp.toLp 2 (Pi.single i0 (1 : ℝ))
      have he0 : ‖e0‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        simp [e0, Pi.single_apply]
      have h1 : ‖(1 : Matrix n n ℝ).toEuclideanLin e0‖ = 1 := by
        convert he0 using 2
        ext i
        simp [Matrix.toEuclideanLin]
      have hbd := norm_toEuclideanLin_le_spectralNorm (1 : Matrix n n ℝ) e0
      rwa [h1, he0, mul_one] at hbd
  rw [stableRank_def, frobenius_norm_sq_eq_trace_transpose_mul_self, transpose_one, Matrix.mul_one,
    trace_one, hsp, one_pow, div_one]

end Basic

section TwoMatrixSum

open scoped InnerProductSpace

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Harmonic-mean lower bound for the stable rank of a Frobenius-nonnegative sum**:
if `X` and `Y` are nonzero matrices of equal Frobenius norm with `0 ≤ ⟪X, Y⟫_ℝ`, then
`2 * stableRank X * stableRank Y / (√(stableRank X) + √(stableRank Y)) ^ 2 ≤ stableRank (X + Y)`.
-/
theorem stableRank_harmonic_lower_bound_of_inner_nonneg [DecidableEq n]
    {X Y : Matrix m n ℝ} (hX : X ≠ 0) (hY : Y ≠ 0) (hfn : ‖Y‖ = ‖X‖)
    (hinner : 0 ≤ ⟪X, Y⟫_ℝ) :
    2 * stableRank X * stableRank Y /
        (Real.sqrt (stableRank X) + Real.sqrt (stableRank Y)) ^ 2 ≤
      stableRank (X + Y) := by
  have hk_pos : 0 < stableRank X := by
    have := one_le_stableRank hX
    linarith
  have hmu_pos : 0 < stableRank Y := by
    have := one_le_stableRank hY
    linarith
  have hX_sp : 0 < spectralNorm X :=
    (spectralNorm_nonneg X).lt_of_ne' (mt (spectralNorm_eq_zero_iff X).mp hX)
  have hY_sp : 0 < spectralNorm Y :=
    (spectralNorm_nonneg Y).lt_of_ne' (mt (spectralNorm_eq_zero_iff Y).mp hY)
  have hfnX : 0 < ‖X‖ := (norm_nonneg X).lt_of_ne' (by simp [hX])
  have hsum_frob : 2 * ‖X‖ ^ 2 ≤ ‖X + Y‖ ^ 2 := by
    rw [norm_add_sq_real, hfn]
    linarith
  have hsum_sp : spectralNorm (X + Y) ≤ spectralNorm X + spectralNorm Y :=
    spectralNorm_add_le X Y
  have hsp_X_eq : spectralNorm X = ‖X‖ / Real.sqrt (stableRank X) := by
    rw [stableRank_def, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq hX_sp.le]
    field_simp
  have hsp_Y_eq : spectralNorm Y = ‖X‖ / Real.sqrt (stableRank Y) := by
    rw [stableRank_def, ← hfn, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq hY_sp.le]
    field_simp
  have hdenom_pos : 0 < Real.sqrt (stableRank X) + Real.sqrt (stableRank Y) := by positivity
  have hsum_sp_sq :
      spectralNorm (X + Y) ^ 2 ≤
        (‖X‖ / Real.sqrt (stableRank X) + ‖X‖ / Real.sqrt (stableRank Y)) ^ 2 := by
    rw [← hsp_X_eq, ← hsp_Y_eq]
    exact pow_le_pow_left₀ (spectralNorm_nonneg _) hsum_sp 2
  have hXY_ne : X + Y ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hsum_frob
    nlinarith [sq_pos_of_pos hfnX]
  have hXY_sp_pos : 0 < spectralNorm (X + Y) ^ 2 :=
    sq_pos_of_pos ((spectralNorm_nonneg _).lt_of_ne' (mt (spectralNorm_eq_zero_iff _).mp hXY_ne))
  have hdiv :
      2 * ‖X‖ ^ 2 / (‖X‖ / Real.sqrt (stableRank X) + ‖X‖ / Real.sqrt (stableRank Y)) ^ 2 ≤
        ‖X + Y‖ ^ 2 / spectralNorm (X + Y) ^ 2 :=
    div_le_div₀ (by positivity) hsum_frob hXY_sp_pos hsum_sp_sq
  have halg :
      2 * ‖X‖ ^ 2 / (‖X‖ / Real.sqrt (stableRank X) + ‖X‖ / Real.sqrt (stableRank Y)) ^ 2 =
        2 * stableRank X * stableRank Y /
          (Real.sqrt (stableRank X) + Real.sqrt (stableRank Y)) ^ 2 := by
    have hsx : Real.sqrt (stableRank X) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
    have hsy : Real.sqrt (stableRank Y) ≠ 0 := (Real.sqrt_pos.mpr hmu_pos).ne'
    have hmul_eq :
        ‖X‖ / Real.sqrt (stableRank X) + ‖X‖ / Real.sqrt (stableRank Y) =
          ‖X‖ * (Real.sqrt (stableRank X) + Real.sqrt (stableRank Y)) /
            (Real.sqrt (stableRank X) * Real.sqrt (stableRank Y)) := by
      field_simp
      ring
    rw [hmul_eq, div_pow, mul_pow, div_div_eq_mul_div, mul_pow,
      Real.sq_sqrt hk_pos.le, Real.sq_sqrt hmu_pos.le]
    have hX2 : ‖X‖ ^ 2 ≠ 0 := (sq_pos_of_pos hfnX).ne'
    field_simp
  rw [← halg]
  exact hdiv.trans_eq (stableRank_def (X + Y)).symm

/-- **Upper bound on the stable rank of a matrix sum** from approximate Frobenius-orthogonality
and spectral-incoherence bounds: if `‖X + Y‖_F^2 ≤ c₁ * (‖X‖_F^2 + ‖Y‖_F^2)` and
`c₂ * max (‖X‖₂^2) (‖Y‖₂^2) ≤ ‖X + Y‖₂^2` with `0 < c₂`, then
`stableRank (X + Y) ≤ (c₁ / c₂) * (stableRank X + stableRank Y)`. -/
theorem stableRank_add_le_of_bounds [DecidableEq n] {X Y : Matrix m n ℝ}
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂)
    (hfrob : ‖X + Y‖ ^ 2 ≤ c₁ * (‖X‖ ^ 2 + ‖Y‖ ^ 2))
    (hspec : c₂ * max (spectralNorm X ^ 2) (spectralNorm Y ^ 2) ≤ spectralNorm (X + Y) ^ 2) :
    stableRank (X + Y) ≤ (c₁ / c₂) * (stableRank X + stableRank Y) := by
  by_cases hXY : X + Y = 0
  · rw [hXY, stableRank_zero]
    exact mul_nonneg (div_nonneg hc₁ hc₂.le)
      (add_nonneg (stableRank_nonneg X) (stableRank_nonneg Y))
  have hXY_sp_pos : 0 < spectralNorm (X + Y) ^ 2 :=
    sq_pos_of_pos ((spectralNorm_nonneg _).lt_of_ne' (mt (spectralNorm_eq_zero_iff _).mp hXY))
  by_cases hmax : max (spectralNorm X ^ 2) (spectralNorm Y ^ 2) = 0
  · have hX0 : spectralNorm X ^ 2 = 0 :=
      le_antisymm ((le_max_left _ _).trans_eq hmax) (sq_nonneg _)
    have hY0 : spectralNorm Y ^ 2 = 0 :=
      le_antisymm ((le_max_right _ _).trans_eq hmax) (sq_nonneg _)
    have hXzero : X = 0 :=
      (spectralNorm_eq_zero_iff X).mp (sq_eq_zero_iff.mp hX0)
    have hYzero : Y = 0 :=
      (spectralNorm_eq_zero_iff Y).mp (sq_eq_zero_iff.mp hY0)
    exact False.elim (hXY (by simp [hXzero, hYzero]))
  have hmax_pos : 0 < max (spectralNorm X ^ 2) (spectralNorm Y ^ 2) :=
    (le_max_iff.mpr (Or.inl (sq_nonneg _))).lt_of_ne' hmax
  have h1 :
      ‖X + Y‖ ^ 2 / spectralNorm (X + Y) ^ 2 ≤
        c₁ * (‖X‖ ^ 2 + ‖Y‖ ^ 2) / (c₂ * max (spectralNorm X ^ 2) (spectralNorm Y ^ 2)) :=
    div_le_div₀ (by positivity) hfrob (mul_pos hc₂ hmax_pos) hspec
  have h2 :
      (‖X‖ ^ 2 + ‖Y‖ ^ 2) / max (spectralNorm X ^ 2) (spectralNorm Y ^ 2) ≤
        stableRank X + stableRank Y := by
    rw [add_div, stableRank_def, stableRank_def]
    refine add_le_add ?_ ?_
    · by_cases hX : X = 0
      · subst hX; simp
      have hX_sp : 0 < spectralNorm X ^ 2 :=
        sq_pos_of_pos ((spectralNorm_nonneg _).lt_of_ne' (mt (spectralNorm_eq_zero_iff _).mp hX))
      exact div_le_div_of_nonneg_left (sq_nonneg _) hX_sp (le_max_left _ _)
    · by_cases hY : Y = 0
      · subst hY; simp
      have hY_sp : 0 < spectralNorm Y ^ 2 :=
        sq_pos_of_pos ((spectralNorm_nonneg _).lt_of_ne' (mt (spectralNorm_eq_zero_iff _).mp hY))
      exact div_le_div_of_nonneg_left (sq_nonneg _) hY_sp (le_max_right _ _)
  calc
    stableRank (X + Y) = ‖X + Y‖ ^ 2 / spectralNorm (X + Y) ^ 2 := stableRank_def (X + Y)
    _ ≤ c₁ * (‖X‖ ^ 2 + ‖Y‖ ^ 2) / (c₂ * max (spectralNorm X ^ 2) (spectralNorm Y ^ 2)) := h1
    _ = (c₁ / c₂) * ((‖X‖ ^ 2 + ‖Y‖ ^ 2) / max (spectralNorm X ^ 2) (spectralNorm Y ^ 2)) := by
        ring
    _ ≤ (c₁ / c₂) * (stableRank X + stableRank Y) :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg hc₁ hc₂.le)

end TwoMatrixSum

section Witnesses

/-- Non-vacuity witness on `Fin 2 × Fin 3`: the matrix `![![2, 0, 0], ![0, 1, 0]]` has
Frobenius norm squared `5`, spectral norm `2`, and stable rank `5 / 4` strictly between `1` and its
algebraic rank `2`. -/
theorem stableRank_witness_fin_two_three :
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![2, 0, 0], ![0, 1, 0]]
    A ≠ 0 ∧ 1 < stableRank A ∧ stableRank A < (A.rank : ℝ) := by
  let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![2, 0, 0], ![0, 1, 0]]
  have hA : A ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 3) ℝ ↦ M 0 0) h0
    norm_num [A] at h00
  have hfrob : ‖A‖ ^ 2 = 5 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self]
    norm_num [A, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
  have hspec_le : spectralNorm A ≤ 2 := by
    refine (spectralNorm_le_iff (by norm_num)).mpr fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have h0 : (A.toEuclideanLin x).ofLp 0 = 2 * x.ofLp 0 := by
      simp [A, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h1 : (A.toEuclideanLin x).ofLp 1 = x.ofLp 1 := by
      simp [A, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [Fin.sum_univ_two, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, h0, h1]
    nlinarith [sq_nonneg (x.ofLp 2), sq_nonneg (x.ofLp 1)]
  have hspec_ge : 2 ≤ spectralNorm A := by
    let e0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ)
    have he0_norm : ‖e0‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [e0, Fin.sum_univ_three]
    have hAe0 : ‖A.toEuclideanLin e0‖ = 2 := by
      rw [EuclideanSpace.norm_eq]
      have h0 : ((A *ᵥ e0.ofLp) 0) = 2 := by
        norm_num [A, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have h1 : ((A *ᵥ e0.ofLp) 1) = 0 := by
        norm_num [A, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      change √((A *ᵥ e0.ofLp) 0 ^ 2 + (A *ᵥ e0.ofLp) 1 ^ 2) = 2
      rw [h0, h1]
      rw [show (2 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hbd := norm_toEuclideanLin_le_spectralNorm A e0
    rwa [hAe0, he0_norm, mul_one] at hbd
  have hspec : spectralNorm A = 2 := le_antisymm hspec_le hspec_ge
  have hsr : stableRank A = 5 / 4 := by
    rw [stableRank_def, hfrob, hspec]
    norm_num
  have hrank : A.rank = 2 := by
    refine le_antisymm ?_ ?_
    · classical
      rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
      exact (Submodule.finrank_le _).trans_eq (by simp)
    · have hcol : LinearIndependent ℝ (fun j : Fin 2 ↦ A.col j.castSucc) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        fin_cases i
        · have := congrFun hg 0; norm_num [A, Matrix.col, Fin.sum_univ_two] at this; exact this
        · have := congrFun hg 1; norm_num [A, Matrix.col, Fin.sum_univ_two] at this; exact this
      rw [Matrix.rank_eq_finrank_span_cols]
      have hsub : Submodule.span ℝ (Set.range (fun j : Fin 2 ↦ A.col j.castSucc)) ≤
          Submodule.span ℝ (Set.range A.col) := by
        refine Submodule.span_mono ?_
        rintro _ ⟨j, rfl⟩
        exact ⟨j.castSucc, rfl⟩
      have hfin := Submodule.finrank_mono hsub
      rwa [finrank_span_eq_card hcol, Fintype.card_fin] at hfin
  refine ⟨hA, ?_, ?_⟩
  · rw [hsr]; norm_num
  · rw [hsr, hrank]; norm_num

end Witnesses

end Matrix
