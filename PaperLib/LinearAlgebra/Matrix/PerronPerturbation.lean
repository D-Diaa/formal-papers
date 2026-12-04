/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.LinearAlgebra.Matrix.PerronReducible

import PaperLib.LinearAlgebra.Matrix.SmallGain
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Column Scaling, Strict Monotonicity, and Perturbation Stability of the Perron Root

Column-scaling perturbation and open-neighborhood stability theory for the real Perron root
`Matrix.perronRoot`, proved under standard Lean axioms on top of
`PaperLib.LinearAlgebra.Matrix.PerronReducible` and `PaperLib.LinearAlgebra.Matrix.SmallGain`:

1. **Column scaling**: `PaperLib.Matrix.scaleCol` multiplies column `j₀` of a matrix by a scalar
   `x` while preserving all other columns, agreeing with `Matrix.updateCol` and preserving
   entrywise nonnegativity (`x ≥ 0`) and irreducibility (`x > 0`).
2. **Monotonicity and submatrix drop**: for entrywise nonnegative matrices `A`,
   `x ↦ perronRoot (scaleCol A j₀ x)` is monotone on `[0, ∞)`
   (`PaperLib.Matrix.perronRoot_scaleCol_le`) and strictly monotone on `[0, ∞)` whenever `A` is
   irreducible (`PaperLib.Matrix.perronRoot_scaleCol_lt`,
   `PaperLib.Matrix.strictMonoOn_perronRoot_scaleCol`); at `x = 0`, it reduces to the principal
   submatrix deleting row and column `j₀` (`PaperLib.Matrix.perronRoot_scaleCol_zero_eq_submatrix`,
   `PaperLib.Matrix.perronRoot_submatrix_ne_lt`).
3. **Open-neighborhood stability of `perronRoot < γ`**: quantitative entrywise `δ`-stability
   (`PaperLib.Matrix.exists_pos_forall_entrywise_dist_lt_perronRoot_lt`), neighborhood stability
   for continuous matrix-valued maps (`PaperLib.Matrix.eventually_perronRoot_lt`), and metric-ball
   stability (`PaperLib.Matrix.exists_ball_perronRoot_lt`).

## Main definitions

* `PaperLib.Matrix.scaleCol`: single-column scalar multiplication on matrices.

## Main results

* `PaperLib.Matrix.scaleCol_apply_same`, `PaperLib.Matrix.scaleCol_apply_ne`,
  `PaperLib.Matrix.scaleCol_one`, `PaperLib.Matrix.scaleCol_zero_apply_same`,
  `PaperLib.Matrix.scaleCol_scaleCol`, `PaperLib.Matrix.scaleCol_eq_updateCol`,
  `PaperLib.Matrix.isEntrywiseNonneg_scaleCol`.
* `PaperLib.Matrix.exists_pos_in_col_of_isIrreducible`, `PaperLib.Matrix.isIrreducible_scaleCol`,
  `PaperLib.Matrix.perronRoot_scaleCol_le`, `PaperLib.Matrix.perronRoot_scaleCol_lt`,
  `PaperLib.Matrix.strictMonoOn_perronRoot_scaleCol`,
  `PaperLib.Matrix.perronRoot_scaleCol_zero_eq_submatrix`,
  `PaperLib.Matrix.perronRoot_submatrix_ne_lt`.
* `PaperLib.Matrix.exists_pos_forall_entrywise_dist_lt_perronRoot_lt`,
  `PaperLib.Matrix.eventually_perronRoot_lt`, `PaperLib.Matrix.exists_ball_perronRoot_lt`.

## References

* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, Classics in
  Applied Mathematics 9, SIAM, Philadelphia, 1994, doi:10.1137/1.9781611971262.
* E. Deutsch and M. Neumann, *Derivatives of the Perron root at an essentially nonnegative matrix
  and the group inverse of an M-matrix*, J. Math. Anal. Appl. 102 (1984), 1–29,
  doi:10.1016/0022-247x(84)90198-7.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  ISBN 978-0-521-54823-6, doi:10.1017/cbo9781139020411.
* E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer, New York, 1981,
  doi:10.1007/0-387-32792-4.
* H. Wielandt, *Unzerlegbare, nicht negative Matrizen*, Math. Z. 52 (1950), 642–648,
  doi:10.1007/bf02230720.
-/

public section

open Filter
open _root_.Matrix
open scoped _root_.Matrix Topology

namespace PaperLib.Matrix

/-! ### 1. Column scaling and strict monotonicity of `perronRoot` -/

section ColumnScalingDefs

variable {m n R : Type*} [DecidableEq n]

/-- Scale column `j₀` of `A` on the left by `x`, leaving all other columns unchanged. -/
@[expose]
def scaleCol [Mul R] (A : Matrix m n R) (j₀ : n) (x : R) : Matrix m n R :=
  fun i j ↦ if j = j₀ then x * A i j else A i j

/-- Entry `(i, j₀)` of `scaleCol A j₀ x` equals `x * A i j₀`. -/
@[simp, grind =]
theorem scaleCol_apply_same [Mul R] (A : Matrix m n R) (j₀ : n) (x : R) (i : m) :
    scaleCol A j₀ x i j₀ = x * A i j₀ := by
  simp [scaleCol]

/-- Off-column entries of `scaleCol A j₀ x` (`j ≠ j₀`) agree with `A`. -/
@[simp, grind =]
theorem scaleCol_apply_ne [Mul R] (A : Matrix m n R) (j₀ : n) (x : R) (i : m) {j : n}
    (hj : j ≠ j₀) : scaleCol A j₀ x i j = A i j := by
  simp [scaleCol, hj]

/-- Scaling column `j₀` by `1` leaves `A` unchanged. -/
@[simp]
theorem scaleCol_one [MulOneClass R] (A : Matrix m n R) (j₀ : n) :
    scaleCol A j₀ 1 = A := by
  ext i j
  by_cases hj : j = j₀ <;> simp [hj]

/-- Entry `(i, j₀)` of `scaleCol A j₀ 0` vanishes. -/
theorem scaleCol_zero_apply_same [MulZeroClass R] (A : Matrix m n R) (j₀ : n) (i : m) :
    scaleCol A j₀ 0 i j₀ = 0 := by
  simp

/-- Repeated scaling of the same column `j₀` multiplies the scalar factors. -/
@[simp]
theorem scaleCol_scaleCol [Semigroup R] (A : Matrix m n R) (j₀ : n) (x y : R) :
    scaleCol (scaleCol A j₀ x) j₀ y = scaleCol A j₀ (y * x) := by
  ext i j
  by_cases hj : j = j₀ <;> simp [hj, mul_assoc]

/-- `scaleCol A j₀ x` agrees with `Matrix.updateCol` at column `j₀`. -/
theorem scaleCol_eq_updateCol [Mul R] (A : Matrix m n R) (j₀ : n) (x : R) :
    scaleCol A j₀ x = A.updateCol j₀ (fun i ↦ x * A i j₀) := by
  ext i j
  by_cases hj : j = j₀
  · subst hj; simp
  · simp [hj]

/-- Scaling a column of an entrywise nonnegative matrix by `x ≥ 0` preserves entrywise
nonnegativity. -/
theorem isEntrywiseNonneg_scaleCol [MulZeroClass R] [Preorder R] [PosMulMono R]
    {A : Matrix m n R} (hA : A.IsEntrywiseNonneg) (j₀ : n) {x : R} (hx : 0 ≤ x) :
    (scaleCol A j₀ x).IsEntrywiseNonneg := by
  intro i j
  by_cases hj : j = j₀
  · subst hj; rw [scaleCol_apply_same]; exact mul_nonneg hx (hA i j)
  · rw [scaleCol_apply_ne _ _ _ _ hj]; exact hA i j

end ColumnScalingDefs

section ColumnScaling

/-- Every column `j₀` of an irreducible matrix contains a strictly positive entry. -/
theorem exists_pos_in_col_of_isIrreducible {n R : Type*} [Ring R] [LinearOrder R]
    {A : Matrix n n R} (hA : A.IsIrreducible) (j₀ : n) : ∃ i, 0 < A i j₀ := by
  let _ : Quiver n := toQuiver A
  obtain ⟨p, hp⟩ := hA.connected j₀ j₀
  cases p with
  | nil => simp at hp
  | @cons i _ _ e => exact ⟨i, e.down⟩

private lemma exists_scaleCol_path {n R : Type*} [DecidableEq n] [Ring R] [LinearOrder R]
    [PosMulStrictMono R] {A : Matrix n n R} (j₀ : n) {x : R} (hx : 0 < x) {i j : n}
    (p : @Quiver.Path n (toQuiver A) i j)
    (hp : 0 < @Quiver.Path.length n (toQuiver A) i j p) :
    ∃ q : @Quiver.Path n (toQuiver (scaleCol A j₀ x)) i j,
      0 < @Quiver.Path.length n (toQuiver (scaleCol A j₀ x)) i j q := by
  let _ : Quiver n := toQuiver A
  induction p with
  | nil => simp at hp
  | @cons b c r e ih =>
    have he' : @Quiver.Hom n (toQuiver (scaleCol A j₀ x)) b c := ⟨by
      by_cases hc : c = j₀
      · subst hc; rw [scaleCol_apply_same]; exact mul_pos hx e.down
      · rw [scaleCol_apply_ne _ _ _ _ hc]; exact e.down⟩
    rcases eq_or_ne r.length 0 with hr0 | hr_pos
    · obtain rfl := Quiver.Path.eq_of_length_zero r hr0
      exact ⟨@Quiver.Path.cons n (toQuiver (scaleCol A j₀ x)) i i c
        (@Quiver.Path.nil n (toQuiver (scaleCol A j₀ x)) i) he', by
        let _ : Quiver n := toQuiver (scaleCol A j₀ x)
        simp⟩
    · obtain ⟨q, _⟩ := ih (Nat.pos_of_ne_zero hr_pos)
      exact ⟨@Quiver.Path.cons n (toQuiver (scaleCol A j₀ x)) i b c q he', by
        let _ : Quiver n := toQuiver (scaleCol A j₀ x)
        simp⟩

/-- Scaling a column of an irreducible matrix by a strictly positive scalar `x > 0` preserves
irreducibility. -/
theorem isIrreducible_scaleCol {n R : Type*} [DecidableEq n] [Ring R] [LinearOrder R]
    [PosMulStrictMono R] {A : Matrix n n R} (hA : A.IsIrreducible) (j₀ : n)
    {x : R} (hx : 0 < x) : (scaleCol A j₀ x).IsIrreducible := by
  refine ⟨isEntrywiseNonneg_scaleCol hA.nonneg j₀ hx.le, fun i j ↦ ?_⟩
  obtain ⟨p, hp⟩ := hA.connected i j
  exact exists_scaleCol_path j₀ hx p hp

private lemma scaleCol_apply_le {ι : Type*} [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsEntrywiseNonneg) (j₀ : ι) {x y : ℝ} (hxy : x ≤ y) (i j : ι) :
    scaleCol A j₀ x i j ≤ scaleCol A j₀ y i j := by
  by_cases hj : j = j₀
  · subst hj
    rw [scaleCol_apply_same, scaleCol_apply_same]
    exact mul_le_mul_of_nonneg_right hxy (hA i j)
  · rw [scaleCol_apply_ne _ _ _ _ hj, scaleCol_apply_ne _ _ _ _ hj]

/-- Weak monotonicity of the Perron root under column scaling: for an entrywise nonnegative matrix
`A` and `0 ≤ x ≤ y`, `perronRoot (scaleCol A j₀ x) ≤ perronRoot (scaleCol A j₀ y)`. -/
theorem perronRoot_scaleCol_le {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsEntrywiseNonneg) (j₀ : ι) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    perronRoot (scaleCol A j₀ x) ≤ perronRoot (scaleCol A j₀ y) :=
  perronRoot_le_of_entrywise_le (isEntrywiseNonneg_scaleCol hA j₀ hx)
    (scaleCol_apply_le hA j₀ hxy)

/-- Strict monotonicity of the Perron root under column scaling: for an irreducible matrix `A`
and `0 ≤ x < y`, `perronRoot (scaleCol A j₀ x) < perronRoot (scaleCol A j₀ y)`. -/
theorem perronRoot_scaleCol_lt {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) (j₀ : ι) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    perronRoot (scaleCol A j₀ x) < perronRoot (scaleCol A j₀ y) := by
  have hBx : (scaleCol A j₀ x).IsEntrywiseNonneg := isEntrywiseNonneg_scaleCol hA.nonneg j₀ hx
  have hBy : (scaleCol A j₀ y).IsIrreducible := isIrreducible_scaleCol hA j₀ (hx.trans_lt hxy)
  obtain ⟨i₀, hi₀⟩ := exists_pos_in_col_of_isIrreducible hA j₀
  have hne : scaleCol A j₀ x ≠ scaleCol A j₀ y := fun heq ↦ by
    have hij := congr_fun₂ heq i₀ j₀
    rw [scaleCol_apply_same, scaleCol_apply_same] at hij
    exact (mul_lt_mul_of_pos_right hxy hi₀).ne hij
  exact perronRoot_lt_of_entrywise_le_of_isIrreducible hBx (scaleCol_apply_le hA.nonneg j₀ hxy.le)
    hne hBy

/-- `x ↦ perronRoot (scaleCol A j₀ x)` is strictly monotone on `[0, ∞)` whenever `A` is
irreducible. -/
theorem strictMonoOn_perronRoot_scaleCol {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) (j₀ : ι) :
    StrictMonoOn (fun x ↦ perronRoot (scaleCol A j₀ x)) (Set.Ici 0) :=
  fun _ hx _ _ hxy ↦ perronRoot_scaleCol_lt hA j₀ hx hxy

/-- Zeroing column `j₀` reduces the Perron root to that of the principal submatrix obtained by
deleting row and column `j₀`. -/
theorem perronRoot_scaleCol_zero_eq_submatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsEntrywiseNonneg) (j₀ : ι) :
    perronRoot (scaleCol A j₀ 0) =
      perronRoot (A.submatrix (Subtype.val : {i : ι // i ≠ j₀} → ι) Subtype.val) := by
  let S : Matrix {i : ι // i ≠ j₀} {i : ι // i ≠ j₀} ℝ :=
    A.submatrix (Subtype.val : {i : ι // i ≠ j₀} → ι) Subtype.val
  let B : Matrix ι ι ℝ := scaleCol A j₀ 0
  have hB : B.IsEntrywiseNonneg := isEntrywiseNonneg_scaleCol hA j₀ le_rfl
  have hsub_eq : submatrixClass B {i : ι | i ≠ j₀} = S := by
    ext i j
    rw [submatrixClass_apply]
    exact scaleCol_apply_ne A j₀ 0 i.1 j.2
  -- Step 1: lower bound via principal-submatrix monotonicity.
  have hle_right : perronRoot S ≤ perronRoot B := by
    rw [← hsub_eq]
    exact perronRoot_submatrixClass_le hB {i : ι | i ≠ j₀}
  -- Step 2: upper bound via restricting a Perron right eigenvector of `B` when `perronRoot B > 0`.
  have hle_left : perronRoot B ≤ perronRoot S := by
    have _ : Nonempty ι := ⟨j₀⟩
    obtain ⟨r, hr0, hspec, v, hv0, hvne, hBv⟩ :=
      exists_mulVec_eq_smul_of_nonneg (fun i j ↦ hB i j)
    have hr_eq : perronRoot B = r := by rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
    rw [hr_eq]
    rcases hr0.eq_or_lt with rfl | hr_pos
    · exact perronRoot_nonneg S
    · let v' : {i : ι // i ≠ j₀} → ℝ := fun i ↦ v i.1
      have hmul_eq (i : ι) : (B *ᵥ v) i = ∑ j : {x : ι // x ≠ j₀}, A i j.1 * v' j := by
        rw [mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
        have hzero : B i j₀ * v j₀ = 0 := by
          dsimp [B]; rw [scaleCol_zero_apply_same, zero_mul]
        rw [hzero, zero_add]
        calc ∑ x ∈ Finset.univ.erase j₀, B i x * v x
            = ∑ j : {x : ι // x ≠ j₀}, B i j.1 * v j.1 :=
              Finset.sum_subtype (Finset.univ.erase j₀) (fun _ ↦ by simp) (fun j ↦ B i j * v j)
          _ = ∑ j : {x : ι // x ≠ j₀}, A i j.1 * v' j :=
              Finset.sum_congr rfl fun j _ ↦ by
                dsimp [B, v']; rw [scaleCol_apply_ne A j₀ 0 i j.2]
      have hv'_ne : v' ≠ 0 := by
        intro hv'0
        apply hvne
        ext i
        by_cases hi : i = j₀
        · have hrow := congrFun hBv j₀
          rw [hmul_eq j₀, Pi.smul_apply, smul_eq_mul] at hrow
          have hsum0 : ∑ j : {x : ι // x ≠ j₀}, A j₀ j.1 * v' j = 0 := by simp [hv'0]
          rw [hsum0] at hrow
          subst hi
          exact (mul_eq_zero.mp hrow.symm).resolve_left hr_pos.ne'
        · exact congrFun hv'0 ⟨i, hi⟩
      have hSv' : r • v' ≤ S *ᵥ v' := fun i ↦ by
        have hi := congrFun hBv i.1
        rw [hmul_eq i.1, Pi.smul_apply, smul_eq_mul] at hi
        simpa [S, mulVec, dotProduct] using hi.symm.le
      have hSnn : ∀ i j : {x : ι // x ≠ j₀}, 0 ≤ S i j := fun i j ↦ hA i.1 j.1
      have hv'_nn : 0 ≤ v' := fun i ↦ hv0 i.1
      have hspec_le := ofReal_le_spectralRadius_of_smul_le_mulVec hSnn hv'_nn hv'_ne hSv'
      rw [perronRoot_def]
      have hle_toReal := ENNReal.toReal_mono
        (by rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot S]; exact ENNReal.ofReal_ne_top)
        hspec_le
      rwa [ENNReal.toReal_ofReal hr0] at hle_toReal
  exact le_antisymm hle_left hle_right

/-- For an irreducible matrix `A`, deleting any row and corresponding column `j₀` strictly
decreases the Perron root. -/
theorem perronRoot_submatrix_ne_lt {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) (j₀ : ι) :
    perronRoot (A.submatrix (Subtype.val : {i : ι // i ≠ j₀} → ι) Subtype.val) < perronRoot A := by
  rw [← perronRoot_scaleCol_zero_eq_submatrix A hA.nonneg j₀]
  simpa [scaleCol_one] using perronRoot_scaleCol_lt hA j₀ le_rfl zero_lt_one

end ColumnScaling

/-! ### 2. Open-neighborhood stability of `perronRoot < γ` -/

section Stability

/-- Quantitative entrywise stability of `perronRoot < γ`: if `M₀` is entrywise nonnegative with
`perronRoot M₀ < γ` (`γ > 0`), then there exists `δ > 0` such that every entrywise nonnegative
matrix `M` within entrywise distance `δ` of `M₀` satisfies `perronRoot M < γ`. -/
theorem exists_pos_forall_entrywise_dist_lt_perronRoot_lt {ι : Type*} [Fintype ι]
    {M₀ : Matrix ι ι ℝ} (hM₀ : M₀.IsEntrywiseNonneg) {γ : ℝ} (hγ : 0 < γ)
    (hρ : perronRoot M₀ < γ) :
    ∃ δ > 0, ∀ M : Matrix ι ι ℝ, M.IsEntrywiseNonneg →
      (∀ i j, |M i j - M₀ i j| < δ) → perronRoot M < γ := by
  classical
  if hι : IsEmpty ι then
    refine ⟨1, zero_lt_one, fun M _ _ ↦ ?_⟩
    rwa [perronRoot_eq_zero_of_isEmpty]
  else
    have : Nonempty ι := not_isEmpty_iff.mp hι
    set w := perronWeight M₀ γ
    have hw : ∀ i, 0 < w i := perronWeight_pos hM₀ hρ
    have hMw : ∀ i, (M₀ *ᵥ w) i < γ * w i := mulVec_perronWeight_lt hρ
    set ε : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ γ * w i - (M₀ *ᵥ w) i)
    have hε : 0 < ε :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ sub_pos.mpr (hMw i)
    set S : ℝ := ∑ j : ι, w j
    have hS : 0 < S := Finset.sum_pos (fun j _ ↦ hw j) Finset.univ_nonempty
    refine ⟨ε / (2 * S), div_pos hε (by positivity), fun M hM hdist ↦ ?_⟩
    refine perronRoot_lt_of_exists_pos_mulVec_lt hM hγ hw fun i ↦ ?_
    have hterm (j : ι) : M i j * w j ≤ (M₀ i j + ε / (2 * S)) * w j := by
      have hM_lt : M i j < M₀ i j + ε / (2 * S) := by
        have := (abs_lt.mp (hdist i j)).2
        linarith
      exact mul_le_mul_of_nonneg_right hM_lt.le (hw j).le
    have hsum : (M *ᵥ w) i ≤ (M₀ *ᵥ w) i + ε / 2 := by
      calc (M *ᵥ w) i = ∑ j : ι, M i j * w j := rfl
        _ ≤ ∑ j : ι, (M₀ i j + ε / (2 * S)) * w j := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (M₀ *ᵥ w) i + (ε / (2 * S)) * S := by
            simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
        _ = (M₀ *ᵥ w) i + ε / 2 := by
            have hS_ne : S ≠ 0 := hS.ne'
            field_simp [hS_ne]
    have hε_le : ε ≤ γ * w i - (M₀ *ᵥ w) i :=
      Finset.inf'_le (f := fun k ↦ γ * w k - (M₀ *ᵥ w) k) (Finset.mem_univ i)
    linarith

/-- Open-neighborhood stability of `perronRoot < γ` for continuous matrix-valued maps: if `F` is
entrywise continuous at `a₀`, entrywise nonnegative near `a₀`, and `perronRoot (F a₀) < γ`
(`γ > 0`), then `perronRoot (F a) < γ` holds for all `a` in a neighborhood of `a₀`. -/
theorem eventually_perronRoot_lt {ι α : Type*} [Fintype ι] [TopologicalSpace α]
    {F : α → Matrix ι ι ℝ} {a₀ : α} {γ : ℝ} (hγ : 0 < γ)
    (hF_cont : ∀ i j, ContinuousAt (fun a ↦ F a i j) a₀)
    (hF_nn : ∀ᶠ a in 𝓝 a₀, (F a).IsEntrywiseNonneg)
    (h0 : perronRoot (F a₀) < γ) :
    ∀ᶠ a in 𝓝 a₀, perronRoot (F a) < γ := by
  have hM₀ : (F a₀).IsEntrywiseNonneg := hF_nn.self_of_nhds
  obtain ⟨δ, hδ, hstab⟩ := exists_pos_forall_entrywise_dist_lt_perronRoot_lt hM₀ hγ h0
  have hdist : ∀ᶠ a in 𝓝 a₀, ∀ i j : ι, |F a i j - F a₀ i j| < δ := by
    have hpair : ∀ p : ι × ι, ∀ᶠ a in 𝓝 a₀, |F a p.1 p.2 - F a₀ p.1 p.2| < δ := by
      intro p
      have ht := Metric.tendsto_nhds.mp (hF_cont p.1 p.2).tendsto δ hδ
      filter_upwards [ht] with a ha
      simpa [Real.dist_eq] using ha
    have hall := Filter.eventually_all.mpr hpair
    filter_upwards [hall] with a ha i j
    exact ha (i, j)
  filter_upwards [hF_nn, hdist] with a ha_nn ha_dist
  exact hstab (F a) ha_nn ha_dist

/-- Metric-ball stability of `perronRoot < γ`: under the hypotheses of
`PaperLib.Matrix.eventually_perronRoot_lt` on a pseudometric space `α`, there exists `δ > 0` such
that `perronRoot (F a) < γ` holds on `Metric.ball a₀ δ`. -/
theorem exists_ball_perronRoot_lt {ι α : Type*} [Fintype ι] [PseudoMetricSpace α]
    {F : α → Matrix ι ι ℝ} {a₀ : α} {γ : ℝ} (hγ : 0 < γ)
    (hF_cont : ∀ i j, ContinuousAt (fun a ↦ F a i j) a₀)
    (hF_nn : ∀ᶠ a in 𝓝 a₀, (F a).IsEntrywiseNonneg)
    (h0 : perronRoot (F a₀) < γ) :
    ∃ δ > 0, ∀ a ∈ Metric.ball a₀ δ, perronRoot (F a) < γ :=
  Metric.eventually_nhds_iff_ball.mp (eventually_perronRoot_lt hγ hF_cont hF_nn h0)

end Stability

/-! ### 3. Non-vacuity and sharpness witnesses -/

section Witnesses

private theorem exists_strictMono_scaleCol_finTwo_witness :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsIrreducible ∧
      perronRoot (scaleCol A 0 0) < perronRoot (scaleCol A 0 1) ∧
      perronRoot (scaleCol A 0 1) < perronRoot (scaleCol A 0 2) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 0 else 1
  have hAnn : ∀ i j, 0 ≤ A i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [A]
  have hAirr : A.IsIrreducible := by
    rw [isIrreducible_iff_exists_pow_pos hAnn]
    intro i j
    refine ⟨2, by omega, ?_⟩
    rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [A]
  exact ⟨A, hAirr, perronRoot_scaleCol_lt hAirr 0 le_rfl zero_lt_one,
    perronRoot_scaleCol_lt hAirr 0 zero_le_one one_lt_two⟩

private theorem exists_reducible_scaleCol_constant_finTwo_witness :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsEntrywiseNonneg ∧ ¬ A.IsIrreducible ∧
      perronRoot (scaleCol A 0 0) = perronRoot (scaleCol A 0 1) ∧
      perronRoot (scaleCol A 0 1) = 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then 1 else if j = 1 then 2 else 0
  have hAnn : A.IsEntrywiseNonneg := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have hpow0 : ∀ k : ℕ, 1 ≤ k → (A ^ k) 1 0 = 0 := fun k hk ↦ by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp [A]
      · rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
        have h10 : (A ^ k) 1 0 = 0 := ih hk_pos
        have h10' : A 1 0 = 0 := rfl
        rw [h10, zero_mul, zero_add, h10', mul_zero]
  have hnot : ¬ A.IsIrreducible := by
    intro hIrr
    obtain ⟨k, hk, hpos⟩ := (isIrreducible_iff_exists_pow_pos hAnn).mp hIrr 1 0
    rw [hpow0 k hk] at hpos
    exact lt_irrefl 0 hpos
  have hUT0 : (scaleCol A 0 0).IsUpperTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [A] at hij ⊢
  have hUT1 : A.IsUpperTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [A] at hij ⊢
  have hρ0 : perronRoot (scaleCol A 0 0) = 2 := by
    rw [perronRoot_of_isUpperTriangular (isEntrywiseNonneg_scaleCol hAnn 0 le_rfl) hUT0]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> simp [A]
    · exact le_trans (by simp [A])
        (Finset.le_sup' (f := fun i : Fin 2 ↦ scaleCol A 0 0 i i) (Finset.mem_univ 1))
  have hρ1 : perronRoot (scaleCol A 0 1) = 2 := by
    rw [scaleCol_one, perronRoot_of_isUpperTriangular hAnn hUT1]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> norm_num [A]
    · exact le_trans (by norm_num [A])
        (Finset.le_sup' (f := fun i : Fin 2 ↦ A i i) (Finset.mem_univ 1))
  exact ⟨A, hAnn, hnot, hρ0.trans hρ1.symm, hρ1⟩

end Witnesses

end PaperLib.Matrix
