/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import PaperLib.LinearAlgebra.Matrix.UnitaryBlockEmbedding

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Zero-Block Padding, Star-Congruence, and Hermitian Moment Fibers

Linear-algebraic infrastructure for zero-block matrix padding, left star-congruence orbits,
Hermitian moment maps, unitary invariance of moment fibers, and rank and signature positivity
obstructions over arbitrary finite index types, commutative rings, fields, and `RCLike` fields:

1. **Zero-block matrix padding** (`PaperLib.Matrix.zeroPadMatrix`,
   `PaperLib.Matrix.diagZeroPad`): embedding `B : Matrix ι₁ ι₁ E` into
   `Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) E` and `Matrix (Fin r) (Fin r) E` into `Matrix (Fin m) (Fin m) E`
   with zero complementary blocks, algebraic morphism laws, Hermiticity equivalence, determinant
   vanishing for nonempty defect, and exact rank preservation over commutative rings satisfying the
   strong rank condition.
2. **Star-congruence and singular rank orbits** (`PaperLib.Matrix.starCongr`): the action
   `(g, B) ↦ g * B * gᴴ`, Hermiticity preservation, determinant scaling, rank preservation under
   invertible `g`, and invariants of star-congruent zero-padded nonsingular Hermitian cores.
3. **Hermitian moment maps and unitary fiber invariance** (`PaperLib.Matrix.momentGram`,
   `PaperLib.Matrix.halfMomentGram`, `PaperLib.Matrix.IsUnitaryAutomorphism`,
   `PaperLib.Matrix.momentFiberSet`, `PaperLib.Matrix.momentFiber`,
   `PaperLib.Matrix.halfMomentFiber`): the moment maps `Xᴴ * J * X` and `(2 : E)⁻¹ • (Xᴴ * J * X)`,
   right star-congruence equivariance, ambient dimension rank bounds, and unitary stability of both
   ambient moment fibers and `u`-stabilized finite subsets with additive-monoid sum invariance.
4. **Rank and positivity obstructions**: emptiness of moment fibers when `Fintype.card V < β.rank`,
   entrywise real-part nonnegativity for real nonnegative diagonal forms over `[RCLike 𝕜]`, and
   emptiness whenever some diagonal entry has negative real part.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.Matrix.zeroPadMatrix`, `PaperLib.Matrix.diagZeroPad`
* `PaperLib.Matrix.starCongr`
* `PaperLib.Matrix.momentGram`, `PaperLib.Matrix.halfMomentGram`,
  `PaperLib.Matrix.IsUnitaryAutomorphism`, `PaperLib.Matrix.momentFiberSet`,
  `PaperLib.Matrix.halfMomentFiberSet`, `PaperLib.Matrix.momentFiber`,
  `PaperLib.Matrix.halfMomentFiber`

## Main results

* `PaperLib.Matrix.rank_zeroPadMatrix`, `PaperLib.Matrix.diagZeroPad_eq_reindex_zeroPadMatrix`,
  `PaperLib.Matrix.rank_diagZeroPad`
* `PaperLib.Matrix.rank_starCongr_of_isUnit`,
  `PaperLib.Matrix.isHermitian_det_zero_rank_starCongr_diagZeroPad`
* `PaperLib.Matrix.isHermitian_halfMomentGram`, `PaperLib.Matrix.momentGram_mul_right`,
  `PaperLib.Matrix.rank_momentGram_le_card`, `PaperLib.Matrix.momentFiber_unitary_image`,
  `PaperLib.Matrix.sum_momentFiber_unitary_invariant`,
  `PaperLib.Matrix.halfMomentFiber_unitary_image`,
  `PaperLib.Matrix.sum_halfMomentFiber_unitary_invariant`
* `PaperLib.Matrix.momentFiber_eq_empty_of_card_lt_rank`,
  `PaperLib.Matrix.re_momentGram_diagonal_nonneg`,
  `PaperLib.Matrix.momentFiber_eq_empty_of_re_lt_zero`

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  DOI `10.1017/cbo9781139020411`, ISBN `978-0-521-54823-6`.
* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991,
  DOI `10.1017/cbo9780511840371`, ISBN `978-0-521-46713-1`.
-/

public section

open scoped Matrix

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Zero-Block Matrix Padding -/

section ZeroPadMatrix

/-- Embeds a square matrix `B : Matrix ι₁ ι₁ E` into `Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) E` by padding
with zero blocks outside `ι₁ × ι₁`. -/
@[expose]
def zeroPadMatrix {ι₁ ι₂ E : Type*} [Zero E] (B : Matrix ι₁ ι₁ E) :
    Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) E :=
  Matrix.fromBlocks B 0 0 0

/-- Definitional unfolding of `PaperLib.Matrix.zeroPadMatrix`. -/
theorem zeroPadMatrix_def {ι₁ ι₂ E : Type*} [Zero E] (B : Matrix ι₁ ι₁ E) :
    zeroPadMatrix (ι₂ := ι₂) B = Matrix.fromBlocks B 0 0 0 := rfl

/-- Upper-left block entry of `zeroPadMatrix` recovers `B`. -/
@[simp]
theorem zeroPadMatrix_inl_inl {ι₁ ι₂ E : Type*} [Zero E] (B : Matrix ι₁ ι₁ E) (i j : ι₁) :
    zeroPadMatrix (ι₂ := ι₂) B (Sum.inl i) (Sum.inl j) = B i j := rfl

/-- Upper-right block entry of `zeroPadMatrix` vanishes. -/
@[simp]
theorem zeroPadMatrix_inl_inr {ι₁ ι₂ E : Type*} [Zero E] (B : Matrix ι₁ ι₁ E)
    (i : ι₁) (j : ι₂) : zeroPadMatrix B (Sum.inl i) (Sum.inr j) = 0 := rfl

/-- Lower-left block entry of `zeroPadMatrix` vanishes. -/
@[simp]
theorem zeroPadMatrix_inr_inl {ι₁ ι₂ E : Type*} [Zero E] (B : Matrix ι₁ ι₁ E)
    (i : ι₂) (j : ι₁) : zeroPadMatrix B (Sum.inr i) (Sum.inl j) = 0 := rfl

/-- Lower-right block entry of `zeroPadMatrix` vanishes. -/
@[simp]
theorem zeroPadMatrix_inr_inr {ι₁ ι₂ E : Type*} [Zero E] (B : Matrix ι₁ ι₁ E) (i j : ι₂) :
    zeroPadMatrix B (Sum.inr i) (Sum.inr j) = 0 := rfl

/-- Zero-padding the zero matrix yields the zero matrix. -/
@[simp]
theorem zeroPadMatrix_zero {ι₁ ι₂ E : Type*} [Zero E] :
    zeroPadMatrix (ι₂ := ι₂) (0 : Matrix ι₁ ι₁ E) = 0 := by
  ext i j
  cases i <;> cases j <;> rfl

/-- Zero-block padding commutes with matrix addition. -/
theorem zeroPadMatrix_add {ι₁ ι₂ E : Type*} [AddZeroClass E] (A B : Matrix ι₁ ι₁ E) :
    zeroPadMatrix (ι₂ := ι₂) (A + B) = zeroPadMatrix A + zeroPadMatrix B := by
  ext i j
  cases i <;> cases j <;> simp [zeroPadMatrix]

/-- Zero-block padding commutes with scalar multiplication. -/
theorem zeroPadMatrix_smul {ι₁ ι₂ R E : Type*} [Zero E] [SMulZeroClass R E] (c : R)
    (B : Matrix ι₁ ι₁ E) :
    zeroPadMatrix (ι₂ := ι₂) (c • B) = c • zeroPadMatrix B := by
  ext i j
  cases i <;> cases j <;> simp [zeroPadMatrix]

/-- Zero-block padding is multiplicative on finite square matrices. -/
theorem zeroPadMatrix_mul {ι₁ ι₂ E : Type*} [Fintype ι₁] [Fintype ι₂] [NonUnitalNonAssocSemiring E]
    (A B : Matrix ι₁ ι₁ E) :
    zeroPadMatrix (ι₂ := ι₂) (A * B) = zeroPadMatrix A * zeroPadMatrix B := by
  simp [zeroPadMatrix, Matrix.fromBlocks_multiply]

/-- Conjugate transposition commutes with `zeroPadMatrix`. -/
@[simp]
theorem zeroPadMatrix_conjTranspose {ι₁ ι₂ E : Type*} [AddMonoid E] [StarAddMonoid E]
    (B : Matrix ι₁ ι₁ E) :
    (zeroPadMatrix (ι₂ := ι₂) B)ᴴ = zeroPadMatrix Bᴴ := by
  simp [zeroPadMatrix, Matrix.fromBlocks_conjTranspose]

/-- A zero-padded matrix `zeroPadMatrix B` is Hermitian if and only if `B` is Hermitian. -/
theorem isHermitian_zeroPadMatrix_iff {ι₁ ι₂ E : Type*} [AddCommMonoid E] [StarAddMonoid E]
    (B : Matrix ι₁ ι₁ E) : (zeroPadMatrix (ι₂ := ι₂) B).IsHermitian ↔ B.IsHermitian := by
  refine ⟨fun hH => ?_,
    fun hH => Matrix.IsHermitian.fromBlocks hH (by simp) Matrix.isHermitian_zero⟩
  ext i j
  simpa [zeroPadMatrix] using congr_fun (congr_fun hH (Sum.inl i)) (Sum.inl j)

/-- Whenever the defect index type `ι₂` is nonempty, `zeroPadMatrix B` has determinant zero. -/
theorem det_zeroPadMatrix_eq_zero {ι₁ ι₂ E : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] [Nonempty ι₂] [CommRing E] (B : Matrix ι₁ ι₁ E) :
    (zeroPadMatrix (ι₂ := ι₂) B).det = 0 := by
  simp [zeroPadMatrix, Matrix.det_fromBlocks_zero₂₁]

/-- Over a nontrivial commutative ring, `zeroPadMatrix B` with nonempty defect has non-unit
determinant. -/
theorem not_isUnit_det_zeroPadMatrix {ι₁ ι₂ E : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] [Nonempty ι₂] [CommRing E] [Nontrivial E] (B : Matrix ι₁ ι₁ E) :
    ¬ IsUnit (zeroPadMatrix (ι₂ := ι₂) B).det :=
  (det_zeroPadMatrix_eq_zero (ι₂ := ι₂) B).symm ▸ not_isUnit_zero

/-- Matrix rank of `zeroPadMatrix B` equals `B.rank` over any commutative ring satisfying the
strong rank condition. -/
theorem rank_zeroPadMatrix {ι₁ ι₂ E : Type*} [Fintype ι₁] [Fintype ι₂]
    [CommRing E] [StrongRankCondition E] (B : Matrix ι₁ ι₁ E) :
    (zeroPadMatrix (ι₂ := ι₂) B).rank = B.rank := by
  classical
  let incl : Matrix (ι₁ ⊕ ι₂) ι₁ E := Matrix.of fun i j =>
    Sum.casesOn i (fun i₁ => (1 : Matrix ι₁ ι₁ E) i₁ j) (fun _ => 0)
  let proj : Matrix ι₁ (ι₁ ⊕ ι₂) E := Matrix.of fun i j =>
    Sum.casesOn j (fun j₁ => (1 : Matrix ι₁ ι₁ E) i j₁) (fun _ => 0)
  have hFactor : zeroPadMatrix (ι₂ := ι₂) B = incl * B * proj := by
    ext i j
    rw [Matrix.mul_apply]
    cases i with
    | inl i₁ =>
      cases j with
      | inl j₁ =>
        rw [Finset.sum_eq_single j₁]
        · rw [Matrix.mul_apply, Finset.sum_eq_single i₁]
          · simp [zeroPadMatrix, incl, proj]
          · exact fun k _ hk => by simp [incl, Ne.symm hk]
          · exact fun hiNot => False.elim (hiNot (Finset.mem_univ i₁))
        · exact fun k _ hk => by simp [proj, hk]
        · exact fun hjNot => False.elim (hjNot (Finset.mem_univ j₁))
      | inr j₂ => simp [zeroPadMatrix, proj]
    | inr i₂ =>
      have hLZ : ∀ k : ι₁, (incl * B) (Sum.inr i₂) k = 0 := fun k => by
        rw [Matrix.mul_apply]
        simp [incl]
      cases j with
      | inl j₁ => simp [zeroPadMatrix, hLZ]
      | inr j₂ => simp [zeroPadMatrix, hLZ]
  have hRetract : B = proj * zeroPadMatrix (ι₂ := ι₂) B * incl := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl j)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl i)]
      · simp [zeroPadMatrix, incl, proj]
      · intro u _ hu
        cases u with
        | inl u₁ => simp [proj, show i ≠ u₁ from fun h => hu (congrArg Sum.inl h.symm)]
        | inr u₂ => simp [proj]
      · exact fun hiNot => False.elim (hiNot (Finset.mem_univ (Sum.inl i)))
    · intro v _ hv
      cases v with
      | inl v₁ => simp [incl, show v₁ ≠ j from fun h => hv (congrArg Sum.inl h)]
      | inr v₂ => simp [incl]
    · exact fun hjNot => False.elim (hjNot (Finset.mem_univ (Sum.inl j)))
  apply le_antisymm
  · rw [hFactor]
    exact le_trans (Matrix.rank_mul_le_left (incl * B) proj) (Matrix.rank_mul_le_right incl B)
  · conv_lhs => rw [hRetract]
    exact le_trans (Matrix.rank_mul_le_left (proj * zeroPadMatrix (ι₂ := ι₂) B) incl)
      (Matrix.rank_mul_le_right proj (zeroPadMatrix (ι₂ := ι₂) B))

/-- Upper-left `r × r` zero-padded embedding of `B : Matrix (Fin r) (Fin r) E` into
`Matrix (Fin m) (Fin m) E`. -/
@[expose]
def diagZeroPad (m r : ℕ) {E : Type*} [Zero E] (B : Matrix (Fin r) (Fin r) E) :
    Matrix (Fin m) (Fin m) E :=
  fun i j => if hi : i.val < r then if hj : j.val < r then B ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0

/-- Definitional unfolding of `PaperLib.Matrix.diagZeroPad`. -/
theorem diagZeroPad_def (m r : ℕ) {E : Type*} [Zero E] (B : Matrix (Fin r) (Fin r) E) :
    diagZeroPad m r B = fun i j =>
      if hi : i.val < r then if hj : j.val < r then B ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0 :=
  rfl

/-- Entry evaluation of `diagZeroPad` in the upper-left `r × r` corner. -/
@[simp]
theorem diagZeroPad_apply_lt {m r : ℕ} {E : Type*} [Zero E] (B : Matrix (Fin r) (Fin r) E)
    {i j : Fin m} (hi : i.val < r) (hj : j.val < r) :
    diagZeroPad m r B i j = B ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
  simp [diagZeroPad, hi, hj]

/-- Entry evaluation of `diagZeroPad` outside the first `r` rows. -/
theorem diagZeroPad_apply_of_le_left {m r : ℕ} {E : Type*} [Zero E] (B : Matrix (Fin r) (Fin r) E)
    {i j : Fin m} (hi : r ≤ i.val) : diagZeroPad m r B i j = 0 := by
  simp [diagZeroPad, Nat.not_lt.mpr hi]

/-- Entry evaluation of `diagZeroPad` outside the first `r` columns. -/
theorem diagZeroPad_apply_of_le_right {m r : ℕ} {E : Type*} [Zero E] (B : Matrix (Fin r) (Fin r) E)
    {i j : Fin m} (hj : r ≤ j.val) : diagZeroPad m r B i j = 0 := by
  simp [diagZeroPad, Nat.not_lt.mpr hj]

/-- Under `r ≤ m`, `diagZeroPad m r B` is the reindexing of `zeroPadMatrix B` along
`Matrix.padBlockEquiv r m hr`. -/
theorem diagZeroPad_eq_reindex_zeroPadMatrix {m r : ℕ} (hr : r ≤ m) {E : Type*} [Zero E]
    (B : Matrix (Fin r) (Fin r) E) :
    diagZeroPad m r B =
      Matrix.reindex (Matrix.padBlockEquiv r m hr) (Matrix.padBlockEquiv r m hr)
        (zeroPadMatrix (ι₂ := Fin (m - r)) B) := by
  ext i j
  obtain ⟨u, rfl⟩ := (Matrix.padBlockEquiv r m hr).surjective i
  obtain ⟨v, rfl⟩ := (Matrix.padBlockEquiv r m hr).surjective j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  cases u with
  | inl i₁ =>
    cases v with
    | inl j₁ =>
      simp [diagZeroPad, i₁.isLt, j₁.isLt]
    | inr j₂ =>
      simp [diagZeroPad, i₁.isLt]
  | inr i₂ =>
    cases v with
    | inl j₁ => simp [diagZeroPad]
    | inr j₂ => simp [diagZeroPad]

/-- Hermitian symmetry of `diagZeroPad m r B` holds if and only if `B` is Hermitian when
`r ≤ m`. -/
theorem isHermitian_diagZeroPad_iff {m r : ℕ} (hr : r ≤ m) {E : Type*} [AddCommMonoid E]
    [StarAddMonoid E] (B : Matrix (Fin r) (Fin r) E) :
    (diagZeroPad m r B).IsHermitian ↔ B.IsHermitian := by
  rw [diagZeroPad_eq_reindex_zeroPadMatrix hr]
  refine ⟨fun hH => ?_, fun hH =>
    Matrix.IsHermitian.reindex ((isHermitian_zeroPadMatrix_iff B).mpr hH)
      (Matrix.padBlockEquiv r m hr)⟩
  have hBack := Matrix.IsHermitian.reindex hH (Matrix.padBlockEquiv r m hr).symm
  have hId : Matrix.reindex (Matrix.padBlockEquiv r m hr).symm (Matrix.padBlockEquiv r m hr).symm
      (Matrix.reindex (Matrix.padBlockEquiv r m hr) (Matrix.padBlockEquiv r m hr)
        (zeroPadMatrix (ι₂ := Fin (m - r)) B)) =
      zeroPadMatrix (ι₂ := Fin (m - r)) B := by
    ext u v
    simp
  rw [hId] at hBack
  exact (isHermitian_zeroPadMatrix_iff B).mp hBack

/-- Every strictly singular coordinate zero-padding `diagZeroPad m r B` (`r < m`) has determinant
zero. -/
theorem det_diagZeroPad_eq_zero {m r : ℕ} (hr : r < m) {E : Type*} [CommRing E]
    (B : Matrix (Fin r) (Fin r) E) : (diagZeroPad m r B).det = 0 := by
  have hne : Nonempty (Fin (m - r)) := ⟨⟨0, Nat.sub_pos_of_lt hr⟩⟩
  rw [diagZeroPad_eq_reindex_zeroPadMatrix (Nat.le_of_lt hr), Matrix.det_reindex_self]
  exact det_zeroPadMatrix_eq_zero B

/-- Over any commutative ring with strong rank condition, `diagZeroPad m r B` preserves rank when
`r ≤ m`. -/
theorem rank_diagZeroPad {m r : ℕ} (hr : r ≤ m) {E : Type*} [CommRing E] [StrongRankCondition E]
    (B : Matrix (Fin r) (Fin r) E) : (diagZeroPad m r B).rank = B.rank := by
  rw [diagZeroPad_eq_reindex_zeroPadMatrix hr, Matrix.rank_reindex, rank_zeroPadMatrix]

/-- Over a field, `diagZeroPad m r B` has rank `r` whenever `r ≤ m` and `IsUnit B.det`. -/
theorem rank_diagZeroPad_of_isUnit {m r : ℕ} (hr : r ≤ m) {E : Type*} [Field E]
    {B : Matrix (Fin r) (Fin r) E} (hB : IsUnit B.det) : (diagZeroPad m r B).rank = r := by
  rw [rank_diagZeroPad hr,
    Matrix.rank_of_isUnit B ((Matrix.isUnit_iff_isUnit_det B).mpr hB), Fintype.card_fin]

end ZeroPadMatrix

/-! ### 2. Star-Congruence and Singular Rank Orbits -/

section StarCongruence

/-- Left star-congruence action `(g, B) ↦ g * B * gᴴ` on square `n × n` matrices. -/
@[expose]
def starCongr {n E : Type*} [Fintype n] [Semiring E] [StarRing E]
    (g B : Matrix n n E) : Matrix n n E :=
  g * B * gᴴ

/-- Definitional unfolding of `PaperLib.Matrix.starCongr`. -/
theorem starCongr_def {n E : Type*} [Fintype n] [Semiring E] [StarRing E]
    (g B : Matrix n n E) : starCongr g B = g * B * gᴴ := rfl

/-- The identity matrix acts trivially under `starCongr`. -/
@[simp]
theorem starCongr_one {n E : Type*} [Fintype n] [DecidableEq n] [Semiring E] [StarRing E]
    (B : Matrix n n E) : starCongr (1 : Matrix n n E) B = B := by
  simp [starCongr]

/-- Left star-congruence of `0` vanishes. -/
@[simp]
theorem starCongr_zero {n E : Type*} [Fintype n] [Semiring E] [StarRing E]
    (g : Matrix n n E) : starCongr g (0 : Matrix n n E) = 0 := by
  simp [starCongr]

/-- Left action law `starCongr (g₁ * g₂) B = starCongr g₁ (starCongr g₂ B)`. -/
theorem starCongr_mul {n E : Type*} [Fintype n] [Semiring E] [StarRing E]
    (g₁ g₂ B : Matrix n n E) :
    starCongr (g₁ * g₂) B = starCongr g₁ (starCongr g₂ B) := by
  simp [starCongr, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Left star-congruence preserves Hermitian matrices. -/
theorem isHermitian_starCongr {n E : Type*} [Fintype n] [Semiring E] [StarRing E]
    (g : Matrix n n E) {B : Matrix n n E} (hB : B.IsHermitian) :
    (starCongr g B).IsHermitian := by
  change (g * B * gᴴ)ᴴ = g * B * gᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hB.eq, Matrix.mul_assoc]

/-- Determinant scaling identity under star-congruence. -/
theorem det_starCongr {n E : Type*} [Fintype n] [DecidableEq n] [CommRing E] [StarRing E]
    (g B : Matrix n n E) : (starCongr g B).det = g.det * B.det * star g.det := by
  simp [starCongr, Matrix.det_mul, Matrix.det_conjTranspose]

/-- Star-congruence never increases matrix rank over a field. -/
theorem rank_starCongr_le {n E : Type*} [Fintype n] [Field E] [StarRing E]
    (g B : Matrix n n E) : (starCongr g B).rank ≤ B.rank :=
  le_trans (Matrix.rank_mul_le_left (g * B) gᴴ) (Matrix.rank_mul_le_right g B)

/-- Invertible star-congruence preserves matrix rank over a field with involutive star. -/
theorem rank_starCongr_of_isUnit {n E : Type*} [Fintype n] [DecidableEq n] [Field E] [StarRing E]
    {g : Matrix n n E} (hg : IsUnit g.det) (B : Matrix n n E) :
    (starCongr g B).rank = B.rank := by
  have hRec : B = starCongr g⁻¹ (starCongr g B) := by
    rw [← starCongr_mul, Matrix.nonsing_inv_mul g hg, starCongr_one]
  apply le_antisymm (rank_starCongr_le g B)
  conv_lhs => rw [hRec]
  exact rank_starCongr_le g⁻¹ (starCongr g B)

/-- Star-congruence of a strictly singular (`r < m`) zero-padded nonsingular Hermitian `r × r` core
by an invertible `m × m` matrix produces a Hermitian matrix of determinant `0` and rank `r`. -/
theorem isHermitian_det_zero_rank_starCongr_diagZeroPad {m r : ℕ} (hr : r < m)
    {E : Type*} [Field E] [StarRing E] {B₀ : Matrix (Fin r) (Fin r) E}
    (hB₀H : B₀.IsHermitian) (hB₀U : IsUnit B₀.det) {g : Matrix (Fin m) (Fin m) E}
    (hgU : IsUnit g.det) :
    (starCongr g (diagZeroPad m r B₀)).IsHermitian ∧
      (starCongr g (diagZeroPad m r B₀)).det = 0 ∧
      (starCongr g (diagZeroPad m r B₀)).rank = r := by
  have hle : r ≤ m := Nat.le_of_lt hr
  refine ⟨isHermitian_starCongr g ((isHermitian_diagZeroPad_iff hle B₀).mpr hB₀H), ?_, ?_⟩
  · rw [det_starCongr, det_diagZeroPad_eq_zero hr]
    ring
  · rw [rank_starCongr_of_isUnit hgU, rank_diagZeroPad_of_isUnit hle hB₀U]

end StarCongruence

/-! ### 3. Hermitian Moment Maps and Unitary Fiber Invariance -/

section MomentGram

/-- Hermitian moment map `μ_J(X) = Xᴴ * J * X` sending `X : Matrix V m E` to `Matrix m m E`. -/
@[expose]
def momentGram {V m E : Type*} [Fintype V] [CommRing E] [StarRing E]
    (J : Matrix V V E) (X : Matrix V m E) : Matrix m m E :=
  Xᴴ * J * X

/-- Definitional unfolding of `PaperLib.Matrix.momentGram`. -/
theorem momentGram_def {V m E : Type*} [Fintype V] [CommRing E] [StarRing E]
    (J : Matrix V V E) (X : Matrix V m E) : momentGram J X = Xᴴ * J * X := rfl

/-- Evaluating `momentGram J` at `0` yields `0`. -/
@[simp]
theorem momentGram_zero_right {V m E : Type*} [Fintype V] [CommRing E] [StarRing E]
    (J : Matrix V V E) : momentGram J (0 : Matrix V m E) = 0 := by
  simp [momentGram]

/-- Evaluating `momentGram 0` yields `0`. -/
@[simp]
theorem momentGram_zero_left {V m E : Type*} [Fintype V] [CommRing E] [StarRing E]
    (X : Matrix V m E) : momentGram (0 : Matrix V V E) X = 0 := by
  simp [momentGram]

/-- Whenever `J` is Hermitian, `momentGram J X` is Hermitian. -/
theorem isHermitian_momentGram {V m E : Type*} [Fintype V] [CommRing E] [StarRing E]
    {J : Matrix V V E} (hJ : J.IsHermitian) (X : Matrix V m E) :
    (momentGram J X).IsHermitian := by
  change (Xᴴ * J * X)ᴴ = Xᴴ * J * X
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hJ.eq, Matrix.mul_assoc]

/-- Right multiplication acts on `momentGram` by star-congruence:
`momentGram J (X * gᴴ) = starCongr g (momentGram J X)`. -/
theorem momentGram_mul_right {V m E : Type*} [Fintype V] [Fintype m] [CommRing E] [StarRing E]
    (J : Matrix V V E) (X : Matrix V m E) (g : Matrix m m E) :
    momentGram J (X * gᴴ) = starCongr g (momentGram J X) := by
  unfold momentGram starCongr
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

/-- Ambient dimension rank bound on `momentGram J X` over any commutative ring satisfying the
strong rank condition. -/
theorem rank_momentGram_le_card {V m E : Type*} [Fintype V] [Fintype m] [CommRing E]
    [StrongRankCondition E] [StarRing E] (J : Matrix V V E) (X : Matrix V m E) :
    (momentGram J X).rank ≤ Fintype.card V := by
  have hFac : momentGram J X = (Xᴴ * J) * X := rfl
  have hWidth : (Xᴴ * J).rank ≤ Fintype.card V := by
    rw [← Matrix.rank_reindex (Fintype.equivFin m) (Fintype.equivFin V) (Xᴴ * J)]
    exact Matrix.rank_le_width _
  rw [hFac]
  exact le_trans (Matrix.rank_mul_le_left (Xᴴ * J) X) hWidth

/-- Half-normalized Hermitian moment map `(2 : E)⁻¹ • (Xᴴ * J * X)` over a field. -/
@[expose]
noncomputable def halfMomentGram {V m E : Type*} [Fintype V] [Field E] [StarRing E]
    (J : Matrix V V E) (X : Matrix V m E) : Matrix m m E :=
  (2 : E)⁻¹ • momentGram J X

/-- Definitional unfolding of `PaperLib.Matrix.halfMomentGram`. -/
theorem halfMomentGram_def {V m E : Type*} [Fintype V] [Field E] [StarRing E]
    (J : Matrix V V E) (X : Matrix V m E) :
    halfMomentGram J X = (2 : E)⁻¹ • momentGram J X := rfl

/-- Evaluating `halfMomentGram J` at `0` yields `0`. -/
@[simp]
theorem halfMomentGram_zero_right {V m E : Type*} [Fintype V] [Field E] [StarRing E]
    (J : Matrix V V E) : halfMomentGram J (0 : Matrix V m E) = 0 := by
  simp [halfMomentGram]

/-- Evaluating `halfMomentGram 0` yields `0`. -/
@[simp]
theorem halfMomentGram_zero_left {V m E : Type*} [Fintype V] [Field E] [StarRing E]
    (X : Matrix V m E) : halfMomentGram (0 : Matrix V V E) X = 0 := by
  simp [halfMomentGram]

/-- Scaling `halfMomentGram` by `2` recovers `momentGram` whenever `(2 : E) ≠ 0`. -/
theorem two_smul_halfMomentGram {V m E : Type*} [Fintype V] [Field E] [StarRing E]
    (h2 : (2 : E) ≠ 0) (J : Matrix V V E) (X : Matrix V m E) :
    (2 : E) • halfMomentGram J X = momentGram J X := by
  rw [halfMomentGram_def, smul_smul, mul_inv_cancel₀ h2, one_smul]

/-- Whenever `J` is Hermitian and `(2 : E) ≠ 0`, `halfMomentGram J X` is Hermitian. -/
theorem isHermitian_halfMomentGram {V m E : Type*} [Fintype V] [Field E] [StarRing E]
    (h2 : (2 : E) ≠ 0) {J : Matrix V V E} (hJ : J.IsHermitian) (X : Matrix V m E) :
    (halfMomentGram J X).IsHermitian := by
  have hStar : star (2 : E)⁻¹ * 2 = 1 := by
    have hEq := congrArg star (mul_inv_cancel₀ h2)
    simpa [star_mul, star_ofNat] using hEq
  have hInvStar : star (2 : E)⁻¹ = (2 : E)⁻¹ := by
    calc
      star (2 : E)⁻¹ = (star (2 : E)⁻¹ * 2) * (2 : E)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ h2, mul_one]
      _ = 1 * (2 : E)⁻¹ := by rw [hStar]
      _ = (2 : E)⁻¹ := one_mul _
  change (halfMomentGram J X)ᴴ = halfMomentGram J X
  rw [halfMomentGram_def, Matrix.conjTranspose_smul, hInvStar, (isHermitian_momentGram hJ X).eq]

/-- Right `GL_m(E)` equivariance of `halfMomentGram` with respect to `starCongr`. -/
theorem halfMomentGram_mul_right {V m E : Type*} [Fintype V] [Fintype m] [Field E] [StarRing E]
    (J : Matrix V V E) (X : Matrix V m E) (g : Matrix m m E) :
    halfMomentGram J (X * gᴴ) = starCongr g (halfMomentGram J X) := by
  rw [halfMomentGram_def, halfMomentGram_def, momentGram_mul_right, starCongr_def, starCongr_def,
    Matrix.mul_smul, Matrix.smul_mul]

/-- Ambient dimension rank bound on `halfMomentGram J X` over any field. -/
theorem rank_halfMomentGram_le_card {V m E : Type*} [Fintype V] [Fintype m] [Field E] [StarRing E]
    (J : Matrix V V E) (X : Matrix V m E) :
    (halfMomentGram J X).rank ≤ Fintype.card V := by
  let M : Matrix m V E := (2 : E)⁻¹ • (Xᴴ * J)
  have hFac : halfMomentGram J X = M * X := by
    simp [halfMomentGram, momentGram, M, Matrix.smul_mul]
  have hWidth : M.rank ≤ Fintype.card V := by
    rw [← Matrix.rank_reindex (Fintype.equivFin m) (Fintype.equivFin V) M]
    exact Matrix.rank_le_width _
  rw [hFac]
  exact le_trans (Matrix.rank_mul_le_left M X) hWidth

/-- Predicate asserting that `u` is an invertible unitary automorphism preserving `J`. -/
@[expose]
def IsUnitaryAutomorphism {V E : Type*} [Fintype V] [DecidableEq V] [CommRing E] [StarRing E]
    (J u : Matrix V V E) : Prop :=
  uᴴ * J * u = J ∧ IsUnit u.det

/-- Unfolding characterization of `PaperLib.Matrix.IsUnitaryAutomorphism`. -/
theorem isUnitaryAutomorphism_iff {V E : Type*} [Fintype V] [DecidableEq V] [CommRing E]
    [StarRing E] (J u : Matrix V V E) :
    IsUnitaryAutomorphism J u ↔ uᴴ * J * u = J ∧ IsUnit u.det := Iff.rfl

/-- The identity matrix is a unitary automorphism of every `J`. -/
theorem isUnitaryAutomorphism_one {V E : Type*} [Fintype V] [DecidableEq V] [CommRing E]
    [StarRing E] (J : Matrix V V E) : IsUnitaryAutomorphism J 1 :=
  ⟨by simp, by simp⟩

/-- Composition of unitary automorphisms of `J` is a unitary automorphism of `J`. -/
theorem IsUnitaryAutomorphism.mul {V E : Type*} [Fintype V] [DecidableEq V] [CommRing E]
    [StarRing E] {J u v : Matrix V V E} (hu : IsUnitaryAutomorphism J u)
    (hv : IsUnitaryAutomorphism J v) : IsUnitaryAutomorphism J (u * v) := by
  refine ⟨?_, ?_⟩
  · calc
      (u * v)ᴴ * J * (u * v) = vᴴ * (uᴴ * J * u) * v := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = vᴴ * J * v := by rw [hu.1]
      _ = J := hv.1
  · rw [Matrix.det_mul]
    exact hu.2.mul hv.2

/-- The nonsingular inverse of a unitary automorphism of `J` is again a unitary automorphism. -/
theorem IsUnitaryAutomorphism.inv {V E : Type*} [Fintype V] [DecidableEq V] [CommRing E]
    [StarRing E] {J u : Matrix V V E} (hu : IsUnitaryAutomorphism J u) :
    IsUnitaryAutomorphism J u⁻¹ := by
  have hDetInv : IsUnit u⁻¹.det := by
    rw [Matrix.det_nonsing_inv]
    exact IsUnit.ringInverse hu.2
  have hUnit : (u⁻¹)ᴴ * J * u⁻¹ = J := by
    calc
      (u⁻¹)ᴴ * J * u⁻¹ = (u⁻¹)ᴴ * (uᴴ * J * u) * u⁻¹ := by rw [hu.1]
      _ = ((u⁻¹)ᴴ * uᴴ) * J * (u * u⁻¹) := by simp only [Matrix.mul_assoc]
      _ = (u * u⁻¹)ᴴ * J * (u * u⁻¹) := by rw [← Matrix.conjTranspose_mul]
      _ = J := by rw [Matrix.mul_nonsing_inv u hu.2, Matrix.conjTranspose_one,
        Matrix.one_mul, Matrix.mul_one]
  exact ⟨hUnit, hDetInv⟩

/-- Left invariance of `momentGram J` under any unitary automorphism of `J`. -/
theorem momentGram_unitary_left {V m E : Type*} [Fintype V] [DecidableEq V] [CommRing E]
    [StarRing E] {J u : Matrix V V E} (hu : IsUnitaryAutomorphism J u) (X : Matrix V m E) :
    momentGram J (u * X) = momentGram J X := by
  unfold momentGram
  calc
    (u * X)ᴴ * J * (u * X) = Xᴴ * (uᴴ * J * u) * X := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = Xᴴ * J * X := by rw [hu.1]

/-- Left invariance of `halfMomentGram J` under any unitary automorphism of `J`. -/
theorem halfMomentGram_unitary_left {V m E : Type*} [Fintype V] [DecidableEq V] [Field E]
    [StarRing E] {J u : Matrix V V E} (hu : IsUnitaryAutomorphism J u) (X : Matrix V m E) :
    halfMomentGram J (u * X) = halfMomentGram J X := by
  rw [halfMomentGram_def, halfMomentGram_def, momentGram_unitary_left hu]

/-- Ambient `Set`-level moment fiber `{X | momentGram J X = β}`. -/
@[expose]
def momentFiberSet {V m E : Type*} [Fintype V] [CommRing E] [StarRing E]
    (J : Matrix V V E) (β : Matrix m m E) : Set (Matrix V m E) :=
  { X | momentGram J X = β }

/-- Membership characterization for `PaperLib.Matrix.momentFiberSet`. -/
@[simp]
theorem mem_momentFiberSet_iff {V m E : Type*} [Fintype V] [CommRing E] [StarRing E]
    (J : Matrix V V E) (β : Matrix m m E) (X : Matrix V m E) :
    X ∈ momentFiberSet J β ↔ momentGram J X = β := Iff.rfl

/-- Ambient `Set`-level half-normalized moment fiber `{X | halfMomentGram J X = β}`. -/
@[expose]
noncomputable def halfMomentFiberSet {V m E : Type*} [Fintype V] [Field E] [StarRing E]
    (J : Matrix V V E) (β : Matrix m m E) : Set (Matrix V m E) :=
  { X | halfMomentGram J X = β }

/-- Membership characterization for `PaperLib.Matrix.halfMomentFiberSet`. -/
@[simp]
theorem mem_halfMomentFiberSet_iff {V m E : Type*} [Fintype V] [Field E] [StarRing E]
    (J : Matrix V V E) (β : Matrix m m E) (X : Matrix V m E) :
    X ∈ halfMomentFiberSet J β ↔ halfMomentGram J X = β := Iff.rfl

private theorem mul_left_image_fiberSet {V m E : Type*} [Fintype V] [DecidableEq V] [CommRing E]
    {u : Matrix V V E} (hu : IsUnit u.det) {B : Type*} (μ : Matrix V m E → B)
    (hμ : ∀ X, μ (u * X) = μ X) (β : B) :
    (fun X : Matrix V m E => u * X) '' { X | μ X = β } = { X | μ X = β } := by
  ext Y
  refine ⟨fun ⟨X, hX, hXY⟩ => hXY ▸ ((hμ X).trans hX), fun hY => ?_⟩
  have hCancel : u * (u⁻¹ * Y) = Y := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv u hu, Matrix.one_mul]
  have hInv : μ (u⁻¹ * Y) = β := by
    calc
      μ (u⁻¹ * Y) = μ (u * (u⁻¹ * Y)) := (hμ (u⁻¹ * Y)).symm
      _ = μ Y := by rw [hCancel]
      _ = β := hY
  exact ⟨u⁻¹ * Y, hInv, hCancel⟩

/-- Unitary stability of the ambient fiber `momentFiberSet J β`. -/
theorem momentFiberSet_unitary_image {V m E : Type*} [Fintype V] [DecidableEq V] [CommRing E]
    [StarRing E] {J u : Matrix V V E} (hu : IsUnitaryAutomorphism J u) (β : Matrix m m E) :
    (fun X : Matrix V m E => u * X) '' momentFiberSet J β = momentFiberSet J β :=
  mul_left_image_fiberSet hu.2 (momentGram J) (momentGram_unitary_left hu) β

/-- Unitary stability of the ambient fiber `halfMomentFiberSet J β`. -/
theorem halfMomentFiberSet_unitary_image {V m E : Type*} [Fintype V] [DecidableEq V] [Field E]
    [StarRing E] {J u : Matrix V V E} (hu : IsUnitaryAutomorphism J u) (β : Matrix m m E) :
    (fun X : Matrix V m E => u * X) '' halfMomentFiberSet J β = halfMomentFiberSet J β :=
  mul_left_image_fiberSet hu.2 (halfMomentGram J) (halfMomentGram_unitary_left hu) β

/-- Finite Hermitian moment fiber `{X ∈ S | momentGram J X = β}` inside `S`. -/
@[expose]
def momentFiber {V m E : Type*} [Fintype V] [CommRing E] [StarRing E]
    [DecidableEq (Matrix m m E)] (J : Matrix V V E) (S : Finset (Matrix V m E))
    (β : Matrix m m E) : Finset (Matrix V m E) :=
  S.filter (fun X => momentGram J X = β)

/-- Membership characterization for `PaperLib.Matrix.momentFiber`. -/
theorem mem_momentFiber_iff {V m E : Type*} [Fintype V] [CommRing E] [StarRing E]
    [DecidableEq (Matrix m m E)] (J : Matrix V V E) (S : Finset (Matrix V m E))
    (β : Matrix m m E) (X : Matrix V m E) :
    X ∈ momentFiber J S β ↔ X ∈ S ∧ momentGram J X = β :=
  Finset.mem_filter

/-- Finite half-normalized Hermitian moment fiber `{X ∈ S | halfMomentGram J X = β}` inside `S`. -/
@[expose]
noncomputable def halfMomentFiber {V m E : Type*} [Fintype V] [Field E] [StarRing E]
    [DecidableEq (Matrix m m E)] (J : Matrix V V E) (S : Finset (Matrix V m E))
    (β : Matrix m m E) : Finset (Matrix V m E) :=
  S.filter (fun X => halfMomentGram J X = β)

/-- Membership characterization for `PaperLib.Matrix.halfMomentFiber`. -/
theorem mem_halfMomentFiber_iff {V m E : Type*} [Fintype V] [Field E] [StarRing E]
    [DecidableEq (Matrix m m E)] (J : Matrix V V E) (S : Finset (Matrix V m E))
    (β : Matrix m m E) (X : Matrix V m E) :
    X ∈ halfMomentFiber J S β ↔ X ∈ S ∧ halfMomentGram J X = β :=
  Finset.mem_filter

private theorem mul_left_image_finset_fiber {V m E B : Type*} [Fintype V] [DecidableEq V]
    [CommRing E] [DecidableEq (Matrix V m E)] [DecidableEq B]
    {u : Matrix V V E} (hu : IsUnit u.det) {S : Finset (Matrix V m E)}
    (hS : ∀ X, X ∈ S ↔ u * X ∈ S) (μ : Matrix V m E → B)
    (hμ : ∀ X, μ (u * X) = μ X) (β : B) :
    (S.filter (fun X => μ X = β)).image (fun X => u * X) = S.filter (fun X => μ X = β) := by
  ext Y
  simp only [Finset.mem_image, Finset.mem_filter]
  refine ⟨fun ⟨X, ⟨hXS, hXμ⟩, hXY⟩ => hXY ▸ ⟨(hS X).mp hXS, (hμ X).trans hXμ⟩,
    fun ⟨hYS, hYμ⟩ => ?_⟩
  have hCancel : u * (u⁻¹ * Y) = Y := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv u hu, Matrix.one_mul]
  have hInvμ : μ (u⁻¹ * Y) = β := by
    calc
      μ (u⁻¹ * Y) = μ (u * (u⁻¹ * Y)) := (hμ (u⁻¹ * Y)).symm
      _ = μ Y := by rw [hCancel]
      _ = β := hYμ
  exact ⟨u⁻¹ * Y, ⟨(hS (u⁻¹ * Y)).mpr (hCancel.symm ▸ hYS), hInvμ⟩, hCancel⟩

private theorem sum_finset_fiber_mul_left {V m E B M : Type*} [Fintype V] [DecidableEq V]
    [CommRing E] [DecidableEq B] [AddCommMonoid M]
    {u : Matrix V V E} (hu : IsUnit u.det) {S : Finset (Matrix V m E)}
    (hS : ∀ X, X ∈ S ↔ u * X ∈ S) (μ : Matrix V m E → B)
    (hμ : ∀ X, μ (u * X) = μ X) (β : B) (φ : Matrix V m E → M) :
    ∑ X ∈ S.filter (fun X => μ X = β), φ (u * X) =
      ∑ X ∈ S.filter (fun X => μ X = β), φ X := by
  classical
  have hInj : Function.Injective (fun X : Matrix V m E => u * X) := fun X₁ X₂ hEq => by
    dsimp only at hEq
    calc
      X₁ = u⁻¹ * (u * X₁) := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul u hu, Matrix.one_mul]
      _ = u⁻¹ * (u * X₂) := by rw [hEq]
      _ = X₂ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul u hu, Matrix.one_mul]
  rw [← Finset.sum_image (f := φ) (s := S.filter (fun X => μ X = β)) (g := fun X => u * X)
    (fun X₁ _ X₂ _ hEq => hInj hEq), mul_left_image_finset_fiber hu hS μ hμ β]

/-- Unitary stability of `momentFiber J S β` under any `u` preserving `J` and stabilizing `S`. -/
theorem momentFiber_unitary_image {V m E : Type*} [Fintype V] [DecidableEq V] [CommRing E]
    [StarRing E] [DecidableEq (Matrix V m E)] [DecidableEq (Matrix m m E)]
    {J u : Matrix V V E} (hu : IsUnitaryAutomorphism J u) {S : Finset (Matrix V m E)}
    (hS : ∀ X, X ∈ S ↔ u * X ∈ S) (β : Matrix m m E) :
    (momentFiber J S β).image (fun X => u * X) = momentFiber J S β :=
  mul_left_image_finset_fiber hu.2 hS (momentGram J) (momentGram_unitary_left hu) β

/-- Unitary invariance of finite sums over `momentFiber J S β` into any commutative additive
monoid `M`. -/
theorem sum_momentFiber_unitary_invariant {V m E M : Type*} [Fintype V] [DecidableEq V]
    [CommRing E] [StarRing E] [DecidableEq (Matrix m m E)] [AddCommMonoid M]
    {J u : Matrix V V E} (hu : IsUnitaryAutomorphism J u) {S : Finset (Matrix V m E)}
    (hS : ∀ X, X ∈ S ↔ u * X ∈ S) (β : Matrix m m E) (φ : Matrix V m E → M) :
    ∑ X ∈ momentFiber J S β, φ (u * X) = ∑ X ∈ momentFiber J S β, φ X :=
  sum_finset_fiber_mul_left hu.2 hS (momentGram J) (momentGram_unitary_left hu) β φ

/-- Unitary stability of `halfMomentFiber J S β` under any `u` preserving `J` and stabilizing
`S`. -/
theorem halfMomentFiber_unitary_image {V m E : Type*} [Fintype V] [DecidableEq V] [Field E]
    [StarRing E] [DecidableEq (Matrix V m E)] [DecidableEq (Matrix m m E)]
    {J u : Matrix V V E} (hu : IsUnitaryAutomorphism J u) {S : Finset (Matrix V m E)}
    (hS : ∀ X, X ∈ S ↔ u * X ∈ S) (β : Matrix m m E) :
    (halfMomentFiber J S β).image (fun X => u * X) = halfMomentFiber J S β :=
  mul_left_image_finset_fiber hu.2 hS (halfMomentGram J) (halfMomentGram_unitary_left hu) β

/-- Unitary invariance of finite sums over `halfMomentFiber J S β` into any commutative additive
monoid `M`. -/
theorem sum_halfMomentFiber_unitary_invariant {V m E M : Type*} [Fintype V] [DecidableEq V]
    [Field E] [StarRing E] [DecidableEq (Matrix m m E)] [AddCommMonoid M]
    {J u : Matrix V V E} (hu : IsUnitaryAutomorphism J u) {S : Finset (Matrix V m E)}
    (hS : ∀ X, X ∈ S ↔ u * X ∈ S) (β : Matrix m m E) (φ : Matrix V m E → M) :
    ∑ X ∈ halfMomentFiber J S β, φ (u * X) = ∑ X ∈ halfMomentFiber J S β, φ X :=
  sum_finset_fiber_mul_left hu.2 hS (halfMomentGram J) (halfMomentGram_unitary_left hu) β φ

end MomentGram

/-! ### 4. Rank and Signature Positivity Obstructions -/

section Obstructions

/-- Rank barrier on `momentFiberSet`: `Fintype.card V < β.rank` forces an empty fiber. -/
theorem momentFiberSet_eq_empty_of_card_lt_rank {V m E : Type*} [Fintype V] [Fintype m]
    [CommRing E] [StrongRankCondition E] [StarRing E] (J : Matrix V V E) {β : Matrix m m E}
    (hRank : Fintype.card V < β.rank) : momentFiberSet J β = ∅ := by
  ext X
  simp only [mem_momentFiberSet_iff, Set.mem_empty_iff_false, iff_false]
  intro hEq
  have hBound := rank_momentGram_le_card J X
  rw [hEq] at hBound
  omega

/-- Rank barrier on `momentFiber`: `Fintype.card V < β.rank` forces an empty finite fiber. -/
theorem momentFiber_eq_empty_of_card_lt_rank {V m E : Type*} [Fintype V] [Fintype m] [CommRing E]
    [StrongRankCondition E] [StarRing E] [DecidableEq (Matrix m m E)] (J : Matrix V V E)
    (S : Finset (Matrix V m E)) {β : Matrix m m E} (hRank : Fintype.card V < β.rank) :
    momentFiber J S β = ∅ := by
  rw [momentFiber, Finset.filter_eq_empty_iff]
  intro X _ hEq
  have hBound := rank_momentGram_le_card J X
  rw [hEq] at hBound
  omega

/-- Rank barrier on `halfMomentFiberSet`: `Fintype.card V < β.rank` forces an empty fiber. -/
theorem halfMomentFiberSet_eq_empty_of_card_lt_rank {V m E : Type*} [Fintype V] [Fintype m]
    [Field E] [StarRing E] (J : Matrix V V E) {β : Matrix m m E}
    (hRank : Fintype.card V < β.rank) : halfMomentFiberSet J β = ∅ := by
  ext X
  simp only [mem_halfMomentFiberSet_iff, Set.mem_empty_iff_false, iff_false]
  intro hEq
  have hBound := rank_halfMomentGram_le_card J X
  rw [hEq] at hBound
  omega

/-- Rank barrier on `halfMomentFiber`: `Fintype.card V < β.rank` forces an empty finite fiber. -/
theorem halfMomentFiber_eq_empty_of_card_lt_rank {V m E : Type*} [Fintype V] [Fintype m]
    [Field E] [StarRing E] [DecidableEq (Matrix m m E)] (J : Matrix V V E)
    (S : Finset (Matrix V m E)) {β : Matrix m m E} (hRank : Fintype.card V < β.rank) :
    halfMomentFiber J S β = ∅ := by
  rw [halfMomentFiber, Finset.filter_eq_empty_iff]
  intro X _ hEq
  have hBound := rank_halfMomentGram_le_card J X
  rw [hEq] at hBound
  omega

/-- Entrywise expansion of `momentGram (Matrix.diagonal d) X`. -/
theorem momentGram_diagonal_apply {V m E : Type*} [Fintype V] [DecidableEq V] [CommRing E]
    [StarRing E] (d : V → E) (X : Matrix V m E) (i j : m) :
    momentGram (Matrix.diagonal d) X i j = ∑ a : V, d a * (star (X a i) * X a j) := by
  unfold momentGram
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_apply, Matrix.mul_apply, Finset.sum_eq_single a]
  · rw [Matrix.diagonal_apply_eq]
    ring
  · exact fun b _ hba => by simp [Matrix.diagonal_apply_ne, Ne.symm hba]
  · exact fun haNot => False.elim (haNot (Finset.mem_univ a))

/-- Entrywise expansion of `halfMomentGram (Matrix.diagonal d) X`. -/
theorem halfMomentGram_diagonal_apply {V m E : Type*} [Fintype V] [DecidableEq V] [Field E]
    [StarRing E] (d : V → E) (X : Matrix V m E) (i j : m) :
    halfMomentGram (Matrix.diagonal d) X i j =
      (2 : E)⁻¹ * ∑ a : V, d a * (star (X a i) * X a j) := by
  rw [halfMomentGram_def, Matrix.smul_apply, smul_eq_mul, momentGram_diagonal_apply]

/-- Over any `RCLike` field `𝕜`, every diagonal entry of `momentGram (diagonal w) X` has
nonnegative real part whenever `∀ a, 0 ≤ w a`. -/
theorem re_momentGram_diagonal_nonneg {V m 𝕜 : Type*} [Fintype V] [DecidableEq V] [RCLike 𝕜]
    {w : V → ℝ} (hw : ∀ a : V, 0 ≤ w a) (X : Matrix V m 𝕜) (i : m) :
    0 ≤ RCLike.re (momentGram (Matrix.diagonal (fun a => (w a : 𝕜))) X i i) := by
  rw [momentGram_diagonal_apply, map_sum]
  refine Finset.sum_nonneg fun a _ => ?_
  rw [RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero]
  have hSq : RCLike.re (star (X a i) * X a i) = ‖X a i‖ ^ 2 := by
    change RCLike.re ((starRingEnd 𝕜) (X a i) * X a i) = ‖X a i‖ ^ 2
    rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [hSq]
  exact mul_nonneg (hw a) (sq_nonneg _)

/-- Over any `RCLike` field `𝕜`, every diagonal entry of `halfMomentGram (diagonal w) X` has
nonnegative real part whenever `∀ a, 0 ≤ w a`. -/
theorem re_halfMomentGram_diagonal_nonneg {V m 𝕜 : Type*} [Fintype V] [DecidableEq V] [RCLike 𝕜]
    {w : V → ℝ} (hw : ∀ a : V, 0 ≤ w a) (X : Matrix V m 𝕜) (i : m) :
    0 ≤ RCLike.re (halfMomentGram (Matrix.diagonal (fun a => (w a : 𝕜))) X i i) := by
  have hHalf : (2 : 𝕜)⁻¹ = ((1 / 2 : ℝ) : 𝕜) := by push_cast; norm_num
  rw [halfMomentGram_def, Matrix.smul_apply, smul_eq_mul, hHalf, RCLike.mul_re, RCLike.ofReal_re,
    RCLike.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (by norm_num) (re_momentGram_diagonal_nonneg hw X i)

/-- Signature positivity obstruction for `momentFiber`: if `∀ a, 0 ≤ w a` and some diagonal
entry of `β` has negative real part, the fiber `momentFiber (diagonal w) S β` is empty. -/
theorem momentFiber_eq_empty_of_re_lt_zero {V m 𝕜 : Type*} [Fintype V] [DecidableEq V]
    [RCLike 𝕜] [DecidableEq (Matrix m m 𝕜)] {w : V → ℝ} (hw : ∀ a : V, 0 ≤ w a)
    (S : Finset (Matrix V m 𝕜)) {β : Matrix m m 𝕜} (hNeg : ∃ i : m, RCLike.re (β i i) < 0) :
    momentFiber (Matrix.diagonal (fun a => (w a : 𝕜))) S β = ∅ := by
  rcases hNeg with ⟨i₀, hi₀⟩
  rw [momentFiber, Finset.filter_eq_empty_iff]
  intro X _ hEq
  have hNonneg := re_momentGram_diagonal_nonneg hw X i₀
  rw [hEq] at hNonneg
  linarith

/-- Signature positivity obstruction for `halfMomentFiber`: if `∀ a, 0 ≤ w a` and some
diagonal entry of `β` has negative real part, the fiber `halfMomentFiber (diagonal w) S β` is
empty. -/
theorem halfMomentFiber_eq_empty_of_re_lt_zero {V m 𝕜 : Type*} [Fintype V] [DecidableEq V]
    [RCLike 𝕜] [DecidableEq (Matrix m m 𝕜)] {w : V → ℝ} (hw : ∀ a : V, 0 ≤ w a)
    (S : Finset (Matrix V m 𝕜)) {β : Matrix m m 𝕜} (hNeg : ∃ i : m, RCLike.re (β i i) < 0) :
    halfMomentFiber (Matrix.diagonal (fun a => (w a : 𝕜))) S β = ∅ := by
  rcases hNeg with ⟨i₀, hi₀⟩
  rw [halfMomentFiber, Finset.filter_eq_empty_iff]
  intro X _ hEq
  have hNonneg := re_halfMomentGram_diagonal_nonneg hw X i₀
  rw [hEq] at hNonneg
  linarith

end Obstructions

/-! ### 5. Non-Vacuity and Sharpness Checks -/

section Checks

private noncomputable example :
    let B₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, Complex.I], ![-Complex.I, 2]]
    let g : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![1, Complex.I, 1]]
    let B := starCongr g (diagZeroPad 3 2 B₀)
    B.IsHermitian ∧ B.det = 0 ∧ B.rank = 2 := by
  intro B₀ g B
  have hB₀H : B₀.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B₀]
  have hB₀U : IsUnit B₀.det := by
    rw [Matrix.det_fin_two, isUnit_iff_ne_zero]
    norm_num [B₀]
  have hgU : IsUnit g.det := by
    rw [Matrix.det_fin_three, isUnit_iff_ne_zero]
    norm_num [g]
  exact isHermitian_det_zero_rank_starCongr_diagZeroPad (by decide : 2 < 3) hB₀H hB₀U hgU

private example :
    let J : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 2, 2]
    let u : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of ![![1, 0, 0], ![0, 0, -Complex.I], ![0, Complex.I, 0]]
    J.IsHermitian ∧ IsUnitaryAutomorphism J u := by
  intro J u
  refine ⟨Matrix.isHermitian_diagonal_iff.mpr fun i => by fin_cases i <;> simp, ⟨?_, ?_⟩⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, u, Matrix.mul_apply, Fin.sum_univ_three, Complex.ext_iff]
  · rw [Matrix.det_fin_three, isUnit_iff_ne_zero]
    simp [u]

private example :
    let w : Fin 2 → ℝ := ![1, 3]
    let β : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 2]
    momentFiber (Matrix.diagonal w)
      ({(1 : Matrix (Fin 2) (Fin 2) ℝ)} : Finset (Matrix (Fin 2) (Fin 2) ℝ)) β = ∅ := by
  intro w β
  have hw : ∀ a : Fin 2, 0 ≤ w a := fun a => by fin_cases a <;> norm_num [w]
  exact momentFiber_eq_empty_of_re_lt_zero hw _ ⟨0, by simp [β]⟩

end Checks

end PaperLib.Matrix

end
