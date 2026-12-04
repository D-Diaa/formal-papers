/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Structural Combinatorics of Concrete Symmetric Tensor Star-Categories

Elementary matrix combinatorics for concrete symmetric tensor `⋆`-categories over `ℂ^N` used in
the proof of the Woronowicz--Malacarne Tannaka--Krein category reconstruction theorem:

1. **Signed multi-index operations and horizontal tensor products**:
   Prefix/suffix splitting (`tannakaSplitL`, `tannakaSplitR`), concatenation (`tannakaJoinIdx`),
   horizontal Kronecker product (`tannakaTensorHom`), and mixed tensor powers
   (`tannakaTensorPower`).
2. **Permutation matrices and structural morphisms**:
   Uniform permutation matrices (`permMat`) yield block swaps (`tannakaBlockSwap`), word duality
   caps (`capWord`), entrywise conjugation (`tannakaConjMat`), and Frobenius reciprocity
   (`tannakaVecMat` / `tannakaUnvecMat` and `tannakaVecMatL` / `tannakaUnvecMatL`) inside every
   concrete symmetric tensor `⋆`-category `C`.

## Main results

* `PaperLib.RepresentationTheory.Compact.tannakaBlockSwap_mem`:
  block-swap matrices lie in every concrete symmetric tensor `⋆`-category.
* `PaperLib.RepresentationTheory.Compact.tannakaConjMat_mem`:
  concrete symmetric tensor `⋆`-categories are closed under entrywise conjugation.
* `PaperLib.RepresentationTheory.Compact.tannakaUnvecMat_mem`,
  `PaperLib.RepresentationTheory.Compact.tannakaVecMatL_mem`,
  `PaperLib.RepresentationTheory.Compact.tannakaUnvecMatL_mem`:
  Frobenius reciprocity preserves membership in concrete symmetric tensor `⋆`-categories.

## References

* S. L. Woronowicz, *Tannaka--Krein duality for compact matrix pseudogroups. Twisted SU(N) groups*,
  Invent. Math. 93 (1988), no. 1, 35--76, Theorem 1.3, `doi:10.1007/bf01393687`.
* S. Malacarne, *Woronowicz Tannaka--Krein duality and free orthogonal quantum groups*,
  Math. Scand. 122 (2018), no. 1, 151--160, Theorem 4.2, `doi:10.7146/math.scand.a-97320`.
-/

public section

namespace PaperLib.RepresentationTheory.Compact

open scoped Matrix

/-- Signed multi-indices `Fin w.length → Fin N` for a signed word `w : List Bool`. -/
abbrev TannakaIdx (N : ℕ) (w : List Bool) : Type :=
  Fin w.length → Fin N

/-- Rectangular complex matrices from `(ℂ^N)^{⊗ k}` to `(ℂ^N)^{⊗ l}`. -/
abbrev TannakaMat (N : ℕ) (k l : List Bool) : Type :=
  Matrix (TannakaIdx N l) (TannakaIdx N k) ℂ

/-- Square complex matrices on `(ℂ^N)^{⊗ w}`. -/
abbrev TannakaEndM (N : ℕ) (w : List Bool) : Type :=
  TannakaMat N w w

/-- Polarity action of `Bool` on `ℂ`: identity on `false`, conjugation on `true`. -/
@[expose]
def tannakaPolApply (b : Bool) (z : ℂ) : ℂ :=
  if b then star z else z

/-- `tannakaPolApply` on `false` is the identity. -/
@[simp]
theorem tannakaPolApply_false (z : ℂ) : tannakaPolApply false z = z :=
  rfl

/-- `tannakaPolApply` on `true` is complex conjugation. -/
@[simp]
theorem tannakaPolApply_true (z : ℂ) : tannakaPolApply true z = star z :=
  rfl

private lemma star_tannakaPolApply (b : Bool) (z : ℂ) :
    star (tannakaPolApply b z) = tannakaPolApply (!b) z := by
  cases b <;> simp

/-- Prefix restriction of a multi-index on `w₁ ++ w₂`. -/
@[expose]
def tannakaSplitL {N : ℕ} {w₁ w₂ : List Bool} (i : TannakaIdx N (w₁ ++ w₂)) : TannakaIdx N w₁ :=
  fun r ↦ i ⟨r.1, by rw [List.length_append]; omega⟩

/-- Entry formula for `tannakaSplitL`. -/
theorem tannakaSplitL_apply {N : ℕ} {w₁ w₂ : List Bool} (i : TannakaIdx N (w₁ ++ w₂))
    (r : Fin w₁.length) :
    tannakaSplitL i r = i ⟨r.1, by rw [List.length_append]; omega⟩ :=
  rfl

/-- Suffix restriction of a multi-index on `w₁ ++ w₂`. -/
@[expose]
def tannakaSplitR {N : ℕ} {w₁ w₂ : List Bool} (i : TannakaIdx N (w₁ ++ w₂)) : TannakaIdx N w₂ :=
  fun r ↦ i ⟨w₁.length + r.1, by rw [List.length_append]; omega⟩

/-- Entry formula for `tannakaSplitR`. -/
theorem tannakaSplitR_apply {N : ℕ} {w₁ w₂ : List Bool} (i : TannakaIdx N (w₁ ++ w₂))
    (r : Fin w₂.length) :
    tannakaSplitR i r = i ⟨w₁.length + r.1, by rw [List.length_append]; omega⟩ :=
  rfl

/-- Concatenation of multi-indices on `w₁` and `w₂`. -/
@[expose]
def tannakaJoinIdx {N : ℕ} {w₁ w₂ : List Bool} (i₁ : TannakaIdx N w₁) (i₂ : TannakaIdx N w₂) :
    TannakaIdx N (w₁ ++ w₂) :=
  fun r ↦
    if hr : r.1 < w₁.length then i₁ ⟨r.1, hr⟩
    else i₂ ⟨r.1 - w₁.length, by
      have h : r.1 < w₁.length + w₂.length := List.length_append ▸ r.2
      omega⟩

/-- Prefix of a concatenated multi-index. -/
@[simp]
theorem tannakaSplitL_joinIdx {N : ℕ} {w₁ w₂ : List Bool}
    (i₁ : TannakaIdx N w₁) (i₂ : TannakaIdx N w₂) :
    tannakaSplitL (tannakaJoinIdx i₁ i₂) = i₁ := by
  ext r
  simp [tannakaSplitL, tannakaJoinIdx, r.2]

/-- Suffix of a concatenated multi-index. -/
@[simp]
theorem tannakaSplitR_joinIdx {N : ℕ} {w₁ w₂ : List Bool}
    (i₁ : TannakaIdx N w₁) (i₂ : TannakaIdx N w₂) :
    tannakaSplitR (tannakaJoinIdx i₁ i₂) = i₂ := by
  ext r
  dsimp only [tannakaSplitR, tannakaJoinIdx]
  have hnot : ¬ (w₁.length + r.1 < w₁.length) := by omega
  simp [hnot]

/-- Reconstructing a multi-index from its prefix and suffix. -/
@[simp]
theorem tannakaJoinIdx_split {N : ℕ} {w₁ w₂ : List Bool} (i : TannakaIdx N (w₁ ++ w₂)) :
    tannakaJoinIdx (tannakaSplitL i) (tannakaSplitR i) = i := by
  funext r
  dsimp only [tannakaJoinIdx, tannakaSplitL, tannakaSplitR]
  by_cases hr : r.1 < w₁.length
  · simp [hr]
  · simp only [hr, ↓reduceDIte]
    exact congrArg i (Fin.ext (by dsimp; omega))

/-- Bijection between multi-indices on `w₁ ++ w₂` and pairs of multi-indices. -/
@[expose]
def tannakaSplitEquiv (N : ℕ) (w₁ w₂ : List Bool) :
    TannakaIdx N (w₁ ++ w₂) ≃ TannakaIdx N w₁ × TannakaIdx N w₂ where
  toFun i := (tannakaSplitL i, tannakaSplitR i)
  invFun p := tannakaJoinIdx p.1 p.2
  left_inv := tannakaJoinIdx_split
  right_inv p := Prod.ext (tannakaSplitL_joinIdx p.1 p.2) (tannakaSplitR_joinIdx p.1 p.2)

/-- Inverse formula for `tannakaSplitEquiv`. -/
@[simp]
theorem tannakaSplitEquiv_symm_apply (N : ℕ) (w₁ w₂ : List Bool)
    (p : TannakaIdx N w₁ × TannakaIdx N w₂) :
    (tannakaSplitEquiv N w₁ w₂).symm p = tannakaJoinIdx p.1 p.2 :=
  rfl

/-- Every multi-index on the empty word equals `Fin.elim0`. -/
theorem tannakaEmptyIdx_eq {N : ℕ} (i : TannakaIdx N []) : i = Fin.elim0 :=
  funext fun r ↦ Fin.elim0 r

/-- Transport a rectangular matrix along word equalities. -/
def tannakaEqMat {N : ℕ} {k₁ k₂ l₁ l₂ : List Bool} (hk : k₁ = k₂) (hl : l₁ = l₂)
    (T : TannakaMat N k₁ l₁) : TannakaMat N k₂ l₂ :=
  hk ▸ hl ▸ T

/-- Entry formula for `tannakaEqMat`. -/
theorem tannakaEqMat_apply {N : ℕ} {k₁ k₂ l₁ l₂ : List Bool} (hk : k₁ = k₂) (hl : l₁ = l₂)
    (T : TannakaMat N k₁ l₁) (j : TannakaIdx N l₂) (i : TannakaIdx N k₂) :
    tannakaEqMat hk hl T j i =
      T (fun r ↦ j ⟨r.1, by rw [← hl]; exact r.2⟩)
        (fun r ↦ i ⟨r.1, by rw [← hk]; exact r.2⟩) := by
  subst hk
  subst hl
  rfl

/-- Horizontal Kronecker tensor product of rectangular matrices. -/
@[expose]
def tannakaTensorHom {N : ℕ} {k₁ l₁ k₂ l₂ : List Bool}
    (S : TannakaMat N k₁ l₁) (T : TannakaMat N k₂ l₂) :
    TannakaMat N (k₁ ++ k₂) (l₁ ++ l₂) :=
  Matrix.of fun j i ↦ S (tannakaSplitL j) (tannakaSplitL i) *
    T (tannakaSplitR j) (tannakaSplitR i)

/-- Entry formula for `tannakaTensorHom`. -/
theorem tannakaTensorHom_apply {N : ℕ} {k₁ l₁ k₂ l₂ : List Bool}
    (S : TannakaMat N k₁ l₁) (T : TannakaMat N k₂ l₂)
    (j : TannakaIdx N (l₁ ++ l₂)) (i : TannakaIdx N (k₁ ++ k₂)) :
    tannakaTensorHom S T j i =
      S (tannakaSplitL j) (tannakaSplitL i) * T (tannakaSplitR j) (tannakaSplitR i) :=
  rfl

/-- Interchange law for `tannakaTensorHom`. -/
theorem tannakaTensorHom_mul {N : ℕ} {k₁ m₁ l₁ k₂ m₂ l₂ : List Bool}
    (S₁ : TannakaMat N m₁ l₁) (T₁ : TannakaMat N m₂ l₂)
    (S₂ : TannakaMat N k₁ m₁) (T₂ : TannakaMat N k₂ m₂) :
    tannakaTensorHom (S₁ * S₂) (T₁ * T₂) = tannakaTensorHom S₁ T₁ * tannakaTensorHom S₂ T₂ := by
  ext j i
  simp only [tannakaTensorHom, Matrix.of_apply, Matrix.mul_apply]
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← Equiv.sum_comp (tannakaSplitEquiv N m₁ m₂)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp only [tannakaSplitEquiv, Equiv.coe_fn_mk]
  ring

/-- Left additivity of `tannakaTensorHom`. -/
theorem tannakaTensorHom_add_left {N : ℕ} {k₁ l₁ k₂ l₂ : List Bool}
    (S₁ S₂ : TannakaMat N k₁ l₁) (T : TannakaMat N k₂ l₂) :
    tannakaTensorHom (S₁ + S₂) T = tannakaTensorHom S₁ T + tannakaTensorHom S₂ T := by
  ext j i; simp [tannakaTensorHom, add_mul]

/-- Right additivity of `tannakaTensorHom`. -/
theorem tannakaTensorHom_add_right {N : ℕ} {k₁ l₁ k₂ l₂ : List Bool}
    (S : TannakaMat N k₁ l₁) (T₁ T₂ : TannakaMat N k₂ l₂) :
    tannakaTensorHom S (T₁ + T₂) = tannakaTensorHom S T₁ + tannakaTensorHom S T₂ := by
  ext j i; simp [tannakaTensorHom, mul_add]

/-- Left scalar linearity of `tannakaTensorHom`. -/
theorem tannakaTensorHom_smul_left {N : ℕ} {k₁ l₁ k₂ l₂ : List Bool}
    (c : ℂ) (S : TannakaMat N k₁ l₁) (T : TannakaMat N k₂ l₂) :
    tannakaTensorHom (c • S) T = c • tannakaTensorHom S T := by
  ext j i; simp [tannakaTensorHom, mul_assoc]

/-- Right scalar linearity of `tannakaTensorHom`. -/
theorem tannakaTensorHom_smul_right {N : ℕ} {k₁ l₁ k₂ l₂ : List Bool}
    (c : ℂ) (S : TannakaMat N k₁ l₁) (T : TannakaMat N k₂ l₂) :
    tannakaTensorHom S (c • T) = c • tannakaTensorHom S T := by
  ext j i
  simp only [tannakaTensorHom, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Associativity of `tannakaTensorHom` along `List.append_assoc`. -/
theorem tannakaTensorHom_assoc {N : ℕ} {w₁ w₂ w₃ : List Bool}
    (X : TannakaEndM N w₁) (Y : TannakaEndM N w₂) (Z : TannakaEndM N w₃) :
    tannakaEqMat (List.append_assoc w₁ w₂ w₃) (List.append_assoc w₁ w₂ w₃)
      (tannakaTensorHom (tannakaTensorHom X Y) Z) =
      tannakaTensorHom X (tannakaTensorHom Y Z) := by
  ext j i
  rw [tannakaEqMat_apply]
  simp only [tannakaTensorHom, Matrix.of_apply]
  have hLL (k : TannakaIdx N (w₁ ++ (w₂ ++ w₃))) :
      tannakaSplitL (w₁ := w₁) (w₂ := w₂) (tannakaSplitL (w₁ := w₁ ++ w₂) (w₂ := w₃)
        (fun r ↦ k ⟨r.1, by rw [← List.append_assoc]; exact r.2⟩)) = tannakaSplitL k := rfl
  have hRL (k : TannakaIdx N (w₁ ++ (w₂ ++ w₃))) :
      tannakaSplitR (w₁ := w₁) (w₂ := w₂) (tannakaSplitL (w₁ := w₁ ++ w₂) (w₂ := w₃)
        (fun r ↦ k ⟨r.1, by rw [← List.append_assoc]; exact r.2⟩)) =
      tannakaSplitL (tannakaSplitR k) := rfl
  have hRR (k : TannakaIdx N (w₁ ++ (w₂ ++ w₃))) :
      tannakaSplitR (w₁ := w₁ ++ w₂) (w₂ := w₃)
        (fun r ↦ k ⟨r.1, by rw [← List.append_assoc]; exact r.2⟩) =
      tannakaSplitR (tannakaSplitR k) :=
    funext fun r ↦ congrArg k (Fin.ext (by simp [List.length_append]; omega))
  rw [hLL j, hLL i, hRL j, hRL i, hRR j, hRR i, mul_assoc]

/-- Left unit law for `tannakaTensorHom` at the empty word. -/
theorem tannakaTensorHom_one_nil_left {N : ℕ} {w : List Bool} (X : TannakaEndM N w) :
    tannakaTensorHom (1 : TannakaEndM N []) X = X := by
  ext j i
  simp only [tannakaTensorHom, Matrix.of_apply]
  have hR (k : TannakaIdx N ([] ++ w)) : tannakaSplitR (w₁ := []) (w₂ := w) k = k := by
    ext r; simp [tannakaSplitR]
  rw [tannakaEmptyIdx_eq (tannakaSplitL j), tannakaEmptyIdx_eq (tannakaSplitL i), hR j, hR i]
  simp

/-- Right unit law for `tannakaTensorHom` at the empty word. -/
theorem tannakaTensorHom_one_nil_right {N : ℕ} {w : List Bool} (X : TannakaEndM N w) :
    tannakaEqMat (List.append_nil w) (List.append_nil w)
      (tannakaTensorHom X (1 : TannakaEndM N [])) = X := by
  ext j i
  rw [tannakaEqMat_apply]
  simp only [tannakaTensorHom, Matrix.of_apply]
  have hR (k : TannakaIdx N w) : tannakaSplitR (w₁ := w) (w₂ := [])
      (fun r ↦ k ⟨r.1, by simpa using r.2⟩) = Fin.elim0 := tannakaEmptyIdx_eq _
  have hL (k : TannakaIdx N w) : tannakaSplitL (w₁ := w) (w₂ := [])
      (fun r ↦ k ⟨r.1, by simpa using r.2⟩) = k := rfl
  rw [hR j, hR i, hL j, hL i]
  simp

/-- Mixed signed tensor power `U^{⊗ w}` of an `N × N` complex matrix `U`. -/
@[expose]
def tannakaTensorPower {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (w : List Bool) :
    TannakaEndM N w :=
  Matrix.of fun i j ↦ ∏ r : Fin w.length, tannakaPolApply (w.get r) (U (i r) (j r))

/-- Entry formula for `tannakaTensorPower`. -/
theorem tannakaTensorPower_apply {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (w : List Bool)
    (i j : TannakaIdx N w) :
    tannakaTensorPower U w i j = ∏ r : Fin w.length, tannakaPolApply (w.get r) (U (i r) (j r)) :=
  rfl

/-- Tensor-power compatibility with word concatenation. -/
theorem tannakaTensorPower_append {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (w₁ w₂ : List Bool) :
    tannakaTensorPower U (w₁ ++ w₂) =
      tannakaTensorHom (tannakaTensorPower U w₁) (tannakaTensorPower U w₂) := by
  ext i j
  simp only [tannakaTensorPower, tannakaTensorHom, Matrix.of_apply]
  let e : Fin w₁.length ⊕ Fin w₂.length ≃ Fin (w₁ ++ w₂).length :=
    finSumFinEquiv.trans (finCongr List.length_append.symm)
  rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hget : (w₁ ++ w₂).get (e (Sum.inl r)) = w₁.get r := by simp [e]
    rw [hget]; rfl
  · refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hget : (w₁ ++ w₂).get (e (Sum.inr r)) = w₂.get r := by simp [e]
    rw [hget]; rfl

/-- Multiplicativity of `tannakaTensorPower`. -/
theorem tannakaTensorPower_mul {N : ℕ} (U V : Matrix (Fin N) (Fin N) ℂ) (w : List Bool) :
    tannakaTensorPower (U * V) w = tannakaTensorPower U w * tannakaTensorPower V w := by
  ext i k
  simp only [tannakaTensorPower, Matrix.of_apply, Matrix.mul_apply]
  have hfac : ∀ r : Fin w.length,
      tannakaPolApply (w.get r) (∑ a : Fin N, U (i r) a * V a (k r)) =
        ∑ a : Fin N, tannakaPolApply (w.get r) (U (i r) a) *
          tannakaPolApply (w.get r) (V a (k r)) := fun r ↦ by
    cases w.get r <;> simp [tannakaPolApply, star_sum, star_mul']
  simp_rw [hfac]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.prod_mul_distrib]

/-- Mixed tensor power of the identity matrix. -/
theorem tannakaTensorPower_one {N : ℕ} (w : List Bool) :
    tannakaTensorPower (1 : Matrix (Fin N) (Fin N) ℂ) w = 1 := by
  ext i j
  simp only [tannakaTensorPower, Matrix.of_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun r _ ↦ ?_
    cases w.get r <;> simp [tannakaPolApply]
  · simp only [hij, ↓reduceIte]
    have hex : ∃ r : Fin w.length, i r ≠ j r := by
      by_contra hall; push Not at hall; exact hij (funext hall)
    obtain ⟨r, hr⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
    cases w.get r <;> simp [tannakaPolApply, hr]

/-- Conjugate transpose of a mixed tensor power. -/
theorem tannakaTensorPower_conjTranspose {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (w : List Bool) :
    (tannakaTensorPower U w)ᴴ = tannakaTensorPower Uᴴ w := by
  ext i j
  simp only [Matrix.conjTranspose_apply, tannakaTensorPower, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  cases w.get r <;> simp [tannakaPolApply]

/-- Canonical duality cap matrix `1 ↦ ∑_a e_a ⊗ e_a`. -/
@[expose]
def tannakaCapMat (N : ℕ) (b₁ b₂ : Bool) : TannakaMat N [] [b₁, b₂] :=
  Matrix.of fun j _ ↦ if j 0 = j 1 then 1 else 0

/-- Entry formula for `tannakaCapMat`. -/
theorem tannakaCapMat_apply (N : ℕ) (b₁ b₂ : Bool)
    (j : TannakaIdx N [b₁, b₂]) (i : TannakaIdx N []) :
    tannakaCapMat N b₁ b₂ j i = if j 0 = j 1 then 1 else 0 :=
  rfl

/-- Canonical symmetric tensor flip matrix `e_a ⊗ e_b ↦ e_b ⊗ e_a`. -/
@[expose]
def tannakaFlipMat (N : ℕ) (b₁ b₂ : Bool) : TannakaMat N [b₁, b₂] [b₂, b₁] :=
  Matrix.of fun j i ↦ if j 0 = i 1 ∧ j 1 = i 0 then 1 else 0

/-- Polarity-flipped signed word `w.map (!·)`. -/
@[expose]
def tannakaFlipWord (w : List Bool) : List Bool :=
  w.map (!·)

/-- Polarity flip on a concatenated word. -/
@[simp]
theorem tannakaFlipWord_append (w₁ w₂ : List Bool) :
    tannakaFlipWord (w₁ ++ w₂) = tannakaFlipWord w₁ ++ tannakaFlipWord w₂ :=
  List.map_append

/-- Double polarity flip is the identity. -/
@[simp]
theorem tannakaFlipWord_flipWord (w : List Bool) :
    tannakaFlipWord (tannakaFlipWord w) = w := by
  simp [tannakaFlipWord, Function.comp_def]

/-- Length preservation of `tannakaFlipWord`. -/
theorem tannakaFlipWord_length (w : List Bool) : (tannakaFlipWord w).length = w.length :=
  List.length_map _

/-- Multi-index bijection between `w` and `tannakaFlipWord w`. -/
@[expose]
def tannakaIdxFlip {N : ℕ} (w : List Bool) : TannakaIdx N w ≃ TannakaIdx N (tannakaFlipWord w) where
  toFun i r := i ⟨r.1, by simpa [tannakaFlipWord_length] using r.2⟩
  invFun i r := i ⟨r.1, by simp [tannakaFlipWord_length]⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Entrywise complex conjugate of a rectangular matrix reindexed along `tannakaFlipWord`. -/
@[expose]
def tannakaConjMat {N : ℕ} {k l : List Bool} (T : TannakaMat N k l) :
    TannakaMat N (tannakaFlipWord k) (tannakaFlipWord l) :=
  Matrix.of fun j i ↦ star (T ((tannakaIdxFlip l).symm j) ((tannakaIdxFlip k).symm i))

/-- Entry formula for `tannakaConjMat`. -/
theorem tannakaConjMat_apply {N : ℕ} {k l : List Bool} (T : TannakaMat N k l)
    (j : TannakaIdx N (tannakaFlipWord l)) (i : TannakaIdx N (tannakaFlipWord k)) :
    tannakaConjMat T j i = star (T ((tannakaIdxFlip l).symm j) ((tannakaIdxFlip k).symm i)) :=
  rfl

/-- Zero preservation of `tannakaConjMat`. -/
@[simp]
theorem tannakaConjMat_zero {N : ℕ} {k l : List Bool} :
    tannakaConjMat (0 : TannakaMat N k l) = 0 := by
  ext j i; simp [tannakaConjMat_apply]

/-- Additivity of `tannakaConjMat`. -/
theorem tannakaConjMat_add {N : ℕ} {k l : List Bool} (S T : TannakaMat N k l) :
    tannakaConjMat (S + T) = tannakaConjMat S + tannakaConjMat T := by
  ext j i; simp [tannakaConjMat]

/-- Conjugate-linearity of `tannakaConjMat`. -/
theorem tannakaConjMat_smul {N : ℕ} {k l : List Bool} (c : ℂ) (T : TannakaMat N k l) :
    tannakaConjMat (c • T) = star c • tannakaConjMat T := by
  ext j i; simp [tannakaConjMat, star_mul']

/-- Multiplicativity of `tannakaConjMat`. -/
theorem tannakaConjMat_mul {N : ℕ} {k m l : List Bool}
    (S : TannakaMat N m l) (T : TannakaMat N k m) :
    tannakaConjMat (S * T) = tannakaConjMat S * tannakaConjMat T := by
  ext j i
  simp only [tannakaConjMat, Matrix.of_apply, Matrix.mul_apply, star_sum, star_mul', mul_comm]
  exact (Equiv.sum_comp (tannakaIdxFlip m).symm _).symm

/-- Tensor-product compatibility of `tannakaConjMat`. -/
theorem tannakaConjMat_tensorHom {N : ℕ} {k₁ l₁ k₂ l₂ : List Bool}
    (S : TannakaMat N k₁ l₁) (T : TannakaMat N k₂ l₂) :
    tannakaEqMat (tannakaFlipWord_append k₁ k₂) (tannakaFlipWord_append l₁ l₂)
      (tannakaConjMat (tannakaTensorHom S T)) =
      tannakaTensorHom (tannakaConjMat S) (tannakaConjMat T) := by
  ext j i
  rw [tannakaEqMat_apply]
  simp only [tannakaConjMat, tannakaTensorHom, Matrix.of_apply, star_mul']
  have h1 : tannakaSplitL ((tannakaIdxFlip (l₁ ++ l₂)).symm
      (fun r ↦ j ⟨r.1, by rw [← tannakaFlipWord_append]; exact r.2⟩)) =
      (tannakaIdxFlip l₁).symm (tannakaSplitL j) := by funext r; rfl
  have h2 : tannakaSplitL ((tannakaIdxFlip (k₁ ++ k₂)).symm
      (fun r ↦ i ⟨r.1, by rw [← tannakaFlipWord_append]; exact r.2⟩)) =
      (tannakaIdxFlip k₁).symm (tannakaSplitL i) := by funext r; rfl
  have h3 : tannakaSplitR ((tannakaIdxFlip (l₁ ++ l₂)).symm
      (fun r ↦ j ⟨r.1, by rw [← tannakaFlipWord_append]; exact r.2⟩)) =
      (tannakaIdxFlip l₂).symm (tannakaSplitR j) := by
    funext r
    exact congrArg j (Fin.ext (by
      dsimp [tannakaSplitR, tannakaIdxFlip]; simp [tannakaFlipWord_length]))
  have h4 : tannakaSplitR ((tannakaIdxFlip (k₁ ++ k₂)).symm
      (fun r ↦ i ⟨r.1, by rw [← tannakaFlipWord_append]; exact r.2⟩)) =
      (tannakaIdxFlip k₂).symm (tannakaSplitR i) := by
    funext r
    exact congrArg i (Fin.ext (by
      dsimp [tannakaSplitR, tannakaIdxFlip]; simp [tannakaFlipWord_length]))
  rw [h1, h2, h3, h4, mul_comm]

/-- Involution law for `tannakaConjMat`. -/
theorem tannakaConjMat_conjMat {N : ℕ} {k l : List Bool} (T : TannakaMat N k l) :
    tannakaEqMat (tannakaFlipWord_flipWord k) (tannakaFlipWord_flipWord l)
      (tannakaConjMat (tannakaConjMat T)) = T := by
  ext j i
  rw [tannakaEqMat_apply]
  simp [tannakaConjMat, tannakaIdxFlip]

/-- Block-swap matrix `(ℂ^N)^{⊗ (w₁ ++ w₂)} → (ℂ^N)^{⊗ (w₂ ++ w₁)}`. -/
@[expose]
def tannakaBlockSwap (N : ℕ) (w₁ w₂ : List Bool) : TannakaMat N (w₁ ++ w₂) (w₂ ++ w₁) :=
  Matrix.of fun j i ↦
    if tannakaSplitL j = tannakaSplitR i ∧ tannakaSplitR j = tannakaSplitL i then 1 else 0

/-- Conjugate transpose of `tannakaBlockSwap`. -/
theorem tannakaBlockSwap_conjTranspose (N : ℕ) (w₁ w₂ : List Bool) :
    (tannakaBlockSwap N w₁ w₂)ᴴ = tannakaBlockSwap N w₂ w₁ := by
  ext j i
  simp only [Matrix.conjTranspose_apply, tannakaBlockSwap, Matrix.of_apply]
  by_cases h : tannakaSplitL i = tannakaSplitR j ∧ tannakaSplitR i = tannakaSplitL j
  · have h' : tannakaSplitL j = tannakaSplitR i ∧ tannakaSplitR j = tannakaSplitL i :=
      ⟨h.2.symm, h.1.symm⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h'), star_one]
  · have h' : ¬ (tannakaSplitL j = tannakaSplitR i ∧ tannakaSplitR j = tannakaSplitL i) :=
      fun h' ↦ h ⟨h'.2.symm, h'.1.symm⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false h),
      ite_eq_right_of_eq_false _ _ (eq_false h'), star_zero]

/-- Involution law for `tannakaBlockSwap`. -/
theorem tannakaBlockSwap_mul_self (N : ℕ) (w₁ w₂ : List Bool) :
    tannakaBlockSwap N w₂ w₁ * tannakaBlockSwap N w₁ w₂ = 1 := by
  ext j i
  simp only [Matrix.mul_apply, tannakaBlockSwap, Matrix.of_apply, Matrix.one_apply]
  let m₀ : TannakaIdx N (w₂ ++ w₁) := tannakaJoinIdx (tannakaSplitR i) (tannakaSplitL i)
  rw [Finset.sum_eq_single m₀]
  · simp only [m₀, tannakaSplitL_joinIdx, tannakaSplitR_joinIdx, and_self, ↓reduceIte, mul_one]
    by_cases h : j = i
    · subst h; simp
    · have hne : ¬ (tannakaSplitL j = tannakaSplitL i ∧ tannakaSplitR j = tannakaSplitR i) := by
        rintro ⟨h1, h2⟩
        exact h (by rw [← tannakaJoinIdx_split j, ← tannakaJoinIdx_split i, h1, h2])
      simp [h, hne]
  · intro m _ hm
    have hnot : ¬ (tannakaSplitL m = tannakaSplitR i ∧ tannakaSplitR m = tannakaSplitL i) := by
      rintro ⟨h1, h2⟩
      exact hm (by rw [← tannakaJoinIdx_split m, h1, h2])
    simp [hnot]
  · intro h; exact False.elim (h (Finset.mem_univ m₀))

/-- Symmetry naturality of `tannakaBlockSwap` with respect to `tannakaTensorHom`. -/
theorem tannakaBlockSwap_mul_tensorHom {N : ℕ} {k₁ l₁ k₂ l₂ : List Bool}
    (S : TannakaMat N k₁ l₁) (T : TannakaMat N k₂ l₂) :
    tannakaBlockSwap N l₁ l₂ * tannakaTensorHom S T =
      tannakaTensorHom T S * tannakaBlockSwap N k₁ k₂ := by
  ext j i
  simp only [Matrix.mul_apply, tannakaBlockSwap, tannakaTensorHom, Matrix.of_apply]
  let mL : TannakaIdx N (l₁ ++ l₂) := tannakaJoinIdx (tannakaSplitR j) (tannakaSplitL j)
  let mR : TannakaIdx N (k₂ ++ k₁) := tannakaJoinIdx (tannakaSplitR i) (tannakaSplitL i)
  rw [Finset.sum_eq_single mL, Finset.sum_eq_single mR]
  · simp only [mL, mR, tannakaSplitL_joinIdx, tannakaSplitR_joinIdx, and_self, ↓reduceIte,
      one_mul, mul_one]
    ring
  · intro m _ hm
    have hnot : ¬ (tannakaSplitL m = tannakaSplitR i ∧ tannakaSplitR m = tannakaSplitL i) := by
      rintro ⟨h1, h2⟩
      exact hm (by rw [← tannakaJoinIdx_split m, h1, h2])
    simp [hnot]
  · intro h; exact False.elim (h (Finset.mem_univ mR))
  · intro m _ hm
    have hnot : ¬ (tannakaSplitL j = tannakaSplitR m ∧ tannakaSplitR j = tannakaSplitL m) := by
      rintro ⟨h1, h2⟩
      exact hm (by rw [← tannakaJoinIdx_split m, ← h1, ← h2])
    simp [hnot]
  · intro h; exact False.elim (h (Finset.mem_univ mL))

/-- Bundled axioms of a concrete symmetric tensor `⋆`-category over `ℂ^N`. -/
structure TannakaStarCategory (N : ℕ) where
  /-- Bigraded hom-subspaces `C k l`. -/
  C : ∀ k l : List Bool, Submodule ℂ (TannakaMat N k l)
  /-- Closure under horizontal tensor product. -/
  tensor_mem : ∀ {k₁ l₁ k₂ l₂ : List Bool} {S : TannakaMat N k₁ l₁} {T : TannakaMat N k₂ l₂},
    S ∈ C k₁ l₁ → T ∈ C k₂ l₂ → tannakaTensorHom S T ∈ C (k₁ ++ k₂) (l₁ ++ l₂)
  /-- Closure under composable matrix multiplication. -/
  mul_mem : ∀ {k m l : List Bool} {S : TannakaMat N m l} {T : TannakaMat N k m},
    S ∈ C m l → T ∈ C k m → S * T ∈ C k l
  /-- Closure under conjugate transpose. -/
  star_mem : ∀ {k l : List Bool} {T : TannakaMat N k l}, T ∈ C k l → Tᴴ ∈ C l k
  /-- Containment of identity matrices. -/
  one_mem : ∀ k : List Bool, (1 : TannakaEndM N k) ∈ C k k
  /-- Containment of the `[false, true]` duality cap. -/
  capFT_mem : tannakaCapMat N false true ∈ C [] [false, true]
  /-- Containment of the `[true, false]` duality cap. -/
  capTF_mem : tannakaCapMat N true false ∈ C [] [true, false]
  /-- Containment of the symmetric flip matrices. -/
  flip_mem : ∀ b₁ b₂ : Bool, tannakaFlipMat N b₁ b₂ ∈ C [b₁, b₂] [b₂, b₁]

private lemma tannakaEqMat_mem {N : ℕ} (D : TannakaStarCategory N) {k₁ k₂ l₁ l₂ : List Bool}
    (hk : k₁ = k₂) (hl : l₁ = l₂) {T : TannakaMat N k₁ l₁} (hT : T ∈ D.C k₁ l₁) :
    tannakaEqMat hk hl T ∈ D.C k₂ l₂ := by
  subst hk; subst hl; exact hT

section PermutationMatrices

private def permMat {N : ℕ} {k l : List Bool} (e : Fin l.length ≃ Fin k.length) :
    TannakaMat N k l :=
  Matrix.of fun j i ↦ if ∀ r : Fin l.length, j r = i (e r) then 1 else 0

private lemma permMat_congr {N : ℕ} {k l : List Bool} {e₁ e₂ : Fin l.length ≃ Fin k.length}
    (h : ∀ r : Fin l.length, (e₁ r).1 = (e₂ r).1) :
    permMat (N := N) e₁ = permMat e₂ := by
  have he : e₁ = e₂ := Equiv.ext fun r ↦ Fin.ext (h r)
  rw [he]

private lemma permMat_refl {N : ℕ} (w : List Bool) :
    permMat (N := N) (Equiv.refl (Fin w.length)) = (1 : TannakaEndM N w) := by
  ext j i
  simp only [permMat, Matrix.of_apply, Matrix.one_apply, Equiv.refl_apply]
  have hiff : (∀ r : Fin w.length, j r = i r) ↔ j = i := ⟨funext, congrFun⟩
  by_cases h : j = i
  · simp [h]
  · simp [h, mt hiff.mp h]

private lemma permMat_mul {N : ℕ} {k m l : List Bool}
    (e₁ : Fin l.length ≃ Fin m.length) (e₂ : Fin m.length ≃ Fin k.length) :
    permMat (N := N) e₁ * permMat e₂ = permMat (e₁.trans e₂) := by
  ext j i
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply, Equiv.trans_apply]
  let m₀ : TannakaIdx N m := fun s ↦ i (e₂ s)
  rw [Finset.sum_eq_single m₀]
  · by_cases h : ∀ r : Fin l.length, j r = i (e₂ (e₁ r)) <;> simp [m₀, h]
  · intro x _ hx
    have hnot : ¬ (∀ s : Fin m.length, x s = i (e₂ s)) := fun h ↦ hx (funext h)
    simp [hnot]
  · intro h; exact False.elim (h (Finset.mem_univ m₀))

private lemma permMat_eqMat {N : ℕ} {k₁ k₂ l₁ l₂ : List Bool}
    (hk : k₁ = k₂) (hl : l₁ = l₂) (e : Fin l₁.length ≃ Fin k₁.length) :
    tannakaEqMat hk hl (permMat (N := N) e) =
      permMat ((finCongr (by rw [hl])).trans (e.trans (finCongr (by rw [hk])))) := by
  subst hk; subst hl
  ext j i; simp [tannakaEqMat, permMat]

private def appendPermEquiv {k₁ l₁ k₂ l₂ : List Bool}
    (e₁ : Fin l₁.length ≃ Fin k₁.length) (e₂ : Fin l₂.length ≃ Fin k₂.length) :
    Fin (l₁ ++ l₂).length ≃ Fin (k₁ ++ k₂).length :=
  (finCongr List.length_append).trans
    (finSumFinEquiv.symm.trans
      ((Equiv.sumCongr e₁ e₂).trans
        (finSumFinEquiv.trans (finCongr List.length_append.symm))))

private lemma appendPermEquiv_val {k₁ l₁ k₂ l₂ : List Bool}
    (e₁ : Fin l₁.length ≃ Fin k₁.length) (e₂ : Fin l₂.length ≃ Fin k₂.length)
    (r : Fin (l₁ ++ l₂).length) :
    (appendPermEquiv e₁ e₂ r).1 =
      if hr : r.1 < l₁.length then (e₁ ⟨r.1, hr⟩).1
      else k₁.length + (e₂ ⟨r.1 - l₁.length, by
        have h : r.1 < l₁.length + l₂.length := List.length_append ▸ r.2; omega⟩).1 := by
  simp only [appendPermEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  by_cases hr : r.1 < l₁.length
  · simp only [hr, ↓reduceDIte]
    have hEq : Fin.cast List.length_append r = Fin.castAdd l₂.length ⟨r.1, hr⟩ :=
      Fin.ext rfl
    rw [hEq, finSumFinEquiv_symm_apply_castAdd]
    simp
  · simp only [hr, ↓reduceDIte]
    have hlt : r.1 - l₁.length < l₂.length := by
      have h : r.1 < l₁.length + l₂.length := List.length_append ▸ r.2; omega
    have hEq : Fin.cast List.length_append r = Fin.natAdd l₁.length ⟨r.1 - l₁.length, hlt⟩ := by
      apply Fin.ext; dsimp; omega
    rw [hEq, finSumFinEquiv_symm_apply_natAdd]
    simp

private lemma permMat_tensorHom {N : ℕ} {k₁ l₁ k₂ l₂ : List Bool}
    (e₁ : Fin l₁.length ≃ Fin k₁.length) (e₂ : Fin l₂.length ≃ Fin k₂.length) :
    tannakaTensorHom (permMat (N := N) e₁) (permMat e₂) =
      permMat (appendPermEquiv e₁ e₂) := by
  ext j i
  simp only [tannakaTensorHom, permMat, Matrix.of_apply]
  have hiff : ((∀ r : Fin l₁.length, tannakaSplitL j r = tannakaSplitL i (e₁ r)) ∧
      (∀ r : Fin l₂.length, tannakaSplitR j r = tannakaSplitR i (e₂ r))) ↔
      (∀ r : Fin (l₁ ++ l₂).length, j r = i (appendPermEquiv e₁ e₂ r)) := by
    constructor
    · rintro ⟨h1, h2⟩ r
      by_cases hr : r.1 < l₁.length
      · have hval : (appendPermEquiv e₁ e₂ r).1 = (e₁ ⟨r.1, hr⟩).1 := by
          rw [appendPermEquiv_val]; simp [hr]
        have hr1 := h1 ⟨r.1, hr⟩
        dsimp only [tannakaSplitL] at hr1
        convert hr1 using 2; exact Fin.ext (by simpa using hval)
      · have hlt : r.1 - l₁.length < l₂.length := by
          have h : r.1 < l₁.length + l₂.length := List.length_append ▸ r.2; omega
        have hval : (appendPermEquiv e₁ e₂ r).1 = k₁.length + (e₂ ⟨r.1 - l₁.length, hlt⟩).1 := by
          rw [appendPermEquiv_val]; simp [hr]
        have hr2 := h2 ⟨r.1 - l₁.length, hlt⟩
        dsimp only [tannakaSplitR] at hr2
        have hjl : j r = j ⟨l₁.length + (r.1 - l₁.length), by
            have := r.2; simp only [List.length_append] at this ⊢; omega⟩ :=
          congrArg j (Fin.ext (by dsimp; omega))
        rw [hjl, hr2]
        exact congrArg i (Fin.ext hval.symm)
    · intro hall
      refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
      · have hval : (appendPermEquiv e₁ e₂ ⟨r.1, by rw [List.length_append]; omega⟩).1 =
            (e₁ r).1 := by
          rw [appendPermEquiv_val]; simp [r.2]
        have hr := hall ⟨r.1, by rw [List.length_append]; omega⟩
        dsimp only [tannakaSplitL]
        rw [hr]
        exact congrArg i (Fin.ext hval)
      · have hval : (appendPermEquiv e₁ e₂ ⟨l₁.length + r.1, by rw [List.length_append]; omega⟩).1 =
            k₁.length + (e₂ r).1 := by
          rw [appendPermEquiv_val]
          have hnot : ¬ (l₁.length + r.1 < l₁.length) := by omega
          simp [hnot]
        have hr := hall ⟨l₁.length + r.1, by rw [List.length_append]; omega⟩
        dsimp only [tannakaSplitR]
        rw [hr]
        exact congrArg i (Fin.ext hval)
  by_cases h : ∀ r : Fin (l₁ ++ l₂).length, j r = i (appendPermEquiv e₁ e₂ r)
  · obtain ⟨h1, h2⟩ := hiff.mpr h
    simp [h, h1, h2]
  · have hnot := mt hiff.mp h
    by_cases h1 : ∀ r : Fin l₁.length, tannakaSplitL j r = tannakaSplitL i (e₁ r)
    · have h2 : ¬ (∀ r : Fin l₂.length, tannakaSplitR j r = tannakaSplitR i (e₂ r)) :=
        fun h2 ↦ hnot ⟨h1, h2⟩
      simp [h, h1, h2]
    · simp [h, h1]

private def swapPermEquiv (w₁ w₂ : List Bool) :
    Fin (w₂ ++ w₁).length ≃ Fin (w₁ ++ w₂).length :=
  (finCongr List.length_append).trans
    (finSumFinEquiv.symm.trans
      ((Equiv.sumComm (Fin w₂.length) (Fin w₁.length)).trans
        (finSumFinEquiv.trans (finCongr List.length_append.symm))))

private lemma swapPermEquiv_val (w₁ w₂ : List Bool) (r : Fin (w₂ ++ w₁).length) :
    (swapPermEquiv w₁ w₂ r).1 =
      if r.1 < w₂.length then w₁.length + r.1 else r.1 - w₂.length := by
  simp only [swapPermEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  by_cases hr : r.1 < w₂.length
  · simp only [hr, ↓reduceIte]
    have hEq : Fin.cast List.length_append r = Fin.castAdd w₁.length ⟨r.1, hr⟩ := Fin.ext rfl
    rw [hEq, finSumFinEquiv_symm_apply_castAdd]
    simp
  · simp only [hr, ↓reduceIte]
    have hlt : r.1 - w₂.length < w₁.length := by
      have h : r.1 < w₂.length + w₁.length := List.length_append ▸ r.2; omega
    have hEq : Fin.cast List.length_append r = Fin.natAdd w₂.length ⟨r.1 - w₂.length, hlt⟩ := by
      apply Fin.ext; dsimp; omega
    rw [hEq, finSumFinEquiv_symm_apply_natAdd]
    simp

private lemma blockSwap_eq_permMat (N : ℕ) (w₁ w₂ : List Bool) :
    tannakaBlockSwap N w₁ w₂ = permMat (swapPermEquiv w₁ w₂) := by
  ext j i
  simp only [tannakaBlockSwap, permMat, Matrix.of_apply]
  have hiff : (tannakaSplitL j = tannakaSplitR i ∧ tannakaSplitR j = tannakaSplitL i) ↔
      (∀ r : Fin (w₂ ++ w₁).length, j r = i (swapPermEquiv w₁ w₂ r)) := by
    constructor
    · rintro ⟨h1, h2⟩ r
      by_cases hr : r.1 < w₂.length
      · have hval : (swapPermEquiv w₁ w₂ r).1 = w₁.length + r.1 := by
          rw [swapPermEquiv_val]; simp [hr]
        have hr1 := congrFun h1 ⟨r.1, hr⟩
        dsimp only [tannakaSplitL, tannakaSplitR] at hr1
        have hjl : j r = j ⟨r.1, r.2⟩ := rfl
        rw [hjl, hr1]
        exact congrArg i (Fin.ext hval.symm)
      · have hlt : r.1 - w₂.length < w₁.length := by
          have h : r.1 < w₂.length + w₁.length := List.length_append ▸ r.2; omega
        have hval : (swapPermEquiv w₁ w₂ r).1 = r.1 - w₂.length := by
          rw [swapPermEquiv_val]; simp [hr]
        have hr2 := congrFun h2 ⟨r.1 - w₂.length, hlt⟩
        dsimp only [tannakaSplitL, tannakaSplitR] at hr2
        have hjl : j r = j ⟨w₂.length + (r.1 - w₂.length), by
            have := r.2; simp only [List.length_append] at this ⊢; omega⟩ :=
          congrArg j (Fin.ext (by dsimp; omega))
        rw [hjl, hr2]
        exact congrArg i (Fin.ext hval.symm)
    · intro hall
      refine ⟨funext fun r ↦ ?_, funext fun r ↦ ?_⟩
      · have hval : (swapPermEquiv w₁ w₂ ⟨r.1, by rw [List.length_append]; omega⟩).1 =
            w₁.length + r.1 := by
          rw [swapPermEquiv_val]; simp [r.2]
        have hr := hall ⟨r.1, by rw [List.length_append]; omega⟩
        dsimp only [tannakaSplitL, tannakaSplitR]
        rw [hr]
        exact congrArg i (Fin.ext hval)
      · have hval : (swapPermEquiv w₁ w₂ ⟨w₂.length + r.1, by rw [List.length_append]; omega⟩).1 =
            r.1 := by
          rw [swapPermEquiv_val]
          have hnot : ¬ (w₂.length + r.1 < w₂.length) := by omega
          simp [hnot]
        have hr := hall ⟨w₂.length + r.1, by rw [List.length_append]; omega⟩
        dsimp only [tannakaSplitL, tannakaSplitR]
        rw [hr]
        exact congrArg i (Fin.ext hval)
  by_cases h : ∀ r : Fin (w₂ ++ w₁).length, j r = i (swapPermEquiv w₁ w₂ r)
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

private lemma flipMat_eq_permMat (N : ℕ) (b₁ b₂ : Bool) :
    tannakaFlipMat N b₁ b₂ = permMat (swapPermEquiv [b₁] [b₂]) := by
  rw [← blockSwap_eq_permMat]
  ext j i
  simp only [tannakaFlipMat, tannakaBlockSwap, Matrix.of_apply]
  have hiff : (j 0 = i 1 ∧ j 1 = i 0) ↔
      (tannakaSplitL (w₁ := [b₂]) (w₂ := [b₁]) j = tannakaSplitR (w₁ := [b₁]) (w₂ := [b₂]) i ∧
        tannakaSplitR (w₁ := [b₂]) (w₂ := [b₁]) j = tannakaSplitL (w₁ := [b₁]) (w₂ := [b₂]) i) := by
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨funext fun r ↦ ?_, funext fun r ↦ ?_⟩ <;> (fin_cases r; assumption)
    · rintro ⟨h0, h1⟩
      exact ⟨congrFun h0 0, congrFun h1 0⟩
  by_cases h : j 0 = i 1 ∧ j 1 = i 0
  · simp [h, hiff.mp h]
  · simp [h, mt hiff.mpr h]

private lemma swapHead_mem {N : ℕ} (D : TannakaStarCategory N) (b : Bool) (w : List Bool) :
    tannakaBlockSwap N [b] w ∈ D.C ([b] ++ w) (w ++ [b]) := by
  induction w with
  | nil =>
    rw [blockSwap_eq_permMat]
    have h1 := tannakaEqMat_mem D (List.append_nil [b]).symm rfl (D.one_mem [b])
    rw [← permMat_refl, permMat_eqMat] at h1
    refine (permMat_congr fun r ↦ ?_) ▸ h1
    simp
  | cons a w' ih =>
    have hL := tannakaEqMat_mem D rfl (show [a] ++ (w' ++ [b]) = (a :: w') ++ [b] by simp)
      (D.tensor_mem (D.one_mem [a]) ih)
    have hR := tannakaEqMat_mem D (show [b, a] ++ w' = [b] ++ (a :: w') by simp)
      (show [a, b] ++ w' = [a] ++ ([b] ++ w') by simp)
      (D.tensor_mem (D.flip_mem b a) (D.one_mem w'))
    have hprod := D.mul_mem hL hR
    rw [blockSwap_eq_permMat] at ih hprod ⊢
    rw [flipMat_eq_permMat, ← permMat_refl [a], ← permMat_refl w',
      permMat_tensorHom, permMat_tensorHom, permMat_eqMat, permMat_eqMat, permMat_mul] at hprod
    refine (permMat_congr fun r ↦ ?_) ▸ hprod
    have hr : r.1 < w'.length + 2 := by
      have := r.2; simp only [List.length_append, List.length_cons, List.length_nil] at this; omega
    simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast]
    have hinner : ((appendPermEquiv (Equiv.refl (Fin [a].length)) (swapPermEquiv [b] w'))
        (Fin.cast (by simp) r)).1 =
        if r.1 = 0 then 0 else if r.1 < 1 + w'.length then 1 + r.1 else 1 := by
      rw [appendPermEquiv_val]
      simp only [Fin.val_cast, Equiv.refl_apply, swapPermEquiv_val,
        List.length_cons, List.length_nil]
      split_ifs <;> omega
    rw [appendPermEquiv_val, swapPermEquiv_val]
    split_ifs with hc
    · rw [swapPermEquiv_val]
      rw [Fin.val_cast, Fin.val_cast, hinner] at hc ⊢
      simp only [List.length_cons, List.length_nil] at *
      split_ifs at hc ⊢ <;> omega
    · rw [swapPermEquiv_val]
      rw [Fin.val_cast, Fin.val_cast, hinner] at hc ⊢
      simp only [List.length_cons, List.length_nil] at *
      split_ifs at hc ⊢ <;> omega
    · rw [Equiv.refl_apply]
      dsimp only
      rw [Fin.val_cast, Fin.val_cast, hinner] at hc ⊢
      simp only [List.length_cons, List.length_nil] at *
      split_ifs at hc ⊢ <;> omega
    · rw [Equiv.refl_apply]
      dsimp only
      rw [Fin.val_cast, Fin.val_cast, hinner] at hc ⊢
      simp only [List.length_cons, List.length_nil] at *
      split_ifs at hc ⊢ <;> omega

/-- Every block-swap matrix lies in every concrete symmetric tensor `⋆`-category `D`. -/
theorem tannakaBlockSwap_mem {N : ℕ} (D : TannakaStarCategory N) (w₁ w₂ : List Bool) :
    tannakaBlockSwap N w₁ w₂ ∈ D.C (w₁ ++ w₂) (w₂ ++ w₁) := by
  induction w₁ with
  | nil =>
    rw [blockSwap_eq_permMat]
    have h1 := tannakaEqMat_mem D rfl (List.append_nil w₂).symm (D.one_mem w₂)
    rw [← permMat_refl, permMat_eqMat] at h1
    refine (permMat_congr fun r ↦ ?_) ▸ h1
    have hr : r.1 < w₂.length := by simpa using r.2
    rw [swapPermEquiv_val]
    simp [hr]
  | cons b w₁' ih =>
    have hL := tannakaEqMat_mem D
      (show ([b] ++ w₂) ++ w₁' = [b] ++ (w₂ ++ w₁') by simp)
      (show (w₂ ++ [b]) ++ w₁' = w₂ ++ (b :: w₁') by simp)
      (D.tensor_mem (swapHead_mem D b w₂) (D.one_mem w₁'))
    have hR := tannakaEqMat_mem D
      (show [b] ++ (w₁' ++ w₂) = (b :: w₁') ++ w₂ by simp) rfl
      (D.tensor_mem (D.one_mem [b]) ih)
    have hprod := D.mul_mem hL hR
    rw [blockSwap_eq_permMat] at ih hprod ⊢
    rw [blockSwap_eq_permMat, ← permMat_refl [b], ← permMat_refl w₁',
      permMat_tensorHom, permMat_tensorHom, permMat_eqMat, permMat_eqMat, permMat_mul] at hprod
    refine (permMat_congr fun r ↦ ?_) ▸ hprod
    simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast, appendPermEquiv_val,
      Equiv.refl_apply, swapPermEquiv_val, List.length_cons, List.length_nil, List.length_append]
    split_ifs <;> omega

private lemma permMat_mul_col {N : ℕ} {k l : List Bool}
    (e : Fin l.length ≃ Fin k.length) (v : TannakaMat N [] k) :
    permMat (N := N) e * v = Matrix.of fun j i ↦ v (fun s ↦ j (e.symm s)) i := by
  ext j i
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply]
  let m₀ : TannakaIdx N k := fun s ↦ j (e.symm s)
  rw [Finset.sum_eq_single m₀]
  · simp [m₀]
  · intro m _ hm
    have hnot : ¬ (∀ r : Fin l.length, j r = m (e r)) := by
      intro hall; apply hm; funext s
      have := hall (e.symm s)
      simpa [m₀] using this.symm
    simp [hnot]
  · intro h; exact False.elim (h (Finset.mem_univ m₀))

private def capWord (N : ℕ) (w : List Bool) : TannakaMat N [] (w ++ tannakaFlipWord w) :=
  Matrix.of fun j _ ↦ if tannakaIdxFlip w (tannakaSplitL j) = tannakaSplitR j then 1 else 0

private lemma capWord_mem {N : ℕ} (D : TannakaStarCategory N) (w : List Bool) :
    capWord N w ∈ D.C [] (w ++ tannakaFlipWord w) := by
  induction w with
  | nil =>
    have hEq : capWord N [] = (1 : TannakaEndM N []) := by
      ext j i
      have h1 : tannakaIdxFlip [] (tannakaSplitL (w₁ := []) (w₂ := tannakaFlipWord []) j) =
          tannakaSplitR (w₁ := []) (w₂ := tannakaFlipWord []) j := by funext r; exact Fin.elim0 r
      have hji : j = i := by funext r; exact Fin.elim0 r
      rw [show (capWord N []) j i =
          if tannakaIdxFlip [] (tannakaSplitL j) = tannakaSplitR j then 1 else 0 from rfl,
        show (1 : TannakaEndM N []) j i = 1 from by rw [hji, Matrix.one_apply_eq],
        ite_eq_left_of_eq_true _ _ (eq_true h1)]
    rw [hEq]
    exact D.one_mem []
  | cons b w' ih =>
    have hcap : tannakaCapMat N b (!b) ∈ D.C [] [b, !b] := by
      cases b
      · exact D.capFT_mem
      · exact D.capTF_mem
    have hten := D.tensor_mem hcap ih
    have hmid := D.tensor_mem (D.one_mem [b])
      (D.tensor_mem (tannakaBlockSwap_mem D [!b] w') (D.one_mem (tannakaFlipWord w')))
    have hL := tannakaEqMat_mem D
      (show [b] ++ (([!b] ++ w') ++ tannakaFlipWord w') =
          [b, !b] ++ (w' ++ tannakaFlipWord w') by simp)
      (show [b] ++ ((w' ++ [!b]) ++ tannakaFlipWord w') =
          (b :: w') ++ tannakaFlipWord (b :: w') by simp [tannakaFlipWord])
      hmid
    let e : Fin ((b :: w') ++ tannakaFlipWord (b :: w')).length ≃
        Fin ([b, !b] ++ (w' ++ tannakaFlipWord w')).length :=
      (finCongr (show ((b :: w') ++ tannakaFlipWord (b :: w')).length =
            ([b] ++ ((w' ++ [!b]) ++ tannakaFlipWord w')).length by simp [tannakaFlipWord])).trans
        ((appendPermEquiv (Equiv.refl (Fin [b].length))
          (appendPermEquiv (swapPermEquiv [!b] w')
            (Equiv.refl (Fin (tannakaFlipWord w').length)))).trans
          (finCongr (show ([b] ++ (([!b] ++ w') ++ tannakaFlipWord w')).length =
            ([b, !b] ++ (w' ++ tannakaFlipWord w')).length by simp)))
    have hL' : permMat (N := N) e ∈
        D.C ([b, !b] ++ (w' ++ tannakaFlipWord w')) ((b :: w') ++ tannakaFlipWord (b :: w')) := by
      rw [blockSwap_eq_permMat, ← permMat_refl [b], ← permMat_refl (tannakaFlipWord w'),
        permMat_tensorHom, permMat_tensorHom, permMat_eqMat] at hL
      refine (permMat_congr fun r ↦ ?_) ▸ hL
      rfl
    have hprod : permMat (N := N) e * tannakaTensorHom (tannakaCapMat N b !b) (capWord N w') ∈
        D.C [] ((b :: w') ++ tannakaFlipWord (b :: w')) := D.mul_mem hL' hten
    rw [permMat_mul_col] at hprod
    have hEq : Matrix.of (fun (j : TannakaIdx N ((b :: w') ++ tannakaFlipWord (b :: w')))
        (i : TannakaIdx N []) ↦
        tannakaTensorHom (tannakaCapMat N b !b) (capWord N w')
          (fun s ↦ j (e.symm s)) i) =
        capWord N (b :: w') := by
      have he_val : ∀ r : Fin ((b :: w') ++ tannakaFlipWord (b :: w')).length,
          (e r).1 =
            if r.1 = 0 then 0
            else if r.1 < 1 + w'.length then r.1 + 1
            else if r.1 = 1 + w'.length then 1
            else r.1 := fun r ↦ by
        simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast, appendPermEquiv_val,
          Equiv.refl_apply, swapPermEquiv_val, List.length_cons, List.length_nil,
          List.length_append]
        split_ifs <;> omega
      have he_symm_0 : (e.symm ⟨0, by simp⟩).1 = 0 := by
        have h0 : e ⟨0, by simp⟩ = ⟨0, by simp⟩ := Fin.ext (by rw [he_val]; simp)
        simpa using congrArg Fin.val (e.symm_apply_eq.mpr h0.symm)
      have he_symm_1 : (e.symm ⟨1, by simp⟩).1 = 1 + w'.length := by
        have h1 : e ⟨1 + w'.length, by simp [tannakaFlipWord_length]; omega⟩ = ⟨1, by simp⟩ :=
          Fin.ext (by rw [he_val]; simp)
        simpa using congrArg Fin.val (e.symm_apply_eq.mpr h1.symm)
      have he_symm_L : ∀ r : Fin w'.length,
          (e.symm ⟨2 + r.1, by simp; omega⟩).1 = 1 + r.1 := fun r ↦ by
        have hL : e ⟨1 + r.1, by simp [tannakaFlipWord_length]; omega⟩ =
            ⟨2 + r.1, by simp; omega⟩ := by
          apply Fin.ext
          rw [he_val]
          have h2 : 1 + r.1 < 1 + w'.length := by have := r.2; omega
          simp [h2]; omega
        simpa using congrArg Fin.val (e.symm_apply_eq.mpr hL.symm)
      have he_symm_R : ∀ r : Fin (tannakaFlipWord w').length,
          (e.symm ⟨2 + (w'.length + r.1), by simp; omega⟩).1 = 2 + w'.length + r.1 := fun r ↦ by
        have hR : e ⟨2 + w'.length + r.1, by
            have := r.2
            simp only [List.length_append, List.length_cons, tannakaFlipWord_length] at this ⊢
            omega⟩ =
            ⟨2 + (w'.length + r.1), by simp; omega⟩ := by
          apply Fin.ext
          rw [he_val]
          have h2 : ¬ (2 + w'.length + r.1 < 1 + w'.length) := by omega
          have h3 : ¬ (2 + w'.length + r.1 = 1 + w'.length) := by omega
          simp [h2, h3]; omega
        simpa using congrArg Fin.val (e.symm_apply_eq.mpr hR.symm)
      ext j i
      simp only [tannakaTensorHom, tannakaCapMat, capWord, Matrix.of_apply]
      have hiff : ((j (e.symm ⟨0, by simp⟩) = j (e.symm ⟨1, by simp⟩)) ∧
          (∀ r : Fin (tannakaFlipWord w').length,
            j (e.symm ⟨2 + r.1, by
                have := r.2
                simp only [List.length_append, List.length_cons, tannakaFlipWord_length] at this ⊢
                omega⟩) =
              j (e.symm ⟨2 + (w'.length + r.1), by simp; omega⟩))) ↔
          (tannakaIdxFlip (b :: w') (tannakaSplitL j) = tannakaSplitR j) := by
        constructor
        · rintro ⟨h0, hrest⟩
          funext r
          cases r with
          | mk rv hr =>
            cases rv with
            | zero =>
              have hj0 : j (e.symm ⟨0, by simp⟩) = j ⟨0, by simp⟩ :=
                congrArg j (Fin.ext he_symm_0)
              have hj1 : j (e.symm ⟨1, by simp⟩) =
                  j ⟨1 + w'.length, by simp [tannakaFlipWord_length]; omega⟩ :=
                congrArg j (Fin.ext he_symm_1)
              rw [hj0, hj1] at h0
              simp only [tannakaIdxFlip, Equiv.coe_fn_mk, tannakaSplitL, tannakaSplitR]
              have hEqL : j ⟨0, by simp⟩ =
                  j ⟨0, by simp only [List.length_append, List.length_cons]; omega⟩ := rfl
              have hEqR : j ⟨1 + w'.length, by simp [tannakaFlipWord_length]; omega⟩ =
                  j ⟨(b :: w').length + 0, by
                    simp only [List.length_append, List.length_cons, tannakaFlipWord_length]
                    omega⟩ := congrArg j (Fin.ext (by simp; omega))
              rw [← hEqL, ← hEqR]
              exact h0
            | succ rv' =>
              have hr' : rv' < (tannakaFlipWord w').length := by
                simp only [tannakaFlipWord, List.length_map, List.length_cons] at hr ⊢; omega
              have hrv := hrest ⟨rv', hr'⟩
              have hjL : j (e.symm ⟨2 + rv', by
                    simp only [List.length_append, List.length_cons,
                      tannakaFlipWord_length] at hr' ⊢
                    omega⟩) =
                  j ⟨1 + rv', by
                    simp only [List.length_append, List.length_cons,
                      tannakaFlipWord_length] at hr' ⊢
                    omega⟩ :=
                congrArg j (Fin.ext (he_symm_L ⟨rv', by simpa [tannakaFlipWord_length] using hr'⟩))
              have hjR : j (e.symm ⟨2 + (w'.length + rv'), by simp; omega⟩) =
                  j ⟨2 + w'.length + rv', by
                    simp only [List.length_append, List.length_cons,
                      tannakaFlipWord_length] at hr' ⊢
                    omega⟩ :=
                congrArg j (Fin.ext (he_symm_R ⟨rv', hr'⟩))
              rw [hjL, hjR] at hrv
              simp only [tannakaIdxFlip, Equiv.coe_fn_mk, tannakaSplitL, tannakaSplitR]
              have hEqL : j ⟨1 + rv', by
                    simp only [List.length_append, List.length_cons,
                      tannakaFlipWord_length] at hr' ⊢
                    omega⟩ =
                  j ⟨rv' + 1, by
                    simp only [List.length_append, List.length_cons,
                      tannakaFlipWord_length] at hr' ⊢
                    omega⟩ := congrArg j (Fin.ext (by dsimp; omega))
              have hEqR : j ⟨2 + w'.length + rv', by
                    simp only [List.length_append, List.length_cons,
                      tannakaFlipWord_length] at hr' ⊢
                    omega⟩ =
                  j ⟨(b :: w').length + (rv' + 1), by
                    simp only [List.length_append, List.length_cons,
                      tannakaFlipWord_length] at hr' ⊢
                    omega⟩ := congrArg j (Fin.ext (by simp; omega))
              rw [← hEqL, ← hEqR]
              exact hrv
        · intro hall
          refine ⟨?_, fun r ↦ ?_⟩
          · have h0 := congrFun hall ⟨0, by simp [tannakaFlipWord]⟩
            simp only [tannakaIdxFlip, Equiv.coe_fn_mk, tannakaSplitL, tannakaSplitR] at h0
            have hj0 : j (e.symm ⟨0, by simp⟩) = j ⟨0, by simp⟩ :=
              congrArg j (Fin.ext he_symm_0)
            have hj1 : j (e.symm ⟨1, by simp⟩) =
                j ⟨1 + w'.length, by simp [tannakaFlipWord_length]; omega⟩ :=
              congrArg j (Fin.ext he_symm_1)
            rw [hj0, hj1]
            have hEqR : j ⟨1 + w'.length, by simp [tannakaFlipWord_length]; omega⟩ =
                j ⟨(b :: w').length + 0, by
                  simp only [List.length_append, List.length_cons, tannakaFlipWord_length]
                  omega⟩ := congrArg j (Fin.ext (by simp; omega))
            rw [hEqR]
            exact h0
          · have hr' : r.1 + 1 < (tannakaFlipWord (b :: w')).length := by
              have := r.2
              simp only [tannakaFlipWord, List.length_map, List.length_cons] at this ⊢; omega
            have hrv := congrFun hall ⟨r.1 + 1, hr'⟩
            simp only [tannakaIdxFlip, Equiv.coe_fn_mk, tannakaSplitL, tannakaSplitR] at hrv
            have hjL : j (e.symm ⟨2 + r.1, by
                  have := r.2
                  simp only [List.length_append, List.length_cons, tannakaFlipWord_length] at this ⊢
                  omega⟩) =
                j ⟨1 + r.1, by
                  have := r.2
                  simp only [List.length_append, List.length_cons, tannakaFlipWord_length] at this ⊢
                  omega⟩ :=
              congrArg j (Fin.ext (he_symm_L ⟨r.1, by simpa [tannakaFlipWord_length] using r.2⟩))
            have hjR : j (e.symm ⟨2 + (w'.length + r.1), by simp; omega⟩) =
                j ⟨2 + w'.length + r.1, by
                  have := r.2
                  simp only [List.length_append, List.length_cons, tannakaFlipWord_length] at this ⊢
                  omega⟩ :=
              congrArg j (Fin.ext (he_symm_R r))
            rw [hjL, hjR]
            have hEqL : j ⟨1 + r.1, by
                  have := r.2
                  simp only [List.length_append, List.length_cons, tannakaFlipWord_length] at this ⊢
                  omega⟩ =
                j ⟨r.1 + 1, by
                  have := r.2
                  simp only [List.length_append, List.length_cons, tannakaFlipWord_length] at this ⊢
                  omega⟩ := congrArg j (Fin.ext (by dsimp; omega))
            have hEqR : j ⟨2 + w'.length + r.1, by
                  have := r.2
                  simp only [List.length_append, List.length_cons, tannakaFlipWord_length] at this ⊢
                  omega⟩ =
                j ⟨(b :: w').length + (r.1 + 1), by
                  have := r.2
                  simp only [List.length_append, List.length_cons, tannakaFlipWord_length] at this ⊢
                  omega⟩ := congrArg j (Fin.ext (by simp; omega))
            rw [hEqL, hEqR]
            exact hrv
      have hcapL : tannakaSplitL (w₁ := [b, !b]) (w₂ := w' ++ tannakaFlipWord w')
          (fun s ↦ j (e.symm s)) 0 = j (e.symm ⟨0, by simp⟩) ∧
          tannakaSplitL (w₁ := [b, !b]) (w₂ := w' ++ tannakaFlipWord w')
          (fun s ↦ j (e.symm s)) 1 = j (e.symm ⟨1, by simp⟩) := ⟨rfl, rfl⟩
      have hcapR : (tannakaIdxFlip w' (tannakaSplitL (w₁ := w') (w₂ := tannakaFlipWord w')
            (tannakaSplitR (w₁ := [b, !b]) (w₂ := w' ++ tannakaFlipWord w')
              (fun s ↦ j (e.symm s)))) =
            tannakaSplitR (w₁ := w') (w₂ := tannakaFlipWord w')
              (tannakaSplitR (w₁ := [b, !b]) (w₂ := w' ++ tannakaFlipWord w')
                (fun s ↦ j (e.symm s)))) ↔
          (∀ r : Fin (tannakaFlipWord w').length,
            j (e.symm ⟨2 + r.1, by
                have := r.2
                simp only [List.length_append, List.length_cons, tannakaFlipWord_length] at this ⊢
                omega⟩) =
              j (e.symm ⟨2 + (w'.length + r.1), by simp; omega⟩)) :=
        ⟨fun h r ↦ congrFun h r, fun h ↦ funext h⟩
      change (if tannakaSplitL (w₁ := [b, !b]) (w₂ := w' ++ tannakaFlipWord w')
            (fun s ↦ j (e.symm s)) 0 =
          tannakaSplitL (w₁ := [b, !b]) (w₂ := w' ++ tannakaFlipWord w')
            (fun s ↦ j (e.symm s)) 1 then (1 : ℂ) else 0) *
          (if tannakaIdxFlip w' (tannakaSplitL (w₁ := w') (w₂ := tannakaFlipWord w')
            (tannakaSplitR (w₁ := [b, !b]) (w₂ := w' ++ tannakaFlipWord w')
              (fun s ↦ j (e.symm s)))) =
          tannakaSplitR (w₁ := w') (w₂ := tannakaFlipWord w')
            (tannakaSplitR (w₁ := [b, !b]) (w₂ := w' ++ tannakaFlipWord w')
              (fun s ↦ j (e.symm s))) then 1 else 0) = _
      rw [hcapL.1, hcapL.2]
      by_cases hc : tannakaIdxFlip (b :: w') (tannakaSplitL j) = tannakaSplitR j
      · obtain ⟨h0, hrest⟩ := hiff.mpr hc
        rw [ite_eq_left_of_eq_true _ _ (eq_true h0),
          ite_eq_left_of_eq_true _ _ (eq_true (hcapR.mpr hrest)),
          ite_eq_left_of_eq_true _ _ (eq_true hc), mul_one]
      · have hnot := mt hiff.mp hc
        by_cases h0 : j (e.symm ⟨0, by simp⟩) = j (e.symm ⟨1, by simp⟩)
        · have hrest : ¬ (tannakaIdxFlip w' (tannakaSplitL (w₁ := w') (w₂ := tannakaFlipWord w')
              (tannakaSplitR (w₁ := [b, !b]) (w₂ := w' ++ tannakaFlipWord w')
                (fun s ↦ j (e.symm s)))) =
              tannakaSplitR (w₁ := w') (w₂ := tannakaFlipWord w')
                (tannakaSplitR (w₁ := [b, !b]) (w₂ := w' ++ tannakaFlipWord w')
                  (fun s ↦ j (e.symm s)))) :=
            fun h ↦ hnot ⟨h0, hcapR.mp h⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true h0),
            ite_eq_right_of_eq_false _ _ (eq_false hrest),
            ite_eq_right_of_eq_false _ _ (eq_false hc), mul_zero]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h0),
            ite_eq_right_of_eq_false _ _ (eq_false hc), zero_mul]
    rwa [hEq] at hprod

end PermutationMatrices

/-- Right Frobenius vectorization `Mat k l → Mat [] (l ++ flipWord k)`. -/
@[expose]
def tannakaVecMat {N : ℕ} {k l : List Bool} (T : TannakaMat N k l) :
    TannakaMat N [] (l ++ tannakaFlipWord k) :=
  Matrix.of fun j _ ↦ T (tannakaSplitL j) ((tannakaIdxFlip k).symm (tannakaSplitR j))

/-- Inverse of `tannakaVecMat`. -/
@[expose]
def tannakaUnvecMat {N : ℕ} {k l : List Bool}
    (v : TannakaMat N [] (l ++ tannakaFlipWord k)) : TannakaMat N k l :=
  Matrix.of fun b a ↦ v (tannakaJoinIdx b (tannakaIdxFlip k a)) Fin.elim0

/-- Left inverse law for `tannakaUnvecMat` and `tannakaVecMat`. -/
theorem tannakaUnvecMat_vecMat {N : ℕ} {k l : List Bool} (T : TannakaMat N k l) :
    tannakaUnvecMat (tannakaVecMat T) = T := by
  ext b a
  simp [tannakaUnvecMat, tannakaVecMat, tannakaSplitL_joinIdx, tannakaSplitR_joinIdx]

private lemma tannakaVecMat_mem {N : ℕ} (D : TannakaStarCategory N) {k l : List Bool}
    {T : TannakaMat N k l} (hT : T ∈ D.C k l) :
    tannakaVecMat T ∈ D.C [] (l ++ tannakaFlipWord k) := by
  have hprod := D.mul_mem (D.tensor_mem hT (D.one_mem (tannakaFlipWord k))) (capWord_mem D k)
  have hEq : tannakaTensorHom T (1 : TannakaEndM N (tannakaFlipWord k)) * capWord N k =
      tannakaVecMat T := by
    ext j i
    simp only [Matrix.mul_apply, tannakaVecMat, tannakaTensorHom, capWord, Matrix.of_apply,
      Matrix.one_apply]
    let m₀ : TannakaIdx N (k ++ tannakaFlipWord k) :=
      tannakaJoinIdx ((tannakaIdxFlip k).symm (tannakaSplitR j)) (tannakaSplitR j)
    rw [Finset.sum_eq_single m₀]
    · simp [m₀, tannakaSplitL_joinIdx, tannakaSplitR_joinIdx]
    · intro m _ hm
      by_cases hR : tannakaSplitR j = tannakaSplitR m
      · have hnot : tannakaIdxFlip k (tannakaSplitL m) ≠ tannakaSplitR m := by
          intro hcap; apply hm
          rw [← tannakaJoinIdx_split m, ← hR]
          congr 1; apply (tannakaIdxFlip k).injective
          rw [Equiv.apply_symm_apply, hcap, ← hR]
        simp [hR, hnot]
      · simp [hR]
    · intro h; exact False.elim (h (Finset.mem_univ m₀))
  rwa [hEq] at hprod

/-- Inverse Frobenius reciprocity preserves membership in concrete symmetric tensor
`⋆`-categories. -/
theorem tannakaUnvecMat_mem {N : ℕ} (D : TannakaStarCategory N) {k l : List Bool}
    {v : TannakaMat N [] (l ++ tannakaFlipWord k)}
    (hv : v ∈ D.C [] (l ++ tannakaFlipWord k)) :
    tannakaUnvecMat v ∈ D.C k l := by
  have hcapF := tannakaEqMat_mem D rfl (by rw [tannakaFlipWord_flipWord])
    (capWord_mem D (tannakaFlipWord k))
  have hL := tannakaEqMat_mem D rfl (List.append_nil l)
    (D.tensor_mem (D.one_mem l) (D.star_mem hcapF))
  have hR := tannakaEqMat_mem D rfl (List.append_assoc l (tannakaFlipWord k) k)
    (D.tensor_mem hv (D.one_mem k))
  have hprod := D.mul_mem hL hR
  have hEq : tannakaEqMat rfl (List.append_nil l)
      (tannakaTensorHom (1 : TannakaEndM N l)
        (tannakaEqMat rfl (by rw [tannakaFlipWord_flipWord])
          (capWord N (tannakaFlipWord k)))ᴴ) *
      tannakaEqMat rfl (List.append_assoc l (tannakaFlipWord k) k)
        (tannakaTensorHom v (1 : TannakaEndM N k)) =
      tannakaUnvecMat v := by
    ext b a
    simp only [Matrix.mul_apply, tannakaUnvecMat, Matrix.of_apply]
    let m₀ : TannakaIdx N (l ++ (tannakaFlipWord k ++ k)) :=
      tannakaJoinIdx b (tannakaJoinIdx (tannakaIdxFlip k a) a)
    rw [Finset.sum_eq_single m₀]
    · rw [tannakaEqMat_apply, tannakaEqMat_apply]
      simp only [tannakaTensorHom, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
      rw [tannakaEqMat_apply]
      simp only [capWord, Matrix.of_apply]
      have h1 : tannakaSplitL (w₁ := l) (w₂ := [])
          (fun r ↦ b ⟨r.1, by simpa using r.2⟩) = b := by funext r; rfl
      have h2 : tannakaSplitL (w₁ := l) (w₂ := tannakaFlipWord k ++ k) m₀ = b :=
        tannakaSplitL_joinIdx _ _
      have h3 : tannakaSplitL (w₁ := tannakaFlipWord k) (w₂ := tannakaFlipWord (tannakaFlipWord k))
          (fun r ↦ tannakaSplitR (w₁ := l) (w₂ := tannakaFlipWord k ++ k) m₀
            ⟨r.1, by simpa [tannakaFlipWord_flipWord] using r.2⟩) = tannakaIdxFlip k a := by
        funext r
        simp only [m₀, tannakaSplitR_joinIdx, tannakaSplitL, tannakaJoinIdx, r.2, ↓reduceDIte]
      have h4 : tannakaSplitR (w₁ := tannakaFlipWord k) (w₂ := tannakaFlipWord (tannakaFlipWord k))
          (fun r ↦ tannakaSplitR (w₁ := l) (w₂ := tannakaFlipWord k ++ k) m₀
            ⟨r.1, by simpa [tannakaFlipWord_flipWord] using r.2⟩) =
          tannakaIdxFlip (tannakaFlipWord k) (tannakaIdxFlip k a) := by
        funext r
        dsimp only [m₀, tannakaSplitR, tannakaIdxFlip, tannakaJoinIdx]
        have hlt1 : ¬ (l.length + ((tannakaFlipWord k).length + r.1) < l.length) := by omega
        have hlt2 : ¬ (l.length + ((tannakaFlipWord k).length + r.1) - l.length <
            (tannakaFlipWord k).length) := by omega
        simp only [hlt1, hlt2, ↓reduceDIte]
        exact congrArg a (Fin.ext (by dsimp; omega))
      have h5 : tannakaSplitL (w₁ := l ++ tannakaFlipWord k) (w₂ := k)
          (fun r ↦ m₀ ⟨r.1, by rw [← List.append_assoc]; exact r.2⟩) =
          tannakaJoinIdx b (tannakaIdxFlip k a) := by
        funext r
        dsimp only [m₀, tannakaSplitL, tannakaJoinIdx]
        by_cases hr : r.1 < l.length
        · simp [hr]
        · have hr2 : r.1 - l.length < (tannakaFlipWord k).length := by
            have := r.2; simp only [List.length_append] at this; omega
          simp [hr, hr2]
      have h6 : tannakaSplitR (w₁ := l ++ tannakaFlipWord k) (w₂ := k)
          (fun r ↦ m₀ ⟨r.1, by rw [← List.append_assoc]; exact r.2⟩) = a := by
        funext r
        dsimp only [m₀, tannakaSplitR, tannakaJoinIdx]
        have hlt1 : ¬ (l.length + (tannakaFlipWord k).length + r.1 < l.length) := by omega
        have hlt2 : ¬ (l.length + (tannakaFlipWord k).length + r.1 - l.length <
            (tannakaFlipWord k).length) := by omega
        simp only [List.length_append, hlt1, hlt2, ↓reduceDIte]
        exact congrArg a (Fin.ext (by dsimp; omega))
      have h7 : tannakaSplitL (w₁ := []) (w₂ := k) a = Fin.elim0 := tannakaEmptyIdx_eq _
      have h8 : tannakaSplitR (w₁ := []) (w₂ := k) a = a := by funext r; simp [tannakaSplitR]
      simp [h1, h2, h3, h4, h5, h6, h7, h8]
    · intro m _ hm
      rw [tannakaEqMat_apply, tannakaEqMat_apply]
      simp only [tannakaTensorHom, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
      rw [tannakaEqMat_apply]
      simp only [capWord, Matrix.of_apply]
      by_cases h1 : tannakaSplitL (w₁ := l) (w₂ := [])
          (fun r ↦ b ⟨r.1, by simpa using r.2⟩) =
          tannakaSplitL (w₁ := l) (w₂ := tannakaFlipWord k ++ k) m
      · by_cases h2 : tannakaSplitR (w₁ := l ++ tannakaFlipWord k) (w₂ := k)
            (fun r ↦ m ⟨r.1, by rw [← List.append_assoc]; exact r.2⟩) =
            tannakaSplitR (w₁ := []) (w₂ := k) a
        · have hnot : tannakaIdxFlip (tannakaFlipWord k)
              (tannakaSplitL (w₁ := tannakaFlipWord k) (w₂ := tannakaFlipWord (tannakaFlipWord k))
                (fun r ↦ tannakaSplitR (w₁ := l) (w₂ := tannakaFlipWord k ++ k) m
                  ⟨r.1, by simpa [tannakaFlipWord_flipWord] using r.2⟩)) ≠
              tannakaSplitR (w₁ := tannakaFlipWord k) (w₂ := tannakaFlipWord (tannakaFlipWord k))
                (fun r ↦ tannakaSplitR (w₁ := l) (w₂ := tannakaFlipWord k ++ k) m
                  ⟨r.1, by simpa [tannakaFlipWord_flipWord] using r.2⟩) := by
            intro hcap
            apply hm
            rw [← tannakaJoinIdx_split (w₁ := l) (w₂ := tannakaFlipWord k ++ k) m]
            congr 1
            · funext r; exact (congrFun h1 r).symm
            · rw [← tannakaJoinIdx_split (w₁ := tannakaFlipWord k) (w₂ := k) (tannakaSplitR m)]
              congr 1
              · funext r
                have hcap_r := congrFun hcap ⟨r.1, by
                  have := r.2; simpa [tannakaFlipWord_length] using this⟩
                have h2_r := congrFun h2 ⟨r.1, by
                  have := r.2; simpa [tannakaFlipWord_length] using this⟩
                simp only [tannakaIdxFlip, Equiv.coe_fn_mk, tannakaSplitL,
                  tannakaSplitR] at hcap_r h2_r ⊢
                rw [hcap_r]
                have hEqM : m ⟨l.length + ((tannakaFlipWord k).length + r.1), by
                    have := r.2
                    simp only [List.length_append, tannakaFlipWord_length] at this ⊢; omega⟩ =
                    m ⟨(l ++ tannakaFlipWord k).length + r.1, by
                    have := r.2
                    simp only [List.length_append, tannakaFlipWord_length] at this ⊢; omega⟩ :=
                  congrArg m (Fin.ext (by simp [List.length_append]; omega))
                rw [hEqM]
                simpa using h2_r
              · funext r
                have h2_r := congrFun h2 r
                dsimp only [tannakaSplitR] at h2_r ⊢
                have hEqM : m ⟨l.length + ((tannakaFlipWord k).length + r.1), by
                    simp only [List.length_append]; have := r.2; omega⟩ =
                    m ⟨(l ++ tannakaFlipWord k).length + r.1, by
                    simp only [List.length_append]; have := r.2; omega⟩ :=
                  congrArg m (Fin.ext (by simp [List.length_append]; omega))
                rw [hEqM]
                simpa using h2_r
          simp [h1, h2, hnot]
        · simp [h1, h2]
      · simp [h1]
    · intro h; exact False.elim (h (Finset.mem_univ m₀))
  rwa [hEq] at hprod

/-- Left Frobenius vectorization `Mat k l → Mat [] (flipWord k ++ l)`. -/
@[expose]
def tannakaVecMatL {N : ℕ} {k l : List Bool} (T : TannakaMat N k l) :
    TannakaMat N [] (tannakaFlipWord k ++ l) :=
  Matrix.of fun j _ ↦ T (tannakaSplitR j) ((tannakaIdxFlip k).symm (tannakaSplitL j))

/-- Entry formula for `tannakaVecMatL`. -/
theorem tannakaVecMatL_apply {N : ℕ} {k l : List Bool} (T : TannakaMat N k l)
    (j : TannakaIdx N (tannakaFlipWord k ++ l)) (i : TannakaIdx N []) :
    tannakaVecMatL T j i = T (tannakaSplitR j) ((tannakaIdxFlip k).symm (tannakaSplitL j)) :=
  rfl

/-- Inverse of `tannakaVecMatL`. -/
@[expose]
def tannakaUnvecMatL {N : ℕ} {k l : List Bool}
    (v : TannakaMat N [] (tannakaFlipWord k ++ l)) : TannakaMat N k l :=
  Matrix.of fun b a ↦ v (tannakaJoinIdx (tannakaIdxFlip k a) b) Fin.elim0

/-- Entry formula for `tannakaUnvecMatL`. -/
theorem tannakaUnvecMatL_apply {N : ℕ} {k l : List Bool}
    (v : TannakaMat N [] (tannakaFlipWord k ++ l)) (b : TannakaIdx N l) (a : TannakaIdx N k) :
    tannakaUnvecMatL v b a = v (tannakaJoinIdx (tannakaIdxFlip k a) b) Fin.elim0 :=
  rfl

private lemma tannakaVecMatL_unvecMatL {N : ℕ} {k l : List Bool}
    (v : TannakaMat N [] (tannakaFlipWord k ++ l)) :
    tannakaVecMatL (tannakaUnvecMatL v) = v := by
  ext j i
  rw [tannakaEmptyIdx_eq i]
  simp [tannakaVecMatL, tannakaUnvecMatL, tannakaJoinIdx_split]

private lemma tannakaUnvecMatL_vecMatL {N : ℕ} {k l : List Bool} (T : TannakaMat N k l) :
    tannakaUnvecMatL (tannakaVecMatL T) = T := by
  ext b a
  simp [tannakaVecMatL, tannakaUnvecMatL, tannakaSplitL_joinIdx, tannakaSplitR_joinIdx]

private lemma tannakaVecMatL_eq_blockSwap_mul_vecMat {N : ℕ} {k l : List Bool}
    (T : TannakaMat N k l) :
    tannakaBlockSwap N l (tannakaFlipWord k) * tannakaVecMat T = tannakaVecMatL T := by
  ext j i
  simp only [Matrix.mul_apply, tannakaBlockSwap, tannakaVecMat, tannakaVecMatL, Matrix.of_apply]
  let m₀ : TannakaIdx N (l ++ tannakaFlipWord k) :=
    tannakaJoinIdx (tannakaSplitR j) (tannakaSplitL j)
  rw [Finset.sum_eq_single m₀]
  · simp [m₀, tannakaSplitL_joinIdx, tannakaSplitR_joinIdx]
  · intro m _ hm
    have hnot : ¬ (tannakaSplitL j = tannakaSplitR m ∧ tannakaSplitR j = tannakaSplitL m) := by
      rintro ⟨h1, h2⟩
      exact hm (by rw [← tannakaJoinIdx_split m, ← h1, ← h2])
    simp [hnot]
  · intro h; exact False.elim (h (Finset.mem_univ m₀))

/-- Left Frobenius vectorization preserves membership in concrete symmetric tensor
`⋆`-categories. -/
theorem tannakaVecMatL_mem {N : ℕ} (D : TannakaStarCategory N) {k l : List Bool}
    {T : TannakaMat N k l} (hT : T ∈ D.C k l) :
    tannakaVecMatL T ∈ D.C [] (tannakaFlipWord k ++ l) := by
  rw [← tannakaVecMatL_eq_blockSwap_mul_vecMat]
  exact D.mul_mem (tannakaBlockSwap_mem D l (tannakaFlipWord k)) (tannakaVecMat_mem D hT)

/-- Inverse left Frobenius vectorization preserves membership in concrete symmetric tensor
`⋆`-categories. -/
theorem tannakaUnvecMatL_mem {N : ℕ} (D : TannakaStarCategory N) {k l : List Bool}
    {v : TannakaMat N [] (tannakaFlipWord k ++ l)}
    (hv : v ∈ D.C [] (tannakaFlipWord k ++ l)) :
    tannakaUnvecMatL v ∈ D.C k l := by
  have h1 := D.mul_mem (tannakaBlockSwap_mem D (tannakaFlipWord k) l) hv
  have hEq : tannakaUnvecMat (tannakaBlockSwap N (tannakaFlipWord k) l * v) =
      tannakaUnvecMatL v := by
    apply (show Function.Injective (tannakaVecMatL (N := N) (k := k) (l := l)) from
      fun x y h ↦ by rw [← tannakaUnvecMatL_vecMatL x, ← tannakaUnvecMatL_vecMatL y, h])
    rw [tannakaVecMatL_unvecMatL, ← tannakaVecMatL_eq_blockSwap_mul_vecMat]
    have hvu : tannakaVecMat (tannakaUnvecMat (tannakaBlockSwap N (tannakaFlipWord k) l * v)) =
        tannakaBlockSwap N (tannakaFlipWord k) l * v := by
      ext j i
      rw [tannakaEmptyIdx_eq i]
      simp [tannakaVecMat, tannakaUnvecMat, tannakaJoinIdx_split]
    rw [hvu, ← Matrix.mul_assoc, tannakaBlockSwap_mul_self, Matrix.one_mul]
  rw [← hEq]
  exact tannakaUnvecMat_mem D h1

/-- Concrete symmetric tensor `⋆`-categories are closed under entrywise complex conjugation. -/
theorem tannakaConjMat_mem {N : ℕ} (D : TannakaStarCategory N) {k l : List Bool}
    {T : TannakaMat N k l} (hT : T ∈ D.C k l) :
    tannakaConjMat T ∈ D.C (tannakaFlipWord k) (tannakaFlipWord l) := by
  have h1 := tannakaVecMatL_mem D (D.star_mem hT)
  have hfl : tannakaFlipWord l ++ k = tannakaFlipWord l ++ tannakaFlipWord (tannakaFlipWord k) := by
    rw [tannakaFlipWord_flipWord]
  have h2 := tannakaEqMat_mem D rfl hfl h1
  have h3 := tannakaUnvecMat_mem D h2
  have hEq : tannakaUnvecMat (tannakaEqMat rfl hfl (tannakaVecMatL Tᴴ)) = tannakaConjMat T := by
    ext j i
    simp only [tannakaUnvecMat, tannakaConjMat, Matrix.of_apply]
    rw [tannakaEqMat_apply]
    simp only [tannakaVecMatL, Matrix.conjTranspose_apply, Matrix.of_apply]
    have hL : (tannakaIdxFlip l).symm (tannakaSplitL (w₁ := tannakaFlipWord l) (w₂ := k)
        (fun r ↦ tannakaJoinIdx j (tannakaIdxFlip (tannakaFlipWord k) i)
          ⟨r.1, by simpa [tannakaFlipWord_flipWord] using r.2⟩)) = (tannakaIdxFlip l).symm j := by
      congr 1; funext r; simp [tannakaSplitL, tannakaJoinIdx, r.2]
    have hR : tannakaSplitR (w₁ := tannakaFlipWord l) (w₂ := k)
        (fun r ↦ tannakaJoinIdx j (tannakaIdxFlip (tannakaFlipWord k) i)
          ⟨r.1, by simpa [tannakaFlipWord_flipWord] using r.2⟩) = (tannakaIdxFlip k).symm i := by
      funext r
      dsimp only [tannakaSplitR, tannakaJoinIdx, tannakaIdxFlip]
      have hnot : ¬ ((tannakaFlipWord l).length + r.1 < (tannakaFlipWord l).length) := by omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg i (Fin.ext (by dsimp; omega))
    rw [hL, hR]
  rwa [hEq] at h3

private lemma tannakaTensorPower_flipWord {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (w : List Bool) :
    tannakaTensorPower U (tannakaFlipWord w) = tannakaConjMat (tannakaTensorPower U w) := by
  ext i j
  simp only [tannakaTensorPower, tannakaConjMat, Matrix.of_apply, star_prod]
  let e : Fin w.length ≃ Fin (tannakaFlipWord w).length :=
    finCongr (tannakaFlipWord_length w).symm
  rw [← Equiv.prod_comp e]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  have hget : (tannakaFlipWord w).get (e r) = !(w.get r) := by
    simp only [tannakaFlipWord, List.get_eq_getElem, List.getElem_map]
    rfl
  rw [hget, ← star_tannakaPolApply]
  have hi : i (e r) = (tannakaIdxFlip w).symm i r := congrArg i (Fin.ext rfl)
  have hj : j (e r) = (tannakaIdxFlip w).symm j r := congrArg j (Fin.ext rfl)
  rw [hi, hj]

/-- Frobenius vectorization maps `g`-intertwiners to `g^{⊗ (l ++ flipWord k)}`-invariant
vectors for every unitary matrix `g ∈ U_N`. -/
theorem tannakaVecMat_intertwine_of_intertwine {N : ℕ} {k l : List Bool}
    (g : Matrix.unitaryGroup (Fin N) ℂ) (T : TannakaMat N k l)
    (hT : T * tannakaTensorPower (g : Matrix (Fin N) (Fin N) ℂ) k =
      tannakaTensorPower (g : Matrix (Fin N) (Fin N) ℂ) l * T) :
    tannakaTensorPower (g : Matrix (Fin N) (Fin N) ℂ) (l ++ tannakaFlipWord k) *
      tannakaVecMat T = tannakaVecMat T := by
  have hgU : (g : Matrix (Fin N) (Fin N) ℂ) * (g : Matrix (Fin N) (Fin N) ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp g.property
  have hUk : tannakaTensorPower (g : Matrix (Fin N) (Fin N) ℂ) k *
      (tannakaTensorPower (g : Matrix (Fin N) (Fin N) ℂ) k)ᴴ = 1 := by
    rw [tannakaTensorPower_conjTranspose, ← tannakaTensorPower_mul, hgU, tannakaTensorPower_one]
  have hconj : tannakaTensorPower (g : Matrix (Fin N) (Fin N) ℂ) l * T *
      (tannakaTensorPower (g : Matrix (Fin N) (Fin N) ℂ) k)ᴴ = T := by
    rw [← hT, Matrix.mul_assoc, hUk, Matrix.mul_one]
  ext j z
  rw [tannakaEmptyIdx_eq z]
  simp only [Matrix.mul_apply, tannakaTensorPower_append, tannakaTensorHom, tannakaVecMat,
    Matrix.of_apply]
  rw [← Equiv.sum_comp (tannakaSplitEquiv N l (tannakaFlipWord k)).symm, Fintype.sum_prod_type]
  simp only [tannakaSplitEquiv, Equiv.coe_fn_symm_mk, tannakaSplitL_joinIdx, tannakaSplitR_joinIdx]
  rw [Finset.sum_comm]
  rw [← Equiv.sum_comp (tannakaIdxFlip k)]
  have hstep : ∑ x : TannakaIdx N k, ∑ y : TannakaIdx N l,
      tannakaTensorPower (g : Matrix (Fin N) (Fin N) ℂ) l (tannakaSplitL j) y *
        tannakaTensorPower (g : Matrix (Fin N) (Fin N) ℂ) (tannakaFlipWord k)
          (tannakaSplitR j) (tannakaIdxFlip k x) *
        T y ((tannakaIdxFlip k).symm (tannakaIdxFlip k x)) =
      (tannakaTensorPower (g : Matrix (Fin N) (Fin N) ℂ) l * T *
        (tannakaTensorPower (g : Matrix (Fin N) (Fin N) ℂ) k)ᴴ)
        (tannakaSplitL j) ((tannakaIdxFlip k).symm (tannakaSplitR j)) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, tannakaTensorPower_flipWord,
      tannakaConjMat, Matrix.of_apply, Equiv.symm_apply_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  rw [hstep, hconj]

end PaperLib.RepresentationTheory.Compact
