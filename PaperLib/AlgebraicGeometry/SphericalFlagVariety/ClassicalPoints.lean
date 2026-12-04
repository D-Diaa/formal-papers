module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.SignedPerm
public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.TypeBModel
public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.TypeCModel
public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.TypeDModel
import PaperLib.AlgebraicGeometry.SphericalFlagVariety.TypeAModel

/-!
# Weyl Permutation Elements and Root Exponentials for Classical Groups

This module provides explicit signed permutation elements and root-subgroup exponentials in the
concrete matrix Chevalley groups `(classicalDatumB l hl).points K`,
`(classicalDatumC l hl).points K`, and `(classicalDatumD l hl).points K`.

## Main declarations

- Type `B_l`: `toMatBHom`, `simpleExpPosB`, `simpleExpNegB`, `weylSwapB`, `liftPairPermB`,
  `exists_liftPairPermB`, `exists_pairFlipB`, longest element `exists_w0B`, long root exponentials
  `exists_longRootExpB`, and short root exponentials `exists_shortRootExpB`.
- Type `C_l`: `toMatCHom`, `simpleExpPosC`, `simpleExpNegC`, `weylSwapC`, `liftPairPermC`,
  `exists_liftPairPermC`, `exists_pairFlipC`, longest element `exists_w0C`, short root exponentials
  `exists_shortRootExpC`, and long root exponentials `exists_longRootExpC`.
- Type `D_l`: `toMatDHom`, `simpleExpPosD`, `simpleExpNegD`, `weylSwapD`, `liftPairPermD`,
  `exists_liftPairPermD`, `exists_doubleFlipD`, longest-type Weyl elements `exists_w0D_even`,
  `w0PermDOdd`, `exists_w0D_odd`, and arbitrary root exponentials `exists_rootExpD`.
-/

public section

universe u

open scoped Matrix

namespace TauCeti.DynkinType

private theorem prod_sign_sq_one {K : Type*} [CommRing K] {a b : K}
    (ha : a * a = 1) (hb : b * b = 1) : (a * b) * (a * b) = 1 := by
  calc (a * b) * (a * b) = (a * a) * (b * b) := by ring
    _ = 1 := by rw [ha, hb, mul_one]

private theorem mul_sign_cancel {K : Type*} [CommRing K] {a b u : K}
    (ha : a * a = 1) (hb : b * b = 1) : (a * b) * u * (a * b) = u := by
  calc (a * b) * u * (a * b) = ((a * b) * (a * b)) * u := by ring
    _ = u := by rw [prod_sign_sq_one ha hb, one_mul]

private theorem conj_one_add_smul_sub_single {n : ℕ} {K : Type u} [Field K]
    {G Ginv X0 : Matrix (Fin n) (Fin n) K} {p q p' q' : Fin n} {a b c d u : K}
    (hGG : G * Ginv = 1)
    (hconj : G * X0 * Ginv = Matrix.single p q a - Matrix.single p' q' b)
    (hsign : b = d * a) (hcu : c * u * a = u) :
    G * (1 + (c * u) • X0) * Ginv =
      1 + u • (Matrix.single p q 1 - d • Matrix.single p' q' 1) := by
  have h1 : c * u * (d * a) = u * d := by linear_combination d * hcu
  rw [mul_add, add_mul, Matrix.mul_one, hGG, Matrix.mul_smul, Matrix.smul_mul, hconj, hsign,
    smul_sub, smul_sub, Matrix.smul_single, Matrix.smul_single, Matrix.smul_single,
    Matrix.smul_single, Matrix.smul_single]
  simp only [smul_eq_mul, mul_one, hcu, h1]

private theorem skew_of_entry_rel {n : ℕ} {K : Type u} [Field K]
    {rev : Fin n → Fin n} (hrev : ∀ x, rev (rev x) = x)
    {w : Fin n → K} {Ω M : Matrix (Fin n) (Fin n) K}
    (hΩ : ∀ r s, Ω r s = if r = rev s then w r else 0)
    (hM : ∀ r s, w (rev r) * M r s + w (rev s) * M (rev s) (rev r) = 0) :
    Mᵀ * Ω + Ω * M = 0 := by
  ext r s
  rw [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_single (rev s), Finset.sum_eq_single (rev r)]
  · rw [Matrix.transpose_apply, hΩ, hΩ, hrev]; simp only [↓reduceIte]
    have h := hM (rev r) s; rw [hrev] at h; linear_combination h
  · intro k _ hk; rw [hΩ]
    have hne : r ≠ rev k := fun h ↦ hk (by rw [h, hrev])
    simp only [eq_false hne, ↓reduceIte, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim
  · intro k _ hk; rw [hΩ]; simp only [eq_false hk, ↓reduceIte, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem entry_rel_of_skew {n : ℕ} {K : Type u} [Field K]
    {rev : Fin n → Fin n} (hrev : ∀ x, rev (rev x) = x)
    {w : Fin n → K} {Ω M : Matrix (Fin n) (Fin n) K}
    (hΩ : ∀ r s, Ω r s = if r = rev s then w r else 0)
    (hskew : Mᵀ * Ω + Ω * M = 0) (r s : Fin n) :
    w (rev r) * M r s + w (rev s) * M (rev s) (rev r) = 0 := by
  have hent := congrFun (congrFun hskew (rev r)) s
  rw [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_single (rev s), Finset.sum_eq_single r] at hent
  · rw [Matrix.transpose_apply, hΩ, hΩ] at hent; simp only [↓reduceIte] at hent
    linear_combination hent
  · intro k _ hk; rw [hΩ]
    have hne : rev r ≠ rev k := fun h ↦ hk (by rw [← hrev k, ← h, hrev])
    simp only [eq_false hne, ↓reduceIte, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim
  · intro k _ hk; rw [hΩ]; simp only [eq_false hk, ↓reduceIte, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ### Part 1: Type `B_l` Weyl elements and root exponentials -/

section TypeBPoints

/-- Matrix homomorphism `toMatB` on `(classicalDatumB l hl).points K`. -/
def toMatBHom (l : ℕ) (hl : (DynkinType.B l).Valid) (K : Type u) [Field K] :
    (classicalDatumB l hl).points K →* Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) K where
  toFun := toMatB
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Evaluating `toMatBHom l hl K` at `g` returns `toMatB g`. -/
theorem toMatBHom_apply (l : ℕ) (hl : (DynkinType.B l).Valid) (K : Type u) [Field K]
    (g : (classicalDatumB l hl).points K) : toMatBHom l hl K g = toMatB g := by rfl

/-- Simple positive root subgroup element `x_{α_i}(u)` in `(classicalDatumB l hl).points K`. -/
noncomputable def simpleExpPosB (l : ℕ) (hl : (DynkinType.B l).Valid)
    (K : Type u) [Field K] (i : Fin (DynkinType.B l).rank) (u : K) :
    (classicalDatumB l hl).points K :=
  (classicalDatumB l hl).rootSubgroupPoints ((DynkinType.B l).simpleIndex hl i) K
    (Multiplicative.ofAdd u)

/-- Simple negative root subgroup element `x_{-α_i}(u)` in `(classicalDatumB l hl).points K`. -/
noncomputable def simpleExpNegB (l : ℕ) (hl : (DynkinType.B l).Valid)
    (K : Type u) [Field K] (i : Fin (DynkinType.B l).rank) (u : K) :
    (classicalDatumB l hl).points K :=
  (classicalDatumB l hl).rootSubgroupPoints
    (((DynkinType.B l).simplyConnectedRootDatum hl).reflectionPerm
      ((DynkinType.B l).simpleIndex hl i) ((DynkinType.B l).simpleIndex hl i)) K
    (Multiplicative.ofAdd u)

/-- In characteristic zero, matrix formula for `simpleExpPosB` when `i + 1 < l`. -/
theorem coe_simpleExpPosB_of_lt (l : ℕ) (hl : (DynkinType.B l).Valid)
    (K : Type u) [Field K] [CharZero K] {i : Fin (DynkinType.B l).rank} (hi : i.1 + 1 < l)
    (u : K) :
    toMatB (simpleExpPosB l hl K i u) =
      1 + u • (Matrix.single (⟨i.1, by omega⟩ : Fin (2 * l + 1))
            ⟨i.1 + 1, by omega⟩ (1 : K) -
          Matrix.single ⟨2 * l - 1 - i.1, by omega⟩ ⟨2 * l - i.1, by omega⟩ 1) := by
  have hsq : ((classicalDatumB l hl).matrixRep K
      (1 ⊗ₜ[ℚ] (DynkinType.B l).chevalleySystem hl
        ((DynkinType.B l).simpleIndex hl i))) ^ 2 = 0 := by
    rw [DynkinType.chevalleySystem_simpleIndex, matrixRep_classicalDatumB_e_of_lt l hl K hi]
    exact doubleSingle_sq_zero_of_vals (by dsimp; omega) (by dsimp; omega)
      (by dsimp; omega) (by dsimp; omega)
  have h := (classicalDatumB l hl).coe_rootSubgroupPoints_eq_one_add_of_sq_zero K
    ((DynkinType.B l).simpleIndex hl i) u hsq
  rw [DynkinType.chevalleySystem_simpleIndex, matrixRep_classicalDatumB_e_of_lt l hl K hi] at h
  exact h

/-- In characteristic zero, matrix formula for `simpleExpNegB` when `i + 1 < l`. -/
theorem coe_simpleExpNegB_of_lt (l : ℕ) (hl : (DynkinType.B l).Valid)
    (K : Type u) [Field K] [CharZero K] {i : Fin (DynkinType.B l).rank} (hi : i.1 + 1 < l)
    (u : K) :
    toMatB (simpleExpNegB l hl K i u) =
      1 + u • (Matrix.single (⟨i.1 + 1, by omega⟩ : Fin (2 * l + 1))
            ⟨i.1, by omega⟩ (1 : K) -
          Matrix.single ⟨2 * l - i.1, by omega⟩ ⟨2 * l - 1 - i.1, by omega⟩ 1) := by
  have hsq : ((classicalDatumB l hl).matrixRep K
      (1 ⊗ₜ[ℚ] (DynkinType.B l).chevalleySystem hl
        (((DynkinType.B l).simplyConnectedRootDatum hl).reflectionPerm
          ((DynkinType.B l).simpleIndex hl i) ((DynkinType.B l).simpleIndex hl i)))) ^ 2 = 0 := by
    rw [DynkinType.chevalleySystem_reflectionPerm_simpleIndex,
      matrixRep_classicalDatumB_f_of_lt l hl K hi]
    exact doubleSingle_sq_zero_of_vals (by dsimp; omega) (by dsimp; omega)
      (by dsimp; omega) (by dsimp; omega)
  have h := (classicalDatumB l hl).coe_rootSubgroupPoints_eq_one_add_of_sq_zero K
    (((DynkinType.B l).simplyConnectedRootDatum hl).reflectionPerm
      ((DynkinType.B l).simpleIndex hl i) ((DynkinType.B l).simpleIndex hl i)) u hsq
  rw [DynkinType.chevalleySystem_reflectionPerm_simpleIndex,
    matrixRep_classicalDatumB_f_of_lt l hl K hi] at h; exact h

/-- In characteristic zero, matrix formula for `simpleExpPosB` at the last node (`i = l - 1`). -/
theorem coe_simpleExpPosB_last (l : ℕ) (hl : (DynkinType.B l).Valid)
    (K : Type u) [Field K] [CharZero K] {i : Fin (DynkinType.B l).rank} (hi : ¬(i.1 + 1 < l))
    (u : K) :
    toMatB (simpleExpPosB l hl K i u) =
      1 + u • (Matrix.single
            (⟨l - 1, by have := DynkinType.valid_B.mp hl; omega⟩ : Fin (2 * l + 1))
            ⟨l, by omega⟩ (2 : K) -
          Matrix.single ⟨l, by omega⟩
            ⟨l + 1, by have := DynkinType.valid_B.mp hl; omega⟩ 1) -
        (u ^ 2) • Matrix.single ⟨l - 1, by have := DynkinType.valid_B.mp hl; omega⟩
          ⟨l + 1, by have := DynkinType.valid_B.mp hl; omega⟩ (1 : K) := by
  have hl2 : 2 ≤ l := DynkinType.valid_B.mp hl
  let a : Fin (2 * l + 1) := ⟨l - 1, by omega⟩
  let m : Fin (2 * l + 1) := ⟨l, by omega⟩
  let b : Fin (2 * l + 1) := ⟨l + 1, by omega⟩
  have ham : a ≠ m := Fin.ne_of_val_ne (by dsimp [a, m]; omega)
  have hab : a ≠ b := Fin.ne_of_val_ne (by dsimp [a, b]; omega)
  have hmb : m ≠ b := Fin.ne_of_val_ne (by dsimp [m, b]; omega)
  let X : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) K :=
    Matrix.single a m (2 : K) - Matrix.single m b 1
  have hX2 : X ^ 2 = Matrix.single a b (-2 : K) := by
    rw [sq]; dsimp [X]
    simp only [sub_mul, mul_sub, matrix_single_mul_single, eq_self, eq_false ham.symm,
      eq_false hab.symm, eq_false hmb.symm, ↓reduceIte, mul_one, sub_zero, zero_sub]
    ext r s; simp only [Matrix.neg_apply, Matrix.single_apply]; split_ifs <;> ring
  have hX3 : X ^ 3 = 0 := by
    rw [pow_succ, hX2]; dsimp [X]
    simp only [mul_sub, matrix_single_mul_single, eq_false hab.symm, eq_false hmb.symm,
      ↓reduceIte, sub_self]
  have hcube : ((classicalDatumB l hl).matrixRep K
      (1 ⊗ₜ[ℚ] (DynkinType.B l).chevalleySystem hl
        ((DynkinType.B l).simpleIndex hl i))) ^ 3 = 0 := by
    rw [DynkinType.chevalleySystem_simpleIndex, matrixRep_classicalDatumB_e_last l hl K hi]
    exact hX3
  have h0 := (classicalDatumB l hl).coe_rootSubgroupPoints_eq_one_add_of_cube_zero K
    ((DynkinType.B l).simpleIndex hl i) u hcube
  rw [DynkinType.chevalleySystem_simpleIndex, matrixRep_classicalDatumB_e_last l hl K hi] at h0
  have h : toMatB (simpleExpPosB l hl K i u) =
      (1 : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) K) + u • X +
        ((2 : K)⁻¹ * u ^ 2) • X ^ 2 := h0
  rw [h, hX2, Matrix.smul_single]
  have hcoef : ((2 : K)⁻¹ * u ^ 2) • (-2 : K) = (-(u ^ 2)) • (1 : K) := by
    simp only [smul_eq_mul]; have h2 : (2 : K) ≠ 0 := two_ne_zero; field_simp [h2]
  rw [hcoef, ← Matrix.smul_single, neg_smul, ← sub_eq_add_neg]

/-- In characteristic zero, matrix formula for `simpleExpNegB` at the last node (`i = l - 1`). -/
theorem coe_simpleExpNegB_last (l : ℕ) (hl : (DynkinType.B l).Valid)
    (K : Type u) [Field K] [CharZero K] {i : Fin (DynkinType.B l).rank} (hi : ¬(i.1 + 1 < l))
    (u : K) :
    toMatB (simpleExpNegB l hl K i u) =
      1 + u • (Matrix.single (⟨l, by omega⟩ : Fin (2 * l + 1))
            ⟨l - 1, by have := DynkinType.valid_B.mp hl; omega⟩ (1 : K) -
          Matrix.single ⟨l + 1, by have := DynkinType.valid_B.mp hl; omega⟩
            ⟨l, by omega⟩ 2) -
        (u ^ 2) • Matrix.single ⟨l + 1, by have := DynkinType.valid_B.mp hl; omega⟩
          ⟨l - 1, by have := DynkinType.valid_B.mp hl; omega⟩ (1 : K) := by
  have hl2 : 2 ≤ l := DynkinType.valid_B.mp hl
  let a : Fin (2 * l + 1) := ⟨l - 1, by omega⟩
  let m : Fin (2 * l + 1) := ⟨l, by omega⟩
  let b : Fin (2 * l + 1) := ⟨l + 1, by omega⟩
  have ham : a ≠ m := Fin.ne_of_val_ne (by dsimp [a, m]; omega)
  have hab : a ≠ b := Fin.ne_of_val_ne (by dsimp [a, b]; omega)
  have hmb : m ≠ b := Fin.ne_of_val_ne (by dsimp [m, b]; omega)
  let X : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) K :=
    Matrix.single m a (1 : K) - Matrix.single b m 2
  have hX2 : X ^ 2 = Matrix.single b a (-2 : K) := by
    rw [sq]; dsimp [X]
    simp only [sub_mul, mul_sub, matrix_single_mul_single, eq_self, eq_false ham, eq_false hab,
      eq_false hmb, ↓reduceIte, mul_one, sub_zero, zero_sub]
    ext r s; simp only [Matrix.neg_apply, Matrix.single_apply]; split_ifs <;> ring
  have hX3 : X ^ 3 = 0 := by
    rw [pow_succ, hX2]; dsimp [X]
    simp only [mul_sub, matrix_single_mul_single, eq_false ham, eq_false hab, ↓reduceIte, sub_self]
  have hcube : ((classicalDatumB l hl).matrixRep K
      (1 ⊗ₜ[ℚ] (DynkinType.B l).chevalleySystem hl
        (((DynkinType.B l).simplyConnectedRootDatum hl).reflectionPerm
          ((DynkinType.B l).simpleIndex hl i) ((DynkinType.B l).simpleIndex hl i)))) ^ 3 = 0 := by
    rw [DynkinType.chevalleySystem_reflectionPerm_simpleIndex,
      matrixRep_classicalDatumB_f_last l hl K hi]; exact hX3
  have h0 := (classicalDatumB l hl).coe_rootSubgroupPoints_eq_one_add_of_cube_zero K
    (((DynkinType.B l).simplyConnectedRootDatum hl).reflectionPerm
      ((DynkinType.B l).simpleIndex hl i) ((DynkinType.B l).simpleIndex hl i)) u hcube
  rw [DynkinType.chevalleySystem_reflectionPerm_simpleIndex,
    matrixRep_classicalDatumB_f_last l hl K hi] at h0
  have h : toMatB (simpleExpNegB l hl K i u) =
      (1 : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) K) + u • X +
        ((2 : K)⁻¹ * u ^ 2) • X ^ 2 := h0
  rw [h, hX2, Matrix.smul_single]
  have hcoef : ((2 : K)⁻¹ * u ^ 2) • (-2 : K) = (-(u ^ 2)) • (1 : K) := by
    simp only [smul_eq_mul]; have h2 : (2 : K) ≠ 0 := two_ne_zero; field_simp [h2]
  rw [hcoef, ← Matrix.smul_single, neg_smul, ← sub_eq_add_neg]

/-- Simple Weyl reflection `s_i = x_i(1) x_{-i}(-1) x_i(1)` in `(classicalDatumB l hl).points K`. -/
noncomputable def weylSwapB (l : ℕ) (hl : (DynkinType.B l).Valid)
    (K : Type u) [Field K] (i : Fin (DynkinType.B l).rank) :
    (classicalDatumB l hl).points K :=
  simpleExpPosB l hl K i 1 * simpleExpNegB l hl K i (-1) * simpleExpPosB l hl K i 1

private theorem revB_disj (l : ℕ) (x : Fin (2 * l + 1)) (hx : x.1 < l) : ¬((revB l x).1 < l) := by
  simp only [revB_val]; omega

private theorem deltaB_eq_of_ne {l : ℕ} {K : Type u} [Field K] {a : Fin (2 * l + 1)}
    (ha : a.1 ≠ l) : deltaB l K a = 1 := by
  change (if a.1 = l then (2 : K) else 1) = 1; simp only [eq_false ha, ↓reduceIte]

private theorem deltaB_eq_two {l : ℕ} {K : Type u} [Field K] {a : Fin (2 * l + 1)}
    (ha : a.1 = l) : deltaB l K a = 2 := by
  change (if a.1 = l then (2 : K) else 1) = 2; simp only [eq_true ha, ↓reduceIte]

/-- Pair-permutation lift into `Equiv.Perm (Fin (2 * l + 1))` for type `B_l`. -/
def liftPairPermB (l : ℕ) (π : Equiv.Perm (Fin l)) : Equiv.Perm (Fin (2 * l + 1)) :=
  liftPairPerm (revB l) (revB_revB l) (by omega) (revB_disj l) π

/-- In characteristic zero, for `i + 1 < l`, `weylSwapB` lifts the swap `(i, i + 1)`. -/
theorem isSignedPerm_weylSwapB_of_lt (l : ℕ) (hl : (DynkinType.B l).Valid)
    (K : Type u) [Field K] [CharZero K] {i : Fin (DynkinType.B l).rank} (hi : i.1 + 1 < l) :
    IsSignedPerm (toMatBHom l hl K)
      (liftPairPermB l (Equiv.swap ⟨i.1, i.2⟩ ⟨i.1 + 1, hi⟩))
      (weylSwapB l hl K i) := by
  let a : Fin (2 * l + 1) := ⟨i.1, by omega⟩
  let b : Fin (2 * l + 1) := ⟨i.1 + 1, by omega⟩
  let a' : Fin (2 * l + 1) := revB l a
  let b' : Fin (2 * l + 1) := revB l b
  have ha' : a' = ⟨2 * l - i.1, by omega⟩ := Fin.ext rfl
  have hb' : b' = ⟨2 * l - 1 - i.1, by omega⟩ := Fin.ext (by simp only [b', b, revB_val]; omega)
  refine isSignedPerm_of_eq (toMatBHom l hl K) _ _ (fun s ↦ if s = a ∨ s = a' then -1 else 1)
    (fun s ↦ by split_ifs <;> ring) fun r s ↦ ?_
  rw [liftPairPermB, liftPairPerm_swap]
  change (toMatB (simpleExpPosB l hl K i 1) * toMatB (simpleExpNegB l hl K i (-1)) *
    toMatB (simpleExpPosB l hl K i 1)) r s = _
  rw [coe_simpleExpPosB_of_lt l hl K hi, coe_simpleExpNegB_of_lt l hl K hi, ← ha', ← hb']
  have ha_val : a.1 = i.1 := rfl
  have hb_val : b.1 = i.1 + 1 := rfl
  have ha'_val : a'.1 = 2 * l - i.1 := congrArg Fin.val ha'
  have hb'_val : b'.1 = 2 * l - 1 - i.1 := congrArg Fin.val hb'
  exact doubleSwapMatrix_eq_of_vals (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) r s

/-- In characteristic zero, `weylSwapB` at `l - 1` lifts the pair swap `(l - 1, revB (l - 1))`. -/
theorem isSignedPerm_weylSwapB_last (l : ℕ) (hl : (DynkinType.B l).Valid)
    (K : Type u) [Field K] [CharZero K] :
    IsSignedPerm (toMatBHom l hl K)
      (Equiv.swap ⟨l - 1, by have := DynkinType.valid_B.mp hl; omega⟩
        (revB l ⟨l - 1, by have := DynkinType.valid_B.mp hl; omega⟩))
      (weylSwapB l hl K
        ⟨l - 1, by have := DynkinType.valid_B.mp hl; change l - 1 < l; omega⟩) := by
  have hl2 : 2 ≤ l := DynkinType.valid_B.mp hl
  let i : Fin (DynkinType.B l).rank := ⟨l - 1, by change l - 1 < l; omega⟩
  have hi : ¬(i.1 + 1 < l) := by dsimp [i]; omega
  let a : Fin (2 * l + 1) := ⟨l - 1, by omega⟩
  let m : Fin (2 * l + 1) := ⟨l, by omega⟩
  let b : Fin (2 * l + 1) := ⟨l + 1, by omega⟩
  have hrev_a : revB l a = b := Fin.ext (by simp only [a, b, revB_val]; omega)
  have ham : a ≠ m := Fin.ne_of_val_ne (by dsimp [a, m]; omega)
  have hab : a ≠ b := Fin.ne_of_val_ne (by dsimp [a, b]; omega)
  have hmb : m ≠ b := Fin.ne_of_val_ne (by dsimp [m, b]; omega)
  rw [hrev_a]
  refine isSignedPerm_of_eq (toMatBHom l hl K) (Equiv.swap a b) _
    (fun s ↦ if s = a ∨ s = m ∨ s = b then -1 else 1)
    (fun s ↦ by split_ifs <;> ring) fun r s ↦ ?_
  have hs2 : ∀ x y : Fin (2 * l + 1),
      Matrix.single x y (2 : K) = (2 : K) • Matrix.single x y 1 := fun x y ↦ by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have hmat : toMatB (weylSwapB l hl K i) =
      1 - Matrix.single a a 1 - (2 : K) • Matrix.single m m 1 - Matrix.single b b 1 -
        Matrix.single a b 1 - Matrix.single b a 1 := by
    change toMatB (simpleExpPosB l hl K i 1) * toMatB (simpleExpNegB l hl K i (-1)) *
      toMatB (simpleExpPosB l hl K i 1) = _
    rw [coe_simpleExpPosB_last l hl K hi, coe_simpleExpNegB_last l hl K hi]
    have hneg1 : (-1 : K) ^ 2 = 1 := by ring
    simp only [one_pow, hneg1, one_smul, neg_smul]
    change (1 + (Matrix.single a m (2 : K) - Matrix.single m b 1) - Matrix.single a b 1) *
      (1 + -(Matrix.single m a (1 : K) - Matrix.single b m 2) - Matrix.single b a 1) *
      (1 + (Matrix.single a m (2 : K) - Matrix.single m b 1) - Matrix.single a b 1) = _
    rw [hs2 a m, hs2 b m]
    have h12 :
        ((1 : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) K) +
            ((2 : K) • Matrix.single a m (1 : K) - Matrix.single m b 1) - Matrix.single a b 1) *
          (1 + -(Matrix.single m a 1 - (2 : K) • Matrix.single b m 1) - Matrix.single b a 1) =
        1 - Matrix.single a a 1 - (2 : K) • Matrix.single m m 1 - Matrix.single a b 1 -
          Matrix.single m b 1 - Matrix.single b a 1 + (2 : K) • Matrix.single b m 1 := by
      simp only [add_mul, mul_add, sub_mul, mul_sub, neg_sub, Matrix.one_mul,
        Matrix.smul_mul, Matrix.mul_smul, matrix_single_mul_single, eq_self,
        eq_false hmb, eq_false hmb.symm, ↓reduceIte, mul_one, smul_zero]; module
    rw [h12]
    simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_smul, matrix_single_mul_single, eq_self, eq_false ham,
      eq_false ham.symm, eq_false hab.symm, eq_false hmb.symm, ↓reduceIte, mul_one, smul_zero]
    module
  change toMatB (weylSwapB l hl K i) r s = _; rw [hmat]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.single_apply,
    smul_eq_mul]
  by_cases hsa : s = a
  · simp only [hsa, Equiv.swap_apply_left, eq_self, eq_false ham.symm, eq_false hab.symm,
      true_or, and_true, and_false, ↓reduceIte, mul_zero, eq_comm (a := a) (b := r),
      eq_comm (a := b) (b := r)]; split_ifs <;> ring
  · by_cases hsb : s = b
    · simp only [hsb, Equiv.swap_apply_right, eq_self, eq_false hab, eq_false hmb,
        or_true, and_true, and_false, ↓reduceIte, mul_zero, eq_comm (a := a) (b := r),
        eq_comm (a := b) (b := r)]; split_ifs <;> ring
    · by_cases hsm : s = m
      · simp only [hsm, Equiv.swap_apply_of_ne_of_ne ham.symm hmb, eq_self, eq_false ham,
          eq_false hmb.symm, true_or, or_true, and_true, and_false, ↓reduceIte,
          eq_comm (a := m) (b := r)]; split_ifs <;> ring
      · simp only [Equiv.swap_apply_of_ne_of_ne hsa hsb, eq_false hsa, eq_false hsm,
          eq_false hsb, eq_false (Ne.symm hsa), eq_false (Ne.symm hsm), eq_false (Ne.symm hsb),
          or_self, and_false, ↓reduceIte, mul_zero]; split_ifs <;> ring

/-- In characteristic zero, every `π : Equiv.Perm (Fin l)` lifts to a signed permutation in the
type `B_l` group. -/
theorem exists_liftPairPermB (l : ℕ) (hl : (DynkinType.B l).Valid)
    (K : Type u) [Field K] [CharZero K] (π : Equiv.Perm (Fin l)) :
    ∃ g : (classicalDatumB l hl).points K,
      IsSignedPerm (toMatBHom l hl K) (liftPairPermB l π) g :=
  exists_isSignedPerm_liftPairPerm (toMatBHom l hl K)
    (fun i hi ↦ ⟨weylSwapB l hl K ⟨i.1, i.2⟩, isSignedPerm_weylSwapB_of_lt l hl K hi⟩) π

/-- In characteristic zero, every pair swap `(a, revB l a)` lifts to a signed permutation in the
type `B_l` group. -/
theorem exists_pairFlipB (l : ℕ) (hl : (DynkinType.B l).Valid)
    (K : Type u) [Field K] [CharZero K] (a : Fin l) :
    ∃ g : (classicalDatumB l hl).points K,
      IsSignedPerm (toMatBHom l hl K)
        (Equiv.swap ⟨a.1, by omega⟩ (revB l ⟨a.1, by omega⟩)) g :=
  exists_isSignedPerm_pairFlip_of_base (toMatBHom l hl K)
    (exists_liftPairPermB l hl K) ⟨l - 1, by have := DynkinType.valid_B.mp hl; omega⟩
    ⟨_, isSignedPerm_weylSwapB_last l hl K⟩ a

/-- In characteristic zero, longest Weyl element `w_0` of type `B_l` lifts `revB l`. -/
theorem exists_w0B (l : ℕ) (hl : (DynkinType.B l).Valid) (K : Type u) [Field K] [CharZero K] :
    ∃ g : (classicalDatumB l hl).points K,
      IsSignedPerm (toMatBHom l hl K) (involPerm (revB l) (revB_revB l)) g :=
  exists_isSignedPerm_allFlips (toMatBHom l hl K) (revB_revB l) (by omega) (revB_disj l)
    (fun x ↦ by
      by_cases h1 : x.1 < l
      · exact Or.inl h1
      · by_cases h2 : (revB l x).1 < l
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Fin.ext (by simp only [revB_val] at h2 ⊢; omega))))
    (exists_pairFlipB l hl K)

private theorem skew_of_mem_soB {l : ℕ} {K : Type u} [Field K]
    {M : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) K} (hM : M ∈ soBSubalgebra l K) :
    Mᵀ * omegaB l K + omegaB l K * M = 0 :=
  skew_of_entry_rel (revB_revB l) (omegaB_apply l K) fun r s ↦ by
    have h := (mem_soBSubalgebra_iff l K M).mp hM r s
    have hrev : ∀ x : Fin (2 * l + 1), deltaB l K (revB l x) = deltaB l K x := fun x ↦ by
      change (if (revB l x).1 = l then (2 : K) else 1) = if x.1 = l then 2 else 1
      have hiff : (revB l x).1 = l ↔ x.1 = l := by simp only [revB_val]; omega
      simp only [hiff]
    rw [hrev, hrev]; exact h

/-- Over an algebraically closed field `K` of characteristic zero, long root exponential
`1 + u • (E_{p, q} - E_{revB q, revB p})` in `(classicalDatumB l hl).points K` for `p, q ≠ l`
with `p ≠ q` and `p ≠ revB l q`. -/
theorem exists_longRootExpB (l : ℕ) (hl : (DynkinType.B l).Valid)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (p q : Fin (2 * l + 1)) (hpl : p.1 ≠ l) (hql : q.1 ≠ l) (hpq : p ≠ q)
    (hpq' : p ≠ revB l q) (u : K) :
    ∃ g : (classicalDatumB l hl).points K,
      toMatB g = 1 + u • (Matrix.single p q 1 - Matrix.single (revB l q) (revB l p) 1) := by
  have hl2 : 2 ≤ l := DynkinType.valid_B.mp hl
  obtain ⟨σ, gW, ⟨ε, hε, hg, hgi⟩, hσ_rev, hσ0, hσ1⟩ := exists_isSignedPerm_map_two
    (toMatBHom l hl K) (revB_revB l) hl2 (by omega) (revB_disj l)
    (exists_liftPairPermB l hl K) (exists_pairFlipB l hl K) p q
    (by simp only [revB_val]; omega) (by simp only [revB_val]; omega) hpq hpq'
  let i0 : Fin (DynkinType.B l).rank := ⟨0, by change 0 < l; omega⟩
  have hi0 : i0.1 + 1 < l := by dsimp [i0]; omega
  let a0 : Fin (2 * l + 1) := ⟨0, by omega⟩
  let a1 : Fin (2 * l + 1) := ⟨1, by omega⟩
  let c : K := ε a0 * ε a1
  refine ⟨gW * simpleExpPosB l hl K i0 (c * u) * gW⁻¹, ?_⟩
  let X0 : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) K :=
    Matrix.single a0 a1 1 - Matrix.single (revB l a1) (revB l a0) 1
  have hconjX0 : toMatB gW * X0 * toMatB gW⁻¹ =
      Matrix.single p q (ε a0 * ε a1) -
        Matrix.single (revB l q) (revB l p) (ε (revB l a1) * ε (revB l a0)) := by
    change toMatBHom l hl K gW * (Matrix.single a0 a1 1 -
        Matrix.single (revB l a1) (revB l a0) 1) * toMatBHom l hl K gW⁻¹ = _
    rw [mul_sub, sub_mul, conj_single_of_isSignedPerm (f := toMatBHom l hl K) hg hgi,
      conj_single_of_isSignedPerm (f := toMatBHom l hl K) hg hgi,
      hσ_rev, hσ_rev, hσ0, hσ1, mul_one, mul_one]
  have hGG : toMatB gW * toMatB gW⁻¹ = 1 := by
    change toMatB (gW * gW⁻¹) = 1; rw [mul_inv_cancel]; rfl
  have hX0_mem : X0 ∈ soBSubalgebra l K := by
    have hmem := single_sub_rev_mem_soBSubalgebra l K a0 a1
    rw [deltaB_eq_of_ne (by dsimp [a1]; omega), deltaB_eq_of_ne (by dsimp [a0]; omega)] at hmem
    exact hmem
  have hY_so := conj_bilin_skew_zero hGG (points_preserve_omegaB l hl K gW)
    (skew_of_mem_soB hX0_mem)
  have hsign : ε (revB l a1) * ε (revB l a0) = ε a0 * ε a1 := by
    have hent := entry_rel_of_skew (revB_revB l) (omegaB_apply l K) hY_so p q
    have hdp : deltaB l K (revB l p) = 1 := deltaB_eq_of_ne (by simp only [revB_val]; omega)
    have hdq : deltaB l K (revB l q) = 1 := deltaB_eq_of_ne (by simp only [revB_val]; omega)
    have hqp' : q ≠ revB l p := fun h ↦ hpq' (by rw [h, revB_revB])
    rw [hconjX0] at hent
    simp only [Matrix.sub_apply, Matrix.single_apply, hdp, hdq, eq_self,
      eq_false hpq', eq_false hqp', eq_false hpq'.symm, eq_false hqp'.symm,
      and_self, ↓reduceIte, one_mul, sub_zero, zero_sub] at hent
    linear_combination -hent
  change toMatB gW * toMatB (simpleExpPosB l hl K i0 (c * u)) * toMatB gW⁻¹ = _
  rw [coe_simpleExpPosB_of_lt l hl K hi0]
  have hX0_eq : Matrix.single (⟨i0.1, by omega⟩ : Fin (2 * l + 1)) ⟨i0.1 + 1, by omega⟩ (1 : K) -
      Matrix.single ⟨2 * l - 1 - i0.1, by omega⟩ ⟨2 * l - i0.1, by omega⟩ 1 = X0 := rfl
  rw [hX0_eq]
  have hcu : c * u * (ε a0 * ε a1) = u := mul_sign_cancel (hε a0) (hε a1)
  have hres := conj_one_add_smul_sub_single hGG hconjX0 (by rw [one_mul]; exact hsign) hcu
  rw [one_smul] at hres; exact hres

/-- Over an algebraically closed field `K` of characteristic zero, short root exponential
`1 + u • (E_{l, p} - 2 E_{revB p, l}) - u^2 • E_{revB p, p}` in `(classicalDatumB l hl).points K`
for any `p ≠ l`. -/
theorem exists_shortRootExpB (l : ℕ) (hl : (DynkinType.B l).Valid)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (p : Fin (2 * l + 1)) (hpl : p.1 ≠ l) (u : K) :
    ∃ g : (classicalDatumB l hl).points K,
      toMatB g = 1 + u • (Matrix.single ⟨l, by omega⟩ p 1 -
          Matrix.single (revB l p) ⟨l, by omega⟩ 2) -
        (u ^ 2) • Matrix.single (revB l p) p 1 := by
  have hl2 : 2 ≤ l := DynkinType.valid_B.mp hl
  obtain ⟨σ, gW, ⟨ε, hε, hg, hgi⟩, hσ_rev, hσ_fix, hσ_last⟩ :=
    exists_isSignedPerm_map_single (toMatBHom l hl K) (revB_revB l) (by omega) (revB_disj l)
      (exists_liftPairPermB l hl K) (exists_pairFlipB l hl K)
      ⟨l - 1, by omega⟩ p (by simp only [revB_val]; omega)
  let m : Fin (2 * l + 1) := ⟨l, by omega⟩
  let a : Fin (2 * l + 1) := ⟨l - 1, by omega⟩
  let b : Fin (2 * l + 1) := ⟨l + 1, by omega⟩
  have hσ_mid : σ m = m := hσ_fix m (by dsimp [m]; omega) (by simp only [m, revB_val]; omega)
  have hσ_succ : σ b = revB l p := by
    have heq : b = revB l a := Fin.ext (by simp only [a, b, revB_val]; omega)
    rw [heq, hσ_rev, hσ_last]
  let ilast : Fin (DynkinType.B l).rank := ⟨l - 1, by change l - 1 < l; omega⟩
  have hilast : ¬(ilast.1 + 1 < l) := by dsimp [ilast]; omega
  let X0 : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) K :=
    Matrix.single m a 1 - Matrix.single b m 2
  have hX0_so : X0ᵀ * omegaB l K + omegaB l K * X0 = 0 := by
    have hmem : (classicalDatumB l hl).matrixRep K
        (1 ⊗ₜ[ℚ] ((DynkinType.B l).lieBasis hl).f ilast) ∈ soBSubalgebra l K := by
      rw [← lieImage_classicalDatumB l hl K]; exact ⟨_, rfl⟩
    rw [matrixRep_classicalDatumB_f_last l hl K hilast] at hmem; exact skew_of_mem_soB hmem
  have hconjX0 : toMatB gW * X0 * toMatB gW⁻¹ =
      Matrix.single m p (ε m * ε a) - Matrix.single (revB l p) m (ε b * ε m * 2) := by
    change toMatBHom l hl K gW * (Matrix.single m a 1 - Matrix.single b m 2) *
        toMatBHom l hl K gW⁻¹ = _
    rw [mul_sub, sub_mul, conj_single_of_isSignedPerm (f := toMatBHom l hl K) hg hgi,
      conj_single_of_isSignedPerm (f := toMatBHom l hl K) hg hgi,
      hσ_mid, hσ_last, hσ_succ, mul_one]
  have hGG : toMatB gW * toMatB gW⁻¹ = 1 := by
    change toMatB (gW * gW⁻¹) = 1; rw [mul_inv_cancel]; rfl
  have hY_so := conj_bilin_skew_zero hGG (points_preserve_omegaB l hl K gW) hX0_so
  have hsign_ab : ε b = ε a := by
    have hent := entry_rel_of_skew (revB_revB l) (omegaB_apply l K) hY_so m p
    have hmrev : revB l m = m := Fin.ext (by simp only [m, revB_val]; omega)
    have hpm : p ≠ m := Fin.ne_of_val_ne hpl
    have hrm : revB l p ≠ m := Fin.ne_of_val_ne (by simp only [m, revB_val]; omega)
    have hdm : deltaB l K m = 2 := deltaB_eq_two rfl
    have hdp : deltaB l K (revB l p) = 1 := deltaB_eq_of_ne (by simp only [revB_val]; omega)
    rw [hconjX0] at hent
    simp only [Matrix.sub_apply, Matrix.single_apply, hmrev, hdm, hdp, eq_self,
      eq_false hpm.symm, eq_false hrm, eq_false hrm.symm, false_and, and_self,
      ↓reduceIte, sub_zero, zero_sub] at hent
    have h1 : ε m * (ε b - ε a) = 0 := by
      have h3 : (2 : K) * (ε m * (ε b - ε a)) = 0 := by linear_combination -hent
      exact (mul_eq_zero.mp h3).resolve_left two_ne_zero
    have hm_ne : ε m ≠ 0 := fun h0 ↦ by
      have := hε m; rw [h0, mul_zero] at this; exact zero_ne_one this
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hm_ne)
  let c : K := ε m * ε a
  have hc2 : c * c = 1 := prod_sign_sq_one (hε m) (hε a)
  refine ⟨gW * simpleExpNegB l hl K ilast (c * u) * gW⁻¹, ?_⟩
  change toMatB gW * toMatB (simpleExpNegB l hl K ilast (c * u)) * toMatB gW⁻¹ = _
  rw [coe_simpleExpNegB_last l hl K hilast, mul_sub, sub_mul, mul_add, add_mul, Matrix.mul_one,
    hGG, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
  change 1 + (c * u) • (toMatB gW * X0 * toMatB gW⁻¹) -
      ((c * u) ^ 2) • (toMatBHom l hl K gW * Matrix.single b a 1 * toMatBHom l hl K gW⁻¹) = _
  rw [hconjX0, conj_single_of_isSignedPerm (f := toMatBHom l hl K) hg hgi,
    hσ_succ, hσ_last, hsign_ab, mul_one, hε a]
  have hcu : c * u * (ε m * ε a) = u := mul_sign_cancel (hε m) (hε a)
  have hcu2m : c * u * (ε a * ε m * 2) = u * 2 := by linear_combination 2 * hcu
  have hcu2 : (c * u) ^ 2 = u ^ 2 := by linear_combination u ^ 2 * hc2
  rw [smul_sub, smul_sub, Matrix.smul_single, Matrix.smul_single, Matrix.smul_single,
    Matrix.smul_single, Matrix.smul_single, Matrix.smul_single]
  simp only [smul_eq_mul, mul_one, hcu, hcu2m, hcu2]; rfl

end TypeBPoints

/-! ### Part 2: Type `C_l` Weyl elements and root exponentials -/

section TypeCPoints

/-- Matrix homomorphism `toMatC` on `(classicalDatumC l hl).points K`. -/
def toMatCHom (l : ℕ) (hl : (DynkinType.C l).Valid) (K : Type u) [Field K] :
    (classicalDatumC l hl).points K →* Matrix (Fin (2 * l)) (Fin (2 * l)) K where
  toFun := toMatC
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Evaluating `toMatCHom l hl K` at `g` returns `toMatC g`. -/
theorem toMatCHom_apply (l : ℕ) (hl : (DynkinType.C l).Valid) (K : Type u) [Field K]
    (g : (classicalDatumC l hl).points K) : toMatCHom l hl K g = toMatC g := by rfl

/-- Simple positive root subgroup element `x_{α_i}(u)` in `(classicalDatumC l hl).points K`. -/
noncomputable def simpleExpPosC (l : ℕ) (hl : (DynkinType.C l).Valid)
    (K : Type u) [Field K] (i : Fin (DynkinType.C l).rank) (u : K) :
    (classicalDatumC l hl).points K :=
  (classicalDatumC l hl).rootSubgroupPoints ((DynkinType.C l).simpleIndex hl i) K
    (Multiplicative.ofAdd u)

/-- Simple negative root subgroup element `x_{-α_i}(u)` in `(classicalDatumC l hl).points K`. -/
noncomputable def simpleExpNegC (l : ℕ) (hl : (DynkinType.C l).Valid)
    (K : Type u) [Field K] (i : Fin (DynkinType.C l).rank) (u : K) :
    (classicalDatumC l hl).points K :=
  (classicalDatumC l hl).rootSubgroupPoints
    (((DynkinType.C l).simplyConnectedRootDatum hl).reflectionPerm
      ((DynkinType.C l).simpleIndex hl i) ((DynkinType.C l).simpleIndex hl i)) K
    (Multiplicative.ofAdd u)

/-- In characteristic zero, matrix formula for `simpleExpPosC` when `i + 1 < l`. -/
theorem coe_simpleExpPosC_of_lt (l : ℕ) (hl : (DynkinType.C l).Valid)
    (K : Type u) [Field K] [CharZero K] {i : Fin (DynkinType.C l).rank} (hi : i.1 + 1 < l)
    (u : K) :
    toMatC (simpleExpPosC l hl K i u) =
      1 + u • (Matrix.single (⟨i.1, by omega⟩ : Fin (2 * l)) ⟨i.1 + 1, by omega⟩ (1 : K) -
        Matrix.single ⟨2 * l - 2 - i.1, by omega⟩ ⟨2 * l - 1 - i.1, by omega⟩ 1) := by
  have hsq : ((classicalDatumC l hl).matrixRep K
      (1 ⊗ₜ[ℚ] (DynkinType.C l).chevalleySystem hl
        ((DynkinType.C l).simpleIndex hl i))) ^ 2 = 0 := by
    rw [DynkinType.chevalleySystem_simpleIndex, matrixRep_classicalDatumC_e_of_lt l hl K hi]
    exact doubleSingle_sq_zero_of_vals (by dsimp; omega) (by dsimp; omega)
      (by dsimp; omega) (by dsimp; omega)
  have h := (classicalDatumC l hl).coe_rootSubgroupPoints_eq_one_add_of_sq_zero K
    ((DynkinType.C l).simpleIndex hl i) u hsq
  rw [DynkinType.chevalleySystem_simpleIndex, matrixRep_classicalDatumC_e_of_lt l hl K hi] at h
  exact h

/-- In characteristic zero, matrix formula for `simpleExpNegC` when `i + 1 < l`. -/
theorem coe_simpleExpNegC_of_lt (l : ℕ) (hl : (DynkinType.C l).Valid)
    (K : Type u) [Field K] [CharZero K] {i : Fin (DynkinType.C l).rank} (hi : i.1 + 1 < l)
    (u : K) :
    toMatC (simpleExpNegC l hl K i u) =
      1 + u • (Matrix.single (⟨i.1 + 1, by omega⟩ : Fin (2 * l)) ⟨i.1, by omega⟩ (1 : K) -
        Matrix.single ⟨2 * l - 1 - i.1, by omega⟩ ⟨2 * l - 2 - i.1, by omega⟩ 1) := by
  have hsq : ((classicalDatumC l hl).matrixRep K
      (1 ⊗ₜ[ℚ] (DynkinType.C l).chevalleySystem hl
        (((DynkinType.C l).simplyConnectedRootDatum hl).reflectionPerm
          ((DynkinType.C l).simpleIndex hl i) ((DynkinType.C l).simpleIndex hl i)))) ^ 2 = 0 := by
    rw [DynkinType.chevalleySystem_reflectionPerm_simpleIndex,
      matrixRep_classicalDatumC_f_of_lt l hl K hi]
    exact doubleSingle_sq_zero_of_vals (by dsimp; omega) (by dsimp; omega)
      (by dsimp; omega) (by dsimp; omega)
  have h := (classicalDatumC l hl).coe_rootSubgroupPoints_eq_one_add_of_sq_zero K
    (((DynkinType.C l).simplyConnectedRootDatum hl).reflectionPerm
      ((DynkinType.C l).simpleIndex hl i) ((DynkinType.C l).simpleIndex hl i)) u hsq
  rw [DynkinType.chevalleySystem_reflectionPerm_simpleIndex,
    matrixRep_classicalDatumC_f_of_lt l hl K hi] at h; exact h

/-- In characteristic zero, matrix formula for `simpleExpPosC` at the last node (`i = l - 1`). -/
theorem coe_simpleExpPosC_last (l : ℕ) (hl : (DynkinType.C l).Valid)
    (K : Type u) [Field K] [CharZero K] {i : Fin (DynkinType.C l).rank} (hi : ¬(i.1 + 1 < l))
    (u : K) :
    toMatC (simpleExpPosC l hl K i u) =
      1 + u • Matrix.single
        (⟨l - 1, by have := DynkinType.valid_C.mp hl; omega⟩ : Fin (2 * l))
        ⟨l, by have := DynkinType.valid_C.mp hl; omega⟩ (1 : K) := by
  have hl3 : 3 ≤ l := DynkinType.valid_C.mp hl
  have hsq0 : (Matrix.single (⟨l - 1, by omega⟩ : Fin (2 * l))
      (⟨l, by omega⟩ : Fin (2 * l)) (1 : K)) ^ 2 = 0 := by
    rw [sq, matrix_single_mul_single]
    have hne : (⟨l, by omega⟩ : Fin (2 * l)) ≠ ⟨l - 1, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp; omega)
    simp only [eq_false hne, ↓reduceIte]
  have hsq : ((classicalDatumC l hl).matrixRep K
      (1 ⊗ₜ[ℚ] (DynkinType.C l).chevalleySystem hl
        ((DynkinType.C l).simpleIndex hl i))) ^ 2 = 0 := by
    rw [DynkinType.chevalleySystem_simpleIndex, matrixRep_classicalDatumC_e_last l hl K hi]
    exact hsq0
  have h := (classicalDatumC l hl).coe_rootSubgroupPoints_eq_one_add_of_sq_zero K
    ((DynkinType.C l).simpleIndex hl i) u hsq
  rw [DynkinType.chevalleySystem_simpleIndex, matrixRep_classicalDatumC_e_last l hl K hi] at h
  exact h

/-- In characteristic zero, matrix formula for `simpleExpNegC` at the last node (`i = l - 1`). -/
theorem coe_simpleExpNegC_last (l : ℕ) (hl : (DynkinType.C l).Valid)
    (K : Type u) [Field K] [CharZero K] {i : Fin (DynkinType.C l).rank} (hi : ¬(i.1 + 1 < l))
    (u : K) :
    toMatC (simpleExpNegC l hl K i u) =
      1 + u • Matrix.single (⟨l, by have := DynkinType.valid_C.mp hl; omega⟩ : Fin (2 * l))
        ⟨l - 1, by have := DynkinType.valid_C.mp hl; omega⟩ (1 : K) := by
  have hl3 : 3 ≤ l := DynkinType.valid_C.mp hl
  have hsq0 : (Matrix.single (⟨l, by omega⟩ : Fin (2 * l))
      (⟨l - 1, by omega⟩ : Fin (2 * l)) (1 : K)) ^ 2 = 0 := by
    rw [sq, matrix_single_mul_single]
    have hne : (⟨l - 1, by omega⟩ : Fin (2 * l)) ≠ ⟨l, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp; omega)
    simp only [eq_false hne, ↓reduceIte]
  have hsq : ((classicalDatumC l hl).matrixRep K
      (1 ⊗ₜ[ℚ] (DynkinType.C l).chevalleySystem hl
        (((DynkinType.C l).simplyConnectedRootDatum hl).reflectionPerm
          ((DynkinType.C l).simpleIndex hl i) ((DynkinType.C l).simpleIndex hl i)))) ^ 2 = 0 := by
    rw [DynkinType.chevalleySystem_reflectionPerm_simpleIndex,
      matrixRep_classicalDatumC_f_last l hl K hi]; exact hsq0
  have h := (classicalDatumC l hl).coe_rootSubgroupPoints_eq_one_add_of_sq_zero K
    (((DynkinType.C l).simplyConnectedRootDatum hl).reflectionPerm
      ((DynkinType.C l).simpleIndex hl i) ((DynkinType.C l).simpleIndex hl i)) u hsq
  rw [DynkinType.chevalleySystem_reflectionPerm_simpleIndex,
    matrixRep_classicalDatumC_f_last l hl K hi] at h; exact h

/-- Simple Weyl reflection `s_i = x_i(1) x_{-i}(-1) x_i(1)` in `(classicalDatumC l hl).points K`. -/
noncomputable def weylSwapC (l : ℕ) (hl : (DynkinType.C l).Valid)
    (K : Type u) [Field K] (i : Fin (DynkinType.C l).rank) :
    (classicalDatumC l hl).points K :=
  simpleExpPosC l hl K i 1 * simpleExpNegC l hl K i (-1) * simpleExpPosC l hl K i 1

private theorem revC_disj (l : ℕ) (x : Fin (2 * l)) (hx : x.1 < l) : ¬((revC l x).1 < l) := by
  simp only [revC_val]; omega

/-- Pair-permutation lift into `Equiv.Perm (Fin (2 * l))` for type `C_l`. -/
def liftPairPermC (l : ℕ) (π : Equiv.Perm (Fin l)) : Equiv.Perm (Fin (2 * l)) :=
  liftPairPerm (revC l) (revC_revC l) (by omega) (revC_disj l) π

/-- In characteristic zero, for `i + 1 < l`, `weylSwapC` lifts the swap `(i, i + 1)`. -/
theorem isSignedPerm_weylSwapC_of_lt (l : ℕ) (hl : (DynkinType.C l).Valid)
    (K : Type u) [Field K] [CharZero K] {i : Fin (DynkinType.C l).rank} (hi : i.1 + 1 < l) :
    IsSignedPerm (toMatCHom l hl K)
      (liftPairPermC l (Equiv.swap ⟨i.1, i.2⟩ ⟨i.1 + 1, hi⟩))
      (weylSwapC l hl K i) := by
  let a : Fin (2 * l) := ⟨i.1, by omega⟩
  let b : Fin (2 * l) := ⟨i.1 + 1, by omega⟩
  let a' : Fin (2 * l) := revC l a
  let b' : Fin (2 * l) := revC l b
  have ha' : a' = ⟨2 * l - 1 - i.1, by omega⟩ := Fin.ext rfl
  have hb' : b' = ⟨2 * l - 2 - i.1, by omega⟩ := Fin.ext (by simp only [b', b, revC_val]; omega)
  refine isSignedPerm_of_eq (toMatCHom l hl K) _ _ (fun s ↦ if s = a ∨ s = a' then -1 else 1)
    (fun s ↦ by split_ifs <;> ring) fun r s ↦ ?_
  rw [liftPairPermC, liftPairPerm_swap]
  change (toMatC (simpleExpPosC l hl K i 1) * toMatC (simpleExpNegC l hl K i (-1)) *
    toMatC (simpleExpPosC l hl K i 1)) r s = _
  rw [coe_simpleExpPosC_of_lt l hl K hi, coe_simpleExpNegC_of_lt l hl K hi, ← ha', ← hb']
  have ha_val : a.1 = i.1 := rfl
  have hb_val : b.1 = i.1 + 1 := rfl
  have ha'_val : a'.1 = 2 * l - 1 - i.1 := congrArg Fin.val ha'
  have hb'_val : b'.1 = 2 * l - 2 - i.1 := congrArg Fin.val hb'
  exact doubleSwapMatrix_eq_of_vals (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) r s

/-- In characteristic zero, `weylSwapC` at `l - 1` lifts the pair swap `(l - 1, revC (l - 1))`. -/
theorem isSignedPerm_weylSwapC_last (l : ℕ) (hl : (DynkinType.C l).Valid)
    (K : Type u) [Field K] [CharZero K] :
    IsSignedPerm (toMatCHom l hl K)
      (Equiv.swap ⟨l - 1, by have := DynkinType.valid_C.mp hl; omega⟩
        (revC l ⟨l - 1, by have := DynkinType.valid_C.mp hl; omega⟩))
      (weylSwapC l hl K
        ⟨l - 1, by have := DynkinType.valid_C.mp hl; change l - 1 < l; omega⟩) := by
  have hl3 : 3 ≤ l := DynkinType.valid_C.mp hl
  let i : Fin (DynkinType.C l).rank := ⟨l - 1, by change l - 1 < l; omega⟩
  have hi : ¬(i.1 + 1 < l) := by dsimp [i]; omega
  let a : Fin (2 * l) := ⟨l - 1, by omega⟩
  let b : Fin (2 * l) := ⟨l, by omega⟩
  have hrev_a : revC l a = b := Fin.ext (by simp only [a, b, revC_val]; omega)
  have hab : a ≠ b := Fin.ne_of_val_ne (by dsimp [a, b]; omega)
  rw [hrev_a]
  refine isSignedPerm_of_eq (toMatCHom l hl K) (Equiv.swap a b) _
    (fun s ↦ if s = a then -1 else 1) (fun s ↦ by split_ifs <;> ring) fun r s ↦ ?_
  have hmat : toMatC (weylSwapC l hl K i) =
      1 - Matrix.single a a 1 - Matrix.single b b 1 +
        Matrix.single a b 1 - Matrix.single b a 1 := by
    change toMatC (simpleExpPosC l hl K i 1) * toMatC (simpleExpNegC l hl K i (-1)) *
      toMatC (simpleExpPosC l hl K i 1) = _
    rw [coe_simpleExpPosC_last l hl K hi, coe_simpleExpNegC_last l hl K hi]
    change (1 + (1 : K) • Matrix.single a b 1) * (1 + (-1 : K) • Matrix.single b a 1) *
      (1 + (1 : K) • Matrix.single a b 1) = _
    simp only [one_smul, neg_smul, add_mul, mul_add, Matrix.one_mul, Matrix.neg_mul,
      Matrix.mul_neg, matrix_single_mul_single, eq_self, eq_false hab.symm, ↓reduceIte, mul_one]
    abel
  change toMatC (weylSwapC l hl K i) r s = _; rw [hmat]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases hsa : s = a
  · simp only [hsa, Equiv.swap_apply_left, eq_self, eq_false hab.symm, and_true, and_false,
      ↓reduceIte, eq_comm (a := a) (b := r), eq_comm (a := b) (b := r)]; split_ifs <;> ring
  · by_cases hsb : s = b
    · simp only [hsb, Equiv.swap_apply_right, eq_self, eq_false hab, eq_false hab.symm, and_true,
        and_false, ↓reduceIte, eq_comm (a := a) (b := r), eq_comm (a := b) (b := r)]
      split_ifs <;> ring
    · simp only [Equiv.swap_apply_of_ne_of_ne hsa hsb, eq_false hsa, eq_false (Ne.symm hsa),
        eq_false (Ne.symm hsb), and_false, ↓reduceIte]; split_ifs <;> ring

/-- In characteristic zero, every `π : Equiv.Perm (Fin l)` lifts to a signed permutation in the
type `C_l` group. -/
theorem exists_liftPairPermC (l : ℕ) (hl : (DynkinType.C l).Valid)
    (K : Type u) [Field K] [CharZero K] (π : Equiv.Perm (Fin l)) :
    ∃ g : (classicalDatumC l hl).points K,
      IsSignedPerm (toMatCHom l hl K) (liftPairPermC l π) g :=
  exists_isSignedPerm_liftPairPerm (toMatCHom l hl K)
    (fun i hi ↦ ⟨weylSwapC l hl K ⟨i.1, i.2⟩, isSignedPerm_weylSwapC_of_lt l hl K hi⟩) π

/-- In characteristic zero, every pair swap `(a, revC l a)` lifts to a signed permutation in the
type `C_l` group. -/
theorem exists_pairFlipC (l : ℕ) (hl : (DynkinType.C l).Valid)
    (K : Type u) [Field K] [CharZero K] (a : Fin l) :
    ∃ g : (classicalDatumC l hl).points K,
      IsSignedPerm (toMatCHom l hl K)
        (Equiv.swap ⟨a.1, by omega⟩ (revC l ⟨a.1, by omega⟩)) g :=
  exists_isSignedPerm_pairFlip_of_base (toMatCHom l hl K)
    (exists_liftPairPermC l hl K) ⟨l - 1, by have := DynkinType.valid_C.mp hl; omega⟩
    ⟨_, isSignedPerm_weylSwapC_last l hl K⟩ a

/-- In characteristic zero, longest Weyl element `w_0` of type `C_l` lifts `revC l`. -/
theorem exists_w0C (l : ℕ) (hl : (DynkinType.C l).Valid) (K : Type u) [Field K] [CharZero K] :
    ∃ g : (classicalDatumC l hl).points K,
      IsSignedPerm (toMatCHom l hl K) (involPerm (revC l) (revC_revC l)) g :=
  exists_isSignedPerm_allFlips (toMatCHom l hl K) (revC_revC l) (by omega) (revC_disj l)
    (fun x ↦ by
      by_cases h1 : x.1 < l
      · exact Or.inl h1
      · exact Or.inr (Or.inl (by simp only [revC_val]; omega)))
    (exists_pairFlipC l hl K)

private theorem skew_of_mem_spC {l : ℕ} {K : Type u} [Field K]
    {M : Matrix (Fin (2 * l)) (Fin (2 * l)) K} (hM : M ∈ spCSubalgebra l K) :
    Mᵀ * omegaC l K + omegaC l K * M = 0 :=
  skew_of_entry_rel (revC_revC l) (omegaC_apply l K) fun r s ↦ by
    have h := (mem_spCSubalgebra_iff l K M).mp hM r s
    rw [sgnC_revC, sgnC_revC]; linear_combination -h

/-- Over an algebraically closed field `K` of characteristic zero, short root exponential
`1 + u • (E_{p, q} - (sgnC p * sgnC q) • E_{revC q, revC p})` in `(classicalDatumC l hl).points K`
for `p ≠ q`, `p ≠ revC l q`. -/
theorem exists_shortRootExpC (l : ℕ) (hl : (DynkinType.C l).Valid)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (p q : Fin (2 * l)) (hpq : p ≠ q) (hpq' : p ≠ revC l q) (u : K) :
    ∃ g : (classicalDatumC l hl).points K,
      toMatC g = 1 + u • (Matrix.single p q 1 -
        (sgnC l K p * sgnC l K q) • Matrix.single (revC l q) (revC l p) 1) := by
  have hl3 : 3 ≤ l := DynkinType.valid_C.mp hl
  obtain ⟨σ, gW, ⟨ε, hε, hg, hgi⟩, hσ_rev, hσ0, hσ1⟩ := exists_isSignedPerm_map_two
    (toMatCHom l hl K) (revC_revC l) (by omega) (by omega) (revC_disj l)
    (exists_liftPairPermC l hl K) (exists_pairFlipC l hl K) p q
    (by simp only [revC_val]; omega) (by simp only [revC_val]; omega) hpq hpq'
  let i0 : Fin (DynkinType.C l).rank := ⟨0, by change 0 < l; omega⟩
  have hi0 : i0.1 + 1 < l := by dsimp [i0]; omega
  let a0 : Fin (2 * l) := ⟨0, by omega⟩
  let a1 : Fin (2 * l) := ⟨1, by omega⟩
  let c : K := ε a0 * ε a1
  refine ⟨gW * simpleExpPosC l hl K i0 (c * u) * gW⁻¹, ?_⟩
  let X0 : Matrix (Fin (2 * l)) (Fin (2 * l)) K :=
    Matrix.single a0 a1 1 - Matrix.single (revC l a1) (revC l a0) 1
  have hconjX0 : toMatC gW * X0 * toMatC gW⁻¹ =
      Matrix.single p q (ε a0 * ε a1) -
        Matrix.single (revC l q) (revC l p) (ε (revC l a1) * ε (revC l a0)) := by
    change toMatCHom l hl K gW * (Matrix.single a0 a1 1 -
        Matrix.single (revC l a1) (revC l a0) 1) * toMatCHom l hl K gW⁻¹ = _
    rw [mul_sub, sub_mul, conj_single_of_isSignedPerm (f := toMatCHom l hl K) hg hgi,
      conj_single_of_isSignedPerm (f := toMatCHom l hl K) hg hgi,
      hσ_rev, hσ_rev, hσ0, hσ1, mul_one, mul_one]
  have hGG : toMatC gW * toMatC gW⁻¹ = 1 := by
    change toMatC (gW * gW⁻¹) = 1; rw [mul_inv_cancel]; rfl
  have hX0_mem : X0 ∈ spCSubalgebra l K := by
    have hmem := single_sub_rev_mem_spCSubalgebra l K a0 a1
    change Matrix.single a0 a1 (if a1.1 < l then (1 : K) else -1) -
        Matrix.single (revC l a1) (revC l a0) (if a0.1 < l then (1 : K) else -1) ∈ _ at hmem
    simp only [eq_true (show a0.1 < l by omega), eq_true (show a1.1 < l by omega),
      ↓reduceIte] at hmem; exact hmem
  have hY_sp := conj_bilin_skew_zero hGG (points_preserve_omegaC l hl K gW)
    (skew_of_mem_spC hX0_mem)
  have hsign : ε (revC l a1) * ε (revC l a0) =
      sgnC l K p * sgnC l K q * (ε a0 * ε a1) := by
    have hent := entry_rel_of_skew (revC_revC l) (omegaC_apply l K) hY_sp p q
    have hqp' : q ≠ revC l p := fun h ↦ hpq' (by rw [h, revC_revC])
    rw [hconjX0] at hent
    simp only [Matrix.sub_apply, Matrix.single_apply, sgnC_revC, eq_self,
      eq_false hpq', eq_false hqp', eq_false hpq'.symm, eq_false hqp'.symm,
      and_self, ↓reduceIte, sub_zero, zero_sub] at hent
    have hsq_q := sgnC_mul_self l K q
    linear_combination sgnC l K q * hent - (ε (revC l a1) * ε (revC l a0)) * hsq_q
  change toMatC gW * toMatC (simpleExpPosC l hl K i0 (c * u)) * toMatC gW⁻¹ = _
  rw [coe_simpleExpPosC_of_lt l hl K hi0]
  have hX0_eq : Matrix.single (⟨i0.1, by omega⟩ : Fin (2 * l)) ⟨i0.1 + 1, by omega⟩ (1 : K) -
      Matrix.single ⟨2 * l - 2 - i0.1, by omega⟩ ⟨2 * l - 1 - i0.1, by omega⟩ 1 = X0 := rfl
  rw [hX0_eq]
  exact conj_one_add_smul_sub_single hGG hconjX0 hsign (mul_sign_cancel (hε a0) (hε a1))

/-- In characteristic zero, long root exponential `1 + u • E_{p, revC p}` in `C_l` points. -/
theorem exists_longRootExpC (l : ℕ) (hl : (DynkinType.C l).Valid)
    (K : Type u) [Field K] [CharZero K] (p : Fin (2 * l)) (u : K) :
    ∃ g : (classicalDatumC l hl).points K,
      toMatC g = 1 + u • Matrix.single p (revC l p) 1 := by
  have hl3 : 3 ≤ l := DynkinType.valid_C.mp hl
  obtain ⟨σ, gW, ⟨ε, hε, hg, hgi⟩, hσ_rev, _, hσ_last⟩ :=
    exists_isSignedPerm_map_single (toMatCHom l hl K) (revC_revC l) (by omega) (revC_disj l)
      (exists_liftPairPermC l hl K) (exists_pairFlipC l hl K)
      ⟨l - 1, by omega⟩ p (by simp only [revC_val]; omega)
  have hσ_l : σ ⟨l, by omega⟩ = revC l p := by
    have heq : (⟨l, by omega⟩ : Fin (2 * l)) = revC l ⟨l - 1, by omega⟩ :=
      Fin.ext (by simp only [revC_val]; omega)
    rw [heq, hσ_rev, hσ_last]
  let ilast : Fin (DynkinType.C l).rank := ⟨l - 1, by change l - 1 < l; omega⟩
  have hilast : ¬(ilast.1 + 1 < l) := by dsimp [ilast]; omega
  let c : K := ε ⟨l - 1, by omega⟩ * ε ⟨l, by omega⟩
  refine ⟨gW * simpleExpPosC l hl K ilast (c * u) * gW⁻¹, ?_⟩
  change toMatC gW * toMatC (simpleExpPosC l hl K ilast (c * u)) * toMatC gW⁻¹ = _
  rw [coe_simpleExpPosC_last l hl K hilast]
  have hGG : toMatC gW * toMatC gW⁻¹ = 1 := by
    change toMatC (gW * gW⁻¹) = 1; rw [mul_inv_cancel]; rfl
  rw [mul_add, add_mul, Matrix.mul_one, hGG, Matrix.mul_smul, Matrix.smul_mul,
    ← toMatCHom_apply l hl K gW, ← toMatCHom_apply l hl K gW⁻¹,
    conj_single_of_isSignedPerm (f := toMatCHom l hl K) hg hgi, hσ_last, hσ_l, mul_one,
    Matrix.smul_single, Matrix.smul_single]
  simp only [smul_eq_mul, mul_one]; dsimp only [c]; rw [mul_sign_cancel (hε _) (hε _)]

end TypeCPoints

/-! ### Part 3: Type `D_l` Weyl elements and root exponentials -/

section TypeDPoints

/-- Matrix homomorphism `toMatD` on `(classicalDatumD l hl).points K`. -/
def toMatDHom (l : ℕ) (hl : (DynkinType.D l).Valid) (K : Type u) [Field K] :
    (classicalDatumD l hl).points K →* Matrix (Fin (2 * l)) (Fin (2 * l)) K where
  toFun := toMatD
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Evaluating `toMatDHom l hl K` at `g` returns `toMatD g`. -/
theorem toMatDHom_apply (l : ℕ) (hl : (DynkinType.D l).Valid) (K : Type u) [Field K]
    (g : (classicalDatumD l hl).points K) : toMatDHom l hl K g = toMatD g := by rfl

/-- Simple positive root subgroup element `x_{α_i}(u)` in `(classicalDatumD l hl).points K`. -/
noncomputable def simpleExpPosD (l : ℕ) (hl : (DynkinType.D l).Valid)
    (K : Type u) [Field K] (i : Fin (DynkinType.D l).rank) (u : K) :
    (classicalDatumD l hl).points K :=
  (classicalDatumD l hl).rootSubgroupPoints ((DynkinType.D l).simpleIndex hl i) K
    (Multiplicative.ofAdd u)

/-- Simple negative root subgroup element `x_{-α_i}(u)` in `(classicalDatumD l hl).points K`. -/
noncomputable def simpleExpNegD (l : ℕ) (hl : (DynkinType.D l).Valid)
    (K : Type u) [Field K] (i : Fin (DynkinType.D l).rank) (u : K) :
    (classicalDatumD l hl).points K :=
  (classicalDatumD l hl).rootSubgroupPoints
    (((DynkinType.D l).simplyConnectedRootDatum hl).reflectionPerm
      ((DynkinType.D l).simpleIndex hl i) ((DynkinType.D l).simpleIndex hl i)) K
    (Multiplicative.ofAdd u)

/-- In characteristic zero, matrix formula for `simpleExpPosD` when `i + 1 < l`. -/
theorem coe_simpleExpPosD_of_lt (l : ℕ) (hl : (DynkinType.D l).Valid)
    (K : Type u) [Field K] [CharZero K] {i : Fin (DynkinType.D l).rank} (hi : i.1 + 1 < l)
    (u : K) :
    toMatD (simpleExpPosD l hl K i u) =
      1 + u • (Matrix.single (⟨i.1, by omega⟩ : Fin (2 * l)) ⟨i.1 + 1, by omega⟩ (1 : K) -
        Matrix.single ⟨2 * l - 2 - i.1, by omega⟩ ⟨2 * l - 1 - i.1, by omega⟩ 1) := by
  have hsq : ((classicalDatumD l hl).matrixRep K
      (1 ⊗ₜ[ℚ] (DynkinType.D l).chevalleySystem hl
        ((DynkinType.D l).simpleIndex hl i))) ^ 2 = 0 := by
    rw [DynkinType.chevalleySystem_simpleIndex, matrixRep_classicalDatumD_e_of_lt l hl K hi]
    exact doubleSingle_sq_zero_of_vals (by dsimp; omega) (by dsimp; omega)
      (by dsimp; omega) (by dsimp; omega)
  have h := (classicalDatumD l hl).coe_rootSubgroupPoints_eq_one_add_of_sq_zero K
    ((DynkinType.D l).simpleIndex hl i) u hsq
  rw [DynkinType.chevalleySystem_simpleIndex, matrixRep_classicalDatumD_e_of_lt l hl K hi] at h
  exact h

/-- In characteristic zero, matrix formula for `simpleExpNegD` when `i + 1 < l`. -/
theorem coe_simpleExpNegD_of_lt (l : ℕ) (hl : (DynkinType.D l).Valid)
    (K : Type u) [Field K] [CharZero K] {i : Fin (DynkinType.D l).rank} (hi : i.1 + 1 < l)
    (u : K) :
    toMatD (simpleExpNegD l hl K i u) =
      1 + u • (Matrix.single (⟨i.1 + 1, by omega⟩ : Fin (2 * l)) ⟨i.1, by omega⟩ (1 : K) -
        Matrix.single ⟨2 * l - 1 - i.1, by omega⟩ ⟨2 * l - 2 - i.1, by omega⟩ 1) := by
  have hsq : ((classicalDatumD l hl).matrixRep K
      (1 ⊗ₜ[ℚ] (DynkinType.D l).chevalleySystem hl
        (((DynkinType.D l).simplyConnectedRootDatum hl).reflectionPerm
          ((DynkinType.D l).simpleIndex hl i) ((DynkinType.D l).simpleIndex hl i)))) ^ 2 = 0 := by
    rw [DynkinType.chevalleySystem_reflectionPerm_simpleIndex,
      matrixRep_classicalDatumD_f_of_lt l hl K hi]
    exact doubleSingle_sq_zero_of_vals (by dsimp; omega) (by dsimp; omega)
      (by dsimp; omega) (by dsimp; omega)
  have h := (classicalDatumD l hl).coe_rootSubgroupPoints_eq_one_add_of_sq_zero K
    (((DynkinType.D l).simplyConnectedRootDatum hl).reflectionPerm
      ((DynkinType.D l).simpleIndex hl i) ((DynkinType.D l).simpleIndex hl i)) u hsq
  rw [DynkinType.chevalleySystem_reflectionPerm_simpleIndex,
    matrixRep_classicalDatumD_f_of_lt l hl K hi] at h; exact h

/-- In characteristic zero, matrix formula for `simpleExpPosD` at the last node (`i = l - 1`). -/
theorem coe_simpleExpPosD_last (l : ℕ) (hl : (DynkinType.D l).Valid)
    (K : Type u) [Field K] [CharZero K] {i : Fin (DynkinType.D l).rank} (hi : ¬(i.1 + 1 < l))
    (u : K) :
    toMatD (simpleExpPosD l hl K i u) =
      1 + u • (Matrix.single
            (⟨l - 2, by have := DynkinType.valid_D.mp hl; omega⟩ : Fin (2 * l))
            ⟨l, by have := DynkinType.valid_D.mp hl; omega⟩ (1 : K) -
          Matrix.single ⟨l - 1, by have := DynkinType.valid_D.mp hl; omega⟩
            ⟨l + 1, by have := DynkinType.valid_D.mp hl; omega⟩ 1) := by
  have hl4 : 4 ≤ l := DynkinType.valid_D.mp hl
  have hsq : ((classicalDatumD l hl).matrixRep K
      (1 ⊗ₜ[ℚ] (DynkinType.D l).chevalleySystem hl
        ((DynkinType.D l).simpleIndex hl i))) ^ 2 = 0 := by
    rw [DynkinType.chevalleySystem_simpleIndex, matrixRep_classicalDatumD_e_last l hl K hi]
    exact doubleSingle_sq_zero_of_vals (by dsimp; omega) (by dsimp; omega)
      (by dsimp; omega) (by dsimp; omega)
  have h := (classicalDatumD l hl).coe_rootSubgroupPoints_eq_one_add_of_sq_zero K
    ((DynkinType.D l).simpleIndex hl i) u hsq
  rw [DynkinType.chevalleySystem_simpleIndex, matrixRep_classicalDatumD_e_last l hl K hi] at h
  exact h

/-- In characteristic zero, matrix formula for `simpleExpNegD` at the last node (`i = l - 1`). -/
theorem coe_simpleExpNegD_last (l : ℕ) (hl : (DynkinType.D l).Valid)
    (K : Type u) [Field K] [CharZero K] {i : Fin (DynkinType.D l).rank} (hi : ¬(i.1 + 1 < l))
    (u : K) :
    toMatD (simpleExpNegD l hl K i u) =
      1 + u • (Matrix.single (⟨l, by have := DynkinType.valid_D.mp hl; omega⟩ : Fin (2 * l))
            ⟨l - 2, by have := DynkinType.valid_D.mp hl; omega⟩ (1 : K) -
          Matrix.single ⟨l + 1, by have := DynkinType.valid_D.mp hl; omega⟩
            ⟨l - 1, by have := DynkinType.valid_D.mp hl; omega⟩ 1) := by
  have hl4 : 4 ≤ l := DynkinType.valid_D.mp hl
  have hsq : ((classicalDatumD l hl).matrixRep K
      (1 ⊗ₜ[ℚ] (DynkinType.D l).chevalleySystem hl
        (((DynkinType.D l).simplyConnectedRootDatum hl).reflectionPerm
          ((DynkinType.D l).simpleIndex hl i) ((DynkinType.D l).simpleIndex hl i)))) ^ 2 = 0 := by
    rw [DynkinType.chevalleySystem_reflectionPerm_simpleIndex,
      matrixRep_classicalDatumD_f_last l hl K hi]
    exact doubleSingle_sq_zero_of_vals (by dsimp; omega) (by dsimp; omega)
      (by dsimp; omega) (by dsimp; omega)
  have h := (classicalDatumD l hl).coe_rootSubgroupPoints_eq_one_add_of_sq_zero K
    (((DynkinType.D l).simplyConnectedRootDatum hl).reflectionPerm
      ((DynkinType.D l).simpleIndex hl i) ((DynkinType.D l).simpleIndex hl i)) u hsq
  rw [DynkinType.chevalleySystem_reflectionPerm_simpleIndex,
    matrixRep_classicalDatumD_f_last l hl K hi] at h; exact h

/-- Simple Weyl reflection `s_i = x_i(1) x_{-i}(-1) x_i(1)` in `(classicalDatumD l hl).points K`. -/
noncomputable def weylSwapD (l : ℕ) (hl : (DynkinType.D l).Valid)
    (K : Type u) [Field K] (i : Fin (DynkinType.D l).rank) :
    (classicalDatumD l hl).points K :=
  simpleExpPosD l hl K i 1 * simpleExpNegD l hl K i (-1) * simpleExpPosD l hl K i 1

private theorem revD_disj (l : ℕ) (x : Fin (2 * l)) (hx : x.1 < l) : ¬((revD l x).1 < l) := by
  simp only [revD_val]; omega

/-- Pair-permutation lift into `Equiv.Perm (Fin (2 * l))` for type `D_l`. -/
def liftPairPermD (l : ℕ) (π : Equiv.Perm (Fin l)) : Equiv.Perm (Fin (2 * l)) :=
  liftPairPerm (revD l) (revD_revD l) (by omega) (revD_disj l) π

/-- In characteristic zero, for `i + 1 < l`, `weylSwapD` lifts the swap `(i, i + 1)`. -/
theorem isSignedPerm_weylSwapD_of_lt (l : ℕ) (hl : (DynkinType.D l).Valid)
    (K : Type u) [Field K] [CharZero K] {i : Fin (DynkinType.D l).rank} (hi : i.1 + 1 < l) :
    IsSignedPerm (toMatDHom l hl K)
      (liftPairPermD l (Equiv.swap ⟨i.1, i.2⟩ ⟨i.1 + 1, hi⟩))
      (weylSwapD l hl K i) := by
  let a : Fin (2 * l) := ⟨i.1, by omega⟩
  let b : Fin (2 * l) := ⟨i.1 + 1, by omega⟩
  let a' : Fin (2 * l) := revD l a
  let b' : Fin (2 * l) := revD l b
  have ha' : a' = ⟨2 * l - 1 - i.1, by omega⟩ := Fin.ext rfl
  have hb' : b' = ⟨2 * l - 2 - i.1, by omega⟩ := Fin.ext (by simp only [b', b, revD_val]; omega)
  refine isSignedPerm_of_eq (toMatDHom l hl K) _ _ (fun s ↦ if s = a ∨ s = a' then -1 else 1)
    (fun s ↦ by split_ifs <;> ring) fun r s ↦ ?_
  rw [liftPairPermD, liftPairPerm_swap]
  change (toMatD (simpleExpPosD l hl K i 1) * toMatD (simpleExpNegD l hl K i (-1)) *
    toMatD (simpleExpPosD l hl K i 1)) r s = _
  rw [coe_simpleExpPosD_of_lt l hl K hi, coe_simpleExpNegD_of_lt l hl K hi, ← ha', ← hb']
  have ha_val : a.1 = i.1 := rfl
  have hb_val : b.1 = i.1 + 1 := rfl
  have ha'_val : a'.1 = 2 * l - 1 - i.1 := congrArg Fin.val ha'
  have hb'_val : b'.1 = 2 * l - 2 - i.1 := congrArg Fin.val hb'
  exact doubleSwapMatrix_eq_of_vals (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) r s

/-- In characteristic zero, `weylSwapD` at `l - 1` lifts `(l - 2, l) * (l + 1, l - 1)`. -/
theorem isSignedPerm_weylSwapD_last (l : ℕ) (hl : (DynkinType.D l).Valid)
    (K : Type u) [Field K] [CharZero K] :
    IsSignedPerm (toMatDHom l hl K)
      (Equiv.swap ⟨l - 2, by have := DynkinType.valid_D.mp hl; omega⟩
          ⟨l, by have := DynkinType.valid_D.mp hl; omega⟩ *
        Equiv.swap ⟨l + 1, by have := DynkinType.valid_D.mp hl; omega⟩
          ⟨l - 1, by have := DynkinType.valid_D.mp hl; omega⟩)
      (weylSwapD l hl K
        ⟨l - 1, by have := DynkinType.valid_D.mp hl; change l - 1 < l; omega⟩) := by
  have hl4 : 4 ≤ l := DynkinType.valid_D.mp hl
  let i : Fin (DynkinType.D l).rank := ⟨l - 1, by change l - 1 < l; omega⟩
  have hi : ¬(i.1 + 1 < l) := by dsimp [i]; omega
  let a : Fin (2 * l) := ⟨l - 2, by omega⟩
  let b : Fin (2 * l) := ⟨l, by omega⟩
  let a' : Fin (2 * l) := ⟨l + 1, by omega⟩
  let b' : Fin (2 * l) := ⟨l - 1, by omega⟩
  refine isSignedPerm_of_eq (toMatDHom l hl K) _ _ (fun s ↦ if s = a ∨ s = a' then -1 else 1)
    (fun s ↦ by split_ifs <;> ring) fun r s ↦ ?_
  change (toMatD (simpleExpPosD l hl K i 1) * toMatD (simpleExpNegD l hl K i (-1)) *
    toMatD (simpleExpPosD l hl K i 1)) r s = _
  rw [coe_simpleExpPosD_last l hl K hi, coe_simpleExpNegD_last l hl K hi]
  exact doubleSwapMatrix_eq_of_vals (by dsimp [a, b]; omega) (by dsimp [a, a']; omega)
    (by dsimp [a, b']; omega) (by dsimp [b, a']; omega) (by dsimp [b, b']; omega)
    (by dsimp [a', b']; omega) r s

/-- In characteristic zero, every `π : Equiv.Perm (Fin l)` lifts to a signed permutation in the
type `D_l` group. -/
theorem exists_liftPairPermD (l : ℕ) (hl : (DynkinType.D l).Valid)
    (K : Type u) [Field K] [CharZero K] (π : Equiv.Perm (Fin l)) :
    ∃ g : (classicalDatumD l hl).points K,
      IsSignedPerm (toMatDHom l hl K) (liftPairPermD l π) g :=
  exists_isSignedPerm_liftPairPerm (toMatDHom l hl K)
    (fun i hi ↦ ⟨weylSwapD l hl K ⟨i.1, i.2⟩, isSignedPerm_weylSwapD_of_lt l hl K hi⟩) π

/-- In characteristic zero, double pair-flip `(a, revD a)(b, revD b)` for distinct `a, b : Fin l`
in type `D_l`. -/
theorem exists_doubleFlipD (l : ℕ) (hl : (DynkinType.D l).Valid)
    (K : Type u) [Field K] [CharZero K] {a b : Fin l} (hab : a ≠ b) :
    ∃ g : (classicalDatumD l hl).points K,
      IsSignedPerm (toMatDHom l hl K)
        (Equiv.swap ⟨a.1, by omega⟩ (revD l ⟨a.1, by omega⟩) *
          Equiv.swap ⟨b.1, by omega⟩ (revD l ⟨b.1, by omega⟩)) g := by
  have hl4 : 4 ≤ l := DynkinType.valid_D.mp hl
  let i1 : Fin (DynkinType.D l).rank := ⟨l - 2, by change l - 2 < l; omega⟩
  have hi1 : i1.1 + 1 < l := by dsimp [i1]; omega
  have hbase : IsSignedPerm (toMatDHom l hl K)
      (Equiv.swap ⟨l - 2, by omega⟩ (revD l ⟨l - 2, by omega⟩) *
        Equiv.swap ⟨l - 1, by omega⟩ (revD l ⟨l - 1, by omega⟩))
      (weylSwapD l hl K ⟨l - 1, by change l - 1 < l; omega⟩ * weylSwapD l hl K i1) := by
    have hprod := isSignedPerm_mul (isSignedPerm_weylSwapD_last l hl K)
      (isSignedPerm_weylSwapD_of_lt l hl K hi1)
    convert hprod using 1
    rw [liftPairPermD, liftPairPerm_swap]; apply Equiv.ext; intro x
    simp only [Equiv.Perm.mul_apply]
    let p0 : Fin (2 * l) := ⟨l - 2, by omega⟩
    let p1 : Fin (2 * l) := ⟨l - 1, by omega⟩
    let p2 : Fin (2 * l) := ⟨l, by omega⟩
    let p3 : Fin (2 * l) := ⟨l + 1, by omega⟩
    have hr0 : revD l p0 = p3 := Fin.ext (by simp only [p0, p3, revD_val]; omega)
    have hr1 : revD l p1 = p2 := Fin.ext (by simp only [p1, p2, revD_val]; omega)
    have h01 : p0 ≠ p1 := Fin.ne_of_val_ne (by dsimp [p0, p1]; omega)
    have h02 : p0 ≠ p2 := Fin.ne_of_val_ne (by dsimp [p0, p2]; omega)
    have h03 : p0 ≠ p3 := Fin.ne_of_val_ne (by dsimp [p0, p3]; omega)
    have h12 : p1 ≠ p2 := Fin.ne_of_val_ne (by dsimp [p1, p2]; omega)
    have h13 : p1 ≠ p3 := Fin.ne_of_val_ne (by dsimp [p1, p3]; omega)
    have h23 : p2 ≠ p3 := Fin.ne_of_val_ne (by dsimp [p2, p3]; omega)
    have h1_eq : (⟨i1.1, by omega⟩ : Fin (2 * l)) = p0 := rfl
    have h2_eq : (⟨i1.1 + 1, by omega⟩ : Fin (2 * l)) = p1 := Fin.ext (by dsimp [i1, p1]; omega)
    change Equiv.swap p0 (revD l p0) (Equiv.swap p1 (revD l p1) x) =
      Equiv.swap p0 p2 (Equiv.swap p3 p1
        (Equiv.swap ⟨i1.1, by omega⟩ ⟨i1.1 + 1, by omega⟩
          (Equiv.swap (revD l ⟨i1.1, by omega⟩) (revD l ⟨i1.1 + 1, by omega⟩) x)))
    rw [h1_eq, h2_eq, hr0, hr1]
    by_cases hx0 : x = p0
    · rw [hx0]; simp only [Equiv.swap_apply_of_ne_of_ne h03 h02, Equiv.swap_apply_left,
        Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h01 h02,
        Equiv.swap_apply_of_ne_of_ne h03.symm h23.symm]
    · by_cases hx1 : x = p1
      · rw [hx1]; simp only [Equiv.swap_apply_of_ne_of_ne h13 h12, Equiv.swap_apply_left,
          Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h02.symm h23,
          Equiv.swap_apply_of_ne_of_ne h03 h01]
      · by_cases hx2 : x = p2
        · rw [hx2]; simp only [Equiv.swap_apply_right, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne h01.symm h13,
            Equiv.swap_apply_of_ne_of_ne h03.symm h13.symm,
            Equiv.swap_apply_of_ne_of_ne h01.symm h12]
        · by_cases hx3 : x = p3
          · rw [hx3]; simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm,
              Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm,
              Equiv.swap_apply_of_ne_of_ne h23 h12.symm]
          · simp only [Equiv.swap_apply_of_ne_of_ne hx1 hx2,
              Equiv.swap_apply_of_ne_of_ne hx0 hx3, Equiv.swap_apply_of_ne_of_ne hx3 hx2,
              Equiv.swap_apply_of_ne_of_ne hx0 hx1, Equiv.swap_apply_of_ne_of_ne hx3 hx1,
              Equiv.swap_apply_of_ne_of_ne hx0 hx2]
  obtain ⟨π, hπ0, hπ1⟩ := exists_perm_fin_two
    (a₀ := (⟨l - 2, by omega⟩ : Fin l)) (b₀ := ⟨l - 1, by omega⟩) (a := a) (b := b)
    (Fin.ne_of_val_ne (by dsimp; omega)) hab
  obtain ⟨gπ, hgπ⟩ := exists_liftPairPermD l hl K π
  have hprod := isSignedPerm_mul (isSignedPerm_mul hgπ hbase) (isSignedPerm_inv hgπ)
  refine ⟨gπ * (weylSwapD l hl K ⟨l - 1, by change l - 1 < l; omega⟩ *
      weylSwapD l hl K i1) * gπ⁻¹, ?_⟩
  convert hprod using 1
  have hconj : liftPairPermD l π *
      (Equiv.swap ⟨l - 2, by omega⟩ (revD l ⟨l - 2, by omega⟩) *
        Equiv.swap ⟨l - 1, by omega⟩ (revD l ⟨l - 1, by omega⟩)) *
      (liftPairPermD l π)⁻¹ =
      (liftPairPermD l π * Equiv.swap ⟨l - 2, by omega⟩ (revD l ⟨l - 2, by omega⟩) *
        (liftPairPermD l π)⁻¹) *
      (liftPairPermD l π * Equiv.swap ⟨l - 1, by omega⟩ (revD l ⟨l - 1, by omega⟩) *
        (liftPairPermD l π)⁻¹) := by group
  rw [hconj, liftPairPermD, conj_pairFlip _ (liftPairPerm_rev _),
    conj_pairFlip _ (liftPairPerm_rev _)]
  have ha_eq :
      liftPairPerm (revD l) (revD_revD l) (by omega) (revD_disj l) π ⟨l - 2, by omega⟩ =
      ⟨a.1, by omega⟩ := by
    rw [liftPairPerm_of_lt _ (show (⟨l - 2, by omega⟩ : Fin (2 * l)).1 < l by dsimp; omega)]
    exact Fin.ext (congrArg (Fin.val : Fin l → ℕ) hπ0)
  have hb_eq :
      liftPairPerm (revD l) (revD_revD l) (by omega) (revD_disj l) π ⟨l - 1, by omega⟩ =
      ⟨b.1, by omega⟩ := by
    rw [liftPairPerm_of_lt _ (show (⟨l - 1, by omega⟩ : Fin (2 * l)).1 < l by dsimp; omega)]
    exact Fin.ext (congrArg (Fin.val : Fin l → ℕ) hπ1)
  rw [ha_eq, hb_eq]

private theorem exists_evenPrefixFlipD (l : ℕ) (hl : (DynkinType.D l).Valid)
    (K : Type u) [Field K] [CharZero K] (m : ℕ) (hm : 2 * m ≤ l) :
    ∃ g : (classicalDatumD l hl).points K,
      IsSignedPerm (toMatDHom l hl K)
        { toFun := fun x ↦ if x.1 < 2 * m ∨ (revD l x).1 < 2 * m then revD l x else x
          invFun := fun x ↦ if x.1 < 2 * m ∨ (revD l x).1 < 2 * m then revD l x else x
          left_inv := fun x ↦ by
            dsimp only
            by_cases h : x.1 < 2 * m ∨ (revD l x).1 < 2 * m
            · simp only [eq_true h, ↓reduceIte, revD_revD, eq_true h.symm]
            · simp only [eq_false h, ↓reduceIte]
          right_inv := fun x ↦ by
            dsimp only
            by_cases h : x.1 < 2 * m ∨ (revD l x).1 < 2 * m
            · simp only [eq_true h, ↓reduceIte, revD_revD, eq_true h.symm]
            · simp only [eq_false h, ↓reduceIte] } g := by
  induction m with
  | zero =>
    refine ⟨1, ?_⟩
    convert isSignedPerm_one (toMatDHom l hl K) using 1
    apply Equiv.ext; intro x; simp
  | succ m ih =>
    obtain ⟨g₁, h₁⟩ := ih (by omega)
    obtain ⟨g₂, h₂⟩ := exists_doubleFlipD l hl K
      (a := (⟨2 * m, by omega⟩ : Fin l)) (b := ⟨2 * m + 1, by omega⟩)
      (Fin.ne_of_val_ne (by dsimp; omega))
    refine ⟨g₂ * g₁, ?_⟩
    have hprod := isSignedPerm_mul h₂ h₁
    convert hprod using 1
    apply Equiv.ext; intro x
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    let p0 : Fin (2 * l) := ⟨2 * m, by omega⟩
    let p1 : Fin (2 * l) := ⟨2 * m + 1, by omega⟩
    change (if x.1 < 2 * (m + 1) ∨ (revD l x).1 < 2 * (m + 1) then revD l x else x) =
      Equiv.swap p0 (revD l p0) (Equiv.swap p1 (revD l p1)
        (if x.1 < 2 * m ∨ (revD l x).1 < 2 * m then revD l x else x))
    have h01 : p0 ≠ p1 := Fin.ne_of_val_ne (by dsimp [p0, p1]; omega)
    have h0r1 : p0 ≠ revD l p1 := Fin.ne_of_val_ne (by simp only [p0, p1, revD_val]; omega)
    have h1r0 : p1 ≠ revD l p0 := Fin.ne_of_val_ne (by simp only [p0, p1, revD_val]; omega)
    have hr0r1 : revD l p0 ≠ revD l p1 := fun h ↦ h01 (revD_injective l h)
    have hrv : (revD l x).1 = 2 * l - 1 - x.1 := revD_val l x
    by_cases hprev : x.1 < 2 * m ∨ (revD l x).1 < 2 * m
    · have hcur : x.1 < 2 * (m + 1) ∨ (revD l x).1 < 2 * (m + 1) := by omega
      have hne0 : revD l x ≠ p0 := Fin.ne_of_val_ne (by simp only [p0]; omega)
      have hne1 : revD l x ≠ p1 := Fin.ne_of_val_ne (by simp only [p1]; omega)
      have hner0 : revD l x ≠ revD l p0 := fun h ↦ by
        have := congrArg Fin.val (revD_injective l h); dsimp [p0] at this; omega
      have hner1 : revD l x ≠ revD l p1 := fun h ↦ by
        have := congrArg Fin.val (revD_injective l h); dsimp [p1] at this; omega
      simp only [eq_true hprev, eq_true hcur, ↓reduceIte,
        Equiv.swap_apply_of_ne_of_ne hne1 hner1, Equiv.swap_apply_of_ne_of_ne hne0 hner0]
    · simp only [eq_false hprev, ↓reduceIte]
      by_cases hx0 : x = p0
      · rw [hx0]
        have hcur : p0.1 < 2 * (m + 1) ∨ (revD l p0).1 < 2 * (m + 1) :=
          Or.inl (by dsimp [p0]; omega)
        simp only [eq_true hcur, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne h01 h0r1,
          Equiv.swap_apply_left]
      · by_cases hx1 : x = p1
        · rw [hx1]
          have hcur : p1.1 < 2 * (m + 1) ∨ (revD l p1).1 < 2 * (m + 1) :=
            Or.inl (by dsimp [p1]; omega)
          simp only [eq_true hcur, ↓reduceIte, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne h0r1.symm hr0r1.symm]
        · by_cases hxr0 : x = revD l p0
          · rw [hxr0, revD_revD]
            have hcur : (revD l p0).1 < 2 * (m + 1) ∨ p0.1 < 2 * (m + 1) :=
              Or.inr (by dsimp [p0]; omega)
            simp only [eq_true hcur, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne h1r0.symm hr0r1,
              Equiv.swap_apply_right]
          · by_cases hxr1 : x = revD l p1
            · rw [hxr1, revD_revD]
              have hcur : (revD l p1).1 < 2 * (m + 1) ∨ p1.1 < 2 * (m + 1) :=
                Or.inr (by dsimp [p1]; omega)
              simp only [eq_true hcur, ↓reduceIte, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne h01.symm h1r0]
            · have hcur : ¬(x.1 < 2 * (m + 1) ∨ (revD l x).1 < 2 * (m + 1)) := by
                have hv0 : x.1 ≠ 2 * m := fun h ↦ hx0 (Fin.ext h)
                have hv1 : x.1 ≠ 2 * m + 1 := fun h ↦ hx1 (Fin.ext h)
                have hvr0 : (revD l x).1 ≠ 2 * m := fun h ↦
                  hxr0 (by rw [← revD_revD l x]; exact congrArg (revD l) (Fin.ext h))
                have hvr1 : (revD l x).1 ≠ 2 * m + 1 := fun h ↦
                  hxr1 (by rw [← revD_revD l x]; exact congrArg (revD l) (Fin.ext h))
                omega
              simp only [eq_false hcur, ↓reduceIte,
                Equiv.swap_apply_of_ne_of_ne hx1 hxr1, Equiv.swap_apply_of_ne_of_ne hx0 hxr0]

/-- In characteristic zero, longest Weyl element of type `D_l` (even `l`) lifts `revD l`. -/
theorem exists_w0D_even (l : ℕ) (hl : (DynkinType.D l).Valid) (heven : Even l)
    (K : Type u) [Field K] [CharZero K] :
    ∃ g : (classicalDatumD l hl).points K,
      IsSignedPerm (toMatDHom l hl K) (involPerm (revD l) (revD_revD l)) g := by
  obtain ⟨m, rfl⟩ := heven
  obtain ⟨g, hg⟩ := exists_evenPrefixFlipD (m + m) hl K m (by omega)
  refine ⟨g, ?_⟩; convert hg using 1; apply Equiv.ext; intro x; rw [involPerm_apply]
  change revD (m + m) x = if x.1 < 2 * m ∨ (revD (m + m) x).1 < 2 * m then revD (m + m) x else x
  have h : x.1 < 2 * m ∨ (revD (m + m) x).1 < 2 * m := by simp only [revD_val]; omega
  simp only [eq_true h, ↓reduceIte]

/-- Permutation on `Fin (2 * l)` reversing all pairs except `{l - 1, l}` (longest Weyl element
permutation of `D_l` for odd `l`). -/
def w0PermDOdd (l : ℕ) : Equiv.Perm (Fin (2 * l)) where
  toFun x := if x.1 = l - 1 ∨ x.1 = l then x else revD l x
  invFun x := if x.1 = l - 1 ∨ x.1 = l then x else revD l x
  left_inv x := by
    dsimp only; by_cases h : x.1 = l - 1 ∨ x.1 = l
    · simp only [eq_true h, ↓reduceIte]
    · have h' : ¬((revD l x).1 = l - 1 ∨ (revD l x).1 = l) := by simp only [revD_val]; omega
      simp only [eq_false h, eq_false h', ↓reduceIte, revD_revD]
  right_inv x := by
    dsimp only; by_cases h : x.1 = l - 1 ∨ x.1 = l
    · simp only [eq_true h, ↓reduceIte]
    · have h' : ¬((revD l x).1 = l - 1 ∨ (revD l x).1 = l) := by simp only [revD_val]; omega
      simp only [eq_false h, eq_false h', ↓reduceIte, revD_revD]

/-- Pointwise formula for the odd-rank type `D_l` longest Weyl permutation `w0PermDOdd`. -/
@[simp] theorem w0PermDOdd_apply (l : ℕ) (x : Fin (2 * l)) :
    w0PermDOdd l x = if x.1 = l - 1 ∨ x.1 = l then x else revD l x := by rfl

/-- In characteristic zero, longest Weyl element of type `D_l` (odd `l`): fixes `{l - 1, l}` and
reverses all other indices. -/
theorem exists_w0D_odd (l : ℕ) (hl : (DynkinType.D l).Valid) (hodd : Odd l)
    (K : Type u) [Field K] [CharZero K] :
    ∃ g : (classicalDatumD l hl).points K, IsSignedPerm (toMatDHom l hl K) (w0PermDOdd l) g := by
  obtain ⟨m, rfl⟩ := hodd
  obtain ⟨g, hg⟩ := exists_evenPrefixFlipD (2 * m + 1) hl K m (by omega)
  refine ⟨g, ?_⟩; convert hg using 1; apply Equiv.ext; intro x; rw [w0PermDOdd_apply]
  change (if x.1 = 2 * m + 1 - 1 ∨ x.1 = 2 * m + 1 then x else revD (2 * m + 1) x) =
    if x.1 < 2 * m ∨ (revD (2 * m + 1) x).1 < 2 * m then revD (2 * m + 1) x else x
  by_cases h : x.1 = 2 * m + 1 - 1 ∨ x.1 = 2 * m + 1
  · have h' : ¬(x.1 < 2 * m ∨ (revD (2 * m + 1) x).1 < 2 * m) := by simp only [revD_val]; omega
    simp only [eq_true h, eq_false h', ↓reduceIte]
  · have h' : x.1 < 2 * m ∨ (revD (2 * m + 1) x).1 < 2 * m := by simp only [revD_val]; omega
    simp only [eq_false h, eq_true h', ↓reduceIte]

private theorem skew_of_mem_soD {l : ℕ} {K : Type u} [Field K]
    {M : Matrix (Fin (2 * l)) (Fin (2 * l)) K} (hM : M ∈ soDSubalgebra l K) :
    Mᵀ * omegaD l K + omegaD l K * M = 0 :=
  skew_of_entry_rel (revD_revD l) (w := fun _ ↦ (1 : K)) (omegaD_apply l K) fun r s ↦ by
    simpa only [one_mul] using (mem_soDSubalgebra_iff l K M).mp hM r s

/-- Over an algebraically closed field `K` of characteristic zero, root exponential
`1 + u • (E_{p, q} - E_{revD q, revD p})` in `(classicalDatumD l hl).points K` for `p ≠ q`,
`p ≠ revD l q`. -/
theorem exists_rootExpD (l : ℕ) (hl : (DynkinType.D l).Valid)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (p q : Fin (2 * l)) (hpq : p ≠ q) (hpq' : p ≠ revD l q) (u : K) :
    ∃ g : (classicalDatumD l hl).points K,
      toMatD g = 1 + u • (Matrix.single p q 1 - Matrix.single (revD l q) (revD l p) 1) := by
  have hl4 : 4 ≤ l := DynkinType.valid_D.mp hl
  let hp : Fin l :=
    if h : p.1 < l then ⟨p.1, h⟩ else ⟨(revD l p).1, by simp only [revD_val]; omega⟩
  let hq : Fin l :=
    if h : q.1 < l then ⟨q.1, h⟩ else ⟨(revD l q).1, by simp only [revD_val]; omega⟩
  have hhp : (⟨hp.1, by omega⟩ : Fin (2 * l)) = if p.1 < l then p else revD l p := by
    by_cases h : p.1 < l <;> apply Fin.ext <;> simp [hp, h]
  have hhq : (⟨hq.1, by omega⟩ : Fin (2 * l)) = if q.1 < l then q else revD l q := by
    by_cases h : q.1 < l <;> apply Fin.ext <;> simp [hq, h]
  have hpq_half : hp ≠ hq := by
    intro h
    have hval : (⟨hp.1, by omega⟩ : Fin (2 * l)) = ⟨hq.1, by omega⟩ :=
      Fin.ext (congrArg (Fin.val : Fin l → ℕ) h)
    rw [hhp, hhq] at hval
    by_cases hp1 : p.1 < l <;> by_cases hq1 : q.1 < l <;> simp only [hp1, hq1, ↓reduceIte] at hval
    · exact hpq hval
    · exact hpq' hval
    · exact hpq' (by rw [← revD_revD l p, hval])
    · exact hpq (revD_injective l hval)
  have hex_third : ∃ r0 : Fin l, r0 ≠ hp ∧ r0 ≠ hq := by
    by_cases h0 : (⟨0, by omega⟩ : Fin l) ≠ hp ∧ (⟨0, by omega⟩ : Fin l) ≠ hq
    · exact ⟨⟨0, by omega⟩, h0⟩
    · by_cases h1 : (⟨1, by omega⟩ : Fin l) ≠ hp ∧ (⟨1, by omega⟩ : Fin l) ≠ hq
      · exact ⟨⟨1, by omega⟩, h1⟩
      · refine ⟨⟨2, by omega⟩, ?_, ?_⟩ <;> intro h <;>
          (have hval := Fin.ext_iff.mp h; have h0' := not_and_or.mp h0;
           have h1' := not_and_or.mp h1; simp only [not_not, Fin.ext_iff] at h0' h1' hval; omega)
  obtain ⟨r0, hr0p, hr0q⟩ := hex_third
  obtain ⟨π, hπ0, hπ1⟩ := exists_perm_fin_two
    (a₀ := (⟨0, by omega⟩ : Fin l)) (b₀ := ⟨1, by omega⟩) (a := hp) (b := hq)
    (Fin.ne_of_val_ne (by dsimp; omega)) hpq_half
  obtain ⟨gπ, hgπ⟩ := exists_liftPairPermD l hl K π
  have hflip_exists : ∃ (τ : Equiv.Perm (Fin (2 * l))) (gτ : (classicalDatumD l hl).points K),
      IsSignedPerm (toMatDHom l hl K) τ gτ ∧ (∀ x, τ (revD l x) = revD l (τ x)) ∧
      τ ⟨hp.1, by omega⟩ = p ∧ τ ⟨hq.1, by omega⟩ = q := by
    let P0 : Fin (2 * l) := ⟨hp.1, by omega⟩
    let Q0 : Fin (2 * l) := ⟨hq.1, by omega⟩
    let R0 : Fin (2 * l) := ⟨r0.1, by omega⟩
    have hPQ : P0 ≠ Q0 := Fin.ne_of_val_ne (show hp.1 ≠ hq.1 from Fin.val_ne_of_ne hpq_half)
    have hRP : R0 ≠ P0 := Fin.ne_of_val_ne (show r0.1 ≠ hp.1 from Fin.val_ne_of_ne hr0p)
    have hRQ : R0 ≠ Q0 := Fin.ne_of_val_ne (show r0.1 ≠ hq.1 from Fin.val_ne_of_ne hr0q)
    have hPrQ : P0 ≠ revD l Q0 := Fin.ne_of_val_ne (by simp only [P0, Q0, revD_val]; omega)
    have hPrR : P0 ≠ revD l R0 := Fin.ne_of_val_ne (by simp only [P0, R0, revD_val]; omega)
    have hQrP : Q0 ≠ revD l P0 := Fin.ne_of_val_ne (by simp only [P0, Q0, revD_val]; omega)
    have hQrR : Q0 ≠ revD l R0 := Fin.ne_of_val_ne (by simp only [Q0, R0, revD_val]; omega)
    have hrPrQ : revD l P0 ≠ revD l Q0 := fun h ↦ hPQ (revD_injective l h)
    by_cases hp1 : p.1 < l <;> by_cases hq1 : q.1 < l
    · refine ⟨1, 1, isSignedPerm_one _, fun _ ↦ rfl, ?_, ?_⟩
      · rw [hhp]; simp [hp1]
      · rw [hhq]; simp [hq1]
    · obtain ⟨gτ, hgτ⟩ := exists_doubleFlipD l hl K hr0q.symm
      refine ⟨_, gτ, hgτ,
        fun x ↦ by simp only [Equiv.Perm.mul_apply, pairFlip_rev (revD_revD l)], ?_, ?_⟩
      · change Equiv.swap Q0 (revD l Q0) (Equiv.swap R0 (revD l R0) P0) = p
        rw [Equiv.swap_apply_of_ne_of_ne hRP.symm hPrR, Equiv.swap_apply_of_ne_of_ne hPQ hPrQ]
        change (⟨hp.1, by omega⟩ : Fin (2 * l)) = p; rw [hhp]; simp [hp1]
      · change Equiv.swap Q0 (revD l Q0) (Equiv.swap R0 (revD l R0) Q0) = q
        rw [Equiv.swap_apply_of_ne_of_ne hRQ.symm hQrR, Equiv.swap_apply_left]
        change revD l ⟨hq.1, by omega⟩ = q; rw [hhq]; simp [hq1, revD_revD]
    · obtain ⟨gτ, hgτ⟩ := exists_doubleFlipD l hl K hr0p.symm
      refine ⟨_, gτ, hgτ,
        fun x ↦ by simp only [Equiv.Perm.mul_apply, pairFlip_rev (revD_revD l)], ?_, ?_⟩
      · change Equiv.swap P0 (revD l P0) (Equiv.swap R0 (revD l R0) P0) = p
        rw [Equiv.swap_apply_of_ne_of_ne hRP.symm hPrR, Equiv.swap_apply_left]
        change revD l ⟨hp.1, by omega⟩ = p; rw [hhp]; simp [hp1, revD_revD]
      · change Equiv.swap P0 (revD l P0) (Equiv.swap R0 (revD l R0) Q0) = q
        rw [Equiv.swap_apply_of_ne_of_ne hRQ.symm hQrR, Equiv.swap_apply_of_ne_of_ne hPQ.symm hQrP]
        change (⟨hq.1, by omega⟩ : Fin (2 * l)) = q; rw [hhq]; simp [hq1]
    · obtain ⟨gτ, hgτ⟩ := exists_doubleFlipD l hl K hpq_half
      refine ⟨_, gτ, hgτ,
        fun x ↦ by simp only [Equiv.Perm.mul_apply, pairFlip_rev (revD_revD l)], ?_, ?_⟩
      · change Equiv.swap P0 (revD l P0) (Equiv.swap Q0 (revD l Q0) P0) = p
        rw [Equiv.swap_apply_of_ne_of_ne hPQ hPrQ, Equiv.swap_apply_left]
        change revD l ⟨hp.1, by omega⟩ = p; rw [hhp]; simp [hp1, revD_revD]
      · change Equiv.swap P0 (revD l P0) (Equiv.swap Q0 (revD l Q0) Q0) = q
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hPrQ.symm hrPrQ.symm]
        change revD l ⟨hq.1, by omega⟩ = q; rw [hhq]; simp [hq1, revD_revD]
  obtain ⟨τ, gτ, hgτ, hτ_rev, hτp, hτq⟩ := hflip_exists
  let σ : Equiv.Perm (Fin (2 * l)) := τ * liftPairPermD l π
  have hσ_sp : IsSignedPerm (toMatDHom l hl K) σ (gτ * gπ) := isSignedPerm_mul hgτ hgπ
  have hσ_rev : ∀ x, σ (revD l x) = revD l (σ x) := fun x ↦ by
    dsimp only [σ, Equiv.Perm.mul_apply]; rw [liftPairPermD, liftPairPerm_rev, hτ_rev]
  have hσ0 : σ ⟨0, by omega⟩ = p := by
    dsimp only [σ, Equiv.Perm.mul_apply]
    have h1 : liftPairPermD l π ⟨0, by omega⟩ = ⟨hp.1, by omega⟩ := by
      rw [liftPairPermD, liftPairPerm_of_lt _ (show (⟨0, by omega⟩ : Fin (2 * l)).1 < l by
        dsimp; omega)]
      exact Fin.ext (congrArg (Fin.val : Fin l → ℕ) hπ0)
    rw [h1, hτp]
  have hσ1 : σ ⟨1, by omega⟩ = q := by
    dsimp only [σ, Equiv.Perm.mul_apply]
    have h1 : liftPairPermD l π ⟨1, by omega⟩ = ⟨hq.1, by omega⟩ := by
      rw [liftPairPermD, liftPairPerm_of_lt _ (show (⟨1, by omega⟩ : Fin (2 * l)).1 < l by
        dsimp; omega)]
      exact Fin.ext (congrArg (Fin.val : Fin l → ℕ) hπ1)
    rw [h1, hτq]
  rcases hσ_sp with ⟨ε, hε, hg, hgi⟩
  let gW : (classicalDatumD l hl).points K := gτ * gπ
  let i0 : Fin (DynkinType.D l).rank := ⟨0, by change 0 < l; omega⟩
  have hi0 : i0.1 + 1 < l := by dsimp [i0]; omega
  let a0 : Fin (2 * l) := ⟨0, by omega⟩
  let a1 : Fin (2 * l) := ⟨1, by omega⟩
  let c : K := ε a0 * ε a1
  refine ⟨gW * simpleExpPosD l hl K i0 (c * u) * gW⁻¹, ?_⟩
  let X0 : Matrix (Fin (2 * l)) (Fin (2 * l)) K :=
    Matrix.single a0 a1 1 - Matrix.single (revD l a1) (revD l a0) 1
  have hconjX0 : toMatD gW * X0 * toMatD gW⁻¹ =
      Matrix.single p q (ε a0 * ε a1) -
        Matrix.single (revD l q) (revD l p) (ε (revD l a1) * ε (revD l a0)) := by
    change toMatDHom l hl K gW * (Matrix.single a0 a1 1 -
        Matrix.single (revD l a1) (revD l a0) 1) * toMatDHom l hl K gW⁻¹ = _
    rw [mul_sub, sub_mul, conj_single_of_isSignedPerm (f := toMatDHom l hl K) hg hgi,
      conj_single_of_isSignedPerm (f := toMatDHom l hl K) hg hgi,
      hσ_rev, hσ_rev, hσ0, hσ1, mul_one, mul_one]
  have hGG : toMatD gW * toMatD gW⁻¹ = 1 := by
    change toMatD (gW * gW⁻¹) = 1; rw [mul_inv_cancel]; rfl
  have hY_so := conj_bilin_skew_zero hGG (points_preserve_omegaD l hl K gW)
    (skew_of_mem_soD (single_sub_rev_mem_soDSubalgebra l K a0 a1))
  have hsign : ε (revD l a1) * ε (revD l a0) = ε a0 * ε a1 := by
    have hent :=
      entry_rel_of_skew (revD_revD l) (w := fun _ ↦ (1 : K)) (omegaD_apply l K) hY_so p q
    have hqp' : q ≠ revD l p := fun h ↦ hpq' (by rw [h, revD_revD])
    rw [hconjX0] at hent
    simp only [Matrix.sub_apply, Matrix.single_apply, eq_self, eq_false hpq',
      eq_false hqp', eq_false hpq'.symm, eq_false hqp'.symm, and_self,
      ↓reduceIte, one_mul, sub_zero, zero_sub] at hent
    linear_combination -hent
  change toMatD gW * toMatD (simpleExpPosD l hl K i0 (c * u)) * toMatD gW⁻¹ = _
  rw [coe_simpleExpPosD_of_lt l hl K hi0]
  have hX0_eq : Matrix.single (⟨i0.1, by omega⟩ : Fin (2 * l)) ⟨i0.1 + 1, by omega⟩ (1 : K) -
      Matrix.single ⟨2 * l - 2 - i0.1, by omega⟩ ⟨2 * l - 1 - i0.1, by omega⟩ 1 = X0 := rfl
  rw [hX0_eq]
  have hcu : c * u * (ε a0 * ε a1) = u := mul_sign_cancel (hε a0) (hε a1)
  have hres := conj_one_add_smul_sub_single hGG hconjX0 (by rw [one_mul]; exact hsign) hcu
  rw [one_smul] at hres; exact hres

end TypeDPoints

end TauCeti.DynkinType
