module

public import PaperLib.Combinatorics.StructuralDecomposition.EquimodularLattice

import PaperLib.Combinatorics.StructuralDecomposition.EquimodularConed
import PaperLib.Combinatorics.StructuralDecomposition.EquimodularModFour
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Isolation and Mod-4 Triangulation of `H_4` and `H_6`

This module proves:

1. `Matrix.isSignedPermEquiv_H4_or_H6_of_submatrix`: if a nonsingular totally equimodular
   `{-1, 1}`-matrix contains a submatrix signed-permutation equivalent to `H_4` or `H_6`, then the
   entire matrix is signed-permutation equivalent to `H_4` or `H_6`.
2. `Matrix.hasRegularUnimodularHilbertTriangulation_of_signedPerm_H4_or_H6`: every square matrix
   signed-permutation equivalent to `H_4` or `H_6` has a row cone admitting a regular unimodular
   Hilbert triangulation (via mod-4 sublattice transfer to `conedStaircase_spec`,
   `PaperLib.Matrix.modFour_odd4_spec`, and `PaperLib.Matrix.modFour_even6_spec`).
-/

@[expose] public section

namespace Matrix

open scoped BigOperators

/-! ### Part 1: Determinant and TE invariance helpers -/

private lemma pmOne_sq {x : ℤ} (hx : x = 1 ∨ x = -1) : x * x = 1 := by
  rcases hx with rfl | rfl <;> decide

private lemma pmOne_mul {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

private lemma det_submatrix_natAbs_of_equiv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) (er ec : m ≃ n) :
    (A.submatrix er ec).det.natAbs = A.det.natAbs := by
  have hfac : A.submatrix er ec = (A.submatrix er er).submatrix id (ec.trans er.symm) := by
    ext i j; simp
  have hcol : ((A.submatrix er er).submatrix id (ec.trans er.symm)).det =
      (Equiv.Perm.sign (ec.trans er.symm) : ℤ) * (A.submatrix er er).det := by
    rw [← det_transpose, transpose_submatrix, det_permute, det_transpose]; simp
  rw [hfac, hcol, det_submatrix_equiv_self er A, Int.natAbs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (ec.trans er.symm)) with h | h <;> simp [h]

private lemma det_submatrix_natAbs_of_signedPerm {r₁ c₁ r₂ c₂ k : Type*}
    [Fintype k] [DecidableEq k] {A : Matrix r₁ c₁ ℤ} {B : Matrix r₂ c₂ ℤ}
    {er : r₁ ≃ r₂} {ec : c₁ ≃ c₂} {sr : r₁ → ℤ} {sc : c₁ → ℤ}
    (hsr : ∀ i, sr i = 1 ∨ sr i = -1) (hsc : ∀ j, sc j = 1 ∨ sc j = -1)
    (hab : ∀ i j, A i j = sr i * B (er i) (ec j) * sc j) (f : k → r₁) (g : k → c₁) :
    (A.submatrix f g).det.natAbs = (B.submatrix (er ∘ f) (ec ∘ g)).det.natAbs := by
  have hfac : A.submatrix f g =
      diagonal (sr ∘ f) * (B.submatrix (er ∘ f) (ec ∘ g)) * diagonal (sc ∘ g) := by
    ext i j; simp [hab, Matrix.mul_apply, Matrix.diagonal_apply]
  have hprod : ∀ (u : k → ℤ), (∀ i, u i = 1 ∨ u i = -1) → (∏ i, u i).natAbs = 1 := fun u hu ↦ by
    rw [Int.natAbs_prod]
    exact Finset.prod_eq_one fun i _ ↦ by rcases hu i with h | h <;> simp [h]
  rw [hfac, det_mul, det_mul, det_diagonal, det_diagonal, Int.natAbs_mul, Int.natAbs_mul,
    hprod (sr ∘ f) (fun i ↦ hsr (f i)), hprod (sc ∘ g) (fun j ↦ hsc (g j)), one_mul, mul_one]

private lemma det_eq_zero_of_vecMul_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℤ} {w : n → ℤ} (hw : w ≠ 0) (h0 : w ᵥ* B = 0) : B.det = 0 := by
  have hmul : B.det • w = 0 := by
    calc B.det • w = w ᵥ* (B.det • (1 : Matrix n n ℤ)) := by rw [vecMul_smul, vecMul_one]
      _ = w ᵥ* (B * B.adjugate) := by rw [mul_adjugate]
      _ = (w ᵥ* B) ᵥ* B.adjugate := by rw [vecMul_vecMul]
      _ = 0 := by rw [h0, zero_vecMul]
  have ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra h; push Not at h; exact hw (funext h)
  have hwi : B.det * w i = 0 := by simpa using congrFun hmul i
  exact (mul_eq_zero.mp hwi).resolve_right hi

private lemma isTotallyEquimodular_of_signedPerm {r₁ c₁ r₂ c₂ : Type*}
    {A : Matrix r₁ c₁ ℤ} {B : Matrix r₂ c₂ ℤ}
    (hsp : A.IsSignedPermEquiv B) (hB : B.IsTotallyEquimodular) :
    A.IsTotallyEquimodular := by
  classical
  rcases hsp with ⟨er, ec, sr, sc, hsr, hsc, hab⟩
  intro k S T hvan f₁ f₂ g₁ g₂ hf₁ hg₁ hf₂ hg₂ h1 h2
  have hnat1 := det_submatrix_natAbs_of_signedPerm hsr hsc hab f₁ g₁
  have hnat2 := det_submatrix_natAbs_of_signedPerm hsr hsc hab f₂ g₂
  rw [hnat1, hnat2]
  refine hB k (S.image er) (T.image ec) ?_ (er ∘ f₁) (er ∘ f₂) (ec ∘ g₁) (ec ∘ g₂)
    (fun i ↦ Finset.mem_image_of_mem er (hf₁ i)) (fun j ↦ Finset.mem_image_of_mem ec (hg₁ j))
    (fun i ↦ Finset.mem_image_of_mem er (hf₂ i)) (fun j ↦ Finset.mem_image_of_mem ec (hg₂ j))
    (fun h0 ↦ h1 (Int.natAbs_eq_zero.mp (by rw [hnat1, h0, Int.natAbs_zero])))
    (fun h0 ↦ h2 (Int.natAbs_eq_zero.mp (by rw [hnat2, h0, Int.natAbs_zero])))
  intro f g hf hg
  have hf' : ∀ i, er.symm (f i) ∈ S := fun i ↦ by
    rcases Finset.mem_image.mp (hf i) with ⟨a, ha, hfa⟩; simpa [← hfa] using ha
  have hg' : ∀ j, ec.symm (g j) ∈ T := fun j ↦ by
    rcases Finset.mem_image.mp (hg j) with ⟨b, hb, hgb⟩; simpa [← hgb] using hb
  have h0 := hvan (er.symm ∘ f) (ec.symm ∘ g) hf' hg'
  have hn := det_submatrix_natAbs_of_signedPerm hsr hsc hab (er.symm ∘ f) (ec.symm ∘ g)
  have he1 : er ∘ (er.symm ∘ f) = f := by ext i; simp
  have he2 : ec ∘ (ec.symm ∘ g) = g := by ext j; simp
  rw [he1, he2, h0, Int.natAbs_zero] at hn
  exact Int.natAbs_eq_zero.mp hn.symm

private lemma isTotallyEquimodular_transpose {r c : Type*} {A : Matrix r c ℤ}
    (hA : A.IsTotallyEquimodular) : Aᵀ.IsTotallyEquimodular := by
  intro k S T hvan f₁ f₂ g₁ g₂ hf₁ hg₁ hf₂ hg₂ h1 h2
  have htr : ∀ {m : ℕ} (f : Fin m → c) (g : Fin m → r),
      (Aᵀ.submatrix f g).det = (A.submatrix g f).det := fun f g ↦ by
    rw [← det_transpose, transpose_submatrix, transpose_transpose]
  rw [htr f₁ g₁] at h1
  rw [htr f₂ g₂] at h2
  rw [htr f₁ g₁, htr f₂ g₂]
  exact hA k T S (fun f g hf hg ↦ by rw [← htr g f]; exact hvan g f hg hf)
    g₁ g₂ f₁ f₂ hg₁ hf₁ hg₂ hf₂ h1 h2

/-! ### Part 2: Uniform algebraic isolation for `H * W = 4 • 1` -/

private lemma mul_comm_of_mul_eq_four {d : ℕ} {H W : Matrix (Fin d) (Fin d) ℤ}
    (hHW : H * W = (4 : ℤ) • 1) :
    H.det ≠ 0 ∧ W.det ≠ 0 ∧ W * H = (4 : ℤ) • 1 := by
  have hdet_mul : H.det * W.det = 4 ^ d := by
    have h := congrArg Matrix.det hHW
    rw [det_mul, det_smul, det_one, mul_one, Fintype.card_fin] at h
    exact h
  have h4ne : (4 : ℤ) ^ d ≠ 0 := pow_ne_zero d (by decide)
  have hHne : H.det ≠ 0 := fun h0 ↦ h4ne (by rw [← hdet_mul, h0, zero_mul])
  have hWne : W.det ≠ 0 := fun h0 ↦ h4ne (by rw [← hdet_mul, h0, mul_zero])
  have hWH : W * H = (4 : ℤ) • 1 := by
    have h1 : H * (W * H) = H * ((4 : ℤ) • 1) := by
      rw [← Matrix.mul_assoc, hHW, Matrix.smul_mul, one_mul, Matrix.mul_smul, mul_one]
    have h2 : H.adjugate * (H * (W * H)) = H.adjugate * (H * ((4 : ℤ) • 1)) :=
      congrArg (H.adjugate * ·) h1
    rw [← Matrix.mul_assoc H.adjugate H (W * H), ← Matrix.mul_assoc H.adjugate H ((4 : ℤ) • 1),
      adjugate_mul, Matrix.smul_mul, one_mul, Matrix.smul_mul, one_mul] at h2
    ext i j
    have hij := congrFun (congrFun h2 i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at hij
    exact mul_left_cancel₀ hHne hij
  exact ⟨hHne, hWne, hWH⟩

private lemma det_updateRow_finset_sum {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    (j : Fin d) (s : Finset (Fin d)) (c : Fin d → ℤ) (f : Fin d → Fin d → ℤ) :
    (M.updateRow j (∑ k ∈ s, c k • f k)).det = ∑ k ∈ s, c k * (M.updateRow j (f k)).det := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact det_eq_zero_of_row_eq_zero j (fun b ↦ by simp [Matrix.updateRow_apply])
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, det_updateRow_add, det_updateRow_smul, ih]

private lemma det_updateRow_of_mul_eq_four {d : ℕ} {H W : Matrix (Fin d) (Fin d) ℤ}
    (hHW : H * W = (4 : ℤ) • 1) (r : Fin d) (v : Fin d → ℤ) :
    4 * (H.updateRow r v).det = (v ᵥ* W) r * H.det := by
  obtain ⟨_, hWne, _⟩ := mul_comm_of_mul_eq_four hHW
  have hU : (H.updateRow r v) * W = ((4 : ℤ) • (1 : Matrix (Fin d) (Fin d) ℤ)).updateRow r
      (v ᵥ* W) := by
    ext i j
    by_cases hir : i = r
    · subst hir; simp [Matrix.mul_apply, Matrix.updateRow_apply, vecMul, dotProduct]
    · have hij := congrFun (congrFun hHW i) j
      simp only [Matrix.mul_apply, Matrix.updateRow_apply, hir, ↓reduceIte] at hij ⊢
      exact hij
  have h4u : (4 : ℤ) • (v ᵥ* W) =
      ∑ k : Fin d, (v ᵥ* W) k • ((4 : ℤ) • (1 : Matrix (Fin d) (Fin d) ℤ)) k := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Matrix.smul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (by simp)]; simp; ring
  have hdet4 : 4 * ((H.updateRow r v).det * W.det) = (v ᵥ* W) r * (H.det * W.det) := by
    calc 4 * ((H.updateRow r v).det * W.det) = 4 * ((H.updateRow r v) * W).det := by rw [det_mul]
      _ = (((4 : ℤ) • (1 : Matrix (Fin d) (Fin d) ℤ)).updateRow r ((4 : ℤ) • (v ᵥ* W))).det := by
          rw [hU, det_updateRow_smul]
      _ = (v ᵥ* W) r * ((4 : ℤ) • (1 : Matrix (Fin d) (Fin d) ℤ)).det := by
          rw [h4u, det_updateRow_sum]; rfl
      _ = (v ᵥ* W) r * (H.det * W.det) := by rw [← hHW, det_mul]
  exact mul_right_cancel₀ hWne (by linear_combination hdet4)

private lemma det_updateTwoRows_of_mul_eq_four {d : ℕ} {H W : Matrix (Fin d) (Fin d) ℤ}
    (hHW : H * W = (4 : ℤ) • 1) {r₁ r₂ : Fin d} (hr : r₁ ≠ r₂) (v₁ v₂ : Fin d → ℤ) :
    16 * ((H.updateRow r₁ v₁).updateRow r₂ v₂).det =
      ((v₁ ᵥ* W) r₁ * (v₂ ᵥ* W) r₂ - (v₁ ᵥ* W) r₂ * (v₂ ᵥ* W) r₁) * H.det := by
  obtain ⟨_, hWne, _⟩ := mul_comm_of_mul_eq_four hHW
  let D : Matrix (Fin d) (Fin d) ℤ := (4 : ℤ) • 1
  let rowD : Fin d → Fin d → ℤ := fun k j ↦ D k j
  let u₁ := v₁ ᵥ* W
  let u₂ := v₂ ᵥ* W
  have hM : ((H.updateRow r₁ v₁).updateRow r₂ v₂) * W = (D.updateRow r₁ u₁).updateRow r₂ u₂ := by
    ext i j
    by_cases hi2 : i = r₂
    · subst hi2; simp [Matrix.mul_apply, Matrix.updateRow_apply, u₂, vecMul, dotProduct]
    · by_cases hi1 : i = r₁
      · subst hi1; simp [Matrix.mul_apply, Matrix.updateRow_apply, hi2, u₁, vecMul, dotProduct]
      · have hij := congrFun (congrFun hHW i) j
        simp only [D, Matrix.mul_apply, Matrix.updateRow_apply, hi1, hi2, ↓reduceIte] at hij ⊢
        exact hij
  have h4vec : ∀ u : Fin d → ℤ, (4 : ℤ) • u = ∑ k : Fin d, u k • rowD k := fun u ↦ by
    ext j
    simp only [rowD, D, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Matrix.smul_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (by simp)]; simp; ring
  have hupd_comm : ∀ (a b : Fin d → ℤ),
      (D.updateRow r₁ a).updateRow r₂ b = (D.updateRow r₂ b).updateRow r₁ a := fun a b ↦ by
    ext i j
    by_cases h2 : i = r₂
    · subst h2; simp [Matrix.updateRow_apply, hr.symm]
    · by_cases h1 : i = r₁
      · subst h1; simp [Matrix.updateRow_apply, hr]
      · simp [Matrix.updateRow_apply, h1, h2]
  have hscale : 16 * ((D.updateRow r₁ u₁).updateRow r₂ u₂).det =
      ((D.updateRow r₁ ((4 : ℤ) • u₁)).updateRow r₂ ((4 : ℤ) • u₂)).det := by
    calc 16 * ((D.updateRow r₁ u₁).updateRow r₂ u₂).det
        = 4 * (4 * ((D.updateRow r₁ u₁).updateRow r₂ u₂).det) := by ring
      _ = 4 * ((D.updateRow r₁ u₁).updateRow r₂ ((4 : ℤ) • u₂)).det := by
          rw [det_updateRow_smul]
      _ = 4 * ((D.updateRow r₂ ((4 : ℤ) • u₂)).updateRow r₁ u₁).det := by rw [hupd_comm]
      _ = ((D.updateRow r₂ ((4 : ℤ) • u₂)).updateRow r₁ ((4 : ℤ) • u₁)).det := by
          rw [det_updateRow_smul]
      _ = ((D.updateRow r₁ ((4 : ℤ) • u₁)).updateRow r₂ ((4 : ℤ) • u₂)).det := by rw [hupd_comm]
  have hsum2 : ((D.updateRow r₁ ((4 : ℤ) • u₁)).updateRow r₂ ((4 : ℤ) • u₂)).det =
      u₂ r₂ * ((D.updateRow r₁ ((4 : ℤ) • u₁)).updateRow r₂ (rowD r₂)).det +
        u₂ r₁ * ((D.updateRow r₁ ((4 : ℤ) • u₁)).updateRow r₂ (rowD r₁)).det := by
    rw [h4vec u₂, det_updateRow_finset_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₂),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r₁⟩)]
    have hrest : ∑ b ∈ (Finset.univ.erase r₂).erase r₁,
        u₂ b * ((D.updateRow r₁ ((4 : ℤ) • u₁)).updateRow r₂ (rowD b)).det = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by
        have hb1 := (Finset.mem_erase.mp hb).1
        have hb2 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb)).1
        have hdet0 : ((D.updateRow r₁ ((4 : ℤ) • u₁)).updateRow r₂ (rowD b)).det = 0 :=
          det_zero_of_row_eq (Ne.symm hb2)
            (funext fun j ↦ by simp [rowD, Matrix.updateRow_apply, hb1, hb2])
        rw [hdet0, mul_zero]
    rw [hrest, add_zero]
  have hterm_r2 : ((D.updateRow r₁ ((4 : ℤ) • u₁)).updateRow r₂ (rowD r₂)).det = u₁ r₁ * D.det := by
    have hrestore : (D.updateRow r₁ ((4 : ℤ) • u₁)).updateRow r₂ (rowD r₂) =
        D.updateRow r₁ ((4 : ℤ) • u₁) := by
      ext i j; by_cases hi2 : i = r₂ <;> simp [rowD, Matrix.updateRow_apply, hi2, hr.symm]
    rw [hrestore, h4vec u₁, det_updateRow_sum]; rfl
  have hterm_r1 : ((D.updateRow r₁ ((4 : ℤ) • u₁)).updateRow r₂ (rowD r₁)).det =
      -(u₁ r₂ * D.det) := by
    rw [hupd_comm, h4vec u₁, det_updateRow_finset_sum]
    rw [Finset.sum_eq_single r₂]
    · have hswap : (D.updateRow r₂ (rowD r₁)).updateRow r₁ (rowD r₂) =
          D.submatrix (Equiv.swap r₁ r₂) id := by
        ext i j
        by_cases h1 : i = r₁
        · subst h1; simp [rowD, Matrix.updateRow_apply]
        · by_cases h2 : i = r₂
          · subst h2; simp [rowD, Matrix.updateRow_apply, hr.symm]
          · simp [rowD, Matrix.updateRow_apply, h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
      rw [hswap, det_permute, Equiv.Perm.sign_swap hr]; simp
    · intro a _ ha2
      have hdet0 : ((D.updateRow r₂ (rowD r₁)).updateRow r₁ (rowD a)).det = 0 := by
        by_cases ha1 : a = r₁
        · subst ha1
          exact det_zero_of_row_eq hr
            (funext fun j ↦ by simp [rowD, Matrix.updateRow_apply, hr.symm])
        · exact det_zero_of_row_eq (Ne.symm ha1)
            (funext fun j ↦ by simp [rowD, Matrix.updateRow_apply, ha1, ha2])
      rw [hdet0, mul_zero]
    · simp
  have hdet16 : 16 * (((H.updateRow r₁ v₁).updateRow r₂ v₂).det * W.det) =
      (u₁ r₁ * u₂ r₂ - u₁ r₂ * u₂ r₁) * (H.det * W.det) := by
    calc 16 * (((H.updateRow r₁ v₁).updateRow r₂ v₂).det * W.det)
        = 16 * (((H.updateRow r₁ v₁).updateRow r₂ v₂) * W).det := by rw [det_mul]
      _ = 16 * ((D.updateRow r₁ u₁).updateRow r₂ u₂).det := by rw [hM]
      _ = (u₁ r₁ * u₂ r₂ - u₁ r₂ * u₂ r₁) * D.det := by
          rw [hscale, hsum2, hterm_r2, hterm_r1]; ring
      _ = (u₁ r₁ * u₂ r₂ - u₁ r₂ * u₂ r₁) * (H.det * W.det) := by
          dsimp only [D]; rw [← hHW, det_mul]
  exact mul_right_cancel₀ hWne (by linear_combination hdet16)

private lemma det_natAbs_of_row_single {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    (r c : Fin (m + 1)) (hrow : M r = Pi.single c 1) :
    M.det.natAbs = (M.submatrix r.succAbove c.succAbove).det.natAbs := by
  have hbij : ∀ a : Fin (m + 1), Function.Bijective (Fin.cases a a.succAbove) := fun a ↦ by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y h ↦ ?_, rfl⟩
    cases x using Fin.cases with
    | zero =>
      cases y using Fin.cases with
      | zero => rfl
      | succ y' => exact absurd h.symm (Fin.succAbove_ne a y')
    | succ x' =>
      cases y using Fin.cases with
      | zero => exact absurd h (Fin.succAbove_ne a x')
      | succ y' => exact congrArg Fin.succ (a.succAbove_right_injective h)
  let eR : Fin (m + 1) ≃ Fin (m + 1) := Equiv.ofBijective _ (hbij r)
  let eC : Fin (m + 1) ≃ Fin (m + 1) := Equiv.ofBijective _ (hbij c)
  have h1 : (M.submatrix eR eC).det.natAbs = M.det.natAbs := det_submatrix_natAbs_of_equiv M eR eC
  rw [← h1, det_succ_row_zero]
  have h00 : (M.submatrix eR eC) 0 0 = 1 := by
    change M r c = 1; rw [hrow]; simp
  have h0s : ∀ j : Fin m, (M.submatrix eR eC) 0 j.succ = 0 := fun j ↦ by
    change M r (c.succAbove j) = 0; rw [hrow, Pi.single_eq_of_ne (Fin.succAbove_ne c j)]
  rw [Fin.sum_univ_succ, Finset.sum_eq_zero (fun j _ ↦ by rw [h0s j]; simp), add_zero, h00]
  simp only [Fin.val_zero, pow_zero, one_mul]
  congr 1

private lemma row_extension_of_mul_eq_four {d : ℕ} (hd : 2 ≤ d)
    {H W : Matrix (Fin d) (Fin d) ℤ} (hHpm : H.IsPMOneMatrix) (hWpm : W.IsPMOneMatrix)
    (hHW : H * W = (4 : ℤ) • 1) {v : Fin d → ℤ} (hvpm : ∀ j, v j = 1 ∨ v j = -1)
    (hTE : (Matrix.of (Fin.cases v H) : Matrix (Fin (d + 1)) (Fin d) ℤ).IsTotallyEquimodular) :
    ∃ (i₀ : Fin d) (s : ℤ), (s = 1 ∨ s = -1) ∧ v = s • H i₀ := by
  classical
  rcases d with _ | m; · omega
  obtain ⟨hHne, hWne, hWH⟩ := mul_comm_of_mul_eq_four hHW
  let Mv : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ := Matrix.of (Fin.cases v H)
  let u : Fin (m + 1) → ℤ := v ᵥ* W
  have huH : u ᵥ* H = (4 : ℤ) • v := by
    simp only [u, vecMul_vecMul, hWH, vecMul_smul, vecMul_one]
  have hvan_top : ∀ (f : Fin (m + 2) → Fin (m + 2)) (g : Fin (m + 2) → Fin (m + 1)),
      (∀ i, f i ∈ Finset.univ) → (∀ j, g j ∈ Finset.univ) → (Mv.submatrix f g).det = 0 := by
    intro f g _ _
    have hni : ¬ Function.Injective g := fun hg ↦ by
      have := Fintype.card_le_of_injective g hg; simp at this
    rw [Function.Injective] at hni; push Not at hni; obtain ⟨a, b, hgab, hab⟩ := hni
    exact det_zero_of_column_eq hab (fun r ↦ by simp [hgab])
  have hu_vals : ∀ r : Fin (m + 1), u r = 0 ∨ u r = 4 ∨ u r = -4 := fun r ↦ by
    have hrel := det_updateRow_of_mul_eq_four hHW r v
    by_cases hur : u r = 0
    · exact Or.inl hur
    · have hupd_ne : (H.updateRow r v).det ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at hrel; exact mul_ne_zero hur hHne hrel.symm
      have hsub1 : H.updateRow r v = Mv.submatrix (Function.update Fin.succ r 0) id := by
        ext i j; by_cases hi : i = r
        · subst hi
          simp only [Matrix.updateRow_apply, ↓reduceIte, submatrix_apply, Function.update_self,
            id_eq, Mv, of_apply]; rfl
        · simp only [Matrix.updateRow_apply, hi, ↓reduceIte, submatrix_apply,
            Function.update_of_ne hi, id_eq, Mv, of_apply]; rfl
      have hsub2 : H = Mv.submatrix Fin.succ id := by ext i j; rfl
      have hna_eq : (H.updateRow r v).det.natAbs = H.det.natAbs := by
        rw [hsub1, hsub2]
        exact hTE (m + 1) Finset.univ Finset.univ hvan_top _ _ _ _
          (fun _ ↦ Finset.mem_univ _) (fun _ ↦ Finset.mem_univ _)
          (fun _ ↦ Finset.mem_univ _) (fun _ ↦ Finset.mem_univ _)
          (by rwa [← hsub1]) (by rwa [← hsub2])
      have hna_rel : 4 * (H.updateRow r v).det.natAbs = (u r).natAbs * H.det.natAbs := by
        have h := congrArg Int.natAbs hrel
        rw [Int.natAbs_mul, Int.natAbs_mul] at h
        exact h
      rw [hna_eq] at hna_rel
      have hHpos : 0 < H.det.natAbs := Int.natAbs_pos.mpr hHne
      have h4 : (u r).natAbs = 4 := Nat.eq_of_mul_eq_mul_right hHpos hna_rel.symm
      exact Or.inr (Int.natAbs_eq_iff.mp h4)
  have hu_ne : ∃ r₁ : Fin (m + 1), u r₁ ≠ 0 := by
    by_contra h; push Not at h
    have hu0 : u = 0 := funext h
    rw [hu0, zero_vecMul] at huH
    have h0 := congrFun huH 0
    rcases hvpm 0 with hv0 | hv0 <;> simp [hv0] at h0
  obtain ⟨r₁, hr1⟩ := hu_ne
  have huniq : ∀ r₂ : Fin (m + 1), r₂ ≠ r₁ → u r₂ = 0 := by
    intro r₂ hr21
    by_contra hr2
    have hu1 : u r₁ = 4 ∨ u r₁ = -4 := (hu_vals r₁).resolve_left hr1
    have hu2 : u r₂ = 4 ∨ u r₂ = -4 := (hu_vals r₂).resolve_left hr2
    let s : ℤ := if u r₁ = u r₂ then -1 else 1
    have hs_pm : s = 1 ∨ s = -1 := by dsimp only [s]; split_ifs <;> simp
    have hu2_eq : u r₂ = -s * u r₁ := by
      dsimp only [s]; rcases hu1 with h1 | h1 <;> rcases hu2 with h2 | h2 <;> simp [h1, h2]
    have hex_c0 : ∃ c₀ : Fin (m + 1), W c₀ r₂ = s * W c₀ r₁ := by
      by_contra h; push Not at h
      have hcol_dep : ∀ c, W c r₂ = (-s) * W c r₁ := fun c ↦ by
        have hne := h c
        rcases hWpm c r₁ with h1 | h1 <;> rcases hWpm c r₂ with h2 | h2 <;>
          rcases hs_pm with hs | hs <;> simp [h1, h2, hs] at hne ⊢
      let z : Fin (m + 1) → ℤ := Pi.single r₂ 1 + s • Pi.single r₁ 1
      have hz0 : z ≠ 0 := fun h0 ↦ by
        have := congrFun h0 r₂; simp [z, Pi.single_eq_of_ne hr21] at this
      have hzW : z ᵥ* Wᵀ = 0 := by
        ext c
        simp only [vecMul, dotProduct, transpose_apply, z, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Pi.zero_apply]
        simp_rw [add_mul]
        rw [Finset.sum_add_distrib]
        simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hcol_dep c]
        ring
      exact hWne (by rw [← det_transpose]; exact det_eq_zero_of_vecMul_eq_zero hz0 hzW)
    obtain ⟨c₀, hc0⟩ := hex_c0
    let e_c0 : Fin (m + 1) → ℤ := Pi.single c₀ 1
    have heW : e_c0 ᵥ* W = W c₀ := by
      ext j; simp only [e_c0, vecMul, dotProduct]
      rw [Finset.sum_eq_single c₀ (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx]) (by simp)]; simp
    let H₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := (H.updateRow r₁ v).updateRow r₂ e_c0
    let H₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := H.updateRow r₂ e_c0
    have hdet1 := det_updateTwoRows_of_mul_eq_four hHW hr21.symm v e_c0
    rw [heW] at hdet1
    have h8 : (u r₁ * W c₀ r₂ - u r₂ * W c₀ r₁).natAbs = 8 := by
      rw [hc0, hu2_eq]
      have : u r₁ * (s * W c₀ r₁) - -s * u r₁ * W c₀ r₁ = 2 * s * u r₁ * W c₀ r₁ := by ring
      rw [this]
      rcases hs_pm with hs | hs <;> rcases hu1 with h1 | h1 <;> rcases hWpm c₀ r₁ with hw | hw <;>
        simp [hs, h1, hw]
    have hna1 : 2 * H₁.det.natAbs = H.det.natAbs := by
      have h := congrArg Int.natAbs hdet1
      rw [Int.natAbs_mul, Int.natAbs_mul] at h
      change 16 * H₁.det.natAbs = (u r₁ * W c₀ r₂ - u r₂ * W c₀ r₁).natAbs * H.det.natAbs at h
      rw [h8] at h; omega
    have hdet2 := det_updateRow_of_mul_eq_four hHW r₂ e_c0
    rw [heW] at hdet2
    have hna2 : 4 * H₂.det.natAbs = H.det.natAbs := by
      have h := congrArg Int.natAbs hdet2
      rw [Int.natAbs_mul, Int.natAbs_mul] at h
      change 4 * H₂.det.natAbs = (W c₀ r₂).natAbs * H.det.natAbs at h
      rcases hWpm c₀ r₂ with hw | hw <;> simp [hw] at h ⊢ <;> omega
    have hH2_ne : H₂.det ≠ 0 := fun h0 ↦ by
      rw [h0, Int.natAbs_zero, mul_zero] at hna2; exact hHne (Int.natAbs_eq_zero.mp hna2.symm)
    have hH1_ne : H₁.det ≠ 0 := fun h0 ↦ by
      rw [h0, Int.natAbs_zero, mul_zero] at hna1; exact hHne (Int.natAbs_eq_zero.mp hna1.symm)
    have hexp1 : H₁.det.natAbs = (H₁.submatrix r₂.succAbove c₀.succAbove).det.natAbs :=
      det_natAbs_of_row_single H₁ r₂ c₀ (by ext j; simp [H₁, e_c0, Matrix.updateRow_apply])
    have hexp2 : H₂.det.natAbs = (H₂.submatrix r₂.succAbove c₀.succAbove).det.natAbs :=
      det_natAbs_of_row_single H₂ r₂ c₀ (by ext j; simp [H₂, e_c0, Matrix.updateRow_apply])
    have hsub1 : H₁.submatrix r₂.succAbove c₀.succAbove =
        Mv.submatrix ((Function.update Fin.succ r₁ 0) ∘ r₂.succAbove) c₀.succAbove := by
      ext a b
      have hne2 : r₂.succAbove a ≠ r₂ := Fin.succAbove_ne r₂ a
      by_cases h1 : r₂.succAbove a = r₁
      · simp only [H₁, Mv, submatrix_apply, Function.comp_apply, Matrix.updateRow_apply, h1,
          hr21.symm, ↓reduceIte, Function.update_self, of_apply]; rfl
      · simp only [H₁, Mv, submatrix_apply, Function.comp_apply, Matrix.updateRow_apply, hne2, h1,
          ↓reduceIte, Function.update_of_ne h1, of_apply]; rfl
    have hsub2 : H₂.submatrix r₂.succAbove c₀.succAbove =
        Mv.submatrix (Fin.succ ∘ r₂.succAbove) c₀.succAbove := by
      ext a b
      have hne2 : r₂.succAbove a ≠ r₂ := Fin.succAbove_ne r₂ a
      simp only [H₂, Mv, submatrix_apply, Function.comp_apply, Matrix.updateRow_apply, hne2,
        ↓reduceIte, of_apply]; rfl
    have hvan_erase : ∀ (f : Fin (m + 1) → Fin (m + 2)) (g : Fin (m + 1) → Fin (m + 1)),
        (∀ i, f i ∈ Finset.univ) → (∀ j, g j ∈ Finset.univ.erase c₀) →
        (Mv.submatrix f g).det = 0 := by
      intro f g _ hg
      have hni : ¬ Function.Injective g := fun hinj ↦ by
        have hsub : Finset.univ.image g ⊆ Finset.univ.erase c₀ := fun x hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact hg j
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ c₀),
          Finset.card_univ, Fintype.card_fin] at hle
        omega
      rw [Function.Injective] at hni; push Not at hni; obtain ⟨a, b, hgab, hab⟩ := hni
      exact det_zero_of_column_eq hab (fun r ↦ by simp [hgab])
    have heq_minors : (H₁.submatrix r₂.succAbove c₀.succAbove).det.natAbs =
        (H₂.submatrix r₂.succAbove c₀.succAbove).det.natAbs := by
      rw [hsub1, hsub2]
      exact hTE m Finset.univ (Finset.univ.erase c₀) hvan_erase _ _ _ _
        (fun _ ↦ Finset.mem_univ _)
        (fun b ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne c₀ b, Finset.mem_univ _⟩)
        (fun _ ↦ Finset.mem_univ _)
        (fun b ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne c₀ b, Finset.mem_univ _⟩)
        (fun h0 ↦ hH1_ne (Int.natAbs_eq_zero.mp (by rw [hexp1, hsub1, h0, Int.natAbs_zero])))
        (fun h0 ↦ hH2_ne (Int.natAbs_eq_zero.mp (by rw [hexp2, hsub2, h0, Int.natAbs_zero])))
    have hH2_pos : 0 < H₂.det.natAbs := Int.natAbs_pos.mpr hH2_ne
    omega
  obtain ⟨s, hs_pm, hu_r1⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ u r₁ = 4 * s := by
    rcases (hu_vals r₁).resolve_left hr1 with h4 | hm4
    · exact ⟨1, Or.inl rfl, by omega⟩
    · exact ⟨-1, Or.inr rfl, by omega⟩
  refine ⟨r₁, s, hs_pm, ?_⟩
  ext j
  have hj := congrFun huH j
  simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at hj ⊢
  rw [Finset.sum_eq_single r₁ (fun r _ hrr1 ↦ by simp [huniq r hrr1]) (by simp), hu_r1] at hj
  linarith

private lemma isSignedPermEquiv_of_submatrix_mul_eq_four {k d m : ℕ} (hm : 2 ≤ m)
    {H W : Matrix (Fin m) (Fin m) ℤ} (hHpm : H.IsPMOneMatrix) (hWpm : W.IsPMOneMatrix)
    (hHW : H * W = (4 : ℤ) • 1)
    {A : Matrix (Fin k) (Fin k) ℤ} (hA : A.IsTotallyEquimodular) (hdet : A.det ≠ 0)
    (hpm : A.IsPMOneMatrix) {f g : Fin d → Fin k} (hsub : (A.submatrix f g).IsSignedPermEquiv H) :
    A.IsSignedPermEquiv H := by
  classical
  obtain ⟨hHne, _, hWH⟩ := mul_comm_of_mul_eq_four hHW
  rcases hsub with ⟨er, ec, sr, sc, hsr, hsc, hab⟩
  let f' : Fin m → Fin k := f ∘ er.symm
  let g' : Fin m → Fin k := g ∘ ec.symm
  have hab' : ∀ i j, A (f' i) (g' j) = sr (er.symm i) * H i j * sc (ec.symm j) := fun i j ↦ by
    simpa [f', g'] using hab (er.symm i) (ec.symm j)
  have hdet_sub_ne : (A.submatrix f' g').det ≠ 0 := by
    have hn := det_submatrix_natAbs_of_signedPerm (A := A.submatrix f' g') (B := H)
      (er := .refl _) (ec := .refl _) (fun i ↦ hsr (er.symm i)) (fun j ↦ hsc (ec.symm j))
      (fun i j ↦ by simpa using hab' i j) id id
    intro h0; simp only [submatrix_id_id, h0, Int.natAbs_zero] at hn
    exact hHne (Int.natAbs_eq_zero.mp hn.symm)
  have hf'_inj : Function.Injective f' := fun a b h ↦ by
    by_contra hne; exact hdet_sub_ne (det_zero_of_row_eq hne (funext fun c ↦ by simp [h]))
  have hg'_inj : Function.Injective g' := fun a b h ↦ by
    by_contra hne; exact hdet_sub_ne (det_zero_of_column_eq hne (fun r ↦ by simp [h]))
  let SR : Fin k → ℤ := fun r ↦ if h : ∃ i, f' i = r then sr (er.symm h.choose) else 1
  let SC : Fin k → ℤ := fun c ↦ if h : ∃ j, g' j = c then sc (ec.symm h.choose) else 1
  have hSR : ∀ r, SR r = 1 ∨ SR r = -1 := fun r ↦ by
    by_cases h : ∃ i, f' i = r
    · simp only [SR, h, ↓reduceDIte]; exact hsr _
    · simp [SR, h]
  have hSC : ∀ c, SC c = 1 ∨ SC c = -1 := fun c ↦ by
    by_cases h : ∃ j, g' j = c
    · simp only [SC, h, ↓reduceDIte]; exact hsc _
    · simp [SC, h]
  have hSR_f : ∀ i, SR (f' i) = sr (er.symm i) := fun i ↦ by
    have hex : ∃ a, f' a = f' i := ⟨i, rfl⟩
    simp only [SR, hex, ↓reduceDIte, hf'_inj hex.choose_spec]
  have hSC_g : ∀ j, SC (g' j) = sc (ec.symm j) := fun j ↦ by
    have hex : ∃ b, g' b = g' j := ⟨j, rfl⟩
    simp only [SC, hex, ↓reduceDIte, hg'_inj hex.choose_spec]
  let A' : Matrix (Fin k) (Fin k) ℤ := of fun r c ↦ SR r * A r c * SC c
  have hA'sp : A'.IsSignedPermEquiv A :=
    ⟨.refl _, .refl _, SR, SC, hSR, hSC, fun _ _ ↦ rfl⟩
  have hA'TE : A'.IsTotallyEquimodular := isTotallyEquimodular_of_signedPerm hA'sp hA
  have hA'pm : A'.IsPMOneMatrix := fun r c ↦ pmOne_mul (pmOne_mul (hSR r) (hpm r c)) (hSC c)
  have hA'det : A'.det ≠ 0 := by
    have hn := det_submatrix_natAbs_of_signedPerm hSR hSC (A := A') (B := A) (er := .refl _)
      (ec := .refl _) (fun _ _ ↦ rfl) id id
    intro h0; simp only [submatrix_id_id, h0, Int.natAbs_zero] at hn
    exact hdet (Int.natAbs_eq_zero.mp hn.symm)
  have hA'sub : A'.submatrix f' g' = H := by
    ext i j
    simp only [submatrix_apply, A', of_apply, hSR_f i, hSC_g j, hab' i j]
    calc sr (er.symm i) * (sr (er.symm i) * H i j * sc (ec.symm j)) * sc (ec.symm j)
        = (sr (er.symm i) * sr (er.symm i)) * H i j * (sc (ec.symm j) * sc (ec.symm j)) := by ring
      _ = H i j := by rw [pmOne_sq (hsr _), pmOne_sq (hsc _), one_mul, mul_one]
  have hf'_surj : Function.Surjective f' := by
    by_contra hns; rw [Function.Surjective] at hns; push Not at hns
    obtain ⟨r₀, hr₀⟩ := hns
    let v : Fin m → ℤ := fun j ↦ A' r₀ (g' j)
    have hMv_eq : (Matrix.of (Fin.cases v H) : Matrix (Fin (m + 1)) (Fin m) ℤ) =
        A'.submatrix (Fin.cases r₀ f') g' := by
      ext i j; cases i using Fin.cases with
      | zero => rfl
      | succ i' =>
        simp only [Matrix.of_apply, Fin.cases_succ, submatrix_apply]
        exact (congrFun (congrFun hA'sub i') j).symm
    obtain ⟨i₀, s₁, hs1_pm, hv_eq⟩ := row_extension_of_mul_eq_four hm hHpm hWpm hHW
      (fun j ↦ hA'pm r₀ (g' j)) (hMv_eq ▸ hA'TE.submatrix _ _)
    have hrow_eq : A' r₀ = s₁ • A' (f' i₀) := by
      ext c₀
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hc : ∃ j, g' j = c₀
      · obtain ⟨j, rfl⟩ := hc
        have h1 : A' r₀ (g' j) = s₁ * H i₀ j := by simpa [v] using congrFun hv_eq j
        have h2 : A' (f' i₀) (g' j) = H i₀ j := congrFun (congrFun hA'sub i₀) j
        rw [h1, h2]
      · push Not at hc
        have hHW_tr : Hᵀ * Wᵀ = (4 : ℤ) • 1 := by
          rw [← transpose_mul, hWH, transpose_smul, transpose_one]
        let vcol : Fin m → ℤ := fun i ↦ A' (f' i) c₀
        have hMc_eq : (Matrix.of (Fin.cases vcol Hᵀ) : Matrix (Fin (m + 1)) (Fin m) ℤ) =
            (A'.submatrix f' (Fin.cases c₀ g'))ᵀ := by
          ext j i; cases j using Fin.cases with
          | zero => rfl
          | succ j' =>
            simp only [Matrix.of_apply, Fin.cases_succ, transpose_apply, submatrix_apply]
            exact (congrFun (congrFun hA'sub i) j').symm
        obtain ⟨j₀, s₂, hs2_pm, hvc_eq⟩ := row_extension_of_mul_eq_four hm
          (fun i j ↦ hHpm j i) (fun i j ↦ hWpm j i) hHW_tr (fun i ↦ hA'pm (f' i) c₀)
          (hMc_eq ▸ isTotallyEquimodular_transpose (hA'TE.submatrix _ _))
        have hA'_fi0_c0 : A' (f' i₀) c₀ = s₂ * H i₀ j₀ := by
          simpa [vcol] using congrFun hvc_eq i₀
        by_contra hne_entry
        have hflip_entry : A' r₀ c₀ = -(s₁ * s₂ * H i₀ j₀) := by
          have h1 := hA'pm r₀ c₀
          have h2 := pmOne_mul (pmOne_mul hs1_pm hs2_pm) (hHpm i₀ j₀)
          rw [hA'_fi0_c0, ← mul_assoc] at hne_entry
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
        let N : Matrix (Fin m) (Fin (m + 1)) ℤ :=
          A'.submatrix (Function.update f' i₀ r₀) (Fin.cases c₀ g')
        have hN_TE : N.IsTotallyEquimodular := hA'TE.submatrix _ _
        have hvanN : ∀ (p : Fin (m + 1) → Fin m) (q : Fin (m + 1) → Fin (m + 1)),
            (∀ i, p i ∈ Finset.univ) → (∀ j, q j ∈ Finset.univ) → (N.submatrix p q).det = 0 := by
          intro p q _ _
          have hni : ¬ Function.Injective p := fun hp ↦ by
            have := Fintype.card_le_of_injective p hp; simp at this
          rw [Function.Injective] at hni; push Not at hni; obtain ⟨a, b, hpab, hab⟩ := hni
          exact det_zero_of_row_eq hab (funext fun c ↦ by simp [hpab])
        let N₁ := N.submatrix id Fin.succ
        let N₂ := N.submatrix id (Function.update Fin.succ j₀ 0)
        have hN1_eq : N₁ = H.updateRow i₀ (s₁ • H i₀) := by
          ext i j
          by_cases hi : i = i₀
          · subst hi
            have := congrFun hv_eq j
            simpa [N₁, N, v, Matrix.updateRow_apply] using this
          · have := congrFun (congrFun hA'sub i) j
            simpa [N₁, N, Matrix.updateRow_apply, hi] using this
        have hN1_na : N₁.det.natAbs = H.det.natAbs := by
          rw [hN1_eq, det_updateRow_smul, updateRow_eq_self, Int.natAbs_mul]
          rcases hs1_pm with hs | hs <;> simp [hs]
        let Hflip : Matrix (Fin m) (Fin m) ℤ :=
          H.updateRow i₀ (H i₀ - (2 * H i₀ j₀) • Pi.single j₀ 1)
        have hN2_sp : ∀ i j, N₂ i j = (if i = i₀ then s₁ else 1) * Hflip i j *
            (if j = j₀ then s₂ else 1) := fun i j ↦ by
          by_cases hi : i = i₀ <;> by_cases hj : j = j₀
          · subst hi; subst hj
            simp only [N₂, N, Hflip, submatrix_apply, id_eq, Function.update_self, Fin.cases_zero,
              Matrix.updateRow_self, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
              ↓reduceIte, hflip_entry]
            ring
          · subst hi
            have := congrFun hv_eq j
            simp only [N₂, N, Hflip, submatrix_apply, id_eq, Function.update_self,
              Function.update_of_ne hj, Fin.cases_succ, Matrix.updateRow_self, Pi.sub_apply,
              Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hj, mul_zero, sub_zero, ↓reduceIte,
              hj, mul_one]
            simpa [v] using this
          · subst hj
            have := congrFun hvc_eq i
            simp only [N₂, N, Hflip, submatrix_apply, id_eq, Function.update_of_ne hi,
              Function.update_self, Fin.cases_zero, Matrix.updateRow_ne hi, hi, ↓reduceIte, one_mul]
            rw [mul_comm]; simpa [vcol] using this
          · have := congrFun (congrFun hA'sub i) j
            simp only [N₂, N, Hflip, submatrix_apply, id_eq, Function.update_of_ne hi,
              Function.update_of_ne hj, Fin.cases_succ, Matrix.updateRow_ne hi, hi, hj, ↓reduceIte,
              one_mul, mul_one]
            simpa using this
        have hN2_na : N₂.det.natAbs = Hflip.det.natAbs := by
          have h := det_submatrix_natAbs_of_signedPerm (A := N₂) (B := Hflip)
            (er := .refl _) (ec := .refl _)
            (fun i ↦ by by_cases hi : i = i₀ <;> simp [hi, hs1_pm])
            (fun j ↦ by by_cases hj : j = j₀ <;> simp [hj, hs2_pm])
            hN2_sp id id
          simpa using h
        have hflip_det := det_updateRow_of_mul_eq_four hHW i₀
          (H i₀ - (2 * H i₀ j₀) • Pi.single j₀ 1)
        have hval_dot : ((H i₀ - (2 * H i₀ j₀) • Pi.single j₀ 1) ᵥ* W) i₀ =
            4 - 2 * H i₀ j₀ * W j₀ i₀ := by
          have hHiW : (H i₀ ᵥ* W) i₀ = 4 := by
            have := congrFun (congrFun hHW i₀) i₀
            simpa [Matrix.mul_apply, vecMul, dotProduct] using this
          have hsub_v : (H i₀ - (2 * H i₀ j₀) • Pi.single j₀ 1) ᵥ* W =
              (H i₀ ᵥ* W) - (2 * H i₀ j₀) • ((Pi.single j₀ 1 : Fin m → ℤ) ᵥ* W) := by
            rw [sub_vecMul, smul_vecMul]
          have hsingW : ((Pi.single j₀ 1 : Fin m → ℤ) ᵥ* W) i₀ = W j₀ i₀ := by
            simp only [vecMul, dotProduct]
            rw [Finset.sum_eq_single j₀ (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx]) (by simp)]
            simp
          rw [hsub_v, Pi.sub_apply, hHiW, Pi.smul_apply, smul_eq_mul, hsingW, mul_assoc]
        rw [hval_dot] at hflip_det
        have hcoeff_na : (4 - 2 * H i₀ j₀ * W j₀ i₀).natAbs = 2 ∨
            (4 - 2 * H i₀ j₀ * W j₀ i₀).natAbs = 6 := by
          rcases hHpm i₀ j₀ with h1 | h1 <;> rcases hWpm j₀ i₀ with h2 | h2 <;> simp [h1, h2]
        have h4na : 4 * N₂.det.natAbs = (4 - 2 * H i₀ j₀ * W j₀ i₀).natAbs * H.det.natAbs := by
          rw [hN2_na]; have h := congrArg Int.natAbs hflip_det
          rw [Int.natAbs_mul, Int.natAbs_mul] at h
          exact h
        have hN2_ne : N₂.det ≠ 0 := fun h0 ↦ by
          rw [h0, Int.natAbs_zero, mul_zero] at h4na
          rcases hcoeff_na with h | h <;> rw [h] at h4na <;>
            exact hHne (Int.natAbs_eq_zero.mp (by omega))
        have hN1_ne : N₁.det ≠ 0 := fun h0 ↦
          hHne (Int.natAbs_eq_zero.mp (by rw [← hN1_na, h0, Int.natAbs_zero]))
        have hte_eq : N₁.det.natAbs = N₂.det.natAbs :=
          hN_TE m Finset.univ Finset.univ hvanN _ _ _ _
            (fun _ ↦ Finset.mem_univ _) (fun _ ↦ Finset.mem_univ _)
            (fun _ ↦ Finset.mem_univ _) (fun _ ↦ Finset.mem_univ _) hN1_ne hN2_ne
        rw [hN1_na] at hte_eq
        have hHpos : 0 < H.det.natAbs := Int.natAbs_pos.mpr hHne
        rcases hcoeff_na with h | h <;> rw [h, ← hte_eq] at h4na <;> omega
    have hdet0 : A'.det = 0 := by
      let w : Fin k → ℤ := Pi.single r₀ 1 - s₁ • Pi.single (f' i₀) 1
      have hw0 : w ≠ 0 := fun h0 ↦ by
        have := congrFun h0 r₀
        simp [w, Pi.single_eq_of_ne (Ne.symm (hr₀ i₀))] at this
      have hwA : w ᵥ* A' = 0 := by
        ext c
        simp only [vecMul, dotProduct, w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        simp_rw [sub_mul]
        rw [Finset.sum_sub_distrib]
        simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, congrFun hrow_eq c, Pi.smul_apply,
          smul_eq_mul, sub_self]
      exact det_eq_zero_of_vecMul_eq_zero hw0 hwA
    exact hA'det hdet0
  let eR : Fin m ≃ Fin k := Equiv.ofBijective f' ⟨hf'_inj, hf'_surj⟩
  have hmk : m = k := by simpa using Fintype.card_congr eR
  let eC : Fin m ≃ Fin k := Equiv.ofBijective g'
    ((Fintype.bijective_iff_injective_and_card g').mpr ⟨hg'_inj, by simp [hmk]⟩)
  have hA'H : A'.IsSignedPermEquiv H :=
    ⟨eR.symm, eC.symm, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ Or.inl rfl, fun _ ↦ Or.inl rfl, fun r c ↦ by
      have h1 : f' (eR.symm r) = r := eR.apply_symm_apply r
      have h2 : g' (eC.symm c) = c := eC.apply_symm_apply c
      have h3 := congrFun (congrFun hA'sub (eR.symm r)) (eC.symm c)
      simpa [h1, h2] using h3⟩
  exact hA'sp.symm.trans hA'H

private def invH4 : Matrix (Fin 4) (Fin 4) ℤ := thickInterlaceFourᵀ

private def invH6 : Matrix (Fin 6) (Fin 6) ℤ :=
  of fun i j ↦ Fin.cases (Fin.cases (-1) (fun _ ↦ 1) j)
    (fun i' ↦ Fin.cases 1 (fun j' ↦ if ((j'.val + 5 - i'.val) % 5) % 2 = 0 then -1 else 1) j) i

private lemma thickInterlaceFour_mul_invH4 :
    thickInterlaceFour * invH4 = (4 : ℤ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma thickInterlaceSix_mul_invH6 :
    thickInterlaceSix * invH6 = (4 : ℤ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma invH4_isPMOne : invH4.IsPMOneMatrix := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> decide

private lemma invH6_isPMOne : invH6.IsPMOneMatrix := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> decide

/-- If a nonsingular totally equimodular `{-1, 1}`-matrix contains a submatrix signed-permutation
equivalent to `H_4` or `H_6`, then the entire matrix is signed-permutation equivalent to `H_4` or
`H_6`. -/
theorem isSignedPermEquiv_H4_or_H6_of_submatrix {k d : ℕ}
    {A : Matrix (Fin k) (Fin k) ℤ} (hA : A.IsTotallyEquimodular) (hdet : A.det ≠ 0)
    (hpm : A.IsPMOneMatrix) {f g : Fin d → Fin k}
    (hsub : (A.submatrix f g).IsSignedPermEquiv thickInterlaceFour ∨
      (A.submatrix f g).IsSignedPermEquiv thickInterlaceSix) :
    A.IsSignedPermEquiv thickInterlaceFour ∨ A.IsSignedPermEquiv thickInterlaceSix := by
  rcases hsub with h4 | h6
  · exact Or.inl (isSignedPermEquiv_of_submatrix_mul_eq_four (by decide)
      isFullThickTeInterlace_thickInterlaceFour.1 invH4_isPMOne thickInterlaceFour_mul_invH4
      hA hdet hpm h4)
  · exact Or.inr (isSignedPermEquiv_of_submatrix_mul_eq_four (by decide)
      isFullThickTeInterlace_thickInterlaceSix.1 invH6_isPMOne thickInterlaceSix_mul_invH6
      hA hdet hpm h6)

/-! ### Part 3: Mod-4 sublattice transfer and triangulations for `H_4` and `H_6` -/

private lemma hasRegularUnimodularHilbertTriangulation_of_modFour_H {d : ℕ}
    {H W : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ}
    (hHpm : H.IsPMOneMatrix) (hWpm : W.IsPMOneMatrix) (hHW : H * W = (4 : ℤ) • 1)
    (hHcol : ∀ j, (4 : ℤ) ∣ (∑ i, H i j) - ((d + 1 : ℕ) : ℤ))
    (hWrow : ∀ k, (4 : ℤ) ∣ ∑ i, W k i)
    (sr : Fin (d + 1) → ℤ) (hsr : ∀ i, sr i = 1 ∨ sr i = -1)
    (hmodel : ∀ p : ℕ, p = 0 ∨ p = 1 →
      ∃ T : Finset (Finset (Fin (d + 1) → ℤ)),
        (∀ σ ∈ T, (σ : Set (Fin (d + 1) → ℤ)) ⊆
          (modFourLattice d p : Set (Fin (d + 1) → ℤ))) ∧
        (∀ σ ∈ T, ∀ v ∈ σ, v ≠ 0 ∧ (fun i ↦ (v i : ℝ)) ∈ nonnegOrthant (d + 1) ∧
          ∀ u ∈ modFourLattice d p, ∀ w ∈ modFourLattice d p,
            (fun i ↦ (u i : ℝ)) ∈ nonnegOrthant (d + 1) →
            (fun i ↦ (w i : ℝ)) ∈ nonnegOrthant (d + 1) →
            v = u + w → u = 0 ∨ w = 0) ∧
        (∀ σ ∈ T, LinearIndependent ℝ (fun v : σ ↦ fun i ↦ (v.1 i : ℝ))) ∧
        (∀ σ ∈ T,
          (Submodule.span ℤ (σ : Set (Fin (d + 1) → ℤ)) : Set (Fin (d + 1) → ℤ)) =
            (modFourLattice d p : Set (Fin (d + 1) → ℤ))) ∧
        ((⋃ σ ∈ T, finsetCone σ) = nonnegOrthant (d + 1)) ∧
        (∃ ω : (Fin (d + 1) → ℤ) → ℝ, ∀ σ ∈ T,
          ∃ l : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ,
            (∀ v ∈ σ, l (fun i ↦ (v i : ℝ)) = ω v) ∧
            (∀ τ ∈ T, ∀ v ∈ τ, v ∉ σ → l (fun i ↦ (v i : ℝ)) < ω v))) :
    HasRegularUnimodularHilbertTriangulation (diagonal sr * H).rowCone := by
  classical
  obtain ⟨hHne, _, hWH⟩ := mul_comm_of_mul_eq_four hHW
  let A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ := diagonal sr * H
  let B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ := W * diagonal sr
  have hdiag_sq : diagonal sr * diagonal sr = (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) := by
    rw [diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp [pmOne_sq (hsr i)]
    · simp [hij]
  have hAB : A * B = (4 : ℤ) • 1 := by
    calc A * B = diagonal sr * (H * W) * diagonal sr := by simp [A, B, Matrix.mul_assoc]
      _ = (4 : ℤ) • (diagonal sr * diagonal sr) := by
          rw [hHW, Matrix.mul_smul, mul_one, Matrix.smul_mul]
      _ = (4 : ℤ) • 1 := by rw [hdiag_sq]
  have hBA : B * A = (4 : ℤ) • 1 := by
    calc B * A = W * (diagonal sr * diagonal sr) * H := by
          dsimp only [A, B]; simp only [Matrix.mul_assoc]
      _ = (4 : ℤ) • 1 := by rw [hdiag_sq, mul_one, hWH]
  let negSet : Finset (Fin (d + 1)) := Finset.univ.filter (fun i ↦ sr i = -1)
  let p : ℕ := negSet.card % 2
  have hp01 : p = 0 ∨ p = 1 := Nat.mod_two_eq_zero_or_one negSet.card
  obtain ⟨T, hSubL, hHilb, hLi, hSpan, hCover, hReg⟩ := hmodel p hp01
  let AR : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := A.map (Int.cast : ℤ → ℝ)
  let BR : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := B.map (Int.cast : ℤ → ℝ)
  have hABR : AR * BR = (4 : ℝ) • 1 := by
    ext i j; have h := congrFun (congrFun hAB i) j
    simp only [AR, BR, Matrix.mul_apply, map_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at h ⊢
    exact_mod_cast h
  let Φ : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) :=
    { toFun := fun y ↦ ((4 : ℝ)⁻¹) • (y ᵥ* AR)
      map_add' := fun x y ↦ by rw [add_vecMul, smul_add]
      map_smul' := fun r x ↦ by simp only [RingHom.id_apply]; rw [smul_vecMul, smul_comm] }
  let Ψ : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) :=
    { toFun := fun x ↦ x ᵥ* BR
      map_add' := fun x y ↦ add_vecMul _ x y
      map_smul' := fun r x ↦ by simp [smul_vecMul] }
  have hΨΦ : ∀ y, Ψ (Φ y) = y := fun y ↦ by
    change (((4 : ℝ)⁻¹) • (y ᵥ* AR)) ᵥ* BR = y
    rw [smul_vecMul, vecMul_vecMul, hABR, vecMul_smul, vecMul_one, smul_smul]
    norm_num
  have hΦ_cone : Φ '' nonnegOrthant (d + 1) = A.rowCone := by
    ext x; simp only [Set.mem_image, mem_nonnegOrthant_iff, mem_rowCone_iff]
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨fun i ↦ c i / 4, fun i ↦ div_nonneg (hc i) (by norm_num), ?_⟩
      ext j
      simp only [Φ, AR, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, vecMul,
        dotProduct, map_apply, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    · rintro ⟨c, hc, rfl⟩
      refine ⟨fun i ↦ 4 * c i, fun i ↦ mul_nonneg (by norm_num) (hc i), ?_⟩
      ext j
      simp only [Φ, AR, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, vecMul,
        dotProduct, map_apply, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hdiv4 : ∀ y ∈ modFourLattice d p, ∀ j : Fin (d + 1), (4 : ℤ) ∣ (y ᵥ* A) j := by
    intro y hy j
    obtain ⟨hpar, hsum4⟩ := mem_modFourLattice_iff.mp hy
    have hAij : ∀ i, A i j = sr i * H i j := fun i ↦ by
      simp [A, Matrix.mul_apply, diagonal_apply]
    have h1 : ∀ i, (4 : ℤ) ∣ (y i - y 0) * (A i j - 1) := fun i ↦ by
      obtain ⟨q, hq⟩ := hpar i
      have hApm : A i j = 1 ∨ A i j = -1 := hAij i ▸ pmOne_mul (hsr i) (hHpm i j)
      rcases hApm with h | h <;> rw [hq, h]
      · exact ⟨0, by ring⟩
      · exact ⟨-q, by ring⟩
    have hsum_diff : (4 : ℤ) ∣ ∑ i : Fin (d + 1), (y i - y 0) * (A i j - 1) :=
      Finset.dvd_sum fun i _ ↦ h1 i
    have hsr_H : (4 : ℤ) ∣ (∑ i : Fin (d + 1), A i j) - (∑ i : Fin (d + 1), H i j) +
        2 * (negSet.card : ℤ) := by
      have hpt : ∀ i : Fin (d + 1),
          A i j - H i j = if sr i = -1 then -2 * H i j else 0 := fun i ↦ by
        rw [hAij i]; rcases hsr i with h | h <;> simp [h]; ring
      have hsum1 : (∑ i : Fin (d + 1), A i j) - (∑ i : Fin (d + 1), H i j) +
          2 * (negSet.card : ℤ) = ∑ i ∈ negSet, (2 - 2 * H i j) := by
        rw [← Finset.sum_sub_distrib]
        simp_rw [hpt]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul]
        change (∑ i ∈ negSet, -2 * H i j) + 2 * (negSet.card : ℤ) =
          (negSet.card : ℤ) * 2 - ∑ i ∈ negSet, 2 * H i j
        have hneg : ∑ i ∈ negSet, -2 * H i j = -∑ i ∈ negSet, 2 * H i j := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hneg]; ring
      rw [hsum1]
      exact Finset.dvd_sum fun i _ ↦ by
        rcases hHpm i j with h | h <;> simp [h]
    have hpar_p : (4 : ℤ) ∣ 2 * ((negSet.card : ℤ) + (p : ℤ)) := by
      have hmod : (2 : ℤ) ∣ (negSet.card : ℤ) + (p : ℤ) := by
        have : 2 ∣ negSet.card + p := by dsimp only [p]; omega
        exact_mod_cast this
      obtain ⟨k, hk⟩ := hmod
      exact ⟨k, by linarith⟩
    have hident : (y ᵥ* A) j =
        (∑ i : Fin (d + 1), (y i - y 0) * (A i j - 1)) +
        ((∑ i : Fin (d + 1), y i) + 2 * (p : ℤ) * y 0) +
        y 0 * ((∑ i : Fin (d + 1), A i j) - (∑ i : Fin (d + 1), H i j) + 2 * (negSet.card : ℤ)) +
        y 0 * ((∑ i : Fin (d + 1), H i j) - ((d + 1 : ℕ) : ℤ)) -
        y 0 * (2 * ((negSet.card : ℤ) + (p : ℤ))) := by
      simp only [vecMul, dotProduct]
      have hexp : ∑ i : Fin (d + 1), (y i - y 0) * (A i j - 1) =
          (∑ i : Fin (d + 1), y i * A i j) - (∑ i : Fin (d + 1), y i) -
            y 0 * (∑ i : Fin (d + 1), A i j) + ((d + 1 : ℕ) : ℤ) * y 0 := by
        have hpt : ∀ i : Fin (d + 1),
            (y i - y 0) * (A i j - 1) = y i * A i j - y i - y 0 * A i j + y 0 := fun i ↦ by ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hexp]; ring
    rw [hident]
    exact dvd_sub (dvd_add (dvd_add (dvd_add hsum_diff hsum4) (dvd_mul_of_dvd_right hsr_H _))
      (dvd_mul_of_dvd_right (hHcol j) _)) (dvd_mul_of_dvd_right hpar_p _)
  let ΦZ : (Fin (d + 1) → ℤ) → (Fin (d + 1) → ℤ) := fun y j ↦ (y ᵥ* A) j / 4
  have hΦ_cast : ∀ y ∈ modFourLattice d p,
      (fun j ↦ (ΦZ y j : ℝ)) = Φ (fun i ↦ (y i : ℝ)) := fun y hy ↦ by
    ext j
    have hmul : (4 : ℤ) * ΦZ y j = (y ᵥ* A) j := Int.mul_ediv_cancel' (hdiv4 y hy j)
    have hmulR : (4 : ℝ) * (ΦZ y j : ℝ) = ((y ᵥ* A) j : ℝ) := by exact_mod_cast hmul
    have hvec : ((y ᵥ* A) j : ℝ) = ((fun i ↦ (y i : ℝ)) ᵥ* AR) j := by
      simp [AR, vecMul, dotProduct]
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, ← hvec]
    linarith
  have hsat : saturatedSublattice A.rowCone = Set.univ := by
    ext z
    simp only [mem_saturatedSublattice_iff, Set.mem_univ, iff_true]
    have hspan_top : Submodule.span ℝ A.rowCone = ⊤ := by
      refine eq_top_iff.mpr fun x _ ↦ ?_
      let c : Fin (d + 1) → ℝ := ((4 : ℝ)⁻¹) • (x ᵥ* BR)
      have hx : x = ∑ i : Fin (d + 1), c i • fun j ↦ (A i j : ℝ) := by
        have hBAR : BR * AR = (4 : ℝ) • 1 := by
          ext i j; have h := congrFun (congrFun hBA i) j
          simp only [AR, BR, Matrix.mul_apply, map_apply, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul] at h ⊢
          exact_mod_cast h
        have h1 : c ᵥ* AR = x := by
          simp only [c, smul_vecMul, vecMul_vecMul, hBAR, vecMul_smul, vecMul_one, smul_smul]
          norm_num
        ext j; have hj := congrFun h1 j
        simpa [AR, vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj.symm
      rw [hx]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ (c i) (Submodule.subset_span (row_mem_rowCone A i))
    rw [hspan_top]; trivial
  have hΦ_lat : ΦZ '' (modFourLattice d p : Set (Fin (d + 1) → ℤ)) =
      saturatedSublattice A.rowCone := by
    rw [hsat]
    ext z; simp only [Set.mem_image, SetLike.mem_coe, Set.mem_univ, iff_true]
    let y : Fin (d + 1) → ℤ := z ᵥ* B
    have hy_mem : y ∈ modFourLattice d p := by
      let x : Fin (d + 1) → ℤ := z ᵥ* W
      have hy_eq : ∀ i, y i = x i * sr i := fun i ↦ by
        simp [y, x, B, vecMul, dotProduct, Matrix.mul_apply, diagonal_apply, mul_assoc,
          Finset.sum_mul]
      have hx_par : ∀ i, (2 : ℤ) ∣ x i - x 0 := fun i ↦ by
        have hdiff : x i - x 0 = ∑ k : Fin (d + 1), z k * (W k i - W k 0) := by
          simp only [x, vecMul, dotProduct, ← Finset.sum_sub_distrib, mul_sub]
        rw [hdiff]
        exact Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_right (by
          rcases hWpm k i with h1 | h1 <;> rcases hWpm k 0 with h2 | h2 <;> simp [h1, h2]) _
      have hy_par : ∀ i, (2 : ℤ) ∣ y i - y 0 := fun i ↦ by
        have h1 : (2 : ℤ) ∣ y i - x i := by
          rw [hy_eq i]; rcases hsr i with h | h
          · simp [h]
          · rw [h]; exact ⟨-x i, by ring⟩
        have h2 : (2 : ℤ) ∣ y 0 - x 0 := by
          rw [hy_eq 0]; rcases hsr 0 with h | h
          · simp [h]
          · rw [h]; exact ⟨-x 0, by ring⟩
        have hident : y i - y 0 = (y i - x i) + (x i - x 0) - (y 0 - x 0) := by ring
        rw [hident]; exact dvd_sub (dvd_add h1 (hx_par i)) h2
      have hx_sum4 : (4 : ℤ) ∣ ∑ i : Fin (d + 1), x i := by
        have hsw : ∑ i : Fin (d + 1), x i = ∑ k : Fin (d + 1), z k * ∑ i : Fin (d + 1), W k i := by
          simp only [x, vecMul, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
        rw [hsw]; exact Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_right (hWrow k) _
      have hy_sum4 : (4 : ℤ) ∣ (∑ i : Fin (d + 1), y i) + 2 * (p : ℤ) * y 0 := by
        have hdiff_yx : ∑ i : Fin (d + 1), y i - ∑ i : Fin (d + 1), x i =
            -2 * ∑ i ∈ negSet, x i := by
          rw [← Finset.sum_sub_distrib]
          have hpt : ∀ i, y i - x i = if sr i = -1 then -2 * x i else 0 := fun i ↦ by
            rw [hy_eq i]; rcases hsr i with h | h <;> simp [h]; ring
          simp_rw [hpt]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
        have hneg_mod : (4 : ℤ) ∣ -2 * ∑ i ∈ negSet, (x i - x 0) := by
          have h2 : (2 : ℤ) ∣ ∑ i ∈ negSet, (x i - x 0) :=
            Finset.dvd_sum fun i _ ↦ hx_par i
          obtain ⟨q, hq⟩ := h2; exact ⟨-q, by linarith⟩
        have hpar_p : (4 : ℤ) ∣ 2 * ((p : ℤ) - (negSet.card : ℤ)) := by
          have h2 : (2 : ℤ) ∣ (p : ℤ) - (negSet.card : ℤ) := by
            have hmod : (negSet.card : ℤ) % 2 = (p : ℤ) := by
              dsimp only [p]; exact_mod_cast (rfl : negSet.card % 2 = negSet.card % 2)
            omega
          obtain ⟨q, hq⟩ := h2; exact ⟨q, by linarith⟩
        have hy0_x0 : (4 : ℤ) ∣ 2 * (p : ℤ) * (y 0 - x 0) := by
          have h2 : (2 : ℤ) ∣ y 0 - x 0 := by
            rw [hy_eq 0]; rcases hsr 0 with h | h
            · simp [h]
            · rw [h]; exact ⟨-x 0, by ring⟩
          obtain ⟨q, hq⟩ := h2; exact ⟨(p : ℤ) * q, by rw [hq]; ring⟩
        have hident : (∑ i : Fin (d + 1), y i) + 2 * (p : ℤ) * y 0 =
            (∑ i : Fin (d + 1), x i) + (-2 * ∑ i ∈ negSet, (x i - x 0)) +
            2 * (p : ℤ) * (y 0 - x 0) + x 0 * (2 * ((p : ℤ) - (negSet.card : ℤ))) := by
          have hs : ∑ i ∈ negSet, (x i - x 0) =
              (∑ i ∈ negSet, x i) - (negSet.card : ℤ) * x 0 := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          linarith
        rw [hident]
        exact dvd_add (dvd_add (dvd_add hx_sum4 hneg_mod) hy0_x0)
          (dvd_mul_of_dvd_right hpar_p _)
      exact mem_modFourLattice_iff.mpr ⟨hy_par, hy_sum4⟩
    refine ⟨y, hy_mem, ?_⟩
    have hyA : y ᵥ* A = (4 : ℤ) • z := by
      simp only [y, vecMul_vecMul, hBA, vecMul_smul, vecMul_one]
    ext j
    simp only [ΦZ, hyA, Pi.smul_apply, smul_eq_mul]
    exact Int.mul_ediv_cancel_left (z j) (by decide)
  exact hasRegularUnimodularHilbertTriangulation_of_sublattice_transfer
    (L := modFourLattice d p) Φ Ψ hΨΦ ΦZ hΦ_cast hΦ_cone hΦ_lat T
    hSubL hHilb hLi hSpan hCover hReg

/-- Every square matrix signed-permutation equivalent to `thickInterlaceFour` (`H_4`) or
`thickInterlaceSix` (`H_6`) has a row cone admitting a regular unimodular Hilbert triangulation. -/
theorem hasRegularUnimodularHilbertTriangulation_of_signedPerm_H4_or_H6 {k : ℕ}
    {A : Matrix (Fin k) (Fin k) ℤ}
    (hA : A.IsSignedPermEquiv thickInterlaceFour ∨ A.IsSignedPermEquiv thickInterlaceSix) :
    HasRegularUnimodularHilbertTriangulation A.rowCone := by
  have hreduce : ∀ {d : ℕ} {H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ},
      H.det ≠ 0 → A.IsSignedPermEquiv H →
      (∀ sr : Fin (d + 1) → ℤ, (∀ i, sr i = 1 ∨ sr i = -1) →
        HasRegularUnimodularHilbertTriangulation (diagonal sr * H).rowCone) →
      HasRegularUnimodularHilbertTriangulation A.rowCone := by
    intro d H hHdet hsp hdiag
    rcases hsp with ⟨er, ec, sr, sc, hsr, hsc, hab⟩
    have hkd : k = d + 1 := by simpa using Fintype.card_congr er
    subst hkd
    let sr' : Fin (d + 1) → ℤ := fun i ↦ sr (er.symm i)
    have hsr' : ∀ i, sr' i = 1 ∨ sr' i = -1 := fun i ↦ hsr (er.symm i)
    let B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ := diagonal sr' * H
    let B₁ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ := B.submatrix er id
    have hBdet : B.det ≠ 0 := by
      rw [det_mul, det_diagonal]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_) hHdet
      rcases hsr' i with h | h <;> simp [h]
    have hB₁det : B₁.det ≠ 0 := by
      have hn := det_submatrix_natAbs_of_equiv B er (.refl _)
      have hB₁eq : B₁ = B.submatrix er (Equiv.refl _) := rfl
      intro h0; rw [hB₁eq] at h0
      exact hBdet (Int.natAbs_eq_zero.mp (by rw [← hn, h0, Int.natAbs_zero]))
    have hAB₁ : ∀ i j, A i j = B₁ i (ec j) * sc j := fun i j ↦ by
      simp only [B₁, B, sr', submatrix_apply, id_eq, Matrix.mul_apply, diagonal_apply, ite_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Equiv.symm_apply_apply, hab i j]
    refine hasRegularUnimodularHilbertTriangulation_colSignedPerm ec sc hsc hAB₁ hB₁det ?_
    rw [rowCone_submatrix_row_equiv B er]
    exact hdiag sr' hsr'
  rcases hA with h4 | h6
  · refine hreduce (mul_comm_of_mul_eq_four thickInterlaceFour_mul_invH4).1 h4 fun sr hsr ↦ ?_
    refine hasRegularUnimodularHilbertTriangulation_of_modFour_H
      isFullThickTeInterlace_thickInterlaceFour.1 invH4_isPMOne thickInterlaceFour_mul_invH4
      (fun j ↦ by fin_cases j <;> decide) (fun k ↦ by fin_cases k <;> decide) sr hsr ?_
    rintro p (rfl | rfl)
    · exact conedStaircase_spec (m := 2) (p := 0) (by decide) (by decide)
    · exact PaperLib.Matrix.modFour_odd4_spec
  · refine hreduce (mul_comm_of_mul_eq_four thickInterlaceSix_mul_invH6).1 h6 fun sr hsr ↦ ?_
    refine hasRegularUnimodularHilbertTriangulation_of_modFour_H
      isFullThickTeInterlace_thickInterlaceSix.1 invH6_isPMOne thickInterlaceSix_mul_invH6
      (fun j ↦ by fin_cases j <;> decide) (fun k ↦ by fin_cases k <;> decide) sr hsr ?_
    rintro p (rfl | rfl)
    · exact PaperLib.Matrix.modFour_even6_spec
    · exact conedStaircase_spec (m := 4) (p := 1) (by decide) (by decide)

end Matrix
