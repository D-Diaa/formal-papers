module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.DoubleFlagCriterion
public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.TypeAModel

import Mathlib.LinearAlgebra.Matrix.MvPolynomial

/-!
# Cross-Ratio Obstruction for Non-Maximal Type `A_l` Parabolics

This module establishes the cross-ratio rational-invariant obstruction for non-maximal parabolics
in type `A_l`: over an algebraically closed field `K` of characteristic `0`, any proper parabolic
subset `J` omitting at least two simple roots is not Lie-spherical for the symmetric double flag.

## Main declarations

- `not_isLieSphericalDoubleFlag_A_pair`: for any two distinct simple roots `i < j` of `A_l`, the
  parabolic subset `{i, j}ᶜ` is not Lie-spherical for the symmetric double flag.
- `not_isLieSphericalDoubleFlag_A_of_not_maximal`: any proper parabolic subset `J` of `A_l`
  omitting at least two simple roots is not Lie-spherical for the symmetric double flag.
- `not_isLieSphericalDoubleFlag_A2_empty`: concrete type `A₂` witness showing that `J = ∅` (the
  Borel subgroup of `SL₃`) is not Lie-spherical for the symmetric double flag over any
  algebraically closed field `K` of characteristic `0`.
-/

public section

open scoped Matrix

namespace TauCeti.DynkinType

universe u

section CrossRatioHelpers

private def blockMatA {R : Type*} [Zero R] [One R] {n : ℕ} (a b : ℕ)
    (X Y : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun r c ↦
    if h1 : c.1 < a then X r c
    else if h2 : c.1 < a + b then Y r ⟨c.1 - a, by omega⟩
    else if r.1 = c.1 - (a + b) then 1 else 0

private theorem blockMatA_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) {n : ℕ}
    (a b : ℕ) (X Y : Matrix (Fin n) (Fin n) R) :
    (blockMatA a b X Y).map f = blockMatA a b (X.map f) (Y.map f) := by
  ext r c; simp only [Matrix.map_apply, blockMatA, Matrix.of_apply]; split_ifs <;> simp

private def leadSubA {R : Type*} {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun r c ↦ M ⟨r.1, by omega⟩ ⟨c.1, by omega⟩

private theorem mul_single_one_apply {R : Type*} [Semiring R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (p q r c : Fin n) :
    (M * Matrix.single p q (1 : R)) r c = if q = c then M r p else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single p]
  · simp only [Matrix.single_apply, true_and, mul_ite, mul_one, mul_zero]
  · intro k _ hk; simp only [Matrix.single_apply, eq_false hk.symm, false_and, ↓reduceIte, mul_zero]
  · intro h; exact (h (Finset.mem_univ p)).elim

private theorem det_eq_sign_mul_prod_of_perm_upper {K : Type u} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (σ : Equiv.Perm (Fin n))
    (htri : (M.submatrix id σ).IsUpperTriangular) :
    M.det = (Equiv.Perm.sign σ : K) * ∏ r : Fin n, M r (σ r) := by
  have hp := Matrix.det_permute' σ M
  have hsq : ((Equiv.Perm.sign σ : K) * (Equiv.Perm.sign σ : K)) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  calc M.det = ((Equiv.Perm.sign σ : K) * (Equiv.Perm.sign σ : K)) * M.det := by rw [hsq, one_mul]
    _ = (Equiv.Perm.sign σ : K) * (M.submatrix id σ).det := by rw [mul_assoc, hp]
    _ = (Equiv.Perm.sign σ : K) * ∏ r : Fin n, M r (σ r) := by
        rw [Matrix.det_of_isUpperTriangular htri]; rfl

private theorem det_blockMatA_transform {K : Type u} [Field K] {n : ℕ} {a b : ℕ}
    (hab : a + b ≤ n) (B P0 P1 X Y : Matrix (Fin n) (Fin n) K)
    (hB : ∀ r s : Fin n, s < r → B r s = 0)
    (hP0 : ∀ r s : Fin n, s.1 < a → a ≤ r.1 → P0 r s = 0)
    (hP1 : ∀ r s : Fin n, s.1 < b → b ≤ r.1 → P1 r s = 0) :
    B.det * (blockMatA a b X Y).det *
        (leadSubA a (by omega) P0).det * (leadSubA b (by omega) P1).det =
      (blockMatA a b (B * X * P0) (B * Y * P1)).det *
        ∏ k : Fin (n - (a + b)), B ⟨k.1, by omega⟩ ⟨k.1, by omega⟩ := by
  let RL : Matrix (Fin n) (Fin n) K := Matrix.of fun r c ↦
    if h1 : r.1 < a ∧ c.1 < a then P0 r c
    else if h2 : a ≤ r.1 ∧ r.1 < a + b ∧ a ≤ c.1 ∧ c.1 < a + b then
      P1 ⟨r.1 - a, by omega⟩ ⟨c.1 - a, by omega⟩
    else if a + b ≤ r.1 ∧ a + b ≤ c.1 then (if r = c then 1 else 0)
    else 0
  let RR : Matrix (Fin n) (Fin n) K := Matrix.of fun r c ↦
    if r.1 < a + b ∧ c.1 < a + b then (if r = c then 1 else 0)
    else if h : a + b ≤ r.1 ∧ a + b ≤ c.1 then
      B ⟨r.1 - (a + b), by omega⟩ ⟨c.1 - (a + b), by omega⟩
    else 0
  have hRR_lt : ∀ {c : Fin n}, c.1 < a + b → ∀ k : Fin n, RR k c = if k = c then 1 else 0 := by
    intro c hc k; simp only [RR, Matrix.of_apply]
    by_cases hk : k.1 < a + b
    · simp only [eq_true (And.intro hk hc), ↓reduceIte]
    · simp only [eq_false (show ¬(k.1 < a + b ∧ c.1 < a + b) by omega),
        eq_false (show ¬(a + b ≤ k.1 ∧ a + b ≤ c.1) by omega),
        eq_false (show k ≠ c by intro h; subst h; omega), ↓reduceIte, ↓reduceDIte]
  have hmul : B * blockMatA a b X Y * RL = blockMatA a b (B * X * P0) (B * Y * P1) * RR := by
    ext r c; rw [Matrix.mul_apply, Matrix.mul_apply]
    by_cases hc1 : c.1 < a
    · have hRHS : (∑ k : Fin n, blockMatA a b (B * X * P0) (B * Y * P1) r k * RR k c) =
          (B * X * P0) r c := by
        simp only [hRR_lt (c := c) (by omega), mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, blockMatA, Matrix.of_apply, eq_true hc1, ↓reduceDIte]
      rw [hRHS, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k.1 < a
      · have hRL : RL k c = P0 k c := by
          simp only [RL, Matrix.of_apply, eq_true (And.intro hk hc1), ↓reduceDIte]
        rw [hRL, Matrix.mul_apply, Matrix.mul_apply]
        congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [blockMatA, Matrix.of_apply, eq_true hk, ↓reduceDIte]
      · have hRL : RL k c = 0 := by
          simp only [RL, Matrix.of_apply, eq_false (show ¬(k.1 < a ∧ c.1 < a) by omega),
            eq_false (show ¬(a ≤ k.1 ∧ k.1 < a + b ∧ a ≤ c.1 ∧ c.1 < a + b) by omega),
            eq_false (show ¬(a + b ≤ k.1 ∧ a + b ≤ c.1) by omega), ↓reduceDIte, ↓reduceIte]
        rw [hP0 k c hc1 (by omega), hRL, mul_zero, mul_zero]
    · by_cases hc2 : c.1 < a + b
      · have hRHS : (∑ k : Fin n, blockMatA a b (B * X * P0) (B * Y * P1) r k * RR k c) =
            (B * Y * P1) r ⟨c.1 - a, by omega⟩ := by
          simp only [hRR_lt hc2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte, blockMatA, Matrix.of_apply, eq_false hc1, eq_true hc2, ↓reduceDIte]
        rw [hRHS, Matrix.mul_apply]
        have hLHS : (∑ k : Fin n, (B * blockMatA a b X Y) r k * RL k c) =
            ∑ j : Fin b, (B * Y) r ⟨j.1, by omega⟩ * P1 ⟨j.1, by omega⟩ ⟨c.1 - a, by omega⟩ := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.image
            (fun j : Fin b ↦ (⟨a + j.1, by omega⟩ : Fin n)) Finset.univ))]
          · rw [Finset.sum_image (fun x _ y _ h ↦ Fin.ext (by
              have hv := congrArg (Fin.val : Fin n → ℕ) h; dsimp at hv; omega))]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hRL : RL ⟨a + j.1, by omega⟩ c = P1 ⟨j.1, by omega⟩ ⟨c.1 - a, by omega⟩ := by
              simp only [RL, Matrix.of_apply, eq_false (show ¬(a + j.1 < a ∧ c.1 < a) by omega),
                eq_true (show a ≤ a + j.1 ∧ a + j.1 < a + b ∧ a ≤ c.1 ∧ c.1 < a + b by omega),
                ↓reduceDIte]
              congr 1; exact Fin.ext (by dsimp; omega)
            rw [hRL, Matrix.mul_apply, Matrix.mul_apply]; congr 1
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            simp only [blockMatA, Matrix.of_apply, eq_false (show ¬(a + j.1 < a) by omega),
              eq_true (show a + j.1 < a + b by omega), ↓reduceDIte]
            congr 2; exact Fin.ext (by dsimp; omega)
          · intro k _ hk
            have hk_out : ¬(a ≤ k.1 ∧ k.1 < a + b) := fun ⟨hlo, hhi⟩ ↦
              hk (Finset.mem_image.mpr ⟨⟨k.1 - a, by omega⟩, Finset.mem_univ _,
                Fin.ext (by dsimp; omega)⟩)
            have hRL : RL k c = 0 := by
              simp only [RL, Matrix.of_apply, eq_false (show ¬(k.1 < a ∧ c.1 < a) by omega),
                eq_false (show ¬(a ≤ k.1 ∧ k.1 < a + b ∧ a ≤ c.1 ∧ c.1 < a + b) from
                  fun h ↦ hk_out ⟨h.1, h.2.1⟩),
                eq_false (show ¬(a + b ≤ k.1 ∧ a + b ≤ c.1) by omega), ↓reduceDIte, ↓reduceIte]
            rw [hRL, mul_zero]
        rw [hLHS]; symm
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.image
          (fun j : Fin b ↦ (⟨j.1, by omega⟩ : Fin n)) Finset.univ))]
        · exact Finset.sum_image (fun (x : Fin b) _ (y : Fin b) _ h ↦
            Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
        · intro k _ hk
          have hkb : b ≤ k.1 := by
            by_contra hlt
            exact hk (Finset.mem_image.mpr ⟨⟨k.1, by omega⟩, Finset.mem_univ _, rfl⟩)
          rw [hP1 k ⟨c.1 - a, by omega⟩ (by dsimp; omega) hkb, mul_zero]
      · have hRL : ∀ k : Fin n, RL k c = if k = c then 1 else 0 := fun k ↦ by
          simp only [RL, Matrix.of_apply, eq_false (show ¬(k.1 < a ∧ c.1 < a) by omega),
            eq_false (show ¬(a ≤ k.1 ∧ k.1 < a + b ∧ a ≤ c.1 ∧ c.1 < a + b) by omega), ↓reduceDIte]
          by_cases hk : a + b ≤ k.1
          · simp only [eq_true (show a + b ≤ k.1 ∧ a + b ≤ c.1 by omega), ↓reduceIte]
          · simp only [eq_false (show ¬(a + b ≤ k.1 ∧ a + b ≤ c.1) by omega),
              eq_false (show k ≠ c by intro h; subst h; omega), ↓reduceIte]
        have hLHS : (∑ k : Fin n, (B * blockMatA a b X Y) r k * RL k c) =
            B r ⟨c.1 - (a + b), by omega⟩ := by
          simp only [hRL, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte]
          rw [Matrix.mul_apply, Finset.sum_eq_single ⟨c.1 - (a + b), by omega⟩]
          · simp only [blockMatA, Matrix.of_apply, eq_false hc1, eq_false hc2, ↓reduceDIte,
              ↓reduceIte, mul_one]
          · intro t _ ht
            simp only [blockMatA, Matrix.of_apply, eq_false hc1, eq_false hc2,
              eq_false (show t.1 ≠ c.1 - (a + b) from fun h ↦ ht (Fin.ext h)), ↓reduceDIte,
              ↓reduceIte, mul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hLHS]
        have hRR_zero : ∀ k : Fin n, k.1 < a + b → RR k c = 0 := fun k hk ↦ by
          simp only [RR, Matrix.of_apply, eq_false (show ¬(k.1 < a + b ∧ c.1 < a + b) by omega),
            eq_false (show ¬(a + b ≤ k.1 ∧ a + b ≤ c.1) by omega), ↓reduceIte, ↓reduceDIte]
        by_cases hr : r.1 < n - (a + b)
        · rw [Finset.sum_eq_single ⟨r.1 + (a + b), by omega⟩]
          · have hA : blockMatA a b (B * X * P0) (B * Y * P1) r ⟨r.1 + (a + b), by omega⟩ = 1 := by
              simp only [blockMatA, Matrix.of_apply, eq_false (show ¬(r.1 + (a + b) < a) by omega),
                eq_false (show ¬(r.1 + (a + b) < a + b) by omega),
                eq_true (show r.1 = r.1 + (a + b) - (a + b) by omega), ↓reduceDIte, ↓reduceIte]
            have hR : RR ⟨r.1 + (a + b), by omega⟩ c = B r ⟨c.1 - (a + b), by omega⟩ := by
              simp only [RR, Matrix.of_apply,
                eq_false (show ¬(r.1 + (a + b) < a + b ∧ c.1 < a + b) by omega),
                eq_true (show a + b ≤ r.1 + (a + b) ∧ a + b ≤ c.1 by omega),
                ↓reduceIte, ↓reduceDIte]
              congr 1; exact Fin.ext (by dsimp; omega)
            rw [hA, hR, one_mul]
          · intro k _ hk
            by_cases hk2 : k.1 < a + b
            · rw [hRR_zero k hk2, mul_zero]
            · have hA : blockMatA a b (B * X * P0) (B * Y * P1) r k = 0 := by
                simp only [blockMatA, Matrix.of_apply, eq_false (show ¬(k.1 < a) by omega),
                  eq_false hk2, eq_false (show r.1 ≠ k.1 - (a + b) from fun h ↦
                    hk (Fin.ext (by dsimp; omega))), ↓reduceDIte, ↓reduceIte]
              rw [hA, zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [hB r ⟨c.1 - (a + b), by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))]
          symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hk2 : k.1 < a + b
          · rw [hRR_zero k hk2, mul_zero]
          · have hA : blockMatA a b (B * X * P0) (B * Y * P1) r k = 0 := by
              simp only [blockMatA, Matrix.of_apply, eq_false (show ¬(k.1 < a) by omega),
                eq_false hk2, eq_false (show r.1 ≠ k.1 - (a + b) by omega), ↓reduceDIte, ↓reduceIte]
            rw [hA, zero_mul]
  have hdet_eq := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul] at hdet_eq
  have hRL_det : RL.det = (leadSubA a (by omega) P0).det * (leadSubA b (by omega) P1).det := by
    let blk : Fin n → Fin 3 := fun i ↦ if i.1 < a then 0 else if i.1 < a + b then 1 else 2
    have htri : RL.BlockTriangular blk := fun r c hlt ↦ by
      have hne : blk r ≠ blk c := ne_of_gt hlt
      simp only [RL, Matrix.of_apply]
      have h1 : ¬(r.1 < a ∧ c.1 < a) := fun ⟨hr, hc⟩ ↦
        hne (by simp only [blk, eq_true hr, eq_true hc, ↓reduceIte])
      have h2 : ¬(a ≤ r.1 ∧ r.1 < a + b ∧ a ≤ c.1 ∧ c.1 < a + b) := fun ⟨hr1, hr2, hc1, hc2⟩ ↦
        hne (by simp only [blk, eq_false (show ¬(r.1 < a) by omega), eq_true hr2,
          eq_false (show ¬(c.1 < a) by omega), eq_true hc2, ↓reduceIte])
      have h3 : ¬(a + b ≤ r.1 ∧ a + b ≤ c.1) := fun ⟨hr, hc⟩ ↦
        hne (by simp only [blk, eq_false (show ¬(r.1 < a) by omega),
          eq_false (show ¬(r.1 < a + b) by omega), eq_false (show ¬(c.1 < a) by omega),
          eq_false (show ¬(c.1 < a + b) by omega), ↓reduceIte])
      simp only [eq_false h1, eq_false h2, eq_false h3, ↓reduceDIte, ↓reduceIte]
    rw [htri.det_fintype, Fin.prod_univ_three]
    let e0 : {i : Fin n // blk i = 0} ≃ Fin a :=
      { toFun := fun x ↦ ⟨x.1.1, by
          have hx := x.2; dsimp only [blk] at hx
          split_ifs at hx with h1 h2
          · exact h1
          · simp at hx
          · simp at hx⟩
        invFun := fun i ↦ ⟨⟨i.1, by omega⟩, by simp only [blk, eq_true i.2, ↓reduceIte]⟩
        left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
        right_inv := fun _ ↦ Fin.ext rfl }
    let e1 : {i : Fin n // blk i = 1} ≃ Fin b :=
      { toFun := fun x ↦ ⟨x.1.1 - a, by
          have hx := x.2; dsimp only [blk] at hx; split_ifs at hx <;> simp at hx; omega⟩
        invFun := fun j ↦ ⟨⟨a + j.1, by omega⟩, by
          simp only [blk, eq_false (show ¬(a + j.1 < a) by omega),
            eq_true (show a + j.1 < a + b by omega), ↓reduceIte]⟩
        left_inv := fun x ↦ Subtype.ext (Fin.ext (by
          have hx := x.2; dsimp only [blk] at hx; split_ifs at hx <;> simp at hx; dsimp; omega))
        right_inv := fun j ↦ Fin.ext (by dsimp; omega) }
    have hd0 : (RL.toSquareBlock blk 0).det = (leadSubA a (by omega) P0).det := by
      rw [← Matrix.det_submatrix_equiv_self e0.symm]; congr 1; ext i j
      simp only [Matrix.submatrix_apply, Matrix.toSquareBlock_def, e0, Equiv.coe_fn_symm_mk,
        RL, Matrix.of_apply, leadSubA, eq_true (And.intro i.2 j.2), ↓reduceDIte]
    have hd1 : (RL.toSquareBlock blk 1).det = (leadSubA b (by omega) P1).det := by
      rw [← Matrix.det_submatrix_equiv_self e1.symm]; congr 1; ext i j
      simp only [Matrix.submatrix_apply, Matrix.toSquareBlock_def, e1, Equiv.coe_fn_symm_mk,
        RL, Matrix.of_apply, leadSubA, eq_false (show ¬(a + i.1 < a ∧ a + j.1 < a) by omega),
        eq_true (show a ≤ a + i.1 ∧ a + i.1 < a + b ∧ a ≤ a + j.1 ∧ a + j.1 < a + b by omega),
        ↓reduceDIte]
      congr 1 <;> exact Fin.ext (by dsimp; omega)
    have hd2 : (RL.toSquareBlock blk 2).det = 1 := by
      have hEq : RL.toSquareBlock blk 2 = 1 := by
        ext x y
        have hx : a + b ≤ x.1.1 := by
          have h := x.2; dsimp only [blk] at h; split_ifs at h <;> simp at h; omega
        have hy : a + b ≤ y.1.1 := by
          have h := y.2; dsimp only [blk] at h; split_ifs at h <;> simp at h; omega
        simp only [Matrix.toSquareBlock_def, RL, Matrix.of_apply,
          eq_false (show ¬(x.1.1 < a ∧ y.1.1 < a) by omega),
          eq_false (show ¬(a ≤ x.1.1 ∧ x.1.1 < a + b ∧ a ≤ y.1.1 ∧ y.1.1 < a + b) by omega),
          eq_true (And.intro hx hy), ↓reduceDIte, ↓reduceIte, Matrix.one_apply, Subtype.ext_iff]
      rw [hEq, Matrix.det_one]
    rw [hd0, hd1, hd2, mul_one]
  have hRR_tri : RR.IsUpperTriangular := fun r c hlt ↦ by
    have hlt' : c.1 < r.1 := hlt
    simp only [RR, Matrix.of_apply]
    by_cases h1 : r.1 < a + b ∧ c.1 < a + b
    · simp only [eq_true h1, eq_false (show r ≠ c by intro h; subst h; omega), ↓reduceIte]
    · by_cases h2 : a + b ≤ r.1 ∧ a + b ≤ c.1
      · simp only [eq_false h1, eq_true h2, ↓reduceIte, ↓reduceDIte]
        exact hB _ _ (Fin.lt_def.mpr (by dsimp; omega))
      · simp only [eq_false h1, eq_false h2, ↓reduceIte, ↓reduceDIte]
  have hRR_det : RR.det = ∏ k : Fin (n - (a + b)), B ⟨k.1, by omega⟩ ⟨k.1, by omega⟩ := by
    rw [Matrix.det_of_isUpperTriangular hRR_tri]
    have hprod_split : (∏ i : Fin n, RR i i) =
        ∏ i ∈ Finset.image (fun k : Fin (n - (a + b)) ↦ (⟨k.1 + (a + b), by omega⟩ : Fin n))
          Finset.univ, RR i i := by
      symm; refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      have hi_lt : i.1 < a + b := by
        by_contra hge
        exact hi (Finset.mem_image.mpr ⟨⟨i.1 - (a + b), by omega⟩, Finset.mem_univ _,
          Fin.ext (by dsimp; omega)⟩)
      simp only [RR, Matrix.of_apply, eq_true (And.intro hi_lt hi_lt), ↓reduceIte]
    rw [hprod_split, Finset.prod_image (fun x _ y _ h ↦ Fin.ext (by
      have hv := congrArg (Fin.val : Fin n → ℕ) h; dsimp at hv; omega))]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp only [RR, Matrix.of_apply,
      eq_false (show ¬(k.1 + (a + b) < a + b ∧ k.1 + (a + b) < a + b) by omega),
      eq_true (show a + b ≤ k.1 + (a + b) ∧ a + b ≤ k.1 + (a + b) by omega), ↓reduceIte,
      ↓reduceDIte]
    congr 1 <;> exact Fin.ext (by dsimp; omega)
  rw [hRL_det, hRR_det] at hdet_eq
  linear_combination hdet_eq

private theorem det_blockMatA_zero_of_upper {K : Type u} [Field K] {n : ℕ} {k : ℕ} (hk : k ≤ n)
    (X : Matrix (Fin n) (Fin n) K) (ε : Fin n → K)
    (hdiag : ∀ c : Fin n, c.1 < k → X ⟨n - 1 - c.1, by omega⟩ c = ε c)
    (hbelow : ∀ r c : Fin n, c.1 < k → n - 1 - c.1 < r.1 → X r c = 0) :
    ∃ s : ℤˣ, (blockMatA k 0 X 0).det = (s : K) * ∏ c : Fin k, ε ⟨c.1, by omega⟩ := by
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun r ↦
        if h : r.1 < n - k then ⟨r.1 + k, by omega⟩ else ⟨n - 1 - r.1, by omega⟩
      invFun := fun c ↦
        if h : c.1 < k then ⟨n - 1 - c.1, by omega⟩ else ⟨c.1 - k, by omega⟩
      left_inv := fun r ↦ by
        dsimp only; by_cases h : r.1 < n - k
        · simp only [eq_true h, eq_false (show ¬(r.1 + k < k) by omega), ↓reduceDIte]
          exact Fin.ext (by dsimp; omega)
        · simp only [eq_false h, eq_true (show n - 1 - r.1 < k by omega), ↓reduceDIte]
          exact Fin.ext (by dsimp; omega)
      right_inv := fun c ↦ by
        dsimp only; by_cases h : c.1 < k
        · simp only [eq_true h, eq_false (show ¬(n - 1 - c.1 < n - k) by omega), ↓reduceDIte]
          exact Fin.ext (by dsimp; omega)
        · simp only [eq_false h, eq_true (show c.1 - k < n - k by omega), ↓reduceDIte]
          exact Fin.ext (by dsimp; omega) }
  have htri : ((blockMatA k 0 X 0).submatrix id σ).IsUpperTriangular := fun r c hlt ↦ by
    have hlt' : c.1 < r.1 := hlt
    simp only [Matrix.submatrix_apply, id_eq, blockMatA, Matrix.of_apply, σ, Equiv.coe_fn_mk]
    by_cases hc : c.1 < n - k
    · simp only [eq_true hc, eq_false (show ¬(c.1 + k < k) by omega),
        eq_false (show ¬(c.1 + k < k + 0) by omega),
        eq_false (show r.1 ≠ c.1 + k - (k + 0) by omega), ↓reduceDIte, ↓reduceIte]
    · simp only [eq_false hc, eq_true (show n - 1 - c.1 < k by omega), ↓reduceDIte]
      exact hbelow r ⟨n - 1 - c.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  refine ⟨Equiv.Perm.sign σ, (det_eq_sign_mul_prod_of_perm_upper _ σ htri).trans ?_⟩
  congr 1
  have hprod : (∏ r : Fin n, blockMatA k 0 X 0 r (σ r)) =
      ∏ r ∈ Finset.image (fun c : Fin k ↦ (⟨n - 1 - c.1, by omega⟩ : Fin n)) Finset.univ,
        blockMatA k 0 X 0 r (σ r) := by
    symm; refine Finset.prod_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
    have hr_lt : r.1 < n - k := by
      by_contra hge
      exact hr (Finset.mem_image.mpr ⟨⟨n - 1 - r.1, by omega⟩, Finset.mem_univ _,
        Fin.ext (by dsimp; omega)⟩)
    simp only [blockMatA, Matrix.of_apply, σ, Equiv.coe_fn_mk, eq_true hr_lt,
      eq_false (show ¬(r.1 + k < k) by omega), eq_false (show ¬(r.1 + k < k + 0) by omega),
      eq_true (show r.1 = r.1 + k - (k + 0) by omega), ↓reduceDIte, ↓reduceIte]
  rw [hprod, Finset.prod_image (fun x _ y _ h ↦ Fin.ext (by
    have hv := congrArg (Fin.val : Fin n → ℕ) h; dsimp at hv; omega))]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  simp only [blockMatA, Matrix.of_apply, σ, Equiv.coe_fn_mk,
    eq_false (show ¬(n - 1 - c.1 < n - k) by omega),
    eq_true (show n - 1 - (n - 1 - c.1) < k by omega), ↓reduceDIte]
  have heq : (⟨n - 1 - (n - 1 - c.1), by omega⟩ : Fin n) = ⟨c.1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [heq]; exact hdiag ⟨c.1, by omega⟩ c.2

private theorem exists_prod_transvectionA (l : ℕ) (hl : (DynkinType.A l).Valid)
    (K : Type u) [Field K] [CharZero K] {a b : ℕ} (hab_lt : a < b) (hab : a + b ≤ l + 1)
    (k : ℕ) (hk : k ≤ a) :
    ∃ g : (classicalDatumA l hl).points K,
      toMatA g = 1 + ∑ j : Fin k,
        Matrix.single (⟨l + 1 - b - 1 - j.1, by omega⟩ : Fin (l + 1))
          (⟨l + 1 - 1 - j.1, by omega⟩ : Fin (l + 1)) (1 : K) := by
  induction k with
  | zero => refine ⟨1, ?_⟩; simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]; rfl
  | succ k ih =>
    obtain ⟨g0, hg0⟩ := ih (by omega)
    let r0 : Fin (l + 1) := ⟨l + 1 - b - 1 - k, by omega⟩
    let c0 : Fin (l + 1) := ⟨l + 1 - 1 - k, by omega⟩
    obtain ⟨g1, hg1⟩ := exists_transvectionA l hl K r0 c0
      (Fin.ne_of_val_ne (by dsimp [r0, c0]; omega)) 1
    refine ⟨g1 * g0, ?_⟩
    change toMatA g1 * toMatA g0 = _
    rw [hg1, hg0, one_smul, add_mul, one_mul, mul_add, mul_one, Finset.mul_sum]
    have hzero : (∑ j : Fin k, Matrix.single r0 c0 (1 : K) *
        Matrix.single (⟨l + 1 - b - 1 - j.1, by omega⟩ : Fin (l + 1))
          (⟨l + 1 - 1 - j.1, by omega⟩ : Fin (l + 1)) (1 : K)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hj := j.2
        have hne : c0 ≠ (⟨l + 1 - b - 1 - j.1, by omega⟩ : Fin (l + 1)) :=
          Fin.ne_of_val_ne (by dsimp [c0]; omega)
        simp only [matrix_single_mul_single, eq_false hne, ↓reduceIte]
    rw [hzero, add_zero, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    abel

private theorem det_A_g1_g0 {K : Type u} [Field K] {n a b : ℕ}
    (ha : 1 ≤ a) (hab_lt : a < b) (hab : a + b ≤ n)
    (G0 G1 : Matrix (Fin n) (Fin n) K) (ε : Fin n → K) (hε : ∀ c, ε c * ε c = 1)
    (hG0 : ∀ r c : Fin n, c.1 < b →
      G0 r c = (if r.1 = n - 1 - c.1 then ε c else 0) +
        (if c.1 = 0 ∧ r.1 = n - a - 1 then ε ⟨0, by omega⟩ else 0))
    (hG1 : ∀ r c : Fin n, c.1 < a →
      G1 r c = (if r.1 = n - 1 - c.1 then ε c else 0) +
        (if r.1 = n - b - 1 - c.1 then ε c else 0)) :
    ∃ s : ℤˣ, (blockMatA a b G1 G0).det =
      (s : K) * (∏ c : Fin a, ε ⟨c.1, by omega⟩) * (∏ c : Fin b, ε ⟨c.1, by omega⟩) := by
  let R1 : Matrix (Fin n) (Fin n) K :=
    1 - (∑ j : Fin a, Matrix.single (⟨a + j.1, by omega⟩ : Fin n) ⟨j.1, by omega⟩ (1 : K)) +
      (ε ⟨0, by omega⟩ * ε ⟨a, by omega⟩) •
        Matrix.single (⟨a + a, by omega⟩ : Fin n) ⟨0, by omega⟩ (1 : K)
  have hR1_tri : R1.IsLowerTriangular := fun r c hlt ↦ by
    have hlt' : r.1 < c.1 := hlt
    simp only [R1, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      eq_false (show r ≠ c from Fin.ne_of_val_ne (by omega)), ↓reduceIte,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    have hsum : (∑ j : Fin a, if (⟨a + j.1, by omega⟩ : Fin n) = r ∧
        (⟨j.1, by omega⟩ : Fin n) = c then (1 : K) else 0) = 0 := Finset.sum_eq_zero fun j _ ↦ by
      have hno : ¬((⟨a + j.1, by omega⟩ : Fin n) = r ∧ (⟨j.1, by omega⟩ : Fin n) = c) := by
        rintro ⟨hr, hc⟩; have hv1 := congrArg Fin.val hr; have hv2 := congrArg Fin.val hc
        dsimp at hv1 hv2; omega
      simp only [eq_false hno, ↓reduceIte]
    have hno2 : ¬((⟨a + a, by omega⟩ : Fin n) = r ∧ (⟨0, by omega⟩ : Fin n) = c) := by
      rintro ⟨hr, hc⟩; have hv1 := congrArg Fin.val hr; have hv2 := congrArg Fin.val hc
      dsimp at hv1 hv2; omega
    simp only [hsum, eq_false hno2, ↓reduceIte, sub_zero, mul_zero, add_zero]
  have hR1_det : R1.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular R1 hR1_tri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp only [R1, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    have hsum : (∑ j : Fin a, if (⟨a + j.1, by omega⟩ : Fin n) = i ∧
        (⟨j.1, by omega⟩ : Fin n) = i then (1 : K) else 0) = 0 := Finset.sum_eq_zero fun j _ ↦ by
      have hno : ¬((⟨a + j.1, by omega⟩ : Fin n) = i ∧ (⟨j.1, by omega⟩ : Fin n) = i) := by
        rintro ⟨h1, h2⟩; have hv := congrArg Fin.val (h1.trans h2.symm); dsimp at hv; omega
      simp only [eq_false hno, ↓reduceIte]
    have hno2 : ¬((⟨a + a, by omega⟩ : Fin n) = i ∧ (⟨0, by omega⟩ : Fin n) = i) := by
      rintro ⟨h1, h2⟩; have hv := congrArg Fin.val (h1.trans h2.symm); dsimp at hv; omega
    simp only [hsum, eq_false hno2, ↓reduceIte, sub_zero, mul_zero, add_zero]
  let A1 : Matrix (Fin n) (Fin n) K := blockMatA a b G1 G0 * R1
  have hA1_col : ∀ r c : Fin n, A1 r c =
      if h1 : c.1 < a then (if r.1 = n - b - 1 - c.1 then ε c else 0)
      else if h2 : c.1 < a + b then G0 r ⟨c.1 - a, by omega⟩
      else if r.1 = c.1 - (a + b) then 1 else 0 := fun r c ↦ by
    simp only [A1, R1, mul_add, mul_sub, Matrix.mul_one, Finset.mul_sum, Matrix.mul_smul,
      Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      mul_single_one_apply]
    by_cases hc1 : c.1 < a
    · simp only [eq_true hc1, ↓reduceDIte]
      have hsum : (∑ j : Fin a, if (⟨j.1, by omega⟩ : Fin n) = c then
          blockMatA a b G1 G0 r ⟨a + j.1, by omega⟩ else 0) = G0 r c := by
        rw [Finset.sum_eq_single ⟨c.1, hc1⟩]
        · simp only [↓reduceIte, blockMatA, Matrix.of_apply,
            eq_false (show ¬(a + c.1 < a) by omega), eq_true (show a + c.1 < a + b by omega),
            ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
        · intro j _ hj
          simp only [eq_false (show (⟨j.1, by omega⟩ : Fin n) ≠ c from fun h ↦
            hj (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))), ↓reduceIte]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum]
      have hbase : blockMatA a b G1 G0 r c = G1 r c := by
        simp only [blockMatA, Matrix.of_apply, eq_true hc1, ↓reduceDIte]
      rw [hbase, hG1 r c hc1, hG0 r c (by omega)]
      by_cases hc0 : c.1 = 0
      · have hceq : (⟨0, by omega⟩ : Fin n) = c := Fin.ext hc0.symm
        have h2a : blockMatA a b G1 G0 r ⟨a + a, by omega⟩ = G0 r ⟨a, by omega⟩ := by
          simp only [blockMatA, Matrix.of_apply, eq_false (show ¬(a + a < a) by omega),
            eq_true (show a + a < a + b by omega), ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
        simp only [eq_true hceq, ↓reduceIte, h2a, hG0 r ⟨a, by omega⟩ hab_lt,
          eq_false (show ¬(a = 0 ∧ r.1 = n - a - 1) by omega), eq_true hc0, true_and, add_zero,
          show n - 1 - a = n - a - 1 by omega]
        have hεa := hε ⟨a, by omega⟩
        by_cases hr : r.1 = n - a - 1
        · simp only [eq_true hr, ↓reduceIte]; linear_combination ε ⟨0, by omega⟩ * hεa
        · simp only [eq_false hr, ↓reduceIte, mul_zero, add_zero]; ring
      · simp only [eq_false (show (⟨0, by omega⟩ : Fin n) ≠ c from fun h ↦
            hc0 (congrArg Fin.val h).symm),
          eq_false (show ¬(c.1 = 0 ∧ r.1 = n - a - 1) by omega), ↓reduceIte, mul_zero, add_zero]
        ring
    · have hsum : (∑ j : Fin a, if (⟨j.1, by omega⟩ : Fin n) = c then
          blockMatA a b G1 G0 r ⟨a + j.1, by omega⟩ else 0) = 0 := Finset.sum_eq_zero fun j _ ↦ by
        simp only [eq_false (show (⟨j.1, by omega⟩ : Fin n) ≠ c from fun h ↦
          hc1 (by rw [← h]; exact j.2)), ↓reduceIte]
      rw [hsum]
      simp only [eq_false (show (⟨0, by omega⟩ : Fin n) ≠ c from fun h ↦
        hc1 (by rw [← h]; exact ha)), ↓reduceIte, sub_zero, mul_zero, add_zero, blockMatA,
        Matrix.of_apply, eq_false hc1, ↓reduceDIte]
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun r ↦
        if h1 : r.1 < n - (a + b) then ⟨r.1 + (a + b), by omega⟩
        else if h2 : r.1 < n - b then ⟨n - b - 1 - r.1, by omega⟩
        else ⟨a + (n - 1 - r.1), by omega⟩
      invFun := fun c ↦
        if h1 : c.1 < a then ⟨n - b - 1 - c.1, by omega⟩
        else if h2 : c.1 < a + b then ⟨n - 1 - (c.1 - a), by omega⟩
        else ⟨c.1 - (a + b), by omega⟩
      left_inv := fun r ↦ by
        dsimp only; by_cases h1 : r.1 < n - (a + b)
        · simp only [eq_true h1, eq_false (show ¬(r.1 + (a + b) < a) by omega),
            eq_false (show ¬(r.1 + (a + b) < a + b) by omega), ↓reduceDIte]
          exact Fin.ext (by dsimp; omega)
        · by_cases h2 : r.1 < n - b
          · simp only [eq_false h1, eq_true h2, eq_true (show n - b - 1 - r.1 < a by omega),
              ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
          · simp only [eq_false h1, eq_false h2, eq_false (show ¬(a + (n - 1 - r.1) < a) by omega),
              eq_true (show a + (n - 1 - r.1) < a + b by omega), ↓reduceDIte]
            exact Fin.ext (by dsimp; omega)
      right_inv := fun c ↦ by
        dsimp only; by_cases h1 : c.1 < a
        · simp only [eq_true h1, eq_false (show ¬(n - b - 1 - c.1 < n - (a + b)) by omega),
            eq_true (show n - b - 1 - c.1 < n - b by omega), ↓reduceDIte]
          exact Fin.ext (by dsimp; omega)
        · by_cases h2 : c.1 < a + b
          · simp only [eq_false h1, eq_true h2,
              eq_false (show ¬(n - 1 - (c.1 - a) < n - (a + b)) by omega),
              eq_false (show ¬(n - 1 - (c.1 - a) < n - b) by omega), ↓reduceDIte]
            exact Fin.ext (by dsimp; omega)
          · simp only [eq_false h1, eq_false h2,
              eq_true (show c.1 - (a + b) < n - (a + b) by omega), ↓reduceDIte]
            exact Fin.ext (by dsimp; omega) }
  have htri : (A1.submatrix id σ).IsUpperTriangular := fun r c hlt ↦ by
    have hlt' : c.1 < r.1 := hlt
    simp only [Matrix.submatrix_apply, id_eq, hA1_col, σ, Equiv.coe_fn_mk]
    by_cases hc1 : c.1 < n - (a + b)
    · simp only [eq_true hc1, eq_false (show ¬(c.1 + (a + b) < a) by omega),
        eq_false (show ¬(c.1 + (a + b) < a + b) by omega),
        eq_false (show r.1 ≠ c.1 + (a + b) - (a + b) by omega), ↓reduceDIte, ↓reduceIte]
    · by_cases hc2 : c.1 < n - b
      · simp only [eq_false hc1, eq_true hc2, eq_true (show n - b - 1 - c.1 < a by omega),
          eq_false (show r.1 ≠ n - b - 1 - (n - b - 1 - c.1) by omega), ↓reduceDIte, ↓reduceIte]
      · simp only [eq_false hc1, eq_false hc2, eq_false (show ¬(a + (n - 1 - c.1) < a) by omega),
          eq_true (show a + (n - 1 - c.1) < a + b by omega), ↓reduceDIte]
        rw [hG0 r _ (by dsimp; omega)]
        simp only [eq_false (show r.1 ≠ n - 1 - (a + (n - 1 - c.1) - a) by omega),
          eq_false (show ¬(a + (n - 1 - c.1) - a = 0 ∧ r.1 = n - a - 1) by omega), ↓reduceIte,
          add_zero]
  have hdetA1 : A1.det = (blockMatA a b G1 G0).det := by rw [Matrix.det_mul, hR1_det, mul_one]
  refine ⟨Equiv.Perm.sign σ, ?_⟩
  rw [← hdetA1, det_eq_sign_mul_prod_of_perm_upper A1 σ htri, mul_assoc]
  congr 1
  let S1 : Finset (Fin n) :=
    Finset.image (fun c : Fin a ↦ (⟨n - b - 1 - c.1, by omega⟩ : Fin n)) Finset.univ
  let S2 : Finset (Fin n) :=
    Finset.image (fun c : Fin b ↦ (⟨n - 1 - c.1, by omega⟩ : Fin n)) Finset.univ
  have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    obtain ⟨c1, _, rfl⟩ := Finset.mem_image.mp hx1; obtain ⟨c2, _, h2⟩ := Finset.mem_image.mp hx2
    have hv := congrArg Fin.val h2; dsimp at hv; omega
  have hprod : (∏ r : Fin n, A1 r (σ r)) = ∏ r ∈ S1 ∪ S2, A1 r (σ r) := by
    symm; refine Finset.prod_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
    have hr1 : r.1 < n - (a + b) := by
      by_contra hge
      by_cases hr2 : r.1 < n - b
      · exact hr (Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨⟨n - b - 1 - r.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩))
      · exact hr (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨⟨n - 1 - r.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩))
    simp only [hA1_col, σ, Equiv.coe_fn_mk, eq_true hr1,
      eq_false (show ¬(r.1 + (a + b) < a) by omega),
      eq_false (show ¬(r.1 + (a + b) < a + b) by omega),
      eq_true (show r.1 = r.1 + (a + b) - (a + b) by omega), ↓reduceDIte, ↓reduceIte]
  rw [hprod, Finset.prod_union hdisj]
  congr 1
  · rw [Finset.prod_image (fun x _ y _ h ↦ Fin.ext (by
      have hv := congrArg (Fin.val : Fin n → ℕ) h; dsimp at hv; omega))]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    simp only [hA1_col, σ, Equiv.coe_fn_mk,
      eq_false (show ¬(n - b - 1 - c.1 < n - (a + b)) by omega),
      eq_true (show n - b - 1 - c.1 < n - b by omega),
      eq_true (show n - b - 1 - (n - b - 1 - c.1) < a by omega),
      eq_true (show n - b - 1 - c.1 = n - b - 1 - (n - b - 1 - (n - b - 1 - c.1)) by omega),
      ↓reduceDIte, ↓reduceIte]
    congr 1; exact Fin.ext (by dsimp; omega)
  · rw [Finset.prod_image (fun x _ y _ h ↦ Fin.ext (by
      have hv := congrArg (Fin.val : Fin n → ℕ) h; dsimp at hv; omega))]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    simp only [hA1_col, σ, Equiv.coe_fn_mk,
      eq_false (show ¬(n - 1 - c.1 < n - (a + b)) by omega),
      eq_false (show ¬(n - 1 - c.1 < n - b) by omega),
      eq_false (show ¬(a + (n - 1 - (n - 1 - c.1)) < a) by omega),
      eq_true (show a + (n - 1 - (n - 1 - c.1)) < a + b by omega), ↓reduceDIte]
    rw [hG0 _ _ (by dsimp; omega)]
    simp only [eq_true (show n - 1 - c.1 = n - 1 - (a + (n - 1 - (n - 1 - c.1)) - a) by omega),
      eq_false (show ¬(a + (n - 1 - (n - 1 - c.1)) - a = 0 ∧ n - 1 - c.1 = n - a - 1) by omega),
      ↓reduceIte, add_zero]
    congr 1; exact Fin.ext (by dsimp; omega)

private theorem det_A_g0_g1 {K : Type u} [Field K] {n a b : ℕ}
    (ha : 1 ≤ a) (hab_lt : a < b) (hab : a + b ≤ n)
    (G0 G1 : Matrix (Fin n) (Fin n) K) (ε : Fin n → K) (hε : ∀ c, ε c * ε c = 1) (t : K)
    (hG0 : ∀ r c : Fin n, c.1 < a →
      G0 r c = (if r.1 = n - 1 - c.1 then ε c else 0) +
        (if c.1 = 0 ∧ r.1 = n - a - 1 then ε ⟨0, by omega⟩ else 0))
    (hG1 : ∀ r c : Fin n, c.1 < b →
      G1 r c = (if r.1 = n - 1 - c.1 then ε c else 0) +
        (if c.1 < a ∧ r.1 = n - b - 1 - c.1 then ε c else 0) +
        (if c.1 = a ∧ r.1 = n - b - 1 then t * ε ⟨a, by omega⟩ else 0)) :
    ∃ s : ℤˣ, (blockMatA a b G0 G1).det =
      (1 + t) * (s : K) * (∏ c : Fin a, ε ⟨c.1, by omega⟩) * (∏ c : Fin b, ε ⟨c.1, by omega⟩) := by
  let R2U : Matrix (Fin n) (Fin n) K :=
    1 - ∑ j : Fin a, Matrix.single (⟨j.1, by omega⟩ : Fin n) ⟨a + j.1, by omega⟩ (1 : K)
  let R2L : Matrix (Fin n) (Fin n) K :=
    1 + (ε ⟨0, by omega⟩ * ε ⟨a, by omega⟩) •
      Matrix.single (⟨a + a, by omega⟩ : Fin n) ⟨a, by omega⟩ (1 : K)
  have hR2U_det : R2U.det = 1 := by
    have htri : R2U.IsUpperTriangular := fun r c hlt ↦ by
      have hlt' : c.1 < r.1 := hlt
      simp only [R2U, Matrix.sub_apply, Matrix.one_apply,
        eq_false (show r ≠ c from Fin.ne_of_val_ne (by omega)), ↓reduceIte,
        Matrix.sum_apply, Matrix.single_apply]
      have hsum : (∑ j : Fin a, if (⟨j.1, by omega⟩ : Fin n) = r ∧
          (⟨a + j.1, by omega⟩ : Fin n) = c then (1 : K) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hno : ¬((⟨j.1, by omega⟩ : Fin n) = r ∧ (⟨a + j.1, by omega⟩ : Fin n) = c) := by
            rintro ⟨hr, hc⟩; have hv1 := congrArg Fin.val hr; have hv2 := congrArg Fin.val hc
            dsimp at hv1 hv2; omega
          simp only [eq_false hno, ↓reduceIte]
      simp only [hsum, sub_zero]
    rw [Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp only [R2U, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.sum_apply, Matrix.single_apply]
    have hsum : (∑ j : Fin a, if (⟨j.1, by omega⟩ : Fin n) = i ∧
        (⟨a + j.1, by omega⟩ : Fin n) = i then (1 : K) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hno : ¬((⟨j.1, by omega⟩ : Fin n) = i ∧ (⟨a + j.1, by omega⟩ : Fin n) = i) := by
          rintro ⟨h1, h2⟩; have hv := congrArg Fin.val (h1.trans h2.symm); dsimp at hv; omega
        simp only [eq_false hno, ↓reduceIte]
    simp only [hsum, sub_zero]
  have hR2L_det : R2L.det = 1 := by
    have htri : R2L.IsLowerTriangular := fun r c hlt ↦ by
      have hlt' : r.1 < c.1 := hlt
      have hno : ¬((⟨a + a, by omega⟩ : Fin n) = r ∧ (⟨a, by omega⟩ : Fin n) = c) := by
        rintro ⟨hr, hc⟩; have hv1 := congrArg Fin.val hr; have hv2 := congrArg Fin.val hc
        dsimp at hv1 hv2; omega
      simp only [R2L, Matrix.add_apply, Matrix.one_apply,
        eq_false (show r ≠ c from Fin.ne_of_val_ne (by omega)), ↓reduceIte,
        Matrix.smul_apply, Matrix.single_apply, eq_false hno, smul_eq_mul, mul_zero, add_zero]
    rw [Matrix.det_of_isLowerTriangular R2L htri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hno : ¬((⟨a + a, by omega⟩ : Fin n) = i ∧ (⟨a, by omega⟩ : Fin n) = i) := by
      rintro ⟨h1, h2⟩; have hv := congrArg Fin.val (h1.trans h2.symm); dsimp at hv; omega
    simp only [R2L, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.single_apply,
      eq_false hno, ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
  have hR2_mul : R2U * R2L =
      1 - (∑ j : Fin a, Matrix.single (⟨j.1, by omega⟩ : Fin n) ⟨a + j.1, by omega⟩ (1 : K)) +
        (ε ⟨0, by omega⟩ * ε ⟨a, by omega⟩) •
          Matrix.single (⟨a + a, by omega⟩ : Fin n) ⟨a, by omega⟩ (1 : K) := by
    simp only [R2U, R2L, sub_mul, mul_add, one_mul, mul_one, Finset.sum_mul, Matrix.mul_smul]
    have hzero : (∑ j : Fin a, Matrix.single (⟨j.1, by omega⟩ : Fin n)
          (⟨a + j.1, by omega⟩ : Fin n) (1 : K) *
        Matrix.single (⟨a + a, by omega⟩ : Fin n) (⟨a, by omega⟩ : Fin n) (1 : K)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hne : (⟨a + j.1, by omega⟩ : Fin n) ≠ ⟨a + a, by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        simp only [matrix_single_mul_single, eq_false hne, ↓reduceIte]
    rw [← Finset.smul_sum, hzero, smul_zero, sub_zero]
  let A2 : Matrix (Fin n) (Fin n) K := blockMatA a b G0 G1 * (R2U * R2L)
  have hA2_col : ∀ r c : Fin n, A2 r c =
      if h1 : c.1 < a then G0 r c
      else if h2 : c.1 < a + a then
        if c.1 = a then (if r.1 = n - b - 1 then (1 + t) * ε ⟨0, by omega⟩ else 0)
        else if r.1 = n - b - 1 - (c.1 - a) then ε ⟨c.1 - a, by omega⟩ else 0
      else if h3 : c.1 < a + b then G1 r ⟨c.1 - a, by omega⟩
      else if r.1 = c.1 - (a + b) then 1 else 0 := fun r c ↦ by
    simp only [A2, hR2_mul, mul_add, mul_sub, Matrix.mul_one, Finset.mul_sum, Matrix.mul_smul,
      Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      mul_single_one_apply]
    by_cases hc1 : c.1 < a
    · have hsum : (∑ j : Fin a, if (⟨a + j.1, by omega⟩ : Fin n) = c then
          blockMatA a b G0 G1 r ⟨j.1, by omega⟩ else 0) = 0 := Finset.sum_eq_zero fun j _ ↦ by
        simp only [eq_false (show (⟨a + j.1, by omega⟩ : Fin n) ≠ c from
          Fin.ne_of_val_ne (by dsimp; omega)), ↓reduceIte]
      rw [hsum]
      simp only [eq_false (show (⟨a, by omega⟩ : Fin n) ≠ c from
        Fin.ne_of_val_ne (by dsimp; omega)), ↓reduceIte, sub_zero, mul_zero, add_zero, blockMatA,
        Matrix.of_apply, eq_true hc1, ↓reduceDIte]
    · by_cases hc2 : c.1 < a + a
      · have hsum : (∑ j : Fin a, if (⟨a + j.1, by omega⟩ : Fin n) = c then
            blockMatA a b G0 G1 r ⟨j.1, by omega⟩ else 0) = G0 r ⟨c.1 - a, by omega⟩ := by
          rw [Finset.sum_eq_single ⟨c.1 - a, by omega⟩]
          · simp only [eq_true (show (⟨a + (c.1 - a), by omega⟩ : Fin n) = c from
              Fin.ext (by dsimp; omega)), ↓reduceIte, blockMatA, Matrix.of_apply,
              eq_true (show c.1 - a < a by omega), ↓reduceDIte]
          · intro j _ hj
            simp only [eq_false (show (⟨a + j.1, by omega⟩ : Fin n) ≠ c from fun h ↦
              hj (Fin.ext (by
                have hv : a + j.1 = c.1 := congrArg (Fin.val : Fin n → ℕ) h
                dsimp; omega))), ↓reduceIte]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hsum]
        have hbase : blockMatA a b G0 G1 r c = G1 r ⟨c.1 - a, by omega⟩ := by
          simp only [blockMatA, Matrix.of_apply, eq_false hc1, eq_true (show c.1 < a + b by omega),
            ↓reduceDIte]
        rw [hbase, hG1 r ⟨c.1 - a, by omega⟩ (by dsimp; omega),
          hG0 r ⟨c.1 - a, by omega⟩ (by dsimp; omega)]
        simp only [eq_false hc1, eq_true hc2, ↓reduceDIte]
        by_cases hca : c.1 = a
        · have hceq : (⟨a, by omega⟩ : Fin n) = c := Fin.ext hca.symm
          have hca0 : c.1 - a = 0 := by omega
          have h2a : blockMatA a b G0 G1 r ⟨a + a, by omega⟩ = G1 r ⟨a, by omega⟩ := by
            simp only [blockMatA, Matrix.of_apply, eq_false (show ¬(a + a < a) by omega),
              eq_true (show a + a < a + b by omega), ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp; omega)
          simp only [eq_true hca, eq_true hceq, ↓reduceIte, h2a, hG1 r ⟨a, by omega⟩ hab_lt,
            hca0, eq_false (show ¬(a < a ∧ r.1 = n - b - 1 - a) from fun h ↦ lt_irrefl a h.1),
            eq_false (show ¬(0 = a ∧ r.1 = n - b - 1) by omega),
            eq_true (show 0 < a by omega), add_zero, true_and, Nat.sub_zero,
            show n - 1 - a = n - a - 1 by omega]
          have hεa := hε ⟨a, by omega⟩
          by_cases hr1 : r.1 = n - b - 1
          · simp only [eq_true hr1, eq_false (show r.1 ≠ n - a - 1 by omega), ↓reduceIte, zero_add]
            linear_combination t * ε ⟨0, by omega⟩ * hεa
          · by_cases hr2 : r.1 = n - a - 1
            · simp only [eq_false hr1, eq_true hr2, ↓reduceIte, add_zero]
              linear_combination ε ⟨0, by omega⟩ * hεa
            · simp only [eq_false hr1, eq_false hr2, ↓reduceIte, add_zero, mul_zero]; ring
        · simp only [eq_false hca,
            eq_false (show (⟨a, by omega⟩ : Fin n) ≠ c from Fin.ne_of_val_ne (Ne.symm hca)),
            eq_true (show c.1 - a < a by omega),
            eq_false (show ¬(c.1 - a = a ∧ r.1 = n - b - 1) by omega),
            eq_false (show ¬(c.1 - a = 0 ∧ r.1 = n - a - 1) by omega),
            ↓reduceIte, true_and, mul_zero, add_zero]; ring
      · have hsum : (∑ j : Fin a, if (⟨a + j.1, by omega⟩ : Fin n) = c then
            blockMatA a b G0 G1 r ⟨j.1, by omega⟩ else 0) = 0 := Finset.sum_eq_zero fun j _ ↦ by
          simp only [eq_false (show (⟨a + j.1, by omega⟩ : Fin n) ≠ c from
            Fin.ne_of_val_ne (by dsimp; omega)), ↓reduceIte]
        rw [hsum]
        simp only [eq_false (show (⟨a, by omega⟩ : Fin n) ≠ c from
          Fin.ne_of_val_ne (by dsimp; omega)), ↓reduceIte, sub_zero, mul_zero, add_zero, blockMatA,
          Matrix.of_apply, eq_false hc1, eq_false hc2, ↓reduceDIte]
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun r ↦
        if h1 : r.1 < n - (a + b) then ⟨r.1 + (a + b), by omega⟩
        else if h2 : r.1 < n - b then ⟨a + (n - b - 1 - r.1), by omega⟩
        else if h3 : r.1 < n - a then ⟨a + (n - 1 - r.1), by omega⟩
        else ⟨n - 1 - r.1, by omega⟩
      invFun := fun c ↦
        if h1 : c.1 < a then ⟨n - 1 - c.1, by omega⟩
        else if h2 : c.1 < a + a then ⟨n - b - 1 - (c.1 - a), by omega⟩
        else if h3 : c.1 < a + b then ⟨n - 1 - (c.1 - a), by omega⟩
        else ⟨c.1 - (a + b), by omega⟩
      left_inv := fun r ↦ by
        dsimp only; by_cases h1 : r.1 < n - (a + b)
        · simp only [eq_true h1, eq_false (show ¬(r.1 + (a + b) < a) by omega),
            eq_false (show ¬(r.1 + (a + b) < a + a) by omega),
            eq_false (show ¬(r.1 + (a + b) < a + b) by omega), ↓reduceDIte]
          exact Fin.ext (by dsimp; omega)
        · by_cases h2 : r.1 < n - b
          · simp only [eq_false h1, eq_true h2,
              eq_false (show ¬(a + (n - b - 1 - r.1) < a) by omega),
              eq_true (show a + (n - b - 1 - r.1) < a + a by omega), ↓reduceDIte]
            exact Fin.ext (by dsimp; omega)
          · by_cases h3 : r.1 < n - a
            · simp only [eq_false h1, eq_false h2, eq_true h3,
                eq_false (show ¬(a + (n - 1 - r.1) < a) by omega),
                eq_false (show ¬(a + (n - 1 - r.1) < a + a) by omega),
                eq_true (show a + (n - 1 - r.1) < a + b by omega), ↓reduceDIte]
              exact Fin.ext (by dsimp; omega)
            · simp only [eq_false h1, eq_false h2, eq_false h3,
                eq_true (show n - 1 - r.1 < a by omega), ↓reduceDIte]
              exact Fin.ext (by dsimp; omega)
      right_inv := fun c ↦ by
        dsimp only; by_cases h1 : c.1 < a
        · simp only [eq_true h1, eq_false (show ¬(n - 1 - c.1 < n - (a + b)) by omega),
            eq_false (show ¬(n - 1 - c.1 < n - b) by omega),
            eq_false (show ¬(n - 1 - c.1 < n - a) by omega), ↓reduceDIte]
          exact Fin.ext (by dsimp; omega)
        · by_cases h2 : c.1 < a + a
          · simp only [eq_false h1, eq_true h2,
              eq_false (show ¬(n - b - 1 - (c.1 - a) < n - (a + b)) by omega),
              eq_true (show n - b - 1 - (c.1 - a) < n - b by omega), ↓reduceDIte]
            exact Fin.ext (by dsimp; omega)
          · by_cases h3 : c.1 < a + b
            · simp only [eq_false h1, eq_false h2, eq_true h3,
                eq_false (show ¬(n - 1 - (c.1 - a) < n - (a + b)) by omega),
                eq_false (show ¬(n - 1 - (c.1 - a) < n - b) by omega),
                eq_true (show n - 1 - (c.1 - a) < n - a by omega), ↓reduceDIte]
              exact Fin.ext (by dsimp; omega)
            · simp only [eq_false h1, eq_false h2, eq_false h3,
                eq_true (show c.1 - (a + b) < n - (a + b) by omega), ↓reduceDIte]
              exact Fin.ext (by dsimp; omega) }
  have htri : (A2.submatrix id σ).IsUpperTriangular := fun r c hlt ↦ by
    have hlt' : c.1 < r.1 := hlt
    simp only [Matrix.submatrix_apply, id_eq, hA2_col, σ, Equiv.coe_fn_mk]
    by_cases hc1 : c.1 < n - (a + b)
    · simp only [eq_true hc1, eq_false (show ¬(c.1 + (a + b) < a) by omega),
        eq_false (show ¬(c.1 + (a + b) < a + a) by omega),
        eq_false (show ¬(c.1 + (a + b) < a + b) by omega),
        eq_false (show r.1 ≠ c.1 + (a + b) - (a + b) by omega), ↓reduceDIte, ↓reduceIte]
    · by_cases hc2 : c.1 < n - b
      · simp only [eq_false hc1, eq_true hc2,
          eq_false (show ¬(a + (n - b - 1 - c.1) < a) by omega),
          eq_true (show a + (n - b - 1 - c.1) < a + a by omega), ↓reduceDIte]
        by_cases hca : a + (n - b - 1 - c.1) = a
        · simp only [eq_true hca, eq_false (show r.1 ≠ n - b - 1 by omega), ↓reduceIte]
        · simp only [eq_false hca,
            eq_false (show r.1 ≠ n - b - 1 - (a + (n - b - 1 - c.1) - a) by omega), ↓reduceIte]
      · by_cases hc3 : c.1 < n - a
        · simp only [eq_false hc1, eq_false hc2, eq_true hc3,
            eq_false (show ¬(a + (n - 1 - c.1) < a) by omega),
            eq_false (show ¬(a + (n - 1 - c.1) < a + a) by omega),
            eq_true (show a + (n - 1 - c.1) < a + b by omega), ↓reduceDIte]
          rw [hG1 r _ (by dsimp; omega)]
          simp only [eq_false (show r.1 ≠ n - 1 - (a + (n - 1 - c.1) - a) by omega),
            eq_false (show ¬(a + (n - 1 - c.1) - a < a ∧
              r.1 = n - b - 1 - (a + (n - 1 - c.1) - a)) by omega),
            eq_false (show ¬(a + (n - 1 - c.1) - a = a ∧ r.1 = n - b - 1) by omega), ↓reduceIte,
            add_zero]
        · simp only [eq_false hc1, eq_false hc2, eq_false hc3,
            eq_true (show n - 1 - c.1 < a by omega), ↓reduceDIte]
          rw [hG0 r _ (by dsimp; omega)]
          simp only [eq_false (show r.1 ≠ n - 1 - (n - 1 - c.1) by omega),
            eq_false (show ¬(n - 1 - c.1 = 0 ∧ r.1 = n - a - 1) by omega), ↓reduceIte, add_zero]
  have hdetA2 : A2.det = (blockMatA a b G0 G1).det := by
    rw [Matrix.det_mul, Matrix.det_mul, hR2U_det, hR2L_det, mul_one, mul_one]
  refine ⟨Equiv.Perm.sign σ, ?_⟩
  rw [← hdetA2, det_eq_sign_mul_prod_of_perm_upper A2 σ htri]
  let S1 : Finset (Fin n) :=
    Finset.image (fun c : Fin a ↦ (⟨n - b - 1 - c.1, by omega⟩ : Fin n)) Finset.univ
  let S2 : Finset (Fin n) :=
    Finset.image (fun c : Fin b ↦ (⟨n - 1 - c.1, by omega⟩ : Fin n)) Finset.univ
  have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    obtain ⟨c1, _, rfl⟩ := Finset.mem_image.mp hx1; obtain ⟨c2, _, h2⟩ := Finset.mem_image.mp hx2
    have hv := congrArg Fin.val h2; dsimp at hv; omega
  have hprod : (∏ r : Fin n, A2 r (σ r)) = ∏ r ∈ S1 ∪ S2, A2 r (σ r) := by
    symm; refine Finset.prod_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
    have hr1 : r.1 < n - (a + b) := by
      by_contra hge
      by_cases hr2 : r.1 < n - b
      · exact hr (Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨⟨n - b - 1 - r.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩))
      · exact hr (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨⟨n - 1 - r.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩))
    simp only [hA2_col, σ, Equiv.coe_fn_mk, eq_true hr1,
      eq_false (show ¬(r.1 + (a + b) < a) by omega),
      eq_false (show ¬(r.1 + (a + b) < a + a) by omega),
      eq_false (show ¬(r.1 + (a + b) < a + b) by omega),
      eq_true (show r.1 = r.1 + (a + b) - (a + b) by omega), ↓reduceDIte, ↓reduceIte]
  have hS1 : (∏ r ∈ S1, A2 r (σ r)) = (1 + t) * ∏ c : Fin a, ε ⟨c.1, by omega⟩ := by
    rw [Finset.prod_image (fun x _ y _ h ↦ Fin.ext (by
      have hv := congrArg (Fin.val : Fin n → ℕ) h; dsimp at hv; omega))]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, ha⟩ : Fin a)),
      ← Finset.mul_prod_erase Finset.univ (fun c : Fin a ↦ ε ⟨c.1, by omega⟩)
        (Finset.mem_univ (⟨0, ha⟩ : Fin a)), ← mul_assoc]
    congr 1
    · simp only [hA2_col, σ, Equiv.coe_fn_mk,
        eq_false (show ¬(n - b - 1 - 0 < n - (a + b)) by omega),
        eq_true (show n - b - 1 - 0 < n - b by omega),
        eq_false (show ¬(a + (n - b - 1 - (n - b - 1 - 0)) < a) by omega),
        eq_true (show a + (n - b - 1 - (n - b - 1 - 0)) < a + a by omega),
        eq_true (show a + (n - b - 1 - (n - b - 1 - 0)) = a by omega),
        eq_true (show n - b - 1 - 0 = n - b - 1 by omega), ↓reduceDIte, ↓reduceIte]
    · refine Finset.prod_congr rfl fun c hc ↦ ?_
      have hc0 : c.1 ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hc) (Fin.ext h)
      simp only [hA2_col, σ, Equiv.coe_fn_mk,
        eq_false (show ¬(n - b - 1 - c.1 < n - (a + b)) by omega),
        eq_true (show n - b - 1 - c.1 < n - b by omega),
        eq_false (show ¬(a + (n - b - 1 - (n - b - 1 - c.1)) < a) by omega),
        eq_true (show a + (n - b - 1 - (n - b - 1 - c.1)) < a + a by omega),
        eq_false (show a + (n - b - 1 - (n - b - 1 - c.1)) ≠ a by omega),
        eq_true (show n - b - 1 - c.1 = n - b - 1 - (a + (n - b - 1 - (n - b - 1 - c.1)) - a)
          by omega), ↓reduceDIte, ↓reduceIte]
      congr 1; exact Fin.ext (by dsimp; omega)
  have hS2 : (∏ r ∈ S2, A2 r (σ r)) = ∏ c : Fin b, ε ⟨c.1, by omega⟩ := by
    rw [Finset.prod_image (fun x _ y _ h ↦ Fin.ext (by
      have hv := congrArg (Fin.val : Fin n → ℕ) h; dsimp at hv; omega))]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    by_cases hca : c.1 < a
    · simp only [hA2_col, σ, Equiv.coe_fn_mk,
        eq_false (show ¬(n - 1 - c.1 < n - (a + b)) by omega),
        eq_false (show ¬(n - 1 - c.1 < n - b) by omega),
        eq_false (show ¬(n - 1 - c.1 < n - a) by omega),
        eq_true (show n - 1 - (n - 1 - c.1) < a by omega), ↓reduceDIte]
      rw [hG0 _ _ (by dsimp; omega)]
      simp only [eq_true (show n - 1 - c.1 = n - 1 - (n - 1 - (n - 1 - c.1)) by omega),
        eq_false (show ¬(n - 1 - (n - 1 - c.1) = 0 ∧ n - 1 - c.1 = n - a - 1) by omega),
        ↓reduceIte, add_zero]
      congr 1; exact Fin.ext (by dsimp; omega)
    · simp only [hA2_col, σ, Equiv.coe_fn_mk,
        eq_false (show ¬(n - 1 - c.1 < n - (a + b)) by omega),
        eq_false (show ¬(n - 1 - c.1 < n - b) by omega),
        eq_true (show n - 1 - c.1 < n - a by omega),
        eq_false (show ¬(a + (n - 1 - (n - 1 - c.1)) < a) by omega),
        eq_false (show ¬(a + (n - 1 - (n - 1 - c.1)) < a + a) by omega),
        eq_true (show a + (n - 1 - (n - 1 - c.1)) < a + b by omega), ↓reduceDIte]
      rw [hG1 _ _ (by dsimp; omega)]
      simp only [eq_true (show n - 1 - c.1 = n - 1 - (a + (n - 1 - (n - 1 - c.1)) - a) by omega),
        eq_false (show ¬(a + (n - 1 - (n - 1 - c.1)) - a < a ∧
          n - 1 - c.1 = n - b - 1 - (a + (n - 1 - (n - 1 - c.1)) - a)) by omega),
        eq_false (show ¬(a + (n - 1 - (n - 1 - c.1)) - a = a ∧ n - 1 - c.1 = n - b - 1) by omega),
        ↓reduceIte, add_zero]
      congr 1; exact Fin.ext (by dsimp; omega)
  rw [hprod, Finset.prod_union hdisj, hS1, hS2]; ring

end CrossRatioHelpers

section TypeAObstruction

private theorem degA_antitone (l : ℕ) (J : Set (Fin (DynkinType.A l).rank)) :
    ∀ {r s : Fin (l + 1)}, s.1 ≤ r.1 → degA l J r ≤ degA l J s := by
  intro r s hsr
  have hstep : ∀ (k : ℕ) (hk : k < l),
      degA l J ⟨k + 1, by omega⟩ ≤ degA l J ⟨k, by omega⟩ := fun k hk ↦ by
    have hd := degA_sub_succ l J ⟨k, hk⟩
    dsimp only at hd
    split_ifs at hd <;> omega
  have hind : ∀ (d : ℕ) (h : s.1 + d < l + 1),
      degA l J ⟨s.1 + d, h⟩ ≤ degA l J s := fun d ↦ by
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro h
      exact le_trans (hstep (s.1 + d) (by omega)) (ih (by omega))
  have hEq : r = ⟨s.1 + (r.1 - s.1), by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hEq]; exact hind (r.1 - s.1) (by omega)

private theorem degA_lt_of_notMem (l : ℕ) {J : Set (Fin (DynkinType.A l).rank)}
    {k : Fin (DynkinType.A l).rank} (hk : k ∉ J) {r s : Fin (l + 1)}
    (hs : s.1 ≤ k.1) (hr : k.1 < r.1) : degA l J r < degA l J s := by
  have hd := degA_sub_succ l J k
  simp only [eq_true hk, ↓reduceIte] at hd
  have h1 : degA l J r ≤ degA l J ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ :=
    degA_antitone l J (by dsimp; omega)
  have h2 : degA l J ⟨k.1, Nat.lt_succ_of_lt k.2⟩ ≤ degA l J s := degA_antitone l J hs
  omega

private theorem not_isLieSphericalDoubleFlag_A_pair_le (l : ℕ) (hl : (DynkinType.A l).Valid)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    {i j : Fin (DynkinType.A l).rank} (hij : i < j) (hle : (i.1 + 1) + (j.1 + 1) ≤ l + 1) :
    ¬ (DynkinType.A l).IsLieSphericalDoubleFlag hl K ({i, j}ᶜ) := by
  let a : ℕ := i.1 + 1
  let b : ℕ := j.1 + 1
  have ha1 : 1 ≤ a := by dsimp [a]; omega
  have hab_lt : a < b := by dsimp [a, b]; exact Nat.succ_lt_succ hij
  have hab : a + b ≤ l + 1 := hle
  let D := classicalDatumA l hl
  let X0 : Matrix (Fin (l + 1)) (Fin (l + 1))
      (MvPolynomial (Fin 2 × Fin D.dim × Fin D.dim) K) :=
    Matrix.of fun r c ↦ MvPolynomial.X (0, r, c)
  let X1 : Matrix (Fin (l + 1)) (Fin (l + 1))
      (MvPolynomial (Fin 2 × Fin D.dim × Fin D.dim) K) :=
    Matrix.of fun r c ↦ MvPolynomial.X (1, r, c)
  let P : MvPolynomial (Fin 2 × Fin D.dim × Fin D.dim) K :=
    (blockMatA a b X0 X1).det * (blockMatA a 0 X1 0).det * (blockMatA b 0 X0 0).det
  let Q : MvPolynomial (Fin 2 × Fin D.dim × Fin D.dim) K :=
    (blockMatA a b X1 X0).det * (blockMatA a 0 X0 0).det * (blockMatA b 0 X1 0).det
  have hevalP : ∀ h : Fin 2 → D.points K,
      MvPolynomial.eval (fun q : Fin 2 × Fin D.dim × Fin D.dim ↦
        ((h q.1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) q.2.1 q.2.2) P =
        (blockMatA a b (toMatA (h 0)) (toMatA (h 1))).det *
          (blockMatA a 0 (toMatA (h 1)) 0).det * (blockMatA b 0 (toMatA (h 0)) 0).det := fun h ↦ by
    let ev := MvPolynomial.eval (fun q : Fin 2 × Fin D.dim × Fin D.dim ↦
      ((h q.1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) q.2.1 q.2.2)
    have hX0 : X0.map ev = toMatA (h 0) := by
      ext r c; simp only [Matrix.map_apply, X0, Matrix.of_apply, ev, MvPolynomial.eval_X]
    have hX1 : X1.map ev = toMatA (h 1) := by
      ext r c; simp only [Matrix.map_apply, X1, Matrix.of_apply, ev, MvPolynomial.eval_X]
    have h0 : (0 : Matrix (Fin (l + 1)) (Fin (l + 1)) _).map ev = 0 := by ext r c; simp
    change ev P = _
    simp only [P, map_mul, RingHom.map_det, RingHom.mapMatrix_apply, blockMatA_map, hX0, hX1, h0]
  have hevalQ : ∀ h : Fin 2 → D.points K,
      MvPolynomial.eval (fun q : Fin 2 × Fin D.dim × Fin D.dim ↦
        ((h q.1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) q.2.1 q.2.2) Q =
        (blockMatA a b (toMatA (h 1)) (toMatA (h 0))).det *
          (blockMatA a 0 (toMatA (h 0)) 0).det * (blockMatA b 0 (toMatA (h 1)) 0).det := fun h ↦ by
    let ev := MvPolynomial.eval (fun q : Fin 2 × Fin D.dim × Fin D.dim ↦
      ((h q.1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) q.2.1 q.2.2)
    have hX0 : X0.map ev = toMatA (h 0) := by
      ext r c; simp only [Matrix.map_apply, X0, Matrix.of_apply, ev, MvPolynomial.eval_X]
    have hX1 : X1.map ev = toMatA (h 1) := by
      ext r c; simp only [Matrix.map_apply, X1, Matrix.of_apply, ev, MvPolynomial.eval_X]
    have h0 : (0 : Matrix (Fin (l + 1)) (Fin (l + 1)) _).map ev = 0 := by ext r c; simp
    change ev Q = _
    simp only [Q, map_mul, RingHom.map_det, RingHom.mapMatrix_apply, blockMatA_map, hX0, hX1, h0]
  have hinv : ∀ (g : Fin 2 → D.points K) (B : D.borelSubgroup K)
      (p0 p1 : D.standardParabolic K ({i, j}ᶜ)),
      let evalM (h : Fin 2 → D.points K)
          (f : MvPolynomial (Fin 2 × Fin D.dim × Fin D.dim) K) :=
        MvPolynomial.eval (fun q : Fin 2 × Fin D.dim × Fin D.dim ↦
          ((h q.1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) q.2.1 q.2.2) f
      let g' : Fin 2 → D.points K := ![(B : D.points K) * g 0 * p0, (B : D.points K) * g 1 * p1]
      evalM g Q ≠ 0 → evalM g' Q ≠ 0 → evalM g' P * evalM g Q = evalM g P * evalM g' Q := by
    intro g B p0 p1 evalM g' _ _
    have hB : ∀ r s : Fin (l + 1), s < r → toMatA B.1 r s = 0 :=
      fun _ _ hrs ↦ borelSubgroup_A_apply_eq_zero l hl K B hrs
    have hi_not : i ∉ ({i, j}ᶜ : Set (Fin (DynkinType.A l).rank)) := fun h ↦ h (Or.inl rfl)
    have hj_not : j ∉ ({i, j}ᶜ : Set (Fin (DynkinType.A l).rank)) := fun h ↦ h (Or.inr rfl)
    have hPa : ∀ (p : D.standardParabolic K ({i, j}ᶜ)) (r s : Fin (l + 1)),
        s.1 < a → a ≤ r.1 → toMatA p.1 r s = 0 := fun p r s hs hr ↦
      standardParabolic_A_apply_eq_zero l hl K ({i, j}ᶜ) p
        (degA_lt_of_notMem l hi_not (by dsimp [a] at hs; omega) (by dsimp [a] at hr; omega))
    have hPb : ∀ (p : D.standardParabolic K ({i, j}ᶜ)) (r s : Fin (l + 1)),
        s.1 < b → b ≤ r.1 → toMatA p.1 r s = 0 := fun p r s hs hr ↦
      standardParabolic_A_apply_eq_zero l hl K ({i, j}ᶜ) p
        (degA_lt_of_notMem l hj_not (by dsimp [b] at hs; omega) (by dsimp [b] at hr; omega))
    have hvac : ∀ (M : Matrix (Fin (l + 1)) (Fin (l + 1)) K) (r s : Fin (l + 1)),
        s.1 < 0 → 0 ≤ r.1 → M r s = 0 := fun _ _ _ hs _ ↦ by omega
    have hg'0 : toMatA (g' 0) = toMatA B.1 * toMatA (g 0) * toMatA p0.1 := rfl
    have hg'1 : toMatA (g' 1) = toMatA B.1 * toMatA (g 1) * toMatA p1.1 := rfl
    have hA01 := det_blockMatA_transform hab (toMatA B.1) (toMatA p0.1) (toMatA p1.1)
      (toMatA (g 0)) (toMatA (g 1)) hB (hPa p0) (hPb p1)
    have hA10 := det_blockMatA_transform hab (toMatA B.1) (toMatA p1.1) (toMatA p0.1)
      (toMatA (g 1)) (toMatA (g 0)) hB (hPa p1) (hPb p0)
    have hB0 := det_blockMatA_transform (a := a) (b := 0) (by omega) (toMatA B.1) (toMatA p0.1) 0
      (toMatA (g 0)) 0 hB (hPa p0) (hvac 0)
    have hB1 := det_blockMatA_transform (a := a) (b := 0) (by omega) (toMatA B.1) (toMatA p1.1) 0
      (toMatA (g 1)) 0 hB (hPa p1) (hvac 0)
    have hC0 := det_blockMatA_transform (a := b) (b := 0) (by omega) (toMatA B.1) (toMatA p0.1) 0
      (toMatA (g 0)) 0 hB (hPb p0) (hvac 0)
    have hC1 := det_blockMatA_transform (a := b) (b := 0) (by omega) (toMatA B.1) (toMatA p1.1) 0
      (toMatA (g 1)) 0 hB (hPb p1) (hvac 0)
    have h0_zero : toMatA B.1 * (0 : Matrix (Fin (l + 1)) (Fin (l + 1)) K) * 0 = 0 := by simp
    have hdet0 : (leadSubA 0 (by omega) (0 : Matrix (Fin (l + 1)) (Fin (l + 1)) K)).det = 1 :=
      Matrix.det_isEmpty
    rw [h0_zero, hdet0, mul_one] at hB0 hB1 hC0 hC1
    let cB : K :=
      (∏ k : Fin (l + 1 - (a + b)), toMatA B.1 ⟨k.1, by omega⟩ ⟨k.1, by omega⟩) *
      (∏ k : Fin (l + 1 - (a + 0)), toMatA B.1 ⟨k.1, by omega⟩ ⟨k.1, by omega⟩) *
      (∏ k : Fin (l + 1 - (b + 0)), toMatA B.1 ⟨k.1, by omega⟩ ⟨k.1, by omega⟩)
    have hcB_ne : cB ≠ 0 := by
      have hdiag_ne : ∀ r : Fin (l + 1), toMatA B.1 r r ≠ 0 := fun r hr ↦ by
        have htri : (toMatA B.1).IsUpperTriangular := fun x y hxy ↦ hB x y hxy
        have hdetB : (toMatA B.1).det = 0 := by
          rw [Matrix.det_of_isUpperTriangular htri]
          exact Finset.prod_eq_zero (Finset.mem_univ r) hr
        have hunit : IsUnit (toMatA B.1).det :=
          (Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit (B.1 : GL (Fin D.dim) K))
        exact hunit.ne_zero hdetB
      exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hdiag_ne _)
        (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hdiag_ne _))
        (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hdiag_ne _)
    have hP_scale : evalM g' P * cB =
        (toMatA B.1).det ^ 3 * (leadSubA a (by omega) (toMatA p0.1)).det *
          (leadSubA a (by omega) (toMatA p1.1)).det *
          (leadSubA b (by omega) (toMatA p0.1)).det *
          (leadSubA b (by omega) (toMatA p1.1)).det * evalM g P := by
      simp only [evalM, hevalP, hg'0, hg'1, cB]
      calc ((blockMatA a b (toMatA B.1 * toMatA (g 0) * toMatA p0.1)
              (toMatA B.1 * toMatA (g 1) * toMatA p1.1)).det *
            (blockMatA a 0 (toMatA B.1 * toMatA (g 1) * toMatA p1.1) 0).det *
            (blockMatA b 0 (toMatA B.1 * toMatA (g 0) * toMatA p0.1) 0).det) *
            ((∏ k : Fin (l + 1 - (a + b)), toMatA B.1 ⟨k.1, by omega⟩ ⟨k.1, by omega⟩) *
             (∏ k : Fin (l + 1 - (a + 0)), toMatA B.1 ⟨k.1, by omega⟩ ⟨k.1, by omega⟩) *
             (∏ k : Fin (l + 1 - (b + 0)), toMatA B.1 ⟨k.1, by omega⟩ ⟨k.1, by omega⟩))
          = ((blockMatA a b (toMatA B.1 * toMatA (g 0) * toMatA p0.1)
                (toMatA B.1 * toMatA (g 1) * toMatA p1.1)).det *
              ∏ k : Fin (l + 1 - (a + b)), toMatA B.1 ⟨k.1, by omega⟩ ⟨k.1, by omega⟩) *
            ((blockMatA a 0 (toMatA B.1 * toMatA (g 1) * toMatA p1.1) 0).det *
              ∏ k : Fin (l + 1 - (a + 0)), toMatA B.1 ⟨k.1, by omega⟩ ⟨k.1, by omega⟩) *
            ((blockMatA b 0 (toMatA B.1 * toMatA (g 0) * toMatA p0.1) 0).det *
              ∏ k : Fin (l + 1 - (b + 0)), toMatA B.1 ⟨k.1, by omega⟩ ⟨k.1, by omega⟩) := by ring
        _ = ((toMatA B.1).det * (blockMatA a b (toMatA (g 0)) (toMatA (g 1))).det *
              (leadSubA a (by omega) (toMatA p0.1)).det *
              (leadSubA b (by omega) (toMatA p1.1)).det) *
            ((toMatA B.1).det * (blockMatA a 0 (toMatA (g 1)) 0).det *
              (leadSubA a (by omega) (toMatA p1.1)).det) *
            ((toMatA B.1).det * (blockMatA b 0 (toMatA (g 0)) 0).det *
              (leadSubA b (by omega) (toMatA p0.1)).det) := by rw [← hA01, ← hB1, ← hC0]
        _ = _ := by ring
    have hQ_scale : evalM g' Q * cB =
        (toMatA B.1).det ^ 3 * (leadSubA a (by omega) (toMatA p0.1)).det *
          (leadSubA a (by omega) (toMatA p1.1)).det *
          (leadSubA b (by omega) (toMatA p0.1)).det *
          (leadSubA b (by omega) (toMatA p1.1)).det * evalM g Q := by
      simp only [evalM, hevalQ, hg'0, hg'1, cB]
      calc ((blockMatA a b (toMatA B.1 * toMatA (g 1) * toMatA p1.1)
              (toMatA B.1 * toMatA (g 0) * toMatA p0.1)).det *
            (blockMatA a 0 (toMatA B.1 * toMatA (g 0) * toMatA p0.1) 0).det *
            (blockMatA b 0 (toMatA B.1 * toMatA (g 1) * toMatA p1.1) 0).det) *
            ((∏ k : Fin (l + 1 - (a + b)), toMatA B.1 ⟨k.1, by omega⟩ ⟨k.1, by omega⟩) *
             (∏ k : Fin (l + 1 - (a + 0)), toMatA B.1 ⟨k.1, by omega⟩ ⟨k.1, by omega⟩) *
             (∏ k : Fin (l + 1 - (b + 0)), toMatA B.1 ⟨k.1, by omega⟩ ⟨k.1, by omega⟩))
          = ((blockMatA a b (toMatA B.1 * toMatA (g 1) * toMatA p1.1)
                (toMatA B.1 * toMatA (g 0) * toMatA p0.1)).det *
              ∏ k : Fin (l + 1 - (a + b)), toMatA B.1 ⟨k.1, by omega⟩ ⟨k.1, by omega⟩) *
            ((blockMatA a 0 (toMatA B.1 * toMatA (g 0) * toMatA p0.1) 0).det *
              ∏ k : Fin (l + 1 - (a + 0)), toMatA B.1 ⟨k.1, by omega⟩ ⟨k.1, by omega⟩) *
            ((blockMatA b 0 (toMatA B.1 * toMatA (g 1) * toMatA p1.1) 0).det *
              ∏ k : Fin (l + 1 - (b + 0)), toMatA B.1 ⟨k.1, by omega⟩ ⟨k.1, by omega⟩) := by ring
        _ = ((toMatA B.1).det * (blockMatA a b (toMatA (g 1)) (toMatA (g 0))).det *
              (leadSubA a (by omega) (toMatA p1.1)).det *
              (leadSubA b (by omega) (toMatA p0.1)).det) *
            ((toMatA B.1).det * (blockMatA a 0 (toMatA (g 0)) 0).det *
              (leadSubA a (by omega) (toMatA p0.1)).det) *
            ((toMatA B.1).det * (blockMatA b 0 (toMatA (g 1)) 0).det *
              (leadSubA b (by omega) (toMatA p1.1)).det) := by rw [← hA10, ← hB0, ← hC1]
        _ = _ := by ring
    apply mul_right_cancel₀ hcB_ne
    calc evalM g' P * evalM g Q * cB = (evalM g' P * cB) * evalM g Q := by ring
      _ = evalM g P * (evalM g' Q * cB) := by rw [hP_scale, hQ_scale]; ring
      _ = evalM g P * evalM g' Q * cB := by ring
  let revP : Equiv.Perm (Fin (l + 1)) :=
    { toFun := fun c ↦ ⟨l + 1 - 1 - c.1, by omega⟩
      invFun := fun c ↦ ⟨l + 1 - 1 - c.1, by omega⟩
      left_inv := fun c ↦ Fin.ext (by dsimp; omega)
      right_inv := fun c ↦ Fin.ext (by dsimp; omega) }
  obtain ⟨w, ε, hε, hw, _⟩ := exists_signedPermA l hl K revP
  obtain ⟨t0, ht0⟩ := exists_transvectionA l hl K ⟨l + 1 - a - 1, by omega⟩ ⟨l + 1 - 1, by omega⟩
    (Fin.ne_of_val_ne (by dsimp; omega)) 1
  obtain ⟨gT, hgT⟩ := exists_prod_transvectionA l hl K hab_lt hab a le_rfl
  obtain ⟨tu0, htu0⟩ := exists_transvectionA l hl K ⟨l + 1 - b - 1, by omega⟩
    ⟨l + 1 - a - 1, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega)) 0
  obtain ⟨tu1, htu1⟩ := exists_transvectionA l hl K ⟨l + 1 - b - 1, by omega⟩
    ⟨l + 1 - a - 1, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega)) 1
  let g0 : D.points K := t0 * w
  let g1_0 : D.points K := tu0 * gT * w
  let g1_1 : D.points K := tu1 * gT * w
  have hmulW : ∀ (p q r c : Fin (l + 1)),
      (Matrix.single p q (1 : K) * toMatA w) r c =
        if p = r ∧ q = revP c then ε c else 0 := fun p q r c ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single q]
    · rw [Matrix.single_apply, hw q c]
      by_cases hr : p = r <;> by_cases hq : q = revP c <;> simp [hr, hq]
    · intro k _ hk; simp only [Matrix.single_apply, eq_false hk.symm, and_false, ↓reduceIte,
        zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hg0_entry : ∀ r c : Fin (l + 1), c.1 < b →
      toMatA g0 r c = (if r.1 = l + 1 - 1 - c.1 then ε c else 0) +
        (if c.1 = 0 ∧ r.1 = l + 1 - a - 1 then ε ⟨0, by omega⟩ else 0) := fun r c _ ↦ by
    change (toMatA t0 * toMatA w) r c = _
    rw [ht0, one_smul, add_mul, one_mul, Matrix.add_apply, hw r c, hmulW]
    have hrev : (r = revP c) ↔ r.1 = l + 1 - 1 - c.1 := by
      simp only [revP, Equiv.coe_fn_mk, Fin.ext_iff]
    have hq_iff : ((⟨l + 1 - 1, by omega⟩ : Fin (l + 1)) = revP c) ↔ c.1 = 0 := by
      simp only [revP, Equiv.coe_fn_mk, Fin.ext_iff]; omega
    have hr_iff : ((⟨l + 1 - a - 1, by omega⟩ : Fin (l + 1)) = r) ↔ r.1 = l + 1 - a - 1 := by
      simp only [Fin.ext_iff, eq_comm]
    simp only [hrev, hq_iff, hr_iff]
    by_cases hc : c.1 = 0
    · have hc0 : c = ⟨0, by omega⟩ := Fin.ext hc
      by_cases hr : r.1 = l + 1 - a - 1 <;> simp [hr, hc0]
    · simp [hc]
  have hg1_entry : ∀ (tu : D.points K) (t : K),
      toMatA tu = 1 + t • Matrix.single (⟨l + 1 - b - 1, by omega⟩ : Fin (l + 1))
        (⟨l + 1 - a - 1, by omega⟩ : Fin (l + 1)) (1 : K) →
      ∀ r c : Fin (l + 1), c.1 < b →
      toMatA (tu * gT * w) r c =
        (if r.1 = l + 1 - 1 - c.1 then ε c else 0) +
        (if c.1 < a ∧ r.1 = l + 1 - b - 1 - c.1 then ε c else 0) +
        (if c.1 = a ∧ r.1 = l + 1 - b - 1 then t * ε ⟨a, by omega⟩ else 0) := by
    intro tu t htu r c hc
    have hprod : toMatA (tu * gT) =
        1 + (∑ j : Fin a, Matrix.single (⟨l + 1 - b - 1 - j.1, by omega⟩ : Fin (l + 1))
            (⟨l + 1 - 1 - j.1, by omega⟩ : Fin (l + 1)) (1 : K)) +
          t • Matrix.single (⟨l + 1 - b - 1, by omega⟩ : Fin (l + 1))
            (⟨l + 1 - a - 1, by omega⟩ : Fin (l + 1)) (1 : K) := by
      change toMatA tu * toMatA gT = _
      rw [htu, hgT, add_mul, one_mul, mul_add, mul_one, Matrix.smul_mul, Finset.mul_sum]
      have hzero : (∑ j : Fin a, Matrix.single (⟨l + 1 - b - 1, by omega⟩ : Fin (l + 1))
            (⟨l + 1 - a - 1, by omega⟩ : Fin (l + 1)) (1 : K) *
          Matrix.single (⟨l + 1 - b - 1 - j.1, by omega⟩ : Fin (l + 1))
            (⟨l + 1 - 1 - j.1, by omega⟩ : Fin (l + 1)) (1 : K)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hne : (⟨l + 1 - a - 1, by omega⟩ : Fin (l + 1)) ≠
              ⟨l + 1 - b - 1 - j.1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          simp only [matrix_single_mul_single, eq_false hne, ↓reduceIte]
      rw [hzero, smul_zero, add_zero]
    change (toMatA (tu * gT) * toMatA w) r c = _
    rw [hprod, add_mul, add_mul, one_mul, Finset.sum_mul, Matrix.smul_mul,
      Matrix.add_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      hw r c]
    have h1 : (if r = revP c then ε c else 0) = if r.1 = l + 1 - 1 - c.1 then ε c else 0 := by
      have hrev : (r = revP c) ↔ r.1 = l + 1 - 1 - c.1 := by
        simp only [revP, Equiv.coe_fn_mk, Fin.ext_iff]
      simp only [hrev]
    have h2 : (∑ j : Fin a, (Matrix.single (⟨l + 1 - b - 1 - j.1, by omega⟩ : Fin (l + 1))
          (⟨l + 1 - 1 - j.1, by omega⟩ : Fin (l + 1)) (1 : K) * toMatA w) r c) =
        if c.1 < a ∧ r.1 = l + 1 - b - 1 - c.1 then ε c else 0 := by
      simp only [hmulW]
      by_cases hca : c.1 < a
      · rw [Finset.sum_eq_single ⟨c.1, hca⟩]
        · have hq : (⟨l + 1 - 1 - c.1, by omega⟩ : Fin (l + 1)) = revP c := Fin.ext rfl
          have hr_iff : ((⟨l + 1 - b - 1 - c.1, by omega⟩ : Fin (l + 1)) = r) ↔
              r.1 = l + 1 - b - 1 - c.1 := by simp only [Fin.ext_iff, eq_comm]
          simp only [eq_true hq, and_true, hr_iff, eq_true hca, true_and]
        · intro j _ hj
          have hne : (⟨l + 1 - 1 - j.1, by omega⟩ : Fin (l + 1)) ≠ revP c := fun h ↦ by
            have hv : l + 1 - 1 - j.1 = l + 1 - 1 - c.1 := congrArg Fin.val h
            have := j.2; have := c.2
            exact hj (Fin.ext (by dsimp; omega))
          simp only [eq_false hne, and_false, ↓reduceIte]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [eq_false hca, false_and, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : (⟨l + 1 - 1 - j.1, by omega⟩ : Fin (l + 1)) ≠ revP c := fun h ↦ by
          have hv : l + 1 - 1 - j.1 = l + 1 - 1 - c.1 := congrArg Fin.val h
          have := j.2; have := c.2
          omega
        simp only [eq_false hne, and_false, ↓reduceIte]
    have h3 : t * (Matrix.single (⟨l + 1 - b - 1, by omega⟩ : Fin (l + 1))
          (⟨l + 1 - a - 1, by omega⟩ : Fin (l + 1)) (1 : K) * toMatA w) r c =
        if c.1 = a ∧ r.1 = l + 1 - b - 1 then t * ε ⟨a, by omega⟩ else 0 := by
      rw [hmulW]
      have hq_iff : ((⟨l + 1 - a - 1, by omega⟩ : Fin (l + 1)) = revP c) ↔ c.1 = a := by
        simp only [revP, Equiv.coe_fn_mk, Fin.ext_iff]; omega
      have hr_iff : ((⟨l + 1 - b - 1, by omega⟩ : Fin (l + 1)) = r) ↔ r.1 = l + 1 - b - 1 := by
        simp only [Fin.ext_iff, eq_comm]
      by_cases hc_a : c.1 = a
      · have hceq : c = ⟨a, by omega⟩ := Fin.ext hc_a
        by_cases hr_b : r.1 = l + 1 - b - 1
        · simp only [hr_iff, hq_iff, eq_true hc_a, eq_true hr_b, and_self, ↓reduceIte]
          rw [hceq]
        · simp only [hr_iff, hq_iff, eq_true hc_a, eq_false hr_b, and_false, false_and, ↓reduceIte,
            mul_zero]
      · simp only [hr_iff, hq_iff, eq_false hc_a, and_false, false_and, ↓reduceIte, mul_zero]
    rw [h1, h2, h3]
  have hg1_0_entry := hg1_entry tu0 0 htu0
  have hg1_1_entry := hg1_entry tu1 1 htu1
  have hε_ne : ∀ c : Fin (l + 1), ε c ≠ 0 := fun c h ↦ by
    have := hε c; rw [h, mul_zero] at this; exact zero_ne_one this
  have hprodA_ne : (∏ c : Fin a, ε ⟨c.1, by omega⟩) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hε_ne _
  have hprodB_ne : (∏ c : Fin b, ε ⟨c.1, by omega⟩) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hε_ne _
  have hunit_ne : ∀ s : ℤˣ, (s : K) ≠ 0 := fun s ↦ by
    rcases Int.units_eq_one_or s with h | h <;> simp [h]
  have hG0_diag : ∀ c : Fin (l + 1), c.1 < b →
      toMatA g0 ⟨l + 1 - 1 - c.1, by omega⟩ c = ε c := fun c hc ↦ by
    rw [hg0_entry _ c hc]
    simp only [↓reduceIte, eq_false (show ¬(c.1 = 0 ∧ l + 1 - 1 - c.1 = l + 1 - a - 1) by omega),
      add_zero]
  have hG0_below : ∀ r c : Fin (l + 1), c.1 < b → l + 1 - 1 - c.1 < r.1 →
      toMatA g0 r c = 0 := fun r c hc hlt ↦ by
    rw [hg0_entry r c hc]
    simp only [eq_false (show r.1 ≠ l + 1 - 1 - c.1 by omega),
      eq_false (show ¬(c.1 = 0 ∧ r.1 = l + 1 - a - 1) by omega), ↓reduceIte, add_zero]
  have hG1_diag : ∀ (tu : D.points K) (t : K),
      toMatA tu = 1 + t • Matrix.single (⟨l + 1 - b - 1, by omega⟩ : Fin (l + 1))
        (⟨l + 1 - a - 1, by omega⟩ : Fin (l + 1)) (1 : K) →
      ∀ c : Fin (l + 1), c.1 < b → toMatA (tu * gT * w) ⟨l + 1 - 1 - c.1, by omega⟩ c = ε c :=
    fun tu t htu c hc ↦ by
      rw [hg1_entry tu t htu _ c hc]
      simp only [↓reduceIte,
        eq_false (show ¬(c.1 < a ∧ l + 1 - 1 - c.1 = l + 1 - b - 1 - c.1) by omega),
        eq_false (show ¬(c.1 = a ∧ l + 1 - 1 - c.1 = l + 1 - b - 1) by omega), add_zero]
  have hG1_below : ∀ (tu : D.points K) (t : K),
      toMatA tu = 1 + t • Matrix.single (⟨l + 1 - b - 1, by omega⟩ : Fin (l + 1))
        (⟨l + 1 - a - 1, by omega⟩ : Fin (l + 1)) (1 : K) →
      ∀ r c : Fin (l + 1), c.1 < b → l + 1 - 1 - c.1 < r.1 → toMatA (tu * gT * w) r c = 0 :=
    fun tu t htu r c hc hlt ↦ by
      rw [hg1_entry tu t htu r c hc]
      simp only [eq_false (show r.1 ≠ l + 1 - 1 - c.1 by omega),
        eq_false (show ¬(c.1 < a ∧ r.1 = l + 1 - b - 1 - c.1) by omega),
        eq_false (show ¬(c.1 = a ∧ r.1 = l + 1 - b - 1) by omega), ↓reduceIte, add_zero]
  have hG1_0_a : ∀ r c : Fin (l + 1), c.1 < a →
      toMatA g1_0 r c = (if r.1 = l + 1 - 1 - c.1 then ε c else 0) +
        (if r.1 = l + 1 - b - 1 - c.1 then ε c else 0) := fun r c hc ↦ by
    rw [hg1_0_entry r c (by omega)]
    simp only [eq_true hc, true_and, eq_false (show ¬(c.1 = a ∧ r.1 = l + 1 - b - 1) by omega),
      ↓reduceIte, add_zero]
  have hG1_1_a : ∀ r c : Fin (l + 1), c.1 < a →
      toMatA g1_1 r c = (if r.1 = l + 1 - 1 - c.1 then ε c else 0) +
        (if r.1 = l + 1 - b - 1 - c.1 then ε c else 0) := fun r c hc ↦ by
    rw [hg1_1_entry r c (by omega)]
    simp only [eq_true hc, true_and, eq_false (show ¬(c.1 = a ∧ r.1 = l + 1 - b - 1) by omega),
      ↓reduceIte, add_zero]
  obtain ⟨sB0, hB0⟩ := det_blockMatA_zero_of_upper (k := a) (by omega) (toMatA g0) ε
    (fun c hc ↦ hG0_diag c (by omega)) (fun r c hc hlt ↦ hG0_below r c (by omega) hlt)
  obtain ⟨sB10, hB10⟩ := det_blockMatA_zero_of_upper (k := a) (by omega) (toMatA g1_0) ε
    (fun c hc ↦ hG1_diag tu0 0 htu0 c (by omega))
    (fun r c hc hlt ↦ hG1_below tu0 0 htu0 r c (by omega) hlt)
  obtain ⟨sB11, hB11⟩ := det_blockMatA_zero_of_upper (k := a) (by omega) (toMatA g1_1) ε
    (fun c hc ↦ hG1_diag tu1 1 htu1 c (by omega))
    (fun r c hc hlt ↦ hG1_below tu1 1 htu1 r c (by omega) hlt)
  obtain ⟨sC0, hC0⟩ := det_blockMatA_zero_of_upper (k := b) (by omega) (toMatA g0) ε
    hG0_diag hG0_below
  obtain ⟨sC10, hC10⟩ := det_blockMatA_zero_of_upper (k := b) (by omega) (toMatA g1_0) ε
    (hG1_diag tu0 0 htu0) (hG1_below tu0 0 htu0)
  obtain ⟨sC11, hC11⟩ := det_blockMatA_zero_of_upper (k := b) (by omega) (toMatA g1_1) ε
    (hG1_diag tu1 1 htu1) (hG1_below tu1 1 htu1)
  obtain ⟨sQ0, hQ0⟩ := det_A_g1_g0 ha1 hab_lt hab (toMatA g0) (toMatA g1_0) ε hε hg0_entry hG1_0_a
  obtain ⟨sQ1, hQ1⟩ := det_A_g1_g0 ha1 hab_lt hab (toMatA g0) (toMatA g1_1) ε hε hg0_entry hG1_1_a
  obtain ⟨sP0, hP0⟩ := det_A_g0_g1 ha1 hab_lt hab (toMatA g0) (toMatA g1_0) ε hε 0
    (fun r c hc ↦ hg0_entry r c (by omega)) hg1_0_entry
  obtain ⟨sP1, hP1⟩ := det_A_g0_g1 ha1 hab_lt hab (toMatA g0) (toMatA g1_1) ε hε 1
    (fun r c hc ↦ hg0_entry r c (by omega)) hg1_1_entry
  let x : Fin 2 → D.points K := ![g0, g1_0]
  let y : Fin 2 → D.points K := ![g0, g1_1]
  refine D.not_isLieSphericalDoubleFlag_of_rationalInvariant K ({i, j}ᶜ) P Q hinv x y ?_ ?_
  · rw [hevalQ]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, hQ0, hB0, hC10]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hunit_ne sQ0) hprodA_ne) hprodB_ne)
      (mul_ne_zero (hunit_ne sB0) hprodA_ne)) (mul_ne_zero (hunit_ne sC10) hprodB_ne)
  · rw [hevalP, hevalQ, hevalP, hevalQ]
    simp only [x, y, Matrix.cons_val_zero, Matrix.cons_val_one,
      hP0, hQ1, hP1, hQ0, hB0, hB10, hB11, hC0, hC10, hC11]
    intro heq
    let Z : K := (∏ c : Fin a, ε ⟨c.1, by omega⟩) ^ 4 * (∏ c : Fin b, ε ⟨c.1, by omega⟩) ^ 4
    have hZ : Z ≠ 0 := mul_ne_zero (pow_ne_zero 4 hprodA_ne) (pow_ne_zero 4 hprodB_ne)
    have heq' : ((1 + (0 : K)) * (sP0 : K) * (sB10 : K) * (sC0 : K) *
          (sQ1 : K) * (sB0 : K) * (sC11 : K)) * Z =
        ((1 + (1 : K)) * (sP1 : K) * (sB11 : K) * (sC0 : K) *
          (sQ0 : K) * (sB0 : K) * (sC10 : K)) * Z := by linear_combination heq
    have hcanc := mul_right_cancel₀ hZ heq'
    have hsq : ∀ s : ℤˣ, (s : K) ^ 2 = 1 := fun s ↦ by
      rcases Int.units_eq_one_or s with h | h <;> simp [h]
    have hsq_eq := congrArg (fun z : K ↦ z ^ 2) hcanc
    simp only [mul_pow, hsq, mul_one, add_zero, one_pow] at hsq_eq
    have h4 : ((1 + (1 : K)) ^ 2) = 4 := by ring
    rw [h4] at hsq_eq
    exact (by norm_num : (1 : K) ≠ 4) hsq_eq

/-- The order-reversing diagram symmetry `k ↦ l - 1 - k` on `Fin (DynkinType.A l).rank`. -/
private def revRankA (l : ℕ) : Equiv.Perm (Fin (DynkinType.A l).rank) where
  toFun k := ⟨l - 1 - k.1, by have hk : k.1 < l := k.2; change l - 1 - k.1 < l; omega⟩
  invFun k := ⟨l - 1 - k.1, by have hk : k.1 < l := k.2; change l - 1 - k.1 < l; omega⟩
  left_inv k := Fin.ext (by have hk : k.1 < l := k.2; dsimp; omega)
  right_inv k := Fin.ext (by have hk : k.1 < l := k.2; dsimp; omega)

private theorem revRankA_mem_diagramSymmetry (l : ℕ) :
    revRankA l ∈ (DynkinType.A l).diagramSymmetry := by
  rw [mem_diagramSymmetry_iff]
  intro x y
  rw [cartanMatrix_A]
  have hx : x.1 < l := x.2; have hy : y.1 < l := y.2
  change CartanMatrix.A l ⟨l - 1 - x.1, by omega⟩ ⟨l - 1 - y.1, by omega⟩ =
    CartanMatrix.A l ⟨x.1, hx⟩ ⟨y.1, hy⟩
  simp only [CartanMatrix.A, Matrix.of_apply]
  have h0 : (l - 1 - x.1 = l - 1 - y.1) ↔ x.1 = y.1 := by omega
  by_cases heq : x.1 = y.1
  · simp only [Fin.ext_iff, eq_true heq, eq_true (h0.mpr heq), ↓reduceIte]
  · have hor : (l - 1 - x.1 + 1 = l - 1 - y.1 ∨ l - 1 - y.1 + 1 = l - 1 - x.1) ↔
        (x.1 + 1 = y.1 ∨ y.1 + 1 = x.1) := by omega
    simp only [Fin.ext_iff, eq_false heq, eq_false (show l - 1 - x.1 ≠ l - 1 - y.1 from
      fun h ↦ heq (h0.mp h)), ↓reduceIte]
    by_cases hadj : x.1 + 1 = y.1 ∨ y.1 + 1 = x.1
    · rcases hadj with h | h <;> rcases hor.mpr (by omega) with h' | h' <;> simp [h, h']
    · simp only [eq_false (show ¬(x.1 + 1 = y.1) by omega),
        eq_false (show ¬(y.1 + 1 = x.1) by omega),
        eq_false (show ¬(l - 1 - x.1 + 1 = l - 1 - y.1) by omega),
        eq_false (show ¬(l - 1 - y.1 + 1 = l - 1 - x.1) by omega)]

/-- For any two distinct simple roots `i < j` of `A_l`, the parabolic subset `{i, j}ᶜ` is NOT
Lie-spherical for the symmetric double flag over an algebraically closed field `K` of
characteristic `0`. -/
theorem not_isLieSphericalDoubleFlag_A_pair (l : ℕ) (hl : (DynkinType.A l).Valid)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    {i j : Fin (DynkinType.A l).rank} (hij : i < j) :
    ¬ (DynkinType.A l).IsLieSphericalDoubleFlag hl K ({i, j}ᶜ) := by
  by_cases hle : (i.1 + 1) + (j.1 + 1) ≤ l + 1
  · exact not_isLieSphericalDoubleFlag_A_pair_le l hl K hij hle
  · rw [(DynkinType.A l).isLieSphericalDoubleFlag_diagramSymmetry_iff hl K
      (revRankA_mem_diagramSymmetry l)]
    let i' : Fin (DynkinType.A l).rank := revRankA l j
    let j' : Fin (DynkinType.A l).rank := revRankA l i
    have hi : i.1 < l := i.2; have hj : j.1 < l := j.2
    have hi' : i'.1 = l - 1 - j.1 := rfl
    have hj' : j'.1 = l - 1 - i.1 := rfl
    have hij' : i' < j' := Fin.lt_def.mpr (by omega)
    have hle' : (i'.1 + 1) + (j'.1 + 1) ≤ l + 1 := by omega
    have hinv_rev : ∀ x : Fin (DynkinType.A l).rank, revRankA l (revRankA l x) = x := fun x ↦ by
      have hx : x.1 < l := x.2
      exact Fin.ext (by change l - 1 - (l - 1 - x.1) = x.1; omega)
    have himg : (revRankA l) '' ({i, j}ᶜ : Set (Fin (DynkinType.A l).rank)) = {i', j'}ᶜ := by
      ext x
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, hy, rfl⟩ h
        rcases h with h | h
        · exact hy (Or.inr ((revRankA l).injective h))
        · exact hy (Or.inl ((revRankA l).injective h))
      · intro hx
        refine ⟨revRankA l x, fun h ↦ hx ?_, hinv_rev x⟩
        rcases h with h | h
        · exact Or.inr ((hinv_rev x).symm.trans (congrArg (revRankA l) h))
        · exact Or.inl ((hinv_rev x).symm.trans (congrArg (revRankA l) h))
    rw [himg]
    exact not_isLieSphericalDoubleFlag_A_pair_le l hl K hij' hle'

/-- Any proper parabolic subset `J` of type `A_l` omitting at least two simple roots is NOT
Lie-spherical for the symmetric double flag over an algebraically closed field `K` of
characteristic `0`. -/
theorem not_isLieSphericalDoubleFlag_A_of_not_maximal (l : ℕ) (hl : (DynkinType.A l).Valid)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    {J : Set (Fin (DynkinType.A l).rank)}
    {i j : Fin (DynkinType.A l).rank} (hij : i ≠ j) (hi : i ∉ J) (hj : j ∉ J) :
    ¬ (DynkinType.A l).IsLieSphericalDoubleFlag hl K J := by
  intro hJ
  have hsub : J ⊆ ({i, j}ᶜ : Set (Fin (DynkinType.A l).rank)) := by
    intro k hk hmem
    rcases hmem with rfl | rfl
    · exact hi hk
    · exact hj hk
  have hpair := (DynkinType.A l).isLieSphericalDoubleFlag_mono hl K hsub hJ
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact not_isLieSphericalDoubleFlag_A_pair l hl K hlt hpair
  · rw [Set.pair_comm] at hpair
    exact not_isLieSphericalDoubleFlag_A_pair l hl K hgt hpair

/-- Concrete type `A₂` witness: over any algebraically closed field `K` of characteristic `0`, the
empty parabolic subset `∅` (corresponding to the Borel subgroup of `SL₃`) is not Lie-spherical
for the symmetric double flag. -/
theorem not_isLieSphericalDoubleFlag_A2_empty
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    ¬ (DynkinType.A 2).IsLieSphericalDoubleFlag (DynkinType.valid_A.mpr (Nat.le_succ 1)) K ∅ :=
  not_isLieSphericalDoubleFlag_A_of_not_maximal 2 (DynkinType.valid_A.mpr (Nat.le_succ 1)) K
    (i := (⟨0, Nat.zero_lt_two⟩ : Fin (DynkinType.A 2).rank))
    (j := (⟨1, Nat.one_lt_two⟩ : Fin (DynkinType.A 2).rank))
    (Fin.ne_of_lt Nat.zero_lt_one) (Set.notMem_empty _) (Set.notMem_empty _)

end TypeAObstruction

end TauCeti.DynkinType
