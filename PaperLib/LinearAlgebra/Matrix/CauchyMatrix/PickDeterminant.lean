module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import PaperLib.LinearAlgebra.Matrix.SchurComplement

/-!
# Pick Matrices and Pick's Determinant Formula

This module defines generalized Pick (Szegő) kernel matrices `PaperLib.Matrix.pickMatrix x y`
over arbitrary index types `m, n` and carriers `[Mul R] [One R] [Sub R] [Inv R]` with entries
`(1 - x i * y j)⁻¹`, establishes their structural symmetries
(`PaperLib.Matrix.pickMatrix_transpose`, `PaperLib.Matrix.pickMatrix_submatrix`,
`PaperLib.Matrix.pickMatrix_isSymm`, `PaperLib.Matrix.pickMatrix_isHermitian`), proves Pick's
determinant formula over any field (`PaperLib.Matrix.det_pickMatrix`) via Schur-complement
induction without assuming nonzero nodes, and specializes to real symmetric
(`PaperLib.Matrix.det_pickMatrix_self`) and complex Hermitian
(`PaperLib.Matrix.det_pickMatrix_conj`) Pick matrices on the open unit disk.

## Main definitions

* `PaperLib.Matrix.pickMatrix`: the generalized Pick (Szegő) kernel matrix with entries
  `(1 - x i * y j)⁻¹`.

## Main results

* `PaperLib.Matrix.pickMatrix_apply`, `PaperLib.Matrix.pickMatrix_apply_eq_one_div`: entrywise
  evaluation lemmas.
* `PaperLib.Matrix.pickMatrix_transpose`, `PaperLib.Matrix.pickMatrix_submatrix`,
  `PaperLib.Matrix.pickMatrix_isSymm`, `PaperLib.Matrix.pickMatrix_isHermitian`: transpose,
  submatrix, symmetry, and Hermitian symmetry properties.
* `PaperLib.Matrix.det_pickMatrix`: Pick's closed-form determinant formula over any field.
* `PaperLib.Matrix.det_pickMatrix_self`: symmetric Pick determinant formula.
* `PaperLib.Matrix.det_pickMatrix_conj`: complex Hermitian Pick determinant formula on the open
  unit disk.
* `PaperLib.Matrix.det_pickMatrix_pos`: strict positivity of symmetric Pick determinants with
  distinct nodes in `(-1, 1)`.

## References

* Jim Agler and John E. McCarthy, *Pick Interpolation and Hilbert Function Spaces*,
  American Mathematical Society, 2002, `DOI: 10.1090/gsm/044`.
* Rajendra Bhatia, *Positive Definite Matrices*, Princeton University Press, 2007,
  `DOI: 10.1515/9781400827787`.
* Roger A. Horn and Charles R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press,
  2013, `DOI: 10.1017/cbo9781139020411`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Definition and structural properties -/

section Basic

variable {m n m' n' R : Type*}

/-- The Pick (Szegő) kernel matrix associated with node families `x : m → R` and `y : n → R`,
whose `(i, j)` entry is `(1 - x i * y j)⁻¹`. -/
@[expose]
def pickMatrix [Mul R] [One R] [Sub R] [Inv R] (x : m → R) (y : n → R) : Matrix m n R :=
  Matrix.of fun i j ↦ (1 - x i * y j)⁻¹

/-- Entrywise evaluation of `PaperLib.Matrix.pickMatrix`. -/
@[simp, grind =]
theorem pickMatrix_apply [Mul R] [One R] [Sub R] [Inv R] (x : m → R) (y : n → R)
    (i : m) (j : n) :
    pickMatrix x y i j = (1 - x i * y j)⁻¹ :=
  rfl

/-- Over a division semiring with subtraction, `PaperLib.Matrix.pickMatrix x y i j` equals
`1 / (1 - x i * y j)`. -/
theorem pickMatrix_apply_eq_one_div [DivisionSemiring R] [Sub R] (x : m → R) (y : n → R)
    (i : m) (j : n) :
    pickMatrix x y i j = 1 / (1 - x i * y j) :=
  (one_div _).symm

/-- Over a commutative ring with inversion, transposing a Pick matrix swaps its node families. -/
@[simp, grind =]
theorem pickMatrix_transpose [CommRing R] [Inv R] (x : m → R) (y : n → R) :
    (pickMatrix x y)ᵀ = pickMatrix y x := by
  ext i j
  simp [mul_comm]

/-- Submatrix restriction of a Pick matrix composes the node families. -/
@[simp, grind =]
theorem pickMatrix_submatrix [Mul R] [One R] [Sub R] [Inv R] (x : m → R) (y : n → R)
    (f : m' → m) (g : n' → n) :
    (pickMatrix x y).submatrix f g = pickMatrix (x ∘ f) (y ∘ g) :=
  rfl

/-- Over a commutative ring with inversion, `PaperLib.Matrix.pickMatrix x x` is symmetric. -/
theorem pickMatrix_isSymm [CommRing R] [Inv R] (x : n → R) : (pickMatrix x x).IsSymm := by
  ext i j
  simp [mul_comm]

/-- Over a commutative star-ring with inversion, `PaperLib.Matrix.pickMatrix x (star ∘ x)` is
Hermitian. -/
theorem pickMatrix_isHermitian [CommRing R] [StarRing R] [Inv R]
    (hstar_inv : ∀ a : R, star a⁻¹ = (star a)⁻¹) (x : n → R) :
    (pickMatrix x (star ∘ x)).IsHermitian := by
  ext i j
  simp [pickMatrix_apply, hstar_inv, mul_comm]

end Basic

/-! ### 2. Pick's determinant formula -/

section Determinant

private def finOneSumEquiv (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
  (finSumFinEquiv (m := 1) (n := n)).trans (finCongr (Nat.add_comm 1 n))

private lemma finOneSumEquiv_inl (n : ℕ) (i : Fin 1) : finOneSumEquiv n (Sum.inl i) = 0 := by
  ext
  simp [finOneSumEquiv, Fin.eq_zero i]

private lemma finOneSumEquiv_inr (n : ℕ) (i : Fin n) : finOneSumEquiv n (Sum.inr i) = i.succ := by
  ext
  simp [finOneSumEquiv]

private lemma prod_Ioi_finSucc {α : Type*} [CommMonoid α] {n : ℕ}
    (f : Fin (n + 1) → Fin (n + 1) → α) :
    (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, f i j) =
      (∏ j : Fin n, f 0 j.succ) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i.succ j.succ) := by
  rw [Fin.prod_univ_succ]
  congr 1
  · refine Finset.prod_bij (fun (j : Fin (n + 1)) (hj : j ∈ Finset.Ioi (0 : Fin (n + 1))) ↦
      j.pred (ne_of_gt (Finset.mem_Ioi.mp hj))) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ h
      exact Fin.pred_inj.mp h
    · intro k _
      exact ⟨k.succ, Finset.mem_Ioi.mpr (Fin.succ_pos k), Fin.pred_succ k⟩
    · intro j hj
      simp only [Fin.succ_pred]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    refine Finset.prod_bij (fun (j : Fin (n + 1)) (hj : j ∈ Finset.Ioi i.succ) ↦
      j.pred (ne_of_gt (lt_trans (Fin.succ_pos i) (Finset.mem_Ioi.mp hj)))) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Ioi, Fin.lt_def] at hj ⊢
      exact Nat.lt_pred_iff.mpr hj
    · intro j₁ _ j₂ _ h
      exact Fin.pred_inj.mp h
    · intro k hk
      refine ⟨k.succ, ?_, Fin.pred_succ k⟩
      rw [Finset.mem_Ioi]
      exact Fin.succ_lt_succ_iff.mpr (Finset.mem_Ioi.mp hk)
    · intro j hj
      simp only [Fin.succ_pred]

private lemma prod_univ_finSucc {α : Type*} [CommMonoid α] {n : ℕ}
    (g : Fin (n + 1) → Fin (n + 1) → α) :
    (∏ i : Fin (n + 1), ∏ j : Fin (n + 1), g i j) =
      g 0 0 * (∏ j : Fin n, g 0 j.succ) * (∏ i : Fin n, g i.succ 0) *
        (∏ i : Fin n, ∏ j : Fin n, g i.succ j.succ) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [Fin.prod_univ_succ, Finset.prod_mul_distrib]
  ac_rfl

private lemma pick_schur_entry {K : Type*} [Field K] (a b c d : K)
    (hb : 1 - a * d ≠ 0) (hc : 1 - b * c ≠ 0) (hd : 1 - b * d ≠ 0) :
    (1 - b * d)⁻¹ - (1 - b * c)⁻¹ * (1 - a * c) * (1 - a * d)⁻¹ =
      (b - a) * (1 - b * c)⁻¹ * (1 - b * d)⁻¹ * ((d - c) * (1 - a * d)⁻¹) := by
  have hb' : 1 - d * a ≠ 0 := by simpa [mul_comm] using hb
  simp only [← one_div]
  field_simp [hb, hb', hc, hd]
  ring

/-- **Pick's determinant formula**: over any field `K`, if `x, y : Fin n → K` satisfy
`1 - x i * y j ≠ 0` for all `i, j`, then
`det (pickMatrix x y) = (∏ i < j, (x j - x i) * (y j - y i)) / ∏ i j, (1 - x i * y j)`. -/
theorem det_pickMatrix {n : ℕ} {K : Type*} [Field K] (x y : Fin n → K)
    (hxy : ∀ i j : Fin n, 1 - x i * y j ≠ 0) :
    (pickMatrix x y).det =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) * (y j - y i)) /
        (∏ i : Fin n, ∏ j : Fin n, (1 - x i * y j)) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    let e := finOneSumEquiv n
    let M : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) K :=
      (pickMatrix x y).reindex e.symm e.symm
    have hdetM : (pickMatrix x y).det = M.det := by
      simpa [M] using (Matrix.det_reindex_self e.symm (pickMatrix x y)).symm
    let A : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ ↦ (1 - x 0 * y 0)⁻¹
    let B : Matrix (Fin 1) (Fin n) K := Matrix.of fun _ j ↦ (1 - x 0 * y j.succ)⁻¹
    let C : Matrix (Fin n) (Fin 1) K := Matrix.of fun i _ ↦ (1 - x i.succ * y 0)⁻¹
    let x' : Fin n → K := fun i ↦ x i.succ
    let y' : Fin n → K := fun j ↦ y j.succ
    let D : Matrix (Fin n) (Fin n) K := pickMatrix x' y'
    have hM_blocks : M = fromBlocks A B C D := by
      ext (i | i) (j | j) <;>
        simp [M, A, B, C, D, x', y', e, finOneSumEquiv_inl, finOneSumEquiv_inr]
    let G : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ ↦ 1 - x 0 * y 0
    have h00 : 1 - x 0 * y 0 ≠ 0 := hxy 0 0
    have hCGA : C * G * A = C := by
      ext i j
      fin_cases j
      simp only [C, G, A, Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, mul_assoc, mul_inv_cancel₀ h00, mul_one]
    let u : Fin n → K := fun i ↦ (x' i - x 0) * (1 - x' i * y 0)⁻¹
    let v : Fin n → K := fun j ↦ (y' j - y 0) * (1 - x 0 * y' j)⁻¹
    have hschur : D - C * G * B = diagonal u * pickMatrix x' y' * diagonal v := by
      ext i j
      have hi0 : 1 - x' i * y 0 ≠ 0 := hxy i.succ 0
      have h0j : 1 - x 0 * y' j ≠ 0 := hxy 0 j.succ
      have hij : 1 - x' i * y' j ≠ 0 := hxy i.succ j.succ
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, D, C, G, B, u, v, x', y', pickMatrix_apply]
      exact pick_schur_entry (x 0) (x' i) (y 0) (y' j) h0j hi0 hij
    have hdetA : A.det = (1 - x 0 * y 0)⁻¹ := by
      simp [A]
    have hih := ih x' y' (fun i j ↦ hxy i.succ j.succ)
    rw [hdetM, hM_blocks, det_fromBlocks_of_mul_eq_left B D hCGA, hdetA, hschur,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, hih,
      prod_Ioi_finSucc, prod_univ_finSucc]
    simp only [u, v, x', y', Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    have hden00 : 1 - x 0 * y 0 ≠ 0 := hxy 0 0
    have hden0j : (∏ j : Fin n, (1 - x 0 * y j.succ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hxy 0 j.succ
    have hdeni0 : (∏ i : Fin n, (1 - y 0 * x i.succ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ by simpa [mul_comm] using hxy i.succ 0
    have hdenij : (∏ i : Fin n, ∏ j : Fin n, (1 - x i.succ * y j.succ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ hxy i.succ j.succ
    field_simp [hden00, hden0j, hdeni0, hdenij]

/-- **Symmetric Pick determinant formula**: for `x : Fin n → K` over any field `K` with
`1 - x i * x j ≠ 0` for all `i, j`,
`det (pickMatrix x x) = (∏ i < j, (x j - x i) ^ 2) / ∏ i j, (1 - x i * x j)`. -/
theorem det_pickMatrix_self {n : ℕ} {K : Type*} [Field K] (x : Fin n → K)
    (hx : ∀ i j : Fin n, 1 - x i * x j ≠ 0) :
    (pickMatrix x x).det =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) ^ 2) /
        (∏ i : Fin n, ∏ j : Fin n, (1 - x i * x j)) := by
  rw [det_pickMatrix x x hx]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by ring

/-- **Complex Hermitian Pick determinant formula**: for `lam : Fin n → ℂ` with `‖lam i‖ < 1`
for all `i`,
`det (pickMatrix lam (star ∘ lam)) =`
`(∏ i < j, ‖lam j - lam i‖ ^ 2 / ‖1 - lam i * star (lam j)‖ ^ 2) * ∏ i, (1 - ‖lam i‖ ^ 2)⁻¹`. -/
theorem det_pickMatrix_conj {n : ℕ} (lam : Fin n → ℂ) (hlam : ∀ i : Fin n, ‖lam i‖ < 1) :
    (pickMatrix lam (star ∘ lam)).det =
      (((∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          ‖lam j - lam i‖ ^ 2 / ‖1 - lam i * star (lam j)‖ ^ 2) *
        (∏ i : Fin n, (1 - ‖lam i‖ ^ 2)⁻¹)) : ℝ) := by
  have hne : ∀ i j : Fin n, 1 - lam i * star (lam j) ≠ 0 := by
    intro i j h
    have h1 : lam i * star (lam j) = 1 := (sub_eq_zero.mp h).symm
    have hnorm : ‖lam i‖ * ‖lam j‖ = 1 := by
      calc ‖lam i‖ * ‖lam j‖
          = ‖lam i * star (lam j)‖ := by rw [norm_mul, norm_star]
        _ = 1 := by rw [h1, norm_one]
    nlinarith [hlam i, hlam j, norm_nonneg (lam i)]
  rw [det_pickMatrix lam (star ∘ lam) hne]
  dsimp only [Function.comp_apply]
  have hnum :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (lam j - lam i) * (star (lam j) - star (lam i))) =
        ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖lam j - lam i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← star_sub]
    simp only [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hden_split :
      (∏ i : Fin n, ∏ j : Fin n, (1 - lam i * star (lam j))) =
        (∏ i : Fin n, (1 - lam i * star (lam i))) *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            (1 - lam i * star (lam j)) * (1 - lam j * star (lam i))) := by
    have hdiag :
        (∏ i : Fin n, ∏ j : Fin n, (1 - lam i * star (lam j))) =
          (∏ i : Fin n, (1 - lam i * star (lam i))) *
            (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≠ j),
              (1 - lam i * star (lam j))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      refine Finset.prod_congr ?_ fun _ _ ↦ rfl
      ext j
      simp [eq_comm]
    rw [hdiag]
    congr 1
    let f : Fin n → Fin n → ℂ := fun i j ↦ 1 - lam i * star (lam j)
    have hsplit_lt_gt :
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≠ j), f i j) =
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i j) *
            (∏ i : Fin n, ∏ j ∈ Finset.Iio i, f i j) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Finset.prod_union]
      · refine Finset.prod_congr ?_ fun _ _ ↦ rfl
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_Ioi, Finset.mem_Iio]
        exact ⟨fun hne_ij ↦ lt_or_gt_of_ne hne_ij, fun h ↦ h.elim ne_of_lt ne_of_gt⟩
      · exact Finset.disjoint_left.mpr fun j hj1 hj2 ↦
          lt_asymm (Finset.mem_Ioi.mp hj1) (Finset.mem_Iio.mp hj2)
    have hswap :
        (∏ i : Fin n, ∏ j ∈ Finset.Iio i, f i j) =
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f j i) := by
      rw [Finset.prod_sigma', Finset.prod_sigma']
      refine Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi, true_and]
          at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ h
        cases p₁; cases p₂; cases h; rfl
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hq
        exact ⟨⟨q.2, q.1⟩, by simp [hq], rfl⟩
      · intro p _; rfl
    rw [hsplit_lt_gt, hswap, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
  have hden_diag :
      (∏ i : Fin n, (1 - lam i * star (lam i))) =
        ((∏ i : Fin n, (1 - ‖lam i‖ ^ 2) : ℝ) : ℂ) := by
    push_cast
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hden_off :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (1 - lam i * star (lam j)) * (1 - lam j * star (lam i))) =
        ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖1 - lam i * star (lam j)‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    have hconj_eq : 1 - lam j * star (lam i) = star (1 - lam i * star (lam j)) := by
      simp [mul_comm]
    rw [hconj_eq]
    simp only [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hnum, hden_split, hden_diag, hden_off]
  norm_cast
  have hdiag_ne : (∏ i : Fin n, (1 - ‖lam i‖ ^ 2)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    have hi : 0 ≤ ‖lam i‖ := norm_nonneg _
    have hlt : ‖lam i‖ ^ 2 < 1 := by nlinarith [hlam i]
    exact (sub_pos.mpr hlt).ne'
  have hoff_ne :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖1 - lam i * star (lam j)‖ ^ 2) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne i j))
  simp only [Finset.prod_div_distrib, ← one_div]
  field_simp [hdiag_ne, hoff_ne]
  simp

/-- Over a strictly linearly ordered field, a symmetric Pick matrix `PaperLib.Matrix.pickMatrix x x`
with nodes in `(-1, 1)` has strictly positive determinant whenever `x` is injective. -/
theorem det_pickMatrix_pos {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {x : Fin n → K} (hbound : ∀ i : Fin n, -1 < x i ∧ x i < 1) (hx : Function.Injective x) :
    0 < (pickMatrix x x).det := by
  have h1 : ∀ i j : Fin n, 0 < 1 - x i * x j := fun i j ↦ by
    have hi := abs_lt.mpr (hbound i)
    have hj := abs_lt.mpr (hbound j)
    have hprod : |x i * x j| < 1 := by
      rw [abs_mul]
      nlinarith [abs_nonneg (x i), abs_nonneg (x j)]
    linarith [(abs_lt.mp hprod).2]
  rw [det_pickMatrix_self x (fun i j ↦ (h1 i j).ne')]
  refine div_pos ?_ ?_
  · refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_Ioi.mp hj).ne
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr fun h ↦ hij (hx h).symm)
  · exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ h1 i j

end Determinant

/-! ### 3. Concrete rational determinant witnesses -/

section Witnesses

example :
    (pickMatrix ![(0 : ℚ), 1 / 2] ![0, 1 / 2]).det = 1 / 3 ∧
      (pickMatrix ![(1 / 2 : ℚ), 1 / 3] ![1 / 2, 1 / 3]).det = 3 / 50 := by
  have h0 : ∀ i j : Fin 2, 1 - ![(0 : ℚ), 1 / 2] i * ![(0 : ℚ), 1 / 2] j ≠ 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num
  have h1 : ∀ i j : Fin 2,
      1 - ![(1 / 2 : ℚ), 1 / 3] i * ![(1 / 2 : ℚ), 1 / 3] j ≠ 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num
  have hIoi1 : Finset.Ioi (1 : Fin 2) = ∅ := rfl
  refine ⟨?_, ?_⟩
  · rw [det_pickMatrix_self _ h0]
    simp [Fin.prod_univ_two, Fin.Ioi_zero_eq_map, hIoi1]
    norm_num
  · rw [det_pickMatrix_self _ h1]
    simp [Fin.prod_univ_two, Fin.Ioi_zero_eq_map, hIoi1]
    norm_num

end Witnesses

end PaperLib.Matrix
