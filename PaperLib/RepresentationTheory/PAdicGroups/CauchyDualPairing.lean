module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import PaperLib.RepresentationTheory.PAdicGroups.DiagonalSchurWhittaker
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Tactic

/-!
# Cauchy Dual Pairing and Unramified Local Rankin–Selberg Euler Factors

Formalizes Cauchy's determinant identity, partition Schur polynomials in arbitrary rank `n`, the
Macdonald–Littlewood Cauchy identity on the open polydisk in `ℂ^n × ℂ^n`, and the degree-`n^2`
unramified local Rankin–Selberg Euler factor on `GL_n × GL_n`.

## References
* H. Jacquet and J. A. Shalika (1981), *Amer. J. Math.* 103, 499–558, Proposition 2.3.
* D. Bump (1997), *Automorphic Forms and Representations*, Cambridge Stud. Adv. Math. 55,
  Proposition 3.8.1 and Theorem 4.6.5.
* T. Shintani (1976), *Proc. Japan Acad.* 52, 180–182, Theorem 1.
* I. G. Macdonald (1995), *Symmetric Functions and Hall Polynomials*, 2nd ed., Ch. I, §4.
-/

@[expose] public section

noncomputable section

namespace RepresentationTheory.PAdicGroups.CauchyDualPairing

open RepresentationTheory.PAdicGroups.DiagonalSchurWhittaker

universe u

/-! ### 1. Vandermonde Factors, Degree-`n^2` Euler Factors, and Cauchy's Determinant Identity -/

/-- Pairwise distinctness of an `n`-tuple of spectral or Satake parameters. -/
def IsRegularEigen {n : ℕ} {K : Type u} (x : Fin n → K) : Prop :=
  ∀ i j : Fin n, i ≠ j → x i ≠ x j

/-- The Vandermonde product `∏_{i < j} (x_i - x_j)` of an `n`-tuple `x`. -/
def vandermondeFactor {n : ℕ} {K : Type u} [CommRing K] (x : Fin n → K) : K :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j)

/-- The polynomial Euler denominator `∏_{i, j} (1 - x_i y_j)` of two `n`-tuples `x` and `y`. -/
def eulerPairDenom {n : ℕ} {K : Type u} [CommRing K] (x y : Fin n → K) : K :=
  ∏ i : Fin n, ∏ j : Fin n, (1 - x i * y j)

/-- The reciprocal degree-`n^2` Euler factor `∏_{i, j} (1 - x_i y_j)⁻¹` over a field. -/
def eulerPairFactor {n : ℕ} {K : Type u} [Field K] (x y : Fin n → K) : K :=
  ∏ i : Fin n, ∏ j : Fin n, (1 - x i * y j)⁻¹

/-- The `n × n` Cauchy kernel matrix with `(i, j)`-entry `(1 - x_i y_j)⁻¹`. -/
def cauchyKernelMatrix {n : ℕ} {K : Type u} [Field K]
    (x y : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of (fun i j => (1 - x i * y j)⁻¹)

/-- Unfolding characterization of `IsRegularEigen`. -/
@[scoped simp]
theorem isRegularEigen_def {n : ℕ} {K : Type u} (x : Fin n → K) :
    IsRegularEigen x ↔ ∀ i j : Fin n, i ≠ j → x i ≠ x j := Iff.rfl

/-- Regularity of a spectral tuple is equivalent to injectivity of `x : Fin n → K`. -/
theorem isRegularEigen_iff_injective {n : ℕ} {K : Type u} (x : Fin n → K) :
    IsRegularEigen x ↔ Function.Injective x := by
  refine ⟨fun hreg i j hxeq => ?_, fun hinj i j hij hxeq => hij (hinj hxeq)⟩
  by_contra hij
  exact hreg i j hij hxeq

/-- Regularity of spectral parameters is preserved under symmetric-group permutations. -/
theorem isRegularEigen_comp_perm {n : ℕ} {K : Type u}
    {x : Fin n → K} (hx : IsRegularEigen x) (w : Equiv.Perm (Fin n)) :
    IsRegularEigen (x ∘ ⇑w) :=
  (isRegularEigen_iff_injective _).mpr (((isRegularEigen_iff_injective _).mp hx).comp w.injective)

private theorem sign_cast_sq {n : ℕ} {K : Type u} [CommRing K] (w : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign w : ℤ) : K) * ((Equiv.Perm.sign w : ℤ) : K) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign w) with h | h
  · rw [h]
    simp
  · rw [h]
    simp
private theorem sign_cast_ne_zero {n : ℕ} {K : Type u} [Field K] (w : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign w : ℤ) : K) ≠ 0 :=
  fun h => one_ne_zero (by rw [← sign_cast_sq (K := K) w, h, zero_mul])
private theorem vandermondeFactor_eq_ite_prod {n : ℕ} {K : Type u} [CommRing K] (x : Fin n → K) :
    vandermondeFactor x = ∏ i : Fin n, ∏ j : Fin n, if i < j then x i - x j else 1 := by
  unfold vandermondeFactor
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [← Finset.prod_filter]
  exact Finset.prod_congr (Finset.ext (fun _ => by simp)) (fun _ _ => rfl)

/-- Recursive peel-off formula separating the last coordinate in `vandermondeFactor`. -/
theorem vandermondeFactor_succ_last {n : ℕ} {K : Type u} [CommRing K] (x : Fin (n + 1) → K) :
    vandermondeFactor x =
      vandermondeFactor (x ∘ Fin.castSucc) * ∏ i : Fin n, (x i.castSucc - x (Fin.last n)) := by
  rw [vandermondeFactor_eq_ite_prod x, vandermondeFactor_eq_ite_prod (x ∘ Fin.castSucc),
    Fin.prod_univ_castSucc]
  have hlast := Finset.prod_eq_one (s := Finset.univ) (f := fun j : Fin (n + 1) =>
    if Fin.last n < j then x (Fin.last n) - x j else 1)
    (fun j _ => by simp [not_lt_of_ge (Fin.le_last j)])
  rw [hlast, mul_one, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Fin.prod_univ_castSucc]
  simp [Fin.castSucc_lt_last i]

/-- The Vandermonde factor equals `det (x_i^{n - 1 - j})_{i, j}`. -/
theorem vandermondeFactor_eq_det_rev {n : ℕ} {K : Type u} [CommRing K] (x : Fin n → K) :
    vandermondeFactor x = (Matrix.of (fun i j : Fin n => x i ^ (Fin.rev j).val)).det := by
  have hmat : Matrix.of (fun i j : Fin n => x i ^ (Fin.rev j).val) =
      ((Matrix.vandermonde (x ∘ Fin.rev)).submatrix Fin.revPerm id).submatrix id Fin.revPerm :=
    Matrix.ext (fun _ _ => by simp [Matrix.vandermonde])
  rw [hmat, Matrix.det_permute', Matrix.det_permute, ← mul_assoc, sign_cast_sq, one_mul,
    Matrix.det_vandermonde]
  dsimp only [Function.comp_apply]
  have hrhs : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x (Fin.rev j) - x (Fin.rev i))) =
      ∏ i : Fin n, ∏ j : Fin n, if i < j then x (Fin.rev j) - x (Fin.rev i) else 1 := by
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← Finset.prod_filter]
    exact Finset.prod_congr (Finset.ext (fun _ => by simp)) (fun _ _ => rfl)
  rw [hrhs, vandermondeFactor_eq_ite_prod, ← Equiv.prod_comp Fin.revPerm (fun i =>
    ∏ j : Fin n, if i < j then x (Fin.rev j) - x (Fin.rev i) else 1)]
  have hinner := fun b : Fin n => (Equiv.prod_comp Fin.revPerm (fun j =>
    if Fin.revPerm b < j then x (Fin.rev j) - x (Fin.rev (Fin.revPerm b)) else 1)).symm
  simp_rw [hinner]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl (fun _ _ => Finset.prod_congr rfl (fun _ _ => ?_))
  simp [Fin.revPerm_apply, Fin.rev_lt_rev]

/-- Over a field, `vandermondeFactor x` is nonzero if and only if `x` is regular. -/
theorem vandermondeFactor_ne_zero_iff {n : ℕ} {K : Type u} [Field K] (x : Fin n → K) :
    vandermondeFactor x ≠ 0 ↔ IsRegularEigen x := by
  rw [isRegularEigen_iff_injective, vandermondeFactor_eq_det_rev]
  have hmat : Matrix.of (fun i j : Fin n => x i ^ (Fin.rev j).val) =
      (Matrix.vandermonde x).submatrix id Fin.revPerm := by
    ext i j
    simp [Matrix.vandermonde]
  rw [hmat, Matrix.det_permute', mul_ne_zero_iff_left (sign_cast_ne_zero Fin.revPerm)]
  exact Matrix.det_vandermonde_ne_zero_iff

/-- Coalescing coordinates force `vandermondeFactor x = 0`. -/
theorem vandermondeFactor_eq_zero_of_eq {n : ℕ} {K : Type u} [CommRing K]
    {x : Fin n → K} {i j : Fin n} (hij : i ≠ j) (hxeq : x i = x j) : vandermondeFactor x = 0 := by
  rw [vandermondeFactor_eq_det_rev]
  exact Matrix.det_zero_of_row_eq hij (funext (fun _ => by simp [hxeq]))

/-- Symmetric-group skew-symmetry of `vandermondeFactor`. -/
theorem vandermondeFactor_comp_perm {n : ℕ} {K : Type u} [CommRing K]
    (x : Fin n → K) (w : Equiv.Perm (Fin n)) :
    vandermondeFactor (x ∘ ⇑w) = ((Equiv.Perm.sign w : ℤ) : K) * vandermondeFactor x := by
  rw [vandermondeFactor_eq_det_rev (x ∘ ⇑w), vandermondeFactor_eq_det_rev x]
  exact Matrix.det_permute w (Matrix.of (fun i j : Fin n => x i ^ (Fin.rev j).val))

/-- Homogeneous scaling of degree `n.choose 2` for `vandermondeFactor`. -/
theorem vandermondeFactor_mul_const {n : ℕ} {K : Type u} [CommRing K] (x : Fin n → K) (c : K) :
    vandermondeFactor (fun i => x i * c) = c ^ Nat.choose n 2 * vandermondeFactor x := by
  induction n with
  | zero => simp [vandermondeFactor]
  | succ n ih =>
    rw [vandermondeFactor_succ_last, vandermondeFactor_succ_last]
    have hcomp : ((fun i => x i * c) ∘ Fin.castSucc) = fun i : Fin n => (x ∘ Fin.castSucc) i * c :=
      rfl
    rw [hcomp, ih (x ∘ Fin.castSucc)]
    have hfac : ∀ i : Fin n,
        x i.castSucc * c - x (Fin.last n) * c = c * (x i.castSucc - x (Fin.last n)) :=
      fun _ => by ring
    simp_rw [hfac]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
      Nat.choose_succ_succ, Nat.choose_one_right, pow_add]
    ring

/-- Entry formula for `cauchyKernelMatrix`. -/
@[scoped simp]
theorem cauchyKernelMatrix_apply {n : ℕ} {K : Type u} [Field K]
    (x y : Fin n → K) (i j : Fin n) : cauchyKernelMatrix x y i j = (1 - x i * y j)⁻¹ := rfl

/-- Transposing `cauchyKernelMatrix x y` exchanges the spectral tuples `x` and `y`. -/
theorem cauchyKernelMatrix_transpose {n : ℕ} {K : Type u} [Field K] (x y : Fin n → K) :
    (cauchyKernelMatrix x y).transpose = cauchyKernelMatrix y x := by
  ext i j
  simp [cauchyKernelMatrix, mul_comm]

/-- Symmetry of the polynomial Euler denominator `eulerPairDenom`. -/
theorem eulerPairDenom_comm {n : ℕ} {K : Type u} [CommRing K] (x y : Fin n → K) :
    eulerPairDenom x y = eulerPairDenom y x := by
  unfold eulerPairDenom
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl (fun _ _ => Finset.prod_congr rfl (fun _ _ => by ring))

/-- Nonvanishing of `eulerPairDenom` when every pairwise factor `1 - x_i y_j` is nonzero. -/
theorem eulerPairDenom_ne_zero {n : ℕ} {K : Type u} [Field K]
    {x y : Fin n → K} (hxy : ∀ i j : Fin n, 1 - x i * y j ≠ 0) : eulerPairDenom x y ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mpr (fun j _ => hxy i j))

/-- The reciprocal Euler factor equals `(eulerPairDenom x y)⁻¹`. -/
theorem eulerPairFactor_eq_inv_denom {n : ℕ} {K : Type u} [Field K] (x y : Fin n → K) :
    eulerPairFactor x y = (eulerPairDenom x y)⁻¹ := by
  unfold eulerPairFactor eulerPairDenom
  simp [Finset.prod_inv_distrib]

/-- Exact multiplicative inversion between `eulerPairFactor` and `eulerPairDenom`. -/
theorem eulerPairFactor_mul_denom {n : ℕ} {K : Type u} [Field K]
    {x y : Fin n → K} (hxy : ∀ i j : Fin n, 1 - x i * y j ≠ 0) :
    eulerPairFactor x y * eulerPairDenom x y = 1 :=
  (eulerPairFactor_eq_inv_denom x y).symm ▸ inv_mul_cancel₀ (eulerPairDenom_ne_zero hxy)

/-- Nonvanishing of `eulerPairFactor` away from the hyperplanes `x_i y_j = 1`. -/
theorem eulerPairFactor_ne_zero {n : ℕ} {K : Type u} [Field K]
    {x y : Fin n → K} (hxy : ∀ i j : Fin n, 1 - x i * y j ≠ 0) : eulerPairFactor x y ≠ 0 :=
  (eulerPairFactor_eq_inv_denom x y).symm ▸ inv_ne_zero (eulerPairDenom_ne_zero hxy)

/-- Symmetry of `eulerPairFactor` in the pair `(x, y)`. -/
theorem eulerPairFactor_comm {n : ℕ} {K : Type u} [Field K] (x y : Fin n → K) :
    eulerPairFactor x y = eulerPairFactor y x := by
  rw [eulerPairFactor_eq_inv_denom, eulerPairFactor_eq_inv_denom, eulerPairDenom_comm]

/-- Independent `S_n × S_n` permutation invariance of `eulerPairFactor`. -/
theorem eulerPairFactor_comp_perm {n : ℕ} {K : Type u} [Field K]
    (x y : Fin n → K) (u v : Equiv.Perm (Fin n)) :
    eulerPairFactor (x ∘ ⇑u) (y ∘ ⇑v) = eulerPairFactor x y := by
  unfold eulerPairFactor
  dsimp only [Function.comp_apply]
  rw [Equiv.prod_comp u (fun i => ∏ j : Fin n, (1 - x i * y (v j))⁻¹)]
  exact Finset.prod_congr rfl (fun i _ => Equiv.prod_comp v (fun j => (1 - x i * y j)⁻¹))

private theorem eulerPairFactor_succ_last {n : ℕ} {K : Type u} [Field K] (x y : Fin (n + 1) → K) :
    eulerPairFactor x y =
      eulerPairFactor (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) *
        (∏ i : Fin n, (1 - x i.castSucc * y (Fin.last n))⁻¹) *
        (∏ j : Fin n, (1 - x (Fin.last n) * y j.castSucc)⁻¹) *
        (1 - x (Fin.last n) * y (Fin.last n))⁻¹ := by
  unfold eulerPairFactor
  dsimp only [Function.comp_apply]
  rw [Fin.prod_univ_castSucc]
  simp_rw [Fin.prod_univ_castSucc]
  rw [Finset.prod_mul_distrib]
  ring

private def upperElimMatrix {n : ℕ} {K : Type u} [Field K]
    (x y : Fin (n + 1) → K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun p q =>
    if p = q then 1
    else if q = Fin.last n then
      -((1 - x (Fin.last n) * y (Fin.last n)) / (1 - x p * y (Fin.last n)))
    else 0
private theorem upperElimMatrix_apply {n : ℕ} {K : Type u} [Field K]
    (x y : Fin (n + 1) → K) (p q : Fin (n + 1)) :
    upperElimMatrix x y p q =
      if p = q then 1
      else if q = Fin.last n then
        -((1 - x (Fin.last n) * y (Fin.last n)) / (1 - x p * y (Fin.last n)))
      else 0 := rfl
private theorem det_upperElimMatrix {n : ℕ} {K : Type u} [Field K] (x y : Fin (n + 1) → K) :
    (upperElimMatrix x y).det = 1 := by
  have htri : (upperElimMatrix x y).IsUpperTriangular := by
    intro p q hpq
    have hpneq : p ≠ q := ne_of_gt hpq
    have hqne : q ≠ Fin.last n := ne_of_lt (lt_of_lt_of_le hpq (Fin.le_last p))
    simp [upperElimMatrix, hpneq, hqne]
  rw [Matrix.det_of_isUpperTriangular htri]
  exact Finset.prod_eq_one (fun p _ => by simp [upperElimMatrix])
private theorem upperElim_mul_cauchy {n : ℕ} {K : Type u} [Field K]
    (x y : Fin (n + 1) → K) (i : Fin n) (q : Fin (n + 1)) :
    (upperElimMatrix x y * cauchyKernelMatrix x y) i.castSucc q =
      (1 - x i.castSucc * y q)⁻¹ -
        ((1 - x (Fin.last n) * y (Fin.last n)) / (1 - x i.castSucc * y (Fin.last n))) *
          (1 - x (Fin.last n) * y q)⁻¹ := by
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  have hsum_i : (∑ k : Fin n,
      upperElimMatrix x y i.castSucc k.castSucc * cauchyKernelMatrix x y k.castSucc q) =
        (1 - x i.castSucc * y q)⁻¹ := by
    rw [Finset.sum_eq_single i]
    · rw [upperElimMatrix_apply, cauchyKernelMatrix_apply]
      simp
    · intro k _ hki
      rw [upperElimMatrix_apply]
      simp [Fin.castSucc_inj.not.mpr hki.symm, ne_of_lt (Fin.castSucc_lt_last k)]
    · intro hi_abs
      exact False.elim (hi_abs (Finset.mem_univ i))
  rw [hsum_i, upperElimMatrix_apply, cauchyKernelMatrix_apply]
  have hiL : i.castSucc ≠ Fin.last n := ne_of_lt (Fin.castSucc_lt_last i)
  simp only [hiL, ↓reduceIte]
  ring

/-- **Cauchy's Determinant Identity**: for `x, y : Fin n → K` over a field `K` with
`1 - x_i y_j ≠ 0`, `det((1 - x_i y_j)⁻¹) = Δ(x) Δ(y) ∏_{i, j} (1 - x_i y_j)⁻¹`
(Macdonald 1995, Ch. I §4, Bump 1997, Prop. 3.8.1). -/
theorem det_cauchyKernelMatrix {n : ℕ} {K : Type u} [Field K]
    (x y : Fin n → K) (hxy : ∀ i j : Fin n, 1 - x i * y j ≠ 0) :
    (cauchyKernelMatrix x y).det =
      vandermondeFactor x * vandermondeFactor y * eulerPairFactor x y := by
  induction n with
  | zero => simp [cauchyKernelMatrix, vandermondeFactor, eulerPairFactor]
  | succ n ih =>
    let L : Fin (n + 1) := Fin.last n
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) K := upperElimMatrix x y * cauchyKernelMatrix x y
    have hdetBA : B.det = (cauchyKernelMatrix x y).det := by
      dsimp only [B]
      rw [Matrix.det_mul, det_upperElimMatrix x y, one_mul]
    have hBL : B L L = (1 - x L * y L)⁻¹ := by
      change (upperElimMatrix x y * cauchyKernelMatrix x y) L L = (1 - x L * y L)⁻¹
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      have hsum0 : (∑ i : Fin n,
          upperElimMatrix x y L i.castSucc * cauchyKernelMatrix x y i.castSucc L) = 0 := by
        refine Finset.sum_eq_zero (fun i _ => ?_)
        rw [upperElimMatrix_apply]
        have h1 : L ≠ i.castSucc := ne_of_gt (Fin.castSucc_lt_last i)
        have h2 : i.castSucc ≠ Fin.last n := ne_of_lt (Fin.castSucc_lt_last i)
        simp [h1, h2]
      rw [hsum0, zero_add, upperElimMatrix_apply, cauchyKernelMatrix_apply]
      simp [L]
    have hBcolL : ∀ i : Fin n, B i.castSucc L = 0 := by
      intro i
      change (upperElimMatrix x y * cauchyKernelMatrix x y) i.castSucc L = 0
      rw [upperElim_mul_cauchy]
      dsimp only [L]
      have hLL : 1 - y (Fin.last n) * x (Fin.last n) ≠ 0 := by
        rw [mul_comm]
        exact hxy (Fin.last n) (Fin.last n)
      have hiLast : 1 - x i.castSucc * y (Fin.last n) ≠ 0 := hxy i.castSucc (Fin.last n)
      field_simp [hLL, hiLast]
      ring
    have hBsub : ∀ i j : Fin n,
        B i.castSucc j.castSucc =
          ((x i.castSucc - x L) / (1 - x i.castSucc * y L)) *
            (((y j.castSucc - y L) / (1 - x L * y j.castSucc)) *
              cauchyKernelMatrix (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) i j) := by
      intro i j
      change (upperElimMatrix x y * cauchyKernelMatrix x y) i.castSucc j.castSucc = _
      rw [upperElim_mul_cauchy, cauchyKernelMatrix_apply]
      dsimp only [Function.comp_apply, L]
      have h1 : 1 - x i.castSucc * y j.castSucc ≠ 0 := hxy i.castSucc j.castSucc
      have h2 : 1 - x i.castSucc * y (Fin.last n) ≠ 0 := hxy i.castSucc (Fin.last n)
      have h3 : 1 - y j.castSucc * x (Fin.last n) ≠ 0 := by
        rw [mul_comm]
        exact hxy (Fin.last n) j.castSucc
      field_simp [h1, h2, h3]
      ring
    rw [← hdetBA, Matrix.det_succ_column B L, Fin.sum_univ_castSucc]
    have hzero_sum : (∑ i : Fin n,
        (-1 : K) ^ (i.castSucc.val + L.val) * B i.castSucc L *
          (B.submatrix i.castSucc.succAbove L.succAbove).det) = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rw [hBcolL i]
      ring
    rw [hzero_sum, zero_add, hBL, Even.neg_one_pow ⟨L.val, by omega⟩, one_mul, Fin.succAbove_last]
    let rVec : Fin n → K := fun i => (x i.castSucc - x L) / (1 - x i.castSucc * y L)
    let cVec : Fin n → K := fun j => (y j.castSucc - y L) / (1 - x L * y j.castSucc)
    let M1 : Matrix (Fin n) (Fin n) K := cauchyKernelMatrix (x ∘ Fin.castSucc) (y ∘ Fin.castSucc)
    let M2 : Matrix (Fin n) (Fin n) K := Matrix.of (fun i j : Fin n => cVec j * M1 i j)
    have hsub_eq : B.submatrix Fin.castSucc Fin.castSucc =
        Matrix.of (fun i j : Fin n => rVec i * M2 i j) := Matrix.ext hBsub
    rw [hsub_eq, Matrix.det_mul_column rVec M2, Matrix.det_mul_row cVec M1]
    dsimp only [M1, rVec, cVec]
    rw [ih (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) (fun i j => hxy i.castSucc j.castSucc)]
    simp_rw [div_eq_mul_inv]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, vandermondeFactor_succ_last x,
      vandermondeFactor_succ_last y, eulerPairFactor_succ_last x y]
    dsimp only [L]
    ring

/-- Invertibility criterion for the Cauchy kernel matrix over a field. -/
theorem isUnit_cauchyKernelMatrix_iff {n : ℕ} {K : Type u} [Field K]
    {x y : Fin n → K} (hxy : ∀ i j : Fin n, 1 - x i * y j ≠ 0) :
    IsUnit (cauchyKernelMatrix x y).det ↔ IsRegularEigen x ∧ IsRegularEigen y := by
  rw [isUnit_iff_ne_zero, det_cauchyKernelMatrix x y hxy, mul_ne_zero_iff, mul_ne_zero_iff,
    vandermondeFactor_ne_zero_iff, vandermondeFactor_ne_zero_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, eulerPairFactor_ne_zero hxy⟩⟩

/-! ### 2. Shifted Staircase Exponents and Partition Schur Polynomials -/

/-- Total weight (degree) `|f| = ∑_i f_i` of a nonnegative exponent tuple `f : Fin n → ℕ`. -/
def partDegree {n : ℕ} (f : Fin n → ℕ) : ℕ := ∑ i : Fin n, f i

/-- Staircase-shifted exponent `f_i + (n - 1 - i)` realized subtraction-free via `Fin.rev`. -/
def shiftedExp {n : ℕ} (f : Fin n → ℕ) (i : Fin n) : ℕ := f i + (Fin.rev i).val

/-- The `n × n` bialternant power matrix `(α_i^{f_j + n - 1 - j})_{i, j}`. -/
def partPowerMatrix {n : ℕ} {K : Type u} [CommRing K]
    (f : Fin n → ℕ) (alpha : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of (fun i j => alpha i ^ shiftedExp f j)

/-- Weyl bialternant numerator `∑_{w ∈ S_n} sgn(w) ∏_i α_{w(i)}^{f_i + n - 1 - i}`. -/
def weylPartNum {n : ℕ} {K : Type u} [CommRing K] (f : Fin n → ℕ) (alpha : Fin n → K) : K :=
  ∑ w : Equiv.Perm (Fin n),
    ((Equiv.Perm.sign w : ℤ) : K) * ∏ i : Fin n, alpha (w i) ^ shiftedExp f i

/-- Partition Schur polynomial `s_f(α) = a_{f + δ}(α) / Δ(α)` over a field. -/
def partSchur {n : ℕ} {K : Type u} [Field K] (f : Fin n → ℕ) (alpha : Fin n → K) : K :=
  weylPartNum f alpha / vandermondeFactor alpha

/-- The zero tuple has partition degree `0`. -/
@[scoped simp]
theorem partDegree_zero {n : ℕ} : partDegree (0 : Fin n → ℕ) = 0 := by simp [partDegree]

/-- A nonnegative tuple has partition degree `0` if and only if it is identically `0`. -/
theorem partDegree_eq_zero_iff {n : ℕ} (f : Fin n → ℕ) : partDegree f = 0 ↔ f = 0 := by
  unfold partDegree
  rw [Finset.sum_eq_zero_iff]
  refine ⟨fun hf => funext (fun i => hf i (Finset.mem_univ i)), fun hf i _ => ?_⟩
  rw [hf]
  rfl

/-- Permutation invariance of `partDegree`. -/
theorem partDegree_comp_perm {n : ℕ} (f : Fin n → ℕ) (w : Equiv.Perm (Fin n)) :
    partDegree (f ∘ ⇑w) = partDegree f := Equiv.sum_comp w f

/-- On the zero partition, `shiftedExp` reduces to `(Fin.rev i).val`. -/
@[scoped simp]
theorem shiftedExp_zero {n : ℕ} (i : Fin n) : shiftedExp (0 : Fin n → ℕ) i = (Fin.rev i).val := by
  simp [shiftedExp]

/-- If `f` is antitone (`f_0 ≥ f_1 ≥ ⋯ ≥ f_{n-1}`), then `shiftedExp f` is strictly antitone. -/
theorem strictAnti_shiftedExp {n : ℕ} {f : Fin n → ℕ} (hf : Antitone f) :
    StrictAnti (shiftedExp f) := by
  intro i j hij
  unfold shiftedExp
  have hfle : f j ≤ f i := hf (le_of_lt hij)
  have hrev : (Fin.rev j).val < (Fin.rev i).val := Fin.rev_lt_rev.mpr hij
  omega

private theorem sum_fin_val_eq_choose {n : ℕ} : (∑ i : Fin n, i.val) = Nat.choose n 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Total sum of the staircase-shifted exponents equals `|f| + n.choose 2`. -/
theorem sum_shiftedExp_eq_degree_add_choose {n : ℕ} (f : Fin n → ℕ) :
    (∑ i : Fin n, shiftedExp f i) = partDegree f + Nat.choose n 2 := by
  unfold shiftedExp partDegree
  have hrev : (∑ i : Fin n, (Fin.rev i).val) = ∑ i : Fin n, i.val :=
    Equiv.sum_comp Fin.revPerm (fun i : Fin n => i.val)
  rw [Finset.sum_add_distrib, hrev, sum_fin_val_eq_choose]

/-- Entry formula for `partPowerMatrix`. -/
@[scoped simp]
theorem partPowerMatrix_apply {n : ℕ} {K : Type u} [CommRing K]
    (f : Fin n → ℕ) (alpha : Fin n → K) (i j : Fin n) :
    partPowerMatrix f alpha i j = alpha i ^ shiftedExp f j := rfl

/-- Bialternant determinant representation `weylPartNum f alpha = det(partPowerMatrix f alpha)`. -/
theorem weylPartNum_eq_det_partPowerMatrix {n : ℕ} {K : Type u} [CommRing K]
    (f : Fin n → ℕ) (alpha : Fin n → K) :
    weylPartNum f alpha = (partPowerMatrix f alpha).det := by
  unfold weylPartNum
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Units.smul_def, zsmul_eq_mul]
  rfl

/-- At `f = 0`, the Weyl bialternant numerator equals `vandermondeFactor alpha`. -/
theorem weylPartNum_zero_eq_vandermonde {n : ℕ} {K : Type u} [CommRing K] (alpha : Fin n → K) :
    weylPartNum (0 : Fin n → ℕ) alpha = vandermondeFactor alpha := by
  rw [weylPartNum_eq_det_partPowerMatrix, vandermondeFactor_eq_det_rev]
  exact congr_arg Matrix.det (Matrix.ext (fun _ _ => by simp [partPowerMatrix]))

/-- Symmetric-group skew-symmetry of `weylPartNum`. -/
theorem weylPartNum_comp_perm {n : ℕ} {K : Type u} [CommRing K]
    (f : Fin n → ℕ) (alpha : Fin n → K) (w : Equiv.Perm (Fin n)) :
    weylPartNum f (alpha ∘ ⇑w) = ((Equiv.Perm.sign w : ℤ) : K) * weylPartNum f alpha := by
  rw [weylPartNum_eq_det_partPowerMatrix, weylPartNum_eq_det_partPowerMatrix]
  exact Matrix.det_permute w (partPowerMatrix f alpha)

/-- Homogeneous scaling of `weylPartNum` of total degree `|f| + n.choose 2`. -/
theorem weylPartNum_mul_const {n : ℕ} {K : Type u} [CommRing K]
    (f : Fin n → ℕ) (alpha : Fin n → K) (c : K) :
    weylPartNum f (fun i => alpha i * c) =
      c ^ (partDegree f + Nat.choose n 2) * weylPartNum f alpha := by
  rw [weylPartNum_eq_det_partPowerMatrix, weylPartNum_eq_det_partPowerMatrix]
  let M : Matrix (Fin n) (Fin n) K := partPowerMatrix f alpha
  have hmat : partPowerMatrix f (fun i => alpha i * c) =
      Matrix.of (fun i j : Fin n => c ^ shiftedExp f j * M i j) := by
    ext i j
    rw [partPowerMatrix_apply, Matrix.of_apply, mul_pow, mul_comm]
    rfl
  rw [hmat, Matrix.det_mul_row (fun j => c ^ shiftedExp f j) M,
    Finset.prod_pow_eq_pow_sum, sum_shiftedExp_eq_degree_add_choose]

/-- Coalescing spectral coordinates force `weylPartNum f alpha = 0` for every exponent tuple `f`. -/
theorem weylPartNum_eq_zero_of_eq {n : ℕ} {K : Type u} [CommRing K]
    (f : Fin n → ℕ) {alpha : Fin n → K} {i j : Fin n} (hij : i ≠ j) (haeq : alpha i = alpha j) :
    weylPartNum f alpha = 0 := by
  rw [weylPartNum_eq_det_partPowerMatrix]
  exact Matrix.det_zero_of_row_eq hij (funext (fun _ => by simp [partPowerMatrix, haeq]))

/-- Uniform translation `f_i ↦ f_i + d` multiplies `weylPartNum` by `(∏_i α_i)^d`. -/
theorem weylPartNum_add_const {n : ℕ} {K : Type u} [CommRing K]
    (f : Fin n → ℕ) (d : ℕ) (alpha : Fin n → K) :
    weylPartNum (fun i => f i + d) alpha = (∏ i : Fin n, alpha i) ^ d * weylPartNum f alpha := by
  rw [weylPartNum_eq_det_partPowerMatrix, weylPartNum_eq_det_partPowerMatrix]
  let M : Matrix (Fin n) (Fin n) K := partPowerMatrix f alpha
  have hmat : partPowerMatrix (fun i => f i + d) alpha =
      Matrix.of (fun i j : Fin n => alpha i ^ d * M i j) := by
    ext i j
    rw [partPowerMatrix_apply, Matrix.of_apply]
    change alpha i ^ shiftedExp (fun i => f i + d) j = alpha i ^ d * partPowerMatrix f alpha i j
    rw [partPowerMatrix_apply]
    unfold shiftedExp
    have hexp : f j + d + (Fin.rev j).val = d + (f j + (Fin.rev j).val) := by omega
    rw [hexp, pow_add]
  rw [hmat, Matrix.det_mul_column (fun i => alpha i ^ d) M, Finset.prod_pow]

/-- Clearing the Vandermonde denominator in `partSchur f alpha` at regular parameters. -/
theorem partSchur_mul_vandermonde {n : ℕ} {K : Type u} [Field K]
    (f : Fin n → ℕ) {alpha : Fin n → K} (ha : IsRegularEigen alpha) :
    partSchur f alpha * vandermondeFactor alpha = weylPartNum f alpha :=
  div_mul_cancel₀ (weylPartNum f alpha) ((vandermondeFactor_ne_zero_iff alpha).mpr ha)

/-- Bialternant determinant quotient formula for `partSchur` at regular spectral parameters. -/
theorem partSchur_eq_det_div_vandermonde {n : ℕ} {K : Type u} [Field K]
    (f : Fin n → ℕ) {alpha : Fin n → K} (ha : IsRegularEigen alpha) :
    partSchur f alpha = (partPowerMatrix f alpha).det / vandermondeFactor alpha ∧
      vandermondeFactor alpha ≠ 0 :=
  ⟨congrArg (· / vandermondeFactor alpha) (weylPartNum_eq_det_partPowerMatrix f alpha),
    (vandermondeFactor_ne_zero_iff alpha).mpr ha⟩

/-- On the zero partition `f = 0`, `s_0(α) = 1` for every regular tuple `α`. -/
theorem partSchur_zero {n : ℕ} {K : Type u} [Field K]
    {alpha : Fin n → K} (ha : IsRegularEigen alpha) : partSchur (0 : Fin n → ℕ) alpha = 1 := by
  unfold partSchur
  rw [weylPartNum_zero_eq_vandermonde]
  exact div_self ((vandermondeFactor_ne_zero_iff alpha).mpr ha)

/-- Symmetric-group `S_n`-invariance of `partSchur` on regular tuples. -/
theorem partSchur_comp_perm {n : ℕ} {K : Type u} [Field K]
    (f : Fin n → ℕ) {alpha : Fin n → K} (ha : IsRegularEigen alpha) (w : Equiv.Perm (Fin n)) :
    partSchur f (alpha ∘ ⇑w) = partSchur f alpha := by
  have hvne : vandermondeFactor alpha ≠ 0 := (vandermondeFactor_ne_zero_iff alpha).mpr ha
  have hwne : vandermondeFactor (alpha ∘ ⇑w) ≠ 0 := by
    rw [vandermondeFactor_comp_perm]
    exact mul_ne_zero (sign_cast_ne_zero w) hvne
  rw [partSchur, div_eq_iff hwne, partSchur, weylPartNum_comp_perm, vandermondeFactor_comp_perm,
    ← mul_assoc, mul_comm (weylPartNum f alpha / vandermondeFactor alpha), mul_assoc,
    div_mul_cancel₀ _ hvne]

/-- Homogeneous scaling `s_f(c α) = c^{|f|} s_f(α)` for regular tuples and `c ≠ 0`. -/
theorem partSchur_mul_const {n : ℕ} {K : Type u} [Field K]
    (f : Fin n → ℕ) {alpha : Fin n → K} (ha : IsRegularEigen alpha) {c : K} (hc : c ≠ 0) :
    partSchur f (fun i => alpha i * c) = c ^ partDegree f * partSchur f alpha := by
  have hvne : vandermondeFactor alpha ≠ 0 := (vandermondeFactor_ne_zero_iff alpha).mpr ha
  have hcch : c ^ Nat.choose n 2 ≠ 0 := pow_ne_zero (Nat.choose n 2) hc
  unfold partSchur
  rw [weylPartNum_mul_const, vandermondeFactor_mul_const, pow_add]
  field_simp [hvne, hcch]

/-- Determinant-twist shift `s_{f + (d,…,d)}(α) = (∏_i α_i)^d s_f(α)` (Bump 1997, Prop. 3.8.1). -/
theorem partSchur_add_const {n : ℕ} {K : Type u} [Field K]
    (f : Fin n → ℕ) (d : ℕ) {alpha : Fin n → K} (ha : IsRegularEigen alpha) :
    partSchur (fun i => f i + d) alpha = (∏ i : Fin n, alpha i) ^ d * partSchur f alpha := by
  have hvne : vandermondeFactor alpha ≠ 0 := (vandermondeFactor_ne_zero_iff alpha).mpr ha
  unfold partSchur
  rw [weylPartNum_add_const]
  field_simp [hvne]

/-! ### 3. Open Polydisk Convergence and the Macdonald–Littlewood Cauchy Identity -/

/-- Open polydisk condition `‖α_i β_j X‖ < 1` for all `i, j ∈ Fin n`. -/
def IsPolydiskPair {n : ℕ} (alpha beta : Fin n → ℂ) (X : ℂ) : Prop :=
  ∀ i j : Fin n, ‖alpha i * beta j * X‖ < 1

/-- Unfolding characterization of `IsPolydiskPair`. -/
@[scoped simp]
theorem isPolydiskPair_def {n : ℕ} (alpha beta : Fin n → ℂ) (X : ℂ) :
    IsPolydiskPair alpha beta X ↔ ∀ i j : Fin n, ‖alpha i * beta j * X‖ < 1 := Iff.rfl

/-- At `X = 0`, every spectral pair `(α, β)` lies in the open Cauchy polydisk. -/
theorem isPolydiskPair_zero_right {n : ℕ} (alpha beta : Fin n → ℂ) :
    IsPolydiskPair alpha beta 0 := fun _ _ => by simp

/-- Symmetry of `IsPolydiskPair` in `(α, β)`. -/
theorem isPolydiskPair_symm {n : ℕ} (alpha beta : Fin n → ℂ) (X : ℂ) :
    IsPolydiskPair alpha beta X ↔ IsPolydiskPair beta alpha X := by
  refine ⟨fun h i j => ?_, fun h i j => ?_⟩
  · have hcomm : beta i * alpha j * X = alpha j * beta i * X := by ring
    rw [hcomm]
    exact h j i
  · have hcomm : alpha i * beta j * X = beta j * alpha i * X := by ring
    rw [hcomm]
    exact h j i

/-- Permutation invariance of `IsPolydiskPair` under `S_n × S_n`. -/
theorem isPolydiskPair_comp_perm {n : ℕ} {alpha beta : Fin n → ℂ} {X : ℂ}
    (hconv : IsPolydiskPair alpha beta X) (u v : Equiv.Perm (Fin n)) :
    IsPolydiskPair (alpha ∘ ⇑u) (beta ∘ ⇑v) X := fun i j => hconv (u i) (v j)

/-- On the open polydisk, every Euler denominator factor `1 - α_i (β_j X)` is nonzero. -/
theorem one_sub_ne_zero_of_polydisk {n : ℕ} {alpha beta : Fin n → ℂ} {X : ℂ}
    (hconv : IsPolydiskPair alpha beta X) : ∀ i j : Fin n, 1 - alpha i * (beta j * X) ≠ 0 := by
  intro i j heq
  have hprod : alpha i * beta j * X = 1 := by linear_combination -heq
  have hlt : ‖alpha i * beta j * X‖ < 1 := hconv i j
  rw [hprod, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- Every pairwise geometric series `∑_{k ≥ 0} (α_i β_j X)^k` converges on the open polydisk. -/
theorem summable_geometric_polydisk {n : ℕ} {alpha beta : Fin n → ℂ} {X : ℂ}
    (hconv : IsPolydiskPair alpha beta X) (i j : Fin n) :
    Summable (fun k : ℕ => (alpha i * beta j * X) ^ k) :=
  summable_geometric_of_norm_lt_one (hconv i j)

/-- Nonvanishing of the degree-`n^2` Euler factor on the open polydisk. -/
theorem eulerPairFactor_polydisk_ne_zero {n : ℕ} {alpha beta : Fin n → ℂ} {X : ℂ}
    (hconv : IsPolydiskPair alpha beta X) : eulerPairFactor alpha (fun j => beta j * X) ≠ 0 :=
  eulerPairFactor_ne_zero (one_sub_ne_zero_of_polydisk hconv)

private def monomProd {n : ℕ} (z : Fin n → ℂ) (m : Fin n → ℕ) : ℂ := ∏ i : Fin n, z i ^ m i

private theorem monomProd_cons {n : ℕ} (z : Fin (n + 1) → ℂ) (p : ℕ × (Fin n → ℕ)) :
    monomProd z (Fin.consEquiv (fun _ => ℕ) p) = z 0 ^ p.1 * monomProd (z ∘ Fin.succ) p.2 := by
  dsimp only [monomProd, Fin.consEquiv_apply, Function.comp_apply]
  rw [Fin.prod_univ_succ]
  simp

private theorem summable_norm_monomProd {n : ℕ} {z : Fin n → ℂ} (hz : ∀ i : Fin n, ‖z i‖ < 1) :
    Summable (fun m : Fin n → ℕ => ‖monomProd z m‖) := by
  induction n with
  | zero =>
    refine summable_of_ne_finset_zero (s := {0}) (fun m hm => ?_)
    have hm0 : m = 0 := funext (fun i => IsEmpty.elim inferInstance i)
    exact False.elim (hm (Finset.mem_singleton.mpr hm0))
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)).summable_iff]
    dsimp only [Function.comp_def]
    simp_rw [monomProd_cons, norm_mul]
    have hf1 : Summable (fun k : ℕ => ‖‖z 0 ^ k‖‖) := by
      simp_rw [Real.norm_of_nonneg (norm_nonneg _), norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg _) (hz 0)
    have hf2 : Summable (fun m : Fin n → ℕ => ‖‖monomProd (z ∘ Fin.succ) m‖‖) := by
      simp_rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact ih (fun i => hz i.succ)
    exact summable_mul_of_summable_norm hf1 hf2

private theorem tsum_monomProd {n : ℕ} {z : Fin n → ℂ} (hz : ∀ i : Fin n, ‖z i‖ < 1) :
    (∑' m : Fin n → ℕ, monomProd z m) = ∏ i : Fin n, (1 - z i)⁻¹ := by
  induction n with
  | zero =>
    rw [tsum_eq_single 0]
    · simp [monomProd]
    · intro m hm
      exact False.elim (hm (funext (fun i => IsEmpty.elim inferInstance i)))
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)).tsum_eq (monomProd z)]
    simp_rw [monomProd_cons]
    have hf1 : Summable (fun k : ℕ => ‖z 0 ^ k‖) := by
      simp_rw [norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg _) (hz 0)
    rw [← tsum_mul_tsum_of_summable_norm (g := monomProd (z ∘ Fin.succ)) hf1
      (summable_norm_monomProd (fun i => hz i.succ)),
      tsum_geometric_of_norm_lt_one (hz 0), ih (z := z ∘ Fin.succ) (fun i => hz i.succ),
      Fin.prod_univ_succ]
    rfl
private def multiAlt {n : ℕ} (m : Fin n → ℕ) (alpha : Fin n → ℂ) : ℂ :=
  (Matrix.of (fun i j : Fin n => alpha i ^ m j)).det
private theorem multiAlt_eq_sum {n : ℕ} (m : Fin n → ℕ) (alpha : Fin n → ℂ) :
    multiAlt m alpha =
      ∑ w : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign w : ℤ) : ℂ) * ∏ i : Fin n, alpha (w i) ^ m i := by
  unfold multiAlt
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Units.smul_def, zsmul_eq_mul]
  rfl
private theorem multiAlt_shiftedExp {n : ℕ} (f : Fin n → ℕ) (alpha : Fin n → ℂ) :
    multiAlt (shiftedExp f) alpha = weylPartNum f alpha :=
  (weylPartNum_eq_det_partPowerMatrix f alpha).symm
private theorem multiAlt_eq_zero_of_not_injective {n : ℕ} {m : Fin n → ℕ}
    (hm : ¬ Function.Injective m) (alpha : Fin n → ℂ) : multiAlt m alpha = 0 := by
  unfold Function.Injective at hm
  push Not at hm
  rcases hm with ⟨j₁, j₂, hmeq, hjne⟩
  exact Matrix.det_zero_of_column_eq hjne (fun _ => by simp [hmeq])
private theorem multiAlt_comp_perm {n : ℕ} (m : Fin n → ℕ)
    (τ : Equiv.Perm (Fin n)) (alpha : Fin n → ℂ) :
    multiAlt (m ∘ ⇑τ) alpha = ((Equiv.Perm.sign τ : ℤ) : ℂ) * multiAlt m alpha :=
  Matrix.det_permute' τ (Matrix.of (fun i j : Fin n => alpha i ^ m j))
private theorem strictAnti_dist_le {n : ℕ} {g : Fin n → ℕ} (hg : StrictAnti g) :
    ∀ (d : ℕ) (i j : Fin n), i.val + d = j.val → g j + d ≤ g i
  | 0, i, j, hij => by
    have heq : i = j := Fin.ext (by omega)
    subst heq
    omega
  | d + 1, i, j, hij => by
    let mid : Fin n := ⟨i.val + d, by omega⟩
    have hstep : g j < g mid := hg (Fin.mk_lt_mk.mpr (by omega))
    have hih : g mid + d ≤ g i := strictAnti_dist_le hg d i mid rfl
    omega
private def injExpMap {n : ℕ} (p : {f : Fin n → ℕ // Antitone f} × Equiv.Perm (Fin n)) :
    {m : Fin n → ℕ // Function.Injective m} :=
  ⟨shiftedExp p.1.1 ∘ ⇑p.2, (strictAnti_shiftedExp p.1.2).injective.comp p.2.injective⟩
private theorem bijective_injExpMap {n : ℕ} : Function.Bijective (@injExpMap n) := by
  constructor
  · rintro ⟨⟨f₁, hf₁⟩, τ₁⟩ ⟨⟨f₂, hf₂⟩, τ₂⟩ heq
    have hm : shiftedExp f₁ ∘ ⇑τ₁ = shiftedExp f₂ ∘ ⇑τ₂ := congr_arg Subtype.val heq
    let m : Fin n → ℕ := shiftedExp f₁ ∘ ⇑τ₁
    have hm₁ : m ∘ ⇑τ₁⁻¹ = shiftedExp f₁ := funext (fun _ => by simp [m])
    have hm₂ : m ∘ ⇑τ₂⁻¹ = shiftedExp f₂ :=
      funext (fun i => by simpa [m] using congr_fun hm (τ₂⁻¹ i))
    have hsh : shiftedExp f₁ = shiftedExp f₂ := hm₁.symm.trans ((Tuple.unique_antitone
      (hm₁.symm ▸ (strictAnti_shiftedExp hf₁).antitone)
      (hm₂.symm ▸ (strictAnti_shiftedExp hf₂).antitone)).trans hm₂)
    have hfeq : f₁ = f₂ := funext (fun i => Nat.add_right_cancel (congr_fun hsh i))
    subst hfeq
    exact Prod.ext rfl (Equiv.ext (fun i => (strictAnti_shiftedExp hf₁).injective (congr_fun hm i)))
  · rintro ⟨m, hm⟩
    let σ : Equiv.Perm (Fin n) := Tuple.sortDesc m
    let g : Fin n → ℕ := m ∘ ⇑σ
    have hg : StrictAnti g :=
      (Tuple.antitone_sortDesc m).strictAnti_of_injective (hm.comp σ.injective)
    have hrev_le : ∀ i : Fin n, (Fin.rev i).val ≤ g i := by
      intro i
      have hilt : i.val < n := i.isLt
      let lastIdx : Fin n := ⟨n - 1, by omega⟩
      have hbd := strictAnti_dist_le hg (Fin.rev i).val i lastIdx (by
        dsimp only [lastIdx]
        rw [Fin.val_rev]
        omega)
      omega
    let f : Fin n → ℕ := fun i => g i - (Fin.rev i).val
    have hf_anti : Antitone f := by
      intro i j hij
      have hilt : i.val < n := i.isLt
      have hjlt : j.val < n := j.isLt
      have hle : i.val ≤ j.val := hij
      have hbd := strictAnti_dist_le hg (j.val - i.val) i j (by omega)
      have hri := hrev_le i
      have hrj := hrev_le j
      dsimp only [f]
      rw [Fin.val_rev] at hri
      rw [Fin.val_rev] at hrj
      rw [Fin.val_rev, Fin.val_rev]
      omega
    refine ⟨(⟨f, hf_anti⟩, σ⁻¹), Subtype.ext (funext (fun i => ?_))⟩
    dsimp only [injExpMap, shiftedExp, f, g, Function.comp_apply]
    have hri : (Fin.rev (σ⁻¹ i)).val ≤ m (σ (σ⁻¹ i)) := hrev_le (σ⁻¹ i)
    rw [Nat.sub_add_cancel hri]
    simp
private def injExpEquiv (n : ℕ) :
    ({f : Fin n → ℕ // Antitone f} × Equiv.Perm (Fin n)) ≃
      {m : Fin n → ℕ // Function.Injective m} :=
  Equiv.ofBijective (@injExpMap n) bijective_injExpMap
private def cauchyTerm {n : ℕ} (alpha beta : Fin n → ℂ) (X : ℂ) (m : Fin n → ℕ) : ℂ :=
  multiAlt m alpha * multiAlt m beta * X ^ partDegree m
private theorem cauchyTerm_eq_double_sum {n : ℕ}
    (alpha beta : Fin n → ℂ) (X : ℂ) (m : Fin n → ℕ) :
    cauchyTerm alpha beta X m =
      ∑ w : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign w : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          monomProd (fun i => alpha (w i) * beta (σ i) * X) m := by
  unfold cauchyTerm
  rw [multiAlt_eq_sum, multiAlt_eq_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun σ _ => ?_))
  unfold monomProd partDegree
  rw [(Finset.prod_pow_eq_pow_sum Finset.univ m X).symm]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring
private theorem summable_norm_cauchyTerm {n : ℕ} {alpha beta : Fin n → ℂ} {X : ℂ}
    (hconv : IsPolydiskPair alpha beta X) :
    Summable (fun m : Fin n → ℕ => ‖cauchyTerm alpha beta X m‖) := by
  have hmaj : Summable (fun m : Fin n → ℕ =>
      ∑ w : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
        ‖((Equiv.Perm.sign w : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          monomProd (fun i => alpha (w i) * beta (σ i) * X) m‖) := by
    refine summable_sum (fun w _ => summable_sum (fun σ _ => ?_))
    simp_rw [norm_mul]
    exact (summable_norm_monomProd (fun i => hconv (w i) (σ i))).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hmaj
  rw [cauchyTerm_eq_double_sum]
  exact (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le Finset.univ _))
private theorem tsum_cauchyTerm_eq_det {n : ℕ} {alpha beta : Fin n → ℂ} {X : ℂ}
    (hconv : IsPolydiskPair alpha beta X) :
    (∑' m : Fin n → ℕ, cauchyTerm alpha beta X m) =
      (n.factorial : ℂ) * (cauchyKernelMatrix alpha (fun j => beta j * X)).det := by
  simp_rw [cauchyTerm_eq_double_sum]
  let termFn : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → (Fin n → ℕ) → ℂ :=
    fun w σ m => ((Equiv.Perm.sign w : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      monomProd (fun i => alpha (w i) * beta (σ i) * X) m
  have hsum_pair := fun w σ : Equiv.Perm (Fin n) =>
    ((summable_norm_monomProd (fun i => hconv (w i) (σ i))).of_norm).mul_left
      (((Equiv.Perm.sign w : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ))
  change (∑' m : Fin n → ℕ, ∑ w : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n), termFn w σ m) = _
  rw [Summable.tsum_finsetSum (f := fun w m => ∑ σ : Equiv.Perm (Fin n), termFn w σ m)
    (fun w _ => summable_sum (fun σ _ => hsum_pair w σ))]
  have hterm : ∀ w : Equiv.Perm (Fin n),
      (∑' m : Fin n → ℕ, ∑ σ : Equiv.Perm (Fin n), termFn w σ m) =
        (cauchyKernelMatrix alpha (fun j => beta j * X)).det := by
    intro w
    rw [Summable.tsum_finsetSum (f := termFn w) (fun σ _ => hsum_pair w σ)]
    have heval : ∀ σ : Equiv.Perm (Fin n), (∑' m : Fin n → ℕ, termFn w σ m) =
        ((Equiv.Perm.sign w : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : Fin n, (1 - alpha (w i) * beta (σ i) * X)⁻¹ := fun σ => by
      dsimp only [termFn]
      rw [tsum_mul_left, tsum_monomProd (fun i => hconv (w i) (σ i))]
    simp_rw [heval]
    rw [← Equiv.sum_comp (Equiv.mulRight w) (fun σ : Equiv.Perm (Fin n) =>
      ((Equiv.Perm.sign w : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i : Fin n, (1 - alpha (w i) * beta (σ i) * X)⁻¹),
      (Matrix.det_transpose (cauchyKernelMatrix alpha (fun j => beta j * X))).symm,
      Matrix.det_apply]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    change ((Equiv.Perm.sign w : ℤ) : ℂ) * ((Equiv.Perm.sign (τ * w) : ℤ) : ℂ) *
        (∏ i : Fin n, (1 - alpha (w i) * beta ((τ * w) i) * X)⁻¹) = _
    rw [map_mul, Units.val_mul, Int.cast_mul]
    have hassoc : (fun i : Fin n => (1 - alpha (w i) * beta ((τ * w) i) * X)⁻¹) =
        fun i : Fin n => (1 - alpha (w i) * (beta (τ (w i)) * X))⁻¹ := by
      ext i
      dsimp only [Equiv.Perm.coe_mul, Function.comp_apply]
      ring_nf
    rw [hassoc, Equiv.prod_comp w (fun j => (1 - alpha j * (beta (τ j) * X))⁻¹),
      Units.smul_def, zsmul_eq_mul]
    simp only [Matrix.transpose_apply, cauchyKernelMatrix_apply]
    linear_combination ((Equiv.Perm.sign τ : ℤ) : ℂ) *
      (∏ j : Fin n, (1 - alpha j * (beta (τ j) * X))⁻¹) * sign_cast_sq (K := ℂ) w
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private theorem cauchyTerm_injExpEquiv {n : ℕ} (alpha beta : Fin n → ℂ) (X : ℂ)
    (p : {f : Fin n → ℕ // Antitone f} × Equiv.Perm (Fin n)) :
    cauchyTerm alpha beta X (injExpEquiv n p).1 =
      weylPartNum p.1.1 alpha * weylPartNum p.1.1 beta *
        X ^ (partDegree p.1.1 + Nat.choose n 2) := by
  have hval : (injExpEquiv n p).1 = shiftedExp p.1.1 ∘ ⇑p.2 := rfl
  rw [hval]
  unfold cauchyTerm
  rw [multiAlt_comp_perm, multiAlt_comp_perm, multiAlt_shiftedExp, multiAlt_shiftedExp,
    partDegree_comp_perm, ← sum_shiftedExp_eq_degree_add_choose]
  have hdeg : partDegree (shiftedExp p.1.1) = ∑ i : Fin n, shiftedExp p.1.1 i := rfl
  rw [hdeg]
  linear_combination weylPartNum p.1.1 alpha * weylPartNum p.1.1 beta *
    X ^ (∑ i : Fin n, shiftedExp p.1.1 i) * sign_cast_sq (K := ℂ) p.2

/-- Absolute convergence of the partition Cauchy–Schur series on the open polydisk in `ℂ`. -/
theorem summable_norm_cauchySchurSeries {n : ℕ} {alpha beta : Fin n → ℂ} {X : ℂ}
    (ha : IsRegularEigen alpha) (hb : IsRegularEigen beta)
    (hconv : IsPolydiskPair alpha beta X) :
    Summable (fun f : {f : Fin n → ℕ // Antitone f} =>
      ‖partSchur f.1 alpha * partSchur f.1 beta * X ^ partDegree f.1‖) := by
  by_cases hX : X = 0
  · subst hX
    refine summable_of_ne_finset_zero (s := {⟨0, antitone_const⟩}) (fun f hf => ?_)
    rw [Finset.mem_singleton] at hf
    have hdeg : partDegree f.1 ≠ 0 :=
      fun hd => hf (Subtype.ext ((partDegree_eq_zero_iff f.1).mp hd))
    simp [zero_pow hdeg]
  · have hprod := (injExpEquiv n).summable_iff.mpr ((summable_norm_cauchyTerm hconv).subtype _)
    have hinj : Function.Injective
        (fun f : {f : Fin n → ℕ // Antitone f} => (f, (1 : Equiv.Perm (Fin n)))) :=
      fun _ _ h => (Prod.mk.inj h).1
    have hslice : Summable (fun f : {f : Fin n → ℕ // Antitone f} =>
        ‖weylPartNum f.1 alpha * weylPartNum f.1 beta *
          X ^ (partDegree f.1 + Nat.choose n 2)‖) := by
      simpa [Function.comp_def, cauchyTerm_injExpEquiv] using hprod.comp_injective hinj
    let C : ℂ := vandermondeFactor alpha * vandermondeFactor beta * X ^ Nat.choose n 2
    have hva : vandermondeFactor alpha ≠ 0 := (vandermondeFactor_ne_zero_iff alpha).mpr ha
    have hvb : vandermondeFactor beta ≠ 0 := (vandermondeFactor_ne_zero_iff beta).mpr hb
    have hXch : X ^ Nat.choose n 2 ≠ 0 := pow_ne_zero (Nat.choose n 2) hX
    have hrel : (fun f : {f : Fin n → ℕ // Antitone f} =>
        ‖partSchur f.1 alpha * partSchur f.1 beta * X ^ partDegree f.1‖) =
        fun f : {f : Fin n → ℕ // Antitone f} =>
          ‖C⁻¹‖ * ‖weylPartNum f.1 alpha * weylPartNum f.1 beta *
            X ^ (partDegree f.1 + Nat.choose n 2)‖ := by
      ext f
      rw [← norm_mul]
      congr 1
      dsimp only [C, partSchur]
      rw [pow_add]
      field_simp [hva, hvb, hXch]
    rw [hrel]
    exact hslice.mul_left ‖C⁻¹‖

/-- Convergence of the partition Cauchy–Schur series on the open polydisk in `ℂ`. -/
theorem summable_cauchySchurSeries {n : ℕ} {alpha beta : Fin n → ℂ} {X : ℂ}
    (ha : IsRegularEigen alpha) (hb : IsRegularEigen beta)
    (hconv : IsPolydiskPair alpha beta X) :
    Summable (fun f : {f : Fin n → ℕ // Antitone f} =>
      partSchur f.1 alpha * partSchur f.1 beta * X ^ partDegree f.1) :=
  (summable_norm_cauchySchurSeries ha hb hconv).of_norm

/-- **Macdonald–Littlewood Cauchy Identity** in arbitrary rank `n`: on the open polydisk, the
paired partition Schur series equals `∏_{i, j} (1 - α_i β_j X)⁻¹`
(Macdonald 1995, Ch. I §4, Jacquet–Shalika 1981, Prop. 2.3, Bump 1997, Prop. 3.8.1). -/
theorem tsum_partSchur_cauchy_eq_euler {n : ℕ} {alpha beta : Fin n → ℂ} {X : ℂ}
    (ha : IsRegularEigen alpha) (hb : IsRegularEigen beta)
    (hconv : IsPolydiskPair alpha beta X) :
    (∑' f : {f : Fin n → ℕ // Antitone f},
      partSchur f.1 alpha * partSchur f.1 beta * X ^ partDegree f.1) =
      eulerPairFactor alpha (fun j => beta j * X) := by
  by_cases hX : X = 0
  · subst hX
    rw [tsum_eq_single ⟨0, antitone_const⟩]
    · simp [partSchur_zero ha, partSchur_zero hb, eulerPairFactor]
    · intro f hf
      have hdeg : partDegree f.1 ≠ 0 :=
        fun hd => hf (Subtype.ext ((partDegree_eq_zero_iff f.1).mp hd))
      simp [zero_pow hdeg]
  · have hsupp : Function.support (cauchyTerm alpha beta X) ⊆ {m | Function.Injective m} := by
      intro m hm
      simp only [Function.mem_support] at hm
      change Function.Injective m
      by_contra hnot
      apply hm
      unfold cauchyTerm
      rw [multiAlt_eq_zero_of_not_injective hnot alpha, zero_mul, zero_mul]
    have hprod_sum : Summable (fun p : {f : Fin n → ℕ // Antitone f} × Equiv.Perm (Fin n) =>
        cauchyTerm alpha beta X (injExpEquiv n p).1) :=
      (injExpEquiv n).summable_iff.mpr (((summable_norm_cauchyTerm hconv).subtype _).of_norm)
    have hva : vandermondeFactor alpha ≠ 0 := (vandermondeFactor_ne_zero_iff alpha).mpr ha
    have hvb : vandermondeFactor beta ≠ 0 := (vandermondeFactor_ne_zero_iff beta).mpr hb
    have hprod_eval : (∑' p : {f : Fin n → ℕ // Antitone f} × Equiv.Perm (Fin n),
        cauchyTerm alpha beta X (injExpEquiv n p).1) =
        (n.factorial : ℂ) * (vandermondeFactor alpha * vandermondeFactor beta *
          X ^ Nat.choose n 2) *
          ∑' f : {f : Fin n → ℕ // Antitone f},
            partSchur f.1 alpha * partSchur f.1 beta * X ^ partDegree f.1 := by
      rw [hprod_sum.tsum_prod]
      simp_rw [cauchyTerm_injExpEquiv, tsum_fintype]
      have hcard : ∀ f : {f : Fin n → ℕ // Antitone f},
          (∑ _τ : Equiv.Perm (Fin n),
            weylPartNum f.1 alpha * weylPartNum f.1 beta *
              X ^ (partDegree f.1 + Nat.choose n 2)) =
            ((n.factorial : ℂ) * (vandermondeFactor alpha * vandermondeFactor beta *
              X ^ Nat.choose n 2)) *
              (partSchur f.1 alpha * partSchur f.1 beta * X ^ partDegree f.1) := by
        intro f
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        unfold partSchur
        rw [pow_add]
        field_simp [hva, hvb]
      simp_rw [hcard]
      rw [tsum_mul_left]
    have htsum_sub : (∑' m : {m : Fin n → ℕ // Function.Injective m},
        cauchyTerm alpha beta X m.1) = ∑' m : Fin n → ℕ, cauchyTerm alpha beta X m :=
      tsum_subtype_eq_of_support_subset hsupp
    have heq_scaled : ((n.factorial : ℂ) * (vandermondeFactor alpha * vandermondeFactor beta *
        X ^ Nat.choose n 2)) *
        (∑' f : {f : Fin n → ℕ // Antitone f},
          partSchur f.1 alpha * partSchur f.1 beta * X ^ partDegree f.1) =
        ((n.factorial : ℂ) * (vandermondeFactor alpha * vandermondeFactor beta *
          X ^ Nat.choose n 2)) * eulerPairFactor alpha (fun j => beta j * X) := by
      rw [← hprod_eval, (injExpEquiv n).tsum_eq (fun m => cauchyTerm alpha beta X m.1),
        htsum_sub, tsum_cauchyTerm_eq_det hconv,
        det_cauchyKernelMatrix alpha (fun j => beta j * X) (one_sub_ne_zero_of_polydisk hconv),
        vandermondeFactor_mul_const beta X]
      ring
    exact mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
      (mul_ne_zero (mul_ne_zero hva hvb) (pow_ne_zero (Nat.choose n 2) hX))) heq_scaled

/-- Clearing the degree-`n^2` Euler denominator against the Cauchy–Schur series on the polydisk. -/
theorem tsum_partSchur_cauchy_mul_denom {n : ℕ} {alpha beta : Fin n → ℂ} {X : ℂ}
    (ha : IsRegularEigen alpha) (hb : IsRegularEigen beta) (hconv : IsPolydiskPair alpha beta X) :
    (∑' f : {f : Fin n → ℕ // Antitone f},
      partSchur f.1 alpha * partSchur f.1 beta * X ^ partDegree f.1) *
      eulerPairDenom alpha (fun j => beta j * X) = 1 :=
  (tsum_partSchur_cauchy_eq_euler ha hb hconv).symm ▸
    eulerPairFactor_mul_denom (one_sub_ne_zero_of_polydisk hconv)

/-! ### 4. Unramified Local Rankin–Selberg Euler Factor on `GL_n × GL_n` -/

/-- Degree-`n^2` unramified local Rankin–Selberg Euler factor `∏_{i, j} (1 - α_i β_j q_v^{-s})⁻¹`
(Jacquet–Shalika 1981, Prop. 2.3, Bump 1997, Prop. 3.8.1 & Thm. 4.6.5). -/
def localRankinSelbergFactor {n : ℕ} (q : ℕ) (alpha beta : Fin n → ℂ) (s : ℂ) : ℂ :=
  eulerPairFactor alpha (fun j => beta j * (q : ℂ) ^ (-s))

/-- Parameter specification for an unramified local Rankin–Selberg pair on `GL_n × GL_n`. -/
structure RankinPairSpec (n : ℕ) where
  /-- Residue field cardinality `q_v` of the non-Archimedean local field. -/
  resCard : ℕ
  /-- Left Satake spectral tuple `α ∈ ℂ^n`. -/
  leftSatake : Fin n → ℂ
  /-- Right Satake spectral tuple `β ∈ ℂ^n`. -/
  rightSatake : Fin n → ℂ
  /-- Complex evaluation point `s ∈ ℂ`. -/
  evalPoint : ℂ

/-- Admissibility and open-polydisk convergence condition for a `RankinPairSpec`. -/
def IsConvergentRankinSpec {n : ℕ} (spec : RankinPairSpec n) : Prop :=
  2 ≤ spec.resCard ∧ IsRegularEigen spec.leftSatake ∧ IsRegularEigen spec.rightSatake ∧
    IsPolydiskPair spec.leftSatake spec.rightSatake ((spec.resCard : ℂ) ^ (-spec.evalPoint))

/-- Evaluation of the local Rankin–Selberg Euler factor attached to `spec : RankinPairSpec n`. -/
def rankinSpecValue {n : ℕ} (spec : RankinPairSpec n) : ℂ :=
  localRankinSelbergFactor spec.resCard spec.leftSatake spec.rightSatake spec.evalPoint

/-- Explicit `n × n` product formula for `localRankinSelbergFactor`. -/
theorem localRankinSelberg_eq_prod {n : ℕ} (q : ℕ) (alpha beta : Fin n → ℂ) (s : ℂ) :
    localRankinSelbergFactor q alpha beta s =
      ∏ i : Fin n, ∏ j : Fin n, (1 - alpha i * beta j * (q : ℂ) ^ (-s))⁻¹ := by
  unfold localRankinSelbergFactor eulerPairFactor
  exact Finset.prod_congr rfl (fun _ _ => Finset.prod_congr rfl (fun _ _ => by ring_nf))

private theorem resCard_cpow_neg_ne_zero {q : ℕ} (hq : 2 ≤ q) (s : ℂ) : (q : ℂ) ^ (-s) ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (by omega)))

/-- **Unramified Local Rankin–Selberg Cauchy Expansion** at `X = q_v^{-s}`
(Shintani 1976, Thm. 1, Jacquet–Shalika 1981, Prop. 2.3, Bump 1997, Prop. 3.8.1). -/
theorem localRankinSelberg_eq_cauchy_tsum {n : ℕ} {q : ℕ} (hq : 2 ≤ q)
    {alpha beta : Fin n → ℂ} {s : ℂ} (ha : IsRegularEigen alpha) (hb : IsRegularEigen beta)
    (hconv : IsPolydiskPair alpha beta ((q : ℂ) ^ (-s))) :
    (q : ℂ) ^ (-s) ≠ 0 ∧ localRankinSelbergFactor q alpha beta s ≠ 0 ∧
      (∑' f : {f : Fin n → ℕ // Antitone f},
        partSchur f.1 alpha * partSchur f.1 beta * ((q : ℂ) ^ (-s)) ^ partDegree f.1) =
        localRankinSelbergFactor q alpha beta s :=
  ⟨resCard_cpow_neg_ne_zero hq s, eulerPairFactor_polydisk_ne_zero hconv,
    tsum_partSchur_cauchy_eq_euler ha hb hconv⟩

/-- Symmetry `L_v(s, π_{1, v} × π_{2, v}) = L_v(s, π_{2, v} × π_{1, v})` in `(α, β)`. -/
theorem localRankinSelbergFactor_comm {n : ℕ} (q : ℕ) (alpha beta : Fin n → ℂ) (s : ℂ) :
    localRankinSelbergFactor q alpha beta s = localRankinSelbergFactor q beta alpha s := by
  rw [localRankinSelberg_eq_prod, localRankinSelberg_eq_prod, Finset.prod_comm]
  exact Finset.prod_congr rfl (fun _ _ => Finset.prod_congr rfl (fun _ _ => by ring_nf))

/-- Weyl-group `S_n × S_n` permutation invariance of `localRankinSelbergFactor`. -/
theorem localRankinSelbergFactor_comp_perm {n : ℕ} (q : ℕ)
    (alpha beta : Fin n → ℂ) (s : ℂ) (u v : Equiv.Perm (Fin n)) :
    localRankinSelbergFactor q (alpha ∘ ⇑u) (beta ∘ ⇑v) s =
      localRankinSelbergFactor q alpha beta s :=
  eulerPairFactor_comp_perm alpha (fun j => beta j * (q : ℂ) ^ (-s)) u v

/-- Unramified determinant twist shift `β_j ↦ β_j q^{-s_0}` translates `s ↦ s + s_0`. -/
theorem localRankinSelbergFactor_twist {n : ℕ} {q : ℕ} (hq : 2 ≤ q)
    (alpha beta : Fin n → ℂ) (s s₀ : ℂ) :
    localRankinSelbergFactor q alpha (fun j => beta j * (q : ℂ) ^ (-s₀)) s =
      localRankinSelbergFactor q alpha beta (s + s₀) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : (q : ℂ) ^ (-(s + s₀)) = (q : ℂ) ^ (-s₀) * (q : ℂ) ^ (-s) := by
    have hneg : -(s + s₀) = -s₀ + -s := by ring
    rw [hneg, Complex.cpow_add (-s₀) (-s) hq0]
  rw [localRankinSelberg_eq_prod, localRankinSelberg_eq_prod]
  refine Finset.prod_congr rfl (fun _ _ => Finset.prod_congr rfl (fun _ _ => ?_))
  rw [hpow]
  ring_nf

/-- Diagonal Iwasawa half-modulus pairing cancellation `(q^{1/2})^{-m} (q^{1/2})^{-m} q^m = 1`
(Shintani 1976, Thm. 1, Bump 1997, Prop. 3.8.1). -/
theorem iwasawa_halfModulus_pair_cancel {q : ℕ} (hq : 2 ≤ q) {qHalf : ℂ}
    (hsq : qHalf ^ 2 = (q : ℂ)) (m : ℤ) : qHalf ^ (-m) * qHalf ^ (-m) * (q : ℂ) ^ m = 1 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hhalf0 : qHalf ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by norm_num)] at hsq
    exact hq0 hsq.symm
  have hsq_zpow : (qHalf ^ 2) ^ m = qHalf ^ ((2 : ℤ) * m) := by
    have htwo : qHalf ^ 2 = qHalf ^ (2 : ℤ) := (zpow_natCast qHalf 2).symm
    rw [htwo, ← zpow_mul qHalf 2 m]
  rw [← hsq, ← zpow_add₀ hhalf0 (-m) (-m), hsq_zpow, ← zpow_add₀ hhalf0 (-m + -m) ((2 : ℤ) * m)]
  have hzero : -m + -m + (2 : ℤ) * m = 0 := by ring
  rw [hzero, zpow_zero]

/-- Cauchy–Schur series identity and nonvanishing packaged for `IsConvergentRankinSpec`. -/
theorem rankinSpecValue_eq_cauchy_tsum {n : ℕ} {spec : RankinPairSpec n}
    (hspec : IsConvergentRankinSpec spec) :
    rankinSpecValue spec ≠ 0 ∧
      (∑' f : {f : Fin n → ℕ // Antitone f},
        partSchur f.1 spec.leftSatake * partSchur f.1 spec.rightSatake *
          ((spec.resCard : ℂ) ^ (-spec.evalPoint)) ^ partDegree f.1) = rankinSpecValue spec := by
  rcases hspec with ⟨hq, ha, hb, hconv⟩
  exact ⟨(localRankinSelberg_eq_cauchy_tsum hq ha hb hconv).2.1,
    (localRankinSelberg_eq_cauchy_tsum hq ha hb hconv).2.2⟩

/-! ### 5. Closed Ground Realizations (`GL_2` and `GL_3`) and Predicate Certifications -/

/-- Closed `GL_2` Rankin–Selberg specification (`q_v = 2`, `s = 1`, `α = (1/2, 1/3)`,
`β = (1/2, 1/5)`). -/
def gl2RankinSpec : RankinPairSpec 2 := ⟨2, ![1 / 2, 1 / 3], ![1 / 2, 1 / 5], 1⟩

/-- Closed `GL_3` Rankin–Selberg specification (`q_v = 3`, `s = 1`, `α = (1/2, 1/3, 1/4)`,
`β = (1/2, 1/5, 1/7)`). -/
def gl3RankinSpec : RankinPairSpec 3 := ⟨3, ![1 / 2, 1 / 3, 1 / 4], ![1 / 2, 1 / 5, 1 / 7], 1⟩

private theorem fin2_forall {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
private theorem fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
private theorem isRegularEigen_pair {K : Type u} {a b : K} (hab : a ≠ b) :
    IsRegularEigen (![a, b] : Fin 2 → K) :=
  fin2_forall (fin2_forall (fun h => False.elim (h rfl)) (fun _ => hab))
    (fin2_forall (fun _ => hab.symm) (fun h => False.elim (h rfl)))
private theorem isRegularEigen_triple {K : Type u} {a b c : K}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : IsRegularEigen (![a, b, c] : Fin 3 → K) :=
  fin3_forall
    (fin3_forall (fun h => False.elim (h rfl)) (fun _ => hab) (fun _ => hac))
    (fin3_forall (fun _ => hab.symm) (fun h => False.elim (h rfl)) (fun _ => hbc))
    (fin3_forall (fun _ => hac.symm) (fun _ => hbc.symm) (fun h => False.elim (h rfl)))

/-- Ground certification of `IsRegularEigen` on `gl2RankinSpec.leftSatake`. -/
theorem isRegularEigen_gl2Left : IsRegularEigen gl2RankinSpec.leftSatake :=
  isRegularEigen_pair (by norm_num)

/-- Ground certification of `IsRegularEigen` on `gl2RankinSpec.rightSatake`. -/
theorem isRegularEigen_gl2Right : IsRegularEigen gl2RankinSpec.rightSatake :=
  isRegularEigen_pair (by norm_num)

/-- Ground certification of `IsPolydiskPair` on `gl2RankinSpec`. -/
theorem isPolydiskPair_gl2Spec :
    IsPolydiskPair gl2RankinSpec.leftSatake gl2RankinSpec.rightSatake
      ((gl2RankinSpec.resCard : ℂ) ^ (-gl2RankinSpec.evalPoint)) := by
  dsimp only [IsPolydiskPair, gl2RankinSpec]
  rw [Nat.cast_ofNat, Complex.cpow_neg_one]
  exact fin2_forall (fin2_forall (by norm_num) (by norm_num))
    (fin2_forall (by norm_num) (by norm_num))

/-- Ground certification of `IsConvergentRankinSpec` for `gl2RankinSpec`. -/
theorem isConvergentRankinSpec_gl2 : IsConvergentRankinSpec gl2RankinSpec :=
  ⟨by decide, isRegularEigen_gl2Left, isRegularEigen_gl2Right, isPolydiskPair_gl2Spec⟩

/-- Ground certification of `IsConvergentRankinSpec` for `gl3RankinSpec`. -/
theorem isConvergentRankinSpec_gl3 : IsConvergentRankinSpec gl3RankinSpec := by
  refine ⟨by decide, isRegularEigen_triple (by norm_num) (by norm_num) (by norm_num),
    isRegularEigen_triple (by norm_num) (by norm_num) (by norm_num), ?_⟩
  intro i j
  have hli : ‖gl3RankinSpec.leftSatake i‖ ≤ 1 / 2 :=
    fin3_forall (P := fun k => ‖gl3RankinSpec.leftSatake k‖ ≤ 1 / 2)
      (by norm_num [gl3RankinSpec]) (by norm_num [gl3RankinSpec]) (by norm_num [gl3RankinSpec]) i
  have hrj : ‖gl3RankinSpec.rightSatake j‖ ≤ 1 / 2 :=
    fin3_forall (P := fun k => ‖gl3RankinSpec.rightSatake k‖ ≤ 1 / 2)
      (by norm_num [gl3RankinSpec]) (by norm_num [gl3RankinSpec]) (by norm_num [gl3RankinSpec]) j
  have hpow : ‖(gl3RankinSpec.resCard : ℂ) ^ (-gl3RankinSpec.evalPoint)‖ = 1 / 3 := by
    dsimp only [gl3RankinSpec]
    have h3 : ((3 : ℕ) : ℂ) = (3 : ℂ) := by norm_num
    rw [h3, Complex.cpow_neg_one]
    norm_num
  rw [norm_mul, norm_mul, hpow]
  have hprod : ‖gl3RankinSpec.leftSatake i‖ * ‖gl3RankinSpec.rightSatake j‖ ≤ (1 / 2) * (1 / 2) :=
    mul_le_mul hli hrj (norm_nonneg _) (by norm_num)
  linarith

private theorem vandermondeFactor_fin2 {K : Type u} [CommRing K] (a b : K) :
    vandermondeFactor (![a, b] : Fin 2 → K) = a - b := by
  unfold vandermondeFactor
  rw [Fin.prod_univ_two]
  have hIoi0 : (Finset.Ioi (0 : Fin 2)) = {1} := by decide
  have hIoi1 : (Finset.Ioi (1 : Fin 2)) = ∅ := by decide
  rw [hIoi0, hIoi1]
  simp

/-- Closed `ℚ`-rational evaluation of the `2 × 2` Cauchy determinant and Euler factor on
`x = (1/2, 1/3)` and `y = (1/2, 1/5)`. -/
theorem det_cauchyKernelMatrix_rat_gl2 :
    (cauchyKernelMatrix (![1 / 2, 1 / 3] : Fin 2 → ℚ) ![1 / 2, 1 / 5]).det = 2 / 21 ∧
      eulerPairFactor (![1 / 2, 1 / 3] : Fin 2 → ℚ) ![1 / 2, 1 / 5] = 40 / 21 := by
  have hxy : ∀ i j : Fin 2,
      1 - (![1 / 2, 1 / 3] : Fin 2 → ℚ) i * (![1 / 2, 1 / 5] : Fin 2 → ℚ) j ≠ 0 :=
    fin2_forall (fin2_forall (by norm_num) (by norm_num)) (fin2_forall (by norm_num) (by norm_num))
  have heuler : eulerPairFactor (![1 / 2, 1 / 3] : Fin 2 → ℚ) ![1 / 2, 1 / 5] = 40 / 21 := by
    unfold eulerPairFactor
    rw [Fin.prod_univ_two]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨?_, heuler⟩
  rw [det_cauchyKernelMatrix _ _ hxy, heuler, vandermondeFactor_fin2, vandermondeFactor_fin2]
  norm_num

/-- Closed `ℚ`-rational evaluations of rank-`2` partition Schur polynomials at `α = (2, 3)` on
the partitions `(1, 0)`, `(2, 0)`, and `(2, 1)`. -/
theorem partSchur_rat_gl2_values :
    partSchur ![1, 0] (![2, 3] : Fin 2 → ℚ) = 5 ∧
      partSchur ![2, 0] (![2, 3] : Fin 2 → ℚ) = 19 ∧
      partSchur ![2, 1] (![2, 3] : Fin 2 → ℚ) = 30 := by
  have hreg : IsRegularEigen (![2, 3] : Fin 2 → ℚ) := isRegularEigen_pair (by norm_num)
  have hs10 : partSchur ![1, 0] (![2, 3] : Fin 2 → ℚ) = 5 := by
    rw [(partSchur_eq_det_div_vandermonde ![1, 0] hreg).1, vandermondeFactor_fin2,
      Matrix.det_fin_two]
    simp [partPowerMatrix, shiftedExp]
    norm_num
  have hs20 : partSchur ![2, 0] (![2, 3] : Fin 2 → ℚ) = 19 := by
    rw [(partSchur_eq_det_div_vandermonde ![2, 0] hreg).1, vandermondeFactor_fin2,
      Matrix.det_fin_two]
    simp [partPowerMatrix, shiftedExp]
    norm_num
  have hs21 : partSchur ![2, 1] (![2, 3] : Fin 2 → ℚ) = 30 := by
    have hshift : (![2, 1] : Fin 2 → ℕ) = fun i => (![1, 0] : Fin 2 → ℕ) i + 1 := by decide
    rw [hshift, partSchur_add_const ![1, 0] 1 hreg, hs10, Fin.prod_univ_two]
    norm_num
  exact ⟨hs10, hs20, hs21⟩

/-- Exact degree-`4` rational-in-`ℂ` evaluation and Cauchy series identity for `gl2RankinSpec`. -/
theorem gl2RankinSpec_value_and_tsum :
    gl2RankinSpec.resCard = 2 ∧
      rankinSpecValue gl2RankinSpec = 57600 / 42427 ∧
      (∑' f : {f : Fin 2 → ℕ // Antitone f},
        partSchur f.1 gl2RankinSpec.leftSatake * partSchur f.1 gl2RankinSpec.rightSatake *
          ((gl2RankinSpec.resCard : ℂ) ^ (-gl2RankinSpec.evalPoint)) ^ partDegree f.1) =
        57600 / 42427 := by
  have hval : rankinSpecValue gl2RankinSpec = 57600 / 42427 := by
    unfold rankinSpecValue
    rw [localRankinSelberg_eq_prod]
    dsimp only [gl2RankinSpec]
    rw [Nat.cast_ofNat, Complex.cpow_neg_one, Fin.prod_univ_two]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  exact ⟨rfl, hval, (rankinSpecValue_eq_cauchy_tsum isConvergentRankinSpec_gl2).2.trans hval⟩

/-- Closed field-projection verification and degree-`9` Cauchy identity for `gl3RankinSpec`. -/
theorem gl3RankinSpec_value_and_tsum :
    gl3RankinSpec.resCard = 3 ∧ gl3RankinSpec.evalPoint = 1 ∧ rankinSpecValue gl3RankinSpec ≠ 0 ∧
      (∑' f : {f : Fin 3 → ℕ // Antitone f},
        partSchur f.1 gl3RankinSpec.leftSatake * partSchur f.1 gl3RankinSpec.rightSatake *
          ((gl3RankinSpec.resCard : ℂ) ^ (-gl3RankinSpec.evalPoint)) ^ partDegree f.1) =
        rankinSpecValue gl3RankinSpec :=
  ⟨rfl, rfl, (rankinSpecValue_eq_cauchy_tsum isConvergentRankinSpec_gl3).1,
    (rankinSpecValue_eq_cauchy_tsum isConvergentRankinSpec_gl3).2⟩

/-! ### 6. Sharpness Counterexamples and Boundary Obstructions -/

/-- **Sharpness 1 (Boundary Pole Wall)**: when `α_0 β_0 X = 1` (`α = (1, 1/2)`, `β = (2, 1/3)`,
`X = 1/2`), the polynomial Euler denominator vanishes, the open-polydisk condition fails, and
the `(0, 0)` geometric channel diverges. -/
theorem sharpness_euler_pole_wall :
    eulerPairDenom (![1, 1 / 2] : Fin 2 → ℂ)
        (fun j => (![2, 1 / 3] : Fin 2 → ℂ) j * (1 / 2 : ℂ)) = 0 ∧
      ¬ IsPolydiskPair (![1, 1 / 2] : Fin 2 → ℂ) (![2, 1 / 3] : Fin 2 → ℂ) (1 / 2 : ℂ) ∧
      ¬ Summable (fun k : ℕ =>
        ((![1, 1 / 2] : Fin 2 → ℂ) 0 * (![2, 1 / 3] : Fin 2 → ℂ) 0 * (1 / 2 : ℂ)) ^ k) := by
  refine ⟨?_, fun hpoly => ?_, ?_⟩
  · unfold eulerPairDenom
    rw [Fin.prod_univ_two]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · have h00 : ‖(![1, 1 / 2] : Fin 2 → ℂ) 0 * (![2, 1 / 3] : Fin 2 → ℂ) 0 * (1 / 2 : ℂ)‖ < 1 :=
      hpoly 0 0
    norm_num at h00
  · rw [summable_geometric_iff_norm_lt_one]
    norm_num

/-- **Sharpness 2 (Spherical Constant-Term Truncation Gap)**: for `gl2RankinSpec`, the `f = 0`
spherical summand equals `1`, whereas `rankinSpecValue gl2RankinSpec = 57600 / 42427 ≠ 1`. -/
theorem sharpness_spherical_truncation_gap :
    partSchur (0 : Fin 2 → ℕ) gl2RankinSpec.leftSatake *
        partSchur (0 : Fin 2 → ℕ) gl2RankinSpec.rightSatake *
        ((gl2RankinSpec.resCard : ℂ) ^ (-gl2RankinSpec.evalPoint)) ^
          partDegree (0 : Fin 2 → ℕ) = 1 ∧
      rankinSpecValue gl2RankinSpec ≠ 1 := by
  refine ⟨?_, ?_⟩
  · rw [partSchur_zero isRegularEigen_gl2Left, partSchur_zero isRegularEigen_gl2Right,
      partDegree_zero, pow_zero]
    ring
  · rw [gl2RankinSpec_value_and_tsum.2.1]
    norm_num

/-- **Sharpness 3 (Singular Coalescing Parameter Wall)**: at coalescing parameters
`α = (1/2, 1/2)`, regularity fails and both `vandermondeFactor α = 0` and `weylPartNum f α = 0`
for all `f`, while the analytic Euler factor against `β = (1/3, 1/5)` at `X = 1/2` is nonzero. -/
theorem sharpness_singular_coalescing_wall :
    ¬ IsRegularEigen (![1 / 2, 1 / 2] : Fin 2 → ℂ) ∧
      vandermondeFactor (![1 / 2, 1 / 2] : Fin 2 → ℂ) = 0 ∧
      (∀ f : Fin 2 → ℕ, weylPartNum f (![1 / 2, 1 / 2] : Fin 2 → ℂ) = 0) ∧
      eulerPairFactor (![1 / 2, 1 / 2] : Fin 2 → ℂ)
        (fun j => (![1 / 3, 1 / 5] : Fin 2 → ℂ) j * (1 / 2 : ℂ)) ≠ 0 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have heq : (![1 / 2, 1 / 2] : Fin 2 → ℂ) 0 = (![1 / 2, 1 / 2] : Fin 2 → ℂ) 1 := rfl
  refine ⟨fun hreg => hreg 0 1 h01 heq, vandermondeFactor_eq_zero_of_eq h01 heq,
    fun f => weylPartNum_eq_zero_of_eq f h01 heq, eulerPairFactor_polydisk_ne_zero ?_⟩
  exact fin2_forall (fin2_forall (by norm_num) (by norm_num))
    (fin2_forall (by norm_num) (by norm_num))

/-! ### 7. Unified Shintani Spherical Whittaker and Rankin–Selberg Torus Synthesis -/

/-- Diagonal Iwasawa Haar-measure Whittaker pairing term
`W_{1,v}^0(diag(ϖ^f)) · W_{2,v}^0(diag(ϖ^f)) · δ_B^{-1}(diag(ϖ^f))` on `f : Fin n → ℕ`
(Shintani 1976, Thm. 1, Jacquet–Shalika 1981, Prop. 2.3, Bump 1997, Prop. 3.8.1 & Thm. 4.6.5). -/
noncomputable def whittakerTorusTerm {n : ℕ} {K : Type u} [Field K]
    (qUnit qHalf : Kˣ) (alpha beta : Fin n → Kˣ) (f : Fin n → ℕ) : K :=
  shintaniWhittaker qHalf alpha (fun i => (f i : ℤ)) *
    shintaniWhittaker qHalf beta (fun i => (f i : ℤ)) *
    ((qUnit ^ halfModulusExp (fun i => (f i : ℤ)) : Kˣ) : K)

/-- Coercing invertible Satake parameters `alpha : Fin n → Kˣ` identifies `vandermondeFactor`
with `satakeVandermonde`. -/
@[scoped simp]
theorem vandermondeFactor_units_eq {n : ℕ} {K : Type u} [Field K] (alpha : Fin n → Kˣ) :
    vandermondeFactor (fun i => (alpha i : K)) = satakeVandermonde alpha := rfl

/-- Regularity of coerced unit parameters in `K` is equivalent to `IsRegularSatake`. -/
theorem isRegularEigen_units_iff {n : ℕ} {K : Type u} [Field K] (alpha : Fin n → Kˣ) :
    IsRegularEigen (fun i => (alpha i : K)) ↔ IsRegularSatake alpha := by
  refine ⟨fun h i j hij heq => h i j hij (congrArg Units.val heq), fun h i j hij heq => ?_⟩
  exact h i j hij (Units.ext heq)

/-- On every nonnegative coweight `f : Fin n → ℕ` and unit Satake tuple `alpha : Fin n → Kˣ`,
`partSchur` agrees identically with `schurLaurent`. -/
theorem partSchur_units_eq_schurLaurent {n : ℕ} {K : Type u} [Field K]
    (f : Fin n → ℕ) (alpha : Fin n → Kˣ) :
    partSchur f (fun i => (alpha i : K)) = schurLaurent (fun i => (f i : ℤ)) alpha := by
  change weylPartNum f (fun i => (alpha i : K)) / vandermondeFactor (fun i => (alpha i : K)) =
    (∑ w : Equiv.Perm (Fin n), ((Equiv.Perm.sign w : ℤ) : K) *
      ∏ i : Fin n, ((alpha (w i) ^ ((f i : ℤ) + ((n : ℤ) - 1 - (i : ℕ))) : Kˣ) : K)) /
      satakeVandermonde alpha
  rw [vandermondeFactor_units_eq]
  congr 1
  unfold weylPartNum
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi : (i : ℕ) < n := i.isLt
  have hexp : ((shiftedExp f i : ℕ) : ℤ) = (f i : ℤ) + ((n : ℤ) - 1 - (i : ℕ)) := by
    dsimp only [shiftedExp, Fin.rev]
    omega
  rw [← hexp, zpow_natCast, Units.val_pow_eq_pow_val]

/-- On dominant nonnegative coweights (`Antitone f`) with `qHalf ^ 2 = qUnit`, the Borel
half-moduli in `whittakerTorusTerm` cancel `δ_B^{-1}` to leave `s_f(α) · s_f(β)`. -/
theorem whittakerTorusTerm_of_dominant {n : ℕ} {K : Type u} [Field K]
    {qUnit qHalf : Kˣ} (hsq : qHalf ^ 2 = qUnit) (alpha beta : Fin n → Kˣ)
    {f : Fin n → ℕ} (hf : Antitone f) :
    whittakerTorusTerm qUnit qHalf alpha beta f =
      partSchur f (fun i => (alpha i : K)) * partSchur f (fun i => (beta i : K)) := by
  have hdom : IsDominantCoweight (fun i => (f i : ℤ)) :=
    fun i j hij => Int.ofNat_le.mpr (hf hij)
  unfold whittakerTorusTerm
  rw [shintaniWhittaker_of_dominant qHalf alpha hdom,
    shintaniWhittaker_of_dominant qHalf beta hdom,
    partSchur_units_eq_schurLaurent, partSchur_units_eq_schurLaurent]
  set E : ℤ := halfModulusExp (fun i => (f i : ℤ))
  have hmod : borelHalfModulus qHalf (fun i => (f i : ℤ)) *
      borelHalfModulus qHalf (fun i => (f i : ℤ)) * ((qUnit ^ E : Kˣ) : K) = 1 := by
    have hsq2 : borelHalfModulus qHalf (fun i => (f i : ℤ)) *
        borelHalfModulus qHalf (fun i => (f i : ℤ)) =
        borelHalfModulus qHalf (fun i => (f i : ℤ)) ^ 2 := (sq _).symm
    rw [hsq2, borelHalfModulus_sq hsq (fun i => (f i : ℤ)), ← Units.val_mul, ← zpow_add,
      neg_add_cancel, zpow_zero, Units.val_one]
  calc
    (borelHalfModulus qHalf (fun i => (f i : ℤ)) * schurLaurent (fun i => (f i : ℤ)) alpha) *
        (borelHalfModulus qHalf (fun i => (f i : ℤ)) * schurLaurent (fun i => (f i : ℤ)) beta) *
        ((qUnit ^ E : Kˣ) : K) =
      (borelHalfModulus qHalf (fun i => (f i : ℤ)) *
          borelHalfModulus qHalf (fun i => (f i : ℤ)) * ((qUnit ^ E : Kˣ) : K)) *
        (schurLaurent (fun i => (f i : ℤ)) alpha * schurLaurent (fun i => (f i : ℤ)) beta) := by
      ring
    _ = schurLaurent (fun i => (f i : ℤ)) alpha * schurLaurent (fun i => (f i : ℤ)) beta := by
      rw [hmod, one_mul]

/-- Outside the dominant cone (`¬ Antitone f`), `whittakerTorusTerm` vanishes identically. -/
theorem whittakerTorusTerm_of_not_antitone {n : ℕ} {K : Type u} [Field K]
    (qUnit qHalf : Kˣ) (alpha beta : Fin n → Kˣ) {f : Fin n → ℕ} (hf : ¬ Antitone f) :
    whittakerTorusTerm qUnit qHalf alpha beta f = 0 := by
  have hndom : ¬ IsDominantCoweight (fun i => (f i : ℤ)) :=
    fun hdom => hf (fun i j hij => Int.ofNat_le.mp (hdom hij))
  unfold whittakerTorusTerm
  rw [shintaniWhittaker_of_not_dom qHalf alpha hndom, zero_mul, zero_mul]

/-- **Shintani–Jacquet–Shalika–Bump Diagonal Torus Rankin–Selberg Theorem**: summing the
Haar-weighted product of spherical Whittaker functions `whittakerTorusTerm` against `q_v^{-s |f|}`
over the dominant cone `{f : Fin n → ℕ // Antitone f}` evaluates to the degree-`n^2` unramified
local Rankin–Selberg Euler factor `localRankinSelbergFactor` (Shintani 1976, Thm. 1,
Jacquet–Shalika 1981, Prop. 2.3, Bump 1997, Prop. 3.8.1 & Thm. 4.6.5). -/
theorem shintani_rankinSelberg_torus_tsum {n : ℕ} {q : ℕ} (hq : 2 ≤ q)
    {qUnit qHalf : ℂˣ} (hsq : qHalf ^ 2 = qUnit) {alpha beta : Fin n → ℂˣ} {s : ℂ}
    (ha : IsRegularSatake alpha) (hb : IsRegularSatake beta)
    (hconv : IsPolydiskPair (fun i => (alpha i : ℂ)) (fun j => (beta j : ℂ)) ((q : ℂ) ^ (-s))) :
    (∑' f : {f : Fin n → ℕ // Antitone f},
        whittakerTorusTerm qUnit qHalf alpha beta f.1 * ((q : ℂ) ^ (-s)) ^ partDegree f.1) =
      localRankinSelbergFactor q (fun i => (alpha i : ℂ)) (fun j => (beta j : ℂ)) s := by
  have hcongr : (fun f : {f : Fin n → ℕ // Antitone f} =>
      whittakerTorusTerm qUnit qHalf alpha beta f.1 * ((q : ℂ) ^ (-s)) ^ partDegree f.1) =
    (fun f : {f : Fin n → ℕ // Antitone f} =>
      partSchur f.1 (fun i => (alpha i : ℂ)) *
        partSchur f.1 (fun j => (beta j : ℂ)) * ((q : ℂ) ^ (-s)) ^ partDegree f.1) := by
    ext f
    rw [whittakerTorusTerm_of_dominant hsq alpha beta f.2]
  rw [hcongr]
  exact (localRankinSelberg_eq_cauchy_tsum hq
    (isRegularEigen_units_iff alpha |>.mpr ha)
    (isRegularEigen_units_iff beta |>.mpr hb) hconv).2.2

/-- Closed rational `GL_2` Whittaker–Rankin–Selberg torus pairing certification at `q = 4`,
`qHalf = 2`, and `α = β = (3, 5)` (`0 ↦ 1`, `![1, 0] ↦ 64`, non-dominant `![0, 2] ↦ 0`). -/
theorem gl2_whittakerTorus_ground_cert :
    whittakerTorusTerm (gl2WhittakerSpec.qHalf ^ 2) gl2WhittakerSpec.qHalf
        gl2WhittakerSpec.satake gl2WhittakerSpec.satake 0 = 1 ∧
      whittakerTorusTerm (gl2WhittakerSpec.qHalf ^ 2) gl2WhittakerSpec.qHalf
        gl2WhittakerSpec.satake gl2WhittakerSpec.satake ![1, 0] = 64 ∧
      whittakerTorusTerm (gl2WhittakerSpec.qHalf ^ 2) gl2WhittakerSpec.qHalf
        gl2WhittakerSpec.satake gl2WhittakerSpec.satake ![0, 2] = 0 := by
  have hreg : IsRegularSatake gl2WhittakerSpec.satake := gl2WhittakerSpec_admissible.2
  have hw : shintaniWhittaker gl2WhittakerSpec.qHalf gl2WhittakerSpec.satake
      (minusculeCoweight 2) = 4 := gl2WhittakerSpec_eval_values.2.1
  have h10_eq : (fun i : Fin 2 => ((![1, 0] : Fin 2 → ℕ) i : ℤ)) = minusculeCoweight 2 := by
    ext i
    fin_cases i
    · rfl
    · rfl
  have h02_nd : ¬ Antitone (![0, 2] : Fin 2 → ℕ) := by
    intro h
    have hle : (![0, 2] : Fin 2 → ℕ) 1 ≤ (![0, 2] : Fin 2 → ℕ) 0 := h (by decide)
    norm_num at hle
  refine ⟨?_, ?_, whittakerTorusTerm_of_not_antitone _ _ _ _ h02_nd⟩
  · unfold whittakerTorusTerm
    have hz : (fun i : Fin 2 => (((0 : Fin 2 → ℕ) i : ℕ) : ℤ)) = 0 := rfl
    rw [hz, shintaniWhittaker_zero _ hreg, halfModulusExp_zero, zpow_zero, Units.val_one]
    ring
  · unfold whittakerTorusTerm
    have hq2 : (gl2WhittakerSpec.qHalf : ℚ) = 2 := rfl
    rw [h10_eq, hw, halfModulusExp_minuscule (by decide)]
    norm_num [Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, hq2]

end RepresentationTheory.PAdicGroups.CauchyDualPairing
