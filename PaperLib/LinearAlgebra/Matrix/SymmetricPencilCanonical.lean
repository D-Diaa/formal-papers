/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.SimilarityNorm
public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.LinearAlgebra.Matrix.SelfAdjointNilpotent
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.RingTheory.AlgebraTower
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Canonical Form for Real Symmetric Matrix Pencils

This module establishes the Uhlig (1976) / Lancaster--Rodman simultaneous congruence and
similarity canonical form for regular real symmetric matrix pencils `(B, A)` with `B` invertible.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `PaperLib.Matrix.realJordanBlock`, `PaperLib.Matrix.realJordanBlock_def`,
  `PaperLib.Matrix.realJordanBlock_apply`, `PaperLib.Matrix.realJordanBlock_one`,
  `PaperLib.Matrix.isSymm_reversal_mul_realJordanBlock`,
  `PaperLib.Matrix.not_posSemidef_reversal_mul_realJordanBlock_add_smul`: complex
  `(2 * k) × (2 * k)` real Jordan blocks, pencil symmetry, and non-semidefiniteness.
* `PaperLib.LinearMap.BilinForm.IsSymm.exists_real_selfAdjoint_complex_canonical_basis`,
  `PaperLib.LinearMap.BilinForm.IsSymm.exists_real_selfAdjoint_canonical_basis`: Newton
  quadratic-factor splitting and full canonical Jordan–reversal basis for `B`-self-adjoint
  operators.
* `PaperLib.Matrix.exists_symmetric_pencil_canonical_fin`,
  `PaperLib.Matrix.exists_symmetric_pencil_canonical`: Uhlig canonical form for real symmetric
  matrix pencils.
-/

public section

open LinearMap (BilinForm)
open scoped Polynomial

namespace PaperLib

namespace Matrix

open _root_.Matrix

/-! ### 1. Real Jordan blocks and pencil indefiniteness -/

section RealJordanBlock

/-- The `(2 * k) × (2 * k)` real Jordan block corresponding to complex conjugate eigenvalues
`a ± b * I`, partitioned into `k × k` blocks of size `2 × 2` with `Matrix.realModalBlock a b`
along the block diagonal and `1` (identity `2 × 2` blocks) on the first block superdiagonal. -/
@[expose] def realJordanBlock (k : ℕ) (a b : ℝ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ :=
  Matrix.of fun i j ↦
    if i.1 / 2 = j.1 / 2 then
      realModalBlock a b ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩ ⟨j.1 % 2, Nat.mod_lt _ two_pos⟩
    else if j.1 / 2 = i.1 / 2 + 1 ∧ i.1 % 2 = j.1 % 2 then 1 else 0

/-- Definitional expansion of `PaperLib.Matrix.realJordanBlock`. -/
theorem realJordanBlock_def (k : ℕ) (a b : ℝ) :
    realJordanBlock k a b = Matrix.of fun i j ↦
      if i.1 / 2 = j.1 / 2 then
        realModalBlock a b ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩ ⟨j.1 % 2, Nat.mod_lt _ two_pos⟩
      else if j.1 / 2 = i.1 / 2 + 1 ∧ i.1 % 2 = j.1 % 2 then 1 else 0 := rfl

/-- Entrywise evaluation of `PaperLib.Matrix.realJordanBlock`. -/
@[simp, grind =]
theorem realJordanBlock_apply (k : ℕ) (a b : ℝ) (i j : Fin (2 * k)) :
    realJordanBlock k a b i j =
      if i.1 / 2 = j.1 / 2 then
        realModalBlock a b ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩ ⟨j.1 % 2, Nat.mod_lt _ two_pos⟩
      else if j.1 / 2 = i.1 / 2 + 1 ∧ i.1 % 2 = j.1 % 2 then 1 else 0 := rfl

/-- A single-block (`k = 1`) real Jordan block reduces to `Matrix.realModalBlock a b`. -/
@[simp]
theorem realJordanBlock_one (a b : ℝ) : realJordanBlock 1 a b = realModalBlock a b := by
  ext i j
  have hi2 : i.1 < 2 := i.isLt; have hj2 : j.1 < 2 := j.isLt
  have him : (⟨i.1 % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = i := Fin.ext (Nat.mod_eq_of_lt hi2)
  have hjm : (⟨j.1 % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = j := Fin.ext (Nat.mod_eq_of_lt hj2)
  simp [realJordanBlock_apply, Nat.div_eq_of_lt hi2, Nat.div_eq_of_lt hj2, him, hjm]

private theorem val_rev_div_two {k : ℕ} (i : Fin (2 * k)) :
    (i.rev : ℕ) / 2 = k - 1 - i.1 / 2 := by have hi := i.isLt; rw [Fin.val_rev]; omega

private theorem val_rev_mod_two {k : ℕ} (i : Fin (2 * k)) :
    (i.rev : ℕ) % 2 = 1 - i.1 % 2 := by have hi := i.isLt; rw [Fin.val_rev]; omega

/-- The product `PaperLib.Matrix.reversal (2 * k) ℝ * PaperLib.Matrix.realJordanBlock k a b`
is symmetric. -/
theorem isSymm_reversal_mul_realJordanBlock (k : ℕ) (a b : ℝ) :
    (reversal (2 * k) ℝ * realJordanBlock k a b).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, reversal_mul_apply, reversal_mul_apply]
  have hi : i.1 < 2 * k := i.isLt; have hj : j.1 < 2 * k := j.isLt
  have him : i.1 % 2 < 2 := Nat.mod_lt _ two_pos
  have hjm : j.1 % 2 < 2 := Nat.mod_lt _ two_pos
  simp only [realJordanBlock_apply, val_rev_div_two, val_rev_mod_two]
  by_cases hd : k - 1 - j.1 / 2 = i.1 / 2
  · have hd' : k - 1 - i.1 / 2 = j.1 / 2 := by omega
    simp only [hd, hd', ↓reduceIte]
    rcases (by omega : i.1 % 2 = 0 ∨ i.1 % 2 = 1) with hi0 | hi0 <;>
      rcases (by omega : j.1 % 2 = 0 ∨ j.1 % 2 = 1) with hj0 | hj0 <;>
      simp [hi0, hj0, realModalBlock_apply]
  · have hd' : k - 1 - i.1 / 2 ≠ j.1 / 2 := by omega
    simp only [hd, hd', ↓reduceIte]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (by omega : j.1 / 2 = k - 1 - i.1 / 2 + 1 ∧ 1 - i.1 % 2 = j.1 % 2) h2
    · exact absurd (by omega : i.1 / 2 = k - 1 - j.1 / 2 + 1 ∧ 1 - j.1 % 2 = i.1 % 2) h1
    · rfl

/-- No linear pencil combination
`reversal (2 * k) ℝ * realJordanBlock k a b + μ • reversal (2 * k) ℝ` with `0 < k` and `b ≠ 0`
can be positive semidefinite. -/
theorem not_posSemidef_reversal_mul_realJordanBlock_add_smul {k : ℕ} (hk : 0 < k) {a b : ℝ}
    (hb : b ≠ 0) (μ : ℝ) :
    ¬ (reversal (2 * k) ℝ * realJordanBlock k a b + μ • reversal (2 * k) ℝ).PosSemidef := by
  intro hpsd
  set M := reversal (2 * k) ℝ * realJordanBlock k a b + μ • reversal (2 * k) ℝ
  by_cases hk1 : k = 1
  · subst hk1
    let i0 : Fin (2 * 1) := ⟨0, by omega⟩; let i1 : Fin (2 * 1) := ⟨1, by omega⟩
    have h00 : M i0 i0 = -b := by
      simp [M, reversal_mul_apply, reversal_apply, i0, realModalBlock_apply]
    have h11 : M i1 i1 = b := by
      simp [M, reversal_mul_apply, reversal_apply, i1, realModalBlock_apply]
    have hn0 : 0 ≤ M i0 i0 := hpsd.diag_nonneg; have hn1 : 0 ≤ M i1 i1 := hpsd.diag_nonneg
    rw [h00] at hn0; rw [h11] at hn1; exact hb (by linarith)
  · have hk2 : 2 ≤ k := by omega
    let i0 : Fin (2 * k) := ⟨0, by omega⟩; let j0 : Fin (2 * k) := ⟨2 * k - 2, by omega⟩
    have hrev0 : (i0.rev : ℕ) = 2 * k - 1 := by simp [i0]
    have hdiv1 : (i0.rev : ℕ) / 2 = k - 1 := by rw [hrev0]; omega
    have hmod1 : (i0.rev : ℕ) % 2 = 1 := by rw [hrev0]; omega
    have h00 : M i0 i0 = 0 := by
      have hr00 : reversal (2 * k) ℝ i0 i0 = 0 := by
        rw [reversal_apply, ite_eq_right_iff]; intro h
        have hv := congrArg Fin.val h; rw [hrev0] at hv; simp [i0] at hv; omega
      have hdiv2 : (i0 : ℕ) / 2 = 0 := by simp [i0]
      have h1 : k - 1 ≠ 0 := by omega
      have h2 : ¬ (0 = k - 1 + 1 ∧ (i0.rev : ℕ) % 2 = (i0 : ℕ) % 2) := fun h ↦ by omega
      simp only [M, Matrix.add_apply, Matrix.smul_apply, hr00, smul_zero, add_zero,
        reversal_mul_apply, realJordanBlock_apply, hdiv1, hdiv2, h1, h2, ↓reduceIte]
    have h0j : M i0 j0 = -b := by
      have hr0j : reversal (2 * k) ℝ i0 j0 = 0 := by
        rw [reversal_apply, ite_eq_right_iff]; intro h
        have hv := congrArg Fin.val h; rw [hrev0] at hv; simp [j0] at hv; omega
      have hdiv2 : (j0 : ℕ) / 2 = k - 1 := by simp [j0]; omega
      have hmod2 : (j0 : ℕ) % 2 = 0 := by simp [j0]; omega
      simp only [M, Matrix.add_apply, Matrix.smul_apply, hr0j, smul_zero, add_zero,
        reversal_mul_apply, realJordanBlock_apply, hdiv1, hdiv2, hmod1, hmod2, ↓reduceIte,
        realModalBlock_apply]; rfl
    have hj0 : M j0 i0 = -b := ((hpsd.isHermitian : M.IsSymm).apply i0 j0).trans h0j
    let t : ℝ := (M j0 j0 + 1) / (2 * b)
    let x : Fin (2 * k) → ℝ := t • Pi.single i0 1 + Pi.single j0 1
    have hnonneg : 0 ≤ star x ⬝ᵥ (M *ᵥ x) := hpsd.dotProduct_mulVec_nonneg x
    have hMe : ∀ l : Fin (2 * k), M *ᵥ Pi.single l (1 : ℝ) = M.col l := fun l ↦ by
      ext p; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hse : ∀ (l : Fin (2 * k)) (v : Fin (2 * k) → ℝ), Pi.single l (1 : ℝ) ⬝ᵥ v = v l :=
      fun l v ↦ by simp [dotProduct, Pi.single_apply]
    have hxM : M *ᵥ x = t • M.col i0 + M.col j0 := by simp only [x, mulVec_add, mulVec_smul, hMe]
    have hquad : star x ⬝ᵥ (M *ᵥ x) = 2 * t * (-b) + M j0 j0 := by
      rw [star_trivial, hxM]
      simp only [x, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        hse, Matrix.col_apply, h00, h0j, hj0]; ring
    have hbad : 2 * t * (-b) + M j0 j0 = -1 := by dsimp only [t]; field_simp [hb]; ring
    rw [hquad, hbad] at hnonneg; linarith

end RealJordanBlock

/-! ### 2. Newton inverse square root and complexified canonical decomposition -/

section ComplexStructure

private noncomputable def invSqrtPoly : ℕ → ℝ[X]
  | 0 => 1
  | t + 1 =>
    let q := invSqrtPoly t; q + Polynomial.C (1 / 2 : ℝ) * q * (1 - (1 - Polynomial.X) * q ^ 2)

private theorem invSqrtPoly_eval_zero (t : ℕ) : (invSqrtPoly t).eval 0 = 1 := by induction t with
  | zero => simp [invSqrtPoly]
  | succ t ih =>
    simp only [invSqrtPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_pow, ih]
    norm_num

private theorem pow_two_pow_dvd_invSqrtPoly_error (t : ℕ) :
    Polynomial.X ^ (2 ^ t) ∣ 1 - (1 - Polynomial.X) * (invSqrtPoly t) ^ 2 := by induction t with
  | zero =>
    simp only [pow_zero, pow_one, invSqrtPoly, one_pow, mul_one, sub_sub_cancel]; exact dvd_refl _
  | succ t ih =>
    set q := invSqrtPoly t; set e := 1 - (1 - Polynomial.X) * q ^ 2
    have h1X : (1 - Polynomial.X) * q ^ 2 = 1 - e := by simp [e]
    have h2 : Polynomial.C (1 / 2 : ℝ) * 2 = (1 : ℝ[X]) := by
      rw [← map_ofNat (Polynomial.C : ℝ →+* ℝ[X]) 2, ← map_mul]; norm_num
    have h4 : Polynomial.C (1 / 2 : ℝ) ^ 2 = Polynomial.C (1 / 4 : ℝ) := by rw [← map_pow]; norm_num
    have h34 : 1 - Polynomial.C (1 / 4 : ℝ) = Polynomial.C (3 / 4 : ℝ) := by
      rw [← map_one (Polynomial.C : ℝ →+* ℝ[X]), ← map_sub]; norm_num
    have hstep : 1 - (1 - Polynomial.X) * (invSqrtPoly (t + 1)) ^ 2 =
        e ^ 2 * (Polynomial.C (3 / 4 : ℝ) + Polynomial.C (1 / 4 : ℝ) * e) := by
      calc 1 - (1 - Polynomial.X) * (q + Polynomial.C (1 / 2 : ℝ) * q * e) ^ 2
          = 1 - ((1 - Polynomial.X) * q ^ 2) * (1 + (Polynomial.C (1 / 2 : ℝ) * 2) * e +
              Polynomial.C (1 / 2 : ℝ) ^ 2 * e ^ 2) := by ring
        _ = 1 - (1 - e) * (1 + e + Polynomial.C (1 / 4 : ℝ) * e ^ 2) := by rw [h1X, h2, one_mul, h4]
        _ = e ^ 2 * (Polynomial.C (3 / 4 : ℝ) + Polynomial.C (1 / 4 : ℝ) * e) := by rw [← h34]; ring
    rw [hstep, pow_succ, pow_mul]; exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ih 2) _

private lemma commute_aeval_right {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {x y : A} (h : Commute x y) (p : R[X]) : Commute x (Polynomial.aeval y p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add]; exact hp.add_right hq
  | monomial k r =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact (h.pow_right k).smul_right r

@[ext]
private structure ComplexVec {U : Type*} [AddCommGroup U] [Module ℝ U]
    {J0 : Module.End ℝ U} (hJ0 : J0 ^ 2 = -1) : Type _ where
  val : U

private instance instAddCommGroupComplexVec {U : Type*} [AddCommGroup U] [Module ℝ U]
    {J0 : Module.End ℝ U} (hJ0 : J0 ^ 2 = -1) : AddCommGroup (ComplexVec hJ0) where
  add x y := ⟨x.val + y.val⟩; zero := ⟨0⟩; neg x := ⟨-x.val⟩; sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩; zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := ComplexVec.ext (add_assoc _ _ _); add_zero _ := ComplexVec.ext (add_zero _)
  zero_add _ := ComplexVec.ext (zero_add _); neg_add_cancel _ := ComplexVec.ext (neg_add_cancel _)
  add_comm _ _ := ComplexVec.ext (add_comm _ _); zsmul_zero' _ := ComplexVec.ext (zero_zsmul _)
  sub_eq_add_neg _ _ := ComplexVec.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ComplexVec.ext (zero_nsmul _); nsmul_succ n _ := ComplexVec.ext (succ_nsmul _ n)
  zsmul_succ' n _ := ComplexVec.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := ComplexVec.ext (SubNegMonoid.zsmul_neg' n _)

private instance instModuleComplexComplexVec {U : Type*} [AddCommGroup U] [Module ℝ U]
    {J0 : Module.End ℝ U} (hJ0 : J0 ^ 2 = -1) : Module ℂ (ComplexVec hJ0) where
  smul z x := ⟨z.re • x.val + z.im • J0 x.val⟩
  one_smul x := by ext; change (1 : ℂ).re • x.val + (1 : ℂ).im • J0 x.val = x.val; simp
  mul_smul z w x := by
    have hJJ : ∀ u : U, J0 (J0 u) = -u := fun u ↦ by
      rw [← mul_apply_eq_comp, ← sq, hJ0, LinearMap.neg_apply, one_apply_eq_self]
    ext
    change (z * w).re • x.val + (z * w).im • J0 x.val =
      z.re • (w.re • x.val + w.im • J0 x.val) + z.im • J0 (w.re • x.val + w.im • J0 x.val)
    simp only [Complex.mul_re, Complex.mul_im, sub_smul, add_smul, map_add, map_smul,
      smul_add, smul_smul, hJJ, smul_neg]; abel
  smul_zero z := by ext; change z.re • (0 : U) + z.im • J0 0 = 0; simp
  smul_add z x y := by
    ext; change z.re • (x.val + y.val) + z.im • J0 (x.val + y.val) =
      (z.re • x.val + z.im • J0 x.val) + (z.re • y.val + z.im • J0 y.val)
    simp only [map_add, smul_add]; abel
  add_smul z w x := by
    ext; change (z + w).re • x.val + (z + w).im • J0 x.val =
      (z.re • x.val + z.im • J0 x.val) + (w.re • x.val + w.im • J0 x.val)
    simp only [Complex.add_re, Complex.add_im, add_smul]; abel
  zero_smul x := by ext; change (0 : ℂ).re • x.val + (0 : ℂ).im • J0 x.val = 0; simp

private theorem complexVec_smul_val {U : Type*} [AddCommGroup U] [Module ℝ U]
    {J0 : Module.End ℝ U} (hJ0 : J0 ^ 2 = -1) (z : ℂ) (x : ComplexVec hJ0) :
    (z • x).val = z.re • x.val + z.im • J0 x.val := rfl

private noncomputable def complexVecRealEquiv {U : Type*} [AddCommGroup U] [Module ℝ U]
    {J0 : Module.End ℝ U} (hJ0 : J0 ^ 2 = -1) : ComplexVec hJ0 ≃ₗ[ℝ] U where
  toFun := ComplexVec.val; invFun := ComplexVec.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl
  map_smul' r x := by change (r : ℂ).re • x.val + (r : ℂ).im • J0 x.val = r • x.val; simp

private def blockTwoEquiv (c : ℕ) : Fin c × Fin 2 ≃ Fin (2 * c) where
  toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  invFun m := (⟨m.1 / 2, by omega⟩, ⟨m.1 % 2, Nat.mod_lt _ two_pos⟩)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv m := by ext; dsimp; omega

private lemma blockTwoEquiv_div (c : ℕ) (i : Fin c) (r : Fin 2) :
    (blockTwoEquiv c (i, r) : ℕ) / 2 = i.1 := by change (2 * i.1 + r.1) / 2 = i.1; omega

private lemma blockTwoEquiv_mod (c : ℕ) (i : Fin c) (r : Fin 2) :
    (blockTwoEquiv c (i, r) : ℕ) % 2 = r.1 := by change (2 * i.1 + r.1) % 2 = r.1; omega

private noncomputable def basisOneNegI : Module.Basis (Fin 2) ℝ ℂ :=
  Complex.basisOneI.unitsSMul (fun i ↦ if i = 0 then (1 : ℝˣ) else -1)

private theorem realJordanBlock_sum_col {U : Type*} [AddCommGroup U] [Module ℝ U]
    {c : ℕ} (a b : ℝ) (v : Fin (2 * c) → U) (m : Fin (2 * c)) :
    (∑ l : Fin (2 * c), realJordanBlock c a b l m • v l) =
      (let k := m.1 / 2
       let u0 := v ⟨2 * k, by have := m.isLt; omega⟩
       let u1 := v ⟨2 * k + 1, by have := m.isLt; omega⟩
       (if m.1 % 2 = 0 then a • u0 - b • u1 else b • u0 + a • u1) +
         if hk : 0 < k then v ⟨2 * (k - 1) + m.1 % 2, by have := m.isLt; omega⟩ else 0) := by
  have hm := m.isLt; let k : ℕ := m.1 / 2; let kFin : Fin c := ⟨k, by omega⟩
  have hsplit : (∑ l : Fin (2 * c), realJordanBlock c a b l m • v l) =
      ∑ p : Fin c × Fin 2, realJordanBlock c a b (blockTwoEquiv c p) m •
        v (blockTwoEquiv c p) :=
    Fintype.sum_equiv (blockTwoEquiv c).symm _ _ fun l ↦ by simp
  rw [hsplit, Fintype.sum_prod_type, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kFin)]
  have hdiag : ∀ l ∈ Finset.univ.erase kFin,
      (∑ r : Fin 2, realJordanBlock c a b (blockTwoEquiv c (l, r)) m •
        v (blockTwoEquiv c (l, r))) =
      if hl : k = l.1 + 1 then v ⟨2 * l.1 + m.1 % 2, by omega⟩ else 0 := fun l hl ↦ by
    have hne : l.1 ≠ k := fun h ↦ Finset.ne_of_mem_erase hl (Fin.ext h)
    rw [Fin.sum_univ_two]
    simp only [realJordanBlock_apply, blockTwoEquiv_div, blockTwoEquiv_mod, hne, ↓reduceIte,
      show m.1 / 2 = k from rfl]
    rcases (by omega : m.1 % 2 = 0 ∨ m.1 % 2 = 1) with hr0 | hr1
    · simp only [hr0, Fin.val_zero, Fin.val_one, ↓reduceIte, and_true, one_ne_zero, and_false,
        zero_smul, add_zero]
      by_cases hk1 : k = l.1 + 1 <;> simp [hk1, blockTwoEquiv]
    · simp only [hr1, Fin.val_zero, Fin.val_one, zero_ne_one, and_false, ↓reduceIte, and_true,
        zero_smul, zero_add]
      by_cases hk1 : k = l.1 + 1 <;> simp [hk1, blockTwoEquiv]
  have h_off : (∑ l ∈ Finset.univ.erase kFin, ∑ r : Fin 2,
        realJordanBlock c a b (blockTwoEquiv c (l, r)) m • v (blockTwoEquiv c (l, r))) =
      if hk : 0 < k then v ⟨2 * (k - 1) + m.1 % 2, by omega⟩ else 0 := by
    rw [Finset.sum_congr rfl hdiag]; split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k - 1, by omega⟩]
      · simp [Nat.sub_add_cancel hk]
      · intro l _ hne; rw [dite_eq_right_iff]
        intro hl; exact absurd (Fin.ext (by dsimp; omega)) hne
      · intro hmem; exact absurd (Finset.mem_erase.mpr ⟨fun h ↦ by
          have := congrArg Fin.val h; dsimp [kFin] at this; omega, Finset.mem_univ _⟩) hmem
    · exact Finset.sum_eq_zero fun l _ ↦ dite_eq_right_iff.mpr fun hl ↦ by omega
  rw [h_off, Fin.sum_univ_two]; congr 1
  have h00 : ∀ p q, realModalBlock a b ⟨0, p⟩ ⟨0, q⟩ = a := fun _ _ ↦ rfl
  have h10 : ∀ p q, realModalBlock a b ⟨1, p⟩ ⟨0, q⟩ = -b := fun _ _ ↦ rfl
  have h01 : ∀ p q, realModalBlock a b ⟨0, p⟩ ⟨1, q⟩ = b := fun _ _ ↦ rfl
  have h11 : ∀ p q, realModalBlock a b ⟨1, p⟩ ⟨1, q⟩ = a := fun _ _ ↦ rfl
  simp only [realJordanBlock_apply, blockTwoEquiv_div, blockTwoEquiv_mod,
    show kFin.1 = m.1 / 2 from rfl, ↓reduceIte]
  rcases (by omega : m.1 % 2 = 0 ∨ m.1 % 2 = 1) with hr0 | hr1
  · simp only [hr0, ↓reduceIte, Fin.val_zero, Fin.val_one, h00, h10, neg_smul, sub_eq_add_neg]
    rfl
  · simp only [hr1, ↓reduceIte, one_ne_zero, Fin.val_zero, Fin.val_one, h01, h11]; rfl

private theorem complex_quadratic_canonical_basis {U : Type*} [AddCommGroup U] [Module ℝ U]
    [FiniteDimensional ℝ U] {B : BilinForm ℝ U} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    {T : Module.End ℝ U} (hT : B.IsSelfAdjoint T) {a b : ℝ} (hb : 0 < b) {N : ℕ}
    (hN : ((T - a • (1 : Module.End ℝ U)) ^ 2 + (b ^ 2) • (1 : Module.End ℝ U)) ^ N = 0) :
    ∃ (s : ℕ) (cSizes : Fin s → ℕ) (_ : ∀ j, 0 < cSizes j)
      (_ : ∑ j, 2 * cSizes j = Module.finrank ℝ U)
      (bU : Module.Basis (Σ j : Fin s, Fin (2 * cSizes j)) ℝ U),
      (∀ j₁ m₁ j₂ m₂, B (bU ⟨j₁, m₁⟩) (bU ⟨j₂, m₂⟩) =
        if j₁ = j₂ then (if (m₁ : ℕ) + (m₂ : ℕ) + 1 = 2 * cSizes j₁ then 1 else 0) else 0) ∧
      (∀ j m, T (bU ⟨j, m⟩) =
        ∑ l : Fin (2 * cSizes j), realJordanBlock (cSizes j) a b l m • bU ⟨j, l⟩) := by
  classical
  let f : Module.End ℝ U := T - a • (1 : Module.End ℝ U)
  let R : Module.End ℝ U := (b ^ 2)⁻¹ • (f ^ 2 + (b ^ 2) • (1 : Module.End ℝ U))
  have hb0 : b ≠ 0 := hb.ne'; have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb0
  have hRN : R ^ N = 0 := by dsimp only [R]; rw [smul_pow, hN, smul_zero]
  have hf_adj : B.IsSelfAdjoint f := fun x y ↦ by
    simp only [f, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub,
      map_smul, hT x y]
  have hR_adj : B.IsSelfAdjoint R := fun x y ↦ by
    have hf2 : ∀ u v, B ((f ^ 2) u) v = B u ((f ^ 2) v) := fun u v ↦ by
      rw [pow_two f, mul_apply_eq_comp, mul_apply_eq_comp, hf_adj, hf_adj]
    simp only [R, LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self, map_smul,
      map_add, hf2 x y]
  have hcomm_fR : Commute f R := by
    change f * R = R * f; ext u
    have hf3 : f ((f ^ 2) u) = (f ^ 2) (f u) := by
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_succ', ← pow_succ]
    simp only [R, mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.add_apply, map_smul,
      map_add, one_apply_eq_self, hf3]
  let q : ℝ[X] := invSqrtPoly N
  let Pinv : Module.End ℝ U := Polynomial.aeval R q
  have hcomm_fP : Commute f Pinv := commute_aeval_right hcomm_fR q
  have hP_adj : B.IsSelfAdjoint Pinv := B.isSelfAdjoint_aeval hR_adj q
  have hPinv_sq : (1 - R) * Pinv ^ 2 = 1 := by
    have hdvdN : (Polynomial.X : ℝ[X]) ^ N ∣ (Polynomial.X : ℝ[X]) ^ (2 ^ N) :=
      pow_dvd_pow Polynomial.X (Nat.lt_two_pow_self (n := N)).le
    obtain ⟨_, hhpoly⟩ := hdvdN.trans (pow_two_pow_dvd_invSqrtPoly_error N)
    have heval := congrArg (Polynomial.aeval R) hhpoly
    simp only [map_sub, map_one, map_mul, map_pow, Polynomial.aeval_X, hRN, zero_mul] at heval
    exact (sub_eq_zero.mp heval).symm
  have h1mP_nil : (1 - Pinv) ^ N = 0 := by
    obtain ⟨rpoly, hrpoly⟩ := Polynomial.dvd_iff_isRoot.mpr
      (show Polynomial.IsRoot (1 - q) 0 by simp [Polynomial.IsRoot, q, invSqrtPoly_eval_zero])
    have heval : 1 - Pinv = R * Polynomial.aeval R rpoly := by
      simpa [Pinv] using congrArg (Polynomial.aeval R) hrpoly
    rw [heval, (commute_aeval_right (Commute.refl R) rpoly).mul_pow, hRN, zero_mul]
  have hf2_eq : f ^ 2 = -(b ^ 2 • (1 - R)) := by
    ext u
    have hR : b ^ 2 • R u = (f ^ 2) u + b ^ 2 • u := by
      simp only [R, LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self, smul_smul,
        mul_inv_cancel₀ hb2, one_smul]
    simp only [LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self,
      smul_sub, hR]; abel
  let J0 : Module.End ℝ U := b⁻¹ • (f * Pinv)
  have hJ0_sq : J0 ^ 2 = -1 := by
    have hfp2 : (f * Pinv) ^ 2 = -(b ^ 2 • (1 : Module.End ℝ U)) := by
      rw [hcomm_fP.mul_pow, hf2_eq, neg_mul, smul_mul_assoc, hPinv_sq]
    rw [show J0 = b⁻¹ • (f * Pinv) from rfl, smul_pow, hfp2, smul_neg, smul_smul, inv_pow,
      inv_mul_cancel₀ hb2, one_smul]
  have hJ0_adj : B.IsSelfAdjoint J0 := fun x y ↦ by
    simp only [J0, LinearMap.smul_apply, mul_apply_eq_comp, map_smul]
    rw [hf_adj, hP_adj, ← mul_apply_eq_comp, ← hcomm_fP.eq, mul_apply_eq_comp]
  let N_re : Module.End ℝ U := f * (1 - Pinv)
  have hN_nil : N_re ^ N = 0 := by
    rw [((Commute.one_right f).sub_right hcomm_fP).mul_pow, h1mP_nil, mul_zero]
  have hN_adj : B.IsSelfAdjoint N_re := fun x y ↦ by
    simp only [N_re, mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self]
    rw [hf_adj, map_sub, LinearMap.sub_apply, hP_adj, ← mul_apply_eq_comp, ← hcomm_fP.eq,
      mul_apply_eq_comp, ← map_sub, ← map_sub]
  have hcomm_NJ0 : Commute N_re J0 := by
    have hNP : Commute (1 - Pinv) Pinv := (Commute.one_left Pinv).sub_left (Commute.refl Pinv)
    have hfN : Commute (1 - Pinv) f := (Commute.one_left f).sub_left hcomm_fP.symm
    exact ((Commute.refl f).mul_right hcomm_fP |>.mul_left (hfN.mul_right hNP)).smul_right b⁻¹
  have : FiniteDimensional ℝ (ComplexVec hJ0_sq) :=
    Module.Finite.equiv (complexVecRealEquiv hJ0_sq).symm
  have : FiniteDimensional ℂ (ComplexVec hJ0_sq) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ (ComplexVec hJ0_sq)
  have hJJ : ∀ u : U, J0 (J0 u) = -u := fun u ↦ by
    rw [← mul_apply_eq_comp, ← sq, hJ0_sq, LinearMap.neg_apply, one_apply_eq_self]
  let Btilde : BilinForm ℂ (ComplexVec hJ0_sq) := LinearMap.mk₂ ℂ
    (fun x y ↦ (B x.val y.val : ℂ) - Complex.I * (B x.val (J0 y.val) : ℂ))
    (fun x₁ x₂ y ↦ by
      simp only [show (x₁ + x₂).val = x₁.val + x₂.val from rfl, map_add, LinearMap.add_apply]
      push_cast; ring)
    (fun z x y ↦ by
      have hx : (z • x).val = z.re • x.val + z.im • J0 x.val := rfl
      have h2 : B (J0 x.val) (J0 y.val) = -B x.val y.val := by rw [hJ0_adj, hJJ, map_neg]
      simp only [hx, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hJ0_adj x.val y.val, h2]
      apply Complex.ext <;> simp; ring)
    (fun x y₁ y₂ ↦ by
      simp only [show (y₁ + y₂).val = y₁.val + y₂.val from rfl, map_add]; push_cast; ring)
    (fun z x y ↦ by
      simp only [show (z • y).val = z.re • y.val + z.im • J0 y.val from rfl, map_add, map_smul,
        hJJ, map_neg, smul_eq_mul]
      apply Complex.ext <;> simp; ring)
  have hBtilde_symm : Btilde.IsSymm := ⟨fun x y ↦ by
    dsimp [Btilde]; rw [hB.eq x.val y.val, hB.eq y.val (J0 x.val), hJ0_adj x.val y.val]⟩
  have hBtilde_nd : Btilde.Nondegenerate := by
    have hsep : Btilde.SeparatingLeft := fun x hx ↦ by
      have hval : x.val = 0 := hnd.1 x.val fun u ↦ by
        have h0 := congrArg Complex.re (hx ⟨u⟩); simpa [Btilde] using h0
      cases x; subst hval; rfl
    exact ⟨hsep, fun y hy ↦ hsep y fun x ↦ by rw [hBtilde_symm.eq]; exact hy x⟩
  let Ntilde : Module.End ℂ (ComplexVec hJ0_sq) :=
    { toFun := fun x ↦ ⟨N_re x.val⟩
      map_add' := fun x y ↦ congrArg ComplexVec.mk (map_add N_re x.val y.val)
      map_smul' := fun z x ↦ congrArg ComplexVec.mk <| by
        change N_re (z.re • x.val + z.im • J0 x.val) = z.re • N_re x.val + z.im • J0 (N_re x.val)
        simp only [map_add, map_smul]; congr 2
        rw [← mul_apply_eq_comp, hcomm_NJ0.eq, mul_apply_eq_comp] }
  have hNtilde_adj : Btilde.IsSelfAdjoint Ntilde := fun x y ↦ by
    change (B (N_re x.val) y.val : ℂ) - Complex.I * (B (N_re x.val) (J0 y.val) : ℂ) =
      (B x.val (N_re y.val) : ℂ) - Complex.I * (B x.val (J0 (N_re y.val)) : ℂ)
    rw [hN_adj x.val y.val, hN_adj x.val (J0 y.val),
      ← mul_apply_eq_comp N_re J0 y.val, hcomm_NJ0.eq, mul_apply_eq_comp J0 N_re y.val]
  have hNtilde_nil : IsNilpotent Ntilde := ⟨N, LinearMap.ext fun x ↦ congrArg ComplexVec.mk <| by
    have hpow : ∀ m : ℕ, ∀ v : ComplexVec hJ0_sq, (Ntilde ^ m) v = ⟨(N_re ^ m) v.val⟩ := fun m ↦ by
      induction m with | zero => intro v; rfl | succ m ih =>
        intro v; rw [pow_succ, mul_apply_eq_comp, ih (Ntilde v), pow_succ, mul_apply_eq_comp]; rfl
    change ((Ntilde ^ N) x).val = 0; rw [hpow N x, hN_nil, LinearMap.zero_apply]⟩
  obtain ⟨s, cSizes, hcSizes, hsumC, bC, hNtilde_b, hBtilde_b⟩ :=
    BilinForm.exists_nilpotent_selfAdjoint_reversal_basis_of_isAlgClosed
      hBtilde_symm hBtilde_nd hNtilde_adj hNtilde_nil Complex.I_ne_zero
  let e_sigma : (Σ j : Fin s, Fin (cSizes j)) × Fin 2 ≃ Σ j : Fin s, Fin (2 * cSizes j) :=
    { toFun := fun p ↦ ⟨p.1.1, blockTwoEquiv (cSizes p.1.1) (p.1.2, p.2)⟩
      invFun := fun q ↦ let pr := (blockTwoEquiv (cSizes q.1)).symm q.2; (⟨q.1, pr.1⟩, pr.2)
      left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp }
  let bU : Module.Basis (Σ j : Fin s, Fin (2 * cSizes j)) ℝ U :=
    ((basisOneNegI.smulTower' bC).map (complexVecRealEquiv hJ0_sq)).reindex e_sigma
  have hfinU : ∑ j, 2 * cSizes j = Module.finrank ℝ U := by
    rw [← Finset.mul_sum, hsumC, ← finrank_real_of_complex (ComplexVec hJ0_sq),
      (complexVecRealEquiv hJ0_sq).finrank_eq]
  have hb0' : basisOneNegI 0 = (1 : ℂ) := by
    simp [basisOneNegI, Module.Basis.unitsSMul_apply, Complex.coe_basisOneI]
  have hb1' : basisOneNegI 1 = -Complex.I := by
    simp [basisOneNegI, Module.Basis.unitsSMul_apply, Units.smul_def, Complex.coe_basisOneI]
  have hbU_even : ∀ (j : Fin s) (k : Fin (cSizes j)) (m : Fin (2 * cSizes j)),
      (m : ℕ) = 2 * k.1 → bU ⟨j, m⟩ = (bC ⟨j, k⟩).val := fun j k m hm ↦ by
    have h_inv : e_sigma.symm ⟨j, m⟩ = (⟨j, k⟩, 0) := e_sigma.symm_apply_eq.mpr <|
      Sigma.ext rfl (heq_of_eq (Fin.ext (by change m.1 = 2 * k.1 + 0; omega)))
    simp only [bU, Module.Basis.reindex_apply, h_inv, Module.Basis.map_apply,
      Module.Basis.smulTower'_apply, hb0', one_smul]; rfl
  have hbU_odd : ∀ (j : Fin s) (k : Fin (cSizes j)) (m : Fin (2 * cSizes j)),
      (m : ℕ) = 2 * k.1 + 1 → bU ⟨j, m⟩ = -J0 (bC ⟨j, k⟩).val := fun j k m hm ↦ by
    have h_inv : e_sigma.symm ⟨j, m⟩ = (⟨j, k⟩, 1) := e_sigma.symm_apply_eq.mpr <|
      Sigma.ext rfl (heq_of_eq (Fin.ext (by change m.1 = 2 * k.1 + 1; omega)))
    simp only [bU, Module.Basis.reindex_apply, h_inv, Module.Basis.map_apply,
      Module.Basis.smulTower'_apply, hb1']
    change ((-Complex.I : ℂ) • bC ⟨j, k⟩).val = -J0 (bC ⟨j, k⟩).val
    rw [complexVec_smul_val]; simp
  have hBU_re : ∀ j₁ k₁ j₂ k₂, B (bC ⟨j₁, k₁⟩).val (bC ⟨j₂, k₂⟩).val = 0 := fun j₁ k₁ j₂ k₂ ↦ by
    have h0 := congrArg Complex.re (hBtilde_b j₁ k₁ j₂ k₂)
    simp only [Btilde, LinearMap.mk₂_apply, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, sub_zero, mul_zero] at h0
    rw [h0]; split_ifs <;> simp
  have hBU_im : ∀ j₁ k₁ j₂ k₂, B (bC ⟨j₁, k₁⟩).val (-J0 (bC ⟨j₂, k₂⟩).val) =
      if j₁ = j₂ then (if (k₁ : ℕ) + (k₂ : ℕ) + 1 = cSizes j₁ then 1 else 0) else 0 :=
    fun j₁ k₁ j₂ k₂ ↦ by
    have h0 := congrArg Complex.im (hBtilde_b j₁ k₁ j₂ k₂)
    simp only [Btilde, LinearMap.mk₂_apply, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, zero_add, one_mul, zero_sub] at h0
    rw [map_neg, h0]; split_ifs <;> simp
  refine ⟨s, cSizes, hcSizes, hfinU, bU, ?_, ?_⟩
  · intro j₁ m₁ j₂ m₂
    let k₁ : Fin (cSizes j₁) := ⟨m₁.1 / 2, by omega⟩
    let k₂ : Fin (cSizes j₂) := ⟨m₂.1 / 2, by omega⟩
    have hm1 := m₁.isLt; have hm2 := m₂.isLt
    have hk1' : k₁.1 = m₁.1 / 2 := rfl; have hk2' : k₂.1 = m₂.1 / 2 := rfl
    rcases (by omega : m₁.1 % 2 = 0 ∨ m₁.1 % 2 = 1) with h1 | h1 <;>
      rcases (by omega : m₂.1 % 2 = 0 ∨ m₂.1 % 2 = 1) with h2 | h2
    · rw [hbU_even j₁ k₁ m₁ (by omega), hbU_even j₂ k₂ m₂ (by omega), hBU_re]
      split_ifs with hj hsum <;> [omega; rfl; rfl]
    · rw [hbU_even j₁ k₁ m₁ (by omega), hbU_odd j₂ k₂ m₂ (by omega), hBU_im]
      simp [show k₁.1 + k₂.1 + 1 = cSizes j₁ ↔ m₁.1 + m₂.1 + 1 = 2 * cSizes j₁ by omega]
    · rw [hbU_odd j₁ k₁ m₁ (by omega), hbU_even j₂ k₂ m₂ (by omega), hB.eq, hBU_im]
      by_cases hj : j₁ = j₂
      · subst hj
        simp [show k₂.1 + k₁.1 + 1 = cSizes j₁ ↔ m₁.1 + m₂.1 + 1 = 2 * cSizes j₁ by omega]
      · simp [hj, Ne.symm hj]
    · rw [hbU_odd j₁ k₁ m₁ (by omega), hbU_odd j₂ k₂ m₂ (by omega), map_neg, map_neg,
        LinearMap.neg_apply, neg_neg, hJ0_adj, hJJ, map_neg, hBU_re, neg_zero]
      split_ifs with hj hsum <;> [omega; rfl; rfl]
  · intro j m
    rw [realJordanBlock_sum_col a b (fun l ↦ bU ⟨j, l⟩) m]; dsimp only
    let k : Fin (cSizes j) := ⟨m.1 / 2, by omega⟩
    have hm := m.isLt; have hk' : k.1 = m.1 / 2 := rfl
    have hT_split : ∀ v : U, T v = a • v + b • J0 v + N_re v := fun v ↦ by
      have hbp : b • J0 v = (f * Pinv) v := by simp [J0, smul_smul, mul_inv_cancel₀ hb0]
      have hN : N_re v = f v - (f * Pinv) v := by simp [N_re, mul_apply_eq_comp, map_sub]
      rw [hbp, hN]; simp only [f, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
      abel
    have hN_even : N_re (bC ⟨j, k⟩).val =
        if hk0 : 0 < k.1 then (bC ⟨j, ⟨k.1 - 1, by omega⟩⟩).val else 0 := by
      have h0 := congrArg ComplexVec.val (hNtilde_b j k)
      change N_re (bC ⟨j, k⟩).val = _ at h0; rw [h0]; split_ifs <;> rfl
    have hN_odd : N_re (-J0 (bC ⟨j, k⟩).val) =
        if hk0 : 0 < k.1 then -J0 (bC ⟨j, ⟨k.1 - 1, by omega⟩⟩).val else 0 := by
      rw [map_neg, ← mul_apply_eq_comp, hcomm_NJ0.eq, mul_apply_eq_comp, hN_even]
      split_ifs <;> simp
    have hu0 : bU ⟨j, ⟨2 * (m.1 / 2), by omega⟩⟩ = (bC ⟨j, k⟩).val := hbU_even j k _ rfl
    have hu1 : bU ⟨j, ⟨2 * (m.1 / 2) + 1, by omega⟩⟩ = -J0 (bC ⟨j, k⟩).val := hbU_odd j k _ rfl
    rcases (by omega : m.1 % 2 = 0 ∨ m.1 % 2 = 1) with hm0 | hm1
    · rw [hbU_even j k m (by omega), hT_split, hN_even, hu0, hu1]; simp only [hm0, ↓reduceIte]
      congr 1
      · simp only [smul_neg, sub_eq_add_neg]; abel
      · by_cases hk0 : 0 < k.1
        · have hk0' : 0 < (m : ℕ) / 2 := hk0; simp only [hk0, hk0', ↓reduceDIte]
          exact (hbU_even j ⟨k.1 - 1, by omega⟩ ⟨2 * (m.1 / 2 - 1) + 0, by omega⟩ rfl).symm
        · have hk0' : ¬ 0 < (m : ℕ) / 2 := hk0; simp only [hk0, hk0', ↓reduceDIte]
    · rw [hbU_odd j k m (by omega), hT_split, hN_odd, map_neg, hJJ, neg_neg, smul_neg, hu0, hu1]
      simp only [show m.1 % 2 ≠ 0 by omega, ↓reduceIte]; congr 1
      · simp only [smul_neg]; abel
      · by_cases hk0 : 0 < k.1
        · have hk0' : 0 < (m : ℕ) / 2 := hk0; simp only [hk0, hk0', ↓reduceDIte]
          exact (hbU_odd j ⟨k.1 - 1, by omega⟩ ⟨2 * (m.1 / 2 - 1) + m.1 % 2, by omega⟩
            (by dsimp [k]; omega)).symm
        · have hk0' : ¬ 0 < (m : ℕ) / 2 := hk0; simp only [hk0, hk0', ↓reduceDIte]

end ComplexStructure

/-! ### 3. Primary splitting and canonical basis for real self-adjoint operators -/

section PrimaryBasis

private theorem exists_monic_irreducible_factor_minpoly {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (hn : 0 < Module.finrank ℝ V) (T : Module.End ℝ V) :
    ∃ p : ℝ[X], p.Monic ∧ Irreducible p ∧ p ∣ minpoly ℝ T ∧
      ((∃ lam : ℝ, p = Polynomial.X - Polynomial.C lam) ∨
        ∃ a b : ℝ, 0 < b ∧ p = (Polynomial.X - Polynomial.C a) ^ 2 + Polynomial.C (b ^ 2)) := by
  have : Nontrivial V := Module.finrank_pos_iff.mp hn
  have hT_int : IsIntegral ℝ T := Algebra.IsIntegral.isIntegral T; set m : ℝ[X] := minpoly ℝ T
  have hm_monic : m.Monic := minpoly.monic hT_int
  have hm_nu : ¬ IsUnit m := fun hu ↦ by
    have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hl := hm_monic.leadingCoeff; rw [Polynomial.leadingCoeff, hdeg0] at hl
    have hm1 : m = 1 := by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hl, map_one]
    have h0 : (1 : Module.End ℝ V) = 0 := by
      have h := minpoly.aeval ℝ T; change Polynomial.aeval T m = 0 at h; rwa [hm1, map_one] at h
    obtain ⟨v, hv⟩ := exists_ne (0 : V); exact hv (by simpa using LinearMap.congr_fun h0 v)
  obtain ⟨p₀, hp₀_irr, hp₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hm_nu hm_monic.ne_zero
  have hp₀_ne : p₀ ≠ 0 := hp₀_irr.ne_zero; let p : ℝ[X] := p₀ * Polynomial.C p₀.leadingCoeff⁻¹
  have hp_monic : p.Monic := Polynomial.monic_mul_leadingCoeff_inv hp₀_ne
  have hc_unit : IsUnit (Polynomial.C p₀.leadingCoeff⁻¹) :=
    Polynomial.isUnit_C.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp₀_ne)).isUnit
  have hp_irr : Irreducible p := (Associated.irreducible_iff ⟨hc_unit.unit, rfl⟩).mp hp₀_irr
  have hp_dvd : p ∣ m := hp₀_dvd.elim fun q hq ↦ ⟨q * Polynomial.C p₀.leadingCoeff, by
    rw [hq, mul_assoc, mul_left_comm (Polynomial.C p₀.leadingCoeff⁻¹), ← map_mul,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp₀_ne), map_one, mul_one]⟩
  have hdeg_le : p.natDegree ≤ 2 := hp_irr.natDegree_le_two
  have hdeg_pos : 0 < p.degree := Polynomial.degree_pos_of_irreducible hp_irr
  have hnat_pos : 0 < p.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr hdeg_pos
  refine ⟨p, hp_monic, hp_irr, hp_dvd, ?_⟩
  rcases (by omega : p.natDegree = 1 ∨ p.natDegree = 2) with h1 | h2
  · left; refine ⟨-p.coeff 0, ?_⟩; rw [map_neg, sub_neg_eq_add]; exact hp_monic.eq_X_add_C h1
  · right
    have hdeg_c : 0 < (p.map (algebraMap ℝ ℂ)).degree := by
      rw [Polynomial.degree_map_eq_of_injective (algebraMap ℝ ℂ).injective]; exact hdeg_pos
    obtain ⟨z, hz⟩ := Complex.exists_root hdeg_c
    have hzaeval : Polynomial.aeval z p = 0 := by
      rwa [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def] at hz
    have hzim : z.im ≠ 0 := by
      intro him
      have hzr : (z.re : ℂ) = z := Complex.ext rfl him.symm
      have haeval_re : Polynomial.aeval z.re p = 0 := (algebraMap ℝ ℂ).injective <| by
        rw [map_zero, ← Polynomial.aeval_algebraMap_apply, Complex.coe_algebraMap, hzr]
        exact hzaeval
      have hre : p.IsRoot z.re := by simpa [Polynomial.IsRoot, Polynomial.aeval_def] using haeval_re
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hre
      have hlin_nu : ¬ IsUnit (Polynomial.X - Polynomial.C z.re) := fun hu ↦ by
        have h := Polynomial.natDegree_eq_zero_of_isUnit hu; simp at h
      have hqu : IsUnit q := (hp_irr.isUnit_or_isUnit hq).resolve_left hlin_nu
      have hpdeg1 : p.natDegree = 1 := by
        rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z.re) hqu.ne_zero,
          Polynomial.natDegree_eq_zero_of_isUnit hqu, Polynomial.natDegree_X_sub_C]
      omega
    have hdvd_q := Polynomial.quadratic_dvd_of_aeval_eq_zero_im_ne_zero p hzaeval hzim
    set q2 : ℝ[X] :=
      Polynomial.X ^ 2 - Polynomial.C (2 * z.re) * Polynomial.X + Polynomial.C (‖z‖ ^ 2)
    have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + |z.im| ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, sq_abs, sq, sq]
    have hq2_id : q2 = (Polynomial.X - Polynomial.C z.re) ^ 2 + Polynomial.C (|z.im| ^ 2) := by
      simp only [q2, hnorm, map_add, map_mul, map_pow, map_ofNat]; ring
    have hdeg_lt : (Polynomial.C (|z.im| ^ 2)).degree <
        ((Polynomial.X - Polynomial.C z.re) ^ 2).degree :=
      Polynomial.degree_C_le.trans_lt
        (by rw [Polynomial.degree_pow, Polynomial.degree_X_sub_C]; norm_num)
    have hq2_monic : q2.Monic :=
      hq2_id ▸ ((Polynomial.monic_X_sub_C z.re).pow 2).add_of_left hdeg_lt
    have hp_deg_le : p.natDegree ≤ q2.natDegree := by
      rw [hq2_id, Polynomial.natDegree_add_eq_left_of_degree_lt hdeg_lt, Polynomial.natDegree_pow,
        Polynomial.natDegree_X_sub_C, mul_one, h2]
    have hp_eq :=
      Polynomial.eq_of_monic_of_dvd_of_natDegree_le hq2_monic hp_monic hdvd_q hp_deg_le
    exact ⟨z.re, |z.im|, abs_pos.mpr hzim, hp_eq.trans hq2_id⟩

private theorem ker_aeval_ne_bot_of_dvd_minpoly {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {T : Module.End ℝ V} {p : ℝ[X]} (hp_monic : p.Monic)
    (hp_deg : 0 < p.natDegree) (hp_dvd : p ∣ minpoly ℝ T) :
    LinearMap.ker (Polynomial.aeval T p) ≠ ⊥ := by
  have hT_int : IsIntegral ℝ T := Algebra.IsIntegral.isIntegral T; obtain ⟨q, hq⟩ := hp_dvd
  have hq_monic : q.Monic := hp_monic.of_mul_monic_left (hq ▸ minpoly.monic hT_int)
  have hq_deg : q.degree < (minpoly ℝ T).degree := by
    rw [hq, Polynomial.degree_mul, Polynomial.degree_eq_natDegree hp_monic.ne_zero,
      Polynomial.degree_eq_natDegree hq_monic.ne_zero]
    exact_mod_cast (by omega : q.natDegree < p.natDegree + q.natDegree)
  have hq_ne : Polynomial.aeval T q ≠ 0 :=
    fun h0 ↦ not_le.mpr hq_deg (minpoly.min ℝ T hq_monic h0)
  obtain ⟨v, hv⟩ : ∃ v : V, Polynomial.aeval T q v ≠ 0 := by
    by_contra h; push Not at h; exact hq_ne (LinearMap.ext h)
  intro hbot
  have hmem : Polynomial.aeval T q v ∈ LinearMap.ker (Polynomial.aeval T p) := by
    rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← map_mul, ← hq, minpoly.aeval,
      LinearMap.zero_apply]
  rw [hbot, Submodule.mem_bot] at hmem; exact hv hmem

private lemma castAdd_ne {m n : ℕ} {i₁ i₂ : Fin m} (h : i₁ ≠ i₂) :
    Fin.castAdd n i₁ ≠ Fin.castAdd n i₂ := fun e ↦ h (Fin.ext (by simpa using congrArg Fin.val e))

private lemma natAdd_ne {m n : ℕ} {i₁ i₂ : Fin n} (h : i₁ ≠ i₂) :
    Fin.natAdd m i₁ ≠ Fin.natAdd m i₂ :=
  fun e ↦ h (Fin.ext (by have := congrArg Fin.val e; simp at this; omega))

private lemma castAdd_ne_natAdd {m n : ℕ} (i : Fin m) (j : Fin n) :
    Fin.castAdd n i ≠ Fin.natAdd m j :=
  fun h ↦ by have := congrArg Fin.val h; simp at this; omega

private lemma finCast_heq {a b : ℕ} (hab : a = b) (k : Fin a) :
    (Fin.cast hab k : Fin b) ≍ k := by subst hab; rfl

private def sigmaAddCasesEquiv {p₁ p₂ : ℕ} {f₁ : Fin p₁ → ℕ} {f₂ : Fin p₂ → ℕ}
    {f : Fin (p₁ + p₂) → ℕ} (hf₁ : ∀ i, f (Fin.castAdd p₂ i) = f₁ i)
    (hf₂ : ∀ j, f (Fin.natAdd p₁ j) = f₂ j) :
    (Σ i : Fin p₁, Fin (f₁ i)) ⊕ (Σ j : Fin p₂, Fin (f₂ j)) ≃ Σ i : Fin (p₁ + p₂), Fin (f i) where
  toFun x := match x with
    | Sum.inl ⟨i, j⟩ => ⟨Fin.castAdd p₂ i, Fin.cast (hf₁ i).symm j⟩
    | Sum.inr ⟨i, j⟩ => ⟨Fin.natAdd p₁ i, Fin.cast (hf₂ i).symm j⟩
  invFun p := if hi : (p.1 : ℕ) < p₁ then
      let i' : Fin p₁ := ⟨p.1.1, hi⟩
      Sum.inl ⟨i', Fin.cast (by have h : p.1 = Fin.castAdd p₂ i' := Fin.ext rfl; rw [h, hf₁]) p.2⟩
    else let i' : Fin p₂ := ⟨p.1.1 - p₁, by omega⟩
      Sum.inr ⟨i', Fin.cast (by
        have h : p.1 = Fin.natAdd p₁ i' := Fin.ext (by simp [i']; omega); rw [h, hf₂]) p.2⟩
  left_inv x := by
    rcases x with ⟨i, j⟩ | ⟨i, j⟩
    · simp [i.isLt]
    · have hnot : ¬ (p₁ + i.1 < p₁) := by omega
      have hi' : (⟨p₁ + i.1 - p₁, by omega⟩ : Fin p₂) = i := Fin.ext (by dsimp; omega)
      simp only [hnot, ↓reduceDIte, Fin.val_natAdd]
      exact congrArg Sum.inr (Sigma.ext hi'
        (by dsimp only; rw [Fin.cast_cast]; exact finCast_heq _ j))
  right_inv p := by
    rcases p with ⟨i, j⟩
    by_cases hi : (i : ℕ) < p₁
    · simp only [hi, ↓reduceDIte]; ext <;> [rfl; simp]
    · simp only [hi, ↓reduceDIte]
      have hi' : Fin.natAdd p₁ ⟨i.1 - p₁, by omega⟩ = i := Fin.ext (by simp; omega)
      exact Sigma.ext hi' (by dsimp only; rw [Fin.cast_cast]; exact finCast_heq _ j)

private theorem sigmaAddCasesEquiv_symm_left {p₁ p₂ : ℕ} {f₁ : Fin p₁ → ℕ} {f₂ : Fin p₂ → ℕ}
    {f : Fin (p₁ + p₂) → ℕ} (hf₁ : ∀ i, f (Fin.castAdd p₂ i) = f₁ i)
    (hf₂ : ∀ j, f (Fin.natAdd p₁ j) = f₂ j) (i : Fin p₁) (j : Fin (f (Fin.castAdd p₂ i))) :
    (sigmaAddCasesEquiv hf₁ hf₂).symm ⟨Fin.castAdd p₂ i, j⟩ = Sum.inl ⟨i, Fin.cast (hf₁ i) j⟩ :=
  (sigmaAddCasesEquiv hf₁ hf₂).symm_apply_eq.mpr <| by simp [sigmaAddCasesEquiv]

private theorem sigmaAddCasesEquiv_symm_right {p₁ p₂ : ℕ} {f₁ : Fin p₁ → ℕ} {f₂ : Fin p₂ → ℕ}
    {f : Fin (p₁ + p₂) → ℕ} (hf₁ : ∀ i, f (Fin.castAdd p₂ i) = f₁ i)
    (hf₂ : ∀ j, f (Fin.natAdd p₁ j) = f₂ j) (i : Fin p₂) (j : Fin (f (Fin.natAdd p₁ i))) :
    (sigmaAddCasesEquiv hf₁ hf₂).symm ⟨Fin.natAdd p₁ i, j⟩ =
      Sum.inr ⟨i, Fin.cast (hf₂ i) j⟩ :=
  (sigmaAddCasesEquiv hf₁ hf₂).symm_apply_eq.mpr <| by simp [sigmaAddCasesEquiv]

private theorem exists_real_selfAdjoint_canonical_basis_aux :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
      Module.finrank ℝ V = n → ∀ {B : BilinForm ℝ V}, B.IsSymm → B.Nondegenerate →
        ∀ {T : Module.End ℝ V}, B.IsSelfAdjoint T →
        ∃ (r s : ℕ) (rSizes : Fin r → ℕ) (cSizes : Fin s → ℕ)
          (_ : ∀ i, 0 < rSizes i) (_ : ∀ j, 0 < cSizes j)
          (_ : (∑ i, rSizes i) + (∑ j, 2 * cSizes j) = Module.finrank ℝ V)
          (lam eps : Fin r → ℝ) (_ : ∀ i, eps i = 1 ∨ eps i = -1)
          (a b : Fin s → ℝ) (_ : ∀ j, 0 < b j)
          (basis : Module.Basis ((Σ i : Fin r, Fin (rSizes i)) ⊕
            (Σ j : Fin s, Fin (2 * cSizes j))) ℝ V),
          (∀ i₁ j₁ i₂ j₂, B (basis (Sum.inl ⟨i₁, j₁⟩)) (basis (Sum.inl ⟨i₂, j₂⟩)) =
            if i₁ = i₂ then
              (if (j₁ : ℕ) + (j₂ : ℕ) + 1 = rSizes i₁ then eps i₁ else 0)
            else 0) ∧
          (∀ i₁ j₁ i₂ j₂, B (basis (Sum.inr ⟨i₁, j₁⟩)) (basis (Sum.inr ⟨i₂, j₂⟩)) =
            if i₁ = i₂ then
              (if (j₁ : ℕ) + (j₂ : ℕ) + 1 = 2 * cSizes i₁ then 1 else 0)
            else 0) ∧
          (∀ x y, B (basis (Sum.inl x)) (basis (Sum.inr y)) = 0) ∧
          (∀ i j, T (basis (Sum.inl ⟨i, j⟩)) =
            lam i • basis (Sum.inl ⟨i, j⟩) +
              if hj : 0 < (j : ℕ) then basis (Sum.inl ⟨i, ⟨(j : ℕ) - 1, by omega⟩⟩) else 0) ∧
          (∀ j m, T (basis (Sum.inr ⟨j, m⟩)) =
            ∑ l : Fin (2 * cSizes j),
              realJordanBlock (cSizes j) (a j) (b j) l m • basis (Sum.inr ⟨j, l⟩)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ _ _ hn B hB hnd T hT
    classical
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have : Subsingleton V := Module.finrank_zero_iff.mp hn
      have : IsEmpty ((Σ i : Fin 0, Fin (Fin.elim0 i)) ⊕
          (Σ j : Fin 0, Fin (2 * Fin.elim0 j))) :=
        ⟨fun x ↦ match x with | Sum.inl ⟨i, _⟩ => Fin.elim0 i | Sum.inr ⟨j, _⟩ => Fin.elim0 j⟩
      refine ⟨0, 0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j,
        by simp [hn], Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, Fin.elim0, Fin.elim0,
        fun j ↦ Fin.elim0 j, Module.Basis.empty V, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j,
        fun ⟨i, _⟩ _ ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
    · obtain ⟨p, hp_monic, hp_irr, hp_dvd, hp_cases⟩ :=
        exists_monic_irreducible_factor_minpoly (hn.symm ▸ hn_pos) T
      have hp_deg : 0 < p.natDegree :=
        Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hp_irr)
      let g : Module.End ℝ V := Polynomial.aeval T p
      obtain ⟨N₀, hN₀⟩ :=
        Filter.eventually_atTop.mp (LinearMap.eventually_isCompl_ker_pow_range_pow g)
      let N : ℕ := max N₀ 1; have hN1 : 1 ≤ N := le_max_right N₀ 1
      obtain ⟨hrange, hndU, hndW⟩ :=
        hB.isCompl_orthogonal_ker_pow_aeval_of_isCompl hnd hT p (hN₀ N (le_max_left N₀ 1))
      let U : Submodule ℝ V := LinearMap.ker (g ^ N); let W : Submodule ℝ V := B.orthogonal U
      have hcompl : IsCompl U W := by
        simpa only [U, W, g, ← hrange] using hN₀ N (le_max_left N₀ 1)
      have hU_inv : ∀ u ∈ U, T u ∈ U := fun u hu ↦ by
        have hcomm : Commute T (g ^ N) := (commute_aeval_right (Commute.refl T) p).pow_right N
        change (g ^ N) (T u) = 0
        rw [← mul_apply_eq_comp, ← hcomm.eq, mul_apply_eq_comp, LinearMap.mem_ker.mp hu, map_zero]
      have hW_inv : ∀ w ∈ W, T w ∈ W := fun w hw u hu ↦ by rw [← hT u w]; exact hw _ (hU_inv u hu)
      have hU_ne : U ≠ ⊥ := fun hbot ↦ ker_aeval_ne_bot_of_dvd_minpoly hp_monic hp_deg hp_dvd <|
        eq_bot_iff.mpr fun v hv ↦ hbot ▸ (by
          rw [LinearMap.mem_ker, show N = (N - 1) + 1 by omega, pow_succ, mul_apply_eq_comp,
            LinearMap.mem_ker.mp hv, map_zero] : v ∈ U)
      obtain ⟨v0, hv0U, hv0_ne⟩ := (Submodule.ne_bot_iff U).mp hU_ne
      have hU_pos : 0 < Module.finrank ℝ U :=
        Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v0, hv0U⟩, by simpa using hv0_ne⟩
      have hfin_add := Submodule.finrank_add_eq_of_isCompl hcompl
      have hW_lt : Module.finrank ℝ W < n := by omega
      let BU : BilinForm ℝ U := B.restrict U; let BW : BilinForm ℝ W := B.restrict W
      let TU : Module.End ℝ U := T.restrict hU_inv; let TW : Module.End ℝ W := T.restrict hW_inv
      have hW_mem : ∀ v : V, v ∈ LinearMap.range (Polynomial.aeval T p ^ N) ↔ v ∈ W :=
        fun v ↦ by dsimp only [W, U, g]; rw [hrange]
      have hndW' : BW.Nondegenerate :=
        ⟨fun x hx ↦ Subtype.ext <|
          congrArg (fun z : LinearMap.range (Polynomial.aeval T p ^ N) ↦ z.1)
            (hndW.1 ⟨x.1, (hW_mem x.1).mpr x.2⟩ fun y ↦ hx ⟨y.1, (hW_mem y.1).mp y.2⟩),
         fun y hy ↦ Subtype.ext <|
          congrArg (fun z : LinearMap.range (Polynomial.aeval T p ^ N) ↦ z.1)
            (hndW.2 ⟨y.1, (hW_mem y.1).mpr y.2⟩ fun x ↦ hy ⟨x.1, (hW_mem x.1).mp x.2⟩)⟩
      have hTU_adj : BU.IsSelfAdjoint TU := fun x y ↦ hT x.1 y.1
      have hTW_adj : BW.IsSelfAdjoint TW := fun x y ↦ hT x.1 y.1
      obtain ⟨rW, sW, rSizesW, cSizesW, hrW, hcW, hsumW, lamW, epsW, hepsW, aW, bW, hbW, bW_basis,
          hW_BR, hW_BC, hW_BRC, hW_TR, hW_TC⟩ :=
        ih (Module.finrank ℝ W) hW_lt rfl (hB.restrict W) hndW' hTW_adj
      have hpow_sub : ∀ (k : ℕ) (x : U), ((TU ^ k) x : V) = (T ^ k) x.1 := fun k x ↦ by
        induction k with
        | zero => rfl
        | succ k ihk =>
          rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ihk]; rfl
      have haeval_sub : ∀ (q : ℝ[X]) (x : U),
          ((Polynomial.aeval TU q) x : V) = Polynomial.aeval T q x.1 := fun q x ↦ by
        induction q using Polynomial.induction_on' with
        | add q₁ q₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, Submodule.coe_add, h₁, h₂]
        | monomial k c =>
          simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
            Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
            LinearMap.smul_apply, Submodule.coe_smul, hpow_sub]
      have hgU_pow : (Polynomial.aeval TU p) ^ N = 0 := LinearMap.ext fun u ↦ Subtype.ext <| by
        change ((Polynomial.aeval TU p ^ N) u : V) = 0
        rw [← map_pow, haeval_sub, map_pow]; exact LinearMap.mem_ker.mp u.2
      rcases hp_cases with ⟨lam0, rfl⟩ | ⟨a0, b0, hb0, rfl⟩
      · let NU : Module.End ℝ U := TU - lam0 • (1 : Module.End ℝ U)
        have hNU_adj : BU.IsSelfAdjoint NU := fun x y ↦ by
          simp only [NU, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub,
            map_smul, hTU_adj x y]
        have hNU_nil : IsNilpotent NU := ⟨N, by
          simpa [NU, Algebra.algebraMap_eq_smul_one] using hgU_pow⟩
        obtain ⟨rU, rSizesU, hrU, hsumU, epsU, hepsU, bU, hU_N, hU_B⟩ :=
          BilinForm.exists_nilpotent_real_selfAdjoint_reversal_basis
            (hB.restrict U) hndU hNU_adj hNU_nil
        let r := rU + rW; let rSizes : Fin r → ℕ := Fin.addCases rSizesU rSizesW
        let lam : Fin r → ℝ := Fin.addCases (fun _ ↦ lam0) lamW
        let eps : Fin r → ℝ := Fin.addCases epsU epsW
        let eR := sigmaAddCasesEquiv (f := rSizes) Fin.addCases_left Fin.addCases_right
        let eTot := Equiv.sumCongr eR (Equiv.refl (Σ j : Fin sW, Fin (2 * cSizesW j)))
        let eProd := (Equiv.sumAssoc _ _ _).symm.trans eTot
        let basis := ((bU.prod bW_basis).map (Submodule.prodEquivOfIsCompl U W hcompl)).reindex
          eProd
        have hbL : ∀ (i : Fin rU) (j : Fin (rSizes (Fin.castAdd rW i))),
            basis (Sum.inl ⟨Fin.castAdd rW i, j⟩) =
              (bU ⟨i, Fin.cast (Fin.addCases_left i) j⟩ : V) := fun i j ↦ by
          simp [basis, eProd, eTot, eR, sigmaAddCasesEquiv_symm_left,
            Submodule.coe_prodEquivOfIsCompl']
        have hbR : ∀ (i : Fin rW) (j : Fin (rSizes (Fin.natAdd rU i))),
            basis (Sum.inl ⟨Fin.natAdd rU i, j⟩) =
              (bW_basis (Sum.inl ⟨i, Fin.cast (Fin.addCases_right i) j⟩) : V) := fun i j ↦ by
          simp [basis, eProd, eTot, eR, sigmaAddCasesEquiv_symm_right,
            Submodule.coe_prodEquivOfIsCompl']
        have hbC : ∀ (j : Fin sW) (m : Fin (2 * cSizesW j)),
            basis (Sum.inr ⟨j, m⟩) = (bW_basis (Sum.inr ⟨j, m⟩) : V) := fun j m ↦ by
          simp [basis, eProd, eTot, Submodule.coe_prodEquivOfIsCompl']
        have hsum_tot : (∑ i, rSizes i) + (∑ j, 2 * cSizesW j) = Module.finrank ℝ V := by
          simp only [r, rSizes, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
          rw [add_assoc, hsumW, hsumU]; exact hfin_add
        refine ⟨r, sW, rSizes, cSizesW,
          Fin.addCases (motive := fun x ↦ 0 < rSizes x)
            (fun i ↦ by simpa [rSizes] using hrU i) (fun i ↦ by simpa [rSizes] using hrW i),
          hcW, hsum_tot, lam, eps,
          Fin.addCases (motive := fun x ↦ eps x = 1 ∨ eps x = -1)
            (fun i ↦ by simpa [eps] using hepsU i) (fun i ↦ by simpa [eps] using hepsW i),
          aW, bW, hbW, basis, ?_, ?_, ?_, ?_, ?_⟩
        · intro i₁ j₁ i₂ j₂
          induction i₁ using Fin.addCases with
          | left i₁ =>
            induction i₂ using Fin.addCases with
            | left i₂ =>
              rw [hbL, hbL]; change BU _ _ = _; rw [hU_B]
              by_cases hi : i₁ = i₂
              · subst hi; simp [rSizes, eps]
              · simp [hi, castAdd_ne hi]
            | right i₂ =>
              rw [hbL, hbR, ite_eq_right (castAdd_ne_natAdd i₁ i₂)]
              exact (bW_basis _).2 _ (bU _).2
          | right i₁ =>
            induction i₂ using Fin.addCases with
            | left i₂ =>
              rw [hbR, hbL, hB.eq]; simp only [(castAdd_ne_natAdd _ _).symm, ↓reduceIte]
              exact (bW_basis _).2 _ (bU _).2
            | right i₂ =>
              rw [hbR, hbR]; change BW _ _ = _; rw [hW_BR]
              by_cases hi : i₁ = i₂
              · subst hi; simp [rSizes, eps]
              · simp [hi, natAdd_ne hi]
        · intro j₁ m₁ j₂ m₂; rw [hbC, hbC]; exact hW_BC j₁ m₁ j₂ m₂
        · rintro ⟨i, j⟩ ⟨j', m'⟩; rw [hbC]
          induction i using Fin.addCases with
          | left i => rw [hbL]; exact (bW_basis _).2 _ (bU _).2
          | right i => rw [hbR]; exact hW_BRC _ _
        · intro i j
          induction i using Fin.addCases with
          | left i =>
            rw [hbL]; let u0 := bU ⟨i, Fin.cast (Fin.addCases_left i) j⟩
            have hTU_eq : (TU u0 : V) = lam0 • (u0 : V) + (NU u0 : V) := by
              simpa only [Submodule.coe_add, Submodule.coe_smul] using
                congrArg Subtype.val (show TU u0 = lam0 • u0 + NU u0 by simp [NU])
            change (TU u0 : V) = _
            rw [hTU_eq, hU_N]; simp only [lam, Fin.addCases_left, Fin.val_cast]
            split_ifs with hj
            · congr 1
              exact (hbL i ⟨(j : ℕ) - 1, by have := j.isLt; simp [rSizes] at this; omega⟩).symm
            · rfl
          | right i =>
            rw [hbR]
            change (TW (bW_basis (Sum.inl ⟨i, Fin.cast (Fin.addCases_right i) j⟩)) : V) = _
            rw [hW_TR, Submodule.coe_add, Submodule.coe_smul]
            simp only [lam, Fin.addCases_right, Fin.val_cast]
            split_ifs with hj
            · congr 1
              exact (hbR i ⟨(j : ℕ) - 1, by have := j.isLt; simp [rSizes] at this; omega⟩).symm
            · rfl
        · intro j m; rw [hbC]; change (TW (bW_basis (Sum.inr ⟨j, m⟩)) : V) = _
          rw [hW_TC]; simp only [Submodule.coe_sum, Submodule.coe_smul]
          exact Finset.sum_congr rfl fun l _ ↦ by rw [hbC]
      · have hU_eq : ((TU - a0 • (1 : Module.End ℝ U)) ^ 2 +
            (b0 ^ 2) • (1 : Module.End ℝ U)) ^ N = 0 := by
          simpa [Algebra.algebraMap_eq_smul_one, smul_pow] using hgU_pow
        obtain ⟨sU, cSizesU, hcU, hsumU, bU, hU_B, hU_T⟩ :=
          complex_quadratic_canonical_basis (hB.restrict U) hndU hTU_adj hb0 hU_eq
        let s := sU + sW; let cSizes : Fin s → ℕ := Fin.addCases cSizesU cSizesW
        let a : Fin s → ℝ := Fin.addCases (fun _ ↦ a0) aW
        let b : Fin s → ℝ := Fin.addCases (fun _ ↦ b0) bW
        let eC := sigmaAddCasesEquiv (f₁ := fun j ↦ 2 * cSizesU j) (f₂ := fun j ↦ 2 * cSizesW j)
          (f := fun j ↦ 2 * cSizes j) (fun j ↦ by simp [cSizes]) (fun j ↦ by simp [cSizes])
        let eTot : ((Σ j : Fin sU, Fin (2 * cSizesU j)) ⊕
              ((Σ i : Fin rW, Fin (rSizesW i)) ⊕ (Σ j : Fin sW, Fin (2 * cSizesW j)))) ≃
            ((Σ i : Fin rW, Fin (rSizesW i)) ⊕ (Σ j : Fin s, Fin (2 * cSizes j))) :=
          { toFun := fun x ↦ match x with
              | Sum.inl y => Sum.inr (eC (Sum.inl y))
              | Sum.inr (Sum.inl y) => Sum.inl y
              | Sum.inr (Sum.inr y) => Sum.inr (eC (Sum.inr y))
            invFun := fun x ↦ match x with
              | Sum.inl y => Sum.inr (Sum.inl y)
              | Sum.inr z => match eC.symm z with
                | Sum.inl y => Sum.inl y
                | Sum.inr y => Sum.inr (Sum.inr y)
            left_inv := fun x ↦ by rcases x with y | (y | y) <;> simp
            right_inv := fun x ↦ by
              rcases x with y | z
              · rfl
              cases h : eC.symm z with
              | inl v => simp [h, show eC (Sum.inl v) = z by rw [← h, eC.apply_symm_apply]]
              | inr v => simp [h, show eC (Sum.inr v) = z by rw [← h, eC.apply_symm_apply]] }
        let equivProd := Submodule.prodEquivOfIsCompl U W hcompl
        let basis := ((bU.prod bW_basis).map equivProd).reindex eTot
        have hbInl : ∀ (i : Fin rW) (j : Fin (rSizesW i)),
            basis (Sum.inl ⟨i, j⟩) = (bW_basis (Sum.inl ⟨i, j⟩) : V) := fun i j ↦ by
          simp [basis, eTot, equivProd, Submodule.coe_prodEquivOfIsCompl']
        have hbL : ∀ (j : Fin sU) (m : Fin (2 * cSizes (Fin.castAdd sW j))),
            basis (Sum.inr ⟨Fin.castAdd sW j, m⟩) =
              (bU ⟨j, Fin.cast (by simp [cSizes]) m⟩ : V) := fun j m ↦ by
          have he : eTot.symm (Sum.inr ⟨Fin.castAdd sW j, m⟩) =
              Sum.inl ⟨j, Fin.cast (by simp [cSizes]) m⟩ := eTot.symm_apply_eq.mpr rfl
          simp [basis, he, equivProd, Submodule.coe_prodEquivOfIsCompl']
        have hbR : ∀ (j : Fin sW) (m : Fin (2 * cSizes (Fin.natAdd sU j))),
            basis (Sum.inr ⟨Fin.natAdd sU j, m⟩) =
              (bW_basis (Sum.inr ⟨j, Fin.cast (by simp [cSizes]) m⟩) : V) := fun j m ↦ by
          have he : eTot.symm (Sum.inr ⟨Fin.natAdd sU j, m⟩) =
              Sum.inr (Sum.inr ⟨j, Fin.cast (by simp [cSizes]) m⟩) := eTot.symm_apply_eq.mpr rfl
          simp [basis, he, equivProd, Submodule.coe_prodEquivOfIsCompl']
        have hsum_tot : (∑ i, rSizesW i) + (∑ j, 2 * cSizes j) = Module.finrank ℝ V := by
          simp only [s, cSizes, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
          rw [← add_assoc, add_comm (∑ i, rSizesW i), add_assoc, hsumW, hsumU]; exact hfin_add
        refine ⟨rW, s, rSizesW, cSizes, hrW,
          Fin.addCases (motive := fun x ↦ 0 < cSizes x)
            (fun j ↦ by simpa [cSizes] using hcU j) (fun j ↦ by simpa [cSizes] using hcW j),
          hsum_tot, lamW, epsW, hepsW, a, b,
          Fin.addCases (motive := fun x ↦ 0 < b x)
            (fun j ↦ by simpa [b] using hb0) (fun j ↦ by simpa [b] using hbW j),
          basis, ?_, ?_, ?_, ?_, ?_⟩
        · intro i₁ j₁ i₂ j₂; rw [hbInl, hbInl]; exact hW_BR i₁ j₁ i₂ j₂
        · intro j₁ m₁ j₂ m₂
          induction j₁ using Fin.addCases with
          | left j₁ =>
            induction j₂ using Fin.addCases with
            | left j₂ =>
              rw [hbL, hbL]; change BU _ _ = _; rw [hU_B]
              by_cases hj : j₁ = j₂
              · subst hj; simp [cSizes]
              · simp [hj, castAdd_ne hj]
            | right j₂ =>
              rw [hbL, hbR, ite_eq_right (castAdd_ne_natAdd j₁ j₂)]
              exact (bW_basis _).2 _ (bU _).2
          | right j₁ =>
            induction j₂ using Fin.addCases with
            | left j₂ =>
              rw [hbR, hbL, hB.eq]; simp only [(castAdd_ne_natAdd _ _).symm, ↓reduceIte]
              exact (bW_basis _).2 _ (bU _).2
            | right j₂ =>
              rw [hbR, hbR]; change BW _ _ = _; rw [hW_BC]
              by_cases hj : j₁ = j₂
              · subst hj; simp [cSizes]
              · simp [hj, natAdd_ne hj]
        · rintro ⟨i, j⟩ ⟨j', m'⟩; rw [hbInl]
          induction j' using Fin.addCases with
          | left j' => rw [hbL, hB.eq]; exact (bW_basis _).2 _ (bU _).2
          | right j' => rw [hbR]; exact hW_BRC _ _
        · intro i j; rw [hbInl]; change (TW (bW_basis (Sum.inl ⟨i, j⟩)) : V) = _
          rw [hW_TR, Submodule.coe_add, Submodule.coe_smul]
          split_ifs with hj
          · congr 1; exact (hbInl i ⟨(j : ℕ) - 1, by omega⟩).symm
          · rfl
        · intro j m
          induction j using Fin.addCases with
          | left j =>
            rw [hbL]; change (TU (bU ⟨j, Fin.cast (by simp [cSizes]) m⟩) : V) = _
            rw [hU_T]; simp only [Submodule.coe_sum, Submodule.coe_smul]
            refine Fintype.sum_equiv (finCongr (by simp [cSizes])) _ _ fun l ↦ ?_
            simp only [finCongr_apply, a, b, Fin.addCases_left, hbL, Fin.cast_cast,
              Fin.cast_eq_self]; congr 1
          | right j =>
            rw [hbR]; change (TW (bW_basis (Sum.inr ⟨j, Fin.cast (by simp [cSizes]) m⟩)) : V) = _
            rw [hW_TC]; simp only [Submodule.coe_sum, Submodule.coe_smul]
            refine Fintype.sum_equiv (finCongr (by simp [cSizes])) _ _ fun l ↦ ?_
            simp only [finCongr_apply, a, b, Fin.addCases_right, hbR, Fin.cast_cast,
              Fin.cast_eq_self]; congr 1

end PrimaryBasis

end Matrix

namespace LinearMap.BilinForm.IsSymm

/-- **Quadratic primary factor canonical basis theorem**: for a finite-dimensional real space `U`,
symmetric nondegenerate bilinear form `B`, and `B`-self-adjoint `T` satisfying
`((T - a • 1) ^ 2 + b ^ 2 • 1) ^ N = 0` with `0 < b`, there exists a basis partitioned into
`2 * cSizes j`-dimensional blocks on which `B` restricts to `reversal (2 * cSizes j) ℝ` and
`T` acts by `PaperLib.Matrix.realJordanBlock (cSizes j) a b`. -/
theorem exists_real_selfAdjoint_complex_canonical_basis {U : Type*} [AddCommGroup U] [Module ℝ U]
    [FiniteDimensional ℝ U] {B : BilinForm ℝ U} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    {T : Module.End ℝ U} (hT : B.IsSelfAdjoint T) {a b : ℝ} (hb : 0 < b) {N : ℕ}
    (hN : ((T - a • (1 : Module.End ℝ U)) ^ 2 + (b ^ 2) • (1 : Module.End ℝ U)) ^ N = 0) :
    ∃ (s : ℕ) (cSizes : Fin s → ℕ) (_ : ∀ j, 0 < cSizes j)
      (_ : ∑ j, 2 * cSizes j = Module.finrank ℝ U)
      (bU : Module.Basis (Σ j : Fin s, Fin (2 * cSizes j)) ℝ U),
      (∀ j₁ m₁ j₂ m₂, B (bU ⟨j₁, m₁⟩) (bU ⟨j₂, m₂⟩) =
        if j₁ = j₂ then (if (m₁ : ℕ) + (m₂ : ℕ) + 1 = 2 * cSizes j₁ then 1 else 0) else 0) ∧
      (∀ j m, T (bU ⟨j, m⟩) =
        ∑ l : Fin (2 * cSizes j),
          Matrix.realJordanBlock (cSizes j) a b l m • bU ⟨j, l⟩) :=
  Matrix.complex_quadratic_canonical_basis hB hnd hT hb hN

/-- **Real self-adjoint canonical basis theorem**: for any finite-dimensional real space `V`,
symmetric nondegenerate bilinear form `B`, and `B`-self-adjoint endomorphism `T`, there exists a
basis partitioned into real Jordan chains of sizes `rSizes i > 0` (with signs `eps i ∈ {1, -1}`
and real eigenvalues `lam i`) and paired real chains of sizes `2 * cSizes j > 0` (with complex
eigenvalue pairs `a j ± b j * I`, `b j > 0`) on which `B` is blockwise anti-diagonal and `T` acts
by `upperJordanBlock` and `PaperLib.Matrix.realJordanBlock`. -/
theorem exists_real_selfAdjoint_canonical_basis {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {B : BilinForm ℝ V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    {T : Module.End ℝ V} (hT : B.IsSelfAdjoint T) :
    ∃ (r s : ℕ) (rSizes : Fin r → ℕ) (cSizes : Fin s → ℕ)
      (_ : ∀ i, 0 < rSizes i) (_ : ∀ j, 0 < cSizes j)
      (_ : (∑ i, rSizes i) + (∑ j, 2 * cSizes j) = Module.finrank ℝ V)
      (lam eps : Fin r → ℝ) (_ : ∀ i, eps i = 1 ∨ eps i = -1)
      (a b : Fin s → ℝ) (_ : ∀ j, 0 < b j)
      (basis : Module.Basis ((Σ i : Fin r, Fin (rSizes i)) ⊕
        (Σ j : Fin s, Fin (2 * cSizes j))) ℝ V),
      (∀ i₁ j₁ i₂ j₂, B (basis (Sum.inl ⟨i₁, j₁⟩)) (basis (Sum.inl ⟨i₂, j₂⟩)) =
        if i₁ = i₂ then
          (if (j₁ : ℕ) + (j₂ : ℕ) + 1 = rSizes i₁ then eps i₁ else 0)
        else 0) ∧
      (∀ i₁ j₁ i₂ j₂, B (basis (Sum.inr ⟨i₁, j₁⟩)) (basis (Sum.inr ⟨i₂, j₂⟩)) =
        if i₁ = i₂ then
          (if (j₁ : ℕ) + (j₂ : ℕ) + 1 = 2 * cSizes i₁ then 1 else 0)
        else 0) ∧
      (∀ x y, B (basis (Sum.inl x)) (basis (Sum.inr y)) = 0) ∧
      (∀ x y, B (basis (Sum.inr y)) (basis (Sum.inl x)) = 0) ∧
      (∀ i j, T (basis (Sum.inl ⟨i, j⟩)) =
        lam i • basis (Sum.inl ⟨i, j⟩) +
          if hj : 0 < (j : ℕ) then basis (Sum.inl ⟨i, ⟨(j : ℕ) - 1, by omega⟩⟩) else 0) ∧
      (∀ j m, T (basis (Sum.inr ⟨j, m⟩)) =
        ∑ l : Fin (2 * cSizes j),
          Matrix.realJordanBlock (cSizes j) (a j) (b j) l m • basis (Sum.inr ⟨j, l⟩)) := by
  obtain ⟨r, s, rSizes, cSizes, hr, hc, hsum, lam, eps, heps, a, b, hb, basis,
      hBR, hBC, hBRC, hTR, hTC⟩ :=
    Matrix.exists_real_selfAdjoint_canonical_basis_aux (Module.finrank ℝ V) rfl hB hnd hT
  exact ⟨r, s, rSizes, cSizes, hr, hc, hsum, lam, eps, heps, a, b, hb, basis,
    hBR, hBC, hBRC, fun x y ↦ by rw [hB.eq]; exact hBRC x y, hTR, hTC⟩

end LinearMap.BilinForm.IsSymm

namespace Matrix

open _root_.Matrix

/-! ### 4. Uhlig canonical theorem for real symmetric matrix pencils -/

section CanonicalForm

private theorem sigmaBlockDiag_apply_same' {p : ℕ} {R : Type*} [Zero R] (r : Fin p → ℕ)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) (k : Fin p) (i j : Fin (r k)) :
    sigmaBlockDiag r rfl B (finSigmaFinEquiv ⟨k, i⟩) (finSigmaFinEquiv ⟨k, j⟩) = B k i j :=
  sigmaBlockDiag_apply_same r rfl B k i j

private theorem sigmaBlockDiag_apply_ne' {p : ℕ} {R : Type*} [Zero R] (r : Fin p → ℕ)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) {k₁ k₂ : Fin p} (hk : k₁ ≠ k₂)
    (i : Fin (r k₁)) (j : Fin (r k₂)) :
    sigmaBlockDiag r rfl B (finSigmaFinEquiv ⟨k₁, i⟩) (finSigmaFinEquiv ⟨k₂, j⟩) = 0 :=
  sigmaBlockDiag_apply_ne r rfl B hk i j

private theorem toBilin'_selfAdjoint {n : ℕ} {B A : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm)
    (hA : A.IsSymm) (hBu : IsUnit B) :
    B.toBilin'.IsSymm ∧ B.toBilin'.Nondegenerate ∧
      B.toBilin'.IsSelfAdjoint (B⁻¹ * A).toLin' := by
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hBu
  have hadj : B.toBilin'.IsSelfAdjoint (B⁻¹ * A).toLin' := by
    change LinearMap.IsAdjointPair (Matrix.toLinearMap₂' ℝ B) (Matrix.toLinearMap₂' ℝ B)
      (Matrix.toLin' (B⁻¹ * A)) (Matrix.toLin' (B⁻¹ * A))
    rw [_root_.isAdjointPair_toLinearMap₂']
    change (B⁻¹ * A)ᵀ * B = B * (B⁻¹ * A)
    rw [Matrix.transpose_mul, hA.eq, Matrix.transpose_nonsing_inv, hB.eq,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul B hBdet, Matrix.mul_one,
      Matrix.mul_nonsing_inv_cancel_left B A hBdet]
  exact ⟨Matrix.isSymm_toBilin'_iff_isSymm.mpr hB,
    LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr hBdet.ne_zero, hadj⟩

/-- **Uhlig canonical form for finite-dimensional real symmetric matrix pencils on `Fin n`**:
for symmetric `B, A : Matrix (Fin n) (Fin n) ℝ` with `B` invertible, there exists an invertible
matrix `U` simultaneously reducing `B`, `A`, and `B⁻¹ * A` to block-diagonal canonical form
consisting of real Jordan-reversal blocks of sizes `rSizes i > 0` with signs `eps i ∈ {1, -1}`
and complex-conjugate `2 * cSizes j`-dimensional real Jordan blocks with `0 < b j`. -/
theorem exists_symmetric_pencil_canonical_fin {n : ℕ} {B A : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsSymm) (hA : A.IsSymm) (hBu : IsUnit B) :
    ∃ (r s : ℕ) (rSizes : Fin r → ℕ) (cSizes : Fin s → ℕ)
      (_ : ∀ i, 0 < rSizes i) (_ : ∀ j, 0 < cSizes j)
      (hsum : (∑ i, rSizes i) + (∑ j, 2 * cSizes j) = n)
      (lam eps : Fin r → ℝ) (_ : ∀ i, eps i = 1 ∨ eps i = -1)
      (a b : Fin s → ℝ) (_ : ∀ j, 0 < b j)
      (U : Matrix (Fin n) (Fin n) ℝ),
      IsUnit U ∧
      let e := finSumFinEquiv.trans (finCongr hsum)
      Uᵀ * B * U = Matrix.reindex e e
        (fromBlocks
          (sigmaBlockDiag rSizes rfl (fun i ↦ eps i • reversal (rSizes i) ℝ)) 0 0
          (sigmaBlockDiag (fun j ↦ 2 * cSizes j) rfl (fun j ↦ reversal (2 * cSizes j) ℝ))) ∧
      Uᵀ * A * U = Matrix.reindex e e
        (fromBlocks
          (sigmaBlockDiag rSizes rfl
            (fun i ↦ eps i • (reversal (rSizes i) ℝ * upperJordanBlock (rSizes i) (lam i))))
          0 0
          (sigmaBlockDiag (fun j ↦ 2 * cSizes j) rfl
            (fun j ↦ reversal (2 * cSizes j) ℝ * realJordanBlock (cSizes j) (a j) (b j)))) ∧
      U⁻¹ * (B⁻¹ * A) * U = Matrix.reindex e e
        (fromBlocks
          (sigmaBlockDiag rSizes rfl (fun i ↦ upperJordanBlock (rSizes i) (lam i)))
          0 0
          (sigmaBlockDiag (fun j ↦ 2 * cSizes j) rfl
            (fun j ↦ realJordanBlock (cSizes j) (a j) (b j)))) := by
  classical
  obtain ⟨hsymm, hnd, hadj⟩ := toBilin'_selfAdjoint hB hA hBu
  obtain ⟨r, s, rSizes, cSizes, hr, hc, hsum', lam, eps, heps, a, b, hb, basis,
      hBR, hBC, hBRC, hBCR, hTR, hTC⟩ :=
    LinearMap.BilinForm.IsSymm.exists_real_selfAdjoint_canonical_basis hsymm hnd hadj
  have hsum : (∑ i, rSizes i) + (∑ j, 2 * cSizes j) = n :=
    hsum'.trans (Module.finrank_fin_fun ℝ (n := n))
  let σ : (Σ i : Fin r, Fin (rSizes i)) ⊕ (Σ j : Fin s, Fin (2 * cSizes j)) ≃
      Fin (∑ i, rSizes i) ⊕ Fin (∑ j, 2 * cSizes j) :=
    Equiv.sumCongr finSigmaFinEquiv finSigmaFinEquiv
  let e : Fin (∑ i, rSizes i) ⊕ Fin (∑ j, 2 * cSizes j) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr hsum)
  let bSum : Module.Basis (Fin (∑ i, rSizes i) ⊕ Fin (∑ j, 2 * cSizes j)) ℝ (Fin n → ℝ) :=
    basis.reindex σ
  let b₀ : Module.Basis (Fin n) ℝ (Fin n → ℝ) := Pi.basisFun ℝ (Fin n)
  let b' : Module.Basis (Fin n) ℝ (Fin n → ℝ) := bSum.reindex e
  let U : Matrix (Fin n) (Fin n) ℝ := b₀.toMatrix b'
  have hU : IsUnit U := ⟨⟨U, b'.toMatrix b₀, Module.Basis.toMatrix_mul_toMatrix_flip b₀ b',
    Module.Basis.toMatrix_mul_toMatrix_flip b' b₀⟩, rfl⟩
  have hUinv : U⁻¹ = b'.toMatrix b₀ :=
    Matrix.inv_eq_right_inv (Module.Basis.toMatrix_mul_toMatrix_flip b₀ b')
  have hbSum_inl : ∀ i j, bSum (Sum.inl (finSigmaFinEquiv ⟨i, j⟩)) = basis (Sum.inl ⟨i, j⟩) :=
    fun i j ↦ by simp [bSum, σ]
  have hbSum_inr : ∀ i j, bSum (Sum.inr (finSigmaFinEquiv ⟨i, j⟩)) = basis (Sum.inr ⟨i, j⟩) :=
    fun i j ↦ by simp [bSum, σ]
  have hrev_iff : ∀ {m : ℕ} (j₁ j₂ : Fin m),
      Fin.rev j₁ = j₂ ↔ (j₁ : ℕ) + (j₂ : ℕ) + 1 = m := fun j₁ j₂ ↦ by
    rw [Fin.ext_iff, Fin.val_rev]; have := j₁.isLt; have := j₂.isLt; omega
  have hB_eq : Uᵀ * B * U = Matrix.reindex e e
      (fromBlocks
        (sigmaBlockDiag rSizes rfl (fun i ↦ eps i • reversal (rSizes i) ℝ)) 0 0
        (sigmaBlockDiag (fun j ↦ 2 * cSizes j) rfl (fun j ↦ reversal (2 * cSizes j) ℝ))) := by
    have hmul := BilinForm.toMatrix_mul_basis_toMatrix b₀ b' B.toBilin'
    rw [BilinForm.toMatrix_basisFun, BilinForm.toMatrix'_toBilin'] at hmul; rw [hmul]
    ext x y; obtain ⟨x₀, rfl⟩ := e.surjective x; obtain ⟨y₀, rfl⟩ := e.surjective y
    simp only [BilinForm.toMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, b', Module.Basis.reindex_apply]
    rcases x₀ with x₁ | x₂ <;> rcases y₀ with y₁ | y₂
    · obtain ⟨⟨i₁, j₁⟩, rfl⟩ := finSigmaFinEquiv.surjective x₁
      obtain ⟨⟨i₂, j₂⟩, rfl⟩ := finSigmaFinEquiv.surjective y₁
      rw [hbSum_inl, hbSum_inl, hBR, fromBlocks_apply₁₁]
      by_cases hi : i₁ = i₂
      · subst hi; rw [sigmaBlockDiag_apply_same', Matrix.smul_apply, smul_eq_mul, reversal_apply]
        simp [hrev_iff]
      · rw [sigmaBlockDiag_apply_ne' _ _ hi]; simp [hi]
    · obtain ⟨⟨i₁, j₁⟩, rfl⟩ := finSigmaFinEquiv.surjective x₁
      obtain ⟨⟨i₂, j₂⟩, rfl⟩ := finSigmaFinEquiv.surjective y₂
      rw [hbSum_inl, hbSum_inr, hBRC, fromBlocks_apply₁₂]; rfl
    · obtain ⟨⟨i₁, j₁⟩, rfl⟩ := finSigmaFinEquiv.surjective x₂
      obtain ⟨⟨i₂, j₂⟩, rfl⟩ := finSigmaFinEquiv.surjective y₁
      rw [hbSum_inr, hbSum_inl, hBCR, fromBlocks_apply₂₁]; rfl
    · obtain ⟨⟨i₁, j₁⟩, rfl⟩ := finSigmaFinEquiv.surjective x₂
      obtain ⟨⟨i₂, j₂⟩, rfl⟩ := finSigmaFinEquiv.surjective y₂
      rw [hbSum_inr, hbSum_inr, hBC, fromBlocks_apply₂₂]
      by_cases hi : i₁ = i₂
      · subst hi; rw [sigmaBlockDiag_apply_same', reversal_apply]; simp [hrev_iff]
      · rw [sigmaBlockDiag_apply_ne' _ _ hi]; simp [hi]
  have hT_conj : U⁻¹ * (B⁻¹ * A) * U = LinearMap.toMatrix b' b' (B⁻¹ * A).toLin' := by
    have hM : B⁻¹ * A = LinearMap.toMatrix b₀ b₀ (B⁻¹ * A).toLin' := by
      rw [← Matrix.toLin_eq_toLin', LinearMap.toMatrix_toLin]
    rw [hUinv]; conv_lhs => rw [hM]
    exact basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b' b₀ b' b₀ (B⁻¹ * A).toLin'
  have hrl : ∀ p q, bSum.repr (basis (Sum.inl p)) (Sum.inl (finSigmaFinEquiv q)) =
      if p = q then 1 else 0 := fun p q ↦ by
    rw [← hbSum_inl p.1 p.2, Module.Basis.repr_self, Finsupp.single_apply]
    simp only [Sum.inl.injEq, finSigmaFinEquiv.injective.eq_iff]
  have hrr : ∀ p q, bSum.repr (basis (Sum.inr p)) (Sum.inr (finSigmaFinEquiv q)) =
      if p = q then 1 else 0 := fun p q ↦ by
    rw [← hbSum_inr p.1 p.2, Module.Basis.repr_self, Finsupp.single_apply]
    simp only [Sum.inr.injEq, finSigmaFinEquiv.injective.eq_iff]
  have hrlr : ∀ p q, bSum.repr (basis (Sum.inl p)) (Sum.inr q) = 0 := fun p q ↦ by
    rw [← hbSum_inl p.1 p.2, Module.Basis.repr_self, Finsupp.single_apply]; simp
  have hrrl : ∀ p q, bSum.repr (basis (Sum.inr p)) (Sum.inl q) = 0 := fun p q ↦ by
    rw [← hbSum_inr p.1 p.2, Module.Basis.repr_self, Finsupp.single_apply]; simp
  have hJ_eq : U⁻¹ * (B⁻¹ * A) * U = Matrix.reindex e e
      (fromBlocks
        (sigmaBlockDiag rSizes rfl (fun i ↦ upperJordanBlock (rSizes i) (lam i))) 0 0
        (sigmaBlockDiag (fun j ↦ 2 * cSizes j) rfl
          (fun j ↦ realJordanBlock (cSizes j) (a j) (b j)))) := by
    rw [hT_conj]
    ext x y; obtain ⟨x₀, rfl⟩ := e.surjective x; obtain ⟨y₀, rfl⟩ := e.surjective y
    simp only [LinearMap.toMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, b', Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply]
    rcases x₀ with x₁ | x₂ <;> rcases y₀ with y₁ | y₂
    · obtain ⟨⟨i₁, j₁⟩, rfl⟩ := finSigmaFinEquiv.surjective x₁
      obtain ⟨⟨i₂, j₂⟩, rfl⟩ := finSigmaFinEquiv.surjective y₁
      rw [hbSum_inl, hTR, map_add, map_smul, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul, fromBlocks_apply₁₁, hrl]
      by_cases hi : i₁ = i₂
      · subst hi; rw [sigmaBlockDiag_apply_same', upperJordanBlock_apply]
        by_cases hj : j₁ = j₂
        · subst hj; by_cases h0 : 0 < (j₁ : ℕ)
          · simp only [↓reduceIte, mul_one, h0, ↓reduceDIte, hrl]
            rw [ite_eq_right fun heq ↦ by
              have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
              dsimp at this; omega, add_zero]
          · simp [h0]
        · have hne : (⟨i₁, j₂⟩ : Σ i, Fin (rSizes i)) ≠ ⟨i₁, j₁⟩ :=
            fun h ↦ hj (eq_of_heq (Sigma.mk.inj_iff.mp h).2).symm
          simp only [hne, ↓reduceIte, mul_zero, zero_add, hj]
          by_cases hsup : (j₂ : ℕ) = (j₁ : ℕ) + 1
          · simp [hsup, hrl]
          · simp only [hsup, ↓reduceIte]
            by_cases h0 : 0 < (j₂ : ℕ)
            · simp only [h0, ↓reduceDIte, hrl, ite_eq_right_iff]; intro heq
              have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
              dsimp at this; omega
            · simp [h0]
      · rw [sigmaBlockDiag_apply_ne' _ _ hi]
        simp only [show (⟨i₂, j₂⟩ : Σ i, Fin (rSizes i)) ≠ ⟨i₁, j₁⟩ from
          fun h ↦ hi (congrArg Sigma.fst h).symm, ↓reduceIte, mul_zero, zero_add]
        by_cases h0 : 0 < (j₂ : ℕ)
        · simp only [h0, ↓reduceDIte, hrl, ite_eq_right_iff]
          intro heq; exact absurd (congrArg Sigma.fst heq).symm hi
        · simp [h0]
    · obtain ⟨⟨i₂, j₂⟩, rfl⟩ := finSigmaFinEquiv.surjective y₂
      rw [hbSum_inr, hTC, map_sum, Finset.sum_apply', fromBlocks_apply₁₂]
      exact Finset.sum_eq_zero fun l _ ↦ by
        rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hrrl, mul_zero]
    · obtain ⟨⟨i₂, j₂⟩, rfl⟩ := finSigmaFinEquiv.surjective y₁
      rw [hbSum_inl, hTR, map_add, map_smul, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul, fromBlocks_apply₂₁, hrlr, mul_zero, zero_add]
      by_cases hj : 0 < (j₂ : ℕ) <;> simp [hj, hrlr]
    · obtain ⟨⟨i₁, j₁⟩, rfl⟩ := finSigmaFinEquiv.surjective x₂
      obtain ⟨⟨i₂, j₂⟩, rfl⟩ := finSigmaFinEquiv.surjective y₂
      rw [hbSum_inr, hTC, map_sum, Finset.sum_apply', fromBlocks_apply₂₂]
      simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hrr]
      by_cases hi : i₁ = i₂
      · subst hi; rw [sigmaBlockDiag_apply_same', Finset.sum_eq_single j₁]
        · simp
        · intro l _ hl
          simp [show (⟨i₁, l⟩ : Σ j, Fin (2 * cSizes j)) ≠ ⟨i₁, j₁⟩ from
            fun h ↦ hl (eq_of_heq (Sigma.mk.inj_iff.mp h).2)]
        · intro hmem; exact absurd (Finset.mem_univ j₁) hmem
      · rw [sigmaBlockDiag_apply_ne' _ _ hi]
        exact Finset.sum_eq_zero fun l _ ↦ by
          simp [show (⟨i₂, l⟩ : Σ j, Fin (2 * cSizes j)) ≠ ⟨i₁, j₁⟩ from
            fun h ↦ hi (congrArg Sigma.fst h).symm]
  have hA_eq : Uᵀ * A * U = Matrix.reindex e e
      (fromBlocks
        (sigmaBlockDiag rSizes rfl
          (fun i ↦ eps i • (reversal (rSizes i) ℝ * upperJordanBlock (rSizes i) (lam i))))
        0 0
        (sigmaBlockDiag (fun j ↦ 2 * cSizes j) rfl
          (fun j ↦ reversal (2 * cSizes j) ℝ * realJordanBlock (cSizes j) (a j) (b j)))) := by
    have hUdet : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
    have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hBu
    have hUAU : Uᵀ * A * U = (Uᵀ * B * U) * (U⁻¹ * (B⁻¹ * A) * U) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U U⁻¹, Matrix.mul_nonsing_inv U hUdet, Matrix.one_mul,
        ← Matrix.mul_assoc B B⁻¹, Matrix.mul_nonsing_inv B hBdet, Matrix.one_mul]
    rw [hUAU, hB_eq, hJ_eq]
    have hre : ∀ X Y : Matrix _ _ ℝ,
        Matrix.reindex e e X * Matrix.reindex e e Y = Matrix.reindex e e (X * Y) :=
      fun X Y ↦ (Matrix.reindexRingEquiv ℝ e).map_mul X Y |>.symm
    rw [hre, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [← sigmaBlockDiag_mul, ← sigmaBlockDiag_mul]
    congr 2; exact congrArg (sigmaBlockDiag rSizes rfl) (funext fun i ↦ smul_mul_assoc _ _ _)
  exact ⟨r, s, rSizes, cSizes, hr, hc, hsum, lam, eps, heps, a, b, hb, U, hU, hB_eq, hA_eq, hJ_eq⟩

/-- **Uhlig canonical form for real symmetric matrix pencils on arbitrary finite index types**:
for `[Fintype ι] [DecidableEq ι]` and symmetric `B, A : Matrix ι ι ℝ` with `B` invertible, there
exist real and complex-conjugate block sizes, parameters, an index equivalence
`e : Fin (∑ i, rSizes i) ⊕ Fin (∑ j, 2 * cSizes j) ≃ ι`, and an invertible `U : Matrix ι ι ℝ`
simultaneously reducing `B`, `A`, and `B⁻¹ * A` to canonical block form. -/
theorem exists_symmetric_pencil_canonical {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B A : Matrix ι ι ℝ} (hB : B.IsSymm) (hA : A.IsSymm) (hBu : IsUnit B) :
    ∃ (r s : ℕ) (rSizes : Fin r → ℕ) (cSizes : Fin s → ℕ)
      (_ : ∀ i, 0 < rSizes i) (_ : ∀ j, 0 < cSizes j)
      (e : Fin (∑ i, rSizes i) ⊕ Fin (∑ j, 2 * cSizes j) ≃ ι)
      (lam eps : Fin r → ℝ) (_ : ∀ i, eps i = 1 ∨ eps i = -1)
      (a b : Fin s → ℝ) (_ : ∀ j, 0 < b j)
      (U : Matrix ι ι ℝ),
      IsUnit U ∧
      Uᵀ * B * U = Matrix.reindex e e
        (fromBlocks
          (sigmaBlockDiag rSizes rfl (fun i ↦ eps i • reversal (rSizes i) ℝ)) 0 0
          (sigmaBlockDiag (fun j ↦ 2 * cSizes j) rfl (fun j ↦ reversal (2 * cSizes j) ℝ))) ∧
      Uᵀ * A * U = Matrix.reindex e e
        (fromBlocks
          (sigmaBlockDiag rSizes rfl
            (fun i ↦ eps i • (reversal (rSizes i) ℝ * upperJordanBlock (rSizes i) (lam i))))
          0 0
          (sigmaBlockDiag (fun j ↦ 2 * cSizes j) rfl
            (fun j ↦ reversal (2 * cSizes j) ℝ * realJordanBlock (cSizes j) (a j) (b j)))) ∧
      U⁻¹ * (B⁻¹ * A) * U = Matrix.reindex e e
        (fromBlocks
          (sigmaBlockDiag rSizes rfl (fun i ↦ upperJordanBlock (rSizes i) (lam i)))
          0 0
          (sigmaBlockDiag (fun j ↦ 2 * cSizes j) rfl
            (fun j ↦ realJordanBlock (cSizes j) (a j) (b j)))) := by
  let σ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let B₀ : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ := B.reindex σ σ
  let A₀ : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ := A.reindex σ σ
  have hB₀ : B₀.IsSymm := by ext i j; exact hB.apply (σ.symm i) (σ.symm j)
  have hA₀ : A₀.IsSymm := by ext i j; exact hA.apply (σ.symm i) (σ.symm j)
  have hB₀u : IsUnit B₀ := hBu.map (Matrix.reindexRingEquiv ℝ σ).toMonoidHom
  obtain ⟨r, s, rSizes, cSizes, hr, hc, hsum, lam, eps, heps, a, b, hb, U₀, hU₀,
      hBU₀, hAU₀, hJU₀⟩ := exists_symmetric_pencil_canonical_fin hB₀ hA₀ hB₀u
  let U : Matrix ι ι ℝ := U₀.reindex σ.symm σ.symm
  let e : Fin (∑ i, rSizes i) ⊕ Fin (∑ j, 2 * cSizes j) ≃ ι :=
    (finSumFinEquiv.trans (finCongr hsum)).trans σ.symm
  have hre_symm : Matrix.reindex σ.symm σ.symm B₀ = B := by ext i j; simp [B₀]
  have hre_symm_A : Matrix.reindex σ.symm σ.symm A₀ = A := by ext i j; simp [A₀]
  have hU : IsUnit U := hU₀.map (Matrix.reindexRingEquiv ℝ σ.symm).toMonoidHom
  have hre_T : ∀ M : Matrix _ _ ℝ,
      (M.reindex σ.symm σ.symm)ᵀ = Mᵀ.reindex σ.symm σ.symm := fun _ ↦ by ext i j; rfl
  have hre_mul : ∀ M N : Matrix _ _ ℝ,
      M.reindex σ.symm σ.symm * N.reindex σ.symm σ.symm = (M * N).reindex σ.symm σ.symm :=
    fun M N ↦ (Matrix.reindexRingEquiv ℝ σ.symm).map_mul M N |>.symm
  have hre_inv : ∀ M : Matrix _ _ ℝ,
      IsUnit M → (M.reindex σ.symm σ.symm)⁻¹ = M⁻¹.reindex σ.symm σ.symm := fun M hM ↦ by
    apply Matrix.inv_eq_right_inv
    rw [hre_mul, Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)]
    exact (Matrix.reindexRingEquiv ℝ σ.symm).map_one
  have hre_trans : ∀ M : Matrix _ _ ℝ,
      (M.reindex (finSumFinEquiv.trans (finCongr hsum))
        (finSumFinEquiv.trans (finCongr hsum))).reindex σ.symm σ.symm = M.reindex e e :=
    fun M ↦ by ext i j; simp [e]
  refine ⟨r, s, rSizes, cSizes, hr, hc, e, lam, eps, heps, a, b, hb, U, hU, ?_, ?_, ?_⟩
  · rw [← hre_symm, hre_T, hre_mul, hre_mul, hBU₀, hre_trans]
  · rw [← hre_symm_A, hre_T, hre_mul, hre_mul, hAU₀, hre_trans]
  · rw [← hre_symm, ← hre_symm_A, hre_inv U₀ hU₀, hre_inv B₀ hB₀u, hre_mul, hre_mul, hre_mul,
      hJU₀, hre_trans]

end CanonicalForm

end Matrix

end PaperLib
