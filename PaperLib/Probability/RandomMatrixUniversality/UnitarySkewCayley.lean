module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Topology.Instances.Matrix

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Complex
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Skew-Hermitian Coordinates and Complex Unitary Cayley Transform

Defines the real skew-Hermitian coordinate space `SkewHermCoord d`, the matrix reconstruction
`skewHermOfCoord` and coordinate projection `coordOfSkewHerm`, the unitary adjoint action
`adSkewCLM U` with `|(adSkewCLM U).det| = 1`, the complex Cayley transform `cayleyComplex` and
`cayleyUnitaryComplex` on zero-diagonal skew-Hermitian matrices together with its inverse
`invCayleyComplex`, the open Weyl chamber `unitaryWeylChamber d`, and the Cayley ball
`complexCayleyBall d`.
-/

public section
noncomputable section

open Filter Function Set Topology
open scoped Matrix

namespace ProbabilityTheory

/-! ### Skew-Hermitian coordinates and adjoint unitary action -/

/-- Real coordinate representation `(diagIm, strictUpper)` of a `d × d` skew-Hermitian matrix. -/
abbrev SkewHermCoord (d : ℕ) : Type :=
  (Fin d → ℝ) × ({ij : Fin d × Fin d // ij.1 < ij.2} → ℂ)

/-- Reconstruct a `d × d` complex skew-Hermitian matrix from `SkewHermCoord d`. -/
def skewHermOfCoord {d : ℕ} (c : SkewHermCoord d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j ↦
    if h : i = j then (c.1 i : ℂ) * Complex.I
    else if hlt : i < j then c.2 ⟨(i, j), hlt⟩
    else -star (c.2 ⟨(j, i), lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm h)⟩)

/-- Definitional expansion of `ProbabilityTheory.skewHermOfCoord`. -/
theorem skewHermOfCoord_def {d : ℕ} (c : SkewHermCoord d) :
    skewHermOfCoord c = Matrix.of fun i j ↦
      if h : i = j then (c.1 i : ℂ) * Complex.I
      else if hlt : i < j then c.2 ⟨(i, j), hlt⟩
      else -star (c.2 ⟨(j, i), lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm h)⟩) := (rfl)

/-- Extract the imaginary diagonal parts and strict-upper entries of a complex `d × d` matrix. -/
def coordOfSkewHerm {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ) : SkewHermCoord d :=
  (fun i ↦ (B i i).im, fun p ↦ B p.1.1 p.1.2)

/-- Definitional expansion of `ProbabilityTheory.coordOfSkewHerm`. -/
theorem coordOfSkewHerm_def {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ) :
    coordOfSkewHerm B = (fun i ↦ (B i i).im, fun p ↦ B p.1.1 p.1.2) := (rfl)

/-- Every matrix constructed by `skewHermOfCoord` is skew-Hermitian (`Bᴴ = -B`). -/
theorem skewHermOfCoord_conjTranspose {d : ℕ} (c : SkewHermCoord d) :
    (skewHermOfCoord c)ᴴ = -skewHermOfCoord c := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, skewHermOfCoord_def, Matrix.of_apply]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · simp [hlt.ne', hlt.ne, not_lt.mpr hlt.le, hlt]
  · simp [Complex.conj_ofReal, Complex.conj_I, mul_comm]
  · simp [hgt.ne, hgt.ne', hgt, not_lt.mpr hgt.le]

/-- `coordOfSkewHerm` is a left inverse of `skewHermOfCoord`. -/
@[simp, grind =]
theorem coordOfSkewHerm_skewHermOfCoord {d : ℕ} (c : SkewHermCoord d) :
    coordOfSkewHerm (skewHermOfCoord c) = c := by
  ext i
  · simp [coordOfSkewHerm_def, skewHermOfCoord_def]
  · simp [coordOfSkewHerm_def, skewHermOfCoord_def, i.2.ne, i.2]

/-- `skewHermOfCoord` is a left inverse of `coordOfSkewHerm` on skew-Hermitian matrices. -/
theorem skewHermOfCoord_coordOfSkewHerm {d : ℕ} {B : Matrix (Fin d) (Fin d) ℂ}
    (hB : Bᴴ = -B) : skewHermOfCoord (coordOfSkewHerm B) = B := by
  ext i j
  simp only [skewHermOfCoord_def, coordOfSkewHerm_def, Matrix.of_apply]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · simp [hlt.ne, hlt]
  · have hdiag := congr_arg Complex.re (congr_fun (congr_fun hB i) i)
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def, Complex.conj_re,
      Complex.neg_re] at hdiag
    simp only [↓reduceDIte]; apply Complex.ext <;> simp [show (B i i).re = 0 by linarith]
  · have hij := congr_fun (congr_fun hB i) j
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at hij
    simp [hgt.ne', not_lt.mpr hgt.le, hij]

/-- `skewHermOfCoord` is additive. -/
theorem skewHermOfCoord_add {d : ℕ} (a b : SkewHermCoord d) :
    skewHermOfCoord (a + b) = skewHermOfCoord a + skewHermOfCoord b := by
  ext i j
  simp only [skewHermOfCoord_def, Matrix.of_apply, Matrix.add_apply, Prod.fst_add, Prod.snd_add,
    Pi.add_apply, Complex.ofReal_add]
  split_ifs
  · simp [add_mul]
  · simp
  · simp [star_add]; ring

/-- `skewHermOfCoord` commutes with real scalar multiplication. -/
theorem skewHermOfCoord_smul {d : ℕ} (r : ℝ) (a : SkewHermCoord d) :
    skewHermOfCoord (r • a) = r • skewHermOfCoord a := by
  ext i j
  simp only [skewHermOfCoord_def, Matrix.of_apply, Matrix.smul_apply, Prod.smul_fst, Prod.smul_snd,
    Pi.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]
  split_ifs
  · ring
  · rfl
  · simp [Complex.conj_ofReal]

/-- Unitary conjugation preserves skew-Hermiticity. -/
theorem conj_unitary_skewHerm {d : ℕ} {B : Matrix (Fin d) (Fin d) ℂ} (hB : Bᴴ = -B)
    (U : Matrix.unitaryGroup (Fin d) ℂ) : (U.1 * B * U.1ᴴ)ᴴ = -(U.1 * B * U.1ᴴ) := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hB]
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

private def prodFinEquiv (d : ℕ) :
    Fin d × Fin d ≃
      Fin d ⊕ ({ij : Fin d × Fin d // ij.1 < ij.2} ⊕ {ij : Fin d × Fin d // ij.1 < ij.2}) where
  toFun x :=
    if h : x.1 = x.2 then Sum.inl x.1
    else if hlt : x.1 < x.2 then Sum.inr (Sum.inl ⟨x, hlt⟩)
    else Sum.inr (Sum.inr ⟨(x.2, x.1), lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm h)⟩)
  invFun := Sum.elim (fun i ↦ (i, i)) (Sum.elim (fun p ↦ p.1) (fun p ↦ (p.1.2, p.1.1)))
  left_inv x := by dsimp only; split_ifs with h hlt <;> [exact Prod.ext rfl h; rfl; rfl]
  right_inv y := by
    rcases y with i | ⟨p | p⟩ <;> dsimp only
    · simp
    · simp [p.2.ne, p.2]
    · simp [p.2.ne', not_lt.mpr p.2.le]

/-- Twice the number of strict-upper pairs in `Fin d × Fin d` equals `d * (d - 1)`. -/
theorem two_mul_card_strictUpperFin (d : ℕ) :
    2 * Fintype.card {ij : Fin d × Fin d // ij.1 < ij.2} = d * (d - 1) := by
  have hc := Fintype.card_congr (prodFinEquiv d)
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at hc
  cases d with
  | zero => simp at hc ⊢
  | succ n => simp [Nat.mul_succ] at hc ⊢; omega

/-- Real Frobenius inner product `(Aᴴ * B).trace.re` in skew-Hermitian coordinates. -/
theorem trace_conjTranspose_mul_skewHermOfCoord {d : ℕ} (a b : SkewHermCoord d) :
    ((skewHermOfCoord a)ᴴ * skewHermOfCoord b).trace.re =
      (∑ i : Fin d, a.1 i * b.1 i) +
      2 * ∑ p : {ij : Fin d × Fin d // ij.1 < ij.2},
        ((a.2 p).re * (b.2 p).re + (a.2 p).im * (b.2 p).im) := by
  let f (x : Fin d × Fin d) : ℝ :=
    (star (skewHermOfCoord a x.2 x.1) * skewHermOfCoord b x.2 x.1).re
  have h1 (i : Fin d) : f (i, i) = a.1 i * b.1 i := by
    simp [f, skewHermOfCoord_def, Complex.mul_re]
  have h2 (p : {ij : Fin d × Fin d // ij.1 < ij.2}) :
      f p.1 = (a.2 p).re * (b.2 p).re + (a.2 p).im * (b.2 p).im := by
    simp [f, skewHermOfCoord_def, p.2.ne', not_lt.mpr p.2.le, Complex.mul_re, sub_neg_eq_add]
  have h3 (p : {ij : Fin d × Fin d // ij.1 < ij.2}) :
      f (p.1.2, p.1.1) = (a.2 p).re * (b.2 p).re + (a.2 p).im * (b.2 p).im := by
    simp [f, skewHermOfCoord_def, p.2.ne, p.2, Complex.mul_re, sub_neg_eq_add]
  rw [Matrix.trace, Complex.re_sum]
  simp_rw [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  rw [← Finset.sum_product', Finset.univ_product_univ]
  change ∑ x : Fin d × Fin d, f x = _
  rw [← (prodFinEquiv d).symm.sum_comp]
  simp only [Fintype.sum_sum_type, prodFinEquiv, Equiv.coe_fn_symm_mk, Sum.elim_inl,
    Sum.elim_inr, h1, h2, h3, two_mul]

/-- Unitary conjugation `c ↦ coordOfSkewHerm (U * skewHermOfCoord c * Uᴴ)` as a real
continuous linear endomorphism of `SkewHermCoord d`. -/
def adSkewCLM {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    SkewHermCoord d →L[ℝ] SkewHermCoord d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c ↦ coordOfSkewHerm (U.1 * skewHermOfCoord c * U.1ᴴ)
      map_add' := fun a b ↦ by rw [skewHermOfCoord_add, Matrix.mul_add, Matrix.add_mul]; rfl
      map_smul' := fun r a ↦ by
        rw [skewHermOfCoord_smul, Matrix.mul_smul, Matrix.smul_mul]
        exact Prod.ext (funext fun i ↦ by simp [coordOfSkewHerm_def, Complex.real_smul])
          (funext fun p ↦ by simp [coordOfSkewHerm_def, Complex.real_smul]) }

/-- Definitional expansion of `ProbabilityTheory.adSkewCLM`. -/
theorem adSkewCLM_def {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (c : SkewHermCoord d) :
    adSkewCLM U c = coordOfSkewHerm (U.1 * skewHermOfCoord c * U.1ᴴ) := (rfl)

/-- Matrix reconstruction of `adSkewCLM U c`. -/
@[simp, grind =]
theorem skewHermOfCoord_adSkewCLM {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (c : SkewHermCoord d) :
    skewHermOfCoord (adSkewCLM U c) = U.1 * skewHermOfCoord c * U.1ᴴ :=
  skewHermOfCoord_coordOfSkewHerm (conj_unitary_skewHerm (skewHermOfCoord_conjTranspose c) U)

/-- `adSkewCLM` is a group action of `U(d)`. -/
theorem adSkewCLM_mul {d : ℕ} (U V : Matrix.unitaryGroup (Fin d) ℂ) (c : SkewHermCoord d) :
    adSkewCLM (U * V) c = adSkewCLM U (adSkewCLM V c) := by
  rw [adSkewCLM_def, adSkewCLM_def, skewHermOfCoord_adSkewCLM]
  change coordOfSkewHerm (U.1 * V.1 * skewHermOfCoord c * (U.1 * V.1)ᴴ) = _
  rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

/-- `adSkewCLM 1` is the identity. -/
@[simp]
theorem adSkewCLM_one {d : ℕ} (c : SkewHermCoord d) :
    adSkewCLM (1 : Matrix.unitaryGroup (Fin d) ℂ) c = c := by
  rw [adSkewCLM_def]
  change coordOfSkewHerm
    ((1 : Matrix (Fin d) (Fin d) ℂ) * skewHermOfCoord c * (1 : Matrix _ _ ℂ)ᴴ) = c
  simp

/-- `adSkewCLM U⁻¹` is the left inverse of `adSkewCLM U`. -/
@[simp]
theorem adSkewCLM_inv_apply {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (c : SkewHermCoord d) :
    adSkewCLM U⁻¹ (adSkewCLM U c) = c := by rw [← adSkewCLM_mul, inv_mul_cancel, adSkewCLM_one]

/-- `adSkewCLM U⁻¹` is the right inverse of `adSkewCLM U`. -/
@[simp]
theorem adSkewCLM_apply_inv {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (c : SkewHermCoord d) :
    adSkewCLM U (adSkewCLM U⁻¹ c) = c := by rw [← adSkewCLM_mul, mul_inv_cancel, adSkewCLM_one]

private def scaleSkewEquiv (d : ℕ) : SkewHermCoord d ≃ₗ[ℝ] SkewHermCoord d where
  toFun c := (c.1, fun p ↦ Real.sqrt 2 • c.2 p)
  invFun c := (c.1, fun p ↦ (Real.sqrt 2)⁻¹ • c.2 p)
  map_add' _ _ := Prod.ext rfl (funext fun _ ↦ smul_add _ _ _)
  map_smul' r a := Prod.ext rfl (funext fun p ↦ by
    simp only [Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]; rw [smul_comm])
  left_inv c := Prod.ext rfl (funext fun p ↦ by
    have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    dsimp only; rw [smul_smul, inv_mul_cancel₀ hsq, one_smul])
  right_inv c := Prod.ext rfl (funext fun p ↦ by
    have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    dsimp only; rw [smul_smul, mul_inv_cancel₀ hsq, one_smul])

/-- Standard real product basis of `SkewHermCoord d`. -/
def skewHermBasis (d : ℕ) :
    Module.Basis (Fin d ⊕ ({ij : Fin d × Fin d // ij.1 < ij.2} × Fin 2)) ℝ (SkewHermCoord d) :=
  (Pi.basisFun ℝ (Fin d)).prod
    ((Pi.basis fun _ : {ij : Fin d × Fin d // ij.1 < ij.2} ↦ Complex.basisOneI).reindex
      (Equiv.sigmaEquivProd _ _))

/-- Definitional expansion of `ProbabilityTheory.skewHermBasis`. -/
theorem skewHermBasis_def (d : ℕ) :
    skewHermBasis d =
      (Pi.basisFun ℝ (Fin d)).prod
        ((Pi.basis fun _ : {ij : Fin d × Fin d // ij.1 < ij.2} ↦ Complex.basisOneI).reindex
          (Equiv.sigmaEquivProd _ _)) := (rfl)

/-- Coordinates of a vector in `skewHermBasis d`. -/
theorem skewHermBasis_repr_apply {d : ℕ} (c : SkewHermCoord d)
    (α : Fin d ⊕ ({ij : Fin d × Fin d // ij.1 < ij.2} × Fin 2)) :
    (skewHermBasis d).repr c α =
      Sum.elim c.1 (fun pk ↦ Complex.basisOneI.repr (c.2 pk.1) pk.2) α := by
  cases α <;> simp [skewHermBasis, Equiv.sigmaEquivProd]

/-- The Jacobian determinant of unitary conjugation on `SkewHermCoord d` has absolute value
`1`. -/
theorem abs_det_adSkewCLM {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    |(adSkewCLM U).det| = 1 := by
  have hUhU : U.1ᴴ * U.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  let e := scaleSkewEquiv d
  let T : SkewHermCoord d →ₗ[ℝ] SkewHermCoord d :=
    (e : _ →ₗ[ℝ] _) ∘ₗ (adSkewCLM U).toLinearMap ∘ₗ (e.symm : _ →ₗ[ℝ] _)
  let skewDot (a b : SkewHermCoord d) : ℝ :=
    (∑ i : Fin d, a.1 i * b.1 i) +
      ∑ p : {ij : Fin d × Fin d // ij.1 < ij.2},
        ((a.2 p).re * (b.2 p).re + (a.2 p).im * (b.2 p).im)
  have htr (x y : SkewHermCoord d) :
      skewDot (e x) (e y) = ((skewHermOfCoord x)ᴴ * skewHermOfCoord y).trace.re := by
    rw [trace_conjTranspose_mul_skewHermOfCoord]
    dsimp only [skewDot]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hx2 : (e x).2 p = (Real.sqrt 2 : ℂ) * x.2 p := Complex.real_smul
    have hy2 : (e y).2 p = (Real.sqrt 2 : ℂ) * y.2 p := Complex.real_smul
    change ((e x).2 p).re * ((e y).2 p).re + ((e x).2 p).im * ((e y).2 p).im = _
    rw [hx2, hy2]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]
    calc Real.sqrt 2 * (x.2 p).re * (Real.sqrt 2 * (y.2 p).re) +
          Real.sqrt 2 * (x.2 p).im * (Real.sqrt 2 * (y.2 p).im)
        = (Real.sqrt 2 * Real.sqrt 2) * ((x.2 p).re * (y.2 p).re + (x.2 p).im * (y.2 p).im) := by
          ring
      _ = 2 * ((x.2 p).re * (y.2 p).re + (x.2 p).im * (y.2 p).im) := by
          rw [Real.mul_self_sqrt (by positivity)]
  have hdot_T (a b : SkewHermCoord d) : skewDot (T a) (T b) = skewDot a b := by
    have h1 := htr (adSkewCLM U (e.symm a)) (adSkewCLM U (e.symm b))
    have h2 := htr (e.symm a) (e.symm b)
    simp only [LinearEquiv.apply_symm_apply] at h2
    change skewDot (e (adSkewCLM U (e.symm a))) (e (adSkewCLM U (e.symm b))) = _
    rw [h1, h2, skewHermOfCoord_adSkewCLM, skewHermOfCoord_adSkewCLM]; congr 1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (U.1 * ((skewHermOfCoord (e.symm a))ᴴ * U.1ᴴ) *
            (U.1 * skewHermOfCoord (e.symm b) * U.1ᴴ)).trace
        = (U.1 * (skewHermOfCoord (e.symm a))ᴴ * (U.1ᴴ * U.1) *
            skewHermOfCoord (e.symm b) * U.1ᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (U.1 * (skewHermOfCoord (e.symm a))ᴴ * skewHermOfCoord (e.symm b) * U.1ᴴ).trace := by
          rw [hUhU, Matrix.mul_one]
      _ = (U.1ᴴ * U.1 * (skewHermOfCoord (e.symm a))ᴴ * skewHermOfCoord (e.symm b)).trace := by
          rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = ((skewHermOfCoord (e.symm a))ᴴ * skewHermOfCoord (e.symm b)).trace := by
          rw [hUhU, one_mul]
  let b := skewHermBasis d
  let M := LinearMap.toMatrix b b T
  have hMtM : Mᵀ * M = 1 := by
    ext α β
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [Matrix.transpose_apply, M, LinearMap.toMatrix_apply, b, skewHermBasis_repr_apply]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hsum_pair :
        (∑ p : {ij : Fin d × Fin d // ij.1 < ij.2}, ∑ k : Fin 2,
          Complex.basisOneI.repr ((T (b α)).2 p) k * Complex.basisOneI.repr ((T (b β)).2 p) k) =
        ∑ p : {ij : Fin d × Fin d // ij.1 < ij.2},
          (((T (b α)).2 p).re * ((T (b β)).2 p).re +
            ((T (b α)).2 p).im * ((T (b β)).2 p).im) :=
      Finset.sum_congr rfl fun p _ ↦ by rw [Fin.sum_univ_two]; simp [Complex.coe_basisOneI_repr]
    rw [hsum_pair]
    change skewDot (T (b α)) (T (b β)) = if α = β then 1 else 0
    rw [hdot_T]
    rcases α with i | ⟨p, k⟩ <;> rcases β with j | ⟨q, l⟩
    · simp [skewDot, b, skewHermBasis_def, Pi.single_apply, eq_comm]
    · simp [skewDot, b, skewHermBasis_def]
    · simp [skewDot, b, skewHermBasis_def]
    · have hval (s : {ij : Fin d × Fin d // ij.1 < ij.2}) (m : Fin 2)
          (r : {ij : Fin d × Fin d // ij.1 < ij.2}) :
          (b (Sum.inr (s, m))).2 r = if r = s then Complex.basisOneI m else 0 := by
        simp [b, skewHermBasis_def, Pi.basis_apply, Pi.single_apply]
      have hfst (s : {ij : Fin d × Fin d // ij.1 < ij.2}) (m : Fin 2) :
          (b (Sum.inr (s, m))).1 = 0 := by simp [b, skewHermBasis_def]
      simp only [skewDot, hfst, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, hval]
      by_cases hpq : p = q
      · subst hpq; rw [Finset.sum_eq_single p]
        · fin_cases k <;> fin_cases l <;> simp [Complex.coe_basisOneI]
        · intro r _ hr; simp [hr]
        · intro h; exact absurd (Finset.mem_univ p) h
      · have hzero (r : {ij : Fin d × Fin d // ij.1 < ij.2}) :
            (if r = p then Complex.basisOneI k else 0).re *
              (if r = q then Complex.basisOneI l else 0).re +
            (if r = p then Complex.basisOneI k else 0).im *
              (if r = q then Complex.basisOneI l else 0).im = 0 := by
          by_cases hrp : r = p <;> [subst hrp; skip] <;> simp [*]
        simpa [hpq] using Finset.sum_eq_zero fun r _ ↦ hzero r
  have hsq : M.det ^ 2 = 1 := by
    calc M.det ^ 2 = Mᵀ.det * M.det := by rw [Matrix.det_transpose, sq]
      _ = (Mᵀ * M).det := (Matrix.det_mul Mᵀ M).symm
      _ = 1 := by rw [hMtM, Matrix.det_one]
  have habs : |M.det| = 1 := by rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
  change |LinearMap.det (adSkewCLM U).toLinearMap| = 1
  rw [(LinearMap.det_conj (adSkewCLM U).toLinearMap e).symm]
  change |LinearMap.det T| = 1
  rw [← LinearMap.det_toMatrix b T]; exact habs

/-! ### Complex Cayley transform on zero-diagonal skew-Hermitian matrices -/

/-- Zero-diagonal skew-Hermitian matrix associated with strict-upper complex coordinates `k`. -/
def offDiagSkewHerm {d : ℕ} (k : {ij : Fin d × Fin d // ij.1 < ij.2} → ℂ) :
    Matrix (Fin d) (Fin d) ℂ := skewHermOfCoord (0, k)

/-- Definitional expansion of `ProbabilityTheory.offDiagSkewHerm`. -/
theorem offDiagSkewHerm_def {d : ℕ} (k : {ij : Fin d × Fin d // ij.1 < ij.2} → ℂ) :
    offDiagSkewHerm k = skewHermOfCoord (0, k) := (rfl)

/-- `offDiagSkewHerm k` is skew-Hermitian. -/
theorem offDiagSkewHerm_conjTranspose {d : ℕ} (k : {ij : Fin d × Fin d // ij.1 < ij.2} → ℂ) :
    (offDiagSkewHerm k)ᴴ = -offDiagSkewHerm k := skewHermOfCoord_conjTranspose (0, k)

/-- Diagonal entries of `offDiagSkewHerm k` vanish. -/
@[simp]
theorem offDiagSkewHerm_diag {d : ℕ} (k : {ij : Fin d × Fin d // ij.1 < ij.2} → ℂ) (i : Fin d) :
    offDiagSkewHerm k i i = 0 := by simp [offDiagSkewHerm_def, skewHermOfCoord_def]

/-- `offDiagSkewHerm` is additive. -/
theorem offDiagSkewHerm_add {d : ℕ} (a b : {ij : Fin d × Fin d // ij.1 < ij.2} → ℂ) :
    offDiagSkewHerm (a + b) = offDiagSkewHerm a + offDiagSkewHerm b := by
  simpa [offDiagSkewHerm_def] using skewHermOfCoord_add (0, a) (0, b)

/-- `offDiagSkewHerm` commutes with real scalar multiplication. -/
theorem offDiagSkewHerm_smul {d : ℕ} (r : ℝ) (a : {ij : Fin d × Fin d // ij.1 < ij.2} → ℂ) :
    offDiagSkewHerm (r • a) = r • offDiagSkewHerm a := by
  simpa [offDiagSkewHerm_def] using skewHermOfCoord_smul r (0, a)

/-- Any complex skew-Hermitian matrix `K` satisfies `IsUnit (1 - K).det`. -/
theorem isUnit_det_one_sub_of_skewHerm {d : ℕ} {K : Matrix (Fin d) (Fin d) ℂ} (hK : Kᴴ = -K) :
    IsUnit (1 - K).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro v w hvw
  have h0 : (1 - K) *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
  have hKu : K *ᵥ (v - w) = v - w := by
    have : (v - w) - K *ᵥ (v - w) = 0 := by simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using h0
    exact (sub_eq_zero.mp this).symm
  have hstar_dot : star (dotProduct (star (v - w)) (K *ᵥ (v - w))) =
      -dotProduct (star (v - w)) (K *ᵥ (v - w)) := by
    calc star (dotProduct (star (v - w)) (K *ᵥ (v - w)))
        = ∑ i : Fin d, star ((K *ᵥ (v - w)) i) * (v i - w i) := by
          simp [dotProduct, star_sum, mul_comm]
      _ = ∑ i : Fin d, (∑ j : Fin d, star (v j - w j) * star (K i j)) * (v i - w i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Matrix.mulVec, dotProduct, star_sum, mul_comm]
      _ = dotProduct (star (v - w) ᵥ* Kᴴ) (v - w) := by
          simp [dotProduct, Matrix.vecMul, Matrix.conjTranspose_apply]
      _ = -dotProduct (star (v - w)) (K *ᵥ (v - w)) := by
          rw [hK, Matrix.vecMul_neg, neg_dotProduct, Matrix.dotProduct_mulVec]
  have hre0 : (dotProduct (star (v - w)) (v - w)).re = 0 := by
    have hre_neg : (dotProduct (star (v - w)) (K *ᵥ (v - w))).re =
        -(dotProduct (star (v - w)) (K *ᵥ (v - w))).re := by
      simpa [Complex.star_def] using congr_arg Complex.re hstar_dot
    have h0' : (dotProduct (star (v - w)) (K *ᵥ (v - w))).re = 0 := by linarith
    rwa [hKu] at h0'
  have hsub0 : v - w = 0 := by
    funext i
    have hsum : ∑ j : Fin d, ‖v j - w j‖ ^ 2 = 0 := by
      have h' : (∑ j : Fin d, star (v j - w j) * (v j - w j)).re = 0 := hre0
      simp_rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow] at h'
      rw [← Complex.ofReal_sum, Complex.ofReal_re] at h'; exact h'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i)))
  exact sub_eq_zero.mp hsub0

/-- Any complex skew-Hermitian matrix `K` satisfies `IsUnit (1 + K).det`. -/
theorem isUnit_det_one_add_of_skewHerm {d : ℕ} {K : Matrix (Fin d) (Fin d) ℂ} (hK : Kᴴ = -K) :
    IsUnit (1 + K).det := by
  have hneg : (-K)ᴴ = -(-K) := by rw [Matrix.conjTranspose_neg, hK]
  have h := isUnit_det_one_sub_of_skewHerm hneg
  rwa [sub_neg_eq_add] at h

/-- The complex Cayley transform `C(K) = 2 (1 - K)⁻¹ - 1` on `d × d` complex matrices. -/
def cayleyComplex {d : ℕ} (K : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  (2 : ℂ) • (1 - K)⁻¹ - 1

/-- Definitional expansion of `ProbabilityTheory.cayleyComplex`. -/
theorem cayleyComplex_def {d : ℕ} (K : Matrix (Fin d) (Fin d) ℂ) :
    cayleyComplex K = (2 : ℂ) • (1 - K)⁻¹ - 1 := (rfl)

/-- For skew-Hermitian `K`, `cayleyComplex K = (1 - K)⁻¹ * (1 + K)`. -/
theorem cayleyComplex_eq_inv_mul {d : ℕ} {K : Matrix (Fin d) (Fin d) ℂ} (hK : Kᴴ = -K) :
    cayleyComplex K = (1 - K)⁻¹ * (1 + K) := by
  have hu := isUnit_det_one_sub_of_skewHerm hK
  have hmul : (1 - K) * cayleyComplex K = 1 + K := by
    rw [cayleyComplex_def, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_nonsing_inv _ hu,
      Matrix.mul_one, two_smul]; abel
  calc cayleyComplex K = (1 - K)⁻¹ * ((1 - K) * cayleyComplex K) := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]
    _ = (1 - K)⁻¹ * (1 + K) := by rw [hmul]

/-- For skew-Hermitian `K`, `cayleyComplex K = (1 + K) * (1 - K)⁻¹`. -/
theorem cayleyComplex_eq_mul_inv {d : ℕ} {K : Matrix (Fin d) (Fin d) ℂ} (hK : Kᴴ = -K) :
    cayleyComplex K = (1 + K) * (1 - K)⁻¹ := by
  have hu := isUnit_det_one_sub_of_skewHerm hK
  have hmul : cayleyComplex K * (1 - K) = 1 + K := by
    rw [cayleyComplex_def, Matrix.sub_mul, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hu,
      one_mul, two_smul]; abel
  calc cayleyComplex K = cayleyComplex K * (1 - K) * (1 - K)⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = (1 + K) * (1 - K)⁻¹ := by rw [hmul]

/-- For skew-Hermitian `K`, `(cayleyComplex K)ᴴ = (1 + K)⁻¹ * (1 - K)`. -/
theorem cayleyComplex_conjTranspose_eq_inv_mul {d : ℕ} {K : Matrix (Fin d) (Fin d) ℂ}
    (hK : Kᴴ = -K) : (cayleyComplex K)ᴴ = (1 + K)⁻¹ * (1 - K) := by
  have hu := isUnit_det_one_add_of_skewHerm hK
  have hinv : ((1 - K)⁻¹)ᴴ = (1 + K)⁻¹ := by
    have ht : (1 - K)ᴴ = 1 + K := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hK, sub_neg_eq_add]
    have hmul : (1 + K) * ((1 - K)⁻¹)ᴴ = 1 := by
      rw [← ht, ← Matrix.conjTranspose_mul,
        Matrix.nonsing_inv_mul _ (isUnit_det_one_sub_of_skewHerm hK), Matrix.conjTranspose_one]
    calc ((1 - K)⁻¹)ᴴ = (1 + K)⁻¹ * ((1 + K) * ((1 - K)⁻¹)ᴴ) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]
      _ = (1 + K)⁻¹ := by rw [hmul, Matrix.mul_one]
  rw [cayleyComplex_eq_inv_mul hK, Matrix.conjTranspose_mul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, hK, hinv, ← sub_eq_add_neg]
  have h1 : (1 + K) * (1 - K) = (1 - K) * (1 + K) := by
    simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]; abel
  calc (1 - K) * (1 + K)⁻¹ = (1 + K)⁻¹ * ((1 + K) * (1 - K)) * (1 + K)⁻¹ := by
        rw [← Matrix.mul_assoc (1 + K)⁻¹, Matrix.nonsing_inv_mul _ hu, one_mul]
    _ = (1 + K)⁻¹ * ((1 - K) * (1 + K)) * (1 + K)⁻¹ := by rw [h1]
    _ = (1 + K)⁻¹ * (1 - K) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]

/-- For skew-Hermitian `K`, `cayleyComplex K` is a unitary matrix. -/
theorem cayleyComplex_mem_unitaryGroup {d : ℕ} {K : Matrix (Fin d) (Fin d) ℂ} (hK : Kᴴ = -K) :
    cayleyComplex K ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change cayleyComplex K * (cayleyComplex K)ᴴ = 1
  rw [cayleyComplex_conjTranspose_eq_inv_mul hK, cayleyComplex_eq_mul_inv hK]
  have hu1 := isUnit_det_one_sub_of_skewHerm hK
  have hu2 := isUnit_det_one_add_of_skewHerm hK
  have hcomm : (1 - K)⁻¹ * (1 + K)⁻¹ = (1 + K)⁻¹ * (1 - K)⁻¹ := by
    have h1 : (1 + K) * (1 - K) = (1 - K) * (1 + K) := by
      simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]; abel
    calc (1 - K)⁻¹ * (1 + K)⁻¹
        = (1 + K)⁻¹ * (1 - K)⁻¹ * ((1 - K) * (1 + K)) * ((1 - K)⁻¹ * (1 + K)⁻¹) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (1 - K)⁻¹, Matrix.nonsing_inv_mul _ hu1, one_mul,
            ← Matrix.mul_assoc (1 + K)⁻¹, Matrix.nonsing_inv_mul _ hu2, one_mul]
      _ = (1 + K)⁻¹ * (1 - K)⁻¹ * ((1 + K) * (1 - K)) * ((1 - K)⁻¹ * (1 + K)⁻¹) := by rw [h1]
      _ = (1 + K)⁻¹ * (1 - K)⁻¹ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (1 - K), Matrix.mul_nonsing_inv _ hu1, one_mul,
            Matrix.mul_nonsing_inv _ hu2, Matrix.mul_one]
  calc (1 + K) * (1 - K)⁻¹ * ((1 + K)⁻¹ * (1 - K))
      = (1 + K) * ((1 - K)⁻¹ * (1 + K)⁻¹) * (1 - K) := by simp only [Matrix.mul_assoc]
    _ = (1 + K) * ((1 + K)⁻¹ * (1 - K)⁻¹) * (1 - K) := by rw [hcomm]
    _ = ((1 + K) * (1 + K)⁻¹) * ((1 - K)⁻¹ * (1 - K)) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_nonsing_inv _ hu2, Matrix.nonsing_inv_mul _ hu1, mul_one]

/-- Unitary matrix produced by the complex Cayley transform of strict-upper coordinates `k`. -/
def cayleyUnitaryComplex {d : ℕ} (k : {ij : Fin d × Fin d // ij.1 < ij.2} → ℂ) :
    Matrix.unitaryGroup (Fin d) ℂ :=
  ⟨cayleyComplex (offDiagSkewHerm k),
    cayleyComplex_mem_unitaryGroup (offDiagSkewHerm_conjTranspose k)⟩

/-- Definitional expansion of `ProbabilityTheory.cayleyUnitaryComplex`. -/
theorem cayleyUnitaryComplex_def {d : ℕ} (k : {ij : Fin d × Fin d // ij.1 < ij.2} → ℂ) :
    (cayleyUnitaryComplex k).1 = cayleyComplex (offDiagSkewHerm k) := (rfl)

/-- Continuity of `cayleyUnitaryComplex`. -/
theorem continuous_cayleyUnitaryComplex (d : ℕ) : Continuous (cayleyUnitaryComplex (d := d)) := by
  refine Continuous.subtype_mk ?_ _
  have hK_cont : Continuous (fun k : {ij : Fin d × Fin d // ij.1 < ij.2} → ℂ ↦
      offDiagSkewHerm k) :=
    (LinearMap.toContinuousLinearMap
      { toFun := offDiagSkewHerm, map_add' := offDiagSkewHerm_add,
        map_smul' := offDiagSkewHerm_smul }).continuous
  have hinv : Continuous (fun k : {ij : Fin d × Fin d // ij.1 < ij.2} → ℂ ↦
      (1 - offDiagSkewHerm k)⁻¹) := by
    rw [continuous_iff_continuousAt]; intro k
    have hfun : (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M⁻¹) = fun M ↦ (M.det)⁻¹ • M.adjugate := by
      funext M; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    have hu := isUnit_det_one_sub_of_skewHerm (offDiagSkewHerm_conjTranspose k)
    have hM : ContinuousAt (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M⁻¹) (1 - offDiagSkewHerm k) := by
      rw [hfun]
      exact ((continuous_id.matrix_det.continuousAt).inv₀ hu.ne_zero).smul
        continuous_id.matrix_adjugate.continuousAt
    exact ContinuousAt.comp (g := fun M : Matrix (Fin d) (Fin d) ℂ ↦ M⁻¹)
      (f := fun k' ↦ 1 - offDiagSkewHerm k') hM (continuous_const.sub hK_cont).continuousAt
  change Continuous (fun k ↦ (2 : ℂ) • (1 - offDiagSkewHerm k)⁻¹ - 1)
  exact (hinv.const_smul (2 : ℂ)).sub continuous_const

/-- Inverse complex Cayley transform `Q ↦ (Q - 1) * (Q + 1)⁻¹`. -/
def invCayleyComplex {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  (Q - 1) * (Q + 1)⁻¹

/-- Definitional expansion of `ProbabilityTheory.invCayleyComplex`. -/
theorem invCayleyComplex_def {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℂ) :
    invCayleyComplex Q = (Q - 1) * (Q + 1)⁻¹ := (rfl)

/-- `invCayleyComplex` is the left inverse of `cayleyComplex` on skew-Hermitian matrices. -/
theorem invCayleyComplex_cayleyComplex {d : ℕ} {K : Matrix (Fin d) (Fin d) ℂ} (hK : Kᴴ = -K) :
    invCayleyComplex (cayleyComplex K) = K := by
  have hu := isUnit_det_one_sub_of_skewHerm hK
  have hQadd : cayleyComplex K + 1 = (2 : ℂ) • (1 - K)⁻¹ := by rw [cayleyComplex_def]; abel
  have hQsub : cayleyComplex K - 1 = K * ((2 : ℂ) • (1 - K)⁻¹) := by
    rw [cayleyComplex_eq_mul_inv hK, Matrix.mul_smul]
    calc (1 + K) * (1 - K)⁻¹ - 1
        = (1 + K) * (1 - K)⁻¹ - (1 - K) * (1 - K)⁻¹ := by rw [Matrix.mul_nonsing_inv _ hu]
      _ = ((1 + K) - (1 - K)) * (1 - K)⁻¹ := (Matrix.sub_mul _ _ _).symm
      _ = (2 : ℂ) • (K * (1 - K)⁻¹) := by
          rw [show (1 + K) - (1 - K) = (2 : ℂ) • K by rw [two_smul]; abel, Matrix.smul_mul]
  have hdet2 : IsUnit ((2 : ℂ) • (1 - K)⁻¹).det := by
    have hmul : ((2 : ℂ) • (1 - K)⁻¹) * ((2 : ℂ)⁻¹ • (1 - K)) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul,
        Matrix.nonsing_inv_mul _ hu]
    have hdet := congr_arg Matrix.det hmul; rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact Ne.isUnit (left_ne_zero_of_mul_eq_one hdet)
  rw [invCayleyComplex_def, hQsub, hQadd, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet2,
    Matrix.mul_one]

/-- For `Q ∈ U(d)` with `det(1 + Q) ≠ 0`, `invCayleyComplex Q` is skew-Hermitian and
`invCayleyComplex Qᴴ = -invCayleyComplex Q`. -/
theorem invCayleyComplex_skewHerm_and_conjTranspose {d : ℕ}
    {Q : Matrix.unitaryGroup (Fin d) ℂ} (hdet : (1 + Q.1).det ≠ 0) :
    (invCayleyComplex Q.1)ᴴ = -invCayleyComplex Q.1 ∧
      (1 + Q.1ᴴ).det ≠ 0 ∧ invCayleyComplex Q.1ᴴ = -invCayleyComplex Q.1 := by
  have hQQ : Q.1 * Q.1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp Q.2
  have hQhQ : Q.1ᴴ * Q.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp Q.2
  have hu : IsUnit (Q.1 + 1).det := by rw [add_comm]; exact Ne.isUnit hdet
  have hQh_add : Q.1ᴴ + 1 = Q.1ᴴ * (Q.1 + 1) := by
    rw [Matrix.mul_add, hQhQ, Matrix.mul_one, add_comm]
  have hu_h : IsUnit (Q.1ᴴ + 1).det := by
    rw [hQh_add, Matrix.det_mul]
    have hQh_det := congr_arg Matrix.det hQhQ; rw [Matrix.det_mul, Matrix.det_one] at hQh_det
    exact (Ne.isUnit (left_ne_zero_of_mul_eq_one hQh_det)).mul hu
  have hinv_h : (Q.1ᴴ + 1)⁻¹ = (Q.1 + 1)⁻¹ * Q.1 := by
    have hmul : (Q.1ᴴ + 1) * ((Q.1 + 1)⁻¹ * Q.1) = 1 := by
      rw [hQh_add, Matrix.mul_assoc, ← Matrix.mul_assoc (Q.1 + 1),
        Matrix.mul_nonsing_inv _ hu, one_mul, hQhQ]
    calc (Q.1ᴴ + 1)⁻¹ = (Q.1ᴴ + 1)⁻¹ * ((Q.1ᴴ + 1) * ((Q.1 + 1)⁻¹ * Q.1)) := by
          rw [hmul, Matrix.mul_one]
      _ = (Q.1 + 1)⁻¹ * Q.1 := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu_h, one_mul]
  have hQh_sub : Q.1ᴴ - 1 = -(Q.1ᴴ * (Q.1 - 1)) := by
    rw [Matrix.mul_sub, hQhQ, Matrix.mul_one]; abel
  have hcomm : (Q.1 - 1) * (Q.1 + 1)⁻¹ = (Q.1 + 1)⁻¹ * (Q.1 - 1) := by
    have h1 : (Q.1 + 1) * (Q.1 - 1) = (Q.1 - 1) * (Q.1 + 1) := by
      simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]; abel
    calc (Q.1 - 1) * (Q.1 + 1)⁻¹
        = (Q.1 + 1)⁻¹ * ((Q.1 + 1) * (Q.1 - 1)) * (Q.1 + 1)⁻¹ := by
          rw [← Matrix.mul_assoc (Q.1 + 1)⁻¹, Matrix.nonsing_inv_mul _ hu, one_mul]
      _ = (Q.1 + 1)⁻¹ * ((Q.1 - 1) * (Q.1 + 1)) * (Q.1 + 1)⁻¹ := by rw [h1]
      _ = (Q.1 + 1)⁻¹ * (Q.1 - 1) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  have htr_inv : ((Q.1 + 1)⁻¹)ᴴ = (Q.1ᴴ + 1)⁻¹ := by
    have hmul : (Q.1ᴴ + 1) * ((Q.1 + 1)⁻¹)ᴴ = 1 := by
      have : (Q.1 + 1)ᴴ = Q.1ᴴ + 1 := by rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one]
      rw [← this, ← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul _ hu,
        Matrix.conjTranspose_one]
    calc ((Q.1 + 1)⁻¹)ᴴ = (Q.1ᴴ + 1)⁻¹ * ((Q.1ᴴ + 1) * ((Q.1 + 1)⁻¹)ᴴ) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu_h, one_mul]
      _ = (Q.1ᴴ + 1)⁻¹ := by rw [hmul, Matrix.mul_one]
  have hskew : (invCayleyComplex Q.1)ᴴ = -invCayleyComplex Q.1 := by
    calc (invCayleyComplex Q.1)ᴴ
        = ((Q.1 + 1)⁻¹)ᴴ * (Q.1 - 1)ᴴ := by rw [invCayleyComplex_def, Matrix.conjTranspose_mul]
      _ = ((Q.1 + 1)⁻¹ * Q.1) * (-(Q.1ᴴ * (Q.1 - 1))) := by
          rw [htr_inv, hinv_h, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQh_sub]
      _ = -((Q.1 + 1)⁻¹ * (Q.1 * Q.1ᴴ) * (Q.1 - 1)) := by
          rw [Matrix.mul_neg]; simp only [Matrix.mul_assoc]
      _ = -((Q.1 + 1)⁻¹ * (Q.1 - 1)) := by rw [hQQ, Matrix.mul_one]
      _ = -invCayleyComplex Q.1 := by rw [← hcomm, invCayleyComplex_def]
  have hinv_Qh : invCayleyComplex Q.1ᴴ = -invCayleyComplex Q.1 := by
    rw [invCayleyComplex_def, hQh_sub, hinv_h, Matrix.neg_mul, Matrix.mul_assoc]
    have h3 : (Q.1 + 1)⁻¹ * Q.1 = Q.1 * (Q.1 + 1)⁻¹ := by
      have h2 : (Q.1 + 1) * Q.1 = Q.1 * (Q.1 + 1) := by simp [Matrix.mul_add, Matrix.add_mul]
      calc (Q.1 + 1)⁻¹ * Q.1 = (Q.1 + 1)⁻¹ * (Q.1 * (Q.1 + 1)) * (Q.1 + 1)⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
        _ = (Q.1 + 1)⁻¹ * ((Q.1 + 1) * Q.1) * (Q.1 + 1)⁻¹ := by rw [h2]
        _ = Q.1 * (Q.1 + 1)⁻¹ := by
            rw [← Matrix.mul_assoc (Q.1 + 1)⁻¹, Matrix.nonsing_inv_mul _ hu, one_mul]
    have h4 : (Q.1 - 1) * Q.1 = Q.1 * (Q.1 - 1) := by simp [Matrix.mul_sub, Matrix.sub_mul]
    rw [h3, ← Matrix.mul_assoc (Q.1 - 1) Q.1 (Q.1 + 1)⁻¹, h4,
      Matrix.mul_assoc Q.1 (Q.1 - 1), ← Matrix.mul_assoc Q.1ᴴ, hQhQ, one_mul,
      invCayleyComplex_def]
  exact ⟨hskew, by rw [add_comm]; exact hu_h.ne_zero, hinv_Qh⟩

/-- `cayleyComplex` is the left inverse of `invCayleyComplex` on
`{Q ∈ U(d) | det(1 + Q) ≠ 0}`. -/
theorem cayleyComplex_invCayleyComplex {d : ℕ} {Q : Matrix.unitaryGroup (Fin d) ℂ}
    (hdet : (1 + Q.1).det ≠ 0) : cayleyComplex (invCayleyComplex Q.1) = Q.1 := by
  have hu : IsUnit (Q.1 + 1).det := by rw [add_comm]; exact Ne.isUnit hdet
  have h1sub : 1 - invCayleyComplex Q.1 = (2 : ℂ) • (Q.1 + 1)⁻¹ := by
    rw [invCayleyComplex_def]
    calc 1 - (Q.1 - 1) * (Q.1 + 1)⁻¹
        = (Q.1 + 1) * (Q.1 + 1)⁻¹ - (Q.1 - 1) * (Q.1 + 1)⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hu]
      _ = ((Q.1 + 1) - (Q.1 - 1)) * (Q.1 + 1)⁻¹ := (Matrix.sub_mul _ _ _).symm
      _ = (2 : ℂ) • (Q.1 + 1)⁻¹ := by
          rw [show (Q.1 + 1) - (Q.1 - 1) = (2 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) by
            rw [two_smul]; abel, Matrix.smul_mul, one_mul]
  have hinv : (1 - invCayleyComplex Q.1)⁻¹ = (2 : ℂ)⁻¹ • (Q.1 + 1) := by
    have hmul : (1 - invCayleyComplex Q.1) * ((2 : ℂ)⁻¹ • (Q.1 + 1)) = 1 := by
      rw [h1sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ two_ne_zero,
        one_smul, Matrix.nonsing_inv_mul _ hu]
    have hu1 : IsUnit (1 - invCayleyComplex Q.1).det :=
      isUnit_det_one_sub_of_skewHerm (invCayleyComplex_skewHerm_and_conjTranspose hdet).1
    calc (1 - invCayleyComplex Q.1)⁻¹
        = (1 - invCayleyComplex Q.1)⁻¹ *
            ((1 - invCayleyComplex Q.1) * ((2 : ℂ)⁻¹ • (Q.1 + 1))) := by
          rw [hmul, Matrix.mul_one]
      _ = (2 : ℂ)⁻¹ • (Q.1 + 1) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu1, one_mul]
  rw [cayleyComplex_def, hinv, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]; abel

/-! ### Unitary Weyl chamber and complex Cayley ball -/

/-- Open Weyl chamber `{x : Fin d → ℝ | StrictMono x}` of strictly increasing eigenvalues. -/
def unitaryWeylChamber (d : ℕ) : Set (Fin d → ℝ) := {x | StrictMono x}

/-- Definitional expansion of `ProbabilityTheory.unitaryWeylChamber`. -/
theorem unitaryWeylChamber_def (d : ℕ) : unitaryWeylChamber d = {x | StrictMono x} := (rfl)

/-- Membership in `unitaryWeylChamber d` is strict monotonicity. -/
@[simp, grind =]
theorem mem_unitaryWeylChamber_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ unitaryWeylChamber d ↔ StrictMono x := Iff.rfl

/-- `unitaryWeylChamber d` is open. -/
theorem isOpen_unitaryWeylChamber (d : ℕ) : IsOpen (unitaryWeylChamber d) := by
  have heq : unitaryWeylChamber d = ⋂ p : Fin d, ⋂ q : {q : Fin d // p < q}, {x | x p < x q.1} := by
    ext x; simp [mem_unitaryWeylChamber_iff, StrictMono]
  rw [heq]
  exact isOpen_iInter_of_finite fun p ↦ isOpen_iInter_of_finite fun q ↦
    isOpen_lt (continuous_apply p) (continuous_apply q.1)

/-- `unitaryWeylChamber d` is nonempty. -/
theorem unitaryWeylChamber_nonempty (d : ℕ) : (unitaryWeylChamber d).Nonempty :=
  ⟨fun i : Fin d ↦ (i.val : ℝ), fun _ _ hij ↦ Nat.cast_lt.mpr hij⟩

/-- Open ball of radius `(2 * (d + 1))⁻¹` in strict-upper complex skew-Hermitian
coordinates. -/
def complexCayleyBall (d : ℕ) : Set ({ij : Fin d × Fin d // ij.1 < ij.2} → ℂ) :=
  {k | ∀ p, ‖k p‖ < (2 * ((d : ℝ) + 1))⁻¹}

/-- Definitional expansion of `ProbabilityTheory.complexCayleyBall`. -/
theorem complexCayleyBall_def (d : ℕ) :
    complexCayleyBall d = {k | ∀ p, ‖k p‖ < (2 * ((d : ℝ) + 1))⁻¹} := (rfl)

/-- Membership characterization for `ProbabilityTheory.complexCayleyBall`. -/
@[simp, grind =]
theorem mem_complexCayleyBall_iff {d : ℕ} {k : {ij : Fin d × Fin d // ij.1 < ij.2} → ℂ} :
    k ∈ complexCayleyBall d ↔ ∀ p, ‖k p‖ < (2 * ((d : ℝ) + 1))⁻¹ := Iff.rfl

/-- `complexCayleyBall d` is open. -/
theorem isOpen_complexCayleyBall (d : ℕ) : IsOpen (complexCayleyBall d) := by
  have heq : complexCayleyBall d = ⋂ p : {ij : Fin d × Fin d // ij.1 < ij.2},
      {k | ‖k p‖ < (2 * ((d : ℝ) + 1))⁻¹} := by ext k; simp [complexCayleyBall_def]
  rw [heq]
  exact isOpen_iInter_of_finite fun p ↦
    isOpen_lt (continuous_norm.comp (continuous_apply p)) continuous_const

/-- `0 ∈ complexCayleyBall d`. -/
theorem zero_mem_complexCayleyBall (d : ℕ) :
    (0 : {ij : Fin d × Fin d // ij.1 < ij.2} → ℂ) ∈ complexCayleyBall d := fun p ↦ by
  simp only [Pi.zero_apply, norm_zero]; positivity

end ProbabilityTheory
