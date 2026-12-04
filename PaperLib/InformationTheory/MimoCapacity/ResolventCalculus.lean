module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Defs.Basic

import PaperLib.InformationTheory.MimoCapacity.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Topology.Instances.Matrix

/-!
# Deterministic Rank-1 Resolvent Calculus and Positive-Semidefinite Trace Bounds

This module develops deterministic positive-semidefinite matrix inequalities, rank-1 covariance
and resolvent definitions, Sherman–Morrison rank-1 update formulas, leave-one-out trace
perturbation bounds, and resolvent difference decompositions underlying large-system deterministic
equivalents for multi-user MIMO channels.

## Main declarations

* `InformationTheory.posSemidef_smul_real`, `InformationTheory.posSemidef_sub_smul_one_of_inv_le`,
  `InformationTheory.posSemidef_mul_self_le`, `InformationTheory.re_trace_nonneg_of_posSemidef`,
  `InformationTheory.posSemidef_trace_mul_nonneg`,
  `InformationTheory.posSemidef_trace_conjTranspose_mul_le`,
  `InformationTheory.posSemidef_le_trace_smul_one`,
  `InformationTheory.re_trace_le_of_posSemidef_le`,
  `InformationTheory.re_trace_mul_le_smul_of_posSemidef_le`,
  `InformationTheory.re_trace_mul_le_mul_trace_of_posSemidef`,
  `InformationTheory.norm_mulVec_le_of_posSemidef_le`,
  `InformationTheory.norm_trace_mul_posSemidef_le`: positive-semidefinite Loewner and trace
  inequalities.
* `InformationTheory.rank1Cov`, `InformationTheory.rank1Psi`,
  `InformationTheory.rank1Resolvent`, `InformationTheory.rank1ResolventWithout`: rank-1 covariance,
  deterministic-equivalent matrix, full resolvent, and leave-one-out resolvent.
* `InformationTheory.rank1ResolventWithout_sub_rank1Resolvent_eq` and
  `InformationTheory.rank1Resolvent_mulVec_eq`: exact Sherman–Morrison rank-1 outer-product and
  vector updates.
* `InformationTheory.abs_re_trace_mul_rank1ResolventWithout_sub_le`: leave-one-out trace difference
  bound `t⁻¹ * Ra.trace.re`.
* `InformationTheory.rank1Psi_inv_sub_rank1Resolvent_eq` and
  `InformationTheory.trace_mul_rank1Psi_inv_sub_rank1Resolvent_eq`: exact resolvent difference
  decompositions.
* `InformationTheory.exists_resolventCalculus_witness`: concrete `Fin 2` witness.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ComplexOrder Matrix MatrixOrder

namespace InformationTheory

/-! ### 1. Positive-semidefinite and trace inequalities -/

/-- Scaling a positive-semidefinite complex matrix by a nonnegative real scalar preserves positive
semidefiniteness. -/
theorem posSemidef_smul_real {n : Type*} {M : Matrix n n ℂ}
    (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : ((c : ℂ) • M).PosSemidef :=
  hM.smul (RCLike.ofReal_nonneg.2 hc)

/-- If `Q` is positive definite and `Q - t • 1 ≽ 0` with `t > 0`, then `t⁻¹ • 1 - Q⁻¹ ≽ 0`. -/
theorem posSemidef_sub_smul_one_of_inv_le {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℂ} (hQ : Q.PosDef) {t : ℝ} (ht : 0 < t)
    (hQt : (Q - (t : ℂ) • 1).PosSemidef) :
    (((t⁻¹ : ℝ) : ℂ) • 1 - Q⁻¹).PosSemidef := by
  have hQinv_herm : Q⁻¹ᴴ = Q⁻¹ := hQ.inv.posSemidef.isHermitian.eq
  have hQQinv : Q * Q⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit)
  have hQinvQ : Q⁻¹ * Q = 1 :=
    Matrix.nonsing_inv_mul Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit)
  set D : Matrix n n ℂ := Q - (t : ℂ) • 1
  have hDD : (D * D).PosSemidef := by
    simpa only [hQt.isHermitian.eq] using Matrix.posSemidef_self_mul_conjTranspose D
  have hcomb : (((t⁻¹ : ℝ) : ℂ) • (D * D) + D).PosSemidef :=
    (posSemidef_smul_real hDD (inv_nonneg.2 ht.le)).add hQt
  have hsandwich : (Q⁻¹ * (((t⁻¹ : ℝ) : ℂ) • (D * D) + D) * Q⁻¹).PosSemidef := by
    simpa only [hQinv_herm] using hcomb.mul_mul_conjTranspose_same Q⁻¹
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have hmid : ((t⁻¹ : ℝ) : ℂ) • (D * D) + D = ((t⁻¹ : ℝ) : ℂ) • (Q * Q) - Q := by
    have hD2 : D * D = Q * Q - ((2 * t : ℝ) : ℂ) • Q + ((t * t : ℝ) : ℂ) • 1 := by
      simp only [D, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_smul, Matrix.smul_mul]
      ext i j; simp [Complex.ofReal_mul]; ring
    have h1 : ((t⁻¹ : ℝ) : ℂ) * ((2 * t : ℝ) : ℂ) = 2 := by
      rw [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_comm 2 (t : ℂ),
        ← mul_assoc, inv_mul_cancel₀ ht_ne, one_mul]
    have h2 : ((t⁻¹ : ℝ) : ℂ) * ((t * t : ℝ) : ℂ) = (t : ℂ) := by
      rw [Complex.ofReal_inv, Complex.ofReal_mul, ← mul_assoc, inv_mul_cancel₀ ht_ne, one_mul]
    rw [hD2, smul_add, smul_sub, smul_smul, smul_smul, h1, h2]
    ext i j
    simp only [D, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs <;> ring
  have heq : Q⁻¹ * (((t⁻¹ : ℝ) : ℂ) • (D * D) + D) * Q⁻¹ =
      ((t⁻¹ : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Q⁻¹ := by
    rw [hmid, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [show Q⁻¹ * (Q * Q) * Q⁻¹ = (1 : Matrix n n ℂ) by
      rw [← Matrix.mul_assoc Q⁻¹ Q Q, hQinvQ, Matrix.one_mul, hQQinv]]
    rw [show Q⁻¹ * Q * Q⁻¹ = Q⁻¹ by rw [hQinvQ, Matrix.one_mul]]
  exact heq ▸ hsandwich

/-- If `P ≽ 0` and `c • 1 - P ≽ 0` with `0 ≤ c`, then `c² • 1 - P * P ≽ 0`. -/
theorem posSemidef_mul_self_le {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (hPc : ((c : ℂ) • 1 - P).PosSemidef) :
    (((c ^ 2 : ℝ) : ℂ) • 1 - P * P).PosSemidef := by
  set S : Matrix n n ℂ := CFC.sqrt P
  have hsq : S * S = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
  have hSh : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg P)).1.eq
  have hSPS : S * P * S = P * P := by rw [← hsq]; simp only [Matrix.mul_assoc]
  have h1 : ((c : ℂ) • ((c : ℂ) • (1 : Matrix n n ℂ) - P)).PosSemidef :=
    posSemidef_smul_real hPc hc
  have h2 : (S * ((c : ℂ) • (1 : Matrix n n ℂ) - P) * Sᴴ).PosSemidef :=
    hPc.mul_mul_conjTranspose_same S
  have heq : ((c : ℂ) • ((c : ℂ) • (1 : Matrix n n ℂ) - P)) +
      (S * ((c : ℂ) • (1 : Matrix n n ℂ) - P) * Sᴴ) =
      (((c ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - P * P) := by
    rw [hSh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hsq, hSPS, smul_sub, smul_smul, Complex.ofReal_pow, sq]
    abel
  exact heq ▸ h1.add h2

/-- A positive-semidefinite complex matrix has nonnegative real trace and zero imaginary trace. -/
theorem re_trace_nonneg_of_posSemidef {n : Type*} [Fintype n] {M : Matrix n n ℂ}
    (hM : M.PosSemidef) : 0 ≤ M.trace.re ∧ M.trace.im = 0 := by
  have him : M.trace.im = 0 := by
    simp only [Matrix.trace, Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h := congrArg Complex.im (hM.isHermitian.apply i i)
    simp only [Complex.star_def, Complex.conj_im] at h
    exact eq_zero_of_neg_eq h
  have hre : 0 ≤ M.trace.re := by
    simp only [Matrix.trace, Complex.re_sum]
    exact Finset.sum_nonneg fun i _ ↦
      (RCLike.nonneg_iff.1 (by simpa using hM.diag_nonneg (i := i))).1
  exact ⟨hre, him⟩

/-- The product of two positive-semidefinite complex matrices has nonnegative real trace and zero
imaginary trace. -/
theorem posSemidef_trace_mul_nonneg {n : Type*} [Fintype n]
    {U V : Matrix n n ℂ} (hU : U.PosSemidef) (hV : V.PosSemidef) :
    0 ≤ (U * V).trace.re ∧ (U * V).trace.im = 0 := by
  classical
  set S : Matrix n n ℂ := CFC.sqrt U
  have hsq : S * S = U := CFC.sqrt_mul_sqrt_self U hU.nonneg
  have hSh : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg U)).1.eq
  have htr : (U * V).trace = (S * V * Sᴴ).trace := by
    rw [← hsq, Matrix.mul_assoc S S V, Matrix.trace_mul_comm S (S * V), hSh]
  rw [htr]
  exact re_trace_nonneg_of_posSemidef (hV.mul_mul_conjTranspose_same S)

/-- If `c • 1 - U ≽ 0`, then `(Xᴴ * U * X).trace.re ≤ c * (Xᴴ * X).trace.re`. -/
theorem posSemidef_trace_conjTranspose_mul_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] {U : Matrix m m ℂ} {c : ℝ} (hU_le : ((c : ℂ) • 1 - U).PosSemidef)
    (X : Matrix m n ℂ) :
    (Xᴴ * U * X).trace.re ≤ c * (Xᴴ * X).trace.re := by
  have hsand : ((c : ℂ) • (Xᴴ * X) - Xᴴ * U * X).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul] using
      hU_le.mul_mul_conjTranspose_same (Xᴴ)
  have hre := (re_trace_nonneg_of_posSemidef hsand).1
  rw [Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, smul_eq_mul,
    Complex.re_ofReal_mul] at hre
  linarith

/-- Any positive-semidefinite complex matrix `R` satisfies `(R.trace.re : ℂ) • 1 - R ≽ 0`. -/
theorem posSemidef_le_trace_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {R : Matrix n n ℂ} (hR : R.PosSemidef) :
    ((R.trace.re : ℂ) • 1 - R).PosSemidef := by
  let U : Matrix n n ℂ := hR.isHermitian.eigenvectorUnitary
  let d : n → ℝ := hR.isHermitian.eigenvalues
  let D : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ d)
  have hUU : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.1 hR.isHermitian.eigenvectorUnitary.2
  have hspec : R = U * D * Uᴴ := by
    simpa only [U, d, D, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using
      hR.isHermitian.spectral_theorem
  have htr : R.trace.re = ∑ i : n, d i := by
    rw [hR.isHermitian.trace_eq_sum_eigenvalues]; simp [d]
  have hd_le : ∀ i, d i ≤ R.trace.re := fun i ↦ htr ▸
    Finset.single_le_sum (fun j _ ↦ hR.eigenvalues_nonneg j) (Finset.mem_univ i)
  have hdiag_psd : ((R.trace.re : ℂ) • (1 : Matrix n n ℂ) - D).PosSemidef := by
    rw [show (R.trace.re : ℂ) • (1 : Matrix n n ℂ) - D =
        Matrix.diagonal fun i ↦ ((R.trace.re - d i : ℝ) : ℂ) by
      ext i j; by_cases hij : i = j <;> simp [D, hij], Matrix.posSemidef_diagonal_iff]
    exact fun i ↦ RCLike.ofReal_nonneg.2 (sub_nonneg.2 (hd_le i))
  rw [show ((R.trace.re : ℂ) • (1 : Matrix n n ℂ) - R) =
      U * ((R.trace.re : ℂ) • (1 : Matrix n n ℂ) - D) * Uᴴ by
    rw [hspec, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hUU]]
  exact hdiag_psd.mul_mul_conjTranspose_same U

/-- Monotonicity of `(R * ·).trace.re` with respect to the Loewner order for `R ≽ 0`. -/
theorem re_trace_le_of_posSemidef_le {n : Type*} [Fintype n]
    {A B R : Matrix n n ℂ} (hAB : (B - A).PosSemidef) (hR : R.PosSemidef) :
    (R * A).trace.re ≤ (R * B).trace.re := by
  have htr := (posSemidef_trace_mul_nonneg hR hAB).1
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at htr
  linarith

/-- If `c • 1 - U ≽ 0` and `R ≽ 0`, then `(R * U).trace.re ≤ c * R.trace.re`. -/
theorem re_trace_mul_le_smul_of_posSemidef_le {n : Type*} [Fintype n] [DecidableEq n]
    {U R : Matrix n n ℂ} {c : ℝ}
    (hU : ((c : ℂ) • 1 - U).PosSemidef) (hR : R.PosSemidef) :
    (R * U).trace.re ≤ c * R.trace.re := by
  simpa only [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul] using re_trace_le_of_posSemidef_le hU hR

/-- For any two positive-semidefinite matrices `U, R`,
`(R * U).trace.re ≤ U.trace.re * R.trace.re`. -/
theorem re_trace_mul_le_mul_trace_of_posSemidef {n : Type*} [Fintype n]
    {U R : Matrix n n ℂ} (hU : U.PosSemidef) (hR : R.PosSemidef) :
    (R * U).trace.re ≤ U.trace.re * R.trace.re := by
  classical
  exact re_trace_mul_le_smul_of_posSemidef_le (posSemidef_le_trace_smul_one hU) hR

/-- If `U ≽ 0` and `c • 1 - U ≽ 0` with `0 ≤ c`, then `√(Re ⟨U y, U y⟩) ≤ c * √(Re ⟨y, y⟩)`. -/
theorem norm_mulVec_le_of_posSemidef_le {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} {c : ℝ} (hU : U.PosSemidef) (hc : 0 ≤ c)
    (hUc : ((c : ℂ) • 1 - U).PosSemidef) (y : n → ℂ) :
    Real.sqrt (star (U *ᵥ y) ⬝ᵥ (U *ᵥ y)).re ≤ c * Real.sqrt (star y ⬝ᵥ y).re := by
  have hquad : 0 ≤ (star y ⬝ᵥ ((((c ^ 2 : ℝ) : ℂ) • 1 - U * U) *ᵥ y)).re :=
    (posSemidef_mul_self_le hU hc hUc).re_dotProduct_nonneg y
  have hdot : star (U *ᵥ y) ⬝ᵥ (U *ᵥ y) = star y ⬝ᵥ ((U * U) *ᵥ y) := by
    rw [Matrix.star_mulVec U y, hU.isHermitian.eq, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, ← hdot] at hquad
  calc Real.sqrt (star (U *ᵥ y) ⬝ᵥ (U *ᵥ y)).re
      ≤ Real.sqrt (c ^ 2 * (star y ⬝ᵥ y).re) := Real.sqrt_le_sqrt (by linarith)
    _ = c * Real.sqrt (star y ⬝ᵥ y).re := by
        rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- If `R ≽ 0` and `‖X y‖₂² ≤ cX² ‖y‖₂²` for all `y` with `0 ≤ cX`, then
`‖(X * R).trace‖ ≤ cX * R.trace.re`. -/
theorem norm_trace_mul_posSemidef_le {n : Type*} [Fintype n]
    {X R : Matrix n n ℂ} {cX : ℝ} (hcX : 0 ≤ cX) (hR : R.PosSemidef)
    (hX_vec : ∀ y : n → ℂ, (star (X *ᵥ y) ⬝ᵥ (X *ᵥ y)).re ≤ cX ^ 2 * (star y ⬝ᵥ y).re) :
    ‖(X * R).trace‖ ≤ cX * R.trace.re := by
  classical
  let U : Matrix n n ℂ := hR.isHermitian.eigenvectorUnitary
  let d : n → ℝ := hR.isHermitian.eigenvalues
  let D : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ d)
  have hU_mul : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Unitary.star_mul_self_of_mem hR.isHermitian.eigenvectorUnitary.2
  have hspec : R = U * D * Uᴴ := by
    simpa only [U, d, D, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using
      hR.isHermitian.spectral_theorem
  have htr_R : R.trace.re = ∑ i : n, d i := by
    rw [hR.isHermitian.trace_eq_sum_eigenvalues]; simp [d]
  have htr_XR : (X * R).trace = ∑ i : n, d i • (Uᴴ * X * U) i i := by
    rw [show (X * R).trace = ((Uᴴ * X * U) * D).trace by
      rw [hspec, show X * (U * D * Uᴴ) = (X * U * D) * Uᴴ by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_diagonal, D, Function.comp_apply, Complex.real_smul]
    exact mul_comm _ _
  have hcol_norm (i : n) : (star (fun k ↦ U k i) ⬝ᵥ fun k ↦ U k i).re = 1 := by
    have hdiag := congrArg (fun M : Matrix n n ℂ ↦ M i i) hU_mul
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hdiag
    have hdot : star (fun k ↦ U k i) ⬝ᵥ (fun k ↦ U k i) = (1 : ℂ) := by
      simpa only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm] using hdiag
    rw [hdot, Complex.one_re]
  have hentry (i : n) : ‖(Uᴴ * X * U) i i‖ ≤ cX := by
    let u_i : n → ℂ := fun k ↦ U k i
    have hval : (Uᴴ * X * U) i i = star u_i ⬝ᵥ (X *ᵥ u_i) := by
      simp only [u_i, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    have hnorm_eq (w : n → ℂ) : ‖WithLp.toLp 2 w‖ = Real.sqrt (star w ⬝ᵥ w).re := by
      rw [EuclideanSpace.norm_eq]
      simp only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm ((starRingEnd ℂ) _),
        Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, Complex.re_sum]
    have hnorm_Xu : ‖WithLp.toLp 2 (X *ᵥ u_i)‖ ≤ cX := by
      rw [hnorm_eq]
      have hle : (star (X *ᵥ u_i) ⬝ᵥ (X *ᵥ u_i)).re ≤ cX ^ 2 := by
        have h := hX_vec u_i; dsimp only [u_i] at h; rwa [hcol_norm i, mul_one] at h
      exact Real.sqrt_le_iff.2 ⟨hcX, hle⟩
    have hnorm_u : ‖WithLp.toLp 2 u_i‖ = 1 := by
      rw [hnorm_eq]; dsimp only [u_i]; rw [hcol_norm i, Real.sqrt_one]
    rw [hval, ← (EuclideanSpace.inner_eq_star_dotProduct
      (WithLp.toLp 2 u_i) (WithLp.toLp 2 (X *ᵥ u_i))).trans (dotProduct_comm _ _)]
    calc ‖inner ℂ (WithLp.toLp 2 u_i) (WithLp.toLp 2 (X *ᵥ u_i))‖
        = ‖inner ℂ (WithLp.toLp 2 (X *ᵥ u_i)) (WithLp.toLp 2 u_i)‖ := norm_inner_symm _ _
      _ ≤ ‖WithLp.toLp 2 (X *ᵥ u_i)‖ * ‖WithLp.toLp 2 u_i‖ :=
          norm_inner_le_norm (𝕜 := ℂ) _ _
      _ ≤ cX * 1 := mul_le_mul hnorm_Xu hnorm_u.le (norm_nonneg _) hcX
      _ = cX := mul_one cX
  rw [htr_XR, htr_R, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Complex.real_smul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (hR.eigenvalues_nonneg i), mul_comm]
  exact mul_le_mul_of_nonneg_right (hentry i) (hR.eigenvalues_nonneg i)

/-! ### 2. Rank-1 covariance, deterministic-equivalent matrix, and resolvents -/

/-- Rank-1 correlation covariance matrix `FR * diag(ωCol) * FRᴴ` for receive eigenbasis/channel
matrix `FR` and power-coupling column vector `ωCol`. -/
def rank1Cov {L N : ℕ} (FR : Matrix (Fin L) (Fin N) ℂ) (ωCol : Fin N → ℝ) :
    Matrix (Fin L) (Fin L) ℂ :=
  FR * Matrix.diagonal (fun i ↦ (ωCol i : ℂ)) * FRᴴ

/-- Definitional unfolding lemma for `InformationTheory.rank1Cov`. -/
theorem rank1Cov_def {L N : ℕ} (FR : Matrix (Fin L) (Fin N) ℂ) (ωCol : Fin N → ℝ) :
    rank1Cov FR ωCol = FR * Matrix.diagonal (fun i ↦ (ωCol i : ℂ)) * FRᴴ := rfl

/-- Evaluating `rank1Cov` at zero coupling weights gives the zero matrix. -/
@[simp]
theorem rank1Cov_zero {L N : ℕ} (FR : Matrix (Fin L) (Fin N) ℂ) :
    rank1Cov FR (0 : Fin N → ℝ) = 0 := by
  simp [rank1Cov_def]

/-- Evaluating `rank1Cov` at the zero matrix gives the zero matrix. -/
@[simp]
theorem rank1Cov_zero_left {L N : ℕ} (ωCol : Fin N → ℝ) :
    rank1Cov (0 : Matrix (Fin L) (Fin N) ℂ) ωCol = 0 := by
  simp [rank1Cov_def]

/-- Entrywise formula for `InformationTheory.rank1Cov`. -/
@[simp]
theorem rank1Cov_apply {L N : ℕ} (FR : Matrix (Fin L) (Fin N) ℂ) (ωCol : Fin N → ℝ)
    (i j : Fin L) :
    rank1Cov FR ωCol i j = ∑ k : Fin N, (ωCol k : ℂ) * FR i k * starRingEnd ℂ (FR j k) := by
  simp only [rank1Cov_def, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    Complex.star_def, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- `rank1Cov FR ωCol` is positive semidefinite whenever `ωCol` is componentwise nonnegative. -/
theorem rank1Cov_posSemidef {L N : ℕ} (FR : Matrix (Fin L) (Fin N) ℂ) {ωCol : Fin N → ℝ}
    (hω : ∀ i, 0 ≤ ωCol i) : (rank1Cov FR ωCol).PosSemidef :=
  (Matrix.posSemidef_diagonal_iff.2 fun i ↦
    RCLike.ofReal_nonneg.2 (hω i)).mul_mul_conjTranspose_same FR

/-- `rank1Cov FR (fun i ↦ σ i ^ 2)` factors as `A * Aᴴ` for `A = FR * diag(σ)`. -/
theorem rank1Cov_eq_mul_conjTranspose {L N : ℕ} (FR : Matrix (Fin L) (Fin N) ℂ) (σ : Fin N → ℝ) :
    rank1Cov FR (fun i ↦ σ i ^ 2) =
      (FR * Matrix.diagonal fun i ↦ (σ i : ℂ)) *
        (FR * Matrix.diagonal fun i ↦ (σ i : ℂ))ᴴ := by
  have hDh : (Matrix.diagonal fun i ↦ (σ i : ℂ))ᴴ = Matrix.diagonal fun i ↦ (σ i : ℂ) := by
    ext i j
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hdiag : (Matrix.diagonal fun i ↦ (σ i : ℂ)) * (Matrix.diagonal fun i ↦ (σ i : ℂ)) =
      Matrix.diagonal fun i ↦ ((σ i ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i; push_cast; ring
  calc rank1Cov FR (fun i ↦ σ i ^ 2)
      = FR * (Matrix.diagonal (fun i ↦ (σ i : ℂ)) *
          Matrix.diagonal (fun i ↦ (σ i : ℂ))) * FRᴴ := by rw [rank1Cov_def, hdiag]
    _ = (FR * Matrix.diagonal fun i ↦ (σ i : ℂ)) *
          (FR * Matrix.diagonal fun i ↦ (σ i : ℂ))ᴴ := by
        rw [Matrix.conjTranspose_mul, hDh]; simp only [Matrix.mul_assoc]

/-- When `U` is unitary and `ωCol i ≤ c` for all `i`, `rank1Cov U ωCol` satisfies
`c • 1 - rank1Cov U ωCol ≽ 0`. -/
theorem rank1Cov_le_smul_one {L : ℕ} {U : Matrix (Fin L) (Fin L) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin L) ℂ) {ωCol : Fin L → ℝ} {c : ℝ}
    (hω : ∀ i, ωCol i ≤ c) :
    ((c : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) - rank1Cov U ωCol).PosSemidef := by
  have hUU : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.1 hU
  have hdiag : (Matrix.diagonal fun i ↦ ((c - ωCol i : ℝ) : ℂ)).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.2 fun i ↦ RCLike.ofReal_nonneg.2 (sub_nonneg.2 (hω i))
  have heq : (c : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) - rank1Cov U ωCol =
      U * (Matrix.diagonal fun i ↦ ((c - ωCol i : ℝ) : ℂ)) * Uᴴ := by
    have hdiag_eq : (Matrix.diagonal fun i ↦ ((c - ωCol i : ℝ) : ℂ)) =
        (c : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) - Matrix.diagonal fun i ↦ (ωCol i : ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hUU, rank1Cov_def]
  exact heq ▸ hdiag.mul_mul_conjTranspose_same U

/-- Deterministic-equivalent matrix `Ψ_t(e) = t • 1 + ∑ a, (p a / (1 + p a * e a)) • R a`. -/
def rank1Psi {L : ℕ} {α : Type*} [Fintype α] (t : ℝ)
    (R : α → Matrix (Fin L) (Fin L) ℂ) (p e : α → ℝ) : Matrix (Fin L) (Fin L) ℂ :=
  (t : ℂ) • 1 + ∑ a, ((p a / (1 + p a * e a) : ℝ) : ℂ) • R a

/-- Definitional unfolding lemma for `InformationTheory.rank1Psi`. -/
theorem rank1Psi_def {L : ℕ} {α : Type*} [Fintype α] (t : ℝ)
    (R : α → Matrix (Fin L) (Fin L) ℂ) (p e : α → ℝ) :
    rank1Psi t R p e = (t : ℂ) • 1 + ∑ a, ((p a / (1 + p a * e a) : ℝ) : ℂ) • R a := rfl

/-- Evaluating `rank1Psi` at zero power vector `p = 0` gives `(t : ℂ) • 1`. -/
@[simp]
theorem rank1Psi_zero {L : ℕ} {α : Type*} [Fintype α] (t : ℝ)
    (R : α → Matrix (Fin L) (Fin L) ℂ) (e : α → ℝ) :
    rank1Psi t R (0 : α → ℝ) e = (t : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) := by
  simp [rank1Psi_def]

/-- Evaluating `rank1Psi` at zero covariance family `R = 0` gives `(t : ℂ) • 1`. -/
@[simp]
theorem rank1Psi_zero_cov {L : ℕ} {α : Type*} [Fintype α] (t : ℝ) (p e : α → ℝ) :
    rank1Psi t (0 : α → Matrix (Fin L) (Fin L) ℂ) p e =
      (t : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) := by
  simp [rank1Psi_def]

/-- For nonnegative `R`, `p`, and `e`, `rank1Psi t R p e - (t : ℂ) • 1` is positive semidefinite. -/
theorem rank1Psi_sub_smul_one_posSemidef {L : ℕ} {α : Type*} [Fintype α]
    (t : ℝ) {R : α → Matrix (Fin L) (Fin L) ℂ} (hR : ∀ a, (R a).PosSemidef)
    {p e : α → ℝ} (hp : ∀ a, 0 ≤ p a) (he : ∀ a, 0 ≤ e a) :
    (rank1Psi t R p e - (t : ℂ) • 1).PosSemidef := by
  rw [rank1Psi_def, add_sub_cancel_left]
  exact Matrix.posSemidef_sum Finset.univ fun a _ ↦
    posSemidef_smul_real (hR a) (div_nonneg (hp a) (by nlinarith [hp a, he a]))

/-- For `t > 0` and nonnegative `R`, `p`, and `e`, `rank1Psi t R p e` is positive definite. -/
theorem rank1Psi_posDef {L : ℕ} {α : Type*} [Fintype α]
    {t : ℝ} (ht : 0 < t) {R : α → Matrix (Fin L) (Fin L) ℂ} (hR : ∀ a, (R a).PosSemidef)
    {p e : α → ℝ} (hp : ∀ a, 0 ≤ p a) (he : ∀ a, 0 ≤ e a) :
    (rank1Psi t R p e).PosDef := by
  have ht1 : ((t : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (RCLike.ofReal_pos.2 ht)
  rw [show rank1Psi t R p e = (t : ℂ) • 1 + (rank1Psi t R p e - (t : ℂ) • 1) by abel]
  exact ht1.add_posSemidef (rank1Psi_sub_smul_one_posSemidef t hR hp he)

/-- For `t > 0` and nonnegative `R`, `p`, and `e`, `t⁻¹ • 1 - (rank1Psi t R p e)⁻¹ ≽ 0`. -/
theorem rank1Psi_inv_le_smul_one {L : ℕ} {α : Type*} [Fintype α]
    {t : ℝ} (ht : 0 < t) {R : α → Matrix (Fin L) (Fin L) ℂ} (hR : ∀ a, (R a).PosSemidef)
    {p e : α → ℝ} (hp : ∀ a, 0 ≤ p a) (he : ∀ a, 0 ≤ e a) :
    (((t⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) - (rank1Psi t R p e)⁻¹).PosSemidef :=
  posSemidef_sub_smul_one_of_inv_le (rank1Psi_posDef ht hR hp he) ht
    (rank1Psi_sub_smul_one_posSemidef t hR hp he)

/-- Full rank-1 resolvent `((t : ℂ) • 1 + ∑ a, p a • (A a *ᵥ h a) (A a *ᵥ h a)ᴴ)⁻¹`. -/
def rank1Resolvent {L N : ℕ} {α : Type*} [Fintype α] (t : ℝ)
    (A : α → Matrix (Fin L) (Fin N) ℂ) (p : α → ℝ) (h : α → Fin N → ℂ) :
    Matrix (Fin L) (Fin L) ℂ :=
  ((t : ℂ) • 1 + ∑ a, (p a : ℂ) • Matrix.vecMulVec (A a *ᵥ h a) (star (A a *ᵥ h a)))⁻¹

/-- Definitional unfolding lemma for `InformationTheory.rank1Resolvent`. -/
theorem rank1Resolvent_def {L N : ℕ} {α : Type*} [Fintype α] (t : ℝ)
    (A : α → Matrix (Fin L) (Fin N) ℂ) (p : α → ℝ) (h : α → Fin N → ℂ) :
    rank1Resolvent t A p h =
      ((t : ℂ) • 1 + ∑ a, (p a : ℂ) • Matrix.vecMulVec (A a *ᵥ h a) (star (A a *ᵥ h a)))⁻¹ :=
  rfl

/-- Evaluating `rank1Resolvent` at zero power vector `p = 0` gives `((t : ℂ) • 1)⁻¹`. -/
@[simp]
theorem rank1Resolvent_zero {L N : ℕ} {α : Type*} [Fintype α] (t : ℝ)
    (A : α → Matrix (Fin L) (Fin N) ℂ) (h : α → Fin N → ℂ) :
    rank1Resolvent t A (0 : α → ℝ) h = ((t : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))⁻¹ := by
  simp [rank1Resolvent_def]

/-- Evaluating `rank1Resolvent` at zero vector family `h = 0` gives `((t : ℂ) • 1)⁻¹`. -/
@[simp]
theorem rank1Resolvent_zero_vec {L N : ℕ} {α : Type*} [Fintype α] (t : ℝ)
    (A : α → Matrix (Fin L) (Fin N) ℂ) (p : α → ℝ) :
    rank1Resolvent t A p (0 : α → Fin N → ℂ) =
      ((t : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))⁻¹ := by
  simp [rank1Resolvent_def]

/-- Leave-one-out rank-1 resolvent omitting index `b`. -/
def rank1ResolventWithout {L N : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (t : ℝ)
    (A : α → Matrix (Fin L) (Fin N) ℂ) (p : α → ℝ) (h : α → Fin N → ℂ) (b : α) :
    Matrix (Fin L) (Fin L) ℂ :=
  ((t : ℂ) • 1 + ∑ a ∈ Finset.univ.erase b,
    (p a : ℂ) • Matrix.vecMulVec (A a *ᵥ h a) (star (A a *ᵥ h a)))⁻¹

/-- Definitional unfolding lemma for `InformationTheory.rank1ResolventWithout`. -/
theorem rank1ResolventWithout_def {L N : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (t : ℝ)
    (A : α → Matrix (Fin L) (Fin N) ℂ) (p : α → ℝ) (h : α → Fin N → ℂ) (b : α) :
    rank1ResolventWithout t A p h b =
      ((t : ℂ) • 1 + ∑ a ∈ Finset.univ.erase b,
        (p a : ℂ) • Matrix.vecMulVec (A a *ᵥ h a) (star (A a *ᵥ h a)))⁻¹ :=
  rfl

/-- Evaluating `rank1ResolventWithout` at zero power vector `p = 0` gives `((t : ℂ) • 1)⁻¹`. -/
@[simp]
theorem rank1ResolventWithout_zero {L N : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (t : ℝ)
    (A : α → Matrix (Fin L) (Fin N) ℂ) (h : α → Fin N → ℂ) (b : α) :
    rank1ResolventWithout t A (0 : α → ℝ) h b =
      ((t : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))⁻¹ := by
  simp [rank1ResolventWithout_def]

/-- Evaluating `rank1ResolventWithout` at zero vector family `h = 0` gives `((t : ℂ) • 1)⁻¹`. -/
@[simp]
theorem rank1ResolventWithout_zero_vec {L N : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (t : ℝ)
    (A : α → Matrix (Fin L) (Fin N) ℂ) (p : α → ℝ) (b : α) :
    rank1ResolventWithout t A p (0 : α → Fin N → ℂ) b =
      ((t : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))⁻¹ := by
  simp [rank1ResolventWithout_def]

/-- Refreshing coordinate `b` of `h` leaves `rank1ResolventWithout t A p h b` unchanged. -/
@[simp]
theorem rank1ResolventWithout_update_eq {L N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (t : ℝ) (A : α → Matrix (Fin L) (Fin N) ℂ) (p : α → ℝ) (h : α → Fin N → ℂ) (b : α)
    (z : Fin N → ℂ) :
    rank1ResolventWithout t A p (Function.update h b z) b = rank1ResolventWithout t A p h b := by
  simp only [rank1ResolventWithout_def]
  congr 2
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]

/-- For `t > 0` and `p ≥ 0`, any partial Gram sum `(t : ℂ) • 1 + ∑ a ∈ s, p a • v_a v_aᴴ` is
positive definite. -/
theorem rank1Gram_posDef {L N : ℕ} {α : Type*} {t : ℝ} (ht : 0 < t)
    (A : α → Matrix (Fin L) (Fin N) ℂ) {p : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    (h : α → Fin N → ℂ) (s : Finset α) :
    ((t : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) +
      ∑ a ∈ s, (p a : ℂ) • Matrix.vecMulVec (A a *ᵥ h a) (star (A a *ᵥ h a))).PosDef :=
  (Matrix.PosDef.one.smul (RCLike.ofReal_pos.2 ht)).add_posSemidef <|
    Matrix.posSemidef_sum s fun a _ ↦
      posSemidef_smul_real (Matrix.posSemidef_vecMulVec_self_star (A a *ᵥ h a)) (hp a)

/-- For `t > 0` and `p ≥ 0`, `rank1Resolvent t A p h` is positive definite. -/
theorem rank1Resolvent_posDef {L N : ℕ} {α : Type*} [Fintype α] {t : ℝ} (ht : 0 < t)
    (A : α → Matrix (Fin L) (Fin N) ℂ) {p : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    (h : α → Fin N → ℂ) : (rank1Resolvent t A p h).PosDef :=
  (rank1Gram_posDef ht A hp h Finset.univ).inv

/-- For `t > 0` and `p ≥ 0`, `rank1ResolventWithout t A p h b` is positive definite. -/
theorem rank1ResolventWithout_posDef {L N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {t : ℝ} (ht : 0 < t) (A : α → Matrix (Fin L) (Fin N) ℂ) {p : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    (h : α → Fin N → ℂ) (b : α) : (rank1ResolventWithout t A p h b).PosDef :=
  (rank1Gram_posDef ht A hp h (Finset.univ.erase b)).inv

private lemma rank1Gram_sub_smul_one_posSemidef {L N : ℕ} {α : Type*} (t : ℝ)
    (A : α → Matrix (Fin L) (Fin N) ℂ) {p : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    (h : α → Fin N → ℂ) (s : Finset α) :
    (((t : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) +
      ∑ a ∈ s, (p a : ℂ) • Matrix.vecMulVec (A a *ᵥ h a) (star (A a *ᵥ h a))) -
      (t : ℂ) • 1).PosSemidef := by
  rw [add_sub_cancel_left]
  exact Matrix.posSemidef_sum s fun a _ ↦
    posSemidef_smul_real (Matrix.posSemidef_vecMulVec_self_star (A a *ᵥ h a)) (hp a)

/-- For `t > 0` and `p ≥ 0`, `t⁻¹ • 1 - rank1Resolvent t A p h` is positive semidefinite. -/
theorem rank1Resolvent_le_smul_one {L N : ℕ} {α : Type*} [Fintype α]
    {t : ℝ} (ht : 0 < t) (A : α → Matrix (Fin L) (Fin N) ℂ) {p : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    (h : α → Fin N → ℂ) :
    (((t⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) - rank1Resolvent t A p h).PosSemidef :=
  posSemidef_sub_smul_one_of_inv_le (rank1Gram_posDef ht A hp h Finset.univ) ht
    (rank1Gram_sub_smul_one_posSemidef t A hp h Finset.univ)

/-- For `t > 0` and `p ≥ 0`, `t⁻¹ • 1 - rank1ResolventWithout t A p h b` is positive
semidefinite. -/
theorem rank1ResolventWithout_le_smul_one {L N : ℕ} {α : Type*} [Fintype α]
    [DecidableEq α] {t : ℝ} (ht : 0 < t) (A : α → Matrix (Fin L) (Fin N) ℂ)
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (h : α → Fin N → ℂ) (b : α) :
    (((t⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) -
      rank1ResolventWithout t A p h b).PosSemidef :=
  posSemidef_sub_smul_one_of_inv_le (rank1Gram_posDef ht A hp h (Finset.univ.erase b)) ht
    (rank1Gram_sub_smul_one_posSemidef t A hp h (Finset.univ.erase b))

/-- Continuity of the partial Gram matrix map
`h ↦ (t : ℂ) • 1 + ∑ a ∈ s, p a • (A a *ᵥ h a) (A a *ᵥ h a)ᴴ`. -/
theorem continuous_rank1Gram {L N : ℕ} {α : Type*} (t : ℝ)
    (A : α → Matrix (Fin L) (Fin N) ℂ) (p : α → ℝ) (s : Finset α) :
    Continuous (fun h : α → Fin N → ℂ ↦ (t : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) +
      ∑ a ∈ s, (p a : ℂ) • Matrix.vecMulVec (A a *ᵥ h a) (star (A a *ᵥ h a))) := by
  classical
  refine continuous_const.add ?_
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      refine Continuous.add ((?_ : Continuous fun x : α → Fin N → ℂ ↦
        Matrix.vecMulVec (A a *ᵥ x a) (star (A a *ᵥ x a))).const_smul (p a : ℂ)) ih
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      simp only [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mulVec, dotProduct]
      fun_prop

/-- For `t > 0` and `p ≥ 0`, `h ↦ rank1Resolvent t A p h` is continuous. -/
theorem continuous_rank1Resolvent {L N : ℕ} {α : Type*} [Fintype α] {t : ℝ}
    (ht : 0 < t) (A : α → Matrix (Fin L) (Fin N) ℂ) {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) :
    Continuous (rank1Resolvent t A p) :=
  continuous_iff_continuousAt.2 fun h ↦
    (continuous_rank1Gram t A p Finset.univ).continuousAt.matrix_inv
      (rank1Gram_posDef ht A hp h Finset.univ).det_pos.ne'

/-- For `t > 0` and `p ≥ 0`, `h ↦ rank1ResolventWithout t A p h b` is continuous. -/
theorem continuous_rank1ResolventWithout {L N : ℕ} {α : Type*} [Fintype α]
    [DecidableEq α] {t : ℝ} (ht : 0 < t) (A : α → Matrix (Fin L) (Fin N) ℂ)
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (b : α) :
    Continuous (fun h ↦ rank1ResolventWithout t A p h b) :=
  continuous_iff_continuousAt.2 fun h ↦
    (continuous_rank1Gram t A p (Finset.univ.erase b)).continuousAt.matrix_inv
      (rank1Gram_posDef ht A hp h (Finset.univ.erase b)).det_pos.ne'

/-! ### 3. Deterministic rank-1 Sherman–Morrison, trace bounds, and resolvent identities -/

private lemma mul_inv_eq_one_of_posDef {L : ℕ} {A : Matrix (Fin L) (Fin L) ℂ}
    (hA : A.PosDef) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)

private lemma inv_mul_eq_one_of_posDef {L : ℕ} {A : Matrix (Fin L) (Fin L) ℂ}
    (hA : A.PosDef) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)

private lemma mulVec_vecMulVec_eq {n : Type*} [Fintype n] (u v w : n → ℂ) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Trace identity `(M * vecMulVec u v).trace = v ⬝ᵥ (M *ᵥ u)`. -/
theorem trace_mul_vecMulVec_eq {n : Type*} [Fintype n] (M : Matrix n n ℂ) (u v : n → ℂ) :
    (M * Matrix.vecMulVec u v).trace = v ⬝ᵥ (M *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem inv_smul_one_add {L : ℕ} {t : ℝ} (ht : t ≠ 0)
    {M : Matrix (Fin L) (Fin L) ℂ} (hM : M.PosSemidef) :
    ((t : ℂ) • ((1 : Matrix (Fin L) (Fin L) ℂ) + M))⁻¹ =
      ((t⁻¹ : ℝ) : ℂ) • ((1 : Matrix (Fin L) (Fin L) ℂ) + M)⁻¹ := by
  have : Invertible (t : ℂ) := invertibleOfNonzero (Complex.ofReal_ne_zero.2 ht)
  have hdet : IsUnit ((1 : Matrix (Fin L) (Fin L) ℂ) + M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.PosDef.one.add_posSemidef hM).isUnit
  rw [Matrix.inv_smul ((1 : Matrix (Fin L) (Fin L) ℂ) + M) (t : ℂ) hdet, invOf_eq_inv,
    Complex.ofReal_inv]

/-- Exact outer-product Sherman–Morrison difference:
`rank1ResolventWithout t A p h b - rank1Resolvent t A p h = vecMulVec z (star z)`
with
`z = √(p b / (1 + p b * Re ((A b *ᵥ h b)ᴴ B_{-b} (A b *ᵥ h b)))) • (B_{-b} *ᵥ (A b *ᵥ h b))`. -/
theorem rank1ResolventWithout_sub_rank1Resolvent_eq {L N : ℕ} {α : Type*} [Fintype α]
    [DecidableEq α] {t : ℝ} (ht : 0 < t) (A : α → Matrix (Fin L) (Fin N) ℂ)
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (h : α → Fin N → ℂ) (b : α) :
    let Bw : Matrix (Fin L) (Fin L) ℂ := rank1ResolventWithout t A p h b
    let v : Fin L → ℂ := A b *ᵥ h b
    let q : ℝ := (star v ⬝ᵥ (Bw *ᵥ v)).re
    let z : Fin L → ℂ := ((Real.sqrt (p b / (1 + p b * q)) : ℝ) : ℂ) • (Bw *ᵥ v)
    Bw - rank1Resolvent t A p h = Matrix.vecMulVec z (star z) := by
  intro Bw v q z
  set S_wo : Matrix (Fin L) (Fin L) ℂ :=
    ∑ a ∈ Finset.univ.erase b, (p a : ℂ) • Matrix.vecMulVec (A a *ᵥ h a) (star (A a *ᵥ h a))
  have hS_wo : S_wo.PosSemidef :=
    Matrix.posSemidef_sum (Finset.univ.erase b) fun a _ ↦
      posSemidef_smul_real (Matrix.posSemidef_vecMulVec_self_star (A a *ᵥ h a)) (hp a)
  set M : Matrix (Fin L) (Fin L) ℂ := ((t⁻¹ : ℝ) : ℂ) • S_wo
  have hM : M.PosSemidef := posSemidef_smul_real hS_wo (inv_nonneg.2 ht.le)
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have hBw_inv : Bw = ((t⁻¹ : ℝ) : ℂ) • ((1 : Matrix (Fin L) (Fin L) ℂ) + M)⁻¹ := by
    have hmul : (t : ℂ) • ((1 : Matrix (Fin L) (Fin L) ℂ) + M) = (t : ℂ) • 1 + S_wo := by
      rw [smul_add, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ ht_ne, one_smul]
    dsimp only [Bw]
    rw [rank1ResolventWithout_def, ← hmul, inv_smul_one_add ht.ne' hM]
  set σ : ℝ := Real.sqrt (p b / t)
  set vtilde : Fin L → ℂ := (σ : ℂ) • v
  have hsq : σ * σ = p b / t := Real.mul_self_sqrt (div_nonneg (hp b) ht.le)
  have hvtilde : Matrix.vecMulVec vtilde (star vtilde) =
      ((t⁻¹ : ℝ) : ℂ) • ((p b : ℂ) • Matrix.vecMulVec v (star v)) := by
    ext i j
    simp only [vtilde, Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul,
      Matrix.smul_apply, star_mul, Complex.star_def, Complex.conj_ofReal]
    rw [show (σ : ℂ) * v i * ((starRingEnd ℂ) (v j) * (σ : ℂ)) =
        ((σ * σ : ℝ) : ℂ) * (v i * (starRingEnd ℂ) (v j)) by push_cast; ring, hsq]
    simp only [Complex.ofReal_div, Complex.ofReal_inv]; ring
  have hB_inv : rank1Resolvent t A p h =
      ((t⁻¹ : ℝ) : ℂ) • ((1 : Matrix (Fin L) (Fin L) ℂ) +
        (M + Matrix.vecMulVec vtilde (star vtilde)))⁻¹ := by
    have hsum : (∑ a : α, (p a : ℂ) • Matrix.vecMulVec (A a *ᵥ h a) (star (A a *ᵥ h a))) =
        (p b : ℂ) • Matrix.vecMulVec v (star v) + S_wo :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)).symm
    have hmul : (t : ℂ) • ((1 : Matrix (Fin L) (Fin L) ℂ) +
        (M + Matrix.vecMulVec vtilde (star vtilde))) =
        (t : ℂ) • 1 + ∑ a : α, (p a : ℂ) • Matrix.vecMulVec (A a *ᵥ h a) (star (A a *ᵥ h a)) := by
      dsimp only [M]
      rw [hsum, smul_add, smul_add, hvtilde, smul_smul, smul_smul, Complex.ofReal_inv,
        mul_inv_cancel₀ ht_ne, one_smul, one_smul]
      abel
    rw [rank1Resolvent_def, ← hmul,
      inv_smul_one_add ht.ne' (hM.add (Matrix.posSemidef_vecMulVec_self_star vtilde))]
  have hsm := hM.inv_one_add_add_vecMulVec_eq vtilde
  have hquad : (star vtilde ⬝ᵥ ((1 + M)⁻¹ *ᵥ vtilde)).re = p b * q := by
    have h1 : star vtilde ⬝ᵥ ((1 + M)⁻¹ *ᵥ vtilde) = (p b : ℂ) * (star v ⬝ᵥ (Bw *ᵥ v)) := by
      rw [hBw_inv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      simp only [vtilde, star_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mulVec_smul,
        smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [show (σ : ℂ) * ((σ : ℂ) * (star v ⬝ᵥ ((1 + M)⁻¹ *ᵥ v))) =
          ((σ * σ : ℝ) : ℂ) * (star v ⬝ᵥ ((1 + M)⁻¹ *ᵥ v)) by push_cast; ring, hsq]
      simp only [Complex.ofReal_div, Complex.ofReal_inv]; ring
    rw [h1, Complex.re_ofReal_mul]
  rw [hB_inv, hsm, smul_sub, ← hBw_inv, sub_sub_cancel, hquad]
  set αs : ℝ := 1 + p b * q
  have hq_nonneg : 0 ≤ q :=
    (rank1ResolventWithout_posDef ht A hp h b).posSemidef.re_dotProduct_nonneg v
  have hαs_pos : 0 < αs := by dsimp only [αs]; nlinarith [hp b]
  have hscale : Real.sqrt (t⁻¹) * Real.sqrt αs⁻¹ * σ * t = Real.sqrt (p b / αs) := by
    have hst : Real.sqrt (t⁻¹) * t = Real.sqrt t := by
      rw [show Real.sqrt (t⁻¹) * t = Real.sqrt (t⁻¹) * Real.sqrt (t * t) by
          rw [Real.sqrt_mul_self ht.le],
        ← Real.sqrt_mul (inv_nonneg.2 ht.le) (t * t), ← mul_assoc, inv_mul_cancel₀ ht.ne',
        one_mul]
    have hstp : Real.sqrt t * σ = Real.sqrt (p b) := by
      rw [← Real.sqrt_mul ht.le, mul_div_cancel₀ (p b) ht.ne']
    rw [show Real.sqrt (t⁻¹) * Real.sqrt αs⁻¹ * σ * t =
        Real.sqrt αs⁻¹ * ((Real.sqrt (t⁻¹) * t) * σ) by ring, hst, hstp,
      ← Real.sqrt_mul (inv_nonneg.2 hαs_pos.le), inv_mul_eq_div]
  set s_a := ((Real.sqrt αs⁻¹ : ℝ) : ℂ)
  set s_t := ((Real.sqrt (t⁻¹) : ℝ) : ℂ)
  set sc := ((Real.sqrt (p b / αs) : ℝ) : ℂ)
  set w := Bw *ᵥ v
  have hw_eq : (1 + M)⁻¹ *ᵥ v = (t : ℂ) • w := by
    dsimp only [w]
    rw [hBw_inv, Matrix.smul_mulVec, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ ht_ne,
      one_smul]
  have hst_sq : s_t * s_t = ((t⁻¹ : ℝ) : ℂ) := by
    dsimp only [s_t]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (inv_nonneg.2 ht.le)]
  have hprod : s_t * s_a * (σ : ℂ) * (t : ℂ) = sc := by
    dsimp only [s_t, s_a, sc]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hscale]
  have hvi (k : Fin L) : ((1 + M)⁻¹ *ᵥ vtilde) k = (σ : ℂ) * (t : ℂ) * w k := by
    rw [Matrix.mulVec_smul, hw_eq]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hsa_re : (starRingEnd ℂ) s_a = s_a := Complex.conj_ofReal _
  ext i j
  simp only [z, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply,
    smul_eq_mul, star_smul]
  rw [hvi i, hvi j]
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal, hsa_re]
  rw [← hst_sq]
  calc (s_t * s_t) * (s_a * ((σ : ℂ) * (t : ℂ) * w i) *
        (s_a * ((starRingEnd ℂ) (w j) * ((t : ℂ) * (σ : ℂ)))))
      = (s_t * s_a * (σ : ℂ) * (t : ℂ) * w i) *
          ((s_t * s_a * (σ : ℂ) * (t : ℂ)) * (starRingEnd ℂ) (w j)) := by ring
    _ = sc * w i * (sc * (starRingEnd ℂ) (w j)) := by rw [hprod]

/-- Exact Sherman–Morrison rank-1 vector identity:
`rank1Resolvent t A p h *ᵥ (A b *ᵥ h b) =
  ((1 + p b * Re ((A b *ᵥ h b)ᴴ B_{-b} (A b *ᵥ h b)))⁻¹) • (B_{-b} *ᵥ (A b *ᵥ h b))`. -/
theorem rank1Resolvent_mulVec_eq {L N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {t : ℝ} (ht : 0 < t) (A : α → Matrix (Fin L) (Fin N) ℂ) {p : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    (h : α → Fin N → ℂ) (b : α) :
    rank1Resolvent t A p h *ᵥ (A b *ᵥ h b) =
      ((1 + p b * (star (A b *ᵥ h b) ⬝ᵥ
        (rank1ResolventWithout t A p h b *ᵥ (A b *ᵥ h b))).re : ℝ) : ℂ)⁻¹ •
        (rank1ResolventWithout t A p h b *ᵥ (A b *ᵥ h b)) := by
  set Bw := rank1ResolventWithout t A p h b
  set v := A b *ᵥ h b
  set q := (star v ⬝ᵥ (Bw *ᵥ v)).re
  set s := Real.sqrt (p b / (1 + p b * q))
  set z : Fin L → ℂ := (s : ℂ) • (Bw *ᵥ v)
  have hdiff := rank1ResolventWithout_sub_rank1Resolvent_eq ht A hp h b
  change Bw - rank1Resolvent t A p h = Matrix.vecMulVec z (star z) at hdiff
  have hB : rank1Resolvent t A p h = Bw - Matrix.vecMulVec z (star z) := by rw [← hdiff]; abel
  rw [hB, Matrix.sub_mulVec, mulVec_vecMulVec_eq]
  have hBw_herm : Bwᴴ = Bw := (rank1ResolventWithout_posDef ht A hp h b).isHermitian.eq
  have hherm : star (Bw *ᵥ v) ⬝ᵥ v = star v ⬝ᵥ (Bw *ᵥ v) := by
    rw [Matrix.star_mulVec Bw v, hBw_herm, Matrix.dotProduct_mulVec (star v) Bw v]
  have hreal : star (star v ⬝ᵥ (Bw *ᵥ v)) = star v ⬝ᵥ (Bw *ᵥ v) := by
    have h1 := congrArg star (Matrix.star_dotProduct v (Bw *ᵥ v))
    rwa [star_star, hherm] at h1
  have hq_eq : (q : ℂ) = star (Bw *ᵥ v) ⬝ᵥ v :=
    ((Complex.conj_eq_iff_re).mp hreal).trans hherm.symm
  have hdot : star z ⬝ᵥ v = ((s * q : ℝ) : ℂ) := by
    simp only [z, star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct, smul_eq_mul,
      ← hq_eq, Complex.ofReal_mul]
  have hq_nonneg : 0 ≤ q :=
    (rank1ResolventWithout_posDef ht A hp h b).posSemidef.re_dotProduct_nonneg v
  have hden_pos : 0 < 1 + p b * q := by nlinarith [hp b]
  have hsq : s * s = p b / (1 + p b * q) := Real.mul_self_sqrt (div_nonneg (hp b) hden_pos.le)
  rw [hdot]
  dsimp only [z]
  rw [smul_smul, ← Complex.ofReal_mul, show (s * q) * s = p b * q / (1 + p b * q) by
    rw [mul_comm, ← mul_assoc, hsq, div_mul_eq_mul_div]]
  have h1 : (Bw *ᵥ v) - ((p b * q / (1 + p b * q) : ℝ) : ℂ) • (Bw *ᵥ v) =
      ((1 - p b * q / (1 + p b * q) : ℝ) : ℂ) • (Bw *ᵥ v) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  have h2 : (1 - p b * q / (1 + p b * q) : ℝ) = (1 + p b * q)⁻¹ := by
    calc (1 - p b * q / (1 + p b * q) : ℝ)
        = (1 + p b * q) / (1 + p b * q) - p b * q / (1 + p b * q) := by
          rw [div_self hden_pos.ne']
      _ = ((1 + p b * q) - p b * q) / (1 + p b * q) := (sub_div _ _ _).symm
      _ = 1 / (1 + p b * q) := by ring_nf
      _ = (1 + p b * q)⁻¹ := one_div _
  rw [h1, h2, Complex.ofReal_inv]

/-- Leave-one-out trace difference bound:
`|(Ra * rank1ResolventWithout t A p h b).trace.re - (Ra * rank1Resolvent t A p h).trace.re| ≤
  t⁻¹ * Ra.trace.re`. -/
theorem abs_re_trace_mul_rank1ResolventWithout_sub_le {L N : ℕ} {α : Type*} [Fintype α]
    [DecidableEq α] {t : ℝ} (ht : 0 < t) (A : α → Matrix (Fin L) (Fin N) ℂ)
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (h : α → Fin N → ℂ) (b : α)
    {Ra : Matrix (Fin L) (Fin L) ℂ} (hRa : Ra.PosSemidef) :
    |(Ra * rank1ResolventWithout t A p h b).trace.re -
        (Ra * rank1Resolvent t A p h).trace.re| ≤
      t⁻¹ * Ra.trace.re := by
  set Bw := rank1ResolventWithout t A p h b
  set B := rank1Resolvent t A p h
  set v := A b *ᵥ h b
  set q := (star v ⬝ᵥ (Bw *ᵥ v)).re
  set z : Fin L → ℂ := ((Real.sqrt (p b / (1 + p b * q)) : ℝ) : ℂ) • (Bw *ᵥ v)
  have hdiff := rank1ResolventWithout_sub_rank1Resolvent_eq ht A hp h b
  change Bw - B = Matrix.vecMulVec z (star z) at hdiff
  have htr_re : (Ra * Bw).trace.re - (Ra * B).trace.re = (star z ⬝ᵥ (Ra *ᵥ z)).re := by
    have htr : (Ra * Bw).trace - (Ra * B).trace = star z ⬝ᵥ (Ra *ᵥ z) := by
      rw [← Matrix.trace_sub, ← Matrix.mul_sub, hdiff, trace_mul_vecMulVec_eq]
    simpa only [Complex.sub_re] using congrArg Complex.re htr
  have hnonneg : 0 ≤ (star z ⬝ᵥ (Ra *ᵥ z)).re := hRa.re_dotProduct_nonneg z
  have hRa_le : (star z ⬝ᵥ (Ra *ᵥ z)).re ≤ Ra.trace.re * (star z ⬝ᵥ z).re := by
    have hq := (posSemidef_le_trace_smul_one hRa).re_dotProduct_nonneg z
    change 0 ≤ (star z ⬝ᵥ (((Ra.trace.re : ℝ) : ℂ) •
      (1 : Matrix (Fin L) (Fin L) ℂ) - Ra) *ᵥ z).re at hq
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul] at hq
    linarith
  have hBw_psd := (rank1ResolventWithout_posDef ht A hp h b).posSemidef
  have hBw_le := rank1ResolventWithout_le_smul_one ht A hp h b
  have hz_norm : (star z ⬝ᵥ z).re ≤ t⁻¹ := by
    have hq_nonneg : 0 ≤ q := hBw_psd.re_dotProduct_nonneg v
    have hden_pos : 0 < 1 + p b * q := by nlinarith [hp b]
    have hsq : Real.sqrt (p b / (1 + p b * q)) * Real.sqrt (p b / (1 + p b * q)) =
        p b / (1 + p b * q) := Real.mul_self_sqrt (div_nonneg (hp b) hden_pos.le)
    have hdot_z :
        (star z ⬝ᵥ z).re = (p b / (1 + p b * q)) * (star (Bw *ᵥ v) ⬝ᵥ (Bw *ᵥ v)).re := by
      simp only [z, star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, hsq,
        Complex.re_ofReal_mul]
    have hBw_quad : (star (Bw *ᵥ v) ⬝ᵥ (Bw *ᵥ v)).re ≤ t⁻¹ * q := by
      set S := CFC.sqrt Bw
      have hsqS : S * S = Bw := CFC.sqrt_mul_sqrt_self Bw hBw_psd.nonneg
      have hSh : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Bw)).1.eq
      have hpsd_diff : (((t⁻¹ : ℝ) : ℂ) • Bw - Bw * Bw).PosSemidef := by
        have h3 : S * (((t⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) - Bw) * Sᴴ =
            ((t⁻¹ : ℝ) : ℂ) • Bw - Bw * Bw := by
          rw [hSh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
            hsqS, show S * Bw * S = Bw * Bw by rw [← hsqS]; simp only [Matrix.mul_assoc]]
        exact h3 ▸ hBw_le.mul_mul_conjTranspose_same S
      have hv_quad := hpsd_diff.re_dotProduct_nonneg v
      have hdot_Bw : star (Bw *ᵥ v) ⬝ᵥ (Bw *ᵥ v) = star v ⬝ᵥ (Bw *ᵥ (Bw *ᵥ v)) := by
        rw [Matrix.star_mulVec Bw v, hBw_psd.isHermitian.eq, ← Matrix.dotProduct_mulVec]
      change 0 ≤ (star v ⬝ᵥ ((((t⁻¹ : ℝ) : ℂ) • Bw - Bw * Bw) *ᵥ v)).re at hv_quad
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, ← Matrix.mulVec_mulVec,
        ← hdot_Bw] at hv_quad
      linarith
    have hfrac_le : p b * q / (1 + p b * q) ≤ 1 :=
      (div_le_one hden_pos).2 (le_add_of_nonneg_left zero_le_one)
    calc (star z ⬝ᵥ z).re
        = (p b / (1 + p b * q)) * (star (Bw *ᵥ v) ⬝ᵥ (Bw *ᵥ v)).re := hdot_z
      _ ≤ (p b / (1 + p b * q)) * (t⁻¹ * q) :=
          mul_le_mul_of_nonneg_left hBw_quad (div_nonneg (hp b) hden_pos.le)
      _ = t⁻¹ * (p b * q / (1 + p b * q)) := by ring
      _ ≤ t⁻¹ := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hfrac_le (inv_nonneg.2 ht.le)
  rw [htr_re, abs_of_nonneg hnonneg, mul_comm t⁻¹]
  exact hRa_le.trans (mul_le_mul_of_nonneg_left hz_norm (re_trace_nonneg_of_posSemidef hRa).1)

/-- Exact rank-1 resolvent difference decomposition:
`(rank1Psi t R p e)⁻¹ - rank1Resolvent t A p h =
  ∑ b, (p b : ℂ) • (rank1Psi t R p e)⁻¹ *
    (((1 + p b * q b)⁻¹ : ℂ) • (vecMulVec (A b *ᵥ h b) (star (A b *ᵥ h b)) *
      rank1ResolventWithout t A p h b) -
      ((1 + p b * e b)⁻¹ : ℂ) • (R b * rank1Resolvent t A p h))`
where `q b = (star (A b *ᵥ h b) ⬝ᵥ (rank1ResolventWithout t A p h b *ᵥ (A b *ᵥ h b))).re`. -/
theorem rank1Psi_inv_sub_rank1Resolvent_eq {L N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {t : ℝ} (ht : 0 < t) (A : α → Matrix (Fin L) (Fin N) ℂ)
    {R : α → Matrix (Fin L) (Fin L) ℂ} (hR : ∀ a, (R a).PosSemidef)
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) {e : α → ℝ} (he : ∀ a, 0 ≤ e a)
    (h : α → Fin N → ℂ) :
    let Ψinv : Matrix (Fin L) (Fin L) ℂ := (rank1Psi t R p e)⁻¹
    let B : Matrix (Fin L) (Fin L) ℂ := rank1Resolvent t A p h
    let Bw : α → Matrix (Fin L) (Fin L) ℂ := rank1ResolventWithout t A p h
    let v : α → Fin L → ℂ := fun b ↦ A b *ᵥ h b
    let q : α → ℝ := fun b ↦ (star (v b) ⬝ᵥ (Bw b *ᵥ v b)).re
    Ψinv - B =
      ∑ b : α, (p b : ℂ) • Ψinv *
        ((((1 + p b * q b : ℝ) : ℂ)⁻¹ • (Matrix.vecMulVec (v b) (star (v b)) * Bw b)) -
          (((1 + p b * e b : ℝ) : ℂ)⁻¹ • (R b * B))) := by
  intro Ψinv B Bw v q
  have hG_mul : ((t : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) +
      ∑ a : α, (p a : ℂ) • Matrix.vecMulVec (v a) (star (v a))) * B = 1 :=
    mul_inv_eq_one_of_posDef (rank1Gram_posDef ht A hp h Finset.univ)
  have hΨ_mul : Ψinv * rank1Psi t R p e = 1 :=
    inv_mul_eq_one_of_posDef (rank1Psi_posDef ht hR hp he)
  have hres : Ψinv - B = Ψinv * (((t : ℂ) • 1 +
      ∑ a : α, (p a : ℂ) • Matrix.vecMulVec (v a) (star (v a))) - rank1Psi t R p e) * B := by
    rw [show Ψinv - B = Ψinv * (((t : ℂ) • 1 +
        ∑ a : α, (p a : ℂ) • Matrix.vecMulVec (v a) (star (v a))) * B) -
        (Ψinv * rank1Psi t R p e) * B by rw [hG_mul, hΨ_mul, Matrix.mul_one, Matrix.one_mul]]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hdiff : ((t : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) +
      ∑ a : α, (p a : ℂ) • Matrix.vecMulVec (v a) (star (v a))) - rank1Psi t R p e =
      ∑ b : α, ((p b : ℂ) • Matrix.vecMulVec (v b) (star (v b)) -
        ((p b / (1 + p b * e b) : ℝ) : ℂ) • R b) := by
    rw [rank1Psi_def, add_sub_add_left_eq_sub, Finset.sum_sub_distrib]
  have hvec_mul (b : α) : Matrix.vecMulVec (v b) (star (v b)) * B =
      ((1 + p b * q b : ℝ) : ℂ)⁻¹ • (Matrix.vecMulVec (v b) (star (v b)) * Bw b) := by
    rw [Matrix.vecMulVec_mul, Matrix.vecMulVec_mul,
      show star (v b) ᵥ* B = star (B *ᵥ v b) by
        rw [Matrix.star_mulVec B (v b), (rank1Resolvent_posDef ht A hp h).isHermitian.eq],
      show star (v b) ᵥ* Bw b = star (Bw b *ᵥ v b) by
        rw [Matrix.star_mulVec (Bw b) (v b),
          (rank1ResolventWithout_posDef ht A hp h b).isHermitian.eq]]
    change Matrix.vecMulVec (v b) (star (rank1Resolvent t A p h *ᵥ v b)) =
      ((1 + p b * q b : ℝ) : ℂ)⁻¹ • Matrix.vecMulVec (v b) (star (Bw b *ᵥ v b))
    rw [rank1Resolvent_mulVec_eq ht A hp h b, star_smul, Complex.star_def, ← Complex.ofReal_inv,
      Complex.conj_ofReal, Matrix.vecMulVec_smul]
  rw [hres, hdiff, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [show Ψinv * ((p b : ℂ) • Matrix.vecMulVec (v b) (star (v b)) -
      ((p b / (1 + p b * e b) : ℝ) : ℂ) • R b) * B =
      (p b : ℂ) • (Ψinv * (Matrix.vecMulVec (v b) (star (v b)) * B)) -
        ((p b / (1 + p b * e b) : ℝ) : ℂ) • (Ψinv * (R b * B)) by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc],
    show (p b : ℂ) • Ψinv *
      ((((1 + p b * q b : ℝ) : ℂ)⁻¹ • (Matrix.vecMulVec (v b) (star (v b)) * Bw b)) -
        (((1 + p b * e b : ℝ) : ℂ)⁻¹ • (R b * B))) =
      ((p b : ℂ) * ((1 + p b * q b : ℝ) : ℂ)⁻¹) •
        (Ψinv * (Matrix.vecMulVec (v b) (star (v b)) * Bw b)) -
      ((p b / (1 + p b * e b) : ℝ) : ℂ) • (Ψinv * (R b * B)) by
      simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        ← Complex.ofReal_inv, ← Complex.ofReal_mul, div_eq_mul_inv, mul_comm],
    hvec_mul b, Matrix.mul_smul, smul_smul]

private lemma trace_summand_abstract {L : ℕ} (M Ψinv B Bwo R : Matrix (Fin L) (Fin L) ℂ)
    (v : Fin L → ℂ) (p q e : ℝ) :
    (M * ((p : ℂ) • Ψinv *
      ((((1 + p * q : ℝ) : ℂ)⁻¹ • (Matrix.vecMulVec v (star v) * Bwo)) -
        (((1 + p * e : ℝ) : ℂ)⁻¹ • (R * B))))).trace =
      (p : ℂ) * (
        ((1 + p * q : ℝ) : ℂ)⁻¹ *
          (star v ⬝ᵥ ((Bwo * M * Ψinv) *ᵥ v) - (R * (Bwo * M * Ψinv)).trace) +
        (((1 + p * q : ℝ) : ℂ)⁻¹ - ((1 + p * e : ℝ) : ℂ)⁻¹) *
          (M * Ψinv * R * Bwo).trace +
        ((1 + p * e : ℝ) : ℂ)⁻¹ * (M * Ψinv * R * (Bwo - B)).trace) := by
  rw [show M * ((p : ℂ) • Ψinv *
      ((((1 + p * q : ℝ) : ℂ)⁻¹ • (Matrix.vecMulVec v (star v) * Bwo)) -
        (((1 + p * e : ℝ) : ℂ)⁻¹ • (R * B)))) =
      (p : ℂ) • (M * Ψinv *
        ((((1 + p * q : ℝ) : ℂ)⁻¹ • (Matrix.vecMulVec v (star v) * Bwo)) -
          (((1 + p * e : ℝ) : ℂ)⁻¹ • (R * B)))) by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]]
  rw [Matrix.trace_smul, smul_eq_mul]
  congr 1
  have h1 : (M * Ψinv * (((1 + p * q : ℝ) : ℂ)⁻¹ • (Matrix.vecMulVec v (star v) * Bwo) -
      ((1 + p * e : ℝ) : ℂ)⁻¹ • (R * B))).trace =
      ((1 + p * q : ℝ) : ℂ)⁻¹ * (Matrix.vecMulVec v (star v) * (Bwo * M * Ψinv)).trace -
      ((1 + p * e : ℝ) : ℂ)⁻¹ * (M * Ψinv * R * B).trace := by
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    congr 1
    · congr 1
      rw [show (M * Ψinv) * (Matrix.vecMulVec v (star v) * Bwo) =
          (M * Ψinv * Matrix.vecMulVec v (star v)) * Bwo by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm, show Bwo * (M * Ψinv * Matrix.vecMulVec v (star v)) =
          (Bwo * M * Ψinv) * Matrix.vecMulVec v (star v) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
    · simp only [Matrix.mul_assoc]
  rw [h1,
    show (Matrix.vecMulVec v (star v) * (Bwo * M * Ψinv)).trace =
      star v ⬝ᵥ ((Bwo * M * Ψinv) *ᵥ v) by rw [Matrix.trace_mul_comm, trace_mul_vecMulVec_eq],
    show (R * (Bwo * M * Ψinv)).trace = (M * Ψinv * R * Bwo).trace by
      rw [show R * (Bwo * M * Ψinv) = (R * Bwo) * (M * Ψinv) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm, show (M * Ψinv) * (R * Bwo) = M * Ψinv * R * Bwo by
          simp only [Matrix.mul_assoc]],
    show (M * Ψinv * R * B).trace =
      (M * Ψinv * R * Bwo).trace - (M * Ψinv * R * (Bwo - B)).trace by
      nth_rw 1 [show B = Bwo - (Bwo - B) by abel]; rw [Matrix.mul_sub, Matrix.trace_sub]]
  generalize star v ⬝ᵥ ((Bwo * M * Ψinv) *ᵥ v) = a1
  generalize (M * Ψinv * R * Bwo).trace = a2
  generalize (M * Ψinv * R * (Bwo - B)).trace = a3
  ring

/-- Trace decomposition for `(M * ((rank1Psi t R p e)⁻¹ - rank1Resolvent t A p h)).trace`:
splits the difference into (1) zero-mean leave-one-out quadratic-form concentration,
(2) first-order denominator fluctuation `(e b - q b)`, and
(3) deterministic leave-one-out resolvent perturbation `(Bw b - B)`. -/
theorem trace_mul_rank1Psi_inv_sub_rank1Resolvent_eq {L N : ℕ} {α : Type*} [Fintype α]
    [DecidableEq α] {t : ℝ} (ht : 0 < t) (A : α → Matrix (Fin L) (Fin N) ℂ)
    {R : α → Matrix (Fin L) (Fin L) ℂ} (hR : ∀ a, (R a).PosSemidef)
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) {e : α → ℝ} (he : ∀ a, 0 ≤ e a)
    (h : α → Fin N → ℂ) (M : Matrix (Fin L) (Fin L) ℂ) :
    let Ψinv : Matrix (Fin L) (Fin L) ℂ := (rank1Psi t R p e)⁻¹
    let B : Matrix (Fin L) (Fin L) ℂ := rank1Resolvent t A p h
    let Bw : α → Matrix (Fin L) (Fin L) ℂ := rank1ResolventWithout t A p h
    let v : α → Fin L → ℂ := fun b ↦ A b *ᵥ h b
    let q : α → ℝ := fun b ↦ (star (v b) ⬝ᵥ (Bw b *ᵥ v b)).re
    (M * (Ψinv - B)).trace =
      ∑ b : α, (p b : ℂ) * (
        ((1 + p b * q b : ℝ) : ℂ)⁻¹ *
          (star (v b) ⬝ᵥ ((Bw b * M * Ψinv) *ᵥ v b) - (R b * (Bw b * M * Ψinv)).trace) +
        (((1 + p b * q b : ℝ) : ℂ)⁻¹ - ((1 + p b * e b : ℝ) : ℂ)⁻¹) *
          (M * Ψinv * R b * Bw b).trace +
        ((1 + p b * e b : ℝ) : ℂ)⁻¹ * (M * Ψinv * R b * (Bw b - B)).trace) := by
  intro Ψinv B Bw v q
  have hdec := rank1Psi_inv_sub_rank1Resolvent_eq ht A hR hp he h
  change Ψinv - B = _ at hdec
  rw [hdec, Matrix.mul_sum, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun b _ ↦
    trace_summand_abstract M Ψinv B (Bw b) (R b) (v b) (p b) (q b) (e b)

/-! ### 4. Concrete `Fin 2` witness -/

private lemma matrix_inv_eq_of_mul_eq_one {L : ℕ} {A B : Matrix (Fin L) (Fin L) ℂ}
    (hAB : A * B = 1) : A⁻¹ = B := by
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.2 fun h0 ↦ by
    have h1 := congrArg Matrix.det hAB
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  rw [← Matrix.mul_one A⁻¹, ← hAB, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hdet,
    Matrix.one_mul]

/-- Concrete `2 × 2` complex Hermitian witness verifying `rank1Cov`, `rank1Psi`,
`rank1Resolvent`, `rank1ResolventWithout`, the Sherman–Morrison rank-1 vector update, and the
leave-one-out trace perturbation bound. -/
theorem exists_resolventCalculus_witness :
    Nontrivial (Fin 2) ∧
      let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
        ![Matrix.of ![![1, Complex.I], ![0, 1]], Matrix.of ![![0, 1], ![1, Complex.I]]]
      let R : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun a ↦ A a * (A a)ᴴ
      let p : Fin 2 → ℝ := ![1, 1]
      let e : Fin 2 → ℝ := ![1, 1]
      let h : Fin 2 → Fin 2 → ℂ := ![ ![1, 0], ![0, 1] ]
      rank1Cov (A 0) ![1, 1] = Matrix.of ![![2, Complex.I], ![-Complex.I, 1]] ∧
        rank1Psi 1 R p e = ((5 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
        rank1Resolvent 1 A p h =
          ((1 / 5 : ℝ) : ℂ) • Matrix.of ![![2, Complex.I], ![-Complex.I, 3]] ∧
        rank1ResolventWithout 1 A p h 0 =
          ((1 / 3 : ℝ) : ℂ) • Matrix.of ![![2, Complex.I], ![-Complex.I, 2]] ∧
        rank1Resolvent 1 A p h *ᵥ (A 0 *ᵥ h 0) =
          ((3 / 5 : ℝ) : ℂ) • (rank1ResolventWithout 1 A p h 0 *ᵥ (A 0 *ᵥ h 0)) ∧
        |(R 0 * rank1ResolventWithout 1 A p h 0).trace.re -
            (R 0 * rank1Resolvent 1 A p h).trace.re| ≤
          (1 : ℝ)⁻¹ * (R 0).trace.re := by
  refine ⟨⟨0, 1, by decide⟩, ?_⟩
  set A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    ![Matrix.of ![![1, Complex.I], ![0, 1]], Matrix.of ![![0, 1], ![1, Complex.I]]]
  set R : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun a ↦ A a * (A a)ᴴ
  set p : Fin 2 → ℝ := ![1, 1]
  set e : Fin 2 → ℝ := ![1, 1]
  set h : Fin 2 → Fin 2 → ℂ := ![ ![1, 0], ![0, 1] ]
  have hcov : rank1Cov (A 0) ![1, 1] = Matrix.of ![![2, Complex.I], ![-Complex.I, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Fin.sum_univ_two]; ring
  have hR0 : R 0 = Matrix.of ![![2, Complex.I], ![-Complex.I, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, A, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hR1 : R 1 = Matrix.of ![![1, -Complex.I], ![Complex.I, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, A, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hpsi : rank1Psi 1 R p e = ((5 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [rank1Psi_def, Fin.sum_univ_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [p, e, hR0, hR1] <;> norm_num
  have hB : rank1Resolvent 1 A p h =
      ((1 / 5 : ℝ) : ℂ) • Matrix.of ![![2, Complex.I], ![-Complex.I, 3]] := by
    rw [rank1Resolvent_def]; refine matrix_inv_eq_of_mul_eq_one ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, p, h, Fin.sum_univ_two, Matrix.mul_apply, Matrix.vecMulVec_apply] <;>
      ring_nf <;> norm_num
  have hBw : rank1ResolventWithout 1 A p h 0 =
      ((1 / 3 : ℝ) : ℂ) • Matrix.of ![![2, Complex.I], ![-Complex.I, 2]] := by
    rw [rank1ResolventWithout_def]; refine matrix_inv_eq_of_mul_eq_one ?_
    rw [show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide, Finset.sum_singleton]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, p, h, Fin.sum_univ_two, Matrix.mul_apply, Matrix.vecMulVec_apply] <;>
      ring_nf <;> norm_num
  have hp : ∀ a, 0 ≤ p a := fun a ↦ by fin_cases a <;> norm_num [p]
  have hsm : rank1Resolvent 1 A p h *ᵥ (A 0 *ᵥ h 0) =
      ((3 / 5 : ℝ) : ℂ) • (rank1ResolventWithout 1 A p h 0 *ᵥ (A 0 *ᵥ h 0)) := by
    rw [rank1Resolvent_mulVec_eq zero_lt_one A hp h 0, hBw]
    have hq : (star (A 0 *ᵥ h 0) ⬝ᵥ
        ((((1 / 3 : ℝ) : ℂ) • Matrix.of ![![2, Complex.I], ![-Complex.I, 2]]) *ᵥ
          (A 0 *ᵥ h 0))).re = 2 / 3 := by
      simp [A, h, Fin.sum_univ_two, Matrix.mulVec, dotProduct]; norm_num
    rw [hq, show p 0 = 1 from rfl]; norm_num
  exact ⟨hcov, hpsi, hB, hBw, hsm, abs_re_trace_mul_rank1ResolventWithout_sub_le zero_lt_one A hp h
    0 (Matrix.posSemidef_self_mul_conjTranspose (A 0))⟩

end InformationTheory
