/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.PartialRegularity
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Schur complement algebra and uniform `LocalCkHolder` matrix bounds

This module supplies the chart-level linear algebra, pointwise matrix perturbation inequalities,
and explicit uniform `LocalCkHolder` bounds shared by `FlattenedChart`, `EvansKrylovBoundary`,
and `MongeAmpereBootstrap`:

1. **Exact Schur complement**:
   - Tangential block `blockTan` and off-diagonal vector `blockOff` of an `(m + 1) × (m + 1)`
     matrix.
   - `blockTan_isSymm`, `blockTan_quad_ge`, and `det_blockTan_ge_of_lower_bound`.
   - `adjugate_eq_det_smul_inv`, `inv_eq_det_inv_smul_adjugate`, `det_eq_schur_adjugate`, and
     `entry_zero_zero_eq_schur`.
2. **Pointwise matrix perturbation bounds**:
   - `abs_sub_mul_le`, `abs_sub_div_le`, `abs_sub_finsetProd_le`, `abs_det_le_of_entry_le`,
     `abs_sub_det_le`, `abs_adjugate_le_of_entry_le`, `abs_sub_adjugate_le`.
   - `schurPerturbConst` and `abs_sub_schur_zero_zero_le` recovering `|M₁ 0 0 - M₂ 0 0|` from
     `|M₁.det - M₂.det|` and non-`(0,0)` entry differences.
3. **Uniform `LocalCkHolder` bounds for matrix operations and `log`**:
   - `finProdBound` / `LocalCkHolder.finProd`
   - `detBound` / `LocalCkHolder.matrixDet`
   - `LocalCkHolder.matrixAdjugate`
   - `LocalCkHolder.div`
   - `LocalCkHolder.matrixInvEntry`
   - `logBound` / `LocalCkHolder.log`
-/

public section

noncomputable section

open Matrix Metric Set
open scoped ContDiff Matrix NNReal

namespace TauCeti.PDE

/-! ## Section 1: Exact Schur complement -/

section SchurComplement

/-- Tangential `m × m` principal submatrix `(M (i.succ) (j.succ))` of an `(m + 1) × (m + 1)`
matrix `M`. -/
@[expose] def blockTan {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i j ↦ M i.succ j.succ

/-- Off-diagonal `0`-row tangential vector `(M 0 (i.succ))` of an `(m + 1) × (m + 1)` matrix `M`. -/
@[expose] def blockOff {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Fin m → ℝ :=
  fun i ↦ M 0 i.succ

@[simp]
theorem blockTan_apply {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (i j : Fin m) :
    blockTan M i j = M i.succ j.succ := rfl

@[simp]
theorem blockOff_apply {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (i : Fin m) :
    blockOff M i = M 0 i.succ := rfl

theorem blockTan_isSymm {m : ℕ} {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hM : M.IsSymm) : (blockTan M).IsSymm := by
  ext i j
  exact congr_fun (congr_fun hM.eq i.succ) j.succ

/-- Coercivity of `M` on `ℝ^{m+1}` restricts to coercivity of `blockTan M` on `ℝ^m`. -/
theorem blockTan_quad_ge {m : ℕ} {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam : ℝ}
    (hco : ∀ v : EuclideanSpace ℝ (Fin (m + 1)), lam * ‖v‖ ^ 2 ≤ M.toQuadraticForm' v)
    (x : Fin m → ℝ) :
    lam * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((blockTan M) *ᵥ x) := by
  let w : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (Fin.cons (0 : ℝ) x)
  have hnorm : ‖w‖ ^ 2 = x ⬝ᵥ x := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp [w, dotProduct, Real.norm_eq_abs, sq]
  have hquad : M.toQuadraticForm' w = x ⬝ᵥ ((blockTan M) *ᵥ x) := by
    rw [Matrix.toQuadraticForm'_apply]
    simp only [dotProduct, Matrix.mulVec]
    rw [Fin.sum_univ_succ]
    simp only [w, Fin.cons_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.cons_succ]
    congr 1
    rw [Fin.sum_univ_succ]
    simp [blockTan]
  have h := hco w
  rwa [hnorm, hquad] at h

/-- Lower bound `lam ^ m ≤ (blockTan M).det` for a symmetric matrix `M` coerced by `lam > 0`. -/
theorem det_blockTan_ge_of_lower_bound {m : ℕ} {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {lam : ℝ} (hlam : 0 < lam) (hM : M.IsSymm)
    (hco : ∀ v : EuclideanSpace ℝ (Fin (m + 1)), lam * ‖v‖ ^ 2 ≤ M.toQuadraticForm' v) :
    lam ^ m ≤ (blockTan M).det := by
  set D : Matrix (Fin m) (Fin m) ℝ := blockTan M
  have hD_symm : D.IsSymm := blockTan_isSymm hM
  have hD_co : ∀ x : Fin m → ℝ, lam * (x ⬝ᵥ x) ≤ x ⬝ᵥ (D *ᵥ x) :=
    blockTan_quad_ge hco
  have hD_herm : D.IsHermitian := Matrix.isHermitian_iff_isSymm.2 hD_symm
  rw [hD_herm.det_eq_prod_eigenvalues]
  have heig : ∀ j : Fin m, lam ≤ hD_herm.eigenvalues j := fun j ↦ by
    let v : EuclideanSpace ℝ (Fin m) := hD_herm.eigenvectorBasis j
    have hv_norm : ‖v‖ = 1 := hD_herm.eigenvectorBasis.orthonormal.1 j
    have hvv : WithLp.ofLp v ⬝ᵥ WithLp.ofLp v = 1 := by
      have := EuclideanSpace.norm_sq_eq v
      rw [hv_norm, one_pow] at this
      simpa [dotProduct, Real.norm_eq_abs, sq] using this.symm
    have hev : WithLp.ofLp v ⬝ᵥ (D *ᵥ WithLp.ofLp v) = hD_herm.eigenvalues j := by
      change (⇑(hD_herm.eigenvectorBasis j) ⬝ᵥ (D *ᵥ ⇑(hD_herm.eigenvectorBasis j))) =
        hD_herm.eigenvalues j
      rw [hD_herm.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul]
      change hD_herm.eigenvalues j * (WithLp.ofLp v ⬝ᵥ WithLp.ofLp v) = hD_herm.eigenvalues j
      rw [hvv, mul_one]
    have h := hD_co (WithLp.ofLp v)
    rwa [hvv, mul_one, hev] at h
  have hprod : ∏ _j : Fin m, lam ≤ ∏ j : Fin m, hD_herm.eigenvalues j :=
    Finset.prod_le_prod₀ (fun _ _ ↦ hlam.le) fun j _ ↦ heig j
  simpa [Finset.prod_const] using hprod

/-- Equiv splitting `Fin (m + 1)` into index `0` and `Fin m` via `Fin.succ`. -/
private def splitZeroEquiv (m : ℕ) : Unit ⊕ Fin m ≃ Fin (m + 1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases (Sum.inl ()) Sum.inr
  left_inv x := by cases x <;> rfl
  right_inv i := by refine Fin.cases rfl (fun _ ↦ rfl) i

/-- Helper: `D.adjugate = D.det • D⁻¹` whenever `D.det ≠ 0`. -/
theorem adjugate_eq_det_smul_inv {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.det ≠ 0) :
    D.adjugate = D.det • D⁻¹ := by
  have hinv : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D (isUnit_iff_ne_zero.2 hD)
  calc D.adjugate = 1 * D.adjugate := (Matrix.one_mul _).symm
    _ = (D⁻¹ * D) * D.adjugate := by rw [hinv]
    _ = D⁻¹ * (D * D.adjugate) := Matrix.mul_assoc _ _ _
    _ = D⁻¹ * (D.det • 1) := by rw [Matrix.mul_adjugate]
    _ = D.det • D⁻¹ := by rw [Matrix.mul_smul, Matrix.mul_one]

/-- Helper: `D⁻¹ = D.det⁻¹ • D.adjugate` whenever `D.det ≠ 0`. -/
theorem inv_eq_det_inv_smul_adjugate {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.det ≠ 0) :
    D⁻¹ = D.det⁻¹ • D.adjugate := by
  rw [adjugate_eq_det_smul_inv hD, smul_smul, inv_mul_cancel₀ hD, one_smul]

/-- **Exact Schur-complement adjugate identity** for symmetric `(m + 1) × (m + 1)` matrices with
nonsingular tangential block `blockTan M`:
`M.det = M 0 0 * (blockTan M).det - ∑ i j, blockOff M i * (blockTan M).adjugate i j * blockOff M j`.
-/
theorem det_eq_schur_adjugate {m : ℕ} {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hM : M.IsSymm) (hD : (blockTan M).det ≠ 0) :
    M.det = M 0 0 * (blockTan M).det -
      ∑ i : Fin m, ∑ j : Fin m,
        blockOff M i * (blockTan M).adjugate i j * blockOff M j := by
  set D : Matrix (Fin m) (Fin m) ℝ := blockTan M
  set b : Fin m → ℝ := blockOff M
  set a : ℝ := M 0 0
  have hD_inv_mul : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D (isUnit_iff_ne_zero.2 hD)
  let e := splitZeroEquiv m
  let M' : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℝ := M.submatrix e e
  have hM'_det : M'.det = M.det := Matrix.det_submatrix_equiv_self e M
  let A0 : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ a
  let B0 : Matrix Unit (Fin m) ℝ := Matrix.of fun _ k ↦ b k
  let C0 : Matrix (Fin m) Unit ℝ := Matrix.of fun j _ ↦ b j
  have hM'_eq : M' = Matrix.fromBlocks A0 B0 C0 D := by
    ext s t
    cases s with
    | inl _ => cases t with | inl _ => rfl | inr _ => rfl
    | inr j => cases t with
      | inl _ =>
        change M j.succ 0 = M 0 j.succ
        exact congr_fun (congr_fun hM.eq 0) j.succ
      | inr _ => rfl
  let U : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℝ :=
    Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (-(B0 * D⁻¹)) 0
      (1 : Matrix (Fin m) (Fin m) ℝ)
  have hU_det : U.det = 1 := by simp [U]
  have hUM : U * M' = Matrix.fromBlocks (A0 - B0 * D⁻¹ * C0) 0 C0 D := by
    rw [hM'_eq, Matrix.fromBlocks_multiply]
    congr 1
    · simp [sub_eq_add_neg, Matrix.mul_assoc]
    · simp [Matrix.mul_assoc, hD_inv_mul]
    · simp
    · simp
  have hschur : M.det = (a - b ⬝ᵥ (D⁻¹ *ᵥ b)) * D.det := by
    have h11 : (A0 - B0 * D⁻¹ * C0).det = a - b ⬝ᵥ (D⁻¹ *ᵥ b) := by
      rw [Matrix.det_unique]
      change a - (B0 * D⁻¹ * C0) () () = a - b ⬝ᵥ (D⁻¹ *ᵥ b)
      congr 1
      simp only [Matrix.mul_apply, Matrix.of_apply, dotProduct, Matrix.mulVec, B0, C0,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    calc M.det = M'.det := hM'_det.symm
      _ = U.det * M'.det := by rw [hU_det, one_mul]
      _ = (U * M').det := (Matrix.det_mul U M').symm
      _ = (A0 - B0 * D⁻¹ * C0).det * D.det := by rw [hUM, Matrix.det_fromBlocks_zero₁₂]
      _ = (a - b ⬝ᵥ (D⁻¹ *ᵥ b)) * D.det := by rw [h11]
  rw [hschur, sub_mul]
  congr 1
  have hadj : D.adjugate = D.det • D⁻¹ := adjugate_eq_det_smul_inv hD
  simp only [dotProduct, Matrix.mulVec]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : D.adjugate i j = D.det * D⁻¹ i j := by
    rw [hadj, Matrix.smul_apply, smul_eq_mul]
  rw [hij]
  ring

/-- **Explicit Schur formula for the pure normal entry `M 0 0`**:
`M 0 0 = (M.det + ∑ i j, blockOff M i * (blockTan M).adjugate i j * blockOff M j) /`
`(blockTan M).det`. -/
theorem entry_zero_zero_eq_schur {m : ℕ} {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hM : M.IsSymm) (hD : (blockTan M).det ≠ 0) :
    M 0 0 = (M.det + ∑ i : Fin m, ∑ j : Fin m,
      blockOff M i * (blockTan M).adjugate i j * blockOff M j) / (blockTan M).det := by
  have h := det_eq_schur_adjugate hM hD
  field_simp [hD]
  linarith

/-! ## Section 2: Pointwise matrix perturbation bounds -/

/-- Perturbation bound for a real product. -/
theorem abs_sub_mul_le {a₁ a₂ b₁ b₂ M_a M_b : ℝ}
    (hb : |b₁| ≤ M_b) (ha : |a₂| ≤ M_a) :
    |a₁ * b₁ - a₂ * b₂| ≤ |a₁ - a₂| * M_b + M_a * |b₁ - b₂| := by
  have heq : a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) := by ring
  rw [heq]
  calc |(a₁ - a₂) * b₁ + a₂ * (b₁ - b₂)|
      ≤ |(a₁ - a₂) * b₁| + |a₂ * (b₁ - b₂)| := abs_add_le _ _
    _ = |a₁ - a₂| * |b₁| + |a₂| * |b₁ - b₂| := by rw [abs_mul, abs_mul]
    _ ≤ |a₁ - a₂| * M_b + M_a * |b₁ - b₂| :=
        add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
          (mul_le_mul_of_nonneg_right ha (abs_nonneg _))

/-- Perturbation bound for a real quotient with positive denominator lower bound `c`. -/
theorem abs_sub_div_le {a₁ a₂ b₁ b₂ c M_a : ℝ} (hc : 0 < c)
    (hb₁ : c ≤ |b₁|) (hb₂ : c ≤ |b₂|) (ha₂ : |a₂| ≤ M_a) :
    |a₁ / b₁ - a₂ / b₂| ≤ |a₁ - a₂| / c + M_a * |b₁ - b₂| / c ^ 2 := by
  have hb1_ne : b₁ ≠ 0 := by intro h; rw [h, abs_zero] at hb₁; linarith
  have hb2_ne : b₂ ≠ 0 := by intro h; rw [h, abs_zero] at hb₂; linarith
  have hMa : 0 ≤ M_a := (abs_nonneg a₂).trans ha₂
  have heq : a₁ / b₁ - a₂ / b₂ = (a₁ - a₂) / b₁ + a₂ * (b₂ - b₁) / (b₁ * b₂) := by
    field_simp [hb1_ne, hb2_ne]; ring
  rw [heq]
  have h1 : |(a₁ - a₂) / b₁| ≤ |a₁ - a₂| / c := by
    rw [abs_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hc hb₁
  have h2 : |a₂ * (b₂ - b₁) / (b₁ * b₂)| ≤ M_a * |b₁ - b₂| / c ^ 2 := by
    rw [abs_div, abs_mul, abs_mul, abs_sub_comm]
    have hnum : |a₂| * |b₁ - b₂| ≤ M_a * |b₁ - b₂| :=
      mul_le_mul_of_nonneg_right ha₂ (abs_nonneg _)
    have hden : c ^ 2 ≤ |b₁| * |b₂| := by
      rw [sq]; exact mul_le_mul hb₁ hb₂ hc.le (abs_nonneg _)
    exact div_le_div₀ (mul_nonneg hMa (abs_nonneg _)) hnum (sq_pos_of_pos hc) hden
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Telescoping perturbation bound for a finite product over `s : Finset ι`. -/
theorem abs_sub_finsetProd_le {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    {M δ : ℝ} (hM : 0 ≤ M) (_hδ : 0 ≤ δ)
    (hf : ∀ i ∈ s, |f i| ≤ M) (hg : ∀ i ∈ s, |g i| ≤ M)
    (hdiff : ∀ i ∈ s, |f i - g i| ≤ δ) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ (s.card : ℝ) * M ^ (s.card - 1) * δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat, Finset.card_insert_of_notMem hat]
    have hft : ∀ i ∈ t, |f i| ≤ M := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hgt : ∀ i ∈ t, |g i| ≤ M := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hdt : ∀ i ∈ t, |f i - g i| ≤ δ := fun i hi ↦ hdiff i (Finset.mem_insert_of_mem hi)
    have hprod_f : |∏ i ∈ t, f i| ≤ M ^ t.card := by
      rw [Finset.abs_prod]
      calc ∏ i ∈ t, |f i| ≤ ∏ _i ∈ t, M := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) hft
        _ = M ^ t.card := by simp
    have ha_g : |g a| ≤ M := hg a (Finset.mem_insert_self a t)
    have ha_d : |f a - g a| ≤ δ := hdiff a (Finset.mem_insert_self a t)
    have hstep := abs_sub_mul_le (a₁ := f a) (b₂ := ∏ i ∈ t, g i) hprod_f ha_g
    have hih := ih hft hgt hdt
    rcases Nat.eq_zero_or_pos t.card with h0 | hpos
    · have hte : t = ∅ := Finset.card_eq_zero.1 h0
      subst hte
      simpa using ha_d
    · have hpow : M * M ^ (t.card - 1) = M ^ t.card := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      calc |f a * ∏ i ∈ t, f i - g a * ∏ i ∈ t, g i|
          ≤ |f a - g a| * M ^ t.card + M * |∏ i ∈ t, f i - ∏ i ∈ t, g i| := hstep
        _ ≤ δ * M ^ t.card + M * ((t.card : ℝ) * M ^ (t.card - 1) * δ) :=
            add_le_add (mul_le_mul_of_nonneg_right ha_d (pow_nonneg hM _))
              (mul_le_mul_of_nonneg_left hih hM)
        _ = δ * M ^ t.card + (t.card : ℝ) * (M * M ^ (t.card - 1)) * δ := by ring
        _ = ((t.card + 1 : ℕ) : ℝ) * M ^ t.card * δ := by
            rw [hpow]; push_cast; ring

/-- Uniform bound on `|A.det|` from entrywise bound `|A i j| ≤ M`. -/
theorem abs_det_le_of_entry_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hA : ∀ i j, |A i j| ≤ M) :
    |A.det| ≤ (Nat.factorial d : ℝ) * M ^ d := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin d, A (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin d), |(Equiv.Perm.sign σ : ℤ) • ∏ i : Fin d, A (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin d), M ^ d := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        rw [zsmul_eq_mul, abs_mul]
        have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul, Finset.abs_prod]
        calc ∏ i : Fin d, |A (σ i) i| ≤ ∏ _i : Fin d, M :=
              Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ hA (σ i) i)
          _ = M ^ d := by simp
    _ = (Nat.factorial d : ℝ) * M ^ d := by
        simp [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- Perturbation bound for `A.det - B.det` from entrywise bounds and difference `δ`. -/
theorem abs_sub_det_le {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} {M δ : ℝ}
    (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hA : ∀ i j, |A i j| ≤ M) (hB : ∀ i j, |B i j| ≤ M)
    (hdiff : ∀ i j, |A i j - B i j| ≤ δ) :
    |A.det - B.det| ≤ (Nat.factorial d : ℝ) * (d : ℝ) * M ^ (d - 1) * δ := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  calc |∑ σ : Equiv.Perm (Fin d),
          ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin d, A (σ i) i -
           (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin d, B (σ i) i)|
      ≤ ∑ σ : Equiv.Perm (Fin d),
          |(Equiv.Perm.sign σ : ℤ) • (∏ i : Fin d, A (σ i) i - ∏ i : Fin d, B (σ i) i)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun σ _ ↦ by rw [← smul_sub]
    _ ≤ ∑ _σ : Equiv.Perm (Fin d), (d : ℝ) * M ^ (d - 1) * δ := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        rw [zsmul_eq_mul, abs_mul]
        have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul]
        simpa [Finset.card_univ, Fintype.card_fin] using
          abs_sub_finsetProd_le Finset.univ hM hδ
            (fun i _ ↦ hA (σ i) i) (fun i _ ↦ hB (σ i) i) (fun i _ ↦ hdiff (σ i) i)
    _ = (Nat.factorial d : ℝ) * (d : ℝ) * M ^ (d - 1) * δ := by
        simp [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, mul_assoc]

/-- Uniform bound on `|A.adjugate i j|` from entrywise bound `|A r c| ≤ M` with `1 ≤ M`. -/
theorem abs_adjugate_le_of_entry_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {M : ℝ}
    (hM1 : 1 ≤ M) (hA : ∀ r c, |A r c| ≤ M) (i j : Fin d) :
    |A.adjugate i j| ≤ (Nat.factorial d : ℝ) * M ^ d := by
  rw [Matrix.adjugate_apply]
  refine abs_det_le_of_entry_le (by linarith) fun r c ↦ ?_
  by_cases hr : r = j
  · subst hr
    simp only [Matrix.updateRow_self, Pi.single_apply]
    split_ifs <;> simp [hM1, show (0 : ℝ) ≤ M by linarith]
  · simp [Matrix.updateRow_ne hr, hA r c]

/-- Perturbation bound for `A.adjugate i j - B.adjugate i j` (`1 ≤ M`). -/
theorem abs_sub_adjugate_le {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} {M δ : ℝ}
    (hM1 : 1 ≤ M) (hδ : 0 ≤ δ)
    (hA : ∀ r c, |A r c| ≤ M) (hB : ∀ r c, |B r c| ≤ M)
    (hdiff : ∀ r c, |A r c - B r c| ≤ δ) (i j : Fin d) :
    |A.adjugate i j - B.adjugate i j| ≤
      (Nat.factorial d : ℝ) * (d : ℝ) * M ^ (d - 1) * δ := by
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
  refine abs_sub_det_le (by linarith) hδ (fun r c ↦ ?_) (fun r c ↦ ?_) (fun r c ↦ ?_)
  · by_cases hr : r = j
    · subst hr
      simp only [Matrix.updateRow_self, Pi.single_apply]
      split_ifs <;> simp [hM1, show (0 : ℝ) ≤ M by linarith]
    · simp [Matrix.updateRow_ne hr, hA r c]
  · by_cases hr : r = j
    · subst hr
      simp only [Matrix.updateRow_self, Pi.single_apply]
      split_ifs <;> simp [hM1, show (0 : ℝ) ≤ M by linarith]
    · simp [Matrix.updateRow_ne hr, hB r c]
  · by_cases hr : r = j
    · subst hr; simp [hδ]
    · simp [Matrix.updateRow_ne hr, hdiff r c]

/-- Explicit Lipschitz-type perturbation constant for recovering `M₁ 0 0 - M₂ 0 0` from
`M₁.det - M₂.det` and the non-`(0,0)` entries of symmetric matrices `M₁, M₂` with
`(blockTan Mᵢ).det ≥ c_det > 0` and entries bounded by `B ≥ 1`. -/
@[expose] def schurPerturbConst (m : ℕ) (B c_det : ℝ) : ℝ :=
  let fac : ℝ := (Nat.factorial m : ℝ)
  let N_bnd : ℝ := (Nat.factorial (m + 1) : ℝ) * B ^ (m + 1) +
    (m : ℝ) ^ 2 * B ^ 2 * (fac * B ^ m)
  1 / c_det +
    (m : ℝ) ^ 2 * (2 * B * (fac * B ^ m) + B ^ 2 * (fac * (m : ℝ) * B ^ (m - 1))) / c_det +
    N_bnd * (fac * (m : ℝ) * B ^ (m - 1)) / c_det ^ 2

theorem schurPerturbConst_pos {m : ℕ} {B c_det : ℝ} (hB : 1 ≤ B) (hc : 0 < c_det) :
    0 < schurPerturbConst m B c_det := by
  have h1 : 0 < 1 / c_det := one_div_pos.2 hc
  have hB0 : 0 ≤ B := by linarith
  have h2 : 0 ≤ (m : ℝ) ^ 2 * (2 * B * ((Nat.factorial m : ℝ) * B ^ m) +
      B ^ 2 * ((Nat.factorial m : ℝ) * (m : ℝ) * B ^ (m - 1))) / c_det := by positivity
  have h3 : 0 ≤ ((Nat.factorial (m + 1) : ℝ) * B ^ (m + 1) +
      (m : ℝ) ^ 2 * B ^ 2 * ((Nat.factorial m : ℝ) * B ^ m)) *
      ((Nat.factorial m : ℝ) * (m : ℝ) * B ^ (m - 1)) / c_det ^ 2 := by positivity
  dsimp only [schurPerturbConst]
  linarith only [h1, h2, h3]

/-- **Pure algebraic Schur perturbation bound**: for symmetric `(m + 1) × (m + 1)` matrices
`M₁, M₂` with `|M₁ r c|, |M₂ r c| ≤ B` (`1 ≤ B`) and `c_det ≤ (blockTan Mᵢ).det` (`0 < c_det`),
if `|M₁.det - M₂.det| ≤ δ_det` and `|M₁ r c - M₂ r c| ≤ δ_off` for all `(r, c) ≠ (0, 0)`, then
`|M₁ 0 0 - M₂ 0 0| ≤ schurPerturbConst m B c_det * (δ_det + δ_off)`. -/
theorem abs_sub_schur_zero_zero_le {m : ℕ} {M₁ M₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {B c_det δ_det δ_off : ℝ} (hB : 1 ≤ B) (hc : 0 < c_det)
    (hδd : 0 ≤ δ_det) (hδo : 0 ≤ δ_off)
    (hM₁s : M₁.IsSymm) (hM₂s : M₂.IsSymm)
    (hM₁b : ∀ r c, |M₁ r c| ≤ B) (hM₂b : ∀ r c, |M₂ r c| ≤ B)
    (hD₁ : c_det ≤ (blockTan M₁).det) (hD₂ : c_det ≤ (blockTan M₂).det)
    (hdet : |M₁.det - M₂.det| ≤ δ_det)
    (hoff : ∀ r c : Fin (m + 1), (r, c) ≠ (0, 0) → |M₁ r c - M₂ r c| ≤ δ_off) :
    |M₁ 0 0 - M₂ 0 0| ≤ schurPerturbConst m B c_det * (δ_det + δ_off) := by
  have hD₁_ne : (blockTan M₁).det ≠ 0 := (lt_of_lt_of_le hc hD₁).ne'
  have hD₂_ne : (blockTan M₂).det ≠ 0 := (lt_of_lt_of_le hc hD₂).ne'
  rw [entry_zero_zero_eq_schur hM₁s hD₁_ne, entry_zero_zero_eq_schur hM₂s hD₂_ne]
  have hB0 : 0 ≤ B := by linarith
  set fac : ℝ := (Nat.factorial m : ℝ)
  let adj₁ : Fin m → Fin m → ℝ := fun i j ↦ (blockTan M₁).adjugate i j
  let adj₂ : Fin m → Fin m → ℝ := fun i j ↦ (blockTan M₂).adjugate i j
  let N₁ : ℝ := M₁.det + ∑ i : Fin m, ∑ j : Fin m, blockOff M₁ i * adj₁ i j * blockOff M₁ j
  let N₂ : ℝ := M₂.det + ∑ i : Fin m, ∑ j : Fin m, blockOff M₂ i * adj₂ i j * blockOff M₂ j
  let N_bnd : ℝ := (Nat.factorial (m + 1) : ℝ) * B ^ (m + 1) +
    (m : ℝ) ^ 2 * B ^ 2 * (fac * B ^ m)
  have hbt₁ : ∀ i j : Fin m, |blockTan M₁ i j| ≤ B := fun i j ↦ hM₁b i.succ j.succ
  have hbt₂ : ∀ i j : Fin m, |blockTan M₂ i j| ≤ B := fun i j ↦ hM₂b i.succ j.succ
  have hbt_d : ∀ i j : Fin m, |blockTan M₁ i j - blockTan M₂ i j| ≤ δ_off := fun i j ↦
    hoff i.succ j.succ (by simp)
  have hbo_d : ∀ i : Fin m, |blockOff M₁ i - blockOff M₂ i| ≤ δ_off := fun i ↦
    hoff 0 i.succ (by simp)
  have hadj₁ : ∀ i j : Fin m, |adj₁ i j| ≤ fac * B ^ m :=
    fun i j ↦ abs_adjugate_le_of_entry_le hB hbt₁ i j
  have hadj₂ : ∀ i j : Fin m, |adj₂ i j| ≤ fac * B ^ m :=
    fun i j ↦ abs_adjugate_le_of_entry_le hB hbt₂ i j
  have hadj_d : ∀ i j : Fin m,
      |adj₁ i j - adj₂ i j| ≤ fac * (m : ℝ) * B ^ (m - 1) * δ_off :=
    fun i j ↦ abs_sub_adjugate_le hB hδo hbt₁ hbt₂ hbt_d i j
  have hN₂_le : |N₂| ≤ N_bnd := by
    have hd2 : |M₂.det| ≤ (Nat.factorial (m + 1) : ℝ) * B ^ (m + 1) :=
      abs_det_le_of_entry_le hB0 hM₂b
    have hsum : |∑ i : Fin m, ∑ j : Fin m, blockOff M₂ i * adj₂ i j * blockOff M₂ j| ≤
        (m : ℝ) ^ 2 * B ^ 2 * (fac * B ^ m) := by
      calc |∑ i : Fin m, ∑ j : Fin m, blockOff M₂ i * adj₂ i j * blockOff M₂ j|
          ≤ ∑ i : Fin m, ∑ j : Fin m, |blockOff M₂ i * adj₂ i j * blockOff M₂ j| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, B * (fac * B ^ m) * B := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_mul]
            exact mul_le_mul (mul_le_mul (hM₂b 0 i.succ) (hadj₂ i j) (abs_nonneg _) hB0)
              (hM₂b 0 j.succ) (abs_nonneg _) (by positivity)
        _ = (m : ℝ) ^ 2 * B ^ 2 * (fac * B ^ m) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    exact (abs_add_le _ _).trans (add_le_add hd2 hsum)
  have hN_diff : |N₁ - N₂| ≤ δ_det +
      (m : ℝ) ^ 2 * (2 * B * (fac * B ^ m) + B ^ 2 * (fac * (m : ℝ) * B ^ (m - 1))) * δ_off := by
    have hsplit : N₁ - N₂ = (M₁.det - M₂.det) +
        ∑ i : Fin m, ∑ j : Fin m,
          (blockOff M₁ i * adj₁ i j * blockOff M₁ j -
           blockOff M₂ i * adj₂ i j * blockOff M₂ j) := by
      dsimp only [N₁, N₂]
      rw [add_sub_add_comm]
      congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_sub_distrib _ _).symm
    rw [hsplit]
    have hterm : ∀ i j : Fin m,
        |blockOff M₁ i * adj₁ i j * blockOff M₁ j -
         blockOff M₂ i * adj₂ i j * blockOff M₂ j| ≤
        (2 * B * (fac * B ^ m) + B ^ 2 * (fac * (m : ℝ) * B ^ (m - 1))) * δ_off := fun i j ↦ by
      have hmid1 : |blockOff M₁ i * adj₁ i j| ≤ B * (fac * B ^ m) := by
        rw [abs_mul]; exact mul_le_mul (hM₁b 0 i.succ) (hadj₁ i j) (abs_nonneg _) hB0
      have hmid2 : |adj₁ i j * blockOff M₂ j| ≤ (fac * B ^ m) * B := by
        rw [abs_mul]; exact mul_le_mul (hadj₁ i j) (hM₂b 0 j.succ) (abs_nonneg _) (by positivity)
      have hdecomp : blockOff M₁ i * adj₁ i j * blockOff M₁ j -
          blockOff M₂ i * adj₂ i j * blockOff M₂ j =
          (blockOff M₁ i * adj₁ i j) * (blockOff M₁ j - blockOff M₂ j) +
          (blockOff M₁ i - blockOff M₂ i) * (adj₁ i j * blockOff M₂ j) +
          blockOff M₂ i * (adj₁ i j - adj₂ i j) * blockOff M₂ j := by ring
      rw [hdecomp]
      have ht1 : |(blockOff M₁ i * adj₁ i j) * (blockOff M₁ j - blockOff M₂ j)| ≤
          B * (fac * B ^ m) * δ_off := by
        rw [abs_mul]; exact mul_le_mul hmid1 (hbo_d j) (abs_nonneg _) (by positivity)
      have ht2 : |(blockOff M₁ i - blockOff M₂ i) * (adj₁ i j * blockOff M₂ j)| ≤
          δ_off * ((fac * B ^ m) * B) := by
        rw [abs_mul]; exact mul_le_mul (hbo_d i) hmid2 (abs_nonneg _) hδo
      have ht3 : |blockOff M₂ i * (adj₁ i j - adj₂ i j) * blockOff M₂ j| ≤
          B * (fac * (m : ℝ) * B ^ (m - 1) * δ_off) * B := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (hM₂b 0 i.succ) (hadj_d i j) (abs_nonneg _) hB0)
          (hM₂b 0 j.succ) (abs_nonneg _) (by positivity)
      calc _ ≤ |(blockOff M₁ i * adj₁ i j) * (blockOff M₁ j - blockOff M₂ j) +
                (blockOff M₁ i - blockOff M₂ i) * (adj₁ i j * blockOff M₂ j)| +
                |blockOff M₂ i * (adj₁ i j - adj₂ i j) * blockOff M₂ j| := abs_add_le _ _
        _ ≤ B * (fac * B ^ m) * δ_off + δ_off * ((fac * B ^ m) * B) +
              B * (fac * (m : ℝ) * B ^ (m - 1) * δ_off) * B :=
            add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht2)) ht3
        _ = (2 * B * (fac * B ^ m) + B ^ 2 * (fac * (m : ℝ) * B ^ (m - 1))) * δ_off := by ring
    have hsum_le : |∑ i : Fin m, ∑ j : Fin m,
        (blockOff M₁ i * adj₁ i j * blockOff M₁ j -
         blockOff M₂ i * adj₂ i j * blockOff M₂ j)| ≤
        (m : ℝ) ^ 2 * (2 * B * (fac * B ^ m) + B ^ 2 * (fac * (m : ℝ) * B ^ (m - 1))) * δ_off := by
      calc _ ≤ ∑ i : Fin m, ∑ j : Fin m,
              |blockOff M₁ i * adj₁ i j * blockOff M₁ j -
               blockOff M₂ i * adj₂ i j * blockOff M₂ j| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin m, ∑ _j : Fin m,
              (2 * B * (fac * B ^ m) + B ^ 2 * (fac * (m : ℝ) * B ^ (m - 1))) * δ_off :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
        _ = (m : ℝ) ^ 2 * (2 * B * (fac * B ^ m) +
              B ^ 2 * (fac * (m : ℝ) * B ^ (m - 1))) * δ_off := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    exact (abs_add_le _ _).trans (add_le_add hdet hsum_le)
  have hD_diff : |(blockTan M₁).det - (blockTan M₂).det| ≤
      fac * (m : ℝ) * B ^ (m - 1) * δ_off :=
    abs_sub_det_le hB0 hδo hbt₁ hbt₂ hbt_d
  have hdiv := abs_sub_div_le (a₁ := N₁) hc
    (hD₁.trans (le_abs_self _)) (hD₂.trans (le_abs_self _)) hN₂_le
  change |N₁ / (blockTan M₁).det - N₂ / (blockTan M₂).det| ≤ _
  set C1 : ℝ := (m : ℝ) ^ 2 * (2 * B * (fac * B ^ m) +
    B ^ 2 * (fac * (m : ℝ) * B ^ (m - 1))) / c_det
  set C2 : ℝ := N_bnd * (fac * (m : ℝ) * B ^ (m - 1)) / c_det ^ 2
  have hC1_nn : 0 ≤ C1 := by positivity
  have hC2_nn : 0 ≤ C2 := by positivity
  have h1c_nn : 0 ≤ 1 / c_det := by positivity
  calc |N₁ / (blockTan M₁).det - N₂ / (blockTan M₂).det|
      ≤ |N₁ - N₂| / c_det + N_bnd * |(blockTan M₁).det - (blockTan M₂).det| / c_det ^ 2 := hdiv
    _ ≤ (δ_det + (m : ℝ) ^ 2 * (2 * B * (fac * B ^ m) +
          B ^ 2 * (fac * (m : ℝ) * B ^ (m - 1))) * δ_off) / c_det +
        N_bnd * (fac * (m : ℝ) * B ^ (m - 1) * δ_off) / c_det ^ 2 :=
        add_le_add (div_le_div_of_nonneg_right hN_diff hc.le)
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD_diff (by positivity))
            (sq_nonneg _))
    _ = (1 / c_det) * δ_det + (C1 + C2) * δ_off := by
        dsimp only [C1, C2]; ring
    _ ≤ (1 / c_det + C1 + C2) * (δ_det + δ_off) := by
        have hsum_eq : (1 / c_det + C1 + C2) * (δ_det + δ_off) -
            ((1 / c_det) * δ_det + (C1 + C2) * δ_off) =
            (C1 + C2) * δ_det + (1 / c_det) * δ_off := by ring
        have hnn : 0 ≤ (C1 + C2) * δ_det + (1 / c_det) * δ_off :=
          add_nonneg (mul_nonneg (add_nonneg hC1_nn hC2_nn) hδd) (mul_nonneg h1c_nn hδo)
        linarith only [hsum_eq, hnn]

/-! ## Section 3: Uniform `LocalCkHolder` bounds for det, adjugate, inv, and `log` -/

/-- Recursive `(B, K)` bound for a `d`-fold product `∏ i : Fin d, f i x` in `LocalCkHolder k α`. -/
@[expose] def finProdBound (D : ℝ≥0) (k : ℕ) : ℕ → ℝ≥0 → ℝ≥0 → ℝ≥0 × ℝ≥0
  | 0, _, _ => (1, 0)
  | d + 1, B, K =>
    let tail := finProdBound D k d B K
    bilinBound D 1 k B K tail.1 tail.2

/-- Uniform `LocalCkHolder` bound for a finite product `x ↦ ∏ i : Fin d, f i x`. -/
theorem LocalCkHolder.finProd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k d : ℕ} {α B K : ℝ≥0} {W : Set E}
    (hW_open : IsOpen W) (hW_conv : Convex ℝ W) (hW_bdd : Bornology.IsBounded W) (hα1 : α ≤ 1)
    {f : Fin d → E → ℝ} (hf : ∀ i : Fin d, LocalCkHolder k α B K (f i) W) :
    let D : ℝ≥0 := (Metric.diam W).toNNReal ^ ((1 : ℝ) - α)
    LocalCkHolder k α (finProdBound D k d B K).1 (finProdBound D k d B K).2
      (fun x ↦ ∏ i : Fin d, f i x) W := by
  induction d with
  | zero =>
    simpa [finProdBound] using LocalCkHolder.const k α (1 : ℝ) W
  | succ d ih =>
    have hhead := hf 0
    have htail := ih fun i ↦ hf i.succ
    have hmul := hhead.mul hW_open hW_conv hW_bdd hα1 htail
    have hfun : (fun x ↦ ∏ i : Fin (d + 1), f i x) = fun x ↦ f 0 x * ∏ i : Fin d, f i.succ x := by
      ext x; exact Fin.prod_univ_succ (fun i ↦ f i x)
    rw [hfun]
    exact hmul

/-- Uniform `(B, K)` bound for `x ↦ (A x).det` where each entry of
`A : E → Matrix (Fin d) (Fin d) ℝ` satisfies `LocalCkHolder k α B K`. -/
@[expose] def detBound (D : ℝ≥0) (k d : ℕ) (B K : ℝ≥0) : ℝ≥0 × ℝ≥0 :=
  let p := finProdBound D k d B K
  ((Nat.factorial d : ℝ≥0) * p.1, (Nat.factorial d : ℝ≥0) * p.2)

/-- Uniform `LocalCkHolder` closure for matrix determinants `x ↦ (A x).det`. -/
theorem LocalCkHolder.matrixDet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k d : ℕ} {α B K : ℝ≥0} {W : Set E}
    (hW_open : IsOpen W) (hW_conv : Convex ℝ W) (hW_bdd : Bornology.IsBounded W) (hα1 : α ≤ 1)
    {A : E → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ i j : Fin d, LocalCkHolder k α B K (fun x ↦ A x i j) W) :
    let D : ℝ≥0 := (Metric.diam W).toNNReal ^ ((1 : ℝ) - α)
    LocalCkHolder k α (detBound D k d B K).1 (detBound D k d B K).2 (fun x ↦ (A x).det) W := by
  let D : ℝ≥0 := (Metric.diam W).toNNReal ^ ((1 : ℝ) - α)
  let p := finProdBound D k d B K
  have hterm : ∀ σ : Equiv.Perm (Fin d),
      LocalCkHolder k α p.1 p.2
        (fun x ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) • ∏ i : Fin d, A x (σ i) i) W := fun σ ↦ by
    have hp := LocalCkHolder.finProd hW_open hW_conv hW_bdd hα1 (fun i ↦ hA (σ i) i)
    have hsm := hp.const_smul hW_open ((Equiv.Perm.sign σ : ℤ) : ℝ)
    have hnorm : ‖((Equiv.Perm.sign σ : ℤ) : ℝ)‖₊ = 1 := by
      rw [← NNReal.coe_inj, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    simpa [p, D, hnorm] using hsm
  have hsum := LocalCkHolder.sum (Finset.univ : Finset (Equiv.Perm (Fin d))) hW_open
    (fun σ _ ↦ hterm σ)
  have heq : EqOn (fun x ↦ (A x).det)
      (fun x ↦ ∑ σ : Equiv.Perm (Fin d),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) • ∏ i : Fin d, A x (σ i) i) W := fun x _ ↦
    (Matrix.det_apply (A x)).trans (Finset.sum_congr rfl fun σ _ ↦ by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h])
  have hcard : ∑ _σ : Equiv.Perm (Fin d), p.1 = (Nat.factorial d : ℝ≥0) * p.1 := by
    simp [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hcard2 : ∑ _σ : Equiv.Perm (Fin d), p.2 = (Nat.factorial d : ℝ≥0) * p.2 := by
    simp [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [hcard, hcard2] at hsum
  exact hsum.congr hW_open heq

/-- Uniform `LocalCkHolder` closure for matrix adjugate entries `x ↦ (A x).adjugate i j`. -/
theorem LocalCkHolder.matrixAdjugate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k d : ℕ} {α B K : ℝ≥0} {W : Set E}
    (hW_open : IsOpen W) (hW_conv : Convex ℝ W) (hW_bdd : Bornology.IsBounded W) (hα1 : α ≤ 1)
    {A : E → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ r c : Fin d, LocalCkHolder k α B K (fun x ↦ A x r c) W) (i j : Fin d) :
    let D : ℝ≥0 := (Metric.diam W).toNNReal ^ ((1 : ℝ) - α)
    LocalCkHolder k α (detBound D k d (max B 1) K).1 (detBound D k d (max B 1) K).2
      (fun x ↦ (A x).adjugate i j) W := by
  let A' : E → Matrix (Fin d) (Fin d) ℝ :=
    fun x ↦ (A x).updateRow j (Pi.single i (1 : ℝ) : Fin d → ℝ)
  have hA' : ∀ r c : Fin d, LocalCkHolder k α (max B 1) K (fun x ↦ A' x r c) W := fun r c ↦ by
    by_cases hr : r = j
    · subst hr
      let val : ℝ := (Pi.single i (1 : ℝ) : Fin d → ℝ) c
      have hfun : (fun x ↦ A' x r c) = fun _ ↦ val := by
        ext x; simp [A', val]
      rw [hfun]
      have hnn : ‖val‖₊ ≤ 1 := by
        dsimp [val]
        by_cases hc : c = i <;> simp [hc]
      exact (LocalCkHolder.const k α val W).mono Subset.rfl (hnn.trans (le_max_right B 1))
        (zero_le (a := K))
    · have hfun : (fun x ↦ A' x r c) = fun x ↦ A x r c := by
        ext x; simp [A', Matrix.updateRow_ne hr]
      rw [hfun]
      exact (hA r c).mono Subset.rfl (le_max_left B 1) le_rfl
  have hdet := LocalCkHolder.matrixDet hW_open hW_conv hW_bdd hα1 hA'
  refine hdet.congr hW_open fun x _ ↦ ?_
  exact Matrix.adjugate_apply (A x) i j

/-- Uniform `LocalCkHolder` closure for scalar quotients `x ↦ f x / g x` when `|g x| ≥ c > 0`. -/
theorem LocalCkHolder.div {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {α c B₁ K₁ B₂ K₂ : ℝ≥0} {W : Set E}
    (hW_open : IsOpen W) (hW_conv : Convex ℝ W) (hW_bdd : Bornology.IsBounded W) (hα1 : α ≤ 1)
    (hc : 0 < c) {f g : E → ℝ} (hf : LocalCkHolder k α B₁ K₁ f W)
    (hg : LocalCkHolder k α B₂ K₂ g W) (hlow : ∀ x ∈ W, (c : ℝ) ≤ |g x|) :
    let D : ℝ≥0 := (Metric.diam W).toNNReal ^ ((1 : ℝ) - α)
    let gi := invBound D c k B₂ K₂
    LocalCkHolder k α (bilinBound D 1 k B₁ K₁ gi.1 gi.2).1
      (bilinBound D 1 k B₁ K₁ gi.1 gi.2).2 (fun x ↦ f x / g x) W := by
  have hinv := hg.inv hW_open hW_conv hW_bdd hα1 hc hlow
  simpa only [div_eq_mul_inv] using hf.mul hW_open hW_conv hW_bdd hα1 hinv

/-- Uniform `LocalCkHolder` closure for matrix inverse entries `x ↦ (A x)⁻¹ i j` when
`|(A x).det| ≥ c > 0`. -/
theorem LocalCkHolder.matrixInvEntry {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k d : ℕ} {α c B K : ℝ≥0} {W : Set E}
    (hW_open : IsOpen W) (hW_conv : Convex ℝ W) (hW_bdd : Bornology.IsBounded W) (hα1 : α ≤ 1)
    (hc : 0 < c) {A : E → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ r c' : Fin d, LocalCkHolder k α B K (fun x ↦ A x r c') W)
    (hdet_low : ∀ x ∈ W, (c : ℝ) ≤ |(A x).det|) (i j : Fin d) :
    let D : ℝ≥0 := (Metric.diam W).toNNReal ^ ((1 : ℝ) - α)
    let dt := detBound D k d B K
    let ad := detBound D k d (max B 1) K
    let gi := invBound D c k dt.1 dt.2
    LocalCkHolder k α (bilinBound D 1 k ad.1 ad.2 gi.1 gi.2).1
      (bilinBound D 1 k ad.1 ad.2 gi.1 gi.2).2 (fun x ↦ (A x)⁻¹ i j) W := by
  have hdt := LocalCkHolder.matrixDet hW_open hW_conv hW_bdd hα1 hA
  have had := LocalCkHolder.matrixAdjugate hW_open hW_conv hW_bdd hα1 hA i j
  have hdiv := had.div hW_open hW_conv hW_bdd hα1 hc hdt hdet_low
  refine hdiv.congr hW_open fun x hx ↦ ?_
  have hne : (A x).det ≠ 0 := by
    intro h0; have := hdet_low x hx; rw [h0, abs_zero] at this
    exact not_lt.2 this (NNReal.coe_pos.2 hc)
  have hinv := inv_eq_det_inv_smul_adjugate hne
  rw [hinv, Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]

/-- Recursive `(B, K)` bound for `x ↦ Real.log (g x)` when `c ≤ g x` (`c > 0`). -/
@[expose] def logBound (D c B₀ : ℝ≥0) : ℕ → ℝ≥0 → ℝ≥0 → ℝ≥0 × ℝ≥0
  | 0, _, K => (B₀, c⁻¹ * K)
  | k + 1, B, K =>
    let q := invBound D c k B (B * D)
    let dr := bilinBound D 1 k q.1 q.2 B K
    (max B₀ dr.1, dr.2)

/-- Uniform `LocalCkHolder` closure for `x ↦ Real.log (g x)` when `0 < c ≤ g x` and
`|Real.log (g x)| ≤ B₀` on a bounded convex open set `W`. -/
theorem LocalCkHolder.log {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {α c B₀ B K : ℝ≥0} {W : Set E}
    (hW_open : IsOpen W) (hW_conv : Convex ℝ W) (hW_bdd : Bornology.IsBounded W) (hα1 : α ≤ 1)
    (hc : 0 < c) {g : E → ℝ} (hg : LocalCkHolder k α B K g W)
    (hlow : ∀ x ∈ W, (c : ℝ) ≤ g x) (hlog_bnd : ∀ x ∈ W, |Real.log (g x)| ≤ B₀) :
    let D : ℝ≥0 := (Metric.diam W).toNNReal ^ ((1 : ℝ) - α)
    LocalCkHolder k α (logBound D c B₀ k B K).1 (logBound D c B₀ k B K).2
      (fun x ↦ Real.log (g x)) W := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := NNReal.coe_pos.2 hc
  have hpos : ∀ x ∈ W, 0 < g x := fun x hx ↦ lt_of_lt_of_le hc_pos (hlow x hx)
  have hne : ∀ x ∈ W, g x ≠ 0 := fun x hx ↦ (hpos x hx).ne'
  cases k with
  | zero =>
    refine ⟨hg.contDiffOn.log hne, fun r hr x hx ↦ ?_, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
    · have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
      subst hr0
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact hlog_bnd x hx
    · have hdist : dist (iteratedFDeriv ℝ 0 (fun z ↦ Real.log (g z)) x)
          (iteratedFDeriv ℝ 0 (fun z ↦ Real.log (g z)) y) = |Real.log (g x) - Real.log (g y)| := by
        rw [dist_eq_norm]
        have h1 : iteratedFDeriv ℝ 0 (fun z ↦ Real.log (g z)) x -
            iteratedFDeriv ℝ 0 (fun z ↦ Real.log (g z)) y =
            (continuousMultilinearCurryFin0 ℝ E ℝ).symm (Real.log (g x) - Real.log (g y)) := by
          ext v; simp
        rw [h1, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
      rw [hdist]
      have hlip : |Real.log (g x) - Real.log (g y)| ≤ (c : ℝ)⁻¹ * |g x - g y| := by
        have hconv : Convex ℝ (Ici (c : ℝ)) := convex_Ici (c : ℝ)
        have hd : ∀ t ∈ Ici (c : ℝ), HasDerivAt Real.log t⁻¹ t :=
          fun t ht ↦ Real.hasDerivAt_log (lt_of_lt_of_le hc_pos ht).ne'
        have hnm : ∀ t ∈ Ici (c : ℝ), ‖deriv Real.log t‖ ≤ (c : ℝ)⁻¹ := fun t ht ↦ by
          rw [(hd t ht).deriv, Real.norm_eq_abs, abs_inv,
            abs_of_pos (lt_of_lt_of_le hc_pos ht)]
          exact inv_anti₀ hc_pos ht
        have h := hconv.norm_image_sub_le_of_norm_deriv_le
          (fun t ht ↦ (hd t ht).differentiableAt) hnm (hlow y hy) (hlow x hx)
        simpa only [Real.norm_eq_abs] using h
      have hdg : |g x - g y| ≤ (K : ℝ) * dist x y ^ (α : ℝ) := by
        have h := hg.holder.dist_le hx hy
        have heq : dist (iteratedFDeriv ℝ 0 g x) (iteratedFDeriv ℝ 0 g y) = |g x - g y| := by
          rw [dist_eq_norm]
          have h1 : iteratedFDeriv ℝ 0 g x - iteratedFDeriv ℝ 0 g y =
              (continuousMultilinearCurryFin0 ℝ E ℝ).symm (g x - g y) := by ext v; simp
          rw [h1, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
        rwa [heq] at h
      dsimp only [logBound]
      push_cast
      calc |Real.log (g x) - Real.log (g y)|
          ≤ (c : ℝ)⁻¹ * |g x - g y| := hlip
        _ ≤ (c : ℝ)⁻¹ * ((K : ℝ) * dist x y ^ (α : ℝ)) :=
            mul_le_mul_of_nonneg_left hdg (inv_nonneg.2 hc_pos.le)
        _ = (c : ℝ)⁻¹ * (K : ℝ) * dist x y ^ (α : ℝ) := by ring
  | succ k =>
    have hg_k := hg.of_succ hW_open hW_conv hW_bdd hα1
    have hlow_abs : ∀ x ∈ W, (c : ℝ) ≤ |g x| := fun x hx ↦ (hlow x hx).trans (le_abs_self _)
    have hinv_k := hg_k.inv hW_open hW_conv hW_bdd hα1 hc hlow_abs
    let Lsm : ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := ContinuousLinearMap.lsmul ℝ ℝ
    have hLsm : ‖Lsm‖₊ ≤ 1 := by
      rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
        rw [one_mul]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun A ↦ by
          simp [Lsm, norm_smul]
    have hprod := LocalCkHolder.bilin hW_open hW_conv hW_bdd hα1 Lsm hLsm hinv_k
      (hg.toFDeriv hW_open)
    have hfderiv_eq : EqOn (fderiv ℝ (fun x ↦ Real.log (g x)))
        (fun x ↦ Lsm (g x)⁻¹ (fderiv ℝ g x)) W := fun x hx ↦ by
      have hfd := ((hg.contDiffOn.of_le (by exact_mod_cast Nat.succ_pos k)).differentiableOn
        one_ne_zero x hx).differentiableAt (hW_open.mem_nhds hx) |>.hasFDerivAt
      have hld : HasFDerivAt (fun y ↦ Real.log (g y)) ((g x)⁻¹ • fderiv ℝ g x) x :=
        (Real.hasDerivAt_log (hne x hx)).comp_hasFDerivAt x hfd
      rw [hld.fderiv]
      ext v
      simp [Lsm]
    have hdiff : DifferentiableOn ℝ (fun x ↦ Real.log (g x)) W :=
      ((hg.contDiffOn.of_le (by exact_mod_cast Nat.succ_pos k)).log hne).differentiableOn
        one_ne_zero
    have hB₀' : ∀ x ∈ W, ‖Real.log (g x)‖ ≤ (B₀ : ℝ≥0) := fun x hx ↦ by
      rw [Real.norm_eq_abs]; exact hlog_bnd x hx
    exact LocalCkHolder.of_fderiv hW_open hdiff hB₀' (hprod.congr hW_open hfderiv_eq)

end SchurComplement

end TauCeti.PDE

end
