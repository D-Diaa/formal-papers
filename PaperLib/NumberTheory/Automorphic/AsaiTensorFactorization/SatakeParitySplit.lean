module

public import PaperLib.NumberTheory.Automorphic.AsaiTensorFactorization.ConjugateSelfDual

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unitary Satake Eigenvalue Factorizations and Goldberg's Even/Odd Parity Dichotomy

Explicit diagonal-swap block determinant formulas for the even and odd twisted tensor (Asai)
operators, closed-form reverse characteristic polynomials on unitary Satake parameters
`satakeDiag n α`, anti-diagonal `(1 - X ^ 2) ^ (n / 2)` factorization, Goldberg's even/odd parity
dichotomy between $U(2r)$ and $U(2r + 1)$ at $X = \pm 1$ (Goldberg 1994, §§3–5, Theorem 5.1), and
concrete rational evaluations for $U(1)$, $U(2)$, $U(3)$, and $U(4)$.

## Main declarations

- `AsaiTensorFactorization.SatakeParitySplit.OffDiagUpper`,
  `AsaiTensorFactorization.SatakeParitySplit.diagOffDiagEquiv`,
  `AsaiTensorFactorization.SatakeParitySplit.det_one_sub_swapWeight`,
  `AsaiTensorFactorization.SatakeParitySplit.revCharPoly_asaiPlus_diagGL`,
  `AsaiTensorFactorization.SatakeParitySplit.revCharPoly_asaiMinus_diagGL`
- `AsaiTensorFactorization.SatakeParitySplit.satakeDiagVec`,
  `AsaiTensorFactorization.SatakeParitySplit.satakeDiag`,
  `AsaiTensorFactorization.SatakeParitySplit.thetaGL_satakeDiag`,
  `AsaiTensorFactorization.SatakeParitySplit.satakeFrobVec`,
  `AsaiTensorFactorization.SatakeParitySplit.offDiagRemPoly`,
  `AsaiTensorFactorization.SatakeParitySplit.satake_offDiag_factorization`
- `AsaiTensorFactorization.SatakeParitySplit.revCharPoly_asaiPlus_satakeDiag_even`,
  `AsaiTensorFactorization.SatakeParitySplit.revCharPoly_asaiMinus_satakeDiag_even`,
  `AsaiTensorFactorization.SatakeParitySplit.revCharPoly_asaiPlus_satakeDiag_odd`,
  `AsaiTensorFactorization.SatakeParitySplit.revCharPoly_asaiMinus_satakeDiag_odd`
- `AsaiTensorFactorization.SatakeParitySplit.rootMultiplicity_asai_even_eq`,
  `AsaiTensorFactorization.SatakeParitySplit.rootMultiplicity_asai_odd_succ`,
  `AsaiTensorFactorization.SatakeParitySplit.IsGenericSatakeParam`,
  `AsaiTensorFactorization.SatakeParitySplit.rootMultiplicity_one_asai_even`,
  `AsaiTensorFactorization.SatakeParitySplit.rootMultiplicity_one_asai_odd`
- `AsaiTensorFactorization.SatakeParitySplit.u1_rat_evaluation`,
  `AsaiTensorFactorization.SatakeParitySplit.u2_rat_evaluation`,
  `AsaiTensorFactorization.SatakeParitySplit.u3_rat_evaluation`,
  `AsaiTensorFactorization.SatakeParitySplit.u4_rat_evaluation`
-/

@[expose] public section

namespace AsaiTensorFactorization.SatakeParitySplit

open Matrix Polynomial AsaiTensorFactorization.ConjugateSelfDual
open scoped Kronecker

/-! ### 1. Diagonal-Swap Determinant Formula and Diagonal Asai Polynomials -/

section DiagonalAsai

/-- Strictly upper-triangular off-diagonal index pairs `{(i, j) : Fin n × Fin n | i < j}`. -/
abbrev OffDiagUpper (n : ℕ) : Type :=
  {p : Fin n × Fin n // p.1 < p.2}

/-- Canonical decomposition of `Fin n × Fin n` into the `n` diagonal indices `Fin n` and the
$\binom{n}{2}$ transposed $2$-element orbits `Fin 2 × OffDiagUpper n`. -/
def diagOffDiagEquiv (n : ℕ) : Fin n ⊕ (Fin 2 × OffDiagUpper n) ≃ Fin n × Fin n where
  toFun
    | Sum.inl i => (i, i)
    | Sum.inr (b, u) => if b = 0 then u.1 else u.1.swap
  invFun p :=
    if hlt : p.1 < p.2 then Sum.inr (0, ⟨p, hlt⟩)
    else if hgt : p.2 < p.1 then Sum.inr (1, ⟨p.swap, hgt⟩)
    else Sum.inl p.1
  left_inv x := by
    rcases x with i | ⟨b, ⟨⟨i, j⟩, hij⟩⟩
    · simp
    · fin_cases b
      · simp [hij]
      · have hnot : ¬ j < i := Nat.not_lt.mpr (le_of_lt hij)
        simp [hnot, hij]
  right_inv := by
    rintro ⟨i, j⟩
    by_cases hlt : i < j
    · simp [hlt]
    · by_cases hgt : j < i
      · simp [hlt, hgt]
      · have hij : i = j := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        subst hij
        simp

/-- Master $1\times 1 \oplus 2\times 2$ block determinant formula for a weighted swap perturbation
`M p q = (if p = q then 1 else 0) - (if p.swap = q then w p else 0)`. -/
theorem det_one_sub_swapWeight {n : ℕ} {R : Type*} [CommRing R] (w : Fin n × Fin n → R) :
    Matrix.det (Matrix.of fun p q : Fin n × Fin n ↦
        (if p = q then (1 : R) else 0) - (if p.swap = q then w p else 0)) =
      (∏ i : Fin n, (1 - w (i, i))) *
        (∏ u : OffDiagUpper n, (1 - w u.1 * w u.1.swap)) := by
  let M : Matrix (Fin n × Fin n) (Fin n × Fin n) R :=
    Matrix.of fun p q ↦ (if p = q then 1 else 0) - (if p.swap = q then w p else 0)
  let B : OffDiagUpper n → Matrix (Fin 2) (Fin 2) R := fun u ↦
    Matrix.of fun a b ↦
      if a = 0 then (if b = 0 then 1 else -w u.1)
      else (if b = 0 then -w u.1.swap else 1)
  have hM_zero : ∀ p q : Fin n × Fin n, p ≠ q → p.swap ≠ q → M p q = 0 := by
    intro p q h1 h2
    simp [M, h1, h2]
  have hreind : Matrix.reindex (diagOffDiagEquiv n).symm (diagOffDiagEquiv n).symm M =
      Matrix.fromBlocks (Matrix.diagonal fun i : Fin n ↦ 1 - w (i, i)) 0 0
        (Matrix.blockDiagonal B) := by
    ext r c
    rcases r with i | ⟨a, ⟨⟨i₁, j₁⟩, h₁⟩⟩
    · rcases c with j | ⟨b, ⟨⟨i₂, j₂⟩, h₂⟩⟩
      · by_cases hij : i = j
        · subst hij
          simp [M, diagOffDiagEquiv]
        · simp [M, diagOffDiagEquiv, hij]
      · have hne_col : ∀ p : Fin n × Fin n, p.1 < p.2 → (i, i) ≠ p ∧ (i, i) ≠ p.swap := by
          rintro ⟨x, y⟩ hxy
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · injection h with hx hy
            exact ne_of_lt hxy (hx.symm.trans hy)
          · injection h with hx hy
            exact ne_of_lt hxy (hy.symm.trans hx)
        obtain ⟨hc1, hc2⟩ := hne_col (i₂, j₂) h₂
        fin_cases b
        · exact hM_zero (i, i) (i₂, j₂) hc1 hc1
        · exact hM_zero (i, i) (j₂, i₂) hc2 hc2
    · rcases c with j | ⟨b, ⟨⟨i₂, j₂⟩, h₂⟩⟩
      · have hne_row : ∀ p : Fin n × Fin n, p.1 < p.2 → p ≠ (j, j) ∧ p.swap ≠ (j, j) := by
          rintro ⟨x, y⟩ hxy
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · injection h with hx hy
            exact ne_of_lt hxy (hx.trans hy.symm)
          · injection h with hx hy
            exact ne_of_lt hxy (hy.trans hx.symm)
        obtain ⟨hr1, hr2⟩ := hne_row (i₁, j₁) h₁
        fin_cases a
        · exact hM_zero (i₁, j₁) (j, j) hr1 hr2
        · exact hM_zero (j₁, i₁) (j, j) hr2 hr1
      · by_cases hu : (⟨(i₁, j₁), h₁⟩ : OffDiagUpper n) = ⟨(i₂, j₂), h₂⟩
        · cases hu
          have hswap1 : (i₁, j₁) ≠ (j₁, i₁) := by
            intro heq
            injection heq with hij _
            exact ne_of_lt h₁ hij
          have hswap2 : (j₁, i₁) ≠ (i₁, j₁) := Ne.symm hswap1
          fin_cases a
          · fin_cases b
            · simp [M, B, diagOffDiagEquiv, hswap2]
            · simp [M, B, diagOffDiagEquiv, hswap1]
          · fin_cases b
            · simp [M, B, diagOffDiagEquiv, hswap2]
            · simp [M, B, diagOffDiagEquiv, hswap1]
        · have hpair_ne : (i₁, j₁) ≠ (i₂, j₂) := fun heq ↦ hu (Subtype.ext heq)
          have hcross1 : (i₁, j₁) ≠ (j₂, i₂) := by
            intro heq
            injection heq with hi hj
            exact lt_asymm h₁ (hi ▸ hj ▸ h₂)
          have hcross2 : (j₁, i₁) ≠ (i₂, j₂) := by
            intro heq
            injection heq with hi hj
            exact lt_asymm h₁ (hj ▸ hi ▸ h₂)
          have hswap_ne : (j₁, i₁) ≠ (j₂, i₂) := by
            intro heq
            apply hpair_ne
            injection heq with hi hj
            exact Prod.ext hj hi
          fin_cases a
          · fin_cases b
            · rw [Matrix.fromBlocks_apply₂₂, Matrix.blockDiagonal_apply_ne _ _ _ hu]
              exact hM_zero (i₁, j₁) (i₂, j₂) hpair_ne hcross2
            · rw [Matrix.fromBlocks_apply₂₂, Matrix.blockDiagonal_apply_ne _ _ _ hu]
              exact hM_zero (i₁, j₁) (j₂, i₂) hcross1 hswap_ne
          · fin_cases b
            · rw [Matrix.fromBlocks_apply₂₂, Matrix.blockDiagonal_apply_ne _ _ _ hu]
              exact hM_zero (j₁, i₁) (i₂, j₂) hcross2 hpair_ne
            · rw [Matrix.fromBlocks_apply₂₂, Matrix.blockDiagonal_apply_ne _ _ _ hu]
              exact hM_zero (j₁, i₁) (j₂, i₂) hswap_ne hcross1
  have hdet_eq : M.det =
      (Matrix.reindex (diagOffDiagEquiv n).symm (diagOffDiagEquiv n).symm M).det := by
    rw [Matrix.det_reindex_self]
  rw [hdet_eq, hreind, Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal, Matrix.det_blockDiagonal]
  congr 1
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  simp [B, Matrix.det_fin_two]

variable {n : ℕ} {C : Type*} [CommRing C]

/-- Closed-form reverse characteristic polynomial of `asaiPlus (diagGL β) (diagGL γ)`. -/
theorem revCharPoly_asaiPlus_diagGL (β γ : Fin n → Cˣ) :
    revCharPoly (asaiPlus (diagGL β) (diagGL γ)).val =
      (∏ i : Fin n, (1 - Polynomial.C (β i * γ i).val * Polynomial.X)) *
        (∏ u : OffDiagUpper n,
          (1 - Polynomial.C ((β u.1.1 * γ u.1.1) * (β u.1.2 * γ u.1.2)).val *
            Polynomial.X ^ 2)) := by
  rw [revCharPoly_def]
  let w : Fin n × Fin n → C[X] :=
    fun p ↦ Polynomial.C ((β p.1).val * (γ p.2).val) * Polynomial.X
  have hmat : (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) C[X]) -
        (Polynomial.X : C[X]) • (asaiPlus (diagGL β) (diagGL γ)).val.map Polynomial.C =
      Matrix.of (fun p q ↦
        (if p = q then (1 : C[X]) else 0) - (if p.swap = q then w p else 0)) := by
    refine Matrix.ext fun p q ↦ ?_
    have hentry : (asaiPlus (diagGL β) (diagGL γ)).val p q =
        if p.swap = q then (β p.1).val * (γ p.2).val else 0 := by
      rw [val_asaiPlus, val_diagGL, val_diagGL, Matrix.diagonal_kronecker_diagonal,
        Matrix.diagonal_mul]
      simp [swapMat_apply]
    rw [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply, hentry,
      Matrix.of_apply]
    by_cases hs : p.swap = q
    · simp only [hs, ↓reduceIte, smul_eq_mul, w]
      ring
    · simp [hs]
  rw [hmat, det_one_sub_swapWeight w]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [w]
  · refine Finset.prod_congr rfl fun u _ ↦ ?_
    simp only [w, Prod.fst_swap, Prod.snd_swap, Units.val_mul, Polynomial.C_mul]
    ring

/-- Closed-form reverse characteristic polynomial of `asaiMinus (diagGL β) (diagGL γ)`, deduced
from `revCharPoly_asaiPlus_diagGL` via `X ↦ -X`. -/
theorem revCharPoly_asaiMinus_diagGL (β γ : Fin n → Cˣ) :
    revCharPoly (asaiMinus (diagGL β) (diagGL γ)).val =
      (∏ i : Fin n, (1 + Polynomial.C (β i * γ i).val * Polynomial.X)) *
        (∏ u : OffDiagUpper n,
          (1 - Polynomial.C ((β u.1.1 * γ u.1.1) * (β u.1.2 * γ u.1.2)).val *
            Polynomial.X ^ 2)) := by
  rw [revCharPoly_asaiMinus_eq_comp_neg, revCharPoly_asaiPlus_diagGL, Polynomial.mul_comp,
    Polynomial.prod_comp, Polynomial.prod_comp]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [sub_neg_eq_add]
  · refine Finset.prod_congr rfl fun u _ ↦ ?_
    simp

end DiagonalAsai

/-! ### 2. Unitary Satake Diagonal Parameters and Anti-Diagonal Pair Factorization -/

section UnitarySatake

variable {C : Type*} [CommRing C]

/-- Unitary Satake diagonal vector placing `α k` in the first `r = n / 2` entries and `1` in the
remaining `n - r` entries (Goldberg 1994, §3). -/
def satakeDiagVec (n : ℕ) (α : Fin (n / 2) → Cˣ) (i : Fin n) : Cˣ :=
  if h : (i : ℕ) < n / 2 then α ⟨i, h⟩ else 1

/-- Unitary Satake diagonal matrix `satakeDiag n α ∈ GL_n(C)`. -/
def satakeDiag (n : ℕ) (α : Fin (n / 2) → Cˣ) : Matrix.GeneralLinearGroup (Fin n) C :=
  diagGL (satakeDiagVec n α)

/-- `thetaGL (satakeDiag n α)` places `1` in the first `n - n / 2` diagonal entries and
`(α k)⁻¹` in the last `n / 2` diagonal entries. -/
theorem thetaGL_satakeDiag (n : ℕ) (α : Fin (n / 2) → Cˣ) :
    thetaGL (satakeDiag n α) =
      diagGL (fun i : Fin n ↦
        if h : (Fin.rev i : ℕ) < n / 2 then (α ⟨Fin.rev i, h⟩)⁻¹ else 1) := by
  rw [satakeDiag, thetaGL_diagGL]
  congr 1
  funext i
  dsimp only [satakeDiagVec]
  by_cases h : (Fin.rev i : ℕ) < n / 2
  · rw [dite_eq_left h, dite_eq_left h]
  · rw [dite_eq_right h, dite_eq_right h, inv_one]

/-- Base-changed Frobenius diagonal vector `μ_i = β_i * γ_i` of
`satakeDiag n α * thetaGL (satakeDiag n α)`. -/
def satakeFrobVec (n : ℕ) (α : Fin (n / 2) → Cˣ) (i : Fin n) : Cˣ :=
  satakeDiagVec n α i * (satakeDiagVec n α (Fin.rev i))⁻¹

/-- Matrix identity `satakeDiag n α * thetaGL (satakeDiag n α) = diagGL (satakeFrobVec n α)`. -/
@[simp]
theorem satakeDiag_mul_thetaGL (n : ℕ) (α : Fin (n / 2) → Cˣ) :
    satakeDiag n α * thetaGL (satakeDiag n α) = diagGL (satakeFrobVec n α) := by
  rw [satakeDiag, thetaGL_diagGL, diagGL_mul]
  rfl

/-- Anti-diagonal self-reciprocity `μ (Fin.rev i) = (μ i)⁻¹` for `satakeFrobVec n α`. -/
@[simp]
theorem satakeFrobVec_rev (n : ℕ) (α : Fin (n / 2) → Cˣ) (i : Fin n) :
    satakeFrobVec n α (Fin.rev i) = (satakeFrobVec n α i)⁻¹ := by
  simp [satakeFrobVec, Fin.rev_rev, _root_.mul_inv_rev, mul_comm]

/-- First `r = n / 2` entries of `satakeFrobVec n α` equal `α k`. -/
@[simp]
theorem satakeFrobVec_of_lt (n : ℕ) (α : Fin (n / 2) → Cˣ) (k : Fin (n / 2)) :
    satakeFrobVec n α ⟨k, by omega⟩ = α k := by
  have hlt : (k : ℕ) < n / 2 := k.isLt
  have hrev : ¬ (Fin.rev (⟨k, by omega⟩ : Fin n) : ℕ) < n / 2 := by
    simp only [Fin.val_rev]
    omega
  rw [satakeFrobVec, satakeDiagVec, satakeDiagVec, dite_eq_left hlt, dite_eq_right hrev, inv_one,
    mul_one]

/-- Last `r = n / 2` entries `Fin.rev ⟨k, _⟩` of `satakeFrobVec n α` equal `(α k)⁻¹`. -/
theorem satakeFrobVec_rev_of_lt (n : ℕ) (α : Fin (n / 2) → Cˣ) (k : Fin (n / 2)) :
    satakeFrobVec n α (Fin.rev ⟨k, by omega⟩) = (α k)⁻¹ := by
  rw [satakeFrobVec_rev, satakeFrobVec_of_lt]

/-- For odd rank `n = 2 * r + 1`, the middle index `r` of `satakeFrobVec` equals `1`. -/
@[simp]
theorem satakeFrobVec_odd_mid (r : ℕ) (α : Fin ((2 * r + 1) / 2) → Cˣ) :
    satakeFrobVec (2 * r + 1) α ⟨r, by omega⟩ = 1 := by
  have hnot : ¬ r < (2 * r + 1) / 2 := by omega
  have hrev : ¬ (Fin.rev (⟨r, by omega⟩ : Fin (2 * r + 1)) : ℕ) < (2 * r + 1) / 2 := by
    simp only [Fin.val_rev]
    omega
  rw [satakeFrobVec, satakeDiagVec, satakeDiagVec, dite_eq_right hnot, dite_eq_right hrev, inv_one,
    mul_one]

/-- Polynomial product over non-anti-diagonal upper off-diagonal pairs `(i < j, j ≠ Fin.rev i)`. -/
noncomputable def offDiagRemPoly (n : ℕ) (α : Fin (n / 2) → Cˣ) : C[X] :=
  ∏ u : {u : OffDiagUpper n // u.1.2 ≠ Fin.rev u.1.1},
    (1 - Polynomial.C (satakeFrobVec n α u.1.1.1 * satakeFrobVec n α u.1.1.2).val *
      Polynomial.X ^ 2)

/-- Evaluating `offDiagRemPoly n α` at `X = 0` yields `1`. -/
@[simp]
theorem offDiagRemPoly_eval_zero (n : ℕ) (α : Fin (n / 2) → Cˣ) :
    (offDiagRemPoly n α).eval 0 = 1 := by
  simp [offDiagRemPoly, Polynomial.eval_prod]

/-- `offDiagRemPoly n α` is invariant under `X ↦ -X`. -/
@[simp]
theorem offDiagRemPoly_comp_neg (n : ℕ) (α : Fin (n / 2) → Cˣ) :
    (offDiagRemPoly n α).comp (-Polynomial.X) = offDiagRemPoly n α := by
  rw [offDiagRemPoly, Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  simp

/-- Bijection between `Fin (n / 2)` and the anti-diagonal upper pairs
`{u : OffDiagUpper n // u.1.2 = Fin.rev u.1.1}`. -/
def antiDiagUpperEquiv (n : ℕ) :
    Fin (n / 2) ≃ {u : OffDiagUpper n // u.1.2 = Fin.rev u.1.1} where
  toFun k :=
    ⟨⟨(⟨k, by omega⟩, Fin.rev ⟨k, by omega⟩), by
      change (k : ℕ) < (Fin.rev (⟨k, by omega⟩ : Fin n) : ℕ)
      simp only [Fin.val_rev]
      have hk := k.isLt
      omega⟩, rfl⟩
  invFun u :=
    ⟨u.1.1.1, by
      have hlt : (u.1.1.1 : ℕ) < (u.1.1.2 : ℕ) := u.1.2
      have heq : u.1.1.2 = Fin.rev u.1.1.1 := u.2
      rw [heq, Fin.val_rev] at hlt
      omega⟩
  left_inv k := Fin.ext rfl
  right_inv := by
    rintro ⟨⟨⟨i, j⟩, hij⟩, hrev⟩
    ext1
    ext1
    exact Prod.ext rfl hrev.symm

/-- **Anti-Diagonal Pair Factorization**: the `r = n / 2` anti-diagonal pairs `(k, Fin.rev k)`
contribute `(1 - X ^ 2) ^ (n / 2)` to the off-diagonal product for every `n : ℕ`. -/
theorem satake_offDiag_factorization (n : ℕ) (α : Fin (n / 2) → Cˣ) :
    (∏ u : OffDiagUpper n,
      (1 - Polynomial.C (satakeFrobVec n α u.1.1 * satakeFrobVec n α u.1.2).val *
        Polynomial.X ^ 2)) =
      (1 - Polynomial.X ^ 2) ^ (n / 2) * offDiagRemPoly n α := by
  let f : OffDiagUpper n → C[X] := fun u ↦
    1 - Polynomial.C (satakeFrobVec n α u.1.1 * satakeFrobVec n α u.1.2).val * Polynomial.X ^ 2
  have hsplit : (∏ u : OffDiagUpper n, f u) =
      (∏ u : {u : OffDiagUpper n // u.1.2 = Fin.rev u.1.1}, f u.1) *
        (∏ u : {u : OffDiagUpper n // u.1.2 ≠ Fin.rev u.1.1}, f u.1) := by
    rw [← (Equiv.sumCompl (fun u : OffDiagUpper n ↦ u.1.2 = Fin.rev u.1.1)).prod_comp f,
      Fintype.prod_sum_type]
    rfl
  rw [hsplit]
  congr 1
  rw [← (antiDiagUpperEquiv n).prod_comp]
  have hconst : ∀ k : Fin (n / 2), f (antiDiagUpperEquiv n k).1 = 1 - Polynomial.X ^ 2 := by
    intro k
    dsimp only [f]
    rw [(antiDiagUpperEquiv n k).2, satakeFrobVec_rev, mul_inv_cancel, Units.val_one,
      Polynomial.C_1, one_mul]
  simp [hconst, Finset.prod_const, Finset.card_univ]

end UnitarySatake

/-! ### 3. Goldberg's Even/Odd Parity Dichotomy ($U(2r)$ vs $U(2r + 1)$) -/

section ParityDichotomy

variable {C : Type*} [CommRing C]

/-- Equivalence partitioning `Fin (2 * r)` into the first `r` indices and their `Fin.rev` images. -/
private def finEvenSplitEquiv (r : ℕ) :
    Fin ((2 * r) / 2) ⊕ Fin ((2 * r) / 2) ≃ Fin (2 * r) where
  toFun
    | Sum.inl k => ⟨k, by omega⟩
    | Sum.inr k => Fin.rev ⟨k, by omega⟩
  invFun i :=
    if h : (i : ℕ) < (2 * r) / 2 then Sum.inl ⟨i, h⟩
    else Sum.inr ⟨Fin.rev i, by
      have hi := i.isLt
      rw [Fin.val_rev]
      omega⟩
  left_inv x := by
    rcases x with k | k
    · dsimp only
      exact dite_eq_left k.isLt
    · dsimp only
      have hk := k.isLt
      have hnot : ¬ (Fin.rev (⟨k, by omega⟩ : Fin (2 * r)) : ℕ) < (2 * r) / 2 := by
        simp only [Fin.val_rev]
        omega
      rw [dite_eq_right hnot]
      congr 1
      ext
      simp [Fin.rev_rev]
  right_inv i := by
    dsimp only
    by_cases h : (i : ℕ) < (2 * r) / 2
    · rw [dite_eq_left h]
    · rw [dite_eq_right h]
      exact Fin.rev_rev i

/-- Equivalence partitioning `Fin (2 * r + 1)` into `r`, the first `r` indices, and `Fin.rev`. -/
private def finOddSplitEquiv (r : ℕ) :
    Unit ⊕ (Fin ((2 * r + 1) / 2) ⊕ Fin ((2 * r + 1) / 2)) ≃ Fin (2 * r + 1) where
  toFun
    | Sum.inl () => ⟨r, by omega⟩
    | Sum.inr (Sum.inl k) => ⟨k, by omega⟩
    | Sum.inr (Sum.inr k) => Fin.rev ⟨k, by omega⟩
  invFun i :=
    if hlt : (i : ℕ) < (2 * r + 1) / 2 then Sum.inr (Sum.inl ⟨i, hlt⟩)
    else if hmid : (i : ℕ) = r then Sum.inl ()
    else Sum.inr (Sum.inr ⟨Fin.rev i, by
      have hi := i.isLt
      rw [Fin.val_rev]
      omega⟩)
  left_inv x := by
    rcases x with ⟨⟩ | (k | k)
    · dsimp only
      have hnot : ¬ r < (2 * r + 1) / 2 := by omega
      rw [dite_eq_right hnot, dite_eq_left (rfl : r = r)]
    · dsimp only
      exact dite_eq_left k.isLt
    · dsimp only
      have hk := k.isLt
      have hnot : ¬ (Fin.rev (⟨k, by omega⟩ : Fin (2 * r + 1)) : ℕ) < (2 * r + 1) / 2 := by
        simp only [Fin.val_rev]
        omega
      have hne : (Fin.rev (⟨k, by omega⟩ : Fin (2 * r + 1)) : ℕ) ≠ r := by
        simp only [Fin.val_rev]
        omega
      rw [dite_eq_right hnot, dite_eq_right hne]
      congr 2
      ext
      simp [Fin.rev_rev]
  right_inv i := by
    dsimp only
    by_cases hlt : (i : ℕ) < (2 * r + 1) / 2
    · rw [dite_eq_left hlt]
    · rw [dite_eq_right hlt]
      by_cases hmid : (i : ℕ) = r
      · rw [dite_eq_left hmid]
        exact Fin.ext hmid.symm
      · rw [dite_eq_right hmid]
        exact Fin.rev_rev i

/-- **Even-Rank $U(2r)$ Asai⁺ Polynomial Factorization** (Goldberg 1994, §5). -/
theorem revCharPoly_asaiPlus_satakeDiag_even (r : ℕ) (α : Fin ((2 * r) / 2) → Cˣ) :
    revCharPoly (asaiPlus (satakeDiag (2 * r) α) (thetaGL (satakeDiag (2 * r) α))).val =
      (∏ k : Fin ((2 * r) / 2),
        (1 - Polynomial.C (α k).val * Polynomial.X) *
          (1 - Polynomial.C ((α k)⁻¹).val * Polynomial.X)) *
        ((1 - Polynomial.X ^ 2) ^ r * offDiagRemPoly (2 * r) α) := by
  have hpow_r : ((1 : C[X]) - Polynomial.X ^ 2) ^ ((2 * r) / 2) =
      (1 - Polynomial.X ^ 2) ^ r := by
    congr 1
    omega
  rw [satakeDiag, thetaGL_diagGL, revCharPoly_asaiPlus_diagGL]
  have hfrob : ∀ i : Fin (2 * r),
      satakeDiagVec (2 * r) α i * (satakeDiagVec (2 * r) α (Fin.rev i))⁻¹ =
        satakeFrobVec (2 * r) α i := fun _ ↦ rfl
  simp_rw [hfrob]
  rw [satake_offDiag_factorization, hpow_r]
  congr 1
  rw [← (finEvenSplitEquiv r).prod_comp, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp [finEvenSplitEquiv, satakeFrobVec_of_lt]

/-- **Even-Rank $U(2r)$ Asai⁻ Polynomial Factorization** (Goldberg 1994, §5). -/
theorem revCharPoly_asaiMinus_satakeDiag_even (r : ℕ) (α : Fin ((2 * r) / 2) → Cˣ) :
    revCharPoly (asaiMinus (satakeDiag (2 * r) α) (thetaGL (satakeDiag (2 * r) α))).val =
      (∏ k : Fin ((2 * r) / 2),
        (1 + Polynomial.C (α k).val * Polynomial.X) *
          (1 + Polynomial.C ((α k)⁻¹).val * Polynomial.X)) *
        ((1 - Polynomial.X ^ 2) ^ r * offDiagRemPoly (2 * r) α) := by
  rw [revCharPoly_asaiMinus_eq_comp_neg, revCharPoly_asaiPlus_satakeDiag_even,
    Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.prod_comp, offDiagRemPoly_comp_neg]
  congr 1
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [sub_neg_eq_add]
  · simp

/-- **Odd-Rank $U(2r + 1)$ Asai⁺ Polynomial Factorization**: the middle index `(r, r)` contributes
an extra `(1 - X)` factor (Goldberg 1994, Theorem 5.1). -/
theorem revCharPoly_asaiPlus_satakeDiag_odd (r : ℕ) (α : Fin ((2 * r + 1) / 2) → Cˣ) :
    revCharPoly (asaiPlus (satakeDiag (2 * r + 1) α) (thetaGL (satakeDiag (2 * r + 1) α))).val =
      (1 - Polynomial.X) *
        (∏ k : Fin ((2 * r + 1) / 2),
          (1 - Polynomial.C (α k).val * Polynomial.X) *
            (1 - Polynomial.C ((α k)⁻¹).val * Polynomial.X)) *
        ((1 - Polynomial.X ^ 2) ^ r * offDiagRemPoly (2 * r + 1) α) := by
  have hpow_r : ((1 : C[X]) - Polynomial.X ^ 2) ^ ((2 * r + 1) / 2) =
      (1 - Polynomial.X ^ 2) ^ r := by
    congr 1
    omega
  rw [satakeDiag, thetaGL_diagGL, revCharPoly_asaiPlus_diagGL]
  have hfrob : ∀ i : Fin (2 * r + 1),
      satakeDiagVec (2 * r + 1) α i * (satakeDiagVec (2 * r + 1) α (Fin.rev i))⁻¹ =
        satakeFrobVec (2 * r + 1) α i := fun _ ↦ rfl
  simp_rw [hfrob]
  rw [satake_offDiag_factorization, hpow_r]
  congr 1
  rw [← (finOddSplitEquiv r).prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type,
    ← Finset.prod_mul_distrib]
  congr 1
  · simp [finOddSplitEquiv, satakeFrobVec_odd_mid]
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [finOddSplitEquiv, satakeFrobVec_of_lt]

/-- **Odd-Rank $U(2r + 1)$ Asai⁻ Polynomial Factorization**: the middle index `(r, r)` contributes
an extra `(1 + X)` factor (Goldberg 1994, Theorem 5.1). -/
theorem revCharPoly_asaiMinus_satakeDiag_odd (r : ℕ) (α : Fin ((2 * r + 1) / 2) → Cˣ) :
    revCharPoly (asaiMinus (satakeDiag (2 * r + 1) α) (thetaGL (satakeDiag (2 * r + 1) α))).val =
      (1 + Polynomial.X) *
        (∏ k : Fin ((2 * r + 1) / 2),
          (1 + Polynomial.C (α k).val * Polynomial.X) *
            (1 + Polynomial.C ((α k)⁻¹).val * Polynomial.X)) *
        ((1 - Polynomial.X ^ 2) ^ r * offDiagRemPoly (2 * r + 1) α) := by
  rw [revCharPoly_asaiMinus_eq_comp_neg, revCharPoly_asaiPlus_satakeDiag_odd,
    Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.prod_comp,
    offDiagRemPoly_comp_neg]
  congr 1
  · congr 1
    · simp [sub_neg_eq_add]
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp [sub_neg_eq_add]
  · simp

/-- Generic regular unitary Satake parameter condition: each `α k ≠ ±1` and distinct coordinates
satisfy `α j ≠ α k` and `α j * α k ≠ 1` (vacuous second clause for `n ≤ 3`). -/
def IsGenericSatakeParam (n : ℕ) (α : Fin (n / 2) → Cˣ) : Prop :=
  (∀ k : Fin (n / 2), (α k).val ≠ 1 ∧ (α k).val ≠ -1) ∧
    (∀ j k : Fin (n / 2), j ≠ k → α j ≠ α k ∧ α j * α k ≠ 1)

/-- For `n ≤ 3` (`U(1), U(2), U(3)`), `IsGenericSatakeParam n α` reduces to `α k ≠ ±1`. -/
theorem isGenericSatakeParam_iff_of_le_three {n : ℕ} (hn : n ≤ 3) (α : Fin (n / 2) → Cˣ) :
    IsGenericSatakeParam n α ↔ ∀ k : Fin (n / 2), (α k).val ≠ 1 ∧ (α k).val ≠ -1 := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun j k hjk ↦ ?_⟩⟩
  exfalso
  apply hjk
  ext
  have hj := j.isLt
  have hk := k.isLt
  omega

/-- Root multiplicity under `X ↦ -X` negates the evaluation point. -/
private theorem rootMultiplicity_comp_neg_X (p : C[X]) (x : C) :
    (p.comp (-Polynomial.X)).rootMultiplicity x = p.rootMultiplicity (-x) := by
  have h1 := Polynomial.rootMultiplicity_comp_C_mul_X_add_C p (-1) 0 x isUnit_one.neg
  have hrew : Polynomial.C (-1 : C) * Polynomial.X + Polynomial.C 0 = -Polynomial.X := by simp
  have hval : (-1 : C) * x + 0 = -x := by ring
  rwa [hrew, hval] at h1

/-- Root multiplicity of `asaiMinus` at `x` equals root multiplicity of `asaiPlus` at `-x`. -/
theorem rootMultiplicity_asaiMinus_eq_asaiPlus_neg {n : ℕ}
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) (x : C) :
    (revCharPoly (asaiMinus g₁ g₂).val).rootMultiplicity x =
      (revCharPoly (asaiPlus g₁ g₂).val).rootMultiplicity (-x) := by
  rw [revCharPoly_asaiMinus_eq_comp_neg, rootMultiplicity_comp_neg_X]

section DomainMultiplicity

variable [IsDomain C]

/-- Over an integral domain with `(2 : C) ≠ 0`, `1 - X` has root multiplicity `1` at `1` and `0`
at `-1`. -/
private theorem rootMultiplicity_one_sub_X (h2 : (2 : C) ≠ 0) :
    (1 - (Polynomial.X : C[X])).rootMultiplicity 1 = 1 ∧
      (1 - (Polynomial.X : C[X])).rootMultiplicity (-1) = 0 := by
  have hlin : (1 - (Polynomial.X : C[X])) =
      Polynomial.C (-1 : C) * (Polynomial.X - Polynomial.C 1) := by
    rw [map_neg, map_one]
    ring
  refine ⟨?_, ?_⟩
  · rw [hlin, Polynomial.rootMultiplicity_C_mul (neg_ne_zero.mpr one_ne_zero),
      Polynomial.rootMultiplicity_X_sub_C_self]
  · apply Polynomial.rootMultiplicity_eq_zero
    simpa [sub_neg_eq_add, one_add_one_eq_two] using h2

/-- Over an integral domain with `(2 : C) ≠ 0`, `(1 - X ^ 2) ^ r` has root multiplicity `r` at
both `X = 1` and `X = -1`. -/
theorem rootMultiplicity_one_sub_X_sq_pow (h2 : (2 : C) ≠ 0) (r : ℕ) :
    ((1 - (Polynomial.X : C[X]) ^ 2) ^ r).rootMultiplicity 1 = r ∧
      ((1 - (Polynomial.X : C[X]) ^ 2) ^ r).rootMultiplicity (-1) = r := by
  obtain ⟨hm1, hm_neg1⟩ := rootMultiplicity_one_sub_X h2
  have hcomp : (1 + (Polynomial.X : C[X])) =
      ((1 : C[X]) - Polynomial.X).comp (-Polynomial.X) := by
    simp
  have hp1 : (1 + (Polynomial.X : C[X])).rootMultiplicity 1 = 0 := by
    rw [hcomp, rootMultiplicity_comp_neg_X, hm_neg1]
  have hp_neg1 : (1 + (Polynomial.X : C[X])).rootMultiplicity (-1) = 1 := by
    rw [hcomp, rootMultiplicity_comp_neg_X, neg_neg, hm1]
  have h1m_ne : (1 - (Polynomial.X : C[X])) ≠ 0 := fun h0 ↦ by
    simpa using congrArg (Polynomial.eval 0) h0
  have h1p_ne : (1 + (Polynomial.X : C[X])) ≠ 0 := fun h0 ↦ by
    simpa using congrArg (Polynomial.eval 0) h0
  have hsq_eq : (1 - (Polynomial.X : C[X]) ^ 2) = (1 - Polynomial.X) * (1 + Polynomial.X) := by
    ring
  have hsq_ne : (1 - (Polynomial.X : C[X]) ^ 2) ≠ 0 := hsq_eq ▸ mul_ne_zero h1m_ne h1p_ne
  induction r with
  | zero => simp
  | succ k ih =>
      have hpow_ne := pow_ne_zero k hsq_ne
      refine ⟨?_, ?_⟩
      · rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero hpow_ne hsq_ne), ih.1,
          hsq_eq, Polynomial.rootMultiplicity_mul (mul_ne_zero h1m_ne h1p_ne), hm1, hp1]
      · rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero hpow_ne hsq_ne), ih.2,
          hsq_eq, Polynomial.rootMultiplicity_mul (mul_ne_zero h1m_ne h1p_ne), hm_neg1, hp_neg1]

/-- Non-vanishing of the `Asai⁺` diagonal Satake pair product at `X = ±1` when `α k ≠ ±1`. -/
private theorem diagSatakePlus_eval_pm_one_ne_zero {m : ℕ} {α : Fin m → Cˣ}
    (hα : ∀ k : Fin m, (α k).val ≠ 1 ∧ (α k).val ≠ -1) :
    (∏ k : Fin m, (1 - Polynomial.C (α k).val * Polynomial.X) *
      (1 - Polynomial.C ((α k)⁻¹).val * Polynomial.X)).eval 1 ≠ 0 ∧
    (∏ k : Fin m, (1 - Polynomial.C (α k).val * Polynomial.X) *
      (1 - Polynomial.C ((α k)⁻¹).val * Polynomial.X)).eval (-1) ≠ 0 := by
  have hinv1 : ∀ k : Fin m, ((α k)⁻¹).val ≠ 1 := fun k heq ↦
    (hα k).1 (congrArg Units.val (inv_eq_one.mp (Units.ext heq)))
  have hinv_neg1 : ∀ k : Fin m, ((α k)⁻¹).val ≠ -1 := by
    intro k heq
    apply (hα k).2
    have hmul : (α k).val * ((α k)⁻¹).val = 1 := Units.mul_inv (α k)
    rw [heq, mul_neg_one] at hmul
    exact neg_eq_iff_eq_neg.mp hmul
  have hsub1 : ∀ x : C, x ≠ 1 → 1 - x ≠ 0 := fun x hx h0 ↦ hx (sub_eq_zero.mp h0).symm
  have hadd1 : ∀ x : C, x ≠ -1 → 1 + x ≠ 0 := fun x hx h0 ↦ hx (eq_neg_of_add_eq_zero_right h0)
  refine ⟨?_, ?_⟩
  · rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ by
      simpa using mul_ne_zero (hsub1 _ (hα k).1) (hsub1 _ (hinv1 k))
  · rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ by
      simpa [sub_neg_eq_add] using mul_ne_zero (hadd1 _ (hα k).2) (hadd1 _ (hinv_neg1 k))

/-- `offDiagRemPoly n α` has equal root multiplicity at `1` and `-1` and is always non-zero. -/
private theorem offDiagRemPoly_ne_zero_and_symm (n : ℕ) (α : Fin (n / 2) → Cˣ) :
    offDiagRemPoly n α ≠ 0 ∧
      (offDiagRemPoly n α).rootMultiplicity (-1) = (offDiagRemPoly n α).rootMultiplicity 1 := by
  refine ⟨fun h0 ↦ by simpa [h0] using offDiagRemPoly_eval_zero n α, ?_⟩
  conv_rhs => rw [← offDiagRemPoly_comp_neg n α]
  rw [rootMultiplicity_comp_neg_X]

/-- **Relative Even Parity Theorem**: assuming ONLY `∀ k, α k ≠ ±1` (with zero pairwise hypotheses
among coordinates), `Asai⁺` and `Asai⁻` for $U(2r)$ vanish to **identical** order at `X = 1`. -/
theorem rootMultiplicity_asai_even_eq (h2 : (2 : C) ≠ 0) (r : ℕ)
    {α : Fin ((2 * r) / 2) → Cˣ} (hα : ∀ k, (α k).val ≠ 1 ∧ (α k).val ≠ -1) :
    (revCharPoly (asaiPlus (satakeDiag (2 * r) α)
      (thetaGL (satakeDiag (2 * r) α))).val).rootMultiplicity 1 =
    (revCharPoly (asaiMinus (satakeDiag (2 * r) α)
      (thetaGL (satakeDiag (2 * r) α))).val).rootMultiplicity 1 := by
  obtain ⟨hd1, hdn1⟩ := diagSatakePlus_eval_pm_one_ne_zero hα
  obtain ⟨hrem_ne, hrem_symm⟩ := offDiagRemPoly_ne_zero_and_symm (2 * r) α
  obtain ⟨hpow1, hpown1⟩ := rootMultiplicity_one_sub_X_sq_pow h2 r
  have hpow_ne : ((1 - (Polynomial.X : C[X]) ^ 2) ^ r) ≠ 0 := fun h0 ↦ by
    simpa using congrArg (Polynomial.eval 0) h0
  have hdp_ne : (∏ k : Fin ((2 * r) / 2),
      (1 - Polynomial.C (α k).val * Polynomial.X) *
        (1 - Polynomial.C ((α k)⁻¹).val * Polynomial.X)) ≠ 0 := fun h0 ↦ hd1 (by simp [h0])
  have hoff_ne := mul_ne_zero hpow_ne hrem_ne
  rw [rootMultiplicity_asaiMinus_eq_asaiPlus_neg, revCharPoly_asaiPlus_satakeDiag_even,
    Polynomial.rootMultiplicity_mul (mul_ne_zero hdp_ne hoff_ne),
    Polynomial.rootMultiplicity_mul hoff_ne,
    Polynomial.rootMultiplicity_mul (mul_ne_zero hdp_ne hoff_ne),
    Polynomial.rootMultiplicity_mul hoff_ne,
    Polynomial.rootMultiplicity_eq_zero hd1, Polynomial.rootMultiplicity_eq_zero hdn1,
    hpow1, hpown1, hrem_symm]

/-- **Relative Odd Parity Theorem**: assuming ONLY `∀ k, α k ≠ ±1`, `Asai⁺` for $U(2r + 1)$
vanishes to order **strictly `1` greater** than `Asai⁻` at `X = 1`! -/
theorem rootMultiplicity_asai_odd_succ (h2 : (2 : C) ≠ 0) (r : ℕ)
    {α : Fin ((2 * r + 1) / 2) → Cˣ} (hα : ∀ k, (α k).val ≠ 1 ∧ (α k).val ≠ -1) :
    (revCharPoly (asaiPlus (satakeDiag (2 * r + 1) α)
      (thetaGL (satakeDiag (2 * r + 1) α))).val).rootMultiplicity 1 =
    (revCharPoly (asaiMinus (satakeDiag (2 * r + 1) α)
      (thetaGL (satakeDiag (2 * r + 1) α))).val).rootMultiplicity 1 + 1 := by
  obtain ⟨hd1, hdn1⟩ := diagSatakePlus_eval_pm_one_ne_zero hα
  obtain ⟨hrem_ne, hrem_symm⟩ := offDiagRemPoly_ne_zero_and_symm (2 * r + 1) α
  obtain ⟨hpow1, hpown1⟩ := rootMultiplicity_one_sub_X_sq_pow h2 r
  obtain ⟨hm1, hmn1⟩ := rootMultiplicity_one_sub_X h2
  have h1m_ne : (1 - (Polynomial.X : C[X])) ≠ 0 := fun h0 ↦ by
    simpa using congrArg (Polynomial.eval 0) h0
  have hpow_ne : ((1 - (Polynomial.X : C[X]) ^ 2) ^ r) ≠ 0 := fun h0 ↦ by
    simpa using congrArg (Polynomial.eval 0) h0
  have hdp_ne : (∏ k : Fin ((2 * r + 1) / 2),
      (1 - Polynomial.C (α k).val * Polynomial.X) *
        (1 - Polynomial.C ((α k)⁻¹).val * Polynomial.X)) ≠ 0 := fun h0 ↦ hd1 (by simp [h0])
  have hoff_ne := mul_ne_zero hpow_ne hrem_ne
  rw [rootMultiplicity_asaiMinus_eq_asaiPlus_neg, revCharPoly_asaiPlus_satakeDiag_odd,
    Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero h1m_ne hdp_ne) hoff_ne),
    Polynomial.rootMultiplicity_mul (mul_ne_zero h1m_ne hdp_ne),
    Polynomial.rootMultiplicity_mul hoff_ne,
    Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero h1m_ne hdp_ne) hoff_ne),
    Polynomial.rootMultiplicity_mul (mul_ne_zero h1m_ne hdp_ne),
    Polynomial.rootMultiplicity_mul hoff_ne,
    hm1, hmn1, Polynomial.rootMultiplicity_eq_zero hd1,
    Polynomial.rootMultiplicity_eq_zero hdn1, hpow1, hpown1, hrem_symm]
  omega

/-- Under `IsGenericSatakeParam n α`, `satakeFrobVec n α` is injective on `Fin n`. -/
theorem satakeFrobVec_injective {n : ℕ} {α : Fin (n / 2) → Cˣ}
    (hgen : IsGenericSatakeParam n α) :
    Function.Injective (satakeFrobVec n α) := by
  intro i j hij
  have hne1 : ∀ k : Fin (n / 2), α k ≠ 1 := fun k heq ↦ (hgen.1 k).1 (congrArg Units.val heq)
  have hsq_ne1 : ∀ k : Fin (n / 2), α k * α k ≠ 1 := by
    intro k heq
    have hval : (α k).val * (α k).val = 1 := congrArg Units.val heq
    have hsub : ((α k).val - 1) * ((α k).val + 1) = 0 := by linear_combination hval
    rcases mul_eq_zero.mp hsub with h1 | hneg1
    · exact (hgen.1 k).1 (sub_eq_zero.mp h1)
    · exact (hgen.1 k).2 (eq_neg_of_add_eq_zero_left hneg1)
  have htri : ∀ m : Fin n,
      (∃ hm : (m : ℕ) < n / 2, satakeFrobVec n α m = α ⟨m, hm⟩) ∨
      (∃ hm : (Fin.rev m : ℕ) < n / 2, satakeFrobVec n α m = (α ⟨Fin.rev m, hm⟩)⁻¹) ∨
      ((m : ℕ) = n / 2 ∧ satakeFrobVec n α m = 1) := by
    intro m
    by_cases hm1 : (m : ℕ) < n / 2
    · exact Or.inl ⟨hm1, satakeFrobVec_of_lt n α ⟨m, hm1⟩⟩
    · by_cases hm2 : (Fin.rev m : ℕ) < n / 2
      · refine Or.inr (Or.inl ⟨hm2, ?_⟩)
        let k : Fin (n / 2) := ⟨(Fin.rev m : ℕ), hm2⟩
        exact (congrArg (satakeFrobVec n α) (Fin.rev_rev m).symm).trans
          (satakeFrobVec_rev_of_lt n α k)
      · refine Or.inr (Or.inr ?_)
        have hmlt := m.isLt
        have hmrev := Fin.val_rev m
        refine ⟨by omega, ?_⟩
        rw [satakeFrobVec, satakeDiagVec, satakeDiagVec, dite_eq_right hm1, dite_eq_right hm2,
          inv_one, mul_one]
  have hcross : ∀ a b : Fin (n / 2), α a ≠ (α b)⁻¹ := by
    intro a b hab
    have hmul : α a * α b = 1 := mul_eq_one_iff_eq_inv.mpr hab
    by_cases hab_eq : a = b
    · subst hab_eq
      exact hsq_ne1 a hmul
    · exact (hgen.2 a b hab_eq).2 hmul
  rcases htri i with ⟨hi, hvi⟩ | ⟨hi, hvi⟩ | ⟨hi_eq, hvi⟩
  · rcases htri j with ⟨hj, hvj⟩ | ⟨hj, hvj⟩ | ⟨_, hvj⟩
    · rw [hvi, hvj] at hij
      by_cases hkj : (⟨i, hi⟩ : Fin (n / 2)) = ⟨j, hj⟩
      · injection hkj with hnat
        exact Fin.ext hnat
      · exact False.elim ((hgen.2 _ _ hkj).1 hij)
    · rw [hvi, hvj] at hij
      exact False.elim (hcross _ _ hij)
    · rw [hvi, hvj] at hij
      exact False.elim (hne1 _ hij)
  · rcases htri j with ⟨hj, hvj⟩ | ⟨hj, hvj⟩ | ⟨_, hvj⟩
    · rw [hvi, hvj] at hij
      exact False.elim (hcross _ _ hij.symm)
    · rw [hvi, hvj, _root_.inv_inj] at hij
      by_cases hkj : (⟨Fin.rev i, hi⟩ : Fin (n / 2)) = ⟨Fin.rev j, hj⟩
      · injection hkj with hnat
        exact Fin.rev_injective (Fin.ext hnat)
      · exact False.elim ((hgen.2 _ _ hkj).1 hij)
    · rw [hvi, hvj, inv_eq_one] at hij
      exact False.elim (hne1 _ hij)
  · rcases htri j with ⟨hj, hvj⟩ | ⟨hj, hvj⟩ | ⟨hj_eq, _⟩
    · rw [hvi, hvj] at hij
      exact False.elim (hne1 _ hij.symm)
    · rw [hvi, hvj] at hij
      exact False.elim (hne1 _ (inv_eq_one.mp hij.symm))
    · exact Fin.ext (hi_eq.trans hj_eq.symm)

/-- Under `IsGenericSatakeParam n α`, `offDiagRemPoly n α` is non-zero at `X = 1` and `X = -1`. -/
theorem offDiagRemPoly_eval_pm_one_ne_zero {n : ℕ} {α : Fin (n / 2) → Cˣ}
    (hgen : IsGenericSatakeParam n α) :
    (offDiagRemPoly n α).eval 1 ≠ 0 ∧ (offDiagRemPoly n α).eval (-1) ≠ 0 := by
  have hinj := satakeFrobVec_injective hgen
  have hterm : ∀ u : {u : OffDiagUpper n // u.1.2 ≠ Fin.rev u.1.1},
      1 - (satakeFrobVec n α u.1.1.1 * satakeFrobVec n α u.1.1.2).val ≠ 0 := by
    intro u h0
    have hmul1 : satakeFrobVec n α u.1.1.1 * satakeFrobVec n α u.1.1.2 = 1 :=
      Units.ext (sub_eq_zero.mp h0).symm
    have heq : satakeFrobVec n α u.1.1.2 = satakeFrobVec n α (Fin.rev u.1.1.1) := by
      rw [satakeFrobVec_rev]
      rw [mul_comm] at hmul1
      exact mul_eq_one_iff_eq_inv.mp hmul1
    exact u.2 (hinj heq)
  have hev1 : (offDiagRemPoly n α).eval 1 ≠ 0 := by
    rw [offDiagRemPoly, Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun u _ ↦ by simpa using hterm u
  refine ⟨hev1, ?_⟩
  have hneg : (offDiagRemPoly n α).eval (-1) = (offDiagRemPoly n α).eval 1 := by
    have hcomp := congrArg (Polynomial.eval 1) (offDiagRemPoly_comp_neg n α)
    rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X] at hcomp
    exact hcomp
  rwa [hneg]

/-- **Goldberg Parity Dichotomy — Even Case $U(2r)$**: at any generic Satake parameter `α` over an
integral domain with `2 ≠ 0`, BOTH `Asai⁺` and `Asai⁻` vanish to **equal order `r`** at `X = 1`
and at `X = -1`. -/
theorem rootMultiplicity_one_asai_even (h2 : (2 : C) ≠ 0) (r : ℕ)
    {α : Fin ((2 * r) / 2) → Cˣ} (hgen : IsGenericSatakeParam (2 * r) α) :
    (revCharPoly (asaiPlus (satakeDiag (2 * r) α)
      (thetaGL (satakeDiag (2 * r) α))).val).rootMultiplicity 1 = r ∧
    (revCharPoly (asaiMinus (satakeDiag (2 * r) α)
      (thetaGL (satakeDiag (2 * r) α))).val).rootMultiplicity 1 = r ∧
    (revCharPoly (asaiPlus (satakeDiag (2 * r) α)
      (thetaGL (satakeDiag (2 * r) α))).val).rootMultiplicity (-1) = r ∧
    (revCharPoly (asaiMinus (satakeDiag (2 * r) α)
      (thetaGL (satakeDiag (2 * r) α))).val).rootMultiplicity (-1) = r := by
  obtain ⟨hd1, hdn1⟩ := diagSatakePlus_eval_pm_one_ne_zero hgen.1
  obtain ⟨hr1, hrn1⟩ := offDiagRemPoly_eval_pm_one_ne_zero hgen
  obtain ⟨hpow1, hpown1⟩ := rootMultiplicity_one_sub_X_sq_pow h2 r
  have hpow_ne : ((1 - (Polynomial.X : C[X]) ^ 2) ^ r) ≠ 0 := fun h0 ↦ by
    simpa using congrArg (Polynomial.eval 0) h0
  have hrem_ne : offDiagRemPoly (2 * r) α ≠ 0 := fun h0 ↦ hr1 (by simp [h0])
  have hdp_ne : (∏ k : Fin ((2 * r) / 2),
      (1 - Polynomial.C (α k).val * Polynomial.X) *
        (1 - Polynomial.C ((α k)⁻¹).val * Polynomial.X)) ≠ 0 := fun h0 ↦ hd1 (by simp [h0])
  have hoff_ne := mul_ne_zero hpow_ne hrem_ne
  have hp1 : (revCharPoly (asaiPlus (satakeDiag (2 * r) α)
      (thetaGL (satakeDiag (2 * r) α))).val).rootMultiplicity 1 = r := by
    rw [revCharPoly_asaiPlus_satakeDiag_even,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hdp_ne hoff_ne),
      Polynomial.rootMultiplicity_mul hoff_ne,
      Polynomial.rootMultiplicity_eq_zero hd1, hpow1, Polynomial.rootMultiplicity_eq_zero hr1]
    omega
  have hpn1 : (revCharPoly (asaiPlus (satakeDiag (2 * r) α)
      (thetaGL (satakeDiag (2 * r) α))).val).rootMultiplicity (-1) = r := by
    rw [revCharPoly_asaiPlus_satakeDiag_even,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hdp_ne hoff_ne),
      Polynomial.rootMultiplicity_mul hoff_ne,
      Polynomial.rootMultiplicity_eq_zero hdn1, hpown1, Polynomial.rootMultiplicity_eq_zero hrn1]
    omega
  refine ⟨hp1, ?_, hpn1, ?_⟩
  · rw [rootMultiplicity_asaiMinus_eq_asaiPlus_neg, hpn1]
  · rw [rootMultiplicity_asaiMinus_eq_asaiPlus_neg, neg_neg, hp1]

/-- **Goldberg Parity Dichotomy — Odd Case $U(2r + 1)$**: at any generic Satake parameter `α` over
an integral domain with `2 ≠ 0`, `Asai⁺` has vanishing order **`r + 1`** at `X = 1` whereas
`Asai⁻` has vanishing order **`r`** at `X = 1` (Goldberg 1994, Theorem 5.1). -/
theorem rootMultiplicity_one_asai_odd (h2 : (2 : C) ≠ 0) (r : ℕ)
    {α : Fin ((2 * r + 1) / 2) → Cˣ} (hgen : IsGenericSatakeParam (2 * r + 1) α) :
    (revCharPoly (asaiPlus (satakeDiag (2 * r + 1) α)
      (thetaGL (satakeDiag (2 * r + 1) α))).val).rootMultiplicity 1 = r + 1 ∧
    (revCharPoly (asaiMinus (satakeDiag (2 * r + 1) α)
      (thetaGL (satakeDiag (2 * r + 1) α))).val).rootMultiplicity 1 = r ∧
    (revCharPoly (asaiPlus (satakeDiag (2 * r + 1) α)
      (thetaGL (satakeDiag (2 * r + 1) α))).val).rootMultiplicity (-1) = r ∧
    (revCharPoly (asaiMinus (satakeDiag (2 * r + 1) α)
      (thetaGL (satakeDiag (2 * r + 1) α))).val).rootMultiplicity (-1) = r + 1 := by
  obtain ⟨hd1, hdn1⟩ := diagSatakePlus_eval_pm_one_ne_zero hgen.1
  obtain ⟨hr1, hrn1⟩ := offDiagRemPoly_eval_pm_one_ne_zero hgen
  obtain ⟨hpow1, hpown1⟩ := rootMultiplicity_one_sub_X_sq_pow h2 r
  obtain ⟨hm1, hmn1⟩ := rootMultiplicity_one_sub_X h2
  have h1m_ne : (1 - (Polynomial.X : C[X])) ≠ 0 := fun h0 ↦ by
    simpa using congrArg (Polynomial.eval 0) h0
  have hpow_ne : ((1 - (Polynomial.X : C[X]) ^ 2) ^ r) ≠ 0 := fun h0 ↦ by
    simpa using congrArg (Polynomial.eval 0) h0
  have hrem_ne : offDiagRemPoly (2 * r + 1) α ≠ 0 := fun h0 ↦ hr1 (by simp [h0])
  have hdp_ne : (∏ k : Fin ((2 * r + 1) / 2),
      (1 - Polynomial.C (α k).val * Polynomial.X) *
        (1 - Polynomial.C ((α k)⁻¹).val * Polynomial.X)) ≠ 0 := fun h0 ↦ hd1 (by simp [h0])
  have hoff_ne := mul_ne_zero hpow_ne hrem_ne
  have hp1 : (revCharPoly (asaiPlus (satakeDiag (2 * r + 1) α)
      (thetaGL (satakeDiag (2 * r + 1) α))).val).rootMultiplicity 1 = r + 1 := by
    rw [revCharPoly_asaiPlus_satakeDiag_odd,
      Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero h1m_ne hdp_ne) hoff_ne),
      Polynomial.rootMultiplicity_mul (mul_ne_zero h1m_ne hdp_ne),
      Polynomial.rootMultiplicity_mul hoff_ne, hm1,
      Polynomial.rootMultiplicity_eq_zero hd1, hpow1, Polynomial.rootMultiplicity_eq_zero hr1]
    omega
  have hpn1 : (revCharPoly (asaiPlus (satakeDiag (2 * r + 1) α)
      (thetaGL (satakeDiag (2 * r + 1) α))).val).rootMultiplicity (-1) = r := by
    rw [revCharPoly_asaiPlus_satakeDiag_odd,
      Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero h1m_ne hdp_ne) hoff_ne),
      Polynomial.rootMultiplicity_mul (mul_ne_zero h1m_ne hdp_ne),
      Polynomial.rootMultiplicity_mul hoff_ne, hmn1,
      Polynomial.rootMultiplicity_eq_zero hdn1, hpown1, Polynomial.rootMultiplicity_eq_zero hrn1]
    omega
  refine ⟨hp1, ?_, hpn1, ?_⟩
  · rw [rootMultiplicity_asaiMinus_eq_asaiPlus_neg, hpn1]
  · rw [rootMultiplicity_asaiMinus_eq_asaiPlus_neg, neg_neg, hp1]

end DomainMultiplicity

end ParityDichotomy

/-! ### 4. Concrete Rational Evaluations for $U(1)$, $U(2)$, $U(3)$, and $U(4)$ -/

section ConcreteEvaluations

/-- Unit `3 ∈ ℚˣ` used as second generic coordinate in the $U(4)$ Satake witness. -/
def ratUnitThree : ℚˣ := Units.mk0 3 (by norm_num)

/-- Concrete $U(1)$ evaluation over $\mathbb{Q}$ ($n = 1 = 2 \cdot 0 + 1$, $r = 0$):
$\mathrm{Asai}^+ = 1 - X$ (order $1$ at $X = 1$) and $\mathrm{Asai}^- = 1 + X$ (order $0$). -/
theorem u1_rat_evaluation :
    let g := satakeDiag 1 (Fin.elim0 : Fin (1 / 2) → ℚˣ)
    revCharPoly (asaiPlus g (thetaGL g)).val = 1 - Polynomial.X ∧
    revCharPoly (asaiMinus g (thetaGL g)).val = 1 + Polynomial.X ∧
    (revCharPoly (asaiPlus g (thetaGL g)).val).rootMultiplicity 1 = 1 ∧
    (revCharPoly (asaiMinus g (thetaGL g)).val).rootMultiplicity 1 = 0 := by
  have hgen : IsGenericSatakeParam 1 (Fin.elim0 : Fin (1 / 2) → ℚˣ) :=
    (isGenericSatakeParam_iff_of_le_three (by decide) _).mpr fun k ↦ Fin.elim0 k
  have hmult := rootMultiplicity_one_asai_odd (C := ℚ) (by norm_num) 0 hgen
  have hrem : offDiagRemPoly 1 (Fin.elim0 : Fin (1 / 2) → ℚˣ) = 1 := by
    rw [offDiagRemPoly]
    refine Finset.prod_eq_one fun u _ ↦ ?_
    exfalso
    have hlt := u.1.2
    have hj := u.1.1.2.isLt
    omega
  have hp := revCharPoly_asaiPlus_satakeDiag_odd (C := ℚ) 0 Fin.elim0
  have hm := revCharPoly_asaiMinus_satakeDiag_odd (C := ℚ) 0 Fin.elim0
  simp only [Nat.mul_zero, Nat.zero_add, pow_zero, hrem, mul_one] at hp hm hmult
  have hprod_p : (∏ k : Fin (1 / 2),
      (1 - Polynomial.C ((Fin.elim0 : Fin (1 / 2) → ℚˣ) k).val * Polynomial.X) *
        (1 - Polynomial.C (((Fin.elim0 : Fin (1 / 2) → ℚˣ) k)⁻¹).val * Polynomial.X)) = 1 :=
    Finset.prod_eq_one fun k _ ↦ Fin.elim0 k
  have hprod_m : (∏ k : Fin (1 / 2),
      (1 + Polynomial.C ((Fin.elim0 : Fin (1 / 2) → ℚˣ) k).val * Polynomial.X) *
        (1 + Polynomial.C (((Fin.elim0 : Fin (1 / 2) → ℚˣ) k)⁻¹).val * Polynomial.X)) = 1 :=
    Finset.prod_eq_one fun k _ ↦ Fin.elim0 k
  rw [hprod_p, mul_one] at hp
  rw [hprod_m, mul_one] at hm
  exact ⟨hp, hm, hmult.1, hmult.2.1⟩

/-- Concrete $U(2)$ evaluation over $\mathbb{Q}$ ($n = 2 = 2 \cdot 1$, $r = 1$, $\alpha_0 = 2$):
both $\mathrm{Asai}^+$ and $\mathrm{Asai}^-$ vanish to equal order $1$ at $X = 1$. -/
theorem u2_rat_evaluation :
    let α : Fin ((2 * 1) / 2) → ℚˣ := fun _ ↦ ratUnitTwo
    let g := satakeDiag 2 α
    revCharPoly (asaiPlus g (thetaGL g)).val =
      (1 - Polynomial.C (2 : ℚ) * Polynomial.X) *
        (1 - Polynomial.C (2⁻¹ : ℚ) * Polynomial.X) * (1 - Polynomial.X ^ 2) ∧
    revCharPoly (asaiMinus g (thetaGL g)).val =
      (1 + Polynomial.C (2 : ℚ) * Polynomial.X) *
        (1 + Polynomial.C (2⁻¹ : ℚ) * Polynomial.X) * (1 - Polynomial.X ^ 2) ∧
    (revCharPoly (asaiPlus g (thetaGL g)).val).rootMultiplicity 1 = 1 ∧
    (revCharPoly (asaiMinus g (thetaGL g)).val).rootMultiplicity 1 = 1 := by
  let α : Fin ((2 * 1) / 2) → ℚˣ := fun _ ↦ ratUnitTwo
  have hgen : IsGenericSatakeParam (2 * 1) α := by
    rw [isGenericSatakeParam_iff_of_le_three (by decide)]
    intro _
    refine ⟨?_, ?_⟩
    · change (2 : ℚ) ≠ 1
      norm_num
    · change (2 : ℚ) ≠ -1
      norm_num
  have hmult := rootMultiplicity_one_asai_even (C := ℚ) (by norm_num) 1 hgen
  have hrem : offDiagRemPoly (2 * 1) α = 1 := by
    rw [offDiagRemPoly]
    refine Finset.prod_eq_one fun u _ ↦ ?_
    exfalso
    apply u.2
    have hlt := u.1.2
    have hi := u.1.1.1.isLt
    have hj := u.1.1.2.isLt
    ext
    simp only [Fin.val_rev]
    omega
  have hp := revCharPoly_asaiPlus_satakeDiag_even (C := ℚ) 1 α
  have hm := revCharPoly_asaiMinus_satakeDiag_even (C := ℚ) 1 α
  rw [Fin.prod_univ_one] at hp hm
  simp only [hrem, pow_one, mul_one] at hp hm
  have htwo_val : ratUnitTwo.val = (2 : ℚ) := rfl
  have htwo_inv : (ratUnitTwo⁻¹).val = (2⁻¹ : ℚ) := rfl
  simp only [α, htwo_val, htwo_inv] at hp hm
  exact ⟨hp, hm, hmult.1, hmult.2.1⟩

/-- Concrete $U(3)$ evaluation over $\mathbb{Q}$ ($n = 3 = 2 \cdot 1 + 1$, $r = 1$, $\alpha_0 = 2$):
strict odd-rank parity separation with $\mathrm{Asai}^+$ vanishing to order $2$ at $X = 1$ and
$\mathrm{Asai}^-$ vanishing to order $1$ at $X = 1$. -/
theorem u3_rat_evaluation :
    let α : Fin ((2 * 1 + 1) / 2) → ℚˣ := fun _ ↦ ratUnitTwo
    let g := satakeDiag 3 α
    revCharPoly (asaiPlus g (thetaGL g)).val =
      (1 - Polynomial.X) *
        ((1 - Polynomial.C (2 : ℚ) * Polynomial.X) *
          (1 - Polynomial.C (2⁻¹ : ℚ) * Polynomial.X)) *
        ((1 - Polynomial.X ^ 2) *
          ((1 - Polynomial.C (2 : ℚ) * Polynomial.X ^ 2) *
            (1 - Polynomial.C (2⁻¹ : ℚ) * Polynomial.X ^ 2))) ∧
    revCharPoly (asaiMinus g (thetaGL g)).val =
      (1 + Polynomial.X) *
        ((1 + Polynomial.C (2 : ℚ) * Polynomial.X) *
          (1 + Polynomial.C (2⁻¹ : ℚ) * Polynomial.X)) *
        ((1 - Polynomial.X ^ 2) *
          ((1 - Polynomial.C (2 : ℚ) * Polynomial.X ^ 2) *
            (1 - Polynomial.C (2⁻¹ : ℚ) * Polynomial.X ^ 2))) ∧
    (revCharPoly (asaiPlus g (thetaGL g)).val).rootMultiplicity 1 = 2 ∧
    (revCharPoly (asaiMinus g (thetaGL g)).val).rootMultiplicity 1 = 1 := by
  let α : Fin ((2 * 1 + 1) / 2) → ℚˣ := fun _ ↦ ratUnitTwo
  have hgen : IsGenericSatakeParam (2 * 1 + 1) α := by
    rw [isGenericSatakeParam_iff_of_le_three (by decide)]
    intro _
    refine ⟨?_, ?_⟩
    · change (2 : ℚ) ≠ 1
      norm_num
    · change (2 : ℚ) ≠ -1
      norm_num
  have hmult := rootMultiplicity_one_asai_odd (C := ℚ) (by norm_num) 1 hgen
  let u01 : {u : OffDiagUpper 3 // u.1.2 ≠ Fin.rev u.1.1} := ⟨⟨(0, 1), by decide⟩, by decide⟩
  let u12 : {u : OffDiagUpper 3 // u.1.2 ≠ Fin.rev u.1.1} := ⟨⟨(1, 2), by decide⟩, by decide⟩
  have huniv : (Finset.univ : Finset {u : OffDiagUpper 3 // u.1.2 ≠ Fin.rev u.1.1}) =
      {u01, u12} := by decide
  have hne01_12 : u01 ≠ u12 := by decide
  have hrem : offDiagRemPoly 3 α =
      (1 - Polynomial.C (2 : ℚ) * Polynomial.X ^ 2) *
        (1 - Polynomial.C (2⁻¹ : ℚ) * Polynomial.X ^ 2) := by
    rw [offDiagRemPoly, huniv, Finset.prod_pair hne01_12]
    have hf0 : satakeFrobVec 3 α 0 = ratUnitTwo := satakeFrobVec_of_lt 3 α 0
    have hf1 : satakeFrobVec 3 α 1 = 1 := satakeFrobVec_odd_mid 1 α
    have hf2 : satakeFrobVec 3 α 2 = ratUnitTwo⁻¹ := satakeFrobVec_rev_of_lt 3 α 0
    have htwo_val : ratUnitTwo.val = (2 : ℚ) := rfl
    have htwo_inv : (ratUnitTwo⁻¹).val = (2⁻¹ : ℚ) := rfl
    simp [u01, u12, hf0, hf1, hf2, htwo_val, htwo_inv]
  have hp := revCharPoly_asaiPlus_satakeDiag_odd (C := ℚ) 1 α
  have hm := revCharPoly_asaiMinus_satakeDiag_odd (C := ℚ) 1 α
  rw [Fin.prod_univ_one] at hp hm
  have htwo_val : ratUnitTwo.val = (2 : ℚ) := rfl
  have htwo_inv : (ratUnitTwo⁻¹).val = (2⁻¹ : ℚ) := rfl
  simp only [pow_one, hrem, α, htwo_val, htwo_inv] at hp hm
  exact ⟨hp, hm, hmult.1, hmult.2.1⟩

/-- Concrete $U(4)$ generic witness over $\mathbb{Q}$ ($n = 4 = 2 \cdot 2$, $r = 2$,
$\alpha_0 = 2$, $\alpha_1 = 3$): both $\mathrm{Asai}^+$ and $\mathrm{Asai}^-$ vanish to equal
order $r = 2$ at $X = 1$ and $X = -1$, and even at $\alpha = (2, 2)$ they vanish to equal order. -/
theorem u4_rat_evaluation :
    let α : Fin ((2 * 2) / 2) → ℚˣ := fun k ↦ if (k : ℕ) = 0 then ratUnitTwo else ratUnitThree
    let g := satakeDiag 4 α
    α 0 = ratUnitTwo ∧
    IsGenericSatakeParam 4 α ∧
    (revCharPoly (asaiPlus g (thetaGL g)).val).rootMultiplicity 1 = 2 ∧
    (revCharPoly (asaiMinus g (thetaGL g)).val).rootMultiplicity 1 = 2 ∧
    (revCharPoly (asaiPlus g (thetaGL g)).val).rootMultiplicity (-1) = 2 ∧
    (revCharPoly (asaiMinus g (thetaGL g)).val).rootMultiplicity (-1) = 2 := by
  let α : Fin ((2 * 2) / 2) → ℚˣ := fun k ↦ if (k : ℕ) = 0 then ratUnitTwo else ratUnitThree
  have hα0 : α 0 = ratUnitTwo := rfl
  have hα1 : α 1 = ratUnitThree := rfl
  have h2_val : ratUnitTwo.val = (2 : ℚ) := rfl
  have h3_val : ratUnitThree.val = (3 : ℚ) := rfl
  have hgen : IsGenericSatakeParam (2 * 2) α := by
    refine ⟨?_, ?_⟩
    · intro k
      fin_cases k
      · change (α 0).val ≠ 1 ∧ (α 0).val ≠ -1
        rw [hα0, h2_val]
        norm_num
      · change (α 1).val ≠ 1 ∧ (α 1).val ≠ -1
        rw [hα1, h3_val]
        norm_num
    · intro j k hjk
      fin_cases j
      · fin_cases k
        · exact False.elim (hjk rfl)
        · change α 0 ≠ α 1 ∧ α 0 * α 1 ≠ 1
          refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
          · have hv := congrArg Units.val heq
            rw [hα0, hα1, h2_val, h3_val] at hv
            norm_num at hv
          · have hv := congrArg Units.val heq
            rw [Units.val_mul, Units.val_one, hα0, hα1, h2_val, h3_val] at hv
            norm_num at hv
      · fin_cases k
        · change α 1 ≠ α 0 ∧ α 1 * α 0 ≠ 1
          refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
          · have hv := congrArg Units.val heq
            rw [hα0, hα1, h2_val, h3_val] at hv
            norm_num at hv
          · have hv := congrArg Units.val heq
            rw [Units.val_mul, Units.val_one, hα0, hα1, h2_val, h3_val] at hv
            norm_num at hv
        · exact False.elim (hjk rfl)
  have hmult := rootMultiplicity_one_asai_even (C := ℚ) (by norm_num) 2 hgen
  exact ⟨rfl, hgen, hmult.1, hmult.2.1, hmult.2.2.1, hmult.2.2.2⟩

end ConcreteEvaluations

end AsaiTensorFactorization.SatakeParitySplit

end
