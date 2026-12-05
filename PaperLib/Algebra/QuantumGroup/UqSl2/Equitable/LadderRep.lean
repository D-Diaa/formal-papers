/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.UqSl2.Equitable.Basic
public import Mathlib.Data.Matrix.Basic
public import TauCeti.QuantumGroups.UqSl2.LadderModule.Basic

import Mathlib.Tactic

/-!
# Finite-Dimensional $[y]_{\mathrm{col}}$ Representations of Equitable $U_q(\mathfrak{sl}_2)$

This module constructs the $(m + 1)$-dimensional $[y]_{\mathrm{col}}$ matrix representations
`QuantumGroup.equitableLadderRep` of `QuantumGroup.Equitable 𝕜 q` for all `m : ℕ` over an arbitrary
field `𝕜`, compares them in dimensions $1$ and $2$ with `TauCeti.UqSl2.LadderModule.rep`, and
provides explicit nontriviality and non-commutativity witnesses.

## Main declarations

* `QuantumGroup.equitableLadderX`, `QuantumGroup.equitableLadderXInv`,
  `QuantumGroup.equitableLadderY`, `QuantumGroup.equitableLadderZ`,
  `QuantumGroup.equitableLadderRep`: $(m + 1)$-dimensional matrix representations of
  `QuantumGroup.Equitable 𝕜 q`.
* `QuantumGroup.equitableLadderRep_zero_eq_toMatrix`,
  `QuantumGroup.equitableLadderRep_one_eq_toMatrix`: exact matrix comparisons with
  `TauCeti.UqSl2.LadderModule.rep` in dimensions $1$ and $2$.
* `QuantumGroup.nontrivial_equitable`, `QuantumGroup.eqCasimir_two_ne_zero`: nontriviality and
  Casimir non-vanishing witnesses.
-/

@[expose] public section

namespace QuantumGroup

open TauCeti TauCeti.UqSl2

/-! ### 4. Finite-dimensional `[y]_{\mathrm{col}}` equitable representations -/

section EquitableLadder

variable {𝕜 : Type*} [Field 𝕜]

/-- Matrix of `X` in the `[y]_{\mathrm{col}}` basis of the `(m + 1)`-dimensional module. -/
def equitableLadderX (q : 𝕜) (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
  Matrix.of fun i j ↦ if i = j then q ^ ((m : ℤ) - 2 * (i : ℤ)) else 0

/-- Matrix of `X⁻¹` in the `[y]_{\mathrm{col}}` basis of the `(m + 1)`-dimensional module. -/
def equitableLadderXInv (q : 𝕜) (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
  Matrix.of fun i j ↦ if i = j then q ^ (2 * (i : ℤ) - (m : ℤ)) else 0

/-- Matrix of `Y` in the `[y]_{\mathrm{col}}` basis of the `(m + 1)`-dimensional module. -/
def equitableLadderY (q : 𝕜) (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
  Matrix.of fun i j ↦
    if i = j then q ^ (2 * (i : ℤ) - (m : ℤ))
    else if (i : ℕ) = (j : ℕ) + 1 then q ^ (m : ℤ) - q ^ (2 * (j : ℤ) - (m : ℤ))
    else 0

/-- Matrix of `Z` in the `[y]_{\mathrm{col}}` basis of the `(m + 1)`-dimensional module. -/
def equitableLadderZ (q : 𝕜) (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
  Matrix.of fun i j ↦
    if i = j then q ^ (2 * (i : ℤ) - (m : ℤ))
    else if (j : ℕ) = (i : ℕ) + 1 then q ^ (-(m : ℤ)) - q ^ (2 * (j : ℤ) - (m : ℤ))
    else 0

@[simp] theorem equitableLadderX_apply (q : 𝕜) (m : ℕ) (i j : Fin (m + 1)) :
    equitableLadderX q m i j = if i = j then q ^ ((m : ℤ) - 2 * (i : ℤ)) else 0 := (rfl)

@[simp] theorem equitableLadderXInv_apply (q : 𝕜) (m : ℕ) (i j : Fin (m + 1)) :
    equitableLadderXInv q m i j = if i = j then q ^ (2 * (i : ℤ) - (m : ℤ)) else 0 := (rfl)

@[simp] theorem equitableLadderY_apply (q : 𝕜) (m : ℕ) (i j : Fin (m + 1)) :
    equitableLadderY q m i j =
      if i = j then q ^ (2 * (i : ℤ) - (m : ℤ))
      else if (i : ℕ) = (j : ℕ) + 1 then q ^ (m : ℤ) - q ^ (2 * (j : ℤ) - (m : ℤ))
      else 0 := (rfl)

@[simp] theorem equitableLadderZ_apply (q : 𝕜) (m : ℕ) (i j : Fin (m + 1)) :
    equitableLadderZ q m i j =
      if i = j then q ^ (2 * (i : ℤ) - (m : ℤ))
      else if (j : ℕ) = (i : ℕ) + 1 then q ^ (-(m : ℤ)) - q ^ (2 * (j : ℤ) - (m : ℤ))
      else 0 := (rfl)

private lemma equitableLadderX_mul_apply {q : 𝕜} (m : ℕ) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜)
    (i j : Fin (m + 1)) :
    (equitableLadderX q m * A) i j = q ^ ((m : ℤ) - 2 * (i : ℤ)) * A i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i] <;> simp +contextual [eq_comm]

private lemma mul_equitableLadderX_apply {q : 𝕜} (m : ℕ) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜)
    (i j : Fin (m + 1)) :
    (A * equitableLadderX q m) i j = A i j * q ^ ((m : ℤ) - 2 * (j : ℤ)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j] <;> simp +contextual

private lemma equitableLadderY_mul_Z_diag {q : 𝕜} (hq : q ≠ 0) (m : ℕ) (i : Fin (m + 1)) :
    (equitableLadderY q m * equitableLadderZ q m) i i =
      (q ^ (m : ℤ) - q⁻¹ ^ 2 * q ^ (2 * (i : ℤ) - (m : ℤ))) *
          ((q ^ (m : ℤ))⁻¹ - q ^ (2 * (i : ℤ) - (m : ℤ))) +
        (q ^ (2 * (i : ℤ) - (m : ℤ))) ^ 2 := by
  rw [Matrix.mul_apply]
  by_cases hi : 0 < (i : ℕ)
  · let i₀ : Fin (m + 1) := ⟨(i : ℕ) - 1, by omega⟩
    have hi₀ : i₀ ≠ i := by rw [Ne, Fin.ext_iff]; dsimp [i₀]; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_comm, Finset.sum_eq_single i₀]
    · have h1 : (i : ℕ) = (i₀ : ℕ) + 1 := by dsimp [i₀]; omega
      have he1 : 2 * (i₀ : ℤ) - (m : ℤ) = -2 + (2 * (i : ℤ) - (m : ℤ)) := by
        dsimp [i₀]; rw [Int.natCast_sub hi]; omega
      simp only [equitableLadderY_apply, equitableLadderZ_apply, ↓reduceIte, hi₀.symm, hi₀, h1,
        zpow_neg, he1, zpow_add₀ hq, zpow_two, mul_inv, sq]
    · intro k hk hki₀
      have hki : k ≠ i := Finset.ne_of_mem_erase hk
      simp [hki.symm, show (i : ℕ) ≠ (k : ℕ) + 1 from fun h ↦ hki₀ (Fin.ext (by dsimp [i₀]; omega))]
    · intro hmem; exact (hmem (Finset.mem_erase.mpr ⟨hi₀, Finset.mem_univ i₀⟩)).elim
  · have hi0 : (i : ℕ) = 0 := by omega
    rw [Finset.sum_eq_single i]
    · simp [hi0, zpow_neg, sq]
    · intro k _ hki; simp [hki.symm, show (i : ℕ) ≠ (k : ℕ) + 1 by omega]
    · simp

private lemma equitableLadderZ_mul_Y_diag {q : 𝕜} (hq : q ≠ 0) (m : ℕ) (i : Fin (m + 1)) :
    (equitableLadderZ q m * equitableLadderY q m) i i =
      (q ^ (2 * (i : ℤ) - (m : ℤ))) ^ 2 +
        ((q ^ (m : ℤ))⁻¹ - q ^ 2 * q ^ (2 * (i : ℤ) - (m : ℤ))) *
          (q ^ (m : ℤ) - q ^ (2 * (i : ℤ) - (m : ℤ))) := by
  rw [Matrix.mul_apply]
  by_cases hi : (i : ℕ) < m
  · let i₁ : Fin (m + 1) := ⟨(i : ℕ) + 1, by omega⟩
    have hi₁ : i₁ ≠ i := by rw [Ne, Fin.ext_iff]; dsimp [i₁]; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_eq_single i₁]
    · have h1 : (i₁ : ℕ) = (i : ℕ) + 1 := rfl
      have he1 : 2 * (↑((i : ℕ) + 1) : ℤ) - (m : ℤ) = 2 + (2 * (i : ℤ) - (m : ℤ)) := by
        push_cast; ring
      simp only [equitableLadderZ_apply, equitableLadderY_apply, ↓reduceIte, hi₁.symm, hi₁, h1,
        zpow_neg, sq]
      rw [he1, zpow_add₀ hq, zpow_two]
    · intro k hk hki₁
      have hki : k ≠ i := Finset.ne_of_mem_erase hk
      simp [hki.symm, show (k : ℕ) ≠ (i : ℕ) + 1 from fun h ↦ hki₁ (Fin.ext (by dsimp [i₁]; omega))]
    · intro hmem; exact (hmem (Finset.mem_erase.mpr ⟨hi₁, Finset.mem_univ i₁⟩)).elim
  · have him : (i : ℕ) = m := by omega
    rw [Finset.sum_eq_single i]
    · simp only [equitableLadderZ_apply, equitableLadderY_apply, ↓reduceIte, him]
      rw [show 2 * (m : ℤ) - (m : ℤ) = (m : ℤ) by ring, sub_self, mul_zero, add_zero, sq]
    · intro k _ hki; simp [hki.symm, show (k : ℕ) ≠ (i : ℕ) + 1 by omega]
    · simp

private lemma equitableLadderY_mul_Z_off {q : 𝕜} (m : ℕ) {i j : Fin (m + 1)} (hij : i ≠ j) :
    (equitableLadderY q m * equitableLadderZ q m) i j =
      equitableLadderY q m i i * equitableLadderZ q m i j +
        equitableLadderY q m i j * equitableLadderZ q m j j := by
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_eq_single j]
  · intro k hk hkj
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    by_cases h1 : (i : ℕ) = (k : ℕ) + 1
    · simp [equitableLadderZ_apply, hkj, show (j : ℕ) ≠ (k : ℕ) + 1 from
        fun h ↦ hij (Fin.ext (by omega))]
    · simp [equitableLadderY_apply, Ne.symm hki, h1]
  · intro hmem; exact (hmem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)).elim

private lemma equitableLadderZ_mul_Y_off {q : 𝕜} (m : ℕ) {i j : Fin (m + 1)} (hij : i ≠ j) :
    (equitableLadderZ q m * equitableLadderY q m) i j =
      equitableLadderZ q m i i * equitableLadderY q m i j +
        equitableLadderZ q m i j * equitableLadderY q m j j := by
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_eq_single j]
  · intro k hk hkj
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    by_cases h1 : (k : ℕ) = (i : ℕ) + 1
    · simp [equitableLadderY_apply, hkj, show (k : ℕ) ≠ (j : ℕ) + 1 from
        fun h ↦ hij (Fin.ext (by omega))]
    · simp [equitableLadderZ_apply, Ne.symm hki, h1]
  · intro hmem; exact (hmem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)).elim

/-- `equitableLadderX q m * equitableLadderXInv q m = 1` for `q ≠ 0`. -/
theorem equitableLadderX_mul_XInv {q : 𝕜} (hq : q ≠ 0) (m : ℕ) :
    equitableLadderX q m * equitableLadderXInv q m = 1 := by
  ext i j; rw [equitableLadderX_mul_apply, equitableLadderXInv_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij; rw [← zpow_add₀ hq, show (m : ℤ) - 2 * (i : ℤ) + (2 * (i : ℤ) - (m : ℤ)) = 0 by
      ring, zpow_zero]
  · rw [mul_zero]

/-- `equitableLadderXInv q m * equitableLadderX q m = 1` for `q ≠ 0`. -/
theorem equitableLadderXInv_mul_X {q : 𝕜} (hq : q ≠ 0) (m : ℕ) :
    equitableLadderXInv q m * equitableLadderX q m = 1 := by
  ext i j; rw [mul_equitableLadderX_apply, equitableLadderXInv_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij; rw [← zpow_add₀ hq, show 2 * (i : ℤ) - (m : ℤ) + ((m : ℤ) - 2 * (i : ℤ)) = 0 by
      ring, zpow_zero]
  · rw [zero_mul]

/-- The equitable ladder matrices satisfy the normalized `X`--`Y` relation. -/
theorem equitableLadderX_qcomm_Y {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (m : ℕ) :
    (q - q⁻¹)⁻¹ • (q • (equitableLadderX q m * equitableLadderY q m) -
      q⁻¹ • (equitableLadderY q m * equitableLadderX q m)) = 1 := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, equitableLadderX_mul_apply,
    mul_equitableLadderX_apply, equitableLadderY_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    have hpow : q ^ ((m : ℤ) - 2 * (i : ℤ)) * q ^ (2 * (i : ℤ) - (m : ℤ)) = 1 := by
      rw [← zpow_add₀ hq, show (m : ℤ) - 2 * (i : ℤ) + (2 * (i : ℤ) - (m : ℤ)) = 0 by ring,
        zpow_zero]
    rw [mul_comm (q ^ (2 * (i : ℤ) - (m : ℤ))), hpow, mul_one, mul_one, inv_mul_cancel₀ hqd]
  · simp only [hij, ↓reduceIte]
    by_cases hs : (i : ℕ) = (j : ℕ) + 1
    · simp only [hs, ↓reduceIte]
      rw [show (m : ℤ) - 2 * (↑((j : ℕ) + 1) : ℤ) = -2 + ((m : ℤ) - 2 * (j : ℤ)) by
        push_cast; ring, zpow_add₀ hq, zpow_neg, zpow_two]
      generalize q ^ ((m : ℤ) - 2 * (j : ℤ)) = a
      generalize q ^ (m : ℤ) - q ^ (2 * (j : ℤ) - (m : ℤ)) = b
      field_simp; ring
    · simp [hs]

/-- The equitable ladder matrices satisfy the normalized `Y`--`Z` relation. -/
theorem equitableLadderY_qcomm_Z {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (m : ℕ) :
    (q - q⁻¹)⁻¹ • (q • (equitableLadderY q m * equitableLadderZ q m) -
      q⁻¹ • (equitableLadderZ q m * equitableLadderY q m)) = 1 := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    rw [equitableLadderY_mul_Z_diag hq, equitableLadderZ_mul_Y_diag hq,
      inv_mul_eq_iff_eq_mul₀ hqd, mul_one]
    set a := q ^ (m : ℤ); have ha : a ≠ 0 := zpow_ne_zero _ hq
    generalize q ^ (2 * (i : ℤ) - (m : ℤ)) = b; field_simp; ring
  · rw [equitableLadderY_mul_Z_off m hij, equitableLadderZ_mul_Y_off m hij]
    simp only [hij, ↓reduceIte, mul_eq_zero, or_iff_right (inv_ne_zero hqd), sub_eq_zero]
    by_cases hs1 : (i : ℕ) = (j : ℕ) + 1
    · have h1 : ((i : ℕ) = (j : ℕ) + 1) = True := eq_true hs1
      have h2 : ((j : ℕ) = (i : ℕ) + 1) = False := eq_false (by omega)
      have hi : (i : ℤ) = (j : ℤ) + 1 := by exact_mod_cast hs1
      simp only [equitableLadderY_apply, equitableLadderZ_apply, hij, h1, h2,
        ↓reduceIte, mul_zero, add_zero, zero_mul, zero_add]
      rw [show 2 * (i : ℤ) - (m : ℤ) = 2 + (2 * (j : ℤ) - (m : ℤ)) by omega,
        zpow_add₀ hq, zpow_two]
      generalize q ^ (m : ℤ) = a; generalize q ^ (2 * (j : ℤ) - (m : ℤ)) = d; field_simp
    · by_cases hs2 : (j : ℕ) = (i : ℕ) + 1
      · have h1 : ((i : ℕ) = (j : ℕ) + 1) = False := eq_false hs1
        have h2 : ((j : ℕ) = (i : ℕ) + 1) = True := eq_true hs2
        have hj : (j : ℤ) = (i : ℤ) + 1 := by exact_mod_cast hs2
        simp only [equitableLadderY_apply, equitableLadderZ_apply, hij, h1, h2,
          ↓reduceIte, mul_zero, add_zero, zero_mul, zero_add]
        rw [show 2 * (j : ℤ) - (m : ℤ) = 2 + (2 * (i : ℤ) - (m : ℤ)) by omega,
          zpow_add₀ hq, zpow_two]
        generalize q ^ (-(m : ℤ)) = e; generalize q ^ (2 * (i : ℤ) - (m : ℤ)) = d
        field_simp
      · simp [equitableLadderY_apply, equitableLadderZ_apply, hij, hs1, hs2]

/-- The equitable ladder matrices satisfy the normalized `Z`--`X` relation. -/
theorem equitableLadderZ_qcomm_X {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (m : ℕ) :
    (q - q⁻¹)⁻¹ • (q • (equitableLadderZ q m * equitableLadderX q m) -
      q⁻¹ • (equitableLadderX q m * equitableLadderZ q m)) = 1 := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, equitableLadderX_mul_apply,
    mul_equitableLadderX_apply, equitableLadderZ_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    have hpow : q ^ ((m : ℤ) - 2 * (i : ℤ)) * q ^ (2 * (i : ℤ) - (m : ℤ)) = 1 := by
      rw [← zpow_add₀ hq, show (m : ℤ) - 2 * (i : ℤ) + (2 * (i : ℤ) - (m : ℤ)) = 0 by ring,
        zpow_zero]
    rw [mul_comm (q ^ (2 * (i : ℤ) - (m : ℤ))), hpow, mul_one, mul_one, inv_mul_cancel₀ hqd]
  · simp only [hij, ↓reduceIte]
    by_cases hs : (j : ℕ) = (i : ℕ) + 1
    · have hj : (j : ℤ) = (i : ℤ) + 1 := by exact_mod_cast hs
      have hs' : ((j : ℕ) = (i : ℕ) + 1) = True := eq_true hs
      have hqm2 : q ^ (-2 : ℤ) = q⁻¹ ^ 2 := by rw [zpow_neg, zpow_ofNat, inv_pow]
      simp only [hs', ↓reduceIte]
      rw [show (m : ℤ) - 2 * (j : ℤ) = -2 + ((m : ℤ) - 2 * (i : ℤ)) by omega,
        zpow_add₀ hq, hqm2]
      generalize q ^ ((m : ℤ) - 2 * (i : ℤ)) = a
      generalize q ^ (-(m : ℤ)) - q ^ (2 * (j : ℤ) - (m : ℤ)) = b
      field_simp; ring
    · simp [hs]

/-- The `(m + 1)`-dimensional `[y]_{\mathrm{col}}` matrix representation of `Equitable 𝕜 q`
for `q ≠ 0` and `q - q⁻¹ ≠ 0`. -/
def equitableLadderRep {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (m : ℕ) :
    Equitable 𝕜 q →ₐ[𝕜] Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
  eqLift q (equitableLadderX q m) (equitableLadderXInv q m) (equitableLadderY q m)
    (equitableLadderZ q m) (equitableLadderX_mul_XInv hq m) (equitableLadderXInv_mul_X hq m)
    (equitableLadderX_qcomm_Y hq hqd m) (equitableLadderY_qcomm_Z hq hqd m)
    (equitableLadderZ_qcomm_X hq hqd m)

@[simp] theorem equitableLadderRep_x {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (m : ℕ) :
    equitableLadderRep hq hqd m (eqX q) = equitableLadderX q m := eqLift_x ..

@[simp] theorem equitableLadderRep_xInv {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (m : ℕ) :
    equitableLadderRep hq hqd m (eqXInv q) = equitableLadderXInv q m := eqLift_xInv ..

@[simp] theorem equitableLadderRep_y {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (m : ℕ) :
    equitableLadderRep hq hqd m (eqY q) = equitableLadderY q m := eqLift_y ..

@[simp] theorem equitableLadderRep_z {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (m : ℕ) :
    equitableLadderRep hq hqd m (eqZ q) = equitableLadderZ q m := eqLift_z ..

/-- In dimension `m = 0`, `equitableLadderRep` maps `X` to the $1 \times 1$ identity matrix. -/
theorem equitableLadderRep_zero_x {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableLadderRep hq hqd 0 (eqX q) = 1 := by ext i j; fin_cases i; fin_cases j; simp

/-- In dimension `m = 0`, `equitableLadderRep` maps `X⁻¹` to the $1 \times 1$ identity matrix. -/
theorem equitableLadderRep_zero_xInv {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableLadderRep hq hqd 0 (eqXInv q) = 1 := by ext i j; fin_cases i; fin_cases j; simp

/-- In dimension `m = 0`, `equitableLadderRep` maps `Y` to the $1 \times 1$ identity matrix. -/
theorem equitableLadderRep_zero_y {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableLadderRep hq hqd 0 (eqY q) = 1 := by ext i j; fin_cases i; fin_cases j; simp

/-- In dimension `m = 0`, `equitableLadderRep` maps `Z` to the $1 \times 1$ identity matrix. -/
theorem equitableLadderRep_zero_z {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableLadderRep hq hqd 0 (eqZ q) = 1 := by ext i j; fin_cases i; fin_cases j; simp

/-- Explicit $2 \times 2$ matrix of `X` in `equitableLadderRep hq hqd 1`. -/
theorem equitableLadderRep_one_x {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableLadderRep hq hqd 1 (eqX q) = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then q else if i = 1 ∧ j = 1 then q⁻¹ else 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Explicit $2 \times 2$ matrix of `X⁻¹` in `equitableLadderRep hq hqd 1`. -/
theorem equitableLadderRep_one_xInv {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableLadderRep hq hqd 1 (eqXInv q) = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then q⁻¹ else if i = 1 ∧ j = 1 then q else 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Explicit $2 \times 2$ matrix of `Y` in `equitableLadderRep hq hqd 1`. -/
theorem equitableLadderRep_one_y {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableLadderRep hq hqd 1 (eqY q) = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then q⁻¹ else if i = 1 ∧ j = 0 then q - q⁻¹
      else if i = 1 ∧ j = 1 then q else 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Explicit $2 \times 2$ matrix of `Z` in `equitableLadderRep hq hqd 1`. -/
theorem equitableLadderRep_one_z {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableLadderRep hq hqd 1 (eqZ q) = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then q⁻¹ else if i = 0 ∧ j = 1 then q⁻¹ - q
      else if i = 1 ∧ j = 1 then q else 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- For `m = 0` over `ℂ`, `equitableLadderRep` coincides with `LadderModule.rep q 0 1` composed
with `equitableEquivTauCeti` in the ladder basis `LadderModule.basis q 0 1`. -/
theorem equitableLadderRep_zero_eq_toMatrix {q : ℂ} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableLadderRep hq hqd 0 =
      (LinearMap.toMatrixAlgEquiv (LadderModule.basis q 0 1)).toAlgHom.comp
        ((@LadderModule.rep q 0 1 ⟨hq⟩).comp (equitableEquivTauCeti hq hqd).toAlgHom) := by
  let _ : Fact (q ≠ 0) := ⟨hq⟩
  apply eq_hom_ext <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrixAlgEquiv_apply, ← LadderModule.smul_def]

/-- For `m = 1` over `ℂ`, `equitableLadderRep` coincides with `LadderModule.rep q 1 1` composed
with `equitableEquivTauCeti` in the ladder basis `LadderModule.basis q 1 1`. -/
theorem equitableLadderRep_one_eq_toMatrix {q : ℂ} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableLadderRep hq hqd 1 =
      (LinearMap.toMatrixAlgEquiv (LadderModule.basis q 1 1)).toAlgHom.comp
        ((@LadderModule.rep q 1 1 ⟨hq⟩).comp (equitableEquivTauCeti hq hqd).toAlgHom) := by
  let _ : Fact (q ≠ 0) := ⟨hq⟩
  apply eq_hom_ext
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrixAlgEquiv_apply, ← LadderModule.smul_def]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrixAlgEquiv_apply, ← LadderModule.smul_def, quantumInteger_one hqd]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrixAlgEquiv_apply, ← LadderModule.smul_def, mul_smul,
        quantumInteger_one hqd]
    field_simp; ring

end EquitableLadder

/-! ### 5. Nontriviality and non-commutativity witnesses -/

section Witnesses

variable {𝕜 : Type*} [Field 𝕜]

/-- `Chevalley 𝕜 q` is nontrivial for every field `𝕜` and every parameter `q : 𝕜`. -/
instance instNontrivialChevalley (q : 𝕜) : Nontrivial (Chevalley 𝕜 q) :=
  (chevLift q (0 : 𝕜) 0 1 1 (mul_one 1) (mul_one 1) (by simp) (by simp) (by simp)).toRingHom
    |>.domain_nontrivial

/-- `Equitable 𝕜 q` is nontrivial whenever `q ≠ 0` and `q - q⁻¹ ≠ 0`. -/
theorem nontrivial_equitable {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    Nontrivial (Equitable 𝕜 q) := (equitableLadderRep hq hqd 0).toRingHom.domain_nontrivial

/-- `BorelAlg 𝕜 q` is nontrivial whenever `q ≠ 0` and `q - q⁻¹ ≠ 0`. -/
theorem nontrivial_borelAlg {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) : Nontrivial (BorelAlg 𝕜 q) :=
  ((equitableLadderRep hq hqd 0).comp (borelToEquitable q)).toRingHom.domain_nontrivial

/-- Concrete nonvanishing witness: the equitable Casimir element of `Equitable ℂ 2` is nonzero. -/
theorem eqCasimir_two_ne_zero : eqCasimir (2 : ℂ) ≠ 0 := by
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hd : (2 : ℂ) - (2 : ℂ)⁻¹ ≠ 0 := by norm_num
  intro h0
  have h00 := congrArg (fun a ↦ equitableLadderRep h2 hd 0 a 0 0) h0
  rw [eqCasimir_def] at h00
  simp [Matrix.mul_apply] at h00
  norm_num at h00

/-- Concrete non-commutativity witness: `X * Y ≠ Y * X` in `Equitable ℂ 2`. -/
theorem eqX_mul_eqY_ne_eqY_mul_eqX_two :
    eqX (2 : ℂ) * eqY (2 : ℂ) ≠ eqY (2 : ℂ) * eqX (2 : ℂ) := by
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hd : (2 : ℂ) - (2 : ℂ)⁻¹ ≠ 0 := by norm_num
  intro h
  have h10 := congrArg (fun a ↦ equitableLadderRep h2 hd 1 a 1 0) h
  simp only [map_mul, equitableLadderRep_x, equitableLadderRep_y, Matrix.mul_apply] at h10
  rw [Fin.sum_univ_two] at h10; simp at h10; norm_num at h10

end Witnesses

end QuantumGroup
