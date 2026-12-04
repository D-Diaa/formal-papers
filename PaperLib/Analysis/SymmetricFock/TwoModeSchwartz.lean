/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SymmetricFock.CreationAnnihilation
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.SymmetricFock.Weyl
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Two-Mode Bosonic Fock Space, Rapid-Decay Schwartz Core, and Two-Mode CCRs

Develops the two-mode bosonic Fock space `SymmetricFock.SymFock SymmetricFock.TwoModeOneParticle`,
its Fock-number orthonormal Hilbert basis `SymmetricFock.twoModeHilbertBasis`, the rapid-decay
Schwartz core `SymmetricFock.SchwartzFock H` for any complex Hilbert space `H`, total creation,
annihilation, number, and polynomially bounded Fock-diagonal weight operators on `SchwartzFock`,
and the two-mode canonical commutation relations (CCRs) and number pull-through identities.

## Main declarations

* `SymmetricFock.TwoModeOneParticle`, `SymmetricFock.twoModeBasisVec`,
  `SymmetricFock.twoModeKet`, `SymmetricFock.inner_twoModeKet_expVec`,
  `SymmetricFock.orthonormal_twoModeKet`, `SymmetricFock.twoModeHilbertBasis`
* `SymmetricFock.SchwartzFock`, `SymmetricFock.finiteParticleSubmodule_le_schwartzFock`,
  `SymmetricFock.expVec_mem_schwartzFock`, `SymmetricFock.schwartzFock_le_numberOp_domain`,
  `SymmetricFock.schwartzFock_le_fockWeightDomain`, `SymmetricFock.annihilSchwartz`,
  `SymmetricFock.createSchwartz`, `SymmetricFock.numberSchwartz`,
  `SymmetricFock.fockWeightSchwartz`
* `SymmetricFock.twoModeKetSchwartz`, `SymmetricFock.expVecSchwartz`,
  `SymmetricFock.twoModeAnnihil`, `SymmetricFock.twoModeCreate`, `SymmetricFock.twoModeNumber`,
  `SymmetricFock.twoModeWeight`, and two-mode CCR and number pull-through theorems
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Submodule
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Real Topology

namespace SymmetricFock

open PaperLib.SymmetricFock

universe u

private theorem inner_self_eq_ofReal_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v : E) : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

/-! ### 1. Two-Mode One-Particle Space and Fock-Number Hilbert Basis -/

/-- The two-mode one-particle complex Hilbert space $\mathbb{C}^2$. -/
abbrev TwoModeOneParticle : Type := EuclideanSpace ℂ (Fin 2)

/-- Canonical orthonormal basis vector $e_j$ ($j \in \{0, 1\}$) of `TwoModeOneParticle`. -/
@[expose] def twoModeBasisVec (j : Fin 2) : TwoModeOneParticle :=
  EuclideanSpace.single j (1 : ℂ)

/-- Unfolding lemma for `twoModeBasisVec`. -/
theorem twoModeBasisVec_def (j : Fin 2) :
    twoModeBasisVec j = EuclideanSpace.single j (1 : ℂ) := rfl

@[simp, grind =] theorem twoModeBasisVec_apply (i j : Fin 2) :
    twoModeBasisVec i j = if j = i then (1 : ℂ) else 0 := by
  rw [twoModeBasisVec_def, EuclideanSpace.single, PiLp.single_apply]

@[simp, grind =] theorem inner_twoModeBasisVec_left (j : Fin 2) (f : TwoModeOneParticle) :
    ⟪twoModeBasisVec j, f⟫_ℂ = f j := by
  rw [twoModeBasisVec_def, EuclideanSpace.inner_single_left, map_one, one_mul]

@[simp, grind =] theorem inner_twoModeBasisVec_right (f : TwoModeOneParticle) (j : Fin 2) :
    ⟪f, twoModeBasisVec j⟫_ℂ = conj (f j) := by
  rw [twoModeBasisVec_def, EuclideanSpace.inner_single_right, one_mul]

@[grind =] theorem inner_twoModeBasisVec (i j : Fin 2) :
    ⟪twoModeBasisVec i, twoModeBasisVec j⟫_ℂ = if i = j then 1 else 0 := by
  rw [inner_twoModeBasisVec_left, twoModeBasisVec_apply, eq_comm]

/-- The standard basis vectors `twoModeBasisVec 0`, `twoModeBasisVec 1` are orthonormal. -/
theorem orthonormal_twoModeBasisVec : Orthonormal ℂ twoModeBasisVec :=
  EuclideanSpace.orthonormal_single

@[simp, grind =] theorem norm_twoModeBasisVec (j : Fin 2) : ‖twoModeBasisVec j‖ = 1 :=
  orthonormal_twoModeBasisVec.1 j

/-- Coordinate expansion of any vector in `TwoModeOneParticle`. -/
theorem twoModeOneParticle_eq_add (f : TwoModeOneParticle) :
    f = f 0 • twoModeBasisVec 0 + f 1 • twoModeBasisVec 1 := by
  ext j; fin_cases j <;> simp

/-- Squared norm in `TwoModeOneParticle`. -/
theorem norm_sq_twoModeOneParticle (f : TwoModeOneParticle) :
    ‖f‖ ^ 2 = ‖f 0‖ ^ 2 + ‖f 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

/-- Raw unnormalized $(n_1, n_2)$-photon sector vector obtained by applying `createSector`
$n_1$ times with `twoModeBasisVec 0` to `(twoModeBasisVec 1)^{\otimes n_2}`. -/
@[expose] def twoModeRawKet : ∀ (n₁ n₂ : ℕ), SymSector TwoModeOneParticle (n₂ + n₁)
  | 0, n₂ => symPow n₂ (twoModeBasisVec 1)
  | m₁ + 1, n₂ => createSector (n₂ + m₁) (twoModeBasisVec 0) (twoModeRawKet m₁ n₂)

/-- Normalized two-mode Fock number state $|n_1, n_2\rangle$ in `SymFock TwoModeOneParticle`. -/
@[expose] def twoModeKet (n₁ n₂ : ℕ) : SymFock TwoModeOneParticle :=
  (((Real.sqrt (n₁.factorial : ℝ))⁻¹ : ℝ) : ℂ) • sectorIncl (n₂ + n₁) (twoModeRawKet n₁ n₂)

/-- Unfolding lemma for `twoModeKet`. -/
theorem twoModeKet_def (n₁ n₂ : ℕ) :
    twoModeKet n₁ n₂ =
      (((Real.sqrt (n₁.factorial : ℝ))⁻¹ : ℝ) : ℂ) •
        sectorIncl (n₂ + n₁) (twoModeRawKet n₁ n₂) := rfl

/-- The $(0, 0)$ two-mode Fock state equals `vacuum`. -/
@[simp, grind =] theorem twoModeKet_zero_zero : twoModeKet 0 0 = vacuum := by
  rw [twoModeKet_def, twoModeRawKet]
  change (((Real.sqrt (Nat.factorial 0 : ℝ))⁻¹ : ℝ) : ℂ) •
    sectorIncl 0 (symPow 0 (twoModeBasisVec 1)) = vacuum
  rw [Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, inv_one, Complex.ofReal_one, one_smul,
    symPow_zero_eq_const (twoModeBasisVec 1) 0, vacuum_def]

/-- Every two-mode Fock state `twoModeKet n₁ n₂` belongs to `FiniteParticleSubmodule`. -/
theorem twoModeKet_mem_finiteParticleSubmodule (n₁ n₂ : ℕ) :
    twoModeKet n₁ n₂ ∈ FiniteParticleSubmodule TwoModeOneParticle :=
  Submodule.smul_mem _ _ (sectorIncl_mem_finiteParticleSubmodule _ _)

private theorem finiteParticleSubmodule_le_numberOp_domain_aux
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    FiniteParticleSubmodule H ≤ (numberOp (H := H)).domain := by
  intro Ψ hΨ; rw [mem_numberOp_domain_iff]
  exact summable_of_ne_finset_zero (s := hΨ.toFinset) fun n hn ↦ by
    have h0 : Ψ n = 0 := by by_contra hne; exact hn (hΨ.mem_toFinset.mpr hne)
    simp [h0]

/-- Every two-mode Fock state `twoModeKet n₁ n₂` belongs to `numberOp.domain`. -/
theorem twoModeKet_mem_numberOp_domain (n₁ n₂ : ℕ) :
    twoModeKet n₁ n₂ ∈ (numberOp (H := TwoModeOneParticle)).domain :=
  finiteParticleSubmodule_le_numberOp_domain_aux (twoModeKet_mem_finiteParticleSubmodule n₁ n₂)

/-- Every two-mode Fock state `twoModeKet n₁ n₂` belongs to `numberOpSqrt.domain`. -/
theorem twoModeKet_mem_numberOpSqrt_domain (n₁ n₂ : ℕ) :
    twoModeKet n₁ n₂ ∈ (numberOpSqrt (H := TwoModeOneParticle)).domain :=
  numberOp_domain_le_numberOpSqrt_domain (twoModeKet_mem_numberOp_domain n₁ n₂)

private theorem inner_twoModeRawKet_symPow (n₁ n₂ : ℕ) (f : TwoModeOneParticle) :
    (((Real.sqrt ((n₂ + n₁).factorial : ℝ))⁻¹ : ℝ) : ℂ) *
        ⟪twoModeRawKet n₁ n₂, symPow (n₂ + n₁) f⟫_ℂ =
      (((Real.sqrt (n₂.factorial : ℝ))⁻¹ : ℝ) : ℂ) * (f 0 ^ n₁ * f 1 ^ n₂) := by
  induction n₁ with
  | zero => simp [twoModeRawKet]
  | succ m₁ ih =>
    have ha : annihilSector (n₂ + m₁) (twoModeBasisVec 0) (symPow (n₂ + (m₁ + 1)) f) =
        (((Real.sqrt ((n₂ + m₁ : ℕ) + 1 : ℝ) : ℝ) : ℂ) * ⟪twoModeBasisVec 0, f⟫_ℂ) •
          symPow (n₂ + m₁) f :=
      annihilSector_symPow (n₂ + m₁) (twoModeBasisVec 0) f
    rw [twoModeRawKet, inner_createSector_left, ha, inner_smul_right, inner_twoModeBasisVec_left]
    have h1 : (0 : ℝ) < n₂ + m₁ + 1 := by positivity
    have hsqrt : (Real.sqrt ((n₂ + (m₁ + 1)).factorial : ℝ))⁻¹ *
        Real.sqrt (n₂ + m₁ + 1 : ℝ) = (Real.sqrt ((n₂ + m₁).factorial : ℝ))⁻¹ := by
      rw [← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_add,
        Nat.cast_one, Real.sqrt_mul h1.le, mul_inv, mul_comm ((Real.sqrt (n₂ + m₁ + 1 : ℝ))⁻¹),
        mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr h1).ne', mul_one]
    calc (((Real.sqrt ((n₂ + (m₁ + 1)).factorial : ℝ))⁻¹ : ℝ) : ℂ) *
          ((((Real.sqrt ((n₂ + m₁ : ℕ) + 1 : ℝ) : ℝ) : ℂ) * f 0) *
            ⟪twoModeRawKet m₁ n₂, symPow (n₂ + m₁) f⟫_ℂ)
        = ((((Real.sqrt ((n₂ + (m₁ + 1)).factorial : ℝ))⁻¹ * Real.sqrt (n₂ + m₁ + 1 : ℝ) : ℝ) : ℂ) *
            ⟪twoModeRawKet m₁ n₂, symPow (n₂ + m₁) f⟫_ℂ) * f 0 := by push_cast; ring
      _ = ((((Real.sqrt (n₂.factorial : ℝ))⁻¹ : ℝ) : ℂ) * (f 0 ^ m₁ * f 1 ^ n₂)) * f 0 := by
            rw [hsqrt, ih]
      _ = (((Real.sqrt (n₂.factorial : ℝ))⁻¹ : ℝ) : ℂ) * (f 0 ^ (m₁ + 1) * f 1 ^ n₂) := by
            rw [pow_succ]; ring

/-- Overlap of `twoModeKet n₁ n₂` with an exponential vector `expVec f`:
`⟪twoModeKet n₁ n₂, expVec f⟫_ℂ = (f 0 ^ n₁ * f 1 ^ n₂) / √(n₁! * n₂!)`. -/
@[simp, grind =] theorem inner_twoModeKet_expVec (n₁ n₂ : ℕ) (f : TwoModeOneParticle) :
    ⟪twoModeKet n₁ n₂, expVec f⟫_ℂ =
      (f 0 ^ n₁ * f 1 ^ n₂) /
        ((Real.sqrt ((n₁.factorial * n₂.factorial : ℕ) : ℝ) : ℝ) : ℂ) := by
  rw [twoModeKet_def, inner_smul_left, inner_sectorIncl_left, expVec_apply, inner_smul_right,
    Complex.conj_ofReal, inner_twoModeRawKet_symPow, Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), ← mul_assoc, ← Complex.ofReal_mul, ← mul_inv,
    div_eq_inv_mul, Complex.ofReal_inv, mul_comm]

private theorem annihilSector_twoModeRawKet_zero (n₁ n₂ : ℕ) :
    annihilSector (n₂ + n₁) (twoModeBasisVec 0) (twoModeRawKet (n₁ + 1) n₂) =
      ((n₁ + 1 : ℕ) : ℂ) • twoModeRawKet n₁ n₂ := by
  induction n₁ with
  | zero =>
    cases n₂ with
    | zero =>
      have h0 : annihilSector (0 + 0) (twoModeBasisVec 0) (twoModeRawKet (0 + 1) 0) =
          annihilSector 0 (twoModeBasisVec 0)
            (createSector 0 (twoModeBasisVec 0) (symPow 0 (twoModeBasisVec 1))) := rfl
      rw [h0, annihilSector_createSector_zero, inner_twoModeBasisVec]; simp [twoModeRawKet]
    | succ k₂ =>
      have hccr := annihilSector_createSector_succ k₂ (twoModeBasisVec 0) (twoModeBasisVec 0)
        (symPow (k₂ + 1) (twoModeBasisVec 1))
      rw [annihilSector_symPow, inner_twoModeBasisVec] at hccr
      simp only [Fin.reduceEq, ↓reduceIte, mul_zero, zero_smul, map_zero, sub_zero] at hccr
      simpa [twoModeRawKet] using hccr
  | succ m₁ ih =>
    have hccr := annihilSector_createSector_succ (n₂ + m₁) (twoModeBasisVec 0)
      (twoModeBasisVec 0) (twoModeRawKet (m₁ + 1) n₂)
    rw [inner_twoModeBasisVec] at hccr
    simp only [↓reduceIte, one_smul] at hccr
    have h0 : annihilSector (n₂ + (m₁ + 1)) (twoModeBasisVec 0) (twoModeRawKet (m₁ + 1 + 1) n₂) =
        annihilSector (n₂ + m₁ + 1) (twoModeBasisVec 0)
          (createSector (n₂ + m₁ + 1) (twoModeBasisVec 0) (twoModeRawKet (m₁ + 1) n₂)) := rfl
    rw [h0, sub_eq_iff_eq_add.mp hccr, ih, map_smul]
    change twoModeRawKet (m₁ + 1) n₂ + ((m₁ + 1 : ℕ) : ℂ) • twoModeRawKet (m₁ + 1) n₂ =
      ((m₁ + 1 + 1 : ℕ) : ℂ) • twoModeRawKet (m₁ + 1) n₂
    nth_rw 1 [← one_smul ℂ (twoModeRawKet (m₁ + 1) n₂)]
    rw [← add_smul]
    congr 1; push_cast; ring

private theorem inner_twoModeRawKet_of_eq {n₁ n₂ m₁ m₂ : ℕ} (h : n₂ + n₁ = m₂ + m₁) :
    ⟪twoModeRawKet n₁ n₂, h ▸ twoModeRawKet m₁ m₂⟫_ℂ =
      if n₁ = m₁ then ((n₁.factorial : ℝ) : ℂ) else 0 := by
  induction n₁ generalizing m₁ n₂ m₂ with
  | zero =>
    cases m₁ with
    | zero =>
      obtain rfl : n₂ = m₂ := by omega
      simp [twoModeRawKet]
    | succ k₁ =>
      simp only [eq_comm (a := 0), Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      obtain rfl : n₂ = m₂ + k₁ + 1 := by omega
      have h0 : ⟪symPow (m₂ + k₁ + 1) (twoModeBasisVec 1),
          createSector (m₂ + k₁) (twoModeBasisVec 0) (twoModeRawKet k₁ m₂)⟫_ℂ = 0 := by
        rw [inner_createSector_right, annihilSector_symPow, inner_twoModeBasisVec]
        have h01 : (if (0 : Fin 2) = 1 then (1 : ℂ) else 0) = 0 := rfl
        rw [h01, mul_zero, zero_smul, inner_zero_left]
      simpa [twoModeRawKet] using h0
  | succ k₁ ih =>
    cases m₁ with
    | zero =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      obtain rfl : m₂ = n₂ + (k₁ + 1) := by omega
      have h0 : ⟪symPow (n₂ + k₁ + 1) (twoModeBasisVec 1),
          createSector (n₂ + k₁) (twoModeBasisVec 0) (twoModeRawKet k₁ n₂)⟫_ℂ = 0 := by
        rw [inner_createSector_right, annihilSector_symPow, inner_twoModeBasisVec]
        have h01 : (if (0 : Fin 2) = 1 then (1 : ℂ) else 0) = 0 := rfl
        rw [h01, mul_zero, zero_smul, inner_zero_left]
      have htr : ∀ (N : ℕ) (hN : n₂ + (k₁ + 1) = N),
          ⟪twoModeRawKet (k₁ + 1) n₂, hN ▸ twoModeRawKet 0 (n₂ + (k₁ + 1))⟫_ℂ = 0 := by
        rintro _ rfl
        rw [← inner_conj_symm]
        exact (congrArg (starRingEnd ℂ) h0).trans (map_zero (starRingEnd ℂ))
      exact htr _ h
    | succ l₁ =>
      have hk : n₂ + k₁ = m₂ + l₁ := by omega
      have hcast_aux : ∀ (N : ℕ) (hN : N = m₂ + l₁),
          (by omega : N + 1 = m₂ + (l₁ + 1)) ▸ twoModeRawKet (l₁ + 1) m₂ =
            createSector N (twoModeBasisVec 0) (hN ▸ twoModeRawKet l₁ m₂) := by
        rintro _ rfl; rfl
      have hcast := hcast_aux (n₂ + k₁) hk
      rw [twoModeRawKet, hcast, inner_createSector_left]
      have han_aux : ∀ (N : ℕ) (hN : N = m₂ + l₁),
          annihilSector N (twoModeBasisVec 0)
            (createSector N (twoModeBasisVec 0) (hN ▸ twoModeRawKet l₁ m₂)) =
            ((l₁ + 1 : ℕ) : ℂ) • (hN ▸ twoModeRawKet l₁ m₂) := by
        rintro _ rfl; simpa [twoModeRawKet] using annihilSector_twoModeRawKet_zero l₁ m₂
      rw [han_aux (n₂ + k₁) hk, inner_smul_right, ih hk]
      by_cases hkl : k₁ = l₁
      · subst hkl; simp only [↓reduceIte, Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
      · simp [Nat.add_right_cancel_iff, hkl]

/-- Inner product of two-mode Fock states:
`⟪twoModeKet n₁ n₂, twoModeKet m₁ m₂⟫_ℂ = if (n₁, n₂) = (m₁, m₂) then 1 else 0`. -/
@[simp, grind =] theorem inner_twoModeKet (n₁ n₂ m₁ m₂ : ℕ) :
    ⟪twoModeKet n₁ n₂, twoModeKet m₁ m₂⟫_ℂ = if (n₁, n₂) = (m₁, m₂) then 1 else 0 := by
  rw [twoModeKet_def, twoModeKet_def, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rcases eq_or_ne (n₂ + n₁) (m₂ + m₁) with h | hne
  · have hsec_aux : ∀ (M : ℕ) (φ : SymSector TwoModeOneParticle M) (hM : n₂ + n₁ = M),
        ⟪sectorIncl (n₂ + n₁) (twoModeRawKet n₁ n₂), sectorIncl M φ⟫_ℂ =
          ⟪(hM ▸ twoModeRawKet n₁ n₂ : SymSector TwoModeOneParticle M), φ⟫_ℂ := by
      rintro _ φ rfl; rw [inner_sectorIncl_left, sectorIncl_apply_same]
    rw [hsec_aux (m₂ + m₁) (twoModeRawKet m₁ m₂) h,
      ← inner_conj_symm (h ▸ twoModeRawKet n₁ n₂) (twoModeRawKet m₁ m₂),
      inner_twoModeRawKet_of_eq h.symm]
    by_cases h1 : n₁ = m₁
    · subst h1; obtain rfl : n₂ = m₂ := by omega
      simp only [↓reduceIte, Complex.conj_ofReal]
      have hpos : (0 : ℝ) < n₁.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n₁)
      exact_mod_cast (show (Real.sqrt (n₁.factorial : ℝ))⁻¹ *
          ((Real.sqrt (n₁.factorial : ℝ))⁻¹ * (n₁.factorial : ℝ)) = 1 by
        rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne'])
    · have hp : (n₁, n₂) ≠ (m₁, m₂) := fun hp ↦ h1 (Prod.mk.inj hp).1
      simp [Ne.symm h1, hp]
  · have hp : (n₁, n₂) ≠ (m₁, m₂) := fun hp ↦ by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp; exact hne rfl
    have h0 : ⟪sectorIncl (n₂ + n₁) (twoModeRawKet n₁ n₂),
        sectorIncl (m₂ + m₁) (twoModeRawKet m₁ m₂)⟫_ℂ = 0 := by
      rw [inner_sectorIncl_left, sectorIncl_apply_of_ne hne, inner_zero_right]
    simp [hp, h0]

/-- The two-mode Fock states `twoModeKet` form an orthonormal family in
`SymFock TwoModeOneParticle`. -/
theorem orthonormal_twoModeKet : Orthonormal ℂ (fun p : ℕ × ℕ ↦ twoModeKet p.1 p.2) := by
  rw [orthonormal_iff_ite]; rintro ⟨n₁, n₂⟩ ⟨m₁, m₂⟩; exact inner_twoModeKet n₁ n₂ m₁ m₂

@[simp, grind =] theorem norm_twoModeKet (n₁ n₂ : ℕ) : ‖twoModeKet n₁ n₂‖ = 1 :=
  orthonormal_twoModeKet.1 (n₁, n₂)

private theorem norm_sub_sum_orthonormal_sq {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {v : ι → E} (hv : Orthonormal ℂ v) (x : E) (s : Finset ι) :
    ‖x - ∑ i ∈ s, ⟪v i, x⟫_ℂ • v i‖ ^ 2 = ‖x‖ ^ 2 - ∑ i ∈ s, ‖⟪v i, x⟫_ℂ‖ ^ 2 := by
  classical
  have hij := orthonormal_iff_ite.mp hv
  have hxv : ∀ i : ι, ⟪x, v i⟫_ℂ = (starRingEnd ℂ) ⟪v i, x⟫_ℂ :=
    fun i ↦ (inner_conj_symm (𝕜 := ℂ) x (v i)).symm
  have hcross : (∑ i ∈ s, (starRingEnd ℂ) ⟪v i, x⟫_ℂ * ⟪v i, x⟫_ℂ) =
      ((∑ i ∈ s, ‖⟪v i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hc : ((‖x - ∑ i ∈ s, ⟪v i, x⟫_ℂ • v i‖ ^ 2 : ℝ) : ℂ) =
      ((‖x‖ ^ 2 - ∑ i ∈ s, ‖⟪v i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_self_eq_ofReal_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_self_eq_ofReal_norm_sq]
    simp_rw [inner_sum, inner_smul_right, sum_inner, inner_smul_left, hxv]
    have hsum_norm : (∑ i ∈ s, ⟪v i, x⟫_ℂ * ∑ j ∈ s, (starRingEnd ℂ) ⟪v j, x⟫_ℂ * ⟪v j, v i⟫_ℂ) =
        ((∑ i ∈ s, ‖⟪v i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hcross]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hrow : (∑ j ∈ s, (starRingEnd ℂ) ⟪v j, x⟫_ℂ * ⟪v j, v i⟫_ℂ) =
          ∑ j ∈ s, if j = i then (starRingEnd ℂ) ⟪v j, x⟫_ℂ else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [hij j i]
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
      rw [hrow, Finset.sum_ite_eq']; simp only [hi, ↓reduceIte, mul_comm]
    have hcross2 : (∑ i ∈ s, ⟪v i, x⟫_ℂ * (starRingEnd ℂ) ⟪v i, x⟫_ℂ) =
        ((∑ i ∈ s, ‖⟪v i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      simp_rw [mul_comm (⟪v _ , x⟫_ℂ)]; exact hcross
    rw [hsum_norm, hcross2, hcross]; push_cast; ring
  exact Complex.ofReal_injective hc

/-- The orthogonal complement of the span of `{twoModeKet n₁ n₂}` is trivial. -/
theorem orthogonal_span_twoModeKet_eq_bot :
    (Submodule.span ℂ (Set.range (fun p : ℕ × ℕ ↦ twoModeKet p.1 p.2)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro Ψ hΨ
  refine eq_zero_of_forall_inner_expVec_eq_zero fun f ↦ ?_
  rw [← inner_conj_symm Ψ, map_eq_zero]
  have h_tendsto : Tendsto (fun N : ℕ ↦
      ‖expVec f - ∑ p ∈ Finset.range N ×ˢ Finset.range N,
        ⟪twoModeKet p.1 p.2, expVec f⟫_ℂ • twoModeKet p.1 p.2‖ * ‖Ψ‖) atTop (𝓝 0) := by
    have hzero : Tendsto (fun N : ℕ ↦
        ‖expVec f - ∑ p ∈ Finset.range N ×ˢ Finset.range N,
          ⟪twoModeKet p.1 p.2, expVec f⟫_ℂ • twoModeKet p.1 p.2‖ ^ 2) atTop (𝓝 0) := by
      simp_rw [norm_sub_sum_orthonormal_sq orthonormal_twoModeKet (expVec f)]
      have hprod : Tendsto (fun N : ℕ ↦
          ∑ p ∈ Finset.range N ×ˢ Finset.range N, ‖⟪twoModeKet p.1 p.2, expVec f⟫_ℂ‖ ^ 2)
          atTop (𝓝 (‖expVec f‖ ^ 2)) := by
        have hsum_eq : ∀ N : ℕ, (∑ p ∈ Finset.range N ×ˢ Finset.range N,
            ‖⟪twoModeKet p.1 p.2, expVec f⟫_ℂ‖ ^ 2) =
            (∑ n₁ ∈ Finset.range N, (‖f 0‖ ^ 2) ^ n₁ / (n₁.factorial : ℝ)) *
              (∑ n₂ ∈ Finset.range N, (‖f 1‖ ^ 2) ^ n₂ / (n₂.factorial : ℝ)) := fun N ↦ by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun n₁ _ ↦ ?_; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
          rw [inner_twoModeKet_expVec, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, mul_pow,
            Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_mul, ← pow_mul, ← pow_mul,
            mul_comm n₁ 2, mul_comm n₂ 2, pow_mul, pow_mul]; ring
        simp_rw [hsum_eq]
        have hexp : Real.exp (‖f 0‖ ^ 2) * Real.exp (‖f 1‖ ^ 2) = ‖expVec f‖ ^ 2 := by
          rw [← Real.exp_add, ← norm_sq_twoModeOneParticle, ← norm_sq_expVec]
        have h0 := (NormedSpace.expSeries_div_hasSum_exp (‖f 0‖ ^ 2)).tendsto_sum_nat
        have h1 := (NormedSpace.expSeries_div_hasSum_exp (‖f 1‖ ^ 2)).tendsto_sum_nat
        rw [← Real.exp_eq_exp_ℝ] at h0 h1
        exact hexp ▸ h0.mul h1
      have hsub := (tendsto_const_nhds (x := ‖expVec f‖ ^ 2)).sub hprod
      rw [sub_self] at hsub
      exact hsub
    simpa using hzero.sqrt.mul_const ‖Ψ‖
  refine norm_le_zero_iff.mp (ge_of_tendsto h_tendsto (Filter.Eventually.of_forall fun N ↦ ?_))
  let P := ∑ p ∈ Finset.range N ×ˢ Finset.range N,
    ⟪twoModeKet p.1 p.2, expVec f⟫_ℂ • twoModeKet p.1 p.2
  have hP_mem : P ∈ Submodule.span ℂ (Set.range (fun p : ℕ × ℕ ↦ twoModeKet p.1 p.2)) :=
    Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  have hP_orth : ⟪P, Ψ⟫_ℂ = 0 := by
    rw [(Submodule.mem_orthogonal _ _).mp hΨ P hP_mem]
  rw [show ‖⟪expVec f, Ψ⟫_ℂ‖ = ‖⟪expVec f - P, Ψ⟫_ℂ‖ by rw [inner_sub_left, hP_orth, sub_zero]]
  exact norm_inner_le_norm _ _

/-- Canonical Fock-number orthonormal Hilbert basis `{twoModeKet n₁ n₂ | (n₁, n₂) ∈ ℕ × ℕ}`
of `SymFock TwoModeOneParticle`. -/
def twoModeHilbertBasis : HilbertBasis (ℕ × ℕ) ℂ (SymFock TwoModeOneParticle) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_twoModeKet orthogonal_span_twoModeKet_eq_bot

@[simp] theorem coe_twoModeHilbertBasis :
    ⇑twoModeHilbertBasis = fun p : ℕ × ℕ ↦ twoModeKet p.1 p.2 :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-! ### 2. Schwartz Fock Core, Rapid-Decay Operators, and Two-Mode CCRs -/

section SchwartzCore

/-- The rapid-decay Schwartz core $\mathcal{S}(\Gamma_{\mathrm{sym}}(H))$ consisting of Fock
vectors $\Psi = (\Psi_n)_{n \ge 0}$ with $\sum_{n=0}^{\infty} n^k \|\Psi_n\|^2 < \infty$ for
every $k \in \mathbb{N}$. -/
@[expose] def SchwartzFock (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Submodule ℂ (SymFock H) where
  carrier := {Ψ : SymFock H | ∀ k : ℕ, Summable fun n : ℕ ↦ (n : ℝ) ^ k * ‖Ψ n‖ ^ 2}
  zero_mem' := fun _ ↦ by simp
  add_mem' {Ψ Φ} hΨ hΦ k := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (((hΨ k).mul_left 2).add ((hΦ k).mul_left 2))
    have hnorm : ‖(Ψ + Φ) n‖ ^ 2 ≤ 2 * ‖Ψ n‖ ^ 2 + 2 * ‖Φ n‖ ^ 2 :=
      ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_add_le _ _)).trans
        (by nlinarith [sq_nonneg (‖Ψ n‖ - ‖Φ n‖)])
    exact (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans_eq (by ring)
  smul_mem' c {Ψ} hΨ k := ((hΨ k).mul_left (‖c‖ ^ 2)).congr fun n ↦ by
    rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, mul_pow]; ring

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Unfolding lemma for `SchwartzFock`. -/
theorem schwartzFock_def :
    (SchwartzFock H : Set (SymFock H)) =
      {Ψ : SymFock H | ∀ k : ℕ, Summable fun n : ℕ ↦ (n : ℝ) ^ k * ‖Ψ n‖ ^ 2} := rfl

/-- Membership characterization for `SchwartzFock H`. -/
@[simp, grind =] theorem mem_schwartzFock_iff (Ψ : SymFock H) :
    Ψ ∈ SchwartzFock H ↔ ∀ k : ℕ, Summable fun n : ℕ ↦ (n : ℝ) ^ k * ‖Ψ n‖ ^ 2 := Iff.rfl

private theorem add_one_pow_le_two_pow (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    (x + 1) ^ k ≤ 2 ^ k * (x ^ k + 1) := by
  rcases le_total x 1 with h | h
  · exact (pow_le_pow_left₀ (by positivity) (by linarith) k).trans
      (le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hx k]))
  · exact (pow_le_pow_left₀ (by positivity) (by linarith) k).trans_eq (mul_pow 2 x k) |>.trans
      (by gcongr; linarith)

/-- Shifted polynomial moment summability `∑' n, (n + 1) ^ k * ‖Ψ n‖ ^ 2` for `Ψ ∈ SchwartzFock H`.
-/
theorem summable_add_pow_mul_norm_sq_of_mem_schwartzFock {Ψ : SymFock H}
    (hΨ : Ψ ∈ SchwartzFock H) (k : ℕ) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ k * ‖Ψ n‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (((hΨ k).add (hΨ 0)).mul_left (2 ^ k))
  have hpow := add_one_pow_le_two_pow (n : ℝ) n.cast_nonneg k
  rw [← pow_zero (n : ℝ)] at hpow
  exact (mul_le_mul_of_nonneg_right hpow (sq_nonneg _)).trans_eq (by ring)

/-- Every finite-particle vector lies in `SchwartzFock H`. -/
theorem finiteParticleSubmodule_le_schwartzFock :
    FiniteParticleSubmodule H ≤ SchwartzFock H := by
  intro Ψ hΨ k
  exact summable_of_ne_finset_zero (s := hΨ.toFinset) fun n hn ↦ by
    have h0 : Ψ n = 0 := by by_contra hne; exact hn (hΨ.mem_toFinset.mpr hne)
    simp [h0]

/-- Every exponential vector `expVec f` lies in `SchwartzFock H`. -/
theorem expVec_mem_schwartzFock (f : H) : expVec f ∈ SchwartzFock H := by
  intro k
  let w : ℕ → ℂ := fun n ↦ ((Real.sqrt ((n : ℝ) ^ k) : ℝ) : ℂ)
  have hw : ∀ n : ℕ, ‖w n‖ ≤ 2 * (2 ^ k : ℝ) ^ n := fun n ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hsq : Real.sqrt ((n : ℝ) ^ k) ≤ (n : ℝ) ^ k + 1 := by
      rcases le_total ((n : ℝ) ^ k) 1 with h | h
      · exact (Real.sqrt_le_one.mpr h).trans
          (by linarith [pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) k])
      · exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have h2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by norm_cast; exact (Nat.lt_two_pow_self (n := n)).le
    have hn2 : (n : ℝ) ^ k ≤ (2 ^ k : ℝ) ^ n :=
      (pow_le_pow_left₀ n.cast_nonneg h2n k).trans_eq (by rw [← pow_mul, mul_comm n k, pow_mul])
    have h1 : (1 : ℝ) ≤ (2 ^ k : ℝ) := by norm_cast; exact Nat.one_le_two_pow
    have h2 : (n : ℝ) ^ k + 1 ≤ 2 * (2 ^ k : ℝ) ^ n := by linarith [one_le_pow₀ (n := n) h1]
    exact hsq.trans h2
  refine ((mem_fockWeightDomain_iff_summable w (expVec f)).mp
    (expVec_mem_fockWeightDomain_of_exp_bound hw f)).congr fun n ↦ ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]

/-- `SchwartzFock H` is dense in `SymFock H`. -/
theorem dense_schwartzFock : Dense (SchwartzFock H : Set (SymFock H)) :=
  dense_finiteParticleSubmodule.mono finiteParticleSubmodule_le_schwartzFock

/-- `SchwartzFock H` is contained in `numberOp.domain`. -/
theorem schwartzFock_le_numberOp_domain :
    SchwartzFock H ≤ (numberOp (H := H)).domain := fun Ψ hΨ ↦
  (mem_numberOp_domain_iff Ψ).mpr (hΨ 2)

/-- `SchwartzFock H` is contained in `numberOpSqrt.domain`. -/
theorem schwartzFock_le_numberOpSqrt_domain :
    SchwartzFock H ≤ (numberOpSqrt (H := H)).domain :=
  schwartzFock_le_numberOp_domain.trans numberOp_domain_le_numberOpSqrt_domain

/-- `SchwartzFock H` is contained in `fockWeightDomain w` for any polynomially bounded weight `w`.
-/
theorem schwartzFock_le_fockWeightDomain (w : ℕ → ℂ)
    (hw : ∃ C k, ∀ n, ‖w n‖ ≤ C * (n + 1 : ℝ) ^ k) :
    SchwartzFock H ≤ fockWeightDomain w := by
  obtain ⟨C, k, hC⟩ := hw; intro Ψ hΨ; rw [mem_fockWeightDomain_iff_summable]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_add_pow_mul_norm_sq_of_mem_schwartzFock hΨ (2 * k)).mul_left (C ^ 2))
  have h1 := pow_le_pow_left₀ (norm_nonneg (w n)) (hC n) 2
  rw [mul_pow, ← pow_mul, mul_comm k 2] at h1
  exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans_eq (by ring)

/-- Annihilation preserves `SchwartzFock H`. -/
theorem annihilOp_mem_schwartzFock (f : H) {Ψ : SymFock H} (hΨ : Ψ ∈ SchwartzFock H) :
    annihilOp f ⟨Ψ, schwartzFock_le_numberOpSqrt_domain hΨ⟩ ∈ SchwartzFock H := by
  intro k
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (((summable_nat_add_iff 1).mpr (hΨ (k + 1))).mul_left (‖f‖ ^ 2))
  have ha : annihilOp f ⟨Ψ, schwartzFock_le_numberOpSqrt_domain hΨ⟩ n =
      annihilSector n f (Ψ (n + 1)) := annihilOp_apply f ⟨Ψ, _⟩ n
  rw [ha]
  have hsec := pow_le_pow_left₀ (norm_nonneg _)
    ((ContinuousLinearMap.le_opNorm (annihilSector n f) (Ψ (n + 1))).trans
      (mul_le_mul_of_nonneg_right (norm_annihilSector_le n f) (norm_nonneg _))) 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsec
  have hnk : (n : ℝ) ^ k ≤ ((n + 1 : ℕ) : ℝ) ^ k :=
    pow_le_pow_left₀ n.cast_nonneg (by exact_mod_cast Nat.le_succ n) k
  calc (n : ℝ) ^ k * ‖annihilSector n f (Ψ (n + 1))‖ ^ 2
      ≤ ((n + 1 : ℕ) : ℝ) ^ k * (((n : ℝ) + 1) * ‖f‖ ^ 2 * ‖Ψ (n + 1)‖ ^ 2) := by gcongr
    _ = ‖f‖ ^ 2 * (((n + 1 : ℕ) : ℝ) ^ (k + 1) * ‖Ψ (n + 1)‖ ^ 2) := by
          push_cast; rw [pow_succ]; ring

/-- Creation preserves `SchwartzFock H`. -/
theorem createOp_mem_schwartzFock (f : H) {Ψ : SymFock H} (hΨ : Ψ ∈ SchwartzFock H) :
    createOp f ⟨Ψ, schwartzFock_le_numberOpSqrt_domain hΨ⟩ ∈ SchwartzFock H := by
  intro k; rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_add_pow_mul_norm_sq_of_mem_schwartzFock hΨ (k + 1)).mul_left (‖f‖ ^ 2))
  have hc : createOp f ⟨Ψ, schwartzFock_le_numberOpSqrt_domain hΨ⟩ (n + 1) =
      createSector n f (Ψ n) := createOp_apply_succ f ⟨Ψ, _⟩ n
  rw [hc]
  have hsec := pow_le_pow_left₀ (norm_nonneg _)
    ((ContinuousLinearMap.le_opNorm (createSector n f) (Ψ n)).trans
      (mul_le_mul_of_nonneg_right (norm_createSector_le n f) (norm_nonneg _))) 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsec
  calc ((n + 1 : ℕ) : ℝ) ^ k * ‖createSector n f (Ψ n)‖ ^ 2
      ≤ ((n : ℝ) + 1) ^ k * (((n : ℝ) + 1) * ‖f‖ ^ 2 * ‖Ψ n‖ ^ 2) := by push_cast; gcongr
    _ = ‖f‖ ^ 2 * (((n : ℝ) + 1) ^ (k + 1) * ‖Ψ n‖ ^ 2) := by rw [pow_succ]; ring

/-- The bosonic number operator `numberOp` preserves `SchwartzFock H`. -/
theorem numberOp_mem_schwartzFock {Ψ : SymFock H} (hΨ : Ψ ∈ SchwartzFock H) :
    numberOp ⟨Ψ, schwartzFock_le_numberOp_domain hΨ⟩ ∈ SchwartzFock H := by
  intro k; refine (hΨ (k + 2)).congr fun n ↦ ?_
  rw [numberOp_apply, norm_smul, Complex.norm_natCast, mul_pow, pow_add]; ring

/-- Any polynomially bounded sector weight operator preserves `SchwartzFock H`. -/
theorem fockWeightOp_mem_schwartzFock {w : ℕ → ℂ}
    (hw : ∃ C k, ∀ n, ‖w n‖ ≤ C * (n + 1 : ℝ) ^ k)
    {Ψ : SymFock H} (hΨ : Ψ ∈ SchwartzFock H) :
    fockWeightOp (H := H) w ⟨Ψ, schwartzFock_le_fockWeightDomain w hw hΨ⟩ ∈ SchwartzFock H := by
  rcases hw with ⟨C, k, hC⟩; intro m
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_add_pow_mul_norm_sq_of_mem_schwartzFock hΨ (m + 2 * k)).mul_left (C ^ 2))
  have hf : fockWeightOp (H := H) w ⟨Ψ, schwartzFock_le_fockWeightDomain w ⟨C, k, hC⟩ hΨ⟩ n =
      w n • Ψ n := fockWeightOp_apply w ⟨Ψ, _⟩ n
  rw [hf, norm_smul, mul_pow]
  have h1 := pow_le_pow_left₀ (norm_nonneg (w n)) (hC n) 2
  rw [mul_pow, ← pow_mul, mul_comm k 2] at h1
  have hnm : (n : ℝ) ^ m ≤ ((n : ℝ) + 1) ^ m := pow_le_pow_left₀ n.cast_nonneg (by linarith) m
  calc (n : ℝ) ^ m * (‖w n‖ ^ 2 * ‖Ψ n‖ ^ 2)
      ≤ ((n : ℝ) + 1) ^ m * (C ^ 2 * ((n : ℝ) + 1) ^ (2 * k) * ‖Ψ n‖ ^ 2) := by gcongr
    _ = C ^ 2 * (((n : ℝ) + 1) ^ (m + 2 * k) * ‖Ψ n‖ ^ 2) := by rw [pow_add]; ring

/-- Total annihilation endomorphism $a(f)$ on `SchwartzFock H`. -/
@[expose] def annihilSchwartz (f : H) : SchwartzFock H →ₗ[ℂ] SchwartzFock H where
  toFun Ψ := ⟨annihilOp f ⟨Ψ.1, schwartzFock_le_numberOpSqrt_domain Ψ.2⟩,
    annihilOp_mem_schwartzFock f Ψ.2⟩
  map_add' Ψ Φ := Subtype.ext ((annihilOp f).map_add
    ⟨Ψ.1, schwartzFock_le_numberOpSqrt_domain Ψ.2⟩
    ⟨Φ.1, schwartzFock_le_numberOpSqrt_domain Φ.2⟩)
  map_smul' c Ψ := Subtype.ext ((annihilOp f).map_smul c
    ⟨Ψ.1, schwartzFock_le_numberOpSqrt_domain Ψ.2⟩)

/-- Total creation endomorphism $a^*(f)$ on `SchwartzFock H`. -/
@[expose] def createSchwartz (f : H) : SchwartzFock H →ₗ[ℂ] SchwartzFock H where
  toFun Ψ := ⟨createOp f ⟨Ψ.1, schwartzFock_le_numberOpSqrt_domain Ψ.2⟩,
    createOp_mem_schwartzFock f Ψ.2⟩
  map_add' Ψ Φ := Subtype.ext ((createOp f).map_add
    ⟨Ψ.1, schwartzFock_le_numberOpSqrt_domain Ψ.2⟩
    ⟨Φ.1, schwartzFock_le_numberOpSqrt_domain Φ.2⟩)
  map_smul' c Ψ := Subtype.ext ((createOp f).map_smul c
    ⟨Ψ.1, schwartzFock_le_numberOpSqrt_domain Ψ.2⟩)

/-- Total number endomorphism $N$ on `SchwartzFock H`. -/
@[expose] def numberSchwartz : SchwartzFock H →ₗ[ℂ] SchwartzFock H where
  toFun Ψ := ⟨numberOp ⟨Ψ.1, schwartzFock_le_numberOp_domain Ψ.2⟩, numberOp_mem_schwartzFock Ψ.2⟩
  map_add' Ψ Φ := Subtype.ext ((numberOp (H := H)).map_add
    ⟨Ψ.1, schwartzFock_le_numberOp_domain Ψ.2⟩
    ⟨Φ.1, schwartzFock_le_numberOp_domain Φ.2⟩)
  map_smul' c Ψ := Subtype.ext ((numberOp (H := H)).map_smul c
    ⟨Ψ.1, schwartzFock_le_numberOp_domain Ψ.2⟩)

/-- Total polynomially bounded sector-weight endomorphism on `SchwartzFock H`. -/
@[expose] def fockWeightSchwartz (w : ℕ → ℂ)
    (hw : ∃ C k, ∀ n, ‖w n‖ ≤ C * (n + 1 : ℝ) ^ k) :
    SchwartzFock H →ₗ[ℂ] SchwartzFock H where
  toFun Ψ := ⟨fockWeightOp (H := H) w ⟨Ψ.1, schwartzFock_le_fockWeightDomain w hw Ψ.2⟩,
    fockWeightOp_mem_schwartzFock hw Ψ.2⟩
  map_add' Ψ Φ := Subtype.ext ((fockWeightOp (H := H) w).map_add
    ⟨Ψ.1, schwartzFock_le_fockWeightDomain w hw Ψ.2⟩
    ⟨Φ.1, schwartzFock_le_fockWeightDomain w hw Φ.2⟩)
  map_smul' c Ψ := Subtype.ext ((fockWeightOp (H := H) w).map_smul c
    ⟨Ψ.1, schwartzFock_le_fockWeightDomain w hw Ψ.2⟩)

@[simp, grind =] theorem coe_annihilSchwartz (f : H) (Ψ : SchwartzFock H) :
    (annihilSchwartz f Ψ : SymFock H) =
      annihilOp f ⟨Ψ.1, schwartzFock_le_numberOpSqrt_domain Ψ.2⟩ := rfl

@[simp, grind =] theorem coe_createSchwartz (f : H) (Ψ : SchwartzFock H) :
    (createSchwartz f Ψ : SymFock H) =
      createOp f ⟨Ψ.1, schwartzFock_le_numberOpSqrt_domain Ψ.2⟩ := rfl

@[simp, grind =] theorem coe_numberSchwartz (Ψ : SchwartzFock H) :
    (numberSchwartz Ψ : SymFock H) =
      numberOp ⟨Ψ.1, schwartzFock_le_numberOp_domain Ψ.2⟩ := rfl

@[simp, grind =] theorem coe_fockWeightSchwartz (w : ℕ → ℂ)
    (hw : ∃ C k, ∀ n, ‖w n‖ ≤ C * (n + 1 : ℝ) ^ k) (Ψ : SchwartzFock H) :
    (fockWeightSchwartz (H := H) w hw Ψ : SymFock H) =
      fockWeightOp (H := H) w ⟨Ψ.1, schwartzFock_le_fockWeightDomain w hw Ψ.2⟩ := rfl

/-- Canonical commutation relation $a(f) a^*(g) = a^*(g) a(f) + \langle f, g\rangle I$ on
`SchwartzFock H`. -/
theorem annihilSchwartz_comp_createSchwartz (f g : H) :
    annihilSchwartz f ∘ₗ createSchwartz g =
      createSchwartz g ∘ₗ annihilSchwartz f + ⟪f, g⟫_ℂ • LinearMap.id := by
  ext Ψ : 1; apply Subtype.ext
  have h := sub_eq_iff_eq_add.mp
    (annihilOp_createOp_sub_createOp_annihilOp f g (schwartzFock_le_numberOp_domain Ψ.2))
  rw [add_comm] at h; exact h

/-- Commutativity of annihilation operators $a(f) a(g) = a(g) a(f)$ on `SchwartzFock H`. -/
theorem annihilSchwartz_comm (f g : H) :
    annihilSchwartz f ∘ₗ annihilSchwartz g = annihilSchwartz g ∘ₗ annihilSchwartz f := by
  ext Ψ : 1; apply Subtype.ext
  exact annihilOp_comm_on_numberOp_domain f g (schwartzFock_le_numberOp_domain Ψ.2)

/-- Commutativity of creation operators $a^*(f) a^*(g) = a^*(g) a^*(f)$ on `SchwartzFock H`. -/
theorem createSchwartz_comm (f g : H) :
    createSchwartz f ∘ₗ createSchwartz g = createSchwartz g ∘ₗ createSchwartz f := by
  ext Ψ : 1; apply Subtype.ext
  exact createOp_comm_on_numberOp_domain f g (schwartzFock_le_numberOp_domain Ψ.2)

/-- Formal adjointness between `annihilSchwartz f` and `createSchwartz f` on `SchwartzFock H`. -/
theorem inner_annihilSchwartz_eq_inner_createSchwartz (f : H) (Ψ Φ : SchwartzFock H) :
    ⟪(annihilSchwartz f Ψ : SymFock H), (Φ : SymFock H)⟫_ℂ =
      ⟪(Ψ : SymFock H), (createSchwartz f Φ : SymFock H)⟫_ℂ :=
  inner_annihilOp_eq_inner_createOp f
    ⟨Ψ.1, schwartzFock_le_numberOpSqrt_domain Ψ.2⟩
    ⟨Φ.1, schwartzFock_le_numberOpSqrt_domain Φ.2⟩

end SchwartzCore

section TwoModeSchwartz

/-- Two-mode Fock basis state `twoModeKet n₁ n₂` viewed in `SchwartzFock TwoModeOneParticle`. -/
@[expose] def twoModeKetSchwartz (n₁ n₂ : ℕ) : SchwartzFock TwoModeOneParticle :=
  ⟨twoModeKet n₁ n₂,
    finiteParticleSubmodule_le_schwartzFock (twoModeKet_mem_finiteParticleSubmodule n₁ n₂)⟩

@[simp, grind =] theorem coe_twoModeKetSchwartz (n₁ n₂ : ℕ) :
    (twoModeKetSchwartz n₁ n₂ : SymFock TwoModeOneParticle) = twoModeKet n₁ n₂ := rfl

/-- Exponential vector `expVec f` viewed in `SchwartzFock TwoModeOneParticle`. -/
@[expose] def expVecSchwartz (f : TwoModeOneParticle) : SchwartzFock TwoModeOneParticle :=
  ⟨expVec f, expVec_mem_schwartzFock f⟩

@[simp, grind =] theorem coe_expVecSchwartz (f : TwoModeOneParticle) :
    (expVecSchwartz f : SymFock TwoModeOneParticle) = expVec f := rfl

/-- Mode-$j$ annihilation operator $a_j = a(e_j)$ on `SchwartzFock TwoModeOneParticle`. -/
@[expose] def twoModeAnnihil (j : Fin 2) :
    SchwartzFock TwoModeOneParticle →ₗ[ℂ] SchwartzFock TwoModeOneParticle :=
  annihilSchwartz (twoModeBasisVec j)

/-- Mode-$j$ creation operator $a_j^* = a^*(e_j)$ on `SchwartzFock TwoModeOneParticle`. -/
@[expose] def twoModeCreate (j : Fin 2) :
    SchwartzFock TwoModeOneParticle →ₗ[ℂ] SchwartzFock TwoModeOneParticle :=
  createSchwartz (twoModeBasisVec j)

/-- Mode-$j$ number operator $N_j = a_j^* a_j$ on `SchwartzFock TwoModeOneParticle`. -/
@[expose] def twoModeNumber (j : Fin 2) :
    SchwartzFock TwoModeOneParticle →ₗ[ℂ] SchwartzFock TwoModeOneParticle :=
  twoModeCreate j ∘ₗ twoModeAnnihil j

private theorem twoModeSchwartz_ext_inner {Ψ Φ : SchwartzFock TwoModeOneParticle}
    (h : ∀ n₁ n₂ : ℕ, ⟪twoModeKet n₁ n₂, (Ψ : SymFock TwoModeOneParticle)⟫_ℂ =
      ⟪twoModeKet n₁ n₂, (Φ : SymFock TwoModeOneParticle)⟫_ℂ) : Ψ = Φ := by
  apply Subtype.ext
  refine twoModeHilbertBasis.repr.injective (lp.ext (funext fun p ↦ ?_))
  rw [twoModeHilbertBasis.repr_apply_apply, twoModeHilbertBasis.repr_apply_apply,
    coe_twoModeHilbertBasis]
  exact h p.1 p.2

/-- Formal adjointness between `twoModeAnnihil j` and `twoModeCreate j` on `SchwartzFock`. -/
theorem inner_twoModeAnnihil_eq_inner_twoModeCreate (j : Fin 2)
    (Ψ Φ : SchwartzFock TwoModeOneParticle) :
    ⟪(twoModeAnnihil j Ψ : SymFock TwoModeOneParticle), (Φ : SymFock TwoModeOneParticle)⟫_ℂ =
      ⟪(Ψ : SymFock TwoModeOneParticle), (twoModeCreate j Φ : SymFock TwoModeOneParticle)⟫_ℂ :=
  inner_annihilSchwartz_eq_inner_createSchwartz (twoModeBasisVec j) Ψ Φ

private theorem sqrt_succ_div_prod_factorial (a b : ℕ) :
    Real.sqrt (a + 1 : ℝ) / Real.sqrt (((a + 1).factorial * b.factorial : ℕ) : ℝ) =
      (Real.sqrt ((a.factorial * b.factorial : ℕ) : ℝ))⁻¹ := by
  have h1 : (0 : ℝ) < a + 1 := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Real.sqrt_mul (by positivity), Real.sqrt_mul h1.le, Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg _)]
  field_simp [Real.sqrt_pos.mpr h1]

@[simp] theorem twoModeCreate_zero_ket (n₁ n₂ : ℕ) :
    twoModeCreate 0 (twoModeKetSchwartz n₁ n₂) =
      ((Real.sqrt (n₁ + 1 : ℝ) : ℝ) : ℂ) • twoModeKetSchwartz (n₁ + 1) n₂ := by
  apply Subtype.ext; refine eq_of_forall_inner_expVec_right fun f ↦ ?_
  have hadj := (inner_annihilOp_eq_inner_createOp (twoModeBasisVec 0)
    ⟨expVec f, expVec_mem_numberOpSqrt_domain f⟩
    ⟨twoModeKet n₁ n₂, twoModeKet_mem_numberOpSqrt_domain n₁ n₂⟩).symm
  rw [← inner_conj_symm _ (expVec f)]
  have hL : ⟪expVec f,
      (twoModeCreate 0 (twoModeKetSchwartz n₁ n₂) : SymFock TwoModeOneParticle)⟫_ℂ =
      ⟪annihilOp (twoModeBasisVec 0) ⟨expVec f, expVec_mem_numberOpSqrt_domain f⟩,
        twoModeKet n₁ n₂⟫_ℂ := hadj
  rw [hL, annihilOp_expVec, inner_twoModeBasisVec_left, inner_smul_left,
    ← inner_conj_symm (expVec f), inner_twoModeKet_expVec, Submodule.coe_smul, inner_smul_left,
    coe_twoModeKetSchwartz, inner_twoModeKet_expVec]
  simp only [map_div₀, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_conj, pow_succ]
  have hsc : ((Real.sqrt (n₁ + 1 : ℝ) : ℝ) : ℂ) /
      ((Real.sqrt (((n₁ + 1).factorial * n₂.factorial : ℕ) : ℝ) : ℝ) : ℂ) =
      (((Real.sqrt ((n₁.factorial * n₂.factorial : ℕ) : ℝ) : ℝ) : ℂ))⁻¹ := by
    rw [← Complex.ofReal_div, sqrt_succ_div_prod_factorial, Complex.ofReal_inv]
  calc f.ofLp 0 * (f.ofLp 0 ^ n₁ * f.ofLp 1 ^ n₂ /
        ((Real.sqrt ((n₁.factorial * n₂.factorial : ℕ) : ℝ) : ℝ) : ℂ))
      = (f.ofLp 0 ^ n₁ * f.ofLp 0 * f.ofLp 1 ^ n₂) *
          (((Real.sqrt ((n₁.factorial * n₂.factorial : ℕ) : ℝ) : ℝ) : ℂ))⁻¹ := by ring
    _ = (f.ofLp 0 ^ n₁ * f.ofLp 0 * f.ofLp 1 ^ n₂) *
          (((Real.sqrt (n₁ + 1 : ℝ) : ℝ) : ℂ) /
            ((Real.sqrt (((n₁ + 1).factorial * n₂.factorial : ℕ) : ℝ) : ℝ) : ℂ)) := by rw [hsc]
    _ = ((Real.sqrt (n₁ + 1 : ℝ) : ℝ) : ℂ) *
          (f.ofLp 0 ^ n₁ * f.ofLp 0 * f.ofLp 1 ^ n₂ /
            ((Real.sqrt (((n₁ + 1).factorial * n₂.factorial : ℕ) : ℝ) : ℝ) : ℂ)) := by ring

@[simp] theorem twoModeCreate_one_ket (n₁ n₂ : ℕ) :
    twoModeCreate 1 (twoModeKetSchwartz n₁ n₂) =
      ((Real.sqrt (n₂ + 1 : ℝ) : ℝ) : ℂ) • twoModeKetSchwartz n₁ (n₂ + 1) := by
  apply Subtype.ext; refine eq_of_forall_inner_expVec_right fun f ↦ ?_
  have hadj := (inner_annihilOp_eq_inner_createOp (twoModeBasisVec 1)
    ⟨expVec f, expVec_mem_numberOpSqrt_domain f⟩
    ⟨twoModeKet n₁ n₂, twoModeKet_mem_numberOpSqrt_domain n₁ n₂⟩).symm
  rw [← inner_conj_symm _ (expVec f)]
  have hL : ⟪expVec f,
      (twoModeCreate 1 (twoModeKetSchwartz n₁ n₂) : SymFock TwoModeOneParticle)⟫_ℂ =
      ⟪annihilOp (twoModeBasisVec 1) ⟨expVec f, expVec_mem_numberOpSqrt_domain f⟩,
        twoModeKet n₁ n₂⟫_ℂ := hadj
  rw [hL, annihilOp_expVec, inner_twoModeBasisVec_left, inner_smul_left,
    ← inner_conj_symm (expVec f), inner_twoModeKet_expVec, Submodule.coe_smul, inner_smul_left,
    coe_twoModeKetSchwartz, inner_twoModeKet_expVec]
  simp only [map_div₀, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_conj, pow_succ]
  have hsq : Real.sqrt (n₂ + 1 : ℝ) /
      Real.sqrt ((n₁.factorial * (n₂ + 1).factorial : ℕ) : ℝ) =
      (Real.sqrt ((n₁.factorial * n₂.factorial : ℕ) : ℝ))⁻¹ := by
    rw [mul_comm n₁.factorial (n₂ + 1).factorial, mul_comm n₁.factorial n₂.factorial]
    exact sqrt_succ_div_prod_factorial n₂ n₁
  have hsc : ((Real.sqrt (n₂ + 1 : ℝ) : ℝ) : ℂ) /
      ((Real.sqrt ((n₁.factorial * (n₂ + 1).factorial : ℕ) : ℝ) : ℝ) : ℂ) =
      (((Real.sqrt ((n₁.factorial * n₂.factorial : ℕ) : ℝ) : ℝ) : ℂ))⁻¹ := by
    rw [← Complex.ofReal_div, hsq, Complex.ofReal_inv]
  calc f.ofLp 1 * (f.ofLp 0 ^ n₁ * f.ofLp 1 ^ n₂ /
        ((Real.sqrt ((n₁.factorial * n₂.factorial : ℕ) : ℝ) : ℝ) : ℂ))
      = (f.ofLp 0 ^ n₁ * (f.ofLp 1 ^ n₂ * f.ofLp 1)) *
          (((Real.sqrt ((n₁.factorial * n₂.factorial : ℕ) : ℝ) : ℝ) : ℂ))⁻¹ := by ring
    _ = (f.ofLp 0 ^ n₁ * (f.ofLp 1 ^ n₂ * f.ofLp 1)) *
          (((Real.sqrt (n₂ + 1 : ℝ) : ℝ) : ℂ) /
            ((Real.sqrt ((n₁.factorial * (n₂ + 1).factorial : ℕ) : ℝ) : ℝ) : ℂ)) := by rw [hsc]
    _ = ((Real.sqrt (n₂ + 1 : ℝ) : ℝ) : ℂ) *
          (f.ofLp 0 ^ n₁ * (f.ofLp 1 ^ n₂ * f.ofLp 1) /
            ((Real.sqrt ((n₁.factorial * (n₂ + 1).factorial : ℕ) : ℝ) : ℝ) : ℂ)) := by ring

@[simp] theorem twoModeAnnihil_zero_ket_zero (n₂ : ℕ) :
    twoModeAnnihil 0 (twoModeKetSchwartz 0 n₂) = 0 :=
  twoModeSchwartz_ext_inner fun m₁ m₂ ↦ by
    rw [← coe_twoModeKetSchwartz m₁ m₂,
      ← inner_conj_symm (twoModeKetSchwartz m₁ m₂ : SymFock TwoModeOneParticle),
      inner_twoModeAnnihil_eq_inner_twoModeCreate 0, twoModeCreate_zero_ket]
    simp only [coe_twoModeKetSchwartz, Submodule.coe_smul, inner_smul_right, inner_twoModeKet]
    simp

@[simp] theorem twoModeAnnihil_zero_ket_succ (n₁ n₂ : ℕ) :
    twoModeAnnihil 0 (twoModeKetSchwartz (n₁ + 1) n₂) =
      ((Real.sqrt (n₁ + 1 : ℝ) : ℝ) : ℂ) • twoModeKetSchwartz n₁ n₂ :=
  twoModeSchwartz_ext_inner fun m₁ m₂ ↦ by
    rw [← coe_twoModeKetSchwartz m₁ m₂,
      ← inner_conj_symm (twoModeKetSchwartz m₁ m₂ : SymFock TwoModeOneParticle),
      inner_twoModeAnnihil_eq_inner_twoModeCreate 0, twoModeCreate_zero_ket]
    simp only [coe_twoModeKetSchwartz, Submodule.coe_smul, inner_smul_right]
    rw [inner_twoModeKet, inner_twoModeKet]
    rcases eq_or_ne m₁ n₁ with rfl | h1 <;> rcases eq_or_ne m₂ n₂ with rfl | h2
    · simp
    · simp [h2, h2.symm]
    · simp [Prod.mk.injEq, Nat.add_right_cancel_iff, h1, h1.symm]
    · simp [Prod.mk.injEq, Nat.add_right_cancel_iff, h1, h1.symm]

@[simp] theorem twoModeAnnihil_one_ket_zero (n₁ : ℕ) :
    twoModeAnnihil 1 (twoModeKetSchwartz n₁ 0) = 0 :=
  twoModeSchwartz_ext_inner fun m₁ m₂ ↦ by
    rw [← coe_twoModeKetSchwartz m₁ m₂,
      ← inner_conj_symm (twoModeKetSchwartz m₁ m₂ : SymFock TwoModeOneParticle),
      inner_twoModeAnnihil_eq_inner_twoModeCreate 1, twoModeCreate_one_ket]
    simp only [coe_twoModeKetSchwartz, Submodule.coe_smul, inner_smul_right, inner_twoModeKet]
    simp

@[simp] theorem twoModeAnnihil_one_ket_succ (n₁ n₂ : ℕ) :
    twoModeAnnihil 1 (twoModeKetSchwartz n₁ (n₂ + 1)) =
      ((Real.sqrt (n₂ + 1 : ℝ) : ℝ) : ℂ) • twoModeKetSchwartz n₁ n₂ :=
  twoModeSchwartz_ext_inner fun m₁ m₂ ↦ by
    rw [← coe_twoModeKetSchwartz m₁ m₂,
      ← inner_conj_symm (twoModeKetSchwartz m₁ m₂ : SymFock TwoModeOneParticle),
      inner_twoModeAnnihil_eq_inner_twoModeCreate 1, twoModeCreate_one_ket]
    simp only [coe_twoModeKetSchwartz, Submodule.coe_smul, inner_smul_right]
    rw [inner_twoModeKet, inner_twoModeKet]
    rcases eq_or_ne m₁ n₁ with rfl | h1 <;> rcases eq_or_ne m₂ n₂ with rfl | h2
    · simp
    · simp [h2, h2.symm]
    · simp [Prod.mk.injEq, h1, h1.symm]
    · simp [Prod.mk.injEq, h1, h1.symm]

/-- Same-mode CCR $a_j a_j^* = a_j^* a_j + I$ on `SchwartzFock TwoModeOneParticle`. -/
theorem twoModeAnnihil_comp_twoModeCreate_same (j : Fin 2) :
    twoModeAnnihil j ∘ₗ twoModeCreate j = twoModeCreate j ∘ₗ twoModeAnnihil j + LinearMap.id := by
  simpa [twoModeAnnihil, twoModeCreate] using
    annihilSchwartz_comp_createSchwartz (twoModeBasisVec j) (twoModeBasisVec j)

/-- Distinct-mode CCR $a_i a_j^* = a_j^* a_i$ ($i \ne j$) on `SchwartzFock TwoModeOneParticle`. -/
theorem twoModeAnnihil_comp_twoModeCreate_diff {i j : Fin 2} (hij : i ≠ j) :
    twoModeAnnihil i ∘ₗ twoModeCreate j = twoModeCreate j ∘ₗ twoModeAnnihil i := by
  have h := annihilSchwartz_comp_createSchwartz (twoModeBasisVec i) (twoModeBasisVec j)
  rw [inner_twoModeBasisVec] at h; simp only [hij, ↓reduceIte, zero_smul, add_zero] at h; exact h

/-- Commutativity of two-mode annihilation operators $a_i a_j = a_j a_i$. -/
theorem twoModeAnnihil_comm (i j : Fin 2) :
    twoModeAnnihil i ∘ₗ twoModeAnnihil j = twoModeAnnihil j ∘ₗ twoModeAnnihil i :=
  annihilSchwartz_comm (twoModeBasisVec i) (twoModeBasisVec j)

/-- Commutativity of two-mode creation operators $a_i^* a_j^* = a_j^* a_i^*$. -/
theorem twoModeCreate_comm (i j : Fin 2) :
    twoModeCreate i ∘ₗ twoModeCreate j = twoModeCreate j ∘ₗ twoModeCreate i :=
  createSchwartz_comm (twoModeBasisVec i) (twoModeBasisVec j)

/-- Number-creation pull-through $N_j a_j^* = a_j^* N_j + a_j^*$ on `SchwartzFock`. -/
theorem twoModeNumber_comp_twoModeCreate_same (j : Fin 2) :
    twoModeNumber j ∘ₗ twoModeCreate j =
      twoModeCreate j ∘ₗ twoModeNumber j + twoModeCreate j := by
  dsimp [twoModeNumber]
  rw [LinearMap.comp_assoc, twoModeAnnihil_comp_twoModeCreate_same, LinearMap.comp_add,
    LinearMap.comp_id, ← LinearMap.comp_assoc]

/-- Number-annihilation pull-through $N_j a_j = a_j N_j - a_j$ on `SchwartzFock`. -/
theorem twoModeNumber_comp_twoModeAnnihil_same (j : Fin 2) :
    twoModeNumber j ∘ₗ twoModeAnnihil j =
      twoModeAnnihil j ∘ₗ twoModeNumber j - twoModeAnnihil j := by
  have h : twoModeAnnihil j ∘ₗ twoModeNumber j =
      twoModeNumber j ∘ₗ twoModeAnnihil j + twoModeAnnihil j := by
    dsimp [twoModeNumber]
    rw [← LinearMap.comp_assoc, twoModeAnnihil_comp_twoModeCreate_same, LinearMap.add_comp,
      LinearMap.id_comp]
  rw [h, add_sub_cancel_right]

private theorem twoModeKet_sector_eq_zero_of_ne {n₁ n₂ m : ℕ} (h : n₁ + n₂ ≠ m) :
    twoModeKet n₁ n₂ m = 0 := by
  rw [twoModeKet_def, lp.coeFn_smul, Pi.smul_apply, sectorIncl_apply_of_ne (by omega) _, smul_zero]

private def antiDiagFinset (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p ↦ p.1 + p.2 = n)

private theorem mem_antiDiagFinset {n : ℕ} {p : ℕ × ℕ} :
    p ∈ antiDiagFinset n ↔ p.1 + p.2 = n := by
  simp only [antiDiagFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega

private theorem inner_twoModeKet_sector {n : ℕ} {p q : ℕ × ℕ} (hp : p.1 + p.2 = n) :
    ⟪twoModeKet p.1 p.2 n, twoModeKet q.1 q.2 n⟫_ℂ = if p = q then 1 else 0 := by
  have h1 := inner_twoModeKet p.1 p.2 q.1 q.2
  rw [lp.inner_eq_tsum, tsum_eq_single n fun m hm ↦ by
    rw [twoModeKet_sector_eq_zero_of_ne (by omega), inner_zero_left]] at h1
  simpa using h1

private theorem norm_sq_sector_eq_sum_antiDiag (Ψ : SymFock TwoModeOneParticle) (n : ℕ) :
    ‖Ψ n‖ ^ 2 = ∑ p ∈ antiDiagFinset n, ‖⟪twoModeKet p.1 p.2, Ψ⟫_ℂ‖ ^ 2 := by
  have hhas : HasSum (fun p : ℕ × ℕ ↦ ⟪twoModeKet p.1 p.2, Ψ⟫_ℂ • twoModeKet p.1 p.2) Ψ := by
    simpa [twoModeHilbertBasis.repr_apply_apply] using twoModeHilbertBasis.hasSum_repr Ψ
  have hsec : Ψ n = ∑ p ∈ antiDiagFinset n,
      ⟪twoModeKet p.1 p.2, Ψ⟫_ℂ • twoModeKet p.1 p.2 n := by
    let Δ : SymSector TwoModeOneParticle n :=
      Ψ n - ∑ p ∈ antiDiagFinset n, ⟪twoModeKet p.1 p.2, Ψ⟫_ℂ • twoModeKet p.1 p.2 n
    suffices h0 : ⟪Δ, Δ⟫_ℂ = 0 from sub_eq_zero.mp (inner_self_eq_zero.mp h0)
    have hinner : ∀ φ : SymSector TwoModeOneParticle n, ⟪φ, Ψ n⟫_ℂ =
        ⟪φ, ∑ p ∈ antiDiagFinset n, ⟪twoModeKet p.1 p.2, Ψ⟫_ℂ • twoModeKet p.1 p.2 n⟫_ℂ :=
      fun φ ↦ by
        have hs : HasSum (fun p : ℕ × ℕ ↦
            ⟪sectorIncl n φ, ⟪twoModeKet p.1 p.2, Ψ⟫_ℂ • twoModeKet p.1 p.2⟫_ℂ)
            ⟪sectorIncl n φ, Ψ⟫_ℂ := by
          simpa only [innerSL_apply_apply] using (innerSL ℂ (sectorIncl n φ)).hasSum hhas
        have hfin : HasSum (fun p : ℕ × ℕ ↦
            ⟪sectorIncl n φ, ⟪twoModeKet p.1 p.2, Ψ⟫_ℂ • twoModeKet p.1 p.2⟫_ℂ)
            (∑ p ∈ antiDiagFinset n,
              ⟪sectorIncl n φ, ⟪twoModeKet p.1 p.2, Ψ⟫_ℂ • twoModeKet p.1 p.2⟫_ℂ) :=
          hasSum_sum_of_ne_finset_zero fun p hp ↦ by
            rw [mem_antiDiagFinset] at hp
            rw [inner_smul_right, inner_sectorIncl_left, twoModeKet_sector_eq_zero_of_ne hp,
              inner_zero_right, mul_zero]
        rw [← inner_sectorIncl_left, hs.unique hfin, inner_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [inner_smul_right, inner_smul_right, inner_sectorIncl_left]
    rw [inner_sub_right, hinner Δ, sub_self]
  have hc : ((‖Ψ n‖ ^ 2 : ℝ) : ℂ) =
      ((∑ p ∈ antiDiagFinset n, ‖⟪twoModeKet p.1 p.2, Ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_self_eq_ofReal_norm_sq]; nth_rw 1 [hsec]; nth_rw 1 [hsec]
    rw [sum_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp_rw [inner_sum, inner_smul_left]
    have hq : ∀ q ∈ antiDiagFinset n,
        (starRingEnd ℂ) ⟪twoModeKet p.1 p.2, Ψ⟫_ℂ *
          ⟪twoModeKet p.1 p.2 n, ⟪twoModeKet q.1 q.2, Ψ⟫_ℂ • twoModeKet q.1 q.2 n⟫_ℂ =
          if q = p then (starRingEnd ℂ) ⟪twoModeKet p.1 p.2, Ψ⟫_ℂ *
            ⟪twoModeKet q.1 q.2, Ψ⟫_ℂ else 0 := fun q _ ↦ by
      rw [inner_smul_right, inner_twoModeKet_sector (mem_antiDiagFinset.mp hp)]
      by_cases hqp : q = p
      · subst hqp; simp
      · simp [hqp, Ne.symm hqp]
    rw [Finset.sum_congr rfl hq, Finset.sum_ite_eq']
    split_ifs
    · rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact Complex.ofReal_injective hc

/-- Characterization of `SchwartzFock TwoModeOneParticle` via rapid decay of Fock-number
coordinates `⟪twoModeKet n₁ n₂, Ψ⟫_ℂ`. -/
theorem mem_schwartzFock_twoMode_iff (Ψ : SymFock TwoModeOneParticle) :
    Ψ ∈ SchwartzFock TwoModeOneParticle ↔
      ∀ m : ℕ, Summable fun p : ℕ × ℕ ↦
        ((p.1 + p.2 : ℕ) : ℝ) ^ m * ‖⟪twoModeKet p.1 p.2, Ψ⟫_ℂ‖ ^ 2 := by
  rw [mem_schwartzFock_iff]
  have hdisj : ∀ N : ℕ,
      ((Finset.range N : Finset ℕ) : Set ℕ).PairwiseDisjoint antiDiagFinset := by
    intro _ n₁ _ n₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hne ((mem_antiDiagFinset.mp hp₁).symm.trans (mem_antiDiagFinset.mp hp₂))
  have hblock : ∀ m N : ℕ,
      (∑ p ∈ (Finset.range N).biUnion antiDiagFinset,
        ((p.1 + p.2 : ℕ) : ℝ) ^ m * ‖⟪twoModeKet p.1 p.2, Ψ⟫_ℂ‖ ^ 2) =
      ∑ n ∈ Finset.range N, (n : ℝ) ^ m * ‖Ψ n‖ ^ 2 := fun m N ↦ by
    rw [Finset.sum_biUnion (hdisj N)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [norm_sq_sector_eq_sum_antiDiag, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [mem_antiDiagFinset.mp hp]
  refine forall_congr' fun m ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine summable_of_sum_le (c := ∑' n : ℕ, (n : ℝ) ^ m * ‖Ψ n‖ ^ 2)
      (fun _ ↦ by positivity) fun t ↦ ?_
    let N : ℕ := (t.image (fun p : ℕ × ℕ ↦ p.1 + p.2)).sup id + 1
    have hsub : t ⊆ (Finset.range N).biUnion antiDiagFinset := fun p hp ↦
      Finset.mem_biUnion.mpr ⟨p.1 + p.2, Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hp))), mem_antiDiagFinset.mpr rfl⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)).trans
      ((hblock m N).symm ▸ h.sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity))
  · refine summable_of_sum_le (c := ∑' p : ℕ × ℕ,
        ((p.1 + p.2 : ℕ) : ℝ) ^ m * ‖⟪twoModeKet p.1 p.2, Ψ⟫_ℂ‖ ^ 2)
      (fun _ ↦ by positivity) fun s ↦ ?_
    let N : ℕ := s.sup id + 1
    have hsub : s ⊆ Finset.range N := fun _ hn ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)).trans
      ((hblock m N) ▸ h.sum_le_tsum _ (fun _ _ ↦ by positivity))

private theorem twoModeWeight_summable (w : ℕ → ℕ → ℂ)
    (hw : ∃ C k, ∀ n₁ n₂, ‖w n₁ n₂‖ ≤ C * (n₁ + n₂ + 1 : ℝ) ^ k)
    (Ψ : SchwartzFock TwoModeOneParticle) (m : ℕ) :
    Summable fun p : ℕ × ℕ ↦
      ((p.1 + p.2 : ℕ) : ℝ) ^ m *
        ‖w p.1 p.2 * ⟪twoModeKet p.1 p.2, (Ψ : SymFock TwoModeOneParticle)⟫_ℂ‖ ^ 2 := by
  obtain ⟨C, k, hC⟩ := hw
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_)
    ((((mem_schwartzFock_twoMode_iff Ψ.1).mp Ψ.2 (m + 2 * k)).add
      ((mem_schwartzFock_twoMode_iff Ψ.1).mp Ψ.2 0)).mul_left (C ^ 2 * 2 ^ (m + 2 * k)))
  have hw2 : ‖w p.1 p.2‖ ^ 2 ≤ C ^ 2 * ((p.1 + p.2 : ℕ) + 1 : ℝ) ^ (2 * k) := by
    have h0 : ‖w p.1 p.2‖ ≤ C * ((p.1 + p.2 : ℕ) + 1 : ℝ) ^ k := by
      simpa only [Nat.cast_add, Nat.cast_one] using hC p.1 p.2
    have h1 := pow_le_pow_left₀ (norm_nonneg _) h0 2
    rwa [mul_pow, ← pow_mul, mul_comm k 2] at h1
  have hpow := add_one_pow_le_two_pow ((p.1 + p.2 : ℕ) : ℝ) (Nat.cast_nonneg _) (m + 2 * k)
  have hm : ((p.1 + p.2 : ℕ) : ℝ) ^ m ≤ ((p.1 + p.2 : ℕ) + 1 : ℝ) ^ m :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) m
  rw [norm_mul, mul_pow]
  calc ((p.1 + p.2 : ℕ) : ℝ) ^ m *
        (‖w p.1 p.2‖ ^ 2 * ‖⟪twoModeKet p.1 p.2, (Ψ : SymFock TwoModeOneParticle)⟫_ℂ‖ ^ 2)
      ≤ ((p.1 + p.2 : ℕ) + 1 : ℝ) ^ m *
          (C ^ 2 * ((p.1 + p.2 : ℕ) + 1 : ℝ) ^ (2 * k) *
            ‖⟪twoModeKet p.1 p.2, (Ψ : SymFock TwoModeOneParticle)⟫_ℂ‖ ^ 2) := by gcongr
    _ = C ^ 2 * (((p.1 + p.2 : ℕ) + 1 : ℝ) ^ (m + 2 * k) *
          ‖⟪twoModeKet p.1 p.2, (Ψ : SymFock TwoModeOneParticle)⟫_ℂ‖ ^ 2) := by rw [pow_add]; ring
    _ ≤ C ^ 2 * 2 ^ (m + 2 * k) *
          (((p.1 + p.2 : ℕ) : ℝ) ^ (m + 2 * k) *
            ‖⟪twoModeKet p.1 p.2, (Ψ : SymFock TwoModeOneParticle)⟫_ℂ‖ ^ 2 +
            ((p.1 + p.2 : ℕ) : ℝ) ^ 0 *
            ‖⟪twoModeKet p.1 p.2, (Ψ : SymFock TwoModeOneParticle)⟫_ℂ‖ ^ 2) := by
        rw [pow_zero]
        nlinarith [sq_nonneg (C * ‖⟪twoModeKet p.1 p.2, (Ψ : SymFock TwoModeOneParticle)⟫_ℂ‖)]

private theorem twoModeWeight_memℓp (w : ℕ → ℕ → ℂ)
    (hw : ∃ C k, ∀ n₁ n₂, ‖w n₁ n₂‖ ≤ C * (n₁ + n₂ + 1 : ℝ) ^ k)
    (Ψ : SchwartzFock TwoModeOneParticle) :
    Memℓp (fun p : ℕ × ℕ ↦
      w p.1 p.2 * ⟪twoModeKet p.1 p.2, (Ψ : SymFock TwoModeOneParticle)⟫_ℂ) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, pow_zero, one_mul] using
    twoModeWeight_summable w hw Ψ 0

private theorem twoModeWeight_mem_schwartzFock (w : ℕ → ℕ → ℂ)
    (hw : ∃ C k, ∀ n₁ n₂, ‖w n₁ n₂‖ ≤ C * (n₁ + n₂ + 1 : ℝ) ^ k)
    (Ψ : SchwartzFock TwoModeOneParticle) :
    twoModeHilbertBasis.repr.symm ⟨_, twoModeWeight_memℓp w hw Ψ⟩ ∈
      SchwartzFock TwoModeOneParticle := by
  rw [mem_schwartzFock_twoMode_iff]; intro m
  refine (twoModeWeight_summable w hw Ψ m).congr fun p ↦ ?_
  have h1 := twoModeHilbertBasis.repr_apply_apply
    (twoModeHilbertBasis.repr.symm ⟨_, twoModeWeight_memℓp w hw Ψ⟩) p
  rw [coe_twoModeHilbertBasis] at h1; dsimp at h1; rw [← h1]; simp

/-- Total polynomially bounded two-mode Fock-diagonal operator `twoModeWeight w hw` on
`SchwartzFock TwoModeOneParticle`, multiplying `twoModeKet n₁ n₂` by `w n₁ n₂`. -/
def twoModeWeight (w : ℕ → ℕ → ℂ)
    (hw : ∃ C k, ∀ n₁ n₂, ‖w n₁ n₂‖ ≤ C * (n₁ + n₂ + 1 : ℝ) ^ k) :
    SchwartzFock TwoModeOneParticle →ₗ[ℂ] SchwartzFock TwoModeOneParticle where
  toFun Ψ := ⟨twoModeHilbertBasis.repr.symm ⟨_, twoModeWeight_memℓp w hw Ψ⟩,
    twoModeWeight_mem_schwartzFock w hw Ψ⟩
  map_add' Ψ Φ := by
    apply Subtype.ext
    change (twoModeHilbertBasis.repr.symm ⟨_, twoModeWeight_memℓp w hw (Ψ + Φ)⟩ :
        SymFock TwoModeOneParticle) =
      (twoModeHilbertBasis.repr.symm ⟨_, twoModeWeight_memℓp w hw Ψ⟩ :
        SymFock TwoModeOneParticle) +
      (twoModeHilbertBasis.repr.symm ⟨_, twoModeWeight_memℓp w hw Φ⟩ :
        SymFock TwoModeOneParticle)
    rw [← map_add]; congr 1; apply lp.ext; funext p
    change w p.1 p.2 * ⟪twoModeKet p.1 p.2, ((Ψ + Φ : SchwartzFock TwoModeOneParticle) :
        SymFock TwoModeOneParticle)⟫_ℂ =
      w p.1 p.2 * ⟪twoModeKet p.1 p.2, (Ψ : SymFock TwoModeOneParticle)⟫_ℂ +
      w p.1 p.2 * ⟪twoModeKet p.1 p.2, (Φ : SymFock TwoModeOneParticle)⟫_ℂ
    rw [Submodule.coe_add, inner_add_right, mul_add]
  map_smul' c Ψ := by
    apply Subtype.ext
    change (twoModeHilbertBasis.repr.symm ⟨_, twoModeWeight_memℓp w hw (c • Ψ)⟩ :
        SymFock TwoModeOneParticle) =
      c • (twoModeHilbertBasis.repr.symm ⟨_, twoModeWeight_memℓp w hw Ψ⟩ :
        SymFock TwoModeOneParticle)
    rw [← map_smul]; congr 1; apply lp.ext; funext p
    change w p.1 p.2 * ⟪twoModeKet p.1 p.2, ((c • Ψ : SchwartzFock TwoModeOneParticle) :
        SymFock TwoModeOneParticle)⟫_ℂ =
      c * (w p.1 p.2 * ⟪twoModeKet p.1 p.2, (Ψ : SymFock TwoModeOneParticle)⟫_ℂ)
    rw [Submodule.coe_smul, inner_smul_right]; ring

/-- Coordinate formula for `twoModeWeight w hw` against `twoModeKet n₁ n₂`. -/
@[simp] theorem inner_twoModeKet_twoModeWeight (w : ℕ → ℕ → ℂ)
    (hw : ∃ C k, ∀ n₁ n₂, ‖w n₁ n₂‖ ≤ C * (n₁ + n₂ + 1 : ℝ) ^ k)
    (n₁ n₂ : ℕ) (Ψ : SchwartzFock TwoModeOneParticle) :
    ⟪twoModeKet n₁ n₂, (twoModeWeight w hw Ψ : SymFock TwoModeOneParticle)⟫_ℂ =
      w n₁ n₂ * ⟪twoModeKet n₁ n₂, (Ψ : SymFock TwoModeOneParticle)⟫_ℂ := by
  have h1 := twoModeHilbertBasis.repr_apply_apply
    (twoModeWeight w hw Ψ : SymFock TwoModeOneParticle) (n₁, n₂)
  rw [coe_twoModeHilbertBasis] at h1; dsimp at h1; rw [← h1]; simp [twoModeWeight]

/-- Explicit action of `twoModeWeight w hw` on `twoModeKetSchwartz n₁ n₂`. -/
@[simp] theorem twoModeWeight_twoModeKetSchwartz (w : ℕ → ℕ → ℂ)
    (hw : ∃ C k, ∀ n₁ n₂, ‖w n₁ n₂‖ ≤ C * (n₁ + n₂ + 1 : ℝ) ^ k)
    (n₁ n₂ : ℕ) :
    twoModeWeight w hw (twoModeKetSchwartz n₁ n₂) = w n₁ n₂ • twoModeKetSchwartz n₁ n₂ :=
  twoModeSchwartz_ext_inner fun m₁ m₂ ↦ by
    rw [inner_twoModeKet_twoModeWeight, Submodule.coe_smul, inner_smul_right,
      coe_twoModeKetSchwartz, inner_twoModeKet]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; ring
    · simp

/-- Explicit action of `twoModeWeight w hw` on `twoModeKet n₁ n₂` in `SymFock TwoModeOneParticle`.
-/
theorem twoModeWeight_apply_twoModeKet (w : ℕ → ℕ → ℂ)
    (hw : ∃ C k, ∀ n₁ n₂, ‖w n₁ n₂‖ ≤ C * (n₁ + n₂ + 1 : ℝ) ^ k)
    (n₁ n₂ : ℕ) :
    (twoModeWeight w hw (twoModeKetSchwartz n₁ n₂) : SymFock TwoModeOneParticle) =
      w n₁ n₂ • twoModeKet n₁ n₂ := by
  rw [twoModeWeight_twoModeKetSchwartz, Submodule.coe_smul, coe_twoModeKetSchwartz]

/-- Matrix element of `twoModeCreate 0` against `twoModeKet n₁ n₂`. -/
theorem inner_twoModeKet_twoModeCreate_zero (n₁ n₂ : ℕ)
    (Φ : SchwartzFock TwoModeOneParticle) :
    ⟪twoModeKet n₁ n₂, (twoModeCreate 0 Φ : SymFock TwoModeOneParticle)⟫_ℂ =
      ((Real.sqrt (n₁ : ℝ) : ℝ) : ℂ) *
        ⟪twoModeKet (n₁ - 1) n₂, (Φ : SymFock TwoModeOneParticle)⟫_ℂ := by
  rw [← coe_twoModeKetSchwartz n₁ n₂, ← inner_twoModeAnnihil_eq_inner_twoModeCreate 0]
  cases n₁ with
  | zero => simp
  | succ m₁ =>
    rw [twoModeAnnihil_zero_ket_succ, Submodule.coe_smul, inner_smul_left, Complex.conj_ofReal,
      coe_twoModeKetSchwartz, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]

/-- Matrix element of `twoModeCreate 1` against `twoModeKet n₁ n₂`. -/
theorem inner_twoModeKet_twoModeCreate_one (n₁ n₂ : ℕ)
    (Φ : SchwartzFock TwoModeOneParticle) :
    ⟪twoModeKet n₁ n₂, (twoModeCreate 1 Φ : SymFock TwoModeOneParticle)⟫_ℂ =
      ((Real.sqrt (n₂ : ℝ) : ℝ) : ℂ) *
        ⟪twoModeKet n₁ (n₂ - 1), (Φ : SymFock TwoModeOneParticle)⟫_ℂ := by
  rw [← coe_twoModeKetSchwartz n₁ n₂, ← inner_twoModeAnnihil_eq_inner_twoModeCreate 1]
  cases n₂ with
  | zero => simp
  | succ m₂ =>
    rw [twoModeAnnihil_one_ket_succ, Submodule.coe_smul, inner_smul_left, Complex.conj_ofReal,
      coe_twoModeKetSchwartz, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]

/-- Matrix element of `twoModeAnnihil 0` against `twoModeKet n₁ n₂`. -/
theorem inner_twoModeKet_twoModeAnnihil_zero (n₁ n₂ : ℕ)
    (Φ : SchwartzFock TwoModeOneParticle) :
    ⟪twoModeKet n₁ n₂, (twoModeAnnihil 0 Φ : SymFock TwoModeOneParticle)⟫_ℂ =
      ((Real.sqrt (n₁ + 1 : ℝ) : ℝ) : ℂ) *
        ⟪twoModeKet (n₁ + 1) n₂, (Φ : SymFock TwoModeOneParticle)⟫_ℂ := by
  rw [← coe_twoModeKetSchwartz n₁ n₂,
    ← inner_conj_symm (twoModeKetSchwartz n₁ n₂ : SymFock TwoModeOneParticle),
    inner_twoModeAnnihil_eq_inner_twoModeCreate 0, twoModeCreate_zero_ket, Submodule.coe_smul,
    inner_smul_right, coe_twoModeKetSchwartz, map_mul, Complex.conj_ofReal, inner_conj_symm]

/-- Matrix element of `twoModeAnnihil 1` against `twoModeKet n₁ n₂`. -/
theorem inner_twoModeKet_twoModeAnnihil_one (n₁ n₂ : ℕ)
    (Φ : SchwartzFock TwoModeOneParticle) :
    ⟪twoModeKet n₁ n₂, (twoModeAnnihil 1 Φ : SymFock TwoModeOneParticle)⟫_ℂ =
      ((Real.sqrt (n₂ + 1 : ℝ) : ℝ) : ℂ) *
        ⟪twoModeKet n₁ (n₂ + 1), (Φ : SymFock TwoModeOneParticle)⟫_ℂ := by
  rw [← coe_twoModeKetSchwartz n₁ n₂,
    ← inner_conj_symm (twoModeKetSchwartz n₁ n₂ : SymFock TwoModeOneParticle),
    inner_twoModeAnnihil_eq_inner_twoModeCreate 1, twoModeCreate_one_ket, Submodule.coe_smul,
    inner_smul_right, coe_twoModeKetSchwartz, map_mul, Complex.conj_ofReal, inner_conj_symm]

private theorem twoModeNumber_zero_eq_twoModeWeight :
    twoModeNumber 0 = twoModeWeight (fun n₁ _ ↦ (n₁ : ℂ))
      ⟨1, 1, fun n₁ n₂ ↦ by simp; linarith⟩ := by
  ext Ψ : 1; refine twoModeSchwartz_ext_inner fun n₁ n₂ ↦ ?_
  rw [inner_twoModeKet_twoModeWeight]
  change ⟪twoModeKet n₁ n₂, (twoModeCreate 0 (twoModeAnnihil 0 Ψ) : SymFock _)⟫_ℂ = _
  rw [inner_twoModeKet_twoModeCreate_zero]
  cases n₁ with
  | zero => simp
  | succ m₁ =>
    rw [Nat.add_sub_cancel, inner_twoModeKet_twoModeAnnihil_zero, ← mul_assoc,
      ← Complex.ofReal_mul, Nat.cast_add, Nat.cast_one, Real.mul_self_sqrt (by positivity)]
    push_cast; rfl

private theorem twoModeNumber_one_eq_twoModeWeight :
    twoModeNumber 1 = twoModeWeight (fun _ n₂ ↦ (n₂ : ℂ))
      ⟨1, 1, fun n₁ n₂ ↦ by simp; linarith⟩ := by
  ext Ψ : 1; refine twoModeSchwartz_ext_inner fun n₁ n₂ ↦ ?_
  rw [inner_twoModeKet_twoModeWeight]
  change ⟪twoModeKet n₁ n₂, (twoModeCreate 1 (twoModeAnnihil 1 Ψ) : SymFock _)⟫_ℂ = _
  rw [inner_twoModeKet_twoModeCreate_one]
  cases n₂ with
  | zero => simp
  | succ m₂ =>
    rw [Nat.add_sub_cancel, inner_twoModeKet_twoModeAnnihil_one, ← mul_assoc,
      ← Complex.ofReal_mul, Nat.cast_add, Nat.cast_one, Real.mul_self_sqrt (by positivity)]
    push_cast; rfl

@[simp] theorem twoModeNumber_zero_ket (n₁ n₂ : ℕ) :
    twoModeNumber 0 (twoModeKetSchwartz n₁ n₂) = (n₁ : ℂ) • twoModeKetSchwartz n₁ n₂ := by
  rw [twoModeNumber_zero_eq_twoModeWeight, twoModeWeight_twoModeKetSchwartz]

@[simp] theorem twoModeNumber_one_ket (n₁ n₂ : ℕ) :
    twoModeNumber 1 (twoModeKetSchwartz n₁ n₂) = (n₂ : ℂ) • twoModeKetSchwartz n₁ n₂ := by
  rw [twoModeNumber_one_eq_twoModeWeight, twoModeWeight_twoModeKetSchwartz]

/-- Matrix element of `twoModeNumber 0` against `twoModeKet n₁ n₂`. -/
@[simp] theorem inner_twoModeKet_twoModeNumber_zero (n₁ n₂ : ℕ)
    (Ψ : SchwartzFock TwoModeOneParticle) :
    ⟪twoModeKet n₁ n₂, (twoModeNumber 0 Ψ : SymFock TwoModeOneParticle)⟫_ℂ =
      (n₁ : ℂ) * ⟪twoModeKet n₁ n₂, (Ψ : SymFock TwoModeOneParticle)⟫_ℂ := by
  rw [twoModeNumber_zero_eq_twoModeWeight, inner_twoModeKet_twoModeWeight]

/-- Matrix element of `twoModeNumber 1` against `twoModeKet n₁ n₂`. -/
@[simp] theorem inner_twoModeKet_twoModeNumber_one (n₁ n₂ : ℕ)
    (Ψ : SchwartzFock TwoModeOneParticle) :
    ⟪twoModeKet n₁ n₂, (twoModeNumber 1 Ψ : SymFock TwoModeOneParticle)⟫_ℂ =
      (n₂ : ℂ) * ⟪twoModeKet n₁ n₂, (Ψ : SymFock TwoModeOneParticle)⟫_ℂ := by
  rw [twoModeNumber_one_eq_twoModeWeight, inner_twoModeKet_twoModeWeight]

private theorem twoModeNumber_zero_comm_one :
    twoModeNumber 0 ∘ₗ twoModeNumber 1 = twoModeNumber 1 ∘ₗ twoModeNumber 0 := by
  ext Ψ : 1; refine twoModeSchwartz_ext_inner fun n₁ n₂ ↦ ?_
  simp only [LinearMap.comp_apply, twoModeNumber_zero_eq_twoModeWeight,
    twoModeNumber_one_eq_twoModeWeight, inner_twoModeKet_twoModeWeight]; ring

/-- Commutativity of two-mode number operators $N_i N_j = N_j N_i$ on `SchwartzFock`. -/
theorem twoModeNumber_comm (i j : Fin 2) :
    twoModeNumber i ∘ₗ twoModeNumber j = twoModeNumber j ∘ₗ twoModeNumber i := by
  fin_cases i <;> fin_cases j
  · rfl
  · exact twoModeNumber_zero_comm_one
  · exact twoModeNumber_zero_comm_one.symm
  · rfl

/-- Total number operator equals the sum of mode number operators $N = N_0 + N_1$ on `SchwartzFock`.
-/
theorem twoModeNumber_zero_add_one :
    twoModeNumber 0 + twoModeNumber 1 =
      (numberSchwartz : SchwartzFock TwoModeOneParticle →ₗ[ℂ] SchwartzFock TwoModeOneParticle) := by
  ext Ψ : 1; refine twoModeSchwartz_ext_inner fun n₁ n₂ ↦ ?_
  rw [LinearMap.add_apply, Submodule.coe_add, inner_add_right,
    twoModeNumber_zero_eq_twoModeWeight, twoModeNumber_one_eq_twoModeWeight,
    inner_twoModeKet_twoModeWeight, inner_twoModeKet_twoModeWeight]
  have hN : ⟪twoModeKet n₁ n₂, (numberSchwartz Ψ : SymFock TwoModeOneParticle)⟫_ℂ =
      ((n₁ + n₂ : ℕ) : ℂ) * ⟪twoModeKet n₁ n₂, (Ψ : SymFock TwoModeOneParticle)⟫_ℂ := by
    rw [coe_numberSchwartz, lp.inner_eq_tsum]
    have hterm : ∀ m : ℕ,
        ⟪twoModeKet n₁ n₂ m, numberOp ⟨Ψ.1, schwartzFock_le_numberOp_domain Ψ.2⟩ m⟫_ℂ =
          ((n₁ + n₂ : ℕ) : ℂ) * ⟪twoModeKet n₁ n₂ m, Ψ.1 m⟫_ℂ := fun m ↦ by
      rw [numberOp_apply, inner_smul_right]
      rcases eq_or_ne (n₁ + n₂) m with rfl | hne
      · rfl
      · rw [twoModeKet_sector_eq_zero_of_ne hne, inner_zero_left, mul_zero, mul_zero]
    simp_rw [hterm, tsum_mul_left, ← lp.inner_eq_tsum]
  rw [hN]; push_cast; ring

end TwoModeSchwartz

end SymmetricFock

end
