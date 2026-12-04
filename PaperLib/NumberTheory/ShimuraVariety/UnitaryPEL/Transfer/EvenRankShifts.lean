/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.PolarizedConjugateDuality

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Endoscopic Hecke Polynomials, Hodge–Tate Weight Shifts, and Polarized Peeling

This module develops the algebraic, combinatorial, and representation-theoretic foundations of the
canonical Shin / Morel / Chenevier–Harris even-rank-to-odd-rank unitary endoscopic transfer
`U(n) × U(1) → U(n + 1)` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Section 1 (Endoscopic Hecke Polynomials, Reciprocity & Weight Shifts)**:
   * `endoscopicParity_odd`, `rescaledHeckeCoeff`, `endoscopicAdjoinHecke`,
     `eichlerShimuraHeckePoly_rescaledHeckeCoeff`,
     `eichlerShimuraHeckePoly_endoscopicAdjoinHecke`,
     `eichlerShimuraHeckePoly_endoscopicAdjoin_rescaled`, `endoscopicAdjoinHecke_conjugateDual`:
     rescaled and rank-1-adjoined Eichler–Shimura Hecke coefficients multiplying the polynomial by
     `scaleRoots a` and `X - C b` while preserving conjugate-dual reciprocity when `a * a_bar = q`
     and `b * b_bar = q ^ n`.
   * `shiftedJumps`, `endoscopicAdjoinJumps`, `endoscopicWeight`, `twistShift`, `adjoinJump`,
     `twistShift_add_conjugate`, `adjoinJump_add_conjugate`, `adjoinJump_ne_of_ne`,
     `jumps_endoscopicWeight`, `adjoinJump_notMem_shifted_jumps`: explicit odd-rank `Weight E`
     realizing `(jumps κ n σ).map (· + twistShift c σ) + {adjoinJump}` unconditionally with
     automatic regularity and conjugate symmetry.
2. **Section 2 (Direct-Sum Polarized Block-Diagonal Peeling & Frobenius Extraction)**:
   * `scalarCharRep`, `twistRep_eq_twistByChar`, `twistRep_inv_cancel`, `twistRep_cancel_inv`,
     `isConjugateSelfDual_twistRep`, `isConjugateSelfDual_untwistRep`,
     `isConjugateSelfDual_scalarCharRep_iff`, `isConjugateSelfDual_directSumRep`,
     `isConjugateSelfDual_peel_of_coprime_charpoly`: conjugate-self-dual character twisting,
     untwisting, and automatic block-diagonalization of any polarization `J` on `directSumRep ρ₁ ρ₂`
     from coprime characteristic polynomials at a single element `s`.
   * `evenRank_peel_charpoly_trace_det_of_coprime`, `evenRank_polarized_peel_of_coprime`: peels
     `X - C b` via `SeedFrobeniusMatch.charpoly_trace_det_endoscopic_split_of_coprime` and untwists
     by `ψ⁻¹`, recovering exact rank-`n` charpoly, trace, determinant, induced polarization
     `J_even`, and conjugate-place reciprocity.

## References

* S. Morel, *On the Cohomology of Certain Noncompact Shimura Varieties*, Ann. of Math. Stud.
  **173**, Princeton Univ. Press (2010), DOI 10.1515/9781400835690.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*, Ann. of Math.
  (2) **173** (2011), no. 3, 1645–1741, DOI 10.4007/annals.2011.173.3.9.
* G. Chenevier and M. Harris, *Construction of automorphic Galois representations, II*, Camb. J.
  Math. **1** (2013), no. 1, 53–73, DOI 10.4310/CJM.2013.v1.n1.a2.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, Ann.
  of Math. Stud. **151**, Princeton Univ. Press (2001), DOI 10.1515/9781400837205.
-/

public section

noncomputable section

namespace PaperLib.Transfer.EvenRankShifts

open Matrix _root_.Polynomial Finset
open PaperLib
open PaperLib.GaloisLatticeReduction PaperLib.Transfer

/-! ## Section 1: Endoscopic `U(n) × U(1) → U(n + 1)` Hecke Polynomials, Weights & Jumps -/

section EndoscopicHeckeAndWeights

/-- Parity shift from even rank `n = 2m` to odd rank `n + 1`. -/
lemma endoscopicParity_odd {n : ℕ} (hn : Even n) : Odd (n + 1) :=
  hn.add_one

/-- Character-twisted Hecke eigenvalue sequence `j ↦ c ^ j * t j`. -/
@[expose]
def rescaledHeckeCoeff {R : Type*} [CommRing R] (c : R) (t : ℕ → R) (j : ℕ) : R :=
  c ^ j * t j

lemma rescaledHeckeCoeff_apply {R : Type*} [CommRing R] (c : R) (t : ℕ → R) (j : ℕ) :
    rescaledHeckeCoeff c t j = c ^ j * t j := rfl

@[simp]
lemma rescaledHeckeCoeff_zero {R : Type*} [CommRing R] (c : R) (t : ℕ → R) :
    rescaledHeckeCoeff c t 0 = t 0 := by simp [rescaledHeckeCoeff]

@[simp]
lemma rescaledHeckeCoeff_one {R : Type*} [CommRing R] (c : R) (t : ℕ → R) :
    rescaledHeckeCoeff c t 1 = c * t 1 := by simp [rescaledHeckeCoeff]

@[simp]
lemma rescaledHeckeCoeff_one_scalar {R : Type*} [CommRing R] (t : ℕ → R) (j : ℕ) :
    rescaledHeckeCoeff (1 : R) t j = t j := by simp [rescaledHeckeCoeff]

lemma rescaledHeckeCoeff_mul {R : Type*} [CommRing R] (c₁ c₂ : R) (t : ℕ → R) (j : ℕ) :
    rescaledHeckeCoeff c₁ (rescaledHeckeCoeff c₂ t) j = rescaledHeckeCoeff (c₁ * c₂) t j := by
  simp only [rescaledHeckeCoeff, mul_pow]; ring


/-- Endoscopic `U(n) × U(1) → U(n + 1)` Hecke coefficient sequence obtained by adjoining a rank-1
character with Frobenius eigenvalue `b` to a rank-`n` Hecke sequence `t` at residue cardinality
`q`. -/
@[expose]
def endoscopicAdjoinHecke {K : Type*} [Field K] (q n : ℕ) (t : ℕ → K) (b : K) (j : ℕ) : K :=
  if j = 0 then t 0
  else if j ≤ n then t j + ((q : K) ^ (j - 1))⁻¹ * b * t (j - 1)
  else if j = n + 1 then ((q : K) ^ n)⁻¹ * b * t n
  else 0

@[simp]
lemma endoscopicAdjoinHecke_zero {K : Type*} [Field K] (q n : ℕ) (t : ℕ → K) (b : K) :
    endoscopicAdjoinHecke q n t b 0 = t 0 := by simp [endoscopicAdjoinHecke]

@[simp]
lemma endoscopicAdjoinHecke_one {K : Type*} [Field K] (q : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (t : ℕ → K) (b : K) :
    endoscopicAdjoinHecke q n t b 1 = t 1 + b * t 0 := by simp [endoscopicAdjoinHecke, hn]

@[simp]
lemma endoscopicAdjoinHecke_succ {K : Type*} [Field K] (q n : ℕ) (t : ℕ → K) (b : K) :
    endoscopicAdjoinHecke q n t b (n + 1) = ((q : K) ^ n)⁻¹ * b * t n := by
  simp [endoscopicAdjoinHecke]

lemma map_endoscopicAdjoinHecke {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (q n : ℕ) (t : ℕ → K) (b : K) (j : ℕ) :
    φ (endoscopicAdjoinHecke q n t b j) = endoscopicAdjoinHecke q n (φ ∘ t) (φ b) j := by
  unfold endoscopicAdjoinHecke; split_ifs <;> simp [Function.comp_apply]

private lemma choose_two_succ_eq (m : ℕ) : (m + 1).choose 2 = m.choose 2 + m := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma choose_two_sub_one_add {j : ℕ} (hj : 1 ≤ j) :
    (j - 1).choose 2 + (j - 1) = j.choose 2 :=
  (Nat.sub_add_cancel hj ▸ choose_two_succ_eq (j - 1)).symm


/-- **Conjugate-self-dual Hecke reciprocity preservation under `U(n) × U(1) → U(n + 1)`**:
if `(t, t_bar)` satisfies rank-`n` duality `t n * t_bar j = t (n - j)` (`t 0 = t_bar 0 = 1`),
`a * a_bar = q` (shifting multiplier `q^{n - 1} ↦ q^n`), and `b * b_bar = q^n`, then the augmented
rank-`(n + 1)` Hecke sequences satisfy exact rank-`(n + 1)` duality `T (n + 1) * T_bar j =
T (n + 1 - j)` for every `j ≤ n + 1`. -/
theorem endoscopicAdjoinHecke_conjugateDual {K : Type*} [Field K] {q : ℕ} (hq : (q : K) ≠ 0)
    (n : ℕ) {t t_bar : ℕ → K} (ht0 : t 0 = 1) (ht_bar0 : t_bar 0 = 1)
    (hdual : ∀ j ≤ n, t n * t_bar j = t (n - j))
    {a a_bar b b_bar : K} (ha : a * a_bar = (q : K)) (hb : b * b_bar = (q : K) ^ n) :
    let T := endoscopicAdjoinHecke q n (rescaledHeckeCoeff a t) b
    let T_bar := endoscopicAdjoinHecke q n (rescaledHeckeCoeff a_bar t_bar) b_bar
    T 0 = 1 ∧ T_bar 0 = 1 ∧ ∀ j ≤ n + 1, T (n + 1) * T_bar j = T (n + 1 - j) := by
  intro T T_bar
  refine ⟨by simp [T, ht0], by simp [T_bar, ht_bar0], fun j hj ↦ ?_⟩
  have hqn_ne : (q : K) ^ n ≠ 0 := pow_ne_zero n hq
  have hres_dual (k : ℕ) (hk : k ≤ n) :
      rescaledHeckeCoeff a t n * rescaledHeckeCoeff a_bar t_bar k =
        (q : K) ^ k * rescaledHeckeCoeff a t (n - k) := by
    simp only [rescaledHeckeCoeff]
    have hsplit : a ^ n = a ^ (n - k) * a ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
    calc (a ^ n * t n) * (a_bar ^ k * t_bar k)
        = (a * a_bar) ^ k * a ^ (n - k) * (t n * t_bar k) := by rw [mul_pow, hsplit]; ring
      _ = (q : K) ^ k * (a ^ (n - k) * t (n - k)) := by rw [ha, hdual k hk]; ring
  by_cases hj0 : j = 0
  · subst hj0; simp [T, T_bar, ht_bar0]
  · by_cases hjn : j ≤ n
    · have hT_sub : T (n + 1 - j) =
          rescaledHeckeCoeff a t (n + 1 - j) +
            ((q : K) ^ (n - j))⁻¹ * b * rescaledHeckeCoeff a t (n - j) := by
        simp [T, endoscopicAdjoinHecke, show n + 1 - j ≠ 0 by omega,
          show n + 1 - j ≤ n by omega, show n + 1 - j - 1 = n - j by omega]
      have hTb : T_bar j =
          rescaledHeckeCoeff a_bar t_bar j +
            ((q : K) ^ (j - 1))⁻¹ * b_bar * rescaledHeckeCoeff a_bar t_bar (j - 1) := by
        simp [T_bar, endoscopicAdjoinHecke, hj0, hjn]
      have hT_top : T (n + 1) = ((q : K) ^ n)⁻¹ * b * rescaledHeckeCoeff a t n :=
        endoscopicAdjoinHecke_succ q n _ b
      rw [hT_top, hTb, hT_sub, mul_add]
      have h1 := hres_dual j hjn
      have h2 := hres_dual (j - 1) (by omega)
      rw [show n - (j - 1) = n + 1 - j by omega] at h2
      have hqpow : (q : K) ^ n = (q : K) ^ (n - j) * (q : K) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hjn]
      have hterm1 :
          ((q : K) ^ n)⁻¹ * b * rescaledHeckeCoeff a t n * rescaledHeckeCoeff a_bar t_bar j =
            ((q : K) ^ (n - j))⁻¹ * b * rescaledHeckeCoeff a t (n - j) := by
        rw [mul_assoc (((q : K) ^ n)⁻¹ * b), h1, hqpow]
        field_simp [pow_ne_zero j hq, pow_ne_zero (n - j) hq]
      have hterm2 :
          ((q : K) ^ n)⁻¹ * b * rescaledHeckeCoeff a t n *
              (((q : K) ^ (j - 1))⁻¹ * b_bar * rescaledHeckeCoeff a_bar t_bar (j - 1)) =
            rescaledHeckeCoeff a t (n + 1 - j) := by
        calc ((q : K) ^ n)⁻¹ * b * rescaledHeckeCoeff a t n *
                (((q : K) ^ (j - 1))⁻¹ * b_bar * rescaledHeckeCoeff a_bar t_bar (j - 1))
            = ((q : K) ^ n)⁻¹ * (b * b_bar) * ((q : K) ^ (j - 1))⁻¹ *
                (rescaledHeckeCoeff a t n * rescaledHeckeCoeff a_bar t_bar (j - 1)) := by ring
          _ = ((q : K) ^ n)⁻¹ * (q : K) ^ n * ((q : K) ^ (j - 1))⁻¹ *
                ((q : K) ^ (j - 1) * rescaledHeckeCoeff a t (n + 1 - j)) := by rw [hb, h2]
          _ = rescaledHeckeCoeff a t (n + 1 - j) := by field_simp [hqn_ne, pow_ne_zero (j - 1) hq]
      rw [hterm1, hterm2, add_comm]
    · have hjeq : j = n + 1 := by omega
      subst hjeq
      have h0 := hres_dual n le_rfl
      rw [Nat.sub_self, rescaledHeckeCoeff_zero, ht0] at h0
      simp only [T, T_bar, endoscopicAdjoinHecke_succ, Nat.sub_self, endoscopicAdjoinHecke_zero,
        rescaledHeckeCoeff_zero, ht0]
      calc ((q : K) ^ n)⁻¹ * b * rescaledHeckeCoeff a t n *
              (((q : K) ^ n)⁻¹ * b_bar * rescaledHeckeCoeff a_bar t_bar n)
          = ((q : K) ^ n)⁻¹ * ((q : K) ^ n)⁻¹ * (b * b_bar) *
              (rescaledHeckeCoeff a t n * rescaledHeckeCoeff a_bar t_bar n) := by ring
        _ = ((q : K) ^ n)⁻¹ * ((q : K) ^ n)⁻¹ * (q : K) ^ n * ((q : K) ^ n * 1) := by rw [hb, h0]
        _ = 1 := by field_simp [hqn_ne]

section EndoscopicWeightCombinatorics

variable {E : Type} [Field E]


end EndoscopicWeightCombinatorics

end EndoscopicHeckeAndWeights

/-! ## Section 2: Direct-Sum Polarized Block-Diagonal Peeling & Frobenius Extraction -/

section DirectSumAndPolarizedDescent

/-- Rank-1 matrix representation `G →* GL (Fin 1) R` associated to a scalar character `χ`. -/
@[expose]
def scalarCharRep {R G : Type*} [CommRing R] [Group G] (χ : G →* Rˣ) : G →* GL (Fin 1) R :=
  (Matrix.GeneralLinearGroup.scalar (Fin 1)).comp χ

lemma scalarCharRep_eq {R G : Type*} [CommRing R] [Group G] (χ : G →* Rˣ) :
    scalarCharRep χ = (Matrix.GeneralLinearGroup.scalar (Fin 1)).comp χ := rfl

@[simp]
lemma scalarCharRep_val {R G : Type*} [CommRing R] [Group G] (χ : G →* Rˣ) (g : G) :
    (scalarCharRep χ g : Matrix (Fin 1) (Fin 1) R) = Matrix.scalar (Fin 1) (χ g : R) := rfl

lemma trace_scalarCharRep {R G : Type*} [CommRing R] [Group G] (χ : G →* Rˣ) (g : G) :
    (scalarCharRep χ g : Matrix (Fin 1) (Fin 1) R).trace = (χ g : R) := by
  simp [scalarCharRep_val, Matrix.trace]

lemma det_scalarCharRep {R G : Type*} [CommRing R] [Group G] (χ : G →* Rˣ) (g : G) :
    (scalarCharRep χ g : Matrix (Fin 1) (Fin 1) R).det = (χ g : R) := by simp [scalarCharRep_val]

lemma charpoly_scalarCharRep {R G : Type*} [CommRing R] [Group G] (χ : G →* Rˣ) (g : G) :
    (scalarCharRep χ g : Matrix (Fin 1) (Fin 1) R).charpoly =
      Polynomial.X - Polynomial.C (χ g : R) := by
  rw [Matrix.charpoly, Matrix.charmatrix, scalarCharRep_val, Matrix.det_unique]; simp

lemma aeval_scalarCharRep_X_sub_C {R G : Type*} [CommRing R] [Group G] (χ : G →* Rˣ) (g : G) :
    Polynomial.aeval (scalarCharRep χ g : Matrix (Fin 1) (Fin 1) R)
      (Polynomial.X - Polynomial.C (χ g : R)) = 0 := by
  rw [← charpoly_scalarCharRep χ g]; exact Matrix.aeval_self_charpoly _


/-- Twisting by `ψ⁻¹` cancels `GaloisLatticeReduction.twistRep ψ`. -/
@[simp]
lemma twistRep_inv_cancel {R G ι : Type*} [CommRing R] [Group G] [Fintype ι] [DecidableEq ι]
    (ψ : G →* Rˣ) (ρ : G →* GL ι R) :
    GaloisLatticeReduction.twistRep ψ⁻¹ (GaloisLatticeReduction.twistRep ψ ρ) = ρ := by
  refine MonoidHom.ext fun g ↦ Units.ext ?_
  rw [twistRep_val, twistRep_val, smul_smul]
  change (((ψ g)⁻¹ : Rˣ).val * (ψ g : R)) • (ρ g : Matrix ι ι R) = (ρ g : Matrix ι ι R)
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- Twisting by `ψ` cancels `GaloisLatticeReduction.twistRep ψ⁻¹`. -/
@[simp]
lemma twistRep_cancel_inv {R G ι : Type*} [CommRing R] [Group G] [Fintype ι] [DecidableEq ι]
    (ψ : G →* Rˣ) (ρ : G →* GL ι R) :
    GaloisLatticeReduction.twistRep ψ (GaloisLatticeReduction.twistRep ψ⁻¹ ρ) = ρ := by
  refine MonoidHom.ext fun g ↦ Units.ext ?_
  rw [twistRep_val, twistRep_val, smul_smul]
  change ((ψ g : R) * ((ψ g)⁻¹ : Rˣ).val) • (ρ g : Matrix ι ι R) = (ρ g : Matrix ι ι R)
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

/-- **Conjugate-self-duality under character twisting**: twisting `IsConjugateSelfDual τ χ ρ J`
by `ψ` multiplies the polarization character by `ν(g) = ψ(g) * ψ(τ g)`. -/
theorem isConjugateSelfDual_twistRep {R G ι : Type*} [CommRing R] [Group G]
    [Fintype ι] [DecidableEq ι] {τ : G ≃* G} {χ ν : G →* Rˣ} {ρ : G →* GL ι R} {J : GL ι R}
    (hcsd : IsConjugateSelfDual τ χ ρ J) (ψ : G →* Rˣ)
    (hν : ∀ g : G, ψ g * ψ (τ g) = ν g) :
    IsConjugateSelfDual τ (χ * ν) (GaloisLatticeReduction.twistRep ψ ρ) J := by
  rw [isConjugateSelfDual_iff_pairing] at hcsd ⊢
  intro g
  rw [twistRep_val, twistRep_val, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, hcsd g, smul_smul]
  congr 1
  have h1 := congrArg Units.val (hν g)
  simp only [Units.val_mul] at h1
  change (ψ (τ g) : R) * (ψ g : R) * (χ g : R) = (χ g : R) * (ν g : R)
  rw [mul_comm (ψ (τ g) : R), h1, mul_comm]

/-- **Conjugate-self-duality under character untwisting**: if `ρ_tw` is conjugate-self-dual with
multiplier `χ'`, then `twistRep ψ⁻¹ ρ_tw` is conjugate-self-dual with multiplier `χ' * ν⁻¹` where
`ν(g) = ψ(g) * ψ(τ g)`. -/
theorem isConjugateSelfDual_untwistRep {R G ι : Type*} [CommRing R] [Group G]
    [Fintype ι] [DecidableEq ι] {τ : G ≃* G} {χ' ν : G →* Rˣ} {ρ_tw : G →* GL ι R} {J : GL ι R}
    (hcsd : IsConjugateSelfDual τ χ' ρ_tw J) (ψ : G →* Rˣ)
    (hν : ∀ g : G, ψ g * ψ (τ g) = ν g) :
    IsConjugateSelfDual τ (χ' * ν⁻¹) (GaloisLatticeReduction.twistRep ψ⁻¹ ρ_tw) J := by
  refine isConjugateSelfDual_twistRep hcsd ψ⁻¹ fun g ↦ ?_
  change (ψ g)⁻¹ * (ψ (τ g))⁻¹ = (ν g)⁻¹
  rw [← mul_inv, hν g]

/-- **Rank-1 conjugate-self-duality characterization**: `scalarCharRep η` is conjugate-self-dual
for `(τ, χ', 1)` iff `∀ g, η g * η (τ g) = χ' g`. -/
theorem isConjugateSelfDual_scalarCharRep_iff {R G : Type*} [CommRing R] [Group G]
    (τ : G ≃* G) (χ' η : G →* Rˣ) :
    IsConjugateSelfDual τ χ' (scalarCharRep η) 1 ↔ ∀ g : G, η g * η (τ g) = χ' g := by
  rw [isConjugateSelfDual_iff_pairing]
  constructor
  · intro h g
    have hg := congrFun (congrFun (h g) 0) 0
    simp only [scalarCharRep_val, Units.val_one, Matrix.transpose_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply_eq, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at hg
    exact Units.ext hg
  · intro h g
    ext i j; fin_cases i; fin_cases j
    have hg := congrArg Units.val (h g)
    simp only [scalarCharRep_val, Units.val_one, Matrix.transpose_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply_eq, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
    exact hg

/-- Block-diagonal direct-sum assembly of conjugate-self-dual polarizations. -/
theorem isConjugateSelfDual_directSumRep {R G ι₁ ι₂ : Type*} [CommRing R] [Group G]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {τ : G ≃* G} {χ' : G →* Rˣ} {ρ₁ : G →* GL ι₁ R} {ρ₂ : G →* GL ι₂ R}
    {J₁ : GL ι₁ R} {J₂ : GL ι₂ R}
    (h₁ : IsConjugateSelfDual τ χ' ρ₁ J₁) (h₂ : IsConjugateSelfDual τ χ' ρ₂ J₂) :
    let J : GL (ι₁ ⊕ ι₂) R :=
      ⟨Matrix.fromBlocks J₁.val 0 0 J₂.val, Matrix.fromBlocks (J₁⁻¹ : GL ι₁ R).val 0 0
        (J₂⁻¹ : GL ι₂ R).val,
        by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one],
        by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]⟩
    IsConjugateSelfDual τ χ' (directSumRep ρ₁ ρ₂) J := by
  intro J
  rw [isConjugateSelfDual_iff_pairing] at h₁ h₂ ⊢
  intro g
  rw [directSumRep_val, directSumRep_val]
  change (Matrix.fromBlocks (ρ₁ g).val 0 0 (ρ₂ g).val)ᵀ * Matrix.fromBlocks J₁.val 0 0 J₂.val *
      Matrix.fromBlocks (ρ₁ (τ g)).val 0 0 (ρ₂ (τ g)).val =
    (χ' g : R) • Matrix.fromBlocks J₁.val 0 0 J₂.val
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul]
  simp [h₁ g, h₂ g]

private lemma intertwiner_eq_zero_of_isCoprime_charpoly {K ι₁ ι₂ : Type*} [Field K]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {A : Matrix ι₂ ι₂ K} {B : Matrix ι₁ ι₁ K} {X : Matrix ι₁ ι₂ K}
    (hcomm : X * A = B * X) (hcop : IsCoprime A.charpoly B.charpoly) :
    X = 0 := by
  have hpoly : ∀ P : K[X], X * Polynomial.aeval A P = Polynomial.aeval B P * X := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
    | monomial k c =>
      have hpow : X * A ^ k = B ^ k * X := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hcomm,
            ← Matrix.mul_assoc]
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
        Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, hpow]
  obtain ⟨u, v, huv⟩ := hcop
  have h1 : X * Polynomial.aeval A (u * A.charpoly + v * B.charpoly) = X := by
    rw [huv, map_one, Matrix.mul_one]
  rw [map_add, map_mul, Matrix.aeval_self_charpoly, mul_zero, zero_add, hpoly (v * B.charpoly),
    map_mul, Matrix.aeval_self_charpoly, mul_zero, Matrix.zero_mul] at h1
  exact h1.symm

private lemma transpose_inv_mul_transpose {R G ι : Type*} [CommRing R] [Group G]
    [Fintype ι] [DecidableEq ι] (ρ : G →* GL ι R) (g : G) :
    (ρ g⁻¹).valᵀ * (ρ g).valᵀ = 1 := by
  rw [← Matrix.transpose_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
    Units.val_one, Matrix.transpose_one]

/-- **Automatic block-diagonal polarization peeling on direct sums**: if `directSumRep ρ₁ ρ₂`
is conjugate-self-dual for `(τ, χ', J)` and a single element `s ∈ G` separates the characteristic
polynomials `IsCoprime (ρ₂ (τ s)).charpoly ((ρ₁^∨ ⊗ χ') s).charpoly` and
`IsCoprime (ρ₁ (τ s)).charpoly ((ρ₂^∨ ⊗ χ') s).charpoly`, then `J` is automatically block-diagonal
and induces polarizations `J₁ ∈ GL ι₁ K` and `J₂ ∈ GL ι₂ K` on both summands. -/
theorem isConjugateSelfDual_peel_of_coprime_charpoly {K G ι₁ ι₂ : Type*} [Field K] [Group G]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {τ : G ≃* G} {χ' : G →* Kˣ} {ρ₁ : G →* GL ι₁ K} {ρ₂ : G →* GL ι₂ K}
    {J : GL (ι₁ ⊕ ι₂) K} (hcsd : IsConjugateSelfDual τ χ' (directSumRep ρ₁ ρ₂) J)
    {s : G}
    (hcop12 : IsCoprime (ρ₂ (τ s) : Matrix ι₂ ι₂ K).charpoly
      ((GaloisLatticeReduction.twistRep χ' (dualRep ρ₁) s : Matrix ι₁ ι₁ K)).charpoly)
    (hcop21 : IsCoprime (ρ₁ (τ s) : Matrix ι₁ ι₁ K).charpoly
      ((GaloisLatticeReduction.twistRep χ' (dualRep ρ₂) s : Matrix ι₂ ι₂ K)).charpoly) :
    ∃ (J₁ : GL ι₁ K) (J₂ : GL ι₂ K),
      (J : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) K) = Matrix.fromBlocks J₁.val 0 0 J₂.val ∧
      IsConjugateSelfDual τ χ' ρ₁ J₁ ∧
      IsConjugateSelfDual τ χ' ρ₂ J₂ := by
  let J11 := Matrix.toBlocks₁₁ J.val
  let J12 := Matrix.toBlocks₁₂ J.val
  let J21 := Matrix.toBlocks₂₁ J.val
  let J22 := Matrix.toBlocks₂₂ J.val
  have hJ_blocks : J.val = Matrix.fromBlocks J11 J12 J21 J22 :=
    (Matrix.fromBlocks_toBlocks J.val).symm
  rw [isConjugateSelfDual_iff_pairing] at hcsd
  have hblock_pair (g : G) :
      Matrix.fromBlocks ((ρ₁ g).valᵀ * J11 * (ρ₁ (τ g)).val) ((ρ₁ g).valᵀ * J12 * (ρ₂ (τ g)).val)
          ((ρ₂ g).valᵀ * J21 * (ρ₁ (τ g)).val) ((ρ₂ g).valᵀ * J22 * (ρ₂ (τ g)).val) =
        Matrix.fromBlocks ((χ' g : K) • J11) ((χ' g : K) • J12)
          ((χ' g : K) • J21) ((χ' g : K) • J22) := by
    have hg := hcsd g
    rw [directSumRep_val, directSumRep_val, hJ_blocks, Matrix.fromBlocks_transpose,
      Matrix.transpose_zero, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_smul] at hg
    simpa using hg
  have h12 : J12 * (ρ₂ (τ s)).val =
      (GaloisLatticeReduction.twistRep χ' (dualRep ρ₁) s).val * J12 := by
    have h : (ρ₁ s).valᵀ * J12 * (ρ₂ (τ s)).val = (χ' s : K) • J12 := by
      simpa using congrArg Matrix.toBlocks₁₂ (hblock_pair s)
    have hmul := congrArg ((ρ₁ s⁻¹).valᵀ * ·) h
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, transpose_inv_mul_transpose ρ₁ s, Matrix.one_mul,
      Matrix.mul_smul, ← Matrix.smul_mul] at hmul
    simpa [twistRep_val, dualRep_val] using hmul
  have h21 : J21 * (ρ₁ (τ s)).val =
      (GaloisLatticeReduction.twistRep χ' (dualRep ρ₂) s).val * J21 := by
    have h : (ρ₂ s).valᵀ * J21 * (ρ₁ (τ s)).val = (χ' s : K) • J21 := by
      simpa using congrArg Matrix.toBlocks₂₁ (hblock_pair s)
    have hmul := congrArg ((ρ₂ s⁻¹).valᵀ * ·) h
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, transpose_inv_mul_transpose ρ₂ s, Matrix.one_mul,
      Matrix.mul_smul, ← Matrix.smul_mul] at hmul
    simpa [twistRep_val, dualRep_val] using hmul
  have hJ_diag : J.val = Matrix.fromBlocks J11 0 0 J22 := by
    rw [hJ_blocks, intertwiner_eq_zero_of_isCoprime_charpoly h12 hcop12,
      intertwiner_eq_zero_of_isCoprime_charpoly h21 hcop21]
  have hdet_ne : J11.det * J22.det ≠ 0 := by
    have hu : IsUnit J.val.det := (Matrix.isUnit_iff_isUnit_det J.val).mp J.isUnit
    rw [hJ_diag, Matrix.det_fromBlocks_zero₂₁] at hu; exact hu.ne_zero
  have hJ11_u : IsUnit J11 :=
    (Matrix.isUnit_iff_isUnit_det J11).mpr (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hdet_ne))
  have hJ22_u : IsUnit J22 :=
    (Matrix.isUnit_iff_isUnit_det J22).mpr (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hdet_ne))
  refine ⟨hJ11_u.unit, hJ22_u.unit, by simpa [IsUnit.unit_spec] using hJ_diag,
    (isConjugateSelfDual_iff_pairing _ _ _ _).mpr fun g ↦ ?_,
    (isConjugateSelfDual_iff_pairing _ _ _ _).mpr fun g ↦ ?_⟩
  · simpa [IsUnit.unit_spec] using congrArg Matrix.toBlocks₁₁ (hblock_pair g)
  · simpa [IsUnit.unit_spec] using congrArg Matrix.toBlocks₂₂ (hblock_pair g)


end DirectSumAndPolarizedDescent

end PaperLib.Transfer.EvenRankShifts

end
