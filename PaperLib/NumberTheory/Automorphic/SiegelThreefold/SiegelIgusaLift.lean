/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.AndrianovSpinPol
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenFourierIntegral
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.PrincipallyPolarizedModuli
public import PaperLib.NumberTheory.ShimuraVarieties.AlgebraicQexpansionPrinciple
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diagonal Siegel Half-Space Embedding and Igusa's Cusp Form `χ₁₀` Maass--Saito--Kurokawa Lift

This module provides two foundational geometric and arithmetic constructions for genus-`2` Siegel
modular forms under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Diagonal Siegel Upper Half-Space and Symplectic Embedding**:
   embeds `ℍ × ℍ → Matrix.SiegelUpperHalfSpace (Fin 2)` via `(τ₁, τ₂) ↦ diag(τ₁, τ₂)` and
   `SL₂(ℤ) × SL₂(ℤ) →* Sp₄(ℤ)` preserving principal congruence subgroups `Γ(N) × Γ(N) → Γ₂(N)`,
   splitting automorphy factors diagonally as `diag(c₁ τ₁ + d₁, c₂ τ₂ + d₂)`, and intertwining
   the fractional linear action on `Matrix.SiegelUpperHalfSpace (Fin 2)` with the product action
   on `ℍ × ℍ`.
2. **Exact All-Orders Maass--Saito--Kurokawa Fourier--Jacobi Expansion of Igusa's `χ₁₀`**:
   constructs the exact integer coefficient table `igusaPhi10Coeff` of Igusa's index-`1` weak
   Jacobi cusp form
   `ϕ_{10, 1}(τ, z) = q (ζ - 2 + ζ⁻¹) ∏_{k ≥ 1} (1 - q^k)^20 (1 - q^k ζ)^2 (1 - q^k ζ⁻¹)^2`
   and its all-orders Maass lift `igusaChi10QExp : SiegelQExp ℤ`, proving cuspidality (`Φ₁ = 0`,
   `Φ₀ = 0`), reflection (`r ↦ -r`) and diagonal-swap (`n ↔ m`) symmetries, exact leading Fourier
   coefficients (`a(1,1,1) = 1`, `a(1,0,1) = -2`, `a(2,1,1) = -16`, `a(2,0,1) = 36`,
   `a(2,2,2) = 240`, `a(2,0,2) = 32`), nonvanishing, exact weight-`10` genus-`2` even
   theta-characteristic count `Matrix.card_evenThetaChar (Fin 2) = 10`, and exact agreement of
   `KlingenFourierIntegral.spinorHeckeOp 10 10 1 1 2 igusaChi10QExp` with
   `AndrianovSpinPol.igusaChi10Prime2.lamP = 240` at both `T = (1, 1, 1)` and `T = I₂`.

## Main definitions

* `diagSiegelPoint`, `diagSymplecticMat`, `diagSymplecticEmbed`: diagonal embedding of `ℍ × ℍ`
  and `SL₂(ℤ) × SL₂(ℤ)` into `Matrix.SiegelUpperHalfSpace (Fin 2)` and `Sp₄(ℤ)`.
* `mulOneSubQPow20`, `mulJacobiThetaSq`, `jacobiPhi10Seed`, `jacobiPhi10Trunc`,
  `igusaPhi10Coeff`, `igusaChi10QExp`: exact all-orders Maass--Saito--Kurokawa Fourier--Jacobi
  expansion of Igusa's genus-`2` cusp form `χ₁₀`.

## Main results

* `diagSymplecticEmbed_mem_principalCongruence`, `automorphyFactor_diagSymplecticEmbed`,
  `diagSymplecticEmbed_smul_diagSiegelPoint`: congruence, automorphy-factor, and fractional-linear
  compatibility of the diagonal embedding.
* `isCuspidal_igusaChi10QExp`, `igusaChi10QExp_symm_neg_r`, `igusaChi10QExp_symm_nm`,
  `igusaChi10QExp_coeff_values`, `spinorHeckeOp_two_igusaChi10QExp_eigenvalue`: cuspidality,
  symmetries, exact Fourier coefficients, theta-characteristic count, and `p = 2` spinor Hecke
  eigenvalue verification for `χ₁₀`.

## References

* J.-i. Igusa, *On Siegel modular forms of genus two*, Amer. J. Math. **84** (1962), 175--200.
* M. Eichler and D. Zagier, *The Theory of Jacobi Forms*, Progress in Mathematics **55**,
  Birkhäuser, Boston, 1985.
* E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren der mathematischen Wissenschaften **254**,
  Springer-Verlag, Berlin, 1983.
* A. N. Andrianov, *Quadratic Forms and Hecke Operators*, Grundlehren Math. Wiss. **286**,
  Springer-Verlag, Berlin, 1987.
-/

public section

open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenFourierIntegral
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.PrincipallyPolarizedModuli
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion
open scoped BigOperators MatrixGroups NumberTheory.ShimuraVarieties

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelIgusaLift

/-! ### 1. Diagonal Siegel Upper Half-Space and Symplectic Embedding -/

section DiagonalSiegelEmbedding

/-- Diagonal embedding `ℍ × ℍ → Matrix.SiegelUpperHalfSpace (Fin 2)` sending `(τ₁, τ₂)` to
`diag(τ₁, τ₂)`. -/
@[expose]
noncomputable def diagSiegelPoint (τ₁ τ₂ : UpperHalfPlane) :
    Matrix.SiegelUpperHalfSpace (Fin 2) where
  val := Matrix.diagonal ![(τ₁ : ℂ), (τ₂ : ℂ)]
  isSymm := Matrix.isSymm_diagonal _
  posDef_im := by
    have him : (Matrix.diagonal ![(τ₁ : ℂ), (τ₂ : ℂ)]).map Complex.im =
        Matrix.diagonal ![τ₁.im, τ₂.im] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [him, Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i
    · exact τ₁.im_pos
    · exact τ₂.im_pos

/-- Underlying matrix of `diagSiegelPoint τ₁ τ₂` is `Matrix.diagonal ![(τ₁ : ℂ), (τ₂ : ℂ)]`. -/
@[simp]
theorem val_diagSiegelPoint (τ₁ τ₂ : UpperHalfPlane) :
    (diagSiegelPoint τ₁ τ₂).val = Matrix.diagonal ![(τ₁ : ℂ), (τ₂ : ℂ)] :=
  rfl

/-- Underlying `4 × 4` block integer matrix of the diagonal symplectic embedding
`SL₂(ℤ) × SL₂(ℤ) → Sp₄(ℤ)`. -/
@[expose]
def diagSymplecticMat (γ₁ γ₂ : SL(2, ℤ)) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ :=
  Matrix.fromBlocks
    (Matrix.diagonal ![γ₁ 0 0, γ₂ 0 0]) (Matrix.diagonal ![γ₁ 0 1, γ₂ 0 1])
    (Matrix.diagonal ![γ₁ 1 0, γ₂ 1 0]) (Matrix.diagonal ![γ₁ 1 1, γ₂ 1 1])

private lemma diagSymplecticMat_mem_symplectic (γ₁ γ₂ : SL(2, ℤ)) :
    diagSymplecticMat γ₁ γ₂ ∈ symplecticGroup (Fin 2) ℤ := by
  rw [SymplecticGroup.mem_iff']
  unfold diagSymplecticMat
  rw [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.diagonal_transpose, Matrix.diagonal_transpose,
    Matrix.diagonal_transpose, Matrix.diagonal_transpose]
  have h1 : γ₁ 0 0 * γ₁ 1 1 - γ₁ 0 1 * γ₁ 1 0 = 1 := by
    have hdet := γ₁.2
    rw [Matrix.det_fin_two] at hdet
    exact hdet
  have h2 : γ₂ 0 0 * γ₂ 1 1 - γ₂ 0 1 * γ₂ 1 0 = 1 := by
    have hdet := γ₂.2
    rw [Matrix.det_fin_two] at hdet
    exact hdet
  ext a b
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_mul_diagonal] <;> ring
    | inr j =>
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.fromBlocks_apply₁₂, Matrix.diagonal_mul_diagonal]
      · linarith
      · linarith
  | inr i =>
    cases b with
    | inl j =>
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.fromBlocks_apply₂₁, Matrix.diagonal_mul_diagonal]
      · linarith
      · linarith
    | inr j =>
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.fromBlocks_apply₂₂, Matrix.diagonal_mul_diagonal] <;> ring

/-- Canonical diagonal symplectic embedding `SL₂(ℤ) × SL₂(ℤ) →* Sp₄(ℤ)`. -/
def diagSymplecticEmbed : SL(2, ℤ) × SL(2, ℤ) →* TauCeti.GLSymplectic (Fin 2) ℤ where
  toFun p := ⟨TauCeti.GLSymplectic.ofSymplecticGroup (Fin 2) ℤ
      ⟨diagSymplecticMat p.1 p.2, diagSymplecticMat_mem_symplectic p.1 p.2⟩,
    TauCeti.GLSymplectic.ofSymplecticGroup_mem (Fin 2) ℤ _⟩
  map_one' := by
    apply Subtype.ext
    apply Matrix.GeneralLinearGroup.ext
    intro a b
    rw [TauCeti.GLSymplectic.coe_ofSymplecticGroup]
    cases a with
    | inl i =>
      cases b with
      | inl j => fin_cases i <;> fin_cases j <;> simp [diagSymplecticMat]
      | inr j => fin_cases i <;> fin_cases j <;> simp [diagSymplecticMat]
    | inr i =>
      cases b with
      | inl j => fin_cases i <;> fin_cases j <;> simp [diagSymplecticMat]
      | inr j => fin_cases i <;> fin_cases j <;> simp [diagSymplecticMat]
  map_mul' p q := by
    apply Subtype.ext
    apply Matrix.GeneralLinearGroup.ext
    intro a b
    simp only [Subgroup.coe_mul, Units.val_mul, TauCeti.GLSymplectic.coe_ofSymplecticGroup,
      Prod.fst_mul, Prod.snd_mul]
    unfold diagSymplecticMat
    rw [Matrix.fromBlocks_multiply]
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.diagonal_mul_diagonal, Matrix.mul_apply, Fin.sum_univ_two]
      | inr j =>
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.diagonal_mul_diagonal, Matrix.mul_apply, Fin.sum_univ_two]
    | inr i =>
      cases b with
      | inl j =>
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.diagonal_mul_diagonal, Matrix.mul_apply, Fin.sum_univ_two]
      | inr j =>
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.diagonal_mul_diagonal, Matrix.mul_apply, Fin.sum_univ_two]

/-- Underlying `4 × 4` matrix of `diagSymplecticEmbed (γ₁, γ₂)`. -/
@[simp]
theorem coe_diagSymplecticEmbed (γ₁ γ₂ : SL(2, ℤ)) :
    (((diagSymplecticEmbed (γ₁, γ₂) : TauCeti.GLSymplectic (Fin 2) ℤ) :
      GL (Fin 2 ⊕ Fin 2) ℤ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) =
      diagSymplecticMat γ₁ γ₂ :=
  TauCeti.GLSymplectic.coe_ofSymplecticGroup (Fin 2) ℤ _

/-- Principal congruence compatibility: if `γ₁, γ₂ ∈ Γ(N)` then `diagSymplecticEmbed (γ₁, γ₂)` lies
in the genus-`2` principal Siegel congruence subgroup `Γ₂(N)`. -/
theorem diagSymplecticEmbed_mem_principalCongruence {N : ℕ} {γ₁ γ₂ : SL(2, ℤ)}
    (h₁ : γ₁ ∈ Gamma N) (h₂ : γ₂ ∈ Gamma N) :
    diagSymplecticEmbed (γ₁, γ₂) ∈ principalSiegelCongruenceSubgroup (Fin 2) N := by
  have hdvd : ∀ (γ : SL(2, ℤ)), γ ∈ Gamma N → ∀ r c : Fin 2,
      (N : ℤ) ∣ (γ r c - (1 : Matrix (Fin 2) (Fin 2) ℤ) r c) := by
    intro γ hγ r c
    have hz : ((γ r c : ℤ) : ZMod N) = (((1 : Matrix (Fin 2) (Fin 2) ℤ) r c : ℤ) : ZMod N) := by
      rw [CongruenceSubgroup.Gamma_mem'] at hγ
      have hrc := congrArg (fun M : SL(2, ZMod N) ↦ M r c) hγ
      fin_cases r <;> fin_cases c <;> simpa [Matrix.one_apply] using hrc
    rw [← sub_eq_zero, ← Int.cast_sub] at hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hz
  rw [mem_principalSiegelCongruenceSubgroup_iff]
  intro a b
  rw [coe_diagSymplecticEmbed]
  unfold diagSymplecticMat
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      fin_cases i <;> fin_cases j <;> simp
      · simpa [Matrix.one_apply] using hdvd γ₁ h₁ 0 0
      · simpa [Matrix.one_apply] using hdvd γ₂ h₂ 0 0
    | inr j =>
      fin_cases i <;> fin_cases j <;> simp
      · simpa [Matrix.one_apply] using hdvd γ₁ h₁ 0 1
      · simpa [Matrix.one_apply] using hdvd γ₂ h₂ 0 1
  | inr i =>
    cases b with
    | inl j =>
      fin_cases i <;> fin_cases j <;> simp
      · simpa [Matrix.one_apply] using hdvd γ₁ h₁ 1 0
      · simpa [Matrix.one_apply] using hdvd γ₂ h₂ 1 0
    | inr j =>
      fin_cases i <;> fin_cases j <;> simp
      · simpa [Matrix.one_apply] using hdvd γ₁ h₁ 1 1
      · simpa [Matrix.one_apply] using hdvd γ₂ h₂ 1 1

/-- Automorphy factor along `diagSiegelPoint` splits diagonally as `diag(c₁ τ₁ + d₁, c₂ τ₂ + d₂)`.
-/
theorem automorphyFactor_diagSymplecticEmbed (γ₁ γ₂ : SL(2, ℤ)) (τ₁ τ₂ : UpperHalfPlane) :
    (Matrix.SiegelUpperHalfSpace.automorphyFactor
      (TauCeti.GLSymplectic.map (Fin 2) (Int.castRingHom ℝ) (diagSymplecticEmbed (γ₁, γ₂)))
      (diagSiegelPoint τ₁ τ₂) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![((γ₁ 1 0 : ℤ) : ℂ) * (τ₁ : ℂ) + ((γ₁ 1 1 : ℤ) : ℂ),
        ((γ₂ 1 0 : ℤ) : ℂ) * (τ₂ : ℂ) + ((γ₂ 1 1 : ℤ) : ℂ)] := by
  rw [Matrix.SiegelUpperHalfSpace.coe_automorphyFactor, Matrix.siegelDenom_def, val_diagSiegelPoint]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.GLSymplectic.coe_map, Matrix.GeneralLinearGroup.map_apply,
      coe_diagSymplecticEmbed, diagSymplecticMat, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- Diagonal fractional linear equivariance:
`diagSymplecticEmbed (γ₁, γ₂) • diagSiegelPoint τ₁ τ₂ = diagSiegelPoint (γ₁ • τ₁) (γ₂ • τ₂)`. -/
theorem diagSymplecticEmbed_smul_diagSiegelPoint (γ₁ γ₂ : SL(2, ℤ)) (τ₁ τ₂ : UpperHalfPlane) :
    TauCeti.GLSymplectic.map (Fin 2) (Int.castRingHom ℝ) (diagSymplecticEmbed (γ₁, γ₂)) •
      diagSiegelPoint τ₁ τ₂ = diagSiegelPoint (γ₁ • τ₁) (γ₂ • τ₂) := by
  apply Matrix.SiegelUpperHalfSpace.ext
  rw [Matrix.SiegelUpperHalfSpace.val_smul, val_diagSiegelPoint, Matrix.siegelTransform_def]
  set gR := ((TauCeti.GLSymplectic.map (Fin 2) (Int.castRingHom ℝ)
    (diagSymplecticEmbed (γ₁, γ₂)) : GL (Fin 2 ⊕ Fin 2) ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
  have hN : gR.siegelNumer (diagSiegelPoint τ₁ τ₂).val =
      Matrix.diagonal ![((γ₁ 0 0 : ℤ) : ℂ) * (τ₁ : ℂ) + ((γ₁ 0 1 : ℤ) : ℂ),
        ((γ₂ 0 0 : ℤ) : ℂ) * (τ₂ : ℂ) + ((γ₂ 0 1 : ℤ) : ℂ)] := by
    rw [Matrix.siegelNumer_def, val_diagSiegelPoint]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gR, TauCeti.GLSymplectic.coe_map, coe_diagSymplecticEmbed, diagSymplecticMat,
        Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hD : gR.siegelDenom (diagSiegelPoint τ₁ τ₂).val =
      Matrix.diagonal ![((γ₁ 1 0 : ℤ) : ℂ) * (τ₁ : ℂ) + ((γ₁ 1 1 : ℤ) : ℂ),
        ((γ₂ 1 0 : ℤ) : ℂ) * (τ₂ : ℂ) + ((γ₂ 1 1 : ℤ) : ℂ)] := by
    simpa [gR, Matrix.SiegelUpperHalfSpace.coe_automorphyFactor] using
      automorphyFactor_diagSymplecticEmbed γ₁ γ₂ τ₁ τ₂
  have hne : ∀ (γ : SL(2, ℤ)) (τ : ℍ),
      ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro γ τ h0
    have him : ((γ 1 0 : ℤ) : ℝ) * τ.im = 0 := by
      have := congrArg Complex.im h0
      simpa using this
    have hcR : ((γ 1 0 : ℤ) : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right (ne_of_gt τ.im_pos)
    have hc : γ 1 0 = 0 := Int.cast_eq_zero.mp hcR
    have hdC : ((γ 1 1 : ℤ) : ℂ) = 0 := by simpa [hc] using h0
    have hd : γ 1 1 = 0 := Int.cast_eq_zero.mp hdC
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      rw [← Matrix.det_fin_two]
      exact γ.2
    simp [hc, hd] at hdet
  have hUnit : IsUnit ![((γ₁ 1 0 : ℤ) : ℂ) * (τ₁ : ℂ) + ((γ₁ 1 1 : ℤ) : ℂ),
      ((γ₂ 1 0 : ℤ) : ℂ) * (τ₂ : ℂ) + ((γ₂ 1 1 : ℤ) : ℂ)] := by
    rw [Pi.isUnit_iff]
    intro i
    fin_cases i
    · exact isUnit_iff_ne_zero.mpr (hne γ₁ τ₁)
    · exact isUnit_iff_ne_zero.mpr (hne γ₂ τ₂)
  have hDinv : (gR.siegelDenom (diagSiegelPoint τ₁ τ₂).val)⁻¹ =
      Matrix.diagonal ![(((γ₁ 1 0 : ℤ) : ℂ) * (τ₁ : ℂ) + ((γ₁ 1 1 : ℤ) : ℂ))⁻¹,
        (((γ₂ 1 0 : ℤ) : ℂ) * (τ₂ : ℂ) + ((γ₂ 1 1 : ℤ) : ℂ))⁻¹] := by
    rw [hD, Matrix.inv_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ring.inverse, hUnit]
  rw [val_diagSiegelPoint] at hN hDinv
  rw [hN, hDinv, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [val_diagSiegelPoint, UpperHalfPlane.specialLinearGroup_apply, div_eq_mul_inv]

/-- Injective `R`-linear realization of `SiegelQExp R` inside Lan's algebraic
`FourierJacobiExpansion ℤ 2 R`, mapping a symmetric even-diagonal positive semi-definite matrix
`2 T = ![![2n, r], ![r, 2m]]` to `F.coeff T`. -/
@[expose]
def siegelQExpToFourierJacobi {R : Type*} [CommRing R] :
    SiegelQExp R →ₗ[R] NumberTheory.ShimuraVarieties.FourierJacobiExpansion ℤ 2 R where
  toFun F :=
    ⟨fun h ↦
      if cond : h 0 1 = h 1 0 ∧ 0 ≤ h 0 0 ∧ 0 ≤ h 1 1 ∧ (2 : ℤ) ∣ h 0 0 ∧ (2 : ℤ) ∣ h 1 1 ∧
          (h 0 1) ^ 2 ≤ 4 * (((h 0 0 / 2).toNat : ℕ) : ℤ) * (((h 1 1 / 2).toNat : ℕ) : ℤ) then
        F.coeff (HalfIntSym2Pos.mk (h 0 0 / 2).toNat (h 0 1) (h 1 1 / 2).toNat cond.2.2.2.2.2)
      else 0⟩
  map_add' F G := by
    apply NumberTheory.ShimuraVarieties.ext_expansion
    intro h
    dsimp only [NumberTheory.ShimuraVarieties.coeff_add_expansion]
    split_ifs <;> simp
  map_smul' c F := by
    apply NumberTheory.ShimuraVarieties.ext_expansion
    intro h
    dsimp only [NumberTheory.ShimuraVarieties.coeff_smul_expansion, RingHom.id_apply]
    split_ifs <;> simp

/-- `siegelQExpToFourierJacobi` is injective over every commutative ring `R`. -/
theorem siegelQExpToFourierJacobi_injective {R : Type*} [CommRing R] :
    Function.Injective (siegelQExpToFourierJacobi (R := R)) := by
  intro F G hFG
  ext T
  let h : Matrix (Fin 2) (Fin 2) ℤ := ![![2 * (T.n : ℤ), T.r], ![T.r, 2 * (T.m : ℤ)]]
  have hcond : h 0 1 = h 1 0 ∧ 0 ≤ h 0 0 ∧ 0 ≤ h 1 1 ∧ (2 : ℤ) ∣ h 0 0 ∧ (2 : ℤ) ∣ h 1 1 ∧
      (h 0 1) ^ 2 ≤ 4 * (((h 0 0 / 2).toNat : ℕ) : ℤ) * (((h 1 1 / 2).toNat : ℕ) : ℤ) := by
    refine ⟨rfl, by dsimp [h]; positivity, by dsimp [h]; positivity,
      dvd_mul_right 2 _, dvd_mul_right 2 _, ?_⟩
    have hn : (h 0 0 / 2).toNat = T.n := by simp [h]
    have hm : (h 1 1 / 2).toNat = T.m := by simp [h]
    rw [hn, hm]
    exact T.r_sq_le
  have hval := congrArg (fun E ↦ E.coeff h) hFG
  dsimp only [siegelQExpToFourierJacobi, LinearMap.coe_mk, AddHom.coe_mk] at hval
  rw [dite_eq_left hcond, dite_eq_left hcond] at hval
  have hTeq : HalfIntSym2Pos.mk (h 0 0 / 2).toNat (h 0 1) (h 1 1 / 2).toNat hcond.2.2.2.2.2 =
      T := by
    ext
    · simp [h]
    · rfl
    · simp [h]
  rwa [hTeq] at hval

/-- Constant-term vanishing of `siegelQExpToFourierJacobi` on every cuspidal expansion. -/
theorem siegelQExpToFourierJacobi_zero_of_isCuspidal {R : Type*} [CommRing R]
    {F : SiegelQExp R} (hF : SiegelQExp.IsCuspidal F) :
    (siegelQExpToFourierJacobi F).coeff 0 = 0 := by
  dsimp only [siegelQExpToFourierJacobi, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hcond
  · exact hF _ (fun hpos ↦ by
      have hn : 0 < (HalfIntSym2Pos.mk _ _ _ hcond.2.2.2.2.2).n :=
        (HalfIntSym2Pos.pos_of_isPosDef hpos).1
      simp at hn)
  · rfl

end DiagonalSiegelEmbedding

/-! ### 2. Exact All-Orders Maass--Saito--Kurokawa Expansion of Igusa's `χ₁₀` -/

section IgusaChi10MaassLift

/-- Recursive binomial convolution by `(1 - q^k)^20` on formal Jacobi coefficient tables
`ℕ → ℤ → ℤ`. -/
@[expose]
def mulOneSubQPow20Aux (k : ℕ) (f : ℕ → ℤ → ℤ) (n : ℕ) (r : ℤ) : ℕ → ℤ
  | 0 => f n r
  | j + 1 =>
      mulOneSubQPow20Aux k f n r j +
        if (j + 1) * k ≤ n then
          ((-1 : ℤ) ^ (j + 1) * (Nat.choose 20 (j + 1) : ℤ)) * f (n - (j + 1) * k) r
        else 0

/-- Multiplication of a Jacobi coefficient table by `(1 - q^k)^20`. -/
@[expose]
def mulOneSubQPow20 (k : ℕ) (f : ℕ → ℤ → ℤ) (n : ℕ) (r : ℤ) : ℤ :=
  mulOneSubQPow20Aux k f n r (min 20 (n / k))

/-- Multiplication of a Jacobi coefficient table by the symmetric index-`1` theta square factor
`(1 - q^k ζ)^2 (1 - q^k ζ⁻¹)^2 =
1 - 2 q^k (ζ + ζ⁻¹) + q^{2k} (ζ^2 + 4 + ζ^{-2}) - 2 q^{3k} (ζ + ζ⁻¹) + q^{4k}`. -/
@[expose]
def mulJacobiThetaSq (k : ℕ) (f : ℕ → ℤ → ℤ) (n : ℕ) (r : ℤ) : ℤ :=
  f n r -
    (if k ≤ n then 2 * (f (n - k) (r - 1) + f (n - k) (r + 1)) else 0) +
    (if 2 * k ≤ n then f (n - 2 * k) (r - 2) + 4 * f (n - 2 * k) r + f (n - 2 * k) (r + 2) else 0) -
    (if 3 * k ≤ n then 2 * (f (n - 3 * k) (r - 1) + f (n - 3 * k) (r + 1)) else 0) +
    (if 4 * k ≤ n then f (n - 4 * k) r else 0)

/-- Seed Jacobi polynomial `q (ζ - 2 + ζ⁻¹)` of Igusa's weak Jacobi cusp form `ϕ_{10, 1}`. -/
@[expose]
def jacobiPhi10Seed (n : ℕ) (r : ℤ) : ℤ :=
  if n = 1 then
    if r = 1 ∨ r = -1 then 1 else if r = 0 then -2 else 0
  else 0

/-- Partial product `q (ζ - 2 + ζ⁻¹) ∏_{k = 1}^M (1 - q^k)^20 (1 - q^k ζ)^2 (1 - q^k ζ⁻¹)^2` for
Igusa's index-`1` Jacobi cusp form `ϕ_{10, 1}`. -/
@[expose]
def jacobiPhi10Trunc : ℕ → ℕ → ℤ → ℤ
  | 0 => jacobiPhi10Seed
  | k + 1 => mulOneSubQPow20 (k + 1) (mulJacobiThetaSq (k + 1) (jacobiPhi10Trunc k))

/-- Exact all-orders Fourier--Jacobi coefficient `c(n, r) ∈ ℤ` of Igusa's Jacobi cusp form
`ϕ_{10, 1}(τ, z) = q (ζ - 2 + ζ⁻¹) ∏_{k ≥ 1} (1 - q^k)^20 (1 - q^k ζ)^2 (1 - q^k ζ⁻¹)^2`. -/
@[expose]
def igusaPhi10Coeff (n : ℕ) (r : ℤ) : ℤ :=
  jacobiPhi10Trunc n n r

private lemma jacobiPhi10Trunc_symm (M : ℕ) :
    ∀ (n : ℕ) (r : ℤ), jacobiPhi10Trunc M n (-r) = jacobiPhi10Trunc M n r := by
  induction M with
  | zero =>
    intro n r
    unfold jacobiPhi10Trunc jacobiPhi10Seed
    by_cases hn : n = 1
    · rw [ite_eq_left hn, ite_eq_left hn]
      by_cases h1 : r = 1 ∨ r = -1
      · have hneg : -r = 1 ∨ -r = -1 := by omega
        rw [ite_eq_left hneg, ite_eq_left h1]
      · have hneg : ¬ (-r = 1 ∨ -r = -1) := by omega
        rw [ite_eq_right hneg, ite_eq_right h1]
        by_cases h0 : r = 0
        · subst h0; simp
        · have hn0 : -r ≠ 0 := by omega
          rw [ite_eq_right hn0, ite_eq_right h0]
    · rw [ite_eq_right hn, ite_eq_right hn]
  | succ k ih =>
    intro n r
    have htheta : ∀ (m : ℕ) (s : ℤ),
        mulJacobiThetaSq (k + 1) (jacobiPhi10Trunc k) m (-s) =
          mulJacobiThetaSq (k + 1) (jacobiPhi10Trunc k) m s := by
      intro m s
      unfold mulJacobiThetaSq
      have e0 := ih m s
      have e1 : jacobiPhi10Trunc k (m - (k + 1)) (-s - 1) =
          jacobiPhi10Trunc k (m - (k + 1)) (s + 1) := by
        have h := ih (m - (k + 1)) (s + 1)
        simpa [show -(s + 1) = -s - 1 by ring] using h
      have e2 : jacobiPhi10Trunc k (m - (k + 1)) (-s + 1) =
          jacobiPhi10Trunc k (m - (k + 1)) (s - 1) := by
        have h := ih (m - (k + 1)) (s - 1)
        simpa [show -(s - 1) = -s + 1 by ring] using h
      have e3 : jacobiPhi10Trunc k (m - 2 * (k + 1)) (-s - 2) =
          jacobiPhi10Trunc k (m - 2 * (k + 1)) (s + 2) := by
        have h := ih (m - 2 * (k + 1)) (s + 2)
        simpa [show -(s + 2) = -s - 2 by ring] using h
      have e4 : jacobiPhi10Trunc k (m - 2 * (k + 1)) (-s + 2) =
          jacobiPhi10Trunc k (m - 2 * (k + 1)) (s - 2) := by
        have h := ih (m - 2 * (k + 1)) (s - 2)
        simpa [show -(s - 2) = -s + 2 by ring] using h
      have e5 := ih (m - 2 * (k + 1)) s
      have e6 : jacobiPhi10Trunc k (m - 3 * (k + 1)) (-s - 1) =
          jacobiPhi10Trunc k (m - 3 * (k + 1)) (s + 1) := by
        have h := ih (m - 3 * (k + 1)) (s + 1)
        simpa [show -(s + 1) = -s - 1 by ring] using h
      have e7 : jacobiPhi10Trunc k (m - 3 * (k + 1)) (-s + 1) =
          jacobiPhi10Trunc k (m - 3 * (k + 1)) (s - 1) := by
        have h := ih (m - 3 * (k + 1)) (s - 1)
        simpa [show -(s - 1) = -s + 1 by ring] using h
      have e8 := ih (m - 4 * (k + 1)) s
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]
      split_ifs <;> ring
    have haux : ∀ j : ℕ,
        mulOneSubQPow20Aux (k + 1) (mulJacobiThetaSq (k + 1) (jacobiPhi10Trunc k)) n (-r) j =
          mulOneSubQPow20Aux (k + 1) (mulJacobiThetaSq (k + 1) (jacobiPhi10Trunc k)) n r j := by
      intro j
      induction j with
      | zero => exact htheta n r
      | succ j ihj =>
        unfold mulOneSubQPow20Aux
        rw [ihj, htheta (n - (j + 1) * (k + 1)) r]
    exact haux (min 20 (n / (k + 1)))

/-- **Exact All-Orders Maass--Saito--Kurokawa Expansion of Igusa's Genus-`2` Cusp Form `χ₁₀`**
in `SiegelQExp ℤ`:
`a(n, r, m; χ₁₀) = ∑_{d ∣ gcd(n, |r|, m)} d^9 c(n m / d^2, r / d)` for `4 n m - r^2 > 0` and `0`
on degenerate matrices. -/
@[expose]
def igusaChi10QExp : SiegelQExp ℤ :=
  ⟨fun T ↦
    if 0 < 4 * (T.n : ℤ) * (T.m : ℤ) - T.r ^ 2 then
      let g := Nat.gcd (Nat.gcd T.n T.r.natAbs) T.m
      ∑ d ∈ g.divisors, (d : ℤ) ^ 9 * igusaPhi10Coeff ((T.n * T.m) / (d * d)) (T.r / (d : ℤ))
    else 0⟩

/-- `igusaChi10QExp` is cuspidal (`IsCuspidal`, `Φ₁ = 0`, `Φ₀ = 0`). -/
theorem isCuspidal_igusaChi10QExp :
    SiegelQExp.IsCuspidal igusaChi10QExp ∧
      SiegelQExp.phi1 igusaChi10QExp = 0 ∧
      SiegelQExp.phi0 igusaChi10QExp = 0 := by
  have hcusp : SiegelQExp.IsCuspidal igusaChi10QExp := fun T hT ↦ by
    change (if 0 < 4 * (T.n : ℤ) * (T.m : ℤ) - T.r ^ 2 then _ else 0) = 0
    exact ite_eq_right hT
  exact ⟨hcusp, SiegelQExp.phi1_eq_zero_of_isCuspidal hcusp,
    SiegelQExp.phi0_eq_zero_of_isCuspidal hcusp⟩

/-- Reflection symmetry `a(n, -r, m; χ₁₀) = a(n, r, m; χ₁₀)` of Igusa's `χ₁₀`. -/
theorem igusaChi10QExp_symm_neg_r (n m : ℕ) (r : ℤ) (h : r ^ 2 ≤ 4 * (n : ℤ) * (m : ℤ)) :
    igusaChi10QExp.coeff (HalfIntSym2Pos.mk n (-r) m (by simpa using h)) =
      igusaChi10QExp.coeff (HalfIntSym2Pos.mk n r m h) := by
  unfold igusaChi10QExp
  dsimp only [HalfIntSym2Pos.mk_n, HalfIntSym2Pos.mk_r, HalfIntSym2Pos.mk_m]
  simp only [neg_sq, Int.natAbs_neg]
  by_cases hpos : (0 : ℤ) < 4 * (n : ℤ) * (m : ℤ) - r ^ 2
  · simp only [hpos, ↓reduceIte]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_dvd : d ∣ Nat.gcd (Nat.gcd n r.natAbs) m := Nat.dvd_of_mem_divisors hd
    have hd_r : (d : ℤ) ∣ r :=
      Int.natCast_dvd.mpr
        (dvd_trans hd_dvd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)))
    have hdiv : (-r) / (d : ℤ) = -(r / (d : ℤ)) := by
      rcases hd_r with ⟨k, rfl⟩
      rcases eq_or_ne (d : ℤ) 0 with hd0 | hd0
      · simp [hd0]
      · rw [show -((d : ℤ) * k) = (d : ℤ) * (-k) by ring, Int.mul_ediv_cancel_left _ hd0,
          Int.mul_ediv_cancel_left _ hd0]
    rw [hdiv, igusaPhi10Coeff, jacobiPhi10Trunc_symm]
    rfl
  · simp only [hpos, ↓reduceIte]

/-- Diagonal swap symmetry `a(m, r, n; χ₁₀) = a(n, r, m; χ₁₀)` of Igusa's `χ₁₀`. -/
theorem igusaChi10QExp_symm_nm (n m : ℕ) (r : ℤ) (h : r ^ 2 ≤ 4 * (n : ℤ) * (m : ℤ)) :
    igusaChi10QExp.coeff (HalfIntSym2Pos.mk m r n (by linarith)) =
      igusaChi10QExp.coeff (HalfIntSym2Pos.mk n r m h) := by
  unfold igusaChi10QExp
  dsimp only [HalfIntSym2Pos.mk_n, HalfIntSym2Pos.mk_r, HalfIntSym2Pos.mk_m]
  have hgcd : Nat.gcd (Nat.gcd m r.natAbs) n = Nat.gcd (Nat.gcd n r.natAbs) m := by
    rw [Nat.gcd_comm m r.natAbs, Nat.gcd_assoc, Nat.gcd_comm m n, ← Nat.gcd_assoc,
      Nat.gcd_comm r.natAbs n]
  have hmul : (4 : ℤ) * (m : ℤ) * (n : ℤ) = 4 * (n : ℤ) * (m : ℤ) := by ring
  simp only [hgcd, Nat.mul_comm m n, hmul]
  exact if_congr Iff.rfl rfl rfl

private theorem igusaPhi10Coeff_small_values :
    igusaPhi10Coeff 1 1 = 1 ∧
      igusaPhi10Coeff 1 0 = -2 ∧
      igusaPhi10Coeff 2 2 = -2 ∧
      igusaPhi10Coeff 2 1 = -16 ∧
      igusaPhi10Coeff 2 0 = 36 ∧
      igusaPhi10Coeff 4 2 = -272 ∧
      igusaPhi10Coeff 4 0 = 1056 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Exact Fourier Coefficients and Nonvanishing of Igusa's `χ₁₀`**, together with the
weight-`10` genus-`2` even theta-characteristic count `Matrix.card_evenThetaChar (Fin 2) = 10`. -/
theorem igusaChi10QExp_coeff_values :
    igusaChi10QExp.coeff (HalfIntSym2Pos.mk 1 1 1 (by norm_num)) = 1 ∧
      igusaChi10QExp.coeff HalfIntSym2Pos.diagOne = -2 ∧
      igusaChi10QExp.coeff (HalfIntSym2Pos.mk 2 1 1 (by norm_num)) = -16 ∧
      igusaChi10QExp.coeff (HalfIntSym2Pos.mk 2 0 1 (by norm_num)) = 36 ∧
      igusaChi10QExp.coeff (HalfIntSym2Pos.mk 2 2 2 (by norm_num)) = 240 ∧
      igusaChi10QExp.coeff (HalfIntSym2Pos.mk 2 0 2 (by norm_num)) = 32 ∧
      igusaChi10QExp ≠ 0 ∧
      (Finset.univ.filter (Matrix.IsEvenThetaChar (I := Fin 2))).card = 10 := by
  have hv := igusaPhi10Coeff_small_values
  have h111 : igusaChi10QExp.coeff (HalfIntSym2Pos.mk 1 1 1 (by norm_num)) = 1 := by
    unfold igusaChi10QExp
    simp only [HalfIntSym2Pos.mk_n, HalfIntSym2Pos.mk_r, HalfIntSym2Pos.mk_m]
    simp [hv.1]
  have h101 : igusaChi10QExp.coeff HalfIntSym2Pos.diagOne = -2 := by
    unfold igusaChi10QExp
    simp only [HalfIntSym2Pos.diagOne_n, HalfIntSym2Pos.diagOne_r, HalfIntSym2Pos.diagOne_m]
    simp [hv.2.1]
  have h211 : igusaChi10QExp.coeff (HalfIntSym2Pos.mk 2 1 1 (by norm_num)) = -16 := by
    unfold igusaChi10QExp
    simp only [HalfIntSym2Pos.mk_n, HalfIntSym2Pos.mk_r, HalfIntSym2Pos.mk_m]
    simp [hv.2.2.2.1]
  have h201 : igusaChi10QExp.coeff (HalfIntSym2Pos.mk 2 0 1 (by norm_num)) = 36 := by
    unfold igusaChi10QExp
    simp only [HalfIntSym2Pos.mk_n, HalfIntSym2Pos.mk_r, HalfIntSym2Pos.mk_m]
    simp [hv.2.2.2.2.1]
  have h222 : igusaChi10QExp.coeff (HalfIntSym2Pos.mk 2 2 2 (by norm_num)) = 240 := by
    unfold igusaChi10QExp
    have hp : (0 : ℤ) < 4 * (2 : ℕ) * (2 : ℕ) - (2 : ℤ) ^ 2 := by norm_num
    have hgcd : Nat.gcd (Nat.gcd 2 (2 : ℤ).natAbs) 2 = 2 := by norm_num
    simp only [HalfIntSym2Pos.mk_n, HalfIntSym2Pos.mk_r, HalfIntSym2Pos.mk_m, ite_eq_left hp, hgcd,
      Nat.Prime.divisors Nat.prime_two, Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)]
    norm_num [hv.1, hv.2.2.2.2.2.1]
  have h202 : igusaChi10QExp.coeff (HalfIntSym2Pos.mk 2 0 2 (by norm_num)) = 32 := by
    unfold igusaChi10QExp
    have hp : (0 : ℤ) < 4 * (2 : ℕ) * (2 : ℕ) - (0 : ℤ) ^ 2 := by norm_num
    have hgcd : Nat.gcd (Nat.gcd 2 (0 : ℤ).natAbs) 2 = 2 := by norm_num
    simp only [HalfIntSym2Pos.mk_n, HalfIntSym2Pos.mk_r, HalfIntSym2Pos.mk_m, ite_eq_left hp, hgcd,
      Nat.Prime.divisors Nat.prime_two, Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)]
    norm_num [hv.2.1, hv.2.2.2.2.2.2]
  have hne : igusaChi10QExp ≠ 0 := by
    intro h0
    have hz := congrArg (fun F : SiegelQExp ℤ ↦ F.coeff HalfIntSym2Pos.diagOne) h0
    rw [h101, SiegelQExp.coeff_zero] at hz
    norm_num at hz
  have htheta : (Finset.univ.filter (Matrix.IsEvenThetaChar (I := Fin 2))).card = 10 := by
    rw [Matrix.card_evenThetaChar (I := Fin 2) (by simp)]
    norm_num
  exact ⟨h111, h101, h211, h201, h222, h202, hne, htheta⟩

/-- **Exact Hecke Eigenvalue Match for Igusa's `χ₁₀` at `p = 2`**: applying
`KlingenFourierIntegral.spinorHeckeOp 10 (1 : ℤ) 2` to `igusaChi10QExp` reproduces the exact
Andrianov eigenvalue `λ(2) = 240` (`AndrianovSpinPol.igusaChi10Prime2.lamP = 240`) at both
`T = (1, 1, 1)` and `T = I₂ = (1, 0, 1)`. -/
theorem spinorHeckeOp_two_igusaChi10QExp_eigenvalue :
    (spinorHeckeOp 10 (1 : ℤ) 2 igusaChi10QExp).coeff
        (HalfIntSym2Pos.mk 1 1 1 (by norm_num)) =
      240 * igusaChi10QExp.coeff (HalfIntSym2Pos.mk 1 1 1 (by norm_num)) ∧
    (spinorHeckeOp 10 (1 : ℤ) 2 igusaChi10QExp).coeff HalfIntSym2Pos.diagOne =
      240 * igusaChi10QExp.coeff HalfIntSym2Pos.diagOne ∧
    (NumberTheory.Automorphic.AndrianovSpinPol.igusaChi10Prime2.lamP : ℚ) = 240 := by
  have hW := igusaChi10QExp_coeff_values
  have hv := igusaPhi10Coeff_small_values
  refine ⟨?_, ?_, by
    rw [NumberTheory.Automorphic.AndrianovSpinPol.igusaChi10Prime2_spinor_identities.1]
    change (-528 : ℚ) + (2 : ℚ) ^ (10 - 1) + (2 : ℚ) ^ (10 - 2) = 240
    norm_num⟩
  · let T1 : HalfIntSym2Pos := HalfIntSym2Pos.mk 1 1 1 (by norm_num)
    change (spinorHeckeOp 10 (1 : ℤ) 2 igusaChi10QExp).coeff T1 =
      240 * igusaChi10QExp.coeff T1
    rw [coeff_spinorHeckeOp (by norm_num : 0 < 2)]
    have hscale : scaleMat 2 T1 = HalfIntSym2Pos.mk 2 2 2 (by norm_num) := by
      ext <;> simp [T1]
    have hsum :
        (∑ c : Fin 2,
          if hc : ((2 : ℕ) : ℤ) ∣ shearN c.1 T1 then
            igusaChi10QExp.coeff (shearDivNMat (by norm_num : 0 < 2) c.1 T1 hc)
          else 0) = 0 := by
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
      have h0 : ¬ (2 : ℤ) ∣ shearN 0 T1 := by norm_num [shearN_eq, T1]
      have h1 : ¬ (2 : ℤ) ∣ shearN 1 T1 := by norm_num [shearN_eq, T1]
      rw [dite_eq_right h0, dite_eq_right h1, add_zero]
    have hnotm : ¬ (2 ∣ T1.m) := by norm_num [T1]
    have hnotall : ¬ (2 ∣ T1.n ∧ ((2 : ℕ) : ℤ) ∣ T1.r ∧ 2 ∣ T1.m) := fun h ↦ hnotm h.2.2
    rw [hscale, dite_eq_right hnotm, hsum, dite_eq_right hnotall, hW.1, hW.2.2.2.2.1]
    norm_num
  · rw [coeff_spinorHeckeOp (by norm_num : 0 < 2)]
    have hscale : scaleMat 2 HalfIntSym2Pos.diagOne = HalfIntSym2Pos.mk 2 0 2 (by norm_num) := by
      ext <;> simp
    have h122 : igusaChi10QExp.coeff (HalfIntSym2Pos.mk 1 2 2 (by norm_num)) = -2 := by
      unfold igusaChi10QExp
      simp only [HalfIntSym2Pos.mk_n, HalfIntSym2Pos.mk_r, HalfIntSym2Pos.mk_m]
      simp [hv.2.2.1]
    have hsum :
        (∑ c : Fin 2,
          if hc : ((2 : ℕ) : ℤ) ∣ shearN c.1 HalfIntSym2Pos.diagOne then
            igusaChi10QExp.coeff
              (shearDivNMat (by norm_num : 0 < 2) c.1 HalfIntSym2Pos.diagOne hc)
          else 0) = -2 := by
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
      have h0 : ¬ (2 : ℤ) ∣ shearN 0 HalfIntSym2Pos.diagOne := by norm_num [shearN_eq]
      have h1 : (2 : ℤ) ∣ shearN 1 HalfIntSym2Pos.diagOne := by norm_num [shearN_eq]
      rw [dite_eq_right h0, dite_eq_left h1, zero_add]
      have hmat : shearDivNMat (by norm_num : 0 < 2) 1 HalfIntSym2Pos.diagOne h1 =
          HalfIntSym2Pos.mk 1 2 2 (by norm_num) := by
        ext <;> norm_num [shearN_eq]
      rw [hmat, h122]
    have hnotm : ¬ (2 ∣ HalfIntSym2Pos.diagOne.m) := by norm_num
    have hnotall : ¬ (2 ∣ HalfIntSym2Pos.diagOne.n ∧ ((2 : ℕ) : ℤ) ∣ HalfIntSym2Pos.diagOne.r ∧
        2 ∣ HalfIntSym2Pos.diagOne.m) := fun h ↦ hnotm h.2.2
    rw [hscale, dite_eq_right hnotm, hsum, dite_eq_right hnotall, hW.2.1, hW.2.2.2.2.2.1]
    norm_num

end IgusaChi10MaassLift

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelIgusaLift

end
