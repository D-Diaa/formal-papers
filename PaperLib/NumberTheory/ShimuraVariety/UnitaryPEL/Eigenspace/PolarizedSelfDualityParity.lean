/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.PolarizedConjugateDuality
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.SeedBigImage
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.BrauerNesbittRigidity
public import Mathlib
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.TraceFormula.MarkedDefiniteSums
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.SemisimpleConjugateDuality

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Symmetric vs. Alternating Conjugate-Self-Dual Polarizations and Even-Rank Symplectic Parity

Canonical textbook theory of symmetric (`Sym²`) versus alternating (`⋀²`) conjugate-self-dual
polarizations on finite-dimensional linear and continuous `ℓ`-adic Galois representations
`r : Gal(Ω/E) →* GL ι (PadicAlgCl ℓ)`, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Symmetric and Alternating Conjugate-Self-Dual Pairing Subspaces**: formalizes
   `IsSymmetricPolarization`, `IsAlternatingPolarization`, and the pairing submodules
   `csdPairingSpace`, `symCsdPairingSpace`, `altCsdPairingSpace`, establishing the canonical
   direct-sum decomposition `csdPairingSpace = symCsdPairingSpace ⊕ altCsdPairingSpace` (`2 ≠ 0`),
   conjugacy and character-twist invariance (`r ⊗ ψ` preserves `J` and its sign), and the odd-rank
   obstruction to alternating polarizations.
2. **Schur Uniqueness, Sign Exclusivity, and Even-Rank Supergroup Sign Transfer**: proves
   `finrank (csdPairingSpace τ χ ρ) = 1` and strict `Sym²` / `⋀²` exclusivity under
   `HasScalarCentralizer`, constructs the standard `2m × 2m` and `2 × 2` symplectic forms
   `stdSymplecticGL` and `stdSymplectic2GL`, and establishes the Bellaïche–Chenevier /
   Clozel–Harris–Taylor universal sign-transfer formula `J_c := J₀ * ρ_ext c` (`J_cᵀ = ε₀ μ(c) J_c`)
   together with even-rank complex-conjugation involution parity laws.
3. **Exterior-Square (`⋀²`) Rank-2 Canonical Pairing and `Gal(Ω/E)` Symplectic Parity**: proves
   the universal `2 × 2` identity `Aᵀ J₂ A = det(A) • J₂`, exterior-square uniqueness and
   non-existence of nondegenerate symmetric polarizations under Schur's lemma, and the Chebotarev
   Frobenius-polynomial theorems for continuous even-rank and `2`-dimensional `PadicAlgCl ℓ`
   Galois representations with `det(r ⊗ χ^k) = χ^{-j}` and conjugate-self-dual Frobenius
   polynomials.

## Main definitions

* `PaperLib.PolarizedSelfDualityParity.detChar`: determinant character `G →* Rˣ` of
  `ρ : G →* GL ι R`.
* `PaperLib.PolarizedSelfDualityParity.IsSymmetricPolarization`,
  `PaperLib.PolarizedSelfDualityParity.IsAlternatingPolarization`: symmetric (`Sym²`) and
  alternating (`⋀²`) conjugate-self-dual polarization predicates.
* `PaperLib.PolarizedSelfDualityParity.csdPairingSpace`,
  `PaperLib.PolarizedSelfDualityParity.symCsdPairingSpace`,
  `PaperLib.PolarizedSelfDualityParity.altCsdPairingSpace`: submodules of invariant, symmetric
  invariant, and alternating invariant bilinear matrix pairings.
* `PaperLib.PolarizedSelfDualityParity.stdSymplecticGL`,
  `PaperLib.PolarizedSelfDualityParity.stdSymplectic2GL`: canonical `2m × 2m` and `2 × 2`
  symplectic pairing matrices.

## Main results

* `PaperLib.PolarizedSelfDualityParity.disjoint_sup_symCsdPairingSpace_altCsdPairingSpace`,
  `PaperLib.PolarizedSelfDualityParity.finrank_csdPairingSpace_eq_sym_add_alt`,
  `PaperLib.PolarizedSelfDualityParity.isSymmetricPolarization_twistRep_iff`,
  `PaperLib.PolarizedSelfDualityParity.isAlternatingPolarization_twistRep_iff`,
  `PaperLib.PolarizedSelfDualityParity.not_isAlternatingPolarization_of_odd_card`,
  `PaperLib.PolarizedSelfDualityParity.isSymmetricPolarization_of_hasScalarCentralizer_odd_card`:
  `Sym² ⊕ ⋀²` decomposition, twist sign invariance, and odd-rank symmetry forcing.
* `PaperLib.PolarizedSelfDualityParity.eq_smul_of_mem_csdPairingSpace_of_hasScalarCentralizer`,
  `PaperLib.PolarizedSelfDualityParity.finrank_csdPairingSpace_eq_one_of_hasScalarCentralizer`,
  `PaperLib.PolarizedSelfDualityParity.polarization_sign_exclusive_alt_of_hasScalarCentralizer`,
  `PaperLib.PolarizedSelfDualityParity.polarization_sign_exclusive_sym_of_hasScalarCentralizer`,
  `PaperLib.PolarizedSelfDualityParity.even_rank_sign_transfer_of_supergroup_extension`,
  `PaperLib.PolarizedSelfDualityParity.even_rank_symplectic_supergroup_involution_laws`:
  Schur polarization uniqueness, sign exclusivity, and supergroup sign transfer.
* `PaperLib.PolarizedSelfDualityParity.transpose_mul_stdSymplectic2_mul`,
  `PaperLib.PolarizedSelfDualityParity.isAlternatingPolarization_self_fin2`,
  `PaperLib.PolarizedSelfDualityParity.not_exists_symPolarization_of_scalarCent_fin2`,
  `PaperLib.PolarizedSelfDualityParity.galRep_even_rank_csd_sign_dichotomy_of_mostFrobenii`,
  `PaperLib.PolarizedSelfDualityParity.galRep_fin2_symplectic_and_csd_of_mostFrobenii`:
  exterior-square rank-2 symplectic uniqueness and Chebotarev Galois representation parity.

## References

* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324** (2009), Chapters 1 and 7, Société Mathématique de France,
  DOI `10.24033/ast.782`.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic
  mod $\ell$ Galois representations*, Publ. Math. Inst. Hautes Études Sci. **108** (2008),
  1–181, DOI `10.1007/s10240-008-0016-1`.
* J.-P. Serre, *Abelian $\ell$-Adic Representations and Elliptic Curves*, W. A. Benjamin, 1968.
-/

public section

noncomputable section

namespace PaperLib.PolarizedSelfDualityParity

open Filter Matrix Module NumberField Submodule Topology
open PaperLib PaperLib.BrauerNesbittRigidity PaperLib.GaloisLatticeReduction
  PaperLib.SeedBigImage PaperLib.SemisimpleConjugateDuality
open scoped BigOperators _root_.Polynomial

/-! ## Section 1: Symmetric vs. Alternating Conjugate-Self-Dual Polarizations & Pairing Spaces -/

section PairingSpaces

variable {R G ι : Type*} [CommRing R] [Group G] [Fintype ι] [DecidableEq ι]

/-- Determinant character `g ↦ det (ρ g)` valued in `Rˣ` for a matrix representation
`ρ : G →* GL ι R`. -/
def detChar (ρ : G →* GL ι R) : G →* Rˣ :=
  (Units.map (Matrix.detMonoidHom : Matrix ι ι R →* R)).comp ρ

/-- Underlying scalar of `detChar ρ g`. -/
@[simp]
lemma detChar_val (ρ : G →* GL ι R) (g : G) :
    (detChar ρ g : R) = (ρ g : Matrix ι ι R).det := by
  simp [detChar]

/-- Determinant character of a character twist `twistRep ψ ρ` equals
`ψ ^ (card ι) * detChar ρ`. -/
lemma detChar_twistRep (ψ : G →* Rˣ) (ρ : G →* GL ι R) :
    detChar (GaloisLatticeReduction.twistRep ψ ρ) = ψ ^ Fintype.card ι * detChar ρ := by
  ext g
  simp only [detChar_val, MonoidHom.mul_apply, MonoidHom.pow_apply, Units.val_mul,
    Units.val_pow_eq_pow_val]
  exact det_twistRep ψ ρ g

/-- Determinant character is invariant under conjugation `conjGLRep P`. -/
@[simp]
lemma detChar_conjGLRep (P : GL ι R) (ρ : G →* GL ι R) :
    detChar (conjGLRep P ρ) = detChar ρ := by
  ext g
  simp only [detChar_val]
  exact det_conjGLRep P ρ g

/-- **Symmetric (`Sym²`) Conjugate-Self-Dual Polarization**: `J ∈ GL ι R` satisfies
`IsConjugateSelfDual τ χ ρ J` and `Jᵀ = J`. -/
def IsSymmetricPolarization (τ : G ≃* G) (χ : G →* Rˣ) (ρ : G →* GL ι R) (J : GL ι R) : Prop :=
  IsConjugateSelfDual τ χ ρ J ∧ (J : Matrix ι ι R)ᵀ = (J : Matrix ι ι R)

/-- Unfolding characterization of `IsSymmetricPolarization`. -/
lemma isSymmetricPolarization_iff (τ : G ≃* G) (χ : G →* Rˣ) (ρ : G →* GL ι R) (J : GL ι R) :
    IsSymmetricPolarization τ χ ρ J ↔
      IsConjugateSelfDual τ χ ρ J ∧ (J : Matrix ι ι R)ᵀ = (J : Matrix ι ι R) := by
  unfold IsSymmetricPolarization
  exact Iff.rfl

/-- **Alternating (`⋀²`) Conjugate-Self-Dual Polarization**: `J ∈ GL ι R` satisfies
`IsConjugateSelfDual τ χ ρ J`, `Jᵀ = -J`, and vanishing diagonal `J i i = 0`. -/
def IsAlternatingPolarization (τ : G ≃* G) (χ : G →* Rˣ) (ρ : G →* GL ι R) (J : GL ι R) : Prop :=
  IsConjugateSelfDual τ χ ρ J ∧ (J : Matrix ι ι R)ᵀ = -(J : Matrix ι ι R) ∧
    ∀ i : ι, (J : Matrix ι ι R) i i = 0

/-- Unfolding characterization of `IsAlternatingPolarization`. -/
lemma isAlternatingPolarization_iff (τ : G ≃* G) (χ : G →* Rˣ) (ρ : G →* GL ι R) (J : GL ι R) :
    IsAlternatingPolarization τ χ ρ J ↔
      IsConjugateSelfDual τ χ ρ J ∧ (J : Matrix ι ι R)ᵀ = -(J : Matrix ι ι R) ∧
        ∀ i : ι, (J : Matrix ι ι R) i i = 0 := by
  unfold IsAlternatingPolarization
  exact Iff.rfl

/-- Over a field `K` of characteristic `≠ 2`, `Jᵀ = -J` automatically implies vanishing diagonal,
so `IsAlternatingPolarization` is equivalent to `IsConjugateSelfDual ∧ Jᵀ = -J`. -/
lemma isAlternatingPolarization_iff_of_two_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (τ : G ≃* G) (χ : G →* Kˣ) (ρ : G →* GL ι K) (J : GL ι K) :
    IsAlternatingPolarization τ χ ρ J ↔
      IsConjugateSelfDual τ χ ρ J ∧ (J : Matrix ι ι K)ᵀ = -(J : Matrix ι ι K) := by
  rw [isAlternatingPolarization_iff]
  refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨hcsd, halt⟩ ↦ ⟨hcsd, halt, fun i ↦ ?_⟩⟩
  have hdiag : (J : Matrix ι ι K) i i = -(J : Matrix ι ι K) i i := by
    have hij := congrFun (congrFun halt i) i
    simpa [Matrix.transpose_apply] using hij
  have h20 : (2 : K) * (J : Matrix ι ι K) i i = 0 := by linear_combination hdiag
  exact (mul_eq_zero.mp h20).resolve_left h2

/-- The `R`-submodule of all (possibly degenerate) `(τ, χ)`-conjugate-self-dual bilinear pairing
matrices `B : Matrix ι ι R` satisfying `(ρ g)ᵀ * B * ρ (τ g) = χ g • B` for all `g : G`. -/
def csdPairingSpace (τ : G ≃* G) (χ : G →* Rˣ) (ρ : G →* GL ι R) :
    Submodule R (Matrix ι ι R) where
  carrier := { B : Matrix ι ι R | ∀ g : G,
    (ρ g : Matrix ι ι R)ᵀ * B * (ρ (τ g) : Matrix ι ι R) = (χ g : R) • B }
  add_mem' {B₁ B₂} h₁ h₂ g := by
    rw [Matrix.mul_add, Matrix.add_mul, h₁ g, h₂ g, smul_add]
  zero_mem' g := by simp
  smul_mem' c {B} hB g := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hB g, smul_comm]

/-- Membership criterion for `csdPairingSpace`. -/
@[simp]
lemma mem_csdPairingSpace_iff (τ : G ≃* G) (χ : G →* Rˣ) (ρ : G →* GL ι R) (B : Matrix ι ι R) :
    B ∈ csdPairingSpace τ χ ρ ↔
      ∀ g : G, (ρ g : Matrix ι ι R)ᵀ * B * (ρ (τ g) : Matrix ι ι R) = (χ g : R) • B :=
  Iff.rfl

/-- An invertible matrix `J : GL ι R` satisfies `IsConjugateSelfDual τ χ ρ J` iff its underlying
matrix lies in `csdPairingSpace τ χ ρ`. -/
lemma isConjugateSelfDual_iff_mem_csdPairingSpace (τ : G ≃* G) (χ : G →* Rˣ) (ρ : G →* GL ι R)
    (J : GL ι R) :
    IsConjugateSelfDual τ χ ρ J ↔ (J : Matrix ι ι R) ∈ csdPairingSpace τ χ ρ :=
  isConjugateSelfDual_iff_pairing τ χ ρ J

/-- The `R`-submodule of symmetric (`Sym²`) conjugate-self-dual bilinear pairings `Bᵀ = B`. -/
def symCsdPairingSpace (τ : G ≃* G) (χ : G →* Rˣ) (ρ : G →* GL ι R) :
    Submodule R (Matrix ι ι R) where
  carrier := { B : Matrix ι ι R | B ∈ csdPairingSpace τ χ ρ ∧ Bᵀ = B }
  add_mem' {B₁ B₂} h₁ h₂ := ⟨(csdPairingSpace τ χ ρ).add_mem h₁.1 h₂.1, by
    rw [Matrix.transpose_add, h₁.2, h₂.2]⟩
  zero_mem' := ⟨(csdPairingSpace τ χ ρ).zero_mem, Matrix.transpose_zero⟩
  smul_mem' c {B} hB := ⟨(csdPairingSpace τ χ ρ).smul_mem c hB.1, by
    rw [Matrix.transpose_smul, hB.2]⟩

/-- Membership criterion for `symCsdPairingSpace`. -/
@[simp]
lemma mem_symCsdPairingSpace_iff (τ : G ≃* G) (χ : G →* Rˣ) (ρ : G →* GL ι R)
    (B : Matrix ι ι R) :
    B ∈ symCsdPairingSpace τ χ ρ ↔ B ∈ csdPairingSpace τ χ ρ ∧ Bᵀ = B :=
  Iff.rfl

/-- The `R`-submodule of skew-symmetric / alternating (`⋀²`) conjugate-self-dual bilinear pairings
`Bᵀ = -B`. -/
def altCsdPairingSpace (τ : G ≃* G) (χ : G →* Rˣ) (ρ : G →* GL ι R) :
    Submodule R (Matrix ι ι R) where
  carrier := { B : Matrix ι ι R | B ∈ csdPairingSpace τ χ ρ ∧ Bᵀ = -B }
  add_mem' {B₁ B₂} h₁ h₂ := ⟨(csdPairingSpace τ χ ρ).add_mem h₁.1 h₂.1, by
    rw [Matrix.transpose_add, h₁.2, h₂.2, neg_add]⟩
  zero_mem' := ⟨(csdPairingSpace τ χ ρ).zero_mem, by simp⟩
  smul_mem' c {B} hB := ⟨(csdPairingSpace τ χ ρ).smul_mem c hB.1, by
    rw [Matrix.transpose_smul, hB.2, smul_neg]⟩

/-- Membership criterion for `altCsdPairingSpace`. -/
@[simp]
lemma mem_altCsdPairingSpace_iff (τ : G ≃* G) (χ : G →* Rˣ) (ρ : G →* GL ι R)
    (B : Matrix ι ι R) :
    B ∈ altCsdPairingSpace τ χ ρ ↔ B ∈ csdPairingSpace τ χ ρ ∧ Bᵀ = -B :=
  Iff.rfl

/-- When `τ` is involutive (`τ (τ g) = g`) and `χ` is `τ`-invariant (`χ (τ g) = χ g`), matrix
transpose preserves `csdPairingSpace τ χ ρ`. -/
lemma transpose_mem_csdPairingSpace {τ : G ≃* G} (hτ : ∀ g : G, τ (τ g) = g)
    {χ : G →* Rˣ} (hχ : ∀ g : G, χ (τ g) = χ g) {ρ : G →* GL ι R} {B : Matrix ι ι R}
    (hB : B ∈ csdPairingSpace τ χ ρ) :
    Bᵀ ∈ csdPairingSpace τ χ ρ := by
  intro g
  have h1 := congrArg Matrix.transpose (hB (τ g))
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_smul, hτ g, hχ g] at h1
  simpa [Matrix.mul_assoc] using h1

/-- **Canonical `Sym² ⊕ ⋀²` Direct-Sum Splitting of Conjugate-Self-Dual Pairings**: over any field
`K` with `2 ≠ 0`, when `τ` is involutive and `χ` is `τ`-invariant, `symCsdPairingSpace τ χ ρ` and
`altCsdPairingSpace τ χ ρ` are disjoint and span `csdPairingSpace τ χ ρ`. -/
theorem disjoint_sup_symCsdPairingSpace_altCsdPairingSpace {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {τ : G ≃* G} (hτ : ∀ g : G, τ (τ g) = g) {χ : G →* Kˣ} (hχ : ∀ g : G, χ (τ g) = χ g)
    (ρ : G →* GL ι K) :
    Disjoint (symCsdPairingSpace τ χ ρ) (altCsdPairingSpace τ χ ρ) ∧
      symCsdPairingSpace τ χ ρ ⊔ altCsdPairingSpace τ χ ρ = csdPairingSpace τ χ ρ := by
  refine ⟨?_, le_antisymm (sup_le (fun _ h ↦ h.1) (fun _ h ↦ h.1)) fun B hB ↦ ?_⟩
  · rw [disjoint_iff, eq_bot_iff]
    rintro B ⟨hS, hA⟩
    rw [Submodule.mem_bot]
    have h1 : B = -B := hS.2.symm.trans hA.2
    have h2B : (2 : K) • B = 0 := by
      calc (2 : K) • B = B + B := two_smul K B
        _ = -B + B := by nth_rw 1 [h1]
        _ = 0 := neg_add_cancel B
    exact (smul_eq_zero.mp h2B).resolve_left h2
  · have hBT : Bᵀ ∈ csdPairingSpace τ χ ρ := transpose_mem_csdPairingSpace hτ hχ hB
    let Bs : Matrix ι ι K := (2 : K)⁻¹ • (B + Bᵀ)
    let Ba : Matrix ι ι K := (2 : K)⁻¹ • (B - Bᵀ)
    have hBs : Bs ∈ symCsdPairingSpace τ χ ρ :=
      ⟨(csdPairingSpace τ χ ρ).smul_mem _ ((csdPairingSpace τ χ ρ).add_mem hB hBT), by
        simp [Bs, Matrix.transpose_add, add_comm]⟩
    have hBa : Ba ∈ altCsdPairingSpace τ χ ρ :=
      ⟨(csdPairingSpace τ χ ρ).smul_mem _ ((csdPairingSpace τ χ ρ).sub_mem hB hBT), by
        simp [Ba, Matrix.transpose_sub, ← smul_neg]⟩
    have hsum : Bs + Ba = B := by
      simp only [Bs, Ba, ← smul_add, add_add_sub_cancel, ← two_smul K B, smul_smul,
        inv_mul_cancel₀ h2, one_smul]
    rw [← hsum]
    exact Submodule.add_mem_sup hBs hBa

/-- Exact dimension splitting `dim csdPairingSpace = dim Sym² + dim ⋀²` (`char ≠ 2`). -/
theorem finrank_csdPairingSpace_eq_sym_add_alt {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {τ : G ≃* G} (hτ : ∀ g : G, τ (τ g) = g) {χ : G →* Kˣ} (hχ : ∀ g : G, χ (τ g) = χ g)
    (ρ : G →* GL ι K) :
    Module.finrank K (csdPairingSpace τ χ ρ) =
      Module.finrank K (symCsdPairingSpace τ χ ρ) +
        Module.finrank K (altCsdPairingSpace τ χ ρ) := by
  obtain ⟨hdisj, hsup⟩ := disjoint_sup_symCsdPairingSpace_altCsdPairingSpace h2 hτ hχ ρ
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (symCsdPairingSpace τ χ ρ) (altCsdPairingSpace τ χ ρ)
  rw [hsup, hdisj.eq_bot, finrank_bot, add_zero] at h
  exact h

/-- Conjugation by `P : GL ι R` gives an `R`-linear equivalence
`csdPairingSpace τ χ ρ ≃ₗ[R] csdPairingSpace τ χ (conjGLRep P ρ)` via `B ↦ (P⁻¹)ᵀ B P⁻¹`. -/
def csdPairingSpaceEquivConjGLRep (τ : G ≃* G) (χ : G →* Rˣ) (ρ : G →* GL ι R) (P : GL ι R) :
    csdPairingSpace τ χ ρ ≃ₗ[R] csdPairingSpace τ χ (conjGLRep P ρ) where
  toFun B :=
    ⟨((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ * B.1 * ((P⁻¹ : GL ι R) : Matrix ι ι R), fun g ↦ by
      have hP : (P : Matrix ι ι R)ᵀ * ((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
      have hB := B.2 g
      simp only [conjGLRep_apply, Units.val_mul, Matrix.transpose_mul]
      calc ((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ * ((ρ g : Matrix ι ι R)ᵀ * (P : Matrix ι ι R)ᵀ) *
            (((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ * B.1 * ((P⁻¹ : GL ι R) : Matrix ι ι R)) *
            ((P : Matrix ι ι R) * (ρ (τ g) : Matrix ι ι R) * ((P⁻¹ : GL ι R) : Matrix ι ι R))
          = ((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ * (ρ g : Matrix ι ι R)ᵀ *
            ((P : Matrix ι ι R)ᵀ * ((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ) * B.1 *
            (((P⁻¹ : GL ι R) : Matrix ι ι R) * (P : Matrix ι ι R)) *
            (ρ (τ g) : Matrix ι ι R) * ((P⁻¹ : GL ι R) : Matrix ι ι R) := by
              simp [Matrix.mul_assoc]
        _ = ((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ *
            ((ρ g : Matrix ι ι R)ᵀ * B.1 * (ρ (τ g) : Matrix ι ι R)) *
            ((P⁻¹ : GL ι R) : Matrix ι ι R) := by
              rw [hP, Units.inv_mul, Matrix.mul_one, Matrix.mul_one]
              simp [Matrix.mul_assoc]
        _ = (χ g : R) •
            (((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ * B.1 * ((P⁻¹ : GL ι R) : Matrix ι ι R)) := by
              rw [hB, Matrix.mul_smul, Matrix.smul_mul]⟩
  invFun B :=
    ⟨(P : Matrix ι ι R)ᵀ * B.1 * (P : Matrix ι ι R), fun g ↦ by
      have hB := B.2 g
      simp only [conjGLRep_apply, Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc] at hB
      have h1 := congrArg (fun M ↦ (P : Matrix ι ι R)ᵀ * M * (P : Matrix ι ι R)) hB
      simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul] at h1
      have hL : (P : Matrix ι ι R)ᵀ * ((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
      rw [← Matrix.mul_assoc (P : Matrix ι ι R)ᵀ, hL, Matrix.one_mul] at h1
      have hR : ((P⁻¹ : GL ι R) : Matrix ι ι R) * (P : Matrix ι ι R) = 1 := Units.inv_mul P
      have h1' : (ρ g : Matrix ι ι R)ᵀ * ((P : Matrix ι ι R)ᵀ * B.1 * (P : Matrix ι ι R)) *
          (ρ (τ g) : Matrix ι ι R) =
          (χ g : R) • ((P : Matrix ι ι R)ᵀ * B.1 * (P : Matrix ι ι R)) := by
        simpa only [Matrix.mul_assoc, hR, Matrix.mul_one] using h1
      exact h1'⟩
  map_add' B₁ B₂ := Subtype.ext <| by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c B := Subtype.ext <| by simp
  left_inv B := Subtype.ext <| by
    have hL : (P : Matrix ι ι R)ᵀ * ((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
    calc (P : Matrix ι ι R)ᵀ *
          (((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ * B.1 * ((P⁻¹ : GL ι R) : Matrix ι ι R)) *
          (P : Matrix ι ι R)
        = ((P : Matrix ι ι R)ᵀ * ((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ) * B.1 *
          (((P⁻¹ : GL ι R) : Matrix ι ι R) * (P : Matrix ι ι R)) := by simp [Matrix.mul_assoc]
      _ = B.1 := by rw [hL, Units.inv_mul, Matrix.one_mul, Matrix.mul_one]
  right_inv B := Subtype.ext <| by
    have hL : ((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ * (P : Matrix ι ι R)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
    calc ((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ *
          ((P : Matrix ι ι R)ᵀ * B.1 * (P : Matrix ι ι R)) *
          ((P⁻¹ : GL ι R) : Matrix ι ι R)
        = (((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ * (P : Matrix ι ι R)ᵀ) * B.1 *
          ((P : Matrix ι ι R) * ((P⁻¹ : GL ι R) : Matrix ι ι R)) := by simp [Matrix.mul_assoc]
      _ = B.1 := by rw [hL, Units.mul_inv, Matrix.one_mul, Matrix.mul_one]

/-- Conjugation by `P : GL ι R` preserves symmetric polarizations. -/
theorem isSymmetricPolarization_conjGLRep {τ : G ≃* G} {χ : G →* Rˣ} {ρ : G →* GL ι R}
    {J : GL ι R} (P : GL ι R) (hsym : IsSymmetricPolarization τ χ ρ J) :
    IsSymmetricPolarization τ χ (conjGLRep P ρ)
      (SemisimpleConjugateDuality.transposeGL P⁻¹ * J * P⁻¹) := by
  rw [isSymmetricPolarization_iff] at hsym ⊢
  have hval : ((SemisimpleConjugateDuality.transposeGL P⁻¹ * J * P⁻¹ : GL ι R) :
      Matrix ι ι R) =
      ((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ * (J : Matrix ι ι R) * ((P⁻¹ : GL ι R) : Matrix ι ι R) := by
    rw [Units.val_mul, Units.val_mul, SemisimpleConjugateDuality.transposeGL_val]
  refine ⟨?_, ?_⟩
  · rw [isConjugateSelfDual_iff_mem_csdPairingSpace, hval]
    exact (csdPairingSpaceEquivConjGLRep τ χ ρ P
      ⟨J, (isConjugateSelfDual_iff_mem_csdPairingSpace τ χ ρ J).mp hsym.1⟩).2
  · rw [hval]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hsym.2, Matrix.mul_assoc]

/-- Conjugation by `P : GL ι R` preserves alternating polarizations. -/
theorem isAlternatingPolarization_conjGLRep {τ : G ≃* G} {χ : G →* Rˣ} {ρ : G →* GL ι R}
    {J : GL ι R} (P : GL ι R) (halt : IsAlternatingPolarization τ χ ρ J) :
    IsAlternatingPolarization τ χ (conjGLRep P ρ)
      (SemisimpleConjugateDuality.transposeGL P⁻¹ * J * P⁻¹) := by
  rw [isAlternatingPolarization_iff] at halt ⊢
  have hJT : (J : Matrix ι ι R)ᵀ = -(J : Matrix ι ι R) := halt.2.1
  have hval : ((SemisimpleConjugateDuality.transposeGL P⁻¹ * J * P⁻¹ : GL ι R) :
      Matrix ι ι R) =
      ((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ * (J : Matrix ι ι R) * ((P⁻¹ : GL ι R) : Matrix ι ι R) := by
    rw [Units.val_mul, Units.val_mul, SemisimpleConjugateDuality.transposeGL_val]
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · rw [isConjugateSelfDual_iff_mem_csdPairingSpace, hval]
    exact (csdPairingSpaceEquivConjGLRep τ χ ρ P
      ⟨J, (isConjugateSelfDual_iff_mem_csdPairingSpace τ χ ρ J).mp halt.1⟩).2
  · rw [hval]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hJT, Matrix.mul_assoc,
      Matrix.neg_mul, Matrix.mul_neg]
  · rw [hval]
    let v : ι → R := fun j ↦ ((P⁻¹ : GL ι R) : Matrix ι ι R) j i
    have hval_ii : ((((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ * (J : Matrix ι ι R) *
        ((P⁻¹ : GL ι R) : Matrix ι ι R)) i i) =
        ∑ a : ι, ∑ b : ι, v a * (J : Matrix ι ι R) a b * v b := by
      simp only [v, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    rw [hval_ii]
    have hskew : ∀ a b : ι, (J : Matrix ι ι R) b a = -(J : Matrix ι ι R) a b := fun a b ↦ by
      have h := congrFun (congrFun hJT a) b
      simpa [Matrix.transpose_apply] using h
    have hpair : ∀ s : Finset (ι × ι),
        (∀ p ∈ s, (p.2, p.1) ∈ s) →
        ∑ p ∈ s, v p.1 * (J : Matrix ι ι R) p.1 p.2 * v p.2 = 0 := by
      intro s hs
      induction s using Finset.strongInduction with
      | H s ih =>
        by_cases hemp : s = ∅
        · simp [hemp]
        · obtain ⟨⟨a, b⟩, hab⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          by_cases heq : a = b
          · subst heq
            let s' := s.erase (a, a)
            have hs' : ∀ p ∈ s', (p.2, p.1) ∈ s' := fun p hp ↦ by
              rw [Finset.mem_erase] at hp ⊢
              refine ⟨fun h ↦ hp.1 ?_, hs p hp.2⟩
              rcases p with ⟨x, y⟩
              exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
            rw [← Finset.add_sum_erase s _ hab, halt.2.2 a, mul_zero, zero_mul, zero_add]
            exact ih s' (Finset.erase_ssubset hab) hs'
          · have hba : (b, a) ∈ s := hs (a, b) hab
            have hne : (b, a) ≠ (a, b) := fun h ↦ heq (congrArg Prod.fst h).symm
            let s₁ := s.erase (a, b)
            have hba₁ : (b, a) ∈ s₁ := Finset.mem_erase.mpr ⟨hne, hba⟩
            let s₂ := s₁.erase (b, a)
            have hs₂ : ∀ p ∈ s₂, (p.2, p.1) ∈ s₂ := fun p hp ↦ by
              rw [Finset.mem_erase, Finset.mem_erase] at hp ⊢
              refine ⟨fun h ↦ hp.2.1 ?_, fun h ↦ hp.1 ?_, hs p hp.2.2⟩
              · rcases p with ⟨x, y⟩
                exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
              · rcases p with ⟨x, y⟩
                exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
            have hsub : s₂ ⊂ s := (Finset.erase_ssubset hba₁).trans (Finset.erase_ssubset hab)
            rw [← Finset.add_sum_erase s _ hab, ← Finset.add_sum_erase s₁ _ hba₁,
              ih s₂ hsub hs₂, add_zero, hskew a b]
            ring
    have hprod : ∑ a : ι, ∑ b : ι, v a * (J : Matrix ι ι R) a b * v b =
        ∑ p ∈ (Finset.univ : Finset (ι × ι)), v p.1 * (J : Matrix ι ι R) p.1 p.2 * v p.2 :=
      (Fintype.sum_prod_type (fun p : ι × ι ↦ v p.1 * (J : Matrix ι ι R) p.1 p.2 * v p.2)).symm
    rw [hprod]
    exact hpair Finset.univ fun _ _ ↦ Finset.mem_univ _

/-- **Twist Invariance of Conjugate-Self-Dual Pairings**: twisting `ρ` by any character
`ψ : G →* Rˣ` preserves `IsConjugateSelfDual` with the exact same pairing matrix `J`, shifting
the multiplier character to `χ * ψ * (ψ.comp τ)`. -/
theorem isConjugateSelfDual_twistRep_iff (τ : G ≃* G) (χ ψ : G →* Rˣ) (ρ : G →* GL ι R)
    (J : GL ι R) :
    IsConjugateSelfDual τ (χ * ψ * ψ.comp τ.toMonoidHom)
        (GaloisLatticeReduction.twistRep ψ ρ) J ↔
      IsConjugateSelfDual τ χ ρ J := by
  rw [isConjugateSelfDual_iff_pairing, isConjugateSelfDual_iff_pairing]
  refine forall_congr' fun g ↦ ?_
  simp only [twistRep_val, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    MonoidHom.mul_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Units.val_mul]
  let u : Rˣ := ψ g * ψ (τ g)
  have hlhs : (ψ (τ g) : R) * (ψ g : R) = (u : R) := by
    simp only [u, Units.val_mul]
    ring
  have hrhs : (χ g : R) * (ψ g : R) * (ψ (τ g) : R) = (u : R) * (χ g : R) := by
    simp only [u, Units.val_mul]
    ring
  rw [hlhs, hrhs, ← smul_smul]
  constructor
  · intro h
    have h' := congrArg (((u⁻¹ : Rˣ) : R) • ·) h
    simpa [smul_smul] using h'
  · intro h
    rw [h]

/-- Twisting `ρ` by any character `ψ` preserves symmetric polarizations with identical pairing
`J`. -/
theorem isSymmetricPolarization_twistRep_iff (τ : G ≃* G) (χ ψ : G →* Rˣ) (ρ : G →* GL ι R)
    (J : GL ι R) :
    IsSymmetricPolarization τ (χ * ψ * ψ.comp τ.toMonoidHom)
        (GaloisLatticeReduction.twistRep ψ ρ) J ↔
      IsSymmetricPolarization τ χ ρ J := by
  rw [isSymmetricPolarization_iff, isSymmetricPolarization_iff]
  exact and_congr_left' (isConjugateSelfDual_twistRep_iff τ χ ψ ρ J)

/-- Twisting `ρ` by any character `ψ` preserves alternating polarizations with identical pairing
`J`. -/
theorem isAlternatingPolarization_twistRep_iff (τ : G ≃* G) (χ ψ : G →* Rˣ) (ρ : G →* GL ι R)
    (J : GL ι R) :
    IsAlternatingPolarization τ (χ * ψ * ψ.comp τ.toMonoidHom)
        (GaloisLatticeReduction.twistRep ψ ρ) J ↔
      IsAlternatingPolarization τ χ ρ J := by
  rw [isAlternatingPolarization_iff, isAlternatingPolarization_iff]
  exact and_congr_left' (isConjugateSelfDual_twistRep_iff τ χ ψ ρ J)

/-- **Odd-Rank Obstruction to Alternating Polarizations**: over a field `K` (`2 ≠ 0`), no
odd-dimensional matrix representation admits a nondegenerate alternating polarization. -/
theorem not_isAlternatingPolarization_of_odd_card {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (hodd : Odd (Fintype.card ι)) (τ : G ≃* G) (χ : G →* Kˣ) (ρ : G →* GL ι K) (J : GL ι K) :
    ¬ IsAlternatingPolarization τ χ ρ J := by
  intro halt
  rw [isAlternatingPolarization_iff] at halt
  have hdet : (J : Matrix ι ι K).det = -(J : Matrix ι ι K).det := by
    have h1 := congrArg Matrix.det halt.2.1
    rw [Matrix.det_transpose, Matrix.det_neg, hodd.neg_one_pow, neg_one_mul] at h1
    exact h1
  have h2det : (2 : K) * (J : Matrix ι ι K).det = 0 := by linear_combination hdet
  have hdet0 : (J : Matrix ι ι K).det = 0 := (mul_eq_zero.mp h2det).resolve_left h2
  exact ((Matrix.isUnit_iff_isUnit_det _).mp J.isUnit).ne_zero hdet0

end PairingSpaces

/-! ## Section 2: Schur Uniqueness, Sign Exclusivity, and Even-Rank Supergroup Sign Transfer -/

section SchurUniquenessAndEvenRank

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

/-- **Schur Scalar Uniqueness for Conjugate-Self-Dual Pairings**: over any field `K`, if `ρ` has
scalar centralizer (`HasScalarCentralizer ρ`) and admits a nondegenerate pairing `J₀`, then every
matrix in `csdPairingSpace τ χ ρ` is a scalar multiple of `J₀`. -/
theorem eq_smul_of_mem_csdPairingSpace_of_hasScalarCentralizer {K : Type*} [Field K]
    {τ : G ≃* G} {χ : G →* Kˣ} {ρ : G →* GL ι K} (hschur : HasScalarCentralizer ρ)
    {J₀ : GL ι K} (hcsd : IsConjugateSelfDual τ χ ρ J₀)
    {B : Matrix ι ι K} (hB : B ∈ csdPairingSpace τ χ ρ) :
    ∃ c : K, B = c • (J₀ : Matrix ι ι K) := by
  let A : Matrix ι ι K := ((J₀⁻¹ : GL ι K) : Matrix ι ι K) * B
  have hA_comm : ∀ g : G, A * (ρ g : Matrix ι ι K) = (ρ g : Matrix ι ι K) * A := by
    intro g
    let h : G := τ.symm g
    have hτh : τ h = g := τ.apply_symm_apply g
    have hB' := hB h
    have hJ' := (isConjugateSelfDual_iff_pairing τ χ ρ J₀).mp hcsd h
    rw [hτh] at hB' hJ'
    have hinvT : (ρ h⁻¹ : Matrix ι ι K)ᵀ * (ρ h : Matrix ι ι K)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
        Units.val_one, Matrix.transpose_one]
    have hJ_int : (J₀ : Matrix ι ι K) * (ρ g : Matrix ι ι K) =
        (χ h : K) • ((ρ h⁻¹ : Matrix ι ι K)ᵀ * (J₀ : Matrix ι ι K)) := by
      have h1 := congrArg ((ρ h⁻¹ : Matrix ι ι K)ᵀ * ·) hJ'
      rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, hinvT, Matrix.one_mul, Matrix.mul_smul] at h1
    have hB_int : B * (ρ g : Matrix ι ι K) =
        (χ h : K) • ((ρ h⁻¹ : Matrix ι ι K)ᵀ * B) := by
      have h1 := congrArg ((ρ h⁻¹ : Matrix ι ι K)ᵀ * ·) hB'
      rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, hinvT, Matrix.one_mul, Matrix.mul_smul] at h1
    have hJinv : (J₀ : Matrix ι ι K) * ((ρ g : Matrix ι ι K) * A) =
        (J₀ : Matrix ι ι K) * (A * (ρ g : Matrix ι ι K)) := by
      calc (J₀ : Matrix ι ι K) * ((ρ g : Matrix ι ι K) * A)
          = ((J₀ : Matrix ι ι K) * (ρ g : Matrix ι ι K)) * A := by rw [Matrix.mul_assoc]
        _ = (χ h : K) • ((ρ h⁻¹ : Matrix ι ι K)ᵀ * ((J₀ : Matrix ι ι K) * A)) := by
            rw [hJ_int, Matrix.smul_mul, Matrix.mul_assoc]
        _ = (χ h : K) • ((ρ h⁻¹ : Matrix ι ι K)ᵀ * B) := by
            simp [A]
        _ = B * (ρ g : Matrix ι ι K) := hB_int.symm
        _ = (J₀ : Matrix ι ι K) * (A * (ρ g : Matrix ι ι K)) := by
            simp [A, Matrix.mul_assoc]
    have hcancel := congrArg (((J₀⁻¹ : GL ι K) : Matrix ι ι K) * ·) hJinv
    simpa [Matrix.mul_assoc] using hcancel.symm
  obtain ⟨c, hc⟩ := hschur A hA_comm
  refine ⟨c, ?_⟩
  have h1 := congrArg ((J₀ : Matrix ι ι K) * ·) hc
  simpa [A, Matrix.mul_assoc] using h1

/-- **Schur Sign Dichotomy under `HasScalarCentralizer`**: over any field `K` (`Nonempty ι`),
if `τ` is involutive, `χ` is `τ`-invariant, `HasScalarCentralizer ρ`, and
`IsConjugateSelfDual τ χ ρ J`, then `Jᵀ = J` or `Jᵀ = -J`. -/
theorem transpose_eq_pm_of_hasScalarCentralizer {K : Type*} [Field K] [Nonempty ι]
    {τ : G ≃* G} (hτ : ∀ g : G, τ (τ g) = g)
    {χ : G →* Kˣ} (hχ : ∀ g : G, χ (τ g) = χ g)
    {ρ : G →* GL ι K} (hschur : HasScalarCentralizer ρ)
    {J : GL ι K} (hcsd : IsConjugateSelfDual τ χ ρ J) :
    (J : Matrix ι ι K)ᵀ = (J : Matrix ι ι K) ∨
      (J : Matrix ι ι K)ᵀ = -(J : Matrix ι ι K) := by
  have hJT_mem : (J : Matrix ι ι K)ᵀ ∈ csdPairingSpace τ χ ρ :=
    transpose_mem_csdPairingSpace hτ hχ
      ((isConjugateSelfDual_iff_mem_csdPairingSpace τ χ ρ J).mp hcsd)
  obtain ⟨ε, hε⟩ := eq_smul_of_mem_csdPairingSpace_of_hasScalarCentralizer hschur hcsd hJT_mem
  have hJ_ne : (J : Matrix ι ι K) ≠ 0 := by
    intro h0
    have hdet0 : (J : Matrix ι ι K).det = 0 := by rw [h0, Matrix.det_zero]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp J.isUnit).ne_zero hdet0
  have hε2 : ε * ε = 1 := by
    have hJJ := congrArg Matrix.transpose hε
    rw [Matrix.transpose_transpose, Matrix.transpose_smul, hε, smul_smul] at hJJ
    have hsub : (ε * ε - 1) • (J : Matrix ι ι K) = 0 := by
      rw [sub_smul, one_smul, ← hJJ, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hJ_ne)
  have hfac : (ε - 1) * (ε + 1) = 0 := by linear_combination hε2
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left
    rw [hε, sub_eq_zero.mp h1, one_smul]
  · right
    rw [hε, eq_neg_of_add_eq_zero_left h2, neg_one_smul]

/-- **Odd-Rank Symmetry Forcing**: over any field `K` (`2 ≠ 0`), every conjugate-self-dual pairing
on an odd-dimensional representation with scalar centralizer is symmetric. -/
theorem isSymmetricPolarization_of_hasScalarCentralizer_odd_card {K : Type*} [Field K]
    [Nonempty ι] (h2 : (2 : K) ≠ 0) (hodd : Odd (Fintype.card ι)) {τ : G ≃* G}
    (hτ : ∀ g : G, τ (τ g) = g) {χ : G →* Kˣ} (hχ : ∀ g : G, χ (τ g) = χ g)
    {ρ : G →* GL ι K} (hschur : HasScalarCentralizer ρ) {J : GL ι K}
    (hcsd : IsConjugateSelfDual τ χ ρ J) :
    IsSymmetricPolarization τ χ ρ J := by
  rcases transpose_eq_pm_of_hasScalarCentralizer hτ hχ hschur hcsd with hsym | halt
  · exact (isSymmetricPolarization_iff τ χ ρ J).mpr ⟨hcsd, hsym⟩
  · exact absurd ((isAlternatingPolarization_iff_of_two_ne_zero h2 τ χ ρ J).mpr ⟨hcsd, halt⟩)
      (not_isAlternatingPolarization_of_odd_card h2 hodd τ χ ρ J)

/-- Under `HasScalarCentralizer ρ` and `Nonempty ι`, the existence of a nondegenerate pairing `J₀`
forces `dim (csdPairingSpace τ χ ρ) = 1`. -/
theorem finrank_csdPairingSpace_eq_one_of_hasScalarCentralizer {K : Type*} [Field K] [Nonempty ι]
    {τ : G ≃* G} {χ : G →* Kˣ} {ρ : G →* GL ι K} (hschur : HasScalarCentralizer ρ)
    {J₀ : GL ι K} (hcsd : IsConjugateSelfDual τ χ ρ J₀) :
    Module.finrank K (csdPairingSpace τ χ ρ) = 1 := by
  have hJ₀_mem : (J₀ : Matrix ι ι K) ∈ csdPairingSpace τ χ ρ :=
    (isConjugateSelfDual_iff_mem_csdPairingSpace τ χ ρ J₀).mp hcsd
  have hJ₀_ne : (J₀ : Matrix ι ι K) ≠ 0 := by
    intro h0
    have hdet0 : (J₀ : Matrix ι ι K).det = 0 := by rw [h0, Matrix.det_zero]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp J₀.isUnit).ne_zero hdet0
  have hspan : csdPairingSpace τ χ ρ = K ∙ (J₀ : Matrix ι ι K) := by
    refine le_antisymm (fun B hB ↦ ?_) (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hJ₀_mem)
    obtain ⟨c, rfl⟩ := eq_smul_of_mem_csdPairingSpace_of_hasScalarCentralizer hschur hcsd hB
    exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
  rw [hspan, finrank_span_singleton hJ₀_ne]

/-- **Alternating Sign Exclusivity under Schur's Lemma**: if `HasScalarCentralizer ρ`, `2 ≠ 0`,
`Nonempty ι`, and `ρ` admits an alternating polarization `J₀`, then:
1. `symCsdPairingSpace τ χ ρ = ⊥` (every symmetric invariant pairing vanishes),
2. `altCsdPairingSpace τ χ ρ = csdPairingSpace τ χ ρ`,
3. `ρ` admits **no** nondegenerate symmetric polarization, and
4. every nondegenerate conjugate-self-dual pairing `J` for `(τ, χ, ρ)` is alternating. -/
theorem polarization_sign_exclusive_alt_of_hasScalarCentralizer {K : Type*} [Field K]
    [Nonempty ι] (h2 : (2 : K) ≠ 0) {τ : G ≃* G} {χ : G →* Kˣ} {ρ : G →* GL ι K}
    (hschur : HasScalarCentralizer ρ) {J₀ : GL ι K}
    (halt : IsAlternatingPolarization τ χ ρ J₀) :
    symCsdPairingSpace τ χ ρ = ⊥ ∧
      altCsdPairingSpace τ χ ρ = csdPairingSpace τ χ ρ ∧
      (¬ ∃ J : GL ι K, IsSymmetricPolarization τ χ ρ J) ∧
      ∀ J : GL ι K, IsConjugateSelfDual τ χ ρ J → IsAlternatingPolarization τ χ ρ J := by
  rw [isAlternatingPolarization_iff] at halt
  have hJ₀_ne : (J₀ : Matrix ι ι K) ≠ 0 := by
    intro h0
    have hdet0 : (J₀ : Matrix ι ι K).det = 0 := by rw [h0, Matrix.det_zero]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp J₀.isUnit).ne_zero hdet0
  have hJ₀T : (J₀ : Matrix ι ι K)ᵀ = -(J₀ : Matrix ι ι K) := halt.2.1
  have hsym_bot : symCsdPairingSpace τ χ ρ = ⊥ := by
    rw [eq_bot_iff]
    intro B hB
    rw [Submodule.mem_bot]
    obtain ⟨c, rfl⟩ := eq_smul_of_mem_csdPairingSpace_of_hasScalarCentralizer hschur halt.1 hB.1
    have hT : c • (-(J₀ : Matrix ι ι K)) = c • (J₀ : Matrix ι ι K) := by
      have := hB.2
      rwa [Matrix.transpose_smul, hJ₀T] at this
    have h2c : ((2 : K) * c) • (J₀ : Matrix ι ι K) = 0 := by
      calc ((2 : K) * c) • (J₀ : Matrix ι ι K)
          = c • (J₀ : Matrix ι ι K) + c • (J₀ : Matrix ι ι K) := by rw [two_mul, add_smul]
        _ = c • (-(J₀ : Matrix ι ι K)) + c • (J₀ : Matrix ι ι K) := by rw [hT]
        _ = 0 := by rw [smul_neg, neg_add_cancel]
    have hc0 : c = 0 :=
      (mul_eq_zero.mp ((smul_eq_zero.mp h2c).resolve_right hJ₀_ne)).resolve_left h2
    simp [hc0]
  have halt_eq : altCsdPairingSpace τ χ ρ = csdPairingSpace τ χ ρ := by
    refine le_antisymm (fun _ h ↦ h.1) fun B hB ↦ ⟨hB, ?_⟩
    obtain ⟨c, rfl⟩ := eq_smul_of_mem_csdPairingSpace_of_hasScalarCentralizer hschur halt.1 hB
    rw [Matrix.transpose_smul, hJ₀T, smul_neg]
  have hno_sym : ¬ ∃ J : GL ι K, IsSymmetricPolarization τ χ ρ J := by
    rintro ⟨J, hJ⟩
    rw [isSymmetricPolarization_iff] at hJ
    have hJ_mem : (J : Matrix ι ι K) ∈ symCsdPairingSpace τ χ ρ :=
      ⟨(isConjugateSelfDual_iff_mem_csdPairingSpace τ χ ρ J).mp hJ.1, hJ.2⟩
    have hJ0 : (J : Matrix ι ι K) = 0 := (Submodule.mem_bot K).mp (hsym_bot ▸ hJ_mem)
    have hdet0 : (J : Matrix ι ι K).det = 0 := by rw [hJ0, Matrix.det_zero]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp J.isUnit).ne_zero hdet0
  have hall_alt : ∀ J : GL ι K, IsConjugateSelfDual τ χ ρ J →
      IsAlternatingPolarization τ χ ρ J := fun J hJ ↦ by
    obtain ⟨c, hc⟩ := eq_smul_of_mem_csdPairingSpace_of_hasScalarCentralizer hschur halt.1
      ((isConjugateSelfDual_iff_mem_csdPairingSpace τ χ ρ J).mp hJ)
    rw [isAlternatingPolarization_iff_of_two_ne_zero h2]
    refine ⟨hJ, ?_⟩
    rw [hc, Matrix.transpose_smul, hJ₀T, smul_neg]
  exact ⟨hsym_bot, halt_eq, hno_sym, hall_alt⟩

/-- **Symmetric Sign Exclusivity under Schur's Lemma**: dual statement when `ρ` admits a symmetric
polarization `J₀` (`altCsdPairingSpace = ⊥` and no alternating polarization exists). -/
theorem polarization_sign_exclusive_sym_of_hasScalarCentralizer {K : Type*} [Field K]
    [Nonempty ι] (h2 : (2 : K) ≠ 0) {τ : G ≃* G} {χ : G →* Kˣ} {ρ : G →* GL ι K}
    (hschur : HasScalarCentralizer ρ) {J₀ : GL ι K}
    (hsym : IsSymmetricPolarization τ χ ρ J₀) :
    altCsdPairingSpace τ χ ρ = ⊥ ∧
      symCsdPairingSpace τ χ ρ = csdPairingSpace τ χ ρ ∧
      (¬ ∃ J : GL ι K, IsAlternatingPolarization τ χ ρ J) ∧
      ∀ J : GL ι K, IsConjugateSelfDual τ χ ρ J → IsSymmetricPolarization τ χ ρ J := by
  rw [isSymmetricPolarization_iff] at hsym
  have hJ₀_ne : (J₀ : Matrix ι ι K) ≠ 0 := by
    intro h0
    have hdet0 : (J₀ : Matrix ι ι K).det = 0 := by rw [h0, Matrix.det_zero]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp J₀.isUnit).ne_zero hdet0
  have hJ₀T : (J₀ : Matrix ι ι K)ᵀ = (J₀ : Matrix ι ι K) := hsym.2
  have halt_bot : altCsdPairingSpace τ χ ρ = ⊥ := by
    rw [eq_bot_iff]
    intro B hB
    rw [Submodule.mem_bot]
    obtain ⟨c, rfl⟩ := eq_smul_of_mem_csdPairingSpace_of_hasScalarCentralizer hschur hsym.1 hB.1
    have hT : c • (J₀ : Matrix ι ι K) = -(c • (J₀ : Matrix ι ι K)) := by
      have := hB.2
      rwa [Matrix.transpose_smul, hJ₀T] at this
    have h2c : ((2 : K) * c) • (J₀ : Matrix ι ι K) = 0 := by
      calc ((2 : K) * c) • (J₀ : Matrix ι ι K)
          = c • (J₀ : Matrix ι ι K) + c • (J₀ : Matrix ι ι K) := by rw [two_mul, add_smul]
        _ = -(c • (J₀ : Matrix ι ι K)) + c • (J₀ : Matrix ι ι K) := by nth_rw 1 [hT]
        _ = 0 := neg_add_cancel _
    have hc0 : c = 0 :=
      (mul_eq_zero.mp ((smul_eq_zero.mp h2c).resolve_right hJ₀_ne)).resolve_left h2
    simp [hc0]
  have hsym_eq : symCsdPairingSpace τ χ ρ = csdPairingSpace τ χ ρ := by
    refine le_antisymm (fun _ h ↦ h.1) fun B hB ↦ ⟨hB, ?_⟩
    obtain ⟨c, rfl⟩ := eq_smul_of_mem_csdPairingSpace_of_hasScalarCentralizer hschur hsym.1 hB
    rw [Matrix.transpose_smul, hJ₀T]
  have hno_alt : ¬ ∃ J : GL ι K, IsAlternatingPolarization τ χ ρ J := by
    rintro ⟨J, hJ⟩
    rw [isAlternatingPolarization_iff] at hJ
    have hJ_mem : (J : Matrix ι ι K) ∈ altCsdPairingSpace τ χ ρ :=
      ⟨(isConjugateSelfDual_iff_mem_csdPairingSpace τ χ ρ J).mp hJ.1, hJ.2.1⟩
    have hJ0 : (J : Matrix ι ι K) = 0 := (Submodule.mem_bot K).mp (halt_bot ▸ hJ_mem)
    have hdet0 : (J : Matrix ι ι K).det = 0 := by rw [hJ0, Matrix.det_zero]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp J.isUnit).ne_zero hdet0
  have hall_sym : ∀ J : GL ι K, IsConjugateSelfDual τ χ ρ J →
      IsSymmetricPolarization τ χ ρ J := fun J hJ ↦ by
    obtain ⟨c, hc⟩ := eq_smul_of_mem_csdPairingSpace_of_hasScalarCentralizer hschur hsym.1
      ((isConjugateSelfDual_iff_mem_csdPairingSpace τ χ ρ J).mp hJ)
    rw [isSymmetricPolarization_iff]
    refine ⟨hJ, ?_⟩
    rw [hc, Matrix.transpose_smul, hJ₀T]
  exact ⟨halt_bot, hsym_eq, hno_alt, hall_sym⟩

/-- Canonical standard `2m × 2m` symplectic matrix `fromBlocks 0 1 (-1) 0` in
`GL (Fin m ⊕ Fin m) R`. -/
def stdSymplecticGL (m : ℕ) (R : Type*) [CommRing R] : GL (Fin m ⊕ Fin m) R where
  val := Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) R) (1 : Matrix (Fin m) (Fin m) R)
    (-1 : Matrix (Fin m) (Fin m) R) (0 : Matrix (Fin m) (Fin m) R)
  inv := Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) R) (-1 : Matrix (Fin m) (Fin m) R)
    (1 : Matrix (Fin m) (Fin m) R) (0 : Matrix (Fin m) (Fin m) R)
  val_inv := by
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
  inv_val := by
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]

/-- `stdSymplecticGL m R` is skew-symmetric (`Jᵀ = -J`) with vanishing diagonal. -/
lemma stdSymplecticGL_props (m : ℕ) (R : Type*) [CommRing R] :
    (stdSymplecticGL m R : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R)ᵀ =
        -(stdSymplecticGL m R : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) ∧
      ∀ i : Fin m ⊕ Fin m,
        (stdSymplecticGL m R : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) i i = 0 := by
  refine ⟨?_, fun i ↦ ?_⟩
  · change (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) R) (1 : Matrix (Fin m) (Fin m) R)
        (-1 : Matrix (Fin m) (Fin m) R) (0 : Matrix (Fin m) (Fin m) R))ᵀ =
      -Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) R) (1 : Matrix (Fin m) (Fin m) R)
        (-1 : Matrix (Fin m) (Fin m) R) (0 : Matrix (Fin m) (Fin m) R)
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
    simp
  · cases i <;> simp [stdSymplecticGL]

/-- Canonical standard `2 × 2` symplectic matrix `!![0, 1; -1, 0]` in `GL (Fin 2) R`. -/
def stdSymplectic2GL (R : Type*) [CommRing R] : GL (Fin 2) R where
  val := !![(0 : R), 1; -1, 0]
  inv := !![(0 : R), -1; 1, 0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Underlying matrix of `stdSymplectic2GL R`. -/
lemma stdSymplectic2GL_val (R : Type*) [CommRing R] :
    (stdSymplectic2GL R : Matrix (Fin 2) (Fin 2) R) = !![(0 : R), 1; -1, 0] := by
  unfold stdSymplectic2GL
  rfl

/-- `stdSymplectic2GL R` is skew-symmetric (`J₂ᵀ = -J₂`), has zero diagonal, and has `det = 1`. -/
lemma stdSymplectic2GL_props (R : Type*) [CommRing R] :
    (stdSymplectic2GL R : Matrix (Fin 2) (Fin 2) R)ᵀ =
        -(stdSymplectic2GL R : Matrix (Fin 2) (Fin 2) R) ∧
      (∀ i : Fin 2, (stdSymplectic2GL R : Matrix (Fin 2) (Fin 2) R) i i = 0) ∧
      (stdSymplectic2GL R : Matrix (Fin 2) (Fin 2) R).det = 1 := by
  rw [stdSymplectic2GL_val]
  refine ⟨?_, fun i ↦ ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · fin_cases i <;> simp
  · simp [Matrix.det_fin_two]


/-- **Universal Supergroup Sign-Transfer Formula (Bellaïche–Chenevier / CHT)**:
given an index-2 supergroup `G_ext` with a subgroup `H ≤ G_ext` normalized by an involution
`c ∈ G_ext` (`c * c = 1`, `τ : H ≃* H` given by `h ↦ c * h * c⁻¹`), if `ρ_ext : G_ext →* GL ι R`
preserves an `ε₀`-symmetric pairing `J₀` (`J₀ᵀ = ε₀ • J₀`) with multiplier `μ : G_ext →* Rˣ`
(`IsConjugateSelfDual (MulEquiv.refl G_ext) μ ρ_ext J₀`), then `J_c := J₀ * ρ_ext c` satisfies
`IsConjugateSelfDual τ (μ.comp H.subtype) (ρ_ext.comp H.subtype) J_c` with exact transpose sign
`J_cᵀ = (ε₀ * μ c) • J_c`. -/
theorem even_rank_sign_transfer_of_supergroup_extension {R G_ext : Type*} [CommRing R]
    [Group G_ext] (H : Subgroup G_ext) {c : G_ext} (hc2 : c * c = 1)
    (hH : ∀ h ∈ H, c * h * c⁻¹ ∈ H) {μ : G_ext →* Rˣ} {ρ_ext : G_ext →* GL ι R} {J₀ : GL ι R}
    {ε₀ : R} (hsd : IsConjugateSelfDual (MulEquiv.refl G_ext) μ ρ_ext J₀)
    (hJ₀ : (J₀ : Matrix ι ι R)ᵀ = ε₀ • (J₀ : Matrix ι ι R)) :
    let τ : H ≃* H :=
      { toFun := fun h ↦ ⟨c * h.1 * c⁻¹, hH h.1 h.2⟩
        invFun := fun h ↦ ⟨c * h.1 * c⁻¹, hH h.1 h.2⟩
        left_inv := fun h ↦ Subtype.ext <| by
          have hc_inv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc2
          dsimp only; rw [hc_inv]
          calc c * (c * h.1 * c) * c = (c * c) * h.1 * (c * c) := by group
            _ = h.1 := by rw [hc2, one_mul, mul_one]
        right_inv := fun h ↦ Subtype.ext <| by
          have hc_inv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc2
          dsimp only; rw [hc_inv]
          calc c * (c * h.1 * c) * c = (c * c) * h.1 * (c * c) := by group
            _ = h.1 := by rw [hc2, one_mul, mul_one]
        map_mul' := fun _ _ ↦ Subtype.ext <| by simp only [Subgroup.coe_mul]; group }
    IsConjugateSelfDual τ (μ.comp H.subtype) (ρ_ext.comp H.subtype) (J₀ * ρ_ext c) ∧
      ((J₀ * ρ_ext c : GL ι R) : Matrix ι ι R)ᵀ =
        (ε₀ * (μ c : R)) • ((J₀ * ρ_ext c : GL ι R) : Matrix ι ι R) := by
  intro τ
  have hsd_pair : ∀ g : G_ext,
      (ρ_ext g : Matrix ι ι R)ᵀ * (J₀ : Matrix ι ι R) * (ρ_ext g : Matrix ι ι R) =
        (μ g : R) • (J₀ : Matrix ι ι R) :=
    (isConjugateSelfDual_iff_pairing (MulEquiv.refl G_ext) μ ρ_ext J₀).mp hsd
  have hc_inv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc2
  have hρc_sq : (ρ_ext c : Matrix ι ι R) * (ρ_ext c : Matrix ι ι R) = 1 := by
    rw [← Units.val_mul, ← map_mul, hc2, map_one, Units.val_one]
  refine ⟨(isConjugateSelfDual_iff_pairing τ _ _ _).mpr fun h ↦ ?_, ?_⟩
  · change (ρ_ext h.1 : Matrix ι ι R)ᵀ * ((J₀ : Matrix ι ι R) * (ρ_ext c : Matrix ι ι R)) *
        (ρ_ext (c * h.1 * c⁻¹) : Matrix ι ι R) =
      (μ h.1 : R) • ((J₀ : Matrix ι ι R) * (ρ_ext c : Matrix ι ι R))
    have hmul : (ρ_ext c : Matrix ι ι R) * (ρ_ext (c * h.1 * c⁻¹) : Matrix ι ι R) =
        (ρ_ext h.1 : Matrix ι ι R) * (ρ_ext c : Matrix ι ι R) := by
      rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul]
      congr 2; rw [hc_inv]
      calc c * (c * h.1 * c) = (c * c) * h.1 * c := by group
        _ = h.1 * c := by rw [hc2, one_mul]
    calc (ρ_ext h.1 : Matrix ι ι R)ᵀ * ((J₀ : Matrix ι ι R) * (ρ_ext c : Matrix ι ι R)) *
          (ρ_ext (c * h.1 * c⁻¹) : Matrix ι ι R)
        = (ρ_ext h.1 : Matrix ι ι R)ᵀ * (J₀ : Matrix ι ι R) *
          ((ρ_ext c : Matrix ι ι R) * (ρ_ext (c * h.1 * c⁻¹) : Matrix ι ι R)) := by
            simp [Matrix.mul_assoc]
      _ = ((ρ_ext h.1 : Matrix ι ι R)ᵀ * (J₀ : Matrix ι ι R) * (ρ_ext h.1 : Matrix ι ι R)) *
          (ρ_ext c : Matrix ι ι R) := by rw [hmul]; simp [Matrix.mul_assoc]
      _ = (μ h.1 : R) • ((J₀ : Matrix ι ι R) * (ρ_ext c : Matrix ι ι R)) := by
          rw [hsd_pair h.1, Matrix.smul_mul]
  · rw [Units.val_mul]
    have hstep : (ρ_ext c : Matrix ι ι R)ᵀ * (J₀ : Matrix ι ι R) =
        (μ c : R) • ((J₀ : Matrix ι ι R) * (ρ_ext c : Matrix ι ι R)) := by
      have h1 := congrArg (· * (ρ_ext c : Matrix ι ι R)) (hsd_pair c)
      rwa [Matrix.mul_assoc, hρc_sq, Matrix.mul_one, Matrix.smul_mul] at h1
    rw [Matrix.transpose_mul, hJ₀, Matrix.mul_smul, hstep, smul_smul]


end SchurUniquenessAndEvenRank

/-! ## Section 3: Rank-2 Exterior-Square Uniqueness & `Gal(Ω/E)` Symplectic Parity -/

section RankTwoAndGalois

/-- Explicit characteristic polynomial formula for `2 × 2` matrices:
`M.charpoly = X ^ 2 - C M.trace * X + C M.det`. -/
lemma charpoly_fin_two_eq {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M.charpoly = Polynomial.X ^ 2 - Polynomial.C M.trace * Polynomial.X + Polynomial.C M.det := by
  rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Fin.isValue,
    ite_true, zero_ne_one, ite_false, one_ne_zero, zero_sub, RingHom.mapMatrix_apply,
    Matrix.map_apply, Matrix.trace_fin_two, Matrix.det_fin_two, map_add, map_sub, map_mul]
  ring

/-- **Universal Exterior-Square (`⋀²`) Pairing Identity in Dimension `2`**: for every `2 × 2`
matrix `A` over any commutative ring `R`, `Aᵀ * J₂ * A = det(A) • J₂`. -/
theorem transpose_mul_stdSymplectic2_mul {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    Aᵀ * (stdSymplectic2GL R : Matrix (Fin 2) (Fin 2) R) * A =
      A.det • (stdSymplectic2GL R : Matrix (Fin 2) (Fin 2) R) := by
  rw [stdSymplectic2GL_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

/-- **Canonical Alternating Polarization of Every 2D Representation**: every `ρ : G →* GL (Fin 2) R`
satisfies `IsAlternatingPolarization (MulEquiv.refl G) (detChar ρ) ρ (stdSymplectic2GL R)`. -/
theorem isAlternatingPolarization_self_fin2 {R G : Type*} [CommRing R] [Group G]
    (ρ : G →* GL (Fin 2) R) :
    IsAlternatingPolarization (MulEquiv.refl G) (detChar ρ) ρ (stdSymplectic2GL R) := by
  rw [isAlternatingPolarization_iff]
  refine ⟨(isConjugateSelfDual_iff_pairing (MulEquiv.refl G) (detChar ρ) ρ
      (stdSymplectic2GL R)).mpr fun g ↦ ?_,
    (stdSymplectic2GL_props R).1, (stdSymplectic2GL_props R).2.1⟩
  simpa only [detChar_val, MulEquiv.refl_apply] using
    transpose_mul_stdSymplectic2_mul (ρ g : Matrix (Fin 2) (Fin 2) R)

/-- **Universal `2 × 2` Trace-Inverse Identity**: for every `A : GL (Fin 2) R`,
`A.val.trace = A.val.det * A⁻¹.val.trace`. -/
theorem trace_eq_det_mul_trace_inv_fin2 {R : Type*} [CommRing R] (A : GL (Fin 2) R) :
    (A : Matrix (Fin 2) (Fin 2) R).trace =
      (A : Matrix (Fin 2) (Fin 2) R).det *
        ((A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).trace := by
  have h1 : (A : Matrix (Fin 2) (Fin 2) R) *
      (stdSymplectic2GL R : Matrix (Fin 2) (Fin 2) R) *
      (A : Matrix (Fin 2) (Fin 2) R)ᵀ =
      (A : Matrix (Fin 2) (Fin 2) R).det • (stdSymplectic2GL R : Matrix (Fin 2) (Fin 2) R) := by
    simpa [Matrix.det_transpose] using
      transpose_mul_stdSymplectic2_mul (A : Matrix (Fin 2) (Fin 2) R)ᵀ
  have hinv : (A : Matrix (Fin 2) (Fin 2) R).det •
      ((A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      (stdSymplectic2GL R : Matrix (Fin 2) (Fin 2) R) * (A : Matrix (Fin 2) (Fin 2) R)ᵀ *
        ((stdSymplectic2GL R)⁻¹ : GL (Fin 2) R).val := by
    have h2 := congrArg (fun M ↦ ((A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) * M *
      (((stdSymplectic2GL R)⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)) h1
    simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul] at h2
    rw [← Matrix.mul_assoc ((A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R),
      Units.inv_mul, Matrix.one_mul, Units.mul_inv, Matrix.mul_one] at h2
    simpa [Matrix.mul_assoc] using h2.symm
  have htr := congrArg Matrix.trace hinv
  rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul,
    Matrix.one_mul, Matrix.trace_transpose] at htr
  exact htr.symm

/-- **Exterior-Square Symplectic Uniqueness in Dimension `2` (Irreducible / Schur Case)**:
for any `2`-dimensional representation `ρ : G →* GL (Fin 2) K` (`2 ≠ 0`) with
`HasScalarCentralizer ρ` (in particular any irreducible `2D` representation over an algebraically
closed field `K`), the canonical alternating pairing `stdSymplectic2GL K` spans the `1`-dimensional
space of `(id, detChar ρ)`-invariant pairings, `symCsdPairingSpace = ⊥`, and `ρ` admits **no**
nondegenerate symmetric polarization. -/
theorem not_exists_symPolarization_of_scalarCent_fin2 {K G : Type*} [Field K]
    [Group G] (h2 : (2 : K) ≠ 0) {ρ : G →* GL (Fin 2) K} (hschur : HasScalarCentralizer ρ) :
    IsAlternatingPolarization (MulEquiv.refl G) (detChar ρ) ρ (stdSymplectic2GL K) ∧
      Module.finrank K (csdPairingSpace (MulEquiv.refl G) (detChar ρ) ρ) = 1 ∧
      symCsdPairingSpace (MulEquiv.refl G) (detChar ρ) ρ = ⊥ ∧
      (¬ ∃ J : GL (Fin 2) K, IsSymmetricPolarization (MulEquiv.refl G) (detChar ρ) ρ J) ∧
      ∀ J : GL (Fin 2) K, IsConjugateSelfDual (MulEquiv.refl G) (detChar ρ) ρ J →
        IsAlternatingPolarization (MulEquiv.refl G) (detChar ρ) ρ J := by
  have halt := isAlternatingPolarization_self_fin2 ρ
  have hdim := finrank_csdPairingSpace_eq_one_of_hasScalarCentralizer hschur
    ((isAlternatingPolarization_iff _ _ _ _).mp halt).1
  obtain ⟨hsym_bot, -, hno_sym, hall_alt⟩ :=
    polarization_sign_exclusive_alt_of_hasScalarCentralizer h2 hschur halt
  exact ⟨halt, hdim, hsym_bot, hno_sym, hall_alt⟩

/-- **Twisted Determinant Character Recovery in Dimension `2`**: if
`detChar (twistRep (χ ^ k) r) = χ ^ (-j)` for integers `k, j : ℤ`, then
`detChar r = χ ^ (-(2 * k + j))`. -/
lemma detChar_eq_zpow_of_detChar_twistRep_fin2 {R G : Type*} [CommRing R] [Group G]
    (χ : G →* Rˣ) (r : G →* GL (Fin 2) R) (k j : ℤ)
    (hdet : detChar (GaloisLatticeReduction.twistRep (χ ^ k) r) = χ ^ (-j)) :
    detChar r = χ ^ (-(2 * k + j)) := by
  have h1 := detChar_twistRep (χ ^ k) r
  rw [Fintype.card_fin, hdet] at h1
  ext g
  have hg := congrArg (fun φ : G →* Rˣ ↦ φ g) h1
  simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, MonoidHom.zpow_apply] at hg
  have hmul : (χ g) ^ (-j) = (χ g) ^ (2 * k) * detChar r g := by
    have hpow : ((χ g) ^ k) ^ (2 : ℕ) = (χ g) ^ (2 * k) := by
      rw [← _root_.zpow_natCast, ← _root_.zpow_mul, mul_comm]
      norm_cast
    rwa [hpow] at hg
  have hres : detChar r g = (χ g) ^ (-(2 * k + j)) := by
    calc detChar r g
        = (χ g) ^ (-(2 * k)) * ((χ g) ^ (2 * k) * detChar r g) := by
          rw [← mul_assoc, ← _root_.zpow_add, neg_add_cancel, _root_.zpow_zero, one_mul]
      _ = (χ g) ^ (-(2 * k)) * (χ g) ^ (-j) := by rw [← hmul]
      _ = (χ g) ^ (-(2 * k + j)) := by rw [← _root_.zpow_add]; congr 1; ring
  exact congrArg Units.val hres


end RankTwoAndGalois

/-! ## Section 4: Non-Degenerate Concrete Witnesses -/

section Witness

/-- Concrete witness: the irreducible `2`-dimensional representation of `GL (Fin 2) ℚ` acting on
`ℚ²` by identity admits `stdSymplectic2GL ℚ` as its unique-up-to-scalar alternating polarization
and admits no nondegenerate symmetric polarization. -/
private example :
    IsAlternatingPolarization (MulEquiv.refl (GL (Fin 2) ℚ))
        (detChar (MonoidHom.id (GL (Fin 2) ℚ))) (MonoidHom.id (GL (Fin 2) ℚ))
        (stdSymplectic2GL ℚ) ∧
      ¬ ∃ J : GL (Fin 2) ℚ,
        IsSymmetricPolarization (MulEquiv.refl (GL (Fin 2) ℚ))
          (detChar (MonoidHom.id (GL (Fin 2) ℚ))) (MonoidHom.id (GL (Fin 2) ℚ)) J := by
  have hschur : HasScalarCentralizer (MonoidHom.id (GL (Fin 2) ℚ)) := by
    intro A hA
    have hD : A * !![(1 : ℚ), 0; 0, -1] = !![(1 : ℚ), 0; 0, -1] * A := hA
      ⟨!![1, 0; 0, -1], !![1, 0; 0, -1], by ext i j; fin_cases i <;> fin_cases j <;> norm_num,
        by ext i j; fin_cases i <;> fin_cases j <;> norm_num⟩
    have hS : A * !![(0 : ℚ), 1; 1, 0] = !![(0 : ℚ), 1; 1, 0] * A := hA
      ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by ext i j; fin_cases i <;> fin_cases j <;> norm_num,
        by ext i j; fin_cases i <;> fin_cases j <;> norm_num⟩
    have h01 : A 0 1 = 0 := by
      have h := congrFun (congrFun hD 0) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_zero, zero_add, mul_neg, mul_one, one_mul] at h
      linarith
    have h10 : A 1 0 = 0 := by
      have h := congrFun (congrFun hD 1) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_zero, neg_mul, one_mul, mul_one, add_zero] at h
      linarith
    have h00 : A 0 0 = A 1 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hS 0) 1
    exact ⟨A 0 0, by ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, h00]⟩
  obtain ⟨halt, -, -, hno_sym, -⟩ :=
    not_exists_symPolarization_of_scalarCent_fin2 (by norm_num) hschur
  exact ⟨halt, hno_sym⟩

end Witness

end PaperLib.PolarizedSelfDualityParity
