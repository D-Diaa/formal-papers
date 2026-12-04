/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Ideal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rank-3 Polarized Generalized Matrix Algebras and Bellaïche–Ribet Congruence Filtrations

This module develops the algebraic theory of rank-3 generalized matrix algebras (GMAs) of block
types `(2, 1)` and `(1, 1, 1)`, polarized unitary anti-involutions, multi-component reduced Hecke
algebras with congruence-ideal duality, and the Bellaïche–Ribet congruence filtration under
standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.GaloisDeformation.CongruenceFiltrU3.TwoOneElem`,
  `PaperLib.NumberTheory.GaloisDeformation.CongruenceFiltrU3.TwoOneGMA`,
  `PaperLib.NumberTheory.GaloisDeformation.CongruenceFiltrU3.twoOneRedIdeal`:
  block `(2, 1)` GMA elements, pairing structures, block multiplication, and reducibility ideals.
* `PaperLib.NumberTheory.GaloisDeformation.CongruenceFiltrU3.ThreeBlockGMA`,
  `PaperLib.NumberTheory.GaloisDeformation.CongruenceFiltrU3.UnitaryAntiInvolution`,
  `PaperLib.NumberTheory.GaloisDeformation.CongruenceFiltrU3.IsPolarizedU3`,
  `PaperLib.NumberTheory.GaloisDeformation.CongruenceFiltrU3.idealLatticeThreeBlockGMA`:
  three-block `(1, 1, 1)` GMAs, polarized `U(3)` anti-involutions, and ideal-lattice realizations.
* `PaperLib.NumberTheory.GaloisDeformation.CongruenceFiltrU3.MultiCompHeckeAlgebra`,
  `PaperLib.NumberTheory.GaloisDeformation.CongruenceFiltrU3.isolatedCongIdeal`,
  `PaperLib.NumberTheory.GaloisDeformation.CongruenceFiltrU3.fiberProductHeckeAlgebra`:
  multi-component reduced Hecke algebras and isolated single-component congruence ideals.
* `PaperLib.NumberTheory.GaloisDeformation.CongruenceFiltrU3.congruenceFiltration`,
  `PaperLib.NumberTheory.GaloisDeformation.CongruenceFiltrU3.cyclicCongEmbedding`,
  `PaperLib.NumberTheory.GaloisDeformation.CongruenceFiltrU3.gradedStepEmbedding`,
  `PaperLib.NumberTheory.GaloisDeformation.CongruenceFiltrU3.multiCompFiltration`:
  Bellaïche's congruence filtration, cyclic and graded-step embeddings, and multi-prime filtrations.

## Main results

* `PaperLib.NumberTheory.GaloisDeformation.CongruenceFiltrU3.twoOneMul_assoc`,
  `PaperLib.NumberTheory.GaloisDeformation.CongruenceFiltrU3.twoOneMod_reducibility_splitting`:
  associativity and residual diagonal splitting of `(2, 1)` GMAs modulo the reducibility ideal.
* `PaperLib.NumberTheory.GaloisDeformation.CongruenceFiltrU3.isolatedCongIdeal_two_duality`,
  `PaperLib.NumberTheory.GaloisDeformation.CongruenceFiltrU3.fiberProductHeckeAlgebra_exact_duality`
  — Ribet–Takahashi congruence-ideal duality on multi-component Hecke subalgebras.
* `PaperLib.NumberTheory.GaloisDeformation.CongruenceFiltrU3.polarized_indirect_trace_mem_pow`,
  `PaperLib.NumberTheory.GaloisDeformation.CongruenceFiltrU3.bellaiche_congruence_faithfulness`,
  `PaperLib.NumberTheory.GaloisDeformation.CongruenceFiltrU3.gradedStepEmbedding_injective`,
  `PaperLib.NumberTheory.GaloisDeformation.CongruenceFiltrU3.multiCompFiltration_step_and_crt`:
  polarized quadratic trace divisibility, exact `R ⧸ I^e` faithfulness, graded-step injectivity,
  and Chinese Remainder decomposition of multi-component congruence filtrations.

## References

* Joël Bellaïche, *À propos d'un lemme de Ribet*, Rend. Sem. Mat. Univ. Padova **109** (2003),
  45–62.
* Joël Bellaïche and Gaëtan Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324**, Société Mathématique de France, Paris, 2009, §1.5, §1.9, and Ch. 6.
* Kenneth A. Ribet, *A modular construction of unramified $p$-extensions of $\mathbb{Q}(\zeta_p)$*,
  Invent. Math. **34** (1976), 151–162.
-/

public section

namespace PaperLib.NumberTheory.GaloisDeformation.CongruenceFiltrU3

open Matrix
/-! ### Section 1: Rank-3 Block `(2, 1)` Generalized Matrix Algebras and Reducibility Ideals -/
/-- Element of a block `(2, 1)` GMA with diagonal blocks `M₂(R)` and `R`. -/
structure TwoOneElem (R A₁₂ A₂₁ : Type*) where
  /-- Upper-left `2 × 2` matrix block corresponding to the rank-2 piece. -/
  block22 : Matrix (Fin 2) (Fin 2) R
  /-- Upper-right extension component in `A₁₂`. -/
  upper12 : A₁₂
  /-- Lower-left dual extension component in `A₂₁`. -/
  lower21 : A₂₁
  /-- Lower-right scalar entry corresponding to the rank-1 character piece. -/
  diag33 : R
/-- Extensionality for `TwoOneElem` block decompositions. -/
@[scoped ext] theorem twoOneElem_ext {R A₁₂ A₂₁ : Type*} {z₁ z₂ : TwoOneElem R A₁₂ A₂₁}
    (h1 : z₁.block22 = z₂.block22) (h2 : z₁.upper12 = z₂.upper12)
    (h3 : z₁.lower21 = z₂.lower21) (h4 : z₁.diag33 = z₂.diag33) : z₁ = z₂ :=
  match z₁, z₂, h1, h2, h3, h4 with | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl, rfl, rfl, rfl => rfl
section TwoOneElemPure
variable {R A₁₂ A₂₁ : Type*} [CommRing R]
/-- Canonical rank-3 trace `tr₂(z₁₁) + z₂₂` on `TwoOneElem`. -/
@[expose] def gmaTrace (z : TwoOneElem R A₁₂ A₂₁) : R := z.block22.trace + z.diag33
theorem gmaTrace_apply (z : TwoOneElem R A₁₂ A₂₁) :
    gmaTrace z = z.block22.trace + z.diag33 := rfl
/-- Upper-left `2 × 2` diagonal projection modulo an ideal `I ◁ R`. -/
@[expose] def twoOneDiag22Mod (I : Ideal R) (z : TwoOneElem R A₁₂ A₂₁) :
    Matrix (Fin 2) (Fin 2) (R ⧸ I) :=
  z.block22.map (Ideal.Quotient.mk I)
/-- Lower-right `1 × 1` diagonal projection modulo an ideal `I ◁ R`. -/
@[expose] def twoOneDiag33Mod (I : Ideal R) (z : TwoOneElem R A₁₂ A₂₁) : R ⧸ I :=
  Ideal.Quotient.mk I z.diag33
/-- Reduced rank-3 determinant modulo `I`, factored as `det₂(δ₂₂(z)) · δ₃₃(z)`. -/
@[expose] def twoOneDetMod (I : Ideal R) (z : TwoOneElem R A₁₂ A₂₁) : R ⧸ I :=
  (twoOneDiag22Mod I z).det * twoOneDiag33Mod I z
/-- Evaluation at `T ∈ R ⧸ I` of the degree-3 characteristic polynomial modulo `I`. -/
@[expose] def twoOneCharEvalMod (I : Ideal R) (z : TwoOneElem R A₁₂ A₂₁) (T : R ⧸ I) : R ⧸ I :=
  (T ^ 2 - (twoOneDiag22Mod I z).trace * T + (twoOneDiag22Mod I z).det) * (T - twoOneDiag33Mod I z)
/-- Residual characteristic polynomial identities modulo `I` at `δ₃₃(z)` and at `0`. -/
theorem twoOneCharEvalMod_root_and_const (I : Ideal R) (z : TwoOneElem R A₁₂ A₂₁) :
    twoOneCharEvalMod I z (twoOneDiag33Mod I z) = 0 ∧
      twoOneCharEvalMod I z 0 = -twoOneDetMod I z :=
  ⟨by simp [twoOneCharEvalMod], by simp [twoOneCharEvalMod, twoOneDetMod]⟩
end TwoOneElemPure
/-- Algebraic pairing structure of a rank-3 block `(2, 1)` generalized matrix algebra over `R`. -/
structure TwoOneGMA (R A₁₂ A₂₁ : Type*) [CommRing R]
    [AddCommGroup A₁₂] [Module R A₁₂] [AddCommGroup A₂₁] [Module R A₂₁] where
  /-- Left `M₂(R)`-action on `A₁₂`. -/
  actLeft : Matrix (Fin 2) (Fin 2) R →ₗ[R] A₁₂ →ₗ[R] A₁₂
  /-- Right `M₂(R)`-action on `A₂₁`. -/
  actRight : A₂₁ →ₗ[R] Matrix (Fin 2) (Fin 2) R →ₗ[R] A₂₁
  /-- Upper-left `2 × 2` matrix-valued GMA pairing `μ₁₂ : A₁₂ → A₂₁ → M₂(R)`. -/
  mulUpper : A₁₂ →ₗ[R] A₂₁ →ₗ[R] Matrix (Fin 2) (Fin 2) R
  /-- Lower-right scalar-valued GMA pairing `μ₂₁ : A₂₁ → A₁₂ → R`. -/
  mulLower : A₂₁ →ₗ[R] A₁₂ →ₗ[R] R
/-- Zero element of a block `(2, 1)` GMA. -/
@[expose] def twoOneZero (R A₁₂ A₂₁ : Type*) [CommRing R] [AddCommGroup A₁₂] [AddCommGroup A₂₁] :
    TwoOneElem R A₁₂ A₂₁ := ⟨0, 0, 0, 0⟩
/-- Multiplicative identity element `diag(I₂, 1)` of a block `(2, 1)` GMA. -/
@[expose] def twoOneOne (R A₁₂ A₂₁ : Type*) [CommRing R] [AddCommGroup A₁₂] [AddCommGroup A₂₁] :
    TwoOneElem R A₁₂ A₂₁ := ⟨1, 0, 0, 1⟩
/-- Rank-2 upper-left orthogonal idempotent `e₁ = diag(I₂, 0)` of a `(2, 1)` GMA. -/
@[expose] def twoOneIdemLeft (R A₁₂ A₂₁ : Type*) [CommRing R] [AddCommGroup A₁₂]
    [AddCommGroup A₂₁] : TwoOneElem R A₁₂ A₂₁ := ⟨1, 0, 0, 0⟩
/-- Rank-1 lower-right orthogonal idempotent `e₂ = diag(0, 1)` of a `(2, 1)` GMA. -/
@[expose] def twoOneIdemRight (R A₁₂ A₂₁ : Type*) [CommRing R] [AddCommGroup A₁₂]
    [AddCommGroup A₂₁] : TwoOneElem R A₁₂ A₂₁ := ⟨0, 0, 0, 1⟩
section TwoOneBlockGMA
variable {R A₁₂ A₂₁ : Type*} [CommRing R]
  [AddCommGroup A₁₂] [Module R A₁₂] [AddCommGroup A₂₁] [Module R A₂₁]
/-- Extensionality for `TwoOneGMA` structures. -/
@[scoped ext] theorem twoOneGMA_ext {G₁ G₂ : TwoOneGMA R A₁₂ A₂₁}
    (hL : G₁.actLeft = G₂.actLeft) (hR : G₁.actRight = G₂.actRight)
    (hU : G₁.mulUpper = G₂.mulUpper) (hD : G₁.mulLower = G₂.mulLower) : G₁ = G₂ :=
  match G₁, G₂, hL, hR, hU, hD with | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl, rfl, rfl, rfl => rfl
/-- Unital left and right `M₂(R)`-module axioms on the off-diagonal components of a `TwoOneGMA`. -/
@[expose] def IsTwoOneBimodule (G : TwoOneGMA R A₁₂ A₂₁) : Prop :=
  (∀ x, G.actLeft 1 x = x) ∧ (∀ M N x, G.actLeft (M * N) x = G.actLeft M (G.actLeft N x)) ∧
    (∀ y, G.actRight y 1 = y) ∧ (∀ y M N, G.actRight y (M * N) = G.actRight (G.actRight y M) N)
/-- `M₂(R)`-bimodule equivariance and balanced middle-action compatibility of `(μ₁₂, μ₂₁)`. -/
@[expose] def IsBimodulePairing (G : TwoOneGMA R A₁₂ A₂₁) : Prop :=
  (∀ M x y, G.mulUpper (G.actLeft M x) y = M * G.mulUpper x y) ∧
    (∀ x y M, G.mulUpper x (G.actRight y M) = G.mulUpper x y * M) ∧
    (∀ y M x, G.mulLower (G.actRight y M) x = G.mulLower y (G.actLeft M x))
/-- Bellaïche–Chenevier cross-associativity and trace compatibility for a `(2, 1)` GMA. -/
@[expose] def IsAssociativePairing (G : TwoOneGMA R A₁₂ A₂₁) : Prop :=
  (∀ x y x', G.actLeft (G.mulUpper x y) x' = G.mulLower y x' • x) ∧
    (∀ y x y', G.mulLower y x • y' = G.actRight y (G.mulUpper x y')) ∧
    (∀ x y, (G.mulUpper x y).trace = G.mulLower y x)
/-- Componentwise addition on `TwoOneElem`. -/
@[expose] def twoOneAdd (z₁ z₂ : TwoOneElem R A₁₂ A₂₁) : TwoOneElem R A₁₂ A₂₁ :=
  ⟨z₁.block22 + z₂.block22, z₁.upper12 + z₂.upper12, z₁.lower21 + z₂.lower21, z₁.diag33 + z₂.diag33⟩
/-- Block multiplication in a `(2, 1)` generalized matrix algebra `G`. -/
@[expose] def twoOneMul (G : TwoOneGMA R A₁₂ A₂₁) (z₁ z₂ : TwoOneElem R A₁₂ A₂₁) :
    TwoOneElem R A₁₂ A₂₁ :=
  ⟨z₁.block22 * z₂.block22 + G.mulUpper z₁.upper12 z₂.lower21,
   G.actLeft z₁.block22 z₂.upper12 + z₂.diag33 • z₁.upper12,
   G.actRight z₁.lower21 z₂.block22 + z₁.diag33 • z₂.lower21,
   G.mulLower z₁.lower21 z₂.upper12 + z₁.diag33 * z₂.diag33⟩
@[scoped simp] theorem twoOneMul_block22 (G : TwoOneGMA R A₁₂ A₂₁) (z₁ z₂ : TwoOneElem R A₁₂ A₂₁) :
    (twoOneMul G z₁ z₂).block22 = z₁.block22 * z₂.block22 + G.mulUpper z₁.upper12 z₂.lower21 := rfl
@[scoped simp] theorem twoOneMul_diag33 (G : TwoOneGMA R A₁₂ A₂₁) (z₁ z₂ : TwoOneElem R A₁₂ A₂₁) :
    (twoOneMul G z₁ z₂).diag33 = G.mulLower z₁.lower21 z₂.upper12 + z₁.diag33 * z₂.diag33 := rfl
/-- Orthogonal idempotent decomposition `e₁ + e₂ = 1`, `e₁ e₂ = e₂ e₁ = 0`, and `tr(1) = 3`. -/
theorem twoOneIdem_decomp (G : TwoOneGMA R A₁₂ A₂₁) :
    twoOneAdd (twoOneIdemLeft R A₁₂ A₂₁) (twoOneIdemRight R A₁₂ A₂₁) = twoOneOne R A₁₂ A₂₁ ∧
      twoOneMul G (twoOneIdemLeft R A₁₂ A₂₁) (twoOneIdemRight R A₁₂ A₂₁) = twoOneZero R A₁₂ A₂₁ ∧
      twoOneMul G (twoOneIdemRight R A₁₂ A₂₁) (twoOneIdemLeft R A₁₂ A₂₁) = twoOneZero R A₁₂ A₂₁ ∧
      gmaTrace (twoOneOne R A₁₂ A₂₁) = 3 := by
  refine ⟨twoOneElem_ext (add_zero 1) (add_zero 0) (add_zero 0) (zero_add 1),
    twoOneElem_ext (by simp [twoOneMul, twoOneIdemLeft, twoOneIdemRight, twoOneZero])
      (by simp [twoOneMul, twoOneIdemLeft, twoOneIdemRight, twoOneZero])
      (by simp [twoOneMul, twoOneIdemLeft, twoOneIdemRight, twoOneZero])
      (by simp [twoOneMul, twoOneIdemLeft, twoOneIdemRight, twoOneZero]),
    twoOneElem_ext (by simp [twoOneMul, twoOneIdemLeft, twoOneIdemRight, twoOneZero])
      (by simp [twoOneMul, twoOneIdemLeft, twoOneIdemRight, twoOneZero])
      (by simp [twoOneMul, twoOneIdemLeft, twoOneIdemRight, twoOneZero])
      (by simp [twoOneMul, twoOneIdemLeft, twoOneIdemRight, twoOneZero]), ?_⟩
  simp [gmaTrace, twoOneOne, Matrix.trace_one, Fintype.card_fin]
  ring
/-- Two-sided identity laws for `twoOneOne` under `IsTwoOneBimodule`. -/
theorem twoOneMul_one_and_one_mul {G : TwoOneGMA R A₁₂ A₂₁}
    (hbim : IsTwoOneBimodule G) (z : TwoOneElem R A₁₂ A₂₁) :
    twoOneMul G z (twoOneOne R A₁₂ A₂₁) = z ∧ twoOneMul G (twoOneOne R A₁₂ A₂₁) z = z :=
  ⟨twoOneElem_ext (by simp [twoOneMul, twoOneOne]) (by simp [twoOneMul, twoOneOne])
      (by simp [twoOneMul, twoOneOne, hbim.2.2.1]) (by simp [twoOneMul, twoOneOne]),
    twoOneElem_ext (by simp [twoOneMul, twoOneOne]) (by simp [twoOneMul, twoOneOne, hbim.1])
      (by simp [twoOneMul, twoOneOne]) (by simp [twoOneMul, twoOneOne])⟩
/-- Full associativity of `twoOneMul` when `G` satisfies the `(2, 1)` GMA axioms. -/
theorem twoOneMul_assoc {G : TwoOneGMA R A₁₂ A₂₁} (hbim : IsTwoOneBimodule G)
    (hpair : IsBimodulePairing G) (hassoc : IsAssociativePairing G)
    (z₁ z₂ z₃ : TwoOneElem R A₁₂ A₂₁) :
    twoOneMul G (twoOneMul G z₁ z₂) z₃ = twoOneMul G z₁ (twoOneMul G z₂ z₃) := by
  refine twoOneElem_ext (Matrix.ext fun i j ↦ ?_) ?_ ?_ ?_
  · simp only [twoOneMul, add_mul, mul_add, Matrix.mul_assoc, map_add, LinearMap.add_apply,
      map_smul, LinearMap.smul_apply, hpair.1, hpair.2.1, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  · simp only [twoOneMul, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, hbim.2.1,
      hassoc.1, smul_add, add_smul, smul_smul]
    rw [mul_comm z₃.diag33 z₂.diag33]
    abel
  · simp only [twoOneMul, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, hbim.2.2.2,
      ← hassoc.2.1, smul_add, add_smul, smul_smul]
    abel
  · simp only [twoOneMul, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, hpair.2.2,
      smul_eq_mul]
    ring
/-- Trace symmetry `gmaTrace (z₁ * z₂) = gmaTrace (z₂ * z₁)` in an associative `(2, 1)` GMA. -/
theorem gmaTrace_twoOneMul_comm {G : TwoOneGMA R A₁₂ A₂₁}
    (hassoc : IsAssociativePairing G) (z₁ z₂ : TwoOneElem R A₁₂ A₂₁) :
    gmaTrace (twoOneMul G z₁ z₂) = gmaTrace (twoOneMul G z₂ z₁) := by
  simp only [gmaTrace_apply, twoOneMul_block22, twoOneMul_diag33, Matrix.trace_add, hassoc.2.2]
  rw [Matrix.trace_mul_comm z₁.block22 z₂.block22, mul_comm z₁.diag33 z₂.diag33]
  ring
/-- Total reducibility ideal `I_red(G) ◁ R` of a `(2, 1)` GMA, generated by `im(μ₂₁)`. -/
@[expose] def twoOneRedIdeal (G : TwoOneGMA R A₁₂ A₂₁) : Ideal R :=
  Ideal.span (Set.range fun p : A₂₁ × A₁₂ ↦ G.mulLower p.1 p.2)
private theorem trace_single_mul_fin2 (M : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) :
    (Matrix.single j i (1 : R) * M).trace = M i j := by
  fin_cases i
  · fin_cases j
    · simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
    · simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
  · fin_cases j
    · simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
    · simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
/-- Scalar membership `μ₂₁(y, x) ∈ I_red` and elementary-matrix shift for `μ₁₂(x, y)_{i, j}`. -/
theorem mulUpper_entry_mem_twoOneRedIdeal {G : TwoOneGMA R A₁₂ A₂₁}
    (hpair : IsBimodulePairing G) (hassoc : IsAssociativePairing G)
    (x : A₁₂) (y : A₂₁) (i j : Fin 2) :
    G.mulLower y x ∈ twoOneRedIdeal G ∧
      G.mulUpper x y i j = G.mulLower y (G.actLeft (Matrix.single j i 1) x) ∧
      G.mulUpper x y i j ∈ twoOneRedIdeal G := by
  have hEq : G.mulUpper x y i j = G.mulLower y (G.actLeft (Matrix.single j i 1) x) := by
    rw [← trace_single_mul_fin2 (G.mulUpper x y) i j, ← hpair.1, hassoc.2.2]
  exact ⟨Ideal.subset_span ⟨(y, x), rfl⟩, hEq,
    hEq ▸ Ideal.subset_span ⟨(y, G.actLeft (Matrix.single j i 1) x), rfl⟩⟩
/-- Modulo `I ≥ twoOneRedIdeal G`, diagonal projections, `gmaTrace`, and `twoOneDetMod` split. -/
theorem twoOneMod_reducibility_splitting {G : TwoOneGMA R A₁₂ A₂₁}
    (hpair : IsBimodulePairing G) (hassoc : IsAssociativePairing G)
    {I : Ideal R} (hI : twoOneRedIdeal G ≤ I) (z₁ z₂ : TwoOneElem R A₁₂ A₂₁) :
    twoOneDiag22Mod I (twoOneMul G z₁ z₂) = twoOneDiag22Mod I z₁ * twoOneDiag22Mod I z₂ ∧
      twoOneDiag33Mod I (twoOneMul G z₁ z₂) = twoOneDiag33Mod I z₁ * twoOneDiag33Mod I z₂ ∧
      Ideal.Quotient.mk I (gmaTrace (twoOneMul G z₁ z₂)) =
        (twoOneDiag22Mod I z₁ * twoOneDiag22Mod I z₂).trace +
          twoOneDiag33Mod I z₁ * twoOneDiag33Mod I z₂ ∧
      twoOneDetMod I (twoOneMul G z₁ z₂) = twoOneDetMod I z₁ * twoOneDetMod I z₂ := by
  have h22 : twoOneDiag22Mod I (twoOneMul G z₁ z₂) = twoOneDiag22Mod I z₁ * twoOneDiag22Mod I z₂ :=
    Matrix.ext fun i j ↦ by
      have hij : Ideal.Quotient.mk I (G.mulUpper z₁.upper12 z₂.lower21 i j) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr
          (hI (mulUpper_entry_mem_twoOneRedIdeal hpair hassoc z₁.upper12 z₂.lower21 i j).2.2)
      simp only [twoOneDiag22Mod, twoOneMul_block22, Matrix.map_apply, Matrix.add_apply, map_add,
        hij, add_zero, Matrix.mul_apply, Fin.sum_univ_two, map_mul]
  have h33 : twoOneDiag33Mod I (twoOneMul G z₁ z₂) = twoOneDiag33Mod I z₁ * twoOneDiag33Mod I z₂ :=
    by
      have hd := Ideal.Quotient.eq_zero_iff_mem.mpr
        (hI (Ideal.subset_span ⟨(z₁.lower21, z₂.upper12), rfl⟩))
      simp only [twoOneDiag33Mod, twoOneMul_diag33, map_add, hd, zero_add, map_mul]
  refine ⟨h22, h33, ?_, ?_⟩
  · rw [gmaTrace_apply, map_add]
    change Ideal.Quotient.mk I (twoOneMul G z₁ z₂).block22.trace + twoOneDiag33Mod I _ = _
    rw [h33, ← h22]
    congr 1
  · rw [twoOneDetMod, h22, h33, Matrix.det_mul, twoOneDetMod, twoOneDetMod]
    ring
end TwoOneBlockGMA
/-- Canonical scalar-weighted `(2, 1)` GMA on `(Fin 2 → R, Fin 2 → R)` attached to `c ∈ R`. -/
def scaledVecTwoOneGMA (R : Type*) [CommRing R] (c : R) : TwoOneGMA R (Fin 2 → R) (Fin 2 → R) where
  actLeft := LinearMap.mk₂ R mulVec add_mulVec smul_mulVec mulVec_add
    (fun r M x ↦ mulVec_smul M r x)
  actRight := LinearMap.mk₂ R vecMul
    (fun _ _ _ ↦ funext fun _ ↦ by
      simp [vecMul, dotProduct, Fin.sum_univ_two, add_mul, add_add_add_comm])
    smul_vecMul
    (fun _ _ _ ↦ funext fun _ ↦ by
      simp [vecMul, dotProduct, Fin.sum_univ_two, mul_add, add_add_add_comm])
    (fun r y M ↦ vecMul_smul y r M)
  mulUpper := LinearMap.mk₂ R (fun x y ↦ of fun i j ↦ c * (x i * y j))
    (fun _ _ _ ↦ Matrix.ext fun _ _ ↦ by simp [Matrix.add_apply, add_mul, mul_add])
    (fun r _ _ ↦ Matrix.ext fun _ _ ↦ by
      simp only [of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
        mul_left_comm c r])
    (fun _ _ _ ↦ Matrix.ext fun _ _ ↦ by simp [Matrix.add_apply, mul_add])
    (fun r x _ ↦ Matrix.ext fun i _ ↦ by
      simp only [of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
        mul_left_comm (x i) r, mul_left_comm c r])
  mulLower := LinearMap.mk₂ R (fun y x ↦ c * dotProduct y x)
    (fun _ _ _ ↦ by simp [add_dotProduct, mul_add])
    (fun _ _ _ ↦ by simp [smul_dotProduct, mul_left_comm])
    (fun _ _ _ ↦ by simp [dotProduct_add, mul_add])
    (fun _ _ _ ↦ by simp [dotProduct_smul, mul_left_comm])
/-- Every `scaledVecTwoOneGMA R c` satisfies the `(2, 1)` axioms with `I_red = Ideal.span {c}`. -/
theorem scaledVecTwoOneGMA_axioms_and_redIdeal (R : Type*) [CommRing R] (c : R) :
    IsTwoOneBimodule (scaledVecTwoOneGMA R c) ∧ IsBimodulePairing (scaledVecTwoOneGMA R c) ∧
      IsAssociativePairing (scaledVecTwoOneGMA R c) ∧
      (twoOneRedIdeal (scaledVecTwoOneGMA R c) = Ideal.span ({c} : Set R)) := by
  refine ⟨⟨one_mulVec, fun M N x ↦ (mulVec_mulVec x M N).symm, vecMul_one,
      fun y M N ↦ (vecMul_vecMul y M N).symm⟩,
    ⟨fun _ _ _ ↦ Matrix.ext fun _ _ ↦ ?_, fun _ _ _ ↦ Matrix.ext fun _ _ ↦ ?_, fun _ _ _ ↦ ?_⟩,
    ⟨fun _ _ _ ↦ funext fun _ ↦ ?_, fun _ _ _ ↦ funext fun _ ↦ ?_, fun _ _ ↦ ?_⟩,
    le_antisymm (Ideal.span_le.mpr fun _ ⟨p, hp⟩ ↦
      hp ▸ Ideal.mem_span_singleton.mpr ⟨dotProduct p.1 p.2, rfl⟩) ?_⟩
  · simp only [scaledVecTwoOneGMA, LinearMap.mk₂_apply, of_apply, Matrix.mul_apply, mulVec,
      dotProduct, Fin.sum_univ_two]
    ring
  · simp only [scaledVecTwoOneGMA, LinearMap.mk₂_apply, of_apply, Matrix.mul_apply, vecMul,
      dotProduct, Fin.sum_univ_two]
    ring
  · simp only [scaledVecTwoOneGMA, LinearMap.mk₂_apply, vecMul, mulVec, dotProduct,
      Fin.sum_univ_two]
    ring
  · simp only [scaledVecTwoOneGMA, LinearMap.mk₂_apply, mulVec, of_apply, dotProduct,
      Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [scaledVecTwoOneGMA, LinearMap.mk₂_apply, vecMul, of_apply, dotProduct,
      Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [scaledVecTwoOneGMA, LinearMap.mk₂_apply, trace, diag_apply, of_apply, dotProduct,
      Fin.sum_univ_two]
    ring
  · rw [Ideal.span_singleton_le_iff_mem]
    have hmem : (scaledVecTwoOneGMA R c).mulLower (fun i ↦ if i = 0 then 1 else 0)
        (fun i ↦ if i = 0 then 1 else 0) ∈ twoOneRedIdeal (scaledVecTwoOneGMA R c) :=
      Ideal.subset_span ⟨(_, _), rfl⟩
    simpa [scaledVecTwoOneGMA, dotProduct, Fin.sum_univ_two] using hmem
/-! ### Section 2: Three-Block `(1, 1, 1)` GMAs and Polarized Unitary Anti-Involutions -/
/-- Algebraic pairing structure of a three-block `(1, 1, 1)` generalized matrix algebra over `R`. -/
structure ThreeBlockGMA (R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂ : Type*) [CommRing R]
    [AddCommGroup A₁₂] [Module R A₁₂] [AddCommGroup A₂₁] [Module R A₂₁]
    [AddCommGroup A₁₃] [Module R A₁₃] [AddCommGroup A₃₁] [Module R A₃₁]
    [AddCommGroup A₂₃] [Module R A₂₃] [AddCommGroup A₃₂] [Module R A₃₂] where
  /-- Indirect path multiplication `m₁₃₂ : A₁₃ → A₃₂ → A₁₂`. -/
  path132 : A₁₃ →ₗ[R] A₃₂ →ₗ[R] A₁₂
  /-- Indirect path multiplication `m₂₃₁ : A₂₃ → A₃₁ → A₂₁`. -/
  path231 : A₂₃ →ₗ[R] A₃₁ →ₗ[R] A₂₁
  /-- Path multiplication `m₁₂₃ : A₁₂ → A₂₃ → A₁₃`. -/
  path123 : A₁₂ →ₗ[R] A₂₃ →ₗ[R] A₁₃
  /-- Path multiplication `m₃₂₁ : A₃₂ → A₂₁ → A₃₁`. -/
  path321 : A₃₂ →ₗ[R] A₂₁ →ₗ[R] A₃₁
  /-- Path multiplication `m₂₁₃ : A₂₁ → A₁₃ → A₂₃`. -/
  path213 : A₂₁ →ₗ[R] A₁₃ →ₗ[R] A₂₃
  /-- Path multiplication `m₃₁₂ : A₃₁ → A₁₂ → A₃₂`. -/
  path312 : A₃₁ →ₗ[R] A₁₂ →ₗ[R] A₃₂
  /-- Diagonal `(1, 2)` trace pairing `t₁₂ : A₁₂ → A₂₁ → R`. -/
  trace12 : A₁₂ →ₗ[R] A₂₁ →ₗ[R] R
  /-- Diagonal `(1, 3)` trace pairing `t₁₃ : A₁₃ → A₃₁ → R`. -/
  trace13 : A₁₃ →ₗ[R] A₃₁ →ₗ[R] R
  /-- Diagonal `(2, 3)` trace pairing `t₂₃ : A₂₃ → A₃₂ → R`. -/
  trace23 : A₂₃ →ₗ[R] A₃₂ →ₗ[R] R
/-- Off-diagonal `R`-linear swap components `τ_{i, j}` of a unitary anti-involution. -/
structure UnitaryAntiInvolution (R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂ : Type*) [CommRing R]
    [AddCommGroup A₁₂] [Module R A₁₂] [AddCommGroup A₂₁] [Module R A₂₁]
    [AddCommGroup A₁₃] [Module R A₁₃] [AddCommGroup A₃₁] [Module R A₃₁]
    [AddCommGroup A₂₃] [Module R A₂₃] [AddCommGroup A₃₂] [Module R A₃₂] where
  /-- Component `τ₁₂ : A₁₂ → A₂₁`. -/
  swap12 : A₁₂ →ₗ[R] A₂₁
  /-- Component `τ₂₁ : A₂₁ → A₁₂`. -/
  swap21 : A₂₁ →ₗ[R] A₁₂
  /-- Component `τ₁₃ : A₁₃ → A₃₁`. -/
  swap13 : A₁₃ →ₗ[R] A₃₁
  /-- Component `τ₃₁ : A₃₁ → A₁₃`. -/
  swap31 : A₃₁ →ₗ[R] A₁₃
  /-- Component `τ₂₃ : A₂₃ → A₃₂`. -/
  swap23 : A₂₃ →ₗ[R] A₃₂
  /-- Component `τ₃₂ : A₃₂ → A₂₃`. -/
  swap32 : A₃₂ →ₗ[R] A₂₃
section ThreeBlockTheory
variable {R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂ : Type*} [CommRing R]
  [AddCommGroup A₁₂] [Module R A₁₂] [AddCommGroup A₂₁] [Module R A₂₁]
  [AddCommGroup A₁₃] [Module R A₁₃] [AddCommGroup A₃₁] [Module R A₃₁]
  [AddCommGroup A₂₃] [Module R A₂₃] [AddCommGroup A₃₂] [Module R A₃₂]
/-- Extensionality for `ThreeBlockGMA` path and trace pairings. -/
@[scoped ext] theorem threeBlockGMA_ext {G₁ G₂ : ThreeBlockGMA R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂}
    (h1 : G₁.path132 = G₂.path132) (h2 : G₁.path231 = G₂.path231) (h3 : G₁.path123 = G₂.path123)
    (h4 : G₁.path321 = G₂.path321) (h5 : G₁.path213 = G₂.path213) (h6 : G₁.path312 = G₂.path312)
    (h7 : G₁.trace12 = G₂.trace12) (h8 : G₁.trace13 = G₂.trace13) (h9 : G₁.trace23 = G₂.trace23) :
    G₁ = G₂ :=
  match G₁, G₂, h1, h2, h3, h4, h5, h6, h7, h8, h9 with
  | ⟨_, _, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _, _⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl => rfl
/-- Extensionality for `UnitaryAntiInvolution` swap components. -/
@[scoped ext] theorem unitaryAntiInvolution_ext
    {τ₁ τ₂ : UnitaryAntiInvolution R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂}
    (h1 : τ₁.swap12 = τ₂.swap12) (h2 : τ₁.swap21 = τ₂.swap21) (h3 : τ₁.swap13 = τ₂.swap13)
    (h4 : τ₁.swap31 = τ₂.swap31) (h5 : τ₁.swap23 = τ₂.swap23) (h6 : τ₁.swap32 = τ₂.swap32) :
    τ₁ = τ₂ :=
  match τ₁, τ₂, h1, h2, h3, h4, h5, h6 with
  | ⟨_, _, _, _, _, _⟩, ⟨_, _, _, _, _, _⟩, rfl, rfl, rfl, rfl, rfl, rfl => rfl
/-- Cyclic trace-associativity of oriented 3-cycles `1 → 3 → 2 → 1` and `1 → 2 → 3 → 1`. -/
@[expose] def IsTraceBalancedThreeBlock (G : ThreeBlockGMA R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂) : Prop :=
  (∀ u v y, G.trace12 (G.path132 u v) y = G.trace13 u (G.path321 v y)) ∧
    (∀ u v y, G.trace12 (G.path132 u v) y = G.trace23 (G.path213 y u) v) ∧
    (∀ x w z, G.trace13 (G.path123 x w) z = G.trace12 x (G.path231 w z)) ∧
    (∀ x w z, G.trace13 (G.path123 x w) z = G.trace23 w (G.path312 z x))
/-- Four-step path-scalar associativity and rank-1 corner exchange in a `(1, 1, 1)` GMA. -/
@[expose] def IsPathAssociativeThreeBlock (G : ThreeBlockGMA R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂) : Prop :=
  (∀ v y x, G.path312 (G.path321 v y) x = G.trace12 x y • v) ∧
    (∀ x y u, G.path123 x (G.path213 y u) = G.trace12 x y • u) ∧
    (∀ u u' z, G.trace13 u z • u' = G.trace13 u' z • u) ∧
    (∀ x x' y, G.trace12 x y • x' = G.trace12 x' y • x)
/-- Partial reducibility ideal `I₁₂ = span(im t₁₂) ◁ R` of a `(1, 1, 1)` GMA. -/
@[expose] def reducibilityIdeal12 (G : ThreeBlockGMA R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂) : Ideal R :=
  Ideal.span (Set.range fun p : A₁₂ × A₂₁ ↦ G.trace12 p.1 p.2)
/-- Partial reducibility ideal `I₁₃ = span(im t₁₃) ◁ R` of a `(1, 1, 1)` GMA. -/
@[expose] def reducibilityIdeal13 (G : ThreeBlockGMA R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂) : Ideal R :=
  Ideal.span (Set.range fun p : A₁₃ × A₃₁ ↦ G.trace13 p.1 p.2)
/-- Partial reducibility ideal `I₂₃ = span(im t₂₃) ◁ R` of a `(1, 1, 1)` GMA. -/
@[expose] def reducibilityIdeal23 (G : ThreeBlockGMA R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂) : Ideal R :=
  Ideal.span (Set.range fun p : A₂₃ × A₃₂ ↦ G.trace23 p.1 p.2)
/-- Total reducibility ideal `I₁₂ ⊔ I₁₃ ⊔ I₂₃ ◁ R` of a `(1, 1, 1)` GMA. -/
@[expose] def totalThreeBlockRedIdeal (G : ThreeBlockGMA R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂) : Ideal R :=
  reducibilityIdeal12 G ⊔ reducibilityIdeal13 G ⊔ reducibilityIdeal23 G
/-- Composite reducible-path `R`-submodule `A₁₃ A₃₂ ≤ A₁₂` generated by `im(m₁₃₂)`. -/
@[expose] def reduciblePathSubmodule (G : ThreeBlockGMA R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂) :
    Submodule R A₁₂ :=
  Submodule.span R (Set.range fun p : A₁₃ × A₃₂ ↦ G.path132 p.1 p.2)
/-- Dual composite reducible-path `R`-submodule `A₂₃ A₃₁ ≤ A₂₁` generated by `im(m₂₃₁)`. -/
@[expose] def reduciblePathSubmodule21 (G : ThreeBlockGMA R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂) :
    Submodule R A₂₁ :=
  Submodule.span R (Set.range fun p : A₂₃ × A₃₁ ↦ G.path231 p.1 p.2)
/-- Generator membership in partial reducibility ideals and `reduciblePathSubmodule`. -/
theorem mem_partial_reducibility_and_path (G : ThreeBlockGMA R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂)
    (x : A₁₂) (y : A₂₁) (u : A₁₃) (z : A₃₁) (w : A₂₃) (v : A₃₂) :
    G.trace12 x y ∈ reducibilityIdeal12 G ∧ G.trace13 u z ∈ reducibilityIdeal13 G ∧
      G.trace23 w v ∈ reducibilityIdeal23 G ∧ G.path132 u v ∈ reduciblePathSubmodule G :=
  ⟨Ideal.subset_span ⟨(x, y), rfl⟩, Ideal.subset_span ⟨(u, z), rfl⟩,
   Ideal.subset_span ⟨(w, v), rfl⟩, Submodule.subset_span ⟨(u, v), rfl⟩⟩
/-- Pairing `reduciblePathSubmodule G` with `A₂₁` lands in `I₁₃ ⊓ I₂₃` under trace balance. -/
theorem trace12_reduciblePath_mem_inf {G : ThreeBlockGMA R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂}
    (hbal : IsTraceBalancedThreeBlock G) {s : A₁₂} (hs : s ∈ reduciblePathSubmodule G) (y : A₂₁) :
    reducibilityIdeal12 G ≤ totalThreeBlockRedIdeal G ∧
      G.trace12 s y ∈ reducibilityIdeal13 G ⊓ reducibilityIdeal23 G := by
  refine ⟨le_sup_of_le_left le_sup_left, Submodule.span_induction ?_ (by simp)
    (fun x₁ x₂ _ _ hx₁ hx₂ ↦ ?_) (fun r x _ hx ↦ ?_) hs⟩
  · rintro _ ⟨⟨u, v⟩, rfl⟩
    exact ⟨hbal.1 u v y ▸ Ideal.subset_span ⟨(u, G.path321 v y), rfl⟩,
      hbal.2.1 u v y ▸ Ideal.subset_span ⟨(G.path213 y u, v), rfl⟩⟩
  · rw [map_add, LinearMap.add_apply]
    exact (reducibilityIdeal13 G ⊓ reducibilityIdeal23 G).add_mem hx₁ hx₂
  · rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact (reducibilityIdeal13 G ⊓ reducibilityIdeal23 G).mul_mem_left r hx
/-- Five-factor loop identity for `t₁₂(m₁₃₂(u, v), y) * t₁₂(x, m₂₃₁(w, z))`. -/
theorem trace12_path132_mul_path231 {G : ThreeBlockGMA R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂}
    (hbal : IsTraceBalancedThreeBlock G) (hpath : IsPathAssociativeThreeBlock G)
    (u : A₁₃) (v : A₃₂) (y : A₂₁) (x : A₁₂) (w : A₂₃) (z : A₃₁) :
    G.trace12 (G.path132 u v) y * G.trace12 x (G.path231 w z) =
      G.trace12 x y * G.trace23 w v * G.trace13 u z := by
  have hmid : G.trace13 (G.path123 x w) (G.path321 v y) = G.trace12 x y * G.trace23 w v := by
    rw [hbal.2.2.2, hpath.1, map_smul, smul_eq_mul]
  have hexch := congrArg (fun t ↦ G.trace13 t z) (hpath.2.2.1 u (G.path123 x w) (G.path321 v y))
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hexch
  rw [hbal.1, ← hbal.2.2.1, hexch, hmid]
/-- Two-sided involutivity (`τ_{j,i} ∘ τ_{i,j} = id`) of `τ` across off-diagonal module pairs. -/
@[expose] def IsInvolutiveAntiMap (τ : UnitaryAntiInvolution R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂) : Prop :=
  Function.LeftInverse τ.swap21 τ.swap12 ∧ Function.RightInverse τ.swap21 τ.swap12 ∧
    Function.LeftInverse τ.swap31 τ.swap13 ∧ Function.LeftInverse τ.swap32 τ.swap23
/-- Complementary right-inverse law on `(1, 3)` and `(2, 3)` swap components of `τ`. -/
@[expose] def IsSymmetricBlockSwap (τ : UnitaryAntiInvolution R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂) : Prop :=
  Function.RightInverse τ.swap31 τ.swap13 ∧ Function.RightInverse τ.swap32 τ.swap23
/-- Polarized `U(3)` anti-involution compatibility between `G` and `τ`. -/
@[expose] def IsPolarizedU3 (G : ThreeBlockGMA R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂)
    (τ : UnitaryAntiInvolution R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂) : Prop :=
  (∀ u v, G.path231 (τ.swap32 v) (τ.swap13 u) = τ.swap12 (G.path132 u v)) ∧
    (∀ x y, G.trace12 (τ.swap21 y) (τ.swap12 x) = G.trace12 x y) ∧
    (∀ u z, G.trace13 (τ.swap31 z) (τ.swap13 u) = G.trace13 u z) ∧
    (∀ w v, G.trace23 (τ.swap32 v) (τ.swap23 w) = G.trace23 w v)
/-- Symmetry of `(x, x') ↦ t₁₂(x, τ₁₂(x'))` and `t₁₂(m₁₃₂(u, v), y) ^ 2 ∈ I₁₂ * I₂₃ * I₁₃`. -/
theorem polarized_symm_and_sq_mem_mul {G : ThreeBlockGMA R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂}
    {τ : UnitaryAntiInvolution R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂}
    (hbal : IsTraceBalancedThreeBlock G) (hpath : IsPathAssociativeThreeBlock G)
    (hinv : IsInvolutiveAntiMap τ) (hpol : IsPolarizedU3 G τ)
    (x x' : A₁₂) (u : A₁₃) (v : A₃₂) (y : A₂₁) :
    G.trace12 x (τ.swap12 x') = G.trace12 x' (τ.swap12 x) ∧
      (G.trace12 (G.path132 u v) y) ^ 2 =
        G.trace12 (τ.swap21 y) y * G.trace23 (τ.swap32 v) v * G.trace13 u (τ.swap13 u) ∧
      (G.trace12 (G.path132 u v) y) ^ 2 ∈
        reducibilityIdeal12 G * reducibilityIdeal23 G * reducibilityIdeal13 G := by
  have h1 := hpol.2.1 x (τ.swap12 x')
  rw [hinv.1 x'] at h1
  have hsq := trace12_path132_mul_path231 hbal hpath u v y (τ.swap21 y) (τ.swap32 v) (τ.swap13 u)
  rw [hpol.1 u v, hpol.2.1 (G.path132 u v) y, ← sq] at hsq
  exact ⟨h1.symm, hsq, hsq ▸ Ideal.mul_mem_mul
    (Ideal.mul_mem_mul (Ideal.subset_span ⟨(τ.swap21 y, y), rfl⟩)
      (Ideal.subset_span ⟨(τ.swap32 v, v), rfl⟩)) (Ideal.subset_span ⟨(u, τ.swap13 u), rfl⟩)⟩
/-- `τ.swap12` maps `reduciblePathSubmodule G` onto `reduciblePathSubmodule21 G`. -/
theorem swap12_maps_reduciblePath {G : ThreeBlockGMA R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂}
    {τ : UnitaryAntiInvolution R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂}
    (hinv : IsInvolutiveAntiMap τ) (hsym : IsSymmetricBlockSwap τ) (hpol : IsPolarizedU3 G τ) :
    Submodule.map τ.swap12 (reduciblePathSubmodule G) = reduciblePathSubmodule21 G ∧
      (∀ w : A₂₃, ∀ z : A₃₁, G.path231 w z ∈ reduciblePathSubmodule21 G) := by
  refine ⟨le_antisymm ?_ ?_, fun w z ↦ Submodule.subset_span ⟨(w, z), rfl⟩⟩
  · rw [Submodule.map_le_iff_le_comap, reduciblePathSubmodule, Submodule.span_le]
    rintro _ ⟨⟨u, v⟩, rfl⟩
    change τ.swap12 (G.path132 u v) ∈ reduciblePathSubmodule21 G
    rw [← hpol.1 u v]
    exact Submodule.subset_span ⟨(τ.swap32 v, τ.swap13 u), rfl⟩
  · rw [reduciblePathSubmodule21, Submodule.span_le]
    rintro _ ⟨⟨w, z⟩, rfl⟩
    refine ⟨G.path132 (τ.swap31 z) (τ.swap23 w), Submodule.subset_span ⟨(_, _), rfl⟩, ?_⟩
    rw [← hpol.1 (τ.swap31 z) (τ.swap23 w), hinv.2.2.2 w, hsym.1 z]
end ThreeBlockTheory
/-- Bilinear multiplication map `I →ₗ[R] J →ₗ[R] K` induced by an ideal inclusion `I * J ≤ K`. -/
@[expose] def idealPathMap {R : Type*} [CommRing R] {I J K : Ideal R} (hIJ : I * J ≤ K) :
    I →ₗ[R] J →ₗ[R] K :=
  LinearMap.mk₂ R (fun u v ↦ ⟨u.1 * v.1, hIJ (Ideal.mul_mem_mul u.2 v.2)⟩)
    (fun u₁ u₂ v ↦ Subtype.ext (add_mul u₁.1 u₂.1 v.1))
    (fun r u v ↦ Subtype.ext (mul_assoc r u.1 v.1))
    (fun u v₁ v₂ ↦ Subtype.ext (mul_add u.1 v₁.1 v₂.1))
    (fun r u v ↦ Subtype.ext (mul_left_comm u.1 r v.1))
/-- Bilinear scalar multiplication pairing `I →ₗ[R] J →ₗ[R] R` on ideals of `R`. -/
@[expose] def idealTraceMap {R : Type*} [CommRing R] (I J : Ideal R) : I →ₗ[R] J →ₗ[R] R :=
  LinearMap.mk₂ R (fun u v ↦ u.1 * v.1)
    (fun u₁ u₂ v ↦ add_mul u₁.1 u₂.1 v.1) (fun r u v ↦ mul_assoc r u.1 v.1)
    (fun u v₁ v₂ ↦ mul_add u.1 v₁.1 v₂.1) (fun r u v ↦ mul_left_comm u.1 r v.1)
/-- Inclusion criterion `Ideal.span {a} * Ideal.span {b} ≤ Ideal.span {c}` from `c ∣ a * b`. -/
theorem span_mul_span_le {R : Type*} [CommRing R] {a b c : R} (h : c ∣ a * b) :
    Ideal.span ({a} : Set R) * Ideal.span ({b} : Set R) ≤ Ideal.span ({c} : Set R) := by
  rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
  exact Ideal.mem_span_singleton.mpr h
/-- Canonical `(1, 1, 1)` subring-lattice GMA attached to six ideals `J_{i, j} ◁ R`. -/
@[expose] def idealLatticeThreeBlockGMA {R : Type*} [CommRing R] (J₁₂ J₂₁ J₁₃ J₃₁ J₂₃ J₃₂ : Ideal R)
    (h132 : J₁₃ * J₃₂ ≤ J₁₂) (h231 : J₂₃ * J₃₁ ≤ J₂₁) (h123 : J₁₂ * J₂₃ ≤ J₁₃)
    (h321 : J₃₂ * J₂₁ ≤ J₃₁) (h213 : J₂₁ * J₁₃ ≤ J₂₃) (h312 : J₃₁ * J₁₂ ≤ J₃₂) :
    ThreeBlockGMA R J₁₂ J₂₁ J₁₃ J₃₁ J₂₃ J₃₂ :=
  ⟨idealPathMap h132, idealPathMap h231, idealPathMap h123, idealPathMap h321, idealPathMap h213,
   idealPathMap h312, idealTraceMap J₁₂ J₂₁, idealTraceMap J₁₃ J₃₁, idealTraceMap J₂₃ J₃₂⟩
@[scoped simp] theorem idealTraceMap_apply {R : Type*} [CommRing R] (I J : Ideal R) (u : I)
    (v : J) : idealTraceMap I J u v = u.1 * v.1 := rfl
/-- Span identity `span(im(idealTraceMap I J)) = I * J` and commutativity of `idealPathMap`. -/
theorem span_idealTraceMap_and_pathMap_comm {R : Type*} [CommRing R]
    (I J K : Ideal R) (hIJ : I * J ≤ K) (hJI : J * I ≤ K) (u : I) (v : J) :
    Ideal.span (Set.range fun p : I × J ↦ idealTraceMap I J p.1 p.2) = I * J ∧
      (idealPathMap hIJ u v : R) = (idealPathMap hJI v u : R) := by
  refine ⟨le_antisymm (Ideal.span_le.mpr ?_) (Ideal.mul_le.mpr fun a ha b hb ↦
    Ideal.subset_span ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩), mul_comm u.1 v.1⟩
  rintro _ ⟨⟨x, y⟩, rfl⟩
  exact Ideal.mul_mem_mul x.2 y.2
/-- Ideal-lattice `(1, 1, 1)` GMA satisfies trace-balance and path-associativity. -/
theorem idealLatticeThreeBlockGMA_balanced {R : Type*} [CommRing R]
    (J₁₂ J₂₁ J₁₃ J₃₁ J₂₃ J₃₂ : Ideal R)
    (h132 : J₁₃ * J₃₂ ≤ J₁₂) (h231 : J₂₃ * J₃₁ ≤ J₂₁) (h123 : J₁₂ * J₂₃ ≤ J₁₃)
    (h321 : J₃₂ * J₂₁ ≤ J₃₁) (h213 : J₂₁ * J₁₃ ≤ J₂₃) (h312 : J₃₁ * J₁₂ ≤ J₃₂) :
    IsTraceBalancedThreeBlock
      (idealLatticeThreeBlockGMA J₁₂ J₂₁ J₁₃ J₃₁ J₂₃ J₃₂ h132 h231 h123 h321 h213 h312) ∧
    IsPathAssociativeThreeBlock
      (idealLatticeThreeBlockGMA J₁₂ J₂₁ J₁₃ J₃₁ J₂₃ J₃₂ h132 h231 h123 h321 h213 h312) :=
  ⟨⟨fun u v y ↦ mul_assoc u.1 v.1 y.1,
    fun u v y ↦ show u.1 * v.1 * y.1 = y.1 * u.1 * v.1 by ring,
    fun x w z ↦ mul_assoc x.1 w.1 z.1,
    fun x w z ↦ show x.1 * w.1 * z.1 = w.1 * (z.1 * x.1) by ring⟩,
   ⟨fun v y x ↦ Subtype.ext (show v.1 * y.1 * x.1 = x.1 * y.1 * v.1 by ring),
    fun x y u ↦ Subtype.ext (mul_assoc x.1 y.1 u.1).symm,
    fun u u' z ↦ Subtype.ext (show u.1 * z.1 * u'.1 = u'.1 * z.1 * u.1 by ring),
    fun x x' y ↦ Subtype.ext (show x.1 * y.1 * x'.1 = x'.1 * y.1 * x.1 by ring)⟩⟩
/-- Partial reducibility ideals of `idealLatticeThreeBlockGMA` equal `J_{i, j} * J_{j, i}`. -/
theorem idealLatticeThreeBlockGMA_ideals {R : Type*} [CommRing R]
    (J₁₂ J₂₁ J₁₃ J₃₁ J₂₃ J₃₂ : Ideal R)
    (h132 : J₁₃ * J₃₂ ≤ J₁₂) (h231 : J₂₃ * J₃₁ ≤ J₂₁) (h123 : J₁₂ * J₂₃ ≤ J₁₃)
    (h321 : J₃₂ * J₂₁ ≤ J₃₁) (h213 : J₂₁ * J₁₃ ≤ J₂₃) (h312 : J₃₁ * J₁₂ ≤ J₃₂) :
    reducibilityIdeal12
      (idealLatticeThreeBlockGMA J₁₂ J₂₁ J₁₃ J₃₁ J₂₃ J₃₂ h132 h231 h123 h321 h213 h312) =
      J₁₂ * J₂₁ ∧
    reducibilityIdeal13
      (idealLatticeThreeBlockGMA J₁₂ J₂₁ J₁₃ J₃₁ J₂₃ J₃₂ h132 h231 h123 h321 h213 h312) =
      J₁₃ * J₃₁ ∧
    reducibilityIdeal23
      (idealLatticeThreeBlockGMA J₁₂ J₂₁ J₁₃ J₃₁ J₂₃ J₃₂ h132 h231 h123 h321 h213 h312) =
      J₂₃ * J₃₂ := by
  have hsp : ∀ I J : Ideal R,
      Ideal.span (Set.range fun p : I × J ↦ idealTraceMap I J p.1 p.2) = I * J := fun I J ↦
    (span_idealTraceMap_and_pathMap_comm I J ⊤ le_top le_top 0 0).1
  exact ⟨hsp J₁₂ J₂₁, hsp J₁₃ J₃₁, hsp J₂₃ J₃₂⟩
/-! ### Section 3: Multi-Component Reduced Hecke Algebras and Congruence Ideal Duality -/
/-- Multi-component reduced Hecke `𝒪`-algebra inside `Fin m → 𝒪` equipped with `congIdeal ◁ 𝒪`. -/
structure MultiCompHeckeAlgebra (m : ℕ) (𝒪 : Type*) [CommRing 𝒪] where
  /-- Underlying `𝒪`-subalgebra `T ≤ Fin m → 𝒪`. -/
  subalg : Subalgebra 𝒪 (Fin m → 𝒪)
  /-- Congruence ideal `I ◁ 𝒪` modulo which components are residually unified. -/
  congIdeal : Ideal 𝒪
/-- Extensionality for `MultiCompHeckeAlgebra`. -/
@[scoped ext] theorem multiCompHeckeAlgebra_ext {m : ℕ} {𝒪 : Type*} [CommRing 𝒪]
    {H₁ H₂ : MultiCompHeckeAlgebra m 𝒪} (hs : H₁.subalg = H₂.subalg)
    (hc : H₁.congIdeal = H₂.congIdeal) : H₁ = H₂ :=
  match H₁, H₂, hs, hc with | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl
/-- Evaluation `𝒪`-algebra homomorphism `π_c : T →ₐ[𝒪] 𝒪` at minimal-prime component `c`. -/
@[expose] def heckeCompProj {m : ℕ} {𝒪 : Type*} [CommRing 𝒪]
    (H : MultiCompHeckeAlgebra m 𝒪) (c : Fin m) : H.subalg →ₐ[𝒪] 𝒪 :=
  (Pi.evalAlgHom 𝒪 (fun _ : Fin m ↦ 𝒪) c).comp H.subalg.val
@[scoped simp] theorem heckeCompProj_apply {m : ℕ} {𝒪 : Type*} [CommRing 𝒪]
    (H : MultiCompHeckeAlgebra m 𝒪) (c : Fin m) (f : H.subalg) : heckeCompProj H c f = f.1 c := rfl
/-- Minimal-prime component kernel `𝔭_c = ker(π_c) ◁ T` inside `H.subalg`. -/
@[expose] def heckeMinPrimeKer {m : ℕ} {𝒪 : Type*} [CommRing 𝒪]
    (H : MultiCompHeckeAlgebra m 𝒪) (c : Fin m) : Ideal H.subalg :=
  RingHom.ker (heckeCompProj H c).toRingHom
/-- Predicate that all components of every `f : H.subalg` agree modulo `H.congIdeal`. -/
@[expose] def IsCongruentModIdeal {m : ℕ} {𝒪 : Type*} [CommRing 𝒪]
    (H : MultiCompHeckeAlgebra m 𝒪) : Prop :=
  ∀ f : H.subalg, ∀ c₁ c₂ : Fin m, f.1 c₁ - f.1 c₂ ∈ H.congIdeal
/-- Isolated single-component congruence ideal `I_cong(H, c₀) = {r ∈ 𝒪 | r · e_{c₀} ∈ T} ◁ 𝒪`. -/
@[expose] def isolatedCongIdeal {m : ℕ} {𝒪 : Type*} [CommRing 𝒪]
    (H : MultiCompHeckeAlgebra m 𝒪) (c₀ : Fin m) : Ideal 𝒪 where
  carrier := {r : 𝒪 | (fun c : Fin m ↦ if c = c₀ then r else 0) ∈ H.subalg}
  add_mem' {r₁ r₂} hr₁ hr₂ := by
    change (fun c : Fin m ↦ if c = c₀ then r₁ + r₂ else 0) ∈ H.subalg
    rw [show (fun c : Fin m ↦ if c = c₀ then r₁ + r₂ else 0) =
      (fun c ↦ if c = c₀ then r₁ else 0) + (fun c ↦ if c = c₀ then r₂ else 0) from
        funext fun c ↦ if hc : c = c₀ then by simp [hc] else by simp [hc]]
    exact H.subalg.add_mem hr₁ hr₂
  zero_mem' := by
    change (fun c : Fin m ↦ if c = c₀ then (0 : 𝒪) else 0) ∈ H.subalg
    rw [show (fun c : Fin m ↦ if c = c₀ then (0 : 𝒪) else 0) = 0 from funext fun _ ↦ by simp]
    exact H.subalg.zero_mem
  smul_mem' s {r} hr := by
    change (fun c : Fin m ↦ if c = c₀ then s • r else 0) ∈ H.subalg
    rw [show (fun c : Fin m ↦ if c = c₀ then s • r else 0) =
      algebraMap 𝒪 (Fin m → 𝒪) s * (fun c ↦ if c = c₀ then r else 0) from
        funext fun c ↦ if hc : c = c₀ then by simp [hc] else by simp [hc]]
    exact H.subalg.mul_mem (H.subalg.algebraMap_mem s) hr
private theorem pow_eq_zero_domain {R : Type*} [CommRing R] [IsDomain R] {x : R} :
    ∀ {n : ℕ}, x ^ n = 0 → x = 0
  | 0, h => by simp at h
  | n + 1, h => (mul_eq_zero.mp (pow_succ x n ▸ h)).elim pow_eq_zero_domain id
/-- Minimal-prime separation, primality of component kernels over a domain, and reducedness. -/
theorem heckeMinPrime_separation_and_prime {m : ℕ} {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    (H : MultiCompHeckeAlgebra m 𝒪) (c : Fin m) :
    (Finset.univ : Finset (Fin m)).inf (heckeMinPrimeKer H) = ⊥ ∧
      (heckeMinPrimeKer H c).IsPrime ∧ (∀ f : H.subalg, ∀ n : ℕ, f ^ n = 0 → f = 0) :=
  ⟨eq_bot_iff.mpr fun _ hf ↦ Ideal.mem_bot.mpr (Subtype.ext (funext fun i ↦
      Finset.inf_le (f := heckeMinPrimeKer H) (Finset.mem_univ i) hf)),
    RingHom.ker_isPrime (heckeCompProj H c).toRingHom,
    fun f _ hfn ↦ Subtype.ext (funext fun i ↦
      pow_eq_zero_domain (by simpa using congrArg (fun g : H.subalg ↦ g.1 i) hfn))⟩
/-- Residual unification mod `H.congIdeal` and `isolatedCongIdeal H c₀ ≤ H.congIdeal` (`2 ≤ m`). -/
theorem quotient_unification_and_isolated_le {m : ℕ} {𝒪 : Type*} [CommRing 𝒪]
    {H : MultiCompHeckeAlgebra m 𝒪} (hm : 2 ≤ m) (hcong : IsCongruentModIdeal H)
    (f : H.subalg) (c₀ c₁ : Fin m) :
    Ideal.Quotient.mk H.congIdeal (heckeCompProj H c₀ f) =
        Ideal.Quotient.mk H.congIdeal (heckeCompProj H c₁ f) ∧
      isolatedCongIdeal H c₀ ≤ H.congIdeal := by
  refine ⟨Ideal.Quotient.eq.mpr (hcong f c₀ c₁), fun r hr ↦ ?_⟩
  let d : Fin m := if c₀.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hd : c₀ ≠ d := fun hcd ↦ by
    have hv := congrArg Fin.val hcd
    by_cases h0 : c₀.val = 0
    · simp [d, h0] at hv
    · simp [d, h0] at hv
  simpa [Ne.symm hd] using hcong ⟨fun c ↦ if c = c₀ then r else 0, hr⟩ c₀ d
private theorem const_mem_subalg {m : ℕ} {𝒪 : Type*} [CommRing 𝒪]
    (S : Subalgebra 𝒪 (Fin m → 𝒪)) (r : 𝒪) : (fun _ : Fin m ↦ r) ∈ S := by
  rw [show (fun _ : Fin m ↦ r) = algebraMap 𝒪 (Fin m → 𝒪) r from funext fun _ ↦ by simp]
  exact S.algebraMap_mem r
/-- Ribet–Takahashi congruence-ideal duality `{r | (r, 0) ∈ T} = {r | (0, r) ∈ T} = π₀(ker π₁)`. -/
theorem isolatedCongIdeal_two_duality {𝒪 : Type*} [CommRing 𝒪] (H : MultiCompHeckeAlgebra 2 𝒪) :
    isolatedCongIdeal H 0 = isolatedCongIdeal H 1 ∧
      (∀ r : 𝒪, r ∈ isolatedCongIdeal H 0 ↔
        ∃ f ∈ heckeMinPrimeKer H 1, heckeCompProj H 0 f = r) := by
  have hflip : ∀ i j : Fin 2, i ≠ j → ∀ r : 𝒪,
      r ∈ isolatedCongIdeal H i → r ∈ isolatedCongIdeal H j := fun i j hij r hri ↦ by
    change (fun c : Fin 2 ↦ if c = j then r else 0) ∈ H.subalg
    rw [show (fun c : Fin 2 ↦ if c = j then r else 0) =
        (fun _ ↦ r) - (fun c ↦ if c = i then r else 0) from funext fun c ↦ by
      by_cases hci : c = i
      · subst hci
        simp [hij]
      · have hcj : c = j := Fin.ext (by omega)
        subst hcj
        simp [hij.symm]]
    exact H.subalg.sub_mem (const_mem_subalg H.subalg r) hri
  refine ⟨Ideal.ext fun r ↦ ⟨hflip 0 1 (by decide) r, hflip 1 0 (by decide) r⟩, fun r ↦
    ⟨fun hr ↦ ⟨⟨fun c ↦ if c = 0 then r else 0, hr⟩, by simp [heckeMinPrimeKer], rfl⟩, ?_⟩⟩
  rintro ⟨f, hf1, rfl⟩
  change (fun c : Fin 2 ↦ if c = 0 then f.1 0 else 0) ∈ H.subalg
  have hf1_zero : f.1 1 = 0 := hf1
  rw [show (fun c : Fin 2 ↦ if c = 0 then f.1 0 else 0) = f.1 from funext fun c ↦ by
    fin_cases c
    · simp
    · simp [hf1_zero]]
  exact f.2
/-- Canonical `m`-component fiber-product Hecke algebra unified modulo `I ◁ 𝒪`. -/
@[expose] def fiberProductHeckeAlgebra (m : ℕ) {𝒪 : Type*} [CommRing 𝒪] (I : Ideal 𝒪) :
    MultiCompHeckeAlgebra m 𝒪 where
  subalg :=
    { carrier := {f : Fin m → 𝒪 | ∀ c₁ c₂ : Fin m, f c₁ - f c₂ ∈ I},
      mul_mem' := fun {f g} hf hg c₁ c₂ ↦
        (show f c₁ * g c₁ - f c₂ * g c₂ = (f c₁ - f c₂) * g c₁ + f c₂ * (g c₁ - g c₂) by ring) ▸
          I.add_mem (I.mul_mem_right (g c₁) (hf c₁ c₂)) (I.mul_mem_left (f c₂) (hg c₁ c₂)),
      one_mem' := fun _ _ ↦ by simp,
      add_mem' := fun {f g} hf hg c₁ c₂ ↦
        (show (f c₁ + g c₁) - (f c₂ + g c₂) = (f c₁ - f c₂) + (g c₁ - g c₂) by ring) ▸
          I.add_mem (hf c₁ c₂) (hg c₁ c₂),
      zero_mem' := fun _ _ ↦ by simp,
      algebraMap_mem' := fun _ _ _ ↦ by simp }
  congIdeal := I
private theorem singleComp_mem_fiber {n : ℕ} {𝒪 : Type*} [CommRing 𝒪] (J : Ideal 𝒪)
    (d₀ : Fin n) {r : 𝒪} (hr : r ∈ J) :
    (fun c : Fin n ↦ if c = d₀ then r else 0) ∈ (fiberProductHeckeAlgebra n J).subalg := by
  intro c₁ c₂
  by_cases h1 : c₁ = d₀
  · exact if h2 : c₂ = d₀ then by simp [h1, h2] else by simpa [h1, h2] using hr
  · exact if h2 : c₂ = d₀ then by simpa [h1, h2] using J.neg_mem hr else by simp [h1, h2]
/-- Exact congruence-ideal recovery and projection surjectivity on `fiberProductHeckeAlgebra`. -/
theorem fiberProductHeckeAlgebra_exact_duality {m : ℕ} {𝒪 : Type*} [CommRing 𝒪]
    (hm : 2 ≤ m) (I : Ideal 𝒪) (c₀ : Fin m) :
    IsCongruentModIdeal (fiberProductHeckeAlgebra m I) ∧
      Function.Surjective (heckeCompProj (fiberProductHeckeAlgebra m I) c₀) ∧
      isolatedCongIdeal (fiberProductHeckeAlgebra m I) c₀ = I := by
  have hcong : IsCongruentModIdeal (fiberProductHeckeAlgebra m I) := fun f c₁ c₂ ↦ f.2 c₁ c₂
  exact ⟨hcong, fun r ↦ ⟨⟨algebraMap 𝒪 (Fin m → 𝒪) r,
    (fiberProductHeckeAlgebra m I).subalg.algebraMap_mem r⟩, by simp [heckeCompProj]⟩,
    le_antisymm (quotient_unification_and_isolated_le hm hcong 0 c₀ c₀).2
      (fun r hr ↦ singleComp_mem_fiber I c₀ hr)⟩
/-- Two-component fiber-product subalgebra characterization via `isolatedCongIdeal`. -/
theorem twoComp_subalg_eq_fiberProduct_iff {𝒪 : Type*} [CommRing 𝒪]
    (H₂ : MultiCompHeckeAlgebra 2 𝒪) :
    H₂.subalg = (fiberProductHeckeAlgebra 2 H₂.congIdeal).subalg ↔
      IsCongruentModIdeal H₂ ∧ H₂.congIdeal ≤ isolatedCongIdeal H₂ 0 := by
  refine ⟨fun heq ↦ ⟨fun f c₁ c₂ ↦ (heq ▸ f.2 : f.1 ∈ (fiberProductHeckeAlgebra 2 _).subalg) c₁ c₂,
    fun r hr ↦ ?_⟩, fun ⟨hc2, hle⟩ ↦ Subalgebra.ext fun f ↦ ⟨fun hf ↦ hc2 ⟨f, hf⟩, fun hf ↦ ?_⟩⟩
  · change (fun c : Fin 2 ↦ if c = 0 then r else 0) ∈ H₂.subalg
    rw [heq]
    exact singleComp_mem_fiber H₂.congIdeal 0 hr
  · rw [show f = (fun c : Fin 2 ↦ if c = 0 then f 0 - f 1 else 0) + (fun _ ↦ f 1) from
      funext fun c ↦ by
        fin_cases c
        · simp
        · simp]
    exact H₂.subalg.add_mem (hle (hf 0 1)) (const_mem_subalg H₂.subalg (f 1))
/-! ### Section 4: Bellaïche–Ribet Congruence Filtration and Multi-Prime Faithfulness -/
section CongruenceFiltrationGeneral
variable {R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂ : Type*} [CommRing R]
  [AddCommGroup A₁₂] [Module R A₁₂] [AddCommGroup A₂₁] [Module R A₂₁]
  [AddCommGroup A₁₃] [Module R A₁₃] [AddCommGroup A₃₁] [Module R A₃₁]
  [AddCommGroup A₂₃] [Module R A₂₃] [AddCommGroup A₃₂] [Module R A₃₂]
/-- Bellaïche's `n`-th congruence filtration step `F^n A₁₂ = A₁₃ A₃₂ + I^n · A₁₂ ≤ A₁₂`. -/
@[expose] def congruenceFiltration (G : ThreeBlockGMA R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂)
    (I : Ideal R) (n : ℕ) : Submodule R A₁₂ := reduciblePathSubmodule G ⊔ (I ^ n • ⊤)
/-- Dual `n`-th congruence filtration step `F^n A₂₁ = A₂₃ A₃₁ + I^n · A₂₁ ≤ A₂₁`. -/
@[expose] def congruenceFiltration21 (G : ThreeBlockGMA R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂)
    (I : Ideal R) (n : ℕ) : Submodule R A₂₁ := reduciblePathSubmodule21 G ⊔ (I ^ n • ⊤)
@[scoped simp] theorem congruenceFiltration_zero (G : ThreeBlockGMA R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂)
    (I : Ideal R) : congruenceFiltration G I 0 = ⊤ := by simp [congruenceFiltration]
@[scoped simp] theorem congruenceFiltration21_zero (G : ThreeBlockGMA R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂)
    (I : Ideal R) : congruenceFiltration21 G I 0 = ⊤ := by simp [congruenceFiltration21]
/-- Antitonicity `F^n A₁₂ ≤ F^m A₁₂` (`m ≤ n`) and polarized `τ`-isomorphism of quotients. -/
theorem congruenceFiltration_polarizedEquiv
    (G : ThreeBlockGMA R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂) (I : Ideal R) {m n : ℕ} (hmn : m ≤ n) :
    reduciblePathSubmodule G ≤ congruenceFiltration G I n ∧
      I ^ n • (⊤ : Submodule R A₁₂) ≤ congruenceFiltration G I n ∧
      congruenceFiltration G I n ≤ congruenceFiltration G I m ∧
      (∀ τ : UnitaryAntiInvolution R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂,
        IsInvolutiveAntiMap τ → IsSymmetricBlockSwap τ → IsPolarizedU3 G τ →
        Nonempty ((A₁₂ ⧸ congruenceFiltration G I n) ≃ₗ[R]
          (A₂₁ ⧸ congruenceFiltration21 G I n))) := by
  refine ⟨le_sup_left, le_sup_right,
    sup_le_sup_left (Submodule.smul_mono_left (Ideal.pow_le_pow_right hmn)) _,
    fun τ hinv hsym hpol ↦ ?_⟩
  let e12 : A₁₂ ≃ₗ[R] A₂₁ :=
    { τ.swap12 with invFun := τ.swap21, left_inv := hinv.1, right_inv := hinv.2.1 }
  have hall : Submodule.map (e12 : A₁₂ →ₗ[R] A₂₁) (congruenceFiltration G I n) =
      congruenceFiltration21 G I n := by
    change Submodule.map τ.swap12 (reduciblePathSubmodule G ⊔ (I ^ n • ⊤)) =
      reduciblePathSubmodule21 G ⊔ (I ^ n • ⊤)
    rw [Submodule.map_sup, (swap12_maps_reduciblePath hinv hsym hpol).1, Submodule.map_smul'',
      show Submodule.map τ.swap12 ⊤ = (⊤ : Submodule R A₂₁) from
        eq_top_iff.mpr fun y _ ↦ ⟨τ.swap21 y, Submodule.mem_top, hinv.2.1 y⟩]
  exact ⟨Submodule.Quotient.equiv _ _ e12 hall⟩
private theorem trace12_smul_top_mem {G : ThreeBlockGMA R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂}
    {I : Ideal R} {a e : ℕ} (h12 : reducibilityIdeal12 G ≤ I ^ a)
    (y : A₂₁) {z : A₁₂} (hz : z ∈ I ^ e • (⊤ : Submodule R A₁₂)) :
    G.trace12 z y ∈ I ^ (a + e) := by
  refine Submodule.smul_induction_on hz (fun r hr x _ ↦ ?_) (fun x₁ x₂ hx₁ hx₂ ↦ ?_)
  · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, add_comm a e, pow_add]
    exact Ideal.mul_mem_mul hr (h12 (Ideal.subset_span ⟨(x, y), rfl⟩))
  · rw [map_add, LinearMap.add_apply]
    exact (I ^ (a + e)).add_mem hx₁ hx₂
/-- Canonical ring homomorphism from `R ⧸ (I ^ n)` into `Module.End R (A₁₂ ⧸ F^n A₁₂)`. -/
@[expose] def quotCongAction (G : ThreeBlockGMA R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂) (I : Ideal R) (n : ℕ) :
    (R ⧸ (I ^ n)) →+* Module.End R (A₁₂ ⧸ congruenceFiltration G I n) :=
  Ideal.Quotient.lift (I ^ n)
    { toFun := fun r ↦ { toFun := (r • ·), map_add' := smul_add r, map_smul' := smul_comm r },
      map_one' := LinearMap.ext (one_smul R),
      map_mul' := fun r₁ r₂ ↦ LinearMap.ext (mul_smul r₁ r₂),
      map_zero' := LinearMap.ext (zero_smul R),
      map_add' := fun r₁ r₂ ↦ LinearMap.ext (add_smul r₁ r₂) }
    (fun _ hr ↦ LinearMap.ext fun q ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact (Submodule.Quotient.mk_eq_zero _).mpr
        (Submodule.mem_sup_right (Submodule.smul_mem_smul hr Submodule.mem_top)))
/-- Cyclic `R`-linear map `(R ⧸ (I ^ n)) →ₗ[R] (A₁₂ ⧸ congruenceFiltration G I n)` at `x₀ ∈ A₁₂`. -/
@[expose] def cyclicCongEmbedding (G : ThreeBlockGMA R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂)
    (I : Ideal R) (n : ℕ) (x₀ : A₁₂) :
    (R ⧸ (I ^ n)) →ₗ[R] (A₁₂ ⧸ congruenceFiltration G I n) :=
  (I ^ n).liftQ ((congruenceFiltration G I n).mkQ.comp (LinearMap.toSpanSingleton R A₁₂ x₀))
    (fun r hr ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_sup_right (Submodule.smul_mem_smul hr Submodule.mem_top))
@[scoped simp] theorem cyclicCongEmbedding_mk (G : ThreeBlockGMA R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂)
    (I : Ideal R) (n : ℕ) (x₀ : A₁₂) (r : R) :
    cyclicCongEmbedding G I n x₀ (Ideal.Quotient.mk (I ^ n) r) =
      Submodule.Quotient.mk (r • x₀) :=
  rfl
/-- **Bellaïche's Congruence Exponent and Faithfulness Theorem**: `Ann_R(A₁₂ ⧸ A₁₃ A₃₂) ≤ I ^ e`,
`Ann_R(A₁₂ ⧸ F^e A₁₂) = I ^ e`, and faithful `R ⧸ I ^ e` action and cyclic embedding. -/
theorem bellaiche_congruence_faithfulness {G : ThreeBlockGMA R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂}
    {I : Ideal R} {a e : ℕ} (h12 : reducibilityIdeal12 G ≤ I ^ a)
    (hind : ∀ w ∈ reduciblePathSubmodule G, ∀ y : A₂₁, G.trace12 w y ∈ I ^ (a + e)) {x₀ : A₁₂}
    {y₀ : A₂₁} (hcanc : ∀ r : R, r * G.trace12 x₀ y₀ ∈ I ^ (a + e) → r ∈ I ^ e) :
    Module.annihilator R (A₁₂ ⧸ reduciblePathSubmodule G) ≤ I ^ e ∧
      Module.annihilator R (A₁₂ ⧸ congruenceFiltration G I e) = I ^ e ∧
      Function.Injective (quotCongAction G I e) ∧
      Function.Injective (cyclicCongEmbedding G I e x₀) := by
  have horbit : ∀ r : R, r • x₀ ∈ congruenceFiltration G I e → r ∈ I ^ e := fun r hr ↦ by
    rcases Submodule.mem_sup.mp hr with ⟨w, hw, z, hz, hwz⟩
    have heq : r * G.trace12 x₀ y₀ = G.trace12 w y₀ + G.trace12 z y₀ := by
      rw [← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul, ← hwz, map_add, LinearMap.add_apply]
    exact hcanc r (heq ▸ (I ^ (a + e)).add_mem (hind w hw y₀) (trace12_smul_top_mem h12 y₀ hz))
  have hmk_eq {r₁ r₂ : R} (hq : (Submodule.Quotient.mk (r₁ • x₀) :
      A₁₂ ⧸ congruenceFiltration G I e) = Submodule.Quotient.mk (r₂ • x₀)) :
      Ideal.Quotient.mk (I ^ e) r₁ = Ideal.Quotient.mk _ r₂ := by
    rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, ← sub_smul] at hq
    exact Ideal.Quotient.eq.mpr (horbit _ ((Submodule.Quotient.mk_eq_zero _).mp hq))
  refine ⟨fun r hr ↦ ?_,
    le_antisymm (fun r hr ↦ ?_) (fun _ hr ↦ Module.mem_annihilator.mpr fun q ↦ ?_),
    fun q₁ q₂ hq ↦ ?_, fun q₁ q₂ hq ↦ ?_⟩
  · have hkx := Module.mem_annihilator.mp hr (Submodule.Quotient.mk x₀)
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hkx
    exact horbit r (Submodule.mem_sup_left hkx)
  · have hkx := Module.mem_annihilator.mp hr (Submodule.Quotient.mk x₀)
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hkx
    exact horbit r hkx
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.mem_sup_right (Submodule.smul_mem_smul hr Submodule.mem_top))
  · obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
    obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
    exact hmk_eq (LinearMap.congr_fun hq (Submodule.Quotient.mk x₀))
  · obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
    obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
    exact hmk_eq hq
/-- Bijectivity of `cyclicCongEmbedding` when `A₁₂` is spanned by `x₀` over `R`. -/
theorem cyclicCongEmbedding_bijective_of_span {G : ThreeBlockGMA R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂}
    {I : Ideal R} {a e : ℕ} (h12 : reducibilityIdeal12 G ≤ I ^ a)
    (hind : ∀ w ∈ reduciblePathSubmodule G, ∀ y : A₂₁, G.trace12 w y ∈ I ^ (a + e)) {x₀ : A₁₂}
    {y₀ : A₂₁} (hcanc : ∀ r : R, r * G.trace12 x₀ y₀ ∈ I ^ (a + e) → r ∈ I ^ e)
    (hspan : Submodule.span R ({x₀} : Set A₁₂) = ⊤) :
    Function.Bijective (cyclicCongEmbedding G I e x₀) ∧
      (I ^ e • (⊤ : Submodule R A₁₂) ≤ reduciblePathSubmodule G →
        congruenceFiltration G I e = reduciblePathSubmodule G) := by
  refine ⟨⟨(bellaiche_congruence_faithfulness h12 hind hcanc).2.2.2, fun q ↦ ?_⟩, sup_eq_left.mpr⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rcases Submodule.mem_span_singleton.mp (hspan.symm ▸ Submodule.mem_top : x ∈ _) with ⟨r, rfl⟩
  exact ⟨Ideal.Quotient.mk (I ^ e) r, cyclicCongEmbedding_mk G I e x₀ r⟩
/-- Graded filtration step map `(R ⧸ I) →ₗ[R] F^k A₁₂ ⧸ (F^{k+1} A₁₂ ∩ F^k A₁₂)`. -/
@[expose] def gradedStepEmbedding (G : ThreeBlockGMA R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂) (I : Ideal R)
    {ϖ : R} (hϖ : ϖ ∈ I) (k : ℕ) (x₀ : A₁₂) :
    (R ⧸ I) →ₗ[R] (↥(congruenceFiltration G I k) ⧸
      (congruenceFiltration G I (k + 1)).comap (congruenceFiltration G I k).subtype) :=
  I.liftQ
    { toFun := fun r ↦ Submodule.Quotient.mk ⟨(r * ϖ ^ k) • x₀, Submodule.mem_sup_right
        (Submodule.smul_mem_smul (Ideal.mul_mem_left _ r (Ideal.pow_mem_pow hϖ k))
          Submodule.mem_top)⟩,
      map_add' := fun _ _ ↦ by
        rw [← Submodule.Quotient.mk_add]
        refine congrArg _ (Subtype.ext ?_)
        rw [Submodule.coe_add]
        dsimp only
        rw [add_mul, add_smul],
      map_smul' := fun _ _ ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← Submodule.Quotient.mk_smul]
        refine congrArg _ (Subtype.ext ?_)
        rw [SetLike.val_smul]
        dsimp only
        rw [mul_assoc, mul_smul] }
    (fun _ hr ↦ by
      change Submodule.Quotient.mk _ = 0
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
        congruenceFiltration, pow_succ, mul_comm _ I]
      exact Submodule.mem_sup_right
        (Submodule.smul_mem_smul (Ideal.mul_mem_mul hr (Ideal.pow_mem_pow hϖ k)) Submodule.mem_top))
/-- Partial product `∏_{i.val < k} J_i` of an `m`-component family of congruence ideals. -/
@[expose] def partialCongIdealProd {m : ℕ} (J : Fin m → Ideal R) (k : ℕ) : Ideal R :=
  ((Finset.univ : Finset (Fin m)).filter fun i ↦ i.val < k).prod J
/-- Multi-component congruence filtration `M_k = A₁₃ A₃₂ + (∏_{i < k} J_i) · A₁₂ ≤ A₁₂`. -/
@[expose] def multiCompFiltration {m : ℕ} (G : ThreeBlockGMA R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂)
    (J : Fin m → Ideal R) (k : ℕ) : Submodule R A₁₂ :=
  reduciblePathSubmodule G ⊔ (partialCongIdealProd J k • ⊤)
@[scoped simp] theorem multiCompFiltration_zero {m : ℕ}
    (G : ThreeBlockGMA R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂) (J : Fin m → Ideal R) :
    multiCompFiltration G J 0 = ⊤ := by simp [multiCompFiltration, partialCongIdealProd]
private theorem filter_lt_succ_eq_insert {m : ℕ} (i : Fin m) :
    ((Finset.univ : Finset (Fin m)).filter fun j ↦ j.val < i.val + 1) =
      insert i ((Finset.univ : Finset (Fin m)).filter fun j ↦ j.val < i.val) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  refine ⟨fun hj ↦ if hji : j = i then Or.inl hji else Or.inr ?_,
    fun h ↦ h.elim (fun h1 ↦ by omega) (fun _ ↦ by omega)⟩
  have hjv : j.val ≠ i.val := fun hv ↦ hji (Fin.ext hv)
  omega
private theorem partialCongIdealProd_antitone {m : ℕ} (J : Fin m → Ideal R) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) : partialCongIdealProd J k₂ ≤ partialCongIdealProd J k₁ := by
  induction hk with
  | refl => exact le_rfl
  | @step k _ ih =>
    refine le_trans ?_ ih
    by_cases hkm : k < m
    · let ik : Fin m := ⟨k, hkm⟩
      have hnotmem : ik ∉ ((Finset.univ : Finset (Fin m)).filter fun j ↦ j.val < k) := by simp [ik]
      change partialCongIdealProd J (ik.val + 1) ≤ partialCongIdealProd J k
      rw [partialCongIdealProd, filter_lt_succ_eq_insert ik, Finset.prod_insert hnotmem,
        ← partialCongIdealProd]
      exact Ideal.mul_le.mpr fun a _ b hb ↦ (partialCongIdealProd J k).mul_mem_left a hb
    · change partialCongIdealProd J (k + 1) ≤ partialCongIdealProd J k
      rw [partialCongIdealProd, show ((Finset.univ : Finset (Fin m)).filter fun j ↦ j.val < k + 1) =
        ((Finset.univ : Finset (Fin m)).filter fun j ↦ j.val < k) from Finset.ext fun j ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hjm := j.isLt
          omega, ← partialCongIdealProd]
/-- Multi-component descending filtration, step recurrence, and Chinese Remainder decomposition. -/
theorem multiCompFiltration_step_and_crt {m : ℕ} (G : ThreeBlockGMA R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂)
    (J : Fin m → Ideal R) (hcop : Pairwise (Function.onFun IsCoprime J))
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (i : Fin m) :
    partialCongIdealProd J (i.val + 1) = partialCongIdealProd J i.val * J i ∧
      multiCompFiltration G J k₂ ≤ multiCompFiltration G J k₁ ∧
      partialCongIdealProd J m = (Finset.univ : Finset (Fin m)).inf J ∧
      Nonempty ((R ⧸ partialCongIdealProd J m) ≃+* ∀ idx : Fin m, R ⧸ J idx) := by
  have hnotmem : i ∉ ((Finset.univ : Finset (Fin m)).filter fun j ↦ j.val < i.val) := by simp
  have hu : ((Finset.univ : Finset (Fin m)).filter fun j ↦ j.val < m) = Finset.univ :=
    Finset.ext fun _ ↦ by simp
  have hprod : (Finset.univ : Finset (Fin m)).prod J = ⨅ idx ∈ (Finset.univ : Finset (Fin m)),
      J idx := Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun a _ b _ hab ↦ hcop hab)
  refine ⟨by rw [partialCongIdealProd, filter_lt_succ_eq_insert i, Finset.prod_insert hnotmem,
      mul_comm, partialCongIdealProd],
    sup_le_sup_left (Submodule.smul_mono_left (partialCongIdealProd_antitone J hk)) _,
    by rw [partialCongIdealProd, hu, hprod, Finset.inf_eq_iInf], ?_⟩
  have hiInf : partialCongIdealProd J m = ⨅ idx : Fin m, J idx := by
    rw [partialCongIdealProd, hu]
    simpa using hprod
  rw [hiInf]
  exact ⟨Ideal.quotientInfRingEquivPiQuotient J hcop⟩
end CongruenceFiltrationGeneral
section CongruenceFiltrationDomain
variable {R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂ : Type*} [CommRing R] [IsDomain R]
  [AddCommGroup A₁₂] [Module R A₁₂] [AddCommGroup A₂₁] [Module R A₂₁]
  [AddCommGroup A₁₃] [Module R A₁₃] [AddCommGroup A₃₁] [Module R A₃₁]
  [AddCommGroup A₂₃] [Module R A₂₃] [AddCommGroup A₃₂] [Module R A₃₂]
private theorem mem_span_pow_of_sq_mem {ϖ z : R} (hϖ : Prime ϖ) :
    ∀ k : ℕ, z ^ 2 ∈ Ideal.span ({ϖ ^ (2 * k)} : Set R) → z ∈ Ideal.span ({ϖ ^ k} : Set R)
  | 0, _ => by simp
  | k + 1, hsq => by
    rcases Ideal.mem_span_singleton.mp hsq with ⟨q, hq⟩
    have hdiv : ϖ ∣ z ^ 2 := ⟨ϖ ^ (2 * k + 1) * q, hq.trans (by ring)⟩
    rcases hϖ.dvd_of_dvd_pow hdiv with ⟨z', rfl⟩
    have hsq' : z' ^ 2 ∈ Ideal.span ({ϖ ^ (2 * k)} : Set R) :=
      Ideal.mem_span_singleton.mpr ⟨q, mul_left_cancel₀ (pow_ne_zero 2 hϖ.ne_zero) (by
        calc ϖ ^ 2 * z' ^ 2 = (ϖ * z') ^ 2 := by ring
          _ = ϖ ^ (2 * (k + 1)) * q := hq
          _ = ϖ ^ 2 * (ϖ ^ (2 * k) * q) := by ring)⟩
    rcases Ideal.mem_span_singleton.mp (mem_span_pow_of_sq_mem hϖ k hsq') with ⟨t, ht⟩
    exact Ideal.mem_span_singleton.mpr ⟨t, (congrArg (ϖ * ·) ht).trans (by ring)⟩
private theorem mem_pow_span_of_mul_unit_pow {ϖ u₀ r : R} (hϖ : ϖ ≠ 0) (hu : IsUnit u₀) {a e : ℕ}
    (hmul : r * (u₀ * ϖ ^ a) ∈ Ideal.span ({ϖ} : Set R) ^ (a + e)) :
    r ∈ Ideal.span ({ϖ} : Set R) ^ e := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmul ⊢
  rcases hmul with ⟨q, hq⟩
  rcases hu with ⟨u, rfl⟩
  refine ⟨q * ↑u⁻¹, mul_left_cancel₀ (pow_ne_zero a hϖ) ?_⟩
  calc ϖ ^ a * r = (ϖ ^ a * r) * (↑u * ↑u⁻¹) := by rw [Units.mul_inv, mul_one]
    _ = (r * (↑u * ϖ ^ a)) * ↑u⁻¹ := by ring
    _ = (ϖ ^ a * ϖ ^ e * q) * ↑u⁻¹ := by rw [hq, pow_add]
    _ = ϖ ^ a * (ϖ ^ e * (q * ↑u⁻¹)) := by ring
/-- Polarized valuation jump: indirect traces `t₁₂(w, y)` (`w ∈ A₁₃ A₃₂`) lie in `(ϖ)^(2a₀ + e)`. -/
theorem polarized_indirect_trace_mem_pow {G : ThreeBlockGMA R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂}
    {τ : UnitaryAntiInvolution R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂}
    (hbal : IsTraceBalancedThreeBlock G) (hpath : IsPathAssociativeThreeBlock G)
    (hinv : IsInvolutiveAntiMap τ) (hpol : IsPolarizedU3 G τ)
    {ϖ : R} (hϖ : Prime ϖ) {a₀ b c e : ℕ}
    (h12 : reducibilityIdeal12 G ≤ Ideal.span ({ϖ} : Set R) ^ (2 * a₀))
    (h13 : reducibilityIdeal13 G ≤ Ideal.span ({ϖ} : Set R) ^ b)
    (h23 : reducibilityIdeal23 G ≤ Ideal.span ({ϖ} : Set R) ^ c)
    (hexp : 2 * a₀ + 2 * e ≤ b + c) {w : A₁₂} (hw : w ∈ reduciblePathSubmodule G) (y : A₂₁) :
    G.trace12 w y ∈ Ideal.span ({ϖ} : Set R) ^ (2 * a₀ + e) := by
  refine Submodule.span_induction ?_ (by simp)
    (fun x₁ x₂ _ _ hx₁ hx₂ ↦ ?_) (fun r x _ hx ↦ ?_) hw
  · rintro _ ⟨⟨u, v⟩, rfl⟩
    have hsq_mem := (polarized_symm_and_sq_mem_mul hbal hpath hinv hpol 0 0 u v y).2.2
    have hprod_le : reducibilityIdeal12 G * reducibilityIdeal23 G * reducibilityIdeal13 G ≤
        Ideal.span ({ϖ} : Set R) ^ (2 * (2 * a₀ + e)) := by
      calc reducibilityIdeal12 G * reducibilityIdeal23 G * reducibilityIdeal13 G
          ≤ Ideal.span ({ϖ} : Set R) ^ (2 * a₀) *
              Ideal.span ({ϖ} : Set R) ^ c * Ideal.span ({ϖ} : Set R) ^ b :=
            Ideal.mul_mono (Ideal.mul_mono h12 h23) h13
        _ = Ideal.span ({ϖ} : Set R) ^ (2 * a₀ + c + b) := by rw [← pow_add, ← pow_add]
        _ ≤ Ideal.span ({ϖ} : Set R) ^ (2 * (2 * a₀ + e)) := Ideal.pow_le_pow_right (by omega)
    exact (Ideal.span_singleton_pow ϖ _).symm ▸
      mem_span_pow_of_sq_mem hϖ (2 * a₀ + e) (Ideal.span_singleton_pow ϖ _ ▸ hprod_le hsq_mem)
  · rw [map_add, LinearMap.add_apply]
    exact (Ideal.span ({ϖ} : Set R) ^ (2 * a₀ + e)).add_mem hx₁ hx₂
  · rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact (Ideal.span ({ϖ} : Set R) ^ (2 * a₀ + e)).mul_mem_left r hx
/-- Exact graded faithfulness for every step `k < e`: `gradedStepEmbedding` embeds `R ⧸ (ϖ)`
injectively into `F^k A₁₂ / F^{k+1} A₁₂`. -/
theorem gradedStepEmbedding_injective {G : ThreeBlockGMA R A₁₂ A₂₁ A₁₃ A₃₁ A₂₃ A₃₂}
    {ϖ u₀ : R} (hϖ : ϖ ≠ 0) (hu : IsUnit u₀) {a e k : ℕ} (hke : k < e)
    (h12 : reducibilityIdeal12 G ≤ Ideal.span ({ϖ} : Set R) ^ a)
    (hind : ∀ w ∈ reduciblePathSubmodule G, ∀ y : A₂₁,
      G.trace12 w y ∈ Ideal.span ({ϖ} : Set R) ^ (a + e))
    {x₀ : A₁₂} {y₀ : A₂₁} (htr0 : G.trace12 x₀ y₀ = u₀ * ϖ ^ a) :
    Function.Injective (gradedStepEmbedding G (Ideal.span ({ϖ} : Set R))
      (Ideal.mem_span_singleton_self ϖ) k x₀) := by
  let I : Ideal R := Ideal.span ({ϖ} : Set R)
  intro q₁ q₂ hq
  obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
  obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
  have hact : gradedStepEmbedding G I (Ideal.mem_span_singleton_self ϖ) k x₀
      (Ideal.Quotient.mk I (r₁ - r₂)) = 0 := by rw [map_sub, map_sub, hq, sub_self]
  change Submodule.Quotient.mk _ = 0 at hact
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype] at hact
  rcases Submodule.mem_sup.mp hact with ⟨w, hw, z, hz, hwz⟩
  change w + z = ((r₁ - r₂) * ϖ ^ k) • x₀ at hwz
  have hprod : ((r₁ - r₂) * ϖ ^ k) * (u₀ * ϖ ^ a) ∈ I ^ (a + (k + 1)) := by
    rw [← htr0, ← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul, ← hwz, map_add,
      LinearMap.add_apply]
    exact (I ^ (a + (k + 1))).add_mem
      (Ideal.pow_le_pow_right (by omega) (hind w hw y₀)) (trace12_smul_top_mem h12 y₀ hz)
  have hrk := mem_pow_span_of_mul_unit_pow hϖ hu hprod
  rw [Ideal.span_singleton_pow] at hrk
  rcases Ideal.mem_span_singleton.mp hrk with ⟨q', hq'⟩
  refine Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
    ⟨q', mul_left_cancel₀ (pow_ne_zero k hϖ) ?_⟩)
  calc ϖ ^ k * (r₁ - r₂) = (r₁ - r₂) * ϖ ^ k := mul_comm _ _
    _ = (ϖ ^ k * ϖ) * q' := by rw [hq', pow_succ]
    _ = ϖ ^ k * (ϖ * q') := mul_assoc _ _ _
end CongruenceFiltrationDomain
/-! ### Section 5: Internal Ground Realizations and Sharpness Witnesses -/
private def primeFiveTwoOneGMA : TwoOneGMA ℤ (Fin 2 → ℤ) (Fin 2 → ℤ) := scaledVecTwoOneGMA ℤ 25
private def primeSevenTwoOneGMA : TwoOneGMA ℤ (Fin 2 → ℤ) (Fin 2 → ℤ) := scaledVecTwoOneGMA ℤ 49
private def primeFiveTwoOneElem : TwoOneElem ℤ (Fin 2 → ℤ) (Fin 2 → ℤ) :=
  ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 3 else 1,
   fun i ↦ if i = 0 then 1 else 2, fun j ↦ if j = 0 then 3 else 4, 6⟩
private def primeSevenTwoOneElem : TwoOneElem ℤ (Fin 2 → ℤ) (Fin 2 → ℤ) :=
  ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 4 else if i = 1 ∧ j = 1 then 5 else 2,
   fun i ↦ if i = 0 then 2 else 1, fun j ↦ if j = 0 then 1 else 3, 8⟩
example :
    primeFiveTwoOneGMA.actLeft 1 primeFiveTwoOneElem.upper12 0 = 1 ∧
      primeFiveTwoOneGMA.actRight primeFiveTwoOneElem.lower21 1 1 = 4 ∧
      primeFiveTwoOneGMA.mulUpper primeFiveTwoOneElem.upper12 primeFiveTwoOneElem.lower21 0 1 =
        100 ∧ primeFiveTwoOneGMA.mulLower primeFiveTwoOneElem.lower21 primeFiveTwoOneElem.upper12 +
        primeFiveTwoOneElem.block22 0 0 + primeFiveTwoOneElem.diag33 +
        gmaTrace primeFiveTwoOneElem = 294 := by
  have hb := (scaledVecTwoOneGMA_axioms_and_redIdeal ℤ 25).1
  refine ⟨congrFun (hb.1 primeFiveTwoOneElem.upper12) 0,
    congrFun (hb.2.2.1 primeFiveTwoOneElem.lower21) 1,
    by simp [primeFiveTwoOneGMA, scaledVecTwoOneGMA, primeFiveTwoOneElem], ?_⟩
  simp [primeFiveTwoOneGMA, scaledVecTwoOneGMA, primeFiveTwoOneElem, gmaTrace, Matrix.trace,
    Fin.sum_univ_two, dotProduct]
example :
    primeSevenTwoOneGMA.actLeft 1 primeSevenTwoOneElem.upper12 0 = 2 ∧
      primeSevenTwoOneGMA.actRight primeSevenTwoOneElem.lower21 1 1 = 3 ∧
      primeSevenTwoOneGMA.mulUpper primeSevenTwoOneElem.upper12 primeSevenTwoOneElem.lower21 0 1 =
        294 ∧
      primeSevenTwoOneGMA.mulLower primeSevenTwoOneElem.lower21 primeSevenTwoOneElem.upper12 +
        primeSevenTwoOneElem.diag33 + primeSevenTwoOneElem.block22 0 0 = 257 := by
  have hb := (scaledVecTwoOneGMA_axioms_and_redIdeal ℤ 49).1
  refine ⟨congrFun (hb.1 primeSevenTwoOneElem.upper12) 0,
    congrFun (hb.2.2.1 primeSevenTwoOneElem.lower21) 1,
    by simp [primeSevenTwoOneGMA, scaledVecTwoOneGMA, primeSevenTwoOneElem], ?_⟩
  simp [primeSevenTwoOneGMA, scaledVecTwoOneGMA, primeSevenTwoOneElem, Fin.sum_univ_two, dotProduct]
example :
    twoOneRedIdeal primeFiveTwoOneGMA = Ideal.span ({25} : Set ℤ) ∧
      twoOneRedIdeal primeSevenTwoOneGMA = Ideal.span ({49} : Set ℤ) ∧
      twoOneDetMod (Ideal.span ({25} : Set ℤ)) primeFiveTwoOneElem =
        Ideal.Quotient.mk (Ideal.span ({25} : Set ℤ)) 30 ∧
      twoOneCharEvalMod (Ideal.span ({49} : Set ℤ)) primeSevenTwoOneElem
        (twoOneDiag33Mod (Ideal.span ({49} : Set ℤ)) primeSevenTwoOneElem) = 0 := by
  refine ⟨(scaledVecTwoOneGMA_axioms_and_redIdeal ℤ 25).2.2.2,
    (scaledVecTwoOneGMA_axioms_and_redIdeal ℤ 49).2.2.2, ?_,
    (twoOneCharEvalMod_root_and_const _ _).1⟩
  rw [twoOneDetMod, twoOneDiag22Mod, twoOneDiag33Mod, Matrix.det_fin_two]
  have hdet : primeFiveTwoOneElem.block22 0 0 * primeFiveTwoOneElem.block22 1 1 -
      primeFiveTwoOneElem.block22 0 1 * primeFiveTwoOneElem.block22 1 0 = 5 := by
    simp [primeFiveTwoOneElem]
  simp only [Matrix.map_apply, ← map_mul, ← map_sub, hdet, show primeFiveTwoOneElem.diag33 = 6 from
    rfl]
  rfl
private def primeFiveThreeBlockGMA :
    ThreeBlockGMA ℤ (Ideal.span {(5 : ℤ)}) (Ideal.span {(5 : ℤ)}) (Ideal.span {(25 : ℤ)})
      (Ideal.span {(25 : ℤ)}) (Ideal.span {(25 : ℤ)}) (Ideal.span {(25 : ℤ)}) :=
  idealLatticeThreeBlockGMA _ _ _ _ _ _
    (span_mul_span_le ⟨125, rfl⟩) (span_mul_span_le ⟨125, rfl⟩) (span_mul_span_le ⟨5, rfl⟩)
    (span_mul_span_le ⟨5, rfl⟩) (span_mul_span_le ⟨5, rfl⟩) (span_mul_span_le ⟨5, rfl⟩)
private def primeSevenThreeBlockGMA :
    ThreeBlockGMA ℤ (Ideal.span {(7 : ℤ)}) (Ideal.span {(7 : ℤ)}) (Ideal.span {(343 : ℤ)})
      (Ideal.span {(343 : ℤ)}) (Ideal.span {(49 : ℤ)}) (Ideal.span {(49 : ℤ)}) :=
  idealLatticeThreeBlockGMA _ _ _ _ _ _
    (span_mul_span_le ⟨2401, rfl⟩) (span_mul_span_le ⟨2401, rfl⟩) (span_mul_span_le ⟨1, rfl⟩)
    (span_mul_span_le ⟨1, rfl⟩) (span_mul_span_le ⟨49, rfl⟩) (span_mul_span_le ⟨49, rfl⟩)
private def primeFiveAntiInvolution :
    UnitaryAntiInvolution ℤ (Ideal.span {(5 : ℤ)}) (Ideal.span {(5 : ℤ)}) (Ideal.span {(25 : ℤ)})
      (Ideal.span {(25 : ℤ)}) (Ideal.span {(25 : ℤ)}) (Ideal.span {(25 : ℤ)}) :=
  let pos5 : Ideal.span {(5 : ℤ)} →ₗ[ℤ] Ideal.span {(5 : ℤ)} :=
    { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let neg25 : Ideal.span {(25 : ℤ)} →ₗ[ℤ] Ideal.span {(25 : ℤ)} :=
    { toFun := Neg.neg, map_add' := neg_add, map_smul' := fun r x ↦ (smul_neg r x).symm }
  ⟨pos5, pos5, neg25, neg25, neg25, neg25⟩
private def primeSevenAntiInvolution :
    UnitaryAntiInvolution ℤ (Ideal.span {(7 : ℤ)}) (Ideal.span {(7 : ℤ)}) (Ideal.span {(343 : ℤ)})
      (Ideal.span {(343 : ℤ)}) (Ideal.span {(49 : ℤ)}) (Ideal.span {(49 : ℤ)}) :=
  let neg7 : Ideal.span {(7 : ℤ)} →ₗ[ℤ] Ideal.span {(7 : ℤ)} :=
    { toFun := Neg.neg, map_add' := neg_add, map_smul' := fun r x ↦ (smul_neg r x).symm }
  let pos343 : Ideal.span {(343 : ℤ)} →ₗ[ℤ] Ideal.span {(343 : ℤ)} :=
    { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let neg49 : Ideal.span {(49 : ℤ)} →ₗ[ℤ] Ideal.span {(49 : ℤ)} :=
    { toFun := Neg.neg, map_add' := neg_add, map_smul' := fun r x ↦ (smul_neg r x).symm }
  ⟨neg7, neg7, pos343, pos343, neg49, neg49⟩
example :
    (primeFiveThreeBlockGMA.path132 ⟨25, Ideal.mem_span_singleton_self 25⟩
        ⟨25, Ideal.mem_span_singleton_self 25⟩).1 +
      (primeFiveThreeBlockGMA.path231 ⟨25, Ideal.mem_span_singleton_self 25⟩
        ⟨25, Ideal.mem_span_singleton_self 25⟩).1 +
      (primeFiveThreeBlockGMA.path123 ⟨5, Ideal.mem_span_singleton_self 5⟩
        ⟨25, Ideal.mem_span_singleton_self 25⟩).1 +
      (primeFiveThreeBlockGMA.path321 ⟨25, Ideal.mem_span_singleton_self 25⟩
        ⟨5, Ideal.mem_span_singleton_self 5⟩).1 = 1500 ∧
    (primeFiveThreeBlockGMA.path213 ⟨5, Ideal.mem_span_singleton_self 5⟩
        ⟨25, Ideal.mem_span_singleton_self 25⟩).1 +
      (primeFiveThreeBlockGMA.path312 ⟨25, Ideal.mem_span_singleton_self 25⟩
        ⟨5, Ideal.mem_span_singleton_self 5⟩).1 = 250 ∧
    primeFiveThreeBlockGMA.trace12 ⟨5, Ideal.mem_span_singleton_self 5⟩
        ⟨5, Ideal.mem_span_singleton_self 5⟩ +
      primeFiveThreeBlockGMA.trace13 ⟨25, Ideal.mem_span_singleton_self 25⟩
        ⟨25, Ideal.mem_span_singleton_self 25⟩ +
      primeFiveThreeBlockGMA.trace23 ⟨25, Ideal.mem_span_singleton_self 25⟩
        ⟨25, Ideal.mem_span_singleton_self 25⟩ = 1275 ∧
    totalThreeBlockRedIdeal primeFiveThreeBlockGMA = Ideal.span {(25 : ℤ)} := by
  have hax := idealLatticeThreeBlockGMA_ideals (Ideal.span {(5 : ℤ)})
    (Ideal.span {(5 : ℤ)}) (Ideal.span {(25 : ℤ)}) (Ideal.span {(25 : ℤ)}) (Ideal.span {(25 : ℤ)})
    (Ideal.span {(25 : ℤ)}) (span_mul_span_le ⟨125, rfl⟩) (span_mul_span_le ⟨125, rfl⟩)
    (span_mul_span_le ⟨5, rfl⟩) (span_mul_span_le ⟨5, rfl⟩) (span_mul_span_le ⟨5, rfl⟩)
    (span_mul_span_le ⟨5, rfl⟩)
  refine ⟨rfl, rfl, rfl, le_antisymm ?_ ?_⟩
  · rw [totalThreeBlockRedIdeal, primeFiveThreeBlockGMA, hax.1, hax.2.1, hax.2.2, sup_le_iff,
      sup_le_iff]
    exact ⟨⟨span_mul_span_le ⟨1, rfl⟩, span_mul_span_le ⟨25, rfl⟩⟩, span_mul_span_le ⟨25, rfl⟩⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Submodule.mem_sup_left (Submodule.mem_sup_left (Ideal.subset_span
      ⟨(⟨5, Ideal.mem_span_singleton_self 5⟩, ⟨5, Ideal.mem_span_singleton_self 5⟩), rfl⟩))
example :
    (primeSevenThreeBlockGMA.path132 ⟨343, Ideal.mem_span_singleton_self 343⟩
        ⟨49, Ideal.mem_span_singleton_self 49⟩).1 +
      (primeSevenThreeBlockGMA.path231 ⟨49, Ideal.mem_span_singleton_self 49⟩
        ⟨343, Ideal.mem_span_singleton_self 343⟩).1 = 33614 ∧
    (primeSevenThreeBlockGMA.path123 ⟨7, Ideal.mem_span_singleton_self 7⟩
        ⟨49, Ideal.mem_span_singleton_self 49⟩).1 +
      (primeSevenThreeBlockGMA.path321 ⟨49, Ideal.mem_span_singleton_self 49⟩
        ⟨7, Ideal.mem_span_singleton_self 7⟩).1 = 686 ∧
    (primeSevenThreeBlockGMA.path213 ⟨7, Ideal.mem_span_singleton_self 7⟩
        ⟨343, Ideal.mem_span_singleton_self 343⟩).1 +
      (primeSevenThreeBlockGMA.path312 ⟨343, Ideal.mem_span_singleton_self 343⟩
        ⟨7, Ideal.mem_span_singleton_self 7⟩).1 = 4802 ∧
    primeSevenThreeBlockGMA.trace12 ⟨7, Ideal.mem_span_singleton_self 7⟩
        ⟨7, Ideal.mem_span_singleton_self 7⟩ +
      primeSevenThreeBlockGMA.trace13 ⟨343, Ideal.mem_span_singleton_self 343⟩
        ⟨343, Ideal.mem_span_singleton_self 343⟩ +
      primeSevenThreeBlockGMA.trace23 ⟨49, Ideal.mem_span_singleton_self 49⟩
        ⟨49, Ideal.mem_span_singleton_self 49⟩ = 120099 := ⟨rfl, rfl, rfl, rfl⟩
example :
    (primeFiveAntiInvolution.swap12 ⟨5, Ideal.mem_span_singleton_self 5⟩).1 +
      (primeFiveAntiInvolution.swap21 ⟨5, Ideal.mem_span_singleton_self 5⟩).1 +
      (primeFiveAntiInvolution.swap13 ⟨25, Ideal.mem_span_singleton_self 25⟩).1 +
      (primeFiveAntiInvolution.swap31 ⟨25, Ideal.mem_span_singleton_self 25⟩).1 +
      (primeFiveAntiInvolution.swap23 ⟨25, Ideal.mem_span_singleton_self 25⟩).1 +
      (primeFiveAntiInvolution.swap32 ⟨25, Ideal.mem_span_singleton_self 25⟩).1 = -90 ∧
    (primeSevenAntiInvolution.swap12 ⟨7, Ideal.mem_span_singleton_self 7⟩).1 +
      (primeSevenAntiInvolution.swap21 ⟨7, Ideal.mem_span_singleton_self 7⟩).1 +
      (primeSevenAntiInvolution.swap13 ⟨343, Ideal.mem_span_singleton_self 343⟩).1 +
      (primeSevenAntiInvolution.swap31 ⟨343, Ideal.mem_span_singleton_self 343⟩).1 +
      (primeSevenAntiInvolution.swap23 ⟨49, Ideal.mem_span_singleton_self 49⟩).1 +
      (primeSevenAntiInvolution.swap32 ⟨49, Ideal.mem_span_singleton_self 49⟩).1 = 574 :=
  ⟨rfl, rfl⟩
private theorem primeFiveAntiInvolution_polarized :
    IsInvolutiveAntiMap primeFiveAntiInvolution ∧ IsSymmetricBlockSwap primeFiveAntiInvolution ∧
      IsPolarizedU3 primeFiveThreeBlockGMA primeFiveAntiInvolution :=
  ⟨⟨fun _ ↦ rfl, fun _ ↦ rfl, neg_neg, neg_neg⟩, ⟨neg_neg, neg_neg⟩,
   ⟨fun u v ↦ Subtype.ext ((neg_mul_neg v.1 u.1).trans (mul_comm v.1 u.1)),
    fun x y ↦ mul_comm y.1 x.1, fun u z ↦ (neg_mul_neg z.1 u.1).trans (mul_comm z.1 u.1),
    fun w v ↦ (neg_mul_neg v.1 w.1).trans (mul_comm v.1 w.1)⟩⟩
private theorem primeSevenAntiInvolution_polarized :
    IsInvolutiveAntiMap primeSevenAntiInvolution ∧ IsSymmetricBlockSwap primeSevenAntiInvolution ∧
      IsPolarizedU3 primeSevenThreeBlockGMA primeSevenAntiInvolution :=
  ⟨⟨neg_neg, neg_neg, fun _ ↦ rfl, neg_neg⟩, ⟨fun _ ↦ rfl, neg_neg⟩,
   ⟨fun u v ↦ Subtype.ext ((neg_mul v.1 u.1).trans (congrArg Neg.neg (mul_comm v.1 u.1))),
    fun x y ↦ (neg_mul_neg y.1 x.1).trans (mul_comm y.1 x.1), fun u z ↦ mul_comm z.1 u.1,
    fun w v ↦ (neg_mul_neg v.1 w.1).trans (mul_comm v.1 w.1)⟩⟩
private theorem symmetric_int_bellaiche {p d13 d23 : ℤ} {b c e : ℕ}
    (hd1 : p ∣ d13 * d23) (hd2 : d13 ∣ p * d23) (hd3 : d23 ∣ p * d13)
    (hp_ne : p ≠ 0) (hp : Prime p) (hb : p ^ b ∣ d13 * d13) (hc : p ^ c ∣ d23 * d23)
    (hexp : 2 * 1 + 2 * e ≤ b + c)
    {G : ThreeBlockGMA ℤ (Ideal.span {p}) (Ideal.span {p}) (Ideal.span {d13})
      (Ideal.span {d13}) (Ideal.span {d23}) (Ideal.span {d23})}
    (hG : G = idealLatticeThreeBlockGMA (Ideal.span {p}) (Ideal.span {p}) (Ideal.span {d13})
      (Ideal.span {d13}) (Ideal.span {d23}) (Ideal.span {d23}) (span_mul_span_le hd1)
      (span_mul_span_le (mul_comm d23 d13 ▸ hd1)) (span_mul_span_le hd2)
      (span_mul_span_le (mul_comm d23 p ▸ hd2)) (span_mul_span_le hd3)
      (span_mul_span_le (mul_comm d13 p ▸ hd3)))
    (τ : UnitaryAntiInvolution ℤ (Ideal.span {p}) (Ideal.span {p})
      (Ideal.span {d13}) (Ideal.span {d13}) (Ideal.span {d23}) (Ideal.span {d23}))
    (hinv : IsInvolutiveAntiMap τ) (hpol : IsPolarizedU3 G τ) :
    Module.annihilator ℤ (↥(Ideal.span {p}) ⧸ congruenceFiltration G (Ideal.span {p}) e) =
        Ideal.span {p} ^ e ∧
      Function.Bijective
        (cyclicCongEmbedding G (Ideal.span {p}) e ⟨p, Ideal.mem_span_singleton_self p⟩) ∧
      (∀ k < e, Function.Injective (gradedStepEmbedding G (Ideal.span {p})
        (Ideal.mem_span_singleton_self p) k ⟨p, Ideal.mem_span_singleton_self p⟩)) := by
  subst hG
  let Ip : Ideal ℤ := Ideal.span {p}
  let xp : Ideal.span {p} := ⟨p, Ideal.mem_span_singleton_self p⟩
  let G0 := idealLatticeThreeBlockGMA Ip Ip (Ideal.span {d13}) (Ideal.span {d13})
    (Ideal.span {d23}) (Ideal.span {d23}) (span_mul_span_le hd1)
    (span_mul_span_le (mul_comm d23 d13 ▸ hd1)) (span_mul_span_le hd2)
    (span_mul_span_le (mul_comm d23 p ▸ hd2)) (span_mul_span_le hd3)
    (span_mul_span_le (mul_comm d13 p ▸ hd3))
  have hbal := idealLatticeThreeBlockGMA_balanced Ip Ip (Ideal.span {d13})
    (Ideal.span {d13}) (Ideal.span {d23}) (Ideal.span {d23}) (span_mul_span_le hd1)
    (span_mul_span_le (mul_comm d23 d13 ▸ hd1)) (span_mul_span_le hd2)
    (span_mul_span_le (mul_comm d23 p ▸ hd2)) (span_mul_span_le hd3)
    (span_mul_span_le (mul_comm d13 p ▸ hd3))
  have hid := idealLatticeThreeBlockGMA_ideals Ip Ip (Ideal.span {d13})
    (Ideal.span {d13}) (Ideal.span {d23}) (Ideal.span {d23}) (span_mul_span_le hd1)
    (span_mul_span_le (mul_comm d23 d13 ▸ hd1)) (span_mul_span_le hd2)
    (span_mul_span_le (mul_comm d23 p ▸ hd2)) (span_mul_span_le hd3)
    (span_mul_span_le (mul_comm d13 p ▸ hd3))
  have h12 : reducibilityIdeal12 G0 ≤ Ip ^ (2 * 1) := by
    rw [hid.1, Ideal.span_singleton_pow]
    exact span_mul_span_le ⟨1, by ring⟩
  have h13 : reducibilityIdeal13 G0 ≤ Ip ^ b := by
    rw [hid.2.1, Ideal.span_singleton_pow]
    exact span_mul_span_le hb
  have h23 : reducibilityIdeal23 G0 ≤ Ip ^ c := by
    rw [hid.2.2, Ideal.span_singleton_pow]
    exact span_mul_span_le hc
  have hind : ∀ w ∈ reduciblePathSubmodule G0, ∀ y : Ip, G0.trace12 w y ∈ Ip ^ (2 + e) :=
    fun w hw y ↦ polarized_indirect_trace_mem_pow hbal.1 hbal.2 hinv hpol hp h12 h13 h23 hexp hw y
  have htr : G0.trace12 xp xp = (1 : ℤ) * p ^ 2 := show p * p = 1 * p ^ 2 by ring
  have hcanc : ∀ r : ℤ, r * G0.trace12 xp xp ∈ Ip ^ (2 + e) → r ∈ Ip ^ e :=
    fun r hr ↦ mem_pow_span_of_mul_unit_pow hp_ne isUnit_one (htr ▸ hr)
  have hspan : Submodule.span ℤ ({xp} : Set Ip) = ⊤ := eq_top_iff.mpr fun ⟨m, hm⟩ _ ↦ by
    rcases Ideal.mem_span_singleton.mp hm with ⟨k, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨k, Subtype.ext (mul_comm k p)⟩
  exact ⟨(bellaiche_congruence_faithfulness h12 hind hcanc).2.1,
    (cyclicCongEmbedding_bijective_of_span h12 hind hcanc hspan).1,
    fun k hke ↦ gradedStepEmbedding_injective hp_ne isUnit_one hke h12 hind htr⟩
example :
    Module.annihilator ℤ
        (↥(Ideal.span {(5 : ℤ)}) ⧸
          congruenceFiltration primeFiveThreeBlockGMA (Ideal.span {(5 : ℤ)}) 3) =
      Ideal.span {(5 : ℤ)} ^ 3 ∧
    Function.Bijective (cyclicCongEmbedding primeFiveThreeBlockGMA (Ideal.span {(5 : ℤ)}) 3
      ⟨5, Ideal.mem_span_singleton_self 5⟩) := by
  have hp5 := primeFiveAntiInvolution_polarized
  have hb5 := symmetric_int_bellaiche (p := 5) (d13 := 25) (d23 := 25) (b := 4) (c := 4) (e := 3)
    ⟨125, rfl⟩ ⟨5, rfl⟩ ⟨5, rfl⟩ (by decide) (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5))
    ⟨1, rfl⟩ ⟨1, rfl⟩ (by omega) rfl primeFiveAntiInvolution hp5.1 hp5.2.2
  exact ⟨hb5.1, hb5.2.1⟩
example :
    Module.annihilator ℤ
        (↥(Ideal.span {(7 : ℤ)}) ⧸
          congruenceFiltration primeSevenThreeBlockGMA (Ideal.span {(7 : ℤ)}) 4) =
      Ideal.span {(7 : ℤ)} ^ 4 ∧
    Function.Bijective (cyclicCongEmbedding primeSevenThreeBlockGMA (Ideal.span {(7 : ℤ)}) 4
      ⟨7, Ideal.mem_span_singleton_self 7⟩) ∧
    (∀ k < 4, Function.Injective (gradedStepEmbedding primeSevenThreeBlockGMA
      (Ideal.span {(7 : ℤ)}) (Ideal.mem_span_singleton_self 7) k
      ⟨7, Ideal.mem_span_singleton_self 7⟩)) := by
  have hp7 := primeSevenAntiInvolution_polarized
  exact symmetric_int_bellaiche (p := 7) (d13 := 343) (d23 := 49) (b := 6) (c := 4) (e := 4)
    ⟨2401, rfl⟩ ⟨1, rfl⟩ ⟨49, rfl⟩ (by decide)
    (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 7))
    ⟨1, rfl⟩ ⟨1, rfl⟩ (by omega) rfl primeSevenAntiInvolution hp7.1 hp7.2.2
private def primeFiveHeckeAlgebra : MultiCompHeckeAlgebra 2 ℤ :=
  fiberProductHeckeAlgebra 2 (Ideal.span {(25 : ℤ)})
private def primeSevenHeckeAlgebra : MultiCompHeckeAlgebra 2 ℤ :=
  fiberProductHeckeAlgebra 2 (Ideal.span {(49 : ℤ)})
private def twoPrimeThreeCompHeckeAlgebra : MultiCompHeckeAlgebra 3 ℤ :=
  fiberProductHeckeAlgebra 3 (Ideal.span {(1225 : ℤ)})
private theorem first_succ_mem_fiber {m : ℕ} [NeZero m] (n : ℤ) :
    (fun c : Fin m ↦ if c = 0 then n + 1 else 1) ∈
      (fiberProductHeckeAlgebra m (Ideal.span {n})).subalg := fun c₁ c₂ ↦ by
  by_cases h1 : c₁ = 0
  · exact if h2 : c₂ = 0 then by simp [h1, h2] else by simp [h1, h2]
  · exact if h2 : c₂ = 0 then by simp [h1, h2] else by simp [h1, h2]
example : IsCongruentModIdeal primeFiveHeckeAlgebra :=
  fun f c₁ c₂ ↦ f.2 c₁ c₂
example :
    (fun c : Fin 2 ↦ if c = 0 then (26 : ℤ) else 1) ∈ primeFiveHeckeAlgebra.subalg ∧
      primeFiveHeckeAlgebra.congIdeal = Ideal.span {(25 : ℤ)} ∧
      isolatedCongIdeal primeFiveHeckeAlgebra 0 = Ideal.span {(25 : ℤ)} :=
  ⟨first_succ_mem_fiber 25, rfl, (fiberProductHeckeAlgebra_exact_duality (by omega) _ 0).2.2⟩
example :
    (fun c : Fin 2 ↦ if c = 0 then (50 : ℤ) else 1) ∈ primeSevenHeckeAlgebra.subalg ∧
      primeSevenHeckeAlgebra.congIdeal = Ideal.span {(49 : ℤ)} ∧
      isolatedCongIdeal primeSevenHeckeAlgebra 0 = Ideal.span {(49 : ℤ)} :=
  ⟨first_succ_mem_fiber 49, rfl, (fiberProductHeckeAlgebra_exact_duality (by omega) _ 0).2.2⟩
example :
    (fun c : Fin 3 ↦ if c = 0 then (1226 : ℤ) else 1) ∈ twoPrimeThreeCompHeckeAlgebra.subalg ∧
      twoPrimeThreeCompHeckeAlgebra.congIdeal = Ideal.span {(1225 : ℤ)} ∧
      isolatedCongIdeal twoPrimeThreeCompHeckeAlgebra 0 = Ideal.span {(1225 : ℤ)} ∧
      partialCongIdealProd
        (fun i : Fin 2 ↦ if i = 0 then Ideal.span {(125 : ℤ)} else Ideal.span {(2401 : ℤ)}) 2 =
        Ideal.span {(300125 : ℤ)} := by
  refine ⟨first_succ_mem_fiber 1225, rfl,
    (fiberProductHeckeAlgebra_exact_duality (by omega) _ 0).2.2, ?_⟩
  rw [partialCongIdealProd, show ((Finset.univ : Finset (Fin 2)).filter fun i ↦ i.val < 2) =
    {0, 1} by decide, Finset.prod_pair (by decide)]
  change Ideal.span {(125 : ℤ)} * Ideal.span {(2401 : ℤ)} = Ideal.span {(300125 : ℤ)}
  rw [Ideal.span_singleton_mul_span_singleton]
  norm_num
/-! ### Section 6: Internal Sharpness Counterexamples -/
private def nilpotentZMod25ThreeBlockGMA :
    ThreeBlockGMA (ZMod 25) (Ideal.span {(5 : ZMod 25)}) (Ideal.span {(5 : ZMod 25)})
      (Ideal.span {(5 : ZMod 25)}) (Ideal.span {(5 : ZMod 25)})
      (Ideal.span {(5 : ZMod 25)}) (Ideal.span {(5 : ZMod 25)}) :=
  have h5 : Ideal.span {(5 : ZMod 25)} * Ideal.span {(5 : ZMod 25)} ≤
      Ideal.span {(5 : ZMod 25)} := span_mul_span_le ⟨0, by decide⟩
  idealLatticeThreeBlockGMA _ _ _ _ _ _ h5 h5 h5 h5 h5 h5
example :
    (⟨5, Ideal.mem_span_singleton_self 5⟩ : Ideal.span {(5 : ZMod 25)}) ≠ 0 ∧
      (5 : ZMod 25) ^ 2 = 0 ∧ reducibilityIdeal12 nilpotentZMod25ThreeBlockGMA = ⊥ ∧
      (5 : ZMod 25) • (⟨5, Ideal.mem_span_singleton_self 5⟩ : Ideal.span {(5 : ZMod 25)}) =
        0 := by
  refine ⟨fun h0 ↦ (by decide : (5 : ZMod 25) ≠ 0) (congrArg Subtype.val h0), by decide,
    eq_bot_iff.mpr (Ideal.span_le.mpr ?_), Subtype.ext (by decide : (5 : ZMod 25) * 5 = 0)⟩
  rintro _ ⟨⟨x, y⟩, rfl⟩
  rcases Ideal.mem_span_singleton.mp x.2 with ⟨a, ha⟩
  rcases Ideal.mem_span_singleton.mp y.2 with ⟨b, hb⟩
  rw [SetLike.mem_coe, Ideal.mem_bot]
  change x.1 * y.1 = 0
  rw [ha, hb, show (5 : ZMod 25) * a * (5 * b) = (5 * 5) * (a * b) by ring,
    (by decide : (5 : ZMod 25) * 5 = 0), zero_mul]
private theorem reduciblePath_eq_top_of_mul_eq {d12 d13 d32 : ℤ} {J₂₁ J₃₁ J₂₃ : Ideal ℤ}
    {h132 : Ideal.span {d13} * Ideal.span {d32} ≤ Ideal.span {d12}} {h231 : J₂₃ * J₃₁ ≤ J₂₁}
    {h123 : Ideal.span {d12} * J₂₃ ≤ Ideal.span {d13}}
    {h321 : Ideal.span {d32} * J₂₁ ≤ J₃₁} {h213 : J₂₁ * Ideal.span {d13} ≤ J₂₃}
    {h312 : J₃₁ * Ideal.span {d12} ≤ Ideal.span {d32}} (hmul : d13 * d32 = d12) :
    reduciblePathSubmodule (idealLatticeThreeBlockGMA (Ideal.span {d12}) J₂₁ (Ideal.span {d13})
      J₃₁ J₂₃ (Ideal.span {d32}) h132 h231 h123 h321 h213 h312) = ⊤ := by
  let G := idealLatticeThreeBlockGMA (Ideal.span {d12}) J₂₁ (Ideal.span {d13}) J₃₁ J₂₃
    (Ideal.span {d32}) h132 h231 h123 h321 h213 h312
  refine eq_top_iff.mpr fun ⟨m, hm⟩ _ ↦ ?_
  rcases Ideal.mem_span_singleton.mp hm with ⟨k, rfl⟩
  have hp : G.path132 ⟨d13, Ideal.mem_span_singleton_self d13⟩
      ⟨d32, Ideal.mem_span_singleton_self d32⟩ ∈ reduciblePathSubmodule G :=
    Submodule.subset_span ⟨(_, _), rfl⟩
  rw [show G.path132 ⟨d13, Ideal.mem_span_singleton_self d13⟩
      ⟨d32, Ideal.mem_span_singleton_self d32⟩ = ⟨d12, Ideal.mem_span_singleton_self d12⟩ from
    Subtype.ext hmul] at hp
  have hkeq : k • (⟨d12, Ideal.mem_span_singleton_self d12⟩ : Ideal.span {d12}) =
      ⟨d12 * k, Ideal.mem_span_singleton.mpr ⟨k, rfl⟩⟩ := Subtype.ext (mul_comm k d12)
  exact hkeq ▸ Submodule.smul_mem _ k hp
private def collapsedExpZeroThreeBlockGMA :
    ThreeBlockGMA ℤ (Ideal.span {(25 : ℤ)}) (Ideal.span {(25 : ℤ)}) (Ideal.span {(5 : ℤ)})
      (Ideal.span {(5 : ℤ)}) (Ideal.span {(5 : ℤ)}) (Ideal.span {(5 : ℤ)}) :=
  idealLatticeThreeBlockGMA _ _ _ _ _ _
    (span_mul_span_le ⟨1, rfl⟩) (span_mul_span_le ⟨1, rfl⟩) (span_mul_span_le ⟨25, rfl⟩)
    (span_mul_span_le ⟨25, rfl⟩) (span_mul_span_le ⟨25, rfl⟩) (span_mul_span_le ⟨25, rfl⟩)
example :
    reduciblePathSubmodule collapsedExpZeroThreeBlockGMA = ⊤ ∧
      congruenceFiltration collapsedExpZeroThreeBlockGMA (Ideal.span {(5 : ℤ)}) 1 = ⊤ ∧
      Module.annihilator ℤ
        (↥(Ideal.span {(25 : ℤ)}) ⧸ reduciblePathSubmodule collapsedExpZeroThreeBlockGMA) = ⊤ ∧
      ¬ Function.Injective (cyclicCongEmbedding collapsedExpZeroThreeBlockGMA
        (Ideal.span {(5 : ℤ)}) 1 ⟨25, Ideal.mem_span_singleton_self 25⟩) := by
  have htop : reduciblePathSubmodule collapsedExpZeroThreeBlockGMA = ⊤ :=
    reduciblePath_eq_top_of_mul_eq rfl
  have hfilt : congruenceFiltration collapsedExpZeroThreeBlockGMA (Ideal.span {(5 : ℤ)}) 1 = ⊤ := by
    rw [congruenceFiltration, htop, top_sup_eq]
  refine ⟨htop, hfilt, eq_top_iff.mpr fun r _ ↦ Module.mem_annihilator.mpr fun q ↦ ?_,
    fun hinj ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, htop]
    exact Submodule.mem_top
  · have h0 : cyclicCongEmbedding collapsedExpZeroThreeBlockGMA (Ideal.span {(5 : ℤ)}) 1
        ⟨25, Ideal.mem_span_singleton_self 25⟩ (Ideal.Quotient.mk _ 1) = 0 := by
      rw [cyclicCongEmbedding_mk, Submodule.Quotient.mk_eq_zero, hfilt]
      exact Submodule.mem_top
    rcases Ideal.mem_span_singleton.mp (pow_one (Ideal.span {(5 : ℤ)}) ▸
      Ideal.Quotient.eq_zero_iff_mem.mp (hinj (h0.trans (map_zero _).symm))) with ⟨q, hq⟩
    omega
private def degenerateTraceThreeBlockGMA : ThreeBlockGMA ℤ ℤ ℤ ℤ ℤ ℤ ℤ :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
example :
    IsTraceBalancedThreeBlock degenerateTraceThreeBlockGMA ∧
      IsPathAssociativeThreeBlock degenerateTraceThreeBlockGMA ∧
      reduciblePathSubmodule degenerateTraceThreeBlockGMA = ⊥ ∧
      reducibilityIdeal12 degenerateTraceThreeBlockGMA = ⊥ :=
  ⟨⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩,
    ⟨fun _ _ _ ↦ by simp [degenerateTraceThreeBlockGMA],
     fun _ _ _ ↦ by simp [degenerateTraceThreeBlockGMA],
     fun _ _ _ ↦ by simp [degenerateTraceThreeBlockGMA],
     fun _ _ _ ↦ by simp [degenerateTraceThreeBlockGMA]⟩,
    eq_bot_iff.mpr (Submodule.span_le.mpr fun _ ⟨_, hp⟩ ↦ hp ▸ rfl),
    eq_bot_iff.mpr (Ideal.span_le.mpr fun _ ⟨_, hp⟩ ↦ hp ▸ rfl)⟩
private def asymmetricValThreeBlockGMA :
    ThreeBlockGMA ℤ (Ideal.span {(5 : ℤ)}) (Ideal.span {(3125 : ℤ)}) (Ideal.span {(5 : ℤ)})
      (Ideal.span {(3125 : ℤ)}) (Ideal.span {(625 : ℤ)}) (Ideal.span {(1 : ℤ)}) :=
  idealLatticeThreeBlockGMA _ _ _ _ _ _
    (span_mul_span_le ⟨1, rfl⟩) (span_mul_span_le ⟨625, rfl⟩) (span_mul_span_le ⟨625, rfl⟩)
    (span_mul_span_le ⟨1, rfl⟩) (span_mul_span_le ⟨25, rfl⟩) (span_mul_span_le ⟨15625, rfl⟩)
example :
    IsTraceBalancedThreeBlock asymmetricValThreeBlockGMA ∧
      IsPathAssociativeThreeBlock asymmetricValThreeBlockGMA ∧
      Ideal.span {(5 : ℤ)} ≠ Ideal.span {(3125 : ℤ)} := by
  have hbal := idealLatticeThreeBlockGMA_balanced (Ideal.span {(5 : ℤ)})
    (Ideal.span {(3125 : ℤ)}) (Ideal.span {(5 : ℤ)}) (Ideal.span {(3125 : ℤ)})
    (Ideal.span {(625 : ℤ)}) (Ideal.span {(1 : ℤ)}) (span_mul_span_le ⟨1, rfl⟩)
    (span_mul_span_le ⟨625, rfl⟩) (span_mul_span_le ⟨625, rfl⟩) (span_mul_span_le ⟨1, rfl⟩)
    (span_mul_span_le ⟨25, rfl⟩) (span_mul_span_le ⟨15625, rfl⟩)
  refine ⟨hbal.1, hbal.2, fun heq ↦ ?_⟩
  rcases Ideal.mem_span_singleton.mp (heq ▸ Ideal.mem_span_singleton_self 5) with ⟨q, hq⟩
  omega
example :
    reduciblePathSubmodule asymmetricValThreeBlockGMA = ⊤ ∧
      (asymmetricValThreeBlockGMA.trace12
        (asymmetricValThreeBlockGMA.path132
          ⟨5, Ideal.mem_span_singleton_self 5⟩ ⟨1, Ideal.mem_span_singleton_self 1⟩)
        ⟨3125, Ideal.mem_span_singleton_self 3125⟩) ^ 2 ∉
          reducibilityIdeal12 asymmetricValThreeBlockGMA *
            reducibilityIdeal23 asymmetricValThreeBlockGMA *
            reducibilityIdeal13 asymmetricValThreeBlockGMA := by
  have hid := idealLatticeThreeBlockGMA_ideals (Ideal.span {(5 : ℤ)})
    (Ideal.span {(3125 : ℤ)}) (Ideal.span {(5 : ℤ)}) (Ideal.span {(3125 : ℤ)})
    (Ideal.span {(625 : ℤ)}) (Ideal.span {(1 : ℤ)}) (span_mul_span_le ⟨1, rfl⟩)
    (span_mul_span_le ⟨625, rfl⟩) (span_mul_span_le ⟨625, rfl⟩) (span_mul_span_le ⟨1, rfl⟩)
    (span_mul_span_le ⟨25, rfl⟩) (span_mul_span_le ⟨15625, rfl⟩)
  refine ⟨reduciblePath_eq_top_of_mul_eq rfl, fun hmem ↦ ?_⟩
  have hprod_le : reducibilityIdeal12 asymmetricValThreeBlockGMA *
      reducibilityIdeal23 asymmetricValThreeBlockGMA *
      reducibilityIdeal13 asymmetricValThreeBlockGMA ≤ Ideal.span {(5 : ℤ) ^ 16} := by
    rw [asymmetricValThreeBlockGMA, hid.1, hid.2.1, hid.2.2]
    simp only [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem,
      Ideal.mem_span_singleton]
    exact ⟨1, by norm_num⟩
  rcases Ideal.mem_span_singleton.mp (hprod_le hmem) with ⟨q, hq⟩
  change ((5 : ℤ) * 1 * 3125) ^ 2 = 5 ^ 16 * q at hq
  omega

end PaperLib.NumberTheory.GaloisDeformation.CongruenceFiltrU3
