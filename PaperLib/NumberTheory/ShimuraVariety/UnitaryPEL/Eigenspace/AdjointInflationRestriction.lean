module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.Topology.Algebra.Module.Basic
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.PolarizedConjugateDuality

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Trace-Zero Adjoint Invariants, Coboundary Dimensions, and Continuous Inflation--Restriction

Canonical textbook cohomological theory for trace-zero and polarized adjoint representations
(Wiles 1995, Taylor--Wiles 1995, Clozel--Harris--Taylor 2008, Bellaïche--Chenevier 2009), proved
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Trace-Zero & Polarized Adjoint Invariants (`H⁰ = 0`) and Exact `dim B¹`**: Schur's division-
   ring lemma and scalar-centralizer theorem for irreducible matrix representations, vanishing of
   `H⁰(G, ad⁰ ρ)` when `char(K) ∤ n` and of `H⁰(G, ad⁺ ρ)` when `2 ≠ 0`, and exact coboundary
   and cocycle dimension identities `dim B¹(G, ad⁰ ρ) = n² - 1`, `dim B¹(G, ad⁺ ρ) = dim ad⁺(J)`,
   and `dim Z¹ = dim B¹ + dim H¹`.
2. **Algebraic Inflation--Restriction with `G/N`-Invariance**: conjugation action of `G ⧸ N` on
   `H¹(N, A)`, factorization of restriction into `H¹(N, A)^{G/N}`, exactness of
   `0 → H¹(G ⧸ N, A^N) → H¹(G, A) → H¹(N, A)`, injectivity of restriction whenever `H⁰(N, A) = 0`
   (specialized to `ad⁰ ρ` and `ad⁺ ρ`) or `[G : N]` is finite and invertible in `K`.
3. **Continuous 1-Cocycle Cohomology & Continuous Inflation--Restriction**: `ContinuousH1 A` via
   continuous 1-cocycles modulo coboundaries, injectivity of `H¹_cts → H¹`, exactness of
   continuous inflation--restriction for normal subgroups `N ◁ G`, and injectivity of continuous
   restriction for `ad⁰ ρ` and `ad⁺ ρ`.

## Main definitions

* `slSubmodule`, `adjointAction`, `adZeroRep`, `polarizedAdSubmodule`, `polarizedAdRep`: trace-zero
  and polarized adjoint representations on `Matrix ι ι R`.
* `IsMatrixIrreducible`, `HasScalarCentralizer`: irreducibility and Schur scalar-centralizer
  predicates for matrix representations.
* `resH1`, `conjCocycle₁`, `conjH1Action`, `resH1ToInvariants`: restriction map and quotient
  conjugation action on `H¹(N, A)`.
* `continuousCocycles₁`, `continuousCoboundaries₁`, `ContinuousH1`, `continuousH1π`,
  `continuousH1ToH1`, `continuousRes`, `continuousInf`: continuous 1-cocycle cohomology and
  inflation--restriction maps.

## Main results

* `isUnit_of_comm_isMatrixIrreducible`, `hasScalarCentralizer_of_isMatrixIrreducible`,
  `invariants_adZeroRep_eq_bot`, `H0_adZeroRep_eq_zero`, `invariants_polarizedAdRep_eq_bot`,
  `H0_polarizedAdRep_eq_zero`, `finrank_coboundaries₁_adZeroRep`,
  `finrank_coboundaries₁_polarizedAdRep`, `finrank_cocycles₁_eq_coboundaries₁_add_H1`: Schur
  invariants vanishing and exact coboundary/cocycle dimension formulas.
* `resH1_mem_conjInvariants`, `infRes_exact_at_H1`,
  `resH1ToInvariants_injective_of_invariants_eq_bot`, `resH1ToInvariants_adZeroRep_injective`,
  `resH1ToInvariants_polarizedAdRep_injective`, `H1_eq_zero_of_finite_invertible_card`,
  `resH1ToInvariants_injective_of_coprime_index`: algebraic inflation--restriction and descent.
* `continuousH1ToH1_injective`, `continuousInfRes_exact`,
  `continuousRes_injective_of_invariants_eq_bot`, `continuous_adZeroRep_action`,
  `continuous_polarizedAdRep_action`, `continuousRes_adZeroRep_injective`,
  `continuousRes_polarizedAdRep_injective`: continuous inflation--restriction exactness and
  restriction injectivity for `ad⁰ ρ` and `ad⁺ ρ`.

## References

* A. Wiles, *Modular elliptic curves and Fermat's last theorem*, Ann. of Math. (2) **141** (1995),
  no. 3, 443--551, doi:10.2307/2118559, MR1333035.
* R. Taylor and A. Wiles, *Ring-theoretic properties of certain Hecke algebras*, Ann. of Math. (2)
  **141** (1995), no. 3, 553--572, doi:10.2307/2118560, MR1333036.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic
  mod $\ell$ Galois representations*, Publ. Math. Inst. Hautes Études Sci. **108** (2008),
  1--181, doi:10.1007/s10240-008-0016-1.
* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324** (2009), Société Mathématique de France, ISBN 978-2-85629-264-8,
  doi:10.24033/ast.782, MR2581036.
-/

public section

noncomputable section

namespace PaperLib.AdjointInflationRestriction

open CategoryTheory Matrix Module Submodule Topology
open PaperLib.GaloisLatticeReduction

/-! ### Section 1: Trace-Zero & Polarized Adjoint Representations, Schur's Lemma, and `dim B¹` -/

section AdjointCarriers

/-- Trace-zero matrix submodule `sl(ι, R) = ker(trace)`. -/
def slSubmodule (ι R : Type*) [Fintype ι] [CommRing R] : Submodule R (Matrix ι ι R) :=
  LinearMap.ker (Matrix.traceLinearMap ι R R)

/-- Membership criterion for `slSubmodule ι R`. -/
@[simp]
lemma mem_slSubmodule_iff {ι R : Type*} [Fintype ι] [CommRing R] (X : Matrix ι ι R) :
    X ∈ slSubmodule ι R ↔ X.trace = 0 := by rfl

/-- Over a field `K` and nonempty finite index `ι`, `dim sl(ι, K) + 1 = (card ι)²`. -/
theorem finrank_slSubmodule {K ι : Type*} [Field K] [Fintype ι] [Nonempty ι] :
    Module.finrank K (slSubmodule ι K) + 1 = Fintype.card ι * Fintype.card ι := by
  classical
  have hsurj : LinearMap.range (Matrix.traceLinearMap ι K K) = ⊤ := by
    rw [eq_top_iff]
    intro c _
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact ⟨Matrix.single i₀ i₀ c, by
      simp [Matrix.traceLinearMap, Matrix.trace, Matrix.diag, Matrix.single_apply]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap ι K K)
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_matrix, Module.finrank_self,
    mul_one, add_comm] at hrn
  exact hrn

variable {R G ι : Type*} [CommRing R] [Group G] [Fintype ι] [DecidableEq ι]

private lemma gl_mul_inv (ρ : G →* GL ι R) (g : G) :
    (ρ g : Matrix ι ι R) * (ρ g⁻¹ : Matrix ι ι R) = 1 := by
  rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]

private lemma gl_inv_mul (ρ : G →* GL ι R) (g : G) :
    (ρ g⁻¹ : Matrix ι ι R) * (ρ g : Matrix ι ι R) = 1 := by
  rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]

/-- Adjoint conjugation representation `ad(ρ)(g)(X) = ρ(g) * X * ρ(g)⁻¹` on `Matrix ι ι R`. -/
def adjointAction (ρ : G →* GL ι R) : Representation R G (Matrix ι ι R) where
  toFun g :=
    { toFun := fun X ↦ (ρ g : Matrix ι ι R) * X * (ρ g⁻¹ : Matrix ι ι R)
      map_add' := fun X Y ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X ↦ by simp }
  map_one' := by ext X i j; simp
  map_mul' g₁ g₂ := by
    ext X i j
    change ((ρ (g₁ * g₂) : Matrix ι ι R) * X * (ρ (g₁ * g₂)⁻¹ : Matrix ι ι R)) i j =
      ((ρ g₁ : Matrix ι ι R) * ((ρ g₂ : Matrix ι ι R) * X * (ρ g₂⁻¹ : Matrix ι ι R)) *
        (ρ g₁⁻¹ : Matrix ι ι R)) i j
    rw [map_mul, _root_.mul_inv_rev, map_mul, Units.val_mul, Units.val_mul]
    simp [Matrix.mul_assoc]

/-- Explicit matrix formula for `adjointAction ρ g X`. -/
@[simp]
lemma adjointAction_apply (ρ : G →* GL ι R) (g : G) (X : Matrix ι ι R) :
    adjointAction ρ g X = (ρ g : Matrix ι ι R) * X * (ρ g⁻¹ : Matrix ι ι R) := by rfl

/-- Adjoint conjugation preserves matrix trace. -/
lemma trace_adjointAction (ρ : G →* GL ι R) (g : G) (X : Matrix ι ι R) :
    (adjointAction ρ g X).trace = X.trace := by
  rw [adjointAction_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc, gl_inv_mul, Matrix.one_mul]

/-- The trace-zero adjoint representation `ad⁰(ρ)` on `slSubmodule ι R`. -/
def adZeroRep (ρ : G →* GL ι R) : Representation R G (slSubmodule ι R) where
  toFun g :=
    { toFun := fun X ↦ ⟨adjointAction ρ g X.1, by
        rw [mem_slSubmodule_iff, trace_adjointAction]; exact (mem_slSubmodule_iff X.1).mp X.2⟩
      map_add' := fun X Y ↦ Subtype.ext (map_add (adjointAction ρ g) X.1 Y.1)
      map_smul' := fun c X ↦ Subtype.ext (map_smul (adjointAction ρ g) c X.1) }
  map_one' := by ext X i j; change (adjointAction ρ 1 X.1) i j = X.1 i j; simp
  map_mul' g₁ g₂ := by
    ext X i j
    change (adjointAction ρ (g₁ * g₂) X.1) i j = (adjointAction ρ g₁ (adjointAction ρ g₂ X.1)) i j
    rw [map_mul]; rfl

/-- Explicit matrix coercion for `adZeroRep ρ g X`. -/
@[simp]
lemma adZeroRep_apply (ρ : G →* GL ι R) (g : G) (X : slSubmodule ι R) :
    (adZeroRep ρ g X : Matrix ι ι R) = adjointAction ρ g X.1 := by rfl

/-- The polarized adjoint submodule `ad⁺(J) = {X | Xᵀ * J + J * X = 0}` attached to `J ∈ GL ι R`. -/
def polarizedAdSubmodule (J : GL ι R) : Submodule R (Matrix ι ι R) where
  carrier := { X : Matrix ι ι R | Xᵀ * (J : Matrix ι ι R) + (J : Matrix ι ι R) * X = 0 }
  add_mem' {X Y} hX hY := by
    change (X + Y)ᵀ * (J : Matrix ι ι R) + (J : Matrix ι ι R) * (X + Y) = 0
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    calc Xᵀ * (J : Matrix ι ι R) + Yᵀ * (J : Matrix ι ι R) +
          ((J : Matrix ι ι R) * X + (J : Matrix ι ι R) * Y)
        = (Xᵀ * (J : Matrix ι ι R) + (J : Matrix ι ι R) * X) +
          (Yᵀ * (J : Matrix ι ι R) + (J : Matrix ι ι R) * Y) := by abel
      _ = 0 := by rw [hX, hY, add_zero]
  zero_mem' := by simp
  smul_mem' c {X} hX := by
    change (c • X)ᵀ * (J : Matrix ι ι R) + (J : Matrix ι ι R) * (c • X) = 0
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hX, smul_zero]

/-- Membership criterion for `polarizedAdSubmodule J`. -/
@[simp]
lemma mem_polarizedAdSubmodule_iff (J : GL ι R) (X : Matrix ι ι R) :
    X ∈ polarizedAdSubmodule J ↔ Xᵀ * (J : Matrix ι ι R) + (J : Matrix ι ι R) * X = 0 := by rfl

/-- Over a field `K` with `2 ≠ 0`, every matrix in `polarizedAdSubmodule J` has trace `0`. -/
theorem polarizedAdSubmodule_le_slSubmodule {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (J : GL ι K) : polarizedAdSubmodule J ≤ slSubmodule ι K := by
  intro X hX
  rw [mem_slSubmodule_iff]
  have h1 := congrArg (fun M ↦ (((J⁻¹ : GL ι K) : Matrix ι ι K) * M).trace) hX
  rw [Matrix.mul_zero, Matrix.trace_zero, Matrix.mul_add, Matrix.trace_add] at h1
  have ht1 : (((J⁻¹ : GL ι K) : Matrix ι ι K) * (Xᵀ * (J : Matrix ι ι K))).trace = X.trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one,
      Matrix.trace_transpose]
  have ht2 : (((J⁻¹ : GL ι K) : Matrix ι ι K) * ((J : Matrix ι ι K) * X)).trace = X.trace := by
    rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  rw [ht1, ht2] at h1
  exact (mul_eq_zero.mp (by linear_combination h1 : (2 : K) * X.trace = 0)).resolve_left h2

/-- Under `IsConjugateSelfDual (MulEquiv.refl G) χ ρ J`, `polarizedAdSubmodule J` is `G`-invariant
under `adjointAction ρ`, defining the polarized adjoint representation `ad⁺(ρ)`. -/
def polarizedAdRep (ρ : G →* GL ι R) (χ : G →* Rˣ) (J : GL ι R)
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) :
    Representation R G (polarizedAdSubmodule J) where
  toFun g :=
    { toFun := fun X ↦ ⟨adjointAction ρ g X.1, by
        rw [mem_polarizedAdSubmodule_iff, adjointAction_apply, Matrix.transpose_mul,
          Matrix.transpose_mul]
        have hpair : (ρ g : Matrix ι ι R)ᵀ * (J : Matrix ι ι R) * (ρ g : Matrix ι ι R) =
            (χ g : R) • (J : Matrix ι ι R) :=
          (isConjugateSelfDual_iff_pairing (MulEquiv.refl G) χ ρ J).mp hsd g
        have hright : (ρ g : Matrix ι ι R)ᵀ * (J : Matrix ι ι R) =
            (χ g : R) • ((J : Matrix ι ι R) * (ρ g⁻¹ : Matrix ι ι R)) := by
          have h1 := congrArg (· * (ρ g⁻¹ : Matrix ι ι R)) hpair
          simpa [Matrix.mul_assoc, gl_mul_inv, Matrix.smul_mul] using h1
        have hleft : (J : Matrix ι ι R) * (ρ g : Matrix ι ι R) =
            (χ g : R) • ((ρ g⁻¹ : Matrix ι ι R)ᵀ * (J : Matrix ι ι R)) := by
          have h1 := congrArg ((ρ g⁻¹ : Matrix ι ι R)ᵀ * ·) hpair
          have hρT : (ρ g⁻¹ : Matrix ι ι R)ᵀ * (ρ g : Matrix ι ι R)ᵀ = 1 := by
            rw [← Matrix.transpose_mul, gl_mul_inv, Matrix.transpose_one]
          have hL : (ρ g⁻¹ : Matrix ι ι R)ᵀ * ((ρ g : Matrix ι ι R)ᵀ * (J : Matrix ι ι R) *
              (ρ g : Matrix ι ι R)) = (J : Matrix ι ι R) * (ρ g : Matrix ι ι R) := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hρT, Matrix.one_mul]
          rw [hL, Matrix.mul_smul] at h1; exact h1
        have hX := (mem_polarizedAdSubmodule_iff J X.1).mp X.2
        calc (ρ g⁻¹ : Matrix ι ι R)ᵀ * (X.1ᵀ * (ρ g : Matrix ι ι R)ᵀ) * (J : Matrix ι ι R) +
                (J : Matrix ι ι R) * ((ρ g : Matrix ι ι R) * X.1 * (ρ g⁻¹ : Matrix ι ι R))
            = (ρ g⁻¹ : Matrix ι ι R)ᵀ * X.1ᵀ * ((ρ g : Matrix ι ι R)ᵀ * (J : Matrix ι ι R)) +
                ((J : Matrix ι ι R) * (ρ g : Matrix ι ι R)) * X.1 * (ρ g⁻¹ : Matrix ι ι R) := by
              simp only [Matrix.mul_assoc]
          _ = (χ g : R) • ((ρ g⁻¹ : Matrix ι ι R)ᵀ *
                (X.1ᵀ * (J : Matrix ι ι R) + (J : Matrix ι ι R) * X.1) *
                (ρ g⁻¹ : Matrix ι ι R)) := by
              rw [hright, hleft]
              simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
                Matrix.mul_assoc, ← smul_add]
          _ = 0 := by rw [hX, Matrix.mul_zero, Matrix.zero_mul, smul_zero]⟩
      map_add' := fun X Y ↦ Subtype.ext (map_add (adjointAction ρ g) X.1 Y.1)
      map_smul' := fun c X ↦ Subtype.ext (map_smul (adjointAction ρ g) c X.1) }
  map_one' := by ext X i j; change (adjointAction ρ 1 X.1) i j = X.1 i j; simp
  map_mul' g₁ g₂ := by
    ext X i j
    change (adjointAction ρ (g₁ * g₂) X.1) i j = (adjointAction ρ g₁ (adjointAction ρ g₂ X.1)) i j
    rw [map_mul]; rfl

/-- Explicit matrix coercion for `polarizedAdRep ρ χ J hsd g X`. -/
@[simp]
lemma polarizedAdRep_apply (ρ : G →* GL ι R) (χ : G →* Rˣ) (J : GL ι R)
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) (g : G) (X : polarizedAdSubmodule J) :
    (polarizedAdRep ρ χ J hsd g X : Matrix ι ι R) = adjointAction ρ g X.1 := by rfl

/-- Restriction of a self-dual polarization to any subgroup `H ≤ G`. -/
lemma isSelfDual_comp_subgroup {ρ : G →* GL ι R} {χ : G →* Rˣ} {J : GL ι R}
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) (H : Subgroup G) :
    IsConjugateSelfDual (MulEquiv.refl H) (χ.comp H.subtype) (ρ.comp H.subtype) J := by
  rw [isConjugateSelfDual_iff_pairing]
  intro h
  exact (isConjugateSelfDual_iff_pairing (MulEquiv.refl G) χ ρ J).mp hsd h.1

end AdjointCarriers

section SchurInvariantsAndCoboundaries

variable {K G ι : Type*} [Field K] [Group G] [Fintype ι] [DecidableEq ι]

/-- Irreducibility of a matrix representation `ρ : G →* GL ι K`: `ι` is nonempty and `ι → K` has
no proper nontrivial `G`-invariant subspaces. -/
def IsMatrixIrreducible (ρ : G →* GL ι K) : Prop :=
  Nonempty ι ∧ ∀ W : Submodule K (ι → K),
    (∀ (g : G) (v : ι → K), v ∈ W → (ρ g : Matrix ι ι K) *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤

/-- Characterization of `IsMatrixIrreducible ρ`. -/
lemma isMatrixIrreducible_iff (ρ : G →* GL ι K) :
    IsMatrixIrreducible ρ ↔
      Nonempty ι ∧ ∀ W : Submodule K (ι → K),
        (∀ (g : G) (v : ι → K), v ∈ W → (ρ g : Matrix ι ι K) *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤ := by rfl

/-- **Schur's Division-Ring Lemma**: if `ρ` is irreducible over any field `K`, then every nonzero
matrix `X : Matrix ι ι K` commuting with all `ρ g` is invertible (`IsUnit X`). -/
theorem isUnit_of_comm_isMatrixIrreducible {ρ : G →* GL ι K} (hirr : IsMatrixIrreducible ρ)
    {X : Matrix ι ι K} (hX0 : X ≠ 0)
    (hcomm : ∀ g : G, (ρ g : Matrix ι ι K) * X = X * (ρ g : Matrix ι ι K)) : IsUnit X := by
  let W : Submodule K (ι → K) := LinearMap.ker (Matrix.mulVecLin X)
  have hW_inv : ∀ (g : G) (v : ι → K), v ∈ W → (ρ g : Matrix ι ι K) *ᵥ v ∈ W := by
    intro g v hv
    change X *ᵥ ((ρ g : Matrix ι ι K) *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec, ← hcomm g, ← Matrix.mulVec_mulVec, show X *ᵥ v = 0 from hv,
      Matrix.mulVec_zero]
  have hW_ne_top : W ≠ ⊤ := fun htop ↦ hX0 <| Matrix.ext_iff_mulVec.mpr fun v ↦ by
    have hv : v ∈ W := htop.symm ▸ Submodule.mem_top
    simpa using (show X *ᵥ v = 0 from hv)
  have hinj : Function.Injective (Matrix.mulVecLin X) := by
    rw [← LinearMap.ker_eq_bot]; exact (hirr.2 W hW_inv).resolve_right hW_ne_top
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet0
  obtain ⟨v, hv0, hvker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  exact hv0 (hinj (by simpa using hvker))

/-- Schur scalar-centralizer property for `ρ : G →* GL ι K`: every matrix commuting with all `ρ g`
is a scalar multiple of the identity matrix. -/
def HasScalarCentralizer (ρ : G →* GL ι K) : Prop :=
  ∀ X : Matrix ι ι K,
    (∀ g : G, (ρ g : Matrix ι ι K) * X = X * (ρ g : Matrix ι ι K)) →
      ∃ c : K, X = Matrix.scalar ι c

/-- Characterization of `HasScalarCentralizer ρ`. -/
lemma hasScalarCentralizer_iff (ρ : G →* GL ι K) :
    HasScalarCentralizer ρ ↔
      ∀ X : Matrix ι ι K,
        (∀ g : G, (ρ g : Matrix ι ι K) * X = X * (ρ g : Matrix ι ι K)) →
          ∃ c : K, X = Matrix.scalar ι c := by rfl

/-- **Schur's Lemma (Scalar Centralizer)**: an irreducible matrix representation over an
algebraically closed field has scalar centralizer. -/
theorem hasScalarCentralizer_of_isMatrixIrreducible [IsAlgClosed K] {ρ : G →* GL ι K}
    (hirr : IsMatrixIrreducible ρ) : HasScalarCentralizer ρ := by
  have : Nonempty ι := hirr.1
  intro X hcomm
  have hdeg : 0 < X.charpoly.degree := by
    rw [Matrix.charpoly_degree_eq_dim]; exact_mod_cast Fintype.card_pos
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root X.charpoly (ne_of_gt hdeg)
  have hdet : (Matrix.scalar ι c - X).det = 0 := by
    simpa [Polynomial.IsRoot, Matrix.eval_charpoly] using hc
  have hcomm' : ∀ g : G, (ρ g : Matrix ι ι K) * (Matrix.scalar ι c - X) =
      (Matrix.scalar ι c - X) * (ρ g : Matrix ι ι K) := fun g ↦ by
    rw [Matrix.mul_sub, Matrix.sub_mul, hcomm g]
    congr 1; ext i j
    simp [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  refine ⟨c, ?_⟩
  by_contra hne
  have hu := isUnit_of_comm_isMatrixIrreducible hirr (sub_ne_zero.mpr (Ne.symm hne)) hcomm'
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero hdet

/-- Monotonicity of `HasScalarCentralizer` from a subgroup `H ≤ G` up to `G`. -/
theorem hasScalarCentralizer_of_subgroup {ρ : G →* GL ι K} {H : Subgroup G}
    (hH : HasScalarCentralizer (ρ.comp H.subtype)) : HasScalarCentralizer ρ :=
  fun X hcomm ↦ hH X fun h ↦ hcomm h.1

/-- **Trace-Zero Adjoint Invariant Vanishing (`H⁰(G, ad⁰ ρ) = 0`)**: if `ρ` has scalar centralizer
and `char(K) ∤ card ι`, then `(adZeroRep ρ).invariants = ⊥`. -/
theorem invariants_adZeroRep_eq_bot {ρ : G →* GL ι K} (hschur : HasScalarCentralizer ρ)
    (hcard : (Fintype.card ι : K) ≠ 0) : (adZeroRep ρ).invariants = ⊥ := by
  rw [eq_bot_iff]
  intro X hX
  rw [Submodule.mem_bot]
  have hcomm : ∀ g : G, (ρ g : Matrix ι ι K) * X.1 = X.1 * (ρ g : Matrix ι ι K) := fun g ↦ by
    have hg := congrArg Subtype.val ((Representation.mem_invariants _ X).mp hX g)
    rw [adZeroRep_apply, adjointAction_apply] at hg
    simpa [Matrix.mul_assoc, gl_inv_mul] using congrArg (· * (ρ g : Matrix ι ι K)) hg
  obtain ⟨c, hc⟩ := hschur X.1 hcomm
  have htr0 : X.1.trace = 0 := (mem_slSubmodule_iff X.1).mp X.2
  rw [hc, Matrix.scalar_apply, Matrix.trace_diagonal, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at htr0
  have hc0 : c = 0 := (mul_eq_zero.mp htr0).resolve_left hcard
  exact Subtype.ext (by rw [hc, hc0, map_zero]; rfl)

/-- **Polarized Adjoint Invariant Vanishing (`H⁰(G, ad⁺ ρ) = 0`)**: if `ρ` has scalar centralizer,
`ι` is nonempty, and `2 ≠ 0` in `K`, then `(polarizedAdRep ρ χ J hsd).invariants = ⊥`. -/
theorem invariants_polarizedAdRep_eq_bot [Nonempty ι] (h2 : (2 : K) ≠ 0) {ρ : G →* GL ι K}
    {χ : G →* Kˣ} {J : GL ι K} (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J)
    (hschur : HasScalarCentralizer ρ) : (polarizedAdRep ρ χ J hsd).invariants = ⊥ := by
  rw [eq_bot_iff]
  intro X hX
  rw [Submodule.mem_bot]
  have hcomm : ∀ g : G, (ρ g : Matrix ι ι K) * X.1 = X.1 * (ρ g : Matrix ι ι K) := fun g ↦ by
    have hg := congrArg Subtype.val ((Representation.mem_invariants _ X).mp hX g)
    rw [polarizedAdRep_apply, adjointAction_apply] at hg
    simpa [Matrix.mul_assoc, gl_inv_mul] using congrArg (· * (ρ g : Matrix ι ι K)) hg
  obtain ⟨c, hc⟩ := hschur X.1 hcomm
  have hpair := (mem_polarizedAdSubmodule_iff J X.1).mp X.2
  rw [hc] at hpair
  have hscT : (Matrix.scalar ι c)ᵀ = Matrix.scalar ι c := by
    ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, eq_comm]
  have hscL : Matrix.scalar ι c * (J : Matrix ι ι K) = c • (J : Matrix ι ι K) := by
    ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_mul]
  have hscR : (J : Matrix ι ι K) * Matrix.scalar ι c = c • (J : Matrix ι ι K) := by
    ext i j; simp [Matrix.scalar_apply, Matrix.mul_diagonal, mul_comm]
  rw [hscT, hscL, hscR, ← two_smul K (c • (J : Matrix ι ι K)), smul_smul] at hpair
  have hJ0 : (J : Matrix ι ι K) ≠ 0 := fun h0 ↦
    ((Matrix.isUnit_iff_isUnit_det _).mp J.isUnit).ne_zero (by rw [h0, Matrix.det_zero])
  have hc0 : c = 0 := (mul_eq_zero.mp ((smul_eq_zero.mp hpair).resolve_right hJ0)).resolve_left h2
  exact Subtype.ext (by rw [hc, hc0, map_zero]; rfl)

end SchurInvariantsAndCoboundaries

section CohomologyDimensions

universe u

variable {K G ι : Type u} [Field K] [Group G] [Fintype ι] [DecidableEq ι]

private lemma H0_eq_zero_of_invariants_eq_bot (A : Rep.{u} K G) (hbot : A.ρ.invariants = ⊥)
    (x : groupCohomology.H0 A) : x = 0 := by
  have h0 : (groupCohomology.H0Iso A).hom x = 0 := Subtype.ext <|
    (Submodule.mem_bot K).mp (hbot ▸ ((groupCohomology.H0Iso A).hom x).2)
  simpa [map_zero] using congrArg (groupCohomology.H0Iso A).inv h0

/-- `H⁰(G, ad⁰ ρ) = 0` in `groupCohomology.H0` under `HasScalarCentralizer ρ` and `char(K) ∤ n`. -/
theorem H0_adZeroRep_eq_zero {ρ : G →* GL ι K} (hschur : HasScalarCentralizer ρ)
    (hcard : (Fintype.card ι : K) ≠ 0) (x : groupCohomology.H0 (Rep.of (adZeroRep ρ))) : x = 0 :=
  H0_eq_zero_of_invariants_eq_bot _ (invariants_adZeroRep_eq_bot hschur hcard) x

/-- `H⁰(G, ad⁰ ρ) = 0` directly from irreducibility over an algebraically closed field (`char ∤ n`).
-/
theorem H0_adZeroRep_eq_zero_of_isMatrixIrreducible [IsAlgClosed K] {ρ : G →* GL ι K}
    (hirr : IsMatrixIrreducible ρ) (hcard : (Fintype.card ι : K) ≠ 0)
    (x : groupCohomology.H0 (Rep.of (adZeroRep ρ))) : x = 0 :=
  H0_adZeroRep_eq_zero (hasScalarCentralizer_of_isMatrixIrreducible hirr) hcard x

/-- `H⁰(G, ad⁺ ρ) = 0` in `groupCohomology.H0` under `HasScalarCentralizer ρ` and `2 ≠ 0`. -/
theorem H0_polarizedAdRep_eq_zero [Nonempty ι] (h2 : (2 : K) ≠ 0) {ρ : G →* GL ι K}
    {χ : G →* Kˣ} {J : GL ι K} (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J)
    (hschur : HasScalarCentralizer ρ)
    (x : groupCohomology.H0 (Rep.of (polarizedAdRep ρ χ J hsd))) : x = 0 :=
  H0_eq_zero_of_invariants_eq_bot _ (invariants_polarizedAdRep_eq_bot h2 hsd hschur) x

/-- `H⁰(G, ad⁺ ρ) = 0` directly from irreducibility over an algebraically closed field (`2 ≠ 0`). -/
theorem H0_polarizedAdRep_eq_zero_of_isMatrixIrreducible [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    {ρ : G →* GL ι K} {χ : G →* Kˣ} {J : GL ι K}
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) (hirr : IsMatrixIrreducible ρ)
    (x : groupCohomology.H0 (Rep.of (polarizedAdRep ρ χ J hsd))) : x = 0 := by
  have : Nonempty ι := hirr.1
  exact H0_polarizedAdRep_eq_zero h2 hsd (hasScalarCentralizer_of_isMatrixIrreducible hirr) x

/-- **Rank--Nullity Formula for `B¹(G, A)`**: for any finite-dimensional `A : Rep K G`,
`dim B¹(G, A) + dim A^G = dim A`. -/
theorem finrank_coboundaries₁_add_invariants (A : Rep.{u} K G) [Module.Finite K A] :
    Module.finrank K (groupCohomology.coboundaries₁ A) +
        Module.finrank K A.ρ.invariants =
      Module.finrank K A := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (groupCohomology.d₀₁ A).hom
  rw [groupCohomology.d₀₁_ker_eq_invariants] at hrn
  exact hrn

/-- **Exact Dimension of `B¹(G, ad⁰ ρ)`**: under `HasScalarCentralizer ρ`, `Nonempty ι`, and
`char(K) ∤ card ι`, `dim B¹(G, ad⁰ ρ) + 1 = (card ι)²` and `dim B¹(G, ad⁰ ρ) = (card ι)² - 1`. -/
theorem finrank_coboundaries₁_adZeroRep [Nonempty ι] {ρ : G →* GL ι K}
    (hschur : HasScalarCentralizer ρ) (hcard : (Fintype.card ι : K) ≠ 0) :
    Module.finrank K (groupCohomology.coboundaries₁ (Rep.of (adZeroRep ρ))) + 1 =
        Fintype.card ι * Fintype.card ι ∧
      Module.finrank K (groupCohomology.coboundaries₁ (Rep.of (adZeroRep ρ))) =
        Fintype.card ι * Fintype.card ι - 1 := by
  have hrn := finrank_coboundaries₁_add_invariants (Rep.of (adZeroRep ρ))
  have hbot : (Rep.of (adZeroRep ρ)).ρ.invariants = ⊥ := invariants_adZeroRep_eq_bot hschur hcard
  rw [hbot, finrank_bot, add_zero] at hrn
  have hsum : Module.finrank K (groupCohomology.coboundaries₁ (Rep.of (adZeroRep ρ))) + 1 =
      Fintype.card ι * Fintype.card ι := by
    rw [hrn]; exact finrank_slSubmodule (K := K) (ι := ι)
  exact ⟨hsum, by omega⟩

/-- **Exact Dimension of `B¹(G, ad⁺ ρ)`**: under `HasScalarCentralizer ρ`, `Nonempty ι`, and
`2 ≠ 0`, `dim B¹(G, ad⁺ ρ) = dim ad⁺(J)`. -/
theorem finrank_coboundaries₁_polarizedAdRep [Nonempty ι] (h2 : (2 : K) ≠ 0) {ρ : G →* GL ι K}
    {χ : G →* Kˣ} {J : GL ι K} (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J)
    (hschur : HasScalarCentralizer ρ) :
    Module.finrank K (groupCohomology.coboundaries₁ (Rep.of (polarizedAdRep ρ χ J hsd))) =
      Module.finrank K (polarizedAdSubmodule J) := by
  have hrn := finrank_coboundaries₁_add_invariants (Rep.of (polarizedAdRep ρ χ J hsd))
  have hbot : (Rep.of (polarizedAdRep ρ χ J hsd)).ρ.invariants = ⊥ :=
    invariants_polarizedAdRep_eq_bot h2 hsd hschur
  rw [hbot, finrank_bot, add_zero] at hrn
  exact hrn

/-- **Exact Cocycle--Coboundary--Cohomology Dimension Splitting**: whenever `Z¹(G, A)` is
finite-dimensional over `K`, `dim Z¹(G, A) = dim B¹(G, A) + dim H¹(G, A)`. -/
theorem finrank_cocycles₁_eq_coboundaries₁_add_H1 (A : Rep.{u} K G)
    [Module.Finite K (groupCohomology.cocycles₁ A)] :
    Module.finrank K (groupCohomology.cocycles₁ A) =
      Module.finrank K (groupCohomology.coboundaries₁ A) +
      Module.finrank K (groupCohomology.H1 A) := by
  have hsurj : LinearMap.range (groupCohomology.H1π A).hom = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    induction x using groupCohomology.H1_induction_on with
    | h f => exact ⟨f, rfl⟩
  have hker : LinearMap.ker (groupCohomology.H1π A).hom =
      (groupCohomology.coboundaries₁ A).comap (groupCohomology.cocycles₁ A).subtype := by
    ext f
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype]
    exact groupCohomology.H1π_eq_zero_iff f
  have hker_dim : Module.finrank K (LinearMap.ker (groupCohomology.H1π A).hom) =
      Module.finrank K (groupCohomology.coboundaries₁ A) := by
    rw [hker]
    exact
      ({ toFun := fun f ↦ ⟨f.1.1, f.2⟩
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl
         invFun := fun b ↦ ⟨⟨b.1, groupCohomology.coboundaries₁_le_cocycles₁ A b.2⟩, b.2⟩
         left_inv := fun _ ↦ rfl
         right_inv := fun _ ↦ rfl } : _ ≃ₗ[K] _).finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker (groupCohomology.H1π A).hom
  rw [hsurj, finrank_top, hker_dim, add_comm] at hrn
  exact hrn.symm

end CohomologyDimensions

/-! ### Section 2: Algebraic Inflation--Restriction with `G/N`-Invariance -/

section AlgebraicInfRes

universe u

variable {k G : Type u} [CommRing k] [Group G]

/-- Identification of subgroup invariants of `adZeroRep ρ` with `adZeroRep (ρ|_H)`. -/
lemma res_adZeroRep_invariants_eq {K ι : Type u} [Field K] [Fintype ι] [DecidableEq ι]
    (ρ : G →* GL ι K) (H : Subgroup G) :
    (Rep.res H.subtype (Rep.of (adZeroRep ρ))).ρ.invariants =
      (adZeroRep (ρ.comp H.subtype)).invariants := by
  ext X
  simp only [Representation.mem_invariants, Subtype.forall, Subtype.ext_iff]
  rfl

/-- Identification of subgroup invariants of `polarizedAdRep` with `polarizedAdRep (ρ|_H)`. -/
lemma res_polarizedAdRep_invariants_eq {K ι : Type u} [Field K] [Fintype ι] [DecidableEq ι]
    (ρ : G →* GL ι K) (χ : G →* Kˣ) (J : GL ι K)
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) (H : Subgroup G)
    (hsdH : IsConjugateSelfDual (MulEquiv.refl H) (χ.comp H.subtype) (ρ.comp H.subtype) J) :
    (Rep.res H.subtype (Rep.of (polarizedAdRep ρ χ J hsd))).ρ.invariants =
      (polarizedAdRep (ρ.comp H.subtype) (χ.comp H.subtype) J hsdH).invariants := by
  ext X
  simp only [Representation.mem_invariants, Subtype.forall, Subtype.ext_iff]
  rfl

/-- Restriction linear map `H¹(G, A) →ₗ[k] H¹(H, A)` for any subgroup `H ≤ G`. -/
def resH1 (A : Rep.{u} k G) (H : Subgroup G) :
    groupCohomology.H1 A →ₗ[k] groupCohomology.H1 (Rep.res H.subtype A) :=
  (groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1).hom

/-- Explicit action of `resH1 A H` on a cocycle class `H1π A f`. -/
lemma resH1_H1π (A : Rep.{u} k G) (H : Subgroup G) (f : groupCohomology.cocycles₁ A) :
    resH1 A H (groupCohomology.H1π A f) =
      groupCohomology.H1π (Rep.res H.subtype A)
        ⟨fun h ↦ f.1 h.1, by
          rw [groupCohomology.mem_cocycles₁_iff]
          intro h₁ h₂
          exact (groupCohomology.mem_cocycles₁_iff f.1).mp f.2 h₁.1 h₂.1⟩ := by
  change groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1 (groupCohomology.H1π A f) = _
  rw [groupCohomology.H1π_comp_map_apply]; congr 1

/-- Conjugation action on 1-cocycles `Z¹(N, A) →ₗ[k] Z¹(N, A)` by `g : G` for `N ◁ G`. -/
def conjCocycle₁ (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (g : G) :
    groupCohomology.cocycles₁ (Rep.res N.subtype A) →ₗ[k]
      groupCohomology.cocycles₁ (Rep.res N.subtype A) where
  toFun f :=
    ⟨fun n ↦ A.ρ g (f.1 ⟨g⁻¹ * n.1 * g, ‹N.Normal›.conj_mem' n.1 n.2 g⟩), by
      rw [groupCohomology.mem_cocycles₁_iff]
      intro n₁ n₂
      let c₁ : N := ⟨g⁻¹ * n₁.1 * g, ‹N.Normal›.conj_mem' n₁.1 n₁.2 g⟩
      let c₂ : N := ⟨g⁻¹ * n₂.1 * g, ‹N.Normal›.conj_mem' n₂.1 n₂.2 g⟩
      have hmul : (⟨g⁻¹ * (n₁ * n₂).1 * g, ‹N.Normal›.conj_mem' (n₁ * n₂).1 (n₁ * n₂).2 g⟩ : N) =
          c₁ * c₂ := Subtype.ext (by
        change g⁻¹ * (n₁.1 * n₂.1) * g = (g⁻¹ * n₁.1 * g) * (g⁻¹ * n₂.1 * g); group)
      have hf := (groupCohomology.mem_cocycles₁_iff f.1).mp f.2 c₁ c₂
      rw [hmul, hf, map_add]
      congr 1
      change A.ρ g (A.ρ (g⁻¹ * n₁.1 * g) (f.1 c₂)) = A.ρ n₁.1 (A.ρ g (f.1 c₂))
      calc A.ρ g (A.ρ (g⁻¹ * n₁.1 * g) (f.1 c₂))
          = (A.ρ g * A.ρ (g⁻¹ * n₁.1 * g)) (f.1 c₂) := rfl
        _ = A.ρ (g * (g⁻¹ * n₁.1 * g)) (f.1 c₂) := by rw [← map_mul]
        _ = A.ρ (n₁.1 * g) (f.1 c₂) := by rw [show g * (g⁻¹ * n₁.1 * g) = n₁.1 * g by group]
        _ = A.ρ n₁.1 (A.ρ g (f.1 c₂)) := by rw [map_mul]; rfl⟩
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ map_add (A.ρ g) _ _
  map_smul' c _ := Subtype.ext <| funext fun _ ↦ map_smul (A.ρ g) c _

private def conjH1Map (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (g : G) :
    groupCohomology.H1 (Rep.res N.subtype A) →ₗ[k]
      groupCohomology.H1 (Rep.res N.subtype A) :=
  let φ_n : N →* N :=
    { toFun := fun n ↦ ⟨g⁻¹ * n.1 * g, ‹N.Normal›.conj_mem' n.1 n.2 g⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun n₁ n₂ ↦ Subtype.ext (by
        change g⁻¹ * (n₁.1 * n₂.1) * g = (g⁻¹ * n₁.1 * g) * (g⁻¹ * n₂.1 * g); group) }
  let ψ : Rep.res φ_n (Rep.res N.subtype A) ⟶ Rep.res N.subtype A :=
    Rep.ofHom ⟨A.ρ g, fun n ↦ LinearMap.ext fun a ↦ by
      change A.ρ g (A.ρ (g⁻¹ * n.1 * g) a) = A.ρ n.1 (A.ρ g a)
      calc A.ρ g (A.ρ (g⁻¹ * n.1 * g) a)
          = (A.ρ g * A.ρ (g⁻¹ * n.1 * g)) a := rfl
        _ = A.ρ (g * (g⁻¹ * n.1 * g)) a := by rw [← map_mul]
        _ = A.ρ (n.1 * g) a := by rw [show g * (g⁻¹ * n.1 * g) = n.1 * g by group]
        _ = A.ρ n.1 (A.ρ g a) := by rw [map_mul]; rfl⟩
  (groupCohomology.map φ_n ψ 1).hom

private lemma conjH1Map_H1π (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (g : G)
    (f : groupCohomology.cocycles₁ (Rep.res N.subtype A)) :
    conjH1Map A N g (groupCohomology.H1π (Rep.res N.subtype A) f) =
      groupCohomology.H1π (Rep.res N.subtype A) (conjCocycle₁ A N g f) := by
  change groupCohomology.map _ _ 1 (groupCohomology.H1π _ f) = _
  rw [groupCohomology.H1π_comp_map_apply]; congr 1

private lemma conjH1Map_mem_eq_id (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]
    {m : G} (hm : m ∈ N) : conjH1Map A N m = LinearMap.id := by
  ext x
  induction x using groupCohomology.H1_induction_on with
  | h f =>
    rw [LinearMap.id_apply, conjH1Map_H1π, groupCohomology.H1π_eq_iff]
    refine ⟨f.1 ⟨m, hm⟩, funext fun n ↦ ?_⟩
    have hf := (groupCohomology.mem_cocycles₁_iff f.1).mp f.2
    let m' : N := ⟨m, hm⟩
    let c : N := ⟨m⁻¹ * n.1 * m, ‹N.Normal›.conj_mem' n.1 n.2 m⟩
    have hprod : n * m' = m' * c := Subtype.ext (by change n.1 * m = m * (m⁻¹ * n.1 * m); group)
    have h1 := hf n m'; rw [hprod] at h1
    have heq : A.ρ n.1 (f.1 m') + f.1 n = A.ρ m (f.1 c) + f.1 m' := h1.symm.trans (hf m' c)
    change A.ρ n.1 (f.1 m') - f.1 m' = A.ρ m (f.1 c) - f.1 n
    calc A.ρ n.1 (f.1 m') - f.1 m'
        = (A.ρ n.1 (f.1 m') + f.1 n) - f.1 m' - f.1 n := by abel
      _ = (A.ρ m (f.1 c) + f.1 m') - f.1 m' - f.1 n := by rw [heq]
      _ = A.ρ m (f.1 c) - f.1 n := by abel

/-- **Canonical Conjugation Representation of `G ⧸ N` on `H¹(N, A)`**: for any normal subgroup
`N ◁ G`, conjugation `(g · f)(n) = g · f(g⁻¹ n g)` descends to a `k`-linear action of `G ⧸ N`
on `H¹(N, A)`. -/
def conjH1Action (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] :
    Representation k (G ⧸ N) (groupCohomology.H1 (Rep.res N.subtype A)) where
  toFun := QuotientGroup.lift N
    { toFun := conjH1Map A N
      map_one' := LinearMap.ext fun x ↦ by
        induction x using groupCohomology.H1_induction_on with
        | h f =>
          rw [conjH1Map_H1π, one_apply_eq_self]
          congr 1; refine Subtype.ext (funext fun n ↦ ?_)
          change A.ρ 1 (f.1 ⟨1⁻¹ * n.1 * 1, _⟩) = f.1 n
          have h1 : (⟨1⁻¹ * n.1 * 1, ‹N.Normal›.conj_mem' n.1 n.2 1⟩ : N) = n :=
            Subtype.ext (by simp)
          rw [h1, map_one]; rfl
      map_mul' := fun g₁ g₂ ↦ LinearMap.ext fun x ↦ by
        induction x using groupCohomology.H1_induction_on with
        | h f =>
          rw [mul_apply_eq_comp, conjH1Map_H1π, conjH1Map_H1π, conjH1Map_H1π]
          congr 1; refine Subtype.ext (funext fun n ↦ ?_)
          change A.ρ (g₁ * g₂) (f.1 ⟨(g₁ * g₂)⁻¹ * n.1 * (g₁ * g₂), _⟩) =
            A.ρ g₁ (A.ρ g₂ (f.1 ⟨g₂⁻¹ * (g₁⁻¹ * n.1 * g₁) * g₂, _⟩))
          have harg : (⟨(g₁ * g₂)⁻¹ * n.1 * (g₁ * g₂),
                ‹N.Normal›.conj_mem' n.1 n.2 (g₁ * g₂)⟩ : N) =
              ⟨g₂⁻¹ * (g₁⁻¹ * n.1 * g₁) * g₂,
                ‹N.Normal›.conj_mem' (g₁⁻¹ * n.1 * g₁) (‹N.Normal›.conj_mem' n.1 n.2 g₁) g₂⟩ :=
            Subtype.ext (by group)
          rw [harg, map_mul]; rfl }
    (fun _ hm ↦ conjH1Map_mem_eq_id A N hm)
  map_one' := map_one _
  map_mul' := map_mul _

/-- Explicit evaluation of `conjH1Action A N (QuotientGroup.mk g)` on a cocycle class. -/
lemma conjH1Action_mk_H1π (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (g : G)
    (f : groupCohomology.cocycles₁ (Rep.res N.subtype A)) :
    conjH1Action A N (QuotientGroup.mk g) (groupCohomology.H1π (Rep.res N.subtype A) f) =
      groupCohomology.H1π (Rep.res N.subtype A) (conjCocycle₁ A N g f) :=
  conjH1Map_H1π A N g f

/-- **Restriction Lands in `G ⧸ N`-Invariants**: for every `x ∈ H¹(G, A)`, `resH1 A N x` is
invariant under `conjH1Action A N`. -/
theorem resH1_mem_conjInvariants (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]
    (x : groupCohomology.H1 A) : resH1 A N x ∈ (conjH1Action A N).invariants := by
  rw [Representation.mem_invariants]
  intro q
  induction q using QuotientGroup.induction_on with
  | H g =>
    induction x using groupCohomology.H1_induction_on with
    | h f =>
      rw [resH1_H1π, conjH1Action_mk_H1π, groupCohomology.H1π_eq_iff]
      refine ⟨f.1 g, funext fun n ↦ ?_⟩
      have hf := (groupCohomology.mem_cocycles₁_iff f.1).mp f.2
      have h1 := hf n.1 g
      rw [show n.1 * g = g * (g⁻¹ * n.1 * g) by group] at h1
      have heq : A.ρ n.1 (f.1 g) + f.1 n.1 = A.ρ g (f.1 (g⁻¹ * n.1 * g)) + f.1 g :=
        h1.symm.trans (hf g (g⁻¹ * n.1 * g))
      change A.ρ n.1 (f.1 g) - f.1 g = A.ρ g (f.1 (g⁻¹ * n.1 * g)) - f.1 n.1
      calc A.ρ n.1 (f.1 g) - f.1 g
          = (A.ρ n.1 (f.1 g) + f.1 n.1) - f.1 g - f.1 n.1 := by abel
        _ = (A.ρ g (f.1 (g⁻¹ * n.1 * g)) + f.1 g) - f.1 g - f.1 n.1 := by rw [heq]
        _ = A.ρ g (f.1 (g⁻¹ * n.1 * g)) - f.1 n.1 := by abel

/-- Restriction factored into `G ⧸ N`-invariants: `H¹(G, A) →ₗ[k] H¹(N, A)^{G/N}`. -/
def resH1ToInvariants (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] :
    groupCohomology.H1 A →ₗ[k] (conjH1Action A N).invariants where
  toFun x := ⟨resH1 A N x, resH1_mem_conjInvariants A N x⟩
  map_add' x y := Subtype.ext (map_add (resH1 A N) x y)
  map_smul' c x := Subtype.ext (map_smul (resH1 A N) c x)

/-- **Algebraic Inflation--Restriction Exactness at `H¹`**: for any normal subgroup `N ◁ G`,
inflation `H¹(G ⧸ N, A^N) → H¹(G, A)` is injective with image equal to `ker (resH1 A N)`. -/
theorem infRes_exact_at_H1 (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] :
    Function.Injective (groupCohomology.H1InfRes A N).f.hom ∧
      LinearMap.range (groupCohomology.H1InfRes A N).f.hom = LinearMap.ker (resH1 A N) := by
  have hinj : Function.Injective (groupCohomology.H1InfRes A N).f.hom :=
    (ModuleCat.mono_iff_injective (groupCohomology.H1InfRes A N).f).mp inferInstance
  have hex := (ShortComplex.moduleCat_exact_iff _).mp (groupCohomology.H1InfRes_exact A N)
  refine ⟨hinj, le_antisymm ?_ fun y hy ↦ hex y hy⟩
  rintro y ⟨z, rfl⟩
  exact congrArg (fun φ ↦ φ z) (groupCohomology.H1InfRes A N).zero

/-- **Restriction Injectivity When `H⁰(N, A) = 0`**: when `(Rep.res N.subtype A).ρ.invariants = ⊥`
for a normal subgroup `N ◁ G`, `H¹(G ⧸ N, A^N) = 0` and
`resH1ToInvariants A N : H¹(G, A) →ₗ[k] H¹(N, A)^{G/N}` is injective. -/
theorem resH1ToInvariants_injective_of_invariants_eq_bot (A : Rep.{u} k G) (N : Subgroup G)
    [N.Normal] (hbot : (Rep.res N.subtype A).ρ.invariants = ⊥) :
    (∀ z : groupCohomology.H1 (A.quotientToInvariants N), z = 0) ∧
      Function.Injective (resH1ToInvariants A N) := by
  have hvan : ∀ z : groupCohomology.H1 (A.quotientToInvariants N), z = 0 := fun z ↦ by
    induction z using groupCohomology.H1_induction_on with
    | h f =>
      have hf0 : f = 0 := Subtype.ext <| funext fun q ↦ Subtype.ext <|
        (Submodule.mem_bot k).mp (hbot ▸ (f.1 q).2)
      rw [hf0, map_zero]
  refine ⟨hvan, ?_⟩
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  have hmem : x ∈ LinearMap.range (groupCohomology.H1InfRes A N).f.hom := by
    rw [(infRes_exact_at_H1 A N).2]; exact congrArg Subtype.val ((LinearMap.mem_ker).mp hx)
  obtain ⟨z, rfl⟩ := hmem
  rw [hvan z, map_zero]

/-- **Injectivity of Normal-Subgroup Restriction on `H¹(G, ad⁰ ρ)`**: if `ρ|_N` has scalar
centralizer and `char(K) ∤ card ι`, then `H¹(G, ad⁰ ρ) →ₗ[K] H¹(N, ad⁰ ρ)^{G/N}` is injective. -/
theorem resH1ToInvariants_adZeroRep_injective {K ι : Type u} [Field K] [Fintype ι] [DecidableEq ι]
    (ρ : G →* GL ι K) (N : Subgroup G) [N.Normal]
    (hschur : HasScalarCentralizer (ρ.comp N.subtype)) (hcard : (Fintype.card ι : K) ≠ 0) :
    Function.Injective (resH1ToInvariants (Rep.of (adZeroRep ρ)) N) :=
  (resH1ToInvariants_injective_of_invariants_eq_bot (Rep.of (adZeroRep ρ)) N
    (by rw [res_adZeroRep_invariants_eq]; exact invariants_adZeroRep_eq_bot hschur hcard)).2

/-- **Injectivity of Normal-Subgroup Restriction on `H¹(G, ad⁺ ρ)`**: if `ρ|_N` has scalar
centralizer, `ι` is nonempty, and `2 ≠ 0`, then `H¹(G, ad⁺ ρ) →ₗ[K] H¹(N, ad⁺ ρ)^{G/N}` is
injective. -/
theorem resH1ToInvariants_polarizedAdRep_injective {K ι : Type u} [Field K] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (h2 : (2 : K) ≠ 0) (ρ : G →* GL ι K) (χ : G →* Kˣ) (J : GL ι K)
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) (N : Subgroup G) [N.Normal]
    (hschur : HasScalarCentralizer (ρ.comp N.subtype)) :
    Function.Injective (resH1ToInvariants (Rep.of (polarizedAdRep ρ χ J hsd)) N) :=
  (resH1ToInvariants_injective_of_invariants_eq_bot (Rep.of (polarizedAdRep ρ χ J hsd)) N
    (by
      rw [res_polarizedAdRep_invariants_eq ρ χ J hsd N (isSelfDual_comp_subgroup hsd N)]
      exact invariants_polarizedAdRep_eq_bot h2 (isSelfDual_comp_subgroup hsd N) hschur)).2

/-- **Coprime-Order Finite-Group Vanishing**: if `Q` is a finite group whose order is invertible in
`K`, then `H¹(Q, A) = 0` for every `A : Rep K Q`. -/
theorem H1_eq_zero_of_finite_invertible_card {K Q : Type u} [Field K] [Group Q] [Fintype Q]
    (hcard : (Fintype.card Q : K) ≠ 0) (A : Rep.{u} K Q) (x : groupCohomology.H1 A) : x = 0 := by
  induction x using groupCohomology.H1_induction_on with
  | h f =>
    rw [groupCohomology.H1π_eq_zero_iff]
    let a : A := -((Fintype.card Q : K)⁻¹ • ∑ q : Q, f.1 q)
    refine ⟨a, funext fun g ↦ ?_⟩
    have hf := (groupCohomology.mem_cocycles₁_iff f.1).mp f.2
    have hsum : A.ρ g (∑ q : Q, f.1 q) = (∑ q : Q, f.1 q) - (Fintype.card Q : K) • f.1 g := by
      refine eq_sub_of_add_eq ?_
      calc A.ρ g (∑ q : Q, f.1 q) + (Fintype.card Q : K) • f.1 g
          = (∑ q : Q, A.ρ g (f.1 q)) + ∑ _q : Q, f.1 g := by
              rw [map_sum, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
        _ = ∑ q : Q, (A.ρ g (f.1 q) + f.1 g) := (Finset.sum_add_distrib).symm
        _ = ∑ q : Q, f.1 (g * q) := Finset.sum_congr rfl fun q _ ↦ (hf g q).symm
        _ = ∑ q : Q, f.1 q := Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ ↦ rfl
    change A.ρ g a - a = f.1 g
    simp only [a, map_neg, map_smul, hsum, smul_sub, smul_smul, inv_mul_cancel₀ hcard, one_smul]
    abel

/-- **Coprime-Index Base-Change Restriction Injectivity**: if `N ◁ G` has finite quotient `G ⧸ N`
whose order is invertible in `K`, then `resH1ToInvariants A N : H¹(G, A) →ₗ[K] H¹(N, A)^{G/N}` is
injective (with no assumption on `A^N`). -/
theorem resH1ToInvariants_injective_of_coprime_index {K : Type u} [Field K] (A : Rep.{u} K G)
    (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)]
    (hcard : (Fintype.card (G ⧸ N) : K) ≠ 0) :
    Function.Injective (resH1ToInvariants A N) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  have hmem : x ∈ LinearMap.range (groupCohomology.H1InfRes A N).f.hom := by
    rw [(infRes_exact_at_H1 A N).2]; exact congrArg Subtype.val ((LinearMap.mem_ker).mp hx)
  obtain ⟨z, rfl⟩ := hmem
  rw [H1_eq_zero_of_finite_invertible_card hcard (A.quotientToInvariants N) z, map_zero]

end AlgebraicInfRes

/-! ### Section 3: Continuous 1-Cocycle Cohomology & Continuous Inflation--Restriction -/

section ContinuousInfRes

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]

/-- Submodule of continuous 1-cocycles `Z¹_cts(G, A) ≤ Z¹(G, A)`. -/
def continuousCocycles₁ (A : Rep.{u} k G) [TopologicalSpace A] [IsTopologicalAddGroup A]
    [ContinuousConstSMul k A] : Submodule k (groupCohomology.cocycles₁ A) where
  carrier := { f : groupCohomology.cocycles₁ A | Continuous f.1 }
  add_mem' h₁ h₂ := h₁.add h₂
  zero_mem' := continuous_const
  smul_mem' c {_} hf := hf.const_smul c

/-- Membership criterion for `continuousCocycles₁ A`. -/
@[simp]
lemma mem_continuousCocycles₁_iff (A : Rep.{u} k G) [TopologicalSpace A] [IsTopologicalAddGroup A]
    [ContinuousConstSMul k A] (f : groupCohomology.cocycles₁ A) :
    f ∈ continuousCocycles₁ A ↔ Continuous f.1 := by rfl

/-- Submodule of continuous 1-coboundaries inside `continuousCocycles₁ A`. -/
def continuousCoboundaries₁ (A : Rep.{u} k G) [TopologicalSpace A] [IsTopologicalAddGroup A]
    [ContinuousConstSMul k A] : Submodule k (continuousCocycles₁ A) :=
  ((groupCohomology.coboundaries₁ A).comap (groupCohomology.cocycles₁ A).subtype).comap
    (continuousCocycles₁ A).subtype

/-- Membership criterion for `continuousCoboundaries₁ A`. -/
@[simp]
lemma mem_continuousCoboundaries₁_iff (A : Rep.{u} k G) [TopologicalSpace A]
    [IsTopologicalAddGroup A] [ContinuousConstSMul k A] (f : continuousCocycles₁ A) :
    f ∈ continuousCoboundaries₁ A ↔ f.1.1 ∈ groupCohomology.coboundaries₁ A := by rfl

/-- Continuous first group cohomology `H¹_cts(G, A) := Z¹_cts(G, A) ⧸ B¹_cts(G, A)`. -/
abbrev ContinuousH1 (A : Rep.{u} k G) [TopologicalSpace A] [IsTopologicalAddGroup A]
    [ContinuousConstSMul k A] : Type u :=
  continuousCocycles₁ A ⧸ continuousCoboundaries₁ A

/-- Canonical quotient map `Z¹_cts(G, A) →ₗ[k] H¹_cts(G, A)`. -/
def continuousH1π (A : Rep.{u} k G) [TopologicalSpace A] [IsTopologicalAddGroup A]
    [ContinuousConstSMul k A] : continuousCocycles₁ A →ₗ[k] ContinuousH1 A :=
  (continuousCoboundaries₁ A).mkQ

/-- Canonical forgetful map `H¹_cts(G, A) →ₗ[k] H¹(G, A)`. -/
def continuousH1ToH1 (A : Rep.{u} k G) [TopologicalSpace A] [IsTopologicalAddGroup A]
    [ContinuousConstSMul k A] : ContinuousH1 A →ₗ[k] groupCohomology.H1 A :=
  (continuousCoboundaries₁ A).liftQ
    ((groupCohomology.H1π A).hom.comp (continuousCocycles₁ A).subtype)
    (fun f hf ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
        groupCohomology.H1π_eq_zero_iff]
      exact hf)

/-- The canonical map `H¹_cts(G, A) →ₗ[k] H¹(G, A)` is always injective. -/
theorem continuousH1ToH1_injective (A : Rep.{u} k G) [TopologicalSpace A] [IsTopologicalAddGroup A]
    [ContinuousConstSMul k A] : Function.Injective (continuousH1ToH1 A) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  induction x using Submodule.Quotient.induction_on with
  | H f =>
    rw [LinearMap.mem_ker] at hx
    change groupCohomology.H1π A f.1 = 0 at hx
    rw [groupCohomology.H1π_eq_zero_iff] at hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr hx

/-- Continuous restriction `H¹_cts(G, A) →ₗ[k] H¹_cts(H, A)` for any subgroup `H ≤ G`. -/
def continuousRes (A : Rep.{u} k G) [TopologicalSpace A] [IsTopologicalAddGroup A]
    [ContinuousConstSMul k A] (H : Subgroup G) :
    ContinuousH1 A →ₗ[k] ContinuousH1 (Rep.res H.subtype A) :=
  let resZ : continuousCocycles₁ A →ₗ[k] continuousCocycles₁ (Rep.res H.subtype A) :=
    { toFun := fun f ↦
        ⟨⟨fun h : H ↦ f.1.1 h.1, by
            rw [groupCohomology.mem_cocycles₁_iff]
            intro h₁ h₂
            exact (groupCohomology.mem_cocycles₁_iff f.1.1).mp f.1.2 h₁.1 h₂.1⟩,
          f.2.comp continuous_subtype_val⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  (continuousCoboundaries₁ A).liftQ ((continuousH1π (Rep.res H.subtype A)).comp resZ)
    (fun _ ⟨a, ha⟩ ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨a, funext fun h ↦ congrFun ha h.1⟩)

/-- Characterization of triviality under `continuousRes A H` on a cocycle class. -/
lemma continuousRes_mk_eq_zero_iff (A : Rep.{u} k G) [TopologicalSpace A] [IsTopologicalAddGroup A]
    [ContinuousConstSMul k A] (H : Subgroup G) (f : continuousCocycles₁ A) :
    continuousRes A H (Submodule.Quotient.mk f) = 0 ↔
      ∃ a : A, ∀ h : H, A.ρ h.1 a - a = f.1.1 h.1 := by
  change Submodule.Quotient.mk _ = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, mem_continuousCoboundaries₁_iff]
  constructor
  · rintro ⟨a, ha⟩; exact ⟨a, fun h ↦ congrFun ha h⟩
  · rintro ⟨a, ha⟩; exact ⟨a, funext ha⟩

/-- Continuous inflation `H¹_cts(G ⧸ N, A^N) →ₗ[k] H¹_cts(G, A)` for any normal subgroup `N ◁ G`. -/
def continuousInf (A : Rep.{u} k G) [TopologicalSpace A] [IsTopologicalAddGroup A]
    [ContinuousConstSMul k A] (N : Subgroup G) [N.Normal] :
    ContinuousH1 (A.quotientToInvariants N) →ₗ[k] ContinuousH1 A :=
  let infZ : continuousCocycles₁ (A.quotientToInvariants N) →ₗ[k] continuousCocycles₁ A :=
    { toFun := fun f ↦
        ⟨⟨fun g : G ↦ (f.1.1 (QuotientGroup.mk g)).1, by
            rw [groupCohomology.mem_cocycles₁_iff]
            intro g₁ g₂
            exact congrArg Subtype.val
              ((groupCohomology.mem_cocycles₁_iff f.1.1).mp f.1.2
                (QuotientGroup.mk g₁) (QuotientGroup.mk g₂))⟩,
          continuous_subtype_val.comp (f.2.comp QuotientGroup.continuous_mk)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  (continuousCoboundaries₁ (A.quotientToInvariants N)).liftQ ((continuousH1π A).comp infZ)
    (fun _ ⟨a, ha⟩ ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      exact (Submodule.Quotient.mk_eq_zero _).mpr
        ⟨a.1, funext fun g ↦ congrArg Subtype.val (congrFun ha (QuotientGroup.mk g))⟩)

/-- **Continuous Inflation--Restriction Exact Sequence**: for any normal subgroup `N ◁ G` and
`A : Rep k G` with continuous orbit maps `g ↦ A.ρ g a`:
1. `continuousInf A N` is injective;
2. `LinearMap.range (continuousInf A N) = LinearMap.ker (continuousRes A N)`. -/
theorem continuousInfRes_exact (A : Rep.{u} k G) [TopologicalSpace A] [IsTopologicalAddGroup A]
    [ContinuousConstSMul k A] (hact : ∀ a : A, Continuous (fun g : G ↦ A.ρ g a))
    (N : Subgroup G) [N.Normal] :
    Function.Injective (continuousInf A N) ∧
      LinearMap.range (continuousInf A N) = LinearMap.ker (continuousRes A N) := by
  have hcomp_inj : ∀ z : ContinuousH1 (A.quotientToInvariants N),
      continuousH1ToH1 A (continuousInf A N z) =
        (groupCohomology.H1InfRes A N).f.hom (continuousH1ToH1 (A.quotientToInvariants N) z) := by
    intro z
    induction z using Submodule.Quotient.induction_on with
    | H f =>
      change groupCohomology.H1π A _ =
        (groupCohomology.H1InfRes A N).f (groupCohomology.H1π (A.quotientToInvariants N) f.1)
      rw [groupCohomology.HInfRes_f, groupCohomology.H1π_comp_map_apply]
      congr 1
  have hinj : Function.Injective (continuousInf A N) := fun z₁ z₂ hz ↦ by
    have h1 := congrArg (continuousH1ToH1 A) hz
    rw [hcomp_inj, hcomp_inj] at h1
    exact continuousH1ToH1_injective _ ((infRes_exact_at_H1 A N).1 h1)
  refine ⟨hinj, le_antisymm ?_ ?_⟩
  · rintro y ⟨z, rfl⟩
    rw [LinearMap.mem_ker]
    induction z using Submodule.Quotient.induction_on with
    | H f =>
      refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨0, funext fun n ↦ ?_⟩
      change A.ρ n.1 0 - 0 = (f.1.1 (QuotientGroup.mk n.1)).1
      have hf1 : f.1.1 1 = 0 := groupCohomology.cocycles₁_map_one f.1
      rw [map_zero, sub_zero, (QuotientGroup.eq_one_iff n.1).mpr n.2, hf1]; rfl
  · intro y hy
    rw [LinearMap.mem_ker] at hy
    induction y using Submodule.Quotient.induction_on with
    | H f =>
      obtain ⟨a₀, ha₀⟩ := (continuousRes_mk_eq_zero_iff A N f).mp hy
      let f' : G → A := fun g ↦ f.1.1 g - (A.ρ g a₀ - a₀)
      have hf'_cont : Continuous f' := f.2.sub ((hact a₀).sub continuous_const)
      have hf'_coc : ∀ g₁ g₂ : G, f' (g₁ * g₂) = A.ρ g₁ (f' g₂) + f' g₁ := fun g₁ g₂ ↦ by
        have hf := (groupCohomology.mem_cocycles₁_iff f.1.1).mp f.1.2 g₁ g₂
        simp only [f', hf, map_sub, map_mul, mul_apply_eq_comp]; abel
      have hf'_N : ∀ n ∈ N, f' n = 0 := fun n hn ↦ by
        simp [f', ha₀ ⟨n, hn⟩]
      have hf'_inv : ∀ g : G, f' g ∈ Representation.invariants (A.ρ.comp N.subtype) := fun g ↦
        (Representation.mem_invariants _ _).mpr fun n ↦ by
          have hconj : g⁻¹ * n.1 * g ∈ N := ‹N.Normal›.conj_mem' n.1 n.2 g
          have h1 : f' (n.1 * g) = A.ρ n.1 (f' g) := by
            rw [hf'_coc n.1 g, hf'_N n.1 n.2, add_zero]
          have h2 : f' (n.1 * g) = f' g := by
            rw [show n.1 * g = g * (g⁻¹ * n.1 * g) by group, hf'_coc, hf'_N _ hconj, map_zero,
              zero_add]
          exact h1.symm.trans h2
      have hf'_desc : ∀ g₁ g₂ : G, QuotientGroup.mk (s := N) g₁ = QuotientGroup.mk g₂ →
          f' g₁ = f' g₂ := fun g₁ g₂ hq ↦ by
        have hmem : g₂⁻¹ * g₁ ∈ N := QuotientGroup.eq.mp hq.symm
        rw [show g₁ = g₂ * (g₂⁻¹ * g₁) by group, hf'_coc, hf'_N _ hmem, map_zero, zero_add]
      let fbar : G ⧸ N → Representation.invariants (A.ρ.comp N.subtype) :=
        Quotient.lift (fun g ↦ ⟨f' g, hf'_inv g⟩)
          (fun g₁ g₂ hrel ↦ Subtype.ext (hf'_desc g₁ g₂ (Quotient.sound hrel)))
      have hfbar_cont : Continuous fbar := by
        rw [(QuotientGroup.isQuotientMap_mk N).continuous_iff]
        exact continuous_induced_rng.mpr hf'_cont
      have hfbar_coc : fbar ∈ groupCohomology.cocycles₁ (A.quotientToInvariants N) := by
        rw [groupCohomology.mem_cocycles₁_iff]
        intro q₁ q₂
        induction q₁ using QuotientGroup.induction_on with
        | H g₁ =>
          induction q₂ using QuotientGroup.induction_on with
          | H g₂ => exact Subtype.ext (hf'_coc g₁ g₂)
      refine ⟨continuousH1π (A.quotientToInvariants N) ⟨⟨fbar, hfbar_coc⟩, hfbar_cont⟩, ?_⟩
      apply continuousH1ToH1_injective A
      change groupCohomology.H1π A _ = groupCohomology.H1π A f.1
      rw [groupCohomology.H1π_eq_iff]
      refine ⟨-a₀, funext fun g ↦ ?_⟩
      change A.ρ g (-a₀) - (-a₀) = f' g - f.1.1 g
      simp only [f', map_neg]; abel

/-- **Continuous Restriction Injectivity When `H⁰(N, A) = 0`**: whenever
`(Rep.res N.subtype A).ρ.invariants = ⊥`, `continuousRes A N : H¹_cts(G, A) →ₗ[k] H¹_cts(N, A)` is
injective. -/
theorem continuousRes_injective_of_invariants_eq_bot (A : Rep.{u} k G) [TopologicalSpace A]
    [IsTopologicalAddGroup A] [ContinuousConstSMul k A]
    (hact : ∀ a : A, Continuous (fun g : G ↦ A.ρ g a)) (N : Subgroup G) [N.Normal]
    (hbot : (Rep.res N.subtype A).ρ.invariants = ⊥) :
    Function.Injective (continuousRes A N) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  have hmem : x ∈ LinearMap.range (continuousInf A N) := by
    rw [(continuousInfRes_exact A hact N).2]; exact hx
  obtain ⟨z, rfl⟩ := hmem
  have hz0 : z = 0 := continuousH1ToH1_injective (A.quotientToInvariants N) <| by
    rw [map_zero]; exact (resH1ToInvariants_injective_of_invariants_eq_bot A N hbot).1 _
  rw [hz0, map_zero]


end ContinuousInfRes

end PaperLib.AdjointInflationRestriction

end
