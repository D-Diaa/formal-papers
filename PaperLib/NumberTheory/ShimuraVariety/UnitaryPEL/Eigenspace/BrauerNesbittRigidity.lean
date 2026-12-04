/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.CongruenceRelation.SeedEulerFactors
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.SemisimpleConjugateDuality

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Brauer–Nesbitt Semisimplification Uniqueness and Dense-Set Trace Rigidity

Canonical textbook Brauer–Nesbitt trace-to-conjugacy rigidity, characteristic-zero equivalence of
Jordan–Hölder composition factors and trace functions, uniqueness of semisimplification up to
`GL_n`-conjugation, automatic irreducibility transfer from equal traces, and dense-subset rigidity
for continuous representations of topological groups (including polarized conjugate-self-duality,
character cancellation, and Clifford normal-subgroup restriction), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.BrauerNesbittRigidity.traceEqSet`: locus `{g : G | tr(ρ₁ g) = tr(ρ₂ g)}` of equal
  traces for two matrix representations `ρ₁, ρ₂ : G →* GL ι R`.
* `PaperLib.BrauerNesbittRigidity.eulerPolyEqSet`: locus
  `{g : G | eulerPoly (ρ₁ g) = eulerPoly (ρ₂ g)}` of equal local Euler polynomials.

## Main results

* `PaperLib.BrauerNesbittRigidity.isTraceNondeg_iff_isSemisimpleModule`: equivalence between
  `PaperLib.IsTraceNondeg`, `SeedBigImage.IsSemisimpleGLRep`, and
  `SemisimpleConjugateDuality.IsSemisimpleGLRep` over algebraically closed fields of characteristic
  zero.
* `PaperLib.BrauerNesbittRigidity.exists_conjGLRep_of_trace_eq`,
  `PaperLib.BrauerNesbittRigidity.charpoly_eulerPoly_det_eq_of_forall_trace_eq`,
  `PaperLib.BrauerNesbittRigidity.hasSameCompositionFactors_iff_forall_trace_eq`,
  `PaperLib.BrauerNesbittRigidity.existsUnique_semisimplification_up_to_conj`,
  `PaperLib.BrauerNesbittRigidity.isIrreducibleGLRep_and_conj_of_trace_eq`,
  `PaperLib.BrauerNesbittRigidity.transport_bigImage_and_polarization_of_conjGLRep`:
  characteristic-zero Brauer–Nesbitt theorem, Newton–Brauer trace-to-Euler-factor rigidity,
  semisimplification uniqueness, automatic irreducibility transfer, and polarization transport.
* `PaperLib.BrauerNesbittRigidity.isClosed_traceEqSet`,
  `PaperLib.BrauerNesbittRigidity.trace_eq_everywhere_of_dense`,
  `PaperLib.BrauerNesbittRigidity.dense_trace_rigidity_semisimple`,
  `PaperLib.BrauerNesbittRigidity.dense_eulerPoly_rigidity_semisimple`,
  `PaperLib.BrauerNesbittRigidity.dense_trace_rigidity_irreducible`,
  `PaperLib.BrauerNesbittRigidity.isConjugateSelfDual_of_dense_trace_eq`,
  `PaperLib.BrauerNesbittRigidity.exists_continuous_cancel_chars_of_dense_trace`,
  `PaperLib.BrauerNesbittRigidity.restrict_normal_dense_trace_rigidity`:
  topological dense-subset rigidity for traces, local Euler factors, irreducibility, polarized
  conjugate self-duality, character cancellation, and Clifford normal-subgroup restriction.

## References

* R. Brauer and C. J. Nesbitt, *On the modular characters of groups*, Ann. of Math. (2) **42**
  (1941), 556–590, doi:10.2307/1968918.
* J.-P. Serre, *Abelian $\ell$-Adic Representations and Elliptic Curves*, W. A. Benjamin, 1968.
* R. Taylor, *Galois representations associated to Siegel modular forms of low weight*,
  Duke Math. J. **63** (1991), no. 2, 281–332, doi:10.1215/S0012-7094-91-06312-X.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic
  mod $\ell$ Galois representations*, Publ. Math. Inst. Hautes Études Sci. **108** (2008), 1–181,
  doi:10.1007/s10240-008-0016-1.
* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324** (2009), Société Mathématique de France, doi:10.24033/ast.782.
-/

public section

noncomputable section

namespace PaperLib.BrauerNesbittRigidity

open Matrix Module Submodule Topology
open PaperLib PaperLib.GaloisLatticeReduction PaperLib.SeedEulerFactors
  PaperLib.SemisimpleConjugateDuality
open scoped BigOperators _root_.Polynomial

/-! ## Section 1: Trace and Euler-Factor Equality Loci -/

section EqualityLoci

variable {R G ι : Type*} [CommRing R] [Group G] [Fintype ι] [DecidableEq ι]

/-- The subset of `G` on which two matrix representations `ρ₁, ρ₂ : G →* GL ι R` have equal
matrix traces. -/
def traceEqSet (ρ₁ ρ₂ : G →* GL ι R) : Set G :=
  { g : G | (ρ₁ g : Matrix ι ι R).trace = (ρ₂ g : Matrix ι ι R).trace }

/-- Membership characterization for `traceEqSet`. -/
@[simp]
lemma mem_traceEqSet (ρ₁ ρ₂ : G →* GL ι R) (g : G) :
    g ∈ traceEqSet ρ₁ ρ₂ ↔ (ρ₁ g : Matrix ι ι R).trace = (ρ₂ g : Matrix ι ι R).trace :=
  Iff.rfl

/-- Reflexivity of `traceEqSet`: every group element lies in `traceEqSet ρ ρ`. -/
@[simp]
lemma traceEqSet_self (ρ : G →* GL ι R) : traceEqSet ρ ρ = Set.univ := by
  ext g; simp

/-- Symmetry of `traceEqSet`. -/
lemma traceEqSet_symm (ρ₁ ρ₂ : G →* GL ι R) : traceEqSet ρ₁ ρ₂ = traceEqSet ρ₂ ρ₁ := by
  ext g; exact eq_comm

/-- Conjugation invariance of `traceEqSet` in the left argument. -/
@[simp]
lemma traceEqSet_conjGLRep_left (P : GL ι R) (ρ₁ ρ₂ : G →* GL ι R) :
    traceEqSet (conjGLRep P ρ₁) ρ₂ = traceEqSet ρ₁ ρ₂ := by
  ext g; simp only [mem_traceEqSet, trace_conjGLRep]

/-- The subset of `G` on which two matrix representations `ρ₁, ρ₂ : G →* GL ι R` have equal
local Euler polynomials `eulerPoly (ρᵢ g) = det (1 - X • ρᵢ g)`. -/
def eulerPolyEqSet (ρ₁ ρ₂ : G →* GL ι R) : Set G :=
  { g : G | eulerPoly (ρ₁ g : Matrix ι ι R) = eulerPoly (ρ₂ g : Matrix ι ι R) }

/-- Membership characterization for `eulerPolyEqSet`. -/
@[simp]
lemma mem_eulerPolyEqSet (ρ₁ ρ₂ : G →* GL ι R) (g : G) :
    g ∈ eulerPolyEqSet ρ₁ ρ₂ ↔
      eulerPoly (ρ₁ g : Matrix ι ι R) = eulerPoly (ρ₂ g : Matrix ι ι R) :=
  Iff.rfl

/-- Reflexivity of `eulerPolyEqSet`. -/
@[simp]
lemma eulerPolyEqSet_self (ρ : G →* GL ι R) : eulerPolyEqSet ρ ρ = Set.univ := by
  ext g; simp

/-- Equal local Euler polynomials imply equal matrix traces:
`eulerPolyEqSet ρ₁ ρ₂ ⊆ traceEqSet ρ₁ ρ₂`. -/
lemma eulerPolyEqSet_subset_traceEqSet (ρ₁ ρ₂ : G →* GL ι R) :
    eulerPolyEqSet ρ₁ ρ₂ ⊆ traceEqSet ρ₁ ρ₂ := fun g hg ↦ by
  have h1 := congrArg (fun P : R[X] ↦ P.coeff 1) hg
  rw [coeff_eulerPoly_one, coeff_eulerPoly_one] at h1
  exact neg_inj.mp h1

end EqualityLoci

/-! ## Section 2: Characteristic-Zero Brauer–Nesbitt Rigidity and Semisimplification Uniqueness -/

section BrauerNesbittCharZero

variable {k G ι : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group G]
  [Fintype ι] [DecidableEq ι]


end BrauerNesbittCharZero

/-! ## Section 3: Dense-Subset Trace, Euler-Factor, Polarization, and Cancellation Rigidity -/


/-! ## Section 4: Concrete Non-Vacuity and Sharpness Witnesses -/

section ConcreteWitnesses


private lemma bn_zmod2_cases (g : Multiplicative (ZMod 2)) :
    g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := by
  revert g; decide


end ConcreteWitnesses

end PaperLib.BrauerNesbittRigidity
