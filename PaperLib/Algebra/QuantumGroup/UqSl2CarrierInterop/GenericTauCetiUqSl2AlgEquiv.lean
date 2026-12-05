/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.UqSl2.Generic
public import TauCeti.QuantumGroups.UqSl2.Casimir.Basic
public import TauCeti.QuantumGroups.UqSl2.ClassicalSpecialization

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Carrier Interoperability, Generic Casimir, and Weight-Ladder Bridge for $U_q(\mathfrak{sl}_2)$

This module bridges the complex presentation `TauCeti.UqSl2 q` with the universe-polymorphic
field presentation `QuantumGroup.UqSl2 F q`, develops the generic quantum Casimir element over an
arbitrary field `F`, and constructs the finite-dimensional weight-ladder matrix representations over
`F` together with their `TauCeti` and classical specialization bridges in
`namespace PaperLib.Algebra.UqSl2CarrierInterop`, proved under standard Lean axioms.

## Main definitions

* `PaperLib.Algebra.UqSl2CarrierInterop.tauCetiToGenericUqSl2AlgEquiv`: canonical `ℂ`-algebra
  equivalence `TauCeti.UqSl2 q ≃ₐ[ℂ] QuantumGroup.UqSl2 ℂ q`.
* `PaperLib.Algebra.UqSl2CarrierInterop.generatorEquiv`,
  `PaperLib.Algebra.UqSl2CarrierInterop.freeAlgebraGeneratorEquiv`,
  `PaperLib.Algebra.UqSl2CarrierInterop.algHomEquivTauCetiGeneric`: generator, free-algebra, and
  homomorphism-set equivalences between the two presentations.
* `PaperLib.Algebra.UqSl2CarrierInterop.genericQuantumCasimir`: the quantum Casimir element in
  `QuantumGroup.UqSl2 F q` over an arbitrary field `F`.
* `PaperLib.Algebra.UqSl2CarrierInterop.ladderMatrixKInv`,
  `PaperLib.Algebra.UqSl2CarrierInterop.ladderMatrixRepGenericAlgHom`: the integral Laurent matrix
  of `K⁻¹` and the `(m + 1)`-dimensional weight-ladder matrix representation of
  `QuantumGroup.UqSl2 F q` for `q - q⁻¹ ≠ 0`.

## Main results

* `PaperLib.Algebra.UqSl2CarrierInterop.tauCetiRel_iff_genericRel`,
  `PaperLib.Algebra.UqSl2CarrierInterop.tauCetiToGenericUqSl2AlgEquiv_mkAlgHom`,
  `PaperLib.Algebra.UqSl2CarrierInterop.tauCetiToGenericUqSl2AlgEquiv_comul`,
  `PaperLib.Algebra.UqSl2CarrierInterop.tauCetiToGenericUqSl2AlgEquiv_counit`,
  `PaperLib.Algebra.UqSl2CarrierInterop.tauCetiToGenericUqSl2AlgEquiv_antipode`: presentation and
  Hopf-algebra transport across `tauCetiToGenericUqSl2AlgEquiv`.
* `PaperLib.Algebra.UqSl2CarrierInterop.commute_genericQuantumCasimir`,
  `PaperLib.Algebra.UqSl2CarrierInterop.genericQuantumCasimir_mem_center`,
  `PaperLib.Algebra.UqSl2CarrierInterop.ringMap_genericQuantumCasimir`,
  `PaperLib.Algebra.UqSl2CarrierInterop.quantumCasimir_central_transport`: centrality, base-change
  naturality, and central transport of `genericQuantumCasimir`.
* `PaperLib.Algebra.UqSl2CarrierInterop.ladderMatrixRepGenericAlgHom_casimir`,
  `PaperLib.Algebra.UqSl2CarrierInterop.trace_ladderMatrixRepGenericAlgHom_k`,
  `PaperLib.Algebra.UqSl2CarrierInterop.ladderMatrixRep_ringMap`,
  `PaperLib.Algebra.UqSl2CarrierInterop.toMatrix_tauCetiLadderModule_eq_ladderMatrixRep`,
  `PaperLib.Algebra.UqSl2CarrierInterop.ladderMatrixRep_one_intertwines_stdRepTypeI`,
  `PaperLib.Algebra.UqSl2CarrierInterop.classicalSpecialization_ladderMatrix_bridge`: scalar Casimir
  eigenvalue, generator traces, base-change naturality, complex ladder-module agreement, `m = 1`
  Type I intertwiner, and `v = 1` classical specialization bridge.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer-Verlag, New York, 1995,
  doi:10.1007/978-1-4612-0783-2.
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, American
  Mathematical Society, Providence, RI, 1995, doi:10.1090/gsm/006.
-/

public section

open scoped TensorProduct
open LaurentPolynomial

universe u v

namespace PaperLib.Algebra.UqSl2CarrierInterop

/-! ### 1. Complex algebra equivalence between `TauCeti.UqSl2` and `QuantumGroup.UqSl2` -/

section AlgEquivBridge

/-- Canonical `ℂ`-algebra equivalence `TauCeti.UqSl2 q ≃ₐ[ℂ] QuantumGroup.UqSl2 ℂ q`
for any `q : ℂ`. -/
noncomputable def tauCetiToGenericUqSl2AlgEquiv (q : ℂ) :
    TauCeti.UqSl2 q ≃ₐ[ℂ] QuantumGroup.UqSl2 ℂ q :=
  (QuantumGroup.UqSl2.equivTauCeti q).symm

/-- Definitional formula for `tauCetiToGenericUqSl2AlgEquiv`. -/
theorem tauCetiToGenericUqSl2AlgEquiv_def (q : ℂ) :
    tauCetiToGenericUqSl2AlgEquiv q = (QuantumGroup.UqSl2.equivTauCeti q).symm := (rfl)

/-- `tauCetiToGenericUqSl2AlgEquiv q` sends `TauCeti.UqSl2.e q` to `QuantumGroup.UqSl2.e q`. -/
@[simp] theorem tauCetiToGenericUqSl2AlgEquiv_e (q : ℂ) :
    tauCetiToGenericUqSl2AlgEquiv q (TauCeti.UqSl2.e q) = QuantumGroup.UqSl2.e q :=
  QuantumGroup.UqSl2.equivTauCeti_symm_e q

/-- `tauCetiToGenericUqSl2AlgEquiv q` sends `TauCeti.UqSl2.f q` to `QuantumGroup.UqSl2.f q`. -/
@[simp] theorem tauCetiToGenericUqSl2AlgEquiv_f (q : ℂ) :
    tauCetiToGenericUqSl2AlgEquiv q (TauCeti.UqSl2.f q) = QuantumGroup.UqSl2.f q :=
  QuantumGroup.UqSl2.equivTauCeti_symm_f q

/-- `tauCetiToGenericUqSl2AlgEquiv q` sends `TauCeti.UqSl2.k q` to `QuantumGroup.UqSl2.k q`. -/
@[simp] theorem tauCetiToGenericUqSl2AlgEquiv_k (q : ℂ) :
    tauCetiToGenericUqSl2AlgEquiv q (TauCeti.UqSl2.k q) = QuantumGroup.UqSl2.k q :=
  QuantumGroup.UqSl2.equivTauCeti_symm_k q

/-- `tauCetiToGenericUqSl2AlgEquiv q` sends `TauCeti.UqSl2.kInv q` to
`QuantumGroup.UqSl2.kInv q`. -/
@[simp] theorem tauCetiToGenericUqSl2AlgEquiv_kInv (q : ℂ) :
    tauCetiToGenericUqSl2AlgEquiv q (TauCeti.UqSl2.kInv q) = QuantumGroup.UqSl2.kInv q :=
  QuantumGroup.UqSl2.equivTauCeti_symm_kInv q

/-- `(tauCetiToGenericUqSl2AlgEquiv q).symm` sends `QuantumGroup.UqSl2.e q` to
`TauCeti.UqSl2.e q`. -/
@[simp] theorem tauCetiToGenericUqSl2AlgEquiv_symm_e (q : ℂ) :
    (tauCetiToGenericUqSl2AlgEquiv q).symm (QuantumGroup.UqSl2.e q) = TauCeti.UqSl2.e q :=
  QuantumGroup.UqSl2.equivTauCeti_e q

/-- `(tauCetiToGenericUqSl2AlgEquiv q).symm` sends `QuantumGroup.UqSl2.f q` to
`TauCeti.UqSl2.f q`. -/
@[simp] theorem tauCetiToGenericUqSl2AlgEquiv_symm_f (q : ℂ) :
    (tauCetiToGenericUqSl2AlgEquiv q).symm (QuantumGroup.UqSl2.f q) = TauCeti.UqSl2.f q :=
  QuantumGroup.UqSl2.equivTauCeti_f q

/-- `(tauCetiToGenericUqSl2AlgEquiv q).symm` sends `QuantumGroup.UqSl2.k q` to
`TauCeti.UqSl2.k q`. -/
@[simp] theorem tauCetiToGenericUqSl2AlgEquiv_symm_k (q : ℂ) :
    (tauCetiToGenericUqSl2AlgEquiv q).symm (QuantumGroup.UqSl2.k q) = TauCeti.UqSl2.k q :=
  QuantumGroup.UqSl2.equivTauCeti_k q

/-- `(tauCetiToGenericUqSl2AlgEquiv q).symm` sends `QuantumGroup.UqSl2.kInv q` to
`TauCeti.UqSl2.kInv q`. -/
@[simp] theorem tauCetiToGenericUqSl2AlgEquiv_symm_kInv (q : ℂ) :
    (tauCetiToGenericUqSl2AlgEquiv q).symm (QuantumGroup.UqSl2.kInv q) = TauCeti.UqSl2.kInv q :=
  QuantumGroup.UqSl2.equivTauCeti_kInv q

/-- Bundled generator transport equations for `tauCetiToGenericUqSl2AlgEquiv q`. -/
theorem tauCetiToGeneric_generator_simp (q : ℂ) :
    tauCetiToGenericUqSl2AlgEquiv q (TauCeti.UqSl2.e q) = QuantumGroup.UqSl2.e q ∧
      tauCetiToGenericUqSl2AlgEquiv q (TauCeti.UqSl2.f q) = QuantumGroup.UqSl2.f q ∧
      tauCetiToGenericUqSl2AlgEquiv q (TauCeti.UqSl2.k q) = QuantumGroup.UqSl2.k q ∧
      tauCetiToGenericUqSl2AlgEquiv q (TauCeti.UqSl2.kInv q) = QuantumGroup.UqSl2.kInv q :=
  ⟨tauCetiToGenericUqSl2AlgEquiv_e q, tauCetiToGenericUqSl2AlgEquiv_f q,
    tauCetiToGenericUqSl2AlgEquiv_k q, tauCetiToGenericUqSl2AlgEquiv_kInv q⟩

/-- Bijection between `TauCeti.UqSl2.Generator` and `QuantumGroup.UqSl2.Generator`. -/
def generatorEquiv : TauCeti.UqSl2.Generator ≃ QuantumGroup.UqSl2.Generator where
  toFun
    | .e => .e
    | .f => .f
    | .k => .k
    | .kInv => .kInv
  invFun
    | .e => .e
    | .f => .f
    | .k => .k
    | .kInv => .kInv
  left_inv g := by cases g <;> rfl
  right_inv g := by cases g <;> rfl

/-- `generatorEquiv` sends `.e` to `.e`. -/
@[simp] theorem generatorEquiv_e : generatorEquiv .e = QuantumGroup.UqSl2.Generator.e := (rfl)

/-- `generatorEquiv` sends `.f` to `.f`. -/
@[simp] theorem generatorEquiv_f : generatorEquiv .f = QuantumGroup.UqSl2.Generator.f := (rfl)

/-- `generatorEquiv` sends `.k` to `.k`. -/
@[simp] theorem generatorEquiv_k : generatorEquiv .k = QuantumGroup.UqSl2.Generator.k := (rfl)

/-- `generatorEquiv` sends `.kInv` to `.kInv`. -/
@[simp] theorem generatorEquiv_kInv :
    generatorEquiv .kInv = QuantumGroup.UqSl2.Generator.kInv := (rfl)

/-- `generatorEquiv.symm` sends `.e` to `.e`. -/
@[simp] theorem generatorEquiv_symm_e :
    generatorEquiv.symm .e = TauCeti.UqSl2.Generator.e := (rfl)

/-- `generatorEquiv.symm` sends `.f` to `.f`. -/
@[simp] theorem generatorEquiv_symm_f :
    generatorEquiv.symm .f = TauCeti.UqSl2.Generator.f := (rfl)

/-- `generatorEquiv.symm` sends `.k` to `.k`. -/
@[simp] theorem generatorEquiv_symm_k :
    generatorEquiv.symm .k = TauCeti.UqSl2.Generator.k := (rfl)

/-- `generatorEquiv.symm` sends `.kInv` to `.kInv`. -/
@[simp] theorem generatorEquiv_symm_kInv :
    generatorEquiv.symm .kInv = TauCeti.UqSl2.Generator.kInv := (rfl)

/-- `tauCetiToGenericUqSl2AlgEquiv q` maps each `TauCeti.UqSl2.generator q g` to
`QuantumGroup.UqSl2.generator q (generatorEquiv g)`. -/
theorem tauCetiToGenericUqSl2AlgEquiv_generator (q : ℂ) (g : TauCeti.UqSl2.Generator) :
    tauCetiToGenericUqSl2AlgEquiv q (TauCeti.UqSl2.generator q g) =
      QuantumGroup.UqSl2.generator q (generatorEquiv g) := by
  cases g
  · rw [generatorEquiv_e, ← QuantumGroup.UqSl2.e_def]
    exact tauCetiToGenericUqSl2AlgEquiv_e q
  · rw [generatorEquiv_f, ← QuantumGroup.UqSl2.f_def]
    exact tauCetiToGenericUqSl2AlgEquiv_f q
  · rw [generatorEquiv_k, ← QuantumGroup.UqSl2.k_def]
    exact tauCetiToGenericUqSl2AlgEquiv_k q
  · rw [generatorEquiv_kInv, ← QuantumGroup.UqSl2.kInv_def]
    exact tauCetiToGenericUqSl2AlgEquiv_kInv q

/-- `(tauCetiToGenericUqSl2AlgEquiv q).symm` maps each `QuantumGroup.UqSl2.generator q g` to
`TauCeti.UqSl2.generator q (generatorEquiv.symm g)`. -/
@[simp] theorem tauCetiToGenericUqSl2AlgEquiv_symm_generator (q : ℂ)
    (g : QuantumGroup.UqSl2.Generator) :
    (tauCetiToGenericUqSl2AlgEquiv q).symm (QuantumGroup.UqSl2.generator q g) =
      TauCeti.UqSl2.generator q (generatorEquiv.symm g) := by
  cases g
  · rw [generatorEquiv_symm_e, ← QuantumGroup.UqSl2.e_def]
    exact tauCetiToGenericUqSl2AlgEquiv_symm_e q
  · rw [generatorEquiv_symm_f, ← QuantumGroup.UqSl2.f_def]
    exact tauCetiToGenericUqSl2AlgEquiv_symm_f q
  · rw [generatorEquiv_symm_k, ← QuantumGroup.UqSl2.k_def]
    exact tauCetiToGenericUqSl2AlgEquiv_symm_k q
  · rw [generatorEquiv_symm_kInv, ← QuantumGroup.UqSl2.kInv_def]
    exact tauCetiToGenericUqSl2AlgEquiv_symm_kInv q

/-- Canonical `ℂ`-algebra equivalence between the free `ℂ`-algebras on `TauCeti.UqSl2.Generator`
and `QuantumGroup.UqSl2.Generator`. -/
noncomputable def freeAlgebraGeneratorEquiv :
    FreeAlgebra ℂ TauCeti.UqSl2.Generator ≃ₐ[ℂ] FreeAlgebra ℂ QuantumGroup.UqSl2.Generator :=
  AlgEquiv.ofAlgHom
    (FreeAlgebra.lift ℂ fun g ↦ FreeAlgebra.ι ℂ (generatorEquiv g))
    (FreeAlgebra.lift ℂ fun g ↦ FreeAlgebra.ι ℂ (generatorEquiv.symm g))
    (by apply FreeAlgebra.hom_ext; funext g; simp)
    (by apply FreeAlgebra.hom_ext; funext g; simp)

/-- `freeAlgebraGeneratorEquiv` maps `FreeAlgebra.ι ℂ g` to `FreeAlgebra.ι ℂ (generatorEquiv g)`. -/
@[simp] theorem freeAlgebraGeneratorEquiv_iota (g : TauCeti.UqSl2.Generator) :
    freeAlgebraGeneratorEquiv (FreeAlgebra.ι ℂ g) = FreeAlgebra.ι ℂ (generatorEquiv g) :=
  FreeAlgebra.lift_ι_apply _ g

/-- `freeAlgebraGeneratorEquiv.symm` maps `FreeAlgebra.ι ℂ g` to
`FreeAlgebra.ι ℂ (generatorEquiv.symm g)`. -/
@[simp] theorem freeAlgebraGeneratorEquiv_symm_iota (g : QuantumGroup.UqSl2.Generator) :
    freeAlgebraGeneratorEquiv.symm (FreeAlgebra.ι ℂ g) =
      FreeAlgebra.ι ℂ (generatorEquiv.symm g) :=
  FreeAlgebra.lift_ι_apply _ g

/-- `freeAlgebraGeneratorEquiv` transports the defining relation `TauCeti.UqSl2.Rel q` bijectively
to `QuantumGroup.UqSl2.Rel q`. -/
theorem tauCetiRel_iff_genericRel (q : ℂ) (a b : FreeAlgebra ℂ TauCeti.UqSl2.Generator) :
    TauCeti.UqSl2.Rel q a b ↔
      QuantumGroup.UqSl2.Rel q (freeAlgebraGeneratorEquiv a) (freeAlgebraGeneratorEquiv b) := by
  constructor
  · rintro (h | h | h | h | h)
    · simpa only [map_mul, map_one, freeAlgebraGeneratorEquiv_iota, generatorEquiv_k,
        generatorEquiv_kInv] using QuantumGroup.UqSl2.Rel.k_mul_kInv (q := q)
    · simpa only [map_mul, map_one, freeAlgebraGeneratorEquiv_iota, generatorEquiv_kInv,
        generatorEquiv_k] using QuantumGroup.UqSl2.Rel.kInv_mul_k (q := q)
    · simpa only [map_mul, map_smul, freeAlgebraGeneratorEquiv_iota, generatorEquiv_k,
        generatorEquiv_e] using QuantumGroup.UqSl2.Rel.k_mul_e (q := q)
    · simpa only [map_mul, map_smul, freeAlgebraGeneratorEquiv_iota, generatorEquiv_k,
        generatorEquiv_f] using QuantumGroup.UqSl2.Rel.k_mul_f (q := q)
    · simpa only [map_sub, map_mul, map_smul, freeAlgebraGeneratorEquiv_iota, generatorEquiv_e,
        generatorEquiv_f, generatorEquiv_k, generatorEquiv_kInv] using
        QuantumGroup.UqSl2.Rel.e_mul_f_sub_f_mul_e (q := q)
  · intro h
    obtain ⟨a', rfl⟩ := freeAlgebraGeneratorEquiv.symm.surjective a
    obtain ⟨b', rfl⟩ := freeAlgebraGeneratorEquiv.symm.surjective b
    simp only [AlgEquiv.apply_symm_apply] at h ⊢
    rcases h with (h | h | h | h | h)
    · simpa only [map_mul, map_one, freeAlgebraGeneratorEquiv_symm_iota, generatorEquiv_symm_k,
        generatorEquiv_symm_kInv] using TauCeti.UqSl2.Rel.k_mul_kInv (q := q)
    · simpa only [map_mul, map_one, freeAlgebraGeneratorEquiv_symm_iota, generatorEquiv_symm_kInv,
        generatorEquiv_symm_k] using TauCeti.UqSl2.Rel.kInv_mul_k (q := q)
    · simpa only [map_mul, map_smul, freeAlgebraGeneratorEquiv_symm_iota, generatorEquiv_symm_k,
        generatorEquiv_symm_e] using TauCeti.UqSl2.Rel.k_mul_e (q := q)
    · simpa only [map_mul, map_smul, freeAlgebraGeneratorEquiv_symm_iota, generatorEquiv_symm_k,
        generatorEquiv_symm_f] using TauCeti.UqSl2.Rel.k_mul_f (q := q)
    · simpa only [map_sub, map_mul, map_smul, freeAlgebraGeneratorEquiv_symm_iota,
        generatorEquiv_symm_e, generatorEquiv_symm_f, generatorEquiv_symm_k,
        generatorEquiv_symm_kInv] using TauCeti.UqSl2.Rel.e_mul_f_sub_f_mul_e (q := q)

/-- `tauCetiToGenericUqSl2AlgEquiv q` intertwines the quotient maps `TauCeti.UqSl2.mkAlgHom q` and
`QuantumGroup.UqSl2.mkAlgHom q` along `freeAlgebraGeneratorEquiv`. -/
theorem tauCetiToGenericUqSl2AlgEquiv_mkAlgHom (q : ℂ)
    (a : FreeAlgebra ℂ TauCeti.UqSl2.Generator) :
    tauCetiToGenericUqSl2AlgEquiv q (TauCeti.UqSl2.mkAlgHom q a) =
      QuantumGroup.UqSl2.mkAlgHom q (freeAlgebraGeneratorEquiv a) := by
  have h : (tauCetiToGenericUqSl2AlgEquiv q).toAlgHom.comp (TauCeti.UqSl2.mkAlgHom q) =
      (QuantumGroup.UqSl2.mkAlgHom q).comp freeAlgebraGeneratorEquiv.toAlgHom := by
    apply FreeAlgebra.hom_ext
    funext g
    simp [tauCetiToGenericUqSl2AlgEquiv_generator]
  exact DFunLike.congr_fun h a

/-- `tauCetiToGenericUqSl2AlgEquiv q` maps `TauCeti.UqSl2.kUnit q` to
`QuantumGroup.UqSl2.kUnit q` under `Units.map`. -/
theorem unitsMap_tauCetiToGenericUqSl2AlgEquiv_kUnit (q : ℂ) :
    Units.map (tauCetiToGenericUqSl2AlgEquiv q : TauCeti.UqSl2 q →* QuantumGroup.UqSl2 ℂ q)
      (TauCeti.UqSl2.kUnit q) = QuantumGroup.UqSl2.kUnit q := by
  ext
  rw [Units.coe_map, MonoidHom.coe_ofClass, TauCeti.UqSl2.val_kUnit, QuantumGroup.UqSl2.kUnit_val]
  exact tauCetiToGenericUqSl2AlgEquiv_k q

/-- `tauCetiToGenericUqSl2AlgEquiv q` intertwines integer powers of `kUnit q`. -/
@[simp] theorem tauCetiToGenericUqSl2AlgEquiv_kUnit_zpow (q : ℂ) (n : ℤ) :
    tauCetiToGenericUqSl2AlgEquiv q (((TauCeti.UqSl2.kUnit q ^ n : (TauCeti.UqSl2 q)ˣ) :
      TauCeti.UqSl2 q)) =
      (((QuantumGroup.UqSl2.kUnit q ^ n : (QuantumGroup.UqSl2 ℂ q)ˣ) : QuantumGroup.UqSl2 ℂ q))
        := by
  have h := congrArg (fun u : (QuantumGroup.UqSl2 ℂ q)ˣ ↦ ((u ^ n : (QuantumGroup.UqSl2 ℂ q)ˣ) :
      QuantumGroup.UqSl2 ℂ q)) (unitsMap_tauCetiToGenericUqSl2AlgEquiv_kUnit q)
  rw [← map_zpow (Units.map (tauCetiToGenericUqSl2AlgEquiv q :
      TauCeti.UqSl2 q →* QuantumGroup.UqSl2 ℂ q)) (TauCeti.UqSl2.kUnit q) n,
    Units.coe_map, MonoidHom.coe_ofClass] at h
  exact h

/-- `tauCetiToGenericUqSl2AlgEquiv q` intertwines the unconditional counit with
`TauCeti.UqSl2.counit q`. -/
theorem tauCetiToGenericUqSl2AlgEquiv_counit_eq (q : ℂ) (x : TauCeti.UqSl2 q) :
    QuantumGroup.UqSl2.counit q (tauCetiToGenericUqSl2AlgEquiv q x) =
      TauCeti.UqSl2.counit q x := by
  have h := QuantumGroup.UqSl2.equivTauCeti_counit_eq q (tauCetiToGenericUqSl2AlgEquiv q x)
  rw [tauCetiToGenericUqSl2AlgEquiv_def, AlgEquiv.apply_symm_apply] at h
  exact h.symm

/-- `tauCetiToGenericUqSl2AlgEquiv q` intertwines comultiplication when `[Fact (q ≠ 0)]`. -/
theorem tauCetiToGenericUqSl2AlgEquiv_comul (q : ℂ) [Fact (q ≠ 0)] (x : TauCeti.UqSl2 q) :
    Coalgebra.comul (R := ℂ) (tauCetiToGenericUqSl2AlgEquiv q x) =
      Algebra.TensorProduct.map (tauCetiToGenericUqSl2AlgEquiv q).toAlgHom
        (tauCetiToGenericUqSl2AlgEquiv q).toAlgHom (Coalgebra.comul (R := ℂ) x) := by
  have h : (Bialgebra.comulAlgHom ℂ (QuantumGroup.UqSl2 ℂ q)).comp
      (tauCetiToGenericUqSl2AlgEquiv q).toAlgHom =
      (Algebra.TensorProduct.map (tauCetiToGenericUqSl2AlgEquiv q).toAlgHom
        (tauCetiToGenericUqSl2AlgEquiv q).toAlgHom).comp
        (Bialgebra.comulAlgHom ℂ (TauCeti.UqSl2 q)) := by
    apply TauCeti.UqSl2.hom_ext
    · change Coalgebra.comul (R := ℂ) (tauCetiToGenericUqSl2AlgEquiv q (TauCeti.UqSl2.e q)) =
        Algebra.TensorProduct.map (tauCetiToGenericUqSl2AlgEquiv q).toAlgHom
          (tauCetiToGenericUqSl2AlgEquiv q).toAlgHom
          (Coalgebra.comul (R := ℂ) (TauCeti.UqSl2.e q))
      rw [tauCetiToGenericUqSl2AlgEquiv_e, QuantumGroup.UqSl2.comul_e, TauCeti.UqSl2.comul_e,
        map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one]
      congr 1 <;> congr 1
      · exact (tauCetiToGenericUqSl2AlgEquiv_e q).symm
      · exact (tauCetiToGenericUqSl2AlgEquiv_k q).symm
      · exact (tauCetiToGenericUqSl2AlgEquiv_e q).symm
    · change Coalgebra.comul (R := ℂ) (tauCetiToGenericUqSl2AlgEquiv q (TauCeti.UqSl2.f q)) =
        Algebra.TensorProduct.map (tauCetiToGenericUqSl2AlgEquiv q).toAlgHom
          (tauCetiToGenericUqSl2AlgEquiv q).toAlgHom
          (Coalgebra.comul (R := ℂ) (TauCeti.UqSl2.f q))
      rw [tauCetiToGenericUqSl2AlgEquiv_f, QuantumGroup.UqSl2.comul_f, TauCeti.UqSl2.comul_f,
        map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one]
      congr 1 <;> congr 1
      · exact (tauCetiToGenericUqSl2AlgEquiv_f q).symm
      · exact (tauCetiToGenericUqSl2AlgEquiv_kInv q).symm
      · exact (tauCetiToGenericUqSl2AlgEquiv_f q).symm
    · change Coalgebra.comul (R := ℂ) (tauCetiToGenericUqSl2AlgEquiv q (TauCeti.UqSl2.k q)) =
        Algebra.TensorProduct.map (tauCetiToGenericUqSl2AlgEquiv q).toAlgHom
          (tauCetiToGenericUqSl2AlgEquiv q).toAlgHom
          (Coalgebra.comul (R := ℂ) (TauCeti.UqSl2.k q))
      rw [tauCetiToGenericUqSl2AlgEquiv_k, QuantumGroup.UqSl2.comul_k, TauCeti.UqSl2.comul_k,
        Algebra.TensorProduct.map_tmul]
      congr 1 <;> exact (tauCetiToGenericUqSl2AlgEquiv_k q).symm
  exact DFunLike.congr_fun h x

/-- `tauCetiToGenericUqSl2AlgEquiv q` intertwines the coalgebra counit when `[Fact (q ≠ 0)]`. -/
theorem tauCetiToGenericUqSl2AlgEquiv_counit (q : ℂ) [Fact (q ≠ 0)] (x : TauCeti.UqSl2 q) :
    Coalgebra.counit (R := ℂ) (tauCetiToGenericUqSl2AlgEquiv q x) =
      Coalgebra.counit (R := ℂ) x := by
  simpa only [QuantumGroup.UqSl2.counit_apply, TauCeti.UqSl2.counit_apply] using
    tauCetiToGenericUqSl2AlgEquiv_counit_eq q x

/-- `tauCetiToGenericUqSl2AlgEquiv q` intertwines the Hopf algebra antipode when
`[Fact (q ≠ 0)]`. -/
theorem tauCetiToGenericUqSl2AlgEquiv_antipode (q : ℂ) [Fact (q ≠ 0)] (x : TauCeti.UqSl2 q) :
    HopfAlgebra.antipode ℂ (tauCetiToGenericUqSl2AlgEquiv q x) =
      tauCetiToGenericUqSl2AlgEquiv q (HopfAlgebra.antipode ℂ x) := by
  have h : (QuantumGroup.UqSl2.antipodeOp q).comp
      (tauCetiToGenericUqSl2AlgEquiv q).toAlgHom =
      ((tauCetiToGenericUqSl2AlgEquiv q).toAlgHom.op).comp (TauCeti.UqSl2.antipodeOp q) := by
    apply TauCeti.UqSl2.hom_ext
    · change MulOpposite.op (HopfAlgebra.antipode ℂ
          (tauCetiToGenericUqSl2AlgEquiv q (TauCeti.UqSl2.e q))) =
        MulOpposite.op (tauCetiToGenericUqSl2AlgEquiv q
          (HopfAlgebra.antipode ℂ (TauCeti.UqSl2.e q)))
      rw [tauCetiToGenericUqSl2AlgEquiv_e, QuantumGroup.UqSl2.antipode_e,
        TauCeti.UqSl2.antipode_e, map_neg, map_mul, tauCetiToGenericUqSl2AlgEquiv_kInv,
        tauCetiToGenericUqSl2AlgEquiv_e]
    · change MulOpposite.op (HopfAlgebra.antipode ℂ
          (tauCetiToGenericUqSl2AlgEquiv q (TauCeti.UqSl2.f q))) =
        MulOpposite.op (tauCetiToGenericUqSl2AlgEquiv q
          (HopfAlgebra.antipode ℂ (TauCeti.UqSl2.f q)))
      rw [tauCetiToGenericUqSl2AlgEquiv_f, QuantumGroup.UqSl2.antipode_f,
        TauCeti.UqSl2.antipode_f, map_neg, map_mul, tauCetiToGenericUqSl2AlgEquiv_f,
        tauCetiToGenericUqSl2AlgEquiv_k]
    · change MulOpposite.op (HopfAlgebra.antipode ℂ
          (tauCetiToGenericUqSl2AlgEquiv q (TauCeti.UqSl2.k q))) =
        MulOpposite.op (tauCetiToGenericUqSl2AlgEquiv q
          (HopfAlgebra.antipode ℂ (TauCeti.UqSl2.k q)))
      rw [tauCetiToGenericUqSl2AlgEquiv_k, QuantumGroup.UqSl2.antipode_k,
        TauCeti.UqSl2.antipode_k, tauCetiToGenericUqSl2AlgEquiv_kInv]
  exact MulOpposite.op_injective (DFunLike.congr_fun h x)

/-- Equivalence between `ℂ`-algebra homomorphisms out of `TauCeti.UqSl2 q` and out of
`QuantumGroup.UqSl2 ℂ q`. -/
noncomputable def algHomEquivTauCetiGeneric (q : ℂ) (A : Type v) [Ring A] [Algebra ℂ A] :
    (TauCeti.UqSl2 q →ₐ[ℂ] A) ≃ (QuantumGroup.UqSl2 ℂ q →ₐ[ℂ] A) where
  toFun φ := φ.comp (tauCetiToGenericUqSl2AlgEquiv q).symm.toAlgHom
  invFun ψ := ψ.comp (tauCetiToGenericUqSl2AlgEquiv q).toAlgHom
  left_inv φ := by apply AlgHom.ext; intro x; simp
  right_inv ψ := by apply AlgHom.ext; intro x; simp

/-- Forward evaluation of `algHomEquivTauCetiGeneric`. -/
@[simp] theorem algHomEquivTauCetiGeneric_apply (q : ℂ) {A : Type v} [Ring A] [Algebra ℂ A]
    (φ : TauCeti.UqSl2 q →ₐ[ℂ] A) (x : QuantumGroup.UqSl2 ℂ q) :
    algHomEquivTauCetiGeneric q A φ x = φ ((tauCetiToGenericUqSl2AlgEquiv q).symm x) := (rfl)

/-- Inverse evaluation of `algHomEquivTauCetiGeneric`. -/
@[simp] theorem algHomEquivTauCetiGeneric_symm_apply (q : ℂ) {A : Type v} [Ring A] [Algebra ℂ A]
    (ψ : QuantumGroup.UqSl2 ℂ q →ₐ[ℂ] A) (x : TauCeti.UqSl2 q) :
    (algHomEquivTauCetiGeneric q A).symm ψ x = ψ (tauCetiToGenericUqSl2AlgEquiv q x) := (rfl)

end AlgEquivBridge

/-! ### 2. Generic quantum Casimir element over arbitrary fields -/

section GenericCasimir

variable {F : Type u} [Field F] (q : F)

/-- The quantum Casimir element `F E + (q - q⁻¹)⁻² • (q • K + q⁻¹ • K⁻¹)` in
`QuantumGroup.UqSl2 F q` over an arbitrary field `F`. -/
def genericQuantumCasimir : QuantumGroup.UqSl2 F q :=
  QuantumGroup.UqSl2.f q * QuantumGroup.UqSl2.e q +
    ((q - q⁻¹) ^ 2)⁻¹ • (q • QuantumGroup.UqSl2.k q + q⁻¹ • QuantumGroup.UqSl2.kInv q)

/-- Definitional formula for `genericQuantumCasimir`. -/
theorem genericQuantumCasimir_def :
    genericQuantumCasimir q =
      QuantumGroup.UqSl2.f q * QuantumGroup.UqSl2.e q +
        ((q - q⁻¹) ^ 2)⁻¹ • (q • QuantumGroup.UqSl2.k q + q⁻¹ • QuantumGroup.UqSl2.kInv q) := (rfl)

/-- Normal-ordered form of the generic quantum Casimir element:
`Ω = E F + (q - q⁻¹)⁻² • (q⁻¹ • K + q • K⁻¹)`. -/
theorem genericQuantumCasimir_eq_e_mul_f :
    genericQuantumCasimir q =
      QuantumGroup.UqSl2.e q * QuantumGroup.UqSl2.f q +
        ((q - q⁻¹) ^ 2)⁻¹ • (q⁻¹ • QuantumGroup.UqSl2.k q + q • QuantumGroup.UqSl2.kInv q) := by
  rw [genericQuantumCasimir_def,
    eq_add_of_sub_eq' (QuantumGroup.UqSl2.e_mul_f_sub_f_mul_e (q := q))]
  match_scalars
  · rfl
  all_goals
    rcases eq_or_ne (q - q⁻¹) 0 with hd | _
    · simp [hd]
    · field_simp
      ring

/-- At `q = 0`, the generic quantum Casimir element vanishes. -/
@[simp] theorem genericQuantumCasimir_zero :
    genericQuantumCasimir (0 : F) = 0 := by
  simp [genericQuantumCasimir_def]

private theorem commute_k_genericQuantumCasimir :
    Commute (QuantumGroup.UqSl2.k q) (genericQuantumCasimir q) := by
  have hfe : Commute (QuantumGroup.UqSl2.k q)
      (QuantumGroup.UqSl2.f q * QuantumGroup.UqSl2.e q) := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · rw [Commute, SemiconjBy, ← mul_assoc]
      simp only [QuantumGroup.UqSl2.k_mul_f, QuantumGroup.UqSl2.k_mul_e, smul_mul_assoc,
        mul_smul_comm, smul_smul, mul_assoc]
      match_scalars
      field_simp
  have hkInv : Commute (QuantumGroup.UqSl2.k q) (QuantumGroup.UqSl2.kInv q) := by
    rw [Commute, SemiconjBy, QuantumGroup.UqSl2.k_mul_kInv, QuantumGroup.UqSl2.kInv_mul_k]
  rw [genericQuantumCasimir_def]
  exact hfe.add_right (((Commute.refl _).smul_right q).add_right
    (hkInv.smul_right q⁻¹) |>.smul_right _)

private theorem commute_e_genericQuantumCasimir :
    Commute (QuantumGroup.UqSl2.e q) (genericQuantumCasimir q) := by
  rw [Commute, SemiconjBy, genericQuantumCasimir_def, mul_add, add_mul, ← mul_assoc,
    eq_add_of_sub_eq' (QuantumGroup.UqSl2.e_mul_f_sub_f_mul_e (q := q))]
  simp only [add_mul, sub_mul, smul_mul_assoc, mul_add, mul_smul_comm, mul_assoc,
    QuantumGroup.UqSl2.k_mul_e, QuantumGroup.UqSl2.kInv_mul_e]
  match_scalars
  · rfl
  all_goals
    rcases eq_or_ne (q - q⁻¹) 0 with hd | hd
    · simp [hd]
    · have hq : q ≠ 0 := by rintro rfl; simp at hd
      field_simp
      ring

private theorem commute_f_genericQuantumCasimir :
    Commute (QuantumGroup.UqSl2.f q) (genericQuantumCasimir q) := by
  have hfe : QuantumGroup.UqSl2.f q * QuantumGroup.UqSl2.e q =
      QuantumGroup.UqSl2.e q * QuantumGroup.UqSl2.f q -
        (q - q⁻¹)⁻¹ • (QuantumGroup.UqSl2.k q - QuantumGroup.UqSl2.kInv q) := by
    rw [← QuantumGroup.UqSl2.e_mul_f_sub_f_mul_e]
    abel
  rw [Commute, SemiconjBy, genericQuantumCasimir_eq_e_mul_f, mul_add, add_mul, ← mul_assoc, hfe]
  simp only [add_mul, sub_mul, smul_mul_assoc, mul_add, mul_smul_comm, mul_assoc,
    QuantumGroup.UqSl2.k_mul_f, QuantumGroup.UqSl2.kInv_mul_f]
  match_scalars
  · rfl
  all_goals
    rcases eq_or_ne (q - q⁻¹) 0 with hd | hd
    · simp [hd]
    · have hq : q ≠ 0 := by rintro rfl; simp at hd
      field_simp
      ring

/-- Every element of `QuantumGroup.UqSl2 F q` commutes with `genericQuantumCasimir q`,
unconditionally for all `q : F`. -/
theorem commute_genericQuantumCasimir (a : QuantumGroup.UqSl2 F q) :
    Commute a (genericQuantumCasimir q) :=
  QuantumGroup.UqSl2.commute_of_commute_generators
    (commute_e_genericQuantumCasimir q) (commute_f_genericQuantumCasimir q)
    (commute_k_genericQuantumCasimir q) a

/-- `genericQuantumCasimir q` lies in the center of `QuantumGroup.UqSl2 F q`. -/
theorem genericQuantumCasimir_mem_center :
    genericQuantumCasimir q ∈ Subalgebra.center F (QuantumGroup.UqSl2 F q) :=
  Subalgebra.mem_center_iff.mpr fun a ↦ (commute_genericQuantumCasimir q a).eq

/-- Base change along a field homomorphism `φ : F →+* L` maps `genericQuantumCasimir q` to
`genericQuantumCasimir (φ q)`. -/
@[simp] theorem ringMap_genericQuantumCasimir {L : Type v} [Field L] (φ : F →+* L) (q : F) :
    QuantumGroup.UqSl2.ringMap φ (genericQuantumCasimir q) = genericQuantumCasimir (φ q) := by
  simp only [genericQuantumCasimir_def, map_add, map_mul, Algebra.smul_def,
    QuantumGroup.UqSl2.ringMap_algebraMap, QuantumGroup.UqSl2.ringMap_f,
    QuantumGroup.UqSl2.ringMap_e, QuantumGroup.UqSl2.ringMap_k, QuantumGroup.UqSl2.ringMap_kInv,
    map_inv₀, map_pow, map_sub]

/-- `tauCetiToGenericUqSl2AlgEquiv q` transports `TauCeti.UqSl2.casimir q` to
`genericQuantumCasimir q`. -/
@[simp] theorem tauCetiToGenericUqSl2AlgEquiv_casimir (q : ℂ) :
    tauCetiToGenericUqSl2AlgEquiv q (TauCeti.UqSl2.casimir q) = genericQuantumCasimir q := by
  rw [TauCeti.UqSl2.casimir_def, genericQuantumCasimir_def]
  simp only [map_add, map_mul, map_smul, tauCetiToGenericUqSl2AlgEquiv_f,
    tauCetiToGenericUqSl2AlgEquiv_e, tauCetiToGenericUqSl2AlgEquiv_k,
    tauCetiToGenericUqSl2AlgEquiv_kInv]

/-- `(tauCetiToGenericUqSl2AlgEquiv q).symm` transports `genericQuantumCasimir q` to
`TauCeti.UqSl2.casimir q`. -/
@[simp] theorem tauCetiToGenericUqSl2AlgEquiv_symm_genericQuantumCasimir (q : ℂ) :
    (tauCetiToGenericUqSl2AlgEquiv q).symm (genericQuantumCasimir q) =
      TauCeti.UqSl2.casimir q := by
  rw [AlgEquiv.symm_apply_eq, tauCetiToGenericUqSl2AlgEquiv_casimir]

/-- An element of `TauCeti.UqSl2 q` is central if and only if its image under
`tauCetiToGenericUqSl2AlgEquiv q` is central in `QuantumGroup.UqSl2 ℂ q`. -/
theorem mem_center_iff_tauCetiToGeneric (q : ℂ) (x : TauCeti.UqSl2 q) :
    x ∈ Subalgebra.center ℂ (TauCeti.UqSl2 q) ↔
      tauCetiToGenericUqSl2AlgEquiv q x ∈ Subalgebra.center ℂ (QuantumGroup.UqSl2 ℂ q) := by
  simp only [Subalgebra.mem_center_iff]
  constructor
  · intro hx y
    obtain ⟨a, rfl⟩ := (tauCetiToGenericUqSl2AlgEquiv q).surjective y
    rw [← map_mul, ← map_mul, hx a]
  · intro hy a
    apply (tauCetiToGenericUqSl2AlgEquiv q).injective
    rw [map_mul, map_mul, hy (tauCetiToGenericUqSl2AlgEquiv q a)]

/-- Central transport of the quantum Casimir element between `TauCeti.UqSl2 q` and
`QuantumGroup.UqSl2 ℂ q`. -/
theorem quantumCasimir_central_transport (q : ℂ) :
    tauCetiToGenericUqSl2AlgEquiv q (TauCeti.UqSl2.casimir q) = genericQuantumCasimir q ∧
      genericQuantumCasimir q ∈ Subalgebra.center ℂ (QuantumGroup.UqSl2 ℂ q) ∧
      ∀ x : QuantumGroup.UqSl2 ℂ q, Commute x (genericQuantumCasimir q) :=
  ⟨tauCetiToGenericUqSl2AlgEquiv_casimir q, genericQuantumCasimir_mem_center q,
    commute_genericQuantumCasimir q⟩

end GenericCasimir

/-! ### 3. Weight-ladder matrix representations over arbitrary fields & classical specialization -/

section LadderRepresentations

/-- The integral Laurent matrix of `K⁻¹` on the `(m + 1)`-dimensional positive ladder module:
diagonal with entries `T (2 * i - m)`. -/
noncomputable def ladderMatrixKInv (m : ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ[T;T⁻¹] :=
  Matrix.diagonal fun i ↦ T (2 * (i : ℤ) - m)

/-- Entrywise evaluation of `ladderMatrixKInv m`. -/
@[simp] theorem ladderMatrixKInv_apply (m : ℕ) (i j : Fin (m + 1)) :
    ladderMatrixKInv m i j = if i = j then T (2 * (i : ℤ) - m) else 0 :=
  Matrix.diagonal_apply ..

private theorem diag_laurent_mul_eq_one {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ[T;T⁻¹])
    (a b : Fin n → ℤ)
    (hA : ∀ i j, A i j = if i = j then T (a i) else 0)
    (hB : ∀ i j, B i j = if i = j then T (b i) else 0)
    (hab : ∀ i, a i + b i = 0) :
    A * B = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [hA, hB]
  rcases eq_or_ne i j with rfl | hij
  · rw [Fintype.sum_eq_single i]
    · simp only [↓reduceIte, ← T_add, hab i, T_zero]
    · intro x hx
      rw [ite_eq_right (fun h ↦ hx h.symm), zero_mul]
  · rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hix : i = x
    · subst hix; rw [ite_eq_right hij, mul_zero]
    · rw [ite_eq_right hix, zero_mul]

/-- `ladderMatrixK m` and `ladderMatrixKInv m` multiply to `1` on the left. -/
@[simp] theorem ladderMatrixK_mul_KInv (m : ℕ) :
    TauCeti.UqSl2.ladderMatrixK m * ladderMatrixKInv m = 1 :=
  diag_laurent_mul_eq_one _ _ (fun i ↦ (m : ℤ) - 2 * i) (fun i ↦ 2 * (i : ℤ) - m)
    TauCeti.UqSl2.ladderMatrixK_apply (ladderMatrixKInv_apply m) (fun i ↦ by ring)

/-- `ladderMatrixKInv m` and `ladderMatrixK m` multiply to `1` on the left. -/
@[simp] theorem ladderMatrixKInv_mul_K (m : ℕ) :
    ladderMatrixKInv m * TauCeti.UqSl2.ladderMatrixK m = 1 :=
  diag_laurent_mul_eq_one _ _ (fun i ↦ 2 * (i : ℤ) - m) (fun i ↦ (m : ℤ) - 2 * i)
    (ladderMatrixKInv_apply m) TauCeti.UqSl2.ladderMatrixK_apply (fun i ↦ by ring)

private theorem ne_zero_of_sub_inv_ne_zero' {F : Type u} [Field F] {q : F}
    (hq : q - q⁻¹ ≠ 0) : q ≠ 0 := by
  rintro rfl
  simp at hq

private noncomputable def ladderUnit {F : Type u} [Field F] {q : F}
    (hq : q - q⁻¹ ≠ 0) : Fˣ :=
  Units.mk0 q (ne_zero_of_sub_inv_ne_zero' hq)

private theorem ladderUnit_val {F : Type u} [Field F] {q : F} (hq : q - q⁻¹ ≠ 0) :
    ((ladderUnit hq : Fˣ) : F) = q := (rfl)

private theorem ladderUnit_sub_inv_ne_zero {F : Type u} [Field F] {q : F}
    (hq : q - q⁻¹ ≠ 0) : ((ladderUnit hq : Fˣ) : F) - ((ladderUnit hq : Fˣ) : F)⁻¹ ≠ 0 :=
  hq

private theorem ladderMatrixK_mul_E_laurent (m : ℕ) :
    TauCeti.UqSl2.ladderMatrixK m * TauCeti.UqSl2.ladderMatrixE m =
      (T 2 : ℤ[T;T⁻¹]) • (TauCeti.UqSl2.ladderMatrixE m * TauCeti.UqSl2.ladderMatrixK m) := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.smul_apply, TauCeti.UqSl2.ladderMatrixK_apply,
    TauCeti.UqSl2.ladderMatrixE_apply, smul_eq_mul]
  rw [Fintype.sum_eq_single i (fun x hx ↦ by rw [ite_eq_right (fun h ↦ hx h.symm), zero_mul]),
    Fintype.sum_eq_single j (fun x hx ↦ by rw [ite_eq_right hx, mul_zero])]
  simp only [↓reduceIte]
  split_ifs with hij
  · have hT : (T ((m : ℤ) - 2 * i) : ℤ[T;T⁻¹]) = T 2 * T ((m : ℤ) - 2 * j) := by
      rw [← T_add]
      congr 1
      omega
    rw [hT, mul_assoc, mul_comm (T ((m : ℤ) - 2 * j))]
  · simp

private theorem ladderMatrixK_mul_F_laurent (m : ℕ) :
    TauCeti.UqSl2.ladderMatrixK m * TauCeti.UqSl2.ladderMatrixF m =
      (T (-2) : ℤ[T;T⁻¹]) • (TauCeti.UqSl2.ladderMatrixF m * TauCeti.UqSl2.ladderMatrixK m) := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.smul_apply, TauCeti.UqSl2.ladderMatrixK_apply,
    TauCeti.UqSl2.ladderMatrixF_apply, smul_eq_mul]
  rw [Fintype.sum_eq_single i (fun x hx ↦ by rw [ite_eq_right (fun h ↦ hx h.symm), zero_mul]),
    Fintype.sum_eq_single j (fun x hx ↦ by rw [ite_eq_right hx, mul_zero])]
  simp only [↓reduceIte]
  split_ifs with hij
  · have hT : (T ((m : ℤ) - 2 * i) : ℤ[T;T⁻¹]) = T (-2) * T ((m : ℤ) - 2 * j) := by
      rw [← T_add]
      congr 1
      omega
    rw [hT, mul_assoc, mul_comm (T ((m : ℤ) - 2 * j))]
  · simp

private theorem ladderMatrixE_mul_F_entry (m : ℕ) (i j : Fin (m + 1)) :
    (TauCeti.UqSl2.ladderMatrixE m * TauCeti.UqSl2.ladderMatrixF m) i j =
      if i = j then
        if (i : ℕ) < m then
          TauCeti.laurentQuantumInteger (m - i) * TauCeti.laurentQuantumInteger ((i : ℕ) + 1)
        else 0
      else 0 := by
  rw [Matrix.mul_apply]
  simp only [TauCeti.UqSl2.ladderMatrixE_apply, TauCeti.UqSl2.ladderMatrixF_apply]
  split_ifs with hij him
  · subst hij
    let k : Fin (m + 1) := ⟨(i : ℕ) + 1, by omega⟩
    rw [Fintype.sum_eq_single k]
    · simp [k]
    · intro x hx
      have hx' : (x : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ hx (Fin.ext h)
      rw [ite_eq_right hx', zero_mul]
  · subst hij
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hxi : (x : ℕ) ≠ (i : ℕ) + 1 := by omega
    rw [ite_eq_right hxi, zero_mul]
  · refine Finset.sum_eq_zero fun x _ ↦ ?_
    split_ifs with h1 h2
    · exfalso; apply hij; exact Fin.ext (by omega)
    · rw [mul_zero]
    · rw [zero_mul]
    · rw [zero_mul]

private theorem ladderMatrixF_mul_E_entry (m : ℕ) (i j : Fin (m + 1)) :
    (TauCeti.UqSl2.ladderMatrixF m * TauCeti.UqSl2.ladderMatrixE m) i j =
      if i = j then
        if 0 < (i : ℕ) then
          TauCeti.laurentQuantumInteger i * TauCeti.laurentQuantumInteger (m - ((i : ℕ) - 1))
        else 0
      else 0 := by
  rw [Matrix.mul_apply]
  simp only [TauCeti.UqSl2.ladderMatrixF_apply, TauCeti.UqSl2.ladderMatrixE_apply]
  split_ifs with hij hi0
  · subst hij
    let k : Fin (m + 1) := ⟨(i : ℕ) - 1, by omega⟩
    rw [Fintype.sum_eq_single k]
    · have hk1 : (i : ℕ) = (k : ℕ) + 1 := by simp [k]; omega
      have hkm : TauCeti.laurentQuantumInteger ((m : ℤ) - (k : ℤ)) =
          TauCeti.laurentQuantumInteger ((m : ℤ) - ((i : ℕ) - 1 : ℤ)) :=
        congrArg TauCeti.laurentQuantumInteger (by
          have hkv : (k : ℕ) = (i : ℕ) - 1 := rfl
          rw [hkv, Int.ofNat_sub hi0, Nat.cast_one])
      rw [ite_eq_left hk1, ite_eq_left hk1, hkm]
    · intro x hx
      have hx' : (i : ℕ) ≠ (x : ℕ) + 1 := fun h ↦ hx (Fin.ext (by
        change (x : ℕ) = (i : ℕ) - 1
        omega))
      rw [ite_eq_right hx', zero_mul]
  · subst hij
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hix : (i : ℕ) ≠ (x : ℕ) + 1 := by omega
    rw [ite_eq_right hix, zero_mul]
  · refine Finset.sum_eq_zero fun x _ ↦ ?_
    split_ifs with h1 h2
    · exfalso; apply hij; exact Fin.ext (by omega)
    · rw [mul_zero]
    · rw [zero_mul]
    · rw [zero_mul]

private theorem ladderMatrixEF_sub_FE_laurent_entry (m : ℕ) (i j : Fin (m + 1)) :
    ((T 1 - T (-1) : ℤ[T;T⁻¹])) *
        ((TauCeti.UqSl2.ladderMatrixE m * TauCeti.UqSl2.ladderMatrixF m) i j -
          (TauCeti.UqSl2.ladderMatrixF m * TauCeti.UqSl2.ladderMatrixE m) i j) =
      TauCeti.UqSl2.ladderMatrixK m i j - ladderMatrixKInv m i j := by
  refine TauCeti.eq_of_forall_laurentEval_eq fun K _ u hu ↦ ?_
  rw [ladderMatrixE_mul_F_entry, ladderMatrixF_mul_E_entry,
    TauCeti.UqSl2.ladderMatrixK_apply, ladderMatrixKInv_apply]
  simp only [map_mul, map_sub, apply_ite (TauCeti.laurentEval u), map_zero,
    TauCeti.laurentEval_T, zpow_one, zpow_neg_one, Units.val_inv_eq_inv_val,
    Units.val_zpow_eq_zpow_val]
  rcases eq_or_ne i j with rfl | hij
  · simp only [↓reduceIte]
    have hq : TauCeti.quantumInteger (u : K) ((m : ℤ) - 2 * (i : ℤ)) =
        TauCeti.quantumInteger (u : K) ((m : ℤ) - (i : ℤ)) *
          TauCeti.quantumInteger (u : K) ((i : ℤ) + 1) -
          TauCeti.quantumInteger (u : K) ((m : ℤ) - (i : ℤ) + 1) *
            TauCeti.quantumInteger (u : K) (i : ℤ) := by
      have hsub := TauCeti.quantumInteger_sub (u : K) ((m : ℤ) - i) i
      rw [show (m : ℤ) - i - i = (m : ℤ) - 2 * i by ring] at hsub
      exact hsub
    have hlhs : TauCeti.laurentEval u (TauCeti.laurentQuantumInteger ((m : ℤ) - 2 * i)) =
        TauCeti.quantumInteger (u : K) ((m : ℤ) - 2 * i) :=
      TauCeti.laurentEval_laurentQuantumInteger hu _
    have h0 : TauCeti.quantumInteger (u : K) 0 = 0 := TauCeti.quantumInteger_zero (u : K)
    have hrhs : (if (i : ℕ) < m then
          TauCeti.laurentEval u (TauCeti.laurentQuantumInteger (m - i)) *
            TauCeti.laurentEval u (TauCeti.laurentQuantumInteger ((i : ℕ) + 1))
        else 0) -
        (if 0 < (i : ℕ) then
          TauCeti.laurentEval u (TauCeti.laurentQuantumInteger i) *
            TauCeti.laurentEval u (TauCeti.laurentQuantumInteger (m - ((i : ℕ) - 1)))
        else 0) =
        TauCeti.quantumInteger (u : K) ((m : ℤ) - (i : ℤ)) *
          TauCeti.quantumInteger (u : K) ((i : ℤ) + 1) -
          TauCeti.quantumInteger (u : K) ((m : ℤ) - (i : ℤ) + 1) *
            TauCeti.quantumInteger (u : K) (i : ℤ) := by
      simp only [TauCeti.laurentEval_laurentQuantumInteger hu]
      split_ifs with h1 h2
      · have hq2 : TauCeti.quantumInteger (u : K) ((m : ℤ) - ((i : ℕ) - 1 : ℤ)) =
            TauCeti.quantumInteger (u : K) ((m : ℤ) - (i : ℤ) + 1) :=
          congrArg (TauCeti.quantumInteger (u : K)) (by ring)
        rw [hq2, mul_comm (TauCeti.quantumInteger (u : K) (i : ℤ))]
      · have hi0 : (i : ℕ) = 0 := by omega
        simp [hi0, h0]
      · have him : (i : ℕ) = m := by omega
        have hq2 : TauCeti.quantumInteger (u : K) ((m : ℤ) - ((i : ℕ) - 1 : ℤ)) =
            TauCeti.quantumInteger (u : K) ((m : ℤ) - (i : ℤ) + 1) :=
          congrArg (TauCeti.quantumInteger (u : K)) (by ring)
        rw [hq2, mul_comm (TauCeti.quantumInteger (u : K) (i : ℤ))]
        simp [him, h0]
      · have hi0 : (i : ℕ) = 0 := by omega
        have him : (i : ℕ) = m := by omega
        simp [hi0, ← him, h0]
    rw [hrhs, ← hq, ← hlhs]
    have hchar := TauCeti.sub_inv_mul_laurentEval_laurentQuantumInteger u ((m : ℤ) - 2 * i)
    rw [Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val] at hchar
    simpa [show -((m : ℤ) - 2 * i) = 2 * (i : ℤ) - m by ring] using hchar
  · simp [hij]

private theorem ladderMatrixEF_sub_FE_map {F : Type u} [Field F] {q : F} (hq : q - q⁻¹ ≠ 0)
    (m : ℕ) :
    let φ := TauCeti.laurentEval (ladderUnit hq)
    (TauCeti.UqSl2.ladderMatrixE m).map φ * (TauCeti.UqSl2.ladderMatrixF m).map φ -
      (TauCeti.UqSl2.ladderMatrixF m).map φ * (TauCeti.UqSl2.ladderMatrixE m).map φ =
      (q - q⁻¹)⁻¹ • ((TauCeti.UqSl2.ladderMatrixK m).map φ - (ladderMatrixKInv m).map φ) := by
  intro φ
  refine Matrix.ext fun i j ↦ ?_
  have hij := congrArg φ (ladderMatrixEF_sub_FE_laurent_entry m i j)
  rw [map_mul, map_sub, map_sub, TauCeti.laurentEval_T, TauCeti.laurentEval_T, zpow_one,
    zpow_neg_one, Units.val_inv_eq_inv_val, ladderUnit_val] at hij
  simp only [Matrix.mul_apply, map_sub, map_sum, map_mul] at hij
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  rw [← hij, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]

/-- The `(m + 1)`-dimensional weight-ladder matrix representation of `QuantumGroup.UqSl2 F q`
over an arbitrary field `F` with `q - q⁻¹ ≠ 0`. -/
noncomputable def ladderMatrixRepGenericAlgHom {F : Type u} [Field F] {q : F}
    (hq : q - q⁻¹ ≠ 0) (m : ℕ) :
    QuantumGroup.UqSl2 F q →ₐ[F] Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
  let φ := TauCeti.laurentEval (ladderUnit hq)
  QuantumGroup.UqSl2.lift
    ((TauCeti.UqSl2.ladderMatrixE m).map φ)
    ((TauCeti.UqSl2.ladderMatrixF m).map φ)
    ((TauCeti.UqSl2.ladderMatrixK m).map φ)
    ((ladderMatrixKInv m).map φ)
    (by
      rw [← Matrix.map_mul, ladderMatrixK_mul_KInv]
      refine Matrix.ext fun i j ↦ ?_; simp [Matrix.one_apply, apply_ite φ])
    (by
      rw [← Matrix.map_mul, ladderMatrixKInv_mul_K]
      refine Matrix.ext fun i j ↦ ?_; simp [Matrix.one_apply, apply_ite φ])
    (by
      have h := ladderMatrixK_mul_E_laurent m
      refine Matrix.ext fun i j ↦ ?_
      have hij := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ[T;T⁻¹] ↦ φ (M i j)) h
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, map_mul,
        TauCeti.laurentEval_T, Units.val_zpow_eq_zpow_val, ladderUnit_val,
        show (q ^ (2 : ℤ) : F) = q ^ (2 : ℕ) by norm_num] at hij
      simpa only [Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        map_sum, map_mul] using hij)
    (by
      have h := ladderMatrixK_mul_F_laurent m
      refine Matrix.ext fun i j ↦ ?_
      have hij := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ[T;T⁻¹] ↦ φ (M i j)) h
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, map_mul,
        TauCeti.laurentEval_T, Units.val_zpow_eq_zpow_val, ladderUnit_val] at hij
      simpa only [Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        map_sum, map_mul, show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast,
        inv_pow] using hij)
    (ladderMatrixEF_sub_FE_map hq m)

/-- Image of `e q` under `ladderMatrixRepGenericAlgHom hq m`. -/
@[simp] theorem ladderMatrixRepGenericAlgHom_e {F : Type u} [Field F] {q : F}
    (hq : q - q⁻¹ ≠ 0) (m : ℕ) :
    ladderMatrixRepGenericAlgHom hq m (QuantumGroup.UqSl2.e q) =
      (TauCeti.UqSl2.ladderMatrixE m).map (TauCeti.laurentEval (Units.mk0 q
        (by rintro rfl; simp at hq))) :=
  QuantumGroup.UqSl2.lift_e

/-- Image of `f q` under `ladderMatrixRepGenericAlgHom hq m`. -/
@[simp] theorem ladderMatrixRepGenericAlgHom_f {F : Type u} [Field F] {q : F}
    (hq : q - q⁻¹ ≠ 0) (m : ℕ) :
    ladderMatrixRepGenericAlgHom hq m (QuantumGroup.UqSl2.f q) =
      (TauCeti.UqSl2.ladderMatrixF m).map (TauCeti.laurentEval (Units.mk0 q
        (by rintro rfl; simp at hq))) :=
  QuantumGroup.UqSl2.lift_f

/-- Image of `k q` under `ladderMatrixRepGenericAlgHom hq m`. -/
@[simp] theorem ladderMatrixRepGenericAlgHom_k {F : Type u} [Field F] {q : F}
    (hq : q - q⁻¹ ≠ 0) (m : ℕ) :
    ladderMatrixRepGenericAlgHom hq m (QuantumGroup.UqSl2.k q) =
      (TauCeti.UqSl2.ladderMatrixK m).map (TauCeti.laurentEval (Units.mk0 q
        (by rintro rfl; simp at hq))) :=
  QuantumGroup.UqSl2.lift_k

/-- Image of `kInv q` under `ladderMatrixRepGenericAlgHom hq m`. -/
@[simp] theorem ladderMatrixRepGenericAlgHom_kInv {F : Type u} [Field F] {q : F}
    (hq : q - q⁻¹ ≠ 0) (m : ℕ) :
    ladderMatrixRepGenericAlgHom hq m (QuantumGroup.UqSl2.kInv q) =
      (ladderMatrixKInv m).map (TauCeti.laurentEval (Units.mk0 q
        (by rintro rfl; simp at hq))) :=
  QuantumGroup.UqSl2.lift_kInv

/-- Image of `e q * f q - f q * e q` under `ladderMatrixRepGenericAlgHom hq m` equals
`(ladderMatrixH m).map (TauCeti.laurentEval (Units.mk0 q _))`. -/
@[simp] theorem ladderMatrixRepGenericAlgHom_e_mul_f_sub_f_mul_e {F : Type u} [Field F] {q : F}
    (hq : q - q⁻¹ ≠ 0) (m : ℕ) :
    ladderMatrixRepGenericAlgHom hq m
        (QuantumGroup.UqSl2.e q * QuantumGroup.UqSl2.f q -
          QuantumGroup.UqSl2.f q * QuantumGroup.UqSl2.e q) =
      (TauCeti.UqSl2.ladderMatrixH m).map (TauCeti.laurentEval (Units.mk0 q
        (by rintro rfl; simp at hq))) := by
  rw [QuantumGroup.UqSl2.e_mul_f_sub_f_mul_e, map_smul, map_sub,
    ladderMatrixRepGenericAlgHom_k, ladderMatrixRepGenericAlgHom_kInv]
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply,
    TauCeti.UqSl2.ladderMatrixK_apply, ladderMatrixKInv_apply, TauCeti.UqSl2.ladderMatrixH_apply,
    smul_eq_mul]
  rcases eq_or_ne i j with rfl | hij
  · simp only [↓reduceIte, TauCeti.laurentEval_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]
    rw [TauCeti.laurentEval_laurentQuantumInteger (by simpa using hq), Units.val_mk0,
      TauCeti.quantumInteger_def, show -((m : ℤ) - 2 * (i : ℤ)) = 2 * (i : ℤ) - m by ring,
      div_eq_inv_mul]
  · simp [hij]

/-- Trace of `e q` in `ladderMatrixRepGenericAlgHom hq m` is `0`. -/
theorem trace_ladderMatrixRepGenericAlgHom_e {F : Type u} [Field F] {q : F}
    (hq : q - q⁻¹ ≠ 0) (m : ℕ) :
    Matrix.trace (ladderMatrixRepGenericAlgHom hq m (QuantumGroup.UqSl2.e q)) = 0 := by
  rw [ladderMatrixRepGenericAlgHom_e, Matrix.trace]
  apply Finset.sum_eq_zero
  intro i _
  simp

/-- Trace of `f q` in `ladderMatrixRepGenericAlgHom hq m` is `0`. -/
theorem trace_ladderMatrixRepGenericAlgHom_f {F : Type u} [Field F] {q : F}
    (hq : q - q⁻¹ ≠ 0) (m : ℕ) :
    Matrix.trace (ladderMatrixRepGenericAlgHom hq m (QuantumGroup.UqSl2.f q)) = 0 := by
  rw [ladderMatrixRepGenericAlgHom_f, Matrix.trace]
  apply Finset.sum_eq_zero
  intro i _
  simp

/-- Trace of `k q` in `ladderMatrixRepGenericAlgHom hq m` is `TauCeti.quantumInteger q (m + 1)`. -/
theorem trace_ladderMatrixRepGenericAlgHom_k {F : Type u} [Field F] {q : F}
    (hq : q - q⁻¹ ≠ 0) (m : ℕ) :
    Matrix.trace (ladderMatrixRepGenericAlgHom hq m (QuantumGroup.UqSl2.k q)) =
      TauCeti.quantumInteger q ((m : ℤ) + 1) := by
  rw [ladderMatrixRepGenericAlgHom_k, Matrix.trace]
  have hsum := TauCeti.quantumInteger_natCast_eq_sum hq (m + 1)
  push_cast at hsum
  rw [hsum, ← Finset.sum_range_reflect (fun j : ℕ ↦ q ^ (2 * (j : ℤ) + 1 - ((m : ℤ) + 1))) (m + 1),
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hjle : (j : ℕ) ≤ m + 1 - 1 := by omega
  simp only [Matrix.diag_apply, Matrix.map_apply, TauCeti.UqSl2.ladderMatrixK_apply, ↓reduceIte,
    TauCeti.laurentEval_T, Units.val_zpow_eq_zpow_val, Units.val_mk0, Nat.cast_sub hjle]
  congr 1
  omega

/-- On the `(m + 1)`-dimensional weight-ladder representation `ladderMatrixRepGenericAlgHom hq m`,
`genericQuantumCasimir q` acts by the scalar
`(q ^ ((m : ℤ) + 1) + q⁻¹ ^ ((m : ℤ) + 1)) / (q - q⁻¹) ^ 2` over every field `F`. -/
@[simp] theorem ladderMatrixRepGenericAlgHom_casimir {F : Type u} [Field F] {q : F}
    (hq : q - q⁻¹ ≠ 0) (m : ℕ) :
    ladderMatrixRepGenericAlgHom hq m (genericQuantumCasimir q) =
      ((q ^ ((m : ℤ) + 1) + q⁻¹ ^ ((m : ℤ) + 1)) / (q - q⁻¹) ^ 2) • 1 := by
  have hq0 := ne_zero_of_sub_inv_ne_zero' hq
  rw [genericQuantumCasimir_def, map_add, map_mul, map_smul, map_add, map_smul, map_smul,
    ladderMatrixRepGenericAlgHom_f, ladderMatrixRepGenericAlgHom_e,
    ladderMatrixRepGenericAlgHom_k, ladderMatrixRepGenericAlgHom_kInv]
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [← Matrix.map_mul]
  change TauCeti.laurentEval (ladderUnit hq)
      ((TauCeti.UqSl2.ladderMatrixF m * TauCeti.UqSl2.ladderMatrixE m) i j) +
    ((q - q⁻¹) ^ 2)⁻¹ *
      (q * TauCeti.laurentEval (ladderUnit hq) (TauCeti.UqSl2.ladderMatrixK m i j) +
        q⁻¹ * TauCeti.laurentEval (ladderUnit hq) (ladderMatrixKInv m i j)) = _
  rw [ladderMatrixF_mul_E_entry, TauCeti.UqSl2.ladderMatrixK_apply, ladderMatrixKInv_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp only [↓reduceIte, TauCeti.laurentEval_T, Units.val_zpow_eq_zpow_val, ladderUnit_val]
    have hqint : ∀ r : ℤ, TauCeti.laurentEval (ladderUnit hq) (TauCeti.laurentQuantumInteger r) =
        (q ^ r - q ^ (-r)) / (q - q⁻¹) := by
      intro r
      rw [TauCeti.laurentEval_laurentQuantumInteger (ladderUnit_sub_inv_ne_zero hq),
        ladderUnit_val, TauCeti.quantumInteger_def]
    have hfe : TauCeti.laurentEval (ladderUnit hq)
        (if 0 < (i : ℕ) then
          TauCeti.laurentQuantumInteger i * TauCeti.laurentQuantumInteger (m - ((i : ℕ) - 1))
        else 0) =
        ((q ^ (i : ℤ) - q ^ (-(i : ℤ))) *
          (q ^ ((m : ℤ) - i + 1) - q ^ (-((m : ℤ) - i + 1)))) / (q - q⁻¹) ^ 2 := by
      split_ifs with hi0
      · have hexp : (m - ((i : ℕ) - 1) : ℤ) = (m : ℤ) - i + 1 := by omega
        rw [map_mul, hqint, hqint, hexp, div_mul_div_comm, ← sq]
      · have hi0' : (i : ℕ) = 0 := by omega
        simp [hi0']
    rw [hfe]
    have h1 : q ^ (i : ℤ) * q ^ ((m : ℤ) - i + 1) = q ^ ((m : ℤ) + 1) := by
      rw [← zpow_add₀ hq0]; congr 1; ring
    have h2 : q ^ (-(i : ℤ)) * q ^ (-((m : ℤ) - i + 1)) = q⁻¹ ^ ((m : ℤ) + 1) := by
      rw [← zpow_add₀ hq0, inv_zpow, ← zpow_neg]; congr 1; ring
    have h3 : q ^ (i : ℤ) * q ^ (-((m : ℤ) - i + 1)) = q⁻¹ * q ^ (2 * (i : ℤ) - m) := by
      rw [← zpow_neg_one, ← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; ring
    have h4 : q ^ (-(i : ℤ)) * q ^ ((m : ℤ) - i + 1) = q * q ^ ((m : ℤ) - 2 * i) := by
      rw [← zpow_one_add₀ hq0, ← zpow_add₀ hq0]; congr 1; ring
    have hprod : (q ^ (i : ℤ) - q ^ (-(i : ℤ))) *
          (q ^ ((m : ℤ) - i + 1) - q ^ (-((m : ℤ) - i + 1))) =
        (q ^ ((m : ℤ) + 1) + q⁻¹ ^ ((m : ℤ) + 1)) -
          (q * q ^ ((m : ℤ) - 2 * i) + q⁻¹ * q ^ (2 * (i : ℤ) - m)) := by
      linear_combination h1 + h2 - h4 - h3
    rw [hprod]
    set A : F := q ^ ((m : ℤ) + 1) + q⁻¹ ^ ((m : ℤ) + 1)
    set B : F := q * q ^ ((m : ℤ) - 2 * i) + q⁻¹ * q ^ (2 * (i : ℤ) - m)
    change (A - B) / (q - q⁻¹) ^ 2 + ((q - q⁻¹) ^ 2)⁻¹ * B = A / (q - q⁻¹) ^ 2
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm ((q - q⁻¹) ^ 2)⁻¹ B, ← add_mul, sub_add_cancel]
  · simp [hij]

private theorem ladderMatrixRep_ringMap_aux {F : Type u} {L : Type v} [Field F] [Field L]
    (φ : F →+* L) {q : F} (hq : q - q⁻¹ ≠ 0) (hq' : φ q - (φ q)⁻¹ ≠ 0) (m : ℕ)
    (x : QuantumGroup.UqSl2 F q) :
    (ladderMatrixRepGenericAlgHom hq m x).map φ =
      ladderMatrixRepGenericAlgHom hq' m (QuantumGroup.UqSl2.ringMap φ x) := by
  have hlaurent : ∀ p : ℤ[T;T⁻¹],
      φ (TauCeti.laurentEval (ladderUnit hq) p) = TauCeti.laurentEval (ladderUnit hq') p := by
    intro p
    have hcomp := TauCeti.comp_laurentEval (φ.toIntAlgHom) (ladderUnit hq)
    have hunit : Units.map (φ.toIntAlgHom : F →* L) (ladderUnit hq) = ladderUnit hq' := by
      ext; rfl
    rw [hunit] at hcomp
    exact DFunLike.congr_fun hcomp p
  induction x using QuantumGroup.UqSl2.induction with
  | algebraMap c =>
    simp only [AlgHom.commutes, QuantumGroup.UqSl2.ringMap_algebraMap]
    refine Matrix.ext fun i j ↦ ?_
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, apply_ite φ]
  | generator g =>
    cases g
    · rw [← QuantumGroup.UqSl2.e_def, ladderMatrixRepGenericAlgHom_e,
        QuantumGroup.UqSl2.ringMap_e, ladderMatrixRepGenericAlgHom_e]
      refine Matrix.ext fun i j ↦ ?_; exact hlaurent _
    · rw [← QuantumGroup.UqSl2.f_def, ladderMatrixRepGenericAlgHom_f,
        QuantumGroup.UqSl2.ringMap_f, ladderMatrixRepGenericAlgHom_f]
      refine Matrix.ext fun i j ↦ ?_; exact hlaurent _
    · rw [← QuantumGroup.UqSl2.k_def, ladderMatrixRepGenericAlgHom_k,
        QuantumGroup.UqSl2.ringMap_k, ladderMatrixRepGenericAlgHom_k]
      refine Matrix.ext fun i j ↦ ?_; exact hlaurent _
    · rw [← QuantumGroup.UqSl2.kInv_def, ladderMatrixRepGenericAlgHom_kInv,
        QuantumGroup.UqSl2.ringMap_kInv, ladderMatrixRepGenericAlgHom_kInv]
      refine Matrix.ext fun i j ↦ ?_; exact hlaurent _
  | mul a b ha hb =>
    rw [map_mul, Matrix.map_mul, ha, hb, ← map_mul, ← map_mul]
  | add a b ha hb =>
    rw [map_add, Matrix.map_add (⇑φ) (map_add φ), ha, hb, ← map_add, ← map_add]

/-- Base-change naturality of `ladderMatrixRepGenericAlgHom` under a field homomorphism
`φ : F →+* L`. -/
theorem ladderMatrixRep_ringMap {F : Type u} {L : Type v} [Field F] [Field L] (φ : F →+* L)
    {q : F} (hq : q - q⁻¹ ≠ 0) (m : ℕ) (x : QuantumGroup.UqSl2 F q) :
    (ladderMatrixRepGenericAlgHom hq m x).map φ =
      ladderMatrixRepGenericAlgHom
        (show φ q - (φ q)⁻¹ ≠ 0 by
          rw [← map_inv₀ φ, ← map_sub φ]
          exact map_ne_zero_iff φ φ.injective |>.mpr hq) m
        (QuantumGroup.UqSl2.ringMap φ x) :=
  ladderMatrixRep_ringMap_aux φ hq _ m x

/-- Over `ℂ` with `[Fact (q ≠ 0)]` and `q - q⁻¹ ≠ 0`, the matrix of
`TauCeti.UqSl2.LadderModule.rep q m 1 x` in `TauCeti.UqSl2.LadderModule.basis q m 1` equals
`ladderMatrixRepGenericAlgHom hq m (tauCetiToGenericUqSl2AlgEquiv q x)`. -/
theorem toMatrix_tauCetiLadderModule_eq_ladderMatrixRep (q : ℂ) [Fact (q ≠ 0)]
    (hq : q - q⁻¹ ≠ 0) (m : ℕ) (x : TauCeti.UqSl2 q) :
    LinearMap.toMatrix (TauCeti.UqSl2.LadderModule.basis q m 1)
        (TauCeti.UqSl2.LadderModule.basis q m 1) (TauCeti.UqSl2.LadderModule.rep q m 1 x) =
      ladderMatrixRepGenericAlgHom hq m (tauCetiToGenericUqSl2AlgEquiv q x) := by
  let lhs : TauCeti.UqSl2 q →ₐ[ℂ] Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    (LinearMap.toMatrixAlgEquiv (TauCeti.UqSl2.LadderModule.basis q m 1)).toAlgHom.comp
      (TauCeti.UqSl2.LadderModule.rep q m 1)
  let rhs : TauCeti.UqSl2 q →ₐ[ℂ] Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    (ladderMatrixRepGenericAlgHom hq m).comp (tauCetiToGenericUqSl2AlgEquiv q).toAlgHom
  have h : lhs = rhs := by
    apply TauCeti.UqSl2.hom_ext
    · change LinearMap.toMatrix (TauCeti.UqSl2.LadderModule.basis q m 1)
          (TauCeti.UqSl2.LadderModule.basis q m 1)
          (TauCeti.UqSl2.LadderModule.rep q m 1 (TauCeti.UqSl2.e q)) =
        ladderMatrixRepGenericAlgHom hq m (tauCetiToGenericUqSl2AlgEquiv q (TauCeti.UqSl2.e q))
      rw [TauCeti.UqSl2.LadderModule.toMatrix_rep_e m hq, tauCetiToGenericUqSl2AlgEquiv_e,
        ladderMatrixRepGenericAlgHom_e]
    · change LinearMap.toMatrix (TauCeti.UqSl2.LadderModule.basis q m 1)
          (TauCeti.UqSl2.LadderModule.basis q m 1)
          (TauCeti.UqSl2.LadderModule.rep q m 1 (TauCeti.UqSl2.f q)) =
        ladderMatrixRepGenericAlgHom hq m (tauCetiToGenericUqSl2AlgEquiv q (TauCeti.UqSl2.f q))
      rw [TauCeti.UqSl2.LadderModule.toMatrix_rep_f m hq, tauCetiToGenericUqSl2AlgEquiv_f,
        ladderMatrixRepGenericAlgHom_f]
    · change LinearMap.toMatrix (TauCeti.UqSl2.LadderModule.basis q m 1)
          (TauCeti.UqSl2.LadderModule.basis q m 1)
          (TauCeti.UqSl2.LadderModule.rep q m 1 (TauCeti.UqSl2.k q)) =
        ladderMatrixRepGenericAlgHom hq m (tauCetiToGenericUqSl2AlgEquiv q (TauCeti.UqSl2.k q))
      rw [TauCeti.UqSl2.LadderModule.toMatrix_rep_k m, tauCetiToGenericUqSl2AlgEquiv_k,
        ladderMatrixRepGenericAlgHom_k]
  exact DFunLike.congr_fun h x

/-- At `m = 1` over any field `F` with `hq : q - q⁻¹ ≠ 0`, reversing the basis indices `0 ↔ 1`
intertwines `ladderMatrixRepGenericAlgHom hq 1` with `QuantumGroup.UqSl2.stdRepTypeI hq`. -/
theorem ladderMatrixRep_one_intertwines_stdRepTypeI {F : Type u} [Field F] {q : F}
    (hq : q - q⁻¹ ≠ 0) :
    let revEquiv : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F) :=
      LinearEquiv.piCongrLeft F (fun _ ↦ F) (Equiv.swap (0 : Fin 2) 1)
    ∀ a : QuantumGroup.UqSl2 F q,
      Matrix.toLin (Pi.basisFun F (Fin 2)) (Pi.basisFun F (Fin 2))
          (ladderMatrixRepGenericAlgHom hq 1 a) =
        revEquiv.toLinearMap ∘ₗ
          QuantumGroup.UqSl2.stdRepTypeI hq a ∘ₗ revEquiv.symm.toLinearMap := by
  intro revEquiv a
  let b : Module.Basis (Fin 2) F (Fin 2 → F) := Pi.basisFun F (Fin 2)
  have hb0 : b 0 = Pi.single 0 1 := Pi.basisFun_apply F (Fin 2) 0
  have hb1 : b 1 = Pi.single 1 1 := Pi.basisFun_apply F (Fin 2) 1
  have hrev_symm0 : revEquiv.symm (b 0) = b 1 := by
    ext j
    simp only [revEquiv, LinearEquiv.piCongrLeft, LinearEquiv.symm_symm,
      LinearEquiv.piCongrLeft'_apply, Equiv.symm_symm]
    fin_cases j <;> simp [b]
  have hrev_symm1 : revEquiv.symm (b 1) = b 0 := by
    ext j
    simp only [revEquiv, LinearEquiv.piCongrLeft, LinearEquiv.symm_symm,
      LinearEquiv.piCongrLeft'_apply, Equiv.symm_symm]
    fin_cases j <;> simp [b]
  have hrev0 : revEquiv (b 0) = b 1 := (LinearEquiv.eq_symm_apply revEquiv).mp hrev_symm1.symm
  have hrev1 : revEquiv (b 1) = b 0 := (LinearEquiv.eq_symm_apply revEquiv).mp hrev_symm0.symm
  let lhs : QuantumGroup.UqSl2 F q →ₐ[F] Module.End F (Fin 2 → F) :=
    (Matrix.toLinAlgEquiv b).toAlgHom.comp (ladderMatrixRepGenericAlgHom hq 1)
  let rhs : QuantumGroup.UqSl2 F q →ₐ[F] Module.End F (Fin 2 → F) :=
    (revEquiv.conjAlgEquiv F).toAlgHom.comp (QuantumGroup.UqSl2.stdRepTypeI hq)
  have h : lhs = rhs := by
    apply QuantumGroup.UqSl2.hom_ext
    · apply b.ext; intro i
      change Matrix.toLin b b
          (ladderMatrixRepGenericAlgHom hq 1 (QuantumGroup.UqSl2.e q)) (b i) =
        revEquiv
          ((QuantumGroup.UqSl2.stdRepTypeI hq (QuantumGroup.UqSl2.e q)) (revEquiv.symm (b i)))
      rw [Matrix.toLin_self, Fin.sum_univ_two, ladderMatrixRepGenericAlgHom_e]
      fin_cases i
      · change
          ((TauCeti.UqSl2.ladderMatrixE 1).map (TauCeti.laurentEval (ladderUnit hq))) 0 0 • b 0 +
          ((TauCeti.UqSl2.ladderMatrixE 1).map (TauCeti.laurentEval (ladderUnit hq))) 1 0 • b 1 =
          revEquiv ((QuantumGroup.UqSl2.stdRepTypeI hq (QuantumGroup.UqSl2.e q))
            (revEquiv.symm (b 0)))
        rw [hrev_symm0, hb1, QuantumGroup.UqSl2.stdRepTypeI_e_single_one, map_zero revEquiv, hb0]
        ext j; fin_cases j <;> simp [TauCeti.UqSl2.ladderMatrixE_apply]
      · change
          ((TauCeti.UqSl2.ladderMatrixE 1).map (TauCeti.laurentEval (ladderUnit hq))) 0 1 • b 0 +
          ((TauCeti.UqSl2.ladderMatrixE 1).map (TauCeti.laurentEval (ladderUnit hq))) 1 1 • b 1 =
          revEquiv ((QuantumGroup.UqSl2.stdRepTypeI hq (QuantumGroup.UqSl2.e q))
            (revEquiv.symm (b 1)))
        rw [hrev_symm1, hb0, QuantumGroup.UqSl2.stdRepTypeI_e_single_zero, ← hb1, hrev1, hb0, hb1]
        ext j; fin_cases j <;> simp [TauCeti.UqSl2.ladderMatrixE_apply]
    · apply b.ext; intro i
      change Matrix.toLin b b
          (ladderMatrixRepGenericAlgHom hq 1 (QuantumGroup.UqSl2.f q)) (b i) =
        revEquiv
          ((QuantumGroup.UqSl2.stdRepTypeI hq (QuantumGroup.UqSl2.f q)) (revEquiv.symm (b i)))
      rw [Matrix.toLin_self, Fin.sum_univ_two, ladderMatrixRepGenericAlgHom_f]
      fin_cases i
      · change
          ((TauCeti.UqSl2.ladderMatrixF 1).map (TauCeti.laurentEval (ladderUnit hq))) 0 0 • b 0 +
          ((TauCeti.UqSl2.ladderMatrixF 1).map (TauCeti.laurentEval (ladderUnit hq))) 1 0 • b 1 =
          revEquiv ((QuantumGroup.UqSl2.stdRepTypeI hq (QuantumGroup.UqSl2.f q))
            (revEquiv.symm (b 0)))
        rw [hrev_symm0, hb1, QuantumGroup.UqSl2.stdRepTypeI_f_single_one, ← hb0, hrev0, hb0, hb1]
        ext j; fin_cases j <;> simp [TauCeti.UqSl2.ladderMatrixF_apply]
      · change
          ((TauCeti.UqSl2.ladderMatrixF 1).map (TauCeti.laurentEval (ladderUnit hq))) 0 1 • b 0 +
          ((TauCeti.UqSl2.ladderMatrixF 1).map (TauCeti.laurentEval (ladderUnit hq))) 1 1 • b 1 =
          revEquiv ((QuantumGroup.UqSl2.stdRepTypeI hq (QuantumGroup.UqSl2.f q))
            (revEquiv.symm (b 1)))
        rw [hrev_symm1, hb0, QuantumGroup.UqSl2.stdRepTypeI_f_single_zero, map_zero revEquiv, hb1]
        ext j; fin_cases j <;> simp [TauCeti.UqSl2.ladderMatrixF_apply]
    · apply b.ext; intro i
      change Matrix.toLin b b
          (ladderMatrixRepGenericAlgHom hq 1 (QuantumGroup.UqSl2.k q)) (b i) =
        revEquiv
          ((QuantumGroup.UqSl2.stdRepTypeI hq (QuantumGroup.UqSl2.k q)) (revEquiv.symm (b i)))
      rw [Matrix.toLin_self, Fin.sum_univ_two, ladderMatrixRepGenericAlgHom_k]
      fin_cases i
      · change
          ((TauCeti.UqSl2.ladderMatrixK 1).map (TauCeti.laurentEval (ladderUnit hq))) 0 0 • b 0 +
          ((TauCeti.UqSl2.ladderMatrixK 1).map (TauCeti.laurentEval (ladderUnit hq))) 1 0 • b 1 =
          revEquiv ((QuantumGroup.UqSl2.stdRepTypeI hq (QuantumGroup.UqSl2.k q))
            (revEquiv.symm (b 0)))
        rw [hrev_symm0, hb1, QuantumGroup.UqSl2.stdRepTypeI_k_single_one, map_smul, ← hb1, hrev1,
          hb0, hb1]
        ext j; fin_cases j <;>
          simp [TauCeti.UqSl2.ladderMatrixK_apply, TauCeti.laurentEval_T, ladderUnit_val]
      · change
          ((TauCeti.UqSl2.ladderMatrixK 1).map (TauCeti.laurentEval (ladderUnit hq))) 0 1 • b 0 +
          ((TauCeti.UqSl2.ladderMatrixK 1).map (TauCeti.laurentEval (ladderUnit hq))) 1 1 • b 1 =
          revEquiv ((QuantumGroup.UqSl2.stdRepTypeI hq (QuantumGroup.UqSl2.k q))
            (revEquiv.symm (b 1)))
        rw [hrev_symm1, hb0, QuantumGroup.UqSl2.stdRepTypeI_k_single_zero, map_smul, ← hb0, hrev0,
          hb0, hb1]
        ext j; fin_cases j <;>
          simp [TauCeti.UqSl2.ladderMatrixK_apply, TauCeti.laurentEval_T, ladderUnit_val]
  exact DFunLike.congr_fun h a

/-- Classical specialization bridge at `v = 1` over any field `F`: the `v = 1` evaluations of the
integral ladder matrices `ladderMatrix{E,F,K,H} m` match the matrices of
`TauCeti.UqSl2.ClassicalLadder.{raise,lower,diag}` and `1`. -/
theorem classicalSpecialization_ladderMatrix_bridge (F : Type u) [Field F] (m : ℕ) :
    (TauCeti.UqSl2.ladderMatrixE m).map (TauCeti.laurentEval (1 : Fˣ)) =
        LinearMap.toMatrix (TauCeti.UqSl2.ClassicalLadder.basis F m)
          (TauCeti.UqSl2.ClassicalLadder.basis F m) (TauCeti.UqSl2.ClassicalLadder.raise F m) ∧
      (TauCeti.UqSl2.ladderMatrixF m).map (TauCeti.laurentEval (1 : Fˣ)) =
        LinearMap.toMatrix (TauCeti.UqSl2.ClassicalLadder.basis F m)
          (TauCeti.UqSl2.ClassicalLadder.basis F m) (TauCeti.UqSl2.ClassicalLadder.lower F m) ∧
      (TauCeti.UqSl2.ladderMatrixK m).map (TauCeti.laurentEval (1 : Fˣ)) = 1 ∧
      (TauCeti.UqSl2.ladderMatrixH m).map (TauCeti.laurentEval (1 : Fˣ)) =
        LinearMap.toMatrix (TauCeti.UqSl2.ClassicalLadder.basis F m)
          (TauCeti.UqSl2.ClassicalLadder.basis F m) (TauCeti.UqSl2.ClassicalLadder.diag F m) :=
  ⟨TauCeti.UqSl2.ClassicalLadder.toMatrix_raise.symm,
    TauCeti.UqSl2.ClassicalLadder.toMatrix_lower.symm,
    TauCeti.UqSl2.map_laurentEval_one_ladderMatrixK F,
    TauCeti.UqSl2.ClassicalLadder.toMatrix_diag.symm⟩

end LadderRepresentations

/-! ### 4. Concrete non-vacuity witnesses -/

section Witnesses

example :
    let hq : (2 : ℚ) - (2 : ℚ)⁻¹ ≠ 0 := by norm_num
    ladderMatrixRepGenericAlgHom hq 1 (genericQuantumCasimir (2 : ℚ)) = ((17 : ℚ) / 9) • 1 ∧
      ladderMatrixRepGenericAlgHom hq 2 (genericQuantumCasimir (2 : ℚ)) = ((65 : ℚ) / 18) • 1 ∧
      Matrix.trace (ladderMatrixRepGenericAlgHom hq 1 (QuantumGroup.UqSl2.k (2 : ℚ))) =
        (5 : ℚ) / 2 := by
  intro hq
  refine ⟨?_, ?_, ?_⟩
  · rw [ladderMatrixRepGenericAlgHom_casimir]; norm_num
  · rw [ladderMatrixRepGenericAlgHom_casimir]; norm_num
  · rw [trace_ladderMatrixRepGenericAlgHom_k, TauCeti.quantumInteger_def]; norm_num

example :
    let hq : (2 : ℂ) - (2 : ℂ)⁻¹ ≠ 0 := by norm_num
    tauCetiToGenericUqSl2AlgEquiv (2 : ℂ) (TauCeti.UqSl2.casimir (2 : ℂ)) =
        genericQuantumCasimir (2 : ℂ) ∧
      genericQuantumCasimir (2 : ℂ) ∈ Subalgebra.center ℂ (QuantumGroup.UqSl2 ℂ 2) ∧
      have : Fact ((2 : ℂ) ≠ 0) := ⟨by norm_num⟩
      LinearMap.toMatrix (TauCeti.UqSl2.LadderModule.basis (2 : ℂ) 1 1)
          (TauCeti.UqSl2.LadderModule.basis (2 : ℂ) 1 1)
          (TauCeti.UqSl2.LadderModule.rep (2 : ℂ) 1 1 (TauCeti.UqSl2.k (2 : ℂ))) =
        ladderMatrixRepGenericAlgHom hq 1 (QuantumGroup.UqSl2.k (2 : ℂ)) := by
  intro hq
  refine ⟨tauCetiToGenericUqSl2AlgEquiv_casimir 2, genericQuantumCasimir_mem_center 2, ?_⟩
  let instFact : Fact ((2 : ℂ) ≠ 0) := ⟨by norm_num⟩
  have h1 := toMatrix_tauCetiLadderModule_eq_ladderMatrixRep 2 hq 1 (TauCeti.UqSl2.k 2)
  rw [tauCetiToGenericUqSl2AlgEquiv_k] at h1
  exact h1

end Witnesses

end PaperLib.Algebra.UqSl2CarrierInterop
