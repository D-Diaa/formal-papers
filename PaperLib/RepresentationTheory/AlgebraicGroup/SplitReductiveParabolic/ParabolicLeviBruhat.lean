/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.TitsSystem
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.Basic
public import TauCeti.GroupTheory.TitsSystem.Parabolic.Basic
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation

import PaperLib.AlgebraicGeometry.FlagVarieties.ParabolicBruhat
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.RootSystem.IsValuedIn
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Borel
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Bruhat.Basic
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Positive.Basic
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Subgroup
import TauCeti.Algebra.AlgebraicGroup.Chevalley.SimplyConnected
import TauCeti.GroupTheory.Coxeter.Bruhat
import TauCeti.GroupTheory.Coxeter.LongestElement
import TauCeti.GroupTheory.Coxeter.Parabolic
import TauCeti.GroupTheory.TitsSystem.Bruhat.Basic
import TauCeti.LinearAlgebra.RootSystem.Inversions.Basic
import TauCeti.LinearAlgebra.RootSystem.Inversions.Length
import TauCeti.LinearAlgebra.RootSystem.LongestElement
import TauCeti.LinearAlgebra.RootSystem.Positive
import TauCeti.LinearAlgebra.RootSystem.Reduced
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.A
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Reduced
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group
import TauCeti.LinearAlgebra.RootSystem.Weyl.TypeA.Basic

/-!
# Split Reductive Root Data, Parabolic Levi Subsystems, and Bruhat Coset Decomposition

This module builds a Demazure–SGA3 foundation for based split reductive root data
`(X, Φ, X^∨, Φ^∨)` with base `Δ`, standard parabolic subsets `I ⊆ Δ`, Levi root subsystems
`Φ_I`, closed unipotent radical root sets `Φ⁺ \ Φ_I`, minimal-length parabolic Weyl
representatives `W^I` with unique length-additive factorization `W = W^I · W_I`, Richardson and
parabolic Bruhat intervals, and Chevalley group parabolic/Levi/unipotent subgroups over arbitrary
commutative base rings. All results are proved under standard Lean axioms.

## Main declarations

- `RepresentationTheory.SplitReductiveFrobSplit.SplitReductiveRootDatumPkg`, `dual`,
  `ofDynkinType`, `glCoordinatePkg`: Demazure–SGA3 split reductive root data `(X, Φ, Y, Φ^∨)`.
- `RepresentationTheory.SplitReductiveFrobSplit.parabolicLeviRoots`, `parabolicUnipotentRoots`,
  `parabolicLeviPkg`, `parabolicSubset_leviUnipotent_rootPartition`: Levi subsystem `Φ_I`,
  closed unipotent radical roots `Φ⁺ \ Φ_I`, and Levi subdatum.
- `RepresentationTheory.SplitReductiveFrobSplit.parabolicWeylSubgroup`,
  `parabolicMinimalCosetReps`, `parabolicBruhatInterval`,
  `parabolicBruhat_minimalCoset_lengthDecomp`: minimal coset reps `W^I`, factorization
  `W = W^I · W_I`, and Richardson intervals.
- `RepresentationTheory.SplitReductiveFrobSplit.chevalleyParabolicSubgroup`,
  `chevalleyLeviSubgroup`, `chevalleyUnipotentRadical`,
  `chevalley_field_parabolic_bruhat_partition`, `sl3Parabolic_rootPartition_witness`: Chevalley
  subgroups over any commutative ring `A`, field Bruhat partition, and `SL_3`/`GL_3` witnesses.
-/

public section

namespace RepresentationTheory.SplitReductiveFrobSplit

universe u v w

/-! ### 1. Demazure–SGA3 Split Reductive Root Datum Packages -/

/-- A Demazure–SGA3 **based split reductive root datum** `(X, Φ, Y, Φ^∨)` together with a choice
of base `Δ = base.support`. Here `X` is the character lattice and `Y` is the cocharacter lattice,
assumed finitely generated (hence free by the perfect pairing), and `Φ` is a finite reduced root
system in `X`. We do **not** require `Φ` to span `X`, so non-semisimple reductive groups such as
`GL_n` and tori are included natively. -/
structure SplitReductiveRootDatumPkg (ι : Type u) (X : Type v) (Y : Type w)
    [AddCommGroup X] [AddCommGroup Y] where
  /-- The underlying integral root pairing `(X, Φ, Y, Φ^∨)`. -/
  datum : RootDatum ι X Y
  /-- The chosen base `Δ` of simple roots. -/
  base : datum.Base
  /-- Finiteness of the root indexing type. -/
  finite_idx : Finite ι
  /-- Reducedness of the root system (`±α` are the only integral multiples of `α` in `Φ`). -/
  reduced : datum.IsReduced
  /-- Finite generation of the character lattice `X`. -/
  finite_weight : Module.Finite ℤ X
  /-- Finite generation of the cocharacter lattice `Y`. -/
  finite_coweight : Module.Finite ℤ Y

attribute [ext] SplitReductiveRootDatumPkg

namespace SplitReductiveRootDatumPkg

section BasicAPI

variable {ι : Type u} {X : Type v} {Y : Type w} [AddCommGroup X] [AddCommGroup Y]
  (pkg : SplitReductiveRootDatumPkg ι X Y)

/-- Torsion-freeness of `X` follows from the perfect pairing. -/
theorem isTorsionFree_weight (pkg : SplitReductiveRootDatumPkg ι X Y) :
    Module.IsTorsionFree ℤ X :=
  have : Module.IsReflexive ℤ X := Module.IsReflexive.of_isPerfPair pkg.datum.toLinearMap
  Module.IsReflexive.to_isTorsionFree ℤ X

/-- Torsion-freeness of `Y` follows from the perfect pairing. -/
theorem isTorsionFree_coweight (pkg : SplitReductiveRootDatumPkg ι X Y) :
    Module.IsTorsionFree ℤ Y :=
  have : Module.IsReflexive ℤ Y := Module.IsReflexive.of_isPerfPair pkg.datum.toLinearMap.flip
  Module.IsReflexive.to_isTorsionFree ℤ Y

/-- The Weyl group `W` of a split reductive root datum package is finite. -/
theorem finite_weylGroup : Finite pkg.datum.weylGroup := by
  have := pkg.finite_idx; have := pkg.reduced
  exact RootPairing.finite_weylGroup_of_base pkg.datum pkg.base

/-- The canonical Coxeter system `(W, S)` on the Weyl group attached to `pkg.base`. -/
noncomputable def coxeterSystem : have := pkg.finite_idx
    CoxeterSystem (TauCeti.coxeterMatrixOfBase pkg.datum pkg.base) pkg.datum.weylGroup :=
  have := pkg.finite_idx; have := pkg.reduced; TauCeti.weylCoxeterSystem pkg.datum pkg.base

/-- Definitional characterization of `SplitReductiveRootDatumPkg.coxeterSystem`. -/
theorem coxeterSystem_def : have := pkg.finite_idx
    pkg.coxeterSystem = (have := pkg.finite_idx; have := pkg.reduced
      TauCeti.weylCoxeterSystem pkg.datum pkg.base) := by rw [coxeterSystem]

/-- The set of positive roots `Φ⁺` determined by `pkg.base`. -/
def posRoots : Set ι := TauCeti.posRoots pkg.datum pkg.base

/-- Membership in `pkg.posRoots` unfolds to `pkg.base.IsPos`. -/
@[simp, grind =] theorem mem_posRoots_iff {α : ι} : α ∈ pkg.posRoots ↔ pkg.base.IsPos α := by
  rw [posRoots, TauCeti.mem_posRoots]

/-- The set of negative roots `Φ⁻` determined by `pkg.base`. -/
def negRoots : Set ι := TauCeti.negRoots pkg.datum pkg.base

/-- Membership in `pkg.negRoots` unfolds to `¬ pkg.base.IsPos`. -/
@[simp, grind =] theorem mem_negRoots_iff {α : ι} : α ∈ pkg.negRoots ↔ ¬ pkg.base.IsPos α := by
  rw [negRoots, TauCeti.mem_negRoots]

/-- The finite set of positive roots `Φ⁺`. -/
noncomputable def posRootsFinset : Finset ι :=
  have := pkg.finite_idx; TauCeti.posRootsFinset pkg.datum pkg.base

/-- Definitional formula for `pkg.posRootsFinset`. -/
theorem posRootsFinset_def :
    pkg.posRootsFinset = (have := pkg.finite_idx; TauCeti.posRootsFinset pkg.datum pkg.base) := by
  rw [posRootsFinset]

/-- Membership in `pkg.posRootsFinset`. -/
@[simp, grind =] theorem mem_posRootsFinset_iff {α : ι} :
    α ∈ pkg.posRootsFinset ↔ pkg.base.IsPos α := by
  have := pkg.finite_idx; rw [posRootsFinset, TauCeti.mem_posRootsFinset, TauCeti.mem_posRoots]

/-- The `Finset` coercion of `pkg.posRootsFinset` equals `pkg.posRoots`. -/
@[simp, grind =] theorem coe_posRootsFinset : (pkg.posRootsFinset : Set ι) = pkg.posRoots := by
  ext α; simp

/-- The simple reflection in `pkg.datum.weylGroup` attached to `i : pkg.base.support`. -/
noncomputable def simpleReflection (i : pkg.base.support) : pkg.datum.weylGroup :=
  RootPairing.weylGroup.ofIdx pkg.datum (i : ι)

/-- Definitional formula for `simpleReflection`. -/
theorem simpleReflection_def (i : pkg.base.support) :
    pkg.simpleReflection i = RootPairing.weylGroup.ofIdx pkg.datum (i : ι) := by
  rw [simpleReflection]

/-- `pkg.coxeterSystem.simple i` equals `pkg.simpleReflection i`. -/
@[simp] theorem coxeterSystem_simple (i : pkg.base.support) :
    have := pkg.finite_idx; pkg.coxeterSystem.simple i = pkg.simpleReflection i := by
  have := pkg.finite_idx; have := pkg.reduced
  rw [coxeterSystem, simpleReflection, TauCeti.weylCoxeterSystem_simple]

/-- The **dual split reductive root datum** `(Y, Φ^∨, X, Φ)`. -/
@[expose] def dual : SplitReductiveRootDatumPkg ι Y X where
  datum := pkg.datum.flip; base := pkg.base.flip; finite_idx := pkg.finite_idx
  reduced := have := pkg.finite_idx; have := pkg.reduced; RootPairing.flip_isReduced pkg.datum
  finite_weight := pkg.finite_coweight; finite_coweight := pkg.finite_weight

/-- The underlying `RootDatum` of `pkg.dual` is `pkg.datum.flip`. -/
@[simp, grind =] theorem dual_datum : pkg.dual.datum = pkg.datum.flip := rfl

/-- The base of `pkg.dual` is `pkg.base.flip`. -/
@[simp, grind =] theorem dual_base : pkg.dual.base = pkg.dual_datum ▸ pkg.base.flip := rfl

/-- The simple-root support of `pkg.dual` equals the support of `pkg.base`. -/
theorem dual_base_support :
    (pkg.dual.base.support : Set ι) = (pkg.base.support : Set ι) :=
  congrArg (fun s : Finset ι ↦ (s : Set ι)) (RootPairing.Base.flip_support pkg.base)

/-- Taking `dual` twice recovers the original root datum. -/
theorem dual_dual_datum : pkg.dual.dual.datum = pkg.datum := by
  rw [dual_datum, dual_datum, RootPairing.flip_flip]

end BasicAPI

/-- The canonical split simply-connected semisimple root datum package for Dynkin type `t`. -/
@[expose] noncomputable def ofDynkinType (t : TauCeti.DynkinType) (ht : t.Valid) :
    SplitReductiveRootDatumPkg (Fin t.numRoots) (Fin t.rank → ℤ) (Fin t.rank → ℤ) where
  datum := t.simplyConnectedRootDatum ht; base := t.simplyConnectedBase ht
  finite_idx := inferInstance; reduced := TauCeti.DynkinType.isReduced_simplyConnectedRootDatum t ht
  finite_weight := inferInstance; finite_coweight := inferInstance

/-- The `datum` field of `ofDynkinType t ht` is `t.simplyConnectedRootDatum ht`. -/
@[simp, grind =] theorem ofDynkinType_datum (t : TauCeti.DynkinType) (ht : t.Valid) :
    (ofDynkinType t ht).datum = t.simplyConnectedRootDatum ht := rfl

/-- The `base` field of `ofDynkinType t ht` is `t.simplyConnectedBase ht`. -/
@[simp, grind =] theorem ofDynkinType_base (t : TauCeti.DynkinType) (ht : t.Valid) :
    (ofDynkinType t ht).base = t.simplyConnectedBase ht := rfl

section GLCoordinatePkg

private def glSimpleIdx (n : ℕ) (i : Fin (n - 1)) :
    TauCeti.SplitTorus.CoordinateRootIndex (Fin n) :=
  ⟨(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩), by simp [Fin.ext_iff]⟩

private lemma glSimpleIdx_injective (n : ℕ) : Function.Injective (glSimpleIdx n) := fun _ _ h ↦
  Fin.ext (congrArg (fun p : TauCeti.SplitTorus.CoordinateRootIndex (Fin n) ↦ p.1.1.1) h)

private def glSimpleFinset (n : ℕ) : Finset (TauCeti.SplitTorus.CoordinateRootIndex (Fin n)) :=
  Finset.univ.image (glSimpleIdx n)

private lemma mem_glSimpleFinset_iff (n : ℕ) (p : TauCeti.SplitTorus.CoordinateRootIndex (Fin n)) :
    p ∈ glSimpleFinset n ↔ ∃ i : Fin (n - 1), glSimpleIdx n i = p := by
  simp [glSimpleFinset]

private lemma glSimple_linearIndepOn (n : ℕ) :
    LinearIndepOn ℤ (TauCeti.SplitTorus.coordinateRootDatum (Fin n)).root
      (glSimpleFinset n : Set (TauCeti.SplitTorus.CoordinateRootIndex (Fin n))) := by
  rw [linearIndepOn_iff]; intro l hl hsum
  have hl_not : ∀ q ∉ glSimpleFinset n, l q = 0 := fun q hq ↦ by
    by_contra hnz; exact hq (hl (Finsupp.mem_support_iff.mpr hnz))
  have hcoeff : ∀ k : ℕ, (hk : k < n - 1) → l (glSimpleIdx n ⟨k, hk⟩) = 0 := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; have hev := congrArg (fun f : Fin n →₀ ℤ ↦ f ⟨k, by omega⟩) hsum
      rw [Finsupp.coe_zero, Pi.zero_apply, Finsupp.linearCombination_apply,
        Finsupp.sum_of_support_subset l (Finset.subset_univ _)
          (fun i a ↦ a • (TauCeti.SplitTorus.coordinateRootDatum (Fin n)).root i)
          (fun _ _ ↦ zero_smul _ _),
        Finset.sum_apply', Finset.sum_eq_single (glSimpleIdx n ⟨k, hk⟩)] at hev
      · rw [Finsupp.smul_apply, TauCeti.SplitTorus.coordinateRootDatum_root,
          TauCeti.SplitTorus.coordinateRoot_apply, smul_eq_mul] at hev
        simpa [glSimpleIdx, Fin.ext_iff] using hev
      · intro q _ hqne
        by_cases hq : q ∈ glSimpleFinset n
        · rcases (mem_glSimpleFinset_iff n q).mp hq with ⟨j, rfl⟩
          have hjk : j.1 ≠ k := fun h ↦ hqne (congrArg (glSimpleIdx n) (Fin.ext h))
          rcases lt_or_gt_of_ne hjk with hlt | hgt
          · rw [ih j.1 hlt (by omega), zero_smul, Finsupp.coe_zero, Pi.zero_apply]
          · rw [Finsupp.smul_apply, TauCeti.SplitTorus.coordinateRootDatum_root,
              TauCeti.SplitTorus.coordinateRoot_apply, smul_eq_mul]
            have h1 : (⟨k, by omega⟩ : Fin n) ≠ (glSimpleIdx n j).1.1 := by
              simp [glSimpleIdx, Fin.ext_iff]; omega
            have h2 : (⟨k, by omega⟩ : Fin n) ≠ (glSimpleIdx n j).1.2 := by
              simp [glSimpleIdx, Fin.ext_iff]; omega
            simp [h1, h2]
        · rw [hl_not q hq, zero_smul, Finsupp.coe_zero, Pi.zero_apply]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
  ext p; by_cases hp : p ∈ glSimpleFinset n
  · rcases (mem_glSimpleFinset_iff n p).mp hp with ⟨i, rfl⟩; simpa [Fin.eta] using hcoeff i.1 i.2
  · exact hl_not p hp

private lemma glSimple_pairing_le_zero (n : ℕ) :
    (glSimpleFinset n : Set (TauCeti.SplitTorus.CoordinateRootIndex (Fin n))).Pairwise
      fun p q ↦ (TauCeti.SplitTorus.coordinateRootDatum (Fin n)).pairingIn ℤ p q ≤ 0 := by
  intro p hp q hq hpq
  rcases (mem_glSimpleFinset_iff n p).mp hp with ⟨i, rfl⟩
  rcases (mem_glSimpleFinset_iff n q).mp hq with ⟨j, rfl⟩
  have hij : i ≠ j := fun h ↦ hpq (congrArg (glSimpleIdx n) h)
  have hpe : (TauCeti.SplitTorus.coordinateRootDatum (Fin n)).pairingIn ℤ
      (glSimpleIdx n i) (glSimpleIdx n j) =
      (TauCeti.SplitTorus.coordinateRootDatum (Fin n)).pairing
        (glSimpleIdx n i) (glSimpleIdx n j) := by
    simpa using (RootPairing.algebraMap_pairingIn
      (P := TauCeti.SplitTorus.coordinateRootDatum (Fin n)) (S := ℤ)
      (glSimpleIdx n i) (glSimpleIdx n j))
  rw [hpe, TauCeti.SplitTorus.coordinateRootDatum_pairing_apply]
  have h1 : (glSimpleIdx n i).1.1 ≠ (glSimpleIdx n j).1.1 := fun h ↦ by
    dsimp [glSimpleIdx] at h; exact hij (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
  have h2 : (glSimpleIdx n i).1.2 ≠ (glSimpleIdx n j).1.2 := fun h ↦ by
    have := congrArg (Fin.val : Fin n → ℕ) h; dsimp [glSimpleIdx] at this
    exact hij (Fin.ext (by omega))
  simp only [h1, h2, ↓reduceIte, zero_sub, sub_zero]; split_ifs <;> omega

private lemma glRoot_mem_span (n : ℕ) :
    ∀ p : TauCeti.SplitTorus.CoordinateRootIndex (Fin n),
      (TauCeti.SplitTorus.coordinateRootDatum (Fin n)).root p ∈
        Submodule.span ℤ ((TauCeti.SplitTorus.coordinateRootDatum (Fin n)).root ''
          (glSimpleFinset n : Set (TauCeti.SplitTorus.CoordinateRootIndex (Fin n)))) := by
  have hstep : ∀ a b : ℕ, (ha : a < n) → (hb : b < n) → a ≤ b →
      Finsupp.single (⟨a, ha⟩ : Fin n) (1 : ℤ) - Finsupp.single (⟨b, hb⟩ : Fin n) 1 ∈
        Submodule.span ℤ ((TauCeti.SplitTorus.coordinateRootDatum (Fin n)).root ''
          (glSimpleFinset n : Set (TauCeti.SplitTorus.CoordinateRootIndex (Fin n)))) := by
    intro a b ha hb hab; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
    induction d with
    | zero => simp
    | succ d ih =>
      have hmid : a + d < n := by omega
      have h2 : Finsupp.single (⟨a + d, hmid⟩ : Fin n) (1 : ℤ) -
          Finsupp.single (⟨a + d + 1, hb⟩ : Fin n) 1 ∈
          Submodule.span ℤ ((TauCeti.SplitTorus.coordinateRootDatum (Fin n)).root ''
            (glSimpleFinset n : Set (TauCeti.SplitTorus.CoordinateRootIndex (Fin n)))) := by
        apply Submodule.subset_span
        refine ⟨glSimpleIdx n ⟨a + d, by omega⟩,
          Finset.mem_coe.mpr ((mem_glSimpleFinset_iff n _).mpr ⟨_, rfl⟩), ?_⟩
        rw [TauCeti.SplitTorus.coordinateRootDatum_root, TauCeti.SplitTorus.coordinateRoot_def]; rfl
      have heq : Finsupp.single (⟨a, ha⟩ : Fin n) (1 : ℤ) -
          Finsupp.single (⟨a + (d + 1), hb⟩ : Fin n) 1 =
          (Finsupp.single (⟨a, ha⟩ : Fin n) (1 : ℤ) -
            Finsupp.single (⟨a + d, hmid⟩ : Fin n) 1) +
          (Finsupp.single (⟨a + d, hmid⟩ : Fin n) (1 : ℤ) -
            Finsupp.single (⟨a + d + 1, hb⟩ : Fin n) 1) := by
        have hfin : (⟨a + (d + 1), hb⟩ : Fin n) = ⟨a + d + 1, hb⟩ := by simp [Nat.add_assoc]
        rw [hfin]; abel
      rw [heq]; exact Submodule.add_mem _ (ih hmid) h2
  intro p; rw [TauCeti.SplitTorus.coordinateRootDatum_root, TauCeti.SplitTorus.coordinateRoot_def]
  rcases le_or_gt p.1.1.1 p.1.2.1 with hle | hgt
  · simpa [Fin.eta] using hstep p.1.1.1 p.1.2.1 p.1.1.2 p.1.2.2 hle
  · simpa [Fin.eta, neg_sub] using Submodule.neg_mem _
      (hstep p.1.2.1 p.1.1.1 p.1.2.2 p.1.1.2 hgt.le)

private lemma glCoroot_mem_span (n : ℕ) :
    ∀ p : TauCeti.SplitTorus.CoordinateRootIndex (Fin n),
      (TauCeti.SplitTorus.coordinateRootDatum (Fin n)).coroot p ∈
        Submodule.span ℤ ((TauCeti.SplitTorus.coordinateRootDatum (Fin n)).coroot ''
          (glSimpleFinset n : Set (TauCeti.SplitTorus.CoordinateRootIndex (Fin n)))) := by
  let coeMap : (Fin n →₀ ℤ) →ₗ[ℤ] (Fin n → ℤ) :=
    { toFun := fun f ↦ ⇑f, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hcor : ∀ q : TauCeti.SplitTorus.CoordinateRootIndex (Fin n),
      (TauCeti.SplitTorus.coordinateRootDatum (Fin n)).coroot q =
        coeMap ((TauCeti.SplitTorus.coordinateRootDatum (Fin n)).root q) := fun q ↦ by
    rw [TauCeti.SplitTorus.coordinateRootDatum_coroot,
      TauCeti.SplitTorus.coordinateRootDatum_root,
      ← TauCeti.SplitTorus.coe_coordinateRoot q.1.1 q.1.2]; rfl
  intro p; rw [hcor p]
  have hsub := Submodule.mem_map_of_mem (f := coeMap) (glRoot_mem_span n p)
  have himg : Submodule.map coeMap
      (Submodule.span ℤ ((TauCeti.SplitTorus.coordinateRootDatum (Fin n)).root ''
        (glSimpleFinset n : Set (TauCeti.SplitTorus.CoordinateRootIndex (Fin n))))) =
      Submodule.span ℤ ((TauCeti.SplitTorus.coordinateRootDatum (Fin n)).coroot ''
        (glSimpleFinset n : Set (TauCeti.SplitTorus.CoordinateRootIndex (Fin n)))) := by
    rw [Submodule.map_span, ← Set.image_comp]; congr 1; ext _
    simp only [Set.mem_image, Function.comp_apply, Finset.mem_coe]
    exact ⟨fun ⟨q, hq, h⟩ ↦ ⟨q, hq, (hcor q).trans h⟩,
      fun ⟨q, hq, h⟩ ↦ ⟨q, hq, (hcor q).symm.trans h⟩⟩
  rwa [himg] at hsub

/-- The standard upper-triangular base `Δ = {e_i - e_{i+1} : 0 ≤ i < n - 1}` for the `GL_n`
coordinate root datum `TauCeti.SplitTorus.coordinateRootDatum (Fin n)`. -/
noncomputable def glCoordinateBase (n : ℕ) :
    (TauCeti.SplitTorus.coordinateRootDatum (Fin n)).Base :=
  RootPairing.Base.mkOfPairwiseLEZero (TauCeti.SplitTorus.coordinateRootDatum (Fin n))
    (glSimple_linearIndepOn n) (glSimple_pairing_le_zero n) (glCoroot_mem_span n)
    (glRoot_mem_span n)

/-- The split reductive (non-semisimple for `n ≥ 1`) root datum package of `GL_n` over `ℤ`. -/
noncomputable def glCoordinatePkg (n : ℕ) :
    SplitReductiveRootDatumPkg (TauCeti.SplitTorus.CoordinateRootIndex (Fin n))
      (Fin n →₀ ℤ) (Fin n → ℤ) where
  datum := TauCeti.SplitTorus.coordinateRootDatum (Fin n)
  base := glCoordinateBase n
  finite_idx := inferInstance; reduced := inferInstance
  finite_weight := inferInstance; finite_coweight := inferInstance

/-- The `datum` field of `glCoordinatePkg n` is `TauCeti.SplitTorus.coordinateRootDatum (Fin n)`. -/
@[simp, grind =] theorem glCoordinatePkg_datum (n : ℕ) :
    (glCoordinatePkg n).datum = TauCeti.SplitTorus.coordinateRootDatum (Fin n) := by
  rw [glCoordinatePkg]

end GLCoordinatePkg

end SplitReductiveRootDatumPkg

/-! ### 2. Parabolic Subsets, Symmetric Levi Root Subsystems, and Unipotent Radical Roots -/

section ParabolicLeviUnipotent

variable {ι : Type u} {X : Type v} {Y : Type w} [AddCommGroup X] [AddCommGroup Y]
  (pkg : SplitReductiveRootDatumPkg ι X Y) (I : Set pkg.base.support)

/-- The **Levi root subsystem** `Φ_I ⊆ Φ` generated by `I ⊆ Δ`. -/
def parabolicLeviRoots : Set ι :=
  {α : ι | pkg.datum.root α ∈ AddSubgroup.closure (pkg.datum.root '' (Subtype.val '' I))}

/-- Definitional formula for `parabolicLeviRoots`. -/
theorem parabolicLeviRoots_def : parabolicLeviRoots pkg I =
    {α : ι | pkg.datum.root α ∈ AddSubgroup.closure (pkg.datum.root '' (Subtype.val '' I))} := by
  rw [parabolicLeviRoots]

/-- Membership in `parabolicLeviRoots pkg I` in terms of `Submodule.span ℤ`. -/
theorem mem_parabolicLeviRoots_iff_mem_span {α : ι} : α ∈ parabolicLeviRoots pkg I ↔
    pkg.datum.root α ∈ Submodule.span ℤ (pkg.datum.root '' (Subtype.val '' I)) := by
  rw [parabolicLeviRoots_def, Set.mem_ofPred_eq, ← Submodule.span_int_eq_addSubgroupClosure]; rfl

/-- Positive Levi roots `Φ_I⁺ = Φ⁺ ∩ Φ_I`. -/
def parabolicLeviPosRoots : Set ι := pkg.posRoots ∩ parabolicLeviRoots pkg I

/-- Membership in `parabolicLeviPosRoots`. -/
@[simp, grind =] theorem mem_parabolicLeviPosRoots_iff {α : ι} :
    α ∈ parabolicLeviPosRoots pkg I ↔ pkg.base.IsPos α ∧ α ∈ parabolicLeviRoots pkg I := by
  rw [parabolicLeviPosRoots, Set.mem_inter_iff, pkg.mem_posRoots_iff]

/-- Negative Levi roots `Φ_I⁻ = Φ⁻ ∩ Φ_I`. -/
def parabolicLeviNegRoots : Set ι := pkg.negRoots ∩ parabolicLeviRoots pkg I

/-- Membership in `parabolicLeviNegRoots`. -/
@[simp, grind =] theorem mem_parabolicLeviNegRoots_iff {α : ι} :
    α ∈ parabolicLeviNegRoots pkg I ↔ ¬ pkg.base.IsPos α ∧ α ∈ parabolicLeviRoots pkg I := by
  rw [parabolicLeviNegRoots, Set.mem_inter_iff, pkg.mem_negRoots_iff]

/-- The **unipotent radical positive root set** `Φ⁺ \ Φ_I`. -/
def parabolicUnipotentRoots : Set ι := pkg.posRoots \ parabolicLeviRoots pkg I

/-- Membership in `parabolicUnipotentRoots`. -/
@[simp, grind =] theorem mem_parabolicUnipotentRoots_iff {α : ι} :
    α ∈ parabolicUnipotentRoots pkg I ↔ pkg.base.IsPos α ∧ α ∉ parabolicLeviRoots pkg I := by
  rw [parabolicUnipotentRoots, Set.mem_sdiff, pkg.mem_posRoots_iff]

/-- The opposite unipotent radical negative root set `Φ⁻ \ Φ_I`. -/
def parabolicNegUnipotentRoots : Set ι := pkg.negRoots \ parabolicLeviRoots pkg I

/-- Membership in `parabolicNegUnipotentRoots`. -/
@[simp, grind =] theorem mem_parabolicNegUnipotentRoots_iff {α : ι} :
    α ∈ parabolicNegUnipotentRoots pkg I ↔ ¬ pkg.base.IsPos α ∧ α ∉ parabolicLeviRoots pkg I := by
  rw [parabolicNegUnipotentRoots, Set.mem_sdiff, pkg.mem_negRoots_iff]

/-- Every simple root in `I` belongs to `Φ_I`. -/
theorem simple_mem_parabolicLeviRoots {i : pkg.base.support} (hi : i ∈ I) :
    (i : ι) ∈ parabolicLeviRoots pkg I := by
  rw [parabolicLeviRoots_def, Set.mem_ofPred_eq]
  exact AddSubgroup.subset_closure ⟨i.1, ⟨i, hi, rfl⟩, rfl⟩

/-- Monotonicity of `parabolicLeviRoots` in the subset `I`. -/
theorem parabolicLeviRoots_mono {I J : Set pkg.base.support} (hIJ : I ⊆ J) :
    parabolicLeviRoots pkg I ⊆ parabolicLeviRoots pkg J := fun _ hα ↦ by
  rw [parabolicLeviRoots_def, Set.mem_ofPred_eq] at hα ⊢
  exact AddSubgroup.closure_mono (Set.image_mono (Set.image_mono hIJ)) hα

/-- Antitonicity of `parabolicUnipotentRoots` in `I`. -/
theorem parabolicUnipotentRoots_anti {I J : Set pkg.base.support} (hIJ : I ⊆ J) :
    parabolicUnipotentRoots pkg J ⊆ parabolicUnipotentRoots pkg I := fun _ h ↦ by
  rw [mem_parabolicUnipotentRoots_iff] at h ⊢
  exact ⟨h.1, fun hmem ↦ h.2 (parabolicLeviRoots_mono pkg hIJ hmem)⟩

/-- `parabolicLeviRoots pkg ∅ = ∅` since `0` is not a root. -/
@[simp] theorem parabolicLeviRoots_empty :
    parabolicLeviRoots pkg (∅ : Set pkg.base.support) = ∅ := by
  ext α; simp only [parabolicLeviRoots_def, Set.mem_ofPred_eq, Set.image_empty,
    AddSubgroup.closure_empty, AddSubgroup.mem_bot, Set.mem_empty_iff_false, iff_false]
  exact pkg.datum.ne_zero α

/-- `parabolicLeviRoots pkg Set.univ = Set.univ`. -/
@[simp] theorem parabolicLeviRoots_univ :
    parabolicLeviRoots pkg (Set.univ : Set pkg.base.support) = Set.univ := by
  ext α; simp only [Set.mem_univ, iff_true]; rw [mem_parabolicLeviRoots_iff_mem_span]
  have himg : (Subtype.val '' (Set.univ : Set pkg.base.support) : Set ι) =
      (pkg.base.support : Set ι) := by ext j; simp
  rw [himg]; exact pkg.base.root_mem_span_int α

/-- **Symmetry of `Φ_I`**: `-α ∈ Φ_I` iff `α ∈ Φ_I`. -/
@[simp] theorem reflectionPerm_self_mem_parabolicLeviRoots_iff {α : ι} :
    pkg.datum.reflectionPerm α α ∈ parabolicLeviRoots pkg I ↔ α ∈ parabolicLeviRoots pkg I := by
  simp only [parabolicLeviRoots_def, Set.mem_ofPred_eq, RootPairing.root_reflectionPerm,
    RootPairing.reflection_apply_self, AddSubgroup.neg_mem_iff]

/-- **Additive closure of `Φ_I`**: if `α, β ∈ Φ_I` and `root γ = root α + root β`, then
`γ ∈ Φ_I`. -/
theorem add_mem_parabolicLeviRoots {α β γ : ι} (hα : α ∈ parabolicLeviRoots pkg I)
    (hβ : β ∈ parabolicLeviRoots pkg I) (hγ : pkg.datum.root γ =
      pkg.datum.root α + pkg.datum.root β) : γ ∈ parabolicLeviRoots pkg I := by
  rw [parabolicLeviRoots_def, Set.mem_ofPred_eq] at hα hβ ⊢
  rw [hγ]; exact AddSubgroup.add_mem _ hα hβ

/-- **Reflection closure of `Φ_I`**: if `α, β ∈ Φ_I`, then `reflectionPerm α β ∈ Φ_I`. -/
theorem reflectionPerm_mem_parabolicLeviRoots {α β : ι} (hα : α ∈ parabolicLeviRoots pkg I)
    (hβ : β ∈ parabolicLeviRoots pkg I) :
    pkg.datum.reflectionPerm α β ∈ parabolicLeviRoots pkg I := by
  rw [parabolicLeviRoots_def, Set.mem_ofPred_eq] at hα hβ ⊢
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply]
  exact AddSubgroup.sub_mem _ hβ (AddSubgroup.zsmul_mem _ hα _)

/-- Simple-root basis coordinate characterization of `Φ_I`: a root `α` lies in `Φ_I` iff all
coordinates outside `I` in `pkg.base.toWeightBasisInt` vanish. -/
theorem mem_parabolicLeviRoots_iff_forall_repr_eq_zero {α : ι} : α ∈ parabolicLeviRoots pkg I ↔
    ∀ j : pkg.base.support, j ∉ I →
      pkg.base.toWeightBasisInt.repr (pkg.datum.rootSpanMem ℤ α) j = 0 := by
  rw [mem_parabolicLeviRoots_iff_mem_span]
  let B := pkg.base.toWeightBasisInt
  constructor
  · intro hmem j hj
    have hsub : Submodule.span ℤ (pkg.datum.root '' (Subtype.val '' I)) ≤
        (Submodule.span ℤ (B '' I)).map (pkg.datum.rootSpan ℤ).subtype := by
      refine Submodule.span_le.mpr ?_; rintro x ⟨r, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨B k, Submodule.subset_span ⟨k, hk, rfl⟩, pkg.base.coe_toWeightBasisInt_apply k⟩
    obtain ⟨y, hyI, hy_eq⟩ := Submodule.mem_map.mp (hsub hmem)
    have hy_eq' : y = pkg.datum.rootSpanMem ℤ α := Subtype.ext hy_eq
    rw [← hy_eq']; clear hmem hsub hy_eq hy_eq'
    induction hyI using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨k, hk, rfl⟩
      have hne : k ≠ j := fun h ↦ hj (h ▸ hk)
      rw [B.repr_self]; exact Finsupp.single_eq_of_ne hne.symm
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [hx]
  · intro hzero
    have hsum : ∑ j : pkg.base.support, B.repr (pkg.datum.rootSpanMem ℤ α) j • B j =
        pkg.datum.rootSpanMem ℤ α := B.sum_repr _
    have hcoe := congrArg (fun v : pkg.datum.rootSpan ℤ ↦ (v : X)) hsum
    simp only [Submodule.coe_sum, SetLike.val_smul] at hcoe
    have hcoe' : (∑ j : pkg.base.support,
        B.repr (pkg.datum.rootSpanMem ℤ α) j • pkg.datum.root (j : ι)) = pkg.datum.root α := by
      simpa only [B, pkg.base.coe_toWeightBasisInt_apply] using hcoe
    rw [← hcoe']
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hj : j ∈ I
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.1, ⟨j, hj, rfl⟩, rfl⟩)
    · rw [hzero j hj, zero_smul]; exact Submodule.zero_mem _

/-- A simple root `i : pkg.base.support` lies in `Φ_I` iff `i ∈ I`. -/
@[simp] theorem simple_mem_parabolicLeviRoots_iff {i : pkg.base.support} :
    (i : ι) ∈ parabolicLeviRoots pkg I ↔ i ∈ I := by
  constructor
  · intro hi; by_contra hnot
    have h0 := (mem_parabolicLeviRoots_iff_forall_repr_eq_zero pkg I).mp hi i hnot
    have heq : pkg.datum.rootSpanMem ℤ (i : ι) = pkg.base.toWeightBasisInt i :=
      Subtype.ext (pkg.base.coe_toWeightBasisInt_apply i).symm
    have h1 : pkg.base.toWeightBasisInt.repr (pkg.datum.rootSpanMem ℤ (i : ι)) i = 1 := by
      rw [heq, pkg.base.toWeightBasisInt.repr_self, Finsupp.single_eq_same]
    omega
  · exact simple_mem_parabolicLeviRoots pkg I

/-- Coordinates in `pkg.base.toWeightBasisInt` of a non-negative integer combination of simple
roots recover the coefficients. -/
theorem repr_toWeightBasisInt_eq_of_natSum {α : ι} {f : ι → ℕ}
    (hroot : pkg.datum.root α = ∑ j ∈ pkg.base.support, f j • pkg.datum.root j)
    (j : pkg.base.support) :
    pkg.base.toWeightBasisInt.repr (pkg.datum.rootSpanMem ℤ α) j = (f j.1 : ℤ) := by
  have hspan : pkg.datum.rootSpanMem ℤ α =
      ∑ k : pkg.base.support, (f k.1 : ℤ) • pkg.base.toWeightBasisInt k := by
    apply Subtype.ext
    have hval : (pkg.datum.rootSpanMem ℤ α : X) = pkg.datum.root α := rfl
    rw [hval, Submodule.coe_sum]
    simp_rw [SetLike.val_smul, pkg.base.coe_toWeightBasisInt_apply, natCast_zsmul]
    rw [hroot, ← Finset.sum_coe_sort pkg.base.support]
  rw [hspan, map_sum]; simp_rw [map_zsmul, pkg.base.toWeightBasisInt.repr_self]
  rw [Finset.sum_apply', Finset.sum_eq_single j]
  · rw [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · intro k _ hkj; rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hkj.symm, smul_eq_mul, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- A positive root `α ∈ Φ⁺` lies in `Φ_I` iff `root α` is a non-negative integer combination
of `{root i | i ∈ I}`. -/
theorem pos_mem_parabolicLeviRoots_iff_mem_closure {α : ι} (hα : pkg.base.IsPos α) :
    α ∈ parabolicLeviRoots pkg I ↔
      pkg.datum.root α ∈ AddSubmonoid.closure (pkg.datum.root '' (Subtype.val '' I)) := by
  constructor
  · intro hlevi
    obtain ⟨f, _, hroot⟩ := TauCeti.exists_root_eq_sum_nat_of_mem_posRoots pkg.datum pkg.base
      ((TauCeti.mem_posRoots pkg.datum pkg.base α).mpr hα)
    rw [hroot, ← Finset.sum_coe_sort pkg.base.support]
    refine AddSubmonoid.sum_mem _ fun j _ ↦ ?_
    by_cases hj : j ∈ I
    · refine AddSubmonoid.nsmul_mem _ ?_ (f j.1)
      exact AddSubmonoid.subset_closure ⟨j.1, ⟨j, hj, rfl⟩, rfl⟩
    · have hz := (mem_parabolicLeviRoots_iff_forall_repr_eq_zero pkg I).mp hlevi j hj
      rw [repr_toWeightBasisInt_eq_of_natSum pkg hroot j] at hz
      rw [Int.ofNat.inj hz, zero_nsmul]; exact AddSubmonoid.zero_mem _
  · intro hmem; rw [parabolicLeviRoots_def, Set.mem_ofPred_eq]
    exact (AddSubmonoid.closure_le.mpr fun _ hx ↦ AddSubgroup.subset_closure hx) hmem

/-- **Positivity of Levi-coordinates on `Φ⁺`**: for every positive root `α`, every basis coordinate
in `pkg.base.toWeightBasisInt` is non-negative. -/
theorem repr_nonneg_of_isPos {α : ι} (hα : pkg.base.IsPos α) (j : pkg.base.support) :
    0 ≤ pkg.base.toWeightBasisInt.repr (pkg.datum.rootSpanMem ℤ α) j := by
  obtain ⟨f, _, hroot⟩ := TauCeti.exists_root_eq_sum_nat_of_mem_posRoots pkg.datum pkg.base
    ((TauCeti.mem_posRoots pkg.datum pkg.base α).mpr hα)
  rw [repr_toWeightBasisInt_eq_of_natSum pkg hroot j]; exact Int.natCast_nonneg _

/-- **Ideal property of `Φ⁺ \ Φ_I` (left)**: adding any positive root to a unipotent-radical
root stays in `Φ⁺ \ Φ_I`. -/
theorem add_mem_parabolicUnipotentRoots_left {α β γ : ι}
    (hα : α ∈ parabolicUnipotentRoots pkg I) (hβ : β ∈ pkg.posRoots)
    (hγ : pkg.datum.root γ = pkg.datum.root α + pkg.datum.root β) :
    γ ∈ parabolicUnipotentRoots pkg I := by
  rw [mem_parabolicUnipotentRoots_iff] at hα ⊢
  have hβpos := (pkg.mem_posRoots_iff).mp hβ
  have hγpos := (TauCeti.mem_posRoots pkg.datum pkg.base γ).mp
    (TauCeti.add_mem_posRoots pkg.datum pkg.base
      ((TauCeti.mem_posRoots pkg.datum pkg.base α).mpr hα.1)
      ((TauCeti.mem_posRoots pkg.datum pkg.base β).mpr hβpos) hγ)
  refine ⟨hγpos, fun hγI ↦ hα.2 ?_⟩
  rw [mem_parabolicLeviRoots_iff_forall_repr_eq_zero] at hγI ⊢; intro j hj
  have hsum : pkg.datum.rootSpanMem ℤ γ =
      pkg.datum.rootSpanMem ℤ α + pkg.datum.rootSpanMem ℤ β := Subtype.ext hγ
  have h0 := hγI j hj; rw [hsum, map_add, Finsupp.add_apply] at h0
  have ha := repr_nonneg_of_isPos pkg hα.1 j; have hb := repr_nonneg_of_isPos pkg hβpos j; omega

/-- **Ideal property of `Φ⁺ \ Φ_I` (right)**: adding a unipotent-radical root to any positive
root stays in `Φ⁺ \ Φ_I`. -/
theorem add_mem_parabolicUnipotentRoots_right {α β γ : ι}
    (hα : α ∈ pkg.posRoots) (hβ : β ∈ parabolicUnipotentRoots pkg I)
    (hγ : pkg.datum.root γ = pkg.datum.root α + pkg.datum.root β) :
    γ ∈ parabolicUnipotentRoots pkg I :=
  add_mem_parabolicUnipotentRoots_left pkg I hβ hα (hγ.trans (add_comm _ _))

/-- The **parabolic Weyl subgroup** `W_I ≤ W` generated by `{s_i | i ∈ I}`. -/
noncomputable def parabolicWeylSubgroup : Subgroup pkg.datum.weylGroup :=
  have := pkg.finite_idx; pkg.coxeterSystem.parabolic I

/-- Definitional formula for `parabolicWeylSubgroup`. -/
theorem parabolicWeylSubgroup_def :
    have := pkg.finite_idx; parabolicWeylSubgroup pkg I = pkg.coxeterSystem.parabolic I := by
  rw [parabolicWeylSubgroup]

/-- Membership criterion for `parabolicWeylSubgroup`: `W_I ≤ H ↔ ∀ i ∈ I, s_i ∈ H`. -/
theorem parabolicWeylSubgroup_le_iff {H : Subgroup pkg.datum.weylGroup} :
    parabolicWeylSubgroup pkg I ≤ H ↔ ∀ i ∈ I, pkg.simpleReflection i ∈ H := by
  have := pkg.finite_idx; rw [parabolicWeylSubgroup_def, pkg.coxeterSystem.parabolic_le_iff]
  simp_rw [pkg.coxeterSystem_simple]

/-- **`W_I`-invariance of `Φ_I`**: every `w ∈ W_I` permutes `Φ_I`. -/
theorem weylGroupToPerm_mem_parabolicLeviRoots_iff {w : pkg.datum.weylGroup}
    (hw : w ∈ parabolicWeylSubgroup pkg I) (α : ι) :
    pkg.datum.weylGroupToPerm w α ∈ parabolicLeviRoots pkg I ↔ α ∈ parabolicLeviRoots pkg I := by
  let H : Subgroup pkg.datum.weylGroup :=
    { carrier := {v | ∀ β, pkg.datum.weylGroupToPerm v β ∈ parabolicLeviRoots pkg I ↔
        β ∈ parabolicLeviRoots pkg I}
      one_mem' := fun β ↦ by simp
      mul_mem' := fun hx hy β ↦ by rw [map_mul, Equiv.Perm.mul_apply]; exact (hx _).trans (hy β)
      inv_mem' := fun {x} hx β ↦ by
        have h' := hx (pkg.datum.weylGroupToPerm x⁻¹ β)
        rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
          Equiv.Perm.one_apply] at h'; exact h'.symm }
  refine (parabolicWeylSubgroup_le_iff pkg I (H := H)).mpr (fun i hi β ↦ ?_) hw α
  rw [pkg.simpleReflection_def, RootPairing.weylGroupToPerm_ofIdx_apply]
  refine ⟨fun h ↦ ?_,
    reflectionPerm_mem_parabolicLeviRoots pkg I (simple_mem_parabolicLeviRoots pkg I hi)⟩
  simpa [RootPairing.reflectionPerm_self] using
    reflectionPerm_mem_parabolicLeviRoots pkg I (simple_mem_parabolicLeviRoots pkg I hi) h

/-- **`W_I`-stability of `Φ⁺ \ Φ_I`**: every `w ∈ W_I` stabilizes the unipotent radical root set
`Φ⁺ \ Φ_I`. -/
theorem weylGroupToPerm_mem_parabolicUnipotentRoots_iff {w : pkg.datum.weylGroup}
    (hw : w ∈ parabolicWeylSubgroup pkg I) (α : ι) :
    pkg.datum.weylGroupToPerm w α ∈ parabolicUnipotentRoots pkg I ↔
      α ∈ parabolicUnipotentRoots pkg I := by
  let H : Subgroup pkg.datum.weylGroup :=
    { carrier := {v | ∀ β, pkg.datum.weylGroupToPerm v β ∈ parabolicUnipotentRoots pkg I ↔
        β ∈ parabolicUnipotentRoots pkg I}
      one_mem' := fun β ↦ by simp
      mul_mem' := fun hx hy β ↦ by rw [map_mul, Equiv.Perm.mul_apply]; exact (hx _).trans (hy β)
      inv_mem' := fun {x} hx β ↦ by
        have h' := hx (pkg.datum.weylGroupToPerm x⁻¹ β)
        rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
          Equiv.Perm.one_apply] at h'; exact h'.symm }
  refine (parabolicWeylSubgroup_le_iff pkg I (H := H)).mpr (fun i hi β ↦ ?_) hw α
  have := pkg.finite_idx; have := pkg.reduced
  have hlevi := weylGroupToPerm_mem_parabolicLeviRoots_iff pkg I
    ((parabolicWeylSubgroup_def pkg I) ▸ pkg.coxeterSystem.simple_mem_parabolic hi) β
  rw [pkg.coxeterSystem_simple] at hlevi
  rw [pkg.simpleReflection_def, RootPairing.weylGroupToPerm_ofIdx_apply] at hlevi ⊢
  simp only [mem_parabolicUnipotentRoots_iff, hlevi]
  refine and_congr_left fun hnot ↦ ?_
  have hne : β ≠ i.1 := fun heq ↦ hnot (by rw [heq]; exact simple_mem_parabolicLeviRoots pkg I hi)
  have hne' : pkg.datum.reflectionPerm i.1 β ≠ i.1 := fun heq ↦
    hnot (hlevi.mp (by rw [heq]; exact simple_mem_parabolicLeviRoots pkg I hi))
  have hmem := TauCeti.reflectionPerm_mem_posRoots_diff_singleton_iff pkg.datum pkg.base i.2 β
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, TauCeti.mem_posRoots] at hmem
  exact ⟨fun h1 ↦ (hmem.mp ⟨h1, hne'⟩).1, fun h1 ↦ (hmem.mpr ⟨h1, hne⟩).1⟩

/-- Every positive Levi root `α ∈ Φ_I⁺` has its coroot `α^∨` in the `ℤ`-span of `{i^∨ | i ∈ I}`.
-/
theorem coroot_mem_span_of_mem_parabolicLeviPosRoots {α : ι}
    (hα : α ∈ parabolicLeviPosRoots pkg I) :
    pkg.datum.coroot α ∈ Submodule.span ℤ (pkg.datum.coroot '' (Subtype.val '' I)) := by
  have := pkg.finite_idx; have := pkg.reduced; have := RootPairing.flip_isReduced pkg.datum
  obtain ⟨hpos, hlevi⟩ := (mem_parabolicLeviPosRoots_iff pkg I).mp hα
  suffices hmain : ∀ n : ℕ, ∀ β : ι, pkg.base.IsPos β → β ∈ parabolicLeviRoots pkg I →
      (pkg.base.height β).toNat ≤ n →
      pkg.datum.coroot β ∈ Submodule.span ℤ (pkg.datum.coroot '' (Subtype.val '' I)) from
    hmain (pkg.base.height α).toNat α hpos hlevi le_rfl
  intro n; induction n with
  | zero =>
    intro β hβpos _ hht
    obtain ⟨f, _, hfroot⟩ := TauCeti.exists_root_eq_sum_nat_of_mem_posRoots pkg.datum pkg.base
      ((TauCeti.mem_posRoots pkg.datum pkg.base β).mpr hβpos)
    have hfpos : 0 < ∑ j ∈ pkg.base.support, f j := by
      by_contra h0; exact pkg.datum.ne_zero β (by
        rw [hfroot]; exact Finset.sum_eq_zero fun j hj ↦ by
          rw [Finset.sum_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h0) j hj, zero_smul])
    have hht_eq : pkg.base.height β = ∑ j ∈ pkg.base.support, (f j : ℤ) :=
      pkg.base.height_eq_sum (by simpa [natCast_zsmul] using hfroot)
    have hht_ge : (1 : ℤ) ≤ pkg.base.height β := by
      rw [hht_eq]; have : (∑ j ∈ pkg.base.support, (f j : ℤ)) =
        ((∑ j ∈ pkg.base.support, f j : ℕ) : ℤ) := by push_cast; rfl
      rw [this]; exact_mod_cast hfpos
    omega
  | succ n ih =>
    intro β hβpos hβlevi hht
    have hβflip : pkg.base.flip.IsPos β :=
      (RootPairing.Base.isPos_flip_iff (P := pkg.datum) (b := pkg.base) β).mpr hβpos
    obtain ⟨j, hj_supp, hj_pair⟩ := hβflip.exists_mem_support_pos_pairingIn
    have hj_supp' : j ∈ pkg.base.support := pkg.base.flip_support ▸ hj_supp
    have hpair_eq : pkg.datum.flip.pairingIn ℤ j β = pkg.datum.pairing β j := by
      simpa [RootPairing.pairing_flip] using
        (RootPairing.algebraMap_pairingIn (P := pkg.datum.flip) (S := ℤ) j β)
    have hjI : (⟨j, hj_supp'⟩ : pkg.base.support) ∈ I := by
      by_contra hj_not
      obtain ⟨f, _, hfroot⟩ := TauCeti.exists_root_eq_sum_nat_of_mem_posRoots pkg.datum pkg.base
        ((TauCeti.mem_posRoots pkg.datum pkg.base β).mpr hβpos)
      have hf_zero : ∀ k : pkg.base.support, k ∉ I → f k.1 = 0 := fun k hk ↦ by
        have hz := (mem_parabolicLeviRoots_iff_forall_repr_eq_zero pkg I).mp hβlevi k hk
        rw [repr_toWeightBasisInt_eq_of_natSum pkg hfroot k] at hz; exact Int.ofNat.inj hz
      have hle0 : pkg.datum.toLinearMap (pkg.datum.root β) (pkg.datum.coroot j) ≤ 0 := by
        rw [hfroot, map_sum, LinearMap.sum_apply]; refine Finset.sum_nonpos fun k hk ↦ ?_
        simp only [map_nsmul, LinearMap.smul_apply, RootPairing.root_coroot_eq_pairing]
        by_cases hkI : (⟨k, hk⟩ : pkg.base.support) ∈ I
        · have hple := pkg.base.pairingIn_le_zero_of_ne
            (fun heq ↦ by subst heq; exact hj_not hkI) hk hj_supp'
          have hp_eq : pkg.datum.pairingIn ℤ k j = pkg.datum.pairing k j := by
            simpa using (RootPairing.algebraMap_pairingIn (P := pkg.datum) (S := ℤ) k j)
          rw [hp_eq] at hple; exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) hple
        · rw [hf_zero ⟨k, hk⟩ hkI]; simp
      have hpair_le : pkg.datum.pairing β j ≤ 0 := hle0; rw [← hpair_eq] at hpair_le; omega
    by_cases hβj : β = j
    · subst hβj; exact Submodule.subset_span ⟨β, ⟨⟨β, hj_supp'⟩, hjI, rfl⟩, rfl⟩
    · set β' := pkg.datum.reflectionPerm j β
      have hpair_pos : 0 < pkg.datum.pairing β j := by rw [← hpair_eq]; exact hj_pair
      have hht_eq : pkg.base.height β' = pkg.base.height β - pkg.datum.pairing β j := by
        have hr : pkg.datum.root β' =
            pkg.datum.root β + (-pkg.datum.pairing β j) • pkg.datum.root j := by
          rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root, sub_eq_add_neg,
            neg_smul]
        rw [pkg.base.height_add_zsmul hr, pkg.base.height_one_of_mem_support hj_supp',
          smul_eq_mul, mul_one, ← sub_eq_add_neg]
      have ihβ' := ih β' (hβpos.reflectionPerm hj_supp' hβj)
        (reflectionPerm_mem_parabolicLeviRoots pkg I (simple_mem_parabolicLeviRoots pkg I hjI)
          hβlevi) (by omega)
      have hcor : pkg.datum.coroot β =
          pkg.datum.coroot β' - pkg.datum.pairing j β' • pkg.datum.coroot j := by
        rw [← pkg.datum.reflectionPerm_self j β, RootPairing.coroot_reflectionPerm,
          RootPairing.coreflection_apply_coroot]
      rw [hcor]; exact Submodule.sub_mem _ ihβ'
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, ⟨⟨j, hj_supp'⟩, hjI, rfl⟩, rfl⟩))

/-- Every Levi root `α ∈ Φ_I` has its coroot `α^∨` in the `ℤ`-span of `{i^∨ | i ∈ I}`. -/
theorem coroot_mem_span_of_mem_parabolicLeviRoots {α : ι}
    (hα : α ∈ parabolicLeviRoots pkg I) :
    pkg.datum.coroot α ∈ Submodule.span ℤ (pkg.datum.coroot '' (Subtype.val '' I)) := by
  rcases TauCeti.mem_posRoots_or_mem_negRoots pkg.datum pkg.base α with hpos | hneg
  · exact coroot_mem_span_of_mem_parabolicLeviPosRoots pkg I
      ((mem_parabolicLeviPosRoots_iff pkg I).mpr ⟨(TauCeti.mem_posRoots _ _ _).mp hpos, hα⟩)
  · have hpos' : pkg.base.IsPos (pkg.datum.reflectionPerm α α) :=
      (TauCeti.mem_posRoots pkg.datum pkg.base _).mp
        ((TauCeti.reflectionPerm_self_mem_posRoots_iff_mem_negRoots pkg.datum pkg.base α).mpr hneg)
    have hsp := coroot_mem_span_of_mem_parabolicLeviPosRoots pkg I
      ((mem_parabolicLeviPosRoots_iff pkg I).mpr
        ⟨hpos', (reflectionPerm_self_mem_parabolicLeviRoots_iff pkg I).mpr hα⟩)
    rw [RootPairing.coroot_reflectionPerm, RootPairing.coreflection_apply_self] at hsp
    exact (Submodule.neg_mem_iff _).mp hsp

private def parabolicLeviDatum :
    RootDatum {α : ι // α ∈ parabolicLeviRoots pkg I} X Y where
  toLinearMap := pkg.datum.toLinearMap
  isPerfPair_toLinearMap := pkg.datum.isPerfPair_toLinearMap
  root := (Function.Embedding.subtype _).trans pkg.datum.root
  coroot := (Function.Embedding.subtype _).trans pkg.datum.coroot
  root_coroot_two := fun α ↦ pkg.datum.root_coroot_two α.1
  reflectionPerm := fun α ↦ Equiv.subtypeEquiv (pkg.datum.reflectionPerm α.1)
    (fun _ ↦ ⟨reflectionPerm_mem_parabolicLeviRoots pkg I α.2, fun h ↦ by
      simpa [RootPairing.reflectionPerm_self] using
        reflectionPerm_mem_parabolicLeviRoots pkg I α.2 h⟩)
  reflectionPerm_root := fun α β ↦ pkg.datum.reflectionPerm_root α.1 β.1
  reflectionPerm_coroot := fun α β ↦ pkg.datum.reflectionPerm_coroot α.1 β.1

/-- **Levi root subdatum `parabolicLeviPkg pkg I`**: the actual split reductive root datum
`(X, Φ_I, Y, Φ_I^∨)` sharing the ambient lattices `(X, Y)` of `pkg` with base `I`. -/
noncomputable def parabolicLeviPkg :
    SplitReductiveRootDatumPkg {α : ι // α ∈ parabolicLeviRoots pkg I} X Y where
  datum := parabolicLeviDatum pkg I
  base := by
    classical
    have := pkg.finite_idx
    have _ : Fintype {α : ι // α ∈ parabolicLeviRoots pkg I} := Fintype.ofFinite _
    let supp : Finset {α : ι // α ∈ parabolicLeviRoots pkg I} :=
      Finset.univ.filter fun α ↦ α.1 ∈ Subtype.val '' I
    have himg : (Subtype.val '' (supp : Set {α : ι // α ∈ parabolicLeviRoots pkg I})) ⊆
        (pkg.base.support : Set ι) := by
      rintro _ ⟨α, hα, rfl⟩
      rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hα)).2 with ⟨i, _, hi⟩; exact hi ▸ i.2
    have himg_supp : (Subtype.val '' (supp : Set {α : ι // α ∈ parabolicLeviRoots pkg I})) =
        Subtype.val '' I := by
      ext r; refine ⟨fun ⟨α, hα, h⟩ ↦ h ▸ (Finset.mem_filter.mp (Finset.mem_coe.mp hα)).2, ?_⟩
      rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i.1, simple_mem_parabolicLeviRoots pkg I hi⟩,
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hi, rfl⟩⟩), rfl⟩
    refine
      { support := supp
        linearIndepOn_root :=
          (pkg.base.linearIndepOn_root.mono himg).comp_of_image Subtype.val_injective.injOn
        linearIndepOn_coroot :=
          (pkg.base.linearIndepOn_coroot.mono himg).comp_of_image Subtype.val_injective.injOn
        root_mem_or_neg_mem := fun α ↦ by
          change pkg.datum.root α.1 ∈ AddSubmonoid.closure _ ∨
            -pkg.datum.root α.1 ∈ AddSubmonoid.closure _
          have himgR : ((parabolicLeviDatum pkg I).root ''
              (supp : Set {α : ι // α ∈ parabolicLeviRoots pkg I})) =
              pkg.datum.root '' (Subtype.val '' I) := by
            change (pkg.datum.root ∘ Subtype.val) '' _ = _; rw [Set.image_comp, himg_supp]
          rw [himgR]
          rcases pkg.base.root_mem_or_neg_mem α.1 with hpos | hneg
          · exact Or.inl ((pos_mem_parabolicLeviRoots_iff_mem_closure pkg I
              ((pkg.base.isPos_iff_root_mem_closure).mpr hpos)).mp α.2)
          · have hneg_root : pkg.datum.root (pkg.datum.reflectionPerm α.1 α.1) =
                -pkg.datum.root α.1 := by
              rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
            have hpos' : pkg.base.IsPos (pkg.datum.reflectionPerm α.1 α.1) :=
              (pkg.base.isPos_iff_root_mem_closure).mpr (hneg_root ▸ hneg)
            exact Or.inr (hneg_root ▸ (pos_mem_parabolicLeviRoots_iff_mem_closure pkg I hpos').mp
              ((reflectionPerm_self_mem_parabolicLeviRoots_iff pkg I).mpr α.2))
        coroot_mem_or_neg_mem := fun α ↦ by
          change pkg.datum.coroot α.1 ∈ AddSubmonoid.closure _ ∨
            -pkg.datum.coroot α.1 ∈ AddSubmonoid.closure _
          have himgC : ((parabolicLeviDatum pkg I).coroot ''
              (supp : Set {α : ι // α ∈ parabolicLeviRoots pkg I})) =
              pkg.datum.coroot '' (Subtype.val '' I) := by
            change (pkg.datum.coroot ∘ Subtype.val) '' _ = _; rw [Set.image_comp, himg_supp]
          rw [himgC]; have := pkg.reduced; have := RootPairing.flip_isReduced pkg.datum
          let Idual : Set pkg.dual.base.support :=
            {j | (⟨j.1, Finset.mem_coe.mp (pkg.dual_base_support ▸ Finset.mem_coe.mpr j.2)⟩ :
              pkg.base.support) ∈ I}
          have himg_dual : (Subtype.val '' Idual : Set ι) = Subtype.val '' I := by
            ext r; refine ⟨fun ⟨j, hj, h⟩ ↦ ⟨⟨j.1,
              Finset.mem_coe.mp (pkg.dual_base_support ▸ Finset.mem_coe.mpr j.2)⟩, hj, h⟩,
              fun ⟨i, hi, h⟩ ↦ ⟨⟨i.1,
                Finset.mem_coe.mp (pkg.dual_base_support.symm ▸ Finset.mem_coe.mpr i.2)⟩, hi, h⟩⟩
          have hcor_pos : ∀ β : ι, pkg.base.IsPos β → β ∈ parabolicLeviRoots pkg I →
              pkg.datum.coroot β ∈
                AddSubmonoid.closure (pkg.datum.coroot '' (Subtype.val '' I)) := by
            intro β hβpos hβlevi
            have hβdual_pos : pkg.dual.base.IsPos β := by
              rw [pkg.dual_base]
              exact (RootPairing.Base.isPos_flip_iff (P := pkg.datum) (b := pkg.base) β).mpr hβpos
            have hroot_all : ∀ y, pkg.dual.datum.root y = pkg.datum.coroot y := fun y ↦ by
              rw [pkg.dual_datum]; rfl
            have himgR_dual : (pkg.dual.datum.root '' (Subtype.val '' Idual)) =
                pkg.datum.coroot '' (Subtype.val '' I) := by
              rw [himg_dual]; ext x; simp only [Set.mem_image]
              exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, (hroot_all y).symm.trans h⟩,
                fun ⟨y, hy, h⟩ ↦ ⟨y, hy, (hroot_all y).trans h⟩⟩
            have hβdual_levi : β ∈ parabolicLeviRoots pkg.dual Idual := by
              rw [mem_parabolicLeviRoots_iff_mem_span, hroot_all β, himgR_dual]
              exact coroot_mem_span_of_mem_parabolicLeviPosRoots pkg I
                ((mem_parabolicLeviPosRoots_iff pkg I).mpr ⟨hβpos, hβlevi⟩)
            have hcl := (pos_mem_parabolicLeviRoots_iff_mem_closure pkg.dual Idual hβdual_pos).mp
              hβdual_levi
            rw [hroot_all β, himgR_dual] at hcl; exact hcl
          rcases TauCeti.mem_posRoots_or_mem_negRoots pkg.datum pkg.base α.1 with hpos | hneg
          · exact Or.inl (hcor_pos α.1 ((TauCeti.mem_posRoots pkg.datum pkg.base α.1).mp hpos) α.2)
          · have hpos' : pkg.base.IsPos (pkg.datum.reflectionPerm α.1 α.1) :=
              (TauCeti.mem_posRoots pkg.datum pkg.base _).mp
                ((TauCeti.reflectionPerm_self_mem_posRoots_iff_mem_negRoots pkg.datum pkg.base
                  α.1).mpr hneg)
            have hcor : -pkg.datum.coroot α.1 =
                pkg.datum.coroot (pkg.datum.reflectionPerm α.1 α.1) := by
              rw [RootPairing.coroot_reflectionPerm, RootPairing.coreflection_apply_self]
            exact Or.inr (hcor ▸ hcor_pos _ hpos'
              ((reflectionPerm_self_mem_parabolicLeviRoots_iff pkg I).mpr α.2)) }
  finite_idx := by have := pkg.finite_idx; exact Subtype.finite
  reduced := by
    have := pkg.reduced; refine ⟨fun {α β} hαβ ↦ ?_⟩
    rcases (pkg.reduced).eq_or_eq_neg (i := α.1) (j := β.1) hαβ with heq | hneg
    · exact Or.inl heq
    · exact Or.inr hneg
  finite_weight := pkg.finite_weight
  finite_coweight := pkg.finite_coweight

/-- **Parabolic Levi–Unipotent Root Partition Theorem**: for any split reductive root datum
`pkg` and standard parabolic subset `I ⊆ Δ`,
1. `Φ` partitions disjointly into `Φ_I ⊔ (Φ⁺ \ Φ_I) ⊔ (Φ⁻ \ Φ_I)`, and `Φ⁺ = Φ_I⁺ ⊔ (Φ⁺ \ Φ_I)`;
2. `Φ_I` is symmetric (`-Φ_I = Φ_I`), closed under root addition and Levi reflections, and
   contains `i` iff `i ∈ I`;
3. `Φ⁺ \ Φ_I` is closed under root addition with `Φ⁺`;
4. every `w ∈ W_I` stabilizes both `Φ_I` and `Φ⁺ \ Φ_I`. -/
theorem parabolicSubset_leviUnipotent_rootPartition :
    (parabolicLeviRoots pkg I ∪ parabolicUnipotentRoots pkg I ∪
        parabolicNegUnipotentRoots pkg I = Set.univ) ∧
      Disjoint (parabolicLeviRoots pkg I) (parabolicUnipotentRoots pkg I) ∧
      Disjoint (parabolicLeviRoots pkg I) (parabolicNegUnipotentRoots pkg I) ∧
      Disjoint (parabolicUnipotentRoots pkg I) (parabolicNegUnipotentRoots pkg I) ∧
      (parabolicLeviPosRoots pkg I ∪ parabolicUnipotentRoots pkg I = pkg.posRoots) ∧
      Disjoint (parabolicLeviPosRoots pkg I) (parabolicUnipotentRoots pkg I) ∧
      (∀ α, pkg.datum.reflectionPerm α α ∈ parabolicLeviRoots pkg I ↔
        α ∈ parabolicLeviRoots pkg I) ∧
      (∀ α ∈ parabolicLeviRoots pkg I, ∀ β ∈ parabolicLeviRoots pkg I,
        pkg.datum.reflectionPerm α β ∈ parabolicLeviRoots pkg I) ∧
      (∀ α β γ, α ∈ parabolicLeviRoots pkg I → β ∈ parabolicLeviRoots pkg I →
        pkg.datum.root γ = pkg.datum.root α + pkg.datum.root β → γ ∈ parabolicLeviRoots pkg I) ∧
      (∀ α ∈ parabolicUnipotentRoots pkg I, ∀ β ∈ pkg.posRoots, ∀ γ,
        pkg.datum.root γ = pkg.datum.root α + pkg.datum.root β →
        γ ∈ parabolicUnipotentRoots pkg I) ∧
      (∀ w ∈ parabolicWeylSubgroup pkg I, ∀ α,
        (pkg.datum.weylGroupToPerm w α ∈ parabolicLeviRoots pkg I ↔
          α ∈ parabolicLeviRoots pkg I) ∧
        (pkg.datum.weylGroupToPerm w α ∈ parabolicUnipotentRoots pkg I ↔
          α ∈ parabolicUnipotentRoots pkg I)) := by
  refine ⟨?_, Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1,
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1,
    Set.disjoint_left.mpr fun _ h1 h2 ↦
      (pkg.mem_negRoots_iff.mp h2.1) (pkg.mem_posRoots_iff.mp h1.1),
    ?_, Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2,
    fun _ ↦ reflectionPerm_self_mem_parabolicLeviRoots_iff pkg I,
    fun _ hα _ hβ ↦ reflectionPerm_mem_parabolicLeviRoots pkg I hα hβ,
    fun _ _ _ hα hβ hγ ↦ add_mem_parabolicLeviRoots pkg I hα hβ hγ,
    fun _ hα _ hβ _ hγ ↦ add_mem_parabolicUnipotentRoots_left pkg I hα hβ hγ,
    fun _ hw α ↦ ⟨weylGroupToPerm_mem_parabolicLeviRoots_iff pkg I hw α,
      weylGroupToPerm_mem_parabolicUnipotentRoots_iff pkg I hw α⟩⟩
  · ext α; simp only [Set.mem_union, mem_parabolicUnipotentRoots_iff,
      mem_parabolicNegUnipotentRoots_iff, Set.mem_univ, iff_true]
    by_cases h1 : α ∈ parabolicLeviRoots pkg I
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : pkg.base.IsPos α; exacts [Or.inl (Or.inr ⟨h2, h1⟩), Or.inr ⟨h2, h1⟩]
  · ext α; simp only [Set.mem_union, mem_parabolicLeviPosRoots_iff, mem_parabolicUnipotentRoots_iff,
      SplitReductiveRootDatumPkg.mem_posRoots_iff]
    exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦ by
      by_cases h1 : α ∈ parabolicLeviRoots pkg I; exacts [Or.inl ⟨h, h1⟩, Or.inr ⟨h, h1⟩]⟩

end ParabolicLeviUnipotent

/-! ### 3. Minimal Parabolic Weyl Representatives, Length Factorization, and Bruhat Intervals -/

section ParabolicBruhat

variable {ι : Type u} {X : Type v} {Y : Type w} [AddCommGroup X] [AddCommGroup Y]
  (pkg : SplitReductiveRootDatumPkg ι X Y) (I : Set pkg.base.support)

/-- The set `W^I` of minimal-length right coset representatives for `W / W_I`. -/
def parabolicMinimalCosetReps : Set pkg.datum.weylGroup :=
  have := pkg.finite_idx; {u : pkg.datum.weylGroup | pkg.coxeterSystem.IsMinimalCosetRep I u}

/-- Membership in `parabolicMinimalCosetReps`. -/
@[simp] theorem mem_parabolicMinimalCosetReps_iff {u : pkg.datum.weylGroup} :
    u ∈ parabolicMinimalCosetReps pkg I ↔
      have := pkg.finite_idx; pkg.coxeterSystem.IsMinimalCosetRep I u := by
  rw [parabolicMinimalCosetReps]; rfl

/-- The set `^I W` of minimal-length left coset representatives for `W_I \ W`. -/
def parabolicLeftMinimalCosetReps : Set pkg.datum.weylGroup :=
  have := pkg.finite_idx; {v | ∀ i ∈ I, ¬ pkg.coxeterSystem.IsLeftDescent v i}

/-- Membership in `parabolicLeftMinimalCosetReps`. -/
@[simp] theorem mem_parabolicLeftMinimalCosetReps_iff {v : pkg.datum.weylGroup} :
    v ∈ parabolicLeftMinimalCosetReps pkg I ↔
      have := pkg.finite_idx; ∀ i ∈ I, ¬ pkg.coxeterSystem.IsLeftDescent v i := by
  rw [parabolicLeftMinimalCosetReps]; rfl

/-- Root-positivity characterization of `W^I`: `u ∈ W^I` iff `u` maps every `α_i` (`i ∈ I`)
into `Φ⁺`. -/
theorem mem_parabolicMinimalCosetReps_iff_forall_isPos {u : pkg.datum.weylGroup} :
    u ∈ parabolicMinimalCosetReps pkg I ↔
      ∀ i ∈ I, pkg.base.IsPos (pkg.datum.weylGroupToPerm u (i : ι)) := by
  have := pkg.finite_idx; have := pkg.reduced
  rw [mem_parabolicMinimalCosetReps_iff, CoxeterSystem.isMinimalCosetRep_iff]
  refine forall₂_congr fun i _ ↦ ?_
  rw [CoxeterSystem.IsRightDescent, pkg.coxeterSystem_simple, pkg.simpleReflection_def,
    pkg.coxeterSystem_def, TauCeti.length_weylCoxeterSystem_eq, TauCeti.length_weylCoxeterSystem_eq,
    TauCeti.ncard_inversions_mul_ofIdx_lt_iff pkg.datum pkg.base u
      (pkg.base.isPos_of_mem_support i.2), TauCeti.mem_inversions]
  simp [pkg.base.isPos_of_mem_support i.2]

/-- Every `u ∈ W^I` sends every positive Levi root `α ∈ Φ_I⁺` into `Φ⁺`. -/
theorem forall_mem_posRoots_of_mem_parabolicMinimalCosetReps {u : pkg.datum.weylGroup}
    (hu : u ∈ parabolicMinimalCosetReps pkg I) {α : ι} (hα : α ∈ parabolicLeviPosRoots pkg I) :
    pkg.base.IsPos (pkg.datum.weylGroupToPerm u α) := by
  have hpos := (mem_parabolicMinimalCosetReps_iff_forall_isPos pkg I).mp hu
  have hα' := (mem_parabolicLeviPosRoots_iff pkg I).mp hα
  have hmem := (pos_mem_parabolicLeviRoots_iff_mem_closure pkg I hα'.1).mp hα'.2
  rw [pkg.base.isPos_iff_root_mem_closure, ← RootPairing.weylGroup_apply_root]
  have hcl : ∀ v ∈ AddSubmonoid.closure (pkg.datum.root '' (Subtype.val '' I)),
      u • v ∈ AddSubmonoid.closure (pkg.datum.root '' (pkg.base.support : Set ι)) := by
    intro v hv; induction hv using AddSubmonoid.closure_induction with
    | mem x hx => rcases hx with ⟨r, ⟨i, hi, rfl⟩, rfl⟩; rw [RootPairing.weylGroup_apply_root]
                  exact (pkg.base.isPos_iff_root_mem_closure).mp (hpos i hi)
    | zero => rw [smul_zero]; exact AddSubmonoid.zero_mem _
    | add x y _ _ hx hy => rw [smul_add]; exact AddSubmonoid.add_mem _ hx hy
  exact hcl (pkg.datum.root α) hmem

/-- The **parabolic Bruhat / Richardson interval** `[u, v]^I`. -/
def parabolicBruhatInterval (u v : pkg.datum.weylGroup) : Set pkg.datum.weylGroup :=
  have := pkg.finite_idx
  {x | x ∈ parabolicMinimalCosetReps pkg I ∧
    pkg.coxeterSystem.BruhatLE u x ∧ pkg.coxeterSystem.BruhatLE x v}

/-- Membership in `parabolicBruhatInterval`. -/
@[simp] theorem mem_parabolicBruhatInterval_iff {u v x : pkg.datum.weylGroup} :
    x ∈ parabolicBruhatInterval pkg I u v ↔
      have := pkg.finite_idx; x ∈ parabolicMinimalCosetReps pkg I ∧
        pkg.coxeterSystem.BruhatLE u x ∧ pkg.coxeterSystem.BruhatLE x v := by
  rw [parabolicBruhatInterval]; rfl

/-- The longest element `w₀ ∈ W` of a split reductive root datum package. -/
noncomputable def longestWeylElement : pkg.datum.weylGroup :=
  have := pkg.finite_idx; have := pkg.reduced; TauCeti.longestElement pkg.datum pkg.base

/-- Length characterization of `pkg.longestWeylElement`: `ℓ(u * w₀) + ℓ(u) = ℓ(w₀)`. -/
theorem longestWeylElement_length_spec (u : pkg.datum.weylGroup) :
    (have := pkg.finite_idx; pkg.coxeterSystem).length (u * longestWeylElement pkg) +
      (have := pkg.finite_idx; pkg.coxeterSystem).length u =
        (have := pkg.finite_idx; pkg.coxeterSystem).length (longestWeylElement pkg) := by
  have := pkg.finite_idx; have := pkg.reduced
  rw [longestWeylElement, pkg.coxeterSystem_def, TauCeti.length_weylCoxeterSystem_eq,
    TauCeti.length_weylCoxeterSystem_eq, TauCeti.length_weylCoxeterSystem_eq,
    TauCeti.ncard_inversions_mul_longestElement_add_ncard_inversions,
    TauCeti.ncard_inversions_longestElement]

/-- The **maximal minimal-length coset representative** `w₀^I ∈ W^I`. -/
noncomputable def parabolicMaxCosetRep : pkg.datum.weylGroup :=
  have := pkg.finite_idx; pkg.coxeterSystem.minimalCosetRep I (longestWeylElement pkg)

/-- `parabolicMaxCosetRep` lies in `W^I` and is Bruhat-maximal in `W^I`. -/
theorem parabolicMaxCosetRep_spec :
    parabolicMaxCosetRep pkg I ∈ parabolicMinimalCosetReps pkg I ∧
      ∀ u ∈ parabolicMinimalCosetReps pkg I,
        (have := pkg.finite_idx; pkg.coxeterSystem).BruhatLE u (parabolicMaxCosetRep pkg I) := by
  have := pkg.finite_idx
  refine ⟨by rw [parabolicMaxCosetRep, mem_parabolicMinimalCosetReps_iff]; exact
    pkg.coxeterSystem.isMinimalCosetRep_minimalCosetRep I _, fun u hu ↦ ?_⟩
  have hlong : pkg.coxeterSystem.IsLongest (longestWeylElement pkg) := by
    rw [CoxeterSystem.isLongest_iff]; exact longestWeylElement_length_spec pkg
  have hmin := (hlong.bruhatLE u).minimalCosetRep I
  have hu' : pkg.coxeterSystem.IsMinimalCosetRep I u :=
    (mem_parabolicMinimalCosetReps_iff pkg I).mp hu
  rw [parabolicMaxCosetRep]; rwa [hu'.minimalCosetRep_eq] at hmin

/-- **Parabolic Bruhat Minimal-Coset & Length-Additive Factorization Theorem**:
unique length-additive right/left factorizations `W = W^I · W_I = W_I · ^I W`, Bruhat minimality
of `W^I` in cosets `u W_I`, order preservation of `minimalCosetRep I`, and finiteness/order
bounds on parabolic Richardson intervals `[u, v]^I`. -/
theorem parabolicBruhat_minimalCoset_lengthDecomp :
    (∀ w : pkg.datum.weylGroup,
      ∃! p : pkg.datum.weylGroup × pkg.datum.weylGroup,
        p.1 ∈ parabolicMinimalCosetReps pkg I ∧ p.2 ∈ parabolicWeylSubgroup pkg I ∧
        w = p.1 * p.2 ∧ (have := pkg.finite_idx; pkg.coxeterSystem).length w =
          (have := pkg.finite_idx; pkg.coxeterSystem).length p.1 +
            (have := pkg.finite_idx; pkg.coxeterSystem).length p.2) ∧
    (∀ w : pkg.datum.weylGroup,
      ∃! p : pkg.datum.weylGroup × pkg.datum.weylGroup,
        p.1 ∈ parabolicWeylSubgroup pkg I ∧ p.2 ∈ parabolicLeftMinimalCosetReps pkg I ∧
        w = p.1 * p.2 ∧ (have := pkg.finite_idx; pkg.coxeterSystem).length w =
          (have := pkg.finite_idx; pkg.coxeterSystem).length p.1 +
            (have := pkg.finite_idx; pkg.coxeterSystem).length p.2) ∧
    (∀ u ∈ parabolicMinimalCosetReps pkg I, ∀ v ∈ parabolicWeylSubgroup pkg I,
      (have := pkg.finite_idx; pkg.coxeterSystem).BruhatLE u (u * v)) ∧
    (∀ v w : pkg.datum.weylGroup, (have := pkg.finite_idx; pkg.coxeterSystem).BruhatLE v w →
      (have := pkg.finite_idx; pkg.coxeterSystem).BruhatLE
        ((have := pkg.finite_idx; pkg.coxeterSystem).minimalCosetRep I v)
        ((have := pkg.finite_idx; pkg.coxeterSystem).minimalCosetRep I w)) ∧
    (∀ u ∈ parabolicMinimalCosetReps pkg I, ∀ v ∈ parabolicMinimalCosetReps pkg I,
      (parabolicBruhatInterval pkg I u v).Finite ∧
      ((parabolicBruhatInterval pkg I u v).Nonempty ↔
        (have := pkg.finite_idx; pkg.coxeterSystem).BruhatLE u v) ∧
      (∀ x ∈ parabolicBruhatInterval pkg I u v,
        (have := pkg.finite_idx; pkg.coxeterSystem).length u ≤
          (have := pkg.finite_idx; pkg.coxeterSystem).length x ∧
        (have := pkg.finite_idx; pkg.coxeterSystem).length x ≤
          (have := pkg.finite_idx; pkg.coxeterSystem).length v)) := by
  have := pkg.finite_idx; have := pkg.finite_weylGroup
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w; obtain ⟨⟨u, v⟩, ⟨hu, hv, hw⟩, huniq⟩ :=
      pkg.coxeterSystem.existsUnique_isMinimalCosetRep_mul I w
    rw [← mem_parabolicMinimalCosetReps_iff pkg I] at hu
    rw [← parabolicWeylSubgroup_def pkg I] at hv
    refine ⟨(u, v), ⟨hu, hv, hw, by
      rw [hw]; exact pkg.coxeterSystem.length_mul_of_isMinimalCosetRep
        ((mem_parabolicMinimalCosetReps_iff pkg I).mp hu)
        ((parabolicWeylSubgroup_def pkg I) ▸ hv)⟩, ?_⟩
    rintro ⟨u', v'⟩ ⟨hu', hv', hw', _⟩; exact huniq (u', v')
      ⟨(mem_parabolicMinimalCosetReps_iff pkg I).mp hu', (parabolicWeylSubgroup_def pkg I) ▸ hv',
        hw'⟩
  · intro w; obtain ⟨⟨v, u⟩, ⟨hv, hu, hw⟩, huniq⟩ :=
      pkg.coxeterSystem.existsUnique_mem_parabolic_mul I w
    rw [← parabolicWeylSubgroup_def pkg I] at hv
    rw [← mem_parabolicLeftMinimalCosetReps_iff pkg I] at hu
    refine ⟨(v, u), ⟨hv, hu, hw, by
      rw [hw]; exact pkg.coxeterSystem.length_mul_of_forall_not_isLeftDescent
        ((parabolicWeylSubgroup_def pkg I) ▸ hv)
        ((mem_parabolicLeftMinimalCosetReps_iff pkg I).mp hu)⟩, ?_⟩
    rintro ⟨v', u'⟩ ⟨hv', hu', hw', _⟩; exact huniq (v', u')
      ⟨(parabolicWeylSubgroup_def pkg I) ▸ hv', (mem_parabolicLeftMinimalCosetReps_iff pkg I).mp
      hu',
        hw'⟩
  · intro u hu v hv; rw [parabolicWeylSubgroup_def] at hv
    exact CoxeterSystem.IsMinimalCosetRep.bruhatLE_mul pkg.coxeterSystem
      ((mem_parabolicMinimalCosetReps_iff pkg I).mp hu) hv
  · intro v w hvw; exact hvw.minimalCosetRep I
  · intro u hu v hv
    refine ⟨Set.toFinite _, ⟨fun ⟨x, hx⟩ ↦ ((mem_parabolicBruhatInterval_iff pkg I).mp hx).2.1.trans
        ((mem_parabolicBruhatInterval_iff pkg I).mp hx).2.2,
      fun huv ↦ ⟨u, (mem_parabolicBruhatInterval_iff pkg I).mpr
        ⟨hu, pkg.coxeterSystem.bruhatLE_refl u, huv⟩⟩⟩,
      fun x hx ↦ let hx' := (mem_parabolicBruhatInterval_iff pkg I).mp hx
        ⟨hx'.2.1.length_le, hx'.2.2.length_le⟩⟩

end ParabolicBruhat

/-! ### 4. Chevalley Flag-Scheme Parabolic Subgroups Over Arbitrary Commutative Rings -/

section ChevalleyParabolic

variable {t : TauCeti.DynkinType} {ht : t.Valid}
  (D : TauCeti.DynkinType.ChevalleyDatum t ht)
  (I : Set (SplitReductiveRootDatumPkg.ofDynkinType t ht).base.support)

/-- The **Chevalley Levi subgroup** `L_I(A) ≤ G(A)` over a commutative ring `A`. -/
noncomputable def chevalleyLeviSubgroup (A : Type v) [CommRing A] : Subgroup (D.points A) :=
  (D.torusPoints A).range ⊔
    ⨆ γ ∈ parabolicLeviRoots (SplitReductiveRootDatumPkg.ofDynkinType t ht) I,
      (D.rootSubgroupPoints γ A).range

/-- The **Chevalley unipotent radical** `U_I(A) ≤ G(A)` over a commutative ring `A`. -/
noncomputable def chevalleyUnipotentRadical (A : Type v) [CommRing A] : Subgroup (D.points A) :=
  ⨆ γ ∈ parabolicUnipotentRoots (SplitReductiveRootDatumPkg.ofDynkinType t ht) I,
    (D.rootSubgroupPoints γ A).range

/-- The **standard Chevalley parabolic subgroup** `P_I(A) ≤ G(A)` over a commutative ring `A`. -/
noncomputable def chevalleyParabolicSubgroup (A : Type v) [CommRing A] : Subgroup (D.points A) :=
  D.borelSubgroup A ⊔
    ⨆ γ ∈ parabolicLeviRoots (SplitReductiveRootDatumPkg.ofDynkinType t ht) I,
      (D.rootSubgroupPoints γ A).range

/-- The Borel subgroup `B(A)` is contained in `P_I(A)`. -/
theorem borelSubgroup_le_chevalleyParabolicSubgroup (A : Type v) [CommRing A] :
    D.borelSubgroup A ≤ chevalleyParabolicSubgroup D I A := le_sup_left

/-- The Levi subgroup `L_I(A)` is contained in `P_I(A)`. -/
theorem chevalleyLeviSubgroup_le_chevalleyParabolicSubgroup (A : Type v) [CommRing A] :
    chevalleyLeviSubgroup D I A ≤ chevalleyParabolicSubgroup D I A :=
  sup_le_sup (D.range_torusPoints_le_borelSubgroup A) le_rfl

/-- The unipotent radical `U_I(A)` is contained in `P_I(A)`. -/
theorem chevalleyUnipotentRadical_le_chevalleyParabolicSubgroup (A : Type v) [CommRing A] :
    chevalleyUnipotentRadical D I A ≤ chevalleyParabolicSubgroup D I A := by
  refine iSup₂_le fun γ hγ ↦ ?_
  have hpos_rat : γ ∈ TauCeti.posRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
    rw [TauCeti.DynkinType.posRoots_rationalRootSystem]; exact hγ.1
  have hle_pos : (D.rootSubgroupPoints γ A).range ≤ D.positivePoints A := by
    rw [D.positivePoints_eq_iSup A]; exact le_iSup₂_of_le γ hpos_rat le_rfl
  exact hle_pos.trans ((D.positivePoints_le_borelSubgroup A).trans
    (borelSubgroup_le_chevalleyParabolicSubgroup D I A))

/-- **Levi–unipotent generation of `P_I(A)` over arbitrary commutative base rings `A`**:
`L_I(A) ⊔ U_I(A) = P_I(A)`. -/
theorem chevalleyLeviSubgroup_sup_chevalleyUnipotentRadical (A : Type v) [CommRing A] :
    chevalleyLeviSubgroup D I A ⊔ chevalleyUnipotentRadical D I A =
      chevalleyParabolicSubgroup D I A := by
  apply le_antisymm
  · exact sup_le (chevalleyLeviSubgroup_le_chevalleyParabolicSubgroup D I A)
      (chevalleyUnipotentRadical_le_chevalleyParabolicSubgroup D I A)
  · refine sup_le ?_ (le_sup_of_le_left le_sup_right)
    rw [D.borelSubgroup_def, D.positivePoints_eq_iSup]
    refine sup_le ?_ (le_sup_of_le_left le_sup_left)
    refine iSup₂_le fun γ hγ ↦ ?_
    rw [TauCeti.DynkinType.posRoots_rationalRootSystem] at hγ
    by_cases hlevi : γ ∈ parabolicLeviRoots (SplitReductiveRootDatumPkg.ofDynkinType t ht) I
    · exact le_sup_of_le_left (le_sup_of_le_right (le_iSup₂_of_le γ hlevi le_rfl))
    · exact le_sup_of_le_right (le_iSup₂_of_le γ ⟨hγ, hlevi⟩ le_rfl)

/-- **Base-change functoriality of `P_I`**: any commutative ring homomorphism `φ : A →+* B` maps
`P_I(A)` into `P_I(B)`. -/
theorem map_chevalleyParabolicSubgroup_le {A : Type v} {B : Type w} [CommRing A] [CommRing B]
    (φ : A →+* B) :
    (chevalleyParabolicSubgroup D I A).map
        ((D.pointsPresentation A).map (D.pointsPresentation B) φ) ≤
      chevalleyParabolicSubgroup D I B := by
  rw [chevalleyParabolicSubgroup, Subgroup.map_sup]
  refine sup_le ((D.map_borelSubgroup_le A φ).trans le_sup_left) ?_
  simp_rw [Subgroup.map_iSup]
  refine iSup₂_le fun γ hγ ↦ le_sup_of_le_right (le_trans ?_ (le_iSup₂_of_le γ hγ le_rfl))
  rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩; rw [D.map_rootSubgroupPoints]
  exact ⟨Multiplicative.ofAdd (φ (Multiplicative.toAdd u)), rfl⟩

/-- **Field-fiber parabolic Bruhat cellular stratification**: over any field `k`, letting `J_I`
be the simple reflections of `D.titsSystem k` indexed by `I`, the extended elementary Chevalley
flag quotient `G_ext(k) / P_I(k)` decomposes as a pairwise disjoint union of Schubert cells
indexed by the minimal coset representatives of `J_I`, and `(D.titsSystem k).standardParabolic J_I`
is contained in `chevalleyParabolicSubgroup D I k`. -/
theorem chevalley_field_parabolic_bruhat_partition (k : Type v) [Field k] :
    let T := D.titsSystem k
    let J : Set T.simple := {s | ∃ i ∈ I, D.titsSimpleReflection k
      ((t.simpleSupportEquivSimplyConnectedBase ht).symm i) = s.1}
    (∀ g ∈ T.standardParabolic J, (g : D.points k) ∈ chevalleyParabolicSubgroup D I k) ∧
      (∀ w : T.WeylGroup, ∃! w₀ : T.WeylGroup,
        w⁻¹ * w₀ ∈ T.coxeterSystem.parabolic J ∧ T.coxeterSystem.IsMinimalCosetRep J w₀) ∧
      (⋃ w : {w : T.WeylGroup // T.coxeterSystem.IsMinimalCosetRep J w},
        QuotientGroup.mk '' T.bruhatCell w.1 : Set (D.extendedElementarySubgroup k ⧸
          T.standardParabolic J)) = Set.univ ∧
      Pairwise (Function.onFun Disjoint fun w :
        {w : T.WeylGroup // T.coxeterSystem.IsMinimalCosetRep J w} ↦
          (QuotientGroup.mk '' T.bruhatCell w.1 : Set (D.extendedElementarySubgroup k ⧸
            T.standardParabolic J))) := by
  intro T J
  refine ⟨?_, T.existsUnique_isMinimalCosetRep_coset J, ?_, ?_⟩
  · intro g hg
    have hP : T.standardParabolic J ≤
        (chevalleyParabolicSubgroup D I k).subgroupOf (D.extendedElementarySubgroup k) := by
      rw [T.standardParabolic_le_iff]
      have hB : ∀ b ∈ T.subgroupB, (b : D.points k) ∈ chevalleyParabolicSubgroup D I k :=
        fun b hb ↦ by rw [D.titsSystem_subgroupB] at hb; exact
          borelSubgroup_le_chevalleyParabolicSubgroup D I k hb
      refine ⟨hB, ?_⟩
      rintro s ⟨i, hi, his⟩ x hx
      let j := (t.simpleSupportEquivSimplyConnectedBase ht).symm i
      have hidx_mem : t.simpleIndex ht j ∈
          parabolicLeviRoots (SplitReductiveRootDatumPkg.ofDynkinType t ht) I := by
        have heq := t.simpleIndex_simpleSupportEquivSimplyConnectedBase_symm ht i
        simpa [j, heq] using simple_mem_parabolicLeviRoots _ I hi
      have hneg_mem : (t.simplyConnectedRootDatum ht).reflectionPerm
          (t.simpleIndex ht j) (t.simpleIndex ht j) ∈
          parabolicLeviRoots (SplitReductiveRootDatumPkg.ofDynkinType t ht) I :=
        (reflectionPerm_self_mem_parabolicLeviRoots_iff _ I).mpr hidx_mem
      have hmem_P : ∀ {γ}, γ ∈ parabolicLeviRoots (SplitReductiveRootDatumPkg.ofDynkinType t ht) I →
          ∀ u, D.rootSubgroupPoints γ k u ∈ chevalleyParabolicSubgroup D I k := fun hγ u ↦
        IsConcreteLE.le_iff.mp (le_sup_of_le_right (le_iSup₂_of_le _ hγ le_rfl)) ⟨u, rfl⟩
      have hw_mem : (D.weylElement (t.simpleIndex ht j) k 1 : D.points k) ∈
          chevalleyParabolicSubgroup D I k := by
        rw [D.weylElement_def]
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (hmem_P hidx_mem _) (hmem_P hneg_mem _))
          (hmem_P hidx_mem _)
      have hrep_eq : QuotientGroup.mk (D.titsSimpleRep k j) = D.titsSimpleReflection k j := by
        apply (D.titsWeylGroupMulEquiv k).injective
        rw [D.titsWeylGroupMulEquiv_mk, D.titsSubgroupNMulEquiv_titsSimpleRep,
          D.titsWeylGroupMulEquiv_titsSimpleReflection, D.weylProjection_weylElement]
      have hx' : x ∈ T.bruhatCell (D.titsSimpleReflection k j) := by simpa [j, his] using hx
      have hrep : (D.titsSimpleRep k j : D.extendedElementarySubgroup k) ∈
          T.bruhatCell (D.titsSimpleReflection k j) := by
        rw [← hrep_eq, T.bruhatCell_mk]; exact DoubleCoset.mem_doubleCoset_self _ _ _
      rw [T.bruhatCell_eq_doubleCoset hrep] at hx'
      rcases DoubleCoset.mem_doubleCoset.mp hx' with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_mul,
        D.coe_titsSimpleRep]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (hB b₁ hb₁) hw_mem) (hB b₂ hb₂)
    exact hP hg
  · simpa only [TauCeti.TitsSystem.parabolicSchubertCell_def] using
      T.iUnion_parabolicSchubertCell_eq_univ J
  · simpa only [TauCeti.TitsSystem.parabolicSchubertCell_def] using
      T.pairwise_disjoint_parabolicSchubertCell J

end ChevalleyParabolic

/-! ### 5. Non-Vacuity Witnesses on `SL_3` and `GL_3` -/

section Witnesses

/-- **SL₃ / GL₃ Parabolic–Levi–Unipotent & Non-Semisimple Reductive Witness**:
1. For type `A_2` (`SL_3`) and `I = {α₀}`, positive roots partition non-trivially (`α₀ ∈ Φ_I⁺`,
   while `α₁ ≠ α₀ + α₁ ∈ Φ⁺ \ Φ_I`), `|W| = 6`, and `1, s₁, s₀ s₁ ∈ W^I` are pairwise distinct.
2. Over `ℤ`, `P_I(ℤ)` and `U_I(ℤ)` of `SL_3` contain nontrivial root-subgroup elements.
3. `glCoordinatePkg 3` (`GL_3`) is reduced with central character orthogonal to all coroots. -/
theorem sl3Parabolic_rootPartition_witness :
    let hA2 : (TauCeti.DynkinType.A 2).Valid := TauCeti.DynkinType.valid_A.mpr (by decide)
    let pkg := SplitReductiveRootDatumPkg.ofDynkinType (.A 2) hA2
    let i0 : Fin (TauCeti.DynkinType.A 2).rank := ⟨0, by rw [TauCeti.DynkinType.rank_A]; decide⟩
    let i1 : Fin (TauCeti.DynkinType.A 2).rank := ⟨1, by rw [TauCeti.DynkinType.rank_A]; decide⟩
    let α₀ : pkg.base.support := ⟨(TauCeti.DynkinType.A 2).simpleIndex hA2 i0,
      (TauCeti.DynkinType.mem_support_simplyConnectedBase (.A 2) hA2).mpr
        (by rw [TauCeti.DynkinType.simpleIndex_val]; exact i0.2)⟩
    let α₁ : pkg.base.support := ⟨(TauCeti.DynkinType.A 2).simpleIndex hA2 i1,
      (TauCeti.DynkinType.mem_support_simplyConnectedBase (.A 2) hA2).mpr
        (by rw [TauCeti.DynkinType.simpleIndex_val]; exact i1.2)⟩
    let I : Set pkg.base.support := {α₀}
    let β := pkg.datum.reflectionPerm α₁.1 α₀.1
    (α₀.1 ∈ parabolicLeviPosRoots pkg I ∧ α₁.1 ∈ parabolicUnipotentRoots pkg I ∧
      β ∈ parabolicUnipotentRoots pkg I ∧ α₁.1 ≠ β ∧ Nat.card pkg.datum.weylGroup = 6 ∧
      (1 : pkg.datum.weylGroup) ∈ parabolicMinimalCosetReps pkg I ∧
      pkg.simpleReflection α₁ ∈ parabolicMinimalCosetReps pkg I ∧
      pkg.simpleReflection α₀ * pkg.simpleReflection α₁ ∈ parabolicMinimalCosetReps pkg I ∧
      pkg.simpleReflection α₀ ∉ parabolicMinimalCosetReps pkg I ∧
      (1 : pkg.datum.weylGroup) ≠ pkg.simpleReflection α₁ ∧
      (1 : pkg.datum.weylGroup) ≠ pkg.simpleReflection α₀ * pkg.simpleReflection α₁ ∧
      pkg.simpleReflection α₁ ≠ pkg.simpleReflection α₀ * pkg.simpleReflection α₁) ∧
    (∃ D : (TauCeti.DynkinType.A 2).ChevalleyDatum hA2,
      (D.rootSubgroupPoints α₀.1 ℤ (Multiplicative.ofAdd 1) ∈ chevalleyParabolicSubgroup D I ℤ ∧
        D.rootSubgroupPoints α₀.1 ℤ (Multiplicative.ofAdd 1) ≠ 1) ∧
      (D.rootSubgroupPoints α₁.1 ℤ (Multiplicative.ofAdd 1) ∈ chevalleyUnipotentRadical D I ℤ ∧
        D.rootSubgroupPoints α₁.1 ℤ (Multiplicative.ofAdd 1) ≠ 1)) ∧
    ((SplitReductiveRootDatumPkg.glCoordinatePkg 3).datum.IsReduced ∧
      ∃ c : Fin 3 →₀ ℤ, c ≠ 0 ∧
        ∀ γ, (SplitReductiveRootDatumPkg.glCoordinatePkg 3).datum.coroot' γ c = 0) := by
  intro hA2 pkg i0 i1 α₀ α₁ I β
  have hne01 : α₀.1 ≠ α₁.1 := fun h ↦ by
    have hval := congrArg Fin.val h; simp only [α₀, α₁, TauCeti.DynkinType.simpleIndex_val] at hval
    have : i0.1 = i1.1 := hval; simp [i0, i1] at this
  have hp := TauCeti.DynkinType.pairing_simpleIndex (.A 2) hA2
  have hp00 : pkg.datum.pairing α₀.1 α₀.1 = 2 :=
    (hp i0 i0).trans (TauCeti.DynkinType.cartanMatrix_apply_same (.A 2) i0)
  have hp10 : pkg.datum.pairing α₁.1 α₀.1 = -1 := by
    change ((TauCeti.DynkinType.A 2).simplyConnectedRootDatum hA2).pairing
      ((TauCeti.DynkinType.A 2).simpleIndex hA2 i1)
      ((TauCeti.DynkinType.A 2).simpleIndex hA2 i0) = -1
    rw [hp, TauCeti.DynkinType.cartanMatrix_A]; change CartanMatrix.A 2 ⟨1, _⟩ ⟨0, _⟩ = -1; decide
  have hp01 : pkg.datum.pairing α₀.1 α₁.1 = -1 := by
    change ((TauCeti.DynkinType.A 2).simplyConnectedRootDatum hA2).pairing
      ((TauCeti.DynkinType.A 2).simpleIndex hA2 i0)
      ((TauCeti.DynkinType.A 2).simpleIndex hA2 i1) = -1
    rw [hp, TauCeti.DynkinType.cartanMatrix_A]; change CartanMatrix.A 2 ⟨0, _⟩ ⟨1, _⟩ = -1; decide
  have hα0_pos := pkg.base.isPos_of_mem_support α₀.2
  have hα1_pos := pkg.base.isPos_of_mem_support α₁.2
  have hα0_levi : α₀.1 ∈ parabolicLeviPosRoots pkg I :=
    ⟨(pkg.mem_posRoots_iff).mpr hα0_pos, simple_mem_parabolicLeviRoots pkg I rfl⟩
  have hα1_unip : α₁.1 ∈ parabolicUnipotentRoots pkg I := ⟨(pkg.mem_posRoots_iff).mpr hα1_pos,
    fun hmem ↦ hne01.symm
      (congrArg Subtype.val ((simple_mem_parabolicLeviRoots_iff pkg I).mp hmem))⟩
  have hβ_root : pkg.datum.root β = pkg.datum.root α₀.1 + pkg.datum.root α₁.1 := by
    change pkg.datum.root (pkg.datum.reflectionPerm α₁.1 α₀.1) = _
    rw [RootPairing.root_reflectionPerm (P := pkg.datum), RootPairing.reflection_apply_root,
      hp01, neg_one_smul, sub_neg_eq_add]
  have hβ_unip : β ∈ parabolicUnipotentRoots pkg I :=
    add_mem_parabolicUnipotentRoots_right pkg I ((pkg.mem_posRoots_iff).mpr hα0_pos) hα1_unip
      hβ_root
  have hpβ0 : pkg.datum.pairing β α₀.1 = 1 := by
    change pkg.datum.toLinearMap (pkg.datum.root β) (pkg.datum.coroot α₀.1) = 1
    rw [hβ_root, map_add, LinearMap.add_apply]
    change pkg.datum.pairing α₀.1 α₀.1 + pkg.datum.pairing α₁.1 α₀.1 = 1; rw [hp00, hp10]; norm_num
  have href0β_root : pkg.datum.root (pkg.datum.reflectionPerm α₀.1 β) = pkg.datum.root α₁.1 := by
    rw [RootPairing.root_reflectionPerm (P := pkg.datum), RootPairing.reflection_apply_root, hpβ0,
      one_smul, hβ_root, add_sub_cancel_left]
  have href0β_pos : pkg.base.IsPos (pkg.datum.reflectionPerm α₀.1 β) := by
    rw [pkg.base.isPos_iff_root_mem_closure, href0β_root]
    exact (pkg.base.isPos_iff_root_mem_closure).mp hα1_pos
  have hcardW : Nat.card pkg.datum.weylGroup = 6 := by
    change Nat.card ((TauCeti.DynkinType.A 2).simplyConnectedRootDatum hA2).weylGroup = 6
    rw [TauCeti.DynkinType.simplyConnectedRootDatum_A]
    exact (TauCeti.DynkinType.card_weylGroup_typeASimplyConnectedRootDatum 2).trans (by decide)
  have hne_pair : ∀ w₁ w₂ : pkg.datum.weylGroup,
      pkg.datum.pairing (pkg.datum.weylGroupToPerm w₁ α₀.1) α₀.1 ≠
        pkg.datum.pairing (pkg.datum.weylGroupToPerm w₂ α₀.1) α₀.1 → w₁ ≠ w₂ :=
    fun _ _ hp' h ↦ hp' (congrArg
      (fun w ↦ pkg.datum.pairing (pkg.datum.weylGroupToPerm w α₀.1) α₀.1) h)
  have hpair_s1 : pkg.datum.pairing
      (pkg.datum.weylGroupToPerm (pkg.simpleReflection α₁) α₀.1) α₀.1 = 1 := by
    rw [SplitReductiveRootDatumPkg.simpleReflection_def, RootPairing.weylGroupToPerm_ofIdx_apply]
    exact hpβ0
  have hpair_s01 : pkg.datum.pairing (pkg.datum.weylGroupToPerm
      (pkg.simpleReflection α₀ * pkg.simpleReflection α₁) α₀.1) α₀.1 = -1 := by
    simp only [SplitReductiveRootDatumPkg.simpleReflection_def, map_mul, Equiv.Perm.mul_apply,
      RootPairing.weylGroupToPerm_ofIdx_apply]
    change pkg.datum.toLinearMap (pkg.datum.root (pkg.datum.reflectionPerm α₀.1 β))
      (pkg.datum.coroot α₀.1) = -1; rw [href0β_root]; exact hp10
  have hpair_1 : pkg.datum.pairing (pkg.datum.weylGroupToPerm 1 α₀.1) α₀.1 = 2 := by
    rw [map_one, Equiv.Perm.one_apply]; exact hp00
  have hne_root : ∀ r, ((TauCeti.DynkinType.A 2).scChevalleyDatum hA2).rootSubgroupPoints r ℤ
      (Multiplicative.ofAdd 1) ≠ 1 := fun r h1 ↦ by
    have h0 := (TauCeti.DynkinType.A 2).scChevalleyDatum_rootSubgroupPoints_injective hA2 r ℤ
      (h1.trans
        (((TauCeti.DynkinType.A 2).scChevalleyDatum hA2).rootSubgroupPoints r ℤ).map_one.symm)
    have : (1 : ℤ) = 0 := congrArg Multiplicative.toAdd h0; omega
  refine ⟨⟨hα0_levi, hα1_unip, hβ_unip, fun h ↦ by rw [h] at hp10; omega, hcardW, ?_, ?_, ?_, ?_,
    hne_pair _ _ (by rw [hpair_1, hpair_s1]; decide),
    hne_pair _ _ (by rw [hpair_1, hpair_s01]; decide),
    hne_pair _ _ (by rw [hpair_s1, hpair_s01]; decide)⟩,
    ⟨(TauCeti.DynkinType.A 2).scChevalleyDatum hA2,
      ⟨IsConcreteLE.le_iff.mp (le_sup_of_le_right (le_iSup₂_of_le α₀.1 hα0_levi.2 le_rfl)) ⟨_, rfl⟩,
        hne_root α₀.1⟩,
      ⟨IsConcreteLE.le_iff.mp (le_iSup₂_of_le α₁.1 hα1_unip le_rfl) ⟨_, rfl⟩, hne_root α₁.1⟩⟩, ?_⟩
  · rw [mem_parabolicMinimalCosetReps_iff_forall_isPos]
    rintro i rfl; rw [map_one, Equiv.Perm.one_apply]; exact hα0_pos
  · rw [mem_parabolicMinimalCosetReps_iff_forall_isPos]; rintro i rfl
    rw [SplitReductiveRootDatumPkg.simpleReflection_def, RootPairing.weylGroupToPerm_ofIdx_apply]
    exact (pkg.mem_posRoots_iff).mp hβ_unip.1
  · rw [mem_parabolicMinimalCosetReps_iff_forall_isPos]; rintro i rfl
    rw [SplitReductiveRootDatumPkg.simpleReflection_def, map_mul, Equiv.Perm.mul_apply,
      RootPairing.weylGroupToPerm_ofIdx_apply]; exact href0β_pos
  · rw [mem_parabolicMinimalCosetReps_iff_forall_isPos]; intro h; have hpos := h α₀ rfl
    rw [SplitReductiveRootDatumPkg.simpleReflection_def,
      RootPairing.weylGroupToPerm_ofIdx_apply] at hpos
    exact ((TauCeti.mem_negRoots pkg.datum pkg.base α₀.1).mp
      ((TauCeti.reflectionPerm_self_mem_posRoots_iff_mem_negRoots
        pkg.datum pkg.base α₀.1).mp ((TauCeti.mem_posRoots pkg.datum pkg.base _).mpr hpos)))
      hα0_pos
  · refine ⟨(SplitReductiveRootDatumPkg.glCoordinatePkg 3).reduced,
      Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1,
      fun h0 ↦ by have hval := congrArg (fun f : Fin 3 →₀ ℤ ↦ f 0) h0; simp at hval, fun γ ↦ ?_⟩
    have hc : ∀ i : Fin 3, (Finsupp.single 0 (1 : ℤ) +
        Finsupp.single 1 (1 : ℤ) + Finsupp.single 2 (1 : ℤ) : Fin 3 →₀ ℤ) i = 1 :=
      fun i ↦ by fin_cases i <;> simp
    rw [SplitReductiveRootDatumPkg.glCoordinatePkg_datum,
      TauCeti.SplitTorus.coordinateRootDatum_coroot'_apply, hc, hc, sub_self]

end Witnesses

end RepresentationTheory.SplitReductiveFrobSplit
