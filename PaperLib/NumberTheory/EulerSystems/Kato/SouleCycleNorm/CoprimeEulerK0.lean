/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm.CohomTransfer
public import PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm.KummerEulerCard
public import Mathlib.RepresentationTheory.FDRep
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.Basic

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Module.ZLattice.BaseChange
import TauCeti.Algebra.Module.ZMod.SMulCommClass
import TauCeti.Data.ZMod.TrivialAction
import TauCeti.LinearAlgebra.Matrix.DetDescent
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Invariant
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Exactness
import TauCeti.NumberTheory.ClassFieldTheory.Global.OrdinaryUnits
import TauCeti.NumberTheory.ClassFieldTheory.Global.PlacePermutation.Archimedean
import TauCeti.NumberTheory.ClassFieldTheory.Global.SUnitsCohomology
import TauCeti.NumberTheory.ClassFieldTheory.Global.SUnitsValuation
import TauCeti.NumberTheory.NumberField.Units.Log.Embedding
import TauCeti.RepresentationTheory.Dual
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.LatticeDefect.Lattice
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.LatticeDefect.Trivial
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Projection
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.TensorInvariants
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.AllDegrees
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Normal
import TauCeti.RepresentationTheory.Homological.ContCohomology.InnerConjugation
import TauCeti.RepresentationTheory.Invariants

/-!
# Coprime-Index Equivariant Descent and `S`-Unit Lattice Defect in `G₀(𝔽_p[G])`

This file develops two foundational ingredients for Tate's global Euler–Poincaré characteristic
formula in the coprime-index case:
1. All-degree conjugation quotient representations `conjQuotRep`, coprime-index Hochschild–Serre
   descent `Hⁿ(G, M) ≃ₗ Hⁿ(V, M)^{G ⧸ V}`, and the equivariant tensor-invariant dimension formula
   `dim Hⁿ(G, Inf A) = dim (Hⁿ(V, 𝔽_p) ⊗ A)^{G ⧸ V}` for inflated `𝔽_p[G ⧸ V]`-modules.
2. The equivariant `S`-unit lattice defect identity in the Grothendieck group `G₀(𝔽_p[Gal(E/F)])`:
   `latticeDefect (ZMod p) Gal(E/F) p (U_{S_E}(E)) + 1 = [𝔽_p[InfinitePlace E]] + [𝔽_p[S_E]]`.

## Main definitions

* `openSubgroupMap`, `openSubgroupMapEquiv`: ambient embedding of an open subgroup `V ≤ U ≤ G`.
* `QuotInflMod`: inflation of a finite-dimensional `𝔽_p[G ⧸ V]`-representation to a discrete
  `G`-module.
* `conjQuotRep`: conjugation representation of `G ⧸ V` on `Hⁿ(V, M)`.
* `coprimeDescentEquiv`, `cohomologyTensorEquiv`, `cohomologyTensorRepEquiv`: coprime-index descent
  and equivariant tensor comparison isomorphisms.

## Main results

* `finrank_continuousCohomology_quotInflMod_eq_invariants`: all-degree coprime tensor-invariant
  dimension formula `dim Hⁿ(G, Inf A) = dim (Hⁿ(V, 𝔽_p) ⊗ A)^{G ⧸ V}`.
* `latticeDefect_sUnits_eq`: equivariant `S`-unit lattice defect identity in `G₀(𝔽_p[Gal(E/F)])`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Grundlehren 323, Springer,
  Ch. VIII §7.
* J.-P. Serre, *Linear Representations of Finite Groups*, GTM 42, Springer, Ch. 16.
-/

public section

noncomputable section

open CategoryTheory Function IntermediateField IsDedekindDomain Module MonoidalCategory
open IsDedekindDomain.HeightOneSpectrum NumberField TauCeti TauCeti.ClassFieldTheory
open TauCeti.ContCohomology TauCeti.ContinuousCohomology
open scoped MonoidAlgebra NumberField TensorProduct Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

/-! ### 1. All-Degree Conjugation Quotient Representation and Coprime Tensor Descent -/

section CoprimeTensorDescent

/-- Maps an open subgroup `V ≤ U` of an open subgroup `U ≤ G` into the ambient group `G`. -/
@[expose] def openSubgroupMap {G : Type} [Group G] [TopologicalSpace G]
    (U : OpenSubgroup G) (V : OpenSubgroup U.toSubgroup) : OpenSubgroup G where
  toSubgroup := V.toSubgroup.map U.toSubgroup.subtype
  isOpen' := U.isOpen.isOpenMap_subtype_val _ V.isOpen

/-- Canonical continuous group isomorphism between `V : OpenSubgroup U` and its image in `G`. -/
def openSubgroupMapEquiv {G : Type} [Group G] [TopologicalSpace G]
    (U : OpenSubgroup G) (V : OpenSubgroup U.toSubgroup) :
    V.toSubgroup ≃ₜ* (openSubgroupMap U V).toSubgroup where
  toFun v := ⟨v.1.1, v.1, v.2, rfl⟩
  invFun w := ⟨⟨w.1, by
    rcases w.2 with ⟨v, _, hvw⟩
    exact hvw ▸ v.2⟩, by
    rcases w.2 with ⟨v, hv, hvw⟩
    have hv_eq : v = ⟨w.1, hvw ▸ v.2⟩ := Subtype.ext hvw
    rwa [← hv_eq]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- Underlying element equality for `openSubgroupMapEquiv`. -/
@[simp]
theorem openSubgroupMapEquiv_apply_val {G : Type} [Group G] [TopologicalSpace G]
    (U : OpenSubgroup G) (V : OpenSubgroup U.toSubgroup)
    (v : V.toSubgroup) : ((openSubgroupMapEquiv U V v : (openSubgroupMap U V).toSubgroup) : G) =
      (v : U.toSubgroup).1 := by
  rfl

/-- Inflation of a representation `A : FDRep (ZMod p) (G ⧸ V)` to a discrete `G`-module. -/
@[expose] def QuotInflMod {G : Type} [Group G] {V : Subgroup G} [V.Normal] {p : ℕ}
    (A : FDRep (ZMod p) (G ⧸ V)) : Type := A

/-- Additive group structure on the inflated module `QuotInflMod A`. -/
instance instAddCommGroupQuotInflMod {G : Type} [Group G] {V : Subgroup G} [V.Normal] {p : ℕ}
    (A : FDRep (ZMod p) (G ⧸ V)) : AddCommGroup (QuotInflMod A) :=
  inferInstanceAs (AddCommGroup A)

/-- `ZMod p`-module structure on the inflated module `QuotInflMod A`. -/
instance instModuleZModQuotInflMod {G : Type} [Group G] {V : Subgroup G} [V.Normal] {p : ℕ}
    (A : FDRep (ZMod p) (G ⧸ V)) : Module (ZMod p) (QuotInflMod A) :=
  inferInstanceAs (Module (ZMod p) A)

/-- Finite-dimensionality of the inflated module `QuotInflMod A` over `ZMod p`. -/
instance instModuleFiniteQuotInflMod {G : Type} [Group G] {V : Subgroup G} [V.Normal] {p : ℕ}
    (A : FDRep (ZMod p) (G ⧸ V)) : Module.Finite (ZMod p) (QuotInflMod A) :=
  inferInstanceAs (Module.Finite (ZMod p) A)

/-- Discrete topology on the inflated module `QuotInflMod A`. -/
instance instTopologicalSpaceQuotInflMod {G : Type} [Group G] {V : Subgroup G} [V.Normal] {p : ℕ}
    (A : FDRep (ZMod p) (G ⧸ V)) : TopologicalSpace (QuotInflMod A) := ⊥

/-- `DiscreteTopology` witness for `QuotInflMod A`. -/
instance instDiscreteTopologyQuotInflMod {G : Type} [Group G] {V : Subgroup G} [V.Normal] {p : ℕ}
    (A : FDRep (ZMod p) (G ⧸ V)) : DiscreteTopology (QuotInflMod A) := ⟨rfl⟩

/-- Finiteness of `QuotInflMod A` for prime `p`. -/
instance instFiniteQuotInflMod {G : Type} [Group G] {V : Subgroup G} [V.Normal] {p : ℕ}
    [Fact p.Prime] (A : FDRep (ZMod p) (G ⧸ V)) : Finite (QuotInflMod A) :=
  Module.finite_of_finite (ZMod p) (M := A)

/-- Inflated `G`-action on `QuotInflMod A` via the quotient map `G → G ⧸ V`. -/
instance instDistribMulActionQuotInflMod {G : Type} [Group G] {V : Subgroup G} [V.Normal] {p : ℕ}
    (A : FDRep (ZMod p) (G ⧸ V)) : DistribMulAction G (QuotInflMod A) where
  smul g x := A.ρ (QuotientGroup.mk g) x
  one_smul x := by
    change A.ρ 1 x = x
    rw [map_one]
    rfl
  mul_smul g₁ g₂ x := by
    change A.ρ (QuotientGroup.mk g₁ * QuotientGroup.mk g₂) x =
      A.ρ (QuotientGroup.mk g₁) (A.ρ (QuotientGroup.mk g₂) x)
    rw [map_mul]
    rfl
  smul_zero g := map_zero (A.ρ (QuotientGroup.mk g))
  smul_add g x y := map_add (A.ρ (QuotientGroup.mk g)) x y

/-- Continuity of the inflated `G`-action on `QuotInflMod A` for open normal `V ◁ G`. -/
instance instContinuousSMulQuotInflMod {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {V : OpenNormalSubgroup G} {p : ℕ}
    (A : FDRep (ZMod p) (G ⧸ V.toSubgroup)) : ContinuousSMul G (QuotInflMod A) := by
  refine continuousSMul_iff_stabilizer_isOpen.mpr fun x ↦ ?_
  refine Subgroup.isOpen_mono (fun g hg ↦ ?_) V.isOpen
  change A.ρ (QuotientGroup.mk g) x = x
  rw [(QuotientGroup.eq_one_iff g).mpr hg, map_one]
  rfl

/-- Explicit formula for the inflated `G`-action on `QuotInflMod A`. -/
theorem quotInflMod_smul {G : Type} [Group G] {V : Subgroup G} [V.Normal] {p : ℕ}
    (A : FDRep (ZMod p) (G ⧸ V)) (g : G) (x : QuotInflMod A) :
    g • x = A.ρ (QuotientGroup.mk g) x := by
  rfl

/-- Elements of `V` act trivially on `QuotInflMod A`. -/
theorem quotInflMod_smul_eq_self {G : Type} [Group G] {V : Subgroup G} [V.Normal] {p : ℕ}
    (A : FDRep (ZMod p) (G ⧸ V)) {v : G} (hv : v ∈ V) (x : QuotInflMod A) :
    v • x = x := by
  rw [quotInflMod_smul, (QuotientGroup.eq_one_iff v).mpr hv, map_one]
  rfl

/-- Canonical `ZMod p`-module structure on `continuousCohomology n` when `p` kills `M`. -/
@[expose, instance_reducible] def moduleZModContinuousCohomology {G M : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M] (p : ℕ)
    (hpM : ∀ m : M, p • m = 0) (n : ℕ) :
    Module (ZMod p) (continuousCohomology n (ofDiscreteModule ℤ G M)) :=
  AddCommGroup.zmodModule fun w ↦ by
    let idR := CategoryTheory.CategoryStruct.id (ofDiscreteModule ℤ G M)
    have hf : p • idR = 0 := by
      ext m
      exact hpM m
    have hmap : p • (continuousCohomologyFunctor ℤ G n).map idR = 0 := by
      rw [← (continuousCohomologyFunctor ℤ G n).map_nsmul, hf]
      exact (continuousCohomologyFunctor ℤ G n).map_zero _ _
    have hid : (continuousCohomologyFunctor ℤ G n).map idR =
        𝟙 (continuousCohomology n (ofDiscreteModule ℤ G M)) :=
      (continuousCohomologyFunctor ℤ G n).map_id (ofDiscreteModule ℤ G M)
    rw [hid] at hmap
    have hw : (p • 𝟙 (continuousCohomology n (ofDiscreteModule ℤ G M))).hom w = (0 :
        continuousCohomology n (ofDiscreteModule ℤ G M) ⟶
        continuousCohomology n (ofDiscreteModule ℤ G M)).hom w :=
      congrArg (fun φ ↦ φ.hom w) hmap
    have hL : (p • 𝟙 (continuousCohomology n (ofDiscreteModule ℤ G M))).hom w = p • w := by
      rw [TopModuleCat.hom_nsmul]
      rfl
    have hR : (0 : continuousCohomology n (ofDiscreteModule ℤ G M) ⟶
        continuousCohomology n (ofDiscreteModule ℤ G M)).hom w = 0 := rfl
    exact hL.symm.trans (hw.trans hR)

private theorem conjNormalMap_eq_id_of_mem {G M : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (V : Subgroup G) [V.Normal] [CompactSpace V]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] {v : G} (hv : v ∈ V) (n : ℕ) :
    conjNormalMap V M v n = 𝟙 _ := by
  let vV : V := ⟨v, hv⟩
  let c : V →ₜ* V := ContinuousMonoidHom.toContinuousMonoidHom
    (ContinuousAut.conjNormal v⁻¹ : ContinuousAut V)
  have hc : ∀ x : V, c x = vV⁻¹ * x * vV := fun x ↦ Subtype.ext (by simp [c, vV])
  have hBm : ∀ m : M, (conjNormalPair V M v).hom m = vV • m := fun m ↦
    conjNormalPair_hom_apply V M v m
  rw [conjNormalMap_def]
  exact map_eq_id_of_inner (X := ofDiscreteModule ℤ V M) vV c hc (conjNormalPair V M v) hBm n

/-- Conjugation representation of `G ⧸ V` on `continuousCohomology n (ofDiscreteModule ℤ V M)` for
any discrete `G`-module `M` annihilated by `p`. -/
def conjQuotRep {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (V : Subgroup G) [V.Normal] [CompactSpace V]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] (p : ℕ) (hpM : ∀ m : M, p • m = 0) (n : ℕ) :
    let _ : Module (ZMod p) (continuousCohomology n (ofDiscreteModule ℤ V M)) :=
      moduleZModContinuousCohomology p hpM n
    Representation (ZMod p) (G ⧸ V) (continuousCohomology n (ofDiscreteModule ℤ V M)) := by
  let _ : Module (ZMod p) (continuousCohomology n (ofDiscreteModule ℤ V M)) :=
    moduleZModContinuousCohomology p hpM n
  let act : G →* Module.End (ZMod p) (continuousCohomology n (ofDiscreteModule ℤ V M)) :=
    { toFun := fun g ↦ AddMonoidHom.toZModLinearMap p (conjNormalMap V M g n).hom.toAddMonoidHom
      map_one' := LinearMap.ext fun w ↦ by
        change (conjNormalMap V M 1 n).hom w = w
        rw [conjNormalMap_one]
        rfl
      map_mul' := fun g₁ g₂ ↦ LinearMap.ext fun w ↦ by
        change (conjNormalMap V M (g₁ * g₂) n).hom w =
          (conjNormalMap V M g₁ n).hom ((conjNormalMap V M g₂ n).hom w)
        rw [← conjNormalMap_comp V M g₂ g₁ n]
        rfl }
  refine QuotientGroup.lift V act fun v hv ↦ LinearMap.ext fun w ↦ ?_
  change (conjNormalMap V M v n).hom w = w
  rw [conjNormalMap_eq_id_of_mem V hv n]
  rfl

/-- Evaluation of `conjQuotRep` on a coset `QuotientGroup.mk g` equals `conjNormalMap`. -/
@[simp]
theorem conjQuotRep_mk_apply {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (V : Subgroup G) [V.Normal] [CompactSpace V]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] (p : ℕ) (hpM : ∀ m : M, p • m = 0) (n : ℕ)
    (g : G) (w : continuousCohomology n (ofDiscreteModule ℤ V M)) :
    (conjQuotRep V p hpM n) (QuotientGroup.mk g) w = (conjNormalMap V M g n).hom w := by
  rfl

private theorem res_comp_conjNormalMap {G M : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    (V : Subgroup G) [V.Normal] [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] (g : G) (n : ℕ) :
    res V (ofDiscreteModule ℤ G M) n ≫ conjNormalMap V M g n =
      res V (ofDiscreteModule ℤ G M) n := by
  obtain ⟨c, B, hc, hBm, hB⟩ := exists_map_eq_id_conj_smul (G := G) M g n
  let ιV : V →ₜ* G := ContinuousMonoidHom.subgroupSubtype V
  let γV : V →ₜ* V := ContinuousMonoidHom.toContinuousMonoidHom
    (ContinuousAut.conjNormal g⁻¹ : ContinuousAut V)
  have h1 : _root_.ContinuousCohomology.map ιV
        (𝟙 (TopRep.res V.subtype (ofDiscreteModule ℤ G M))) n ≫
      _root_.ContinuousCohomology.map γV (conjNormalPair V M g) n =
      _root_.ContinuousCohomology.map (ιV.comp γV)
        ((TopRep.resFunctor (γV : V →* V)).map
          (𝟙 (TopRep.res V.subtype (ofDiscreteModule ℤ G M))) ≫ conjNormalPair V M g) n :=
    (_root_.ContinuousCohomology.map_comp (X := ofDiscreteModule ℤ G M) ιV γV
      (𝟙 (TopRep.res V.subtype (ofDiscreteModule ℤ G M))) (conjNormalPair V M g) n).symm
  have h2 : _root_.ContinuousCohomology.map c B n ≫
      _root_.ContinuousCohomology.map ιV
        (𝟙 (TopRep.res V.subtype (ofDiscreteModule ℤ G M))) n =
      _root_.ContinuousCohomology.map (c.comp ιV)
        ((TopRep.resFunctor V.subtype).map B ≫
          𝟙 (TopRep.res V.subtype (ofDiscreteModule ℤ G M))) n :=
    (_root_.ContinuousCohomology.map_comp (X := ofDiscreteModule ℤ G M) c ιV
      B (𝟙 (TopRep.res V.subtype (ofDiscreteModule ℤ G M))) n).symm
  have hφ : ιV.comp γV = c.comp ιV := ContinuousMonoidHom.ext fun v ↦ by
    change (ContinuousAut.conjNormal g⁻¹ v : G) = c v.1
    rw [hc v.1]
    simp
  have h3 := map_congr_of_hom_apply (φ := ιV.comp γV) (ψ := c.comp ιV) hφ
    ((TopRep.resFunctor (γV : V →* V)).map
        (𝟙 (TopRep.res V.subtype (ofDiscreteModule ℤ G M))) ≫ conjNormalPair V M g)
    ((TopRep.resFunctor V.subtype).map B ≫
        𝟙 (TopRep.res V.subtype (ofDiscreteModule ℤ G M)))
    (fun (m : M) ↦ (conjNormalPair_hom_apply V M g m).trans (hBm m).symm) n
  have hstep : res V (ofDiscreteModule ℤ G M) n ≫ conjNormalMap V M g n =
      _root_.ContinuousCohomology.map c B n ≫ res V (ofDiscreteModule ℤ G M) n := by
    rw [res_def, conjNormalMap_def]
    exact h1.trans (h3.trans h2.symm)
  rw [hstep, hB, Category.id_comp]

/-- **All-degree coprime descent onto conjugation invariants**: for `V ◁ G` open normal of index
coprime to `p` and `p`-torsion discrete `G`-module `M`, restriction induces a `ZMod p`-linear
equivalence `Hⁿ(G, M) ≃ₗ Hⁿ(V, M)^{G ⧸ V}`. -/
def coprimeDescentEquiv {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (V : OpenNormalSubgroup G)
    [CompactSpace V.toSubgroup] [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] (p : ℕ) (hpM : ∀ m : M, p • m = 0)
    (hcop : V.toSubgroup.index.Coprime p) (n : ℕ) :
    let _ : Module (ZMod p) (continuousCohomology n (ofDiscreteModule ℤ G M)) :=
      moduleZModContinuousCohomology p hpM n
    let _ : Module (ZMod p) (continuousCohomology n (ofDiscreteModule ℤ V.toSubgroup M)) :=
      moduleZModContinuousCohomology p hpM n
    continuousCohomology n (ofDiscreteModule ℤ G M) ≃ₗ[ZMod p]
      Representation.invariants (conjQuotRep V.toSubgroup p hpM n) := by
  let _ : Module (ZMod p) (continuousCohomology n (ofDiscreteModule ℤ G M)) :=
    moduleZModContinuousCohomology p hpM n
  let _ : Module (ZMod p) (continuousCohomology n (ofDiscreteModule ℤ V.toSubgroup M)) :=
    moduleZModContinuousCohomology p hpM n
  have _ : Finite (G ⧸ V.toSubgroup) := V.toSubgroup.quotient_finite_of_isOpen V.isOpen
  have _ : V.toSubgroup.FiniteIndex := V.toSubgroup.finiteIndex_of_finite_quotient
  let _ : Fintype (G ⧸ V.toSubgroup) := Subgroup.fintypeQuotientOfFiniteIndex
  have hres_inv : ∀ x : continuousCohomology n (ofDiscreteModule ℤ G M),
      (res V.toSubgroup (ofDiscreteModule ℤ G M) n).hom x ∈
        Representation.invariants (conjQuotRep V.toSubgroup p hpM n) := fun x q ↦
    QuotientGroup.induction_on q fun g ↦ by
      have hcomp : (conjNormalMap V.toSubgroup M g n).hom
          ((res V.toSubgroup (ofDiscreteModule ℤ G M) n).hom x) =
          (res V.toSubgroup (ofDiscreteModule ℤ G M) n).hom x :=
        congrArg (fun φ ↦ φ.hom x) (res_comp_conjNormalMap V.toSubgroup g n)
      exact (conjQuotRep_mk_apply V.toSubgroup p hpM n g _).trans hcomp
  let f : continuousCohomology n (ofDiscreteModule ℤ G M) →ₗ[ZMod p]
      Representation.invariants (conjQuotRep V.toSubgroup p hpM n) :=
    LinearMap.codRestrict _
      (AddMonoidHom.toZModLinearMap p
        (res V.toSubgroup (ofDiscreteModule ℤ G M) n).hom.toAddMonoidHom)
      hres_inv
  have hpG : ∀ w : continuousCohomology n (ofDiscreteModule ℤ G M), p • w = 0 := fun w ↦ by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
  have hpV : ∀ w : continuousCohomology n (ofDiscreteModule ℤ V.toSubgroup M), p • w = 0 :=
    fun w ↦ by
      rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
  have hbijG := nsmul_right_bijective_of_coprime hpG hcop
  have hbijV := nsmul_right_bijective_of_coprime hpV hcop
  refine LinearEquiv.ofBijective f ⟨fun x y hxy ↦ hbijG.injective ?_, fun y ↦ ?_⟩
  · have h1 : (res V.toSubgroup (ofDiscreteModule ℤ G M) n).hom x =
        (res V.toSubgroup (ofDiscreteModule ℤ G M) n).hom y := congrArg Subtype.val hxy
    rw [← corestriction_res V.toSubgroup M V.isOpen n x,
      ← corestriction_res V.toSubgroup M V.isOpen n y]
    exact congrArg (corestriction V.toSubgroup M V.isOpen n).hom h1
  · obtain ⟨x, hx⟩ := hbijG.surjective ((corestriction V.toSubgroup M V.isOpen n).hom y.1)
    have hx' : V.toSubgroup.index • x = (corestriction V.toSubgroup M V.isOpen n).hom y.1 := hx
    refine ⟨x, Subtype.ext (hbijV.injective ?_)⟩
    change V.toSubgroup.index • (res V.toSubgroup (ofDiscreteModule ℤ G M) n).hom x =
      V.toSubgroup.index • y.1
    rw [← map_nsmul (res V.toSubgroup (ofDiscreteModule ℤ G M) n).hom, hx']
    have hsum : (res V.toSubgroup (ofDiscreteModule ℤ G M) n).hom
          ((corestriction V.toSubgroup M V.isOpen n).hom y.1) =
        (∑ q : G ⧸ V.toSubgroup, conjNormalMap V.toSubgroup M q.out n).hom y.1 :=
      congrArg (fun φ ↦ φ.hom y.1)
        (corestriction_comp_res_eq_sum_conjNormalMap V.toSubgroup M V.isOpen
          Quotient.out Quotient.out_eq n)
    rw [hsum]
    let ev : (continuousCohomology n (ofDiscreteModule ℤ V.toSubgroup M) ⟶
        continuousCohomology n (ofDiscreteModule ℤ V.toSubgroup M)) →+
        continuousCohomology n (ofDiscreteModule ℤ V.toSubgroup M) :=
      AddMonoidHom.mk' (fun φ ↦ φ.hom y.1) fun _ _ ↦ rfl
    change ev (∑ q : G ⧸ V.toSubgroup, conjNormalMap V.toSubgroup M q.out n) = _
    rw [map_sum]
    have hfix : ∀ q : G ⧸ V.toSubgroup, ev (conjNormalMap V.toSubgroup M q.out n) = y.1 :=
      fun q ↦ (conjQuotRep_mk_apply V.toSubgroup p hpM n q.out y.1).symm.trans (y.2 _)
    simp only [hfix, Finset.sum_const, Finset.card_univ, Subgroup.index_eq_card,
      Nat.card_eq_fintype_card]

private def map_smul_zmod_continuousCohomology {G M N : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M]
    [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction G N]
    (p : ℕ) (hpM : ∀ m : M, p • m = 0) (hpN : ∀ n : N, p • n = 0)
    (f : M →+[G] N) (n : ℕ) :
    let _ : Module (ZMod p) (continuousCohomology n (ofDiscreteModule ℤ G M)) :=
      moduleZModContinuousCohomology p hpM n
    let _ : Module (ZMod p) (continuousCohomology n (ofDiscreteModule ℤ G N)) :=
      moduleZModContinuousCohomology p hpN n
    continuousCohomology n (ofDiscreteModule ℤ G M) →ₗ[ZMod p]
      continuousCohomology n (ofDiscreteModule ℤ G N) := by
  let _ : Module (ZMod p) (continuousCohomology n (ofDiscreteModule ℤ G M)) :=
    moduleZModContinuousCohomology p hpM n
  let _ : Module (ZMod p) (continuousCohomology n (ofDiscreteModule ℤ G N)) :=
    moduleZModContinuousCohomology p hpN n
  exact AddMonoidHom.toZModLinearMap p
    (coeffMap (ofDiscreteModuleMap f.toAddMonoidHom.toIntLinearMap
      (fun g m ↦ _root_.map_smul f g m)) n).hom.toAddMonoidHom

private theorem map_smul_zmod_continuousCohomology_apply {G M N : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M]
    [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction G N]
    (p : ℕ) (hpM : ∀ m : M, p • m = 0) (hpN : ∀ n : N, p • n = 0)
    (f : M →+[G] N) (n : ℕ)
    (x : continuousCohomology n (ofDiscreteModule ℤ G M)) :
    map_smul_zmod_continuousCohomology p hpM hpN f n x =
      (coeffMap (ofDiscreteModuleMap f.toAddMonoidHom.toIntLinearMap
        (fun g m ↦ _root_.map_smul f g m)) n).hom x :=
  rfl

/-- **All-degree tensor comparison on trivial `ZMod p`-modules**: if `V` acts trivially on a
finite-dimensional `ZMod p`-module `M`, then `Hⁿ(V, 𝔽_p) ⊗ M ≃ₗ Hⁿ(V, M)`, equivariantly with
respect to `conjQuotRep` when `V ◁ G`. -/
def cohomologyTensorEquiv {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (V : Subgroup G) (p : ℕ) [Fact p.Prime] [AddCommGroup M] [Module (ZMod p) M]
    [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M] [Module.Finite (ZMod p) M]
    (hV : ∀ v ∈ V, ∀ m : M, v • m = m) (n : ℕ) :
    let _ : DistribMulAction G (ZMod p) := trivialZModAction p G
    let _ : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
    let _ : Module (ZMod p) (continuousCohomology n (ofDiscreteModule ℤ V (ZMod p))) :=
      moduleZModContinuousCohomology p (ZModModule.char_nsmul_eq_zero p) n
    let _ : Module (ZMod p) (continuousCohomology n (ofDiscreteModule ℤ V M)) :=
      moduleZModContinuousCohomology p (ZModModule.char_nsmul_eq_zero p) n
    (continuousCohomology n (ofDiscreteModule ℤ V (ZMod p)) ⊗[ZMod p] M) ≃ₗ[ZMod p]
      continuousCohomology n (ofDiscreteModule ℤ V M) := by
  let _ : DistribMulAction G (ZMod p) := trivialZModAction p G
  let _ : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
  let _ : Module (ZMod p) (continuousCohomology n (ofDiscreteModule ℤ V (ZMod p))) :=
    moduleZModContinuousCohomology p (ZModModule.char_nsmul_eq_zero p) n
  let _ : Module (ZMod p) (continuousCohomology n (ofDiscreteModule ℤ V M)) :=
    moduleZModContinuousCohomology p (ZModModule.char_nsmul_eq_zero p) n
  let ιMap (m : M) : ZMod p →+[V] M :=
    { toFun := fun c ↦ c • m
      map_zero' := zero_smul (ZMod p) m
      map_add' := fun a b ↦ add_smul a b m
      map_smul' := fun v c ↦ (hV v.1 v.2 (c • m)).symm }
  let bil : continuousCohomology n (ofDiscreteModule ℤ V (ZMod p)) →ₗ[ZMod p]
      M →ₗ[ZMod p] continuousCohomology n (ofDiscreteModule ℤ V M) :=
    { toFun := fun x ↦
        { toFun := fun m ↦
            map_smul_zmod_continuousCohomology p (ZModModule.char_nsmul_eq_zero p)
              (ZModModule.char_nsmul_eq_zero p) (ιMap m) n x
          map_add' := fun m₁ m₂ ↦ by
            have hadd : ofDiscreteModuleMap (ιMap (m₁ + m₂)).toAddMonoidHom.toIntLinearMap
                (fun v c ↦ _root_.map_smul (ιMap (m₁ + m₂)) v c) =
                ofDiscreteModuleMap (ιMap m₁).toAddMonoidHom.toIntLinearMap
                  (fun v c ↦ _root_.map_smul (ιMap m₁) v c) +
                ofDiscreteModuleMap (ιMap m₂).toAddMonoidHom.toIntLinearMap
                  (fun v c ↦ _root_.map_smul (ιMap m₂) v c) :=
              TopRep.hom_ext (DFunLike.ext _ _ fun (c : ZMod p) ↦ smul_add c m₁ m₂)
            have hfun := (continuousCohomologyFunctor ℤ V n).map_add
              (f := ofDiscreteModuleMap (ιMap m₁).toAddMonoidHom.toIntLinearMap
                (fun v c ↦ _root_.map_smul (ιMap m₁) v c))
              (g := ofDiscreteModuleMap (ιMap m₂).toAddMonoidHom.toIntLinearMap
                (fun v c ↦ _root_.map_smul (ιMap m₂) v c))
            simp only [map_smul_zmod_continuousCohomology_apply, hadd]
            exact ConcreteCategory.congr_hom hfun x
          map_smul' := fun r m ↦ by
            have hsmul : ofDiscreteModuleMap (ιMap (r • m)).toAddMonoidHom.toIntLinearMap
                (fun v c ↦ _root_.map_smul (ιMap (r • m)) v c) =
                r.val • ofDiscreteModuleMap (ιMap m).toAddMonoidHom.toIntLinearMap
                  (fun v c ↦ _root_.map_smul (ιMap m) v c) :=
              TopRep.hom_ext (DFunLike.ext _ _ fun (c : ZMod p) ↦ by
                change c • (r • m) = r.val • (c • m)
                rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val, smul_comm])
            have hfun := (continuousCohomologyFunctor ℤ V n).map_nsmul
              (f := ofDiscreteModuleMap (ιMap m).toAddMonoidHom.toIntLinearMap
                (fun v c ↦ _root_.map_smul (ιMap m) v c)) (n := r.val)
            simp only [map_smul_zmod_continuousCohomology_apply, hsmul, RingHom.id_apply]
            have hx : (coeffMap (r.val • ofDiscreteModuleMap (ιMap m).toAddMonoidHom.toIntLinearMap
                (fun v c ↦ _root_.map_smul (ιMap m) v c)) n).hom x =
                r.val • (coeffMap (ofDiscreteModuleMap (ιMap m).toAddMonoidHom.toIntLinearMap
                  (fun v c ↦ _root_.map_smul (ιMap m) v c)) n).hom x :=
              ConcreteCategory.congr_hom hfun x
            rw [hx, ← Nat.cast_smul_eq_nsmul (ZMod p) r.val, ZMod.natCast_zmod_val] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun m ↦
        map_add (map_smul_zmod_continuousCohomology p (ZModModule.char_nsmul_eq_zero p)
          (ZModModule.char_nsmul_eq_zero p) (ιMap m) n) x₁ x₂
      map_smul' := fun r x ↦ LinearMap.ext fun m ↦
        _root_.map_smul (map_smul_zmod_continuousCohomology p (ZModModule.char_nsmul_eq_zero p)
          (ZModModule.char_nsmul_eq_zero p) (ιMap m) n) r x }
  let Φ : continuousCohomology n (ofDiscreteModule ℤ V (ZMod p)) ⊗[ZMod p] M →ₗ[ZMod p]
      continuousCohomology n (ofDiscreteModule ℤ V M) := TensorProduct.lift bil
  let b := Module.finBasis (ZMod p) M
  let d := Module.finrank (ZMod p) M
  let proj (i : Fin d) : M →+[V] ZMod p :=
    { toFun := fun m ↦ b.repr m i
      map_zero' := by simp
      map_add' := fun m₁ m₂ ↦ by simp
      map_smul' := fun v m ↦ by
        change b.repr (v.1 • m) i = b.repr m i
        rw [hV v.1 v.2 m] }
  let Ψ : continuousCohomology n (ofDiscreteModule ℤ V M) →ₗ[ZMod p]
      continuousCohomology n (ofDiscreteModule ℤ V (ZMod p)) ⊗[ZMod p] M :=
    { toFun := fun y ↦ ∑ i : Fin d,
        (map_smul_zmod_continuousCohomology p (ZModModule.char_nsmul_eq_zero p)
          (ZModModule.char_nsmul_eq_zero p) (proj i) n y) ⊗ₜ[ZMod p] (b i)
      map_add' := fun y₁ y₂ ↦ by
        simp only [_root_.map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun r y ↦ by
        simp only [_root_.map_smul, TensorProduct.smul_tmul', Finset.smul_sum, RingHom.id_apply] }
  refine LinearEquiv.ofLinearMap Φ Ψ (LinearMap.ext fun y ↦ ?_) (TensorProduct.ext' fun x m ↦ ?_)
  · simp only [LinearMap.comp_apply, LinearMap.id_apply, Ψ, LinearMap.coe_mk, AddHom.coe_mk,
      map_sum, Φ, TensorProduct.lift.tmul, bil]
    have hsum_hom : ∑ i : Fin d,
        (ofDiscreteModuleMap (proj i).toAddMonoidHom.toIntLinearMap
            (fun v m ↦ _root_.map_smul (proj i) v m) ≫
          ofDiscreteModuleMap (ιMap (b i)).toAddMonoidHom.toIntLinearMap
            (fun v c ↦ _root_.map_smul (ιMap (b i)) v c)) =
        𝟙 (ofDiscreteModule ℤ V M) := by
      refine TopRep.hom_ext (DFunLike.ext _ _ fun m ↦ ?_)
      let ev : (ofDiscreteModule ℤ V M ⟶ ofDiscreteModule ℤ V M) →+ M :=
        AddMonoidHom.mk' (fun φ ↦ φ.hom m) fun _ _ ↦ rfl
      change ev (∑ i : Fin d, _) = m
      rw [map_sum]
      exact b.sum_repr m
    have hmap_sum := (continuousCohomologyFunctor ℤ V n).map_sum
      (fun i : Fin d ↦ ofDiscreteModuleMap (proj i).toAddMonoidHom.toIntLinearMap
          (fun v m ↦ _root_.map_smul (proj i) v m) ≫
        ofDiscreteModuleMap (ιMap (b i)).toAddMonoidHom.toIntLinearMap
          (fun v c ↦ _root_.map_smul (ιMap (b i)) v c)) Finset.univ
    rw [hsum_hom, CategoryTheory.Functor.map_id] at hmap_sum
    have hterm : ∀ i : Fin d,
        (coeffMap (ofDiscreteModuleMap (ιMap (b i)).toAddMonoidHom.toIntLinearMap
          (fun v c ↦ _root_.map_smul (ιMap (b i)) v c)) n).hom
          ((coeffMap (ofDiscreteModuleMap (proj i).toAddMonoidHom.toIntLinearMap
            (fun v m ↦ _root_.map_smul (proj i) v m)) n).hom y) =
        ((continuousCohomologyFunctor ℤ V n).map
          (ofDiscreteModuleMap (proj i).toAddMonoidHom.toIntLinearMap
              (fun v m ↦ _root_.map_smul (proj i) v m) ≫
            ofDiscreteModuleMap (ιMap (b i)).toAddMonoidHom.toIntLinearMap
              (fun v c ↦ _root_.map_smul (ιMap (b i)) v c))).hom y := fun i ↦ by
      rw [(continuousCohomologyFunctor ℤ V n).map_comp]
      rfl
    simp only [map_smul_zmod_continuousCohomology_apply]
    simp_rw [hterm]
    let evH : ((continuousCohomologyFunctor ℤ V n).obj (ofDiscreteModule ℤ V M) ⟶
        (continuousCohomologyFunctor ℤ V n).obj (ofDiscreteModule ℤ V M)) →+
        (continuousCohomologyFunctor ℤ V n).obj (ofDiscreteModule ℤ V M) :=
      AddMonoidHom.mk' (fun φ ↦ φ.hom y) fun _ _ ↦ rfl
    have hsum_ev : ∑ i : Fin d,
        evH ((continuousCohomologyFunctor ℤ V n).map
          (ofDiscreteModuleMap (proj i).toAddMonoidHom.toIntLinearMap
              (fun v m ↦ _root_.map_smul (proj i) v m) ≫
            ofDiscreteModuleMap (ιMap (b i)).toAddMonoidHom.toIntLinearMap
              (fun v c ↦ _root_.map_smul (ιMap (b i)) v c))) =
        evH (𝟙 ((continuousCohomologyFunctor ℤ V n).obj (ofDiscreteModule ℤ V M))) := by
      rw [← map_sum, ← hmap_sum]
    exact hsum_ev
  · simp only [LinearMap.comp_apply, LinearMap.id_apply, Φ, TensorProduct.lift.tmul, Ψ,
      LinearMap.coe_mk, AddHom.coe_mk, bil]
    have hcomp : ∀ i : Fin d,
        (map_smul_zmod_continuousCohomology p (ZModModule.char_nsmul_eq_zero p)
          (ZModModule.char_nsmul_eq_zero p) (proj i) n)
          ((map_smul_zmod_continuousCohomology p (ZModModule.char_nsmul_eq_zero p)
            (ZModModule.char_nsmul_eq_zero p) (ιMap m) n) x) =
          (b.repr m i) • x := fun i ↦ by
      have hf : ofDiscreteModuleMap (ιMap m).toAddMonoidHom.toIntLinearMap
            (fun v c ↦ _root_.map_smul (ιMap m) v c) ≫
          ofDiscreteModuleMap (proj i).toAddMonoidHom.toIntLinearMap
            (fun v m' ↦ _root_.map_smul (proj i) v m') =
          (b.repr m i).val • 𝟙 (ofDiscreteModule ℤ V (ZMod p)) := by
        refine TopRep.hom_ext (DFunLike.ext _ _ fun (c : ZMod p) ↦ ?_)
        change b.repr (c • m) i = (b.repr m i).val • c
        rw [_root_.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm,
          ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val, smul_eq_mul]
      have hfun := (continuousCohomologyFunctor ℤ V n).map_comp
        (ofDiscreteModuleMap (ιMap m).toAddMonoidHom.toIntLinearMap
          (fun v c ↦ _root_.map_smul (ιMap m) v c))
        (ofDiscreteModuleMap (proj i).toAddMonoidHom.toIntLinearMap
          (fun v m' ↦ _root_.map_smul (proj i) v m'))
      simp only [map_smul_zmod_continuousCohomology_apply]
      have hx1 : (coeffMap (ofDiscreteModuleMap (proj i).toAddMonoidHom.toIntLinearMap
          (fun v m' ↦ _root_.map_smul (proj i) v m')) n).hom
          ((coeffMap (ofDiscreteModuleMap (ιMap m).toAddMonoidHom.toIntLinearMap
            (fun v c ↦ _root_.map_smul (ιMap m) v c)) n).hom x) =
          ((continuousCohomologyFunctor ℤ V n).map
            ((b.repr m i).val • 𝟙 (ofDiscreteModule ℤ V (ZMod p)))).hom x := by
        rw [← hf, hfun]
        rfl
      rw [hx1, (continuousCohomologyFunctor ℤ V n).map_nsmul, CategoryTheory.Functor.map_id]
      have hx2 : ((b.repr m i).val • 𝟙 ((continuousCohomologyFunctor ℤ V n).obj
          (ofDiscreteModule ℤ V (ZMod p)))).hom x = (b.repr m i).val • x := by
        rw [TopModuleCat.hom_nsmul]
        rfl
      rw [hx2, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
    simp_rw [hcomp, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum]
    rw [b.sum_repr m]

private theorem cohomologyTensorEquiv_tmul {G M : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (V : Subgroup G)
    (p : ℕ) [Fact p.Prime] [AddCommGroup M] [Module (ZMod p) M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M] [Module.Finite (ZMod p) M]
    (hV : ∀ v ∈ V, ∀ m : M, v • m = m) (n : ℕ) :
    let _ : DistribMulAction G (ZMod p) := trivialZModAction p G
    let _ : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
    let _ : Module (ZMod p) (continuousCohomology n (ofDiscreteModule ℤ V (ZMod p))) :=
      moduleZModContinuousCohomology p (ZModModule.char_nsmul_eq_zero p) n
    let _ : Module (ZMod p) (continuousCohomology n (ofDiscreteModule ℤ V M)) :=
      moduleZModContinuousCohomology p (ZModModule.char_nsmul_eq_zero p) n
    ∀ (x : continuousCohomology n (ofDiscreteModule ℤ V (ZMod p))) (m : M),
      let ιm : ZMod p →+[V] M :=
        { toFun := fun c ↦ c • m
          map_zero' := zero_smul (ZMod p) m
          map_add' := fun a b ↦ add_smul a b m
          map_smul' := fun v c ↦ (hV v.1 v.2 (c • m)).symm }
      cohomologyTensorEquiv V p hV n (x ⊗ₜ[ZMod p] m) =
        (coeffMap (ofDiscreteModuleMap ιm.toAddMonoidHom.toIntLinearMap
          (fun v c ↦ _root_.map_smul ιm v c)) n).hom x := by
  intro _ _ _ _ x m
  rfl

/-- Equivariance of `cohomologyTensorEquiv` under `conjQuotRep` and `G`-action on `M`. -/
def cohomologyTensorRepEquiv {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (V : Subgroup G) [V.Normal] [CompactSpace V]
    (p : ℕ) [Fact p.Prime] [AddCommGroup M] [Module (ZMod p) M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M] [Module.Finite (ZMod p) M]
    (hV : ∀ v ∈ V, ∀ m : M, v • m = m) (ρM : Representation (ZMod p) (G ⧸ V) M)
    (hρM : ∀ (g : G) (m : M), ρM (QuotientGroup.mk g) m = g • m) (n : ℕ) :
    let _ : DistribMulAction G (ZMod p) := trivialZModAction p G
    let _ : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
    let _ : Module (ZMod p) (continuousCohomology n (ofDiscreteModule ℤ V (ZMod p))) :=
      moduleZModContinuousCohomology p (ZModModule.char_nsmul_eq_zero p) n
    let _ : Module (ZMod p) (continuousCohomology n (ofDiscreteModule ℤ V M)) :=
      moduleZModContinuousCohomology p (ZModModule.char_nsmul_eq_zero p) n
    Representation.Equiv
      ((conjQuotRep (G := G) (M := ZMod p) V p (ZModModule.char_nsmul_eq_zero p) n).tprod ρM)
      (conjQuotRep (G := G) (M := M) V p (ZModModule.char_nsmul_eq_zero p) n) := by
  let _ : DistribMulAction G (ZMod p) := trivialZModAction p G
  let _ : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
  let _ : Module (ZMod p) (continuousCohomology n (ofDiscreteModule ℤ V (ZMod p))) :=
    moduleZModContinuousCohomology p (ZModModule.char_nsmul_eq_zero p) n
  let _ : Module (ZMod p) (continuousCohomology n (ofDiscreteModule ℤ V M)) :=
    moduleZModContinuousCohomology p (ZModModule.char_nsmul_eq_zero p) n
  refine Representation.Equiv.mk (cohomologyTensorEquiv V p hV n) fun q ↦
    QuotientGroup.induction_on q fun g ↦ TensorProduct.ext' fun x m ↦ ?_
  change cohomologyTensorEquiv V p hV n
      ((conjNormalMap V (ZMod p) g n).hom x ⊗ₜ[ZMod p] (ρM (QuotientGroup.mk g) m)) =
    (conjNormalMap V M g n).hom (cohomologyTensorEquiv V p hV n (x ⊗ₜ[ZMod p] m))
  rw [hρM g m, cohomologyTensorEquiv_tmul, cohomologyTensorEquiv_tmul]
  let ιm : ZMod p →+[V] M :=
    { toFun := fun c ↦ c • m
      map_zero' := zero_smul (ZMod p) m
      map_add' := fun a b ↦ add_smul a b m
      map_smul' := fun v c ↦ (hV v.1 v.2 (c • m)).symm }
  let ιgm : ZMod p →+[V] M :=
    { toFun := fun c ↦ c • (g • m)
      map_zero' := zero_smul (ZMod p) (g • m)
      map_add' := fun a b ↦ add_smul a b (g • m)
      map_smul' := fun v c ↦ (hV v.1 v.2 (c • (g • m))).symm }
  let fM : ofDiscreteModule ℤ V (ZMod p) ⟶ ofDiscreteModule ℤ V M :=
    ofDiscreteModuleMap ιm.toAddMonoidHom.toIntLinearMap (fun v c ↦ _root_.map_smul ιm v c)
  let fGM : ofDiscreteModule ℤ V (ZMod p) ⟶ ofDiscreteModule ℤ V M :=
    ofDiscreteModuleMap ιgm.toAddMonoidHom.toIntLinearMap (fun v c ↦ _root_.map_smul ιgm v c)
  have hsq : conjNormalMap V (ZMod p) g n ≫ coeffMap fGM n =
      coeffMap fM n ≫ conjNormalMap V M g n := by
    rw [conjNormalMap_def, conjNormalMap_def]
    refine map_comp_coeffMap _ (conjNormalPair V (ZMod p) g) (conjNormalPair V M g) fM fGM ?_ n
    refine TopRep.hom_ext (DFunLike.ext _ _ fun (c : ZMod p) ↦ ?_)
    have hL : (((TopRep.resFunctor
        (ContinuousMonoidHom.toContinuousMonoidHom
          (ContinuousAut.conjNormal g⁻¹ : ContinuousAut V) : V →* V)).map fM ≫
        conjNormalPair V M g)).hom c = g • (c • m) :=
      conjNormalPair_hom_apply V M g (c • m)
    have hR : (conjNormalPair V (ZMod p) g ≫ fGM).hom c = c • (g • m) := by
      have h1 : (conjNormalPair V (ZMod p) g).hom c = c := conjNormalPair_hom_apply V (ZMod p) g c
      change fGM.hom ((conjNormalPair V (ZMod p) g).hom c) = c • (g • m)
      rw [h1]
      rfl
    have hcomm : g • (c • m) = c • (g • m) := by
      have hc := (smul_comm c.val g m).symm
      rw [← Nat.cast_smul_eq_nsmul (ZMod p), ← Nat.cast_smul_eq_nsmul (ZMod p),
        ZMod.natCast_zmod_val] at hc
      exact hc
    exact hL.trans (hcomm.trans hR.symm)
  exact ConcreteCategory.congr_hom hsq x

private def invariantsEquivOfRepEquiv {k G V W : Type} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W}
    (e : Representation.Equiv ρ σ) :
    Representation.invariants ρ ≃ₗ[k] Representation.invariants σ where
  toFun x := ⟨e x.1, fun g ↦ by
    have h : e (ρ g x.1) = σ g (e x.1) := LinearMap.congr_fun (e.isIntertwining' g) x.1
    change σ g (e x.1) = e x.1
    rw [← h, x.2 g]⟩
  invFun y := ⟨e.symm y.1, fun g ↦ by
    have h : e.symm (σ g y.1) = ρ g (e.symm y.1) :=
      LinearMap.congr_fun (e.symm.isIntertwining' g) y.1
    change ρ g (e.symm y.1) = e.symm y.1
    rw [← h, y.2 g]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_add' a b := Subtype.ext (_root_.map_add e a.1 b.1)
  map_smul' r a := Subtype.ext (_root_.map_smul e r a.1)

/-- **All-degree coprime tensor-invariant dimension formula**: when `V ◁ G` has index coprime to
`p` and `A : FDRep (ZMod p) (G ⧸ V)` is inflated to `G`,
`dim Hⁿ(G, Inf A) = dim (Hⁿ(V, 𝔽_p) ⊗ A)^{G ⧸ V}`. -/
theorem finrank_continuousCohomology_quotInflMod_eq_invariants {G : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (V : OpenNormalSubgroup G) [CompactSpace V.toSubgroup] (p : ℕ) [Fact p.Prime]
    (hcop : V.toSubgroup.index.Coprime p) (A : FDRep (ZMod p) (G ⧸ V.toSubgroup)) (n : ℕ) :
    let _ : DistribMulAction G (ZMod p) := trivialZModAction p G
    let _ : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
    let _ : Module (ZMod p) (continuousCohomology n (ofDiscreteModule ℤ G (QuotInflMod A))) :=
      moduleZModContinuousCohomology p (ZModModule.char_nsmul_eq_zero p) n
    let _ : Module (ZMod p) (continuousCohomology n (ofDiscreteModule ℤ V.toSubgroup (ZMod p))) :=
      moduleZModContinuousCohomology p (ZModModule.char_nsmul_eq_zero p) n
    finrank (ZMod p) (continuousCohomology n (ofDiscreteModule ℤ G (QuotInflMod A))) =
      finrank (ZMod p) (Representation.invariants
        ((conjQuotRep (G := G) (M := ZMod p) V.toSubgroup p
          (ZModModule.char_nsmul_eq_zero p) n).tprod A.ρ)) := by
  let _ : DistribMulAction G (ZMod p) := trivialZModAction p G
  let _ : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
  let _ : Module (ZMod p) (continuousCohomology n (ofDiscreteModule ℤ G (QuotInflMod A))) :=
    moduleZModContinuousCohomology p (ZModModule.char_nsmul_eq_zero p) n
  let _ : Module (ZMod p) (continuousCohomology n (ofDiscreteModule ℤ V.toSubgroup (ZMod p))) :=
    moduleZModContinuousCohomology p (ZModModule.char_nsmul_eq_zero p) n
  let _ : Module (ZMod p) (continuousCohomology n
      (ofDiscreteModule ℤ V.toSubgroup (QuotInflMod A))) :=
    moduleZModContinuousCohomology p (ZModModule.char_nsmul_eq_zero p) n
  let ρQ : Representation (ZMod p) (G ⧸ V.toSubgroup) (QuotInflMod A) := A.ρ
  have e1 := coprimeDescentEquiv (M := QuotInflMod A) V p (ZModModule.char_nsmul_eq_zero p) hcop n
  have e2 := cohomologyTensorRepEquiv (M := QuotInflMod A) V.toSubgroup p
    (fun v hv x ↦ quotInflMod_smul_eq_self A hv x) ρQ (fun g x ↦ (quotInflMod_smul A g x).symm) n
  exact e1.finrank_eq.trans (invariantsEquivOfRepEquiv e2).symm.finrank_eq

end CoprimeTensorDescent

/-! ### 2. Equivariant `S`-Unit Lattice Defect in `G₀(𝔽_p[G])` -/

section SUnitLatticeDefect

attribute [local instance] Finsupp.comapSMul Finsupp.comapMulAction Finsupp.comapDistribMulAction
  comapSMulCommClass NumberField.RingOfIntegers.unitsMulDistribMulAction

private theorem finite_of_moduleFinite_int_and_zmod {M : Type} [AddCommGroup M]
    [Module.Finite ℤ M] {p : ℕ} [Fact p.Prime] [Module (ZMod p) M] : Finite M := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := M)
  have hspan : Submodule.span (ZMod p) (s : Set M) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun m ↦ ?_
    have hm : m ∈ Submodule.span ℤ (s : Set M) := hs.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (fun x hx ↦ Submodule.subset_span hx)
      (Submodule.zero_mem _) (fun x y _ _ hx hy ↦ Submodule.add_mem _ hx hy)
      (fun a x _ hx ↦ ?_) hm
    rw [← Int.cast_smul_eq_zsmul (ZMod p) a x]
    exact Submodule.smul_mem _ _ hx
  have _ : Module.Finite (ZMod p) M := ⟨⟨s, hspan⟩⟩
  exact Module.finite_of_finite (ZMod p)

private theorem finite_of_moduleFinite_int_of_nsmul_eq_zero {M : Type} [AddCommGroup M]
    [Module.Finite ℤ M] {p : ℕ} [Fact p.Prime] (hM : ∀ m : M, p • m = 0) : Finite M :=
  @finite_of_moduleFinite_int_and_zmod M _ _ p _ (AddCommGroup.zmodModule hM)

/-- Finiteness of `M / p M` for a finitely generated `ℤ`-module `M`. -/
theorem finite_quotSMulTop_of_moduleFinite {M : Type} [AddCommGroup M]
    [Module.Finite ℤ M] (p : ℕ) [Fact p.Prime] : Finite (QuotSMulTop (p : ℤ) M) := by
  refine finite_of_moduleFinite_int_of_nsmul_eq_zero (p := p) fun q ↦
    Submodule.Quotient.induction_on _ q fun m ↦ ?_
  change Submodule.Quotient.mk (p • m) = (0 : QuotSMulTop (p : ℤ) M)
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨m, Submodule.mem_top, natCast_zsmul m p⟩

/-- Finiteness of `M[p]` for a finitely generated `ℤ`-module `M`. -/
theorem finite_torsionBy_of_moduleFinite {M : Type} [AddCommGroup M]
    [Module.Finite ℤ M] (p : ℕ) [Fact p.Prime] : Finite (Submodule.torsionBy ℤ M (p : ℤ)) :=
  finite_of_moduleFinite_int_of_nsmul_eq_zero (p := p) fun x ↦ Subtype.ext <| by
    have hx : (p : ℤ) • x.1 = 0 := (Submodule.mem_torsionBy_iff _ _).mp x.2
    rwa [natCast_zsmul] at hx

private theorem latticeDefect_eq_of_isBaseChange {k G K V M N : Type} [Field k] [Group G]
    [Finite G] [CommRing K] [Nontrivial K] [Algebra ℚ K] [AddCommGroup V] [Module K V]
    (p : ℕ) [Fact p.Prime] (ρ : Representation K G V)
    [AddCommGroup M] [DistribMulAction G M] [Module.Free ℤ M] [Module.Finite ℤ M]
    [AddCommGroup N] [DistribMulAction G N] [Module.Free ℤ N]
    {i : M →ₗ[ℤ] V} {j : N →ₗ[ℤ] V} (hi : IsBaseChange K i) (hj : IsBaseChange K j)
    (hiG : ∀ (g : G) (x : M), i (g • x) = ρ g (i x))
    (hjG : ∀ (g : G) (y : N), j (g • y) = ρ g (j y)) :
    let _ : Finite (QuotSMulTop (p : ℤ) M) := finite_quotSMulTop_of_moduleFinite p
    let _ : Finite (Submodule.torsionBy ℤ M (p : ℤ)) := finite_torsionBy_of_moduleFinite p
    have _ : Module.Finite ℤ N :=
      Module.Finite.of_basis ((Module.Free.chooseBasis ℤ N).reindex
        ((hj.basis (Module.Free.chooseBasis ℤ N)).indexEquiv
          (hi.basis (Module.Free.chooseBasis ℤ M))))
    let _ : Finite (QuotSMulTop (p : ℤ) N) := finite_quotSMulTop_of_moduleFinite p
    let _ : Finite (Submodule.torsionBy ℤ N (p : ℤ)) := finite_torsionBy_of_moduleFinite p
    latticeDefect k G p M = latticeDefect k G p N := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let ρM := Representation.ofDistribMulAction ℤ G M
  let ρN := Representation.ofDistribMulAction ℤ G N
  let bM := Module.Free.chooseBasis ℤ M
  let bN₀ := Module.Free.chooseBasis ℤ N
  let bN := bN₀.reindex ((hj.basis bN₀).indexEquiv (hi.basis bM))
  have _ : Module.Finite ℤ N := Module.Finite.of_basis bN
  let _ : Finite (QuotSMulTop (p : ℤ) M) := finite_quotSMulTop_of_moduleFinite p
  let _ : Finite (Submodule.torsionBy ℤ M (p : ℤ)) := finite_torsionBy_of_moduleFinite p
  let _ : Finite (QuotSMulTop (p : ℤ) N) := finite_quotSMulTop_of_moduleFinite p
  let _ : Finite (Submodule.torsionBy ℤ N (p : ℤ)) := finite_torsionBy_of_moduleFinite p
  let A g := LinearMap.toMatrix bM bM (ρM g)
  let B g := LinearMap.toMatrix bN bN (ρN g)
  set X := (hj.basis bN).toMatrix (hi.basis bM) with hX_def
  have hX : X.det ≠ 0 :=
    Matrix.det_ne_zero_of_right_inverse (Module.Basis.toMatrix_mul_toMatrix_flip _ _)
  have hρM (g : G) : ρ g = hi.endHom (ρM g) :=
    hi.algHom_ext _ _ fun x ↦ by
      rw [IsBaseChange.endHom_comp_apply, Representation.ofDistribMulAction_apply_apply, hiG]
  have hρN (g : G) : ρ g = hj.endHom (ρN g) :=
    hj.algHom_ext _ _ fun y ↦ by
      rw [IsBaseChange.endHom_comp_apply, Representation.ofDistribMulAction_apply_apply, hjG]
  have hXG (g : G) : (B g).map (algebraMap ℤ K) * X = X * (A g).map (algebraMap ℤ K) := by
    rw [← IsBaseChange.endHom_toMatrix (ibcM := hj) (b := bN) (f := ρN g),
      ← IsBaseChange.endHom_toMatrix (ibcM := hi) (b := bM) (f := ρM g), ← hρM, ← hρN, hX_def,
      linearMap_toMatrix_mul_basis_toMatrix, basis_toMatrix_mul_linearMap_toMatrix]
  obtain ⟨Y, hY, hYG⟩ := Matrix.exists_det_ne_zero_forall_mul_eq_mul_of_algebraMap (F := ℚ)
    (fun g ↦ (A g).map (algebraMap ℤ ℚ)) (fun g ↦ (B g).map (algebraMap ℤ ℚ)) hX
    fun g ↦ by
      simpa only [Matrix.map_map, Function.comp_def, algebraMap_int_eq, Int.coe_castRingHom,
        map_intCast] using hXG g
  let cM := Algebra.TensorProduct.basis ℚ bM
  let cN := Algebra.TensorProduct.basis ℚ bN
  have hYu : IsUnit Y.det := isUnit_iff_ne_zero.2 hY
  let e : ℚ ⊗[ℤ] M ≃ₗ[ℚ] ℚ ⊗[ℤ] N := LinearEquiv.ofLinearMap (Matrix.toLin cM cN Y)
    (Matrix.toLin cN cM Y⁻¹) (by rw [← Matrix.toLin_mul, Y.mul_nonsing_inv hYu, Matrix.toLin_one])
    (by rw [← Matrix.toLin_mul, Y.nonsing_inv_mul hYu, Matrix.toLin_one])
  have he (g : G) : e.toLinearMap ∘ₗ Representation.baseChange ℚ ρM g =
      Representation.baseChange ℚ ρN g ∘ₗ e.toLinearMap :=
    (LinearMap.toMatrix cM cN).injective <| by
      rw [LinearMap.toMatrix_comp cM cM cN, LinearMap.toMatrix_comp cM cN cN,
        Representation.baseChange_apply, Representation.baseChange_apply,
        LinearMap.toMatrix_baseChange, LinearMap.toMatrix_baseChange,
        LinearEquiv.toLinearMap_ofLinearMap, LinearMap.toMatrix_toLin, hYG]
  obtain ⟨φ, hφ, hφfin⟩ := (Representation.Equiv.mk e he).exists_injective_finite_quotient_range
  let f : M →+[G] N :=
    { φ.toLinearMap.toAddMonoidHom with
      map_smul' := fun g x ↦ Representation.IntertwiningMap.isIntertwining _ _ φ g x }
  have _ : Finite (N ⧸ (f : M →+ N).range) := hφfin
  have _ : (f : M →+ N).range.FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
  exact latticeDefect_eq_of_finiteIndex k G p f hφ

private def augFinsuppSubmodule (X : Type) : Submodule ℤ (X →₀ ℤ) :=
  LinearMap.ker (Finsupp.linearCombination ℤ (fun _ : X ↦ (1 : ℤ)))

private theorem mem_augFinsuppSubmodule_iff {X : Type} [Fintype X] (f : X →₀ ℤ) :
    f ∈ augFinsuppSubmodule X ↔ ∑ x : X, f x = 0 := by
  simp only [augFinsuppSubmodule, LinearMap.mem_ker, Finsupp.linearCombination_apply,
    zsmul_eq_mul, mul_one]
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  rfl

@[instance_reducible] private def augFinsuppDistribMulAction {G X : Type} [Group G] [Fintype X]
    [MulAction G X] : DistribMulAction G (augFinsuppSubmodule X) :=
  (augFinsuppSubmodule X).toAddSubgroup.restrictDistribMulAction fun g f hf ↦ by
    rw [Submodule.mem_toAddSubgroup, mem_augFinsuppSubmodule_iff] at hf ⊢
    calc ∑ x : X, (g • f) x
        = ∑ x : X, f (g⁻¹ • x) := Finset.sum_congr rfl fun x _ ↦ Finsupp.comapSMul_apply g f x
      _ = ∑ x : X, f x := Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ (fun _ ↦ rfl)
      _ = 0 := hf

private def augFinsuppCoordEquiv {X : Type} [Fintype X] [DecidableEq X] (x₀ : X) :
    augFinsuppSubmodule X ≃ₗ[ℤ] ({x : X // x ≠ x₀} → ℤ) :=
  LinearEquiv.ofBijective
    { toFun := fun f x ↦ f.1 x.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl } <| by
    refine ⟨(injective_iff_map_eq_zero _).2 fun f hf ↦ ?_, fun y ↦ ?_⟩
    · have hf' (x : X) (hx : x ≠ x₀) : f.1 x = 0 := congrFun hf ⟨x, hx⟩
      have h0 := (mem_augFinsuppSubmodule_iff f.1).mp f.2
      rw [Fintype.sum_eq_single x₀ hf'] at h0
      refine Subtype.ext (Finsupp.ext fun x ↦ ?_)
      by_cases hx : x = x₀
      · simpa [hx] using h0
      · exact hf' x hx
    · let g : X → ℤ := fun x ↦ if h : x = x₀ then -∑ i, y i else y ⟨x, h⟩
      have hg : ∑ x : X, g x = 0 := by
        rw [Fintype.sum_eq_add_sum_subtype_ne _ x₀,
          Fintype.sum_congr _ _ fun x : {x // x ≠ x₀} ↦ (by simp [g, x.2] : g x = y x)]
        simp [g]
      refine ⟨⟨Finsupp.equivFunOnFinite.symm g,
        (mem_augFinsuppSubmodule_iff _).mpr hg⟩, funext fun x ↦ ?_⟩
      have hx : (Finsupp.equivFunOnFinite.symm g) x.1 = g x.1 :=
        congrFun (Finsupp.equivFunOnFinite.apply_symm_apply g) x.1
      change (Finsupp.equivFunOnFinite.symm g) x.1 = y x
      rw [hx]
      simp [g, x.2]

@[instance_reducible] private def trivialIntDistribMulAction (G : Type) [Group G] :
    DistribMulAction G ℤ where
  smul _ n := n
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

private theorem latticeDefect_augFinsupp {G X : Type} [Group G] [Finite G] [Fintype X] [Nonempty X]
    [MulAction G X] (p : ℕ) [Fact p.Prime] :
    let _ : DistribMulAction G (augFinsuppSubmodule X) := augFinsuppDistribMulAction
    let _ : Finite (QuotSMulTop (p : ℤ) (augFinsuppSubmodule X)) :=
      finite_quotSMulTop_of_moduleFinite p
    let _ : Finite (Submodule.torsionBy ℤ (augFinsuppSubmodule X) (p : ℤ)) :=
      finite_torsionBy_of_moduleFinite p
    latticeDefect (ZMod p) G p (augFinsuppSubmodule X) + 1 = permK0 (ZMod p) G X := by
  classical
  let _ : DistribMulAction G (augFinsuppSubmodule X) := augFinsuppDistribMulAction
  let _ : DistribMulAction G ℤ := trivialIntDistribMulAction G
  let _ : Finite (QuotSMulTop (p : ℤ) (augFinsuppSubmodule X)) :=
    finite_quotSMulTop_of_moduleFinite p
  let _ : Finite (Submodule.torsionBy ℤ (augFinsuppSubmodule X) (p : ℤ)) :=
    finite_torsionBy_of_moduleFinite p
  let _ : Finite (QuotSMulTop (p : ℤ) (X →₀ ℤ)) := finite_quotSMulTop_of_moduleFinite p
  let _ : Finite (Submodule.torsionBy ℤ (X →₀ ℤ) (p : ℤ)) := finite_torsionBy_of_moduleFinite p
  let incl : augFinsuppSubmodule X →+[G] (X →₀ ℤ) :=
    { (augFinsuppSubmodule X).toAddSubgroup.subtype with map_smul' := fun _ _ ↦ rfl }
  let aug : (X →₀ ℤ) →+[G] ℤ :=
    { toFun := fun f ↦ ∑ x : X, f x
      map_zero' := by simp
      map_add' := fun a b ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun g f ↦ by
        change ∑ x : X, (g • f) x = ∑ x : X, f x
        calc ∑ x : X, (g • f) x
            = ∑ x : X, f (g⁻¹ • x) := Finset.sum_congr rfl fun x _ ↦ Finsupp.comapSMul_apply g f x
          _ = ∑ x : X, f x := Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ (fun _ ↦ rfl) }
  have hincl : Function.Injective incl := Subtype.val_injective
  have hex : Function.Exact incl aug := fun f ↦ by
    constructor
    · intro hf
      exact ⟨⟨f, (mem_augFinsuppSubmodule_iff f).mpr hf⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact (mem_augFinsuppSubmodule_iff a.1).mp a.2
  have hsurj : Function.Surjective aug := fun n ↦ by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    refine ⟨Finsupp.single x₀ n, ?_⟩
    change ∑ x : X, Finsupp.single x₀ n x = n
    simp
  have hadd := latticeDefect_add_of_exact (ZMod p) G p incl aug hincl hex hsurj
  rw [latticeDefect_finsupp_int (ZMod p) G p X,
    latticeDefect_int_eq_one (ZMod p) G p (fun _ _ ↦ rfl)] at hadd
  exact hadd.symm

private theorem latticeDefect_units_eq {F E : Type} [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] (p : ℕ) [Fact p.Prime] :
    let _ : Finite (QuotSMulTop (p : ℤ) (Additive (𝓞 E)ˣ)) :=
      finite_quotSMulTop_of_moduleFinite p
    let _ : Finite (Submodule.torsionBy ℤ (Additive (𝓞 E)ˣ) (p : ℤ)) :=
      finite_torsionBy_of_moduleFinite p
    latticeDefect (ZMod p) (E ≃ₐ[F] E) p (Additive (𝓞 E)ˣ) + 1 =
      permK0 (ZMod p) (E ≃ₐ[F] E) (InfinitePlace E) := by
  classical
  let _ : Finite (QuotSMulTop (p : ℤ) (Additive (𝓞 E)ˣ)) :=
    finite_quotSMulTop_of_moduleFinite p
  let _ : Finite (Submodule.torsionBy ℤ (Additive (𝓞 E)ˣ) (p : ℤ)) :=
    finite_torsionBy_of_moduleFinite p
  let UL := (TauCeti.NumberField.Units.unitLatticeSubrep F E).toSubmodule
  let _ : DistribMulAction (E ≃ₐ[F] E) UL :=
    { smul := fun σ x ↦ (TauCeti.NumberField.Units.unitLatticeSubrep F E).toRepresentation σ x
      one_smul := fun x ↦ by
        change (TauCeti.NumberField.Units.unitLatticeSubrep F E).toRepresentation 1 x = x
        rw [map_one]
        rfl
      mul_smul := fun σ₁ σ₂ x ↦ by
        change (TauCeti.NumberField.Units.unitLatticeSubrep F E).toRepresentation (σ₁ * σ₂) x = _
        rw [map_mul]
        rfl
      smul_zero := fun σ ↦ map_zero _
      smul_add := fun σ a b ↦ map_add _ a b }
  let eUL : NumberField.Units.unitLattice E ≃ₗ[ℤ] UL :=
    LinearEquiv.ofEq _ _ (TauCeti.NumberField.Units.toSubmodule_unitLatticeSubrep (K := F)
      (L := E)).symm
  have _ : Module.Free ℤ UL := Module.Free.of_equiv eUL
  have _ : Module.Finite ℤ UL := Module.Finite.equiv eUL
  let _ : Finite (QuotSMulTop (p : ℤ) UL) := finite_quotSMulTop_of_moduleFinite p
  let _ : Finite (Submodule.torsionBy ℤ UL (p : ℤ)) := finite_torsionBy_of_moduleFinite p
  let T : AddSubgroup (Additive (𝓞 E)ˣ) := (NumberField.Units.logEmbedding E).ker
  have hT_stab : ∀ (σ : E ≃ₐ[F] E) (x : Additive (𝓞 E)ˣ), x ∈ T → σ • x ∈ T := fun σ x hx ↦ by
    change NumberField.Units.logEmbedding E (σ • x) = 0
    have hx0 : NumberField.Units.logEmbedding E x = 0 := hx
    rw [TauCeti.NumberField.Units.logEmbedding_smul, hx0, _root_.map_zero]
  let _ : DistribMulAction (E ≃ₐ[F] E) T := T.restrictDistribMulAction hT_stab
  have _ : Finite T := by
    have hmem : ∀ x : T, Additive.toMul (α := (𝓞 E)ˣ) x.1 ∈ NumberField.Units.torsion E := fun x ↦
      (NumberField.Units.dirichletUnitTheorem.logEmbedding_eq_zero_iff (K := E)
        (x := Additive.toMul x.1)).mp x.2
    refine Finite.of_injective
      (fun x : T ↦ (⟨Additive.toMul x.1, hmem x⟩ : NumberField.Units.torsion E)) ?_
    intro a b hab
    exact Subtype.ext (Additive.toMul.injective
      (congrArg (fun z : NumberField.Units.torsion E ↦ (z : (𝓞 E)ˣ)) hab))
  let _ : Finite (QuotSMulTop (p : ℤ) T) := finite_quotSMulTop_of_moduleFinite p
  let _ : Finite (Submodule.torsionBy ℤ T (p : ℤ)) := finite_torsionBy_of_moduleFinite p
  let iT : T →+[E ≃ₐ[F] E] Additive (𝓞 E)ˣ :=
    { T.subtype with map_smul' := fun _ _ ↦ rfl }
  let qLog : Additive (𝓞 E)ˣ →+[E ≃ₐ[F] E] UL :=
    { toFun := fun x ↦ ⟨NumberField.Units.logEmbedding E x, by
        dsimp only [UL]
        rw [TauCeti.NumberField.Units.toSubmodule_unitLatticeSubrep]
        exact ⟨x, trivial, rfl⟩⟩
      map_zero' := Subtype.ext (_root_.map_zero _)
      map_add' := fun a b ↦ Subtype.ext (_root_.map_add _ a b)
      map_smul' := fun σ x ↦ Subtype.ext <|
        (TauCeti.NumberField.Units.logEmbedding_smul σ x).trans
          (Representation.restrictScalars_apply ℤ _ _ _).symm }
  have hqSurj : Function.Surjective qLog := fun y ↦ by
    have hy : (y : NumberField.Units.dirichletUnitTheorem.logSpace E) ∈
        NumberField.Units.unitLattice E := by
      rw [← TauCeti.NumberField.Units.toSubmodule_unitLatticeSubrep (K := F)]
      exact y.2
    obtain ⟨x, -, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩
  have haddLog := latticeDefect_add_of_exact (ZMod p) (E ≃ₐ[F] E) p iT qLog
    Subtype.val_injective (fun x ↦ ⟨fun hx ↦ ⟨⟨x, congrArg Subtype.val hx⟩, rfl⟩,
      fun ⟨t, ht⟩ ↦ Subtype.ext (ht ▸ t.2)⟩) hqSurj
  rw [latticeDefect_eq_zero_of_finite (ZMod p) (E ≃ₐ[F] E) p T, zero_add] at haddLog
  let _ : DistribMulAction (E ≃ₐ[F] E) (augFinsuppSubmodule (InfinitePlace E)) :=
    augFinsuppDistribMulAction
  let eCoord := augFinsuppCoordEquiv (NumberField.Units.dirichletUnitTheorem.w₀ (K := E))
  have _ : Module.Free ℤ (augFinsuppSubmodule (InfinitePlace E)) := Module.Free.of_equiv eCoord.symm
  let _ : Finite (QuotSMulTop (p : ℤ) (augFinsuppSubmodule (InfinitePlace E))) :=
    finite_quotSMulTop_of_moduleFinite p
  let _ : Finite (Submodule.torsionBy ℤ (augFinsuppSubmodule (InfinitePlace E)) (p : ℤ)) :=
    finite_torsionBy_of_moduleFinite p
  let augToLog : augFinsuppSubmodule (InfinitePlace E) →ₗ[ℤ]
      NumberField.Units.dirichletUnitTheorem.logSpace E :=
    Fintype.linearCombination ℤ
      (Pi.basisFun ℝ {w : InfinitePlace E // w ≠ NumberField.Units.dirichletUnitTheorem.w₀}) ∘ₗ
      eCoord.toLinearMap
  have haug_apply (v : augFinsuppSubmodule (InfinitePlace E))
      (w : {w : InfinitePlace E // w ≠ NumberField.Units.dirichletUnitTheorem.w₀}) :
      augToLog v w = (v.1 w.1 : ℝ) := by
    simp only [augToLog, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Fintype.linearCombination_apply, Finset.sum_apply, Pi.basisFun_apply]
    simpa [Pi.single_apply] using show ((eCoord v w : ℤ) : ℝ) = (v.1 w.1 : ℝ) from rfl
  have hiUL : IsBaseChange ℝ UL.subtype := by
    rw [show UL = NumberField.Units.unitLattice E from
      TauCeti.NumberField.Units.toSubmodule_unitLatticeSubrep (K := F) (L := E)]
    exact ZLattice.isBaseChange_subtype ℝ _
  have hjAug : IsBaseChange ℝ augToLog :=
    (IsBaseChange.of_fintype_basis ℤ (Pi.basisFun ℝ _)).comp_equiv eCoord
  have hUL_eq_aug : latticeDefect (ZMod p) (E ≃ₐ[F] E) p UL =
      latticeDefect (ZMod p) (E ≃ₐ[F] E) p (augFinsuppSubmodule (InfinitePlace E)) :=
    latticeDefect_eq_of_isBaseChange p (TauCeti.NumberField.Units.logSpaceRep F E) hiUL hjAug
      (fun σ x ↦ by
        change (((TauCeti.NumberField.Units.unitLatticeSubrep F E).toRepresentation σ x :
          UL) : NumberField.Units.dirichletUnitTheorem.logSpace E) = _
        simp [Subrepresentation.toRepresentation_apply])
      (fun σ v ↦ by
        have hext : TauCeti.NumberField.Units.logSpaceExtend E (augToLog v) =
            fun t ↦ (v.1 t : ℝ) := by
          have hv : augToLog v = fun w ↦ (v.1 w.1 : ℝ) := funext (haug_apply v)
          rw [hv]
          exact TauCeti.NumberField.Units.logSpaceExtend_eq_self
            (f := fun t ↦ (v.1 t : ℝ)) (by exact_mod_cast (mem_augFinsuppSubmodule_iff v.1).mp v.2)
        funext w
        rw [TauCeti.NumberField.Units.logSpaceRep_apply, hext, haug_apply]
        exact congrArg (Int.cast : ℤ → ℝ) (Finsupp.comapSMul_apply σ v.1 w.1))
  dsimp only
  rw [haddLog, hUL_eq_aug]
  exact latticeDefect_augFinsupp p

/-- **Equivariant `S`-unit lattice defect**: for any finite Galois extension `E / F` of number
fields and finite set `S_F` of finite places of `F`,
`latticeDefect (ZMod p) (E ≃ₐ[F] E) p (U_{S_E}(E)) + 1 = [𝔽_p[InfinitePlace E]] + [𝔽_p[S_E]]`
in `G₀(𝔽_p[Gal(E/F)])`. -/
theorem latticeDefect_sUnits_eq {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (S_F : Finset (HeightOneSpectrum (𝓞 F))) (p : ℕ) [Fact p.Prime] :
    let S_E := primesAbove (𝓞 F) (𝓞 E) (S_F : Set (HeightOneSpectrum (𝓞 F)))
    let _ : Finite S_E := (primesAbove_finite (𝓞 F) (𝓞 E) S_F.finite_toSet).to_subtype
    let _ : Module.Finite ℤ (Additive (S_E.unit E)) :=
      Module.Finite.iff_addGroup_fg.mpr (AddGroup.fg_iff_mul_fg.mpr inferInstance)
    let _ : Finite (QuotSMulTop (p : ℤ) (Additive (S_E.unit E))) :=
      finite_quotSMulTop_of_moduleFinite p
    let _ : Finite (Submodule.torsionBy ℤ (Additive (S_E.unit E)) (p : ℤ)) :=
      finite_torsionBy_of_moduleFinite p
    latticeDefect (ZMod p) (E ≃ₐ[F] E) p (Additive (S_E.unit E)) + 1 =
      permK0 (ZMod p) (E ≃ₐ[F] E) (InfinitePlace E) +
        permK0 (ZMod p) (E ≃ₐ[F] E) ↥S_E := by
  classical
  let S_E := primesAbove (𝓞 F) (𝓞 E) (S_F : Set (HeightOneSpectrum (𝓞 F)))
  let _ : Finite S_E := (primesAbove_finite (𝓞 F) (𝓞 E) S_F.finite_toSet).to_subtype
  let _ : Fintype S_E := Fintype.ofFinite S_E
  have _ : Module.Finite ℤ (Additive (S_E.unit E)) :=
    Module.Finite.iff_addGroup_fg.mpr (AddGroup.fg_iff_mul_fg.mpr inferInstance)
  let _ : Finite (QuotSMulTop (p : ℤ) (Additive (S_E.unit E))) :=
    finite_quotSMulTop_of_moduleFinite p
  let _ : Finite (Submodule.torsionBy ℤ (Additive (S_E.unit E)) (p : ℤ)) :=
    finite_torsionBy_of_moduleFinite p
  let _ : Finite (QuotSMulTop (p : ℤ) (Additive (𝓞 E)ˣ)) :=
    finite_quotSMulTop_of_moduleFinite p
  let _ : Finite (Submodule.torsionBy ℤ (Additive (𝓞 E)ˣ) (p : ℤ)) :=
    finite_torsionBy_of_moduleFinite p
  let _ : Finite (QuotSMulTop (p : ℤ) (S_E →₀ ℤ)) := finite_quotSMulTop_of_moduleFinite p
  let _ : Finite (Submodule.torsionBy ℤ (S_E →₀ ℤ) (p : ℤ)) := finite_torsionBy_of_moduleFinite p
  have hsymmFun : ∀ (f : S_E → ℤ) (w : S_E), (Finsupp.equivFunOnFinite.symm f) w = f w :=
    fun f w ↦ congrFun (Finsupp.equivFunOnFinite.apply_symm_apply f) w
  let valMap : Additive (S_E.unit E) →+[E ≃ₐ[F] E] (S_E →₀ ℤ) :=
    { toFun := fun u ↦ Finsupp.equivFunOnFinite.symm fun w ↦
        Multiplicative.toAdd (Set.unitValuation S_E E u.toMul w)
      map_zero' := Finsupp.ext fun w ↦ by
        rw [hsymmFun, toMul_zero, map_one, Pi.one_apply, toAdd_one, Finsupp.zero_apply]
      map_add' := fun a b ↦ Finsupp.ext fun w ↦ by
        rw [Finsupp.add_apply, hsymmFun, hsymmFun, hsymmFun, toMul_add, map_mul, Pi.mul_apply,
          toAdd_mul]
      map_smul' := fun σ u ↦ Finsupp.ext fun w ↦ by
        rw [Finsupp.comapSMul_apply, hsymmFun, hsymmFun]
        have h := valuationOfNeZero_smul_primesAbove (S_F : Set _) σ (σ⁻¹ • w) u.toMul
        have h1 : Multiplicative.toAdd (Set.unitValuation S_E E (σ • u).toMul w) =
            Multiplicative.toAdd (w.1.valuationOfNeZero (σ • (u.toMul : Eˣ))) := by
          rw [Set.unitValuation_apply]
          rfl
        have h2 : Multiplicative.toAdd (Set.unitValuation S_E E u.toMul (σ⁻¹ • w)) =
            Multiplicative.toAdd ((σ⁻¹ • w).1.valuationOfNeZero (u.toMul : Eˣ)) := by
          rw [Set.unitValuation_apply]
        rw [MonoidHom.id_apply, h1, h2]
        simpa only [smul_inv_smul] using congrArg Multiplicative.toAdd h }
  let I : AddSubgroup (S_E →₀ ℤ) := valMap.toAddMonoidHom.range
  have hI_stab : ∀ (σ : E ≃ₐ[F] E) (x : S_E →₀ ℤ), x ∈ I → σ • x ∈ I := by
    rintro σ _ ⟨u, rfl⟩
    exact ⟨σ • u, map_smul valMap σ u⟩
  let _ : DistribMulAction (E ≃ₐ[F] E) I := I.restrictDistribMulAction hI_stab
  have _ : Module.Finite ℤ I := Module.Finite.of_surjective
    (valMap.toAddMonoidHom.rangeRestrict).toIntLinearMap
    valMap.toAddMonoidHom.rangeRestrict_surjective
  let _ : Finite (QuotSMulTop (p : ℤ) I) := finite_quotSMulTop_of_moduleFinite p
  let _ : Finite (Submodule.torsionBy ℤ I (p : ℤ)) := finite_torsionBy_of_moduleFinite p
  have hI_finIdx : I.FiniteIndex := by
    let eVal : (S_E →₀ ℤ) →+ Additive (S_E → Multiplicative ℤ) :=
      { toFun := fun f ↦ .ofMul fun w ↦ .ofAdd (f w)
        map_zero' := Additive.toMul.injective (funext fun _ ↦ rfl)
        map_add' := fun _ _ ↦ Additive.toMul.injective (funext fun _ ↦ rfl) }
    have _ : (Set.unitValuation S_E E).range.toAddSubgroup.FiniteIndex :=
      Subgroup.finiteIndex_toAddSubgroup_iff.mpr (finiteIndex_range_unitValuation (𝓞 E) E S_E)
    refine AddSubgroup.finiteIndex_of_le
      (H := (Set.unitValuation S_E E).range.toAddSubgroup.comap eVal) ?_
    rintro f ⟨u, hu⟩
    refine ⟨Additive.ofMul u, Finsupp.ext fun w ↦ ?_⟩
    simpa [valMap, eVal] using congrArg Multiplicative.toAdd (congrFun hu w)
  let iI : I →+[E ≃ₐ[F] E] (S_E →₀ ℤ) :=
    { I.subtype with map_smul' := fun _ _ ↦ rfl }
  have hI_eq : latticeDefect (ZMod p) (E ≃ₐ[F] E) p I = permK0 (ZMod p) (E ≃ₐ[F] E) ↥S_E := by
    have _ : (iI : I →+ (S_E →₀ ℤ)).range.FiniteIndex := by
      have hr : (iI : I →+ (S_E →₀ ℤ)).range = I := AddSubgroup.range_subtype I
      rw [hr]
      exact hI_finIdx
    rw [latticeDefect_eq_of_finiteIndex (ZMod p) (E ≃ₐ[F] E) p iI Subtype.val_injective,
      latticeDefect_finsupp_int]
  let inclU : Additive (𝓞 E)ˣ →+[E ≃ₐ[F] E] Additive (S_E.unit E) :=
    { toFun := fun u ↦ Additive.ofMul ⟨((Set.unitEmptyEquivUnits E).symm u.toMul : Eˣ),
        Set.unit_mono E (Set.empty_subset S_E) ((Set.unitEmptyEquivUnits E).symm u.toMul).2⟩
      map_zero' := Additive.toMul.injective (Subtype.ext (by simp))
      map_add' := fun a b ↦ Additive.toMul.injective (Subtype.ext (by simp))
      map_smul' := fun σ u ↦ Additive.toMul.injective (Subtype.ext (Units.ext <| by
        have hsymm : ∀ a : (𝓞 E)ˣ, (((Set.unitEmptyEquivUnits E).symm a : Eˣ) : E) =
            algebraMap (𝓞 E) E (a : 𝓞 E) := fun a ↦ by
          have hv := Set.algebraMap_unitEmptyEquivUnits_apply E ((Set.unitEmptyEquivUnits E).symm a)
          rw [MulEquiv.apply_symm_apply] at hv
          exact hv.symm
        change (((Set.unitEmptyEquivUnits E).symm (σ • u.toMul) : Eˣ) : E) =
          σ (((Set.unitEmptyEquivUnits E).symm u.toMul : Eˣ) : E)
        rw [hsymm, hsymm]
        exact NumberField.algebraMap_smul_eq_apply σ (u.toMul : 𝓞 E))) }
  let projI : Additive (S_E.unit E) →+[E ≃ₐ[F] E] I :=
    { valMap.toAddMonoidHom.rangeRestrict with
      map_smul' := fun σ u ↦ Subtype.ext (map_smul valMap σ u) }
  have hinclU : Function.Injective inclU := fun a b hab ↦
    Additive.toMul.injective ((Set.unitEmptyEquivUnits E).symm.injective (Subtype.ext <| by
      exact congrArg (fun z : Additive (S_E.unit E) ↦ (z.toMul : Eˣ)) hab))
  have hexU : Function.Exact inclU projI := fun u ↦ by
    have hker : projI u = 0 ↔ (u.toMul : Eˣ) ∈ (∅ : Set (HeightOneSpectrum (𝓞 E))).unit E := by
      rw [Subtype.ext_iff, AddSubgroup.coe_zero]
      change valMap u = 0 ↔ _
      rw [← Subgroup.mem_subgroupOf, ← Set.unitValuation_ker, MonoidHom.mem_ker,
        Finsupp.ext_iff, funext_iff]
      refine forall_congr' fun w ↦ ?_
      change (Finsupp.equivFunOnFinite.symm fun w' ↦
        Multiplicative.toAdd (Set.unitValuation S_E E u.toMul w')) w = 0 ↔ _
      rw [hsymmFun]
      exact ⟨fun h ↦ Multiplicative.toAdd.injective (h.trans toAdd_one.symm),
        fun h ↦ (congrArg Multiplicative.toAdd h).trans toAdd_one⟩
    rw [hker]
    constructor
    · intro hu
      let w : (∅ : Set (HeightOneSpectrum (𝓞 E))).unit E := ⟨u.toMul, hu⟩
      refine ⟨Additive.ofMul (Set.unitEmptyEquivUnits E w), Additive.toMul.injective
        (Subtype.ext ?_)⟩
      change (((Set.unitEmptyEquivUnits E).symm (Set.unitEmptyEquivUnits E w) : Eˣ)) = u.toMul
      rw [MulEquiv.symm_apply_apply]
    · rintro ⟨a, rfl⟩
      exact ((Set.unitEmptyEquivUnits E).symm a.toMul).2
  have hadd := latticeDefect_add_of_exact (ZMod p) (E ≃ₐ[F] E) p inclU projI hinclU hexU
    valMap.toAddMonoidHom.rangeRestrict_surjective
  dsimp only
  rw [hadd, hI_eq, add_right_comm, latticeDefect_units_eq p]

end SUnitLatticeDefect

end PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

end
