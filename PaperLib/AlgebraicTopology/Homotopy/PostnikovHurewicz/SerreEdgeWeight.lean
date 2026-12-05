/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Tor
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PowerMapHurewicz
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreFirstDifferential
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.WhiteheadPowerWeight
public import TauCeti.AlgebraicTopology.Singular.Fibration.ArbitraryBase
public import TauCeti.AlgebraicTopology.Singular.Fibration.Convergence
public import TauCeti.Topology.CWComplex.Classical.Map
public import TauCeti.Topology.Homotopy.HurewiczFibration.Basic

import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.Algebra.Homology.SpectralObject.Comparison
import TauCeti.Algebra.Homology.SpectralSequence.Reindex
import TauCeti.AlgebraicTopology.Cellular.Chains
import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Sigma
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.Fibration.FirstPage
import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.Singular.Kunneth.Sequence
import TauCeti.AlgebraicTopology.Singular.Reduced
import TauCeti.Topology.CWComplex.Abstract.Classical
import TauCeti.Topology.CWComplex.Classical.CellularApproximation
import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence

/-!
# Equivariant Topological Serre Spectral Sequence and Base-Edge Construction

Constructs the equivariant homological Serre spectral sequence and strong base-edge filtration
(`EquivariantSerreBaseEdgeSS`) unconditionally from TauCeti's `TopCat.serreSpectralSequence`
under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`):

1. **Equivariant Spectral Sequence Lift (`equivariantSpectralSequence`)**: exposed lift of any
   spectral sequence `E` in `ModuleCat.{u} ℤ` with endomorphism `Φ : E ⟶ E` to
   `ModuleCat.{u} (Polynomial ℤ)` (with `@[simp]` term and differential formulas), plus exposed
   isomorphism transport (`EquivariantBaseEdgeSS.ofIso`, `EquivariantSerreBaseEdgeSS.ofIso`).
2. **Strong Non-Vacuous CW & Hurewicz Serre Constructions (`serreEquivariantBaseEdgeSSCW`,
   `serreEquivariantBaseEdgeSSHurewicz`)**: return `EquivariantSerreBaseEdgeSS`, certifying
   `Epi edgeTop`, all-degree base-row identifications `E²_{m, 0} ≅ H_m(B; ℤ)`, and pagewise
   object-and-differential isomorphisms matching TauCeti's Serre spectral sequence. Over simply
   connected bases, explicit `E²`-page, fibre-edge (`E²_{0, q} ≅ H_q(F; ℤ)`), and Universal
   Coefficient exact-sequence identifications are exported.
3. **Ground Witness and Non-Fibration Sharpness (`ground_circle_id_serreSS`,
   `isEmpty_equivariantSerreBaseEdgeSS_pempty_circle`)**: demonstrates non-vacuity on `𝟙 Circle`
   and proves `IsEmpty` on the empty-fibre map `PEmpty ⟶ Circle` in every degree `n`.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Limits MonoidalCategory Polynomial TauCeti
open Abelian (SpectralObject)
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PowerMapHurewicz
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.WhiteheadPowerWeight
open scoped BigOperators TensorProduct Topology Topology.Homotopy unitInterval

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreEdgeWeight

universe u

/-! ### 1. Equivariant Spectral Sequence Lift and Strong Base-Edge Structure -/

/-- **Equivariant Base-Edge Transfer Along Module Isomorphisms** (`\label{lem:ph-sew-of-iso}`):
transports an `EquivariantBaseEdgeSS n π₁` across `ℤ[X]`-module isomorphisms `eA : A₁ ≅ A₂` and
`eB : B₁ ≅ B₂` intertwining `π₁` and `π₂`. -/
@[expose] def EquivariantBaseEdgeSS.ofIso {n : ℕ} {A₁ B₁ A₂ B₂ : ModuleCat.{u} (Polynomial ℤ)}
    {π₁ : A₁ ⟶ B₁} {π₂ : A₂ ⟶ B₂} (S : EquivariantBaseEdgeSS n π₁)
    (eA : A₁ ≅ A₂) (eB : B₁ ≅ B₂) (hcomm : eA.hom ≫ π₂ = π₁ ≫ eB.hom) :
    EquivariantBaseEdgeSS n π₂ where
  ss := S.ss; firstQuadrant := S.firstQuadrant; rInf := S.rInf; two_le_rInf := S.two_le_rInf
  filtration p := (S.filtration p).map eA.hom.hom
  filtration_zero := by rw [S.filtration_zero, Submodule.map_bot]
  filtration_mono p hp := Submodule.map_mono (S.filtration_mono p hp)
  filtration_top := by
    rw [S.filtration_top, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective eA.hom).1 inferInstance)
  gradedQuotIso p hp := by
    obtain ⟨q, hq⟩ := S.gradedQuotIso p hp
    let res : ModuleCat.of (Polynomial ℤ) ((S.filtration (p + 1)).map eA.hom.hom) ⟶
        ModuleCat.of (Polynomial ℤ) (S.filtration (p + 1)) :=
      ModuleCat.ofHom
        { toFun := fun y ↦ ⟨eA.inv y.1, by
            obtain ⟨x, hx, hxy⟩ := y.2
            rwa [show eA.inv y.1 = x by
              rw [← hxy, ← ModuleCat.comp_apply, eA.hom_inv_id, ModuleCat.id_apply]]⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
    refine ⟨res ≫ q, fun y hy ↦ ⟨eA.inv y.1, hq (res y) hy, ?_⟩⟩
    rw [← ModuleCat.comp_apply, eA.inv_hom_id, ModuleCat.id_apply]
  edgeFactor := by
    obtain ⟨edgeTop, edgeMono, baseIso, hmono, hfac, hker⟩ := S.edgeFactor
    refine ⟨eA.inv ≫ edgeTop, edgeMono, baseIso ≪≫ eB, hmono,
      (Iso.inv_hom_id_assoc eA π₂).symm.trans <| (congrArg (eA.inv ≫ ·) hcomm).trans <|
        (congrArg (fun m ↦ eA.inv ≫ m ≫ eB.hom) hfac).trans
          (by simp only [Iso.trans_hom, Category.assoc]), ?_⟩
    ext y
    simp only [LinearMap.mem_ker, ModuleCat.hom_comp, LinearMap.comp_apply, Submodule.mem_map]
    refine ⟨fun hy ↦ ⟨eA.inv y, by rw [← hker]; exact hy,
      by rw [← ModuleCat.comp_apply, eA.inv_hom_id, ModuleCat.id_apply]⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    rw [show eA.inv (eA.hom x) = x by
      rw [← ModuleCat.comp_apply, eA.hom_inv_id, ModuleCat.id_apply], ← LinearMap.mem_ker, hker]
    exact hx

/-- Transporting an `EquivariantBaseEdgeSS` preserves its underlying spectral sequence. -/
@[simp] theorem EquivariantBaseEdgeSS.ofIso_ss {n : ℕ} {A₁ B₁ A₂ B₂ : ModuleCat.{u} (Polynomial ℤ)}
    {π₁ : A₁ ⟶ B₁} {π₂ : A₂ ⟶ B₂} (S : EquivariantBaseEdgeSS n π₁)
    (eA : A₁ ≅ A₂) (eB : B₁ ≅ B₂) (hcomm : eA.hom ≫ π₂ = π₁ ≫ eB.hom) :
    (EquivariantBaseEdgeSS.ofIso S eA eB hcomm).ss = S.ss := rfl

/-- Packages an equivariant `ℤ`-module isomorphism `e : A ≅ B` intertwining endomorphisms `ψA, ψB`
as a `ℤ[X]`-module isomorphism `aevalModuleObj ψA.hom ≅ aevalModuleObj ψB.hom`
(`\label{lem:ph-sew-aeval-iso}`). -/
@[expose] def aevalModuleIso {A B : ModuleCat.{u} ℤ} {ψA : A ⟶ A} {ψB : B ⟶ B}
    (e : A ≅ B) (he : e.hom ≫ ψB = ψA ≫ e.hom) :
    aevalModuleObj ψA.hom ≅ aevalModuleObj ψB.hom where
  hom := aevalModuleHom e.hom.hom (by rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, he])
  inv := aevalModuleHom e.inv.hom (by
    rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp]
    exact congrArg ModuleCat.Hom.hom
      (by rw [Iso.comp_inv_eq, Category.assoc, ← he, Iso.inv_hom_id_assoc]))
  hom_inv_id := by
    ext x; change Module.AEval'.of ψA.hom (e.inv (e.hom ((Module.AEval'.of ψA.hom).symm x))) = x
    rw [← ModuleCat.comp_apply, e.hom_inv_id, ModuleCat.id_apply, LinearEquiv.apply_symm_apply]
  inv_hom_id := by
    ext x; change Module.AEval'.of ψB.hom (e.hom (e.inv ((Module.AEval'.of ψB.hom).symm x))) = x
    rw [← ModuleCat.comp_apply, e.inv_hom_id, ModuleCat.id_apply, LinearEquiv.apply_symm_apply]

/-- Pointwise evaluation formula for `(aevalModuleIso e he).hom`. -/
@[simp] theorem aevalModuleIso_hom_apply {A B : ModuleCat.{u} ℤ} {ψA : A ⟶ A} {ψB : B ⟶ B}
    (e : A ≅ B) (he : e.hom ≫ ψB = ψA ≫ e.hom) (x : aevalModuleObj ψA.hom) :
    (aevalModuleIso e he).hom x =
      Module.AEval'.of ψB.hom (e.hom ((Module.AEval'.of ψA.hom).symm x)) := rfl

private theorem aevalComm {A B : ModuleCat.{u} ℤ} {f : A ⟶ B} {ψA : A ⟶ A} {ψB : B ⟶ B}
    (h : ψA ≫ f = f ≫ ψB) : f.hom.comp ψA.hom = ψB.hom.comp f.hom := by
  rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, h]

private theorem aevalModuleHom_apply_of {A B : Type u} [AddCommGroup A] [Module ℤ A]
    [AddCommGroup B] [Module ℤ B] {ψA : Module.End ℤ A} {ψB : Module.End ℤ B}
    (f : A →ₗ[ℤ] B) (hf : f.comp ψA = ψB.comp f) (a : A) :
    aevalModuleHom f hf (Module.AEval'.of ψA a) = Module.AEval'.of ψB (f a) :=
  congrArg (Module.AEval'.of ψB ∘ f) (LinearEquiv.symm_apply_apply (Module.AEval'.of ψA) a)

private theorem aevalModuleHom_comp_eq_zero {A B C : ModuleCat.{u} ℤ} {ψA : A ⟶ A} {ψB : B ⟶ B}
    {ψC : C ⟶ C} (f : A ⟶ B) (g : B ⟶ C)
    (hf : f.hom.comp ψA.hom = ψB.hom.comp f.hom) (hg : g.hom.comp ψB.hom = ψC.hom.comp g.hom)
    (hfg : f ≫ g = 0) : aevalModuleHom f.hom hf ≫ aevalModuleHom g.hom hg = 0 := by
  ext x
  change Module.AEval'.of ψC.hom (g ((Module.AEval'.of ψB.hom).symm
    (Module.AEval'.of ψB.hom (f ((Module.AEval'.of ψA.hom).symm x))))) = 0
  rw [LinearEquiv.symm_apply_apply, ← ModuleCat.comp_apply, hfg]; exact map_zero _

private theorem aevalModuleHom_injective {A B : ModuleCat.{u} ℤ} {ψA : A ⟶ A} {ψB : B ⟶ B}
    (f : A ⟶ B) [Mono f] (hf : f.hom.comp ψA.hom = ψB.hom.comp f.hom) :
    Function.Injective (aevalModuleHom f.hom hf) := fun _ _ hab ↦
  (Module.AEval'.of ψA.hom).symm.injective <|
    (ModuleCat.mono_iff_injective f).1 inferInstance ((Module.AEval'.of ψB.hom).injective hab)

private theorem aevalModuleHom_surjective {A B : ModuleCat.{u} ℤ} {ψA : A ⟶ A} {ψB : B ⟶ B}
    (f : A ⟶ B) [Epi f] (hf : f.hom.comp ψA.hom = ψB.hom.comp f.hom) :
    Function.Surjective (aevalModuleHom f.hom hf) := fun y ↦ by
  obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective f).1 inferInstance
    ((Module.AEval'.of ψB.hom).symm y)
  exact ⟨Module.AEval'.of ψA.hom a,
    (aevalModuleHom_apply_of f.hom hf a).trans (by rw [ha, LinearEquiv.apply_symm_apply])⟩

private theorem int_smul_eq_C_smul {T : Type u} [AddCommGroup T] [Module (Polynomial ℤ) T]
    (c : ℤ) (t : T) : c • t = (Polynomial.C c : Polynomial ℤ) • t := by
  rw [show (Polynomial.C c : Polynomial ℤ) = (c : Polynomial ℤ) from map_intCast _ c,
    Int.cast_smul_eq_zsmul]

private def aevalModuleUnderlyingIso {A : ModuleCat.{u} ℤ} (ψ : A ⟶ A) :
    ModuleCat.of ℤ (aevalModuleObj ψ.hom) ≅ A where
  hom := ModuleCat.ofHom
    { toFun := fun x ↦ (Module.AEval'.of ψ.hom).symm x, map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, int_smul_eq_C_smul, Module.AEval.C_smul]
        exact (Module.AEval'.of ψ.hom).symm.map_smul c x }
  inv := ModuleCat.ofHom
    { toFun := fun a ↦ Module.AEval'.of ψ.hom a, map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun c a ↦ by
        rw [RingHom.id_apply, int_smul_eq_C_smul, Module.AEval.C_smul]
        exact (Module.AEval'.of ψ.hom).map_smul c a }
  hom_inv_id := by ext x; exact (Module.AEval'.of ψ.hom).apply_symm_apply x
  inv_hom_id := by ext a; exact (Module.AEval'.of ψ.hom).symm_apply_apply a

private def aevalCyclesLift (S : ShortComplex (ModuleCat.{u} ℤ)) (τ : S ⟶ S)
    {W : ModuleCat.{u} (Polynomial ℤ)} (g' : W ⟶ aevalModuleObj τ.τ₂.hom)
    (hg' : g' ≫ aevalModuleHom S.g.hom (aevalComm τ.comm₂₃) = 0) :
    W ⟶ aevalModuleObj (ShortComplex.cyclesMap τ).hom :=
  let kZ : ModuleCat.of ℤ W ⟶ S.X₂ := ModuleCat.ofHom
    { toFun := fun t ↦ (Module.AEval'.of τ.τ₂.hom).symm (g' t)
      map_add' := fun _ _ ↦ by simp only [map_add]
      map_smul' := fun c t ↦ by
        rw [RingHom.id_apply, int_smul_eq_C_smul, map_smul, Module.AEval.C_smul]
        exact LinearEquiv.map_smul _ _ _ }
  have hkZ : kZ ≫ S.g = 0 := by
    ext t; exact (Module.AEval'.of τ.τ₃.hom).injective
      ((ConcreteCategory.congr_hom hg' t).trans (map_zero _).symm)
  let lZ := S.liftCycles kZ hkZ; have hi_comm := aevalComm (ShortComplex.cyclesMap_i τ)
  have hfac : ∀ u : W, aevalModuleHom S.iCycles.hom hi_comm
      (Module.AEval'.of (ShortComplex.cyclesMap τ).hom (lZ u)) = g' u := fun u ↦ by
    rw [aevalModuleHom_apply_of, ← ModuleCat.comp_apply, S.liftCycles_i]
    exact (Module.AEval'.of τ.τ₂.hom).apply_symm_apply (g' u)
  ModuleCat.ofHom
    { toFun := fun t ↦ Module.AEval'.of (ShortComplex.cyclesMap τ).hom (lZ t)
      map_add' := fun _ _ ↦ by simp only [map_add]
      map_smul' := fun P t ↦ aevalModuleHom_injective S.iCycles hi_comm <| by
        rw [hfac (P • t), map_smul, map_smul, hfac t, RingHom.id_apply] }

private def aevalHomologyDescBase (S : ShortComplex (ModuleCat.{u} ℤ)) (τ : S ⟶ S)
    {Z' : ModuleCat.{u} (Polynomial ℤ)} (g' : aevalModuleObj (ShortComplex.cyclesMap τ).hom ⟶ Z') :
    S.cycles ⟶ ModuleCat.of ℤ Z' :=
  ModuleCat.ofHom
    { toFun := fun (c : S.cycles) ↦ g' (Module.AEval'.of (ShortComplex.cyclesMap τ).hom c)
      map_add' := fun a b ↦ (congrArg g' (map_add _ a b)).trans (map_add _ _ _)
      map_smul' := fun (c : ℤ) (x : S.cycles) ↦ by
        rw [RingHom.id_apply, int_smul_eq_C_smul, ← map_smul, Module.AEval.C_smul]
        exact congrArg g' ((Module.AEval'.of (ShortComplex.cyclesMap τ).hom).map_smul c x) }

private def aevalHomologyDesc (S : ShortComplex (ModuleCat.{u} ℤ)) (τ : S ⟶ S)
    {Z' : ModuleCat.{u} (Polynomial ℤ)} (g' : aevalModuleObj (ShortComplex.cyclesMap τ).hom ⟶ Z')
    (hg' : aevalModuleHom S.toCycles.hom (aevalComm (ShortComplex.toCycles_naturality τ).symm) ≫
      g' = 0) : aevalModuleObj (ShortComplex.homologyMap τ).hom ⟶ Z' :=
  have hhZ : S.toCycles ≫ aevalHomologyDescBase S τ g' = 0 := by
    ext x
    have hhx : g' (Module.AEval'.of (ShortComplex.cyclesMap τ).hom
        (S.toCycles ((Module.AEval'.of τ.τ₁.hom).symm (Module.AEval'.of τ.τ₁.hom x)))) = 0 :=
      ConcreteCategory.congr_hom hg' (Module.AEval'.of τ.τ₁.hom x)
    rwa [LinearEquiv.symm_apply_apply] at hhx
  let dZ := S.descHomology (aevalHomologyDescBase S τ g') hhZ
  have hπ_comm := aevalComm (ShortComplex.homologyπ_naturality τ).symm
  have hfac : ∀ u, dZ ((Module.AEval'.of (ShortComplex.homologyMap τ).hom).symm
      (aevalModuleHom S.homologyπ.hom hπ_comm u)) = g' u := fun u ↦ by
    change dZ (S.homologyπ ((Module.AEval'.of (ShortComplex.cyclesMap τ).hom).symm u)) = g' u
    rw [← ModuleCat.comp_apply, ShortComplex.π_descHomology]
    exact congrArg g' ((Module.AEval'.of (ShortComplex.cyclesMap τ).hom).apply_symm_apply u)
  ModuleCat.ofHom
    { toFun := fun y ↦ dZ ((Module.AEval'.of (ShortComplex.homologyMap τ).hom).symm y)
      map_add' := fun _ _ ↦ by simp only [map_add]
      map_smul' := fun P y ↦ by
        obtain ⟨c, rfl⟩ := aevalModuleHom_surjective S.homologyπ hπ_comm y
        rw [← map_smul, hfac (P • c), map_smul, hfac c, RingHom.id_apply] }

/-- Natural `ℤ[X]`-module homology isomorphism `H(AEval(S, τ)) ≅ AEval(H(S), H(τ))` for a short
complex `S` in `ModuleCat.{u} ℤ` with endomorphism `τ : S ⟶ S` (`\label{lem:ph-sew-aeval-hom}`). -/
def aevalShortComplexHomologyIso (S : ShortComplex (ModuleCat.{u} ℤ)) (τ : S ⟶ S) :
    (ShortComplex.mk
        (aevalModuleHom (ψA := τ.τ₁.hom) (ψB := τ.τ₂.hom) S.f.hom
          (by rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, τ.comm₁₂]))
        (aevalModuleHom (ψA := τ.τ₂.hom) (ψB := τ.τ₃.hom) S.g.hom
          (by rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, τ.comm₂₃]))
        (by
          ext x
          change Module.AEval'.of τ.τ₃.hom (S.g.hom ((Module.AEval'.of τ.τ₂.hom).symm
            (Module.AEval'.of τ.τ₂.hom (S.f.hom ((Module.AEval'.of τ.τ₁.hom).symm x))))) = 0
          rw [LinearEquiv.symm_apply_apply, ← ModuleCat.comp_apply, S.zero]; simp)).homology ≅
      aevalModuleObj (ShortComplex.homologyMap τ).hom := by
  let Sp := ShortComplex.mk (aevalModuleHom (ψA := τ.τ₁.hom) (ψB := τ.τ₂.hom) S.f.hom
      (aevalComm τ.comm₁₂))
    (aevalModuleHom (ψA := τ.τ₂.hom) (ψB := τ.τ₃.hom) S.g.hom (aevalComm τ.comm₂₃))
    (aevalModuleHom_comp_eq_zero S.f S.g _ _ S.zero)
  have hi_comm := aevalComm (ShortComplex.cyclesMap_i τ)
  have hπ_comm := aevalComm (ShortComplex.homologyπ_naturality τ).symm
  have hto_comm := aevalComm (ShortComplex.toCycles_naturality τ).symm
  let iP : aevalModuleObj (ShortComplex.cyclesMap τ).hom ⟶ Sp.X₂ :=
    aevalModuleHom S.iCycles.hom hi_comm
  let πP : aevalModuleObj (ShortComplex.cyclesMap τ).hom ⟶
      aevalModuleObj (ShortComplex.homologyMap τ).hom := aevalModuleHom S.homologyπ.hom hπ_comm
  have wi : iP ≫ Sp.g = 0 :=
    aevalModuleHom_comp_eq_zero S.iCycles S.g hi_comm (aevalComm τ.comm₂₃) S.iCycles_g
  have hlift : ∀ (s : KernelFork Sp.g), aevalCyclesLift S τ s.ι s.condition ≫ iP = s.ι := fun s ↦ by
    ext t; change Module.AEval'.of τ.τ₂.hom (S.iCycles
      ((Module.AEval'.of (ShortComplex.cyclesMap τ).hom).symm
        (aevalCyclesLift S τ s.ι s.condition t))) = s.ι t
    dsimp only [aevalCyclesLift, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk]
    rw [LinearEquiv.symm_apply_apply, ← ModuleCat.comp_apply, S.liftCycles_i]
    exact (Module.AEval'.of τ.τ₂.hom).apply_symm_apply (s.ι t)
  let hi : IsLimit (KernelFork.ofι iP wi) := Limits.isLimitAux (KernelFork.ofι iP wi)
    (fun s ↦ aevalCyclesLift S τ s.ι s.condition) hlift fun s _ hm ↦ by
      ext t; exact aevalModuleHom_injective S.iCycles hi_comm
        ((ConcreteCategory.congr_hom hm t).trans (ConcreteCategory.congr_hom (hlift s) t).symm)
  have hf'_eq : hi.lift (KernelFork.ofι Sp.f Sp.zero) = aevalModuleHom S.toCycles.hom hto_comm := by
    refine Fork.IsLimit.hom_ext hi ?_
    rw [Fork.IsLimit.lift_ι, KernelFork.ι_ofι, KernelFork.ι_ofι]; ext x
    change Module.AEval'.of τ.τ₂.hom (S.f ((Module.AEval'.of τ.τ₁.hom).symm x)) =
      Module.AEval'.of τ.τ₂.hom (S.iCycles ((Module.AEval'.of (ShortComplex.cyclesMap τ).hom).symm
        (Module.AEval'.of (ShortComplex.cyclesMap τ).hom
          (S.toCycles ((Module.AEval'.of τ.τ₁.hom).symm x)))))
    rw [LinearEquiv.symm_apply_apply, ← ModuleCat.comp_apply, ShortComplex.toCycles_i]
  have wπ : hi.lift (KernelFork.ofι Sp.f Sp.zero) ≫ πP = 0 :=
    hf'_eq ▸ aevalModuleHom_comp_eq_zero S.toCycles S.homologyπ hto_comm hπ_comm
      S.toCycles_comp_homologyπ
  have hsCond (s : CokernelCofork (hi.lift (KernelFork.ofι Sp.f Sp.zero))) :
      aevalModuleHom S.toCycles.hom hto_comm ≫ s.π = 0 := hf'_eq ▸ s.condition
  have hdesc : ∀ (s : CokernelCofork (hi.lift (KernelFork.ofι Sp.f Sp.zero))),
      πP ≫ aevalHomologyDesc S τ s.π (hsCond s) = s.π := fun s ↦ by
    ext c; change aevalHomologyDesc S τ s.π (hsCond s)
      (Module.AEval'.of (ShortComplex.homologyMap τ).hom
        (S.homologyπ ((Module.AEval'.of (ShortComplex.cyclesMap τ).hom).symm c))) = s.π c
    dsimp only [aevalHomologyDesc, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk]
    rw [LinearEquiv.symm_apply_apply, ← ModuleCat.comp_apply, ShortComplex.π_descHomology]
    exact congrArg s.π ((Module.AEval'.of (ShortComplex.cyclesMap τ).hom).apply_symm_apply c)
  let hπ : IsColimit (CokernelCofork.ofπ πP wπ) := Limits.isColimitAux (CokernelCofork.ofπ πP wπ)
    (fun s ↦ aevalHomologyDesc S τ s.π (hsCond s)) hdesc fun s _ hm ↦ by
      ext y; obtain ⟨c, rfl⟩ := aevalModuleHom_surjective S.homologyπ hπ_comm y
      exact (ConcreteCategory.congr_hom hm c).trans (ConcreteCategory.congr_hom (hdesc s) c).symm
  exact ({ K := _, H := _, i := iP, π := πP, wi := wi, hi := hi, wπ := wπ, hπ := hπ } :
    Sp.LeftHomologyData).homologyIso

/-- **Equivariant Spectral Sequence Lift** (`\label{def:ph-sew-equivariant-ss}`): lifts any
spectral sequence `E` in `ModuleCat.{u} ℤ` with endomorphism `Φ : E ⟶ E` to a spectral sequence in
`ModuleCat.{u} (Polynomial ℤ)` whose `(r, pq)`-term is `aevalModuleObj ((Φ.hom r hr).f pq).hom`. -/
@[expose] def equivariantSpectralSequence {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    (E : SpectralSequence (ModuleCat.{u} ℤ) c r₀) (Φ : E ⟶ E) :
    SpectralSequence (ModuleCat.{u} (Polynomial ℤ)) c r₀ where
  page r hr :=
    { X := fun pq ↦ aevalModuleObj ((Φ.hom r hr).f pq).hom
      d := fun pq pq' ↦ aevalModuleHom ((E.page r hr).d pq pq').hom (by
        rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, (Φ.hom r hr).comm pq pq'])
      shape := fun pq pq' h ↦ by
        simp only [(E.page r hr).shape pq pq' h]; ext _
        exact map_zero (Module.AEval'.of ((Φ.hom r hr).f pq').hom)
      d_comp_d' := fun pq pq' pq'' _ _ ↦ by
        ext x
        change Module.AEval'.of ((Φ.hom r hr).f pq'').hom (((E.page r hr).d pq' pq'').hom
          ((Module.AEval'.of ((Φ.hom r hr).f pq').hom).symm
            (Module.AEval'.of ((Φ.hom r hr).f pq').hom (((E.page r hr).d pq pq').hom
              ((Module.AEval'.of ((Φ.hom r hr).f pq).hom).symm x))))) = 0
        rw [LinearEquiv.symm_apply_apply, ← ModuleCat.comp_apply,
          (E.page r hr).d_comp_d pq pq' pq'']; simp }
  iso r r' pq hrr' hr :=
    aevalShortComplexHomologyIso ((E.page r hr).sc pq)
        ((HomologicalComplex.shortComplexFunctor _ _ pq).map (Φ.hom r hr)) ≪≫
      aevalModuleIso (E.iso r r' pq hrr' hr) (Φ.comm r r' pq hrr' hr).symm

/-- Object formula for the `r`-th page of `equivariantSpectralSequence`. -/
@[simp] theorem equivariantSpectralSequence_page_X {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    (E : SpectralSequence (ModuleCat.{u} ℤ) c r₀) (Φ : E ⟶ E) (r : ℤ) (hr : r₀ ≤ r) (pq : κ) :
    ((equivariantSpectralSequence E Φ).page r hr).X pq =
      aevalModuleObj ((Φ.hom r hr).f pq).hom := rfl

/-- Differential formula for the `r`-th page of `equivariantSpectralSequence`. -/
@[simp] theorem equivariantSpectralSequence_page_d {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    (E : SpectralSequence (ModuleCat.{u} ℤ) c r₀) (Φ : E ⟶ E)
    (r : ℤ) (hr : r₀ ≤ r) (pq pq' : κ) :
    ((equivariantSpectralSequence E Φ).page r hr).d pq pq' =
      aevalModuleHom ((E.page r hr).d pq pq').hom
        (by rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, (Φ.hom r hr).comm pq pq']) := rfl

/-- Homological bidegree bijection `(p, q) ↦ (1 - q - 2p, p - 1)` converting TauCeti's
cohomological `serreSpectralSequence` coordinates (with page shift `+1`) to classical homological
coordinates `E^r_{p, q}`. -/
@[expose] def serreHomIdxEquiv : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun pq := (1 - pq.2 - 2 * pq.1, pq.1 - 1)
  invFun ab := (ab.2 + 1, -1 - ab.1 - 2 * ab.2)
  left_inv := fun ⟨p, q⟩ ↦ Prod.ext (show p - 1 + 1 = p by omega)
    (show -1 - (1 - q - 2 * p) - 2 * (p - 1) = q by omega)
  right_inv := fun ⟨a, b⟩ ↦ Prod.ext (show 1 - (-1 - a - 2 * b) - 2 * (b + 1) = a by omega)
    (show b + 1 - 1 = b by omega)

/-- Evaluation formula for `serreHomIdxEquiv`. -/
@[simp] theorem serreHomIdxEquiv_apply (pq : ℤ × ℤ) :
    serreHomIdxEquiv pq = (1 - pq.2 - 2 * pq.1, pq.1 - 1) := rfl

/-- Inverse evaluation formula for `serreHomIdxEquiv`. -/
@[simp] theorem serreHomIdxEquiv_symm_apply (ab : ℤ × ℤ) :
    serreHomIdxEquiv.symm ab = (ab.2 + 1, -1 - ab.1 - 2 * ab.2) := rfl

private theorem serreHomIdxEquiv_deg (p q : ℤ) :
    -(p + q) = (serreHomIdxEquiv (p, q)).1 + (serreHomIdxEquiv (p, q)).2 := by
  change -(p + q) = (1 - q - 2 * p) + (p - 1); omega

private theorem serreHomIdxEquiv_deg_zero (n : ℕ) :
    (-n : ℤ) = (serreHomIdxEquiv (n, 0)).1 + (serreHomIdxEquiv (n, 0)).2 := by
  change (-n : ℤ) = (1 - 0 - 2 * (n : ℤ)) + ((n : ℤ) - 1); omega

private theorem serreHomIdxEquiv_rel (r : ℤ) (i j : ℤ × ℤ) :
    (homologicalSSShape r).Rel i j ↔
      (ComplexShape.up' (⟨r + 1, 1 - (r + 1)⟩ : ℤ × ℤ)).Rel
        (serreHomIdxEquiv i) (serreHomIdxEquiv j) := by
  rcases i with ⟨p₁, q₁⟩; rcases j with ⟨p₂, q₂⟩
  change (ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)).Rel (p₁, q₁) (p₂, q₂) ↔ _
  simp only [ComplexShape.up'_Rel, serreHomIdxEquiv, Equiv.coe_fn_mk, Prod.mk_add_mk, Prod.ext_iff]
  exact ⟨fun ⟨_, _⟩ ↦ ⟨by omega, by omega⟩, fun ⟨_, _⟩ ↦ ⟨by omega, by omega⟩⟩

/-- **Strong Equivariant Serre Base-Edge Spectral Sequence** (`\label{def:ph-sew-strong-ss}`):
strengthens `EquivariantBaseEdgeSS n π` with explicit edge maps (`edgeTop`, `edgeMono`),
`Epi edgeTop` (`H_n(E) ↠ E^{rInf}_{n, 0}`), all-degree base-row `E²`-identifications
`E²_{m, 0} ≅ B m`, and pagewise underlying `ℤ`-module object-and-differential isomorphisms
matching a filtered-space topological Serre spectral sequence `E_Z`. -/
structure EquivariantSerreBaseEdgeSS (n : ℕ)
    (E_Z : SpectralSequence (ModuleCat.{u} ℤ) (fun r ↦ ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) 2)
    {A : ModuleCat.{u} (Polynomial ℤ)} (B : ℕ → ModuleCat.{u} (Polynomial ℤ))
    (π : A ⟶ B n) extends EquivariantBaseEdgeSS n π where
  /-- Explicit base-edge epimorphism `A ↠ E^{rInf}_{n, 0}`. -/
  edgeTop : A ⟶ (ss.page rInf two_le_rInf).X (n, 0)
  /-- Explicit edge monomorphism `E^{rInf}_{n, 0} ↪ E²_{n, 0}`. -/
  edgeMono : (ss.page rInf two_le_rInf).X (n, 0) ⟶ (ss.page 2 le_rfl).X (n, 0)
  /-- Equivariant `E²`-page base-row identifications `E²_{m, 0} ≅ B m` for every `m : ℕ`. -/
  baseRowIso : ∀ m : ℕ, (ss.page 2 le_rfl).X (m, 0) ≅ B m
  /-- `edgeTop` is an epimorphism (`H_n(E) ↠ E^{rInf}_{n, 0}`). -/
  edgeTop_epi : Epi edgeTop
  /-- `edgeMono` is a monomorphism (`E^{rInf}_{n, 0} ↪ E²_{n, 0}`). -/
  edgeMono_mono : Mono edgeMono
  /-- Base-edge factorization `π = edgeTop ≫ edgeMono ≫ (baseRowIso n).hom`. -/
  edge_fac : π = edgeTop ≫ edgeMono ≫ (baseRowIso n).hom
  /-- Kernel of `edgeTop` equals the `n`-th filtration stage `F_n`. -/
  ker_edgeTop : LinearMap.ker edgeTop.hom = filtration n
  /-- Pagewise underlying `ℤ`-module isomorphism `E^r_{k, q} ≅ (E_Z)_{r+1}^{ι(k, q)}` (`r ≥ 2`). -/
  underlyingPageIso : ∀ (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ),
    ModuleCat.of ℤ ((ss.page r hr).X pq) ≅ (E_Z.page (r + 1) (by omega)).X (serreHomIdxEquiv pq)
  /-- Compatibility of `underlyingPageIso` with every page differential `d_r`. -/
  underlyingPageIso_d : ∀ (r : ℤ) (hr : 2 ≤ r) (pq pq' : ℤ × ℤ),
    ModuleCat.ofHom (((ss.page r hr).d pq pq').hom.restrictScalars ℤ) ≫
      (underlyingPageIso r hr pq').hom =
    (underlyingPageIso r hr pq).hom ≫
      (E_Z.page (r + 1) (by omega)).d (serreHomIdxEquiv pq) (serreHomIdxEquiv pq')

/-- Transports an `EquivariantSerreBaseEdgeSS` across `ℤ[X]`-module isomorphisms `eA : A₁ ≅ A₂`
and `eB : ∀ m, B₁ m ≅ B₂ m`, preserving `ss`, `Epi edgeTop`, `baseRowIso`, and the underlying
spectral sequence identifications (`\label{lem:ph-sew-of-iso}`). -/
@[expose] def EquivariantSerreBaseEdgeSS.ofIso {n : ℕ}
    {E_Z : SpectralSequence (ModuleCat.{u} ℤ) (fun r ↦ ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) 2}
    {A₁ A₂ : ModuleCat.{u} (Polynomial ℤ)} {B₁ B₂ : ℕ → ModuleCat.{u} (Polynomial ℤ)}
    {π₁ : A₁ ⟶ B₁ n} {π₂ : A₂ ⟶ B₂ n} (S : EquivariantSerreBaseEdgeSS n E_Z B₁ π₁)
    (eA : A₁ ≅ A₂) (eB : ∀ m : ℕ, B₁ m ≅ B₂ m) (hcomm : eA.hom ≫ π₂ = π₁ ≫ (eB n).hom) :
    EquivariantSerreBaseEdgeSS n E_Z B₂ π₂ :=
  let B := EquivariantBaseEdgeSS.ofIso S.toEquivariantBaseEdgeSS eA (eB n) hcomm
  { ss := S.ss, firstQuadrant := S.firstQuadrant, rInf := S.rInf, two_le_rInf := S.two_le_rInf
    filtration := fun p ↦ (S.filtration p).map eA.hom.hom
    filtration_zero := B.filtration_zero, filtration_mono := B.filtration_mono
    filtration_top := B.filtration_top, gradedQuotIso := B.gradedQuotIso
    edgeFactor := B.edgeFactor, edgeTop := eA.inv ≫ S.edgeTop, edgeMono := S.edgeMono
    baseRowIso := fun m ↦ S.baseRowIso m ≪≫ eB m
    edgeTop_epi := by have := S.edgeTop_epi; exact epi_comp eA.inv S.edgeTop
    edgeMono_mono := S.edgeMono_mono
    edge_fac := (Iso.inv_hom_id_assoc eA π₂).symm.trans <| (congrArg (eA.inv ≫ ·) hcomm).trans <|
      (congrArg (fun m ↦ eA.inv ≫ m ≫ (eB n).hom) S.edge_fac).trans
        (by simp only [Iso.trans_hom, Category.assoc])
    ker_edgeTop := by
      ext y
      simp only [LinearMap.mem_ker, ModuleCat.hom_comp, LinearMap.comp_apply, Submodule.mem_map]
      refine ⟨fun hy ↦ ⟨eA.inv y, by rw [← S.ker_edgeTop]; exact hy,
        by rw [← ModuleCat.comp_apply, eA.inv_hom_id, ModuleCat.id_apply]⟩, ?_⟩
      rintro ⟨x, hx, rfl⟩
      rw [show eA.inv (eA.hom x) = x by
        rw [← ModuleCat.comp_apply, eA.hom_inv_id, ModuleCat.id_apply], ← LinearMap.mem_ker,
        S.ker_edgeTop]
      exact hx
    underlyingPageIso := S.underlyingPageIso, underlyingPageIso_d := S.underlyingPageIso_d }

/-- Transporting an `EquivariantSerreBaseEdgeSS` preserves its underlying spectral sequence. -/
@[simp] theorem EquivariantSerreBaseEdgeSS.ofIso_ss {n : ℕ}
    {E_Z : SpectralSequence (ModuleCat.{u} ℤ) (fun r ↦ ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) 2}
    {A₁ A₂ : ModuleCat.{u} (Polynomial ℤ)} {B₁ B₂ : ℕ → ModuleCat.{u} (Polynomial ℤ)}
    {π₁ : A₁ ⟶ B₁ n} {π₂ : A₂ ⟶ B₂ n} (S : EquivariantSerreBaseEdgeSS n E_Z B₁ π₁)
    (eA : A₁ ≅ A₂) (eB : ∀ m : ℕ, B₁ m ≅ B₂ m) (hcomm : eA.hom ≫ π₂ = π₁ ≫ (eB n).hom) :
    (EquivariantSerreBaseEdgeSS.ofIso S eA eB hcomm).ss = S.ss := rfl

/-! ### 2. Topological Serre Base-Edge Construction Over CW and Arbitrary Bases -/

private abbrev coreE2 := Abelian.SpectralObject.coreE₂Cohomological

private abbrev Z0 : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

private abbrev singChainZ : TopCat.{0} ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj Z0

private abbrev singHomZ (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj Z0

private theorem mapsTo_preimageSkeleton_of_isCellular {B : TopCat.{0}} [T2Space B]
    [Topology.CWComplex (Set.univ : Set B)] {g : B ⟶ B}
    (hg : IsCellular (Set.univ : Set B) (Set.univ : Set B)
      (TopCat.ofHom (g.hom.restrictPreimage Set.univ))) (q : ℤ) :
    Set.MapsTo g (preimageSkeleton (Set.univ : Set B) (𝟙 B) q)
      (preimageSkeleton (Set.univ : Set B) (𝟙 B) q) := by
  by_cases hq : q < 0
  · rw [preimageSkeleton_eq_empty _ hq]; exact Set.mapsTo_empty _ _
  · intro b hb; rw [preimageSkeleton_def] at hb ⊢; exact (isCellular_univ_iff.mp hg) _ hb

private theorem mapsTo_preimageSkeleton_of_comm {E B : TopCat.{0}} [T2Space B]
    [Topology.CWComplex (Set.univ : Set B)] {p : E ⟶ B} {φ : E ⟶ E} {g : B ⟶ B}
    (hcomm : φ ≫ p = p ≫ g) (hg : IsCellular (Set.univ : Set B) (Set.univ : Set B)
      (TopCat.ofHom (g.hom.restrictPreimage Set.univ))) (q : ℤ) :
    Set.MapsTo φ (preimageSkeleton (Set.univ : Set B) p q)
      (preimageSkeleton (Set.univ : Set B) p q) := fun e he ↦ by
  have hb := mapsTo_preimageSkeleton_of_isCellular hg q
    (show p e ∈ _ from by simpa [preimageSkeleton_def] using he)
  rw [preimageSkeleton_def, Set.mem_preimage, ← ConcreteCategory.comp_apply, hcomm]
  simpa [preimageSkeleton_def] using hb

private theorem mapsTo_preimageSkeleton_proj {E B : TopCat.{0}} [T2Space B]
    [Topology.CWComplex (Set.univ : Set B)] (p : E ⟶ B) (q : ℤ) :
    Set.MapsTo p (preimageSkeleton (Set.univ : Set B) p q)
      (preimageSkeleton (Set.univ : Set B) (𝟙 B) q) := fun _ he ↦ by
  simpa [preimageSkeleton_def] using he

private def filteredAbutmentIso {Y : TopCat.{0}} {X : ℤ → Set Y} (hX : Monotone X) (n : ℕ) :
    (CochainComplex.spectralObject
        (CochainComplex.filtrationFunctor _ (monotone_chainFiltration singChainZ hX))).abutment
      (-n) ≅ (singChainZ.obj Y).homology n :=
  CochainComplex.filtrationAbutmentIso _ (monotone_chainFiltration singChainZ hX) (-n) ≪≫
    (singChainZ.obj Y).extendHomologyIso ComplexShape.embeddingDownNat (by rfl)

private theorem filteredAbutmentIso_naturality {Y Y' : TopCat.{0}}
    {X : ℤ → Set Y} {X' : ℤ → Set Y'} (hX : Monotone X) (hX' : Monotone X')
    (g : Y ⟶ Y') (hg : ∀ q, Set.MapsTo g (X q) (X' q)) (n : ℕ) :
    let α := chainFiltrationMap (𝟙 singChainZ) hX hX' g hg
    ((CochainComplex.spectralObjectMap α).hom (-n)).app (ComposableArrows.mk₁ (homOfLE bot_le)) ≫
        (filteredAbutmentIso hX' n).hom =
      (filteredAbutmentIso hX n).hom ≫ HomologicalComplex.homologyMap (singChainZ.map g) n := by
  intro α; dsimp only [filteredAbutmentIso]
  rw [Iso.trans_hom, Iso.trans_hom, CochainComplex.filtrationAbutmentIso_hom,
    CochainComplex.filtrationAbutmentIso_hom]
  simp only [← Category.assoc]
  rw [CochainComplex.spectralObjectMap_hom_app_spectralObjectHIsoCokernel_hom]
  simp only [Category.assoc]; congr 1
  rw [← HomologicalComplex.extendHomologyIso_hom_naturality (singChainZ.map g)
    ComplexShape.embeddingDownNat (by rfl), ← Category.assoc, ← HomologicalComplex.homologyMap_comp,
    ← Category.assoc, ← HomologicalComplex.homologyMap_comp]
  congr 2; refine coequalizer.hom_ext ?_
  simp only [cokernel.π_desc_assoc, cokernel.π_desc, Category.assoc]
  have htop := chainFiltrationMap_app_comp (𝟙 singChainZ) hX hX' g hg ⊤
  rwa [NatTrans.id_app, Category.comp_id] at htop

private theorem isZero_serreSpectralObject_H_top {E B : TopCat.{0}} [T2Space B]
    [Topology.CWComplex (Set.univ : Set B)] {p : E ⟶ B} (hp : TopCat.serreFibrations p)
    (n : ℕ) {b : ℤ} (hb : (n : ℤ) ≤ b) :
    IsZero (((TopCat.serreSpectralObject (Set.univ : Set B) p ℤ).H (-n)).obj
      (ComposableArrows.mk₁ (homOfLE (le_top : (b : EInt) ≤ ⊤)))) := by
  let hX := monotone_preimageSkeleton (C := (Set.univ : Set B)) p
  let fil := monotone_chainFiltration singChainZ hX
  refine IsZero.of_iso ?_ (CochainComplex.spectralObjectHIsoCokernel
    (CochainComplex.filtrationFunctor _ fil) (homOfLE (le_top : (b : EInt) ≤ ⊤)) (-n))
  have heq : cokernel ((CochainComplex.filtrationFunctor _ fil).map
      (homOfLE (le_top : (b : EInt) ≤ ⊤))) ≅ cokernel ((chainFiltration singChainZ _ b).arrow) :=
    cokernel.mapIso _ _ ((CochainComplex.filtrationFunctorObjIso _ fil b) ≪≫
      Subobject.isoOfEq _ _ (CochainComplex.filtrationEInt_coe _ b))
      (asIso (CochainComplex.filtrationFunctorArrow _ fil ⊤))
      (by simp [CochainComplex.filtrationFunctorArrow])
  exact IsZero.of_iso (CochainComplex.isZero_homology_cokernel_arrow_of_exhaustive _ fil
    (exists_mem_range_singularChainFiltration_preimageSkeleton_arrow Z0 p.hom.continuous
      (Set.subset_univ _) (-n)) fun i hi ↦ isZero_homology_cokernel_singularChainFiltration Z0
      (hX (Int.le_add_one le_rfl)) (-n) fun n' hn' ↦ by
        obtain rfl : n = n' := by omega
        exact TopCat.isZero_singularHomology_preimageSkeleton_succ hp ℤ i n (hb.trans hi))
    (HomologicalComplex.homologyMapIso heq (-n))

private theorem isZero_serre_top_sub {E B : TopCat.{0}} [T2Space B]
    [Topology.CWComplex (Set.univ : Set B)] {p : E ⟶ B} (hp : TopCat.serreFibrations p)
    (n : ℕ) {b : ℤ} (hb : ((n + 1 : ℕ) : ℤ) ≤ b) :
    IsZero (((TopCat.serreSpectralObject (Set.univ : Set B) p ℤ).H ((-n : ℤ) - 1)).obj
      (ComposableArrows.mk₁ (homOfLE (le_top : (b : EInt) ≤ ⊤)))) :=
  (show ((-n : ℤ) - 1) = -((n + 1 : ℕ) : ℤ) by omega) ▸
    isZero_serreSpectralObject_H_top hp (n + 1) hb

private theorem isZero_serreSpectralObject_H_bot_of_neg {E B : TopCat.{0}} [T2Space B]
    [Topology.CWComplex (Set.univ : Set B)] (p : E ⟶ B) {b : ℤ} (hb : b < 0) (m : ℤ) :
    IsZero (((TopCat.serreSpectralObject (Set.univ : Set B) p ℤ).H m).obj
      (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ b)))) :=
  CochainComplex.isZero_spectralObject_H_bot _ _ b m <|
    (chainFiltration _ _ b).isZero_homology_of_eq_bot
      (singularChainFiltration_eq_bot Z0 (preimageSkeleton_eq_empty p hb)) m

private theorem isZero_serreSpectralObject_id_H_bot {B : TopCat.{0}} [T2Space B]
    [Topology.CWComplex (Set.univ : Set B)] (b : ℤ) (m : ℤ) (hbm : b < -m) :
    IsZero (((TopCat.serreSpectralObject (Set.univ : Set B) (𝟙 B) ℤ).H m).obj
      (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ b)))) := by
  let hX := monotone_preimageSkeleton (C := (Set.univ : Set B)) (𝟙 B)
  let cF := chainFiltration singChainZ (preimageSkeleton Set.univ (𝟙 B))
  let fil := monotone_chainFiltration singChainZ hX
  suffices hF : ∀ j : ℤ, j < -m → IsZero ((cF j : CochainComplex (ModuleCat.{0} ℤ) ℤ).homology m)
    from CochainComplex.isZero_spectralObject_H_bot _ fil b m (hF b hbm)
  intro j hj
  induction j using Int.inductionOn' (b := -1) with
  | zero | pred _ _ _ =>
    exact (cF _).isZero_homology_of_eq_bot
      (singularChainFiltration_eq_bot Z0 (preimageSkeleton_eq_empty (𝟙 B) (by omega))) m
  | succ i _ ih =>
    have hS := cokernelSequence_shortExact (Subobject.ofLE (cF i) (cF (i + 1))
      (fil (Int.le_add_one le_rfl)))
    have hq : IsZero ((cokernel (Subobject.ofLE (cF i) (cF (i + 1))
        (fil (Int.le_add_one le_rfl)))).homology m) := by
      refine isZero_homology_cokernel_singularChainFiltration Z0 (hX (Int.le_add_one le_rfl)) m
        fun d hd ↦ ?_
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i + 1 by omega)
      refine (TopPair.isZero_singularHomology_ofInclusion_congr Z0 _
        (skeletonLT_subset_skeletonLT_succ (Set.univ : Set B) k)
        (by rw [preimageSkeleton_def, show ((i + 1) + 1).toNat = k + 1 by omega]; rfl)
        (by rw [preimageSkeleton_def, show (i + 1).toNat = k by omega]; rfl) d).2
        (isZero_singularHomology_skeletonPair_of_ne Set.univ Z0 (by omega))
    exact (hS.homology_exact₂ m).isZero_X₂ ((ih (by omega)).eq_of_src _ _) (hq.eq_of_tgt _ _)

private theorem isZero_serrePageTwo_of_preimageSkeleton_empty {E B : TopCat.{0}} [T2Space B]
    [Topology.CWComplex (Set.univ : Set B)] (p : E ⟶ B) (pq : ℤ × ℤ)
    (hempty : preimageSkeleton (Set.univ : Set B) p (pq.2 + 1) = ∅) :
    IsZero (((TopCat.serreSpectralSequence (Set.univ : Set B) p ℤ).page 2 le_rfl).X pq) :=
  IsZero.of_iso ((HomologicalComplex.acyclic_of_isZero _ (IsZero.of_epi (cokernel.π _)
    (IsZero.of_iso (Limits.isZero_zero _) (CochainComplex.filtrationFunctorObjIso _ _ _ ≪≫
      Subobject.isoOfEq _ _ (CochainComplex.filtrationEInt_coe _ _) ≪≫
      Subobject.isoOfEq _ _ (singularChainFiltration_eq_bot Z0 hempty) ≪≫
      Subobject.botCoeIsoZero))) _).isZero_homology)
    (CochainComplex.spectralSequenceFirstPageXIsoCokernel
      (CochainComplex.filtrationFunctor _ (monotone_chainFiltration singChainZ
        (monotone_preimageSkeleton (C := (Set.univ : Set B)) p)))
      pq pq.2 (pq.2 + 1) rfl rfl (pq.1 + pq.2) rfl)

private theorem isZero_serreSpectralSequence_firstQuadrant {E B : TopCat.{0}} [T2Space B]
    [Topology.CWComplex (Set.univ : Set B)] {p : E ⟶ B} (hp : TopCat.serreFibrations p)
    (p' q' : ℤ) (hpq : p' < 0 ∨ q' < 0) :
    IsZero (((TopCat.serreSpectralSequence (Set.univ : Set B) p ℤ).page 3 (by omega)).X
      (serreHomIdxEquiv (p', q'))) := by
  refine (TopCat.serreSpectralSequence (Set.univ : Set B) p ℤ).prop_page_X_of_le
    IsZero le_rfl ?_ 3 (by omega)
  rcases hpq with hp' | hq'
  · exact isZero_serrePageTwo_of_preimageSkeleton_empty p _
      (preimageSkeleton_eq_empty p (by change p' - 1 + 1 < 0; omega))
  · exact TopCat.isZero_serreSpectralSequence_page_two_X hp ℤ Set.univ _
      (by change 0 ≤ 1 - q' - 2 * p' + 2 * (p' - 1); omega)

private theorem topPair_ofInclusion_eqToHom_comm {E B : TopCat.{0}} (f : E ⟶ B)
    {A₁ B₁ A₂ B₂ : Set E} {A₁' B₁' A₂' B₂' : Set B}
    (hAB₁ : A₁ ⊆ B₁) (hAB₂ : A₂ ⊆ B₂) (hAB₁' : A₁' ⊆ B₁') (hAB₂' : A₂' ⊆ B₂')
    (hA : A₁ = A₂) (hB : B₁ = B₂) (hA' : A₁' = A₂') (hB' : B₁' = B₂')
    (g₁ : TopPair.ofInclusion hAB₁ ⟶ TopPair.ofInclusion hAB₁')
    (g₂ : TopPair.ofInclusion hAB₂ ⟶ TopPair.ofInclusion hAB₂')
    (hg₁ : ∀ x, (TopPair.Hom.fst g₁ x).1 = f x.1) (hg₂ : ∀ x, (TopPair.Hom.fst g₂ x).1 = f x.1) :
    g₁ ≫ eqToHom (hA' ▸ hB' ▸ rfl) = eqToHom (hA ▸ hB ▸ rfl) ≫ g₂ := by
  subst hA hB hA' hB'
  refine TopPair.hom_ext_of_fst _ ?_; ext x; exact Subtype.ext ((hg₁ x).trans (hg₂ x).symm)

private theorem isIso_serreProj_page_two_qzero {E B : TopCat.{0}} [T2Space B]
    [Topology.CWComplex (Set.univ : Set B)] {p : E ⟶ B} (hp : TopCat.serreFibrations p)
    (hfib : ∀ b : B, PathConnectedSpace (p.fiber b)) (k : ℕ) :
    let hE := monotone_preimageSkeleton (C := (Set.univ : Set B)) p
    let hB := monotone_preimageSkeleton (C := (Set.univ : Set B)) (𝟙 B)
    IsIso (((filteredSpaceSpectralSequenceMap Z0 hE hB p
      (mapsTo_preimageSkeleton_proj p)).hom 2 le_rfl).f (serreHomIdxEquiv (k, 0))) := by
  intro hE hB; let pq := serreHomIdxEquiv (k, 0)
  have ha : pq.1 + pq.2 = -((0 + k : ℕ) : ℤ) := (serreHomIdxEquiv_deg_zero k).symm.trans (by omega)
  have hp_id : TopCat.serreFibrations (𝟙 B) :=
    (Homeomorph.refl B).isHurewiczFibration.{0}.mem_serreFibrations
  have hnat1 := filteredSpaceSpectralSequenceFirstPageXIso_hom_naturality Z0 hE hB p
    (mapsTo_preimageSkeleton_proj p) pq pq.2 (pq.2 + 1) rfl rfl (pq.1 + pq.2) rfl (0 + k) ha
  let g_fib : ∀ j : Topology.RelCWComplex.cell (Set.univ : Set B) k,
      TopCat.of (p ⁻¹' {Topology.RelCWComplex.map k j 0} : Set E) ⟶
        TopCat.of ((𝟙 B) ⁻¹' {Topology.RelCWComplex.map k j 0} : Set B) := fun j ↦ TopCat.ofHom
    ⟨fun e ↦ ⟨p e.1, e.2⟩, (p.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hnat2 := TopCat.preimageSkeletonPairSingularHomologyIsoSigma_hom_naturality
    (C := (Set.univ : Set B)) hp ℤ hp_id (Category.comp_id p) k 0 g_fib (fun _ _ ↦ rfl)
  have : ∀ j, IsIso ((singHomZ 0).map (g_fib j)) := fun j ↦ by
    have : PathConnectedSpace (TopCat.of (p ⁻¹' {Topology.RelCWComplex.map k j 0} : Set E)) :=
      hfib (Topology.RelCWComplex.map k j 0)
    have : Unique ((𝟙 B) ⁻¹' {Topology.RelCWComplex.map k j 0} : Set B) :=
      ⟨⟨⟨Topology.RelCWComplex.map k j 0, rfl⟩⟩, fun ⟨_, hx⟩ ↦ Subtype.ext hx⟩
    exact IsIso.of_isIso_fac_right (singularHomologyMap_singularHomology₀ε _ (g_fib j))
  have hpre : ∀ {Y : TopCat.{0}} (f : Y ⟶ B) (q : ℤ) (m : ℕ), (q + 1).toNat = m →
      preimageSkeleton (Set.univ : Set B) f q =
        f ⁻¹' (Topology.RelCWComplex.skeletonLT (Set.univ : Set B) (m : ℕ∞)) :=
    fun _ _ _ hqm ↦ by rw [preimageSkeleton_def, hqm]
  have hk0 : (pq.2 + 1).toNat = k := by change ((k : ℤ) - 1 + 1).toNat = k; omega
  have hk1 : (pq.2 + 1 + 1).toNat = k + 1 := by change ((k : ℤ) - 1 + 1 + 1).toNat = k + 1; omega
  have hle_pq : pq.2 ≤ pq.2 + 1 := Int.le_add_one le_rfl
  have hsub := skeletonLT_subset_skeletonLT_succ (Set.univ : Set B) k
  let fStep := filteredSpaceStepMap hE hB p (mapsTo_preimageSkeleton_proj p) hle_pq
  let fPair := TopCat.Hom.preimagePairMap p (Category.comp_id p) hsub
  have hpair := topPair_ofInclusion_eqToHom_comm p (hE hle_pq) (Set.preimage_mono (f := p) hsub)
    (hB hle_pq) (Set.preimage_mono (f := 𝟙 B) hsub) (hpre p _ _ hk0) (hpre p _ _ hk1)
    (hpre (𝟙 B) _ _ hk0) (hpre (𝟙 B) _ _ hk1) fStep fPair
    (fun x ↦ filteredSpaceStepMap_fst_apply hE hB p (mapsTo_preimageSkeleton_proj p) _ x)
    (fun x ↦ by
      rw [TopCat.Hom.preimagePairMap_fst]; exact p.coe_preimageMap_apply (Category.comp_id p) _ x)
  have hstep_iso : IsIso (TopPair.singularHomologyMap fStep Z0 (0 + k)) := by
    have hcomp := congrArg (fun m ↦ TopPair.singularHomologyMap m Z0 (0 + k)) hpair
    rw [TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp] at hcomp
    have : IsIso (TopPair.singularHomologyMap fPair Z0 (0 + k)) := by
      rw [← Iso.eq_comp_inv] at hnat2; rw [hnat2]; infer_instance
    have hiso_eq : ∀ {P₁ P₂ : TopPair} (h : P₁ = P₂),
        IsIso (TopPair.singularHomologyMap (eqToHom h) Z0 (0 + k)) := by
      rintro P _ rfl; simp only [eqToHom_refl, TopPair.singularHomologyMap_id]; infer_instance
    have heq : ∀ {Y : TopCat.{0}} {A₁ B₁ A₂ B₂ : Set Y} (h₁ : A₁ ⊆ B₁) (h₂ : A₂ ⊆ B₂),
        A₁ = A₂ → B₁ = B₂ → TopPair.ofInclusion h₁ = TopPair.ofInclusion h₂ :=
      fun _ _ h1 h2 ↦ h1 ▸ h2 ▸ rfl
    have := hiso_eq (heq (hE hle_pq) (Set.preimage_mono (f := p) hsub)
      (hpre p _ _ hk0) (hpre p _ _ hk1))
    let gEq := TopPair.singularHomologyMap (eqToHom (heq (hB hle_pq)
      (Set.preimage_mono (f := 𝟙 B) hsub) (hpre (𝟙 B) _ _ hk0) (hpre (𝟙 B) _ _ hk1))) Z0 (0 + k)
    have : IsIso gEq := hiso_eq _
    have : IsIso (TopPair.singularHomologyMap fStep Z0 (0 + k) ≫ gEq) := hcomp.symm ▸ inferInstance
    exact IsIso.of_isIso_comp_right _ gEq
  rw [← Iso.eq_comp_inv] at hnat1; rw [hnat1]; infer_instance

private abbrev serreOpcyclesToE (X : SpectralObject (ModuleCat.{0} ℤ) EInt) (k : ℤ) (n : ℕ) :=
  X.opcyclesToE (homOfLE bot_le) (homOfLE (SpectralObject.coe_le_coe_add_one k)) (homOfLE le_top)
    (homOfLE bot_le) (Subsingleton.elim _ _) (-n - 1) (-n) (-n + 1) (sub_add_cancel _ 1) rfl

private theorem epi_serreOpcyclesToE (X : SpectralObject (ModuleCat.{0} ℤ) EInt) (k : ℤ) (n : ℕ) :
    Epi (serreOpcyclesToE X k n) := by
  rw [show serreOpcyclesToE X k n = cokernel.π (X.abutmentFiltrationMap k (-n)) ≫
    (X.EInftyIsoCokernel k (-n)).inv by
    rw [Iso.eq_comp_inv, X.opcyclesToE_EInftyIsoCokernel_hom k (-n)]]
  infer_instance

private theorem exists_abutmentFiltrationMap_of_opcyclesToE_eq_zero
    (X : SpectralObject (ModuleCat.{0} ℤ) EInt) (k : ℤ) (n : ℕ)
    (u : X.abutmentFiltration (k + 1) (-n)) (hu : serreOpcyclesToE X k n u = 0) :
    ∃ y : X.abutmentFiltration k (-n), X.abutmentFiltrationMap k (-n) y = u := by
  have hxC : cokernel.π (X.abutmentFiltrationMap k (-n)) u = 0 := by
    rw [← X.opcyclesToE_EInftyIsoCokernel_hom k (-n), ModuleCat.comp_apply, hu, map_zero]
  exact (ShortComplex.moduleCat_exact_iff _).1 (ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk (X.abutmentFiltrationMap k (-n)) (cokernel.π _) (cokernel.condition _))
    (cokernelIsCokernel _)) _ hxC

private abbrev serreZeroBot (X : SpectralObject (ModuleCat.{0} ℤ) EInt) (r : ℤ) (n : ℕ) :=
  IsZero ((X.H ((-n : ℤ) + 1)).obj (ComposableArrows.mk₁
    (homOfLE (bot_le : (⊥ : EInt) ≤ (((serreHomIdxEquiv (n, 0)).2 - r + 2 : ℤ) : EInt)))))

private abbrev serreZeroTop (X : SpectralObject (ModuleCat.{0} ℤ) EInt) (r : ℤ) (n : ℕ) :=
  IsZero ((X.H ((-n : ℤ) - 1)).obj (ComposableArrows.mk₁
    (homOfLE (le_top : (((serreHomIdxEquiv (n, 0)).2 + r - 1 : ℤ) : EInt) ≤ ⊤))))

private theorem serreZeroBot_cw {E B : TopCat.{0}} [T2Space B]
    [Topology.CWComplex (Set.univ : Set B)] (p : E ⟶ B) (m : ℕ) :
    serreZeroBot (TopCat.serreSpectralObject (Set.univ : Set B) p ℤ) (((m : ℤ) + 2) + 1) m :=
  isZero_serreSpectralObject_H_bot_of_neg p
    (by change (m : ℤ) - 1 - (((m : ℤ) + 2) + 1) + 2 < 0; omega) ((-m : ℤ) + 1)

private theorem serreZeroTop_cw {E B : TopCat.{0}} [T2Space B]
    [Topology.CWComplex (Set.univ : Set B)] {p : E ⟶ B} (hp : TopCat.serreFibrations p)
    {r : ℤ} (hr : 3 ≤ r) (m : ℕ) :
    serreZeroTop (TopCat.serreSpectralObject (Set.univ : Set B) p ℤ) r m :=
  isZero_serre_top_sub hp m (by change ((m + 1 : ℕ) : ℤ) ≤ (m : ℤ) - 1 + r - 1; omega)

private theorem serreFiltrationι_isIso_cw {E B : TopCat.{0}} [T2Space B]
    [Topology.CWComplex (Set.univ : Set B)] {p : E ⟶ B} (hp : TopCat.serreFibrations p) (m : ℕ) :
    IsIso ((TopCat.serreSpectralObject (Set.univ : Set B) p ℤ).abutmentFiltrationι
      ((serreHomIdxEquiv (m, 0)).2 + 1) (-m)) :=
  TopCat.isIso_serreSpectralObject_abutmentFiltrationι hp ℤ Set.univ (Set.subset_univ _) m
    (by change (m : ℤ) ≤ (m : ℤ) - 1 + 1; omega)

private def serreEdgeTopMap (X : SpectralObject (ModuleCat.{0} ℤ) EInt)
    (n : ℕ) {H : ModuleCat.{0} ℤ} (eA : X.abutment (-n) ≅ H)
    [IsIso (X.abutmentFiltrationι ((serreHomIdxEquiv (n, 0)).2 + 1) (-n))]
    (h0 : serreZeroBot X (((n : ℤ) + 2) + 1) n) (h3 : serreZeroTop X (((n : ℤ) + 2) + 1) n) :
    H ⟶ ((X.spectralSequence coreE2).page (((n : ℤ) + 2) + 1) (by omega)).X
      (serreHomIdxEquiv (n, 0)) :=
  eA.inv ≫ inv (X.abutmentFiltrationι ((serreHomIdxEquiv (n, 0)).2 + 1) (-n)) ≫
    serreOpcyclesToE X (serreHomIdxEquiv (n, 0)).2 n ≫
    (X.spectralSequencePageXIsoEInfty (((n : ℤ) + 2) + 1) (by omega) (serreHomIdxEquiv (n, 0)) (-n)
      (serreHomIdxEquiv_deg_zero n) h0 h3).inv

private def serreEdgeMonoMap (X : SpectralObject (ModuleCat.{0} ℤ) EInt) (n : ℕ)
    (h0 : serreZeroBot X (((n : ℤ) + 2) + 1) n) (h3 : serreZeroTop X (((n : ℤ) + 2) + 1) n)
    (h3p : serreZeroTop X (2 + 1) n) :
    ((X.spectralSequence coreE2).page (((n : ℤ) + 2) + 1) (by omega)).X (serreHomIdxEquiv (n, 0)) ⟶
      ((X.spectralSequence coreE2).page (2 + 1) (by omega)).X (serreHomIdxEquiv (n, 0)) :=
  let pq := serreHomIdxEquiv (n, 0)
  let a : EInt := ((pq.2 - (2 + 1) + 2 : ℤ) : EInt)
  let c : EInt := ((pq.2 + 1 : ℤ) : EInt); let d : EInt := ((pq.2 + (2 + 1) - 1 : ℤ) : EInt)
  (X.spectralSequencePageXIsoEInfty (((n : ℤ) + 2) + 1) (by omega) pq (-n)
      (serreHomIdxEquiv_deg_zero n) h0 h3).hom ≫
    X.mapFourδ₁Toδ₀' ⊥ a pq.2 c ⊤ bot_le (WithBotTop.coe_le_coe.mpr (by omega))
      (SpectralObject.coe_le_coe_add_one pq.2) le_top (-n - 1) (-n) (-n + 1)
      (sub_add_cancel _ 1) rfl ≫
    (X.isoMapFourδ₄Toδ₃' a pq.2 c d ⊤ (WithBotTop.coe_le_coe.mpr (by omega))
      (SpectralObject.coe_le_coe_add_one pq.2) (WithBotTop.coe_le_coe.mpr (by omega)) le_top
      (-n - 1) (-n) (-n + 1) h3p (sub_add_cancel _ 1) rfl).inv ≫
    (X.spectralSequencePageXIso coreE2 (2 + 1) (by omega) pq a pq.2 c d rfl rfl rfl rfl
      (-n - 1) (-n) (-n + 1) (serreHomIdxEquiv_deg_zero n) (sub_add_cancel _ 1) rfl).inv

private theorem inv_comm {C : Type*} [Category C] {W X Y Z : C} (e₁ : W ≅ X) (e₂ : Y ≅ Z)
    {f : W ⟶ Y} {g : X ⟶ Z} (h : f ≫ e₂.hom = e₁.hom ≫ g) : e₁.inv ≫ f = g ≫ e₂.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem isIso_inv_comm {C : Type*} [Category C] {W X Y Z : C} (e₁ : W ⟶ X) (e₂ : Y ⟶ Z)
    [IsIso e₁] [IsIso e₂] {f : W ⟶ Y} {g : X ⟶ Z} (h : e₁ ≫ g = f ≫ e₂) :
    inv e₁ ≫ f = g ≫ inv e₂ := by
  rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv, h]

private theorem serreEdgeTopMap_naturality
    {X₁ X₂ : SpectralObject (ModuleCat.{0} ℤ) EInt} (Ψ : X₁ ⟶ X₂)
    {H₁ H₂ : ModuleCat.{0} ℤ} (fH : H₁ ⟶ H₂) (n : ℕ)
    (e₁ : X₁.abutment (-n) ≅ H₁) (e₂ : X₂.abutment (-n) ≅ H₂)
    (he : ((Ψ.hom (-n)).app (ComposableArrows.mk₁ (homOfLE bot_le))) ≫ e₂.hom = e₁.hom ≫ fH)
    [IsIso (X₁.abutmentFiltrationι ((serreHomIdxEquiv (n, 0)).2 + 1) (-n))]
    [IsIso (X₂.abutmentFiltrationι ((serreHomIdxEquiv (n, 0)).2 + 1) (-n))] (h0₁ h3₁ h0₂ h3₂) :
    serreEdgeTopMap X₁ n e₁ h0₁ h3₁ ≫
      ((SpectralObject.spectralSequenceMap coreE2 Ψ).hom (((n : ℤ) + 2) + 1) (by omega)).f
        (serreHomIdxEquiv (n, 0)) = fH ≫ serreEdgeTopMap X₂ n e₂ h0₂ h3₂ := by
  have h1 := inv_comm e₁ e₂ he
  have h2 := isIso_inv_comm (X₁.abutmentFiltrationι ((serreHomIdxEquiv (n, 0)).2 + 1) (-n))
    (X₂.abutmentFiltrationι ((serreHomIdxEquiv (n, 0)).2 + 1) (-n)) (by
      rw [SpectralObject.abutmentFiltrationι_eq, SpectralObject.abutmentFiltrationι_eq]
      exact (SpectralObject.opcyclesMapOfHom_fromOpcycles Ψ _ _ (-n) _ _).symm)
  have h3' := inv_comm
    (X₁.spectralSequencePageXIsoEInfty (((n : ℤ) + 2) + 1) (by omega)
      (serreHomIdxEquiv (n, 0)) (-n) (serreHomIdxEquiv_deg_zero n) h0₁ h3₁)
    (X₂.spectralSequencePageXIsoEInfty (((n : ℤ) + 2) + 1) (by omega)
      (serreHomIdxEquiv (n, 0)) (-n) (serreHomIdxEquiv_deg_zero n) h0₂ h3₂)
    (SpectralObject.spectralSequencePageXMap_comp_pageXIsoEInfty_hom Ψ (((n : ℤ) + 2) + 1)
      (by omega) (serreHomIdxEquiv (n, 0)) (-n) (serreHomIdxEquiv_deg_zero n) h0₁ h3₁ h0₂ h3₂)
  dsimp only [serreEdgeTopMap, serreOpcyclesToE]
  simp only [Category.assoc, SpectralObject.spectralSequenceMap_hom,
    SpectralObject.spectralSequencePageMap_f, h3',
    ← SpectralObject.opcyclesMapOfHom_opcyclesToE_assoc, reassoc_of% h2, reassoc_of% h1]

private theorem serreEdgeMonoMap_naturality
    {X₁ X₂ : SpectralObject (ModuleCat.{0} ℤ) EInt} (Ψ : X₁ ⟶ X₂) (n : ℕ)
    (h0₁ h3₁ h3p₁ h0₂ h3₂ h3p₂) :
    serreEdgeMonoMap X₁ n h0₁ h3₁ h3p₁ ≫
      ((SpectralObject.spectralSequenceMap coreE2 Ψ).hom (2 + 1) (by omega)).f
        (serreHomIdxEquiv (n, 0)) =
      ((SpectralObject.spectralSequenceMap coreE2 Ψ).hom (((n : ℤ) + 2) + 1) (by omega)).f
        (serreHomIdxEquiv (n, 0)) ≫ serreEdgeMonoMap X₂ n h0₂ h3₂ h3p₂ := by
  let pq := serreHomIdxEquiv (n, 0); let a : EInt := ((pq.2 - (2 + 1) + 2 : ℤ) : EInt)
  let c : EInt := ((pq.2 + 1 : ℤ) : EInt); let d : EInt := ((pq.2 + (2 + 1) - 1 : ℤ) : EInt)
  have hm4 := inv_comm
    (X₁.isoMapFourδ₄Toδ₃' a pq.2 c d ⊤ (WithBotTop.coe_le_coe.mpr (by omega))
      (SpectralObject.coe_le_coe_add_one pq.2) (WithBotTop.coe_le_coe.mpr (by omega)) le_top
      (-n - 1) (-n) (-n + 1) h3p₁ (sub_add_cancel _ 1) rfl)
    (X₂.isoMapFourδ₄Toδ₃' a pq.2 c d ⊤ (WithBotTop.coe_le_coe.mpr (by omega))
      (SpectralObject.coe_le_coe_add_one pq.2) (WithBotTop.coe_le_coe.mpr (by omega)) le_top
      (-n - 1) (-n) (-n + 1) h3p₂ (sub_add_cancel _ 1) rfl)
    (SpectralObject.map_EMap Ψ ..).symm
  have hinf := SpectralObject.spectralSequencePageXMap_comp_pageXIsoEInfty_hom Ψ (((n : ℤ) + 2) + 1)
    (by omega) pq (-n) (serreHomIdxEquiv_deg_zero n) h0₁ h3₁ h0₂ h3₂
  have hpage3 := (SpectralObject.EMap_comp_spectralSequencePageXIso_inv coreE2 Ψ (2 + 1) (by omega)
    pq a pq.2 c d rfl rfl rfl rfl (-n - 1) (-n) (-n + 1)
    (serreHomIdxEquiv_deg_zero n) (sub_add_cancel _ 1) rfl).symm
  dsimp only [serreEdgeMonoMap]
  simp only [Category.assoc, SpectralObject.spectralSequenceMap_hom,
    SpectralObject.spectralSequencePageMap_f]
  rw [hpage3, reassoc_of% hm4, SpectralObject.map_EMap_assoc, ← reassoc_of% hinf]

private theorem serreEdge_isIso_pSS_page3 {E B : TopCat.{0}} [T2Space B]
    [Topology.CWComplex (Set.univ : Set B)] {p : E ⟶ B} (hp : TopCat.serreFibrations p)
    (hfib : ∀ b : B, PathConnectedSpace (p.fiber b)) (n : ℕ) :
    let hE := monotone_preimageSkeleton (C := (Set.univ : Set B)) p
    let hB := monotone_preimageSkeleton (C := (Set.univ : Set B)) (𝟙 B)
    let pSS := SpectralObject.spectralSequenceMap coreE2 (CochainComplex.spectralObjectMap
      (chainFiltrationMap (𝟙 singChainZ) hE hB p (mapsTo_preimageSkeleton_proj p)))
    IsIso ((pSS.hom (2 + 1) (by omega)).f (serreHomIdxEquiv (n, 0))) := by
  intro hE hB pSS
  let SE := TopCat.serreSpectralSequence (Set.univ : Set B) p ℤ; let pq := serreHomIdxEquiv (n, 0)
  let sh := ComplexShape.up' (⟨2, -1⟩ : ℤ × ℤ)
  have hpSS_eq : pSS = filteredSpaceSpectralSequenceMap Z0 hE hB p
      (mapsTo_preimageSkeleton_proj p) := (filteredSpaceSpectralSequenceMap_def ..).symm
  have hsc : IsIso ((HomologicalComplex.shortComplexFunctor _ _ pq).map (pSS.hom 2 le_rfl)) := by
    have : IsIso ((HomologicalComplex.shortComplexFunctor _ _ pq).map (pSS.hom 2 le_rfl)).τ₁ := by
      change IsIso ((pSS.hom 2 le_rfl).f (sh.prev pq))
      rw [sh.prev_eq' (i := pq) (j := serreHomIdxEquiv (((n + 1 : ℕ) : ℤ), 0))
        (Prod.ext (show 1 - 0 - 2 * ((n + 1 : ℕ) : ℤ) + 2 = 1 - 0 - 2 * (n : ℤ) by omega)
          (show ((n + 1 : ℕ) : ℤ) - 1 + -1 = (n : ℤ) - 1 by omega)), hpSS_eq]
      exact isIso_serreProj_page_two_qzero hp hfib (n + 1)
    have : IsIso ((HomologicalComplex.shortComplexFunctor _ _ pq).map (pSS.hom 2 le_rfl)).τ₂ := by
      change IsIso ((pSS.hom 2 le_rfl).f pq); rw [hpSS_eq]
      exact isIso_serreProj_page_two_qzero hp hfib n
    have : IsIso ((HomologicalComplex.shortComplexFunctor _ _ pq).map (pSS.hom 2 le_rfl)).τ₃ := by
      change IsIso ((pSS.hom 2 le_rfl).f (sh.next pq))
      rw [sh.next_eq' (i := pq) (j := (pq.1 + 2, pq.2 - 1))
        (Prod.ext rfl (sub_eq_add_neg pq.2 1).symm), hpSS_eq]
      cases n with
      | zero =>
        have hpos : 0 < (pq.1 + 2) + (pq.2 - 1) := by
          change 0 < (1 - 0 - 2 * (0 : ℤ) + 2) + ((0 : ℤ) - 1 - 1); omega
        exact (isZero_filteredSpaceSpectralSequence_page_two_X Z0 hE _ hpos).isIso
          (isZero_filteredSpaceSpectralSequence_page_two_X Z0 hB _ hpos) _
      | succ n' =>
        rw [show (pq.1 + 2, pq.2 - 1) = serreHomIdxEquiv (n', 0) from
          Prod.ext (show 1 - 0 - 2 * ((n' + 1 : ℕ) : ℤ) + 2 = 1 - 0 - 2 * (n' : ℤ) by omega)
            (show ((n' + 1 : ℕ) : ℤ) - 1 - 1 = (n' : ℤ) - 1 by omega)]
        exact isIso_serreProj_page_two_qzero hp hfib n'
    exact ShortComplex.isIso_of_isIso _
  have : IsIso (HomologicalComplex.homologyMap (pSS.hom 2 le_rfl) pq) :=
    inferInstanceAs (IsIso (ShortComplex.homologyMap
      ((HomologicalComplex.shortComplexFunctor _ _ pq).map (pSS.hom 2 le_rfl))))
  have : IsIso ((SE.iso 2 (2 + 1) pq rfl le_rfl).hom ≫ (pSS.hom (2 + 1) (by omega)).f pq) :=
    (pSS.comm 2 (2 + 1) pq rfl le_rfl) ▸ inferInstance
  exact IsIso.of_isIso_comp_left (SE.iso 2 (2 + 1) pq rfl le_rfl).hom _

private def serreBaseRowDataCW {E B : TopCat.{0}} [T2Space B]
    [Topology.CWComplex (Set.univ : Set B)] {p : E ⟶ B} (hp : TopCat.serreFibrations p)
    (hfib : ∀ b : B, PathConnectedSpace (p.fiber b))
    {φ : E ⟶ E} {g : B ⟶ B} (hcomm : φ ≫ p = p ≫ g)
    (hg : IsCellular (Set.univ : Set B) (Set.univ : Set B)
      (TopCat.ofHom (g.hom.restrictPreimage Set.univ))) (m : ℕ) :
    let hE := monotone_preimageSkeleton (C := (Set.univ : Set B)) p
    let SE := TopCat.serreSpectralSequence (Set.univ : Set B) p ℤ
    let φSS := SpectralObject.spectralSequenceMap coreE2 (CochainComplex.spectralObjectMap
      (chainFiltrationMap (𝟙 singChainZ) hE hE φ (mapsTo_preimageSkeleton_of_comm hcomm hg)))
    { baseIsoZ : (SE.page (2 + 1) (by omega)).X (serreHomIdxEquiv (m, 0)) ≅
        (singChainZ.obj B).homology m //
      baseIsoZ.hom ≫ HomologicalComplex.homologyMap (singChainZ.map g) m =
        (φSS.hom (2 + 1) (by omega)).f (serreHomIdxEquiv (m, 0)) ≫ baseIsoZ.hom ∧
      have := serreFiltrationι_isIso_cw hp m
      serreEdgeTopMap _ m (filteredAbutmentIso hE m) (serreZeroBot_cw p m)
          (serreZeroTop_cw hp (by omega) m) ≫
        serreEdgeMonoMap _ m (serreZeroBot_cw p m) (serreZeroTop_cw hp (by omega) m)
          (serreZeroTop_cw hp le_rfl m) ≫ baseIsoZ.hom =
        HomologicalComplex.homologyMap (singChainZ.map p) m } := by
  intro hE SE φSS; let hB := monotone_preimageSkeleton (C := (Set.univ : Set B)) (𝟙 B)
  have hp_id : TopCat.serreFibrations (𝟙 B) :=
    (Homeomorph.refl B).isHurewiczFibration.{0}.mem_serreFibrations
  let XE := TopCat.serreSpectralObject (Set.univ : Set B) p ℤ
  let XB := TopCat.serreSpectralObject (Set.univ : Set B) (𝟙 B) ℤ
  let ΦE : XE ⟶ XE := CochainComplex.spectralObjectMap
    (chainFiltrationMap (𝟙 singChainZ) hE hE φ (mapsTo_preimageSkeleton_of_comm hcomm hg))
  let ΦB : XB ⟶ XB := CochainComplex.spectralObjectMap
    (chainFiltrationMap (𝟙 singChainZ) hB hB g (mapsTo_preimageSkeleton_of_isCellular hg))
  let P : XE ⟶ XB := CochainComplex.spectralObjectMap
    (chainFiltrationMap (𝟙 singChainZ) hE hB p (mapsTo_preimageSkeleton_proj p))
  have hPcomm : ΦE ≫ P = P ≫ ΦB := by
    rw [← CochainComplex.spectralObjectMap_comp, ← CochainComplex.spectralObjectMap_comp]; congr 1
    have h1 := chainFiltrationMap_comp (𝟙 singChainZ) hE hE hB φ
      (mapsTo_preimageSkeleton_of_comm hcomm hg) (𝟙 singChainZ) p (mapsTo_preimageSkeleton_proj p)
      (fun _ _ h ↦ mapsTo_preimageSkeleton_proj p _ (mapsTo_preimageSkeleton_of_comm hcomm hg _ h))
    have h2 := chainFiltrationMap_comp (𝟙 singChainZ) hE hB hB p (mapsTo_preimageSkeleton_proj p)
      (𝟙 singChainZ) g (mapsTo_preimageSkeleton_of_isCellular hg)
      (fun _ _ h ↦ mapsTo_preimageSkeleton_of_isCellular hg _ (mapsTo_preimageSkeleton_proj p _ h))
    rw [Category.comp_id] at h1 h2; rw [← h1, ← h2]; congr 1
  let gSS := SpectralObject.spectralSequenceMap coreE2 ΦB
  let pSS := SpectralObject.spectralSequenceMap coreE2 P; let pq := serreHomIdxEquiv (m, 0)
  have := serreFiltrationι_isIso_cw hp m; have := serreFiltrationι_isIso_cw hp_id m
  let h0E := serreZeroBot_cw p m; let h3Ep := serreZeroTop_cw hp le_rfl m
  let h3E := serreZeroTop_cw hp (r := ((m : ℤ) + 2) + 1) (by omega) m
  let h0B := serreZeroBot_cw (𝟙 B) m; let h3Bp := serreZeroTop_cw hp_id le_rfl m
  let h3B := serreZeroTop_cw hp_id (r := ((m : ℤ) + 2) + 1) (by omega) m
  let edgeTopB_Z := serreEdgeTopMap XB m (filteredAbutmentIso hB m) h0B h3B
  let edgeMonoB_Z := serreEdgeMonoMap XB m h0B h3B h3Bp
  have := XB.isIso_mapFourδ₁Toδ₀' ⊥ ((pq.2 - (2 + 1) + 2 : ℤ) : EInt) pq.2
    ((pq.2 + 1 : ℤ) : EInt) ⊤ bot_le (WithBotTop.coe_le_coe.mpr (by omega))
    (SpectralObject.coe_le_coe_add_one pq.2) le_top (-m - 1) (-m) (-m + 1)
    (isZero_serreSpectralObject_id_H_bot (B := B) (pq.2 - (2 + 1) + 2) ((-m : ℤ) + 1)
      (by change (m : ℤ) - 1 - (2 + 1) + 2 < -((-m : ℤ) + 1); omega)) (sub_add_cancel _ 1) rfl
  have : IsIso edgeMonoB_Z := by dsimp only [edgeMonoB_Z, serreEdgeMonoMap]; infer_instance
  have : IsIso (serreOpcyclesToE XB pq.2 m) := by
    have : IsIso (cokernel.π (XB.abutmentFiltrationMap pq.2 (-m))) := cokernel.π_of_zero <|
      (SpectralObject.isZero_abutmentFiltration XB (isZero_serreSpectralObject_id_H_bot pq.2 (-m)
        (by change (m : ℤ) - 1 < -(-m : ℤ); omega))).eq_of_src _ _
    have : IsIso (serreOpcyclesToE XB pq.2 m ≫ (XB.EInftyIsoCokernel pq.2 (-m)).hom) :=
      (XB.opcyclesToE_EInftyIsoCokernel_hom pq.2 (-m)).symm ▸ inferInstance
    exact IsIso.of_isIso_comp_right _ (XB.EInftyIsoCokernel pq.2 (-m)).hom
  have : IsIso edgeTopB_Z := by dsimp only [edgeTopB_Z, serreEdgeTopMap]; infer_instance
  have : IsIso ((pSS.hom (2 + 1) (by omega)).f pq) := serreEdge_isIso_pSS_page3 hp hfib m
  let baseIsoZ : (SE.page (2 + 1) (by omega)).X pq ≅ (singChainZ.obj B).homology m :=
    asIso ((pSS.hom (2 + 1) _).f pq) ≪≫ (asIso edgeMonoB_Z).symm ≪≫ (asIso edgeTopB_Z).symm
  have htopB := serreEdgeTopMap_naturality ΦB _ m (filteredAbutmentIso hB m)
    (filteredAbutmentIso hB m) (filteredAbutmentIso_naturality hB hB g
      (mapsTo_preimageSkeleton_of_isCellular hg) m) h0B h3B h0B h3B
  have htopP := serreEdgeTopMap_naturality P _ m (filteredAbutmentIso hE m)
    (filteredAbutmentIso hB m) (filteredAbutmentIso_naturality hE hB p
      (mapsTo_preimageSkeleton_proj p) m) h0E h3E h0B h3B
  refine ⟨baseIsoZ, ?_, ?_⟩
  · have hpφ : (pSS.hom (2 + 1) (by omega)).f pq ≫ (gSS.hom (2 + 1) (by omega)).f pq =
        (φSS.hom (2 + 1) (by omega)).f pq ≫ (pSS.hom (2 + 1) (by omega)).f pq :=
      (congrArg (fun u ↦ (u.hom (2 + 1) (by omega)).f pq) (show φSS ≫ pSS = pSS ≫ gSS by
        dsimp only [φSS, pSS, gSS]
        rw [← SpectralObject.spectralSequenceMap_comp, ← SpectralObject.spectralSequenceMap_comp,
          hPcomm])).symm
    have hinvM := isIso_inv_comm edgeMonoB_Z edgeMonoB_Z
      (serreEdgeMonoMap_naturality ΦB m h0B h3B h3Bp h0B h3B h3Bp)
    have hinvT := isIso_inv_comm edgeTopB_Z edgeTopB_Z htopB
    simp only [baseIsoZ, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc,
      hinvT, reassoc_of% hinvM]
    dsimp only [gSS, pq] at hpφ ⊢; rw [reassoc_of% hpφ]
  · simp only [baseIsoZ, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv]
    rw [reassoc_of% (serreEdgeMonoMap_naturality P m h0E h3E h3Ep h0B h3B h3Bp),
      reassoc_of% htopP, IsIso.hom_inv_id_assoc, IsIso.hom_inv_id, Category.comp_id]

/-- **Unconditional Strong Equivariant Serre Base-Edge Spectral Sequence over CW Complexes**
(`\label{thm:ph-sew-serre-cw}`): for any Serre fibration `p : E ⟶ B` over a CW complex `B` with
path-connected fibres and cellular `(φ, g)` (`φ ≫ p = p ≫ g`), builds an
`EquivariantSerreBaseEdgeSS n (serreSpectralSequence univ p ℤ)` with `Epi edgeTop`, all-degree
base-row identifications `E²_{m, 0} ≅ H_m(B; ℤ)`, and pagewise object-and-differential
compatibility with TauCeti's `serreSpectralSequence`. -/
def serreEquivariantBaseEdgeSSCW {E B : TopCat.{0}} [T2Space B]
    [Topology.CWComplex (Set.univ : Set B)] {p : E ⟶ B} (hp : TopCat.serreFibrations p)
    (hfib : ∀ b : B, PathConnectedSpace (p.fiber b))
    {φ : E ⟶ E} {g : B ⟶ B} (hcomm : φ ≫ p = p ≫ g)
    (hg : IsCellular (Set.univ : Set B) (Set.univ : Set B)
      (TopCat.ofHom (g.hom.restrictPreimage Set.univ))) (n : ℕ) :
    EquivariantSerreBaseEdgeSS n (TopCat.serreSpectralSequence (Set.univ : Set B) p ℤ)
      (fun m ↦ aevalModuleObj (singularHomologyIntMap m g))
      (aevalModuleHom (ψA := singularHomologyIntMap n φ) (ψB := singularHomologyIntMap n g)
        (singularHomologyIntMap n p) (by
          rw [← singularHomologyIntMap_comp, ← singularHomologyIntMap_comp, hcomm])) := by
  let hE := monotone_preimageSkeleton (C := (Set.univ : Set B)) p
  let XE := TopCat.serreSpectralObject (Set.univ : Set B) p ℤ
  let ΦE : XE ⟶ XE := CochainComplex.spectralObjectMap
    (chainFiltrationMap (𝟙 singChainZ) hE hE φ (mapsTo_preimageSkeleton_of_comm hcomm hg))
  let SE := TopCat.serreSpectralSequence (Set.univ : Set B) p ℤ
  let φSS : SE ⟶ SE := SpectralObject.spectralSequenceMap coreE2 ΦE
  let eAE : XE.abutment (-n) ≅ singularHomologyInt n E := filteredAbutmentIso hE n
  have heAE_φ : (ΦE.hom (-n)).app (ComposableArrows.mk₁ (homOfLE bot_le)) ≫ eAE.hom =
      eAE.hom ≫ (singHomZ n).map φ :=
    filteredAbutmentIso_naturality hE hE φ (mapsTo_preimageSkeleton_of_comm hcomm hg) n
  let ψFil (k : ℕ) : XE.abutmentFiltration ((k : ℤ) - 1) (-n) ⟶
      XE.abutmentFiltration ((k : ℤ) - 1) (-n) :=
    SpectralObject.opcyclesMapOfHom ΦE (homOfLE bot_le) (homOfLE le_top) (-n)
  let ιFil (k : ℕ) : XE.abutmentFiltration ((k : ℤ) - 1) (-n) ⟶ singularHomologyInt n E :=
    XE.abutmentFiltrationι ((k : ℤ) - 1) (-n) ≫ eAE.hom
  have hιFil_comm (k : ℕ) : (ιFil k).hom.comp (ψFil k).hom =
      (singularHomologyIntMap n φ).comp (ιFil k).hom := aevalComm <| by
    change ψFil k ≫ ιFil k = ιFil k ≫ (singHomZ n).map φ; dsimp only [ιFil, ψFil]
    rw [← Category.assoc, SpectralObject.abutmentFiltrationι_eq,
      SpectralObject.opcyclesMapOfHom_fromOpcycles, Category.assoc, heAE_φ, Category.assoc]
  let ιFilPoly (k : ℕ) : aevalModuleObj (ψFil k).hom ⟶
      aevalModuleObj (singularHomologyIntMap n φ) := aevalModuleHom (ιFil k).hom (hιFil_comm k)
  have hcancelFil : ∀ {u v : ℤ} (huv : u = v),
      (eqToHom (by rw [huv]) : XE.abutmentFiltration u (-n) ⟶ XE.abutmentFiltration v (-n)) ≫
        XE.abutmentFiltrationι v (-n) = XE.abutmentFiltrationι u (-n) := by
    rintro u _ rfl; exact Category.id_comp _
  let ssE : SpectralSequence (ModuleCat.{0} (Polynomial ℤ)) homologicalSSShape 2 :=
    (equivariantSpectralSequence SE φSS).reindex 1 serreHomIdxEquiv serreHomIdxEquiv_rel (by omega)
  let rInf : ℤ := (n : ℤ) + 2; let baseData (m : ℕ) := serreBaseRowDataCW hp hfib hcomm hg m
  let baseRowIso (m : ℕ) : (ssE.page 2 le_rfl).X (m, 0) ≅
      aevalModuleObj (singularHomologyIntMap m g) := aevalModuleIso (baseData m).1 (baseData m).2.1
  have := serreFiltrationι_isIso_cw hp n
  let h0E := serreZeroBot_cw p n; let h3Ep := serreZeroTop_cw hp le_rfl n
  let h3E := serreZeroTop_cw hp (r := ((n : ℤ) + 2) + 1) (by omega) n
  let pq := serreHomIdxEquiv (n, 0); let edgeTopE_Z := serreEdgeTopMap XE n eAE h0E h3E
  let edgeMonoE_Z := serreEdgeMonoMap XE n h0E h3E h3Ep
  have : Mono edgeMonoE_Z := by dsimp only [edgeMonoE_Z, serreEdgeMonoMap]; infer_instance
  have : Epi edgeTopE_Z := by
    have := epi_serreOpcyclesToE XE pq.2 n; dsimp only [edgeTopE_Z, serreEdgeTopMap]; infer_instance
  let edgeTop : aevalModuleObj (singularHomologyIntMap n φ) ⟶ (ssE.page rInf (by omega)).X (n, 0) :=
    aevalModuleHom edgeTopE_Z.hom (aevalComm
      (serreEdgeTopMap_naturality ΦE _ n eAE eAE heAE_φ h0E h3E h0E h3E).symm)
  let edgeMono : (ssE.page rInf (by omega)).X (n, 0) ⟶ (ssE.page 2 le_rfl).X (n, 0) :=
    aevalModuleHom edgeMonoE_Z.hom (aevalComm
      (serreEdgeMonoMap_naturality ΦE n h0E h3E h3Ep h0E h3E h3Ep).symm)
  have hEpiTop : Epi edgeTop := (ModuleCat.epi_iff_surjective edgeTop).2
    (aevalModuleHom_surjective (ψA := (singHomZ n).map φ) edgeTopE_Z _)
  have hMonoEdge : Mono edgeMono := (ModuleCat.mono_iff_injective edgeMono).2
    (aevalModuleHom_injective edgeMonoE_Z _)
  have hEdgeFac : aevalModuleHom (ψA := singularHomologyIntMap n φ)
      (ψB := singularHomologyIntMap n g) (singularHomologyIntMap n p) (by
        rw [← singularHomologyIntMap_comp, ← singularHomologyIntMap_comp, hcomm]) =
      edgeTop ≫ edgeMono ≫ (baseRowIso n).hom := by
    ext x; exact congrArg (Module.AEval'.of (singularHomologyIntMap n g))
      (congrFun (congrArg DFunLike.coe (congrArg ModuleCat.Hom.hom (baseData n).2.2.symm)) _)
  let eφ := Module.AEval'.of (singularHomologyIntMap n φ)
  have hKerTop : LinearMap.ker edgeTop.hom = LinearMap.range (ιFilPoly n).hom := by
    ext x; simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
    · intro hx
      have hxO : serreOpcyclesToE XE pq.2 n
          ((eAE.inv ≫ inv (XE.abutmentFiltrationι (pq.2 + 1) (-n))) (eφ.symm x)) = 0 :=
        (ModuleCat.mono_iff_injective (XE.spectralSequencePageXIsoEInfty (((n : ℤ) + 2) + 1)
          (by omega) pq (-n) (serreHomIdxEquiv_deg_zero n) h0E h3E).inv).1 inferInstance
          (((Module.AEval'.of ((φSS.hom (((n : ℤ) + 2) + 1) _).f pq).hom).injective
            (hx.trans (map_zero _).symm)).trans (map_zero _).symm)
      obtain ⟨y, hy⟩ := exists_abutmentFiltrationMap_of_opcyclesToE_eq_zero XE pq.2 n _ hxO
      refine ⟨Module.AEval'.of (ψFil n).hom y, ?_⟩
      rw [show (ιFilPoly n).hom (Module.AEval'.of (ψFil n).hom y) = eφ ((XE.abutmentFiltrationι pq.2
          (-n) ≫ eAE.hom) y) from aevalModuleHom_apply_of (ιFil n).hom (hιFil_comm n) y,
        ← XE.abutmentFiltrationMap_ι pq.2 (-n), Category.assoc, ModuleCat.comp_apply, hy,
        ← ModuleCat.comp_apply, Category.assoc,
        show (eAE.inv ≫ inv (XE.abutmentFiltrationι (pq.2 + 1) (-n)) ≫
          XE.abutmentFiltrationι (pq.2 + 1) (-n) ≫ eAE.hom) (eφ.symm x) = eφ.symm x by
          rw [IsIso.inv_hom_id_assoc, Iso.inv_hom_id, ModuleCat.id_apply],
        LinearEquiv.apply_symm_apply]
    · rintro ⟨y, rfl⟩
      have hop0 : XE.abutmentFiltrationMap pq.2 (-n) ≫ serreOpcyclesToE XE pq.2 n = 0 := by
        rw [← cancel_mono (XE.EInftyIsoCokernel pq.2 (-n)).hom, Category.assoc,
          XE.opcyclesToE_EInftyIsoCokernel_hom, cokernel.condition, Limits.zero_comp]
      have hcomp0 : ιFil n ≫ edgeTopE_Z = 0 := by
        dsimp only [ιFil, edgeTopE_Z, serreEdgeTopMap]
        change (XE.abutmentFiltrationι pq.2 (-n) ≫ eAE.hom) ≫ _ = 0
        rw [← XE.abutmentFiltrationMap_ι pq.2 (-n), Category.assoc, Category.assoc,
          Iso.hom_inv_id_assoc, IsIso.hom_inv_id_assoc, reassoc_of% hop0, Limits.zero_comp]
      change Module.AEval'.of ((φSS.hom (((n : ℤ) + 2) + 1) (by omega)).f pq).hom
        ((ιFil n ≫ edgeTopE_Z) ((Module.AEval'.of (ψFil n).hom).symm y)) = 0
      rw [hcomp0]; exact map_zero _
  refine
    { ss := ssE, rInf := rInf, two_le_rInf := by omega
      firstQuadrant := fun p' q' hpq ↦ (ModuleCat.isZero_iff_subsingleton (R := Polynomial ℤ)).mpr
        ((Module.AEval'.of ((φSS.hom 3 (by omega)).f
          (serreHomIdxEquiv (p', q'))).hom).toEquiv.subsingleton_congr.mpr
          ((ModuleCat.isZero_iff_subsingleton (R := ℤ)).mp
            (isZero_serreSpectralSequence_firstQuadrant hp p' q' hpq)))
      filtration := fun k ↦ LinearMap.range (ιFilPoly k).hom
      filtration_zero := by
        have : Subsingleton (aevalModuleObj (ψFil 0).hom) :=
          (Module.AEval'.of (ψFil 0).hom).toEquiv.subsingleton_congr.mpr
            ((ModuleCat.isZero_iff_subsingleton (R := ℤ)).mp
              (TopCat.isZero_serreSpectralObject_abutmentFiltration p ℤ Set.univ (by omega) (-n)))
        refine eq_bot_iff.mpr fun _ ⟨a, ha⟩ ↦ ?_
        rw [← ha, Subsingleton.elim a 0, map_zero]; exact zero_mem _
      filtration_mono := fun k _ ↦ by
        rintro _ ⟨a, rfl⟩
        have hk : ((k + 1 : ℕ) : ℤ) - 1 = ((k : ℤ) - 1) + 1 := by omega
        let m := XE.abutmentFiltrationMap ((k : ℤ) - 1) (-n) ≫
          (eqToHom (by rw [hk]) : XE.abutmentFiltration (((k : ℤ) - 1) + 1) (-n) ⟶
            XE.abutmentFiltration (((k + 1 : ℕ) : ℤ) - 1) (-n))
        have hcomp : m ≫ ιFil (k + 1) = ιFil k := by
          dsimp only [ιFil, m]
          rw [Category.assoc, reassoc_of% hcancelFil hk.symm, XE.abutmentFiltrationMap_ι_assoc]
        refine ⟨Module.AEval'.of (ψFil (k + 1)).hom (m ((Module.AEval'.of (ψFil k).hom).symm a)),
          ?_⟩
        rw [aevalModuleHom_apply_of (ιFil (k + 1)).hom (hιFil_comm (k + 1))]
        exact congrArg eφ (ConcreteCategory.congr_hom hcomp _)
      filtration_top := by
        have : IsIso (XE.abutmentFiltrationι (((n + 1 : ℕ) : ℤ) - 1) (-n)) :=
          TopCat.isIso_serreSpectralObject_abutmentFiltrationι hp ℤ Set.univ
            (Set.subset_univ _) n (by omega)
        have : IsIso (ιFil (n + 1)) := inferInstance
        refine LinearMap.range_eq_top.mpr fun y ↦ ?_
        obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective (ιFil (n + 1))).1 inferInstance (eφ.symm y)
        exact ⟨Module.AEval'.of (ψFil (n + 1)).hom x,
          (aevalModuleHom_apply_of (ιFil (n + 1)).hom (hιFil_comm (n + 1)) x).trans
            (by rw [hx, LinearEquiv.apply_symm_apply])⟩
      gradedQuotIso := fun k hk ↦ by
        let pqk := serreHomIdxEquiv (k, (n : ℤ) - k)
        have hdeg : (-n : ℤ) = pqk.1 + pqk.2 :=
          (serreHomIdxEquiv_deg k ((n : ℤ) - k)).symm.trans (by omega) |>.symm
        have h0 := isZero_serreSpectralObject_H_bot_of_neg p
          (b := pqk.2 - (rInf + 1) + 2) (by change (k : ℤ) - 1 - _ + 2 < 0; omega) ((-n : ℤ) + 1)
        have h3 := isZero_serre_top_sub hp n (b := pqk.2 + (rInf + 1) - 1)
          (by change ((n + 1 : ℕ) : ℤ) ≤ (k : ℤ) - 1 + _ - 1; omega)
        let isoInf := XE.spectralSequencePageXIsoEInfty (rInf + 1) (by omega) pqk (-n) hdeg h0 h3
        have hkp : ((k + 1 : ℕ) : ℤ) - 1 = pqk.2 + 1 := by
          change ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) - 1 + 1; omega
        let qZ : XE.abutmentFiltration (((k + 1 : ℕ) : ℤ) - 1) (-n) ⟶
            (SE.page (rInf + 1) (by omega)).X pqk :=
          eqToHom (by rw [hkp]) ≫ serreOpcyclesToE XE pqk.2 n ≫ isoInf.inv
        have hqZ_comm : qZ.hom.comp (ψFil (k + 1)).hom =
            ((φSS.hom (rInf + 1) (by omega)).f pqk).hom.comp qZ.hom := aevalComm <| by
          have hinv := (inv_comm isoInf isoInf
            (SpectralObject.spectralSequencePageXMap_comp_pageXIsoEInfty_hom ΦE (rInf + 1)
              (by omega) pqk (-n) hdeg h0 h3 h0 h3)).symm
          have hcast : ∀ {a b : ℤ} (hab : a = b),
              (eqToHom (by rw [hab]) :
                XE.abutmentFiltration a (-n) ⟶ XE.abutmentFiltration b (-n)) ≫
                SpectralObject.opcyclesMapOfHom ΦE (homOfLE bot_le) (homOfLE le_top) (-n) =
                SpectralObject.opcyclesMapOfHom ΦE (homOfLE bot_le) (homOfLE le_top) (-n) ≫
                  eqToHom (by rw [hab]) := by rintro a _ rfl; simp
          dsimp only [qZ, ψFil, serreOpcyclesToE, φSS]
          simp only [SpectralObject.spectralSequenceMap_hom,
            SpectralObject.spectralSequencePageMap_f]
          rw [Category.assoc, Category.assoc, ← hinv, ← Category.assoc,
            ← SpectralObject.opcyclesMapOfHom_opcyclesToE_assoc, ← Category.assoc,
            ← hcast hkp, Category.assoc, Category.assoc]
        let eRange := LinearEquiv.ofInjective (ιFilPoly (k + 1)).hom
          (aevalModuleHom_injective (ψB := (singHomZ n).map φ) (ιFil (k + 1)) (hιFil_comm (k + 1)))
        refine ⟨ModuleCat.ofHom ((aevalModuleHom qZ.hom hqZ_comm).hom.comp eRange.symm.toLinearMap),
          fun x hx ↦ ?_⟩
        let a := eRange.symm x; let eFil : XE.abutmentFiltration (((k + 1 : ℕ) : ℤ) - 1) (-n) ⟶
            XE.abutmentFiltration (pqk.2 + 1) (-n) := eqToHom (by rw [hkp])
        have hxO : serreOpcyclesToE XE pqk.2 n
            (eFil ((Module.AEval'.of (ψFil (k + 1)).hom).symm a)) = 0 :=
          (ModuleCat.mono_iff_injective isoInf.inv).1 inferInstance
            (((Module.AEval'.of ((φSS.hom (rInf + 1) _).f pqk).hom).injective
              (hx.trans (map_zero _).symm)).trans (map_zero _).symm)
        obtain ⟨y, hy⟩ := exists_abutmentFiltrationMap_of_opcyclesToE_eq_zero XE pqk.2 n _ hxO
        refine ⟨Module.AEval'.of (ψFil k).hom y, ?_⟩
        rw [← congrArg Subtype.val (eRange.apply_symm_apply x),
          show (ιFilPoly k).hom (Module.AEval'.of (ψFil k).hom y) = eφ (ιFil k y) from
            aevalModuleHom_apply_of (ιFil k).hom (hιFil_comm k) y]
        refine congrArg eφ (congrArg eAE.hom ?_)
        change XE.abutmentFiltrationι pqk.2 (-n) y =
          XE.abutmentFiltrationι (((k + 1 : ℕ) : ℤ) - 1) (-n) _
        rw [← XE.abutmentFiltrationMap_ι pqk.2 (-n), ModuleCat.comp_apply, hy]
        exact ConcreteCategory.congr_hom (hcancelFil hkp) _
      edgeFactor := ⟨edgeTop, edgeMono, baseRowIso n, hMonoEdge, hEdgeFac, hKerTop⟩
      edgeTop := edgeTop, edgeMono := edgeMono, baseRowIso := baseRowIso
      edgeTop_epi := hEpiTop, edgeMono_mono := hMonoEdge, edge_fac := hEdgeFac
      ker_edgeTop := hKerTop
      underlyingPageIso := fun r _ pq' ↦
        aevalModuleUnderlyingIso ((φSS.hom (r + 1) (by omega)).f (serreHomIdxEquiv pq'))
      underlyingPageIso_d := fun r _ pq₁ pq₂ ↦ by
        ext x; exact (Module.AEval'.of _).symm_apply_apply _ }

/-- **Unconditional Strong Equivariant Serre Base-Edge Spectral Sequence for Hurewicz Fibrations**
(`\label{thm:ph-sew-serre-hurewicz}`): for any Hurewicz fibration `p : E ⟶ B` over an arbitrary
base `B` with path-connected fibres and homotopy-commuting `(φ, g)`, builds an
`EquivariantSerreBaseEdgeSS n (p.arbitraryBaseSerreSpectralSequence ℤ)` matching TauCeti's
arbitrary-base Serre spectral sequence with `Epi edgeTop` and all-degree base-row isomorphisms. -/
def serreEquivariantBaseEdgeSSHurewicz {E B : TopCat.{0}}
    {p : E ⟶ B} (hp : IsHurewiczFibration.{0} p) (hfib : ∀ b : B, PathConnectedSpace (p.fiber b))
    {φ : E ⟶ E} {g : B ⟶ B} (hcomm : (φ ≫ p).hom.Homotopic (p ≫ g).hom) (n : ℕ) :
    EquivariantSerreBaseEdgeSS n (p.arbitraryBaseSerreSpectralSequence ℤ)
      (fun m ↦ aevalModuleObj (singularHomologyIntMap m g))
      (aevalModuleHom (ψA := singularHomologyIntMap n φ) (ψB := singularHomologyIntMap n g)
        (singularHomologyIntMap n p) (by
          rw [← singularHomologyIntMap_comp, ← singularHomologyIntMap_comp]
          exact singularHomologyIntMap_congr_homotopic n hcomm)) := by
  let ΓB : TopCat.{0} := sigmaCWApproximation B; let w : ΓB ⟶ B := sigmaCWApproximationMap B
  have hw := isWeakHomotopyEquivalence_sigmaCWApproximationMap B
  let g₀ : ΓB ⟶ ΓB := TopCat.ofHom (sigmaCWApproximationLift g.hom)
  have hg₀ : (g₀ ≫ w).hom.Homotopic (w ≫ g).hom := comp_sigmaCWApproximationLift_homotopic g.hom
  let eU : ΓB ≃ₜ (Set.univ : Set ΓB) := (Homeomorph.Set.univ ΓB).symm
  let eUm : C(ΓB, (Set.univ : Set ΓB)) := ⟨eU, eU.continuous⟩
  let eUsm : C((Set.univ : Set ΓB), ΓB) := ⟨eU.symm, eU.symm.continuous⟩
  let hexCell := exists_isCellular_homotopic (TopCat.ofHom (eUm.comp (g₀.hom.comp eUsm)))
  let g₁ : ΓB ⟶ ΓB := TopCat.ofHom (eUsm.comp (hexCell.choose.hom.comp eUm))
  have hg₁_cell : IsCellular (Set.univ : Set ΓB) (Set.univ : Set ΓB)
      (TopCat.ofHom (g₁.hom.restrictPreimage Set.univ)) :=
    (TopCat.ext fun ⟨_, _⟩ ↦ rfl : TopCat.ofHom (g₁.hom.restrictPreimage Set.univ) =
      hexCell.choose) ▸ hexCell.choose_spec.1
  have hg₁w : (w ≫ g).hom.Homotopic (g₁ ≫ w).hom := by
    obtain ⟨H⟩ := hexCell.choose_spec.2
    have hg₁_hom : g₀.hom.Homotopic g₁.hom :=
      ⟨{ toFun := fun p ↦ eU.symm (H (p.1, eU p.2))
         continuous_toFun := eU.symm.continuous.comp
           (H.continuous.comp (continuous_fst.prodMk (eU.continuous.comp continuous_snd)))
         map_zero_left := fun x ↦ by
           simpa [eU, eUm, eUsm] using congrArg eU.symm (H.map_zero_left (eU x))
         map_one_left := fun x ↦ congrArg eU.symm (H.map_one_left (eU x)) }⟩
    exact hg₀.symm.trans ((ContinuousMap.Homotopic.refl w.hom).comp hg₁_hom)
  let E' : TopCat.{0} := TopCat.of {x : ΓB × E // w x.1 = p x.2}
  let p' : E' ⟶ ΓB := TopCat.pullbackFst w p; let q : E' ⟶ E := TopCat.pullbackSnd w p
  have hp' := TopCat.mem_serreFibrations_pullbackFst hp.mem_serreFibrations w
  have hq_whe := TopCat.isWeakHomotopyEquivalence_pullbackSnd hp.mem_serreFibrations hw
  have hfib' : ∀ x : ΓB, PathConnectedSpace (p'.fiber x) := fun x ↦
    have := hfib (w x)
    (TopCat.homeoOfIso (p.fiberPullbackFstIso w x)).symm.surjective.pathConnectedSpace
      (TopCat.homeoOfIso (p.fiberPullbackFstIso w x)).symm.continuous
  have hqp : (q ≫ p ≫ g).hom.Homotopic (p' ≫ w ≫ g).hom := by
    rw [show (q ≫ p ≫ g).hom = (p' ≫ w ≫ g).hom from
      ContinuousMap.ext fun x ↦ congrArg g x.2.symm]
  have hbase_hom : (q ≫ φ ≫ p).hom.Homotopic (p' ≫ g₁ ≫ w).hom :=
    (hcomm.comp (ContinuousMap.Homotopic.refl q.hom)).trans <|
      hqp.trans (hg₁w.comp (ContinuousMap.Homotopic.refl p'.hom))
  let H := Classical.choice hbase_hom
  let hexG := hp.hasHomotopyLiftingProperty E' (q ≫ φ).hom H.toContinuousMap H.map_zero_left
  let G := hexG.choose
  let f₁ : C(E', E) := ⟨fun x ↦ G (1, x), G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let φ' : E' ⟶ E' := TopCat.ofHom ⟨fun x ↦ ⟨(g₁ (p' x), f₁ x),
    (H.map_one_left x).symm.trans (congrFun hexG.choose_spec.1 (1, x)).symm⟩,
    ((g₁.hom.continuous.comp p'.hom.continuous).prodMk f₁.continuous).subtype_mk _⟩
  have hφ'q : (φ' ≫ q).hom.Homotopic (q ≫ φ).hom :=
    ⟨(ContinuousMap.Homotopy.mk ⟨fun z ↦ G z, G.continuous⟩ (fun x ↦ hexG.choose_spec.2 x)
      (fun _ ↦ rfl)).symm⟩
  have : IsIso ((singHomZ n).map q) := hq_whe.isIso_singularHomologyMap Z0 n
  have hhomComm : ∀ (d : ℕ) {X Y : TopCat.{0}} {u : X ⟶ Y} {fX : X ⟶ X} {fY : Y ⟶ Y},
      (u ≫ fY).hom.Homotopic (fX ≫ u).hom →
      (singHomZ d).map u ≫ (singHomZ d).map fY = (singHomZ d).map fX ≫ (singHomZ d).map u :=
    fun d {_ _ u fX fY} h ↦ ModuleCat.hom_ext <| by
      change (singularHomologyIntMap d fY).comp (singularHomologyIntMap d u) =
        (singularHomologyIntMap d u).comp (singularHomologyIntMap d fX)
      rw [← singularHomologyIntMap_comp, ← singularHomologyIntMap_comp]
      exact singularHomologyIntMap_congr_homotopic d h
  refine EquivariantSerreBaseEdgeSS.ofIso
    (serreEquivariantBaseEdgeSSCW hp' hfib' (rfl : φ' ≫ p' = p' ≫ g₁) hg₁_cell n)
    (aevalModuleIso (asIso ((singHomZ n).map q)) (hhomComm n hφ'q.symm))
    (fun m ↦ have := hw.isIso_singularHomologyMap Z0 m
      aevalModuleIso (asIso ((singHomZ m).map w)) (hhomComm m hg₁w)) ?_
  ext x; refine congrArg (Module.AEval'.of (singularHomologyIntMap n g)) ?_
  change (singularHomologyIntMap n p ∘ₗ singularHomologyIntMap n q) _ =
    (singularHomologyIntMap n w ∘ₗ singularHomologyIntMap n p') _
  rw [← singularHomologyIntMap_comp, ← singularHomologyIntMap_comp,
    show q ≫ p = p' ≫ w from TopCat.ext fun z ↦ z.2.symm]; rfl

private def gradedMapObjSingleIso (F : GradedObject (ℕ × ℕ) (ModuleCat.{0} ℤ)) (d : ℕ)
    (hzero : ∀ p q, p + q = d → p ≠ 0 → IsZero (F (p, q))) :
    GradedObject.mapObj F (fun x ↦ x.1 + x.2) d ≅ F (0, d) where
  hom := GradedObject.descMapObj F (fun x ↦ x.1 + x.2)
    (fun pq _ ↦ if h : pq = (0, d) then eqToHom (by rw [h]) else 0)
  inv := GradedObject.ιMapObj F (fun x ↦ x.1 + x.2) (0, d) d (zero_add d)
  hom_inv_id := GradedObject.mapObj_ext _ _ _ _ fun ⟨p, q⟩ hpq ↦ by
    rw [← Category.assoc, GradedObject.ι_descMapObj, Category.comp_id]
    by_cases hp : p = 0
    · subst hp; have hq : q = d := by simpa using hpq
      subst hq; simp
    · exact (hzero p q hpq hp).eq_of_src _ _
  inv_hom_id := by rw [GradedObject.ι_descMapObj]; simp

private theorem uct_transport {B : TopCat.{0}} {M X : ModuleCat.{0} ℤ} {k : ℕ} (hk : 1 ≤ k)
    (e : X ≅ ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj M).obj B) :
    ∃ (ι : (singularHomologyInt k B ⊗ M : ModuleCat.{0} ℤ) ⟶ X)
      (π : X ⟶ (((Tor (ModuleCat.{0} ℤ) 1).obj M).obj (singularHomologyInt (k - 1) B))),
      Mono ι ∧ Epi π ∧ Function.Exact ι.hom π.hom := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  let P := TopCat.of PUnit.{1}; let Z : ModuleCat.{0} ℤ := 𝟙_ (ModuleCat.{0} ℤ)
  let H (p : ℕ) (N : ModuleCat.{0} ℤ) := (singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj N
  have : Module.Projective ℤ Z := inferInstanceAs (Module.Projective ℤ ℤ)
  let K := TopCat.singularHomologyKunnethShortComplex P B M Z m
  have hP0 : (H 0 M).obj P ≅ M := asIso (P.singularHomology₀ε M)
  have hPpos : ∀ p : ℕ, p ≠ 0 → IsZero ((H p M).obj P) :=
    fun p hp ↦ isZero_singularHomologyFunctor_of_contractibleSpace M P hp
  let e1 : K.X₁ ≅ (singularHomologyInt (m + 1) B ⊗ M : ModuleCat.{0} ℤ) :=
    gradedMapObjSingleIso (fun pq ↦ (H pq.1 M).obj P ⊗ (H pq.2 Z).obj B) (m + 1)
      (fun p _ _ hp ↦ ((tensoringRight _).obj _).map_isZero (hPpos p hp)) ≪≫
      tensorIso hP0 (Iso.refl _) ≪≫ β_ M (singularHomologyInt (m + 1) B)
  let e2 : K.X₂ ≅ X := ((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).mapIso (ρ_ M)).app
      (P ⊗ B) ≪≫ (H (m + 1) M).mapIso (TopCat.isoOfHomeo (Homeomorph.punitProd B)) ≪≫ e.symm
  let e3 : K.X₃ ≅ (((Tor (ModuleCat.{0} ℤ) 1).obj M).obj (singularHomologyInt m B)) :=
    gradedMapObjSingleIso (fun pq ↦ ((Tor (ModuleCat.{0} ℤ) 1).obj ((H pq.1 M).obj P)).obj
        ((H pq.2 Z).obj B)) m (fun p q _ hp ↦ (IsZero.iff_id_eq_zero _).2 <| by
        have h := nsmul_id_Tor_eq_zero (e := 1)
          (by rw [one_smul]; exact (hPpos p hp).eq_of_src _ _) ((H q Z).obj B) 1
        rwa [one_smul] at h) ≪≫ ((Tor (ModuleCat.{0} ℤ) 1).mapIso hP0).app (singularHomologyInt m B)
  let ι := e1.inv ≫ K.f ≫ e2.hom; let π := e2.inv ≫ K.g ≫ e3.hom
  have hzero : ι ≫ π = 0 := by
    dsimp only [ι, π, K]; rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
      TopCat.singularHomologyKunneth_comp_singularHomologyToTor_assoc, Limits.zero_comp,
      Limits.comp_zero]
  have hS : (ShortComplex.mk ι π hzero).ShortExact := ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk e1 e2 e3 (by simp [ι]) (by simp [π]))
    (TopCat.singularHomologyKunnethShortComplex_shortExact P B M Z m)
  exact ⟨ι, π, hS.mono_f, hS.epi_g, fun x ↦ ⟨(ShortComplex.moduleCat_exact_iff _).1 hS.exact x,
    fun ⟨y, hy⟩ ↦ hy ▸ ConcreteCategory.congr_hom hzero y⟩⟩

section SecondPage

variable {n : ℕ} {E B : TopCat.{0}} [SimplyConnectedSpace B] {p : E ⟶ B}
  {A : ModuleCat.{0} (Polynomial ℤ)} {B_mod : ℕ → ModuleCat.{0} (Polynomial ℤ)} {π : A ⟶ B_mod n}

/-- **`E²`-Page Identification (CW Base)** (`\label{thm:ph-sew-e2-ident}`): for any
`EquivariantSerreBaseEdgeSS` attached to `serreSpectralSequence univ p ℤ` over a simply connected
CW base `B`, `E²_{k, q} ≅ H_k(B; H_q(p⁻¹(b₀); ℤ))` as `ℤ`-modules. -/
def EquivariantSerreBaseEdgeSS.secondPageIsoCW [T2Space B] [Topology.CWComplex (Set.univ : Set B)]
    (S : EquivariantSerreBaseEdgeSS n (TopCat.serreSpectralSequence (Set.univ : Set B) p ℤ) B_mod π)
    (hp : TopCat.serreFibrations p) (b₀ : B) (k q : ℕ) :
    ModuleCat.of ℤ ((S.ss.page 2 le_rfl).X (k, q)) ≅
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (singularHomologyInt q (p.fiber b₀))).obj B :=
  S.underlyingPageIso 2 le_rfl (k, q) ≪≫ serreSecondPageIsoSingularHomology hp ℤ b₀ k q

/-- **Fibre-Edge Identification (CW Base)** (`\label{thm:ph-sew-e2-ident}`):
`E²_{0, q} ≅ H_q(p⁻¹(b₀); ℤ)` as `ℤ`-modules over a simply connected CW base `B`. -/
def EquivariantSerreBaseEdgeSS.fiberEdgeIsoCW [T2Space B] [Topology.CWComplex (Set.univ : Set B)]
    (S : EquivariantSerreBaseEdgeSS n (TopCat.serreSpectralSequence (Set.univ : Set B) p ℤ) B_mod π)
    (hp : TopCat.serreFibrations p) (b₀ : B) (q : ℕ) :
    ModuleCat.of ℤ ((S.ss.page 2 le_rfl).X (0, q)) ≅ singularHomologyInt q (p.fiber b₀) :=
  S.secondPageIsoCW hp b₀ 0 q ≪≫ asIso (B.singularHomology₀ε (singularHomologyInt q (p.fiber b₀)))

/-- **Universal Coefficient `E²`-Page Exact Sequence (CW Base)** (`\label{thm:ph-sew-e2-ident}`):
for `k ≥ 1`, `0 ⟶ H_k(B; ℤ) ⊗ H_q(F; ℤ) ⟶ E²_{k, q} ⟶ Tor₁(H_q(F; ℤ), H_{k-1}(B; ℤ)) ⟶ 0`. -/
theorem EquivariantSerreBaseEdgeSS.uctExactCW [T2Space B] [Topology.CWComplex (Set.univ : Set B)]
    (S : EquivariantSerreBaseEdgeSS n (TopCat.serreSpectralSequence (Set.univ : Set B) p ℤ) B_mod π)
    (hp : TopCat.serreFibrations p) (b₀ : B) (k q : ℕ) (hk : 1 ≤ k) :
    ∃ (ι : (singularHomologyInt k B ⊗ singularHomologyInt q (p.fiber b₀) : ModuleCat.{0} ℤ) ⟶
          ModuleCat.of ℤ ((S.ss.page 2 le_rfl).X (k, q)))
      (π_uct : ModuleCat.of ℤ ((S.ss.page 2 le_rfl).X (k, q)) ⟶
          (((Tor (ModuleCat.{0} ℤ) 1).obj (singularHomologyInt q (p.fiber b₀))).obj
            (singularHomologyInt (k - 1) B))),
      Mono ι ∧ Epi π_uct ∧ Function.Exact ι.hom π_uct.hom :=
  uct_transport hk (S.secondPageIsoCW hp b₀ k q)

/-- **`E²`-Page Identification (Arbitrary Base)** (`\label{thm:ph-sew-e2-ident}`): for any
`EquivariantSerreBaseEdgeSS` attached to `p.arbitraryBaseSerreSpectralSequence ℤ` over a simply
connected base `B`, `E²_{k, q} ≅ H_k(B; H_q(p⁻¹(b₀); ℤ))` as `ℤ`-modules. -/
def EquivariantSerreBaseEdgeSS.secondPageIso
    (S : EquivariantSerreBaseEdgeSS n (p.arbitraryBaseSerreSpectralSequence ℤ) B_mod π)
    (hp : TopCat.serreFibrations p) (b₀ : B) (k q : ℕ) :
    ModuleCat.of ℤ ((S.ss.page 2 le_rfl).X (k, q)) ≅
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (singularHomologyInt q (p.fiber b₀))).obj B :=
  S.underlyingPageIso 2 le_rfl (k, q) ≪≫
    arbitraryBaseSerreSecondPageIsoSingularHomology hp ℤ b₀ k q

/-- **Fibre-Edge Identification (Arbitrary Base)** (`\label{thm:ph-sew-e2-ident}`):
`E²_{0, q} ≅ H_q(p⁻¹(b₀); ℤ)` as `ℤ`-modules over a simply connected base `B`. -/
def EquivariantSerreBaseEdgeSS.fiberEdgeIso
    (S : EquivariantSerreBaseEdgeSS n (p.arbitraryBaseSerreSpectralSequence ℤ) B_mod π)
    (hp : TopCat.serreFibrations p) (b₀ : B) (q : ℕ) :
    ModuleCat.of ℤ ((S.ss.page 2 le_rfl).X (0, q)) ≅ singularHomologyInt q (p.fiber b₀) :=
  S.secondPageIso hp b₀ 0 q ≪≫ asIso (B.singularHomology₀ε (singularHomologyInt q (p.fiber b₀)))

/-- **Universal Coefficient `E²`-Page Exact Sequence (Arbitrary Base)**
(`\label{thm:ph-sew-e2-ident}`): for `k ≥ 1`,
`0 ⟶ H_k(B; ℤ) ⊗ H_q(F; ℤ) ⟶ E²_{k, q} ⟶ Tor₁(H_q(F; ℤ), H_{k-1}(B; ℤ)) ⟶ 0`. -/
theorem EquivariantSerreBaseEdgeSS.uctExact
    (S : EquivariantSerreBaseEdgeSS n (p.arbitraryBaseSerreSpectralSequence ℤ) B_mod π)
    (hp : TopCat.serreFibrations p) (b₀ : B) (k q : ℕ) (hk : 1 ≤ k) :
    ∃ (ι : (singularHomologyInt k B ⊗ singularHomologyInt q (p.fiber b₀) : ModuleCat.{0} ℤ) ⟶
          ModuleCat.of ℤ ((S.ss.page 2 le_rfl).X (k, q)))
      (π_uct : ModuleCat.of ℤ ((S.ss.page 2 le_rfl).X (k, q)) ⟶
          (((Tor (ModuleCat.{0} ℤ) 1).obj (singularHomologyInt q (p.fiber b₀))).obj
            (singularHomologyInt (k - 1) B))),
      Mono ι ∧ Epi π_uct ∧ Function.Exact ι.hom π_uct.hom :=
  uct_transport hk (S.secondPageIso hp b₀ k q)

end SecondPage

/-! ### 3. Topological Ground Witness and Non-Fibration Sharpness -/

/-- **Topological Ground Witness (`Circle` Identity Fibration)** (`\label{prop:ph-sew-ground}`):
for every power `k : ℕ`, the identity Hurewicz fibration on `Circle` canonically admits a strong
non-vacuous `EquivariantSerreBaseEdgeSS 1` matching `arbitraryBaseSerreSpectralSequence (𝟙 _) ℤ`,
equivariant under the H-space `k`-th power map. -/
theorem ground_circle_id_serreSS (k : ℕ) :
    let φ := (HomotopyCommHSpace.ofCommMonoid Circle).powerMap k
    Nonempty (EquivariantSerreBaseEdgeSS 1
      (TopCat.Hom.arbitraryBaseSerreSpectralSequence (𝟙 (TopCat.of Circle)) ℤ)
      (fun m ↦ aevalModuleObj (singularHomologyIntMap m φ))
      (aevalModuleHom (ψA := singularHomologyIntMap 1 φ) (ψB := singularHomologyIntMap 1 φ)
        (singularHomologyIntMap 1 (𝟙 (TopCat.of Circle))) (by
          rw [← singularHomologyIntMap_comp, ← singularHomologyIntMap_comp,
            Category.comp_id, Category.id_comp]))) :=
  let φ := (HomotopyCommHSpace.ofCommMonoid Circle).powerMap k
  ⟨serreEquivariantBaseEdgeSSHurewicz (φ := φ) (g := φ)
    (Homeomorph.refl (TopCat.of Circle)).isHurewiczFibration.{0}
    (fun b ↦ have : Unique (TopCat.Hom.fiber (𝟙 (TopCat.of Circle)) b) :=
        ⟨⟨⟨b, rfl⟩⟩, fun ⟨_, hx⟩ ↦ Subtype.ext hx⟩
      inferInstance)
    (by rw [Category.comp_id, Category.id_comp]) 1⟩

/-- **Non-Fibration Sharpness (`PEmpty ⟶ Circle`)** (`\label{prop:ph-sew-ground}`):
for every degree `n : ℕ`, the empty-fibre map `p : PEmpty ⟶ Circle` admits NO
`EquivariantSerreBaseEdgeSS n (p.arbitraryBaseSerreSpectralSequence ℤ)`, proving that the public
specification cannot be inhabited vacuously or by empty-fibre non-fibrations. -/
theorem isEmpty_equivariantSerreBaseEdgeSS_pempty_circle (n : ℕ)
    (p : TopCat.of PEmpty.{1} ⟶ TopCat.of Circle) :
    IsEmpty (EquivariantSerreBaseEdgeSS n (p.arbitraryBaseSerreSpectralSequence ℤ)
      (fun m ↦ aevalModuleObj (singularHomologyIntMap m (𝟙 (TopCat.of Circle))))
      (aevalModuleHom (ψA := singularHomologyIntMap n (𝟙 (TopCat.of PEmpty.{1})))
        (ψB := singularHomologyIntMap n (𝟙 (TopCat.of Circle)))
        (singularHomologyIntMap n p) (by
          rw [← singularHomologyIntMap_comp, ← singularHomologyIntMap_comp,
            Category.comp_id, Category.id_comp]))) := by
  refine ⟨fun S ↦ ?_⟩
  let w := sigmaCWApproximationMap (TopCat.of Circle)
  have : IsEmpty (TopCat.of {x : sigmaCWApproximation (TopCat.of Circle) × PEmpty.{1} //
      w x.1 = p x.2}) := ⟨fun x ↦ x.1.2.elim⟩
  have hE2_zero : IsZero (((p.arbitraryBaseSerreSpectralSequence ℤ).page 3 (by omega)).X
      (serreHomIdxEquiv (0, 0))) :=
    (ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_serrePageTwo_of_preimageSkeleton_empty
      (TopCat.pullbackFst w p) _ (Set.eq_empty_of_isEmpty _))).of_iso
      ((p.arbitraryBaseSerreSpectralSequence ℤ).iso 2 3 _ rfl le_rfl).symm
  let ψ0 := singularHomologyIntMap 0 (𝟙 (TopCat.of Circle))
  have hsubB : Subsingleton (singularHomologyInt 0 (TopCat.of Circle)) :=
    (Module.AEval'.of ψ0).toEquiv.subsingleton_congr.mp <|
      (S.baseRowIso 0).symm.toLinearEquiv.toEquiv.subsingleton_congr.mpr <|
        (S.underlyingPageIso 2 le_rfl (0, 0)).toLinearEquiv.toEquiv.subsingleton_congr.mpr
          ((ModuleCat.isZero_iff_subsingleton (R := ℤ)).mp hE2_zero)
  have hsec := ConcreteCategory.congr_hom (singularHomology₀Section_singularHomology₀ε
    (X := TopCat.of Circle) (ModuleCat.of ℤ ℤ) (1 : Circle)) (1 : ℤ)
  have hz : singularHomology₀Section (X := TopCat.of Circle) (ModuleCat.of ℤ ℤ)
      (1 : Circle) (1 : ℤ) = 0 := Subsingleton.elim _ _
  rw [ModuleCat.comp_apply, hz, map_zero, ModuleCat.id_apply] at hsec
  exact one_ne_zero hsec.symm

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreEdgeWeight

end
