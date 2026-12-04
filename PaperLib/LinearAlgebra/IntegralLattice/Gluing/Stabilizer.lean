module

public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.OrthogonalGroup
public import TauCeti.LinearAlgebra.IntegralLattice.Overlattice.OrthogonalQuotient.Bilinear
public import TauCeti.LinearAlgebra.IntegralLattice.Overlattice.OrthogonalQuotient.Quadratic
public import TauCeti.LinearAlgebra.IntegralLattice.RankOne.Basic

import TauCeti.LinearAlgebra.IntegralLattice.RankOne.Discriminant

/-!
# Overlattice Automorphism Stabilizer and Subquotient Descent

Under the order isomorphism between intermediate carriers `L ≤ M ≤ Lᵛ` of an integral lattice `L`
and additive subgroups `H = M / L ≤ A_L` of its discriminant group, a self-isometry `g ∈ O(L)`
fixes `M` if and only if its induced discriminant automorphism stabilizes `H` in `A_L`.

This file defines the stabilizer subgroup `L.overlatticeStabilizer H ≤ O(L)`, shows that it
contains the discriminant kernel `Õ(L)`, constructs the injective homomorphic descents
`overlatticeLiftHom` (for bilinear-isotropic `H`) and `evenOverlatticeLiftHom` (onto
`ofIsotropicSubgroup` for even lattices), proves compatibility with the induced subquotient action
on `H⊥ / H`, and provides positive and negative witnesses on `⟨2⟩ ⊥ ⟨2⟩`.

## Main declarations

* `intermediateCarrierEquiv_eq_self_iff`, `map_intermediateCarrier_ambientEquiv_eq_self_iff`,
  `overlatticeStabilizer`, `mem_overlatticeStabilizer_iff`,
  `intermediateCarrierEquiv_ofDiscriminantSubgroup_eq_self_iff`,
  `discriminantKernel_le_overlatticeStabilizer`, `overlatticeStabilizer_bot`,
  `overlatticeStabilizer_top`:
  stabilizer criterion `g(M) = M ↔ gbar(H) = H`, stabilizer subgroup, and containment of `Õ(L)`.
* `map_discriminantBilinearIsometry_of_mem_overlatticeStabilizer`,
  `map_discriminantQuadraticIsometry_of_mem_overlatticeStabilizer`,
  `overlatticeLiftHom`, `overlatticeLiftHom_apply`, `overlatticeLiftHom_symm_apply`,
  `overlatticeLiftHom_injective`,
  `discriminantBilinearOrthogonalQuotientIsometryOfSubgroup_overlatticeLiftHom`,
  `discriminantOrthogonalQuotientIsometryOfSubgroup_overlatticeLiftHom`,
  `evenOverlatticeLiftHom`, `evenOverlatticeLiftHom_apply`, `evenOverlatticeLiftHom_injective`,
  `ofIsotropicSubgroupDiscriminantIsometry`,
  `ofIsotropicSubgroupDiscriminantIsometry_evenOverlatticeLiftHom`:
  injective homomorphic descent to `O(M_H)` and subquotient intertwining on `H⊥ / H`.
* `a1DiagSubgroup`, `a1LeftSubgroup`, `orthogonalSumComm_mem_overlatticeStabilizer_a1Diag`,
  `orthogonalSumComm_notMem_overlatticeStabilizer_a1Left`:
  positive and negative stabilizer witnesses on `⟨2⟩ ⊥ ⟨2⟩`.
-/

public section

namespace TauCeti.IntegralLattice

universe u

/-! ## Overlattice automorphism stabilizer and descent -/

section OverlatticeStabilizer

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

/-- **Overlattice automorphism stabilizer criterion**: transporting an intermediate carrier
`L ≤ M ≤ Lᵛ` along `g ∈ O(L)` fixes `M` if and only if the induced automorphism on `A_L` fixes
`M / L`. -/
theorem intermediateCarrierEquiv_eq_self_iff (L : IntegralLattice V) (g : Isometry L L)
    (M : L.IntermediateCarrier) :
    g.intermediateCarrierEquiv M = M ↔
      (L.discriminantSubgroup M).map (Isometry.discriminantGroupHom L g).toAddMonoidHom =
        L.discriminantSubgroup M := by
  rw [Isometry.discriminantGroupHom_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ L.intermediateCarrierOrderIsoDiscriminantSubgroup.injective ?_⟩
  · have hmap := g.discriminantSubgroup_intermediateCarrierEquiv M
    rwa [h, eq_comm] at hmap
  · rwa [L.intermediateCarrierOrderIsoDiscriminantSubgroup_apply,
      L.intermediateCarrierOrderIsoDiscriminantSubgroup_apply,
      g.discriminantSubgroup_intermediateCarrierEquiv]

/-- Carrier-submodule form of `intermediateCarrierEquiv_eq_self_iff`: the ambient `ℤ`-equivalence
of `g ∈ O(L)` maps `M` onto itself if and only if `g` stabilizes `M / L` in `A_L`. -/
theorem map_intermediateCarrier_ambientEquiv_eq_self_iff (L : IntegralLattice V)
    (g : Isometry L L) (M : L.IntermediateCarrier) :
    M.1.map g.ambientEquiv.toLinearMap = M.1 ↔
      (L.discriminantSubgroup M).map (Isometry.discriminantGroupHom L g).toAddMonoidHom =
        L.discriminantSubgroup M := by
  rw [← g.intermediateCarrierEquiv_apply_coe M, ← Subtype.ext_iff,
    intermediateCarrierEquiv_eq_self_iff]

/-- The subgroup of self-isometries `g ∈ O(L)` whose induced discriminant-group automorphism
stabilizes `H ≤ A_L`. -/
def overlatticeStabilizer (L : IntegralLattice V) (H : AddSubgroup L.DiscriminantGroup) :
    Subgroup (Isometry L L) where
  carrier := {g | H.map (Isometry.discriminantGroupHom L g).toAddMonoidHom = H}
  one_mem' := by
    change H.map (Isometry.discriminantGroupHom L 1).toAddMonoidHom = H
    rw [map_one]; exact AddSubgroup.map_id H
  mul_mem' {g₁ g₂} hg₁ hg₂ := by
    change H.map (Isometry.discriminantGroupHom L (g₁ * g₂)).toAddMonoidHom = H
    rw [map_mul, LinearEquiv.mul_eq_trans]
    have hcomp : ((Isometry.discriminantGroupHom L g₂).trans
        (Isometry.discriminantGroupHom L g₁)).toAddMonoidHom =
      (Isometry.discriminantGroupHom L g₁).toAddMonoidHom.comp
        (Isometry.discriminantGroupHom L g₂).toAddMonoidHom := rfl
    rw [hcomp, ← AddSubgroup.map_map]; exact (congrArg _ hg₂).trans hg₁
  inv_mem' {g} hg := by
    change H.map (Isometry.discriminantGroupHom L g⁻¹).toAddMonoidHom = H
    have hinv : Isometry.discriminantGroupHom L g⁻¹ = (Isometry.discriminantGroupHom L g).symm := by
      rw [Isometry.discriminantGroupHom_apply, Isometry.discriminantGroupHom_apply,
        Isometry.inv_def, Isometry.discriminantGroupEquiv_symm]
    rw [hinv]; conv_lhs => rw [← hg]
    have hcomp : ((Isometry.discriminantGroupHom L g).symm).toAddMonoidHom.comp
        (Isometry.discriminantGroupHom L g).toAddMonoidHom = AddMonoidHom.id _ :=
      AddMonoidHom.ext fun x ↦ (Isometry.discriminantGroupHom L g).symm_apply_apply x
    rw [AddSubgroup.map_map, hcomp, AddSubgroup.map_id]

/-- Definitional membership expansion of `TauCeti.IntegralLattice.overlatticeStabilizer`. -/
@[simp, grind =]
theorem mem_overlatticeStabilizer_iff (L : IntegralLattice V)
    (H : AddSubgroup L.DiscriminantGroup) (g : Isometry L L) :
    g ∈ L.overlatticeStabilizer H ↔
      H.map (Isometry.discriminantGroupHom L g).toAddMonoidHom = H := Iff.rfl

private theorem map_discriminantGroupEquiv_of_mem {L : IntegralLattice V}
    {H : AddSubgroup L.DiscriminantGroup} {g : Isometry L L} (hg : g ∈ L.overlatticeStabilizer H) :
    H.map (g.discriminantGroupEquiv.toAddEquiv :
      L.DiscriminantGroup →+ L.DiscriminantGroup) = H := by
  have h := (mem_overlatticeStabilizer_iff L H g).mp hg
  rwa [Isometry.discriminantGroupHom_apply] at h

/-- A self-isometry stabilizes `L_H` if and only if it belongs to `L.overlatticeStabilizer H`. -/
theorem intermediateCarrierEquiv_ofDiscriminantSubgroup_eq_self_iff
    (L : IntegralLattice V) (H : AddSubgroup L.DiscriminantGroup) (g : Isometry L L) :
    g.intermediateCarrierEquiv (L.intermediateCarrierOfDiscriminantSubgroup H) =
        L.intermediateCarrierOfDiscriminantSubgroup H ↔
      g ∈ L.overlatticeStabilizer H := by
  rw [intermediateCarrierEquiv_eq_self_iff,
    L.discriminantSubgroup_intermediateCarrierOfDiscriminantSubgroup, mem_overlatticeStabilizer_iff]

/-- The discriminant kernel `Õ(L)` stabilizes every discriminant subgroup `H ≤ A_L`. -/
theorem discriminantKernel_le_overlatticeStabilizer (L : IntegralLattice V)
    (H : AddSubgroup L.DiscriminantGroup) :
    Isometry.discriminantKernel L ≤ L.overlatticeStabilizer H := fun g hg ↦ by
  rw [mem_overlatticeStabilizer_iff]
  rw [← Isometry.ker_discriminantGroupHom, MonoidHom.mem_ker] at hg
  rw [hg]; exact AddSubgroup.map_id H

@[simp]
theorem overlatticeStabilizer_bot (L : IntegralLattice V) : L.overlatticeStabilizer ⊥ = ⊤ :=
  eq_top_iff.mpr fun g _ ↦ (mem_overlatticeStabilizer_iff L ⊥ g).mpr (AddSubgroup.map_bot _)

@[simp]
theorem overlatticeStabilizer_top (L : IntegralLattice V) : L.overlatticeStabilizer ⊤ = ⊤ :=
  eq_top_iff.mpr fun g _ ↦ (mem_overlatticeStabilizer_iff L ⊤ g).mpr
    (AddSubgroup.map_top_of_surjective _ (Isometry.discriminantGroupHom L g).surjective)

section Nondegenerate

variable (L : IntegralLattice V) [L.IsNondegenerate]

/-- Subgroup stabilization viewed in `L.discriminantBilinearModule`. -/
theorem map_discriminantBilinearIsometry_of_mem_overlatticeStabilizer
    {H : AddSubgroup L.DiscriminantGroup} {g : Isometry L L} (hg : g ∈ L.overlatticeStabilizer H) :
    (H : AddSubgroup L.discriminantBilinearModule).map
      (g.discriminantBilinearIsometry.toAddEquiv :
        L.discriminantBilinearModule →+ L.discriminantBilinearModule) = H := by
  rw [g.discriminantBilinearIsometry_toAddEquiv]; exact map_discriminantGroupEquiv_of_mem hg

/-- Subgroup stabilization viewed in `L.discriminantQuadraticModule hL`. -/
theorem map_discriminantQuadraticIsometry_of_mem_overlatticeStabilizer
    (hL : L.IsEven) {H : AddSubgroup L.DiscriminantGroup} {g : Isometry L L}
    (hg : g ∈ L.overlatticeStabilizer H) :
    (H : AddSubgroup (L.discriminantQuadraticModule hL)).map
      ((g.discriminantQuadraticIsometry hL).toAddEquiv :
        L.discriminantQuadraticModule hL →+ L.discriminantQuadraticModule hL) = H := by
  rw [g.discriminantQuadraticIsometry_toAddEquiv]; exact map_discriminantGroupEquiv_of_mem hg

/-- **Homomorphic descent to an integral overlattice**: every `g ∈ L.overlatticeStabilizer H`
restricts to a self-isometry of `M_H`, defining `overlatticeStabilizer H →* O(M_H)`. -/
noncomputable def overlatticeLiftHom {H : AddSubgroup L.DiscriminantGroup}
    (hH : L.discriminantBilinearModule.IsIsotropic H) :
    let hM := (L.isIntegral_intermediateCarrierOfDiscriminantSubgroup_iff H).mpr hH
    L.overlatticeStabilizer H →* Isometry hM.toIntegralLattice hM.toIntegralLattice where
  toFun g :=
    let hM := (L.isIntegral_intermediateCarrierOfDiscriminantSubgroup_iff H).mpr hH
    ((g : Isometry L L).toIntegralLatticeIsometry hM).trans <| Isometry.ofEq <|
      IntegralLattice.ext
        (by
          rw [IntermediateCarrier.IsIntegral.toIntegralLattice_carrier,
            IntermediateCarrier.IsIntegral.toIntegralLattice_carrier,
            g.1.intermediateCarrierEquiv_intermediateCarrierOfDiscriminantSubgroup,
            map_discriminantGroupEquiv_of_mem g.2]) (by simp)
  map_one' := Isometry.ext fun x ↦ by simp
  map_mul' g₁ g₂ := Isometry.ext fun x ↦ by simp

/-- Definitional evaluation of `TauCeti.IntegralLattice.overlatticeLiftHom` on ambient vectors. -/
@[simp, grind =]
theorem overlatticeLiftHom_apply {H : AddSubgroup L.DiscriminantGroup}
    (hH : L.discriminantBilinearModule.IsIsotropic H) (g : L.overlatticeStabilizer H) (x : V) :
    L.overlatticeLiftHom hH g x = (g : Isometry L L) x := by simp [overlatticeLiftHom]

@[simp, grind =]
theorem overlatticeLiftHom_symm_apply {H : AddSubgroup L.DiscriminantGroup}
    (hH : L.discriminantBilinearModule.IsIsotropic H) (g : L.overlatticeStabilizer H) (x : V) :
    (L.overlatticeLiftHom hH g).symm x = (g : Isometry L L).symm x := by
  rw [← Isometry.inv_apply, ← map_inv, overlatticeLiftHom_apply, Subgroup.coe_inv,
    Isometry.inv_apply]

/-- Restriction from `overlatticeStabilizer H` to `O(M_H)` is injective. -/
theorem overlatticeLiftHom_injective {H : AddSubgroup L.DiscriminantGroup}
    (hH : L.discriminantBilinearModule.IsIsotropic H) :
    Function.Injective (L.overlatticeLiftHom hH) := fun _ _ h ↦
  Subtype.ext <| Isometry.ext fun x ↦ by
    simpa only [overlatticeLiftHom_apply] using congrArg (fun f ↦ f x) h

private theorem dualClassHom_dualCarrierEquiv {P : L.IntermediateCarrier}
    (hP : IntermediateCarrier.IsIntegral P) (g : Isometry L L)
    (f : Isometry hP.toIntegralLattice hP.toIntegralLattice) (hf : ∀ x, f x = g x)
    (y : hP.toIntegralLattice.dualCarrier) :
    hP.dualClassHom (f.dualCarrierEquiv y) = g.discriminantGroupEquiv (hP.dualClassHom y) := by
  rw [IntermediateCarrier.IsIntegral.dualClassHom_apply,
    IntermediateCarrier.IsIntegral.dualClassHom_apply, Isometry.discriminantGroupEquiv_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  rw [Isometry.coe_dualCarrierEquiv_apply, Isometry.coe_dualCarrierEquiv_apply]; exact hf (y : V)

/-- **Discriminant subquotient compatibility** (bilinear form): under
`discriminantBilinearOrthogonalQuotientIsometryOfSubgroup`, the discriminant automorphism induced
by `overlatticeLiftHom hH g` on `A_{M_H}` coincides with the subquotient action on `H⊥ / H`. -/
theorem discriminantBilinearOrthogonalQuotientIsometryOfSubgroup_overlatticeLiftHom
    {H : AddSubgroup L.DiscriminantGroup}
    (hH : L.discriminantBilinearModule.IsIsotropic H) (g : L.overlatticeStabilizer H) :
    ((L.overlatticeLiftHom hH g).discriminantBilinearIsometry).trans
        (L.discriminantBilinearOrthogonalQuotientIsometryOfSubgroup hH) =
      (L.discriminantBilinearOrthogonalQuotientIsometryOfSubgroup hH).trans
        ((g : Isometry L L).discriminantBilinearIsometry.orthogonalQuotientEquiv
          (L.map_discriminantBilinearIsometry_of_mem_overlatticeStabilizer g.2)) := by
  let hM := (L.isIntegral_intermediateCarrierOfDiscriminantSubgroup_iff H).mpr hH
  refine FiniteBilinearModule.Isometry.ext fun q ↦ ?_
  rw [FiniteBilinearModule.Isometry.trans_apply, FiniteBilinearModule.Isometry.trans_apply]
  induction q using Submodule.Quotient.induction_on with
  | _ y =>
    rw [Isometry.discriminantBilinearIsometry_mk,
      L.discriminantBilinearOrthogonalQuotientIsometryOfSubgroup_mk hH,
      L.discriminantBilinearOrthogonalQuotientIsometryOfSubgroup_mk hH]
    refine Eq.trans ?_ (FiniteBilinearModule.Isometry.orthogonalQuotientEquiv_orthogonalQuotientMk
      (g : Isometry L L).discriminantBilinearIsometry
      (L.map_discriminantBilinearIsometry_of_mem_overlatticeStabilizer g.2) _).symm
    exact congrArg (L.discriminantBilinearModule.orthogonalQuotientMk H) (Subtype.ext
      ((dualClassHom_dualCarrierEquiv L hM g.1 (L.overlatticeLiftHom hH g)
        (L.overlatticeLiftHom_apply hH g) y).trans (g.1.discriminantBilinearIsometry_apply _).symm))

/-- **Discriminant subquotient compatibility** (quadratic form): when `L` is even and `H` is
quadratic-isotropic, under `discriminantOrthogonalQuotientIsometryOfSubgroup` the discriminant
quadratic automorphism induced by `overlatticeLiftHom` intertwines with `H⊥ / H`. -/
theorem discriminantOrthogonalQuotientIsometryOfSubgroup_overlatticeLiftHom
    (hL : L.IsEven) {H : AddSubgroup L.DiscriminantGroup}
    (hH : (L.discriminantQuadraticModule hL).IsIsotropic H) (g : L.overlatticeStabilizer H) :
    let hM := (L.isEven_intermediateCarrierOfDiscriminantSubgroup_iff hL H).mpr hH
    (((L.overlatticeLiftHom hH.toFiniteBilinearModule g).discriminantQuadraticIsometry
          hM.isEven_toIntegralLattice).trans
        (L.discriminantOrthogonalQuotientIsometryOfSubgroup hL hH)) =
      (L.discriminantOrthogonalQuotientIsometryOfSubgroup hL hH).trans
        (((g : Isometry L L).discriminantQuadraticIsometry hL).orthogonalQuotientEquiv hH
          (L.map_discriminantQuadraticIsometry_of_mem_overlatticeStabilizer hL g.2)) := by
  let hM := (L.isEven_intermediateCarrierOfDiscriminantSubgroup_iff hL H).mpr hH
  refine DFunLike.ext _ _ fun q ↦ ?_
  rw [FiniteQuadraticModule.Isometry.trans_apply, FiniteQuadraticModule.Isometry.trans_apply]
  induction q using Submodule.Quotient.induction_on with
  | _ y =>
    rw [Isometry.discriminantQuadraticIsometry_mk,
      L.discriminantOrthogonalQuotientIsometryOfSubgroup_mk hL hH,
      L.discriminantOrthogonalQuotientIsometryOfSubgroup_mk hL hH]
    refine Eq.trans ?_ (FiniteQuadraticModule.Isometry.orthogonalQuotientEquiv_orthogonalQuotientMk
      ((g : Isometry L L).discriminantQuadraticIsometry hL) hH
      (L.map_discriminantQuadraticIsometry_of_mem_overlatticeStabilizer hL g.2) _).symm
    exact congrArg ((L.discriminantQuadraticModule hL).orthogonalQuotientMk H hH) (Subtype.ext
      ((dualClassHom_dualCarrierEquiv L hM.isIntegral g.1
        (L.overlatticeLiftHom hH.toFiniteBilinearModule g)
        (L.overlatticeLiftHom_apply hH.toFiniteBilinearModule g) y).trans
        (g.1.discriminantQuadraticIsometry_apply hL _).symm))

/-- **Homomorphic descent to `ofIsotropicSubgroup`**: for an even nondegenerate lattice `L` and
quadratic-isotropic `H ≤ A_L`, stabilizing self-isometries descend homomorphically to
`O(L.ofIsotropicSubgroup hL H hH)`. -/
noncomputable def evenOverlatticeLiftHom (hL : L.IsEven) {H : AddSubgroup L.DiscriminantGroup}
    (hH : (L.discriminantQuadraticModule hL).IsIsotropic H) :
    L.overlatticeStabilizer H →*
      Isometry (L.ofIsotropicSubgroup hL H hH) (L.ofIsotropicSubgroup hL H hH) where
  toFun g :=
    (g : Isometry L L).ofIsotropicSubgroups hL hL hH hH (map_discriminantGroupEquiv_of_mem g.2)
  map_one' := Isometry.ext fun x ↦ by
    rw [Isometry.ofIsotropicSubgroups_apply, Subgroup.coe_one, Isometry.one_apply,
      Isometry.one_apply]
  map_mul' g₁ g₂ := Isometry.ext fun x ↦ by
    rw [Isometry.ofIsotropicSubgroups_apply, Subgroup.coe_mul, Isometry.mul_apply,
      Isometry.mul_apply, Isometry.ofIsotropicSubgroups_apply, Isometry.ofIsotropicSubgroups_apply]

/-- Definitional evaluation of `TauCeti.IntegralLattice.evenOverlatticeLiftHom` on `V`. -/
@[simp, grind =]
theorem evenOverlatticeLiftHom_apply (hL : L.IsEven) {H : AddSubgroup L.DiscriminantGroup}
    (hH : (L.discriminantQuadraticModule hL).IsIsotropic H)
    (g : L.overlatticeStabilizer H) (x : V) :
    L.evenOverlatticeLiftHom hL hH g x = (g : Isometry L L) x :=
  (g : Isometry L L).ofIsotropicSubgroups_apply hL hL hH hH
    (map_discriminantGroupEquiv_of_mem g.2) x

/-- Restriction from `overlatticeStabilizer H` to `O(L.ofIsotropicSubgroup hL H hH)` is
injective. -/
theorem evenOverlatticeLiftHom_injective (hL : L.IsEven) {H : AddSubgroup L.DiscriminantGroup}
    (hH : (L.discriminantQuadraticModule hL).IsIsotropic H) :
    Function.Injective (L.evenOverlatticeLiftHom hL hH) := fun _ _ h ↦
  Subtype.ext <| Isometry.ext fun x ↦ by
    simpa only [evenOverlatticeLiftHom_apply] using congrArg (fun f ↦ f x) h

/-- Canonical quadratic isometry between the discriminant quadratic module of
`L.ofIsotropicSubgroup hL H hH` and `H⊥ / H`. -/
noncomputable def ofIsotropicSubgroupDiscriminantIsometry (hL : L.IsEven)
    {H : AddSubgroup L.DiscriminantGroup}
    (hH : (L.discriminantQuadraticModule hL).IsIsotropic H) :
    FiniteQuadraticModule.Isometry
      ((L.ofIsotropicSubgroup hL H hH).discriminantQuadraticModule
        (L.isEven_ofIsotropicSubgroup hL H hH))
      ((L.discriminantQuadraticModule hL).orthogonalQuotient H hH) :=
  let hEq : L.ofIsotropicSubgroup hL H hH =
      ((L.isEven_intermediateCarrierOfDiscriminantSubgroup_iff hL H).mpr
        hH).isIntegral.toIntegralLattice :=
    (L.ofIsotropicSubgroup_eq_toIntegralLattice hL ⟨H, hH⟩).trans <| by
      congr 2; exact L.evenIntermediateCarrierOrderIsoIsotropicSubgroup_symm_apply_coe hL ⟨H, hH⟩
  ((Isometry.ofEq hEq).discriminantQuadraticIsometry
      (L.isEven_ofIsotropicSubgroup hL H hH)).trans
    (L.discriminantOrthogonalQuotientIsometryOfSubgroup hL hH)

/-- Subquotient intertwining directly on `L.ofIsotropicSubgroup hL H hH` via
`evenOverlatticeLiftHom`. -/
theorem ofIsotropicSubgroupDiscriminantIsometry_evenOverlatticeLiftHom
    (hL : L.IsEven) {H : AddSubgroup L.DiscriminantGroup}
    (hH : (L.discriminantQuadraticModule hL).IsIsotropic H) (g : L.overlatticeStabilizer H) :
    (((L.evenOverlatticeLiftHom hL hH g).discriminantQuadraticIsometry
          (L.isEven_ofIsotropicSubgroup hL H hH)).trans
        (L.ofIsotropicSubgroupDiscriminantIsometry hL hH)) =
      (L.ofIsotropicSubgroupDiscriminantIsometry hL hH).trans
        (((g : Isometry L L).discriminantQuadraticIsometry hL).orthogonalQuotientEquiv hH
          (L.map_discriminantQuadraticIsometry_of_mem_overlatticeStabilizer hL g.2)) := by
  let hM := (L.isEven_intermediateCarrierOfDiscriminantSubgroup_iff hL H).mpr hH
  let hEq : L.ofIsotropicSubgroup hL H hH = hM.isIntegral.toIntegralLattice :=
    (L.ofIsotropicSubgroup_eq_toIntegralLattice hL ⟨H, hH⟩).trans <| by
      congr 2; exact L.evenIntermediateCarrierOrderIsoIsotropicSubgroup_symm_apply_coe hL ⟨H, hH⟩
  have hcomm : (L.evenOverlatticeLiftHom hL hH g).trans (Isometry.ofEq hEq) =
      (Isometry.ofEq hEq).trans (L.overlatticeLiftHom hH.toFiniteBilinearModule g) :=
    Isometry.ext fun x ↦ by
      rw [Isometry.trans_apply, Isometry.trans_apply, Isometry.ofEq_apply, Isometry.ofEq_apply]
      exact (L.evenOverlatticeLiftHom_apply hL hH g x).trans
        (L.overlatticeLiftHom_apply hH.toFiniteBilinearModule g x).symm
  have hq (q' : (L.ofIsotropicSubgroup hL H hH).DiscriminantGroup) :
      (Isometry.ofEq hEq).discriminantGroupEquiv
          ((L.evenOverlatticeLiftHom hL hH g).discriminantGroupEquiv q') =
        (L.overlatticeLiftHom hH.toFiniteBilinearModule g).discriminantGroupEquiv
          ((Isometry.ofEq hEq).discriminantGroupEquiv q') := by
    have hc := LinearEquiv.congr_fun (congrArg Isometry.discriminantGroupEquiv hcomm) q'
    rwa [Isometry.discriminantGroupEquiv_trans, Isometry.discriminantGroupEquiv_trans,
      LinearEquiv.trans_apply, LinearEquiv.trans_apply] at hc
  refine DFunLike.ext _ _ fun q ↦ ?_
  rw [FiniteQuadraticModule.Isometry.trans_apply, FiniteQuadraticModule.Isometry.trans_apply,
    ofIsotropicSubgroupDiscriminantIsometry, FiniteQuadraticModule.Isometry.trans_apply,
    FiniteQuadraticModule.Isometry.trans_apply]
  have hstep := DFunLike.congr_fun
    (L.discriminantOrthogonalQuotientIsometryOfSubgroup_overlatticeLiftHom hL hH g)
    ((Isometry.ofEq hEq).discriminantQuadraticIsometry (L.isEven_ofIsotropicSubgroup hL H hH) q)
  rw [FiniteQuadraticModule.Isometry.trans_apply,
    FiniteQuadraticModule.Isometry.trans_apply] at hstep
  refine Eq.trans (congrArg _ ?_) hstep
  exact (Isometry.discriminantQuadraticIsometry_apply _ _ _).trans <|
    (congrArg _ (Isometry.discriminantQuadraticIsometry_apply _ _ _)).trans <|
    (hq q).trans <|
    (congrArg _ (Isometry.discriminantQuadraticIsometry_apply _ _ _).symm).trans
    (Isometry.discriminantQuadraticIsometry_apply _ _ _).symm

end Nondegenerate

end OverlatticeStabilizer

/-! ## Nontrivial witnesses for stabilizer descent -/

section Witnesses

private theorem orthogonalSumComm_discriminantGroupEquiv_symm_apply
    {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (L : IntegralLattice V) (M : IntegralLattice W)
    (a : L.DiscriminantGroup) (b : M.DiscriminantGroup) :
    (Isometry.orthogonalSumComm L M).discriminantGroupEquiv
        ((L.discriminantGroupOrthogonalSumEquiv M).symm (a, b)) =
      (M.discriminantGroupOrthogonalSumEquiv L).symm (b, a) := by
  induction a using Submodule.Quotient.induction_on with
  | _ x =>
    induction b using Submodule.Quotient.induction_on with
    | _ y =>
      apply (M.discriminantGroupOrthogonalSumEquiv L).injective
      rw [LinearEquiv.apply_symm_apply]
      have hxy : (L.discriminantGroupOrthogonalSumEquiv M).symm
          (Submodule.Quotient.mk x, Submodule.Quotient.mk y) =
        Submodule.Quotient.mk ((L.orthogonalSumDualCarrierEquiv M).symm (x, y)) :=
        (L.discriminantGroupOrthogonalSumEquiv M).injective (by simp)
      rw [hxy, Isometry.discriminantGroupEquiv_mk, discriminantGroupOrthogonalSumEquiv_mk]
      apply Prod.ext <;> apply congrArg Submodule.Quotient.mk <;> apply Subtype.ext <;> simp

private theorem rankOneClass_two_ne_zero : rankOneClass 2 ≠ 0 := fun h0 ↦ by
  have h := congrArg (rankOneDiscriminantEquiv 2) h0
  rw [rankOneDiscriminantEquiv_rankOneClass, map_zero] at h
  exact absurd h (by decide)

/-- The diagonal subgroup `⟨(1, 1)⟩ ≤ A_{⟨2⟩ ⊥ ⟨2⟩}` on `⟨2⟩ ⊥ ⟨2⟩`. -/
noncomputable def a1DiagSubgroup :
    AddSubgroup ((rankOne 2).orthogonalSum (rankOne 2)).DiscriminantGroup :=
  AddSubgroup.zmultiples
    (((rankOne 2).discriminantGroupOrthogonalSumEquiv (rankOne 2)).symm
      (rankOneClass 2, rankOneClass 2))

/-- The left-factor subgroup `⟨(1, 0)⟩ ≤ A_{⟨2⟩ ⊥ ⟨2⟩}` on `⟨2⟩ ⊥ ⟨2⟩`. -/
noncomputable def a1LeftSubgroup :
    AddSubgroup ((rankOne 2).orthogonalSum (rankOne 2)).DiscriminantGroup :=
  AddSubgroup.zmultiples
    (((rankOne 2).discriminantGroupOrthogonalSumEquiv (rankOne 2)).symm (rankOneClass 2, 0))

/-- Positive witness for `overlatticeStabilizer`: the nontrivial factor swap on `⟨2⟩ ⊥ ⟨2⟩`
stabilizes the diagonal discriminant subgroup `a1DiagSubgroup`. -/
theorem orthogonalSumComm_mem_overlatticeStabilizer_a1Diag :
    Isometry.orthogonalSumComm (rankOne 2) (rankOne 2) ∈
      ((rankOne 2).orthogonalSum (rankOne 2)).overlatticeStabilizer a1DiagSubgroup := by
  rw [mem_overlatticeStabilizer_iff, Isometry.discriminantGroupHom_apply, a1DiagSubgroup,
    AddMonoidHom.map_zmultiples]
  change AddSubgroup.zmultiples
      ((Isometry.orthogonalSumComm (rankOne 2) (rankOne 2)).discriminantGroupEquiv _) = _
  rw [orthogonalSumComm_discriminantGroupEquiv_symm_apply]

/-- Negative witness for `overlatticeStabilizer`: the factor swap on `⟨2⟩ ⊥ ⟨2⟩` does not
stabilize the first-factor discriminant subgroup `a1LeftSubgroup`. -/
theorem orthogonalSumComm_notMem_overlatticeStabilizer_a1Left :
    Isometry.orthogonalSumComm (rankOne 2) (rankOne 2) ∉
      ((rankOne 2).orthogonalSum (rankOne 2)).overlatticeStabilizer a1LeftSubgroup := by
  intro hmem
  rw [mem_overlatticeStabilizer_iff, Isometry.discriminantGroupHom_apply, a1LeftSubgroup] at hmem
  let c := ((rankOne 2).discriminantGroupOrthogonalSumEquiv (rankOne 2)).symm (rankOneClass 2, 0)
  have hc : (Isometry.orthogonalSumComm (rankOne 2) (rankOne 2)).discriminantGroupEquiv c ∈
      AddSubgroup.zmultiples c :=
    hmem ▸ AddSubgroup.mem_map_of_mem _ (AddSubgroup.mem_zmultiples c)
  rw [orthogonalSumComm_discriminantGroupEquiv_symm_apply] at hc
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hc
  have hprod := congrArg ((rankOne 2).discriminantGroupOrthogonalSumEquiv (rankOne 2)) hk
  rw [map_zsmul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hprod
  have h2 : k • (0 : (rankOne 2).DiscriminantGroup) = rankOneClass 2 := congrArg Prod.snd hprod
  rw [smul_zero] at h2
  exact rankOneClass_two_ne_zero h2.symm

end Witnesses

end TauCeti.IntegralLattice
