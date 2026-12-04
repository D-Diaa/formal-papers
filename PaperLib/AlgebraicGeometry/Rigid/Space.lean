module

public import PaperLib.AlgebraicGeometry.Rigid.LocallyRinged
public import PaperLib.AlgebraicGeometry.Rigid.StrongAffinoid

/-!
# Affinoid Spaces, Classical Rigid Analytic Spaces, and the Strict Space Hierarchy

Assembles the Bosch–Güntzer–Remmert classical rigid analytic spaces over a complete nontrivially
normed ultrametric field $K$ inside the category `LocallyGRingedSpace K`:

1. For every affinoid $K$-algebra $A$, the spectrum $\mathrm{Sp}(A)$ equipped with the strong
   rational-affinoid $G$-topology $\mathcal{T}_{\mathrm{Sp}(A)}^{\mathrm{str}}$ and strong
   structure sheaf $\mathcal{O}_{\mathrm{Sp}(A)}^{\mathrm{str}}$ forms a $G$-ringed space
   `affinoidGRingedSpace K A` whose stalks are canonically $K$-algebra isomorphic to the
   rational-site stalks `RationalSubdomain.stalk x`, hence local rings with residue field
   $A / \mathfrak{m}_x$, defining the affinoid locally $G$-ringed space `affinoidSpace K A`.
2. Defines `IsAffinoidSpace` and `IsRigidAnalyticSpace` as isomorphism-invariant predicates on
   `LocallyGRingedSpace K`.
3. Constructs the contravariant affinoid spectrum functor `affinoidSpaceMap`, proves full
   faithfulness `affinoidSpaceHomEquiv : (affinoidSpace K B ⟶ affinoidSpace K A) ≃ (A →ₐ[K] B)`
   retaining nilpotent elements, and identifies rational open subspaces
   `(affinoidSpace K A).restrict (StrongAdmissibleOpen.toStrong U) ≅ affinoidSpace K U.sections`.
4. Proves the strict three-level hierarchy $\mathrm{Affinoid}_K \subsetneq \mathrm{Rigid}_K
   \subsetneq \mathrm{LGRS}_K$ via the open unit disc `openUnitDiscSpace K` (nonempty rigid
   analytic space that is not affinoid) and the one-point $K(t)$-space `ratFuncPointSpace K`
   (locally $G$-ringed space that is not rigid analytic).

## Main declarations

* `TauCeti.affinoidGRingedSpace`, `TauCeti.affinoidGRingedSpaceStalkAlgEquiv`,
  `TauCeti.instIsLocalRingAffinoidGRingedSpaceStalk`, `TauCeti.affinoidSpace`,
  `TauCeti.affinoidSpaceGlobalSectionsAlgEquiv`, `TauCeti.affinoidSpaceStalkAlgEquiv`,
  `TauCeti.comap_maximalIdeal_affinoidSpace_toStalk`,
  `TauCeti.affinoidSpaceStalkResidueFieldAlgEquiv`
* `TauCeti.IsAffinoidSpace`, `TauCeti.isAffinoidSpace_affinoidSpace`,
  `TauCeti.IsAffinoidSpace.of_iso`, `TauCeti.isAffinoidSpace_iff_of_iso`,
  `TauCeti.IsRigidAnalyticSpace`, `TauCeti.IsRigidAnalyticSpace.of_isAffinoidSpace`,
  `TauCeti.isRigidAnalyticSpace_affinoidSpace`, `TauCeti.IsRigidAnalyticSpace.of_iso`,
  `TauCeti.isRigidAnalyticSpace_iff_of_iso`
* `TauCeti.affinoidSpaceMap`, `TauCeti.affinoidSpaceGlobalHom`, `TauCeti.affinoidSpaceHomEquiv`,
  `TauCeti.affinoidSpaceMap_id`, `TauCeti.affinoidSpaceMap_comp`,
  `TauCeti.affinoidSpaceMap_bijective`, `TauCeti.affinoidSpaceRestrictIso`,
  `TauCeti.isAffinoidSpace_restrict_toStrong`
* `TauCeti.openUnitDiscSpace`, `TauCeti.nonempty_openUnitDiscSpace`,
  `TauCeti.isRigidAnalyticSpace_openUnitDiscSpace`,
  `TauCeti.not_isAffinoidSpace_openUnitDiscSpace`, `TauCeti.ratFuncPointSpace`,
  `TauCeti.not_isRigidAnalyticSpace_ratFuncPointSpace`,
  `TauCeti.exists_isRigidAnalyticSpace_not_isAffinoidSpace`,
  `TauCeti.exists_not_isRigidAnalyticSpace`
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite _root_.MvPowerSeries

namespace TauCeti

universe u

/-! ### Section 1: Affinoid G-Ringed and Locally G-Ringed Spaces -/

section AffinoidSpace
variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (A : Type u) [CommRing A] [Algebra K A] [hA : Fact (IsAffinoidAlgebra K A)]

/-- The affinoid $G$-ringed space $\mathbf{Sp}(A)$ associated to an affinoid $K$-algebra $A$,
equipped with the strong rational-affinoid $G$-topology and the strong structure sheaf. -/
noncomputable abbrev affinoidGRingedSpace : GRingedSpace.{u, u} K where
  carrier := MaximalSpectrum A
  Opens := StrongAdmissibleOpen K A
  opensEmbedding := StrongAdmissibleOpen.setEmbedding
  gTopology := RationalSubdomain.strongGTopology
  saturated := RationalSubdomain.saturated_strongGTopology
  sheaf := RationalSubdomain.strongStructureSheaf

variable {K A}

private noncomputable def affinoidGRingedSpaceStalkIso (x : MaximalSpectrum A) :
    RationalSubdomain.stalk (K := K) x ≅ (affinoidGRingedSpace K A).stalk x :=
  let isoRes : RationalSubdomain.ringPresheaf (K := K) (A := A) ≅
      (RationalSubdomain.strongToRationalId (K := K) (A := A)).comapFunctor.op ⋙
        RationalSubdomain.strongRingPresheaf (K := K) (A := A) :=
    (Functor.isoWhiskerRight (RationalSubdomain.strongStructureSheafRestrictIso (K := K) (A := A))
      (forget₂ (CommAlgCat.{u} K) CommRingCat.{u})).symm
  (((RationalSubdomain.rationalGTopology (K := K) (A := A)).point x).presheafFiber.mapIso isoRes)
    ≪≫ RationalSubdomain.slightlyFiner_strongGTopology.stalkIso
      (P := RationalSubdomain.strongRingPresheaf (K := K) (A := A))
      RationalSubdomain.strongToRationalId_apply x

private lemma affinoidGRingedSpaceStalkIso_hom_germ (x : MaximalSpectrum A)
    (U : RationalSubdomain K A) (hx : x ∈ U)
    (s : (affinoidGRingedSpace K A).sheaf.obj.obj (op (StrongAdmissibleOpen.toStrong U))) :
    (affinoidGRingedSpaceStalkIso (K := K) x).hom
        (RationalSubdomain.germ x U hx
          (RationalSubdomain.strongStructureSheafToStrongAlgEquiv U s)) =
      (affinoidGRingedSpace K A).germ (StrongAdmissibleOpen.toStrong U) x
        (by rw [StrongAdmissibleOpen.setEmbedding_apply, StrongAdmissibleOpen.coe_toStrong]
            exact hx) s := by
  let f := RationalSubdomain.strongToRationalId (K := K) (A := A)
  let Gr := RationalSubdomain.rationalGTopology (K := K) (A := A)
  let Gs := RationalSubdomain.strongGTopology (K := K) (A := A)
  let Pr := RationalSubdomain.ringPresheaf (K := K) (A := A)
  let Ps := RationalSubdomain.strongRingPresheaf (K := K) (A := A)
  let isoRes : Pr ≅ f.comapFunctor.op ⋙ Ps :=
    (Functor.isoWhiskerRight (RationalSubdomain.strongStructureSheafRestrictIso (K := K) (A := A))
      (forget₂ (CommAlgCat.{u} K) CommRingCat.{u})).symm
  let pU := Gr.pointElement x (by rw [RationalSubdomain.setEmbedding_apply]; exact hx)
  let hU := RationalSubdomain.comapFunctor_strongToRationalId_obj (K := K) (A := A) U
  have hx' : x ∈ StrongAdmissibleOpen.setEmbedding (f.comapFunctor.obj U) := by
    simpa only [f, GTopology.ContinuousMap.comapFunctor_obj, GTopology.ContinuousMap.coe_comap,
      Set.mem_preimage, RationalSubdomain.strongToRationalId_apply,
      RationalSubdomain.setEmbedding_apply] using SetLike.mem_coe.mpr hx
  have hcomp : (Gr.point x).toPresheafFiber U pU Pr ≫
        (affinoidGRingedSpaceStalkIso (K := K) x).hom =
      isoRes.hom.app (op U) ≫
        (Gs.point x).toPresheafFiber (f.comapFunctor.obj U) (Gs.pointElement x hx') Ps := by
    change _ ≫ ((Gr.point x).presheafFiber.map isoRes.hom ≫
      (RationalSubdomain.slightlyFiner_strongGTopology.stalkIso
        (P := Ps) RationalSubdomain.strongToRationalId_apply x).hom) = _
    rw [← Category.assoc, GrothendieckTopology.Point.toPresheafFiber_naturality, Category.assoc,
      RationalSubdomain.slightlyFiner_strongGTopology.toPresheafFiber_stalkIso_hom]
  have happ : (affinoidGRingedSpaceStalkIso (K := K) x).hom
        ((Gr.point x).toPresheafFiber U pU Pr
          (RationalSubdomain.strongStructureSheafToStrongAlgEquiv U s)) =
      (Gs.point x).toPresheafFiber (f.comapFunctor.obj U) (Gs.pointElement x hx') Ps
        ((isoRes.hom.app (op U))
          (RationalSubdomain.strongStructureSheafToStrongAlgEquiv U s)) :=
    ConcreteCategory.congr_hom hcomp (RationalSubdomain.strongStructureSheafToStrongAlgEquiv U s)
  have hcancel : (isoRes.hom.app (op U))
        (RationalSubdomain.strongStructureSheafToStrongAlgEquiv U s) =
      (affinoidGRingedSpace K A).sheaf.obj.map (eqToHom (congrArg op hU.symm)) s := by
    rw [RationalSubdomain.strongStructureSheafToStrongAlgEquiv_apply]
    change (RationalSubdomain.strongStructureSheafRestrictIso (K := K) (A := A)).inv.app (op U)
        ((RationalSubdomain.strongStructureSheafRestrictIso (K := K) (A := A)).hom.app (op U)
          ((affinoidGRingedSpace K A).sheaf.obj.map (eqToHom (congrArg op hU.symm)) s)) = _
    rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id_app, ConcreteCategory.id_apply]
  have hle : f.comapFunctor.obj U ≤ StrongAdmissibleOpen.toStrong U := le_of_eq hU
  have hmap : (affinoidGRingedSpace K A).sheaf.obj.map (eqToHom (congrArg op hU.symm)) =
      (affinoidGRingedSpace K A).sheaf.obj.map (homOfLE hle).op :=
    congrArg (affinoidGRingedSpace K A).sheaf.obj.map (Subsingleton.elim _ _)
  have hlhs : RationalSubdomain.germ x U hx
        (RationalSubdomain.strongStructureSheafToStrongAlgEquiv U s) =
      (Gr.point x).toPresheafFiber U pU Pr
        (RationalSubdomain.strongStructureSheafToStrongAlgEquiv U s) :=
    RingHom.congr_fun (RationalSubdomain.germ_def x U hx) _
  have hrhs : (affinoidGRingedSpace K A).germ (f.comapFunctor.obj U) x hx'
        ((isoRes.hom.app (op U)) (RationalSubdomain.strongStructureSheafToStrongAlgEquiv U s)) =
      (Gs.point x).toPresheafFiber (f.comapFunctor.obj U) (Gs.pointElement x hx') Ps
        ((isoRes.hom.app (op U)) (RationalSubdomain.strongStructureSheafToStrongAlgEquiv U s)) :=
    RingHom.congr_fun ((affinoidGRingedSpace K A).germ_def _ x hx') _
  rw [hlhs, happ, ← hrhs, hcancel, hmap]
  exact (affinoidGRingedSpace K A).germ_res hle x hx' s

private lemma strongStructureSheafToStrongAlgEquiv_map_toStrong_top
    (s : (affinoidGRingedSpace K A).sheaf.obj.obj (op ⊤)) :
    RationalSubdomain.strongStructureSheafToStrongAlgEquiv (⊤ : RationalSubdomain K A)
        ((affinoidGRingedSpace K A).sheaf.obj.map
          (eqToHom StrongAdmissibleOpen.toStrong_top).op s) =
      (⊤ : RationalSubdomain K A).toAffinoidSubdomain.toSections
        (RationalSubdomain.strongGlobalSectionsAlgEquiv s) := by
  apply RationalSubdomain.globalSectionsAlgEquiv.injective
  rw [RationalSubdomain.globalSectionsAlgEquiv_toSections,
    RationalSubdomain.strongGlobalSectionsAlgEquiv_apply]

private lemma affinoidGRingedSpaceStalkIso_hom_toStalk (x : MaximalSpectrum A)
    (s : (affinoidGRingedSpace K A).sheaf.obj.obj (op ⊤)) :
    (affinoidGRingedSpaceStalkIso (K := K) x).hom
        (RationalSubdomain.toStalk x (RationalSubdomain.strongGlobalSectionsAlgEquiv s)) =
      (affinoidGRingedSpace K A).toStalk x s := by
  rw [RationalSubdomain.toStalk_def, AlgHom.comp_apply,
    ← strongStructureSheafToStrongAlgEquiv_map_toStrong_top s,
    affinoidGRingedSpaceStalkIso_hom_germ]
  have hle : StrongAdmissibleOpen.toStrong (⊤ : RationalSubdomain K A) ≤ ⊤ :=
    le_of_eq StrongAdmissibleOpen.toStrong_top
  have hmap : (affinoidGRingedSpace K A).sheaf.obj.map
      (eqToHom StrongAdmissibleOpen.toStrong_top).op =
      (affinoidGRingedSpace K A).sheaf.obj.map (homOfLE hle).op :=
    congrArg (affinoidGRingedSpace K A).sheaf.obj.map (Subsingleton.elim _ _)
  rw [hmap, GRingedSpace.germ_res, GRingedSpace.toStalk_def]

/-- Canonical $K$-algebra isomorphism identifying the rational-site stalk
`RationalSubdomain.stalk x` with the strong $G$-ringed space stalk
`(affinoidGRingedSpace K A).stalk x`. -/
noncomputable def affinoidGRingedSpaceStalkAlgEquiv (x : MaximalSpectrum A) :
    RationalSubdomain.stalk (K := K) x ≃ₐ[K] (affinoidGRingedSpace K A).stalk x :=
  { (affinoidGRingedSpaceStalkIso (K := K) x).commRingCatIsoToRingEquiv with
    commutes' := fun c ↦ by
      rw [← (RationalSubdomain.toStalk (K := K) x).commutes c,
        ← ((affinoidGRingedSpace K A).toStalk x).commutes c,
        ← (RationalSubdomain.strongGlobalSectionsAlgEquiv (K := K) (A := A)).commutes c]
      exact affinoidGRingedSpaceStalkIso_hom_toStalk x _ }

/-- Action of `affinoidGRingedSpaceStalkAlgEquiv x` on a rational-site germ over `U`. -/
@[simp, grind =] theorem affinoidGRingedSpaceStalkAlgEquiv_germ (x : MaximalSpectrum A)
    (U : RationalSubdomain K A) (hx : x ∈ U) (t : U.toAffinoidSubdomain.sections) :
    affinoidGRingedSpaceStalkAlgEquiv (K := K) x (RationalSubdomain.germ x U hx t) =
      (affinoidGRingedSpace K A).germ (StrongAdmissibleOpen.toStrong U) x
        (by rw [StrongAdmissibleOpen.setEmbedding_apply, StrongAdmissibleOpen.coe_toStrong]
            exact hx)
        ((RationalSubdomain.strongStructureSheafToStrongAlgEquiv U).symm t) := by
  have h := affinoidGRingedSpaceStalkIso_hom_germ x U hx
    ((RationalSubdomain.strongStructureSheafToStrongAlgEquiv U).symm t)
  rwa [AlgEquiv.apply_symm_apply] at h

/-- Compatibility of `affinoidGRingedSpaceStalkAlgEquiv x` with global germs from `A`. -/
@[simp, grind =] theorem affinoidGRingedSpaceStalkAlgEquiv_toStalk (x : MaximalSpectrum A) (a : A) :
    affinoidGRingedSpaceStalkAlgEquiv (K := K) x (RationalSubdomain.toStalk x a) =
      (affinoidGRingedSpace K A).toStalk x
        ((RationalSubdomain.strongGlobalSectionsAlgEquiv (K := K) (A := A)).symm a) := by
  have h := affinoidGRingedSpaceStalkIso_hom_toStalk x
    ((RationalSubdomain.strongGlobalSectionsAlgEquiv (K := K) (A := A)).symm a)
  rwa [AlgEquiv.apply_symm_apply] at h

/-- Inverse action of `affinoidGRingedSpaceStalkAlgEquiv x` on a strong-sheaf germ over `U`. -/
@[simp, grind =] theorem affinoidGRingedSpaceStalkAlgEquiv_symm_germ (x : MaximalSpectrum A)
    (U : RationalSubdomain K A) (hx : x ∈ U)
    (s : (affinoidGRingedSpace K A).sheaf.obj.obj (op (StrongAdmissibleOpen.toStrong U))) :
    (affinoidGRingedSpaceStalkAlgEquiv (K := K) x).symm
        ((affinoidGRingedSpace K A).germ (StrongAdmissibleOpen.toStrong U) x
          (by rw [StrongAdmissibleOpen.setEmbedding_apply, StrongAdmissibleOpen.coe_toStrong]
              exact hx) s) =
      RationalSubdomain.germ x U hx
        (RationalSubdomain.strongStructureSheafToStrongAlgEquiv U s) :=
  (affinoidGRingedSpaceStalkAlgEquiv (K := K) x).injective <| by
    rw [AlgEquiv.apply_symm_apply, affinoidGRingedSpaceStalkAlgEquiv_germ,
      AlgEquiv.symm_apply_apply]

/-- Inverse action of `affinoidGRingedSpaceStalkAlgEquiv x` on a global-section germ. -/
@[simp, grind =] theorem affinoidGRingedSpaceStalkAlgEquiv_symm_toStalk (x : MaximalSpectrum A)
    (s : (affinoidGRingedSpace K A).sheaf.obj.obj (op ⊤)) :
    (affinoidGRingedSpaceStalkAlgEquiv (K := K) x).symm ((affinoidGRingedSpace K A).toStalk x s) =
      RationalSubdomain.toStalk x (RationalSubdomain.strongGlobalSectionsAlgEquiv s) :=
  (affinoidGRingedSpaceStalkAlgEquiv (K := K) x).injective <| by
    rw [AlgEquiv.apply_symm_apply, affinoidGRingedSpaceStalkAlgEquiv_toStalk,
      AlgEquiv.symm_apply_apply]

/-- Every stalk of the affinoid $G$-ringed space `affinoidGRingedSpace K A` is a local ring. -/
instance instIsLocalRingAffinoidGRingedSpaceStalk (x : MaximalSpectrum A) :
    IsLocalRing ((affinoidGRingedSpace K A).stalk x) :=
  (affinoidGRingedSpaceStalkAlgEquiv (K := K) x).toRingEquiv.isLocalRing

variable (K A)

/-- The affinoid locally $G$-ringed space $\mathbf{Sp}(A)$ associated to an affinoid $K$-algebra
$A$. -/
noncomputable abbrev affinoidSpace : LocallyGRingedSpace.{u, u} K where
  toGRingedSpace := affinoidGRingedSpace K A
  isLocalRing x := (affinoidGRingedSpaceStalkAlgEquiv (K := K) x).toRingEquiv.isLocalRing

/-- Canonical $K$-algebra isomorphism $\Gamma(\mathbf{Sp}(A), \mathcal{O}^{\mathrm{str}})
\simeq_K A$. -/
noncomputable def affinoidSpaceGlobalSectionsAlgEquiv :
    ((affinoidSpace K A).toGRingedSpace.sheaf.obj.obj (op ⊤) : Type u) ≃ₐ[K] A :=
  RationalSubdomain.strongGlobalSectionsAlgEquiv

/-- Definitional unfolding of `affinoidSpaceGlobalSectionsAlgEquiv K A` via
`RationalSubdomain.strongGlobalSectionsAlgEquiv`. -/
theorem affinoidSpaceGlobalSectionsAlgEquiv_def :
    affinoidSpaceGlobalSectionsAlgEquiv K A = RationalSubdomain.strongGlobalSectionsAlgEquiv :=
  (rfl)

/-- Forward evaluation of `affinoidSpaceGlobalSectionsAlgEquiv K A` agrees with
`RationalSubdomain.strongGlobalSectionsAlgEquiv`. -/
@[simp, grind =] theorem affinoidSpaceGlobalSectionsAlgEquiv_apply
    (s : (affinoidSpace K A).toGRingedSpace.sheaf.obj.obj (op ⊤)) :
    affinoidSpaceGlobalSectionsAlgEquiv K A s =
      RationalSubdomain.strongGlobalSectionsAlgEquiv s := (rfl)

/-- Inverse evaluation of `affinoidSpaceGlobalSectionsAlgEquiv K A` agrees with
`(RationalSubdomain.strongGlobalSectionsAlgEquiv).symm`. -/
@[simp, grind =] theorem affinoidSpaceGlobalSectionsAlgEquiv_symm_apply (a : A) :
    (affinoidSpaceGlobalSectionsAlgEquiv K A).symm a =
      (RationalSubdomain.strongGlobalSectionsAlgEquiv (K := K) (A := A)).symm a := (rfl)

variable {K A}

/-- Canonical $K$-algebra isomorphism identifying the rational-site stalk
`RationalSubdomain.stalk x` with the stalk of `affinoidSpace K A` at `x`. -/
noncomputable def affinoidSpaceStalkAlgEquiv (x : MaximalSpectrum A) :
    RationalSubdomain.stalk (K := K) x ≃ₐ[K] (affinoidSpace K A).toGRingedSpace.stalk x :=
  affinoidGRingedSpaceStalkAlgEquiv x

/-- Definitional unfolding of `affinoidSpaceStalkAlgEquiv x` via
`affinoidGRingedSpaceStalkAlgEquiv x`. -/
theorem affinoidSpaceStalkAlgEquiv_def (x : MaximalSpectrum A) :
    affinoidSpaceStalkAlgEquiv (K := K) x = affinoidGRingedSpaceStalkAlgEquiv x := (rfl)

/-- Action of `affinoidSpaceStalkAlgEquiv x` on a rational-site germ over `U`. -/
@[simp, grind =] theorem affinoidSpaceStalkAlgEquiv_germ (x : MaximalSpectrum A)
    (U : RationalSubdomain K A) (hx : x ∈ U) (t : U.toAffinoidSubdomain.sections) :
    affinoidSpaceStalkAlgEquiv (K := K) x (RationalSubdomain.germ x U hx t) =
      (affinoidSpace K A).toGRingedSpace.germ (StrongAdmissibleOpen.toStrong U) x
        (by rw [StrongAdmissibleOpen.setEmbedding_apply, StrongAdmissibleOpen.coe_toStrong]
            exact hx)
        ((RationalSubdomain.strongStructureSheafToStrongAlgEquiv U).symm t) :=
  affinoidGRingedSpaceStalkAlgEquiv_germ x U hx t

/-- Compatibility of `affinoidSpaceStalkAlgEquiv x` with global germs from `A`. -/
@[simp, grind =] theorem affinoidSpaceStalkAlgEquiv_toStalk (x : MaximalSpectrum A) (a : A) :
    affinoidSpaceStalkAlgEquiv (K := K) x (RationalSubdomain.toStalk x a) =
      (affinoidSpace K A).toGRingedSpace.toStalk x
        ((RationalSubdomain.strongGlobalSectionsAlgEquiv (K := K) (A := A)).symm a) :=
  affinoidGRingedSpaceStalkAlgEquiv_toStalk x a

/-- Inverse action of `affinoidSpaceStalkAlgEquiv x` on a strong-sheaf germ over `U`. -/
@[simp, grind =] theorem affinoidSpaceStalkAlgEquiv_symm_germ (x : MaximalSpectrum A)
    (U : RationalSubdomain K A) (hx : x ∈ U)
    (s : (affinoidSpace K A).toGRingedSpace.sheaf.obj.obj (op (StrongAdmissibleOpen.toStrong U))) :
    (affinoidSpaceStalkAlgEquiv (K := K) x).symm
        ((affinoidSpace K A).toGRingedSpace.germ (StrongAdmissibleOpen.toStrong U) x
          (by rw [StrongAdmissibleOpen.setEmbedding_apply, StrongAdmissibleOpen.coe_toStrong]
              exact hx) s) =
      RationalSubdomain.germ x U hx
        (RationalSubdomain.strongStructureSheafToStrongAlgEquiv U s) :=
  affinoidGRingedSpaceStalkAlgEquiv_symm_germ x U hx s

/-- Inverse action of `affinoidSpaceStalkAlgEquiv x` on a global-section germ. -/
@[simp, grind =] theorem affinoidSpaceStalkAlgEquiv_symm_toStalk (x : MaximalSpectrum A)
    (s : (affinoidSpace K A).toGRingedSpace.sheaf.obj.obj (op ⊤)) :
    (affinoidSpaceStalkAlgEquiv (K := K) x).symm ((affinoidSpace K A).toGRingedSpace.toStalk x s) =
      RationalSubdomain.toStalk x (RationalSubdomain.strongGlobalSectionsAlgEquiv s) :=
  affinoidGRingedSpaceStalkAlgEquiv_symm_toStalk x s

private lemma mem_maximalIdeal_affinoidSpace_stalk_iff (x : MaximalSpectrum A)
    (z : (affinoidSpace K A).toGRingedSpace.stalk x) :
    z ∈ IsLocalRing.maximalIdeal ((affinoidSpace K A).toGRingedSpace.stalk x) ↔
      (affinoidSpaceStalkAlgEquiv (K := K) x).symm z ∈
        IsLocalRing.maximalIdeal (RationalSubdomain.stalk (K := K) x) := by
  rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    mem_nonunits_iff, not_iff_not]
  exact ⟨fun hu ↦ hu.map (affinoidSpaceStalkAlgEquiv (K := K) x).symm, fun hu ↦ by
    simpa only [AlgEquiv.apply_symm_apply] using hu.map (affinoidSpaceStalkAlgEquiv (K := K) x)⟩

/-- Pulling back the maximal ideal of the stalk of `affinoidSpace K A` at `x` along the global
germ map $A \to \mathcal{O}_{\mathbf{Sp}(A), x}^{\mathrm{str}}$ recovers $x$'s maximal ideal. -/
@[simp] theorem comap_maximalIdeal_affinoidSpace_toStalk (x : MaximalSpectrum A) :
    (IsLocalRing.maximalIdeal ((affinoidSpace K A).toGRingedSpace.stalk x)).comap
        (((affinoidSpace K A).toGRingedSpace.toStalk x).comp
          (affinoidSpaceGlobalSectionsAlgEquiv K A).symm.toAlgHom) = x.asIdeal := by
  ext a; rw [Ideal.mem_comap]
  change (affinoidSpace K A).toGRingedSpace.toStalk x
      ((affinoidSpaceGlobalSectionsAlgEquiv K A).symm a) ∈
      IsLocalRing.maximalIdeal ((affinoidSpace K A).toGRingedSpace.stalk x) ↔ a ∈ x.asIdeal
  rw [mem_maximalIdeal_affinoidSpace_stalk_iff, affinoidSpaceStalkAlgEquiv_symm_toStalk,
    affinoidSpaceGlobalSectionsAlgEquiv_symm_apply, AlgEquiv.apply_symm_apply,
    ← RationalSubdomain.comap_maximalIdeal_toStalk (K := K) x, Ideal.mem_comap]

/-- Canonical $K$-algebra isomorphism between the residue field of the stalk of
`affinoidSpace K A` at `x` and $A / \mathfrak{m}_x$. -/
noncomputable def affinoidSpaceStalkResidueFieldAlgEquiv (x : MaximalSpectrum A) :
    IsLocalRing.ResidueField ((affinoidSpace K A).toGRingedSpace.stalk x) ≃ₐ[K]
      (A ⧸ x.asIdeal) :=
  let eqv := affinoidSpaceStalkAlgEquiv (K := K) x
  have hle₁ : IsLocalRing.maximalIdeal ((affinoidSpace K A).toGRingedSpace.stalk x) ≤
      (IsLocalRing.maximalIdeal (RationalSubdomain.stalk (K := K) x)).comap eqv.symm.toAlgHom :=
    fun z hz ↦ (mem_maximalIdeal_affinoidSpace_stalk_iff x z).mp hz
  have hle₂ : IsLocalRing.maximalIdeal (RationalSubdomain.stalk (K := K) x) ≤
      (IsLocalRing.maximalIdeal ((affinoidSpace K A).toGRingedSpace.stalk x)).comap eqv.toAlgHom :=
    fun z hz ↦ (mem_maximalIdeal_affinoidSpace_stalk_iff x (eqv z)).mpr (by simpa [eqv] using hz)
  (AlgEquiv.ofAlgHom (Ideal.quotientMapₐ _ eqv.symm.toAlgHom hle₁)
    (Ideal.quotientMapₐ _ eqv.toAlgHom hle₂)
    (Ideal.Quotient.algHom_ext K <| AlgHom.ext fun z ↦
      congrArg (Ideal.Quotient.mk _) (eqv.symm_apply_apply z))
    (Ideal.Quotient.algHom_ext K <| AlgHom.ext fun z ↦
      congrArg (Ideal.Quotient.mk _) (eqv.apply_symm_apply z))).trans
    (RationalSubdomain.stalkResidueFieldAlgEquiv x)

/-- Evaluating `affinoidSpaceStalkResidueFieldAlgEquiv x` on the residue of a stalk element `z`
recovers `RationalSubdomain.stalkResidue x` on its image in `RationalSubdomain.stalk x`. -/
@[simp] theorem affinoidSpaceStalkResidueFieldAlgEquiv_residue (x : MaximalSpectrum A)
    (z : (affinoidSpace K A).toGRingedSpace.stalk x) :
    affinoidSpaceStalkResidueFieldAlgEquiv (K := K) x
        (IsLocalRing.residue ((affinoidSpace K A).toGRingedSpace.stalk x) z) =
      RationalSubdomain.stalkResidue x ((affinoidSpaceStalkAlgEquiv (K := K) x).symm z) :=
  RationalSubdomain.stalkResidueFieldAlgEquiv_residue x _

/-- Inverse evaluation of `affinoidSpaceStalkResidueFieldAlgEquiv x` on a residue class
$a \bmod \mathfrak{m}_x$ equals the stalk residue of the global germ of `a`. -/
@[simp] theorem affinoidSpaceStalkResidueFieldAlgEquiv_symm_mk (x : MaximalSpectrum A) (a : A) :
    (affinoidSpaceStalkResidueFieldAlgEquiv (K := K) x).symm (Ideal.Quotient.mk x.asIdeal a) =
      IsLocalRing.residue ((affinoidSpace K A).toGRingedSpace.stalk x)
        ((affinoidSpace K A).toGRingedSpace.toStalk x
          ((RationalSubdomain.strongGlobalSectionsAlgEquiv (K := K) (A := A)).symm a)) :=
  (affinoidSpaceStalkResidueFieldAlgEquiv (K := K) x).injective <| by
    rw [AlgEquiv.apply_symm_apply, affinoidSpaceStalkResidueFieldAlgEquiv_residue,
      affinoidSpaceStalkAlgEquiv_symm_toStalk, AlgEquiv.apply_symm_apply,
      RationalSubdomain.stalkResidue_toStalk]

end AffinoidSpace

/-! ### Section 2: Affinoid Spaces and Rigid Analytic Spaces over $K$ -/

section SpacePredicates
variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- A locally $G$-ringed space $X$ over $K$ is *affinoid* if it is isomorphic in
`LocallyGRingedSpace K` to `affinoidSpace K A` for some affinoid $K$-algebra $A$. -/
def IsAffinoidSpace (X : LocallyGRingedSpace.{u, u} K) : Prop :=
  ∃ (A : Type u) (_ : CommRing A) (_ : Algebra K A) (_ : Fact (IsAffinoidAlgebra K A)),
    Nonempty (X ≅ affinoidSpace K A)

/-- Definitional characterization of `IsAffinoidSpace X`. -/
theorem isAffinoidSpace_def (X : LocallyGRingedSpace.{u, u} K) :
    IsAffinoidSpace X ↔
      ∃ (A : Type u) (_ : CommRing A) (_ : Algebra K A) (_ : Fact (IsAffinoidAlgebra K A)),
        Nonempty (X ≅ affinoidSpace K A) := Iff.rfl

/-- Every affinoid locally $G$-ringed space `affinoidSpace K A` is affinoid. -/
theorem isAffinoidSpace_affinoidSpace (A : Type u) [CommRing A] [Algebra K A]
    [Fact (IsAffinoidAlgebra K A)] : IsAffinoidSpace (affinoidSpace K A) :=
  ⟨A, inferInstance, inferInstance, inferInstance, ⟨Iso.refl _⟩⟩

/-- Affinoidness is invariant under isomorphism in `LocallyGRingedSpace K`. -/
theorem IsAffinoidSpace.of_iso {X Y : LocallyGRingedSpace.{u, u} K} (h : IsAffinoidSpace X)
    (e : Y ≅ X) : IsAffinoidSpace Y := by
  obtain ⟨A, _, _, _, ⟨eA⟩⟩ := h
  exact ⟨A, inferInstance, inferInstance, inferInstance, ⟨e ≪≫ eA⟩⟩

/-- Isomorphic locally $G$-ringed spaces over $K$ are simultaneously affinoid or non-affinoid. -/
theorem isAffinoidSpace_iff_of_iso {X Y : LocallyGRingedSpace.{u, u} K} (e : X ≅ Y) :
    IsAffinoidSpace X ↔ IsAffinoidSpace Y :=
  ⟨fun h ↦ h.of_iso e.symm, fun h ↦ h.of_iso e⟩

/-- A locally $G$-ringed space $X$ over $K$ is a *classical rigid analytic space over $K$* if
its top open admits an admissible cover by affinoid open subspaces. -/
def IsRigidAnalyticSpace (X : LocallyGRingedSpace.{u, u} K) : Prop :=
  ∃ S : Set X.Opens, X.gTopology.Covers ⊤ S ∧ ∀ U ∈ S, IsAffinoidSpace (X.restrict U)

/-- Definitional characterization of `IsRigidAnalyticSpace X`. -/
theorem isRigidAnalyticSpace_def (X : LocallyGRingedSpace.{u, u} K) :
    IsRigidAnalyticSpace X ↔
      ∃ S : Set X.Opens, X.gTopology.Covers ⊤ S ∧
        ∀ U ∈ S, IsAffinoidSpace (X.restrict U) := Iff.rfl

/-- Every affinoid space over $K$ is a rigid analytic space over $K$. -/
theorem IsRigidAnalyticSpace.of_isAffinoidSpace {X : LocallyGRingedSpace.{u, u} K}
    (h : IsAffinoidSpace X) : IsRigidAnalyticSpace X :=
  ⟨{⊤}, X.gTopology.identity ⊤, fun U hU ↦ by
    rw [Set.mem_singleton_iff] at hU; subst hU
    exact h.of_iso (LocallyGRingedSpace.restrictTopIso X)⟩

/-- Every affinoid locally $G$-ringed space `affinoidSpace K A` is a rigid analytic space over $K$.
-/
theorem isRigidAnalyticSpace_affinoidSpace (A : Type u) [CommRing A] [Algebra K A]
    [Fact (IsAffinoidAlgebra K A)] : IsRigidAnalyticSpace (affinoidSpace K A) :=
  .of_isAffinoidSpace (isAffinoidSpace_affinoidSpace A)

/-- Being a rigid analytic space over $K$ is invariant under isomorphism in
`LocallyGRingedSpace K`. -/
theorem IsRigidAnalyticSpace.of_iso {X Y : LocallyGRingedSpace.{u, u} K}
    (h : IsRigidAnalyticSpace X) (e : Y ≅ X) : IsRigidAnalyticSpace Y := by
  obtain ⟨S, hcov, haff⟩ := h
  refine ⟨e.hom.toHom.base.comap '' S, ?_, ?_⟩
  · have hcov' := e.hom.toHom.base.covers_comap hcov
    rwa [e.hom.toHom.base.comap_top] at hcov'
  · rintro _ ⟨U, hU, rfl⟩
    exact (haff U hU).of_iso (LocallyGRingedSpace.restrictComapIsoOfIso e U)

/-- Isomorphic locally $G$-ringed spaces over $K$ are simultaneously rigid analytic spaces or not.
-/
theorem isRigidAnalyticSpace_iff_of_iso {X Y : LocallyGRingedSpace.{u, u} K} (e : X ≅ Y) :
    IsRigidAnalyticSpace X ↔ IsRigidAnalyticSpace Y :=
  ⟨fun h ↦ h.of_iso e.symm, fun h ↦ h.of_iso e⟩

end SpacePredicates

/-! ### Section 3: Affinoid Spectrum Functor, Full Faithfulness, and Rational Open Subspaces -/

section AffinoidYoneda
variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B C : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing C] [Algebra K C] [hA : Fact (IsAffinoidAlgebra K A)]
  [hB : Fact (IsAffinoidAlgebra K B)] [hC : Fact (IsAffinoidAlgebra K C)]

/-- The contravariant morphism $\mathbf{Sp}(\varphi) : \mathbf{Sp}(B) \to \mathbf{Sp}(A)$ in
`LocallyGRingedSpace K` induced by a $K$-algebra homomorphism $\varphi : A \toₐ[K] B$ between
affinoid $K$-algebras. -/
@[expose] noncomputable def affinoidSpaceMap (φ : A →ₐ[K] B) :
    affinoidSpace K B ⟶ affinoidSpace K A where
  toHom := { base := φ.strongAffinoidMap, c := φ.strongStructureSheafMap }
  isLocalHom_stalkAlgHom y := by
    let f : affinoidGRingedSpace K B ⟶ affinoidGRingedSpace K A :=
      { base := φ.strongAffinoidMap, c := φ.strongStructureSheafMap }
    refine ⟨fun z hz ↦ ?_⟩
    let eqA := affinoidGRingedSpaceStalkAlgEquiv (K := K) (f.base y)
    let eqB := affinoidGRingedSpaceStalkAlgEquiv (K := K) y
    obtain ⟨U, hy, t, ht⟩ := RationalSubdomain.exists_germ_eq (f.base y) (eqA.symm z)
    have hz_eq : z = eqA (RationalSubdomain.germ (f.base y) U hy t) := by
      rw [ht, eqA.apply_symm_apply]
    rw [hz_eq] at hz ⊢
    let s := (RationalSubdomain.strongStructureSheafToStrongAlgEquiv U).symm t
    have hobj := AlgHom.comapFunctor_strong_toStrong φ U
    have hle : StrongAdmissibleOpen.toStrong (U.comap φ) ≤
        f.base.comapFunctor.obj (StrongAdmissibleOpen.toStrong U) := le_of_eq hobj.symm
    have hhy : hB.out.maximalSpectrumComap φ y ∈ U := hy
    have hyU : y ∈ U.comap φ := (RationalSubdomain.mem_comap U φ y).mpr hhy
    have hgerm : eqB.symm (f.stalkAlgHom y (eqA (RationalSubdomain.germ (f.base y) U hy t))) =
        RationalSubdomain.germ y (U.comap φ) hyU
          (AffinoidSubdomain.restrict (RationalSubdomain.toAffinoidSubdomain_comap U φ).le
            (U.toAffinoidSubdomain.comapSections φ t)) := by
      dsimp only [eqA, eqB]
      rw [affinoidGRingedSpaceStalkAlgEquiv_germ (K := K) (f.base y) U hy t,
        GRingedSpace.Hom.stalkAlgHom_germ]
      have hres := ((affinoidGRingedSpace K B).germ_res hle y
        (by rw [StrongAdmissibleOpen.setEmbedding_apply, StrongAdmissibleOpen.coe_toStrong]
            exact hyU) (f.c.app (op (StrongAdmissibleOpen.toStrong U)) s)).symm
      have hmap : (affinoidGRingedSpace K B).sheaf.obj.map (homOfLE hle).op =
          (RationalSubdomain.strongStructureSheaf (K := K) (A := B)).obj.map
            (eqToHom hobj.symm).op :=
        congrArg (RationalSubdomain.strongStructureSheaf (K := K) (A := B)).obj.map
          (Subsingleton.elim _ _)
      rw [hres, hmap, affinoidGRingedSpaceStalkAlgEquiv_symm_germ y (U.comap φ) hyU]
      congr 1
      simpa only [s, AlgEquiv.apply_symm_apply] using
        AlgHom.strongStructureSheafToStrongAlgEquiv_strongStructureSheafMap φ U s
    have huB : IsUnit (eqB.symm (f.stalkAlgHom y
        (eqA (RationalSubdomain.germ (f.base y) U hy t)))) := hz.map eqB.symm
    rw [hgerm, RationalSubdomain.isUnit_iff_stalkResidue_ne_zero,
      RationalSubdomain.stalkResidue_germ, AffinoidSubdomain.germ_restrict,
      ← AlgHom.weakAffinoidStalkAlgHom_germ φ y U.toAffinoidSubdomain
        ((RationalSubdomain.mem_toAffinoidSubdomain U _).mpr hhy) t,
      AlgHom.stalkResidue_weakAffinoidStalkAlgHom] at huB
    refine ((RationalSubdomain.isUnit_iff_stalkResidue_ne_zero _).mpr fun h0 ↦ ?_).map eqA
    change RationalSubdomain.stalkResidue (hB.out.maximalSpectrumComap φ y)
      (RationalSubdomain.germ (hB.out.maximalSpectrumComap φ y) U hhy t) = 0 at h0
    rw [RationalSubdomain.stalkResidue_germ] at h0
    exact huB (by rw [h0, map_zero])

/-- The underlying continuous $G$-topology map of `affinoidSpaceMap φ` is
`φ.strongAffinoidMap`. -/
@[simp, grind =] theorem affinoidSpaceMap_base (φ : A →ₐ[K] B) :
    (affinoidSpaceMap φ).toHom.base = φ.strongAffinoidMap := (rfl)

/-- Pointwise action of `(affinoidSpaceMap φ).toHom.base` on a classical point `y` of
$\mathrm{Sp}(B)$. -/
theorem affinoidSpaceMap_base_apply (φ : A →ₐ[K] B) (y : MaximalSpectrum B) :
    (affinoidSpaceMap φ).toHom.base y = hB.out.maximalSpectrumComap φ y := (rfl)

/-- The sheaf comorphism of `affinoidSpaceMap φ` is `φ.strongStructureSheafMap`. -/
@[simp, grind =] theorem affinoidSpaceMap_c (φ : A →ₐ[K] B) :
    (affinoidSpaceMap φ).toHom.c = φ.strongStructureSheafMap := (rfl)

/-- The $K$-algebra homomorphism $A \toₐ[K] B$ induced on global sections by a morphism
`f : affinoidSpace K B ⟶ affinoidSpace K A`. -/
noncomputable def affinoidSpaceGlobalHom
    (f : affinoidSpace K B ⟶ affinoidSpace K A) : A →ₐ[K] B :=
  (affinoidSpaceGlobalSectionsAlgEquiv K B).toAlgHom.comp
    (f.globalSectionsAlgHom.comp (affinoidSpaceGlobalSectionsAlgEquiv K A).symm.toAlgHom)

/-- Definitional unfolding of `affinoidSpaceGlobalHom f` via `f.globalSectionsAlgHom` and
`affinoidSpaceGlobalSectionsAlgEquiv`. -/
theorem affinoidSpaceGlobalHom_def (f : affinoidSpace K B ⟶ affinoidSpace K A) :
    affinoidSpaceGlobalHom f =
      (affinoidSpaceGlobalSectionsAlgEquiv K B).toAlgHom.comp
        (f.globalSectionsAlgHom.comp (affinoidSpaceGlobalSectionsAlgEquiv K A).symm.toAlgHom) :=
  (rfl)

/-- On global sections, `affinoidSpaceMap φ` recovers `φ`. -/
@[simp, grind =] theorem affinoidSpaceMap_globalSectionsAlgHom (φ : A →ₐ[K] B) :
    (affinoidSpaceGlobalSectionsAlgEquiv K B).toAlgHom.comp
        ((affinoidSpaceMap φ).globalSectionsAlgHom.comp
          (affinoidSpaceGlobalSectionsAlgEquiv K A).symm.toAlgHom) = φ := by
  ext a
  let s := (RationalSubdomain.strongGlobalSectionsAlgEquiv (K := K) (A := A)).symm a
  have htop : φ.strongAffinoidMap.comapFunctor.obj (⊤ : StrongAdmissibleOpen K A) = ⊤ := by
    rw [GTopology.ContinuousMap.comapFunctor_obj, AlgHom.strongAffinoidMap_comap]; ext y; simp
  let tr : (RationalSubdomain.strongStructureSheaf (K := K) (A := B)).obj.obj
      (op (φ.strongAffinoidMap.comapFunctor.obj ⊤)) ⟶
    (RationalSubdomain.strongStructureSheaf (K := K) (A := B)).obj.obj (op ⊤) :=
    eqToHom (by rw [htop])
  have heq : tr = (RationalSubdomain.strongStructureSheaf (K := K) (A := B)).obj.map
      (eqToHom htop.symm).op := by
    dsimp only [tr]; rw [eqToHom_op, eqToHom_map]
  rw [AlgHom.comp_apply, AlgHom.comp_apply, LocallyGRingedSpace.Hom.globalSectionsAlgHom_def,
    GRingedSpace.Hom.globalSectionsAlgHom_def]
  change RationalSubdomain.strongGlobalSectionsAlgEquiv
      (tr (φ.strongStructureSheafMap.app (op ⊤) s)) = φ a
  rw [heq]
  simpa only [s, AlgEquiv.apply_symm_apply] using
    AlgHom.strongGlobalSectionsAlgEquiv_strongStructureSheafMap φ s

/-- Taking global sections of `affinoidSpaceMap φ` recovers the $K$-algebra homomorphism `φ`. -/
@[simp, grind =] theorem affinoidSpaceGlobalHom_affinoidSpaceMap (φ : A →ₐ[K] B) :
    affinoidSpaceGlobalHom (affinoidSpaceMap φ) = φ :=
  affinoidSpaceMap_globalSectionsAlgHom φ

private lemma map_le_top_strongGlobalSectionsAlgEquiv_symm (U : RationalSubdomain K A) (a : A) :
    (RationalSubdomain.strongStructureSheaf (K := K) (A := A)).obj.map
        (homOfLE (le_top : StrongAdmissibleOpen.toStrong U ≤ ⊤)).op
        ((RationalSubdomain.strongGlobalSectionsAlgEquiv (K := K) (A := A)).symm a) =
      (RationalSubdomain.strongStructureSheafToStrongAlgEquiv U).symm
        (U.toAffinoidSubdomain.toSections a) := by
  apply (RationalSubdomain.strongStructureSheafToStrongAlgEquiv U).injective
  rw [AlgEquiv.apply_symm_apply]
  have hfac : (homOfLE (le_top : StrongAdmissibleOpen.toStrong U ≤ ⊤)).op =
      (eqToHom StrongAdmissibleOpen.toStrong_top).op ≫
        (homOfLE (StrongAdmissibleOpen.toStrong_le_iff.mpr (le_top : U ≤ ⊤))).op :=
    Subsingleton.elim _ _
  rw [hfac, Functor.map_comp, ConcreteCategory.comp_apply,
    RationalSubdomain.strongStructureSheafToStrongAlgEquiv_map (le_top : U ≤ ⊤),
    strongStructureSheafToStrongAlgEquiv_map_toStrong_top, AlgEquiv.apply_symm_apply,
    AffinoidSubdomain.restrict_toSections]

private lemma strongStructureSheafToStrongAlgEquiv_hom_c_toSections
    (g : affinoidGRingedSpace K B ⟶ affinoidGRingedSpace K A)
    (U : RationalSubdomain K A) (V : RationalSubdomain K B)
    (hV : g.base.comapFunctor.obj (StrongAdmissibleOpen.toStrong U) =
      StrongAdmissibleOpen.toStrong V) (a : A) :
    RationalSubdomain.strongStructureSheafToStrongAlgEquiv V
        ((affinoidGRingedSpace K B).sheaf.obj.map (eqToHom hV.symm).op
          (g.c.app (op (StrongAdmissibleOpen.toStrong U))
            ((RationalSubdomain.strongStructureSheafToStrongAlgEquiv U).symm
              (U.toAffinoidSubdomain.toSections a)))) =
      V.toAffinoidSubdomain.toSections
        (RationalSubdomain.strongGlobalSectionsAlgEquiv
          (g.globalSectionsAlgHom
            ((RationalSubdomain.strongGlobalSectionsAlgEquiv (K := K) (A := A)).symm a))) := by
  let FB := (affinoidGRingedSpace K B).sheaf.obj
  let s := (RationalSubdomain.strongGlobalSectionsAlgEquiv (K := K) (A := A)).symm a
  rw [← map_le_top_strongGlobalSectionsAlgEquiv_symm U a]
  have hnat : g.c.app (op (StrongAdmissibleOpen.toStrong U))
        ((affinoidGRingedSpace K A).sheaf.obj.map
          (homOfLE (le_top : StrongAdmissibleOpen.toStrong U ≤ ⊤)).op s) =
      FB.map (g.base.comapFunctor.map
          (homOfLE (le_top : StrongAdmissibleOpen.toStrong U ≤ ⊤))).op
        (g.c.app (op ⊤) s) :=
    congrArg (fun k ↦ k s)
      (g.c.naturality (homOfLE (le_top : StrongAdmissibleOpen.toStrong U ≤ ⊤)).op)
  rw [hnat]
  have htop : g.base.comapFunctor.obj (⊤ : StrongAdmissibleOpen K A) = ⊤ := by
    rw [GTopology.ContinuousMap.comapFunctor_obj, g.base.comap_top]
  let tr : FB.obj (op (g.base.comapFunctor.obj ⊤)) ⟶ FB.obj (op ⊤) := eqToHom (by rw [htop])
  have hcomp : FB.map (g.base.comapFunctor.map
          (homOfLE (le_top : StrongAdmissibleOpen.toStrong U ≤ ⊤))).op ≫
        FB.map (eqToHom hV.symm).op =
      tr ≫ FB.map (homOfLE (le_top : StrongAdmissibleOpen.toStrong V ≤ ⊤)).op := by
    have heq : tr = FB.map (eqToHom htop.symm).op := by
      dsimp only [tr]; rw [eqToHom_op, eqToHom_map]
    rw [heq, ← FB.map_comp, ← FB.map_comp]
    exact congrArg FB.map (Subsingleton.elim _ _)
  have hval : FB.map (eqToHom hV.symm).op
        (FB.map (g.base.comapFunctor.map
            (homOfLE (le_top : StrongAdmissibleOpen.toStrong U ≤ ⊤))).op
          (g.c.app (op ⊤) s)) =
      FB.map (homOfLE (le_top : StrongAdmissibleOpen.toStrong V ≤ ⊤)).op
        (g.globalSectionsAlgHom s) := by
    simpa only [ConcreteCategory.comp_apply, GRingedSpace.Hom.globalSectionsAlgHom_def] using
      congrArg (fun k ↦ k (g.c.app (op ⊤) s)) hcomp
  rw [hval]
  conv_lhs =>
    rw [← (RationalSubdomain.strongGlobalSectionsAlgEquiv (K := K) (A := B)).symm_apply_apply
      (g.globalSectionsAlgHom s)]
  rw [map_le_top_strongGlobalSectionsAlgEquiv_symm V, AlgEquiv.apply_symm_apply]

/-- Every morphism `f : affinoidSpace K B ⟶ affinoidSpace K A` in `LocallyGRingedSpace K` is
uniquely determined by its induced global-section $K$-algebra homomorphism. -/
@[simp, grind =] theorem affinoidSpaceMap_affinoidSpaceGlobalHom
    (f : affinoidSpace K B ⟶ affinoidSpace K A) :
    affinoidSpaceMap (affinoidSpaceGlobalHom f) = f := by
  let φ := affinoidSpaceGlobalHom f
  have hbase : (affinoidSpaceMap φ).toHom.base = f.toHom.base := by
    apply GTopology.ContinuousMap.ext; intro y
    apply MaximalSpectrum.ext; ext a
    have hmem_f : a ∈ (f.toHom.base y).asIdeal ↔
        ¬ IsUnit ((affinoidSpace K A).toGRingedSpace.toStalk (f.toHom.base y)
          ((affinoidSpaceGlobalSectionsAlgEquiv K A).symm a)) := by
      rw [← comap_maximalIdeal_affinoidSpace_toStalk (K := K) (f.toHom.base y), Ideal.mem_comap]
      exact (IsLocalRing.mem_maximalIdeal _).trans mem_nonunits_iff
    have hmem_φ : a ∈ (hB.out.maximalSpectrumComap φ y).asIdeal ↔
        ¬ IsUnit ((affinoidSpace K B).toGRingedSpace.toStalk y
          ((affinoidSpaceGlobalSectionsAlgEquiv K B).symm (φ a))) := by
      rw [IsAffinoidAlgebra.maximalSpectrumComap_asIdeal, Ideal.mem_comap,
        ← comap_maximalIdeal_affinoidSpace_toStalk (K := K) y, Ideal.mem_comap]
      exact (IsLocalRing.mem_maximalIdeal _).trans mem_nonunits_iff
    rw [affinoidSpaceMap_base_apply, hmem_φ, hmem_f, not_iff_not]
    have hφa : (affinoidSpaceGlobalSectionsAlgEquiv K B).symm (φ a) =
        f.toHom.globalSectionsAlgHom ((affinoidSpaceGlobalSectionsAlgEquiv K A).symm a) := by
      dsimp only [φ]
      rw [affinoidSpaceGlobalHom_def, AlgHom.comp_apply, AlgHom.comp_apply,
        LocallyGRingedSpace.Hom.globalSectionsAlgHom_def]
      exact (affinoidSpaceGlobalSectionsAlgEquiv K B).symm_apply_apply _
    have hloc := f.isLocalHom_stalkAlgHom y
    rw [hφa, ← GRingedSpace.Hom.stalkAlgHom_toStalk f.toHom y]
    exact isUnit_map_iff (f.toHom.stalkAlgHom y) _
  apply LocallyGRingedSpace.Hom.ext
  apply GRingedSpace.hom_ext hbase
  let FB_push : Sheaf (RationalSubdomain.strongGTopology (K := K) (A := A)).grothendieckTopology
      (CommAlgCat.{u} K) :=
    (f.toHom.base.comapFunctor.sheafPushforwardContinuous (CommAlgCat.{u} K)
      (RationalSubdomain.strongGTopology (K := K) (A := A)).grothendieckTopology
      (RationalSubdomain.strongGTopology (K := K) (A := B)).grothendieckTopology).obj
      (RationalSubdomain.strongStructureSheaf (K := K) (A := B))
  refine RationalSubdomain.strongStructureSheaf_hom_ext (F := FB_push) fun U ↦ ?_
  let FB := (affinoidGRingedSpace K B).sheaf.obj
  have hobj_φ : (affinoidSpaceMap φ).toHom.base.comapFunctor.obj
      (StrongAdmissibleOpen.toStrong U) = StrongAdmissibleOpen.toStrong (U.comap φ) :=
    AlgHom.comapFunctor_strong_toStrong φ U
  have hobj_f : f.toHom.base.comapFunctor.obj (StrongAdmissibleOpen.toStrong U) =
      StrongAdmissibleOpen.toStrong (U.comap φ) := by rw [← hbase]; exact hobj_φ
  let eA := RationalSubdomain.strongStructureSheafToStrongAlgEquiv U
  let eB := RationalSubdomain.strongStructureSheafToStrongAlgEquiv (U.comap φ)
  let trB := CommAlgCat.algEquivOfIso (FB.mapIso (eqToIso hobj_f.symm).op)
  let trNT : ((affinoidSpaceMap φ).toHom.base.comapFunctor.op ⋙ FB) ⟶
      (f.toHom.base.comapFunctor.op ⋙ FB) := eqToHom (by rw [hbase])
  let lhsHom : U.toAffinoidSubdomain.sections →ₐ[K] (U.comap φ).toAffinoidSubdomain.sections :=
    eB.toAlgHom.comp (trB.toAlgHom.comp
      ((((affinoidSpaceMap φ).toHom.c ≫ trNT).app
        (op (StrongAdmissibleOpen.toStrong U))).hom.comp eA.symm.toAlgHom))
  let rhsHom : U.toAffinoidSubdomain.sections →ₐ[K] (U.comap φ).toAffinoidSubdomain.sections :=
    eB.toAlgHom.comp (trB.toAlgHom.comp
      ((f.toHom.c.app (op (StrongAdmissibleOpen.toStrong U))).hom.comp eA.symm.toAlgHom))
  have hAlg : lhsHom = rhsHom := by
    apply U.toAffinoidSubdomain.isAffinoidSubdomainMap.algHom_ext
      (U.comap φ).toAffinoidSubdomain.isAffinoidAlgebra
    ext a
    have htr : trNT.app (op (StrongAdmissibleOpen.toStrong U)) ≫
          FB.map (eqToHom hobj_f.symm).op = FB.map (eqToHom hobj_φ.symm).op := by
      dsimp only [trNT]
      rw [eqToHom_app, eqToHom_op, eqToHom_op, eqToHom_map, eqToHom_map, eqToHom_trans]
    have hL : lhsHom (U.toAffinoidSubdomain.toSections a) =
        (U.comap φ).toAffinoidSubdomain.toSections (φ a) := by
      have h1 : trB ((((affinoidSpaceMap φ).toHom.c ≫ trNT).app
            (op (StrongAdmissibleOpen.toStrong U))) (eA.symm (U.toAffinoidSubdomain.toSections a)))
          = FB.map (eqToHom hobj_φ.symm).op
              ((affinoidSpaceMap φ).toHom.c.app (op (StrongAdmissibleOpen.toStrong U))
                (eA.symm (U.toAffinoidSubdomain.toSections a))) := by
        change (FB.map (eqToHom hobj_f.symm).op)
            (trNT.app (op (StrongAdmissibleOpen.toStrong U))
              ((affinoidSpaceMap φ).toHom.c.app (op (StrongAdmissibleOpen.toStrong U))
                (eA.symm (U.toAffinoidSubdomain.toSections a)))) = _
        rw [← ConcreteCategory.comp_apply, htr]
      change eB (trB ((((affinoidSpaceMap φ).toHom.c ≫ trNT).app
        (op (StrongAdmissibleOpen.toStrong U))) (eA.symm (U.toAffinoidSubdomain.toSections a)))) = _
      rw [h1, strongStructureSheafToStrongAlgEquiv_hom_c_toSections (affinoidSpaceMap φ).toHom U
        (U.comap φ) hobj_φ a]
      congr 1
      have hφ_eq := DFunLike.congr_fun (affinoidSpaceMap_globalSectionsAlgHom φ) a
      rw [AlgHom.comp_apply, AlgHom.comp_apply,
        LocallyGRingedSpace.Hom.globalSectionsAlgHom_def] at hφ_eq
      exact hφ_eq
    have hR : rhsHom (U.toAffinoidSubdomain.toSections a) =
        (U.comap φ).toAffinoidSubdomain.toSections (φ a) := by
      change eB (FB.map (eqToHom hobj_f.symm).op
          (f.toHom.c.app (op (StrongAdmissibleOpen.toStrong U))
            (eA.symm (U.toAffinoidSubdomain.toSections a)))) = _
      rw [strongStructureSheafToStrongAlgEquiv_hom_c_toSections f.toHom U (U.comap φ) hobj_f a]
      congr 1; dsimp only [φ]
      rw [affinoidSpaceGlobalHom_def, AlgHom.comp_apply, AlgHom.comp_apply,
        LocallyGRingedSpace.Hom.globalSectionsAlgHom_def]
      rfl
    exact hL.trans hR.symm
  apply CommAlgCat.hom_ext; ext s
  apply trB.injective; apply eB.injective
  have hEq := DFunLike.congr_fun hAlg (eA s)
  change eB (trB ((((affinoidSpaceMap φ).toHom.c ≫ trNT).app
      (op (StrongAdmissibleOpen.toStrong U))) (eA.symm (eA s)))) =
    eB (trB ((f.toHom.c.app (op (StrongAdmissibleOpen.toStrong U))) (eA.symm (eA s)))) at hEq
  rwa [eA.symm_apply_apply] at hEq

/-- **Full faithfulness of the affinoid spectrum functor**: global-section pullback induces a
canonical bijection $\mathrm{Hom}_{\mathrm{LGRS}_K}(\mathbf{Sp}(B), \mathbf{Sp}(A)) \simeq
\mathrm{Hom}_{K\text{-}\mathrm{Alg}}(A, B)$ retaining all nilpotent elements. -/
noncomputable def affinoidSpaceHomEquiv :
    (affinoidSpace K B ⟶ affinoidSpace K A) ≃ (A →ₐ[K] B) where
  toFun := affinoidSpaceGlobalHom
  invFun := affinoidSpaceMap
  left_inv := affinoidSpaceMap_affinoidSpaceGlobalHom
  right_inv := affinoidSpaceGlobalHom_affinoidSpaceMap

/-- Forward evaluation of `affinoidSpaceHomEquiv` sends a morphism `f` to
`affinoidSpaceGlobalHom f`. -/
@[simp, grind =] theorem affinoidSpaceHomEquiv_apply (f : affinoidSpace K B ⟶ affinoidSpace K A) :
    affinoidSpaceHomEquiv f = affinoidSpaceGlobalHom f := (rfl)

/-- Inverse evaluation of `affinoidSpaceHomEquiv` sends a $K$-algebra homomorphism `φ` to
`affinoidSpaceMap φ`. -/
@[simp, grind =] theorem affinoidSpaceHomEquiv_symm_apply (φ : A →ₐ[K] B) :
    (affinoidSpaceHomEquiv (K := K) (A := A) (B := B)).symm φ = affinoidSpaceMap φ := (rfl)

/-- `affinoidSpaceMap` is injective on $K$-algebra homomorphisms between affinoid $K$-algebras. -/
theorem affinoidSpaceMap_injective :
    Function.Injective (affinoidSpaceMap (K := K) (A := A) (B := B)) :=
  (affinoidSpaceHomEquiv (K := K) (A := A) (B := B)).symm.injective

/-- `affinoidSpaceMap` is surjective onto morphisms `affinoidSpace K B ⟶ affinoidSpace K A`. -/
theorem affinoidSpaceMap_surjective :
    Function.Surjective (affinoidSpaceMap (K := K) (A := A) (B := B)) :=
  (affinoidSpaceHomEquiv (K := K) (A := A) (B := B)).symm.surjective

/-- `affinoidSpaceMap` is bijective on morphisms between affinoid spaces. -/
theorem affinoidSpaceMap_bijective :
    Function.Bijective (affinoidSpaceMap (K := K) (A := A) (B := B)) :=
  (affinoidSpaceHomEquiv (K := K) (A := A) (B := B)).symm.bijective

/-- The identity morphism on `affinoidSpace K A` induces `AlgHom.id K A` on global sections. -/
@[simp, grind =] theorem affinoidSpaceGlobalHom_id :
    affinoidSpaceGlobalHom (𝟙 (affinoidSpace K A)) = AlgHom.id K A := by
  ext a
  rw [affinoidSpaceGlobalHom_def]
  simp only [AlgHom.comp_apply, LocallyGRingedSpace.Hom.globalSectionsAlgHom_id, AlgHom.id_apply]
  exact (affinoidSpaceGlobalSectionsAlgEquiv K A).apply_symm_apply a

/-- Contravariant composition law for `affinoidSpaceGlobalHom`. -/
@[simp, grind =] theorem affinoidSpaceGlobalHom_comp
    (f : affinoidSpace K C ⟶ affinoidSpace K B) (g : affinoidSpace K B ⟶ affinoidSpace K A) :
    affinoidSpaceGlobalHom (f ≫ g) =
      (affinoidSpaceGlobalHom f).comp (affinoidSpaceGlobalHom g) := by
  ext a
  rw [affinoidSpaceGlobalHom_def, affinoidSpaceGlobalHom_def, affinoidSpaceGlobalHom_def]
  simp only [AlgHom.comp_apply, LocallyGRingedSpace.Hom.globalSectionsAlgHom_comp]
  exact congrArg (fun x ↦ affinoidSpaceGlobalSectionsAlgEquiv K C (f.globalSectionsAlgHom x))
    ((affinoidSpaceGlobalSectionsAlgEquiv K B).symm_apply_apply _).symm

/-- Contravariant identity law for the affinoid spectrum functor. -/
@[simp, grind =] theorem affinoidSpaceMap_id :
    affinoidSpaceMap (AlgHom.id K A) = 𝟙 (affinoidSpace K A) := by
  rw [← affinoidSpaceGlobalHom_id, affinoidSpaceMap_affinoidSpaceGlobalHom]

/-- Contravariant composition law for the affinoid spectrum functor. -/
@[simp, grind =] theorem affinoidSpaceMap_comp (φ : A →ₐ[K] B) (ψ : B →ₐ[K] C) :
    affinoidSpaceMap (ψ.comp φ) = affinoidSpaceMap ψ ≫ affinoidSpaceMap φ :=
  (affinoidSpaceHomEquiv (K := K) (A := A) (B := C)).injective <| by
    simp only [affinoidSpaceHomEquiv_apply, affinoidSpaceGlobalHom_affinoidSpaceMap,
      affinoidSpaceGlobalHom_comp]

/-- **Rational open subspace isomorphism**: for every rational subdomain
$U \in \mathrm{Rat}(\mathrm{Sp}(A))$, the admissible open subspace $\mathbf{Sp}(A)|_U$ is
canonically isomorphic in `LocallyGRingedSpace K` to $\mathbf{Sp}(\mathcal{O}(U))$. -/
noncomputable def affinoidSpaceRestrictIso (U : RationalSubdomain K A) :
    (affinoidSpace K A).restrict (StrongAdmissibleOpen.toStrong U) ≅
      affinoidSpace K U.toAffinoidSubdomain.sections :=
  (LocallyGRingedSpace.isoOfGRingedSpaceIso
    (GRingedSpace.isoOfHomeomorph
      (RationalSubdomain.strongRestrictHomeomorph U)
      (RationalSubdomain.strongRestrictStructureSheafIso U))).symm

/-- Every rational open subspace of an affinoid space `affinoidSpace K A` is affinoid. -/
theorem isAffinoidSpace_restrict_toStrong (U : RationalSubdomain K A) :
    IsAffinoidSpace ((affinoidSpace K A).restrict (StrongAdmissibleOpen.toStrong U)) :=
  ⟨U.toAffinoidSubdomain.sections, inferInstance, inferInstance, inferInstance,
    ⟨affinoidSpaceRestrictIso U⟩⟩

end AffinoidYoneda

/-! ### Section 4: Strict Three-Level Space Hierarchy -/

section StrictHierarchy
variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

local instance instFactIsAffinoidAlgebraTateSpace {σ : Type*} [Finite σ] :
    Fact (IsAffinoidAlgebra K (IsRestricted.subring (R := K) (fun _ : σ ↦ (1 : ℝ)))) :=
  PaperLib.AffinoidSubdomain.instFactIsAffinoidAlgebraTate

local notation "T₁" => IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ))
local notation "X₀" => (Subtype.mk (X (0 : Fin 1)) (isRestricted_X _ (0 : Fin 1)) : T₁)

/-- The rigid analytic open unit disc $\mathbb{D}^-_K = \mathbf{Sp}(K\langle X_0\rangle)|_{
\mathbb{D}^-_K}$ as an admissible open subspace of $\mathbf{Sp}(K\langle X_0\rangle)$. -/
noncomputable abbrev openUnitDiscSpace : LocallyGRingedSpace.{u, u} K :=
  (affinoidSpace K T₁).restrict (RationalSubdomain.openUnitDiscStrongOpen K)

/-- The open unit disc `openUnitDiscSpace K` has a classical point (hence is nonempty). -/
theorem nonempty_openUnitDiscSpace : Nonempty (openUnitDiscSpace K) := by
  obtain ⟨x, hx⟩ := AffinoidSubdomain.nonempty_openUnitDisc K
  exact ⟨⟨x, by
    rw [StrongAdmissibleOpen.setEmbedding_apply, RationalSubdomain.coe_openUnitDiscStrongOpen]
    exact hx⟩⟩

/-- **The open unit disc is a rigid analytic space over $K$**, covered by the countable Weierstrass
exhaustion $\{U_{\le}(c^{-1} X_0^{m+1})\}_{m \in \mathbb{N}}$. -/
theorem isRigidAnalyticSpace_openUnitDiscSpace : IsRigidAnalyticSpace (openUnitDiscSpace K) := by
  obtain ⟨c, hc₀, hc₁⟩ := NormedField.exists_norm_lt_one K
  have hcov := RationalSubdomain.strongGTopology_covers_openUnitDiscStrongOpen hc₀ hc₁
  have hle (m : ℕ) :
      StrongAdmissibleOpen.toStrong (RationalSubdomain.laurentLeRational (K := K)
        (c⁻¹ • X₀ ^ (m + 1))) ≤ RationalSubdomain.openUnitDiscStrongOpen K :=
    RationalSubdomain.strongGTopology.subset hcov _ ⟨m, rfl⟩
  refine ⟨Set.range fun m : ℕ ↦ (⟨StrongAdmissibleOpen.toStrong
      (RationalSubdomain.laurentLeRational (K := K) (c⁻¹ • X₀ ^ (m + 1))), hle m⟩ :
      Set.Iic (RationalSubdomain.openUnitDiscStrongOpen K)), ?_, ?_⟩
  · rw [GTopology.restrict_covers_iff, ← Set.range_comp]; exact hcov
  · rintro _ ⟨m, rfl⟩
    exact (isAffinoidSpace_restrict_toStrong _).of_iso
      (LocallyGRingedSpace.restrictRestrictIso (affinoidSpace K T₁) (hle m))

/-- **The open unit disc is not affinoid**: `openUnitDiscSpace K` is not isomorphic in
`LocallyGRingedSpace K` to `affinoidSpace K B` for any affinoid $K$-algebra $B$. -/
theorem not_isAffinoidSpace_openUnitDiscSpace : ¬ IsAffinoidSpace (openUnitDiscSpace K) := by
  rintro ⟨B, _, _, hB, ⟨h⟩⟩
  let j := (affinoidSpace K T₁).ofRestrict (RationalSubdomain.openUnitDiscStrongOpen K)
  let g : affinoidSpace K B ⟶ affinoidSpace K T₁ := h.inv ≫ j
  let φ : T₁ →ₐ[K] B := affinoidSpaceHomEquiv g
  have hφ : affinoidSpaceMap φ = h.inv ≫ j := affinoidSpaceHomEquiv.symm_apply_apply g
  refine AffinoidSubdomain.not_isAffinoidSubdomainMap_openUnitDisc φ
    ⟨hB.out, ?_, fun {C} _ _ hC ψ hψ ↦ ?_⟩
  · rintro _ ⟨y, rfl⟩
    have hpt : hB.out.maximalSpectrumComap φ y = (h.inv.toHom.base y).1 := by
      rw [← affinoidSpaceMap_base_apply φ y, hφ, LocallyGRingedSpace.comp_toHom,
        GRingedSpace.comp_base, GTopology.ContinuousMap.coe_comp, Function.comp_apply,
        LocallyGRingedSpace.ofRestrict_toHom, GRingedSpace.ofRestrict_base,
        GTopology.coe_restrictInclusion]
    rw [hpt]
    exact (Set.ext_iff.mp ((StrongAdmissibleOpen.setEmbedding_apply _).trans
      (RationalSubdomain.coe_openUnitDiscStrongOpen (K := K))) _).mp (h.inv.toHom.base y).2
  · have hCFact : Fact (IsAffinoidAlgebra K C) := ⟨hC⟩
    have hg : ∀ z : affinoidSpace K C,
        (affinoidSpaceMap ψ).toHom.base z ∈
          StrongAdmissibleOpen.setEmbedding (RationalSubdomain.openUnitDiscStrongOpen K) :=
      fun z ↦ by
        rw [StrongAdmissibleOpen.setEmbedding_apply, RationalSubdomain.coe_openUnitDiscStrongOpen,
          affinoidSpaceMap_base_apply]
        exact hψ ⟨z, rfl⟩
    obtain ⟨k, hk, hk_uniq⟩ := LocallyGRingedSpace.existsUnique_lift_ofRestrict
      (affinoidSpace K T₁) (RationalSubdomain.openUnitDiscStrongOpen K) (affinoidSpaceMap ψ) hg
    let χ : B →ₐ[K] C := affinoidSpaceHomEquiv (k ≫ h.hom)
    have hχ : affinoidSpaceMap χ = k ≫ h.hom :=
      affinoidSpaceHomEquiv.symm_apply_apply (k ≫ h.hom)
    refine ⟨χ, ?_, fun χ' hχ' ↦ ?_⟩
    · apply affinoidSpaceMap_injective
      rw [affinoidSpaceMap_comp, hχ, hφ, Category.assoc, Iso.hom_inv_id_assoc, hk]
    · have hk' : affinoidSpaceMap χ' ≫ h.inv = k :=
        hk_uniq (affinoidSpaceMap χ' ≫ h.inv) (by
          change (affinoidSpaceMap χ' ≫ h.inv) ≫ j = affinoidSpaceMap ψ
          rw [Category.assoc, ← hφ, ← affinoidSpaceMap_comp, hχ'])
      apply affinoidSpaceMap_injective
      rw [hχ, ← hk', Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The one-point locally $G$-ringed space over $K$ with constant structure sheaf $K(t)$. -/
noncomputable abbrev ratFuncPointSpace : LocallyGRingedSpace.{u, u} K :=
  LocallyGRingedSpace.singlePoint K (RatFunc K)

/-- **Non-rigid locally $G$-ringed space**: the one-point $K(t)$-space `ratFuncPointSpace K` is
not a rigid analytic space over $K$. -/
theorem not_isRigidAnalyticSpace_ratFuncPointSpace :
    ¬ IsRigidAnalyticSpace (ratFuncPointSpace K) := by
  rintro ⟨S, hcov, haff⟩
  have huniv : (PUnit.unit : PUnit.{u + 1}) ∈
      ⋃₀ (GTopology.opensEmbedding PUnit.{u + 1} '' S) := by
    rw [(GTopology.topological PUnit.{u + 1}).union_eq hcov, GTopology.opensEmbedding_apply]
    exact Set.mem_univ _
  obtain ⟨_, ⟨U, hUS, rfl⟩, hxU⟩ := Set.mem_sUnion.mp huniv
  have hUtop : U = ⊤ := TopologicalSpace.Opens.ext <| Set.ext fun x ↦ by
    cases x; rw [GTopology.opensEmbedding_apply] at hxU
    exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ hxU⟩
  subst hUtop
  obtain ⟨B, _, _, hB, ⟨e⟩⟩ :=
    (haff ⊤ hUS).of_iso (LocallyGRingedSpace.restrictTopIso (ratFuncPointSpace K)).symm
  let eqv : B ≃ₐ[K] RatFunc K :=
    (affinoidSpaceGlobalSectionsAlgEquiv K B).symm.trans
      ((LocallyGRingedSpace.globalSectionsAlgEquivOfIso e).trans
        (GRingedSpace.singlePointGlobalSectionsAlgEquiv K (RatFunc K)))
  exact not_isAffinoidAlgebra_ratFunc K (hB.out.of_surjective eqv.toAlgHom eqv.surjective)

/-- Strict inclusion $\mathrm{Affinoid}_K \subsetneq \mathrm{Rigid}_K$: there exists a classical
rigid analytic space over $K$ that is not affinoid. -/
theorem exists_isRigidAnalyticSpace_not_isAffinoidSpace :
    ∃ X : LocallyGRingedSpace.{u, u} K, IsRigidAnalyticSpace X ∧ ¬ IsAffinoidSpace X :=
  ⟨openUnitDiscSpace K, isRigidAnalyticSpace_openUnitDiscSpace K,
    not_isAffinoidSpace_openUnitDiscSpace K⟩

/-- Strict inclusion $\mathrm{Rigid}_K \subsetneq \mathrm{LGRS}_K$: there exists a locally
$G$-ringed space over $K$ that is not a rigid analytic space over $K$. -/
theorem exists_not_isRigidAnalyticSpace :
    ∃ X : LocallyGRingedSpace.{u, u} K, ¬ IsRigidAnalyticSpace X :=
  ⟨ratFuncPointSpace K, not_isRigidAnalyticSpace_ratFuncPointSpace K⟩

end StrictHierarchy
end TauCeti
