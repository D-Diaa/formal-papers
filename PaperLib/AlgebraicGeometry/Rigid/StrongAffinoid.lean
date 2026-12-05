module

public import PaperLib.AlgebraicGeometry.Rigid.StrongSite
public import Mathlib.FieldTheory.RatFunc.Basic
public import TauCeti.Topology.GTopology.Restrict

import Mathlib.Algebra.Polynomial.Basis
import TauCeti.RingTheory.Affinoid.MaximumModulus

/-!
# Strong Affinoid Functoriality, Rational Open Subspaces, Open Unit Disc, and Non-Affinoidness

Develops contravariant functoriality of the BGR §9.1.4 strong rational-affinoid $G$-topology and
strong structure sheaf (`AlgHom.strongAffinoidMap`, `AlgHom.strongStructureSheafMap`), the
canonical $G$-homeomorphism and structure-sheaf isomorphism for rational open subspaces
(`RationalSubdomain.strongRestrictHomeomorph`, `RationalSubdomain.strongRestrictStructureSheafIso`),
boundary-exhaustion non-admissibility and Van der Put–Schneider non-conservativity of classical
points on $T_1(K) = K\langle X_0\rangle$, strong admissibility of the open unit disc
$\mathbb{D}^-_K$ and its Weierstrass exhaustion, and non-affinoidness of $K(t)$.

## Main declarations
- `AlgHom.strongAffinoidMap`, `AlgHom.comapFunctor_strong_toStrong`,
  `AlgHom.rationalAffinoidPresheafMap`, `AlgHom.strongStructureSheafMap`,
  `AlgHom.strongStructureSheafToStrongAlgEquiv_strongStructureSheafMap`,
  `AlgHom.strongGlobalSectionsAlgEquiv_strongStructureSheafMap`,
  `AlgHom.strongStructureSheafMap_id`, `AlgHom.strongStructureSheafMap_comp`.
- `TauCeti.RationalSubdomain.strongRestrictHomeomorph`,
  `TauCeti.RationalSubdomain.strongRestrictStructureSheafIso`.
- `TauCeti.RationalSubdomain.boundaryExhaustionCover`,
  `TauCeti.RationalSubdomain.biUnion_boundaryExhaustionCover_eq_univ`, and non-admissibility /
  non-conservativity of classical points on `rationalGTopology`, `finestSlightlyFiner`, and
  `strongGTopology` for $T_1(K)$.
- `TauCeti.RationalSubdomain.isStrongAdmissibleOpen_openUnitDisc`,
  `TauCeti.RationalSubdomain.openUnitDiscStrongOpen`,
  `TauCeti.RationalSubdomain.strongGTopology_covers_openUnitDiscStrongOpen`.
- `TauCeti.not_isAffinoidAlgebra_ratFunc`.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace _root_.MvPowerSeries

/-! ### Strong functoriality of affinoid sites and structure sheaves -/
namespace AlgHom
open TauCeti TauCeti.RationalSubdomain
universe u
private theorem map_eqToHom_comp_symm {D : Type*} [Category D] {E : Type*} [Category E]
    (F : Dᵒᵖ ⥤ E) {X Y : D} (h : X = Y) :
    F.map (eqToHom h).op ≫ F.map (eqToHom h.symm).op = 𝟙 (F.obj (op Y)) := by
  rw [← F.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id, F.map_id]

private theorem map_eqToHom_injective {K : Type u} [CommRing K] {D : Type*} [Category D]
    (F : Dᵒᵖ ⥤ CommAlgCat.{u} K) {X Y : D} (h : X = Y) :
    Function.Injective (F.map (eqToHom h.symm).op) := fun x y hxy ↦
  let hinv := map_eqToHom_comp_symm F h.symm
  (congrArg (fun k ↦ k x) hinv).symm.trans
    ((congrArg (F.map (eqToHom h).op) hxy).trans (congrArg (fun k ↦ k y) hinv))

section StrongFunctoriality
variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B C : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing C] [Algebra K C] [hA : Fact (IsAffinoidAlgebra K A)]
  [hB : Fact (IsAffinoidAlgebra K B)] [hC : Fact (IsAffinoidAlgebra K C)]

/-- Continuous map of strong rational-affinoid $G$-topologies induced by $\varphi : A \to B$
[BGR, §9.1.4/2]. -/
@[expose] noncomputable def strongAffinoidMap (φ : A →ₐ[K] B) :
    (strongGTopology (K := K) (A := B)).ContinuousMap (strongGTopology (K := K) (A := A)) where
  toFun := hB.out.maximalSpectrumComap φ
  comap V := V.comap φ
  coe_comap' _ := by simp
  covers_comap {V S} hS := by
    rw [strongGTopology_covers_iff] at hS ⊢
    refine ⟨?_, ?_, fun D _ _ hD ψ hψ ↦ ?_⟩
    · rintro _ ⟨W, hW, rfl⟩ y hy
      rw [StrongAdmissibleOpen.mem_comap] at hy ⊢; exact hS.1 W hW hy
    · ext y
      simp only [Set.biUnion_image, Set.mem_iUnion, StrongAdmissibleOpen.coe_comap,
        Set.mem_preimage]
      simpa only [Set.mem_iUnion, exists_prop] using
        Set.ext_iff.mp hS.2.1 (hB.out.maximalSpectrumComap φ y)
    · obtain ⟨F, hFfin, hFu, hFr⟩ := hS.2.2 D (ψ.comp φ) fun z ↦ by
        rw [IsAffinoidAlgebra.maximalSpectrumComap_comp hB.out hD.out]
        exact (StrongAdmissibleOpen.mem_comap V φ _).mp (hψ z)
      exact ⟨F, hFfin, hFu, fun Y hY ↦ let ⟨W, hWS, hYW⟩ := hFr Y hY
        ⟨W.comap φ, ⟨W, hWS, rfl⟩, fun z hz ↦ by
          simpa [IsAffinoidAlgebra.maximalSpectrumComap_comp hB.out hD.out] using hYW hz⟩⟩

/-- Definitional formula for the underlying function of `strongAffinoidMap`. -/
theorem strongAffinoidMap_def (φ : A →ₐ[K] B) :
    ⇑φ.strongAffinoidMap = hB.out.maximalSpectrumComap φ := rfl

/-- Pointwise evaluation of `φ.strongAffinoidMap` agrees with `maximalSpectrumComap φ`. -/
@[simp, grind =] theorem strongAffinoidMap_apply (φ : A →ₐ[K] B) (y : MaximalSpectrum B) :
    φ.strongAffinoidMap y = hB.out.maximalSpectrumComap φ y := rfl

/-- Preimage of a strongly admissible open `V` under `φ.strongAffinoidMap` is `V.comap φ`. -/
@[simp] theorem strongAffinoidMap_comap (φ : A →ₐ[K] B) (V : StrongAdmissibleOpen K A) :
    φ.strongAffinoidMap.comap V = V.comap φ := rfl

/-- Action of `strongAffinoidMap.comap` on rational subdomains embedded via `toStrong`. -/
theorem strongAffinoidMap_comap_toStrong (φ : A →ₐ[K] B) (U : RationalSubdomain K A) :
    φ.strongAffinoidMap.comap (StrongAdmissibleOpen.toStrong U) =
      StrongAdmissibleOpen.toStrong (U.comap φ) := StrongAdmissibleOpen.comap_toStrong U φ

/-- The identity $K$-algebra homomorphism induces the identity continuous map on
`strongGTopology`. -/
@[simp] theorem strongAffinoidMap_id :
    (AlgHom.id K A).strongAffinoidMap = .id (strongGTopology (K := K) (A := A)) := by
  ext x; simp

/-- Contravariant functoriality of `strongAffinoidMap` under composition of $K$-algebra
homomorphisms. -/
@[simp] theorem strongAffinoidMap_comp (φ : A →ₐ[K] B) (ψ : B →ₐ[K] C) :
    (ψ.comp φ).strongAffinoidMap = φ.strongAffinoidMap.comp ψ.strongAffinoidMap := by
  ext z; simp [IsAffinoidAlgebra.maximalSpectrumComap_comp hB.out hC.out]

/-- Action of `φ.strongAffinoidMap.comapFunctor` on rational subdomains embedded via `toStrong`. -/
theorem comapFunctor_strong_toStrong (φ : A →ₐ[K] B) (U : RationalSubdomain K A) :
    φ.strongAffinoidMap.comapFunctor.obj (StrongAdmissibleOpen.toStrong U) =
      StrongAdmissibleOpen.toStrong (U.comap φ) := by
  rw [GTopology.ContinuousMap.comapFunctor_obj, strongAffinoidMap_comap,
    StrongAdmissibleOpen.comap_toStrong]

/-- Pullback natural transformation on rational coordinate presheaves induced by $\varphi$. -/
noncomputable def rationalAffinoidPresheafMap (φ : A →ₐ[K] B) :
    presheaf (K := K) (A := A) ⟶ φ.rationalAffinoidMap.comapFunctor.op ⋙ presheaf where
  app := fun ⟨U⟩ ↦
    CommAlgCat.ofHom ((AffinoidSubdomain.restrict (toAffinoidSubdomain_comap U φ).le).comp
      (U.toAffinoidSubdomain.comapSections φ)) ≫
    presheaf.map (eqToHom (by
      rw [GTopology.ContinuousMap.comapFunctor_obj, rationalAffinoidMap_comap])).op
  naturality := fun ⟨V⟩ ⟨U⟩ ⟨f⟩ ↦ CommAlgCat.hom_ext <|
    V.toAffinoidSubdomain.isAffinoidSubdomainMap.algHom_ext
      (φ.rationalAffinoidMap.comapFunctor.obj U).toAffinoidSubdomain.isAffinoidAlgebra <| by
    ext a
    change AffinoidSubdomain.restrict _ (AffinoidSubdomain.restrict _
        (U.toAffinoidSubdomain.comapSections φ (AffinoidSubdomain.restrict _
          (V.toAffinoidSubdomain.toSections a)))) =
      AffinoidSubdomain.restrict _ (AffinoidSubdomain.restrict _ (AffinoidSubdomain.restrict _
        (V.toAffinoidSubdomain.comapSections φ (V.toAffinoidSubdomain.toSections a))))
    simp

private noncomputable def strongPushSheaf (φ : A →ₐ[K] B) :
    Sheaf (strongGTopology (K := K) (A := A)).grothendieckTopology (CommAlgCat.{u} K) :=
  (φ.strongAffinoidMap.comapFunctor.sheafPushforwardContinuous (CommAlgCat.{u} K)
    (strongGTopology (K := K) (A := A)).grothendieckTopology
    (strongGTopology (K := K) (A := B)).grothendieckTopology).obj
    (strongStructureSheaf (K := K) (A := B))

private theorem strong_comap_comm (φ : A →ₐ[K] B) (U : RationalSubdomain K A) :
    φ.strongAffinoidMap.comapFunctor.obj
        ((strongToRationalId (K := K) (A := A)).comapFunctor.obj U) =
      (strongToRationalId (K := K) (A := B)).comapFunctor.obj
        (φ.rationalAffinoidMap.comapFunctor.obj U) := by
  simp only [GTopology.ContinuousMap.comapFunctor_obj, strongToRationalId_comap,
    strongAffinoidMap_comap, rationalAffinoidMap_comap, StrongAdmissibleOpen.comap_toStrong]

private noncomputable def strongStructureSheafMapAux (φ : A →ₐ[K] B) :
    rationalStructureSheaf (K := K) (A := A) ⟶
      (strongAlgSheafEquiv (K := K) (A := A)).inverse.obj (strongPushSheaf φ) :=
  ObjectProperty.homMk
    { app := fun U ↦ φ.rationalAffinoidPresheafMap.app U ≫
        (strongStructureSheafRestrictIso (K := K) (A := B)).inv.app
          (φ.rationalAffinoidMap.comapFunctor.op.obj U) ≫
        (strongStructureSheaf (K := K) (A := B)).obj.map (eqToHom (strong_comap_comm φ U.unop)).op
      naturality := fun V U f ↦ by
        let FB := (strongStructureSheaf (K := K) (A := B)).obj
        let rB := (strongStructureSheafRestrictIso (K := K) (A := B)).inv
        have hnat1 : presheaf.map f ≫ φ.rationalAffinoidPresheafMap.app U =
            φ.rationalAffinoidPresheafMap.app V ≫
              presheaf.map (φ.rationalAffinoidMap.comapFunctor.op.map f) :=
          φ.rationalAffinoidPresheafMap.naturality f
        have hnat2 : presheaf.map (φ.rationalAffinoidMap.comapFunctor.op.map f) ≫
              rB.app (φ.rationalAffinoidMap.comapFunctor.op.obj U) =
            rB.app (φ.rationalAffinoidMap.comapFunctor.op.obj V) ≫
              FB.map ((strongToRationalId (K := K) (A := B)).comapFunctor.op.map
                (φ.rationalAffinoidMap.comapFunctor.op.map f)) :=
          rB.naturality (φ.rationalAffinoidMap.comapFunctor.op.map f)
        have hcomm : FB.map ((strongToRationalId (K := K) (A := B)).comapFunctor.op.map
              (φ.rationalAffinoidMap.comapFunctor.op.map f)) ≫
            FB.map (eqToHom (strong_comap_comm φ U.unop)).op =
            FB.map (eqToHom (strong_comap_comm φ V.unop)).op ≫
            FB.map (φ.strongAffinoidMap.comapFunctor.op.map
              ((strongToRationalId (K := K) (A := A)).comapFunctor.op.map f)) := by
          rw [← FB.map_comp, ← FB.map_comp]; exact congrArg FB.map (Subsingleton.elim _ _)
        change presheaf.map f ≫ φ.rationalAffinoidPresheafMap.app U ≫
            rB.app (φ.rationalAffinoidMap.comapFunctor.op.obj U) ≫
            FB.map (eqToHom (strong_comap_comm φ U.unop)).op =
          (φ.rationalAffinoidPresheafMap.app V ≫
            rB.app (φ.rationalAffinoidMap.comapFunctor.op.obj V) ≫
            FB.map (eqToHom (strong_comap_comm φ V.unop)).op) ≫
          FB.map (φ.strongAffinoidMap.comapFunctor.op.map
            ((strongToRationalId (K := K) (A := A)).comapFunctor.op.map f))
        rw [← Category.assoc, hnat1, Category.assoc, ← Category.assoc (presheaf.map _), hnat2,
          Category.assoc, Category.assoc, hcomm]
        simp only [Category.assoc] }

/-- **Strong structure sheaf morphism** $\varphi^\sharp : \mathcal{O}^{\mathrm{str}}
\to \varphi_* \mathcal{O}^{\mathrm{str}}$. -/
noncomputable def strongStructureSheafMap (φ : A →ₐ[K] B) :
    (strongStructureSheaf (K := K) (A := A)).obj ⟶
      φ.strongAffinoidMap.comapFunctor.op ⋙ (strongStructureSheaf (K := K) (A := B)).obj :=
  let e := strongAlgSheafEquiv (K := K) (A := A)
  (e.functor.map (strongStructureSheafMapAux φ) ≫ e.counitIso.hom.app (strongPushSheaf φ)).hom

/-- On every $U \in \mathrm{Rat}(\mathrm{Sp}(A))$, `φ.strongStructureSheafMap` agrees with
`AffinoidSubdomain.comapSections φ` via `strongStructureSheafToStrongAlgEquiv`. -/
theorem strongStructureSheafToStrongAlgEquiv_strongStructureSheafMap (φ : A →ₐ[K] B)
    (U : RationalSubdomain K A)
    (s : (strongStructureSheaf (K := K) (A := A)).obj.obj (op (StrongAdmissibleOpen.toStrong U))) :
    strongStructureSheafToStrongAlgEquiv (U.comap φ)
        ((strongStructureSheaf (K := K) (A := B)).obj.map
          (eqToHom (comapFunctor_strong_toStrong φ U).symm).op
          (φ.strongStructureSheafMap.app (op (StrongAdmissibleOpen.toStrong U)) s)) =
      AffinoidSubdomain.restrict (toAffinoidSubdomain_comap U φ).le
        (U.toAffinoidSubdomain.comapSections φ (strongStructureSheafToStrongAlgEquiv U s)) := by
  let e := strongAlgSheafEquiv (K := K) (A := A)
  let FA := (strongStructureSheaf (K := K) (A := A)).obj
  let FB := (strongStructureSheaf (K := K) (A := B)).obj
  let rA := (strongStructureSheafRestrictIso (K := K) (A := A)).hom
  let rB := strongStructureSheafRestrictIso (K := K) (A := B)
  have hinv : e.inverse.map (e.functor.map (strongStructureSheafMapAux φ) ≫
      e.counitIso.hom.app (strongPushSheaf φ)) =
      e.unitIso.inv.app rationalStructureSheaf ≫ strongStructureSheafMapAux φ := by
    rw [Functor.map_comp, e.inv_fun_map, Category.assoc, Category.assoc, e.unit_inverse_comp,
      Category.comp_id]
  have hUA := comapFunctor_strongToRationalId_obj (K := K) (A := A) U
  have hUB : φ.rationalAffinoidMap.comapFunctor.obj U = U.comap φ := by
    rw [GTopology.ContinuousMap.comapFunctor_obj, rationalAffinoidMap_comap]
  have hUB' := comapFunctor_strongToRationalId_obj (K := K) (A := B) (U.comap φ)
  have hnat : φ.strongStructureSheafMap.app (op ((strongToRationalId (K := K)
        (A := A)).comapFunctor.obj U)) (FA.map (eqToHom hUA).op s) =
      FB.map (φ.strongAffinoidMap.comapFunctor.map (eqToHom hUA)).op
        (φ.strongStructureSheafMap.app (op (StrongAdmissibleOpen.toStrong U)) s) :=
    congrArg (fun k ↦ k s) (φ.strongStructureSheafMap.naturality (eqToHom hUA).op)
  have happ : φ.strongStructureSheafMap.app (op ((strongToRationalId (K := K)
        (A := A)).comapFunctor.obj U)) =
      rA.app (op U) ≫ φ.rationalAffinoidPresheafMap.app (op U) ≫
        rB.inv.app (op (φ.rationalAffinoidMap.comapFunctor.obj U)) ≫
        FB.map (eqToHom (strong_comap_comm φ U)).op :=
    congrArg (fun k ↦ k.hom.app (op U)) hinv
  have h1 : rB.hom.app (op (φ.rationalAffinoidMap.comapFunctor.obj U))
      (FB.map (eqToHom (strong_comap_comm φ U).symm).op
        (φ.strongStructureSheafMap.app (op ((strongToRationalId (K := K)
          (A := A)).comapFunctor.obj U)) (FA.map (eqToHom hUA).op s))) =
      φ.rationalAffinoidPresheafMap.app (op U) (rA.app (op U) (FA.map (eqToHom hUA).op s)) := by
    rw [happ]; simp only [ConcreteCategory.comp_apply]
    rw [← ConcreteCategory.comp_apply (FB.map (eqToHom (strong_comap_comm φ U)).op),
      map_eqToHom_comp_symm FB, ConcreteCategory.id_apply,
      ← ConcreteCategory.comp_apply (rB.inv.app (op _)), rB.inv_hom_id_app,
      ConcreteCategory.id_apply]
  have h2 := congrArg (presheaf.map (eqToHom hUB.symm).op) h1
  rw [hnat, ← ConcreteCategory.comp_apply (rB.hom.app _),
    ← rB.hom.naturality (eqToHom hUB.symm).op, ConcreteCategory.comp_apply] at h2
  have hlhs_hom : FB.map (eqToHom (comapFunctor_strong_toStrong φ U).symm).op ≫
        FB.map (eqToHom (congrArg op hUB'.symm)) =
      FB.map (φ.strongAffinoidMap.comapFunctor.map (eqToHom hUA)).op ≫
        FB.map (eqToHom (strong_comap_comm φ U).symm).op ≫
        FB.map ((strongToRationalId (K := K) (A := B)).comapFunctor.map (eqToHom hUB.symm)).op := by
    simp only [← FB.map_comp]; exact congrArg FB.map (Subsingleton.elim _ _)
  have hlhs : strongStructureSheafToStrongAlgEquiv (U.comap φ)
        (FB.map (eqToHom (comapFunctor_strong_toStrong φ U).symm).op
          (φ.strongStructureSheafMap.app (op (StrongAdmissibleOpen.toStrong U)) s)) =
      rB.hom.app (op (U.comap φ))
        (((strongToRationalId (K := K) (A := B)).comapFunctor.op ⋙ FB).map (eqToHom hUB.symm).op
          (FB.map (eqToHom (strong_comap_comm φ U).symm).op
            (FB.map (φ.strongAffinoidMap.comapFunctor.map (eqToHom hUA)).op
              (φ.strongStructureSheafMap.app (op (StrongAdmissibleOpen.toStrong U)) s)))) := by
    rw [strongStructureSheafToStrongAlgEquiv_apply]
    exact congrArg (rB.hom.app (op (U.comap φ))) <| congrArg
      (fun k ↦ k (φ.strongStructureSheafMap.app (op (StrongAdmissibleOpen.toStrong U)) s)) hlhs_hom
  let g : presheaf.obj (op U) ⟶ presheaf.obj (op (U.comap φ)) :=
    CommAlgCat.ofHom ((AffinoidSubdomain.restrict (toAffinoidSubdomain_comap U φ).le).comp
      (U.toAffinoidSubdomain.comapSections φ))
  have hrhs_hom : φ.rationalAffinoidPresheafMap.app (op U) ≫
        presheaf.map (eqToHom hUB.symm).op = g := by
    change (g ≫ presheaf.map (eqToHom hUB).op) ≫ presheaf.map (eqToHom hUB.symm).op = g
    rw [Category.assoc, map_eqToHom_comp_symm presheaf hUB, Category.comp_id]
  have hrhs : presheaf.map (eqToHom hUB.symm).op (φ.rationalAffinoidPresheafMap.app (op U)
      (rA.app (op U) (FA.map (eqToHom hUA).op s))) =
      AffinoidSubdomain.restrict (toAffinoidSubdomain_comap U φ).le
        (U.toAffinoidSubdomain.comapSections φ (strongStructureSheafToStrongAlgEquiv U s)) := by
    rw [strongStructureSheafToStrongAlgEquiv_apply, ← ConcreteCategory.comp_apply, hrhs_hom]
    exact congrArg (fun k ↦ AffinoidSubdomain.restrict (toAffinoidSubdomain_comap U φ).le
      (U.toAffinoidSubdomain.comapSections φ (rA.app (op U) (FA.map k s)))) (Subsingleton.elim _ _)
  exact hlhs.trans (h2.trans hrhs)

/-- On global sections, `φ.strongStructureSheafMap` recovers $\varphi : A \to B$. -/
theorem strongGlobalSectionsAlgEquiv_strongStructureSheafMap (φ : A →ₐ[K] B)
    (s : (strongStructureSheaf (K := K) (A := A)).obj.obj (op ⊤)) :
    strongGlobalSectionsAlgEquiv
        ((strongStructureSheaf (K := K) (A := B)).obj.map
          (eqToHom (by rw [GTopology.ContinuousMap.comapFunctor_obj, strongAffinoidMap_comap]
                       ext y; simp :
            φ.strongAffinoidMap.comapFunctor.obj (⊤ : StrongAdmissibleOpen K A) = ⊤).symm).op
          (φ.strongStructureSheafMap.app (op ⊤) s)) =
      φ (strongGlobalSectionsAlgEquiv s) := by
  let FA := (strongStructureSheaf (K := K) (A := A)).obj
  let FB := (strongStructureSheaf (K := K) (A := B)).obj
  have htop : (⊤ : RationalSubdomain K A).comap φ = ⊤ := by ext y; simp
  have h1 := strongStructureSheafToStrongAlgEquiv_map (h := htop.ge)
    (FB.map (eqToHom (comapFunctor_strong_toStrong φ ⊤).symm).op
      (φ.strongStructureSheafMap.app (op (StrongAdmissibleOpen.toStrong ⊤))
        (FA.map (eqToHom StrongAdmissibleOpen.toStrong_top).op s)))
  rw [strongStructureSheafToStrongAlgEquiv_strongStructureSheafMap] at h1
  have hnat : φ.strongStructureSheafMap.app (op (StrongAdmissibleOpen.toStrong ⊤))
        (FA.map (eqToHom StrongAdmissibleOpen.toStrong_top).op s) =
      FB.map (φ.strongAffinoidMap.comapFunctor.map
          (eqToHom StrongAdmissibleOpen.toStrong_top)).op
        (φ.strongStructureSheafMap.app (op ⊤) s) :=
    congrArg (fun k ↦ k s)
      (φ.strongStructureSheafMap.naturality (eqToHom StrongAdmissibleOpen.toStrong_top).op)
  have htop' : φ.strongAffinoidMap.comapFunctor.obj (⊤ : StrongAdmissibleOpen K A) = ⊤ := by
    rw [GTopology.ContinuousMap.comapFunctor_obj, strongAffinoidMap_comap]; ext y; simp
  have hB_hom : FB.map (eqToHom htop'.symm).op ≫
        FB.map (eqToHom StrongAdmissibleOpen.toStrong_top).op =
      FB.map (φ.strongAffinoidMap.comapFunctor.map (eqToHom StrongAdmissibleOpen.toStrong_top)).op ≫
        FB.map (eqToHom (comapFunctor_strong_toStrong φ ⊤).symm).op ≫
        FB.map (homOfLE (StrongAdmissibleOpen.toStrong_le_iff.mpr htop.ge)).op := by
    simp only [← FB.map_comp]; exact congrArg FB.map (Subsingleton.elim _ _)
  have hB : strongStructureSheafToStrongAlgEquiv (⊤ : RationalSubdomain K B)
      (FB.map (eqToHom StrongAdmissibleOpen.toStrong_top).op
        (FB.map (eqToHom htop'.symm).op (φ.strongStructureSheafMap.app (op ⊤) s))) =
      AffinoidSubdomain.restrict (toAffinoidSubdomain.monotone htop.ge)
        (AffinoidSubdomain.restrict (toAffinoidSubdomain_comap ⊤ φ).le
          ((⊤ : RationalSubdomain K A).toAffinoidSubdomain.comapSections φ
            (strongStructureSheafToStrongAlgEquiv (⊤ : RationalSubdomain K A)
              (FA.map (eqToHom StrongAdmissibleOpen.toStrong_top).op s)))) := by
    rw [← h1, hnat]
    exact congrArg (strongStructureSheafToStrongAlgEquiv ⊤) <|
      congrArg (fun k ↦ k (φ.strongStructureSheafMap.app (op ⊤) s)) hB_hom
  have ha : strongStructureSheafToStrongAlgEquiv (⊤ : RationalSubdomain K A)
      (FA.map (eqToHom StrongAdmissibleOpen.toStrong_top).op s) =
      (⊤ : RationalSubdomain K A).toAffinoidSubdomain.toSections
        (strongGlobalSectionsAlgEquiv s) :=
    globalSectionsAlgEquiv.injective (by
      rw [globalSectionsAlgEquiv_toSections, strongGlobalSectionsAlgEquiv_apply])
  rw [strongGlobalSectionsAlgEquiv_apply, hB, ha, AffinoidSubdomain.comapSections_toSections,
    AffinoidSubdomain.restrict_toSections, AffinoidSubdomain.restrict_toSections,
    globalSectionsAlgEquiv_toSections]

/-- Functoriality on identity: `(AlgHom.id K A).strongStructureSheafMap` is the identity. -/
@[simp] theorem strongStructureSheafMap_id :
    (AlgHom.id K A).strongStructureSheafMap =
      eqToHom (by rw [strongAffinoidMap_id, GTopology.ContinuousMap.comapFunctor_id]; rfl) := by
  refine strongStructureSheaf_hom_ext (F := strongPushSheaf (AlgHom.id K A)) fun U ↦ ?_
  let FA := (strongStructureSheaf (K := K) (A := A)).obj
  apply CommAlgCat.hom_ext; apply AlgHom.ext; intro s
  have hobj := comapFunctor_strong_toStrong (AlgHom.id K A) U
  apply ((strongStructureSheafToStrongAlgEquiv (U.comap (AlgHom.id K A))).injective).comp
    (map_eqToHom_injective FA hobj)
  change strongStructureSheafToStrongAlgEquiv (U.comap (AlgHom.id K A))
      (FA.map (eqToHom hobj.symm).op
        ((AlgHom.id K A).strongStructureSheafMap.app (op (StrongAdmissibleOpen.toStrong U)) s)) =
    strongStructureSheafToStrongAlgEquiv (U.comap (AlgHom.id K A))
      (FA.map (eqToHom hobj.symm).op ((eqToHom (by
        rw [strongAffinoidMap_id, GTopology.ContinuousMap.comapFunctor_id]; rfl :
        FA = (AlgHom.id K A).strongAffinoidMap.comapFunctor.op ⋙ FA)).app
        (op (StrongAdmissibleOpen.toStrong U)) s))
  rw [strongStructureSheafToStrongAlgEquiv_strongStructureSheafMap]
  have hcomp : ((AffinoidSubdomain.restrict (toAffinoidSubdomain_comap U (AlgHom.id K A)).le).comp
      (U.toAffinoidSubdomain.comapSections (AlgHom.id K A))) =
      AffinoidSubdomain.restrict (toAffinoidSubdomain.monotone (RationalSubdomain.comap_id U).le) :=
    U.toAffinoidSubdomain.isAffinoidSubdomainMap.algHom_ext
      (U.comap (AlgHom.id K A)).toAffinoidSubdomain.isAffinoidAlgebra (by ext a; simp)
  rw [← AlgHom.comp_apply, hcomp, ← strongStructureSheafToStrongAlgEquiv_map
    (U := U.comap (AlgHom.id K A)) (V := U) (RationalSubdomain.comap_id U).le s]; congr 1
  have hle : (homOfLE (StrongAdmissibleOpen.toStrong_le_iff.mpr
      (RationalSubdomain.comap_id U).le)).op =
      eqToHom (congrArg (fun V : RationalSubdomain K A ↦ op (StrongAdmissibleOpen.toStrong V))
        (RationalSubdomain.comap_id U).symm) := Subsingleton.elim _ _
  rw [hle, eqToHom_map, eqToHom_app, eqToHom_op, eqToHom_map,
    ← ConcreteCategory.comp_apply, eqToHom_trans]

/-- Contravariant functoriality on composition for `strongStructureSheafMap`. -/
theorem strongStructureSheafMap_comp (φ : A →ₐ[K] B) (ψ : B →ₐ[K] C) :
    (ψ.comp φ).strongStructureSheafMap =
      φ.strongStructureSheafMap ≫
        Functor.whiskerLeft φ.strongAffinoidMap.comapFunctor.op ψ.strongStructureSheafMap ≫
        eqToHom (by
          rw [strongAffinoidMap_comp, GTopology.ContinuousMap.comapFunctor_comp]; rfl) := by
  refine strongStructureSheaf_hom_ext (F := strongPushSheaf (ψ.comp φ)) fun U ↦ ?_
  let FB := (strongStructureSheaf (K := K) (A := B)).obj
  let FC := (strongStructureSheaf (K := K) (A := C)).obj
  apply CommAlgCat.hom_ext; apply AlgHom.ext; intro s
  have hobj := comapFunctor_strong_toStrong (ψ.comp φ) U
  have hobjφ := comapFunctor_strong_toStrong φ U
  have hobjψ := comapFunctor_strong_toStrong ψ (U.comap φ)
  apply ((strongStructureSheafToStrongAlgEquiv (U.comap (ψ.comp φ))).injective).comp
    (map_eqToHom_injective FC hobj)
  change strongStructureSheafToStrongAlgEquiv (U.comap (ψ.comp φ))
      (FC.map (eqToHom hobj.symm).op
        ((ψ.comp φ).strongStructureSheafMap.app (op (StrongAdmissibleOpen.toStrong U)) s)) =
    strongStructureSheafToStrongAlgEquiv (U.comap (ψ.comp φ))
      (FC.map (eqToHom hobj.symm).op ((eqToHom (by
        rw [strongAffinoidMap_comp, GTopology.ContinuousMap.comapFunctor_comp]; rfl :
        φ.strongAffinoidMap.comapFunctor.op ⋙ ψ.strongAffinoidMap.comapFunctor.op ⋙ FC =
        (ψ.comp φ).strongAffinoidMap.comapFunctor.op ⋙ FC)).app
        (op (StrongAdmissibleOpen.toStrong U))
        (ψ.strongStructureSheafMap.app (op (φ.strongAffinoidMap.comapFunctor.obj
          (StrongAdmissibleOpen.toStrong U)))
          (φ.strongStructureSheafMap.app (op (StrongAdmissibleOpen.toStrong U)) s))))
  rw [strongStructureSheafToStrongAlgEquiv_strongStructureSheafMap]
  have h1 := strongStructureSheafToStrongAlgEquiv_strongStructureSheafMap ψ (U.comap φ)
    (FB.map (eqToHom hobjφ.symm).op
      (φ.strongStructureSheafMap.app (op (StrongAdmissibleOpen.toStrong U)) s))
  rw [strongStructureSheafToStrongAlgEquiv_strongStructureSheafMap φ U s] at h1
  have h2 := strongStructureSheafToStrongAlgEquiv_map
    (U := U.comap (ψ.comp φ)) (V := (U.comap φ).comap ψ) (RationalSubdomain.comap_comp U φ ψ).le
    (FC.map (eqToHom hobjψ.symm).op
      (ψ.strongStructureSheafMap.app (op (StrongAdmissibleOpen.toStrong (U.comap φ)))
        (FB.map (eqToHom hobjφ.symm).op
          (φ.strongStructureSheafMap.app (op (StrongAdmissibleOpen.toStrong U)) s))))
  rw [h1] at h2
  have heq : (AffinoidSubdomain.restrict (toAffinoidSubdomain_comap U (ψ.comp φ)).le).comp
      (U.toAffinoidSubdomain.comapSections (ψ.comp φ)) =
      ((AffinoidSubdomain.restrict (toAffinoidSubdomain.monotone
          (RationalSubdomain.comap_comp U φ ψ).le)).comp
        (AffinoidSubdomain.restrict (toAffinoidSubdomain_comap (U.comap φ) ψ).le)).comp
        (((U.comap φ).toAffinoidSubdomain.comapSections ψ).comp
          ((AffinoidSubdomain.restrict (toAffinoidSubdomain_comap U φ).le).comp
            (U.toAffinoidSubdomain.comapSections φ))) :=
    U.toAffinoidSubdomain.isAffinoidSubdomainMap.algHom_ext
      (U.comap (ψ.comp φ)).toAffinoidSubdomain.isAffinoidAlgebra (by ext a; simp)
  rw [← AlgHom.comp_apply, heq]; simp only [AlgHom.comp_apply]; rw [← h2]; congr 1
  have hnatψ : ψ.strongStructureSheafMap.app (op (StrongAdmissibleOpen.toStrong (U.comap φ)))
        (FB.map (eqToHom hobjφ.symm).op
          (φ.strongStructureSheafMap.app (op (StrongAdmissibleOpen.toStrong U)) s)) =
      FC.map (ψ.strongAffinoidMap.comapFunctor.map (eqToHom hobjφ.symm)).op
        (ψ.strongStructureSheafMap.app (op (φ.strongAffinoidMap.comapFunctor.obj
          (StrongAdmissibleOpen.toStrong U)))
          (φ.strongStructureSheafMap.app (op (StrongAdmissibleOpen.toStrong U)) s)) :=
    congrArg (fun k ↦ k (φ.strongStructureSheafMap.app (op (StrongAdmissibleOpen.toStrong U)) s))
      (ψ.strongStructureSheafMap.naturality (eqToHom hobjφ.symm).op)
  rw [hnatψ]
  have hle : (homOfLE (StrongAdmissibleOpen.toStrong_le_iff.mpr
      (RationalSubdomain.comap_comp U φ ψ).le)).op =
      eqToHom (congrArg (fun V : RationalSubdomain K C ↦ op (StrongAdmissibleOpen.toStrong V))
        (RationalSubdomain.comap_comp U φ ψ).symm) := Subsingleton.elim _ _
  have hmap_eq : (ψ.strongAffinoidMap.comapFunctor.map (eqToHom hobjφ.symm)).op =
      eqToHom (congrArg (fun V ↦ op (ψ.strongAffinoidMap.comapFunctor.obj V)) hobjφ) :=
    Subsingleton.elim _ _
  generalize ψ.strongStructureSheafMap.app (op (φ.strongAffinoidMap.comapFunctor.obj
    (StrongAdmissibleOpen.toStrong U)))
    (φ.strongStructureSheafMap.app (op (StrongAdmissibleOpen.toStrong U)) s) = x
  rw [hle, hmap_eq, eqToHom_app, eqToHom_op, eqToHom_op, eqToHom_map, eqToHom_map, eqToHom_map,
    eqToHom_map]
  simp only [← ConcreteCategory.comp_apply, eqToHom_trans]
end StrongFunctoriality
end AlgHom

/-! ### Rational open subspaces, boundary exhaustion, open unit disc, and $K(t)$ -/
namespace TauCeti.RationalSubdomain
universe u
private theorem isIso_of_algEquiv {K : Type u} [CommRing K] {R S : CommAlgCat.{u} K}
    (e : (R : Type u) ≃ₐ[K] (S : Type u)) :
    IsIso (CommAlgCat.ofHom e.toAlgHom : R ⟶ S) :=
  ⟨CommAlgCat.ofHom e.symm.toAlgHom, by ext x; exact e.symm_apply_apply x,
    by ext x; exact e.apply_symm_apply x⟩

section RationalOpenSubspace
variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type u} [CommRing A] [Algebra K A] [hA : Fact (IsAffinoidAlgebra K A)]
private theorem exists_lift_of_subset_image (U : RationalSubdomain K A)
    {S : Set (MaximalSpectrum U.toAffinoidSubdomain.sections)}
    {C : Type u} [CommRing C] [Algebra K C] [hC : Fact (IsAffinoidAlgebra K C)]
    (ψ : A →ₐ[K] C) (hψ : ∀ z, hC.out.maximalSpectrumComap ψ z ∈
      U.toAffinoidSubdomain.isAffinoidAlgebra.maximalSpectrumComap
        U.toAffinoidSubdomain.toSections '' S) :
    ∃ χ : U.toAffinoidSubdomain.sections →ₐ[K] C,
      χ.comp U.toAffinoidSubdomain.toSections = ψ ∧
      (∀ z, U.toAffinoidSubdomain.isAffinoidAlgebra.maximalSpectrumComap
        U.toAffinoidSubdomain.toSections (hC.out.maximalSpectrumComap χ z) =
        hC.out.maximalSpectrumComap ψ z) ∧ (∀ z, hC.out.maximalSpectrumComap χ z ∈ S) := by
  have hψU : Set.range (hC.out.maximalSpectrumComap ψ) ⊆ (U.toAffinoidSubdomain : Set _) := by
    rintro _ ⟨z, rfl⟩; obtain ⟨y, -, hy⟩ := hψ z
    exact hy ▸ U.toAffinoidSubdomain.isAffinoidSubdomainMap.range_maximalSpectrumComap_subset
      ⟨y, rfl⟩
  let χ := U.toAffinoidSubdomain.isAffinoidSubdomainMap.lift hC.out ψ hψU
  have hχ_comp := U.toAffinoidSubdomain.isAffinoidSubdomainMap.lift_comp hC.out ψ hψU
  have hcomp (z : MaximalSpectrum C) :
      U.toAffinoidSubdomain.isAffinoidAlgebra.maximalSpectrumComap
        U.toAffinoidSubdomain.toSections (hC.out.maximalSpectrumComap χ z) =
        hC.out.maximalSpectrumComap ψ z := by
    have h1 := congr_fun (IsAffinoidAlgebra.maximalSpectrumComap_comp
      U.toAffinoidSubdomain.isAffinoidAlgebra hC.out U.toAffinoidSubdomain.toSections χ) z
    rw [hχ_comp] at h1; exact h1.symm
  refine ⟨χ, hχ_comp, hcomp, fun z ↦ let ⟨y, hyS, hy⟩ := hψ z; ?_⟩
  rwa [U.toAffinoidSubdomain.isAffinoidSubdomainMap.maximalSpectrumComap_injective hA.out
    ((hcomp z).trans hy.symm)]

private theorem isStrongAdmissibleOpen_image_toSections (U : RationalSubdomain K A)
    (W : StrongAdmissibleOpen K U.toAffinoidSubdomain.sections) :
    IsStrongAdmissibleOpen K
      (U.toAffinoidSubdomain.isAffinoidAlgebra.maximalSpectrumComap
        U.toAffinoidSubdomain.toSections '' (W : Set _)) := by
  obtain ⟨R, hRu, hRref⟩ := (isStrongAdmissibleOpen_def _).mp W.isStrongAdmissibleOpen
  have hRu' : (⋃ Y ∈ R, (Y : Set (MaximalSpectrum U.toAffinoidSubdomain.sections))) =
      (W : Set _) := hRu
  rw [isStrongAdmissibleOpen_def]
  refine ⟨U.mapSubdomain '' R, ?_, fun C _ _ hC ψ hψ ↦ ?_⟩
  · ext x; simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
    exact ⟨fun ⟨_, ⟨Y, hYR, rfl⟩, hx⟩ ↦ let ⟨y, hyY, hy⟩ := (coe_mapSubdomain U Y) ▸ hx
        ⟨y, hRu' ▸ Set.mem_biUnion hYR hyY, hy⟩,
      fun ⟨y, hyW, hy⟩ ↦ let ⟨Y, hYR, hyY⟩ := Set.mem_iUnion₂.mp (hRu'.symm ▸ hyW)
        ⟨U.mapSubdomain Y, ⟨Y, hYR, rfl⟩, (coe_mapSubdomain U Y).symm ▸ ⟨y, hyY, hy⟩⟩⟩
  · obtain ⟨χ, -, hcomp, hχW⟩ := exists_lift_of_subset_image U ψ hψ
    obtain ⟨F, hFfin, hFu, hFr⟩ := hRref C χ hχW
    exact ⟨F, hFfin, hFu, fun Z hZ ↦ let ⟨Y, hYR, hZY⟩ := hFr Z hZ
      ⟨U.mapSubdomain Y, ⟨Y, hYR, rfl⟩, fun z hz ↦ by
        rw [mem_comap, ← SetLike.mem_coe, coe_mapSubdomain]
        exact ⟨hC.out.maximalSpectrumComap χ z, (mem_comap Y χ z).mp (hZY hz), hcomp z⟩⟩⟩

private theorem mem_toAffinoidSubdomain_of_mem_setEmbedding (U : RationalSubdomain K A)
    {x : MaximalSpectrum A}
    (hx : x ∈ StrongAdmissibleOpen.setEmbedding (StrongAdmissibleOpen.toStrong U)) :
    x ∈ (U.toAffinoidSubdomain : Set (MaximalSpectrum A)) := by
  rw [StrongAdmissibleOpen.setEmbedding_apply, StrongAdmissibleOpen.coe_toStrong] at hx
  exact (coe_toAffinoidSubdomain U).symm ▸ hx

/-- **Rational open subspace $G$-homeomorphism**: for every $U \in \mathrm{Rat}(\mathrm{Sp}(A))$,
$\iota_U^* : \mathrm{Sp}(\mathcal{O}(U)) \xrightarrow{\sim} U$ is a homeomorphism of strong
$G$-topologies. -/
noncomputable def strongRestrictHomeomorph (U : RationalSubdomain K A) :
    PaperLib.GTopology.Homeomorph
      (strongGTopology (K := K) (A := U.toAffinoidSubdomain.sections))
      ((strongGTopology (K := K) (A := A)).restrict (StrongAdmissibleOpen.toStrong U)) where
  toContinuousMap := (U.toAffinoidSubdomain.toSections).strongAffinoidMap.codRestrict
    (U := StrongAdmissibleOpen.toStrong U) (fun y ↦ by
      rw [AlgHom.strongAffinoidMap_apply, StrongAdmissibleOpen.setEmbedding_apply,
        StrongAdmissibleOpen.coe_toStrong]
      exact range_toSections_subset U y)
  invContinuousMap :=
    { toFun := fun x ↦
        (U.toAffinoidSubdomain.isAffinoidSubdomainMap.maximalSpectrumEquiv hA.out).symm
          ⟨x.1, mem_toAffinoidSubdomain_of_mem_setEmbedding U x.2⟩
      comap := fun W ↦ ⟨⟨_, isStrongAdmissibleOpen_image_toSections U W⟩, fun _ ⟨y, _, hy⟩ ↦ by
        rw [StrongAdmissibleOpen.mem_toStrong]; exact hy ▸ range_toSections_subset U y⟩
      coe_comap' := fun W ↦ by
        ext ⟨x, hx⟩; simp only [GTopology.restrictEmbedding_apply, Set.mem_preimage,
          StrongAdmissibleOpen.setEmbedding_apply]
        have hx' := mem_toAffinoidSubdomain_of_mem_setEmbedding U hx
        change (∃ y ∈ W, U.toAffinoidSubdomain.isAffinoidAlgebra.maximalSpectrumComap
          U.toAffinoidSubdomain.toSections y = x) ↔
          (U.toAffinoidSubdomain.isAffinoidSubdomainMap.maximalSpectrumEquiv hA.out).symm
            ⟨x, hx'⟩ ∈ W
        refine ⟨fun ⟨y, hyW, hyx⟩ ↦ ?_, fun h ↦ ⟨_, h, ?_⟩⟩
        · have heq : (U.toAffinoidSubdomain.isAffinoidSubdomainMap.maximalSpectrumEquiv hA.out) y =
              ⟨x, hx'⟩ := Subtype.ext ((IsAffinoidSubdomainMap.coe_maximalSpectrumEquiv _ _ y).trans
            hyx)
          rwa [← heq, Equiv.symm_apply_apply]
        · rw [← IsAffinoidSubdomainMap.coe_maximalSpectrumEquiv]
          exact congrArg Subtype.val
            ((U.toAffinoidSubdomain.isAffinoidSubdomainMap.maximalSpectrumEquiv
              hA.out).apply_symm_apply ⟨x, hx'⟩)
      covers_comap := fun {W S} hS ↦ by
        rw [strongGTopology_covers_iff] at hS
        rw [GTopology.restrict_covers_iff, strongGTopology_covers_iff]
        refine ⟨by rintro _ ⟨_, ⟨Z, hZS, rfl⟩, rfl⟩ _ ⟨y, hyZ, rfl⟩; exact ⟨y, hS.1 Z hZS hyZ, rfl⟩,
          ?_, fun C _ _ hC ψ hψ ↦ ?_⟩
        · ext x; simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
          exact ⟨fun ⟨_, ⟨_, ⟨Z, hZS, rfl⟩, rfl⟩, y, hyZ, hy⟩ ↦
              ⟨y, hS.2.1 ▸ Set.mem_biUnion hZS hyZ, hy⟩,
            fun ⟨y, hyW, hy⟩ ↦ let ⟨Z, hZS, hyZ⟩ := Set.mem_iUnion₂.mp (hS.2.1.symm ▸ hyW)
              ⟨_, ⟨_, ⟨Z, hZS, rfl⟩, rfl⟩, y, hyZ, hy⟩⟩
        · obtain ⟨χ, -, hcomp, hχW⟩ := exists_lift_of_subset_image U ψ hψ
          obtain ⟨F, hFfin, hFu, hFr⟩ := hS.2.2 C χ hχW
          exact ⟨F, hFfin, hFu, fun Y hY ↦ let ⟨Z, hZS, hYZ⟩ := hFr Y hY
            ⟨_, ⟨_, ⟨Z, hZS, rfl⟩, rfl⟩, fun z hz ↦
              ⟨hC.out.maximalSpectrumComap χ z, hYZ hz, hcomp z⟩⟩⟩ }
  left_inv y := by
    let p := (U.toAffinoidSubdomain.toSections).strongAffinoidMap.codRestrict
      (U := StrongAdmissibleOpen.toStrong U) (fun z ↦ by
        rw [AlgHom.strongAffinoidMap_apply, StrongAdmissibleOpen.setEmbedding_apply,
          StrongAdmissibleOpen.coe_toStrong]
        exact range_toSections_subset U z) y
    have heq : (⟨p.1, mem_toAffinoidSubdomain_of_mem_setEmbedding U p.2⟩ :
        (U.toAffinoidSubdomain : Set (MaximalSpectrum A))) =
        U.toAffinoidSubdomain.isAffinoidSubdomainMap.maximalSpectrumEquiv hA.out y :=
      Subtype.ext ((by rw [GTopology.ContinuousMap.coe_codRestrict_apply,
        AlgHom.strongAffinoidMap_apply] : p.1 = _).trans
        (IsAffinoidSubdomainMap.coe_maximalSpectrumEquiv _ _ y).symm)
    change (U.toAffinoidSubdomain.isAffinoidSubdomainMap.maximalSpectrumEquiv hA.out).symm
      ⟨p.1, mem_toAffinoidSubdomain_of_mem_setEmbedding U p.2⟩ = y
    rw [heq, Equiv.symm_apply_apply]
  right_inv x := Subtype.ext (by
    rw [GTopology.ContinuousMap.coe_codRestrict_apply, AlgHom.strongAffinoidMap_apply]
    change U.toAffinoidSubdomain.isAffinoidAlgebra.maximalSpectrumComap
      U.toAffinoidSubdomain.toSections
      ((U.toAffinoidSubdomain.isAffinoidSubdomainMap.maximalSpectrumEquiv hA.out).symm
        ⟨x.1, mem_toAffinoidSubdomain_of_mem_setEmbedding U x.2⟩) = x.1
    rw [← IsAffinoidSubdomainMap.coe_maximalSpectrumEquiv
      U.toAffinoidSubdomain.isAffinoidSubdomainMap hA.out]
    exact congrArg Subtype.val
      ((U.toAffinoidSubdomain.isAffinoidSubdomainMap.maximalSpectrumEquiv hA.out).apply_symm_apply
        ⟨x.1, mem_toAffinoidSubdomain_of_mem_setEmbedding U x.2⟩))

/-- The underlying point in $\mathrm{Sp}(A)$ of `strongRestrictHomeomorph U y` is the image of `y`
under `maximalSpectrumComap` of the subdomain structure map `U.toAffinoidSubdomain.toSections`. -/
@[simp] theorem coe_strongRestrictHomeomorph_apply (U : RationalSubdomain K A)
    (y : MaximalSpectrum U.toAffinoidSubdomain.sections) :
    ((strongRestrictHomeomorph U y : StrongAdmissibleOpen.setEmbedding
        (StrongAdmissibleOpen.toStrong U)) : MaximalSpectrum A) =
      U.toAffinoidSubdomain.isAffinoidAlgebra.maximalSpectrumComap
        U.toAffinoidSubdomain.toSections y :=
  GTopology.ContinuousMap.coe_codRestrict_apply _ _ y

private theorem isIso_comapSections_mapSubdomain (U : RationalSubdomain K A)
    (W : RationalSubdomain K U.toAffinoidSubdomain.sections) :
    IsIso (CommAlgCat.ofHom ((AffinoidSubdomain.restrict
        (toAffinoidSubdomain_comap (U.mapSubdomain W) U.toAffinoidSubdomain.toSections).le).comp
      ((U.mapSubdomain W).toAffinoidSubdomain.comapSections
        U.toAffinoidSubdomain.toSections))) := by
  have heq_sub : ((U.mapSubdomain W).comap U.toAffinoidSubdomain.toSections).toAffinoidSubdomain =
      W.toAffinoidSubdomain := congrArg toAffinoidSubdomain (by
    ext y; rw [mem_comap, ← SetLike.mem_coe, coe_mapSubdomain]
    exact ⟨fun ⟨z, hzW, hz⟩ ↦ by
      rwa [← U.toAffinoidSubdomain.isAffinoidSubdomainMap.maximalSpectrumComap_injective hA.out hz],
      fun hy ↦ ⟨y, SetLike.mem_coe.mpr hy, rfl⟩⟩)
  have hsub_map : IsAffinoidSubdomainMap
      (W.toAffinoidSubdomain.toSections.comp U.toAffinoidSubdomain.toSections)
      ((U.mapSubdomain W).toAffinoidSubdomain : Set (MaximalSpectrum A)) := by
    rw [coe_toAffinoidSubdomain, coe_mapSubdomain]
    simpa only [coe_toAffinoidSubdomain] using
      U.toAffinoidSubdomain.isAffinoidSubdomainMap.comp hA.out
        W.toAffinoidSubdomain.isAffinoidSubdomainMap
  let eW := ((U.mapSubdomain W).toAffinoidSubdomain.sectionsAlgEquiv hsub_map).trans
    (CommAlgCat.algEquivOfIso (AffinoidSubdomain.presheaf.mapIso (eqToIso heq_sub).op))
  have hmap : (AffinoidSubdomain.restrict
        (toAffinoidSubdomain_comap (U.mapSubdomain W) U.toAffinoidSubdomain.toSections).le).comp
      ((U.mapSubdomain W).toAffinoidSubdomain.comapSections U.toAffinoidSubdomain.toSections) =
      eW.toAlgHom := by
    apply (U.mapSubdomain W).toAffinoidSubdomain.isAffinoidSubdomainMap.algHom_ext
      ((U.mapSubdomain W).comap
        U.toAffinoidSubdomain.toSections).toAffinoidSubdomain.isAffinoidAlgebra
    ext a
    simp only [AlgHom.comp_apply, AffinoidSubdomain.comapSections_toSections,
      AffinoidSubdomain.restrict_toSections]
    change _ = AffinoidSubdomain.restrict heq_sub.le
      ((U.mapSubdomain W).toAffinoidSubdomain.sectionsAlgEquiv hsub_map
        ((U.mapSubdomain W).toAffinoidSubdomain.toSections a))
    rw [(U.mapSubdomain W).toAffinoidSubdomain.sectionsAlgEquiv_toSections hsub_map a,
      AlgHom.comp_apply, AffinoidSubdomain.restrict_toSections]
  rw [hmap]; exact isIso_of_algEquiv eW

/-- **Rational open subspace structure-sheaf isomorphism**: restricting
$\mathcal{O}_{\mathrm{Sp}(A)}^{\mathrm{str}}$ to $U \in \mathrm{Rat}(\mathrm{Sp}(A))$ yields a
canonical isomorphism with the pushforward of
$\mathcal{O}_{\mathrm{Sp}(\mathcal{O}(U))}^{\mathrm{str}}$ along `strongRestrictHomeomorph U`. -/
noncomputable def strongRestrictStructureSheafIso (U : RationalSubdomain K A) :
    (GTopology.iicFunctor (StrongAdmissibleOpen.toStrong U)).op ⋙
        (strongStructureSheaf (K := K) (A := A)).obj ≅
      (strongRestrictHomeomorph U).toContinuousMap.comapFunctor.op ⋙
        (strongStructureSheaf (K := K) (A := U.toAffinoidSubdomain.sections)).obj := by
  let ιU := U.toAffinoidSubdomain.toSections
  let eU := strongRestrictHomeomorph U
  let FA := (strongStructureSheaf (K := K) (A := A)).obj
  let FU := (strongStructureSheaf (K := K) (A := U.toAffinoidSubdomain.sections)).obj
  have hfun : (GTopology.iicFunctor (StrongAdmissibleOpen.toStrong U)) ⋙
      ιU.strongAffinoidMap.comapFunctor = eU.toContinuousMap.comapFunctor :=
    CategoryTheory.Functor.ext fun V ↦ by
      change ιU.strongAffinoidMap.comapFunctor.obj V.1 = eU.toContinuousMap.comapFunctor.obj V
      rw [GTopology.ContinuousMap.comapFunctor_obj, GTopology.ContinuousMap.comapFunctor_obj]
      exact (GTopology.ContinuousMap.codRestrict_comap _ _ V).symm
  let eqF : (GTopology.iicFunctor (StrongAdmissibleOpen.toStrong U)).op ⋙
      ιU.strongAffinoidMap.comapFunctor.op ⋙ FU = eU.toContinuousMap.comapFunctor.op ⋙ FU := by
    rw [← hfun]; rfl
  let α : (GTopology.iicFunctor (StrongAdmissibleOpen.toStrong U)).op ⋙ FA ⟶
      eU.toContinuousMap.comapFunctor.op ⋙ FU :=
    Functor.whiskerLeft (GTopology.iicFunctor (StrongAdmissibleOpen.toStrong U)).op
      ιU.strongStructureSheafMap ≫ eqToHom eqF
  have hiso_α : IsIso α := by
    let J_U := ((strongGTopology (K := K) (A := A)).restrict
      (StrongAdmissibleOpen.toStrong U)).grothendieckTopology
    let J_B := (strongGTopology (K := K)
      (A := U.toAffinoidSubdomain.sections)).grothendieckTopology
    let J_A := (strongGTopology (K := K) (A := A)).grothendieckTopology
    let Q₁ : Sheaf J_B (CommAlgCat.{u} K) :=
      (eU.invContinuousMap.comapFunctor.sheafPushforwardContinuous (CommAlgCat.{u} K) J_B J_U).obj
        (((GTopology.iicFunctor (StrongAdmissibleOpen.toStrong U)).sheafPushforwardContinuous
          (CommAlgCat.{u} K) J_U J_A).obj (strongStructureSheaf (K := K) (A := A)))
    let Q₂ : Sheaf J_B (CommAlgCat.{u} K) :=
      (eU.invContinuousMap.comapFunctor.sheafPushforwardContinuous (CommAlgCat.{u} K) J_B J_U).obj
        ((eU.toContinuousMap.comapFunctor.sheafPushforwardContinuous
          (CommAlgCat.{u} K) J_U J_B).obj
          (strongStructureSheaf (K := K) (A := U.toAffinoidSubdomain.sections)))
    let β : Q₁.obj ⟶ Q₂.obj := Functor.whiskerLeft eU.invContinuousMap.comapFunctor.op α
    have hβ_rat : ∀ W : RationalSubdomain K U.toAffinoidSubdomain.sections,
        IsIso (β.app (op ((strongToRationalId (K := K)
          (A := U.toAffinoidSubdomain.sections)).comapFunctor.obj W))) := fun W ↦ by
      rw [comapFunctor_strongToRationalId_obj]
      have hV : (eU.invContinuousMap.comapFunctor.obj (StrongAdmissibleOpen.toStrong W)).1 =
          StrongAdmissibleOpen.toStrong (U.mapSubdomain W) := by
        rw [GTopology.ContinuousMap.comapFunctor_obj]
        apply SetLike.coe_injective
        change U.toAffinoidSubdomain.isAffinoidAlgebra.maximalSpectrumComap
          U.toAffinoidSubdomain.toSections '' (StrongAdmissibleOpen.toStrong W : Set _) = _
        rw [StrongAdmissibleOpen.coe_toStrong, StrongAdmissibleOpen.coe_toStrong, coe_mapSubdomain]
      have hnat' : ιU.strongStructureSheafMap.app
          (op ((eU.invContinuousMap.comapFunctor.obj (StrongAdmissibleOpen.toStrong W)).1)) =
          FA.map (eqToHom hV.symm).op ≫
            ιU.strongStructureSheafMap.app (op (StrongAdmissibleOpen.toStrong (U.mapSubdomain W))) ≫
            (ιU.strongAffinoidMap.comapFunctor.op ⋙ FU).map (eqToHom hV).op := by
        have h1 := congrArg (FA.map (eqToHom hV.symm).op ≫ ·)
          (ιU.strongStructureSheafMap.naturality (eqToHom hV).op)
        have hcancel : FA.map (eqToHom hV.symm).op ≫ FA.map (eqToHom hV).op = 𝟙 _ := by
          rw [← FA.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id, FA.map_id]
        rwa [← Category.assoc, hcancel, Category.id_comp] at h1
      have hcomm : β.app (op (StrongAdmissibleOpen.toStrong W)) =
          (FA.map (eqToHom hV.symm).op ≫
            ιU.strongStructureSheafMap.app (op (StrongAdmissibleOpen.toStrong (U.mapSubdomain W))) ≫
            (ιU.strongAffinoidMap.comapFunctor.op ⋙ FU).map (eqToHom hV).op) ≫
          (eqToHom eqF).app (op (eU.invContinuousMap.comapFunctor.obj
            (StrongAdmissibleOpen.toStrong W))) := by
        change ιU.strongStructureSheafMap.app
            (op (eU.invContinuousMap.comapFunctor.obj (StrongAdmissibleOpen.toStrong W)).1) ≫ _ = _
        rw [hnat']; rfl
      rw [hcomm]
      have h_iso1 : IsIso (FA.map (eqToHom hV.symm).op) := Functor.map_isIso _ _
      have h_iso3 : IsIso ((ιU.strongAffinoidMap.comapFunctor.op ⋙ FU).map (eqToHom hV).op) :=
        Functor.map_isIso _ _
      have h_iso4 : IsIso ((eqToHom eqF).app
          (op (eU.invContinuousMap.comapFunctor.obj (StrongAdmissibleOpen.toStrong W)))) := by
        rw [eqToHom_app]; infer_instance
      have hmain : IsIso (ιU.strongStructureSheafMap.app
          (op (StrongAdmissibleOpen.toStrong (U.mapSubdomain W)))) := by
        have hobj := AlgHom.comapFunctor_strong_toStrong ιU (U.mapSubdomain W)
        let gR := FU.map (eqToHom hobj.symm).op ≫ CommAlgCat.ofHom
          (strongStructureSheafToStrongAlgEquiv ((U.mapSubdomain W).comap ιU)).toAlgHom
        have hsq : ιU.strongStructureSheafMap.app
            (op (StrongAdmissibleOpen.toStrong (U.mapSubdomain W))) ≫ gR =
            CommAlgCat.ofHom (strongStructureSheafToStrongAlgEquiv (U.mapSubdomain W)).toAlgHom ≫
              CommAlgCat.ofHom ((AffinoidSubdomain.restrict
                (toAffinoidSubdomain_comap (U.mapSubdomain W) ιU).le).comp
                ((U.mapSubdomain W).toAffinoidSubdomain.comapSections ιU)) :=
          CommAlgCat.hom_ext <| AlgHom.ext fun s ↦
            AlgHom.strongStructureSheafToStrongAlgEquiv_strongStructureSheafMap ιU _ s
        have := isIso_comapSections_mapSubdomain U W
        have := isIso_of_algEquiv (strongStructureSheafToStrongAlgEquiv (U.mapSubdomain W))
        have := isIso_of_algEquiv
          (strongStructureSheafToStrongAlgEquiv ((U.mapSubdomain W).comap ιU))
        have : IsIso gR := inferInstance
        have : IsIso (ιU.strongStructureSheafMap.app
            (op (StrongAdmissibleOpen.toStrong (U.mapSubdomain W))) ≫ gR) := by
          rw [hsq]; infer_instance
        exact IsIso.of_isIso_comp_right _ gR
      exact @IsIso.comp_isIso _ _ _ _ _ _ _
        (@IsIso.comp_isIso _ _ _ _ _ _ _ h_iso1 (@IsIso.comp_isIso _ _ _ _ _ _ _ hmain h_iso3))
        h_iso4
    let J_rat := (rationalGTopology (K := K)
      (A := U.toAffinoidSubdomain.sections)).grothendieckTopology
    have := (slightlyFiner_strongGTopology (K := K)
      (A := U.toAffinoidSubdomain.sections)).isDenseSubsite strongToRationalId_apply
    have : IsIso ((sheafToPresheaf J_rat (CommAlgCat.{u} K)).map
        (((strongToRationalId (K := K)
          (A := U.toAffinoidSubdomain.sections)).comapFunctor.sheafPushforwardContinuous
            (CommAlgCat.{u} K) J_rat J_B).map (ObjectProperty.homMk β : Q₁ ⟶ Q₂))) :=
      (NatTrans.isIso_iff_isIso_app _).mpr fun ⟨W⟩ ↦ hβ_rat W
    have : IsIso (((strongToRationalId (K := K)
        (A := U.toAffinoidSubdomain.sections)).comapFunctor.sheafPushforwardContinuous
          (CommAlgCat.{u} K) J_rat J_B).map (ObjectProperty.homMk β : Q₁ ⟶ Q₂)) :=
      isIso_of_reflects_iso _ (sheafToPresheaf J_rat (CommAlgCat.{u} K))
    have : IsIso (ObjectProperty.homMk β : Q₁ ⟶ Q₂) :=
      isIso_of_reflects_iso _ ((strongToRationalId (K := K)
        (A := U.toAffinoidSubdomain.sections)).comapFunctor.sheafPushforwardContinuous
          (CommAlgCat.{u} K) J_rat J_B)
    have : IsIso β :=
      (sheafToPresheaf _ (CommAlgCat.{u} K)).map_isIso (ObjectProperty.homMk β : Q₁ ⟶ Q₂)
    rw [NatTrans.isIso_iff_isIso_app]; intro ⟨V⟩
    have hV : eU.invContinuousMap.comapFunctor.obj (eU.toContinuousMap.comap V) = V := by
      rw [GTopology.ContinuousMap.comapFunctor_obj, ← eU.comapOrderIso_apply,
        ← eU.comapOrderIso_symm_apply, OrderIso.symm_apply_apply]
    have hisoV : IsIso (β.app (op (eU.toContinuousMap.comap V))) := inferInstance
    change IsIso (α.app (op (eU.invContinuousMap.comapFunctor.obj
      (eU.toContinuousMap.comap V)))) at hisoV
    rwa [hV] at hisoV
  exact asIso α
end RationalOpenSubspace

section TateOneStrong
variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
local instance instFactIsAffinoidAlgebraTateStrongAffinoid {σ : Type*} [Finite σ] :
    Fact (IsAffinoidAlgebra K (IsRestricted.subring (R := K) (fun _ : σ ↦ (1 : ℝ)))) :=
  PaperLib.AffinoidSubdomain.instFactIsAffinoidAlgebraTate
local notation "T₁" => IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ))
local notation "X₀" => (Subtype.mk (X (0 : Fin 1)) (isRestricted_X _ (0 : Fin 1)) : T₁)

/-- Boundary-exhaustion rational cover $\mathcal{C}_c$ of $\mathrm{Sp}(K\langle X_0\rangle)$
[BGR, §9.1.4]. -/
noncomputable def boundaryExhaustionCover (c : K) : Set (RationalSubdomain K T₁) :=
  (Set.range fun m : ℕ ↦ laurentLeRational (K := K) (c⁻¹ • X₀ ^ (m + 1))) ∪
    {laurentEqRational (K := K) X₀}

/-- The image of `RationalSubdomain.boundaryExhaustionCover c` under `toAffinoidSubdomain` is
`AffinoidSubdomain.boundaryExhaustionCover c`. -/
@[simp] theorem image_toAffinoidSubdomain_boundaryExhaustionCover (c : K) :
    toAffinoidSubdomain '' boundaryExhaustionCover (K := K) c =
      AffinoidSubdomain.boundaryExhaustionCover c := by
  ext U
  simp only [Set.mem_image, boundaryExhaustionCover, Set.mem_union, Set.mem_range,
    Set.mem_singleton_iff, AffinoidSubdomain.mem_boundaryExhaustionCover]
  constructor
  · rintro ⟨V, (⟨m, rfl⟩ | rfl), rfl⟩
    · exact Or.inl ⟨m, (toAffinoidSubdomain_laurentLeRational _).symm⟩
    · exact Or.inr (toAffinoidSubdomain_laurentEqRational _)
  · rintro (⟨m, rfl⟩ | rfl)
    · exact ⟨laurentLeRational (c⁻¹ • X₀ ^ (m + 1)), Or.inl ⟨m, rfl⟩,
        toAffinoidSubdomain_laurentLeRational _⟩
    · exact ⟨laurentEqRational X₀, Or.inr rfl, toAffinoidSubdomain_laurentEqRational _⟩

/-- For $0 < \|c\| < 1$, `RationalSubdomain.boundaryExhaustionCover c` covers
$\mathrm{Sp}(K\langle X_0\rangle)$ set-theoretically. -/
theorem biUnion_boundaryExhaustionCover_eq_univ {c : K} (hc₀ : 0 < ‖c‖) (hc₁ : ‖c‖ < 1) :
    (⋃ U ∈ boundaryExhaustionCover (K := K) c, (U : Set (MaximalSpectrum T₁))) = Set.univ := by
  have h := AffinoidSubdomain.biUnion_boundaryExhaustionCover_eq_univ hc₀ hc₁
  rw [← image_toAffinoidSubdomain_boundaryExhaustionCover c, Set.biUnion_image] at h
  simpa only [coe_toAffinoidSubdomain] using h

private theorem not_finite_rational_refinement_boundaryExhaustionCover {c : K} (hc₀ : 0 < ‖c‖)
    (hc₁ : ‖c‖ < 1) (F : Set (RationalSubdomain K T₁)) (hFfin : F.Finite)
    (hFu : (⋃ Y ∈ F, (Y : Set (MaximalSpectrum T₁))) = Set.univ)
    (hFr : ∀ Y ∈ F, ∃ U ∈ boundaryExhaustionCover (K := K) c, Y ≤ U) : False := by
  refine AffinoidSubdomain.not_exists_finite_refinement_boundaryExhaustionCover hc₀ hc₁
    ⟨(fun Y : RationalSubdomain K T₁ ↦ (Y : Set _)) '' F, hFfin.image _,
      by simpa only [Set.sUnion_image] using hFu, ?_⟩
  rintro _ ⟨Y, hYF, rfl⟩; obtain ⟨U, hU, hYU⟩ := hFr Y hYF
  exact ⟨U.toAffinoidSubdomain, image_toAffinoidSubdomain_boundaryExhaustionCover c ▸
    ⟨U, hU, rfl⟩, (SetLike.coe_subset_coe.mpr hYU).trans (coe_toAffinoidSubdomain U).ge⟩

/-- **Non-admissibility of $\mathcal{C}_c$ in `rationalGTopology`.** -/
theorem not_rationalGTopology_covers_boundaryExhaustionCover {c : K} (hc₀ : 0 < ‖c‖)
    (hc₁ : ‖c‖ < 1) :
    ¬ (rationalGTopology (K := K) (A := T₁)).Covers ⊤ (boundaryExhaustionCover c) := by
  rw [rationalGTopology_covers_iff]; rintro ⟨_, R, hRS, hRfin, hRu⟩
  exact not_finite_rational_refinement_boundaryExhaustionCover hc₀ hc₁ R hRfin
    (by simpa only [Set.sUnion_image, setEmbedding_apply, coe_top] using hRu)
    fun U hUR ↦ ⟨U, hRS hUR, le_rfl⟩

/-- **Non-admissibility of $\mathcal{C}_c$ in `rationalGTopology.finestSlightlyFiner`.** -/
theorem not_finestSlightlyFiner_rationalGTopology_covers_boundaryExhaustionCover
    {c : K} (hc₀ : 0 < ‖c‖) (hc₁ : ‖c‖ < 1) :
    ¬ (rationalGTopology (K := K) (A := T₁)).finestSlightlyFiner.Covers ⊤
        (GTopology.toGeneratedOpens (setEmbedding (K := K) (A := T₁)) ''
          boundaryExhaustionCover c) := by
  intro hcov; rw [GTopology.finestSlightlyFiner_covers_iff] at hcov
  obtain ⟨R, hRcov, hRref⟩ := hcov.2 ⊤ (by simp)
  obtain ⟨_, F, hFR, hFfin, hFu⟩ := rationalGTopology_covers_iff.mp hRcov
  refine not_finite_rational_refinement_boundaryExhaustionCover hc₀ hc₁ F hFfin
    (by simpa only [Set.sUnion_image, setEmbedding_apply, coe_top] using hFu) fun W hWF ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hWU⟩ := hRref W (hFR hWF)
  exact ⟨U, hU, SetLike.coe_subset_coe.mp
    (by simpa only [GTopology.coe_toGeneratedOpens, setEmbedding_apply] using hWU)⟩

/-- **Non-admissibility of $\mathcal{C}_c$ in `strongGTopology`.** -/
theorem not_strongGTopology_covers_boundaryExhaustionCover {c : K} (hc₀ : 0 < ‖c‖)
    (hc₁ : ‖c‖ < 1) :
    ¬ (strongGTopology (K := K) (A := T₁)).Covers ⊤
        (StrongAdmissibleOpen.toStrong '' boundaryExhaustionCover c) := by
  intro hcov; rw [strongGTopology_covers_iff] at hcov
  obtain ⟨F, hFfin, hFu, hFr⟩ := hcov.2.2 T₁ (AlgHom.id K T₁) (fun _ ↦ trivial)
  refine not_finite_rational_refinement_boundaryExhaustionCover hc₀ hc₁ F hFfin hFu fun Y hYF ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hYU⟩ := hFr Y hYF; exact ⟨U, hU, fun x hx ↦ by simpa using hYU hx⟩

variable (K) in
/-- **Van der Put–Schneider non-conservativity on `rationalGTopology`.** -/
theorem not_isConservativeFamilyOfPoints_rationalGTopology_tateOne :
    ¬ ObjectProperty.IsConservativeFamilyOfPoints
        (PaperLib.GTopology.classicalPoints (rationalGTopology (K := K) (A := T₁))) := by
  intro hcons; obtain ⟨c, hc₀, hc₁⟩ := NormedField.exists_norm_lt_one K
  have hcov : ⋃₀ (setEmbedding (K := K) '' boundaryExhaustionCover c) =
      setEmbedding (K := K) (⊤ : RationalSubdomain K T₁) := by
    simpa only [Set.sUnion_image, setEmbedding_apply, coe_top] using
      biUnion_boundaryExhaustionCover_eq_univ hc₀ hc₁
  obtain ⟨R, hRcov, hRref⟩ :=
    (PaperLib.GTopology.isConservativeFamilyOfPoints_classicalPoints_iff _).mp
      hcons ⊤ (boundaryExhaustionCover c) (fun _ _ ↦ le_top) hcov
  obtain ⟨_, F, hFR, hFfin, hFu⟩ := rationalGTopology_covers_iff.mp hRcov
  exact not_finite_rational_refinement_boundaryExhaustionCover hc₀ hc₁ F hFfin
    (by simpa only [Set.sUnion_image, setEmbedding_apply, coe_top] using hFu)
    fun W hWF ↦ hRref W (hFR hWF)

variable (K) in
/-- **Van der Put–Schneider non-conservativity on `rationalGTopology.finestSlightlyFiner`.** -/
theorem not_isConservativeFamilyOfPoints_finestSlightlyFiner_rationalGTopology_tateOne :
    ¬ ObjectProperty.IsConservativeFamilyOfPoints
        (PaperLib.GTopology.classicalPoints
          (rationalGTopology (K := K) (A := T₁)).finestSlightlyFiner) := by
  let ι := setEmbedding (K := K) (A := T₁)
  intro hcons; obtain ⟨c, hc₀, hc₁⟩ := NormedField.exists_norm_lt_one K
  let S := GTopology.toGeneratedOpens ι '' boundaryExhaustionCover c
  have hcov : ⋃₀ (GTopology.generatedOpensEmbedding ι '' S) =
      GTopology.generatedOpensEmbedding ι ⊤ := by
    have h1 : ⋃₀ (GTopology.generatedOpensEmbedding ι '' S) =
        ⋃ U ∈ boundaryExhaustionCover (K := K) c, (U : Set (MaximalSpectrum T₁)) := by
      ext x; simp only [S, Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and,
        GTopology.generatedOpensEmbedding_apply, GTopology.coe_toGeneratedOpens, ι,
        setEmbedding_apply, Set.mem_iUnion, exists_prop]
    rw [h1, biUnion_boundaryExhaustionCover_eq_univ hc₀ hc₁,
      GTopology.generatedOpensEmbedding_apply]; rfl
  obtain ⟨R, hRcov, hRref⟩ :=
    (PaperLib.GTopology.isConservativeFamilyOfPoints_classicalPoints_iff _).mp
      hcons ⊤ S (fun _ _ ↦ le_top) hcov
  exact not_finestSlightlyFiner_rationalGTopology_covers_boundaryExhaustionCover hc₀ hc₁
    ((rationalGTopology (K := K) (A := T₁)).saturated_finestSlightlyFiner.covers_of_refinement
      hcov hRcov hRref)

variable (K) in
/-- **Van der Put–Schneider non-conservativity on `strongGTopology`.** -/
theorem not_isConservativeFamilyOfPoints_strongGTopology_tateOne :
    ¬ ObjectProperty.IsConservativeFamilyOfPoints
        (PaperLib.GTopology.classicalPoints (strongGTopology (K := K) (A := T₁))) := by
  intro hcons; obtain ⟨c, hc₀, hc₁⟩ := NormedField.exists_norm_lt_one K
  let S := StrongAdmissibleOpen.toStrong '' boundaryExhaustionCover (K := K) c
  have hcov : ⋃₀ (StrongAdmissibleOpen.setEmbedding '' S) =
      StrongAdmissibleOpen.setEmbedding (⊤ : StrongAdmissibleOpen K T₁) := by
    simpa only [S, Set.sUnion_image, Set.biUnion_image, StrongAdmissibleOpen.setEmbedding_apply,
      StrongAdmissibleOpen.coe_toStrong, StrongAdmissibleOpen.coe_top] using
      biUnion_boundaryExhaustionCover_eq_univ hc₀ hc₁
  obtain ⟨R, hRcov, hRref⟩ :=
    (PaperLib.GTopology.isConservativeFamilyOfPoints_classicalPoints_iff _).mp
      hcons ⊤ S (fun _ _ ↦ le_top) hcov
  exact not_strongGTopology_covers_boundaryExhaustionCover hc₀ hc₁
    (saturated_strongGTopology.covers_of_refinement hcov hRcov hRref)

private theorem openUnitDisc_refinement {c : K} (hc₀ : 0 < ‖c‖)
    (B : Type u) [CommRing B] [Algebra K B] [hB : Fact (IsAffinoidAlgebra K B)]
    (ψ : T₁ →ₐ[K] B)
    (hψ : ∀ y, hB.out.maximalSpectrumComap ψ y ∈ AffinoidSubdomain.openUnitDisc K) :
    ∃ m : ℕ, (⊤ : RationalSubdomain K B) ≤
      (laurentLeRational (K := K) (c⁻¹ • X₀ ^ (m + 1))).comap ψ := by
  rcases subsingleton_or_nontrivial B with hsub | hnt
  · exact ⟨0, fun y _ ↦ False.elim (y.isMaximal.ne_top (Subsingleton.elim _ _))⟩
  · obtain ⟨y₀, hy₀⟩ := hB.out.exists_pointNorm_eq_supSeminorm (ψ X₀)
    have hlt : supSeminorm K (ψ X₀) < 1 := by
      rw [← hy₀, ← hB.out.pointNorm_maximalSpectrumComap ψ y₀ X₀]
      exact (AffinoidSubdomain.mem_openUnitDisc (x := _)).mp (hψ y₀)
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hc₀ hlt
    refine ⟨m, fun y _ ↦ ?_⟩
    rw [mem_comap, ← mem_toAffinoidSubdomain, toAffinoidSubdomain_laurentLeRational,
      PaperLib.AffinoidSubdomain.mem_laurentLe, MaximalSpectrum.pointNorm_smul,
      MaximalSpectrum.pointNorm_pow, norm_inv, inv_mul_le_iff₀ hc₀, mul_one,
      hB.out.pointNorm_maximalSpectrumComap ψ y X₀]
    exact (pow_le_pow_left₀ (pointNorm_nonneg _) (hB.out.pointNorm_le_supSeminorm y (ψ X₀)) _).trans
      ((pow_le_pow_of_le_one (supSeminorm_nonneg _) hlt.le (Nat.le_succ m)).trans hm.le)

variable (K) in
/-- **Strong admissibility of the open unit disc $\mathbb{D}^-_K$** [BGR, §9.1.4]. -/
theorem isStrongAdmissibleOpen_openUnitDisc :
    IsStrongAdmissibleOpen K (AffinoidSubdomain.openUnitDisc K) := by
  obtain ⟨c, hc₀, hc₁⟩ := NormedField.exists_norm_lt_one K
  rw [isStrongAdmissibleOpen_def]
  refine ⟨Set.range (fun m : ℕ ↦ laurentLeRational (K := K) (c⁻¹ • X₀ ^ (m + 1))), by
    rw [Set.biUnion_range]; exact (AffinoidSubdomain.openUnitDisc_eq_iUnion_laurentLe hc₀ hc₁).symm,
    fun B _ _ hB ψ hψ ↦ let ⟨m, hm⟩ := openUnitDisc_refinement hc₀ B ψ hψ
    ⟨{⊤}, Set.finite_singleton ⊤, by simp, fun Y hY ↦ by
      rw [Set.mem_singleton_iff] at hY; subst hY; exact ⟨_, ⟨m, rfl⟩, hm⟩⟩⟩

variable (K) in
/-- The open unit disc $\mathbb{D}^-_K$ as a strongly admissible open of
$\mathrm{Sp}(K\langle X_0\rangle)$. -/
noncomputable def openUnitDiscStrongOpen : StrongAdmissibleOpen K T₁ :=
  ⟨AffinoidSubdomain.openUnitDisc K, isStrongAdmissibleOpen_openUnitDisc K⟩

/-- The underlying set of classical points of `openUnitDiscStrongOpen K` is
`AffinoidSubdomain.openUnitDisc K`. -/
@[simp] theorem coe_openUnitDiscStrongOpen :
    (openUnitDiscStrongOpen K : Set (MaximalSpectrum T₁)) = AffinoidSubdomain.openUnitDisc K := by
  rfl

/-- **Strong admissibility of the countable Weierstrass exhaustion of $\mathbb{D}^-_K$**: for
$0 < \|c\| < 1$, $\{U_{\le}(c^{-1} X_0^{m+1})\}_{m \in \mathbb{N}}$ is a `strongGTopology`-cover
of `openUnitDiscStrongOpen K`. -/
theorem strongGTopology_covers_openUnitDiscStrongOpen {c : K} (hc₀ : 0 < ‖c‖) (hc₁ : ‖c‖ < 1) :
    (strongGTopology (K := K) (A := T₁)).Covers (openUnitDiscStrongOpen K)
      (Set.range fun m : ℕ ↦
        StrongAdmissibleOpen.toStrong (laurentLeRational (K := K) (c⁻¹ • X₀ ^ (m + 1)))) := by
  have hu : (⋃ m : ℕ, ((laurentLeRational (K := K) (c⁻¹ • X₀ ^ (m + 1)) :
      RationalSubdomain K T₁) : Set (MaximalSpectrum T₁))) =
      (openUnitDiscStrongOpen K : Set (MaximalSpectrum T₁)) := by
    rw [coe_openUnitDiscStrongOpen]
    exact (AffinoidSubdomain.openUnitDisc_eq_iUnion_laurentLe hc₀ hc₁).symm
  rw [strongGTopology_covers_iff]
  refine ⟨by rintro _ ⟨m, rfl⟩ x hx
             exact SetLike.mem_coe.mp (hu ▸ Set.mem_iUnion.mpr
               ⟨m, SetLike.mem_coe.mpr ((StrongAdmissibleOpen.mem_toStrong _ x).mp hx)⟩),
    by simpa only [Set.biUnion_range, StrongAdmissibleOpen.coe_toStrong] using hu,
    fun B _ _ hB ψ hψ ↦
      let ⟨m, hm⟩ := openUnitDisc_refinement hc₀ B ψ (fun y ↦ by
        simpa only [← coe_openUnitDiscStrongOpen] using SetLike.mem_coe.mpr (hψ y))
      ⟨{⊤}, Set.finite_singleton ⊤, by simp, fun Y hY ↦ by
        rw [Set.mem_singleton_iff] at hY; subst hY
        refine ⟨_, ⟨m, rfl⟩, fun y hy ↦ ?_⟩
        rw [Set.mem_preimage, StrongAdmissibleOpen.coe_toStrong]
        exact (mem_comap _ ψ y).mp (hm hy)⟩⟩
end TateOneStrong
end TauCeti.RationalSubdomain

namespace TauCeti
universe u

/-- **Non-affinoidness of $K(t)$**: the rational function field `RatFunc K` over a complete
nontrivially normed ultrametric field $K$ is not an affinoid $K$-algebra. -/
theorem not_isAffinoidAlgebra_ratFunc (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] : ¬ IsAffinoidAlgebra K (RatFunc K) := by
  intro hA
  have _ : Module.Finite K ((RatFunc K) ⧸ (⊥ : Ideal (RatFunc K))) :=
    hA.finite_quotient_of_isMaximal (⊥ : Ideal (RatFunc K))
  have _ : Module.Finite K (RatFunc K) :=
    Module.Finite.equiv ((Submodule.quotEquivOfEqBot (⊥ : Ideal (RatFunc K)) rfl).restrictScalars K)
  have _ : Module.Finite K (Polynomial K) :=
    Module.Finite.of_injective (IsScalarTower.toAlgHom K (Polynomial K) (RatFunc K)).toLinearMap
      (RatFunc.algebraMap_injective K)
  exact Module.Finite.not_linearIndependent_of_infinite (Polynomial.basisMonomials K)
    (Polynomial.basisMonomials K).linearIndependent
end TauCeti
