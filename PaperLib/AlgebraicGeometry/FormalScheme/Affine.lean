module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Topology.Category.TopCommRingCat
public import TauCeti.AlgebraicGeometry.FormalScheme.Spf.Morphism

import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.Topology.Sheaves.Skyscraper
import TauCeti.AlgebraicGeometry.FormalScheme.Spf.Discrete
import TauCeti.RingTheory.PowerSeries.AdicComplete
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Affine Formal Schemes and Full Faithfulness of the Formal Spectrum

This module develops the category of complete separated adic rings of finite ideal type,
global-section recovery and automatic continuity for morphisms between formal spectra, full
faithfulness of the contravariant formal spectrum functor, the anti-equivalence with the category
of affine formal schemes, compatibility with ordinary affine schemes via discrete adic topologies,
and non-degeneracy and scheme-versus-formal-scheme separation over formal power series rings:

1. **Category of adic rings and affine formal schemes**: `TauCeti.TopCommRingCat.isAdic`,
   `TauCeti.AdicTopCommRingCat` (`of`, `ofDiscrete`), `TauCeti.FormalScheme.Spf.inducedRingHom`,
   `AlgebraicGeometry.LocallyRingedSpace.IsAffineFormalScheme`,
   `AlgebraicGeometry.LocallyRingedSpace.isAffineFormalScheme`, and
   `TauCeti.FormalScheme.AffineFormalScheme`.
2. **Stalk units, prime pullback, and automatic continuity**:
   `TauCeti.FormalScheme.Spf.isUnit_germ_top_globalSectionsIso_inv_iff`,
   `TauCeti.FormalScheme.Spf.coe_base_apply_eq_comap_inducedRingHom`, and
   `TauCeti.FormalScheme.Spf.continuous_inducedRingHom`.
3. **Full faithfulness, anti-equivalence, and power-series separation**:
   `TauCeti.FormalScheme.Spf.map_inducedRingHom`, `TauCeti.FormalScheme.Spf.homEquiv`,
   `TauCeti.FormalScheme.spfFunctor`, `TauCeti.FormalScheme.spfFunctorFullyFaithful`,
   `TauCeti.FormalScheme.adicTopCommRingCatOpEquivAffineFormalScheme`,
   `PowerSeries.adicTopCommRingCat`, `PowerSeries.not_exists_scheme_iso_spf_powerSeries`,
   `AlgebraicGeometry.LocallyRingedSpace.exists_nontrivial_isAffineFormalScheme`, and
   `AlgebraicGeometry.LocallyRingedSpace.exists_nontrivial_not_isAffineFormalScheme`.

## Main declarations

* `TauCeti.TopCommRingCat.isAdic`, `TauCeti.AdicTopCommRingCat`, `TauCeti.AdicTopCommRingCat.of`,
  `TauCeti.AdicTopCommRingCat.ofDiscrete`, `TauCeti.FormalScheme.Spf.inducedRingHom`
* `AlgebraicGeometry.LocallyRingedSpace.IsAffineFormalScheme`,
  `AlgebraicGeometry.LocallyRingedSpace.isAffineFormalScheme`,
  `TauCeti.FormalScheme.AffineFormalScheme`
* `TauCeti.FormalScheme.Spf.isUnit_germ_top_globalSectionsIso_inv_iff`,
  `TauCeti.FormalScheme.Spf.coe_base_apply_eq_comap_inducedRingHom`,
  `TauCeti.FormalScheme.Spf.continuous_inducedRingHom`,
  `TauCeti.FormalScheme.Spf.map_inducedRingHom`, `TauCeti.FormalScheme.Spf.homEquiv`
* `TauCeti.FormalScheme.spfFunctor`, `TauCeti.FormalScheme.spfFunctorFullyFaithful`,
  `TauCeti.FormalScheme.essImage_spfFunctor_iff`,
  `TauCeti.FormalScheme.adicTopCommRingCatOpEquivAffineFormalScheme`
* `PowerSeries.xIdeal`, `PowerSeries.adicTopCommRingCat`,
  `PowerSeries.spfAdicTopCommRingCatHomeomorph`,
  `PowerSeries.not_exists_scheme_iso_spf_powerSeries`,
  `AlgebraicGeometry.LocallyRingedSpace.exists_nontrivial_not_isAffineFormalScheme`
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

/-! ### 1. Category of adic rings of finite ideal type -/

namespace TauCeti.TopCommRingCat

/-- The object property on `TopCommRingCat` cutting out complete separated adic rings of finite
ideal type. -/
def isAdic : ObjectProperty _root_.TopCommRingCat.{u} :=
  fun R ↦ TauCeti.IsAdicRing R

/-- A topological commutative ring satisfies `TopCommRingCat.isAdic` if and only if it is a
complete separated adic ring of finite ideal type. -/
@[simp, grind =]
theorem isAdic_iff (R : _root_.TopCommRingCat.{u}) :
    isAdic R ↔ TauCeti.IsAdicRing R :=
  Iff.rfl

/-- Being a complete separated adic ring of finite ideal type is invariant under isomorphisms in
`TopCommRingCat`. -/
instance instIsClosedUnderIsomorphismsIsAdic : isAdic.{u}.IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    rw [isAdic_iff] at hX ⊢
    obtain ⟨I, hIfg, hIadic, hIcomp⟩ := hX.exists_isAdic
    let htop : Y ≃ₜ X :=
      TopCat.homeoOfIso ((forget₂ _root_.TopCommRingCat.{u} TopCat.{u}).mapIso e).symm
    let er : Y ≃+* X :=
      { e.inv.val with
        invFun := e.hom.val
        left_inv := fun y ↦ congrArg (fun f : Y ⟶ Y ↦ f.val y) e.inv_hom_id
        right_inv := fun x ↦ congrArg (fun f : X ⟶ X ↦ f.val x) e.hom_inv_id }
    have hmap : I.comap er = I.map er.symm.toRingHom := by
      ext y
      rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective er.symm.toRingHom er.symm.surjective]
      exact ⟨fun hy ↦ ⟨er y, hy, er.symm_apply_apply y⟩,
        by rintro ⟨x, hx, rfl⟩; exact (congrArg (· ∈ I) (er.apply_symm_apply x)).mpr hx⟩
    have hJcomp : IsAdicComplete (I.comap er) Y := by
      have hmap' : I.comap er = I.map er.symm := hmap
      rw [hmap']
      exact (IsAdicComplete.congr_ringEquiv I er.symm).mpr hIcomp
    exact ⟨⟨I.comap er, hmap ▸ hIfg.map er.symm.toRingHom, hIadic.comap er htop.isInducing,
      hJcomp⟩⟩

end TauCeti.TopCommRingCat

namespace TauCeti

/-- The category of complete separated adic rings of finite ideal type and continuous ring
homomorphisms, realized as a full subcategory of `TopCommRingCat`. -/
abbrev AdicTopCommRingCat : Type (u + 1) :=
  ObjectProperty.FullSubcategory TopCommRingCat.isAdic.{u}

namespace AdicTopCommRingCat

/-- The underlying type of an object of `AdicTopCommRingCat`. -/
@[reducible]
def carrier (R : AdicTopCommRingCat.{u}) : Type u :=
  R.obj

attribute [coe] carrier

/-- Coercion of an object of `AdicTopCommRingCat` to its underlying type. -/
instance instCoeSort : CoeSort AdicTopCommRingCat.{u} (Type u) :=
  ⟨carrier⟩

/-- The commutative ring structure on an object of `AdicTopCommRingCat`. -/
instance instCommRing (R : AdicTopCommRingCat.{u}) : CommRing R :=
  inferInstanceAs (CommRing R.obj)

/-- The topology on an object of `AdicTopCommRingCat`. -/
instance instTopologicalSpace (R : AdicTopCommRingCat.{u}) : TopologicalSpace R :=
  inferInstanceAs (TopologicalSpace R.obj)

/-- Continuity of the ring operations on an object of `AdicTopCommRingCat`. -/
instance instIsTopologicalRing (R : AdicTopCommRingCat.{u}) : IsTopologicalRing R :=
  inferInstanceAs (IsTopologicalRing R.obj)

/-- Every object of `AdicTopCommRingCat` is a complete separated adic ring of finite ideal type. -/
instance instIsAdicRing (R : AdicTopCommRingCat.{u}) : IsAdicRing R :=
  R.property

/-- Construct an object of `AdicTopCommRingCat` from a complete separated adic ring of finite ideal
type. -/
def of (R : Type u) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [IsAdicRing R] :
    AdicTopCommRingCat.{u} :=
  ⟨_root_.TopCommRingCat.of R, (TopCommRingCat.isAdic_iff _).mpr inferInstance⟩

/-- Explicit definition of `AdicTopCommRingCat.of`. -/
theorem of_def (R : Type u) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [IsAdicRing R] :
    of R = ⟨_root_.TopCommRingCat.of R, (TopCommRingCat.isAdic_iff _).mpr inferInstance⟩ :=
  rfl

/-- The underlying object in `TopCommRingCat` of `AdicTopCommRingCat.of R` is
`TopCommRingCat.of R`. -/
@[simp, grind =]
theorem of_obj (R : Type u) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [IsAdicRing R] :
    (of R).obj = _root_.TopCommRingCat.of R :=
  rfl

/-- Coercing `AdicTopCommRingCat.of R` to a type recovers `R`. -/
@[simp, grind =]
theorem coe_of (R : Type u) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [IsAdicRing R] :
    (of R : Type u) = R :=
  rfl

/-- Equip a commutative ring `R` with the discrete topology `⊥` as an object of
`AdicTopCommRingCat`. -/
def ofDiscrete (R : Type u) [CommRing R] : AdicTopCommRingCat.{u} :=
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have : IsTopologicalRing R := inferInstance
  of R

/-- Explicit definition of `AdicTopCommRingCat.ofDiscrete`. -/
theorem ofDiscrete_def (R : Type u) [CommRing R] :
    ofDiscrete R =
      (let _ : TopologicalSpace R := ⊥
       have : DiscreteTopology R := ⟨rfl⟩
       have : IsTopologicalRing R := inferInstance
       of R) :=
  rfl

/-- Coercing `AdicTopCommRingCat.ofDiscrete R` to a type recovers `R`. -/
@[simp, grind =]
theorem coe_ofDiscrete (R : Type u) [CommRing R] :
    (ofDiscrete R : Type u) = R :=
  rfl

/-- The underlying topological space of `AdicTopCommRingCat.ofDiscrete R` carries the discrete
topology. -/
instance instDiscreteTopologyOfDiscrete (R : Type u) [CommRing R] :
    DiscreteTopology (ofDiscrete R) :=
  ⟨rfl⟩

end AdicTopCommRingCat

end TauCeti

/-! ### 2. Induced global-section ring homomorphisms, stalk units, and automatic continuity -/

namespace TauCeti.FormalScheme.Spf

/-- The chosen ideal of definition of an adic ring of finite ideal type makes the ring separated
and complete. -/
instance instIsAdicCompleteChosenIdeal (R : Type u) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [IsAdicRing R] : IsAdicComplete (IsAdicRing.ideal R) R :=
  (IsAdicRing.ideal_spec R).2.2

section InducedRingHom

variable {A B : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsAdicRing B]

/-- The ring homomorphism `B →+* A` induced on global sections by a morphism of locally ringed
spaces `f : Spf A ⟶ Spf B` between formal spectra of adic rings of finite ideal type. -/
noncomputable def inducedRingHom (f : Spf A ⟶ Spf B) : B →+* A :=
  ((globalSectionsIso (IsAdicRing.ideal_spec B).2.1).inv ≫
    f.c.app (op ⊤) ≫
    (globalSectionsIso (IsAdicRing.ideal_spec A).2.1).hom).hom

/-- Explicit definition of `Spf.inducedRingHom` via `Spf.globalSectionsIso`. -/
theorem inducedRingHom_def (f : Spf A ⟶ Spf B) :
    inducedRingHom f =
      ((globalSectionsIso (IsAdicRing.ideal_spec B).2.1).inv ≫
        f.c.app (op ⊤) ≫
        (globalSectionsIso (IsAdicRing.ideal_spec A).2.1).hom).hom :=
  rfl

/-- The identity morphism on `Spf A` induces the identity ring homomorphism on global sections. -/
@[simp, grind =]
theorem inducedRingHom_id :
    inducedRingHom (𝟙 (Spf A)) = RingHom.id A := by
  ext a
  change (globalSectionsIso (IsAdicRing.ideal_spec A).2.1).hom
      ((globalSectionsIso (IsAdicRing.ideal_spec A).2.1).inv a) = a
  exact ConcreteCategory.congr_hom (globalSectionsIso (IsAdicRing.ideal_spec A).2.1).inv_hom_id a

/-- Composition of morphisms between formal spectra induces opposite composition on global-section
ring homomorphisms. -/
@[simp, grind =]
theorem inducedRingHom_comp {C : Type u} [CommRing C] [TopologicalSpace C] [IsTopologicalRing C]
    [IsAdicRing C] (f : Spf A ⟶ Spf B) (g : Spf B ⟶ Spf C) :
    inducedRingHom (f ≫ g) = (inducedRingHom f).comp (inducedRingHom g) := by
  ext c
  let s : (structureSheaf (IsAdicRing.ideal_spec B).2.1).obj.obj (op ⊤) :=
    g.c.app (op ⊤) ((globalSectionsIso (IsAdicRing.ideal_spec C).2.1).inv c)
  have hs : (globalSectionsIso (IsAdicRing.ideal_spec B).2.1).inv
      ((globalSectionsIso (IsAdicRing.ideal_spec B).2.1).hom s) = s :=
    ConcreteCategory.congr_hom (globalSectionsIso (IsAdicRing.ideal_spec B).2.1).hom_inv_id s
  exact congrArg (fun x ↦ (globalSectionsIso (IsAdicRing.ideal_spec A).2.1).hom
    (f.c.app (op ⊤) x)) hs.symm

/-- The global-section ring homomorphism induced by `Spf.map φ hφ` recovers `φ`. -/
@[simp, grind =]
theorem inducedRingHom_map (φ : B →+* A) (hφ : Continuous φ) :
    inducedRingHom (map φ hφ) = φ := by
  have h := congrArg ((globalSectionsIso (IsAdicRing.ideal_spec B).2.1).inv ≫ ·)
    (map_globalSections φ hφ)
  dsimp only at h
  rw [Iso.inv_hom_id_assoc] at h
  exact congrArg CommRingCat.Hom.hom h

/-- At an open prime ideal `p` of `A`, the germ of the global section corresponding to `a ∈ A` is a
unit in the stalk `𝒪_{Spf A, p}` if and only if `a ∉ p`. -/
theorem isUnit_germ_top_globalSectionsIso_inv_iff (p : carrier A) (a : A) :
    IsUnit ((Spf A).presheaf.germ ⊤ p (Opens.mem_top p)
      ((globalSectionsIso (IsAdicRing.ideal_spec A).2.1).inv a)) ↔
      a ∉ (p : PrimeSpectrum A).asIdeal := by
  let f1 : BasicNeighbourhood p := ⟨1, (p : PrimeSpectrum A).asIdeal.one_notMem⟩
  have hp1 : p ∈ basicOpen f1.elem := mem_basicOpen.mpr f1.notMem
  let iso1 :=
    basicOpenSectionsIso (IsAdicRing.ideal_spec A).2.1 (IsAdicRing.ideal_spec A).1 f1.elem
  have hres : (Spf A).presheaf.germ ⊤ p (Opens.mem_top p)
      ((globalSectionsIso (IsAdicRing.ideal_spec A).2.1).inv a) =
      (Spf A).presheaf.germ (basicOpen f1.elem) p hp1
        (iso1.inv (algebraMap A (AdicRing.CompletedAway A f1.elem) a)) := by
    have hcomp := globalSectionsIso_inv_comp_basicOpenSectionsIso_hom
      (IsAdicRing.ideal_spec A).2.1 (IsAdicRing.ideal_spec A).1 f1.elem
    have hcomp2 : ((globalSectionsIso (IsAdicRing.ideal_spec A).2.1).inv ≫
        (structureSheaf (IsAdicRing.ideal_spec A).2.1).obj.map
          (homOfLE (le_top : basicOpen f1.elem ≤ ⊤)).op) =
        CommRingCat.ofHom (algebraMap A (AdicRing.CompletedAway A f1.elem)) ≫ iso1.inv := by
      rw [Iso.eq_comp_inv, Category.assoc]
      exact hcomp
    have hsec : (structureSheaf (IsAdicRing.ideal_spec A).2.1).obj.map
          (homOfLE (le_top : basicOpen f1.elem ≤ ⊤)).op
          ((globalSectionsIso (IsAdicRing.ideal_spec A).2.1).inv a) =
        iso1.inv (algebraMap A (AdicRing.CompletedAway A f1.elem) a) :=
      ConcreteCategory.congr_hom hcomp2 a
    have hgerm := TopCat.Presheaf.germ_res_apply
      (C := CommRingCat) (X := TopCat.of (carrier A))
      (structureSheaf (IsAdicRing.ideal_spec A).2.1).obj
      (homOfLE (le_top : basicOpen f1.elem ≤ ⊤)) p hp1
      ((globalSectionsIso (IsAdicRing.ideal_spec A).2.1).inv a)
    rw [hsec] at hgerm
    exact hgerm.symm
  let p' : Spf A := p
  have : IsLocalRing ((Spf A).presheaf.stalk p') := (Spf A).isLocalRing p'
  rw [hres, ← IsLocalRing.residue_ne_zero_iff_isUnit (R := (Spf A).presheaf.stalk p')]
  change (Spf A).residue p _ ≠ 0 ↔ _
  rw [← (stalkResidueFieldEquiv p).map_ne_zero_iff, stalkResidueFieldEquiv_residue_germ]
  have hinj : Function.Injective
      (algebraMap (A ⧸ (p : PrimeSpectrum A).asIdeal)
        (FractionRing (A ⧸ (p : PrimeSpectrum A).asIdeal))) :=
    IsFractionRing.injective _ _
  rw [map_ne_zero_iff _ hinj, Ne, Ideal.Quotient.eq_zero_iff_mem]

/-- Every morphism of locally ringed spaces `f : Spf A ⟶ Spf B` sends each open prime ideal
`p ∈ Spf A` to the prime pullback `(inducedRingHom f)⁻¹(p)`. -/
theorem coe_base_apply_eq_comap_inducedRingHom (f : Spf A ⟶ Spf B) (p : carrier A) :
    Subtype.val (f.base p : carrier B) = PrimeSpectrum.comap (inducedRingHom f) p.1 := by
  let p' : Spf A := p
  let q : carrier B := f.base p'
  ext b
  rw [← not_iff_not]
  change b ∉ (q : PrimeSpectrum B).asIdeal ↔ inducedRingHom f b ∉ p.1.asIdeal
  rw [← isUnit_germ_top_globalSectionsIso_inv_iff q b,
    ← isUnit_germ_top_globalSectionsIso_inv_iff p (inducedRingHom f b)]
  obtain ⟨M, hM⟩ : ∃ M : (structureSheaf (IsAdicRing.ideal_spec B).2.1).obj.obj (op ⊤) ⟶
      (structureSheaf (IsAdicRing.ideal_spec A).2.1).obj.obj (op ⊤), M = f.c.app (op ⊤) := ⟨_, rfl⟩
  have hsec : f.c.app (op ⊤) ((globalSectionsIso (IsAdicRing.ideal_spec B).2.1).inv b) =
      (globalSectionsIso (IsAdicRing.ideal_spec A).2.1).inv (inducedRingHom f b) := by
    have h1 : (globalSectionsIso (IsAdicRing.ideal_spec B).2.1).inv ≫ M =
        CommRingCat.ofHom (inducedRingHom f) ≫
          (globalSectionsIso (IsAdicRing.ideal_spec A).2.1).inv := by
      rw [Iso.eq_comp_inv, Category.assoc]
      exact CommRingCat.hom_ext (by subst hM; rfl)
    subst hM
    exact ConcreteCategory.congr_hom h1 b
  have hstalk := PresheafedSpace.stalkMap_germ_apply f.toHom ⊤ p' (Opens.mem_top p')
    ((globalSectionsIso (IsAdicRing.ideal_spec B).2.1).inv b)
  change (f.stalkMap p') _ =
    (Spf A).presheaf.germ ⊤ p (Opens.mem_top p) (f.c.app (op ⊤) _) at hstalk
  rw [hsec] at hstalk
  rw [← hstalk]
  have : IsLocalHom (f.stalkMap p').hom := LocallyRingedSpace.isLocalHomStalkMap f p'
  exact (isUnit_map_iff (f.stalkMap p').hom _).symm

/-- Automatic continuity: for any morphism of locally ringed spaces `f : Spf A ⟶ Spf B` between
formal spectra of adic rings of finite ideal type, the induced global-section ring homomorphism
`inducedRingHom f : B →+* A` is continuous with respect to the adic topologies of `B` and `A`. -/
theorem continuous_inducedRingHom (f : Spf A ⟶ Spf B) :
    Continuous (inducedRingHom f) := by
  refine IsAdic.continuous_of_map_le_radical (IsAdicRing.ideal_spec B).2.1
    (IsAdicRing.ideal_spec A).2.1 (IsAdicRing.ideal_spec B).1 ?_
  rw [Ideal.map_le_iff_le_comap]
  intro b hb
  rw [Ideal.mem_comap, Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro P ⟨hIP, hPprime⟩
  let p : carrier A := ⟨⟨P, hPprime⟩,
    (mem_carrier_iff_le (IsAdicRing.ideal_spec A).2.1).mpr hIP⟩
  let q : carrier B := f.base p
  have hfb : b ∈ (q : PrimeSpectrum B).asIdeal :=
    (mem_carrier_iff_le (IsAdicRing.ideal_spec B).2.1).mp q.2 hb
  change b ∈ (Subtype.val (f.base p : carrier B)).asIdeal at hfb
  rw [coe_base_apply_eq_comap_inducedRingHom f p] at hfb
  exact hfb

/-! ### 3. Full faithfulness of `Spf` on morphisms -/

private theorem preimage_basicOpen_eq {φ : B →+* A} (hφ : Continuous φ) (h : Spf A ⟶ Spf B)
    (hh_base : h.base = TopCat.ofHom (comap φ hφ)) (b : B) :
    (Opens.map h.base).obj (basicOpen b) = basicOpen (φ b) := by
  rw [hh_base]
  exact comap_basicOpen φ hφ b

private theorem c_app_basicOpen_eq_of_base_eq {φ : B →+* A} (hφ : Continuous φ)
    (f g : Spf A ⟶ Spf B)
    (hf_ind : inducedRingHom f = φ) (hg_ind : inducedRingHom g = φ)
    (hf_base : f.base = TopCat.ofHom (comap φ hφ))
    (hg_base : g.base = TopCat.ofHom (comap φ hφ)) (b : B) :
    f.c.app (op (basicOpen b)) ≫
      (Spf A).presheaf.map (eqToHom (congrArg op (preimage_basicOpen_eq hφ f hf_base b))) =
    g.c.app (op (basicOpen b)) ≫
      (Spf A).presheaf.map (eqToHom (congrArg op (preimage_basicOpen_eq hφ g hg_base b))) := by
  let isoB := basicOpenSectionsIso (IsAdicRing.ideal_spec B).2.1 (IsAdicRing.ideal_spec B).1 b
  let isoA := basicOpenSectionsIso (IsAdicRing.ideal_spec A).2.1 (IsAdicRing.ideal_spec A).1 (φ b)
  obtain ⟨Mf, hMf⟩ : ∃ Mf :
      (structureSheaf (IsAdicRing.ideal_spec B).2.1).obj.obj (op (basicOpen b)) ⟶
        (structureSheaf (IsAdicRing.ideal_spec A).2.1).obj.obj (op (basicOpen (φ b))),
      Mf = f.c.app (op (basicOpen b)) ≫
        (Spf A).presheaf.map
          (eqToHom (congrArg op (preimage_basicOpen_eq hφ f hf_base b))) := ⟨_, rfl⟩
  obtain ⟨Mg, hMg⟩ : ∃ Mg :
      (structureSheaf (IsAdicRing.ideal_spec B).2.1).obj.obj (op (basicOpen b)) ⟶
        (structureSheaf (IsAdicRing.ideal_spec A).2.1).obj.obj (op (basicOpen (φ b))),
      Mg = g.c.app (op (basicOpen b)) ≫
        (Spf A).presheaf.map
          (eqToHom (congrArg op (preimage_basicOpen_eq hφ g hg_base b))) := ⟨_, rfl⟩
  suffices hM : Mf = Mg by rw [← hMf, ← hMg, hM]
  rw [← cancel_epi isoB.inv, ← cancel_mono isoA.hom]
  apply CommRingCat.hom_ext
  set ψf : AdicRing.CompletedAway B b →+* AdicRing.CompletedAway A (φ b) :=
    (isoB.inv ≫ Mf ≫ isoA.hom).hom
  set ψg : AdicRing.CompletedAway B b →+* AdicRing.CompletedAway A (φ b) :=
    (isoB.inv ≫ Mg ≫ isoA.hom).hom
  have hcomp_one (h : Spf A ⟶ Spf B) (hh_ind : inducedRingHom h = φ)
      (hh_base : h.base = TopCat.ofHom (comap φ hφ))
      (Mh : (structureSheaf (IsAdicRing.ideal_spec B).2.1).obj.obj (op (basicOpen b)) ⟶
        (structureSheaf (IsAdicRing.ideal_spec A).2.1).obj.obj (op (basicOpen (φ b))))
      (hMh : Mh = h.c.app (op (basicOpen b)) ≫
        (Spf A).presheaf.map
          (eqToHom (congrArg op (preimage_basicOpen_eq hφ h hh_base b)))) :
      (isoB.inv ≫ Mh ≫ isoA.hom).hom.comp (algebraMap B (AdicRing.CompletedAway B b)) =
        (algebraMap A (AdicRing.CompletedAway A (φ b))).comp φ := by
    obtain ⟨Mtop, hMtop⟩ : ∃ Mtop :
        (structureSheaf (IsAdicRing.ideal_spec B).2.1).obj.obj (op ⊤) ⟶
          (structureSheaf (IsAdicRing.ideal_spec A).2.1).obj.obj (op ⊤),
        Mtop = h.c.app (op ⊤) := ⟨_, rfl⟩
    have hnat : (structureSheaf (IsAdicRing.ideal_spec B).2.1).obj.map
          (homOfLE (le_top : basicOpen b ≤ ⊤)).op ≫ Mh =
        Mtop ≫ (structureSheaf (IsAdicRing.ideal_spec A).2.1).obj.map
          (homOfLE (le_top : basicOpen (φ b) ≤ ⊤)).op := by
      let iB : (basicOpen b : Opens (Spf B)) ⟶ (⊤ : Opens (Spf B)) := homOfLE le_top
      let eqh := preimage_basicOpen_eq hφ h hh_base b
      have hP1 : ((Spf B).presheaf.map iB.op ≫ h.c.app (op (basicOpen b))) ≫
            (Spf A).presheaf.map (eqToHom (congrArg op eqh)) =
          (h.c.app (op (⊤ : Opens (Spf B))) ≫
            ((TopCat.Presheaf.pushforward CommRingCat h.base).obj (Spf A).presheaf).map iB.op) ≫
            (Spf A).presheaf.map (eqToHom (congrArg op eqh)) :=
        congrArg (· ≫ _) (h.c.naturality iB.op)
      let j1 : (basicOpen (φ b) : Opens (Spf A)) ⟶ (Opens.map h.base).obj (basicOpen b) :=
        eqToHom eqh.symm
      let j2 : (Opens.map h.base).obj (basicOpen b) ⟶ (Opens.map h.base).obj ⊤ :=
        (Opens.map h.base).map iB
      have hj : (Spf A).presheaf.map j2.op ≫ (Spf A).presheaf.map j1.op =
          (Spf A).presheaf.map (homOfLE (le_top : basicOpen (φ b) ≤ ⊤)).op :=
        ((Spf A).presheaf.map_comp j2.op j1.op).symm.trans
          (congrArg (Spf A).presheaf.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))
      have hP2 : (h.c.app (op (⊤ : Opens (Spf B))) ≫
            ((TopCat.Presheaf.pushforward CommRingCat h.base).obj (Spf A).presheaf).map iB.op) ≫
            (Spf A).presheaf.map (eqToHom (congrArg op eqh)) =
          h.c.app (op (⊤ : Opens (Spf B))) ≫
            (Spf A).presheaf.map (homOfLE (le_top : basicOpen (φ b) ≤ ⊤)).op := by
        have h4 : j1.op = eqToHom (congrArg op eqh) := Subsingleton.elim _ _
        rw [← h4]
        exact (Category.assoc _ _ _).trans
          (congrArg (h.c.app (op (⊤ : Opens (Spf B))) ≫ ·) hj)
      subst hMh hMtop
      exact (Category.assoc _ _ _).symm.trans (hP1.trans hP2)
    have htop_eq : (globalSectionsIso (IsAdicRing.ideal_spec B).2.1).inv ≫ Mtop =
        CommRingCat.ofHom φ ≫ (globalSectionsIso (IsAdicRing.ideal_spec A).2.1).inv := by
      rw [Iso.eq_comp_inv, Category.assoc, ← hh_ind]
      exact CommRingCat.hom_ext (by subst hMtop; rfl)
    have hcat : CommRingCat.ofHom (algebraMap B (AdicRing.CompletedAway B b)) ≫
          isoB.inv ≫ Mh ≫ isoA.hom =
        CommRingCat.ofHom φ ≫
          CommRingCat.ofHom (algebraMap A (AdicRing.CompletedAway A (φ b))) := by
      rw [← globalSectionsIso_inv_comp_basicOpenSectionsIso_hom
        (IsAdicRing.ideal_spec B).2.1 (IsAdicRing.ideal_spec B).1 b,
        Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
      rw [← Category.assoc ((structureSheaf _).obj.map _) Mh isoA.hom, hnat]
      rw [Category.assoc, ← Category.assoc _ Mtop _, htop_eq, Category.assoc,
        globalSectionsIso_inv_comp_basicOpenSectionsIso_hom
          (IsAdicRing.ideal_spec A).2.1 (IsAdicRing.ideal_spec A).1 (φ b)]
    exact congrArg CommRingCat.Hom.hom hcat
  have hψf := hcomp_one f hf_ind hf_base Mf hMf
  have hψg := hcomp_one g hg_ind hg_base Mg hMg
  have hcont_ψ (ψ : AdicRing.CompletedAway B b →+* AdicRing.CompletedAway A (φ b))
      (hψ : ψ.comp (algebraMap B (AdicRing.CompletedAway B b)) =
        (algebraMap A (AdicRing.CompletedAway A (φ b))).comp φ) :
      Continuous ψ := by
    refine IsAdic.continuous_of_map_le_radical (AdicRing.CompletedAway.isAdic B b)
      (AdicRing.CompletedAway.isAdic A (φ b)) ((IsAdicRing.ideal_spec B).1.map _) ?_
    rw [Ideal.map_map, hψ, ← Ideal.map_map]
    have hrad : (IsAdicRing.ideal B).map φ ≤ (IsAdicRing.ideal A).radical :=
      (IsAdicRing.ideal_spec B).2.1.map_le_radical_of_continuous (IsAdicRing.ideal_spec A).2.1 hφ
    exact (Ideal.map_mono hrad).trans (Ideal.map_radical_le _)
  exact AdicRing.CompletedAway.ringHom_ext B b (hcont_ψ ψf hψf) (hcont_ψ ψg hψg)
    (hψf.trans hψg.symm)

/-- Every morphism of locally ringed spaces `f : Spf A ⟶ Spf B` between formal spectra of adic
rings of finite ideal type is induced via `Spf.map` by its continuous global-section ring
homomorphism `inducedRingHom f`. -/
@[simp, grind =]
theorem map_inducedRingHom (f : Spf A ⟶ Spf B) :
    map (inducedRingHom f) (continuous_inducedRingHom f) = f := by
  set φ := inducedRingHom f
  have hcont : Continuous φ := continuous_inducedRingHom f
  set g := map φ hcont
  have hg_base : g.base = TopCat.ofHom (comap φ hcont) := map_base φ hcont
  have hbase_f : f.base = TopCat.ofHom (comap φ hcont) := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    exact (coe_base_apply_eq_comap_inducedRingHom f p).trans (coe_comap_apply φ hcont p).symm
  have hbase : g.base = f.base := hg_base.trans hbase_f.symm
  apply LocallyRingedSpace.Hom.ext'
  refine PresheafedSpace.Hom.ext _ _ hbase ?_
  let F : TopCat.Presheaf CommRingCat (TopCat.of (carrier B)) := (Spf B).presheaf
  let G : TopCat.Sheaf CommRingCat (TopCat.of (carrier B)) :=
    (TopCat.Sheaf.pushforward CommRingCat f.base).obj (Spf A).sheaf
  refine TopCat.Sheaf.hom_ext F G isBasis_basicOpen fun b ↦ ?_
  have h1 := c_app_basicOpen_eq_of_base_eq hcont g f (inducedRingHom_map φ hcont) rfl
    hg_base hbase_f b
  let ef := preimage_basicOpen_eq hcont f hbase_f b
  let eg := preimage_basicOpen_eq hcont g hg_base b
  let mf : (Spf A).presheaf.obj (op ((Opens.map f.base).obj (basicOpen b))) ⟶
      (Spf A).presheaf.obj (op (basicOpen (φ b))) :=
    (Spf A).presheaf.map (eqToHom (congrArg op ef))
  have : IsIso mf := inferInstance
  let lhs : (Spf B).presheaf.obj (op (basicOpen b)) ⟶
      (Spf A).presheaf.obj (op ((Opens.map f.base).obj (basicOpen b))) :=
    (g.c ≫ Functor.whiskerRight (eqToHom (congrArg (fun k ↦ (Opens.map k).op) hbase))
      (Spf A).presheaf).app (op (basicOpen b))
  suffices hlhs : lhs = f.c.app (op (basicOpen b)) from hlhs
  rw [← cancel_mono mf]
  have hlhs_comp : lhs ≫ mf =
      g.c.app (op (basicOpen b)) ≫ (Spf A).presheaf.map (eqToHom (congrArg op eg)) := by
    have hcomp : lhs ≫ mf = g.c.app (op (basicOpen b)) ≫
        (((Functor.whiskerRight (eqToHom (congrArg (fun k ↦ (Opens.map k).op) hbase))
          (Spf A).presheaf).app (op (basicOpen b))) ≫ mf) :=
      Category.assoc _ _ _
    have hwhisk : (Functor.whiskerRight (eqToHom (congrArg (fun k ↦ (Opens.map k).op) hbase))
          (Spf A).presheaf).app (op (basicOpen b)) =
        (Spf A).presheaf.map
          ((eqToHom (congrArg (fun k ↦ (Opens.map k).op) hbase)).app (op (basicOpen b))) :=
      rfl
    rw [hcomp, hwhisk, ← (Spf A).presheaf.map_comp]
    exact congrArg (fun i ↦ g.c.app (op (basicOpen b)) ≫ (Spf A).presheaf.map i)
      (Subsingleton.elim _ _)
  exact hlhs_comp.trans h1

end InducedRingHom

section HomEquiv

/-- The natural bijection between continuous ring homomorphisms `B →+* A` and morphisms of locally
ringed spaces `Spf A ⟶ Spf B` for adic rings `A` and `B` of finite ideal type. -/
noncomputable def homEquiv (A B : Type u) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [IsAdicRing A] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsAdicRing B] :
    {φ : B →+* A // Continuous φ} ≃ (Spf A ⟶ Spf B) where
  toFun φ := map φ.1 φ.2
  invFun f := ⟨inducedRingHom f, continuous_inducedRingHom f⟩
  left_inv φ := Subtype.ext (inducedRingHom_map φ.1 φ.2)
  right_inv f := map_inducedRingHom f

/-- Explicit definition of `Spf.homEquiv`. -/
theorem homEquiv_def (A B : Type u) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [IsAdicRing A] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsAdicRing B] :
    homEquiv A B =
      { toFun := fun φ ↦ map φ.1 φ.2
        invFun := fun f ↦ ⟨inducedRingHom f, continuous_inducedRingHom f⟩
        left_inv := fun φ ↦ Subtype.ext (inducedRingHom_map φ.1 φ.2)
        right_inv := fun f ↦ map_inducedRingHom f } :=
  rfl

/-- Applying `Spf.homEquiv` to a continuous ring homomorphism `φ` yields `Spf.map φ.1 φ.2`. -/
@[simp, grind =]
theorem homEquiv_apply {A B : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [IsAdicRing A] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsAdicRing B]
    (φ : {φ : B →+* A // Continuous φ}) :
    homEquiv A B φ = map φ.1 φ.2 :=
  rfl

/-- Applying the inverse of `Spf.homEquiv` to `f : Spf A ⟶ Spf B` recovers its continuous induced
global-section ring homomorphism. -/
@[simp, grind =]
theorem homEquiv_symm_apply {A B : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [IsAdicRing A] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsAdicRing B]
    (f : Spf A ⟶ Spf B) :
    (homEquiv A B).symm f = ⟨inducedRingHom f, continuous_inducedRingHom f⟩ :=
  rfl

/-- `Spf.homEquiv` sends the continuous identity homomorphism on `A` to `𝟙 (Spf A)`. -/
theorem homEquiv_id (A : Type u) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [IsAdicRing A] :
    homEquiv A A ⟨RingHom.id A, continuous_id⟩ = 𝟙 (Spf A) :=
  map_id

/-- `Spf.homEquiv` sends composition of continuous ring homomorphisms to opposite categorical
composition in `LocallyRingedSpace`. -/
theorem homEquiv_comp {A B C : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [IsAdicRing A] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsAdicRing B]
    [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsAdicRing C]
    (φ : {φ : B →+* A // Continuous φ}) (ψ : {ψ : C →+* B // Continuous ψ}) :
    homEquiv A C ⟨φ.1.comp ψ.1, φ.2.comp ψ.2⟩ = homEquiv A B φ ≫ homEquiv B C ψ :=
  map_comp φ.1 φ.2 ψ.1 ψ.2

end HomEquiv

end TauCeti.FormalScheme.Spf

/-! ### 4. Affine formal schemes and contravariant categorical equivalence -/

namespace AlgebraicGeometry.LocallyRingedSpace

/-- A locally ringed space `X` is an affine formal scheme if it is isomorphic in
`LocallyRingedSpace` to `Spf A` for some complete separated adic ring `A` of finite ideal type. -/
class IsAffineFormalScheme (X : LocallyRingedSpace.{u}) : Prop where
  /-- Existence of an adic ring of finite ideal type whose formal spectrum is isomorphic to `X`. -/
  exists_spf :
    ∃ (A : Type u) (_ : CommRing A) (_ : TopologicalSpace A) (_ : IsTopologicalRing A)
      (_ : TauCeti.IsAdicRing A), Nonempty (X ≅ TauCeti.FormalScheme.Spf A)

/-- Characterization of `IsAffineFormalScheme`: `X` is an affine formal scheme if and only if
there exists a complete separated adic ring `A` of finite ideal type with `X ≅ Spf A`. -/
@[grind =]
theorem isAffineFormalScheme_iff (X : LocallyRingedSpace.{u}) :
    X.IsAffineFormalScheme ↔
      ∃ (A : Type u) (_ : CommRing A) (_ : TopologicalSpace A) (_ : IsTopologicalRing A)
        (_ : TauCeti.IsAdicRing A), Nonempty (X ≅ TauCeti.FormalScheme.Spf A) :=
  ⟨fun h ↦ h.exists_spf, fun h ↦ ⟨h⟩⟩

namespace IsAffineFormalScheme

/-- Every formal spectrum `Spf A` of an adic ring of finite ideal type is an affine formal
scheme. -/
instance spf (A : Type u) [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [TauCeti.IsAdicRing A] :
    (TauCeti.FormalScheme.Spf A).IsAffineFormalScheme :=
  ⟨⟨A, inferInstance, inferInstance, inferInstance, inferInstance, ⟨Iso.refl _⟩⟩⟩

/-- Being an affine formal scheme transfers along isomorphisms of locally ringed spaces. -/
theorem of_iso {X Y : LocallyRingedSpace.{u}} (e : X ≅ Y)
    [hX : X.IsAffineFormalScheme] : Y.IsAffineFormalScheme := by
  obtain ⟨A, hCR, hTS, hTR, hAdic, ⟨eX⟩⟩ := hX.exists_spf
  exact ⟨⟨A, hCR, hTS, hTR, hAdic, ⟨e.symm ≪≫ eX⟩⟩⟩

end IsAffineFormalScheme

/-- Isomorphic locally ringed spaces are simultaneously affine formal schemes. -/
theorem isAffineFormalScheme_iff_of_iso {X Y : LocallyRingedSpace.{u}} (e : X ≅ Y) :
    X.IsAffineFormalScheme ↔ Y.IsAffineFormalScheme :=
  ⟨fun _ ↦ IsAffineFormalScheme.of_iso e, fun _ ↦ IsAffineFormalScheme.of_iso e.symm⟩

/-- The underlying topological space of every affine formal scheme is a `T₀` space. -/
theorem t0Space_of_isAffineFormalScheme (X : LocallyRingedSpace.{u})
    [hX : X.IsAffineFormalScheme] : T0Space X := by
  obtain ⟨A, _, _, _, _, ⟨e⟩⟩ := hX.exists_spf
  let hTop : (X : Type u) ≃ₜ TauCeti.FormalScheme.Spf.carrier A :=
    TopCat.homeoOfIso (LocallyRingedSpace.forgetToTop.mapIso e)
  exact hTop.isEmbedding.t0Space

/-- The object property on `LocallyRingedSpace` cutting out affine formal schemes. -/
def isAffineFormalScheme : ObjectProperty LocallyRingedSpace.{u} :=
  fun X ↦ X.IsAffineFormalScheme

/-- A locally ringed space satisfies the object property `isAffineFormalScheme` if and only if it
is an affine formal scheme. -/
@[simp, grind =]
theorem prop_isAffineFormalScheme_iff (X : LocallyRingedSpace.{u}) :
    isAffineFormalScheme X ↔ X.IsAffineFormalScheme :=
  Iff.rfl

/-- `LocallyRingedSpace.isAffineFormalScheme` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsIsAffineFormalScheme :
    isAffineFormalScheme.{u}.IsClosedUnderIsomorphisms where
  of_iso e hX := @IsAffineFormalScheme.of_iso _ _ e hX

namespace IsAffineFormalScheme

/-- Every ordinary affine scheme `Spec.locallyRingedSpaceObj R` is an affine formal scheme via the
discrete topology on `R`. -/
instance specLocallyRingedSpaceObj (R : CommRingCat.{u}) :
    (Spec.locallyRingedSpaceObj R).IsAffineFormalScheme := by
  let Rd := TauCeti.AdicTopCommRingCat.ofDiscrete R
  have : DiscreteTopology Rd := inferInstance
  have heq : Spec.locallyRingedSpaceObj (CommRingCat.of Rd) = Spec.locallyRingedSpaceObj R := rfl
  let e : Spec.locallyRingedSpaceObj R ≅ TauCeti.FormalScheme.Spf Rd :=
    eqToIso heq.symm ≪≫ (TauCeti.FormalScheme.Spf.discreteIsoSpec Rd).symm
  exact @of_iso _ _ e.symm inferInstance

/-- For every scheme `Spec R`, its underlying locally ringed space `(Spec R).toLocallyRingedSpace`
is an affine formal scheme. -/
instance specToLocallyRingedSpace (R : CommRingCat.{u}) :
    (Spec R).toLocallyRingedSpace.IsAffineFormalScheme :=
  specLocallyRingedSpaceObj R

end IsAffineFormalScheme

end AlgebraicGeometry.LocallyRingedSpace

namespace TauCeti.FormalScheme

/-- The category of affine formal schemes, defined as the full subcategory of `LocallyRingedSpace`
spanned by objects satisfying `LocallyRingedSpace.IsAffineFormalScheme`. -/
abbrev AffineFormalScheme : Type (u + 1) :=
  ObjectProperty.FullSubcategory LocallyRingedSpace.isAffineFormalScheme.{u}

/-- The contravariant formal spectrum functor `AdicTopCommRingCatᵒᵖ ⥤ LocallyRingedSpace`. -/
noncomputable def spfFunctor : AdicTopCommRingCat.{u}ᵒᵖ ⥤ LocallyRingedSpace.{u} where
  obj R := Spf R.unop
  map {R S} f := Spf.map (A := R.unop) (B := S.unop)
    (f.unop.hom.val : (S.unop : Type u) →+* (R.unop : Type u)) f.unop.hom.property
  map_id R := Spf.map_id (A := R.unop)
  map_comp {R S T} f g :=
    Spf.map_comp (A := R.unop) (B := S.unop) (C := T.unop)
      (f.unop.hom.val : (S.unop : Type u) →+* (R.unop : Type u)) f.unop.hom.property
      (g.unop.hom.val : (T.unop : Type u) →+* (S.unop : Type u)) g.unop.hom.property

/-- Explicit definition of `TauCeti.FormalScheme.spfFunctor` on objects and morphisms. -/
theorem spfFunctor_def :
    spfFunctor.{u} =
      { obj := fun R ↦ Spf R.unop
        map := fun {R S} f ↦ Spf.map (A := R.unop) (B := S.unop)
          (f.unop.hom.val : (S.unop : Type u) →+* (R.unop : Type u)) f.unop.hom.property
        map_id := fun R ↦ Spf.map_id (A := R.unop)
        map_comp := fun {R S T} f g ↦ Spf.map_comp (A := R.unop) (B := S.unop) (C := T.unop)
          (f.unop.hom.val : (S.unop : Type u) →+* (R.unop : Type u)) f.unop.hom.property
          (g.unop.hom.val : (T.unop : Type u) →+* (S.unop : Type u)) g.unop.hom.property } :=
  rfl

/-- On objects, `spfFunctor` sends `op R` to the formal spectrum `Spf R`. -/
@[simp, grind =]
theorem spfFunctor_obj (R : AdicTopCommRingCat.{u}ᵒᵖ) :
    spfFunctor.obj R = Spf R.unop :=
  rfl

/-- On morphisms, `spfFunctor` sends an opposite continuous ring homomorphism to the induced
morphism of formal spectra via `Spf.map`. -/
@[simp, grind =]
theorem spfFunctor_map {R S : AdicTopCommRingCat.{u}ᵒᵖ} (f : R ⟶ S) :
    spfFunctor.map f =
      Spf.map (A := R.unop) (B := S.unop)
        (f.unop.hom.val : (S.unop : Type u) →+* (R.unop : Type u)) f.unop.hom.property :=
  rfl

/-- The contravariant formal spectrum functor `spfFunctor` is fully faithful. -/
noncomputable def spfFunctorFullyFaithful : spfFunctor.{u}.FullyFaithful where
  preimage {R S} f :=
    Quiver.Hom.op (ObjectProperty.homMk
      (⟨Spf.inducedRingHom (A := R.unop) (B := S.unop) f,
        Spf.continuous_inducedRingHom (A := R.unop) (B := S.unop) f⟩ :
        S.unop.obj ⟶ R.unop.obj))
  map_preimage {R S} f := Spf.map_inducedRingHom (A := R.unop) (B := S.unop) f
  preimage_map {R S} f := by
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    apply Subtype.ext
    exact Spf.inducedRingHom_map (A := R.unop) (B := S.unop)
      (f.unop.hom.val : (S.unop : Type u) →+* (R.unop : Type u)) f.unop.hom.property

/-- `spfFunctor` is a full functor. -/
instance instFullSpfFunctor : spfFunctor.{u}.Full :=
  spfFunctorFullyFaithful.full

/-- `spfFunctor` is a faithful functor. -/
instance instFaithfulSpfFunctor : spfFunctor.{u}.Faithful :=
  spfFunctorFullyFaithful.faithful

/-- A locally ringed space lies in the essential image of `spfFunctor` if and only if it is an
affine formal scheme. -/
@[simp, grind =]
theorem essImage_spfFunctor_iff (X : LocallyRingedSpace.{u}) :
    spfFunctor.essImage X ↔ X.IsAffineFormalScheme := by
  constructor
  · rintro ⟨R, ⟨e⟩⟩
    exact @LocallyRingedSpace.IsAffineFormalScheme.of_iso _ _ e
      (LocallyRingedSpace.IsAffineFormalScheme.spf R.unop)
  · intro hX
    obtain ⟨A, hCR, hTS, hTR, hAdic, ⟨e⟩⟩ := hX.exists_spf
    exact ⟨op (@AdicTopCommRingCat.of A hCR hTS hTR hAdic), ⟨e.symm⟩⟩

/-- The essential image of `spfFunctor` coincides with
`LocallyRingedSpace.isAffineFormalScheme`. -/
theorem essImage_spfFunctor_eq :
    spfFunctor.{u}.essImage = LocallyRingedSpace.isAffineFormalScheme.{u} := by
  ext X
  exact essImage_spfFunctor_iff X

/-- Equivalence of categories between the opposite category `AdicTopCommRingCatᵒᵖ` of complete
separated adic rings of finite ideal type and the category `AffineFormalScheme` of affine formal
schemes. -/
noncomputable def adicTopCommRingCatOpEquivAffineFormalScheme :
    AdicTopCommRingCat.{u}ᵒᵖ ≌ AffineFormalScheme.{u} :=
  spfFunctor.{u}.toEssImage.asEquivalence.trans
    (ObjectProperty.fullSubcategoryCongr essImage_spfFunctor_eq.{u})

/-- Explicit definition of `TauCeti.FormalScheme.adicTopCommRingCatOpEquivAffineFormalScheme`. -/
theorem adicTopCommRingCatOpEquivAffineFormalScheme_def :
    adicTopCommRingCatOpEquivAffineFormalScheme.{u} =
      spfFunctor.{u}.toEssImage.asEquivalence.trans
        (ObjectProperty.fullSubcategoryCongr essImage_spfFunctor_eq.{u}) :=
  rfl

/-- The underlying locally ringed space of the forward equivalence functor applied to `R` is
`Spf R.unop`. -/
@[simp, grind =]
theorem adicTopCommRingCatOpEquivAffineFormalScheme_functor_obj_obj
    (R : AdicTopCommRingCat.{u}ᵒᵖ) :
    (adicTopCommRingCatOpEquivAffineFormalScheme.functor.obj R).obj = Spf R.unop :=
  rfl

/-- The underlying locally ringed space morphism of the forward equivalence functor applied to `f`
agrees with `spfFunctor.map f`. -/
@[simp, grind =]
theorem adicTopCommRingCatOpEquivAffineFormalScheme_functor_map_hom
    {R S : AdicTopCommRingCat.{u}ᵒᵖ} (f : R ⟶ S) :
    (adicTopCommRingCatOpEquivAffineFormalScheme.functor.map f).hom = spfFunctor.map f :=
  rfl

end TauCeti.FormalScheme

/-! ### 5. Formal power series `R⟦X⟧` and scheme-versus-formal-scheme separation witnesses -/

namespace PowerSeries

/-- The principal ideal `(X)` generated by the indeterminate in the formal power series ring
`R⟦X⟧`. -/
noncomputable def xIdeal (R : Type u) [CommRing R] : Ideal R⟦X⟧ :=
  Ideal.span {PowerSeries.X}

/-- Explicit definition of `PowerSeries.xIdeal`. -/
theorem xIdeal_def (R : Type u) [CommRing R] :
    xIdeal R = Ideal.span {PowerSeries.X} :=
  rfl

/-- The ideal `(X)` in `R⟦X⟧` is the preimage of `(0)` under `PowerSeries.constantCoeff`. -/
theorem xIdeal_eq_ker_constantCoeff (R : Type u) [CommRing R] :
    xIdeal R = (⊥ : Ideal R).comap PowerSeries.constantCoeff := by
  rw [xIdeal_def, ← PowerSeries.ker_constantCoeff, RingHom.ker_eq_comap_bot]

/-- The principal ideal `(X)` in `R⟦X⟧` is finitely generated. -/
theorem fg_xIdeal (R : Type u) [CommRing R] : (xIdeal R).FG :=
  Submodule.fg_span_singleton PowerSeries.X

/-- For any commutative ring `R`, the formal power series ring `R⟦X⟧` is `(X)`-adically separated
and complete. -/
theorem isAdicComplete_xIdeal (R : Type u) [CommRing R] :
    IsAdicComplete (xIdeal R) R⟦X⟧ := by
  rw [xIdeal_eq_ker_constantCoeff]
  exact PowerSeries.isAdicComplete_comap_constantCoeff (⊥ : Ideal R)

/-- The formal power series ring `R⟦X⟧` equipped with the `(X)`-adic topology, bundled as an object
of `TauCeti.AdicTopCommRingCat`. -/
noncomputable def adicTopCommRingCat (R : Type u) [CommRing R] : TauCeti.AdicTopCommRingCat.{u} :=
  let _ : WithIdeal R⟦X⟧ := ⟨xIdeal R⟩
  have hAdic : IsAdic (xIdeal R) := rfl
  have : TauCeti.IsAdicRing R⟦X⟧ := ⟨⟨xIdeal R, fg_xIdeal R, hAdic, isAdicComplete_xIdeal R⟩⟩
  TauCeti.AdicTopCommRingCat.of R⟦X⟧

/-- Explicit definition of `PowerSeries.adicTopCommRingCat`. -/
theorem adicTopCommRingCat_def (R : Type u) [CommRing R] :
    adicTopCommRingCat R =
      (let _ : WithIdeal R⟦X⟧ := ⟨xIdeal R⟩
       have hAdic : IsAdic (xIdeal R) := rfl
       have : TauCeti.IsAdicRing R⟦X⟧ := ⟨⟨xIdeal R, fg_xIdeal R, hAdic, isAdicComplete_xIdeal R⟩⟩
       TauCeti.AdicTopCommRingCat.of R⟦X⟧) :=
  rfl

/-- Coercing `PowerSeries.adicTopCommRingCat R` to a type recovers `R⟦X⟧`. -/
@[grind =]
theorem coe_adicTopCommRingCat (R : Type u) [CommRing R] :
    (adicTopCommRingCat R : Type u) = R⟦X⟧ :=
  rfl

/-- The underlying topological space of `Spf(R⟦X⟧)` (for the `(X)`-adic topology) is canonically
homeomorphic to `PrimeSpectrum R`. -/
noncomputable def spfAdicTopCommRingCatHomeomorph (R : Type u) [CommRing R] :
    (TauCeti.FormalScheme.Spf (adicTopCommRingCat R) : Type u) ≃ₜ
      PrimeSpectrum R :=
  let _ : TopologicalSpace R⟦X⟧ := (adicTopCommRingCat R).instTopologicalSpace
  let hAdic : IsAdic (xIdeal R) := rfl
  let eQuot : (R⟦X⟧ ⧸ xIdeal R) ≃+* R :=
    (Ideal.quotEquivOfEq (by rw [xIdeal_def, PowerSeries.ker_constantCoeff])).trans
      (RingHom.quotientKerEquivOfRightInverse (f := PowerSeries.constantCoeff (R := R))
        (g := PowerSeries.C) PowerSeries.constantCoeff_C)
  (TauCeti.FormalScheme.Spf.homeomorphSpecQuotient hAdic).trans
    (PrimeSpectrum.homeomorphOfRingEquiv eQuot)

/-- Explicit definition of `PowerSeries.spfAdicTopCommRingCatHomeomorph`. -/
theorem spfAdicTopCommRingCatHomeomorph_def (R : Type u) [CommRing R] :
    spfAdicTopCommRingCatHomeomorph R =
      (let _ : TopologicalSpace R⟦X⟧ := (adicTopCommRingCat R).instTopologicalSpace
       let hAdic : IsAdic (xIdeal R) := rfl
       let eQuot : (R⟦X⟧ ⧸ xIdeal R) ≃+* R :=
         (Ideal.quotEquivOfEq (by rw [xIdeal_def, PowerSeries.ker_constantCoeff])).trans
           (RingHom.quotientKerEquivOfRightInverse (f := PowerSeries.constantCoeff (R := R))
             (g := PowerSeries.C) PowerSeries.constantCoeff_C)
       (TauCeti.FormalScheme.Spf.homeomorphSpecQuotient hAdic).trans
         (PrimeSpectrum.homeomorphOfRingEquiv eQuot)) :=
  rfl

/-- On points, `PowerSeries.spfAdicTopCommRingCatHomeomorph R` sends an open prime ideal `p` of
`R⟦X⟧` to its contraction along `PowerSeries.C : R →+* R⟦X⟧`. -/
@[simp, grind =]
theorem spfAdicTopCommRingCatHomeomorph_apply (R : Type u) [CommRing R]
    (p : (TauCeti.FormalScheme.Spf (adicTopCommRingCat R) : Type u)) :
    spfAdicTopCommRingCatHomeomorph R p = PrimeSpectrum.comap PowerSeries.C p.1 := by
  let _ : TopologicalSpace R⟦X⟧ := (adicTopCommRingCat R).instTopologicalSpace
  have hAdic : IsAdic (xIdeal R) := rfl
  let p' : TauCeti.FormalScheme.Spf.carrier R⟦X⟧ := p
  apply PrimeSpectrum.ext
  ext x
  change Ideal.Quotient.mk (xIdeal R) (PowerSeries.C x) ∈
    (TauCeti.FormalScheme.Spf.homeomorphSpecQuotient hAdic p').asIdeal ↔
    PowerSeries.C x ∈ p'.1.asIdeal
  rw [TauCeti.FormalScheme.Spf.homeomorphSpecQuotient_apply_asIdeal]
  refine ⟨fun hx ↦ ?_, fun hx ↦ Ideal.mem_map_of_mem _ hx⟩
  rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hx
  rcases hx with ⟨f, hf, hfx⟩
  have hsub : f - PowerSeries.C x ∈ xIdeal R := Ideal.Quotient.eq.mp hfx
  have hxle : xIdeal R ≤ p'.1.asIdeal :=
    (TauCeti.FormalScheme.Spf.mem_carrier_iff_le hAdic).mp p'.2
  have hsub' : f - PowerSeries.C x ∈ p'.1.asIdeal := hxle hsub
  simpa using p'.1.asIdeal.sub_mem hf hsub'

/-- The underlying prime ideal of `(PowerSeries.spfAdicTopCommRingCatHomeomorph R).symm q` is the
preimage of `q` under `PowerSeries.constantCoeff : R⟦X⟧ →+* R`. -/
@[simp, grind =]
theorem coe_spfAdicTopCommRingCatHomeomorph_symm_apply (R : Type u) [CommRing R]
    (q : PrimeSpectrum R) :
    (((spfAdicTopCommRingCatHomeomorph R).symm q).1 : PrimeSpectrum R⟦X⟧) =
      PrimeSpectrum.comap PowerSeries.constantCoeff q := by
  let _ : TopologicalSpace R⟦X⟧ := (adicTopCommRingCat R).instTopologicalSpace
  have hAdic : IsAdic (xIdeal R) := rfl
  let eQuot : (R⟦X⟧ ⧸ xIdeal R) ≃+* R :=
    (Ideal.quotEquivOfEq (by rw [xIdeal_def, PowerSeries.ker_constantCoeff])).trans
      (RingHom.quotientKerEquivOfRightInverse (f := PowerSeries.constantCoeff (R := R))
        (g := PowerSeries.C) PowerSeries.constantCoeff_C)
  change ((TauCeti.FormalScheme.Spf.homeomorphSpecQuotient hAdic).symm
    (PrimeSpectrum.comap (eQuot : R⟦X⟧ ⧸ xIdeal R →+* R) q) : PrimeSpectrum R⟦X⟧) = _
  rw [TauCeti.FormalScheme.Spf.coe_homeomorphSpecQuotient_symm_apply,
    ← PrimeSpectrum.comap_comp_apply]
  rfl

/-- Over any nontrivial commutative ring `R`, the formal spectrum `Spf(R⟦X⟧)` is nonempty. -/
instance instNonemptySpfAdicTopCommRingCat (R : Type u) [CommRing R] [Nontrivial R] :
    Nonempty (TauCeti.FormalScheme.spfFunctor.obj (op (adicTopCommRingCat R))) :=
  let p : PrimeSpectrum R := Classical.arbitrary (PrimeSpectrum R)
  ⟨(spfAdicTopCommRingCatHomeomorph R).symm p⟩

/-- For any field `k`, the affine formal scheme `Spf(k⟦X⟧)` is not isomorphic in
`LocallyRingedSpace` to the underlying locally ringed space of any ordinary scheme `S`. -/
theorem not_exists_scheme_iso_spf_powerSeries (k : Type u) [Field k] :
    ¬ ∃ S : Scheme.{u},
      Nonempty (S.toLocallyRingedSpace ≅
        TauCeti.FormalScheme.spfFunctor.obj (op (adicTopCommRingCat k))) := by
  rintro ⟨S, ⟨eLRS⟩⟩
  let X := TauCeti.FormalScheme.spfFunctor.obj (op (adicTopCommRingCat k))
  have hHomeoX : (X : Type u) ≃ₜ PrimeSpectrum k := spfAdicTopCommRingCatHomeomorph k
  have hUniqueSpec : Unique (PrimeSpectrum k) := inferInstance
  have hUniqueX : Unique X := hHomeoX.toEquiv.unique
  let hTop : (S : Type u) ≃ₜ (X : Type u) :=
    TopCat.homeoOfIso (LocallyRingedSpace.forgetToTop.mapIso eLRS)
  have hUniqueS : Unique S := hTop.toEquiv.unique
  let s0 : S := default
  obtain ⟨W, hWaff, hs0W, -⟩ := exists_isAffineOpen_mem_and_subset (X := S) (U := ⊤)
    (Opens.mem_top s0)
  have hWtop : W = ⊤ := by
    ext x
    exact ⟨fun _ ↦ trivial, fun _ ↦ Subsingleton.elim s0 x ▸ hs0W⟩
  rw [hWtop] at hWaff
  have hAffS : IsAffine S := by
    have : IsAffine (⊤ : S.Opens) := hWaff
    exact IsAffine.of_isIso S.topIso.inv
  let eSpecS : S ≅ Spec Γ(S, ⊤) := S.isoSpec
  let hSpecHomeo : (S : Type u) ≃ₜ PrimeSpectrum Γ(S, ⊤) :=
    TopCat.homeoOfIso (Scheme.forgetToTop.mapIso eSpecS)
  have hSubSpecΓ : Subsingleton (PrimeSpectrum Γ(S, ⊤)) :=
    hSpecHomeo.symm.injective.subsingleton
  let isoΓ1 : Γ(S, ⊤) ≅ X.presheaf.obj (op ⊤) :=
    (LocallyRingedSpace.Γ.mapIso eLRS.op).symm
  let isoΓ2 : X.presheaf.obj (op ⊤) ≅ CommRingCat.of (adicTopCommRingCat k) :=
    TauCeti.FormalScheme.Spf.globalSectionsIso
      (TauCeti.IsAdicRing.ideal_spec (adicTopCommRingCat k)).2.1
  let ringEqv : Γ(S, ⊤) ≃+* k⟦X⟧ := (isoΓ1 ≪≫ isoΓ2).commRingCatIsoToRingEquiv
  have hSubPower : Subsingleton (PrimeSpectrum k⟦X⟧) :=
    (PrimeSpectrum.homeomorphOfRingEquiv ringEqv).symm.injective.subsingleton
  have hPrimeBot : (⊥ : Ideal k⟦X⟧).IsPrime := by
    rw [Ideal.isPrime_iff]
    refine ⟨bot_ne_top, fun {a b} hab ↦ ?_⟩
    exact (mul_eq_zero.mp (Ideal.mem_bot.mp hab)).imp Ideal.mem_bot.mpr Ideal.mem_bot.mpr
  have hMaxX : (xIdeal k).IsMaximal := by
    let eQuot : (k⟦X⟧ ⧸ xIdeal k) ≃+* k :=
      (Ideal.quotEquivOfEq (by rw [xIdeal_def, PowerSeries.ker_constantCoeff])).trans
        (RingHom.quotientKerEquivOfRightInverse (f := PowerSeries.constantCoeff (R := k))
          (g := PowerSeries.C) PowerSeries.constantCoeff_C)
    exact Ideal.Quotient.maximal_of_isField _ (eQuot.toMulEquiv.isField (Field.toIsField k))
  let p0 : PrimeSpectrum k⟦X⟧ := ⟨⊥, hPrimeBot⟩
  let pX : PrimeSpectrum k⟦X⟧ := ⟨xIdeal k, hMaxX.isPrime⟩
  have hp_eq : p0 = pX := Subsingleton.elim p0 pX
  have hX_mem : (PowerSeries.X : k⟦X⟧) ∈ (⊥ : Ideal k⟦X⟧) := by
    have : (PowerSeries.X : k⟦X⟧) ∈ pX.asIdeal := Ideal.subset_span rfl
    rwa [← hp_eq] at this
  exact PowerSeries.X_ne_zero (Ideal.mem_bot.mp hX_mem)

end PowerSeries

namespace AlgebraicGeometry.LocallyRingedSpace

private inductive IndiscretePair : Type
  | fst : IndiscretePair
  | snd : IndiscretePair

private instance : TopologicalSpace IndiscretePair := ⊤

private theorem indiscretePair_specializes (x y : IndiscretePair) : x ⤳ y := by
  rw [specializes_iff_nhds]
  intro s hs
  rw [mem_nhds_iff] at hs ⊢
  obtain ⟨u, hus, hu_open, hyu⟩ := hs
  rw [TopologicalSpace.isOpen_top_iff] at hu_open
  rcases hu_open with rfl | rfl
  · exact False.elim hyu
  · exact ⟨Set.univ, hus, isOpen_univ, trivial⟩

/-- There exists a nontrivial locally ringed space (a two-point indiscrete space carrying the
constant sheaf `ℚ`) that is not an affine formal scheme. -/
theorem exists_nontrivial_not_isAffineFormalScheme :
    ∃ X : LocallyRingedSpace.{0}, Nontrivial X ∧ ¬ X.IsAffineFormalScheme := by
  classical
  let T : TopCat.{0} := TopCat.of IndiscretePair
  let S := skyscraperSheaf (X := T) (IndiscretePair.fst : T) (CommRingCat.of ℚ)
  let X : LocallyRingedSpace.{0} :=
    { carrier := T
      presheaf := S.obj
      IsSheaf := S.property
      isLocalRing := fun y ↦ by
        let iso : TopCat.Presheaf.stalk (C := CommRingCat) S.obj y ≅ CommRingCat.of ℚ :=
          skyscraperPresheafStalkOfSpecializes (X := T) (IndiscretePair.fst : T)
            (CommRingCat.of ℚ) (indiscretePair_specializes IndiscretePair.fst y)
        exact iso.commRingCatIsoToRingEquiv.symm.isLocalRing }
  have hne : (IndiscretePair.fst : X) ≠ (IndiscretePair.snd : X) := by
    intro h
    cases h
  refine ⟨X, ⟨⟨IndiscretePair.fst, IndiscretePair.snd, hne⟩⟩, ?_⟩
  intro hAff
  have hT0 : T0Space X := t0Space_of_isAffineFormalScheme X
  have hInsep : @Inseparable X _ IndiscretePair.fst IndiscretePair.snd :=
    inseparable_iff_specializes_and.mpr
      ⟨indiscretePair_specializes IndiscretePair.fst IndiscretePair.snd,
        indiscretePair_specializes IndiscretePair.snd IndiscretePair.fst⟩
  exact hne (@Inseparable.eq X _ hT0 _ _ hInsep)

/-- There exists a nontrivial locally ringed space (`Spf(ℤ⟦X⟧)`) that is an affine formal
scheme. -/
theorem exists_nontrivial_isAffineFormalScheme :
    ∃ X : LocallyRingedSpace.{0}, Nontrivial X ∧ X.IsAffineFormalScheme := by
  let A := PowerSeries.adicTopCommRingCat ℤ
  let X : LocallyRingedSpace.{0} := TauCeti.FormalScheme.spfFunctor.obj (op A)
  let hHomeo : (X : Type) ≃ₜ PrimeSpectrum ℤ := PowerSeries.spfAdicTopCommRingCatHomeomorph ℤ
  let q0 : PrimeSpectrum ℤ := ⟨⊥, by
    rw [Ideal.isPrime_iff]
    exact ⟨bot_ne_top, fun {a b} hab ↦
      (mul_eq_zero.mp (Ideal.mem_bot.mp hab)).imp Ideal.mem_bot.mpr Ideal.mem_bot.mpr⟩⟩
  obtain ⟨m, hm, h2m⟩ := (Ideal.span {(2 : ℤ)}).exists_le_maximal (by
    rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
    omega)
  have hm_ne : m ≠ ⊥ := by
    intro h
    have h20 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := h ▸ h2m (Ideal.subset_span rfl)
    exact absurd (Ideal.mem_bot.mp h20) (by decide)
  let qm : PrimeSpectrum ℤ := ⟨m, hm.isPrime⟩
  have hq : q0 ≠ qm := fun h ↦ hm_ne (congrArg PrimeSpectrum.asIdeal h).symm
  exact ⟨X, ⟨⟨hHomeo.symm q0, hHomeo.symm qm, fun h ↦ hq (hHomeo.symm.injective h)⟩⟩,
    IsAffineFormalScheme.spf A⟩

end AlgebraicGeometry.LocallyRingedSpace
