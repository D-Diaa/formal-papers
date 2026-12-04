module

public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth

import Mathlib.RingTheory.EssentialFiniteness
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType
import TauCeti.AlgebraicGeometry.Scheme.Regular.LocalRing
import TauCeti.RingTheory.Ideal.MinimalPrime.Localization
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.RegularLocalRing.Smooth
import TauCeti.RingTheory.Smooth.Field

/-!
# Equidimensional Smooth Locus and Krull-Dimension Transfer

This module develops two general tools for proving `SmoothOfRelativeDimension d` on Hilbert
schemes: the open smooth locus `smoothDimLocus f d` of relative dimension `d`, and Krull-dimension
transfer along an irreducible curve passing through two closed points.

## Main declarations

- `smoothDimLocus`, `le_smoothDimLocus`, `mem_smoothDimLocus_iff`,
  `smoothOfRelativeDimension_of_smoothDimLocus_eq_top`,
  `smoothOfRelativeDimension_of_forall_closedPoints_mem_smoothDimLocus`.
- `preimage_smoothDimLocus_eq`, `mem_smoothDimLocus_of_isOpenImmersion`.
- `mem_smoothDimLocus_of_isRegularLocalRing_stalk`,
  `mem_smoothDimLocus_spec_of_isRegularLocalRing`,
  `isRegularLocalRing_and_height_of_mem_smoothDimLocus_spec`.
- `smoothDimLocus_id_eq_top`, `smoothDimLocus_id_spec_field_eq_bot`.
- `le_ringKrullDim_localization_of_prime_le_two_maximals`.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

section SmoothDimLocus

/-- The open locus of points in `X` admitting an open neighborhood on which `f : X ⟶ Y` is smooth
of relative dimension `d`. -/
def smoothDimLocus {X Y : Scheme.{u}} (f : X ⟶ Y) (d : ℕ) : X.Opens :=
  sSup {W : X.Opens | SmoothOfRelativeDimension d (W.ι ≫ f)}

/-- Any open `W ⊆ X` on which `W.ι ≫ f` is smooth of relative dimension `d` lies in
`smoothDimLocus f d`. -/
theorem le_smoothDimLocus {X Y : Scheme.{u}} (f : X ⟶ Y) (d : ℕ) {W : X.Opens}
    [hW : SmoothOfRelativeDimension d (W.ι ≫ f)] : W ≤ smoothDimLocus f d :=
  le_sSup hW

/-- A point `x : X` belongs to `smoothDimLocus f d` iff it admits an open neighborhood `W` on
which `W.ι ≫ f` is smooth of relative dimension `d`. -/
theorem mem_smoothDimLocus_iff {X Y : Scheme.{u}} (f : X ⟶ Y) (d : ℕ) {x : X} :
    x ∈ smoothDimLocus f d ↔ ∃ W : X.Opens, x ∈ W ∧ SmoothOfRelativeDimension d (W.ι ≫ f) := by
  simp only [smoothDimLocus, TopologicalSpace.Opens.mem_sSup, Set.mem_ofPred_eq]
  exact ⟨fun ⟨W, hW, hx⟩ ↦ ⟨W, hx, hW⟩, fun ⟨W, hx, hW⟩ ↦ ⟨W, hW, hx⟩⟩

/-- If `smoothDimLocus f d = ⊤`, then `f` is smooth of relative dimension `d`. -/
theorem smoothOfRelativeDimension_of_smoothDimLocus_eq_top {X Y : Scheme.{u}} (f : X ⟶ Y)
    (d : ℕ) (h : smoothDimLocus f d = ⊤) : SmoothOfRelativeDimension d f := by
  refine ⟨fun x ↦ ?_⟩
  have hx : x ∈ smoothDimLocus f d := h.symm ▸ trivial
  obtain ⟨W, hxW, hW⟩ := (mem_smoothDimLocus_iff f d).1 hx
  obtain ⟨U, V, -, hxV, e, hstd⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension_of_comp_ι f W d hxW
  exact ⟨U.1, U.2, V.1, V.2, hxV, e, hstd⟩

/-- Over a field `K`, a locally finite-type `K`-scheme morphism `f : X ⟶ Spec K` is smooth of
relative dimension `d` if every closed point of `X` belongs to `smoothDimLocus f d`. -/
theorem smoothOfRelativeDimension_of_forall_closedPoints_mem_smoothDimLocus {K : Type u} [Field K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] (d : ℕ)
    (h : ∀ x : X, IsClosed ({x} : Set X) → x ∈ smoothDimLocus f d) :
    SmoothOfRelativeDimension d f := by
  refine smoothOfRelativeDimension_of_smoothDimLocus_eq_top f d ?_
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  rw [← TopologicalSpace.Opens.coe_eq_univ, ← not_ne_iff, ← Set.nonempty_compl]
  intro hne
  obtain ⟨x, hx, hxcl⟩ := nonempty_inter_closedPoints hne
    (smoothDimLocus f d).isOpen.isClosed_compl.isLocallyClosed
  exact hx (h x hxcl)

private lemma smoothOfRelativeDimension_comp_of_isOpenImmersion {X Y Z : Scheme.{u}}
    (g : X ⟶ Y) [IsOpenImmersion g] (f : Y ⟶ Z) (d : ℕ) [SmoothOfRelativeDimension d f] :
    SmoothOfRelativeDimension d (g ≫ f) := by
  have h : SmoothOfRelativeDimension (0 + d) (g ≫ f) := inferInstance
  simpa only [zero_add] using h

/-- Pulling back `smoothDimLocus f d` along an isomorphism `e : X ≅ Y` yields
`smoothDimLocus (e.hom ≫ f) d`. -/
theorem preimage_smoothDimLocus_eq {X Y Z : Scheme.{u}} (e : X ≅ Y) (f : Y ⟶ Z) (d : ℕ) :
    e.hom ⁻¹ᵁ smoothDimLocus f d = smoothDimLocus (e.hom ≫ f) d := by
  refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨W, hW, hsm⟩ := (mem_smoothDimLocus_iff f d).1 hx
    refine (mem_smoothDimLocus_iff (e.hom ≫ f) d).2 ⟨e.hom ⁻¹ᵁ W, hW, ?_⟩
    have hfac : (e.hom ⁻¹ᵁ W).ι ≫ e.hom ≫ f = (e.hom ∣_ W) ≫ (W.ι ≫ f) := by
      rw [← morphismRestrict_ι_assoc]
    have hiso : IsIso (e.hom ∣_ W) :=
      MorphismProperty.of_isPullback (isPullback_morphismRestrict e.hom W).flip inferInstance
    rw [hfac]
    exact smoothOfRelativeDimension_comp_of_isOpenImmersion (e.hom ∣_ W) (W.ι ≫ f) d
  · obtain ⟨W, hW, hsm⟩ := (mem_smoothDimLocus_iff (e.hom ≫ f) d).1 hx
    have hmem : e.hom x ∈ e.inv ⁻¹ᵁ W := by
      change e.inv (e.hom x) ∈ W
      rw [← Scheme.Hom.comp_apply, e.hom_inv_id]
      exact hW
    refine (mem_smoothDimLocus_iff f d).2 ⟨e.inv ⁻¹ᵁ W, hmem, ?_⟩
    have hfac : (e.inv ⁻¹ᵁ W).ι ≫ f = (e.inv ∣_ W) ≫ (W.ι ≫ e.hom ≫ f) := by
      rw [morphismRestrict_ι_assoc, Iso.inv_hom_id_assoc]
    have hiso : IsIso (e.inv ∣_ W) :=
      MorphismProperty.of_isPullback (isPullback_morphismRestrict e.inv W).flip inferInstance
    rw [hfac]
    exact smoothOfRelativeDimension_comp_of_isOpenImmersion (e.inv ∣_ W) (W.ι ≫ e.hom ≫ f) d

/-- The image of a point in `smoothDimLocus (g ≫ f) d` under an open immersion `g : X ⟶ Y`
belongs to `smoothDimLocus f d`. -/
theorem mem_smoothDimLocus_of_isOpenImmersion {X Y Z : Scheme.{u}} (g : X ⟶ Y) [IsOpenImmersion g]
    (f : Y ⟶ Z) (d : ℕ) {x : X} (hx : x ∈ smoothDimLocus (g ≫ f) d) :
    g x ∈ smoothDimLocus f d := by
  obtain ⟨W, hxW, hsm⟩ := (mem_smoothDimLocus_iff (g ≫ f) d).1 hx
  let W' : Y.Opens := g ''ᵁ W
  have hmem : g x ∈ W' := ⟨x, hxW, rfl⟩
  let eIso : (W : Scheme.{u}) ≅ (W' : Scheme.{u}) :=
    IsOpenImmersion.isoOfRangeEq (W.ι ≫ g) W'.ι (by
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, W.range_ι, W'.range_ι]
      rfl)
  have hcomm : eIso.inv ≫ W.ι ≫ g = W'.ι := by
    rw [Iso.inv_comp_eq]
    exact (IsOpenImmersion.isoOfRangeEq_hom_fac (W.ι ≫ g) W'.ι _).symm
  have hfac : W'.ι ≫ f = eIso.inv ≫ (W.ι ≫ g ≫ f) := by
    rw [← Category.assoc, ← Category.assoc, Category.assoc eIso.inv W.ι g, hcomm]
  refine (mem_smoothDimLocus_iff f d).2 ⟨W', hmem, ?_⟩
  rw [hfac]
  exact smoothOfRelativeDimension_comp_of_isOpenImmersion eIso.inv (W.ι ≫ g ≫ f) d

private lemma smoothOfRelativeDimension_opens_ι_comp_of_isStandardSmooth {X Y : Scheme.{u}}
    (f : X ⟶ Y) {U : Y.Opens} (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V)
    (e : V ≤ f ⁻¹ᵁ U) (m : ℕ)
    (hstd : (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension m) :
    SmoothOfRelativeDimension m (V.ι ≫ f) := by
  refine ⟨fun y ↦ ?_⟩
  let VSch : Scheme.{u} := (V : Scheme.{u})
  have hAff : IsAffine VSch := hV
  have htop : IsAffineOpen (⊤ : VSch.Opens) := isAffineOpen_top VSch
  have e' : (⊤ : VSch.Opens) ≤ (V.ι ≫ f) ⁻¹ᵁ U := fun z _ ↦ e z.2
  refine ⟨U, hU, ⊤, htop, trivial, e', ?_⟩
  have himg : V.ι ''ᵁ (⊤ : VSch.Opens) = V := by simp [VSch]
  let α : Γ(X, V) ≅ Γ(VSch, ⊤) :=
    X.presheaf.mapIso (eqToIso himg).op ≪≫ V.ι.appIso ⊤
  have heq : (V.ι ≫ f).appLE U ⊤ e' = f.appLE U V e ≫ α.hom := by
    dsimp only [α, Iso.trans_hom, Functor.mapIso_hom]
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE_map_assoc,
      Scheme.Hom.appLE_comp_appLE]
  rw [heq, CommRingCat.hom_comp]
  exact (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := m)).left
    (f.appLE U V e).hom α.commRingCatIsoToRingEquiv hstd

/-- Over a perfect field `K`, a closed point of a locally finite-type `K`-scheme whose stalk is a
regular local ring of Krull dimension `d` belongs to `smoothDimLocus f d`. -/
theorem mem_smoothDimLocus_of_isRegularLocalRing_stalk {K : Type u} [Field K] [PerfectField K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] {d : ℕ} {x : X}
    (hxcl : IsClosed ({x} : Set X)) [IsRegularLocalRing (X.presheaf.stalk x)]
    (hdim : ringKrullDim (X.presheaf.stalk x) = (d : WithBot ℕ∞)) :
    x ∈ smoothDimLocus f d := by
  have hx_sm : x ∈ f.smoothLocus := by
    obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
    rw [f.mem_smoothLocus_iff_isSmoothAt (U := ⟨U, hU⟩) hxU]
    let φ := (Scheme.ΓSpecIso (.of K)).inv ≫ f.appLE ⊤ U le_top
    let := φ.hom.toAlgebra
    have hft : Algebra.FiniteType K Γ(X, U) := f.finiteType_ΓSpecIso_inv_comp_appLE hU
    let q := (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
    let := (X.presheaf.germ U x hxU).hom.toAlgebra
    have hloc : IsLocalization.AtPrime (X.presheaf.stalk x) q :=
      hU.isLocalization_stalk ⟨x, hxU⟩
    let eStalk : Localization.AtPrime q ≃+* X.presheaf.stalk x :=
      (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q)
        (X.presheaf.stalk x)).toRingEquiv
    have hreg : IsRegularLocalRing (Localization.AtPrime q) :=
      IsRegularLocalRing.of_ringEquiv eStalk.symm
    have hess1 : Algebra.EssFiniteType Γ(X, U) (Localization.AtPrime q) :=
      Algebra.EssFiniteType.of_isLocalization (Localization.AtPrime q) q.primeCompl
    have hess : Algebra.EssFiniteType K (Localization.AtPrime q) :=
      Algebra.EssFiniteType.comp K Γ(X, U) (Localization.AtPrime q)
    exact TauCeti.formallySmooth_of_isRegularLocalRing
  have hsm_open : Smooth (f.smoothLocus.ι ≫ f) := Scheme.Hom.smooth_smoothLocus_ι_comp f
  obtain ⟨U, hU, V, hV, hxV, e, hst⟩ :=
    (Smooth.iff_forall_exists_isStandardSmooth (f.smoothLocus.ι ≫ f)).1 hsm_open ⟨x, hx_sm⟩
  obtain rfl : U = ⊤ := eq_top_iff.2 fun z _ ↦
    Subsingleton.elim ((f.smoothLocus.ι ≫ f) ⟨x, hx_sm⟩) z ▸ e hxV
  let := ((f.smoothLocus.ι ≫ f).appLE ⊤ V e).hom.toAlgebra
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := hst
  have hm : ((f.smoothLocus.ι ≫ f).appLE ⊤ V e).hom.IsStandardSmoothOfRelativeDimension
      P.dimension := ⟨_, _, _, ‹_›, P, rfl⟩
  have hV_sm : SmoothOfRelativeDimension P.dimension (V.ι ≫ f.smoothLocus.ι ≫ f) :=
    smoothOfRelativeDimension_opens_ι_comp_of_isStandardSmooth (f.smoothLocus.ι ≫ f) hU hV e
      P.dimension hm
  let yV : (V : Scheme.{u}) := ⟨⟨x, hx_sm⟩, hxV⟩
  have hVcl : IsClosed ({yV} : Set (V : Scheme.{u})) := by
    have hpre : (V.ι ≫ f.smoothLocus.ι) ⁻¹' ({x} : Set X) = ({yV} : Set (V : Scheme.{u})) := by
      ext z
      change z.1.1 = x ↔ z = yV
      exact ⟨fun h ↦ Subtype.ext (Subtype.ext h), fun h ↦ by subst h; rfl⟩
    rw [← hpre]
    exact hxcl.preimage (V.ι ≫ f.smoothLocus.ι).continuous
  have hdim_V : ringKrullDim ((V : Scheme.{u}).presheaf.stalk yV) =
      (P.dimension : WithBot ℕ∞) :=
    ((smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq (V.ι ≫ f.smoothLocus.ι ≫ f)
      P.dimension).1 hV_sm).2 yV hVcl
  have hiso_map : IsIso ((V.ι ≫ f.smoothLocus.ι).stalkMap yV) :=
    ((IsOpenImmersion.iff_isIso_stalkMap (f := V.ι ≫ f.smoothLocus.ι)).1 inferInstance).2 yV
  have hiso_stalk : (V : Scheme.{u}).presheaf.stalk yV ≅ X.presheaf.stalk x :=
    (asIso ((V.ι ≫ f.smoothLocus.ι).stalkMap yV)).symm
  have hdim_eq : (P.dimension : WithBot ℕ∞) = (d : WithBot ℕ∞) := by
    rw [← hdim_V, ← hdim]
    exact ringKrullDim_eq_of_ringEquiv hiso_stalk.commRingCatIsoToRingEquiv
  have hPd : P.dimension = d := by exact_mod_cast hdim_eq
  rw [hPd] at hV_sm
  have hx_loc : (⟨x, hx_sm⟩ : (f.smoothLocus : Scheme.{u})) ∈
      smoothDimLocus (f.smoothLocus.ι ≫ f) d :=
    (mem_smoothDimLocus_iff (f.smoothLocus.ι ≫ f) d).2 ⟨V, hxV, hV_sm⟩
  exact mem_smoothDimLocus_of_isOpenImmersion f.smoothLocus.ι f d hx_loc

/-- Affine specialization of `mem_smoothDimLocus_of_isRegularLocalRing_stalk`: at a maximal ideal
`𝔪` of a finite-type `K`-algebra `A` (`K` perfect) whose localization `A_𝔪` is regular of Krull
dimension `d`, the point `𝔪 ∈ Spec A` lies in `smoothDimLocus`. -/
theorem mem_smoothDimLocus_spec_of_isRegularLocalRing {K A : Type u} [Field K] [PerfectField K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {d : ℕ} (𝔪 : Ideal A) [𝔪.IsMaximal]
    [IsRegularLocalRing (Localization.AtPrime 𝔪)]
    (hdim : ringKrullDim (Localization.AtPrime 𝔪) = (d : WithBot ℕ∞)) :
    (⟨𝔪, inferInstance⟩ : PrimeSpectrum A) ∈
      smoothDimLocus (Spec.map (CommRingCat.ofHom (algebraMap K A))) d := by
  let x : Spec (.of A) := ⟨𝔪, inferInstance⟩
  have hft : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
      (RingHom.finiteType_algebraMap.2 inferInstance)
  have hxcl : IsClosed ({x} : Set (Spec (.of A))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).2 inferInstance
  let eStalk : Localization.AtPrime 𝔪 ≃+* (Spec (.of A)).presheaf.stalk x :=
    (Spec.stalkIso (.of A) x).symm.commRingCatIsoToRingEquiv
  have hreg : IsRegularLocalRing ((Spec (.of A)).presheaf.stalk x) :=
    IsRegularLocalRing.of_ringEquiv eStalk
  have hdim_stalk : ringKrullDim ((Spec (.of A)).presheaf.stalk x) = (d : WithBot ℕ∞) :=
    (ringKrullDim_eq_of_ringEquiv eStalk).symm.trans hdim
  exact mem_smoothDimLocus_of_isRegularLocalRing_stalk
    (Spec.map (CommRingCat.ofHom (algebraMap K A))) hxcl hdim_stalk

/-- Conversely, at any maximal ideal `x` lying in `smoothDimLocus (Spec.map (algebraMap K A)) d`,
the localization `A_{x}` is a regular local ring and `x` has height `d`. -/
theorem isRegularLocalRing_and_height_of_mem_smoothDimLocus_spec {K A : Type u} [Field K]
    [CommRing A] [Algebra K A] {d : ℕ} {x : Spec (.of A)} [x.asIdeal.IsMaximal]
    (hx : x ∈ smoothDimLocus (Spec.map (CommRingCat.ofHom (algebraMap K A))) d) :
    IsRegularLocalRing (Localization.AtPrime x.asIdeal) ∧
      (x.asIdeal.height : WithBot ℕ∞) = (d : WithBot ℕ∞) := by
  obtain ⟨W, hxW, hsm⟩ := (mem_smoothDimLocus_iff _ d).1 hx
  have hsm_base : Smooth (W.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap K A))) :=
    SmoothOfRelativeDimension.smooth d _
  have hreg_specK : ∀ y : Spec (.of K), IsRegularLocalRing ((Spec (.of K)).presheaf.stalk y) :=
    fun y ↦ (isRegularLocalRing_stalk_Spec_iff (.of K) y).2 inferInstance
  have hreg_W : IsRegularLocalRing ((W : Scheme.{u}).presheaf.stalk ⟨x, hxW⟩) :=
    isRegularLocalRing_stalk_of_smooth (W.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))
      ⟨x, hxW⟩
  have hiso_map : IsIso (W.ι.stalkMap ⟨x, hxW⟩) :=
    ((IsOpenImmersion.iff_isIso_stalkMap (f := W.ι)).1 inferInstance).2 ⟨x, hxW⟩
  let eStalkW : (W : Scheme.{u}).presheaf.stalk ⟨x, hxW⟩ ≃+*
      Localization.AtPrime x.asIdeal :=
    (asIso (W.ι.stalkMap ⟨x, hxW⟩)).symm.commRingCatIsoToRingEquiv.trans
      (Spec.stalkIso (.of A) x).commRingCatIsoToRingEquiv
  have hreg_loc : IsRegularLocalRing (Localization.AtPrime x.asIdeal) :=
    IsRegularLocalRing.of_ringEquiv eStalkW
  let yW : (W : Scheme.{u}) := ⟨x, hxW⟩
  have hcl_W : IsClosed ({yW} : Set (W : Scheme.{u})) := by
    have hcl_X : IsClosed ({x} : Set (Spec (.of A))) :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).2 inferInstance
    have hpre : W.ι ⁻¹' ({x} : Set (Spec (.of A))) = ({yW} : Set (W : Scheme.{u})) := by
      ext y
      change y.1 = x ↔ y = yW
      exact ⟨fun h ↦ Subtype.ext h, fun h ↦ by subst h; rfl⟩
    rw [← hpre]
    exact hcl_X.preimage W.ι.continuous
  have hdim_W : ringKrullDim ((W : Scheme.{u}).presheaf.stalk yW) = (d : WithBot ℕ∞) :=
    ((smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq
      (W.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap K A))) d).1 hsm).2 yW hcl_W
  have hht : (x.asIdeal.height : WithBot ℕ∞) = (d : WithBot ℕ∞) := by
    rw [← IsLocalization.AtPrime.ringKrullDim_eq_height x.asIdeal (Localization.AtPrime x.asIdeal),
      ← ringKrullDim_eq_of_ringEquiv eStalkW, hdim_W]
  exact ⟨hreg_loc, hht⟩

/-- For any scheme `X`, the identity morphism `𝟙 X` is smooth of relative dimension `0`
everywhere, so `smoothDimLocus (𝟙 X) 0 = ⊤`. -/
@[simp] theorem smoothDimLocus_id_eq_top (X : Scheme.{u}) :
    smoothDimLocus (𝟙 X) 0 = ⊤ := by
  refine eq_top_iff.2 ?_
  have : SmoothOfRelativeDimension 0 ((⊤ : X.Opens).ι ≫ 𝟙 X) := by
    rw [Category.comp_id]
    infer_instance
  exact le_smoothDimLocus (𝟙 X) 0

/-- Over any field `K`, the identity morphism on `Spec K` has empty smooth locus of any positive
relative dimension `d > 0`, since every prime ideal of `K` has height `0`. -/
theorem smoothDimLocus_id_spec_field_eq_bot (K : Type u) [Field K] {d : ℕ} (hd : 0 < d) :
    smoothDimLocus (𝟙 (Spec (CommRingCat.of K))) d = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hmap : Spec.map (CommRingCat.ofHom (algebraMap K K)) =
      𝟙 (Spec (CommRingCat.of K)) := by
    change Spec.map (𝟙 (CommRingCat.of K)) = _
    exact Spec.map_id _
  have hx' : x ∈ smoothDimLocus (Spec.map (CommRingCat.ofHom (algebraMap K K))) d := by
    rwa [hmap]
  have : x.asIdeal.IsPrime := x.isPrime
  have hbot : x.asIdeal = ⊥ := Ideal.eq_bot_of_prime x.asIdeal
  have : x.asIdeal.IsMaximal := hbot ▸ Ideal.bot_isMaximal
  have ⟨_, hht⟩ := isRegularLocalRing_and_height_of_mem_smoothDimLocus_spec hx'
  have hht0 : x.asIdeal.height = 0 := hbot ▸ Ideal.height_bot
  rw [hht0] at hht
  have hd0 : (0 : ℕ) = d := by exact_mod_cast hht
  omega

end SmoothDimLocus

section KrullTransfer

private lemma isMaximal_map_quotientMk_of_le {A : Type*} [CommRing A]
    {p 𝔪 : Ideal A} [𝔪.IsMaximal] (hp : p ≤ 𝔪) :
    (𝔪.map (Ideal.Quotient.mk p)).IsMaximal := by
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  let : Field (A ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let e := DoubleQuot.quotQuotEquivQuotOfLE hp
  refine ⟨⟨e.symm 0, e.symm 1, fun h ↦ zero_ne_one (e.symm.injective h)⟩, mul_comm, fun {x} hx ↦ ?_⟩
  refine ⟨e.symm (e x)⁻¹, ?_⟩
  have hex : e x ≠ 0 := fun h ↦ hx (e.injective (h.trans (map_zero e).symm))
  calc x * e.symm (e x)⁻¹ = e.symm (e x) * e.symm (e x)⁻¹ := by rw [e.symm_apply_apply]
    _ = e.symm (e x * (e x)⁻¹) := (map_mul e.symm _ _).symm
    _ = 1 := by rw [mul_inv_cancel₀ hex, map_one]

/-- If `A` is a finite-type `K`-algebra, `𝔮` is a prime ideal contained in two maximal ideals
`𝔪₀` and `𝔪₁`, and `A_{𝔪₁}` is a domain with `ht 𝔪₁ = d`, then `d ≤ ringKrullDim A_{𝔪₀}`. -/
theorem le_ringKrullDim_localization_of_prime_le_two_maximals {K A : Type*} [Field K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {d : ℕ}
    {𝔪₀ 𝔪₁ 𝔮 : Ideal A} [𝔪₀.IsMaximal] [𝔪₁.IsMaximal] [𝔮.IsPrime]
    (h0 : 𝔮 ≤ 𝔪₀) (h1 : 𝔮 ≤ 𝔪₁) [IsDomain (Localization.AtPrime 𝔪₁)]
    (hht1 : (𝔪₁.height : WithBot ℕ∞) = (d : WithBot ℕ∞)) :
    (d : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime 𝔪₀) := by
  have hnoeth : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  obtain ⟨p, hp_min, hpq⟩ := Ideal.exists_minimalPrimes_le (J := 𝔮) bot_le
  have hp_prime : p.IsPrime := hp_min.1.1
  have hp0 : p ≤ 𝔪₀ := hpq.trans h0
  have hp1 : p ≤ 𝔪₁ := hpq.trans h1
  obtain ⟨q, hq_min, hq1, hq_ht⟩ := 𝔪₁.exists_mem_minimalPrimes_height_map_quotientMk_eq
  have hq_prime : q.IsPrime := hq_min.1.1
  have hp_le_q : p ≤ q :=
    TauCeti.le_of_mem_minimalPrimes_of_isDomain_localization (Localization.AtPrime 𝔪₁)
      hp_min hp1 hq1
  have hqp : q = p := le_antisymm (hq_min.2 ⟨hp_prime, bot_le⟩ hp_le_q) hp_le_q
  rw [hqp] at hq_ht
  have hdom : IsDomain (A ⧸ p) := (Ideal.Quotient.isDomain_iff_prime p).2 hp_prime
  have hftQ : Algebra.FiniteType K (A ⧸ p) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K p) Ideal.Quotient.mk_surjective
  have hm0_max : (𝔪₀.map (Ideal.Quotient.mk p)).IsMaximal :=
    isMaximal_map_quotientMk_of_le hp0
  have hm1_max : (𝔪₁.map (Ideal.Quotient.mk p)).IsMaximal :=
    isMaximal_map_quotientMk_of_le hp1
  have h_eq0 : ((𝔪₀.map (Ideal.Quotient.mk p)).height : WithBot ℕ∞) = ringKrullDim (A ⧸ p) :=
    TauCeti.height_eq_ringKrullDim_of_isMaximal K (𝔪₀.map (Ideal.Quotient.mk p))
  have h_eq1 : ((𝔪₁.map (Ideal.Quotient.mk p)).height : WithBot ℕ∞) = ringKrullDim (A ⧸ p) :=
    TauCeti.height_eq_ringKrullDim_of_isMaximal K (𝔪₁.map (Ideal.Quotient.mk p))
  have hle : (𝔪₀.map (Ideal.Quotient.mk p)).height ≤ 𝔪₀.height :=
    Ideal.height_map_quotientMk_le hp0
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height 𝔪₀ (Localization.AtPrime 𝔪₀)]
  calc (d : WithBot ℕ∞) = (𝔪₁.height : WithBot ℕ∞) := hht1.symm
    _ = ((𝔪₁.map (Ideal.Quotient.mk p)).height : WithBot ℕ∞) := by rw [hq_ht]
    _ = ringKrullDim (A ⧸ p) := h_eq1
    _ = ((𝔪₀.map (Ideal.Quotient.mk p)).height : WithBot ℕ∞) := h_eq0.symm
    _ ≤ (𝔪₀.height : WithBot ℕ∞) := by exact_mod_cast hle

end KrullTransfer

end TauCeti.AlgebraicGeometry
