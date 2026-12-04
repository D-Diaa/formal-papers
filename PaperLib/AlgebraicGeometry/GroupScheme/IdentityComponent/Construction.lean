module

public import PaperLib.AlgebraicGeometry.GroupScheme.IdentityComponent.OpenSubgroup
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Normal
public import TauCeti.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Scheme.Connected.Component

import PaperLib.AlgebraicGeometry.Geometrically.Connected
import TauCeti.RingTheory.Idempotents.Connected.ScalarExtension

/-!
# Geometric Connectedness from a Rational Section and Construction of `G⁰`

This module proves geometric connectedness of connected schemes over a field admitting a rational
section (Stacks Tag 04KV) with fiber-product corollaries, records local connectedness of schemes
locally of finite type over locally Noetherian bases, and constructs the open, closed, connected,
geometrically connected, normal identity-component subgroup scheme `G⁰ ⟶ G` of any locally
connected group scheme `G` over a field `K`.

## Main declarations

* `AlgebraicGeometry.geometricallyConnected_of_connectedSpace_of_section`,
  `AlgebraicGeometry.connectedSpace_iff_geometricallyConnected_of_section`,
  `AlgebraicGeometry.connectedSpace_pullback_of_section_left`,
  `AlgebraicGeometry.connectedSpace_pullback_of_section_right`
* `CategoryTheory.Over.instLocallyConnectedSpaceLeft`,
  `TauCeti.GroupScheme.locallyConnectedSpace_of_locallyOfFiniteType`,
  `TauCeti.GroupScheme.connectedSpace_iff_geometricallyConnected`
* `TauCeti.GroupScheme.identityComponentOpen`, `TauCeti.GroupScheme.identityComponent`,
  `TauCeti.GroupScheme.identityComponentι`,
  `TauCeti.GroupScheme.isOpenImmersion_identityComponentι`,
  `TauCeti.GroupScheme.isClosedImmersion_identityComponentι`,
  `TauCeti.GroupScheme.connectedSpace_identityComponent`,
  `TauCeti.GroupScheme.geometricallyConnected_identityComponent`,
  `TauCeti.GroupScheme.isCommMonObj_identityComponent`,
  `TauCeti.GroupScheme.unique_grpObj_identityComponent`,
  `TauCeti.GroupScheme.normal_identityComponentι`
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj TensorProduct

universe u

/-! ### Geometric connectedness from a rational section (Stacks Tag 04KV) -/

namespace AlgebraicGeometry

section GeometricallyConnectedOfSection

variable {K : Type u} [Field K]

/-- **Stacks Tag 04KV (forward direction).** Any connected scheme `X` over `Spec K` admitting a
`K`-rational section `s : Spec K ⟶ X` (`s ≫ π = 𝟙 (Spec K)`) is geometrically connected over
`Spec K`. -/
theorem geometricallyConnected_of_connectedSpace_of_section {X : Scheme.{u}}
    (π : X ⟶ Spec (.of K)) [ConnectedSpace X] (s : Spec (.of K) ⟶ X)
    (hs : s ≫ π = 𝟙 (Spec (.of K))) : GeometricallyConnected π := by
  let Kbar := AlgebraicClosure K
  let g : Spec (.of Kbar) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K Kbar))
  let p : pullback π g ⟶ X := pullback.fst π g
  let q : pullback π g ⟶ Spec (.of Kbar) := pullback.snd π g
  let sTilde : Spec (.of Kbar) ⟶ pullback π g :=
    pullback.lift (g ≫ s) (𝟙 _) (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
  have hpb_sec : IsPullback sTilde g p s := by
    refine ⟨⟨by simp [sTilde, p]⟩, ⟨PullbackCone.IsLimit.mk _ (fun c ↦ c.fst ≫ q)
      (fun c ↦ ?_) (fun c ↦ ?_) (fun c m hm₁ _ ↦ ?_)⟩⟩
    · apply pullback.hom_ext
      · simp only [Category.assoc, sTilde, pullback.lift_fst]
        have hcond : q ≫ g = p ≫ π := pullback.condition.symm
        calc
          c.fst ≫ q ≫ g ≫ s = c.fst ≫ (q ≫ g) ≫ s := by simp only [Category.assoc]
          _ = (c.fst ≫ p) ≫ π ≫ s := by rw [hcond]; simp only [Category.assoc]
          _ = c.snd ≫ (s ≫ π) ≫ s := by rw [c.condition]; simp only [Category.assoc]
          _ = c.fst ≫ p := by rw [hs, Category.id_comp, c.condition]
      · simp [sTilde, q]
    · rw [Category.assoc, ← pullback.condition, ← Category.assoc, c.condition,
        Category.assoc, hs, Category.comp_id]
    · have hq : m ≫ sTilde ≫ q = c.fst ≫ q := by rw [← Category.assoc, hm₁]
      simpa [sTilde, q] using hq
  have hg_int : IsIntegralHom g := by
    rw [IsIntegralHom.SpecMap_iff]; exact Algebra.isIntegral_def.mp inferInstance
  have hp_open : IsOpenMap p := p.isOpenMap
  have hp_closed : IsClosedMap p := p.isClosedMap
  let ptK : Spec (.of K) := IsLocalRing.closedPoint K
  let ptKbar : Spec (.of Kbar) := IsLocalRing.closedPoint Kbar
  have hpre : ∀ z : ↥(pullback π g), p z = s ptK → z = sTilde ptKbar := by
    intro z hz
    obtain ⟨w, hw₁, _⟩ := Scheme.Pullback.exists_preimage_pullback z ptK hz
    obtain ⟨w', rfl⟩ := hpb_sec.isoPullback.hom.surjective w
    have hw' : w' = ptKbar := Subsingleton.elim _ _
    rw [← hw₁, ← Scheme.Hom.comp_apply, hpb_sec.isoPullback_hom_fst, hw']
  have hXKbar : ConnectedSpace ↥(pullback π g) := by
    refine connectedSpace_iff_clopen.mpr ⟨⟨sTilde ptKbar⟩, fun V hV ↦ ?_⟩
    have hmem : ∀ W : Set ↥(pullback π g), IsClopen W → W.Nonempty → sTilde ptKbar ∈ W := by
      intro W hW hWne
      have himg : IsClopen (p '' W) := ⟨hp_closed W hW.1, hp_open W hW.2⟩
      obtain ⟨z, hzW, hzp⟩ := himg.eq_univ (hWne.image p) ▸ Set.mem_univ (s ptK)
      rwa [← hpre z hzp]
    by_contra! hne
    exact hmem Vᶜ hV.compl (Set.nonempty_compl.mpr hne.2) (hmem V hV hne.1)
  rw [GeometricallyConnected.eq_geometrically,
    geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro L _ _
  let fL : Spec (.of L) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have hnt : Nontrivial (Kbar ⊗[K] L) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left K Kbar L
      (RingHom.injective (algebraMap K L))
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (Kbar ⊗[K] L)
  let F : Type u := (Kbar ⊗[K] L) ⧸ m
  let _ : Field F := Ideal.Quotient.field m
  let φ₁ : Kbar →+* F := (Ideal.Quotient.mk m).comp
    (Algebra.TensorProduct.includeLeft : Kbar →ₐ[K] Kbar ⊗[K] L).toRingHom
  let φ₂ : L →+* F :=
    (Ideal.Quotient.mk m).comp (Algebra.TensorProduct.includeRight : L →ₐ[K] Kbar ⊗[K] L).toRingHom
  have hφ : φ₁.comp (algebraMap K Kbar) = φ₂.comp (algebraMap K L) := by
    ext r
    simp [φ₁, φ₂, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.algebraMap_eq_smul_one]
  let u₁ : Spec (.of F) ⟶ Spec (.of Kbar) := Spec.map (CommRingCat.ofHom φ₁)
  let u₂ : Spec (.of F) ⟶ Spec (.of L) := Spec.map (CommRingCat.ofHom φ₂)
  have hu_comm : u₁ ≫ g = u₂ ≫ fL := by
    simp only [u₁, u₂, g, fL, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hφ]
  let qF : pullback q u₁ ⟶ pullback π g := pullback.fst q u₁
  have hqF_open : IsOpenMap qF := qF.isOpenMap
  have hu₁_surj : Surjective u₁ := ⟨fun y ↦ ⟨IsLocalRing.closedPoint F, Subsingleton.elim _ _⟩⟩
  have hqF_surj : Surjective qF := inferInstance
  have hfib_conn : ∀ w : ↥(pullback π g), _root_.IsConnected (qF ⁻¹' {w}) := by
    intro w
    rw [← qF.range_fiberι w, ← Set.image_univ]
    have hpb_fib : IsPullback (qF.fiberToSpecResidueField w) (qF.fiberι w ≫ pullback.snd q u₁)
        ((pullback π g).fromSpecResidueField w ≫ q) u₁ :=
      ((IsPullback.of_hasPullback qF ((pullback π g).fromSpecResidueField w)).flip).paste_vert
        (IsPullback.of_hasPullback q u₁)
    obtain ⟨ψ, hψ⟩ := Spec.map_surjective ((pullback π g).fromSpecResidueField w ≫ q)
    algebraize [φ₁, ψ.hom]
    have hconn_spec : ConnectedSpace (PrimeSpectrum (((pullback π g).residueField w) ⊗[Kbar] F)) :=
      TauCeti.connectedSpace_primeSpectrum_tensorProduct_of_isAlgClosed
        Kbar ((pullback π g).residueField w) F
    have hconn_pb : ConnectedSpace ↥(pullback ((pullback π g).fromSpecResidueField w ≫ q) u₁) := by
      rw [← hψ]
      exact (pullbackSpecIso Kbar ((pullback π g).residueField w) F).hom.homeomorph
        |>.connectedSpace_iff.mpr hconn_spec
    have hconn_fib : ConnectedSpace ↥(qF.fiber w) :=
      hpb_fib.isoPullback.hom.homeomorph.connectedSpace_iff.mpr hconn_pb
    exact isConnected_univ.image _ (qF.fiberι w).continuous.continuousOn
  have hXF : ConnectedSpace ↥(pullback q u₁) := by
    have hcoind := (hqF_open.isQuotientMap qF.continuous qF.surjective).isCoinducing
    have huniv : _root_.IsConnected (qF ⁻¹' (Set.univ : Set ↥(pullback π g))) :=
      hcoind.isConnected_preimage_of_isClosed hfib_conn isClosed_univ isConnected_univ
    exact connectedSpace_iff_univ.mpr (by simpa using huniv)
  have hpb_u₁ : IsPullback (qF ≫ p) (pullback.snd q u₁) π (u₁ ≫ g) :=
    ((IsPullback.of_hasPullback q u₁).flip.paste_vert (IsPullback.of_hasPullback π g).flip).flip
  have hXF1 : ConnectedSpace ↥(pullback π (u₁ ≫ g)) :=
    hpb_u₁.isoPullback.hom.homeomorph.connectedSpace_iff.mp hXF
  have hXF2 : ConnectedSpace ↥(pullback π (u₂ ≫ fL)) := by rwa [hu_comm] at hXF1
  let rL : pullback (pullback.snd π fL) u₂ ⟶ pullback π fL := pullback.fst (pullback.snd π fL) u₂
  have hpb_u₂ : IsPullback (rL ≫ pullback.fst π fL) (pullback.snd (pullback.snd π fL) u₂)
      π (u₂ ≫ fL) :=
    ((IsPullback.of_hasPullback (pullback.snd π fL) u₂).flip.paste_vert
      (IsPullback.of_hasPullback π fL).flip).flip
  have hXF3 : ConnectedSpace ↥(pullback (pullback.snd π fL) u₂) :=
    hpb_u₂.isoPullback.hom.homeomorph.connectedSpace_iff.mpr hXF2
  have hu₂_surj : Surjective u₂ := ⟨fun y ↦ ⟨IsLocalRing.closedPoint F, Subsingleton.elim _ _⟩⟩
  have hrL_surj : Surjective rL := inferInstance
  exact rL.surjective.connectedSpace rL.continuous

/-- **Stacks Tag 04KV.** A scheme `X` over `Spec K` admitting a `K`-rational section `s` is
connected if and only if its structural morphism `π : X ⟶ Spec K` is geometrically connected. -/
theorem connectedSpace_iff_geometricallyConnected_of_section {X : Scheme.{u}}
    (π : X ⟶ Spec (.of K)) (s : Spec (.of K) ⟶ X) (hs : s ≫ π = 𝟙 (Spec (.of K))) :
    ConnectedSpace X ↔ GeometricallyConnected π :=
  ⟨fun _ ↦ geometricallyConnected_of_connectedSpace_of_section π s hs,
    fun _ ↦ GeometricallyConnected.connectedSpace_of_subsingleton π⟩

/-- If `X` and `Y` are connected over `Spec K` and `X` admits a `K`-rational section, then
`X ×_K Y` is connected. -/
theorem connectedSpace_pullback_of_section_left {X Y : Scheme.{u}}
    (πX : X ⟶ Spec (.of K)) (πY : Y ⟶ Spec (.of K)) [ConnectedSpace X] [ConnectedSpace Y]
    (sX : Spec (.of K) ⟶ X) (hsX : sX ≫ πX = 𝟙 (Spec (.of K))) :
    ConnectedSpace ↥(pullback πX πY) := by
  have : GeometricallyConnected πX :=
    geometricallyConnected_of_connectedSpace_of_section πX sX hsX
  infer_instance

/-- If `X` and `Y` are connected over `Spec K` and `Y` admits a `K`-rational section, then
`X ×_K Y` is connected. -/
theorem connectedSpace_pullback_of_section_right {X Y : Scheme.{u}}
    (πX : X ⟶ Spec (.of K)) (πY : Y ⟶ Spec (.of K)) [ConnectedSpace X] [ConnectedSpace Y]
    (sY : Spec (.of K) ⟶ Y) (hsY : sY ≫ πY = 𝟙 (Spec (.of K))) :
    ConnectedSpace ↥(pullback πX πY) := by
  have : GeometricallyConnected πY :=
    geometricallyConnected_of_connectedSpace_of_section πY sY hsY
  infer_instance

end GeometricallyConnectedOfSection

end AlgebraicGeometry

/-! ### Locally connected underlying spaces and the identity-component subgroup scheme -/

namespace CategoryTheory.Over

/-- Any scheme locally of finite type over a locally Noetherian base scheme (such as `Spec K` for a
field `K`) has locally connected underlying topological space. -/
instance instLocallyConnectedSpaceLeft {S : Scheme.{u}} [IsLocallyNoetherian S]
    (X : Over S) [LocallyOfFiniteType X.hom] : LocallyConnectedSpace X.left := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  infer_instance

end CategoryTheory.Over

namespace TauCeti.GroupScheme

/-- Any group scheme locally of finite type over a locally Noetherian base scheme has locally
connected underlying topological space. -/
theorem locallyConnectedSpace_of_locallyOfFiniteType {S : Scheme.{u}} [IsLocallyNoetherian S]
    (G : Grp (Over S)) [LocallyOfFiniteType G.X.hom] : LocallyConnectedSpace G.X.left :=
  inferInstance

section IdentityComponent

variable {K : Type u} [Field K]

/-- Every group scheme over `Spec K` is connected if and only if its structural morphism is
geometrically connected. -/
theorem connectedSpace_iff_geometricallyConnected (G : Grp (Over (Spec (.of K)))) :
    ConnectedSpace G.X.left ↔ GeometricallyConnected G.X.hom :=
  connectedSpace_iff_geometricallyConnected_of_section G.X.hom η[G.X].left η[G.X].w

/-- The open subscheme of a locally connected group scheme `G` over `Spec K` cut out by the
connected component of the identity point `e_G(m_K)`. -/
noncomputable def identityComponentOpen (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] : G.X.left.Opens :=
  G.X.left.connectedComponentOpen (η[G.X].left (IsLocalRing.closedPoint K))

/-- Explicit definition of `identityComponentOpen` via `Scheme.connectedComponentOpen`. -/
theorem identityComponentOpen_def (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] :
    identityComponentOpen G =
      G.X.left.connectedComponentOpen (η[G.X].left (IsLocalRing.closedPoint K)) := by rfl

/-- The underlying carrier of `identityComponentOpen G` is the connected component of the identity
point `η[G.X].left (IsLocalRing.closedPoint K)`. -/
@[simp, grind =]
theorem coe_identityComponentOpen (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] :
    ((identityComponentOpen G : G.X.left.Opens) : Set G.X.left) =
      connectedComponent (η[G.X].left (IsLocalRing.closedPoint K)) := by
  rw [identityComponentOpen_def, Scheme.coe_connectedComponentOpen]

/-- Membership in `identityComponentOpen G` coincides with membership in the connected component of
the identity point. -/
@[simp, grind =]
theorem mem_identityComponentOpen_iff (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] (x : G.X.left) :
    x ∈ identityComponentOpen G ↔
      x ∈ connectedComponent (η[G.X].left (IsLocalRing.closedPoint K)) := by
  rw [← SetLike.mem_coe, coe_identityComponentOpen]

/-- The image of any point of `Spec K` under `η[G.X]` lies in `identityComponentOpen G`. -/
theorem unit_mem_identityComponentOpen (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] (y : Spec (.of K)) :
    η[G.X].left y ∈ identityComponentOpen G := by
  have hy : y = IsLocalRing.closedPoint K := Subsingleton.elim _ _
  rw [hy, mem_identityComponentOpen_iff]
  exact mem_connectedComponent

/-- The open subscheme `identityComponentOpen G` has connected underlying topological space. -/
instance connectedSpace_identityComponentOpen (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] :
    ConnectedSpace (identityComponentOpen G).toScheme := by
  rw [identityComponentOpen_def]; infer_instance

private noncomputable def identityComponentOverObj (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] : Over (Spec (.of K)) :=
  Over.mk ((identityComponentOpen G).ι ≫ G.X.hom)

private noncomputable def identityComponentOverHom (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] : identityComponentOverObj G ⟶ G.X :=
  Over.homMk (identityComponentOpen G).ι rfl

private instance identityComponentOverHom_isOpenImmersion (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] : IsOpenImmersion (identityComponentOverHom G).left := by
  change IsOpenImmersion (identityComponentOpen G).ι; infer_instance

private lemma identityComponent_range_one (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] :
    Set.range η[G.X].left ⊆ Set.range (identityComponentOverHom G).left := by
  rintro _ ⟨y, rfl⟩
  change η[G.X].left y ∈ Set.range (identityComponentOpen G).ι
  rw [Scheme.Opens.range_ι]
  exact unit_mem_identityComponentOpen G y

private lemma identityComponent_range_mul (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] :
    Set.range (((identityComponentOverHom G ⊗ₘ identityComponentOverHom G) ≫ μ[G.X]).left) ⊆
      Set.range (identityComponentOverHom G).left := by
  let U := identityComponentOpen G
  let H₀ := identityComponentOverObj G
  let j₀ := identityComponentOverHom G
  let eLift : 𝟙_ (Over (Spec (.of K))) ⟶ H₀ :=
    openImmersionOverLift j₀ η[G.X] (identityComponent_range_one G)
  have hH₀_conn : ConnectedSpace H₀.left :=
    inferInstanceAs (ConnectedSpace U.toScheme)
  have hprod_conn : ConnectedSpace (H₀ ⊗ H₀).left := by
    change ConnectedSpace ↥(pullback H₀.hom H₀.hom)
    exact connectedSpace_pullback_of_section_left H₀.hom H₀.hom eLift.left eLift.w
  let mMap : H₀ ⊗ H₀ ⟶ G.X := (j₀ ⊗ₘ j₀) ≫ μ[G.X]
  let ptK : Spec (.of K) := IsLocalRing.closedPoint K
  let pairUnit : 𝟙_ (Over (Spec (.of K))) ⟶ H₀ ⊗ H₀ := lift eLift eLift
  have hpair_eval : mMap.left (pairUnit.left ptK) = η[G.X].left ptK := by
    have hmul : pairUnit ≫ mMap = η[G.X] := by
      have h1 : pairUnit ≫ (j₀ ⊗ₘ j₀) = lift η[G.X] η[G.X] := by ext <;> simp [pairUnit, eLift]
      rw [show pairUnit ≫ mMap = (pairUnit ≫ (j₀ ⊗ₘ j₀)) ≫ μ[G.X] by simp [mMap],
        h1, ← Hom.mul_def, MonObj.one_eq_one, one_mul]
    exact congrArg (fun f ↦ f.left ptK) hmul
  rintro _ ⟨z, rfl⟩
  change mMap.left z ∈ Set.range U.ι
  rw [Scheme.Opens.range_ι, coe_identityComponentOpen]
  have himg_conn : _root_.IsPreconnected (Set.range mMap.left) :=
    isPreconnected_range mMap.left.continuous
  exact himg_conn.subset_connectedComponent ⟨pairUnit.left ptK, hpair_eval⟩ ⟨z, rfl⟩

private lemma identityComponent_range_inv (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] :
    Set.range ((identityComponentOverHom G ≫ ι[G.X]).left) ⊆
      Set.range (identityComponentOverHom G).left := by
  let U := identityComponentOpen G
  let H₀ := identityComponentOverObj G
  let j₀ := identityComponentOverHom G
  let eLift : 𝟙_ (Over (Spec (.of K))) ⟶ H₀ :=
    openImmersionOverLift j₀ η[G.X] (identityComponent_range_one G)
  have hH₀_conn : ConnectedSpace H₀.left :=
    inferInstanceAs (ConnectedSpace U.toScheme)
  let iMap : H₀ ⟶ G.X := j₀ ≫ ι[G.X]
  let ptK : Spec (.of K) := IsLocalRing.closedPoint K
  have hi_eval : iMap.left (eLift.left ptK) = η[G.X].left ptK := by
    have hinv : eLift ≫ iMap = η[G.X] := by
      dsimp only [eLift, iMap]; rw [openImmersionOverLift_comp_assoc, GrpObj.one_inv]
    exact congrArg (fun f ↦ f.left ptK) hinv
  rintro _ ⟨z, rfl⟩
  change iMap.left z ∈ Set.range U.ι
  rw [Scheme.Opens.range_ι, coe_identityComponentOpen]
  have himg_conn : _root_.IsPreconnected (Set.range iMap.left) :=
    isPreconnected_range iMap.left.continuous
  exact himg_conn.subset_connectedComponent ⟨eLift.left ptK, hi_eval⟩ ⟨z, rfl⟩

/-- The **identity-component group scheme** `G⁰` of a locally connected group scheme `G` over
`Spec K`, equipping the open connected component of the identity point with its unique compatible
group-scheme structure over `Spec K`. -/
noncomputable def identityComponent (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] : Grp (Over (Spec (.of K))) :=
  let := grpObjOfOpenImmersion (identityComponentOverHom G) (identityComponent_range_one G)
    (identityComponent_range_mul G) (identityComponent_range_inv G)
  Grp.mk (identityComponentOverObj G)

/-- The canonical subgroup-scheme inclusion homomorphism `G⁰ ⟶ G` of the identity component into
the ambient group scheme `G` over `Spec K`. -/
noncomputable def identityComponentι (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] : identityComponent G ⟶ G := by
  let grp₀ := grpObjOfOpenImmersion (identityComponentOverHom G) (identityComponent_range_one G)
    (identityComponent_range_mul G) (identityComponent_range_inv G)
  have hhom : @IsMonHom _ _ _ (identityComponentOverObj G) G.X grp₀.toMonObj _
      (identityComponentOverHom G) :=
    isMonHom_grpObjOfOpenImmersion (identityComponentOverHom G) (identityComponent_range_one G)
      (identityComponent_range_mul G) (identityComponent_range_inv G)
  exact @Grp.homMk _ _ _ (identityComponent G) G (identityComponentOverHom G) hhom

/-- The underlying scheme of `identityComponent G` is `(identityComponentOpen G).toScheme`. -/
@[simp, grind =]
theorem identityComponent_X_left (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] :
    (identityComponent G).X.left = (identityComponentOpen G).toScheme := by
  unfold identityComponent identityComponentOverObj; rfl

/-- Explicit formula for the structural morphism `(identityComponent G).X.hom`. -/
theorem identityComponent_X_hom (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] :
    (identityComponent G).X.hom =
      eqToHom (identityComponent_X_left G) ≫ (identityComponentOpen G).ι ≫ G.X.hom := by
  change (identityComponentOpen G).ι ≫ G.X.hom =
    𝟙 (identityComponentOpen G).toScheme ≫ (identityComponentOpen G).ι ≫ G.X.hom
  rw [Category.id_comp]

/-- Explicit formula for the scheme morphism `(identityComponentι G).hom.hom.left`. -/
theorem identityComponentι_hom_hom_left (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] :
    (identityComponentι G).hom.hom.left =
      eqToHom (identityComponent_X_left G) ≫ (identityComponentOpen G).ι := by
  change (identityComponentOpen G).ι =
    𝟙 (identityComponentOpen G).toScheme ≫ (identityComponentOpen G).ι
  rw [Category.id_comp]

/-- The canonical homomorphism `identityComponentι G : G⁰ ⟶ G` is an open immersion. -/
instance isOpenImmersion_identityComponentι (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] :
    IsOpenImmersion (identityComponentι G).hom.hom.left := by
  rw [identityComponentι_hom_hom_left]; infer_instance

/-- The canonical homomorphism `identityComponentι G : G⁰ ⟶ G` is a closed immersion. -/
instance isClosedImmersion_identityComponentι (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] :
    IsClosedImmersion (identityComponentι G).hom.hom.left :=
  isClosedImmersion_of_isOpenImmersion_grpHom (identityComponentι G).hom.hom

/-- The open range of `(identityComponentι G).hom.hom.left` is `identityComponentOpen G`. -/
@[simp]
theorem opensRange_identityComponentι (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] :
    (identityComponentι G).hom.hom.left.opensRange = identityComponentOpen G := by
  have heq : Set.range (identityComponentι G).hom.hom.left =
      Set.range (identityComponentOpen G).ι := by
    rw [identityComponentι_hom_hom_left]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨eqToHom (identityComponent_X_left G) y, rfl⟩
    · rintro ⟨y, rfl⟩
      refine ⟨(eqToIso (identityComponent_X_left G)).inv y, ?_⟩
      change (((eqToIso (identityComponent_X_left G)).inv ≫
        (eqToIso (identityComponent_X_left G)).hom) ≫ (identityComponentOpen G).ι) y =
        (identityComponentOpen G).ι y
      rw [Iso.inv_hom_id, Category.id_comp]
  ext x
  change x ∈ Set.range (identityComponentι G).hom.hom.left ↔ x ∈ identityComponentOpen G
  rw [heq, Scheme.Opens.range_ι]
  rfl

/-- The set-theoretic range of `(identityComponentι G).hom.hom.left` is the connected component of
the identity point `η[G.X].left (IsLocalRing.closedPoint K)`. -/
@[simp]
theorem range_identityComponentι (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] :
    Set.range (identityComponentι G).hom.hom.left =
      connectedComponent (η[G.X].left (IsLocalRing.closedPoint K)) := by
  rw [← Scheme.Hom.coe_opensRange, opensRange_identityComponentι, coe_identityComponentOpen]

/-- The underlying scheme of the identity component `G⁰` is connected. -/
instance connectedSpace_identityComponent (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] :
    ConnectedSpace (identityComponent G).X.left := by
  rw [identityComponent_X_left, identityComponentOpen_def]; infer_instance

/-- The structural morphism of the identity component `G⁰ ⟶ Spec K` is geometrically connected. -/
instance geometricallyConnected_identityComponent (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] :
    GeometricallyConnected (identityComponent G).X.hom :=
  (connectedSpace_iff_geometricallyConnected (identityComponent G)).mp inferInstance

/-- If `G` is commutative over `Spec K`, then its identity component `G⁰` is commutative. -/
instance isCommMonObj_identityComponent (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] [IsCommMonObj G.X] :
    IsCommMonObj (identityComponent G).X := by
  have : Mono (identityComponentι G).hom.hom := Over.mono_of_mono_left _
  exact isCommMonObj_of_mono (identityComponentι G).hom.hom

/-- Uniqueness of the compatible group-scheme structure on `(identityComponent G).X`. -/
theorem unique_grpObj_identityComponent (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] (h : GrpObj (identityComponent G).X)
    (hj : @IsMonHom _ _ _ (identityComponent G).X G.X h.toMonObj inferInstance
      (identityComponentι G).hom.hom) :
    h = (identityComponent G).grp := by
  have : Mono (identityComponentι G).hom.hom := Over.mono_of_mono_left _
  exact grpObj_eq_of_mono (identityComponentι G).hom.hom h (identityComponent G).grp hj
    inferInstance

/-- **Normality of the identity component.** For every locally connected group scheme `G` over a
field `K`, `identityComponentι G : G⁰ ⟶ G` is a normal subgroup-scheme homomorphism. -/
instance normal_identityComponentι (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] :
    IsMonHom.Normal (identityComponentι G).hom.hom := by
  let H₀ := (identityComponent G).X
  let j₀ := (identityComponentι G).hom.hom
  have : Mono j₀ := Over.mono_of_mono_left j₀
  rw [IsMonHom.isNormalHom_iff]
  let c : G.X ⊗ H₀ ⟶ G.X := G.X ◁ j₀ ≫ GrpObj.conj G.X
  have hrange : Set.range c.left ⊆ Set.range j₀.left := by
    rintro _ ⟨z, rfl⟩
    let x : G.X.left := pullback.fst G.X.hom H₀.hom z
    let Fx : Over (Spec (.of K)) := Over.mk (G.X.left.fromSpecResidueField x ≫ G.X.hom)
    let φx : Fx ⟶ G.X := Over.homMk (G.X.left.fromSpecResidueField x) rfl
    let γx : Fx ⊗ H₀ ⟶ G.X ⊗ H₀ := φx ▷ H₀
    have hpb_γ : IsPullback (pullback.fst Fx.hom H₀.hom) γx.left φx.left
        (pullback.fst G.X.hom H₀.hom) := by
      refine (IsPullback.of_right ?_ ?_ (IsPullback.of_hasPullback G.X.hom H₀.hom).flip).flip
      · have h1 := (IsPullback.of_hasPullback Fx.hom H₀.hom).flip
        have hsnd : γx.left ≫ pullback.snd G.X.hom H₀.hom = pullback.snd Fx.hom H₀.hom := by
          change (φx ▷ H₀ ≫ snd G.X H₀).left = (snd Fx H₀).left; rw [whiskerRight_snd]
        rw [← hsnd] at h1; exact h1
      · change (φx ▷ H₀ ≫ fst G.X H₀).left = (fst Fx H₀ ≫ φx).left; rw [whiskerRight_fst]
    let ptF : Spec (G.X.left.residueField x) := IsLocalRing.closedPoint _
    have hφx_pt : φx.left ptF = x := by
      have hmem : φx.left ptF ∈ ({x} : Set G.X.left) := by
        rw [← Scheme.range_fromSpecResidueField]; exact ⟨ptF, rfl⟩
      exact hmem
    obtain ⟨qPt, _, hqPt₂⟩ := Scheme.Pullback.exists_preimage_pullback ptF z hφx_pt
    obtain ⟨w, rfl⟩ := hpb_γ.isoPullback.hom.surjective qPt
    have hγw : γx.left w = z := by rw [← hqPt₂, ← Scheme.Hom.comp_apply, hpb_γ.isoPullback_hom_snd]
    have hH₀_gc : GeometricallyConnected H₀.hom := inferInstance
    have hFx_conn : ConnectedSpace (Fx ⊗ H₀).left := by
      change ConnectedSpace ↥(pullback Fx.hom H₀.hom)
      have : ConnectedSpace ↥(Spec (G.X.left.residueField x)) := inferInstance
      have : ConnectedSpace Fx.left := this
      infer_instance
    let sFx : Fx ⟶ Fx ⊗ H₀ := lift (𝟙 Fx) (toUnit Fx ≫ η[H₀])
    let ptK : Spec (.of K) := IsLocalRing.closedPoint K
    have hsFx_eval : (γx ≫ c).left (sFx.left ptF) = η[G.X].left ptK := by
      have hconj : sFx ≫ γx ≫ c = toUnit Fx ≫ η[G.X] := by
        have h1 : sFx ≫ γx ≫ G.X ◁ j₀ = lift φx 1 := by ext <;> simp [sFx, γx, j₀, Hom.one_def]
        rw [show sFx ≫ γx ≫ c = (sFx ≫ γx ≫ G.X ◁ j₀) ≫ GrpObj.conj G.X by simp [c],
          h1, GrpObj.lift_conj_eq_mul_mul_inv, ← Hom.one_def]
        group
      have hpt : Fx.hom ptF = ptK := Subsingleton.elim _ _
      have heval := congrArg (fun f ↦ f.left ptF) hconj
      simpa only [Over.comp_left, Over.toUnit_left, Scheme.Hom.comp_apply, hpt] using heval
    change c.left z ∈ Set.range (identityComponentι G).hom.hom.left
    rw [range_identityComponentι, ← hγw]
    change (γx ≫ c).left w ∈ connectedComponent (η[G.X].left ptK)
    exact (isPreconnected_range (γx ≫ c).left.continuous).subset_connectedComponent
      ⟨sFx.left ptF, hsFx_eval⟩ ⟨w, rfl⟩
  exact ⟨openImmersionOverLift j₀ c hrange, openImmersionOverLift_comp j₀ c hrange⟩

end IdentityComponent

end TauCeti.GroupScheme
