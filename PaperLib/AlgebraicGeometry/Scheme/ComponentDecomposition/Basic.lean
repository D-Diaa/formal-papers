module

public import PaperLib.AlgebraicGeometry.Scheme.ComponentDecomposition.Unibranch
public import TauCeti.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Scheme.Connected.Component
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-!
# Clopen Connected Components, Component Bijection, and Coproduct Decompositions

On a locally connected scheme `X`, this module packages each connected component
`c : ConnectedComponents X` as a clopen subscheme `X.connectedComponentsOpen c : X.Opens` and
assembles the canonical open cover `X.connectedComponentsOpenCover`, categorical coproduct
isomorphism `(∐ c, X_c) ≅ X` (`X.connectedComponentsCoprodIso`), and global-sections product
equivalence `Γ(X, ⊤) ≃+* ∀ c, Γ(X, X_c)` (`X.connectedComponentsSectionsEquiv`).

On locally Noetherian unibranch schemes, connected components coincide with irreducible components
via the canonical bijection `X.connectedComponentsEquivIrreducibleComponents` and inherit
irreducibility, integrality (when reduced), normality, and regularity. On integral normal schemes,
global sections `Γ(Y, ⊤)` are integrally closed, so each connected component of a locally
Noetherian normal scheme has integrally closed domain coordinate sections.

## Main declarations

* `AlgebraicGeometry.Scheme.connectedComponentsOpen`,
  `AlgebraicGeometry.Scheme.connectedComponentsOpenCover`,
  `AlgebraicGeometry.Scheme.connectedComponentsEquivIrreducibleComponents`.
* `AlgebraicGeometry.Scheme.isIntegral_connectedComponentsOpen_of_isReduced`,
  `AlgebraicGeometry.Scheme.isIntegral_and_isNormalScheme_connectedComponentsOpen`,
  `AlgebraicGeometry.Scheme.isIntegral_and_isRegular_connectedComponentsOpen`.
* `AlgebraicGeometry.Scheme.finite_connectedComponents_of_isNoetherian`,
  `AlgebraicGeometry.Scheme.connectedComponentsCoprodIso`,
  `AlgebraicGeometry.Scheme.connectedComponentsSectionsEquiv`,
  `AlgebraicGeometry.Scheme.isIntegrallyClosed_sections_top_of_isNormalScheme`,
  `AlgebraicGeometry.Scheme.isDomain_sections_connectedComponentsOpen_of_isNormalScheme`,
  `AlgebraicGeometry.Scheme.isIntegrallyClosed_sections_connectedComponentsOpen_of_isNormalScheme`.
-/

public section

universe u

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme

section ConnectedComponentsOpen

variable (X : Scheme.{u}) [LocallyConnectedSpace X]

/-- On a locally connected scheme `X`, the connected component `c : ConnectedComponents X` viewed as
an open subscheme `X.Opens` with carrier `ConnectedComponents.mk ⁻¹' {c}`. -/
@[expose] def connectedComponentsOpen (c : ConnectedComponents X) : X.Opens :=
  ⟨ConnectedComponents.mk ⁻¹' {c},
    (isOpen_discrete {c}).preimage ConnectedComponents.continuous_coe⟩

/-- Definitional equality for `Scheme.connectedComponentsOpen`. -/
theorem connectedComponentsOpen_def (c : ConnectedComponents X) :
    X.connectedComponentsOpen c =
      ⟨ConnectedComponents.mk ⁻¹' {c},
        (isOpen_discrete {c}).preimage ConnectedComponents.continuous_coe⟩ := rfl

/-- The underlying set of `X.connectedComponentsOpen c` is the fiber
`ConnectedComponents.mk ⁻¹' {c}`. -/
@[simp]
theorem coe_connectedComponentsOpen (c : ConnectedComponents X) :
    (X.connectedComponentsOpen c : Set X) = ConnectedComponents.mk ⁻¹' {c} := rfl

variable {X} in
/-- A point `x : X` lies in `X.connectedComponentsOpen c` if and only if its connected component
is `c`. -/
@[simp, grind =]
theorem mem_connectedComponentsOpen {c : ConnectedComponents X} {x : X} :
    x ∈ X.connectedComponentsOpen c ↔ (x : ConnectedComponents X) = c := Iff.rfl

/-- Evaluating `X.connectedComponentsOpen` at `x : X` recovers `X.connectedComponentOpen x`. -/
@[simp]
theorem connectedComponentsOpen_mk (x : X) :
    X.connectedComponentsOpen x = X.connectedComponentOpen x :=
  Opens.ext <| by
    rw [coe_connectedComponentsOpen, coe_connectedComponentOpen]
    exact connectedComponents_preimage_singleton

/-- Each connected-component open subscheme `(X.connectedComponentsOpen c : Scheme.{u})` is
connected (and nonempty). -/
instance connectedSpace_connectedComponentsOpen (c : ConnectedComponents X) :
    ConnectedSpace (X.connectedComponentsOpen c : Scheme.{u}) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [connectedComponentsOpen_mk]; infer_instance

/-- Every connected-component open subscheme has clopen underlying subset in `X`. -/
theorem isClopen_connectedComponentsOpen (c : ConnectedComponents X) :
    IsClopen (X.connectedComponentsOpen c : Set X) :=
  (isClopen_discrete {c}).preimage ConnectedComponents.continuous_coe

/-- Every connected-component open subscheme has closed underlying subset in `X`. -/
theorem isClosed_connectedComponentsOpen (c : ConnectedComponents X) :
    IsClosed (X.connectedComponentsOpen c : Set X) :=
  (X.isClopen_connectedComponentsOpen c).isClosed

/-- The inclusion `(X.connectedComponentsOpen c).ι` is also a closed immersion. -/
instance isClosedImmersion_connectedComponentsOpen_ι (c : ConnectedComponents X) :
    IsClosedImmersion (X.connectedComponentsOpen c).ι :=
  IsClosedImmersion.of_isPreimmersion _ (by
    simpa only [Opens.range_ι] using X.isClosed_connectedComponentsOpen c)

open scoped Function in
/-- Distinct connected-component open subschemes are pairwise disjoint in `X.Opens`. -/
theorem pairwise_disjoint_connectedComponentsOpen :
    Pairwise (Disjoint on X.connectedComponentsOpen) :=
  fun _ _ h ↦ Opens.coe_disjoint.mp <| Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h (h₁.symm.trans h₂)

variable {X} in
/-- For `c ≠ c'`, `X.connectedComponentsOpen c` and `X.connectedComponentsOpen c'` are disjoint. -/
theorem disjoint_connectedComponentsOpen {c c' : ConnectedComponents X} (h : c ≠ c') :
    Disjoint (X.connectedComponentsOpen c) (X.connectedComponentsOpen c') :=
  X.pairwise_disjoint_connectedComponentsOpen h

/-- The connected-component open subschemes cover `X`. -/
@[simp]
theorem iSup_connectedComponentsOpen :
    ⨆ c : ConnectedComponents X, X.connectedComponentsOpen c = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨x, rfl⟩

/-- The canonical open cover `{X_c ↪ X}_{c ∈ π₀(X)}` of a locally connected scheme `X`. -/
@[expose] noncomputable def connectedComponentsOpenCover : X.OpenCover where
  I₀ := ConnectedComponents X
  X c := X.connectedComponentsOpen c
  f c := (X.connectedComponentsOpen c).ι
  mem₀ := (X.openCoverOfIsOpenCover X.connectedComponentsOpen X.iSup_connectedComponentsOpen).mem₀

/-- Definitional equality for `Scheme.connectedComponentsOpenCover`. -/
theorem connectedComponentsOpenCover_def :
    X.connectedComponentsOpenCover =
      X.openCoverOfIsOpenCover X.connectedComponentsOpen X.iSup_connectedComponentsOpen := by rfl

/-- The indexing type of `X.connectedComponentsOpenCover` is `ConnectedComponents X`. -/
@[simp]
theorem connectedComponentsOpenCover_I₀ :
    X.connectedComponentsOpenCover.I₀ = ConnectedComponents X := rfl

/-- The `c`-th chart of `X.connectedComponentsOpenCover` is `X.connectedComponentsOpen c`. -/
@[simp]
theorem connectedComponentsOpenCover_X (c : ConnectedComponents X) :
    X.connectedComponentsOpenCover.X c = (X.connectedComponentsOpen c : Scheme.{u}) := rfl

/-- The `c`-th map of `X.connectedComponentsOpenCover` is the open immersion
`(X.connectedComponentsOpen c).ι`. -/
@[simp]
theorem connectedComponentsOpenCover_f (c : ConnectedComponents X) :
    X.connectedComponentsOpenCover.f c = (X.connectedComponentsOpen c).ι := rfl

end ConnectedComponentsOpen

section ComponentBijection

variable (X : Scheme.{u}) [IsLocallyNoetherian X] [IsUnibranch X]

/-- On a locally Noetherian unibranch scheme `X`, each connected component `X_c` is irreducible. -/
instance irreducibleSpace_connectedComponentsOpen (c : ConnectedComponents X) :
    IrreducibleSpace (X.connectedComponentsOpen c : Scheme.{u}) :=
  IsUnibranch.irreducibleSpace (X.connectedComponentsOpen c : Scheme.{u})

/-- On a locally Noetherian unibranch scheme `X`, `(X.connectedComponentsOpen c : Set X)` is an
irreducible subset of `X`. -/
theorem isIrreducible_connectedComponentsOpen (c : ConnectedComponents X) :
    IsIrreducible (X.connectedComponentsOpen c : Set X) := by
  have hUniv : IsIrreducible (Set.univ : Set (X.connectedComponentsOpen c : Scheme.{u})) :=
    IrreducibleSpace.isIrreducible_univ _
  have hEq : Subtype.val '' (Set.univ : Set (X.connectedComponentsOpen c : Scheme.{u})) =
      (X.connectedComponentsOpen c : Set X) :=
    Set.ext fun x ↦ ⟨fun ⟨y, _, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, trivial, rfl⟩⟩
  exact hEq ▸ hUniv.image Subtype.val continuous_subtype_val.continuousOn

/-- On a locally Noetherian unibranch scheme `X`, every connected component is an irreducible
component of `X`. -/
theorem coe_connectedComponentsOpen_mem_irreducibleComponents (c : ConnectedComponents X) :
    (X.connectedComponentsOpen c : Set X) ∈ irreducibleComponents X := by
  refine ⟨X.isIrreducible_connectedComponentsOpen c, fun Z hZ hsub ↦ ?_⟩
  obtain ⟨x, hx⟩ := (X.isIrreducible_connectedComponentsOpen c).nonempty
  obtain rfl : (x : ConnectedComponents X) = c := X.mem_connectedComponentsOpen.mp hx
  intro y hy
  have hconn := hZ.isConnected.isPreconnected.subset_connectedComponent (hsub hx) hy
  change y ∈ (X.connectedComponentsOpen x : Set X)
  rwa [X.connectedComponentsOpen_mk x, X.coe_connectedComponentOpen x]

private lemma eq_connectedComponentsOpen_of_mem_irreducibleComponents {Z : Set X}
    (hZ : Z ∈ irreducibleComponents X) {x : X} (hx : x ∈ Z) :
    Z = (X.connectedComponentsOpen x : Set X) := by
  have hsub : Z ⊆ (X.connectedComponentsOpen x : Set X) := fun y hy ↦ by
    rw [X.connectedComponentsOpen_mk x, X.coe_connectedComponentOpen x]
    exact hZ.1.isConnected.isPreconnected.subset_connectedComponent hx hy
  exact hsub.antisymm (hZ.2 (X.isIrreducible_connectedComponentsOpen x) hsub)

variable {X} in
/-- On a locally Noetherian unibranch scheme `X`, every irreducible component of `X` is open. -/
theorem isOpen_of_mem_irreducibleComponents {Z : Set X} (hZ : Z ∈ irreducibleComponents X) :
    IsOpen Z := by
  obtain ⟨x, hx⟩ := hZ.1.nonempty
  rw [eq_connectedComponentsOpen_of_mem_irreducibleComponents X hZ hx]
  exact (X.connectedComponentsOpen x).isOpen

variable {X} in
/-- On a locally Noetherian unibranch scheme `X`, every irreducible component of `X` is clopen. -/
theorem isClopen_of_mem_irreducibleComponents {Z : Set X} (hZ : Z ∈ irreducibleComponents X) :
    IsClopen Z :=
  ⟨isClosed_of_mem_irreducibleComponents Z hZ, isOpen_of_mem_irreducibleComponents hZ⟩

/-- On a locally Noetherian unibranch scheme `X`, inclusion of connected components defines a
canonical equivalence `ConnectedComponents X ≃ irreducibleComponents X`. -/
noncomputable def connectedComponentsEquivIrreducibleComponents :
    ConnectedComponents X ≃ irreducibleComponents X where
  toFun c := ⟨(X.connectedComponentsOpen c : Set X),
    X.coe_connectedComponentsOpen_mem_irreducibleComponents c⟩
  invFun Z := Z.2.1.nonempty.some
  left_inv c := by
    set Z : irreducibleComponents X :=
      ⟨(X.connectedComponentsOpen c : Set X),
        X.coe_connectedComponentsOpen_mem_irreducibleComponents c⟩
    exact X.mem_connectedComponentsOpen.mp Z.2.1.nonempty.some_mem
  right_inv Z := Subtype.ext <|
    (eq_connectedComponentsOpen_of_mem_irreducibleComponents X Z.2 Z.2.1.nonempty.some_mem).symm

/-- Formula for applying `Scheme.connectedComponentsEquivIrreducibleComponents`. -/
theorem connectedComponentsEquivIrreducibleComponents_apply (c : ConnectedComponents X) :
    X.connectedComponentsEquivIrreducibleComponents c =
      ⟨(X.connectedComponentsOpen c : Set X),
        X.coe_connectedComponentsOpen_mem_irreducibleComponents c⟩ := by rfl

/-- The underlying set of `X.connectedComponentsEquivIrreducibleComponents c` is
`(X.connectedComponentsOpen c : Set X)`. -/
@[simp]
theorem coe_connectedComponentsEquivIrreducibleComponents_apply (c : ConnectedComponents X) :
    (X.connectedComponentsEquivIrreducibleComponents c : Set X) = X.connectedComponentsOpen c := by
  rfl

/-- The inverse of `X.connectedComponentsEquivIrreducibleComponents` sends `Z` to the connected
component of any point `x ∈ Z`. -/
theorem connectedComponentsEquivIrreducibleComponents_symm_mk (Z : irreducibleComponents X)
    {x : X} (hx : x ∈ (Z : Set X)) :
    X.connectedComponentsEquivIrreducibleComponents.symm Z = x := by
  apply X.connectedComponentsEquivIrreducibleComponents.injective
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext (eq_connectedComponentsOpen_of_mem_irreducibleComponents X Z.2 hx)

end ComponentBijection

section ComponentInheritance

/-- On a locally Noetherian reduced unibranch scheme `X`, each connected component is integral. -/
instance isIntegral_connectedComponentsOpen_of_isReduced (X : Scheme.{u}) [IsLocallyNoetherian X]
    [IsUnibranch X] [IsReduced X] (c : ConnectedComponents X) :
    IsIntegral (X.connectedComponentsOpen c : Scheme.{u}) :=
  IsUnibranch.isIntegral (X.connectedComponentsOpen c : Scheme.{u})

/-- On a locally Noetherian normal scheme `X`, each connected component `X_c` is integral and
normal. -/
theorem isIntegral_and_isNormalScheme_connectedComponentsOpen (X : Scheme.{u})
    [IsLocallyNoetherian X] [TauCeti.AlgebraicGeometry.IsNormalScheme X]
    (c : ConnectedComponents X) :
    IsIntegral (X.connectedComponentsOpen c : Scheme.{u}) ∧
      TauCeti.AlgebraicGeometry.IsNormalScheme (X.connectedComponentsOpen c : Scheme.{u}) :=
  ⟨inferInstance, inferInstance⟩

/-- On a regular scheme `X`, each connected component `X_c` is integral and regular. -/
theorem isIntegral_and_isRegular_connectedComponentsOpen (X : Scheme.{u})
    [TauCeti.AlgebraicGeometry.IsRegular X] (c : ConnectedComponents X) :
    IsIntegral (X.connectedComponentsOpen c : Scheme.{u}) ∧
      TauCeti.AlgebraicGeometry.IsRegular (X.connectedComponentsOpen c : Scheme.{u}) :=
  ⟨inferInstance, inferInstance⟩

end ComponentInheritance

section CoproductAndSections

/-- Every Noetherian scheme has finitely many connected components. -/
instance finite_connectedComponents_of_isNoetherian (X : Scheme.{u}) [IsNoetherian X] :
    Finite (ConnectedComponents X) :=
  TauCeti.finite_connectedComponents_of_noetherianSpace

private lemma subsingleton_sections_of_eq_bot {X : Scheme.{u}} {U : X.Opens} (hU : U = ⊥) :
    Subsingleton Γ(X, U) := by
  subst hU; have : IsEmpty (⊥ : X.Opens).toScheme := inferInstanceAs (IsEmpty (∅ : Set X))
  exact (⊥ : X.Opens).topIso.commRingCatIsoToRingEquiv.symm.injective.subsingleton

section LocallyConnected

variable (X : Scheme.{u}) [LocallyConnectedSpace X]

/-- The coproduct morphism from the disjoint union of connected components of `X` is an
isomorphism. -/
noncomputable instance isIso_sigmaDesc_connectedComponentsOpen_ι :
    IsIso (Limits.Sigma.desc fun c : ConnectedComponents X ↦ (X.connectedComponentsOpen c).ι) := by
  refine (Limits.Cofan.nonempty_isColimit_iff_isIso_sigmaDesc
    (Limits.Cofan.mk X fun c : ConnectedComponents X ↦ (X.connectedComponentsOpen c).ι)).mp
    (nonempty_isColimit_cofanMk_of _ ?_ ?_)
  · simp_rw [Opens.opensRange_ι]; exact X.iSup_connectedComponentsOpen
  · intro c₁ c₂ h
    simpa only [Function.onFun, Opens.opensRange_ι] using X.disjoint_connectedComponentsOpen h

/-- Canonical scheme isomorphism
`(∐ fun c : ConnectedComponents X ↦ (X.connectedComponentsOpen c : Scheme.{u})) ≅ X`. -/
noncomputable def connectedComponentsCoprodIso :
    (∐ fun c : ConnectedComponents X ↦ (X.connectedComponentsOpen c : Scheme.{u})) ≅ X :=
  asIso (Limits.Sigma.desc fun c : ConnectedComponents X ↦ (X.connectedComponentsOpen c).ι)

/-- Definitional equality for `Scheme.connectedComponentsCoprodIso`. -/
theorem connectedComponentsCoprodIso_def :
    X.connectedComponentsCoprodIso =
      asIso (Limits.Sigma.desc fun c : ConnectedComponents X ↦ (X.connectedComponentsOpen c).ι) :=
  by rfl

/-- The forward morphism of `Scheme.connectedComponentsCoprodIso` is `Limits.Sigma.desc` of the
connected-component inclusions. -/
theorem connectedComponentsCoprodIso_hom :
    X.connectedComponentsCoprodIso.hom =
      Limits.Sigma.desc fun c : ConnectedComponents X ↦ (X.connectedComponentsOpen c).ι := by rfl

/-- Composing the `c`-th coproduct inclusion with `X.connectedComponentsCoprodIso.hom` yields
`(X.connectedComponentsOpen c).ι`. -/
@[reassoc (attr := simp)]
theorem ι_connectedComponentsCoprodIso_hom (c : ConnectedComponents X) :
    Limits.Sigma.ι
        (fun c : ConnectedComponents X ↦ (X.connectedComponentsOpen c : Scheme.{u})) c ≫
      X.connectedComponentsCoprodIso.hom = (X.connectedComponentsOpen c).ι := by
  rw [connectedComponentsCoprodIso_hom, Limits.Sigma.ι_comp_desc]

/-- Composing `(X.connectedComponentsOpen c).ι` with `X.connectedComponentsCoprodIso.inv` yields
the `c`-th coproduct inclusion. -/
@[reassoc (attr := simp)]
theorem connectedComponentsOpen_ι_connectedComponentsCoprodIso_inv (c : ConnectedComponents X) :
    (X.connectedComponentsOpen c).ι ≫ X.connectedComponentsCoprodIso.inv =
      Limits.Sigma.ι
        (fun c : ConnectedComponents X ↦ (X.connectedComponentsOpen c : Scheme.{u})) c := by
  rw [← X.ι_connectedComponentsCoprodIso_hom c, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Canonical ring isomorphism `Γ(X, ⊤) ≃+* ∀ c : ConnectedComponents X, Γ(X, X_c)` via restriction
to connected components. -/
noncomputable def connectedComponentsSectionsEquiv :
    Γ(X, ⊤) ≃+* ∀ c : ConnectedComponents X, Γ(X, X.connectedComponentsOpen c) := by
  refine RingEquiv.ofBijective
    (RingHom.pi fun c : ConnectedComponents X ↦
      (X.presheaf.map (homOfLE (le_top : X.connectedComponentsOpen c ≤ ⊤)).op).hom)
    ⟨fun s₁ s₂ h ↦ X.sheaf.eq_of_locally_eq' X.connectedComponentsOpen ⊤ (fun _ ↦ homOfLE le_top)
      (le_of_eq X.iSup_connectedComponentsOpen.symm) s₁ s₂ fun c ↦ congr_fun h c, fun sf ↦ ?_⟩
  obtain ⟨s, hs, -⟩ := X.sheaf.existsUnique_gluing' X.connectedComponentsOpen ⊤
    (fun _ ↦ homOfLE le_top) (le_of_eq X.iSup_connectedComponentsOpen.symm) sf fun c₁ c₂ ↦ by
      rcases eq_or_ne c₁ c₂ with rfl | hne
      · rfl
      · exact (subsingleton_sections_of_eq_bot
          (X.disjoint_connectedComponentsOpen hne).eq_bot).elim _ _
  exact ⟨s, funext hs⟩

/-- Applying `X.connectedComponentsSectionsEquiv` to a global section `s` restricts `s` to each
connected component `c`. -/
@[simp, grind =]
theorem connectedComponentsSectionsEquiv_apply (s : Γ(X, ⊤)) (c : ConnectedComponents X) :
    X.connectedComponentsSectionsEquiv s c =
      X.presheaf.map (homOfLE (le_top : X.connectedComponentsOpen c ≤ ⊤)).op s := by rfl

/-- Restricting `X.connectedComponentsSectionsEquiv.symm sf` to the connected component `c`
recovers `sf c`. -/
@[simp]
theorem map_connectedComponentsSectionsEquiv_symm
    (sf : ∀ c : ConnectedComponents X, Γ(X, X.connectedComponentsOpen c))
    (c : ConnectedComponents X) :
    X.presheaf.map (homOfLE (le_top : X.connectedComponentsOpen c ≤ ⊤)).op
        (X.connectedComponentsSectionsEquiv.symm sf) = sf c :=
  congr_fun (X.connectedComponentsSectionsEquiv.apply_symm_apply sf) c

end LocallyConnected

/-- On any integral normal scheme `Y`, the global sections ring `Γ(Y, ⊤)` is integrally closed. -/
theorem isIntegrallyClosed_sections_top_of_isNormalScheme (Y : Scheme.{u}) [IsIntegral Y]
    [TauCeti.AlgebraicGeometry.IsNormalScheme Y] : IsIntegrallyClosed Γ(Y, ⊤) := by
  obtain ⟨x₀⟩ : Nonempty Y := inferInstance
  have : Nonempty (⊤ : Y.Opens) := ⟨⟨x₀, trivial⟩⟩
  rw [isIntegrallyClosed_iff (FractionRing Γ(Y, ⊤))]; intro α hα
  let j : FractionRing Γ(Y, ⊤) →ₐ[Γ(Y, ⊤)] Y.functionField :=
    IsFractionRing.liftAlgHom (g := Algebra.ofId Γ(Y, ⊤) Y.functionField)
      (Y.germToFunctionField_injective ⊤)
  set β : Y.functionField := j α
  have hβ : _root_.IsIntegral Γ(Y, ⊤) β := hα.map j
  let U : Y → Y.Opens := fun x ↦ (Y.affineCover.f (Y.affineCover.idx x)).opensRange
  have hU_cov : (⊤ : Y.Opens) ≤ ⨆ x : Y, U x := fun x _ ↦
    Opens.mem_iSup.mpr ⟨x, Y.affineCover.covers x⟩
  have hU_sec : ∀ x : Y, ∃ (hne : Nonempty (U x)) (s : Γ(Y, U x)),
      Y.germToFunctionField (U x) s = β := fun x ↦ by
    have hne : Nonempty (U x) := ⟨⟨x, Y.affineCover.covers x⟩⟩
    have hAff : IsAffineOpen (U x) :=
      isAffineOpen_opensRange (Y.affineCover.f (Y.affineCover.idx x))
    have : IsIntegrallyClosed Γ(Y, U x) :=
      TauCeti.AlgebraicGeometry.IsNormalScheme.isIntegrallyClosed_of_isAffineOpen hAff
    have : IsFractionRing Γ(Y, U x) Y.functionField :=
      functionField_isFractionRing_of_isAffineOpen Y (U x) hAff
    let := (Y.presheaf.map (homOfLE (le_top : U x ≤ ⊤)).op).hom.toAlgebra
    have hcomp : (Y.germToFunctionField (U x)).hom.comp
        (Y.presheaf.map (homOfLE (le_top : U x ≤ ⊤)).op).hom = (Y.germToFunctionField ⊤).hom :=
      RingHom.ext fun r ↦ Y.presheaf.germ_res_apply (homOfLE le_top) (genericPoint Y) _ r
    have : IsScalarTower Γ(Y, ⊤) Γ(Y, U x) Y.functionField :=
      IsScalarTower.of_algebraMap_eq' hcomp.symm
    have hβ_Ux : _root_.IsIntegral Γ(Y, U x) β := hβ.tower_top
    obtain ⟨s, hs⟩ := IsIntegrallyClosed.isIntegral_iff.mp hβ_Ux
    exact ⟨hne, s, hs⟩
  choose hneU sf hsf using hU_sec
  obtain ⟨s, hs, -⟩ := Y.sheaf.existsUnique_gluing' U ⊤ (fun _ ↦ homOfLE le_top) hU_cov sf
    fun x y ↦ by
      by_cases hne : Nonempty (U x ⊓ U y : Y.Opens)
      · apply Y.germToFunctionField_injective (U x ⊓ U y)
        have := hneU x; have := hneU y
        exact ((Y.presheaf.germ_res_apply (homOfLE inf_le_left) (genericPoint Y) _ (sf x)).trans
          (hsf x)).trans
          ((Y.presheaf.germ_res_apply (homOfLE inf_le_right) (genericPoint Y) _ (sf y)).trans
            (hsf y)).symm
      · exact (subsingleton_sections_of_eq_bot (Opens.ext <|
          Set.eq_empty_of_forall_notMem fun z hz ↦ hne ⟨⟨z, hz⟩⟩)).elim _ _
  let s' : Γ(Y, ⊤) := s; refine ⟨s', j.injective ?_⟩; have := hneU x₀
  change j (algebraMap Γ(Y, ⊤) (FractionRing Γ(Y, ⊤)) s') = j α; rw [j.commutes s']
  change Y.germToFunctionField ⊤ s' = β
  have hs0 : Y.presheaf.map (homOfLE (le_top : U x₀ ≤ ⊤)).op s' = sf x₀ := hs x₀
  have hgen : genericPoint Y ∈ U x₀ :=
    ((genericPoint_spec Y).mem_open_set_iff (U x₀).isOpen).mpr (by simpa using hneU x₀)
  rw [← Y.presheaf.germ_res_apply (homOfLE (le_top : U x₀ ≤ ⊤)) (genericPoint Y) hgen s',
    hs0, hsf x₀]

/-- On a locally Noetherian normal scheme `X`, `Γ(X, X.connectedComponentsOpen c)` is a domain. -/
instance isDomain_sections_connectedComponentsOpen_of_isNormalScheme (X : Scheme.{u})
    [IsLocallyNoetherian X] [TauCeti.AlgebraicGeometry.IsNormalScheme X]
    (c : ConnectedComponents X) : IsDomain Γ(X, X.connectedComponentsOpen c) := by
  let U := X.connectedComponentsOpen c; have : IsIntegral (U : Scheme.{u}) := inferInstance
  exact U.topIso.commRingCatIsoToRingEquiv.symm.toMulEquiv.isDomain Γ((U : Scheme.{u}), ⊤)

/-- On a locally Noetherian normal scheme `X`, `Γ(X, X.connectedComponentsOpen c)` is integrally
closed. -/
instance isIntegrallyClosed_sections_connectedComponentsOpen_of_isNormalScheme (X : Scheme.{u})
    [IsLocallyNoetherian X] [TauCeti.AlgebraicGeometry.IsNormalScheme X]
    (c : ConnectedComponents X) : IsIntegrallyClosed Γ(X, X.connectedComponentsOpen c) := by
  let U := X.connectedComponentsOpen c
  have : IsIntegrallyClosed Γ((U : Scheme.{u}), ⊤) :=
    isIntegrallyClosed_sections_top_of_isNormalScheme (U : Scheme.{u})
  exact .of_equiv U.topIso.commRingCatIsoToRingEquiv

end CoproductAndSections

end AlgebraicGeometry.Scheme
