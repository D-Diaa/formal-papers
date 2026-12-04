module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality
public import TauCeti.AlgebraicTopology.UniversalCover.Deck.FundamentalGroup.Basic
public import TauCeti.Topology.ConnectedComponents
public import TauCeti.Topology.Homotopy.Monodromy.PreimageComponents
public import TauCeti.Topology.IsLocalHomeomorph

import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup

/-!
# Deck Actions on Preimage Components, Component Stabilizers, and Cyclic Index Uniqueness

This module develops reusable covering-space infrastructure connecting the deck transformation
group `deck p` of a covering map `p : E → B` to the path components `ZerothHomotopy (p ⁻¹' A)` and
connected components `ConnectedComponents (p ⁻¹' A)` of the preimage of a subspace `A : Set B`,
together with cyclic subgroup index uniqueness for `ZMod`:

1. **Deck action on preimages and components (`\label{def:uc-preimage-deck-action}`,
   `\label{prop:uc-preimage-deck-transitivity}`)**: every deck transformation `φ : deck p`
   restricts to a homeomorphism `TauCeti.Deck.preimageHomeomorph A φ : (p ⁻¹' A) ≃ₜ (p ⁻¹' A)` and
   induces compatible continuous actions on `p ⁻¹' A`, `ZerothHomotopy (p ⁻¹' A)`, and
   `ConnectedComponents (p ⁻¹' A)`. When `p` is a regular covering map and `A` is path-connected,
   `deck p` acts transitively on both `ZerothHomotopy (p ⁻¹' A)` and
   `ConnectedComponents (p ⁻¹' A)`. When `A` is locally path-connected, the covering restriction
   `A.restrictPreimage p : p ⁻¹' A → A` forces `p ⁻¹' A` to be locally path-connected, yielding a
   canonical `deck p`-equivariant bijection
   `ConnectedComponents (p ⁻¹' A) ≃ ZerothHomotopy (p ⁻¹' A)`.
2. **Path-lifting component stabilizer and index formulas
   (`\label{thm:uc-component-stabilizer}`, `\label{cor:uc-component-card-index}`)**: for a regular
   covering map `p : E → B` with simply connected total space `E`, `a₀ : A`, and
   `e₀ : p ⁻¹' {a₀.1}`, the stabilizer in `deck p` of the path component
   `ZerothHomotopy.mk ⟨e₀.1, ...⟩` consists precisely of the deck transformations corresponding
   under `hreg.fundamentalGroupEquiv hp e₀` to the image of `π₁(A, a₀) → π₁(B, a₀.1)` (and in the
   commutative case equals the mapped range subgroup under
   `hreg.fundamentalGroupDeckEquiv hp e₀ hcomm`). By orbit-stabilizer and transitivity,
   `Nat.card (ZerothHomotopy (p ⁻¹' A))` equals both the stabilizer index in `deck p` and the
   subgroup index of `range (π₁(A, a₀) → π₁(B, a₀.1))` in `π₁(B, a₀.1)`; under
   `[LocallyPathConnectedSpace A]` the same holds for `ConnectedComponents (p ⁻¹' A)`.
3. **Abelian Hurewicz specialization (`\label{cor:uc-component-card-hurewicz}`)**: when `deck p` is
   commutative and both `A` and `B` are path-connected (`E B : Type`), the component count equals
   the index of the image of `H₁(A; ℤ) → H₁(B; ℤ)` inside `H₁(B; ℤ)` via the degree-one Hurewicz
   isomorphism `TauCeti.HurewiczOne.hurewiczHomologyAddEquiv`.
4. **Cyclic subgroup index uniqueness and witnesses (`\label{prop:uc-zmod-index-uniqueness}`)**:
   re-uses Mathlib's `IsCyclic.subgroup_eq_iff_index_eq` / `IsAddCyclic.addSubgroup_eq_iff_index_eq`
   and records the `ZMod` specialization `ZMod.addSubgroup_eq_iff_index_eq`, together with
   nontrivial covering, finite cyclic (`ZMod 6`), and non-cyclic sharpness (`ZMod 2 × ZMod 2`)
   witnesses.

## Main declarations

- `TauCeti.Deck.preimageHomeomorph`, `TauCeti.Deck.preimageHomeomorphHom`,
  `TauCeti.Deck.preimageSubMulAction`, `TauCeti.Deck.instPreimageMulAction`,
  `TauCeti.Deck.instPreimageContinuousConstSMul`
- `ZerothHomotopy.instMulActionOfContinuousConstSMul`,
  `TauCeti.Deck.instZerothHomotopyPreimageMulAction`,
  `TauCeti.Deck.instConnectedComponentsPreimageMulAction`
- `TauCeti.Deck.IsRegular.zerothHomotopy_preimage_isPretransitive`,
  `TauCeti.Deck.IsRegular.connectedComponents_preimage_isPretransitive`,
  `TauCeti.Deck.locallyPathConnectedSpace_preimage`,
  `TauCeti.Deck.connectedComponentsPreimageEquivZerothHomotopy`,
  `TauCeti.Deck.connectedComponentsPreimageEquivZerothHomotopy_smul`
- `TauCeti.Deck.IsRegular.mem_stabilizer_zerothHomotopy_iff`,
  `TauCeti.Deck.IsRegular.stabilizer_zerothHomotopy_eq_image_fundamentalGroup`,
  `TauCeti.Deck.IsRegular.stabilizer_zerothHomotopy_eq_map_range`,
  `TauCeti.Deck.IsRegular.stabilizer_connectedComponents_eq_stabilizer_zerothHomotopy`,
  `TauCeti.Deck.IsRegular.natCard_zerothHomotopy_eq_index_stabilizer`,
  `TauCeti.Deck.IsRegular.natCard_zerothHomotopy_eq_index`,
  `TauCeti.Deck.IsRegular.natCard_connectedComponents_eq_index_stabilizer`,
  `TauCeti.Deck.IsRegular.natCard_connectedComponents_eq_index`
- `TauCeti.Deck.IsRegular.natCard_zerothHomotopy_eq_index_singularHomologyMap`,
  `TauCeti.Deck.IsRegular.natCard_connectedComponents_eq_index_singularHomologyMap`
- `ZMod.addSubgroup_eq_iff_index_eq`
- `TauCeti.Deck.addCircle_preimage_univ_natCard_eq_one`,
  `ZMod.addSubgroup_zmultiples_two_eq_of_index_two_mod_six`,
  `ZMod.exists_ne_addSubgroup_index_eq_prod_zmod_two`
-/

public section

open CategoryTheory Function Set Topology

/-! ### Part 1: Continuous Actions on Path Components (`ZerothHomotopy`) -/

namespace ZerothHomotopy

variable {G X : Type*} [Monoid G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- A monoid action by continuous maps induces a `MulAction` on path components `ZerothHomotopy X`,
sending `ZerothHomotopy.mk x` to `ZerothHomotopy.mk (g • x)`. -/
noncomputable instance instMulActionOfContinuousConstSMul : MulAction G (ZerothHomotopy X) where
  smul g := ZerothHomotopy.lift (fun x ↦ ZerothHomotopy.mk (g • x)) fun _ _ γ ↦
    ZerothHomotopy.sound (γ.map (continuous_const_smul g))
  one_smul c := Quotient.inductionOn c fun x ↦ congrArg ZerothHomotopy.mk (one_smul G x)
  mul_smul g h c := Quotient.inductionOn c fun x ↦ congrArg ZerothHomotopy.mk (mul_smul g h x)

/-- On representatives, the induced action on `ZerothHomotopy X` acts on the underlying point. -/
@[simp, grind =]
theorem smul_mk (g : G) (x : X) :
    g • ZerothHomotopy.mk x = ZerothHomotopy.mk (g • x) :=
  rfl

/-- The canonical surjection `ZerothHomotopy.toConnectedComponents` is `G`-equivariant. -/
@[simp]
theorem toConnectedComponents_smul (g : G) (c : ZerothHomotopy X) :
    (g • c).toConnectedComponents = g • c.toConnectedComponents :=
  Quotient.inductionOn c fun _ ↦ rfl

end ZerothHomotopy

/-! ### Part 2: Deck Actions on Preimages and Their Components -/

namespace TauCeti

namespace Deck

section PreimageAction

variable {E B : Type*} [TopologicalSpace E] {p : E → B}

/-- Every deck transformation `φ : deck p` preserves `p ⁻¹' A` and therefore restricts to a
self-homeomorphism `(p ⁻¹' A) ≃ₜ (p ⁻¹' A)`. -/
def preimageHomeomorph (A : Set B) (φ : deck p) : (p ⁻¹' A) ≃ₜ (p ⁻¹' A) :=
  φ.1.subtype fun e ↦ by
    simp only [mem_preimage]
    have hφ : p (φ.1 e) = p e := congrFun (deck.comp_eq φ) e
    rw [hφ]

/-- Explicit characterization of `preimageHomeomorph`. -/
theorem preimageHomeomorph_def (A : Set B) (φ : deck p) :
    preimageHomeomorph A φ =
      φ.1.subtype (fun e ↦ by
        simp only [mem_preimage]
        have hφ : p (φ.1 e) = p e := congrFun (deck.comp_eq φ) e
        rw [hφ]) := by
  rfl

@[simp, grind =]
theorem preimageHomeomorph_apply (A : Set B) (φ : deck p) (e : p ⁻¹' A) :
    (preimageHomeomorph A φ e : E) = φ.1 e.1 := by
  rfl

@[simp, grind =]
theorem preimageHomeomorph_symm_apply (A : Set B) (φ : deck p) (e : p ⁻¹' A) :
    ((preimageHomeomorph A φ).symm e : E) = φ.1.symm e.1 := by
  rfl

/-- Restriction of deck transformations to `p ⁻¹' A` as a group homomorphism into
`(p ⁻¹' A) ≃ₜ (p ⁻¹' A)`. -/
def preimageHomeomorphHom (p : E → B) (A : Set B) : deck p →* ((p ⁻¹' A) ≃ₜ (p ⁻¹' A)) where
  toFun := preimageHomeomorph A
  map_one' := by
    ext e
    simp
  map_mul' φ ψ := by
    ext e
    simp

/-- Explicit formula for `preimageHomeomorphHom`. -/
theorem preimageHomeomorphHom_def (p : E → B) (A : Set B) (φ : deck p) :
    preimageHomeomorphHom p A φ = preimageHomeomorph A φ := by
  rfl

@[simp, grind =]
theorem preimageHomeomorphHom_apply (A : Set B) (φ : deck p) (e : p ⁻¹' A) :
    preimageHomeomorphHom p A φ e = preimageHomeomorph A φ e := by
  rfl

@[simp]
theorem preimageHomeomorph_one (A : Set B) :
    preimageHomeomorph (p := p) A 1 = 1 :=
  map_one (preimageHomeomorphHom p A)

@[simp]
theorem preimageHomeomorph_mul (A : Set B) (φ ψ : deck p) :
    preimageHomeomorph A (φ * ψ) = preimageHomeomorph A φ * preimageHomeomorph A ψ :=
  map_mul (preimageHomeomorphHom p A) φ ψ

@[simp]
theorem preimageHomeomorph_inv (A : Set B) (φ : deck p) :
    preimageHomeomorph A φ⁻¹ = (preimageHomeomorph A φ)⁻¹ :=
  map_inv (preimageHomeomorphHom p A) φ

@[simp]
theorem preimageHomeomorph_symm (A : Set B) (φ : deck p) :
    (preimageHomeomorph A φ).symm = preimageHomeomorph A φ⁻¹ := by
  ext e
  simp

/-- The preimage `p ⁻¹' A` as a `deck p`-stable subset of `E`. -/
@[expose]
def preimageSubMulAction (p : E → B) (A : Set B) : SubMulAction (deck p) E where
  carrier := p ⁻¹' A
  smul_mem' φ e he := by
    have hproj : p (φ • e) = p e := deck.proj_smul φ e
    exact Set.mem_preimage.mpr (hproj.symm ▸ he)

/-- Explicit carrier formula for `preimageSubMulAction`. -/
theorem preimageSubMulAction_coe (p : E → B) (A : Set B) :
    (preimageSubMulAction p A : Set E) = p ⁻¹' A :=
  rfl

/-- Deck transformations act on `p ⁻¹' A` by restricting their action on `E`. -/
instance instPreimageMulAction (A : Set B) : MulAction (deck p) (p ⁻¹' A) :=
  (preimageSubMulAction p A).mulAction

@[simp, grind =]
theorem preimage_smul_coe {A : Set B} (φ : deck p) (e : p ⁻¹' A) :
    ((φ • e : p ⁻¹' A) : E) = φ.1 e.1 :=
  (SubMulAction.val_smul (p := preimageSubMulAction p A) φ e).trans (deck.smul_eq_apply φ e.1)

/-- The deck action on `p ⁻¹' A` agrees pointwise with `preimageHomeomorph A φ`. -/
theorem preimage_smul_eq_preimageHomeomorph {A : Set B} (φ : deck p) (e : p ⁻¹' A) :
    φ • e = preimageHomeomorph A φ e :=
  Subtype.ext ((preimage_smul_coe φ e).trans (preimageHomeomorph_apply A φ e).symm)

/-- Each deck transformation acts continuously on `p ⁻¹' A`. -/
instance instPreimageContinuousConstSMul (A : Set B) :
    ContinuousConstSMul (deck p) (p ⁻¹' A) where
  continuous_const_smul φ := by
    have hfun : (fun e : p ⁻¹' A ↦ φ • e) = preimageHomeomorph A φ :=
      funext (preimage_smul_eq_preimageHomeomorph φ)
    rw [hfun]
    exact (preimageHomeomorph A φ).continuous

/-- Induced action of `deck p` on the path components `ZerothHomotopy (p ⁻¹' A)`. -/
noncomputable instance instZerothHomotopyPreimageMulAction (A : Set B) :
    MulAction (deck p) (ZerothHomotopy (p ⁻¹' A)) :=
  inferInstance

/-- Induced action of `deck p` on the connected components `ConnectedComponents (p ⁻¹' A)`. -/
noncomputable instance instConnectedComponentsPreimageMulAction (A : Set B) :
    MulAction (deck p) (ConnectedComponents (p ⁻¹' A)) :=
  inferInstance

@[simp]
theorem zerothHomotopy_preimage_smul_mk {A : Set B} (φ : deck p) (e : p ⁻¹' A) :
    φ • ZerothHomotopy.mk e = ZerothHomotopy.mk (φ • e) :=
  rfl

@[simp]
theorem connectedComponents_preimage_smul_mk {A : Set B} (φ : deck p) (e : p ⁻¹' A) :
    φ • ConnectedComponents.mk e = ConnectedComponents.mk (φ • e) :=
  rfl

end PreimageAction

/-! ### Part 3: Transitivity and Local Path-Connectedness of Preimage Components -/

section Transitivity

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}

/-- If `p : E → B` is a covering map and `A : Set B` is locally path-connected, then `p ⁻¹' A` is
locally path-connected, since `A.restrictPreimage p : p ⁻¹' A → A` is a covering map and hence a
local homeomorphism. -/
theorem locallyPathConnectedSpace_preimage (hp : IsCoveringMap p) (A : Set B)
    [LocallyPathConnectedSpace A] :
    LocallyPathConnectedSpace (p ⁻¹' A) :=
  (hp.restrictPreimage A).isLocalHomeomorph.locallyPathConnectedSpace

/-- For a covering map `p : E → B` and a locally path-connected subset `A : Set B`, the connected
components and path components of `p ⁻¹' A` are canonically in bijection. -/
noncomputable def connectedComponentsPreimageEquivZerothHomotopy (hp : IsCoveringMap p) (A : Set B)
    [LocallyPathConnectedSpace A] :
    ConnectedComponents (p ⁻¹' A) ≃ ZerothHomotopy (p ⁻¹' A) := by
  have := locallyPathConnectedSpace_preimage hp A
  exact connectedComponentsEquivZerothHomotopy

/-- Forward formula for `connectedComponentsPreimageEquivZerothHomotopy` on component classes. -/
@[simp, grind =]
theorem connectedComponentsPreimageEquivZerothHomotopy_mk (hp : IsCoveringMap p) (A : Set B)
    [LocallyPathConnectedSpace A] (e : p ⁻¹' A) :
    connectedComponentsPreimageEquivZerothHomotopy hp A (ConnectedComponents.mk e) =
      ZerothHomotopy.mk e := by
  have := locallyPathConnectedSpace_preimage hp A
  exact connectedComponentsEquivZerothHomotopy_apply e

/-- Inverse formula for `connectedComponentsPreimageEquivZerothHomotopy` on path-component
classes. -/
@[simp, grind =]
theorem connectedComponentsPreimageEquivZerothHomotopy_symm_mk (hp : IsCoveringMap p) (A : Set B)
    [LocallyPathConnectedSpace A] (e : p ⁻¹' A) :
    (connectedComponentsPreimageEquivZerothHomotopy hp A).symm (ZerothHomotopy.mk e) =
      ConnectedComponents.mk e := by
  have := locallyPathConnectedSpace_preimage hp A
  exact connectedComponentsEquivZerothHomotopy_symm_apply e

/-- The bijection `ConnectedComponents (p ⁻¹' A) ≃ ZerothHomotopy (p ⁻¹' A)` is
`deck p`-equivariant. -/
@[simp]
theorem connectedComponentsPreimageEquivZerothHomotopy_smul (hp : IsCoveringMap p) (A : Set B)
    [LocallyPathConnectedSpace A] (φ : deck p) (c : ConnectedComponents (p ⁻¹' A)) :
    connectedComponentsPreimageEquivZerothHomotopy hp A (φ • c) =
      φ • connectedComponentsPreimageEquivZerothHomotopy hp A c := by
  obtain ⟨e, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [connectedComponents_preimage_smul_mk,
    connectedComponentsPreimageEquivZerothHomotopy_mk,
    connectedComponentsPreimageEquivZerothHomotopy_mk,
    zerothHomotopy_preimage_smul_mk]

/-- **Transitivity on preimage path components.** If `p : E → B` is a regular covering map and
`A : Set B` is path-connected, then `deck p` acts transitively on `ZerothHomotopy (p ⁻¹' A)`. -/
theorem IsRegular.zerothHomotopy_preimage_isPretransitive (hp : IsCoveringMap p)
    (hreg : IsRegular p) (A : Set B) [PathConnectedSpace A] :
    MulAction.IsPretransitive (deck p) (ZerothHomotopy (p ⁻¹' A)) := by
  refine MulAction.IsPretransitive.mk fun c₁ c₂ ↦ ?_
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c₁
  obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective c₂
  have hA : IsPathConnected A := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  obtain ⟨e₁, hxe₁⟩ := hp.exists_joinedIn_preimage hA x.2 x.2
  obtain ⟨e₂, hye₂⟩ := hp.exists_joinedIn_preimage hA x.2 y.2
  have heq : p e₁.1 = p e₂.1 := e₁.2.trans e₂.2.symm
  obtain ⟨φ, hφ⟩ := hreg.exists_apply_eq heq
  refine ⟨φ, ?_⟩
  have hmem₁ : (e₁ : E) ∈ p ⁻¹' A := by
    rw [mem_preimage, e₁.2]
    exact x.2
  have hmem₂ : (e₂ : E) ∈ p ⁻¹' A := by
    rw [mem_preimage, e₂.2]
    exact x.2
  have hx_eq : ZerothHomotopy.mk x = ZerothHomotopy.mk (⟨e₁.1, hmem₁⟩ : p ⁻¹' A) :=
    Quotient.sound ((joinedIn_iff_joined x.2 hmem₁).mp hxe₁)
  have hy_eq : ZerothHomotopy.mk y = ZerothHomotopy.mk (⟨e₂.1, hmem₂⟩ : p ⁻¹' A) :=
    Quotient.sound ((joinedIn_iff_joined y.2 hmem₂).mp hye₂)
  rw [hx_eq, hy_eq, zerothHomotopy_preimage_smul_mk]
  congr 1
  exact Subtype.ext (by rw [preimage_smul_coe, hφ])

/-- **Transitivity on preimage connected components.** If `p : E → B` is a regular covering map
and `A : Set B` is path-connected, then `deck p` acts transitively on
`ConnectedComponents (p ⁻¹' A)`. -/
theorem IsRegular.connectedComponents_preimage_isPretransitive (hp : IsCoveringMap p)
    (hreg : IsRegular p) (A : Set B) [PathConnectedSpace A] :
    MulAction.IsPretransitive (deck p) (ConnectedComponents (p ⁻¹' A)) := by
  have htrans := hreg.zerothHomotopy_preimage_isPretransitive hp A
  refine MulAction.IsPretransitive.mk fun c₁ c₂ ↦ ?_
  obtain ⟨z₁, rfl⟩ := ZerothHomotopy.toConnectedComponents_surjective c₁
  obtain ⟨z₂, rfl⟩ := ZerothHomotopy.toConnectedComponents_surjective c₂
  obtain ⟨φ, hφ⟩ := htrans.exists_smul_eq z₁ z₂
  exact ⟨φ, by rw [← ZerothHomotopy.toConnectedComponents_smul, hφ]⟩

end Transitivity

/-! ### Part 4: Path-Lifting Component Stabilizer Theorem and Index Formulas -/

section Stabilizer

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}

/-- **Component stabilizer criterion via path lifting and monodromy.** For a regular covering map
`p : E → B` with simply connected total space `E`, basepoint `a₀ : A`, and lift `e₀ : p ⁻¹' {a₀.1}`,
a deck transformation `φ : deck p` stabilizes the path component `ZerothHomotopy.mk ⟨e₀.1, ...⟩`
of `p ⁻¹' A` if and only if `φ` is realized by the image of some loop class
`γ : FundamentalGroup A a₀` under `hreg.fundamentalGroupEquiv hp e₀`. -/
theorem IsRegular.mem_stabilizer_zerothHomotopy_iff [SimplyConnectedSpace E]
    (hreg : IsRegular p) (hp : IsCoveringMap p) {A : Set B} (a₀ : A) (e₀ : p ⁻¹' {a₀.1})
    (φ : deck p) :
    φ ∈ MulAction.stabilizer (deck p)
        (ZerothHomotopy.mk (⟨e₀.1, by rw [mem_preimage, e₀.2]; exact a₀.2⟩ : p ⁻¹' A)) ↔
      ∃ γ : FundamentalGroup A a₀,
        (hreg.fundamentalGroupEquiv hp e₀
          (FundamentalGroup.map (ContinuousMap.subtypeVal A) a₀ γ)).unop = φ := by
  have heA : (e₀ : E) ∈ p ⁻¹' A := by
    rw [mem_preimage, e₀.2]
    exact a₀.2
  let eA : p ⁻¹' A := ⟨e₀.1, heA⟩
  have hφeA : ((φ • eA : p ⁻¹' A) : E) = φ.1 e₀.1 := preimage_smul_coe φ eA
  have hφfib : p (φ.1 e₀.1) = a₀.1 := (congrFun (deck.comp_eq φ) e₀.1).trans e₀.2
  rw [MulAction.mem_stabilizer_iff, zerothHomotopy_preimage_smul_mk]
  constructor
  · intro h
    have hjoin : Joined eA (φ • eA) := (Quotient.exact h).symm
    have hjoinIn : JoinedIn (p ⁻¹' A) (e₀ : E) (⟨φ.1 e₀.1, hφfib⟩ : p ⁻¹' {a₀.1}) := by
      have hj := (joinedIn_iff_joined heA (φ • eA).2).mpr hjoin
      rwa [hφeA] at hj
    obtain ⟨γ, hγ⟩ := (hp.joinedIn_preimage_iff a₀.2 e₀ ⟨φ.1 e₀.1, hφfib⟩).mp hjoinIn
    refine ⟨γ, ?_⟩
    let gB : FundamentalGroup B a₀.1 := FundamentalGroup.map (ContinuousMap.subtypeVal A) a₀ γ
    have hval : (hreg.fundamentalGroupEquiv hp e₀ gB).unop.1 e₀.1 = φ.1 e₀.1 := by
      rw [hreg.fundamentalGroupEquiv_unop_apply hp e₀ gB]
      exact congrArg Subtype.val hγ
    exact eq_of_apply_eq hp _ φ hval
  · rintro ⟨γ, hγ⟩
    let gB : FundamentalGroup B a₀.1 := FundamentalGroup.map (ContinuousMap.subtypeVal A) a₀ γ
    have hmono : hp.monodromy gB.toPath e₀ = ⟨φ.1 e₀.1, hφfib⟩ := by
      apply Subtype.ext
      have hval := hreg.fundamentalGroupEquiv_unop_apply hp e₀ gB
      rw [hγ] at hval
      exact hval.symm
    have hjoinIn : JoinedIn (p ⁻¹' A) (e₀ : E) ((φ • eA : p ⁻¹' A) : E) := by
      rw [hφeA]
      exact (hp.joinedIn_preimage_iff a₀.2 e₀ ⟨φ.1 e₀.1, hφfib⟩).mpr ⟨γ, hmono⟩
    exact Quotient.sound ((joinedIn_iff_joined heA (φ • eA).2).mp hjoinIn).symm

/-- **Component stabilizer theorem (general non-abelian form).** Membership in the stabilizer of
the base path component `ZerothHomotopy.mk ⟨e₀.1, ...⟩` equals membership in the image of
`π₁(A, a₀) → π₁(B, a₀.1)` transported to `deck p` via `hreg.fundamentalGroupEquiv hp e₀`. -/
theorem IsRegular.stabilizer_zerothHomotopy_eq_image_fundamentalGroup [SimplyConnectedSpace E]
    (hreg : IsRegular p) (hp : IsCoveringMap p) {A : Set B} (a₀ : A) (e₀ : p ⁻¹' {a₀.1}) :
    ∀ φ : deck p,
      φ ∈ MulAction.stabilizer (deck p)
          (ZerothHomotopy.mk (⟨e₀.1, by rw [mem_preimage, e₀.2]; exact a₀.2⟩ : p ⁻¹' A)) ↔
        ∃ γ : FundamentalGroup A a₀,
          (hreg.fundamentalGroupEquiv hp e₀
            (FundamentalGroup.map (ContinuousMap.subtypeVal A) a₀ γ)).unop = φ :=
  hreg.mem_stabilizer_zerothHomotopy_iff hp a₀ e₀

/-- **Component stabilizer theorem (commutative deck-group form).** When `deck p` is commutative,
the stabilizer subgroup in `deck p` of the base path component equals the image of
`(FundamentalGroup.map (ContinuousMap.subtypeVal A) a₀).range` under
`hreg.fundamentalGroupDeckEquiv hp e₀ hcomm`. -/
theorem IsRegular.stabilizer_zerothHomotopy_eq_map_range [SimplyConnectedSpace E]
    (hreg : IsRegular p) (hp : IsCoveringMap p) {A : Set B} (a₀ : A) (e₀ : p ⁻¹' {a₀.1})
    (hcomm : ∀ a b : deck p, a * b = b * a) :
    MulAction.stabilizer (deck p)
        (ZerothHomotopy.mk (⟨e₀.1, by rw [mem_preimage, e₀.2]; exact a₀.2⟩ : p ⁻¹' A)) =
      Subgroup.map (hreg.fundamentalGroupDeckEquiv hp e₀ hcomm : FundamentalGroup B a₀.1 →* deck p)
        (FundamentalGroup.map (ContinuousMap.subtypeVal A) a₀).range := by
  let fA : FundamentalGroup A a₀ →* FundamentalGroup B a₀.1 :=
    FundamentalGroup.map (ContinuousMap.subtypeVal A) a₀
  let ψ : FundamentalGroup B a₀.1 →* deck p := hreg.fundamentalGroupDeckEquiv hp e₀ hcomm
  ext φ
  rw [hreg.mem_stabilizer_zerothHomotopy_iff hp a₀ e₀]
  change (∃ γ : FundamentalGroup A a₀, (hreg.fundamentalGroupEquiv hp e₀ (fA γ)).unop = φ) ↔
    φ ∈ Subgroup.map ψ fA.range
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨γ, rfl⟩
    exact ⟨fA γ, ⟨γ, rfl⟩, hreg.fundamentalGroupDeckEquiv_apply hp e₀ hcomm (fA γ)⟩
  · rintro ⟨_, ⟨γ, rfl⟩, rfl⟩
    exact ⟨γ, (hreg.fundamentalGroupDeckEquiv_apply hp e₀ hcomm (fA γ)).symm⟩

/-- Under `[LocallyPathConnectedSpace A]`, the stabilizer of a connected component of `p ⁻¹' A`
coincides with the stabilizer of the corresponding path component. -/
theorem IsRegular.stabilizer_connectedComponents_eq_stabilizer_zerothHomotopy
    (hp : IsCoveringMap p) {A : Set B} [LocallyPathConnectedSpace A] (e : p ⁻¹' A) :
    MulAction.stabilizer (deck p) (ConnectedComponents.mk e) =
      MulAction.stabilizer (deck p) (ZerothHomotopy.mk e) := by
  ext φ
  rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff]
  have heq := (connectedComponentsPreimageEquivZerothHomotopy hp A).apply_eq_iff_eq
    (x := φ • ConnectedComponents.mk e) (y := ConnectedComponents.mk e)
  rw [connectedComponentsPreimageEquivZerothHomotopy_smul,
    connectedComponentsPreimageEquivZerothHomotopy_mk] at heq
  exact heq.symm

/-- **Orbit-stabilizer cardinality formula for preimage path components.** For any regular
covering map `p : E → B` and path-connected subset `A : Set B`, the number of path components of
`p ⁻¹' A` equals the index in `deck p` of the stabilizer of any component `c₀`. -/
theorem IsRegular.natCard_zerothHomotopy_eq_index_stabilizer (hp : IsCoveringMap p)
    (hreg : IsRegular p) {A : Set B} [PathConnectedSpace A] (c₀ : ZerothHomotopy (p ⁻¹' A)) :
    Nat.card (ZerothHomotopy (p ⁻¹' A)) = (MulAction.stabilizer (deck p) c₀).index := by
  have := hreg.zerothHomotopy_preimage_isPretransitive hp A
  exact (MulAction.index_stabilizer_of_transitive (deck p) c₀).symm

/-- **Index formula for preimage path components.** For a regular covering map `p : E → B` with
simply connected total space `E` and path-connected `A : Set B` with `a₀ : A`, the number of path
components of `p ⁻¹' A` equals the index of `range (π₁(A, a₀) → π₁(B, a₀.1))` in `π₁(B, a₀.1)`. -/
theorem IsRegular.natCard_zerothHomotopy_eq_index [SimplyConnectedSpace E]
    (hreg : IsRegular p) (hp : IsCoveringMap p) {A : Set B} [PathConnectedSpace A] (a₀ : A) :
    Nat.card (ZerothHomotopy (p ⁻¹' A)) =
      (FundamentalGroup.map (ContinuousMap.subtypeVal A) a₀).range.index := by
  obtain ⟨e₀⟩ := hreg.nonempty_fiber a₀.1
  let eA : p ⁻¹' A := ⟨e₀.1, by rw [mem_preimage, e₀.2]; exact a₀.2⟩
  rw [hreg.natCard_zerothHomotopy_eq_index_stabilizer hp (ZerothHomotopy.mk eA)]
  let fA : FundamentalGroup A a₀ →* FundamentalGroup B a₀.1 :=
    FundamentalGroup.map (ContinuousMap.subtypeVal A) a₀
  let eOp : FundamentalGroup B a₀.1 ≃* (deck p)ᵐᵒᵖ := hreg.fundamentalGroupEquiv hp e₀
  let K : Subgroup (deck p)ᵐᵒᵖ :=
    Subgroup.map (eOp : FundamentalGroup B a₀.1 →* (deck p)ᵐᵒᵖ) fA.range
  have hK_idx : K.index = fA.range.index := Subgroup.index_map_equiv fA.range eOp
  change (MulAction.stabilizer (deck p) (ZerothHomotopy.mk eA)).index = fA.range.index
  rw [← hK_idx]
  -- Left cosets of `stabilizer (deck p) (mk eA)` correspond to left cosets of `K` via
  -- `φ ↦ (op φ)⁻¹`.
  let S : Subgroup (deck p) := MulAction.stabilizer (deck p) (ZerothHomotopy.mk eA)
  have hmem (φ : deck p) : φ ∈ S ↔ MulOpposite.op φ ∈ K := by
    change φ ∈ MulAction.stabilizer (deck p) (ZerothHomotopy.mk eA) ↔
      MulOpposite.op φ ∈ Subgroup.map (eOp : FundamentalGroup B a₀.1 →* (deck p)ᵐᵒᵖ) fA.range
    rw [hreg.mem_stabilizer_zerothHomotopy_iff hp a₀ e₀ φ, Subgroup.mem_map]
    constructor
    · rintro ⟨γ, hγ⟩
      refine ⟨fA γ, ⟨γ, rfl⟩, MulOpposite.unop_injective hγ⟩
    · rintro ⟨_, ⟨γ, rfl⟩, hγ⟩
      exact ⟨γ, congrArg MulOpposite.unop hγ⟩
  have hequiv : (deck p ⧸ S) ≃ ((deck p)ᵐᵒᵖ ⧸ K) :=
    Quotient.congr (MulOpposite.opEquiv.trans (Equiv.inv (deck p)ᵐᵒᵖ)) fun φ ψ ↦ by
      change QuotientGroup.leftRel S φ ψ ↔
        QuotientGroup.leftRel K (MulOpposite.op φ)⁻¹ (MulOpposite.op ψ)⁻¹
      rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, inv_inv, hmem,
        ← MulOpposite.op_inv, ← MulOpposite.op_mul]
      have hinv : MulOpposite.op (ψ⁻¹ * φ) = (MulOpposite.op (φ⁻¹ * ψ))⁻¹ := by
        rw [← MulOpposite.op_inv, mul_inv_rev, inv_inv]
      rw [hinv]
      exact K.inv_mem_iff.symm
  exact Nat.card_congr hequiv

/-- **Orbit-stabilizer cardinality formula for preimage connected components.** For any regular
covering map `p : E → B` and path-connected `A : Set B`, the number of connected components of
`p ⁻¹' A` equals the index of the stabilizer of any connected component `c₀`. -/
theorem IsRegular.natCard_connectedComponents_eq_index_stabilizer (hp : IsCoveringMap p)
    (hreg : IsRegular p) {A : Set B} [PathConnectedSpace A] (c₀ : ConnectedComponents (p ⁻¹' A)) :
    Nat.card (ConnectedComponents (p ⁻¹' A)) = (MulAction.stabilizer (deck p) c₀).index := by
  have := hreg.connectedComponents_preimage_isPretransitive hp A
  exact (MulAction.index_stabilizer_of_transitive (deck p) c₀).symm

/-- **Index formula for preimage connected components.** For a regular covering map `p : E → B`
with simply connected total space `E` and path-connected, locally path-connected `A : Set B` with
`a₀ : A`, the number of connected components of `p ⁻¹' A` equals the index of
`range (π₁(A, a₀) → π₁(B, a₀.1))` in `π₁(B, a₀.1)`. -/
theorem IsRegular.natCard_connectedComponents_eq_index [SimplyConnectedSpace E]
    (hreg : IsRegular p) (hp : IsCoveringMap p) {A : Set B} [PathConnectedSpace A]
    [LocallyPathConnectedSpace A] (a₀ : A) :
    Nat.card (ConnectedComponents (p ⁻¹' A)) =
      (FundamentalGroup.map (ContinuousMap.subtypeVal A) a₀).range.index := by
  rw [Nat.card_congr (connectedComponentsPreimageEquivZerothHomotopy hp A),
    hreg.natCard_zerothHomotopy_eq_index hp a₀]

end Stabilizer

/-! ### Part 5: Abelian / Hurewicz Specialization -/

section Hurewicz

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}

/-- For a group homomorphism `f : G →* H` into a commutative group `H`, the range of
`Abelianization.map f` has the same index in `Abelianization H` as `f.range` has in `H`. -/
private lemma index_range_abelianizationMap_eq_of_comm {G H : Type*} [Group G] [Group H]
    (hH : ∀ x y : H, x * y = y * x) (f : G →* H) :
    (Group.Abelianization.map f).range.index = f.range.index := by
  let _ : CommGroup H := { ‹Group H› with mul_comm := hH }
  have hrange :
      (Group.Abelianization.map f).range =
        Subgroup.map (Group.Abelianization.equivOfComm (H :=
          H) : H →* Group.Abelianization H) f.range := by
    ext y
    simp only [MonoidHom.mem_range, Subgroup.mem_map]
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨g, rfl⟩ : ∃ g : G, Group.Abelianization.of g = a := QuotientGroup.mk'_surjective _ a
      exact ⟨f g, ⟨g, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨Group.Abelianization.of g, rfl⟩
  rw [hrange]
  exact Subgroup.index_map_equiv f.range Group.Abelianization.equivOfComm

/-- **Hurewicz specialization for path components.** Let `p : E → B` be a regular covering map with
simply connected total space `E`, commutative deck group `deck p`, and path-connected `B` and
`A : Set B`. Then `Nat.card (ZerothHomotopy (p ⁻¹' A))` equals the index of the image of
`H₁(A; ℤ) → H₁(B; ℤ)` inside `H₁(B; ℤ)`. -/
theorem IsRegular.natCard_zerothHomotopy_eq_index_singularHomologyMap [SimplyConnectedSpace E]
    [PathConnectedSpace B] (hreg : IsRegular p) (hp : IsCoveringMap p)
    (hcomm : ∀ a b : deck p, a * b = b * a) (A : Set B) [PathConnectedSpace A] :
    Nat.card (ZerothHomotopy (p ⁻¹' A)) =
      (ContinuousMap.singularHomologyMap ℤ 1
        (ContinuousMap.subtypeVal A)).toAddMonoidHom.range.index := by
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  obtain ⟨e₀⟩ := hreg.nonempty_fiber a₀.1
  rw [hreg.natCard_zerothHomotopy_eq_index hp a₀]
  have hπcomm : ∀ x y : FundamentalGroup B a₀.1, x * y = y * x := by
    intro x y
    apply (hreg.fundamentalGroupDeckEquiv hp e₀ hcomm).injective
    rw [map_mul, map_mul, hcomm]
  let fA : FundamentalGroup A a₀ →* FundamentalGroup B a₀.1 :=
    FundamentalGroup.map (ContinuousMap.subtypeVal A) a₀
  change fA.range.index =
    (ContinuousMap.singularHomologyMap ℤ 1
      (ContinuousMap.subtypeVal A)).toAddMonoidHom.range.index
  rw [← index_range_abelianizationMap_eq_of_comm hπcomm fA]
  let eA := HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of A) a₀
  let eB := HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of B) a₀.1
  have hrange :
      (ContinuousMap.singularHomologyMap ℤ 1
        (ContinuousMap.subtypeVal A)).toAddMonoidHom.range =
        AddSubgroup.map (eB : _ →+ _) (Group.Abelianization.map fA).range.toAddSubgroup := by
    ext y
    simp only [AddMonoidHom.mem_range, AddSubgroup.mem_map]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨a, rfl⟩ := eA.surjective x
      refine ⟨Additive.ofMul (Group.Abelianization.map fA a.toMul), ⟨a.toMul, rfl⟩, ?_⟩
      exact (HurewiczOne.homologyMap_hurewiczHomologyAddEquiv
        (f := TopCat.ofHom (ContinuousMap.subtypeVal A)) a).symm
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨a, ha⟩ := hb
      refine ⟨eA (Additive.ofMul a), ?_⟩
      have hnat := HurewiczOne.homologyMap_hurewiczHomologyAddEquiv
        (f := TopCat.ofHom (ContinuousMap.subtypeVal A)) (Additive.ofMul a)
      have hb' : Additive.ofMul (Group.Abelianization.map fA a) = b := congrArg Additive.ofMul ha
      exact hnat.trans (congrArg eB hb')
  rw [hrange, AddSubgroup.index_map_equiv _ eB, Subgroup.index_toAddSubgroup]

/-- **Hurewicz specialization for connected components.** Under `[LocallyPathConnectedSpace A]`,
`Nat.card (ConnectedComponents (p ⁻¹' A))` equals the index of the image of `H₁(A; ℤ) → H₁(B; ℤ)`
inside `H₁(B; ℤ)`. -/
theorem IsRegular.natCard_connectedComponents_eq_index_singularHomologyMap [SimplyConnectedSpace E]
    [PathConnectedSpace B] (hreg : IsRegular p) (hp : IsCoveringMap p)
    (hcomm : ∀ a b : deck p, a * b = b * a) (A : Set B) [PathConnectedSpace A]
    [LocallyPathConnectedSpace A] :
    Nat.card (ConnectedComponents (p ⁻¹' A)) =
      (ContinuousMap.singularHomologyMap ℤ 1
        (ContinuousMap.subtypeVal A)).toAddMonoidHom.range.index := by
  rw [Nat.card_congr (connectedComponentsPreimageEquivZerothHomotopy hp A),
    hreg.natCard_zerothHomotopy_eq_index_singularHomologyMap hp hcomm A]

end Hurewicz

end Deck

end TauCeti

/-! ### Part 6: `ZMod` Subgroup Index Uniqueness and Witnesses -/

namespace ZMod

/-- In `ZMod m`, two additive subgroups are equal if and only if they have the same index. -/
theorem addSubgroup_eq_iff_index_eq {m : ℕ} {H K : AddSubgroup (ZMod m)} :
    H = K ↔ H.index = K.index :=
  IsAddCyclic.addSubgroup_eq_iff_index_eq

end ZMod

/-! ### Part 7: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete nontrivial covering witness: for the universal covering map `ℝ → AddCircle (1 : ℝ)`
and `A = Set.univ`, the preimage `ℝ` is path-connected and `Nat.card (ZerothHomotopy _) = 1`,
matching the index `1` of the identity map on `π₁(AddCircle 1, 0)`. -/
theorem TauCeti.Deck.addCircle_preimage_univ_natCard_eq_one :
    Nat.card (ZerothHomotopy (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' Set.univ)) = 1 := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hp : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.isCoveringMap_coe 1
  have hreg : TauCeti.Deck.IsRegular ((↑) : ℝ → AddCircle (1 : ℝ)) :=
    TauCeti.Deck.isRegular_addCircleCoe
  have : PathConnectedSpace (Set.univ : Set (AddCircle (1 : ℝ))) :=
    isPathConnected_iff_pathConnectedSpace.mp isPathConnected_univ
  let a₀ : (Set.univ : Set (AddCircle (1 : ℝ))) := ⟨0, Set.mem_univ _⟩
  rw [hreg.natCard_zerothHomotopy_eq_index hp a₀]
  have hsurj : Function.Surjective
      (FundamentalGroup.map (ContinuousMap.subtypeVal (Set.univ : Set (AddCircle (1 : ℝ))))
        a₀) := by
    let g : C(AddCircle (1 : ℝ), (Set.univ : Set (AddCircle (1 : ℝ)))) :=
      ⟨fun x ↦ ⟨x, Set.mem_univ _⟩, continuous_id.subtype_mk _⟩
    intro γ
    refine ⟨FundamentalGroup.map g (0 : AddCircle (1 : ℝ)) γ, ?_⟩
    have hcomp := DFunLike.congr_fun
      (FundamentalGroup.map_comp
        (ContinuousMap.subtypeVal (Set.univ : Set (AddCircle (1 : ℝ)))) g (0 : AddCircle (1 : ℝ)))
      γ
    have hid :
        FundamentalGroup.map
            ((ContinuousMap.subtypeVal (Set.univ : Set (AddCircle (1 : ℝ)))).comp g)
            (0 : AddCircle (1 : ℝ)) γ = γ :=
      DFunLike.congr_fun (FundamentalGroup.map_id (0 : AddCircle (1 : ℝ))) γ
    exact hcomp.symm.trans hid
  rw [MonoidHom.range_eq_top.mpr hsurj, Subgroup.index_top]

/-- Explicit finite cyclic witness on `ZMod 6`: any additive subgroup of `ZMod 6` of index `2`
equals `AddSubgroup.zmultiples (2 : ZMod 6)`. -/
theorem ZMod.addSubgroup_zmultiples_two_eq_of_index_two_mod_six (H : AddSubgroup (ZMod 6))
    (hH : H.index = 2) : H = AddSubgroup.zmultiples (2 : ZMod 6) := by
  rw [ZMod.addSubgroup_eq_iff_index_eq, hH]
  have hgen : AddSubgroup.zmultiples (1 : ZMod 6) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    refine ⟨(x.val : ℤ), ?_⟩
    simp
  have h2 : (2 : ZMod 6) = (2 : ℤ) • (1 : ZMod 6) := by simp
  rw [h2, AddSubgroup.index_zmultiples_zsmul hgen]
  have hord : addOrderOf (1 : ZMod 6) = 6 := by
    rw [addOrderOf_eq_card_of_zmultiples_eq_top hgen, Nat.card_zmod]
  rw [hord]
  decide

/-- Sharpness counterexample: subgroup index uniqueness fails in the non-cyclic finite abelian
group `ZMod 2 × ZMod 2`, which has two distinct subgroups of index `2`. -/
theorem ZMod.exists_ne_addSubgroup_index_eq_prod_zmod_two :
    ∃ H K : AddSubgroup (ZMod 2 × ZMod 2), H ≠ K ∧ H.index = 2 ∧ K.index = 2 := by
  let H : AddSubgroup (ZMod 2 × ZMod 2) := (AddMonoidHom.fst (ZMod 2) (ZMod 2)).ker
  let K : AddSubgroup (ZMod 2 × ZMod 2) := (AddMonoidHom.snd (ZMod 2) (ZMod 2)).ker
  refine ⟨H, K, ?_, ?_, ?_⟩
  · intro hHK
    have hmem : ((0 : ZMod 2), (1 : ZMod 2)) ∈ H := rfl
    rw [hHK] at hmem
    exact one_ne_zero hmem
  · rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr Prod.fst_surjective,
      AddSubgroup.card_top, Nat.card_zmod]
  · rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr Prod.snd_surjective,
      AddSubgroup.card_top, Nat.card_zmod]

end Witnesses
