module

public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
public import TauCeti.Topology.FiberBundle.Associated.Map
public import PaperLib.Topology.FiberBundle.PrincipalEquiv.Basic
public import PaperLib.Topology.FiberBundle.PrincipalEquiv.GaugeGroup

/-!
# Extension of Structure Group and Balanced Associativity for Principal and Associated Bundles

Changing the structure group of a topological principal bundle along a continuous group homomorphism
`φ : H →ₜ* G` unifies frame extensions, subgroup inclusions, and functorial associated-bundle
constructions without requiring manifold smoothness, Lie-group differentiability, or separation
hypotheses. Given a principal `H`-bundle `P → B`, extending along `φ` produces a canonical principal
`G`-bundle `ExtendStructureGroup φ P` (`P ×_φ G`) equipped with a universal `φ`-equivariant map
`etaExtension`, functorial identity and composition isomorphisms, and balanced associativity
`(P ×_φ G) ×_G F ≃ₜ P ×_φ F` for associated fiber bundles.

## Main declarations

* `Bundle.PrincipalBundle.ExtensionFiber`, `Bundle.PrincipalBundle.ExtendStructureGroup`,
  `Bundle.PrincipalBundle.etaExtension`, `Bundle.PrincipalBundle.equivExtendOfEquivariant`,
  `Bundle.PrincipalBundle.extendEquivUniversal`: the `H`-`G`-bimodule fiber of a continuous
  homomorphism `φ : H →ₜ* G`, the extended principal `G`-bundle `P ×_φ G`, its canonical
  `φ`-equivariant morphism `P → P ×_φ G`, and the universal bijection with continuous
  `φ`-equivariant fiber families into any principal `G`-bundle `Q`.
* `Bundle.PrincipalBundle.extendIdEquiv`, `Bundle.PrincipalBundle.extendHomMap`,
  `Bundle.PrincipalBundle.extendCompEquiv`: principal-bundle isomorphisms
  `P ×_{id_H} H ≃ P` and `(P ×_φ G) ×_ψ K ≃ P ×_{ψ ∘ φ} K` over `B`.
* `Bundle.AssociatedBundle.PullbackAction`, `Bundle.AssociatedBundle.balancedAssocEquiv`,
  `Bundle.AssociatedBundle.balancedAssocHomeomorph`: pulled-back continuous left `H`-action along
  `φ : H →ₜ* G` and balanced associativity homeomorphism `(P ×_φ G) ×_G F ≃ₜ P ×_φ F` over `B`.
-/

public section

noncomputable section

open Bundle Filter MulOpposite Set Topology
open TauCeti (PrincipalBundle AssociatedBundle)
open TauCeti.PrincipalBundle (Equiv division smul_division)

namespace Bundle.PrincipalBundle

open TauCeti

/-! ### Extension fiber and extended principal bundle -/

/-- Type synonym of `G` carrying the left `H`-action `h • g = φ h * g` induced by a continuous
monoid homomorphism `φ : H →ₜ* G` and the commuting right `G`-action `op g₂ • g₁ = g₁ * g₂`. -/
def ExtensionFiber {H G : Type*} [Monoid H] [Monoid G] [TopologicalSpace H] [TopologicalSpace G]
    (_φ : H →ₜ* G) : Type _ := G

namespace ExtensionFiber

section Monoid

variable {H G : Type*} [Monoid H] [Monoid G] [TopologicalSpace H] [TopologicalSpace G]
  {φ : H →ₜ* G}

/-- Monoid structure on `ExtensionFiber φ` inherited from `G`. -/
instance instMonoid : Monoid (ExtensionFiber φ) := inferInstanceAs (Monoid G)

/-- Topological space structure on `ExtensionFiber φ` inherited from `G`. -/
instance instTopologicalSpace : TopologicalSpace (ExtensionFiber φ) :=
  inferInstanceAs (TopologicalSpace G)

/-- Jointly continuous multiplication on `ExtensionFiber φ` inherited from `G`. -/
instance instContinuousMul [ContinuousMul G] : ContinuousMul (ExtensionFiber φ) :=
  inferInstanceAs (ContinuousMul G)

/-- Multiplicative isomorphism unwrapping `ExtensionFiber φ` to `G`. -/
def ofExtensionFiber : ExtensionFiber φ ≃* G where
  toFun := id
  invFun := id
  map_mul' _ _ := rfl

/-- Multiplicative isomorphism wrapping `G` into `ExtensionFiber φ`. -/
def toExtensionFiber : G ≃* ExtensionFiber φ := ofExtensionFiber.symm

/-- Topological homeomorphism unwrapping `ExtensionFiber φ` to `G`. -/
def homeomorph : ExtensionFiber φ ≃ₜ G where
  toFun := id
  invFun := id
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

/-- Round-trip identity `toExtensionFiber (ofExtensionFiber x) = x`. -/
@[simp, grind =]
theorem toExtensionFiber_ofExtensionFiber (x : ExtensionFiber φ) :
    toExtensionFiber (ofExtensionFiber x) = x := (rfl)

/-- Round-trip identity `ofExtensionFiber (toExtensionFiber g) = g`. -/
@[simp, grind =]
theorem ofExtensionFiber_toExtensionFiber (g : G) :
    ofExtensionFiber (toExtensionFiber (φ := φ) g) = g := (rfl)

/-- Forward evaluation formula for `ExtensionFiber.homeomorph`. -/
@[simp, grind =]
theorem homeomorph_apply (x : ExtensionFiber φ) :
    homeomorph x = ofExtensionFiber x := (rfl)

/-- Inverse evaluation formula for `ExtensionFiber.homeomorph`. -/
@[simp, grind =]
theorem homeomorph_symm_apply (g : G) :
    (homeomorph (φ := φ)).symm g = toExtensionFiber g := (rfl)

/-- Left `H`-action `h • g = φ h * g` on `ExtensionFiber φ`. -/
instance instMulActionLeft : MulAction H (ExtensionFiber φ) where
  smul h g := toExtensionFiber (φ h * ofExtensionFiber g)
  one_smul g := by
    change toExtensionFiber (φ 1 * ofExtensionFiber g) = g
    simp
  mul_smul h₁ h₂ g := by
    change toExtensionFiber (φ (h₁ * h₂) * ofExtensionFiber g) =
      toExtensionFiber (φ h₁ * (φ h₂ * ofExtensionFiber g))
    rw [map_mul φ, mul_assoc]

/-- Unwrapping the left `H`-action on `ExtensionFiber φ`. -/
@[simp, grind =]
theorem ofExtensionFiber_smul (h : H) (g : ExtensionFiber φ) :
    ofExtensionFiber (h • g) = φ h * ofExtensionFiber g := (rfl)

/-- Left `H`-action on a wrapped element `toExtensionFiber g`. -/
@[simp, grind =]
theorem smul_toExtensionFiber (h : H) (g : G) :
    h • toExtensionFiber (φ := φ) g = toExtensionFiber (φ h * g) := (rfl)

/-- When `G` has continuous multiplication, the left `H`-action on `ExtensionFiber φ` is jointly
continuous. -/
instance instContinuousSMulLeft [ContinuousMul G] : ContinuousSMul H (ExtensionFiber φ) where
  continuous_smul :=
    (homeomorph.symm.continuous.comp
      ((φ.continuous.comp continuous_fst).mul (homeomorph.continuous.comp continuous_snd))).congr
      fun _ ↦ rfl

/-- Right `G`-action `op g₂ • g₁ = g₁ * g₂` on `ExtensionFiber φ`. -/
instance instMulActionRight : MulAction Gᵐᵒᵖ (ExtensionFiber φ) where
  smul g₂ g₁ := toExtensionFiber (ofExtensionFiber g₁ * unop g₂)
  one_smul g := by
    change toExtensionFiber (ofExtensionFiber g * 1) = g
    simp
  mul_smul g₁ g₂ g := by
    change toExtensionFiber (ofExtensionFiber g * unop (g₁ * g₂)) =
      toExtensionFiber (ofExtensionFiber g * unop g₂ * unop g₁)
    rw [unop_mul, mul_assoc]

/-- Unwrapping the right `G`-action on `ExtensionFiber φ`. -/
@[simp, grind =]
theorem ofExtensionFiber_op_smul (g₂ : G) (g₁ : ExtensionFiber φ) :
    ofExtensionFiber (op g₂ • g₁) = ofExtensionFiber g₁ * g₂ := (rfl)

/-- Right `G`-action on a wrapped element `toExtensionFiber g₁`. -/
@[simp, grind =]
theorem op_smul_toExtensionFiber (g₂ g₁ : G) :
    op g₂ • toExtensionFiber (φ := φ) g₁ = toExtensionFiber (g₁ * g₂) := (rfl)

/-- Left multiplication through `φ` commutes with right multiplication by `G` on
`ExtensionFiber φ`. -/
instance instSMulCommClass : SMulCommClass H Gᵐᵒᵖ (ExtensionFiber φ) where
  smul_comm h g₂ g₁ := by
    induction g₂ using MulOpposite.rec' with
    | h g₂ =>
      apply ofExtensionFiber.injective
      simp [mul_assoc]

variable (φ) in
/-- Right multiplication by `g₂ : G` as an `H`-equivariant self-map of `ExtensionFiber φ`. -/
def mulRightHom (g₂ : G) : ExtensionFiber φ →[H] ExtensionFiber φ where
  toFun g₁ := op g₂ • g₁
  map_smul' h g₁ := (smul_comm h (op g₂) g₁).symm

/-- Evaluation of `ExtensionFiber.mulRightHom` as right multiplication by `g₂`. -/
@[simp, grind =]
theorem mulRightHom_apply (g₂ : G) (g₁ : ExtensionFiber φ) :
    mulRightHom φ g₂ g₁ = op g₂ • g₁ := (rfl)

end Monoid

section Group

variable {H G : Type*} [Monoid H] [Group G] [TopologicalSpace H] [TopologicalSpace G]
  {φ : H →ₜ* G}

/-- Group structure on `ExtensionFiber φ` inherited from `G`. -/
instance instGroup : Group (ExtensionFiber φ) := inferInstanceAs (Group G)

/-- Topological group structure on `ExtensionFiber φ` inherited from `G`. -/
instance instIsTopologicalGroup [IsTopologicalGroup G] :
    IsTopologicalGroup (ExtensionFiber φ) := inferInstanceAs (IsTopologicalGroup G)

end Group

end ExtensionFiber

section ExtendStructureGroup

variable {B H G : Type*} [TopologicalSpace B]
  [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G] [ContinuousMul G]
  (φ : H →ₜ* G) (P : B → Type*)
  [TopologicalSpace (TotalSpace H P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle H P] [∀ b, MulAction Hᵐᵒᵖ (P b)] [PrincipalBundle H P]

/-- The extended principal `G`-bundle `P ×_φ G` over `B` associated with a principal `H`-bundle `P`
and a continuous group homomorphism `φ : H →ₜ* G`. -/
abbrev ExtendStructureGroup : B → Type _ :=
  AssociatedBundle H P (ExtensionFiber φ)

/-- Canonical equivalence of total spaces reindexing the model fiber of `ExtendStructureGroup φ P`
from `ExtensionFiber φ` to `G`. -/
def extendTotalEquiv :
    TotalSpace G (ExtendStructureGroup φ P) ≃
      TotalSpace (ExtensionFiber φ) (AssociatedBundle H P (ExtensionFiber φ)) where
  toFun x := ⟨x.proj, x.2⟩
  invFun y := ⟨y.proj, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `extendTotalEquiv` on a point of `TotalSpace G (ExtendStructureGroup φ P)`. -/
@[simp, grind =]
theorem extendTotalEquiv_apply (x : TotalSpace G (ExtendStructureGroup φ P)) :
    extendTotalEquiv φ P x = ⟨x.proj, x.2⟩ := (rfl)

/-- Inverse evaluation formula for `extendTotalEquiv`. -/
@[simp, grind =]
theorem extendTotalEquiv_symm_apply
    (y : TotalSpace (ExtensionFiber φ) (AssociatedBundle H P (ExtensionFiber φ))) :
    (extendTotalEquiv φ P).symm y = ⟨y.proj, y.2⟩ := (rfl)

/-- Total-space topology on `TotalSpace G (ExtendStructureGroup φ P)` induced from the associated
bundle `AssociatedBundle H P (ExtensionFiber φ)`. -/
instance instTopologicalSpaceExtendStructureGroupTotalSpace :
    TopologicalSpace (TotalSpace G (ExtendStructureGroup φ P)) :=
  TopologicalSpace.induced (extendTotalEquiv φ P) inferInstance

/-- Canonical homeomorphism of total spaces between `ExtendStructureGroup φ P` (with model fiber
`G`) and `AssociatedBundle H P (ExtensionFiber φ)`. -/
def extendTotalHomeomorph :
    TotalSpace G (ExtendStructureGroup φ P) ≃ₜ
      TotalSpace (ExtensionFiber φ) (AssociatedBundle H P (ExtensionFiber φ)) :=
  (extendTotalEquiv φ P).toHomeomorphOfIsInducing ⟨rfl⟩

/-- Forward evaluation formula for `extendTotalHomeomorph`. -/
@[simp, grind =]
theorem extendTotalHomeomorph_apply (x : TotalSpace G (ExtendStructureGroup φ P)) :
    extendTotalHomeomorph φ P x = ⟨x.proj, x.2⟩ := (rfl)

/-- Inverse evaluation formula for `extendTotalHomeomorph`. -/
@[simp, grind =]
theorem extendTotalHomeomorph_symm_apply
    (y : TotalSpace (ExtensionFiber φ) (AssociatedBundle H P (ExtensionFiber φ))) :
    (extendTotalHomeomorph φ P).symm y = ⟨y.proj, y.2⟩ := (rfl)

/-- Preferred local trivialization of `ExtendStructureGroup φ P` at `b₀ : B`, transported from
`AssociatedBundle H P (ExtensionFiber φ)` along `ExtensionFiber.homeomorph`. -/
def extendTriv (b₀ : B) : Trivialization G (π G (ExtendStructureGroup φ P)) :=
  ((trivializationAt (ExtensionFiber φ) (AssociatedBundle H P (ExtensionFiber φ)) b₀).compHomeomorph
    (extendTotalHomeomorph φ P)).transFiberHomeomorph ExtensionFiber.homeomorph

/-- The base set of `extendTriv φ P b₀` agrees with that of `trivializationAt H P b₀`. -/
@[simp, grind =]
theorem extendTriv_baseSet (b₀ : B) :
    (extendTriv φ P b₀).baseSet = (trivializationAt H P b₀).baseSet := by
  change (trivializationAt (ExtensionFiber φ)
    (AssociatedBundle H P (ExtensionFiber φ)) b₀).baseSet = (trivializationAt H P b₀).baseSet
  exact AssociatedBundle.baseSet_trivializationAt b₀

/-- Fiber-bundle structure with model fiber `G` on `ExtendStructureGroup φ P`. -/
instance instFiberBundleExtendStructureGroup :
    FiberBundle G (ExtendStructureGroup φ P) where
  totalSpaceMk_isInducing' b := by
    have h := FiberBundle.totalSpaceMk_isInducing (ExtensionFiber φ)
      (AssociatedBundle H P (ExtensionFiber φ)) b
    exact (extendTotalHomeomorph φ P).isInducing.of_comp_iff.mp h
  trivializationAtlas' := Set.range (extendTriv φ P)
  trivializationAt' := extendTriv φ P
  mem_baseSet_trivializationAt' b := by
    rw [extendTriv_baseSet]
    exact mem_baseSet_trivializationAt H P b
  trivialization_mem_atlas' b := ⟨b, rfl⟩

/-- Fiberwise right `G`-action `[p, g₁] • g₂ = [p, g₁ * g₂]` on `ExtendStructureGroup φ P`. -/
instance instMulActionExtendStructureGroup (b : B) :
    MulAction Gᵐᵒᵖ (ExtendStructureGroup φ P b) where
  smul g₂ z := AssociatedBundle.map (ExtensionFiber.mulRightHom φ (unop g₂)) z
  one_smul z := by
    have h1 : ExtensionFiber.mulRightHom φ 1 = MulActionHom.id H := by
      ext x; exact one_smul Gᵐᵒᵖ x
    change AssociatedBundle.map (ExtensionFiber.mulRightHom φ 1) z = z
    rw [h1, AssociatedBundle.map_id]
  mul_smul g₁ g₂ z := by
    have hmul : ExtensionFiber.mulRightHom φ (unop (g₁ * g₂)) =
        (ExtensionFiber.mulRightHom φ (unop g₁)).comp
          (ExtensionFiber.mulRightHom φ (unop g₂)) := by
      ext x; exact mul_smul g₁ g₂ x
    change AssociatedBundle.map (ExtensionFiber.mulRightHom φ (unop (g₁ * g₂))) z =
      AssociatedBundle.map (ExtensionFiber.mulRightHom φ (unop g₁))
        (AssociatedBundle.map (ExtensionFiber.mulRightHom φ (unop g₂)) z)
    rw [hmul, AssociatedBundle.map_comp]

variable {φ P} in
/-- Class constructor `[p, g]` in `ExtendStructureGroup φ P b` for `p : P b` and `g : G`. -/
def extendMk {b : B} (p : P b) (g : G) : ExtendStructureGroup φ P b :=
  AssociatedBundle.mk H p (ExtensionFiber.toExtensionFiber (φ := φ) g)

variable {φ P} in
/-- Definitional unfolding of `extendMk`. -/
theorem extendMk_def {b : B} (p : P b) (g : G) :
    extendMk (φ := φ) p g =
      AssociatedBundle.mk H p (ExtensionFiber.toExtensionFiber (φ := φ) g) := (rfl)

variable {φ P} in
/-- Balancing relation `[p • h, g] = [p, φ h * g]` in `ExtendStructureGroup φ P`. -/
@[simp, grind =]
theorem extendMk_op_smul_left {b : B} (p : P b) (h : H) (g : G) :
    extendMk (φ := φ) (op h • p) g = extendMk (φ := φ) p (φ h * g) := by
  rw [extendMk_def, extendMk_def, AssociatedBundle.mk_smul, ExtensionFiber.smul_toExtensionFiber]

variable {φ P} in
/-- Right `G`-action formula `op g₂ • [p, g₁] = [p, g₁ * g₂]` on `extendMk`. -/
@[simp, grind =]
theorem op_smul_extendMk {b : B} (p : P b) (g₁ g₂ : G) :
    op g₂ • extendMk (φ := φ) p g₁ = extendMk (φ := φ) p (g₁ * g₂) := by
  change AssociatedBundle.map (ExtensionFiber.mulRightHom φ g₂)
    (AssociatedBundle.mk H p (ExtensionFiber.toExtensionFiber g₁)) =
    AssociatedBundle.mk H p (ExtensionFiber.toExtensionFiber (g₁ * g₂))
  rw [AssociatedBundle.map_mk, ExtensionFiber.mulRightHom_apply,
    ExtensionFiber.op_smul_toExtensionFiber]

variable {φ P} in
/-- Every element of `ExtendStructureGroup φ P b` has the form `extendMk p g`. -/
theorem exists_extendMk {b : B} (z : ExtendStructureGroup φ P b) :
    ∃ (p : P b) (g : G), extendMk (φ := φ) p g = z := by
  obtain ⟨p, v, rfl⟩ := AssociatedBundle.exists_mk (G := H) (P := P) (F := ExtensionFiber φ) z
  exact ⟨p, ExtensionFiber.ofExtensionFiber v, by simp [extendMk_def]⟩

/-- Principal `G`-bundle structure on `ExtendStructureGroup φ P`. -/
instance instPrincipalBundleExtendStructureGroup :
    PrincipalBundle G (ExtendStructureGroup φ P) where
  isEquivariant_trivialization' e he := by
    rcases he with ⟨⟨b₀, rfl⟩⟩
    refine ⟨fun b hb z g ↦ ?_⟩
    obtain ⟨p, g₁, rfl⟩ := exists_extendMk (φ := φ) (P := P) z
    have hb' : b ∈ (trivializationAt H P b₀).baseSet := by
      rwa [← extendTriv_baseSet (φ := φ) (P := P) b₀]
    rw [op_smul_extendMk]
    change ExtensionFiber.homeomorph
        ((trivializationAt (ExtensionFiber φ) (AssociatedBundle H P (ExtensionFiber φ)) b₀
          ⟨b, AssociatedBundle.mk H p (ExtensionFiber.toExtensionFiber (g₁ * g))⟩).2) =
      ExtensionFiber.homeomorph
        ((trivializationAt (ExtensionFiber φ) (AssociatedBundle H P (ExtensionFiber φ)) b₀
          ⟨b, AssociatedBundle.mk H p (ExtensionFiber.toExtensionFiber g₁)⟩).2) * g
    rw [AssociatedBundle.trivializationAt_mk_snd hb',
      AssociatedBundle.trivializationAt_mk_snd hb']
    simp [mul_assoc]

variable {P} in
/-- Canonical `φ`-equivariant fiber family `etaExtension φ b : P b → ExtendStructureGroup φ P b`
sending `p` to `[p, 1]`. -/
def etaExtension (b : B) (p : P b) : ExtendStructureGroup φ P b :=
  extendMk (φ := φ) p 1

variable {φ P} in
/-- Definitional unfolding of `etaExtension`. -/
theorem etaExtension_def (b : B) (p : P b) :
    etaExtension φ b p = extendMk (φ := φ) p 1 := (rfl)

variable {φ P} in
/-- Right `G`-translation of `etaExtension φ b p` recovers `extendMk p g`. -/
@[simp, grind =]
theorem op_smul_etaExtension (b : B) (p : P b) (g : G) :
    op g • etaExtension φ b p = extendMk (φ := φ) p g := by
  rw [etaExtension_def, op_smul_extendMk, one_mul]

variable {φ P} in
/-- The canonical map `etaExtension` intertwines the right `H`-action on `P` with the right
`G`-action through `φ` on `ExtendStructureGroup φ P`. -/
@[simp, grind =]
theorem etaExtension_op_smul (b : B) (p : P b) (h : H) :
    etaExtension φ b (op h • p) = op (φ h) • etaExtension φ b p := by
  rw [etaExtension_def, extendMk_op_smul_left, mul_one, op_smul_etaExtension]

variable {φ P} in
/-- Continuity on total spaces of the canonical map `etaExtension` from `P` into
`ExtendStructureGroup φ P`. -/
theorem continuous_totalSpace_etaExtension :
    Continuous fun x : TotalSpace H P ↦
      (⟨x.proj, etaExtension φ x.proj x.2⟩ : TotalSpace G (ExtendStructureGroup φ P)) := by
  rw [(extendTotalHomeomorph φ P).isInducing.continuous_iff]
  exact Continuous.totalSpaceMk_associatedBundleMk (f := π H P)
    (p := fun x : TotalSpace H P ↦ x.2) continuous_id continuous_const

variable {φ P} in
/-- Open quotient map `(⟨b, p⟩, g) ↦ ⟨b, extendMk p g⟩` from `TotalSpace H P × G` onto
`TotalSpace G (ExtendStructureGroup φ P)`. -/
theorem isOpenQuotientMap_totalSpace_extendMk :
    IsOpenQuotientMap fun x : TotalSpace H P × G ↦
      (⟨x.1.proj, extendMk (φ := φ) x.1.2 x.2⟩ : TotalSpace G (ExtendStructureGroup φ P)) := by
  have h1 : IsOpenQuotientMap
      (Prod.map (id : TotalSpace H P → TotalSpace H P)
        (ExtensionFiber.homeomorph (φ := φ)).symm) :=
    IsOpenQuotientMap.id.prodMap (ExtensionFiber.homeomorph (φ := φ)).symm.isOpenQuotientMap
  have h2 := AssociatedBundle.isOpenQuotientMap_totalSpaceMk_mk H P (ExtensionFiber φ)
  have h3 := (extendTotalHomeomorph φ P).symm.isOpenQuotientMap
  exact h3.comp (h2.comp h1)

end ExtendStructureGroup

/-! ### Universal property, identity, and transitivity of extensions -/

section UniversalLift

variable {B H G : Type*} [TopologicalSpace B]
  [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G] [ContinuousMul G]
  (φ : H →ₜ* G)
  {P : B → Type*} [TopologicalSpace (TotalSpace H P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle H P] [∀ b, MulAction Hᵐᵒᵖ (P b)] [PrincipalBundle H P]
  {Q : B → Type*} [∀ b, MulAction Gᵐᵒᵖ (Q b)]

/-- Fiberwise map `ExtendStructureGroup φ P b → Q b` descended from a fiber family
`ψ : ∀ b, P b → Q b`, sending `[p, g]` to `op g • ψ b p` when `ψ` is `φ`-equivariant. -/
def extendLift (ψ : ∀ b, P b → Q b) (b : B) (z : ExtendStructureGroup φ P b) : Q b :=
  let p := (FiberBundle.homeomorphAt H P b).symm 1
  let e := _root_.Equiv.ofBijective
    (AssociatedBundle.mk H p : ExtensionFiber φ → ExtendStructureGroup φ P b)
    (AssociatedBundle.mk_bijective p)
  op (ExtensionFiber.ofExtensionFiber (e.symm z)) • ψ b p

/-- Definitional unfolding of `extendLift`. -/
theorem extendLift_def (ψ : ∀ b, P b → Q b) (b : B) (z : ExtendStructureGroup φ P b) :
    extendLift φ ψ b z =
      let p := (FiberBundle.homeomorphAt H P b).symm 1
      let e := _root_.Equiv.ofBijective
        (AssociatedBundle.mk H p : ExtensionFiber φ → ExtendStructureGroup φ P b)
        (AssociatedBundle.mk_bijective p)
      op (ExtensionFiber.ofExtensionFiber (e.symm z)) • ψ b p := (rfl)

/-- Evaluation of `extendLift φ ψ` on a quotient class `extendMk p g`. -/
theorem extendLift_extendMk (ψ : ∀ b, P b → Q b)
    (hψ : ∀ (b : B) (p : P b) (h : H), ψ b (op h • p) = op (φ h) • ψ b p)
    {b : B} (p : P b) (g : G) :
    extendLift φ ψ b (extendMk (φ := φ) p g) = op g • ψ b p := by
  let p₀ := (FiberBundle.homeomorphAt H P b).symm 1
  let e := _root_.Equiv.ofBijective
    (AssociatedBundle.mk H p₀ : ExtensionFiber φ → ExtendStructureGroup φ P b)
    (AssociatedBundle.mk_bijective p₀)
  have he : e.symm (extendMk (φ := φ) p g) =
      division H p₀ p • ExtensionFiber.toExtensionFiber g := by
    apply e.injective
    rw [e.apply_symm_apply, extendMk_def]
    exact (AssociatedBundle.mk_eq_mk_iff.mpr rfl).symm
  change op (ExtensionFiber.ofExtensionFiber (e.symm (extendMk (φ := φ) p g))) • ψ b p₀ =
    op g • ψ b p
  rw [he, ExtensionFiber.ofExtensionFiber_smul, ExtensionFiber.ofExtensionFiber_toExtensionFiber,
    op_mul, mul_smul, ← hψ, smul_division]

/-- `extendLift φ ψ` restricts along `etaExtension` to `ψ`. -/
theorem extendLift_etaExtension (ψ : ∀ b, P b → Q b)
    (hψ : ∀ (b : B) (p : P b) (h : H), ψ b (op h • p) = op (φ h) • ψ b p)
    (b : B) (p : P b) :
    extendLift φ ψ b (etaExtension φ b p) = ψ b p := by
  rw [etaExtension_def, extendLift_extendMk φ ψ hψ, op_one, one_smul]

/-- `extendLift φ ψ` is fiberwise right `G`-equivariant. -/
theorem extendLift_op_smul (ψ : ∀ b, P b → Q b)
    (hψ : ∀ (b : B) (p : P b) (h : H), ψ b (op h • p) = op (φ h) • ψ b p)
    (b : B) (z : ExtendStructureGroup φ P b) (g : G) :
    extendLift φ ψ b (op g • z) = op g • extendLift φ ψ b z := by
  obtain ⟨p, g₁, rfl⟩ := exists_extendMk (φ := φ) (P := P) z
  rw [op_smul_extendMk, extendLift_extendMk φ ψ hψ, extendLift_extendMk φ ψ hψ, op_mul, mul_smul]

end UniversalLift

section UniversalEquiv

variable {B H G : Type*} [TopologicalSpace B]
  [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (φ : H →ₜ* G)
  {P : B → Type*} [TopologicalSpace (TotalSpace H P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle H P] [∀ b, MulAction Hᵐᵒᵖ (P b)] [PrincipalBundle H P]
  {Q : B → Type*} [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]

/-- Continuity on total spaces of `extendLift φ ψ` whenever `ψ` is `φ`-equivariant and continuous on
total spaces. -/
theorem continuous_totalSpace_extendLift (ψ : ∀ b, P b → Q b)
    (hψ : ∀ (b : B) (p : P b) (h : H), ψ b (op h • p) = op (φ h) • ψ b p)
    (hcont : Continuous fun x : TotalSpace H P ↦ (⟨x.proj, ψ x.proj x.2⟩ : TotalSpace G Q)) :
    Continuous fun z : TotalSpace G (ExtendStructureGroup φ P) ↦
      (⟨z.proj, extendLift φ ψ z.proj z.2⟩ : TotalSpace G Q) := by
  rw [(isOpenQuotientMap_totalSpace_extendMk (φ := φ) (P := P)).isQuotientMap.continuous_iff]
  refine (Continuous.totalSpaceMk_smul (G := G) (P := Q)
    (f := fun x : TotalSpace H P × G ↦ x.1.proj)
    (p := fun x ↦ ψ x.1.proj x.1.2) (g := Prod.snd)
    (hcont.comp continuous_fst) continuous_snd).congr fun x ↦ ?_
  rcases x with ⟨⟨b, p⟩, g⟩
  exact congrArg (TotalSpace.mk b) (extendLift_extendMk φ ψ hψ p g).symm

/-- Principal `G`-bundle isomorphism `Equiv G (ExtendStructureGroup φ P) Q` induced by a continuous
`φ`-equivariant fiber family `ψ : ∀ b, P b → Q b`. -/
def equivExtendOfEquivariant (ψ : ∀ b, P b → Q b)
    (hψ : ∀ (b : B) (p : P b) (h : H), ψ b (op h • p) = op (φ h) • ψ b p)
    (hcont : Continuous fun x : TotalSpace H P ↦ (⟨x.proj, ψ x.proj x.2⟩ : TotalSpace G Q)) :
    Equiv G (ExtendStructureGroup φ P) Q :=
  TauCeti.PrincipalBundle.Equiv.ofEquivariant G (extendLift φ ψ) (extendLift_op_smul φ ψ hψ)
    (continuous_totalSpace_extendLift φ ψ hψ hcont)

/-- Definitional unfolding of `equivExtendOfEquivariant`. -/
theorem equivExtendOfEquivariant_def (ψ : ∀ b, P b → Q b)
    (hψ : ∀ (b : B) (p : P b) (h : H), ψ b (op h • p) = op (φ h) • ψ b p)
    (hcont : Continuous fun x : TotalSpace H P ↦ (⟨x.proj, ψ x.proj x.2⟩ : TotalSpace G Q)) :
    equivExtendOfEquivariant φ ψ hψ hcont =
      TauCeti.PrincipalBundle.Equiv.ofEquivariant G (extendLift φ ψ) (extendLift_op_smul φ ψ hψ)
        (continuous_totalSpace_extendLift φ ψ hψ hcont) := (rfl)

/-- Fiberwise evaluation of `equivExtendOfEquivariant` on `extendMk p g`. -/
@[simp, grind =]
theorem equivAt_equivExtendOfEquivariant_extendMk (ψ : ∀ b, P b → Q b)
    (hψ : ∀ (b : B) (p : P b) (h : H), ψ b (op h • p) = op (φ h) • ψ b p)
    (hcont : Continuous fun x : TotalSpace H P ↦ (⟨x.proj, ψ x.proj x.2⟩ : TotalSpace G Q))
    {b : B} (p : P b) (g : G) :
    (equivExtendOfEquivariant φ ψ hψ hcont).equivAt b (extendMk (φ := φ) p g) = op g • ψ b p := by
  rw [equivExtendOfEquivariant_def, TauCeti.PrincipalBundle.Equiv.equivAt_ofEquivariant]
  exact extendLift_extendMk φ ψ hψ p g

/-- Fiberwise evaluation of `equivExtendOfEquivariant` on `etaExtension φ b p`. -/
@[simp, grind =]
theorem equivAt_equivExtendOfEquivariant_etaExtension (ψ : ∀ b, P b → Q b)
    (hψ : ∀ (b : B) (p : P b) (h : H), ψ b (op h • p) = op (φ h) • ψ b p)
    (hcont : Continuous fun x : TotalSpace H P ↦ (⟨x.proj, ψ x.proj x.2⟩ : TotalSpace G Q))
    (b : B) (p : P b) :
    (equivExtendOfEquivariant φ ψ hψ hcont).equivAt b (etaExtension φ b p) = ψ b p := by
  rw [equivExtendOfEquivariant_def, TauCeti.PrincipalBundle.Equiv.equivAt_ofEquivariant]
  exact extendLift_etaExtension φ ψ hψ b p

variable (P Q) in
/-- Universal bijection between principal `G`-bundle isomorphisms
`Equiv G (ExtendStructureGroup φ P) Q` over `B` and continuous `φ`-equivariant fiber families
`ψ : ∀ b, P b → Q b`, given by restriction along `etaExtension` and inverse
`equivExtendOfEquivariant`. -/
def extendEquivUniversal :
    Equiv G (ExtendStructureGroup φ P) Q ≃
      {ψ : ∀ b, P b → Q b //
        (∀ (b : B) (p : P b) (h : H), ψ b (op h • p) = op (φ h) • ψ b p) ∧
          Continuous fun x : TotalSpace H P ↦ (⟨x.proj, ψ x.proj x.2⟩ : TotalSpace G Q)} where
  toFun Φ :=
    ⟨fun b p ↦ Φ.equivAt b (etaExtension φ b p),
      ⟨fun b p h ↦ by dsimp only; rw [etaExtension_op_smul, Φ.equivAt_op_smul],
        Φ.continuous_toFun.comp (continuous_totalSpace_etaExtension (φ := φ) (P := P))⟩⟩
  invFun ψ := equivExtendOfEquivariant φ ψ.1 ψ.2.1 ψ.2.2
  left_inv Φ := by
    ext b z
    obtain ⟨p, g, rfl⟩ := exists_extendMk (φ := φ) (P := P) z
    rw [equivAt_equivExtendOfEquivariant_extendMk, ← Φ.equivAt_op_smul, op_smul_etaExtension]
  right_inv ψ := by
    ext b p
    exact equivAt_equivExtendOfEquivariant_etaExtension φ ψ.1 ψ.2.1 ψ.2.2 b p

/-- Forward evaluation formula for `extendEquivUniversal`. -/
@[simp, grind =]
theorem extendEquivUniversal_apply (Φ : Equiv G (ExtendStructureGroup φ P) Q) (b : B) (p : P b) :
    (extendEquivUniversal φ P Q Φ).1 b p = Φ.equivAt b (etaExtension φ b p) := (rfl)

/-- Inverse evaluation formula for `extendEquivUniversal`. -/
@[simp, grind =]
theorem extendEquivUniversal_symm_apply
    (ψ : {ψ : ∀ b, P b → Q b //
      (∀ (b : B) (p : P b) (h : H), ψ b (op h • p) = op (φ h) • ψ b p) ∧
        Continuous fun x : TotalSpace H P ↦ (⟨x.proj, ψ x.proj x.2⟩ : TotalSpace G Q)}) :
    (extendEquivUniversal φ P Q).symm ψ = equivExtendOfEquivariant φ ψ.1 ψ.2.1 ψ.2.2 := (rfl)

end UniversalEquiv

section IdentityAndTransitivity

variable {B H G K : Type*} [TopologicalSpace B]
  [Group H] [TopologicalSpace H]
  [Group G] [TopologicalSpace G]
  [Group K] [TopologicalSpace K]

/-- Identity extension isomorphism `P ×_{id_H} H ≃ P` over `B` sending `[p, h]` to `op h • p`. -/
def extendIdEquiv [IsTopologicalGroup H] (P : B → Type*)
    [TopologicalSpace (TotalSpace H P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle H P] [∀ b, MulAction Hᵐᵒᵖ (P b)] [PrincipalBundle H P] :
    Equiv H (ExtendStructureGroup (ContinuousMonoidHom.id H) P) P :=
  equivExtendOfEquivariant (ContinuousMonoidHom.id H) (fun _ p ↦ p)
    (fun _ _ _ ↦ rfl) continuous_id

/-- Evaluation of `extendIdEquiv P` on an extension class `extendMk p h`. -/
@[simp, grind =]
theorem equivAt_extendIdEquiv_extendMk [IsTopologicalGroup H] (P : B → Type*)
    [TopologicalSpace (TotalSpace H P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle H P] [∀ b, MulAction Hᵐᵒᵖ (P b)] [PrincipalBundle H P]
    {b : B} (p : P b) (h : H) :
    (extendIdEquiv P).equivAt b (extendMk (φ := ContinuousMonoidHom.id H) p h) = op h • p :=
  equivAt_equivExtendOfEquivariant_extendMk _ _ _ _ p h

/-- Inverse evaluation of `extendIdEquiv P` equals the canonical unit `etaExtension`. -/
@[simp, grind =]
theorem equivAt_extendIdEquiv_symm [IsTopologicalGroup H] (P : B → Type*)
    [TopologicalSpace (TotalSpace H P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle H P] [∀ b, MulAction Hᵐᵒᵖ (P b)] [PrincipalBundle H P]
    (b : B) (p : P b) :
    ((extendIdEquiv P).equivAt b).symm p = etaExtension (ContinuousMonoidHom.id H) b p := by
  apply ((extendIdEquiv P).equivAt b).injective
  rw [_root_.Equiv.apply_symm_apply, etaExtension_def, equivAt_extendIdEquiv_extendMk,
    op_one, one_smul]

/-- Intermediate `ψ`-equivariant map `P ×_φ G → P ×_{ψ ∘ φ} K` sending `[p, g]` to `[p, ψ g]`. -/
def extendHomMap [ContinuousMul G] [ContinuousMul K]
    (ψ : G →ₜ* K) (φ : H →ₜ* G) (P : B → Type*)
    [TopologicalSpace (TotalSpace H P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle H P] [∀ b, MulAction Hᵐᵒᵖ (P b)] [PrincipalBundle H P]
    (b : B) (z : ExtendStructureGroup φ P b) : ExtendStructureGroup (ψ.comp φ) P b :=
  let p := (FiberBundle.homeomorphAt H P b).symm 1
  let e := _root_.Equiv.ofBijective
    (AssociatedBundle.mk H p : ExtensionFiber φ → ExtendStructureGroup φ P b)
    (AssociatedBundle.mk_bijective p)
  extendMk (φ := ψ.comp φ) p (ψ (ExtensionFiber.ofExtensionFiber (e.symm z)))

/-- Evaluation of `extendHomMap ψ φ P` on an extension class `extendMk p g`. -/
@[simp, grind =]
theorem extendHomMap_extendMk [ContinuousMul G] [ContinuousMul K]
    (ψ : G →ₜ* K) (φ : H →ₜ* G) (P : B → Type*)
    [TopologicalSpace (TotalSpace H P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle H P] [∀ b, MulAction Hᵐᵒᵖ (P b)] [PrincipalBundle H P]
    {b : B} (p : P b) (g : G) :
    extendHomMap ψ φ P b (extendMk (φ := φ) p g) = extendMk (φ := ψ.comp φ) p (ψ g) := by
  let p₀ := (FiberBundle.homeomorphAt H P b).symm 1
  let e := _root_.Equiv.ofBijective
    (AssociatedBundle.mk H p₀ : ExtensionFiber φ → ExtendStructureGroup φ P b)
    (AssociatedBundle.mk_bijective p₀)
  have he : e.symm (extendMk (φ := φ) p g) =
      division H p₀ p • ExtensionFiber.toExtensionFiber g := by
    apply e.injective
    rw [e.apply_symm_apply, extendMk_def]
    exact (AssociatedBundle.mk_eq_mk_iff.mpr rfl).symm
  change extendMk (φ := ψ.comp φ) p₀
      (ψ (ExtensionFiber.ofExtensionFiber (e.symm (extendMk (φ := φ) p g)))) =
    extendMk (φ := ψ.comp φ) p (ψ g)
  rw [he, ExtensionFiber.ofExtensionFiber_smul, ExtensionFiber.ofExtensionFiber_toExtensionFiber,
    map_mul ψ]
  have hcomp : ψ (φ (division H p₀ p)) = (ψ.comp φ) (division H p₀ p) := rfl
  rw [hcomp, ← extendMk_op_smul_left (φ := ψ.comp φ), smul_division]

/-- `ψ`-equivariance of `extendHomMap ψ φ P` with respect to the right `G`- and `K`-actions. -/
@[simp, grind =]
theorem extendHomMap_op_smul [ContinuousMul G] [ContinuousMul K]
    (ψ : G →ₜ* K) (φ : H →ₜ* G) (P : B → Type*)
    [TopologicalSpace (TotalSpace H P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle H P] [∀ b, MulAction Hᵐᵒᵖ (P b)] [PrincipalBundle H P]
    (b : B) (z : ExtendStructureGroup φ P b) (g : G) :
    extendHomMap ψ φ P b (op g • z) = op (ψ g) • extendHomMap ψ φ P b z := by
  obtain ⟨p, g₁, rfl⟩ := exists_extendMk (φ := φ) (P := P) z
  rw [op_smul_extendMk, extendHomMap_extendMk, extendHomMap_extendMk, op_smul_extendMk, map_mul ψ]

/-- Continuity on total spaces of the intermediate extension map `extendHomMap ψ φ P`. -/
theorem continuous_totalSpace_extendHomMap [ContinuousMul G] [ContinuousMul K]
    (ψ : G →ₜ* K) (φ : H →ₜ* G) (P : B → Type*)
    [TopologicalSpace (TotalSpace H P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle H P] [∀ b, MulAction Hᵐᵒᵖ (P b)] [PrincipalBundle H P] :
    Continuous fun z : TotalSpace G (ExtendStructureGroup φ P) ↦
      (⟨z.proj, extendHomMap ψ φ P z.proj z.2⟩ :
        TotalSpace K (ExtendStructureGroup (ψ.comp φ) P)) := by
  rw [(isOpenQuotientMap_totalSpace_extendMk (φ := φ) (P := P)).isQuotientMap.continuous_iff]
  have hcont : Continuous fun x : TotalSpace H P × G ↦
      (⟨x.1.proj, op (ψ x.2) • etaExtension (ψ.comp φ) x.1.proj x.1.2⟩ :
        TotalSpace K (ExtendStructureGroup (ψ.comp φ) P)) :=
    Continuous.totalSpaceMk_smul (G := K) (P := ExtendStructureGroup (ψ.comp φ) P)
      (f := fun x : TotalSpace H P × G ↦ x.1.proj)
      (p := fun x ↦ etaExtension (ψ.comp φ) x.1.proj x.1.2)
      (g := fun x ↦ ψ x.2)
      ((continuous_totalSpace_etaExtension (φ := ψ.comp φ) (P := P)).comp continuous_fst)
      (ψ.continuous.comp continuous_snd)
  refine hcont.congr fun x ↦ ?_
  rcases x with ⟨⟨b, p⟩, g⟩
  exact congrArg (TotalSpace.mk b)
    ((op_smul_etaExtension b p (ψ g)).trans (extendHomMap_extendMk ψ φ P p g).symm)

/-- Transitivity isomorphism `(P ×_φ G) ×_ψ K ≃ P ×_{ψ ∘ φ} K` of extended principal `K`-bundles
over `B`, sending `[[p, g], k]` to `[p, ψ g * k]`. -/
def extendCompEquiv [ContinuousMul G] [IsTopologicalGroup K]
    (ψ : G →ₜ* K) (φ : H →ₜ* G) (P : B → Type*)
    [TopologicalSpace (TotalSpace H P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle H P] [∀ b, MulAction Hᵐᵒᵖ (P b)] [PrincipalBundle H P] :
    Equiv K (ExtendStructureGroup ψ (ExtendStructureGroup φ P))
      (ExtendStructureGroup (ψ.comp φ) P) :=
  equivExtendOfEquivariant ψ (extendHomMap ψ φ P) (extendHomMap_op_smul ψ φ P)
    (continuous_totalSpace_extendHomMap ψ φ P)

/-- Evaluation of `extendCompEquiv ψ φ P` on iterated extension classes `[[p, g], k]`. -/
@[simp, grind =]
theorem equivAt_extendCompEquiv_extendMk [ContinuousMul G] [IsTopologicalGroup K]
    (ψ : G →ₜ* K) (φ : H →ₜ* G) (P : B → Type*)
    [TopologicalSpace (TotalSpace H P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle H P] [∀ b, MulAction Hᵐᵒᵖ (P b)] [PrincipalBundle H P]
    {b : B} (p : P b) (g : G) (k : K) :
    (extendCompEquiv ψ φ P).equivAt b
        (extendMk (φ := ψ) (extendMk (φ := φ) p g) k) =
      extendMk (φ := ψ.comp φ) p (ψ g * k) := by
  rw [extendCompEquiv, equivAt_equivExtendOfEquivariant_extendMk, extendHomMap_extendMk,
    op_smul_extendMk]

/-- Inverse evaluation of `extendCompEquiv ψ φ P` on an extension class `[p, k]`. -/
@[simp, grind =]
theorem equivAt_extendCompEquiv_symm_extendMk [ContinuousMul G] [IsTopologicalGroup K]
    (ψ : G →ₜ* K) (φ : H →ₜ* G) (P : B → Type*)
    [TopologicalSpace (TotalSpace H P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle H P] [∀ b, MulAction Hᵐᵒᵖ (P b)] [PrincipalBundle H P]
    {b : B} (p : P b) (k : K) :
    ((extendCompEquiv ψ φ P).equivAt b).symm (extendMk (φ := ψ.comp φ) p k) =
      extendMk (φ := ψ) (etaExtension φ b p) k := by
  apply ((extendCompEquiv ψ φ P).equivAt b).injective
  rw [_root_.Equiv.apply_symm_apply, etaExtension_def, equivAt_extendCompEquiv_extendMk, map_one,
    one_mul]

end IdentityAndTransitivity

end Bundle.PrincipalBundle

namespace Bundle.AssociatedBundle

open TauCeti.AssociatedBundle (mk mk_bijective mk_smul isOpenQuotientMap_totalSpaceMk_mk)

/-! ### Balanced associativity `(P ×_φ G) ×_G F ≃ₜ P ×_φ F` -/

/-- Type synonym of a topological `G`-space `F` equipped with the pulled-back continuous left
`H`-action `h • v = φ h • v` along `φ : H →ₜ* G`. -/
def PullbackAction {H G : Type*} [Monoid H] [Monoid G] [TopologicalSpace H] [TopologicalSpace G]
    (_φ : H →ₜ* G) (F : Type*) : Type _ := F

namespace PullbackAction

variable {H G F : Type*} [Monoid H] [Monoid G] [TopologicalSpace H] [TopologicalSpace G]
  {φ : H →ₜ* G}

/-- Topological space structure on `PullbackAction φ F` inherited from `F`. -/
instance instTopologicalSpace [TopologicalSpace F] : TopologicalSpace (PullbackAction φ F) :=
  inferInstanceAs (TopologicalSpace F)

/-- Equivalence unwrapping `PullbackAction φ F` to `F`. -/
def ofPullback : PullbackAction φ F ≃ F := _root_.Equiv.refl F

/-- Equivalence wrapping `F` into `PullbackAction φ F`. -/
def toPullback : F ≃ PullbackAction φ F := _root_.Equiv.refl F

/-- Homeomorphism unwrapping `PullbackAction φ F` to `F`. -/
def homeomorph [TopologicalSpace F] : PullbackAction φ F ≃ₜ F := Homeomorph.refl F

/-- Evaluation of `PullbackAction.homeomorph` equals `ofPullback`. -/
@[simp, grind =]
theorem homeomorph_apply [TopologicalSpace F] (v : PullbackAction φ F) :
    homeomorph v = ofPullback v := (rfl)

/-- Inverse evaluation of `PullbackAction.homeomorph` equals `toPullback`. -/
@[simp, grind =]
theorem homeomorph_symm_apply [TopologicalSpace F] (v : F) :
    (homeomorph (φ := φ)).symm v = toPullback v := (rfl)

/-- Wrapping after unwrapping on `PullbackAction φ F` is the identity. -/
@[simp, grind =]
theorem toPullback_ofPullback (v : PullbackAction φ F) :
    toPullback (ofPullback v) = v := (rfl)

/-- Unwrapping after wrapping on `PullbackAction φ F` is the identity. -/
@[simp, grind =]
theorem ofPullback_toPullback (v : F) :
    ofPullback (toPullback (φ := φ) v) = v := (rfl)

/-- Pulled-back left `H`-action `h • v = φ h • v` on `PullbackAction φ F`. -/
instance instMulAction [MulAction G F] : MulAction H (PullbackAction φ F) where
  smul h v := toPullback (φ h • ofPullback v)
  one_smul v := by
    change toPullback (φ 1 • ofPullback v) = v
    simp
  mul_smul h₁ h₂ v := by
    change toPullback (φ (h₁ * h₂) • ofPullback v) =
      toPullback (φ h₁ • (φ h₂ • ofPullback v))
    rw [map_mul φ, mul_smul]

/-- Unwrapping the pulled-back `H`-action yields the `G`-action via `φ`. -/
@[simp, grind =]
theorem ofPullback_smul [MulAction G F] (h : H) (v : PullbackAction φ F) :
    ofPullback (h • v) = φ h • ofPullback v := (rfl)

/-- Pulled-back `H`-action on a wrapped element `toPullback v`. -/
@[simp, grind =]
theorem smul_toPullback [MulAction G F] (h : H) (v : F) :
    h • toPullback (φ := φ) v = toPullback (φ h • v) := (rfl)

/-- Joint continuity of the pulled-back `H`-action on `PullbackAction φ F`. -/
instance instContinuousSMul [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] :
    ContinuousSMul H (PullbackAction φ F) where
  continuous_smul :=
    (homeomorph.symm.continuous.comp
      ((φ.continuous.comp continuous_fst).smul (homeomorph.continuous.comp continuous_snd))).congr
      fun _ ↦ rfl

end PullbackAction

section BalancedAssociativity

variable {B H G : Type*} [TopologicalSpace B]
  [Group H] [TopologicalSpace H]
  [Group G] [TopologicalSpace G] [ContinuousMul G]
  (φ : H →ₜ* G)
  (P : B → Type*) [TopologicalSpace (TotalSpace H P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle H P] [∀ b, MulAction Hᵐᵒᵖ (P b)] [PrincipalBundle H P]
  (F : Type*) [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]

/-- Fiberwise equivalence `(P ×_φ G) ×_G F ≃ P ×_φ F` over `b : B` sending `[[p, g], v]` to
`[p, g • v]`, with explicit inverse sending `[p, v]` to `[[p, 1], v]`. -/
def balancedAssocEquiv (b : B) :
    AssociatedBundle G (PrincipalBundle.ExtendStructureGroup φ P) F b ≃
      AssociatedBundle H P (PullbackAction φ F) b :=
  let p₀ := (FiberBundle.homeomorphAt H P b).symm 1
  let z₀ := PrincipalBundle.etaExtension φ b p₀
  let eG := _root_.Equiv.ofBijective
    (mk G z₀ : F → AssociatedBundle G (PrincipalBundle.ExtendStructureGroup φ P) F b)
    (mk_bijective z₀)
  let eH := _root_.Equiv.ofBijective
    (mk H p₀ : PullbackAction φ F → AssociatedBundle H P (PullbackAction φ F) b)
    (mk_bijective p₀)
  eG.symm.trans (PullbackAction.toPullback.trans eH)

variable {F} in
/-- Evaluation of `balancedAssocEquiv φ P F b` on an iterated class `[[p, g], v]`. -/
@[simp, grind =]
theorem balancedAssocEquiv_mk {b : B} (p : P b) (g : G) (v : F) :
    balancedAssocEquiv φ P F b
        (mk G (PrincipalBundle.extendMk (φ := φ) p g) v) =
      mk H p (PullbackAction.toPullback (g • v)) := by
  let p₀ := (FiberBundle.homeomorphAt H P b).symm 1
  let z₀ := PrincipalBundle.etaExtension φ b p₀
  let eG := _root_.Equiv.ofBijective
    (mk G z₀ : F → AssociatedBundle G (PrincipalBundle.ExtendStructureGroup φ P) F b)
    (mk_bijective z₀)
  have hz : PrincipalBundle.extendMk (φ := φ) p g =
      op (φ (division H p₀ p) * g) • z₀ := by
    rw [PrincipalBundle.op_smul_etaExtension, ← PrincipalBundle.extendMk_op_smul_left,
      smul_division]
  have heG : eG.symm (mk G (PrincipalBundle.extendMk (φ := φ) p g) v) =
      (φ (division H p₀ p) * g) • v := by
    apply eG.injective
    rw [eG.apply_symm_apply, hz, mk_smul]
    rfl
  change mk H p₀ (PullbackAction.toPullback
      (eG.symm (mk G (PrincipalBundle.extendMk (φ := φ) p g) v))) =
    mk H p (PullbackAction.toPullback (g • v))
  rw [heG, mul_smul, ← PullbackAction.smul_toPullback, ← mk_smul, smul_division]

variable {F} in
/-- Inverse evaluation of `balancedAssocEquiv φ P F b` on `[p, toPullback v]`. -/
@[simp, grind =]
theorem balancedAssocEquiv_symm_mk {b : B} (p : P b) (v : F) :
    (balancedAssocEquiv φ P F b).symm (mk H p (PullbackAction.toPullback v)) =
      mk G (PrincipalBundle.etaExtension φ b p) v := by
  apply (balancedAssocEquiv φ P F b).injective
  rw [_root_.Equiv.apply_symm_apply, PrincipalBundle.etaExtension_def, balancedAssocEquiv_mk,
    one_smul]

end BalancedAssociativity

section PullbackActionTotal

variable {B H G : Type*} [TopologicalSpace B]
  [Group H] [TopologicalSpace H]
  [Group G] [TopologicalSpace G]
  (φ : H →ₜ* G)
  (P : B → Type*) [TopologicalSpace (TotalSpace H P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle H P] [∀ b, MulAction Hᵐᵒᵖ (P b)] [PrincipalBundle H P]
  (F : Type*) [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]

/-- Canonical total-space equivalence reindexing `AssociatedBundle H P (PullbackAction φ F)` to
model fiber `F`. -/
def pullbackActionTotalEquiv :
    TotalSpace F (AssociatedBundle H P (PullbackAction φ F)) ≃
      TotalSpace (PullbackAction φ F) (AssociatedBundle H P (PullbackAction φ F)) where
  toFun x := ⟨x.proj, x.2⟩
  invFun y := ⟨y.proj, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Total-space topology on `TotalSpace F (AssociatedBundle H P (PullbackAction φ F))` induced from
`TotalSpace (PullbackAction φ F) (AssociatedBundle H P (PullbackAction φ F))`. -/
instance instTopologicalSpacePullbackActionTotal :
    TopologicalSpace (TotalSpace F (AssociatedBundle H P (PullbackAction φ F))) :=
  TopologicalSpace.induced (pullbackActionTotalEquiv φ P F) inferInstance

/-- Homeomorphism reindexing the model fiber of `AssociatedBundle H P (PullbackAction φ F)` to `F`.
-/
def pullbackActionTotalHomeomorph :
    TotalSpace F (AssociatedBundle H P (PullbackAction φ F)) ≃ₜ
      TotalSpace (PullbackAction φ F) (AssociatedBundle H P (PullbackAction φ F)) :=
  (pullbackActionTotalEquiv φ P F).toHomeomorphOfIsInducing ⟨rfl⟩

/-- Evaluation formula for `pullbackActionTotalEquiv`. -/
@[simp, grind =]
theorem pullbackActionTotalEquiv_apply
    (x : TotalSpace F (AssociatedBundle H P (PullbackAction φ F))) :
    pullbackActionTotalEquiv φ P F x = ⟨x.proj, x.2⟩ := (rfl)

/-- Inverse evaluation formula for `pullbackActionTotalEquiv`. -/
@[simp, grind =]
theorem pullbackActionTotalEquiv_symm_apply
    (y : TotalSpace (PullbackAction φ F) (AssociatedBundle H P (PullbackAction φ F))) :
    (pullbackActionTotalEquiv φ P F).symm y = ⟨y.proj, y.2⟩ := (rfl)

/-- Evaluation formula for `pullbackActionTotalHomeomorph`. -/
@[simp, grind =]
theorem pullbackActionTotalHomeomorph_apply
    (x : TotalSpace F (AssociatedBundle H P (PullbackAction φ F))) :
    pullbackActionTotalHomeomorph φ P F x = ⟨x.proj, x.2⟩ := (rfl)

/-- Inverse evaluation formula for `pullbackActionTotalHomeomorph`. -/
@[simp, grind =]
theorem pullbackActionTotalHomeomorph_symm_apply
    (y : TotalSpace (PullbackAction φ F) (AssociatedBundle H P (PullbackAction φ F))) :
    (pullbackActionTotalHomeomorph φ P F).symm y = ⟨y.proj, y.2⟩ := (rfl)

end PullbackActionTotal

section BalancedAssocHomeomorph

variable {B H G : Type*} [TopologicalSpace B]
  [Group H] [TopologicalSpace H]
  [Group G] [TopologicalSpace G] [ContinuousMul G]
  (φ : H →ₜ* G)
  (P : B → Type*) [TopologicalSpace (TotalSpace H P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle H P] [∀ b, MulAction Hᵐᵒᵖ (P b)] [PrincipalBundle H P]
  (F : Type*) [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]

/-- Balanced associativity homeomorphism `(P ×_φ G) ×_G F ≃ₜ P ×_φ F` over `B` sending
`⟨b, [[p, g], v]⟩` to `⟨b, [p, g • v]⟩`, with inverse sending `⟨b, [p, v]⟩` to
`⟨b, [[p, 1], v]⟩`. -/
def balancedAssocHomeomorph :
    TotalSpace F (AssociatedBundle G (PrincipalBundle.ExtendStructureGroup φ P) F) ≃ₜ
      TotalSpace F (AssociatedBundle H P (PullbackAction φ F)) where
  toFun w := ⟨w.proj, balancedAssocEquiv φ P F w.proj w.2⟩
  invFun u := ⟨u.proj, (balancedAssocEquiv φ P F u.proj).symm u.2⟩
  left_inv w := congrArg (TotalSpace.mk w.proj)
    ((balancedAssocEquiv φ P F w.proj).symm_apply_apply w.2)
  right_inv u := congrArg (TotalSpace.mk u.proj)
    ((balancedAssocEquiv φ P F u.proj).apply_symm_apply u.2)
  continuous_toFun := by
    rw [(pullbackActionTotalHomeomorph φ P F).isInducing.continuous_iff]
    have hq1 := isOpenQuotientMap_totalSpaceMk_mk G (PrincipalBundle.ExtendStructureGroup φ P) F
    have hq2 : IsOpenQuotientMap
        (Prod.map
          (fun x : TotalSpace H P × G ↦
            (⟨x.1.proj, PrincipalBundle.extendMk (φ := φ) x.1.2 x.2⟩ :
              TotalSpace G (PrincipalBundle.ExtendStructureGroup φ P)))
          (id : F → F)) :=
      (PrincipalBundle.isOpenQuotientMap_totalSpace_extendMk (φ := φ) (P := P)).prodMap
        IsOpenQuotientMap.id
    rw [(hq1.comp hq2).isQuotientMap.continuous_iff]
    have hsmul : Continuous fun y : (TotalSpace H P × G) × F ↦
        PullbackAction.toPullback (φ := φ) (y.1.2 • y.2) :=
      PullbackAction.homeomorph.symm.continuous.comp
        ((continuous_snd.comp continuous_fst).smul continuous_snd)
    refine (Continuous.totalSpaceMk_associatedBundleMk (G := H) (P := P)
      (F := PullbackAction φ F)
      (f := fun y : (TotalSpace H P × G) × F ↦ y.1.1.proj)
      (p := fun y ↦ y.1.1.2)
      (continuous_fst.comp continuous_fst) hsmul).congr fun y ↦ ?_
    rcases y with ⟨⟨⟨b, p⟩, g⟩, v⟩
    exact congrArg (TotalSpace.mk b) (balancedAssocEquiv_mk φ P p g v).symm
  continuous_invFun := by
    have hq1 := (pullbackActionTotalHomeomorph φ P F).symm.isOpenQuotientMap
    have hq2 := isOpenQuotientMap_totalSpaceMk_mk H P (PullbackAction φ F)
    rw [(hq1.comp hq2).isQuotientMap.continuous_iff]
    have heta : Continuous fun y : TotalSpace H P × PullbackAction φ F ↦
        (⟨y.1.proj, PrincipalBundle.etaExtension φ y.1.proj y.1.2⟩ :
          TotalSpace G (PrincipalBundle.ExtendStructureGroup φ P)) :=
      (PrincipalBundle.continuous_totalSpace_etaExtension (φ := φ) (P := P)).comp continuous_fst
    have hv : Continuous fun y : TotalSpace H P × PullbackAction φ F ↦
        PullbackAction.ofPullback y.2 :=
      PullbackAction.homeomorph.continuous.comp continuous_snd
    refine (Continuous.totalSpaceMk_associatedBundleMk (G := G)
      (P := PrincipalBundle.ExtendStructureGroup φ P) (F := F)
      (f := fun y : TotalSpace H P × PullbackAction φ F ↦ y.1.proj)
      (p := fun y ↦ PrincipalBundle.etaExtension φ y.1.proj y.1.2)
      heta hv).congr fun y ↦ ?_
    rcases y with ⟨⟨b, p⟩, v⟩
    exact congrArg (TotalSpace.mk b)
      (balancedAssocEquiv_symm_mk φ P p (PullbackAction.ofPullback v)).symm

/-- `balancedAssocHomeomorph` preserves the basepoint projection. -/
@[simp, grind =]
theorem balancedAssocHomeomorph_proj
    (w : TotalSpace F (AssociatedBundle G (PrincipalBundle.ExtendStructureGroup φ P) F)) :
    (balancedAssocHomeomorph φ P F w).proj = w.proj := (rfl)

variable {F} in
/-- Evaluation of `balancedAssocHomeomorph φ P F` on `⟨b, [[p, g], v]⟩`. -/
@[simp, grind =]
theorem balancedAssocHomeomorph_mk {b : B} (p : P b) (g : G) (v : F) :
    balancedAssocHomeomorph φ P F
        ⟨b, mk G (PrincipalBundle.extendMk (φ := φ) p g) v⟩ =
      ⟨b, mk H p (PullbackAction.toPullback (g • v))⟩ :=
  congrArg (TotalSpace.mk b) (balancedAssocEquiv_mk φ P p g v)

/-- The inverse of `balancedAssocHomeomorph` preserves the basepoint projection. -/
@[simp, grind =]
theorem balancedAssocHomeomorph_symm_proj
    (u : TotalSpace F (AssociatedBundle H P (PullbackAction φ F))) :
    ((balancedAssocHomeomorph φ P F).symm u).proj = u.proj := (rfl)

variable {F} in
/-- Inverse evaluation of `balancedAssocHomeomorph φ P F` on `⟨b, [p, toPullback v]⟩`. -/
@[simp, grind =]
theorem balancedAssocHomeomorph_symm_mk {b : B} (p : P b) (v : F) :
    (balancedAssocHomeomorph φ P F).symm ⟨b, mk H p (PullbackAction.toPullback v)⟩ =
      ⟨b, mk G (PrincipalBundle.etaExtension φ b p) v⟩ :=
  congrArg (TotalSpace.mk b) (balancedAssocEquiv_symm_mk φ P p v)

end BalancedAssocHomeomorph

end Bundle.AssociatedBundle

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
namespace TauCeti.PrincipalBundle

@[reducible] alias ExtensionFiber := Bundle.PrincipalBundle.ExtensionFiber

@[reducible] alias ExtensionFiber.instMonoid := Bundle.PrincipalBundle.ExtensionFiber.instMonoid

@[reducible] alias ExtensionFiber.instTopologicalSpace :=
  Bundle.PrincipalBundle.ExtensionFiber.instTopologicalSpace

alias ExtensionFiber.instContinuousMul := Bundle.PrincipalBundle.ExtensionFiber.instContinuousMul

@[reducible] alias ExtensionFiber.ofExtensionFiber :=
  Bundle.PrincipalBundle.ExtensionFiber.ofExtensionFiber

@[reducible] alias ExtensionFiber.toExtensionFiber :=
  Bundle.PrincipalBundle.ExtensionFiber.toExtensionFiber

@[reducible] alias ExtensionFiber.homeomorph := Bundle.PrincipalBundle.ExtensionFiber.homeomorph

alias ExtensionFiber.toExtensionFiber_ofExtensionFiber :=
  Bundle.PrincipalBundle.ExtensionFiber.toExtensionFiber_ofExtensionFiber

alias ExtensionFiber.ofExtensionFiber_toExtensionFiber :=
  Bundle.PrincipalBundle.ExtensionFiber.ofExtensionFiber_toExtensionFiber

alias ExtensionFiber.homeomorph_apply := Bundle.PrincipalBundle.ExtensionFiber.homeomorph_apply

alias ExtensionFiber.homeomorph_symm_apply :=
  Bundle.PrincipalBundle.ExtensionFiber.homeomorph_symm_apply

@[reducible] alias ExtensionFiber.instMulActionLeft :=
  Bundle.PrincipalBundle.ExtensionFiber.instMulActionLeft

alias ExtensionFiber.ofExtensionFiber_smul :=
  Bundle.PrincipalBundle.ExtensionFiber.ofExtensionFiber_smul

alias ExtensionFiber.smul_toExtensionFiber :=
  Bundle.PrincipalBundle.ExtensionFiber.smul_toExtensionFiber

alias ExtensionFiber.instContinuousSMulLeft :=
  Bundle.PrincipalBundle.ExtensionFiber.instContinuousSMulLeft

@[reducible] alias ExtensionFiber.instMulActionRight :=
  Bundle.PrincipalBundle.ExtensionFiber.instMulActionRight

alias ExtensionFiber.ofExtensionFiber_op_smul :=
  Bundle.PrincipalBundle.ExtensionFiber.ofExtensionFiber_op_smul

alias ExtensionFiber.op_smul_toExtensionFiber :=
  Bundle.PrincipalBundle.ExtensionFiber.op_smul_toExtensionFiber

alias ExtensionFiber.instSMulCommClass := Bundle.PrincipalBundle.ExtensionFiber.instSMulCommClass

@[reducible] alias ExtensionFiber.mulRightHom := Bundle.PrincipalBundle.ExtensionFiber.mulRightHom

alias ExtensionFiber.mulRightHom_apply := Bundle.PrincipalBundle.ExtensionFiber.mulRightHom_apply

@[reducible] alias ExtensionFiber.instGroup := Bundle.PrincipalBundle.ExtensionFiber.instGroup

alias ExtensionFiber.instIsTopologicalGroup :=
  Bundle.PrincipalBundle.ExtensionFiber.instIsTopologicalGroup

@[reducible] alias ExtendStructureGroup := Bundle.PrincipalBundle.ExtendStructureGroup

@[reducible] alias extendTotalEquiv := Bundle.PrincipalBundle.extendTotalEquiv

alias extendTotalEquiv_apply := Bundle.PrincipalBundle.extendTotalEquiv_apply

alias extendTotalEquiv_symm_apply := Bundle.PrincipalBundle.extendTotalEquiv_symm_apply

@[reducible] alias instTopologicalSpaceExtendStructureGroupTotalSpace :=
  Bundle.PrincipalBundle.instTopologicalSpaceExtendStructureGroupTotalSpace

@[reducible] alias extendTotalHomeomorph := Bundle.PrincipalBundle.extendTotalHomeomorph

alias extendTotalHomeomorph_apply := Bundle.PrincipalBundle.extendTotalHomeomorph_apply

alias extendTotalHomeomorph_symm_apply := Bundle.PrincipalBundle.extendTotalHomeomorph_symm_apply

@[reducible] alias extendTriv := Bundle.PrincipalBundle.extendTriv

alias extendTriv_baseSet := Bundle.PrincipalBundle.extendTriv_baseSet

@[reducible] alias instFiberBundleExtendStructureGroup :=
  Bundle.PrincipalBundle.instFiberBundleExtendStructureGroup

@[reducible] alias instMulActionExtendStructureGroup :=
  Bundle.PrincipalBundle.instMulActionExtendStructureGroup

@[reducible] alias extendMk := Bundle.PrincipalBundle.extendMk

alias extendMk_def := Bundle.PrincipalBundle.extendMk_def

alias extendMk_op_smul_left := Bundle.PrincipalBundle.extendMk_op_smul_left

alias op_smul_extendMk := Bundle.PrincipalBundle.op_smul_extendMk

alias exists_extendMk := Bundle.PrincipalBundle.exists_extendMk

alias instPrincipalBundleExtendStructureGroup :=
  Bundle.PrincipalBundle.instPrincipalBundleExtendStructureGroup

@[reducible] alias etaExtension := Bundle.PrincipalBundle.etaExtension

alias etaExtension_def := Bundle.PrincipalBundle.etaExtension_def

alias op_smul_etaExtension := Bundle.PrincipalBundle.op_smul_etaExtension

alias etaExtension_op_smul := Bundle.PrincipalBundle.etaExtension_op_smul

alias continuous_totalSpace_etaExtension :=
  Bundle.PrincipalBundle.continuous_totalSpace_etaExtension

alias isOpenQuotientMap_totalSpace_extendMk :=
  Bundle.PrincipalBundle.isOpenQuotientMap_totalSpace_extendMk

@[reducible] alias extendLift := Bundle.PrincipalBundle.extendLift

alias extendLift_def := Bundle.PrincipalBundle.extendLift_def

alias extendLift_extendMk := Bundle.PrincipalBundle.extendLift_extendMk

alias extendLift_etaExtension := Bundle.PrincipalBundle.extendLift_etaExtension

alias extendLift_op_smul := Bundle.PrincipalBundle.extendLift_op_smul

alias continuous_totalSpace_extendLift := Bundle.PrincipalBundle.continuous_totalSpace_extendLift

@[reducible] alias equivExtendOfEquivariant := Bundle.PrincipalBundle.equivExtendOfEquivariant

alias equivExtendOfEquivariant_def := Bundle.PrincipalBundle.equivExtendOfEquivariant_def

alias equivAt_equivExtendOfEquivariant_extendMk :=
  Bundle.PrincipalBundle.equivAt_equivExtendOfEquivariant_extendMk

alias equivAt_equivExtendOfEquivariant_etaExtension :=
  Bundle.PrincipalBundle.equivAt_equivExtendOfEquivariant_etaExtension

@[reducible] alias extendEquivUniversal := Bundle.PrincipalBundle.extendEquivUniversal

alias extendEquivUniversal_apply := Bundle.PrincipalBundle.extendEquivUniversal_apply

alias extendEquivUniversal_symm_apply := Bundle.PrincipalBundle.extendEquivUniversal_symm_apply

@[reducible] alias extendIdEquiv := Bundle.PrincipalBundle.extendIdEquiv

alias equivAt_extendIdEquiv_extendMk := Bundle.PrincipalBundle.equivAt_extendIdEquiv_extendMk

alias equivAt_extendIdEquiv_symm := Bundle.PrincipalBundle.equivAt_extendIdEquiv_symm

@[reducible] alias extendHomMap := Bundle.PrincipalBundle.extendHomMap

alias extendHomMap_extendMk := Bundle.PrincipalBundle.extendHomMap_extendMk

alias extendHomMap_op_smul := Bundle.PrincipalBundle.extendHomMap_op_smul

alias continuous_totalSpace_extendHomMap :=
  Bundle.PrincipalBundle.continuous_totalSpace_extendHomMap

@[reducible] alias extendCompEquiv := Bundle.PrincipalBundle.extendCompEquiv

alias equivAt_extendCompEquiv_extendMk := Bundle.PrincipalBundle.equivAt_extendCompEquiv_extendMk

alias equivAt_extendCompEquiv_symm_extendMk :=
  Bundle.PrincipalBundle.equivAt_extendCompEquiv_symm_extendMk

end TauCeti.PrincipalBundle

namespace TauCeti.AssociatedBundle

@[reducible] alias PullbackAction := Bundle.AssociatedBundle.PullbackAction

@[reducible] alias PullbackAction.instTopologicalSpace :=
  Bundle.AssociatedBundle.PullbackAction.instTopologicalSpace

@[reducible] alias PullbackAction.ofPullback := Bundle.AssociatedBundle.PullbackAction.ofPullback

@[reducible] alias PullbackAction.toPullback := Bundle.AssociatedBundle.PullbackAction.toPullback

@[reducible] alias PullbackAction.homeomorph := Bundle.AssociatedBundle.PullbackAction.homeomorph

alias PullbackAction.homeomorph_apply := Bundle.AssociatedBundle.PullbackAction.homeomorph_apply

alias PullbackAction.homeomorph_symm_apply :=
  Bundle.AssociatedBundle.PullbackAction.homeomorph_symm_apply

alias PullbackAction.toPullback_ofPullback :=
  Bundle.AssociatedBundle.PullbackAction.toPullback_ofPullback

alias PullbackAction.ofPullback_toPullback :=
  Bundle.AssociatedBundle.PullbackAction.ofPullback_toPullback

@[reducible] alias PullbackAction.instMulAction :=
  Bundle.AssociatedBundle.PullbackAction.instMulAction

alias PullbackAction.ofPullback_smul := Bundle.AssociatedBundle.PullbackAction.ofPullback_smul

alias PullbackAction.smul_toPullback := Bundle.AssociatedBundle.PullbackAction.smul_toPullback

alias PullbackAction.instContinuousSMul :=
  Bundle.AssociatedBundle.PullbackAction.instContinuousSMul

@[reducible] alias balancedAssocEquiv := Bundle.AssociatedBundle.balancedAssocEquiv

alias balancedAssocEquiv_mk := Bundle.AssociatedBundle.balancedAssocEquiv_mk

alias balancedAssocEquiv_symm_mk := Bundle.AssociatedBundle.balancedAssocEquiv_symm_mk

@[reducible] alias pullbackActionTotalEquiv := Bundle.AssociatedBundle.pullbackActionTotalEquiv

@[reducible] alias instTopologicalSpacePullbackActionTotal :=
  Bundle.AssociatedBundle.instTopologicalSpacePullbackActionTotal

@[reducible] alias pullbackActionTotalHomeomorph :=
  Bundle.AssociatedBundle.pullbackActionTotalHomeomorph

alias pullbackActionTotalEquiv_apply := Bundle.AssociatedBundle.pullbackActionTotalEquiv_apply

alias pullbackActionTotalEquiv_symm_apply :=
  Bundle.AssociatedBundle.pullbackActionTotalEquiv_symm_apply

alias pullbackActionTotalHomeomorph_apply :=
  Bundle.AssociatedBundle.pullbackActionTotalHomeomorph_apply

alias pullbackActionTotalHomeomorph_symm_apply :=
  Bundle.AssociatedBundle.pullbackActionTotalHomeomorph_symm_apply

@[reducible] alias balancedAssocHomeomorph := Bundle.AssociatedBundle.balancedAssocHomeomorph

alias balancedAssocHomeomorph_proj := Bundle.AssociatedBundle.balancedAssocHomeomorph_proj

alias balancedAssocHomeomorph_mk := Bundle.AssociatedBundle.balancedAssocHomeomorph_mk

alias balancedAssocHomeomorph_symm_proj := Bundle.AssociatedBundle.balancedAssocHomeomorph_symm_proj

alias balancedAssocHomeomorph_symm_mk := Bundle.AssociatedBundle.balancedAssocHomeomorph_symm_mk

end TauCeti.AssociatedBundle
