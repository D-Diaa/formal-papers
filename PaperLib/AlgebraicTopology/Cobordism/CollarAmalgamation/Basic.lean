module

public import PaperLib.AlgebraicTopology.Cobordism.OpenCollar
public import Mathlib.CategoryTheory.Endomorphism

/-!
# Collared Topological Cobordisms, Pushout Amalgamation, and the Dagger Cobordism Category

This module develops collared topological cobordisms $(X, L, R)$, pushout amalgamation
$X_1 \sqcup_{H \times (0, 1)} X_2$ along a shared open cylinder, the dagger category
`CollaredCobordismCat` of collar-preserving isomorphism classes with orientation reversal
$[B]^\dagger = [B^{\mathrm{rev}}]$, iterated amalgamated composition $B^{\circ n}$, and
open-cover subspace amalgamation recognition.

## Main declarations

- `CollaredCobordism`, `CollaredCobordism.id`, `CollaredCobordism.reverse`, `CollaredCobordismIso`
- `AmalgamationRel`, `amalgamationSetoid`, `CollarAmalgamation`, `CollarAmalgamation.inl`,
  `CollarAmalgamation.inr`, `CollarAmalgamation.desc`, `CollarAmalgamation.isOpenEmbedding_inl`,
  `CollarAmalgamation.isOpenEmbedding_inr`
- `CollaredCobordism.comp`, `CollaredCobordism.idCompIso`, `CollaredCobordism.compIdIso`,
  `CollaredCobordism.idReverseIso`, `CollaredCobordism.compReverseIso`,
  `CollaredCobordism.compAssocIso`, `CollaredCobordismIso.compCongr`
- `collaredCobordismSetoid`, `CollaredCobordismCat`, `CollaredCobordismCat.instCategory`,
  `CollaredCobordism.toHom`, `CollaredCobordism.toEnd`, `CollaredCobordism.iterComp`,
  `CollaredCobordismCat.reverse`
- `CollaredCobordism.ofOpenSubspace`, `CollaredCobordism.subspaceAmalgamationHomeomorph`,
  `CollaredCobordism.subspaceCompIso`
-/

@[expose] public section

section CollaredCobordisms
universe u

/-- A collared topological cobordism from $H_1$ to $H_2$, consisting of a carrier space with
incoming and outgoing open collars (whose images may overlap). -/
structure CollaredCobordism (H₁ H₂ : Type u) [TopologicalSpace H₁]
    [TopologicalSpace H₂] : Type (u + 1) where
  /-- Underlying carrier topological space of the cobordism. -/
  carrier : Type u
  /-- Topology on `CollaredCobordism.carrier`. -/
  [topologicalSpace : TopologicalSpace carrier]
  /-- Incoming (left) open collar $H_1 \times (0, 1) \to X$. -/
  leftCollar : OpenCollar H₁ carrier
  /-- Outgoing (right) open collar $H_2 \times (0, 1) \to X$. -/
  rightCollar : OpenCollar H₂ carrier

attribute [instance] CollaredCobordism.topologicalSpace

namespace CollaredCobordism

/-- Identity collared cobordism $(H \times (0, 1), \mathrm{id}_H, \mathrm{id}_H)$. -/
def id (H : Type u) [TopologicalSpace H] : CollaredCobordism H H :=
  ⟨H × OpenUnitInterval, .id H, .id H⟩

/-- The incoming collar of the identity cobordism on $H$ is `OpenCollar.id H`. -/
@[simp, grind =] theorem id_leftCollar (H : Type u) [TopologicalSpace H] :
    (CollaredCobordism.id H).leftCollar = OpenCollar.id H := rfl

/-- The outgoing collar of the identity cobordism on $H$ is `OpenCollar.id H`. -/
@[simp, grind =] theorem id_rightCollar (H : Type u) [TopologicalSpace H] :
    (CollaredCobordism.id H).rightCollar = OpenCollar.id H := rfl

variable {H₁ H₂ : Type u} [TopologicalSpace H₁] [TopologicalSpace H₂]

/-- Orientation-reversed cobordism $B^{\mathrm{rev}} = (X, R^{\mathrm{op}}, L^{\mathrm{op}})$. -/
def reverse (B : CollaredCobordism H₁ H₂) : CollaredCobordism H₂ H₁ :=
  ⟨B.carrier, B.rightCollar.dual, B.leftCollar.dual⟩

/-- The incoming collar of $B^{\mathrm{rev}}$ is the dual of $B$'s outgoing collar. -/
@[simp, grind =] theorem reverse_leftCollar (B : CollaredCobordism H₁ H₂) :
    B.reverse.leftCollar = B.rightCollar.dual := rfl

/-- The outgoing collar of $B^{\mathrm{rev}}$ is the dual of $B$'s incoming collar. -/
@[simp, grind =] theorem reverse_rightCollar (B : CollaredCobordism H₁ H₂) :
    B.reverse.rightCollar = B.leftCollar.dual := rfl

/-- Reversing orientation twice recovers $B$: $(B^{\mathrm{rev}})^{\mathrm{rev}} = B$. -/
@[simp, grind =] theorem reverse_reverse (B : CollaredCobordism H₁ H₂) :
    B.reverse.reverse = B := by cases B; dsimp [reverse]; simp

end CollaredCobordism

/-- Collar-preserving isomorphism $e \colon B_1 \xrightarrow{\sim} B_2$ between collared cobordisms,
given by a carrier homeomorphism commuting with both open collars. -/
structure CollaredCobordismIso {H₁ H₂ : Type u} [TopologicalSpace H₁] [TopologicalSpace H₂]
    (B₁ B₂ : CollaredCobordism H₁ H₂) : Type u where
  /-- Underlying homeomorphism between cobordism carrier spaces. -/
  toHomeomorph : B₁.carrier ≃ₜ B₂.carrier
  /-- Commutativity of `CollaredCobordismIso.toHomeomorph` with incoming left collars. -/
  leftCollar_comm : ∀ p : H₁ × OpenUnitInterval,
    toHomeomorph (B₁.leftCollar p) = B₂.leftCollar p
  /-- Commutativity of `CollaredCobordismIso.toHomeomorph` with outgoing right collars. -/
  rightCollar_comm : ∀ p : H₂ × OpenUnitInterval,
    toHomeomorph (B₁.rightCollar p) = B₂.rightCollar p

namespace CollaredCobordismIso
variable {H₁ H₂ : Type u} [TopologicalSpace H₁] [TopologicalSpace H₂]

/-- Two collar-preserving isomorphisms are equal if their underlying carrier homeomorphisms
coincide. -/
@[ext (iff := false)]
theorem ext {B₁ B₂ : CollaredCobordism H₁ H₂} {x y : CollaredCobordismIso B₁ B₂}
    (h : x.toHomeomorph = y.toHomeomorph) : x = y := by
  cases x; cases y; congr

/-- Two collar-preserving isomorphisms are equal iff their underlying carrier homeomorphisms
coincide. -/
theorem ext_iff {B₁ B₂ : CollaredCobordism H₁ H₂} {x y : CollaredCobordismIso B₁ B₂} :
    x = y ↔ x.toHomeomorph = y.toHomeomorph :=
  ⟨fun h ↦ h ▸ rfl, ext⟩

/-- Identity collar-preserving isomorphism on a collared cobordism. -/
def refl (B : CollaredCobordism H₁ H₂) : CollaredCobordismIso B B :=
  ⟨Homeomorph.refl B.carrier, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Inverse collar-preserving isomorphism of a `CollaredCobordismIso`. -/
def symm {B₁ B₂ : CollaredCobordism H₁ H₂} (e : CollaredCobordismIso B₁ B₂) :
    CollaredCobordismIso B₂ B₁ :=
  ⟨e.toHomeomorph.symm, fun p ↦ e.toHomeomorph.symm_apply_eq.mpr (e.leftCollar_comm p).symm,
    fun p ↦ e.toHomeomorph.symm_apply_eq.mpr (e.rightCollar_comm p).symm⟩

/-- Composition of two collar-preserving isomorphisms. -/
def trans {B₁ B₂ B₃ : CollaredCobordism H₁ H₂} (e₁ : CollaredCobordismIso B₁ B₂)
    (e₂ : CollaredCobordismIso B₂ B₃) : CollaredCobordismIso B₁ B₃ :=
  ⟨e₁.toHomeomorph.trans e₂.toHomeomorph,
    fun p ↦ by simp [e₁.leftCollar_comm p, e₂.leftCollar_comm p],
    fun p ↦ by simp [e₁.rightCollar_comm p, e₂.rightCollar_comm p]⟩

/-- Functorial transport of a collar-preserving isomorphism under `CollaredCobordism.reverse`. -/
def reverse {B₁ B₂ : CollaredCobordism H₁ H₂} (e : CollaredCobordismIso B₁ B₂) :
    CollaredCobordismIso B₁.reverse B₂.reverse :=
  ⟨e.toHomeomorph, fun p ↦ e.rightCollar_comm (p.1, OpenUnitInterval.symmHomeomorph p.2),
    fun p ↦ e.leftCollar_comm (p.1, OpenUnitInterval.symmHomeomorph p.2)⟩

end CollaredCobordismIso

/-- Amalgamation gluing relation on $X_1 \oplus X_2$ identifying $R_1(p)$ with $L_2(p)$. -/
def AmalgamationRel {H X₁ X₂ : Type u} [TopologicalSpace H] [TopologicalSpace X₁]
    [TopologicalSpace X₂] (R₁ : OpenCollar H X₁) (L₂ : OpenCollar H X₂) :
    (X₁ ⊕ X₂) → (X₁ ⊕ X₂) → Prop
  | .inl x, .inl x' => x = x'
  | .inr y, .inr y' => y = y'
  | .inl x, .inr y => ∃ p : H × OpenUnitInterval, R₁ p = x ∧ L₂ p = y
  | .inr y, .inl x => ∃ p : H × OpenUnitInterval, R₁ p = x ∧ L₂ p = y

/-- Equivalence setoid on $X_1 \oplus X_2$ induced by `AmalgamationRel`. -/
def amalgamationSetoid {H X₁ X₂ : Type u} [TopologicalSpace H] [TopologicalSpace X₁]
    [TopologicalSpace X₂] (R₁ : OpenCollar H X₁) (L₂ : OpenCollar H X₂) : Setoid (X₁ ⊕ X₂) where
  r := AmalgamationRel R₁ L₂
  iseqv := ⟨by rintro (x | y) <;> rfl,
    by rintro (x | y) (x' | y') h <;> [exact h.symm; exact h; exact h; exact h.symm],
    by
      rintro (x | y) (x' | y') (x'' | y'') h₁ h₂
      · exact h₁.trans h₂
      · rcases h₂ with ⟨p, hp₁, hp₂⟩; exact ⟨p, hp₁.trans h₁.symm, hp₂⟩
      · rcases h₁ with ⟨p, hp₁, hp₂⟩; rcases h₂ with ⟨q, hq₁, hq₂⟩
        cases L₂.injective (hp₂.trans hq₂.symm); exact hp₁.symm.trans hq₁
      · rcases h₁ with ⟨p, hp₁, hp₂⟩; exact ⟨p, hp₁, hp₂.trans h₂⟩
      · rcases h₁ with ⟨p, hp₁, hp₂⟩; exact ⟨p, hp₁.trans h₂, hp₂⟩
      · rcases h₁ with ⟨p, hp₁, hp₂⟩; rcases h₂ with ⟨q, hq₁, hq₂⟩
        cases R₁.injective (hp₁.trans hq₁.symm); exact hp₂.symm.trans hq₂
      · rcases h₂ with ⟨p, hp₁, hp₂⟩; exact ⟨p, hp₁, hp₂.trans h₁.symm⟩
      · exact h₁.trans h₂⟩

/-- Pushout amalgamation quotient $X_1 \sqcup_{H \times (0, 1)} X_2$ gluing $R_1$ to $L_2$. -/
def CollarAmalgamation {H X₁ X₂ : Type u} [TopologicalSpace H] [TopologicalSpace X₁]
    [TopologicalSpace X₂] (R₁ : OpenCollar H X₁) (L₂ : OpenCollar H X₂) : Type u :=
  Quotient (amalgamationSetoid R₁ L₂)

namespace CollarAmalgamation
variable {H X₁ X₂ : Type u} [TopologicalSpace H] [TopologicalSpace X₁] [TopologicalSpace X₂]
  (R₁ : OpenCollar H X₁) (L₂ : OpenCollar H X₂)

/-- Quotient topology on `CollarAmalgamation` inherited from $X_1 \oplus X_2$. -/
instance instTopologicalSpace : TopologicalSpace (CollarAmalgamation R₁ L₂) :=
  inferInstanceAs (TopologicalSpace (Quotient (amalgamationSetoid R₁ L₂)))

/-- Canonical first-summand map $\iota_1 \colon X_1 \to X_1 \sqcup_{H \times (0, 1)} X_2$. -/
def inl (x : X₁) : CollarAmalgamation R₁ L₂ := Quotient.mk (amalgamationSetoid R₁ L₂) (.inl x)

/-- Canonical second-summand map $\iota_2 \colon X_2 \to X_1 \sqcup_{H \times (0, 1)} X_2$. -/
def inr (y : X₂) : CollarAmalgamation R₁ L₂ := Quotient.mk (amalgamationSetoid R₁ L₂) (.inr y)

private lemma isQuotientMap_mk :
    Topology.IsQuotientMap (Quotient.mk (amalgamationSetoid R₁ L₂) :
      X₁ ⊕ X₂ → CollarAmalgamation R₁ L₂) := isQuotientMap_quot_mk

/-- Gluing identity $\iota_1(R_1(p)) = \iota_2(L_2(p))$ in `CollarAmalgamation R₁ L₂`. -/
@[simp, grind =] theorem inl_right_eq_inr_left (p : H × OpenUnitInterval) :
    inl R₁ L₂ (R₁ p) = inr R₁ L₂ (L₂ p) := Quotient.sound ⟨p, rfl, rfl⟩

/-- `CollarAmalgamation.inl` is continuous. -/
theorem continuous_inl : Continuous (inl R₁ L₂) :=
  (isQuotientMap_mk R₁ L₂).continuous.comp _root_.continuous_inl

/-- `CollarAmalgamation.inr` is continuous. -/
theorem continuous_inr : Continuous (inr R₁ L₂) :=
  (isQuotientMap_mk R₁ L₂).continuous.comp _root_.continuous_inr

/-- `CollarAmalgamation.inl` is injective. -/
theorem injective_inl : Function.Injective (inl R₁ L₂) := fun _ _ h ↦ Quotient.exact h

/-- `CollarAmalgamation.inr` is injective. -/
theorem injective_inr : Function.Injective (inr R₁ L₂) := fun _ _ h ↦ Quotient.exact h

/-- Overlap characterization: $\iota_1(x) = \iota_2(y) \iff \exists p,\; R_1(p) = x \wedge L_2(p) =
y$. -/
@[simp, grind =] theorem inl_eq_inr_iff {x : X₁} {y : X₂} :
    inl R₁ L₂ x = inr R₁ L₂ y ↔ ∃ p : H × OpenUnitInterval, R₁ p = x ∧ L₂ p = y :=
  ⟨fun h ↦ Quotient.exact h, fun h ↦ Quotient.sound h⟩

/-- The first summand inclusion $\iota_1$ is an open topological embedding. -/
theorem isOpenEmbedding_inl : Topology.IsOpenEmbedding (inl R₁ L₂) := by
  refine .of_continuous_injective_isOpenMap (continuous_inl R₁ L₂) (injective_inl R₁ L₂)
    fun U hU ↦ ((isQuotientMap_mk R₁ L₂).isCoinducing.isOpen_preimage
      (s := inl R₁ L₂ '' U)).mp (isOpen_sum_iff.mpr ⟨?_, ?_⟩)
  · convert hU using 1; exact Set.preimage_image_eq U (injective_inl R₁ L₂)
  · convert L₂.isOpenMap _ (hU.preimage R₁.continuous) using 1
    ext y; refine ⟨?_, fun ⟨p, hpU, hy⟩ ↦ hy ▸ ⟨R₁ p, hpU, inl_right_eq_inr_left R₁ L₂ p⟩⟩
    rintro ⟨x, hxU, heq⟩; rcases (inl_eq_inr_iff R₁ L₂).mp heq with ⟨p, rfl, rfl⟩
    exact ⟨p, hxU, rfl⟩

/-- The second summand inclusion $\iota_2$ is an open topological embedding. -/
theorem isOpenEmbedding_inr : Topology.IsOpenEmbedding (inr R₁ L₂) := by
  refine .of_continuous_injective_isOpenMap (continuous_inr R₁ L₂) (injective_inr R₁ L₂)
    fun V hV ↦ ((isQuotientMap_mk R₁ L₂).isCoinducing.isOpen_preimage
      (s := inr R₁ L₂ '' V)).mp (isOpen_sum_iff.mpr ⟨?_, ?_⟩)
  · convert R₁.isOpenMap _ (hV.preimage L₂.continuous) using 1
    ext x; refine ⟨?_, fun ⟨p, hpV, hx⟩ ↦ hx ▸ ⟨L₂ p, hpV, (inl_right_eq_inr_left R₁ L₂ p).symm⟩⟩
    rintro ⟨y, hyV, heq⟩; rcases (inl_eq_inr_iff R₁ L₂).mp heq.symm with ⟨p, rfl, rfl⟩
    exact ⟨p, hyV, rfl⟩
  · convert hV using 1; exact Set.preimage_image_eq V (injective_inr R₁ L₂)

/-- Universal pushout descent $\Phi(f_1, f_2) \colon X_1 \sqcup_{H \times (0, 1)} X_2 \to Z$. -/
def desc {Z : Type*} (f₁ : X₁ → Z) (f₂ : X₂ → Z)
    (hcompat : ∀ p : H × OpenUnitInterval, f₁ (R₁ p) = f₂ (L₂ p)) :
    CollarAmalgamation R₁ L₂ → Z :=
  Quotient.lift (Sum.elim f₁ f₂) (by
    rintro (x | y) (x' | y') h
    · exact congrArg f₁ h
    · rcases h with ⟨p, rfl, rfl⟩; exact hcompat p
    · rcases h with ⟨p, rfl, rfl⟩; exact (hcompat p).symm
    · exact congrArg f₂ h)

/-- Evaluating `CollarAmalgamation.desc` on `CollarAmalgamation.inl` recovers $f_1$. -/
@[simp, grind =] theorem desc_inl {Z : Type*} (f₁ : X₁ → Z) (f₂ : X₂ → Z)
    (hcompat : ∀ p : H × OpenUnitInterval, f₁ (R₁ p) = f₂ (L₂ p)) (x : X₁) :
    desc R₁ L₂ f₁ f₂ hcompat (inl R₁ L₂ x) = f₁ x := rfl

/-- Evaluating `CollarAmalgamation.desc` on `CollarAmalgamation.inr` recovers $f_2$. -/
@[simp, grind =] theorem desc_inr {Z : Type*} (f₁ : X₁ → Z) (f₂ : X₂ → Z)
    (hcompat : ∀ p : H × OpenUnitInterval, f₁ (R₁ p) = f₂ (L₂ p)) (y : X₂) :
    desc R₁ L₂ f₁ f₂ hcompat (inr R₁ L₂ y) = f₂ y := rfl

/-- Universal descent `CollarAmalgamation.desc` is continuous for continuous $f_1, f_2$. -/
theorem continuous_desc {Z : Type*} [TopologicalSpace Z] {f₁ : X₁ → Z} {f₂ : X₂ → Z}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hcompat : ∀ p : H × OpenUnitInterval, f₁ (R₁ p) = f₂ (L₂ p)) :
    Continuous (desc R₁ L₂ f₁ f₂ hcompat) :=
  (isQuotientMap_mk R₁ L₂).continuous_iff.mpr (continuous_sum_dom.mpr ⟨hf₁, hf₂⟩)

end CollarAmalgamation

namespace CollaredCobordism
variable {H₁ H₂ H₃ H₄ : Type u} [TopologicalSpace H₁] [TopologicalSpace H₂]
  [TopologicalSpace H₃] [TopologicalSpace H₄]

/-- Amalgamated composition $B_1 \circ B_2$ gluing $B_1$'s outgoing collar to $B_2$'s incoming
collar. -/
def comp (B₁ : CollaredCobordism H₁ H₂) (B₂ : CollaredCobordism H₂ H₃) :
    CollaredCobordism H₁ H₃ where
  carrier := CollarAmalgamation B₁.rightCollar B₂.leftCollar
  leftCollar :=
    B₁.leftCollar.postcomp (CollarAmalgamation.isOpenEmbedding_inl B₁.rightCollar B₂.leftCollar)
  rightCollar :=
    B₂.rightCollar.postcomp (CollarAmalgamation.isOpenEmbedding_inr B₁.rightCollar B₂.leftCollar)

/-- The incoming collar of $B_1 \circ B_2$ evaluates via $\iota_1 \circ L_1$. -/
@[simp, grind =] theorem comp_leftCollar_apply (B₁ : CollaredCobordism H₁ H₂)
    (B₂ : CollaredCobordism H₂ H₃) (p : H₁ × OpenUnitInterval) :
    (B₁.comp B₂).leftCollar p =
      CollarAmalgamation.inl B₁.rightCollar B₂.leftCollar (B₁.leftCollar p) := rfl

/-- The outgoing collar of $B_1 \circ B_2$ evaluates via $\iota_2 \circ R_2$. -/
@[simp, grind =] theorem comp_rightCollar_apply (B₁ : CollaredCobordism H₁ H₂)
    (B₂ : CollaredCobordism H₂ H₃) (p : H₃ × OpenUnitInterval) :
    (B₁.comp B₂).rightCollar p =
      CollarAmalgamation.inr B₁.rightCollar B₂.leftCollar (B₂.rightCollar p) := rfl

/-- Canonical left unit isomorphism $\mathrm{Id}_{H_1} \circ B \xrightarrow{\sim} B$. -/
def idCompIso (B : CollaredCobordism H₁ H₂) :
    CollaredCobordismIso ((CollaredCobordism.id H₁).comp B) B where
  toHomeomorph :=
    { toFun := CollarAmalgamation.desc (OpenCollar.id H₁) B.leftCollar B.leftCollar _root_.id
        fun _ ↦ rfl
      invFun := CollarAmalgamation.inr (OpenCollar.id H₁) B.leftCollar
      left_inv := Quotient.ind fun s ↦ by
        rcases s with p | y
        · exact (CollarAmalgamation.inl_right_eq_inr_left (OpenCollar.id H₁) B.leftCollar p).symm
        · rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        CollarAmalgamation.continuous_desc _ _ B.leftCollar.continuous continuous_id _
      continuous_invFun := CollarAmalgamation.continuous_inr _ _ }
  leftCollar_comm _ := rfl
  rightCollar_comm _ := rfl

/-- Canonical right unit isomorphism $B \circ \mathrm{Id}_{H_2} \xrightarrow{\sim} B$. -/
def compIdIso (B : CollaredCobordism H₁ H₂) :
    CollaredCobordismIso (B.comp (CollaredCobordism.id H₂)) B where
  toHomeomorph :=
    { toFun := CollarAmalgamation.desc B.rightCollar (OpenCollar.id H₂) _root_.id B.rightCollar
        fun _ ↦ rfl
      invFun := CollarAmalgamation.inl B.rightCollar (OpenCollar.id H₂)
      left_inv := Quotient.ind fun s ↦ by
        rcases s with x | p
        · rfl
        · exact CollarAmalgamation.inl_right_eq_inr_left B.rightCollar (OpenCollar.id H₂) p
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        CollarAmalgamation.continuous_desc _ _ continuous_id B.rightCollar.continuous _
      continuous_invFun := CollarAmalgamation.continuous_inl _ _ }
  leftCollar_comm _ := rfl
  rightCollar_comm _ := rfl

/-- Canonical isomorphism $(\mathrm{Id}_H)^{\mathrm{rev}} \xrightarrow{\sim} \mathrm{Id}_H$. -/
def idReverseIso (H : Type u) [TopologicalSpace H] :
    CollaredCobordismIso (CollaredCobordism.id H).reverse (CollaredCobordism.id H) :=
  ⟨(Homeomorph.refl H).prodCongr OpenUnitInterval.symmHomeomorph,
    fun p ↦ Prod.ext rfl (OpenUnitInterval.symmHomeomorph_symmHomeomorph p.2),
    fun p ↦ Prod.ext rfl (OpenUnitInterval.symmHomeomorph_symmHomeomorph p.2)⟩

/-- Canonical reversal anti-isomorphism $(B_1 \circ B_2)^{\mathrm{rev}} \xrightarrow{\sim}
B_2^{\mathrm{rev}} \circ B_1^{\mathrm{rev}}$. -/
def compReverseIso (B₁ : CollaredCobordism H₁ H₂) (B₂ : CollaredCobordism H₂ H₃) :
    CollaredCobordismIso (B₁.comp B₂).reverse (B₂.reverse.comp B₁.reverse) where
  toHomeomorph :=
    { toFun := CollarAmalgamation.desc B₁.rightCollar B₂.leftCollar
        (CollarAmalgamation.inr B₂.leftCollar.dual B₁.rightCollar.dual)
        (CollarAmalgamation.inl B₂.leftCollar.dual B₁.rightCollar.dual) fun p ↦ by
          have h := CollarAmalgamation.inl_right_eq_inr_left B₂.leftCollar.dual B₁.rightCollar.dual
            (p.1, OpenUnitInterval.symmHomeomorph p.2)
          simp only [OpenCollar.dual_apply, OpenUnitInterval.symmHomeomorph_symmHomeomorph] at h
          exact h.symm
      invFun := CollarAmalgamation.desc B₂.leftCollar.dual B₁.rightCollar.dual
        (CollarAmalgamation.inr B₁.rightCollar B₂.leftCollar)
        (CollarAmalgamation.inl B₁.rightCollar B₂.leftCollar) fun p ↦
          (CollarAmalgamation.inl_right_eq_inr_left B₁.rightCollar B₂.leftCollar
            (p.1, OpenUnitInterval.symmHomeomorph p.2)).symm
      left_inv := fun z ↦ by
        induction z using Quotient.ind with | _ s => rcases s with x | y <;> rfl
      right_inv := fun z ↦ by
        induction z using Quotient.ind with | _ s => rcases s with y | x <;> rfl
      continuous_toFun := CollarAmalgamation.continuous_desc _ _
        (CollarAmalgamation.continuous_inr _ _) (CollarAmalgamation.continuous_inl _ _) _
      continuous_invFun := CollarAmalgamation.continuous_desc _ _
        (CollarAmalgamation.continuous_inr _ _) (CollarAmalgamation.continuous_inl _ _) _ }
  leftCollar_comm _ := rfl
  rightCollar_comm _ := rfl

/-- Canonical associator $(B_1 \circ B_2) \circ B_3 \simeq B_1 \circ (B_2 \circ B_3)$. -/
def compAssocIso (B₁ : CollaredCobordism H₁ H₂) (B₂ : CollaredCobordism H₂ H₃)
    (B₃ : CollaredCobordism H₃ H₄) :
    CollaredCobordismIso ((B₁.comp B₂).comp B₃) (B₁.comp (B₂.comp B₃)) := by
  let f₁₂ : (B₁.comp B₂).carrier → (B₁.comp (B₂.comp B₃)).carrier :=
    CollarAmalgamation.desc B₁.rightCollar B₂.leftCollar
      (CollarAmalgamation.inl B₁.rightCollar (B₂.comp B₃).leftCollar)
      (fun x ↦ CollarAmalgamation.inr B₁.rightCollar (B₂.comp B₃).leftCollar
        (CollarAmalgamation.inl B₂.rightCollar B₃.leftCollar x))
      fun p ↦ CollarAmalgamation.inl_right_eq_inr_left B₁.rightCollar (B₂.comp B₃).leftCollar p
  have hf₁₂ : Continuous f₁₂ := CollarAmalgamation.continuous_desc _ _
    (CollarAmalgamation.continuous_inl _ _)
    ((CollarAmalgamation.continuous_inr _ _).comp (CollarAmalgamation.continuous_inl _ _)) _
  let fwd : ((B₁.comp B₂).comp B₃).carrier → (B₁.comp (B₂.comp B₃)).carrier :=
    CollarAmalgamation.desc (B₁.comp B₂).rightCollar B₃.leftCollar f₁₂
      (fun z ↦ CollarAmalgamation.inr B₁.rightCollar (B₂.comp B₃).leftCollar
        (CollarAmalgamation.inr B₂.rightCollar B₃.leftCollar z))
      fun q ↦ congrArg (CollarAmalgamation.inr B₁.rightCollar (B₂.comp B₃).leftCollar)
        (CollarAmalgamation.inl_right_eq_inr_left B₂.rightCollar B₃.leftCollar q)
  have hfwd : Continuous fwd := CollarAmalgamation.continuous_desc _ _ hf₁₂
    ((CollarAmalgamation.continuous_inr _ _).comp (CollarAmalgamation.continuous_inr _ _)) _
  let g₂₃ : CollarAmalgamation B₂.rightCollar B₃.leftCollar →
      CollarAmalgamation (B₁.comp B₂).rightCollar B₃.leftCollar :=
    CollarAmalgamation.desc B₂.rightCollar B₃.leftCollar
      (fun y ↦ CollarAmalgamation.inl (B₁.comp B₂).rightCollar B₃.leftCollar
        (CollarAmalgamation.inr B₁.rightCollar B₂.leftCollar y))
      (CollarAmalgamation.inr (B₁.comp B₂).rightCollar B₃.leftCollar)
      fun q ↦ CollarAmalgamation.inl_right_eq_inr_left (B₁.comp B₂).rightCollar B₃.leftCollar q
  have hg₂₃ : Continuous g₂₃ := CollarAmalgamation.continuous_desc _ _
    ((CollarAmalgamation.continuous_inl _ _).comp (CollarAmalgamation.continuous_inr _ _))
    (CollarAmalgamation.continuous_inr _ _) _
  let bwd : CollarAmalgamation B₁.rightCollar (B₂.comp B₃).leftCollar →
      CollarAmalgamation (B₁.comp B₂).rightCollar B₃.leftCollar :=
    CollarAmalgamation.desc B₁.rightCollar (B₂.comp B₃).leftCollar
      (fun x ↦ CollarAmalgamation.inl (B₁.comp B₂).rightCollar B₃.leftCollar
        (CollarAmalgamation.inl B₁.rightCollar B₂.leftCollar x)) g₂₃
      fun p ↦ congrArg (CollarAmalgamation.inl (B₁.comp B₂).rightCollar B₃.leftCollar)
        (CollarAmalgamation.inl_right_eq_inr_left B₁.rightCollar B₂.leftCollar p)
  have hbwd : Continuous bwd :=
    CollarAmalgamation.continuous_desc B₁.rightCollar (B₂.comp B₃).leftCollar
      ((CollarAmalgamation.continuous_inl (B₁.comp B₂).rightCollar B₃.leftCollar).comp
        (CollarAmalgamation.continuous_inl B₁.rightCollar B₂.leftCollar)) hg₂₃ _
  exact
    { toHomeomorph :=
        { toFun := fwd
          invFun := bwd
          left_inv := fun z ↦ by
            induction z using Quotient.ind with
            | _ s =>
              rcases s with w | z₃
              · induction w using Quotient.ind with | _ t => rcases t with x₁ | x₂ <;> rfl
              · rfl
          right_inv := fun z ↦ by
            induction z using Quotient.ind with
            | _ s =>
              rcases s with x₁ | w
              · rfl
              · induction w using Quotient.ind with | _ t => rcases t with x₂ | z₃ <;> rfl
          continuous_toFun := hfwd
          continuous_invFun := hbwd }
      leftCollar_comm := fun _ ↦ rfl
      rightCollar_comm := fun _ ↦ rfl }

end CollaredCobordism

namespace CollaredCobordismIso
variable {H₁ H₂ H₃ : Type u} [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace H₃]

/-- Composition congruence of `CollaredCobordism.comp` along collar-preserving isomorphisms. -/
def compCongr {B₁ B₁' : CollaredCobordism H₁ H₂} {B₂ B₂' : CollaredCobordism H₂ H₃}
    (e₁ : CollaredCobordismIso B₁ B₁') (e₂ : CollaredCobordismIso B₂ B₂') :
    CollaredCobordismIso (B₁.comp B₂) (B₁'.comp B₂') where
  toHomeomorph :=
    { toFun := CollarAmalgamation.desc B₁.rightCollar B₂.leftCollar
        (fun x ↦ CollarAmalgamation.inl B₁'.rightCollar B₂'.leftCollar (e₁.toHomeomorph x))
        (fun y ↦ CollarAmalgamation.inr B₁'.rightCollar B₂'.leftCollar (e₂.toHomeomorph y))
        fun p ↦ by
          rw [e₁.rightCollar_comm p, e₂.leftCollar_comm p]
          exact CollarAmalgamation.inl_right_eq_inr_left _ _ p
      invFun := CollarAmalgamation.desc B₁'.rightCollar B₂'.leftCollar
        (fun x ↦ CollarAmalgamation.inl B₁.rightCollar B₂.leftCollar (e₁.symm.toHomeomorph x))
        (fun y ↦ CollarAmalgamation.inr B₁.rightCollar B₂.leftCollar (e₂.symm.toHomeomorph y))
        fun p ↦ by
          rw [e₁.symm.rightCollar_comm p, e₂.symm.leftCollar_comm p]
          exact CollarAmalgamation.inl_right_eq_inr_left _ _ p
      left_inv := Quotient.ind fun s ↦ by
        rcases s with x | y
        · exact congrArg (CollarAmalgamation.inl _ _) (e₁.toHomeomorph.symm_apply_apply x)
        · exact congrArg (CollarAmalgamation.inr _ _) (e₂.toHomeomorph.symm_apply_apply y)
      right_inv := Quotient.ind fun s ↦ by
        rcases s with x | y
        · exact congrArg (CollarAmalgamation.inl _ _) (e₁.toHomeomorph.apply_symm_apply x)
        · exact congrArg (CollarAmalgamation.inr _ _) (e₂.toHomeomorph.apply_symm_apply y)
      continuous_toFun := CollarAmalgamation.continuous_desc _ _
        ((CollarAmalgamation.continuous_inl _ _).comp e₁.toHomeomorph.continuous)
        ((CollarAmalgamation.continuous_inr _ _).comp e₂.toHomeomorph.continuous) _
      continuous_invFun := CollarAmalgamation.continuous_desc _ _
        ((CollarAmalgamation.continuous_inl _ _).comp e₁.toHomeomorph.continuous_symm)
        ((CollarAmalgamation.continuous_inr _ _).comp e₂.toHomeomorph.continuous_symm) _ }
  leftCollar_comm p := congrArg (CollarAmalgamation.inl _ _) (e₁.leftCollar_comm p)
  rightCollar_comm p := congrArg (CollarAmalgamation.inr _ _) (e₂.rightCollar_comm p)

end CollaredCobordismIso

/-- Equivalence setoid on `CollaredCobordism H₁ H₂` identifying cobordisms linked by a
`CollaredCobordismIso`. -/
def collaredCobordismSetoid (H₁ H₂ : Type u) [TopologicalSpace H₁] [TopologicalSpace H₂] :
    Setoid (CollaredCobordism H₁ H₂) where
  r B₁ B₂ := Nonempty (CollaredCobordismIso B₁ B₂)
  iseqv := ⟨fun B ↦ ⟨.refl B⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Object type of the category $\mathcal{C}\mathrm{ob}$ of collared cobordisms. -/
structure CollaredCobordismCat : Type (u + 1) where
  /-- Underlying topological cross-section type. -/
  carrier : Type u
  /-- Topology on `CollaredCobordismCat.carrier`. -/
  [topologicalSpace : TopologicalSpace carrier]

attribute [instance] CollaredCobordismCat.topologicalSpace

namespace CollaredCobordismCat

/-- Coercion from an object of `CollaredCobordismCat` to its underlying topological space. -/
instance instCoeSort : CoeSort CollaredCobordismCat.{u} (Type u) := ⟨CollaredCobordismCat.carrier⟩

/-- Bundles a topological space $H$ as an object of `CollaredCobordismCat`. -/
def of (H : Type u) [TopologicalSpace H] : CollaredCobordismCat.{u} := ⟨H⟩

/-- Composition of isomorphism classes of collared cobordisms by pushout amalgamation. -/
def compQuot {X Y Z : CollaredCobordismCat.{u}} :
    Quotient (collaredCobordismSetoid X Y) → Quotient (collaredCobordismSetoid Y Z) →
      Quotient (collaredCobordismSetoid X Z) :=
  Quotient.map₂ CollaredCobordism.comp fun _ _ ⟨e₁⟩ _ _ ⟨e₂⟩ ↦ ⟨e₁.compCongr e₂⟩

/-- Category structure on `CollaredCobordismCat` with isomorphism classes of collared cobordisms
as morphisms. -/
instance instCategory : CategoryTheory.SmallCategory CollaredCobordismCat.{u} where
  Hom X Y := Quotient (collaredCobordismSetoid X Y)
  id X := Quotient.mk (collaredCobordismSetoid X X) (CollaredCobordism.id X)
  comp := compQuot
  id_comp := Quotient.ind fun B ↦ Quotient.sound ⟨B.idCompIso⟩
  comp_id := Quotient.ind fun B ↦ Quotient.sound ⟨B.compIdIso⟩
  assoc := Quotient.ind fun B₁ ↦ Quotient.ind fun B₂ ↦ Quotient.ind fun B₃ ↦
    Quotient.sound ⟨CollaredCobordism.compAssocIso B₁ B₂ B₃⟩

end CollaredCobordismCat

namespace CollaredCobordism
open CategoryTheory

/-- Morphism $[B] \colon H_1 \to H_2$ in `CollaredCobordismCat` represented by $B$. -/
def toHom {H₁ H₂ : Type u} [TopologicalSpace H₁] [TopologicalSpace H₂]
    (B : CollaredCobordism H₁ H₂) : CollaredCobordismCat.of H₁ ⟶ CollaredCobordismCat.of H₂ :=
  Quotient.mk (collaredCobordismSetoid H₁ H₂) B

/-- Endomorphism $[B] \in \mathrm{End}_{\mathcal{C}\mathrm{ob}}(H)$ represented by $B \colon H \to
H$. -/
def toEnd {H : Type u} [TopologicalSpace H] (B : CollaredCobordism H H) :
    CategoryTheory.End (CollaredCobordismCat.of H) := .of B.toHom

/-- The underlying morphism of $B$'s endomorphism class `B.toEnd` is `B.toHom`. -/
@[simp, grind =] theorem toEnd_asHom {H : Type u} [TopologicalSpace H]
    (B : CollaredCobordism H H) : B.toEnd.asHom = B.toHom := rfl

/-- The identity cobordism on $H$ represents the identity morphism in `CollaredCobordismCat`. -/
@[simp, grind =] theorem toHom_id (H : Type u) [TopologicalSpace H] :
    (CollaredCobordism.id H).toHom = 𝟙 (CollaredCobordismCat.of H) := rfl

/-- Amalgamated composition represents categorical composition in `CollaredCobordismCat`. -/
@[simp, grind =] theorem toHom_comp {H₁ H₂ H₃ : Type u} [TopologicalSpace H₁]
    [TopologicalSpace H₂] [TopologicalSpace H₃] (B₁ : CollaredCobordism H₁ H₂)
    (B₂ : CollaredCobordism H₂ H₃) : (B₁.comp B₂).toHom = B₁.toHom ≫ B₂.toHom := rfl

/-- Two collared cobordisms represent equal morphisms iff they are collar-isomorphic. -/
theorem toHom_eq_iff {H₁ H₂ : Type u} [TopologicalSpace H₁] [TopologicalSpace H₂]
    {B₁ B₂ : CollaredCobordism H₁ H₂} :
    B₁.toHom = B₂.toHom ↔ Nonempty (CollaredCobordismIso B₁ B₂) := Quotient.eq

/-- Two self-cobordisms represent equal endomorphisms iff they are collar-isomorphic. -/
theorem toEnd_eq_iff {H : Type u} [TopologicalSpace H] {B₁ B₂ : CollaredCobordism H H} :
    B₁.toEnd = B₂.toEnd ↔ Nonempty (CollaredCobordismIso B₁ B₂) :=
  (CategoryTheory.End.ext_iff).trans toHom_eq_iff

/-- Iterated $n$-fold amalgamated composition $B^{\circ n}$ ($B^{\circ 0} = \mathrm{Id}_H$,
$B^{\circ (n + 1)} = B^{\circ n} \circ B$). -/
def iterComp {H : Type u} [TopologicalSpace H] (B : CollaredCobordism H H) :
    ℕ → CollaredCobordism H H
  | 0 => .id H
  | n + 1 => (B.iterComp n).comp B

/-- The $0$-fold iterated composition of $B$ is the identity cobordism on $H$. -/
@[simp, grind =] theorem iterComp_zero {H : Type u} [TopologicalSpace H]
    (B : CollaredCobordism H H) : B.iterComp 0 = .id H := rfl

/-- The $(n + 1)$-fold iterated composition of $B$ is $B^{\circ n} \circ B$. -/
@[simp, grind =] theorem iterComp_succ {H : Type u} [TopologicalSpace H]
    (B : CollaredCobordism H H) (n : ℕ) : B.iterComp (n + 1) = (B.iterComp n).comp B := rfl

/-- Every endomorphism cobordism $B \colon H \to H$ satisfies $[B^{\circ n}] = [B]^n$ in
$\mathrm{End}_{\mathcal{C}\mathrm{ob}}(H)$. -/
@[simp, grind =] theorem toEnd_iterComp {H : Type u} [TopologicalSpace H]
    (B : CollaredCobordism H H) (n : ℕ) : (B.iterComp n).toEnd = B.toEnd ^ n := by
  induction n with
  | zero => ext; simp
  | succ n ih => rw [pow_succ' B.toEnd n, ← ih]; ext; rfl

end CollaredCobordism

namespace CollaredCobordismCat
open CategoryTheory

/-- Contravariant dagger involution $[B]^\dagger = [B^{\mathrm{rev}}]$ in `CollaredCobordismCat`. -/
def reverse {X Y : CollaredCobordismCat.{u}} (f : X ⟶ Y) : Y ⟶ X :=
  Quotient.map (sa := collaredCobordismSetoid X Y) (sb := collaredCobordismSetoid Y X)
    CollaredCobordism.reverse (fun _ _ ⟨e⟩ ↦ ⟨e.reverse⟩) f

/-- Orientation reversal on `CollaredCobordismCat` sends $[B]$ to $[B^{\mathrm{rev}}]$. -/
@[simp, grind =] theorem reverse_toHom {H₁ H₂ : Type u} [TopologicalSpace H₁]
    [TopologicalSpace H₂] (B : CollaredCobordism H₁ H₂) : reverse B.toHom = B.reverse.toHom := rfl

/-- Orientation reversal fixes identity morphisms: $[\mathrm{Id}_H]^\dagger = [\mathrm{Id}_H]$. -/
@[simp, grind =] theorem reverse_id (X : CollaredCobordismCat.{u}) : reverse (𝟙 X) = 𝟙 X :=
  Quotient.sound ⟨CollaredCobordism.idReverseIso X⟩

/-- Orientation reversal is contravariant: $(f \circ g)^\dagger = g^\dagger \circ f^\dagger$. -/
@[simp, grind =] theorem reverse_comp {X Y Z : CollaredCobordismCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    reverse (f ≫ g) = reverse g ≫ reverse f :=
  Quotient.ind₂ (fun B₁ B₂ ↦ Quotient.sound ⟨CollaredCobordism.compReverseIso B₁ B₂⟩) f g

/-- Orientation reversal is involutive: $(f^\dagger)^\dagger = f$. -/
@[simp, grind =] theorem reverse_reverse {X Y : CollaredCobordismCat.{u}} (f : X ⟶ Y) :
    reverse (reverse f) = f := by
  induction f using Quotient.ind with
  | _ B => exact congrArg (Quotient.mk (collaredCobordismSetoid X Y)) B.reverse_reverse

end CollaredCobordismCat

namespace CollaredCobordism

/-- Subspace collared cobordism $(U, L|^U, R|^U)$ supported on an open subset $U \subseteq W$. -/
def ofOpenSubspace {W H₁ H₂ : Type u} [TopologicalSpace W] [TopologicalSpace H₁]
    [TopologicalSpace H₂] (U : Set W) (hU : IsOpen U) (L : OpenCollar H₁ W)
    (hL : Set.range L ⊆ U) (R : OpenCollar H₂ W) (hR : Set.range R ⊆ U) :
    CollaredCobordism H₁ H₂ where
  carrier := U
  leftCollar := L.codRestrict hU hL
  rightCollar := R.codRestrict hU hR

/-- Homeomorphism identifying $U_1 \sqcup_{H_2 \times (0, 1)} U_2$ with $W$ when open subsets
$U_1, U_2 \subseteq W$ cover $W$ and $\mathrm{im}(M) = U_1 \cap U_2$. -/
noncomputable def subspaceAmalgamationHomeomorph {W H₂ : Type u} [TopologicalSpace W]
    [TopologicalSpace H₂] {U₁ U₂ : Set W} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hcov : U₁ ∪ U₂ = Set.univ) (M : OpenCollar H₂ W) (hM : Set.range M = U₁ ∩ U₂) :
    CollarAmalgamation (M.codRestrict hU₁ (hM.subset.trans Set.inter_subset_left))
      (M.codRestrict hU₂ (hM.subset.trans Set.inter_subset_right)) ≃ₜ W := by
  let M₁ := M.codRestrict hU₁ (hM.subset.trans Set.inter_subset_left)
  let M₂ := M.codRestrict hU₂ (hM.subset.trans Set.inter_subset_right)
  let φ : CollarAmalgamation M₁ M₂ → W :=
    CollarAmalgamation.desc M₁ M₂ Subtype.val Subtype.val fun _ ↦ rfl
  have hcont : Continuous φ :=
    CollarAmalgamation.continuous_desc M₁ M₂ continuous_subtype_val continuous_subtype_val _
  have hinj : Function.Injective φ := Quotient.ind₂ fun s₁ s₂ heq ↦ by
    rcases s₁ with ⟨w₁, hw₁⟩ | ⟨w₁, hw₁⟩ <;> rcases s₂ with ⟨w₂, hw₂⟩ | ⟨w₂, hw₂⟩
    · exact congrArg (CollarAmalgamation.inl M₁ M₂) (Subtype.ext heq)
    · dsimp [φ] at heq; subst heq
      rcases hM.symm.subset ⟨hw₁, hw₂⟩ with ⟨p, hp⟩
      exact Quotient.sound ⟨p, Subtype.ext hp, Subtype.ext hp⟩
    · dsimp [φ] at heq; subst heq
      rcases hM.symm.subset ⟨hw₂, hw₁⟩ with ⟨p, hp⟩
      exact Quotient.sound ⟨p, Subtype.ext hp, Subtype.ext hp⟩
    · exact congrArg (CollarAmalgamation.inr M₁ M₂) (Subtype.ext heq)
  have hsurj : Function.Surjective φ := fun w ↦ by
    rcases (hcov ▸ Set.mem_univ w : w ∈ U₁ ∪ U₂) with hw₁ | hw₂
    · exact ⟨CollarAmalgamation.inl M₁ M₂ ⟨w, hw₁⟩, rfl⟩
    · exact ⟨CollarAmalgamation.inr M₁ M₂ ⟨w, hw₂⟩, rfl⟩
  have hopen : IsOpenMap φ := fun V hV ↦ by
    have himg : φ '' V = Subtype.val '' (CollarAmalgamation.inl M₁ M₂ ⁻¹' V) ∪
        Subtype.val '' (CollarAmalgamation.inr M₁ M₂ ⁻¹' V) := by
      ext w; refine ⟨?_, ?_⟩
      · rintro ⟨z, hzV, rfl⟩
        induction z using Quotient.ind with
        | _ s =>
          rcases s with u₁ | u₂
          · exact Or.inl ⟨u₁, hzV, rfl⟩
          · exact Or.inr ⟨u₂, hzV, rfl⟩
      · rintro (⟨u₁, hu₁, rfl⟩ | ⟨u₂, hu₂, rfl⟩)
        · exact ⟨CollarAmalgamation.inl M₁ M₂ u₁, hu₁, rfl⟩
        · exact ⟨CollarAmalgamation.inr M₁ M₂ u₂, hu₂, rfl⟩
    rw [himg]
    have h₁ := hU₁.isOpenMap_subtype_val _ (hV.preimage (CollarAmalgamation.continuous_inl M₁ M₂))
    exact h₁.union
      (hU₂.isOpenMap_subtype_val _ (hV.preimage (CollarAmalgamation.continuous_inr M₁ M₂)))
  exact (Equiv.ofBijective φ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hcont hopen

/-- Open-cover subspace amalgamation recognition: $B_{U_1} \circ B_{U_2} \xrightarrow{\sim}
(W, L, R)$ when $U_1 \cup U_2 = W$ and $\mathrm{im}(M) = U_1 \cap U_2$. -/
noncomputable def subspaceCompIso {W H₁ H₂ H₃ : Type u} [TopologicalSpace W]
    [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace H₃]
    {U₁ U₂ : Set W} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hcov : U₁ ∪ U₂ = Set.univ)
    (L : OpenCollar H₁ W) (hL : Set.range L ⊆ U₁) (M : OpenCollar H₂ W) (hM : Set.range M = U₁ ∩ U₂)
    (R : OpenCollar H₃ W) (hR : Set.range R ⊆ U₂) :
    CollaredCobordismIso
      ((ofOpenSubspace U₁ hU₁ L hL M (hM.subset.trans Set.inter_subset_left)).comp
        (ofOpenSubspace U₂ hU₂ M (hM.subset.trans Set.inter_subset_right) R hR))
      ⟨W, L, R⟩ where
  toHomeomorph := subspaceAmalgamationHomeomorph hU₁ hU₂ hcov M hM
  leftCollar_comm _ := rfl
  rightCollar_comm _ := rfl

end CollaredCobordism
end CollaredCobordisms
