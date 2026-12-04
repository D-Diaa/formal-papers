module

public import PaperLib.Algebra.Group.OmegaGroup.Basic
public import Mathlib.Algebra.Ring.BooleanRing

/-!
# $T^*$-Representations of $\Omega$-Groups, Effective Actions, and Morphisms

This module formalizes $T^*$-representations of $\Omega$-groups (`IsOmegaGroupRepresentation`,
`OmegaGroupRepresentation`) over pairs of first-order languages $(\mathcal{L}_1, \mathcal{L}_2)$,
effective action maps and representations (`OmegaGroupRepresentation.IsEffectiveMap`,
`OmegaGroupRepresentation.IsEffective`), intertwining morphisms of representations
(`OmegaGroupRepresentation.IsMorphism`), left and right zero/negation/subtraction/scalar-multiple
laws, the non-Abelian bilinear difference decomposition, pointwise and map-space function
extensions (`OmegaGroupRepresentation.extendMap`, `OmegaGroupRepresentation.mapSpace`) together
with preservation and equivalence of effectiveness, and canonical constructions and separation
witnesses over `FirstOrder.Language.empty` and `mulLanguage` on the infinite Boolean ring
`AsBoolRing (Set ℕ)`.

## Main declarations

- `IsOmegaGroupRepresentation`: unbundled $T^*$-representation predicate on two-argument action
  maps $A_1 \to A_2 \to A_2$ over $(\mathcal{L}_1, \mathcal{L}_2)$.
- `OmegaGroupRepresentation`: bundled $T^*$-representation of $A_1$ in $A_2$ over
  $(\mathcal{L}_1, \mathcal{L}_2)$ with left/right additivity and operator-compatibility laws.
- `OmegaGroupRepresentation.IsEffectiveMap`, `OmegaGroupRepresentation.IsEffective`: effectiveness
  predicates for unbundled action maps and bundled $T^*$-representations.
- `OmegaGroupRepresentation.extendMap`, `OmegaGroupRepresentation.mapSpace`: pointwise and
  coordinatewise function-space extensions of a $T^*$-representation, with effectiveness
  characterizations `OmegaGroupRepresentation.isEffective_extendMap_iff` and
  `OmegaGroupRepresentation.isEffective_mapSpace_iff`.
- `OmegaGroupRepresentation.IsMorphism`: $\mathcal{L}_1$-compatible intertwining morphisms between
  bundled $T^*$-representations.
- `OmegaGroupRepresentation.sub_apply_eq_add_sub`: bilinear difference identity
  $f(c_1)(c_2) - f(a_1)(a_2) = f(c_1 - a_1)(c_2) + f(a_1)(c_2 - a_2)$ on arbitrary (not
  necessarily Abelian) additive groups $A_1, A_2$.
- `OmegaGroupRepresentation.mulLeftBooleanRing`,
  `OmegaGroupRepresentation.doublePreimageOmegaGroupHom`: effective left-multiplication
  representation on a Boolean ring and non-identity preimage endomorphism on `AsBoolRing (Set ℕ)`.
-/

public section

section UnbundledRepresentations

open PaperLib _root_.FirstOrder

universe u₁ v₁ u₂ v₂ w₁ w₂ w₅

variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {A₁ : Type w₁} {A₂ : Type w₂}
  [Add A₁] [Add A₂] [Language.Structure L₁ A₁] [Language.Structure L₁ A₂] [Language.Structure L₂ A₂]

variable (L₁ L₂) in
/-- Predicate (`IsOmegaGroupRepresentation L₁ L₂ f`) stating that a two-argument action map
$f \colon A_1 \to A_2 \to A_2$ is a *$T^*$-representation* over $(\mathcal{L}_1, \mathcal{L}_2)$:
additive and $\mathcal{L}_1$-compatible in its first argument, and additive and
$\mathcal{L}_2$-compatible in its second argument. -/
def IsOmegaGroupRepresentation (f : A₁ → A₂ → A₂) : Prop :=
  (∀ (a₁ b₁ : A₁) (a₂ : A₂), f (a₁ + b₁) a₂ = f a₁ a₂ + f b₁ a₂) ∧
  (∀ ⦃n : ℕ⦄ (ω₁ : L₁.Functions n) (a₁ : Fin n → A₁) (a₂ : A₂),
    f (Language.Structure.funMap ω₁ a₁) a₂ =
      Language.Structure.funMap ω₁ (fun i ↦ f (a₁ i) a₂)) ∧
  (∀ (a₁ : A₁) (a₂ b₂ : A₂), f a₁ (a₂ + b₂) = f a₁ a₂ + f a₁ b₂) ∧
  ∀ (a₁ : A₁) ⦃n : ℕ⦄ (ω₂ : L₂.Functions n) (a₂ : Fin n → A₂),
    f a₁ (Language.Structure.funMap ω₂ a₂) =
      Language.Structure.funMap ω₂ (fun i ↦ f a₁ (a₂ i))

variable (L₁ L₂) in
/-- Definitional equality for `IsOmegaGroupRepresentation`. -/
lemma isOmegaGroupRepresentation_def (f : A₁ → A₂ → A₂) :
    IsOmegaGroupRepresentation L₁ L₂ f =
      ((∀ (a₁ b₁ : A₁) (a₂ : A₂), f (a₁ + b₁) a₂ = f a₁ a₂ + f b₁ a₂) ∧
      (∀ ⦃n : ℕ⦄ (ω₁ : L₁.Functions n) (a₁ : Fin n → A₁) (a₂ : A₂),
        f (Language.Structure.funMap ω₁ a₁) a₂ =
          Language.Structure.funMap ω₁ (fun i ↦ f (a₁ i) a₂)) ∧
      (∀ (a₁ : A₁) (a₂ b₂ : A₂), f a₁ (a₂ + b₂) = f a₁ a₂ + f a₁ b₂) ∧
      ∀ (a₁ : A₁) ⦃n : ℕ⦄ (ω₂ : L₂.Functions n) (a₂ : Fin n → A₂),
        f a₁ (Language.Structure.funMap ω₂ a₂) =
          Language.Structure.funMap ω₂ (fun i ↦ f a₁ (a₂ i))) := by rfl

/-- Logical characterization of `IsOmegaGroupRepresentation`. -/
@[simp, grind =] lemma isOmegaGroupRepresentation_iff {f : A₁ → A₂ → A₂} :
    IsOmegaGroupRepresentation L₁ L₂ f ↔
      (∀ (a₁ b₁ : A₁) (a₂ : A₂), f (a₁ + b₁) a₂ = f a₁ a₂ + f b₁ a₂) ∧
      (∀ ⦃n : ℕ⦄ (ω₁ : L₁.Functions n) (a₁ : Fin n → A₁) (a₂ : A₂),
        f (Language.Structure.funMap ω₁ a₁) a₂ =
          Language.Structure.funMap ω₁ (fun i ↦ f (a₁ i) a₂)) ∧
      (∀ (a₁ : A₁) (a₂ b₂ : A₂), f a₁ (a₂ + b₂) = f a₁ a₂ + f a₁ b₂) ∧
      ∀ (a₁ : A₁) ⦃n : ℕ⦄ (ω₂ : L₂.Functions n) (a₂ : Fin n → A₂),
        f a₁ (Language.Structure.funMap ω₂ a₂) =
          Language.Structure.funMap ω₂ (fun i ↦ f a₁ (a₂ i)) := Iff.rfl

namespace IsOmegaGroupRepresentation

/-- Left additivity of an unbundled $T^*$-representation. -/
lemma map_add_left {f : A₁ → A₂ → A₂} (hf : IsOmegaGroupRepresentation L₁ L₂ f)
    (a₁ b₁ : A₁) (a₂ : A₂) : f (a₁ + b₁) a₂ = f a₁ a₂ + f b₁ a₂ :=
  hf.1 a₁ b₁ a₂

/-- Left $\mathcal{L}_1$-compatibility of an unbundled $T^*$-representation. -/
lemma map_funMap_left {f : A₁ → A₂ → A₂} (hf : IsOmegaGroupRepresentation L₁ L₂ f)
    {n : ℕ} (ω₁ : L₁.Functions n) (a₁ : Fin n → A₁) (a₂ : A₂) :
    f (Language.Structure.funMap ω₁ a₁) a₂ =
      Language.Structure.funMap ω₁ (fun i ↦ f (a₁ i) a₂) :=
  hf.2.1 ω₁ a₁ a₂

/-- Right additivity of an unbundled $T^*$-representation. -/
lemma map_add_right {f : A₁ → A₂ → A₂} (hf : IsOmegaGroupRepresentation L₁ L₂ f)
    (a₁ : A₁) (a₂ b₂ : A₂) : f a₁ (a₂ + b₂) = f a₁ a₂ + f a₁ b₂ :=
  hf.2.2.1 a₁ a₂ b₂

/-- Right $\mathcal{L}_2$-compatibility of an unbundled $T^*$-representation. -/
lemma map_funMap_right {f : A₁ → A₂ → A₂} (hf : IsOmegaGroupRepresentation L₁ L₂ f)
    (a₁ : A₁) {n : ℕ} (ω₂ : L₂.Functions n) (a₂ : Fin n → A₂) :
    f a₁ (Language.Structure.funMap ω₂ a₂) =
      Language.Structure.funMap ω₂ (fun i ↦ f a₁ (a₂ i)) :=
  hf.2.2.2 a₁ ω₂ a₂

/-- Fixing $a_2 \in A_2$, the left slice $a_1 \mapsto f(a_1)(a_2)$ is an additive map. -/
lemma isAdditiveMap_left {f : A₁ → A₂ → A₂} (hf : IsOmegaGroupRepresentation L₁ L₂ f) (a₂ : A₂) :
    IsAdditiveMap (fun a₁ ↦ f a₁ a₂) :=
  fun a₁ b₁ ↦ hf.map_add_left a₁ b₁ a₂

/-- Fixing $a_1 \in A_1$, the right slice $a_2 \mapsto f(a_1)(a_2)$ is an additive map. -/
lemma isAdditiveMap_right {f : A₁ → A₂ → A₂} (hf : IsOmegaGroupRepresentation L₁ L₂ f) (a₁ : A₁) :
    IsAdditiveMap (f a₁) :=
  fun a₂ b₂ ↦ hf.map_add_right a₁ a₂ b₂

/-- Pointwise extension $(a_1, g, x) \mapsto f(a_1)(g(x))$ preserves
`IsOmegaGroupRepresentation`. -/
lemma extendMap (X : Type w₅) {f : A₁ → A₂ → A₂} (hf : IsOmegaGroupRepresentation L₁ L₂ f) :
    IsOmegaGroupRepresentation L₁ L₂ (fun a₁ (g : X → A₂) x ↦ f a₁ (g x)) :=
  ⟨fun a₁ b₁ g ↦ funext fun x ↦ hf.map_add_left a₁ b₁ (g x),
    fun {_} ω₁ a₁ g ↦ funext fun x ↦ hf.map_funMap_left ω₁ a₁ (g x),
    fun a₁ g₁ g₂ ↦ funext fun x ↦ hf.map_add_right a₁ (g₁ x) (g₂ x),
    fun a₁ {_} ω₂ g ↦ funext fun x ↦ hf.map_funMap_right a₁ ω₂ (fun i ↦ g i x)⟩

/-- Induced map-space action $(g_1, g_2, x) \mapsto f(g_1(x))(g_2(x))$ preserves
`IsOmegaGroupRepresentation`. -/
lemma mapSpace (X : Type w₅) {f : A₁ → A₂ → A₂} (hf : IsOmegaGroupRepresentation L₁ L₂ f) :
    IsOmegaGroupRepresentation L₁ L₂ (fun (g₁ : X → A₁) (g₂ : X → A₂) x ↦ f (g₁ x) (g₂ x)) :=
  ⟨fun g₁ h₁ g₂ ↦ funext fun x ↦ hf.map_add_left (g₁ x) (h₁ x) (g₂ x),
    fun {_} ω₁ g₁ g₂ ↦ funext fun x ↦ hf.map_funMap_left ω₁ (fun i ↦ g₁ i x) (g₂ x),
    fun g₁ g₂ h₂ ↦ funext fun x ↦ hf.map_add_right (g₁ x) (g₂ x) (h₂ x),
    fun g₁ {_} ω₂ g₂ ↦ funext fun x ↦ hf.map_funMap_right (g₁ x) ω₂ (fun i ↦ g₂ i x)⟩

end IsOmegaGroupRepresentation

end UnbundledRepresentations

section BundledRepresentations

open PaperLib _root_.FirstOrder

universe u₁ v₁ u₂ v₂ w₁ w₂ w₅

/-- Bundled *$T^*$-representation* (`OmegaGroupRepresentation L₁ L₂ A₁ A₂`) of an additive
$\mathcal{L}_1$-structure $A_1$ in an additive $(\mathcal{L}_1, \mathcal{L}_2)$-structure $A_2$,
packaging an action map $f \colon A_1 \to A_2 \to A_2$ with left additivity, left
$\mathcal{L}_1$-compatibility, right additivity, and right $\mathcal{L}_2$-compatibility. -/
structure OmegaGroupRepresentation (L₁ : Language.{u₁, v₁}) (L₂ : Language.{u₂, v₂})
    (A₁ : Type w₁) (A₂ : Type w₂) [Add A₁] [Add A₂]
    [Language.Structure L₁ A₁] [Language.Structure L₁ A₂] [Language.Structure L₂ A₂] where
  /-- The underlying two-argument action map $A_1 \to A_2 \to A_2$. -/
  toFun : A₁ → A₂ → A₂
  /-- Left additivity: $f(a_1 + b_1)(a_2) = f(a_1)(a_2) + f(b_1)(a_2)$. -/
  map_add_left' : ∀ (a₁ b₁ : A₁) (a₂ : A₂), toFun (a₁ + b₁) a₂ = toFun a₁ a₂ + toFun b₁ a₂
  /-- Left $\mathcal{L}_1$-compatibility:
  $f(\omega_1^{A_1}(a_1))(a_2) = \omega_1^{A_2}(i \mapsto f(a_{1,i})(a_2))$. -/
  map_funMap_left' : ∀ ⦃n : ℕ⦄ (ω₁ : L₁.Functions n) (a₁ : Fin n → A₁) (a₂ : A₂),
    toFun (Language.Structure.funMap ω₁ a₁) a₂ =
      Language.Structure.funMap ω₁ (fun i ↦ toFun (a₁ i) a₂)
  /-- Right additivity: $f(a_1)(a_2 + b_2) = f(a_1)(a_2) + f(a_1)(b_2)$. -/
  map_add_right' : ∀ (a₁ : A₁) (a₂ b₂ : A₂), toFun a₁ (a₂ + b₂) = toFun a₁ a₂ + toFun a₁ b₂
  /-- Right $\mathcal{L}_2$-compatibility:
  $f(a_1)(\omega_2^{A_2}(a_2)) = \omega_2^{A_2}(i \mapsto f(a_1)(a_{2,i}))$. -/
  map_funMap_right' : ∀ (a₁ : A₁) ⦃n : ℕ⦄ (ω₂ : L₂.Functions n) (a₂ : Fin n → A₂),
    toFun a₁ (Language.Structure.funMap ω₂ a₂) =
      Language.Structure.funMap ω₂ (fun i ↦ toFun a₁ (a₂ i))

namespace OmegaGroupRepresentation

variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {A₁ : Type w₁} {A₂ : Type w₂}
  [Add A₁] [Add A₂] [Language.Structure L₁ A₁] [Language.Structure L₁ A₂] [Language.Structure L₂ A₂]

/-- `FunLike` instance coercing `OmegaGroupRepresentation L₁ L₂ A₁ A₂` to $A_1 \to A_2 \to A_2$. -/
instance instFunLike : FunLike (OmegaGroupRepresentation L₁ L₂ A₁ A₂) A₁ (A₂ → A₂) where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

/-- Pointwise extensionality for bundled $T^*$-representations. -/
@[ext] lemma ext {f g : OmegaGroupRepresentation L₁ L₂ A₁ A₂}
    (h : ∀ (a₁ : A₁) (a₂ : A₂), f a₁ a₂ = g a₁ a₂) : f = g :=
  DFunLike.ext f g fun a₁ ↦ funext (h a₁)

/-- The underlying function `f.toFun` agrees with the coercion of `f`. -/
@[simp, grind =] lemma toFun_eq_coe (f : OmegaGroupRepresentation L₁ L₂ A₁ A₂) :
    f.toFun = f := by rfl

/-- Applying a structure-constructed `OmegaGroupRepresentation` evaluates its `toFun` field. -/
@[simp, grind =] lemma mk_apply (toFun : A₁ → A₂ → A₂)
    (h₁ : ∀ (a₁ b₁ : A₁) (a₂ : A₂), toFun (a₁ + b₁) a₂ = toFun a₁ a₂ + toFun b₁ a₂)
    (h₂ : ∀ ⦃n : ℕ⦄ (ω₁ : L₁.Functions n) (a₁ : Fin n → A₁) (a₂ : A₂),
      toFun (Language.Structure.funMap ω₁ a₁) a₂ =
        Language.Structure.funMap ω₁ (fun i ↦ toFun (a₁ i) a₂))
    (h₃ : ∀ (a₁ : A₁) (a₂ b₂ : A₂), toFun a₁ (a₂ + b₂) = toFun a₁ a₂ + toFun a₁ b₂)
    (h₄ : ∀ (a₁ : A₁) ⦃n : ℕ⦄ (ω₂ : L₂.Functions n) (a₂ : Fin n → A₂),
      toFun a₁ (Language.Structure.funMap ω₂ a₂) =
        Language.Structure.funMap ω₂ (fun i ↦ toFun a₁ (a₂ i)))
    (a₁ : A₁) (a₂ : A₂) :
    (⟨toFun, h₁, h₂, h₃, h₄⟩ : OmegaGroupRepresentation L₁ L₂ A₁ A₂) a₁ a₂ = toFun a₁ a₂ := by
  rfl

/-- Every bundled $T^*$-representation satisfies `IsOmegaGroupRepresentation`. -/
lemma isOmegaGroupRepresentation (f : OmegaGroupRepresentation L₁ L₂ A₁ A₂) :
    IsOmegaGroupRepresentation L₁ L₂ f :=
  ⟨f.map_add_left', f.map_funMap_left', f.map_add_right', f.map_funMap_right'⟩

/-- Construct a bundled `OmegaGroupRepresentation` from an action map satisfying
`IsOmegaGroupRepresentation`. -/
def ofIsOmegaGroupRepresentation (f : A₁ → A₂ → A₂)
    (hf : IsOmegaGroupRepresentation L₁ L₂ f) :
    OmegaGroupRepresentation L₁ L₂ A₁ A₂ :=
  ⟨f, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2⟩

/-- Definitional equality for `OmegaGroupRepresentation.ofIsOmegaGroupRepresentation`. -/
lemma ofIsOmegaGroupRepresentation_def (f : A₁ → A₂ → A₂)
    (hf : IsOmegaGroupRepresentation L₁ L₂ f) :
    ofIsOmegaGroupRepresentation f hf =
      ⟨f, hf.map_add_left, fun ⦃_⦄ ↦ hf.map_funMap_left,
        hf.map_add_right, fun a₁ ⦃_⦄ ↦ hf.map_funMap_right a₁⟩ := by rfl

/-- Evaluating `ofIsOmegaGroupRepresentation f hf` applies `f`. -/
@[simp, grind =] lemma ofIsOmegaGroupRepresentation_apply (f : A₁ → A₂ → A₂)
    (hf : IsOmegaGroupRepresentation L₁ L₂ f) (a₁ : A₁) (a₂ : A₂) :
    ofIsOmegaGroupRepresentation f hf a₁ a₂ = f a₁ a₂ := by rfl

/-- Left additivity of a $T^*$-representation: $f(a_1 + b_1)(a_2) = f(a_1)(a_2) + f(b_1)(a_2)$. -/
lemma map_add_left (f : OmegaGroupRepresentation L₁ L₂ A₁ A₂) (a₁ b₁ : A₁) (a₂ : A₂) :
    f (a₁ + b₁) a₂ = f a₁ a₂ + f b₁ a₂ :=
  f.map_add_left' a₁ b₁ a₂

/-- Left $\mathcal{L}_1$-compatibility of a $T^*$-representation. -/
lemma map_funMap_left (f : OmegaGroupRepresentation L₁ L₂ A₁ A₂)
    {n : ℕ} (ω₁ : L₁.Functions n) (a₁ : Fin n → A₁) (a₂ : A₂) :
    f (Language.Structure.funMap ω₁ a₁) a₂ =
      Language.Structure.funMap ω₁ (fun i ↦ f (a₁ i) a₂) :=
  f.map_funMap_left' ω₁ a₁ a₂

/-- Right additivity of a $T^*$-representation: $f(a_1)(a_2 + b_2) = f(a_1)(a_2) + f(a_1)(b_2)$. -/
lemma map_add_right (f : OmegaGroupRepresentation L₁ L₂ A₁ A₂) (a₁ : A₁) (a₂ b₂ : A₂) :
    f a₁ (a₂ + b₂) = f a₁ a₂ + f a₁ b₂ :=
  f.map_add_right' a₁ a₂ b₂

/-- Right $\mathcal{L}_2$-compatibility of a $T^*$-representation. -/
lemma map_funMap_right (f : OmegaGroupRepresentation L₁ L₂ A₁ A₂)
    (a₁ : A₁) {n : ℕ} (ω₂ : L₂.Functions n) (a₂ : Fin n → A₂) :
    f a₁ (Language.Structure.funMap ω₂ a₂) =
      Language.Structure.funMap ω₂ (fun i ↦ f a₁ (a₂ i)) :=
  f.map_funMap_right' a₁ ω₂ a₂

/-- Fixing the second argument $a_2 \in A_2$, the map $a_1 \mapsto f(a_1)(a_2)$ is additive. -/
lemma isAdditiveMap_left (f : OmegaGroupRepresentation L₁ L₂ A₁ A₂) (a₂ : A₂) :
    IsAdditiveMap (fun a₁ ↦ f a₁ a₂) :=
  f.isOmegaGroupRepresentation.isAdditiveMap_left a₂

/-- Fixing the first argument $a_1 \in A_1$, the map $a_2 \mapsto f(a_1)(a_2)$ is additive. -/
lemma isAdditiveMap_right (f : OmegaGroupRepresentation L₁ L₂ A₁ A₂) (a₁ : A₁) :
    IsAdditiveMap (f a₁) :=
  f.isOmegaGroupRepresentation.isAdditiveMap_right a₁

variable (X : Type w₅) in
/-- **Pointwise extension**: $(f^*(a_1)(g))(x) = f(a_1)(g(x))$ of a $T^*$-representation $f$ to
the function space $X \to A_2$. -/
def extendMap (f : OmegaGroupRepresentation L₁ L₂ A₁ A₂) :
    OmegaGroupRepresentation L₁ L₂ A₁ (X → A₂) :=
  ofIsOmegaGroupRepresentation (fun a₁ g x ↦ f a₁ (g x))
    (f.isOmegaGroupRepresentation.extendMap X)

/-- Definitional equality for the underlying action of `OmegaGroupRepresentation.extendMap`. -/
lemma extendMap_def (X : Type w₅) (f : OmegaGroupRepresentation L₁ L₂ A₁ A₂) :
    (f.extendMap X : A₁ → (X → A₂) → X → A₂) = fun a₁ g x ↦ f a₁ (g x) := by rfl

/-- Evaluating the pointwise extension `f.extendMap X` applies `f a₁` coordinatewise. -/
@[simp, grind =] lemma extendMap_apply {X : Type w₅}
    (f : OmegaGroupRepresentation L₁ L₂ A₁ A₂) (a₁ : A₁) (g : X → A₂) (x : X) :
    f.extendMap X a₁ g x = f a₁ (g x) := by rfl

variable (X : Type w₅) in
/-- **Induced map-space representation**: $(f_X(g_1)(g_2))(x) = f(g_1(x))(g_2(x))$ on function
spaces $(X \to A_1)$ and $(X \to A_2)$. -/
def mapSpace (f : OmegaGroupRepresentation L₁ L₂ A₁ A₂) :
    OmegaGroupRepresentation L₁ L₂ (X → A₁) (X → A₂) :=
  ofIsOmegaGroupRepresentation (fun g₁ g₂ x ↦ f (g₁ x) (g₂ x))
    (f.isOmegaGroupRepresentation.mapSpace X)

/-- Definitional equality for the underlying action of `OmegaGroupRepresentation.mapSpace`. -/
lemma mapSpace_def (X : Type w₅) (f : OmegaGroupRepresentation L₁ L₂ A₁ A₂) :
    (f.mapSpace X : (X → A₁) → (X → A₂) → X → A₂) = fun g₁ g₂ x ↦ f (g₁ x) (g₂ x) := by rfl

/-- Evaluating `f.mapSpace X` at `g₁`, `g₂`, and `x` yields `f (g₁ x) (g₂ x)`. -/
@[simp, grind =] lemma mapSpace_apply {X : Type w₅}
    (f : OmegaGroupRepresentation L₁ L₂ A₁ A₂) (g₁ : X → A₁) (g₂ : X → A₂) (x : X) :
    f.mapSpace X g₁ g₂ x = f (g₁ x) (g₂ x) := by rfl

/-- A bundled $T^*$-representation $f \colon A_1 \to^* A_2$ is *effective*
(`OmegaGroupRepresentation.IsEffective`) if distinct elements of $A_1$ induce distinct
transformations of $A_2$. -/
def IsEffective (f : OmegaGroupRepresentation L₁ L₂ A₁ A₂) : Prop :=
  ∀ a₁ b₁ : A₁, (∀ a₂ : A₂, f a₁ a₂ = f b₁ a₂) → a₁ = b₁

/-- Definitional equality for `OmegaGroupRepresentation.IsEffective`. -/
lemma isEffective_def (f : OmegaGroupRepresentation L₁ L₂ A₁ A₂) :
    f.IsEffective = ∀ a₁ b₁ : A₁, (∀ a₂ : A₂, f a₁ a₂ = f b₁ a₂) → a₁ = b₁ := by rfl

/-- Logical characterization of `OmegaGroupRepresentation.IsEffective`. -/
@[simp, grind =] lemma isEffective_iff {f : OmegaGroupRepresentation L₁ L₂ A₁ A₂} :
    f.IsEffective ↔ ∀ a₁ b₁ : A₁, (∀ a₂ : A₂, f a₁ a₂ = f b₁ a₂) → a₁ = b₁ := Iff.rfl

/-- A $T^*$-representation $f$ is effective if and only if its curried action map
$a_1 \mapsto f(a_1)$ is injective. -/
lemma isEffective_iff_injective {f : OmegaGroupRepresentation L₁ L₂ A₁ A₂} :
    f.IsEffective ↔ Function.Injective f :=
  ⟨fun hf a₁ b₁ h ↦ hf a₁ b₁ (congr_fun h), fun hf _ _ h ↦ hf (funext h)⟩

/-- If $f$ is effective and $f(a_1)(a_2) = f(b_1)(a_2)$ for all $a_2 \in A_2$, then $a_1 = b_1$. -/
lemma IsEffective.eq_of_forall_apply_eq {f : OmegaGroupRepresentation L₁ L₂ A₁ A₂}
    (hf : f.IsEffective) {a₁ b₁ : A₁} (h : ∀ a₂ : A₂, f a₁ a₂ = f b₁ a₂) : a₁ = b₁ :=
  hf a₁ b₁ h

/-- For every index type $X$, if $f$ is effective then its induced map-space representation
`f.mapSpace X` is effective. -/
lemma IsEffective.mapSpace {f : OmegaGroupRepresentation L₁ L₂ A₁ A₂}
    (hf : f.IsEffective) (X : Type w₅) : (f.mapSpace X).IsEffective :=
  fun g₁ h₁ h ↦ funext fun x ↦ hf (g₁ x) (h₁ x) fun a₂ ↦ congr_fun (h (Function.const X a₂)) x

/-- Over a nonempty index type $X$, the induced map-space representation `f.mapSpace X` is
effective if and only if $f$ is effective. -/
lemma isEffective_mapSpace_iff (X : Type w₅) [Nonempty X]
    {f : OmegaGroupRepresentation L₁ L₂ A₁ A₂} :
    (f.mapSpace X).IsEffective ↔ f.IsEffective := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact ⟨fun hX a₁ b₁ h ↦ congr_fun
    (hX (Function.const X a₁) (Function.const X b₁) fun g₂ ↦ funext fun x ↦ h (g₂ x)) x₀,
    fun hf ↦ hf.mapSpace X⟩

/-- Over a nonempty index type $X$, if $f$ is effective then its pointwise extension
`f.extendMap X` is effective. -/
lemma IsEffective.extendMap {f : OmegaGroupRepresentation L₁ L₂ A₁ A₂}
    (hf : f.IsEffective) (X : Type w₅) [Nonempty X] : (f.extendMap X).IsEffective := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact fun a₁ b₁ h ↦ hf a₁ b₁ fun a₂ ↦ congr_fun (h (Function.const X a₂)) x₀

/-- Over a nonempty index type $X$, the pointwise extension `f.extendMap X` is effective if and
only if $f$ is effective. -/
lemma isEffective_extendMap_iff (X : Type w₅) [Nonempty X]
    {f : OmegaGroupRepresentation L₁ L₂ A₁ A₂} :
    (f.extendMap X).IsEffective ↔ f.IsEffective :=
  ⟨fun hX a₁ b₁ h ↦ hX a₁ b₁ fun g ↦ funext fun x ↦ h (g x), fun hf ↦ hf.extendMap X⟩

end OmegaGroupRepresentation

end BundledRepresentations

section EffectiveActionMaps

namespace OmegaGroupRepresentation

/-- Effectiveness predicate (`OmegaGroupRepresentation.IsEffectiveMap`) on a general two-argument
action map $f \colon A_1 \to A_2 \to A_2$: whenever $f(a_1)(a_2) = f(b_1)(a_2)$ for all
$a_2 \in A_2$, one has $a_1 = b_1$. -/
def IsEffectiveMap {A₁ A₂ : Type*} (f : A₁ → A₂ → A₂) : Prop :=
  ∀ a₁ b₁ : A₁, (∀ a₂ : A₂, f a₁ a₂ = f b₁ a₂) → a₁ = b₁

/-- Definitional equality for `OmegaGroupRepresentation.IsEffectiveMap`. -/
lemma isEffectiveMap_def {A₁ A₂ : Type*} (f : A₁ → A₂ → A₂) :
    IsEffectiveMap f = ∀ a₁ b₁ : A₁, (∀ a₂ : A₂, f a₁ a₂ = f b₁ a₂) → a₁ = b₁ := by rfl

/-- Logical characterization of `OmegaGroupRepresentation.IsEffectiveMap`. -/
@[simp, grind =] lemma isEffectiveMap_iff {A₁ A₂ : Type*} {f : A₁ → A₂ → A₂} :
    IsEffectiveMap f ↔ ∀ a₁ b₁ : A₁, (∀ a₂ : A₂, f a₁ a₂ = f b₁ a₂) → a₁ = b₁ := Iff.rfl

/-- An action map $f \colon A_1 \to A_2 \to A_2$ is effective if and only if it is injective. -/
lemma isEffectiveMap_iff_injective {A₁ A₂ : Type*} {f : A₁ → A₂ → A₂} :
    IsEffectiveMap f ↔ Function.Injective f :=
  ⟨fun hf a₁ b₁ h ↦ hf a₁ b₁ (congr_fun h), fun hf _ _ h ↦ hf (funext h)⟩

/-- Left multiplication $(a, b) \mapsto a \cdot b$ on any type $R$ equipped with multiplication and
an element $1 \in R$ satisfying the right-identity law $a \cdot 1 = a$ is effective. -/
lemma isEffectiveMap_mul_of_mul_one {R : Type*} [Mul R] [One R] (h_one : ∀ a : R, a * 1 = a) :
    IsEffectiveMap ((· * ·) : R → R → R) :=
  fun a b h ↦ by rw [← h_one a, ← h_one b]; exact h 1

/-- Left multiplication $(a, b) \mapsto a \cdot b$ on any `MulOneClass` $R$ is effective. -/
lemma isEffectiveMap_mul (R : Type*) [MulOneClass R] :
    IsEffectiveMap ((· * ·) : R → R → R) :=
  isEffectiveMap_mul_of_mul_one mul_one

/-- Concrete satisfiability witness for `OmegaGroupRepresentation.IsEffectiveMap` on
$\mathbb{Z}$. -/
lemma exists_isEffectiveMap_nontrivial :
    ∃ (A : Type) (_ : Nontrivial A) (f : A → A → A), IsEffectiveMap f :=
  ⟨ℤ, inferInstance, (· * ·), isEffectiveMap_mul ℤ⟩

/-- On any nontrivial source $A_1$, a constant action $(a_1, a_2) \mapsto c$ is not effective. -/
lemma not_isEffectiveMap_const {A₁ A₂ : Type*} [Nontrivial A₁] (c : A₂) :
    ¬ IsEffectiveMap (fun (_ : A₁) (_ : A₂) ↦ c) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne A₁
  exact fun h ↦ hxy (h x y fun _ ↦ rfl)

/-- Concrete non-tautology witness for `OmegaGroupRepresentation.IsEffectiveMap` on $\mathbb{Z}$. -/
lemma exists_not_isEffectiveMap :
    ∃ (A : Type) (_ : Nontrivial A) (f : A → A → A), ¬ IsEffectiveMap f :=
  ⟨ℤ, inferInstance, fun _ _ ↦ 0, not_isEffectiveMap_const 0⟩

end OmegaGroupRepresentation

end EffectiveActionMaps

section RepresentationMorphisms

open PaperLib _root_.FirstOrder

universe u₁ v₁ u₂ v₂ w₁ w₂ w₃ w₄ w₅ w₆

variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
  {B₁₁ : Type w₁} {B₁₂ : Type w₂} {B₂₁ : Type w₃} {B₂₂ : Type w₄}
  [AddZeroClass B₁₁] [AddZeroClass B₁₂] [AddZeroClass B₂₁] [AddZeroClass B₂₂]
  [Language.Structure L₁ B₁₁] [Language.Structure L₁ B₁₂] [Language.Structure L₂ B₁₂]
  [Language.Structure L₁ B₂₁] [Language.Structure L₁ B₂₂] [Language.Structure L₂ B₂₂]

namespace OmegaGroupRepresentation

/-- A pair $(h_1, h_2)$ of $\Omega$-group homomorphisms is a *morphism of $T^*$-representations*
(`OmegaGroupRepresentation.IsMorphism`) from $g_1$ to $g_2$ if $h_2$ preserves
$\mathcal{L}_1$-operations and intertwines the actions via
$h_2(g_1(b_1)(b_2)) = g_2(h_1(b_1))(h_2(b_2))$. -/
def IsMorphism (g₁ : OmegaGroupRepresentation L₁ L₂ B₁₁ B₁₂)
    (g₂ : OmegaGroupRepresentation L₁ L₂ B₂₁ B₂₂)
    (h₁ : OmegaGroupHom L₁ B₁₁ B₂₁) (h₂ : OmegaGroupHom L₂ B₁₂ B₂₂) : Prop :=
  (∀ ⦃n : ℕ⦄ (ω₁ : L₁.Functions n) (a : Fin n → B₁₂),
    h₂ (Language.Structure.funMap ω₁ a) = Language.Structure.funMap ω₁ (h₂ ∘ a)) ∧
  ∀ (b₁ : B₁₁) (b₂ : B₁₂), h₂ (g₁ b₁ b₂) = g₂ (h₁ b₁) (h₂ b₂)

/-- Definitional equality for `OmegaGroupRepresentation.IsMorphism`. -/
lemma isMorphism_def (g₁ : OmegaGroupRepresentation L₁ L₂ B₁₁ B₁₂)
    (g₂ : OmegaGroupRepresentation L₁ L₂ B₂₁ B₂₂)
    (h₁ : OmegaGroupHom L₁ B₁₁ B₂₁) (h₂ : OmegaGroupHom L₂ B₁₂ B₂₂) :
    IsMorphism g₁ g₂ h₁ h₂ =
      ((∀ ⦃n : ℕ⦄ (ω₁ : L₁.Functions n) (a : Fin n → B₁₂),
        h₂ (Language.Structure.funMap ω₁ a) = Language.Structure.funMap ω₁ (h₂ ∘ a)) ∧
      ∀ (b₁ : B₁₁) (b₂ : B₁₂), h₂ (g₁ b₁ b₂) = g₂ (h₁ b₁) (h₂ b₂)) := by rfl

/-- Logical characterization of `OmegaGroupRepresentation.IsMorphism`. -/
@[simp, grind =] lemma isMorphism_iff {g₁ : OmegaGroupRepresentation L₁ L₂ B₁₁ B₁₂}
    {g₂ : OmegaGroupRepresentation L₁ L₂ B₂₁ B₂₂}
    {h₁ : OmegaGroupHom L₁ B₁₁ B₂₁} {h₂ : OmegaGroupHom L₂ B₁₂ B₂₂} :
    IsMorphism g₁ g₂ h₁ h₂ ↔
      (∀ ⦃n : ℕ⦄ (ω₁ : L₁.Functions n) (a : Fin n → B₁₂),
        h₂ (Language.Structure.funMap ω₁ a) = Language.Structure.funMap ω₁ (h₂ ∘ a)) ∧
      ∀ (b₁ : B₁₁) (b₂ : B₁₂), h₂ (g₁ b₁ b₂) = g₂ (h₁ b₁) (h₂ b₂) := Iff.rfl

/-- First projection of `OmegaGroupRepresentation.IsMorphism`: $h_2$ preserves
$\mathcal{L}_1$-operations. -/
lemma IsMorphism.map_funMap_left {g₁ : OmegaGroupRepresentation L₁ L₂ B₁₁ B₁₂}
    {g₂ : OmegaGroupRepresentation L₁ L₂ B₂₁ B₂₂}
    {h₁ : OmegaGroupHom L₁ B₁₁ B₂₁} {h₂ : OmegaGroupHom L₂ B₁₂ B₂₂}
    (hm : IsMorphism g₁ g₂ h₁ h₂) {n : ℕ} (ω₁ : L₁.Functions n) (a : Fin n → B₁₂) :
    h₂ (Language.Structure.funMap ω₁ a) = Language.Structure.funMap ω₁ (h₂ ∘ a) :=
  hm.1 ω₁ a

/-- Second projection of `OmegaGroupRepresentation.IsMorphism`:
$h_2(g_1(b_1)(b_2)) = g_2(h_1(b_1))(h_2(b_2))$. -/
lemma IsMorphism.map_apply {g₁ : OmegaGroupRepresentation L₁ L₂ B₁₁ B₁₂}
    {g₂ : OmegaGroupRepresentation L₁ L₂ B₂₁ B₂₂}
    {h₁ : OmegaGroupHom L₁ B₁₁ B₂₁} {h₂ : OmegaGroupHom L₂ B₁₂ B₂₂}
    (hm : IsMorphism g₁ g₂ h₁ h₂) (b₁ : B₁₁) (b₂ : B₁₂) :
    h₂ (g₁ b₁ b₂) = g₂ (h₁ b₁) (h₂ b₂) :=
  hm.2 b₁ b₂

/-- The pair of identity $\Omega$-group homomorphisms forms a morphism from any
$T^*$-representation $g$ to itself. -/
lemma IsMorphism.id (g : OmegaGroupRepresentation L₁ L₂ B₁₁ B₁₂) :
    IsMorphism g g (OmegaGroupHom.id L₁ B₁₁) (OmegaGroupHom.id L₂ B₁₂) :=
  ⟨fun {_} _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Morphisms of $T^*$-representations compose coordinatewise under `OmegaGroupHom.comp`. -/
lemma IsMorphism.comp {B₃₁ : Type w₅} {B₃₂ : Type w₆}
    [AddZeroClass B₃₁] [AddZeroClass B₃₂]
    [Language.Structure L₁ B₃₁] [Language.Structure L₁ B₃₂] [Language.Structure L₂ B₃₂]
    {g₁ : OmegaGroupRepresentation L₁ L₂ B₁₁ B₁₂}
    {g₂ : OmegaGroupRepresentation L₁ L₂ B₂₁ B₂₂}
    {g₃ : OmegaGroupRepresentation L₁ L₂ B₃₁ B₃₂}
    {k₁ : OmegaGroupHom L₁ B₂₁ B₃₁} {k₂ : OmegaGroupHom L₂ B₂₂ B₃₂}
    {h₁ : OmegaGroupHom L₁ B₁₁ B₂₁} {h₂ : OmegaGroupHom L₂ B₁₂ B₂₂}
    (hk : IsMorphism g₂ g₃ k₁ k₂) (hh : IsMorphism g₁ g₂ h₁ h₂) :
    IsMorphism g₁ g₃ (k₁.comp h₁) (k₂.comp h₂) :=
  ⟨fun {_} ω₁ a ↦ by
      simp only [OmegaGroupHom.comp_apply]
      rw [hh.map_funMap_left ω₁ a, hk.map_funMap_left ω₁ (h₂ ∘ a)]
      rfl,
    fun b₁ b₂ ↦ by
      simp only [OmegaGroupHom.comp_apply]
      rw [hh.map_apply b₁ b₂, hk.map_apply (h₁ b₁) (h₂ b₂)]⟩

end OmegaGroupRepresentation

end RepresentationMorphisms

section RepresentationRightGroup

open PaperLib _root_.FirstOrder

universe u₁ v₁ u₂ v₂ w₁ w₂

variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {A₁ : Type w₁} {A₂ : Type w₂}
  [Add A₁] [AddGroup A₂]
  [Language.Structure L₁ A₁] [Language.Structure L₁ A₂] [Language.Structure L₂ A₂]

namespace OmegaGroupRepresentation

/-- Right zero law for a $T^*$-representation: $f(a_1)(0) = 0$. -/
lemma map_zero_right (f : OmegaGroupRepresentation L₁ L₂ A₁ A₂) (a₁ : A₁) :
    f a₁ 0 = 0 :=
  (f.isAdditiveMap_right a₁).map_zero

/-- Right negation law for a $T^*$-representation: $f(a_1)(-a_2) = -f(a_1)(a_2)$. -/
lemma map_neg_right (f : OmegaGroupRepresentation L₁ L₂ A₁ A₂) (a₁ : A₁) (a₂ : A₂) :
    f a₁ (-a₂) = -f a₁ a₂ :=
  (f.isAdditiveMap_right a₁).map_neg a₂

/-- Right subtraction law: $f(a_1)(c_2 - a_2) = f(a_1)(c_2) - f(a_1)(a_2)$. -/
lemma map_sub_right (f : OmegaGroupRepresentation L₁ L₂ A₁ A₂) (a₁ : A₁) (c₂ a₂ : A₂) :
    f a₁ (c₂ - a₂) = f a₁ c₂ - f a₁ a₂ :=
  (f.isAdditiveMap_right a₁).map_sub c₂ a₂

/-- Right natural-multiple law: $f(a_1)(m \bullet a_2) = m \bullet f(a_1)(a_2)$. -/
lemma map_nsmul_right (f : OmegaGroupRepresentation L₁ L₂ A₁ A₂) (a₁ : A₁) (m : ℕ) (a₂ : A₂) :
    f a₁ (m • a₂) = m • f a₁ a₂ :=
  (f.isAdditiveMap_right a₁).map_nsmul m a₂

/-- Right integer-multiple law: $f(a_1)(k \bullet a_2) = k \bullet f(a_1)(a_2)$. -/
lemma map_zsmul_right (f : OmegaGroupRepresentation L₁ L₂ A₁ A₂) (a₁ : A₁) (k : ℤ) (a₂ : A₂) :
    f a₁ (k • a₂) = k • f a₁ a₂ :=
  (f.isAdditiveMap_right a₁).map_zsmul k a₂

/-- Over an algebraic language $\mathcal{L}_2$, each element $a_1 \in A_1$ acts on $A_2$ by an
$\Omega$-group endomorphism over $\mathcal{L}_2$. -/
def toOmegaGroupHomRight [L₂.IsAlgebraic] (f : OmegaGroupRepresentation L₁ L₂ A₁ A₂) (a₁ : A₁) :
    OmegaGroupHom L₂ A₂ A₂ :=
  OmegaGroupHom.mk
    { toFun := f a₁
      map_zero' := f.map_zero_right a₁
      map_add' := f.map_add_right a₁ }
    (isOmegaGroupHom_iff.mpr
      ⟨fun {_} ω a ↦ f.map_funMap_right a₁ ω a,
       fun {_} r ↦ IsEmpty.elim' inferInstance r⟩)

/-- Definitional equality for the underlying map of
`OmegaGroupRepresentation.toOmegaGroupHomRight`. -/
lemma toOmegaGroupHomRight_def [L₂.IsAlgebraic] (f : OmegaGroupRepresentation L₁ L₂ A₁ A₂)
    (a₁ : A₁) : (f.toOmegaGroupHomRight a₁ : A₂ → A₂) = f a₁ := by rfl

/-- Evaluating `f.toOmegaGroupHomRight a₁` at `a₂` yields `f a₁ a₂`. -/
@[simp, grind =] lemma toOmegaGroupHomRight_apply [L₂.IsAlgebraic]
    (f : OmegaGroupRepresentation L₁ L₂ A₁ A₂) (a₁ : A₁) (a₂ : A₂) :
    f.toOmegaGroupHomRight a₁ a₂ = f a₁ a₂ := by rfl

end OmegaGroupRepresentation

end RepresentationRightGroup

section RepresentationLeftRightGroup

open PaperLib _root_.FirstOrder

universe u₁ v₁ u₂ v₂ w₁ w₂

variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {A₁ : Type w₁} {A₂ : Type w₂}
  [AddGroup A₁] [AddGroup A₂]
  [Language.Structure L₁ A₁] [Language.Structure L₁ A₂] [Language.Structure L₂ A₂]

namespace OmegaGroupRepresentation

/-- Left zero law for a $T^*$-representation: $f(0)(a_2) = 0$. -/
lemma map_zero_left (f : OmegaGroupRepresentation L₁ L₂ A₁ A₂) (a₂ : A₂) :
    f 0 a₂ = 0 :=
  (f.isAdditiveMap_left a₂).map_zero

/-- Left negation law for a $T^*$-representation: $f(-a_1)(a_2) = -f(a_1)(a_2)$. -/
lemma map_neg_left (f : OmegaGroupRepresentation L₁ L₂ A₁ A₂) (a₁ : A₁) (a₂ : A₂) :
    f (-a₁) a₂ = -f a₁ a₂ :=
  (f.isAdditiveMap_left a₂).map_neg a₁

/-- Left subtraction law: $f(c_1 - a_1)(a_2) = f(c_1)(a_2) - f(a_1)(a_2)$. -/
lemma map_sub_left (f : OmegaGroupRepresentation L₁ L₂ A₁ A₂) (c₁ a₁ : A₁) (a₂ : A₂) :
    f (c₁ - a₁) a₂ = f c₁ a₂ - f a₁ a₂ :=
  (f.isAdditiveMap_left a₂).map_sub c₁ a₁

/-- Left natural-multiple law: $f(m \bullet a_1)(a_2) = m \bullet f(a_1)(a_2)$. -/
lemma map_nsmul_left (f : OmegaGroupRepresentation L₁ L₂ A₁ A₂) (m : ℕ) (a₁ : A₁) (a₂ : A₂) :
    f (m • a₁) a₂ = m • f a₁ a₂ :=
  (f.isAdditiveMap_left a₂).map_nsmul m a₁

/-- Left integer-multiple law: $f(k \bullet a_1)(a_2) = k \bullet f(a_1)(a_2)$. -/
lemma map_zsmul_left (f : OmegaGroupRepresentation L₁ L₂ A₁ A₂) (k : ℤ) (a₁ : A₁) (a₂ : A₂) :
    f (k • a₁) a₂ = k • f a₁ a₂ :=
  (f.isAdditiveMap_left a₂).map_zsmul k a₁

/-- **Bilinear difference decomposition**: on arbitrary (not necessarily Abelian) additive groups
$A_1$ and $A_2$, $f(c_1)(c_2) - f(a_1)(a_2) = f(c_1 - a_1)(c_2) + f(a_1)(c_2 - a_2)$. -/
theorem sub_apply_eq_add_sub (f : OmegaGroupRepresentation L₁ L₂ A₁ A₂)
    (a₁ c₁ : A₁) (a₂ c₂ : A₂) :
    f c₁ c₂ - f a₁ a₂ = f (c₁ - a₁) c₂ + f a₁ (c₂ - a₂) := by
  rw [f.map_sub_left, f.map_sub_right, sub_add_sub_cancel]

end OmegaGroupRepresentation

end RepresentationLeftRightGroup

section RepresentationWitnesses

open PaperLib _root_.FirstOrder

universe u₁ v₁ u₂ v₂ w₁ w₂

namespace OmegaGroupRepresentation

/-- Eliminator for function symbols of `mulLanguage`, reducing quantification over all arities to
arity $2$. -/
lemma mulLanguage_functions_elim {P : ∀ ⦃n : ℕ⦄, mulLanguage.Functions n → Prop}
    (h : ∀ ω : mulLanguage.Functions 2, P ω) ⦃n : ℕ⦄ (ω : mulLanguage.Functions n) : P ω :=
  match n, ω with | _, .mul => h mulLanguageOp

/-- Left multiplication $(a, b) \mapsto a \cdot b$ on any distributive carrier $R$ equipped with a
`FirstOrder.Language.empty`-structure as a bundled $T^*$-representation over
`(FirstOrder.Language.empty, FirstOrder.Language.empty)`. -/
def mulLeftEmpty (R : Type*) [Distrib R] [Language.Structure Language.empty R] :
    OmegaGroupRepresentation Language.empty Language.empty R R where
  toFun a b := a * b
  map_add_left' := add_mul
  map_funMap_left' {_} ω := Empty.elim ω
  map_add_right' := mul_add
  map_funMap_right' _ {_} ω := Empty.elim ω

/-- The underlying action of `OmegaGroupRepresentation.mulLeftEmpty R` is `(· * ·)`. -/
lemma mulLeftEmpty_def (R : Type*) [Distrib R] [Language.Structure Language.empty R] :
    (mulLeftEmpty R : R → R → R) = (· * ·) := by rfl

/-- Evaluating `mulLeftEmpty R` at `a` and `b` yields `a * b`. -/
@[simp, grind =] lemma mulLeftEmpty_apply {R : Type*} [Distrib R]
    [Language.Structure Language.empty R] (a b : R) : mulLeftEmpty R a b = a * b := by rfl

/-- On any Boolean ring $R$, left multiplication $(a, b) \mapsto a \cdot b$ forms a bundled
$T^*$-representation over `(mulLanguage, mulLanguage)` by commutativity and idempotence
($x^2 = x$). -/
def mulLeftBooleanRing (R : Type*) [BooleanRing R] :
    OmegaGroupRepresentation mulLanguage mulLanguage R R where
  toFun a b := a * b
  map_add_left' := add_mul
  map_funMap_left' := mulLanguage_functions_elim fun _ _ _ ↦ by
    simp only [mulLanguage_funMap_two]
    rw [mul_mul_mul_comm, BooleanRing.mul_self]
  map_add_right' := mul_add
  map_funMap_right' _ := mulLanguage_functions_elim fun _ _ ↦ by
    simp only [mulLanguage_funMap_two]
    rw [mul_mul_mul_comm, BooleanRing.mul_self]

/-- The underlying action of `OmegaGroupRepresentation.mulLeftBooleanRing R` is `(· * ·)`. -/
lemma mulLeftBooleanRing_def (R : Type*) [BooleanRing R] :
    (mulLeftBooleanRing R : R → R → R) = (· * ·) := by rfl

/-- Evaluating `mulLeftBooleanRing R` at `a` and `b` yields `a * b`. -/
@[simp, grind =] lemma mulLeftBooleanRing_apply {R : Type*} [BooleanRing R] (a b : R) :
    mulLeftBooleanRing R a b = a * b := by rfl

/-- Left multiplication on any Boolean ring $R$ is an effective $T^*$-representation over
`(mulLanguage, mulLanguage)`. -/
lemma isEffective_mulLeftBooleanRing (R : Type*) [BooleanRing R] :
    (mulLeftBooleanRing R).IsEffective :=
  isEffectiveMap_mul R

private lemma nontrivial_asBoolRing (α : Type*) [Nontrivial α] : Nontrivial (AsBoolRing α) :=
  ofBoolRing.nontrivial

/-- Concrete satisfiability witness for `IsOmegaGroupRepresentation` over `mulLanguage` on the
nontrivial Boolean ring `AsBoolRing (Set ℕ)`. -/
lemma exists_isOmegaGroupRepresentation_nontrivial :
    ∃ (A : Type) (_ : Nontrivial A) (_ : AddCommGroup A) (_ : Language.Structure mulLanguage A)
      (f : A → A → A), IsOmegaGroupRepresentation mulLanguage mulLanguage f :=
  ⟨AsBoolRing (Set ℕ), nontrivial_asBoolRing (Set ℕ), inferInstance, inferInstance,
    (· * ·), (mulLeftBooleanRing (AsBoolRing (Set ℕ))).isOmegaGroupRepresentation⟩

/-- From any nonempty additive carrier $A_1$ into any nontrivial non-associative ring $A_2$, the
constant-one action $(a_1, a_2) \mapsto 1$ does not satisfy `IsOmegaGroupRepresentation` since
$1 \ne 1 + 1$. -/
lemma not_isOmegaGroupRepresentation_const_one {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {A₁ : Type w₁} {A₂ : Type w₂} [Add A₁] [Nonempty A₁] [NonAssocRing A₂] [Nontrivial A₂]
    [Language.Structure L₁ A₁] [Language.Structure L₁ A₂] [Language.Structure L₂ A₂] :
    ¬ IsOmegaGroupRepresentation L₁ L₂ (fun _ _ ↦ (1 : A₂) : A₁ → A₂ → A₂) := by
  obtain ⟨a₀⟩ := ‹Nonempty A₁›
  intro hf
  have h : (1 : A₂) + 0 = 1 + 1 := (add_zero (1 : A₂)).trans (hf.map_add_left a₀ a₀ 0)
  exact zero_ne_one (add_left_cancel h)

/-- Concrete non-tautology witness for `IsOmegaGroupRepresentation` over `mulLanguage` on
`AsBoolRing (Set ℕ)`. -/
lemma exists_not_isOmegaGroupRepresentation :
    ∃ (A : Type) (_ : Nontrivial A) (_ : AddCommGroup A) (_ : Language.Structure mulLanguage A)
      (f : A → A → A), ¬ IsOmegaGroupRepresentation mulLanguage mulLanguage f := by
  have : Nontrivial (AsBoolRing (Set ℕ)) := nontrivial_asBoolRing (Set ℕ)
  exact ⟨AsBoolRing (Set ℕ), this, inferInstance, inferInstance,
    fun _ _ ↦ 1, not_isOmegaGroupRepresentation_const_one⟩

/-- Concrete satisfiability witness for `OmegaGroupRepresentation.IsEffective` over `mulLanguage`
on `AsBoolRing (Set ℕ)`. -/
lemma exists_isEffective_nontrivial :
    ∃ (A : Type) (_ : Nontrivial A) (_ : AddCommGroup A) (_ : Language.Structure mulLanguage A)
      (f : OmegaGroupRepresentation mulLanguage mulLanguage A A), f.IsEffective :=
  ⟨AsBoolRing (Set ℕ), nontrivial_asBoolRing (Set ℕ), inferInstance, inferInstance,
    mulLeftBooleanRing (AsBoolRing (Set ℕ)),
    isEffective_mulLeftBooleanRing (AsBoolRing (Set ℕ))⟩

/-- The constant zero $T^*$-representation $(a_1, a_2) \mapsto 0$ over `(mulLanguage, mulLanguage)`
from any carrier $A_1$ with addition and multiplication into a non-unital non-associative semiring
$A_2$. -/
def zeroMulLanguage (A₁ A₂ : Type*) [Add A₁] [Mul A₁] [NonUnitalNonAssocSemiring A₂] :
    OmegaGroupRepresentation mulLanguage mulLanguage A₁ A₂ where
  toFun _ _ := 0
  map_add_left' _ _ _ := (add_zero 0).symm
  map_funMap_left' := mulLanguage_functions_elim fun _ _ _ ↦ by
    simp only [mulLanguage_funMap_two, zero_mul]
  map_add_right' _ _ _ := (add_zero 0).symm
  map_funMap_right' _ := mulLanguage_functions_elim fun _ _ ↦ by
    simp only [mulLanguage_funMap_two, zero_mul]

/-- The underlying action of `OmegaGroupRepresentation.zeroMulLanguage A₁ A₂` is constant `0`. -/
lemma zeroMulLanguage_def (A₁ A₂ : Type*) [Add A₁] [Mul A₁] [NonUnitalNonAssocSemiring A₂] :
    (zeroMulLanguage A₁ A₂ : A₁ → A₂ → A₂) = fun _ _ ↦ 0 := by rfl

/-- Evaluating `zeroMulLanguage A₁ A₂` at any arguments yields `0`. -/
@[simp, grind =] lemma zeroMulLanguage_apply {A₁ A₂ : Type*} [Add A₁] [Mul A₁]
    [NonUnitalNonAssocSemiring A₂] (a₁ : A₁) (a₂ : A₂) :
    zeroMulLanguage A₁ A₂ a₁ a₂ = 0 := by rfl

/-- On any nontrivial source $A_1$, the constant zero representation `zeroMulLanguage A₁ A₂` is
not effective. -/
lemma not_isEffective_zeroMulLanguage (A₁ A₂ : Type*) [Nontrivial A₁] [Add A₁] [Mul A₁]
    [NonUnitalNonAssocSemiring A₂] :
    ¬ (zeroMulLanguage A₁ A₂).IsEffective :=
  not_isEffectiveMap_const 0

/-- Concrete non-tautology witness for `OmegaGroupRepresentation.IsEffective` over `mulLanguage`
on `AsBoolRing (Set ℕ)`. -/
lemma exists_not_isEffective :
    ∃ (A : Type) (_ : Nontrivial A) (_ : AddCommGroup A) (_ : Language.Structure mulLanguage A)
      (f : OmegaGroupRepresentation mulLanguage mulLanguage A A), ¬ f.IsEffective := by
  have : Nontrivial (AsBoolRing (Set ℕ)) := nontrivial_asBoolRing (Set ℕ)
  exact ⟨AsBoolRing (Set ℕ), this, inferInstance, inferInstance,
    zeroMulLanguage (AsBoolRing (Set ℕ)) (AsBoolRing (Set ℕ)),
    not_isEffective_zeroMulLanguage (AsBoolRing (Set ℕ)) (AsBoolRing (Set ℕ))⟩

/-- The non-identity `mulLanguage` $\Omega$-group endomorphism on `AsBoolRing (Set ℕ)` induced by
taking preimages along $n \mapsto 2n$. -/
def doublePreimageOmegaGroupHom :
    OmegaGroupHom mulLanguage (AsBoolRing (Set ℕ)) (AsBoolRing (Set ℕ)) :=
  OmegaGroupHom.mk
    { toFun := fun x ↦ toBoolRing ((fun n : ℕ ↦ 2 * n) ⁻¹' ofBoolRing x)
      map_zero' := rfl
      map_add' := fun _ _ ↦ ofBoolRing.injective
        (by simp only [ofBoolRing_add, ofBoolRing_toBoolRing]; rfl) }
    (isOmegaGroupHom_iff.mpr
      ⟨mulLanguage_functions_elim fun _ _ ↦ by
        simp only [AddMonoidHom.coe_mk, mulLanguage_funMap_two, Function.comp_apply]
        rfl,
       fun {_} r ↦ Empty.elim r⟩)

/-- Definitional equality for the underlying map of
`OmegaGroupRepresentation.doublePreimageOmegaGroupHom`. -/
lemma doublePreimageOmegaGroupHom_def :
    (doublePreimageOmegaGroupHom : AsBoolRing (Set ℕ) → AsBoolRing (Set ℕ)) =
      fun x ↦ toBoolRing ((fun n : ℕ ↦ 2 * n) ⁻¹' ofBoolRing x) := by rfl

/-- Evaluating `doublePreimageOmegaGroupHom` takes the preimage under $n \mapsto 2n$. -/
@[simp, grind =] lemma doublePreimageOmegaGroupHom_apply (x : AsBoolRing (Set ℕ)) :
    doublePreimageOmegaGroupHom x =
      toBoolRing ((fun n : ℕ ↦ 2 * n) ⁻¹' ofBoolRing x) := by rfl

/-- `OmegaGroupRepresentation.doublePreimageOmegaGroupHom` maps the singleton $\{2\}$ to $\{1\}$. -/
lemma doublePreimageOmegaGroupHom_singleton_two :
    doublePreimageOmegaGroupHom (toBoolRing {2}) = toBoolRing {1} := by
  apply ofBoolRing.injective
  ext n
  simp only [doublePreimageOmegaGroupHom_apply, ofBoolRing_toBoolRing, Set.mem_preimage,
    Set.mem_singleton_iff]
  omega

/-- `OmegaGroupRepresentation.doublePreimageOmegaGroupHom` is not the identity map on
`AsBoolRing (Set ℕ)` (it maps $\{2\}$ to $\{1\}$). -/
lemma doublePreimageOmegaGroupHom_ne_id :
    (doublePreimageOmegaGroupHom : AsBoolRing (Set ℕ) → AsBoolRing (Set ℕ)) ≠ id := by
  intro h
  have h2 := congrArg ofBoolRing (congr_fun h (toBoolRing {2}))
  rw [doublePreimageOmegaGroupHom_singleton_two, id_eq, ofBoolRing_toBoolRing,
    ofBoolRing_toBoolRing] at h2
  have h1 := (Set.ext_iff.mp h2 1).mp rfl
  simp only [Set.mem_singleton_iff] at h1
  omega

/-- Pairing `OmegaGroupRepresentation.doublePreimageOmegaGroupHom` with itself yields a
non-identity morphism of `OmegaGroupRepresentation.mulLeftBooleanRing (AsBoolRing (Set ℕ))` over
`(mulLanguage, mulLanguage)`. -/
lemma isMorphism_doublePreimageOmegaGroupHom : IsMorphism
    (mulLeftBooleanRing (AsBoolRing (Set ℕ)))
    (mulLeftBooleanRing (AsBoolRing (Set ℕ)))
    doublePreimageOmegaGroupHom doublePreimageOmegaGroupHom :=
  ⟨fun {_} ω a ↦ doublePreimageOmegaGroupHom.map_funMap ω a, fun _ _ ↦ rfl⟩

/-- Concrete satisfiability witness for `OmegaGroupRepresentation.IsMorphism` over `mulLanguage`
on `AsBoolRing (Set ℕ)` using `OmegaGroupRepresentation.doublePreimageOmegaGroupHom`. -/
lemma exists_isMorphism_nontrivial :
    ∃ (A : Type) (_ : Nontrivial A) (_ : AddCommGroup A) (_ : Language.Structure mulLanguage A)
      (g : OmegaGroupRepresentation mulLanguage mulLanguage A A)
      (h₁ : {h : OmegaGroupHom mulLanguage A A // (h : A → A) ≠ id})
      (h₂ : OmegaGroupHom mulLanguage A A),
      IsMorphism g g h₁.1 h₂ :=
  ⟨AsBoolRing (Set ℕ), nontrivial_asBoolRing (Set ℕ), inferInstance, inferInstance,
    mulLeftBooleanRing (AsBoolRing (Set ℕ)),
    ⟨doublePreimageOmegaGroupHom, doublePreimageOmegaGroupHom_ne_id⟩,
    doublePreimageOmegaGroupHom, isMorphism_doublePreimageOmegaGroupHom⟩

/-- The zero `OmegaGroupHom` over `mulLanguage` into a `NonUnitalNonAssocSemiring`. -/
def zeroMulOmegaGroupHom (A B : Type*) [AddZeroClass A] [Mul A]
    [NonUnitalNonAssocSemiring B] : OmegaGroupHom mulLanguage A B :=
  OmegaGroupHom.mk 0
    (isOmegaGroupHom_iff.mpr
      ⟨mulLanguage_functions_elim fun _ _ ↦ by
        simp only [AddMonoidHom.zero_apply, Function.comp_apply, mulLanguage_funMap_two, zero_mul],
       fun {_} r ↦ Empty.elim r⟩)

/-- The underlying map of `OmegaGroupRepresentation.zeroMulOmegaGroupHom A B` is constant `0`. -/
lemma zeroMulOmegaGroupHom_def (A B : Type*) [AddZeroClass A] [Mul A]
    [NonUnitalNonAssocSemiring B] :
    (zeroMulOmegaGroupHom A B : A → B) = fun _ ↦ 0 := by rfl

/-- Evaluating `zeroMulOmegaGroupHom A B` at any element yields `0`. -/
@[simp, grind =] lemma zeroMulOmegaGroupHom_apply {A B : Type*}
    [AddZeroClass A] [Mul A] [NonUnitalNonAssocSemiring B] (a : A) :
    zeroMulOmegaGroupHom A B a = 0 := by rfl

/-- On any nontrivial Boolean ring $R$, the pair `(0, id)` is not a morphism of
`OmegaGroupRepresentation.mulLeftBooleanRing R` over `(mulLanguage, mulLanguage)`. -/
lemma not_isMorphism_zeroMulOmegaGroupHom_id (R : Type*) [BooleanRing R] [Nontrivial R] :
    ¬ IsMorphism (mulLeftBooleanRing R) (mulLeftBooleanRing R)
      (zeroMulOmegaGroupHom R R) (OmegaGroupHom.id mulLanguage R) := by
  intro hm
  have h1 := hm.map_apply 1 1
  simp only [mulLeftBooleanRing_apply, mul_one, zeroMulOmegaGroupHom_apply,
    OmegaGroupHom.id_apply] at h1
  exact one_ne_zero h1

/-- The zero `OmegaGroupHom` over `FirstOrder.Language.empty` between additive carriers
with zero. -/
def zeroEmptyOmegaGroupHom (A B : Type*) [AddZeroClass A] [AddZeroClass B]
    [Language.Structure Language.empty A] [Language.Structure Language.empty B] :
    OmegaGroupHom Language.empty A B :=
  OmegaGroupHom.mk 0
    (isOmegaGroupHom_iff.mpr ⟨fun {_} ω ↦ Empty.elim ω, fun {_} r ↦ Empty.elim r⟩)

/-- The underlying map of `OmegaGroupRepresentation.zeroEmptyOmegaGroupHom A B` is constant
`0`. -/
lemma zeroEmptyOmegaGroupHom_def (A B : Type*) [AddZeroClass A] [AddZeroClass B]
    [Language.Structure Language.empty A] [Language.Structure Language.empty B] :
    (zeroEmptyOmegaGroupHom A B : A → B) = fun _ ↦ 0 := by rfl

/-- Evaluating `zeroEmptyOmegaGroupHom A B` at any element yields `0`. -/
@[simp, grind =] lemma zeroEmptyOmegaGroupHom_apply {A B : Type*} [AddZeroClass A] [AddZeroClass B]
    [Language.Structure Language.empty A] [Language.Structure Language.empty B] (a : A) :
    zeroEmptyOmegaGroupHom A B a = 0 := by rfl

/-- On any nontrivial non-associative semiring $R$ equipped with a
`FirstOrder.Language.empty`-structure, the pair `(0, id)` is not a morphism of
`OmegaGroupRepresentation.mulLeftEmpty R`. -/
lemma not_isMorphism_zeroEmptyOmegaGroupHom_id (R : Type*) [NonAssocSemiring R] [Nontrivial R]
    [Language.Structure Language.empty R] :
    ¬ IsMorphism (mulLeftEmpty R) (mulLeftEmpty R)
      (zeroEmptyOmegaGroupHom R R) (OmegaGroupHom.id Language.empty R) := by
  intro hm
  have h1 := hm.map_apply 1 1
  simp only [mulLeftEmpty_apply, mul_one, zeroEmptyOmegaGroupHom_apply,
    OmegaGroupHom.id_apply] at h1
  exact one_ne_zero h1

/-- Concrete non-tautology witness for `OmegaGroupRepresentation.IsMorphism` over `mulLanguage`
on `AsBoolRing (Set ℕ)`. -/
lemma exists_not_isMorphism :
    ∃ (A : Type) (_ : Nontrivial A) (_ : AddCommGroup A) (_ : Language.Structure mulLanguage A)
      (g : OmegaGroupRepresentation mulLanguage mulLanguage A A)
      (h₁ h₂ : OmegaGroupHom mulLanguage A A),
      ¬ IsMorphism g g h₁ h₂ := by
  have : Nontrivial (AsBoolRing (Set ℕ)) := nontrivial_asBoolRing (Set ℕ)
  exact ⟨AsBoolRing (Set ℕ), this, inferInstance, inferInstance,
    mulLeftBooleanRing (AsBoolRing (Set ℕ)),
    zeroMulOmegaGroupHom (AsBoolRing (Set ℕ)) (AsBoolRing (Set ℕ)),
    OmegaGroupHom.id mulLanguage (AsBoolRing (Set ℕ)),
    not_isMorphism_zeroMulOmegaGroupHom_id (AsBoolRing (Set ℕ))⟩

end OmegaGroupRepresentation

end RepresentationWitnesses
