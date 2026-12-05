module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.CategoryTheory.EqToHom

import Mathlib.Data.Set.Basic

/-!
# Tilson Semigroupoids, Identities, Idempotents, and Categorical Bridges

This module develops the foundational theory of two-sorted *Tilson semigroupoids* (directed
graphs equipped with a partial associative multiplication on composable arrow pairs), their
morphisms and isomorphisms, local identities and idempotents, vertex endomorphism semigroups,
the two-way algebraic bridges to semigroups and categories, and concrete finite separation
witnesses.

## Main declarations

- `PaperLib.CategoryTheory.Semigroupoid`: bundled structure on arrow carrier `S` and object carrier
  `Obj` with maps `dom, cod : S → Obj` and partial associative multiplication `mul s t h` on pairs
  satisfying `dom s = cod t`.
- `PaperLib.CategoryTheory.Semigroupoid.Comp`,
  `PaperLib.CategoryTheory.Semigroupoid.composablePairs`,
  `PaperLib.CategoryTheory.Semigroupoid.mulPair`, `PaperLib.CategoryTheory.Semigroupoid.op`:
  composability relation, set of composable pairs, bundled pair multiplication, and opposite
  semigroupoid.
- `PaperLib.CategoryTheory.Semigroupoid.Hom`, `PaperLib.CategoryTheory.Semigroupoid.Iso`: bundled
  morphisms and isomorphisms of semigroupoids with identity, composition, symmetry, and
  transitivity.
- `PaperLib.CategoryTheory.Semigroupoid.IsIdentityOver`,
  `PaperLib.CategoryTheory.Semigroupoid.IsIdentity`,
  `PaperLib.CategoryTheory.Semigroupoid.HasIdentities`,
  `PaperLib.CategoryTheory.Semigroupoid.IsIdempotent`,
  `PaperLib.CategoryTheory.Semigroupoid.idempotents`,
  `PaperLib.CategoryTheory.Semigroupoid.EndArrow`,
  `PaperLib.CategoryTheory.Semigroupoid.Hom.endArrowMulHom`,
  `PaperLib.CategoryTheory.Semigroupoid.IsIdentityOver.endArrowMonoid`,
  `PaperLib.CategoryTheory.Semigroupoid.HasIdentities.endArrowMonoid`: vertex identities,
  uniqueness of identities at a vertex, idempotent loops, the canonical vertex endomorphism
  subsemigroup `Semigroup (𝒮.EndArrow u)` (and monoid under a vertex identity), and restriction of
  morphisms.
- `PaperLib.CategoryTheory.Semigroupoid.ofSemigroup`,
  `PaperLib.CategoryTheory.Semigroupoid.toSemigroup`,
  `PaperLib.CategoryTheory.Semigroupoid.HasIdentities.toMonoid`,
  `PaperLib.CategoryTheory.Semigroupoid.semigroupEquivSemigroupoidPUnit`: equivalence between
  semigroups on `S` and single-object semigroupoids `Semigroupoid S PUnit`, with the monoid
  specialization.
- `PaperLib.CategoryTheory.Semigroupoid.ofCategory`,
  `PaperLib.CategoryTheory.Semigroupoid.ArrowHom`,
  `PaperLib.CategoryTheory.Semigroupoid.HasIdentities.toCategory`,
  `PaperLib.CategoryTheory.Semigroupoid.HasIdentities.isoOfCategory`: bridge between Mathlib
  categories and semigroupoids possessing identities at every object.
- `PaperLib.CategoryTheory.Semigroupoid.directedEdgeSemigroupoid`,
  `PaperLib.CategoryTheory.Semigroupoid.halfUnitalSemigroupoid`,
  `PaperLib.CategoryTheory.Semigroupoid.isEmpty_iso_halfUnitalSemigroupoid_ofCategory`,
  `PaperLib.CategoryTheory.Semigroupoid.isEmpty_iso_halfUnitalSemigroupoid_ofSemigroup`: concrete
  `[Nontrivial]` separation witnesses establishing the sharpness of self-composability in
  `IsIdentity` and separating semigroupoids from both single-object semigroups and categories.

## References

- B. R. Tilson, "Categories as algebra: An essential ingredient in the theory of monoids",
  *J. Pure Appl. Algebra* **48** (1987), no. 1–2, 83–198, `doi:10.1016/0022-4049(87)90108-3`.
- S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Grad. Texts in Math. **5**,
  Springer-Verlag, New York, 1998, `ISBN 978-0-387-98403-2`, `doi:10.1007/978-1-4757-4721-8`,
  MR1712872, Zbl 0906.18001.
- M. V. Lawson, *Inverse Semigroups: The Theory of Partial Symmetries*, World Scientific,
  River Edge, NJ, 1998, `ISBN 978-981-02-3316-7`.
-/

public section

open _root_.CategoryTheory

namespace PaperLib.CategoryTheory

universe u v u₁ v₁ u₂ v₂ u₃ v₃

/-- A Tilson semigroupoid with arrow carrier `S` and object (vertex) carrier `Obj`, equipped with
domain and codomain maps `dom, cod : S → Obj` and a partial associative multiplication `mul s t h`
defined whenever `dom s = cod t`.

Following Tilson's algebraic composition convention, `mul s t h` represents the product $st$ of
arrows $X \xrightarrow{t} Y \xrightarrow{s} Z$ with $d(s) = Y = c(t)$, satisfying $d(st) = d(t)$
and $c(st) = c(s)$. -/
@[ext]
structure Semigroupoid (S : Type u) (Obj : Type v) where
  /-- Domain (source) map $d : \mathcal{S} \to \mathcal{S}^{(0)}$. -/
  dom : S → Obj
  /-- Codomain (target) map $c : \mathcal{S} \to \mathcal{S}^{(0)}$. -/
  cod : S → Obj
  /-- Multiplication $\mu(s, t) = st$ on composable pairs with $d(s) = c(t)$. -/
  mul : ∀ (s t : S), dom s = cod t → S
  /-- Domain of a composite: $d(st) = d(t)$. -/
  dom_mul : ∀ {s t : S} (h : dom s = cod t), dom (mul s t h) = dom t
  /-- Codomain of a composite: $c(st) = c(s)$. -/
  cod_mul : ∀ {s t : S} (h : dom s = cod t), cod (mul s t h) = cod s
  /-- Associativity $(ps)t = p(st)$ on composable triples. -/
  mul_assoc : ∀ {p s t : S} (hps : dom p = cod s) (hst : dom s = cod t),
    mul (mul p s hps) t ((dom_mul hps).trans hst) =
      mul p (mul s t hst) (hps.trans (cod_mul hst).symm)

namespace Semigroupoid

attribute [simp, grind =] dom_mul cod_mul

/-! ### 1. Composability, Composable Pairs, Congruence, and Opposite Semigroupoid -/

section Composability

variable {S : Type u} {Obj : Type v}

/-- Pointwise extensionality criterion for two `Semigroupoid` structures on the same carriers,
avoiding heterogeneous equality on `mul`. -/
lemma ext_of_eq {𝒮₁ 𝒮₂ : Semigroupoid S Obj}
    (hdom : ∀ s, 𝒮₁.dom s = 𝒮₂.dom s) (hcod : ∀ s, 𝒮₁.cod s = 𝒮₂.cod s)
    (hmul : ∀ (s t : S) (h₁ : 𝒮₁.dom s = 𝒮₁.cod t) (h₂ : 𝒮₂.dom s = 𝒮₂.cod t),
      𝒮₁.mul s t h₁ = 𝒮₂.mul s t h₂) :
    𝒮₁ = 𝒮₂ := by
  rcases 𝒮₁ with ⟨d₁, c₁, m₁, _, _, _⟩
  rcases 𝒮₂ with ⟨d₂, c₂, m₂, _, _, _⟩
  have hd : d₁ = d₂ := funext hdom
  have hc : c₁ = c₂ := funext hcod
  subst hd hc
  have hm : m₁ = m₂ := funext fun s ↦ funext fun t ↦ funext fun h ↦ hmul s t h h
  subst hm; rfl

/-- Two arrows `s, t : S` in `𝒮` are composable (`𝒮.Comp s t`) if `𝒮.dom s = 𝒮.cod t`. -/
@[expose, implicit_reducible]
def Comp (𝒮 : Semigroupoid S Obj) (s t : S) : Prop := 𝒮.dom s = 𝒮.cod t

lemma comp_def (𝒮 : Semigroupoid S Obj) (s t : S) : 𝒮.Comp s t = (𝒮.dom s = 𝒮.cod t) := rfl

@[grind =]
lemma comp_iff (𝒮 : Semigroupoid S Obj) {s t : S} : 𝒮.Comp s t ↔ 𝒮.dom s = 𝒮.cod t := Iff.rfl

/-- The set $\mathcal{S}^{(2)} \subseteq S \times S$ of composable arrow pairs in `𝒮`. -/
@[expose]
def composablePairs (𝒮 : Semigroupoid S Obj) : Set (S × S) := {p : S × S | 𝒮.Comp p.1 p.2}

lemma composablePairs_def (𝒮 : Semigroupoid S Obj) :
    𝒮.composablePairs = {p : S × S | 𝒮.Comp p.1 p.2} := rfl

@[simp, grind =]
lemma mem_composablePairs_iff {𝒮 : Semigroupoid S Obj} {p : S × S} :
    p ∈ 𝒮.composablePairs ↔ 𝒮.Comp p.1 p.2 := Iff.rfl

/-- Partial multiplication viewed as a total map $\mu : \mathcal{S}^{(2)} \to \mathcal{S}$ on
`𝒮.composablePairs`. -/
@[expose]
def mulPair (𝒮 : Semigroupoid S Obj) (p : 𝒮.composablePairs) : S := 𝒮.mul p.1.1 p.1.2 p.2

lemma mulPair_def (𝒮 : Semigroupoid S Obj) (p : 𝒮.composablePairs) :
    𝒮.mulPair p = 𝒮.mul p.1.1 p.1.2 p.2 := rfl

@[simp, grind =]
lemma mulPair_mk (𝒮 : Semigroupoid S Obj) (p : S × S) (hp : p ∈ 𝒮.composablePairs) :
    𝒮.mulPair ⟨p, hp⟩ = 𝒮.mul p.1 p.2 hp := rfl

@[simp, grind =]
lemma dom_mulPair (𝒮 : Semigroupoid S Obj) (p : 𝒮.composablePairs) :
    𝒮.dom (𝒮.mulPair p) = 𝒮.dom p.1.2 := 𝒮.dom_mul p.2

@[simp, grind =]
lemma cod_mulPair (𝒮 : Semigroupoid S Obj) (p : 𝒮.composablePairs) :
    𝒮.cod (𝒮.mulPair p) = 𝒮.cod p.1.1 := 𝒮.cod_mul p.2

/-- If `p` is composable with `s` and `s` is composable with `t`, then `ps` is composable with
`t`. -/
lemma comp_mul_left {𝒮 : Semigroupoid S Obj} {p s t : S}
    (hps : 𝒮.Comp p s) (hst : 𝒮.Comp s t) : 𝒮.Comp (𝒮.mul p s hps) t :=
  (𝒮.dom_mul hps).trans hst

/-- If `p` is composable with `s` and `s` is composable with `t`, then `p` is composable with
`st`. -/
lemma comp_mul_right {𝒮 : Semigroupoid S Obj} {p s t : S}
    (hps : 𝒮.Comp p s) (hst : 𝒮.Comp s t) : 𝒮.Comp p (𝒮.mul s t hst) :=
  hps.trans (𝒮.cod_mul hst).symm

@[simp, grind =]
lemma comp_mul_left_iff {𝒮 : Semigroupoid S Obj} {p s t : S} (hps : 𝒮.Comp p s) :
    𝒮.Comp (𝒮.mul p s hps) t ↔ 𝒮.Comp s t :=
  ⟨fun h ↦ (𝒮.dom_mul hps).symm.trans h, comp_mul_left hps⟩

@[simp, grind =]
lemma comp_mul_right_iff {𝒮 : Semigroupoid S Obj} {p s t : S} (hst : 𝒮.Comp s t) :
    𝒮.Comp p (𝒮.mul s t hst) ↔ 𝒮.Comp p s :=
  ⟨fun h ↦ h.trans (𝒮.cod_mul hst), fun h ↦ comp_mul_right h hst⟩

/-- Congruence for `Semigroupoid.mul` across equal arrows and arbitrary composability proofs. -/
lemma mul_congr (𝒮 : Semigroupoid S Obj) {s₁ s₂ t₁ t₂ : S}
    (hs : s₁ = s₂) (ht : t₁ = t₂) (h₁ : 𝒮.Comp s₁ t₁) (h₂ : 𝒮.Comp s₂ t₂) :
    𝒮.mul s₁ t₁ h₁ = 𝒮.mul s₂ t₂ h₂ := by
  subst hs ht; rfl

/-- Associativity of `Semigroupoid.mul` with arbitrary outer composability witnesses. -/
lemma mul_assoc' (𝒮 : Semigroupoid S Obj) {p s t : S}
    (hps : 𝒮.Comp p s) (hst : 𝒮.Comp s t)
    (hpst_l : 𝒮.Comp (𝒮.mul p s hps) t) (hpst_r : 𝒮.Comp p (𝒮.mul s t hst)) :
    𝒮.mul (𝒮.mul p s hps) t hpst_l = 𝒮.mul p (𝒮.mul s t hst) hpst_r :=
  𝒮.mul_assoc hps hst

/-- The opposite semigroupoid $\mathcal{S}^{\mathrm{op}}$, obtained by swapping `dom` and `cod`
and reversing partial multiplication (`𝒮.op.mul s t h = 𝒮.mul t s h.symm`). -/
@[expose]
def op (𝒮 : Semigroupoid S Obj) : Semigroupoid S Obj where
  dom := 𝒮.cod
  cod := 𝒮.dom
  mul s t h := 𝒮.mul t s h.symm
  dom_mul h := 𝒮.cod_mul h.symm
  cod_mul h := 𝒮.dom_mul h.symm
  mul_assoc hps hst := (𝒮.mul_assoc hst.symm hps.symm).symm

lemma op_def (𝒮 : Semigroupoid S Obj) :
    𝒮.op.dom = 𝒮.cod ∧ 𝒮.op.cod = 𝒮.dom ∧
      ∀ (s t : S) (h : 𝒮.op.Comp s t), 𝒮.op.mul s t h = 𝒮.mul t s h.symm :=
  ⟨rfl, rfl, fun _ _ _ ↦ rfl⟩

@[simp, grind =] lemma op_dom (𝒮 : Semigroupoid S Obj) (s : S) : 𝒮.op.dom s = 𝒮.cod s := rfl

@[simp, grind =] lemma op_cod (𝒮 : Semigroupoid S Obj) (s : S) : 𝒮.op.cod s = 𝒮.dom s := rfl

@[simp, grind =]
lemma op_comp_iff (𝒮 : Semigroupoid S Obj) {s t : S} : 𝒮.op.Comp s t ↔ 𝒮.Comp t s :=
  ⟨Eq.symm, Eq.symm⟩

@[simp, grind =]
lemma op_mul (𝒮 : Semigroupoid S Obj) (s t : S) (h : 𝒮.op.Comp s t) :
    𝒮.op.mul s t h = 𝒮.mul t s h.symm := rfl

@[simp, grind =]
lemma op_op (𝒮 : Semigroupoid S Obj) : 𝒮.op.op = 𝒮 := by cases 𝒮; rfl

end Composability

/-! ### 2. Bundled Morphisms and Isomorphisms of Semigroupoids -/

/-- A bundled morphism $(\varphi, \varphi_0) : \mathcal{S} \to \mathcal{T}$ of Tilson
semigroupoids, consisting of an arrow map `toFun : S₁ → S₂` and an object map
`objMap : Obj₁ → Obj₂` preserving domains, codomains, and composable products. -/
@[ext]
structure Hom {S₁ : Type u₁} {Obj₁ : Type v₁} {S₂ : Type u₂} {Obj₂ : Type v₂}
    (𝒮 : Semigroupoid S₁ Obj₁) (𝒯 : Semigroupoid S₂ Obj₂) where
  /-- Underlying map on arrows $\varphi : \mathcal{S} \to \mathcal{T}$. -/
  toFun : S₁ → S₂
  /-- Underlying map on objects $\varphi_0 : \mathcal{S}^{(0)} \to \mathcal{T}^{(0)}$. -/
  objMap : Obj₁ → Obj₂
  /-- Domain intertwining law $d(\varphi(s)) = \varphi_0(d(s))$. -/
  map_dom : ∀ s : S₁, 𝒯.dom (toFun s) = objMap (𝒮.dom s)
  /-- Codomain intertwining law $c(\varphi(s)) = \varphi_0(c(s))$. -/
  map_cod : ∀ s : S₁, 𝒯.cod (toFun s) = objMap (𝒮.cod s)
  /-- Multiplicativity on composable arrow pairs. -/
  map_mul : ∀ {s t : S₁} (h : 𝒮.Comp s t),
    toFun (𝒮.mul s t h) =
      𝒯.mul (toFun s) (toFun t) ((map_dom s).trans ((congrArg objMap h).trans (map_cod t).symm))

namespace Hom

attribute [simp, grind =] map_dom map_cod map_mul

variable {S₁ : Type u₁} {Obj₁ : Type v₁} {S₂ : Type u₂} {Obj₂ : Type v₂}
  {S₃ : Type u₃} {Obj₃ : Type v₃}
  {𝒮 : Semigroupoid S₁ Obj₁} {𝒯 : Semigroupoid S₂ Obj₂} {𝒰 : Semigroupoid S₃ Obj₃}

/-- A semigroupoid morphism maps composable arrow pairs to composable arrow pairs. -/
lemma map_comp (φ : Hom 𝒮 𝒯) {s t : S₁} (h : 𝒮.Comp s t) : 𝒯.Comp (φ.toFun s) (φ.toFun t) :=
  (φ.map_dom s).trans ((congrArg φ.objMap h).trans (φ.map_cod t).symm)

/-- Multiplicativity of a semigroupoid morphism with an arbitrary target composability witness. -/
lemma map_mul' (φ : Hom 𝒮 𝒯) {s t : S₁} (h : 𝒮.Comp s t)
    (h' : 𝒯.Comp (φ.toFun s) (φ.toFun t)) :
    φ.toFun (𝒮.mul s t h) = 𝒯.mul (φ.toFun s) (φ.toFun t) h' :=
  φ.map_mul h

/-- Identity morphism on a semigroupoid `𝒮`. -/
@[expose]
def id (𝒮 : Semigroupoid S₁ Obj₁) : Hom 𝒮 𝒮 where
  toFun := _root_.id
  objMap := _root_.id
  map_dom _ := rfl
  map_cod _ := rfl
  map_mul _ := rfl

lemma id_def (𝒮 : Semigroupoid S₁ Obj₁) :
    Hom.id 𝒮 = ⟨_root_.id, _root_.id, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] lemma id_toFun (𝒮 : Semigroupoid S₁ Obj₁) (s : S₁) : (Hom.id 𝒮).toFun s = s := rfl

@[simp, grind =]
lemma id_objMap (𝒮 : Semigroupoid S₁ Obj₁) (u : Obj₁) : (Hom.id 𝒮).objMap u = u := rfl

/-- Composition $\psi \circ \varphi$ of semigroupoid morphisms
$\varphi : \mathcal{S} \to \mathcal{T}$ and $\psi : \mathcal{T} \to \mathcal{U}$. -/
@[expose]
def comp (ψ : Hom 𝒯 𝒰) (φ : Hom 𝒮 𝒯) : Hom 𝒮 𝒰 where
  toFun := ψ.toFun ∘ φ.toFun
  objMap := ψ.objMap ∘ φ.objMap
  map_dom s := (ψ.map_dom (φ.toFun s)).trans (congrArg ψ.objMap (φ.map_dom s))
  map_cod s := (ψ.map_cod (φ.toFun s)).trans (congrArg ψ.objMap (φ.map_cod s))
  map_mul h := (congrArg ψ.toFun (φ.map_mul h)).trans (ψ.map_mul (φ.map_comp h))

lemma comp_def (ψ : Hom 𝒯 𝒰) (φ : Hom 𝒮 𝒯) :
    (ψ.comp φ).toFun = ψ.toFun ∘ φ.toFun ∧ (ψ.comp φ).objMap = ψ.objMap ∘ φ.objMap :=
  ⟨rfl, rfl⟩

@[simp, grind =]
lemma comp_toFun (ψ : Hom 𝒯 𝒰) (φ : Hom 𝒮 𝒯) (s : S₁) : (ψ.comp φ).toFun s = ψ.toFun (φ.toFun s) :=
  rfl

@[simp, grind =]
lemma comp_objMap (ψ : Hom 𝒯 𝒰) (φ : Hom 𝒮 𝒯) (u : Obj₁) :
    (ψ.comp φ).objMap u = ψ.objMap (φ.objMap u) := rfl

@[simp, grind =] lemma comp_id (φ : Hom 𝒮 𝒯) : φ.comp (Hom.id 𝒮) = φ := by ext <;> rfl

@[simp, grind =] lemma id_comp (φ : Hom 𝒮 𝒯) : (Hom.id 𝒯).comp φ = φ := by ext <;> rfl

/-- Associativity of `Hom.comp`. -/
lemma comp_assoc {S₄ : Type*} {Obj₄ : Type*} {𝒱 : Semigroupoid S₄ Obj₄}
    (χ : Hom 𝒰 𝒱) (ψ : Hom 𝒯 𝒰) (φ : Hom 𝒮 𝒯) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := by ext <;> rfl

end Hom

/-- A bundled isomorphism $(\varphi, \varphi_0) : \mathcal{S} \simeq \mathcal{T}$ of Tilson
semigroupoids, consisting of bijections `arrowEquiv : S₁ ≃ S₂` and `objEquiv : Obj₁ ≃ Obj₂`
intertwining domains, codomains, and partial multiplication. -/
@[ext]
structure Iso {S₁ : Type u₁} {Obj₁ : Type v₁} {S₂ : Type u₂} {Obj₂ : Type v₂}
    (𝒮 : Semigroupoid S₁ Obj₁) (𝒯 : Semigroupoid S₂ Obj₂) where
  /-- Equivalence on arrows $\varphi : \mathcal{S} \simeq \mathcal{T}$. -/
  arrowEquiv : S₁ ≃ S₂
  /-- Equivalence on objects $\varphi_0 : \mathcal{S}^{(0)} \simeq \mathcal{T}^{(0)}$. -/
  objEquiv : Obj₁ ≃ Obj₂
  /-- Domain intertwining law $d(\varphi(s)) = \varphi_0(d(s))$. -/
  map_dom : ∀ s : S₁, 𝒯.dom (arrowEquiv s) = objEquiv (𝒮.dom s)
  /-- Codomain intertwining law $c(\varphi(s)) = \varphi_0(c(s))$. -/
  map_cod : ∀ s : S₁, 𝒯.cod (arrowEquiv s) = objEquiv (𝒮.cod s)
  /-- Multiplicativity on composable arrow pairs. -/
  map_mul : ∀ {s t : S₁} (h : 𝒮.Comp s t),
    arrowEquiv (𝒮.mul s t h) =
      𝒯.mul (arrowEquiv s) (arrowEquiv t)
        ((map_dom s).trans ((congrArg objEquiv h).trans (map_cod t).symm))

namespace Iso

attribute [simp, grind =] map_dom map_cod map_mul

variable {S₁ : Type u₁} {Obj₁ : Type v₁} {S₂ : Type u₂} {Obj₂ : Type v₂}
  {S₃ : Type u₃} {Obj₃ : Type v₃}
  {𝒮 : Semigroupoid S₁ Obj₁} {𝒯 : Semigroupoid S₂ Obj₂} {𝒰 : Semigroupoid S₃ Obj₃}

/-- Underlying forward semigroupoid morphism of a bundled isomorphism `e : Iso 𝒮 𝒯`. -/
@[expose]
def toHom (e : Iso 𝒮 𝒯) : Hom 𝒮 𝒯 where
  toFun := e.arrowEquiv
  objMap := e.objEquiv
  map_dom := e.map_dom
  map_cod := e.map_cod
  map_mul := e.map_mul

lemma toHom_def (e : Iso 𝒮 𝒯) :
    e.toHom = ⟨e.arrowEquiv, e.objEquiv, e.map_dom, e.map_cod, e.map_mul⟩ := rfl

@[simp, grind =] lemma toHom_toFun (e : Iso 𝒮 𝒯) (s : S₁) : e.toHom.toFun s = e.arrowEquiv s := rfl

@[simp, grind =] lemma toHom_objMap (e : Iso 𝒮 𝒯) (u : Obj₁) : e.toHom.objMap u = e.objEquiv u :=
  rfl

@[simp, grind =]
lemma map_comp_iff (e : Iso 𝒮 𝒯) {s t : S₁} :
    𝒯.Comp (e.arrowEquiv s) (e.arrowEquiv t) ↔ 𝒮.Comp s t := by
  simp only [comp_iff, e.map_dom, e.map_cod, Equiv.apply_eq_iff_eq]

/-- Identity isomorphism on a semigroupoid `𝒮`. -/
@[expose]
def refl (𝒮 : Semigroupoid S₁ Obj₁) : Iso 𝒮 𝒮 where
  arrowEquiv := Equiv.refl S₁
  objEquiv := Equiv.refl Obj₁
  map_dom _ := rfl
  map_cod _ := rfl
  map_mul _ := rfl

@[simp, grind =]
lemma refl_arrowEquiv (𝒮 : Semigroupoid S₁ Obj₁) : (Iso.refl 𝒮).arrowEquiv = Equiv.refl S₁ := rfl

@[simp, grind =]
lemma refl_objEquiv (𝒮 : Semigroupoid S₁ Obj₁) : (Iso.refl 𝒮).objEquiv = Equiv.refl Obj₁ := rfl

/-- Inverse isomorphism $e^{-1} : \mathcal{T} \simeq \mathcal{S}$ of `e : Iso 𝒮 𝒯`. -/
@[expose]
def symm (e : Iso 𝒮 𝒯) : Iso 𝒯 𝒮 where
  arrowEquiv := e.arrowEquiv.symm
  objEquiv := e.objEquiv.symm
  map_dom s' := e.objEquiv.injective <| by
    rw [Equiv.apply_symm_apply, ← e.map_dom, Equiv.apply_symm_apply]
  map_cod s' := e.objEquiv.injective <| by
    rw [Equiv.apply_symm_apply, ← e.map_cod, Equiv.apply_symm_apply]
  map_mul {s' t'} h' := e.arrowEquiv.injective <| by
    have h : 𝒮.Comp (e.arrowEquiv.symm s') (e.arrowEquiv.symm t') :=
      (e.map_comp_iff (s := e.arrowEquiv.symm s') (t := e.arrowEquiv.symm t')).mp
        (by rw [comp_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact h')
    exact (e.arrowEquiv.apply_symm_apply _).trans <|
      (𝒯.mul_congr (e.arrowEquiv.apply_symm_apply s').symm
        (e.arrowEquiv.apply_symm_apply t').symm h' _).trans (e.map_mul h).symm

@[simp, grind =] lemma symm_arrowEquiv (e : Iso 𝒮 𝒯) : e.symm.arrowEquiv = e.arrowEquiv.symm := rfl

@[simp, grind =] lemma symm_objEquiv (e : Iso 𝒮 𝒯) : e.symm.objEquiv = e.objEquiv.symm := rfl

@[simp, grind =] lemma symm_symm (e : Iso 𝒮 𝒯) : e.symm.symm = e := by ext <;> rfl

/-- Transitive composition of semigroupoid isomorphisms `e₁ : Iso 𝒮 𝒯` and `e₂ : Iso 𝒯 𝒰`. -/
@[expose]
def trans (e₁ : Iso 𝒮 𝒯) (e₂ : Iso 𝒯 𝒰) : Iso 𝒮 𝒰 where
  arrowEquiv := e₁.arrowEquiv.trans e₂.arrowEquiv
  objEquiv := e₁.objEquiv.trans e₂.objEquiv
  map_dom s := by simp only [Equiv.trans_apply, map_dom]
  map_cod s := by simp only [Equiv.trans_apply, map_cod]
  map_mul h := (congrArg e₂.arrowEquiv (e₁.map_mul h)).trans (e₂.map_mul (e₁.toHom.map_comp h))

@[simp, grind =]
lemma trans_arrowEquiv (e₁ : Iso 𝒮 𝒯) (e₂ : Iso 𝒯 𝒰) :
    (e₁.trans e₂).arrowEquiv = e₁.arrowEquiv.trans e₂.arrowEquiv := rfl

@[simp, grind =]
lemma trans_objEquiv (e₁ : Iso 𝒮 𝒯) (e₂ : Iso 𝒯 𝒰) :
    (e₁.trans e₂).objEquiv = e₁.objEquiv.trans e₂.objEquiv := rfl

@[simp]
lemma symm_toHom_comp_toHom (e : Iso 𝒮 𝒯) : e.symm.toHom.comp e.toHom = Hom.id 𝒮 := by ext <;> simp

@[simp]
lemma toHom_comp_symm_toHom (e : Iso 𝒮 𝒯) : e.toHom.comp e.symm.toHom = Hom.id 𝒯 := by ext <;> simp

end Iso

/-! ### 3. Local Identities, Idempotents, and Vertex Endomorphism Semigroups -/

section IdentitiesAndIdempotents

variable {S : Type u} {Obj : Type v}

/-- An arrow `e : S` is an *identity over* the vertex `u : Obj` in `𝒮` (`1_u`) if `dom e = u`,
`cod e = u`, and `e` acts as a left and right unit on all arrows composable with `e`. -/
@[expose]
def IsIdentityOver (𝒮 : Semigroupoid S Obj) (u : Obj) (e : S) : Prop :=
  𝒮.dom e = u ∧ 𝒮.cod e = u ∧
    (∀ (s : S) (hes : 𝒮.Comp e s), 𝒮.mul e s hes = s) ∧
    (∀ (t : S) (hte : 𝒮.Comp t e), 𝒮.mul t e hte = t)

lemma isIdentityOver_def (𝒮 : Semigroupoid S Obj) (u : Obj) (e : S) :
    𝒮.IsIdentityOver u e =
      (𝒮.dom e = u ∧ 𝒮.cod e = u ∧
        (∀ (s : S) (hes : 𝒮.Comp e s), 𝒮.mul e s hes = s) ∧
        (∀ (t : S) (hte : 𝒮.Comp t e), 𝒮.mul t e hte = t)) := rfl

@[grind =]
lemma isIdentityOver_iff {𝒮 : Semigroupoid S Obj} {u : Obj} {e : S} :
    𝒮.IsIdentityOver u e ↔
      𝒮.dom e = u ∧ 𝒮.cod e = u ∧
        (∀ (s : S) (hes : 𝒮.Comp e s), 𝒮.mul e s hes = s) ∧
        (∀ (t : S) (hte : 𝒮.Comp t e), 𝒮.mul t e hte = t) := Iff.rfl

/-- An arrow `e : S` is an *identity* of `𝒮` if it is self-composable (`Comp e e`, i.e. a loop)
and acts as a left and right unit for every composable arrow. -/
@[expose]
def IsIdentity (𝒮 : Semigroupoid S Obj) (e : S) : Prop :=
  𝒮.Comp e e ∧
    (∀ (s : S) (hes : 𝒮.Comp e s), 𝒮.mul e s hes = s) ∧
    (∀ (t : S) (hte : 𝒮.Comp t e), 𝒮.mul t e hte = t)

lemma isIdentity_def (𝒮 : Semigroupoid S Obj) (e : S) :
    𝒮.IsIdentity e =
      (𝒮.Comp e e ∧
        (∀ (s : S) (hes : 𝒮.Comp e s), 𝒮.mul e s hes = s) ∧
        (∀ (t : S) (hte : 𝒮.Comp t e), 𝒮.mul t e hte = t)) := rfl

@[grind =]
lemma isIdentity_iff {𝒮 : Semigroupoid S Obj} {e : S} :
    𝒮.IsIdentity e ↔
      𝒮.Comp e e ∧
        (∀ (s : S) (hes : 𝒮.Comp e s), 𝒮.mul e s hes = s) ∧
        (∀ (t : S) (hte : 𝒮.Comp t e), 𝒮.mul t e hte = t) := Iff.rfl

/-- Every identity over a vertex `u` is an identity arrow of `𝒮`. -/
lemma IsIdentityOver.isIdentity {𝒮 : Semigroupoid S Obj} {u : Obj} {e : S}
    (he : 𝒮.IsIdentityOver u e) : 𝒮.IsIdentity e :=
  ⟨he.1.trans he.2.1.symm, he.2.2.1, he.2.2.2⟩

/-- An arrow is an identity in `𝒮` if and only if it is an identity over some vertex `u : Obj`. -/
theorem isIdentity_iff_exists_isIdentityOver {𝒮 : Semigroupoid S Obj} {e : S} :
    𝒮.IsIdentity e ↔ ∃ u : Obj, 𝒮.IsIdentityOver u e :=
  ⟨fun ⟨hee, hl, hr⟩ ↦ ⟨𝒮.dom e, rfl, hee.symm, hl, hr⟩, fun ⟨_, hu⟩ ↦ hu.isIdentity⟩

/-- Self-composability of an identity arrow. -/
lemma IsIdentity.comp_self {𝒮 : Semigroupoid S Obj} {e : S} (he : 𝒮.IsIdentity e) : 𝒮.Comp e e :=
  he.1

/-- Equality of domain and codomain for an identity arrow. -/
lemma IsIdentity.dom_eq_cod {𝒮 : Semigroupoid S Obj} {e : S} (he : 𝒮.IsIdentity e) :
    𝒮.dom e = 𝒮.cod e := he.1

/-- Left unit law `es = s` for an identity arrow `e`. -/
lemma IsIdentity.mul_left {𝒮 : Semigroupoid S Obj} {e s : S}
    (he : 𝒮.IsIdentity e) (hes : 𝒮.Comp e s) : 𝒮.mul e s hes = s :=
  he.2.1 s hes

/-- Right unit law `te = t` for an identity arrow `e`. -/
lemma IsIdentity.mul_right {𝒮 : Semigroupoid S Obj} {e t : S}
    (he : 𝒮.IsIdentity e) (hte : 𝒮.Comp t e) : 𝒮.mul t e hte = t :=
  he.2.2 t hte

/-- At most one identity arrow can exist over any given vertex `u : Obj`. -/
theorem isIdentityOver_unique {𝒮 : Semigroupoid S Obj} {u : Obj} {e₁ e₂ : S}
    (he₁ : 𝒮.IsIdentityOver u e₁) (he₂ : 𝒮.IsIdentityOver u e₂) : e₁ = e₂ := by
  have hcomp : 𝒮.Comp e₁ e₂ := he₁.1.trans he₂.2.1.symm
  exact (he₂.2.2.2 e₁ hcomp).symm.trans (he₁.2.2.1 e₂ hcomp)

/-- A semigroupoid `𝒮` *has identities* if every object `u : Obj` admits an identity arrow
`1_u` over `u`. -/
@[expose]
def HasIdentities (𝒮 : Semigroupoid S Obj) : Prop := ∀ u : Obj, ∃ e : S, 𝒮.IsIdentityOver u e

lemma hasIdentities_def (𝒮 : Semigroupoid S Obj) :
    𝒮.HasIdentities = ∀ u : Obj, ∃ e : S, 𝒮.IsIdentityOver u e := rfl

/-- The unique identity arrow `1_u` over `u : Obj` in a semigroupoid satisfying `HasIdentities`. -/
@[expose]
noncomputable def HasIdentities.idOver {𝒮 : Semigroupoid S Obj}
    (h : 𝒮.HasIdentities) (u : Obj) : S := (h u).choose

lemma HasIdentities.idOver_def {𝒮 : Semigroupoid S Obj} (h : 𝒮.HasIdentities) (u : Obj) :
    h.idOver u = (h u).choose := rfl

/-- Specification that `h.idOver u` is the identity over `u`. -/
lemma HasIdentities.isIdentityOver_idOver {𝒮 : Semigroupoid S Obj}
    (h : 𝒮.HasIdentities) (u : Obj) : 𝒮.IsIdentityOver u (h.idOver u) := (h u).choose_spec

@[simp, grind =]
lemma HasIdentities.dom_idOver {𝒮 : Semigroupoid S Obj} (h : 𝒮.HasIdentities) (u : Obj) :
    𝒮.dom (h.idOver u) = u := (h.isIdentityOver_idOver u).1

@[simp, grind =]
lemma HasIdentities.cod_idOver {𝒮 : Semigroupoid S Obj} (h : 𝒮.HasIdentities) (u : Obj) :
    𝒮.cod (h.idOver u) = u := (h.isIdentityOver_idOver u).2.1

@[simp, grind =]
lemma HasIdentities.mul_idOver_left {𝒮 : Semigroupoid S Obj} (h : 𝒮.HasIdentities)
    (u : Obj) {s : S} (hs : 𝒮.Comp (h.idOver u) s) : 𝒮.mul (h.idOver u) s hs = s :=
  (h.isIdentityOver_idOver u).2.2.1 s hs

@[simp, grind =]
lemma HasIdentities.mul_idOver_right {𝒮 : Semigroupoid S Obj} (h : 𝒮.HasIdentities)
    (u : Obj) {t : S} (ht : 𝒮.Comp t (h.idOver u)) : 𝒮.mul t (h.idOver u) ht = t :=
  (h.isIdentityOver_idOver u).2.2.2 t ht

/-- Uniqueness characterization of `h.idOver u`: any identity over `u` equals `h.idOver u`. -/
lemma HasIdentities.idOver_eq_of_isIdentityOver {𝒮 : Semigroupoid S Obj} (h : 𝒮.HasIdentities)
    {u : Obj} {e : S} (he : 𝒮.IsIdentityOver u e) : h.idOver u = e :=
  isIdentityOver_unique (h.isIdentityOver_idOver u) he

/-- An arrow `e : S` in `𝒮` is *idempotent* if it is self-composable (`Comp e e`) and satisfies
`ee = e`. -/
@[expose]
def IsIdempotent (𝒮 : Semigroupoid S Obj) (e : S) : Prop :=
  ∃ hee : 𝒮.Comp e e, 𝒮.mul e e hee = e

lemma isIdempotent_def (𝒮 : Semigroupoid S Obj) (e : S) :
    𝒮.IsIdempotent e = ∃ hee : 𝒮.Comp e e, 𝒮.mul e e hee = e := rfl

@[grind =]
lemma isIdempotent_iff {𝒮 : Semigroupoid S Obj} {e : S} :
    𝒮.IsIdempotent e ↔ ∃ hee : 𝒮.Comp e e, 𝒮.mul e e hee = e := Iff.rfl

/-- Every idempotent arrow in `𝒮` is self-composable. -/
lemma IsIdempotent.comp_self {𝒮 : Semigroupoid S Obj} {e : S} (he : 𝒮.IsIdempotent e) :
    𝒮.Comp e e := he.1

/-- Every idempotent arrow in `𝒮` is an endomorphism loop (`dom e = cod e`). -/
lemma IsIdempotent.dom_eq_cod {𝒮 : Semigroupoid S Obj} {e : S} (he : 𝒮.IsIdempotent e) :
    𝒮.dom e = 𝒮.cod e := he.1

/-- The square of an idempotent arrow `e` in `𝒮` equals `e`. -/
lemma IsIdempotent.mul_self {𝒮 : Semigroupoid S Obj} {e : S} (he : 𝒮.IsIdempotent e) :
    𝒮.mul e e he.comp_self = e := he.2

/-- Every identity arrow in a semigroupoid is idempotent. -/
theorem IsIdentity.isIdempotent {𝒮 : Semigroupoid S Obj} {e : S} (he : 𝒮.IsIdentity e) :
    𝒮.IsIdempotent e := ⟨he.comp_self, he.mul_left he.comp_self⟩

@[simp, grind =]
lemma op_isIdempotent_iff (𝒮 : Semigroupoid S Obj) {e : S} :
    𝒮.op.IsIdempotent e ↔ 𝒮.IsIdempotent e :=
  ⟨fun ⟨hee, hm⟩ ↦ ⟨hee.symm, hm⟩, fun ⟨hee, hm⟩ ↦ ⟨hee.symm, hm⟩⟩

/-- The set $E(\mathcal{S}) \subseteq S$ of idempotent arrows of `𝒮`. -/
@[expose]
def idempotents (𝒮 : Semigroupoid S Obj) : Set S := {e : S | 𝒮.IsIdempotent e}

lemma idempotents_def (𝒮 : Semigroupoid S Obj) : 𝒮.idempotents = {e : S | 𝒮.IsIdempotent e} := rfl

@[simp, grind =]
lemma mem_idempotents_iff {𝒮 : Semigroupoid S Obj} {e : S} :
    e ∈ 𝒮.idempotents ↔ 𝒮.IsIdempotent e := Iff.rfl

@[simp, grind =]
lemma op_idempotents (𝒮 : Semigroupoid S Obj) : 𝒮.op.idempotents = 𝒮.idempotents :=
  Set.ext fun _ ↦ 𝒮.op_isIdempotent_iff

/-- Every identity arrow of `𝒮` belongs to the idempotent set `𝒮.idempotents`. -/
theorem identities_subset_idempotents (𝒮 : Semigroupoid S Obj) :
    {e : S | 𝒮.IsIdentity e} ⊆ 𝒮.idempotents := fun _ he ↦ he.isIdempotent

/-- Semigroupoid morphisms preserve idempotent arrows. -/
theorem Hom.map_isIdempotent {S₁ : Type u₁} {Obj₁ : Type v₁} {S₂ : Type u₂} {Obj₂ : Type v₂}
    {𝒮 : Semigroupoid S₁ Obj₁} {𝒯 : Semigroupoid S₂ Obj₂}
    (φ : Hom 𝒮 𝒯) {e : S₁} (he : 𝒮.IsIdempotent e) : 𝒯.IsIdempotent (φ.toFun e) :=
  ⟨φ.map_comp he.comp_self, by rw [← φ.map_mul he.comp_self, he.mul_self]⟩

/-- A semigroupoid morphism with surjective arrow map and injective object map preserves
identities over vertices. -/
theorem Hom.map_isIdentityOver {S₁ : Type u₁} {Obj₁ : Type v₁} {S₂ : Type u₂} {Obj₂ : Type v₂}
    {𝒮 : Semigroupoid S₁ Obj₁} {𝒯 : Semigroupoid S₂ Obj₂}
    (φ : Hom 𝒮 𝒯) (hsurj : Function.Surjective φ.toFun) (hinj : Function.Injective φ.objMap)
    {u : Obj₁} {e : S₁} (he : 𝒮.IsIdentityOver u e) :
    𝒯.IsIdentityOver (φ.objMap u) (φ.toFun e) := by
  refine ⟨by rw [φ.map_dom, he.1], by rw [φ.map_cod, he.2.1], ?_, ?_⟩
  · intro s' hes'
    obtain ⟨s, rfl⟩ := hsurj s'
    have hes : 𝒮.Comp e s :=
      hinj <| (φ.map_dom e).symm.trans (hes'.trans (φ.map_cod s))
    rw [← φ.map_mul' hes hes', he.2.2.1 s hes]
  · intro t' hte'
    obtain ⟨t, rfl⟩ := hsurj t'
    have hte : 𝒮.Comp t e :=
      hinj <| (φ.map_dom t).symm.trans (hte'.trans (φ.map_cod e))
    rw [← φ.map_mul' hte hte', he.2.2.2 t hte]

@[simp, grind =]
lemma Iso.map_isIdempotent_iff {S₁ : Type u₁} {Obj₁ : Type v₁} {S₂ : Type u₂} {Obj₂ : Type v₂}
    {𝒮 : Semigroupoid S₁ Obj₁} {𝒯 : Semigroupoid S₂ Obj₂}
    (e : Iso 𝒮 𝒯) {a : S₁} : 𝒯.IsIdempotent (e.arrowEquiv a) ↔ 𝒮.IsIdempotent a :=
  ⟨fun ha ↦ by simpa using e.symm.toHom.map_isIdempotent ha, e.toHom.map_isIdempotent⟩

@[simp, grind =]
lemma Iso.map_isIdentityOver_iff {S₁ : Type u₁} {Obj₁ : Type v₁} {S₂ : Type u₂} {Obj₂ : Type v₂}
    {𝒮 : Semigroupoid S₁ Obj₁} {𝒯 : Semigroupoid S₂ Obj₂}
    (e : Iso 𝒮 𝒯) {u : Obj₁} {a : S₁} :
    𝒯.IsIdentityOver (e.objEquiv u) (e.arrowEquiv a) ↔ 𝒮.IsIdentityOver u a :=
  ⟨fun ha ↦ by
    simpa using e.symm.toHom.map_isIdentityOver
      e.arrowEquiv.symm.surjective e.objEquiv.symm.injective ha,
   e.toHom.map_isIdentityOver e.arrowEquiv.surjective e.objEquiv.injective⟩

@[simp, grind =]
lemma Iso.map_isIdentity_iff {S₁ : Type u₁} {Obj₁ : Type v₁} {S₂ : Type u₂} {Obj₂ : Type v₂}
    {𝒮 : Semigroupoid S₁ Obj₁} {𝒯 : Semigroupoid S₂ Obj₂}
    (e : Iso 𝒮 𝒯) {a : S₁} :
    𝒯.IsIdentity (e.arrowEquiv a) ↔ 𝒮.IsIdentity a := by
  simp only [isIdentity_iff_exists_isIdentityOver]
  exact (e.objEquiv.exists_congr fun _ ↦ e.map_isIdentityOver_iff.symm).symm

private lemma Iso.hasIdentities_of_iso {S₁ : Type u₁} {Obj₁ : Type v₁}
    {S₂ : Type u₂} {Obj₂ : Type v₂} {𝒮 : Semigroupoid S₁ Obj₁} {𝒯 : Semigroupoid S₂ Obj₂}
    (e : Iso 𝒮 𝒯) (h𝒮 : 𝒮.HasIdentities) : 𝒯.HasIdentities := fun v ↦ by
  obtain ⟨u₁, hu₁⟩ := h𝒮 (e.objEquiv.symm v)
  refine ⟨e.arrowEquiv u₁, ?_⟩
  rw [← e.objEquiv.apply_symm_apply v]
  exact e.map_isIdentityOver_iff.mpr hu₁

/-- Semigroupoid isomorphisms preserve and reflect `HasIdentities`. -/
lemma Iso.hasIdentities_iff {S₁ : Type u₁} {Obj₁ : Type v₁} {S₂ : Type u₂} {Obj₂ : Type v₂}
    {𝒮 : Semigroupoid S₁ Obj₁} {𝒯 : Semigroupoid S₂ Obj₂} (e : Iso 𝒮 𝒯) :
    𝒮.HasIdentities ↔ 𝒯.HasIdentities :=
  ⟨e.hasIdentities_of_iso, e.symm.hasIdentities_of_iso⟩

/-- The type $\mathcal{S}(u, u)$ of loop (endomorphism) arrows at a vertex `u : Obj` in `𝒮`. -/
@[expose]
def EndArrow (𝒮 : Semigroupoid S Obj) (u : Obj) : Type u :=
  {s : S // 𝒮.dom s = u ∧ 𝒮.cod s = u}

lemma endArrow_def (𝒮 : Semigroupoid S Obj) (u : Obj) :
    𝒮.EndArrow u = {s : S // 𝒮.dom s = u ∧ 𝒮.cod s = u} := rfl

/-- Canonical semigroup structure on the vertex endomorphism loop space `𝒮.EndArrow u`. -/
instance instSemigroupEndArrow (𝒮 : Semigroupoid S Obj) (u : Obj) :
    Semigroup (𝒮.EndArrow u) where
  mul a b :=
    ⟨𝒮.mul a.1 b.1 (a.2.1.trans b.2.2.symm),
      (𝒮.dom_mul (a.2.1.trans b.2.2.symm)).trans b.2.1,
      (𝒮.cod_mul (a.2.1.trans b.2.2.symm)).trans a.2.2⟩
  mul_assoc a b c := Subtype.ext <|
    𝒮.mul_assoc (a.2.1.trans b.2.2.symm) (b.2.1.trans c.2.2.symm)

@[simp, grind =]
lemma endArrow_mul_val (𝒮 : Semigroupoid S Obj) {u : Obj} (a b : 𝒮.EndArrow u) :
    (a * b).1 = 𝒮.mul a.1 b.1 (a.2.1.trans b.2.2.symm) := rfl

/-- An element `e : 𝒮.EndArrow u` is idempotent in the semigroup `𝒮.EndArrow u` if and only if
its underlying arrow `e.1` is an idempotent of `𝒮`. -/
@[simp, grind =]
theorem endArrow_isIdempotentElem_iff {𝒮 : Semigroupoid S Obj} {u : Obj} (e : 𝒮.EndArrow u) :
    IsIdempotentElem e ↔ 𝒮.IsIdempotent e.1 :=
  ⟨fun h ↦ ⟨e.2.1.trans e.2.2.symm, congrArg Subtype.val h⟩, fun ⟨_, hm⟩ ↦ Subtype.ext hm⟩

/-- Restriction of a semigroupoid morphism `φ : Hom 𝒮 𝒯` to a semigroup homomorphism
`𝒮.EndArrow u →ₙ* 𝒯.EndArrow (φ.objMap u)` on vertex endomorphism loop spaces. -/
@[expose]
def Hom.endArrowMulHom {S₁ : Type u₁} {Obj₁ : Type v₁} {S₂ : Type u₂} {Obj₂ : Type v₂}
    {𝒮 : Semigroupoid S₁ Obj₁} {𝒯 : Semigroupoid S₂ Obj₂}
    (φ : Hom 𝒮 𝒯) (u : Obj₁) : 𝒮.EndArrow u →ₙ* 𝒯.EndArrow (φ.objMap u) where
  toFun a :=
    ⟨φ.toFun a.1, (φ.map_dom a.1).trans (congrArg φ.objMap a.2.1),
      (φ.map_cod a.1).trans (congrArg φ.objMap a.2.2)⟩
  map_mul' a b := Subtype.ext <| φ.map_mul (a.2.1.trans b.2.2.symm)

lemma Hom.endArrowMulHom_def {S₁ : Type u₁} {Obj₁ : Type v₁} {S₂ : Type u₂} {Obj₂ : Type v₂}
    {𝒮 : Semigroupoid S₁ Obj₁} {𝒯 : Semigroupoid S₂ Obj₂}
    (φ : Hom 𝒮 𝒯) (u : Obj₁) (a : 𝒮.EndArrow u) :
    φ.endArrowMulHom u a =
      ⟨φ.toFun a.1, (φ.map_dom a.1).trans (congrArg φ.objMap a.2.1),
        (φ.map_cod a.1).trans (congrArg φ.objMap a.2.2)⟩ := rfl

@[simp, grind =]
lemma Hom.endArrowMulHom_apply_val {S₁ : Type u₁} {Obj₁ : Type v₁} {S₂ : Type u₂} {Obj₂ : Type v₂}
    {𝒮 : Semigroupoid S₁ Obj₁} {𝒯 : Semigroupoid S₂ Obj₂}
    (φ : Hom 𝒮 𝒯) (u : Obj₁) (a : 𝒮.EndArrow u) :
    (φ.endArrowMulHom u a).1 = φ.toFun a.1 := rfl

/-- Canonical monoid structure on `𝒮.EndArrow u` induced by an identity `e` over `u`. -/
@[expose, instance_reducible]
def IsIdentityOver.endArrowMonoid {𝒮 : Semigroupoid S Obj} {u : Obj} {e : S}
    (he : 𝒮.IsIdentityOver u e) : Monoid (𝒮.EndArrow u) where
  one := ⟨e, he.1, he.2.1⟩
  one_mul a := Subtype.ext <| he.2.2.1 a.1 (he.1.trans a.2.2.symm)
  mul_one a := Subtype.ext <| he.2.2.2 a.1 (a.2.1.trans he.2.1.symm)

lemma IsIdentityOver.endArrowMonoid_one_val {𝒮 : Semigroupoid S Obj} {u : Obj} {e : S}
    (he : 𝒮.IsIdentityOver u e) :
    (@One.one (𝒮.EndArrow u) he.endArrowMonoid.toOne).1 = e := rfl

/-- Canonical monoid structure on `𝒮.EndArrow u` in a semigroupoid with `HasIdentities`. -/
@[expose, instance_reducible]
noncomputable def HasIdentities.endArrowMonoid {𝒮 : Semigroupoid S Obj}
    (h : 𝒮.HasIdentities) (u : Obj) : Monoid (𝒮.EndArrow u) :=
  (h.isIdentityOver_idOver u).endArrowMonoid

lemma HasIdentities.endArrowMonoid_one_val {𝒮 : Semigroupoid S Obj}
    (h : 𝒮.HasIdentities) (u : Obj) :
    (@One.one (𝒮.EndArrow u) (h.endArrowMonoid u).toOne).1 = h.idOver u := rfl

end IdentitiesAndIdempotents

/-! ### 4. Algebraic Bridges to Semigroups and Categories -/

section SemigroupBridge

/-- View any semigroup `S` as a single-object Tilson semigroupoid over `PUnit`. -/
@[expose]
def ofSemigroup (S : Type u) [Semigroup S] : Semigroupoid S PUnit.{v + 1} where
  dom _ := PUnit.unit
  cod _ := PUnit.unit
  mul s t _ := s * t
  dom_mul _ := rfl
  cod_mul _ := rfl
  mul_assoc _ _ := _root_.mul_assoc _ _ _

lemma ofSemigroup_def (S : Type u) [Semigroup S] :
    (ofSemigroup S : Semigroupoid S PUnit.{v + 1}) =
      ⟨fun _ ↦ PUnit.unit, fun _ ↦ PUnit.unit, fun s t _ ↦ s * t,
        fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ _root_.mul_assoc _ _ _⟩ := rfl

@[simp, grind =]
lemma ofSemigroup_dom (S : Type u) [Semigroup S] (s : S) :
    (ofSemigroup S : Semigroupoid S PUnit.{v + 1}).dom s = PUnit.unit := rfl

@[simp, grind =]
lemma ofSemigroup_cod (S : Type u) [Semigroup S] (s : S) :
    (ofSemigroup S : Semigroupoid S PUnit.{v + 1}).cod s = PUnit.unit := rfl

@[simp, grind =]
lemma ofSemigroup_comp_iff (S : Type u) [Semigroup S] (s t : S) :
    (ofSemigroup S : Semigroupoid S PUnit.{v + 1}).Comp s t ↔ True := iff_true_intro rfl

@[simp, grind =]
lemma ofSemigroup_mul (S : Type u) [Semigroup S] (s t : S)
    (h : (ofSemigroup S : Semigroupoid S PUnit.{v + 1}).Comp s t) :
    (ofSemigroup S : Semigroupoid S PUnit.{v + 1}).mul s t h = s * t := rfl

/-- Semigroupoid idempotents of `ofSemigroup S` coincide with semigroup idempotents
`IsIdempotentElem`. -/
@[simp, grind =]
theorem ofSemigroup_isIdempotent_iff {S : Type u} [Semigroup S] {e : S} :
    (ofSemigroup S : Semigroupoid S PUnit.{v + 1}).IsIdempotent e ↔ IsIdempotentElem e :=
  ⟨fun ⟨_, hm⟩ ↦ hm, fun hm ↦ ⟨rfl, hm⟩⟩

/-- In `ofSemigroup M` for a monoid `M`, an element `e : M` is an identity over `u` if and only
if `e = 1`. -/
@[simp, grind =]
theorem ofSemigroup_isIdentityOver_iff {M : Type u} [Monoid M] {u : PUnit.{v + 1}} {e : M} :
    (ofSemigroup M : Semigroupoid M PUnit.{v + 1}).IsIdentityOver u e ↔ e = 1 :=
  ⟨fun ⟨_, _, hl, _⟩ ↦ by simpa using hl 1 rfl,
   by rintro rfl; exact ⟨Subsingleton.elim _ u, Subsingleton.elim _ u,
     fun s _ ↦ one_mul s, fun t _ ↦ mul_one t⟩⟩

/-- In `ofSemigroup M` for a monoid `M`, `1 : M` is an identity over any vertex `u`. -/
theorem ofSemigroup_isIdentityOver_one (M : Type u) [Monoid M] (u : PUnit.{v + 1}) :
    (ofSemigroup M : Semigroupoid M PUnit.{v + 1}).IsIdentityOver u 1 :=
  (ofSemigroup_isIdentityOver_iff (M := M)).mpr rfl

/-- When `M` is a monoid, `ofSemigroup M` has identities witnessed by `1 : M`. -/
theorem ofSemigroup_hasIdentities (M : Type u) [Monoid M] :
    (ofSemigroup M : Semigroupoid M PUnit.{v + 1}).HasIdentities :=
  fun u ↦ ⟨1, ofSemigroup_isIdentityOver_one M u⟩

/-- Extract a total `Semigroup S` structure from any semigroupoid `𝒮 : Semigroupoid S Obj`
over a subsingleton object type `[Subsingleton Obj]`. -/
@[expose, instance_reducible]
def toSemigroup {S : Type u} {Obj : Type v} (𝒮 : Semigroupoid S Obj) [Subsingleton Obj] :
    Semigroup S where
  mul s t := 𝒮.mul s t (Subsingleton.elim _ _)
  mul_assoc _ _ _ := 𝒮.mul_assoc (Subsingleton.elim _ _) (Subsingleton.elim _ _)

@[simp]
lemma toSemigroup_mul {S : Type u} {Obj : Type v} (𝒮 : Semigroupoid S Obj) [Subsingleton Obj]
    (s t : S) : 𝒮.toSemigroup.mul s t = 𝒮.mul s t (Subsingleton.elim _ _) := rfl

/-- Extract a total `Monoid S` structure from a semigroupoid `𝒮 : Semigroupoid S Obj` over
a unique object `[Unique Obj]` satisfying `HasIdentities`. -/
@[expose, instance_reducible]
noncomputable def HasIdentities.toMonoid {S : Type u} {Obj : Type v}
    {𝒮 : Semigroupoid S Obj} [Unique Obj] (h : 𝒮.HasIdentities) : Monoid S where
  __ := 𝒮.toSemigroup
  one := h.idOver default
  one_mul s := h.mul_idOver_left default (Subsingleton.elim _ _)
  mul_one t := h.mul_idOver_right default (Subsingleton.elim _ _)

@[simp]
lemma HasIdentities.toMonoid_one {S : Type u} {Obj : Type v}
    {𝒮 : Semigroupoid S Obj} [Unique Obj] (h : 𝒮.HasIdentities) :
    @One.one S (h.toMonoid).toOne = h.idOver default := rfl

/-- Canonical equivalence between `Semigroup S` structures and single-object semigroupoid
structures `Semigroupoid S PUnit`. -/
@[expose]
def semigroupEquivSemigroupoidPUnit {S : Type u} :
    Semigroup S ≃ Semigroupoid S PUnit.{v + 1} where
  toFun inst := @ofSemigroup S inst
  invFun 𝒮 := 𝒮.toSemigroup
  left_inv inst := by cases inst; rfl
  right_inv 𝒮 := ext_of_eq (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _)
    (fun _ _ _ _ ↦ rfl)

@[simp]
lemma semigroupEquivSemigroupoidPUnit_apply {S : Type u} (inst : Semigroup S) :
    (semigroupEquivSemigroupoidPUnit.{u, v} inst) = @ofSemigroup.{u, v} S inst := rfl

@[simp]
lemma semigroupEquivSemigroupoidPUnit_symm_apply {S : Type u}
    (𝒮 : Semigroupoid S PUnit.{v + 1}) :
    semigroupEquivSemigroupoidPUnit.{u, v}.symm 𝒮 = 𝒮.toSemigroup := rfl

end SemigroupBridge

section CategoryBridge

/-- Canonical Tilson semigroupoid `ofCategory C` on the total arrow sigma type
`Σ X Y : C, X ⟶ Y` of a category `C`, with `dom ⟨X, Y, f⟩ = X`, `cod ⟨X, Y, f⟩ = Y`, and
algebraic composition `mul ⟨Y, Z, g⟩ ⟨X, Y', f⟩ h = ⟨X, Z, f ≫ eqToHom h.symm ≫ g⟩`. -/
@[expose]
def ofCategory (C : Type u) [Category.{v} C] : Semigroupoid (Σ X Y : C, X ⟶ Y) C where
  dom s := s.1
  cod s := s.2.1
  mul s t h := ⟨t.1, s.2.1, t.2.2 ≫ eqToHom h.symm ≫ s.2.2⟩
  dom_mul _ := rfl
  cod_mul _ := rfl
  mul_assoc _ _ := by simp only [Category.assoc]

lemma ofCategory_def (C : Type u) [Category.{v} C] :
    (ofCategory C).dom = (fun s ↦ s.1) ∧ (ofCategory C).cod = (fun s ↦ s.2.1) := ⟨rfl, rfl⟩

@[simp, grind =]
lemma ofCategory_dom (C : Type u) [Category.{v} C] (s : Σ X Y : C, X ⟶ Y) :
    (ofCategory C).dom s = s.1 := rfl

@[simp, grind =]
lemma ofCategory_cod (C : Type u) [Category.{v} C] (s : Σ X Y : C, X ⟶ Y) :
    (ofCategory C).cod s = s.2.1 := rfl

@[simp, grind =]
lemma ofCategory_mul (C : Type u) [Category.{v} C] (s t : Σ X Y : C, X ⟶ Y)
    (h : (ofCategory C).Comp s t) :
    (ofCategory C).mul s t h = ⟨t.1, s.2.1, t.2.2 ≫ eqToHom h.symm ≫ s.2.2⟩ := rfl

/-- Every category's arrow semigroupoid `ofCategory C` has identities at every object `u : C`,
witnessed by `⟨u, u, 𝟙 u⟩`. -/
theorem ofCategory_isIdentityOver (C : Type u) [Category.{v} C] (u : C) :
    (ofCategory C).IsIdentityOver u ⟨u, u, 𝟙 u⟩ := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rintro ⟨X, Y, g⟩ hes
    dsimp only [ofCategory, Comp] at hes ⊢
    subst hes
    simp
  · rintro ⟨X, Y, f⟩ hte
    dsimp only [ofCategory, Comp] at hte ⊢
    subst hte
    simp

/-- The arrow semigroupoid `ofCategory C` of any category `C` satisfies `HasIdentities`. -/
theorem ofCategory_hasIdentities (C : Type u) [Category.{v} C] :
    (ofCategory C).HasIdentities :=
  fun u ↦ ⟨⟨u, u, 𝟙 u⟩, ofCategory_isIdentityOver C u⟩

/-- The hom-type $\mathcal{S}(u, v) = \{s \in S \mid d(s) = u \wedge c(s) = v\}$ of arrows from
`u` to `v` in a semigroupoid `𝒮`. -/
@[expose]
def ArrowHom {S : Type u} {Obj : Type v} (𝒮 : Semigroupoid S Obj) (u v : Obj) : Type u :=
  {s : S // 𝒮.dom s = u ∧ 𝒮.cod s = v}

lemma arrowHom_def {S : Type u} {Obj : Type v} (𝒮 : Semigroupoid S Obj) (u v : Obj) :
    𝒮.ArrowHom u v = {s : S // 𝒮.dom s = u ∧ 𝒮.cod s = v} := rfl

/-- Every semigroupoid `𝒮` possessing identities at all objects (`h : 𝒮.HasIdentities`) induces
a canonical `Category Obj` structure with hom-types `ArrowHom 𝒮 u v`, identities `h.idOver u`,
and categorical composition `f ≫ g = ⟨𝒮.mul g.1 f.1 _, _, _⟩`. -/
@[expose, instance_reducible]
noncomputable def HasIdentities.toCategory {S : Type u} {Obj : Type v}
    {𝒮 : Semigroupoid S Obj} (h : 𝒮.HasIdentities) : Category.{u} Obj where
  Hom u v := 𝒮.ArrowHom u v
  id u := ⟨h.idOver u, h.dom_idOver u, h.cod_idOver u⟩
  comp f g :=
    ⟨𝒮.mul g.1 f.1 (g.2.1.trans f.2.2.symm),
      (𝒮.dom_mul (g.2.1.trans f.2.2.symm)).trans f.2.1,
      (𝒮.cod_mul (g.2.1.trans f.2.2.symm)).trans g.2.2⟩
  id_comp f := Subtype.ext <| h.mul_idOver_right _ (f.2.1.trans (h.cod_idOver _).symm)
  comp_id f := Subtype.ext <| h.mul_idOver_left _ ((h.dom_idOver _).trans f.2.2.symm)
  assoc f g k := Subtype.ext <|
    (𝒮.mul_assoc (k.2.1.trans g.2.2.symm) (g.2.1.trans f.2.2.symm)).symm

private lemma HasIdentities.toCategory_comp_eqToHom_comp_val {S : Type u} {Obj : Type v}
    {𝒮 : Semigroupoid S Obj} (h : 𝒮.HasIdentities) {x y y' z : Obj}
    (f : 𝒮.ArrowHom x y) (g : 𝒮.ArrowHom y' z) (hy : y = y') :
    (@CategoryStruct.comp Obj h.toCategory.toCategoryStruct _ _ _ f
      (@CategoryStruct.comp Obj h.toCategory.toCategoryStruct _ _ _
        (@eqToHom Obj h.toCategory.toCategoryStruct y y' hy) g)).1 =
      𝒮.mul g.1 f.1 (g.2.1.trans (hy.symm.trans f.2.2.symm)) := by
  subst hy
  have hid : @CategoryStruct.comp Obj h.toCategory.toCategoryStruct _ _ _
      (@eqToHom Obj h.toCategory.toCategoryStruct y y rfl) g = g :=
    @Category.id_comp Obj h.toCategory _ _ g
  rw [hid]
  rfl

/-- Canonical semigroupoid isomorphism `𝒮 ≃ ofCategory Obj` for any semigroupoid `𝒮` equipped
with `h : 𝒮.HasIdentities`, where `Obj` carries `h.toCategory`. -/
@[expose]
noncomputable def HasIdentities.isoOfCategory {S : Type u} {Obj : Type v}
    {𝒮 : Semigroupoid S Obj} (h : 𝒮.HasIdentities) :
    Iso 𝒮 (@ofCategory Obj h.toCategory) :=
  let instCat : Category.{u} Obj := h.toCategory
  let arrowEqv : S ≃ Σ u v : Obj, @Quiver.Hom Obj instCat.toQuiver u v :=
    { toFun := fun s ↦ ⟨𝒮.dom s, 𝒮.cod s, ⟨s, rfl, rfl⟩⟩
      invFun := fun f ↦ f.2.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _, ⟨_, hdom, hcod⟩⟩ ↦ by cases hdom; cases hcod; rfl }
  { arrowEquiv := arrowEqv
    objEquiv := Equiv.refl Obj
    map_dom := fun _ ↦ rfl
    map_cod := fun _ ↦ rfl
    map_mul := fun {s t} (hst : 𝒮.Comp s t) ↦ arrowEqv.symm.injective <| by
      dsimp only [arrowEqv, ofCategory, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      exact (h.toCategory_comp_eqToHom_comp_val ⟨t, rfl, rfl⟩ ⟨s, rfl, rfl⟩ _).symm }

@[simp, grind =]
lemma HasIdentities.isoOfCategory_arrowEquiv_apply {S : Type u} {Obj : Type v}
    {𝒮 : Semigroupoid S Obj} (h : 𝒮.HasIdentities) (s : S) :
    h.isoOfCategory.arrowEquiv s = ⟨𝒮.dom s, 𝒮.cod s, ⟨s, rfl, rfl⟩⟩ := rfl

@[simp, grind =]
lemma HasIdentities.isoOfCategory_arrowEquiv_symm_apply {S : Type u} {Obj : Type v}
    {𝒮 : Semigroupoid S Obj} (h : 𝒮.HasIdentities)
    (f : Σ u v : Obj, @Quiver.Hom Obj h.toCategory.toQuiver u v) :
    h.isoOfCategory.arrowEquiv.symm f = f.2.2.1 := rfl

@[simp, grind =]
lemma HasIdentities.isoOfCategory_objEquiv {S : Type u} {Obj : Type v}
    {𝒮 : Semigroupoid S Obj} (h : 𝒮.HasIdentities) :
    h.isoOfCategory.objEquiv = Equiv.refl Obj := rfl

/-- A semigroupoid `𝒮 : Semigroupoid S Obj` has identities at every object if and only if it is
isomorphic to `ofCategory C` for some small category `C` in the same universes. -/
theorem hasIdentities_iff_exists_category_iso {S : Type u} {Obj : Type v}
    (𝒮 : Semigroupoid S Obj) :
    𝒮.HasIdentities ↔
      ∃ (C : Type v) (inst : Category.{u} C), Nonempty (Iso 𝒮 (@ofCategory C inst)) :=
  ⟨fun h ↦ ⟨Obj, h.toCategory, ⟨h.isoOfCategory⟩⟩,
   fun ⟨C, inst, ⟨e⟩⟩ ↦ e.hasIdentities_iff.mpr (@ofCategory_hasIdentities C inst)⟩

end CategoryBridge

/-! ### 5. Concrete Finite Separation Witnesses -/

section SeparationWitnesses

/-- The concrete `1`-arrow, `2`-object directed-edge semigroupoid on arrow carrier `PUnit` and
`[Nontrivial]` object carrier `Bool`, with single arrow `PUnit.unit : false → true` and empty
set of composable pairs. -/
@[expose]
def directedEdgeSemigroupoid : Semigroupoid PUnit.{u + 1} Bool where
  dom _ := false
  cod _ := true
  mul _ _ h := False.elim (Bool.false_ne_true h)
  dom_mul h := False.elim (Bool.false_ne_true h)
  cod_mul h := False.elim (Bool.false_ne_true h)
  mul_assoc hps _ := False.elim (Bool.false_ne_true hps)

lemma directedEdgeSemigroupoid_def :
    directedEdgeSemigroupoid.{u}.dom = (fun _ ↦ false) ∧
      directedEdgeSemigroupoid.{u}.cod = (fun _ ↦ true) := ⟨rfl, rfl⟩

@[simp, grind =]
lemma directedEdgeSemigroupoid_dom (x : PUnit.{u + 1}) :
    directedEdgeSemigroupoid.{u}.dom x = false := rfl

@[simp, grind =]
lemma directedEdgeSemigroupoid_cod (x : PUnit.{u + 1}) :
    directedEdgeSemigroupoid.{u}.cod x = true := rfl

@[simp]
lemma directedEdgeSemigroupoid_composablePairs_eq_empty :
    directedEdgeSemigroupoid.{u}.composablePairs = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro ⟨_, _⟩ h
  exact Bool.false_ne_true h

/-- The unique arrow `PUnit.unit` of `directedEdgeSemigroupoid` vacuously satisfies both left
and right unit equations on all composable arrows. -/
theorem directedEdge_vacuous_unit_laws :
    (∀ (s : PUnit.{u + 1}) (hes : directedEdgeSemigroupoid.{u}.Comp PUnit.unit s),
      directedEdgeSemigroupoid.{u}.mul PUnit.unit s hes = s) ∧
    (∀ (t : PUnit.{u + 1}) (hte : directedEdgeSemigroupoid.{u}.Comp t PUnit.unit),
      directedEdgeSemigroupoid.{u}.mul t PUnit.unit hte = t) :=
  ⟨fun _ h ↦ False.elim (Bool.false_ne_true h), fun _ h ↦ False.elim (Bool.false_ne_true h)⟩

/-- Despite vacuously satisfying both unit absorption laws, the unique arrow `PUnit.unit` in
`directedEdgeSemigroupoid` is not idempotent (and hence not an identity), demonstrating the
sharpness of the self-composability condition `Comp e e` in `IsIdentity`. -/
theorem not_isIdempotent_directedEdge :
    ¬ directedEdgeSemigroupoid.{u}.IsIdempotent PUnit.unit :=
  fun ⟨h, _⟩ ↦ Bool.false_ne_true h

/-- The unique arrow of `directedEdgeSemigroupoid` is not an identity. -/
theorem not_isIdentity_directedEdge : ¬ directedEdgeSemigroupoid.{u}.IsIdentity PUnit.unit :=
  fun h ↦ not_isIdempotent_directedEdge h.isIdempotent

/-- A concrete `[Nontrivial]` `2`-arrow, `2`-object semigroupoid on `Bool` over `Bool` whose
arrow `false` goes `false → true` and whose arrow `true` is the identity loop `true → true`,
with partial multiplication `mul s t _ = t` whenever `s = true`. -/
@[expose]
def halfUnitalSemigroupoid : Semigroupoid Bool Bool where
  dom b := b
  cod _ := true
  mul _ t _ := t
  dom_mul _ := rfl
  cod_mul _ := rfl
  mul_assoc _ _ := rfl

lemma halfUnitalSemigroupoid_def :
    halfUnitalSemigroupoid.dom = _root_.id ∧ halfUnitalSemigroupoid.cod = (fun _ ↦ true) :=
  ⟨rfl, rfl⟩

@[simp, grind =] lemma halfUnitalSemigroupoid_dom (b : Bool) : halfUnitalSemigroupoid.dom b = b :=
  rfl

@[simp, grind =]
lemma halfUnitalSemigroupoid_cod (b : Bool) : halfUnitalSemigroupoid.cod b = true := rfl

@[simp, grind =]
lemma halfUnitalSemigroupoid_mul (s t : Bool) (h : halfUnitalSemigroupoid.Comp s t) :
    halfUnitalSemigroupoid.mul s t h = t := rfl

/-- The loop `true : Bool` is the identity arrow over vertex `true` in `halfUnitalSemigroupoid`. -/
theorem isIdentityOver_true_halfUnitalSemigroupoid :
    halfUnitalSemigroupoid.IsIdentityOver true true :=
  ⟨rfl, rfl, fun _ _ ↦ rfl, fun _ hte ↦ hte.symm⟩

/-- Multiplication in `halfUnitalSemigroupoid` is genuinely partial: `(true, false)` is
composable while `(false, true)` is not. -/
theorem halfUnitalSemigroupoid_partial_composability :
    (true, false) ∈ halfUnitalSemigroupoid.composablePairs ∧
      (false, true) ∉ halfUnitalSemigroupoid.composablePairs :=
  ⟨rfl, Bool.false_ne_true⟩

/-- Vertex `false` admits no identity arrow in `halfUnitalSemigroupoid`, so
`halfUnitalSemigroupoid` fails `HasIdentities`, separating general Tilson semigroupoids over
`[Nontrivial]` carriers from both single-object semigroups and categories. -/
theorem not_hasIdentities_halfUnitalSemigroupoid :
    ¬ halfUnitalSemigroupoid.HasIdentities := by
  intro h
  obtain ⟨e, _, hcod, _, _⟩ := h false
  exact Bool.false_ne_true hcod.symm

/-- `halfUnitalSemigroupoid` is not isomorphic to `ofCategory C` for any category `C`. -/
theorem isEmpty_iso_halfUnitalSemigroupoid_ofCategory (C : Type u) [Category.{v} C] :
    IsEmpty (Iso halfUnitalSemigroupoid (ofCategory C)) :=
  ⟨fun e ↦ not_hasIdentities_halfUnitalSemigroupoid
    (e.hasIdentities_iff.mpr (ofCategory_hasIdentities C))⟩

/-- `halfUnitalSemigroupoid` is not isomorphic to `ofSemigroup S` for any semigroup `S`. -/
theorem isEmpty_iso_halfUnitalSemigroupoid_ofSemigroup (S : Type u) [Semigroup S] :
    IsEmpty (Iso halfUnitalSemigroupoid (ofSemigroup S : Semigroupoid S PUnit.{v + 1})) :=
  ⟨fun e ↦ Bool.false_ne_true
    (e.objEquiv.injective (Subsingleton.elim (e.objEquiv false) (e.objEquiv true)))⟩

end SeparationWitnesses

end Semigroupoid

end PaperLib.CategoryTheory
