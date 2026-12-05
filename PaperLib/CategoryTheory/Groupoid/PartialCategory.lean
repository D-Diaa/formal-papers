module

public import PaperLib.CategoryTheory.Groupoid.PartialGroupoid

/-!
# Single-Sorted Partial Categories

Single-sorted algebraic theory of partial categories (Lawson 1998, Ch. 3; Ehresmann 1965),
morphisms, canonical constructors, and bidirectional bridges to Mathlib's
`CategoryTheory.SmallCategory` and `CategoryTheory.PartialGroupoid`.

In `PartialCategory C`, arrows and objects live in a single carrier `C`, with `dom` ($\mathbf{d}$)
and `ran` ($\mathbf{r}$) picking out right and left identities. Composition `comp? x y` applies `y`
first and `x` second, so `x` and `y` are composable iff `dom x = ran y`, matching
`PartialGroupoid.mul?` (`(y, z)(x, y) = (x, z)`) and categorical diagram composition `f ≫ g` via
`g` followed by `f`.

## Main declarations

* `CategoryTheory.PartialCategory`, `CategoryTheory.PartialCategory.Comp`,
  `CategoryTheory.PartialCategory.comp`, `CategoryTheory.PartialCategory.comp_iff_dom_eq_ran`,
  `CategoryTheory.PartialCategory.comp_assoc`, `CategoryTheory.PartialCategory.comp_assoc_iff`:
  axiomatic single-sorted partial category, composability, totalized composition, and associative
  composability.
* `CategoryTheory.PartialCategory.IsIdentity`, `CategoryTheory.PartialCategory.identities`,
  `CategoryTheory.PartialCategory.Identities`, `CategoryTheory.PartialCategory.domId`,
  `CategoryTheory.PartialCategory.ranId`,
  `CategoryTheory.PartialCategory.isIdentity_iff_isPartialIdentity`,
  `CategoryTheory.PartialCategory.dom_unique`, `CategoryTheory.PartialCategory.ran_unique`:
  identities, uniqueness of source/target identities, and equivalence with `IsPartialIdentity`.
* `CategoryTheory.PartialCategory.IsHom`, `CategoryTheory.PartialCategory.IsStrongHom`,
  `CategoryTheory.PartialCategory.Hom`, `CategoryTheory.PartialCategory.StrongHom`,
  `CategoryTheory.PartialCategory.Iso`,
  `CategoryTheory.PartialCategory.isStrongHom_iff_injOn_identities`,
  `CategoryTheory.PartialCategory.isHom_equiv_symm`: homomorphisms, strong homomorphisms,
  isomorphisms, and characterization of strongness by injectivity on identities.
* `CategoryTheory.PartialCategory.toSmallCategory`,
  `CategoryTheory.PartialCategory.ofSmallCategory`,
  `CategoryTheory.PartialCategory.ofSmallCategoryIdentitiesEquiv`,
  `CategoryTheory.PartialCategory.isoOfSmallCategoryToSmallCategory`,
  `CategoryTheory.PartialCategory.homEquivFunctor`: bidirectional bridge with `SmallCategory` and
  functor equivalence.
* `CategoryTheory.PartialGroupoid.toPartialCategory`,
  `CategoryTheory.PartialCategory.exists_injective_hom_partialGroupoid_iff_functor_groupoid`:
  embedding of `PartialGroupoid` into `PartialCategory` and characterization of partial categories
  embedding into partial groupoids via faithful object-injective functors into groupoids.
* `CategoryTheory.PartialCategory.empty`, `CategoryTheory.PartialCategory.ofMonoid`,
  `CategoryTheory.PartialCategory.pair`, `CategoryTheory.PartialCategory.anchor`,
  `CategoryTheory.PartialCategory.discrete`, `CategoryTheory.PartialCategory.ofPreorder`,
  `CategoryTheory.PartialCategory.prod`, `CategoryTheory.PartialCategory.sigma`,
  `CategoryTheory.PartialCategory.boolAnd`: canonical constructors together with `[Nontrivial]`
  separation witnesses on `pair Bool`, `ofPreorder Bool`, and `boolAnd`.
-/

@[expose] public section

namespace CategoryTheory
universe u v w

/-! ### Core Single-Sorted Partial Category Structure -/

/-- Single-sorted algebraic *partial category* on `C` (Lawson 1998, Ch. 3; Ehresmann 1965),
where `comp? x y` applies `y` first and `x` second whenever `dom x = ran y`. -/
@[ext] structure PartialCategory (C : Type u) where
  /-- Partial binary composition, returning `none` when undefined. -/ comp? : C → C → Option C
  /-- Right identity (source / domain) map $\mathbf{d}$. -/ dom : C → C
  /-- Left identity (target / range) map $\mathbf{r}$. -/ ran : C → C
  /-- Left identity law: `r(x) * x = x`. -/ comp?_ran_self : ∀ x : C, comp? (ran x) x = some x
  /-- Right identity law: `x * d(x) = x`. -/ comp?_self_dom : ∀ x : C, comp? x (dom x) = some x
  /-- Domains of ranges are fixed: `d(r(x)) = r(x)`. -/ dom_ran : ∀ x : C, dom (ran x) = ran x
  /-- Ranges of domains are fixed: `r(d(x)) = d(x)`. -/ ran_dom : ∀ x : C, ran (dom x) = dom x
  /-- Composability criterion: `x * y` is defined iff `d(x) = r(y)`. -/
  comp?_isSome_iff : ∀ x y : C, (comp? x y).isSome ↔ dom x = ran y
  /-- Range of a composite: `r(x * y) = r(x)`. -/
  ran_comp : ∀ ⦃x y z : C⦄, comp? x y = some z → ran z = ran x
  /-- Domain of a composite: `d(x * y) = d(y)`. -/
  dom_comp : ∀ ⦃x y z : C⦄, comp? x y = some z → dom z = dom y
  /-- Partial associativity: `x(yz) = (xy)z` as `Option C`. -/
  comp?_assoc : ∀ x y z : C, (comp? y z).bind (comp? x ·) = (comp? x y).bind (comp? · z)

attribute [simp, grind =] PartialCategory.comp?_ran_self PartialCategory.comp?_self_dom
  PartialCategory.dom_ran PartialCategory.ran_dom

namespace PartialCategory
section Basic
variable {C : Type u} (𝒞 : PartialCategory C)

/-- Composability predicate: `𝒞.Comp x y` asserts that `𝒞.comp? x y` is defined. -/
def Comp (x y : C) : Prop := (𝒞.comp? x y).isSome

lemma comp_def (x y : C) : 𝒞.Comp x y = ((𝒞.comp? x y).isSome = true) := rfl

@[grind =] lemma comp_iff_isSome {x y : C} : 𝒞.Comp x y ↔ (𝒞.comp? x y).isSome := Iff.rfl

lemma comp_iff_exists_comp?_eq_some {x y : C} :
    𝒞.Comp x y ↔ ∃ z, 𝒞.comp? x y = some z := Option.isSome_iff_exists

/-- Composability criterion: `x * y` is defined iff `d(x) = r(y)`. -/
theorem comp_iff_dom_eq_ran {x y : C} : 𝒞.Comp x y ↔ 𝒞.dom x = 𝒞.ran y := 𝒞.comp?_isSome_iff x y

/-- Totalized composition `x * y` on composable pairs `x, y`. -/
def comp (x y : C) (h : 𝒞.Comp x y) : C := (𝒞.comp? x y).get h

lemma comp?_eq_some {x y : C} (h : 𝒞.Comp x y) :
    𝒞.comp? x y = some (𝒞.comp x y h) := (Option.some_get h).symm

lemma comp?_eq_some_iff {x y z : C} : 𝒞.comp? x y = some z ↔ ∃ h, 𝒞.comp x y h = z :=
  ⟨fun hz ↦ ⟨by simp [Comp, hz], by simp [comp, hz]⟩,
    fun ⟨h, hz⟩ ↦ (𝒞.comp?_eq_some h).trans (congrArg some hz)⟩

lemma comp?_eq_none_iff {x y : C} : 𝒞.comp? x y = none ↔ ¬ 𝒞.Comp x y := by simp [Comp]

lemma mem_comp?_iff {x y z : C} : z ∈ 𝒞.comp? x y ↔ ∃ h, 𝒞.comp x y h = z := 𝒞.comp?_eq_some_iff

lemma comp_eq_of_comp?_eq_some {x y z : C} (hz : 𝒞.comp? x y = some z)
    (h : 𝒞.Comp x y := by simp [Comp, hz]) : 𝒞.comp x y h = z :=
  Option.some.inj ((𝒞.comp?_eq_some h).symm.trans hz)

lemma comp_eq_iff {x y z : C} (h : 𝒞.Comp x y) : 𝒞.comp x y h = z ↔ 𝒞.comp? x y = some z :=
  ⟨fun hz ↦ (𝒞.comp?_eq_some h).trans (congrArg some hz), fun hz ↦ 𝒞.comp_eq_of_comp?_eq_some hz h⟩

@[simp, grind =] lemma dom_dom (x : C) : 𝒞.dom (𝒞.dom x) = 𝒞.dom x := by
  calc 𝒞.dom (𝒞.dom x) = 𝒞.dom (𝒞.ran (𝒞.dom x)) := by rw [𝒞.ran_dom]
    _ = 𝒞.ran (𝒞.dom x) := 𝒞.dom_ran (𝒞.dom x)
    _ = 𝒞.dom x := 𝒞.ran_dom x

@[simp, grind =] lemma ran_ran (x : C) : 𝒞.ran (𝒞.ran x) = 𝒞.ran x := by
  calc 𝒞.ran (𝒞.ran x) = 𝒞.ran (𝒞.dom (𝒞.ran x)) := by rw [𝒞.dom_ran]
    _ = 𝒞.dom (𝒞.ran x) := 𝒞.ran_dom (𝒞.ran x)
    _ = 𝒞.ran x := 𝒞.dom_ran x

lemma comp_dom (x : C) : 𝒞.Comp x (𝒞.dom x) := by simp [Comp]

lemma comp_ran (x : C) : 𝒞.Comp (𝒞.ran x) x := by simp [Comp]

@[simp, grind =] lemma comp_self_dom (x : C) (h : 𝒞.Comp x (𝒞.dom x) := 𝒞.comp_dom x) :
    𝒞.comp x (𝒞.dom x) h = x := 𝒞.comp_eq_of_comp?_eq_some (𝒞.comp?_self_dom x) h

@[simp, grind =] lemma comp_ran_self (x : C) (h : 𝒞.Comp (𝒞.ran x) x := 𝒞.comp_ran x) :
    𝒞.comp (𝒞.ran x) x h = x := 𝒞.comp_eq_of_comp?_eq_some (𝒞.comp?_ran_self x) h

@[simp, grind =] lemma dom_comp_val {x y : C} (h : 𝒞.Comp x y) :
    𝒞.dom (𝒞.comp x y h) = 𝒞.dom y := 𝒞.dom_comp (𝒞.comp?_eq_some h)

@[simp, grind =] lemma ran_comp_val {x y : C} (h : 𝒞.Comp x y) :
    𝒞.ran (𝒞.comp x y h) = 𝒞.ran x := 𝒞.ran_comp (𝒞.comp?_eq_some h)

/-- Associative composability: `x(yz)` is defined iff `xy` and `yz` are defined. -/
theorem comp_assoc_iff (x y z : C) :
    ((𝒞.comp? y z).bind (𝒞.comp? x ·)).isSome ↔ 𝒞.Comp x y ∧ 𝒞.Comp y z := by
  refine ⟨fun h ↦ ?_, fun ⟨hxy, hyz⟩ ↦ ?_⟩
  · rcases hyz : 𝒞.comp? y z with _ | u
    · simp [hyz] at h
    · rw [hyz, Option.bind_some] at h
      have h1 : 𝒞.dom x = 𝒞.ran u := (𝒞.comp?_isSome_iff x u).mp h
      rw [𝒞.ran_comp hyz] at h1; exact ⟨𝒞.comp_iff_dom_eq_ran.mpr h1, by simp [Comp, hyz]⟩
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hyz
    rw [hu, Option.bind_some, 𝒞.comp?_isSome_iff, 𝒞.ran_comp hu]
    exact 𝒞.comp_iff_dom_eq_ran.mp hxy

lemma comp_assoc_left_iff (x y z : C) :
    ((𝒞.comp? x y).bind (𝒞.comp? · z)).isSome ↔ 𝒞.Comp x y ∧ 𝒞.Comp y z := by
  rw [← 𝒞.comp?_assoc x y z]; exact 𝒞.comp_assoc_iff x y z

lemma comp_right_comp {x y z : C} (hxy : 𝒞.Comp x y) (hyz : 𝒞.Comp y z) :
    𝒞.Comp x (𝒞.comp y z hyz) :=
  𝒞.comp_iff_dom_eq_ran.mpr ((𝒞.comp_iff_dom_eq_ran.mp hxy).trans (𝒞.ran_comp_val hyz).symm)

lemma comp_left_comp {x y z : C} (hxy : 𝒞.Comp x y) (hyz : 𝒞.Comp y z) :
    𝒞.Comp (𝒞.comp x y hxy) z :=
  𝒞.comp_iff_dom_eq_ran.mpr ((𝒞.dom_comp_val hxy).trans (𝒞.comp_iff_dom_eq_ran.mp hyz))

/-- Option-bind associativity matches pairwise associativity on defined triples. -/
theorem comp?_assoc_iff (comp? : C → C → Option C) (x y z : C) :
    (comp? y z).bind (comp? x ·) = (comp? x y).bind (comp? · z) ↔
      (((comp? y z).bind (comp? x ·)).isSome ↔ ((comp? x y).bind (comp? · z)).isSome) ∧
        ∀ (h1 : ((comp? y z).bind (comp? x ·)).isSome)
          (h2 : ((comp? x y).bind (comp? · z)).isSome),
          ((comp? y z).bind (comp? x ·)).get h1 = ((comp? x y).bind (comp? · z)).get h2 := by
  refine ⟨fun heq ↦ ⟨by rw [heq], fun h1 h2 ↦ by grind⟩, fun ⟨hiff, hval⟩ ↦ ?_⟩
  cases ha : (comp? y z).bind (comp? x ·) <;> cases hb : (comp? x y).bind (comp? · z) <;> simp_all

/-- Associativity of `PartialCategory.comp` on composable triples. -/
theorem comp_assoc {x y z : C} (hxy : 𝒞.Comp x y) (hyz : 𝒞.Comp y z) :
    𝒞.comp x (𝒞.comp y z hyz) (𝒞.comp_right_comp hxy hyz) =
      𝒞.comp (𝒞.comp x y hxy) z (𝒞.comp_left_comp hxy hyz) := Option.some.inj (by
  simpa [𝒞.comp?_eq_some hyz, 𝒞.comp?_eq_some hxy,
    𝒞.comp?_eq_some (𝒞.comp_right_comp hxy hyz),
    𝒞.comp?_eq_some (𝒞.comp_left_comp hxy hyz)] using 𝒞.comp?_assoc x y z)

/-! ### Identities and Source/Target Uniqueness -/

/-- Identity predicate in `𝒞`: `e` is an identity iff `d(e) = e`. -/
def IsIdentity (e : C) : Prop := 𝒞.dom e = e

lemma isIdentity_def (e : C) : 𝒞.IsIdentity e = (𝒞.dom e = e) := rfl

/-- Characterization of identities via range: `e` is an identity iff `r(e) = e`. -/
theorem isIdentity_iff_ran_eq {e : C} : 𝒞.IsIdentity e ↔ 𝒞.ran e = e :=
  ⟨fun h ↦ by rw [isIdentity_def] at h; rw [← h, 𝒞.ran_dom, h],
   fun h ↦ by rw [isIdentity_def, ← h, 𝒞.dom_ran, h]⟩

/-- Equivalence with `CategoryTheory.IsPartialIdentity 𝒞.comp? e`. -/
theorem isIdentity_iff_isPartialIdentity {e : C} :
    𝒞.IsIdentity e ↔ IsPartialIdentity 𝒞.comp? e :=
  ⟨fun he ↦ ⟨fun g hg ↦ by
      have hr : e = 𝒞.ran g := he.symm.trans (𝒞.comp_iff_dom_eq_ran.mp hg)
      rw [hr, 𝒞.comp?_ran_self],
    fun g hg ↦ by
      have hd : 𝒞.dom g = e := (𝒞.comp_iff_dom_eq_ran.mp hg).trans (𝒞.isIdentity_iff_ran_eq.mp he)
      rw [← hd, 𝒞.comp?_self_dom]⟩,
   fun hp ↦ Option.some.inj
    ((hp.1 _ (by simp [𝒞.comp?_self_dom e])).symm.trans (𝒞.comp?_self_dom e))⟩

/-- The set `𝒞₀` of identity elements of `𝒞`. -/
def identities : Set C := {e : C | 𝒞.IsIdentity e}

lemma identities_def : 𝒞.identities = {e : C | 𝒞.IsIdentity e} := rfl

@[simp, grind =] lemma mem_identities_iff {e : C} : e ∈ 𝒞.identities ↔ 𝒞.IsIdentity e := Iff.rfl

/-- The subtype of identity elements of `𝒞` (objects of the associated small category). -/
abbrev Identities := {e : C // 𝒞.IsIdentity e}

@[simp] lemma isIdentity_dom (x : C) : 𝒞.IsIdentity (𝒞.dom x) := 𝒞.dom_dom x

@[simp] lemma isIdentity_ran (x : C) : 𝒞.IsIdentity (𝒞.ran x) := 𝒞.dom_ran x

lemma dom_mem_identities (x : C) : 𝒞.dom x ∈ 𝒞.identities := 𝒞.isIdentity_dom x

lemma ran_mem_identities (x : C) : 𝒞.ran x ∈ 𝒞.identities := 𝒞.isIdentity_ran x

/-- Source identity `d(x)` viewed as an element of `𝒞.Identities`. -/
def domId (x : C) : 𝒞.Identities := ⟨𝒞.dom x, 𝒞.isIdentity_dom x⟩

/-- Target identity `r(x)` viewed as an element of `𝒞.Identities`. -/
def ranId (x : C) : 𝒞.Identities := ⟨𝒞.ran x, 𝒞.isIdentity_ran x⟩

@[simp, grind =] lemma domId_coe (x : C) : (𝒞.domId x).1 = 𝒞.dom x := rfl

@[simp, grind =] lemma ranId_coe (x : C) : (𝒞.ranId x).1 = 𝒞.ran x := rfl

lemma isIdentity_iff_exists_dom {e : C} : 𝒞.IsIdentity e ↔ ∃ x : C, e = 𝒞.dom x :=
  ⟨fun he ↦ ⟨e, he.symm⟩, fun ⟨x, hx⟩ ↦ hx ▸ 𝒞.isIdentity_dom x⟩

lemma isIdentity_iff_exists_ran {e : C} : 𝒞.IsIdentity e ↔ ∃ x : C, e = 𝒞.ran x :=
  ⟨fun he ↦ ⟨e, (𝒞.isIdentity_iff_ran_eq.mp he).symm⟩, fun ⟨x, hx⟩ ↦ hx ▸ 𝒞.isIdentity_ran x⟩

lemma eq_of_isIdentity_comp {e f : C} (he : 𝒞.IsIdentity e) (hf : 𝒞.IsIdentity f)
    (hef : 𝒞.Comp e f) : e = f :=
  he.symm.trans ((𝒞.comp_iff_dom_eq_ran.mp hef).trans (𝒞.isIdentity_iff_ran_eq.mp hf))

/-- Uniqueness of the domain identity: any identity right-composable with `x` equals `d(x)`. -/
theorem dom_unique {x e : C} (he : 𝒞.IsIdentity e) (hxe : 𝒞.Comp x e) : e = 𝒞.dom x :=
  (𝒞.isIdentity_iff_ran_eq.mp he).symm.trans (𝒞.comp_iff_dom_eq_ran.mp hxe).symm

/-- Uniqueness of the range identity: any identity left-composable with `x` equals `r(x)`. -/
theorem ran_unique {x e : C} (he : 𝒞.IsIdentity e) (hex : 𝒞.Comp e x) : e = 𝒞.ran x :=
  he.symm.trans (𝒞.comp_iff_dom_eq_ran.mp hex)

/-- Every element admits a unique right identity `d(x)`. -/
theorem existsUnique_dom (x : C) : ∃! e : C, 𝒞.IsIdentity e ∧ 𝒞.Comp x e :=
  ⟨𝒞.dom x, ⟨by simp, 𝒞.comp_dom x⟩, fun _ ⟨he, hxe⟩ ↦ 𝒞.dom_unique he hxe⟩

/-- Every element admits a unique left identity `r(x)`. -/
theorem existsUnique_ran (x : C) : ∃! e : C, 𝒞.IsIdentity e ∧ 𝒞.Comp e x :=
  ⟨𝒞.ran x, ⟨by simp, 𝒞.comp_ran x⟩, fun _ ⟨he, hex⟩ ↦ 𝒞.ran_unique he hex⟩

lemma comp_left_of_isIdentity {e x : C} (he : 𝒞.IsIdentity e) (hex : 𝒞.Comp e x) :
    𝒞.comp e x hex = x := by
  have h : e = 𝒞.ran x := 𝒞.ran_unique he hex; subst h; exact 𝒞.comp_ran_self x hex

lemma comp_right_of_isIdentity {e x : C} (he : 𝒞.IsIdentity e) (hxe : 𝒞.Comp x e) :
    𝒞.comp x e hxe = x := by
  have h : e = 𝒞.dom x := 𝒞.dom_unique he hxe; subst h; exact 𝒞.comp_self_dom x hxe

lemma comp_of_isIdentity_self {e : C} (he : 𝒞.IsIdentity e) : 𝒞.Comp e e :=
  𝒞.comp_iff_dom_eq_ran.mpr (he.trans (𝒞.isIdentity_iff_ran_eq.mp he).symm)

lemma comp?_self_of_isIdentity {e : C} (he : 𝒞.IsIdentity e) : 𝒞.comp? e e = some e := by
  have hr : 𝒞.ran e = e := 𝒞.isIdentity_iff_ran_eq.mp he
  calc 𝒞.comp? e e = 𝒞.comp? (𝒞.ran e) e := by rw [hr]
    _ = some e := 𝒞.comp?_ran_self e
end Basic

/-! ### Homomorphisms, Strong Homomorphisms, and Isomorphisms -/

section Morphisms
variable {C₁ : Type u} {C₂ : Type v} {C₃ : Type w}
variable {𝒞₁ : PartialCategory C₁} {𝒞₂ : PartialCategory C₂} {𝒞₃ : PartialCategory C₃}

/-- A map `φ : C₁ → C₂` is a *partial category homomorphism* if it preserves `dom`, `ran`, and
`comp?` on composable pairs. -/
def IsHom (𝒞₁ : PartialCategory C₁) (𝒞₂ : PartialCategory C₂) (φ : C₁ → C₂) : Prop :=
  (∀ x, φ (𝒞₁.dom x) = 𝒞₂.dom (φ x)) ∧ (∀ x, φ (𝒞₁.ran x) = 𝒞₂.ran (φ x)) ∧
    (∀ ⦃x y : C₁⦄, 𝒞₁.Comp x y → 𝒞₂.comp? (φ x) (φ y) = (𝒞₁.comp? x y).map φ)

lemma isHom_def (𝒞₁ : PartialCategory C₁) (𝒞₂ : PartialCategory C₂) (φ : C₁ → C₂) :
    𝒞₁.IsHom 𝒞₂ φ = ((∀ x, φ (𝒞₁.dom x) = 𝒞₂.dom (φ x)) ∧
      (∀ x, φ (𝒞₁.ran x) = 𝒞₂.ran (φ x)) ∧
      (∀ ⦃x y⦄, 𝒞₁.Comp x y → 𝒞₂.comp? (φ x) (φ y) = (𝒞₁.comp? x y).map φ)) := rfl

/-- Characterization of `IsHom` in terms of `dom`, `ran`, `Comp`, and `comp`. -/
theorem isHom_iff {φ : C₁ → C₂} : 𝒞₁.IsHom 𝒞₂ φ ↔
    (∀ x, φ (𝒞₁.dom x) = 𝒞₂.dom (φ x)) ∧ (∀ x, φ (𝒞₁.ran x) = 𝒞₂.ran (φ x)) ∧
      ∀ ⦃x y : C₁⦄ (hxy : 𝒞₁.Comp x y),
        ∃ hφ : 𝒞₂.Comp (φ x) (φ y), 𝒞₂.comp (φ x) (φ y) hφ = φ (𝒞₁.comp x y hxy) :=
  ⟨fun ⟨hd, hr, hm⟩ ↦ ⟨hd, hr, fun _ _ hxy ↦
      let hcomp := (hm hxy).trans (by rw [𝒞₁.comp?_eq_some hxy, Option.map_some])
      ⟨by simp [Comp, hcomp], 𝒞₂.comp_eq_of_comp?_eq_some hcomp _⟩⟩,
   fun ⟨hd, hr, hm⟩ ↦ ⟨hd, hr, fun _ _ hxy ↦ let ⟨hφ, heq⟩ := hm hxy
      by rw [𝒞₂.comp?_eq_some hφ, 𝒞₁.comp?_eq_some hxy, Option.map_some, heq]⟩⟩

lemma isHom_id (𝒞 : PartialCategory C₁) : 𝒞.IsHom 𝒞 id :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ _ ↦ by simp⟩

/-- Every homomorphism preserves domains: `φ(d(x)) = d(φ(x))`. -/
lemma IsHom.map_dom {φ : C₁ → C₂} (hφ : 𝒞₁.IsHom 𝒞₂ φ) (x : C₁) :
    φ (𝒞₁.dom x) = 𝒞₂.dom (φ x) := hφ.1 x

/-- Every homomorphism preserves ranges: `φ(r(x)) = r(φ(x))`. -/
lemma IsHom.map_ran {φ : C₁ → C₂} (hφ : 𝒞₁.IsHom 𝒞₂ φ) (x : C₁) :
    φ (𝒞₁.ran x) = 𝒞₂.ran (φ x) := hφ.2.1 x

/-- Every homomorphism maps identities to identities. -/
theorem IsHom.map_isIdentity {φ : C₁ → C₂} (hφ : 𝒞₁.IsHom 𝒞₂ φ) {e : C₁}
    (he : 𝒞₁.IsIdentity e) : 𝒞₂.IsIdentity (φ e) := by rw [isIdentity_def, ← hφ.map_dom, he]

lemma IsHom.map_comp? {φ : C₁ → C₂} (hφ : 𝒞₁.IsHom 𝒞₂ φ) {x y : C₁} (hxy : 𝒞₁.Comp x y) :
    𝒞₂.comp? (φ x) (φ y) = (𝒞₁.comp? x y).map φ := hφ.2.2 hxy

lemma IsHom.comp_map {φ : C₁ → C₂} (hφ : 𝒞₁.IsHom 𝒞₂ φ) {x y : C₁} (hxy : 𝒞₁.Comp x y) :
    𝒞₂.Comp (φ x) (φ y) := by rw [comp_iff_isSome, hφ.2.2 hxy, Option.isSome_map]; exact hxy

lemma IsHom.map_comp {φ : C₁ → C₂} (hφ : 𝒞₁.IsHom 𝒞₂ φ) {x y : C₁} (hxy : 𝒞₁.Comp x y) :
    𝒞₂.comp (φ x) (φ y) (hφ.comp_map hxy) = φ (𝒞₁.comp x y hxy) :=
  𝒞₂.comp_eq_of_comp?_eq_some (by have hm := hφ.2.2 hxy; rwa [𝒞₁.comp?_eq_some hxy] at hm) _

lemma IsHom.comp {φ : C₁ → C₂} {ψ : C₂ → C₃} (hψ : 𝒞₂.IsHom 𝒞₃ ψ) (hφ : 𝒞₁.IsHom 𝒞₂ φ) :
    𝒞₁.IsHom 𝒞₃ (ψ ∘ φ) :=
  ⟨fun x ↦ by simp [hφ.map_dom, hψ.map_dom], fun x ↦ by simp [hφ.map_ran, hψ.map_ran],
   fun _ _ hxy ↦ by
    rw [Function.comp_apply, Function.comp_apply, hψ.2.2 (hφ.comp_map hxy), hφ.2.2 hxy,
      Option.map_map]⟩

/-- A *strong partial category homomorphism* is a homomorphism that also reflects composability. -/
def IsStrongHom (𝒞₁ : PartialCategory C₁) (𝒞₂ : PartialCategory C₂) (φ : C₁ → C₂) : Prop :=
  𝒞₁.IsHom 𝒞₂ φ ∧ ∀ ⦃x y : C₁⦄, 𝒞₂.Comp (φ x) (φ y) → 𝒞₁.Comp x y

lemma isStrongHom_def (𝒞₁ : PartialCategory C₁) (𝒞₂ : PartialCategory C₂) (φ : C₁ → C₂) :
    𝒞₁.IsStrongHom 𝒞₂ φ = (𝒞₁.IsHom 𝒞₂ φ ∧ ∀ ⦃x y⦄, 𝒞₂.Comp (φ x) (φ y) → 𝒞₁.Comp x y) := rfl

/-- Strong homomorphisms preserve `dom`, `ran`, and `comp? (φ x) (φ y) = (comp? x y).map φ`
unconditionally for all pairs. -/
theorem isStrongHom_iff_comp?_eq {φ : C₁ → C₂} :
    𝒞₁.IsStrongHom 𝒞₂ φ ↔
      (∀ x, φ (𝒞₁.dom x) = 𝒞₂.dom (φ x)) ∧ (∀ x, φ (𝒞₁.ran x) = 𝒞₂.ran (φ x)) ∧
        ∀ x y : C₁, 𝒞₂.comp? (φ x) (φ y) = (𝒞₁.comp? x y).map φ :=
  ⟨fun ⟨hφ, hr⟩ ↦ ⟨hφ.1, hφ.2.1, fun x y ↦ by
    by_cases hc : 𝒞₁.Comp x y
    · exact hφ.2.2 hc
    · rw [𝒞₁.comp?_eq_none_iff.mpr hc, 𝒞₂.comp?_eq_none_iff.mpr fun h ↦ hc (hr h),
        Option.map_none]⟩,
   fun ⟨hd, hr, hm⟩ ↦ ⟨⟨hd, hr, fun _ _ _ ↦ hm _ _⟩, fun x y hc ↦ by
    simpa [comp_iff_isSome, hm x y] using hc⟩⟩

/-- A homomorphism is strong iff it is injective on `𝒞₁.identities`. -/
theorem isStrongHom_iff_injOn_identities {φ : C₁ → C₂} (hφ : 𝒞₁.IsHom 𝒞₂ φ) :
    𝒞₁.IsStrongHom 𝒞₂ φ ↔ Set.InjOn φ 𝒞₁.identities :=
  ⟨fun ⟨_, hrefl⟩ _ he₁ _ he₂ heq ↦ 𝒞₁.eq_of_isIdentity_comp he₁ he₂
      (hrefl (heq ▸ 𝒞₂.comp_of_isIdentity_self (hφ.map_isIdentity he₁))),
    fun hinj ↦ ⟨hφ, fun x y hc ↦ 𝒞₁.comp_iff_dom_eq_ran.mpr (hinj (by simp) (by simp)
      (by rw [hφ.map_dom, hφ.map_ran]; exact 𝒞₂.comp_iff_dom_eq_ran.mp hc))⟩⟩

/-- Every injective homomorphism is automatically strong. -/
theorem IsHom.isStrongHom_of_injective {φ : C₁ → C₂} (hφ : 𝒞₁.IsHom 𝒞₂ φ)
    (hinj : Function.Injective φ) : 𝒞₁.IsStrongHom 𝒞₂ φ :=
  (isStrongHom_iff_injOn_identities hφ).mpr hinj.injOn

lemma isStrongHom_id (𝒞 : PartialCategory C₁) : 𝒞.IsStrongHom 𝒞 id :=
  ⟨isHom_id 𝒞, fun _ _ h ↦ h⟩

lemma IsStrongHom.comp {φ : C₁ → C₂} {ψ : C₂ → C₃} (hψ : 𝒞₂.IsStrongHom 𝒞₃ ψ)
    (hφ : 𝒞₁.IsStrongHom 𝒞₂ φ) : 𝒞₁.IsStrongHom 𝒞₃ (ψ ∘ φ) :=
  ⟨hψ.1.comp hφ.1, fun _ _ h ↦ hφ.2 (hψ.2 h)⟩

/-- The inverse of a bijective homomorphism is automatically a homomorphism. -/
theorem isHom_equiv_symm (e : C₁ ≃ C₂) (h : 𝒞₁.IsHom 𝒞₂ e) : 𝒞₂.IsHom 𝒞₁ e.symm :=
  ⟨fun x ↦ e.injective (by rw [e.apply_symm_apply, h.map_dom, e.apply_symm_apply]),
   fun x ↦ e.injective (by rw [e.apply_symm_apply, h.map_ran, e.apply_symm_apply]),
   fun x y hxy ↦ by
    have hc := (h.isStrongHom_of_injective e.injective).2
      (show 𝒞₂.Comp (e (e.symm x)) (e (e.symm y)) by simpa using hxy)
    have hm := h.map_comp? hc
    rw [e.apply_symm_apply, e.apply_symm_apply, 𝒞₁.comp?_eq_some hc] at hm
    rw [𝒞₁.comp?_eq_some hc, hm, Option.map_some, Option.map_some, e.symm_apply_apply]⟩

/-- Bundled homomorphism between partial categories. -/
@[ext] structure Hom (𝒞₁ : PartialCategory C₁) (𝒞₂ : PartialCategory C₂) where
  /-- Underlying function. -/ toFun : C₁ → C₂
  /-- Homomorphism property. -/ isHom' : 𝒞₁.IsHom 𝒞₂ toFun

/-- `FunLike` instance for bundled partial category homomorphisms. -/
instance instFunLikeHom (𝒞₁ : PartialCategory C₁) (𝒞₂ : PartialCategory C₂) :
    FunLike (𝒞₁.Hom 𝒞₂) C₁ C₂ := ⟨Hom.toFun, fun f g h ↦ by cases f; cases g; congr⟩

lemma Hom.isHom (φ : 𝒞₁.Hom 𝒞₂) : 𝒞₁.IsHom 𝒞₂ φ := φ.isHom'

/-- Identity bundled homomorphism. -/
def Hom.id (𝒞 : PartialCategory C₁) : 𝒞.Hom 𝒞 := ⟨_root_.id, isHom_id 𝒞⟩

/-- Composition of bundled homomorphisms. -/
def Hom.comp (ψ : 𝒞₂.Hom 𝒞₃) (φ : 𝒞₁.Hom 𝒞₂) : 𝒞₁.Hom 𝒞₃ := ⟨ψ ∘ φ, ψ.isHom'.comp φ.isHom'⟩

@[simp, grind =] lemma Hom.id_apply (𝒞 : PartialCategory C₁) (x : C₁) : Hom.id 𝒞 x = x := rfl

@[simp, grind =] lemma Hom.comp_apply (ψ : 𝒞₂.Hom 𝒞₃) (φ : 𝒞₁.Hom 𝒞₂) (x : C₁) :
    (ψ.comp φ) x = ψ (φ x) := rfl

/-- Bundled strong homomorphism between partial categories. -/
@[ext] structure StrongHom (𝒞₁ : PartialCategory C₁) (𝒞₂ : PartialCategory C₂) where
  /-- Underlying function. -/ toFun : C₁ → C₂
  /-- Strong homomorphism property. -/ isStrongHom' : 𝒞₁.IsStrongHom 𝒞₂ toFun

/-- `FunLike` instance for bundled strong partial category homomorphisms. -/
instance instFunLikeStrongHom (𝒞₁ : PartialCategory C₁) (𝒞₂ : PartialCategory C₂) :
    FunLike (𝒞₁.StrongHom 𝒞₂) C₁ C₂ :=
  ⟨StrongHom.toFun, fun f g h ↦ by cases f; cases g; congr⟩

lemma StrongHom.isStrongHom (φ : 𝒞₁.StrongHom 𝒞₂) : 𝒞₁.IsStrongHom 𝒞₂ φ := φ.isStrongHom'

/-- Coerce a bundled strong homomorphism to a bundled homomorphism. -/
def StrongHom.toHom (φ : 𝒞₁.StrongHom 𝒞₂) : 𝒞₁.Hom 𝒞₂ := ⟨φ.toFun, φ.isStrongHom'.1⟩

/-- Identity bundled strong homomorphism. -/
def StrongHom.id (𝒞 : PartialCategory C₁) : 𝒞.StrongHom 𝒞 := ⟨_root_.id, isStrongHom_id 𝒞⟩

/-- Composition of bundled strong homomorphisms. -/
def StrongHom.comp (ψ : 𝒞₂.StrongHom 𝒞₃) (φ : 𝒞₁.StrongHom 𝒞₂) : 𝒞₁.StrongHom 𝒞₃ :=
  ⟨ψ ∘ φ, ψ.isStrongHom'.comp φ.isStrongHom'⟩

@[simp, grind =] lemma StrongHom.id_apply (𝒞 : PartialCategory C₁) (x : C₁) :
    StrongHom.id 𝒞 x = x := rfl

@[simp, grind =] lemma StrongHom.comp_apply (ψ : 𝒞₂.StrongHom 𝒞₃) (φ : 𝒞₁.StrongHom 𝒞₂)
    (x : C₁) : (ψ.comp φ) x = ψ (φ x) := rfl

/-- Bundled isomorphism between partial categories. -/
@[ext] structure Iso (𝒞₁ : PartialCategory C₁) (𝒞₂ : PartialCategory C₂) where
  /-- Underlying bijection. -/ toEquiv : C₁ ≃ C₂
  /-- Forward homomorphism proof. -/ isHom_toFun : 𝒞₁.IsHom 𝒞₂ toEquiv
  /-- Inverse homomorphism proof. -/ isHom_invFun : 𝒞₂.IsHom 𝒞₁ toEquiv.symm

/-- `EquivLike` instance for bundled partial category isomorphisms. -/
instance instEquivLikeIso (𝒞₁ : PartialCategory C₁) (𝒞₂ : PartialCategory C₂) :
    EquivLike (𝒞₁.Iso 𝒞₂) C₁ C₂ :=
  ⟨fun e ↦ e.toEquiv, fun e ↦ e.toEquiv.symm, fun e ↦ e.toEquiv.left_inv,
    fun e ↦ e.toEquiv.right_inv, fun e₁ e₂ h _ ↦ by
      cases e₁; cases e₂; congr 1; exact Equiv.coe_fn_injective h⟩

/-- Reflexivity isomorphism. -/
def Iso.refl (𝒞 : PartialCategory C₁) : 𝒞.Iso 𝒞 := ⟨Equiv.refl C₁, isHom_id 𝒞, isHom_id 𝒞⟩

/-- Inverse isomorphism. -/
def Iso.symm (e : 𝒞₁.Iso 𝒞₂) : 𝒞₂.Iso 𝒞₁ := ⟨e.toEquiv.symm, e.isHom_invFun, e.isHom_toFun⟩

/-- Composition of partial category isomorphisms. -/
def Iso.trans (e₁ : 𝒞₁.Iso 𝒞₂) (e₂ : 𝒞₂.Iso 𝒞₃) : 𝒞₁.Iso 𝒞₃ :=
  ⟨e₁.toEquiv.trans e₂.toEquiv, e₂.isHom_toFun.comp e₁.isHom_toFun,
    e₁.isHom_invFun.comp e₂.isHom_invFun⟩

/-- View an isomorphism as a bundled strong homomorphism. -/
def Iso.toStrongHom (e : 𝒞₁.Iso 𝒞₂) : 𝒞₁.StrongHom 𝒞₂ :=
  ⟨e.toEquiv, e.isHom_toFun.isStrongHom_of_injective e.toEquiv.injective⟩

/-- A map extends to a `PartialCategory.Iso` iff it is a bijective homomorphism. -/
theorem exists_iso_iff_bijective_and_isHom {φ : C₁ → C₂} :
    (∃ e : 𝒞₁.Iso 𝒞₂, (e : C₁ → C₂) = φ) ↔ Function.Bijective φ ∧ 𝒞₁.IsHom 𝒞₂ φ :=
  ⟨fun ⟨e, he⟩ ↦ ⟨he ▸ e.toEquiv.bijective, he ▸ e.isHom_toFun⟩, fun ⟨hbij, hh⟩ ↦
    let e := Equiv.ofBijective φ hbij; ⟨⟨e, hh, isHom_equiv_symm e hh⟩, rfl⟩⟩

/-- A map extends to a `PartialCategory.Iso` iff it is a bijective strong homomorphism. -/
theorem exists_iso_iff_bijective_and_isStrongHom {φ : C₁ → C₂} :
    (∃ e : 𝒞₁.Iso 𝒞₂, (e : C₁ → C₂) = φ) ↔ Function.Bijective φ ∧ 𝒞₁.IsStrongHom 𝒞₂ φ :=
  exists_iso_iff_bijective_and_isHom.trans
    ⟨fun ⟨hb, hh⟩ ↦ ⟨hb, hh.isStrongHom_of_injective hb.1⟩, fun ⟨hb, hs⟩ ↦ ⟨hb, hs.1⟩⟩
end Morphisms

/-! ### Bidirectional Bridge to Mathlib `CategoryTheory.SmallCategory` -/

section ToCat
variable {C : Type u} (𝒞 : PartialCategory C)
/-- View `𝒞 : PartialCategory C` as a `SmallCategory` on `𝒞.Identities` (`f ≫ g = gf`). -/
@[instance_reducible] def toSmallCategory : SmallCategory 𝒞.Identities where
  Hom e₁ e₂ := {x : C // 𝒞.dom x = e₁.1 ∧ 𝒞.ran x = e₂.1}
  id e := ⟨e.1, e.2, 𝒞.isIdentity_iff_ran_eq.mp e.2⟩
  comp f g := ⟨𝒞.comp g.1 f.1 (𝒞.comp_iff_dom_eq_ran.mpr (g.2.1.trans f.2.2.symm)),
    (𝒞.dom_comp_val _).trans f.2.1, (𝒞.ran_comp_val _).trans g.2.2⟩
  id_comp {X _} _ := Subtype.ext (𝒞.comp_right_of_isIdentity X.2 _)
  comp_id {_ Y} _ := Subtype.ext (𝒞.comp_left_of_isIdentity Y.2 _)
  assoc _ _ _ := Subtype.ext (𝒞.comp_assoc _ _)
end ToCat

section OfCat
variable (C : Type u) [SmallCategory C]
/-- `PartialCategory` on `Σ x y : C, x ⟶ y` with `(y, z, g)(x, y, f) = (x, z, f ≫ g)`. -/
noncomputable def ofSmallCategory : PartialCategory (Σ x y : C, x ⟶ y) where
  comp? p q := by
    classical exact if h : q.2.1 = p.1 then some ⟨q.1, p.2.1, q.2.2 ≫ eqToHom h ≫ p.2.2⟩ else none
  dom p := ⟨p.1, p.1, 𝟙 p.1⟩
  ran p := ⟨p.2.1, p.2.1, 𝟙 p.2.1⟩
  comp?_ran_self p := by classical simp
  comp?_self_dom p := by classical simp
  dom_ran _ := rfl
  ran_dom _ := rfl
  comp?_isSome_iff p q := by
    classical rcases p with ⟨x₁, y₁, f₁⟩; rcases q with ⟨x₂, y₂, f₂⟩
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hq : y₂ = x₁ := by by_contra hne; simp [hne] at h
      subst hq; rfl
    · have hp : x₁ = y₂ := congrArg Sigma.fst h; subst hp; simp
  ran_comp p q z h := by
    classical by_cases hqp : q.2.1 = p.1
    · simp only [hqp, ↓reduceDIte, Option.some.injEq] at h; subst h; rfl
    · simp [hqp] at h
  dom_comp p q z h := by
    classical by_cases hqp : q.2.1 = p.1
    · simp only [hqp, ↓reduceDIte, Option.some.injEq] at h; subst h; rfl
    · simp [hqp] at h
  comp?_assoc p q r := by
    classical rcases p with ⟨x₁, y₁, f₁⟩; rcases q with ⟨x₂, y₂, f₂⟩; rcases r with ⟨x₃, y₃, f₃⟩
    by_cases h1 : y₂ = x₁ <;> by_cases h2 : y₃ = x₂
    · subst h1; subst h2; simp
    all_goals simp [h1, h2]
variable {C}
@[simp, grind =] lemma ofSmallCategory_comp?_eq {x y z : C} (g : y ⟶ z) (f : x ⟶ y) :
    (ofSmallCategory C).comp? ⟨y, z, g⟩ ⟨x, y, f⟩ = some ⟨x, z, f ≫ g⟩ := by
  classical simp [ofSmallCategory]

lemma ofSmallCategory_comp_iff {p q : Σ x y : C, x ⟶ y} :
    (ofSmallCategory C).Comp p q ↔ q.2.1 = p.1 := by classical simp [Comp, ofSmallCategory]

@[simp, grind =] lemma ofSmallCategory_dom (p : Σ x y : C, x ⟶ y) :
    (ofSmallCategory C).dom p = ⟨p.1, p.1, 𝟙 p.1⟩ := rfl

@[simp, grind =] lemma ofSmallCategory_ran (p : Σ x y : C, x ⟶ y) :
    (ofSmallCategory C).ran p = ⟨p.2.1, p.2.1, 𝟙 p.2.1⟩ := rfl

lemma ofSmallCategory_isIdentity_id (x : C) : (ofSmallCategory C).IsIdentity ⟨x, x, 𝟙 x⟩ := rfl

lemma ofSmallCategory_isIdentity_iff {p : Σ x y : C, x ⟶ y} :
    (ofSmallCategory C).IsIdentity p ↔ ∃ x : C, p = ⟨x, x, 𝟙 x⟩ :=
  ⟨fun h ↦ ⟨p.1, h.symm⟩, fun ⟨_, hx⟩ ↦ by subst hx; rfl⟩
end OfCat

/-- Bijection between the identities of `ofSmallCategory C` and the objects of `C`. -/
def ofSmallCategoryIdentitiesEquiv (C : Type u) [SmallCategory C] :
    (ofSmallCategory C).Identities ≃ C where
  toFun e := e.1.1
  invFun x := ⟨⟨x, x, 𝟙 x⟩, ofSmallCategory_isIdentity_id x⟩
  left_inv e := by
    rcases e with ⟨p, hp⟩; obtain ⟨_, rfl⟩ := ofSmallCategory_isIdentity_iff.mp hp; rfl
  right_inv _ := rfl

@[simp, grind =] lemma ofSmallCategoryIdentitiesEquiv_apply (C : Type u) [SmallCategory C]
    (e : (ofSmallCategory C).Identities) : ofSmallCategoryIdentitiesEquiv C e = e.1.1 := rfl

@[simp, grind =] lemma ofSmallCategoryIdentitiesEquiv_symm_apply (C : Type u) [SmallCategory C]
    (x : C) : ((ofSmallCategoryIdentitiesEquiv C).symm x).1 = ⟨x, x, 𝟙 x⟩ := rfl

/-- Round-trip isomorphism `𝒞 ≅ ofSmallCategory (toSmallCategory 𝒞)`. -/
noncomputable def isoOfSmallCategoryToSmallCategory {C : Type u} (𝒞 : PartialCategory C) :
    𝒞.Iso (@ofSmallCategory 𝒞.Identities 𝒞.toSmallCategory) := by
  let _ : SmallCategory 𝒞.Identities := 𝒞.toSmallCategory
  let e : C ≃ Σ x y : 𝒞.Identities, x ⟶ y :=
    ⟨fun x ↦ ⟨𝒞.domId x, 𝒞.ranId x, ⟨x, rfl, rfl⟩⟩, (·.2.2.1), fun _ ↦ rfl,
      fun ⟨x, y, ⟨z, hd, hr⟩⟩ ↦ by
        have hx : 𝒞.domId z = x := Subtype.ext hd; have hy : 𝒞.ranId z = y := Subtype.ext hr
        subst hx; subst hy; rfl⟩
  have hrev : (@ofSmallCategory 𝒞.Identities 𝒞.toSmallCategory).IsHom 𝒞 e.symm :=
    ⟨fun ⟨x, y, f⟩ ↦ f.2.1.symm, fun ⟨x, y, f⟩ ↦ f.2.2.symm, fun p q hc ↦ by
      rcases p with ⟨x₁, y₁, f⟩; rcases q with ⟨x₂, y₂, g⟩
      have heq : y₂ = x₁ := (@ofSmallCategory_comp_iff _ 𝒞.toSmallCategory _ _).mp hc
      subst heq; rw [@ofSmallCategory_comp?_eq _ 𝒞.toSmallCategory _ _ _ f g, Option.map_some]
      exact 𝒞.comp?_eq_some (𝒞.comp_iff_dom_eq_ran.mpr (f.2.1.trans g.2.2.symm))⟩
  exact ⟨e, isHom_equiv_symm e.symm hrev, hrev⟩

private lemma toSmallCategory_eqToHom_val {C : Type u} (𝒞 : PartialCategory C)
    {a b : 𝒞.Identities} (h : a = b) :
    (@eqToHom 𝒞.Identities 𝒞.toSmallCategory.toCategoryStruct a b h).1 = a.1 := by cases h; rfl

private lemma toSmallCategory_comp_eqToHom_left {C : Type u} (𝒞 : PartialCategory C)
    {a b c : 𝒞.Identities} (h : a = b)
    (f : @Quiver.Hom 𝒞.Identities 𝒞.toSmallCategory.toQuiver b c) :
    (@CategoryStruct.comp 𝒞.Identities 𝒞.toSmallCategory.toCategoryStruct a b c
      (@eqToHom 𝒞.Identities 𝒞.toSmallCategory.toCategoryStruct a b h) f).1 = f.1 := by
  let _ : SmallCategory 𝒞.Identities := 𝒞.toSmallCategory; cases h; simp

private lemma toSmallCategory_comp_eqToHom_right {C : Type u} (𝒞 : PartialCategory C)
    {a b c : 𝒞.Identities}
    (f : @Quiver.Hom 𝒞.Identities 𝒞.toSmallCategory.toQuiver a b) (h : b = c) :
    (@CategoryStruct.comp 𝒞.Identities 𝒞.toSmallCategory.toCategoryStruct a b c f
      (@eqToHom 𝒞.Identities 𝒞.toSmallCategory.toCategoryStruct b c h)).1 = f.1 := by
  let _ : SmallCategory 𝒞.Identities := 𝒞.toSmallCategory; cases h; simp

private lemma toSmallCategory_map_arrow_id {C₁ : Type u} {D : Type v}
    {𝒞₁ : PartialCategory C₁} [Category.{w} D]
    (F : @Functor 𝒞₁.Identities 𝒞₁.toSmallCategory D _) (e : 𝒞₁.Identities) :
    let _ : SmallCategory 𝒞₁.Identities := 𝒞₁.toSmallCategory
    (F.map (⟨e.1, rfl, rfl⟩ : 𝒞₁.domId e.1 ⟶ 𝒞₁.ranId e.1)) =
      eqToHom (congrArg F.obj (Subtype.ext ((𝒞₁.isIdentity_def e.1).mp e.2))) ≫ 𝟙 (F.obj e) ≫
        eqToHom (congrArg F.obj (Subtype.ext (𝒞₁.isIdentity_iff_ran_eq.mp e.2)).symm) := by
  let _ : SmallCategory 𝒞₁.Identities := 𝒞₁.toSmallCategory
  have ha : (⟨e.1, rfl, rfl⟩ : 𝒞₁.domId e.1 ⟶ 𝒞₁.ranId e.1) =
      eqToHom (Subtype.ext ((𝒞₁.isIdentity_def e.1).mp e.2)) ≫ 𝟙 e ≫
        eqToHom (Subtype.ext (𝒞₁.isIdentity_iff_ran_eq.mp e.2)).symm := Subtype.ext (by
    rw [toSmallCategory_comp_eqToHom_left, Category.id_comp, toSmallCategory_eqToHom_val])
  rw [ha, F.map_comp, F.map_comp, F.map_id, eqToHom_map, eqToHom_map]

private lemma toSmallCategory_map_arrow_id_val {C₁ : Type u} {C₂ : Type v}
    {𝒞₁ : PartialCategory C₁} {𝒞₂ : PartialCategory C₂}
    (F : @Functor 𝒞₁.Identities 𝒞₁.toSmallCategory 𝒞₂.Identities 𝒞₂.toSmallCategory)
    (e : 𝒞₁.Identities) :
    (@Functor.map _ 𝒞₁.toSmallCategory _ 𝒞₂.toSmallCategory F (𝒞₁.domId e.1) (𝒞₁.ranId e.1)
      ⟨e.1, rfl, rfl⟩).1 = (@Functor.obj _ 𝒞₁.toSmallCategory _ 𝒞₂.toSmallCategory F e).1 := by
  let _ : SmallCategory 𝒞₁.Identities := 𝒞₁.toSmallCategory
  let _ : SmallCategory 𝒞₂.Identities := 𝒞₂.toSmallCategory
  have h1 : 𝒞₁.domId e.1 = e := Subtype.ext ((𝒞₁.isIdentity_def e.1).mp e.2)
  change (F.map (⟨e.1, rfl, rfl⟩ : 𝒞₁.domId e.1 ⟶ 𝒞₁.ranId e.1)).1 = (F.obj e).1
  rw [toSmallCategory_map_arrow_id F e, Category.id_comp, eqToHom_trans,
    toSmallCategory_eqToHom_val]
  exact congrArg Subtype.val (congrArg F.obj h1)

private lemma toSmallCategory_comp_val {C : Type u} (𝒞 : PartialCategory C)
    {a b c : 𝒞.Identities} (f : @Quiver.Hom 𝒞.Identities 𝒞.toSmallCategory.toQuiver a b)
    (g : @Quiver.Hom 𝒞.Identities 𝒞.toSmallCategory.toQuiver b c) :
    (@CategoryStruct.comp 𝒞.Identities 𝒞.toSmallCategory.toCategoryStruct a b c f g).1 =
      𝒞.comp g.1 f.1 (𝒞.comp_iff_dom_eq_ran.mpr (g.2.1.trans f.2.2.symm)) := rfl

private lemma toSmallCategory_arrow_comp {C : Type u} (𝒞 : PartialCategory C)
    {x y : C} (hxy : 𝒞.Comp x y) :
    let _ : SmallCategory 𝒞.Identities := 𝒞.toSmallCategory
    (⟨𝒞.comp x y hxy, rfl, rfl⟩ : 𝒞.domId (𝒞.comp x y hxy) ⟶ 𝒞.ranId (𝒞.comp x y hxy)) =
      eqToHom (Subtype.ext (𝒞.dom_comp_val hxy) : 𝒞.domId (𝒞.comp x y hxy) = 𝒞.domId y) ≫
        (⟨y, rfl, rfl⟩ : 𝒞.domId y ⟶ 𝒞.ranId y) ≫
        eqToHom (Subtype.ext (𝒞.comp_iff_dom_eq_ran.mp hxy) : 𝒞.domId x = 𝒞.ranId y).symm ≫
        (⟨x, rfl, rfl⟩ : 𝒞.domId x ⟶ 𝒞.ranId x) ≫
        eqToHom (Subtype.ext (𝒞.ran_comp_val hxy) : 𝒞.ranId (𝒞.comp x y hxy) = 𝒞.ranId x).symm := by
  let _ : SmallCategory 𝒞.Identities := 𝒞.toSmallCategory; apply Subtype.ext
  rw [toSmallCategory_comp_eqToHom_left, ← Category.assoc, ← Category.assoc]
  have h1 := toSmallCategory_comp_eqToHom_right 𝒞
    (((⟨y, rfl, rfl⟩ : 𝒞.domId y ⟶ 𝒞.ranId y) ≫
      eqToHom (Subtype.ext (𝒞.comp_iff_dom_eq_ran.mp hxy) : 𝒞.domId x = 𝒞.ranId y).symm) ≫
      (⟨x, rfl, rfl⟩ : 𝒞.domId x ⟶ 𝒞.ranId x))
    (Subtype.ext (𝒞.ran_comp_val hxy) : 𝒞.ranId (𝒞.comp x y hxy) = 𝒞.ranId x).symm
  rw [h1, toSmallCategory_comp_val]
  have h2 := toSmallCategory_comp_eqToHom_right 𝒞 (⟨y, rfl, rfl⟩ : 𝒞.domId y ⟶ 𝒞.ranId y)
    (Subtype.ext (𝒞.comp_iff_dom_eq_ran.mp hxy) : 𝒞.domId x = 𝒞.ranId y).symm
  change 𝒞.comp x y hxy = 𝒞.comp x _ _; congr 1; exact h2.symm

/-- Canonical equivalence between partial category homomorphisms `𝒞₁.Hom 𝒞₂` and functors
`𝒞₁.toSmallCategory ⥤ 𝒞₂.toSmallCategory`. -/
def homEquivFunctor {C₁ : Type u} {C₂ : Type v}
    (𝒞₁ : PartialCategory C₁) (𝒞₂ : PartialCategory C₂) :
    𝒞₁.Hom 𝒞₂ ≃ @Functor 𝒞₁.Identities 𝒞₁.toSmallCategory 𝒞₂.Identities 𝒞₂.toSmallCategory :=
  let _ : SmallCategory 𝒞₁.Identities := 𝒞₁.toSmallCategory
  let _ : SmallCategory 𝒞₂.Identities := 𝒞₂.toSmallCategory
  let arrow : ∀ x : C₁, 𝒞₁.domId x ⟶ 𝒞₁.ranId x := fun x ↦ ⟨x, rfl, rfl⟩
  { toFun := fun φ ↦
      { obj := fun e ↦ ⟨φ e.1, φ.isHom.map_isIdentity e.2⟩
        map := fun f ↦ ⟨φ f.1, (φ.isHom.map_dom f.1).symm.trans (congrArg φ f.2.1),
          (φ.isHom.map_ran f.1).symm.trans (congrArg φ f.2.2)⟩
        map_id := fun _ ↦ rfl
        map_comp := fun _ _ ↦ Subtype.ext (φ.isHom.map_comp _).symm }
    invFun := fun F ↦
      { toFun := fun x ↦ (F.map (arrow x)).1
        isHom' := by
          have hid : ∀ e : 𝒞₁.Identities, (F.map (arrow e.1)).1 = (F.obj e).1 :=
            fun e ↦ toSmallCategory_map_arrow_id_val F e
          refine ⟨fun x ↦ (hid (𝒞₁.domId x)).trans (F.map (arrow x)).2.1.symm,
            fun x ↦ (hid (𝒞₁.ranId x)).trans (F.map (arrow x)).2.2.symm, fun x y hxy ↦ ?_⟩
          have hd : 𝒞₁.domId x = 𝒞₁.ranId y := Subtype.ext (𝒞₁.comp_iff_dom_eq_ran.mp hxy)
          rw [𝒞₁.comp?_eq_some hxy, Option.map_some, 𝒞₂.comp?_eq_some (𝒞₂.comp_iff_dom_eq_ran.mpr
            ((F.map (arrow x)).2.1.trans (by rw [hd]; exact (F.map (arrow y)).2.2.symm)))]
          refine congrArg some ?_
          have hc : (F.map (arrow (𝒞₁.comp x y hxy))).1 =
              ((F.map (arrow y) ≫ eqToHom (congrArg F.obj hd.symm)) ≫ F.map (arrow x)).1 := by
            change (F.map ⟨𝒞₁.comp x y hxy, rfl, rfl⟩).1 = _
            rw [toSmallCategory_arrow_comp 𝒞₁ hxy, F.map_comp, F.map_comp, F.map_comp,
              F.map_comp, eqToHom_map, eqToHom_map, eqToHom_map,
              toSmallCategory_comp_eqToHom_left, ← Category.assoc, ← Category.assoc]
            exact toSmallCategory_comp_eqToHom_right 𝒞₂ _ _
          rw [hc, toSmallCategory_comp_val]
          congr 1; exact (toSmallCategory_comp_eqToHom_right 𝒞₂ (F.map (arrow y)) _).symm }
    left_inv := fun _ ↦ DFunLike.coe_injective rfl
    right_inv := fun F ↦ by
      have hid : ∀ e : 𝒞₁.Identities, (F.map (arrow e.1)).1 = (F.obj e).1 :=
        fun e ↦ toSmallCategory_map_arrow_id_val F e
      have hobj : ∀ e : 𝒞₁.Identities,
          (⟨(F.map (arrow e.1)).1, (hid e).symm ▸ (F.obj e).2⟩ : 𝒞₂.Identities) = F.obj e :=
        fun e ↦ Subtype.ext (hid e)
      refine Functor.hext hobj (fun a b f ↦ ?_)
      have hf : arrow f.1 =
          eqToHom (Subtype.ext f.2.1) ≫ f ≫ eqToHom (Subtype.ext f.2.2).symm := Subtype.ext (by
        rw [toSmallCategory_comp_eqToHom_left, toSmallCategory_comp_eqToHom_right])
      have hmap : (F.map (arrow f.1)).1 = (F.map f).1 := by
        rw [hf, F.map_comp, F.map_comp, eqToHom_map, eqToHom_map,
          toSmallCategory_comp_eqToHom_left, toSmallCategory_comp_eqToHom_right]
      refine (conj_eqToHom_iff_heq _ _ (hobj a) (hobj b)).mp (Subtype.ext ?_)
      rw [toSmallCategory_comp_eqToHom_left, toSmallCategory_comp_eqToHom_right]; exact hmap }

@[simp] lemma homEquivFunctor_apply_obj {C₁ : Type u} {C₂ : Type v}
    (𝒞₁ : PartialCategory C₁) (𝒞₂ : PartialCategory C₂) (φ : 𝒞₁.Hom 𝒞₂) (e : 𝒞₁.Identities) :
    (@Functor.obj _ 𝒞₁.toSmallCategory _ 𝒞₂.toSmallCategory
      (homEquivFunctor 𝒞₁ 𝒞₂ φ) e).1 = φ e.1 := rfl

@[simp] lemma homEquivFunctor_apply_map {C₁ : Type u} {C₂ : Type v}
    (𝒞₁ : PartialCategory C₁) (𝒞₂ : PartialCategory C₂) (φ : 𝒞₁.Hom 𝒞₂)
    {e₁ e₂ : 𝒞₁.Identities} (f : @Quiver.Hom 𝒞₁.Identities 𝒞₁.toSmallCategory.toQuiver e₁ e₂) :
    (@Functor.map _ 𝒞₁.toSmallCategory _ 𝒞₂.toSmallCategory
      (homEquivFunctor 𝒞₁ 𝒞₂ φ) _ _ f).1 = φ f.1 := rfl

@[simp] lemma homEquivFunctor_symm_apply {C₁ : Type u} {C₂ : Type v}
    (𝒞₁ : PartialCategory C₁) (𝒞₂ : PartialCategory C₂)
    (F : @Functor 𝒞₁.Identities 𝒞₁.toSmallCategory 𝒞₂.Identities 𝒞₂.toSmallCategory) (x : C₁) :
    (homEquivFunctor 𝒞₁ 𝒞₂).symm F x =
      (@Functor.map _ 𝒞₁.toSmallCategory _ 𝒞₂.toSmallCategory F (𝒞₁.domId x) (𝒞₁.ranId x)
        ⟨x, rfl, rfl⟩).1 := rfl

/-! ### Bridge to `PartialGroupoid` and `CategoryTheory.Groupoid` -/

end PartialCategory

namespace PartialGroupoid
variable {G : Type u} (𝒢 : PartialGroupoid G)
/-- View a `PartialGroupoid G` as a `PartialCategory G` with the same `mul?`, `dom`, and `ran`. -/
noncomputable def toPartialCategory : PartialCategory G where
  comp? := 𝒢.mul?; dom := 𝒢.dom; ran := 𝒢.ran
  comp?_ran_self := 𝒢.mul?_ran; comp?_self_dom := 𝒢.mul?_dom
  dom_ran := 𝒢.dom_ran; ran_dom := 𝒢.ran_dom
  comp?_isSome_iff _ _ := 𝒢.comp_iff_dom_eq_ran
  ran_comp x y _ h := by
    have hxy : 𝒢.Comp x y := by rw [𝒢.comp_iff_isSome, h]; rfl
    rw [← 𝒢.mul_eq_of_mul?_eq_some h hxy, 𝒢.ran_mul hxy]
  dom_comp x y _ h := by
    have hxy : 𝒢.Comp x y := by rw [𝒢.comp_iff_isSome, h]; rfl
    rw [← 𝒢.mul_eq_of_mul?_eq_some h hxy, 𝒢.dom_mul hxy]
  comp?_assoc := 𝒢.mul?_assoc

@[simp, grind =] lemma toPartialCategory_comp? (g h : G) :
    𝒢.toPartialCategory.comp? g h = 𝒢.mul? g h := rfl

@[simp, grind =] lemma toPartialCategory_comp_iff {g h : G} :
    𝒢.toPartialCategory.Comp g h ↔ 𝒢.Comp g h := Iff.rfl

@[simp, grind =] lemma toPartialCategory_dom (g : G) :
    𝒢.toPartialCategory.dom g = 𝒢.dom g := rfl

@[simp, grind =] lemma toPartialCategory_ran (g : G) :
    𝒢.toPartialCategory.ran g = 𝒢.ran g := rfl

@[simp, grind =] lemma toPartialCategory_isIdentity_iff {e : G} :
    𝒢.toPartialCategory.IsIdentity e ↔ 𝒢.IsIdentity e := by
  rw [PartialCategory.isIdentity_def, toPartialCategory_dom, eq_comm, ← 𝒢.isIdentity_iff_eq_dom]

lemma toPartialCategory_isHom_iff {G₁ : Type u} {G₂ : Type v}
    (𝒢₁ : PartialGroupoid G₁) (𝒢₂ : PartialGroupoid G₂) {φ : G₁ → G₂} :
    𝒢₁.toPartialCategory.IsHom 𝒢₂.toPartialCategory φ ↔ 𝒢₁.IsHom 𝒢₂ φ :=
  ⟨fun ⟨_, _, hm⟩ _ _ h ↦ hm h, fun h ↦ ⟨h.map_dom, h.map_ran, fun _ _ hc ↦ h.map_mul? hc⟩⟩
end PartialGroupoid

namespace PartialCategory
private lemma ofCatGroupoid_mul?_eq_of_eq {C : Type u} [Groupoid.{v} C] {x y y' z : C}
    (h : y' = y) (g : y' ⟶ z) (f : x ⟶ y) :
    (PartialGroupoid.ofCatGroupoid C).mul? ⟨y', z, g⟩ ⟨x, y, f⟩ =
      some ⟨x, z, f ≫ eqToHom h.symm ≫ g⟩ := by subst h; simp

private lemma sigma3_heq {α : Type u} {P : α → α → Type v} {p q : Σ x y : α, P x y} (h : p = q) :
    p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ HEq p.2.2 q.2.2 := by subst h; exact ⟨rfl, rfl, HEq.rfl⟩

private lemma sigma3_ext {α : Type u} {P : α → α → Type v}
    {a₁ a₂ b₁ b₂ : α} {f₁ : P a₁ b₁} {f₂ : P a₂ b₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hf : HEq f₁ f₂) :
    (⟨a₁, b₁, f₁⟩ : Σ x y, P x y) = ⟨a₂, b₂, f₂⟩ := by
  cases ha; cases hb; cases eq_of_heq hf; rfl

/-- Forward embedding: an injective homomorphism from `𝒞` into a `PartialGroupoid` induces a
faithful object-injective functor from `𝒞.toSmallCategory` into `𝒢.toCatGroupoid`. -/
theorem functor_groupoid_of_injective_hom_partialGroupoid {C : Type u} (𝒞 : PartialCategory C)
    {G : Type v} (𝒢 : PartialGroupoid G) {φ : C → G}
    (hinj : Function.Injective φ) (hφ : 𝒞.IsHom 𝒢.toPartialCategory φ) :
    let _ : SmallCategory 𝒞.Identities := 𝒞.toSmallCategory
    let _ : Groupoid.{v} 𝒢.identities := 𝒢.toCatGroupoid
    ∃ F : 𝒞.Identities ⥤ 𝒢.identities, Function.Injective F.obj ∧ F.Faithful := by
  let _ : SmallCategory 𝒞.Identities := 𝒞.toSmallCategory
  let _ : Groupoid.{v} 𝒢.identities := 𝒢.toCatGroupoid
  refine ⟨{
    obj := fun e ↦ ⟨φ e.1, 𝒢.toPartialCategory_isIdentity_iff.mp (hφ.map_isIdentity e.2)⟩
    map := fun f ↦ ⟨φ f.1, (hφ.map_dom f.1).symm.trans (congrArg φ f.2.1),
      (hφ.map_ran f.1).symm.trans (congrArg φ f.2.2)⟩
    map_id := fun _ ↦ rfl
    map_comp := fun f g ↦ Subtype.ext
      (hφ.map_comp (𝒞.comp_iff_dom_eq_ran.mpr (g.2.1.trans f.2.2.symm))).symm },
    fun _ _ h ↦ Subtype.ext (hinj (congrArg Subtype.val h)),
    ⟨fun h ↦ Subtype.ext (hinj (congrArg Subtype.val h))⟩⟩

/-- Reverse embedding: a faithful object-injective functor from `𝒞.toSmallCategory` into a
`Groupoid.{v} G₀` induces an injective homomorphism from `𝒞` into `ofCatGroupoid G₀`. -/
theorem exists_injective_hom_partialGroupoid_of_functor_groupoid {C : Type u}
    (𝒞 : PartialCategory C) {G₀ : Type w} [Groupoid.{v} G₀]
    (F : @Functor 𝒞.Identities 𝒞.toSmallCategory G₀ Groupoid.toCategory)
    (hobj : @Function.Injective _ _ (@Functor.obj _ 𝒞.toSmallCategory _ _ F))
    (hf : @Functor.Faithful _ 𝒞.toSmallCategory _ _ F) :
    ∃ (G : Type max w v) (𝒢 : PartialGroupoid G) (φ : C → G),
      Function.Injective φ ∧ 𝒞.IsHom 𝒢.toPartialCategory φ := by
  let _ : SmallCategory 𝒞.Identities := 𝒞.toSmallCategory
  let arrow : ∀ x : C, 𝒞.domId x ⟶ 𝒞.ranId x := fun x ↦ ⟨x, rfl, rfl⟩
  let φ : C → Σ x y : G₀, x ⟶ y :=
    fun x ↦ ⟨F.obj (𝒞.domId x), F.obj (𝒞.ranId x), F.map (arrow x)⟩
  have hidMap : ∀ {x : C} {e : 𝒞.Identities} (h1 : 𝒞.domId x = e) (h2 : 𝒞.ranId x = e)
      (hx : x = e.1),
      (⟨F.obj (𝒞.domId x), F.obj (𝒞.ranId x), F.map (arrow x)⟩ : Σ a b : G₀, a ⟶ b) =
        ⟨F.obj e, F.obj e, 𝟙 (F.obj e)⟩ := fun {x e} h1 h2 hx ↦ by
    have ha : arrow x = eqToHom h1 ≫ 𝟙 e ≫ eqToHom h2.symm := Subtype.ext (by
      rw [toSmallCategory_comp_eqToHom_left, Category.id_comp, toSmallCategory_eqToHom_val]
      exact hx)
    refine sigma3_ext (congrArg F.obj h1) (congrArg F.obj h2) ((conj_eqToHom_iff_heq _ _
      (congrArg F.obj h1) (congrArg F.obj h2)).mp ?_)
    rw [ha, F.map_comp, F.map_comp, F.map_id, eqToHom_map, eqToHom_map]
  refine ⟨_, PartialGroupoid.ofCatGroupoid G₀, φ, fun x y hxy ↦ ?_,
    ⟨fun x ↦ ?_, fun x ↦ ?_, fun x y hxy ↦ ?_⟩⟩
  · obtain ⟨ha, hb, hheq⟩ := sigma3_heq hxy
    have h1 := hobj ha; have h2 := hobj hb
    have hmap := (conj_eqToHom_iff_heq _ _ (congrArg F.obj h1) (congrArg F.obj h2)).mpr hheq
    have hm : arrow x = eqToHom h1 ≫ arrow y ≫ eqToHom h2.symm :=
      hf.map_injective (by simpa [Functor.map_comp, eqToHom_map] using hmap)
    have hval := congrArg Subtype.val hm
    rw [toSmallCategory_comp_eqToHom_left, toSmallCategory_comp_eqToHom_right] at hval; exact hval
  · simpa [φ] using
      hidMap (e := 𝒞.domId x) (Subtype.ext (𝒞.dom_dom x)) (Subtype.ext (𝒞.ran_dom x)) rfl
  · simpa [φ] using
      hidMap (e := 𝒞.ranId x) (Subtype.ext (𝒞.dom_ran x)) (Subtype.ext (𝒞.ran_ran x)) rfl
  · have hd : 𝒞.domId x = 𝒞.ranId y := Subtype.ext (𝒞.comp_iff_dom_eq_ran.mp hxy)
    have hd_c : 𝒞.domId (𝒞.comp x y hxy) = 𝒞.domId y := Subtype.ext (𝒞.dom_comp_val hxy)
    have hr_c : 𝒞.ranId (𝒞.comp x y hxy) = 𝒞.ranId x := Subtype.ext (𝒞.ran_comp_val hxy)
    rw [𝒞.comp?_eq_some hxy, Option.map_some, PartialGroupoid.toPartialCategory_comp?,
      ofCatGroupoid_mul?_eq_of_eq (congrArg F.obj hd)]
    refine congrArg some (sigma3_ext (congrArg F.obj hd_c).symm (congrArg F.obj hr_c).symm ?_)
    have hm : F.map (arrow (𝒞.comp x y hxy)) =
        eqToHom (congrArg F.obj hd_c) ≫ (F.map (arrow y) ≫ eqToHom (congrArg F.obj hd).symm ≫
          F.map (arrow x)) ≫ eqToHom (congrArg F.obj hr_c).symm := by
      change F.map ⟨𝒞.comp x y hxy, rfl, rfl⟩ = _
      rw [toSmallCategory_arrow_comp 𝒞 hxy, F.map_comp, F.map_comp, F.map_comp, F.map_comp,
        eqToHom_map, eqToHom_map, eqToHom_map, Category.assoc, Category.assoc]
    exact ((conj_eqToHom_iff_heq _ _ (congrArg F.obj hd_c) (congrArg F.obj hr_c)).mp hm).symm

/-- A `PartialCategory C` embeds via an injective homomorphism into some `PartialGroupoid G`
(`G : Type u`) iff `𝒞.toSmallCategory` admits an object-injective faithful functor into some
small groupoid `G₀ : Type u`. -/
theorem exists_injective_hom_partialGroupoid_iff_functor_groupoid {C : Type u}
    (𝒞 : PartialCategory C) :
    (∃ (G : Type u) (𝒢 : PartialGroupoid G) (φ : C → G),
      Function.Injective φ ∧ 𝒞.IsHom 𝒢.toPartialCategory φ) ↔
    (∃ (G₀ : Type u) (_ : Groupoid.{u} G₀)
      (F : @Functor 𝒞.Identities 𝒞.toSmallCategory G₀ Groupoid.toCategory),
      @Function.Injective _ _ (@Functor.obj _ 𝒞.toSmallCategory _ _ F) ∧
        @Functor.Faithful _ 𝒞.toSmallCategory _ _ F) :=
  ⟨fun ⟨_, 𝒢, _, hinj, hφ⟩ ↦
    ⟨𝒢.identities, 𝒢.toCatGroupoid,
      𝒞.functor_groupoid_of_injective_hom_partialGroupoid 𝒢 hinj hφ⟩,
   fun ⟨_, _, F, hobj, hf⟩ ↦
    𝒞.exists_injective_hom_partialGroupoid_of_functor_groupoid F hobj hf⟩

/-! ### Canonical Constructors -/

/-- The empty partial category on `Empty`. -/
def empty : PartialCategory Empty :=
  ⟨fun _ _ ↦ none, Empty.elim, Empty.elim, (·.elim), (·.elim), (·.elim), (·.elim), (·.elim),
    (·.elim), (·.elim), fun x _ _ ↦ x.elim⟩

@[simp, grind =] lemma empty_comp? (x y : Empty) : empty.comp? x y = none := rfl

section OfMonoid
variable (M : Type u) [Monoid M]
/-- Any monoid `M` defines a single-identity total `PartialCategory` with
`comp? x y = some (x * y)` and `dom _ = ran _ = 1`. -/
def ofMonoid : PartialCategory M :=
  ⟨fun x y ↦ some (x * y), fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ by simp, fun _ ↦ by simp,
   fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ by simp, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl,
   fun _ _ _ ↦ by simp [_root_.mul_assoc]⟩
variable {M}
@[simp, grind =] lemma ofMonoid_comp? (x y : M) : (ofMonoid M).comp? x y = some (x * y) := rfl

lemma ofMonoid_comp_iff (x y : M) : (ofMonoid M).Comp x y := rfl

@[simp, grind =] lemma ofMonoid_comp (x y : M) :
    (ofMonoid M).comp x y (ofMonoid_comp_iff x y) = x * y := rfl

@[simp, grind =] lemma ofMonoid_dom (x : M) : (ofMonoid M).dom x = 1 := rfl

@[simp, grind =] lemma ofMonoid_ran (x : M) : (ofMonoid M).ran x = 1 := rfl

@[simp, grind =] lemma ofMonoid_isIdentity_iff {e : M} : (ofMonoid M).IsIdentity e ↔ e = 1 :=
  ⟨fun h ↦ h.symm, fun h ↦ h ▸ rfl⟩
end OfMonoid

section Pair
/-- Pair partial category on `X × X` with `(x, y)(y, z) = (x, z)`, `dom (x, y) = (y, y)`, and
`ran (x, y) = (x, x)`. -/
noncomputable def pair (X : Type u) : PartialCategory (X × X) where
  comp? p q := by classical exact if p.2 = q.1 then some (p.1, q.2) else none
  dom p := (p.2, p.2); ran p := (p.1, p.1)
  comp?_ran_self _ := by classical simp
  comp?_self_dom _ := by classical simp
  dom_ran _ := rfl; ran_dom _ := rfl
  comp?_isSome_iff p q := by classical simp [Prod.ext_iff]
  ran_comp p q z h := by
    classical by_cases hpq : p.2 = q.1
    · simp only [hpq, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
    · simp [hpq] at h
  dom_comp p q z h := by
    classical by_cases hpq : p.2 = q.1
    · simp only [hpq, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
    · simp [hpq] at h
  comp?_assoc p q r := by
    classical by_cases h1 : p.2 = q.1 <;> by_cases h2 : q.2 = r.1 <;> simp [h1, h2]
variable {X : Type u}
lemma pair_comp?_of_eq {p q : X × X} (h : p.2 = q.1) : (pair X).comp? p q = some (p.1, q.2) := by
  classical simp [pair, h]

lemma pair_comp?_of_ne {p q : X × X} (h : p.2 ≠ q.1) : (pair X).comp? p q = none := by
  classical simp [pair, h]

lemma pair_comp? [DecidableEq X] (p q : X × X) :
    (pair X).comp? p q = if p.2 = q.1 then some (p.1, q.2) else none := by
  by_cases h : p.2 = q.1 <;> simp [h, pair_comp?_of_eq, pair_comp?_of_ne]

@[simp, grind =] lemma pair_comp?_eq (x y z : X) : (pair X).comp? (x, y) (y, z) = some (x, z) :=
  pair_comp?_of_eq rfl

@[simp, grind =] lemma pair_comp_iff {p q : X × X} : (pair X).Comp p q ↔ p.2 = q.1 := by
  classical simp [Comp, pair]

@[simp, grind =] lemma pair_dom (p : X × X) : (pair X).dom p = (p.2, p.2) := rfl

@[simp, grind =] lemma pair_ran (p : X × X) : (pair X).ran p = (p.1, p.1) := rfl

@[simp, grind =] lemma pair_isIdentity_iff {p : X × X} : (pair X).IsIdentity p ↔ p.1 = p.2 := by
  rcases p with ⟨a, b⟩; simp [isIdentity_def, eq_comm]

/-- Canonical strong anchor homomorphism `x ↦ (r(x), d(x))` from `𝒞` into `pair 𝒞.Identities`. -/
def anchor {C : Type u} (𝒞 : PartialCategory C) : 𝒞.StrongHom (pair 𝒞.Identities) :=
  ⟨fun x ↦ (𝒞.ranId x, 𝒞.domId x),
   ⟨⟨fun _ ↦ by simp [Subtype.ext_iff], fun _ ↦ by simp [Subtype.ext_iff], fun x y hxy ↦ by
      rw [𝒞.comp?_eq_some hxy, Option.map_some,
        pair_comp?_of_eq (Subtype.ext (𝒞.comp_iff_dom_eq_ran.mp hxy))]
      exact congrArg some (Prod.ext (Subtype.ext (𝒞.ran_comp_val hxy).symm)
        (Subtype.ext (𝒞.dom_comp_val hxy).symm))⟩,
    fun _ _ hc ↦ 𝒞.comp_iff_dom_eq_ran.mpr (congrArg Subtype.val (pair_comp_iff.mp hc))⟩⟩

@[simp, grind =] lemma anchor_apply {C : Type u} (𝒞 : PartialCategory C) (x : C) :
    𝒞.anchor x = (𝒞.ranId x, 𝒞.domId x) := rfl
end Pair

section Discrete
/-- Discrete partial category on `X`, where only pairs `(x, x)` compose to `x`. -/
noncomputable def discrete (X : Type u) : PartialCategory X where
  comp? x y := by classical exact if x = y then some x else none
  dom := id; ran := id
  comp?_ran_self _ := by classical simp
  comp?_self_dom _ := by classical simp
  dom_ran _ := rfl; ran_dom _ := rfl
  comp?_isSome_iff _ _ := by classical simp
  ran_comp x y z h := by
    classical by_cases hxy : x = y
    · simp only [hxy, ↓reduceIte, Option.some.injEq] at h; subst hxy; subst h; rfl
    · simp [hxy] at h
  dom_comp x y z h := by
    classical by_cases hxy : x = y
    · simp only [hxy, ↓reduceIte, Option.some.injEq] at h; subst hxy; subst h; rfl
    · simp [hxy] at h
  comp?_assoc x y z := by
    classical by_cases h1 : x = y <;> by_cases h2 : y = z <;> simp_all
variable {X : Type u}
lemma discrete_comp?_of_eq {x y : X} (h : x = y) : (discrete X).comp? x y = some x := by
  classical simp [discrete, h]

lemma discrete_comp?_of_ne {x y : X} (h : x ≠ y) : (discrete X).comp? x y = none := by
  classical simp [discrete, h]

lemma discrete_comp? [DecidableEq X] (x y : X) :
    (discrete X).comp? x y = if x = y then some x else none := by
  by_cases h : x = y <;> simp [h, discrete_comp?_of_eq, discrete_comp?_of_ne]

@[simp, grind =] lemma discrete_comp?_self (x : X) : (discrete X).comp? x x = some x :=
  discrete_comp?_of_eq rfl

@[simp, grind =] lemma discrete_comp_iff {x y : X} : (discrete X).Comp x y ↔ x = y := by
  classical simp [Comp, discrete]

@[simp, grind =] lemma discrete_dom (x : X) : (discrete X).dom x = x := rfl

@[simp, grind =] lemma discrete_ran (x : X) : (discrete X).ran x = x := rfl

/-- Every element of `discrete X` is an identity. -/
lemma discrete_isIdentity (x : X) : (discrete X).IsIdentity x := rfl
end Discrete

section OfPreorder
variable (α : Type u) [Preorder α]
/-- Partial category of a preorder `α` on `{p : α × α // p.1 ≤ p.2}` with `dom p = (p.1, p.1)`,
`ran p = (p.2, p.2)`, and `(y, z)(x, y) = (x, z)`. -/
noncomputable def ofPreorder : PartialCategory {p : α × α // p.1 ≤ p.2} where
  comp? p q := by
    classical exact if h : q.1.2 = p.1.1 then some ⟨(q.1.1, p.1.2), q.2.trans (h ▸ p.2)⟩ else none
  dom p := ⟨(p.1.1, p.1.1), le_rfl⟩; ran p := ⟨(p.1.2, p.1.2), le_rfl⟩
  comp?_ran_self p := by classical simp
  comp?_self_dom p := by classical simp
  dom_ran _ := rfl; ran_dom _ := rfl
  comp?_isSome_iff p q := by
    classical by_cases h : q.1.2 = p.1.1
    · simp [h]
    · simp only [h, ↓reduceDIte, Option.isSome_none, Bool.false_eq_true, Subtype.ext_iff,
        Prod.mk.injEq, and_self, false_iff]; exact Ne.symm h
  ran_comp p q z h := by
    classical by_cases hqp : q.1.2 = p.1.1
    · simp only [hqp, ↓reduceDIte, Option.some.injEq] at h; subst h; rfl
    · simp [hqp] at h
  dom_comp p q z h := by
    classical by_cases hqp : q.1.2 = p.1.1
    · simp only [hqp, ↓reduceDIte, Option.some.injEq] at h; subst h; rfl
    · simp [hqp] at h
  comp?_assoc p q r := by
    classical by_cases h1 : q.1.2 = p.1.1 <;> by_cases h2 : r.1.2 = q.1.1 <;> simp [h1, h2]
variable {α}
lemma ofPreorder_comp?_of_eq {p q : {p : α × α // p.1 ≤ p.2}} (h : q.1.2 = p.1.1) :
    (ofPreorder α).comp? p q = some ⟨(q.1.1, p.1.2), q.2.trans (h ▸ p.2)⟩ := by
  classical simp [ofPreorder, h]

lemma ofPreorder_comp?_of_ne {p q : {p : α × α // p.1 ≤ p.2}} (h : q.1.2 ≠ p.1.1) :
    (ofPreorder α).comp? p q = none := by
  classical simp [ofPreorder, h]

@[simp, grind =] lemma ofPreorder_comp?_eq {x y z : α} (hxy : x ≤ y) (hyz : y ≤ z) :
    (ofPreorder α).comp? ⟨(y, z), hyz⟩ ⟨(x, y), hxy⟩ = some ⟨(x, z), hxy.trans hyz⟩ :=
  ofPreorder_comp?_of_eq rfl

@[simp, grind =] lemma ofPreorder_comp_iff {p q : {p : α × α // p.1 ≤ p.2}} :
    (ofPreorder α).Comp p q ↔ q.1.2 = p.1.1 := by classical simp [Comp, ofPreorder]

@[simp, grind =] lemma ofPreorder_dom (p : {p : α × α // p.1 ≤ p.2}) :
    (ofPreorder α).dom p = ⟨(p.1.1, p.1.1), le_rfl⟩ := rfl

@[simp, grind =] lemma ofPreorder_ran (p : {p : α × α // p.1 ≤ p.2}) :
    (ofPreorder α).ran p = ⟨(p.1.2, p.1.2), le_rfl⟩ := rfl

@[simp, grind =] lemma ofPreorder_isIdentity_iff {p : {p : α × α // p.1 ≤ p.2}} :
    (ofPreorder α).IsIdentity p ↔ p.1.1 = p.1.2 := by
  rcases p with ⟨⟨a, b⟩, _⟩; simp [isIdentity_def, Subtype.ext_iff, eq_comm]
end OfPreorder

section Prod
variable {C₁ : Type u} {C₂ : Type v} (𝒞₁ : PartialCategory C₁) (𝒞₂ : PartialCategory C₂)
/-- Direct product of two partial categories. -/
def prod : PartialCategory (C₁ × C₂) where
  comp? p q := match 𝒞₁.comp? p.1 q.1, 𝒞₂.comp? p.2 q.2 with
    | some a, some b => some (a, b) | _, _ => none
  dom p := (𝒞₁.dom p.1, 𝒞₂.dom p.2); ran p := (𝒞₁.ran p.1, 𝒞₂.ran p.2)
  comp?_ran_self p := by simp
  comp?_self_dom p := by simp
  dom_ran p := by simp
  ran_dom p := by simp
  comp?_isSome_iff p q := by
    simp only [Prod.ext_iff, ← 𝒞₁.comp?_isSome_iff, ← 𝒞₂.comp?_isSome_iff]
    cases 𝒞₁.comp? p.1 q.1 <;> cases 𝒞₂.comp? p.2 q.2 <;> simp
  ran_comp p q z h := by
    cases h1 : 𝒞₁.comp? p.1 q.1 <;> cases h2 : 𝒞₂.comp? p.2 q.2 <;> rw [h1, h2] at h <;> dsimp at h
    all_goals first | contradiction | (cases h; exact Prod.ext (𝒞₁.ran_comp h1) (𝒞₂.ran_comp h2))
  dom_comp p q z h := by
    cases h1 : 𝒞₁.comp? p.1 q.1 <;> cases h2 : 𝒞₂.comp? p.2 q.2 <;> rw [h1, h2] at h <;> dsimp at h
    all_goals first | contradiction | (cases h; exact Prod.ext (𝒞₁.dom_comp h1) (𝒞₂.dom_comp h2))
  comp?_assoc p q r := by
    have h1 := 𝒞₁.comp?_assoc p.1 q.1 r.1; have h2 := 𝒞₂.comp?_assoc p.2 q.2 r.2
    cases hqr1 : 𝒞₁.comp? q.1 r.1 <;> cases hqr2 : 𝒞₂.comp? q.2 r.2 <;>
      cases hpq1 : 𝒞₁.comp? p.1 q.1 <;> cases hpq2 : 𝒞₂.comp? p.2 q.2 <;> simp_all
    all_goals simp [← h1, ← h2]

lemma prod_comp? (p q : C₁ × C₂) : (prod 𝒞₁ 𝒞₂).comp? p q =
    match 𝒞₁.comp? p.1 q.1, 𝒞₂.comp? p.2 q.2 with
    | some a, some b => some (a, b) | _, _ => none := rfl

@[simp, grind =] lemma prod_comp_iff {p q : C₁ × C₂} :
    (prod 𝒞₁ 𝒞₂).Comp p q ↔ 𝒞₁.Comp p.1 q.1 ∧ 𝒞₂.Comp p.2 q.2 := by
  simp only [Comp, prod_comp?]; cases 𝒞₁.comp? p.1 q.1 <;> cases 𝒞₂.comp? p.2 q.2 <;> simp

@[simp, grind =] lemma prod_dom (p : C₁ × C₂) :
    (prod 𝒞₁ 𝒞₂).dom p = (𝒞₁.dom p.1, 𝒞₂.dom p.2) := rfl

@[simp, grind =] lemma prod_ran (p : C₁ × C₂) :
    (prod 𝒞₁ 𝒞₂).ran p = (𝒞₁.ran p.1, 𝒞₂.ran p.2) := rfl

@[simp, grind =] lemma prod_isIdentity_iff {p : C₁ × C₂} :
    (prod 𝒞₁ 𝒞₂).IsIdentity p ↔ 𝒞₁.IsIdentity p.1 ∧ 𝒞₂.IsIdentity p.2 := by
  simp [isIdentity_def, Prod.ext_iff]
end Prod

section Sigma
variable {ι : Type v} {C : ι → Type u} (𝒞 : ∀ i, PartialCategory (C i))
/-- Disjoint union (coproduct) of an indexed family of partial categories. -/
noncomputable def sigma : PartialCategory (Σ i, C i) where
  comp? p q := by
    classical exact if h : q.1 = p.1 then ((𝒞 p.1).comp? p.2 (h ▸ q.2)).map (.mk p.1) else none
  dom p := ⟨p.1, (𝒞 p.1).dom p.2⟩; ran p := ⟨p.1, (𝒞 p.1).ran p.2⟩
  comp?_ran_self _ := by classical simp
  comp?_self_dom _ := by classical simp
  dom_ran _ := by simp
  ran_dom _ := by simp
  comp?_isSome_iff p q := by
    classical rcases p with ⟨i, x⟩; rcases q with ⟨j, y⟩
    by_cases hij : j = i
    · subst hij; simp [Sigma.ext_iff, (𝒞 j).comp?_isSome_iff]
    · simp [hij, Sigma.ext_iff, Ne.symm hij]
  ran_comp p q z h := by
    classical rcases p with ⟨i, x⟩; rcases q with ⟨j, y⟩
    by_cases hij : j = i
    · subst hij; simp only [↓reduceDIte, Option.map_eq_some_iff] at h
      obtain ⟨w, hw, rfl⟩ := h; simp [(𝒞 j).ran_comp hw]
    · simp [hij] at h
  dom_comp p q z h := by
    classical rcases p with ⟨i, x⟩; rcases q with ⟨j, y⟩
    by_cases hij : j = i
    · subst hij; simp only [↓reduceDIte, Option.map_eq_some_iff] at h
      obtain ⟨w, hw, rfl⟩ := h; simp [(𝒞 j).dom_comp hw]
    · simp [hij] at h
  comp?_assoc p q r := by
    classical rcases p with ⟨i, x⟩; rcases q with ⟨j, y⟩; rcases r with ⟨k, z⟩
    by_cases hij : j = i <;> by_cases hjk : k = j
    · subst hij; subst hjk; have ha := (𝒞 k).comp?_assoc x y z
      simp only [↓reduceDIte, Option.bind_map]
      cases h2 : (𝒞 k).comp? y z <;> cases h1 : (𝒞 k).comp? x y
      · simp
      · simp only [h2, Option.bind_none] at ha; rw [h1, Option.bind_some] at ha; simp [← ha]
      · simp only [h1, Option.bind_none] at ha; rw [h2, Option.bind_some] at ha; simp [ha]
      · simp only [h1, h2, Option.bind_some, Function.comp_apply, ↓reduceDIte] at ha ⊢
        exact congrArg (Option.map (Sigma.mk k)) ha
    · subst hij; simp only [↓reduceDIte, hjk, Option.bind_none]
      cases (𝒞 j).comp? x y <;> simp [hjk]
    · simp only [hij, ↓reduceDIte, Option.bind_map, hjk, Option.bind_none]
      cases (𝒞 j).comp? y (hjk ▸ z) <;> simp [hij]
    · simp [hij, hjk]

@[simp, grind =] lemma sigma_comp?_same (i : ι) (x y : C i) :
    (sigma 𝒞).comp? ⟨i, x⟩ ⟨i, y⟩ = ((𝒞 i).comp? x y).map (Sigma.mk i) := by
  classical simp [sigma]

lemma sigma_comp?_ne {i j : ι} (hne : j ≠ i) (x : C i) (y : C j) :
    (sigma 𝒞).comp? ⟨i, x⟩ ⟨j, y⟩ = none := by classical simp [sigma, hne]

lemma sigma_comp_iff {p q : Σ i, C i} :
    (sigma 𝒞).Comp p q ↔ ∃ h : q.1 = p.1, (𝒞 p.1).Comp p.2 (h ▸ q.2) := by
  rcases p with ⟨i, x⟩; rcases q with ⟨j, y⟩
  by_cases hij : j = i; · subst hij; simp [Comp]
  · simp [Comp, sigma_comp?_ne 𝒞 hij, hij]

@[simp, grind =] lemma sigma_dom (p : Σ i, C i) :
    (sigma 𝒞).dom p = ⟨p.1, (𝒞 p.1).dom p.2⟩ := rfl

@[simp, grind =] lemma sigma_ran (p : Σ i, C i) :
    (sigma 𝒞).ran p = ⟨p.1, (𝒞 p.1).ran p.2⟩ := rfl

@[simp, grind =] lemma sigma_isIdentity_iff {p : Σ i, C i} :
    (sigma 𝒞).IsIdentity p ↔ (𝒞 p.1).IsIdentity p.2 := by
  rcases p with ⟨i, x⟩; simp [isIdentity_def, Sigma.ext_iff]
end Sigma

/-- Two-element monoid partial category `(Bool, &&, true)`. -/
def boolAnd : PartialCategory Bool :=
  ⟨fun a b ↦ some (a && b), fun _ ↦ true, fun _ ↦ true, fun _ ↦ by simp, fun _ ↦ by simp,
   fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ by simp, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl,
   fun _ _ _ ↦ by simp [Bool.and_assoc]⟩

@[simp, grind =] lemma boolAnd_comp? (a b : Bool) : boolAnd.comp? a b = some (a && b) := rfl

lemma boolAnd_comp_iff (a b : Bool) : boolAnd.Comp a b := rfl

@[simp, grind =] lemma boolAnd_comp (a b : Bool) :
    boolAnd.comp a b (boolAnd_comp_iff a b) = (a && b) := rfl

/-! ### Concrete `[Nontrivial]` Witnesses -/

/-- `Bool × Bool` is nontrivial (4 elements), witnessing `pair Bool`. -/
theorem nontrivial_bool_pair : Nontrivial (Bool × Bool) := inferInstance

/-- Positive identity witness on `pair Bool`: `(false, false)` is an identity. -/
theorem isIdentity_pair_bool_false : (pair Bool).IsIdentity (false, false) := by simp

/-- Negative identity witness on `pair Bool`: `(false, true)` is not an identity. -/
theorem not_isIdentity_pair_bool_false_true : ¬ (pair Bool).IsIdentity (false, true) := by simp

/-- `pair Bool` is strictly partial: `(false, true)` and `(false, false)` are not composable. -/
theorem not_comp_pair_bool : ¬ (pair Bool).Comp (false, true) (false, false) := by
  rw [pair_comp_iff]; decide

/-- `{p : Bool × Bool // p.1 ≤ p.2}` is nontrivial (3 elements), witnessing `ofPreorder Bool`. -/
theorem nontrivial_ofPreorder_bool : Nontrivial {p : Bool × Bool // p.1 ≤ p.2} :=
  ⟨⟨⟨(false, false), le_rfl⟩, ⟨(true, true), le_rfl⟩, by decide⟩⟩

/-- `ofPreorder Bool` is a non-groupoid `PartialCategory`: it is not induced by any
`PartialGroupoid` on `{p : Bool × Bool // p.1 ≤ p.2}`. -/
theorem not_exists_partialGroupoid_toPartialCategory_eq_ofPreorder_bool :
    ¬ ∃ 𝒢 : PartialGroupoid {p : Bool × Bool // p.1 ≤ p.2},
      𝒢.toPartialCategory = ofPreorder Bool := by
  rintro ⟨𝒢, h𝒢⟩
  let x : {p : Bool × Bool // p.1 ≤ p.2} := ⟨(false, true), by decide⟩
  have hdom : (ofPreorder Bool).dom (𝒢.inv x) = (ofPreorder Bool).ran x := by
    rw [← h𝒢]; exact 𝒢.dom_inv x
  have hran : (ofPreorder Bool).ran (𝒢.inv x) = (ofPreorder Bool).dom x := by
    rw [← h𝒢]; exact 𝒢.ran_inv x
  simp only [ofPreorder_dom, ofPreorder_ran, Subtype.ext_iff, Prod.mk.injEq] at hdom hran
  have hle : (𝒢.inv x).1.1 ≤ (𝒢.inv x).1.2 := (𝒢.inv x).2
  rw [hdom.1, hran.1] at hle; exact absurd hle (by decide)

/-- Although `ofPreorder Bool` is not a partial groupoid, it embeds via an injective
homomorphism into `PartialGroupoid.pair Bool`. -/
theorem exists_injective_hom_ofPreorder_bool_pair :
    ∃ φ : {p : Bool × Bool // p.1 ≤ p.2} → Bool × Bool,
      Function.Injective φ ∧
        (ofPreorder Bool).IsHom (PartialGroupoid.pair Bool).toPartialCategory φ := by
  refine ⟨Subtype.val, Subtype.val_injective, ⟨fun x ↦ ?_, fun x ↦ ?_, fun p q hpq ↦ ?_⟩⟩
  · change (x.1.1, x.1.1) = (PartialGroupoid.pair Bool).dom x.1; simp
  · change (x.1.2, x.1.2) = (PartialGroupoid.pair Bool).ran x.1; simp
  · have h : q.1.2 = p.1.1 := ofPreorder_comp_iff.mp hpq
    rw [ofPreorder_comp?_of_eq h, Option.map_some, PartialGroupoid.toPartialCategory_comp?,
      PartialGroupoid.pair_mul?_of_eq h.symm]

/-- Any `PartialCategory` failing left cancellation admits no injective homomorphism into any
`PartialGroupoid`. -/
theorem not_exists_injective_hom_partialGroupoid_of_not_left_cancel {C : Type u}
    (𝒞 : PartialCategory C) {x y₁ y₂ : C} (h1 : 𝒞.Comp x y₁) (h2 : 𝒞.Comp x y₂)
    (heq : 𝒞.comp x y₁ h1 = 𝒞.comp x y₂ h2) (hne : y₁ ≠ y₂) :
    ¬ ∃ (G : Type v) (𝒢 : PartialGroupoid G) (φ : C → G),
      Function.Injective φ ∧ 𝒞.IsHom 𝒢.toPartialCategory φ := by
  rintro ⟨_, 𝒢, φ, hinj, hφ⟩
  have hm1 : 𝒢.mul (φ x) (φ y₁) (hφ.comp_map h1) = φ (𝒞.comp x y₁ h1) := hφ.map_comp h1
  have hm2 : 𝒢.mul (φ x) (φ y₂) (hφ.comp_map h2) = φ (𝒞.comp x y₂ h2) := hφ.map_comp h2
  have hcancel : 𝒢.mul (φ x) (φ y₁) (hφ.comp_map h1) = 𝒢.mul (φ x) (φ y₂) (hφ.comp_map h2) := by
    rw [hm1, hm2, heq]
  exact hne (hinj (𝒢.mul_left_cancel _ _ hcancel))

/-- `Bool` is nontrivial (2 elements), witnessing `boolAnd`. -/
theorem nontrivial_bool : Nontrivial Bool := inferInstance

/-- The finite non-cancellative partial category `boolAnd` admits no injective homomorphism into
any `PartialGroupoid`. -/
theorem not_exists_injective_hom_partialGroupoid_boolAnd :
    ¬ ∃ (G : Type v) (𝒢 : PartialGroupoid G) (φ : Bool → G),
      Function.Injective φ ∧ boolAnd.IsHom 𝒢.toPartialCategory φ :=
  not_exists_injective_hom_partialGroupoid_of_not_left_cancel boolAnd
    (boolAnd_comp_iff false false) (boolAnd_comp_iff false true) rfl Bool.false_ne_true

end PartialCategory
end CategoryTheory
