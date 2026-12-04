module

public import PaperLib.CategoryTheory.Groupoid.PartialCategory
public import PaperLib.GroupTheory.Semigroup.PartialTransformation.Basic

/-!
# Algebraic Theory of Constellations

Paper-independent foundations for one-sided categories known as *constellations*
(Gould–Hollings 2009; Gould–Stokes 2017): right and left partial identities, the constellation
axioms `(Q1)–(Q3)` in left-to-right diagram order, projections $D(s)$, categorial constellations
and bridges to `CategoryTheory.PartialCategory`, normal constellations and their standard/natural
(quasi)orders, subconstellations, the partial-transformation constellation $\mathcal{C}_X$ and
regular representation of normal constellations, radiants and full radiants, congruences, and
quotient constellations.

## Main declarations

- `Semigroup.IsRightIdentity`, `Semigroup.IsLeftIdentity`, `Semigroup.Constellation`,
  `Semigroup.Constellation.ofAxioms`, `Semigroup.Constellation.ext`,
  `Semigroup.Constellation.Comp`, `Semigroup.Constellation.mul`,
  `Semigroup.Constellation.projections`, `Semigroup.Constellation.comp_iff_comp_dom`,
  `Semigroup.Constellation.dom_mul`.
- `Semigroup.Constellation.IsCategorial`, `Semigroup.Constellation.ofPartialCategory`,
  `Semigroup.Constellation.toPartialCategoryOfRan`,
  `Semigroup.Constellation.isCategorial_iff_exists_partialCategory`.
- `Semigroup.Constellation.IsNormal`, `Semigroup.Constellation.projLE`,
  `Semigroup.Constellation.naturalLE`, `Semigroup.Constellation.naturalLE_iff_eq_dom_mul`,
  `Semigroup.Constellation.isNormal_iff_antisymm_naturalLE`,
  `Semigroup.Constellation.isNormal_iff_antisymm_projLE`,
  `Semigroup.Constellation.naturalLE_mul_mono`.
- `Semigroup.Subconstellation`, `Semigroup.Constellation.partialTransformation`,
  `Semigroup.Constellation.toPartialTransformation`,
  `Semigroup.Constellation.injective_toPartialTransformation_of_isNormal`.
- `Semigroup.IsRadiant`, `Semigroup.IsFullRadiant`, `Semigroup.Radiant`, `Semigroup.RadiantIso`,
  `Semigroup.Constellation.IsCongruence`, `Semigroup.Constellation.IsStrongCongruence`,
  `Semigroup.Constellation.isFullRadiant_quotient_mk`,
  `Semigroup.Constellation.quotientKerIsoOfFullSurjective`.
-/

@[expose] public section

universe u v w

namespace Semigroup

/-! ### 1. Partial Identities -/

section PartialIdentity
variable {Q : Type u} (mul? : Q → Q → Option Q)

/-- A right identity for a partial binary operation `mul?`: whenever `mul? x e` is defined,
it equals `x`. -/
def IsRightIdentity (e : Q) : Prop :=
  ∀ x : Q, (mul? x e).isSome → mul? x e = some x

lemma isRightIdentity_def (e : Q) :
    IsRightIdentity mul? e ↔ ∀ x : Q, (mul? x e).isSome → mul? x e = some x := Iff.rfl

/-- A left identity for a partial binary operation `mul?`: whenever `mul? e x` is defined,
it equals `x`. -/
def IsLeftIdentity (e : Q) : Prop :=
  ∀ x : Q, (mul? e x).isSome → mul? e x = some x

lemma isLeftIdentity_def (e : Q) :
    IsLeftIdentity mul? e ↔ ∀ x : Q, (mul? e x).isSome → mul? e x = some x := Iff.rfl

lemma isPartialIdentity_iff_isLeft_and_isRight (e : Q) :
    CategoryTheory.IsPartialIdentity mul? e ↔ IsLeftIdentity mul? e ∧ IsRightIdentity mul? e :=
  Iff.rfl

end PartialIdentity

/-! ### 2. Constellation Axioms and Core API -/

/-- A *constellation* on `Q` in left-to-right diagram order: a partial binary operation `mul?`
and a domain projection map `dom : Q → Q` satisfying `(Q1)–(Q3)` of Gould–Hollings (2009) and
Gould–Stokes (2017). -/
structure Constellation (Q : Type u) where
  /-- Partial binary multiplication in left-to-right diagram order. -/
  mul? : Q → Q → Option Q
  /-- Domain projection map $D(x)$. -/
  dom : Q → Q
  /-- Axiom `(Q1)`: if $x \cdot (y \cdot z)$ exists then $(x \cdot y) \cdot z$ exists and equals
  it. -/
  mul?_assoc_left :
    ∀ x y z w : Q, (mul? y z).bind (mul? x ·) = some w → (mul? x y).bind (mul? · z) = some w
  /-- Axiom `(Q2)`: if $x \cdot y$ and $y \cdot z$ exist then $x \cdot (y \cdot z)$ exists. -/
  comp_right_of_comp :
    ∀ x y z : Q, (mul? x y).isSome → (mul? y z).isSome → ((mul? y z).bind (mul? x ·)).isSome
  /-- Every `dom x` is a right identity for `mul?`. -/
  dom_isRightIdentity : ∀ x : Q, IsRightIdentity mul? (dom x)
  /-- Axiom `(Q3)` existence: `mul? (dom x) x = some x`. -/
  mul?_dom_self : ∀ x : Q, mul? (dom x) x = some x
  /-- Axiom `(Q3)` uniqueness: any right identity left-multiplying `x` to `x` equals `dom x`. -/
  dom_unique : ∀ x e : Q, IsRightIdentity mul? e → mul? e x = some x → e = dom x

namespace Constellation

/-- Extensionality for `Constellation Q`: structures with identical `mul?` have identical
`dom` and are equal. -/
@[ext]
theorem ext {Q : Type u} {𝒬₁ 𝒬₂ : Constellation Q} (hmul : 𝒬₁.mul? = 𝒬₂.mul?) :
    𝒬₁ = 𝒬₂ := by
  have hdom : 𝒬₁.dom = 𝒬₂.dom := by
    funext x
    have h1 : IsRightIdentity 𝒬₁.mul? (𝒬₂.dom x) := hmul ▸ 𝒬₂.dom_isRightIdentity x
    have h2 : 𝒬₁.mul? (𝒬₂.dom x) x = some x := hmul ▸ 𝒬₂.mul?_dom_self x
    exact (𝒬₁.dom_unique x (𝒬₂.dom x) h1 h2).symm
  cases 𝒬₁
  cases 𝒬₂
  cases hmul
  cases hdom
  rfl

/-- Construct a `Constellation Q` purely from a partial operation `mul?` satisfying `(Q1)–(Q3)`,
selecting `dom x` via `Exists.choose`. -/
noncomputable def ofAxioms {Q : Type u} (mul? : Q → Q → Option Q)
    (hQ1 : ∀ x y z w : Q, (mul? y z).bind (mul? x ·) = some w →
      (mul? x y).bind (mul? · z) = some w)
    (hQ2 : ∀ x y z : Q, (mul? x y).isSome → (mul? y z).isSome →
      ((mul? y z).bind (mul? x ·)).isSome)
    (hQ3 : ∀ x : Q, ∃! e : Q, IsRightIdentity mul? e ∧ mul? e x = some x) :
    Constellation Q where
  mul? := mul?
  dom x := (hQ3 x).exists.choose
  mul?_assoc_left := hQ1
  comp_right_of_comp := hQ2
  dom_isRightIdentity x := (hQ3 x).exists.choose_spec.1
  mul?_dom_self x := (hQ3 x).exists.choose_spec.2
  dom_unique x e he _ := (hQ3 x).unique ⟨he, by assumption⟩ (hQ3 x).exists.choose_spec

section Basic
variable {Q : Type u} (𝒬 : Constellation Q)

/-- Composability predicate: `𝒬.Comp x y` asserts that `𝒬.mul? x y` is defined. -/
def Comp (x y : Q) : Prop := (𝒬.mul? x y).isSome

lemma comp_def (x y : Q) : 𝒬.Comp x y = ((𝒬.mul? x y).isSome = true) := rfl

@[grind =]
lemma comp_iff_isSome {x y : Q} : 𝒬.Comp x y ↔ (𝒬.mul? x y).isSome := Iff.rfl

lemma comp_iff_exists_mul?_eq_some {x y : Q} :
    𝒬.Comp x y ↔ ∃ z : Q, 𝒬.mul? x y = some z :=
  Option.isSome_iff_exists

/-- Totalized constellation product `x · y` on a composable pair `(x, y)`. -/
def mul (x y : Q) (h : 𝒬.Comp x y) : Q := (𝒬.mul? x y).get h

lemma mul_def (x y : Q) (h : 𝒬.Comp x y) : 𝒬.mul x y h = (𝒬.mul? x y).get h := rfl

lemma mul?_eq_some {x y : Q} (h : 𝒬.Comp x y) :
    𝒬.mul? x y = some (𝒬.mul x y h) :=
  (Option.some_get h).symm

lemma mul?_eq_some_iff {x y z : Q} :
    𝒬.mul? x y = some z ↔ ∃ h : 𝒬.Comp x y, 𝒬.mul x y h = z :=
  ⟨fun hz ↦ ⟨by simp [Comp, hz], by simp [mul, hz]⟩,
    fun ⟨h, hz⟩ ↦ (𝒬.mul?_eq_some h).trans (congrArg some hz)⟩

lemma mul?_eq_none_iff {x y : Q} : 𝒬.mul? x y = none ↔ ¬ 𝒬.Comp x y := by
  simp [Comp]

lemma mul_eq_of_mul?_eq_some {x y z : Q} (hz : 𝒬.mul? x y = some z)
    (h : 𝒬.Comp x y := by simp [Comp, hz]) : 𝒬.mul x y h = z :=
  Option.some.inj ((𝒬.mul?_eq_some h).symm.trans hz)

lemma mul_eq_iff {x y z : Q} (h : 𝒬.Comp x y) :
    𝒬.mul x y h = z ↔ 𝒬.mul? x y = some z :=
  ⟨fun hz ↦ (𝒬.mul?_eq_some h).trans (congrArg some hz),
    fun hz ↦ 𝒬.mul_eq_of_mul?_eq_some hz h⟩

@[simp]
lemma comp_dom_self (x : Q) : 𝒬.Comp (𝒬.dom x) x := by
  simp [Comp, 𝒬.mul?_dom_self x]

@[simp, grind =]
lemma mul_dom_self (x : Q) (h : 𝒬.Comp (𝒬.dom x) x := 𝒬.comp_dom_self x) :
    𝒬.mul (𝒬.dom x) x h = x :=
  𝒬.mul_eq_of_mul?_eq_some (𝒬.mul?_dom_self x) h

/-- The set of *projections* $D(\mathcal{Q}) = \{e \in Q \mid D(e) = e\}$. -/
def projections : Set Q := {e : Q | 𝒬.dom e = e}

lemma projections_def : 𝒬.projections = {e : Q | 𝒬.dom e = e} := rfl

@[simp, grind =]
lemma mem_projections_iff {e : Q} : e ∈ 𝒬.projections ↔ 𝒬.dom e = e := Iff.rfl

/-- Characterization of projections as right identities of `𝒬`. -/
theorem mem_projections_iff_isRightIdentity {e : Q} :
    e ∈ 𝒬.projections ↔ IsRightIdentity 𝒬.mul? e := by
  refine ⟨fun he ↦ he ▸ 𝒬.dom_isRightIdentity e, fun he ↦ ?_⟩
  have hdom : 𝒬.mul? (𝒬.dom e) e = some (𝒬.dom e) :=
    he (𝒬.dom e) (by simp [𝒬.mul?_dom_self e])
  exact Option.some.inj (hdom.symm.trans (𝒬.mul?_dom_self e))

@[simp, grind =]
lemma dom_dom (x : Q) : 𝒬.dom (𝒬.dom x) = 𝒬.dom x :=
  𝒬.mem_projections_iff_isRightIdentity.mpr (𝒬.dom_isRightIdentity x)

lemma dom_mem_projections (x : Q) : 𝒬.dom x ∈ 𝒬.projections := 𝒬.dom_dom x

lemma mem_projections_iff_exists_dom {e : Q} :
    e ∈ 𝒬.projections ↔ ∃ x : Q, e = 𝒬.dom x :=
  ⟨fun he ↦ ⟨e, he.symm⟩, fun ⟨x, hx⟩ ↦ hx ▸ 𝒬.dom_mem_projections x⟩

@[simp, grind =]
lemma mul?_dom_dom (x : Q) : 𝒬.mul? (𝒬.dom x) (𝒬.dom x) = some (𝒬.dom x) := by
  have hd := 𝒬.mul?_dom_self (𝒬.dom x)
  rwa [𝒬.dom_dom x] at hd

lemma mul_right_of_mem_projections {x e : Q} (he : e ∈ 𝒬.projections) (h : 𝒬.Comp x e) :
    𝒬.mul x e h = x :=
  𝒬.mul_eq_of_mul?_eq_some ((𝒬.mem_projections_iff_isRightIdentity.mp he) x h) h

lemma comp_mul_right_of_comp {x y z : Q} (hxy : 𝒬.Comp x y) (hyz : 𝒬.Comp y z) :
    𝒬.Comp x (𝒬.mul y z hyz) := by
  have h := 𝒬.comp_right_of_comp x y z hxy hyz
  rwa [𝒬.mul?_eq_some hyz, Option.bind_some] at h

lemma comp_mul_left_of_comp_right {x y z : Q} (hyz : 𝒬.Comp y z)
    (hx : 𝒬.Comp x (𝒬.mul y z hyz)) :
    𝒬.Comp x y ∧ ∃ hxy : 𝒬.Comp x y, 𝒬.Comp (𝒬.mul x y hxy) z := by
  have hbind : (𝒬.mul? y z).bind (𝒬.mul? x ·) = some (𝒬.mul x (𝒬.mul y z hyz) hx) := by
    rw [𝒬.mul?_eq_some hyz, Option.bind_some, 𝒬.mul?_eq_some hx]
  have hleft := 𝒬.mul?_assoc_left x y z _ hbind
  cases hxy : 𝒬.mul? x y with
  | none => simp [hxy] at hleft
  | some u =>
    have hxy' : 𝒬.Comp x y := by simp [Comp, hxy]
    have hu : 𝒬.mul x y hxy' = u := 𝒬.mul_eq_of_mul?_eq_some hxy hxy'
    simp only [hxy, Option.bind_some] at hleft
    exact ⟨hxy', hxy', by simp [Comp, hu, hleft]⟩

lemma mul_assoc_of_comp_right {x y z : Q} (hyz : 𝒬.Comp y z)
    (hx : 𝒬.Comp x (𝒬.mul y z hyz)) :
    ∃ (hxy : 𝒬.Comp x y) (hxyz : 𝒬.Comp (𝒬.mul x y hxy) z),
      𝒬.mul x (𝒬.mul y z hyz) hx = 𝒬.mul (𝒬.mul x y hxy) z hxyz := by
  obtain ⟨hxy, hxy', hxyz⟩ := 𝒬.comp_mul_left_of_comp_right hyz hx
  refine ⟨hxy', hxyz, Option.some.inj ?_⟩
  have hbind : (𝒬.mul? y z).bind (𝒬.mul? x ·) = some (𝒬.mul x (𝒬.mul y z hyz) hx) := by
    rw [𝒬.mul?_eq_some hyz, Option.bind_some, 𝒬.mul?_eq_some hx]
  have hleft := 𝒬.mul?_assoc_left x y z _ hbind
  rw [𝒬.mul?_eq_some hxy', Option.bind_some, 𝒬.mul?_eq_some hxyz] at hleft
  exact hleft.symm

lemma mul_assoc_of_comp {x y z : Q} (hxy : 𝒬.Comp x y) (hyz : 𝒬.Comp y z) :
    ∃ (h₁ : 𝒬.Comp x (𝒬.mul y z hyz)) (h₂ : 𝒬.Comp (𝒬.mul x y hxy) z),
      𝒬.mul x (𝒬.mul y z hyz) h₁ = 𝒬.mul (𝒬.mul x y hxy) z h₂ := by
  have h₁ := 𝒬.comp_mul_right_of_comp hxy hyz
  obtain ⟨hxy', h₂, heq⟩ := 𝒬.mul_assoc_of_comp_right hyz h₁
  exact ⟨h₁, h₂, heq⟩

/-- Left-composability with domain: $s \cdot t$ is defined iff $s \cdot D(t)$ is defined
(Gould–Hollings 2009 / Gould–Stokes 2017). -/
theorem comp_iff_comp_dom (s t : Q) : 𝒬.Comp s t ↔ 𝒬.Comp s (𝒬.dom t) := by
  refine ⟨fun hst ↦ ?_, fun hsd ↦ ?_⟩
  · have h : 𝒬.Comp s (𝒬.mul (𝒬.dom t) t (𝒬.comp_dom_self t)) := by
      simpa [𝒬.mul_dom_self t] using hst
    exact (𝒬.comp_mul_left_of_comp_right (𝒬.comp_dom_self t) h).1
  · have h := 𝒬.comp_mul_right_of_comp hsd (𝒬.comp_dom_self t)
    simpa [𝒬.mul_dom_self t] using h

lemma mul_right_of_isRightIdentity {x e : Q} (he : IsRightIdentity 𝒬.mul? e)
    (h : 𝒬.Comp x e) : 𝒬.mul x e h = x :=
  𝒬.mul_eq_of_mul?_eq_some (he x h) h

@[simp]
lemma comp_dom_dom (x : Q) : 𝒬.Comp (𝒬.dom x) (𝒬.dom x) := by
  simp [Comp, 𝒬.mul?_dom_dom x]

@[simp, grind =]
lemma dom_mul {s t : Q} (hst : 𝒬.Comp s t) : 𝒬.dom (𝒬.mul s t hst) = 𝒬.dom s := by
  have he : IsRightIdentity 𝒬.mul? (𝒬.dom s) := 𝒬.dom_isRightIdentity s
  have hds : 𝒬.Comp (𝒬.dom s) s := 𝒬.comp_dom_self s
  obtain ⟨h₁, _, heq⟩ := 𝒬.mul_assoc_of_comp hds hst
  have hmul : 𝒬.mul (𝒬.dom s) (𝒬.mul s t hst) h₁ = 𝒬.mul s t hst := by
    simpa [𝒬.mul_dom_self s] using heq
  exact (𝒬.dom_unique (𝒬.mul s t hst) (𝒬.dom s) he ((𝒬.mul_eq_iff h₁).mp hmul)).symm

lemma mul?_dom_mul {s t : Q} (hst : 𝒬.Comp s t) :
    𝒬.mul? (𝒬.dom s) (𝒬.mul s t hst) = some (𝒬.mul s t hst) := by
  have hd := 𝒬.mul?_dom_self (𝒬.mul s t hst)
  rwa [𝒬.dom_mul hst] at hd

lemma dom_mul_of_mem_projections {e s : Q} (he : e ∈ 𝒬.projections) (hes : 𝒬.Comp e s) :
    𝒬.dom (𝒬.mul e s hes) = e := by
  rw [𝒬.dom_mul hes, he]

lemma eq_dom_of_mem_projections_mul_eq {e s : Q} (he : e ∈ 𝒬.projections)
    (hes : 𝒬.Comp e s) (h : 𝒬.mul e s hes = s) : e = 𝒬.dom s :=
  𝒬.dom_unique s e (𝒬.mem_projections_iff_isRightIdentity.mp he) ((𝒬.mul_eq_iff hes).mp h)

lemma existsUnique_dom (x : Q) :
    ∃! e : Q, e ∈ 𝒬.projections ∧ ∃ h : 𝒬.Comp e x, 𝒬.mul e x h = x :=
  ⟨𝒬.dom x, ⟨𝒬.dom_mem_projections x, 𝒬.comp_dom_self x, 𝒬.mul_dom_self x⟩,
    fun _ ⟨he, hex, hmul⟩ ↦ 𝒬.eq_dom_of_mem_projections_mul_eq he hex hmul⟩

end Basic

/-! ### 3. Categorial Constellations and Partial Categories -/

section Categorial
variable {Q : Type u} (𝒬 : Constellation Q)

/-- A constellation is *categorial* when every `s : Q` admits a unique projection `e ∈ D(Q)`
such that `s · e` is defined; equivalently, it is the constellation reduct of a partial category.
-/
def IsCategorial : Prop :=
  ∀ s : Q, ∃! e : Q, e ∈ 𝒬.projections ∧ 𝒬.Comp s e

lemma isCategorial_def :
    𝒬.IsCategorial = (∀ s : Q, ∃! e : Q, e ∈ 𝒬.projections ∧ 𝒬.Comp s e) := rfl

lemma isCategorial_iff :
    𝒬.IsCategorial ↔ ∀ s : Q, ∃! e : Q, e ∈ 𝒬.projections ∧ 𝒬.Comp s e := Iff.rfl

/-- View a `CategoryTheory.PartialCategory C` as a `Constellation C` with `mul? x y := comp? y x`
(left-to-right diagram order) and `dom := 𝒞.dom`. -/
def ofPartialCategory {C : Type u} (𝒞 : CategoryTheory.PartialCategory C) :
    Constellation C where
  mul? x y := 𝒞.comp? y x
  dom := 𝒞.dom
  mul?_assoc_left _ _ _ _ h := (𝒞.comp?_assoc _ _ _).trans h
  comp_right_of_comp x y z hxy hyz := by
    have hs : ((𝒞.comp? y x).bind (𝒞.comp? z ·)).isSome := (𝒞.comp_assoc_iff z y x).mpr ⟨hyz, hxy⟩
    rwa [𝒞.comp?_assoc z y x] at hs
  dom_isRightIdentity x y hyx := by
    have he : 𝒞.IsIdentity (𝒞.dom x) := 𝒞.isIdentity_dom x
    have hc : 𝒞.Comp (𝒞.dom x) y := hyx
    change 𝒞.comp? (𝒞.dom x) y = some y
    rw [𝒞.comp?_eq_some hc, 𝒞.comp_left_of_isIdentity he hc]
  mul?_dom_self x := 𝒞.comp?_self_dom x
  dom_unique x e he hxe := by
    have hi : 𝒞.IsIdentity e := by
      have h1 : 𝒞.Comp e (𝒞.dom e) := 𝒞.comp_dom e
      exact Option.some.inj ((he (𝒞.dom e) h1).symm.trans (𝒞.comp?_self_dom e))
    exact 𝒞.dom_unique hi (𝒞.comp_iff_isSome.mpr (by simp [hxe]))

@[simp, grind =]
lemma ofPartialCategory_mul? {C : Type u} (𝒞 : CategoryTheory.PartialCategory C) (x y : C) :
    (ofPartialCategory 𝒞).mul? x y = 𝒞.comp? y x := rfl

@[simp, grind =]
lemma ofPartialCategory_dom {C : Type u} (𝒞 : CategoryTheory.PartialCategory C) (x : C) :
    (ofPartialCategory 𝒞).dom x = 𝒞.dom x := rfl

@[simp, grind =]
lemma ofPartialCategory_comp_iff {C : Type u} (𝒞 : CategoryTheory.PartialCategory C) {x y : C} :
    (ofPartialCategory 𝒞).Comp x y ↔ 𝒞.Comp y x := Iff.rfl

lemma ofPartialCategory_projections {C : Type u} (𝒞 : CategoryTheory.PartialCategory C) :
    (ofPartialCategory 𝒞).projections = 𝒞.identities := rfl

/-- Every partial category defines a categorial constellation via `ofPartialCategory`. -/
theorem isCategorial_ofPartialCategory {C : Type u} (𝒞 : CategoryTheory.PartialCategory C) :
    (ofPartialCategory 𝒞).IsCategorial := fun s ↦
  ⟨𝒞.ran s, ⟨𝒞.isIdentity_ran s, 𝒞.comp_ran s⟩, fun _ ⟨he, hse⟩ ↦ 𝒞.ran_unique he hse⟩

/-- Construct a `CategoryTheory.PartialCategory` from a constellation `𝒬` equipped with a
range operation `ran : Q → Q` such that `(𝒬.mul?, 𝒬.dom, ran)` satisfies the category laws. -/
def toPartialCategoryOfRan (ran : Q → Q)
    (hran_proj : ∀ x : Q, ran x ∈ 𝒬.projections)
    (hmul_ran : ∀ x : Q, 𝒬.mul? x (ran x) = some x)
    (hcomp_iff : ∀ x y : Q, 𝒬.Comp x y ↔ ran x = 𝒬.dom y)
    (hran_mul : ∀ ⦃x y : Q⦄ (hxy : 𝒬.Comp x y), ran (𝒬.mul x y hxy) = ran y)
    (hassoc_right : ∀ x y z : Q,
      (𝒬.mul? x y).bind (𝒬.mul? · z) = (𝒬.mul? y z).bind (𝒬.mul? x ·)) :
    CategoryTheory.PartialCategory Q where
  comp? x y := 𝒬.mul? y x
  dom := 𝒬.dom
  ran := ran
  comp?_ran_self x := hmul_ran x
  comp?_self_dom x := 𝒬.mul?_dom_self x
  dom_ran x := hran_proj x
  ran_dom x := by
    have hcomp : 𝒬.Comp (𝒬.dom x) x := 𝒬.comp_dom_self x
    have h := (hcomp_iff (𝒬.dom x) x).mp hcomp
    have hdd : 𝒬.Comp (𝒬.dom x) (𝒬.dom x) := 𝒬.comp_dom_dom x
    have hrd := (hcomp_iff (𝒬.dom x) (𝒬.dom x)).mp hdd
    rwa [𝒬.dom_dom x] at hrd
  comp?_isSome_iff x y := (hcomp_iff y x).trans eq_comm
  ran_comp x y z h := by
    have hyx : 𝒬.Comp y x := by simp [Comp, h]
    rw [← 𝒬.mul_eq_of_mul?_eq_some h hyx]
    exact hran_mul hyx
  dom_comp x y z h := by
    have hyx : 𝒬.Comp y x := by simp [Comp, h]
    rw [← 𝒬.mul_eq_of_mul?_eq_some h hyx]
    exact 𝒬.dom_mul hyx
  comp?_assoc x y z := by
    change (𝒬.mul? z y).bind (𝒬.mul? · x) = (𝒬.mul? y x).bind (𝒬.mul? z ·)
    exact hassoc_right z y x

/-- Equivalence characterization of `IsCategorial`: `𝒬` is categorial iff it is the
constellation reduct of a `CategoryTheory.PartialCategory`. -/
theorem isCategorial_iff_exists_partialCategory :
    𝒬.IsCategorial ↔
      ∃ 𝒞 : CategoryTheory.PartialCategory Q, ofPartialCategory 𝒞 = 𝒬 := by
  refine ⟨fun hcat ↦ ?_, fun ⟨𝒞, h𝒞⟩ ↦ h𝒞 ▸ isCategorial_ofPartialCategory 𝒞⟩
  classical
  let ran : Q → Q := fun s ↦ (hcat s).exists.choose
  have hran_proj : ∀ s, ran s ∈ 𝒬.projections := fun s ↦ (hcat s).exists.choose_spec.1
  have hcomp_s_ran : ∀ s, 𝒬.Comp s (ran s) := fun s ↦ (hcat s).exists.choose_spec.2
  have hran_unique : ∀ ⦃s e⦄, e ∈ 𝒬.projections → 𝒬.Comp s e → e = ran s :=
    fun s e he hse ↦ (hcat s).unique ⟨he, hse⟩ ⟨hran_proj s, hcomp_s_ran s⟩
  have hcomp_iff : ∀ s t : Q, 𝒬.Comp s t ↔ ran s = 𝒬.dom t := by
    intro s t
    refine ⟨fun hst ↦ ?_, fun heq ↦ ?_⟩
    · have hsd : 𝒬.Comp s (𝒬.dom t) := (𝒬.comp_iff_comp_dom s t).mp hst
      exact (hran_unique (𝒬.dom_mem_projections t) hsd).symm
    · have hsd : 𝒬.Comp s (𝒬.dom t) := heq ▸ hcomp_s_ran s
      exact (𝒬.comp_iff_comp_dom s t).mpr hsd
  have hmul_ran : ∀ s : Q, 𝒬.mul? s (ran s) = some s := fun s ↦ by
    have hcomp := hcomp_s_ran s
    have h := 𝒬.mul_right_of_isRightIdentity
      (𝒬.mem_projections_iff_isRightIdentity.mp (hran_proj s)) hcomp
    exact (𝒬.mul_eq_iff hcomp).mp h
  have hran_mul : ∀ ⦃s t : Q⦄ (hst : 𝒬.Comp s t), ran (𝒬.mul s t hst) = ran t := by
    intro s t hst
    have htr : 𝒬.Comp t (ran t) := hcomp_s_ran t
    have h1 := 𝒬.comp_mul_right_of_comp hst htr
    obtain ⟨hxy, h2, _⟩ := 𝒬.mul_assoc_of_comp_right htr h1
    have hmr : 𝒬.Comp (𝒬.mul s t hst) (ran t) := by
      simpa [𝒬.mul_eq_of_mul?_eq_some (𝒬.mul?_eq_some hxy) hst] using h2
    exact (hran_unique (hran_proj t) hmr).symm
  have hassoc : ∀ x y z : Q,
      (𝒬.mul? x y).bind (𝒬.mul? · z) = (𝒬.mul? y z).bind (𝒬.mul? x ·) := by
    intro x y z
    by_cases hxy : 𝒬.Comp x y
    · by_cases hyz : 𝒬.Comp y z
      · obtain ⟨h1, h2, heq⟩ := 𝒬.mul_assoc_of_comp hxy hyz
        rw [𝒬.mul?_eq_some hxy, Option.bind_some, 𝒬.mul?_eq_some h2,
          𝒬.mul?_eq_some hyz, Option.bind_some, 𝒬.mul?_eq_some h1, heq]
      · have hnot : ¬ 𝒬.Comp (𝒬.mul x y hxy) z := by
          intro hc
          have hrc := (hcomp_iff (𝒬.mul x y hxy) z).mp hc
          rw [hran_mul hxy] at hrc
          exact hyz ((hcomp_iff y z).mpr hrc)
        rw [𝒬.mul?_eq_some hxy, Option.bind_some, 𝒬.mul?_eq_none_iff.mpr hnot,
          𝒬.mul?_eq_none_iff.mpr hyz, Option.bind_none]
    · have hnot : ¬ ((𝒬.mul? y z).bind (𝒬.mul? x ·)).isSome := by
        intro hc
        cases hyz : 𝒬.mul? y z with
        | none => simp [hyz] at hc
        | some u =>
          have hyz' : 𝒬.Comp y z := by simp [Comp, hyz]
          have hxu : 𝒬.Comp x (𝒬.mul y z hyz') := by
            have hc' : (𝒬.mul? x u).isSome := by simpa [hyz] using hc
            rw [𝒬.mul_eq_of_mul?_eq_some hyz hyz']
            exact 𝒬.comp_iff_isSome.mpr hc'
          exact hxy (𝒬.comp_mul_left_of_comp_right hyz' hxu).1
      rw [𝒬.mul?_eq_none_iff.mpr hxy, Option.bind_none]
      cases hm : (𝒬.mul? y z).bind (𝒬.mul? x ·) with
      | none => rfl
      | some w => simp [hm] at hnot
  refine ⟨𝒬.toPartialCategoryOfRan ran hran_proj hmul_ran hcomp_iff hran_mul hassoc, ?_⟩
  ext x y
  rfl

end Categorial

/-! ### 4. Normal Constellations, Standard Quasiorder, and Natural Quasiorder -/

section NormalOrder
variable {Q : Type u} (𝒬 : Constellation Q)

/-- Standard quasiorder on `Q` restricted to projections: `e ≤ f` iff `e, f ∈ D(Q)` and `e · f`
exists. -/
def projLE (e f : Q) : Prop :=
  e ∈ 𝒬.projections ∧ f ∈ 𝒬.projections ∧ 𝒬.Comp e f

lemma projLE_def (e f : Q) :
    𝒬.projLE e f = (e ∈ 𝒬.projections ∧ f ∈ 𝒬.projections ∧ 𝒬.Comp e f) := rfl

lemma projLE_refl {e : Q} (he : e ∈ 𝒬.projections) : 𝒬.projLE e e :=
  ⟨he, he, by have h := 𝒬.comp_dom_dom e; rwa [he] at h⟩

lemma projLE_trans {e f g : Q} (hef : 𝒬.projLE e f) (hfg : 𝒬.projLE f g) :
    𝒬.projLE e g := by
  refine ⟨hef.1, hfg.2.1, ?_⟩
  obtain ⟨_, h2, _⟩ := 𝒬.mul_assoc_of_comp hef.2.2 hfg.2.2
  have hm : 𝒬.mul e f hef.2.2 = e := 𝒬.mul_right_of_mem_projections hfg.1 hef.2.2
  change (𝒬.mul? e g).isSome
  rw [← hm]
  exact h2

/-- Natural quasiorder on a constellation: `s ≤ t` iff `s = e · t` for some `e ∈ D(Q)`. -/
def naturalLE (s t : Q) : Prop :=
  ∃ e ∈ 𝒬.projections, ∃ h : 𝒬.Comp e t, 𝒬.mul e t h = s

lemma naturalLE_def (s t : Q) :
    𝒬.naturalLE s t = (∃ e ∈ 𝒬.projections, ∃ h : 𝒬.Comp e t, 𝒬.mul e t h = s) := rfl

/-- Equivalent characterization of the natural quasiorder: `s ≤ t` iff `s = D(s) · t`. -/
theorem naturalLE_iff_eq_dom_mul {s t : Q} :
    𝒬.naturalLE s t ↔ ∃ h : 𝒬.Comp (𝒬.dom s) t, 𝒬.mul (𝒬.dom s) t h = s := by
  refine ⟨fun ⟨e, he, het, hmul⟩ ↦ ?_, fun ⟨hdt, hmul⟩ ↦
    ⟨𝒬.dom s, 𝒬.dom_mem_projections s, hdt, hmul⟩⟩
  have heq : e = 𝒬.dom s := by
    rw [← hmul, 𝒬.dom_mul het, he]
  subst heq
  exact ⟨het, hmul⟩

lemma dom_mono_of_naturalLE {s t : Q} (hst : 𝒬.naturalLE s t) :
    𝒬.projLE (𝒬.dom s) (𝒬.dom t) := by
  obtain ⟨h, _⟩ := 𝒬.naturalLE_iff_eq_dom_mul.mp hst
  exact ⟨𝒬.dom_mem_projections s, 𝒬.dom_mem_projections t, (𝒬.comp_iff_comp_dom (𝒬.dom s) t).mp h⟩

lemma projLE_iff_naturalLE {e f : Q} (he : e ∈ 𝒬.projections) (hf : f ∈ 𝒬.projections) :
    𝒬.projLE e f ↔ 𝒬.naturalLE e f := by
  refine ⟨fun hef ↦ ⟨e, he, hef.2.2, 𝒬.mul_right_of_mem_projections hf hef.2.2⟩,
    fun ⟨g, hg, hgf, hmul⟩ ↦ ⟨he, hf, ?_⟩⟩
  have hge : g = e := by
    have hd : 𝒬.dom e = 𝒬.dom (𝒬.mul g f hgf) := congrArg 𝒬.dom hmul.symm
    rw [he, 𝒬.dom_mul hgf, hg] at hd
    exact hd.symm
  subst hge
  exact hgf

lemma naturalLE_refl (s : Q) : 𝒬.naturalLE s s :=
  ⟨𝒬.dom s, 𝒬.dom_mem_projections s, 𝒬.comp_dom_self s, 𝒬.mul_dom_self s⟩

lemma naturalLE_trans {s t u : Q} (hst : 𝒬.naturalLE s t) (htu : 𝒬.naturalLE t u) :
    𝒬.naturalLE s u := by
  obtain ⟨hst', hmst⟩ := 𝒬.naturalLE_iff_eq_dom_mul.mp hst
  obtain ⟨htu', hmtu⟩ := 𝒬.naturalLE_iff_eq_dom_mul.mp htu
  have hdt : 𝒬.Comp (𝒬.dom s) (𝒬.dom t) := (𝒬.comp_iff_comp_dom (𝒬.dom s) t).mp hst'
  obtain ⟨h1, h2, heq⟩ := 𝒬.mul_assoc_of_comp hdt htu'
  have h3 : 𝒬.mul (𝒬.dom s) (𝒬.dom t) hdt = 𝒬.dom s :=
    𝒬.mul_right_of_mem_projections (𝒬.dom_mem_projections t) hdt
  have hcomp : 𝒬.Comp (𝒬.dom s) u := by rwa [h3] at h2
  refine 𝒬.naturalLE_iff_eq_dom_mul.mpr ⟨hcomp, ?_⟩
  have hleft : 𝒬.mul (𝒬.mul (𝒬.dom s) (𝒬.dom t) hdt) u h2 = 𝒬.mul (𝒬.dom s) u hcomp :=
    Option.some.inj (by rw [← 𝒬.mul?_eq_some h2, h3, 𝒬.mul?_eq_some hcomp])
  have h4 : 𝒬.mul (𝒬.dom s) (𝒬.mul (𝒬.dom t) u htu') h1 = 𝒬.mul (𝒬.dom s) t hst' :=
    Option.some.inj (by rw [← 𝒬.mul?_eq_some h1, hmtu, 𝒬.mul?_eq_some hst'])
  exact hleft.symm.trans (heq.symm.trans (h4.trans hmst))

/-- A constellation is *normal* when `e · f` and `f · e` both defined for projections `e, f`
implies `e = f`. -/
def IsNormal : Prop :=
  ∀ ⦃e f : Q⦄, e ∈ 𝒬.projections → f ∈ 𝒬.projections → 𝒬.Comp e f → 𝒬.Comp f e → e = f

lemma isNormal_def :
    𝒬.IsNormal =
      (∀ ⦃e f : Q⦄, e ∈ 𝒬.projections → f ∈ 𝒬.projections →
        𝒬.Comp e f → 𝒬.Comp f e → e = f) := rfl

lemma isNormal_iff :
    𝒬.IsNormal ↔
      ∀ ⦃e f : Q⦄, e ∈ 𝒬.projections → f ∈ 𝒬.projections →
        𝒬.Comp e f → 𝒬.Comp f e → e = f := Iff.rfl

/-- Antisymmetry of `projLE` is equivalent to normality. -/
theorem isNormal_iff_antisymm_projLE :
    𝒬.IsNormal ↔ ∀ ⦃e f : Q⦄, 𝒬.projLE e f → 𝒬.projLE f e → e = f :=
  ⟨fun h _ _ hef hfe ↦ h hef.1 hef.2.1 hef.2.2 hfe.2.2,
    fun h _ _ he hf hef hfe ↦ h ⟨he, hf, hef⟩ ⟨hf, he, hfe⟩⟩

/-- Antisymmetry of `naturalLE` is equivalent to normality (making `naturalLE` a partial order). -/
theorem isNormal_iff_antisymm_naturalLE :
    𝒬.IsNormal ↔ ∀ ⦃s t : Q⦄, 𝒬.naturalLE s t → 𝒬.naturalLE t s → s = t := by
  refine ⟨fun hnorm s t hst hts ↦ ?_, fun h e f he hf hef hfe ↦ ?_⟩
  · have hds := 𝒬.dom_mono_of_naturalLE hst
    have hdt := 𝒬.dom_mono_of_naturalLE hts
    have hdeq : 𝒬.dom s = 𝒬.dom t := hnorm hds.1 hds.2.1 hds.2.2 hdt.2.2
    obtain ⟨h1, hm1⟩ := 𝒬.naturalLE_iff_eq_dom_mul.mp hst
    have h2 : 𝒬.mul (𝒬.dom t) t (hdeq ▸ h1) = s := Option.some.inj (by
      rw [← 𝒬.mul?_eq_some (hdeq ▸ h1), ← hdeq, 𝒬.mul?_eq_some h1, hm1])
    exact h2.symm.trans (𝒬.mul_dom_self t)
  · exact h ((𝒬.projLE_iff_naturalLE he hf).mp ⟨he, hf, hef⟩)
      ((𝒬.projLE_iff_naturalLE hf he).mp ⟨hf, he, hfe⟩)

/-- Monotonicity of multiplication with respect to the natural quasiorder (`O1` for normal
constellations; Proposition 3.3 of Stokes 2017). -/
theorem naturalLE_mul_mono {a b c d : Q} (hab : 𝒬.naturalLE a b) (hcd : 𝒬.naturalLE c d)
    (hac : 𝒬.Comp a c) (hbd : 𝒬.Comp b d) :
    𝒬.naturalLE (𝒬.mul a c hac) (𝒬.mul b d hbd) := by
  obtain ⟨hab', hmab⟩ := 𝒬.naturalLE_iff_eq_dom_mul.mp hab
  obtain ⟨hcd', hmcd⟩ := 𝒬.naturalLE_iff_eq_dom_mul.mp hcd
  have hadc : 𝒬.Comp a (𝒬.dom c) := (𝒬.comp_iff_comp_dom a c).mp hac
  have hacd : 𝒬.Comp a d := by
    obtain ⟨_, hl, _⟩ := 𝒬.mul_assoc_of_comp hadc hcd'
    have hm : 𝒬.mul a (𝒬.dom c) hadc = a :=
      𝒬.mul_right_of_mem_projections (𝒬.dom_mem_projections c) hadc
    change (𝒬.mul? a d).isSome
    rw [← hm]
    exact hl
  have hb_dom : 𝒬.Comp (𝒬.dom a) b := hab'
  have h1 := 𝒬.comp_mul_right_of_comp hb_dom hbd
  obtain ⟨_, h2, heq1⟩ := 𝒬.mul_assoc_of_comp hb_dom hbd
  have ha_d : 𝒬.Comp a d := hacd
  have h3 : 𝒬.mul (𝒬.mul (𝒬.dom a) b hb_dom) d h2 = 𝒬.mul a d ha_d :=
    Option.some.inj (by rw [← 𝒬.mul?_eq_some h2, hmab, 𝒬.mul?_eq_some ha_d])
  have h4 : 𝒬.mul (𝒬.dom a) (𝒬.mul b d hbd) h1 = 𝒬.mul a d ha_d := heq1.trans h3
  have had_c : 𝒬.mul a c hac = 𝒬.mul a d ha_d := by
    have hdc := (𝒬.comp_iff_comp_dom a c).mp hac
    obtain ⟨hr, hl, heq2⟩ := 𝒬.mul_assoc_of_comp hdc hcd'
    have hleft : 𝒬.mul (𝒬.mul a (𝒬.dom c) hdc) d hl = 𝒬.mul a d ha_d :=
      Option.some.inj (by
        rw [← 𝒬.mul?_eq_some hl, 𝒬.mul_right_of_mem_projections (𝒬.dom_mem_projections c) hdc,
          𝒬.mul?_eq_some ha_d])
    have hright : 𝒬.mul a (𝒬.mul (𝒬.dom c) d hcd') hr = 𝒬.mul a c hac :=
      Option.some.inj (by rw [← 𝒬.mul?_eq_some hr, hmcd, 𝒬.mul?_eq_some hac])
    exact hright.symm.trans (heq2.trans hleft)
  exact ⟨𝒬.dom a, 𝒬.dom_mem_projections a, h1, h4.trans had_c.symm⟩

/-- Natural order is determined by domain and left multiplication: `x ≤ s` and `D(x) = e`
with `e · s` defined forces `x = e · s`. -/
theorem eq_of_naturalLE_of_dom_eq {x s e : Q}
    (hxs : 𝒬.naturalLE x s) (hxe : 𝒬.dom x = e)
    (hes : 𝒬.Comp e s) : x = 𝒬.mul e s hes := by
  obtain ⟨hds, hmul⟩ := 𝒬.naturalLE_iff_eq_dom_mul.mp hxs
  subst hxe
  exact hmul.symm.trans (Option.some.inj (by rw [← 𝒬.mul?_eq_some hds, 𝒬.mul?_eq_some hes]))

end NormalOrder

/-! ### 5. Subconstellations and Partial Transformation Constellations -/

end Constellation

end Semigroup

namespace Semigroup

/-- A *subconstellation* of `𝒬 : Constellation Q` is a subset `S : Set Q` closed under `dom`
and defined constellation products `mul`. -/
structure Subconstellation {Q : Type u} (𝒬 : Constellation Q) where
  /-- Underlying carrier set. -/
  carrier : Set Q
  /-- Closure under `dom`. -/
  dom_mem' : ∀ ⦃x : Q⦄, x ∈ carrier → 𝒬.dom x ∈ carrier
  /-- Closure under defined constellation products. -/
  mul_mem' : ∀ ⦃x y : Q⦄ (hxy : 𝒬.Comp x y), x ∈ carrier → y ∈ carrier → 𝒬.mul x y hxy ∈ carrier

namespace Subconstellation
variable {Q : Type u} {𝒬 : Constellation Q}

instance instSetLike : SetLike (Subconstellation 𝒬) Q where
  coe S := S.carrier
  coe_injective S T h := by cases S; cases T; congr

lemma dom_mem (S : Subconstellation 𝒬) {x : Q} (hx : x ∈ S) : 𝒬.dom x ∈ S := S.dom_mem' hx

lemma mul_mem (S : Subconstellation 𝒬) {x y : Q} (hxy : 𝒬.Comp x y)
    (hx : x ∈ S) (hy : y ∈ S) : 𝒬.mul x y hxy ∈ S := S.mul_mem' hxy hx hy

/-- Induced constellation structure on a subconstellation `S`. -/
noncomputable def toConstellation (S : Subconstellation 𝒬) : Constellation S :=
  let _ := Classical.decPred (· ∈ S)
  { mul? x y := match 𝒬.mul? x.1 y.1 with
      | some z => if hz : z ∈ S then some ⟨z, hz⟩ else none
      | none => none
    dom x := ⟨𝒬.dom x.1, S.dom_mem x.2⟩
    mul?_assoc_left x y z w h := by
      cases hyz : 𝒬.mul? y.1 z.1 with
      | none => simp [hyz] at h
      | some u =>
        by_cases hu : u ∈ S
        · simp only [hyz, hu, ↓reduceDIte, Option.bind_some] at h
          cases hxu : 𝒬.mul? x.1 u with
          | none => simp [hxu] at h
          | some v =>
            by_cases hv : v ∈ S
            · simp only [hxu, hv, ↓reduceDIte, Option.some.injEq] at h
              have hbind : (𝒬.mul? y.1 z.1).bind (𝒬.mul? x.1 ·) = some w.1 := by
                rw [hyz, Option.bind_some, hxu, ← h]
              have hleft := 𝒬.mul?_assoc_left x.1 y.1 z.1 w.1 hbind
              have hyz' : 𝒬.Comp y.1 z.1 := by simp [Constellation.Comp, hyz]
              have hxu' : 𝒬.Comp x.1 (𝒬.mul y.1 z.1 hyz') := by
                rw [𝒬.mul_eq_of_mul?_eq_some hyz hyz']
                simp [Constellation.Comp, hxu]
              have hxy' : 𝒬.Comp x.1 y.1 := (𝒬.comp_mul_left_of_comp_right hyz' hxu').1
              have hu_xy : 𝒬.mul x.1 y.1 hxy' ∈ S := S.mul_mem hxy' x.2 y.2
              rw [𝒬.mul?_eq_some hxy'] at hleft ⊢
              simp only [hu_xy, ↓reduceDIte, Option.bind_some] at hleft ⊢
              rw [hleft]
              simp
            · simp [hxu, hv] at h
        · simp [hyz, hu] at h
    comp_right_of_comp x y z hxy hyz := by
      have hxy1 : 𝒬.Comp x.1 y.1 := by
        cases h : 𝒬.mul? x.1 y.1 <;> simp_all [Constellation.Comp]
      have hyz1 : 𝒬.Comp y.1 z.1 := by
        cases h : 𝒬.mul? y.1 z.1 <;> simp_all [Constellation.Comp]
      have hyz_mem : 𝒬.mul y.1 z.1 hyz1 ∈ S := S.mul_mem hyz1 y.2 z.2
      have h1 := 𝒬.comp_mul_right_of_comp hxy1 hyz1
      have hw_mem : 𝒬.mul x.1 (𝒬.mul y.1 z.1 hyz1) h1 ∈ S := S.mul_mem h1 x.2 hyz_mem
      rw [𝒬.mul?_eq_some hyz1]
      simp only [hyz_mem, ↓reduceDIte, Option.bind_some, 𝒬.mul?_eq_some h1, hw_mem,
        Option.isSome_some]
    dom_isRightIdentity x y hyx := by
      cases hy : 𝒬.mul? y.1 (𝒬.dom x.1) with
      | none => simp [hy] at hyx
      | some u =>
        have hyc : 𝒬.Comp y.1 (𝒬.dom x.1) := by simp [Constellation.Comp, hy]
        have hu : u = y.1 :=
          Option.some.inj (hy.symm.trans (𝒬.dom_isRightIdentity x.1 y.1 hyc))
        subst hu
        simp [hy, y.2]
    mul?_dom_self x := by
      rw [𝒬.mul?_dom_self x.1]
      simp [x.2]
    dom_unique x e he hxe := by
      classical
      have hed : 𝒬.mul? (𝒬.dom e.1) e.1 = some e.1 := 𝒬.mul?_dom_self e.1
      have hdom_e_eq : 𝒬.mul? (𝒬.dom e.1) e.1 = some (𝒬.dom e.1) := by
        have hcomp : (match 𝒬.mul? (𝒬.dom e.1) e.1 with
            | some z => if hz : z ∈ S then some (⟨z, hz⟩ : S) else none
            | none => none).isSome := by
          rw [hed]
          simp [e.2]
        have hres := he ⟨𝒬.dom e.1, S.dom_mem e.2⟩ hcomp
        change (match 𝒬.mul? (𝒬.dom e.1) e.1 with
            | some z => if hz : z ∈ S then some (⟨z, hz⟩ : S) else none
            | none => none) = some ⟨𝒬.dom e.1, S.dom_mem e.2⟩ at hres
        rw [hed] at hres
        simp only [e.2, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at hres
        exact hed.trans (congrArg some hres)
      have hed_eq : e.1 = 𝒬.dom e.1 := Option.some.inj (hed.symm.trans hdom_e_eq)
      have he_mem : e.1 ∈ 𝒬.projections := hed_eq.symm
      apply Subtype.ext
      refine 𝒬.dom_unique x.1 e.1 (𝒬.mem_projections_iff_isRightIdentity.mp he_mem) ?_
      cases h : 𝒬.mul? e.1 x.1 with
      | none => simp [h] at hxe
      | some u =>
        by_cases hu : u ∈ S
        · simp only [h, hu, ↓reduceDIte, Option.some.injEq] at hxe
          exact congrArg some (congrArg Subtype.val hxe)
        · simp [h, hu] at hxe }

@[simp, grind =]
lemma toConstellation_dom (S : Subconstellation 𝒬) (x : S) :
    (S.toConstellation.dom x).1 = 𝒬.dom x.1 := rfl

lemma toConstellation_comp_iff (S : Subconstellation 𝒬) {x y : S} :
    S.toConstellation.Comp x y ↔ 𝒬.Comp x.1 y.1 := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · cases hm : 𝒬.mul? x.1 y.1 with
    | none => simp [Constellation.Comp, toConstellation, hm] at h
    | some z => simp [Constellation.Comp, hm]
  · change (match 𝒬.mul? x.1 y.1 with
        | some z => if hz : z ∈ S then some (⟨z, hz⟩ : S) else none
        | none => none).isSome
    rw [𝒬.mul?_eq_some h]
    simp [S.mul_mem h x.2 y.2]

@[simp, grind =]
lemma toConstellation_mul (S : Subconstellation 𝒬) {x y : S}
    (h : S.toConstellation.Comp x y) :
    (S.toConstellation.mul x y h).1 =
      𝒬.mul x.1 y.1 ((S.toConstellation_comp_iff).mp h) := by
  classical
  have h1 := (S.toConstellation_comp_iff).mp h
  apply Option.some.inj
  have hm := S.toConstellation.mul?_eq_some h
  change (match 𝒬.mul? x.1 y.1 with
      | some z => if hz : z ∈ S then some (⟨z, hz⟩ : S) else none
      | none => none) = _ at hm
  rw [𝒬.mul?_eq_some h1] at hm
  simp only [S.mul_mem h1 x.2 y.2, ↓reduceDIte, Option.some.injEq, Subtype.ext_iff] at hm
  exact congrArg some hm.symm

/-- Subconstellations of a normal constellation are normal. -/
theorem toConstellation_isNormal (S : Subconstellation 𝒬) (hnorm : 𝒬.IsNormal) :
    S.toConstellation.IsNormal := fun e f he hf hef hfe ↦ by
  apply Subtype.ext
  have he1 : e.1 ∈ 𝒬.projections :=
    congrArg Subtype.val (S.toConstellation.mem_projections_iff.mp he)
  have hf1 : f.1 ∈ 𝒬.projections :=
    congrArg Subtype.val (S.toConstellation.mem_projections_iff.mp hf)
  exact hnorm he1 hf1 ((S.toConstellation_comp_iff).mp hef) ((S.toConstellation_comp_iff).mp hfe)

end Subconstellation

namespace Constellation

section PartialTransformationConstellation

open PaperLib (PartialTransformation)

/-- The constellation $\mathcal{C}_X$ of partial transformations on `X`, where $s \cdot t$ is
defined iff $\mathrm{ran}(s) \subseteq \mathrm{dom}(t)$ (with product $s * t$ in
`PartialTransformation X`) and $D(s) = 1_{\mathrm{dom}(s)}$. -/
noncomputable def partialTransformation (X : Type u) :
    Constellation (PartialTransformation X) :=
  { mul? s t := @ite _ (s.ran ⊆ t.dom) (Classical.propDecidable _) (some (s * t)) none
    dom s := PartialTransformation.partialId s.dom
    mul?_assoc_left s t u w h := by
      classical
      by_cases htu : t.ran ⊆ u.dom
      · simp only [htu, ↓reduceIte, Option.bind_some] at h
        by_cases hsu : s.ran ⊆ (t * u).dom
        · simp only [hsu, ↓reduceIte, Option.some.injEq] at h
          have hst : s.ran ⊆ t.dom := hsu.trans (PartialTransformation.dom_mul_subset t u)
          have hrst : (s * t).ran ⊆ u.dom := by
            intro z hz
            have hz' : z ∈ {z | ∃ y ∈ s.ran, t y = some z} := by
              rw [← PartialTransformation.ran_mul]
              exact hz
            obtain ⟨y, hy, hyz⟩ := Set.mem_ofPred_eq.mp hz'
            obtain ⟨x, hx⟩ := hy
            obtain ⟨w', hw'⟩ := PartialTransformation.mem_dom_iff.mp (hsu ⟨x, hx⟩)
            rw [PartialTransformation.mul_apply, hyz, Option.bind_some] at hw'
            exact PartialTransformation.mem_dom_iff.mpr ⟨w', hw'⟩
          simp only [hst, ↓reduceIte, Option.bind_some, hrst, mul_assoc, h]
        · simp [hsu] at h
      · simp [htu] at h
    comp_right_of_comp s t u hst htu := by
      classical
      have hst' : s.ran ⊆ t.dom := by by_contra hn; simp [hn] at hst
      have htu' : t.ran ⊆ u.dom := by by_contra hn; simp [hn] at htu
      have hdom : (t * u).dom = t.dom := PartialTransformation.dom_mul_eq_of_ran_subset_dom htu'
      have hsu : s.ran ⊆ (t * u).dom := hdom ▸ hst'
      simp [htu', hsu]
    dom_isRightIdentity s t hts := by
      classical
      have hts' : t.ran ⊆ s.dom := by
        by_contra hn
        have hs : Option.isSome (@ite _ (t.ran ⊆ (PartialTransformation.partialId s.dom).dom)
            (Classical.propDecidable _) (some (t * PartialTransformation.partialId s.dom)) none) =
            true := hts
        rw [PartialTransformation.dom_partialId] at hs
        simp [hn] at hs
      simp [PartialTransformation.dom_partialId, hts',
        PartialTransformation.mul_partialId_eq_self_iff.mpr hts']
    mul?_dom_self s := by
      classical
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by simp [PartialTransformation.ran_partialId]) h)]
      exact congrArg some (PartialTransformation.partialId_dom_mul s)
    dom_unique s e he hes := by
      classical
      have he_ran : e.ran ⊆ s.dom := by
        by_cases h : e.ran ⊆ s.dom
        · exact h
        · simp [h] at hes
      have hmul : e * s = s := by simpa [he_ran] using hes
      have hdom_e : e.dom = s.dom := by
        have h1 : (e * s).dom = e.dom := PartialTransformation.dom_mul_eq_of_ran_subset_dom he_ran
        rw [hmul] at h1
        exact h1.symm
      have he_dom_ran : (PartialTransformation.partialId e.dom).ran ⊆ e.dom := by
        rw [PartialTransformation.ran_partialId]
      have h1 : PartialTransformation.partialId e.dom * e = e :=
        PartialTransformation.partialId_dom_mul e
      have h2 : PartialTransformation.partialId e.dom * e =
          PartialTransformation.partialId e.dom := by
        let opt : Option (PartialTransformation X) :=
          @ite _ ((PartialTransformation.partialId e.dom).ran ⊆ e.dom)
            (Classical.propDecidable _) (some (PartialTransformation.partialId e.dom * e)) none
        have hcomp : opt.isSome := by simp [opt]
        have hres : opt = some (PartialTransformation.partialId e.dom) :=
          he (PartialTransformation.partialId e.dom) hcomp
        simp only [opt, he_dom_ran, ↓reduceIte, Option.some.injEq] at hres
        exact hres
      rw [← h1, h2, hdom_e] }

private lemma partialTransformation_mul?_eq (X : Type u) (s t : PartialTransformation X) :
    (partialTransformation X).mul? s t =
      @ite _ (s.ran ⊆ t.dom) (Classical.propDecidable _) (some (s * t)) none := rfl

@[simp, grind =]
lemma partialTransformation_dom (X : Type u) (s : PartialTransformation X) :
    (partialTransformation X).dom s = PartialTransformation.partialId s.dom := rfl

lemma partialTransformation_comp_iff {X : Type u} {s t : PartialTransformation X} :
    (partialTransformation X).Comp s t ↔ s.ran ⊆ t.dom := by
  classical
  rw [Constellation.comp_iff_isSome, partialTransformation_mul?_eq]
  split_ifs with h
  · simp [h]
  · simp [h]

@[simp, grind =]
lemma partialTransformation_mul {X : Type u} {s t : PartialTransformation X}
    (h : (partialTransformation X).Comp s t) :
    (partialTransformation X).mul s t h = s * t := by
  classical
  have hsub : s.ran ⊆ t.dom := partialTransformation_comp_iff.mp h
  apply Option.some.inj
  rw [← (partialTransformation X).mul?_eq_some h, partialTransformation_mul?_eq]
  split_ifs
  rfl

lemma mem_projections_partialTransformation_iff {X : Type u} {e : PartialTransformation X} :
    e ∈ (partialTransformation X).projections ↔
      ∃ A : Set X, e = PartialTransformation.partialId A :=
  ⟨fun he ↦ ⟨e.dom, (he : (partialTransformation X).dom e = e).symm⟩,
    fun ⟨A, hA⟩ ↦ by subst hA; simp [PartialTransformation.dom_partialId]⟩

/-- The partial-transformation constellation `partialTransformation X` is normal. -/
theorem partialTransformation_isNormal (X : Type u) :
    (partialTransformation X).IsNormal := by
  intro e f he hf hef hfe
  have hef' : e.ran ⊆ f.dom := partialTransformation_comp_iff.mp hef
  have hfe' : f.ran ⊆ e.dom := partialTransformation_comp_iff.mp hfe
  obtain ⟨A, rfl⟩ := mem_projections_partialTransformation_iff.mp he
  obtain ⟨B, rfl⟩ := mem_projections_partialTransformation_iff.mp hf
  simp only [PartialTransformation.ran_partialId, PartialTransformation.dom_partialId] at hef' hfe'
  rw [Set.Subset.antisymm hef' hfe']

/-- Regular representation of a constellation `𝒬 : Constellation Q` into
`partialTransformation Q` sending `s` to `x ↦ x · s` on `{x | Comp x s}` (and `none` off it). -/
noncomputable def toPartialTransformation {Q : Type u} (𝒬 : Constellation Q) (s : Q) :
    PartialTransformation Q :=
  ⟨fun x ↦ 𝒬.mul? x s⟩

@[simp, grind =]
lemma toPartialTransformation_apply {Q : Type u} (𝒬 : Constellation Q) (s x : Q) :
    𝒬.toPartialTransformation s x = 𝒬.mul? x s := rfl

lemma toPartialTransformation_dom {Q : Type u} (𝒬 : Constellation Q) (s : Q) :
    (𝒬.toPartialTransformation s).dom = {x : Q | 𝒬.Comp x s} := rfl

/-- The regular representation `toPartialTransformation` preserves `dom`. -/
theorem toPartialTransformation_dom_map {Q : Type u} (𝒬 : Constellation Q) (s : Q) :
    (partialTransformation Q).dom (𝒬.toPartialTransformation s) =
      𝒬.toPartialTransformation (𝒬.dom s) := by
  ext x
  by_cases hx : 𝒬.Comp x (𝒬.dom s)
  · have hxs : 𝒬.Comp x s := (𝒬.comp_iff_comp_dom x s).mpr hx
    have hmem : x ∈ (𝒬.toPartialTransformation s).dom := hxs
    rw [partialTransformation_dom, PartialTransformation.partialId_apply_of_mem hmem,
      toPartialTransformation_apply,
      𝒬.mul?_eq_some hx, 𝒬.mul_right_of_mem_projections (𝒬.dom_mem_projections s) hx]
  · have hxs : ¬ 𝒬.Comp x s := fun h ↦ hx ((𝒬.comp_iff_comp_dom x s).mp h)
    have hnmem : x ∉ (𝒬.toPartialTransformation s).dom := hxs
    rw [partialTransformation_dom, PartialTransformation.partialId_apply_of_not_mem hnmem,
      toPartialTransformation_apply, 𝒬.mul?_eq_none_iff.mpr hx]

/-- The regular representation `toPartialTransformation` preserves defined products. -/
theorem toPartialTransformation_mul_map {Q : Type u} (𝒬 : Constellation Q) {s t : Q}
    (hst : 𝒬.Comp s t) :
    (partialTransformation Q).Comp (𝒬.toPartialTransformation s)
        (𝒬.toPartialTransformation t) ∧
      (𝒬.toPartialTransformation s) * (𝒬.toPartialTransformation t) =
        𝒬.toPartialTransformation (𝒬.mul s t hst) := by
  have hcomp : (partialTransformation Q).Comp (𝒬.toPartialTransformation s)
      (𝒬.toPartialTransformation t) := by
    rw [partialTransformation_comp_iff]
    intro y hy
    obtain ⟨x, hx⟩ := hy
    have hx' : 𝒬.mul? x s = some y := hx
    have hxs : 𝒬.Comp x s := 𝒬.comp_iff_isSome.mpr (by simp [hx'])
    have hy' : y = 𝒬.mul x s hxs := (𝒬.mul_eq_of_mul?_eq_some hx' hxs).symm
    subst hy'
    have hcomp_xt := 𝒬.comp_mul_right_of_comp hxs hst
    obtain ⟨_, h2⟩ := (𝒬.comp_mul_left_of_comp_right hst hcomp_xt).2
    exact h2
  refine ⟨hcomp, DFunLike.ext _ _ fun x ↦ ?_⟩
  rw [PartialTransformation.mul_apply, toPartialTransformation_apply,
    toPartialTransformation_apply]
  cases hxs : 𝒬.mul? x s with
  | none =>
    rw [Option.bind_none]
    by_cases hc : 𝒬.Comp x (𝒬.mul s t hst)
    · obtain ⟨hxy, _⟩ := 𝒬.comp_mul_left_of_comp_right hst hc
      simp [Constellation.Comp, hxs] at hxy
    · exact (𝒬.mul?_eq_none_iff.mpr hc).symm
  | some y =>
    have hxs' : 𝒬.Comp x s := by simp [Constellation.Comp, hxs]
    have hy : y = 𝒬.mul x s hxs' := (𝒬.mul_eq_of_mul?_eq_some hxs hxs').symm
    subst hy
    rw [Option.bind_some, toPartialTransformation_apply]
    by_cases hxt : 𝒬.Comp (𝒬.mul x s hxs') t
    · obtain ⟨h1, h2, heq⟩ := 𝒬.mul_assoc_of_comp hxs' hst
      rw [𝒬.mul?_eq_some hxt, 𝒬.mul?_eq_some h1]
      exact congrArg some (by
        have h : 𝒬.mul (𝒬.mul x s hxs') t hxt = 𝒬.mul (𝒬.mul x s hxs') t h2 := rfl
        exact h.trans heq.symm)
    · have hnot : ¬ 𝒬.Comp x (𝒬.mul s t hst) := by
        intro hc
        obtain ⟨h1, h2⟩ := (𝒬.comp_mul_left_of_comp_right hst hc).2
        have heq1 : 𝒬.mul x s h1 = 𝒬.mul x s hxs' := rfl
        rw [heq1] at h2
        exact hxt h2
      rw [𝒬.mul?_eq_none_iff.mpr hxt, 𝒬.mul?_eq_none_iff.mpr hnot]

/-- When `𝒬` is normal, the representation `𝒬.toPartialTransformation` into
`partialTransformation Q` is injective. -/
theorem injective_toPartialTransformation_of_isNormal {Q : Type u} (𝒬 : Constellation Q)
    (hnorm : 𝒬.IsNormal) : Function.Injective 𝒬.toPartialTransformation := by
  intro s t hst
  have hds : 𝒬.Comp (𝒬.dom s) t := by
    have hs := congrFun (congrArg DFunLike.coe hst) (𝒬.dom s)
    simp only [toPartialTransformation_apply, 𝒬.mul?_dom_self s] at hs
    exact 𝒬.comp_iff_isSome.mpr (by rw [← hs]; rfl)
  have hdt : 𝒬.Comp (𝒬.dom t) s := by
    have ht := congrFun (congrArg DFunLike.coe hst) (𝒬.dom t)
    simp only [toPartialTransformation_apply, 𝒬.mul?_dom_self t] at ht
    exact 𝒬.comp_iff_isSome.mpr (by rw [ht]; rfl)
  have hle1 : 𝒬.projLE (𝒬.dom s) (𝒬.dom t) :=
    ⟨𝒬.dom_mem_projections s, 𝒬.dom_mem_projections t, (𝒬.comp_iff_comp_dom _ _).mp hds⟩
  have hle2 : 𝒬.projLE (𝒬.dom t) (𝒬.dom s) :=
    ⟨𝒬.dom_mem_projections t, 𝒬.dom_mem_projections s, (𝒬.comp_iff_comp_dom _ _).mp hdt⟩
  have hdeq : 𝒬.dom s = 𝒬.dom t := hnorm hle1.1 hle1.2.1 hle1.2.2 hle2.2.2
  have hs := congrFun (congrArg DFunLike.coe hst) (𝒬.dom s)
  simp only [toPartialTransformation_apply, 𝒬.mul?_dom_self s] at hs
  rw [hdeq, 𝒬.mul?_dom_self t] at hs
  exact Option.some.inj hs

end PartialTransformationConstellation

end Constellation

/-! ### 6. Radiants, Full Radiants, Congruences, and Quotients -/

section Radiants
variable {Q₁ : Type u} {Q₂ : Type v} {Q₃ : Type w}
variable (𝒬₁ : Constellation Q₁) (𝒬₂ : Constellation Q₂) (𝒬₃ : Constellation Q₃)

/-- A map `ρ : Q₁ → Q₂` is a *radiant* if it preserves `dom`, composability, and constellation
multiplication on composable pairs. -/
def IsRadiant (ρ : Q₁ → Q₂) : Prop :=
  (∀ s : Q₁, ρ (𝒬₁.dom s) = 𝒬₂.dom (ρ s)) ∧
    ∀ ⦃s t : Q₁⦄ (hst : 𝒬₁.Comp s t),
      ∃ h : 𝒬₂.Comp (ρ s) (ρ t), 𝒬₂.mul (ρ s) (ρ t) h = ρ (𝒬₁.mul s t hst)

lemma isRadiant_def (ρ : Q₁ → Q₂) :
    IsRadiant 𝒬₁ 𝒬₂ ρ =
      ((∀ s : Q₁, ρ (𝒬₁.dom s) = 𝒬₂.dom (ρ s)) ∧
        ∀ ⦃s t : Q₁⦄ (hst : 𝒬₁.Comp s t),
          ∃ h : 𝒬₂.Comp (ρ s) (ρ t), 𝒬₂.mul (ρ s) (ρ t) h = ρ (𝒬₁.mul s t hst)) := rfl

lemma isRadiant_iff_mul? {ρ : Q₁ → Q₂} :
    IsRadiant 𝒬₁ 𝒬₂ ρ ↔
      (∀ s : Q₁, ρ (𝒬₁.dom s) = 𝒬₂.dom (ρ s)) ∧
        ∀ ⦃s t : Q₁⦄, 𝒬₁.Comp s t → 𝒬₂.mul? (ρ s) (ρ t) = (𝒬₁.mul? s t).map ρ := by
  refine ⟨fun ⟨hd, hm⟩ ↦ ⟨hd, fun s t hst ↦ ?_⟩, fun ⟨hd, hm⟩ ↦ ⟨hd, fun s t hst ↦ ?_⟩⟩
  · obtain ⟨h, heq⟩ := hm hst
    rw [𝒬₁.mul?_eq_some hst, Option.map_some, 𝒬₂.mul?_eq_some h, heq]
  · have hm' := hm hst
    rw [𝒬₁.mul?_eq_some hst, Option.map_some] at hm'
    have hc : 𝒬₂.Comp (ρ s) (ρ t) := 𝒬₂.comp_iff_isSome.mpr (by rw [hm']; rfl)
    exact ⟨hc, 𝒬₂.mul_eq_of_mul?_eq_some hm' hc⟩

variable {𝒬₁ 𝒬₂ 𝒬₃}

lemma isRadiant_id (𝒬 : Constellation Q₁) : IsRadiant 𝒬 𝒬 id :=
  ⟨fun _ ↦ rfl, fun _ _ hst ↦ ⟨hst, rfl⟩⟩

lemma IsRadiant.map_dom {ρ : Q₁ → Q₂} (hρ : IsRadiant 𝒬₁ 𝒬₂ ρ) (s : Q₁) :
    ρ (𝒬₁.dom s) = 𝒬₂.dom (ρ s) := hρ.1 s

lemma IsRadiant.comp_map {ρ : Q₁ → Q₂} (hρ : IsRadiant 𝒬₁ 𝒬₂ ρ) {s t : Q₁}
    (hst : 𝒬₁.Comp s t) : 𝒬₂.Comp (ρ s) (ρ t) := (hρ.2 hst).1

lemma IsRadiant.map_mul {ρ : Q₁ → Q₂} (hρ : IsRadiant 𝒬₁ 𝒬₂ ρ) {s t : Q₁}
    (hst : 𝒬₁.Comp s t) :
    𝒬₂.mul (ρ s) (ρ t) (hρ.comp_map hst) = ρ (𝒬₁.mul s t hst) := (hρ.2 hst).2

lemma IsRadiant.comp {ρ : Q₁ → Q₂} {σ : Q₂ → Q₃}
    (hσ : IsRadiant 𝒬₂ 𝒬₃ σ) (hρ : IsRadiant 𝒬₁ 𝒬₂ ρ) :
    IsRadiant 𝒬₁ 𝒬₃ (σ ∘ ρ) :=
  ⟨fun s ↦ by simp [hρ.map_dom, hσ.map_dom], fun _ _ hst ↦ by
    refine ⟨hσ.comp_map (hρ.comp_map hst), ?_⟩
    simp [hσ.map_mul (hρ.comp_map hst), hρ.map_mul hst]⟩

lemma IsRadiant.map_naturalLE {ρ : Q₁ → Q₂} (hρ : IsRadiant 𝒬₁ 𝒬₂ ρ) {s t : Q₁}
    (hst : 𝒬₁.naturalLE s t) : 𝒬₂.naturalLE (ρ s) (ρ t) := by
  obtain ⟨h, hmul⟩ := 𝒬₁.naturalLE_iff_eq_dom_mul.mp hst
  have hcomp : 𝒬₂.Comp (𝒬₂.dom (ρ s)) (ρ t) := by
    simpa only [← hρ.map_dom s] using hρ.comp_map h
  refine 𝒬₂.naturalLE_iff_eq_dom_mul.mpr ⟨hcomp, Option.some.inj ?_⟩
  rw [← 𝒬₂.mul?_eq_some hcomp, ← hρ.map_dom s, 𝒬₂.mul?_eq_some (hρ.comp_map h), hρ.map_mul h,
    hmul]

/-- A radiant `ρ : Q₁ → Q₂` is *full* when whenever `(ρ s) · (ρ t)` exists and lies in the
image of `ρ`, there exist `s', t' : Q₁` with `ρ s' = ρ s`, `ρ t' = ρ t`, and `Comp s' t'`. -/
def IsFullRadiant (𝒬₁ : Constellation Q₁) (𝒬₂ : Constellation Q₂) (ρ : Q₁ → Q₂) : Prop :=
  IsRadiant 𝒬₁ 𝒬₂ ρ ∧
    ∀ ⦃s t : Q₁⦄ (h : 𝒬₂.Comp (ρ s) (ρ t)),
      𝒬₂.mul (ρ s) (ρ t) h ∈ Set.range ρ →
      ∃ s' t' : Q₁, ρ s' = ρ s ∧ ρ t' = ρ t ∧ 𝒬₁.Comp s' t'

lemma isFullRadiant_def (𝒬₁ : Constellation Q₁) (𝒬₂ : Constellation Q₂) (ρ : Q₁ → Q₂) :
    IsFullRadiant 𝒬₁ 𝒬₂ ρ =
      (IsRadiant 𝒬₁ 𝒬₂ ρ ∧
        ∀ ⦃s t : Q₁⦄ (h : 𝒬₂.Comp (ρ s) (ρ t)),
          𝒬₂.mul (ρ s) (ρ t) h ∈ Set.range ρ →
          ∃ s' t' : Q₁, ρ s' = ρ s ∧ ρ t' = ρ t ∧ 𝒬₁.Comp s' t') := rfl

lemma isRadiant_toPartialTransformation (𝒬 : Constellation Q₁) :
    IsRadiant 𝒬 (Constellation.partialTransformation Q₁) 𝒬.toPartialTransformation :=
  ⟨fun s ↦ (𝒬.toPartialTransformation_dom_map s).symm, fun _ _ hst ↦
    ⟨(𝒬.toPartialTransformation_mul_map hst).1,
      (Constellation.partialTransformation_mul (𝒬.toPartialTransformation_mul_map hst).1).trans
        (𝒬.toPartialTransformation_mul_map hst).2⟩⟩

end Radiants

/-- Bundled radiant morphism between two constellations `𝒬₁` and `𝒬₂`. -/
@[ext]
structure Radiant {Q₁ : Type u} {Q₂ : Type v} (𝒬₁ : Constellation Q₁) (𝒬₂ : Constellation Q₂)
    where
  /-- Underlying function. -/
  toFun : Q₁ → Q₂
  /-- Radiant property. -/
  isRadiant' : IsRadiant 𝒬₁ 𝒬₂ toFun

namespace Radiant
variable {Q₁ : Type u} {Q₂ : Type v} {Q₃ : Type w}
variable {𝒬₁ : Constellation Q₁} {𝒬₂ : Constellation Q₂} {𝒬₃ : Constellation Q₃}

instance instFunLike : FunLike (Radiant 𝒬₁ 𝒬₂) Q₁ Q₂ where
  coe ρ := ρ.toFun
  coe_injective ρ₁ ρ₂ h := by cases ρ₁; cases ρ₂; congr

lemma isRadiant (ρ : Radiant 𝒬₁ 𝒬₂) : IsRadiant 𝒬₁ 𝒬₂ ρ := ρ.isRadiant'

/-- Identity radiant on `𝒬`. -/
def id (𝒬 : Constellation Q₁) : Radiant 𝒬 𝒬 := ⟨_root_.id, isRadiant_id 𝒬⟩

/-- Composition of radiants. -/
def comp (σ : Radiant 𝒬₂ 𝒬₃) (ρ : Radiant 𝒬₁ 𝒬₂) : Radiant 𝒬₁ 𝒬₃ :=
  ⟨σ ∘ ρ, σ.isRadiant.comp ρ.isRadiant⟩

@[simp, grind =] lemma id_apply (𝒬 : Constellation Q₁) (x : Q₁) : id 𝒬 x = x := rfl

@[simp, grind =] lemma comp_apply (σ : Radiant 𝒬₂ 𝒬₃) (ρ : Radiant 𝒬₁ 𝒬₂) (x : Q₁) :
    (σ.comp ρ) x = σ (ρ x) := rfl

end Radiant

/-- Bundled isomorphism between two constellations `𝒬₁` and `𝒬₂`. -/
@[ext]
structure RadiantIso {Q₁ : Type u} {Q₂ : Type v}
    (𝒬₁ : Constellation Q₁) (𝒬₂ : Constellation Q₂) where
  /-- Underlying bijection. -/
  toEquiv : Q₁ ≃ Q₂
  /-- Forward map is a radiant. -/
  isRadiant_toFun : IsRadiant 𝒬₁ 𝒬₂ toEquiv
  /-- Inverse map is a radiant. -/
  isRadiant_invFun : IsRadiant 𝒬₂ 𝒬₁ toEquiv.symm

namespace RadiantIso
variable {Q₁ : Type u} {Q₂ : Type v} {Q₃ : Type w}
variable {𝒬₁ : Constellation Q₁} {𝒬₂ : Constellation Q₂} {𝒬₃ : Constellation Q₃}

instance instEquivLike : EquivLike (RadiantIso 𝒬₁ 𝒬₂) Q₁ Q₂ where
  coe e := e.toEquiv
  inv e := e.toEquiv.symm
  left_inv e := e.toEquiv.left_inv
  right_inv e := e.toEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr 1; exact Equiv.coe_fn_injective h

/-- Reflexivity isomorphism. -/
def refl (𝒬 : Constellation Q₁) : RadiantIso 𝒬 𝒬 :=
  ⟨Equiv.refl Q₁, isRadiant_id 𝒬, isRadiant_id 𝒬⟩

/-- Inverse constellation isomorphism. -/
def symm (e : RadiantIso 𝒬₁ 𝒬₂) : RadiantIso 𝒬₂ 𝒬₁ :=
  ⟨e.toEquiv.symm, e.isRadiant_invFun, e.isRadiant_toFun⟩

/-- Transitivity of constellation isomorphisms. -/
def trans (e₁ : RadiantIso 𝒬₁ 𝒬₂) (e₂ : RadiantIso 𝒬₂ 𝒬₃) : RadiantIso 𝒬₁ 𝒬₃ :=
  ⟨e₁.toEquiv.trans e₂.toEquiv, e₂.isRadiant_toFun.comp e₁.isRadiant_toFun,
    e₁.isRadiant_invFun.comp e₂.isRadiant_invFun⟩

/-- A bijective full radiant is automatically a constellation isomorphism. -/
noncomputable def ofBijectiveFullRadiant {ρ : Q₁ → Q₂} (hfull : IsFullRadiant 𝒬₁ 𝒬₂ ρ)
    (hbij : Function.Bijective ρ) : RadiantIso 𝒬₁ 𝒬₂ :=
  let e := Equiv.ofBijective ρ hbij
  { toEquiv := e
    isRadiant_toFun := hfull.1
    isRadiant_invFun := by
      refine ⟨fun s ↦ e.injective ?_, fun s t hst ↦ ?_⟩
      · change ρ (e.symm (𝒬₂.dom s)) = ρ (𝒬₁.dom (e.symm s))
        rw [show ρ (e.symm (𝒬₂.dom s)) = e (e.symm (𝒬₂.dom s)) from rfl, e.apply_symm_apply,
          show ρ (𝒬₁.dom (e.symm s)) = 𝒬₂.dom (ρ (e.symm s)) from hfull.1.map_dom _,
          show ρ (e.symm s) = e (e.symm s) from rfl, e.apply_symm_apply]
      · have hcomp : 𝒬₂.Comp (e (e.symm s)) (e (e.symm t)) := by simpa using hst
        have hmem : 𝒬₂.mul (e (e.symm s)) (e (e.symm t)) hcomp ∈ Set.range ρ := by
          obtain ⟨a, ha⟩ := hbij.2 (𝒬₂.mul (e (e.symm s)) (e (e.symm t)) hcomp)
          exact ⟨a, ha⟩
        obtain ⟨s', t', hs', ht', hst'⟩ := hfull.2 hcomp hmem
        have hs_eq : s' = e.symm s := e.injective hs'
        have ht_eq : t' = e.symm t := e.injective ht'
        subst hs_eq ht_eq
        refine ⟨hst', e.injective ?_⟩
        change ρ (𝒬₁.mul (e.symm s) (e.symm t) hst') = ρ (e.symm (𝒬₂.mul s t hst))
        rw [← hfull.1.map_mul hst']
        change 𝒬₂.mul (e (e.symm s)) (e (e.symm t)) _ = e (e.symm (𝒬₂.mul s t hst))
        simp [e.apply_symm_apply] }

end RadiantIso

namespace Constellation
section CongruenceAndQuotient
variable {Q : Type u} (𝒬 : Constellation Q)

/-- A *constellation congruence* on `𝒬` is an equivalence relation `δ` respecting `dom` and defined
products `(s₁, s₂), (t₁, t₂) ∈ δ`. -/
structure IsCongruence (δ : Setoid Q) : Prop where
  /-- Congruences preserve `dom`. -/
  dom_rel : ∀ ⦃s₁ s₂ : Q⦄, δ s₁ s₂ → δ (𝒬.dom s₁) (𝒬.dom s₂)
  /-- Congruences preserve defined products. -/
  mul_rel : ∀ ⦃s₁ s₂ t₁ t₂ : Q⦄ (h₁ : 𝒬.Comp s₁ t₁) (h₂ : 𝒬.Comp s₂ t₂),
    δ s₁ s₂ → δ t₁ t₂ → δ (𝒬.mul s₁ t₁ h₁) (𝒬.mul s₂ t₂ h₂)

/-- A *strong congruence* additionally satisfies `Comp s₁ t₁ ↔ Comp s₂ t₂` on `δ`-related pairs. -/
structure IsStrongCongruence (δ : Setoid Q) : Prop extends 𝒬.IsCongruence δ where
  /-- Composability invariance across congruent pairs. -/
  comp_iff : ∀ ⦃s₁ s₂ t₁ t₂ : Q⦄, δ s₁ s₂ → δ t₁ t₂ → (𝒬.Comp s₁ t₁ ↔ 𝒬.Comp s₂ t₂)

/-- The kernel `Setoid` of a map `ρ : Q → Q₂`. -/
def radiantKer {Q₂ : Type v} (ρ : Q → Q₂) : Setoid Q :=
  Setoid.ker ρ

theorem isCongruence_radiantKer {Q₂ : Type v} {𝒬₂ : Constellation Q₂} {ρ : Q → Q₂}
    (hρ : IsRadiant 𝒬 𝒬₂ ρ) : 𝒬.IsCongruence (radiantKer ρ) where
  dom_rel s₁ s₂ h := by
    change ρ (𝒬.dom s₁) = ρ (𝒬.dom s₂)
    rw [hρ.map_dom, hρ.map_dom, h]
  mul_rel s₁ s₂ t₁ t₂ h₁ h₂ hs ht := by
    change ρ (𝒬.mul s₁ t₁ h₁) = ρ (𝒬.mul s₂ t₂ h₂)
    simp only [← hρ.map_mul h₁, ← hρ.map_mul h₂, show ρ s₁ = ρ s₂ from hs,
      show ρ t₁ = ρ t₂ from ht]

/-- Induced quotient constellation multiplication on `Quotient δ`, defined whenever some
representatives compose in `𝒬`. -/
noncomputable def quotientMul? (δ : Setoid Q) (a b : Quotient δ) : Option (Quotient δ) :=
  by
    classical
    exact if h : ∃ s t : Q, ⟦s⟧ = a ∧ ⟦t⟧ = b ∧ 𝒬.Comp s t then
      let s := h.choose
      let t := h.choose_spec.choose
      have hs : 𝒬.Comp s t := h.choose_spec.choose_spec.2.2
      some ⟦𝒬.mul s t hs⟧
    else none

lemma quotientMul?_eq_some_iff (δ : Setoid Q) (hδ : 𝒬.IsCongruence δ) (a b c : Quotient δ) :
    𝒬.quotientMul? δ a b = some c ↔
      ∃ s t : Q, ∃ h : 𝒬.Comp s t, ⟦s⟧ = a ∧ ⟦t⟧ = b ∧ ⟦𝒬.mul s t h⟧ = c := by
  classical
  refine ⟨fun heq ↦ ?_, fun ⟨s, t, hst, ha, hb, hc⟩ ↦ ?_⟩
  · by_cases hex : ∃ s t : Q, ⟦s⟧ = a ∧ ⟦t⟧ = b ∧ 𝒬.Comp s t
    · simp only [quotientMul?, hex, ↓reduceDIte, Option.some.injEq] at heq
      exact ⟨hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.2.2,
        hex.choose_spec.choose_spec.1, hex.choose_spec.choose_spec.2.1, heq⟩
    · simp only [quotientMul?, hex, ↓reduceDIte] at heq
      cases heq
  · have hex : ∃ s' t' : Q, ⟦s'⟧ = a ∧ ⟦t'⟧ = b ∧ 𝒬.Comp s' t' := ⟨s, t, ha, hb, hst⟩
    simp only [quotientMul?, hex, ↓reduceDIte, Option.some.injEq]
    have h1 := Quotient.exact (hex.choose_spec.choose_spec.1.trans ha.symm)
    have h2 := Quotient.exact (hex.choose_spec.choose_spec.2.1.trans hb.symm)
    exact (Quotient.sound (hδ.mul_rel _ _ h1 h2)).trans hc

/-- Canonical quotient map (Gould–Stokes 2017, Prop. 2.27): if `δ` is a congruence on `𝒬` with
compatible quotient constellation `𝒬q`, then `Quotient.mk δ` is a full surjective radiant. -/
theorem isFullRadiant_quotient_mk {δ : Setoid Q} (hδ : 𝒬.IsCongruence δ)
    (𝒬q : Constellation (Quotient δ)) (hmul : 𝒬q.mul? = 𝒬.quotientMul? δ)
    (hdom : ∀ s : Q, 𝒬q.dom ⟦s⟧ = ⟦𝒬.dom s⟧) :
    IsFullRadiant 𝒬 𝒬q (Quotient.mk δ) ∧ Function.Surjective (Quotient.mk δ) := by
  refine ⟨⟨⟨fun s ↦ (hdom s).symm, fun s t hst ↦ ?_⟩, fun s t h hrange ↦ ?_⟩,
    Quotient.mk_surjective⟩
  · have hq : 𝒬q.mul? ⟦s⟧ ⟦t⟧ = some ⟦𝒬.mul s t hst⟧ := by
      rw [hmul]
      exact (𝒬.quotientMul?_eq_some_iff δ hδ _ _ _).mpr ⟨s, t, hst, rfl, rfl, rfl⟩
    have hc : 𝒬q.Comp ⟦s⟧ ⟦t⟧ := by simp [Constellation.Comp, hq]
    exact ⟨hc, 𝒬q.mul_eq_of_mul?_eq_some hq hc⟩
  · have hq : 𝒬q.mul? ⟦s⟧ ⟦t⟧ = some (𝒬q.mul ⟦s⟧ ⟦t⟧ h) := 𝒬q.mul?_eq_some h
    rw [hmul] at hq
    obtain ⟨s', t', hst', hs', ht', _⟩ := (𝒬.quotientMul?_eq_some_iff δ hδ _ _ _).mp hq
    exact ⟨s', t', Quotient.sound (Quotient.exact hs'), Quotient.sound (Quotient.exact ht'), hst'⟩

/-- First isomorphism theorem for constellations (Gould–Stokes 2017, Prop. 2.28): if `ρ : Q → Q₂`
is a full surjective radiant onto `𝒬₂`, `Quotient (radiantKer ρ)` carries a constellation
structure isomorphic to `𝒬₂`. -/
noncomputable def quotientKerIsoOfFullSurjective {Q₂ : Type v} {𝒬₂ : Constellation Q₂}
    {ρ : Q → Q₂} (hfull : IsFullRadiant 𝒬 𝒬₂ ρ) (hsurj : Function.Surjective ρ) :
    Σ 𝒬q : Constellation (Quotient (radiantKer ρ)),
      PProd (𝒬q.mul? = 𝒬.quotientMul? (radiantKer ρ) ∧
        ∀ s : Q, 𝒬q.dom ⟦s⟧ = ⟦𝒬.dom s⟧)
        (RadiantIso 𝒬q 𝒬₂) :=
  let δ := radiantKer ρ
  let hδ : 𝒬.IsCongruence δ := 𝒬.isCongruence_radiantKer hfull.1
  let e : Quotient δ ≃ Q₂ := Setoid.quotientKerEquivOfSurjective ρ hsurj
  let 𝒬q : Constellation (Quotient δ) :=
    { mul? a b := (𝒬₂.mul? (e a) (e b)).map e.symm
      dom a := e.symm (𝒬₂.dom (e a))
      mul?_assoc_left a b c w h := by
        have h' : (𝒬₂.mul? (e b) (e c)).bind (𝒬₂.mul? (e a) ·) = some (e w) := by
          cases hbc : 𝒬₂.mul? (e b) (e c) with
          | none => simp [hbc] at h
          | some u =>
            simp only [hbc, Option.map_some, Option.bind_some, Option.map_eq_some_iff] at h
            obtain ⟨z, hz, rfl⟩ := h
            simpa [e.apply_symm_apply, hbc] using hz
        have hl := 𝒬₂.mul?_assoc_left (e a) (e b) (e c) (e w) h'
        cases hab : 𝒬₂.mul? (e a) (e b) with
        | none => simp [hab] at hl
        | some v =>
          simp only [hab, Option.bind_some] at hl
          simp [e.apply_symm_apply, hl]
      comp_right_of_comp a b c hab hbc := by
        cases h1 : 𝒬₂.mul? (e a) (e b) with
        | none => simp [h1] at hab
        | some v =>
          cases h2 : 𝒬₂.mul? (e b) (e c) with
          | none => simp [h2] at hbc
          | some u =>
            have h3 := 𝒬₂.comp_right_of_comp (e a) (e b) (e c) (by simp [h1]) (by simp [h2])
            simp only [h2, Option.bind_some, Option.isSome_iff_exists] at h3
            obtain ⟨z, hz⟩ := h3
            simp [e.apply_symm_apply, hz]
      dom_isRightIdentity a x hxa := by
        cases hx : 𝒬₂.mul? (e x) (𝒬₂.dom (e a)) with
        | none => simp [hx, e.apply_symm_apply] at hxa
        | some z =>
          have hxc : 𝒬₂.Comp (e x) (𝒬₂.dom (e a)) := by simp [Constellation.Comp, hx]
          have hzx := Option.some.inj (hx.symm.trans (𝒬₂.dom_isRightIdentity (e a) (e x) hxc))
          subst hzx
          simp [hx, e.apply_symm_apply, e.symm_apply_apply]
      mul?_dom_self a := by
        simp [e.apply_symm_apply, 𝒬₂.mul?_dom_self (e a), e.symm_apply_apply]
      dom_unique a f hf hfa := by
        apply e.injective
        rw [e.apply_symm_apply]
        refine 𝒬₂.dom_unique (e a) (e f) (fun y hy ↦ ?_) ?_
        · have hy' : ((𝒬₂.mul? (e (e.symm y)) (e f)).map e.symm).isSome := by
            simpa [e.apply_symm_apply] using hy
          have hres := hf (e.symm y) hy'
          simpa [e.apply_symm_apply] using congrArg (Option.map e) hres
        · cases hm : 𝒬₂.mul? (e f) (e a) with
          | none => simp [hm] at hfa
          | some z =>
            have hfa' : (𝒬₂.mul? (e f) (e a)).map e.symm = some a := hfa
            simp only [hm, Option.map_some, Option.some.injEq] at hfa'
            have hza : z = e a := by rw [← hfa', e.apply_symm_apply]
            exact congrArg some hza }
  have hmul : 𝒬q.mul? = 𝒬.quotientMul? δ := by
    funext a b
    induction a using Quotient.ind with | _ s =>
    induction b using Quotient.ind with | _ t =>
    cases h2 : 𝒬₂.mul? (ρ s) (ρ t) with
    | none =>
      have hnone : 𝒬.quotientMul? δ ⟦s⟧ ⟦t⟧ = none := by
        by_contra hne
        obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hne
        obtain ⟨s', t', hst', hs', ht', _⟩ := (𝒬.quotientMul?_eq_some_iff δ hδ _ _ _).mp hc
        have hcomp2 := hfull.1.comp_map hst'
        have heq1 : ρ s' = ρ s := Quotient.exact hs'
        have heq2 : ρ t' = ρ t := Quotient.exact ht'
        rw [heq1, heq2, Constellation.Comp, h2] at hcomp2
        simp at hcomp2
      rw [hnone]
      change (𝒬₂.mul? (e ⟦s⟧) (e ⟦t⟧)).map e.symm = none
      have hes : e ⟦s⟧ = ρ s := rfl
      have het : e ⟦t⟧ = ρ t := rfl
      rw [hes, het, h2]
      rfl
    | some z =>
      have hcomp : 𝒬₂.Comp (ρ s) (ρ t) := by simp [Constellation.Comp, h2]
      have hz_eq : 𝒬₂.mul (ρ s) (ρ t) hcomp = z := 𝒬₂.mul_eq_of_mul?_eq_some h2 hcomp
      obtain ⟨w, hw⟩ := hsurj z
      obtain ⟨s', t', hs', ht', hst'⟩ := hfull.2 hcomp ⟨w, hw.trans hz_eq.symm⟩
      have hq : 𝒬.quotientMul? δ ⟦s⟧ ⟦t⟧ = some ⟦𝒬.mul s' t' hst'⟧ :=
        (𝒬.quotientMul?_eq_some_iff δ hδ _ _ _).mpr
          ⟨s', t', hst', Quotient.sound hs', Quotient.sound ht', rfl⟩
      rw [hq]
      have hes : e ⟦s⟧ = ρ s := rfl
      have het : e ⟦t⟧ = ρ t := rfl
      have he_eq : e.symm z = ⟦𝒬.mul s' t' hst'⟧ := e.injective (by
        rw [e.apply_symm_apply]
        change z = ρ (𝒬.mul s' t' hst')
        have hcomp' : 𝒬₂.Comp (ρ s') (ρ t') := hfull.1.comp_map hst'
        have hmul_eq : 𝒬₂.mul (ρ s') (ρ t') hcomp' = 𝒬₂.mul (ρ s) (ρ t) hcomp :=
          Option.some.inj (by
            rw [← 𝒬₂.mul?_eq_some hcomp', hs', ht', 𝒬₂.mul?_eq_some hcomp])
        exact hz_eq.symm.trans (hmul_eq.symm.trans (hfull.1.map_mul hst')))
      change (𝒬₂.mul? (e ⟦s⟧) (e ⟦t⟧)).map e.symm = some ⟦𝒬.mul s' t' hst'⟧
      rw [hes, het, h2, Option.map_some, he_eq]
  have hdom : ∀ s : Q, 𝒬q.dom ⟦s⟧ = ⟦𝒬.dom s⟧ := fun s ↦ e.injective (by
    change e (e.symm (𝒬₂.dom (ρ s))) = ρ (𝒬.dom s)
    rw [e.apply_symm_apply, hfull.1.map_dom])
  have hiso : RadiantIso 𝒬q 𝒬₂ :=
    { toEquiv := e
      isRadiant_toFun := ⟨fun a ↦ by
          change e (e.symm (𝒬₂.dom (e a))) = 𝒬₂.dom (e a)
          exact e.apply_symm_apply _,
        fun a b hab ↦ by
          cases hm : 𝒬₂.mul? (e a) (e b) with
          | none => simp [Constellation.Comp, 𝒬q, hm] at hab
          | some z =>
            have hcomp2 : 𝒬₂.Comp (e a) (e b) := by simp [Constellation.Comp, hm]
            refine ⟨hcomp2, ?_⟩
            have hq : 𝒬q.mul? a b = some (e.symm z) := by
              change (𝒬₂.mul? (e a) (e b)).map e.symm = _
              simp [hm]
            rw [𝒬q.mul_eq_of_mul?_eq_some hq hab, e.apply_symm_apply]
            exact 𝒬₂.mul_eq_of_mul?_eq_some hm hcomp2⟩
      isRadiant_invFun := ⟨fun s ↦ by
          change e.symm (𝒬₂.dom s) = e.symm (𝒬₂.dom (e (e.symm s)))
          rw [e.apply_symm_apply],
        fun s t hst ↦ by
          refine ⟨by
            change ((𝒬₂.mul? (e (e.symm s)) (e (e.symm t))).map e.symm).isSome
            simpa [e.apply_symm_apply] using 𝒬₂.comp_iff_isSome.mp hst, ?_⟩
          have hq : 𝒬q.mul? (e.symm s) (e.symm t) = some (e.symm (𝒬₂.mul s t hst)) := by
            change (𝒬₂.mul? (e (e.symm s)) (e (e.symm t))).map e.symm = _
            rw [e.apply_symm_apply, e.apply_symm_apply, 𝒬₂.mul?_eq_some hst, Option.map_some]
          exact 𝒬q.mul_eq_of_mul?_eq_some hq _⟩ }
  ⟨𝒬q, ⟨⟨hmul, hdom⟩, hiso⟩⟩

end CongruenceAndQuotient

/-! ### 7. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

open PaperLib (PartialTransformation)

/-- Non-triviality witness for `partialTransformation Bool` (`C_Bool`). -/
theorem partialTransformation_bool_nontrivial :
    Nontrivial (PartialTransformation Bool) := inferInstance

/-- Positive witness: `partialTransformation Bool` is normal and not categorial (the partial
identity on `{false}` composes with both `1` and itself). -/
theorem partialTransformation_bool_not_isCategorial :
    ¬ (partialTransformation Bool).IsCategorial := by
  intro hcat
  let s := PartialTransformation.partialId ({false} : Set Bool)
  have h1 : (partialTransformation Bool).Comp s (PartialTransformation.partialId Set.univ) := by
    rw [partialTransformation_comp_iff, PartialTransformation.ran_partialId,
      PartialTransformation.dom_partialId]
    exact Set.subset_univ _
  have h2 : (partialTransformation Bool).Comp s s := by
    rw [partialTransformation_comp_iff, PartialTransformation.ran_partialId,
      PartialTransformation.dom_partialId]
  have hp1 : PartialTransformation.partialId (Set.univ : Set Bool) ∈
      (partialTransformation Bool).projections := by
    rw [mem_projections_partialTransformation_iff]; exact ⟨Set.univ, rfl⟩
  have hp2 : s ∈ (partialTransformation Bool).projections := by
    rw [mem_projections_partialTransformation_iff]; exact ⟨{false}, rfl⟩
  have heq := (hcat s).unique ⟨hp1, h1⟩ ⟨hp2, h2⟩
  have hmem : true ∈ (PartialTransformation.partialId (Set.univ : Set Bool)).dom := by
    rw [PartialTransformation.dom_partialId]; trivial
  rw [heq, PartialTransformation.dom_partialId] at hmem
  simp at hmem

/-- Negative witness: the two-element left-zero constellation on `Bool` (`a · b = a`, `D a = a`),
in which every element is a right identity, `(Q1)–(Q3)` hold, and normality fails because
`false · true` and `true · false` both exist while `false ≠ true`. -/
def nonNormalBoolConstellation : Constellation Bool where
  mul? a _ := some a
  dom a := a
  mul?_assoc_left _ _ _ _ h := by simpa using h
  comp_right_of_comp _ _ _ _ _ := rfl
  dom_isRightIdentity _ _ _ := rfl
  mul?_dom_self _ := rfl
  dom_unique _ _ _ h := Option.some.inj h

theorem nonNormalBoolConstellation_not_isNormal : ¬ nonNormalBoolConstellation.IsNormal := by
  intro hnorm
  exact Bool.false_ne_true (hnorm (e := false) (f := true) rfl rfl rfl rfl)

end Witnesses
end Constellation
end Semigroup
