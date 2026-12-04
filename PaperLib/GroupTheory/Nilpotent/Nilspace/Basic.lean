module

public import PaperLib.GroupTheory.Nilpotent.Nilspace.DiscreteCube

/-!
# Cubespaces, Subcubespaces, Pre-Nilspaces, Nilspaces, and $k$-Step Axioms

Defines the abstract cube-combinatorial structures of Host–Kra and Antolín Camarena–Szegedy
following Candela (*Notes on nilspaces: algebraic aspects*, Sections 1.2 and 3.1.1): cubespaces,
cubespace morphisms and isomorphisms, product, quotient, point, and induced cubespaces,
subcubespaces and the (relative) extension property, corner maps, pre-nilspaces, nilspaces,
$k$-fold ergodicity, and $k$-step uniqueness.

## Main definitions

* `PaperLib.Nilspace.Cubespace`, `PaperLib.Nilspace.Cubespace.Hom`,
  `PaperLib.Nilspace.Cubespace.Equiv`: abstract cubespace structures, cube-preserving morphisms,
  and cubespace isomorphisms (scoped `≃ᶜ`).
* `PaperLib.Nilspace.Cubespace.prod`, `PaperLib.Nilspace.Cubespace.quotient`,
  `PaperLib.Nilspace.Cubespace.quotientSetoid`, `PaperLib.Nilspace.Cubespace.unit`,
  `PaperLib.Nilspace.Cubespace.induced`: product, quotient, one-point, and subtype-induced
  cubespaces.
* `PaperLib.Nilspace.Subcubespace`, `PaperLib.Nilspace.Subcubespace.subtypeHom`,
  `PaperLib.Nilspace.Subcubespace.induced`, `PaperLib.Nilspace.Subcubespace.top`,
  `PaperLib.Nilspace.Subcubespace.bot`, `PaperLib.Nilspace.Subcubespace.HasExtensionProperty`,
  `PaperLib.Nilspace.Subcubespace.HasRelExtensionProperty`: subcubespaces and (relative) nilspace
  extension properties.
* `PaperLib.Nilspace.Cubespace.IsCorner`, `PaperLib.Nilspace.Cubespace.IsPreNilspace`,
  `PaperLib.Nilspace.Cubespace.IsNilspace`, `PaperLib.Nilspace.Cubespace.IsFoldErgodic`,
  `PaperLib.Nilspace.Cubespace.IsStep`, `PaperLib.Nilspace.Cubespace.IsFactor`: nilspace axioms,
  $k$-fold ergodicity, $k$-step uniqueness, and factor predicate.

## Main results

* `PaperLib.Nilspace.Cubespace.isFoldErgodic_of_le`: downward monotonicity of $k$-fold ergodicity.
* `PaperLib.Nilspace.Cubespace.IsNilspace.subsingleton_of_isStep_zero`: $0$-step nilspace rigidity.
* `PaperLib.Nilspace.Cubespace.Equiv.isStep`, `PaperLib.Nilspace.Cubespace.Equiv.isPreNilspace`,
  `PaperLib.Nilspace.Cubespace.Equiv.isNilspace`: transfer of $k$-step, pre-nilspace, and
  nilspace axioms along cubespace isomorphisms.
* `PaperLib.Nilspace.Subcubespace.hasRelExtensionProperty_bot`,
  `PaperLib.Nilspace.Subcubespace.HasExtensionProperty.hasRelExtensionProperty`: relative extension
  property for the empty subcubespace and downward closure from global extension.

## References

* B. Host and B. Kra, *Parallelepipeds, nilpotent groups and Gowers norms*, Bull. Soc. Math.
  France 136 (2008), no. 3, 405–437. DOI: `10.24033/bsmf.2561`.
* O. Antolín Camarena and B. Szegedy, *Nilspaces, nilmanifolds and their morphisms*, preprint
  (2010), `arXiv:1009.3825`.
* P. Candela, *Notes on nilspaces: algebraic aspects*, Discrete Anal. (2017), Paper No. 15, 59 pp.
  DOI: `10.19086/da.2419`.
* B. Host and B. Kra, *Nilpotent Structures in Ergodic Theory*, Mathematical Surveys and
  Monographs 236, AMS, 2018. DOI: `10.1090/surv/236`.
-/

public section

open PaperLib.DiscreteCube

namespace PaperLib.Nilspace

section CubespaceCore

/-- A cubespace on `X` specifies sets `cubes n ⊆ ((Fin n → Bool) → X)` closed under composition
with discrete-cube morphisms and containing all `0`-cubes. -/
@[ext]
structure Cubespace (X : Type*) where
  /-- The collection of `n`-cubes on `X` for each dimension `n : ℕ`. -/
  cubes : ∀ n : ℕ, Set ((Fin n → Bool) → X)
  /-- Closure of cube sets under right composition with discrete-cube morphisms. -/
  comp' : ∀ {m n : ℕ} {q : (Fin n → Bool) → X} (φ : DiscreteCube.Hom m n),
    q ∈ cubes n → (q ∘ φ) ∈ cubes m
  /-- Every `0`-dimensional map `{0, 1}^0 → X` is a `0`-cube. -/
  cubes_zero' : ∀ q : (Fin 0 → Bool) → X, q ∈ cubes 0

namespace Cubespace

section BasicAPI

variable {X : Type*} (C : Cubespace X)

theorem cubes_comp {m n : ℕ} (φ : DiscreteCube.Hom m n) {q : (Fin n → Bool) → X}
    (hq : q ∈ C.cubes n) : (q ∘ φ) ∈ C.cubes m :=
  C.comp' φ hq

@[simp]
theorem mem_cubes_zero (q : (Fin 0 → Bool) → X) : q ∈ C.cubes 0 :=
  C.cubes_zero' q

@[simp]
theorem const_mem_cubes (n : ℕ) (x : X) : (fun _ : Fin n → Bool ↦ x) ∈ C.cubes n := by
  have h0 : (fun _ : Fin 0 → Bool ↦ x) ∈ C.cubes 0 := C.mem_cubes_zero _
  exact C.cubes_comp (DiscreteCube.Hom.const n (DiscreteCube.zero 0)) h0

theorem mem_cubes_comp_equiv {n : ℕ} (θ : CubeEquiv n) {q : (Fin n → Bool) → X} :
    (q ∘ θ) ∈ C.cubes n ↔ q ∈ C.cubes n := by
  refine ⟨fun h ↦ ?_, fun h ↦ C.cubes_comp θ.toHom h⟩
  have hcomp := C.cubes_comp θ⁻¹.toHom h
  have hfun : (q ∘ θ) ∘ θ⁻¹.toHom = q := by
    ext v
    exact congrArg q (EquivLike.right_inv θ v)
  rwa [hfun] at hcomp

theorem slice_mem_cubes {n : ℕ} {q : (Fin (n + 1) → Bool) → X} (hq : q ∈ C.cubes (n + 1))
    (b : Bool) : slice q b ∈ C.cubes n := by
  let φ : DiscreteCube.Hom n (n + 1) :=
    ⟨fun v ↦ Fin.snoc v b, isMorph_iff.mpr fun j ↦ by
      rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
      · exact Or.inr ⟨i, false, fun v ↦ by simp⟩
      · exact Or.inl ⟨b, fun v ↦ by simp⟩⟩
  exact C.cubes_comp φ hq

end BasicAPI

section Morphisms

/-- A cubespace morphism from `(X, C₁)` to `(Y, C₂)` is a map `X → Y` preserving `n`-cubes
for every `n : ℕ`. -/
@[ext]
structure Hom {X Y : Type*} (C₁ : Cubespace X) (C₂ : Cubespace Y) where
  /-- Underlying map on points. -/
  toFun : X → Y
  /-- Image of every `n`-cube under `toFun` is an `n`-cube in `C₂`. -/
  map_cube' : ∀ {n : ℕ} {q : (Fin n → Bool) → X}, q ∈ C₁.cubes n → (toFun ∘ q) ∈ C₂.cubes n

instance {X Y : Type*} {C₁ : Cubespace X} {C₂ : Cubespace Y} :
    DFunLike (Hom C₁ C₂) X (fun _ ↦ Y) where
  coe := Hom.toFun
  coe_injective := fun a b h ↦ by cases a; cases b; cases h; rfl

theorem Hom.map_cube {X Y : Type*} {C₁ : Cubespace X} {C₂ : Cubespace Y} (f : Hom C₁ C₂)
    {n : ℕ} {q : (Fin n → Bool) → X} (hq : q ∈ C₁.cubes n) : (f ∘ q) ∈ C₂.cubes n :=
  f.map_cube' hq

/-- Identity cubespace morphism on `(X, C)`. -/
@[expose] def Hom.id {X : Type*} (C : Cubespace X) : Hom C C where
  toFun := _root_.id
  map_cube' h := h

@[simp, grind =]
theorem Hom.id_apply {X : Type*} (C : Cubespace X) (x : X) : Hom.id C x = x := rfl

/-- Composition of cubespace morphisms. -/
@[expose] def Hom.comp {X Y Z : Type*} {C₁ : Cubespace X} {C₂ : Cubespace Y} {C₃ : Cubespace Z}
    (g : Hom C₂ C₃) (f : Hom C₁ C₂) : Hom C₁ C₃ where
  toFun := g ∘ f
  map_cube' h := g.map_cube (f.map_cube h)

@[simp, grind =]
theorem Hom.comp_apply {X Y Z : Type*} {C₁ : Cubespace X} {C₂ : Cubespace Y} {C₃ : Cubespace Z}
    (g : Hom C₂ C₃) (f : Hom C₁ C₂) (x : X) : g.comp f x = g (f x) := rfl

/-- Constant cubespace morphism sending every point of `(X, C₁)` to `y : Y`. -/
@[expose] def Hom.const {X Y : Type*} (C₁ : Cubespace X) (C₂ : Cubespace Y) (y : Y) :
    Hom C₁ C₂ where
  toFun _ := y
  map_cube' {n} _ _ := C₂.const_mem_cubes n y

@[simp, grind =]
theorem Hom.const_apply {X Y : Type*} (C₁ : Cubespace X) (C₂ : Cubespace Y) (y : Y) (x : X) :
    Hom.const C₁ C₂ y x = y := rfl

/-- Isomorphism of cubespaces: a bijection preserving cubes in both directions. -/
@[ext]
structure Equiv {X Y : Type*} (C₁ : Cubespace X) (C₂ : Cubespace Y) extends X ≃ Y where
  /-- Forward direction preserves cubes. -/
  map_cube' : ∀ {n : ℕ} {q : (Fin n → Bool) → X}, q ∈ C₁.cubes n → (toEquiv ∘ q) ∈ C₂.cubes n
  /-- Inverse direction preserves cubes. -/
  inv_cube' : ∀ {n : ℕ} {q : (Fin n → Bool) → Y},
    q ∈ C₂.cubes n → (toEquiv.symm ∘ q) ∈ C₁.cubes n

/-- Notation for cubespace isomorphism `Cubespace.Equiv`. -/
scoped infixl:25 " ≃ᶜ " => Cubespace.Equiv

instance {X Y : Type*} {C₁ : Cubespace X} {C₂ : Cubespace Y} :
    EquivLike (C₁ ≃ᶜ C₂) X Y where
  coe e := e.toEquiv
  inv e := e.toEquiv.symm
  left_inv e := e.toEquiv.left_inv
  right_inv e := e.toEquiv.right_inv
  coe_injective' a b h _ := by
    cases a; cases b; congr 1
    exact _root_.Equiv.coe_fn_injective h

/-- Forward cubespace morphism of an equivalence. -/
@[expose] def Equiv.toHom {X Y : Type*} {C₁ : Cubespace X} {C₂ : Cubespace Y}
    (e : C₁ ≃ᶜ C₂) : Hom C₁ C₂ :=
  ⟨e, e.map_cube'⟩

@[simp]
theorem Equiv.toHom_apply {X Y : Type*} {C₁ : Cubespace X} {C₂ : Cubespace Y} (e : C₁ ≃ᶜ C₂)
    (x : X) : e.toHom x = e x := rfl

/-- Reflexivity isomorphism of a cubespace. -/
@[expose] def Equiv.refl {X : Type*} (C : Cubespace X) : C ≃ᶜ C where
  toEquiv := _root_.Equiv.refl X
  map_cube' h := h
  inv_cube' h := h

@[simp, grind =]
theorem Equiv.refl_apply {X : Type*} (C : Cubespace X) (x : X) : Equiv.refl C x = x := rfl

/-- Symmetry of a cubespace isomorphism. -/
@[expose] def Equiv.symm {X Y : Type*} {C₁ : Cubespace X} {C₂ : Cubespace Y}
    (e : C₁ ≃ᶜ C₂) : C₂ ≃ᶜ C₁ where
  toEquiv := e.toEquiv.symm
  map_cube' := e.inv_cube'
  inv_cube' := e.map_cube'

@[simp, grind =]
theorem Equiv.symm_apply {X Y : Type*} {C₁ : Cubespace X} {C₂ : Cubespace Y} (e : C₁ ≃ᶜ C₂)
    (y : Y) : e.symm y = e.toEquiv.symm y := rfl

/-- Transitivity of cubespace isomorphisms. -/
@[expose] def Equiv.trans {X Y Z : Type*} {C₁ : Cubespace X} {C₂ : Cubespace Y} {C₃ : Cubespace Z}
    (e₁ : C₁ ≃ᶜ C₂) (e₂ : C₂ ≃ᶜ C₃) : C₁ ≃ᶜ C₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_cube' {n} {q} h := by
    have heq : ⇑(e₁.toEquiv.trans e₂.toEquiv) ∘ q = e₂.toEquiv ∘ (e₁.toEquiv ∘ q) := rfl
    rw [heq]
    exact e₂.map_cube' (e₁.map_cube' h)
  inv_cube' {n} {q} h := by
    have heq : ⇑(e₁.toEquiv.trans e₂.toEquiv).symm ∘ q =
        e₁.toEquiv.symm ∘ (e₂.toEquiv.symm ∘ q) := rfl
    rw [heq]
    exact e₁.inv_cube' (e₂.inv_cube' h)

@[simp, grind =]
theorem Equiv.trans_apply {X Y Z : Type*} {C₁ : Cubespace X} {C₂ : Cubespace Y}
    {C₃ : Cubespace Z} (e₁ : C₁ ≃ᶜ C₂) (e₂ : C₂ ≃ᶜ C₃) (x : X) :
    e₁.trans e₂ x = e₂ (e₁ x) := rfl

end Morphisms

section Constructions

/-- Product cubespace `C₁ × C₂` on `X × Y`, with `(q₁, q₂) ∈ C^n(X × Y)` iff `q₁ ∈ C^n(X)` and
`q₂ ∈ C^n(Y)`. -/
@[expose] def prod {X Y : Type*} (C₁ : Cubespace X) (C₂ : Cubespace Y) : Cubespace (X × Y) where
  cubes n := {q | (Prod.fst ∘ q) ∈ C₁.cubes n ∧ (Prod.snd ∘ q) ∈ C₂.cubes n}
  comp' φ hq := ⟨C₁.cubes_comp φ hq.1, C₂.cubes_comp φ hq.2⟩
  cubes_zero' _ := ⟨C₁.mem_cubes_zero _, C₂.mem_cubes_zero _⟩

@[grind =]
theorem mem_cubes_prod_iff {X Y : Type*} {C₁ : Cubespace X} {C₂ : Cubespace Y} {n : ℕ}
    {q : (Fin n → Bool) → X × Y} :
    q ∈ (C₁.prod C₂).cubes n ↔ (Prod.fst ∘ q) ∈ C₁.cubes n ∧ (Prod.snd ∘ q) ∈ C₂.cubes n :=
  Iff.rfl

/-- First projection from a product cubespace as a cubespace morphism. -/
@[expose] def prodFst {X Y : Type*} (C₁ : Cubespace X) (C₂ : Cubespace Y) :
    Hom (C₁.prod C₂) C₁ where
  toFun := Prod.fst
  map_cube' hq := hq.1

/-- Second projection from a product cubespace as a cubespace morphism. -/
@[expose] def prodSnd {X Y : Type*} (C₁ : Cubespace X) (C₂ : Cubespace Y) :
    Hom (C₁.prod C₂) C₂ where
  toFun := Prod.snd
  map_cube' hq := hq.2

/-- Pairing of two cubespace morphisms into a product cubespace. -/
@[expose] def Hom.prodMk {Z X Y : Type*} {C₀ : Cubespace Z} {C₁ : Cubespace X} {C₂ : Cubespace Y}
    (f : Hom C₀ C₁) (g : Hom C₀ C₂) : Hom C₀ (C₁.prod C₂) where
  toFun z := (f z, g z)
  map_cube' hq := ⟨f.map_cube hq, g.map_cube hq⟩

/-- Quotient cubespace `C / r` obtained by projecting cubes along `Quot.mk r`. -/
@[expose] def quotient {X : Type*} (C : Cubespace X) (r : X → X → Prop) : Cubespace (Quot r) where
  cubes n := {q | ∃ q₀ ∈ C.cubes n, Quot.mk r ∘ q₀ = q}
  comp' φ := fun ⟨q₀, hq₀, h⟩ ↦ ⟨q₀ ∘ φ, C.cubes_comp φ hq₀, by funext v; simp [← h]⟩
  cubes_zero' q := ⟨fun _ ↦ Quot.out (q (zero 0)), C.mem_cubes_zero _, by
    funext v
    have hv : v = zero 0 := funext fun i ↦ Fin.elim0 i
    subst hv
    simp⟩

@[grind =]
theorem mem_cubes_quotient_iff {X : Type*} {C : Cubespace X} {r : X → X → Prop} {n : ℕ}
    {q : (Fin n → Bool) → Quot r} :
    q ∈ (C.quotient r).cubes n ↔ ∃ q₀ ∈ C.cubes n, Quot.mk r ∘ q₀ = q :=
  Iff.rfl

/-- Canonical quotient map `X → Quot r` as a cubespace morphism. -/
@[expose] def quotientMk {X : Type*} (C : Cubespace X) (r : X → X → Prop) :
    Hom C (C.quotient r) where
  toFun := Quot.mk r
  map_cube' hq := ⟨_, hq, rfl⟩

/-- Quotient cubespace by a `Setoid X`. -/
@[expose] def quotientSetoid {X : Type*} (C : Cubespace X) (s : Setoid X) :
    Cubespace (Quotient s) where
  cubes n := {q | ∃ q₀ ∈ C.cubes n, Quotient.mk s ∘ q₀ = q}
  comp' φ := fun ⟨q₀, hq₀, h⟩ ↦ ⟨q₀ ∘ φ, C.cubes_comp φ hq₀, by funext v; simp [← h]⟩
  cubes_zero' q := ⟨fun _ ↦ Quotient.out (q (zero 0)), C.mem_cubes_zero _, by
    funext v
    have hv : v = zero 0 := funext fun i ↦ Fin.elim0 i
    subst hv
    simp⟩

@[grind =]
theorem mem_cubes_quotientSetoid_iff {X : Type*} {C : Cubespace X} {s : Setoid X} {n : ℕ}
    {q : (Fin n → Bool) → Quotient s} :
    q ∈ (C.quotientSetoid s).cubes n ↔ ∃ q₀ ∈ C.cubes n, Quotient.mk s ∘ q₀ = q :=
  Iff.rfl

/-- Canonical quotient map `X → Quotient s` as a cubespace morphism. -/
@[expose] def quotientSetoidMk {X : Type*} (C : Cubespace X) (s : Setoid X) :
    Hom C (C.quotientSetoid s) where
  toFun := Quotient.mk s
  map_cube' hq := ⟨_, hq, rfl⟩

/-- Point space cubespace on `Unit`. -/
@[expose] def unit : Cubespace Unit where
  cubes _ := Set.univ
  comp' _ _ := trivial
  cubes_zero' _ := trivial

/-- Induced cubespace structure on a subtype `S : Set X` obtained by restricting cubes of `C`. -/
@[expose] def induced {X : Type*} (C : Cubespace X) (S : Set X) : Cubespace S where
  cubes n := {q | (Subtype.val ∘ q) ∈ C.cubes n}
  comp' φ hq := C.cubes_comp φ hq
  cubes_zero' _ := C.mem_cubes_zero _

@[simp, grind =]
theorem mem_cubes_induced_iff {X : Type*} {C : Cubespace X} {S : Set X} {n : ℕ}
    {q : (Fin n → Bool) → S} :
    q ∈ (C.induced S).cubes n ↔ (Subtype.val ∘ q) ∈ C.cubes n :=
  Iff.rfl

end Constructions

end Cubespace

section Subcubespace

/-- A subcubespace of `(X, C)` consists of a subset `carrier : Set X` equipped with a cubespace
structure whose cubes push forward into `C`. -/
structure Subcubespace {X : Type*} (C : Cubespace X) where
  /-- Underlying subset of points. -/
  carrier : Set X
  /-- Cubespace structure on `carrier`. -/
  toCubespace : Cubespace carrier
  /-- Every cube of the subcubespace maps into a cube of `C`. -/
  mem_cubes_coe' : ∀ {n : ℕ} {q : (Fin n → Bool) → carrier},
    q ∈ toCubespace.cubes n → (Subtype.val ∘ q) ∈ C.cubes n

/-- Inclusion of a subcubespace into the ambient cubespace as a cubespace morphism. -/
@[expose] def Subcubespace.subtypeHom {X : Type*} {C : Cubespace X} (Q : Subcubespace C) :
    Cubespace.Hom Q.toCubespace C where
  toFun := Subtype.val
  map_cube' := Q.mem_cubes_coe'

/-- The full subcubespace induced by restricting `C` to `S : Set X`. -/
@[expose] def Subcubespace.induced {X : Type*} (C : Cubespace X) (S : Set X) : Subcubespace C where
  carrier := S
  toCubespace := C.induced S
  mem_cubes_coe' hq := hq

/-- The top subcubespace `(Set.univ, C)` of `C`. -/
@[expose] def Subcubespace.top {X : Type*} (C : Cubespace X) : Subcubespace C where
  carrier := Set.univ
  toCubespace := C.induced Set.univ
  mem_cubes_coe' h := h

/-- The empty subcubespace `∅` of `C`. -/
@[expose] def Subcubespace.bot {X : Type*} (C : Cubespace X) : Subcubespace C where
  carrier := ∅
  toCubespace :=
    { cubes := fun _ ↦ Set.univ
      comp' := fun _ _ ↦ trivial
      cubes_zero' := fun _ ↦ trivial }
  mem_cubes_coe' := fun {n} q _ ↦ by
    cases n with
    | zero => exact C.mem_cubes_zero _
    | succ m => exact False.elim (q (zero (m + 1))).2

end Subcubespace

namespace Cubespace

section NilspaceAxioms

variable {X : Type*}

/-- An `n`-corner on `(X, C)` (`n = m + 1`) is a map `{0, 1}^{m + 1} \ {1^{m + 1}} → X` whose
restriction to every `m`-dimensional lower facet `Fin.insertNth i false` lies in `C.cubes m`. -/
@[expose] def IsCorner (C : Cubespace X) {m : ℕ}
    (q' : {v : Fin (m + 1) → Bool // v ≠ one (m + 1)} → X) : Prop :=
  ∀ i : Fin (m + 1),
    (fun w : Fin m → Bool ↦
      q' ⟨Fin.insertNth i false w, fun h ↦ by
        have hi := congr_fun h i
        simp at hi⟩) ∈ C.cubes m

theorem isCorner_def (C : Cubespace X) {m : ℕ}
    (q' : {v : Fin (m + 1) → Bool // v ≠ one (m + 1)} → X) :
    IsCorner C q' =
      ∀ i : Fin (m + 1),
        (fun w : Fin m → Bool ↦
          q' ⟨Fin.insertNth i false w, fun h ↦ by
            have hi := congr_fun h i
            simp at hi⟩) ∈ C.cubes m :=
  rfl

/-- A cubespace is a pre-nilspace if every `(m + 1)`-corner admits a completion in
`C.cubes (m + 1)`. -/
class IsPreNilspace (C : Cubespace X) : Prop where
  /-- Corner completion axiom (without requiring ergodicity). -/
  complete : ∀ {m : ℕ} (q' : {v : Fin (m + 1) → Bool // v ≠ one (m + 1)} → X),
    IsCorner C q' →
      ∃ q ∈ C.cubes (m + 1), ∀ (v : Fin (m + 1) → Bool) (hv : v ≠ one (m + 1)), q v = q' ⟨v, hv⟩

/-- A nilspace is a pre-nilspace satisfying ergodicity (`C.cubes 1 = Set.univ`). -/
class IsNilspace (C : Cubespace X) : Prop extends IsPreNilspace C where
  /-- Every `1`-vertex map `{0, 1} → X` is a `1`-cube. -/
  ergodic : C.cubes 1 = Set.univ

theorem isNilspace_iff {C : Cubespace X} :
    IsNilspace C ↔ IsPreNilspace C ∧ C.cubes 1 = Set.univ :=
  ⟨fun h ↦ ⟨h.toIsPreNilspace, h.ergodic⟩, fun ⟨_, h2⟩ ↦ ⟨h2⟩⟩

/-- A cubespace is `k`-fold ergodic if every map `{0, 1}^k → X` is a `k`-cube. -/
class IsFoldErgodic (k : ℕ) (C : Cubespace X) : Prop where
  /-- Full cube-set axiom in dimension `k`. -/
  cubes_eq_univ : C.cubes k = Set.univ

theorem isFoldErgodic_iff {k : ℕ} {C : Cubespace X} :
    IsFoldErgodic k C ↔ C.cubes k = Set.univ :=
  ⟨fun h ↦ h.cubes_eq_univ, fun h ↦ ⟨h⟩⟩

instance (C : Cubespace X) [h : IsNilspace C] : IsFoldErgodic 1 C := ⟨h.ergodic⟩

instance (C : Cubespace X) : IsFoldErgodic 0 C := ⟨Set.eq_univ_of_forall C.mem_cubes_zero⟩

/-- If `C` is `ℓ`-fold ergodic and `m ≤ ℓ`, then `C` is `m`-fold ergodic. -/
theorem isFoldErgodic_of_le {m ℓ : ℕ} {C : Cubespace X} (hm : m ≤ ℓ)
    [hℓ : IsFoldErgodic ℓ C] : IsFoldErgodic m C := by
  refine ⟨Set.eq_univ_of_forall fun q ↦ ?_⟩
  let φ : DiscreteCube.Hom ℓ m :=
    ⟨fun v i ↦ v (Fin.castLE hm i),
      isMorph_iff.mpr fun i ↦ Or.inr ⟨Fin.castLE hm i, false, by simp⟩⟩
  let ψ : DiscreteCube.Hom m ℓ :=
    ⟨fun v j ↦ if hj : j.1 < m then v ⟨j.1, hj⟩ else false, isMorph_iff.mpr fun j ↦ by
      by_cases hj : j.1 < m
      · exact Or.inr ⟨⟨j.1, hj⟩, false, fun v ↦ by simp [hj]⟩
      · exact Or.inl ⟨false, fun v ↦ by simp [hj]⟩⟩
  have hcomp : (q ∘ φ) ∘ ψ = q := by
    ext v
    refine congrArg q (funext fun i ↦ ?_)
    simp [φ, ψ, i.isLt]
  have hq : (q ∘ φ) ∈ C.cubes ℓ := by rw [hℓ.cubes_eq_univ]; trivial
  rw [← hcomp]
  exact C.cubes_comp ψ hq

/-- A cubespace has step at most `k` (`IsStep k C`) if every `(k + 1)`-cube is uniquely determined
by its values away from `1^{k + 1}`. -/
class IsStep (k : ℕ) (C : Cubespace X) : Prop where
  /-- Uniqueness of `(k + 1)`-corner completions. -/
  unique_completion : ∀ {q₁ q₂ : (Fin (k + 1) → Bool) → X},
    q₁ ∈ C.cubes (k + 1) → q₂ ∈ C.cubes (k + 1) →
      (∀ v ≠ one (k + 1), q₁ v = q₂ v) → q₁ = q₂

/-- A `0`-step nilspace has at most one point (`Subsingleton X`). -/
theorem IsNilspace.subsingleton_of_isStep_zero (C : Cubespace X) [IsNilspace C]
    [IsStep 0 C] : Subsingleton X := by
  refine ⟨fun x y ↦ ?_⟩
  let q₁ : (Fin 1 → Bool) → X := fun _ ↦ x
  let q₂ : (Fin 1 → Bool) → X := fun v ↦ if v 0 then y else x
  have hq₁ : q₁ ∈ C.cubes 1 := C.const_mem_cubes 1 x
  have hq₂ : q₂ ∈ C.cubes 1 := by rw [IsNilspace.ergodic (C := C)]; trivial
  have hagree : ∀ v ≠ one 1, q₁ v = q₂ v := by
    intro v hv
    have hv0 : v 0 = false := by
      by_contra h
      apply hv
      ext i
      rw [Fin.eq_zero i]
      exact Bool.eq_true_of_not_eq_false h
    simp [q₁, q₂, hv0]
  have heq := IsStep.unique_completion (k := 0) (C := C) hq₁ hq₂ hagree
  simpa [q₁, q₂, one_apply] using congr_fun heq (one 1)

/-- For any cubespace morphism `e : C₁ ≃ᶜ C₂`, `k`-step transfers from `C₁` to `C₂`. -/
theorem Equiv.isStep {Y : Type*} {C₁ : Cubespace X} {C₂ : Cubespace Y} (e : C₁ ≃ᶜ C₂)
    (k : ℕ) [IsStep k C₁] : IsStep k C₂ := by
  refine ⟨fun {q₁ q₂} hq₁ hq₂ hagree ↦ ?_⟩
  have h1 : (e.symm ∘ q₁) ∈ C₁.cubes (k + 1) := e.inv_cube' hq₁
  have h2 : (e.symm ∘ q₂) ∈ C₁.cubes (k + 1) := e.inv_cube' hq₂
  have heq := IsStep.unique_completion (k := k) (C := C₁) h1 h2 fun v hv ↦
    congrArg e.symm (hagree v hv)
  ext v
  exact e.toEquiv.symm.injective (congr_fun heq v)

/-- For any cubespace isomorphism `e : C₁ ≃ᶜ C₂`, `IsPreNilspace C₁` transfers to
`IsPreNilspace C₂`. -/
theorem Equiv.isPreNilspace {Y : Type*} {C₁ : Cubespace X} {C₂ : Cubespace Y} (e : C₁ ≃ᶜ C₂)
    [IsPreNilspace C₁] : IsPreNilspace C₂ where
  complete q' hq' := by
    have hc : IsCorner C₁ (fun p ↦ e.symm (q' p)) := fun i ↦
      e.inv_cube' (hq' i)
    obtain ⟨q, hq, ha⟩ := IsPreNilspace.complete _ hc
    refine ⟨e ∘ q, e.map_cube' hq, fun v hv ↦ ?_⟩
    change e (q v) = q' ⟨v, hv⟩
    rw [ha v hv]
    exact e.toEquiv.apply_symm_apply _

/-- For any cubespace isomorphism `e : C₁ ≃ᶜ C₂`, `IsNilspace C₁` transfers to `IsNilspace C₂`. -/
theorem Equiv.isNilspace {Y : Type*} {C₁ : Cubespace X} {C₂ : Cubespace Y} (e : C₁ ≃ᶜ C₂)
    [IsNilspace C₁] : IsNilspace C₂ where
  toIsPreNilspace := e.isPreNilspace
  ergodic := Set.eq_univ_of_forall fun q ↦ by
    have hq : (e.symm ∘ q) ∈ C₁.cubes 1 := by rw [IsNilspace.ergodic (C := C₁)]; trivial
    have hq' := e.map_cube' hq
    have hfun : (e.toEquiv ∘ (e.symm ∘ q)) = q := by
      ext v
      exact e.toEquiv.apply_symm_apply (q v)
    rwa [hfun] at hq'

/-- If `C` is a nilspace, then `C.IsFactor r` holds when the quotient cubespace `C.quotient r` is
also a nilspace. -/
@[expose] def IsFactor (C : Cubespace X) (r : X → X → Prop) : Prop :=
  IsNilspace (C.quotient r)

theorem isFactor_def (C : Cubespace X) (r : X → X → Prop) :
    IsFactor C r = IsNilspace (C.quotient r) :=
  rfl

/-- The product of two pre-nilspaces is a pre-nilspace. -/
instance {Y : Type*} (C₁ : Cubespace X) (C₂ : Cubespace Y)
    [IsPreNilspace C₁] [IsPreNilspace C₂] : IsPreNilspace (C₁.prod C₂) where
  complete q' hq' := by
    have h1 : IsCorner C₁ (fun p ↦ (q' p).1) := fun i ↦ (hq' i).1
    have h2 : IsCorner C₂ (fun p ↦ (q' p).2) := fun i ↦ (hq' i).2
    obtain ⟨q₁, hq₁, ha₁⟩ := IsPreNilspace.complete _ h1
    obtain ⟨q₂, hq₂, ha₂⟩ := IsPreNilspace.complete _ h2
    refine ⟨fun v ↦ (q₁ v, q₂ v), ⟨hq₁, hq₂⟩, fun v hv ↦ ?_⟩
    ext
    · exact ha₁ v hv
    · exact ha₂ v hv

/-- The product of two nilspaces is a nilspace. -/
instance {Y : Type*} (C₁ : Cubespace X) (C₂ : Cubespace Y)
    [IsNilspace C₁] [IsNilspace C₂] : IsNilspace (C₁.prod C₂) where
  ergodic := Set.eq_univ_of_forall fun _ ↦
    ⟨by rw [IsNilspace.ergodic (C := C₁)]; trivial, by rw [IsNilspace.ergodic (C := C₂)]; trivial⟩

/-- The product of two `k`-step cubespaces is `k`-step. -/
instance {Y : Type*} (k : ℕ) (C₁ : Cubespace X) (C₂ : Cubespace Y)
    [IsStep k C₁] [IsStep k C₂] : IsStep k (C₁.prod C₂) where
  unique_completion h1 h2 hagree := by
    have heq1 := IsStep.unique_completion (k := k) (C := C₁) h1.1 h2.1
      fun v hv ↦ congrArg Prod.fst (hagree v hv)
    have heq2 := IsStep.unique_completion (k := k) (C := C₂) h1.2 h2.2
      fun v hv ↦ congrArg Prod.snd (hagree v hv)
    ext v
    · exact congr_fun heq1 v
    · exact congr_fun heq2 v

/-- The point cubespace `unit` is a `0`-step nilspace. -/
instance : IsNilspace unit where
  complete _ _ := ⟨fun _ ↦ (), trivial, fun _ _ ↦ rfl⟩
  ergodic := rfl

instance : IsStep 0 unit where
  unique_completion _ _ _ := funext fun _ ↦ rfl

end NilspaceAxioms

end Cubespace

section ExtensionProperty

universe u v

/-- A subcubespace `Q` of `(P, C)` has the extension property in `(P, C)` if for every nonempty
nilspace `(X, C_X)`, every cubespace morphism `Q → X` extends to `P → X`. -/
@[expose] def Subcubespace.HasExtensionProperty {P : Type u} {C : Cubespace P}
    (Q : Subcubespace C) : Prop :=
  ∀ {X : Type v} [Nonempty X] (C_X : Cubespace X) [Cubespace.IsNilspace C_X]
    (g' : Cubespace.Hom Q.toCubespace C_X),
    ∃ g : Cubespace.Hom C C_X, ∀ p : Q.carrier, g p.1 = g' p

/-- Relative extension property of a subcubespace `S` inside a subcubespace `Q`. -/
@[expose] def Subcubespace.HasRelExtensionProperty {P : Type u} {C : Cubespace P}
    (S Q : Subcubespace C) : Prop :=
  S.carrier ⊆ Q.carrier ∧
    ∀ {X : Type v} [Nonempty X] (C_X : Cubespace X) [Cubespace.IsNilspace C_X]
      (f : Cubespace.Hom S.toCubespace C_X),
      ∃ g : Cubespace.Hom Q.toCubespace C_X, ∀ s : S.carrier, ∀ hs : s.1 ∈ Q.carrier,
        g ⟨s.1, hs⟩ = f s

/-- The empty subcubespace has the relative extension property in any subcubespace. -/
theorem Subcubespace.hasRelExtensionProperty_bot {P : Type u} {C : Cubespace P}
    (Q : Subcubespace C) : (Subcubespace.bot C).HasRelExtensionProperty.{u, v} Q :=
  ⟨Set.empty_subset _, fun {X} _ C_X _ _ ↦
    ⟨Cubespace.Hom.const _ C_X (Classical.arbitrary X), fun s ↦ False.elim s.2⟩⟩

/-- If `S` has the extension property in `C` and `S.carrier ⊆ Q.carrier`, then `S` has the
relative extension property in `Q`. -/
theorem Subcubespace.HasExtensionProperty.hasRelExtensionProperty
    {P : Type u} {C : Cubespace P} {S Q : Subcubespace C}
    (hS : S.HasExtensionProperty.{u, v}) (hsub : S.carrier ⊆ Q.carrier) :
    S.HasRelExtensionProperty.{u, v} Q := by
  refine ⟨hsub, fun {X} _ C_X _ f ↦ ?_⟩
  obtain ⟨g, hg⟩ := hS C_X f
  refine ⟨⟨fun q ↦ g q.1, fun {n} {q} hq ↦ g.map_cube (Q.mem_cubes_coe' hq)⟩, fun s _ ↦ hg s⟩

end ExtensionProperty

end CubespaceCore

end PaperLib.Nilspace
