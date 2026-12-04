module

public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.Computability.Partrec

/-!
# Longley–Normann Computability Structures and Simulations

This module develops Longley and Normann's strict computability structures
(`PaperLib.Computability.ComputabilityStructure`), simulations (`PaperLib.Computability.Sim`)
between them, the resulting category instance on `ComputabilityStructure`, the universe of partial
functions on types (`PaperLib.Computability.sets`), the terminal computability structure
(`PaperLib.Computability.terminal`), and Kleene's first model
(`PaperLib.Computability.kleeneFirst`).

## Main definitions

- `PaperLib.Computability.ComputabilityStructure`,
  `PaperLib.Computability.ComputabilityStructure.ofId`: strict computability structure with type
  names, data types, and computable partial functions closed under identities and composition, plus
  discrete single-type structures.
- `PaperLib.Computability.TracksRel`, `PaperLib.Computability.Sim`,
  `PaperLib.Computability.Sim.Tracks`, `PaperLib.Computability.Sim.id`,
  `PaperLib.Computability.Sim.comp`: simulations with forcing and tracking relations, identity
  simulation, and composition.
- `PaperLib.Computability.instCategory`: category structure on `ComputabilityStructure` with
  simulations as morphisms.
- `PaperLib.Computability.sets`, `PaperLib.Computability.terminal`,
  `PaperLib.Computability.toTerminal`, `PaperLib.Computability.isTerminalTerminal`:
  the computability structure of types and partial functions, the terminal computability structure,
  and its terminal universal property.
- `PaperLib.Computability.kleeneFirst`: Kleene's first computability structure $K_1$ on
  $\mathbb{N}$ with partial recursive functions.

## Main results

- `PaperLib.Computability.Sim.id_comp`, `PaperLib.Computability.Sim.comp_id`,
  `PaperLib.Computability.Sim.comp_assoc`: strict monoid/category laws for simulation composition.
- `PaperLib.Computability.Sim.constOfInhabited`,
  `PaperLib.Computability.isEmpty_sim_of_empty_data`,
  `PaperLib.Computability.isEmpty_sim_terminal_ofId_empty`,
  `PaperLib.Computability.not_tracks_ofId_neq`,
  `PaperLib.Computability.not_tracks_boolNot_id`: positive and negative simulation and tracking
  witnesses.

## References

- J. Longley and D. Normann, *Higher-Order Computability*, Theory and Applications of
  Computability, Springer, 2015, DOI: 10.1007/978-3-662-47992-6, ISBN: 978-3-662-47991-9.
- J. van Oosten, *Realizability: An Introduction to its Categorical Side*, Studies in Logic and the
  Foundations of Mathematics, Elsevier, 2008, ISBN: 978-0-444-51584-1.
- P. Odifreddi, *Classical Recursion Theory: The Theory of Functions and Sets of Natural Numbers*,
  North-Holland, 1989, ISBN: 0-444-87295-7.
- R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987,
  DOI: 10.1007/978-3-662-02460-7.
- S. C. Kleene, *Introduction to Metamathematics*, North-Holland, 1952.
-/

public section

universe u v u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄

namespace PaperLib.Computability

/-- A Longley–Normann strict computability structure consists of a type of type names, a data type
for each type name, and a collection of partial computable functions closed under identities and
composition. -/
structure ComputabilityStructure : Type (max (u + 1) (v + 1)) where
  /-- Type names indexing the data types of the computability structure. -/
  Name : Type u
  /-- Data type associated with each type name. -/
  Data : Name → Type v
  /-- Set of computable partial functions from `Data s` to `Data t`. -/
  Hom : ∀ (s t : Name), Set (Data s →. Data t)
  /-- The identity partial function on `Data t` is computable. -/
  id_mem : ∀ (t : Name), PFun.id (Data t) ∈ Hom t t
  /-- Computable partial functions are closed under partial-function composition. -/
  comp_mem : ∀ {r s t : Name} {f : Data r →. Data s} {g : Data s →. Data t},
    f ∈ Hom r s → g ∈ Hom s t → g.comp f ∈ Hom r t

namespace ComputabilityStructure

/-- Membership of the identity partial function in `C.Hom t t`. -/
theorem hom_id (C : ComputabilityStructure.{u, v}) (t : C.Name) :
    PFun.id (C.Data t) ∈ C.Hom t t :=
  C.id_mem t

/-- Closure of `C.Hom` under `PFun.comp`. -/
theorem hom_comp (C : ComputabilityStructure.{u, v}) {r s t : C.Name}
    {f : C.Data r →. C.Data s} {g : C.Data s →. C.Data t}
    (hf : f ∈ C.Hom r s) (hg : g ∈ C.Hom s t) :
    g.comp f ∈ C.Hom r t :=
  C.comp_mem hf hg

/-- Extensionality for strict computability structures with equal type names, data families,
and computable function sets. -/
theorem ext' {C D : ComputabilityStructure.{u, v}} (hName : C.Name = D.Name)
    (hData : HEq C.Data D.Data) (hHom : HEq C.Hom D.Hom) : C = D := by
  cases C with
  | mk N₁ D₁ H₁ _ _ =>
    cases D with
    | mk N₂ D₂ H₂ _ _ =>
      dsimp at hName hData hHom
      subst hName
      cases eq_of_heq hData
      cases eq_of_heq hHom
      rfl

/-- Discrete single-type computability structure on a carrier type `α` whose only computable
partial function is `PFun.id α`. -/
@[expose]
def ofId (α : Type v) : ComputabilityStructure.{u, v} where
  Name := PUnit.{u + 1}
  Data _ := α
  Hom _ _ := {PFun.id α}
  id_mem _ := rfl
  comp_mem {_ _ _ _ _} hf hg := by
    rw [Set.mem_singleton_iff.mp hf, Set.mem_singleton_iff.mp hg]
    simp

@[simp]
theorem ofId_data (α : Type v) (t : (ofId.{u, v} α).Name) : (ofId.{u, v} α).Data t = α :=
  rfl

@[simp]
theorem mem_ofId_hom (α : Type v) (s t : (ofId.{u, v} α).Name) (f : α →. α) :
    f ∈ (ofId.{u, v} α).Hom s t ↔ f = PFun.id α :=
  Iff.rfl

end ComputabilityStructure

/-- Tracking predicate between a partial function `f' : D.Data (toFun s) →. D.Data (toFun t)` and
`f : C.Data s →. C.Data t` with respect to type-name assignment `toFun` and forcing relations
`forcing`: whenever `f x` yields `z` and `y` forces `x`, `f' y` yields some `w` forcing `z`. -/
@[expose]
def TracksRel {C : ComputabilityStructure.{u₁, v₁}} {D : ComputabilityStructure.{u₂, v₂}}
    (toFun : C.Name → D.Name) (forcing : ∀ (t : C.Name), D.Data (toFun t) → C.Data t → Prop)
    {s t : C.Name} (f' : D.Data (toFun s) →. D.Data (toFun t)) (f : C.Data s →. C.Data t) :
    Prop :=
  ∀ ⦃x : C.Data s⦄ ⦃y : D.Data (toFun s)⦄ ⦃z : C.Data t⦄,
    z ∈ f x → forcing s y x → ∃ w ∈ f' y, forcing t w z

/-- Equivalence between `TracksRel` and its explicit domain-and-evaluation formulation: for every
`x ∈ f.Dom` and `y` forcing `x`, one has `y ∈ f'.Dom` and `f'.fn y _` forces `f.fn x _`. -/
theorem tracksRel_iff_dom {C : ComputabilityStructure.{u₁, v₁}}
    {D : ComputabilityStructure.{u₂, v₂}}
    {toFun : C.Name → D.Name}
    {forcing : ∀ (t : C.Name), D.Data (toFun t) → C.Data t → Prop}
    {s t : C.Name} {f' : D.Data (toFun s) →. D.Data (toFun t)} {f : C.Data s →. C.Data t} :
    TracksRel toFun forcing f' f ↔
      ∀ (x : C.Data s) (y : D.Data (toFun s)) (hx : x ∈ f.Dom),
        forcing s y x → ∃ hy : y ∈ f'.Dom, forcing t (f'.fn y hy) (f.fn x hx) := by
  constructor
  · intro htr x y hx hyx
    rcases htr (Part.get_mem hx) hyx with ⟨w, hw, hwt⟩
    have hy : y ∈ f'.Dom := (PFun.mem_dom f' y).2 ⟨w, hw⟩
    refine ⟨hy, ?_⟩
    have hget : (f' y).get hy = w := Part.get_eq_of_mem hw hy
    simpa [PFun.fn_apply, hget] using hwt
  · intro h x y z hzx hyx
    have hx : x ∈ f.Dom := (PFun.mem_dom f x).2 ⟨z, hzx⟩
    rcases h x y hx hyx with ⟨hy, hfn⟩
    refine ⟨f'.fn y hy, Part.get_mem hy, ?_⟩
    have hget : (f x).get hx = z := Part.get_eq_of_mem hzx hx
    simpa [PFun.fn_apply, hget] using hfn

/-- A Longley–Normann simulation `C ⟶ D` consists of a map on type names and forcing relations
such that every datum in `C` is forced by some datum in `D` and every computable function in `C`
is tracked by a computable function in `D`. -/
structure Sim (C : ComputabilityStructure.{u₁, v₁}) (D : ComputabilityStructure.{u₂, v₂}) where
  /-- Assignment of type names in `D` to type names in `C`. -/
  toFun : C.Name → D.Name
  /-- Forcing relation relating realizers in `D.Data (toFun t)` to elements of `C.Data t`. -/
  forcingRel : ∀ (t : C.Name), Set (D.Data (toFun t) × C.Data t)
  /-- Every datum in `C.Data t` is forced by at least one realizer in `D.Data (toFun t)`. -/
  exists_forcing : ∀ (t : C.Name) (x : C.Data t), ∃ y : D.Data (toFun t), (y, x) ∈ forcingRel t
  /-- Every computable function in `C.Hom s t` is tracked by some computable function in
  `D.Hom (toFun s) (toFun t)`. -/
  exists_track : ∀ {s t : C.Name} {f : C.Data s →. C.Data t},
    f ∈ C.Hom s t → ∃ f' ∈ D.Hom (toFun s) (toFun t),
      TracksRel toFun (fun t y x => (y, x) ∈ forcingRel t) f' f

namespace Sim

/-- `γ.forcing t y x` holds when `y : D.Data (γ.toFun t)` forces `x : C.Data t`, i.e.,
`(y, x) ∈ γ.forcingRel t`. -/
@[expose]
def forcing {C : ComputabilityStructure.{u₁, v₁}} {D : ComputabilityStructure.{u₂, v₂}}
    (γ : Sim C D) (t : C.Name) (y : D.Data (γ.toFun t)) (x : C.Data t) : Prop :=
  (y, x) ∈ γ.forcingRel t

/-- Membership in `γ.forcingRel t` unfolds to `γ.forcing t y x`. -/
@[simp]
theorem mem_forcingRel_iff {C : ComputabilityStructure.{u₁, v₁}}
    {D : ComputabilityStructure.{u₂, v₂}} (γ : Sim C D) (t : C.Name)
    (y : D.Data (γ.toFun t)) (x : C.Data t) :
    (y, x) ∈ γ.forcingRel t ↔ γ.forcing t y x :=
  Iff.rfl

/-- `γ.Tracks f' f` holds when `f'` tracks `f` along the simulation `γ`. -/
@[expose]
def Tracks {C : ComputabilityStructure.{u₁, v₁}} {D : ComputabilityStructure.{u₂, v₂}}
    (γ : Sim C D) {s t : C.Name} (f' : D.Data (γ.toFun s) →. D.Data (γ.toFun t))
    (f : C.Data s →. C.Data t) : Prop :=
  TracksRel γ.toFun γ.forcing f' f

/-- Definitional unfolding lemma for `Sim.Tracks`. -/
theorem tracks_def {C : ComputabilityStructure.{u₁, v₁}} {D : ComputabilityStructure.{u₂, v₂}}
    (γ : Sim C D) {s t : C.Name} {f' : D.Data (γ.toFun s) →. D.Data (γ.toFun t)}
    {f : C.Data s →. C.Data t} :
    γ.Tracks f' f ↔
      ∀ ⦃x : C.Data s⦄ ⦃y : D.Data (γ.toFun s)⦄ ⦃z : C.Data t⦄,
        z ∈ f x → γ.forcing s y x → ∃ w ∈ f' y, γ.forcing t w z :=
  Iff.rfl

/-- Domain-and-evaluation characterization of `Sim.Tracks`. -/
theorem tracks_iff_dom {C : ComputabilityStructure.{u₁, v₁}}
    {D : ComputabilityStructure.{u₂, v₂}}
    (γ : Sim C D) {s t : C.Name} {f' : D.Data (γ.toFun s) →. D.Data (γ.toFun t)}
    {f : C.Data s →. C.Data t} :
    γ.Tracks f' f ↔
      ∀ (x : C.Data s) (y : D.Data (γ.toFun s)) (hx : x ∈ f.Dom),
        γ.forcing s y x → ∃ hy : y ∈ f'.Dom, γ.forcing t (f'.fn y hy) (f.fn x hx) :=
  tracksRel_iff_dom

/-- `PFun.id` tracks `PFun.id` along any simulation. -/
theorem tracks_id {C : ComputabilityStructure.{u₁, v₁}} {D : ComputabilityStructure.{u₂, v₂}}
    (γ : Sim C D) (t : C.Name) :
    γ.Tracks (PFun.id (D.Data (γ.toFun t))) (PFun.id (C.Data t)) := by
  intro x y z hzx hyx
  have hzx' : z = x := Part.mem_some_iff.mp (show z ∈ Part.some x from hzx)
  subst hzx'
  exact ⟨y, Part.mem_some y, hyx⟩

/-- Tracking is closed under composition of partial functions. -/
theorem tracks_comp {C : ComputabilityStructure.{u₁, v₁}} {D : ComputabilityStructure.{u₂, v₂}}
    (γ : Sim C D) {r s t : C.Name}
    {f : C.Data r →. C.Data s} {g : C.Data s →. C.Data t}
    {f' : D.Data (γ.toFun r) →. D.Data (γ.toFun s)}
    {g' : D.Data (γ.toFun s) →. D.Data (γ.toFun t)}
    (hf : γ.Tracks f' f) (hg : γ.Tracks g' g) :
    γ.Tracks (g'.comp f') (g.comp f) := by
  intro x y z hzx hyx
  rcases Part.mem_bind_iff.mp hzx with ⟨u, hux, hzu⟩
  rcases hf hux hyx with ⟨v, hvy, hvu⟩
  rcases hg hzu hvu with ⟨w, hwu, hwt⟩
  exact ⟨w, Part.mem_bind_iff.mpr ⟨v, hvy, hwu⟩, hwt⟩

/-- Extensionality for simulations whose underlying type-name maps agree propositionally. -/
theorem ext' {C : ComputabilityStructure.{u₁, v₁}} {D : ComputabilityStructure.{u₂, v₂}}
    {γ δ : Sim C D} (hfun : γ.toFun = δ.toFun)
    (hforce : ∀ (t : C.Name) (y : D.Data (γ.toFun t)) (x : C.Data t),
      γ.forcing t y x ↔ δ.forcing t (hfun ▸ y) x) :
    γ = δ := by
  cases γ with
  | mk f₁ rel₁ hf₁ ht₁ =>
    cases δ with
    | mk f₂ rel₂ hf₂ ht₂ =>
      dsimp at hfun hforce
      subst hfun
      have hrel : rel₁ = rel₂ := by
        funext t
        ext ⟨y, x⟩
        exact hforce t y x
      subst hrel
      rfl

/-- Extensionality for simulations with pointwise equal type-name assignments. -/
theorem ext_of_toFun_eq {C : ComputabilityStructure.{u₁, v₁}}
    {D : ComputabilityStructure.{u₂, v₂}} {γ δ : Sim C D}
    (hfun : ∀ t, γ.toFun t = δ.toFun t)
    (hforce : ∀ (t : C.Name) (y : D.Data (γ.toFun t)) (x : C.Data t),
      γ.forcing t y x ↔ δ.forcing t (cast (congrArg D.Data (hfun t)) y) x) :
    γ = δ := by
  cases γ with
  | mk f₁ rel₁ hf₁ ht₁ =>
    cases δ with
    | mk f₂ rel₂ hf₂ ht₂ =>
      dsimp at hfun hforce
      have hfun' : f₁ = f₂ := funext hfun
      subst hfun'
      have hrel : rel₁ = rel₂ := by
        funext t
        ext ⟨y, x⟩
        exact hforce t y x
      subst hrel
      rfl

/-- The identity simulation `C ⟶ C` with identity type-name map and diagonal forcing relation. -/
@[expose]
def id (C : ComputabilityStructure.{u, v}) : Sim C C where
  toFun := _root_.id
  forcingRel _ := {p | p.1 = p.2}
  exists_forcing _ x := ⟨x, rfl⟩
  exists_track {_ _ _} hf :=
    ⟨_, hf, fun _ y _ hzx hyx => ⟨_, (show y = _ from hyx) ▸ hzx, rfl⟩⟩

@[simp]
theorem id_toFun (C : ComputabilityStructure.{u, v}) (t : C.Name) :
    (Sim.id C).toFun t = t :=
  rfl

@[simp]
theorem id_forcing (C : ComputabilityStructure.{u, v}) (t : C.Name) (x' x : C.Data t) :
    (Sim.id C).forcing t x' x ↔ x' = x :=
  Iff.rfl

/-- Composition of simulations `γ : Sim C D` and `δ : Sim D E`, yielding `Sim C E`. -/
@[expose]
def comp {C : ComputabilityStructure.{u₁, v₁}} {D : ComputabilityStructure.{u₂, v₂}}
    {E : ComputabilityStructure.{u₃, v₃}} (δ : Sim D E) (γ : Sim C D) : Sim C E where
  toFun t := δ.toFun (γ.toFun t)
  forcingRel t :=
    {p | ∃ y : D.Data (γ.toFun t), δ.forcing (γ.toFun t) p.1 y ∧ γ.forcing t y p.2}
  exists_forcing t x := by
    rcases γ.exists_forcing t x with ⟨y, hyx⟩
    rcases δ.exists_forcing (γ.toFun t) y with ⟨z, hzy⟩
    exact ⟨z, y, hzy, hyx⟩
  exists_track {s t f} hf := by
    rcases γ.exists_track hf with ⟨f', hf', htf⟩
    rcases δ.exists_track hf' with ⟨f'', hf'', htf'⟩
    refine ⟨f'', hf'', ?_⟩
    intro x z w hwx ⟨y, hzy, hyx⟩
    rcases htf hwx hyx with ⟨v, hvy, hvw⟩
    rcases htf' hvy hzy with ⟨u, huz, huv⟩
    exact ⟨u, huz, v, huv, hvw⟩

@[simp]
theorem comp_toFun {C : ComputabilityStructure.{u₁, v₁}}
    {D : ComputabilityStructure.{u₂, v₂}} {E : ComputabilityStructure.{u₃, v₃}}
    (δ : Sim D E) (γ : Sim C D) (t : C.Name) :
    (δ.comp γ).toFun t = δ.toFun (γ.toFun t) :=
  rfl

@[simp]
theorem comp_forcing {C : ComputabilityStructure.{u₁, v₁}}
    {D : ComputabilityStructure.{u₂, v₂}} {E : ComputabilityStructure.{u₃, v₃}}
    (δ : Sim D E) (γ : Sim C D) (t : C.Name) (z : E.Data (δ.toFun (γ.toFun t)))
    (x : C.Data t) :
    (δ.comp γ).forcing t z x ↔
      ∃ y : D.Data (γ.toFun t), δ.forcing (γ.toFun t) z y ∧ γ.forcing t y x :=
  Iff.rfl

/-- Tracking lifts along composition of simulations. -/
theorem tracks_comp_sim {C : ComputabilityStructure.{u₁, v₁}}
    {D : ComputabilityStructure.{u₂, v₂}} {E : ComputabilityStructure.{u₃, v₃}}
    {δ : Sim D E} {γ : Sim C D} {s t : C.Name}
    {f : C.Data s →. C.Data t} {f' : D.Data (γ.toFun s) →. D.Data (γ.toFun t)}
    {f'' : E.Data (δ.toFun (γ.toFun s)) →. E.Data (δ.toFun (γ.toFun t))}
    (hf : γ.Tracks f' f) (hf' : δ.Tracks f'' f') :
    (δ.comp γ).Tracks f'' f := by
  intro x z w hwx ⟨y, hzy, hyx⟩
  rcases hf hwx hyx with ⟨v, hvy, hvw⟩
  rcases hf' hvy hzy with ⟨u, huz, huv⟩
  exact ⟨u, huz, v, huv, hvw⟩

@[simp]
theorem id_comp {C : ComputabilityStructure.{u₁, v₁}} {D : ComputabilityStructure.{u₂, v₂}}
    (γ : Sim C D) :
    (Sim.id D).comp γ = γ :=
  ext' rfl fun _ y _ => ⟨fun ⟨_, hy, h⟩ => (show y = _ from hy) ▸ h, fun h => ⟨_, rfl, h⟩⟩

@[simp]
theorem comp_id {C : ComputabilityStructure.{u₁, v₁}} {D : ComputabilityStructure.{u₂, v₂}}
    (γ : Sim C D) :
    γ.comp (Sim.id C) = γ :=
  ext' rfl fun _ _ x => ⟨fun ⟨_, h, hy⟩ => (show _ = x from hy) ▸ h, fun h => ⟨_, h, rfl⟩⟩

@[simp]
theorem comp_assoc {C : ComputabilityStructure.{u₁, v₁}}
    {D : ComputabilityStructure.{u₂, v₂}} {E : ComputabilityStructure.{u₃, v₃}}
    {F : ComputabilityStructure.{u₄, v₄}}
    (η : Sim E F) (δ : Sim D E) (γ : Sim C D) :
    (η.comp δ).comp γ = η.comp (δ.comp γ) := by
  refine ext' rfl fun _ _ _ => ?_
  constructor
  · rintro ⟨y, ⟨z, hwz, hzy⟩, hyx⟩
    exact ⟨z, hwz, y, hzy, hyx⟩
  · rintro ⟨z, hwz, y, hzy, hyx⟩
    exact ⟨y, ⟨z, hwz, hzy⟩, hyx⟩

end Sim

section Category

open CategoryTheory

/-- Category instance on `ComputabilityStructure.{u, v}` with simulations as morphisms. -/
instance instCategory : Category ComputabilityStructure.{u, v} where
  Hom C D := Sim C D
  id C := Sim.id C
  comp γ δ := δ.comp γ
  id_comp := Sim.comp_id
  comp_id := Sim.id_comp
  assoc γ δ η := (Sim.comp_assoc η δ γ).symm

@[simp]
theorem category_id_eq (C : ComputabilityStructure.{u, v}) :
    (𝟙 C : Sim C C) = Sim.id C :=
  rfl

@[simp]
theorem category_comp_eq {C D E : ComputabilityStructure.{u, v}} (γ : C ⟶ D) (δ : D ⟶ E) :
    (γ ≫ δ : Sim C E) = δ.comp γ :=
  rfl

end Category

/-- The canonical computability structure `sets` of all types in universe `v` and all partial
functions between them. -/
@[expose]
def sets : ComputabilityStructure.{v + 1, v} where
  Name := Type v
  Data X := X
  Hom _ _ := Set.univ
  id_mem _ := Set.mem_univ _
  comp_mem _ _ := Set.mem_univ _

@[simp]
theorem sets_name : sets.{v}.Name = Type v :=
  rfl

@[simp]
theorem sets_data (X : Type v) : sets.{v}.Data X = X :=
  rfl

@[simp]
theorem sets_hom (X Y : Type v) : sets.{v}.Hom X Y = Set.univ :=
  rfl

/-- The terminal computability structure with a unique type name, unique datum, and only the
identity computable function. -/
@[expose]
def terminal : ComputabilityStructure.{u, v} where
  Name := PUnit.{u + 1}
  Data _ := PUnit.{v + 1}
  Hom _ _ := {PFun.id PUnit.{v + 1}}
  id_mem _ := rfl
  comp_mem {_ _ _ _ _} hf hg := by
    rw [Set.mem_singleton_iff.mp hf, Set.mem_singleton_iff.mp hg]
    simp

@[simp]
theorem terminal_name : terminal.{u, v}.Name = PUnit.{u + 1} :=
  rfl

@[simp]
theorem terminal_data (t : PUnit.{u + 1}) : terminal.{u, v}.Data t = PUnit.{v + 1} :=
  rfl

@[simp]
theorem mem_terminal_hom (s t : PUnit.{u + 1}) (f : PUnit.{v + 1} →. PUnit.{v + 1}) :
    f ∈ terminal.{u, v}.Hom s t ↔ f = PFun.id PUnit.{v + 1} :=
  Iff.rfl

/-- Canonical simulation from any computability structure `C` into `terminal`. -/
@[expose]
def toTerminal (C : ComputabilityStructure.{u₁, v₁}) : Sim C terminal.{u, v} where
  toFun _ := PUnit.unit
  forcingRel _ := Set.univ
  exists_forcing _ _ := ⟨PUnit.unit, trivial⟩
  exists_track _ :=
    ⟨PFun.id PUnit.{v + 1}, rfl, fun _ _ _ _ _ => ⟨PUnit.unit, Part.mem_some _, trivial⟩⟩

/-- Uniqueness of simulations into `terminal`. -/
instance instUniqueSimToTerminal (C : ComputabilityStructure.{u₁, v₁}) :
    Unique (Sim C terminal.{u, v}) where
  default := toTerminal C
  uniq γ := by
    refine Sim.ext_of_toFun_eq (fun _ => Subsingleton.elim (α := PUnit.{u + 1}) _ _) ?_
    intro t y x
    constructor
    · intro _; trivial
    · intro _
      obtain ⟨y', hy'⟩ := γ.exists_forcing t x
      have hy : y = y' := Subsingleton.elim (α := PUnit.{v + 1}) y y'
      exact hy ▸ hy'

instance instUniqueHomToTerminal (C : ComputabilityStructure.{u, v}) :
    Unique (C ⟶ terminal.{u, v}) :=
  instUniqueSimToTerminal C

/-- `terminal` is a terminal object in the category of computability structures. -/
@[expose]
def isTerminalTerminal : CategoryTheory.Limits.IsTerminal (terminal.{u, v}) :=
  CategoryTheory.Limits.IsTerminal.ofUnique terminal.{u, v}

/-- Kleene's first computability structure $K_1$ with a single type name `0 : Fin 1`, data type
$\mathbb{N}$, and partial recursive functions $\mathbb{N} \to. \mathbb{N}$. -/
@[expose]
def kleeneFirst : ComputabilityStructure.{0, 0} where
  Name := Fin 1
  Data _ := ℕ
  Hom _ _ := {f : ℕ →. ℕ | Nat.Partrec f}
  id_mem _ := Nat.Partrec.some
  comp_mem hf hg := Nat.Partrec.comp hg hf

@[simp]
theorem kleeneFirst_name : kleeneFirst.Name = Fin 1 :=
  rfl

@[simp]
theorem kleeneFirst_data (t : Fin 1) : kleeneFirst.Data t = ℕ :=
  rfl

@[simp]
theorem mem_kleeneFirst_hom (s t : Fin 1) (f : ℕ →. ℕ) :
    f ∈ kleeneFirst.Hom s t ↔ Nat.Partrec f :=
  Iff.rfl

/-! ### Benchmark positive and negative simulation witnesses -/

/-- Any computability structure `C` simulates into any computability structure `D` having a
distinguished type name `u₀` and datum `y₀ : D.Data u₀` by collapsing every datum onto `y₀`
tracked by `PFun.id (D.Data u₀)`. -/
@[expose]
def Sim.constOfInhabited (C : ComputabilityStructure.{u₁, v₁})
    {D : ComputabilityStructure.{u₂, v₂}} (u₀ : D.Name) (y₀ : D.Data u₀) : Sim C D where
  toFun _ := u₀
  forcingRel _ := {p | p.1 = y₀}
  exists_forcing _ _ := ⟨y₀, rfl⟩
  exists_track _ :=
    ⟨PFun.id (D.Data u₀), D.id_mem u₀, fun _ _ _ _ hy => ⟨y₀, hy ▸ Part.mem_some y₀, rfl⟩⟩

/-- There is no simulation from a computability structure with an inhabited type into any
computability structure whose data types are all empty. -/
theorem isEmpty_sim_of_empty_data {C : ComputabilityStructure.{u₁, v₁}}
    {D : ComputabilityStructure.{u₂, v₂}} (t : C.Name) (x : C.Data t)
    (hD : ∀ u : D.Name, IsEmpty (D.Data u)) :
    IsEmpty (Sim C D) := by
  refine ⟨fun γ => ?_⟩
  obtain ⟨y, _⟩ := γ.exists_forcing t x
  exact (hD (γ.toFun t)).false y

/-- Concrete specialization: no simulation exists from `terminal` to `ofId Empty`. -/
theorem isEmpty_sim_terminal_ofId_empty :
    IsEmpty (Sim terminal.{0, 0} (ComputabilityStructure.ofId.{0, 0} Empty)) :=
  isEmpty_sim_of_empty_data PUnit.unit PUnit.unit fun _ => inferInstanceAs (IsEmpty Empty)

/-- With diagonal forcing on `ofId α`, `PFun.id α` fails to track any lifted map `f : α → α`
having a non-fixed point `f a ≠ a`. -/
theorem not_tracks_ofId_neq {α : Type v} (f : α → α) (a : α) (ha : f a ≠ a) :
    ¬ TracksRel (C := ComputabilityStructure.ofId.{u, v} α)
      (D := ComputabilityStructure.ofId.{u, v} α)
      _root_.id (fun _ y x => y = x)
      (s := PUnit.unit) (t := PUnit.unit) (PFun.id α) (PFun.lift f) := by
  intro htr
  have hmem : f a ∈ PFun.lift f a := Part.mem_some (f a)
  rcases htr hmem rfl with ⟨w, hwid, hw⟩
  have hwa : w = a := Part.mem_some_iff.mp (show w ∈ Part.some a from hwid)
  rw [hwa] at hw
  exact ha hw.symm

/-- Concrete negative tracking witness on `Bool`: with diagonal forcing, `PFun.id Bool` does not
track `PFun.lift Bool.not`. -/
theorem not_tracks_boolNot_id :
    ¬ TracksRel (C := ComputabilityStructure.ofId.{0, 0} Bool)
      (D := ComputabilityStructure.ofId.{0, 0} Bool)
      _root_.id (fun _ y x => y = x)
      (s := PUnit.unit) (t := PUnit.unit) (PFun.id Bool) (PFun.lift Bool.not) :=
  not_tracks_ofId_neq Bool.not false (by decide)

end PaperLib.Computability
