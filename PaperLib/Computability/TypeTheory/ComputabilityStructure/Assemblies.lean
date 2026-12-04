module

public import PaperLib.Computability.TypeTheory.ComputabilityStructure.Basic
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Equivalence

/-!
# Categories of Assemblies over Computability Structures

This module defines the category of assemblies `Assembly C` over a Longley–Normann computability
structure `C`, constructs the functorial assignment `assembliesFunctor` from
`ComputabilityStructure` to `Cat`, proves the equivalence `Assembly.terminalEquivType` identifying
assemblies over the terminal model `terminal` with `Type`, and provides realizability benchmarks
over `kleeneFirst`.

## Main definitions

- `PaperLib.Computability.Assembly`, `PaperLib.Computability.Assembly.Hom`,
  `PaperLib.Computability.Assembly.instCategory`: assemblies over a computability structure `C`
  and tracked morphisms between them.
- `PaperLib.Computability.Assembly.mapFunctor`, `PaperLib.Computability.assembliesFunctor`:
  functorial action of a simulation `γ : Sim C D` on assemblies, assembling into a functor into
  `Cat`.
- `PaperLib.Computability.Assembly.ofTerminalFunctor`,
  `PaperLib.Computability.Assembly.toTerminalAssembly`,
  `PaperLib.Computability.Assembly.terminalEquivType`: categorical equivalence between
  `Assembly terminal` and `Type`.
- `PaperLib.Computability.Assembly.natKleene`, `PaperLib.Computability.Assembly.natKleeneHom`:
  natural-number assembly over Kleene's first model `kleeneFirst` ($K_1$).

## Main results

- `PaperLib.Computability.Assembly.mapFunctor_id`,
  `PaperLib.Computability.Assembly.mapFunctor_comp`: strict identity and composition laws for
  `Assembly.mapFunctor`.
- `PaperLib.Computability.Assembly.not_natKleene_constZero_tracks_succ`: concrete negative
  tracking witness on `kleeneFirst` ($K_1$).

## References

- J. Longley and D. Normann, *Higher-Order Computability*, Theory and Applications of
  Computability, Springer, 2015, DOI: 10.1007/978-3-662-47992-6, ISBN: 978-3-662-47991-9.
- J. van Oosten, *Realizability: An Introduction to its Categorical Side*, Studies in Logic and the
  Foundations of Mathematics, Elsevier, 2008, ISBN: 978-0-444-51584-1.
-/

public section

open CategoryTheory

universe u v w u₁ v₁ u₂ v₂ u₃ v₃

namespace PaperLib.Computability

/-- A Longley–Normann assembly `(Carrier, name, realizesRel)` over a computability structure
`C`: every element `x : Carrier` admits at least one realizer `r : C.Data name`. -/
structure Assembly.{w', u', v'} (C : ComputabilityStructure.{u', v'}) :
    Type (max u' v' (w' + 1)) where
  /-- Underlying carrier type of elements of the assembly. -/
  Carrier : Type w'
  /-- Type name in `C` supplying the realizers. -/
  name : C.Name
  /-- Realizability relation between elements and data values in `C.Data name`. -/
  realizesRel : Set (Carrier × C.Data name)
  /-- Every element has at least one realizer. -/
  exists_realizer : ∀ x : Carrier, ∃ r : C.Data name, (x, r) ∈ realizesRel

namespace Assembly

/-- `A.realizes x r` holds when `r : C.Data A.name` realizes `x : A.Carrier`, i.e.,
`(x, r) ∈ A.realizesRel`. -/
@[expose]
def realizes {C : ComputabilityStructure.{u, v}} (A : Assembly.{w} C) (x : A.Carrier)
    (r : C.Data A.name) : Prop :=
  (x, r) ∈ A.realizesRel

/-- Membership in `A.realizesRel` unfolds to `A.realizes x r`. -/
@[simp]
theorem mem_realizesRel_iff {C : ComputabilityStructure.{u, v}} (A : Assembly.{w} C)
    (x : A.Carrier) (r : C.Data A.name) :
    (x, r) ∈ A.realizesRel ↔ A.realizes x r :=
  Iff.rfl

/-- A morphism between assemblies `A` and `B` over `C` is a function `toFun : A.Carrier → B.Carrier`
tracked by at least one computable partial function `g ∈ C.Hom A.name B.name`. -/
@[ext]
structure Hom {C : ComputabilityStructure.{u, v}} (A B : Assembly.{w} C) : Type w where
  /-- Underlying map on carrier sets. -/
  toFun : A.Carrier → B.Carrier
  /-- Existence of a computable realizer tracking `toFun`. -/
  tracked : ∃ g ∈ C.Hom A.name B.name,
    ∀ (x : A.Carrier) (r : C.Data A.name), A.realizes x r → ∃ w ∈ g r, B.realizes (toFun x) w

/-- Identity assembly morphism tracked by `PFun.id`. -/
@[expose]
def Hom.id {C : ComputabilityStructure.{u, v}} (A : Assembly.{w} C) : Hom A A where
  toFun := _root_.id
  tracked := ⟨PFun.id (C.Data A.name), C.id_mem A.name, fun _ r hr => ⟨r, Part.mem_some r, hr⟩⟩

/-- Composition of assembly morphisms, tracked by `PFun.comp`. -/
@[expose]
def Hom.comp {C : ComputabilityStructure.{u, v}} {A B D : Assembly.{w} C}
    (g : Hom B D) (f : Hom A B) : Hom A D where
  toFun := g.toFun ∘ f.toFun
  tracked := by
    rcases f.tracked with ⟨gf, hgf, htf⟩
    rcases g.tracked with ⟨gg, hgg, htg⟩
    refine ⟨gg.comp gf, C.comp_mem hgf hgg, ?_⟩
    intro x r hr
    rcases htf x r hr with ⟨v, hv, hbv⟩
    rcases htg (f.toFun x) v hbv with ⟨w, hw, hdw⟩
    exact ⟨w, Part.mem_bind_iff.mpr ⟨v, hv, hw⟩, hdw⟩

/-- Category structure on `Assembly.{w} C`. -/
instance instCategory {C : ComputabilityStructure.{u, v}} : Category (Assembly.{w} C) where
  Hom := Hom
  id := Hom.id
  comp f g := Hom.comp g f
  id_comp _ := by ext x; rfl
  comp_id _ := by ext x; rfl
  assoc _ _ _ := by ext x; rfl

@[ext]
theorem hom_ext {C : ComputabilityStructure.{u, v}} {A B : Assembly.{w} C} {f g : A ⟶ B}
    (h : f.toFun = g.toFun) : f = g :=
  Hom.ext h

@[simp]
theorem id_toFun {C : ComputabilityStructure.{u, v}} (A : Assembly.{w} C) :
    (𝟙 A : A ⟶ A).toFun = _root_.id :=
  rfl

@[simp]
theorem comp_toFun {C : ComputabilityStructure.{u, v}} {A B D : Assembly.{w} C}
    (f : A ⟶ B) (g : B ⟶ D) :
    (f ≫ g).toFun = g.toFun ∘ f.toFun :=
  rfl

/-- Extensionality for assemblies over `C` with the same carrier, type name, and realizability
predicate. -/
theorem ext' {C : ComputabilityStructure.{u, v}} {A B : Assembly.{w} C}
    (hc : A.Carrier = B.Carrier) (hn : A.name = B.name)
    (hreal : ∀ (x : A.Carrier) (r : C.Data A.name),
      A.realizes x r ↔ B.realizes (hc ▸ x) (hn ▸ r)) :
    A = B := by
  cases A with
  | mk C₁ n₁ R₁ _ =>
    cases B with
    | mk C₂ n₂ R₂ _ =>
      dsimp at hc hn hreal
      subst hc
      subst hn
      have hR : R₁ = R₂ := by
        ext ⟨x, r⟩
        exact hreal x r
      subst hR
      rfl

@[simp]
theorem eqToHom_toFun {C : ComputabilityStructure.{u, v}} {A B : Assembly.{w} C}
    (h : A = B) (x : A.Carrier) :
    (eqToHom h : A ⟶ B).toFun x = cast (congrArg Assembly.Carrier h) x := by
  subst h
  rfl

/-- Pushforward functor `Assembly C ⥤ Assembly D` induced by a simulation `γ : Sim C D`. -/
@[expose]
def mapFunctor {C : ComputabilityStructure.{u₁, v₁}} {D : ComputabilityStructure.{u₂, v₂}}
    (γ : Sim C D) : Assembly.{w} C ⥤ Assembly.{w} D where
  obj A :=
    { Carrier := A.Carrier
      name := γ.toFun A.name
      realizesRel := {p | ∃ r : C.Data A.name, γ.forcing A.name p.2 r ∧ A.realizes p.1 r}
      exists_realizer := fun x => by
        obtain ⟨r, hr⟩ := A.exists_realizer x
        obtain ⟨y, hy⟩ := γ.exists_forcing A.name r
        exact ⟨y, r, hy, hr⟩ }
  map {A B} f :=
    { toFun := f.toFun
      tracked := by
        rcases f.tracked with ⟨g, hg, htf⟩
        rcases γ.exists_track hg with ⟨g', hg', htg⟩
        refine ⟨g', hg', ?_⟩
        rintro x y ⟨r, hyr, hxr⟩
        rcases htf x r hxr with ⟨z, hzr, hbz⟩
        rcases htg hzr hyr with ⟨w, hwy, hwz⟩
        exact ⟨w, hwy, z, hwz, hbz⟩ }
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

@[simp]
theorem mapFunctor_obj_carrier {C : ComputabilityStructure.{u₁, v₁}}
    {D : ComputabilityStructure.{u₂, v₂}} (γ : Sim C D) (A : Assembly.{w} C) :
    ((mapFunctor γ).obj A).Carrier = A.Carrier :=
  rfl

@[simp]
theorem mapFunctor_obj_name {C : ComputabilityStructure.{u₁, v₁}}
    {D : ComputabilityStructure.{u₂, v₂}} (γ : Sim C D) (A : Assembly.{w} C) :
    ((mapFunctor γ).obj A).name = γ.toFun A.name :=
  rfl

@[simp]
theorem mapFunctor_map_toFun {C : ComputabilityStructure.{u₁, v₁}}
    {D : ComputabilityStructure.{u₂, v₂}} (γ : Sim C D) {A B : Assembly.{w} C} (f : A ⟶ B) :
    ((mapFunctor γ).map f).toFun = f.toFun :=
  rfl

private theorem map_eqToHom_cancel {C : ComputabilityStructure.{u, v}}
    {A A' B B' : Assembly.{w} C} (f : A ⟶ B) (g : A' ⟶ B')
    (hA : A' = A) (hB : B = B')
    (hcA : A.Carrier = A'.Carrier) (hcB : B.Carrier = B'.Carrier)
    (hfg : ∀ x : A.Carrier, g.toFun (hcA ▸ x) = hcB ▸ f.toFun x) :
    g = eqToHom hA ≫ f ≫ eqToHom hB := by
  subst hA hB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  ext x
  simpa only [Subsingleton.elim hcA rfl, Subsingleton.elim hcB rfl] using hfg x

/-- Strict identity law for `Assembly.mapFunctor`. -/
@[simp]
theorem mapFunctor_id (C : ComputabilityStructure.{u, v}) :
    mapFunctor (Sim.id C) = 𝟭 (Assembly.{w} C) := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro A
    exact ext' rfl rfl fun x r =>
      ⟨fun ⟨_, hy, hx⟩ => (show r = _ from hy) ▸ hx, fun hx => ⟨r, rfl, hx⟩⟩
  · intro A B f
    exact map_eqToHom_cancel ((𝟭 (Assembly.{w} C)).map f)
      ((mapFunctor (Sim.id C)).map f) _ _ rfl rfl fun _ => rfl

/-- Strict composition law for `Assembly.mapFunctor`. -/
@[simp]
theorem mapFunctor_comp {C : ComputabilityStructure.{u₁, v₁}}
    {D : ComputabilityStructure.{u₂, v₂}} {E : ComputabilityStructure.{u₃, v₃}}
    (γ : Sim C D) (δ : Sim D E) :
    mapFunctor (δ.comp γ) = mapFunctor γ ⋙ mapFunctor δ := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro A
    refine ext' rfl rfl fun x z => ?_
    constructor
    · rintro ⟨r, ⟨y, hzy, hyr⟩, hxr⟩
      exact ⟨y, hzy, r, hyr, hxr⟩
    · rintro ⟨y, hzy, r, hyr, hxr⟩
      exact ⟨r, ⟨y, hzy, hyr⟩, hxr⟩
  · intro A B f
    exact map_eqToHom_cancel ((mapFunctor γ ⋙ mapFunctor δ).map f)
      ((mapFunctor (δ.comp γ)).map f) _ _ rfl rfl fun _ => rfl

end Assembly

/-- Functor `ComputabilityStructure.{u, v} ⥤ Cat` sending a computability structure `C` to its
category of assemblies `Assembly.{w} C` and a simulation `γ` to `Assembly.mapFunctor γ`. -/
@[expose]
def assembliesFunctor.{w', u', v'} :
    ComputabilityStructure.{u', v'} ⥤ Cat.{w', max u' v' (w' + 1)} where
  obj C := Cat.of (Assembly.{w'} C)
  map γ := (Assembly.mapFunctor γ).toCatHom
  map_id C := Cat.ext (Assembly.mapFunctor_id C)
  map_comp γ δ := Cat.ext (Assembly.mapFunctor_comp γ δ)

@[simp]
theorem assembliesFunctor_obj (C : ComputabilityStructure.{u, v}) :
    (assembliesFunctor.{w, u, v}).obj C = Cat.of (Assembly.{w} C) :=
  rfl

@[simp]
theorem assembliesFunctor_map {C D : ComputabilityStructure.{u, v}} (γ : C ⟶ D) :
    (assembliesFunctor.{w, u, v}).map γ = (Assembly.mapFunctor γ).toCatHom :=
  rfl

namespace Assembly

/-- The forgetful functor from `Assembly terminal` to `Type w` extracts underlying carrier sets. -/
@[expose]
def ofTerminalFunctor : Assembly.{w} terminal.{u, v} ⥤ Type w where
  obj A := A.Carrier
  map f := TypeCat.ofHom f.toFun

/-- Every type `X : Type w` defines a canonical assembly over `terminal` with trivial
realizability. -/
@[expose]
def toTerminalAssembly : Type w ⥤ Assembly.{w} terminal.{u, v} where
  obj X :=
    { Carrier := X
      name := PUnit.unit
      realizesRel := Set.univ
      exists_realizer := fun _ => ⟨PUnit.unit, trivial⟩ }
  map f :=
    { toFun := f
      tracked :=
        ⟨PFun.id PUnit.{v + 1}, rfl, fun _ _ _ => ⟨PUnit.unit, Part.mem_some _, trivial⟩⟩ }

/-- Category equivalence between `Assembly.{w} terminal.{u, v}` and `Type w`. -/
@[expose]
def terminalEquivType : Assembly.{w} terminal.{u, v} ≌ Type w where
  functor := ofTerminalFunctor
  inverse := toTerminalAssembly
  unitIso := NatIso.ofComponents (fun A =>
    { hom :=
        { toFun := _root_.id
          tracked :=
            ⟨PFun.id PUnit.{v + 1}, rfl, fun _ _ _ => ⟨PUnit.unit, Part.mem_some _, trivial⟩⟩ }
      inv :=
        { toFun := _root_.id
          tracked :=
            ⟨PFun.id PUnit.{v + 1}, rfl, fun x _ _ =>
              ⟨PUnit.unit, Part.mem_some _, by
                obtain ⟨r, hr⟩ := A.exists_realizer x
                have : PUnit.unit = r := Subsingleton.elim _ _
                exact this ▸ hr⟩⟩ }
      hom_inv_id := by ext; rfl
      inv_hom_id := by ext; rfl })
    fun f => by ext; rfl
  counitIso := Iso.refl _

/-- Canonical assembly of natural numbers over Kleene's first model `kleeneFirst` where each
natural number realizes itself. -/
@[expose]
def natKleene : Assembly.{0} kleeneFirst where
  Carrier := ℕ
  name := (0 : Fin 1)
  realizesRel := {p | p.2 = p.1}
  exists_realizer n := ⟨n, rfl⟩

/-- Any computable function `ℕ → ℕ` induces an assembly morphism `natKleene ⟶ natKleene`. -/
@[expose]
def natKleeneHom (f : ℕ → ℕ) (hf : Computable f) : natKleene ⟶ natKleene where
  toFun := f
  tracked :=
    ⟨PFun.lift f, Partrec.nat_iff.mp hf.partrec, fun x _ hr =>
      ⟨f x, (show _ = x from hr) ▸ Part.mem_some (f x), rfl⟩⟩

/-- Negative tracking benchmark: with `name = 0`, `PFun.lift (fun _ => 0)` cannot track `Nat.succ`
as an assembly morphism `natKleene ⟶ natKleene`. -/
theorem not_natKleene_constZero_tracks_succ :
    ¬ ∀ (x r : ℕ), natKleene.realizes x r →
      ∃ w ∈ PFun.lift (fun _ : ℕ => (0 : ℕ)) r, natKleene.realizes (Nat.succ x) w := by
  intro h
  rcases h 0 0 rfl with ⟨w, hw0, hw1⟩
  have h0 : w = 0 := Part.mem_some_iff.mp (show w ∈ Part.some 0 from hw0)
  rw [h0] at hw1
  exact Nat.zero_ne_add_one 0 hw1

end Assembly

end PaperLib.Computability
