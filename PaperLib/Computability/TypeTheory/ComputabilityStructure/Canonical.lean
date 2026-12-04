module

public import PaperLib.Computability.TypeTheory.ComputabilityStructure.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono

import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Canonical Category Models and Representable Simulations

This module constructs the canonical total and partial computability structures associated with a
category $\mathcal{C}$ and a covariant functor $S : \mathcal{C} \to \mathsf{Type}$
(`canonicalTotal` and `canonicalPartial`), characterizes representable and contravariant
representable simulations via left- and right-regularity (`representableSimulation` and
`contravariantRepresentableSimulation`), and identifies `sets` with
$\mathrm{CM}^{\mathrm{prt}}(\mathsf{Type}; \mathrm{id})$.

## Main definitions

- `PaperLib.Computability.canonicalTotal`: the total canonical computability structure
  $\mathrm{CM}^{\mathrm{tot}}(\mathcal{C}; S)$.
- `PaperLib.Computability.presheafPartialArrow`, `PaperLib.Computability.canonicalPartial`:
  partial arrows induced by a pullback-preserving functor $S$ and the partial canonical
  computability structure $\mathrm{CM}^{\mathrm{prt}}(\mathcal{C}; S)$.
- `PaperLib.Computability.ContravariantSim`: contravariant simulations between computability
  structures.
- `PaperLib.Computability.ComputabilityStructure.IsLeftRegular`,
  `PaperLib.Computability.ComputabilityStructure.IsRightRegular`: regularity conditions for
  representable simulations.
- `PaperLib.Computability.representableSimulation`,
  `PaperLib.Computability.contravariantRepresentableSimulation`: covariant and contravariant
  representable simulations into `sets`.
- `PaperLib.Computability.disjointPair`: discrete two-type separating computability structure.

## Main results

- `PaperLib.Computability.presheafPartialArrow_id`,
  `PaperLib.Computability.presheafPartialArrow_comp`: identity and pullback-composition laws for
  functor-induced partial arrows.
- `PaperLib.Computability.canonicalPartial_type_eq_sets`,
  `PaperLib.Computability.mem_canonicalTotal_type_hom`: strict identification of
  `canonicalPartial (Type v) (𝟭 (Type v))` with `sets.{v}` and characterization of total maps.
- `PaperLib.Computability.kleeneFirst_isLeftRegular`,
  `PaperLib.Computability.kleeneFirst_isRightRegular`,
  `PaperLib.Computability.not_isLeftRegular_disjointPair`: regularity benchmarks on $K_1$ and a
  negative witness.

## References

- J. Longley and D. Normann, *Higher-Order Computability*, Theory and Applications of
  Computability, Springer, 2015, DOI: 10.1007/978-3-662-47992-6, ISBN: 978-3-662-47991-9.
- J. van Oosten, *Realizability: An Introduction to its Categorical Side*, Studies in Logic and the
  Foundations of Mathematics, Elsevier, 2008, ISBN: 978-0-444-51584-1.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u v w u₁ v₁ u₂ v₂

namespace PaperLib.Computability

section CanonicalTotal

variable {C : Type u} [Category.{v} C] (S : C ⥤ Type w)

/-- The total canonical computability structure $\mathrm{CM}^{\mathrm{tot}}(\mathcal{C}; S)$
whose type names are the objects of $\mathcal{C}$, whose data types are $S(c)$, and whose
computable functions from $S(c_1)$ to $S(c_2)$ are lifts of $S(f)$ for morphisms
$f : c_1 \to c_2$. -/
@[expose]
def canonicalTotal (C : Type u) [Category.{v} C] (S : C ⥤ Type w) :
    ComputabilityStructure.{u, w} where
  Name := C
  Data := S.obj
  Hom c₁ c₂ := {g : S.obj c₁ →. S.obj c₂ | ∃ f : c₁ ⟶ c₂, g = PFun.lift (S.map f)}
  id_mem c := ⟨𝟙 c, by
    ext x y
    simp [PFun.coe_val]⟩
  comp_mem := by
    rintro r s t f g ⟨f₀, rfl⟩ ⟨g₀, rfl⟩
    refine ⟨f₀ ≫ g₀, ?_⟩
    rw [S.map_comp]
    exact (PFun.coe_comp ⇑(S.map g₀) ⇑(S.map f₀)).symm

@[simp]
theorem canonicalTotal_name : (canonicalTotal C S).Name = C :=
  rfl

@[simp]
theorem canonicalTotal_data (c : C) : (canonicalTotal C S).Data c = S.obj c :=
  rfl

@[simp]
theorem mem_canonicalTotal_hom {c₁ c₂ : C} (g : S.obj c₁ →. S.obj c₂) :
    g ∈ (canonicalTotal C S).Hom c₁ c₂ ↔ ∃ f : c₁ ⟶ c₂, g = PFun.lift (S.map f) :=
  Iff.rfl

end CanonicalTotal

section CanonicalPartial

variable {C : Type u} [Category.{v} C] (S : C ⥤ Type w)

/-- A pullback-preserving functor `S : C ⥤ Type w` sends every monomorphism `i : d ⟶ c` to an
injective function `S.map i`. -/
theorem map_injective_of_mono [PreservesLimitsOfShape WalkingCospan S] {d c : C} (i : d ⟶ c)
    [Mono i] : Function.Injective (S.map i) := by
  let _ : S.PreservesMonomorphisms := preservesMonomorphisms_of_preservesLimitsOfShape S
  exact (CategoryTheory.mono_iff_injective (S.map i)).mp inferInstance

/-- Partial function $S(i, f) : S(c_1) \to. S(c_2)$ induced by a span
$(i : d \to c_1, f : d \to c_2)$ via a functor $S$. When $S$ preserves pullbacks and $i$ is
monic, this computes the canonical partial-arrow map. -/
@[expose]
noncomputable def presheafPartialArrow
    {d c₁ c₂ : C} (i : d ⟶ c₁) (f : d ⟶ c₂) :
    S.obj c₁ →. S.obj c₂ :=
  fun x => ⟨∃ a : S.obj d, S.map i a = x, fun h => S.map f (Classical.choose h)⟩

@[simp]
theorem mem_presheafPartialArrow [PreservesLimitsOfShape WalkingCospan S]
    {d c₁ c₂ : C} {i : d ⟶ c₁} [Mono i] {f : d ⟶ c₂} {x : S.obj c₁} {y : S.obj c₂} :
    y ∈ presheafPartialArrow S i f x ↔ ∃ a : S.obj d, S.map i a = x ∧ S.map f a = y := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨Classical.choose h, Classical.choose_spec h, rfl⟩
  · rintro ⟨a, rfl, rfl⟩
    have h : ∃ a' : S.obj d, S.map i a' = S.map i a := ⟨a, rfl⟩
    refine ⟨h, ?_⟩
    have hinj := map_injective_of_mono S i
    exact congrArg (S.map f) (hinj (Classical.choose_spec h))

@[simp]
theorem dom_presheafPartialArrow [PreservesLimitsOfShape WalkingCospan S]
    {d c₁ c₂ : C} (i : d ⟶ c₁) [Mono i] (f : d ⟶ c₂) :
    (presheafPartialArrow S i f).Dom = Set.range (S.map i) := by
  ext x
  simp [PFun.mem_dom, Set.mem_range]

@[simp]
theorem presheafPartialArrow_id [PreservesLimitsOfShape WalkingCospan S] (c : C) :
    presheafPartialArrow S (𝟙 c) (𝟙 c) = PFun.id (S.obj c) := by
  ext x y
  simp [eq_comm]

@[simp]
theorem presheafPartialArrow_comp [HasPullbacks C] [PreservesLimitsOfShape WalkingCospan S]
    {d₁ d₂ c₁ c₂ c₃ : C} (i₁ : d₁ ⟶ c₁) [Mono i₁] (f₁ : d₁ ⟶ c₂)
    (i₂ : d₂ ⟶ c₂) [Mono i₂] (f₂ : d₂ ⟶ c₃) :
    (presheafPartialArrow S i₂ f₂).comp (presheafPartialArrow S i₁ f₁) =
      presheafPartialArrow S (pullback.fst f₁ i₂ ≫ i₁) (pullback.snd f₁ i₂ ≫ f₂) := by
  refine PFun.ext fun x y => ?_
  rw [PFun.comp_apply, mem_presheafPartialArrow]
  constructor
  · intro h
    rcases Part.mem_bind_iff.mp h with ⟨z, hz, hy⟩
    rcases (mem_presheafPartialArrow S).mp hz with ⟨a₁, ha₁, hf₁⟩
    rcases (mem_presheafPartialArrow S).mp hy with ⟨a₂, ha₂, hf₂⟩
    have hpb : IsPullback (S.map (pullback.fst f₁ i₂)) (S.map (pullback.snd f₁ i₂))
        (S.map f₁) (S.map i₂) := by
      refine ⟨⟨by rw [← S.map_comp, pullback.condition, S.map_comp]⟩, ?_⟩
      exact ⟨isLimitOfHasPullbackOfPreservesLimit S f₁ i₂⟩
    rcases Types.exists_of_isPullback hpb a₁ a₂ (hf₁.trans ha₂.symm) with ⟨w, hw₁, hw₂⟩
    refine ⟨w, ?_, ?_⟩
    · simp only [Functor.map_comp, ConcreteCategory.comp_apply, hw₁, ha₁]
    · simp only [Functor.map_comp, ConcreteCategory.comp_apply, hw₂, hf₂]
  · rintro ⟨w, hwx, hwy⟩
    refine Part.mem_bind_iff.mpr ⟨S.map f₁ (S.map (pullback.fst f₁ i₂) w),
      (mem_presheafPartialArrow S).mpr
        ⟨S.map (pullback.fst f₁ i₂) w, by simpa [Functor.map_comp] using hwx, rfl⟩,
      (mem_presheafPartialArrow S).mpr ⟨S.map (pullback.snd f₁ i₂) w, ?_, ?_⟩⟩
    · have hcond := congrArg (fun h => S.map h w) (pullback.condition (f := f₁) (g := i₂))
      simpa [Functor.map_comp] using hcond.symm
    · simpa [Functor.map_comp] using hwy

/-- The partial canonical computability structure $\mathrm{CM}^{\mathrm{prt}}(\mathcal{C}; S)$
for a category $\mathcal{C}$ with pullbacks and a pullback-preserving covariant functor
$S : \mathcal{C} \to \mathsf{Type}$. -/
@[expose]
def canonicalPartial (C : Type u) [Category.{v} C] [HasPullbacks C] (S : C ⥤ Type w)
    [PreservesLimitsOfShape WalkingCospan S] : ComputabilityStructure.{u, w} where
  Name := C
  Data := S.obj
  Hom c₁ c₂ :=
    {g : S.obj c₁ →. S.obj c₂ |
      ∃ (d : C) (i : d ⟶ c₁) (_ : Mono i) (f : d ⟶ c₂), g = presheafPartialArrow S i f}
  id_mem c := ⟨c, 𝟙 c, inferInstance, 𝟙 c, (presheafPartialArrow_id S c).symm⟩
  comp_mem := by
    rintro r s t f g ⟨d₁, i₁, hi₁, f₁, rfl⟩ ⟨d₂, i₂, hi₂, f₂, rfl⟩
    exact ⟨pullback f₁ i₂, pullback.fst f₁ i₂ ≫ i₁, inferInstance,
      pullback.snd f₁ i₂ ≫ f₂, presheafPartialArrow_comp S i₁ f₁ i₂ f₂⟩

@[simp]
theorem canonicalPartial_name [HasPullbacks C] [PreservesLimitsOfShape WalkingCospan S] :
    (canonicalPartial C S).Name = C :=
  rfl

@[simp]
theorem canonicalPartial_data [HasPullbacks C] [PreservesLimitsOfShape WalkingCospan S] (c : C) :
    (canonicalPartial C S).Data c = S.obj c :=
  rfl

theorem mem_canonicalPartial_hom [HasPullbacks C] [PreservesLimitsOfShape WalkingCospan S]
    {c₁ c₂ : C} (g : S.obj c₁ →. S.obj c₂) :
    g ∈ (canonicalPartial C S).Hom c₁ c₂ ↔
      ∃ (d : C) (i : d ⟶ c₁) (_ : Mono i) (f : d ⟶ c₂), g = presheafPartialArrow S i f :=
  Iff.rfl

end CanonicalPartial

section SetsComparison

/-- Every partial function between two types in universe `v` belongs to
`(canonicalPartial (Type v) (𝟭 (Type v))).Hom X Y`. -/
theorem canonicalPartial_type_hom_eq (X Y : Type v) :
    (canonicalPartial (Type v) (𝟭 (Type v))).Hom X Y = Set.univ := by
  refine Set.ext fun (g : X →. Y) => ⟨fun _ => trivial, fun _ => ?_⟩
  let i : ↥g.Dom ⟶ X := TypeCat.ofHom Subtype.val
  let f : ↥g.Dom ⟶ Y := TypeCat.ofHom g.asSubtype
  have hi : Mono i := (CategoryTheory.mono_iff_injective i).mpr Subtype.val_injective
  refine ⟨↥g.Dom, i, hi, f, PFun.ext fun x y => ?_⟩
  rw [mem_presheafPartialArrow]
  constructor
  · intro h
    have hx : x ∈ g.Dom := (PFun.mem_dom g x).mpr ⟨y, h⟩
    exact ⟨⟨x, hx⟩, rfl, PFun.asSubtype_eq_of_mem h hx⟩
  · rintro ⟨⟨a, ha⟩, rfl, rfl⟩
    change g.asSubtype ⟨a, ha⟩ ∈ g a
    exact Part.get_mem ha

/-- The partial canonical computability structure of the category `Type v` and identity functor is
equal to `sets.{v}`. -/
theorem canonicalPartial_type_eq_sets :
    canonicalPartial (Type v) (𝟭 (Type v)) = sets.{v} :=
  ComputabilityStructure.ext' rfl HEq.rfl <| heq_of_eq <|
    funext fun (X : Type v) => funext fun (Y : Type v) =>
      (canonicalPartial_type_hom_eq X Y).trans (sets_hom X Y).symm

/-- Computable functions in `canonicalTotal (Type v) (𝟭 (Type v))` are precisely total lifted
functions `PFun.lift f`. -/
theorem mem_canonicalTotal_type_hom (X Y : Type v) (g : X →. Y) :
    g ∈ (canonicalTotal (Type v) (𝟭 (Type v))).Hom X Y ↔ ∃ f : X → Y, g = PFun.lift f := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f, rfl⟩
  · rintro ⟨f, rfl⟩
    exact ⟨TypeCat.ofHom f, rfl⟩

end SetsComparison

section RegularityAndRepresentables

namespace ComputabilityStructure

/-- A computability structure `C` is left-regular at `t₀` when every datum `x : C.Data t` lies in
the image of some computable partial function `f ∈ C.Hom t₀ t`. -/
class IsLeftRegular (C : ComputabilityStructure.{u, v}) (t₀ : C.Name) : Prop where
  /-- Every datum at `t` is attained on `C.Data t₀` by some computable map from `t₀`. -/
  exists_reach :
    ∀ (t : C.Name) (x : C.Data t), ∃ f ∈ C.Hom t₀ t, ∃ y : C.Data t₀, x ∈ f y

/-- A computability structure `C` is right-regular at `t₀` when every datum `x : C.Data t` lies in
the domain of some computable partial function `g ∈ C.Hom t t₀`. -/
class IsRightRegular (C : ComputabilityStructure.{u, v}) (t₀ : C.Name) : Prop where
  /-- Every datum at `t` lies in the domain of some computable partial function into `t₀`. -/
  exists_dom : ∀ (t : C.Name) (x : C.Data t), ∃ g ∈ C.Hom t t₀, x ∈ g.Dom

end ComputabilityStructure

/-- Covariant representable simulation
$\boldsymbol{\gamma}_{t_0} : \mathbf{C} \simto \mathsf{Sets}$
associated to a type name `t₀` in a left-regular computability structure `C`. -/
@[expose]
def representableSimulation (C : ComputabilityStructure.{u, v}) (t₀ : C.Name)
    [C.IsLeftRegular t₀] : Sim C sets.{v} where
  toFun t := ↥(C.Hom t₀ t)
  forcingRel _ := {p | ∃ y : C.Data t₀, p.2 ∈ p.1.1 y}
  exists_forcing t x := by
    obtain ⟨f, hf, y, hy⟩ :=
      ComputabilityStructure.IsLeftRegular.exists_reach (C := C) (t₀ := t₀) t x
    exact ⟨⟨f, hf⟩, y, hy⟩
  exists_track {s t f} hf := by
    refine ⟨PFun.lift fun g => ⟨f.comp g.1, C.comp_mem g.2 hf⟩, Set.mem_univ _, ?_⟩
    intro x g z hzx ⟨y, hyx⟩
    refine ⟨⟨f.comp g.1, C.comp_mem g.2 hf⟩, Part.mem_some _, y, ?_⟩
    exact Part.mem_bind_iff.mpr ⟨x, hyx, hzx⟩

@[simp]
theorem representableSimulation_toFun (C : ComputabilityStructure.{u, v}) (t₀ : C.Name)
    [C.IsLeftRegular t₀] (t : C.Name) :
    (representableSimulation C t₀).toFun t = ↥(C.Hom t₀ t) :=
  rfl

@[simp]
theorem representableSimulation_forcing (C : ComputabilityStructure.{u, v}) (t₀ : C.Name)
    [C.IsLeftRegular t₀] (t : C.Name) (g : C.Hom t₀ t) (x : C.Data t) :
    (representableSimulation C t₀).forcing t g x ↔ ∃ y : C.Data t₀, x ∈ g.1 y :=
  Iff.rfl

/-- A contravariant simulation `C ⟶op D` assigns type names `toFun : C.Name → D.Name` and forcing
relations `forcingRel : ∀ t, Set (D.Data (toFun t) × C.Data t)` such that every datum is forced
and every computable map `f ∈ C.Hom s t` is tracked contravariantly by some
`f' ∈ D.Hom (toFun t) (toFun s)`. -/
structure ContravariantSim (C : ComputabilityStructure.{u₁, v₁})
    (D : ComputabilityStructure.{u₂, v₂}) where
  /-- Assignment of type names in `D` to type names in `C`. -/
  toFun : C.Name → D.Name
  /-- Forcing relation relating realizers in `D.Data (toFun t)` to elements of `C.Data t`. -/
  forcingRel : ∀ (t : C.Name), Set (D.Data (toFun t) × C.Data t)
  /-- Every datum in `C.Data t` is forced by at least one realizer in `D.Data (toFun t)`. -/
  exists_forcing : ∀ (t : C.Name) (x : C.Data t), ∃ y : D.Data (toFun t), (y, x) ∈ forcingRel t
  /-- Contravariant tracking: every `f ∈ C.Hom s t` has `f' ∈ D.Hom (toFun t) (toFun s)` sending
  realizers of `f x` to realizers of `x`. -/
  exists_track : ∀ {s t : C.Name} {f : C.Data s →. C.Data t},
    f ∈ C.Hom s t → ∃ f' ∈ D.Hom (toFun t) (toFun s),
      ∀ ⦃x : C.Data s⦄ ⦃y : D.Data (toFun t)⦄ ⦃z : C.Data t⦄,
        z ∈ f x → (y, z) ∈ forcingRel t → ∃ w ∈ f' y, (w, x) ∈ forcingRel s

namespace ContravariantSim

/-- `δ.forcing t y x` holds when `y : D.Data (δ.toFun t)` forces `x : C.Data t`, i.e.,
`(y, x) ∈ δ.forcingRel t`. -/
@[expose]
def forcing {C : ComputabilityStructure.{u₁, v₁}} {D : ComputabilityStructure.{u₂, v₂}}
    (δ : ContravariantSim C D) (t : C.Name) (y : D.Data (δ.toFun t)) (x : C.Data t) : Prop :=
  (y, x) ∈ δ.forcingRel t

/-- Membership in `δ.forcingRel t` unfolds to `δ.forcing t y x`. -/
@[simp]
theorem mem_forcingRel_iff {C : ComputabilityStructure.{u₁, v₁}}
    {D : ComputabilityStructure.{u₂, v₂}} (δ : ContravariantSim C D) (t : C.Name)
    (y : D.Data (δ.toFun t)) (x : C.Data t) :
    (y, x) ∈ δ.forcingRel t ↔ δ.forcing t y x :=
  Iff.rfl

end ContravariantSim

/-- Contravariant representable simulation
$\boldsymbol{\delta}_{t_0} : \mathbf{C}^{\mathrm{op}} \simto \mathsf{Sets}$
associated to a type name `t₀` in a right-regular computability structure `C`. -/
@[expose]
def contravariantRepresentableSimulation (C : ComputabilityStructure.{u, v}) (t₀ : C.Name)
    [C.IsRightRegular t₀] : ContravariantSim C sets.{v} where
  toFun t := ↥(C.Hom t t₀)
  forcingRel _ := {p | p.2 ∈ p.1.1.Dom}
  exists_forcing t x := by
    obtain ⟨g, hg, hx⟩ :=
      ComputabilityStructure.IsRightRegular.exists_dom (C := C) (t₀ := t₀) t x
    exact ⟨⟨g, hg⟩, hx⟩
  exists_track {s t f} hf := by
    refine ⟨PFun.lift fun g => ⟨g.1.comp f, C.comp_mem hf g.2⟩, Set.mem_univ _, ?_⟩
    intro x g z hzx hzg
    refine ⟨⟨g.1.comp f, C.comp_mem hf g.2⟩, Part.mem_some _, ?_⟩
    rcases (PFun.mem_dom g.1 z).mp hzg with ⟨w, hwz⟩
    exact (PFun.mem_dom (g.1.comp f) x).mpr ⟨w, Part.mem_bind_iff.mpr ⟨z, hzx, hwz⟩⟩

@[simp]
theorem contravariantRepresentableSimulation_toFun (C : ComputabilityStructure.{u, v})
    (t₀ : C.Name) [C.IsRightRegular t₀] (t : C.Name) :
    (contravariantRepresentableSimulation C t₀).toFun t = ↥(C.Hom t t₀) :=
  rfl

@[simp]
theorem contravariantRepresentableSimulation_forcing (C : ComputabilityStructure.{u, v})
    (t₀ : C.Name) [C.IsRightRegular t₀] (t : C.Name) (g : C.Hom t t₀) (x : C.Data t) :
    (contravariantRepresentableSimulation C t₀).forcing t g x ↔ x ∈ g.1.Dom :=
  Iff.rfl

/-- Kleene's first computability structure $K_1$ is left-regular at `(0 : Fin 1)` since constant
functions are partial recursive. -/
instance kleeneFirst_isLeftRegular : kleeneFirst.IsLeftRegular (0 : Fin 1) where
  exists_reach _ x := by
    let x' : ℕ := x
    refine ⟨PFun.lift (fun _ : ℕ => x'), ?_, (0 : ℕ), Part.mem_some x'⟩
    exact Partrec.nat_iff.mp (Computable.const x').partrec

/-- Kleene's first computability structure $K_1$ is right-regular at `(0 : Fin 1)` since `PFun.id ℕ`
is total and partial recursive. -/
instance kleeneFirst_isRightRegular : kleeneFirst.IsRightRegular (0 : Fin 1) where
  exists_dom _ _ := ⟨PFun.id ℕ, Nat.Partrec.some, trivial⟩

/-- Two-object discrete computability structure (`Fin 2` names, `PUnit` at `0` and `Bool` at `1`,
and only identity computable functions). -/
@[expose]
def disjointPair : ComputabilityStructure.{0, 0} where
  Name := Fin 2
  Data i := if i = 0 then PUnit else Bool
  Hom i j :=
    if h : i = j then {h ▸ PFun.id (if i = 0 then PUnit else Bool)} else ∅
  id_mem i := by simp
  comp_mem {r s t f g} hf hg := by
    by_cases hrs : r = s
    · subst hrs
      by_cases hst : r = t
      · subst hst
        simp only [dite_eq_ite, ite_true, Set.mem_singleton_iff] at hf hg ⊢
        rw [hf, hg]
        simp
      · simp [hst] at hg
    · simp [hrs] at hf

/-- `disjointPair` is not left-regular at `0` because `Hom 0 1` is empty. -/
theorem not_isLeftRegular_disjointPair : ¬ disjointPair.IsLeftRegular (0 : Fin 2) := by
  intro hreg
  obtain ⟨f, hf, _⟩ := hreg.exists_reach (1 : Fin 2) false
  simp only [disjointPair] at hf
  exact hf

end RegularityAndRepresentables

end PaperLib.Computability
