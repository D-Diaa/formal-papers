module

public import PaperLib.CategoryTheory.Sites.CoveringFlat.Basic

/-!
# Covering-Flat Functors and Morphisms of Sites: Separation Witnesses

This module constructs an explicit finite, `[Nontrivial]` site-theoretic separation witness over
`CategoryTheory.BoolDiscrete` and `WithTop BoolDiscrete`, proved under standard Lean axioms,
demonstrating that covering-flat morphisms of sites strictly generalize representably flat
functors:

* `CategoryTheory.discreteBoolToWithTop : Discrete Bool ⥤ WithTop BoolDiscrete` is a morphism of
  sites from `(WithTop BoolDiscrete, withTopDiscreteBoolTopology)` to
  `(Discrete Bool, GrothendieckTopology.trivial (Discrete Bool))` for a strictly intermediate
  Grothendieck topology satisfying `⊥ < withTopDiscreteBoolTopology < ⊤`,
* yet `StructuredArrow ⊤ discreteBoolToWithTop` is empty, so `discreteBoolToWithTop` is neither
  representably flat nor covering-flat for the trivial topology on `WithTop BoolDiscrete`.

## Main definitions

* `CategoryTheory.BoolDiscrete`: two-element wrapper around `Bool` equipped with the discrete
  equality partial order `a ≤ b ↔ a = b`.
* `CategoryTheory.discreteBoolToWithTop`: canonical inclusion functor
  `Discrete Bool ⥤ WithTop BoolDiscrete`.
* `CategoryTheory.withTopDiscreteBoolToTop`: canonical arrow `(b : WithTop BoolDiscrete) ⟶ ⊤`.
* `CategoryTheory.withTopDiscreteBoolTopology`: joint-covering Grothendieck topology on
  `WithTop BoolDiscrete` whose covering sieves on `⊤` are those containing both
  `withTopDiscreteBoolToTop ⟨true⟩` and `withTopDiscreteBoolToTop ⟨false⟩`, and whose only covering
  sieve on each coerced element is `⊤`.
* `CategoryTheory.withTopBoolNonTopSieve`: the covering sieve on `⊤` consisting of all morphisms
  with non-top domain.

## Main results

* `CategoryTheory.BoolDiscrete.eq_coe_of_hom`: every morphism `Y ⟶ (b : WithTop BoolDiscrete)`
  forces `Y = (b : WithTop BoolDiscrete)`.
* `CategoryTheory.instIsCoveringFlatDiscreteBoolToWithTop`,
  `CategoryTheory.coverPreserving_discreteBoolToWithTop`,
  `CategoryTheory.instIsSiteMorphismDiscreteBoolToWithTop`,
  `CategoryTheory.instIsContinuousDiscreteBoolToWithTop`: `discreteBoolToWithTop` is covering-flat,
  cover-preserving, continuous, and a morphism of sites for `withTopDiscreteBoolTopology`.
* `CategoryTheory.not_representablyFlat_discreteBoolToWithTop`,
  `CategoryTheory.not_isCoveringFlat_trivial_discreteBoolToWithTop`,
  `CategoryTheory.not_isSiteMorphism_trivial_discreteBoolToWithTop`: negative sharpness witnesses
  showing that `discreteBoolToWithTop` fails representable flatness and trivial-topology
  covering-flatness.
* `CategoryTheory.bot_lt_withTopDiscreteBoolTopology`,
  `CategoryTheory.withTopDiscreteBoolTopology_lt_top`: strict intermediate bounds
  `⊥ < withTopDiscreteBoolTopology < ⊤`.
* `CategoryTheory.exists_nontrivial_isSiteMorphism_and_not_representablyFlat`: existential
  `[Nontrivial]` separation theorem combining the positive and negative witnesses.

## Notation

This module introduces no custom notation and uses Mathlib's standard site, sieve, and order
notation (`C ⥤ D`, `WithTop`, `⊤`, `⊥`, `homOfLE`).

## Implementation notes

* Defining a dedicated `BoolDiscrete` wrapper with the discrete equality partial order avoids
  introducing a competing `Preorder.smallCategory` instance on `Discrete Bool` alongside
  `CategoryTheory.discreteCategory`.
* The `Nontrivial (Discrete Bool)` instance `instNontrivialDiscreteBool` is declared `scoped` in
  `CategoryTheory` to keep the global typeclass environment clean.

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier, *Théorie des topos et cohomologie étale des
  schémas (SGA 4)*, Exposé IV, §4.9.
* P. T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*, Vol. 1, Section C2.3.
* S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to Topos
  Theory*, Chapter VII.
* The Stacks Project Authors, *Stacks Project*, Tag 00XR (Morphisms of sites).
-/

@[expose] public section

namespace CategoryTheory

section DiscreteBoolWitness

/-- Wrapper around `Bool` equipped with the discrete equality partial order `x ≤ y ↔ x = y`.
Using a dedicated wrapper rather than a `PartialOrder` instance on `Discrete Bool` avoids creating
a competing `Preorder.smallCategory` instance alongside `CategoryTheory.discreteCategory`. -/
@[ext]
structure BoolDiscrete where
  /-- The underlying Boolean value. -/
  val : Bool
  deriving DecidableEq

/-- `BoolDiscrete` is a nontrivial type with distinct elements `⟨true⟩` and `⟨false⟩`. -/
instance instNontrivialBoolDiscrete : Nontrivial BoolDiscrete :=
  ⟨⟨⟨true⟩, ⟨false⟩, by decide⟩⟩

namespace BoolDiscrete

/-- Equality partial order on `BoolDiscrete`: `a ≤ b ↔ a = b`. -/
instance instPartialOrder : PartialOrder BoolDiscrete where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h _ := h

/-- The discrete partial order on `BoolDiscrete` coincides with equality. -/
@[simp, grind =]
lemma le_iff_eq {a b : BoolDiscrete} : a ≤ b ↔ a = b := Iff.rfl

end BoolDiscrete

/-- `Discrete Bool` is a nontrivial category with distinct objects `Discrete.mk true` and
`Discrete.mk false`. -/
scoped instance instNontrivialDiscreteBool : Nontrivial (Discrete Bool) :=
  ⟨⟨Discrete.mk true, Discrete.mk false, by decide⟩⟩

/-- `WithTop BoolDiscrete` is a nontrivial poset category. -/
instance instNontrivialWithTopBoolDiscrete : Nontrivial (WithTop BoolDiscrete) :=
  ⟨⟨((⟨true⟩ : BoolDiscrete) : WithTop BoolDiscrete), ⊤, WithTop.coe_ne_top⟩⟩

/-- The canonical inclusion functor `Discrete Bool ⥤ WithTop BoolDiscrete` sending each
`b : Discrete Bool` to `((⟨b.as⟩ : BoolDiscrete) : WithTop BoolDiscrete)`. Notice that
`StructuredArrow ⊤ discreteBoolToWithTop` is empty because `⊤` admits no morphism to any coerced
element in `WithTop BoolDiscrete`, so `discreteBoolToWithTop` is not representably flat. -/
def discreteBoolToWithTop : Discrete Bool ⥤ WithTop BoolDiscrete :=
  Discrete.functor fun b : Bool ↦ ((⟨b⟩ : BoolDiscrete) : WithTop BoolDiscrete)

/-- Definitional expansion of `discreteBoolToWithTop`. -/
lemma discreteBoolToWithTop_def :
    discreteBoolToWithTop =
      Discrete.functor (fun b : Bool ↦ ((⟨b⟩ : BoolDiscrete) : WithTop BoolDiscrete)) := rfl

/-- Object action of `discreteBoolToWithTop`. -/
@[simp, grind =]
lemma discreteBoolToWithTop_obj (b : Discrete Bool) :
    discreteBoolToWithTop.obj b = ((⟨b.as⟩ : BoolDiscrete) : WithTop BoolDiscrete) := rfl

/-- The canonical morphism `(homOfLE le_top : (b : WithTop BoolDiscrete) ⟶ ⊤)`. -/
abbrev withTopDiscreteBoolToTop (b : BoolDiscrete) :
    ((b : WithTop BoolDiscrete) ⟶ (⊤ : WithTop BoolDiscrete)) := homOfLE le_top

/-- Every morphism `Y ⟶ (b : WithTop BoolDiscrete)` in `WithTop BoolDiscrete` forces
`Y = (b : WithTop BoolDiscrete)`. -/
theorem BoolDiscrete.eq_coe_of_hom {b : BoolDiscrete} {Y : WithTop BoolDiscrete}
    (f : Y ⟶ (b : WithTop BoolDiscrete)) : Y = (b : WithTop BoolDiscrete) := by
  have hle : Y ≤ (b : WithTop BoolDiscrete) := leOfHom f
  cases Y with
  | top => exact False.elim (WithTop.not_top_le_coe b hle)
  | coe a => rw [WithTop.coe_le_coe, BoolDiscrete.le_iff_eq] at hle; rw [hle]

/-- The joint-covering Grothendieck topology on `WithTop BoolDiscrete`:
- on `⊤`, a sieve `S` is covering iff it contains both canonical arrows
  `withTopDiscreteBoolToTop ⟨true⟩` and `withTopDiscreteBoolToTop ⟨false⟩`;
- on `(b : WithTop BoolDiscrete)`, a sieve `S` is covering iff `S = ⊤`. -/
def withTopDiscreteBoolTopology : GrothendieckTopology (WithTop BoolDiscrete) where
  sieves X :=
    match X with
    | ⊤ => {S | S (withTopDiscreteBoolToTop ⟨true⟩) ∧ S (withTopDiscreteBoolToTop ⟨false⟩)}
    | (b : BoolDiscrete) => {⊤}
  top_mem' X := by cases X <;> simp
  pullback_stable' {X Y S} f hS := by
    cases X with
    | top =>
      cases Y with
      | top => rcases Subsingleton.elim f (𝟙 ⊤) with rfl; simpa using hS
      | coe b =>
        simp only [Set.mem_singleton_iff, ← Sieve.id_mem_iff_eq_top, Sieve.pullback_apply,
          Category.id_comp]
        rcases Subsingleton.elim f (withTopDiscreteBoolToTop b) with rfl
        rcases b with ⟨_ | _⟩
        · exact hS.2
        · exact hS.1
    | coe b =>
      rcases BoolDiscrete.eq_coe_of_hom f with rfl
      rcases Subsingleton.elim f (𝟙 _) with rfl
      simpa using hS
  transitive' {X S} hS R hR := by
    cases X with
    | top =>
      have htrue := hR hS.1; have hfalse := hR hS.2
      simp only [Set.mem_singleton_iff, ← Sieve.id_mem_iff_eq_top, Sieve.pullback_apply,
        Category.id_comp] at htrue hfalse
      exact ⟨htrue, hfalse⟩
    | coe b =>
      rw [Set.mem_singleton_iff, ← Sieve.id_mem_iff_eq_top] at hS; simpa using hR hS

/-- Covering criterion for `withTopDiscreteBoolTopology` on `⊤`. -/
@[simp, grind =]
lemma mem_withTopDiscreteBoolTopology_top_iff (S : Sieve (⊤ : WithTop BoolDiscrete)) :
    S ∈ withTopDiscreteBoolTopology ⊤ ↔
      S (withTopDiscreteBoolToTop ⟨true⟩) ∧ S (withTopDiscreteBoolToTop ⟨false⟩) := Iff.rfl

/-- Covering criterion for `withTopDiscreteBoolTopology` on a coerced `b : BoolDiscrete`. -/
@[simp, grind =]
lemma mem_withTopDiscreteBoolTopology_coe_iff (b : BoolDiscrete)
    (S : Sieve (b : WithTop BoolDiscrete)) :
    S ∈ withTopDiscreteBoolTopology (b : WithTop BoolDiscrete) ↔ S = ⊤ :=
  Set.mem_singleton_iff

/-- The sieve on `⊤ : WithTop BoolDiscrete` consisting of all morphisms with non-top domain. -/
def withTopBoolNonTopSieve : Sieve (⊤ : WithTop BoolDiscrete) where
  arrows Y _ := Y ≠ ⊤
  downward_closed {Y Z} _ hY g := by
    cases Y with
    | top => exact False.elim (hY rfl)
    | coe b => rw [BoolDiscrete.eq_coe_of_hom g]; exact WithTop.coe_ne_top

/-- Evaluation of `withTopBoolNonTopSieve` on any morphism into `⊤`. -/
@[simp, grind =]
theorem withTopBoolNonTopSieve_apply {Y : WithTop BoolDiscrete} (f : Y ⟶ ⊤) :
    withTopBoolNonTopSieve f ↔ Y ≠ ⊤ := Iff.rfl

/-- The non-top sieve `withTopBoolNonTopSieve` is covering for `withTopDiscreteBoolTopology`. -/
theorem withTopBoolNonTopSieve_mem :
    withTopBoolNonTopSieve ∈ withTopDiscreteBoolTopology ⊤ :=
  ⟨WithTop.coe_ne_top, WithTop.coe_ne_top⟩

/-- The inclusion `discreteBoolToWithTop : Discrete Bool ⥤ WithTop BoolDiscrete` is covering-flat
for `withTopDiscreteBoolTopology`, even though `StructuredArrow ⊤ discreteBoolToWithTop` is empty
and hence not globally cofiltered. -/
instance instIsCoveringFlatDiscreteBoolToWithTop :
    discreteBoolToWithTop.IsCoveringFlat withTopDiscreteBoolTopology where
  nonempty_mem X := by
    cases X with
    | top =>
      exact ⟨⟨StructuredArrow.mk (𝟙 (discreteBoolToWithTop.obj ⟨true⟩))⟩,
        ⟨StructuredArrow.mk (𝟙 (discreteBoolToWithTop.obj ⟨false⟩))⟩⟩
    | coe b =>
      rw [mem_withTopDiscreteBoolTopology_coe_iff]
      exact discreteBoolToWithTop.nonemptyStructuredSieve_obj ⟨b.val⟩
  cone_objs_mem {X U₁ U₂} g₁ g₂ := by
    cases X with
    | top => exact False.elim (WithTop.not_top_le_coe (⟨U₁.as⟩ : BoolDiscrete) (leOfHom g₁))
    | coe b =>
      rw [mem_withTopDiscreteBoolTopology_coe_iff, ← Sieve.id_mem_iff_eq_top,
        Functor.coneObjsStructuredSieve_apply]
      have h₁ : U₁ = ⟨b.val⟩ :=
        Discrete.ext
          (congrArg BoolDiscrete.val (WithTop.coe_inj.mp (BoolDiscrete.eq_coe_of_hom g₁)).symm)
      have h₂ : U₂ = ⟨b.val⟩ :=
        Discrete.ext
          (congrArg BoolDiscrete.val (WithTop.coe_inj.mp (BoolDiscrete.eq_coe_of_hom g₂)).symm)
      subst h₁; subst h₂
      exact ⟨⟨b.val⟩, 𝟙 _, 𝟙 _, 𝟙 _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  cone_maps_mem {X U₁ U₂} g {u₁ u₂} _ := by
    cases X with
    | top => exact False.elim (WithTop.not_top_le_coe (⟨U₁.as⟩ : BoolDiscrete) (leOfHom g))
    | coe b =>
      rw [mem_withTopDiscreteBoolTopology_coe_iff, ← Sieve.id_mem_iff_eq_top,
        Functor.coneMapsStructuredSieve_apply]
      have h₁ : U₁ = ⟨b.val⟩ :=
        Discrete.ext
          (congrArg BoolDiscrete.val (WithTop.coe_inj.mp (BoolDiscrete.eq_coe_of_hom g)).symm)
      subst h₁; rcases Subsingleton.elim u₁ u₂ with rfl
      exact ⟨⟨b.val⟩, 𝟙 _, 𝟙 _, rfl, Subsingleton.elim _ _⟩

/-- The inclusion `discreteBoolToWithTop` is cover-preserving from the trivial topology on
`Discrete Bool` to `withTopDiscreteBoolTopology`. -/
lemma coverPreserving_discreteBoolToWithTop :
    CoverPreserving (GrothendieckTopology.trivial (Discrete Bool))
      withTopDiscreteBoolTopology discreteBoolToWithTop where
  cover_preserve {U S} hS := by
    rw [GrothendieckTopology.trivial_covering] at hS; subst hS
    exact withTopDiscreteBoolTopology.covering_of_eq_top
      (Sieve.id_mem_iff_eq_top.mp ⟨U, 𝟙 U, 𝟙 _, trivial, by simp⟩)

/-- The inclusion `discreteBoolToWithTop` is a morphism of sites from
`(WithTop BoolDiscrete, withTopDiscreteBoolTopology)` to
`(Discrete Bool, GrothendieckTopology.trivial (Discrete Bool))`. -/
instance instIsSiteMorphismDiscreteBoolToWithTop :
    discreteBoolToWithTop.IsSiteMorphism
      (GrothendieckTopology.trivial (Discrete Bool)) withTopDiscreteBoolTopology :=
  Functor.IsSiteMorphism.of_coverPreserving coverPreserving_discreteBoolToWithTop

/-- Consequently, `discreteBoolToWithTop` is continuous from the trivial topology on `Discrete Bool`
to `withTopDiscreteBoolTopology`. -/
instance instIsContinuousDiscreteBoolToWithTop :
    discreteBoolToWithTop.IsContinuous
      (GrothendieckTopology.trivial (Discrete Bool)) withTopDiscreteBoolTopology :=
  inferInstance

/-- Negative `[Nontrivial]` witness: `discreteBoolToWithTop` is **not** representably flat, because
`StructuredArrow ⊤ discreteBoolToWithTop` is empty (`⊤` admits no morphism in
`WithTop BoolDiscrete` to `((⟨b.as⟩ : BoolDiscrete) : WithTop BoolDiscrete)` for any
`b : Discrete Bool`). -/
theorem not_representablyFlat_discreteBoolToWithTop :
    ¬ RepresentablyFlat discreteBoolToWithTop := by
  intro hflat
  obtain ⟨s⟩ := (RepresentablyFlat.cofiltered (F := discreteBoolToWithTop)
    (⊤ : WithTop BoolDiscrete)).nonempty
  exact WithTop.not_top_le_coe (⟨s.right.as⟩ : BoolDiscrete) (leOfHom s.hom)

/-- Negative `[Nontrivial]` witness: `discreteBoolToWithTop` is **not** covering-flat for the
trivial Grothendieck topology on `WithTop BoolDiscrete`. -/
theorem not_isCoveringFlat_trivial_discreteBoolToWithTop :
    ¬ discreteBoolToWithTop.IsCoveringFlat
        (GrothendieckTopology.trivial (WithTop BoolDiscrete)) := by
  rw [Functor.isCoveringFlat_trivial_iff_representablyFlat]
  exact not_representablyFlat_discreteBoolToWithTop

/-- Negative `[Nontrivial]` witness for `IsSiteMorphism`: `discreteBoolToWithTop` is not a morphism
of sites when `WithTop BoolDiscrete` is equipped with the trivial topology. -/
theorem not_isSiteMorphism_trivial_discreteBoolToWithTop :
    ¬ discreteBoolToWithTop.IsSiteMorphism
        (GrothendieckTopology.trivial (Discrete Bool))
        (GrothendieckTopology.trivial (WithTop BoolDiscrete)) :=
  fun h ↦ not_isCoveringFlat_trivial_discreteBoolToWithTop h.toIsCoveringFlat

/-- Also `withTopDiscreteBoolTopology` is strictly finer than the trivial topology `⊥` on
`WithTop BoolDiscrete`: the sieve `withTopBoolNonTopSieve` of non-top arrows into `⊤` is covering
without containing `𝟙 ⊤`. -/
theorem bot_lt_withTopDiscreteBoolTopology : ⊥ < withTopDiscreteBoolTopology := by
  refine lt_of_le_of_ne bot_le fun h ↦ ?_
  have hmem := withTopBoolNonTopSieve_mem
  rw [← h, GrothendieckTopology.bot_covering, ← Sieve.id_mem_iff_eq_top] at hmem
  exact (withTopBoolNonTopSieve_apply _).mp hmem rfl

/-- The joint-covering topology `withTopDiscreteBoolTopology` is strictly coarser than the discrete
topology `⊤` on `WithTop BoolDiscrete`, since the empty sieve `⊥` on `⊤` is not covering. -/
theorem withTopDiscreteBoolTopology_lt_top : withTopDiscreteBoolTopology < ⊤ := by
  refine lt_of_le_of_ne le_top fun h ↦ ?_
  have hmem : (⊥ : Sieve (⊤ : WithTop BoolDiscrete)) ∈ (⊤ : GrothendieckTopology _) ⊤ := trivial
  rw [← h, mem_withTopDiscreteBoolTopology_top_iff] at hmem
  exact hmem.1

/-- Combined `[Nontrivial]` separation witness: there exists a functor between nontrivial small
categories that is a morphism of sites (hence covering-flat and continuous) for a non-trivial,
non-discrete Grothendieck topology, yet is not representably flat. -/
theorem exists_nontrivial_isSiteMorphism_and_not_representablyFlat :
    ∃ (C D : Type) (_ : SmallCategory C) (_ : SmallCategory D)
      (_ : Nontrivial C) (_ : Nontrivial D)
      (J : GrothendieckTopology C) (K : GrothendieckTopology D) (G : C ⥤ D),
      ⊥ < K ∧ K < ⊤ ∧ G.IsSiteMorphism J K ∧ ¬ RepresentablyFlat G :=
  ⟨Discrete Bool, WithTop BoolDiscrete, inferInstance, inferInstance,
    inferInstance, inferInstance, GrothendieckTopology.trivial _,
    withTopDiscreteBoolTopology, discreteBoolToWithTop,
    bot_lt_withTopDiscreteBoolTopology, withTopDiscreteBoolTopology_lt_top,
    inferInstance, not_representablyFlat_discreteBoolToWithTop⟩

end DiscreteBoolWitness

end CategoryTheory
