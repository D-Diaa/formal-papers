module

public import Mathlib.Topology.Connected.PathConnected
public import TauCeti.Topology.Constructions.DoubleAlong.Basic

/-!
# Binary Topological Adjunction Spaces

This module develops the general-topological theory of binary adjunction spaces
`PaperLib.TopologicalSpace.AdjunctionSpace A f` ($X \cup_f Y$), obtained by gluing a space $X$ to a
space $Y$ along an arbitrary subset $A \subseteq X$ and an attaching function $f \colon A \to Y$
without requiring $A$ to be closed or imposing separation axioms on $X$ or $Y$:

1. **Set-theoretic adjunction setoid, fibers, saturation, and injectivity**:
   we define the generating step relation `PaperLib.TopologicalSpace.AdjunctionStep A f` on
   `X ⊕ Y`, its equivalence closure `PaperLib.TopologicalSpace.Setoid.adjunction A f`, the quotient
   carrier `PaperLib.TopologicalSpace.AdjunctionSpace A f`, and the canonical maps
   `PaperLib.TopologicalSpace.AdjunctionSpace.mk`, `PaperLib.TopologicalSpace.AdjunctionSpace.inl`,
   and `PaperLib.TopologicalSpace.AdjunctionSpace.inr`, together with explicit equivalence
   characterizations, the four point-fiber formulas, cross-preimage saturation identities,
   unconditional injectivity of `inr`, and the sharp injectivity equivalence
   `PaperLib.TopologicalSpace.AdjunctionSpace.injective_inl_iff`
   (`Injective (inl A f) ↔ Injective f`).
2. **Adjunction topology, universal pushout descent, and structural homeomorphisms**:
   we equip `PaperLib.TopologicalSpace.AdjunctionSpace A f` with the quotient topology of `X ⊕ Y`,
   establish the open-set and closed-set preimage criteria
   (`PaperLib.TopologicalSpace.AdjunctionSpace.isOpen_iff`,
   `PaperLib.TopologicalSpace.AdjunctionSpace.isClosed_iff`), prove universal pushout descent
   (`PaperLib.TopologicalSpace.AdjunctionSpace.desc`,
   `PaperLib.TopologicalSpace.AdjunctionSpace.descContinuousMap`,
   `PaperLib.TopologicalSpace.AdjunctionSpace.existsUnique_continuousMap`,
   `PaperLib.TopologicalSpace.AdjunctionSpace.existsUnique_continuous`), and construct canonical
   homeomorphisms `AdjunctionSpace (∅ : Set X) f ≃ₜ X ⊕ Y`
   (`PaperLib.TopologicalSpace.AdjunctionSpace.emptyHomeomorph`,
   `PaperLib.TopologicalSpace.AdjunctionSpace.emptyHomeomorphOfEqEmpty`) and
   `AdjunctionSpace A Subtype.val ≃ₜ TauCeti.DoubleAlong A`
   (`PaperLib.TopologicalSpace.AdjunctionSpace.doubleAlongHomeomorph`).
3. **Openness and topological embedding theorems for canonical maps**:
   we prove openness of `inr` when `f` is continuous and `A` is open
   (`PaperLib.TopologicalSpace.AdjunctionSpace.isOpenMap_inr`), openness of `inl` both under
   `Continuous f`, `IsOpen A`, `IsOpenMap f`
   (`PaperLib.TopologicalSpace.AdjunctionSpace.isOpenMap_inl_of_isOpen`) and unconditionally on `A`
   under `Injective f` and `IsOpenMap f`
   (`PaperLib.TopologicalSpace.AdjunctionSpace.isOpenMap_inl`), unconditional topological embedding
   of `inr` whenever `f` is continuous
   (`PaperLib.TopologicalSpace.AdjunctionSpace.isEmbedding_inr`) with sharp open/closed upgrades
   (`PaperLib.TopologicalSpace.AdjunctionSpace.isOpenEmbedding_inr`,
   `PaperLib.TopologicalSpace.AdjunctionSpace.isClosedEmbedding_inr`), open-complement embedding of
   `inl` for closed `A`
   (`PaperLib.TopologicalSpace.AdjunctionSpace.isOpenEmbedding_domRestrict_inl_compl`), and
   open/topological embedding of `inl` under `Injective f` and `IsOpenMap f`
   (`PaperLib.TopologicalSpace.AdjunctionSpace.isOpenEmbedding_inl`,
   `PaperLib.TopologicalSpace.AdjunctionSpace.isEmbedding_inl`,
   `PaperLib.TopologicalSpace.AdjunctionSpace.isOpenEmbedding_inl_and_inr`).
4. **Preservation of bases, connectedness, compactness, `T₁` separation, and real-line witnesses**:
   we prove union-of-images basis preservation under open canonical maps
   (`PaperLib.TopologicalSpace.AdjunctionSpace.isTopologicalBasis_union_image`) and
   second-countability transfer
   (`PaperLib.TopologicalSpace.AdjunctionSpace.secondCountableTopology`), sharp connectedness and
   path-connectedness preservation (`PaperLib.TopologicalSpace.AdjunctionSpace.connectedSpace`,
   `PaperLib.TopologicalSpace.AdjunctionSpace.pathConnectedSpace`,
   `PaperLib.TopologicalSpace.AdjunctionSpace.connectedSpace_iff`,
   `PaperLib.TopologicalSpace.AdjunctionSpace.pathConnectedSpace_iff`), compactness inheritance
   (`PaperLib.TopologicalSpace.AdjunctionSpace.instCompactSpace`,
   `PaperLib.TopologicalSpace.AdjunctionSpace.compactSpace`), `T₁` preservation for finite-fiber
   and injective attaching maps (`PaperLib.TopologicalSpace.AdjunctionSpace.t1Space_of_injective`),
   and concrete nontrivial witnesses on `ℝ` (the line with two origins glued along `Set.Iio (0 : ℝ)`
   and non-injectivity of `inl` when collapsing `Set.Ioo (0 : ℝ) 1` to `0`).

## Main declarations

* `PaperLib.TopologicalSpace.AdjunctionStep`, `PaperLib.TopologicalSpace.Setoid.adjunction`,
  `PaperLib.TopologicalSpace.Setoid.adjunction_r_iff`, `PaperLib.TopologicalSpace.AdjunctionSpace`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.mk`, `PaperLib.TopologicalSpace.AdjunctionSpace.inl`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.inr`: set-theoretic adjunction relation, setoid,
  quotient carrier, and canonical maps.
* `PaperLib.TopologicalSpace.AdjunctionSpace.inl_eq_inl_iff`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.inl_eq_inr_iff`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.inr_eq_inl_iff`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.inr_eq_inr_iff`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.inl_coe_eq_inr`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.preimage_mk_inl_of_notMem`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.preimage_mk_inr_of_notMem_range`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.preimage_mk_inl_of_mem`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.preimage_mk_inr_of_mem_range`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.preimage_inl_image_inr`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.preimage_inr_image_inl`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.preimage_inl_image_inl`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.preimage_inr_image_inr`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.injective_inr`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.injective_inl_iff`: equivalence classes, fibers,
  saturation, and injectivity.
* `PaperLib.TopologicalSpace.AdjunctionSpace.instTopologicalSpace`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.isQuotientMap_mk`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.isOpen_iff`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.isClosed_iff`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.desc`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.descContinuousMap`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.hom_ext`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.existsUnique_continuousMap`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.existsUnique_continuous`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.emptyHomeomorph`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.emptyHomeomorphOfEqEmpty`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.doubleAlongHomeomorph`: quotient topology, universal
  pushout property, and empty-locus / topological-double homeomorphisms.
* `PaperLib.TopologicalSpace.AdjunctionSpace.isOpenMap_inr`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.isOpenMap_inl_of_isOpen`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.isOpenMap_inl`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.isEmbedding_inr`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.isOpenEmbedding_inr`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.isClosedEmbedding_inr`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.isOpenEmbedding_domRestrict_inl_compl`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.isOpenEmbedding_inl`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.isEmbedding_inl`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.isOpenEmbedding_inl_and_inr`: openness and topological
  embeddings of the canonical maps.
* `PaperLib.TopologicalSpace.AdjunctionSpace.isTopologicalBasis_union_image`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.secondCountableTopology`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.connectedSpace`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.connectedSpace_iff`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.pathConnectedSpace`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.pathConnectedSpace_iff`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.instCompactSpace`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.compactSpace`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.t1Space_of_finite_fibers`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.t1Space_of_injective`: preservation of topological
  bases, second countability, connectedness, path-connectedness, compactness, and `T₁` separation.
* `PaperLib.TopologicalSpace.AdjunctionSpace.not_t2Space_Iio_zero`,
  `PaperLib.TopologicalSpace.AdjunctionSpace.not_injective_inl_const_Ioo_zero_one`:
  domain-authentic nontrivial witnesses over `ℝ`.
-/

public section

open ContinuousMap Filter Function Set Topology TopologicalSpace

namespace PaperLib.TopologicalSpace

/-! ### Part 1: Set-theoretic adjunction relation, setoid, and quotient carrier -/

section AdjunctionSetoid

variable {X Y : Type*}

/-- Generating step relation on `X ⊕ Y` for the binary adjunction space of `X` and `Y` along
`A : Set X` and `f : A → Y`: `AdjunctionStep A f u v` holds when `u = Sum.inl a` and
`v = Sum.inr (f a)` for some `a : A`. -/
@[expose] def AdjunctionStep (A : Set X) (f : A → Y) : X ⊕ Y → X ⊕ Y → Prop :=
  fun u v ↦ ∃ a : A, u = Sum.inl (a : X) ∧ v = Sum.inr (f a)

/-- Definitional expansion of `AdjunctionStep`. -/
lemma adjunctionStep_def (A : Set X) (f : A → Y) :
    AdjunctionStep A f = fun u v ↦ ∃ a : A, u = Sum.inl (a : X) ∧ v = Sum.inr (f a) :=
  rfl

/-- `AdjunctionStep A f u v` holds if and only if `(u, v) = (Sum.inl a, Sum.inr (f a))` for some
`a : A`. -/
@[grind =]
lemma adjunctionStep_iff {A : Set X} {f : A → Y} {u v : X ⊕ Y} :
    AdjunctionStep A f u v ↔ ∃ a : A, u = Sum.inl (a : X) ∧ v = Sum.inr (f a) :=
  Iff.rfl

private def adjunctionExplicitRel (A : Set X) (f : A → Y) : X ⊕ Y → X ⊕ Y → Prop
  | Sum.inl x₁, Sum.inl x₂ => x₁ = x₂ ∨ ∃ (h₁ : x₁ ∈ A) (h₂ : x₂ ∈ A), f ⟨x₁, h₁⟩ = f ⟨x₂, h₂⟩
  | Sum.inl x, Sum.inr y => ∃ hx : x ∈ A, f ⟨x, hx⟩ = y
  | Sum.inr y, Sum.inl x => ∃ hx : x ∈ A, f ⟨x, hx⟩ = y
  | Sum.inr y₁, Sum.inr y₂ => y₁ = y₂

private lemma adjunctionExplicitRel_refl (A : Set X) (f : A → Y) (u : X ⊕ Y) :
    adjunctionExplicitRel A f u u := by
  cases u with
  | inl x => exact .inl rfl
  | inr y => rfl

private lemma adjunctionExplicitRel_symm {A : Set X} {f : A → Y} {u v : X ⊕ Y}
    (h : adjunctionExplicitRel A f u v) : adjunctionExplicitRel A f v u := by
  cases u with
  | inl x =>
    cases v with
    | inl x' =>
      rcases h with rfl | ⟨h₁, h₂, hfeq⟩
      · exact .inl rfl
      · exact .inr ⟨h₂, h₁, hfeq.symm⟩
    | inr y => exact h
  | inr y =>
    cases v with
    | inl x => exact h
    | inr y' => exact h.symm

private lemma adjunctionExplicitRel_trans {A : Set X} {f : A → Y} {u v w : X ⊕ Y}
    (huv : adjunctionExplicitRel A f u v) (hvw : adjunctionExplicitRel A f v w) :
    adjunctionExplicitRel A f u w := by
  cases u with
  | inl x₁ =>
    cases v with
    | inl x₂ =>
      cases w with
      | inl x₃ =>
        rcases huv with rfl | ⟨h₁, h₂, hf₁₂⟩
        · exact hvw
        · rcases hvw with rfl | ⟨_, h₃, hf₂₃⟩
          · exact .inr ⟨h₁, h₂, hf₁₂⟩
          · exact .inr ⟨h₁, h₃, hf₁₂.trans hf₂₃⟩
      | inr y₃ =>
        obtain ⟨hx₂, rfl⟩ := hvw
        rcases huv with rfl | ⟨h₁, _, hf₁₂⟩
        · exact ⟨hx₂, rfl⟩
        · exact ⟨h₁, hf₁₂⟩
    | inr y₂ =>
      obtain ⟨hx₁, rfl⟩ := huv
      cases w with
      | inl x₃ =>
        obtain ⟨hx₃, hfx₃⟩ := hvw
        exact .inr ⟨hx₁, hx₃, hfx₃.symm⟩
      | inr y₃ =>
        exact ⟨hx₁, hvw⟩
  | inr y₁ =>
    cases v with
    | inl x₂ =>
      obtain ⟨hx₂, rfl⟩ := huv
      cases w with
      | inl x₃ =>
        rcases hvw with rfl | ⟨_, hx₃, hf₂₃⟩
        · exact ⟨hx₂, rfl⟩
        · exact ⟨hx₃, hf₂₃.symm⟩
      | inr y₃ =>
        obtain ⟨_, hfy₃⟩ := hvw
        exact hfy₃
    | inr y₂ =>
      subst huv
      exact hvw

private lemma eqvGen_adjunctionStep_iff_explicit {A : Set X} {f : A → Y} {u v : X ⊕ Y} :
    Relation.EqvGen (AdjunctionStep A f) u v ↔ adjunctionExplicitRel A f u v := by
  constructor
  · intro h
    induction h with
    | rel _ _ hstep =>
      obtain ⟨a, rfl, rfl⟩ := hstep
      exact ⟨a.2, rfl⟩
    | refl u => exact adjunctionExplicitRel_refl A f u
    | symm _ _ _ ih => exact adjunctionExplicitRel_symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact adjunctionExplicitRel_trans ih₁ ih₂
  · cases u with
    | inl x₁ =>
      cases v with
      | inl x₂ =>
        rintro (rfl | ⟨h₁, h₂, hfeq⟩)
        · exact .refl _
        · exact .trans _ (Sum.inr (f ⟨x₁, h₁⟩)) _
            (.rel _ _ ⟨⟨x₁, h₁⟩, rfl, rfl⟩)
            (.symm _ _ (.rel _ _ ⟨⟨x₂, h₂⟩, rfl, congrArg Sum.inr hfeq⟩))
      | inr y =>
        rintro ⟨hx, rfl⟩
        exact .rel _ _ ⟨⟨x₁, hx⟩, rfl, rfl⟩
    | inr y₁ =>
      cases v with
      | inl x =>
        rintro ⟨hx, rfl⟩
        exact .symm _ _ (.rel _ _ ⟨⟨x, hx⟩, rfl, rfl⟩)
      | inr y₂ =>
        rintro rfl
        exact .refl _

namespace Setoid

/-- The binary adjunction setoid on `X ⊕ Y` generated by `AdjunctionStep A f` via
`Relation.EqvGen`, identifying `Sum.inl (a : X)` with `Sum.inr (f a)` for each `a : A`. -/
@[expose] def adjunction (A : Set X) (f : A → Y) : Setoid (X ⊕ Y) :=
  Relation.EqvGen.setoid (AdjunctionStep A f)

/-- Definitional expansion of the underlying relation of `Setoid.adjunction`. -/
lemma adjunction_def (A : Set X) (f : A → Y) :
    (adjunction A f).r = Relation.EqvGen (AdjunctionStep A f) :=
  rfl

/-- Explicit four-case characterization of `Setoid.adjunction A f` on `X ⊕ Y`. -/
lemma adjunction_r_iff {A : Set X} {f : A → Y} {u v : X ⊕ Y} :
    adjunction A f u v ↔
      match u, v with
      | Sum.inl x₁, Sum.inl x₂ =>
          x₁ = x₂ ∨ ∃ (h₁ : x₁ ∈ A) (h₂ : x₂ ∈ A), f ⟨x₁, h₁⟩ = f ⟨x₂, h₂⟩
      | Sum.inl x, Sum.inr y => ∃ hx : x ∈ A, f ⟨x, hx⟩ = y
      | Sum.inr y, Sum.inl x => ∃ hx : x ∈ A, f ⟨x, hx⟩ = y
      | Sum.inr y₁, Sum.inr y₂ => y₁ = y₂ := by
  cases u <;> cases v <;> exact eqvGen_adjunctionStep_iff_explicit

/-- Two left-summand points are related by `Setoid.adjunction A f` if and only if they are equal or
both belong to `A` with equal `f`-images. -/
lemma adjunction_inl_inl_iff {A : Set X} {f : A → Y} {x₁ x₂ : X} :
    adjunction A f (Sum.inl x₁) (Sum.inl x₂) ↔
      x₁ = x₂ ∨ ∃ (h₁ : x₁ ∈ A) (h₂ : x₂ ∈ A), f ⟨x₁, h₁⟩ = f ⟨x₂, h₂⟩ :=
  adjunction_r_iff

/-- A left-summand point `x` and right-summand point `y` are related by `Setoid.adjunction A f` if
and only if `x ∈ A` and `f ⟨x, hx⟩ = y`. -/
lemma adjunction_inl_inr_iff {A : Set X} {f : A → Y} {x : X} {y : Y} :
    adjunction A f (Sum.inl x) (Sum.inr y) ↔ ∃ hx : x ∈ A, f ⟨x, hx⟩ = y :=
  adjunction_r_iff

/-- A right-summand point `y` and left-summand point `x` are related by `Setoid.adjunction A f` if
and only if `x ∈ A` and `f ⟨x, hx⟩ = y`. -/
lemma adjunction_inr_inl_iff {A : Set X} {f : A → Y} {y : Y} {x : X} :
    adjunction A f (Sum.inr y) (Sum.inl x) ↔ ∃ hx : x ∈ A, f ⟨x, hx⟩ = y :=
  adjunction_r_iff

/-- Two right-summand points are related by `Setoid.adjunction A f` if and only if they are equal.
-/
lemma adjunction_inr_inr_iff {A : Set X} {f : A → Y} {y₁ y₂ : Y} :
    adjunction A f (Sum.inr y₁) (Sum.inr y₂) ↔ y₁ = y₂ :=
  adjunction_r_iff

end Setoid

end AdjunctionSetoid

/-- The binary adjunction space $X \cup_f Y$ of `X` and `Y` along `A : Set X` and `f : A → Y`,
defined as the quotient of `X ⊕ Y` by `Setoid.adjunction A f`. -/
@[expose] def AdjunctionSpace {X Y : Type*} (A : Set X) (f : A → Y) : Type _ :=
  Quotient (Setoid.adjunction A f)

namespace AdjunctionSpace

/-! #### Canonical maps, fibers, saturation, injectivity, and set-theoretic descent -/

section Basic

variable {X Y Z : Type*}

/-- Canonical quotient map $q \colon X \sqcup Y \to X \cup_f Y$. -/
@[expose] def mk (A : Set X) (f : A → Y) : X ⊕ Y → AdjunctionSpace A f :=
  Quotient.mk (Setoid.adjunction A f)

/-- Definitional expansion of `AdjunctionSpace.mk`. -/
lemma mk_def (A : Set X) (f : A → Y) :
    mk A f = Quotient.mk (Setoid.adjunction A f) :=
  rfl

/-- Canonical left map $\phi_X \colon X \to X \cup_f Y$, defined as `mk A f ∘ Sum.inl`. -/
@[expose] def inl (A : Set X) (f : A → Y) : X → AdjunctionSpace A f :=
  mk A f ∘ Sum.inl

/-- Definitional expansion of `AdjunctionSpace.inl`. -/
lemma inl_def (A : Set X) (f : A → Y) :
    inl A f = mk A f ∘ Sum.inl :=
  rfl

/-- Canonical right map $\phi_Y \colon Y \to X \cup_f Y$, defined as `mk A f ∘ Sum.inr`. -/
@[expose] def inr (A : Set X) (f : A → Y) : Y → AdjunctionSpace A f :=
  mk A f ∘ Sum.inr

/-- Definitional expansion of `AdjunctionSpace.inr`. -/
lemma inr_def (A : Set X) (f : A → Y) :
    inr A f = mk A f ∘ Sum.inr :=
  rfl

/-- Evaluating `AdjunctionSpace.mk` on `Sum.inl x` gives `inl A f x`. -/
@[simp, grind =]
lemma mk_inl (A : Set X) (f : A → Y) (x : X) : mk A f (Sum.inl x) = inl A f x := rfl

/-- Evaluating `AdjunctionSpace.mk` on `Sum.inr y` gives `inr A f y`. -/
@[simp, grind =]
lemma mk_inr (A : Set X) (f : A → Y) (y : Y) : mk A f (Sum.inr y) = inr A f y := rfl

/-- Eliminating out of `X ⊕ Y` via `inl A f` and `inr A f` recovers `mk A f`. -/
@[simp]
lemma sumElim_inl_inr (A : Set X) (f : A → Y) :
    Sum.elim (inl A f) (inr A f) = mk A f := by
  ext u
  cases u <;> rfl

/-- The canonical quotient projection `mk A f : X ⊕ Y → AdjunctionSpace A f` is surjective. -/
theorem mk_surjective (A : Set X) (f : A → Y) : Surjective (mk A f) :=
  Quotient.mk_surjective

/-- Quotient induction principle for `AdjunctionSpace A f` along `mk A f`. -/
@[elab_as_elim]
lemma ind {A : Set X} {f : A → Y} {motive : AdjunctionSpace A f → Prop}
    (h : ∀ u, motive (mk A f u)) (z : AdjunctionSpace A f) : motive z :=
  Quotient.ind h z

/-- Component induction principle for `AdjunctionSpace A f` splitting into `inl A f x` and
`inr A f y`. -/
@[elab_as_elim]
lemma induction_on {A : Set X} {f : A → Y} {motive : AdjunctionSpace A f → Prop}
    (z : AdjunctionSpace A f) (hinl : ∀ x, motive (inl A f x))
    (hinr : ∀ y, motive (inr A f y)) : motive z :=
  ind (fun u ↦ Sum.casesOn u hinl hinr) z

/-- Every element of `AdjunctionSpace A f` lies in the image of `inl A f` or `inr A f`. -/
theorem eq_inl_or_eq_inr {A : Set X} {f : A → Y} (z : AdjunctionSpace A f) :
    (∃ x, z = inl A f x) ∨ (∃ y, z = inr A f y) :=
  induction_on z (fun x ↦ .inl ⟨x, rfl⟩) (fun y ↦ .inr ⟨y, rfl⟩)

/-- The images of `inl A f` and `inr A f` cover `AdjunctionSpace A f`. -/
@[simp]
theorem range_inl_union_range_inr (A : Set X) (f : A → Y) :
    range (inl A f) ∪ range (inr A f) = univ := by
  ext z
  simp only [mem_union, mem_range, mem_univ, iff_true]
  exact (eq_inl_or_eq_inr z).imp (Exists.imp fun _ h ↦ h.symm) (Exists.imp fun _ h ↦ h.symm)

/-- Every subset `S` of `AdjunctionSpace A f` is the union of the `inl`-image of `inl ⁻¹' S` and
the `inr`-image of `inr ⁻¹' S`. -/
theorem image_preimage_inl_union_image_preimage_inr {A : Set X} {f : A → Y}
    (S : Set (AdjunctionSpace A f)) :
    inl A f '' (inl A f ⁻¹' S) ∪ inr A f '' (inr A f ⁻¹' S) = S := by
  ext z
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩) <;> exact ‹_›
  · intro hz
    exact induction_on z (fun x ↦ fun hzx : inl A f x ∈ S ↦ .inl ⟨x, hzx, rfl⟩)
      (fun y ↦ fun hzy : inr A f y ∈ S ↦ .inr ⟨y, hzy, rfl⟩) hz

/-- `AdjunctionSpace A f` is nonempty whenever `X` is nonempty. -/
@[expose] instance instNonemptyLeft (A : Set X) (f : A → Y) [Nonempty X] :
    Nonempty (AdjunctionSpace A f) :=
  Nonempty.map (inl A f) inferInstance

/-- `AdjunctionSpace A f` is nonempty whenever `Y` is nonempty. -/
@[expose] instance instNonemptyRight (A : Set X) (f : A → Y) [Nonempty Y] :
    Nonempty (AdjunctionSpace A f) :=
  Nonempty.map (inr A f) inferInstance

/-- `AdjunctionSpace A f` is empty when both `X` and `Y` are empty. -/
@[expose] instance instIsEmpty (A : Set X) (f : A → Y) [IsEmpty X] [IsEmpty Y] :
    IsEmpty (AdjunctionSpace A f) :=
  ⟨fun z ↦ induction_on z isEmptyElim isEmptyElim⟩

/-- Quotient equality criterion for `AdjunctionSpace.mk`. -/
@[simp]
lemma mk_eq_mk_iff {A : Set X} {f : A → Y} {u v : X ⊕ Y} :
    mk A f u = mk A f v ↔ Setoid.adjunction A f u v := Quotient.eq

/-- Two elements of `X` have the same image in `AdjunctionSpace A f` if and only if they are equal
or both belong to `A` and have equal images under `f`. -/
@[grind =]
theorem inl_eq_inl_iff {A : Set X} {f : A → Y} {x₁ x₂ : X} :
    inl A f x₁ = inl A f x₂ ↔
      x₁ = x₂ ∨ ∃ (h₁ : x₁ ∈ A) (h₂ : x₂ ∈ A), f ⟨x₁, h₁⟩ = f ⟨x₂, h₂⟩ :=
  Quotient.eq.trans Setoid.adjunction_inl_inl_iff

/-- `inl A f x = inr A f y` holds in `AdjunctionSpace A f` if and only if `x ∈ A` and
`f ⟨x, hx⟩ = y`. -/
@[grind =]
theorem inl_eq_inr_iff {A : Set X} {f : A → Y} {x : X} {y : Y} :
    inl A f x = inr A f y ↔ ∃ hx : x ∈ A, f ⟨x, hx⟩ = y :=
  Quotient.eq.trans Setoid.adjunction_inl_inr_iff

/-- `inr A f y = inl A f x` holds in `AdjunctionSpace A f` if and only if `x ∈ A` and
`f ⟨x, hx⟩ = y`. -/
@[grind =]
theorem inr_eq_inl_iff {A : Set X} {f : A → Y} {y : Y} {x : X} :
    inr A f y = inl A f x ↔ ∃ hx : x ∈ A, f ⟨x, hx⟩ = y :=
  Quotient.eq.trans Setoid.adjunction_inr_inl_iff

/-- `inr A f` identifies two elements of `Y` if and only if they are equal. -/
@[simp, grind =]
theorem inr_eq_inr_iff {A : Set X} {f : A → Y} {y₁ y₂ : Y} :
    inr A f y₁ = inr A f y₂ ↔ y₁ = y₂ :=
  Quotient.eq.trans Setoid.adjunction_inr_inr_iff

/-- Gluing relation on `AdjunctionSpace A f`: for every `a : A`, `inl A f a = inr A f (f a)`. -/
theorem inl_coe_eq_inr (A : Set X) (f : A → Y) (a : A) :
    inl A f a = inr A f (f a) :=
  inl_eq_inr_iff.mpr ⟨a.2, rfl⟩

/-- Equivalence class of `inl A f x` when `x ∉ A`: a singleton `{Sum.inl x}` in `X ⊕ Y`. -/
theorem preimage_mk_inl_of_notMem {A : Set X} {f : A → Y} {x : X} (hx : x ∉ A) :
    mk A f ⁻¹' {inl A f x} = {Sum.inl x} := by
  ext u
  cases u with
  | inl x' =>
    simp only [mem_preimage, mem_singleton_iff, mk_inl, inl_eq_inl_iff, Sum.inl.injEq]
    exact ⟨fun h ↦ h.resolve_right fun ⟨_, hxA, _⟩ ↦ hx hxA, .inl⟩
  | inr y =>
    simp only [mem_preimage, mem_singleton_iff, mk_inr, inr_eq_inl_iff, reduceCtorEq, iff_false]
    rintro ⟨hxA, _⟩
    exact hx hxA

/-- Equivalence class of `inr A f y` for arbitrary `y : Y`: `{Sum.inr y}` together with all
`Sum.inl a` such that `f a = y`. -/
theorem preimage_mk_inr_singleton (A : Set X) (f : A → Y) (y : Y) :
    mk A f ⁻¹' {inr A f y} = {Sum.inr y} ∪ Sum.inl '' (Subtype.val '' (f ⁻¹' {y})) := by
  ext u
  cases u with
  | inl x =>
    simp only [mem_preimage, mem_singleton_iff, mk_inl, inl_eq_inr_iff, mem_union, reduceCtorEq,
      mem_image, Sum.inl.injEq, Subtype.exists, exists_and_right, exists_eq_right, false_or]
  | inr y' =>
    simp only [mem_preimage, mem_singleton_iff, mk_inr, inr_eq_inr_iff, mem_union, Sum.inr.injEq,
      mem_image, reduceCtorEq, and_false, exists_false, or_false]

/-- Equivalence class of `inr A f y` when `y ∈ Set.range f`: `{Sum.inr y}` union the `Sum.inl`
fiber over `y`. -/
theorem preimage_mk_inr_of_mem_range {A : Set X} {f : A → Y} {y : Y} (_hy : y ∈ range f) :
    mk A f ⁻¹' {inr A f y} = {Sum.inr y} ∪ Sum.inl '' (Subtype.val '' (f ⁻¹' {y})) :=
  preimage_mk_inr_singleton A f y

/-- Equivalence class of `inr A f y` when `y ∉ Set.range f`: the singleton `{Sum.inr y}`. -/
theorem preimage_mk_inr_of_notMem_range {A : Set X} {f : A → Y} {y : Y} (hy : y ∉ range f) :
    mk A f ⁻¹' {inr A f y} = {Sum.inr y} := by
  have hpre : f ⁻¹' {y} = ∅ := eq_empty_iff_forall_notMem.mpr fun a ha ↦
    hy ⟨a, mem_singleton_iff.mp ha⟩
  simp [preimage_mk_inr_singleton, hpre]

/-- Equivalence class of `inl A f x` when `x ∈ A`: `{Sum.inr (f ⟨x, hx⟩)}` union all `Sum.inl a'`
in the `f`-fiber of `f ⟨x, hx⟩`. -/
theorem preimage_mk_inl_of_mem {A : Set X} {f : A → Y} {x : X} (hx : x ∈ A) :
    mk A f ⁻¹' {inl A f x} =
      {Sum.inr (f ⟨x, hx⟩)} ∪ Sum.inl '' (Subtype.val '' (f ⁻¹' {f ⟨x, hx⟩})) := by
  rw [inl_coe_eq_inr A f ⟨x, hx⟩]
  exact preimage_mk_inr_singleton A f (f ⟨x, hx⟩)

/-- Preimage under `inl A f` of an `inr A f`-image: `inl ⁻¹' (inr '' U) = Subtype.val '' (f ⁻¹' U)`.
-/
theorem preimage_inl_image_inr (A : Set X) (f : A → Y) (U : Set Y) :
    inl A f ⁻¹' (inr A f '' U) = Subtype.val '' (f ⁻¹' U) := by
  ext x
  simp only [mem_preimage, mem_image, inr_eq_inl_iff, Subtype.exists]
  exact ⟨fun ⟨y, hyU, hxA, hfx⟩ ↦ ⟨x, hxA, hfx ▸ hyU, rfl⟩,
    fun ⟨a, haA, hfaU, hax⟩ ↦ ⟨f ⟨a, haA⟩, hfaU, hax ▸ haA, by cases hax; rfl⟩⟩

/-- Preimage under `inr A f` of an `inl A f`-image: `inr ⁻¹' (inl '' U) = f '' (Subtype.val ⁻¹' U)`.
-/
theorem preimage_inr_image_inl (A : Set X) (f : A → Y) (U : Set X) :
    inr A f ⁻¹' (inl A f '' U) = f '' (Subtype.val ⁻¹' U) := by
  ext y
  simp only [mem_preimage, mem_image, inl_eq_inr_iff, Subtype.exists]
  exact ⟨fun ⟨x, hxU, hxA, hfx⟩ ↦ ⟨x, hxA, hxU, hfx⟩,
    fun ⟨x, hxA, hxU, hfx⟩ ↦ ⟨x, hxU, hxA, hfx⟩⟩

/-- Saturation of `U : Set X` along `inl A f`: `U` union the `f`-saturated trace of `U ∩ A`. -/
theorem preimage_inl_image_inl (A : Set X) (f : A → Y) (U : Set X) :
    inl A f ⁻¹' (inl A f '' U) = U ∪ Subtype.val '' (f ⁻¹' (f '' (Subtype.val ⁻¹' U))) := by
  ext x
  simp only [mem_preimage, mem_image, inl_eq_inl_iff, mem_union]
  constructor
  · rintro ⟨u, huU, rfl | ⟨huA, hxA, hfu⟩⟩
    · exact .inl huU
    · exact .inr ⟨⟨x, hxA⟩, ⟨⟨u, huA⟩, huU, hfu⟩, rfl⟩
  · rintro (hxU | ⟨a, ⟨b, hbU, hbf⟩, rfl⟩)
    · exact ⟨x, hxU, .inl rfl⟩
    · exact ⟨b.1, hbU, .inr ⟨b.2, a.2, hbf⟩⟩

/-- The canonical right map `inr A f : Y → AdjunctionSpace A f` is unconditionally injective. -/
theorem injective_inr (A : Set X) (f : A → Y) : Injective (inr A f) :=
  fun _ _ h ↦ inr_eq_inr_iff.mp h

/-- Because `inr A f` is unconditionally injective, `inr A f ⁻¹' (inr A f '' U) = U`. -/
@[simp]
theorem preimage_inr_image_inr (A : Set X) (f : A → Y) (U : Set Y) :
    inr A f ⁻¹' (inr A f '' U) = U :=
  (injective_inr A f).preimage_image U

/-- The preimage of `Set.range (inr A f)` under `inl A f` equals `A`. -/
@[simp]
theorem preimage_inl_range_inr (A : Set X) (f : A → Y) :
    inl A f ⁻¹' range (inr A f) = A := by
  rw [← image_univ, preimage_inl_image_inr, preimage_univ, Subtype.coe_image_univ]

/-- The preimage of `Set.range (inr A f)` under `inr A f` equals `Set.univ`. -/
theorem preimage_inr_range_inr (A : Set X) (f : A → Y) :
    inr A f ⁻¹' range (inr A f) = univ := by
  rw [← image_univ, preimage_inr_image_inr]

/-- Sharp injectivity criterion for the canonical left map: `inl A f` is injective if and only if
the attaching function `f : A → Y` is injective. -/
theorem injective_inl_iff {A : Set X} {f : A → Y} :
    Injective (inl A f) ↔ Injective f := by
  constructor
  · intro hinj a₁ a₂ hfa
    exact Subtype.ext (hinj (inl_eq_inl_iff.mpr (.inr ⟨a₁.2, a₂.2, hfa⟩)))
  · intro hf x₁ x₂ h
    rcases inl_eq_inl_iff.mp h with rfl | ⟨h₁, h₂, hfeq⟩
    · rfl
    · exact congrArg Subtype.val (hf hfeq)

/-- If `f : A → Y` is injective, then `inl A f : X → AdjunctionSpace A f` is injective. -/
theorem injective_inl_of_injective {A : Set X} {f : A → Y} (hf : Injective f) :
    Injective (inl A f) :=
  injective_inl_iff.mpr hf

/-- Universal set-theoretic pushout descent out of `AdjunctionSpace A f`: any pair of functions
`gX : X → Z` and `gY : Y → Z` satisfying `gX a = gY (f a)` for all `a : A` descends to
`AdjunctionSpace A f → Z`. -/
@[expose] def desc (A : Set X) (f : A → Y) (gX : X → Z) (gY : Y → Z)
    (h : ∀ a : A, gX a = gY (f a)) : AdjunctionSpace A f → Z :=
  Quotient.lift (Sum.elim gX gY) fun u v huv ↦ by
    induction huv with
    | rel _ _ hstep =>
      obtain ⟨a, rfl, rfl⟩ := hstep
      exact h a
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Definitional expansion of `AdjunctionSpace.desc`. -/
lemma desc_def (A : Set X) (f : A → Y) (gX : X → Z) (gY : Y → Z)
    (h : ∀ a : A, gX a = gY (f a)) :
    desc A f gX gY h =
      Quotient.lift (Sum.elim gX gY) (fun u v huv ↦ by
        induction huv with
        | rel _ _ hstep =>
          obtain ⟨a, rfl, rfl⟩ := hstep
          exact h a
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂) :=
  rfl

/-- Evaluating `AdjunctionSpace.desc` on `inl A f x` recovers `gX x`. -/
@[simp, grind =]
lemma desc_inl (A : Set X) (f : A → Y) (gX : X → Z) (gY : Y → Z)
    (h : ∀ a : A, gX a = gY (f a)) (x : X) :
    desc A f gX gY h (inl A f x) = gX x :=
  rfl

/-- Evaluating `AdjunctionSpace.desc` on `inr A f y` recovers `gY y`. -/
@[simp, grind =]
lemma desc_inr (A : Set X) (f : A → Y) (gX : X → Z) (gY : Y → Z)
    (h : ∀ a : A, gX a = gY (f a)) (y : Y) :
    desc A f gX gY h (inr A f y) = gY y :=
  rfl

/-- Uniqueness of set-theoretic descent out of `AdjunctionSpace A f`. -/
theorem desc_unique {A : Set X} {f : A → Y} {gX : X → Z} {gY : Y → Z}
    (h : ∀ a : A, gX a = gY (f a)) {g : AdjunctionSpace A f → Z}
    (hX : ∀ x, g (inl A f x) = gX x) (hY : ∀ y, g (inr A f y) = gY y) :
    g = desc A f gX gY h := by
  ext z
  exact induction_on z hX hY

end Basic

/-! ### Part 2: Adjunction topology, pushout universal property, and structural homeomorphisms -/

section Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Quotient topology (adjunction topology) on `AdjunctionSpace A f` coinduced from the disjoint
union topology on `X ⊕ Y` along `AdjunctionSpace.mk A f`. -/
instance instTopologicalSpace (A : Set X) (f : A → Y) :
    TopologicalSpace (AdjunctionSpace A f) :=
  inferInstanceAs (TopologicalSpace (Quotient (Setoid.adjunction A f)))

/-- The canonical quotient projection `mk A f : X ⊕ Y → AdjunctionSpace A f` is continuous. -/
@[fun_prop]
theorem continuous_mk (A : Set X) (f : A → Y) : Continuous (mk A f) :=
  continuous_quotient_mk'

/-- The canonical quotient projection `mk A f : X ⊕ Y → AdjunctionSpace A f` is a topological
quotient map. -/
theorem isQuotientMap_mk (A : Set X) (f : A → Y) : IsQuotientMap (mk A f) :=
  isQuotientMap_quotient_mk'

/-- The canonical left map `inl A f : X → AdjunctionSpace A f` is continuous. -/
@[fun_prop]
theorem continuous_inl (A : Set X) (f : A → Y) : Continuous (inl A f) :=
  (continuous_mk A f).comp _root_.continuous_inl

/-- The canonical right map `inr A f : Y → AdjunctionSpace A f` is continuous. -/
@[fun_prop]
theorem continuous_inr (A : Set X) (f : A → Y) : Continuous (inr A f) :=
  (continuous_mk A f).comp _root_.continuous_inr

/-- Open-set criterion in `AdjunctionSpace A f`: a subset `U` is open if and only if both preimages
`inl A f ⁻¹' U` and `inr A f ⁻¹' U` are open in `X` and `Y` respectively. -/
theorem isOpen_iff {A : Set X} {f : A → Y} {U : Set (AdjunctionSpace A f)} :
    IsOpen U ↔ IsOpen (inl A f ⁻¹' U) ∧ IsOpen (inr A f ⁻¹' U) := by
  rw [← (isQuotientMap_mk A f).isOpen_preimage, isOpen_sum_iff]
  rfl

/-- Closed-set criterion in `AdjunctionSpace A f`: a subset `C` is closed if and only if both
preimages `inl A f ⁻¹' C` and `inr A f ⁻¹' C` are closed in `X` and `Y` respectively. -/
theorem isClosed_iff {A : Set X} {f : A → Y} {C : Set (AdjunctionSpace A f)} :
    IsClosed C ↔ IsClosed (inl A f ⁻¹' C) ∧ IsClosed (inr A f ⁻¹' C) := by
  rw [← (isQuotientMap_mk A f).isClosed_preimage, isClosed_sum_iff]
  rfl

section UniversalDescent

variable [TopologicalSpace Z]

/-- A map out of `AdjunctionSpace A f` is continuous if and only if its precompositions with
`inl A f` and `inr A f` are both continuous. -/
theorem continuous_iff {A : Set X} {f : A → Y} {g : AdjunctionSpace A f → Z} :
    Continuous g ↔ Continuous (g ∘ inl A f) ∧ Continuous (g ∘ inr A f) := by
  rw [(isQuotientMap_mk A f).continuous_iff]
  have hcomp : g ∘ mk A f = Sum.elim (g ∘ inl A f) (g ∘ inr A f) := by
    ext u
    cases u <;> rfl
  rw [hcomp, continuous_sumElim]

/-- `AdjunctionSpace.desc A f gX gY h` is continuous if and only if both `gX` and `gY` are
continuous. -/
@[simp]
theorem continuous_desc_iff {A : Set X} {f : A → Y} {gX : X → Z} {gY : Y → Z}
    (h : ∀ a : A, gX a = gY (f a)) :
    Continuous (desc A f gX gY h) ↔ Continuous gX ∧ Continuous gY :=
  continuous_iff

/-- Compatible continuous maps `gX : X → Z` and `gY : Y → Z` descend to a continuous map
`desc A f gX gY h : AdjunctionSpace A f → Z`. -/
theorem continuous_desc {A : Set X} {f : A → Y} {gX : X → Z} {gY : Y → Z}
    (h : ∀ a : A, gX a = gY (f a)) (hgX : Continuous gX) (hgY : Continuous gY) :
    Continuous (desc A f gX gY h) :=
  (continuous_desc_iff h).mpr ⟨hgX, hgY⟩

/-- Bundled continuous pushout descent `C(AdjunctionSpace A f, Z)` from compatible continuous maps
`gX : C(X, Z)` and `gY : C(Y, Z)`. -/
@[expose] def descContinuousMap (A : Set X) (f : A → Y) (gX : C(X, Z)) (gY : C(Y, Z))
    (h : ∀ a : A, gX a = gY (f a)) : C(AdjunctionSpace A f, Z) :=
  ⟨desc A f gX gY h, continuous_desc h gX.continuous gY.continuous⟩

/-- Definitional expansion of `AdjunctionSpace.descContinuousMap`. -/
lemma descContinuousMap_def (A : Set X) (f : A → Y) (gX : C(X, Z)) (gY : C(Y, Z))
    (h : ∀ a : A, gX a = gY (f a)) :
    descContinuousMap A f gX gY h =
      ⟨desc A f gX gY h, continuous_desc h gX.continuous gY.continuous⟩ :=
  rfl

/-- Pointwise expansion of `AdjunctionSpace.descContinuousMap` in terms of `desc`. -/
lemma descContinuousMap_apply (A : Set X) (f : A → Y) (gX : C(X, Z)) (gY : C(Y, Z))
    (h : ∀ a : A, gX a = gY (f a)) (z : AdjunctionSpace A f) :
    descContinuousMap A f gX gY h z = desc A f gX gY h z :=
  rfl

/-- Evaluating `AdjunctionSpace.descContinuousMap` on `inl A f x` recovers `gX x`. -/
@[simp, grind =]
lemma descContinuousMap_inl (A : Set X) (f : A → Y) (gX : C(X, Z)) (gY : C(Y, Z))
    (h : ∀ a : A, gX a = gY (f a)) (x : X) :
    descContinuousMap A f gX gY h (inl A f x) = gX x := rfl

/-- Evaluating `AdjunctionSpace.descContinuousMap` on `inr A f y` recovers `gY y`. -/
@[simp, grind =]
lemma descContinuousMap_inr (A : Set X) (f : A → Y) (gX : C(X, Z)) (gY : C(Y, Z))
    (h : ∀ a : A, gX a = gY (f a)) (y : Y) :
    descContinuousMap A f gX gY h (inr A f y) = gY y := rfl

/-- Extensionality for bundled continuous maps out of `AdjunctionSpace A f`. -/
@[ext]
theorem hom_ext {A : Set X} {f : A → Y} {φ ψ : C(AdjunctionSpace A f, Z)}
    (hl : ∀ x, φ (inl A f x) = ψ (inl A f x))
    (hr : ∀ y, φ (inr A f y) = ψ (inr A f y)) : φ = ψ := by
  ext z
  exact induction_on z hl hr

/-- Bundled topological pushout universal property of `AdjunctionSpace A f`: for compatible
continuous maps `gX : C(X, Z)` and `gY : C(Y, Z)`, there exists a unique continuous map
`g : C(AdjunctionSpace A f, Z)` extending `gX` along `inl A f` and `gY` along `inr A f`. -/
theorem existsUnique_continuousMap {A : Set X} {f : A → Y} (gX : C(X, Z)) (gY : C(Y, Z))
    (h : ∀ a : A, gX a = gY (f a)) :
    ∃! g : C(AdjunctionSpace A f, Z),
      (∀ x, g (inl A f x) = gX x) ∧ (∀ y, g (inr A f y) = gY y) :=
  ⟨descContinuousMap A f gX gY h, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun _ ⟨hl, hr⟩ ↦ hom_ext hl hr⟩

/-- Unbundled topological pushout universal property of `AdjunctionSpace A f`: for continuous maps
`gX : X → Z` and `gY : Y → Z` agreeing along `f`, there exists a unique continuous map
`g : AdjunctionSpace A f → Z` satisfying `g (inl A f x) = gX x` and `g (inr A f y) = gY y`. -/
theorem existsUnique_continuous {A : Set X} {f : A → Y} {gX : X → Z} {gY : Y → Z}
    (hgX : Continuous gX) (hgY : Continuous gY) (h : ∀ a : A, gX a = gY (f a)) :
    ∃! g : AdjunctionSpace A f → Z,
      Continuous g ∧ (∀ x, g (inl A f x) = gX x) ∧ (∀ y, g (inr A f y) = gY y) :=
  ⟨desc A f gX gY h, ⟨continuous_desc h hgX hgY, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun _ ⟨_, hl, hr⟩ ↦ desc_unique h hl hr⟩

end UniversalDescent

/-- Gluing along the empty subset `∅ : Set X` recovers the topological disjoint union `X ⊕ Y`. -/
@[expose] def emptyHomeomorph (f : (∅ : Set X) → Y) : AdjunctionSpace (∅ : Set X) f ≃ₜ X ⊕ Y where
  toFun := desc (∅ : Set X) f Sum.inl Sum.inr fun a ↦ a.2.elim
  invFun := mk (∅ : Set X) f
  left_inv z := induction_on z (fun _ ↦ rfl) (fun _ ↦ rfl)
  right_inv u := by cases u <;> rfl
  continuous_toFun := continuous_desc _ _root_.continuous_inl _root_.continuous_inr
  continuous_invFun := continuous_mk (∅ : Set X) f

/-- Definitional expansion of `AdjunctionSpace.emptyHomeomorph`. -/
lemma emptyHomeomorph_def (f : (∅ : Set X) → Y) :
    emptyHomeomorph f =
      { toFun := desc (∅ : Set X) f Sum.inl Sum.inr fun a ↦ a.2.elim
        invFun := mk (∅ : Set X) f
        left_inv := fun z ↦ induction_on z (fun _ ↦ rfl) (fun _ ↦ rfl)
        right_inv := fun u ↦ by cases u <;> rfl
        continuous_toFun := continuous_desc _ _root_.continuous_inl _root_.continuous_inr
        continuous_invFun := continuous_mk (∅ : Set X) f } :=
  rfl

/-- Forward evaluation of `AdjunctionSpace.emptyHomeomorph`. -/
@[simp]
lemma emptyHomeomorph_apply (f : (∅ : Set X) → Y) (z : AdjunctionSpace (∅ : Set X) f) :
    emptyHomeomorph f z = desc (∅ : Set X) f Sum.inl Sum.inr (fun a ↦ a.2.elim) z :=
  rfl

/-- `emptyHomeomorph` sends `inl ∅ f x` to `Sum.inl x`. -/
lemma emptyHomeomorph_inl (f : (∅ : Set X) → Y) (x : X) :
    emptyHomeomorph f (inl (∅ : Set X) f x) = Sum.inl x := rfl

/-- `emptyHomeomorph` sends `inr ∅ f y` to `Sum.inr y`. -/
lemma emptyHomeomorph_inr (f : (∅ : Set X) → Y) (y : Y) :
    emptyHomeomorph f (inr (∅ : Set X) f y) = Sum.inr y := rfl

/-- Inverse evaluation of `AdjunctionSpace.emptyHomeomorph`. -/
@[simp, grind =]
lemma emptyHomeomorph_symm_apply (f : (∅ : Set X) → Y) (u : X ⊕ Y) :
    (emptyHomeomorph f).symm u = mk (∅ : Set X) f u :=
  rfl

/-- Homeomorphism `AdjunctionSpace A f ≃ₜ X ⊕ Y` whenever `A = ∅`, avoiding dependent type casts on
`A`. -/
@[expose] def emptyHomeomorphOfEqEmpty {A : Set X} (f : A → Y) (hA : A = ∅) :
    AdjunctionSpace A f ≃ₜ X ⊕ Y where
  toFun := desc A f Sum.inl Sum.inr fun a ↦ (eq_empty_iff_forall_notMem.mp hA a.1 a.2).elim
  invFun := mk A f
  left_inv z := induction_on z (fun _ ↦ rfl) (fun _ ↦ rfl)
  right_inv u := by cases u <;> rfl
  continuous_toFun := continuous_desc _ _root_.continuous_inl _root_.continuous_inr
  continuous_invFun := continuous_mk A f

/-- Definitional expansion of `AdjunctionSpace.emptyHomeomorphOfEqEmpty`. -/
lemma emptyHomeomorphOfEqEmpty_def {A : Set X} (f : A → Y) (hA : A = ∅) :
    emptyHomeomorphOfEqEmpty f hA =
      { toFun := desc A f Sum.inl Sum.inr fun a ↦
          (eq_empty_iff_forall_notMem.mp hA a.1 a.2).elim
        invFun := mk A f
        left_inv := fun z ↦ induction_on z (fun _ ↦ rfl) (fun _ ↦ rfl)
        right_inv := fun u ↦ by cases u <;> rfl
        continuous_toFun := continuous_desc _ _root_.continuous_inl _root_.continuous_inr
        continuous_invFun := continuous_mk A f } :=
  rfl

/-- Forward evaluation of `AdjunctionSpace.emptyHomeomorphOfEqEmpty`. -/
@[simp]
lemma emptyHomeomorphOfEqEmpty_apply {A : Set X} (f : A → Y) (hA : A = ∅)
    (z : AdjunctionSpace A f) :
    emptyHomeomorphOfEqEmpty f hA z =
      desc A f Sum.inl Sum.inr
        (fun a ↦ (eq_empty_iff_forall_notMem.mp hA a.1 a.2).elim) z :=
  rfl

/-- `emptyHomeomorphOfEqEmpty` sends `inl A f x` to `Sum.inl x`. -/
lemma emptyHomeomorphOfEqEmpty_inl {A : Set X} (f : A → Y) (hA : A = ∅) (x : X) :
    emptyHomeomorphOfEqEmpty f hA (inl A f x) = Sum.inl x := rfl

/-- `emptyHomeomorphOfEqEmpty` sends `inr A f y` to `Sum.inr y`. -/
lemma emptyHomeomorphOfEqEmpty_inr {A : Set X} (f : A → Y) (hA : A = ∅) (y : Y) :
    emptyHomeomorphOfEqEmpty f hA (inr A f y) = Sum.inr y := rfl

/-- Inverse evaluation of `AdjunctionSpace.emptyHomeomorphOfEqEmpty`. -/
@[simp, grind =]
lemma emptyHomeomorphOfEqEmpty_symm_apply {A : Set X} (f : A → Y) (hA : A = ∅) (u : X ⊕ Y) :
    (emptyHomeomorphOfEqEmpty f hA).symm u = mk A f u :=
  rfl

/-- Canonical homeomorphism identifying `AdjunctionSpace A (Subtype.val : A → X)` with the
topological double `TauCeti.DoubleAlong A`, intertwining `inl` and `inr` on both sides. -/
@[expose] noncomputable def doubleAlongHomeomorph (A : Set X) :
    AdjunctionSpace A (Subtype.val : A → X) ≃ₜ TauCeti.DoubleAlong A where
  toFun := desc A Subtype.val (TauCeti.DoubleAlong.inl A) (TauCeti.DoubleAlong.inr A)
    (TauCeti.DoubleAlong.inl_coe_eq_inr A)
  invFun := TauCeti.DoubleAlong.desc A
    ⟨inl A Subtype.val, continuous_inl A Subtype.val⟩
    ⟨inr A Subtype.val, continuous_inr A Subtype.val⟩
    (inl_coe_eq_inr A Subtype.val)
  left_inv z := induction_on z (by simp) (by simp)
  right_inv w := TauCeti.DoubleAlong.induction_on A w (by simp) (by simp)
  continuous_toFun := continuous_desc _ (TauCeti.DoubleAlong.inl A).continuous
    (TauCeti.DoubleAlong.inr A).continuous
  continuous_invFun := (TauCeti.DoubleAlong.desc A _ _ _).continuous

/-- Definitional expansion of `AdjunctionSpace.doubleAlongHomeomorph`. -/
lemma doubleAlongHomeomorph_def (A : Set X) :
    doubleAlongHomeomorph A =
      { toFun := desc A Subtype.val (TauCeti.DoubleAlong.inl A) (TauCeti.DoubleAlong.inr A)
          (TauCeti.DoubleAlong.inl_coe_eq_inr A)
        invFun := TauCeti.DoubleAlong.desc A
          ⟨inl A Subtype.val, continuous_inl A Subtype.val⟩
          ⟨inr A Subtype.val, continuous_inr A Subtype.val⟩
          (inl_coe_eq_inr A Subtype.val)
        left_inv := fun z ↦ induction_on z (by simp) (by simp)
        right_inv := fun w ↦ TauCeti.DoubleAlong.induction_on A w (by simp) (by simp)
        continuous_toFun := continuous_desc _ (TauCeti.DoubleAlong.inl A).continuous
          (TauCeti.DoubleAlong.inr A).continuous
        continuous_invFun := (TauCeti.DoubleAlong.desc A _ _ _).continuous } :=
  rfl

/-- Forward evaluation of `AdjunctionSpace.doubleAlongHomeomorph` in terms of `desc`. -/
lemma doubleAlongHomeomorph_apply (A : Set X)
    (z : AdjunctionSpace A (Subtype.val : A → X)) :
    doubleAlongHomeomorph A z =
      desc A Subtype.val (TauCeti.DoubleAlong.inl A) (TauCeti.DoubleAlong.inr A)
        (TauCeti.DoubleAlong.inl_coe_eq_inr A) z :=
  rfl

/-- `doubleAlongHomeomorph` sends `inl A Subtype.val x` to `TauCeti.DoubleAlong.inl A x`. -/
@[simp, grind =]
lemma doubleAlongHomeomorph_inl (A : Set X) (x : X) :
    doubleAlongHomeomorph A (inl A Subtype.val x) = TauCeti.DoubleAlong.inl A x := rfl

/-- `doubleAlongHomeomorph` sends `inr A Subtype.val x` to `TauCeti.DoubleAlong.inr A x`. -/
@[simp, grind =]
lemma doubleAlongHomeomorph_inr (A : Set X) (x : X) :
    doubleAlongHomeomorph A (inr A Subtype.val x) = TauCeti.DoubleAlong.inr A x := rfl

/-- `(doubleAlongHomeomorph A).symm` sends `TauCeti.DoubleAlong.inl A x` to `inl A Subtype.val x`.
-/
@[simp, grind =]
lemma doubleAlongHomeomorph_symm_inl (A : Set X) (x : X) :
    (doubleAlongHomeomorph A).symm (TauCeti.DoubleAlong.inl A x) = inl A Subtype.val x :=
  TauCeti.DoubleAlong.desc_inl A _ _ _ x

/-- `(doubleAlongHomeomorph A).symm` sends `TauCeti.DoubleAlong.inr A x` to `inr A Subtype.val x`.
-/
@[simp, grind =]
lemma doubleAlongHomeomorph_symm_inr (A : Set X) (x : X) :
    (doubleAlongHomeomorph A).symm (TauCeti.DoubleAlong.inr A x) = inr A Subtype.val x :=
  TauCeti.DoubleAlong.desc_inr A _ _ _ x

/-! ### Part 3: Openness and topological embedding theorems for canonical maps -/

/-- If `f : A → Y` is continuous and `A` is open in `X`, then `inr A f : Y → AdjunctionSpace A f`
is an open map. -/
theorem isOpenMap_inr {A : Set X} {f : A → Y} (hf : Continuous f) (hA : IsOpen A) :
    IsOpenMap (inr A f) := by
  intro U hU
  rw [isOpen_iff, preimage_inl_image_inr, preimage_inr_image_inr]
  exact ⟨hA.isOpenMap_subtype_val _ (hU.preimage hf), hU⟩

/-- If `f : A → Y` is continuous and open and `A` is open in `X`, then `inl A f` is an open map
(without requiring `f` to be injective). -/
theorem isOpenMap_inl_of_isOpen {A : Set X} {f : A → Y} (hf : Continuous f) (hA : IsOpen A)
    (hf_open : IsOpenMap f) : IsOpenMap (inl A f) := by
  intro U hU
  rw [isOpen_iff, preimage_inl_image_inl, preimage_inr_image_inl]
  have hUA : IsOpen (f '' (Subtype.val ⁻¹' U)) :=
    hf_open _ (hU.preimage continuous_subtype_val)
  exact ⟨hU.union (hA.isOpenMap_subtype_val _ (hUA.preimage hf)), hUA⟩

/-- If `f : A → Y` is injective and open, then `inl A f : X → AdjunctionSpace A f` is an open map
(without requiring `A` to be open in `X` or `f` to be continuous). -/
theorem isOpenMap_inl {A : Set X} {f : A → Y} (hf_inj : Injective f) (hf_open : IsOpenMap f) :
    IsOpenMap (inl A f) := by
  intro U hU
  rw [isOpen_iff, (injective_inl_of_injective hf_inj).preimage_image, preimage_inr_image_inl]
  exact ⟨hU, hf_open _ (hU.preimage continuous_subtype_val)⟩

/-- Whenever `f : A → Y` is continuous, the canonical right map `inr A f : Y → AdjunctionSpace A f`
is unconditionally a topological embedding (for every subset `A : Set X`). -/
theorem isEmbedding_inr {A : Set X} {f : A → Y} (hf : Continuous f) :
    IsEmbedding (inr A f) := by
  refine ⟨⟨?_⟩, injective_inr A f⟩
  ext U
  rw [isOpen_induced_iff]
  constructor
  · intro hU
    obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.mp (hU.preimage hf)
    refine ⟨inl A f '' W ∪ inr A f '' U, ?_, ?_⟩
    · rw [isOpen_iff, preimage_union, preimage_inl_image_inl, preimage_inl_image_inr,
        preimage_union, preimage_inr_image_inl, preimage_inr_image_inr]
      have hinlW :
          W ∪ Subtype.val '' (f ⁻¹' (f '' (Subtype.val ⁻¹' W))) ∪ Subtype.val '' (f ⁻¹' U) =
            W := by
        ext x
        simp only [mem_union, mem_image, mem_preimage]
        constructor
        · rintro ((hxW | ⟨a, ⟨w, hwW, hfw⟩, rfl⟩) | ⟨a, hfaU, rfl⟩)
          · exact hxW
          · have hwU : f w ∈ U := by
              have : w ∈ Subtype.val ⁻¹' W := hwW
              rwa [hWU] at this
            have haU : a ∈ f ⁻¹' U := by
              change f a ∈ U
              rwa [← hfw]
            rwa [← hWU] at haU
          · have haU : a ∈ f ⁻¹' U := hfaU
            rwa [← hWU] at haU
        · exact fun hxW ↦ .inl (.inl hxW)
      have hinrU : f '' (Subtype.val ⁻¹' W) ∪ U = U := by
        rw [hWU]
        exact union_eq_right.mpr (image_preimage_subset f U)
      rw [hinlW, hinrU]
      exact ⟨hW, hU⟩
    · rw [preimage_union, preimage_inr_image_inl, preimage_inr_image_inr, hWU]
      exact union_eq_right.mpr (image_preimage_subset f U)
  · rintro ⟨V, hV, rfl⟩
    exact hV.preimage (continuous_inr A f)

/-- `Set.range (inr A f)` is open in `AdjunctionSpace A f` if and only if `A` is open in `X`. -/
theorem isOpen_range_inr_iff {A : Set X} {f : A → Y} :
    IsOpen (range (inr A f)) ↔ IsOpen A := by
  rw [isOpen_iff, preimage_inl_range_inr, preimage_inr_range_inr, and_iff_left isOpen_univ]

/-- `Set.range (inr A f)` is closed in `AdjunctionSpace A f` if and only if `A` is closed in `X`. -/
theorem isClosed_range_inr_iff {A : Set X} {f : A → Y} :
    IsClosed (range (inr A f)) ↔ IsClosed A := by
  rw [isClosed_iff, preimage_inl_range_inr, preimage_inr_range_inr, and_iff_left isClosed_univ]

/-- If `f : A → Y` is continuous and `A` is open in `X`, then `inr A f` is an open embedding. -/
theorem isOpenEmbedding_inr {A : Set X} {f : A → Y} (hf : Continuous f) (hA : IsOpen A) :
    IsOpenEmbedding (inr A f) :=
  ⟨isEmbedding_inr hf, isOpen_range_inr_iff.mpr hA⟩

/-- For continuous `f : A → Y`, `inr A f` is an open embedding if and only if `A` is open in `X`. -/
theorem isOpenEmbedding_inr_iff {A : Set X} {f : A → Y} (hf : Continuous f) :
    IsOpenEmbedding (inr A f) ↔ IsOpen A :=
  ⟨fun h ↦ isOpen_range_inr_iff.mp h.isOpen_range, isOpenEmbedding_inr hf⟩

/-- If `f : A → Y` is continuous and `A` is closed in `X`, then `inr A f` is a closed embedding. -/
theorem isClosedEmbedding_inr {A : Set X} {f : A → Y} (hf : Continuous f) (hA : IsClosed A) :
    IsClosedEmbedding (inr A f) :=
  ⟨isEmbedding_inr hf, isClosed_range_inr_iff.mpr hA⟩

/-- For continuous `f : A → Y`, `inr A f` is a closed embedding if and only if `A` is closed in
`X`. -/
theorem isClosedEmbedding_inr_iff {A : Set X} {f : A → Y} (hf : Continuous f) :
    IsClosedEmbedding (inr A f) ↔ IsClosed A :=
  ⟨fun h ↦ isClosed_range_inr_iff.mp h.isClosed_range, isClosedEmbedding_inr hf⟩

/-- When `A` is closed in `X` (with no continuity or injectivity hypothesis on `f`), restricting
`inl A f` to the open complement `Aᶜ` yields an open embedding `Aᶜ → AdjunctionSpace A f`. -/
theorem isOpenEmbedding_domRestrict_inl_compl {A : Set X} {f : A → Y} (hA : IsClosed A) :
    IsOpenEmbedding (Aᶜ.domRestrict (inl A f)) := by
  refine .of_continuous_injective_isOpenMap ((continuous_inl A f).comp continuous_subtype_val) ?_ ?_
  · intro a₁ a₂ h
    rcases inl_eq_inl_iff.mp h with heq | ⟨ha₁, _, _⟩
    · exact Subtype.ext heq
    · exact (a₁.2 ha₁).elim
  · intro U hU
    have himg : Aᶜ.domRestrict (inl A f) '' U = inl A f '' (Subtype.val '' U) := by
      ext z
      simp only [mem_image, domRestrict_apply, Subtype.exists]
      exact ⟨fun ⟨x, hxAc, hxU, hzx⟩ ↦ ⟨x, ⟨x, hxAc, hxU, rfl⟩, hzx⟩,
        fun ⟨_, ⟨x, hxAc, hxU, rfl⟩, hzx⟩ ↦ ⟨x, hxAc, hxU, hzx⟩⟩
    have hdisj : (Subtype.val : A → X) ⁻¹' (Subtype.val '' U) = ∅ := by
      ext ⟨a, haA⟩
      simp only [mem_preimage, mem_image, Subtype.exists, mem_empty_iff_false, iff_false]
      rintro ⟨x, hxAc, _, rfl⟩
      exact hxAc haA
    rw [himg, isOpen_iff, preimage_inl_image_inl, preimage_inr_image_inl, hdisj, image_empty,
      preimage_empty, image_empty, union_empty]
    exact ⟨hA.isOpen_compl.isOpenMap_subtype_val U hU, isOpen_empty⟩

/-- If `f : A → Y` is injective and open, then `inl A f : X → AdjunctionSpace A f` is an open
topological embedding (without requiring `A` to be open in `X` or `f` to be continuous). -/
theorem isOpenEmbedding_inl {A : Set X} {f : A → Y} (hf_inj : Injective f)
    (hf_open : IsOpenMap f) : IsOpenEmbedding (inl A f) :=
  .of_continuous_injective_isOpenMap (continuous_inl A f) (injective_inl_of_injective hf_inj)
    (isOpenMap_inl hf_inj hf_open)

/-- If `f : A → Y` is injective and open, then `inl A f : X → AdjunctionSpace A f` is a topological
embedding. -/
theorem isEmbedding_inl {A : Set X} {f : A → Y} (hf_inj : Injective f) (hf_open : IsOpenMap f) :
    IsEmbedding (inl A f) :=
  (isOpenEmbedding_inl hf_inj hf_open).isEmbedding

/-- Combined open-embedding corollary: if `A` is open in `X` and `f : A → Y` is continuous,
injective, and open, then both canonical maps `inl A f` and `inr A f` are open embeddings. -/
theorem isOpenEmbedding_inl_and_inr {A : Set X} {f : A → Y} (hf : Continuous f) (hA : IsOpen A)
    (hf_inj : Injective f) (hf_open : IsOpenMap f) :
    IsOpenEmbedding (inl A f) ∧ IsOpenEmbedding (inr A f) :=
  ⟨isOpenEmbedding_inl hf_inj hf_open, isOpenEmbedding_inr hf hA⟩

/-! ### Part 4: Bases, connectedness, compactness, `T₁` separation, and witnesses -/

/-- If `BX` and `BY` are topological bases for `X` and `Y` and both canonical maps `inl A f` and
`inr A f` are open maps, then `(Set.image (inl A f) '' BX) ∪ (Set.image (inr A f) '' BY)` is a
topological basis for `AdjunctionSpace A f`. -/
theorem isTopologicalBasis_union_image {A : Set X} {f : A → Y} {BX : Set (Set X)}
    {BY : Set (Set Y)} (hBX : IsTopologicalBasis BX) (hBY : IsTopologicalBasis BY)
    (hinl : IsOpenMap (inl A f)) (hinr : IsOpenMap (inr A f)) :
    IsTopologicalBasis ((image (inl A f) '' BX) ∪ (image (inr A f) '' BY)) := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro W (⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩)
    · exact hinl U (hBX.isOpen hU)
    · exact hinr V (hBY.isOpen hV)
  · intro z W hzW hW
    induction z using induction_on with
    | hinl x =>
      obtain ⟨U, hUB, hxU, hUW⟩ :=
        hBX.exists_subset_of_mem_open hzW (hW.preimage (continuous_inl A f))
      exact ⟨inl A f '' U, .inl ⟨U, hUB, rfl⟩, mem_image_of_mem _ hxU, image_subset_iff.mpr hUW⟩
    | hinr y =>
      obtain ⟨V, hVB, hyV, hVW⟩ :=
        hBY.exists_subset_of_mem_open hzW (hW.preimage (continuous_inr A f))
      exact ⟨inr A f '' V, .inr ⟨V, hVB, rfl⟩, mem_image_of_mem _ hyV, image_subset_iff.mpr hVW⟩

/-- If `X` and `Y` are second-countable and both `inl A f` and `inr A f` are open maps, then
`AdjunctionSpace A f` is second-countable. -/
theorem secondCountableTopology {A : Set X} {f : A → Y} [SecondCountableTopology X]
    [SecondCountableTopology Y] (hinl : IsOpenMap (inl A f)) (hinr : IsOpenMap (inr A f)) :
    SecondCountableTopology (AdjunctionSpace A f) := by
  obtain ⟨BX, hBXc, _, hBX⟩ := exists_countable_basis X
  obtain ⟨BY, hBYc, _, hBY⟩ := exists_countable_basis Y
  exact ⟨(image (inl A f) '' BX) ∪ (image (inr A f) '' BY),
    (hBXc.image _).union (hBYc.image _),
    (isTopologicalBasis_union_image hBX hBY hinl hinr).eq_generateFrom⟩

/-- If `X` and `Y` are connected spaces and `A` is nonempty, then `AdjunctionSpace A f` is
connected (without any continuity or closedness assumption on `f` or `A`). -/
theorem connectedSpace [ConnectedSpace X] [ConnectedSpace Y] {A : Set X} (f : A → Y)
    (hA : A.Nonempty) : ConnectedSpace (AdjunctionSpace A f) := by
  obtain ⟨a, ha⟩ := hA
  refine connectedSpace_iff_univ.mpr ⟨⟨inl A f a, mem_univ _⟩, ?_⟩
  rw [← range_inl_union_range_inr A f]
  exact IsPreconnected.union (inl A f a) (mem_range_self a)
    ⟨f ⟨a, ha⟩, (inl_coe_eq_inr A f ⟨a, ha⟩).symm⟩
    (isPreconnected_range (continuous_inl A f))
    (isPreconnected_range (continuous_inr A f))

/-- Over connected spaces `X` and `Y`, `AdjunctionSpace A f` is connected if and only if `A` is
nonempty. -/
theorem connectedSpace_iff [ConnectedSpace X] [ConnectedSpace Y] {A : Set X} {f : A → Y} :
    ConnectedSpace (AdjunctionSpace A f) ↔ A.Nonempty := by
  refine ⟨fun hconn ↦ ?_, connectedSpace f⟩
  by_contra hA
  rw [not_nonempty_iff_eq_empty] at hA
  let _ := hconn
  have : ConnectedSpace (X ⊕ Y) :=
    (emptyHomeomorphOfEqEmpty f hA).surjective.connectedSpace
      (emptyHomeomorphOfEqEmpty f hA).continuous
  let φ : X ⊕ Y → Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true)
  have hφ : Continuous φ := continuous_const.sumElim continuous_const
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  have heq : φ (Sum.inl x₀) = φ (Sum.inr y₀) :=
    (isPreconnected_univ.image φ hφ.continuousOn).subsingleton
      (mem_image_of_mem φ (mem_univ _)) (mem_image_of_mem φ (mem_univ _))
  exact Bool.false_ne_true heq

/-- If `X` and `Y` are path-connected spaces and `A` is nonempty, then `AdjunctionSpace A f` is
path-connected. -/
theorem pathConnectedSpace [PathConnectedSpace X] [PathConnectedSpace Y] {A : Set X} (f : A → Y)
    (hA : A.Nonempty) : PathConnectedSpace (AdjunctionSpace A f) := by
  obtain ⟨a, ha⟩ := hA
  have hjoin : ∀ z : AdjunctionSpace A f, Joined (inl A f a) z := fun z ↦
    induction_on z
      (fun x ↦ (PathConnectedSpace.joined a x).map (continuous_inl A f))
      (fun y ↦ by
        rw [inl_coe_eq_inr A f ⟨a, ha⟩]
        exact (PathConnectedSpace.joined (f ⟨a, ha⟩) y).map (continuous_inr A f))
  exact { nonempty := ⟨inl A f a⟩, joined := fun z₁ z₂ ↦ (hjoin z₁).symm.trans (hjoin z₂) }

/-- Over path-connected spaces `X` and `Y`, `AdjunctionSpace A f` is path-connected if and only if
`A` is nonempty. -/
theorem pathConnectedSpace_iff [PathConnectedSpace X] [PathConnectedSpace Y] {A : Set X}
    {f : A → Y} : PathConnectedSpace (AdjunctionSpace A f) ↔ A.Nonempty :=
  ⟨fun h ↦ (let _ := h; (connectedSpace_iff (A := A) (f := f)).mp inferInstance),
    pathConnectedSpace f⟩

/-- If `X` and `Y` are compact spaces, then `AdjunctionSpace A f` is compact (unconditionally on
`A` and `f`). -/
@[expose] instance instCompactSpace (A : Set X) (f : A → Y) [CompactSpace X] [CompactSpace Y] :
    CompactSpace (AdjunctionSpace A f) :=
  (mk_surjective A f).compactSpace (continuous_mk A f)

/-- Named theorem form of `AdjunctionSpace.instCompactSpace`: `AdjunctionSpace A f` is compact
whenever `X` and `Y` are compact. -/
theorem compactSpace (A : Set X) (f : A → Y) [CompactSpace X] [CompactSpace Y] :
    CompactSpace (AdjunctionSpace A f) :=
  inferInstance

/-- If `X` and `Y` are `T₁` spaces and every point-fiber `f ⁻¹' {y}` is finite, then
`AdjunctionSpace A f` is a `T₁` space (without requiring `A` to be closed or `f` to be continuous).
-/
theorem t1Space_of_finite_fibers [T1Space X] [T1Space Y] {A : Set X} {f : A → Y}
    (hfin : ∀ y : Y, (f ⁻¹' {y}).Finite) : T1Space (AdjunctionSpace A f) where
  t1 z := by
    rw [isClosed_iff]
    refine ⟨?_, ?_⟩
    · induction z using induction_on with
      | hinl x =>
        by_cases hx : x ∈ A
        · rw [inl_coe_eq_inr A f ⟨x, hx⟩]
          have hpre : inl A f ⁻¹' {inr A f (f ⟨x, hx⟩)} =
              Subtype.val '' (f ⁻¹' {f ⟨x, hx⟩}) := by
            simpa only [image_singleton] using preimage_inl_image_inr A f {f ⟨x, hx⟩}
          rw [hpre]
          exact ((hfin _).image Subtype.val).isClosed
        · have hpre : inl A f ⁻¹' {inl A f x} = {x} := by
            ext x'
            simp only [mem_preimage, mem_singleton_iff, inl_eq_inl_iff]
            exact ⟨fun h ↦ (h.resolve_right fun ⟨_, hxA, _⟩ ↦ hx hxA), .inl⟩
          rw [hpre]
          exact isClosed_singleton
      | hinr y =>
        have hpre : inl A f ⁻¹' {inr A f y} = Subtype.val '' (f ⁻¹' {y}) := by
          simpa only [image_singleton] using preimage_inl_image_inr A f {y}
        rw [hpre]
        exact ((hfin y).image Subtype.val).isClosed
    · exact ((subsingleton_singleton.preimage (injective_inr A f)).finite).isClosed

/-- If `X` and `Y` are `T₁` spaces and `f : A → Y` is injective, then `AdjunctionSpace A f` is a
`T₁` space. -/
theorem t1Space_of_injective [T1Space X] [T1Space Y] {A : Set X} {f : A → Y}
    (hf_inj : Injective f) : T1Space (AdjunctionSpace A f) :=
  t1Space_of_finite_fibers fun _ ↦ (subsingleton_singleton.preimage hf_inj).finite

end Topology

/-! ### Part 5: Domain-authentic nontrivial witnesses over `ℝ` -/

section RealWitnesses

/-- The two origins `inl (Set.Iio 0) Subtype.val 0` and `inr (Set.Iio 0) Subtype.val 0` are
distinct in the adjunction space gluing `ℝ` to `ℝ` along `(-∞, 0)`. -/
theorem inl_zero_ne_inr_zero_Iio :
    inl (Set.Iio (0 : ℝ)) Subtype.val 0 ≠ inr (Set.Iio (0 : ℝ)) Subtype.val 0 := by
  rw [Ne, inl_eq_inr_iff]
  rintro ⟨h0, _⟩
  exact lt_irrefl (0 : ℝ) h0

/-- The line with two origins `AdjunctionSpace (Set.Iio (0 : ℝ)) Subtype.val` is nontrivial. -/
@[expose] instance instNontrivialIioZero :
    Nontrivial (AdjunctionSpace (Set.Iio (0 : ℝ)) (Subtype.val : Set.Iio (0 : ℝ) → ℝ)) :=
  ⟨inl _ _ 0, inr _ _ 0, inl_zero_ne_inr_zero_Iio⟩

/-- Every pair of open neighborhoods of the two origins `inl ... 0` and `inr ... 0` in
`AdjunctionSpace (Set.Iio (0 : ℝ)) Subtype.val` has nonempty intersection. -/
theorem nonempty_inter_open_nhds_Iio_zero
    {U V : Set (AdjunctionSpace (Set.Iio (0 : ℝ)) (Subtype.val : Set.Iio (0 : ℝ) → ℝ))}
    (hU : IsOpen U) (hV : IsOpen V)
    (h0U : inl (Set.Iio (0 : ℝ)) Subtype.val 0 ∈ U)
    (h0V : inr (Set.Iio (0 : ℝ)) Subtype.val 0 ∈ V) :
    (U ∩ V).Nonempty := by
  obtain ⟨ε₁, hε₁, hball₁⟩ :=
    Metric.isOpen_iff.mp (hU.preimage (continuous_inl _ _)) 0 h0U
  obtain ⟨ε₂, hε₂, hball₂⟩ :=
    Metric.isOpen_iff.mp (hV.preimage (continuous_inr _ _)) 0 h0V
  let δ : ℝ := min ε₁ ε₂ / 2
  have hδ : 0 < δ := half_pos (lt_min hε₁ hε₂)
  have hxA : -δ ∈ Set.Iio (0 : ℝ) := neg_lt_zero.mpr hδ
  have hx₁ : -δ ∈ Metric.ball (0 : ℝ) ε₁ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ]
    exact (half_lt_self (lt_min hε₁ hε₂)).trans_le (min_le_left ε₁ ε₂)
  have hx₂ : -δ ∈ Metric.ball (0 : ℝ) ε₂ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ]
    exact (half_lt_self (lt_min hε₁ hε₂)).trans_le (min_le_right ε₁ ε₂)
  refine ⟨inl (Set.Iio (0 : ℝ)) Subtype.val (-δ), hball₁ hx₁, ?_⟩
  rw [inl_coe_eq_inr (Set.Iio (0 : ℝ)) Subtype.val ⟨-δ, hxA⟩]
  exact hball₂ hx₂

/-- Gluing `ℝ` to `ℝ` along `Set.Iio (0 : ℝ)` via `Subtype.val` is not Hausdorff. -/
theorem not_t2Space_Iio_zero :
    ¬ T2Space (AdjunctionSpace (Set.Iio (0 : ℝ)) (Subtype.val : Set.Iio (0 : ℝ) → ℝ)) := by
  intro ht2
  obtain ⟨U, V, hU, hV, h0U, h0V, hdisj⟩ :=
    @t2_separation _ _ ht2 _ _ inl_zero_ne_inr_zero_Iio
  obtain ⟨z, hzU, hzV⟩ := nonempty_inter_open_nhds_Iio_zero hU hV h0U h0V
  exact disjoint_left.mp hdisj hzU hzV

/- Line with two origins witness: gluing `ℝ` to `ℝ` along the open half-line `Set.Iio (0 : ℝ)` via
`Subtype.val` yields a connected, path-connected, second-countable, `T₁`, non-Hausdorff adjunction
space in which both canonical maps `inl` and `inr` are open embeddings and `inl 0 ≠ inr 0` cannot
be separated by disjoint open neighborhoods. -/
example :
    let A : Set ℝ := Set.Iio 0
    let f : A → ℝ := Subtype.val
    ConnectedSpace (AdjunctionSpace A f) ∧
      PathConnectedSpace (AdjunctionSpace A f) ∧
      SecondCountableTopology (AdjunctionSpace A f) ∧
      T1Space (AdjunctionSpace A f) ∧
      ¬ T2Space (AdjunctionSpace A f) ∧
      IsOpenEmbedding (inl A f) ∧
      IsOpenEmbedding (inr A f) ∧
      inl A f 0 ≠ inr A f 0 := by
  dsimp only
  have hne : (Set.Iio (0 : ℝ)).Nonempty := ⟨-1, by norm_num⟩
  have hemb := isOpenEmbedding_inl_and_inr (A := Set.Iio (0 : ℝ)) (f := Subtype.val)
    continuous_subtype_val isOpen_Iio Subtype.val_injective isOpen_Iio.isOpenMap_subtype_val
  exact ⟨connectedSpace Subtype.val hne,
    pathConnectedSpace Subtype.val hne,
    secondCountableTopology hemb.1.isOpenMap hemb.2.isOpenMap,
    t1Space_of_injective Subtype.val_injective,
    not_t2Space_Iio_zero,
    hemb.1, hemb.2, inl_zero_ne_inr_zero_Iio⟩

/-- Gluing `ℝ` to `ℝ` along `Set.Ioo (0 : ℝ) 1` via the constant map `fun _ ↦ (0 : ℝ)` produces a
nontrivial adjunction space because `inr` remains injective. -/
@[expose] instance instNontrivialConstIooZeroOne :
    Nontrivial (AdjunctionSpace (Set.Ioo (0 : ℝ) 1) (fun _ ↦ (0 : ℝ))) :=
  ⟨inr _ _ 0, inr _ _ 1, fun h ↦ zero_ne_one (inr_eq_inr_iff.mp h)⟩

/-- **Sharpness of `injective_inl_iff` on `ℝ`**: gluing `ℝ` to `ℝ` along `Set.Ioo (0 : ℝ) 1` via
the continuous constant map `fun _ ↦ (0 : ℝ)` makes `inr` a topological embedding while `inl` fails
to be injective (hence fails to be a topological embedding). -/
theorem not_injective_inl_const_Ioo_zero_one :
    let A : Set ℝ := Set.Ioo 0 1
    let f : A → ℝ := fun _ ↦ 0
    IsEmbedding (inr A f) ∧ ¬ Injective (inl A f) ∧ ¬ IsEmbedding (inl A f) := by
  dsimp only
  have hnotinj : ¬ Injective (inl (Set.Ioo (0 : ℝ) 1) (fun _ ↦ (0 : ℝ))) := by
    intro hinj
    have h14 : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    have h34 : (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    have heq : inl (Set.Ioo (0 : ℝ) 1) (fun _ ↦ (0 : ℝ)) (1 / 4) =
        inl (Set.Ioo (0 : ℝ) 1) (fun _ ↦ (0 : ℝ)) (3 / 4) :=
      inl_eq_inl_iff.mpr (.inr ⟨h14, h34, rfl⟩)
    have hval : (1 / 4 : ℝ) = 3 / 4 := hinj heq
    norm_num at hval
  exact ⟨isEmbedding_inr continuous_const, hnotinj, fun hemb ↦ hnotinj hemb.injective⟩

end RealWitnesses

end AdjunctionSpace

end PaperLib.TopologicalSpace
