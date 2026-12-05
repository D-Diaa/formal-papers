/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.Universal.RelationAlgebra.Basic
public import PaperLib.Algebra.Universal.RelationAlgebra.Reduct
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Data.Finset.BooleanAlgebra

/-!
# Ramsey Edge Colourings and Ramsey Relation Algebras

Develops complete-graph Ramsey edge colourings (`SimpleGraph.TopEdgeLabeling`), constructs the
finite integral symmetric relation algebra `PaperLib.RelationAlgebra.RamseyAlgebra n`, and
establishes the equivalence between proper finite representations of `RamseyAlgebra n` and finite
`n`-colour Ramsey colourings, proved in Lean with standard Lean axioms.

## Main definitions

- `PaperLib.SimpleGraph.TopEdgeLabeling.HasNoMonochromaticTriangles`,
  `PaperLib.SimpleGraph.TopEdgeLabeling.EveryVertexIncidentAllColors`,
  `PaperLib.SimpleGraph.TopEdgeLabeling.HasMandatoryTriangles`,
  `PaperLib.SimpleGraph.TopEdgeLabeling.IsRamseyColoring`: complete-graph Ramsey edge colourings.
- `PaperLib.RelationAlgebra.RamseyAtom`, `PaperLib.RelationAlgebra.RamseyAlgebra`: the finite
  integral symmetric `n`-colour Ramsey relation algebra.
- `PaperLib.RelationAlgebra.coloringRelMap`, `PaperLib.RelationAlgebra.coloringRelMapEmbedding`,
  `PaperLib.RelationAlgebra.squareProperRepresentationOfIsRamseyColoring`,
  `PaperLib.RelationAlgebra.properRepresentationOfIsRamseyColoring`: proper representations induced
  by Ramsey colourings.
- `PaperLib.RelationAlgebra.coloringOfProperRepresentationOnClass`,
  `PaperLib.RelationAlgebra.coloringOfProperRepresentation`: Ramsey colourings extracted from
  proper representations.

## Main results

- `PaperLib.SimpleGraph.TopEdgeLabeling.isRamseyColoring_iff_decomposition`: graph-decomposition
  characterization of Ramsey colourings.
- `PaperLib.RelationAlgebra.instRelationAlgebraRamseyAlgebra`,
  `PaperLib.RelationAlgebra.instIsIntegralRamseyAlgebra`: Tarski relation algebra and integrality
  structures on `RamseyAlgebra n`.
- `PaperLib.RelationAlgebra.isFinitelyRepresentable_ramseyAlgebra_iff`: finite representability of
  `RamseyAlgebra n` is equivalent to the existence of a finite `n`-colour Ramsey colouring.

## References

- Stephen D. Comer, *Color schemes forbidding monochrome triangles*, Congressus Numerantium 39
  (1983), 231–236.
- Robin Hirsch and Ian Hodkinson, *Relation Algebras by Games*, Studies in Logic and the
  Foundations of Mathematics 147, Elsevier, 2002, ISBN:978-0-444-50932-1.
-/

public section

universe u v w

namespace PaperLib

namespace SimpleGraph.TopEdgeLabeling

open _root_.SimpleGraph (TopEdgeLabeling EdgeLabeling)
open _root_.SimpleGraph.TopEdgeLabeling

variable {V : Type u} {V' : Type w} {C : Type v} {C' : Type*}

/-! ### Part 1: Ramsey Edge Colourings of Complete Graphs -/

/-- A colouring `c : TopEdgeLabeling V C` has no monochromatic triangles if no three distinct
vertices form a triangle whose three edges receive the same colour. -/
def HasNoMonochromaticTriangles (c : TopEdgeLabeling V C) : Prop :=
  ∀ ⦃x y z : V⦄ (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z),
    ¬ (c.get x y hxy = c.get y z hyz ∧ c.get y z hyz = c.get x z hxz)

theorem hasNoMonochromaticTriangles_def (c : TopEdgeLabeling V C) :
    HasNoMonochromaticTriangles c ↔
      ∀ ⦃x y z : V⦄ (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z),
        ¬ (c.get x y hxy = c.get y z hyz ∧ c.get y z hyz = c.get x z hxz) := Iff.rfl

/-- Having no monochromatic triangles is equivalent to every `c.labelGraph i` being
triangle-free (`CliqueFree 3`). -/
theorem hasNoMonochromaticTriangles_iff_forall_cliqueFree (c : TopEdgeLabeling V C) :
    HasNoMonochromaticTriangles c ↔ ∀ i : C, (c.labelGraph i).CliqueFree 3 := by
  classical
  refine ⟨fun hc i t ht ↦ ?_, fun hc x y z hxy hyz hxz ⟨h1, h2⟩ ↦ ?_⟩
  · obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp ht.card_eq
    have a1 := (labelGraph_adj x y).mp (ht.isClique (by simp) (by simp) hxy)
    have a2 := (labelGraph_adj y z).mp (ht.isClique (by simp) (by simp) hyz)
    have a3 := (labelGraph_adj x z).mp (ht.isClique (by simp) (by simp) hxz)
    exact hc a1.1 a2.1 a3.1 ⟨a1.2.trans a2.2.symm, a2.2.trans a3.2.symm⟩
  · refine hc (c.get x y hxy) {x, y, z} ⟨fun a ha b hb hab ↦ ?_,
        by simp [Finset.card_insert_of_notMem, hxy, hxz, hyz]⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rw [labelGraph_adj]; rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    exacts [(hab rfl).elim, ⟨hxy, rfl⟩, ⟨hxz, (h1.trans h2).symm⟩,
      ⟨hxy.symm, by rw [c.get_comm]⟩, (hab rfl).elim, ⟨hyz, h1.symm⟩,
      ⟨hxz.symm, by rw [c.get_comm]; exact (h1.trans h2).symm⟩,
      ⟨hyz.symm, by rw [c.get_comm]; exact h1.symm⟩, (hab rfl).elim]

/-- Every vertex is incident to at least one edge of every colour in `C`. -/
def EveryVertexIncidentAllColors (c : TopEdgeLabeling V C) : Prop :=
  ∀ (x : V) (i : C), ∃ (y : V) (hxy : x ≠ y), c.get x y hxy = i

theorem everyVertexIncidentAllColors_def (c : TopEdgeLabeling V C) :
    EveryVertexIncidentAllColors c ↔
      ∀ (x : V) (i : C), ∃ (y : V) (hxy : x ≠ y), c.get x y hxy = i := Iff.rfl

theorem everyVertexIncidentAllColors_iff_labelGraph (c : TopEdgeLabeling V C) :
    EveryVertexIncidentAllColors c ↔ ∀ (x : V) (i : C), ∃ y : V, (c.labelGraph i).Adj x y := by
  simp only [EveryVertexIncidentAllColors, labelGraph_adj]

/-- Over a nonempty vertex type, `EveryVertexIncidentAllColors` implies `c` is surjective. -/
theorem EveryVertexIncidentAllColors.surjective [Nonempty V] {c : TopEdgeLabeling V C}
    (hc : EveryVertexIncidentAllColors c) : Function.Surjective c := fun i ↦
  let ⟨y, hxy, hy⟩ := hc (Classical.arbitrary V) i; ⟨⟨s(Classical.arbitrary V, y), hxy⟩, hy⟩

/-- Every non-monochromatic triangle pattern among colours appearing in `c` is realized on
every edge `(x, y)` whose colour differs from at least one of the other two colours. -/
def HasMandatoryTriangles (c : TopEdgeLabeling V C) : Prop :=
  ∀ ⦃x y : V⦄ (hxy : x ≠ y) ⦃cj ck : C⦄,
    cj ∈ Set.range c → ck ∈ Set.range c → (cj ≠ c.get x y hxy ∨ ck ≠ c.get x y hxy) →
    ∃ (z : V) (hxz : x ≠ z) (hzy : z ≠ y), c.get x z hxz = cj ∧ c.get z y hzy = ck

theorem hasMandatoryTriangles_def (c : TopEdgeLabeling V C) :
    HasMandatoryTriangles c ↔
      ∀ ⦃x y : V⦄ (hxy : x ≠ y) ⦃cj ck : C⦄,
        cj ∈ Set.range c → ck ∈ Set.range c → (cj ≠ c.get x y hxy ∨ ck ≠ c.get x y hxy) →
        ∃ (z : V) (hxz : x ≠ z) (hzy : z ≠ y), c.get x z hxz = cj ∧ c.get z y hzy = ck := Iff.rfl

/-- Equivalent formulation of `HasMandatoryTriangles` via `1 < ({c.get x y hxy, cj, ck}).card`. -/
theorem hasMandatoryTriangles_iff_card_gt_one [DecidableEq C] (c : TopEdgeLabeling V C) :
    HasMandatoryTriangles c ↔
      ∀ ⦃x y : V⦄ (hxy : x ≠ y) ⦃cj ck : C⦄, cj ∈ Set.range c → ck ∈ Set.range c →
        1 < ({c.get x y hxy, cj, ck} : Finset C).card →
        ∃ (z : V) (hxz : x ≠ z) (hzy : z ≠ y), c.get x z hxz = cj ∧ c.get z y hzy = ck := by
  suffices ∀ ci cj ck : C, cj ≠ ci ∨ ck ≠ ci ↔ 1 < ({ci, cj, ck} : Finset C).card by
    simp only [HasMandatoryTriangles, this]
  refine fun ci cj ck ↦ ⟨fun h ↦ h.elim
    (fun hj ↦ lt_of_lt_of_le (by have := Finset.card_pair hj.symm; omega)
      (Finset.card_le_card (by intro a ha; aesop : ({ci, cj} : Finset C) ⊆ {ci, cj, ck})))
    (fun hk ↦ lt_of_lt_of_le (by have := Finset.card_pair hk.symm; omega)
      (Finset.card_le_card (by intro a ha; aesop : ({ci, ck} : Finset C) ⊆ {ci, cj, ck}))),
    fun h ↦ by by_contra! h'; rcases h' with ⟨rfl, rfl⟩; simp at h⟩

/-- A complete-graph edge colouring `c` is a *Ramsey colouring* if `c` is surjective, has no
monochromatic triangles, and realizes every non-monochromatic triangle on every edge. -/
def IsRamseyColoring (c : TopEdgeLabeling V C) : Prop :=
  Function.Surjective c ∧ HasNoMonochromaticTriangles c ∧ HasMandatoryTriangles c

theorem isRamseyColoring_def (c : TopEdgeLabeling V C) :
    IsRamseyColoring c ↔
      Function.Surjective c ∧ HasNoMonochromaticTriangles c ∧ HasMandatoryTriangles c := Iff.rfl

/-- Surjectivity component of `IsRamseyColoring`. -/
theorem IsRamseyColoring.surjective {c : TopEdgeLabeling V C}
    (hc : IsRamseyColoring c) : Function.Surjective c := hc.1

/-- Triangle-freeness component of `IsRamseyColoring`. -/
theorem IsRamseyColoring.hasNoMonochromaticTriangles {c : TopEdgeLabeling V C}
    (hc : IsRamseyColoring c) : HasNoMonochromaticTriangles c := hc.2.1

/-- Mandatory-triangle component of `IsRamseyColoring`. -/
theorem IsRamseyColoring.hasMandatoryTriangles {c : TopEdgeLabeling V C}
    (hc : IsRamseyColoring c) : HasMandatoryTriangles c := hc.2.2

/-- In any Ramsey colouring, every vertex is incident to every colour (unconditionally). -/
theorem IsRamseyColoring.everyVertexIncidentAllColors {c : TopEdgeLabeling V C}
    (hc : IsRamseyColoring c) : EveryVertexIncidentAllColors c := by
  classical
  intro x i; obtain ⟨⟨e, he⟩, hce⟩ := hc.surjective i
  induction e using Sym2.inductionOn with | _ u v =>
    by_cases hxu : x = u
    · exact hxu ▸ ⟨v, he, hce⟩
    · exact if hcol : c.get x u hxu = i then ⟨u, hxu, hcol⟩ else
        (hc.hasMandatoryTriangles hxu (Set.mem_range.mpr (hc.surjective i))
          (Set.mem_range.mpr (hc.surjective i)) (Or.inl (Ne.symm hcol))).elim
          fun z ⟨hxz, _, hz1, _⟩ ↦ ⟨z, hxz, hz1⟩

/-- If `C` has a unique colour, any Ramsey colouring forces `V` to have two distinct vertices. -/
theorem IsRamseyColoring.exists_two_eq_of_subsingleton [Subsingleton C] [Nonempty C]
    {c : TopEdgeLabeling V C} (hc : IsRamseyColoring c) :
    ∃ u v : V, u ≠ v ∧ ∀ w : V, w = u ∨ w = v := by
  classical
  obtain ⟨⟨e, he⟩, _⟩ := hc.surjective (Classical.arbitrary C)
  induction e using Sym2.inductionOn with | _ u v =>
    have huv : u ≠ v := he
    exact ⟨u, v, huv, fun w ↦ by
      by_contra! h; exact hc.hasNoMonochromaticTriangles huv h.2.symm h.1.symm
        ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- If `C` has a unique colour and `V` is finite, any Ramsey colouring satisfies `|V| = 2`. -/
theorem IsRamseyColoring.card_eq_two_of_subsingleton [Subsingleton C] [Nonempty C] [Fintype V]
    {c : TopEdgeLabeling V C} (hc : IsRamseyColoring c) : Fintype.card V = 2 := by
  classical
  obtain ⟨u, v, huv, hmem⟩ := hc.exists_two_eq_of_subsingleton
  rw [Fintype.card, show (Finset.univ : Finset V) = {u, v} by ext w; simp [hmem w],
    Finset.card_pair huv]

/-- Graph-decomposition characterization of `IsRamseyColoring` over a nonempty vertex type. -/
theorem isRamseyColoring_iff_decomposition [Nonempty V] (c : TopEdgeLabeling V C) :
    IsRamseyColoring c ↔
      EveryVertexIncidentAllColors c ∧ (∀ i : C, (c.labelGraph i).CliqueFree 3) ∧
      (∀ ⦃i j k : C⦄, (j ≠ i ∨ k ≠ i) → ∀ x y : V, (c.labelGraph i).Adj x y →
        ∃ z : V, (c.labelGraph j).Adj x z ∧ (c.labelGraph k).Adj z y) := by
  refine ⟨fun hc ↦ ⟨hc.everyVertexIncidentAllColors,
      (hasNoMonochromaticTriangles_iff_forall_cliqueFree c).mp hc.hasNoMonochromaticTriangles,
      fun i j k hne x y hadj ↦ ?_⟩,
    fun ⟨hinc, hcf, hman⟩ ↦ ⟨hinc.surjective,
      (hasNoMonochromaticTriangles_iff_forall_cliqueFree c).mpr hcf,
      fun x y hxy cj ck _ _ hne ↦ ?_⟩⟩
  · obtain ⟨hxy, rfl⟩ := (labelGraph_adj x y).mp hadj
    obtain ⟨z, hxz, hzy, h1, h2⟩ := hc.hasMandatoryTriangles hxy
      (Set.mem_range.mpr (hc.surjective j)) (Set.mem_range.mpr (hc.surjective k)) hne
    exact ⟨z, (labelGraph_adj x z).mpr ⟨hxz, h1⟩, (labelGraph_adj z y).mpr ⟨hzy, h2⟩⟩
  · obtain ⟨z, hxz, hzy⟩ := hman hne x y ((labelGraph_adj x y).mpr ⟨hxy, rfl⟩)
    exact ⟨z, ((labelGraph_adj x z).mp hxz).1, ((labelGraph_adj z y).mp hzy).1,
      ((labelGraph_adj x z).mp hxz).2, ((labelGraph_adj z y).mp hzy).2⟩

/-- Pulling back a Ramsey colouring along a vertex equivalence preserves `IsRamseyColoring`. -/
theorem IsRamseyColoring.pullback_equiv (e : V' ≃ V) {c : TopEdgeLabeling V C}
    (hc : IsRamseyColoring c) : IsRamseyColoring (c.pullback e.toEmbedding) := by
  refine ⟨fun i ↦ ?_, fun _ _ _ h1 h2 h3 ↦ hc.hasNoMonochromaticTriangles
      (e.injective.ne h1) (e.injective.ne h2) (e.injective.ne h3), fun x y hxy cj ck _ _ hne ↦ ?_⟩
  · obtain ⟨⟨ed, hed⟩, hce⟩ := hc.surjective i
    induction ed using Sym2.inductionOn with | _ u v =>
      exact ⟨⟨s(e.symm u, e.symm v), fun h ↦ hed (e.symm.injective h)⟩,
        by change c ⟨s(e (e.symm u), e (e.symm v)), _⟩ = i; simpa using hce⟩
  · obtain ⟨z, hxz, hzy, h1, h2⟩ := hc.hasMandatoryTriangles (e.injective.ne hxy)
      (Set.mem_range.mpr (hc.surjective cj)) (Set.mem_range.mpr (hc.surjective ck)) hne
    exact ⟨e.symm z, fun h ↦ hxz (congrArg e h |>.trans (e.apply_symm_apply z)),
      fun h ↦ hzy ((e.apply_symm_apply z).symm.trans (congrArg e h)),
      by change c.get (e x) (e (e.symm z)) _ = cj; simpa using h1,
      by change c.get (e (e.symm z)) (e y) _ = ck; simpa using h2⟩

/-- Relabelling colours along an equivalence preserves `IsRamseyColoring`. -/
theorem IsRamseyColoring.map_colorEquiv (e : C ≃ C') {c : TopEdgeLabeling V C}
    (hc : IsRamseyColoring c) : IsRamseyColoring (c.compRight e) := by
  refine ⟨e.surjective.comp hc.surjective, fun _ _ _ h1 h2 h3 ⟨ha, hb⟩ ↦
      hc.hasNoMonochromaticTriangles h1 h2 h3 ⟨e.injective ha, e.injective hb⟩,
      fun x y hxy cj' ck' _ _ hne ↦ ?_⟩
  have hne' : e.symm cj' ≠ c.get x y hxy ∨ e.symm ck' ≠ c.get x y hxy :=
    hne.elim (fun h ↦ Or.inl fun q ↦ h (by simpa using congrArg e q))
      (fun h ↦ Or.inr fun q ↦ h (by simpa using congrArg e q))
  obtain ⟨z, hxz, hzy, h1, h2⟩ := hc.hasMandatoryTriangles hxy
    (Set.mem_range.mpr (hc.surjective (e.symm cj')))
    (Set.mem_range.mpr (hc.surjective (e.symm ck'))) hne'
  exact ⟨z, hxz, hzy, by simp [h1], by simp [h2]⟩

/-- There is no `1`-colour Ramsey colouring on `3` vertices. -/
theorem not_isRamseyColoring_fin_three_one (c : TopEdgeLabeling (Fin 3) (Fin 1)) :
    ¬ IsRamseyColoring c := fun hc ↦
  hc.hasNoMonochromaticTriangles (x := 0) (y := 1) (z := 2)
    (by decide) (by decide) (by decide) ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

end SimpleGraph.TopEdgeLabeling

/-! ### Part 2: The `n`-Colour Ramsey Relation Algebra -/

namespace RelationAlgebra

open _root_.FirstOrder _root_.SimpleGraph PaperLib.SimpleGraph.TopEdgeLabeling
open scoped _root_.FirstOrder

/-- Atoms of the `n`-colour Ramsey relation algebra: `.id` and `.div i` (`i : Fin n`). -/
inductive RamseyAtom (n : ℕ) : Type | id | div (i : Fin n)

/-- Computable decidable equality on `RamseyAtom n`. -/
instance instDecidableEqRamseyAtom (n : ℕ) : DecidableEq (RamseyAtom n)
  | .id, .id => isTrue rfl | .id, .div _ => isFalse fun h ↦ by cases h
  | .div _, .id => isFalse fun h ↦ by cases h
  | .div i, .div j => if h : i = j then isTrue (congrArg _ h)
    else isFalse fun h' ↦ h (RamseyAtom.div.inj h')

/-- Finite enumeration of all atoms of `RamseyAtom n`. -/
instance instFintypeRamseyAtom (n : ℕ) : Fintype (RamseyAtom n) where
  elems := Finset.cons .id (Finset.univ.map ⟨.div, fun _ _ h ↦ RamseyAtom.div.inj h⟩) (by simp)
  complete | .id => by simp | .div i => Finset.mem_cons_of_mem <|
    Finset.mem_map.mpr ⟨i, by simp, rfl⟩

/-- `RamseyAtom n` has exactly `n + 1` atoms. -/
@[simp] theorem card_ramseyAtom (n : ℕ) : Fintype.card (RamseyAtom n) = n + 1 := by
  have hnot : (RamseyAtom.id : RamseyAtom n) ∉
      Finset.univ.map ⟨.div, fun _ _ h ↦ RamseyAtom.div.inj h⟩ := by simp
  change (Finset.cons (RamseyAtom.id : RamseyAtom n)
    (Finset.univ.map ⟨.div, fun _ _ h ↦ RamseyAtom.div.inj h⟩) hnot).card = n + 1
  simp

/-- The `n`-colour Ramsey relation algebra, realized concretely as subsets of `RamseyAtom n`. -/
@[ext] structure RamseyAlgebra (n : ℕ) : Type where
  /-- The underlying finite set of atoms belonging to this element. -/
  atoms : Finset (RamseyAtom n)

/-- Computable decidable equality on `RamseyAlgebra n`. -/
instance instDecidableEqRamseyAlgebra (n : ℕ) : DecidableEq (RamseyAlgebra n)
  | ⟨a⟩, ⟨b⟩ => decidable_of_iff (a = b) (by constructor <;> rintro ⟨⟩ <;> rfl)

namespace RamseyAlgebra

/-- Equivalence between `RamseyAlgebra n` and `Finset (RamseyAtom n)`. -/
@[expose] def equivFinset (n : ℕ) : RamseyAlgebra n ≃ Finset (RamseyAtom n) where
  toFun x := x.atoms; invFun s := ⟨s⟩; left_inv _ := rfl; right_inv _ := rfl

/-- Finite enumeration of `RamseyAlgebra n`. -/
instance instFintype (n : ℕ) : Fintype (RamseyAlgebra n) :=
  Fintype.ofEquiv (Finset (RamseyAtom n)) (equivFinset n).symm

/-- `RamseyAlgebra n` has `2 ^ (n + 1)` elements. -/
@[simp] theorem card_ramseyAlgebra (n : ℕ) : Fintype.card (RamseyAlgebra n) = 2 ^ (n + 1) := by
  rw [Fintype.card_congr (equivFinset n), Fintype.card_finset, card_ramseyAtom]

/-- Computable Boolean algebra structure on `RamseyAlgebra n` induced from `Finset`. -/
instance instBooleanAlgebra (n : ℕ) : BooleanAlgebra (RamseyAlgebra n) where
  le x y := x.atoms ≤ y.atoms; lt x y := x.atoms < y.atoms
  bot := ⟨⊥⟩; top := ⟨⊤⟩; sup x y := ⟨x.atoms ⊔ y.atoms⟩; inf x y := ⟨x.atoms ⊓ y.atoms⟩
  compl x := ⟨x.atomsᶜ⟩; sdiff x y := ⟨x.atoms \ y.atoms⟩; himp x y := ⟨x.atoms ⇨ y.atoms⟩
  le_refl x := le_refl x.atoms; le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := RamseyAlgebra.ext (le_antisymm h1 h2)
  le_sup_left _ _ := le_sup_left; le_sup_right _ _ := le_sup_right; sup_le _ _ _ := sup_le
  inf_le_left _ _ := inf_le_left; inf_le_right _ _ := inf_le_right; le_inf _ _ _ := le_inf
  le_top _ := le_top; bot_le _ := bot_le; le_sup_inf _ _ _ := @le_sup_inf _ _ _ _ _
  inf_compl_le_bot x := (inf_compl_eq_bot : x.atoms ⊓ x.atomsᶜ = ⊥).le
  top_le_sup_compl x := (sup_compl_eq_top : x.atoms ⊔ x.atomsᶜ = ⊤).ge
  sdiff_eq _ _ := RamseyAlgebra.ext sdiff_eq; himp_eq _ _ := RamseyAlgebra.ext himp_eq

/-- Embed a single atom `a : RamseyAtom n` into `RamseyAlgebra n`. -/
@[expose] def atom {n : ℕ} (a : RamseyAtom n) : RamseyAlgebra n := ⟨{a}⟩

/-- The identity atom `1' = {.id}` in `RamseyAlgebra n`. -/
@[expose] def idAtom {n : ℕ} : RamseyAlgebra n := atom .id

/-- The diversity atom corresponding to colour `i : Fin n`. -/
@[expose] def divAtom {n : ℕ} (i : Fin n) : RamseyAlgebra n := atom (.div i)

/-- Atomic relative product table in `RamseyAlgebra n`. -/
@[expose] def atomMul {n : ℕ} : RamseyAtom n → RamseyAtom n → Finset (RamseyAtom n)
  | .id, b => {b}
  | a, .id => {a}
  | .div i, .div j => if i = j then ({RamseyAtom.div i}ᶜ : Finset (RamseyAtom n))
    else ({RamseyAtom.id}ᶜ : Finset (RamseyAtom n))

/-- Relative identity `1 = idAtom` in `RamseyAlgebra n`. -/
instance instOne (n : ℕ) : One (RamseyAlgebra n) where one := idAtom

/-- Converse on `RamseyAlgebra n` (identity map, as every atom is symmetric). -/
instance instStar (n : ℕ) : Star (RamseyAlgebra n) where star x := x

/-- Relative multiplication on `RamseyAlgebra n` lifted from `atomMul`. -/
instance instMul (n : ℕ) : Mul (RamseyAlgebra n) where
  mul x y := ⟨x.atoms.biUnion fun a ↦ y.atoms.biUnion fun b ↦ atomMul a b⟩

section
variable {n : ℕ}
@[simp] theorem equivFinset_apply (x : RamseyAlgebra n) : equivFinset n x = x.atoms := rfl

@[simp] theorem equivFinset_symm_apply (s : Finset (RamseyAtom n)) :
    (equivFinset n).symm s = ⟨s⟩ := rfl

@[simp] theorem atoms_bot : (⊥ : RamseyAlgebra n).atoms = ⊥ := rfl

@[simp] theorem atoms_top : (⊤ : RamseyAlgebra n).atoms = ⊤ := rfl

@[simp] theorem atoms_sup (x y : RamseyAlgebra n) : (x ⊔ y).atoms = x.atoms ⊔ y.atoms := rfl

@[simp] theorem atoms_inf (x y : RamseyAlgebra n) : (x ⊓ y).atoms = x.atoms ⊓ y.atoms := rfl

@[simp] theorem atoms_compl (x : RamseyAlgebra n) : xᶜ.atoms = x.atomsᶜ := rfl

@[simp] theorem atoms_sdiff (x y : RamseyAlgebra n) : (x \ y).atoms = x.atoms \ y.atoms := rfl

@[simp] theorem atoms_himp (x y : RamseyAlgebra n) : (x ⇨ y).atoms = x.atoms ⇨ y.atoms := rfl

theorem le_iff_atoms_le {x y : RamseyAlgebra n} : x ≤ y ↔ x.atoms ≤ y.atoms := Iff.rfl

theorem lt_iff_atoms_lt {x y : RamseyAlgebra n} : x < y ↔ x.atoms < y.atoms := Iff.rfl

theorem atom_def (a : RamseyAtom n) : atom a = ⟨{a}⟩ := rfl

@[simp] theorem atoms_atom (a : RamseyAtom n) : (atom a).atoms = {a} := rfl

@[simp] theorem atom_inj {a b : RamseyAtom n} : atom a = atom b ↔ a = b := by
  simp [RamseyAlgebra.ext_iff]

@[simp] theorem atom_le_iff {a : RamseyAtom n} {x : RamseyAlgebra n} :
    atom a ≤ x ↔ a ∈ x.atoms := by change ({a} : Finset (RamseyAtom n)) ⊆ x.atoms ↔ _; simp

theorem idAtom_def : (idAtom : RamseyAlgebra n) = atom .id := rfl

@[simp] theorem atoms_idAtom : (idAtom : RamseyAlgebra n).atoms = {.id} := rfl

theorem divAtom_def (i : Fin n) : divAtom i = atom (.div i) := rfl

@[simp] theorem atoms_divAtom (i : Fin n) : (divAtom i).atoms = {.div i} := rfl

@[simp] theorem divAtom_inj {i j : Fin n} : divAtom i = divAtom j ↔ i = j := by simp [divAtom]

theorem atomMul_id_left (b : RamseyAtom n) : atomMul .id b = {b} := rfl

theorem atomMul_id_right (a : RamseyAtom n) : atomMul a .id = {a} := by cases a <;> rfl

theorem atomMul_div_div (i j : Fin n) : atomMul (.div i) (.div j) =
    if i = j then ({RamseyAtom.div i}ᶜ : Finset _) else ({RamseyAtom.id}ᶜ : Finset _) := rfl

theorem one_def : (1 : RamseyAlgebra n) = idAtom := rfl

@[simp] theorem atoms_one : (1 : RamseyAlgebra n).atoms = {.id} := rfl

@[simp] theorem star_eq (x : RamseyAlgebra n) : star x = x := rfl

@[simp] theorem atoms_mul (x y : RamseyAlgebra n) :
    (x * y).atoms = x.atoms.biUnion fun a ↦ y.atoms.biUnion fun b ↦ atomMul a b := rfl

theorem mem_atoms_mul {x y : RamseyAlgebra n} {c : RamseyAtom n} :
    c ∈ (x * y).atoms ↔ ∃ a ∈ x.atoms, ∃ b ∈ y.atoms, c ∈ atomMul a b := by
  simp only [atoms_mul, Finset.mem_biUnion]
end

private theorem atomMul_comm {n : ℕ} (a b : RamseyAtom n) : atomMul a b = atomMul b a := by
  cases a with
  | id => rw [atomMul_id_left, atomMul_id_right]
  | div i => cases b with
    | id => rw [atomMul_id_left, atomMul_id_right]
    | div j =>
      rw [atomMul_div_div, atomMul_div_div]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]

/-- Relative multiplication in `RamseyAlgebra n` is commutative. -/
theorem mul_comm {n : ℕ} (x y : RamseyAlgebra n) : x * y = y * x := by
  ext c; simp only [mem_atoms_mul]
  exact ⟨fun ⟨a, ha, b, hb, hc⟩ ↦ ⟨b, hb, a, ha, atomMul_comm a b ▸ hc⟩,
    fun ⟨b, hb, a, ha, hc⟩ ↦ ⟨a, ha, b, hb, atomMul_comm b a ▸ hc⟩⟩

private theorem mem_atomMul_iff_peirce {n : ℕ} (c a b : RamseyAtom n) :
    c ∈ atomMul a b ↔ a ∈ atomMul c b := by
  cases c with
  | id =>
    cases a with
    | id => cases b <;> rfl
    | div i =>
      cases b with
      | id => simp [atomMul_id_right]
      | div j =>
        rw [atomMul_div_div, atomMul_id_left]
        split_ifs with h <;> simp [h, eq_comm]
  | div k =>
    cases a with
    | id =>
      cases b with
      | id => simp [atomMul_id_right]
      | div j =>
        rw [atomMul_id_left, atomMul_div_div]
        split_ifs with h <;> simp [h, eq_comm]
    | div i =>
      cases b with
      | id => simp [atomMul_id_right, eq_comm]
      | div j =>
        rw [atomMul_div_div, atomMul_div_div]
        split_ifs with h1 h2 h2
        · subst h1; simp_all
        · simp only [Finset.mem_compl, Finset.mem_singleton, RamseyAtom.div.injEq, reduceCtorEq,
            not_false_eq_true, iff_true]
          exact fun heq ↦ h2 (h1 ▸ heq)
        · simp only [Finset.mem_compl, Finset.mem_singleton, RamseyAtom.div.injEq, reduceCtorEq,
            not_false_eq_true, true_iff]
          exact fun heq ↦ h1 (heq ▸ h2)
        · simp

private theorem atom_mul_assoc_div {n : ℕ} (i j k : Fin n) :
    (divAtom i * divAtom j) * divAtom k = divAtom i * (divAtom j * divAtom k) := by
  by_cases hn : n = 1
  · subst hn; revert i j k; decide
  · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by have := i.isLt; omega)
    have htriple (p q r : Fin n) : (divAtom p * divAtom q) * divAtom r =
        if p = q ∧ q = r then (1 : RamseyAlgebra n)ᶜ else ⊤ := by
      ext c; obtain ⟨s, hsr⟩ := exists_ne r
      have hhat (x y : Fin n) : (divAtom x * divAtom y).atoms = atomMul (.div x) (.div y) := by
        ext e; simp
      change c ∈ ((divAtom p * divAtom q) * divAtom r).atoms ↔
        c ∈ (if p = q ∧ q = r then (1 : RamseyAlgebra n)ᶜ else ⊤).atoms
      simp only [mem_atoms_mul, hhat, atoms_divAtom, Finset.mem_singleton, exists_eq_left]
      by_cases hpq : p = q
      · subst hpq; by_cases hpr : p = r
        · subst hpr
          simp only [and_self, ↓reduceIte, atoms_compl, atoms_one, Finset.mem_compl,
            Finset.mem_singleton, atomMul_div_div]
          cases c with
          | id =>
            simp only [not_true_eq_false, iff_false, not_exists, not_and]
            intro a ha
            cases a with
            | id => simp [atomMul_id_left]
            | div u =>
              have hu : u ≠ p := by simpa using ha
              simp [atomMul_div_div, hu]
          | div u =>
            simp only [reduceCtorEq, not_false_eq_true, iff_true]
            exact ⟨.div s, by simp [hsr], by simp [atomMul_div_div, hsr]⟩
        · simp only [hpr, and_false, ↓reduceIte, atoms_top, Finset.top_eq_univ,
            Finset.mem_univ, iff_true, atomMul_div_div]
          cases c with
          | id => exact ⟨.div r, by simp [Ne.symm hpr], by simp [atomMul_div_div]⟩
          | div u =>
            by_cases hu : u = r
            · subst hu
              exact ⟨.id, by simp, by simp [atomMul_id_left]⟩
            · exact ⟨.div r, by simp [Ne.symm hpr], by simp [atomMul_div_div, hu]⟩
      · simp only [hpq, false_and, ↓reduceIte, atoms_top, Finset.top_eq_univ,
          Finset.mem_univ, iff_true, atomMul_div_div]
        cases c with
        | id => exact ⟨.div r, by simp, by simp [atomMul_div_div]⟩
        | div u => exact ⟨.div s, by simp, by simp [atomMul_div_div, hsr]⟩
    rw [htriple, mul_comm (divAtom i), mul_comm (divAtom j), htriple]
    simp only [and_comm, eq_comm]

private theorem mem_atomMul_assoc {n : ℕ} (a b c d : RamseyAtom n) :
    (∃ w ∈ atomMul a b, d ∈ atomMul w c) ↔ (∃ v ∈ atomMul b c, d ∈ atomMul a v) := by
  have hat (x y : RamseyAtom n) : (atom x * atom y).atoms = atomMul x y := by ext e; simp
  have h1 (x : RamseyAlgebra n) : atom .id * x = x := by ext e; simp [atomMul]
  have h2 (x : RamseyAlgebra n) : x * atom .id = x := by rw [mul_comm, h1]
  have hassoc : (atom a * atom b) * atom c = atom a * (atom b * atom c) := by
    cases a with | id => rw [h1, h1] | div i => cases b with | id => rw [h2, h1] | div j =>
      cases c with | id => rw [h2, h2] | div k => exact atom_mul_assoc_div i j k
  simpa [mem_atoms_mul, hat] using congrArg (fun x ↦ d ∈ x.atoms) hassoc

/-- Every `atom a` is an order-theoretic atom of `RamseyAlgebra n`. -/
theorem isAtom_atom {n : ℕ} (a : RamseyAtom n) : IsAtom (atom a) := by
  refine ⟨fun h ↦ by have := congrArg atoms h; simp at this, fun x hx ↦ ?_⟩
  rw [lt_iff_atoms_lt, atoms_atom] at hx; obtain ⟨hsub, hne⟩ := Finset.ssubset_iff_subset_ne.mp hx
  exact (Finset.subset_singleton_iff.mp hsub).elim RamseyAlgebra.ext (fun htop ↦ (hne htop).elim)

/-- Self-product of a diversity atom: `divAtom i * divAtom i = (divAtom i)ᶜ`. -/
theorem divAtom_mul_self {n : ℕ} (i : Fin n) : divAtom i * divAtom i = (divAtom i)ᶜ := by
  ext c; simp [atomMul]

/-- Product of distinct diversity atoms equals `1ᶜ`. -/
theorem divAtom_mul_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    divAtom i * divAtom j = (1 : RamseyAlgebra n)ᶜ := by ext c; simp [atomMul, hij]

/-- The diversity element `1ᶜ` is the supremum of all diversity atoms `divAtom i`. -/
theorem compl_one_eq_sup_divAtom (n : ℕ) : (1 : RamseyAlgebra n)ᶜ = Finset.univ.sup divAtom := by
  have hat (s : Finset (Fin n)) : (s.sup divAtom).atoms = s.sup fun i ↦ (divAtom i).atoms := by
    induction s using Finset.induction_on with
    | empty => simp | insert _ _ _ ih => simp [Finset.sup_insert, ih]
  ext c; rw [atoms_compl, atoms_one, hat, Finset.mem_compl, Finset.mem_singleton, Finset.mem_sup]
  cases c <;> simp

end RamseyAlgebra

/-- `RamseyAlgebra n` is a Tarski relation algebra for every `n : ℕ`. -/
instance instRelationAlgebraRamseyAlgebra (n : ℕ) : RelationAlgebra (RamseyAlgebra n) where
  toBooleanAlgebra := RamseyAlgebra.instBooleanAlgebra n
  toMonoid :=
    { mul_assoc := fun x y z ↦ by
        ext d; simp only [RamseyAlgebra.mem_atoms_mul]
        exact ⟨fun ⟨w, ⟨a, ha, b, hb, hw⟩, c, hc, hd⟩ ↦ let ⟨v, hv, hdv⟩ :=
            (RamseyAlgebra.mem_atomMul_assoc a b c d).mp ⟨w, hw, hd⟩
            ⟨a, ha, v, ⟨b, hb, c, hc, hv⟩, hdv⟩,
          fun ⟨a, ha, v, ⟨b, hb, c, hc, hv⟩, hd⟩ ↦ let ⟨w, hw, hdw⟩ :=
            (RamseyAlgebra.mem_atomMul_assoc a b c d).mpr ⟨v, hv, hd⟩
            ⟨w, ⟨a, ha, b, hb, hw⟩, c, hc, hdw⟩⟩
      one_mul := fun x ↦ by ext d; simp [RamseyAlgebra.atomMul]
      mul_one := fun x ↦ by ext d; simp [RamseyAlgebra.atomMul_id_right] }
  toStar := RamseyAlgebra.instStar n
  star_involutive _ := rfl
  star_mul x y := by simpa [RamseyAlgebra.star_eq] using RamseyAlgebra.mul_comm x y
  sup_mul x y z := by
    ext d; simp only [RamseyAlgebra.mem_atoms_mul, RamseyAlgebra.atoms_sup, Finset.mem_union]
    aesop
  star_sup _ _ := rfl
  inf_mul_eq_bot_iff x y z := by
    simp only [RamseyAlgebra.ext_iff, RamseyAlgebra.atoms_inf, RamseyAlgebra.atoms_bot,
      Finset.ext_iff, Finset.mem_inter, Finset.bot_eq_empty, Finset.notMem_empty, iff_false,
      not_and, RamseyAlgebra.star_eq, RamseyAlgebra.mem_atoms_mul]
    exact ⟨fun h a ha ⟨c, hc, b, hb, hab⟩ ↦
        h c hc ⟨a, ha, b, hb, (RamseyAlgebra.mem_atomMul_iff_peirce c a b).mpr hab⟩,
      fun h c hc ⟨a, ha, b, hb, hcb⟩ ↦
        h a ha ⟨c, hc, b, hb, (RamseyAlgebra.mem_atomMul_iff_peirce c a b).mp hcb⟩⟩

/-- `RamseyAlgebra n` is an integral (and hence simple) relation algebra. -/
instance instIsIntegralRamseyAlgebra (n : ℕ) : RelationAlgebra.IsIntegral (RamseyAlgebra n) where
  isAtom_one := RamseyAlgebra.isAtom_atom .id

/-! ### Part 3: Representations of `RamseyAlgebra n` ↔ Ramsey Colourings -/

open RamseyAlgebra

/-- Canonical map `RamseyAlgebra n → FullRelAlgebra V` from `c : TopEdgeLabeling V (Fin n)`. -/
@[expose] def coloringRelMap {V : Type u} {n : ℕ} (c : TopEdgeLabeling V (Fin n))
    (x : RamseyAlgebra n) : FullRelAlgebra V :=
  FullRelAlgebra.ofSetRel {p : V × V | (p.1 = p.2 ∧ .id ∈ x.atoms) ∨
    (∃ h : p.1 ≠ p.2, .div (c.get p.1 p.2 h) ∈ x.atoms)}

section
variable {V : Type u} {n : ℕ} (c : TopEdgeLabeling V (Fin n))

theorem coloringRelMap_def (x : RamseyAlgebra n) :
    coloringRelMap c x = FullRelAlgebra.ofSetRel {p : V × V | (p.1 = p.2 ∧ .id ∈ x.atoms) ∨
      (∃ h : p.1 ≠ p.2, .div (c.get p.1 p.2 h) ∈ x.atoms)} := by rw [coloringRelMap.eq_1]

@[simp] theorem mem_coloringRelMap (x : RamseyAlgebra n) (p : V × V) :
    p ∈ coloringRelMap c x ↔ (p.1 = p.2 ∧ .id ∈ x.atoms) ∨
      (∃ h : p.1 ≠ p.2, .div (c.get p.1 p.2 h) ∈ x.atoms) := by
  rw [coloringRelMap_def]; exact FullRelAlgebra.mem_ofSetRel

theorem coloringRelMap_bot : coloringRelMap c ⊥ = ⊥ := FullRelAlgebra.ext_mem fun _ ↦ by simp

theorem coloringRelMap_top : coloringRelMap c ⊤ = ⊤ :=
  FullRelAlgebra.ext_mem fun p ↦ by by_cases hp : p.1 = p.2 <;> simp [hp]

theorem coloringRelMap_compl (x : RamseyAlgebra n) :
    coloringRelMap c xᶜ = (coloringRelMap c x)ᶜ :=
  FullRelAlgebra.ext_mem fun p ↦ by by_cases hp : p.1 = p.2 <;> simp [hp]

theorem coloringRelMap_sup (x y : RamseyAlgebra n) :
    coloringRelMap c (x ⊔ y) = coloringRelMap c x ⊔ coloringRelMap c y :=
  FullRelAlgebra.ext_mem fun p ↦ by by_cases hp : p.1 = p.2 <;> simp [hp]

theorem coloringRelMap_inf (x y : RamseyAlgebra n) :
    coloringRelMap c (x ⊓ y) = coloringRelMap c x ⊓ coloringRelMap c y :=
  FullRelAlgebra.ext_mem fun p ↦ by
    by_cases hp : p.1 = p.2 <;> simp only [FullRelAlgebra.mem_inf, mem_coloringRelMap, hp,
      true_and, false_and, false_or, RamseyAlgebra.atoms_inf, Finset.mem_inter] <;> tauto

theorem coloringRelMap_one : coloringRelMap c 1 = 1 := FullRelAlgebra.ext_mem fun _ ↦ by simp

theorem coloringRelMap_star (x : RamseyAlgebra n) :
    coloringRelMap c (star x) = star (coloringRelMap c x) := by
  have hsym {a b : V} : (a, b) ∈ coloringRelMap c x → (b, a) ∈ coloringRelMap c x := by
    simp only [mem_coloringRelMap]; rintro (⟨h, ha⟩ | ⟨h, ha⟩)
    exacts [Or.inl ⟨h.symm, ha⟩, Or.inr ⟨h.symm, by rwa [EdgeLabeling.get_comm]⟩]
  exact FullRelAlgebra.ext_mem fun ⟨u, v⟩ ↦ by
    simp only [RamseyAlgebra.star_eq, FullRelAlgebra.mem_star]; exact ⟨hsym, hsym⟩

/-- Over a nonempty vertex type, `coloringRelMap c` is injective whenever `c` is surjective. -/
theorem coloringRelMap_injective [Nonempty V] (hsurj : Function.Surjective c) :
    Function.Injective (coloringRelMap c) := by
  intro x y hxy; ext a; cases a with
  | id => simpa using congrArg ((Classical.arbitrary V, Classical.arbitrary V) ∈ ·) hxy
  | div i =>
    obtain ⟨⟨e, he⟩, hce⟩ := hsurj i; induction e using Sym2.inductionOn with | _ u v =>
      have hz (z : RamseyAlgebra n) : (u, v) ∈ coloringRelMap c z ↔ .div i ∈ z.atoms :=
        ⟨fun h ↦ ((mem_coloringRelMap c z _).mp h).elim (fun e ↦ (he e.1).elim)
          fun ⟨_, hd⟩ ↦ by rwa [show c.get u v _ = i from hce] at hd, fun h ↦
          Or.inr ⟨he, by rwa [show c.get u v he = i from hce]⟩⟩
      simpa [hz] using congrArg ((u, v) ∈ ·) hxy

/-- When `c` is a Ramsey colouring, `coloringRelMap c` preserves relative multiplication. -/
theorem coloringRelMap_mul (hc : IsRamseyColoring c) (x y : RamseyAlgebra n) :
    coloringRelMap c (x * y) = coloringRelMap c x * coloringRelMap c y := by
  refine FullRelAlgebra.ext_mem fun ⟨u, v⟩ ↦ ?_
  simp only [mem_coloringRelMap, FullRelAlgebra.mem_mul, RamseyAlgebra.mem_atoms_mul]
  refine ⟨?_, ?_⟩
  · rintro (⟨rfl, a, ha, b, hb, hid⟩ | ⟨huv, a, ha, b, hb, hdiv⟩)
    · cases a with
      | id => cases b with
        | id => exact ⟨u, Or.inl ⟨rfl, ha⟩, Or.inl ⟨rfl, hb⟩⟩
        | div j => simp [atomMul] at hid
      | div i => cases b with
        | id => simp [atomMul] at hid
        | div j =>
          have hij : i = j := by by_contra hne; simp [atomMul, hne] at hid
          subst hij; obtain ⟨w, huw, hcw⟩ := hc.everyVertexIncidentAllColors u i
          exact ⟨w, Or.inr ⟨huw, by simpa [hcw] using ha⟩,
            Or.inr ⟨huw.symm, by rw [EdgeLabeling.get_comm, hcw]; exact hb⟩⟩
    · cases a with
      | id => cases b with
        | id => simp [atomMul] at hdiv
        | div j =>
          simp only [atomMul_id_left, Finset.mem_singleton, RamseyAtom.div.injEq] at hdiv
          subst hdiv; exact ⟨u, Or.inl ⟨rfl, ha⟩, Or.inr ⟨huv, hb⟩⟩
      | div i => cases b with
        | id =>
          simp only [atomMul_id_right, Finset.mem_singleton, RamseyAtom.div.injEq] at hdiv
          subst hdiv; exact ⟨v, Or.inr ⟨huv, ha⟩, Or.inl ⟨rfl, hb⟩⟩
        | div j =>
          have hne : i ≠ c.get u v huv ∨ j ≠ c.get u v huv := by
            by_cases hij : i = j
            · subst hij
              simp only [atomMul_div_div, ↓reduceIte, Finset.mem_compl,
                Finset.mem_singleton, RamseyAtom.div.injEq] at hdiv
              exact Or.inl (Ne.symm hdiv)
            · by_cases hi : i = c.get u v huv
              · exact Or.inr fun hj ↦ hij (hi.trans hj.symm)
              · exact Or.inl hi
          obtain ⟨w, huw, hwv, h1, h2⟩ := hc.hasMandatoryTriangles huv
            (Set.mem_range.mpr (hc.surjective i)) (Set.mem_range.mpr (hc.surjective j)) hne
          exact ⟨w, Or.inr ⟨huw, by simpa [h1] using ha⟩, Or.inr ⟨hwv, by simpa [h2] using hb⟩⟩
  · rintro ⟨w, ⟨rfl, ha⟩ | ⟨huw, ha⟩, ⟨rfl, hb⟩ | ⟨hwv, hb⟩⟩
    · exact Or.inl ⟨rfl, .id, ha, .id, hb, by simp [atomMul]⟩
    · exact Or.inr ⟨hwv, .id, ha, .div _, hb, by simp [atomMul]⟩
    · exact Or.inr ⟨huw, .div _, ha, .id, hb, by simp [atomMul]⟩
    · by_cases huv : u = v
      · subst huv; rw [c.get_comm u w hwv] at hb
        exact Or.inl ⟨rfl, .div _, ha, .div _, hb, by simp [atomMul]⟩
      · refine Or.inr ⟨huv, .div (c.get u w huw), ha, .div (c.get w v hwv), hb, ?_⟩
        by_cases hij : c.get u w huw = c.get w v hwv
        · simp only [atomMul_div_div, hij, ↓reduceIte, Finset.mem_compl, Finset.mem_singleton,
            RamseyAtom.div.injEq]
          exact fun heq ↦ hc.hasNoMonochromaticTriangles huw hwv huv ⟨hij, heq.symm⟩
        · simp [atomMul_div_div, hij]

section
variable [Nonempty V]

/-- Relation-algebra embedding
`RamseyAlgebra n ↪[PaperLib.FirstOrder.Language.relationAlgebra] FullRelAlgebra V`
induced by a Ramsey colouring `c : TopEdgeLabeling V (Fin n)`. -/
@[expose] def coloringRelMapEmbedding (hc : IsRamseyColoring c) :
    RamseyAlgebra n ↪[PaperLib.FirstOrder.Language.relationAlgebra] FullRelAlgebra V :=
  Language.Embedding.ofInjective (f := {
    toFun := coloringRelMap c
    map_fun' := by
      intro _ g xs; rcases g with ⟨op, ha⟩; cases op <;> subst ha
      exacts [coloringRelMap_bot c, coloringRelMap_top c, coloringRelMap_compl c (xs 0),
        coloringRelMap_sup c (xs 0) (xs 1), coloringRelMap_inf c (xs 0) (xs 1),
        coloringRelMap_one c, coloringRelMap_star c (xs 0), coloringRelMap_mul c hc (xs 0) (xs 1)]
    map_rel' := fun r _ ↦ r.elim
  }) (coloringRelMap_injective c hc.surjective)

@[simp] theorem coloringRelMapEmbedding_apply (hc : IsRamseyColoring c) (x : RamseyAlgebra n) :
    coloringRelMapEmbedding c hc x = coloringRelMap c x := by
  rw [coloringRelMapEmbedding.eq_1]; rfl

/-- Square proper representation of `RamseyAlgebra n` over `V` induced by a Ramsey colouring `c`. -/
@[expose] noncomputable def squareProperRepresentationOfIsRamseyColoring
    (hc : IsRamseyColoring c) :
    SquareProperRepresentation Set.univ (RamseyAlgebra n) V :=
  SquareProperRepresentation.ofEmbedding <|
    mkReductEmbedding Set.univ (coloringRelMap c) (coloringRelMap_injective c hc.surjective)
      (fun _ ↦ coloringRelMap_bot c) (fun _ ↦ coloringRelMap_top c)
      (fun _ x ↦ coloringRelMap_compl c x) (fun _ x y ↦ coloringRelMap_sup c x y)
      (fun _ x y ↦ coloringRelMap_inf c x y) (fun _ ↦ coloringRelMap_one c)
      (fun _ x ↦ coloringRelMap_star c x) (fun _ x y ↦ coloringRelMap_mul c hc x y)

/-- Proper representation of `RamseyAlgebra n` over `(V, univSetoid V)` induced by a Ramsey
colouring `c`. -/
@[expose] noncomputable def properRepresentationOfIsRamseyColoring (hc : IsRamseyColoring c) :
    ProperRepresentation Set.univ (RamseyAlgebra n) V (univSetoid V) :=
  ProperRepresentation.ofEmbedding <|
    (EquivRelAlgebra.univReductEquiv Set.univ V).toEmbedding.comp
      (squareProperRepresentationOfIsRamseyColoring c hc).toEmbedding

@[simp] theorem squareProperRepresentationOfIsRamseyColoring_toEmbedding_apply
    (hc : IsRamseyColoring c) (x : RamseyAlgebra n) :
    (squareProperRepresentationOfIsRamseyColoring c hc).toEmbedding x = coloringRelMap c x := by
  let emb := mkReductEmbedding Set.univ (coloringRelMap c)
    (coloringRelMap_injective c hc.surjective)
    (fun _ ↦ coloringRelMap_bot c) (fun _ ↦ coloringRelMap_top c)
    (fun _ x ↦ coloringRelMap_compl c x) (fun _ x y ↦ coloringRelMap_sup c x y)
    (fun _ x y ↦ coloringRelMap_inf c x y) (fun _ ↦ coloringRelMap_one c)
    (fun _ x ↦ coloringRelMap_star c x) (fun _ x y ↦ coloringRelMap_mul c hc x y)
  change (emb.toHom.range.subtype.comp emb.equivRange.toEmbedding) x = coloringRelMap c x
  rw [Language.Embedding.subtype_equivRange]
  rfl

theorem properRepresentationOfIsRamseyColoring_toEmbedding_apply (hc : IsRamseyColoring c)
    (x : RamseyAlgebra n) :
    (properRepresentationOfIsRamseyColoring c hc).toEmbedding x =
      EquivRelAlgebra.ofFullRelAlgebra V (coloringRelMap c x) := by
  rw [properRepresentationOfIsRamseyColoring, ProperRepresentation.toEmbedding_ofEmbedding,
    Language.Embedding.comp_apply, squareProperRepresentationOfIsRamseyColoring_toEmbedding_apply]
  rfl

@[simp] theorem properRepresentationOfIsRamseyColoring_iso_apply (hc : IsRamseyColoring c)
    (x : RamseyAlgebra n) :
    ((properRepresentationOfIsRamseyColoring c hc).iso x : EquivRelAlgebra (univSetoid V)) =
      EquivRelAlgebra.ofFullRelAlgebra V (coloringRelMap c x) := by
  simpa [ProperRepresentation.toEmbedding_apply] using
    properRepresentationOfIsRamseyColoring_toEmbedding_apply c hc x

end

/-- Any finite Ramsey colouring with `n` colours witnesses finite representability of
`RamseyAlgebra n`. -/
theorem isFinitelyRepresentable_ramseyAlgebra_of_isRamseyColoring [Nonempty V] [Finite V]
    (hc : IsRamseyColoring c) : IsFinitelyRepresentable Set.univ (RamseyAlgebra n) :=
  isFinitelyRepresentable_of_embedding
    (squareProperRepresentationOfIsRamseyColoring c hc).toEmbedding

end

private theorem embedding_sup_finset {n : ℕ} {V : Type v} {s : Setoid V}
    (e : RamseyAlgebra n ↪[reductLang Set.univ] EquivRelAlgebra s) {ι : Type*}
    (t : Finset ι) (f : ι → RamseyAlgebra n) : e (t.sup f) = t.sup fun i ↦ e (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [map_bot_of_zero_mem e (Set.mem_univ _)]
  | insert _ _ _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, map_sup_of_add_mem e (Set.mem_univ _), ih]

/-- Any base type `V` admitting a proper representation of `RamseyAlgebra n` is nonempty. -/
theorem nonempty_of_properRepresentation_ramseyAlgebra {n : ℕ} {V : Type v} {s : Setoid V}
    (R : ProperRepresentation Set.univ (RamseyAlgebra n) V s) : Nonempty V := by
  have hne : (⊥ : RamseyAlgebra n) ≠ ⊤ := fun h ↦ by
    have := congrArg (fun x ↦ RamseyAtom.id ∈ x.atoms) h; simp at this
  exact EquivRelAlgebra.nontrivial_iff.mp ⟨⟨⊥, ⊤, fun h ↦ hne <|
    R.toEmbedding.injective (by rw [map_bot_of_zero_mem R.toEmbedding (Set.mem_univ _),
      map_top_of_top_mem R.toEmbedding (Set.mem_univ _), h])⟩⟩

section
variable {n : ℕ} {V : Type v} {s : Setoid V}
  (R : ProperRepresentation Set.univ (RamseyAlgebra n) V s)

private theorem existsUnique_color_of_properRepresentation {u v : V} (huv : u ≠ v)
    (hs : s.r u v) : ∃! i : Fin n, (u, v) ∈ R.toEmbedding (divAtom i) := by
  have huv1 : (u, v) ∈ (1 : EquivRelAlgebra s)ᶜ := by
    simp [EquivRelAlgebra.mem_compl, EquivRelAlgebra.mem_one, hs, huv]
  rw [← map_one_of_id_mem R.toEmbedding (Set.mem_univ _),
    ← map_compl_of_compl_mem R.toEmbedding (Set.mem_univ _),
    compl_one_eq_sup_divAtom, embedding_sup_finset] at huv1
  have haux (t : Finset (Fin n)) (h : (u, v) ∈ t.sup fun i ↦ R.toEmbedding (divAtom i)) :
      ∃ i ∈ t, (u, v) ∈ R.toEmbedding (divAtom i) := by
    induction t using Finset.induction_on with
    | empty => simp at h
    | insert a t _ ih =>
      simp only [Finset.sup_insert, EquivRelAlgebra.mem_sup] at h
      exact h.elim (fun h' ↦ ⟨a, Finset.mem_insert_self a t, h'⟩)
        fun h' ↦ let ⟨i, hi, hm⟩ := ih h'; ⟨i, Finset.mem_insert_of_mem hi, hm⟩
  obtain ⟨i, _, hi⟩ := haux Finset.univ huv1
  refine ⟨i, hi, fun j hj ↦ ?_⟩; by_contra hne
  have hbot : (u, v) ∈ R.toEmbedding (divAtom j ⊓ divAtom i) := by
    rw [map_inf_of_meet_mem R.toEmbedding (Set.mem_univ _)]
    exact EquivRelAlgebra.mem_inf.mpr ⟨hj, hi⟩
  rw [show divAtom j ⊓ divAtom i = ⊥ by ext a; simp [hne],
    map_bot_of_zero_mem R.toEmbedding (Set.mem_univ _)] at hbot
  exact EquivRelAlgebra.mem_bot.mp hbot

private theorem ne_of_mem_divAtom {u v : V} {i : Fin n}
    (hmem : (u, v) ∈ R.toEmbedding (divAtom i)) : u ≠ v := by
  rintro rfl
  have hbot : (u, u) ∈ R.toEmbedding (divAtom i ⊓ 1) := by
    rw [map_inf_of_meet_mem R.toEmbedding (Set.mem_univ _),
      map_one_of_id_mem R.toEmbedding (Set.mem_univ _)]
    exact EquivRelAlgebra.mem_inf.mpr ⟨hmem, by simp⟩
  rw [show divAtom i ⊓ 1 = ⊥ by ext a; simp,
    map_bot_of_zero_mem R.toEmbedding (Set.mem_univ _)] at hbot
  exact EquivRelAlgebra.mem_bot.mp hbot

/-- On any equivalence class `W = {x : V // s.r v₀ x}` of a proper representation `R` of
`RamseyAlgebra n` over `(V, s)`, the relation `s` is total, yielding a complete-graph edge
colouring of `K_W`. -/
noncomputable def coloringOfProperRepresentationOnClass (v₀ : V) :
    TopEdgeLabeling {x : V // s.r v₀ x} (Fin n) :=
  EdgeLabeling.mk
    (fun u v huv ↦ Classical.choose
      (existsUnique_color_of_properRepresentation R (Subtype.coe_ne_coe.mpr huv)
        (s.trans (s.symm u.2) v.2)).exists)
    fun u v huv ↦ by
      have hsr : s.r u.1 v.1 := s.trans (s.symm u.2) v.2
      have hsr' : s.r v.1 u.1 := s.symm hsr
      have hstar := map_star_of_conv_mem R.toEmbedding (Set.mem_univ _)
        (divAtom (Classical.choose
          (existsUnique_color_of_properRepresentation R (Subtype.coe_ne_coe.mpr huv) hsr).exists))
      rw [RamseyAlgebra.star_eq] at hstar
      exact (existsUnique_color_of_properRepresentation R (Subtype.coe_ne_coe.mpr huv.symm)
        hsr').unique
        (Classical.choose_spec
          (existsUnique_color_of_properRepresentation R (Subtype.coe_ne_coe.mpr huv.symm)
            hsr').exists)
        (hstar ▸ EquivRelAlgebra.mem_star.mpr
          (Classical.choose_spec
            (existsUnique_color_of_properRepresentation R (Subtype.coe_ne_coe.mpr huv)
              hsr).exists))

@[simp] theorem coloringOfProperRepresentationOnClass_get_eq_iff (v₀ : V)
    {u v : {x : V // s.r v₀ x}} (huv : u ≠ v) (i : Fin n) :
    (coloringOfProperRepresentationOnClass R v₀).get u v huv = i ↔
      (u.1, v.1) ∈ R.toEmbedding (divAtom i) :=
  ⟨fun h ↦ h ▸ Classical.choose_spec
      (existsUnique_color_of_properRepresentation R (Subtype.coe_ne_coe.mpr huv)
        (s.trans (s.symm u.2) v.2)).exists,
    fun h ↦ (existsUnique_color_of_properRepresentation R (Subtype.coe_ne_coe.mpr huv)
        (s.trans (s.symm u.2) v.2)).unique
      (Classical.choose_spec
        (existsUnique_color_of_properRepresentation R (Subtype.coe_ne_coe.mpr huv)
          (s.trans (s.symm u.2) v.2)).exists) h⟩

/-- Because `RamseyAlgebra n` is integral (hence simple), restricting any proper representation
`R` over `(V, s)` to the equivalence class of any vertex `v₀ : V` extracts a valid `n`-colour
Ramsey colouring on `{x : V // s.r v₀ x}`. -/
theorem isRamseyColoring_coloringOfProperRepresentationOnClass (v₀ : V) :
    IsRamseyColoring (coloringOfProperRepresentationOnClass R v₀) := by
  refine ⟨fun i ↦ ?_, fun x y z hxy hyz hxz ⟨h1, h2⟩ ↦ ?_, fun x y hxy cj ck _ _ hne ↦ ?_⟩
  · have htop : (v₀, v₀) ∈ R.toEmbedding (divAtom i) * R.toEmbedding (divAtom i) := by
      have hle : (1 : RamseyAlgebra n) ≤ divAtom i * divAtom i := by
        rw [divAtom_mul_self]
        intro a ha
        simp only [atoms_one, Finset.mem_singleton] at ha
        subst ha
        simp [divAtom]
      rw [← map_mul_of_comp_mem R.toEmbedding (Set.mem_univ _), ← sup_eq_right.mpr hle,
        map_sup_of_add_mem R.toEmbedding (Set.mem_univ _)]
      exact EquivRelAlgebra.mem_sup.mpr
        (Or.inl (by rw [map_one_of_id_mem R.toEmbedding (Set.mem_univ _)]; simp))
    obtain ⟨w, hvw, _⟩ := EquivRelAlgebra.mem_mul.mp htop
    have hsw : s.r v₀ w := (R.toEmbedding (divAtom i)).mem_imp_rel hvw
    have hne_w : (⟨v₀, s.refl v₀⟩ : {x : V // s.r v₀ x}) ≠ ⟨w, hsw⟩ :=
      fun h ↦ ne_of_mem_divAtom R hvw (congrArg Subtype.val h)
    exact ⟨⟨s(⟨v₀, s.refl v₀⟩, ⟨w, hsw⟩), hne_w⟩,
      (coloringOfProperRepresentationOnClass_get_eq_iff R v₀ hne_w i).mpr hvw⟩
  · set i := (coloringOfProperRepresentationOnClass R v₀).get x y hxy
    have hmul : (x.1, z.1) ∈ R.toEmbedding (divAtom i) * R.toEmbedding (divAtom i) :=
      EquivRelAlgebra.mem_mul.mpr ⟨y.1,
        (coloringOfProperRepresentationOnClass_get_eq_iff R v₀ hxy i).mp rfl,
        (coloringOfProperRepresentationOnClass_get_eq_iff R v₀ hyz i).mp h1.symm⟩
    rw [← map_mul_of_comp_mem R.toEmbedding (Set.mem_univ _), divAtom_mul_self i,
      map_compl_of_compl_mem R.toEmbedding (Set.mem_univ _),
      EquivRelAlgebra.mem_compl] at hmul
    exact hmul.2
      ((coloringOfProperRepresentationOnClass_get_eq_iff R v₀ hxz i).mp (h1.trans h2).symm)
  · set ci := (coloringOfProperRepresentationOnClass R v₀).get x y hxy
    have hle : divAtom ci ≤ divAtom cj * divAtom ck := by
      by_cases hjk : cj = ck
      · subst hjk; rw [divAtom_mul_self]; simp [divAtom, hne.elim Ne.symm Ne.symm]
      · rw [divAtom_mul_ne hjk]; simp [divAtom]
    have hxy_mul : (x.1, y.1) ∈ R.toEmbedding (divAtom cj) * R.toEmbedding (divAtom ck) := by
      rw [← map_mul_of_comp_mem R.toEmbedding (Set.mem_univ _), ← sup_eq_right.mpr hle,
        map_sup_of_add_mem R.toEmbedding (Set.mem_univ _)]
      exact EquivRelAlgebra.mem_sup.mpr
        (Or.inl ((coloringOfProperRepresentationOnClass_get_eq_iff R v₀ hxy ci).mp rfl))
    obtain ⟨z, hxz_mem, hzy_mem⟩ := EquivRelAlgebra.mem_mul.mp hxy_mul
    have hsz : s.r v₀ z := s.trans x.2 ((R.toEmbedding (divAtom cj)).mem_imp_rel hxz_mem)
    refine ⟨⟨z, hsz⟩, ?_, ?_, ?_, ?_⟩
    · exact fun h ↦ ne_of_mem_divAtom R hxz_mem (congrArg Subtype.val h)
    · exact fun h ↦ ne_of_mem_divAtom R hzy_mem (congrArg Subtype.val h)
    · exact (coloringOfProperRepresentationOnClass_get_eq_iff R v₀ _ cj).mpr hxz_mem
    · exact (coloringOfProperRepresentationOnClass_get_eq_iff R v₀ _ ck).mpr hzy_mem

end

section
variable {n : ℕ} {V : Type v}
  (R : ProperRepresentation Set.univ (RamseyAlgebra n) V (univSetoid V))

/-- Complete-graph edge colouring extracted from a proper representation `R` of `RamseyAlgebra n`
over `(V, univSetoid V)`. -/
noncomputable def coloringOfProperRepresentation : TopEdgeLabeling V (Fin n) :=
  EdgeLabeling.mk
    (fun u v huv ↦ Classical.choose
      (existsUnique_color_of_properRepresentation R huv trivial).exists)
    fun u v huv ↦ by
      have hstar := map_star_of_conv_mem R.toEmbedding (Set.mem_univ _)
        (divAtom (Classical.choose
          (existsUnique_color_of_properRepresentation R huv trivial).exists))
      rw [RamseyAlgebra.star_eq] at hstar
      exact (existsUnique_color_of_properRepresentation R huv.symm trivial).unique
        (Classical.choose_spec
          (existsUnique_color_of_properRepresentation R huv.symm trivial).exists)
        (hstar ▸ EquivRelAlgebra.mem_star.mpr
          (Classical.choose_spec
            (existsUnique_color_of_properRepresentation R huv trivial).exists))

@[simp] theorem coloringOfProperRepresentation_get_eq_iff {u v : V} (huv : u ≠ v) (i : Fin n) :
    (coloringOfProperRepresentation R).get u v huv = i ↔ (u, v) ∈ R.toEmbedding (divAtom i) :=
  ⟨fun h ↦ h ▸ Classical.choose_spec
      (existsUnique_color_of_properRepresentation R huv trivial).exists,
    fun h ↦ (existsUnique_color_of_properRepresentation R huv trivial).unique
      (Classical.choose_spec
        (existsUnique_color_of_properRepresentation R huv trivial).exists) h⟩

/-- The edge colouring extracted from any proper representation of `RamseyAlgebra n` over
`(V, univSetoid V)` is a Ramsey colouring. -/
theorem isRamseyColoring_coloringOfProperRepresentation :
    IsRamseyColoring (coloringOfProperRepresentation R) := by
  have : Nonempty V := nonempty_of_properRepresentation_ramseyAlgebra R
  let v₀ : V := Classical.arbitrary V
  let e : {x : V // (univSetoid V).r v₀ x} ≃ V :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, trivial⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have heq : coloringOfProperRepresentation R =
      (coloringOfProperRepresentationOnClass R v₀).pullback e.symm.toEmbedding := by
    funext ⟨ed, hed⟩
    induction ed using Sym2.inductionOn with
    | _ u v =>
      have huv : u ≠ v := by simpa using hed
      change (coloringOfProperRepresentation R).get u v huv =
        ((coloringOfProperRepresentationOnClass R v₀).pullback e.symm.toEmbedding).get u v huv
      rw [coloringOfProperRepresentation_get_eq_iff]
      exact (coloringOfProperRepresentationOnClass_get_eq_iff R v₀
        (e.symm.injective.ne huv) _).mp rfl
  rw [heq]
  exact (isRamseyColoring_coloringOfProperRepresentationOnClass R v₀).pullback_equiv e.symm

end

/-- `RamseyAlgebra n` is finitely representable if and only if there exists a positive integer `m`
and a Ramsey colouring of the complete graph on `Fin m` using `n` colours. -/
theorem isFinitelyRepresentable_ramseyAlgebra_iff (n : ℕ) :
    IsFinitelyRepresentable Set.univ (RamseyAlgebra n) ↔
      ∃ m : ℕ, 0 < m ∧ ∃ c : TopEdgeLabeling (Fin m) (Fin n), IsRamseyColoring c := by
  constructor
  · intro h; rw [isFinitelyRepresentable_def] at h; obtain ⟨X, _, s, ⟨R⟩⟩ := h
    have hne : Nonempty X := nonempty_of_properRepresentation_ramseyAlgebra R
    let v₀ : X := Classical.arbitrary X
    have hneW : Nonempty {x : X // s.r v₀ x} := ⟨⟨v₀, s.refl v₀⟩⟩
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin {x : X // s.r v₀ x}
    exact ⟨m, Fin.pos (e (Classical.arbitrary _)),
      (coloringOfProperRepresentationOnClass R v₀).pullback e.symm.toEmbedding,
      (isRamseyColoring_coloringOfProperRepresentationOnClass R v₀).pullback_equiv e.symm⟩
  · rintro ⟨m, hm, c, hc⟩; have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact isFinitelyRepresentable_ramseyAlgebra_of_isRamseyColoring c hc

/-- `RamseyAlgebra 0` (`≃ Bool`) is finitely representable over `Fin 1`. -/
theorem isFinitelyRepresentable_ramseyAlgebra_zero :
    IsFinitelyRepresentable Set.univ (RamseyAlgebra 0) :=
  (isFinitelyRepresentable_ramseyAlgebra_iff 0).mpr ⟨1, Nat.one_pos,
    EdgeLabeling.mk (fun _ _ h ↦ False.elim (h (Subsingleton.elim _ _)))
      (fun _ _ h ↦ False.elim (h (Subsingleton.elim _ _))),
    fun i ↦ Fin.elim0 i, fun _ _ _ hxy ↦ (hxy (Subsingleton.elim _ _)).elim,
    fun _ _ hxy ↦ (hxy (Subsingleton.elim _ _)).elim⟩

/-- `RamseyAlgebra 1` is finitely representable over `Fin 2`. -/
theorem isFinitelyRepresentable_ramseyAlgebra_one :
    IsFinitelyRepresentable Set.univ (RamseyAlgebra 1) := by
  refine (isFinitelyRepresentable_ramseyAlgebra_iff 1).mpr ⟨2, by decide, fun _ ↦ 0,
    fun i ↦ ⟨⟨s(0, 1), by decide⟩, Subsingleton.elim _ _⟩, ?_, ?_⟩
  · intro x y z hxy hyz hxz _; have := x.isLt; have := y.isLt; have := z.isLt
    have := Fin.val_ne_of_ne hxy; have := Fin.val_ne_of_ne hyz
    have := Fin.val_ne_of_ne hxz; omega
  · intro _ _ _ _ _ _ _ hne; rcases hne with h | h <;> exact (h (Subsingleton.elim _ _)).elim

/-- There is no proper representation of `RamseyAlgebra 1` over `Fin 3` for any base equivalence
relation `s : Setoid (Fin 3)` (every equivalence class would have size `2`, impossible since `3`
is odd). -/
theorem isEmpty_properRepresentation_ramseyAlgebra_one_fin_three (s : Setoid (Fin 3)) :
    IsEmpty (ProperRepresentation Set.univ (RamseyAlgebra 1) (Fin 3) s) := by
  classical
  refine ⟨fun R ↦ ?_⟩
  have hcard (v₀ : Fin 3) : (Finset.univ.filter fun x : Fin 3 ↦ s.r v₀ x).card = 2 := by
    rw [← Fintype.card_subtype]
    exact (isRamseyColoring_coloringOfProperRepresentationOnClass R v₀).card_eq_two_of_subsingleton
  have hlt : (Finset.univ.filter fun x : Fin 3 ↦ s.r 0 x).card < (Finset.univ : Finset (Fin 3)).card
      := by simp [hcard 0]
  obtain ⟨v₁, _, hv₁⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hnot0 : ¬ s.r 0 v₁ := by simpa using hv₁
  have hdisj : Disjoint (Finset.univ.filter fun x : Fin 3 ↦ s.r 0 x)
      (Finset.univ.filter fun x : Fin 3 ↦ s.r v₁ x) := by
    rw [Finset.disjoint_filter]
    intro x _ h0x h1x
    exact hnot0 (s.trans h0x (s.symm h1x))
  have hle : (Finset.univ.filter fun x : Fin 3 ↦ s.r 0 x).card +
      (Finset.univ.filter fun x : Fin 3 ↦ s.r v₁ x).card ≤
      (Finset.univ : Finset (Fin 3)).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.subset_univ _)
  have hc0 := hcard 0
  have hc1 := hcard v₁
  have hcu : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
  omega

end RelationAlgebra

end PaperLib
