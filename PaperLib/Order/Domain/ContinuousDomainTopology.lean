/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.Domain.Algebraic
public import PaperLib.Topology.DomainTopology.DirectedDetermined

/-!
# Way-Below Relation, Scott Topology, Continuous Domains, and Cartesian Closedness

This module develops the order-theoretic and topological theory of directed-complete partial orders
(dcpos), the Scott topology, cartesian closedness of the category of dcpos on the canonical
`Order.ScottContinuousHom` carrier, Dana Scott's way-below relation `Order.WayBelow`, continuous
and algebraic dcpos, their topological properties (local compactness, sobriety, and the Baire
category property), and the ideal-completion universal property and representation theorem for
algebraic dcpos, all under standard Lean axioms.

## Main definitions

- `PaperLib.Order.ContinuousDomain.instPreorderScottContinuousHom`,
  `PaperLib.Order.ContinuousDomain.instPartialOrderScottContinuousHom`,
  `PaperLib.Order.ContinuousDomain.directedSupHom`,
  `PaperLib.Order.ContinuousDomain.instIsDirectedCompleteScottContinuousHom`: scoped pointwise
  dcpo structure on `Order.ScottContinuousHom D E`.
- `PaperLib.Order.ContinuousDomain.scottContinuousHomEquivContinuousMap`,
  `PaperLib.Order.ContinuousDomain.scottEval`, `PaperLib.Order.ContinuousDomain.scottCurry`,
  `PaperLib.Order.ContinuousDomain.scottUncurry`,
  `PaperLib.Order.ContinuousDomain.scottContinuousCurryOrderIso`: Scott-topology equivalence,
  evaluation, currying/uncurrying, and exponential order isomorphism in `DCPO`.
- `PaperLib.Order.ContinuousDomain.WayBelowRel`,
  `PaperLib.Order.ContinuousDomain.IsContinuousDcpo`,
  `PaperLib.Order.ContinuousDomain.IsAlgebraicDcpo`: way-below abbreviation and
  continuous/algebraic dcpo predicates.
- `PaperLib.Order.ContinuousDomain.idealExtension`,
  `PaperLib.Order.ContinuousDomain.algebraicDcpoOrderIsoIdealCompletion`: universal extension
  out of `Order.Ideal Q` and representation isomorphism for algebraic dcpos.
- `PaperLib.Order.ContinuousDomain.boolAndScottHom`: concrete Scott-continuous conjunction on
  `Bool × Bool`.

## Main results

- **Scott topology & directed suprema**: `scottTopology_continuous_iff_scottContinuous`,
  `scottContinuous_iff_monotone_and_directedSup`, `scottTopology_continuous_iff_directedSup`,
  `scottContinuous_map_directedSup`, `scottContinuous_iff_map_directedSup`, `scott_isOpen_iff`,
  `scott_isClosed_iff`, `scott_closure_singleton`, `scott_le_iff_mem_closure_singleton`.
- **Separate vs. joint continuity & cartesian closedness**:
  `scottContinuous_prod_iff_separate`, `directedSup_scottContinuousHom_apply`,
  `scottContinuous_eval_at`, `scottEval_scottCurry`, `scottCurry_unique`.
- **Way-below interpolation & order-iso invariance**: `wayBelow_map_iff`,
  `wayBelow_interpolation_property`, `wayBelow_finset_interpolation`,
  `isAlgebraicDcpo_to_isContinuousDcpo`, `isContinuousDcpo_of_orderIso`,
  `isContinuousDcpo_iff_of_orderIso`, `isAlgebraicDcpo_of_orderIso`.
- **Topological properties of continuous dcpos**: `isCompact_Ici_scott`,
  `locallyCompactSpace_of_isContinuousDcpo`, `quasiSober_of_isContinuousDcpo`,
  `baireSpace_of_isContinuousDcpo`.
- **Ideal completion & algebraic representation**: `idealCompletion_universal_extension`,
  `mem_algebraicDcpoOrderIsoIdealCompletion_iff`, `algebraicDcpoOrderIsoIdealCompletion_symm_apply`.
- **Concrete non-vacuity and separation witnesses**: `isAlgebraicDcpo_set_nat`,
  `isContinuousDcpo_set_nat`, `wayBelow_set_nat_iff`, `isContinuousDcpo_unitInterval`,
  `not_isAlgebraicDcpo_unitInterval`, `exists_isContinuousDcpo_not_isAlgebraicDcpo`,
  `baireSpace_withScott_unitInterval`, `locallyCompactSpace_withScott_set_nat`,
  `isAlgebraicDcpo_bool`, `isContinuousDcpo_bool`, `boolAndScottHom_apply`.

## References

- G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. Mislove, and D. S. Scott,
  *Continuous Lattices and Domains*, Encyclopedia of Mathematics and its Applications 93,
  Cambridge University Press, 2003, doi:10.1017/cbo9780511542725, ISBN 0-521-80338-1.
- G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. W. Mislove, and D. S. Scott,
  *A Compendium of Continuous Lattices*, Springer-Verlag, 1980,
  doi:10.1007/978-3-642-67678-9, ISBN 3-540-10111-X.
- D. S. Scott, *Continuous lattices*, in *Toposes, Algebraic Geometry and Logic*,
  Lecture Notes in Mathematics 274, Springer, 1972, pp. 97–136, doi:10.1007/bfb0073967.
-/

public section

namespace PaperLib.Order.ContinuousDomain

open _root_.Order _root_.Topology

/-! ### Section 1: Directed-Complete Posets and Scott Topology Characterization -/

section ScottTopology

variable {D E : Type*}

/-- A map between preorders equipped with the Scott topology is continuous if and only if it is
Scott-continuous. -/
theorem scottTopology_continuous_iff_scottContinuous [Preorder D] [TopologicalSpace D]
    [Topology.IsScott D Set.univ] [Preorder E] [TopologicalSpace E] [Topology.IsScott E Set.univ]
    {f : D → E} : Continuous f ↔ ScottContinuous f := by
  rw [← scottContinuousOn_univ]
  exact (Topology.IsScott.scottContinuousOn_iff_continuous (fun _ _ _ ↦ Set.mem_univ _)).symm

/-- A map between preorders is Scott-continuous if and only if it is monotone and preserves least
upper bounds of all nonempty upward-directed subsets. -/
theorem scottContinuous_iff_monotone_and_directedSup [Preorder D] [Preorder E] {f : D → E} :
    ScottContinuous f ↔
      Monotone f ∧
        ∀ ⦃S : Set D⦄, S.Nonempty → DirectedOn (· ≤ ·) S → ∀ ⦃u : D⦄, IsLUB S u →
          IsLUB (f '' S) (f u) :=
  ⟨fun hf ↦ ⟨hf.monotone, fun _ hne hdir _ hlub ↦ hf hne hdir hlub⟩,
    fun ⟨_, hsup⟩ _ hne hdir _ hlub ↦ hsup hne hdir hlub⟩

/-- **Scott Topology Continuity Characterization**: a map between preorders equipped with their
Scott topologies is continuous if and only if it is monotone and preserves least upper bounds of
all nonempty upward-directed subsets. -/
theorem scottTopology_continuous_iff_directedSup [Preorder D] [TopologicalSpace D]
    [Topology.IsScott D Set.univ] [Preorder E] [TopologicalSpace E] [Topology.IsScott E Set.univ]
    {f : D → E} :
    Continuous f ↔
      Monotone f ∧
        ∀ ⦃S : Set D⦄, S.Nonempty → DirectedOn (· ≤ ·) S → ∀ ⦃u : D⦄, IsLUB S u →
          IsLUB (f '' S) (f u) :=
  scottTopology_continuous_iff_scottContinuous.trans scottContinuous_iff_monotone_and_directedSup

/-- A Scott-continuous map between dcpos commutes with `Order.directedSup`. -/
theorem scottContinuous_map_directedSup [Preorder D] [Order.IsDirectedComplete D]
    [PartialOrder E] [Order.IsDirectedComplete E] {f : D → E} (hf : ScottContinuous f)
    {S : Set D} (hne : S.Nonempty) (hdir : DirectedOn (· ≤ ·) S) :
    f (Order.directedSup S hne hdir) =
      Order.directedSup (f '' S) (hne.image f)
        (directedOn_image.mpr (hdir.mono fun _ _ h ↦ hf.monotone h)) := by
  have hlub₁ : IsLUB (f '' S) (f (Order.directedSup S hne hdir)) :=
    hf hne hdir (Order.isLUB_directedSup hne hdir)
  have hlub₂ :
      IsLUB (f '' S)
        (Order.directedSup (f '' S) (hne.image f)
          (directedOn_image.mpr (hdir.mono fun _ _ h ↦ hf.monotone h))) :=
    Order.isLUB_directedSup (hne.image f)
      (directedOn_image.mpr (hdir.mono fun _ _ h ↦ hf.monotone h))
  exact hlub₁.unique hlub₂

/-- Between directed-complete partial orders, a map is Scott-continuous if and only if it is
monotone and commutes with `Order.directedSup` on all nonempty directed sets. -/
theorem scottContinuous_iff_map_directedSup [PartialOrder D] [Order.IsDirectedComplete D]
    [PartialOrder E] [Order.IsDirectedComplete E] {f : D → E} :
    ScottContinuous f ↔
      Monotone f ∧
        ∀ ⦃S : Set D⦄ (hne : S.Nonempty) (hdir : DirectedOn (· ≤ ·) S)
          (hdir' : DirectedOn (· ≤ ·) (f '' S)),
          f (Order.directedSup S hne hdir) = Order.directedSup (f '' S) (hne.image f) hdir' := by
  constructor
  · intro hf
    refine ⟨hf.monotone, fun S hne hdir hdir' ↦ ?_⟩
    exact (hf hne hdir (Order.isLUB_directedSup hne hdir)).unique
      (Order.isLUB_directedSup (hne.image f) hdir')
  · rintro ⟨hmono, hsup⟩ S hne hdir u hlub
    have hdir' : DirectedOn (· ≤ ·) (f '' S) :=
      directedOn_image.mpr (hdir.mono fun _ _ h ↦ hmono h)
    have hu : u = Order.directedSup S hne hdir := hlub.unique (Order.isLUB_directedSup hne hdir)
    rw [hu, hsup hne hdir hdir']
    exact Order.isLUB_directedSup (hne.image f) hdir'

/-- Explicit characterization of Scott-open sets: a set is Scott-open if and only if it is an upper
set that is inaccessible by directed suprema. -/
theorem scott_isOpen_iff [Preorder D] [TopologicalSpace D] [Topology.IsScott D Set.univ]
    {U : Set D} :
    IsOpen U ↔
      IsUpperSet U ∧
        ∀ ⦃S : Set D⦄, S.Nonempty → DirectedOn (· ≤ ·) S → ∀ ⦃u : D⦄, IsLUB S u → u ∈ U →
          (S ∩ U).Nonempty := by
  rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)]
  constructor
  · rintro ⟨hup, hinacc⟩
    exact ⟨hup, fun S hne hdir u hlub huU ↦ hinacc (Set.mem_univ S) hne hdir hlub huU⟩
  · rintro ⟨hup, hinacc⟩
    exact ⟨hup, fun S _ hne hdir u hlub huU ↦ hinacc hne hdir hlub huU⟩

/-- Explicit characterization of Scott-closed sets: a set is Scott-closed if and only if it is a
lower set closed under least upper bounds of nonempty directed subsets. -/
theorem scott_isClosed_iff [Preorder D] [TopologicalSpace D] [Topology.IsScott D Set.univ]
    {F : Set D} :
    IsClosed F ↔
      IsLowerSet F ∧
        ∀ ⦃S : Set D⦄, S.Nonempty → DirectedOn (· ≤ ·) S → S ⊆ F → ∀ ⦃u : D⦄, IsLUB S u →
          u ∈ F := by
  rw [Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed]
  constructor
  · rintro ⟨hlow, hcl⟩
    exact ⟨hlow, fun S hne hdir hSF u hlub ↦ hcl hSF hne hdir hlub⟩
  · rintro ⟨hlow, hcl⟩
    exact ⟨hlow, fun S hSF hne hdir u hlub ↦ hcl hne hdir hSF hlub⟩

/-- In the Scott topology, the closure of a singleton `{x}` is the principal lower set `Set.Iic x`.
-/
theorem scott_closure_singleton [Preorder D] [TopologicalSpace D] [Topology.IsScott D Set.univ]
    (x : D) : closure ({x} : Set D) = Set.Iic x :=
  Topology.IsScott.closure_singleton

/-- The Scott topology recovers the underlying preorder as its specialization order:
`x ≤ y` if and only if `x ∈ closure {y}`. -/
theorem scott_le_iff_mem_closure_singleton [Preorder D] [TopologicalSpace D]
    [Topology.IsScott D Set.univ] {x y : D} :
    x ≤ y ↔ x ∈ closure ({y} : Set D) := by
  rw [scott_closure_singleton, Set.mem_Iic]

end ScottTopology

/-! ### Section 2: Separate vs. Joint Continuity and Cartesian Closedness of `DCPO` -/

section SeparateContinuityAndCCC

/-- **Separate vs. Joint Scott Continuity**: a function `f : D × E → F` between preorders is
jointly Scott-continuous if and only if it is separately Scott-continuous in each coordinate. -/
theorem scottContinuous_prod_iff_separate {D E F : Type*} [Preorder D] [Preorder E] [Preorder F]
    {f : D × E → F} :
    ScottContinuous f ↔
      (∀ d : D, ScottContinuous fun e : E ↦ f (d, e)) ∧
        (∀ e : E, ScottContinuous fun d : D ↦ f (d, e)) := by
  constructor
  · intro hf
    refine ⟨fun d ↦ ?_, fun e ↦ ?_⟩
    · exact (ScottContinuous.prodMk (ScottContinuous.const d) ScottContinuous.id).comp hf
    · exact (ScottContinuous.prodMk ScottContinuous.id (ScottContinuous.const e)).comp hf
  · rintro ⟨hf₂, hf₁⟩ S hSne hSdir ⟨u, v⟩ hlub
    have hmono : Monotone f := by
      rintro ⟨d₁, e₁⟩ ⟨d₂, e₂⟩ ⟨hd, he⟩
      exact ((hf₁ e₁).monotone hd).trans ((hf₂ d₂).monotone he)
    have h₁ne : (Prod.fst '' S).Nonempty := hSne.image Prod.fst
    have h₂ne : (Prod.snd '' S).Nonempty := hSne.image Prod.snd
    have h₁dir : DirectedOn (· ≤ ·) (Prod.fst '' S) :=
      directedOn_image.mpr (hSdir.mono fun _ _ h ↦ h.1)
    have h₂dir : DirectedOn (· ≤ ·) (Prod.snd '' S) :=
      directedOn_image.mpr (hSdir.mono fun _ _ h ↦ h.2)
    have h₁lub : IsLUB (Prod.fst '' S) u := ScottContinuous.fst hSne hSdir hlub
    have h₂lub : IsLUB (Prod.snd '' S) v := ScottContinuous.snd hSne hSdir hlub
    refine ⟨?_, fun z hz ↦ ?_⟩
    · rintro _ ⟨p, hpS, rfl⟩
      exact hmono (hlub.1 hpS)
    · have hdv : ∀ d ∈ Prod.fst '' S, f (d, v) ≤ z := by
        rintro d ⟨⟨d', e₁⟩, hde₁, rfl⟩
        have hlub_d : IsLUB ((fun e ↦ f (d', e)) '' (Prod.snd '' S)) (f (d', v)) :=
          hf₂ d' h₂ne h₂dir h₂lub
        refine hlub_d.2 ?_
        rintro _ ⟨e, ⟨⟨d₂, e'⟩, hde₂, rfl⟩, rfl⟩
        obtain ⟨⟨d₃, e₃⟩, hde₃, hle₁, hle₂⟩ := hSdir (d', e₁) hde₁ (d₂, e') hde₂
        exact (hmono (show (d', e') ≤ (d₃, e₃) from ⟨hle₁.1, hle₂.2⟩)).trans
          (hz ⟨(d₃, e₃), hde₃, rfl⟩)
      have hlub_v : IsLUB ((fun d ↦ f (d, v)) '' (Prod.fst '' S)) (f (u, v)) :=
        hf₁ v h₁ne h₁dir h₁lub
      refine hlub_v.2 ?_
      rintro _ ⟨d, hd, rfl⟩
      exact hdv d hd

/-- Scoped pointwise preorder on `Order.ScottContinuousHom D E`. -/
scoped instance instPreorderScottContinuousHom {D E : Type*} [Preorder D] [Preorder E] :
    Preorder (Order.ScottContinuousHom D E) :=
  Preorder.lift (fun f : Order.ScottContinuousHom D E ↦ (f : D → E))

/-- Pointwise characterization of the scoped order on `Order.ScottContinuousHom D E`. -/
theorem scottContinuousHom_le_iff {D E : Type*} [Preorder D] [Preorder E]
    {f g : Order.ScottContinuousHom D E} : f ≤ g ↔ ∀ x : D, f x ≤ g x :=
  Iff.rfl

/-- Scoped pointwise partial order on `Order.ScottContinuousHom D E` when `E` is a partial order. -/
scoped instance instPartialOrderScottContinuousHom {D E : Type*} [Preorder D] [PartialOrder E] :
    PartialOrder (Order.ScottContinuousHom D E) where
  __ := instPreorderScottContinuousHom
  le_antisymm _ _ h₁ h₂ := DFunLike.ext _ _ fun x ↦ le_antisymm (h₁ x) (h₂ x)

/-- Evaluation of a directed family of Scott-continuous homomorphisms at a point `x` is directed. -/
theorem directedOn_scottContinuousHom_eval_image {D E : Type*} [Preorder D] [Preorder E]
    {ℱ : Set (Order.ScottContinuousHom D E)} (hdir : DirectedOn (· ≤ ·) ℱ) (x : D) :
    DirectedOn (· ≤ ·) ((fun f : Order.ScottContinuousHom D E ↦ f x) '' ℱ) :=
  directedOn_image.mpr (hdir.mono fun _ _ h ↦ h x)

/-- Pointwise directed supremum of a nonempty directed family of Scott-continuous homomorphisms. -/
noncomputable def directedSupHom {D E : Type*} [Preorder D] [Preorder E]
    [Order.IsDirectedComplete E] (ℱ : Set (Order.ScottContinuousHom D E)) (hne : ℱ.Nonempty)
    (hdir : DirectedOn (· ≤ ·) ℱ) : Order.ScottContinuousHom D E where
  toFun x :=
    Order.directedSup ((fun f : Order.ScottContinuousHom D E ↦ f x) '' ℱ) (hne.image _)
      (directedOn_scottContinuousHom_eval_image hdir x)
  scottContinuous' := by
    intro S hSne hSdir u hSlub
    have hlub_at : ∀ x : D,
        IsLUB ((fun f : Order.ScottContinuousHom D E ↦ f x) '' ℱ)
          (Order.directedSup ((fun f : Order.ScottContinuousHom D E ↦ f x) '' ℱ) (hne.image _)
            (directedOn_scottContinuousHom_eval_image hdir x)) :=
      fun x ↦ Order.isLUB_directedSup (hne.image _)
        (directedOn_scottContinuousHom_eval_image hdir x)
    refine ⟨?_, fun z hz ↦ ?_⟩
    · rintro _ ⟨x, hxS, rfl⟩
      refine (hlub_at x).2 ?_
      rintro _ ⟨f, hfℱ, rfl⟩
      exact (f.monotone (hSlub.1 hxS)).trans ((hlub_at u).1 ⟨f, hfℱ, rfl⟩)
    · refine (hlub_at u).2 ?_
      rintro _ ⟨f, hfℱ, rfl⟩
      refine (f.scottContinuous hSne hSdir hSlub).2 ?_
      rintro _ ⟨x, hxS, rfl⟩
      exact ((hlub_at x).1 ⟨f, hfℱ, rfl⟩).trans (hz ⟨x, hxS, rfl⟩)

/-- Pointwise evaluation formula for `directedSupHom`. -/
@[simp]
theorem directedSupHom_apply {D E : Type*} [Preorder D] [Preorder E] [Order.IsDirectedComplete E]
    (ℱ : Set (Order.ScottContinuousHom D E)) (hne : ℱ.Nonempty) (hdir : DirectedOn (· ≤ ·) ℱ)
    (x : D) :
    directedSupHom ℱ hne hdir x =
      Order.directedSup ((fun f : Order.ScottContinuousHom D E ↦ f x) '' ℱ) (hne.image _)
        (directedOn_scottContinuousHom_eval_image hdir x) := by
  rfl

/-- `directedSupHom ℱ hne hdir` is a least upper bound of `ℱ` in `Order.ScottContinuousHom D E`. -/
theorem isLUB_directedSupHom {D E : Type*} [Preorder D] [Preorder E] [Order.IsDirectedComplete E]
    {ℱ : Set (Order.ScottContinuousHom D E)} (hne : ℱ.Nonempty) (hdir : DirectedOn (· ≤ ·) ℱ) :
    IsLUB ℱ (directedSupHom ℱ hne hdir) := by
  refine ⟨fun f hfℱ x ↦ ?_, fun g hg x ↦ ?_⟩
  · exact (Order.isLUB_directedSup (hne.image _)
      (directedOn_scottContinuousHom_eval_image hdir x)).1 ⟨f, hfℱ, rfl⟩
  · refine (Order.isLUB_directedSup (hne.image _)
      (directedOn_scottContinuousHom_eval_image hdir x)).2 ?_
    rintro _ ⟨f, hfℱ, rfl⟩
    exact hg hfℱ x

/-- Scoped directed-completeness instance on `Order.ScottContinuousHom D E` with pointwise directed
suprema whenever `E` is directed-complete. -/
scoped instance instIsDirectedCompleteScottContinuousHom {D E : Type*} [Preorder D] [Preorder E]
    [Order.IsDirectedComplete E] : Order.IsDirectedComplete (Order.ScottContinuousHom D E) where
  exists_isLUB ℱ hne hdir := ⟨directedSupHom ℱ hne hdir, isLUB_directedSupHom hne hdir⟩

/-- Pointwise evaluation of a directed supremum of Scott-continuous homomorphisms into a dcpo. -/
theorem directedSup_scottContinuousHom_apply {D E : Type*} [Preorder D] [PartialOrder E]
    [Order.IsDirectedComplete E] {ℱ : Set (Order.ScottContinuousHom D E)} (hne : ℱ.Nonempty)
    (hdir : DirectedOn (· ≤ ·) ℱ) (x : D) :
    Order.directedSup ℱ hne hdir x =
      Order.directedSup ((fun f : Order.ScottContinuousHom D E ↦ f x) '' ℱ) (hne.image _)
        (directedOn_scottContinuousHom_eval_image hdir x) := by
  have heq : Order.directedSup ℱ hne hdir = directedSupHom ℱ hne hdir :=
    (Order.isLUB_directedSup hne hdir).unique (isLUB_directedSupHom hne hdir)
  rw [heq, directedSupHom_apply]

/-- Pointwise evaluation at `x : D` is a Scott-continuous functional
`Order.ScottContinuousHom D E → E` whenever `E` is a dcpo. -/
theorem scottContinuous_eval_at {D E : Type*} [Preorder D] [PartialOrder E]
    [Order.IsDirectedComplete E] (x : D) :
    ScottContinuous (fun f : Order.ScottContinuousHom D E ↦ f x) := by
  intro ℱ hne hdir g hglub
  have hge : g = directedSupHom ℱ hne hdir := hglub.unique (isLUB_directedSupHom hne hdir)
  dsimp only
  rw [hge, directedSupHom_apply]
  exact Order.isLUB_directedSup (hne.image _) (directedOn_scottContinuousHom_eval_image hdir x)

/-- Canonical equivalence between `Order.ScottContinuousHom D E` and continuous maps
`C(Topology.WithScott D, Topology.WithScott E)` in the Scott topology. -/
def scottContinuousHomEquivContinuousMap (D E : Type*) [Preorder D] [Preorder E] :
    Order.ScottContinuousHom D E ≃ C(Topology.WithScott D, Topology.WithScott E) where
  toFun f :=
    ⟨fun x ↦ Topology.WithScott.toScott (f (Topology.WithScott.ofScott x)),
      scottTopology_continuous_iff_scottContinuous.mpr fun S hne hdir u hlub ↦
        f.scottContinuous hne hdir hlub⟩
  invFun g :=
    ⟨fun x ↦ Topology.WithScott.ofScott (g (Topology.WithScott.toScott x)),
      fun S hne hdir u hlub ↦
        (scottTopology_continuous_iff_scottContinuous.mp g.continuous) hne hdir hlub⟩
  left_inv _ := DFunLike.ext _ _ fun _ ↦ rfl
  right_inv _ := by ext _; rfl

/-- Evaluation of `scottContinuousHomEquivContinuousMap`. -/
@[simp]
theorem scottContinuousHomEquivContinuousMap_apply {D E : Type*} [Preorder D] [Preorder E]
    (f : Order.ScottContinuousHom D E) (x : Topology.WithScott D) :
    scottContinuousHomEquivContinuousMap D E f x =
      Topology.WithScott.toScott (f (Topology.WithScott.ofScott x)) := by
  rfl

/-- Evaluation of `(scottContinuousHomEquivContinuousMap D E).symm`. -/
@[simp]
theorem scottContinuousHomEquivContinuousMap_symm_apply {D E : Type*} [Preorder D] [Preorder E]
    (g : C(Topology.WithScott D, Topology.WithScott E)) (x : D) :
    (scottContinuousHomEquivContinuousMap D E).symm g x =
      Topology.WithScott.ofScott (g (Topology.WithScott.toScott x)) := by
  rfl

/-- **Evaluation morphism in `DCPO`**: `(f, x) ↦ f x` is jointly Scott-continuous when `E` is a
dcpo. -/
def scottEval {D E : Type*} [Preorder D] [PartialOrder E] [Order.IsDirectedComplete E] :
    Order.ScottContinuousHom (Order.ScottContinuousHom D E × D) E where
  toFun p := p.1 p.2
  scottContinuous' :=
    scottContinuous_prod_iff_separate.mpr
      ⟨fun f ↦ f.scottContinuous, fun x ↦ scottContinuous_eval_at x⟩

/-- Evaluation formula for `scottEval`. -/
@[simp]
theorem scottEval_apply {D E : Type*} [Preorder D] [PartialOrder E] [Order.IsDirectedComplete E]
    (f : Order.ScottContinuousHom D E) (x : D) : scottEval (f, x) = f x := by
  rfl

/-- **Currying morphism in `DCPO`**: turns a jointly Scott-continuous homomorphism `D × E → F` into
a Scott-continuous homomorphism `D → Order.ScottContinuousHom E F`. -/
def scottCurry {D E F : Type*} [Preorder D] [Preorder E] [Preorder F]
    (f : Order.ScottContinuousHom (D × E) F) :
    Order.ScottContinuousHom D (Order.ScottContinuousHom E F) where
  toFun d := ⟨fun e ↦ f (d, e), (scottContinuous_prod_iff_separate.mp f.scottContinuous).1 d⟩
  scottContinuous' := by
    intro S hSne hSdir u hSlub
    refine ⟨?_, fun h hh e ↦ ?_⟩
    · rintro _ ⟨d, hdS, rfl⟩ e
      exact f.monotone ⟨hSlub.1 hdS, le_rfl⟩
    · have hf_e : ScottContinuous (fun d : D ↦ f (d, e)) :=
        (scottContinuous_prod_iff_separate.mp f.scottContinuous).2 e
      refine (hf_e hSne hSdir hSlub).2 ?_
      rintro _ ⟨d, hdS, rfl⟩
      exact hh ⟨d, hdS, rfl⟩ e

/-- Evaluation formula for `scottCurry`. -/
@[simp]
theorem scottCurry_apply {D E F : Type*} [Preorder D] [Preorder E] [Preorder F]
    (f : Order.ScottContinuousHom (D × E) F) (d : D) (e : E) :
    scottCurry f d e = f (d, e) := by
  rfl

/-- **Uncurrying morphism in `DCPO`**: turns a Scott-continuous homomorphism
`D → Order.ScottContinuousHom E F` into a jointly Scott-continuous homomorphism `D × E → F` when
`F` is a dcpo. -/
def scottUncurry {D E F : Type*} [Preorder D] [Preorder E] [PartialOrder F]
    [Order.IsDirectedComplete F] (g : Order.ScottContinuousHom D (Order.ScottContinuousHom E F)) :
    Order.ScottContinuousHom (D × E) F where
  toFun p := g p.1 p.2
  scottContinuous' := by
    rw [scottContinuous_prod_iff_separate]
    refine ⟨fun d ↦ (g d).scottContinuous, fun e ↦ ?_⟩
    exact g.scottContinuous.comp (scottContinuous_eval_at e)

/-- Evaluation formula for `scottUncurry`. -/
@[simp]
theorem scottUncurry_apply {D E F : Type*} [Preorder D] [Preorder E] [PartialOrder F]
    [Order.IsDirectedComplete F] (g : Order.ScottContinuousHom D (Order.ScottContinuousHom E F))
    (d : D) (e : E) : scottUncurry g (d, e) = g d e := by
  rfl

/-- Universal computation law for exponential objects in `DCPO`:
`scottEval (scottCurry f d, e) = f (d, e)`. -/
theorem scottEval_scottCurry {D E F : Type*} [Preorder D] [Preorder E] [PartialOrder F]
    [Order.IsDirectedComplete F] (f : Order.ScottContinuousHom (D × E) F) (d : D) (e : E) :
    scottEval (scottCurry f d, e) = f (d, e) := by
  rfl

/-- Uniqueness of currying in `DCPO`: any `g : Order.ScottContinuousHom D (Order.ScottContinuousHom
E F)` factorizing `f` through `scottEval` equals `scottCurry f`. -/
theorem scottCurry_unique {D E F : Type*} [Preorder D] [Preorder E] [PartialOrder F]
    [Order.IsDirectedComplete F] {f : Order.ScottContinuousHom (D × E) F}
    {g : Order.ScottContinuousHom D (Order.ScottContinuousHom E F)}
    (hg : ∀ (d : D) (e : E), scottEval (g d, e) = f (d, e)) : g = scottCurry f := by
  refine DFunLike.ext _ _ fun d ↦ DFunLike.ext _ _ fun e ↦ ?_
  exact hg d e

/-- **Cartesian Closedness of `DCPO` (Currying Order Isomorphism)**: currying and uncurrying
establish an order isomorphism
`Order.ScottContinuousHom (D × E) F ≃o Order.ScottContinuousHom D (Order.ScottContinuousHom E F)`
whenever `F` is a dcpo. -/
def scottContinuousCurryOrderIso {D E F : Type*} [Preorder D] [Preorder E] [PartialOrder F]
    [Order.IsDirectedComplete F] :
    Order.ScottContinuousHom (D × E) F ≃o
      Order.ScottContinuousHom D (Order.ScottContinuousHom E F) where
  toFun := scottCurry
  invFun := scottUncurry
  left_inv _ := DFunLike.ext _ _ fun ⟨_, _⟩ ↦ rfl
  right_inv _ := DFunLike.ext _ _ fun _ ↦ DFunLike.ext _ _ fun _ ↦ rfl
  map_rel_iff' := by
    intro f₁ f₂
    constructor
    · rintro h ⟨d, e⟩
      exact h d e
    · intro h d e
      exact h (d, e)

/-- Evaluation formula for `scottContinuousCurryOrderIso`. -/
@[simp]
theorem scottContinuousCurryOrderIso_apply {D E F : Type*} [Preorder D] [Preorder E]
    [PartialOrder F] [Order.IsDirectedComplete F] (f : Order.ScottContinuousHom (D × E) F)
    (d : D) (e : E) :
    scottContinuousCurryOrderIso f d e = f (d, e) := by
  rfl

/-- Evaluation formula for `scottContinuousCurryOrderIso.symm`. -/
@[simp]
theorem scottContinuousCurryOrderIso_symm_apply {D E F : Type*} [Preorder D] [Preorder E]
    [PartialOrder F] [Order.IsDirectedComplete F]
    (g : Order.ScottContinuousHom D (Order.ScottContinuousHom E F)) (d : D) (e : E) :
    scottContinuousCurryOrderIso.symm g (d, e) = g d e := by
  rfl

end SeparateContinuityAndCCC

/-! ### Section 3: Dana Scott's Way-Below Relation, Continuous/Algebraic Dcpos, and Interpolation -/

section WayBelowAndContinuousDcpos

/-- Transparent abbreviation for Dana Scott's way-below relation `Order.WayBelow`. -/
abbrev WayBelowRel {P : Type*} [Preorder P] (x y : P) : Prop :=
  Order.WayBelow x y

/-- Unfolding equality relating `WayBelowRel` to `Order.WayBelow`. -/
theorem wayBelowRel_def {P : Type*} [Preorder P] (x y : P) :
    WayBelowRel x y = Order.WayBelow x y :=
  rfl

/-- Equivalence relating `WayBelowRel` to `Order.WayBelow`. -/
theorem wayBelowRel_iff_orderWayBelow {P : Type*} [Preorder P] {x y : P} :
    WayBelowRel x y ↔ Order.WayBelow x y :=
  Iff.rfl

private lemma wayBelow_map_of_orderIso {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q)
    {x y : P} (h : Order.WayBelow x y) : Order.WayBelow (e x) (e y) := by
  intro D u hne hdir hlub hyu
  have hne' : (e.symm '' D).Nonempty := hne.image e.symm
  have hdir' : DirectedOn (· ≤ ·) (e.symm '' D) :=
    directedOn_image.mpr (hdir.mono fun _ _ hle ↦ e.symm.monotone hle)
  have hlub' : IsLUB (e.symm '' D) (e.symm u) := by
    refine ⟨?_, fun p hp ↦ ?_⟩
    · rintro _ ⟨d, hd, rfl⟩
      exact e.symm.monotone (hlub.1 hd)
    · have hle : u ≤ e p := hlub.2 fun d hd ↦ e.symm_apply_le.mp (hp ⟨d, hd, rfl⟩)
      simpa using e.symm.monotone hle
  have hyu' : y ≤ e.symm u := e.symm_apply_apply y ▸ e.symm.monotone hyu
  obtain ⟨_, ⟨d, hd, rfl⟩, hxd⟩ := h (e.symm u) hne' hdir' hlub' hyu'
  exact ⟨d, hd, e.le_symm_apply.mp hxd⟩

/-- Order isomorphisms preserve and reflect `Order.WayBelow`. -/
theorem wayBelow_map_iff {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q) {x y : P} :
    Order.WayBelow (e x) (e y) ↔ Order.WayBelow x y :=
  ⟨fun h ↦ by simpa using wayBelow_map_of_orderIso e.symm h, fun h ↦ wayBelow_map_of_orderIso e h⟩

/-- **Dana Scott's Way-Below Interpolation Property**: in any continuous preorder, if `x ≪ z`,
then there exists an intermediate element `y` with `x ≪ y` and `y ≪ z`. -/
theorem wayBelow_interpolation_property {P : Type*} [Preorder P] [Order.IsContinuousPreorder P]
    {x z : P} (hxz : Order.WayBelow x z) :
    ∃ y : P, Order.WayBelow x y ∧ Order.WayBelow y z :=
  Order.WayBelow.exists_between hxz

/-- **Strong Finite Interpolation Property**: in any continuous preorder, for any finite set `F` of
elements way below `z`, there exists `y ≪ z` such that every `a ∈ F` satisfies `a ≪ y`. -/
theorem wayBelow_finset_interpolation {P : Type*} [Preorder P] [Order.IsContinuousPreorder P]
    (F : Finset P) {z : P} (hF : ∀ a ∈ F, Order.WayBelow a z) :
    ∃ y : P, (∀ a ∈ F, Order.WayBelow a y) ∧ Order.WayBelow y z := by
  classical
  have hupper : ∃ w : P, (∀ a ∈ F, a ≤ w) ∧ Order.WayBelow w z := by
    induction F using Finset.induction_on with
    | empty =>
      obtain ⟨w, hw⟩ := Order.IsContinuousPreorder.nonempty_wayBelow z
      exact ⟨w, fun _ ha ↦ False.elim (Finset.notMem_empty _ ha), hw⟩
    | @insert a s has ih =>
      obtain ⟨w₀, hw₀_le, hw₀z⟩ :=
        ih (fun b hb ↦ hF b (Finset.mem_insert_of_mem hb))
      have haz : Order.WayBelow a z := hF a (Finset.mem_insert_self a s)
      obtain ⟨w, hwz, haw, hw₀w⟩ :=
        Order.IsContinuousPreorder.directedOn_wayBelow z a haz w₀ hw₀z
      refine ⟨w, fun b hb ↦ ?_, hwz⟩
      rcases Finset.mem_insert.mp hb with rfl | hbs
      · exact haw
      · exact (hw₀_le b hbs).trans hw₀w
  obtain ⟨w, hw_le, hwz⟩ := hupper
  obtain ⟨y, hwy, hyz⟩ := wayBelow_interpolation_property hwz
  exact ⟨y, fun a ha ↦ Order.WayBelow.mono (hw_le a ha) hwy le_rfl, hyz⟩

/-- A **continuous dcpo** (continuous domain) is a partial order that is both directed-complete
(`Order.IsDirectedComplete`) and continuous (`Order.IsContinuousPreorder`). -/
abbrev IsContinuousDcpo (P : Type*) [PartialOrder P] : Prop :=
  Order.IsDirectedComplete P ∧ Order.IsContinuousPreorder P

/-- Unfolding equality for `IsContinuousDcpo`. -/
theorem isContinuousDcpo_def (P : Type*) [PartialOrder P] :
    IsContinuousDcpo P = (Order.IsDirectedComplete P ∧ Order.IsContinuousPreorder P) :=
  rfl

/-- Characterization of `IsContinuousDcpo` as the conjunction of directed completeness and
continuity. -/
theorem isContinuousDcpo_iff {P : Type*} [PartialOrder P] :
    IsContinuousDcpo P ↔ Order.IsDirectedComplete P ∧ Order.IsContinuousPreorder P :=
  Iff.rfl

/-- An **algebraic dcpo** (algebraic domain) is a partial order that is both directed-complete
(`Order.IsDirectedComplete`) and algebraic (`Order.IsAlgebraicPreorder`). -/
abbrev IsAlgebraicDcpo (P : Type*) [PartialOrder P] : Prop :=
  Order.IsDirectedComplete P ∧ Order.IsAlgebraicPreorder P

/-- Unfolding equality for `IsAlgebraicDcpo`. -/
theorem isAlgebraicDcpo_def (P : Type*) [PartialOrder P] :
    IsAlgebraicDcpo P = (Order.IsDirectedComplete P ∧ Order.IsAlgebraicPreorder P) :=
  rfl

/-- Characterization of `IsAlgebraicDcpo` as the conjunction of directed completeness and
algebraicity. -/
theorem isAlgebraicDcpo_iff {P : Type*} [PartialOrder P] :
    IsAlgebraicDcpo P ↔ Order.IsDirectedComplete P ∧ Order.IsAlgebraicPreorder P :=
  Iff.rfl

/-- Every algebraic dcpo is a continuous dcpo. -/
theorem isAlgebraicDcpo_to_isContinuousDcpo {P : Type*} [PartialOrder P]
    (h : IsAlgebraicDcpo P) : IsContinuousDcpo P :=
  ⟨h.1, @Order.IsAlgebraicPreorder.isContinuousPreorder P _ h.2⟩

private lemma isContinuousPreorder_of_orderIso {P Q : Type*} [Preorder P] [Preorder Q]
    [Order.IsContinuousPreorder P] (e : P ≃o Q) : Order.IsContinuousPreorder Q := by
  have hset : ∀ b : Q, {q : Q | Order.WayBelow q b} = e '' {p : P | Order.WayBelow p (e.symm b)} :=
    fun b ↦ by
      ext q
      constructor
      · intro hqb
        refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
        exact (wayBelow_map_iff e).mp (by simpa using hqb)
      · rintro ⟨p, hp, rfl⟩
        simpa using (wayBelow_map_iff e).mpr hp
  refine ⟨fun b ↦ ?_, fun b ↦ ?_, fun b ↦ ?_⟩
  · rw [hset b]
    exact (Order.IsContinuousPreorder.nonempty_wayBelow (e.symm b)).image e
  · rw [hset b]
    exact directedOn_image.mpr
      ((Order.IsContinuousPreorder.directedOn_wayBelow (e.symm b)).mono fun _ _ h ↦ e.monotone h)
  · rw [hset b]
    refine ⟨?_, fun u hu ↦ ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact e.le_symm_apply.mp (Order.WayBelow.le_of_preorder hp)
    · have hle : e.symm b ≤ e.symm u :=
        (Order.IsContinuousPreorder.isLUB_wayBelow (e.symm b)).2 fun p hp ↦
          e.le_symm_apply.mpr (hu ⟨p, hp, rfl⟩)
      simpa using e.monotone hle

/-- `IsContinuousDcpo` is invariant under order isomorphisms. -/
theorem isContinuousDcpo_of_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (h : IsContinuousDcpo P) (e : P ≃o Q) : IsContinuousDcpo Q := by
  have instDC : Order.IsDirectedComplete P := h.1
  have instCP : Order.IsContinuousPreorder P := h.2
  exact ⟨Order.IsDirectedComplete.of_orderIso e, isContinuousPreorder_of_orderIso e⟩

/-- Equivalence of `IsContinuousDcpo` across an order isomorphism. -/
theorem isContinuousDcpo_iff_of_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) : IsContinuousDcpo P ↔ IsContinuousDcpo Q :=
  ⟨fun h ↦ isContinuousDcpo_of_orderIso h e, fun h ↦ isContinuousDcpo_of_orderIso h e.symm⟩

/-- `IsAlgebraicDcpo` is invariant under order isomorphisms. -/
theorem isAlgebraicDcpo_of_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (h : IsAlgebraicDcpo P) (e : P ≃o Q) : IsAlgebraicDcpo Q := by
  have instDC : Order.IsDirectedComplete P := h.1
  have instAlg : Order.IsAlgebraicPreorder P := h.2
  exact ⟨Order.IsDirectedComplete.of_orderIso e, Order.IsAlgebraicPreorder.of_orderIso e⟩

end WayBelowAndContinuousDcpos

/-! ### Section 4: Topological Properties of Continuous Dcpos -/

section ContinuousDcpoTopology

/-- Every principal upper set `Set.Ici x` is compact in the Scott topology on any preorder. -/
theorem isCompact_Ici_scott {P : Type*} [Preorder P] [TopologicalSpace P]
    [Topology.IsScott P Set.univ] (x : P) : IsCompact (Set.Ici x) := by
  refine isCompact_iff_finite_subcover.mpr fun U hU_open hcover ↦ ?_
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover (Set.mem_Ici.mpr le_rfl))
  refine ⟨{i}, fun y hy ↦ ?_⟩
  rw [Set.mem_iUnion₂]
  exact ⟨i, Finset.mem_singleton_self i,
    Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) (hU_open i) hy hi⟩

/-- **Local Compactness of Continuous Domains**: every continuous preorder (in particular every
continuous dcpo) equipped with the Scott topology is locally compact, with compact neighborhoods
given by principal upper sets `Set.Ici u` for `u ≪ x`. -/
theorem locallyCompactSpace_of_isContinuousDcpo (P : Type*) [Preorder P]
    [Order.IsContinuousPreorder P] [TopologicalSpace P] [Topology.IsScott P Set.univ] :
    LocallyCompactSpace P := by
  refine LocallyCompactSpace.of_hasBasis (p := fun y x ↦ Order.WayBelow x y)
    (s := fun _ x ↦ Set.Ici x) (fun y ↦ ?_) (fun _ x _ ↦ isCompact_Ici_scott x)
  constructor
  intro t
  constructor
  · intro ht
    obtain ⟨U, hUt, hUopen, hyU⟩ := mem_nhds_iff.mp ht
    obtain ⟨_, hUway⟩ := Topology.IsScott.isOpen_iff_wayBelow.mp hUopen
    obtain ⟨u, huU, huy⟩ := hUway y hyU
    refine ⟨u, huy, fun z hz ↦
      hUt (Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) hUopen hz huU)⟩
  · rintro ⟨u, huy, hut⟩
    refine mem_nhds_iff.mpr ⟨Order.wayBelowIoi u, (Order.wayBelowIoi_subset_Ici u).trans hut,
      Topology.IsScott.isOpen_wayBelowIoi u, huy⟩

/-- **Hoffmann--Lawson Sobriety Theorem**: every continuous dcpo equipped with the Scott topology
is quasi-sober. -/
theorem quasiSober_of_isContinuousDcpo (P : Type*) [PartialOrder P] [Order.IsDirectedComplete P]
    [Order.IsContinuousPreorder P] [TopologicalSpace P] [Topology.IsScott P Set.univ] :
    QuasiSober P :=
  Topology.IsScott.quasiSober P

/-- **Baire Property of Continuous Dcpos**: every continuous dcpo equipped with the Scott topology
is a Baire space, i.e. every countable intersection of dense Scott-open sets is dense. -/
theorem baireSpace_of_isContinuousDcpo (P : Type*) [Preorder P] [Order.IsDirectedComplete P]
    [Order.IsContinuousPreorder P] [TopologicalSpace P] [Topology.IsScott P Set.univ] :
    BaireSpace P := by
  constructor
  intro f hf_open hf_dense
  rw [dense_iff_inter_open]
  intro U hU_open hU_ne
  -- Step 1: pick a base element `y₀ ∈ U ∩ f 0` with nonempty way-above cone.
  have h0_open : IsOpen (U ∩ f 0) := hU_open.inter (hf_open 0)
  have h0_ne : (U ∩ f 0).Nonempty := (hf_dense 0).inter_open_nonempty U hU_open hU_ne
  obtain ⟨z₀, hz₀⟩ := h0_ne
  obtain ⟨y₀, hy₀_mem, hy₀z₀⟩ :=
    (Topology.IsScott.isOpen_iff_wayBelow.mp h0_open).2 z₀ hz₀
  -- Step 2: inductively build an ascending `≪`-chain `c n ∈ f n` with nonempty way-above cones.
  have hstep : ∀ (n : ℕ) (y : P), (Order.wayBelowIoi y).Nonempty →
      ∃ y' : P, Order.WayBelow y y' ∧ y' ∈ f (n + 1) ∧ (Order.wayBelowIoi y').Nonempty := by
    intro n y hy_ne
    have hW_open : IsOpen (Order.wayBelowIoi y ∩ f (n + 1)) :=
      (Topology.IsScott.isOpen_wayBelowIoi y).inter (hf_open (n + 1))
    have hW_ne : (Order.wayBelowIoi y ∩ f (n + 1)).Nonempty :=
      (hf_dense (n + 1)).inter_open_nonempty (Order.wayBelowIoi y)
        (Topology.IsScott.isOpen_wayBelowIoi y) hy_ne
    obtain ⟨z, hz⟩ := hW_ne
    obtain ⟨y', hy'_mem, hy'z⟩ := (Topology.IsScott.isOpen_iff_wayBelow.mp hW_open).2 z hz
    exact ⟨y', hy'_mem.1, hy'_mem.2, ⟨z, hy'z⟩⟩
  let S := {y : P // (Order.wayBelowIoi y).Nonempty}
  let c : ℕ → S := Nat.rec ⟨y₀, ⟨z₀, hy₀z₀⟩⟩ fun n cur ↦
    ⟨Classical.choose (hstep n cur.1 cur.2),
      (Classical.choose_spec (hstep n cur.1 cur.2)).2.2⟩
  have hc0 : (c 0).1 = y₀ := rfl
  have hc_step : ∀ n : ℕ, Order.WayBelow (c n).1 (c (n + 1)).1 ∧ (c (n + 1)).1 ∈ f (n + 1) :=
    fun n ↦
      ⟨(Classical.choose_spec (hstep n (c n).1 (c n).2)).1,
        (Classical.choose_spec (hstep n (c n).1 (c n).2)).2.1⟩
  have hc_mono : Monotone (fun n : ℕ ↦ (c n).1) :=
    monotone_nat_of_le_succ fun n ↦ Order.WayBelow.le_of_preorder (hc_step n).1
  -- Step 3: take the directed supremum `w` of the chain; upper-set closure puts `w ∈ U ∩ ⋂ n, f n`.
  let D : Set P := Set.range (fun n : ℕ ↦ (c n).1)
  have hDne : D.Nonempty := ⟨(c 0).1, 0, rfl⟩
  have hDdir : DirectedOn (· ≤ ·) D := hc_mono.isChain_range.directedOn
  let w : P := Order.directedSup D hDne hDdir
  have hcw : ∀ n : ℕ, (c n).1 ≤ w := fun n ↦
    (Order.isLUB_directedSup hDne hDdir).1 ⟨n, rfl⟩
  have hwU : w ∈ U := by
    have h0le : y₀ ≤ w := hc0 ▸ hcw 0
    exact Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) hU_open h0le hy₀_mem.1
  have hwf : w ∈ ⋂ n : ℕ, f n := by
    rw [Set.mem_iInter]
    intro n
    cases n with
    | zero =>
      have h0le : y₀ ≤ w := hc0 ▸ hcw 0
      exact Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) (hf_open 0) h0le hy₀_mem.2
    | succ k =>
      exact Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) (hf_open (k + 1)) (hcw (k + 1))
        (hc_step k).2
  exact ⟨w, hwU, hwf⟩

end ContinuousDcpoTopology

/-! ### Section 5: Ideal Completion and Representation of Algebraic Dcpos -/

section IdealCompletion

private lemma ideal_mem_iff_exists_mem_of_isLUB {Q : Type*} [Preorder Q] {𝒟 : Set (Order.Ideal Q)}
    {U : Order.Ideal Q} (hne : 𝒟.Nonempty) (hdir : DirectedOn (· ≤ ·) 𝒟) (hlub : IsLUB 𝒟 U)
    (q : Q) : q ∈ U ↔ ∃ I ∈ 𝒟, q ∈ I := by
  let C : Set (Set Q) := (SetLike.coe : Order.Ideal Q → Set Q) '' 𝒟
  have hidl : ∀ s ∈ C, Order.IsIdeal s := by
    rintro _ ⟨I, _, rfl⟩
    exact I.isIdeal
  have hCdir : DirectedOn (· ⊆ ·) C := directedOn_image.mpr (hdir.mono fun _ _ h ↦ h)
  let U₀ : Order.Ideal Q := (Order.isIdeal_sUnion_of_directedOn hidl hCdir (hne.image _)).toIdeal
  have hU₀ : IsLUB 𝒟 U₀ :=
    ⟨fun I hI _ hq ↦ ⟨(I : Set Q), ⟨I, hI, rfl⟩, hq⟩,
      fun _ hB _ ⟨_, ⟨I, hI, rfl⟩, hq⟩ ↦ hB hI hq⟩
  have hUU₀ : U = U₀ := hlub.unique hU₀
  rw [hUU₀]
  exact ⟨fun ⟨_, ⟨I, hI, rfl⟩, hq⟩ ↦ ⟨I, hI, hq⟩,
    fun ⟨I, hI, hq⟩ ↦ ⟨(I : Set Q), ⟨I, hI, rfl⟩, hq⟩⟩

/-- Canonical Scott-continuous extension of a monotone map `f : Q →o P` into a dcpo `P` to the
ideal completion `Order.Ideal Q`. -/
noncomputable def idealExtension {Q P : Type*} [Preorder Q] [PartialOrder P]
    [Order.IsDirectedComplete P] (f : Q →o P) : Order.ScottContinuousHom (Order.Ideal Q) P where
  toFun I :=
    Order.directedSup (f '' (I : Set Q)) (I.nonempty.image f)
      (directedOn_image.mpr (I.directed.mono fun _ _ h ↦ f.monotone h))
  scottContinuous' := by
    intro 𝒟 hne hdir U hlub
    have hlub_I : ∀ I : Order.Ideal Q,
        IsLUB (f '' (I : Set Q))
          (Order.directedSup (f '' (I : Set Q)) (I.nonempty.image f)
            (directedOn_image.mpr (I.directed.mono fun _ _ h ↦ f.monotone h))) :=
      fun I ↦ Order.isLUB_directedSup (I.nonempty.image f)
        (directedOn_image.mpr (I.directed.mono fun _ _ h ↦ f.monotone h))
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨I, hI, rfl⟩
      refine (hlub_I I).2 ?_
      rintro _ ⟨q, hqI, rfl⟩
      exact (hlub_I U).1 ⟨q, hlub.1 hI hqI, rfl⟩
    · refine (hlub_I U).2 ?_
      rintro _ ⟨q, hqU, rfl⟩
      obtain ⟨I, hI, hqI⟩ := (ideal_mem_iff_exists_mem_of_isLUB hne hdir hlub q).mp hqU
      exact ((hlub_I I).1 ⟨q, hqI, rfl⟩).trans (hb ⟨I, hI, rfl⟩)

/-- Evaluation formula for `idealExtension`. -/
theorem idealExtension_apply {Q P : Type*} [Preorder Q] [PartialOrder P]
    [Order.IsDirectedComplete P] (f : Q →o P) (I : Order.Ideal Q) :
    idealExtension f I =
      Order.directedSup (f '' (I : Set Q)) (I.nonempty.image f)
        (directedOn_image.mpr (I.directed.mono fun _ _ h ↦ f.monotone h)) := by
  rfl

/-- `idealExtension f` agrees with `f` on every principal ideal `Order.Ideal.principal q`. -/
@[simp]
theorem idealExtension_principal {Q P : Type*} [Preorder Q] [PartialOrder P]
    [Order.IsDirectedComplete P] (f : Q →o P) (q : Q) :
    idealExtension f (Order.Ideal.principal q) = f q := by
  have hlub₁ := Order.isLUB_directedSup ((Order.Ideal.principal q).nonempty.image f)
    (directedOn_image.mpr ((Order.Ideal.principal q).directed.mono fun _ _ h ↦ f.monotone h))
  have hlub₂ : IsLUB (f '' (Order.Ideal.principal q : Set Q)) (f q) := by
    refine ⟨?_, fun b hb ↦ hb ⟨q, Order.Ideal.mem_principal.mpr le_rfl, rfl⟩⟩
    rintro _ ⟨x, hx, rfl⟩
    exact f.monotone (Order.Ideal.mem_principal.mp hx)
  exact hlub₁.unique hlub₂

/-- **Universal Property of the Ideal Completion**: every monotone map `f : Q → P` from a preorder
`Q` into a dcpo `P` extends uniquely to a Scott-continuous homomorphism `Order.Ideal Q → P`
agreeing with `f` on principal ideals. -/
theorem idealCompletion_universal_extension {Q P : Type*} [Preorder Q] [PartialOrder P]
    [Order.IsDirectedComplete P] {f : Q → P} (hf : Monotone f) :
    ∃! F : Order.ScottContinuousHom (Order.Ideal Q) P,
      ∀ q : Q, F (Order.Ideal.principal q) = f q := by
  refine ⟨idealExtension ⟨f, hf⟩, fun q ↦ idealExtension_principal ⟨f, hf⟩ q, fun G hG ↦ ?_⟩
  refine DFunLike.ext _ _ fun I ↦ ?_
  let 𝒟 : Set (Order.Ideal Q) := (fun q : Q ↦ Order.Ideal.principal q) '' (I : Set Q)
  have hne : 𝒟.Nonempty := I.nonempty.image _
  have hdir : DirectedOn (· ≤ ·) 𝒟 := by
    rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩
    obtain ⟨q, hq, h₁, h₂⟩ := I.directed q₁ hq₁ q₂ hq₂
    exact ⟨Order.Ideal.principal q, ⟨q, hq, rfl⟩,
      Order.Ideal.principal_le_iff.mpr (Order.Ideal.mem_principal.mpr h₁),
      Order.Ideal.principal_le_iff.mpr (Order.Ideal.mem_principal.mpr h₂)⟩
  have hlub_I : IsLUB 𝒟 I :=
    ⟨fun _ ⟨_, hq, h⟩ ↦ h ▸ Order.Ideal.principal_le_iff.mpr hq,
      fun B hB q hq ↦ Order.Ideal.principal_le_iff.mp (hB ⟨q, hq, rfl⟩)⟩
  have hG_img : G '' 𝒟 = f '' (I : Set Q) := by
    ext y
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨q, hq, (hG q).symm⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨Order.Ideal.principal q, ⟨q, hq, rfl⟩, hG q⟩
  have hGlub : IsLUB (f '' (I : Set Q)) (G I) := by
    rw [← hG_img]
    exact G.scottContinuous hne hdir hlub_I
  have hFlub : IsLUB (f '' (I : Set Q)) (idealExtension ⟨f, hf⟩ I) :=
    Order.isLUB_directedSup (I.nonempty.image f)
      (directedOn_image.mpr (I.directed.mono fun _ _ h ↦ hf h))
  exact hGlub.unique hFlub

/-- **Algebraic Dcpo Representation Theorem**: every algebraic dcpo `P` is order-isomorphic to
the ideal completion `Order.Ideal {k : P // IsCompactElement k}` of its poset of compact elements.
-/
noncomputable def algebraicDcpoOrderIsoIdealCompletion (P : Type*) [PartialOrder P]
    [Order.IsDirectedComplete P] [Order.IsAlgebraicPreorder P] :
    P ≃o Order.Ideal {k : P // IsCompactElement k} where
  toFun a :=
    { carrier := {k : {k : P // IsCompactElement k} | (k : P) ≤ a}
      lower' := fun _ _ hle hk ↦ le_trans hle hk
      nonempty' := by
        obtain ⟨k, hk, hka⟩ :=
          (Order.isAlgebraicPreorder_iff_compact_le.mp inferInstance).1 a
        exact ⟨⟨k, hk⟩, hka⟩
      directed' := by
        intro k₁ hk₁ k₂ hk₂
        obtain ⟨k, ⟨hk, hka⟩, h₁k, h₂k⟩ :=
          (Order.isAlgebraicPreorder_iff_compact_le.mp inferInstance).2.1 a
            k₁.1 ⟨k₁.2, hk₁⟩ k₂.1 ⟨k₂.2, hk₂⟩
        exact ⟨⟨k, hk⟩, hka, h₁k, h₂k⟩ }
  invFun I :=
    Order.directedSup (Subtype.val '' (I : Set {k : P // IsCompactElement k}))
      (I.nonempty.image Subtype.val)
      (directedOn_image.mpr (I.directed.mono fun _ _ h ↦ h))
  left_inv a := by
    have hset :
        Subtype.val '' {k : {k : P // IsCompactElement k} | (k : P) ≤ a} =
          {k : P | IsCompactElement k ∧ k ≤ a} := by
      ext x
      constructor
      · rintro ⟨⟨k, hk⟩, hka, rfl⟩
        exact ⟨hk, hka⟩
      · rintro ⟨hk, hxa⟩
        exact ⟨⟨x, hk⟩, hxa, rfl⟩
    have hlub₂ : IsLUB (Subtype.val '' {k : {k : P // IsCompactElement k} | (k : P) ≤ a}) a := by
      rw [hset]
      exact (Order.isAlgebraicPreorder_iff_compact_le.mp inferInstance).2.2 a
    exact (Order.isLUB_directedSup _ _).unique hlub₂
  right_inv I := by
    refine SetLike.ext fun k ↦ ?_
    change (k : P) ≤
      Order.directedSup (Subtype.val '' (I : Set {k : P // IsCompactElement k}))
        (I.nonempty.image Subtype.val)
        (directedOn_image.mpr (I.directed.mono fun _ _ h ↦ h)) ↔ k ∈ I
    have hlub := Order.isLUB_directedSup (I.nonempty.image Subtype.val)
      (directedOn_image.mpr (I.directed.mono fun _ _ h ↦ h))
    constructor
    · intro hle
      obtain ⟨_, ⟨m, hmI, rfl⟩, hkm⟩ :=
        k.2 _ _ (I.nonempty.image Subtype.val)
          (directedOn_image.mpr (I.directed.mono fun _ _ h ↦ h)) hlub hle
      exact I.lower hkm hmI
    · intro hkI
      exact hlub.1 ⟨k, hkI, rfl⟩
  map_rel_iff' := by
    intro a b
    constructor
    · intro hab
      have hlub := (Order.isAlgebraicPreorder_iff_compact_le.mp inferInstance).2.2 a
      refine hlub.2 fun k ⟨hk, hka⟩ ↦ ?_
      exact hab (x := ⟨k, hk⟩) hka
    · intro hab k hka
      exact le_trans hka hab

/-- Membership characterization for `algebraicDcpoOrderIsoIdealCompletion`. -/
@[simp]
theorem mem_algebraicDcpoOrderIsoIdealCompletion_iff {P : Type*} [PartialOrder P]
    [Order.IsDirectedComplete P] [Order.IsAlgebraicPreorder P]
    (a : P) (k : {k : P // IsCompactElement k}) :
    k ∈ algebraicDcpoOrderIsoIdealCompletion P a ↔ (k : P) ≤ a := by
  rfl

/-- Inverse evaluation formula for `algebraicDcpoOrderIsoIdealCompletion`. -/
@[simp]
theorem algebraicDcpoOrderIsoIdealCompletion_symm_apply {P : Type*} [PartialOrder P]
    [Order.IsDirectedComplete P] [Order.IsAlgebraicPreorder P]
    (I : Order.Ideal {k : P // IsCompactElement k}) :
    (algebraicDcpoOrderIsoIdealCompletion P).symm I =
      Order.directedSup (Subtype.val '' (I : Set {k : P // IsCompactElement k}))
        (I.nonempty.image Subtype.val)
        (directedOn_image.mpr (I.directed.mono fun _ _ h ↦ h)) := by
  rfl

end IdealCompletion

/-! ### Section 6: Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Positive witness: `Set ℕ` is an algebraic dcpo. -/
theorem isAlgebraicDcpo_set_nat : IsAlgebraicDcpo (Set ℕ) :=
  ⟨Order.isDirectedComplete_set_nat, Order.isAlgebraicPreorder_set_nat⟩

/-- Positive witness: `Set ℕ` is a continuous dcpo. -/
theorem isContinuousDcpo_set_nat : IsContinuousDcpo (Set ℕ) :=
  isAlgebraicDcpo_to_isContinuousDcpo isAlgebraicDcpo_set_nat

/-- In the powerset dcpo `Set ℕ`, `Order.WayBelow A B` holds if and only if `A` is finite and
`A ⊆ B`. -/
theorem wayBelow_set_nat_iff {A B : Set ℕ} : Order.WayBelow A B ↔ A.Finite ∧ A ⊆ B := by
  classical
  constructor
  · intro hAB
    let D : Set (Set ℕ) := {F : Set ℕ | F.Finite ∧ F ⊆ B}
    have hne : D.Nonempty := ⟨∅, Set.finite_empty, Set.empty_subset B⟩
    have hdir : DirectedOn (· ≤ ·) D := by
      rintro F₁ ⟨hF₁fin, hF₁B⟩ F₂ ⟨hF₂fin, hF₂B⟩
      exact ⟨F₁ ∪ F₂, ⟨hF₁fin.union hF₂fin, Set.union_subset hF₁B hF₂B⟩,
        Set.subset_union_left, Set.subset_union_right⟩
    have hlub : IsLUB D B := by
      refine ⟨fun F hF ↦ hF.2, fun U hU x hxB ↦ ?_⟩
      exact hU ⟨Set.finite_singleton x, Set.singleton_subset_iff.mpr hxB⟩ (Set.mem_singleton x)
    obtain ⟨F, ⟨hFfin, hFB⟩, hAF⟩ := (Order.wayBelow_iff.mp hAB) B hne hdir hlub le_rfl
    exact ⟨hFfin.subset hAF, hAF.trans hFB⟩
  · rintro ⟨hAfin, hAB⟩
    rw [Order.wayBelow_iff]
    intro D U hne hdir hlub hBU
    have hAU : A ⊆ U := hAB.trans hBU
    have hU_eq : U = ⋃₀ D := hlub.sSup_eq.symm
    have hA_mem : ∀ a ∈ hAfin.toFinset, ∃ S ∈ D, a ∈ S := by
      intro a ha
      have haU : a ∈ U := hAU (hAfin.mem_toFinset.mp ha)
      rw [hU_eq, Set.mem_sUnion] at haU
      exact haU
    have hcover : ∀ T : Finset ℕ, (∀ a ∈ T, ∃ S ∈ D, a ∈ S) → ∃ S ∈ D, (T : Set ℕ) ⊆ S := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        obtain ⟨S, hSD⟩ := hne
        exact ⟨S, hSD, by simp⟩
      | @insert a s has ih =>
        intro hT
        obtain ⟨S₁, hS₁D, haS₁⟩ := hT a (Finset.mem_insert_self a s)
        obtain ⟨S₂, hS₂D, hsS₂⟩ := ih fun b hb ↦ hT b (Finset.mem_insert_of_mem hb)
        obtain ⟨S, hSD, h₁S, h₂S⟩ := hdir S₁ hS₁D S₂ hS₂D
        refine ⟨S, hSD, fun x hx ↦ ?_⟩
        rw [Finset.coe_insert, Set.mem_insert_iff] at hx
        rcases hx with rfl | hxs
        · exact h₁S haS₁
        · exact h₂S (hsS₂ hxs)
    obtain ⟨S, hSD, hAS⟩ := hcover hAfin.toFinset hA_mem
    refine ⟨S, hSD, fun a ha ↦ hAS (hAfin.mem_toFinset.mpr ha)⟩

/-- Positive witness: `unitInterval` is a continuous dcpo. -/
theorem isContinuousDcpo_unitInterval : IsContinuousDcpo unitInterval :=
  ⟨Order.isDirectedComplete_unitInterval, inferInstance⟩

/-- Separating witness: `unitInterval` is a continuous dcpo that is not algebraic. -/
theorem not_isAlgebraicDcpo_unitInterval : ¬ IsAlgebraicDcpo unitInterval := fun h ↦
  unitInterval.not_isAlgebraicPreorder h.2

/-- Existence of a nontrivial continuous dcpo that is not algebraic. -/
theorem exists_isContinuousDcpo_not_isAlgebraicDcpo :
    ∃ (P : Type) (_ : PartialOrder P),
      Nontrivial P ∧ IsContinuousDcpo P ∧ ¬ IsAlgebraicDcpo P :=
  ⟨unitInterval, inferInstance, inferInstance, isContinuousDcpo_unitInterval,
    not_isAlgebraicDcpo_unitInterval⟩

/-- Positive topological witness: `Topology.WithScott unitInterval` is a Baire space. -/
theorem baireSpace_withScott_unitInterval : BaireSpace (Topology.WithScott unitInterval) :=
  baireSpace_of_isContinuousDcpo (Topology.WithScott unitInterval)

/-- Positive topological witness: `Topology.WithScott (Set ℕ)` is locally compact. -/
theorem locallyCompactSpace_withScott_set_nat :
    LocallyCompactSpace (Topology.WithScott (Set ℕ)) := by
  have instAlg : Order.IsAlgebraicPreorder (Set ℕ) := Order.isAlgebraicPreorder_set_nat
  have instCP : Order.IsContinuousPreorder (Set ℕ) := Order.IsAlgebraicPreorder.isContinuousPreorder
  exact locallyCompactSpace_of_isContinuousDcpo (Topology.WithScott (Set ℕ))

/-- Positive witness: `Bool` is an algebraic dcpo. -/
theorem isAlgebraicDcpo_bool : IsAlgebraicDcpo Bool :=
  ⟨inferInstance, Order.isAlgebraicPreorder_bool⟩

/-- Positive witness: `Bool` is a continuous dcpo. -/
theorem isContinuousDcpo_bool : IsContinuousDcpo Bool :=
  isAlgebraicDcpo_to_isContinuousDcpo isAlgebraicDcpo_bool

/-- Concrete Scott-continuous binary conjunction `Bool × Bool → Bool`. -/
def boolAndScottHom : Order.ScottContinuousHom (Bool × Bool) Bool where
  toFun p := p.1 && p.2
  scottContinuous' := by
    rw [scottContinuous_prod_iff_separate]
    have hfinite_sc : ∀ f : Bool → Bool, Monotone f → ScottContinuous f := by
      intro f hmono S hne _ u hlub
      refine ⟨?_, fun z hz ↦ ?_⟩
      · rintro _ ⟨b, hb, rfl⟩
        exact hmono (hlub.1 hb)
      · cases hu : u with
        | false =>
          obtain ⟨b, hb⟩ := hne
          cases hb' : b with
          | false => exact hz ⟨b, hb, by rw [hb']⟩
          | true => exact absurd (hb' ▸ hu ▸ hlub.1 hb) (by decide)
        | true =>
          by_cases ht : true ∈ S
          · exact hz ⟨true, ht, rfl⟩
          · have hsub : ∀ b ∈ S, b ≤ false := fun b hb ↦ by
              cases hb' : b
              · exact le_rfl
              · exact False.elim (ht (hb' ▸ hb))
            have htf : true ≤ false := hu ▸ hlub.2 hsub
            exact absurd htf (by decide)
    refine ⟨fun d ↦ hfinite_sc _ fun a b hab ↦ ?_, fun e ↦ hfinite_sc _ fun a b hab ↦ ?_⟩
    · cases d <;> cases a <;> cases b <;> first | exact le_rfl | exact Bool.false_le _ |
        exact absurd hab (by decide)
    · cases e <;> cases a <;> cases b <;> first | exact le_rfl | exact Bool.false_le _ |
        exact absurd hab (by decide)

/-- Evaluation formula for `boolAndScottHom`. -/
@[simp]
theorem boolAndScottHom_apply (a b : Bool) : boolAndScottHom (a, b) = (a && b) := by
  rfl

/-- Concrete CCC currying witness on `Bool`: currying `boolAndScottHom` yields pointwise
conjunction, and round-trips identically under `scottContinuousCurryOrderIso`. -/
private theorem bool_ccc_currying_witness :
    (∀ a b : Bool, scottContinuousCurryOrderIso boolAndScottHom a b = (a && b)) ∧
      (scottContinuousCurryOrderIso (D := Bool) (E := Bool) (F := Bool)).symm
        (scottContinuousCurryOrderIso boolAndScottHom) = boolAndScottHom ∧
      scottEval (scottCurry boolAndScottHom true, false) = false ∧
      scottEval (scottCurry boolAndScottHom true, true) = true := by
  exact ⟨fun _ _ ↦ rfl, DFunLike.ext _ _ fun ⟨_, _⟩ ↦ rfl, rfl, rfl⟩

end Witnesses

end PaperLib.Order.ContinuousDomain

end
