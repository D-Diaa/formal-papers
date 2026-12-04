/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.Monad.ParameterisedInitialAlgebra
public import Mathlib.CategoryTheory.Monad.Kleisli

/-!
# The Lift Monad on Directed-Complete Posets and Strict Scott-Continuous Maps

This module develops the domain-theoretic lift monad $\mathcal{T} = (-)_{\perp}$ on the category
of directed-complete partial orders `Order.DcpoCat` and its Kleisli equivalence with the category
of pointed dcpos and strict Scott-continuous maps `Order.PointedDcpoCat`:

1. **Lifted dcpo `WithBot D`**: adjoining a least element `⊥` to a dcpo `D` preserves directed
   completeness (`Order.instIsDirectedCompleteWithBot`), the canonical embedding
   `(↑) : D → WithBot D` is Scott-continuous (`Order.withBot_scottContinuous_coe`), and any
   Scott-continuous map `f : ScottContinuousHom D E` bounded below by `b : E` extends uniquely to
   a Scott-continuous map `Order.withBotLiftScott b f hb` sending `⊥ ↦ b` and `↑d ↦ f d`.
2. **Strict Scott-continuous maps and `Order.PointedDcpoCat`**: bundled bottom-preserving
   Scott-continuous maps between pointed preorders (`Order.StrictScottContinuousHom`), pointwise
   partial order, bottom element, directed completeness when the codomain is a pointed dcpo, and
   the concrete, poset-enriched category `Order.PointedDcpoCat.{u}` ($\mathbf{DCPO}_{\perp!}$).
3. **The lift monad and Kleisli equivalence**: the endofunctor `Order.liftFunctor` on
   `Order.DcpoCat.{u}`, its monad structure `Order.liftMonad`, and the equivalence of categories
   `Order.kleisliLiftEquiv : CategoryTheory.Kleisli Order.liftMonad ≌ Order.PointedDcpoCat.{u}`.
4. **Non-degeneracy witness**: explicit separation of `⊥` and `↑PUnit.unit` in `WithBot PUnit`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `Order.withBotLiftScott`: universal Scott-continuous extension `WithBot D → E` of a
  Scott-continuous map bounded below by `b : E`.
- `Order.StrictScottContinuousHom`, `Order.StrictScottContinuousHom.id`,
  `Order.StrictScottContinuousHom.comp`: bundled strict (bottom-preserving) Scott-continuous maps
  between pointed preorders.
- `Order.PointedDcpoCat`, `Order.PointedDcpoCat.of`, `Order.PointedDcpoCat.Hom`,
  `Order.PointedDcpoCat.ofHom`, `Order.PointedDcpoCat.isoMk`: the concrete order-enriched category
  of pointed dcpos and strict Scott-continuous maps.
- `Order.liftExtend`, `Order.liftFunctor`, `Order.liftMonad`: Kleisli extension, the lift
  endofunctor, and the lift monad on `Order.DcpoCat.{u}`.
- `Order.withBotNonBotOrderIso`, `Order.withBotSubtypeNeOrderIso`: canonical order isomorphisms
  between lifted posets and non-bottom sub-posets.
- `Order.kleisliToPointedDcpo`, `Order.pointedDcpoToKleisli`, `Order.kleisliLiftUnitIso`,
  `Order.kleisliLiftCounitIso`, `Order.kleisliLiftEquiv`: comparison functors, unit/counit
  natural isomorphisms, and the Kleisli equivalence
  `CategoryTheory.Kleisli Order.liftMonad ≌ Order.PointedDcpoCat.{u}`.

## Main results

- `Order.withBot_isLUB_coe`, `Order.withBot_isLUB_coe_iff`, `Order.withBot_isLUB_bot`:
  characterizations of least upper bounds in `WithBot D`.
- `Order.instIsDirectedCompleteWithBot`, `Order.withBot_scottContinuous_coe`,
  `Order.scottContinuous_withBot_recBotCoe`, `Order.withBotLiftScott_unique`: directed
  completeness of `WithBot D`, Scott-continuity of `(↑)`, and uniqueness of `withBotLiftScott`.
- `Order.instIsDirectedCompleteStrictScottContinuousHom`,
  `Order.instOrderEnrichedCategoryPointedDcpoCat`, `Order.pointedDcpoCat_homLE_iff`: directed
  completeness of `StrictScottContinuousHom P Q` and poset enrichment of `Order.PointedDcpoCat`.
- `Order.liftExtend_id`, `Order.liftExtend_comp`, `Order.liftMonad_assoc`,
  `Order.liftMonad_left_unit`, `Order.liftMonad_right_unit`: Kleisli extension and monad laws.
- `Order.instIsDirectedCompleteSubtypeNeBot`, `Order.scottContinuous_subtypeVal_neBot`: directed
  completeness and Scott-continuity of the non-bottom sub-dcpo `{x : P // x ≠ ⊥}`.
- `Order.liftMonad_nontrivial_punit`, `Order.nontrivial_withBot_punit`: nontriviality of the
  lifted terminal poset `WithBot PUnit`.

## References

* [G. Gierz et al., *A Compendium of Continuous Lattices*][GierzEtAl1980] (1980), Springer-Verlag,
  Berlin–New York, Ch. II, ISBN 3-540-10111-X, MR614752.
* [S. Abramsky and A. Jung, *Domain Theory*][abramsky_gabbay_maibaum_1994] (1994), Handbook of Logic
  in Computer Science, Vol. 3: Semantic Structures, 1–168, Section 3, ISBN 0-19-853762-X, Zbl
  0829.68111.
* S. Mac Lane, *Categories for the Working Mathematician* (1998), Graduate Texts in Mathematics 5,
  Ch. VI, §5, doi:10.1007/978-1-4757-4721-8, ISBN 978-0-387-98403-2, MR1712872.
* [E. Riehl, *Category theory in context*][riehl2017] (2017), Dover Publications, Ch. 5, §5.2, ISBN
  048680903X.

## Tags

domain theory, dcpo, lift monad, Kleisli category, strict Scott-continuous map
-/

public section

universe u v w

namespace Order

open CategoryTheory Set

/-! ### 1. Lifted DCPO `WithBot D` and Universal Property -/

section WithBotDcpo

/-- Auxiliary preimage `{d : D | (d : WithBot D) ∈ S}` of a subset `S : Set (WithBot D)`. -/
private def unbotSet {D : Type*} (S : Set (WithBot D)) : Set D :=
  {d : D | (d : WithBot D) ∈ S}

private lemma unbotSet_directedOn {D : Type*} [Preorder D] {S : Set (WithBot D)}
    (hSdir : DirectedOn (· ≤ ·) S) :
    DirectedOn (· ≤ ·) (unbotSet S) := by
  intro d₁ hd₁ d₂ hd₂
  obtain ⟨z, hzS, h₁z, h₂z⟩ := hSdir (d₁ : WithBot D) hd₁ (d₂ : WithBot D) hd₂
  rcases z with _ | d₃
  · exact False.elim (WithBot.not_coe_le_bot d₁ h₁z)
  · exact ⟨d₃, hzS, WithBot.coe_le_coe.mp h₁z, WithBot.coe_le_coe.mp h₂z⟩

/-- If `{d : D | (d : WithBot D) ∈ S}` is nonempty and has least upper bound `u : D`, then
`(u : WithBot D)` is the least upper bound of `S : Set (WithBot D)`. -/
theorem withBot_isLUB_coe {D : Type*} [Preorder D] {S : Set (WithBot D)} {u : D}
    (hne : {d : D | (d : WithBot D) ∈ S}.Nonempty)
    (hu : IsLUB {d : D | (d : WithBot D) ∈ S} u) :
    IsLUB S (u : WithBot D) := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rcases x with _ | d
    · exact bot_le
    · exact WithBot.coe_le_coe.mpr (hu.1 hx)
  · rcases y with _ | b
    · obtain ⟨d, hd⟩ := hne
      exact False.elim (WithBot.not_coe_le_bot d (hy hd))
    · exact WithBot.coe_le_coe.mpr (hu.2 fun d hd ↦ WithBot.coe_le_coe.mp (hy hd))

/-- When `{d : D | (d : WithBot D) ∈ S}` is nonempty, `(u : WithBot D)` is the least upper bound
of `S` if and only if `u` is the least upper bound of `{d : D | (d : WithBot D) ∈ S}`. -/
theorem withBot_isLUB_coe_iff {D : Type*} [Preorder D] {S : Set (WithBot D)}
    (hne : {d : D | (d : WithBot D) ∈ S}.Nonempty) (u : D) :
    IsLUB S (u : WithBot D) ↔ IsLUB {d : D | (d : WithBot D) ∈ S} u := by
  refine ⟨fun hS ↦ ⟨fun d hd ↦ WithBot.coe_le_coe.mp (hS.1 hd), fun b hb ↦ ?_⟩,
    withBot_isLUB_coe hne⟩
  refine WithBot.coe_le_coe.mp (hS.2 fun x hx ↦ ?_)
  rcases x with _ | d
  · exact bot_le
  · exact WithBot.coe_le_coe.mpr (hb hx)

/-- If `S : Set (WithBot D)` is nonempty and contains no coerced element `(d : WithBot D)`, then
`⊥` is the least upper bound of `S`. -/
theorem withBot_isLUB_bot {D : Type*} [Preorder D] {S : Set (WithBot D)}
    (hne : S.Nonempty) (hnone : ¬ ∃ d : D, (d : WithBot D) ∈ S) :
    IsLUB S (⊥ : WithBot D) := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rcases x with _ | d
    · exact le_rfl
    · exact False.elim (hnone ⟨d, hx⟩)
  · obtain ⟨x, hx⟩ := hne
    rcases x with _ | d
    · exact hy hx
    · exact False.elim (hnone ⟨d, hx⟩)

/-- Adjoining a bottom element to a directed-complete partial order yields a directed-complete
partial order. -/
instance instIsDirectedCompleteWithBot {D : Type u} [PartialOrder D] [IsDirectedComplete D] :
    IsDirectedComplete (WithBot D) where
  exists_isLUB S hSne hSdir := by
    by_cases h : ∃ d : D, (d : WithBot D) ∈ S
    · have hne : {d : D | (d : WithBot D) ∈ S}.Nonempty := h
      obtain ⟨u, hu⟩ := IsDirectedComplete.exists_isLUB hne (unbotSet_directedOn hSdir)
      exact ⟨(u : WithBot D), withBot_isLUB_coe hne hu⟩
    · exact ⟨⊥, withBot_isLUB_bot hSne h⟩

/-- The canonical embedding `(↑) : D → WithBot D` of a partial order into its lift is
Scott-continuous. -/
theorem withBot_scottContinuous_coe {D : Type u} [PartialOrder D] :
    ScottContinuous ((↑) : D → WithBot D) := by
  intro S hSne _ u hu
  have heq : {d : D | (d : WithBot D) ∈ ((↑) : D → WithBot D) '' S} = S :=
    Set.ext fun d ↦ by simp
  refine withBot_isLUB_coe ?_ ?_
  · rwa [heq]
  · rwa [heq]

/-- Variant of `Order.withBot_scottContinuous_coe` stated directly for `WithBot.some`. -/
theorem withBot_scottContinuous_some {D : Type u} [PartialOrder D] :
    ScottContinuous (WithBot.some : D → WithBot D) :=
  withBot_scottContinuous_coe

private lemma liftScott_monotone {D : Type u} {E : Type v} [Preorder D] [Preorder E]
    (b : E) (f : ScottContinuousHom D E) (hb : ∀ d : D, b ≤ f d) :
    Monotone (WithBot.recBotCoe b f : WithBot D → E) := by
  intro x y hxy
  rcases x with _ | d₁
  · rcases y with _ | d₂
    · exact le_rfl
    · exact hb d₂
  · rcases y with _ | d₂
    · exact False.elim (WithBot.not_coe_le_bot d₁ hxy)
    · exact f.monotone (WithBot.coe_le_coe.mp hxy)

/-- Any Scott-continuous map `f : ScottContinuousHom D E` bounded below by `b : E` extends via
`WithBot.recBotCoe b f` to a Scott-continuous map `WithBot D → E`. -/
theorem scottContinuous_withBot_recBotCoe {D : Type u} {E : Type v}
    [PartialOrder D] [IsDirectedComplete D] [PartialOrder E]
    (b : E) (f : ScottContinuousHom D E) (hb : ∀ d : D, b ≤ f d) :
    ScottContinuous (WithBot.recBotCoe b f : WithBot D → E) := by
  intro S hSne hSdir x hx
  let g : WithBot D → E := WithBot.recBotCoe b f
  have hg_mono : Monotone g := liftScott_monotone b f hb
  by_cases h : ∃ d : D, (d : WithBot D) ∈ S
  · let T : Set D := {d : D | (d : WithBot D) ∈ S}
    have hTne : T.Nonempty := h
    have hTdir : DirectedOn (· ≤ ·) T := unbotSet_directedOn hSdir
    obtain ⟨u, hu⟩ := IsDirectedComplete.exists_isLUB hTne hTdir
    have hxu : x = (u : WithBot D) := hx.unique (withBot_isLUB_coe hTne hu)
    subst hxu
    have hfu : IsLUB (f '' T) (f u) := f.scottContinuous hTne hTdir hu
    refine ⟨fun y hy ↦ ?_, fun c hc ↦ ?_⟩
    · rcases hy with ⟨z, hzS, rfl⟩
      exact hg_mono ((withBot_isLUB_coe hTne hu).1 hzS)
    · refine hfu.2 ?_
      rintro _ ⟨d, hdT, rfl⟩
      exact hc ⟨(d : WithBot D), hdT, rfl⟩
  · have hxbot : x = ⊥ := hx.unique (withBot_isLUB_bot hSne h)
    subst hxbot
    have himg : g '' S = {b} := by
      refine Set.ext fun y ↦ ⟨?_, ?_⟩
      · rintro ⟨z, hzS, rfl⟩
        rcases z with _ | d
        · rfl
        · exact False.elim (h ⟨d, hzS⟩)
      · rintro rfl
        obtain ⟨z, hzS⟩ := hSne
        rcases z with _ | d
        · exact ⟨⊥, hzS, rfl⟩
        · exact False.elim (h ⟨d, hzS⟩)
    rw [himg]
    exact isLUB_singleton

/-- Universal property of `WithBot D`: any Scott-continuous map `f : ScottContinuousHom D E`
bounded below by `b : E` extends to a Scott-continuous map `WithBot D → E` sending `⊥ ↦ b` and
`↑d ↦ f d`. -/
@[expose]
def withBotLiftScott {D : Type u} {E : Type v} [PartialOrder D] [IsDirectedComplete D]
    [PartialOrder E] (b : E) (f : ScottContinuousHom D E)
    (hb : ∀ d : D, b ≤ f d) :
    ScottContinuousHom (WithBot D) E where
  toFun := WithBot.recBotCoe b f
  scottContinuous' := scottContinuous_withBot_recBotCoe b f hb

/-- Definitional unfolding of `Order.withBotLiftScott`. -/
theorem withBotLiftScott_def {D : Type u} {E : Type v}
    [PartialOrder D] [IsDirectedComplete D] [PartialOrder E]
    (b : E) (f : ScottContinuousHom D E) (hb : ∀ d : D, b ≤ f d) :
    (withBotLiftScott b f hb : WithBot D → E) = WithBot.recBotCoe b f :=
  rfl

/-- Evaluation of `Order.withBotLiftScott` at `⊥`. -/
@[simp, grind =]
theorem withBotLiftScott_bot {D : Type u} {E : Type v}
    [PartialOrder D] [IsDirectedComplete D] [PartialOrder E]
    (b : E) (f : ScottContinuousHom D E) (hb : ∀ d : D, b ≤ f d) :
    withBotLiftScott b f hb ⊥ = b :=
  rfl

/-- Evaluation of `Order.withBotLiftScott` at a coerced element `(d : WithBot D)`. -/
@[simp, grind =]
theorem withBotLiftScott_coe {D : Type u} {E : Type v}
    [PartialOrder D] [IsDirectedComplete D] [PartialOrder E]
    (b : E) (f : ScottContinuousHom D E) (hb : ∀ d : D, b ≤ f d) (d : D) :
    withBotLiftScott b f hb (d : WithBot D) = f d :=
  rfl

/-- Uniqueness of the Scott-continuous extension `Order.withBotLiftScott`. -/
theorem withBotLiftScott_unique {D : Type u} {E : Type v}
    [PartialOrder D] [IsDirectedComplete D] [PartialOrder E]
    (b : E) (f : ScottContinuousHom D E) (hb : ∀ d : D, b ≤ f d)
    (g : ScottContinuousHom (WithBot D) E)
    (hg_bot : g ⊥ = b) (hg_coe : ∀ d : D, g d = f d) :
    g = withBotLiftScott b f hb := by
  refine DFunLike.ext g _ fun x ↦ ?_
  rcases x with _ | d
  · exact hg_bot
  · exact hg_coe d

/-- Precomposing `Order.withBotLiftScott b f hb` with `(↑) : D → WithBot D` recovers `f`. -/
@[simp]
theorem withBotLiftScott_comp_coe {D : Type u} {E : Type v}
    [PartialOrder D] [IsDirectedComplete D] [PartialOrder E]
    (b : E) (f : ScottContinuousHom D E) (hb : ∀ d : D, b ≤ f d) :
    (withBotLiftScott b f hb).comp ⟨(↑), withBot_scottContinuous_coe⟩ = f :=
  DFunLike.ext _ _ fun _ ↦ rfl

end WithBotDcpo

/-! ### 2. Strict Scott-Continuous Maps and `PointedDcpoCat` -/

section StrictScottContinuousHom

/-- A *strict Scott-continuous map* between pointed preorders is a Scott-continuous map that
preserves the bottom element `⊥`. -/
structure StrictScottContinuousHom (P : Type u) (Q : Type v)
    [Preorder P] [Bot P] [Preorder Q] [Bot Q] extends ScottContinuousHom P Q where
  /-- Preservation of the bottom element `⊥`. -/
  map_bot' : toFun ⊥ = ⊥

/-- Underlying `ScottContinuousHom` of a `StrictScottContinuousHom`. -/
add_decl_doc StrictScottContinuousHom.toScottContinuousHom

namespace StrictScottContinuousHom

/-- `FunLike` instance for `StrictScottContinuousHom`. -/
instance instFunLike {P : Type u} {Q : Type v} [Preorder P] [Bot P] [Preorder Q] [Bot Q] :
    FunLike (StrictScottContinuousHom P Q) P Q where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with | mk f _ =>
    cases g with | mk g _ =>
    cases f; cases g
    simp only [mk.injEq, ScottContinuousHom.mk.injEq]
    exact h

/-- Extensionality for `StrictScottContinuousHom`. -/
@[ext]
theorem ext {P : Type u} {Q : Type v} [Preorder P] [Bot P] [Preorder Q] [Bot Q]
    {f g : StrictScottContinuousHom P Q} (h : ∀ x : P, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Coercion of a `StrictScottContinuousHom` built from `mk` to its underlying map. -/
@[simp]
theorem coe_mk {P : Type u} {Q : Type v} [Preorder P] [Bot P] [Preorder Q] [Bot Q]
    (f : ScottContinuousHom P Q) (hf : f ⊥ = ⊥) :
    ((⟨f, hf⟩ : StrictScottContinuousHom P Q) : P → Q) = f :=
  rfl

/-- Scott-continuity of a bundled `StrictScottContinuousHom`. -/
theorem scottContinuous {P : Type u} {Q : Type v} [Preorder P] [Bot P] [Preorder Q] [Bot Q]
    (f : StrictScottContinuousHom P Q) : ScottContinuous f :=
  f.scottContinuous'

/-- Monotonicity of a bundled `StrictScottContinuousHom`. -/
theorem monotone {P : Type u} {Q : Type v} [Preorder P] [Bot P] [Preorder Q] [Bot Q]
    (f : StrictScottContinuousHom P Q) : Monotone f :=
  f.scottContinuous'.monotone

/-- A strict Scott-continuous map sends `⊥` to `⊥`. -/
@[simp, grind =]
theorem map_bot {P : Type u} {Q : Type v} [Preorder P] [Bot P] [Preorder Q] [Bot Q]
    (f : StrictScottContinuousHom P Q) : f ⊥ = ⊥ :=
  f.map_bot'

/-- Identity strict Scott-continuous map. -/
@[expose]
def id (P : Type u) [Preorder P] [Bot P] : StrictScottContinuousHom P P where
  toFun := _root_.id
  scottContinuous' := ScottContinuous.id
  map_bot' := rfl

/-- Definitional unfolding of `StrictScottContinuousHom.id`. -/
theorem id_def (P : Type u) [Preorder P] [Bot P] :
    (id P : P → P) = _root_.id :=
  rfl

/-- Evaluation of the identity strict Scott-continuous map. -/
@[simp, grind =]
theorem id_apply {P : Type u} [Preorder P] [Bot P] (x : P) :
    id P x = x :=
  rfl

/-- Composition of strict Scott-continuous maps. -/
@[expose]
def comp {P : Type u} {Q : Type v} {R : Type w}
    [Preorder P] [Bot P] [Preorder Q] [Bot Q] [Preorder R] [Bot R]
    (g : StrictScottContinuousHom Q R) (f : StrictScottContinuousHom P Q) :
    StrictScottContinuousHom P R where
  toFun := g ∘ f
  scottContinuous' := f.scottContinuous'.comp g.scottContinuous'
  map_bot' := by simp [f.map_bot, g.map_bot]

/-- Definitional unfolding of `StrictScottContinuousHom.comp`. -/
theorem comp_def {P : Type u} {Q : Type v} {R : Type w}
    [Preorder P] [Bot P] [Preorder Q] [Bot Q] [Preorder R] [Bot R]
    (g : StrictScottContinuousHom Q R) (f : StrictScottContinuousHom P Q) :
    (comp g f : P → R) = g ∘ f :=
  rfl

/-- Evaluation of the composition of strict Scott-continuous maps. -/
@[simp, grind =]
theorem comp_apply {P : Type u} {Q : Type v} {R : Type w}
    [Preorder P] [Bot P] [Preorder Q] [Bot Q] [Preorder R] [Bot R]
    (g : StrictScottContinuousHom Q R) (f : StrictScottContinuousHom P Q) (x : P) :
    comp g f x = g (f x) :=
  rfl

/-- Right identity for composition of strict Scott-continuous maps. -/
@[simp, grind =]
theorem comp_id {P : Type u} {Q : Type v} [Preorder P] [Bot P] [Preorder Q] [Bot Q]
    (f : StrictScottContinuousHom P Q) : f.comp (id P) = f :=
  ext fun _ ↦ rfl

/-- Left identity for composition of strict Scott-continuous maps. -/
@[simp, grind =]
theorem id_comp {P : Type u} {Q : Type v} [Preorder P] [Bot P] [Preorder Q] [Bot Q]
    (f : StrictScottContinuousHom P Q) : (id Q).comp f = f :=
  ext fun _ ↦ rfl

/-- Associativity of composition of strict Scott-continuous maps. -/
theorem comp_assoc {P : Type u} {Q : Type v} {R : Type w} {S : Type*}
    [Preorder P] [Bot P] [Preorder Q] [Bot Q] [Preorder R] [Bot R] [Preorder S] [Bot S]
    (h : StrictScottContinuousHom R S) (g : StrictScottContinuousHom Q R)
    (f : StrictScottContinuousHom P Q) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  ext fun _ ↦ rfl

end StrictScottContinuousHom

/-- Pointwise preorder on `StrictScottContinuousHom P Q`. -/
instance instPreorderStrictScottContinuousHom {P : Type u} {Q : Type v}
    [Preorder P] [Bot P] [Preorder Q] [Bot Q] :
    Preorder (StrictScottContinuousHom P Q) :=
  Preorder.lift (DFunLike.coe : StrictScottContinuousHom P Q → P → Q)

/-- Pointwise partial order on `StrictScottContinuousHom P Q`. -/
instance instPartialOrderStrictScottContinuousHom {P : Type u} {Q : Type v}
    [Preorder P] [Bot P] [PartialOrder Q] [Bot Q] :
    PartialOrder (StrictScottContinuousHom P Q) where
  __ := instPreorderStrictScottContinuousHom
  le_antisymm _ _ h₁ h₂ := DFunLike.ext _ _ fun x ↦ le_antisymm (h₁ x) (h₂ x)

/-- Pointwise order characterization on `StrictScottContinuousHom P Q`. -/
theorem strictScottContinuousHom_le_iff {P : Type u} {Q : Type v}
    [Preorder P] [Bot P] [Preorder Q] [Bot Q]
    {f g : StrictScottContinuousHom P Q} :
    f ≤ g ↔ ∀ x : P, f x ≤ g x :=
  Iff.rfl

/-- Constant-bottom `OrderBot` structure on `StrictScottContinuousHom P Q`. -/
instance instOrderBotStrictScottContinuousHom {P : Type u} {Q : Type v}
    [Preorder P] [Bot P] [Preorder Q] [OrderBot Q] :
    OrderBot (StrictScottContinuousHom P Q) where
  bot :=
    { toFun := fun _ ↦ (⊥ : Q)
      scottContinuous' := ScottContinuous.const (⊥ : Q)
      map_bot' := rfl }
  bot_le _ _ := bot_le

/-- Definitional unfolding of `(⊥ : StrictScottContinuousHom P Q)`. -/
theorem strictScottContinuousHom_bot_def {P : Type u} {Q : Type v}
    [Preorder P] [Bot P] [Preorder Q] [OrderBot Q] :
    ((⊥ : StrictScottContinuousHom P Q) : P → Q) = fun _ ↦ (⊥ : Q) :=
  rfl

/-- Evaluation of the bottom map `(⊥ : StrictScottContinuousHom P Q)`. -/
@[simp, grind =]
theorem strictScottContinuousHom_bot_apply {P : Type u} {Q : Type v}
    [Preorder P] [Bot P] [Preorder Q] [OrderBot Q] (x : P) :
    (⊥ : StrictScottContinuousHom P Q) x = (⊥ : Q) :=
  rfl

private lemma exists_strictScottContinuous_pointwise_lub {P : Type u} {Q : Type v}
    [Preorder P] [Bot P] [PartialOrder Q] [OrderBot Q] [IsDirectedComplete Q]
    {S : Set (StrictScottContinuousHom P Q)} (hne : S.Nonempty)
    (hdir : DirectedOn (· ≤ ·) S) :
    ∃ u : StrictScottContinuousHom P Q,
      ∀ x : P, IsLUB ((fun f : StrictScottContinuousHom P Q ↦ f x) '' S) (u x) := by
  let ufun : P → Q := fun x ↦
    directedSup ((fun f : StrictScottContinuousHom P Q ↦ f x) '' S)
      (hne.image _) (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h x))
  have hu : ∀ x : P, IsLUB ((fun f : StrictScottContinuousHom P Q ↦ f x) '' S) (ufun x) :=
    fun x ↦ isLUB_directedSup _ _
  have hu_sc : ScottContinuous ufun := by
    intro E hEne hEdir d hEd
    refine ⟨?_, ?_⟩
    · rintro _ ⟨e, he, rfl⟩
      exact (hu e).2 (by
        rintro _ ⟨f, hf, rfl⟩
        exact (f.monotone (hEd.1 he)).trans ((hu d).1 ⟨f, hf, rfl⟩))
    · intro b hb
      refine (hu d).2 ?_
      rintro _ ⟨f, hf, rfl⟩
      refine (f.scottContinuous hEne hEdir hEd).2 ?_
      rintro _ ⟨e, he, rfl⟩
      exact ((hu e).1 ⟨f, hf, rfl⟩).trans (hb ⟨e, he, rfl⟩)
  have hu_bot : ufun ⊥ = ⊥ := by
    have hbot_lub : IsLUB ((fun f : StrictScottContinuousHom P Q ↦ f ⊥) '' S) (⊥ : Q) := by
      refine ⟨?_, fun b hb ↦ ?_⟩
      · rintro _ ⟨f, _, rfl⟩
        exact f.map_bot.le
      · obtain ⟨f₀, hf₀⟩ := hne
        exact f₀.map_bot ▸ hb ⟨f₀, hf₀, rfl⟩
    exact (hu ⊥).unique hbot_lub
  exact ⟨⟨⟨ufun, hu_sc⟩, hu_bot⟩, hu⟩

/-- Pointwise directed completeness of `StrictScottContinuousHom P Q` when `Q` is a pointed dcpo. -/
instance instIsDirectedCompleteStrictScottContinuousHom {P : Type u} {Q : Type v}
    [Preorder P] [Bot P] [PartialOrder Q] [OrderBot Q] [IsDirectedComplete Q] :
    IsDirectedComplete (StrictScottContinuousHom P Q) where
  exists_isLUB _ hne hdir := by
    obtain ⟨u, hu⟩ := exists_strictScottContinuous_pointwise_lub hne hdir
    exact ⟨u, ⟨fun f hf x ↦ (hu x).1 ⟨f, hf, rfl⟩,
      fun b hb x ↦ (hu x).2 (by rintro _ ⟨f, hf, rfl⟩; exact hb hf x)⟩⟩

end StrictScottContinuousHom

section PointedDcpoCategory

/-- The category $\mathbf{DCPO}_{\perp!}$ of pointed directed-complete partial orders and strict
Scott-continuous maps. -/
structure PointedDcpoCat : Type (u + 1) where
  /-- Bundle a type carrying `[PartialOrder]`, `[OrderBot]`, and `[IsDirectedComplete]` as an
  object of `Order.PointedDcpoCat`. -/
  of ::
  /-- The underlying pointed directed-complete partial order. -/
  carrier : Type u
  [isPartialOrder : PartialOrder carrier]
  [isOrderBot : OrderBot carrier]
  [isDirectedComplete : IsDirectedComplete carrier]

attribute [instance] PointedDcpoCat.isPartialOrder PointedDcpoCat.isOrderBot
  PointedDcpoCat.isDirectedComplete

namespace PointedDcpoCat

/-- Coercion of an object in `Order.PointedDcpoCat` to its underlying carrier type. -/
instance instCoeSort : CoeSort PointedDcpoCat.{u} (Type u) :=
  ⟨PointedDcpoCat.carrier⟩

/-- Coercion of `PointedDcpoCat.of P` equals `P`. -/
@[simp]
theorem coe_of (P : Type u) [PartialOrder P] [OrderBot P] [IsDirectedComplete P] :
    ((of P : PointedDcpoCat.{u}) : Type u) = P :=
  rfl

/-- Canonical `Inhabited` instance for `Order.PointedDcpoCat` via `WithBot PUnit`. -/
instance instInhabited : Inhabited PointedDcpoCat.{u} :=
  ⟨of (WithBot PUnit.{u + 1})⟩

/-- Morphisms in `Order.PointedDcpoCat` are strict Scott-continuous maps. -/
@[ext]
structure Hom (P Q : PointedDcpoCat.{u}) where
  /-- The underlying `StrictScottContinuousHom`. -/
  hom' : StrictScottContinuousHom P Q

/-- Category instance on `Order.PointedDcpoCat`. -/
instance instCategory : Category PointedDcpoCat.{u} where
  Hom P Q := Hom P Q
  id _ := ⟨StrictScottContinuousHom.id _⟩
  comp f g := ⟨StrictScottContinuousHom.comp g.hom' f.hom'⟩

/-- Concrete category instance on `Order.PointedDcpoCat`. -/
instance instConcreteCategory :
    ConcreteCategory PointedDcpoCat.{u} (StrictScottContinuousHom · ·) where
  hom := Hom.hom'
  ofHom := Hom.mk

/-- Recover the underlying `StrictScottContinuousHom` of a morphism in `Order.PointedDcpoCat`. -/
abbrev Hom.hom {P Q : PointedDcpoCat.{u}} (f : P ⟶ Q) : StrictScottContinuousHom P Q :=
  ConcreteCategory.hom (C := PointedDcpoCat.{u}) f

/-- Bundle a `StrictScottContinuousHom` as a morphism in `Order.PointedDcpoCat`. -/
abbrev ofHom {P Q : Type u} [PartialOrder P] [OrderBot P] [IsDirectedComplete P]
    [PartialOrder Q] [OrderBot Q] [IsDirectedComplete Q]
    (f : StrictScottContinuousHom P Q) : of P ⟶ of Q :=
  ConcreteCategory.ofHom (C := PointedDcpoCat.{u}) f

/-- Extensionality for morphisms in `Order.PointedDcpoCat`. -/
@[ext]
theorem hom_ext {P Q : PointedDcpoCat.{u}} {f g : P ⟶ Q} (h : ∀ x : P, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ h

/-- The underlying `StrictScottContinuousHom` of `𝟙 P` is `StrictScottContinuousHom.id P`. -/
@[simp]
theorem hom_id (P : PointedDcpoCat.{u}) : (𝟙 P : P ⟶ P).hom = StrictScottContinuousHom.id P :=
  rfl

/-- The underlying `StrictScottContinuousHom` of `f ≫ g` is `StrictScottContinuousHom.comp`. -/
@[simp]
theorem hom_comp {P Q R : PointedDcpoCat.{u}} (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).hom = StrictScottContinuousHom.comp g.hom f.hom :=
  rfl

/-- Evaluation of a bundled morphism `PointedDcpoCat.ofHom f`. -/
@[simp]
theorem ofHom_apply {P Q : Type u} [PartialOrder P] [OrderBot P] [IsDirectedComplete P]
    [PartialOrder Q] [OrderBot Q] [IsDirectedComplete Q]
    (f : StrictScottContinuousHom P Q) (x : P) :
    (ofHom f) x = f x :=
  rfl

/-- Construct an isomorphism in `Order.PointedDcpoCat` from an order isomorphism between
carriers (which automatically preserves `⊥`). -/
@[expose]
def isoMk {P Q : PointedDcpoCat.{u}} (e : P ≃o Q) : P ≅ Q where
  hom := ofHom
    { toFun := e
      scottContinuous' := fun _ _ _ _ hDlub ↦ e.isLUB_image'.mpr hDlub
      map_bot' := e.map_bot }
  inv := ofHom
    { toFun := e.symm
      scottContinuous' := fun _ _ _ _ hDlub ↦ e.symm.isLUB_image'.mpr hDlub
      map_bot' := e.symm.map_bot }
  hom_inv_id := hom_ext fun x ↦ e.symm_apply_apply x
  inv_hom_id := hom_ext fun y ↦ e.apply_symm_apply y

/-- The forward morphism of `PointedDcpoCat.isoMk e`. -/
@[simp]
theorem isoMk_hom {P Q : PointedDcpoCat.{u}} (e : P ≃o Q) :
    (isoMk e).hom = ofHom
      { toFun := e
        scottContinuous' := fun _ _ _ _ hDlub ↦ e.isLUB_image'.mpr hDlub
        map_bot' := e.map_bot } :=
  rfl

/-- The inverse morphism of `PointedDcpoCat.isoMk e`. -/
@[simp]
theorem isoMk_inv {P Q : PointedDcpoCat.{u}} (e : P ≃o Q) :
    (isoMk e).inv = ofHom
      { toFun := e.symm
        scottContinuous' := fun _ _ _ _ hDlub ↦ e.symm.isLUB_image'.mpr hDlub
        map_bot' := e.symm.map_bot } :=
  rfl

end PointedDcpoCat

/-- `Order.PointedDcpoCat` is canonically order-enriched by the pointwise partial order on strict
Scott-continuous maps. -/
instance instOrderEnrichedCategoryPointedDcpoCat :
    OrderEnrichedCategory PointedDcpoCat.{u} where
  homOrder P Q :=
    { le := fun f g ↦ ∀ x : P, f x ≤ g x
      le_refl := fun _ _ ↦ le_rfl
      le_trans := fun _ _ _ h₁ h₂ x ↦ le_trans (h₁ x) (h₂ x)
      le_antisymm := fun _ _ h₁ h₂ ↦
        PointedDcpoCat.hom_ext fun x ↦ le_antisymm (h₁ x) (h₂ x) }
  comp_mono_left := fun g h x ↦ g.hom.monotone (h x)
  comp_mono_right := fun f _ _ h x ↦ h (f x)

/-- Pointwise characterization of the hom-order in `Order.PointedDcpoCat`. -/
@[simp]
theorem pointedDcpoCat_homLE_iff {P Q : PointedDcpoCat.{u}} (f g : P ⟶ Q) :
    HomLE f g ↔ ∀ x : P, f x ≤ g x :=
  Iff.rfl

end PointedDcpoCategory

/-! ### 3. The Lift Monad on `DcpoCat` and Kleisli Equivalence -/

section LiftMonad

/-- Kleisli extension of a Scott-continuous map `f : ScottContinuousHom D (WithBot E)` to a
strict Scott-continuous map `WithBot D → WithBot E`. -/
@[expose]
def liftExtend {D E : Type u} [PartialOrder D] [IsDirectedComplete D]
    [PartialOrder E]
    (f : ScottContinuousHom D (WithBot E)) :
    ScottContinuousHom (WithBot D) (WithBot E) :=
  withBotLiftScott ⊥ f (fun _ ↦ bot_le)

/-- Definitional unfolding of `Order.liftExtend`. -/
theorem liftExtend_def {D E : Type u} [PartialOrder D] [IsDirectedComplete D]
    [PartialOrder E]
    (f : ScottContinuousHom D (WithBot E)) :
    liftExtend f = withBotLiftScott ⊥ f (fun _ ↦ bot_le) :=
  rfl

/-- Evaluation of `Order.liftExtend f` at `⊥`. -/
@[simp, grind =]
theorem liftExtend_bot {D E : Type u} [PartialOrder D] [IsDirectedComplete D]
    [PartialOrder E]
    (f : ScottContinuousHom D (WithBot E)) :
    liftExtend f ⊥ = ⊥ :=
  rfl

/-- Evaluation of `Order.liftExtend f` at a coerced element `(d : WithBot D)`. -/
@[simp, grind =]
theorem liftExtend_coe {D E : Type u} [PartialOrder D] [IsDirectedComplete D]
    [PartialOrder E]
    (f : ScottContinuousHom D (WithBot E)) (d : D) :
    liftExtend f (d : WithBot D) = f d :=
  rfl

/-- Kleisli extension of the unit `(↑) : D → WithBot D` is the identity on `WithBot D`. -/
@[simp]
theorem liftExtend_id (D : Type u) [PartialOrder D] [IsDirectedComplete D] :
    liftExtend (⟨(↑), withBot_scottContinuous_coe⟩ : ScottContinuousHom D (WithBot D)) =
      ScottContinuousHom.id (WithBot D) := by
  refine DFunLike.ext _ _ fun x ↦ ?_
  rcases x with _ | d <;> rfl

/-- Precomposing `Order.liftExtend f` with `(↑) : D → WithBot D` recovers `f`. -/
@[simp]
theorem liftExtend_comp_coe {D E : Type u} [PartialOrder D] [IsDirectedComplete D]
    [PartialOrder E]
    (f : ScottContinuousHom D (WithBot E)) :
    (liftExtend f).comp ⟨(↑), withBot_scottContinuous_coe⟩ = f :=
  DFunLike.ext _ _ fun _ ↦ rfl

/-- Associativity law for Kleisli extension `Order.liftExtend`. -/
theorem liftExtend_comp {D E F : Type u} [PartialOrder D] [IsDirectedComplete D]
    [PartialOrder E] [IsDirectedComplete E] [PartialOrder F]
    (g : ScottContinuousHom E (WithBot F)) (f : ScottContinuousHom D (WithBot E)) :
    liftExtend ((liftExtend g).comp f) = (liftExtend g).comp (liftExtend f) := by
  refine DFunLike.ext _ _ fun x ↦ ?_
  rcases x with _ | d <;> rfl

/-- The lift endofunctor `(-)_⊥ : DcpoCat.{u} ⥤ DcpoCat.{u}` sending `D` to
`DcpoCat.of (WithBot D)`. -/
@[expose]
def liftFunctor : DcpoCat.{u} ⥤ DcpoCat.{u} where
  obj D := DcpoCat.of (WithBot D)
  map {D E} f :=
    DcpoCat.ofHom
      (liftExtend
        (ScottContinuousHom.comp ⟨(↑), withBot_scottContinuous_coe⟩ f.hom))
  map_id D := DcpoCat.hom_ext fun x ↦ by rcases x with _ | d <;> rfl
  map_comp f g := DcpoCat.hom_ext fun x ↦ by rcases x with _ | d <;> rfl

/-- Definitional action of `Order.liftFunctor` on objects. -/
theorem liftFunctor_def :
    liftFunctor.{u}.obj = fun D : DcpoCat.{u} ↦ DcpoCat.of (WithBot D) :=
  rfl

/-- Object image of `D` under `Order.liftFunctor`. -/
theorem liftFunctor_obj (D : DcpoCat.{u}) :
    liftFunctor.obj D = DcpoCat.of (WithBot D) :=
  rfl

/-- `Order.liftFunctor.map f` preserves `⊥`. -/
@[simp]
theorem liftFunctor_map_bot {D E : DcpoCat.{u}} (f : D ⟶ E) :
    (liftFunctor.map f) (⊥ : WithBot D) = (⊥ : WithBot E) :=
  rfl

/-- Action of `Order.liftFunctor.map f` on a coerced element `(d : WithBot D)`. -/
@[simp]
theorem liftFunctor_map_coe {D E : DcpoCat.{u}} (f : D ⟶ E) (d : D) :
    (liftFunctor.map f) (d : WithBot D) = (f d : WithBot E) :=
  rfl

/-- The lift monad $\mathcal{T} = (-)_{\perp}$ on `Order.DcpoCat.{u}`. -/
@[expose]
def liftMonad : CategoryTheory.Monad DcpoCat.{u} where
  toFunctor := liftFunctor
  η :=
    { app := fun D ↦ DcpoCat.ofHom ⟨(↑), withBot_scottContinuous_coe⟩
      naturality := fun _ _ _ ↦ DcpoCat.hom_ext fun _ ↦ rfl }
  μ :=
    { app := fun D ↦ DcpoCat.ofHom (liftExtend (ScottContinuousHom.id (WithBot D)))
      naturality := fun _ _ _ ↦ DcpoCat.hom_ext fun x ↦ by rcases x with _ | (_ | d) <;> rfl }
  assoc D := DcpoCat.hom_ext fun x ↦ by rcases x with _ | (_ | (_ | d)) <;> rfl
  left_unit D := DcpoCat.hom_ext fun x ↦ by rcases x with _ | d <;> rfl
  right_unit D := DcpoCat.hom_ext fun x ↦ by rcases x with _ | d <;> rfl

/-- Definitional equality of the underlying functor of `Order.liftMonad`. -/
theorem liftMonad_def :
    liftMonad.{u}.toFunctor = liftFunctor.{u} :=
  rfl

/-- The underlying functor of `Order.liftMonad` is `Order.liftFunctor`. -/
theorem liftMonad_toFunctor :
    liftMonad.{u}.toFunctor = liftFunctor.{u} :=
  rfl

/-- Evaluation of the unit component `liftMonad.η.app D`. -/
theorem liftMonad_η_app_apply (D : DcpoCat.{u}) (d : D) :
    (liftMonad.η.app D) d = (d : WithBot D) :=
  rfl

/-- Evaluation of the multiplication component `liftMonad.μ.app D` at `⊥`. -/
theorem liftMonad_μ_app_bot (D : DcpoCat.{u}) :
    (liftMonad.μ.app D) (⊥ : WithBot (WithBot D)) = (⊥ : WithBot D) :=
  rfl

/-- Evaluation of `liftMonad.μ.app D` at `((⊥ : WithBot D) : WithBot (WithBot D))`. -/
theorem liftMonad_μ_app_coe_bot (D : DcpoCat.{u}) :
    (liftMonad.μ.app D) ((⊥ : WithBot D) : WithBot (WithBot D)) = (⊥ : WithBot D) :=
  rfl

/-- Evaluation of `liftMonad.μ.app D` at `((d : WithBot D) : WithBot (WithBot D))`. -/
theorem liftMonad_μ_app_coe_coe (D : DcpoCat.{u}) (d : D) :
    (liftMonad.μ.app D) ((d : WithBot D) : WithBot (WithBot D)) = (d : WithBot D) :=
  rfl

/-- Monad associativity law for `Order.liftMonad`. -/
theorem liftMonad_assoc (D : DcpoCat.{u}) :
    liftFunctor.map (liftMonad.μ.app D) ≫ liftMonad.μ.app D =
      liftMonad.μ.app (liftFunctor.obj D) ≫ liftMonad.μ.app D :=
  liftMonad.assoc D

/-- Left unit law for `Order.liftMonad`. -/
theorem liftMonad_left_unit (D : DcpoCat.{u}) :
    liftMonad.η.app (liftFunctor.obj D) ≫ liftMonad.μ.app D = 𝟙 (liftFunctor.obj D) :=
  liftMonad.left_unit D

/-- Right unit law for `Order.liftMonad`. -/
theorem liftMonad_right_unit (D : DcpoCat.{u}) :
    liftFunctor.map (liftMonad.η.app D) ≫ liftMonad.μ.app D = 𝟙 (liftFunctor.obj D) :=
  liftMonad.right_unit D

private lemma lub_image_val_ne_bot {P : Type u} [PartialOrder P] [OrderBot P]
    [IsDirectedComplete P] {S : Set {x : P // x ≠ ⊥}} (hSne : S.Nonempty)
    (hSdir : DirectedOn (· ≤ ·) S) :
    ∃ u : {x : P // x ≠ ⊥}, IsLUB (Subtype.val '' S) u.1 ∧ IsLUB S u := by
  obtain ⟨v, hv⟩ := IsDirectedComplete.exists_isLUB (hSne.image Subtype.val)
    (directedOn_image.mpr hSdir)
  have hv_ne : v ≠ ⊥ := by
    intro hbot
    obtain ⟨⟨d, hd_ne⟩, hdS⟩ := hSne
    have hd_le : d ≤ v := hv.1 ⟨⟨d, hd_ne⟩, hdS, rfl⟩
    rw [hbot] at hd_le
    exact hd_ne (le_bot_iff.mp hd_le)
  refine ⟨⟨v, hv_ne⟩, hv, ⟨fun y hy ↦ hv.1 ⟨y, hy, rfl⟩, fun b hb ↦ hv.2 ?_⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hb hy

/-- Every nonempty directed subset of `{x : P // x ≠ ⊥}` in a pointed dcpo `P` admits a least
upper bound in `{x : P // x ≠ ⊥}`. -/
instance instIsDirectedCompleteSubtypeNeBot {P : Type u} [PartialOrder P] [OrderBot P]
    [IsDirectedComplete P] :
    IsDirectedComplete {x : P // x ≠ ⊥} where
  exists_isLUB _ hSne hSdir :=
    let ⟨u, _, hu⟩ := lub_image_val_ne_bot hSne hSdir
    ⟨u, hu⟩

/-- The subtype embedding `{x : P // x ≠ ⊥} → P` of non-bottom elements in a pointed dcpo
is Scott-continuous. -/
theorem scottContinuous_subtypeVal_neBot {P : Type u} [PartialOrder P] [OrderBot P]
    [IsDirectedComplete P] :
    ScottContinuous (Subtype.val : {x : P // x ≠ ⊥} → P) := by
  intro S hSne hSdir u hu
  obtain ⟨v, hv_val, hv⟩ := lub_image_val_ne_bot hSne hSdir
  have huv : u = v := hu.unique hv
  subst huv
  exact hv_val

/-- Canonical order isomorphism `WithBot {x : P // x ≠ ⊥} ≃o P` for any pointed partial
order `P`. -/
@[expose]
noncomputable def withBotNonBotOrderIso (P : Type u) [PartialOrder P] [OrderBot P] :
    WithBot {x : P // x ≠ ⊥} ≃o P where
  toFun := WithBot.recBotCoe ⊥ Subtype.val
  invFun p := by
    classical
    exact if hp : p = ⊥ then ⊥ else ↑(⟨p, hp⟩ : {x : P // x ≠ ⊥})
  left_inv x := by
    classical
    induction x using WithBot.recBotCoe with
    | bot => simp
    | coe x =>
      change (if hp : (x : {y : P // y ≠ ⊥}).1 = ⊥ then
        (⊥ : WithBot {y : P // y ≠ ⊥}) else ↑(⟨x.1, hp⟩ : {y : P // y ≠ ⊥})) = x
      split_ifs with h
      · exact False.elim (x.2 h)
      · rfl
  right_inv p := by
    classical
    by_cases hp : p = ⊥
    · subst hp
      simp
    · change WithBot.recBotCoe ⊥ Subtype.val
        (if h : p = ⊥ then (⊥ : WithBot {y : P // y ≠ ⊥}) else
          ↑(⟨p, h⟩ : {y : P // y ≠ ⊥})) = p
      split_ifs
      rfl
  map_rel_iff' {x y} := by
    induction x using WithBot.recBotCoe with
    | bot =>
      induction y using WithBot.recBotCoe with
      | bot => simp
      | coe b => simp
    | coe a =>
      induction y using WithBot.recBotCoe with
      | bot =>
        dsimp
        exact ⟨fun h ↦ False.elim (a.2 (le_bot_iff.mp h)),
          fun h ↦ False.elim (WithBot.not_coe_le_bot a h)⟩
      | coe b => simp

/-- Definitional unfolding of `Order.withBotNonBotOrderIso`. -/
theorem withBotNonBotOrderIso_def (P : Type u) [PartialOrder P] [OrderBot P] :
    (withBotNonBotOrderIso P : WithBot {x : P // x ≠ ⊥} → P) = WithBot.recBotCoe ⊥ Subtype.val :=
  rfl

/-- Evaluation of `Order.withBotNonBotOrderIso P` at `⊥`. -/
@[simp]
theorem withBotNonBotOrderIso_bot (P : Type u) [PartialOrder P] [OrderBot P] :
    withBotNonBotOrderIso P ⊥ = ⊥ :=
  rfl

/-- Evaluation of `Order.withBotNonBotOrderIso P` at a coerced non-bottom element. -/
@[simp]
theorem withBotNonBotOrderIso_coe {P : Type u} [PartialOrder P] [OrderBot P]
    (x : {x : P // x ≠ ⊥}) :
    withBotNonBotOrderIso P (x : WithBot {x : P // x ≠ ⊥}) = x.1 :=
  rfl

/-- The inverse of `Order.withBotNonBotOrderIso P` maps `⊥` to `⊥`. -/
theorem withBotNonBotOrderIso_symm_bot (P : Type u) [PartialOrder P] [OrderBot P] :
    (withBotNonBotOrderIso P).symm ⊥ = ⊥ := by
  classical
  change (if h : (⊥ : P) = ⊥ then (⊥ : WithBot {x : P // x ≠ ⊥}) else
    ↑(⟨⊥, h⟩ : {x : P // x ≠ ⊥})) = ⊥
  split_ifs with h
  · rfl
  · exact False.elim (h rfl)

/-- The inverse of `Order.withBotNonBotOrderIso P` maps a non-bottom element `p` to
`↑⟨p, hp⟩`. -/
theorem withBotNonBotOrderIso_symm_of_ne_bot {P : Type u} [PartialOrder P] [OrderBot P]
    {p : P} (hp : p ≠ ⊥) :
    (withBotNonBotOrderIso P).symm p = (⟨p, hp⟩ : {x : P // x ≠ ⊥}) := by
  classical
  change (if h : p = ⊥ then (⊥ : WithBot {x : P // x ≠ ⊥}) else
    ↑(⟨p, h⟩ : {x : P // x ≠ ⊥})) = (⟨p, hp⟩ : {x : P // x ≠ ⊥})
  split_ifs with h
  · exact False.elim (hp h)
  · rfl

/-- Comparison functor from the Kleisli category of `Order.liftMonad` to `Order.PointedDcpoCat`,
sending `D` to `PointedDcpoCat.of (WithBot D.of)`. -/
@[expose]
noncomputable def kleisliToPointedDcpo :
    CategoryTheory.Kleisli liftMonad ⥤ PointedDcpoCat.{u} where
  obj D := PointedDcpoCat.of (WithBot D.of)
  map f :=
    PointedDcpoCat.ofHom
      { toScottContinuousHom := liftExtend f.of.hom
        map_bot' := liftExtend_bot f.of.hom }
  map_id D := PointedDcpoCat.hom_ext fun x ↦ by
    induction x using WithBot.recBotCoe with
    | bot => rfl
    | coe d => rfl
  map_comp {D E H} f g := PointedDcpoCat.hom_ext fun x ↦ by
    induction x using WithBot.recBotCoe with
    | bot => rfl
    | coe d =>
      rcases hfd : (f.of d : WithBot E.of) with _ | e <;>
        change (liftMonad.μ.app H.of) ((liftMonad.map g.of) (f.of d)) =
          liftExtend g.of.hom (f.of d)
      · rw [show f.of d = (⊥ : WithBot E.of) from hfd]
        rfl
      · rw [show f.of d = (e : WithBot E.of) from hfd]
        rfl

/-- Definitional action of `Order.kleisliToPointedDcpo` on objects. -/
theorem kleisliToPointedDcpo_def :
    kleisliToPointedDcpo.{u}.obj =
      fun D : CategoryTheory.Kleisli liftMonad.{u} ↦ PointedDcpoCat.of (WithBot D.of) :=
  rfl

/-- Object image of `D` under `Order.kleisliToPointedDcpo`. -/
theorem kleisliToPointedDcpo_obj (D : CategoryTheory.Kleisli liftMonad) :
    kleisliToPointedDcpo.obj D = PointedDcpoCat.of (WithBot D.of) :=
  rfl

/-- `Order.kleisliToPointedDcpo.map f` maps `⊥` to `⊥`. -/
@[simp]
theorem kleisliToPointedDcpo_map_bot {D E : CategoryTheory.Kleisli liftMonad} (f : D ⟶ E) :
    (kleisliToPointedDcpo.map f) ⊥ = ⊥ :=
  rfl

/-- Action of `Order.kleisliToPointedDcpo.map f` on `(d : WithBot D.of)`. -/
@[simp]
theorem kleisliToPointedDcpo_map_coe {D E : CategoryTheory.Kleisli liftMonad} (f : D ⟶ E)
    (d : D.of) :
    (kleisliToPointedDcpo.map f) (d : WithBot D.of) = f.of d :=
  rfl

private lemma pointedDcpoToKleisli_scottContinuous {P Q : PointedDcpoCat.{u}} (f : P ⟶ Q) :
    ScottContinuous (fun x : {x : P // x ≠ ⊥} ↦ (withBotNonBotOrderIso Q).symm (f x.1)) :=
  (scottContinuous_subtypeVal_neBot.comp f.hom.scottContinuous).comp
    (fun _ _ _ _ hDlub ↦ (withBotNonBotOrderIso Q).symm.isLUB_image'.mpr hDlub)

/-- Inverse functor from `Order.PointedDcpoCat` to the Kleisli category of `Order.liftMonad`,
sending a pointed dcpo `P` to its sub-dcpo of non-bottom elements. -/
@[expose]
noncomputable def pointedDcpoToKleisli : PointedDcpoCat.{u} ⥤ CategoryTheory.Kleisli liftMonad where
  obj P := Kleisli.mk liftMonad (DcpoCat.of {x : P // x ≠ ⊥})
  map {P Q} f :=
    Kleisli.Hom.mk
      (DcpoCat.ofHom
        { toFun := fun x ↦ (withBotNonBotOrderIso Q).symm (f x.1)
          scottContinuous' := by exact pointedDcpoToKleisli_scottContinuous f })
  map_id P := by
    refine Kleisli.hom_ext (DcpoCat.hom_ext fun x ↦ ?_)
    change (withBotNonBotOrderIso P).symm x.1 = (x : WithBot {y : P // y ≠ ⊥})
    exact withBotNonBotOrderIso_symm_of_ne_bot x.2
  map_comp {P Q R} f g := by
    refine Kleisli.hom_ext (DcpoCat.hom_ext fun x ↦ ?_)
    let g' : DcpoCat.of {y : Q // y ≠ ⊥} ⟶ liftMonad.obj (DcpoCat.of {z : R // z ≠ ⊥}) :=
      DcpoCat.ofHom
        { toFun := fun y ↦ (withBotNonBotOrderIso R).symm (g y.1)
          scottContinuous' := pointedDcpoToKleisli_scottContinuous g }
    change (withBotNonBotOrderIso R).symm (g (f x.1)) =
      (liftMonad.μ.app (DcpoCat.of {z : R // z ≠ ⊥}))
        ((liftMonad.map g') ((withBotNonBotOrderIso Q).symm (f x.1)))
    by_cases hfx : f x.1 = ⊥
    · rw [hfx, g.hom.map_bot, withBotNonBotOrderIso_symm_bot, withBotNonBotOrderIso_symm_bot]
      rfl
    · rw [withBotNonBotOrderIso_symm_of_ne_bot hfx]
      rfl

/-- Definitional action of `Order.pointedDcpoToKleisli` on objects. -/
theorem pointedDcpoToKleisli_def :
    pointedDcpoToKleisli.{u}.obj =
      fun P : PointedDcpoCat.{u} ↦ Kleisli.mk liftMonad (DcpoCat.of {x : P // x ≠ ⊥}) :=
  rfl

/-- Object image of `P` under `Order.pointedDcpoToKleisli`. -/
@[simp]
theorem pointedDcpoToKleisli_obj (P : PointedDcpoCat.{u}) :
    pointedDcpoToKleisli.obj P = Kleisli.mk liftMonad (DcpoCat.of {x : P // x ≠ ⊥}) :=
  rfl

/-- Underlying map evaluation of `Order.pointedDcpoToKleisli.map f`. -/
theorem pointedDcpoToKleisli_map_of_apply {P Q : PointedDcpoCat.{u}} (f : P ⟶ Q)
    (x : {x : P // x ≠ ⊥}) :
    (pointedDcpoToKleisli.map f).of x = (withBotNonBotOrderIso Q).symm (f x.1) :=
  rfl

/-- Canonical order isomorphism `{y : WithBot D // y ≠ ⊥} ≃o D` for any partial order `D`. -/
@[expose]
def withBotSubtypeNeOrderIso (D : Type u) [PartialOrder D] :
    {y : WithBot D // y ≠ ⊥} ≃o D where
  toEquiv := Equiv.withBotSubtypeNe (α := D)
  map_rel_iff' {x y} := by
    rcases x with ⟨_ | a, ha⟩
    · exact False.elim (ha rfl)
    · rcases y with ⟨_ | b, hb⟩
      · exact False.elim (hb rfl)
      · exact (WithBot.coe_le_coe (α := D)).symm

/-- Definitional unfolding of `Order.withBotSubtypeNeOrderIso`. -/
theorem withBotSubtypeNeOrderIso_def (D : Type u) [PartialOrder D] :
    (withBotSubtypeNeOrderIso D : {y : WithBot D // y ≠ ⊥} → D) = Equiv.withBotSubtypeNe :=
  rfl

/-- Evaluation of `Order.withBotSubtypeNeOrderIso D` at `↑d`. -/
@[simp]
theorem withBotSubtypeNeOrderIso_coe {D : Type u} [PartialOrder D] (d : D) :
    withBotSubtypeNeOrderIso D ⟨(d : WithBot D), WithBot.coe_ne_bot⟩ = d :=
  rfl

/-- Evaluation of `(Order.withBotSubtypeNeOrderIso D).symm` at `d`. -/
@[simp]
theorem withBotSubtypeNeOrderIso_symm_apply {D : Type u} [PartialOrder D] (d : D) :
    (withBotSubtypeNeOrderIso D).symm d = ⟨(d : WithBot D), WithBot.coe_ne_bot⟩ :=
  rfl

/-- Unit natural isomorphism of the Kleisli equivalence `Order.kleisliLiftEquiv`. -/
@[expose]
noncomputable def kleisliLiftUnitIso :
    𝟭 (CategoryTheory.Kleisli liftMonad) ≅ kleisliToPointedDcpo ⋙ pointedDcpoToKleisli :=
  NatIso.ofComponents
    (fun D ↦
      (Kleisli.Adjunction.toKleisli liftMonad).mapIso
        (DcpoCat.isoMk (P := DcpoCat.of {y : WithBot D.of // y ≠ ⊥}) (Q := D.of)
          (withBotSubtypeNeOrderIso D.of)).symm)
    (fun {D E} f ↦ by
      refine Kleisli.hom_ext (DcpoCat.hom_ext fun d ↦ ?_)
      let uE := ((Kleisli.Adjunction.toKleisli liftMonad).mapIso
        (DcpoCat.isoMk (P := DcpoCat.of {y : WithBot E.of // y ≠ ⊥}) (Q := E.of)
          (withBotSubtypeNeOrderIso E.of)).symm).hom
      rcases hfd : (f.of d : WithBot E.of) with _ | e <;>
        change (liftMonad.μ.app (DcpoCat.of {y : WithBot E.of // y ≠ ⊥}))
            ((liftMonad.map uE.of) (f.of d)) =
          (withBotNonBotOrderIso (WithBot E.of)).symm (f.of d)
      · rw [show f.of d = (⊥ : WithBot E.of) from hfd, withBotNonBotOrderIso_symm_bot]
        rfl
      · rw [show f.of d = (e : WithBot E.of) from hfd,
          withBotNonBotOrderIso_symm_of_ne_bot WithBot.coe_ne_bot]
        rfl)

/-- Definitional formula for the components of `Order.kleisliLiftUnitIso`. -/
theorem kleisliLiftUnitIso_def (D : CategoryTheory.Kleisli liftMonad) :
    kleisliLiftUnitIso.hom.app D =
      ((Kleisli.Adjunction.toKleisli liftMonad).mapIso
        (DcpoCat.isoMk (P := DcpoCat.of {y : WithBot D.of // y ≠ ⊥}) (Q := D.of)
          (withBotSubtypeNeOrderIso D.of)).symm).hom :=
  rfl

/-- Counit natural isomorphism of the Kleisli equivalence `Order.kleisliLiftEquiv`. -/
@[expose]
noncomputable def kleisliLiftCounitIso :
    pointedDcpoToKleisli ⋙ kleisliToPointedDcpo ≅ 𝟭 PointedDcpoCat.{u} :=
  NatIso.ofComponents
    (fun P ↦ PointedDcpoCat.isoMk (withBotNonBotOrderIso P))
    (fun {P Q} f ↦ PointedDcpoCat.hom_ext fun z ↦ by
      dsimp only [Functor.comp_obj, Functor.id_obj, kleisliToPointedDcpo_obj,
        pointedDcpoToKleisli_obj, PointedDcpoCat.coe_of, Kleisli.mk_of, DcpoCat.coe_of] at z ⊢
      induction z using WithBot.recBotCoe with
      | bot =>
        have hbot_map :
            ((pointedDcpoToKleisli ⋙ kleisliToPointedDcpo).map f)
              (⊥ : WithBot {y : P // y ≠ ⊥}) =
              (⊥ : WithBot {y : Q // y ≠ ⊥}) :=
          rfl
        change (withBotNonBotOrderIso Q)
          (((pointedDcpoToKleisli ⋙ kleisliToPointedDcpo).map f)
            (⊥ : WithBot {y : P // y ≠ ⊥})) =
          f ((withBotNonBotOrderIso P) (⊥ : WithBot {y : P // y ≠ ⊥}))
        rw [hbot_map, withBotNonBotOrderIso_bot, withBotNonBotOrderIso_bot, f.hom.map_bot]
      | coe x =>
        have hcoe_map :
            ((pointedDcpoToKleisli ⋙ kleisliToPointedDcpo).map f)
              (x : WithBot {y : P // y ≠ ⊥}) =
              (withBotNonBotOrderIso Q).symm (f x.1) :=
          rfl
        change (withBotNonBotOrderIso Q)
          (((pointedDcpoToKleisli ⋙ kleisliToPointedDcpo).map f)
            (x : WithBot {y : P // y ≠ ⊥})) =
          f ((withBotNonBotOrderIso P) (x : WithBot {y : P // y ≠ ⊥}))
        rw [hcoe_map, withBotNonBotOrderIso_coe]
        exact (withBotNonBotOrderIso Q).apply_symm_apply (f x.1))

/-- Definitional formula for the components of `Order.kleisliLiftCounitIso`. -/
theorem kleisliLiftCounitIso_def (P : PointedDcpoCat.{u}) :
    kleisliLiftCounitIso.hom.app P = (PointedDcpoCat.isoMk (withBotNonBotOrderIso P)).hom :=
  rfl

/-- Equivalence of categories $\mathbf{DCPO}_{\mathcal{T}} \simeq \mathbf{DCPO}_{\perp!}$ between
the Kleisli category of the lift monad and the category of pointed dcpos and strict
Scott-continuous maps. -/
@[expose]
noncomputable def kleisliLiftEquiv :
    CategoryTheory.Kleisli liftMonad ≌ PointedDcpoCat.{u} where
  functor := kleisliToPointedDcpo
  inverse := pointedDcpoToKleisli
  unitIso := kleisliLiftUnitIso
  counitIso := kleisliLiftCounitIso
  functor_unitIso_comp D := PointedDcpoCat.hom_ext fun x ↦ by
    induction x using WithBot.recBotCoe with
    | bot => rfl
    | coe d => rfl

/-- Definitional equality of the forward functor of `Order.kleisliLiftEquiv`. -/
theorem kleisliLiftEquiv_def :
    kleisliLiftEquiv.{u}.functor = kleisliToPointedDcpo.{u} :=
  rfl

/-- The forward functor of `Order.kleisliLiftEquiv` is `Order.kleisliToPointedDcpo`. -/
@[simp]
theorem kleisliLiftEquiv_functor :
    kleisliLiftEquiv.{u}.functor = kleisliToPointedDcpo.{u} :=
  rfl

/-- The inverse functor of `Order.kleisliLiftEquiv` is `Order.pointedDcpoToKleisli`. -/
@[simp]
theorem kleisliLiftEquiv_inverse :
    kleisliLiftEquiv.{u}.inverse = pointedDcpoToKleisli.{u} :=
  rfl

end LiftMonad

/-! ### 4. Non-Degeneracy Witness -/

section NonDegeneracy

/-- Non-degeneracy witness for the lift monad: `⊥` and `↑PUnit.unit` are distinct elements of
`WithBot PUnit`. -/
theorem liftMonad_nontrivial_punit : (⊥ : WithBot PUnit) ≠ (PUnit.unit : WithBot PUnit) :=
  WithBot.bot_ne_coe

/-- `WithBot PUnit` is nontrivial. -/
theorem nontrivial_withBot_punit : Nontrivial (WithBot PUnit) :=
  inferInstance

end NonDegeneracy

end Order
