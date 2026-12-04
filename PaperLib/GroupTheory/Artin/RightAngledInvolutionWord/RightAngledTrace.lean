/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Artin.RightAngledInvolutionWord.InvolutionNormalForm
public import PaperLib.GroupTheory.Geometric.GraphProduct.Basic

import PaperLib.GroupTheory.Geometric.GraphProduct.NormalForm
import Mathlib.Combinatorics.SimpleGraph.Hasse
import TauCeti.GroupTheory.Coxeter.Basic

/-!
# Right-Angled Coxeter Quotients and Tits Commutation-Trace Normal Forms

This module (`namespace PaperLib.GroupTheory.Artin`) develops the universal-to-right-angled Coxeter
quotient presentation, canonical graph-product isomorphism, Tits commutation-trace normal form, and
Tits deletion and exchange properties for arbitrary right-angled Coxeter systems `(W, cs)` over an
arbitrary index type `I : Type u`. All results are proved unconditionally under standard Lean
axioms.

1. **Commutation graphs and universal quotient presentation**: `racgCommGraph M` extracts the
   commutation graph `{i ≠ j | M i j = 2}`. The universal epimorphism
   `universalToRACG cs : UniversalCoxeterWord I →* W` has kernel equal to the normal closure of the
   commutation squares `(s_u s_v)^2` along edges of `racgCommGraph M` (`ker_universalToRACG`).
2. **Graph-product isomorphism and Green–Tits normal form**: `racgCoxeterSystemEquivGraphProduct`
   identifies `W` with
   `SimpleGraph.GraphProduct (racgCommGraph M) (fun _ ↦ Multiplicative (ZMod 2))`, yielding
   `racg_wordProd_eq_iff_racgCommEquiv` on Tits-reduced words (`IsTitsReduced`) with respect to
   `RacgCommEquiv`, and `isReduced_iff_isTitsReduced`.
3. **Tits deletion and exchange**: `rightAngledInvolution_titsDeletion_exchange` characterizes
   non-reducedness via adjacent-commuting duplicate letters and proves the right-angled exchange
   property for left descents.

## Main definitions

* `PaperLib.GroupTheory.Artin.racgCommGraph`: commutation simple graph of a Coxeter matrix.
* `PaperLib.GroupTheory.Artin.universalToRACG`: canonical quotient epimorphism
  `UniversalCoxeterWord I →* W`.
* `PaperLib.GroupTheory.Artin.RacgCommStep`, `PaperLib.GroupTheory.Artin.RacgCommEquiv`:
  elementary adjacent commutation swaps and commutation-trace equivalence on `List I`.
* `PaperLib.GroupTheory.Artin.IsTitsReduced`: Tits reducedness condition on words over `I`.
* `PaperLib.GroupTheory.Artin.racgCoxeterSystemEquivGraphProduct`: canonical isomorphism from a
  right-angled Coxeter system to `SimpleGraph.GraphProduct (racgCommGraph M) _`.

## Main results

* `PaperLib.GroupTheory.Artin.universalToRACG_surjective`,
  `PaperLib.GroupTheory.Artin.ker_universalToRACG`: surjectivity and commutator-square kernel
  presentation of `universalToRACG`.
* `PaperLib.GroupTheory.Artin.RacgCommEquiv.length_eq`: length invariance along
  commutation-trace equivalence.
* `PaperLib.GroupTheory.Artin.racg_wordProd_eq_iff_racgCommEquiv`: Green–Tits commutation-trace
  normal form theorem for Tits-reduced words.
* `PaperLib.GroupTheory.Artin.isReduced_iff_isTitsReduced`: equivalence between Coxeter reducedness
  and Tits reducedness.
* `PaperLib.GroupTheory.Artin.rightAngledInvolution_titsDeletion_exchange`: characterization of
  non-reducedness, deletion of commuting duplicate pairs, normal form, and left-descent exchange.

## References

* [N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*][bourbaki1968] (2002), Springer-Verlag,
  Berlin, Ch. IV, Section 1, ISBN 3-540-42650-7, MR1890629.

## Tags

right-angled Coxeter group, graph product, commutation trace, Tits deletion, exchange property
-/

public section

namespace PaperLib.GroupTheory.Artin

open GroupTheory.InvolutionCoxeterTree

universe u v

private lemma zmod2_eq_one_or_gen (z : Multiplicative (ZMod 2)) :
    z = 1 ∨ z = Multiplicative.ofAdd (1 : ZMod 2) := by
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) z.toAdd with h | h
  · exact Or.inl (Multiplicative.toAdd.injective h)
  · exact Or.inr (Multiplicative.toAdd.injective h)

private lemma ofAdd_one_zmod2_ne_one : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := fun h ↦ by
  have : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective h
  revert this
  decide

private lemma ofAdd_one_mul_self :
    Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
  rw [← ofAdd_add]
  decide

private noncomputable def zmod2ToWordHom {G : Type*} [Monoid G] (g : G) (hg : g * g = 1) :
    Multiplicative (ZMod 2) →* G where
  toFun x := if x = 1 then 1 else g
  map_one' := by simp
  map_mul' x y := by
    rcases zmod2_eq_one_or_gen x with rfl | rfl <;>
      rcases zmod2_eq_one_or_gen y with rfl | rfl <;>
      simp [ofAdd_one_mul_self, hg]

/-! ### 1. Commutation Graphs and Universal Quotient Presentation -/

section RightAngledQuotient

/-- Commutation simple graph of a Coxeter matrix `M`, joining distinct indices `i ≠ j` with
`M i j = 2`. -/
def racgCommGraph {I : Type u} (M : CoxeterMatrix I) : SimpleGraph I where
  Adj i j := i ≠ j ∧ M i j = 2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (M.symmetric _ _).symm.trans h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional equation for `racgCommGraph M`. -/
theorem racgCommGraph_def {I : Type u} (M : CoxeterMatrix I) :
    racgCommGraph M =
      { Adj := fun i j ↦ i ≠ j ∧ M i j = 2
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (M.symmetric _ _).symm.trans h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by
  rfl

/-- Adjacency in `racgCommGraph M` characterizes distinct commuting generators (`M i j = 2`). -/
@[simp, grind =]
theorem racgCommGraph_adj {I : Type u} (M : CoxeterMatrix I) {i j : I} :
    (racgCommGraph M).Adj i j ↔ i ≠ j ∧ M i j = 2 :=
  Iff.rfl

/-- Canonical quotient epimorphism `UniversalCoxeterWord I →* W` onto any Coxeter system `cs`. -/
def universalToRACG {I : Type u} {W : Type v} [Group W] {M : CoxeterMatrix I}
    (cs : CoxeterSystem M W) : UniversalCoxeterWord I →* W :=
  UniversalCoxeterWord.lift cs.simple cs.simple_mul_simple_self

/-- Definitional equation for `universalToRACG cs`. -/
theorem universalToRACG_def {I : Type u} {W : Type v} [Group W] {M : CoxeterMatrix I}
    (cs : CoxeterSystem M W) :
    universalToRACG cs = UniversalCoxeterWord.lift cs.simple cs.simple_mul_simple_self := by
  rfl

/-- `universalToRACG cs` maps each generator `UniversalCoxeterWord.of i` to `cs.simple i`. -/
@[simp, grind =]
theorem universalToRACG_of {I : Type u} {W : Type v} [Group W] {M : CoxeterMatrix I}
    (cs : CoxeterSystem M W) (i : I) :
    universalToRACG cs (UniversalCoxeterWord.of i) = cs.simple i :=
  UniversalCoxeterWord.lift_of _ _ i

/-- `universalToRACG cs : UniversalCoxeterWord I →* W` is surjective for any Coxeter system
`cs`. -/
theorem universalToRACG_surjective {I : Type u} {W : Type v} [Group W] {M : CoxeterMatrix I}
    (cs : CoxeterSystem M W) : Function.Surjective (universalToRACG cs) := fun w ↦ by
  induction w using cs.simple_induction with
  | one => exact ⟨1, map_one _⟩
  | simple i => exact ⟨UniversalCoxeterWord.of i, universalToRACG_of cs i⟩
  | mul _ _ hx hy =>
    obtain ⟨ux, rfl⟩ := hx
    obtain ⟨uy, rfl⟩ := hy
    exact ⟨ux * uy, map_mul _ _ _⟩

private lemma isLiftable_of_rightAngled {I : Type u} {G : Type*} [Group G]
    {M : CoxeterMatrix I} (hM : ∀ i j : I, i ≠ j → M i j = 2 ∨ M i j = 0)
    (f : I → G) (hsq : ∀ i : I, f i * f i = 1)
    (hcomm_sq : ∀ {i j : I}, (racgCommGraph M).Adj i j → (f i * f j) ^ 2 = 1) :
    M.IsLiftable f := by
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [M.diagonal, pow_one, hsq]
  · rcases hM i j hij with h2 | h0
    · rw [h2]
      exact hcomm_sq ((racgCommGraph_adj M).mpr ⟨hij, h2⟩)
    · rw [h0, pow_zero]

/-- For any right-angled Coxeter system `cs`, the kernel of `universalToRACG cs` equals the
normal closure of the commutation squares `(s_u s_v)^2` along edges `(u, v)` of
`racgCommGraph M`. -/
theorem ker_universalToRACG {I : Type u} {W : Type v} [Group W] {M : CoxeterMatrix I}
    (cs : CoxeterSystem M W) (hM : ∀ i j : I, i ≠ j → M i j = 2 ∨ M i j = 0) :
    (universalToRACG cs).ker = Subgroup.normalClosure
      {x : UniversalCoxeterWord I | ∃ u v : I, (racgCommGraph M).Adj u v ∧
        x = UniversalCoxeterWord.of u * UniversalCoxeterWord.of v *
          UniversalCoxeterWord.of u * UniversalCoxeterWord.of v} := by
  let S : Set (UniversalCoxeterWord I) := {x | ∃ u v : I, (racgCommGraph M).Adj u v ∧
    x = UniversalCoxeterWord.of u * UniversalCoxeterWord.of v *
      UniversalCoxeterWord.of u * UniversalCoxeterWord.of v}
  let N := Subgroup.normalClosure S
  refine le_antisymm ?_ (Subgroup.normalClosure_le_normal fun x ⟨u, v, hadj, hx⟩ ↦ ?_)
  · -- Step 1: Descend through `W` using the retraction `UniversalCoxeterWord I / N`.
    let q : UniversalCoxeterWord I →* UniversalCoxeterWord I ⧸ N := QuotientGroup.mk' N
    have hlift : M.IsLiftable (fun i ↦ q (UniversalCoxeterWord.of i)) :=
      isLiftable_of_rightAngled hM (fun i ↦ q (UniversalCoxeterWord.of i))
        (fun i ↦ by rw [← map_mul, UniversalCoxeterWord.of_mul_self, map_one])
        (fun {i j} hadj ↦ by
          have hq1 : q (UniversalCoxeterWord.of i * UniversalCoxeterWord.of j *
              UniversalCoxeterWord.of i * UniversalCoxeterWord.of j) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr
              (Subgroup.subset_normalClosure (s := S) ⟨i, j, hadj, rfl⟩)
          simpa only [sq, map_mul, mul_assoc] using hq1)
    let ψ := cs.lift ⟨fun i ↦ q (UniversalCoxeterWord.of i), hlift⟩
    have hcomp : ψ.comp (universalToRACG cs) = q :=
      UniversalCoxeterWord.hom_ext fun i ↦ by
        rw [MonoidHom.comp_apply, universalToRACG_of]
        exact cs.lift_apply_simple hlift i
    intro w hw
    rw [MonoidHom.mem_ker] at hw
    have hqw : (w : UniversalCoxeterWord I ⧸ N) = 1 := by
      change q w = 1
      rw [← hcomp, MonoidHom.comp_apply, hw, map_one]
    exact (QuotientGroup.eq_one_iff w).mp hqw
  · -- Step 2: Show each edge commutator square lies in `ker (universalToRACG cs)`.
    rw [hx]
    change universalToRACG cs _ = 1
    rw [map_mul, map_mul, map_mul, universalToRACG_of, universalToRACG_of,
      (cs.commute_simple_of_eq_two hadj.2).eq, mul_assoc (cs.simple v),
      cs.simple_mul_simple_self, mul_one, cs.simple_mul_simple_self]

/-! ### 2. Tits Commutation Trace, Reducedness, and Graph-Product Isomorphism -/

/-- Elementary Tits commutation step swapping two adjacent letters joined by an edge of `Γ`. -/
inductive RacgCommStep {I : Type u} (Γ : SimpleGraph I) : List I → List I → Prop
  | swap (pre suf : List I) (u v : I) (h : Γ.Adj u v) :
      RacgCommStep Γ (pre ++ u :: v :: suf) (pre ++ v :: u :: suf)

/-- Tits commutation-trace equivalence on words over `I` generated by `RacgCommStep Γ`. -/
def RacgCommEquiv {I : Type u} (Γ : SimpleGraph I) : List I → List I → Prop :=
  Relation.EqvGen (RacgCommStep Γ)

/-- Definitional equation for `RacgCommEquiv Γ`. -/
theorem racgCommEquiv_def {I : Type u} (Γ : SimpleGraph I) (ω₁ ω₂ : List I) :
    RacgCommEquiv Γ ω₁ ω₂ = Relation.EqvGen (RacgCommStep Γ) ω₁ ω₂ := by
  rfl

/-- Reflexivity of `RacgCommEquiv Γ`. -/
@[refl]
theorem RacgCommEquiv.refl {I : Type u} {Γ : SimpleGraph I} (ω : List I) :
    RacgCommEquiv Γ ω ω :=
  Relation.EqvGen.refl ω

/-- Inclusion of an elementary commutation swap into `RacgCommEquiv Γ`. -/
theorem RacgCommEquiv.of_step {I : Type u} {Γ : SimpleGraph I} {ω₁ ω₂ : List I}
    (h : RacgCommStep Γ ω₁ ω₂) : RacgCommEquiv Γ ω₁ ω₂ :=
  Relation.EqvGen.rel _ _ h

/-- Symmetry of `RacgCommEquiv Γ`. -/
@[symm]
theorem RacgCommEquiv.symm {I : Type u} {Γ : SimpleGraph I} {ω₁ ω₂ : List I}
    (h : RacgCommEquiv Γ ω₁ ω₂) : RacgCommEquiv Γ ω₂ ω₁ :=
  Relation.EqvGen.symm _ _ h

/-- Transitivity of `RacgCommEquiv Γ`. -/
@[trans]
theorem RacgCommEquiv.trans {I : Type u} {Γ : SimpleGraph I} {ω₁ ω₂ ω₃ : List I}
    (h₁ : RacgCommEquiv Γ ω₁ ω₂) (h₂ : RacgCommEquiv Γ ω₂ ω₃) : RacgCommEquiv Γ ω₁ ω₃ :=
  Relation.EqvGen.trans _ _ _ h₁ h₂

/-- Commutation-trace equivalent words have the same length. -/
theorem RacgCommEquiv.length_eq {I : Type u} {Γ : SimpleGraph I} {ω₁ ω₂ : List I}
    (h : RacgCommEquiv Γ ω₁ ω₂) : ω₁.length = ω₂.length := by
  induction h with
  | rel _ _ hs => cases hs; simp
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Tits reducedness condition in `W(Γ)`: between any two equal letters `ω[i] = ω[j]` (`i < j`),
there lies an intermediate letter `ω[k]` (`i < k < j`) not adjacent to `ω[i]` in `Γ`. -/
def IsTitsReduced {I : Type u} (Γ : SimpleGraph I) (ω : List I) : Prop :=
  ∀ i j : Fin ω.length, i < j → ω[i] = ω[j] →
    ∃ k : Fin ω.length, i < k ∧ k < j ∧ ¬ Γ.Adj ω[i] ω[k]

/-- Definitional equation for `IsTitsReduced Γ ω`. -/
theorem isTitsReduced_def {I : Type u} (Γ : SimpleGraph I) (ω : List I) :
    IsTitsReduced Γ ω = (∀ i j : Fin ω.length, i < j → ω[i] = ω[j] →
      ∃ k : Fin ω.length, i < k ∧ k < j ∧ ¬ Γ.Adj ω[i] ω[k]) := by
  rfl

/-- Characterization of `IsTitsReduced Γ ω` via intermediate non-commuting letters. -/
@[grind =]
theorem isTitsReduced_iff {I : Type u} {Γ : SimpleGraph I} {ω : List I} :
    IsTitsReduced Γ ω ↔ ∀ i j : Fin ω.length, i < j → ω[i] = ω[j] →
      ∃ k : Fin ω.length, i < k ∧ k < j ∧ ¬ Γ.Adj ω[i] ω[k] :=
  Iff.rfl

/-- The empty word is Tits-reduced in every graph `Γ`. -/
@[simp]
theorem isTitsReduced_nil {I : Type u} (Γ : SimpleGraph I) : IsTitsReduced Γ [] :=
  fun i ↦ Fin.elim0 i

/-- Every singleton word `[a]` is Tits-reduced in every graph `Γ`. -/
@[simp]
theorem isTitsReduced_singleton {I : Type u} (Γ : SimpleGraph I) (a : I) :
    IsTitsReduced Γ [a] := fun i j hij _ ↦ by
  have hi : i.val < 1 := i.isLt
  have hj : j.val < 1 := j.isLt
  have hij' : i.val < j.val := hij
  omega

/-- Canonical isomorphism identifying any right-angled Coxeter system `cs : CoxeterSystem M W`
with `SimpleGraph.GraphProduct (racgCommGraph M) (fun _ ↦ Multiplicative (ZMod 2))`. -/
noncomputable def racgCoxeterSystemEquivGraphProduct {I : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    (hM : ∀ i j : I, i ≠ j → M i j = 2 ∨ M i j = 0) :
    W ≃* SimpleGraph.GraphProduct (racgCommGraph M) (fun _ : I ↦ Multiplicative (ZMod 2)) :=
  let Γ := racgCommGraph M
  let gen : I → SimpleGraph.GraphProduct Γ (fun _ ↦ Multiplicative (ZMod 2)) := fun i ↦
    SimpleGraph.GraphProduct.of Γ _ i (Multiplicative.ofAdd (1 : ZMod 2))
  have hgen_sq : ∀ i : I, gen i * gen i = 1 := fun i ↦ by
    dsimp only [gen]
    rw [← map_mul, ofAdd_one_mul_self, map_one]
  have hlift : M.IsLiftable gen :=
    isLiftable_of_rightAngled hM gen hgen_sq fun {i j} hadj ↦ by
      have hc : Commute (gen i) (gen j) :=
        SimpleGraph.GraphProduct.commute_of_adj (Γ := Γ)
          (G := fun _ ↦ Multiplicative (ZMod 2)) hadj _ _
      rw [sq, mul_assoc (gen i), ← mul_assoc (gen j), ← hc.eq, mul_assoc (gen i), hgen_sq j,
        mul_one, hgen_sq i]
  let fwd := cs.lift ⟨gen, hlift⟩
  let bwd := SimpleGraph.GraphProduct.lift (Γ := Γ) (G := fun _ ↦ Multiplicative (ZMod 2))
    (fun i ↦ zmod2ToWordHom (cs.simple i) (cs.simple_mul_simple_self i))
    (fun _ _ hadj x y ↦ by
      change Commute (if x = 1 then 1 else cs.simple _) (if y = 1 then 1 else cs.simple _)
      split_ifs
      exacts [Commute.one_left _, Commute.one_left _, Commute.one_right _,
        cs.commute_simple_of_eq_two hadj.2])
  MonoidHom.toMulEquiv fwd bwd
    (cs.ext_simple fun i ↦ by
      simp [fwd, bwd, gen, zmod2ToWordHom])
    (SimpleGraph.GraphProduct.hom_ext' fun i x ↦ by
      rcases zmod2_eq_one_or_gen x with rfl | rfl
      · simp [bwd, fwd]
      · simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
        have hb : bwd (SimpleGraph.GraphProduct.of Γ _ i (Multiplicative.ofAdd (1 : ZMod 2))) =
            cs.simple i := by
          dsimp only [bwd]
          rw [SimpleGraph.GraphProduct.lift_of]
          simp [zmod2ToWordHom]
        rw [hb]
        exact cs.lift_apply_simple hlift i)

/-- `racgCoxeterSystemEquivGraphProduct cs hM` maps each simple reflection `cs.simple i` to the
order-`2` vertex generator at `i` in the graph product. -/
@[simp, grind =]
theorem racgCoxeterSystemEquivGraphProduct_simple {I : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    (hM : ∀ i j : I, i ≠ j → M i j = 2 ∨ M i j = 0) (i : I) :
    racgCoxeterSystemEquivGraphProduct cs hM (cs.simple i) =
      SimpleGraph.GraphProduct.of (racgCommGraph M) (fun _ : I ↦ Multiplicative (ZMod 2)) i
        (Multiplicative.ofAdd (1 : ZMod 2)) :=
  cs.lift_apply_simple _ i

/-- The inverse of `racgCoxeterSystemEquivGraphProduct cs hM` maps each order-`2` vertex
generator at `i` to `cs.simple i`. -/
@[simp, grind =]
theorem racgCoxeterSystemEquivGraphProduct_symm_of {I : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    (hM : ∀ i j : I, i ≠ j → M i j = 2 ∨ M i j = 0) (i : I) :
    (racgCoxeterSystemEquivGraphProduct cs hM).symm
        (SimpleGraph.GraphProduct.of (racgCommGraph M) (fun _ : I ↦ Multiplicative (ZMod 2)) i
          (Multiplicative.ofAdd (1 : ZMod 2))) =
      cs.simple i :=
  (racgCoxeterSystemEquivGraphProduct cs hM).symm_apply_eq.mpr
    (racgCoxeterSystemEquivGraphProduct_simple cs hM i).symm

private def toZMod2Syllable {I : Type u} (i : I) :
    SimpleGraph.GraphProduct.Syllable (fun _ : I ↦ Multiplicative (ZMod 2)) :=
  ⟨i, ⟨Multiplicative.ofAdd (1 : ZMod 2), ofAdd_one_zmod2_ne_one⟩⟩

private def toZMod2Word {I : Type u} (ω : List I) := ω.map toZMod2Syllable

private def fromZMod2Word {I : Type u}
    (W : List (SimpleGraph.GraphProduct.Syllable (fun _ : I ↦ Multiplicative (ZMod 2)))) :=
  W.map Sigma.fst

private lemma fromZMod2Word_toZMod2Word {I : Type u} (ω : List I) :
    fromZMod2Word (toZMod2Word ω) = ω := by
  simp [toZMod2Word, fromZMod2Word, toZMod2Syllable, Function.comp_def]

private lemma racgEquivGraphProduct_wordProd {I : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    (hM : ∀ i j : I, i ≠ j → M i j = 2 ∨ M i j = 0) (ω : List I) :
    racgCoxeterSystemEquivGraphProduct cs hM (cs.wordProd ω) =
      SimpleGraph.GraphProduct.evalWord (racgCommGraph M) (toZMod2Word ω) := by
  induction ω with
  | nil => simp [toZMod2Word]
  | cons a tl ih =>
    rw [CoxeterSystem.wordProd_cons, map_mul, ih,
      racgCoxeterSystemEquivGraphProduct_simple cs hM a]
    simp [toZMod2Word, toZMod2Syllable]

private lemma isReducedWord_toZMod2Word_iff {I : Type u} {Γ : SimpleGraph I} {ω : List I} :
    SimpleGraph.GraphProduct.IsReducedWord Γ (toZMod2Word ω) ↔ IsTitsReduced Γ ω := by
  have hlen : (toZMod2Word ω).length = ω.length := List.length_map _
  have hfst (k : ℕ) (hk : k < ω.length) :
      ((toZMod2Word ω)[k]'(hlen.symm ▸ hk)).fst = ω[k]'hk := by
    simp [toZMod2Word, toZMod2Syllable]
  rw [SimpleGraph.GraphProduct.isReducedWord_def, isTitsReduced_iff]
  refine ⟨fun h i j hij heq ↦ ?_, fun h i j hij heq ↦ ?_⟩
  · obtain ⟨k', hik', hkj', hna⟩ := h ⟨i.val, hlen.symm ▸ i.isLt⟩ ⟨j.val, hlen.symm ▸ j.isLt⟩ hij
      ((hfst i.val i.isLt).trans (heq.trans (hfst j.val j.isLt).symm))
    refine ⟨⟨k'.val, hlen ▸ k'.isLt⟩, hik', hkj', ?_⟩
    change ¬ Γ.Adj (ω[i.val]'i.isLt) (ω[k'.val]'(hlen ▸ k'.isLt))
    rw [← hfst i.val i.isLt, ← hfst k'.val (hlen ▸ k'.isLt)]
    exact hna
  · obtain ⟨k', hik', hkj', hna⟩ := h ⟨i.val, hlen ▸ i.isLt⟩ ⟨j.val, hlen ▸ j.isLt⟩ hij
      ((hfst i.val (hlen ▸ i.isLt)).symm.trans (heq.trans (hfst j.val (hlen ▸ j.isLt))))
    refine ⟨⟨k'.val, hlen.symm ▸ k'.isLt⟩, hik', hkj', ?_⟩
    change ¬ Γ.Adj ((toZMod2Word ω)[i.val]'i.isLt).fst
      ((toZMod2Word ω)[k'.val]'(hlen.symm ▸ k'.isLt)).fst
    rwa [hfst i.val (hlen ▸ i.isLt), hfst k'.val k'.isLt]

private lemma shuffleEquiv_toZMod2Word_iff {I : Type u} {Γ : SimpleGraph I} {ω₁ ω₂ : List I} :
    SimpleGraph.GraphProduct.ShuffleEquiv Γ (toZMod2Word ω₁) (toZMod2Word ω₂) ↔
      RacgCommEquiv Γ ω₁ ω₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← fromZMod2Word_toZMod2Word ω₁, ← fromZMod2Word_toZMod2Word ω₂]
    rw [SimpleGraph.GraphProduct.shuffleEquiv_def] at h
    generalize toZMod2Word ω₁ = W₁, toZMod2Word ω₂ = W₂ at *
    exact h.rec (fun _ _ ⟨pre, suf, s, t, hadj⟩ ↦
        RacgCommEquiv.of_step (by
          simpa [fromZMod2Word, List.append_assoc] using
            RacgCommStep.swap (fromZMod2Word pre) (fromZMod2Word suf) s.fst t.fst hadj))
      (fun _ ↦ .refl _) (fun _ _ _ ↦ .symm) (fun _ _ _ _ _ ↦ .trans)
  · exact h.rec (fun _ _ hstep ↦ by
      cases hstep with
      | swap pre suf u v hadj =>
        exact SimpleGraph.GraphProduct.ShuffleEquiv.of_step (by
          simpa [toZMod2Word, List.append_assoc] using
            SimpleGraph.GraphProduct.ShuffleStep.swap
              (toZMod2Word pre) (toZMod2Word suf) (toZMod2Syllable u) (toZMod2Syllable v) hadj))
      (fun _ ↦ .refl _) (fun _ _ _ ih ↦ ih.symm) (fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)

/-- **Green–Tits Commutation-Trace Normal Form Theorem for Right-Angled Coxeter Groups**:
two Tits-reduced words over `racgCommGraph M` spell the same element of a right-angled Coxeter
system `(W, cs)` if and only if they are commutation-equivalent (`RacgCommEquiv`). -/
theorem racg_wordProd_eq_iff_racgCommEquiv {I : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    (hM : ∀ i j : I, i ≠ j → M i j = 2 ∨ M i j = 0)
    {ω₁ ω₂ : List I} (h₁ : IsTitsReduced (racgCommGraph M) ω₁)
    (h₂ : IsTitsReduced (racgCommGraph M) ω₂) :
    cs.wordProd ω₁ = cs.wordProd ω₂ ↔ RacgCommEquiv (racgCommGraph M) ω₁ ω₂ := by
  rw [← (racgCoxeterSystemEquivGraphProduct cs hM).injective.eq_iff,
    racgEquivGraphProduct_wordProd cs hM, racgEquivGraphProduct_wordProd cs hM,
    SimpleGraph.GraphProduct.evalWord_eq_evalWord_iff
      (isReducedWord_toZMod2Word_iff.mpr h₁) (isReducedWord_toZMod2Word_iff.mpr h₂),
    shuffleEquiv_toZMod2Word_iff]

private lemma list_split_two {α : Type u} (ω : List α) (i j : Fin ω.length) (hij : i < j) :
    let pre := ω.take i.val
    let mid := (ω.drop (i.val + 1)).take (j.val - (i.val + 1))
    let suf := ω.drop (j.val + 1)
    ω = pre ++ ω[i] :: mid ++ ω[j] :: suf ∧
      pre.length = i.val ∧ mid.length = j.val - (i.val + 1) := by
  intro pre mid suf
  have hij_val : i.val < j.val := hij
  have h1 : ω = pre ++ ω[i] :: ω.drop (i.val + 1) := by
    have := (List.take_append_drop i.val ω).symm
    rwa [List.drop_eq_getElem_cons i.isLt] at this
  have hk_lt : j.val - (i.val + 1) < (ω.drop (i.val + 1)).length := by
    rw [List.length_drop]
    have := j.isLt
    omega
  have h2 : ω.drop (i.val + 1) = mid ++ ω[j] :: suf := by
    have htake := List.take_append_drop (j.val - (i.val + 1)) (ω.drop (i.val + 1))
    have hdrop2 := List.drop_eq_getElem_cons hk_lt
    have hidx1 : (ω.drop (i.val + 1))[j.val - (i.val + 1)]'hk_lt = ω[j] := by
      rw [List.getElem_drop]
      simp only [show i.val + 1 + (j.val - (i.val + 1)) = j.val by omega]
      rfl
    have hdrop3 : (ω.drop (i.val + 1)).drop (j.val - (i.val + 1) + 1) = suf := by
      rw [List.drop_drop, show i.val + 1 + (j.val - (i.val + 1) + 1) = j.val + 1 by omega]
    rw [hidx1, hdrop3] at hdrop2
    change mid ++ _ = _ at htake
    rw [hdrop2] at htake
    exact htake.symm
  refine ⟨?_, List.length_take_of_le i.isLt.le, ?_⟩
  · conv_lhs => rw [h1, h2]
    simp [pre, mid, suf, List.append_assoc]
  · simp [mid, List.length_take, List.length_drop]

private lemma wordProd_eraseIdx_eraseIdx_of_comm {I : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix I} (cs : CoxeterSystem M W) (ω : List I)
    (i j : Fin ω.length) (hij : i < j) (heq : ω[i] = ω[j])
    (hcomm : ∀ k : Fin ω.length, i < k → k < j → (racgCommGraph M).Adj ω[i] ω[k]) :
    cs.wordProd ((ω.eraseIdx j.val).eraseIdx i.val) = cs.wordProd ω := by
  let a := ω[i]
  let pre := ω.take i.val
  let mid := (ω.drop (i.val + 1)).take (j.val - (i.val + 1))
  let suf := ω.drop (j.val + 1)
  obtain ⟨hω_split, hpre_len, hmid_len⟩ := list_split_two ω i j hij
  rw [← heq] at hω_split
  -- Step 1: Compute the word obtained by deleting indices `j` then `i`.
  have hij_val : i.val < j.val := hij
  have hj_idx : j.val = (pre ++ a :: mid).length := by
    simp [pre, mid, a, hpre_len, hmid_len]
    omega
  have herase_ij : (ω.eraseIdx j.val).eraseIdx i.val = pre ++ mid ++ suf := by
    have hj : ω.eraseIdx j.val = (pre ++ a :: mid) ++ suf := by
      rw [hj_idx]
      have hsplit' : ω = (pre ++ a :: mid) ++ a :: suf := by
        simpa [pre, mid, suf, a, List.append_assoc] using hω_split
      rw [hsplit', List.eraseIdx_append_of_length_le le_rfl, Nat.sub_self,
        List.eraseIdx_cons_zero]
    rw [hj, List.append_assoc, List.cons_append, ← hpre_len,
      List.eraseIdx_append_of_length_le le_rfl, Nat.sub_self, List.eraseIdx_cons_zero,
      ← List.append_assoc]
  -- Step 2: Commute `cs.simple a` past `mid` so the two occurrences cancel.
  have hcomm_mid : Commute (cs.simple a) (cs.wordProd mid) := by
    rw [CoxeterSystem.wordProd]
    refine Commute.list_prod_right _ _ fun x hx ↦ ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    obtain ⟨k, hk_lt, hget_b⟩ := List.mem_iff_getElem.mp hb
    have hk_mid : k < j.val - (i.val + 1) := hmid_len ▸ hk_lt
    have hj_lt : j.val < ω.length := j.isLt
    have hidx : i.val + 1 + k < ω.length := by omega
    have hadj := hcomm ⟨i.val + 1 + k, hidx⟩
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))
      (by change i.val + 1 + k < j.val; omega)
    have hb_eq : ω[i.val + 1 + k]'hidx = b :=
      (show mid[k]'hk_lt = ω[i.val + 1 + k]'hidx by
        simp [mid, List.getElem_take, List.getElem_drop]).symm.trans hget_b
    exact cs.commute_simple_of_eq_two (hb_eq ▸ hadj).2
  rw [herase_ij, hω_split]
  simp only [CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_cons, mul_assoc]
  congr 1
  rw [← mul_assoc (cs.wordProd mid), ← hcomm_mid.eq, mul_assoc,
    ← mul_assoc (cs.simple ω[i]), cs.simple_mul_simple_self, one_mul]

private lemma not_isReduced_of_not_isTitsReduced {I : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix I} (cs : CoxeterSystem M W) {τ : List I}
    (hnot : ¬ IsTitsReduced (racgCommGraph M) τ) : ¬ cs.IsReduced τ := by
  intro hred
  simp only [isTitsReduced_iff, not_forall, not_exists, not_and, not_not] at hnot
  obtain ⟨i, j, hij, heq, hcomm⟩ := hnot
  have hlen := cs.length_wordProd_le ((τ.eraseIdx j.val).eraseIdx i.val)
  rw [wordProd_eraseIdx_eraseIdx_of_comm cs τ i j hij heq hcomm, hred] at hlen
  have hi_lt : i.val < (τ.eraseIdx j.val).length := by
    rw [List.length_eraseIdx_of_lt j.isLt]
    have hij_val : i.val < j.val := hij
    have hj_lt : j.val < τ.length := j.isLt
    omega
  rw [List.length_eraseIdx_of_lt hi_lt, List.length_eraseIdx_of_lt j.isLt] at hlen
  have hij_val : i.val < j.val := hij
  have hj_lt : j.val < τ.length := j.isLt
  omega

/-- A word `ω : List I` is Coxeter-reduced in `cs` if and only if it is Tits-reduced in
`racgCommGraph M`. -/
theorem isReduced_iff_isTitsReduced {I : Type u} {W : Type v} [Group W] {M : CoxeterMatrix I}
    (cs : CoxeterSystem M W) (hM : ∀ i j : I, i ≠ j → M i j = 2 ∨ M i j = 0) {ω : List I} :
    cs.IsReduced ω ↔ IsTitsReduced (racgCommGraph M) ω := by
  refine ⟨fun hred ↦ by_contra fun hnot ↦ not_isReduced_of_not_isTitsReduced cs hnot hred,
    fun htits ↦ ?_⟩
  obtain ⟨ω', hω'_red, hprod⟩ := cs.exists_isReduced (cs.wordProd ω)
  have htits' : IsTitsReduced (racgCommGraph M) ω' := by_contra fun hnot ↦
    not_isReduced_of_not_isTitsReduced cs hnot hω'_red
  have hcomm_eq := (racg_wordProd_eq_iff_racgCommEquiv cs hM htits htits').mp hprod
  rw [CoxeterSystem.IsReduced, hprod, hω'_red, hcomm_eq.length_eq]

/-! ### 3. Tits Deletion and Exchange Theorems -/

private lemma exists_leftExtraction_of_racgCommEquiv_cons {I : Type u} {Γ : SimpleGraph I}
    {a : I} {ω' ω : List I} (h : RacgCommEquiv Γ (a :: ω') ω) :
    ∃ pre suf : List I, ω = pre ++ a :: suf ∧ ∀ b ∈ pre, Γ.Adj a b := by
  obtain ⟨Pre, Suf, hω_eq, hPre, -⟩ := SimpleGraph.GraphProduct.shuffleEquiv_cons_iff.mp
    (shuffleEquiv_toZMod2Word_iff.mpr h)
  refine ⟨fromZMod2Word Pre, fromZMod2Word Suf, ?_, fun b hb ↦ ?_⟩
  · have hmap := congrArg fromZMod2Word hω_eq
    rw [fromZMod2Word_toZMod2Word] at hmap
    simpa [fromZMod2Word, toZMod2Syllable] using hmap
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hb
    exact hPre s hs

private lemma leftDescent_exchange_of_isReduced {I : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    (hM : ∀ i j : I, i ≠ j → M i j = 2 ∨ M i j = 0)
    {ω : List I} {a : I} (hred : cs.IsReduced ω) (hadesc : cs.IsLeftDescent (cs.wordProd ω) a) :
    ∃ j : Fin ω.length, ω[j] = a ∧
      (∀ i : Fin ω.length, i < j → (racgCommGraph M).Adj a ω[i]) ∧
      cs.wordProd (ω.eraseIdx j.val) = cs.simple a * cs.wordProd ω ∧
      cs.IsReduced (ω.eraseIdx j.val) := by
  -- Step 1: Compare `a :: ω'` (for reduced `ω'` of `s_a * w`) with `ω` under `RacgCommEquiv`.
  obtain ⟨ω', hω'_red, hω'_prod⟩ := cs.exists_isReduced (cs.simple a * cs.wordProd ω)
  have hlen_desc : cs.length (cs.simple a * cs.wordProd ω) + 1 = cs.length (cs.wordProd ω) :=
    cs.isLeftDescent_iff.mp hadesc
  have haω'_prod : cs.wordProd (a :: ω') = cs.wordProd ω := by
    rw [cs.wordProd_cons, ← hω'_prod, cs.simple_mul_simple_cancel_left]
  have haω'_red : cs.IsReduced (a :: ω') := by
    rw [CoxeterSystem.IsReduced, haω'_prod, hred, List.length_cons,
      show ω'.length + 1 = ω.length by rw [← hω'_red, ← hω'_prod, hlen_desc, hred]]
  have hcomm_eq := (racg_wordProd_eq_iff_racgCommEquiv cs hM
    ((isReduced_iff_isTitsReduced cs hM).mp haω'_red)
    ((isReduced_iff_isTitsReduced cs hM).mp hred)).mp haω'_prod
  -- Step 2: Extract the earliest `a` in `ω` preceded solely by neighbors of `a` and erase it.
  obtain ⟨pre, suf, rfl, hpre⟩ := exists_leftExtraction_of_racgCommEquiv_cons hcomm_eq
  have hcomm_pre : Commute (cs.simple a) (cs.wordProd pre) := by
    rw [CoxeterSystem.wordProd]
    refine Commute.list_prod_right _ _ fun x hx ↦ ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    exact cs.commute_simple_of_eq_two (hpre b hb).2
  have herase : (pre ++ a :: suf).eraseIdx pre.length = pre ++ suf := by
    rw [List.eraseIdx_append_of_length_le le_rfl, Nat.sub_self, List.eraseIdx_cons_zero]
  have hprod_erase : cs.wordProd ((pre ++ a :: suf).eraseIdx pre.length) =
      cs.simple a * cs.wordProd (pre ++ a :: suf) := by
    symm
    rw [herase, cs.wordProd_append, cs.wordProd_cons, ← mul_assoc, hcomm_pre.eq, mul_assoc,
      ← mul_assoc (cs.simple a), cs.simple_mul_simple_self, one_mul, ← cs.wordProd_append]
  have hred_erase : cs.IsReduced ((pre ++ a :: suf).eraseIdx pre.length) := by
    rw [CoxeterSystem.IsReduced, hprod_erase, herase]
    have h1 : cs.length (cs.wordProd (pre ++ a :: suf)) = (pre ++ a :: suf).length := hred
    simp only [List.length_append, List.length_cons] at h1 ⊢
    omega
  refine ⟨⟨pre.length, by simp⟩, by simp, fun i hi ↦ ?_, hprod_erase, hred_erase⟩
  have hi_lt : i.val < pre.length := hi
  change (racgCommGraph M).Adj a (pre ++ a :: suf)[i.val]
  rw [List.getElem_append_left hi_lt]
  exact hpre _ (List.getElem_mem hi_lt)

/-- **Tits Deletion and Exchange Theorem for Right-Angled Involution (Coxeter) Groups**:
characterizes non-reduced words via a pair of equal letters separated solely by letters commuting
with them (`(racgCommGraph M).Adj`), gives explicit deletion of such a pair, relates reduced words
by `RacgCommEquiv`, and proves the right-angled exchange property for left descents. -/
theorem rightAngledInvolution_titsDeletion_exchange {I : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    (hM : ∀ i j : I, i ≠ j → M i j = 2 ∨ M i j = 0) (ω : List I) :
    (cs.IsReduced ω ↔ IsTitsReduced (racgCommGraph M) ω) ∧
      (¬ cs.IsReduced ω → ∃ (i j : Fin ω.length), i < j ∧ ω[i] = ω[j] ∧
        (∀ k : Fin ω.length, i < k → k < j → (racgCommGraph M).Adj ω[i] ω[k]) ∧
        cs.wordProd ((ω.eraseIdx j.val).eraseIdx i.val) = cs.wordProd ω) ∧
      (∀ ω' : List I, cs.IsReduced ω → cs.IsReduced ω' →
        (cs.wordProd ω = cs.wordProd ω' ↔ RacgCommEquiv (racgCommGraph M) ω ω')) ∧
      (∀ a : I, cs.IsReduced ω → cs.IsLeftDescent (cs.wordProd ω) a →
        ∃ j : Fin ω.length, ω[j] = a ∧
          (∀ i : Fin ω.length, i < j → (racgCommGraph M).Adj a ω[i]) ∧
          cs.wordProd (ω.eraseIdx j.val) = cs.simple a * cs.wordProd ω ∧
          cs.IsReduced (ω.eraseIdx j.val)) := by
  refine ⟨isReduced_iff_isTitsReduced cs hM, ?_, ?_, fun a hred hadesc ↦ ?_⟩
  · intro hnred
    rw [isReduced_iff_isTitsReduced cs hM, isTitsReduced_iff] at hnred
    simp only [not_forall, not_exists, not_and, not_not] at hnred
    obtain ⟨i, j, hij, heq, hcomm⟩ := hnred
    exact ⟨i, j, hij, heq, hcomm, wordProd_eraseIdx_eraseIdx_of_comm cs ω i j hij heq hcomm⟩
  · intro ω' h₁ h₂
    exact racg_wordProd_eq_iff_racgCommEquiv cs hM
      ((isReduced_iff_isTitsReduced cs hM).mp h₁) ((isReduced_iff_isTitsReduced cs hM).mp h₂)
  · exact leftDescent_exchange_of_isReduced cs hM hred hadesc

end RightAngledQuotient

/-! ### 4. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

private noncomputable def mkRightAngledMatrix {I : Type u} (Γ : SimpleGraph I) :
    CoxeterMatrix I := by
  classical
  refine
    { M := Matrix.of fun i j ↦ if i = j then 1 else if Γ.Adj i j then 2 else 0
      isSymm := ?_
      diagonal := fun i ↦ by simp
      off_diagonal := fun i j hij ↦ by
        change (if i = j then 1 else if Γ.Adj i j then 2 else 0) ≠ 1
        by_cases hadj : Γ.Adj i j <;> simp [hij, hadj] }
  ext i j
  change (if j = i then 1 else if Γ.Adj j i then 2 else 0) =
    (if i = j then 1 else if Γ.Adj i j then 2 else 0)
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    by_cases hadj : Γ.Adj i j <;> simp [hadj, Γ.adj_comm]

private lemma mkRightAngledMatrix_of_adj {I : Type u} (Γ : SimpleGraph I) {i j : I}
    (h : Γ.Adj i j) : mkRightAngledMatrix Γ i j = 2 := by
  classical
  change (if i = j then 1 else if Γ.Adj i j then 2 else 0) = 2
  simp [h.ne, h]

private lemma mkRightAngledMatrix_of_not_adj {I : Type u} (Γ : SimpleGraph I) {i j : I}
    (hij : i ≠ j) (h : ¬ Γ.Adj i j) : mkRightAngledMatrix Γ i j = 0 := by
  classical
  change (if i = j then 1 else if Γ.Adj i j then 2 else 0) = 0
  simp [hij, h]

private lemma mkRightAngledMatrix_isRightAngled {I : Type u} (Γ : SimpleGraph I) :
    ∀ i j : I, i ≠ j → mkRightAngledMatrix Γ i j = 2 ∨ mkRightAngledMatrix Γ i j = 0 :=
  fun i j hij ↦
    (Classical.em (Γ.Adj i j)).imp (mkRightAngledMatrix_of_adj Γ)
      (mkRightAngledMatrix_of_not_adj Γ hij)

private lemma racgCommGraph_mkRightAngledMatrix {I : Type u} (Γ : SimpleGraph I) :
    racgCommGraph (mkRightAngledMatrix Γ) = Γ := by
  ext i j
  simp only [racgCommGraph_adj]
  refine ⟨fun ⟨hij, h2⟩ ↦ by_contra fun hna ↦ ?_,
    fun h ↦ ⟨h.ne, mkRightAngledMatrix_of_adj Γ h⟩⟩
  rw [mkRightAngledMatrix_of_not_adj Γ hij hna] at h2
  exact absurd h2 (by decide)

-- Non-vacuity witness on `SimpleGraph.pathGraph 3`: parity kernel, order-2 palindrome,
-- infinite-order cyclically reduced word, and reduced vs. non-reduced words `[0, 2, 0]` and
-- `[0, 1, 0]`.
example :
    let wPal := UniversalCoxeterWord.ofList ([0, 1, 2, 1, 0] : List (Fin 3))
    let wInf := UniversalCoxeterWord.ofList ([0, 1, 2] : List (Fin 3))
    (UniversalCoxeterWord.parityKer (Fin 3)).index = 2 ∧
      Nonempty (UniversalCoxeterWord.parityKer (Fin 3) ≃* FreeGroup (Fin 2)) ∧
      orderOf wPal = 2 ∧
      wPal = (UniversalCoxeterWord.of 0 * UniversalCoxeterWord.of 1) *
        UniversalCoxeterWord.of 2 * (UniversalCoxeterWord.of 0 * UniversalCoxeterWord.of 1)⁻¹ ∧
      Subgroup.centralizer {wPal} = Subgroup.zpowers wPal ∧
      ¬ IsOfFinOrder wInf ∧ (wInf ^ 2).length = 6 ∧
      ∃ M : CoxeterMatrix (Fin 3),
        (∀ i j : Fin 3, i ≠ j → M i j = 2 ∨ M i j = 0) ∧
        racgCommGraph M = SimpleGraph.pathGraph 3 ∧
        ¬ M.toCoxeterSystem.IsReduced ([0, 1, 0] : List (Fin 3)) ∧
        M.toCoxeterSystem.IsReduced ([0, 2, 0] : List (Fin 3)) := by
  let wPal := UniversalCoxeterWord.ofList ([0, 1, 2, 1, 0] : List (Fin 3))
  let wInf := UniversalCoxeterWord.ofList ([0, 1, 2] : List (Fin 3))
  let M := mkRightAngledMatrix (SimpleGraph.pathGraph 3)
  let cs := M.toCoxeterSystem
  have hwPal_eq : wPal = (UniversalCoxeterWord.of 0 * UniversalCoxeterWord.of 1) *
      UniversalCoxeterWord.of 2 * (UniversalCoxeterWord.of 0 * UniversalCoxeterWord.of 1)⁻¹ := by
    apply UniversalCoxeterWord.ext
    simp only [wPal, UniversalCoxeterWord.toList_ofList, UniversalCoxeterWord.toList_mul,
      UniversalCoxeterWord.toList_inv, UniversalCoxeterWord.toList_of]
    decide
  have hord : orderOf wPal = 2 := orderOf_eq_prime
    (by rw [hwPal_eq, conj_pow, UniversalCoxeterWord.of_sq, mul_one, mul_inv_cancel]) fun h1 ↦ by
      have := congrArg UniversalCoxeterWord.toList h1
      simp only [wPal, UniversalCoxeterWord.toList_ofList, UniversalCoxeterWord.toList_one] at this
      revert this
      decide
  have hwInf_cyc : wInf.IsCyclicallyReduced :=
    UniversalCoxeterWord.isCyclicallyReduced_of_head_ne_getLast (by intro h; revert h; decide)
      (by decide)
  have hwInf_len2 : 2 ≤ wInf.length := by
    change 2 ≤ (([0, 1, 2] : List (Fin 3)).coxeterReduce).length
    decide
  have hM := mkRightAngledMatrix_isRightAngled (SimpleGraph.pathGraph 3)
  have hG : racgCommGraph M = SimpleGraph.pathGraph 3 :=
    racgCommGraph_mkRightAngledMatrix (SimpleGraph.pathGraph 3)
  have hnot_red : ¬ cs.IsReduced ([0, 1, 0] : List (Fin 3)) := by
    rw [isReduced_iff_isTitsReduced cs hM, hG, isTitsReduced_iff]
    push Not
    refine ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide, rfl, fun k hk0 hk2 ↦ ?_⟩
    fin_cases k
    · exact absurd hk0 (by decide)
    · rw [SimpleGraph.pathGraph_adj]
      decide
    · exact absurd hk2 (by decide)
  have hred020 : cs.IsReduced ([0, 2, 0] : List (Fin 3)) := by
    rw [isReduced_iff_isTitsReduced cs hM, hG, isTitsReduced_iff]
    intro i j hij heq
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide) | exact absurd heq (by decide)
      | exact ⟨⟨1, by decide⟩, by decide, by decide, by rw [SimpleGraph.pathGraph_adj]; decide⟩
  have hcent : Subgroup.centralizer {wPal} = Subgroup.zpowers wPal := by
    rw [hwPal_eq]
    exact UniversalCoxeterWord.centralizer_conj_of_eq_zpowers _ _
  exact ⟨UniversalCoxeterWord.index_parityKer_of_nonempty ⟨0⟩,
    UniversalCoxeterWord.parityKer_fin_succ_mulEquiv_freeGroup 2, hord, hwPal_eq, hcent,
    UniversalCoxeterWord.not_isOfFinOrder_of_isCyclicallyReduced_two_le hwInf_cyc hwInf_len2,
    by rw [UniversalCoxeterWord.length_pow_of_isCyclicallyReduced hwInf_cyc hwInf_len2 2]
       change 2 * (([0, 1, 2] : List (Fin 3)).coxeterReduce).length = 6
       decide,
    ⟨M, hM, hG, hnot_red, hred020⟩⟩

-- Hypothesis-sharpness witness contrasting the universal Coxeter group on `Fin 2` with the
-- complete right-angled Coxeter quotient `W(K₂)`: `[0, 1, 0, 1]` has infinite order and length 4
-- in `UniversalCoxeterWord (Fin 2)` yet maps to `1` under `universalToRACG`.
example :
    let w := UniversalCoxeterWord.ofList ([0, 1, 0, 1] : List (Fin 2))
    ¬ IsOfFinOrder w ∧ w.length = 4 ∧
      ∃ M : CoxeterMatrix (Fin 2),
        (∀ i j : Fin 2, i ≠ j → M i j = 2 ∨ M i j = 0) ∧
        racgCommGraph M = ⊤ ∧
        universalToRACG M.toCoxeterSystem w = 1 := by
  let w := UniversalCoxeterWord.ofList ([0, 1, 0, 1] : List (Fin 2))
  let M := mkRightAngledMatrix (⊤ : SimpleGraph (Fin 2))
  let cs := M.toCoxeterSystem
  have hcyc : w.IsCyclicallyReduced :=
    UniversalCoxeterWord.isCyclicallyReduced_of_head_ne_getLast (by intro h; revert h; decide)
      (by decide)
  have hlen : w.length = 4 := by
    change (([0, 1, 0, 1] : List (Fin 2)).coxeterReduce).length = 4
    decide
  have hw_prod : w = UniversalCoxeterWord.of 0 * UniversalCoxeterWord.of 1 *
      UniversalCoxeterWord.of 0 * UniversalCoxeterWord.of 1 := by
    apply UniversalCoxeterWord.ext
    simp only [w, UniversalCoxeterWord.toList_ofList, UniversalCoxeterWord.toList_mul,
      UniversalCoxeterWord.toList_of]
    decide
  have hcomm : Commute (cs.simple 0) (cs.simple 1) :=
    cs.commute_simple_of_eq_two (mkRightAngledMatrix_of_adj (⊤ : SimpleGraph (Fin 2)) (by decide))
  have hquot1 : universalToRACG cs w = 1 := by
    rw [hw_prod, map_mul, map_mul, map_mul, universalToRACG_of, universalToRACG_of, hcomm.eq,
      mul_assoc (cs.simple 1), cs.simple_mul_simple_self, mul_one, cs.simple_mul_simple_self]
  exact ⟨UniversalCoxeterWord.not_isOfFinOrder_of_isCyclicallyReduced_two_le hcyc
    (by rw [hlen]; decide), hlen,
    ⟨M, mkRightAngledMatrix_isRightAngled ⊤, racgCommGraph_mkRightAngledMatrix ⊤, hquot1⟩⟩

end Witnesses

end PaperLib.GroupTheory.Artin
