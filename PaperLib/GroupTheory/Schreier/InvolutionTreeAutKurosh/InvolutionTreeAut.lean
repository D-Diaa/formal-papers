/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Hyperbolic.InvolutionCayleyTreeGeod.CayleyTreeGeodesic
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.Tactic.Group

/-!
# Involution Cayley Tree Automorphisms, Portraits, and Bipartite Action

This module develops the automorphism-group structure and bipartite action of the universal
Coxeter group `W_I = UniversalCoxeterWord I` on its `|I|`-regular edge-colored involution
Cayley tree `T_I = involutionCayleyGraph I` inside
`namespace PaperLib.GroupTheory.InvolutionCoxeterTree`:

1. **Automorphism rigidity, semidirect product, and Burger–Mozes local-action portraits**:
   - `involutionTreeAutGroup I` realizes `Aut(T_I)` as a subgroup of
     `Equiv.Perm (UniversalCoxeterWord I)` canonically equivalent to
     `involutionCayleyGraph I ≃g involutionCayleyGraph I` via `involutionTreeAutGroupEquiv I`.
   - `edgeColorPreservingAut_eq_leftTranslation` proves that the subgroup of edge-color-preserving
     tree automorphisms is canonically isomorphic to `UniversalCoxeterWord I` via left translations.
   - `colorPermutingAutSemidirectEquiv` identifies the global color-permuting automorphism subgroup
     with the semidirect product `W_I ⋊ Sym(I)`.
   - `autTreePortraitEquiv` parameterizes arbitrary tree automorphisms `φ : Aut(T_I)` by pairs
     `(φ 1, π)` where `π : W_I → Equiv.Perm I` satisfies the involution compatibility condition
     `π (x * of i) i = π x i`.
2. **Edge-inversion-free bipartite action of `parityKer I`**: proves that every element of the
   even-parity index-`2` kernel `parityKer I` acts without inverting any edge of `T_I`.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.GroupTheory.InvolutionCoxeterTree.involutionTreeAutGroup`: subgroup of
  `Equiv.Perm (UniversalCoxeterWord I)` consisting of graph automorphisms of `T_I`.
* `PaperLib.GroupTheory.InvolutionCoxeterTree.involutionTreeAutGroupEquiv`: canonical bijection
  between `involutionTreeAutGroup I` and `involutionCayleyGraph I ≃g involutionCayleyGraph I`.
* `PaperLib.GroupTheory.InvolutionCoxeterTree.IsEdgeColorPreserving`,
  `PaperLib.GroupTheory.InvolutionCoxeterTree.edgeColorPreservingAut`,
  `PaperLib.GroupTheory.InvolutionCoxeterTree.leftTranslationAutHom`: edge-color-preserving tree
  automorphisms and left-translation homomorphism `W_I →* Aut(T_I)`.
* `PaperLib.GroupTheory.InvolutionCoxeterTree.permColorAut`,
  `PaperLib.GroupTheory.InvolutionCoxeterTree.permColorMulAut`,
  `PaperLib.GroupTheory.InvolutionCoxeterTree.colorPermutingAut`: color-permuting automorphisms of
  `W_I` and `T_I`.
* `PaperLib.GroupTheory.InvolutionCoxeterTree.localAction`,
  `PaperLib.GroupTheory.InvolutionCoxeterTree.InvolutionTreePortrait`: local star permutation
  induced by a tree automorphism and compatible portrait type.

## Main results

* `PaperLib.GroupTheory.InvolutionCoxeterTree.isEdgeColorPreserving_iff_edgeColor`: edge-color
  preservation in terms of canonical edge colors.
* `PaperLib.GroupTheory.InvolutionCoxeterTree.eq_leftTranslationAut_of_isEdgeColorPreserving`,
  `PaperLib.GroupTheory.InvolutionCoxeterTree.edgeColorPreservingAut_eq_leftTranslation`:
  rigidity of edge-color-preserving automorphisms as left translations.
* `PaperLib.GroupTheory.InvolutionCoxeterTree.colorPermutingAutSemidirectEquiv`: canonical group
  isomorphism `W_I ⋊ Sym(I) ≃* colorPermutingAut I`.
* `PaperLib.GroupTheory.InvolutionCoxeterTree.localAction_spec`,
  `PaperLib.GroupTheory.InvolutionCoxeterTree.localAction_involution_compat`,
  `PaperLib.GroupTheory.InvolutionCoxeterTree.autTreePortraitEquiv`: local-action portrait
  bijection parameterizing `Aut(T_I)`.
* `PaperLib.GroupTheory.InvolutionCoxeterTree.parityKer_no_edge_inversion`,
  `PaperLib.GroupTheory.InvolutionCoxeterTree.parityKer_acts_freely_no_inversions`: free and
  edge-inversion-free action of `parityKer I` on `T_I`.

## References

* [N. Bourbaki, *Lie groups and Lie algebras. Chapters 4–6*][bourbaki1968] (2002),
  Springer-Verlag, Berlin, Ch. IV, §1, ISBN 3-540-42650-7, MR1890629.
* [A. Björner and F. Brenti, *Combinatorics of Coxeter groups*][bjorner2005] (2005),
  Graduate Texts in Mathematics 231, Springer, New York, Ch. 1, ISBN 3-540-44238-3, MR2133266.
* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature* (1999),
  Springer-Verlag, Berlin, Part I, Ch. I.1, ISBN 978-3-540-64324-1.
* J.-P. Serre, *Trees* (1980), Springer-Verlag, Berlin–New York, Ch. I, §§2–3, 6.
* M. Burger and S. Mozes, *Groups acting on trees: from local to global structure* (2000),
  Publ. Math. Inst. Hautes Études Sci. 92, §3.2.

## Tags

Coxeter group, Cayley tree, tree automorphism, local action, semidirect product, bipartite action
-/

public section

open GroupTheory.InvolutionCoxeterTree
open GroupTheory.InvolutionCoxeterTree.UniversalCoxeterWord

namespace PaperLib.GroupTheory.InvolutionCoxeterTree

universe u

private lemma eq_of_map_one_of_step {I : Type u} {α : Type*}
    (f g : UniversalCoxeterWord I → α)
    (h1 : f 1 = g 1)
    (hstep : ∀ x i, f x = g x → f (x * of i) = g (x * of i))
    (x : UniversalCoxeterWord I) : f x = g x := by
  suffices H : ∀ ω : List I, f (ω.map of).prod = g (ω.map of).prod by
    rw [← prod_map_of_toList x]
    exact H x.toList
  intro ω
  induction ω using List.reverseRecOn with
  | nil => simpa using h1
  | append_singleton l a ih =>
    simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
    exact hstep (l.map of).prod a ih

/-! ### 1. Tree Automorphisms, Color-Preserving Rigidity, Semidirect Product, and Portraits -/

section TreeAutomorphisms

/-- Subgroup of `Equiv.Perm (UniversalCoxeterWord I)` consisting of graph automorphisms of the
involution Cayley tree `T_I = involutionCayleyGraph I`. -/
def involutionTreeAutGroup (I : Type u) : Subgroup (Equiv.Perm (UniversalCoxeterWord I)) where
  carrier := {φ | ∀ x y, (involutionCayleyGraph I).Adj (φ x) (φ y) ↔
    (involutionCayleyGraph I).Adj x y}
  mul_mem' {φ ψ} hφ hψ x y := (hφ (ψ x) (ψ y)).trans (hψ x y)
  one_mem' _ _ := Iff.rfl
  inv_mem' {φ} hφ x y := by
    have h := (hφ (φ.symm x) (φ.symm y)).symm
    simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using h

/-- Membership characterization for `involutionTreeAutGroup I`. -/
theorem mem_involutionTreeAutGroup_iff {I : Type u}
    {φ : Equiv.Perm (UniversalCoxeterWord I)} :
    φ ∈ involutionTreeAutGroup I ↔
      ∀ x y, (involutionCayleyGraph I).Adj (φ x) (φ y) ↔
        (involutionCayleyGraph I).Adj x y := Iff.rfl

/-- Graph automorphisms in `involutionTreeAutGroup I` preserve and reflect adjacency. -/
theorem involutionTreeAutGroup_map_adj_iff {I : Type u} (φ : involutionTreeAutGroup I)
    (x y : UniversalCoxeterWord I) :
    (involutionCayleyGraph I).Adj
        ((φ : Equiv.Perm (UniversalCoxeterWord I)) x)
        ((φ : Equiv.Perm (UniversalCoxeterWord I)) y) ↔
      (involutionCayleyGraph I).Adj x y :=
  φ.2 x y

/-- Canonical bijection between `involutionTreeAutGroup I` and `involutionCayleyGraph I ≃g
involutionCayleyGraph I`. -/
def involutionTreeAutGroupEquiv (I : Type u) :
    involutionTreeAutGroup I ≃ (involutionCayleyGraph I ≃g involutionCayleyGraph I) where
  toFun φ := ⟨φ.1, fun {x y} ↦ φ.2 x y⟩
  invFun φ := ⟨φ.toEquiv, fun _ _ ↦ φ.map_rel_iff'⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Vertex evaluation of the graph automorphism `involutionTreeAutGroupEquiv I φ`. -/
@[simp]
theorem involutionTreeAutGroupEquiv_apply {I : Type u} (φ : involutionTreeAutGroup I)
    (x : UniversalCoxeterWord I) :
    involutionTreeAutGroupEquiv I φ x = (φ : Equiv.Perm (UniversalCoxeterWord I)) x := by rfl

/-- Vertex evaluation of `(involutionTreeAutGroupEquiv I).symm ψ`. -/
@[simp]
theorem involutionTreeAutGroupEquiv_symm_apply {I : Type u}
    (ψ : involutionCayleyGraph I ≃g involutionCayleyGraph I) (x : UniversalCoxeterWord I) :
    ((involutionTreeAutGroupEquiv I).symm ψ : Equiv.Perm (UniversalCoxeterWord I)) x = ψ x := by
  rfl

/-- Predicate that a graph automorphism of `T_I` preserves every edge color `i : I`. -/
def IsEdgeColorPreserving {I : Type u}
    (φ : involutionCayleyGraph I ≃g involutionCayleyGraph I) : Prop :=
  ∀ (x : UniversalCoxeterWord I) (i : I), φ (x * of i) = φ x * of i

/-- Definitional unfolding of `IsEdgeColorPreserving`. -/
theorem isEdgeColorPreserving_def {I : Type u}
    (φ : involutionCayleyGraph I ≃g involutionCayleyGraph I) :
    IsEdgeColorPreserving φ ↔
      ∀ (x : UniversalCoxeterWord I) (i : I), φ (x * of i) = φ x * of i := Iff.rfl

/-- An edge-color-preserving automorphism commutes with right multiplication by any generator
`of i`. -/
theorem IsEdgeColorPreserving.map_mul_of {I : Type u}
    {φ : involutionCayleyGraph I ≃g involutionCayleyGraph I}
    (hφ : IsEdgeColorPreserving φ) (x : UniversalCoxeterWord I) (i : I) :
    φ (x * of i) = φ x * of i :=
  hφ x i

/-- The identity automorphism of `T_I` preserves edge colors. -/
theorem isEdgeColorPreserving_refl (I : Type u) :
    IsEdgeColorPreserving (SimpleGraph.Iso.refl (G := involutionCayleyGraph I)) :=
  fun _ _ ↦ rfl

/-- Every left translation `leftTranslationAut g` preserves edge colors. -/
theorem isEdgeColorPreserving_leftTranslationAut {I : Type u} (g : UniversalCoxeterWord I) :
    IsEdgeColorPreserving (leftTranslationAut g) := fun x i ↦ by
  rw [leftTranslationAut_apply, leftTranslationAut_apply, mul_assoc]

/-- The inverse of an edge-color-preserving automorphism preserves edge colors. -/
theorem IsEdgeColorPreserving.symm {I : Type u}
    {φ : involutionCayleyGraph I ≃g involutionCayleyGraph I} (hφ : IsEdgeColorPreserving φ) :
    IsEdgeColorPreserving φ.symm := fun x i ↦ by
  apply φ.injective
  rw [φ.apply_symm_apply, hφ (φ.symm x) i, φ.apply_symm_apply]

/-- Composition of edge-color-preserving automorphisms preserves edge colors. -/
theorem IsEdgeColorPreserving.comp {I : Type u}
    {ψ φ : involutionCayleyGraph I ≃g involutionCayleyGraph I}
    (hψ : IsEdgeColorPreserving ψ) (hφ : IsEdgeColorPreserving φ) :
    IsEdgeColorPreserving (ψ.comp φ) := fun x i ↦ by
  change ψ (φ (x * of i)) = ψ (φ x) * of i
  rw [hφ x i, hψ (φ x) i]

/-- A graph automorphism of `T_I` is edge-color preserving iff it preserves the canonical edge
color of every adjacent pair. -/
theorem isEdgeColorPreserving_iff_edgeColor {I : Type u}
    (φ : involutionCayleyGraph I ≃g involutionCayleyGraph I) :
    IsEdgeColorPreserving φ ↔
      ∀ {x y : UniversalCoxeterWord I} (h : (involutionCayleyGraph I).Adj x y),
        involutionCayleyEdgeColor (φ.map_rel_iff.mpr h) = involutionCayleyEdgeColor h := by
  refine ⟨fun hφ x y h ↦ ?_, fun hcol x i ↦ ?_⟩
  · have hy := involutionCayleyEdgeColor_spec h
    have hφy : φ y = φ x * of (involutionCayleyEdgeColor h) := by
      calc φ y = φ (x * of (involutionCayleyEdgeColor h)) := congrArg φ hy
        _ = φ x * of (involutionCayleyEdgeColor h) := hφ x _
    exact involutionCayleyGraph_edgeColor_unique (involutionCayleyEdgeColor_spec _) hφy
  · have h : (involutionCayleyGraph I).Adj x (x * of i) := involutionCayleyGraph_adj_of x i
    have hspec := involutionCayleyEdgeColor_spec (φ.map_rel_iff.mpr h)
    rw [hcol h, involutionCayleyEdgeColor_eq_of] at hspec
    exact hspec

/-- Subgroup of `involutionTreeAutGroup I` consisting of edge-color-preserving automorphisms. -/
def edgeColorPreservingAut (I : Type u) : Subgroup (involutionTreeAutGroup I) where
  carrier := {φ | IsEdgeColorPreserving (involutionTreeAutGroupEquiv I φ)}
  mul_mem' {_ _} hφ hψ := IsEdgeColorPreserving.comp hφ hψ
  one_mem' := isEdgeColorPreserving_refl I
  inv_mem' {_} hφ := IsEdgeColorPreserving.symm hφ

/-- Membership characterization for `edgeColorPreservingAut I`. -/
@[simp]
theorem mem_edgeColorPreservingAut_iff {I : Type u} {φ : involutionTreeAutGroup I} :
    φ ∈ edgeColorPreservingAut I ↔
      IsEdgeColorPreserving (involutionTreeAutGroupEquiv I φ) := by rfl

/-- Left translation as a group homomorphism `W_I →* involutionTreeAutGroup I`. -/
noncomputable def leftTranslationAutHom (I : Type u) :
    UniversalCoxeterWord I →* involutionTreeAutGroup I where
  toFun g := ⟨(leftTranslationAut g).toEquiv, fun _ _ ↦ (leftTranslationAut g).map_rel_iff'⟩
  map_one' := Subtype.ext (Equiv.ext fun x ↦ by
    change leftTranslationAut (1 : UniversalCoxeterWord I) x = x
    rw [leftTranslationAut_apply, one_mul])
  map_mul' g h := Subtype.ext (Equiv.ext fun x ↦ by
    change leftTranslationAut (g * h) x = leftTranslationAut g (leftTranslationAut h x)
    rw [leftTranslationAut_apply, leftTranslationAut_apply, leftTranslationAut_apply, mul_assoc])

/-- Pointwise action of `leftTranslationAutHom I g` on a vertex `x`. -/
@[simp]
theorem leftTranslationAutHom_apply {I : Type u} (g x : UniversalCoxeterWord I) :
    (leftTranslationAutHom I g : Equiv.Perm (UniversalCoxeterWord I)) x = g * x := by
  change leftTranslationAut g x = g * x
  exact leftTranslationAut_apply g x

/-- Left translation `leftTranslationAutHom I` is injective. -/
theorem leftTranslationAutHom_injective (I : Type u) :
    Function.Injective (leftTranslationAutHom I) := by
  intro g h hgh
  have h1 := congrArg (fun φ : involutionTreeAutGroup I ↦
    (φ : Equiv.Perm (UniversalCoxeterWord I)) 1) hgh
  simpa using h1

/-- Every left translation lies in `edgeColorPreservingAut I`. -/
theorem leftTranslationAutHom_mem_edgeColorPreservingAut {I : Type u}
    (g : UniversalCoxeterWord I) :
    leftTranslationAutHom I g ∈ edgeColorPreservingAut I :=
  isEdgeColorPreserving_leftTranslationAut g

/-- Every edge-color-preserving automorphism of `involutionCayleyGraph I` coincides with left
translation by `φ 1`. -/
theorem eq_leftTranslationAut_of_isEdgeColorPreserving {I : Type u}
    {φ : involutionCayleyGraph I ≃g involutionCayleyGraph I} (hφ : IsEdgeColorPreserving φ) :
    φ = leftTranslationAut (φ 1) := by
  apply RelIso.ext
  exact eq_of_map_one_of_step φ (leftTranslationAut (φ 1)) (by simp) (fun w i ih ↦ by
    rw [hφ w i, ih, leftTranslationAut_apply, leftTranslationAut_apply, mul_assoc])

/-- **Color-Preserving Automorphism Rigidity Theorem**: the subgroup of edge-color-preserving
automorphisms of `involutionCayleyGraph I` is canonically isomorphic to `UniversalCoxeterWord I`
via left translations, and a graph automorphism `φ` preserves edge colors iff it is a unique left
translation `leftTranslationAut g`. -/
theorem edgeColorPreservingAut_eq_leftTranslation (I : Type u) :
    Nonempty (UniversalCoxeterWord I ≃* edgeColorPreservingAut I) ∧
      (∀ φ : involutionCayleyGraph I ≃g involutionCayleyGraph I,
        IsEdgeColorPreserving φ ↔ ∃! g : UniversalCoxeterWord I, φ = leftTranslationAut g) := by
  let e : UniversalCoxeterWord I ≃* edgeColorPreservingAut I :=
    { toFun := fun g ↦ ⟨leftTranslationAutHom I g,
        leftTranslationAutHom_mem_edgeColorPreservingAut g⟩
      invFun := fun φ ↦ φ.1.1 1
      left_inv := fun g ↦ by simp
      right_inv := fun φ ↦ by
        apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x
        have h := congrArg (fun ψ : involutionCayleyGraph I ≃g involutionCayleyGraph I ↦ ψ x)
          (eq_leftTranslationAut_of_isEdgeColorPreserving φ.2)
        exact h.symm
      map_mul' := fun g h ↦ Subtype.ext (map_mul (leftTranslationAutHom I) g h) }
  refine ⟨⟨e⟩, fun φ ↦ ⟨fun hφ ↦ ⟨φ 1, eq_leftTranslationAut_of_isEdgeColorPreserving hφ, ?_⟩, ?_⟩⟩
  · intro g hg
    have h1 := congrArg (fun ψ : involutionCayleyGraph I ≃g involutionCayleyGraph I ↦ ψ 1) hg
    simpa [leftTranslationAut_apply] using h1.symm
  · rintro ⟨g, rfl, _⟩
    exact isEdgeColorPreserving_leftTranslationAut g

private noncomputable def wordCongr {A B : Type*} (e : A ≃ B) :
    UniversalCoxeterWord A ≃* UniversalCoxeterWord B :=
  let fwd := UniversalCoxeterWord.lift (fun a ↦ of (e a)) (fun a ↦ of_mul_self (e a))
  let bwd := UniversalCoxeterWord.lift (fun b ↦ of (e.symm b)) (fun b ↦ of_mul_self (e.symm b))
  MonoidHom.toMulEquiv fwd bwd
    (UniversalCoxeterWord.hom_ext fun a ↦ by
      simp [fwd, bwd])
    (UniversalCoxeterWord.hom_ext fun b ↦ by
      simp [fwd, bwd])

/-- Automorphism of `UniversalCoxeterWord I` induced by a permutation `σ : Equiv.Perm I` of the
generating involutions. -/
noncomputable def permColorAut {I : Type u} (σ : Equiv.Perm I) :
    UniversalCoxeterWord I ≃* UniversalCoxeterWord I := wordCongr σ

/-- Generator evaluation of `permColorAut σ` on `of i`. -/
@[simp, grind =] theorem permColorAut_of {I : Type u} (σ : Equiv.Perm I) (i : I) :
    permColorAut σ (of i) = of (σ i) := by
  change UniversalCoxeterWord.lift (fun i ↦ of (σ i)) (fun i ↦ of_mul_self (σ i)) (of i) =
    of (σ i)
  rw [UniversalCoxeterWord.lift_of]

/-- Underlying homomorphism of `permColorAut σ` in terms of `UniversalCoxeterWord.lift`. -/
theorem permColorAut_toMonoidHom {I : Type u} (σ : Equiv.Perm I) :
    (permColorAut σ : UniversalCoxeterWord I →* UniversalCoxeterWord I) =
      UniversalCoxeterWord.lift (fun i ↦ of (σ i)) (fun i ↦ of_mul_self (σ i)) :=
  UniversalCoxeterWord.hom_ext fun i ↦ by simp

/-- Word evaluation formula for `permColorAut σ`. -/
theorem permColorAut_apply {I : Type u} (σ : Equiv.Perm I) (w : UniversalCoxeterWord I) :
    permColorAut σ w = (w.toList.map (fun i ↦ of (σ i))).prod := by
  change (permColorAut σ : UniversalCoxeterWord I →* UniversalCoxeterWord I) w = _
  rw [permColorAut_toMonoidHom, lift_apply]

/-- Applying `permColorAut` to the identity permutation yields the identity automorphism. -/
@[simp]
theorem permColorAut_one {I : Type u} :
    permColorAut (1 : Equiv.Perm I) = MulEquiv.refl (UniversalCoxeterWord I) := by
  apply MulEquiv.toMonoidHom_injective
  exact UniversalCoxeterWord.hom_ext fun i ↦ by simp

/-- `permColorAut` reverses order under `MulEquiv.trans` because `Equiv.Perm` acts on the left. -/
theorem permColorAut_mul {I : Type u} (σ τ : Equiv.Perm I) :
    permColorAut (σ * τ) = (permColorAut τ).trans (permColorAut σ) := by
  apply MulEquiv.toMonoidHom_injective
  exact UniversalCoxeterWord.hom_ext fun i ↦ by simp

/-- Pointwise composition law for `permColorAut (σ * τ)`. -/
theorem permColorAut_mul_apply {I : Type u} (σ τ : Equiv.Perm I) (w : UniversalCoxeterWord I) :
    permColorAut (σ * τ) w = permColorAut σ (permColorAut τ w) := by
  rw [permColorAut_mul, MulEquiv.trans_apply]

/-- The inverse of `permColorAut σ` is `permColorAut σ⁻¹`. -/
@[simp]
theorem permColorAut_symm {I : Type u} (σ : Equiv.Perm I) :
    (permColorAut σ).symm = permColorAut σ⁻¹ := by
  apply MulEquiv.ext
  intro w
  apply (permColorAut σ).injective
  rw [MulEquiv.apply_symm_apply, ← permColorAut_mul_apply, mul_inv_cancel, permColorAut_one,
    MulEquiv.refl_apply]

/-- Underlying reduced list of `permColorAut σ w`. -/
@[simp, grind =]
theorem toList_permColorAut {I : Type u} (σ : Equiv.Perm I) (w : UniversalCoxeterWord I) :
    (permColorAut σ w).toList = w.toList.map σ := by
  have hchain : (w.toList.map σ).IsChain (· ≠ ·) :=
    List.isChain_map_of_isChain σ (fun _ _ h ↦ σ.injective.ne h) w.isChain
  have hprod : (⟨w.toList.map σ, hchain⟩ : UniversalCoxeterWord I) = permColorAut σ w := by
    rw [← prod_map_of_toList ⟨w.toList.map σ, hchain⟩, permColorAut_apply, List.map_map]
    rfl
  exact (congrArg toList hprod).symm

/-- `permColorAut σ` preserves reduced word length. -/
@[simp]
theorem length_permColorAut {I : Type u} (σ : Equiv.Perm I) (w : UniversalCoxeterWord I) :
    (permColorAut σ w).length = w.length := by
  simp [length_def]

/-- Action homomorphism `Equiv.Perm I →* MulAut (UniversalCoxeterWord I)` by permuting colors. -/
noncomputable def permColorMulAut (I : Type u) :
    Equiv.Perm I →* MulAut (UniversalCoxeterWord I) where
  toFun := permColorAut
  map_one' := permColorAut_one
  map_mul' := permColorAut_mul

/-- Evaluation of `permColorMulAut I` at a color permutation `σ`. -/
@[simp]
theorem permColorMulAut_apply {I : Type u} (σ : Equiv.Perm I) :
    permColorMulAut I σ = permColorAut σ := by rfl

/-- Subgroup of `involutionTreeAutGroup I` consisting of automorphisms that induce a global
permutation `σ : Equiv.Perm I` on edge colors. -/
def colorPermutingAut (I : Type u) : Subgroup (involutionTreeAutGroup I) where
  carrier := {φ | ∃ σ : Equiv.Perm I, ∀ (x : UniversalCoxeterWord I) (i : I),
    φ.1 (x * of i) = φ.1 x * of (σ i)}
  mul_mem' {φ ψ} := by
    rintro ⟨σ, hσ⟩ ⟨τ, hτ⟩
    exact ⟨σ * τ, fun x i ↦ by
      change φ.1 (ψ.1 (x * of i)) = _
      rw [hτ x i, hσ (ψ.1 x) (τ i)]
      rfl⟩
  one_mem' := ⟨1, fun _ _ ↦ rfl⟩
  inv_mem' {φ} := by
    rintro ⟨σ, hσ⟩
    refine ⟨σ⁻¹, fun x i ↦ ?_⟩
    change φ.1.symm (x * of i) = φ.1.symm x * of (σ.symm i)
    apply φ.1.injective
    rw [Equiv.apply_symm_apply, hσ (φ.1.symm x) (σ.symm i), Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]

/-- Membership characterization for `colorPermutingAut I`. -/
theorem mem_colorPermutingAut_iff {I : Type u} {φ : involutionTreeAutGroup I} :
    φ ∈ colorPermutingAut I ↔
      ∃ σ : Equiv.Perm I, ∀ (x : UniversalCoxeterWord I) (i : I),
        (φ : Equiv.Perm (UniversalCoxeterWord I)) (x * of i) =
          (φ : Equiv.Perm (UniversalCoxeterWord I)) x * of (σ i) := Iff.rfl

/-- Every edge-color-preserving automorphism belongs to `colorPermutingAut I`. -/
theorem edgeColorPreservingAut_le_colorPermutingAut (I : Type u) :
    edgeColorPreservingAut I ≤ colorPermutingAut I :=
  fun _ hφ ↦ ⟨1, fun x i ↦ hφ x i⟩

/-- Every left translation belongs to `colorPermutingAut I`. -/
theorem leftTranslationAutHom_mem_colorPermutingAut {I : Type u} (g : UniversalCoxeterWord I) :
    leftTranslationAutHom I g ∈ colorPermutingAut I :=
  edgeColorPreservingAut_le_colorPermutingAut I (leftTranslationAutHom_mem_edgeColorPreservingAut g)

private noncomputable def colorPermutingAutOfPair {I : Type u}
    (p : SemidirectProduct (UniversalCoxeterWord I) (Equiv.Perm I) (permColorMulAut I)) :
    colorPermutingAut I :=
  ⟨⟨{ toFun := fun x ↦ p.left * permColorAut p.right x
      invFun := fun x ↦ permColorAut p.right⁻¹ (p.left⁻¹ * x)
      left_inv := fun x ↦ by
        simp [← mul_assoc, ← permColorAut_mul_apply]
      right_inv := fun x ↦ by
        simp only [← permColorAut_mul_apply, mul_inv_cancel, permColorAut_one,
          MulEquiv.refl_apply]
        group },
    fun x y ↦ by
      simp only [Equiv.coe_fn_mk, involutionCayleyGraph_adj]
      refine ⟨fun ⟨i, hi⟩ ↦ ⟨p.right.symm i, ?_⟩, fun ⟨i, hi⟩ ↦ ⟨p.right i, ?_⟩⟩
      · apply (permColorAut p.right).injective
        rw [map_mul, permColorAut_of, Equiv.apply_symm_apply]
        exact mul_left_cancel (a := p.left) (by simpa [mul_assoc] using hi)
      · rw [hi, map_mul, permColorAut_of, mul_assoc]⟩,
  ⟨p.right, fun x i ↦ by
    change p.left * permColorAut p.right (x * of i) =
      (p.left * permColorAut p.right x) * of (p.right i)
    rw [map_mul, permColorAut_of, mul_assoc]⟩⟩

/-- Canonical isomorphism `W_I ⋊ Sym(I) ≃* colorPermutingAut I` identifying global color-permuting
tree automorphisms with the semidirect product of left translations by color permutations. -/
noncomputable def colorPermutingAutSemidirectEquiv (I : Type u) :
    SemidirectProduct (UniversalCoxeterWord I) (Equiv.Perm I) (permColorMulAut I) ≃*
      colorPermutingAut I := by
  -- Step 1: Assemble the group homomorphism from `W_I ⋊ Sym(I)` into `colorPermutingAut I`.
  let toAut : SemidirectProduct (UniversalCoxeterWord I) (Equiv.Perm I) (permColorMulAut I) →*
      colorPermutingAut I :=
    { toFun := colorPermutingAutOfPair
      map_one' := by
        apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x
        change (1 : UniversalCoxeterWord I) * permColorAut 1 x = x
        simp
      map_mul' := fun p q ↦ by
        apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x
        change p.left * permColorAut p.right q.left * permColorAut (p.right * q.right) x =
          p.left * permColorAut p.right (q.left * permColorAut q.right x)
        rw [permColorAut_mul_apply, map_mul, mul_assoc] }
  -- Step 2: Verify injectivity by evaluating at `1` and generators `of i`, and surjectivity by
  -- generator induction.
  refine MulEquiv.ofBijective toAut ⟨?_, ?_⟩
  · intro p q hpq
    have hval : ∀ x, p.left * permColorAut p.right x = q.left * permColorAut q.right x := fun x ↦
      congrArg (fun φ : colorPermutingAut I ↦ φ.1.1 x) hpq
    have hleft : p.left = q.left := by simpa using hval 1
    have hright : p.right = q.right := by
      ext i
      have hi := hval (of i)
      rw [hleft, permColorAut_of, permColorAut_of] at hi
      exact of_injective (mul_left_cancel hi)
    exact SemidirectProduct.ext hleft hright
  · intro φ
    obtain ⟨σ, hσ⟩ := φ.2
    refine ⟨⟨φ.1.1 1, σ⟩, ?_⟩
    apply Subtype.ext; apply Subtype.ext; apply Equiv.ext
    refine eq_of_map_one_of_step
      (fun x ↦ (colorPermutingAutOfPair ⟨φ.1.1 1, σ⟩).1.1 x) (fun x ↦ φ.1.1 x)
      (by change φ.1.1 1 * permColorAut σ 1 = φ.1.1 1; simp) (fun x i ih ↦ ?_)
    change φ.1.1 1 * permColorAut σ (x * of i) = φ.1.1 (x * of i)
    have ih' : φ.1.1 1 * permColorAut σ x = φ.1.1 x := ih
    rw [map_mul, permColorAut_of, ← mul_assoc, ih', hσ]

/-- Pointwise vertex action of `colorPermutingAutSemidirectEquiv I p` on `x`. -/
@[simp]
theorem colorPermutingAutSemidirectEquiv_apply {I : Type u}
    (p : SemidirectProduct (UniversalCoxeterWord I) (Equiv.Perm I) (permColorMulAut I))
    (x : UniversalCoxeterWord I) :
    ((colorPermutingAutSemidirectEquiv I p : involutionTreeAutGroup I) :
      Equiv.Perm (UniversalCoxeterWord I)) x = p.left * permColorAut p.right x := by rfl

/-- Left semidirect component of `(colorPermutingAutSemidirectEquiv I).symm φ` equals `φ 1`. -/
@[simp]
theorem colorPermutingAutSemidirectEquiv_symm_left {I : Type u} (φ : colorPermutingAut I) :
    ((colorPermutingAutSemidirectEquiv I).symm φ).left =
      ((φ : involutionTreeAutGroup I) : Equiv.Perm (UniversalCoxeterWord I)) 1 := by
  have h := congrArg (fun ψ : colorPermutingAut I ↦
    ((ψ : involutionTreeAutGroup I) : Equiv.Perm (UniversalCoxeterWord I)) 1)
    ((colorPermutingAutSemidirectEquiv I).apply_symm_apply φ)
  rw [colorPermutingAutSemidirectEquiv_apply, map_one, mul_one] at h
  exact h

private lemma localAction_aux_left_inv {I : Type u}
    (φ : involutionCayleyGraph I ≃g involutionCayleyGraph I)
    (x : UniversalCoxeterWord I) (i : I) :
    involutionCayleyEdgeColor (φ.symm.map_rel_iff.mpr (involutionCayleyGraph_adj_of (φ x)
      (involutionCayleyEdgeColor (φ.map_rel_iff.mpr (involutionCayleyGraph_adj_of x i))))) =
      i := by
  set c₁ := involutionCayleyEdgeColor (φ.map_rel_iff.mpr (involutionCayleyGraph_adj_of x i))
  set c₂ := involutionCayleyEdgeColor
    (φ.symm.map_rel_iff.mpr (involutionCayleyGraph_adj_of (φ x) c₁))
  have h1 : φ (x * of i) = φ x * of c₁ :=
    involutionCayleyEdgeColor_spec (φ.map_rel_iff.mpr (involutionCayleyGraph_adj_of x i))
  have h2 : φ.symm (φ x * of c₁) = φ.symm (φ x) * of c₂ :=
    involutionCayleyEdgeColor_spec
      (φ.symm.map_rel_iff.mpr (involutionCayleyGraph_adj_of (φ x) c₁))
  have h3 : φ.symm (φ x * of c₁) = x * of i := by rw [← h1, φ.symm_apply_apply]
  rw [φ.symm_apply_apply] at h2
  exact involutionCayleyGraph_edgeColor_unique (h3.symm.trans h2) rfl

/-- Local permutation `π_x ∈ Sym(I)` induced by a tree automorphism `φ : Aut(T_I)` on the star of
vertex `x`: `φ (x * of i) = φ x * of (localAction φ x i)`. -/
noncomputable def localAction {I : Type u}
    (φ : involutionCayleyGraph I ≃g involutionCayleyGraph I) (x : UniversalCoxeterWord I) :
    Equiv.Perm I where
  toFun i := involutionCayleyEdgeColor (φ.map_rel_iff.mpr (involutionCayleyGraph_adj_of x i))
  invFun j := involutionCayleyEdgeColor
    (φ.symm.map_rel_iff.mpr (involutionCayleyGraph_adj_of (φ x) j))
  left_inv i := localAction_aux_left_inv φ x i
  right_inv j := by
    simpa [φ.apply_symm_apply] using localAction_aux_left_inv φ.symm (φ x) j

/-- Defining star-action equation `φ (x * of i) = φ x * of (localAction φ x i)`. -/
theorem localAction_spec {I : Type u}
    (φ : involutionCayleyGraph I ≃g involutionCayleyGraph I) (x : UniversalCoxeterWord I) (i : I) :
    φ (x * of i) = φ x * of (localAction φ x i) :=
  involutionCayleyEdgeColor_spec (φ.map_rel_iff.mpr (involutionCayleyGraph_adj_of x i))

/-- Characterization of `localAction φ x i = j` by `φ (x * of i) = φ x * of j`. -/
theorem localAction_eq_iff {I : Type u}
    (φ : involutionCayleyGraph I ≃g involutionCayleyGraph I)
    (x : UniversalCoxeterWord I) (i j : I) :
    localAction φ x i = j ↔ φ (x * of i) = φ x * of j :=
  ⟨fun h ↦ h ▸ localAction_spec φ x i,
    fun h ↦ involutionCayleyGraph_edgeColor_unique (localAction_spec φ x i) h⟩

/-- The identity tree automorphism induces the trivial local star action at every vertex. -/
@[simp]
theorem localAction_refl {I : Type u} (x : UniversalCoxeterWord I) :
    localAction (SimpleGraph.Iso.refl (G := involutionCayleyGraph I)) x = 1 := by
  ext i
  rw [localAction_eq_iff]
  rfl

/-- Every left translation induces the trivial local star action at every vertex. -/
@[simp]
theorem localAction_leftTranslationAut {I : Type u} (g x : UniversalCoxeterWord I) :
    localAction (leftTranslationAut g) x = 1 := by
  ext i
  rw [localAction_eq_iff, leftTranslationAut_apply, leftTranslationAut_apply, mul_assoc]
  rfl

/-- Chain rule for local star actions under composition of tree automorphisms. -/
theorem localAction_comp {I : Type u}
    (ψ φ : involutionCayleyGraph I ≃g involutionCayleyGraph I) (x : UniversalCoxeterWord I) :
    localAction (ψ.comp φ) x = localAction ψ (φ x) * localAction φ x := by
  ext i
  rw [localAction_eq_iff]
  change ψ (φ (x * of i)) = ψ (φ x) * of (localAction ψ (φ x) (localAction φ x i))
  rw [localAction_spec φ x i, localAction_spec ψ (φ x)]

/-- Local star action of the inverse automorphism `φ.symm` at `φ x`. -/
theorem localAction_symm {I : Type u}
    (φ : involutionCayleyGraph I ≃g involutionCayleyGraph I) (x : UniversalCoxeterWord I) :
    localAction φ.symm (φ x) = (localAction φ x)⁻¹ := by
  ext i
  rw [localAction_eq_iff]
  apply φ.injective
  rw [φ.apply_symm_apply, φ.symm_apply_apply, localAction_spec, Equiv.Perm.inv_def,
    Equiv.apply_symm_apply]

/-- Involution compatibility condition `localAction φ (x * of i) i = localAction φ x i`. -/
theorem localAction_involution_compat {I : Type u}
    (φ : involutionCayleyGraph I ≃g involutionCayleyGraph I) (x : UniversalCoxeterWord I) (i : I) :
    localAction φ (x * of i) i = localAction φ x i := by
  have h1 := localAction_spec φ (x * of i) i
  have h2 := localAction_spec φ x i
  rw [mul_assoc, of_mul_self, mul_one] at h1
  have h3 : φ x = φ (x * of i) * of (localAction φ x i) := by
    rw [h2, mul_assoc, of_mul_self, mul_one]
  exact involutionCayleyGraph_edgeColor_unique h1 h3

/-- Right semidirect component of `(colorPermutingAutSemidirectEquiv I).symm φ` equals the
local star action of `φ` at vertex `1`. -/
@[simp]
theorem colorPermutingAutSemidirectEquiv_symm_right {I : Type u} (φ : colorPermutingAut I) :
    ((colorPermutingAutSemidirectEquiv I).symm φ).right =
      localAction (involutionTreeAutGroupEquiv I (φ : involutionTreeAutGroup I)) 1 := by
  ext i
  have h1 := congrArg (fun ψ : colorPermutingAut I ↦
    ((ψ : involutionTreeAutGroup I) : Equiv.Perm (UniversalCoxeterWord I)) (of i))
    ((colorPermutingAutSemidirectEquiv I).apply_symm_apply φ)
  rw [colorPermutingAutSemidirectEquiv_apply, permColorAut_of,
    colorPermutingAutSemidirectEquiv_symm_left] at h1
  have h2 := localAction_spec (involutionTreeAutGroupEquiv I (φ : involutionTreeAutGroup I)) 1 i
  simp only [one_mul, involutionTreeAutGroupEquiv_apply] at h2
  exact involutionCayleyGraph_edgeColor_unique h1.symm h2

/-- Compatible local-action portrait `(g₀, π)` for a tree automorphism of `T_I`. -/
abbrev InvolutionTreePortrait (I : Type u) :=
  UniversalCoxeterWord I ×
    {π : UniversalCoxeterWord I → Equiv.Perm I // ∀ (x : UniversalCoxeterWord I) (i : I),
      π (x * of i) i = π x i}

private def portraitFold {I : Type u} {S : Type*} (step : S → I → S) : S → List I → S
  | s, [] => s
  | s, i :: tl => portraitFold step (step s i) tl

private lemma portraitFold_append {I : Type u} {S : Type*} (step : S → I → S)
    (s : S) (ω₁ ω₂ : List I) :
    portraitFold step s (ω₁ ++ ω₂) = portraitFold step (portraitFold step s ω₁) ω₂ := by
  induction ω₁ generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

private lemma portraitFold_coxeterReduce {I : Type u} [DecidableEq I] {S : Type*}
    (step : S → I → S) (hstep : ∀ s i, step (step s i) i = s) (s : S) (ω : List I) :
    portraitFold step s ω.coxeterReduce = portraitFold step s ω := by
  induction ω generalizing s with
  | nil => rfl
  | cons a tl ih =>
    rw [List.coxeterReduce_cons]
    cases hred : tl.coxeterReduce with
    | nil =>
      have h1 := ih (step s a)
      rw [hred] at h1
      simpa [portraitFold] using h1
    | cons b bs =>
      have h1 := ih (step s a)
      rw [hred] at h1
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        have hback : portraitFold step (step s a) (a :: bs) = portraitFold step s bs := by
          simp only [portraitFold, hstep s a]
        exact hback.symm.trans h1
      · simp only [hab, ↓reduceIte, portraitFold]
        exact h1

private noncomputable def evalPortrait {I : Type u} (p : InvolutionTreePortrait I)
    (x : UniversalCoxeterWord I) : UniversalCoxeterWord I :=
  (portraitFold (fun (u, v) i ↦ (u * of i, v * of (p.2.1 u i))) (1, p.1) x.toList).2

private lemma evalPortrait_fst {I : Type u} (p : InvolutionTreePortrait I)
    (u v : UniversalCoxeterWord I) (ω : List I) :
    (portraitFold (fun (u, v) i ↦ (u * of i, v * of (p.2.1 u i))) (u, v) ω).1 =
      u * (ω.map of).prod := by
  induction ω generalizing u v with
  | nil => simp [portraitFold]
  | cons i tl ih =>
    simp only [portraitFold, List.map_cons, List.prod_cons, ← mul_assoc]
    exact ih (u * of i) (v * of (p.2.1 u i))

private lemma evalPortrait_step {I : Type u} (p : InvolutionTreePortrait I)
    (x : UniversalCoxeterWord I) (i : I) :
    evalPortrait p (x * of i) = evalPortrait p x * of (p.2.1 x i) := by
  classical
  let step : UniversalCoxeterWord I × UniversalCoxeterWord I → I →
      UniversalCoxeterWord I × UniversalCoxeterWord I :=
    fun (u, v) a ↦ (u * of a, v * of (p.2.1 u a))
  have hstep : ∀ s a, step (step s a) a = s := fun (u, v) a ↦ by
    ext1
    · simp [step, mul_assoc]
    · simp [step, p.2.2 u a, mul_assoc]
  change (portraitFold step (1, p.1) (x * of i).toList).2 = _
  rw [toList_mul, toList_of, portraitFold_coxeterReduce step hstep, portraitFold_append]
  have hfst : (portraitFold step (1, p.1) x.toList).1 = x := by
    rw [evalPortrait_fst, one_mul, prod_map_of_toList]
  simp only [portraitFold, step, hfst]
  rfl

private noncomputable def invPortrait {I : Type u} (p : InvolutionTreePortrait I)
    (y : UniversalCoxeterWord I) : UniversalCoxeterWord I :=
  portraitFold (fun u j ↦ u * of ((p.2.1 u).symm j)) 1 (p.1⁻¹ * y).toList

private lemma invPortrait_step {I : Type u} (p : InvolutionTreePortrait I)
    (y : UniversalCoxeterWord I) (j : I) :
    invPortrait p (y * of j) = invPortrait p y * of ((p.2.1 (invPortrait p y)).symm j) := by
  classical
  let step : UniversalCoxeterWord I → I → UniversalCoxeterWord I :=
    fun u a ↦ u * of ((p.2.1 u).symm a)
  have hstep : ∀ u a, step (step u a) a = u := fun u a ↦ by
    have hcompat : (p.2.1 (u * of ((p.2.1 u).symm a))).symm a = (p.2.1 u).symm a := by
      set c := (p.2.1 u).symm a
      have hc : p.2.1 u c = a := Equiv.apply_symm_apply _ a
      exact (Equiv.symm_apply_eq _).mpr ((p.2.2 u c).trans hc).symm
    simp only [step, hcompat, mul_assoc, of_mul_self, mul_one]
  change portraitFold step 1 (p.1⁻¹ * (y * of j)).toList = _
  rw [show p.1⁻¹ * (y * of j) = (p.1⁻¹ * y) * of j by group, toList_mul, toList_of,
    portraitFold_coxeterReduce step hstep, portraitFold_append]
  rfl

private noncomputable def buildPortraitIso {I : Type u} (p : InvolutionTreePortrait I) :
    involutionCayleyGraph I ≃g involutionCayleyGraph I :=
  have hleft : ∀ x, invPortrait p (evalPortrait p x) = x :=
    eq_of_map_one_of_step (fun x ↦ invPortrait p (evalPortrait p x)) (fun x ↦ x)
      (by simp [invPortrait, evalPortrait, portraitFold])
      (fun x i ih ↦ by
        rw [evalPortrait_step, invPortrait_step, ih, Equiv.symm_apply_apply])
  have hright_aux : ∀ z, evalPortrait p (invPortrait p (p.1 * z)) = p.1 * z :=
    eq_of_map_one_of_step (fun z ↦ evalPortrait p (invPortrait p (p.1 * z))) (fun z ↦ p.1 * z)
      (by simp [invPortrait, evalPortrait, portraitFold])
      (fun z i ih ↦ by
        rw [← mul_assoc, invPortrait_step, evalPortrait_step, ih, Equiv.apply_symm_apply,
          mul_assoc])
  have hright : ∀ y, evalPortrait p (invPortrait p y) = y := fun y ↦ by
    simpa [← mul_assoc] using hright_aux (p.1⁻¹ * y)
  { toFun := evalPortrait p
    invFun := invPortrait p
    left_inv := hleft
    right_inv := hright
    map_rel_iff' := fun {x y} ↦ by
      simp only [Equiv.coe_fn_mk, involutionCayleyGraph_adj]
      refine ⟨fun ⟨j, hj⟩ ↦ ⟨(p.2.1 x).symm j, ?_⟩, fun ⟨i, hi⟩ ↦ ⟨p.2.1 x i, ?_⟩⟩
      · have hy := congrArg (invPortrait p) hj
        rw [hleft y, invPortrait_step, hleft x] at hy
        exact hy
      · rw [hi, evalPortrait_step] }

/-- **Burger–Mozes Local-Action Portrait Bijection**: automorphisms of `involutionCayleyGraph I`
correspond bijectively to pairs `(g₀, π)` where `g₀ = φ 1` and `π : W_I → Sym(I)` satisfies
`π (x * of i) i = π x i` for all `x, i`. -/
noncomputable def autTreePortraitEquiv (I : Type u) :
    (involutionCayleyGraph I ≃g involutionCayleyGraph I) ≃ InvolutionTreePortrait I where
  toFun φ := (φ 1, ⟨localAction φ, localAction_involution_compat φ⟩)
  invFun := buildPortraitIso
  left_inv φ := by
    apply RelIso.ext
    exact eq_of_map_one_of_step
      (fun x ↦ buildPortraitIso (φ 1, ⟨localAction φ, localAction_involution_compat φ⟩) x)
      (fun x ↦ φ x)
      (by simp [buildPortraitIso, evalPortrait, portraitFold])
      (fun x i ih ↦ by
        change evalPortrait (φ 1, ⟨localAction φ, localAction_involution_compat φ⟩) (x * of i) =
          φ (x * of i)
        rw [evalPortrait_step, show evalPortrait _ x = φ x from ih, localAction_spec])
  right_inv p := by
    apply Prod.ext
    · simp [buildPortraitIso, evalPortrait, portraitFold]
    · apply Subtype.ext; ext x i
      have h1 := localAction_spec (buildPortraitIso p) x i
      have h2 : buildPortraitIso p (x * of i) = buildPortraitIso p x * of (p.2.1 x i) :=
        evalPortrait_step p x i
      exact involutionCayleyGraph_edgeColor_unique h1 h2

/-- Forward evaluation of `autTreePortraitEquiv I` on a tree automorphism `φ`. -/
@[simp]
theorem autTreePortraitEquiv_apply {I : Type u}
    (φ : involutionCayleyGraph I ≃g involutionCayleyGraph I) :
    autTreePortraitEquiv I φ = (φ 1, ⟨localAction φ, localAction_involution_compat φ⟩) := by
  rfl

/-- The reconstructed automorphism `(autTreePortraitEquiv I).symm p` sends `1` to `p.1`. -/
@[simp]
theorem autTreePortraitEquiv_symm_one {I : Type u} (p : InvolutionTreePortrait I) :
    (autTreePortraitEquiv I).symm p 1 = p.1 := by
  have h := congrArg Prod.fst ((autTreePortraitEquiv I).apply_symm_apply p)
  rw [autTreePortraitEquiv_apply] at h
  exact h

/-- Step recurrence for the reconstructed automorphism `(autTreePortraitEquiv I).symm p`
along an edge `(x, x * of i)`. -/
@[simp]
theorem autTreePortraitEquiv_symm_mul_of {I : Type u} (p : InvolutionTreePortrait I)
    (x : UniversalCoxeterWord I) (i : I) :
    (autTreePortraitEquiv I).symm p (x * of i) =
      (autTreePortraitEquiv I).symm p x * of (p.2.1 x i) := by
  have h := congrArg (fun q : InvolutionTreePortrait I ↦ q.2.1 x i)
    ((autTreePortraitEquiv I).apply_symm_apply p)
  rw [autTreePortraitEquiv_apply] at h
  exact (localAction_spec ((autTreePortraitEquiv I).symm p) x i).trans (by rw [h])

/-- Local star action of the reconstructed automorphism `(autTreePortraitEquiv I).symm p`. -/
@[simp]
theorem autTreePortraitEquiv_symm_localAction {I : Type u} (p : InvolutionTreePortrait I)
    (x : UniversalCoxeterWord I) :
    localAction ((autTreePortraitEquiv I).symm p) x = p.2.1 x := by
  ext i
  rw [localAction_eq_iff, autTreePortraitEquiv_symm_mul_of]

end TreeAutomorphisms

/-! ### 2. Edge-Inversion-Free Bipartite Action of `parityKer I` -/

section BipartiteAction

/-- No element of `parityKer I` reverses or inverts any edge of `involutionCayleyGraph I`. -/
theorem parityKer_no_edge_inversion {I : Type u} {g : UniversalCoxeterWord I}
    (hg : g ∈ parityKer I) {x y : UniversalCoxeterWord I}
    (hadj : (involutionCayleyGraph I).Adj x y) : g * x ≠ y := by
  intro hgx
  obtain ⟨i, rfl⟩ := involutionCayleyGraph_adj.mp hadj
  have h1 : x⁻¹ * g * x = of i := by rw [mul_assoc, hgx]; group
  have heven : Even (x⁻¹ * g * x).length := by
    rw [← mem_parityKer_iff_even_length, parityKer_def, MonoidHom.mem_ker]
    rw [parityKer_def, MonoidHom.mem_ker] at hg
    rw [map_mul, map_mul, map_inv, hg, mul_one, inv_mul_cancel]
  rw [h1, length_of] at heven
  exact Nat.not_even_one heven

/-- The parity kernel `parityKer I` acts freely on the vertices of `involutionCayleyGraph I`
and without edge inversions. -/
theorem parityKer_acts_freely_no_inversions (I : Type u) :
    (∀ g ∈ parityKer I, g ≠ 1 → ∀ x : UniversalCoxeterWord I, g * x ≠ x) ∧
      (∀ g ∈ parityKer I, ∀ x y : UniversalCoxeterWord I,
        (involutionCayleyGraph I).Adj x y → g * x ≠ y) :=
  ⟨fun _ _ hg _ hgx ↦ hg (by simpa using hgx), fun _ hg _ _ hadj ↦
    parityKer_no_edge_inversion hg hadj⟩

end BipartiteAction

section
-- Non-degeneracy sanity check on `I = Fin 3`.
example : Nontrivial (involutionTreeAutGroup (Fin 3)) :=
  ⟨⟨leftTranslationAutHom (Fin 3) (of 0), 1, fun h ↦
    of_ne_one (0 : Fin 3) (by
      simpa using leftTranslationAutHom_injective (Fin 3) (h.trans (map_one _).symm))⟩⟩
end

end PaperLib.GroupTheory.InvolutionCoxeterTree
