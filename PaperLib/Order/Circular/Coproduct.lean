/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Circular.Morphism

/-!
# Universal Coproduct Property and Multicyclic Component Decomposition

This module establishes the universal mapping properties of indexed (`sigmaRel`) and binary
(`sumRel`) disjoint unions of totally cyclically ordered sets with respect to morphisms of
partially cyclically ordered sets, defines bundled component-preserving multicyclic morphisms
`PaperLib.Order.Circular.MulticyclicOrderHom`, proves their canonical decomposition into target
component indices and componentwise `TotalCyclicOrderHom`s, and gives concrete finite-circle
examples and nonexistence results.

## Main definitions

- `PaperLib.Order.Circular.sigmaInlFiberLE`, `PaperLib.Order.Circular.sigmaGlueFiberLE`:
  summand fiber restriction and disjoint-union fiber gluing for indexed families.
- `PaperLib.Order.Circular.CyclicOrderHom.sigmaInl`,
  `PaperLib.Order.Circular.TotalCyclicOrderHom.sigmaGlue`,
  `PaperLib.Order.Circular.sigmaCyclicOrderHomEquiv`: summand restriction, gluing, and
  `CyclicOrderHom (sigmaRel r') r'' ≃ ∀ i : ι, TotalCyclicOrderHom (r' i) r''`.
- `PaperLib.Order.Circular.sumInlFiberLE`, `PaperLib.Order.Circular.sumInrFiberLE`,
  `PaperLib.Order.Circular.sumGlueFiberLE`: binary summand fiber restrictions and glued fiber
  relation.
- `PaperLib.Order.Circular.CyclicOrderHom.sumInl`,
  `PaperLib.Order.Circular.CyclicOrderHom.sumInr`,
  `PaperLib.Order.Circular.TotalCyclicOrderHom.sumGlue`,
  `PaperLib.Order.Circular.sumCyclicOrderHomEquiv`: binary coproduct restriction, gluing, and
  `CyclicOrderHom (sumRel r'₁ r'₂) r'' ≃ TotalCyclicOrderHom r'₁ r'' × TotalCyclicOrderHom r'₂ r''`.
- `PaperLib.Order.Circular.MulticyclicOrderHom`,
  `PaperLib.Order.Circular.MulticyclicOrderHom.component`,
  `PaperLib.Order.Circular.MulticyclicOrderHom.ofComponents`,
  `PaperLib.Order.Circular.multicyclicOrderHomEquiv`: bundled component-preserving multicyclic
  morphisms and their canonical equivalence with
  `∀ i : ι, Σ j : κ, TotalCyclicOrderHom (r' i) (r'' j)`.
- `PaperLib.Order.Circular.multicyclicCollapseArcHom`: concrete two-component multicyclic
  morphism over `Bool` applying `collapseArcMap`.

## Main results

- `PaperLib.Order.Circular.comapRel_sigmaMk_sigmaRel`,
  `PaperLib.Order.Circular.eq_fst_of_isTotalCyclicOrder_comap_sigmaRel`: summand pullback and
  single-summand support for totally cyclically ordered subsets of `sigmaRel r'`.
- `PaperLib.Order.Circular.IsCyclicOrderHom.sigmaInl`,
  `PaperLib.Order.Circular.IsTotalCyclicOrderHom.sigmaGlue`: indexed summand restriction and
  gluing of cyclic order morphisms.
- `PaperLib.Order.Circular.IsCyclicOrderHom.sumInl`,
  `PaperLib.Order.Circular.IsCyclicOrderHom.sumInr`,
  `PaperLib.Order.Circular.IsTotalCyclicOrderHom.sumGlue`: binary summand restrictions and
  gluing of cyclic order morphisms.
- `PaperLib.Order.Circular.MulticyclicOrderHom.isTotalCyclicOrderHom_component`,
  `PaperLib.Order.Circular.MulticyclicOrderHom.isCyclicOrderHom_ofComponents`: component
  extraction and assembly for multicyclic order morphisms.
- `PaperLib.Order.Circular.isCyclicOrderHom_multicyclicCollapseArcHom`,
  `PaperLib.Order.Circular.not_exists_multicyclicOrderHom_finFourReflect`,
  `PaperLib.Order.Circular.not_exists_multicyclicOrderHom_bool_finFourReflect`,
  `PaperLib.Order.Circular.nontrivial_multicyclicOrderHom_finFour`: concrete existence,
  nonexistence, and nontriviality results for `MulticyclicOrderHom` over `Fin 4` and `Fin 3`.

## References

* [B. A. Davey and H. A. Priestley, *Introduction to lattices and order*][davey_priestley] (2002),
  Cambridge University Press, New York, Ch. 1 & Ch. 8, doi:10.1017/cbo9780511809088, ISBN
  0-521-78451-4, MR1902334.
* [E. Riehl, *Category theory in context*][riehl2017] (2017), Dover Publications, Ch. 3, ISBN
  048680903X.

## Tags

cyclic order, circular order, disjoint union, coproduct, multicyclic morphism
-/

namespace PaperLib.Order.Circular

public section

open _root_.Order.Circular

section Helpers

private theorem isTotalCyclicOrderHom_of_isEmpty {A C'' : Type*} [IsEmpty A]
    (rA : A → A → A → Prop) (r'' : C'' → C'' → C'' → Prop)
    (σ : A → C'') (leFib : ∀ c : C'', LE {x : A // σ x = c}) :
    IsTotalCyclicOrderHom rA r'' σ leFib :=
  ⟨fun c ↦ ⟨LinearOrder.lift' (isEmptyElim : {x : A // σ x = c} → Fin 0) (fun u ↦ isEmptyElim u),
      fiberLE_at_ext fun u ↦ isEmptyElim u⟩,
    by ext x; exact isEmptyElim x⟩

private lemma isTotalCyclicOrder_comap_range_of_injective {A B : Type*} {f : A → B}
    (hf : Function.Injective f) {rA : A → A → A → Prop} (hrA : IsTotalCyclicOrder rA)
    {rB : B → B → B → Prop} (hrel : ∀ a b c : A, rB (f a) (f b) (f c) ↔ rA a b c) :
    IsTotalCyclicOrder (comapRel (Subtype.val : Set.range f → B) rB) := by
  let e : A ≃ Set.range f := Equiv.ofInjective f hf
  have hcomap : comapRel (Subtype.val : Set.range f → B) rB = comapRel e.symm rA := by
    ext u v w
    have hu : f (e.symm u) = u.1 := congrArg Subtype.val (e.apply_symm_apply u)
    have hv : f (e.symm v) = v.1 := congrArg Subtype.val (e.apply_symm_apply v)
    have hw : f (e.symm w) = w.1 := congrArg Subtype.val (e.apply_symm_apply w)
    change rB u.1 v.1 w.1 ↔ rA (e.symm u) (e.symm v) (e.symm w)
    rw [← hu, ← hv, ← hw]
    exact hrel (e.symm u) (e.symm v) (e.symm w)
  rw [hcomap]
  exact hrA.comap e.symm.injective

private lemma isTotalCyclicOrderHom_comp_of_injective {A B C'' : Type*} (f : A → B)
    (hf : Function.Injective f) {rA : A → A → A → Prop} {rB : B → B → B → Prop}
    (hrel : ∀ a b c : A, rB (f a) (f b) (f c) ↔ rA a b c) (hrA : IsTotalCyclicOrder rA)
    {r'' : C'' → C'' → C'' → Prop} {σ : B → C''}
    {leFib : ∀ c : C'', LE {y : B // σ y = c}}
    {leA : ∀ c : C'', LE {x : A // σ (f x) = c}}
    (hle : ∀ (c : C'') (u v : {x : A // σ (f x) = c}),
      @LE.le _ (leA c) u v ↔ @LE.le _ (leFib c) ⟨f u.1, u.2⟩ ⟨f v.1, v.2⟩)
    (hm : IsCyclicOrderHom rB r'' σ leFib) :
    IsTotalCyclicOrderHom rA r'' (fun x ↦ σ (f x)) leA := by
  let S : Set B := Set.range f
  let e : A ≃ S := Equiv.ofInjective f hf
  have hrS := isTotalCyclicOrder_comap_range_of_injective hf hrA hrel
  exact (_root_.Order.Circular.IsTotalCyclicOrderHom.congr_dom e
    (fun a b c ↦ (hrel a b c).symm) hle).mpr (hm.1 S hrS)

private lemma restrict_of_subset_range {A B C'' : Type*} (f : A → B)
    (hf : Function.Injective f) {rA : A → A → A → Prop} {rB : B → B → B → Prop}
    (hrel : ∀ a b c : A, rA a b c ↔ rB (f a) (f b) (f c))
    {r'' : C'' → C'' → C'' → Prop} (σB : B → C'')
    {leA : ∀ c : C'', LE {x : A // σB (f x) = c}}
    (leB : ∀ c : C'', LE {y : B // σB y = c})
    (hle : ∀ {c : C''} {a₁ a₂ : A} (h₁ : σB (f a₁) = c) (h₂ : σB (f a₂) = c),
      @LE.le _ (leA c) ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ ↔ @LE.le _ (leB c) ⟨f a₁, h₁⟩ ⟨f a₂, h₂⟩)
    (hmA : IsTotalCyclicOrderHom rA r'' (fun a ↦ σB (f a)) leA)
    {T : Set B} (hT : ∀ z : T, ∃ a : A, z.1 = f a) :
    IsTotalCyclicOrderHom (comapRel (Subtype.val : T → B) rB) r''
      (fun z : T ↦ σB z.1) (restrictFiberLE σB leB T) := by
  let TA : Set A := f ⁻¹' T
  let e : TA ≃ T :=
    { toFun := fun u ↦ ⟨f u.1, u.2⟩
      invFun := fun z ↦ ⟨(hT z).choose, by
        have hz_eq := (hT z).choose_spec
        change f _ ∈ T; rw [← hz_eq]; exact z.2⟩
      left_inv := fun u ↦ by
        dsimp only; exact Subtype.ext (hf (hT ⟨f u.1, u.2⟩).choose_spec.symm)
      right_inv := fun z ↦ Subtype.ext (hT z).choose_spec.symm }
  exact (_root_.Order.Circular.IsTotalCyclicOrderHom.congr_dom (σB := fun z : T ↦ σB z.1)
    (leB := restrictFiberLE σB leB T) e (fun u v w ↦ hrel u.1 v.1 w.1)
    (fun _ u v ↦ hle u.2 v.2)).mp (hmA.restrict TA)

/-- Pulling back `sigmaRel r` along a summand inclusion `Sigma.mk i` recovers `r i`. -/
@[simp]
lemma comapRel_sigmaMk_sigmaRel {ι : Type*} {C : ι → Type*}
    (r : ∀ i : ι, C i → C i → C i → Prop) (i : ι) :
    comapRel (Sigma.mk i) (sigmaRel r) = r i := by
  ext a b c; exact sigmaRel_mk_same

end Helpers

section IndexedCoproduct

variable {ι C'' : Type*} {C' : ι → Type*}

/-- Any totally cyclically ordered subset $T \subseteq \sum_{i : \iota} C'_i$ with respect to
`sigmaRel r'` lies inside a single summand: all elements of $T$ share the same first projection. -/
theorem eq_fst_of_isTotalCyclicOrder_comap_sigmaRel
    {r' : ∀ i : ι, C' i → C' i → C' i → Prop} {T : Set (Σ i, C' i)}
    (hrT : IsTotalCyclicOrder (comapRel (Subtype.val : T → Σ i, C' i) (sigmaRel r')))
    {u v : Σ i, C' i} (hu : u ∈ T) (hv : v ∈ T) :
    u.1 = v.1 := by
  obtain ⟨k, a, _, c, hu_eq, _, hv_eq, _⟩ := sigmaRel_iff.mp (hrT.refl_left ⟨u, hu⟩ ⟨v, hv⟩)
  dsimp only at hu_eq hv_eq; rw [hu_eq, hv_eq]

/-- Restriction of fiber `LE` relations on $\sigma : (\sum_i C'_i) \to C''$ to the $i$-th summand
along `Sigma.mk i`. -/
@[expose, instance_reducible]
def sigmaInlFiberLE (σ : (Σ i, C' i) → C'')
    (leFib : ∀ c : C'', LE {z : Σ i, C' i // σ z = c})
    (i : ι) (c : C'') : LE {x : C' i // σ ⟨i, x⟩ = c} where
  le u v := @LE.le {z : Σ k, C' k // σ z = c} (leFib c) ⟨⟨i, u.1⟩, u.2⟩ ⟨⟨i, v.1⟩, v.2⟩

/-- Definitional unfolding of `sigmaInlFiberLE`. -/
lemma sigmaInlFiberLE_def (σ : (Σ i, C' i) → C'') (leFib : ∀ c, LE {z // σ z = c}) (i : ι)
    (c : C'') : sigmaInlFiberLE σ leFib i c = ⟨fun u v ↦ @LE.le _ (leFib c)
      ⟨⟨i, u.1⟩, u.2⟩ ⟨⟨i, v.1⟩, v.2⟩⟩ := rfl

/-- Order comparison in `sigmaInlFiberLE σ leFib i c` coincides with comparison in `leFib c`
on the `i`-th summand. -/
@[simp, grind =]
lemma sigmaInlFiberLE_le_iff {σ : (Σ i, C' i) → C''}
    {leFib : ∀ c : C'', LE {z : Σ i, C' i // σ z = c}}
    {i : ι} {c : C''} {u v : {x : C' i // σ ⟨i, x⟩ = c}} :
    @LE.le _ (sigmaInlFiberLE σ leFib i c) u v ↔
      @LE.le _ (leFib c) ⟨⟨i, u.1⟩, u.2⟩ ⟨⟨i, v.1⟩, v.2⟩ := Iff.rfl

/-- Glued fiber `LE` relation on $\{z \in \sum_i C'_i \mid \sigma_i(z.2) = c\}$ induced by an
indexed family of fiber relations, relating only pairs belonging to a common summand. -/
@[expose, instance_reducible]
def sigmaGlueFiberLE (σ : ∀ i : ι, C' i → C'')
    (leFib : ∀ (i : ι) (c : C''), LE {x : C' i // σ i x = c})
    (c : C'') : LE {z : Σ i, C' i // σ z.1 z.2 = c} where
  le u v :=
    ∃ (i : ι) (x y : C' i), u.1 = ⟨i, x⟩ ∧ v.1 = ⟨i, y⟩ ∧ fiberLE (σ i) (leFib i) x y

/-- Definitional unfolding of `sigmaGlueFiberLE`. -/
lemma sigmaGlueFiberLE_def (σ : ∀ i, C' i → C'') (leFib : ∀ i c, LE {x // σ i x = c}) (c : C'') :
    sigmaGlueFiberLE σ leFib c = ⟨fun u v ↦ ∃ i x y,
      u.1 = ⟨i, x⟩ ∧ v.1 = ⟨i, y⟩ ∧ fiberLE (σ i) (leFib i) x y⟩ := rfl

/-- Characterization of order comparison in `sigmaGlueFiberLE`. -/
lemma sigmaGlueFiberLE_le_iff {σ : ∀ i : ι, C' i → C''}
    {leFib : ∀ (i : ι) (c : C''), LE {x : C' i // σ i x = c}}
    {c : C''} {u v : {z : Σ i, C' i // σ z.1 z.2 = c}} :
    @LE.le _ (sigmaGlueFiberLE σ leFib c) u v ↔
      ∃ (i : ι) (x y : C' i), u.1 = ⟨i, x⟩ ∧ v.1 = ⟨i, y⟩ ∧ fiberLE (σ i) (leFib i) x y := Iff.rfl

/-- Any pair related in `sigmaGlueFiberLE` lies in a common summand. -/
lemma eq_fst_of_sigmaGlueFiberLE {σ : ∀ i : ι, C' i → C''}
    {leFib : ∀ (i : ι) (c : C''), LE {x : C' i // σ i x = c}}
    {c : C''} {u v : {z : Σ i, C' i // σ z.1 z.2 = c}}
    (h : @LE.le _ (sigmaGlueFiberLE σ leFib c) u v) : u.1.1 = v.1.1 := by
  obtain ⟨i, x, y, hx, hy, _⟩ := h
  rw [hx, hy]

/-- Within a common summand $i$, `sigmaGlueFiberLE` agrees with `leFib i c`. -/
@[simp]
lemma sigmaGlueFiberLE_mk_same {σ : ∀ i : ι, C' i → C''}
    {leFib : ∀ (i : ι) (c : C''), LE {x : C' i // σ i x = c}}
    {i : ι} {c : C''} {x y : C' i} (hx : σ i x = c) (hy : σ i y = c) :
    @LE.le _ (sigmaGlueFiberLE σ leFib c) ⟨⟨i, x⟩, hx⟩ ⟨⟨i, y⟩, hy⟩ ↔
      @LE.le _ (leFib i c) ⟨x, hx⟩ ⟨y, hy⟩ := by
  rw [sigmaGlueFiberLE_le_iff]
  refine ⟨fun ⟨k, x', y', hx_eq, hy_eq, hfib⟩ ↦ ?_,
    fun h ↦ ⟨i, x, y, rfl, rfl, (fiberLE_iff_of_map_eq hx hy).mpr h⟩⟩
  cases hx_eq; cases hy_eq
  exact (fiberLE_iff_of_map_eq hx hy).mp hfib

section SigmaMorphisms

variable {r' : ∀ i : ι, C' i → C' i → C' i → Prop} {r'' : C'' → C'' → C'' → Prop}

namespace IsCyclicOrderHom

/-- Restricting a partial cyclic order morphism out of `sigmaRel r'` to a totally cyclically
ordered summand $(C'_i, r'_i)$ yields a total cyclic order morphism, with no assumption on $r''$. -/
theorem sigmaInl {σ : (Σ i, C' i) → C''}
    {leFib : ∀ c : C'', LE {z : Σ i, C' i // σ z = c}}
    {i : ι} (hri : IsTotalCyclicOrder (r' i))
    (hm : IsCyclicOrderHom (sigmaRel r') r'' σ leFib) :
    IsTotalCyclicOrderHom (r' i) r'' (fun x ↦ σ ⟨i, x⟩) (sigmaInlFiberLE σ leFib i) :=
  isTotalCyclicOrderHom_comp_of_injective (Sigma.mk i) sigma_mk_injective
    (fun _ _ _ ↦ sigmaRel_mk_same) hri (fun _ _ _ ↦ Iff.rfl) hm

end IsCyclicOrderHom

namespace CyclicOrderHom

/-- Bundled restriction of a `CyclicOrderHom (sigmaRel r') r''` to the $i$-th summand when $r'_i$
is a total cyclic order. -/
@[expose]
def sigmaInl {i : ι} (hri : IsTotalCyclicOrder (r' i))
    (m : CyclicOrderHom (sigmaRel r') r'') : TotalCyclicOrderHom (r' i) r'' where
  toFun x := m.toFun ⟨i, x⟩
  leFib := sigmaInlFiberLE m.toFun m.leFib i
  isTotalCyclicOrderHom' := IsCyclicOrderHom.sigmaInl hri m.isCyclicOrderHom

/-- Definitional unfolding of `CyclicOrderHom.sigmaInl`. -/
lemma sigmaInl_def {i : ι} (hri : IsTotalCyclicOrder (r' i))
    (m : CyclicOrderHom (sigmaRel r') r'') :
    sigmaInl hri m = ⟨fun x ↦ m.toFun ⟨i, x⟩, sigmaInlFiberLE m.toFun m.leFib i,
      IsCyclicOrderHom.sigmaInl hri m.isCyclicOrderHom⟩ := rfl

/-- Evaluating the underlying map of `CyclicOrderHom.sigmaInl hri m` restricts `m.toFun` to
summand `i`. -/
@[simp, grind =]
lemma sigmaInl_toFun {i : ι} (hri : IsTotalCyclicOrder (r' i))
    (m : CyclicOrderHom (sigmaRel r') r'') (x : C' i) :
    (sigmaInl hri m).toFun x = m.toFun ⟨i, x⟩ := rfl

/-- The fiber relation of `CyclicOrderHom.sigmaInl hri m` is
`sigmaInlFiberLE m.toFun m.leFib i`. -/
@[simp, grind =]
lemma sigmaInl_leFib {i : ι} (hri : IsTotalCyclicOrder (r' i))
    (m : CyclicOrderHom (sigmaRel r') r'') (c : C'') :
    (sigmaInl hri m).leFib c = sigmaInlFiberLE m.toFun m.leFib i c := rfl

end CyclicOrderHom

namespace IsTotalCyclicOrderHom

/-- Gluing an indexed family of total cyclic order morphisms out of totally cyclically ordered
summands $(C'_i, r'_i)$ yields a partial cyclic order morphism out of `sigmaRel r'`, with no
assumption on $r''$. -/
theorem sigmaGlue (hr' : ∀ i : ι, IsTotalCyclicOrder (r' i))
    {σ : ∀ i : ι, C' i → C''} {leFib : ∀ (i : ι) (c : C''), LE {x : C' i // σ i x = c}}
    (hm : ∀ i : ι, IsTotalCyclicOrderHom (r' i) r'' (σ i) (leFib i)) :
    IsCyclicOrderHom (sigmaRel r') r'' (fun z ↦ σ z.1 z.2) (sigmaGlueFiberLE σ leFib) := by
  refine ⟨fun T hrT ↦ ?_, fun z₁ z₂ ⟨_, i, x, y, hz₁, hz₂, _⟩ ↦ ?_⟩
  · -- Step 1: Any totally cyclically ordered subset `T` is empty or contained in one summand.
    by_cases hne : Nonempty T
    · obtain ⟨⟨⟨i, x₀⟩, h₀⟩⟩ := hne
      refine restrict_of_subset_range (Sigma.mk i) sigma_mk_injective
        (fun _ _ _ ↦ sigmaRel_mk_same.symm) (fun z : Σ k, C' k ↦ σ z.1 z.2)
        (sigmaGlueFiberLE σ leFib)
        (fun h₁ h₂ ↦ (sigmaGlueFiberLE_mk_same h₁ h₂).symm) (hm i) fun ⟨⟨k, x⟩, hz⟩ ↦ ?_
      have hk : k = i := eq_fst_of_isTotalCyclicOrder_comap_sigmaRel hrT hz h₀
      subst hk; exact ⟨x, rfl⟩
    · have : IsEmpty T := not_nonempty_iff.mp hne
      exact isTotalCyclicOrderHom_of_isEmpty _ _ _ _
  · -- Step 2: Any pair related by `sigmaGlueFiberLE` lies in a common summand range.
    dsimp only at hz₁ hz₂
    exact ⟨Set.range (Sigma.mk i),
      isTotalCyclicOrder_comap_range_of_injective (rB := sigmaRel r') sigma_mk_injective (hr' i)
        (fun _ _ _ ↦ sigmaRel_mk_same),
      ⟨x, hz₁.symm⟩, ⟨y, hz₂.symm⟩⟩

end IsTotalCyclicOrderHom

namespace TotalCyclicOrderHom

/-- Bundled gluing of an indexed family `∀ i : ι, TotalCyclicOrderHom (r' i) r''` into a
`CyclicOrderHom (sigmaRel r') r''` when each $r'_i$ is a total cyclic order. -/
@[expose]
def sigmaGlue (hr' : ∀ i : ι, IsTotalCyclicOrder (r' i))
    (F : ∀ i : ι, TotalCyclicOrderHom (r' i) r'') : CyclicOrderHom (sigmaRel r') r'' where
  toFun z := (F z.1).toFun z.2
  leFib := sigmaGlueFiberLE (fun i ↦ (F i).toFun) (fun i ↦ (F i).leFib)
  isCyclicOrderHom' := IsTotalCyclicOrderHom.sigmaGlue hr' (fun i ↦ (F i).isTotalCyclicOrderHom)

/-- Definitional unfolding of `TotalCyclicOrderHom.sigmaGlue`. -/
lemma sigmaGlue_def (hr' : ∀ i : ι, IsTotalCyclicOrder (r' i))
    (F : ∀ i : ι, TotalCyclicOrderHom (r' i) r'') :
    sigmaGlue hr' F =
      ⟨fun z ↦ (F z.1).toFun z.2, sigmaGlueFiberLE (fun i ↦ (F i).toFun) (fun i ↦ (F i).leFib),
        IsTotalCyclicOrderHom.sigmaGlue hr' (fun i ↦ (F i).isTotalCyclicOrderHom)⟩ := rfl

/-- Evaluating the underlying map of `TotalCyclicOrderHom.sigmaGlue hr' F` applies `(F z.1).toFun`
to `z.2`. -/
@[simp, grind =]
lemma sigmaGlue_toFun (hr' : ∀ i : ι, IsTotalCyclicOrder (r' i))
    (F : ∀ i : ι, TotalCyclicOrderHom (r' i) r'') (z : Σ i, C' i) :
    (sigmaGlue hr' F).toFun z = (F z.1).toFun z.2 := rfl

/-- The fiber relation of `TotalCyclicOrderHom.sigmaGlue hr' F` is `sigmaGlueFiberLE`. -/
@[simp, grind =]
lemma sigmaGlue_leFib (hr' : ∀ i : ι, IsTotalCyclicOrder (r' i))
    (F : ∀ i : ι, TotalCyclicOrderHom (r' i) r'') (c : C'') :
    (sigmaGlue hr' F).leFib c =
      sigmaGlueFiberLE (fun i ↦ (F i).toFun) (fun i ↦ (F i).leFib) c := rfl

end TotalCyclicOrderHom

/-- Universal coproduct equivalence for indexed disjoint unions of totally cyclically ordered sets:
restricting along `Sigma.mk i` establishes a canonical bijection between
`CyclicOrderHom (sigmaRel r') r''` and `∀ i : ι, TotalCyclicOrderHom (r' i) r''`, with no
assumption on $r''$. -/
@[expose]
def sigmaCyclicOrderHomEquiv (hr' : ∀ i : ι, IsTotalCyclicOrder (r' i)) :
    CyclicOrderHom (sigmaRel r') r'' ≃ ∀ i : ι, TotalCyclicOrderHom (r' i) r'' where
  toFun m i := CyclicOrderHom.sigmaInl (hr' i) m
  invFun F := TotalCyclicOrderHom.sigmaGlue hr' F
  left_inv m := by
    rcases m with ⟨σ, le, hm⟩
    simp only [TotalCyclicOrderHom.sigmaGlue_def, CyclicOrderHom.sigmaInl_def]
    -- Step 1: Identify glued restricted fiber relations with `le` via single-summand support.
    have hle_eq : sigmaGlueFiberLE (fun i x ↦ σ ⟨i, x⟩) (fun i ↦ sigmaInlFiberLE σ le i) = le := by
      funext c; refine fiberLE_at_ext fun u v ↦ ?_
      refine ⟨fun ⟨i, x, y, hu, hv, hfib⟩ ↦ ?_, fun hle ↦ ?_⟩
      · rcases u with ⟨u, hu_c⟩; rcases v with ⟨v, hv_c⟩
        dsimp only at hu hv; subst hu hv
        exact (fiberLE_iff_of_map_eq (σ := fun a : C' i ↦ σ ⟨i, a⟩)
          (leFib := sigmaInlFiberLE σ le i) hu_c hv_c).mp hfib
      · have hfib : fiberLE σ le u.1 v.1 := (fiberLE_iff_of_map_eq u.2 v.2).mpr hle
        obtain ⟨T, hrT, huT, hvT⟩ := hm.2 hfib
        have heq : u.1.1 = v.1.1 := eq_fst_of_isTotalCyclicOrder_comap_sigmaRel hrT huT hvT
        rcases u with ⟨⟨i, x⟩, hu_c⟩; rcases v with ⟨⟨j, y⟩, hv_c⟩
        dsimp only at heq; subst heq
        exact ⟨i, x, y, rfl, rfl, (fiberLE_iff_of_map_eq (σ := fun a : C' i ↦ σ ⟨i, a⟩)
          (leFib := sigmaInlFiberLE σ le i) hu_c hv_c).mpr hle⟩
    exact _root_.Order.Circular.CyclicOrderHom.ext rfl (heq_of_eq hle_eq)
  right_inv F := by
    -- Step 2: Restricting a glued family back to summand `i` recovers `F i` on fibers.
    funext i
    dsimp only
    rw [CyclicOrderHom.sigmaInl_def, TotalCyclicOrderHom.sigmaGlue_def]
    dsimp only
    exact _root_.Order.Circular.TotalCyclicOrderHom.ext_iff_leFib rfl fun c u v ↦
      sigmaGlueFiberLE_mk_same (σ := fun k ↦ (F k).toFun) (leFib := fun k ↦ (F k).leFib) u.2 v.2

/-- Definitional unfolding of `sigmaCyclicOrderHomEquiv`. -/
lemma sigmaCyclicOrderHomEquiv_def (hr' : ∀ i : ι, IsTotalCyclicOrder (r' i)) :
    sigmaCyclicOrderHomEquiv (r'' := r'') hr' =
      ⟨fun m i ↦ CyclicOrderHom.sigmaInl (hr' i) m, fun F ↦ TotalCyclicOrderHom.sigmaGlue hr' F,
       (sigmaCyclicOrderHomEquiv hr').left_inv, (sigmaCyclicOrderHomEquiv hr').right_inv⟩ := rfl

/-- Applying `sigmaCyclicOrderHomEquiv hr'` extracts the `i`-th summand restriction. -/
@[simp, grind =]
lemma sigmaCyclicOrderHomEquiv_apply (hr' : ∀ i : ι, IsTotalCyclicOrder (r' i))
    (m : CyclicOrderHom (sigmaRel r') r'') (i : ι) :
    sigmaCyclicOrderHomEquiv hr' m i = CyclicOrderHom.sigmaInl (hr' i) m := rfl

/-- Applying the inverse of `sigmaCyclicOrderHomEquiv hr'` glues the family `F` via
`TotalCyclicOrderHom.sigmaGlue`. -/
lemma sigmaCyclicOrderHomEquiv_symm_apply (hr' : ∀ i : ι, IsTotalCyclicOrder (r' i))
    (F : ∀ i : ι, TotalCyclicOrderHom (r' i) r'') :
    (sigmaCyclicOrderHomEquiv hr').symm F = TotalCyclicOrderHom.sigmaGlue hr' F := rfl

/-- Evaluating the underlying map of `(sigmaCyclicOrderHomEquiv hr').symm F` evaluates
`(F z.1).toFun z.2`. -/
@[simp, grind =]
lemma sigmaCyclicOrderHomEquiv_symm_apply_toFun (hr' : ∀ i : ι, IsTotalCyclicOrder (r' i))
    (F : ∀ i : ι, TotalCyclicOrderHom (r' i) r'') (z : Σ i, C' i) :
    ((sigmaCyclicOrderHomEquiv hr').symm F).toFun z = (F z.1).toFun z.2 := rfl

/-- The fiber relation of `(sigmaCyclicOrderHomEquiv hr').symm F` is `sigmaGlueFiberLE`. -/
@[simp, grind =]
lemma sigmaCyclicOrderHomEquiv_symm_apply_leFib (hr' : ∀ i : ι, IsTotalCyclicOrder (r' i))
    (F : ∀ i : ι, TotalCyclicOrderHom (r' i) r'') (c : C'') :
    ((sigmaCyclicOrderHomEquiv hr').symm F).leFib c =
      sigmaGlueFiberLE (fun i ↦ (F i).toFun) (fun i ↦ (F i).leFib) c := rfl

end SigmaMorphisms

end IndexedCoproduct

section BinaryCoproduct

variable {C'₁ C'₂ C'' : Type*}

/-- Restriction of fiber `LE` relations on $\sigma : C'_1 \oplus C'_2 \to C''$ to the left summand
along `Sum.inl`. -/
@[expose, instance_reducible]
def sumInlFiberLE (σ : C'₁ ⊕ C'₂ → C'') (leFib : ∀ c : C'', LE {z : C'₁ ⊕ C'₂ // σ z = c})
    (c : C'') : LE {x : C'₁ // σ (.inl x) = c} where
  le u v := @LE.le {z : C'₁ ⊕ C'₂ // σ z = c} (leFib c) ⟨.inl u.1, u.2⟩ ⟨.inl v.1, v.2⟩

/-- Definitional unfolding of `sumInlFiberLE`. -/
lemma sumInlFiberLE_def (σ : C'₁ ⊕ C'₂ → C'') (leFib : ∀ c, LE {z // σ z = c}) (c : C'') :
    sumInlFiberLE σ leFib c = ⟨fun u v ↦ @LE.le _ (leFib c) ⟨.inl u.1, u.2⟩ ⟨.inl v.1, v.2⟩⟩ := rfl

/-- Order comparison in `sumInlFiberLE σ leFib c` coincides with comparison in `leFib c` on the
left summand. -/
@[simp, grind =]
lemma sumInlFiberLE_le_iff {σ : C'₁ ⊕ C'₂ → C''}
    {leFib : ∀ c : C'', LE {z : C'₁ ⊕ C'₂ // σ z = c}}
    {c : C''} {u v : {x : C'₁ // σ (.inl x) = c}} :
    @LE.le _ (sumInlFiberLE σ leFib c) u v ↔
      @LE.le _ (leFib c) ⟨.inl u.1, u.2⟩ ⟨.inl v.1, v.2⟩ := Iff.rfl

/-- Restriction of fiber `LE` relations on $\sigma : C'_1 \oplus C'_2 \to C''$ to the right summand
along `Sum.inr`. -/
@[expose, instance_reducible]
def sumInrFiberLE (σ : C'₁ ⊕ C'₂ → C'') (leFib : ∀ c : C'', LE {z : C'₁ ⊕ C'₂ // σ z = c})
    (c : C'') : LE {y : C'₂ // σ (.inr y) = c} where
  le u v := @LE.le {z : C'₁ ⊕ C'₂ // σ z = c} (leFib c) ⟨.inr u.1, u.2⟩ ⟨.inr v.1, v.2⟩

/-- Definitional unfolding of `sumInrFiberLE`. -/
lemma sumInrFiberLE_def (σ : C'₁ ⊕ C'₂ → C'') (leFib : ∀ c, LE {z // σ z = c}) (c : C'') :
    sumInrFiberLE σ leFib c = ⟨fun u v ↦ @LE.le _ (leFib c) ⟨.inr u.1, u.2⟩ ⟨.inr v.1, v.2⟩⟩ := rfl

/-- Order comparison in `sumInrFiberLE σ leFib c` coincides with comparison in `leFib c` on the
right summand. -/
@[simp, grind =]
lemma sumInrFiberLE_le_iff {σ : C'₁ ⊕ C'₂ → C''}
    {leFib : ∀ c : C'', LE {z : C'₁ ⊕ C'₂ // σ z = c}}
    {c : C''} {u v : {y : C'₂ // σ (.inr y) = c}} :
    @LE.le _ (sumInrFiberLE σ leFib c) u v ↔
      @LE.le _ (leFib c) ⟨.inr u.1, u.2⟩ ⟨.inr v.1, v.2⟩ := Iff.rfl

/-- Glued fiber `LE` relation on $\{z \in C'_1 \oplus C'_2 \mid \mathrm{Sum.elim}(\sigma_1,
\sigma_2)(z) = c\}$, relating only pairs in the same summand. -/
@[expose, instance_reducible]
def sumGlueFiberLE (σ₁ : C'₁ → C'') (σ₂ : C'₂ → C'')
    (le₁ : ∀ c : C'', LE {x : C'₁ // σ₁ x = c})
    (le₂ : ∀ c : C'', LE {y : C'₂ // σ₂ y = c})
    (c : C'') : LE {z : C'₁ ⊕ C'₂ // Sum.elim σ₁ σ₂ z = c} where
  le u v :=
    (∃ x₁ x₂ : C'₁, u.1 = .inl x₁ ∧ v.1 = .inl x₂ ∧ fiberLE σ₁ le₁ x₁ x₂) ∨
    (∃ y₁ y₂ : C'₂, u.1 = .inr y₁ ∧ v.1 = .inr y₂ ∧ fiberLE σ₂ le₂ y₁ y₂)

/-- Definitional unfolding of `sumGlueFiberLE`. -/
lemma sumGlueFiberLE_def (σ₁ : C'₁ → C'') (σ₂ : C'₂ → C'')
    (le₁ : ∀ c : C'', LE {x : C'₁ // σ₁ x = c})
    (le₂ : ∀ c : C'', LE {y : C'₂ // σ₂ y = c}) (c : C'') :
    sumGlueFiberLE σ₁ σ₂ le₁ le₂ c =
      ⟨fun u v ↦
        (∃ x₁ x₂ : C'₁, u.1 = .inl x₁ ∧ v.1 = .inl x₂ ∧ fiberLE σ₁ le₁ x₁ x₂) ∨
        (∃ y₁ y₂ : C'₂, u.1 = .inr y₁ ∧ v.1 = .inr y₂ ∧ fiberLE σ₂ le₂ y₁ y₂)⟩ := rfl

/-- Characterization of order comparison in `sumGlueFiberLE`. -/
lemma sumGlueFiberLE_le_iff {σ₁ : C'₁ → C''} {σ₂ : C'₂ → C''}
    {le₁ : ∀ c : C'', LE {x : C'₁ // σ₁ x = c}}
    {le₂ : ∀ c : C'', LE {y : C'₂ // σ₂ y = c}}
    {c : C''} {u v : {z : C'₁ ⊕ C'₂ // Sum.elim σ₁ σ₂ z = c}} :
    @LE.le _ (sumGlueFiberLE σ₁ σ₂ le₁ le₂ c) u v ↔
      (∃ x₁ x₂ : C'₁, u.1 = .inl x₁ ∧ v.1 = .inl x₂ ∧ fiberLE σ₁ le₁ x₁ x₂) ∨
      (∃ y₁ y₂ : C'₂, u.1 = .inr y₁ ∧ v.1 = .inr y₂ ∧ fiberLE σ₂ le₂ y₁ y₂) := Iff.rfl

/-- Within the left summand, `sumGlueFiberLE` agrees with `le₁ c`. -/
@[simp]
lemma sumGlueFiberLE_inl_same {σ₁ : C'₁ → C''} {σ₂ : C'₂ → C''}
    {le₁ : ∀ c : C'', LE {x : C'₁ // σ₁ x = c}} {le₂ : ∀ c : C'', LE {y : C'₂ // σ₂ y = c}}
    {c : C''} {x₁ x₂ : C'₁} (hx₁ : σ₁ x₁ = c) (hx₂ : σ₁ x₂ = c) :
    @LE.le _ (sumGlueFiberLE σ₁ σ₂ le₁ le₂ c) ⟨.inl x₁, hx₁⟩ ⟨.inl x₂, hx₂⟩ ↔
      @LE.le _ (le₁ c) ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ := by
  rw [sumGlueFiberLE_le_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨x₁, x₂, rfl, rfl, (fiberLE_iff_of_map_eq hx₁ hx₂).mpr h⟩⟩
  rcases h with ⟨a₁, a₂, ha₁, ha₂, hf⟩ | ⟨_, _, hy₁, _, _⟩
  · injection ha₁ with ha₁'; injection ha₂ with ha₂'; subst ha₁' ha₂'
    exact (fiberLE_iff_of_map_eq hx₁ hx₂).mp hf
  · cases hy₁

/-- Within the right summand, `sumGlueFiberLE` agrees with `le₂ c`. -/
@[simp]
lemma sumGlueFiberLE_inr_same {σ₁ : C'₁ → C''} {σ₂ : C'₂ → C''}
    {le₁ : ∀ c : C'', LE {x : C'₁ // σ₁ x = c}} {le₂ : ∀ c : C'', LE {y : C'₂ // σ₂ y = c}}
    {c : C''} {y₁ y₂ : C'₂} (hy₁ : σ₂ y₁ = c) (hy₂ : σ₂ y₂ = c) :
    @LE.le _ (sumGlueFiberLE σ₁ σ₂ le₁ le₂ c) ⟨.inr y₁, hy₁⟩ ⟨.inr y₂, hy₂⟩ ↔
      @LE.le _ (le₂ c) ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ := by
  rw [sumGlueFiberLE_le_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr ⟨y₁, y₂, rfl, rfl, (fiberLE_iff_of_map_eq hy₁ hy₂).mpr h⟩⟩
  rcases h with ⟨_, _, hx₁, _, _⟩ | ⟨b₁, b₂, hb₁, hb₂, hf⟩
  · cases hx₁
  · injection hb₁ with hb₁'; injection hb₂ with hb₂'; subst hb₁' hb₂'
    exact (fiberLE_iff_of_map_eq hy₁ hy₂).mp hf

/-- Elements in opposite summands are never related in `sumGlueFiberLE`. -/
@[simp]
lemma sumGlueFiberLE_inl_inr_iff {σ₁ : C'₁ → C''} {σ₂ : C'₂ → C''}
    {le₁ : ∀ c : C'', LE {x : C'₁ // σ₁ x = c}} {le₂ : ∀ c : C'', LE {y : C'₂ // σ₂ y = c}}
    {c : C''} {x : C'₁} {y : C'₂} (hx : σ₁ x = c) (hy : σ₂ y = c) :
    @LE.le _ (sumGlueFiberLE σ₁ σ₂ le₁ le₂ c) ⟨.inl x, hx⟩ ⟨.inr y, hy⟩ ↔ False := by
  rw [sumGlueFiberLE_le_iff]
  refine iff_false_intro ?_
  rintro (⟨_, _, _, h, _⟩ | ⟨_, _, h, _, _⟩) <;> cases h

/-- Elements in opposite summands (right before left) are never related in `sumGlueFiberLE`. -/
@[simp]
lemma sumGlueFiberLE_inr_inl_iff {σ₁ : C'₁ → C''} {σ₂ : C'₂ → C''}
    {le₁ : ∀ c : C'', LE {x : C'₁ // σ₁ x = c}} {le₂ : ∀ c : C'', LE {y : C'₂ // σ₂ y = c}}
    {c : C''} {y : C'₂} {x : C'₁} (hy : σ₂ y = c) (hx : σ₁ x = c) :
    @LE.le _ (sumGlueFiberLE σ₁ σ₂ le₁ le₂ c) ⟨.inr y, hy⟩ ⟨.inl x, hx⟩ ↔ False := by
  rw [sumGlueFiberLE_le_iff]
  refine iff_false_intro ?_
  rintro (⟨_, _, h, _, _⟩ | ⟨_, _, _, h, _⟩) <;> cases h

section SumMorphisms

variable {r'₁ : C'₁ → C'₁ → C'₁ → Prop} {r'₂ : C'₂ → C'₂ → C'₂ → Prop}
  {r'' : C'' → C'' → C'' → Prop}

namespace IsCyclicOrderHom

/-- Restricting a partial cyclic order morphism out of `sumRel r'₁ r'₂` along `Sum.inl` yields a
total cyclic order morphism when $r'_1$ is a total cyclic order, with no assumption on $r''$. -/
theorem sumInl {σ : C'₁ ⊕ C'₂ → C''}
    {leFib : ∀ c : C'', LE {z : C'₁ ⊕ C'₂ // σ z = c}}
    (hr'₁ : IsTotalCyclicOrder r'₁) (hm : IsCyclicOrderHom (sumRel r'₁ r'₂) r'' σ leFib) :
    IsTotalCyclicOrderHom r'₁ r'' (fun x ↦ σ (.inl x)) (sumInlFiberLE σ leFib) :=
  isTotalCyclicOrderHom_comp_of_injective (Sum.inl : C'₁ → C'₁ ⊕ C'₂) Sum.inl_injective
    (fun _ _ _ ↦ sumRel_inl_inl_inl) hr'₁ (fun _ _ _ ↦ Iff.rfl) hm

/-- Restricting a partial cyclic order morphism out of `sumRel r'₁ r'₂` along `Sum.inr` yields a
total cyclic order morphism when $r'_2$ is a total cyclic order, with no assumption on $r''$. -/
theorem sumInr {σ : C'₁ ⊕ C'₂ → C''}
    {leFib : ∀ c : C'', LE {z : C'₁ ⊕ C'₂ // σ z = c}}
    (hr'₂ : IsTotalCyclicOrder r'₂) (hm : IsCyclicOrderHom (sumRel r'₁ r'₂) r'' σ leFib) :
    IsTotalCyclicOrderHom r'₂ r'' (fun y ↦ σ (.inr y)) (sumInrFiberLE σ leFib) :=
  isTotalCyclicOrderHom_comp_of_injective (Sum.inr : C'₂ → C'₁ ⊕ C'₂) Sum.inr_injective
    (fun _ _ _ ↦ sumRel_inr_inr_inr) hr'₂ (fun _ _ _ ↦ Iff.rfl) hm

end IsCyclicOrderHom

namespace CyclicOrderHom

/-- Bundled left-summand restriction of a `CyclicOrderHom (sumRel r'₁ r'₂) r''`. -/
@[expose]
def sumInl (hr'₁ : IsTotalCyclicOrder r'₁)
    (m : CyclicOrderHom (sumRel r'₁ r'₂) r'') : TotalCyclicOrderHom r'₁ r'' where
  toFun x := m.toFun (.inl x)
  leFib := sumInlFiberLE m.toFun m.leFib
  isTotalCyclicOrderHom' := IsCyclicOrderHom.sumInl hr'₁ m.isCyclicOrderHom

/-- Definitional unfolding of `CyclicOrderHom.sumInl`. -/
lemma sumInl_def (hr'₁ : IsTotalCyclicOrder r'₁)
    (m : CyclicOrderHom (sumRel r'₁ r'₂) r'') :
    sumInl hr'₁ m = ⟨fun x ↦ m.toFun (.inl x), sumInlFiberLE m.toFun m.leFib,
      IsCyclicOrderHom.sumInl hr'₁ m.isCyclicOrderHom⟩ := rfl

/-- Evaluating the underlying map of `CyclicOrderHom.sumInl hr'₁ m` restricts `m.toFun` to
`Sum.inl`. -/
@[simp, grind =]
lemma sumInl_toFun (hr'₁ : IsTotalCyclicOrder r'₁)
    (m : CyclicOrderHom (sumRel r'₁ r'₂) r'') (x : C'₁) :
    (sumInl hr'₁ m).toFun x = m.toFun (.inl x) := rfl

/-- The fiber relation of `CyclicOrderHom.sumInl hr'₁ m` is `sumInlFiberLE m.toFun m.leFib`. -/
@[simp, grind =]
lemma sumInl_leFib (hr'₁ : IsTotalCyclicOrder r'₁)
    (m : CyclicOrderHom (sumRel r'₁ r'₂) r'') (c : C'') :
    (sumInl hr'₁ m).leFib c = sumInlFiberLE m.toFun m.leFib c := rfl

/-- Bundled right-summand restriction of a `CyclicOrderHom (sumRel r'₁ r'₂) r''`. -/
@[expose]
def sumInr (hr'₂ : IsTotalCyclicOrder r'₂)
    (m : CyclicOrderHom (sumRel r'₁ r'₂) r'') : TotalCyclicOrderHom r'₂ r'' where
  toFun y := m.toFun (.inr y)
  leFib := sumInrFiberLE m.toFun m.leFib
  isTotalCyclicOrderHom' := IsCyclicOrderHom.sumInr hr'₂ m.isCyclicOrderHom

/-- Definitional unfolding of `CyclicOrderHom.sumInr`. -/
lemma sumInr_def (hr'₂ : IsTotalCyclicOrder r'₂)
    (m : CyclicOrderHom (sumRel r'₁ r'₂) r'') :
    sumInr hr'₂ m = ⟨fun y ↦ m.toFun (.inr y), sumInrFiberLE m.toFun m.leFib,
      IsCyclicOrderHom.sumInr hr'₂ m.isCyclicOrderHom⟩ := rfl

/-- Evaluating the underlying map of `CyclicOrderHom.sumInr hr'₂ m` restricts `m.toFun` to
`Sum.inr`. -/
@[simp, grind =]
lemma sumInr_toFun (hr'₂ : IsTotalCyclicOrder r'₂)
    (m : CyclicOrderHom (sumRel r'₁ r'₂) r'') (y : C'₂) :
    (sumInr hr'₂ m).toFun y = m.toFun (.inr y) := rfl

/-- The fiber relation of `CyclicOrderHom.sumInr hr'₂ m` is `sumInrFiberLE m.toFun m.leFib`. -/
@[simp, grind =]
lemma sumInr_leFib (hr'₂ : IsTotalCyclicOrder r'₂)
    (m : CyclicOrderHom (sumRel r'₁ r'₂) r'') (c : C'') :
    (sumInr hr'₂ m).leFib c = sumInrFiberLE m.toFun m.leFib c := rfl

end CyclicOrderHom

namespace IsTotalCyclicOrderHom

/-- Gluing a pair of total cyclic order morphisms out of totally cyclically ordered $(C'_1, r'_1)$
and $(C'_2, r'_2)$ yields a partial cyclic order morphism out of `sumRel r'₁ r'₂`, with no
assumption on $r''$. -/
theorem sumGlue (hr'₁ : IsTotalCyclicOrder r'₁)
    (hr'₂ : IsTotalCyclicOrder r'₂) {σ₁ : C'₁ → C''} {σ₂ : C'₂ → C''}
    {le₁ : ∀ c : C'', LE {x : C'₁ // σ₁ x = c}} {le₂ : ∀ c : C'', LE {y : C'₂ // σ₂ y = c}}
    (hm₁ : IsTotalCyclicOrderHom r'₁ r'' σ₁ le₁) (hm₂ : IsTotalCyclicOrderHom r'₂ r'' σ₂ le₂) :
    IsCyclicOrderHom (sumRel r'₁ r'₂) r'' (Sum.elim σ₁ σ₂) (sumGlueFiberLE σ₁ σ₂ le₁ le₂) := by
  refine ⟨fun T hrT ↦ ?_, fun z₁ z₂ ⟨_, hle⟩ ↦ ?_⟩
  · -- Step 1: Any totally cyclically ordered subset `T` is empty or contained in one summand.
    by_cases hne : Nonempty T
    · rcases hne with ⟨⟨x₀ | y₀, h₀⟩⟩
      · refine restrict_of_subset_range (Sum.inl : C'₁ → C'₁ ⊕ C'₂) Sum.inl_injective
          (rA := r'₁) (rB := sumRel r'₁ r'₂) (fun _ _ _ ↦ Iff.rfl) (Sum.elim σ₁ σ₂)
          (sumGlueFiberLE σ₁ σ₂ le₁ le₂)
          (fun h₁ h₂ ↦ (sumGlueFiberLE_inl_same (le₁ := le₁) (le₂ := le₂) h₁ h₂).symm) hm₁ ?_
        rintro ⟨x | y, hz⟩
        · exact ⟨x, rfl⟩
        · exact absurd (hrT.refl_left ⟨.inr y, hz⟩ ⟨.inl x₀, h₀⟩) sumRel_inr_inr_inl
      · refine restrict_of_subset_range (Sum.inr : C'₂ → C'₁ ⊕ C'₂) Sum.inr_injective
          (rA := r'₂) (rB := sumRel r'₁ r'₂) (fun _ _ _ ↦ Iff.rfl) (Sum.elim σ₁ σ₂)
          (sumGlueFiberLE σ₁ σ₂ le₁ le₂)
          (fun h₁ h₂ ↦ (sumGlueFiberLE_inr_same (le₁ := le₁) (le₂ := le₂) h₁ h₂).symm) hm₂ ?_
        rintro ⟨x | y, hz⟩
        · exact absurd (hrT.refl_left ⟨.inl x, hz⟩ ⟨.inr y₀, h₀⟩) sumRel_inl_inl_inr
        · exact ⟨y, rfl⟩
    · have : IsEmpty T := not_nonempty_iff.mp hne
      exact isTotalCyclicOrderHom_of_isEmpty _ _ _ _
  · -- Step 2: Any pair related by `sumGlueFiberLE` lies in `Set.range Sum.inl` or `Sum.inr`.
    rcases hle with ⟨x₁, x₂, hx₁, hx₂, _⟩ | ⟨y₁, y₂, hy₁, hy₂, _⟩
    · dsimp only at hx₁ hx₂
      exact ⟨Set.range Sum.inl,
        isTotalCyclicOrder_comap_range_of_injective (f := (Sum.inl : C'₁ → C'₁ ⊕ C'₂))
          (rB := sumRel r'₁ r'₂) Sum.inl_injective hr'₁ (fun _ _ _ ↦ sumRel_inl_inl_inl),
        ⟨x₁, hx₁.symm⟩, ⟨x₂, hx₂.symm⟩⟩
    · dsimp only at hy₁ hy₂
      exact ⟨Set.range Sum.inr,
        isTotalCyclicOrder_comap_range_of_injective (f := (Sum.inr : C'₂ → C'₁ ⊕ C'₂))
          (rB := sumRel r'₁ r'₂) Sum.inr_injective hr'₂ (fun _ _ _ ↦ sumRel_inr_inr_inr),
        ⟨y₁, hy₁.symm⟩, ⟨y₂, hy₂.symm⟩⟩

end IsTotalCyclicOrderHom

namespace TotalCyclicOrderHom

/-- Bundled gluing of `TotalCyclicOrderHom r'₁ r''` and `TotalCyclicOrderHom r'₂ r''` into a
`CyclicOrderHom (sumRel r'₁ r'₂) r''`. -/
@[expose]
def sumGlue (hr'₁ : IsTotalCyclicOrder r'₁) (hr'₂ : IsTotalCyclicOrder r'₂)
    (m₁ : TotalCyclicOrderHom r'₁ r'') (m₂ : TotalCyclicOrderHom r'₂ r'') :
    CyclicOrderHom (sumRel r'₁ r'₂) r'' where
  toFun := Sum.elim m₁.toFun m₂.toFun
  leFib := sumGlueFiberLE m₁.toFun m₂.toFun m₁.leFib m₂.leFib
  isCyclicOrderHom' :=
    IsTotalCyclicOrderHom.sumGlue hr'₁ hr'₂ m₁.isTotalCyclicOrderHom m₂.isTotalCyclicOrderHom

/-- Definitional unfolding of `TotalCyclicOrderHom.sumGlue`. -/
lemma sumGlue_def (hr'₁ : IsTotalCyclicOrder r'₁)
    (hr'₂ : IsTotalCyclicOrder r'₂)
    (m₁ : TotalCyclicOrderHom r'₁ r'') (m₂ : TotalCyclicOrderHom r'₂ r'') :
    sumGlue hr'₁ hr'₂ m₁ m₂ =
      ⟨Sum.elim m₁.toFun m₂.toFun, sumGlueFiberLE m₁.toFun m₂.toFun m₁.leFib m₂.leFib,
        IsTotalCyclicOrderHom.sumGlue hr'₁ hr'₂ m₁.isTotalCyclicOrderHom
          m₂.isTotalCyclicOrderHom⟩ := rfl

/-- Evaluating the underlying map of `TotalCyclicOrderHom.sumGlue` applies `Sum.elim` to
`m₁.toFun` and `m₂.toFun`. -/
@[simp, grind =]
lemma sumGlue_toFun (hr'₁ : IsTotalCyclicOrder r'₁)
    (hr'₂ : IsTotalCyclicOrder r'₂)
    (m₁ : TotalCyclicOrderHom r'₁ r'') (m₂ : TotalCyclicOrderHom r'₂ r'') (z : C'₁ ⊕ C'₂) :
    (sumGlue hr'₁ hr'₂ m₁ m₂).toFun z = Sum.elim m₁.toFun m₂.toFun z := rfl

/-- The fiber relation of `TotalCyclicOrderHom.sumGlue` is `sumGlueFiberLE`. -/
@[simp, grind =]
lemma sumGlue_leFib (hr'₁ : IsTotalCyclicOrder r'₁)
    (hr'₂ : IsTotalCyclicOrder r'₂)
    (m₁ : TotalCyclicOrderHom r'₁ r'') (m₂ : TotalCyclicOrderHom r'₂ r'') (c : C'') :
    (sumGlue hr'₁ hr'₂ m₁ m₂).leFib c =
      sumGlueFiberLE m₁.toFun m₂.toFun m₁.leFib m₂.leFib c := rfl

end TotalCyclicOrderHom

/-- Universal binary coproduct equivalence: restricting along `Sum.inl` and `Sum.inr` establishes a
canonical bijection between `CyclicOrderHom (sumRel r'₁ r'₂) r''` and
`TotalCyclicOrderHom r'₁ r'' × TotalCyclicOrderHom r'₂ r''`, with no assumption on $r''$. -/
@[expose]
def sumCyclicOrderHomEquiv (hr'₁ : IsTotalCyclicOrder r'₁) (hr'₂ : IsTotalCyclicOrder r'₂) :
    CyclicOrderHom (sumRel r'₁ r'₂) r'' ≃
      TotalCyclicOrderHom r'₁ r'' × TotalCyclicOrderHom r'₂ r'' where
  toFun m := (CyclicOrderHom.sumInl hr'₁ m, CyclicOrderHom.sumInr hr'₂ m)
  invFun p := TotalCyclicOrderHom.sumGlue hr'₁ hr'₂ p.1 p.2
  left_inv m := by
    rcases m with ⟨σ, le, hm⟩
    simp only [TotalCyclicOrderHom.sumGlue_def, CyclicOrderHom.sumInl_def,
      CyclicOrderHom.sumInr_def]
    -- Step 1: Identify underlying map `Sum.elim` with `σ` and fiber relations via support.
    have hfn : Sum.elim (fun x ↦ σ (.inl x)) (fun y ↦ σ (.inr y)) = σ := by
      funext z; cases z <;> rfl
    refine _root_.Order.Circular.CyclicOrderHom.ext_iff_leFib hfn fun c u v ↦ ?_
    dsimp only; rw [sumGlueFiberLE_le_iff]
    refine ⟨fun h ↦ ?_, fun hle ↦ ?_⟩
    · rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
      rcases h with ⟨x₁, x₂, hx₁, hx₂, hfib⟩ | ⟨y₁, y₂, hy₁, hy₂, hfib⟩
      · dsimp only at hx₁ hx₂; subst hx₁ hx₂
        exact (fiberLE_iff_of_map_eq (σ := fun x ↦ σ (.inl x))
          (leFib := sumInlFiberLE σ le) hu hv).mp hfib
      · dsimp only at hy₁ hy₂; subst hy₁ hy₂
        exact (fiberLE_iff_of_map_eq (σ := fun y ↦ σ (.inr y))
          (leFib := sumInrFiberLE σ le) hu hv).mp hfib
    · have hu_m : σ u.1 = c := (congrFun hfn u.1).symm.trans u.2
      have hv_m : σ v.1 = c := (congrFun hfn v.1).symm.trans v.2
      have hfib : fiberLE σ le u.1 v.1 := (fiberLE_iff_of_map_eq hu_m hv_m).mpr hle
      obtain ⟨T, hrT, huT, hvT⟩ := hm.2 hfib
      have hrel : sumRel r'₁ r'₂ u.1 u.1 v.1 := hrT.refl_left ⟨u.1, huT⟩ ⟨v.1, hvT⟩
      rcases u with ⟨x₁ | y₁, hu⟩ <;> rcases v with ⟨x₂ | y₂, hv⟩
      · exact Or.inl ⟨x₁, x₂, rfl, rfl, (fiberLE_iff_of_map_eq (σ := fun x ↦ σ (.inl x))
          (leFib := sumInlFiberLE σ le) hu_m hv_m).mpr hle⟩
      · exact absurd hrel sumRel_inl_inl_inr
      · exact absurd hrel sumRel_inr_inr_inl
      · exact Or.inr ⟨y₁, y₂, rfl, rfl, (fiberLE_iff_of_map_eq (σ := fun y ↦ σ (.inr y))
          (leFib := sumInrFiberLE σ le) hu_m hv_m).mpr hle⟩
  right_inv p := by
    -- Step 2: Restricting a glued pair recovers both component morphisms on fibers.
    rcases p with ⟨⟨σ₁, le₁, hm₁⟩, ⟨σ₂, le₂, hm₂⟩⟩
    simp only [CyclicOrderHom.sumInl_def, CyclicOrderHom.sumInr_def,
      TotalCyclicOrderHom.sumGlue_def]
    exact Prod.ext
      (_root_.Order.Circular.TotalCyclicOrderHom.ext rfl
        (heq_of_eq (funext fun c ↦ fiberLE_at_ext fun u v ↦ sumGlueFiberLE_inl_same u.2 v.2)))
      (_root_.Order.Circular.TotalCyclicOrderHom.ext rfl
        (heq_of_eq (funext fun c ↦ fiberLE_at_ext fun u v ↦ sumGlueFiberLE_inr_same u.2 v.2)))

/-- Definitional unfolding of `sumCyclicOrderHomEquiv`. -/
lemma sumCyclicOrderHomEquiv_def (hr'₁ : IsTotalCyclicOrder r'₁) (hr'₂ : IsTotalCyclicOrder r'₂) :
    sumCyclicOrderHomEquiv (r'' := r'') hr'₁ hr'₂ =
      ⟨fun m ↦ (CyclicOrderHom.sumInl hr'₁ m, CyclicOrderHom.sumInr hr'₂ m),
       fun p ↦ TotalCyclicOrderHom.sumGlue hr'₁ hr'₂ p.1 p.2,
       (sumCyclicOrderHomEquiv hr'₁ hr'₂).left_inv,
       (sumCyclicOrderHomEquiv hr'₁ hr'₂).right_inv⟩ := rfl

/-- The first projection of `sumCyclicOrderHomEquiv hr'₁ hr'₂ m` is the left-summand restriction
`CyclicOrderHom.sumInl hr'₁ m`. -/
@[simp, grind =]
lemma sumCyclicOrderHomEquiv_apply_fst (hr'₁ : IsTotalCyclicOrder r'₁)
    (hr'₂ : IsTotalCyclicOrder r'₂) (m : CyclicOrderHom (sumRel r'₁ r'₂) r'') :
    (sumCyclicOrderHomEquiv hr'₁ hr'₂ m).1 = CyclicOrderHom.sumInl hr'₁ m := rfl

/-- The second projection of `sumCyclicOrderHomEquiv hr'₁ hr'₂ m` is the right-summand restriction
`CyclicOrderHom.sumInr hr'₂ m`. -/
@[simp, grind =]
lemma sumCyclicOrderHomEquiv_apply_snd (hr'₁ : IsTotalCyclicOrder r'₁)
    (hr'₂ : IsTotalCyclicOrder r'₂) (m : CyclicOrderHom (sumRel r'₁ r'₂) r'') :
    (sumCyclicOrderHomEquiv hr'₁ hr'₂ m).2 = CyclicOrderHom.sumInr hr'₂ m := rfl

/-- Applying the inverse of `sumCyclicOrderHomEquiv hr'₁ hr'₂` glues `p.1` and `p.2` via
`TotalCyclicOrderHom.sumGlue`. -/
lemma sumCyclicOrderHomEquiv_symm_apply (hr'₁ : IsTotalCyclicOrder r'₁)
    (hr'₂ : IsTotalCyclicOrder r'₂)
    (p : TotalCyclicOrderHom r'₁ r'' × TotalCyclicOrderHom r'₂ r'') :
    (sumCyclicOrderHomEquiv hr'₁ hr'₂).symm p =
      TotalCyclicOrderHom.sumGlue hr'₁ hr'₂ p.1 p.2 := rfl

/-- Evaluating the underlying map of `(sumCyclicOrderHomEquiv hr'₁ hr'₂).symm p` applies
`Sum.elim p.1.toFun p.2.toFun`. -/
@[simp, grind =]
lemma sumCyclicOrderHomEquiv_symm_apply_toFun (hr'₁ : IsTotalCyclicOrder r'₁)
    (hr'₂ : IsTotalCyclicOrder r'₂)
    (p : TotalCyclicOrderHom r'₁ r'' × TotalCyclicOrderHom r'₂ r'') (z : C'₁ ⊕ C'₂) :
    ((sumCyclicOrderHomEquiv hr'₁ hr'₂).symm p).toFun z = Sum.elim p.1.toFun p.2.toFun z := rfl

/-- The fiber relation of `(sumCyclicOrderHomEquiv hr'₁ hr'₂).symm p` is `sumGlueFiberLE`. -/
@[simp, grind =]
lemma sumCyclicOrderHomEquiv_symm_apply_leFib (hr'₁ : IsTotalCyclicOrder r'₁)
    (hr'₂ : IsTotalCyclicOrder r'₂)
    (p : TotalCyclicOrderHom r'₁ r'' × TotalCyclicOrderHom r'₂ r'') (c : C'') :
    ((sumCyclicOrderHomEquiv hr'₁ hr'₂).symm p).leFib c =
      sumGlueFiberLE p.1.toFun p.2.toFun p.1.leFib p.2.leFib c := rfl

end SumMorphisms

end BinaryCoproduct

section MulticyclicDecomposition

private lemma sigma_mk_cast_snd {κ : Type*} {C'' : κ → Type*}
    (z : Σ j : κ, C'' j) {b : κ} (h : z.1 = b) :
    (⟨b, h ▸ z.2⟩ : Σ j : κ, C'' j) = z := by
  rcases z with ⟨j, y⟩; dsimp only at h ⊢; subst h; rfl

/-- Bundled component-preserving multicyclic order morphism between indexed families of ternary
cyclic relations $(C'_i, r'_i)_{i \in \iota}$ and $(C''_j, r''_j)_{j \in \kappa}$, consisting of a
component index map `compMap : ι → κ`, a carrier map `toFun : (Σ i, C' i) → (Σ j, C'' j)` sending
the $i$-th summand into the `compMap i`-th summand, fiber `LE` relations `leFib`, and a proof of
`IsCyclicOrderHom (sigmaRel r') (sigmaRel r'')`. -/
@[ext]
structure MulticyclicOrderHom {ι κ : Type*} {C' : ι → Type*} {C'' : κ → Type*}
    (r' : ∀ i : ι, C' i → C' i → C' i → Prop)
    (r'' : ∀ j : κ, C'' j → C'' j → C'' j → Prop) where
  /-- Component index map sending each source component index to its target component index. -/
  compMap : ι → κ
  /-- Underlying map between the indexed disjoint unions of carriers. -/
  toFun : (Σ i, C' i) → (Σ j, C'' j)
  /-- Binary `LE` relation on each fiber $\{z \mid \mathrm{toFun}(z) = d\}$. -/
  leFib : ∀ d : Σ j, C'' j, LE {z : Σ i, C' i // toFun z = d}
  /-- Compatibility of `toFun` with `compMap` on every source summand. -/
  map_fst : ∀ (i : ι) (x : C' i), (toFun ⟨i, x⟩).1 = compMap i
  /-- Proof that `toFun` and `leFib` form a partial cyclic order morphism between `sigmaRel`s. -/
  isCyclicOrderHom' : IsCyclicOrderHom (sigmaRel r') (sigmaRel r'') toFun leFib

namespace MulticyclicOrderHom

variable {ι κ : Type*} {C' : ι → Type*} {C'' : κ → Type*}
  {r' : ∀ i : ι, C' i → C' i → C' i → Prop} {r'' : ∀ j : κ, C'' j → C'' j → C'' j → Prop}

/-- Underlying `IsCyclicOrderHom` property of a `MulticyclicOrderHom`. -/
lemma isCyclicOrderHom (m : MulticyclicOrderHom r' r'') :
    IsCyclicOrderHom (sigmaRel r') (sigmaRel r'') m.toFun m.leFib :=
  m.isCyclicOrderHom'

/-- Underlying `CyclicOrderHom` of a `MulticyclicOrderHom`. -/
@[expose]
def toCyclicOrderHom (m : MulticyclicOrderHom r' r'') :
    CyclicOrderHom (sigmaRel r') (sigmaRel r'') :=
  ⟨m.toFun, m.leFib, m.isCyclicOrderHom'⟩

/-- Definitional unfolding of `MulticyclicOrderHom.toCyclicOrderHom`. -/
lemma toCyclicOrderHom_def (m : MulticyclicOrderHom r' r'') :
    m.toCyclicOrderHom = ⟨m.toFun, m.leFib, m.isCyclicOrderHom'⟩ := rfl

/-- The underlying map of `m.toCyclicOrderHom` coincides with `m.toFun`. -/
@[simp, grind =]
lemma toCyclicOrderHom_toFun (m : MulticyclicOrderHom r' r'') (z : Σ i, C' i) :
    m.toCyclicOrderHom.toFun z = m.toFun z := rfl

/-- The fiber relation of `m.toCyclicOrderHom` coincides with `m.leFib`. -/
@[simp, grind =]
lemma toCyclicOrderHom_leFib (m : MulticyclicOrderHom r' r'') (d : Σ j, C'' j) :
    m.toCyclicOrderHom.leFib d = m.leFib d := rfl

/-- Projecting `compMap` from a `MulticyclicOrderHom.mk` recovers the given component index map. -/
@[simp]
lemma mk_compMap (compMap : ι → κ) (toFun : (Σ i, C' i) → (Σ j, C'' j))
    (leFib : ∀ d : Σ j, C'' j, LE {z : Σ i, C' i // toFun z = d})
    (hmap : ∀ (i : ι) (x : C' i), (toFun ⟨i, x⟩).1 = compMap i)
    (hm : IsCyclicOrderHom (sigmaRel r') (sigmaRel r'') toFun leFib) (i : ι) :
    (MulticyclicOrderHom.mk compMap toFun leFib hmap hm).compMap i = compMap i := rfl

/-- Evaluating `toFun` on a `MulticyclicOrderHom.mk` recovers the given carrier map. -/
@[simp]
lemma mk_toFun (compMap : ι → κ) (toFun : (Σ i, C' i) → (Σ j, C'' j))
    (leFib : ∀ d : Σ j, C'' j, LE {z : Σ i, C' i // toFun z = d})
    (hmap : ∀ (i : ι) (x : C' i), (toFun ⟨i, x⟩).1 = compMap i)
    (hm : IsCyclicOrderHom (sigmaRel r') (sigmaRel r'') toFun leFib) (z : Σ i, C' i) :
    (MulticyclicOrderHom.mk compMap toFun leFib hmap hm).toFun z = toFun z := rfl

/-- Projecting `leFib` from a `MulticyclicOrderHom.mk` recovers the given fiber relation. -/
@[simp]
lemma mk_leFib (compMap : ι → κ) (toFun : (Σ i, C' i) → (Σ j, C'' j))
    (leFib : ∀ d : Σ j, C'' j, LE {z : Σ i, C' i // toFun z = d})
    (hmap : ∀ (i : ι) (x : C' i), (toFun ⟨i, x⟩).1 = compMap i)
    (hm : IsCyclicOrderHom (sigmaRel r') (sigmaRel r'') toFun leFib) (d : Σ j, C'' j) :
    (MulticyclicOrderHom.mk compMap toFun leFib hmap hm).leFib d = leFib d := rfl

/-- Extensionality for `MulticyclicOrderHom` via component-map equality, carrier-map equality, and
pointwise fiber `LE` equivalence. -/
lemma ext_iff_leFib {m₁ m₂ : MulticyclicOrderHom r' r''}
    (hu : m₁.compMap = m₂.compMap) (hσ : m₁.toFun = m₂.toFun)
    (hle : ∀ (d : Σ j, C'' j) (u v : {z : Σ i, C' i // m₁.toFun z = d}),
      @LE.le _ (m₁.leFib d) u v ↔ @LE.le _ (m₂.leFib d) ⟨u.1, hσ ▸ u.2⟩ ⟨v.1, hσ ▸ v.2⟩) :
    m₁ = m₂ := by
  rcases m₁ with ⟨u₁, σ₁, le₁, hf₁, hm₁⟩; rcases m₂ with ⟨u₂, σ₂, le₂, hf₂, hm₂⟩
  dsimp only at hu hσ hle; subst hu hσ
  exact MulticyclicOrderHom.ext rfl rfl (heq_of_eq (funext fun d ↦ fiberLE_at_ext (hle d)))

/-- Reconstructing `m.toFun ⟨i, x⟩` from `m.compMap i` and the transported second coordinate. -/
lemma sigma_mk_compFun (m : MulticyclicOrderHom r' r'') (i : ι) (x : C' i) :
    (⟨m.compMap i, m.map_fst i x ▸ (m.toFun ⟨i, x⟩).2⟩ : Σ j, C'' j) = m.toFun ⟨i, x⟩ :=
  sigma_mk_cast_snd (m.toFun ⟨i, x⟩) (m.map_fst i x)

/-- Unbundled `IsTotalCyclicOrderHom` property of the $i$-th component map of a
`MulticyclicOrderHom` when $r'_i$ is a total cyclic order. -/
theorem isTotalCyclicOrderHom_component {i : ι} (hri : IsTotalCyclicOrder (r' i))
    (m : MulticyclicOrderHom r' r'') :
    IsTotalCyclicOrderHom (r' i) (r'' (m.compMap i))
      (fun x : C' i ↦ m.map_fst i x ▸ (m.toFun ⟨i, x⟩).2)
      (precompTargetFiberLE (fun x : C' i ↦ m.map_fst i x ▸ (m.toFun ⟨i, x⟩).2)
        (Sigma.mk (m.compMap i))
        (fun d ↦ ⟨fun u v ↦ @LE.le _ (m.leFib d)
          ⟨⟨i, u.1⟩, (m.sigma_mk_compFun i u.1).symm.trans u.2⟩
          ⟨⟨i, v.1⟩, (m.sigma_mk_compFun i v.1).symm.trans v.2⟩⟩)) := by
  have hinl : IsTotalCyclicOrderHom (r' i) (sigmaRel r'')
      (fun x : C' i ↦ Sigma.mk (m.compMap i) (m.map_fst i x ▸ (m.toFun ⟨i, x⟩).2))
      (fun d ↦ ⟨fun u v ↦ @LE.le _ (m.leFib d)
        ⟨⟨i, u.1⟩, (m.sigma_mk_compFun i u.1).symm.trans u.2⟩
        ⟨⟨i, v.1⟩, (m.sigma_mk_compFun i v.1).symm.trans v.2⟩⟩) :=
    (_root_.Order.Circular.IsTotalCyclicOrderHom.congr_map (fun x ↦ (m.sigma_mk_compFun i x).symm)
      (fun _ _ _ ↦ Iff.rfl)).mp (IsCyclicOrderHom.sigmaInl hri m.isCyclicOrderHom)
  have hpre := hinl.precompTarget (sigma_mk_injective (i := m.compMap i))
  rwa [comapRel_sigmaMk_sigmaRel] at hpre

/-- $i$-th component `TotalCyclicOrderHom (r' i) (r'' (m.compMap i))` extracted from a
`MulticyclicOrderHom` when $r'_i$ is a total cyclic order, with no assumption on $r''$. -/
@[expose]
def component {i : ι} (hri : IsTotalCyclicOrder (r' i)) (m : MulticyclicOrderHom r' r'') :
    TotalCyclicOrderHom (r' i) (r'' (m.compMap i)) where
  toFun x := m.map_fst i x ▸ (m.toFun ⟨i, x⟩).2
  leFib := precompTargetFiberLE (fun x : C' i ↦ m.map_fst i x ▸ (m.toFun ⟨i, x⟩).2)
    (Sigma.mk (m.compMap i))
    (fun d ↦ ⟨fun u v ↦ @LE.le _ (m.leFib d)
      ⟨⟨i, u.1⟩, (m.sigma_mk_compFun i u.1).symm.trans u.2⟩
      ⟨⟨i, v.1⟩, (m.sigma_mk_compFun i v.1).symm.trans v.2⟩⟩)
  isTotalCyclicOrderHom' := isTotalCyclicOrderHom_component hri m

/-- Definitional unfolding of `MulticyclicOrderHom.component`. -/
lemma component_def {i : ι} (hri : IsTotalCyclicOrder (r' i)) (m : MulticyclicOrderHom r' r'') :
    m.component hri =
      ⟨fun x ↦ m.map_fst i x ▸ (m.toFun ⟨i, x⟩).2,
       precompTargetFiberLE (fun x : C' i ↦ m.map_fst i x ▸ (m.toFun ⟨i, x⟩).2)
         (Sigma.mk (m.compMap i))
         (fun d ↦ ⟨fun u v ↦ @LE.le _ (m.leFib d)
           ⟨⟨i, u.1⟩, (m.sigma_mk_compFun i u.1).symm.trans u.2⟩
           ⟨⟨i, v.1⟩, (m.sigma_mk_compFun i v.1).symm.trans v.2⟩⟩),
       isTotalCyclicOrderHom_component hri m⟩ := rfl

/-- Evaluating the underlying map of `m.component hri` transports `(m.toFun ⟨i, x⟩).2` along
`m.map_fst i x`. -/
@[simp, grind =]
lemma component_toFun {i : ι} (hri : IsTotalCyclicOrder (r' i)) (m : MulticyclicOrderHom r' r'')
    (x : C' i) :
    (m.component hri).toFun x = m.map_fst i x ▸ (m.toFun ⟨i, x⟩).2 := rfl

/-- Order comparison in `(m.component hri).leFib y` coincides with comparison in
`m.leFib ⟨m.compMap i, y⟩`. -/
@[simp, grind =]
lemma component_leFib_le_iff {i : ι} (hri : IsTotalCyclicOrder (r' i))
    (m : MulticyclicOrderHom r' r'') {y : C'' (m.compMap i)}
    {u v : {x : C' i // (m.component hri).toFun x = y}} :
    @LE.le _ ((m.component hri).leFib y) u v ↔
      @LE.le _ (m.leFib ⟨m.compMap i, y⟩)
        ⟨⟨i, u.1⟩, (m.sigma_mk_compFun i u.1).symm.trans (congrArg (Sigma.mk (m.compMap i)) u.2)⟩
        ⟨⟨i, v.1⟩, (m.sigma_mk_compFun i v.1).symm.trans
          (congrArg (Sigma.mk (m.compMap i)) v.2)⟩ := Iff.rfl

/-- Unbundled `IsCyclicOrderHom` property for gluing a family of target component indices and
`TotalCyclicOrderHom`s when each source component $(C'_i, r'_i)$ is totally cyclically ordered. -/
theorem isCyclicOrderHom_ofComponents (hr' : ∀ i : ι, IsTotalCyclicOrder (r' i))
    (F : ∀ i : ι, Σ j : κ, TotalCyclicOrderHom (r' i) (r'' j)) :
    IsCyclicOrderHom (sigmaRel r') (sigmaRel r'')
      (fun z ↦ ⟨(F z.1).1, (F z.1).2.toFun z.2⟩)
      (sigmaGlueFiberLE (fun i x ↦ (⟨(F i).1, (F i).2.toFun x⟩ : Σ j, C'' j))
        (fun i ↦ postcompFiberLE (F i).2.toFun (Sigma.mk (F i).1) (F i).2.leFib)) := by
  refine IsTotalCyclicOrderHom.sigmaGlue
    (σ := fun i x ↦ (⟨(F i).1, (F i).2.toFun x⟩ : Σ j, C'' j)) hr' fun i ↦ ?_
  have hm : IsTotalCyclicOrderHom (r' i)
      (comapRel (Sigma.mk (F i).1) (sigmaRel r'')) (F i).2.toFun (F i).2.leFib := by
    rw [comapRel_sigmaMk_sigmaRel]; exact (F i).2.isTotalCyclicOrderHom
  exact hm.postcomp sigma_mk_injective

/-- Assembling an indexed family of target component indices and `TotalCyclicOrderHom`s into a
`MulticyclicOrderHom` when each source component $(C'_i, r'_i)$ is totally cyclically ordered. -/
@[expose]
def ofComponents (hr' : ∀ i : ι, IsTotalCyclicOrder (r' i))
    (F : ∀ i : ι, Σ j : κ, TotalCyclicOrderHom (r' i) (r'' j)) : MulticyclicOrderHom r' r'' where
  compMap i := (F i).1
  toFun z := ⟨(F z.1).1, (F z.1).2.toFun z.2⟩
  leFib := sigmaGlueFiberLE (fun i x ↦ (⟨(F i).1, (F i).2.toFun x⟩ : Σ j, C'' j))
    (fun i ↦ postcompFiberLE (F i).2.toFun (Sigma.mk (F i).1) (F i).2.leFib)
  map_fst _ _ := rfl
  isCyclicOrderHom' := isCyclicOrderHom_ofComponents hr' F

/-- Definitional unfolding of `MulticyclicOrderHom.ofComponents`. -/
lemma ofComponents_def (hr' : ∀ i : ι, IsTotalCyclicOrder (r' i))
    (F : ∀ i : ι, Σ j : κ, TotalCyclicOrderHom (r' i) (r'' j)) :
    ofComponents hr' F =
      ⟨fun i ↦ (F i).1, fun z ↦ ⟨(F z.1).1, (F z.1).2.toFun z.2⟩,
       sigmaGlueFiberLE (fun i x ↦ (⟨(F i).1, (F i).2.toFun x⟩ : Σ j, C'' j))
         (fun i ↦ postcompFiberLE (F i).2.toFun (Sigma.mk (F i).1) (F i).2.leFib),
       fun _ _ ↦ rfl, isCyclicOrderHom_ofComponents hr' F⟩ := rfl

/-- The component index map of `ofComponents hr' F` sends `i` to `(F i).1`. -/
@[simp, grind =]
lemma ofComponents_compMap (hr' : ∀ i : ι, IsTotalCyclicOrder (r' i))
    (F : ∀ i : ι, Σ j : κ, TotalCyclicOrderHom (r' i) (r'' j)) (i : ι) :
    (ofComponents hr' F).compMap i = (F i).1 := rfl

/-- The underlying map of `ofComponents hr' F` applies `(F z.1).2.toFun` inside target component
`(F z.1).1`. -/
@[simp, grind =]
lemma ofComponents_toFun (hr' : ∀ i : ι, IsTotalCyclicOrder (r' i))
    (F : ∀ i : ι, Σ j : κ, TotalCyclicOrderHom (r' i) (r'' j)) (z : Σ i, C' i) :
    (ofComponents hr' F).toFun z = ⟨(F z.1).1, (F z.1).2.toFun z.2⟩ := rfl

/-- The fiber relation of `ofComponents hr' F` glues the pushed-forward component fiber
relations. -/
@[simp, grind =]
lemma ofComponents_leFib (hr' : ∀ i : ι, IsTotalCyclicOrder (r' i))
    (F : ∀ i : ι, Σ j : κ, TotalCyclicOrderHom (r' i) (r'' j)) (d : Σ j, C'' j) :
    (ofComponents hr' F).leFib d =
      sigmaGlueFiberLE (fun i x ↦ (⟨(F i).1, (F i).2.toFun x⟩ : Σ j, C'' j))
        (fun i ↦ postcompFiberLE (F i).2.toFun (Sigma.mk (F i).1) (F i).2.leFib) d := rfl

end MulticyclicOrderHom

section MulticyclicEquiv

variable {ι κ : Type*} {C' : ι → Type*} {C'' : κ → Type*}
  {r' : ∀ i : ι, C' i → C' i → C' i → Prop} {r'' : ∀ j : κ, C'' j → C'' j → C'' j → Prop}

/-- Canonical component decomposition equivalence for multicyclic order morphisms: when each source
component $(C'_i, r'_i)$ is totally cyclically ordered (with no assumption on $r''$),
`MulticyclicOrderHom r' r''` is in canonical bijection with
`∀ i : ι, Σ j : κ, TotalCyclicOrderHom (r' i) (r'' j)`. -/
@[expose]
def multicyclicOrderHomEquiv (hr' : ∀ i : ι, IsTotalCyclicOrder (r' i)) :
    MulticyclicOrderHom r' r'' ≃ ∀ i : ι, Σ j : κ, TotalCyclicOrderHom (r' i) (r'' j) where
  toFun m i := ⟨m.compMap i, m.component (hr' i)⟩
  invFun F := MulticyclicOrderHom.ofComponents hr' F
  left_inv m := by
    -- Step 1: Identify assembled `compMap` and `toFun` with `m`, then compare fiber relations.
    dsimp only
    rw [MulticyclicOrderHom.ofComponents_def]
    have hfn : (fun z : Σ i, C' i ↦
        (⟨m.compMap z.1, (m.component (hr' z.1)).toFun z.2⟩ : Σ j, C'' j)) = m.toFun := by
      funext ⟨i, x⟩; exact m.sigma_mk_compFun i x
    refine MulticyclicOrderHom.ext_iff_leFib rfl hfn fun d u v ↦ ?_
    dsimp only
    refine ⟨fun ⟨i, x, y, hx, hy, hfib⟩ ↦ ?_, fun hle ↦ ?_⟩
    · rcases u with ⟨u, hu_d⟩; rcases v with ⟨v, hv_d⟩
      dsimp only at hx hy; subst hx hy
      have hu_m : m.toFun ⟨i, x⟩ = d := (congrFun hfn ⟨i, x⟩).symm.trans hu_d
      obtain ⟨_, hle_comp⟩ := hfib.2
      rw [MulticyclicOrderHom.component_leFib_le_iff] at hle_comp
      have hd : (⟨m.compMap i, (m.component (hr' i)).toFun x⟩ : Σ j, C'' j) = d :=
        (m.sigma_mk_compFun i x).trans hu_m
      cases hd; exact hle_comp
    · have hu_m : m.toFun u.1 = d := (congrFun hfn u.1).symm.trans u.2
      have hv_m : m.toFun v.1 = d := (congrFun hfn v.1).symm.trans v.2
      have hfib_m : fiberLE m.toFun m.leFib u.1 v.1 := (fiberLE_iff_of_map_eq hu_m hv_m).mpr hle
      obtain ⟨T, hrT, huT, hvT⟩ := m.isCyclicOrderHom.2 hfib_m
      have heq_fst : u.1.1 = v.1.1 := eq_fst_of_isTotalCyclicOrder_comap_sigmaRel hrT huT hvT
      rcases u with ⟨⟨i, x⟩, hu_d⟩; rcases v with ⟨⟨j, y⟩, hv_d⟩
      dsimp only at heq_fst; subst heq_fst
      refine ⟨i, x, y, rfl, rfl, ?_⟩
      have hd_eq : (⟨m.compMap i, (m.component (hr' i)).toFun x⟩ : Σ k, C'' k) =
          ⟨m.compMap i, (m.component (hr' i)).toFun y⟩ :=
        (m.sigma_mk_compFun i x).trans (hu_m.trans (hv_m.symm.trans (m.sigma_mk_compFun i y).symm))
      have hcomp_eq : (m.component (hr' i)).toFun y = (m.component (hr' i)).toFun x :=
        heq_iff_eq.mp (Sigma.mk.inj hd_eq.symm).2
      refine ⟨hd_eq.symm, hcomp_eq, ?_⟩
      rw [MulticyclicOrderHom.component_leFib_le_iff]
      have hd : (⟨m.compMap i, (m.component (hr' i)).toFun x⟩ : Σ k, C'' k) = d :=
        (m.sigma_mk_compFun i x).trans hu_m
      cases hd; exact hle
  right_inv F := by
    -- Step 2: Extracting the `i`-th component of `ofComponents hr' F` recovers `(F i).2`.
    funext i
    dsimp only
    rw [MulticyclicOrderHom.ofComponents_def]
    dsimp only
    refine Sigma.ext rfl (heq_of_eq ?_)
    rw [MulticyclicOrderHom.component_def]
    dsimp only
    refine _root_.Order.Circular.TotalCyclicOrderHom.ext_iff_leFib rfl fun y u v ↦ ?_
    dsimp only
    have hu' : (⟨(F i).1, (F i).2.toFun u.1⟩ : Σ j, C'' j) = ⟨(F i).1, y⟩ :=
      congrArg (Sigma.mk (F i).1) u.2
    have hv' : (⟨(F i).1, (F i).2.toFun v.1⟩ : Σ j, C'' j) = ⟨(F i).1, y⟩ :=
      congrArg (Sigma.mk (F i).1) v.2
    exact (sigmaGlueFiberLE_mk_same
      (σ := fun k x ↦ (⟨(F k).1, (F k).2.toFun x⟩ : Σ j, C'' j))
      (leFib := fun k ↦ postcompFiberLE (F k).2.toFun (Sigma.mk (F k).1) (F k).2.leFib)
      hu' hv').trans (fiberLE_iff_of_map_eq u.2 v.2)

/-- Definitional unfolding of `multicyclicOrderHomEquiv`. -/
lemma multicyclicOrderHomEquiv_def (hr' : ∀ i : ι, IsTotalCyclicOrder (r' i)) :
    multicyclicOrderHomEquiv (r'' := r'') hr' =
      ⟨fun m i ↦ ⟨m.compMap i, m.component (hr' i)⟩,
       fun F ↦ MulticyclicOrderHom.ofComponents hr' F,
       (multicyclicOrderHomEquiv hr').left_inv, (multicyclicOrderHomEquiv hr').right_inv⟩ := rfl

/-- The target component index extracted by `multicyclicOrderHomEquiv hr'` is `m.compMap i`. -/
@[simp, grind =]
lemma multicyclicOrderHomEquiv_apply_fst (hr' : ∀ i : ι, IsTotalCyclicOrder (r' i))
    (m : MulticyclicOrderHom r' r'') (i : ι) :
    (multicyclicOrderHomEquiv hr' m i).1 = m.compMap i := rfl

/-- The component morphism extracted by `multicyclicOrderHomEquiv hr'` is `m.component (hr' i)`.
-/
@[simp, grind =]
lemma multicyclicOrderHomEquiv_apply_snd (hr' : ∀ i : ι, IsTotalCyclicOrder (r' i))
    (m : MulticyclicOrderHom r' r'') (i : ι) :
    (multicyclicOrderHomEquiv hr' m i).2 = m.component (hr' i) := rfl

/-- Applying the inverse of `multicyclicOrderHomEquiv hr'` assembles `F` via
`MulticyclicOrderHom.ofComponents`. -/
lemma multicyclicOrderHomEquiv_symm_apply (hr' : ∀ i : ι, IsTotalCyclicOrder (r' i))
    (F : ∀ i : ι, Σ j : κ, TotalCyclicOrderHom (r' i) (r'' j)) :
    (multicyclicOrderHomEquiv hr').symm F = MulticyclicOrderHom.ofComponents hr' F := rfl

/-- The component index map of `(multicyclicOrderHomEquiv hr').symm F` sends `i` to `(F i).1`. -/
@[simp, grind =]
lemma multicyclicOrderHomEquiv_symm_apply_compMap (hr' : ∀ i : ι, IsTotalCyclicOrder (r' i))
    (F : ∀ i : ι, Σ j : κ, TotalCyclicOrderHom (r' i) (r'' j)) (i : ι) :
    ((multicyclicOrderHomEquiv hr').symm F).compMap i = (F i).1 := rfl

/-- Evaluating the underlying map of `(multicyclicOrderHomEquiv hr').symm F` applies
`(F z.1).2.toFun` inside target component `(F z.1).1`. -/
@[simp, grind =]
lemma multicyclicOrderHomEquiv_symm_apply_toFun (hr' : ∀ i : ι, IsTotalCyclicOrder (r' i))
    (F : ∀ i : ι, Σ j : κ, TotalCyclicOrderHom (r' i) (r'' j)) (z : Σ i, C' i) :
    ((multicyclicOrderHomEquiv hr').symm F).toFun z = ⟨(F z.1).1, (F z.1).2.toFun z.2⟩ := rfl

end MulticyclicEquiv

end MulticyclicDecomposition

section NonVacuityWitnesses

/-- Concrete two-component multicyclic morphism over `Bool` applying `collapseArcMap`
(`Fin 4 → Fin 3`) on each component. -/
@[expose]
noncomputable def multicyclicCollapseArcHom :
    MulticyclicOrderHom (fun _ : Bool ↦ Btw.btw (α := Fin 4))
      (fun _ : Bool ↦ Btw.btw (α := Fin 3)) :=
  (multicyclicOrderHomEquiv (fun _ : Bool ↦ btw_isTotalCyclicOrder (Fin 4))).symm
    (fun b ↦ ⟨b, collapseArcMap.toTotalCyclicOrderHom⟩)

/-- Definitional unfolding of `multicyclicCollapseArcHom`. -/
lemma multicyclicCollapseArcHom_def :
    multicyclicCollapseArcHom =
      (multicyclicOrderHomEquiv (fun _ : Bool ↦ btw_isTotalCyclicOrder (Fin 4))).symm
        (fun b ↦ ⟨b, collapseArcMap.toTotalCyclicOrderHom⟩) := rfl

/-- `multicyclicCollapseArcHom` acts as the identity on component indices. -/
@[simp, grind =]
lemma multicyclicCollapseArcHom_compMap (b : Bool) :
    multicyclicCollapseArcHom.compMap b = b := rfl

/-- Evaluating `multicyclicCollapseArcHom.toFun` applies `collapseArcMap` on each component. -/
@[simp, grind =]
lemma multicyclicCollapseArcHom_toFun (z : Σ _ : Bool, Fin 4) :
    multicyclicCollapseArcHom.toFun z = ⟨z.1, collapseArcMap z.2⟩ := rfl

/-- Positive witness: `multicyclicCollapseArcHom` defines a partial cyclic order morphism between
two-component disjoint unions of `Fin 4` and `Fin 3`. -/
theorem isCyclicOrderHom_multicyclicCollapseArcHom :
    IsCyclicOrderHom (sigmaRel (fun _ : Bool ↦ Btw.btw (α := Fin 4)))
      (sigmaRel (fun _ : Bool ↦ Btw.btw (α := Fin 3)))
      multicyclicCollapseArcHom.toFun multicyclicCollapseArcHom.leFib :=
  multicyclicCollapseArcHom.isCyclicOrderHom

/-- Negative witness: for any indices $i_0 \in \iota$ and $j_0 \in \kappa$, no
`MulticyclicOrderHom` between families of `Fin 4` circles can act as the orientation-reversing
reflection `finFourReflect` on the $i_0$-th component. -/
theorem not_exists_multicyclicOrderHom_finFourReflect {ι κ : Type*} (i₀ : ι) (j₀ : κ) :
    ¬ ∃ m : MulticyclicOrderHom (fun _ : ι ↦ Btw.btw (α := Fin 4))
        (fun _ : κ ↦ Btw.btw (α := Fin 4)),
        ∀ x : Fin 4, m.toFun ⟨i₀, x⟩ = ⟨j₀, finFourReflect x⟩ := by
  rintro ⟨m, hm⟩
  let comp := m.component (i := i₀) (btw_isTotalCyclicOrder (Fin 4))
  have hfn : ∀ x : Fin 4, comp.toFun x = finFourReflect x := by
    intro x
    have hmk : (⟨m.compMap i₀, comp.toFun x⟩ : Σ _ : κ, Fin 4) = ⟨j₀, finFourReflect x⟩ :=
      (m.sigma_mk_compFun i₀ x).trans (hm x)
    exact heq_iff_eq.mp (Sigma.mk.inj hmk).2
  let leReflect : ∀ c : Fin 4, LE {x : Fin 4 // finFourReflect x = c} :=
    fun c ↦ ⟨fun u v ↦ @LE.le _ (comp.leFib c)
      ⟨u.1, (hfn u.1).trans u.2⟩ ⟨v.1, (hfn v.1).trans v.2⟩⟩
  exact not_isTotalCyclicOrderHom_finFourReflect
    ⟨leReflect, (_root_.Order.Circular.IsTotalCyclicOrderHom.congr_map hfn
      (fun _ _ _ ↦ Iff.rfl)).mp comp.isTotalCyclicOrderHom⟩

/-- Concrete negative witness on `Bool`-indexed two-component `Fin 4` circles: no
`MulticyclicOrderHom` lifts `finFourReflect` on the `false` component. -/
theorem not_exists_multicyclicOrderHom_bool_finFourReflect :
    ¬ ∃ m : MulticyclicOrderHom (fun _ : Bool ↦ Btw.btw (α := Fin 4))
        (fun _ : Bool ↦ Btw.btw (α := Fin 4)),
        ∀ x : Fin 4, m.toFun ⟨false, x⟩ = ⟨false, finFourReflect x⟩ :=
  not_exists_multicyclicOrderHom_finFourReflect false false

/-- Nontriviality witness for `MulticyclicOrderHom` on `Bool`-indexed two-component `Fin 4`
circles. -/
theorem nontrivial_multicyclicOrderHom_finFour :
    Nontrivial (MulticyclicOrderHom (fun _ : Bool ↦ Btw.btw (α := Fin 4))
      (fun _ : Bool ↦ Btw.btw (α := Fin 4))) := by
  obtain ⟨m₁, m₂, hne⟩ := nontrivial_totalCyclicOrderHom_finFour
  let hr' : ∀ _ : Bool, IsTotalCyclicOrder (Btw.btw (α := Fin 4)) :=
    fun _ ↦ btw_isTotalCyclicOrder (Fin 4)
  refine ⟨(multicyclicOrderHomEquiv hr').symm (fun b ↦ ⟨b, m₁⟩),
    (multicyclicOrderHomEquiv hr').symm (fun b ↦ ⟨b, m₂⟩), fun h ↦ hne ?_⟩
  have h_eq := congrFun (congrArg (multicyclicOrderHomEquiv hr') h) false
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h_eq
  exact heq_iff_eq.mp (Sigma.mk.inj h_eq).2

end NonVacuityWitnesses

end

end PaperLib.Order.Circular
