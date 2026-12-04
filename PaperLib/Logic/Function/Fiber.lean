/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Logic.Function.Fiber

/-!
# Fibrewise Maps, Functoriality, and Equivalences

Fibre maps `PaperLib.Function.fiberMapOver` over a map of bases, functoriality over fixed and
varying bases, fibrewise criteria for global injectivity, surjectivity, and bijectivity, and
constructive fibre equivalences `PaperLib.Equiv.fiberEquivOver` and `PaperLib.Equiv.fiberEquiv`
compatible with `Equiv.compFiberEquiv`, complementing `TauCeti.Logic.Function.Fiber` under
standard Lean axioms.

## Main definitions

* `PaperLib.Function.fiberMapOver`: induced fibre map `p ⁻¹' {x} → q ⁻¹' {g x}` over a map of
  bases `g : X → Y`.
* `PaperLib.Equiv.fiberEquivOver`: explicit equivalence `p ⁻¹' {x} ≃ q ⁻¹' {eB x}` induced by
  total-space and base equivalences.
* `PaperLib.Equiv.fiberEquiv`: fixed-base fibre equivalence `p ⁻¹' {x} ≃ q ⁻¹' {x}`.

## Main results

* `PaperLib.Function.mapsTo_fiber_of_comp`, `PaperLib.Function.fiberMapOver_def`,
  `PaperLib.Function.fiberMapOver_apply_coe`, `PaperLib.Function.fiberMapOver_id_apply`,
  `PaperLib.Function.fiberMapOver_id`, `PaperLib.Function.fiberMapOver_comp_apply`,
  `PaperLib.Function.fiberMapOver_comp`, `PaperLib.Function.fiberMapOver_id_base`,
  `PaperLib.Function.fiberMap_id`, `PaperLib.Function.fiberMap_comp`: well-definedness,
  evaluation, base specialization, and functoriality of fibre maps over fixed and varying bases.
* `PaperLib.Function.injective_iff_forall_injective_fiberMap`,
  `PaperLib.Function.surjective_iff_forall_surjective_fiberMap`,
  `PaperLib.Function.bijective_iff_forall_bijective_fiberMap`,
  `PaperLib.Function.injective_iff_forall_injective_fiberMapOver`,
  `PaperLib.Function.injective_iff_forall_injective_fiberMapOver_of_injective`,
  `PaperLib.Function.surjective_iff_forall_surjective_fiberMapOver`,
  `PaperLib.Function.surjective_iff_forall_surjective_fiberMapOver_of_bijective`,
  `PaperLib.Function.bijective_iff_forall_bijective_fiberMapOver_of_bijective`: fibrewise
  characterizations of global injectivity, surjectivity, and bijectivity over fixed and varying
  bases.
* `PaperLib.Equiv.symm_comp_eq_of_comp_eq`, `PaperLib.Equiv.mem_fiber_iff_of_comp`,
  `PaperLib.Equiv.mem_fiber_iff`, `PaperLib.Equiv.fiberEquivOver_def`,
  `PaperLib.Equiv.fiberEquivOver_apply_coe`, `PaperLib.Equiv.fiberEquivOver_symm_apply_coe`,
  `PaperLib.Equiv.coe_fiberEquivOver`, `PaperLib.Equiv.fiberEquivOver_refl`,
  `PaperLib.Equiv.fiberEquivOver_trans`, `PaperLib.Equiv.fiberEquiv_def`,
  `PaperLib.Equiv.fiberEquiv_apply_coe`, `PaperLib.Equiv.fiberEquiv_symm_apply_coe`,
  `PaperLib.Equiv.fiberEquivOver_refl_base`, `PaperLib.Equiv.coe_fiberEquiv`,
  `PaperLib.Equiv.fiberEquiv_symm`, `PaperLib.Equiv.fiberEquiv_refl`,
  `PaperLib.Equiv.fiberEquiv_trans`,
  `PaperLib.Equiv.fiberEquivOver_eq_fiberEquiv_trans_compFiberEquiv`,
  `PaperLib.Equiv.fiberEquivOver_symm_eq_compFiberEquiv_trans`,
  `PaperLib.Equiv.compFiberEquiv_eq_fiberEquivOver`: compatibility, functoriality, and
  factorizations relating `PaperLib.Equiv.fiberEquivOver`, `PaperLib.Equiv.fiberEquiv`, and
  `Equiv.compFiberEquiv`.

## References

* [H. B. Enderton, *Elements of Set Theory*][enderton_1977] (1977), Academic Press, Ch. 3
  (Functions), ISBN 978-0-12-238440-0.

## Tags

function, fiber, preimage, equiv, restriction, bijective
-/

public section

namespace PaperLib.Function

open _root_.Function
  (Injective Surjective Bijective fiberMap fiberMap_apply_coe fiberMap_id_apply
    fiberMap_comp_apply comp_assoc comp_apply injective_id bijective_id)

section FiberMapOver

variable {E F G X Y Z : Type*}

/-- A map `f : E → F` lying over a base map `g : X → Y` (meaning `q ∘ f = g ∘ p`) sends the
fibre of `p` over `x` into the fibre of `q` over `g x`. -/
theorem mapsTo_fiber_of_comp {p : E → X} {q : F → Y} (f : E → F) (g : X → Y)
    (hf : q ∘ f = g ∘ p) (x : X) :
    Set.MapsTo f (p ⁻¹' {x}) (q ⁻¹' {g x}) := by
  intro e he
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at he ⊢
  calc
    q (f e) = (q ∘ f) e := rfl
    _ = (g ∘ p) e := congrFun hf e
    _ = g x := congrArg g he

/-- The induced map `p ⁻¹' {x} → q ⁻¹' {g x}` on fibres for `f : E → F` lying over a map of
bases `g : X → Y` (`q ∘ f = g ∘ p`). -/
def fiberMapOver {p : E → X} {q : F → Y} (f : E → F) (g : X → Y) (hf : q ∘ f = g ∘ p) (x : X) :
    p ⁻¹' {x} → q ⁻¹' {g x} :=
  (mapsTo_fiber_of_comp f g hf x).restrict f (p ⁻¹' {x}) (q ⁻¹' {g x})

/-- Unfolded definition of `PaperLib.Function.fiberMapOver` as `Set.MapsTo.restrict`. -/
theorem fiberMapOver_def {p : E → X} {q : F → Y} (f : E → F) (g : X → Y) (hf : q ∘ f = g ∘ p)
    (x : X) :
    fiberMapOver f g hf x =
      (mapsTo_fiber_of_comp f g hf x).restrict f (p ⁻¹' {x}) (q ⁻¹' {g x}) := by
  rfl

/-- On underlying total-space points, `PaperLib.Function.fiberMapOver` applies the ambient map
`f`. -/
@[simp, grind =]
theorem fiberMapOver_apply_coe {p : E → X} {q : F → Y} (f : E → F) (g : X → Y)
    (hf : q ∘ f = g ∘ p) (x : X) (e : p ⁻¹' {x}) :
    (fiberMapOver f g hf x e : F) = f e :=
  (mapsTo_fiber_of_comp f g hf x).val_restrict_apply e

/-- Restricting the identity total-space map over the identity base map acts as the identity on
every fibre element. -/
@[simp]
theorem fiberMapOver_id_apply {p : E → X} (x : X) (e : p ⁻¹' {x}) :
    fiberMapOver (p := p) (q := p) id id rfl x e = e :=
  Subtype.ext (fiberMapOver_apply_coe (p := p) (q := p) id id rfl x e)

/-- Restricting the identity total-space map over the identity base map gives the identity map on
each fibre. -/
@[simp]
theorem fiberMapOver_id {p : E → X} (x : X) :
    fiberMapOver (p := p) (q := p) id id rfl x = id :=
  funext (fiberMapOver_id_apply x)

/-- Pointwise functoriality of `PaperLib.Function.fiberMapOver` under composition of maps over
composable base maps. -/
theorem fiberMapOver_comp_apply {p : E → X} {q : F → Y} {r : G → Z} (f : E → F) (k : F → G)
    (g : X → Y) (h : Y → Z) (hf : q ∘ f = g ∘ p) (hk : r ∘ k = h ∘ q) (x : X) (e : p ⁻¹' {x}) :
    fiberMapOver (k ∘ f) (h ∘ g)
        (by rw [← comp_assoc, hk, comp_assoc, hf, ← comp_assoc]) x e =
      fiberMapOver k h hk (g x) (fiberMapOver f g hf x e) :=
  Subtype.ext (by simp only [fiberMapOver_apply_coe, comp_apply])

/-- Functoriality of `PaperLib.Function.fiberMapOver` under composition of maps over composable
base maps. -/
theorem fiberMapOver_comp {p : E → X} {q : F → Y} {r : G → Z} (f : E → F) (k : F → G)
    (g : X → Y) (h : Y → Z) (hf : q ∘ f = g ∘ p) (hk : r ∘ k = h ∘ q) (x : X) :
    fiberMapOver (k ∘ f) (h ∘ g)
        (by rw [← comp_assoc, hk, comp_assoc, hf, ← comp_assoc]) x =
      fiberMapOver k h hk (g x) ∘ fiberMapOver f g hf x :=
  funext (fiberMapOver_comp_apply f k g h hf hk x)

/-- Over the identity map of a fixed base `X`, `PaperLib.Function.fiberMapOver` specializes to
`Function.fiberMap`. -/
theorem fiberMapOver_id_base {p : E → X} {q : F → X} (f : E → F) (hf : q ∘ f = p) (x : X) :
    fiberMapOver f id hf x = fiberMap f hf x := by
  funext e
  apply Subtype.ext
  rw [fiberMapOver_apply_coe, fiberMap_apply_coe]

/-- Restricting the identity map over a fixed base `X` to the fibre over `x` yields `id`. -/
@[scoped simp]
theorem fiberMap_id {p : E → X} (x : X) :
    fiberMap (p := p) (q := p) id rfl x = id :=
  funext (fiberMap_id_apply x)

/-- Functoriality of `Function.fiberMap` at the function level under composition over a fixed
base `X`. -/
theorem fiberMap_comp {p : E → X} {q : F → X} {r : G → X} (f : E → F) (g : F → G)
    (hf : q ∘ f = p) (hg : r ∘ g = q) (x : X) :
    fiberMap (g ∘ f) (by rw [← hf, ← hg, comp_assoc]) x =
      fiberMap g hg x ∘ fiberMap f hf x :=
  funext (fiberMap_comp_apply f g hf hg x)

end FiberMapOver

section Criteria

variable {E F X Y : Type*}

/-- If the base map `g : X → Y` is injective on `Set.range p`, then a map `f : E → F` over `g` is
globally injective if and only if its induced map on every fibre is injective. -/
theorem injective_iff_forall_injective_fiberMapOver {p : E → X} {q : F → Y} (f : E → F)
    (g : X → Y) (hf : q ∘ f = g ∘ p) (hg : Set.InjOn g (Set.range p)) :
    Injective f ↔ ∀ x : X, Injective (fiberMapOver f g hf x) := by
  constructor
  · intro hfinj x e₁ e₂ heq
    exact Subtype.ext
      (hfinj (by simpa only [fiberMapOver_apply_coe] using congrArg Subtype.val heq))
  · intro hfib e₁ e₂ hfeq
    have hp : p e₁ = p e₂ := by
      apply hg (Set.mem_range_self e₁) (Set.mem_range_self e₂)
      calc
        g (p e₁) = (q ∘ f) e₁ := (congrFun hf e₁).symm
        _ = q (f e₂) := congrArg q hfeq
        _ = g (p e₂) := congrFun hf e₂
    have he : (⟨e₁, rfl⟩ : p ⁻¹' {p e₁}) = ⟨e₂, hp.symm⟩ :=
      hfib (p e₁) (Subtype.ext (by simpa only [fiberMapOver_apply_coe] using hfeq))
    exact congrArg Subtype.val he

/-- If the base map `g : X → Y` is injective, then a map `f : E → F` over `g` is globally
injective if and only if its induced map on every fibre is injective. -/
theorem injective_iff_forall_injective_fiberMapOver_of_injective {p : E → X} {q : F → Y}
    (f : E → F) (g : X → Y) (hf : q ∘ f = g ∘ p) (hg : Injective g) :
    Injective f ↔ ∀ x : X, Injective (fiberMapOver f g hf x) :=
  injective_iff_forall_injective_fiberMapOver f g hf hg.injOn

/-- If `g : X → Y` is injective and `Set.range q ⊆ Set.range g`, then a map `f : E → F` over `g`
is globally surjective if and only if its induced map on every fibre is surjective. -/
theorem surjective_iff_forall_surjective_fiberMapOver {p : E → X} {q : F → Y} (f : E → F)
    (g : X → Y) (hf : q ∘ f = g ∘ p) (hg : Injective g) (hq : Set.range q ⊆ Set.range g) :
    Surjective f ↔ ∀ x : X, Surjective (fiberMapOver f g hf x) := by
  constructor
  · intro hfsurj x y
    obtain ⟨e, he⟩ := hfsurj y.1
    have hp : p e = x := hg <| by
      calc
        g (p e) = (q ∘ f) e := (congrFun hf e).symm
        _ = q y.1 := congrArg q he
        _ = g x := y.2
    exact ⟨⟨e, hp⟩, Subtype.ext (by simpa only [fiberMapOver_apply_coe] using he)⟩
  · intro hfib y
    obtain ⟨x, hx⟩ := hq (Set.mem_range_self y)
    obtain ⟨e, he⟩ := hfib x ⟨y, hx.symm⟩
    exact ⟨e.1, by simpa only [fiberMapOver_apply_coe] using congrArg Subtype.val he⟩

/-- Over a bijective base map `g : X → Y`, a map `f : E → F` over `g` is globally surjective if
and only if its induced map on every fibre is surjective. -/
theorem surjective_iff_forall_surjective_fiberMapOver_of_bijective {p : E → X} {q : F → Y}
    (f : E → F) (g : X → Y) (hf : q ∘ f = g ∘ p) (hg : Bijective g) :
    Surjective f ↔ ∀ x : X, Surjective (fiberMapOver f g hf x) :=
  surjective_iff_forall_surjective_fiberMapOver f g hf hg.injective
    (hg.surjective.range_eq.symm ▸ Set.subset_univ _)

/-- Over a bijective base map `g : X → Y`, a map `f : E → F` over `g` is globally bijective if
and only if its induced map on every fibre is bijective. -/
theorem bijective_iff_forall_bijective_fiberMapOver_of_bijective {p : E → X} {q : F → Y}
    (f : E → F) (g : X → Y) (hf : q ∘ f = g ∘ p) (hg : Bijective g) :
    Bijective f ↔ ∀ x : X, Bijective (fiberMapOver f g hf x) := by
  rw [Bijective, injective_iff_forall_injective_fiberMapOver_of_injective f g hf hg.injective,
    surjective_iff_forall_surjective_fiberMapOver_of_bijective f g hf hg, ← forall_and]
  rfl

/-- A map `f : E → F` over a fixed base `X` (`q ∘ f = p`) is globally injective if and only if
its restriction `Function.fiberMap f hf x` to every fibre is injective. -/
theorem injective_iff_forall_injective_fiberMap {p : E → X} {q : F → X} (f : E → F)
    (hf : q ∘ f = p) :
    Injective f ↔ ∀ x : X, Injective (fiberMap f hf x) := by
  rw [injective_iff_forall_injective_fiberMapOver_of_injective f id hf injective_id]
  exact forall_congr' fun x ↦ by rw [fiberMapOver_id_base f hf x]

/-- A map `f : E → F` over a fixed base `X` (`q ∘ f = p`) is globally surjective if and only if
its restriction `Function.fiberMap f hf x` to every fibre is surjective. -/
theorem surjective_iff_forall_surjective_fiberMap {p : E → X} {q : F → X} (f : E → F)
    (hf : q ∘ f = p) :
    Surjective f ↔ ∀ x : X, Surjective (fiberMap f hf x) := by
  rw [surjective_iff_forall_surjective_fiberMapOver_of_bijective f id hf bijective_id]
  exact forall_congr' fun x ↦ by rw [fiberMapOver_id_base f hf x]

/-- A map `f : E → F` over a fixed base `X` (`q ∘ f = p`) is globally bijective if and only if
its restriction `Function.fiberMap f hf x` to every fibre is bijective. -/
theorem bijective_iff_forall_bijective_fiberMap {p : E → X} {q : F → X} (f : E → F)
    (hf : q ∘ f = p) :
    Bijective f ↔ ∀ x : X, Bijective (fiberMap f hf x) := by
  rw [Bijective, injective_iff_forall_injective_fiberMap f hf,
    surjective_iff_forall_surjective_fiberMap f hf, ← forall_and]
  rfl

end Criteria

end PaperLib.Function

namespace PaperLib.Equiv

open PaperLib.Function (fiberMapOver fiberMapOver_apply_coe)
open _root_.Equiv (compFiberEquiv compFiberEquiv_apply_coe compFiberEquiv_symm_apply_coe)
open _root_.Function (fiberMap fiberMap_apply_coe)

variable {E F G X Y Z : Type*}

/-- If an equivalence `eT : E ≃ F` lies over a base equivalence `eB : X ≃ Y`
(`q ∘ eT = eB ∘ p`), then `eT.symm` lies over `eB.symm` (`p ∘ eT.symm = eB.symm ∘ q`). -/
theorem symm_comp_eq_of_comp_eq {p : E → X} {q : F → Y} (eT : E ≃ F) (eB : X ≃ Y)
    (he : q ∘ eT = eB ∘ p) :
    p ∘ eT.symm = eB.symm ∘ q := by
  funext y
  apply eB.injective
  simpa only [_root_.Function.comp_apply, _root_.Equiv.apply_symm_apply] using
    (congrFun he (eT.symm y)).symm

/-- Fibre membership is preserved and reflected by an equivalence `eT : E ≃ F` lying over a base
equivalence `eB : X ≃ Y`. -/
theorem mem_fiber_iff_of_comp {p : E → X} {q : F → Y} (eT : E ≃ F) (eB : X ≃ Y)
    (he : q ∘ eT = eB ∘ p) (x : X) (e : E) :
    e ∈ p ⁻¹' {x} ↔ eT e ∈ q ⁻¹' {eB x} := by
  simp only [Set.mem_preimage, Set.mem_singleton_iff, ← eB.injective.eq_iff]
  rw [← _root_.Function.comp_apply (f := eB) (g := p), ← he, _root_.Function.comp_apply]

/-- Fibre membership over a fixed base `X` is preserved and reflected by `eT : E ≃ F` satisfying
`q ∘ eT = p`. -/
theorem mem_fiber_iff {p : E → X} {q : F → X} (eT : E ≃ F) (he : q ∘ eT = p) (x : X) (e : E) :
    e ∈ p ⁻¹' {x} ↔ eT e ∈ q ⁻¹' {x} :=
  mem_fiber_iff_of_comp eT (_root_.Equiv.refl X) he x e

/-- The constructive equivalence `p ⁻¹' {x} ≃ q ⁻¹' {eB x}` on fibres induced by `eT : E ≃ F`
lying over a base equivalence `eB : X ≃ Y` (`q ∘ eT = eB ∘ p`). -/
def fiberEquivOver {p : E → X} {q : F → Y} (eT : E ≃ F) (eB : X ≃ Y) (he : q ∘ eT = eB ∘ p)
    (x : X) : p ⁻¹' {x} ≃ q ⁻¹' {eB x} :=
  eT.subtypeEquiv (mem_fiber_iff_of_comp eT eB he x)

/-- Unfolded definition of `PaperLib.Equiv.fiberEquivOver` as `Equiv.subtypeEquiv`. -/
theorem fiberEquivOver_def {p : E → X} {q : F → Y} (eT : E ≃ F) (eB : X ≃ Y)
    (he : q ∘ eT = eB ∘ p) (x : X) :
    fiberEquivOver eT eB he x = eT.subtypeEquiv (mem_fiber_iff_of_comp eT eB he x) := by
  rfl

/-- On underlying points, `PaperLib.Equiv.fiberEquivOver` applies `eT`. -/
@[simp, grind =]
theorem fiberEquivOver_apply_coe {p : E → X} {q : F → Y} (eT : E ≃ F) (eB : X ≃ Y)
    (he : q ∘ eT = eB ∘ p) (x : X) (e : p ⁻¹' {x}) :
    (fiberEquivOver eT eB he x e : F) = eT e := by
  rfl

/-- On underlying points, `(PaperLib.Equiv.fiberEquivOver eT eB he x).symm` applies
`eT.symm`. -/
@[simp, grind =]
theorem fiberEquivOver_symm_apply_coe {p : E → X} {q : F → Y} (eT : E ≃ F) (eB : X ≃ Y)
    (he : q ∘ eT = eB ∘ p) (x : X) (y : q ⁻¹' {eB x}) :
    ((fiberEquivOver eT eB he x).symm y : E) = eT.symm y := by
  rfl

/-- Coercing `PaperLib.Equiv.fiberEquivOver` to a function recovers
`PaperLib.Function.fiberMapOver`. -/
theorem coe_fiberEquivOver {p : E → X} {q : F → Y} (eT : E ≃ F) (eB : X ≃ Y)
    (he : q ∘ eT = eB ∘ p) (x : X) :
    ⇑(fiberEquivOver eT eB he x) = fiberMapOver eT eB he x := by
  funext e
  apply Subtype.ext
  rw [fiberEquivOver_apply_coe, fiberMapOver_apply_coe]

/-- Identity equivalences on total and base spaces induce the identity equivalence on each
fibre. -/
@[simp]
theorem fiberEquivOver_refl {p : E → X} (x : X)
    (he : p ∘ ⇑(_root_.Equiv.refl E) = ⇑(_root_.Equiv.refl X) ∘ p) :
    fiberEquivOver (p := p) (q := p) (_root_.Equiv.refl E) (_root_.Equiv.refl X) he x =
      _root_.Equiv.refl (p ⁻¹' {x}) := by
  ext e
  exact fiberEquivOver_apply_coe (p := p) (q := p) (_root_.Equiv.refl E)
    (_root_.Equiv.refl X) he x e

/-- Functoriality of `PaperLib.Equiv.fiberEquivOver` with respect to `Equiv.trans` on total and
base spaces. -/
theorem fiberEquivOver_trans {p : E → X} {q : F → Y} {r : G → Z} (eT₁ : E ≃ F) (eT₂ : F ≃ G)
    (eB₁ : X ≃ Y) (eB₂ : Y ≃ Z) (he₁ : q ∘ eT₁ = eB₁ ∘ p) (he₂ : r ∘ eT₂ = eB₂ ∘ q) (x : X) :
    fiberEquivOver (eT₁.trans eT₂) (eB₁.trans eB₂)
        (by
          rw [_root_.Equiv.coe_trans, _root_.Equiv.coe_trans, ← _root_.Function.comp_assoc, he₂,
            _root_.Function.comp_assoc, he₁, ← _root_.Function.comp_assoc])
        x =
      (fiberEquivOver eT₁ eB₁ he₁ x).trans (fiberEquivOver eT₂ eB₂ he₂ (eB₁ x)) := by
  ext e
  exact (fiberEquivOver_apply_coe (eT₁.trans eT₂) (eB₁.trans eB₂) _ x e).trans <|
    (fiberEquivOver_apply_coe eT₂ eB₂ he₂ (eB₁ x) (fiberEquivOver eT₁ eB₁ he₁ x e)).trans
      (congrArg eT₂ (fiberEquivOver_apply_coe eT₁ eB₁ he₁ x e)) |>.symm

/-- The constructive equivalence `p ⁻¹' {x} ≃ q ⁻¹' {x}` on fibres over a fixed base `X` induced
by `eT : E ≃ F` satisfying `q ∘ eT = p`. -/
def fiberEquiv {p : E → X} {q : F → X} (eT : E ≃ F) (he : q ∘ eT = p) (x : X) :
    p ⁻¹' {x} ≃ q ⁻¹' {x} :=
  eT.subtypeEquiv (mem_fiber_iff eT he x)

/-- Unfolded definition of `PaperLib.Equiv.fiberEquiv` as `Equiv.subtypeEquiv`. -/
theorem fiberEquiv_def {p : E → X} {q : F → X} (eT : E ≃ F) (he : q ∘ eT = p) (x : X) :
    fiberEquiv eT he x = eT.subtypeEquiv (mem_fiber_iff eT he x) := by
  rfl

/-- On underlying points, `PaperLib.Equiv.fiberEquiv` applies `eT`. -/
@[simp, grind =]
theorem fiberEquiv_apply_coe {p : E → X} {q : F → X} (eT : E ≃ F) (he : q ∘ eT = p) (x : X)
    (e : p ⁻¹' {x}) :
    (fiberEquiv eT he x e : F) = eT e := by
  rfl

/-- On underlying points, `(PaperLib.Equiv.fiberEquiv eT he x).symm` applies `eT.symm`. -/
@[simp, grind =]
theorem fiberEquiv_symm_apply_coe {p : E → X} {q : F → X} (eT : E ≃ F) (he : q ∘ eT = p) (x : X)
    (y : q ⁻¹' {x}) :
    ((fiberEquiv eT he x).symm y : E) = eT.symm y := by
  rfl

/-- Over `Equiv.refl X`, `PaperLib.Equiv.fiberEquivOver` specializes to
`PaperLib.Equiv.fiberEquiv`. -/
theorem fiberEquivOver_refl_base {p : E → X} {q : F → X} (eT : E ≃ F) (he : q ∘ eT = p) (x : X) :
    fiberEquivOver eT (_root_.Equiv.refl X) he x = fiberEquiv eT he x := by
  ext e
  exact (fiberEquivOver_apply_coe eT (_root_.Equiv.refl X) he x e).trans
    (fiberEquiv_apply_coe eT he x e).symm

/-- Coercing `PaperLib.Equiv.fiberEquiv` to a function recovers `Function.fiberMap`. -/
theorem coe_fiberEquiv {p : E → X} {q : F → X} (eT : E ≃ F) (he : q ∘ eT = p) (x : X) :
    ⇑(fiberEquiv eT he x) = fiberMap eT he x := by
  funext e
  apply Subtype.ext
  rw [fiberEquiv_apply_coe, fiberMap_apply_coe]

/-- Symmetry of `PaperLib.Equiv.fiberEquiv` corresponds to `PaperLib.Equiv.fiberEquiv` for
`eT.symm`. -/
theorem fiberEquiv_symm {p : E → X} {q : F → X} (eT : E ≃ F) (he : q ∘ eT = p) (x : X) :
    (fiberEquiv eT he x).symm =
      fiberEquiv eT.symm
        (funext fun y ↦ (congrFun he (eT.symm y)).symm.trans (congrArg q (eT.apply_symm_apply y)))
        x := by
  ext y
  rw [fiberEquiv_symm_apply_coe, fiberEquiv_apply_coe]

/-- The identity equivalence over a fixed base induces `Equiv.refl` on each fibre. -/
@[simp]
theorem fiberEquiv_refl {p : E → X} (x : X) (he : p ∘ ⇑(_root_.Equiv.refl E) = p) :
    fiberEquiv (p := p) (q := p) (_root_.Equiv.refl E) he x = _root_.Equiv.refl (p ⁻¹' {x}) := by
  ext e
  simp only [fiberEquiv_apply_coe, _root_.Equiv.refl_apply]

/-- Functoriality of `PaperLib.Equiv.fiberEquiv` with respect to `Equiv.trans` over a fixed
base `X`. -/
theorem fiberEquiv_trans {p : E → X} {q : F → X} {r : G → X} (eT₁ : E ≃ F) (eT₂ : F ≃ G)
    (he₁ : q ∘ eT₁ = p) (he₂ : r ∘ eT₂ = q) (x : X) :
    fiberEquiv (eT₁.trans eT₂)
        (by rw [_root_.Equiv.coe_trans, ← _root_.Function.comp_assoc, he₂, he₁]) x =
      (fiberEquiv eT₁ he₁ x).trans (fiberEquiv eT₂ he₂ x) := by
  ext e
  simp only [fiberEquiv_apply_coe, _root_.Equiv.trans_apply]

/-- Factorization of `PaperLib.Equiv.fiberEquivOver` into a fixed-base
`PaperLib.Equiv.fiberEquiv` followed by the base-relabelling equivalence `Equiv.compFiberEquiv`. -/
theorem fiberEquivOver_eq_fiberEquiv_trans_compFiberEquiv {p : E → X} {q : F → Y} (eT : E ≃ F)
    (eB : X ≃ Y) (he : q ∘ eT = eB ∘ p) (x : X) :
    fiberEquivOver eT eB he x =
      (fiberEquiv (p := p) (q := eB.symm ∘ q) eT
        (by funext a; exact Eq.trans (congrArg eB.symm (congrFun he a)) (eB.symm_apply_apply (p a)))
        x).trans
        (compFiberEquiv (p := q) eB.symm x) := by
  ext e
  exact (fiberEquivOver_apply_coe eT eB he x e).trans <|
    ((compFiberEquiv_apply_coe (p := q) eB.symm x _).trans
      (fiberEquiv_apply_coe (p := p) (q := eB.symm ∘ q) eT _ x e)).symm

/-- Explicit inverse formula for `PaperLib.Equiv.fiberEquivOver`:
`(eT.fiberEquivOver eB he x).symm` factors as `(compFiberEquiv eB.symm x).symm` followed by the
fixed-base fibre equivalence of `eT.symm`. -/
theorem fiberEquivOver_symm_eq_compFiberEquiv_trans {p : E → X} {q : F → Y} (eT : E ≃ F)
    (eB : X ≃ Y) (he : q ∘ eT = eB ∘ p) (x : X) :
    (fiberEquivOver eT eB he x).symm =
      (compFiberEquiv (p := q) eB.symm x).symm.trans
        (fiberEquiv (p := eB.symm ∘ q) (q := p) eT.symm (symm_comp_eq_of_comp_eq eT eB he) x) := by
  have hsymm := symm_comp_eq_of_comp_eq eT eB he
  ext y
  exact (fiberEquivOver_symm_apply_coe eT eB he x y).trans <|
    ((fiberEquiv_apply_coe (p := eB.symm ∘ q) (q := p) eT.symm hsymm x _).trans
      (congrArg eT.symm (compFiberEquiv_symm_apply_coe (p := q) eB.symm x y))).symm

/-- `Equiv.compFiberEquiv` is `PaperLib.Equiv.fiberEquivOver` for `Equiv.refl E` over `h.symm`. -/
theorem compFiberEquiv_eq_fiberEquivOver {p : E → X} (h : X ≃ Y) (y : Y) :
    compFiberEquiv (p := p) h y =
      fiberEquivOver (p := h ∘ p) (q := p) (_root_.Equiv.refl E) h.symm
        (by funext a; exact (h.symm_apply_apply (p a)).symm) y := by
  ext e
  exact (compFiberEquiv_apply_coe (p := p) h y e).trans
    (fiberEquivOver_apply_coe (p := h ∘ p) (q := p) (_root_.Equiv.refl E) h.symm _ y e).symm

end PaperLib.Equiv
