/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.TangentCategory.Preadditive
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.MorphismProperty.Retract

/-!
# Tangent Display Systems and Tangent Submersions

This module formalizes **weak pullbacks**, **weak `T`-pullbacks**, **tangent submersions**, and
**tangent display systems** (including **retractive** and **proper** display systems) in a
tangent category under standard Lean axioms, following Cockett–Cruttwell (2018) and
Adámek–Hébert–Sousa (2009).

## Main definitions

* `CategoryTheory.TangentCategory.IsWeakPullback`: weak pullback squares (`CommSq` admitting at
  least one lift from every cone).
* `CategoryTheory.IsWeakTPullback`: weak `T`-pullback squares (weak pullbacks preserved by every
  iterate `iter T n`).
* `CategoryTheory.IsTangentSubmersion`: tangent submersions `f : A ⟶ B` (whose `p`-naturality
  square is a weak `T`-pullback), together with
  `CategoryTheory.IsTangentSubmersion.morphismProperty`.
* `CategoryTheory.IsTangentDisplayClass`: tangent display systems (classes `D : MorphismProperty C`
  closed under `T`, admitting pullbacks, stable under base change, and `T`-stable under
  reindexing), together with `CategoryTheory.IsTangentDisplayClass.IsRetractive` and
  `CategoryTheory.IsTangentDisplayClass.IsProper`.

## Main results

* Closure of weak pullbacks and weak `T`-pullbacks under transposition, horizontal/vertical
  pasting, left cancellation against jointly monic pairs or pullbacks, split-epimorphism
  comparison (`CategoryTheory.TangentCategory.IsWeakPullback.isSplitEpi_lift`), retracts, and
  square isomorphisms.
* Closure of tangent submersions under identities, composition, isomorphisms, retracts,
  `T`-pullbacks, and `T.map`, yielding `CategoryTheory.IsTangentDisplayClass.ofTangentSubmersion`.
* Concrete non-vacuous witnesses: `CategoryTheory.IsTangentDisplayClass.isomorphisms`,
  `CategoryTheory.IsTangentDisplayClass.ofDiscrete`,
  `CategoryTheory.IsTangentDisplayClass.ofPreadditiveCartesian` (characterizing tangent submersions
  as split epimorphisms), and `CategoryTheory.IsTangentDisplayClass.addCommGrpCat` with strict
  separation witnesses `CategoryTheory.not_isIso_addCommGrpCat_p`,
  `CategoryTheory.IsTangentDisplayClass.not_isProper_isomorphisms_addCommGrpCat`, and
  `CategoryTheory.not_isTangentSubmersion_addCommGrpCat_two_smul`.

## References

* J. Adámek and J. Velebil, *Analytic functors and weak pullbacks*, Theory Appl. Categ. 21 (2008),
  191–209, `doi:10.70930/tac/1l2a3egp`.
* J. Adámek, M. Hébert, and L. Sousa, *The orthogonal subcategory problem and the small object
  argument*, Appl. Categ. Structures 17 (2009), 211–246, `doi:10.1007/s10485-008-9153-4`.
* J. R. B. Cockett and G. S. H. Cruttwell, *Differential structure, tangent structure, and SDG*,
  Appl. Categ. Structures 22 (2014), 331–417.
* J. R. B. Cockett and G. S. H. Cruttwell, *Differential bundles and fibrations for tangent
  categories*, Theory Appl. Categ. 33 (2018), 95–191.

## Implementation notes

LaTeX correspondence is recorded via Two-Anchor `\lean{...}` annotations.
-/

public section

universe v v' u u'

namespace CategoryTheory

open Limits
open PaperLib.CategoryTheory.Functor (iter iter_zero iter_succ idIterIso iterAddIso iterSuccIso')

namespace TangentCategory

section WeakPullback

variable {C : Type u} [Category.{v} C]

/-- A commuting square `fst ≫ f = snd ≫ g` is a *weak pullback* if every compatible cone
`(h, k)` admits at least one (not necessarily unique) factorization through `P`. -/
structure IsWeakPullback {P X Y Z : C} (fst : P ⟶ X) (snd : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) :
    Prop extends CommSq fst snd f g where
  /-- Existence of a factorization through `P` for any compatible cone `(h, k)`. -/
  exists_lift : ∀ {W : C} (h : W ⟶ X) (k : W ⟶ Y),
    h ≫ f = k ≫ g → ∃ u : W ⟶ P, u ≫ fst = h ∧ u ≫ snd = k

/-- Explicit characterization of `CategoryTheory.TangentCategory.IsWeakPullback`. -/
theorem isWeakPullback_iff {P X Y Z : C} (fst : P ⟶ X) (snd : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsWeakPullback fst snd f g ↔
      fst ≫ f = snd ≫ g ∧
        ∀ {W : C} (h : W ⟶ X) (k : W ⟶ Y),
          h ≫ f = k ≫ g → ∃ u : W ⟶ P, u ≫ fst = h ∧ u ≫ snd = k :=
  ⟨fun h ↦ ⟨h.w, h.exists_lift⟩, fun ⟨hw, hl⟩ ↦ ⟨⟨hw⟩, hl⟩⟩

/-- Every pullback square is in particular a weak pullback square. -/
theorem IsWeakPullback.of_isPullback {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (h : IsPullback fst snd f g) : IsWeakPullback fst snd f g where
  w := h.w
  exists_lift _ _ hw := h.exists_lift _ _ hw

namespace IsWeakPullback

section Basic

variable {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- Transposing a weak pullback square across its diagonal yields a weak pullback square. -/
theorem flip (h : IsWeakPullback fst snd f g) : IsWeakPullback snd fst g f where
  w := h.w.symm
  exists_lift _ _ hw := by
    obtain ⟨u, hu0, hu1⟩ := h.exists_lift _ _ hw.symm
    exact ⟨u, hu1, hu0⟩

/-- Symmetry of the weak pullback property under transposing the square. -/
theorem flip_iff : IsWeakPullback fst snd f g ↔ IsWeakPullback snd fst g f :=
  ⟨flip, flip⟩

/-- In the presence of a pullback `(P', p0, p1)` of `f` and `g`, a commuting square
`(P, fst, snd)` is a weak pullback if and only if the induced comparison morphism `P ⟶ P'` is a
split epimorphism. -/
theorem isSplitEpi_lift {P' : C} {p0 : P' ⟶ X} {p1 : P' ⟶ Y} (hp : IsPullback p0 p1 f g)
    (w : fst ≫ f = snd ≫ g) :
    IsWeakPullback fst snd f g ↔ IsSplitEpi (hp.lift fst snd w) := by
  constructor
  · intro hwp
    obtain ⟨s, hs0, hs1⟩ := hwp.exists_lift p0 p1 hp.w
    refine IsSplitEpi.mk' ⟨s, ?_⟩
    apply hp.hom_ext <;> simp [hs0, hs1]
  · intro hse
    refine ⟨⟨w⟩, fun {W} h k hw ↦ ?_⟩
    have hfst : section_ (hp.lift fst snd w) ≫ fst = p0 := by
      calc section_ (hp.lift fst snd w) ≫ fst
        _ = section_ (hp.lift fst snd w) ≫ (hp.lift fst snd w ≫ p0) := by rw [hp.lift_fst]
        _ = p0 := by rw [IsSplitEpi.id_assoc]
    have hsnd : section_ (hp.lift fst snd w) ≫ snd = p1 := by
      calc section_ (hp.lift fst snd w) ≫ snd
        _ = section_ (hp.lift fst snd w) ≫ (hp.lift fst snd w ≫ p1) := by rw [hp.lift_snd]
        _ = p1 := by rw [IsSplitEpi.id_assoc]
    refine ⟨hp.lift h k hw ≫ section_ (hp.lift fst snd w), ?_, ?_⟩
    · rw [Category.assoc, hfst, hp.lift_fst]
    · rw [Category.assoc, hsnd, hp.lift_snd]

end Basic

section Pasting

variable {X₁₁ X₁₂ X₁₃ X₂₁ X₂₂ X₂₃ X₃₁ X₃₂ : C}

/-- Horizontal pasting of two weak pullback squares is a weak pullback square. -/
theorem paste_horiz {h₁₁ : X₁₁ ⟶ X₁₂} {h₁₂ : X₁₂ ⟶ X₁₃} {h₂₁ : X₂₁ ⟶ X₂₂} {h₂₂ : X₂₂ ⟶ X₂₃}
    {v₁₁ : X₁₁ ⟶ X₂₁} {v₁₂ : X₁₂ ⟶ X₂₂} {v₁₃ : X₁₃ ⟶ X₂₃}
    (s : IsWeakPullback h₁₁ v₁₁ v₁₂ h₂₁) (t : IsWeakPullback h₁₂ v₁₂ v₁₃ h₂₂) :
    IsWeakPullback (h₁₁ ≫ h₁₂) v₁₁ v₁₃ (h₂₁ ≫ h₂₂) where
  w := (s.toCommSq.horiz_comp t.toCommSq).w
  exists_lift {W} x y hw := by
    obtain ⟨u₂, hu₂0, hu₂1⟩ := t.exists_lift x (y ≫ h₂₁) (by simpa [Category.assoc] using hw)
    obtain ⟨u₁, hu₁0, hu₁1⟩ := s.exists_lift u₂ y hu₂1
    exact ⟨u₁, by rw [← Category.assoc, hu₁0, hu₂0], hu₁1⟩

/-- Vertical pasting of two weak pullback squares is a weak pullback square. -/
theorem paste_vert {h₁₁ : X₁₁ ⟶ X₁₂} {h₂₁ : X₂₁ ⟶ X₂₂} {h₃₁ : X₃₁ ⟶ X₃₂}
    {v₁₁ : X₁₁ ⟶ X₂₁} {v₁₂ : X₁₂ ⟶ X₂₂} {v₂₁ : X₂₁ ⟶ X₃₁} {v₂₂ : X₂₂ ⟶ X₃₂}
    (s : IsWeakPullback h₁₁ v₁₁ v₁₂ h₂₁) (t : IsWeakPullback h₂₁ v₂₁ v₂₂ h₃₁) :
    IsWeakPullback h₁₁ (v₁₁ ≫ v₂₁) (v₁₂ ≫ v₂₂) h₃₁ :=
  (s.flip.paste_horiz t.flip).flip

/-- Left cancellation for weak pullbacks: if the outer rectangle is a weak pullback, both inner
squares commute, and the middle vertical/right horizontal morphisms `(h₁₂, v₁₂)` are jointly
monic, then the left square is a weak pullback. -/
theorem of_right_jointly_monic {h₁₁ : X₁₁ ⟶ X₁₂} {h₁₂ : X₁₂ ⟶ X₁₃} {h₂₁ : X₂₁ ⟶ X₂₂}
    {h₂₂ : X₂₂ ⟶ X₂₃} {v₁₁ : X₁₁ ⟶ X₂₁} {v₁₂ : X₁₂ ⟶ X₂₂} {v₁₃ : X₁₃ ⟶ X₂₃}
    (s : IsWeakPullback (h₁₁ ≫ h₁₂) v₁₁ v₁₃ (h₂₁ ≫ h₂₂)) (w₁ : h₁₁ ≫ v₁₂ = v₁₁ ≫ h₂₁)
    (w₂ : h₁₂ ≫ v₁₃ = v₁₂ ≫ h₂₂)
    (hjm : ∀ ⦃W : C⦄ ⦃a b : W ⟶ X₁₂⦄, a ≫ h₁₂ = b ≫ h₁₂ → a ≫ v₁₂ = b ≫ v₁₂ → a = b) :
    IsWeakPullback h₁₁ v₁₁ v₁₂ h₂₁ where
  w := w₁
  exists_lift {W} x y hw := by
    have houter : (x ≫ h₁₂) ≫ v₁₃ = y ≫ (h₂₁ ≫ h₂₂) := by
      rw [Category.assoc, w₂, ← Category.assoc, hw, Category.assoc]
    obtain ⟨u, hu0, hu1⟩ := s.exists_lift (x ≫ h₁₂) y houter
    refine ⟨u, hjm ?_ ?_, hu1⟩
    · rw [Category.assoc, hu0]
    · rw [Category.assoc, w₁, ← Category.assoc, hu1, hw]

/-- Left cancellation for weak pullbacks when the right square is an honest pullback. -/
theorem of_right_isPullback {h₁₁ : X₁₁ ⟶ X₁₂} {h₁₂ : X₁₂ ⟶ X₁₃} {h₂₁ : X₂₁ ⟶ X₂₂}
    {h₂₂ : X₂₂ ⟶ X₂₃} {v₁₁ : X₁₁ ⟶ X₂₁} {v₁₂ : X₁₂ ⟶ X₂₂} {v₁₃ : X₁₃ ⟶ X₂₃}
    (s : IsWeakPullback (h₁₁ ≫ h₁₂) v₁₁ v₁₃ (h₂₁ ≫ h₂₂)) (w₁ : h₁₁ ≫ v₁₂ = v₁₁ ≫ h₂₁)
    (t : IsPullback h₁₂ v₁₂ v₁₃ h₂₂) :
    IsWeakPullback h₁₁ v₁₁ v₁₂ h₂₁ :=
  s.of_right_jointly_monic w₁ t.w fun _ _ _ h0 h1 ↦ t.hom_ext h0 h1

end Pasting

section RetractAndIso

/-- Weak pullbacks are closed under retracts of commuting squares. -/
theorem retract {P X Y Z P' X' Y' Z' : C}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    {fst' : P' ⟶ X'} {snd' : P' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (h' : IsWeakPullback fst' snd' f' g') (w : fst ≫ f = snd ≫ g)
    (rP : P' ⟶ P) (rX : Retract X X') (rY : Retract Y Y') (sZ : Z ⟶ Z')
    (hfst : rP ≫ fst = fst' ≫ rX.r) (hsnd : rP ≫ snd = snd' ≫ rY.r)
    (hf : rX.i ≫ f' = f ≫ sZ) (hg : rY.i ≫ g' = g ≫ sZ) :
    IsWeakPullback fst snd f g where
  w := w
  exists_lift {W} h k hw := by
    have hw' : (h ≫ rX.i) ≫ f' = (k ≫ rY.i) ≫ g' := by
      rw [Category.assoc, hf, ← Category.assoc, hw, Category.assoc, ← hg, Category.assoc]
    obtain ⟨u', hu'0, hu'1⟩ := h'.exists_lift (h ≫ rX.i) (k ≫ rY.i) hw'
    refine ⟨u' ≫ rP, ?_, ?_⟩
    · rw [Category.assoc, hfst, ← Category.assoc, hu'0, Category.assoc, rX.retract,
        Category.comp_id]
    · rw [Category.assoc, hsnd, ← Category.assoc, hu'1, Category.assoc, rY.retract,
        Category.comp_id]

/-- Weak pullbacks are invariant under isomorphisms of commuting squares. -/
theorem of_iso {P X Y Z P' X' Y' Z' : C}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    {fst' : P' ⟶ X'} {snd' : P' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (h : IsWeakPullback fst snd f g)
    (e₁ : P ≅ P') (e₂ : X ≅ X') (e₃ : Y ≅ Y') (e₄ : Z ≅ Z')
    (commfst : fst ≫ e₂.hom = e₁.hom ≫ fst') (commsnd : snd ≫ e₃.hom = e₁.hom ≫ snd')
    (commf : f ≫ e₄.hom = e₂.hom ≫ f') (commg : g ≫ e₄.hom = e₃.hom ≫ g') :
    IsWeakPullback fst' snd' f' g' := by
  have w' : fst' ≫ f' = snd' ≫ g' := by
    rw [← cancel_epi e₁.hom, ← reassoc_of% commfst, ← commf,
      ← reassoc_of% commsnd, ← commg, h.w_assoc]
  exact retract h w' e₁.hom e₂.symm.retract e₃.symm.retract e₄.inv
    (by rw [Iso.retract_r, Iso.symm_inv, commfst])
    (by rw [Iso.retract_r, Iso.symm_inv, commsnd])
    (by rw [Iso.retract_i, Iso.symm_hom, Iso.inv_comp_eq, ← reassoc_of% commf,
      Iso.hom_inv_id, Category.comp_id])
    (by rw [Iso.retract_i, Iso.symm_hom, Iso.inv_comp_eq, ← reassoc_of% commg,
      Iso.hom_inv_id, Category.comp_id])

/-- Weak pullbacks of functor images are preserved across natural isomorphisms of functors. -/
theorem map_of_natIso {D : Type u'} [Category.{v'} D] {F G : C ⥤ D} (e : F ≅ G)
    {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsWeakPullback (F.map fst) (F.map snd) (F.map f) (F.map g)) :
    IsWeakPullback (G.map fst) (G.map snd) (G.map f) (G.map g) :=
  h.of_iso (e.app P) (e.app X) (e.app Y) (e.app Z)
    (e.hom.naturality fst) (e.hom.naturality snd) (e.hom.naturality f) (e.hom.naturality g)

end RetractAndIso

end IsWeakPullback

end WeakPullback

end TangentCategory

section WeakTPullback

open TangentCategory

variable {C : Type u} [Category.{v} C] [TangentCategory C]

/-- A commuting square is a *weak `T`-pullback* if its image under every iterate
`iter TangentCategory.T n` (`n : ℕ`) is a weak pullback. -/
@[expose]
def IsWeakTPullback {P X Y Z : C} (fst : P ⟶ X) (snd : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) :
    Prop :=
  ∀ n : ℕ, IsWeakPullback ((iter TangentCategory.T n).map fst)
    ((iter TangentCategory.T n).map snd) ((iter TangentCategory.T n).map f)
    ((iter TangentCategory.T n).map g)

/-- Definitional unfolding of `CategoryTheory.IsWeakTPullback`. -/
theorem isWeakTPullback_def {P X Y Z : C} (fst : P ⟶ X) (snd : P ⟶ Y) (f : X ⟶ Z)
    (g : Y ⟶ Z) :
    IsWeakTPullback fst snd f g =
      ∀ n : ℕ, IsWeakPullback ((iter TangentCategory.T n).map fst)
        ((iter TangentCategory.T n).map snd) ((iter TangentCategory.T n).map f)
        ((iter TangentCategory.T n).map g) := by rfl

/-- Characterization of `CategoryTheory.IsWeakTPullback`. -/
@[simp, grind =]
theorem isWeakTPullback_iff {P X Y Z : C} (fst : P ⟶ X) (snd : P ⟶ Y) (f : X ⟶ Z)
    (g : Y ⟶ Z) :
    IsWeakTPullback fst snd f g ↔
      ∀ n : ℕ, IsWeakPullback ((iter TangentCategory.T n).map fst)
        ((iter TangentCategory.T n).map snd) ((iter TangentCategory.T n).map f)
        ((iter TangentCategory.T n).map g) := by exact Iff.rfl

namespace IsWeakTPullback

open TangentCategory

section API

variable {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- Taking `n = 0` shows every weak `T`-pullback is a weak pullback. -/
theorem isWeakPullback (h : IsWeakTPullback fst snd f g) : IsWeakPullback fst snd f g := h 0

/-- Symmetry of weak `T`-pullbacks under transposing the square. -/
theorem flip (h : IsWeakTPullback fst snd f g) : IsWeakTPullback snd fst g f :=
  fun n ↦ (h n).flip

/-- Equivalence between a weak `T`-pullback and its transpose. -/
theorem flip_iff : IsWeakTPullback fst snd f g ↔ IsWeakTPullback snd fst g f :=
  ⟨flip, flip⟩

/-- Weak `T`-pullbacks are preserved by every iterate `iter T k`. -/
theorem map_iter (h : IsWeakTPullback fst snd f g) (k : ℕ) :
    IsWeakTPullback ((iter T k).map fst) ((iter T k).map snd) ((iter T k).map f)
      ((iter T k).map g) :=
  fun n ↦ IsWeakPullback.map_of_natIso (iterAddIso T k n) (h (k + n))

/-- Weak `T`-pullbacks are preserved by the tangent endofunctor `T`. -/
theorem map_T (h : IsWeakTPullback fst snd f g) :
    IsWeakTPullback (T.map fst) (T.map snd) (T.map f) (T.map g) :=
  fun n ↦ IsWeakPullback.map_of_natIso (iterSuccIso' T n) (h (n + 1))

end API

section PastingAndRetract

variable {X₁₁ X₁₂ X₁₃ X₂₁ X₂₂ X₂₃ X₃₁ X₃₂ : C}

/-- Horizontal pasting of two weak `T`-pullback squares is a weak `T`-pullback. -/
theorem paste_horiz {h₁₁ : X₁₁ ⟶ X₁₂} {h₁₂ : X₁₂ ⟶ X₁₃} {h₂₁ : X₂₁ ⟶ X₂₂} {h₂₂ : X₂₂ ⟶ X₂₃}
    {v₁₁ : X₁₁ ⟶ X₂₁} {v₁₂ : X₁₂ ⟶ X₂₂} {v₁₃ : X₁₃ ⟶ X₂₃}
    (s : IsWeakTPullback h₁₁ v₁₁ v₁₂ h₂₁) (t : IsWeakTPullback h₁₂ v₁₂ v₁₃ h₂₂) :
    IsWeakTPullback (h₁₁ ≫ h₁₂) v₁₁ v₁₃ (h₂₁ ≫ h₂₂) := fun n ↦ by
  simpa only [Functor.map_comp] using (s n).paste_horiz (t n)

/-- Vertical pasting of two weak `T`-pullback squares is a weak `T`-pullback. -/
theorem paste_vert {h₁₁ : X₁₁ ⟶ X₁₂} {h₂₁ : X₂₁ ⟶ X₂₂} {h₃₁ : X₃₁ ⟶ X₃₂}
    {v₁₁ : X₁₁ ⟶ X₂₁} {v₁₂ : X₁₂ ⟶ X₂₂} {v₂₁ : X₂₁ ⟶ X₃₁} {v₂₂ : X₂₂ ⟶ X₃₂}
    (s : IsWeakTPullback h₁₁ v₁₁ v₁₂ h₂₁) (t : IsWeakTPullback h₂₁ v₂₁ v₂₂ h₃₁) :
    IsWeakTPullback h₁₁ (v₁₁ ≫ v₂₁) (v₁₂ ≫ v₂₂) h₃₁ := fun n ↦ by
  simpa only [Functor.map_comp] using (s n).paste_vert (t n)

/-- Left cancellation for weak `T`-pullbacks against a right-hand `T`-pullback square preserved
by every iterate `iter T n`. -/
theorem of_right_pullback {h₁₁ : X₁₁ ⟶ X₁₂} {h₁₂ : X₁₂ ⟶ X₁₃} {h₂₁ : X₂₁ ⟶ X₂₂}
    {h₂₂ : X₂₂ ⟶ X₂₃} {v₁₁ : X₁₁ ⟶ X₂₁} {v₁₂ : X₁₂ ⟶ X₂₂} {v₁₃ : X₁₃ ⟶ X₂₃}
    (s : IsWeakTPullback (h₁₁ ≫ h₁₂) v₁₁ v₁₃ (h₂₁ ≫ h₂₂)) (w₁ : h₁₁ ≫ v₁₂ = v₁₁ ≫ h₂₁)
    (t : ∀ n : ℕ, IsPullback ((iter T n).map h₁₂) ((iter T n).map v₁₂) ((iter T n).map v₁₃)
      ((iter T n).map h₂₂)) :
    IsWeakTPullback h₁₁ v₁₁ v₁₂ h₂₁ := fun n ↦ by
  have sn := s n
  simp only [Functor.map_comp] at sn
  exact sn.of_right_isPullback
    (by simp only [← Functor.map_comp, w₁]) (t n)

/-- Weak `T`-pullbacks are closed under retracts of commuting squares. -/
theorem retract {P X Y Z P' X' Y' Z' : C}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    {fst' : P' ⟶ X'} {snd' : P' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (h' : IsWeakTPullback fst' snd' f' g') (w : fst ≫ f = snd ≫ g)
    (rP : P' ⟶ P) (rX : Retract X X') (rY : Retract Y Y') (sZ : Z ⟶ Z')
    (hfst : rP ≫ fst = fst' ≫ rX.r) (hsnd : rP ≫ snd = snd' ≫ rY.r)
    (hf : rX.i ≫ f' = f ≫ sZ) (hg : rY.i ≫ g' = g ≫ sZ) :
    IsWeakTPullback fst snd f g := fun n ↦
  (h' n).retract (by simp only [← Functor.map_comp, w]) ((iter T n).map rP)
    (rX.map (iter T n)) (rY.map (iter T n)) ((iter T n).map sZ)
    (by simp only [Retract.map_r, ← Functor.map_comp, hfst])
    (by simp only [Retract.map_r, ← Functor.map_comp, hsnd])
    (by simp only [Retract.map_i, ← Functor.map_comp, hf])
    (by simp only [Retract.map_i, ← Functor.map_comp, hg])

/-- Weak `T`-pullbacks are invariant under isomorphisms of commuting squares. -/
theorem of_iso {P X Y Z P' X' Y' Z' : C}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    {fst' : P' ⟶ X'} {snd' : P' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (h : IsWeakTPullback fst snd f g)
    (e₁ : P ≅ P') (e₂ : X ≅ X') (e₃ : Y ≅ Y') (e₄ : Z ≅ Z')
    (commfst : fst ≫ e₂.hom = e₁.hom ≫ fst') (commsnd : snd ≫ e₃.hom = e₁.hom ≫ snd')
    (commf : f ≫ e₄.hom = e₂.hom ≫ f') (commg : g ≫ e₄.hom = e₃.hom ≫ g') :
    IsWeakTPullback fst' snd' f' g' := fun n ↦
  (h n).of_iso ((iter T n).mapIso e₁) ((iter T n).mapIso e₂) ((iter T n).mapIso e₃)
    ((iter T n).mapIso e₄)
    (by simp only [Functor.mapIso_hom, ← Functor.map_comp, commfst])
    (by simp only [Functor.mapIso_hom, ← Functor.map_comp, commsnd])
    (by simp only [Functor.mapIso_hom, ← Functor.map_comp, commf])
    (by simp only [Functor.mapIso_hom, ← Functor.map_comp, commg])

end PastingAndRetract

end IsWeakTPullback

end WeakTPullback

section TangentSubmersion

variable {C : Type u} [Category.{v} C] [TangentCategory C]

/-- A morphism `f : A ⟶ B` in a tangent category is a *tangent submersion* if its naturality
square `(p.app A, T.map f, f, p.app B)` is a weak `T`-pullback. -/
@[expose]
def IsTangentSubmersion {A B : C} (f : A ⟶ B) : Prop :=
  IsWeakTPullback (TangentCategory.p.app A) (TangentCategory.T.map f) f (TangentCategory.p.app B)

/-- Definitional unfolding of `CategoryTheory.IsTangentSubmersion`. -/
theorem isTangentSubmersion_def {A B : C} (f : A ⟶ B) :
    IsTangentSubmersion f =
      IsWeakTPullback (TangentCategory.p.app A) (TangentCategory.T.map f) f
        (TangentCategory.p.app B) := by rfl

/-- Characterization of `CategoryTheory.IsTangentSubmersion`. -/
@[simp, grind =]
theorem isTangentSubmersion_iff {A B : C} (f : A ⟶ B) :
    IsTangentSubmersion f ↔
      IsWeakTPullback (TangentCategory.p.app A) (TangentCategory.T.map f) f
        (TangentCategory.p.app B) := by exact Iff.rfl

namespace IsTangentSubmersion

open TangentCategory

variable (C) in
/-- The `MorphismProperty C` of all tangent submersions in `C`. -/
@[expose]
def morphismProperty : MorphismProperty C :=
  fun _ _ f ↦ IsTangentSubmersion f

/-- Definitional unfolding of `CategoryTheory.IsTangentSubmersion.morphismProperty`. -/
theorem morphismProperty_def :
    morphismProperty C = fun _ _ f ↦ IsTangentSubmersion f := by rfl

/-- Characterization of membership in `CategoryTheory.IsTangentSubmersion.morphismProperty`. -/
@[simp, grind =]
theorem morphismProperty_iff {A B : C} (f : A ⟶ B) :
    morphismProperty C f ↔ IsTangentSubmersion f := by exact Iff.rfl

/-- Every identity morphism is a tangent submersion. -/
theorem id (A : C) : IsTangentSubmersion (𝟙 A) := by
  rw [isTangentSubmersion_iff, isWeakTPullback_iff]
  intro n
  simpa only [Functor.map_id, Functor.id_obj] using
    IsWeakPullback.of_isPullback (IsPullback.id_vert ((iter T n).map (p.app A)))

/-- Tangent submersions are closed under composition. -/
theorem comp {A B D : C} {f : A ⟶ B} {g : B ⟶ D} (hf : IsTangentSubmersion f)
    (hg : IsTangentSubmersion g) : IsTangentSubmersion (f ≫ g) := by
  rw [isTangentSubmersion_iff] at hf hg ⊢
  simpa only [T.map_comp] using hf.paste_vert hg

/-- Every isomorphism is a tangent submersion. -/
theorem of_isIso {A B : C} (f : A ⟶ B) [IsIso f] : IsTangentSubmersion f := by
  rw [isTangentSubmersion_iff, isWeakTPullback_iff]
  intro n
  have hw : p.app A ≫ f = T.map f ≫ p.app B := by simp
  exact IsWeakPullback.of_isPullback
    (IsPullback.of_vert_isIso ⟨by simp only [← Functor.map_comp, hw]⟩)

/-- Tangent submersions are closed under retracts in the arrow category. -/
theorem retract {A B A' B' : C} {f : A ⟶ B} {g : A' ⟶ B'} (hr : RetractArrow f g)
    (hg : IsTangentSubmersion g) : IsTangentSubmersion f := by
  rw [isTangentSubmersion_iff] at hg ⊢
  exact hg.retract (by simp) (T.map hr.r.left) hr.left (hr.right.map T) hr.i.right
    (by simp) (by simp only [Retract.map_r, RetractArrow.right_r, ← T.map_comp, hr.r_w])
    hr.i_w (by simp)

/-- Any `T`-pullback (preserved by every iterate `iter T n`) of a tangent submersion is again a
tangent submersion. -/
theorem of_isTPullback {A B M N : C} {f : A ⟶ M} {v : A ⟶ B} {u : M ⟶ N} {g : B ⟶ N}
    (hp : ∀ n : ℕ, IsPullback ((iter T n).map f) ((iter T n).map v) ((iter T n).map u)
      ((iter T n).map g))
    (hu : IsTangentSubmersion u) : IsTangentSubmersion v := by
  rw [isTangentSubmersion_iff] at hu ⊢
  have hw : IsWeakTPullback f v u g := fun n ↦ IsWeakPullback.of_isPullback (hp n)
  have houter := hw.map_T.paste_horiz hu
  have hp1 : T.map f ≫ p.app M = p.app A ≫ f := by simp
  have hp2 : T.map g ≫ p.app N = p.app B ≫ g := by simp
  rw [hp1, hp2] at houter
  exact houter.of_right_pullback (by simp) hp

/-- Tangent submersions are closed under applying the tangent endofunctor `T`. -/
theorem map_T {A B : C} {f : A ⟶ B} (hf : IsTangentSubmersion f) :
    IsTangentSubmersion (T.map f) := by
  rw [isTangentSubmersion_iff] at hf ⊢
  let cIso (X : C) : T.obj (T.obj X) ≅ T.obj (T.obj X) :=
    ⟨c.app X, c.app X, c_c X, c_c X⟩
  exact hf.map_T.of_iso (cIso A) (Iso.refl _) (cIso B) (Iso.refl _)
    (by dsimp [cIso]; rw [Category.comp_id, c_proj_snd])
    (by dsimp [cIso]; simpa using c.naturality f)
    (by simp)
    (by dsimp [cIso]; rw [Category.comp_id, c_proj_snd])

/-- When the pullback of `f : A ⟶ B` along `p.app B` exists and `f` is a tangent submersion, the
horizontal descent morphism `(p.app A, T.map f)` into the pullback is a split epimorphism
(admitting a horizontal lift section). -/
theorem isSplitEpi_lift {A B P' : C} {f : A ⟶ B} {p0 : P' ⟶ A} {p1 : P' ⟶ T.obj B}
    (hp : IsPullback p0 p1 f (p.app B)) (hf : IsTangentSubmersion f) :
    IsSplitEpi (hp.lift (p.app A) (T.map f) (by simp)) :=
  (IsWeakPullback.isSplitEpi_lift hp _).mp ((isTangentSubmersion_iff f).mp hf).isWeakPullback

instance instContainsIdentities : (morphismProperty C).ContainsIdentities where
  id_mem := IsTangentSubmersion.id

instance instIsStableUnderComposition : (morphismProperty C).IsStableUnderComposition where
  comp_mem _ _ hf hg := hf.comp hg

instance instIsMultiplicative : (morphismProperty C).IsMultiplicative where

instance instIsStableUnderRetracts : (morphismProperty C).IsStableUnderRetracts where
  of_retract hr hg := hg.retract hr

end IsTangentSubmersion

end TangentSubmersion

section IsTangentDisplayClass

section Retractive

variable {C : Type u} [Category.{v} C]

/-- A morphism property `D` is *retractive* if it is closed under retracts in the arrow
category. -/
class IsTangentDisplayClass.IsRetractive (D : MorphismProperty C) : Prop where
  /-- Closure under retracts in the arrow category. -/
  isStableUnderRetracts : D.IsStableUnderRetracts

attribute [instance] IsTangentDisplayClass.IsRetractive.isStableUnderRetracts

/-- Characterization of `CategoryTheory.IsTangentDisplayClass.IsRetractive`. -/
theorem IsTangentDisplayClass.isRetractive_iff (D : MorphismProperty C) :
    IsTangentDisplayClass.IsRetractive D ↔ D.IsStableUnderRetracts :=
  ⟨fun h ↦ h.isStableUnderRetracts, fun h ↦ ⟨h⟩⟩

end Retractive

section DisplayClass

variable {C : Type u} [Category.{v} C] [TangentCategory C]

/-- A `MorphismProperty C` is a *tangent display system* (or *tangent display class*) in a
tangent category `C` if it is closed under `T`, admits all pullbacks along its morphisms, is
stable under base change, and every pullback square along a morphism in the class is a
`T`-pullback (preserved by every iterate `iter T n`). -/
class IsTangentDisplayClass (D : MorphismProperty C) : Prop
    extends D.HasPullbacks, D.IsStableUnderBaseChange where
  /-- Closure under the tangent endofunctor `T`. -/
  map_T : ∀ {X Y : C} {f : X ⟶ Y}, D f → D (TangentCategory.T.map f)
  /-- `T`-stability under reindexing: every iterate `iter T n` preserves every pullback square
  along a morphism in `D`. -/
  preserves_isPullback : ∀ {P X Y S : C} {f' : P ⟶ X} {g' : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S},
    D f → IsPullback f' g' f g → ∀ n : ℕ,
      IsPullback ((iter TangentCategory.T n).map f') ((iter TangentCategory.T n).map g')
        ((iter TangentCategory.T n).map f) ((iter TangentCategory.T n).map g)

namespace IsTangentDisplayClass

/-- Equivalence characterizing `CategoryTheory.IsTangentDisplayClass`. -/
theorem isTangentDisplayClass_iff (D : MorphismProperty C) :
    IsTangentDisplayClass D ↔
      (∀ {X Y : C} {f : X ⟶ Y}, D f → D (TangentCategory.T.map f)) ∧
        D.HasPullbacks ∧ D.IsStableUnderBaseChange ∧
        (∀ {P X Y S : C} {f' : P ⟶ X} {g' : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S},
          D f → IsPullback f' g' f g → ∀ n : ℕ,
            IsPullback ((iter TangentCategory.T n).map f') ((iter TangentCategory.T n).map g')
              ((iter TangentCategory.T n).map f) ((iter TangentCategory.T n).map g)) :=
  ⟨fun h ↦ ⟨h.map_T, h.toHasPullbacks, h.toIsStableUnderBaseChange, h.preserves_isPullback⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦
      { toHasPullbacks := h2
        toIsStableUnderBaseChange := h3
        map_T := h1
        preserves_isPullback := h4 }⟩

/-- Every iterate `iter T n` preserves the cospan pullback limit `cospan f g` whenever `f` belongs
to a tangent display system `D`. -/
theorem preservesLimit_cospan (D : MorphismProperty C) [IsTangentDisplayClass D]
    {X Y S : C} {f : X ⟶ S} (g : Y ⟶ S) (hf : D f) (n : ℕ) :
    PreservesLimit (cospan f g) (iter TangentCategory.T n) := by
  have : HasPullback f g := D.hasPullback g hf
  exact (IsPullback.of_hasPullback f g).preservesLimit_cospan_iff.mpr
    (preserves_isPullback hf (IsPullback.of_hasPullback f g) n)

/-- Symmetric form of `preserves_isPullback` when the right leg `g` belongs to `D`. -/
theorem preserves_isPullback_flip (D : MorphismProperty C) [IsTangentDisplayClass D]
    {P X Y S : C} {f' : P ⟶ X} {g' : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S} (hg : D g)
    (sq : IsPullback f' g' f g) (n : ℕ) :
    IsPullback ((iter TangentCategory.T n).map f') ((iter TangentCategory.T n).map g')
      ((iter TangentCategory.T n).map f) ((iter TangentCategory.T n).map g) :=
  (preserves_isPullback hg sq.flip n).flip

/-- A morphism property `D` in a tangent category is *proper* if every tangent bundle projection
`p.app X` lies in `D`. -/
class IsProper (D : MorphismProperty C) : Prop where
  /-- Every bundle projection `p.app X` lies in `D`. -/
  p_mem : ∀ X : C, D (TangentCategory.p.app X)

/-- Characterization of `CategoryTheory.IsTangentDisplayClass.IsProper`. -/
theorem isProper_iff (D : MorphismProperty C) :
    IsProper D ↔ ∀ X : C, D (TangentCategory.p.app X) :=
  ⟨fun h ↦ h.p_mem, fun h ↦ ⟨h⟩⟩

variable (C) in
/-- If pullbacks along tangent submersions exist in `C` and are preserved by every iterate
`iter T n`, then tangent submersions form a tangent display system on `C`. -/
theorem ofTangentSubmersion [hpb : (IsTangentSubmersion.morphismProperty C).HasPullbacks]
    (hpres : ∀ {X Y S : C} {f : X ⟶ S} (g : Y ⟶ S), IsTangentSubmersion f → ∀ n : ℕ,
      PreservesLimit (cospan f g) (iter TangentCategory.T n)) :
    IsTangentDisplayClass (IsTangentSubmersion.morphismProperty C) where
  toHasPullbacks := hpb
  toIsStableUnderBaseChange :=
    { of_isPullback := fun {X Y Y' S f g f' g'} sq hg ↦ by
        have hp : ∀ n : ℕ, IsPullback ((iter TangentCategory.T n).map f')
            ((iter TangentCategory.T n).map g') ((iter TangentCategory.T n).map g)
            ((iter TangentCategory.T n).map f) := fun n ↦ by
          have := hpres f hg n
          exact sq.map (iter TangentCategory.T n)
        exact IsTangentSubmersion.of_isTPullback hp hg }
  map_T hf := hf.map_T
  preserves_isPullback {P X Y S f' g' f g} hf sq n := by
    have := hpres g hf n
    exact sq.map (iter TangentCategory.T n)

/-- Tangent submersions are always retractive. -/
instance instIsRetractiveSubmersion :
    IsRetractive (IsTangentSubmersion.morphismProperty C) where
  isStableUnderRetracts := inferInstance

variable (C) in
/-- Variant of `ofTangentSubmersion` taking explicit preservation of `IsPullback` squares along
tangent submersions. -/
theorem ofTangentSubmersionOfIsTPullback
    [hpb : (IsTangentSubmersion.morphismProperty C).HasPullbacks]
    (hpres : ∀ {P X Y S : C} {f' : P ⟶ X} {g' : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S},
      IsTangentSubmersion f → IsPullback f' g' f g → ∀ n : ℕ,
        IsPullback ((iter TangentCategory.T n).map f') ((iter TangentCategory.T n).map g')
          ((iter TangentCategory.T n).map f) ((iter TangentCategory.T n).map g)) :
    IsTangentDisplayClass (IsTangentSubmersion.morphismProperty C) :=
  ofTangentSubmersion C fun g hf n ↦ by
    have : HasPullback _ g := hpb.hasPullback g hf
    exact (IsPullback.of_hasPullback _ g).preservesLimit_cospan_iff.mpr
      (hpres hf (IsPullback.of_hasPullback _ g) n)

end IsTangentDisplayClass

end DisplayClass

end IsTangentDisplayClass

section Witnesses

open TangentCategory

section IsomorphismsWitness

variable (C : Type u) [Category.{v} C] [TangentCategory C]

/-- In any tangent category `C` (without assuming general pullbacks), the class of isomorphisms
forms a tangent display system. -/
instance IsTangentDisplayClass.isomorphisms :
    IsTangentDisplayClass (MorphismProperty.isomorphisms C) where
  toHasPullbacks :=
    { hasPullback := fun {X Y S f} g (hf : IsIso f) ↦
        (IsPullback.of_vert_isIso (fst := g ≫ inv f) (snd := 𝟙 Y)
          ⟨by simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id,
            Category.id_comp]⟩).hasPullback }
  toIsStableUnderBaseChange := inferInstance
  map_T {X Y f} (_hf : IsIso f) := inferInstanceAs (IsIso (TangentCategory.T.map f))
  preserves_isPullback {P X Y S f' g' f g} (_hf : IsIso f) sq n := by
    have : IsIso g' := sq.isIso_snd_of_isIso
    exact IsPullback.of_vert_isIso ((iter TangentCategory.T n).map_commSq sq.toCommSq)

/-- The tangent display system of isomorphisms is retractive. -/
instance IsTangentDisplayClass.instIsRetractiveIsomorphisms :
    IsTangentDisplayClass.IsRetractive (MorphismProperty.isomorphisms C) where
  isStableUnderRetracts := inferInstance

end IsomorphismsWitness

section DiscreteWitness

/-- In the discrete tangent category `TangentCategory.discrete C`, every morphism is a tangent
submersion. -/
theorem isTangentSubmersion_discrete {C : Type u} [Category.{v} C] {A B : C} (f : A ⟶ B) :
    @IsTangentSubmersion C _ (TangentCategory.discrete C) A B f := by
  rw [@isTangentSubmersion_iff C _ (TangentCategory.discrete C),
    @isWeakTPullback_iff C _ (TangentCategory.discrete C)]
  intro n
  simpa only [TangentCategory.discrete_p, TangentCategory.discrete_T, NatTrans.id_app,
    Functor.id_obj, Functor.map_id, Functor.id_map] using
    IsWeakPullback.of_isPullback (IsPullback.id_horiz ((iter (𝟭 C) n).map f))

/-- On any category `C` with pullbacks equipped with `TangentCategory.discrete C`, tangent
submersions (= all morphisms) form a tangent display system. -/
theorem IsTangentDisplayClass.ofDiscrete (C : Type u) [Category.{v} C] [HasPullbacks C] :
    @IsTangentDisplayClass C _ (TangentCategory.discrete C)
      (@IsTangentSubmersion.morphismProperty C _ (TangentCategory.discrete C)) :=
  @IsTangentDisplayClass.ofTangentSubmersion C _ (TangentCategory.discrete C) inferInstance
    fun _ _ n ↦ preservesLimit_of_natIso _ ((idIterIso C n).symm)

/-- Tangent submersions in `TangentCategory.discrete C` are retractive. -/
theorem IsTangentDisplayClass.isRetractive_ofDiscrete (C : Type u) [Category.{v} C] :
    IsTangentDisplayClass.IsRetractive
      (@IsTangentSubmersion.morphismProperty C _ (TangentCategory.discrete C)) :=
  @IsTangentDisplayClass.instIsRetractiveSubmersion C _ (TangentCategory.discrete C)

/-- Tangent submersions in `TangentCategory.discrete C` are proper. -/
theorem IsTangentDisplayClass.isProper_ofDiscrete (C : Type u) [Category.{v} C] :
    @IsTangentDisplayClass.IsProper C _ (TangentCategory.discrete C)
      (@IsTangentSubmersion.morphismProperty C _ (TangentCategory.discrete C)) :=
  @IsTangentDisplayClass.IsProper.mk C _ (TangentCategory.discrete C) _ fun X ↦ by
    change @IsTangentSubmersion.morphismProperty C _ (TangentCategory.discrete C) _ X _
    exact (@IsTangentSubmersion.morphismProperty_iff C _ (TangentCategory.discrete C) _ X _).mpr
      (isTangentSubmersion_discrete _)

end DiscreteWitness

section PreadditiveCartesianWitness

open MonoidalCategory CartesianMonoidalCategory

private lemma diagEndofunctor_preserves_isWeakPullback {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] {P X Y Z : C} {fst_sq : P ⟶ X} {snd_sq : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsWeakPullback fst_sq snd_sq f g) :
    IsWeakPullback ((diagEndofunctor C).map fst_sq) ((diagEndofunctor C).map snd_sq)
      ((diagEndofunctor C).map f) ((diagEndofunctor C).map g) where
  w := by simp only [← Functor.map_comp, h.w]
  exists_lift {W} x y hw := by
    let x' : W ⟶ X ⊗ X := x
    let y' : W ⟶ Y ⊗ Y := y
    have hw' : x' ≫ (f ⊗ₘ f) = y' ≫ (g ⊗ₘ g) := hw
    have h1 : (x' ≫ fst X X) ≫ f = (y' ≫ fst Y Y) ≫ g := by
      simpa only [Category.assoc, tensorHom_fst] using congrArg (· ≫ fst Z Z) hw'
    have h2 : (x' ≫ snd X X) ≫ f = (y' ≫ snd Y Y) ≫ g := by
      simpa only [Category.assoc, tensorHom_snd] using congrArg (· ≫ snd Z Z) hw'
    obtain ⟨u₁, hu₁0, hu₁1⟩ := h.exists_lift _ _ h1
    obtain ⟨u₂, hu₂0, hu₂1⟩ := h.exists_lift _ _ h2
    dsimp only [x', y'] at hu₁0 hu₁1 hu₂0 hu₂1
    refine ⟨lift u₁ u₂, ?_, ?_⟩ <;> apply hom_ext <;>
      simp [diagEndofunctor_map, hu₁0, hu₁1, hu₂0, hu₂1]

private lemma diagEndofunctor_iter_preserves_isWeakPullback {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] {P X Y Z : C} {fst_sq : P ⟶ X} {snd_sq : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsWeakPullback fst_sq snd_sq f g) :
    ∀ n : ℕ, IsWeakPullback ((iter (diagEndofunctor C) n).map fst_sq)
      ((iter (diagEndofunctor C) n).map snd_sq) ((iter (diagEndofunctor C) n).map f)
      ((iter (diagEndofunctor C) n).map g)
  | 0 => h
  | n + 1 => diagEndofunctor_preserves_isWeakPullback
      (diagEndofunctor_iter_preserves_isWeakPullback h n)

private lemma diagEndofunctor_iter_preservesLimits (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory C] :
    ∀ n : ℕ, PreservesLimitsOfSize.{0, 0} (iter (diagEndofunctor C) n)
  | 0 => by rw [iter_zero]; infer_instance
  | n + 1 => by
    rw [iter_succ]
    have := diagEndofunctor_iter_preservesLimits C n
    infer_instance

/-- In `TangentCategory.ofPreadditiveCartesian C`, a morphism `f : A ⟶ B` is a tangent submersion
if and only if `f` is a split epimorphism. -/
theorem isTangentSubmersion_ofPreadditiveCartesian_iff {C : Type u} [Category.{v} C]
    [Preadditive C] [CartesianMonoidalCategory C] {A B : C} (f : A ⟶ B) :
    @IsTangentSubmersion C _ (TangentCategory.ofPreadditiveCartesian C) A B f ↔ IsSplitEpi f := by
  rw [@isTangentSubmersion_iff C _ (TangentCategory.ofPreadditiveCartesian C),
    @isWeakTPullback_iff C _ (TangentCategory.ofPreadditiveCartesian C)]
  constructor
  · intro h
    have h0 : IsWeakPullback (fst A A) (f ⊗ₘ f) f (fst B B) := h 0
    have hw : (0 : B ⟶ A) ≫ f = lift (0 : B ⟶ B) (𝟙 B) ≫ fst B B := by simp
    obtain ⟨u, _, hu1⟩ := h0.exists_lift (0 : B ⟶ A) (lift (0 : B ⟶ B) (𝟙 B)) hw
    have hsnd := congrArg (· ≫ snd B B) hu1
    rw [Category.assoc, tensorHom_snd, lift_snd] at hsnd
    exact IsSplitEpi.mk' ⟨u ≫ snd A A, by simpa only [← Category.assoc] using hsnd⟩
  · intro ⟨⟨s, hs⟩⟩ n
    have hw : IsWeakPullback (fst A A) (f ⊗ₘ f) f (fst B B) :=
      { w := by simp
        exists_lift := fun {W} h k hk ↦ ⟨lift h (k ≫ snd B B ≫ s), by simp, by
          apply hom_ext <;> simp [Category.assoc, hs, hk]⟩ }
    exact diagEndofunctor_iter_preserves_isWeakPullback hw n

/-- Every tangent bundle projection `p.app X = fst X X` in
`TangentCategory.ofPreadditiveCartesian C` is a tangent submersion. -/
theorem isTangentSubmersion_ofPreadditiveCartesian_p {C : Type u} [Category.{v} C] [Preadditive C]
    [CartesianMonoidalCategory C] (X : C) :
    @IsTangentSubmersion C _ (TangentCategory.ofPreadditiveCartesian C) _ X
      ((TangentCategory.ofPreadditiveCartesian C).p.app X) := by
  rw [isTangentSubmersion_ofPreadditiveCartesian_iff]
  exact IsSplitEpi.mk' ⟨(TangentCategory.ofPreadditiveCartesian C).zero.app X,
    (TangentCategory.ofPreadditiveCartesian C).zero_proj X⟩

/-- On any preadditive Cartesian monoidal category `C` with pullbacks, tangent submersions form a
tangent display system with respect to `TangentCategory.ofPreadditiveCartesian C`. -/
theorem IsTangentDisplayClass.ofPreadditiveCartesian (C : Type u) [Category.{v} C]
    [Preadditive C] [CartesianMonoidalCategory C] [HasPullbacks C] :
    @IsTangentDisplayClass C _ (TangentCategory.ofPreadditiveCartesian C)
      (@IsTangentSubmersion.morphismProperty C _ (TangentCategory.ofPreadditiveCartesian C)) :=
  @IsTangentDisplayClass.ofTangentSubmersion C _ (TangentCategory.ofPreadditiveCartesian C)
    inferInstance fun _ _ n ↦
      (diagEndofunctor_iter_preservesLimits C n).preservesLimitsOfShape.preservesLimit

/-- Tangent submersions in `TangentCategory.ofPreadditiveCartesian C` are retractive. -/
theorem IsTangentDisplayClass.isRetractive_ofPreadditiveCartesian (C : Type u) [Category.{v} C]
    [Preadditive C] [CartesianMonoidalCategory C] :
    IsTangentDisplayClass.IsRetractive
      (@IsTangentSubmersion.morphismProperty C _ (TangentCategory.ofPreadditiveCartesian C)) :=
  @IsTangentDisplayClass.instIsRetractiveSubmersion C _
    (TangentCategory.ofPreadditiveCartesian C)

/-- Tangent submersions in `TangentCategory.ofPreadditiveCartesian C` are proper. -/
theorem IsTangentDisplayClass.isProper_ofPreadditiveCartesian (C : Type u) [Category.{v} C]
    [Preadditive C] [CartesianMonoidalCategory C] :
    @IsTangentDisplayClass.IsProper C _ (TangentCategory.ofPreadditiveCartesian C)
      (@IsTangentSubmersion.morphismProperty C _ (TangentCategory.ofPreadditiveCartesian C)) :=
  @IsTangentDisplayClass.IsProper.mk C _ (TangentCategory.ofPreadditiveCartesian C) _ fun X ↦ by
    change @IsTangentSubmersion.morphismProperty C _
      (TangentCategory.ofPreadditiveCartesian C) _ X _
    exact (@IsTangentSubmersion.morphismProperty_iff C _
      (TangentCategory.ofPreadditiveCartesian C) _ X _).mpr
      (isTangentSubmersion_ofPreadditiveCartesian_p X)

/-- Concrete tangent display system of tangent submersions on `AddCommGrpCat.{u}` equipped with
`addCommGrpCatTangent.{u}`. -/
theorem IsTangentDisplayClass.addCommGrpCat :
    @IsTangentDisplayClass AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}
      (@IsTangentSubmersion.morphismProperty AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}) :=
  @IsTangentDisplayClass.ofPreadditiveCartesian AddCommGrpCat.{u} _ _
    AddCommGrpCat.cartesianMonoidalCategory inferInstance

/-- Tangent submersions in `addCommGrpCatTangent.{u}` are retractive. -/
theorem IsTangentDisplayClass.isRetractive_addCommGrpCat :
    IsTangentDisplayClass.IsRetractive
      (@IsTangentSubmersion.morphismProperty AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}) :=
  @IsTangentDisplayClass.isRetractive_ofPreadditiveCartesian AddCommGrpCat.{u} _ _
    AddCommGrpCat.cartesianMonoidalCategory

/-- Tangent submersions in `addCommGrpCatTangent.{u}` are proper. -/
theorem IsTangentDisplayClass.isProper_addCommGrpCat :
    @IsTangentDisplayClass.IsProper AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}
      (@IsTangentSubmersion.morphismProperty AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}) :=
  @IsTangentDisplayClass.isProper_ofPreadditiveCartesian AddCommGrpCat.{u} _ _
    AddCommGrpCat.cartesianMonoidalCategory

/-- Every tangent bundle projection `p.app G` in `addCommGrpCatTangent.{u}` is a tangent
submersion. -/
theorem isTangentSubmersion_addCommGrpCat_p (G : AddCommGrpCat.{u}) :
    @IsTangentSubmersion AddCommGrpCat.{u} _ addCommGrpCatTangent.{u} _ G
      ((addCommGrpCatTangent.{u}).p.app G) :=
  @isTangentSubmersion_ofPreadditiveCartesian_p AddCommGrpCat.{u} _ _
    AddCommGrpCat.cartesianMonoidalCategory G

/-- Strict inclusion witness: on `G = AddCommGrpCat.of (ULift.{u} ℤ)`, the bundle projection
`p.app G` is a tangent submersion that is not an isomorphism. -/
theorem not_isIso_addCommGrpCat_p :
    ¬ IsIso ((addCommGrpCatTangent.{u}).p.app (AddCommGrpCat.of (ULift.{u} ℤ))) := by
  have : CartesianMonoidalCategory AddCommGrpCat.{u} := AddCommGrpCat.cartesianMonoidalCategory
  let G := AddCommGrpCat.of (ULift.{u} ℤ)
  intro h
  let pG := (addCommGrpCatTangent.{u}).p.app G
  have : IsIso pG := h
  have h1 := ConcreteCategory.congr_hom (IsIso.hom_inv_id pG) (⟨(0 : ℤ)⟩, ⟨(1 : ℤ)⟩)
  have hp0 : pG (⟨(0 : ℤ)⟩, ⟨(1 : ℤ)⟩) = (0 : G) := rfl
  have hcomp : (pG ≫ inv pG) (⟨(0 : ℤ)⟩, ⟨(1 : ℤ)⟩) = (inv pG) (0 : G) := by
    change (inv pG) (pG (⟨(0 : ℤ)⟩, ⟨(1 : ℤ)⟩)) = _
    rw [hp0]
  have hzero : (inv pG) (0 : G) = 0 := map_zero (inv pG).hom
  have hsnd := congrArg (fun p : ULift.{u} ℤ × ULift.{u} ℤ ↦ p.2.down)
    ((hcomp.trans hzero).symm.trans h1)
  cases hsnd

/-- On `AddCommGrpCat.{u}` with `addCommGrpCatTangent.{u}`, the display system of isomorphisms is
not proper. -/
theorem IsTangentDisplayClass.not_isProper_isomorphisms_addCommGrpCat :
    ¬ @IsTangentDisplayClass.IsProper AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}
      (MorphismProperty.isomorphisms AddCommGrpCat.{u}) := fun h ↦
  not_isIso_addCommGrpCat_p
    (@IsTangentDisplayClass.IsProper.p_mem _ _ addCommGrpCatTangent.{u} _ h
      (AddCommGrpCat.of (ULift.{u} ℤ)))

/-- Strict separation witness: on `G = AddCommGrpCat.of (ULift.{u} ℤ)`, `2 • 𝟙 G` is not a
tangent submersion in `addCommGrpCatTangent.{u}`. -/
theorem not_isTangentSubmersion_addCommGrpCat_two_smul :
    ¬ @IsTangentSubmersion AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}
      (AddCommGrpCat.of (ULift.{u} ℤ)) (AddCommGrpCat.of (ULift.{u} ℤ))
      (𝟙 (AddCommGrpCat.of (ULift.{u} ℤ)) + 𝟙 (AddCommGrpCat.of (ULift.{u} ℤ))) := by
  let G := AddCommGrpCat.of (ULift.{u} ℤ)
  intro h
  have : IsSplitEpi (𝟙 G + 𝟙 G) :=
    (@isTangentSubmersion_ofPreadditiveCartesian_iff AddCommGrpCat.{u} _ _
      AddCommGrpCat.cartesianMonoidalCategory G G (𝟙 G + 𝟙 G)).mp h
  have hs := ConcreteCategory.congr_hom (IsSplitEpi.id (𝟙 G + 𝟙 G))
    (⟨(1 : ℤ)⟩ : ULift.{u} ℤ)
  have hsum : (section_ (𝟙 G + 𝟙 G) ≫ (𝟙 G + 𝟙 G)) (⟨(1 : ℤ)⟩ : ULift.{u} ℤ) =
      section_ (𝟙 G + 𝟙 G) ⟨(1 : ℤ)⟩ + section_ (𝟙 G + 𝟙 G) ⟨(1 : ℤ)⟩ := by
    rw [Preadditive.comp_add, Category.comp_id]; rfl
  have hs' := congrArg ULift.down (hsum.symm.trans hs)
  change (section_ (𝟙 G + 𝟙 G) ⟨(1 : ℤ)⟩).down +
      (section_ (𝟙 G + 𝟙 G) ⟨(1 : ℤ)⟩).down = (1 : ℤ) at hs'
  omega

end PreadditiveCartesianWitness

end Witnesses

end CategoryTheory
