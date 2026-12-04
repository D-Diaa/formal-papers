/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialSet.StratifiedSimplicialSet.ComplicialModel
public import PaperLib.AlgebraicTopology.SimplicialSet.StratifiedSimplicialSet.Truncation
public import Mathlib.AlgebraicTopology.Quasicategory.Basic

/-!
# Complicial Lifting Criteria, Kan and Quasicategory Bridges, and Complicial Subcategories

This module develops `k`-complicial and strict `k`-complicial sets, explicit horn-and-thinness
lifting characterizations of weak and strict complicial sets, discrete positive and negative
witnesses on nontrivial vertex sets, stability under `coreFunctor k`, bridges to Kan complexes and
quasicategories, and the full subcategories of complicial sets with their restricted `k`-core
adjunction.

All definitions and theorems are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.StratSSet.IsKComplicial`, `PaperLib.StratSSet.IsStrictKComplicial`: `k`-complicial and
  strict `k`-complicial predicates on `StratSSet`.
- `PaperLib.StratSSet.twoPointSharp`: two-point maximally stratified discrete simplicial set.
- `PaperLib.StratSSet.ComplicialSet`, `PaperLib.StratSSet.StrictComplicialSet`,
  `PaperLib.StratSSet.KComplicialSet`: full subcategories of weak, strict, and `k`-complicial sets
  in `StratSSet`.
- `PaperLib.StratSSet.strictComplicialToComplicial`, `PaperLib.StratSSet.kComplicialToComplicial`,
  `PaperLib.StratSSet.kComplicialInclusion`, `PaperLib.StratSSet.complicialCoreFunctor`,
  `PaperLib.StratSSet.kComplicialCoreAdj`: inclusion functors and the restricted `k`-core
  adjunction.

## Main results

- `PaperLib.StratSSet.isComplicial_iff_rlp_sharp_stdSimplex_zero`,
  `PaperLib.StratSSet.isComplicial_iff_lifts`,
  `PaperLib.StratSSet.exists_complicialThinnessExtension_lift_iff`,
  `PaperLib.StratSSet.existsUnique_complicialThinnessExtension_lift_iff`,
  `PaperLib.StratSSet.isStrictComplicial_iff_unique_lifts`: explicit lifting criteria for weak and
  strict complicial sets.
- `PaperLib.StratSSet.isStrictComplicial_sharp_const`,
  `PaperLib.StratSSet.isStrictKComplicial_twoPointSharp`,
  `PaperLib.StratSSet.not_isComplicial_complicialThinnessDomain_two_one`: discrete strict
  `k`-complicial witnesses and negative witness `Δ^1[2]'`.
- `PaperLib.StratSSet.IsComplicial.coreFunctor_obj`,
  `PaperLib.StratSSet.IsComplicial.isKComplicial_coreFunctor`,
  `PaperLib.StratSSet.IsStrictComplicial.coreFunctor_obj`,
  `PaperLib.StratSSet.IsStrictComplicial.isStrictKComplicial_coreFunctor`: stability of weak and
  strict complicial sets under `coreFunctor k`.
- `PaperLib.StratSSet.isComplicial_sharp_iff_kanComplex`,
  `PaperLib.StratSSet.isZeroComplicial_sharp_iff_kanComplex`,
  `PaperLib.StratSSet.isZeroComplicial_iff_kanComplex_and_isZeroTrivial`,
  `PaperLib.StratSSet.kanComplex_thinCore_of_isComplicial`,
  `PaperLib.StratSSet.quasicategory_of_isOneComplicial`: Kan complex and quasicategory
  correspondences.

## References

* [D. R. B. Verity, *Weak complicial sets I. Basic homotopy theory*][verity_2008_weak] (2008),
  Adv. Math. 219(4), 1081--1149, doi:10.1016/j.aim.2008.06.003.
* [D. R. B. Verity, *Complicial sets characterising the simplicial nerves of strict
  ω-categories*][verity_2008_memo] (2008), Mem. Amer. Math. Soc. 193(905),
  doi:10.1090/memo/0905.
* [V. Ozornova and M. Rovelli, *Model structures for (∞,n)–categories on (pre)stratified
  simplicial sets and prestratified simplicial spaces*][ozornova_rovelli_2020] (2020),
  Algebr. Geom. Topol. 20(3), 1543--1600, doi:10.2140/agt.2020.20.1543, arXiv:1809.10621.
* [E. Riehl and D. Verity, *Elements of ∞-Category Theory*][RiehlVerity2022] (2022), Cambridge
  Studies in Advanced Mathematics, Cambridge University Press, doi:10.1017/9781108936880.

## Tags

stratified simplicial set, complicial set, k-complicial set, Kan complex, quasicategory, core
-/

public section

universe u

open CategoryTheory Limits Opposite
open scoped Simplicial

namespace PaperLib.StratSSet

section KComplicialPredicates

/-- A stratified simplicial set `X` is a *`k`-complicial set* (`k : ℕ`) if it is both a complicial
set and `k`-trivial. -/
def IsKComplicial (k : ℕ) (X : StratSSet.{u}) : Prop := IsComplicial X ∧ IsKTrivial k X

/-- `X` is `k`-complicial iff it is both complicial and `k`-trivial. -/
@[grind =] lemma isKComplicial_iff (k : ℕ) (X : StratSSet.{u}) :
    IsKComplicial k X ↔ IsComplicial X ∧ IsKTrivial k X := Iff.rfl

/-- Every `k`-complicial set is a complicial set. -/
lemma IsKComplicial.isComplicial {k : ℕ} {X : StratSSet.{u}} (h : IsKComplicial k X) :
    IsComplicial X := h.1

/-- Every `k`-complicial set is `k`-trivial. -/
lemma IsKComplicial.isKTrivial {k : ℕ} {X : StratSSet.{u}} (h : IsKComplicial k X) :
    IsKTrivial k X := h.2

/-- Monotonicity of `k`-compliciality: if `k ≤ l` and `X` is `k`-complicial, then `X` is
`l`-complicial. -/
lemma IsKComplicial.mono {k l : ℕ} {X : StratSSet.{u}} (hkl : k ≤ l) (h : IsKComplicial k X) :
    IsKComplicial l X := ⟨h.1, h.2.mono hkl⟩

/-- The minimally stratified `1`-simplex `Δ[1]^♭` is not `0`-complicial. -/
lemma not_isKComplicial_zero_flat_stdSimplex_one : ¬ IsKComplicial 0 (flat.{u}.obj Δ[1]) :=
  fun h ↦ not_isKTrivial_zero_flat_stdSimplex_one h.2

/-- A stratified simplicial set `X` is a *strict `k`-complicial set* (`k : ℕ`) if it is both a
strict complicial set and `k`-trivial. -/
def IsStrictKComplicial (k : ℕ) (X : StratSSet.{u}) : Prop :=
  IsStrictComplicial X ∧ IsKTrivial k X

/-- `X` is strict `k`-complicial iff it is both strict complicial and `k`-trivial. -/
@[grind =] lemma isStrictKComplicial_iff (k : ℕ) (X : StratSSet.{u}) :
    IsStrictKComplicial k X ↔ IsStrictComplicial X ∧ IsKTrivial k X := Iff.rfl

/-- Every strict `k`-complicial set is a strict complicial set. -/
lemma IsStrictKComplicial.isStrictComplicial {k : ℕ} {X : StratSSet.{u}}
    (h : IsStrictKComplicial k X) : IsStrictComplicial X := h.1

/-- Every strict `k`-complicial set is `k`-trivial. -/
lemma IsStrictKComplicial.isKTrivial {k : ℕ} {X : StratSSet.{u}}
    (h : IsStrictKComplicial k X) : IsKTrivial k X := h.2

/-- Every strict `k`-complicial set is a `k`-complicial set. -/
lemma IsStrictKComplicial.isKComplicial {k : ℕ} {X : StratSSet.{u}}
    (h : IsStrictKComplicial k X) : IsKComplicial k X := ⟨h.1.isComplicial, h.2⟩

/-- Monotonicity of strict `k`-compliciality: if `k ≤ l` and `X` is strict `k`-complicial, then
`X` is strict `l`-complicial. -/
lemma IsStrictKComplicial.mono {k l : ℕ} {X : StratSSet.{u}} (hkl : k ≤ l)
    (h : IsStrictKComplicial k X) : IsStrictKComplicial l X := ⟨h.1, h.2.mono hkl⟩

/-- The minimally stratified `1`-simplex `Δ[1]^♭` is not strict `0`-complicial. -/
lemma not_isStrictKComplicial_zero_flat_stdSimplex_one :
    ¬ IsStrictKComplicial 0 (flat.{u}.obj Δ[1]) :=
  fun h ↦ not_isKTrivial_zero_flat_stdSimplex_one h.2

end KComplicialPredicates

section ComplicialLiftingCharacterizations

private lemma eq_yonedaEquiv_δ_of_notMem_degenerate {m : ℕ} {α : (Δ[m + 1] : SSet.{u}) _⦋m⦌}
    (hnd : α ∉ (Δ[m + 1] : SSet.{u}).degenerate m) :
    ∃ j : Fin (m + 2), α = SSet.yonedaEquiv (SSet.stdSimplex.δ j) := by
  have hmono : Mono (SSet.stdSimplex.objEquiv α) :=
    (SSet.stdSimplex.mem_nonDegenerate_iff_mono α).mp
      ((SSet.mem_nonDegenerate_iff_notMem_degenerate _ α).mpr hnd)
  obtain ⟨j, hj⟩ := SimplexCategory.eq_δ_of_mono (SSet.stdSimplex.objEquiv α)
  exact ⟨j, SSet.stdSimplex.objEquiv.injective hj⟩

/-- A stratified simplicial set `X` is a complicial set if and only if the unique morphism
`X ⟶ Δ[0]^♯` (`isTerminalSharpStdSimplexZero.from X`) has the right lifting property against all
elementary complicial anodyne extensions. -/
lemma isComplicial_iff_rlp_sharp_stdSimplex_zero (X : StratSSet.{u}) :
    IsComplicial X ↔ elementaryAnodynes.{u}.rlp (isTerminalSharpStdSimplexZero.from X) := by
  rw [isComplicial_iff]
  refine ⟨fun h ↦ h isTerminalSharpStdSimplexZero, fun h T hT ↦ ?_⟩
  have hiso : Arrow.mk (isTerminalSharpStdSimplexZero.from X) ≅ Arrow.mk (hT.from X) :=
    Arrow.isoMk (Iso.refl X) (IsTerminal.uniqueUpToIso isTerminalSharpStdSimplexZero hT)
      (hT.hom_ext _ _)
  exact (MorphismProperty.arrow_mk_iso_iff elementaryAnodynes.{u}.rlp hiso).mp h

/-- Explicit horn-and-thinness lifting characterization of `IsComplicial X`:
1. Every stratified complicial horn `Λ^i[n + 1] ⟶ X` (`n : ℕ`, `i : Fin (n + 2)`) extends to a
   stratified simplex `Δ^i[n + 1] ⟶ X`;
2. Every complicial thinness domain `Δ^i[n + 2]' ⟶ X` (`n : ℕ`, `i : Fin (n + 3)`) extends to
   `Δ^i[n + 2]'' ⟶ X`. -/
lemma isComplicial_iff_lifts (X : StratSSet.{u}) :
    IsComplicial X ↔
      (∀ (n : ℕ) (i : Fin (n + 2)) (f : complicialHorn.{u} (n + 1) i ⟶ X),
        ∃ g : complicialSimplex.{u} (n + 1) i ⟶ X,
          complicialHornInclusion.{u} (n + 1) i ≫ g = f) ∧
      (∀ (n : ℕ) (i : Fin (n + 3)) (f : complicialThinnessDomain.{u} (n + 2) i ⟶ X),
        ∃ g : complicialThinnessCodomain.{u} (n + 2) i ⟶ X,
          complicialThinnessExtension.{u} (n + 2) i ≫ g = f) := by
  rw [isComplicial_iff_rlp_sharp_stdSimplex_zero]
  refine ⟨fun hrlp ↦ ⟨fun n i f ↦ ?_, fun n i f ↦ ?_⟩, ?_⟩
  · have hlift := hrlp _ (IsElementaryAnodyne.horn n i)
    let sq : CommSq f (complicialHornInclusion.{u} (n + 1) i)
        (isTerminalSharpStdSimplexZero.from X) (isTerminalSharpStdSimplexZero.from _) :=
      ⟨isTerminalSharpStdSimplexZero.hom_ext _ _⟩
    obtain ⟨ls⟩ := (hlift.sq_hasLift sq).exists_lift
    exact ⟨ls.l, ls.fac_left⟩
  · have hlift := hrlp _ (IsElementaryAnodyne.thinness n i)
    let sq : CommSq f (complicialThinnessExtension.{u} (n + 2) i)
        (isTerminalSharpStdSimplexZero.from X) (isTerminalSharpStdSimplexZero.from _) :=
      ⟨isTerminalSharpStdSimplexZero.hom_ext _ _⟩
    obtain ⟨ls⟩ := (hlift.sq_hasLift sq).exists_lift
    exact ⟨ls.l, ls.fac_left⟩
  · rintro ⟨hhorn, hthin⟩ _ _ u hu
    rcases hu with ⟨n, i⟩ | ⟨n, i⟩
    · refine ⟨fun {f _} _ ↦ ?_⟩; obtain ⟨l, hl⟩ := hhorn n i f
      exact ⟨⟨{ l := l, fac_left := hl, fac_right := isTerminalSharpStdSimplexZero.hom_ext _ _ }⟩⟩
    · refine ⟨fun {f _} _ ↦ ?_⟩; obtain ⟨l, hl⟩ := hthin n i f
      exact ⟨⟨{ l := l, fac_left := hl, fac_right := isTerminalSharpStdSimplexZero.hom_ext _ _ }⟩⟩

/-- A stratified map `f : Δ^i[n + 2]' ⟶ X` extends along `complicialThinnessExtension (n + 2) i`
to `Δ^i[n + 2]'' ⟶ X` if and only if `f` sends the `i`-th codimension-one face `d_i(id_{[n + 2]})`
to a marked `(n + 1)`-simplex of `X`. -/
lemma exists_complicialThinnessExtension_lift_iff {X : StratSSet.{u}} (n : ℕ) (i : Fin (n + 3))
    (f : complicialThinnessDomain.{u} (n + 2) i ⟶ X) :
    (∃ g : complicialThinnessCodomain.{u} (n + 2) i ⟶ X,
      complicialThinnessExtension.{u} (n + 2) i ≫ g = f) ↔
      X.IsMarked (f.map.app (op ⦋n + 1⦌)
        (SSet.yonedaEquiv (SSet.stdSimplex.δ (n := n + 1) i))) := by
  let di : (Δ[n + 2] : SSet.{u}) _⦋n + 1⦌ := SSet.yonedaEquiv (SSet.stdSimplex.δ (n := n + 1) i)
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun hmark ↦ ?_⟩
  · have hg_map : g.map = f.map := (Category.id_comp g.map).symm.trans (congrArg Hom.map hg)
    have hm := g.map_marked (isMarked_δ_complicialThinnessCodomain n i i)
    change X.IsMarked (g.map.app (op ⦋n + 1⦌) di) at hm; rwa [hg_map] at hm
  · refine ⟨Hom.mk f.map (fun m α hα ↦ ?_), hom_ext (Category.id_comp f.map)⟩
    rcases (isMarked_complicialThinnessCodomain_iff (n + 2) i α).mp hα with
      ⟨hm, hdeg | hrange | hm_eq⟩
    · exact X.isMarked_of_mem_degenerate (SSet.degenerate_app_apply hdeg f.map)
    · exact f.map_marked
        ((isMarked_complicialThinnessDomain_iff (n + 2) i α).mpr ⟨hm, Or.inr (Or.inl hrange)⟩)
    · obtain rfl : m = n + 1 := Nat.add_right_cancel hm_eq
      let α' : (Δ[n + 2] : SSet.{u}) _⦋n + 1⦌ := α
      by_cases hdeg : α' ∈ (Δ[n + 2] : SSet.{u}).degenerate (n + 1)
      · exact X.isMarked_of_mem_degenerate (SSet.degenerate_app_apply hdeg f.map)
      · obtain ⟨j, hα_eq⟩ := eq_yonedaEquiv_δ_of_notMem_degenerate hdeg
        change X.IsMarked (f.map.app (op ⦋n + 1⦌) α'); rw [hα_eq]
        by_cases hji : j = i
        · subst hji; exact hmark
        · exact f.map_marked ((isMarked_δ_complicialThinnessDomain_iff n i j).mpr hji)

/-- Because `complicialThinnessExtension (n + 2) i` acts as the identity on underlying simplicial
sets, existence of an extension `Δ^i[n + 2]'' ⟶ X` of `f : Δ^i[n + 2]' ⟶ X` is equivalent to
unique existence. -/
lemma existsUnique_complicialThinnessExtension_lift_iff {X : StratSSet.{u}} (n : ℕ)
    (i : Fin (n + 3)) (f : complicialThinnessDomain.{u} (n + 2) i ⟶ X) :
    (∃! g : complicialThinnessCodomain.{u} (n + 2) i ⟶ X,
      complicialThinnessExtension.{u} (n + 2) i ≫ g = f) ↔
    (∃ g : complicialThinnessCodomain.{u} (n + 2) i ⟶ X,
      complicialThinnessExtension.{u} (n + 2) i ≫ g = f) := by
  refine ⟨fun ⟨g, hg, _⟩ ↦ ⟨g, hg⟩, fun ⟨g, hg⟩ ↦ ⟨g, hg, fun g' hg' ↦ hom_ext ?_⟩⟩
  have hm' : g'.map = f.map := (Category.id_comp g'.map).symm.trans (congrArg Hom.map hg')
  have hm : g.map = f.map := (Category.id_comp g.map).symm.trans (congrArg Hom.map hg)
  exact hm'.trans hm.symm

/-- A stratified simplicial set `X` is a strict complicial set if and only if every complicial horn
`Λ^i[n + 1] ⟶ X` (`n : ℕ`, `i : Fin (n + 2)`) and every complicial thinness domain
`Δ^i[n + 2]' ⟶ X` (`n : ℕ`, `i : Fin (n + 3)`) admits a unique extension in `StratSSet`. -/
lemma isStrictComplicial_iff_unique_lifts (X : StratSSet.{u}) :
    IsStrictComplicial X ↔
      (∀ (n : ℕ) (i : Fin (n + 2)) (f : complicialHorn.{u} (n + 1) i ⟶ X),
        ∃! g : complicialSimplex.{u} (n + 1) i ⟶ X,
          complicialHornInclusion.{u} (n + 1) i ≫ g = f) ∧
      (∀ (n : ℕ) (i : Fin (n + 3)) (f : complicialThinnessDomain.{u} (n + 2) i ⟶ X),
        ∃! g : complicialThinnessCodomain.{u} (n + 2) i ⟶ X,
          complicialThinnessExtension.{u} (n + 2) i ≫ g = f) := by
  rw [isStrictComplicial_iff]
  refine ⟨fun hX ↦ ⟨fun n i f ↦ ?_, fun n i f ↦ ?_⟩, ?_⟩
  · have sq : CommSq f (complicialHornInclusion.{u} (n + 1) i)
        (isTerminalSharpStdSimplexZero.from X) (isTerminalSharpStdSimplexZero.from _) :=
      ⟨isTerminalSharpStdSimplexZero.hom_ext _ _⟩
    obtain ⟨u⟩ := hX isTerminalSharpStdSimplexZero _
      ((elementaryAnodynes_iff _).mpr (IsElementaryAnodyne.horn n i)) sq
    exact ⟨u.default.l, u.default.fac_left, fun g hg ↦ congrArg CommSq.LiftStruct.l
      (u.uniq { l := g, fac_left := hg, fac_right := isTerminalSharpStdSimplexZero.hom_ext _ _ })⟩
  · have sq : CommSq f (complicialThinnessExtension.{u} (n + 2) i)
        (isTerminalSharpStdSimplexZero.from X) (isTerminalSharpStdSimplexZero.from _) :=
      ⟨isTerminalSharpStdSimplexZero.hom_ext _ _⟩
    obtain ⟨u⟩ := hX isTerminalSharpStdSimplexZero _
      ((elementaryAnodynes_iff _).mpr (IsElementaryAnodyne.thinness n i)) sq
    exact ⟨u.default.l, u.default.fac_left, fun g hg ↦ congrArg CommSq.LiftStruct.l
      (u.uniq { l := g, fac_left := hg, fac_right := isTerminalSharpStdSimplexZero.hom_ext _ _ })⟩
  · rintro ⟨hhorn, hthin⟩ _ hT _ _ u hu f _ sq
    rw [elementaryAnodynes_iff] at hu
    rcases hu with ⟨n, i⟩ | ⟨n, i⟩
    · obtain ⟨l, hl, huniq⟩ := hhorn n i f
      exact ⟨{ default := { l := l, fac_left := hl, fac_right := hT.hom_ext _ _ }
               uniq := fun s ↦ CommSq.LiftStruct.ext (huniq s.l s.fac_left) }⟩
    · obtain ⟨l, hl, huniq⟩ := hthin n i f
      exact ⟨{ default := { l := l, fac_left := hl, fac_right := hT.hom_ext _ _ }
               uniq := fun s ↦ CommSq.LiftStruct.ext (huniq s.l s.fac_left) }⟩

/-- Weak compliciality is preserved along isomorphisms in `StratSSet`. -/
lemma IsComplicial.of_iso {X Y : StratSSet.{u}} (e : X ≅ Y) (hX : IsComplicial X) :
    IsComplicial Y := by
  intro T hT
  have hiso : Arrow.mk (hT.from X) ≅ Arrow.mk (hT.from Y) :=
    Arrow.isoMk e (Iso.refl T) (hT.hom_ext _ _)
  exact (MorphismProperty.arrow_mk_iso_iff elementaryAnodynes.{u}.rlp hiso).mp (hX hT)

/-- Isomorphic stratified simplicial sets have equivalent weak compliciality. -/
lemma isComplicial_congr {X Y : StratSSet.{u}} (e : X ≅ Y) :
    IsComplicial X ↔ IsComplicial Y :=
  ⟨fun h ↦ IsComplicial.of_iso e h, fun h ↦ IsComplicial.of_iso e.symm h⟩

private lemma existsUnique_comp_of_iso {A B X Y : StratSSet.{u}} (e : X ≅ Y) (u : A ⟶ B)
    (f : A ⟶ Y) (h : ∃! g : B ⟶ X, u ≫ g = f ≫ e.inv) : ∃! g : B ⟶ Y, u ≫ g = f := by
  obtain ⟨g₀, hg₀, huniq⟩ := h
  refine ⟨g₀ ≫ e.hom, ?_, fun g hg ↦ ?_⟩
  · dsimp only; rw [← Category.assoc, hg₀, Category.assoc, e.inv_hom_id, Category.comp_id]
  · dsimp only at hg
    have hg' : g ≫ e.inv = g₀ := huniq (g ≫ e.inv) (by dsimp only; rw [← Category.assoc, hg])
    simpa [Category.assoc, e.inv_hom_id] using congrArg (· ≫ e.hom) hg'

/-- Strict compliciality is preserved along isomorphisms in `StratSSet`. -/
lemma IsStrictComplicial.of_iso {X Y : StratSSet.{u}} (e : X ≅ Y) (hX : IsStrictComplicial X) :
    IsStrictComplicial Y := by
  rcases (isStrictComplicial_iff_unique_lifts X).mp hX with ⟨hhorn, hthin⟩
  exact (isStrictComplicial_iff_unique_lifts Y).mpr
    ⟨fun n i f ↦ existsUnique_comp_of_iso e _ f (hhorn n i (f ≫ e.inv)),
     fun n i f ↦ existsUnique_comp_of_iso e _ f (hthin n i (f ≫ e.inv))⟩

/-- Isomorphic stratified simplicial sets have equivalent strict compliciality. -/
lemma isStrictComplicial_congr {X Y : StratSSet.{u}} (e : X ≅ Y) :
    IsStrictComplicial X ↔ IsStrictComplicial Y :=
  ⟨fun h ↦ IsStrictComplicial.of_iso e h, fun h ↦ IsStrictComplicial.of_iso e.symm h⟩

/-- `k`-compliciality is preserved along isomorphisms in `StratSSet`. -/
lemma IsKComplicial.of_iso {k : ℕ} {X Y : StratSSet.{u}} (e : X ≅ Y) (hX : IsKComplicial k X) :
    IsKComplicial k Y := ⟨IsComplicial.of_iso e hX.1, hX.2.of_iso e⟩

/-- Isomorphic stratified simplicial sets have equivalent `k`-compliciality. -/
lemma isKComplicial_congr {k : ℕ} {X Y : StratSSet.{u}} (e : X ≅ Y) :
    IsKComplicial k X ↔ IsKComplicial k Y := ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Strict `k`-compliciality is preserved along isomorphisms in `StratSSet`. -/
lemma IsStrictKComplicial.of_iso {k : ℕ} {X Y : StratSSet.{u}} (e : X ≅ Y)
    (hX : IsStrictKComplicial k X) : IsStrictKComplicial k Y :=
  ⟨IsStrictComplicial.of_iso e hX.1, hX.2.of_iso e⟩

/-- Isomorphic stratified simplicial sets have equivalent strict `k`-compliciality. -/
lemma isStrictKComplicial_congr {k : ℕ} {X Y : StratSSet.{u}} (e : X ≅ Y) :
    IsStrictKComplicial k X ↔ IsStrictKComplicial k Y :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

end ComplicialLiftingCharacterizations

section ComplicialExamplesAndWitnesses

private lemma existsUnique_horn_lift_const (A : Type u) (n : ℕ) (i : Fin (n + 2))
    (f : (Λ[n + 1, i] : SSet.{u}) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj A) :
    ∃! g : (Δ[n + 1] : SSet.{u}) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj A,
      Λ[n + 1, i].ι ≫ g = f := by
  let D : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj A
  let j₀ : Fin (n + 2) := if i = 0 then 1 else 0
  have hj₀ : j₀ ≠ i := by by_cases h : i = 0 <;> simp [j₀, h, Ne.symm]
  let a : A := f.app (op ⦋n⦌) (SSet.horn.face i j₀ hj₀)
  refine ⟨SSet.yonedaEquiv.symm a, SSet.horn.hom_ext _ _ fun j hj ↦ ?_, fun g hg ↦ ?_⟩
  · change a = f.app (op ⦋n⦌) (SSet.horn.face i j hj)
    cases n with
    | zero =>
      obtain rfl : j = j₀ := by grind [Fin.ext_iff]
      rfl
    | succ r =>
      let v₀ : Fin (r + 3) := ⟨0, by lia⟩
      let v₁ : Fin (r + 3) := ⟨1, by lia⟩
      let v₂ : Fin (r + 3) := ⟨2, by lia⟩
      have hv_ex : ∃ v : Fin (r + 3), v ≠ j ∧ v ≠ j₀ := by
        by_cases h0 : v₀ ≠ j ∧ v₀ ≠ j₀
        · exact ⟨v₀, h0⟩
        · by_cases h1 : v₁ ≠ j ∧ v₁ ≠ j₀
          · exact ⟨v₁, h1⟩
          · refine ⟨v₂, ?_⟩; simp only [v₀, v₁, v₂] at h0 h1 ⊢; lia
      obtain ⟨v, hvj, hvj₀⟩ := hv_ex
      obtain ⟨u₁, hu₁⟩ : v ∈ Set.range (Fin.succAbove j) := (Fin.range_succAbove j).symm ▸ hvj
      obtain ⟨u₂, hu₂⟩ : v ∈ Set.range (Fin.succAbove j₀) := (Fin.range_succAbove j₀).symm ▸ hvj₀
      let c₁ : ⦋0⦌ ⟶ ⦋r + 1⦌ := SimplexCategory.const ⦋0⦌ ⦋r + 1⦌ u₁
      let c₂ : ⦋0⦌ ⟶ ⦋r + 1⦌ := SimplexCategory.const ⦋0⦌ ⦋r + 1⦌ u₂
      have hc_eq : c₁ ≫ SimplexCategory.δ j = c₂ ≫ SimplexCategory.δ j₀ := by
        ext; exact congrArg Fin.val (hu₁.trans hu₂.symm)
      have hmor : SSet.stdSimplex.map c₁ ≫ SSet.horn.ι i j hj =
          SSet.stdSimplex.map c₂ ≫ SSet.horn.ι i j₀ hj₀ := by
        apply (cancel_mono Λ[r + 2, i].ι).mp
        rw [Category.assoc, Category.assoc, SSet.horn.ι_ι, SSet.horn.ι_ι]
        change SSet.stdSimplex.map c₁ ≫ SSet.stdSimplex.map (SimplexCategory.δ j) =
          SSet.stdSimplex.map c₂ ≫ SSet.stdSimplex.map (SimplexCategory.δ j₀)
        rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp, hc_eq]
      have hf_eq : ∀ {m : ⦋0⦌ ⟶ ⦋r + 1⦌} (g : (Δ[r + 1] : SSet.{u}) ⟶ D),
          SSet.yonedaEquiv (SSet.stdSimplex.map m ≫ g) = SSet.yonedaEquiv g := fun g ↦ by
        conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply g]
        rw [SSet.yonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply]; rfl
      have h1 := congrArg (fun k ↦ SSet.yonedaEquiv (k ≫ f)) hmor
      rw [Category.assoc, Category.assoc, hf_eq, hf_eq, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_comp, SSet.horn.yonedaEquiv_ι, SSet.horn.yonedaEquiv_ι] at h1
      exact h1.symm
  · apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]
    have h1 : SSet.stdSimplex.δ j₀ ≫ g = SSet.horn.ι i j₀ hj₀ ≫ f := by
      rw [← hg, ← Category.assoc, SSet.horn.ι_ι]
    have h2 := congrArg SSet.yonedaEquiv h1
    rwa [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp, SSet.horn.yonedaEquiv_ι] at h2

/-- For every type `A : Type u`, the maximally stratified constant (discrete) simplicial set
`sharp.obj ((Functor.const SimplexCategoryᵒᵖ).obj A)` is a strict complicial set. -/
theorem isStrictComplicial_sharp_const (A : Type u) :
    IsStrictComplicial (sharp.{u}.obj ((Functor.const SimplexCategoryᵒᵖ).obj A)) := by
  let D : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj A
  rw [isStrictComplicial_iff_unique_lifts]
  refine ⟨fun n i f ↦ ?_, fun n i f ↦ ?_⟩
  · obtain ⟨g₀, hg₀, huniq⟩ := existsUnique_horn_lift_const A n i f.map
    exact ⟨(sharpHomEquiv _ D) g₀, hom_ext hg₀,
      fun g hg ↦ hom_ext (huniq g.map (congrArg Hom.map hg))⟩
  · exact (existsUnique_complicialThinnessExtension_lift_iff n i f).mpr
      ⟨(sharpHomEquiv _ D) f.map, hom_ext (Category.id_comp f.map)⟩

/-- For every type `A : Type u`, `sharp.obj ((Functor.const SimplexCategoryᵒᵖ).obj A)` is a
complicial set. -/
theorem isComplicial_sharp_const (A : Type u) :
    IsComplicial (sharp.{u}.obj ((Functor.const SimplexCategoryᵒᵖ).obj A)) :=
  (isStrictComplicial_sharp_const A).isComplicial

/-- For every `k : ℕ` and `A : Type u`, `sharp.obj ((Functor.const SimplexCategoryᵒᵖ).obj A)` is a
strict `k`-complicial set. -/
theorem isStrictKComplicial_sharp_const (k : ℕ) (A : Type u) :
    IsStrictKComplicial k (sharp.{u}.obj ((Functor.const SimplexCategoryᵒᵖ).obj A)) :=
  ⟨isStrictComplicial_sharp_const A, isKTrivial_sharp k _⟩

/-- For every `k : ℕ` and `A : Type u`, `sharp.obj ((Functor.const SimplexCategoryᵒᵖ).obj A)` is a
`k`-complicial set. -/
theorem isKComplicial_sharp_const (k : ℕ) (A : Type u) :
    IsKComplicial k (sharp.{u}.obj ((Functor.const SimplexCategoryᵒᵖ).obj A)) :=
  (isStrictKComplicial_sharp_const k A).isKComplicial

/-- The two-point maximally stratified discrete simplicial set
`sharp.obj ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool))`, providing a `[Nontrivial]`
universe-polymorphic positive witness for weak, strict, and `k`-complicial sets. -/
@[expose] def twoPointSharp : StratSSet.{u} :=
  sharp.{u}.obj ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool))

/-- Definitional unfolding of `twoPointSharp`. -/
lemma twoPointSharp_def :
    twoPointSharp.{u} = sharp.{u}.obj ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)) :=
  rfl

/-- The underlying simplicial set of `twoPointSharp` is the constant two-point simplicial set. -/
@[simp, grind =] lemma twoPointSharp_obj :
    twoPointSharp.{u}.obj = (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool) := rfl

/-- The stratification of `twoPointSharp` is the maximal stratification `⊤`. -/
@[simp, grind =] lemma twoPointSharp_strat : twoPointSharp.{u}.strat = ⊤ := rfl

/-- `twoPointSharp` has two distinct `0`-simplices (`ULift.up false ≠ ULift.up true`). -/
scoped instance instNontrivialTwoPointSharpObjZero : Nontrivial (twoPointSharp.{u}.obj _⦋0⦌) :=
  ⟨⟨ULift.up false, ULift.up true, fun h ↦ Bool.false_ne_true (ULift.up.inj h)⟩⟩

/-- `twoPointSharp` is a strict complicial set. -/
lemma isStrictComplicial_twoPointSharp : IsStrictComplicial twoPointSharp.{u} :=
  isStrictComplicial_sharp_const (ULift.{u} Bool)

/-- `twoPointSharp` is a complicial set. -/
lemma isComplicial_twoPointSharp : IsComplicial twoPointSharp.{u} :=
  isComplicial_sharp_const (ULift.{u} Bool)

/-- `twoPointSharp` is a strict `k`-complicial set for every `k : ℕ`. -/
theorem isStrictKComplicial_twoPointSharp (k : ℕ) : IsStrictKComplicial k twoPointSharp.{u} :=
  isStrictKComplicial_sharp_const k (ULift.{u} Bool)

/-- `twoPointSharp` is a `k`-complicial set for every `k : ℕ`. -/
lemma isKComplicial_twoPointSharp (k : ℕ) : IsKComplicial k twoPointSharp.{u} :=
  isKComplicial_sharp_const k (ULift.{u} Bool)

/-- The terminal stratified simplicial set `Δ[0]^♯` is a strict complicial set. -/
lemma isStrictComplicial_sharp_stdSimplex_zero : IsStrictComplicial (sharp.{u}.obj Δ[0]) :=
  (isStrictComplicial_iff_unique_lifts _).mpr
    ⟨fun _ _ _ ↦ ⟨isTerminalSharpStdSimplexZero.from _,
      isTerminalSharpStdSimplexZero.hom_ext _ _,
      fun _ _ ↦ isTerminalSharpStdSimplexZero.hom_ext _ _⟩,
     fun _ _ _ ↦ ⟨isTerminalSharpStdSimplexZero.from _,
      isTerminalSharpStdSimplexZero.hom_ext _ _,
      fun _ _ ↦ isTerminalSharpStdSimplexZero.hom_ext _ _⟩⟩

/-- The terminal stratified simplicial set `Δ[0]^♯` is a complicial set. -/
lemma isComplicial_sharp_stdSimplex_zero : IsComplicial (sharp.{u}.obj Δ[0]) :=
  isStrictComplicial_sharp_stdSimplex_zero.isComplicial

/-- The terminal stratified simplicial set `Δ[0]^♯` is `k`-complicial for every `k : ℕ`. -/
lemma isKComplicial_sharp_stdSimplex_zero (k : ℕ) : IsKComplicial k (sharp.{u}.obj Δ[0]) :=
  ⟨isComplicial_sharp_stdSimplex_zero, isKTrivial_sharp k Δ[0]⟩

/-- The terminal stratified simplicial set `Δ[0]^♯` is strict `k`-complicial for every `k : ℕ`. -/
lemma isStrictKComplicial_sharp_stdSimplex_zero (k : ℕ) :
    IsStrictKComplicial k (sharp.{u}.obj Δ[0]) :=
  ⟨isStrictComplicial_sharp_stdSimplex_zero, isKTrivial_sharp k Δ[0]⟩

/-- For `n ≥ 1`, the `0`-simplices of `complicialThinnessDomain (n + 1) i` form a nontrivial type
with distinct vertices `0` and `1`. -/
scoped instance instNontrivialComplicialThinnessDomainObjZero (n : ℕ) (i : Fin (n + 2)) :
    Nontrivial ((complicialThinnessDomain.{u} (n + 1) i).obj _⦋0⦌) :=
  ⟨SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 1, fun h ↦
    Nat.zero_ne_one (congrArg Fin.val (congrArg SSet.stdSimplex.obj₀Equiv h))⟩

/-- `complicialThinnessDomain 2 1` (`Δ^1[2]'`, whose `1`-st edge `[0, 2]` is unmarked) is not a
complicial set. -/
lemma not_isComplicial_complicialThinnessDomain_two_one :
    ¬ IsComplicial (complicialThinnessDomain.{u} 2 1) := by
  rw [isComplicial_iff_lifts]
  rintro ⟨_, hthin⟩
  have hmark := (exists_complicialThinnessExtension_lift_iff 0 1
    (𝟙 (complicialThinnessDomain.{u} 2 1))).mp (hthin 0 1 (𝟙 (complicialThinnessDomain.{u} 2 1)))
  exact ((isMarked_δ_complicialThinnessDomain_iff 0 1 1).mp hmark) rfl

/-- `complicialThinnessDomain 2 1` (`Δ^1[2]'`) is not a strict complicial set. -/
lemma not_isStrictComplicial_complicialThinnessDomain_two_one :
    ¬ IsStrictComplicial (complicialThinnessDomain.{u} 2 1) :=
  fun h ↦ not_isComplicial_complicialThinnessDomain_two_one h.isComplicial

/-- For every `k : ℕ`, `complicialThinnessDomain 2 1` (`Δ^1[2]'`) is not `k`-complicial. -/
lemma not_isKComplicial_complicialThinnessDomain_two_one (k : ℕ) :
    ¬ IsKComplicial k (complicialThinnessDomain.{u} 2 1) :=
  fun h ↦ not_isComplicial_complicialThinnessDomain_two_one h.isComplicial

/-- For every `k : ℕ`, `complicialThinnessDomain 2 1` (`Δ^1[2]'`) is not strict `k`-complicial. -/
lemma not_isStrictKComplicial_complicialThinnessDomain_two_one (k : ℕ) :
    ¬ IsStrictKComplicial k (complicialThinnessDomain.{u} 2 1) :=
  fun h ↦ not_isStrictComplicial_complicialThinnessDomain_two_one h.isStrictComplicial

end ComplicialExamplesAndWitnesses

section CoreFunctorPreservesComplicial

private lemma complicialHornLift_in_coreSubcomplex {n k : ℕ} {i : Fin (k + 2)} {X : StratSSet.{u}}
    (hthin : ∀ (r : ℕ) (j : Fin (r + 3)) (f : complicialThinnessDomain.{u} (r + 2) j ⟶ X),
      ∃ g : complicialThinnessCodomain.{u} (r + 2) j ⟶ X,
        complicialThinnessExtension.{u} (r + 2) j ≫ g = f)
    (f : complicialHorn.{u} (k + 1) i ⟶ (coreFunctor n).obj X)
    (g : complicialSimplex.{u} (k + 1) i ⟶ X)
    (hg : complicialHornInclusion.{u} (k + 1) i ≫ g = f ≫ (coreCounit n).app X) :
    SSet.Subcomplex.range g.map ≤ coreSubcomplex n X := by
  -- Step 1: reduce to marking an arbitrary `m > k` face `z` of `g` via naturality.
  rintro ⟨d⟩ _ ⟨y, rfl⟩ m hm α
  have hy_nat := ConcreteCategory.congr_hom (g.map.naturality α.op) y
  simp only [ConcreteCategory.comp_apply] at hy_nat
  change X.IsMarked (X.obj.map α.op (g.map.app (op d) y))
  rw [← hy_nat]
  let z : (Δ[k + 1] : SSet.{u}) _⦋m⦌ := (Δ[k + 1] : SSet.{u}).map α.op y
  change X.IsMarked (g.map.app (op ⦋m⦌) z)
  -- Step 2: degenerate simplices and simplices in the horn `Λ[k + 1, i]` are already marked.
  by_cases hdeg : z ∈ (Δ[k + 1] : SSet.{u}).degenerate m
  · exact X.isMarked_of_mem_degenerate (SSet.degenerate_app_apply hdeg g.map)
  · by_cases hhorn_mem : z ∈ (Λ[k + 1, i] : (Δ[k + 1] : SSet.{u}).Subcomplex).obj (op ⦋m⦌)
    · have hg_comp : Λ[k + 1, i].ι ≫ g.map = f.map ≫ (coreSubcomplex n X).ι := congrArg Hom.map hg
      change X.IsMarked ((Λ[k + 1, i].ι ≫ g.map).app (op ⦋m⦌) ⟨z, hhorn_mem⟩)
      rw [hg_comp]
      let fz : (coreSubcomplex n X).toSSet _⦋m⦌ := f.map.app (op ⦋m⦌) ⟨z, hhorn_mem⟩
      have hprop := fz.2 m hm (𝟙 ⦋m⦌)
      rw [op_id, CategoryTheory.Functor.map_id, types_id_apply] at hprop
      exact hprop
    · -- Step 3: remaining nondegenerate simplices either cover `[k + 1]` (hence marked in
      -- `complicialSimplex`) or equal the `i`-th face, which is marked via thinness extension.
      rw [SSet.mem_horn_iff_notMem_range] at hhorn_mem; push Not at hhorn_mem
      by_cases hi_mem : i ∈ Set.range z
      · refine g.map_marked ((isMarked_complicialSimplex_iff _ _ _).mpr ⟨by lia, Or.inr ?_⟩)
        intro i' _; by_cases hji : i' = i <;> [exact hji ▸ hi_mem; exact hhorn_mem i' hji]
      · have hinj : Function.Injective (SSet.stdSimplex.asOrderHom z) :=
          SimplexCategory.mono_iff_injective.mp ((SSet.stdSimplex.mem_nonDegenerate_iff_mono z).mp
            ((SSet.mem_nonDegenerate_iff_notMem_degenerate _ z).mpr hdeg))
        have hc1 := Fintype.card_le_of_injective
          (fun l : Fin (m + 1) ↦ (⟨z l, fun hl ↦ hi_mem ⟨l, hl⟩⟩ : {x : Fin (k + 2) // x ≠ i}))
          (fun _ _ hab ↦ hinj (congrArg Subtype.val hab))
        have hc2 := Fintype.card_le_of_surjective
          (fun l : Fin (m + 1) ↦ (⟨z l, fun hl ↦ hi_mem ⟨l, hl⟩⟩ : {x : Fin (k + 2) // x ≠ i}))
          fun ⟨x, hx⟩ ↦ by obtain ⟨l, hl⟩ := hhorn_mem x hx; exact ⟨l, Subtype.ext hl⟩
        simp only [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_unique] at hc1 hc2
        obtain rfl : m = k := by lia
        obtain ⟨k₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by lia : m ≠ 0)
        obtain ⟨j, hz_eq⟩ := eq_yonedaEquiv_δ_of_notMem_degenerate hdeg
        have hji : j = i := by
          by_contra hne; obtain ⟨l, hl⟩ := hhorn_mem j hne
          rw [hz_eq] at hl; exact Fin.succAbove_ne j l hl
        subst hji
        let gm : (Δ[k₀ + 2] : SSet.{u}) ⟶ X.obj := g.map
        let g_dom : complicialThinnessDomain.{u} (k₀ + 2) j ⟶ X :=
          Hom.mk gm fun r β hβ ↦ by
            rcases (isMarked_complicialThinnessDomain_iff _ _ _).mp hβ with
              ⟨hr, hβdeg | hβrange | ⟨hrk, hβi⟩⟩
            · exact X.isMarked_of_mem_degenerate (SSet.degenerate_app_apply hβdeg gm)
            · exact g.map_marked ((isMarked_complicialSimplex_iff _ _ _).mpr ⟨hr, Or.inr hβrange⟩)
            · obtain rfl : r = k₀ + 1 := Nat.add_right_cancel hrk
              let β' : (Δ[k₀ + 2] : SSet.{u}) _⦋k₀ + 1⦌ := β
              by_cases hβnd : β' ∈ (Δ[k₀ + 2] : SSet.{u}).degenerate (k₀ + 1)
              · exact X.isMarked_of_mem_degenerate (SSet.degenerate_app_apply hβnd gm)
              · obtain ⟨j', hβ_eq⟩ := eq_yonedaEquiv_δ_of_notMem_degenerate hβnd
                have hj'j : j' ≠ j := by
                  intro heq; subst heq; change j' ∈ Set.range β' at hβi; rw [hβ_eq] at hβi
                  obtain ⟨l, hl⟩ := hβi; exact Fin.succAbove_ne j' l hl
                have hβ_horn : β' ∈ (Λ[k₀ + 2, j] : (Δ[k₀ + 2] : SSet.{u}).Subcomplex).obj
                    (op ⦋k₀ + 1⦌) := by
                  rw [SSet.mem_horn_iff_notMem_range]
                  refine ⟨j', hj'j, ?_⟩; rw [hβ_eq]; rintro ⟨l, hl⟩; exact Fin.succAbove_ne j' l hl
                have hg_comp : Λ[k₀ + 2, j].ι ≫ gm = f.map ≫ (coreSubcomplex n X).ι :=
                  congrArg Hom.map hg
                change X.IsMarked ((Λ[k₀ + 2, j].ι ≫ gm).app (op ⦋k₀ + 1⦌) ⟨β', hβ_horn⟩)
                rw [hg_comp]
                let fβ : (coreSubcomplex n X).toSSet _⦋k₀ + 1⦌ :=
                  f.map.app (op ⦋k₀ + 1⦌) ⟨β', hβ_horn⟩
                have hprop := fβ.2 (k₀ + 1) hm (𝟙 ⦋k₀ + 1⦌)
                rw [op_id, CategoryTheory.Functor.map_id, types_id_apply] at hprop; exact hprop
        rw [hz_eq]
        exact (exists_complicialThinnessExtension_lift_iff k₀ j g_dom).mp (hthin k₀ j g_dom)

/-- For every `n : ℕ`, the `n`-core `(coreFunctor n).obj X` of a complicial set `X` is a
complicial set. -/
theorem IsComplicial.coreFunctor_obj (n : ℕ) {X : StratSSet.{u}} (hX : IsComplicial X) :
    IsComplicial ((coreFunctor.{u} n).obj X) := by
  rcases (isComplicial_iff_lifts X).mp hX with ⟨hhorn, hthin⟩
  rw [isComplicial_iff_lifts]
  refine ⟨fun k i f ↦ ?_, fun k i f ↦ ?_⟩
  · obtain ⟨g, hg⟩ := hhorn k i (f ≫ (coreCounit n).app X)
    have hg_sub := complicialHornLift_in_coreSubcomplex hthin f g hg
    refine ⟨Hom.mk (X := complicialSimplex.{u} (k + 1) i) (Y := (coreFunctor n).obj X)
      (SSet.Subcomplex.lift g.map hg_sub) (fun _ _ hx ↦ g.map_marked hx), hom_ext ?_⟩
    exact (cancel_mono (coreSubcomplex n X).ι).mp (congrArg Hom.map hg)
  · have hmark := (exists_complicialThinnessExtension_lift_iff k i
      (f ≫ (coreCounit n).app X)).mp (hthin k i (f ≫ (coreCounit n).app X))
    exact (exists_complicialThinnessExtension_lift_iff k i f).mpr
      ((isMarked_coreFunctor_obj_iff n X _).mpr hmark)

/-- For every `n : ℕ`, the `n`-core `(coreFunctor n).obj X` of a complicial set `X` is an
`n`-complicial set. -/
theorem IsComplicial.isKComplicial_coreFunctor (n : ℕ) {X : StratSSet.{u}}
    (hX : IsComplicial X) : IsKComplicial n ((coreFunctor.{u} n).obj X) :=
  ⟨IsComplicial.coreFunctor_obj n hX, isKTrivial_coreFunctor_obj n X⟩

/-- For every `n : ℕ`, the `n`-core `(coreFunctor n).obj X` of a strict complicial set `X` is a
strict complicial set. -/
theorem IsStrictComplicial.coreFunctor_obj (n : ℕ) {X : StratSSet.{u}}
    (hX : IsStrictComplicial X) : IsStrictComplicial ((coreFunctor.{u} n).obj X) := by
  rcases (isComplicial_iff_lifts ((coreFunctor n).obj X)).mp
    (IsComplicial.coreFunctor_obj n hX.isComplicial) with ⟨hhorn, hthin⟩
  rcases (isStrictComplicial_iff_unique_lifts X).mp hX with ⟨hhorn_u, _⟩
  rw [isStrictComplicial_iff_unique_lifts]
  refine ⟨fun k i f ↦ ?_,
    fun k i f ↦ (existsUnique_complicialThinnessExtension_lift_iff k i f).mpr (hthin k i f)⟩
  obtain ⟨g, hg⟩ := hhorn k i f
  refine ⟨g, hg, fun g' (hg' : complicialHornInclusion (k + 1) i ≫ g' = f) ↦ ?_⟩
  have heq : g' ≫ (coreCounit n).app X = g ≫ (coreCounit n).app X :=
    (hhorn_u k i (f ≫ (coreCounit n).app X)).unique
      (by rw [← Category.assoc, hg']) (by rw [← Category.assoc, hg])
  exact hom_ext <| (cancel_mono (coreSubcomplex n X).ι).mp (congrArg Hom.map heq)

/-- For every `n : ℕ`, the `n`-core `(coreFunctor n).obj X` of a strict complicial set `X` is a
strict `n`-complicial set. -/
theorem IsStrictComplicial.isStrictKComplicial_coreFunctor (n : ℕ) {X : StratSSet.{u}}
    (hX : IsStrictComplicial X) : IsStrictKComplicial n ((coreFunctor.{u} n).obj X) :=
  ⟨IsStrictComplicial.coreFunctor_obj n hX, isKTrivial_coreFunctor_obj n X⟩

end CoreFunctorPreservesComplicial

section KanComplexAndQuasicategoryBridges

/-- A maximally stratified simplicial set `K^♯` (`sharp.obj K`) is a complicial set if and only if
`K` is a Kan complex (`SSet.KanComplex K`). -/
theorem isComplicial_sharp_iff_kanComplex (K : SSet.{u}) :
    IsComplicial (sharp.{u}.obj K) ↔ SSet.KanComplex K := by
  rw [isComplicial_iff_lifts]
  refine ⟨?_, fun _ ↦ ⟨fun n i f ↦ ?_, fun _ _ f ↦ ?_⟩⟩
  · rintro ⟨hhorn, _⟩; rw [SSet.KanComplex.iff]; intro n i f hf
    let σ₀ : (Λ[n + 1, i] : SSet.{u}) ⟶ K := hf.desc
    obtain ⟨g, hg⟩ := hhorn n i ((sharpHomEquiv (complicialHorn.{u} (n + 1) i) K) σ₀)
    let gm : (Δ[n + 1] : SSet.{u}) ⟶ K := g.map
    refine ⟨gm, fun j hj ↦ ?_⟩
    have hcomp : Λ[n + 1, i].ι ≫ gm = σ₀ := congrArg Hom.map hg
    rw [← SSet.horn.ι_ι i j hj, Category.assoc, hcomp]; exact hf.ι_desc j hj
  · obtain ⟨σ, hσ⟩ := SSet.KanComplex.hornFilling (S := K) f.map
    exact ⟨(sharpHomEquiv _ K) σ, hom_ext hσ.symm⟩
  · exact ⟨(sharpHomEquiv _ K) f.map, hom_ext (Category.id_comp f.map)⟩

/-- A maximally stratified simplicial set `K^♯` is `0`-complicial if and only if `K` is a Kan
complex. -/
theorem isZeroComplicial_sharp_iff_kanComplex (K : SSet.{u}) :
    IsKComplicial 0 (sharp.{u}.obj K) ↔ SSet.KanComplex K := by
  rw [isKComplicial_iff, isComplicial_sharp_iff_kanComplex]
  exact and_iff_left (isKTrivial_sharp 0 K)

/-- A stratified simplicial set `X` is `0`-complicial (`IsKComplicial 0 X`) if and only if its
underlying simplicial set `X.obj` is a Kan complex and `X` is `0`-trivial. -/
theorem isZeroComplicial_iff_kanComplex_and_isZeroTrivial (X : StratSSet.{u}) :
    IsKComplicial 0 X ↔ SSet.KanComplex X.obj ∧ IsKTrivial 0 X := by
  rw [isKComplicial_iff]
  refine ⟨fun ⟨hc, h0⟩ ↦ ?_, fun ⟨hK, h0⟩ ↦ ?_⟩
  · rw [(isZeroTrivial_iff_eq_sharp X).mp h0] at hc
    exact ⟨(isComplicial_sharp_iff_kanComplex X.obj).mp hc, h0⟩
  · refine ⟨?_, h0⟩; rw [(isZeroTrivial_iff_eq_sharp X).mp h0]
    exact (isComplicial_sharp_iff_kanComplex X.obj).mpr hK

/-- For any complicial set `X`, its maximal thin core `thinCore.obj X` (`U_♯(X)`) is a Kan
complex. -/
theorem kanComplex_thinCore_of_isComplicial {X : StratSSet.{u}} (hX : IsComplicial X) :
    SSet.KanComplex (thinCore.{u}.obj X) := by
  have h0 : IsComplicial ((coreFunctor.{u} 0).obj X) := IsComplicial.coreFunctor_obj 0 hX
  rw [coreFunctor_zero_obj] at h0
  exact (isComplicial_sharp_iff_kanComplex (thinCore.{u}.obj X)).mp h0

/-- For any `1`-complicial set `X`, its underlying simplicial set `X.obj` is a quasicategory
(`SSet.Quasicategory X.obj`), since every inner horn `Λ[n + 2, i] ⟶ X.obj` (`0 < i < n + 2`)
preserves the complicial marking on `Λ^i[n + 2]` when `X` is `1`-trivial. -/
theorem quasicategory_of_isOneComplicial {X : StratSSet.{u}} (hX : IsKComplicial 1 X) :
    SSet.Quasicategory X.obj where
  hornFilling' n i σ₀ h0 hn := by
    rcases (isComplicial_iff_lifts X).mp hX.isComplicial with ⟨hhorn, _⟩
    let σ' : complicialHorn.{u} (n + 2) i ⟶ X :=
      Hom.mk σ₀ fun m α hα ↦ by
        by_cases hm : 2 ≤ m
        · exact hX.isKTrivial (by lia) _
        · obtain rfl : m = 1 := by
            have hpos := (complicialHorn.{u} (n + 2) i).strat.pos_of_mem hα; lia
          rcases (isMarked_complicialHorn_iff _ _ _).mp hα with ⟨_, hdeg | hrange⟩
          · exact X.isMarked_of_mem_degenerate (SSet.degenerate_app_apply hdeg σ₀)
          · exfalso
            have hi_lt : i.val < n + 2 := hn
            let a : Fin (n + 3) := ⟨i.val - 1, by lia⟩
            let b : Fin (n + 3) := i
            let c : Fin (n + 3) := ⟨i.val + 1, by lia⟩
            obtain ⟨ka, hka⟩ := hrange a ⟨by lia, by lia⟩
            obtain ⟨kb, hkb⟩ := hrange b (inHornNeighborhood_self i)
            obtain ⟨kc, hkc⟩ := hrange c ⟨by lia, by lia⟩
            have hab : a ≠ b := fun h ↦ by have hv := congrArg Fin.val h; dsimp [a, b] at hv; lia
            have hbc : b ≠ c := fun h ↦ by have hv := congrArg Fin.val h; dsimp [b, c] at hv; lia
            have hac : a ≠ c := fun h ↦ by have hv := congrArg Fin.val h; dsimp [a, c] at hv; lia
            fin_cases ka <;> fin_cases kb <;> fin_cases kc
            all_goals
              first
              | exact hab (hka.symm.trans hkb)
              | exact hbc (hkb.symm.trans hkc)
              | exact hac (hka.symm.trans hkc)
    obtain ⟨g, hg⟩ := hhorn (n + 1) i σ'
    exact ⟨g.map, (congrArg Hom.map hg).symm⟩

end KanComplexAndQuasicategoryBridges

section ComplicialFullSubcategories

/-- Full subcategory property of complicial sets inside `StratSSet`. -/
@[expose] def complicialObjectProperty : ObjectProperty StratSSet.{u} := IsComplicial

/-- Definitional unfolding of `complicialObjectProperty`. -/
lemma complicialObjectProperty_def : complicialObjectProperty.{u} = IsComplicial := rfl

/-- Membership in `complicialObjectProperty` is equivalent to `IsComplicial`. -/
@[simp, grind =] lemma complicialObjectProperty_iff (X : StratSSet.{u}) :
    complicialObjectProperty X ↔ IsComplicial X := Iff.rfl

/-- Full subcategory `ComplicialSet` of complicial sets in `StratSSet`. -/
abbrev ComplicialSet : Type (u + 1) := complicialObjectProperty.{u}.FullSubcategory

/-- Full subcategory property of strict complicial sets inside `StratSSet`. -/
@[expose] def strictComplicialObjectProperty : ObjectProperty StratSSet.{u} := IsStrictComplicial

/-- Definitional unfolding of `strictComplicialObjectProperty`. -/
lemma strictComplicialObjectProperty_def :
    strictComplicialObjectProperty.{u} = IsStrictComplicial := rfl

/-- Membership in `strictComplicialObjectProperty` is equivalent to `IsStrictComplicial`. -/
@[simp, grind =] lemma strictComplicialObjectProperty_iff (X : StratSSet.{u}) :
    strictComplicialObjectProperty X ↔ IsStrictComplicial X := Iff.rfl

/-- Full subcategory `StrictComplicialSet` of strict complicial sets in `StratSSet`. -/
abbrev StrictComplicialSet : Type (u + 1) := strictComplicialObjectProperty.{u}.FullSubcategory

/-- Inclusion functor `StrictComplicialSet ⥤ ComplicialSet` forgetting uniqueness of lifts. -/
@[expose, simps!] def strictComplicialToComplicial : StrictComplicialSet.{u} ⥤ ComplicialSet.{u} :=
  ObjectProperty.ιOfLE (fun _ h ↦ h.isComplicial)

/-- Definitional unfolding of `strictComplicialToComplicial`. -/
lemma strictComplicialToComplicial_def :
    strictComplicialToComplicial.{u} = ObjectProperty.ιOfLE (fun _ h ↦ h.isComplicial) := rfl

/-- The forgetful inclusion `strictComplicialToComplicial` is full. -/
instance full_strictComplicialToComplicial : strictComplicialToComplicial.{u}.Full :=
  ObjectProperty.full_ιOfLE _

/-- The forgetful inclusion `strictComplicialToComplicial` is faithful. -/
instance faithful_strictComplicialToComplicial : strictComplicialToComplicial.{u}.Faithful :=
  ObjectProperty.faithful_ιOfLE _

/-- Full subcategory property of `k`-complicial sets inside `StratSSet`. -/
@[expose] def kComplicialObjectProperty (k : ℕ) : ObjectProperty StratSSet.{u} := IsKComplicial k

/-- Definitional unfolding of `kComplicialObjectProperty k`. -/
lemma kComplicialObjectProperty_def (k : ℕ) :
    kComplicialObjectProperty.{u} k = IsKComplicial k := rfl

/-- Membership in `kComplicialObjectProperty k` is equivalent to `IsKComplicial k`. -/
@[simp, grind =] lemma kComplicialObjectProperty_iff (k : ℕ) (X : StratSSet.{u}) :
    kComplicialObjectProperty k X ↔ IsKComplicial k X := Iff.rfl

/-- Full subcategory `KComplicialSet k` of `k`-complicial sets in `StratSSet`. -/
abbrev KComplicialSet (k : ℕ) : Type (u + 1) := (kComplicialObjectProperty.{u} k).FullSubcategory

/-- Inclusion functor `KComplicialSet k ⥤ ComplicialSet` forgetting `k`-triviality. -/
@[expose, simps!] def kComplicialToComplicial (k : ℕ) : KComplicialSet.{u} k ⥤ ComplicialSet.{u} :=
  ObjectProperty.ιOfLE (fun _ h ↦ h.isComplicial)

/-- Definitional unfolding of `kComplicialToComplicial k`. -/
lemma kComplicialToComplicial_def (k : ℕ) :
    kComplicialToComplicial.{u} k = ObjectProperty.ιOfLE (fun _ h ↦ h.isComplicial) := rfl

/-- The forgetful inclusion `kComplicialToComplicial k` is full. -/
instance full_kComplicialToComplicial (k : ℕ) : (kComplicialToComplicial.{u} k).Full :=
  ObjectProperty.full_ιOfLE _

/-- The forgetful inclusion `kComplicialToComplicial k` is faithful. -/
instance faithful_kComplicialToComplicial (k : ℕ) : (kComplicialToComplicial.{u} k).Faithful :=
  ObjectProperty.faithful_ιOfLE _

/-- Cumulative hierarchy inclusion `KComplicialSet k ⥤ KComplicialSet l` for `k ≤ l`. -/
@[expose, simps!] def kComplicialInclusion {k l : ℕ} (hkl : k ≤ l) :
    KComplicialSet.{u} k ⥤ KComplicialSet.{u} l :=
  ObjectProperty.ιOfLE (fun _ h ↦ h.mono hkl)

/-- Definitional unfolding of `kComplicialInclusion hkl`. -/
lemma kComplicialInclusion_def {k l : ℕ} (hkl : k ≤ l) :
    kComplicialInclusion.{u} hkl = ObjectProperty.ιOfLE (fun _ h ↦ h.mono hkl) := rfl

/-- For `k ≤ l`, the cumulative hierarchy inclusion `kComplicialInclusion hkl` is full. -/
instance full_kComplicialInclusion {k l : ℕ} (hkl : k ≤ l) :
    (kComplicialInclusion.{u} hkl).Full := ObjectProperty.full_ιOfLE _

/-- For `k ≤ l`, the cumulative hierarchy inclusion `kComplicialInclusion hkl` is faithful. -/
instance faithful_kComplicialInclusion {k l : ℕ} (hkl : k ≤ l) :
    (kComplicialInclusion.{u} hkl).Faithful := ObjectProperty.faithful_ιOfLE _

/-- Restriction of `coreFunctor k` to `ComplicialSet ⥤ KComplicialSet k`, right adjoint to
`kComplicialToComplicial k`. -/
@[expose] def complicialCoreFunctor (k : ℕ) : ComplicialSet.{u} ⥤ KComplicialSet.{u} k :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ coreFunctor k) fun X ↦
    IsComplicial.isKComplicial_coreFunctor k X.property

/-- Definitional unfolding of `complicialCoreFunctor k`. -/
lemma complicialCoreFunctor_def (k : ℕ) :
    complicialCoreFunctor.{u} k =
      ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ coreFunctor k) fun X ↦
        IsComplicial.isKComplicial_coreFunctor k X.property := rfl

/-- The underlying `StratSSet` object of `(complicialCoreFunctor k).obj X` is
`(coreFunctor k).obj X.obj`. -/
@[simp, grind =] lemma complicialCoreFunctor_obj_obj (k : ℕ) (X : ComplicialSet.{u}) :
    ((complicialCoreFunctor k).obj X).obj = (coreFunctor k).obj X.obj := rfl

/-- The underlying `StratSSet` morphism of `(complicialCoreFunctor k).map f` is
`(coreFunctor k).map f.hom`. -/
@[simp, grind =] lemma complicialCoreFunctor_map_hom (k : ℕ) {X Y : ComplicialSet.{u}} (f : X ⟶ Y) :
    ((complicialCoreFunctor k).map f).hom = (coreFunctor k).map f.hom := rfl

/-- Equivalence `((kComplicialToComplicial k).obj X ⟶ Y) ≃ (X ⟶ (complicialCoreFunctor k).obj Y)`
witnessing `kComplicialToComplicial k ⊣ complicialCoreFunctor k`. -/
@[expose] def kComplicialCoreHomEquiv (k : ℕ) (X : KComplicialSet.{u} k) (Y : ComplicialSet.{u}) :
    ((kComplicialToComplicial.{u} k).obj X ⟶ Y) ≃
      (X ⟶ (complicialCoreFunctor.{u} k).obj Y) where
  toFun f := ObjectProperty.homMk <|
    (coskCoreHomEquiv k X.obj Y.obj)
      (Hom.mk f.hom.map fun m x hx ↦ by
        have hx' := (isMarked_coskFunctor_obj_iff k X.obj x).mp hx
        by_cases hle : m ≤ k
        · exact f.hom.map_marked (hx'.2 hle)
        · exact f.hom.map_marked (X.property.isKTrivial (not_le.mp hle) x))
  invFun g := ObjectProperty.homMk <|
    Hom.mk (g.hom.map ≫ (coreSubcomplex k Y.obj).ι) fun _ _ hx ↦ g.hom.map_marked hx
  left_inv _ := ObjectProperty.hom_ext _ (hom_ext rfl)
  right_inv _ := ObjectProperty.hom_ext _
    (hom_ext <| (cancel_mono (coreSubcomplex k Y.obj).ι).mp rfl)

/-- Composing `(kComplicialCoreHomEquiv k X Y f).hom.map` with `(coreSubcomplex k Y.obj).ι` recovers
`f.hom.map`. -/
@[simp, grind =, reassoc]
lemma kComplicialCoreHomEquiv_apply_hom_map_iota (k : ℕ) {X : KComplicialSet.{u} k}
    {Y : ComplicialSet.{u}} (f : (kComplicialToComplicial.{u} k).obj X ⟶ Y) :
    (kComplicialCoreHomEquiv k X Y f).hom.map ≫ (coreSubcomplex k Y.obj).ι =
      (f.hom.map : X.obj.obj ⟶ Y.obj.obj) := rfl

/-- Evaluation of `(kComplicialCoreHomEquiv k X Y f).hom.map` agrees on underlying simplices with
`f.hom.map`. -/
@[simp, grind =]
lemma kComplicialCoreHomEquiv_apply_hom_map_app_val (k : ℕ) {X : KComplicialSet.{u} k}
    {Y : ComplicialSet.{u}} (f : (kComplicialToComplicial.{u} k).obj X ⟶ Y)
    (d : SimplexCategoryᵒᵖ) (x : X.obj.obj.obj d) :
    dsimp% ((kComplicialCoreHomEquiv k X Y f).hom.map.app d x).val = f.hom.map.app d x := rfl

/-- The underlying simplicial map of `((kComplicialCoreHomEquiv k X Y).symm g).hom` is
`g.hom.map ≫ (coreSubcomplex k Y.obj).ι`. -/
@[simp, grind =] lemma kComplicialCoreHomEquiv_symm_hom_map (k : ℕ) {X : KComplicialSet.{u} k}
    {Y : ComplicialSet.{u}} (g : X ⟶ (complicialCoreFunctor.{u} k).obj Y) :
    ((kComplicialCoreHomEquiv k X Y).symm g).hom.map =
      g.hom.map ≫ (coreSubcomplex k Y.obj).ι := rfl

/-- Restriction of the adjunction `coskFunctor k ⊣ coreFunctor k` to the full subcategories of
`k`-complicial sets and complicial sets (`kComplicialToComplicial k ⊣ complicialCoreFunctor k`),
using that every `k`-complicial set `X` satisfies `(coskFunctor k).obj X = X`. -/
@[expose] def kComplicialCoreAdj (k : ℕ) :
    kComplicialToComplicial.{u} k ⊣ complicialCoreFunctor.{u} k :=
  Adjunction.mkOfHomEquiv
    { homEquiv := kComplicialCoreHomEquiv k
      homEquiv_naturality_left_symm := fun f g ↦
        ObjectProperty.hom_ext _ (hom_ext (Category.assoc f.hom.map g.hom.map _))
      homEquiv_naturality_right := fun _ _ ↦
        ObjectProperty.hom_ext _ (hom_ext (by ext; rfl)) }

/-- The hom-set equivalence of `kComplicialCoreAdj k` at `(X, Y)` is
`kComplicialCoreHomEquiv k X Y`. -/
@[simp]
lemma kComplicialCoreAdj_homEquiv (k : ℕ) (X : KComplicialSet.{u} k) (Y : ComplicialSet.{u}) :
    (kComplicialCoreAdj.{u} k).homEquiv X Y = kComplicialCoreHomEquiv k X Y :=
  Equiv.ext fun _ ↦ rfl

end ComplicialFullSubcategories

end PaperLib.StratSSet
