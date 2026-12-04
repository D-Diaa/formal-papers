module

public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.BicartesianSq
public import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Tactic.TFAE

/-!
# Dyckerhoff–Kapranov Proto-Exact Categories

This module formalizes the foundational theory of *proto-exact categories* introduced by Tobias
Dyckerhoff and Mikhail Kapranov (*Higher Segal Spaces*, Lecture Notes in Mathematics, vol. 2244,
Springer, 2019, §2.4; see also Chris Eppolito, Jaiung Jun, and Matt Szczesny, *Proto-exact
categories of matroids, Hall algebras, and K-theory*, Mathematische Zeitschrift **296** (2020),
147–167) under standard Lean axioms.

Unlike Quillen exact categories — which require an ambient additive category and base/cobase changes
of deflations and inflations along *arbitrary* morphisms — a proto-exact structure on a pointed
category `C` (`[Limits.HasZeroMorphisms C] [Limits.HasZeroObject C]`) consists of two morphism
properties `inflations` ($\mathfrak{M}$, admissible monomorphisms) and `deflations`
($\mathfrak{E}$, admissible epimorphisms) satisfying five self-dual axioms:
1. Every morphism `Z ⟶ M` out of a zero object lies in `inflations`, and every morphism `M ⟶ Z`
   into a zero object lies in `deflations`.
2. Both `inflations` and `deflations` contain all isomorphisms and are closed under composition
   (yielding `ContainsIdentities`, `IsStableUnderComposition`, and `RespectsIso` instances).
3. Any square with horizontal morphisms in `inflations` and vertical morphisms in `deflations` is a
   pullback square if and only if it is a pushout square (hence a bi-Cartesian square).
4. Every cospan `(i', j')` with `i' ∈ inflations` and `j' ∈ deflations` admits a pullback square
   with top morphism in `inflations` and left morphism in `deflations` (automatically bi-Cartesian).
5. Every span `(i, j)` with `i ∈ inflations` and `j ∈ deflations` admits a pushout square with
   bottom morphism in `inflations` and right morphism in `deflations` (automatically bi-Cartesian).

From these axioms alone we prove that admissible conflations `X ⟶ Y ⟶ Z` are equivalently
characterized as kernel, cokernel, or kernel–cokernel pairs bounded by `(inflations, deflations)`,
deduce that every inflation is the kernel of a deflation (hence `IsRegularMono` and `Mono`) and
every deflation is the cokernel of an inflation (hence `IsRegularEpi` and `Epi`), establish
horizontal and vertical pasting and cancellation laws for admissible bi-Cartesian squares, construct
the opposite proto-exact structure `ProtoExactStructure.op` on `Cᵒᵖ`, construct induced proto-exact
structures on full subcategories closed under admissible pullbacks and pushouts together with the
subobject–quotient criterion, and verify base inhabitation on `Discrete PUnit`.

## Main declarations

- `CategoryTheory.ProtoExactStructure`: Dyckerhoff–Kapranov proto-exact structure on a pointed
  category `C`, with `IsInflation`, `IsDeflation`, `IsAdmissibleBicartesianSq`, and `IsConflation`.
- `CategoryTheory.Limits.isPullback_zero_iff_isLimit_kernelFork`,
  `CategoryTheory.Limits.isPushout_zero_iff_isColimit_cokernelCofork`: general pointed-category
  equivalence between pullback/pushout squares through a zero object and categorical
  kernels/cokernels.
- `CategoryTheory.ProtoExactStructure.tfae_isConflation`,
  `CategoryTheory.ProtoExactStructure.exists_isConflation_of_isInflation`,
  `CategoryTheory.ProtoExactStructure.exists_isConflation_of_isDeflation`,
  `CategoryTheory.ProtoExactStructure.isRegularMono_of_isInflation`,
  `CategoryTheory.ProtoExactStructure.mono_of_isInflation`,
  `CategoryTheory.ProtoExactStructure.isRegularEpi_of_isDeflation`,
  `CategoryTheory.ProtoExactStructure.epi_of_isDeflation`: kernel/cokernel characterizations of
  admissible conflations and categorical regularity of inflations and deflations.
- `CategoryTheory.ProtoExactStructure.IsAdmissibleBicartesianSq.paste_horiz`,
  `CategoryTheory.ProtoExactStructure.IsAdmissibleBicartesianSq.of_right`,
  `CategoryTheory.ProtoExactStructure.IsAdmissibleBicartesianSq.of_left`,
  `CategoryTheory.ProtoExactStructure.IsAdmissibleBicartesianSq.paste_vert`,
  `CategoryTheory.ProtoExactStructure.IsAdmissibleBicartesianSq.of_bot`,
  `CategoryTheory.ProtoExactStructure.IsAdmissibleBicartesianSq.of_top`: horizontal and vertical
  pasting and cancellation laws for admissible bi-Cartesian squares.
- `CategoryTheory.ProtoExactStructure.op`,
  `CategoryTheory.ProtoExactStructure.op_isConflation_iff`: opposite-category duality
  `(Cᵒᵖ, deflations.op, inflations.op)`.
- `CategoryTheory.ProtoExactStructure.IsClosedUnderAdmissibleBicartesian`,
  `CategoryTheory.ProtoExactStructure.fullSubcategory`,
  `CategoryTheory.ProtoExactStructure.fullSubcategoryOfSubobjectQuotient`: induced proto-exact
  structures on full subcategories closed under admissible pullbacks and pushouts, plus the
  subobject–quotient specialization.
- `CategoryTheory.ProtoExactStructure.discretePUnit`: canonical proto-exact structure on the
  pointed zero category `Discrete PUnit`.
-/

@[expose] public section

namespace CategoryTheory

open Limits Opposite ZeroObject

universe v u

/-! ### Pullback and pushout squares through zero objects vs. kernels and cokernels -/

namespace Limits

section ZeroSquares

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- In a category with zero morphisms, if `Z₀` is a zero object with morphisms `u : X ⟶ Z₀` and
`v : Z₀ ⟶ Z`, a square `i ≫ p = u ≫ v` is a pullback square if and only if `i ≫ p = 0` and `i` is
a categorical kernel of `p`. -/
theorem isPullback_zero_iff_isLimit_kernelFork {X Y Z Z₀ : C} (i : X ⟶ Y) (p : Y ⟶ Z)
    (u : X ⟶ Z₀) (v : Z₀ ⟶ Z) (hZ₀ : IsZero Z₀) :
    IsPullback i u p v ↔ ∃ (h0 : i ≫ p = 0), Nonempty (IsLimit (KernelFork.ofι i h0)) := by
  have hu0 : u = 0 := hZ₀.eq_of_tgt u 0
  have hv0 : v = 0 := hZ₀.eq_of_src v 0
  refine ⟨fun hpb ↦ ?_, fun ⟨h0, ⟨hlim⟩⟩ ↦ ?_⟩
  · have h0 : i ≫ p = 0 := by rw [hpb.w, hu0, zero_comp]
    refine ⟨h0, ⟨KernelFork.IsLimit.ofι i h0
      (fun g hg ↦ hpb.lift g (hZ₀.from_ _) (by rw [hg, hv0, comp_zero]))
      (fun g hg ↦ hpb.lift_fst _ _ _)
      (fun g hg m hm ↦ hpb.hom_ext
        (hm.trans (hpb.lift_fst _ _ _).symm) (hZ₀.eq_of_tgt _ _))⟩⟩
  · refine IsPullback.mk' (by rw [h0, hu0, zero_comp])
      (fun T φ φ' h₁ _ ↦ Fork.IsLimit.hom_ext hlim (by simpa using h₁))
      (fun T a b hab ↦ ?_)
    have ha0 : a ≫ p = 0 := by rw [hab, hv0, comp_zero]
    exact ⟨(KernelFork.IsLimit.lift' hlim a ha0).1,
      (KernelFork.IsLimit.lift' hlim a ha0).2, hZ₀.eq_of_tgt _ _⟩

/-- Dually, in a category with zero morphisms, if `Z₀` is a zero object with morphisms
`u : X ⟶ Z₀` and `v : Z₀ ⟶ Z`, a square `i ≫ p = u ≫ v` is a pushout square if and only if
`i ≫ p = 0` and `p` is a categorical cokernel of `i`. -/
theorem isPushout_zero_iff_isColimit_cokernelCofork {X Y Z Z₀ : C} (i : X ⟶ Y) (p : Y ⟶ Z)
    (u : X ⟶ Z₀) (v : Z₀ ⟶ Z) (hZ₀ : IsZero Z₀) :
    IsPushout i u p v ↔ ∃ (h0 : i ≫ p = 0), Nonempty (IsColimit (CokernelCofork.ofπ p h0)) := by
  have hu0 : u = 0 := hZ₀.eq_of_tgt u 0
  have hv0 : v = 0 := hZ₀.eq_of_src v 0
  refine ⟨fun hpo ↦ ?_, fun ⟨h0, ⟨hcolim⟩⟩ ↦ ?_⟩
  · have h0 : i ≫ p = 0 := by rw [hpo.w, hu0, zero_comp]
    refine ⟨h0, ⟨CokernelCofork.IsColimit.ofπ p h0
      (fun g hg ↦ hpo.desc g (hZ₀.to_ _) (by rw [hg, hu0, zero_comp]))
      (fun g hg ↦ hpo.inl_desc _ _ _)
      (fun g hg m hm ↦ hpo.hom_ext
        (hm.trans (hpo.inl_desc _ _ _).symm) (hZ₀.eq_of_src _ _))⟩⟩
  · refine IsPushout.mk' (by rw [h0, hu0, zero_comp])
      (fun T φ φ' h₁ _ ↦ Cofork.IsColimit.hom_ext hcolim (by simpa using h₁))
      (fun T a b hab ↦ ?_)
    have ha0 : i ≫ a = 0 := by rw [hab, hu0, zero_comp]
    exact ⟨hcolim.desc (CokernelCofork.ofπ a ha0),
      hcolim.fac (CokernelCofork.ofπ a ha0) WalkingParallelPair.one,
      hZ₀.eq_of_src _ _⟩

end ZeroSquares

end Limits

/-! ### Dyckerhoff–Kapranov proto-exact structures -/

/-- A **Dyckerhoff–Kapranov proto-exact structure** on a pointed category `C` consists of two
classes of morphisms `inflations` ($\mathfrak{M}$, admissible monomorphisms) and `deflations`
($\mathfrak{E}$, admissible epimorphisms) satisfying:
1. All morphisms out of zero objects belong to `inflations`, and all morphisms into zero objects
   belong to `deflations`.
2. Both `inflations` and `deflations` contain all isomorphisms and are closed under composition.
3. A diagram bounded horizontally by `inflations` and vertically by `deflations` is a pullback
   square if and only if it is a pushout square.
4. Every cospan `(i', j')` with `i' ∈ inflations` and `j' ∈ deflations` admits a pullback square
   bounded by `inflations` and `deflations`.
5. Every span `(i, j)` with `i ∈ inflations` and `j ∈ deflations` admits a pushout square bounded
   by `inflations` and `deflations`. -/
@[ext]
structure ProtoExactStructure (C : Type u) [Category.{v} C]
    [HasZeroMorphisms C] [HasZeroObject C] where
  /-- The class $\mathfrak{M}$ of admissible monomorphisms (inflations). -/
  inflations : MorphismProperty C
  /-- The class $\mathfrak{E}$ of admissible epimorphisms (deflations). -/
  deflations : MorphismProperty C
  /-- Every morphism out of a zero object is an inflation. -/
  zero_to_mem_inflations : ∀ {Z M : C} (f : Z ⟶ M), IsZero Z → inflations f
  /-- Every morphism into a zero object is a deflation. -/
  to_zero_mem_deflations : ∀ {M Z : C} (f : M ⟶ Z), IsZero Z → deflations f
  /-- Inflations are closed under composition. -/
  inflations_comp : inflations.IsStableUnderComposition := by infer_instance
  /-- Deflations are closed under composition. -/
  deflations_comp : deflations.IsStableUnderComposition := by infer_instance
  /-- Every isomorphism is an inflation. -/
  of_isIso_mem_inflations : ∀ {X Y : C} (f : X ⟶ Y) [IsIso f], inflations f
  /-- Every isomorphism is a deflation. -/
  of_isIso_mem_deflations : ∀ {X Y : C} (f : X ⟶ Y) [IsIso f], deflations f
  /-- Bi-Cartesian equivalence for squares with horizontal inflations and vertical deflations. -/
  isPullback_iff_isPushout :
    ∀ {M N M' N' : C} {i : M ⟶ N} {j : M ⟶ M'} {j' : N ⟶ N'} {i' : M' ⟶ N'},
      inflations i → inflations i' → deflations j → deflations j' →
      (IsPullback i j j' i' ↔ IsPushout i j j' i')
  /-- Existence of admissible pullbacks for `(i', j') ∈ inflations × deflations`. -/
  exists_isPullback :
    ∀ {M' N N' : C} (i' : M' ⟶ N') (j' : N ⟶ N'),
      inflations i' → deflations j' →
      ∃ (M : C) (i : M ⟶ N) (j : M ⟶ M'),
        inflations i ∧ deflations j ∧ IsPullback i j j' i'
  /-- Existence of admissible pushouts for `(i, j) ∈ inflations × deflations`. -/
  exists_isPushout :
    ∀ {M N M' : C} (i : M ⟶ N) (j : M ⟶ M'),
      inflations i → deflations j →
      ∃ (N' : C) (j' : N ⟶ N') (i' : M' ⟶ N'),
        inflations i' ∧ deflations j' ∧ IsPushout i j j' i'

attribute [instance] ProtoExactStructure.inflations_comp ProtoExactStructure.deflations_comp

namespace ProtoExactStructure

section Basic

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
variable (E : ProtoExactStructure C)

/-- Predicate stating that `i : X ⟶ Y` is an inflation ($\mathfrak{M}$-morphism) of `E`. -/
abbrev IsInflation {X Y : C} (i : X ⟶ Y) : Prop :=
  E.inflations i

/-- Predicate stating that `p : Y ⟶ Z` is a deflation ($\mathfrak{E}$-morphism) of `E`. -/
abbrev IsDeflation {Y Z : C} (p : Y ⟶ Z) : Prop :=
  E.deflations p

theorem isInflation_def {X Y : C} (i : X ⟶ Y) : E.IsInflation i ↔ E.inflations i :=
  Iff.rfl

theorem isDeflation_def {Y Z : C} (p : Y ⟶ Z) : E.IsDeflation p ↔ E.deflations p :=
  Iff.rfl

/-- The class `E.inflations` contains all identity morphisms. -/
instance instContainsIdentitiesInflations : E.inflations.ContainsIdentities where
  id_mem X := E.of_isIso_mem_inflations (𝟙 X)

/-- The class `E.deflations` contains all identity morphisms. -/
instance instContainsIdentitiesDeflations : E.deflations.ContainsIdentities where
  id_mem X := E.of_isIso_mem_deflations (𝟙 X)

/-- The class `E.inflations` is invariant under pre- and post-composition with isomorphisms. -/
instance instRespectsIsoInflations : E.inflations.RespectsIso where
  precomp e _ f hf := E.inflations.comp_mem e f (E.of_isIso_mem_inflations e) hf
  postcomp e _ f hf := E.inflations.comp_mem f e hf (E.of_isIso_mem_inflations e)

/-- The class `E.deflations` is invariant under pre- and post-composition with isomorphisms. -/
instance instRespectsIsoDeflations : E.deflations.RespectsIso where
  precomp e _ f hf := E.deflations.comp_mem e f (E.of_isIso_mem_deflations e) hf
  postcomp e _ f hf := E.deflations.comp_mem f e hf (E.of_isIso_mem_deflations e)

/-- Identity morphisms are inflations. -/
@[simp, grind ←]
theorem id_isInflation (X : C) : E.IsInflation (𝟙 X) :=
  E.inflations.id_mem X

/-- Identity morphisms are deflations. -/
@[simp, grind ←]
theorem id_isDeflation (X : C) : E.IsDeflation (𝟙 X) :=
  E.deflations.id_mem X

/-- Every isomorphism is an inflation. -/
theorem isInflation_of_isIso {X Y : C} (f : X ⟶ Y) [IsIso f] : E.IsInflation f :=
  E.of_isIso_mem_inflations f

/-- Every isomorphism is a deflation. -/
theorem isDeflation_of_isIso {X Y : C} (f : X ⟶ Y) [IsIso f] : E.IsDeflation f :=
  E.of_isIso_mem_deflations f

/-- Inflations are closed under composition. -/
theorem isInflation_comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : E.IsInflation f) (hg : E.IsInflation g) : E.IsInflation (f ≫ g) :=
  E.inflations.comp_mem f g hf hg

/-- Deflations are closed under composition. -/
theorem isDeflation_comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : E.IsDeflation f) (hg : E.IsDeflation g) : E.IsDeflation (f ≫ g) :=
  E.deflations.comp_mem f g hf hg

/-- Every morphism `0 ⟶ M` out of the distinguished zero object is an inflation. -/
@[simp, grind ←]
theorem zero_to_isInflation (M : C) (f : (0 : C) ⟶ M) : E.IsInflation f :=
  E.zero_to_mem_inflations f (isZero_zero C)

/-- The zero morphism `0 : 0 ⟶ M` is an inflation. -/
theorem zero_isInflation (M : C) : E.IsInflation (0 : (0 : C) ⟶ M) :=
  E.zero_to_isInflation M 0

/-- Every morphism `M ⟶ 0` into the distinguished zero object is a deflation. -/
@[simp, grind ←]
theorem to_zero_isDeflation (M : C) (f : M ⟶ (0 : C)) : E.IsDeflation f :=
  E.to_zero_mem_deflations f (isZero_zero C)

/-- The zero morphism `0 : M ⟶ 0` is a deflation. -/
theorem zero_isDeflation (M : C) : E.IsDeflation (0 : M ⟶ (0 : C)) :=
  E.to_zero_isDeflation M 0

/-! ### Admissible base/cobase change uniqueness and bi-Cartesian squares -/

variable {E}

/-- In a proto-exact category, *any* pullback square of an inflation `i'` along a deflation `j'`
automatically has its top morphism `i` in `E.inflations`. -/
theorem isInflation_of_isPullback {M N M' N' : C} {i : M ⟶ N} {j : M ⟶ M'}
    {j' : N ⟶ N'} {i' : M' ⟶ N'} (hi' : E.IsInflation i') (hj' : E.IsDeflation j')
    (hpb : IsPullback i j j' i') : E.IsInflation i := by
  obtain ⟨M₀, i₀, j₀, hi₀, _, hpb₀⟩ := E.exists_isPullback i' j' hi' hj'
  rw [← hpb.isoIsPullback_hom_fst N M' hpb₀]
  exact MorphismProperty.RespectsIso.precomp E.inflations (hpb.isoIsPullback N M' hpb₀).hom i₀ hi₀

/-- In a proto-exact category, *any* pullback square of an inflation `i'` along a deflation `j'`
automatically has its left morphism `j` in `E.deflations`. -/
theorem isDeflation_of_isPullback {M N M' N' : C} {i : M ⟶ N} {j : M ⟶ M'}
    {j' : N ⟶ N'} {i' : M' ⟶ N'} (hi' : E.IsInflation i') (hj' : E.IsDeflation j')
    (hpb : IsPullback i j j' i') : E.IsDeflation j := by
  obtain ⟨M₀, i₀, j₀, _, hj₀, hpb₀⟩ := E.exists_isPullback i' j' hi' hj'
  rw [← hpb.isoIsPullback_hom_snd N M' hpb₀]
  exact MorphismProperty.RespectsIso.precomp E.deflations (hpb.isoIsPullback N M' hpb₀).hom j₀ hj₀

/-- In a proto-exact category, *any* pullback square of `(i', j') ∈ inflations × deflations` is
automatically also a pushout square (hence bi-Cartesian). -/
theorem isPushout_of_isPullback {M N M' N' : C} {i : M ⟶ N} {j : M ⟶ M'}
    {j' : N ⟶ N'} {i' : M' ⟶ N'} (hi' : E.IsInflation i') (hj' : E.IsDeflation j')
    (hpb : IsPullback i j j' i') : IsPushout i j j' i' :=
  (E.isPullback_iff_isPushout (E.isInflation_of_isPullback hi' hj' hpb) hi'
    (E.isDeflation_of_isPullback hi' hj' hpb) hj').mp hpb

/-- In a proto-exact category, *any* pushout square of an inflation `i` along a deflation `j`
automatically has its bottom morphism `i'` in `E.inflations`. -/
theorem isInflation_of_isPushout {M N M' N' : C} {i : M ⟶ N} {j : M ⟶ M'}
    {j' : N ⟶ N'} {i' : M' ⟶ N'} (hi : E.IsInflation i) (hj : E.IsDeflation j)
    (hpo : IsPushout i j j' i') : E.IsInflation i' := by
  obtain ⟨N₀, j₀, i₀, hi₀, _, hpo₀⟩ := E.exists_isPushout i j hi hj
  rw [← hpo₀.inr_isoIsPushout_hom N M' hpo]
  exact MorphismProperty.RespectsIso.postcomp E.inflations (hpo₀.isoIsPushout N M' hpo).hom i₀ hi₀

/-- In a proto-exact category, *any* pushout square of an inflation `i` along a deflation `j`
automatically has its right morphism `j'` in `E.deflations`. -/
theorem isDeflation_of_isPushout {M N M' N' : C} {i : M ⟶ N} {j : M ⟶ M'}
    {j' : N ⟶ N'} {i' : M' ⟶ N'} (hi : E.IsInflation i) (hj : E.IsDeflation j)
    (hpo : IsPushout i j j' i') : E.IsDeflation j' := by
  obtain ⟨N₀, j₀, i₀, _, hj₀, hpo₀⟩ := E.exists_isPushout i j hi hj
  rw [← hpo₀.inl_isoIsPushout_hom N M' hpo]
  exact MorphismProperty.RespectsIso.postcomp E.deflations (hpo₀.isoIsPushout N M' hpo).hom j₀ hj₀

/-- In a proto-exact category, *any* pushout square of `(i, j) ∈ inflations × deflations` is
automatically also a pullback square (hence bi-Cartesian). -/
theorem isPullback_of_isPushout {M N M' N' : C} {i : M ⟶ N} {j : M ⟶ M'}
    {j' : N ⟶ N'} {i' : M' ⟶ N'} (hi : E.IsInflation i) (hj : E.IsDeflation j)
    (hpo : IsPushout i j j' i') : IsPullback i j j' i' :=
  (E.isPullback_iff_isPushout hi (E.isInflation_of_isPushout hi hj hpo) hj
    (E.isDeflation_of_isPushout hi hj hpo)).mpr hpo

/-- Every cospan `(i', j') ∈ inflations × deflations` admits a bi-Cartesian square bounded by
`inflations` and `deflations`. -/
theorem exists_bicartesianSq_of_cospan (E : ProtoExactStructure C) {M' N N' : C}
    (i' : M' ⟶ N') (j' : N ⟶ N') (hi' : E.IsInflation i') (hj' : E.IsDeflation j') :
    ∃ (M : C) (i : M ⟶ N) (j : M ⟶ M'),
      E.IsInflation i ∧ E.IsDeflation j ∧ BicartesianSq i j j' i' := by
  obtain ⟨M, i, j, hi, hj, hpb⟩ := E.exists_isPullback i' j' hi' hj'
  exact ⟨M, i, j, hi, hj,
    BicartesianSq.of_isPullback_isPushout hpb ((E.isPullback_iff_isPushout hi hi' hj hj').mp hpb)⟩

/-- Every span `(i, j) ∈ inflations × deflations` admits a bi-Cartesian square bounded by
`inflations` and `deflations`. -/
theorem exists_bicartesianSq_of_span (E : ProtoExactStructure C) {M N M' : C}
    (i : M ⟶ N) (j : M ⟶ M') (hi : E.IsInflation i) (hj : E.IsDeflation j) :
    ∃ (N' : C) (j' : N ⟶ N') (i' : M' ⟶ N'),
      E.IsInflation i' ∧ E.IsDeflation j' ∧ BicartesianSq i j j' i' := by
  obtain ⟨N', j', i', hi', hj', hpo⟩ := E.exists_isPushout i j hi hj
  exact ⟨N', j', i', hi', hj',
    BicartesianSq.of_isPullback_isPushout ((E.isPullback_iff_isPushout hi hi' hj hj').mpr hpo) hpo⟩

variable (E) in
/-- An **admissible bi-Cartesian square** in a proto-exact category `E` is a square
`i ≫ j' = j ≫ i'` with horizontal arrows `i, i' ∈ E.inflations`, vertical arrows
`j, j' ∈ E.deflations`, and `BicartesianSq i j j' i'`. -/
structure IsAdmissibleBicartesianSq {M N M' N' : C}
    (i : M ⟶ N) (j : M ⟶ M') (j' : N ⟶ N') (i' : M' ⟶ N') : Prop where
  /-- The top horizontal morphism is an inflation. -/
  isInflation_top : E.IsInflation i
  /-- The bottom horizontal morphism is an inflation. -/
  isInflation_bot : E.IsInflation i'
  /-- The left vertical morphism is a deflation. -/
  isDeflation_left : E.IsDeflation j
  /-- The right vertical morphism is a deflation. -/
  isDeflation_right : E.IsDeflation j'
  /-- The square is both a pullback and a pushout. -/
  bicartesianSq : BicartesianSq i j j' i'

/-- Every admissible bi-Cartesian square is a pullback square. -/
theorem IsAdmissibleBicartesianSq.isPullback {M N M' N' : C}
    {i : M ⟶ N} {j : M ⟶ M'} {j' : N ⟶ N'} {i' : M' ⟶ N'}
    (h : E.IsAdmissibleBicartesianSq i j j' i') : IsPullback i j j' i' :=
  h.bicartesianSq.toIsPullback

/-- Every admissible bi-Cartesian square is a pushout square. -/
theorem IsAdmissibleBicartesianSq.isPushout {M N M' N' : C}
    {i : M ⟶ N} {j : M ⟶ M'} {j' : N ⟶ N'} {i' : M' ⟶ N'}
    (h : E.IsAdmissibleBicartesianSq i j j' i') : IsPushout i j j' i' :=
  h.bicartesianSq.toIsPushout

/-- Every admissible bi-Cartesian square commutes. -/
theorem IsAdmissibleBicartesianSq.w {M N M' N' : C}
    {i : M ⟶ N} {j : M ⟶ M'} {j' : N ⟶ N'} {i' : M' ⟶ N'}
    (h : E.IsAdmissibleBicartesianSq i j j' i') : i ≫ j' = j ≫ i' :=
  h.isPullback.w

namespace IsAdmissibleBicartesianSq

/-- Constructing an admissible bi-Cartesian square from `IsPullback` on `(i', j')`. -/
theorem of_isPullback {M N M' N' : C} {i : M ⟶ N} {j : M ⟶ M'} {j' : N ⟶ N'} {i' : M' ⟶ N'}
    (hi' : E.IsInflation i') (hj' : E.IsDeflation j') (hpb : IsPullback i j j' i') :
    E.IsAdmissibleBicartesianSq i j j' i' :=
  ⟨E.isInflation_of_isPullback hi' hj' hpb, hi', E.isDeflation_of_isPullback hi' hj' hpb, hj',
    BicartesianSq.of_isPullback_isPushout hpb (E.isPushout_of_isPullback hi' hj' hpb)⟩

/-- Constructing an admissible bi-Cartesian square from `IsPushout` on `(i, j)`. -/
theorem of_isPushout {M N M' N' : C} {i : M ⟶ N} {j : M ⟶ M'} {j' : N ⟶ N'} {i' : M' ⟶ N'}
    (hi : E.IsInflation i) (hj : E.IsDeflation j) (hpo : IsPushout i j j' i') :
    E.IsAdmissibleBicartesianSq i j j' i' :=
  ⟨hi, E.isInflation_of_isPushout hi hj hpo, hj, E.isDeflation_of_isPushout hi hj hpo,
    BicartesianSq.of_isPullback_isPushout (E.isPullback_of_isPushout hi hj hpo) hpo⟩

/-- **Horizontal pasting** of admissible bi-Cartesian squares. -/
theorem paste_horiz {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C}
    {i₁ : X₁ ⟶ X₂} {i₂ : X₂ ⟶ X₃} {j₁ : Y₁ ⟶ Y₂} {j₂ : Y₂ ⟶ Y₃}
    {p₁ : X₁ ⟶ Y₁} {p₂ : X₂ ⟶ Y₂} {p₃ : X₃ ⟶ Y₃}
    (hl : E.IsAdmissibleBicartesianSq i₁ p₁ p₂ j₁)
    (hr : E.IsAdmissibleBicartesianSq i₂ p₂ p₃ j₂) :
    E.IsAdmissibleBicartesianSq (i₁ ≫ i₂) p₁ p₃ (j₁ ≫ j₂) where
  isInflation_top := E.isInflation_comp hl.isInflation_top hr.isInflation_top
  isInflation_bot := E.isInflation_comp hl.isInflation_bot hr.isInflation_bot
  isDeflation_left := hl.isDeflation_left
  isDeflation_right := hr.isDeflation_right
  bicartesianSq := BicartesianSq.of_isPullback_isPushout
    (hl.isPullback.paste_horiz hr.isPullback) (hl.isPushout.paste_horiz hr.isPushout)

/-- **Horizontal right-to-left cancellation** of admissible bi-Cartesian squares: if the right
square and outer rectangle are admissible bi-Cartesian and the left square has horizontal
inflations and left vertical deflation, then the left square is admissible bi-Cartesian. -/
theorem of_right {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C}
    {i₁ : X₁ ⟶ X₂} {i₂ : X₂ ⟶ X₃} {j₁ : Y₁ ⟶ Y₂} {j₂ : Y₂ ⟶ Y₃}
    {p₁ : X₁ ⟶ Y₁} {p₂ : X₂ ⟶ Y₂} {p₃ : X₃ ⟶ Y₃}
    (houter : E.IsAdmissibleBicartesianSq (i₁ ≫ i₂) p₁ p₃ (j₁ ≫ j₂))
    (hr : E.IsAdmissibleBicartesianSq i₂ p₂ p₃ j₂)
    (hi₁ : E.IsInflation i₁) (hj₁ : E.IsInflation j₁) (hp₁ : E.IsDeflation p₁)
    (hw : i₁ ≫ p₂ = p₁ ≫ j₁) :
    E.IsAdmissibleBicartesianSq i₁ p₁ p₂ j₁ := by
  have hpb : IsPullback i₁ p₁ p₂ j₁ := houter.isPullback.of_right hw hr.isPullback
  exact ⟨hi₁, hj₁, hp₁, hr.isDeflation_left, BicartesianSq.of_isPullback_isPushout hpb
    ((E.isPullback_iff_isPushout hi₁ hj₁ hp₁ hr.isDeflation_left).mp hpb)⟩

/-- **Horizontal left-to-right cancellation** of admissible bi-Cartesian squares: if the left
square and outer rectangle are admissible bi-Cartesian and the right square has horizontal
inflations and right vertical deflation, then the right square is admissible bi-Cartesian. -/
theorem of_left {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C}
    {i₁ : X₁ ⟶ X₂} {i₂ : X₂ ⟶ X₃} {j₁ : Y₁ ⟶ Y₂} {j₂ : Y₂ ⟶ Y₃}
    {p₁ : X₁ ⟶ Y₁} {p₂ : X₂ ⟶ Y₂} {p₃ : X₃ ⟶ Y₃}
    (houter : E.IsAdmissibleBicartesianSq (i₁ ≫ i₂) p₁ p₃ (j₁ ≫ j₂))
    (hl : E.IsAdmissibleBicartesianSq i₁ p₁ p₂ j₁)
    (hi₂ : E.IsInflation i₂) (hj₂ : E.IsInflation j₂) (hp₃ : E.IsDeflation p₃)
    (hw : i₂ ≫ p₃ = p₂ ≫ j₂) :
    E.IsAdmissibleBicartesianSq i₂ p₂ p₃ j₂ := by
  have hpo : IsPushout i₂ p₂ p₃ j₂ := houter.isPushout.of_left hw hl.isPushout
  exact ⟨hi₂, hj₂, hl.isDeflation_right, hp₃, BicartesianSq.of_isPullback_isPushout
    ((E.isPullback_iff_isPushout hi₂ hj₂ hl.isDeflation_right hp₃).mpr hpo) hpo⟩

/-- **Vertical pasting** of admissible bi-Cartesian squares. -/
theorem paste_vert {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C}
    {i₁ : X₁ ⟶ Y₁} {i₂ : X₂ ⟶ Y₂} {i₃ : X₃ ⟶ Y₃}
    {p₁ : X₁ ⟶ X₂} {p₂ : X₂ ⟶ X₃} {q₁ : Y₁ ⟶ Y₂} {q₂ : Y₂ ⟶ Y₃}
    (ht : E.IsAdmissibleBicartesianSq i₁ p₁ q₁ i₂)
    (hb : E.IsAdmissibleBicartesianSq i₂ p₂ q₂ i₃) :
    E.IsAdmissibleBicartesianSq i₁ (p₁ ≫ p₂) (q₁ ≫ q₂) i₃ where
  isInflation_top := ht.isInflation_top
  isInflation_bot := hb.isInflation_bot
  isDeflation_left := E.isDeflation_comp ht.isDeflation_left hb.isDeflation_left
  isDeflation_right := E.isDeflation_comp ht.isDeflation_right hb.isDeflation_right
  bicartesianSq := BicartesianSq.of_isPullback_isPushout
    (ht.isPullback.paste_vert hb.isPullback) (ht.isPushout.paste_vert hb.isPushout)

/-- **Vertical bottom-to-top cancellation** of admissible bi-Cartesian squares. -/
theorem of_bot {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C}
    {i₁ : X₁ ⟶ Y₁} {i₂ : X₂ ⟶ Y₂} {i₃ : X₃ ⟶ Y₃}
    {p₁ : X₁ ⟶ X₂} {p₂ : X₂ ⟶ X₃} {q₁ : Y₁ ⟶ Y₂} {q₂ : Y₂ ⟶ Y₃}
    (houter : E.IsAdmissibleBicartesianSq i₁ (p₁ ≫ p₂) (q₁ ≫ q₂) i₃)
    (hb : E.IsAdmissibleBicartesianSq i₂ p₂ q₂ i₃)
    (hi₁ : E.IsInflation i₁) (hp₁ : E.IsDeflation p₁) (hq₁ : E.IsDeflation q₁)
    (hw : i₁ ≫ q₁ = p₁ ≫ i₂) :
    E.IsAdmissibleBicartesianSq i₁ p₁ q₁ i₂ := by
  have hpb : IsPullback i₁ p₁ q₁ i₂ := houter.isPullback.of_bot hw hb.isPullback
  exact ⟨hi₁, hb.isInflation_top, hp₁, hq₁, BicartesianSq.of_isPullback_isPushout hpb
    ((E.isPullback_iff_isPushout hi₁ hb.isInflation_top hp₁ hq₁).mp hpb)⟩

/-- **Vertical top-to-bottom cancellation** of admissible bi-Cartesian squares. -/
theorem of_top {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C}
    {i₁ : X₁ ⟶ Y₁} {i₂ : X₂ ⟶ Y₂} {i₃ : X₃ ⟶ Y₃}
    {p₁ : X₁ ⟶ X₂} {p₂ : X₂ ⟶ X₃} {q₁ : Y₁ ⟶ Y₂} {q₂ : Y₂ ⟶ Y₃}
    (houter : E.IsAdmissibleBicartesianSq i₁ (p₁ ≫ p₂) (q₁ ≫ q₂) i₃)
    (ht : E.IsAdmissibleBicartesianSq i₁ p₁ q₁ i₂)
    (hi₃ : E.IsInflation i₃) (hp₂ : E.IsDeflation p₂) (hq₂ : E.IsDeflation q₂)
    (hw : i₂ ≫ q₂ = p₂ ≫ i₃) :
    E.IsAdmissibleBicartesianSq i₂ p₂ q₂ i₃ := by
  have hpo : IsPushout i₂ p₂ q₂ i₃ := houter.isPushout.of_top hw ht.isPushout
  exact ⟨ht.isInflation_bot, hi₃, hp₂, hq₂, BicartesianSq.of_isPullback_isPushout
    ((E.isPullback_iff_isPushout ht.isInflation_bot hi₃ hp₂ hq₂).mpr hpo) hpo⟩

end IsAdmissibleBicartesianSq

/-! ### Admissible conflations and kernel/cokernel regularity -/

variable (E) in
/-- An **admissible conflation** (admissible short exact sequence) in a proto-exact category `E` is
a composable pair `i : X ⟶ Y`, `p : Y ⟶ Z` with `i ∈ E.inflations`, `p ∈ E.deflations`, and a
bi-Cartesian square `i ≫ p = (0 : X ⟶ 0) ≫ (0 : 0 ⟶ Z)`. -/
structure IsConflation {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z) : Prop where
  /-- The first morphism is an inflation. -/
  isInflation : E.IsInflation i
  /-- The second morphism is a deflation. -/
  isDeflation : E.IsDeflation p
  /-- The square through `0` is bi-Cartesian. -/
  bicartesianSq : BicartesianSq i (0 : X ⟶ 0) p (0 : 0 ⟶ Z)

theorem isConflation_def {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z) :
    E.IsConflation i p ↔
      E.IsInflation i ∧ E.IsDeflation p ∧ BicartesianSq i (0 : X ⟶ 0) p (0 : 0 ⟶ Z) :=
  ⟨fun ⟨hi, hp, hb⟩ ↦ ⟨hi, hp, hb⟩, fun ⟨hi, hp, hb⟩ ↦ ⟨hi, hp, hb⟩⟩

/-- An admissible conflation `i : X ⟶ Y`, `p : Y ⟶ Z` is equivalently an admissible bi-Cartesian
square with lower-left corner `0`. -/
theorem isConflation_iff_isAdmissibleBicartesianSq {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z) :
    E.IsConflation i p ↔ E.IsAdmissibleBicartesianSq i (0 : X ⟶ 0) p (0 : 0 ⟶ Z) :=
  ⟨fun h ↦ ⟨h.isInflation, E.zero_isInflation Z, E.zero_isDeflation X, h.isDeflation,
    h.bicartesianSq⟩,
   fun h ↦ ⟨h.isInflation_top, h.isDeflation_right, h.bicartesianSq⟩⟩

/-- The composite `i ≫ p` of an admissible conflation is `0`. -/
theorem IsConflation.comp_eq_zero {X Y Z : C} {i : X ⟶ Y} {p : Y ⟶ Z}
    (h : E.IsConflation i p) : i ≫ p = 0 := by
  simpa using h.bicartesianSq.toIsPullback.w

/-- Every admissible conflation forms a pullback square through `0`. -/
theorem IsConflation.isPullback {X Y Z : C} {i : X ⟶ Y} {p : Y ⟶ Z}
    (h : E.IsConflation i p) : IsPullback i (0 : X ⟶ 0) p (0 : 0 ⟶ Z) :=
  h.bicartesianSq.toIsPullback

/-- Every admissible conflation forms a pushout square through `0`. -/
theorem IsConflation.isPushout {X Y Z : C} {i : X ⟶ Y} {p : Y ⟶ Z}
    (h : E.IsConflation i p) : IsPushout i (0 : X ⟶ 0) p (0 : 0 ⟶ Z) :=
  h.bicartesianSq.toIsPushout

/-- In an admissible conflation `i : X ⟶ Y`, `p : Y ⟶ Z`, `i` is a categorical kernel of `p`. -/
noncomputable def IsConflation.isLimitKernelFork {X Y Z : C} {i : X ⟶ Y} {p : Y ⟶ Z}
    (h : E.IsConflation i p) : IsLimit (KernelFork.ofι i h.comp_eq_zero) :=
  ((isPullback_zero_iff_isLimit_kernelFork i p (0 : X ⟶ 0) (0 : 0 ⟶ Z)
    (isZero_zero C)).mp h.isPullback).2.some

/-- In an admissible conflation `i : X ⟶ Y`, `p : Y ⟶ Z`, `p` is a categorical cokernel of `i`. -/
noncomputable def IsConflation.isColimitCokernelCofork {X Y Z : C} {i : X ⟶ Y} {p : Y ⟶ Z}
    (h : E.IsConflation i p) : IsColimit (CokernelCofork.ofπ p h.comp_eq_zero) :=
  ((isPushout_zero_iff_isColimit_cokernelCofork i p (0 : X ⟶ 0) (0 : 0 ⟶ Z)
    (isZero_zero C)).mp h.isPushout).2.some

/-- Equivalent characterizations of an admissible conflation `X ⟶ Y ⟶ Z` for `i ∈ E.inflations`
and `p ∈ E.deflations`:
1. `E.IsConflation i p`;
2. `IsPullback i (0 : X ⟶ 0) p (0 : 0 ⟶ Z)`;
3. `IsPushout i (0 : X ⟶ 0) p (0 : 0 ⟶ Z)`;
4. `i` is a kernel of `p`;
5. `p` is a cokernel of `i`;
6. `(i, p)` is a kernel–cokernel pair (`i = ker p` and `p = coker i`). -/
theorem tfae_isConflation (E : ProtoExactStructure C) {X Y Z : C} {i : X ⟶ Y} {p : Y ⟶ Z}
    (hi : E.IsInflation i) (hp : E.IsDeflation p) :
    List.TFAE
      [ E.IsConflation i p,
        IsPullback i (0 : X ⟶ 0) p (0 : 0 ⟶ Z),
        IsPushout i (0 : X ⟶ 0) p (0 : 0 ⟶ Z),
        ∃ (h0 : i ≫ p = 0), Nonempty (IsLimit (KernelFork.ofι i h0)),
        ∃ (h0 : i ≫ p = 0), Nonempty (IsColimit (CokernelCofork.ofπ p h0)),
        ∃ (h0 : i ≫ p = 0), Nonempty (IsLimit (KernelFork.ofι i h0)) ∧
          Nonempty (IsColimit (CokernelCofork.ofπ p h0)) ] := by
  have hiff : IsPullback i (0 : X ⟶ 0) p (0 : 0 ⟶ Z) ↔
      IsPushout i (0 : X ⟶ 0) p (0 : 0 ⟶ Z) :=
    E.isPullback_iff_isPushout hi (E.zero_isInflation Z) (E.zero_isDeflation X) hp
  have hker := isPullback_zero_iff_isLimit_kernelFork i p (0 : X ⟶ 0) (0 : 0 ⟶ Z) (isZero_zero C)
  have hcoker := isPushout_zero_iff_isColimit_cokernelCofork i p (0 : X ⟶ 0) (0 : 0 ⟶ Z)
    (isZero_zero C)
  tfae_have 1 → 2 := IsConflation.isPullback
  tfae_have 2 → 3 := hiff.mp
  tfae_have 3 → 2 := hiff.mpr
  tfae_have 2 → 1 := fun hpb ↦ ⟨hi, hp, BicartesianSq.of_isPullback_isPushout hpb (hiff.mp hpb)⟩
  tfae_have 2 ↔ 4 := hker
  tfae_have 3 ↔ 5 := hcoker
  tfae_have 2 → 6 := fun hpb ↦ by
    obtain ⟨h0, hk⟩ := hker.mp hpb
    obtain ⟨_, hc⟩ := hcoker.mp (hiff.mp hpb)
    exact ⟨h0, hk, hc⟩
  tfae_have 6 → 4 := fun ⟨h0, hk, _⟩ ↦ ⟨h0, hk⟩
  tfae_finish

/-- Constructing an admissible conflation from `i ∈ E.inflations`, `p ∈ E.deflations`, and a
pullback square through `0`. -/
theorem isConflation_of_isPullback {X Y Z : C} {i : X ⟶ Y} {p : Y ⟶ Z}
    (hi : E.IsInflation i) (hp : E.IsDeflation p)
    (hpb : IsPullback i (0 : X ⟶ 0) p (0 : 0 ⟶ Z)) : E.IsConflation i p :=
  ((E.tfae_isConflation hi hp).out 2 1).mp hpb

/-- Constructing an admissible conflation from `i ∈ E.inflations`, `p ∈ E.deflations`, and a
pushout square through `0`. -/
theorem isConflation_of_isPushout {X Y Z : C} {i : X ⟶ Y} {p : Y ⟶ Z}
    (hi : E.IsInflation i) (hp : E.IsDeflation p)
    (hpo : IsPushout i (0 : X ⟶ 0) p (0 : 0 ⟶ Z)) : E.IsConflation i p :=
  ((E.tfae_isConflation hi hp).out 3 1).mp hpo

/-- Constructing an admissible conflation from `i ∈ E.inflations`, `p ∈ E.deflations`, and a kernel
limit cone `i = ker p`. -/
theorem isConflation_of_isLimit_kernelFork {X Y Z : C} {i : X ⟶ Y} {p : Y ⟶ Z}
    (hi : E.IsInflation i) (hp : E.IsDeflation p) {h0 : i ≫ p = 0}
    (hk : IsLimit (KernelFork.ofι i h0)) : E.IsConflation i p :=
  E.isConflation_of_isPullback hi hp
    ((isPullback_zero_iff_isLimit_kernelFork i p (0 : X ⟶ 0) (0 : 0 ⟶ Z)
      (isZero_zero C)).mpr ⟨h0, ⟨hk⟩⟩)

/-- Constructing an admissible conflation from `i ∈ E.inflations`, `p ∈ E.deflations`, and a
cokernel colimit cocone `p = coker i`. -/
theorem isConflation_of_isColimit_cokernelCofork {X Y Z : C} {i : X ⟶ Y} {p : Y ⟶ Z}
    (hi : E.IsInflation i) (hp : E.IsDeflation p) {h0 : i ≫ p = 0}
    (hc : IsColimit (CokernelCofork.ofπ p h0)) : E.IsConflation i p :=
  E.isConflation_of_isPushout hi hp
    ((isPushout_zero_iff_isColimit_cokernelCofork i p (0 : X ⟶ 0) (0 : 0 ⟶ Z)
      (isZero_zero C)).mpr ⟨h0, ⟨hc⟩⟩)

/-- **Every inflation fits into an admissible conflation** as the first map (via pushout along
`0 : X ⟶ 0`). -/
theorem exists_isConflation_of_isInflation (E : ProtoExactStructure C) {X Y : C} {i : X ⟶ Y}
    (hi : E.IsInflation i) : ∃ (Z : C) (p : Y ⟶ Z), E.IsConflation i p := by
  obtain ⟨Z, p, v, _, hp, hpo⟩ := E.exists_isPushout i (0 : X ⟶ 0) hi (E.zero_isDeflation X)
  have hv : v = 0 := (isZero_zero C).eq_of_src v 0
  subst hv
  exact ⟨Z, p, E.isConflation_of_isPushout hi hp hpo⟩

/-- **Every deflation fits into an admissible conflation** as the second map (via pullback along
`0 : 0 ⟶ Z`). -/
theorem exists_isConflation_of_isDeflation (E : ProtoExactStructure C) {Y Z : C} {p : Y ⟶ Z}
    (hp : E.IsDeflation p) : ∃ (X : C) (i : X ⟶ Y), E.IsConflation i p := by
  obtain ⟨X, i, u, hi, _, hpb⟩ := E.exists_isPullback (0 : 0 ⟶ Z) p (E.zero_isInflation Z) hp
  have hu : u = 0 := (isZero_zero C).eq_of_tgt u 0
  subst hu
  exact ⟨X, i, E.isConflation_of_isPullback hi hp hpb⟩

/-- **Every inflation is the categorical kernel of a deflation.** -/
theorem exists_isDeflation_isKernel_of_isInflation (E : ProtoExactStructure C) {X Y : C}
    {i : X ⟶ Y} (hi : E.IsInflation i) :
    ∃ (Z : C) (p : Y ⟶ Z) (h0 : i ≫ p = 0),
      E.IsDeflation p ∧ Nonempty (IsLimit (KernelFork.ofι i h0)) := by
  obtain ⟨Z, p, hconf⟩ := E.exists_isConflation_of_isInflation hi
  exact ⟨Z, p, hconf.comp_eq_zero, hconf.isDeflation, ⟨hconf.isLimitKernelFork⟩⟩

/-- **Every deflation is the categorical cokernel of an inflation.** -/
theorem exists_isInflation_isCokernel_of_isDeflation (E : ProtoExactStructure C) {Y Z : C}
    {p : Y ⟶ Z} (hp : E.IsDeflation p) :
    ∃ (X : C) (i : X ⟶ Y) (h0 : i ≫ p = 0),
      E.IsInflation i ∧ Nonempty (IsColimit (CokernelCofork.ofπ p h0)) := by
  obtain ⟨X, i, hconf⟩ := E.exists_isConflation_of_isDeflation hp
  exact ⟨X, i, hconf.comp_eq_zero, hconf.isInflation, ⟨hconf.isColimitCokernelCofork⟩⟩

/-- **Every inflation in a proto-exact category is a regular monomorphism.** -/
theorem isRegularMono_of_isInflation (E : ProtoExactStructure C) {X Y : C} {i : X ⟶ Y}
    (hi : E.IsInflation i) : IsRegularMono i := by
  obtain ⟨Z, p, h0, _, ⟨hk⟩⟩ := E.exists_isDeflation_isKernel_of_isInflation hi
  exact ⟨⟨{ Z := Z, left := p, right := 0, w := by simp [h0], isLimit := hk }⟩⟩

/-- **Every inflation in a proto-exact category is a monomorphism.** -/
theorem mono_of_isInflation (E : ProtoExactStructure C) {X Y : C} {i : X ⟶ Y}
    (hi : E.IsInflation i) : Mono i := by
  have _ : IsRegularMono i := E.isRegularMono_of_isInflation hi
  infer_instance

/-- **Every deflation in a proto-exact category is a regular epimorphism.** -/
theorem isRegularEpi_of_isDeflation (E : ProtoExactStructure C) {Y Z : C} {p : Y ⟶ Z}
    (hp : E.IsDeflation p) : IsRegularEpi p := by
  obtain ⟨X, i, h0, _, ⟨hc⟩⟩ := E.exists_isInflation_isCokernel_of_isDeflation hp
  exact ⟨⟨{ W := X, left := i, right := 0, w := by simp [h0], isColimit := hc }⟩⟩

/-- **Every deflation in a proto-exact category is an epimorphism.** -/
theorem epi_of_isDeflation (E : ProtoExactStructure C) {Y Z : C} {p : Y ⟶ Z}
    (hp : E.IsDeflation p) : Epi p := by
  have _ : IsRegularEpi p := E.isRegularEpi_of_isDeflation hp
  infer_instance

end Basic

/-! ### Opposite-category duality -/

section Opposite

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]

/-- **Opposite proto-exact structure**: if `(C, inflations, deflations)` is a proto-exact category,
then `(Cᵒᵖ, deflations.op, inflations.op)` is a proto-exact category. -/
def op (E : ProtoExactStructure C) : ProtoExactStructure Cᵒᵖ where
  inflations := E.deflations.op
  deflations := E.inflations.op
  zero_to_mem_inflations f hZ := by exact E.to_zero_mem_deflations f.unop hZ.unop
  to_zero_mem_deflations f hZ := by exact E.zero_to_mem_inflations f.unop hZ.unop
  of_isIso_mem_inflations f _ := by exact E.of_isIso_mem_deflations f.unop
  of_isIso_mem_deflations f _ := by exact E.of_isIso_mem_inflations f.unop
  isPullback_iff_isPushout {M N M' N' i j j' i'} hi hi' hj hj' := by
    rw [← IsPushout.unop_iff, ← IsPullback.unop_iff, IsPushout.flip_iff, IsPullback.flip_iff]
    exact (E.isPullback_iff_isPushout hj' hj hi' hi).symm
  exists_isPullback {M' N N'} i' j' hi' hj' := by
    obtain ⟨M, i, j, hi, hj, hpo⟩ := E.exists_isPushout j'.unop i'.unop hj' hi'
    exact ⟨Opposite.op M, i.op, j.op, hj, hi, hpo.flip.op⟩
  exists_isPushout {M N M'} i j hi hj := by
    obtain ⟨N', j', i', hj', hi', hpb⟩ := E.exists_isPullback j.unop i.unop hj hi
    exact ⟨Opposite.op N', j'.op, i'.op, hi', hj', hpb.flip.op⟩

@[simp, grind =]
theorem op_inflations (E : ProtoExactStructure C) : E.op.inflations = E.deflations.op :=
  rfl

@[simp, grind =]
theorem op_deflations (E : ProtoExactStructure C) : E.op.deflations = E.inflations.op :=
  rfl

theorem op_isInflation_iff (E : ProtoExactStructure C) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    E.op.IsInflation f ↔ E.IsDeflation f.unop :=
  Iff.rfl

theorem op_isDeflation_iff (E : ProtoExactStructure C) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    E.op.IsDeflation f ↔ E.IsInflation f.unop :=
  Iff.rfl

/-- Reversing a square exchanges admissible bi-Cartesian squares in `E` and `E.op` (after flipping
the transposed axes). -/
@[simp, grind =]
theorem op_isAdmissibleBicartesianSq_iff (E : ProtoExactStructure C)
    {M N M' N' : C} (i : M ⟶ N) (j : M ⟶ M') (j' : N ⟶ N') (i' : M' ⟶ N') :
    E.op.IsAdmissibleBicartesianSq j'.op i'.op i.op j.op ↔
      E.IsAdmissibleBicartesianSq i j j' i' := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact ⟨h.isDeflation_right, h.isDeflation_left, h.isInflation_bot, h.isInflation_top,
      BicartesianSq.of_isPullback_isPushout h.isPushout.unop.flip h.isPullback.unop.flip⟩
  · exact ⟨h.isDeflation_right, h.isDeflation_left, h.isInflation_bot, h.isInflation_top,
      BicartesianSq.of_isPullback_isPushout h.isPushout.flip.op h.isPullback.flip.op⟩

/-- Reversing arrows exchanges admissible conflations `X ⟶ Y ⟶ Z` in `E` with admissible
conflations `op Z ⟶ op Y ⟶ op X` in `E.op`. -/
@[simp, grind =]
theorem op_isConflation_iff (E : ProtoExactStructure C) {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z) :
    E.op.IsConflation p.op i.op ↔ E.IsConflation i p := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hpb0 : IsPullback p.op (0 : Opposite.op Z ⟶ Opposite.op (0 : C)) i.op
        (0 : Opposite.op (0 : C) ⟶ Opposite.op X) :=
      (isPullback_zero_iff_isLimit_kernelFork p.op i.op _ _ (isZero_zero C).op).mpr
        ⟨h.comp_eq_zero, ⟨h.isLimitKernelFork⟩⟩
    have hpo : IsPushout i (0 : X ⟶ 0) p (0 : 0 ⟶ Z) := by
      simpa using hpb0.unop.flip
    exact E.isConflation_of_isPushout h.isDeflation h.isInflation hpo
  · have hpb0 : IsPullback p.op (0 : Opposite.op Z ⟶ Opposite.op (0 : C)) i.op
        (0 : Opposite.op (0 : C) ⟶ Opposite.op X) := by
      simpa using h.isPushout.flip.op
    obtain ⟨h0, ⟨hk⟩⟩ := (isPullback_zero_iff_isLimit_kernelFork p.op i.op _ _
      (isZero_zero C).op).mp hpb0
    exact E.op.isConflation_of_isLimit_kernelFork h.isDeflation h.isInflation hk

end Opposite

/-! ### Induced proto-exact structures on full subcategories -/

section FullSubcategory

private lemma isZero_ι_of_isZero {C : Type u} [Category.{v} C] {P : ObjectProperty C}
    [P.ContainsZero] {Z : P.FullSubcategory} (hZ : IsZero Z) : IsZero Z.obj := by
  obtain ⟨X₀, hX₀, hPX₀⟩ := P.exists_prop_of_containsZero
  have hZ₀ : IsZero (⟨X₀, hPX₀⟩ : P.FullSubcategory) :=
    IsZero.of_full_of_faithful_of_isZero P.ι ⟨X₀, hPX₀⟩ hX₀
  exact hX₀.of_iso (P.ι.mapIso (hZ₀.iso hZ)).symm

/-- Construct `P.ContainsZero` from an explicit witness `hZero : P 0`. -/
theorem containsZero_of_prop_zero {C : Type u} [Category.{v} C] [HasZeroObject C]
    (P : ObjectProperty C) (hZero : P 0) : P.ContainsZero :=
  ⟨⟨0, isZero_zero C, hZero⟩⟩

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]

/-- An object property `P : ObjectProperty C` is **closed under admissible pullbacks and pushouts**
relative to a proto-exact structure `E` when:
1. Every cospan `(i', j')` of `(E.inflations, E.deflations)` between objects satisfying `P` admits
   an admissible pullback square in `C` whose apex satisfies `P`.
2. Every span `(i, j)` of `(E.inflations, E.deflations)` between objects satisfying `P` admits an
   admissible pushout square in `C` whose nadir satisfies `P`. -/
structure IsClosedUnderAdmissibleBicartesian (E : ProtoExactStructure C)
    (P : ObjectProperty C) : Prop where
  /-- Admissible pullback closure in `C`. -/
  exists_isPullback :
    ∀ {M' N N' : C} (i' : M' ⟶ N') (j' : N ⟶ N'),
      E.IsInflation i' → E.IsDeflation j' → P M' → P N → P N' →
      ∃ (M : C) (i : M ⟶ N) (j : M ⟶ M'),
        P M ∧ E.IsInflation i ∧ E.IsDeflation j ∧ IsPullback i j j' i'
  /-- Admissible pushout closure in `C`. -/
  exists_isPushout :
    ∀ {M N M' : C} (i : M ⟶ N) (j : M ⟶ M'),
      E.IsInflation i → E.IsDeflation j → P M → P N → P M' →
      ∃ (N' : C) (j' : N ⟶ N') (i' : M' ⟶ N'),
        P N' ∧ E.IsInflation i' ∧ E.IsDeflation j' ∧ IsPushout i j j' i'

/-- When `P : ObjectProperty C` is closed under isomorphisms, `E.IsClosedUnderAdmissibleBicartesian`
holds if and only if the vertex of *every* pullback of `(i', j') ∈ E.inflations × E.deflations` with
`P M'`, `P N`, `P N'` satisfies `P`, and dually the vertex of *every* pushout of
`(i, j) ∈ E.inflations × E.deflations` with `P M`, `P N`, `P M'` satisfies `P`. -/
theorem isClosedUnderAdmissibleBicartesian_iff_forall (E : ProtoExactStructure C)
    (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] :
    E.IsClosedUnderAdmissibleBicartesian P ↔
      (∀ {M N M' N' : C} {i : M ⟶ N} {j : M ⟶ M'} {j' : N ⟶ N'} {i' : M' ⟶ N'},
        E.IsInflation i' → E.IsDeflation j' → IsPullback i j j' i' → P M' → P N → P N' → P M) ∧
      (∀ {M N M' N' : C} {i : M ⟶ N} {j : M ⟶ M'} {j' : N ⟶ N'} {i' : M' ⟶ N'},
        E.IsInflation i → E.IsDeflation j → IsPushout i j j' i' → P M → P N → P M' → P N') := by
  refine ⟨fun hP ↦ ⟨fun hi' hj' hpb hM' hN hN' ↦ ?_, fun hi hj hpo hM hN hM' ↦ ?_⟩,
    fun ⟨hpbAll, hpoAll⟩ ↦ ⟨fun i' j' hi' hj' hM' hN hN' ↦ ?_, fun i j hi hj hM hN hM' ↦ ?_⟩⟩
  · obtain ⟨M₀, i₀, j₀, hM₀, _, _, hpb₀⟩ := hP.exists_isPullback _ _ hi' hj' hM' hN hN'
    exact P.prop_of_iso (hpb₀.isoIsPullback _ _ hpb) hM₀
  · obtain ⟨N₀, j₀, i₀, hN₀, _, _, hpo₀⟩ := hP.exists_isPushout _ _ hi hj hM hN hM'
    exact P.prop_of_iso (hpo₀.isoIsPushout _ _ hpo) hN₀
  · obtain ⟨M, i, j, hi, hj, hpb⟩ := E.exists_isPullback i' j' hi' hj'
    exact ⟨M, i, j, hpbAll hi' hj' hpb hM' hN hN', hi, hj, hpb⟩
  · obtain ⟨N', j', i', hi', hj', hpo⟩ := E.exists_isPushout i j hi hj
    exact ⟨N', j', i', hpoAll hi hj hpo hM hN hM', hi', hj', hpo⟩

/-- Pullback squares over `(i', j') ∈ inflations × deflations` in `P.FullSubcategory` are preserved
and reflected by `P.ι`. -/
theorem isPullback_fullSubcategory_iff (E : ProtoExactStructure C) (P : ObjectProperty C)
    (hP : E.IsClosedUnderAdmissibleBicartesian P)
    {M N M' N' : P.FullSubcategory} {i : M ⟶ N} {j : M ⟶ M'} {j' : N ⟶ N'} {i' : M' ⟶ N'}
    (hi' : E.IsInflation i'.hom) (hj' : E.IsDeflation j'.hom) :
    IsPullback i j j' i' ↔ IsPullback i.hom j.hom j'.hom i'.hom := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨M₀, i₀, j₀, hM₀, _, _, hpb₀⟩ :=
      hP.exists_isPullback i'.hom j'.hom hi' hj' M'.property N.property N'.property
    have hsub₀ : IsPullback (P.homMk i₀ : (⟨M₀, hM₀⟩ : P.FullSubcategory) ⟶ N)
        (P.homMk j₀ : (⟨M₀, hM₀⟩ : P.FullSubcategory) ⟶ M') j' i' :=
      IsPullback.mk' (P.hom_ext hpb₀.w)
        (fun _ _ _ h₁ h₂ ↦ P.hom_ext (hpb₀.hom_ext (congrArg InducedCategory.Hom.hom h₁)
          (congrArg InducedCategory.Hom.hom h₂)))
        (fun _ a b hab ↦
          let ⟨l, hl₁, hl₂⟩ := hpb₀.exists_lift a.hom b.hom (congrArg InducedCategory.Hom.hom hab)
          ⟨P.homMk l, P.hom_ext hl₁, P.hom_ext hl₂⟩)
    let e := h.isoIsPullback N M' hsub₀
    have hf₁ : e.hom.hom ≫ i₀ = i.hom :=
      congrArg InducedCategory.Hom.hom (h.isoIsPullback_hom_fst N M' hsub₀)
    have hf₂ : e.hom.hom ≫ j₀ = j.hom :=
      congrArg InducedCategory.Hom.hom (h.isoIsPullback_hom_snd N M' hsub₀)
    exact hpb₀.of_iso' (P.ι.mapIso e) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simpa using hf₁) (by simpa using hf₂) (by simp) (by simp)
  · exact IsPullback.mk' (P.hom_ext h.w)
      (fun _ _ _ h₁ h₂ ↦ P.hom_ext (h.hom_ext (congrArg InducedCategory.Hom.hom h₁)
        (congrArg InducedCategory.Hom.hom h₂)))
      (fun _ a b hab ↦
        let ⟨l, hl₁, hl₂⟩ := h.exists_lift a.hom b.hom (congrArg InducedCategory.Hom.hom hab)
        ⟨P.homMk l, P.hom_ext hl₁, P.hom_ext hl₂⟩)

/-- Pushout squares under `(i, j) ∈ inflations × deflations` in `P.FullSubcategory` are preserved
and reflected by `P.ι`. -/
theorem isPushout_fullSubcategory_iff (E : ProtoExactStructure C) (P : ObjectProperty C)
    (hP : E.IsClosedUnderAdmissibleBicartesian P)
    {M N M' N' : P.FullSubcategory} {i : M ⟶ N} {j : M ⟶ M'} {j' : N ⟶ N'} {i' : M' ⟶ N'}
    (hi : E.IsInflation i.hom) (hj : E.IsDeflation j.hom) :
    IsPushout i j j' i' ↔ IsPushout i.hom j.hom j'.hom i'.hom := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨N₀, j₀, i₀, hN₀, _, _, hpo₀⟩ :=
      hP.exists_isPushout i.hom j.hom hi hj M.property N.property M'.property
    have hsub₀ : IsPushout i j
        (P.homMk j₀ : N ⟶ (⟨N₀, hN₀⟩ : P.FullSubcategory))
        (P.homMk i₀ : M' ⟶ (⟨N₀, hN₀⟩ : P.FullSubcategory)) :=
      IsPushout.mk' (P.hom_ext hpo₀.w)
        (fun _ _ _ h₁ h₂ ↦ P.hom_ext (hpo₀.hom_ext (congrArg InducedCategory.Hom.hom h₁)
          (congrArg InducedCategory.Hom.hom h₂)))
        (fun _ a b hab ↦
          let ⟨d, hd₁, hd₂⟩ := hpo₀.exists_desc a.hom b.hom (congrArg InducedCategory.Hom.hom hab)
          ⟨P.homMk d, P.hom_ext hd₁, P.hom_ext hd₂⟩)
    let e := hsub₀.isoIsPushout N M' h
    have hf₁ : j₀ ≫ e.hom.hom = j'.hom :=
      congrArg InducedCategory.Hom.hom (hsub₀.inl_isoIsPushout_hom N M' h)
    have hf₂ : i₀ ≫ e.hom.hom = i'.hom :=
      congrArg InducedCategory.Hom.hom (hsub₀.inr_isoIsPushout_hom N M' h)
    exact hpo₀.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (P.ι.mapIso e)
      (by simp) (by simp) (by simpa using hf₁) (by simpa using hf₂)
  · exact IsPushout.mk' (P.hom_ext h.w)
      (fun _ _ _ h₁ h₂ ↦ P.hom_ext (h.hom_ext (congrArg InducedCategory.Hom.hom h₁)
        (congrArg InducedCategory.Hom.hom h₂)))
      (fun _ a b hab ↦
        let ⟨d, hd₁, hd₂⟩ := h.exists_desc a.hom b.hom (congrArg InducedCategory.Hom.hom hab)
        ⟨P.homMk d, P.hom_ext hd₁, P.hom_ext hd₂⟩)

/-- **Induced proto-exact structure on a full subcategory**: if `P : ObjectProperty C` contains a
zero object (`[P.ContainsZero]`) and is closed under admissible pullbacks and pushouts, then
`P.FullSubcategory` inherits a proto-exact structure by restricting `E.inflations` and
`E.deflations` along `P.ι`. -/
def fullSubcategory (E : ProtoExactStructure C) (P : ObjectProperty C) [P.ContainsZero]
    (hP : E.IsClosedUnderAdmissibleBicartesian P) : ProtoExactStructure P.FullSubcategory where
  inflations := E.inflations.inverseImage P.ι
  deflations := E.deflations.inverseImage P.ι
  zero_to_mem_inflations f hZ := by exact E.zero_to_mem_inflations f.hom (isZero_ι_of_isZero hZ)
  to_zero_mem_deflations f hZ := by exact E.to_zero_mem_deflations f.hom (isZero_ι_of_isZero hZ)
  of_isIso_mem_inflations f _ := by exact E.of_isIso_mem_inflations f.hom
  of_isIso_mem_deflations f _ := by exact E.of_isIso_mem_deflations f.hom
  isPullback_iff_isPushout {M N M' N' i j j' i'} hi hi' hj hj' := by
    have hi'_hom : E.IsInflation i'.hom := hi'
    have hj'_hom : E.IsDeflation j'.hom := hj'
    have hi_hom : E.IsInflation i.hom := hi
    have hj_hom : E.IsDeflation j.hom := hj
    rw [E.isPullback_fullSubcategory_iff P hP hi'_hom hj'_hom,
      E.isPushout_fullSubcategory_iff P hP hi_hom hj_hom]
    exact E.isPullback_iff_isPushout hi_hom hi'_hom hj_hom hj'_hom
  exists_isPullback {M' N N'} i' j' hi' hj' := by
    obtain ⟨M, i, j, hM, hi, hj, hpb⟩ :=
      hP.exists_isPullback i'.hom j'.hom hi' hj' M'.property N.property N'.property
    exact ⟨⟨M, hM⟩, P.homMk i, P.homMk j, hi, hj,
      (E.isPullback_fullSubcategory_iff P hP hi' hj').mpr hpb⟩
  exists_isPushout {M N M'} i j hi hj := by
    obtain ⟨N', j', i', hN', hi', hj', hpo⟩ :=
      hP.exists_isPushout i.hom j.hom hi hj M.property N.property M'.property
    exact ⟨⟨N', hN'⟩, P.homMk j', P.homMk i', hi', hj',
      (E.isPushout_fullSubcategory_iff P hP hi hj).mpr hpo⟩

@[simp, grind =]
theorem fullSubcategory_inflations (E : ProtoExactStructure C) (P : ObjectProperty C)
    [P.ContainsZero] (hP : E.IsClosedUnderAdmissibleBicartesian P) :
    (E.fullSubcategory P hP).inflations = E.inflations.inverseImage P.ι :=
  rfl

@[simp, grind =]
theorem fullSubcategory_deflations (E : ProtoExactStructure C) (P : ObjectProperty C)
    [P.ContainsZero] (hP : E.IsClosedUnderAdmissibleBicartesian P) :
    (E.fullSubcategory P hP).deflations = E.deflations.inverseImage P.ι :=
  rfl

theorem fullSubcategory_isInflation_iff (E : ProtoExactStructure C) (P : ObjectProperty C)
    [P.ContainsZero] (hP : E.IsClosedUnderAdmissibleBicartesian P)
    {X Y : P.FullSubcategory} (i : X ⟶ Y) :
    (E.fullSubcategory P hP).IsInflation i ↔ E.IsInflation i.hom :=
  Iff.rfl

theorem fullSubcategory_isDeflation_iff (E : ProtoExactStructure C) (P : ObjectProperty C)
    [P.ContainsZero] (hP : E.IsClosedUnderAdmissibleBicartesian P)
    {Y Z : P.FullSubcategory} (p : Y ⟶ Z) :
    (E.fullSubcategory P hP).IsDeflation p ↔ E.IsDeflation p.hom :=
  Iff.rfl

/-- Admissible bi-Cartesian squares in `E.fullSubcategory P hP` are preserved and reflected by the
inclusion `P.ι`. -/
@[simp, grind =]
theorem isAdmissibleBicartesianSq_fullSubcategory_iff (E : ProtoExactStructure C)
    (P : ObjectProperty C) [P.ContainsZero] (hP : E.IsClosedUnderAdmissibleBicartesian P)
    {M N M' N' : P.FullSubcategory} (i : M ⟶ N) (j : M ⟶ M') (j' : N ⟶ N') (i' : M' ⟶ N') :
    (E.fullSubcategory P hP).IsAdmissibleBicartesianSq i j j' i' ↔
      E.IsAdmissibleBicartesianSq i.hom j.hom j'.hom i'.hom := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact ⟨h.isInflation_top, h.isInflation_bot, h.isDeflation_left, h.isDeflation_right,
      BicartesianSq.of_isPullback_isPushout
        ((E.isPullback_fullSubcategory_iff P hP h.isInflation_bot h.isDeflation_right).mp
          h.isPullback)
        ((E.isPushout_fullSubcategory_iff P hP h.isInflation_top h.isDeflation_left).mp
          h.isPushout)⟩
  · exact ⟨h.isInflation_top, h.isInflation_bot, h.isDeflation_left, h.isDeflation_right,
      BicartesianSq.of_isPullback_isPushout
        ((E.isPullback_fullSubcategory_iff P hP h.isInflation_bot h.isDeflation_right).mpr
          h.isPullback)
        ((E.isPushout_fullSubcategory_iff P hP h.isInflation_top h.isDeflation_left).mpr
          h.isPushout)⟩

/-- Admissible conflations in `E.fullSubcategory P hP` are preserved and reflected by the inclusion
`P.ι`. -/
@[simp, grind =]
theorem isConflation_fullSubcategory_iff (E : ProtoExactStructure C)
    (P : ObjectProperty C) [P.ContainsZero] (hP : E.IsClosedUnderAdmissibleBicartesian P)
    {X Y Z : P.FullSubcategory} (i : X ⟶ Y) (p : Y ⟶ Z) :
    (E.fullSubcategory P hP).IsConflation i p ↔ E.IsConflation i.hom p.hom := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hZ₀ : IsZero (0 : P.FullSubcategory).obj := isZero_ι_of_isZero (isZero_zero _)
    have hpbC : IsPullback i.hom (0 : X.obj ⟶ (0 : P.FullSubcategory).obj)
        p.hom (0 : (0 : P.FullSubcategory).obj ⟶ Z.obj) :=
      (E.isPullback_fullSubcategory_iff P hP
        (E.zero_to_mem_inflations _ hZ₀) h.isDeflation).mp h.isPullback
    obtain ⟨h0, ⟨hk⟩⟩ := (isPullback_zero_iff_isLimit_kernelFork i.hom p.hom _ _ hZ₀).mp hpbC
    exact E.isConflation_of_isLimit_kernelFork h.isInflation h.isDeflation hk
  · have hZ₀ : IsZero (0 : P.FullSubcategory).obj := isZero_ι_of_isZero (isZero_zero _)
    have hpbC : IsPullback i.hom (0 : X.obj ⟶ (0 : P.FullSubcategory).obj)
        p.hom (0 : (0 : P.FullSubcategory).obj ⟶ Z.obj) :=
      (isPullback_zero_iff_isLimit_kernelFork i.hom p.hom _ _ hZ₀).mpr
        ⟨h.comp_eq_zero, ⟨h.isLimitKernelFork⟩⟩
    have hpbSub : IsPullback i (0 : X ⟶ 0) p (0 : 0 ⟶ Z) :=
      (E.isPullback_fullSubcategory_iff P hP
        (E.zero_to_mem_inflations _ hZ₀) h.isDeflation).mpr hpbC
    exact (E.fullSubcategory P hP).isConflation_of_isPullback h.isInflation h.isDeflation hpbSub

/-- **Subobject–quotient closure criterion**: if `P : ObjectProperty C` is closed under sources of
`E`-inflations (`E.IsInflation i → P Y → P X`) and targets of `E`-deflations
(`E.IsDeflation p → P X → P Y`), then `P` is closed under admissible pullbacks and pushouts. -/
theorem isClosedUnderAdmissibleBicartesian_of_subobject_quotient (E : ProtoExactStructure C)
    (P : ObjectProperty C)
    (hSub : ∀ {X Y : C} (i : X ⟶ Y), E.IsInflation i → P Y → P X)
    (hQuot : ∀ {X Y : C} (p : X ⟶ Y), E.IsDeflation p → P X → P Y) :
    E.IsClosedUnderAdmissibleBicartesian P where
  exists_isPullback i' j' hi' hj' _ hN _ := by
    obtain ⟨M, i, j, hi, hj, hpb⟩ := E.exists_isPullback i' j' hi' hj'
    exact ⟨M, i, j, hSub i hi hN, hi, hj, hpb⟩
  exists_isPushout i j hi hj _ hN _ := by
    obtain ⟨N', j', i', hi', hj', hpo⟩ := E.exists_isPushout i j hi hj
    exact ⟨N', j', i', hQuot j' hj' hN, hi', hj', hpo⟩

/-- **Ergonomic full-subcategory constructor**: if `P : ObjectProperty C` contains a zero object
(`[P.ContainsZero]`), is closed under sources of `E`-inflations (`E.IsInflation i → P Y → P X`),
and is closed under targets of `E`-deflations (`E.IsDeflation p → P X → P Y`), then
`P.FullSubcategory` carries an induced proto-exact structure. -/
def fullSubcategoryOfSubobjectQuotient (E : ProtoExactStructure C)
    (P : ObjectProperty C) [P.ContainsZero]
    (hSub : ∀ {X Y : C} (i : X ⟶ Y), E.IsInflation i → P Y → P X)
    (hQuot : ∀ {X Y : C} (p : X ⟶ Y), E.IsDeflation p → P X → P Y) :
    ProtoExactStructure P.FullSubcategory :=
  E.fullSubcategory P (E.isClosedUnderAdmissibleBicartesian_of_subobject_quotient P hSub hQuot)

@[simp, grind =]
theorem fullSubcategoryOfSubobjectQuotient_inflations (E : ProtoExactStructure C)
    (P : ObjectProperty C) [P.ContainsZero]
    (hSub : ∀ {X Y : C} (i : X ⟶ Y), E.IsInflation i → P Y → P X)
    (hQuot : ∀ {X Y : C} (p : X ⟶ Y), E.IsDeflation p → P X → P Y) :
    (E.fullSubcategoryOfSubobjectQuotient P hSub hQuot).inflations =
      E.inflations.inverseImage P.ι :=
  rfl

@[simp, grind =]
theorem fullSubcategoryOfSubobjectQuotient_deflations (E : ProtoExactStructure C)
    (P : ObjectProperty C) [P.ContainsZero]
    (hSub : ∀ {X Y : C} (i : X ⟶ Y), E.IsInflation i → P Y → P X)
    (hQuot : ∀ {X Y : C} (p : X ⟶ Y), E.IsDeflation p → P X → P Y) :
    (E.fullSubcategoryOfSubobjectQuotient P hSub hQuot).deflations =
      E.deflations.inverseImage P.ι :=
  rfl

theorem fullSubcategoryOfSubobjectQuotient_isInflation_iff (E : ProtoExactStructure C)
    (P : ObjectProperty C) [P.ContainsZero]
    (hSub : ∀ {X Y : C} (i : X ⟶ Y), E.IsInflation i → P Y → P X)
    (hQuot : ∀ {X Y : C} (p : X ⟶ Y), E.IsDeflation p → P X → P Y)
    {X Y : P.FullSubcategory} (i : X ⟶ Y) :
    (E.fullSubcategoryOfSubobjectQuotient P hSub hQuot).IsInflation i ↔
      E.IsInflation i.hom :=
  Iff.rfl

theorem fullSubcategoryOfSubobjectQuotient_isDeflation_iff (E : ProtoExactStructure C)
    (P : ObjectProperty C) [P.ContainsZero]
    (hSub : ∀ {X Y : C} (i : X ⟶ Y), E.IsInflation i → P Y → P X)
    (hQuot : ∀ {X Y : C} (p : X ⟶ Y), E.IsDeflation p → P X → P Y)
    {Y Z : P.FullSubcategory} (p : Y ⟶ Z) :
    (E.fullSubcategoryOfSubobjectQuotient P hSub hQuot).IsDeflation p ↔
      E.IsDeflation p.hom :=
  Iff.rfl

@[simp, grind =]
theorem isConflation_fullSubcategoryOfSubobjectQuotient_iff (E : ProtoExactStructure C)
    (P : ObjectProperty C) [P.ContainsZero]
    (hSub : ∀ {X Y : C} (i : X ⟶ Y), E.IsInflation i → P Y → P X)
    (hQuot : ∀ {X Y : C} (p : X ⟶ Y), E.IsDeflation p → P X → P Y)
    {X Y Z : P.FullSubcategory} (i : X ⟶ Y) (p : Y ⟶ Z) :
    (E.fullSubcategoryOfSubobjectQuotient P hSub hQuot).IsConflation i p ↔
      E.IsConflation i.hom p.hom :=
  E.isConflation_fullSubcategory_iff P
    (E.isClosedUnderAdmissibleBicartesian_of_subobject_quotient P hSub hQuot) i p

end FullSubcategory

/-! ### Base non-vacuity sanity check on the discrete zero category `Discrete PUnit` -/

section DiscretePUnit

/-- The discrete one-object category `Discrete PUnit` has canonical zero morphisms. -/
scoped instance instHasZeroMorphismsDiscretePUnit : HasZeroMorphisms (Discrete PUnit.{u + 1}) where
  zero _ _ := ⟨⟨Subsingleton.elim _ _⟩⟩
  zero_comp _ {_ _} _ := Subsingleton.elim _ _
  comp_zero {_ _} _ _ := Subsingleton.elim _ _

/-- Base sanity check: the discrete zero category `Discrete PUnit` carries a canonical proto-exact
structure in which every morphism is both an inflation and a deflation. -/
def discretePUnit : ProtoExactStructure (Discrete PUnit.{u + 1}) where
  inflations := ⊤
  deflations := ⊤
  zero_to_mem_inflations _ _ := trivial
  to_zero_mem_deflations _ _ := trivial
  of_isIso_mem_inflations _ _ := trivial
  of_isIso_mem_deflations _ _ := trivial
  isPullback_iff_isPushout _ _ _ _ :=
    ⟨fun _ ↦ IsPushout.of_horiz_isIso ⟨Subsingleton.elim _ _⟩,
      fun _ ↦ IsPullback.of_horiz_isIso ⟨Subsingleton.elim _ _⟩⟩
  exists_isPullback {_ N _} _ _ _ _ :=
    ⟨N, 𝟙 N, ⟨Subsingleton.elim _ _⟩, trivial, trivial,
      IsPullback.of_horiz_isIso ⟨Subsingleton.elim _ _⟩⟩
  exists_isPushout {_ N _} _ _ _ _ :=
    ⟨N, 𝟙 N, ⟨Subsingleton.elim _ _⟩, trivial, trivial,
      IsPushout.of_horiz_isIso ⟨Subsingleton.elim _ _⟩⟩

/-- On `Discrete PUnit`, the identity morphism forms an admissible conflation with itself. -/
theorem isConflation_id_discretePUnit (X : Discrete PUnit.{u + 1}) :
    discretePUnit.IsConflation (𝟙 X) (𝟙 X) :=
  discretePUnit.isConflation_of_isPullback trivial trivial
    (IsPullback.of_horiz_isIso ⟨Subsingleton.elim _ _⟩)

end DiscretePUnit

end ProtoExactStructure

end CategoryTheory
