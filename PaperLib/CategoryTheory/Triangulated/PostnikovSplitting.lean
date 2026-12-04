/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Basic

import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.ChromaticPeriodicity.Completion
import Mathlib.Algebra.Category.ModuleCat.Projective
import TauCeti.Algebra.Homology.DerivedCategory.ProjectiveResolution
import TauCeti.CategoryTheory.Triangulated.LiftingObstruction
import TauCeti.LinearAlgebra.FreeModule.PID

/-!
# Postnikov Truncations and Splitting in Triangulated Categories

This module develops homological-convention Postnikov and Whitehead truncations, the Postnikov
fiber–cofiber triangle, and degreewise Postnikov splitting criteria for a `t`-structure `t` on a
pretriangulated or triangulated category `C`, together with concrete split and non-split examples
and a hereditary splitting theorem on derived categories of modules.

In Mathlib's cohomological indexing for `t : TStructure C`, shifting by `(1 : ℤ)` sends `t.le n` to
`t.le (n - 1)`, so homological degrees `n` correspond to cohomological degrees `-n`: an object is
homologically concentrated in `[a, ∞)` when `t.IsLE X (-a)` holds, and in `(-∞, b]` when
`t.IsGE X (-b)` holds.

## Main definitions

* `CategoryTheory.Triangulated.TStructure.homTruncGE`,
  `CategoryTheory.Triangulated.TStructure.homTruncGEι`: homological `≥ a` Whitehead cover functor
  `t.truncLE (-a)` and canonical counit `t.homTruncGE a ⟶ 𝟭 C`.
* `CategoryTheory.Triangulated.TStructure.homTruncLE`,
  `CategoryTheory.Triangulated.TStructure.homTruncLEπ`: homological `≤ b` Postnikov truncation
  functor `t.truncGE (-b)` and canonical unit `𝟭 C ⟶ t.homTruncLE b`.
* `CategoryTheory.Triangulated.TStructure.homTruncIcc`: interval truncation functor
  `t.homTruncGE a ⋙ t.homTruncLE b`.
* `CategoryTheory.Triangulated.TStructure.postnikovConnecting`,
  `CategoryTheory.Triangulated.TStructure.postnikovTriangle`: Postnikov connecting morphism and
  distinguished Postnikov triangle at homological degree `m`.
* `CategoryTheory.Triangulated.TStructure.IsSplitAt`: predicate asserting that
  `(t.homTruncLEπ m).app X` admits a section.
* `CategoryTheory.Triangulated.TStructure.derivedIntBiprodWitness`,
  `CategoryTheory.Triangulated.TStructure.zmodFourDoubleSingleMap`,
  `CategoryTheory.Triangulated.TStructure.zmodFourConeComplex`,
  `CategoryTheory.Triangulated.TStructure.derivedZModFourConeWitness`: concrete split and non-split
  derived-category examples over `ℤ` and `ZMod 4`.

## Main results

* `CategoryTheory.Triangulated.TStructure.postnikovTriangle_distinguished`,
  `CategoryTheory.Triangulated.TStructure.postnikovConnecting_naturality`: distinguishedness and
  naturality of the homological Postnikov triangle.
* `CategoryTheory.Triangulated.TStructure.isSplitAt_tfae`,
  `CategoryTheory.Triangulated.TStructure.isSplitAt_iff_postnikovConnecting_eq_zero`,
  `CategoryTheory.Triangulated.TStructure.isSplitAt_iff_exists_retraction`,
  `CategoryTheory.Triangulated.TStructure.isSplitAt_iff_exists_biprodIso`,
  `CategoryTheory.Triangulated.TStructure.isSplitAt_biprod_of_isGE_of_isLE`: four-way
  characterization of Postnikov splitting and splitting of separated biproducts.
* `CategoryTheory.Triangulated.TStructure.isSplitAt_of_iso`,
  `CategoryTheory.Triangulated.TStructure.isSplitAt_iff_of_iso`,
  `CategoryTheory.Triangulated.TStructure.isSplitAt_of_retract`,
  `CategoryTheory.Triangulated.TStructure.isSplitAt_homTruncGE_of_isSplitAt`,
  `CategoryTheory.Triangulated.TStructure.isSplitAt_of_commTrunc`,
  `CategoryTheory.Triangulated.TStructure.mor₁_eq_zero_of_isSplitEpi_mor₃`: permanence under
  isomorphisms, retracts, connected covers, and truncation-commuting functors.
* `CategoryTheory.Triangulated.TStructure.hom_postcomp_injective_of_distTriang`,
  `CategoryTheory.Triangulated.TStructure.isSplitAt_iff_forall_completion`,
  `CategoryTheory.Triangulated.TStructure.isSplitAt_of_factor_section`,
  `CategoryTheory.Triangulated.TStructure.isSplitAt_iff_factor_section`: completion-family
  detection and fiber-section factorization criteria.
* `CategoryTheory.Triangulated.TStructure.isSplitAt_one_derivedIntBiprodWitness`,
  `CategoryTheory.Triangulated.TStructure.isSplitAt_derivedCategory_int_of_bounded`,
  `CategoryTheory.Triangulated.TStructure.not_isSplitAt_zero_derivedZModFourConeWitness`: positive
  and hereditary splitting over `ℤ`, and non-splitting over `ZMod 4`.

## References

* A. A. Beilinson, J. Bernstein, P. Deligne, and O. Gabber, *Analyse et topologie sur les espaces
  singuliers. I : Faisceaux pervers*, Astérisque **100** (2018), Société Mathématique de France.
* Amnon Neeman, *Triangulated Categories*, Princeton University Press (2001),
  doi:10.1515/9781400837212.
* Masaki Kashiwara and Pierre Schapira, *Categories and Sheaves*, Springer (2005),
  doi:10.1007/3-540-27950-4.
* Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press (1994),
  doi:10.1017/cbo9781139644136.

## Tags

triangulated category, t-structure, Postnikov truncation, Whitehead cover, derived category
-/

public section

universe w v v' u u'

namespace CategoryTheory.Triangulated.TStructure

open Category Limits Preadditive Pretriangulated ZeroObject

/-! ### 1. Homological-convention Postnikov and Whitehead truncations -/

section Truncations

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)

/-- Homological `≥ a` Whitehead cover functor $X \mapsto X[a, \infty)$, defined in cohomological
`t`-structure indexing as `t.truncLE (-a)`. -/
@[expose] noncomputable def homTruncGE (a : ℤ) : C ⥤ C := t.truncLE (-a)

/-- Definitional unfolding of `homTruncGE`. -/
theorem homTruncGE_def (a : ℤ) : t.homTruncGE a = t.truncLE (-a) := rfl

/-- `t.homTruncGE a` is an additive endofunctor for every `a : ℤ`. -/
instance instAdditiveHomTruncGE (a : ℤ) : (t.homTruncGE a).Additive := by
  rw [homTruncGE_def]; infer_instance

/-- Canonical counit natural transformation `t.homTruncGE a ⟶ 𝟭 C` ($X[a, \infty) \to X$). -/
@[expose] noncomputable def homTruncGEι (a : ℤ) : t.homTruncGE a ⟶ 𝟭 C := t.truncLEι (-a)

/-- Definitional unfolding of `homTruncGEι`. -/
theorem homTruncGEι_def (a : ℤ) : t.homTruncGEι a = t.truncLEι (-a) := rfl

/-- Naturality of `homTruncGEι`. -/
@[reassoc]
theorem homTruncGEι_naturality (a : ℤ) {X Y : C} (f : X ⟶ Y) :
    (t.homTruncGE a).map f ≫ (t.homTruncGEι a).app Y = (t.homTruncGEι a).app X ≫ f :=
  (t.homTruncGEι a).naturality f

/-- Every Whitehead cover `(t.homTruncGE a).obj X` lies in `t.le (-a)` (homological degrees
`≥ a`). -/
theorem isLE_homTruncGE (a : ℤ) (X : C) : t.IsLE ((t.homTruncGE a).obj X) (-a) := by
  rw [homTruncGE_def]; infer_instance

/-- Typeclass instance placing `(t.homTruncGE a).obj X` in `t.le (-a)`. -/
instance instIsLEHomTruncGE (a : ℤ) (X : C) : t.IsLE ((t.homTruncGE a).obj X) (-a) :=
  t.isLE_homTruncGE a X

/-- `(t.homTruncGEι a).app X` is an isomorphism whenever `t.IsLE X (-a)`. -/
instance instIsIsoHomTruncGEιApp (a : ℤ) (X : C) [t.IsLE X (-a)] :
    IsIso ((t.homTruncGEι a).app X) := by
  change IsIso ((t.truncLEι (-a)).app X); infer_instance

/-- Homological `≤ b` Postnikov truncation functor $X \mapsto X(-\infty, b]$, defined in
cohomological `t`-structure indexing as `t.truncGE (-b)`. -/
@[expose] noncomputable def homTruncLE (b : ℤ) : C ⥤ C := t.truncGE (-b)

/-- Definitional unfolding of `homTruncLE`. -/
theorem homTruncLE_def (b : ℤ) : t.homTruncLE b = t.truncGE (-b) := rfl

/-- `t.homTruncLE b` is an additive endofunctor for every `b : ℤ`. -/
instance instAdditiveHomTruncLE (b : ℤ) : (t.homTruncLE b).Additive := by
  rw [homTruncLE_def]; infer_instance

/-- Canonical unit natural transformation `𝟭 C ⟶ t.homTruncLE b` ($X \to X(-\infty, b]$). -/
@[expose] noncomputable def homTruncLEπ (b : ℤ) : 𝟭 C ⟶ t.homTruncLE b := t.truncGEπ (-b)

/-- Definitional unfolding of `homTruncLEπ`. -/
theorem homTruncLEπ_def (b : ℤ) : t.homTruncLEπ b = t.truncGEπ (-b) := rfl

/-- Naturality of `homTruncLEπ`. -/
@[reassoc]
theorem homTruncLEπ_naturality (b : ℤ) {X Y : C} (f : X ⟶ Y) :
    f ≫ (t.homTruncLEπ b).app Y = (t.homTruncLEπ b).app X ≫ (t.homTruncLE b).map f :=
  (t.homTruncLEπ b).naturality f

/-- Every Postnikov truncation `(t.homTruncLE b).obj X` lies in `t.ge (-b)` (homological degrees
`≤ b`). -/
theorem isGE_homTruncLE (b : ℤ) (X : C) : t.IsGE ((t.homTruncLE b).obj X) (-b) := by
  rw [homTruncLE_def]; infer_instance

/-- Typeclass instance placing `(t.homTruncLE b).obj X` in `t.ge (-b)`. -/
instance instIsGEHomTruncLE (b : ℤ) (X : C) : t.IsGE ((t.homTruncLE b).obj X) (-b) :=
  t.isGE_homTruncLE b X

/-- `(t.homTruncLEπ b).app X` is an isomorphism whenever `t.IsGE X (-b)`. -/
instance instIsIsoHomTruncLEπApp (b : ℤ) (X : C) [t.IsGE X (-b)] :
    IsIso ((t.homTruncLEπ b).app X) := by
  change IsIso ((t.truncGEπ (-b)).app X); infer_instance

/-- Interval Postnikov–Whitehead truncation functor $X \mapsto X[a, b]$, defined as
`t.homTruncGE a ⋙ t.homTruncLE b`. -/
@[expose] noncomputable def homTruncIcc (a b : ℤ) : C ⥤ C := t.homTruncGE a ⋙ t.homTruncLE b

/-- Definitional unfolding of `homTruncIcc`. -/
theorem homTruncIcc_def (a b : ℤ) : t.homTruncIcc a b = t.homTruncGE a ⋙ t.homTruncLE b := rfl

/-- `t.homTruncIcc a b` is an additive endofunctor for all `a b : ℤ`. -/
instance instAdditiveHomTruncIcc (a b : ℤ) : (t.homTruncIcc a b).Additive := by
  rw [homTruncIcc_def]; infer_instance

/-- Every interval truncation `(t.homTruncIcc a b).obj X` lies in `t.ge (-b)`. -/
instance instIsGEHomTruncIcc (a b : ℤ) (X : C) : t.IsGE ((t.homTruncIcc a b).obj X) (-b) := by
  rw [homTruncIcc_def, Functor.comp_obj]; infer_instance

/-- Connecting morphism `(t.homTruncLE m).obj X ⟶ ((t.homTruncGE (m + 1)).obj X)⟦1⟧` of the
homological Postnikov tower at degree `m`, built from `t.truncGEδLE (-(m + 1)) (-m)`. -/
@[expose] noncomputable def postnikovConnecting (m : ℤ) (X : C) :
    (t.homTruncLE m).obj X ⟶ ((t.homTruncGE (m + 1)).obj X)⟦(1 : ℤ)⟧ :=
  (t.truncGEδLE (-(m + 1)) (-m) (by lia)).app X

/-- Definitional unfolding of `postnikovConnecting`. -/
theorem postnikovConnecting_def (m : ℤ) (X : C) :
    t.postnikovConnecting m X = (t.truncGEδLE (-(m + 1)) (-m) (by lia)).app X := rfl

/-- Naturality of `postnikovConnecting` with respect to any morphism `f : X ⟶ Y`. -/
@[reassoc]
theorem postnikovConnecting_naturality (m : ℤ) {X Y : C} (f : X ⟶ Y) :
    (t.homTruncLE m).map f ≫ t.postnikovConnecting m Y =
      t.postnikovConnecting m X ≫ ((t.homTruncGE (m + 1)).map f)⟦(1 : ℤ)⟧' :=
  (t.truncGEδLE (-(m + 1)) (-m) (by lia)).naturality f

/-- The homological Postnikov triangle
`(t.homTruncGE (m + 1)).obj X ⟶ X ⟶ (t.homTruncLE m).obj X ⟶ ((t.homTruncGE (m + 1)).obj X)⟦1⟧`
at degree `m`, built explicitly with vertices `(t.homTruncGE (m + 1)).obj X`, `X`, and
`(t.homTruncLE m).obj X` so it coincides definitionally with `t.triangleLEGE (-(m + 1)) (-m)`
(and canonically with `t.triangleLTGE X (-m)`). -/
@[expose] noncomputable def postnikovTriangle (m : ℤ) (X : C) : Triangle C :=
  Triangle.mk ((t.homTruncGEι (m + 1)).app X) ((t.homTruncLEπ m).app X)
    (t.postnikovConnecting m X)

/-- Definitional equality between `postnikovTriangle` and `t.triangleLEGE (-(m + 1)) (-m)`. -/
theorem postnikovTriangle_def (m : ℤ) (X : C) :
    t.postnikovTriangle m X = (t.triangleLEGE (-(m + 1)) (-m) (by lia)).obj X := rfl

@[simp] lemma postnikovTriangle_obj₁ (m : ℤ) (X : C) :
    (t.postnikovTriangle m X).obj₁ = (t.homTruncGE (m + 1)).obj X := rfl

@[simp] lemma postnikovTriangle_obj₂ (m : ℤ) (X : C) :
    (t.postnikovTriangle m X).obj₂ = X := rfl

@[simp] lemma postnikovTriangle_obj₃ (m : ℤ) (X : C) :
    (t.postnikovTriangle m X).obj₃ = (t.homTruncLE m).obj X := rfl

@[simp] lemma postnikovTriangle_mor₁ (m : ℤ) (X : C) :
    (t.postnikovTriangle m X).mor₁ = (t.homTruncGEι (m + 1)).app X := rfl

@[simp] lemma postnikovTriangle_mor₂ (m : ℤ) (X : C) :
    (t.postnikovTriangle m X).mor₂ = (t.homTruncLEπ m).app X := rfl

@[simp] lemma postnikovTriangle_mor₃ (m : ℤ) (X : C) :
    (t.postnikovTriangle m X).mor₃ = t.postnikovConnecting m X := rfl

/-- The Postnikov triangle `t.postnikovTriangle m X` is distinguished for every `m : ℤ` and
`X : C`. -/
theorem postnikovTriangle_distinguished (m : ℤ) (X : C) :
    t.postnikovTriangle m X ∈ distTriang C :=
  t.triangleLEGE_distinguished (-(m + 1)) (-m) (by lia) X

@[reassoc (attr := simp)]
theorem homTruncGEι_comp_homTruncLEπ_app (m : ℤ) (X : C) :
    (t.homTruncGEι (m + 1)).app X ≫ (t.homTruncLEπ m).app X = 0 :=
  comp_distTriang_mor_zero₁₂ _ (t.postnikovTriangle_distinguished m X)

@[reassoc (attr := simp)]
theorem homTruncLEπ_comp_postnikovConnecting (m : ℤ) (X : C) :
    (t.homTruncLEπ m).app X ≫ t.postnikovConnecting m X = 0 :=
  comp_distTriang_mor_zero₂₃ _ (t.postnikovTriangle_distinguished m X)

@[reassoc (attr := simp)]
theorem postnikovConnecting_comp_homTruncGEι_shift (m : ℤ) (X : C) :
    t.postnikovConnecting m X ≫ ((t.homTruncGEι (m + 1)).app X)⟦(1 : ℤ)⟧' = 0 :=
  comp_distTriang_mor_zero₃₁ _ (t.postnikovTriangle_distinguished m X)

/-- Morphisms from `Y ∈ t.le (-a)` to `(t.homTruncGE a).obj X` are determined by postcomposition
with `(t.homTruncGEι a).app X`. -/
theorem to_homTruncGE_obj_ext {a : ℤ} {Y X : C} {f₁ f₂ : Y ⟶ (t.homTruncGE a).obj X}
    (h : f₁ ≫ (t.homTruncGEι a).app X = f₂ ≫ (t.homTruncGEι a).app X) [t.IsLE Y (-a)] :
    f₁ = f₂ :=
  t.to_truncLE_obj_ext h

/-- Morphisms from `(t.homTruncLE b).obj X` to `Y ∈ t.ge (-b)` are determined by precomposition
with `(t.homTruncLEπ b).app X`. -/
theorem from_homTruncLE_obj_ext {b : ℤ} {X Y : C} {f₁ f₂ : (t.homTruncLE b).obj X ⟶ Y}
    (h : (t.homTruncLEπ b).app X ≫ f₁ = (t.homTruncLEπ b).app X ≫ f₂) [t.IsGE Y (-b)] :
    f₁ = f₂ :=
  t.from_truncGE_obj_ext h

end Truncations

/-! ### 2. Postnikov splitting at degree `m` -/

section Splitting

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)

/-- An object `X : C` is *Postnikov-split at homological degree `m`* with respect to `t` if the
Postnikov truncation morphism `(t.homTruncLEπ m).app X : X ⟶ (t.homTruncLE m).obj X` admits a
section. -/
@[expose] def IsSplitAt (m : ℤ) (X : C) : Prop :=
  ∃ s : (t.homTruncLE m).obj X ⟶ X, s ≫ (t.homTruncLEπ m).app X = 𝟙 _

/-- Definitional unfolding of `IsSplitAt`. -/
theorem isSplitAt_def (m : ℤ) (X : C) :
    t.IsSplitAt m X = ∃ s : (t.homTruncLE m).obj X ⟶ X, s ≫ (t.homTruncLEπ m).app X = 𝟙 _ := rfl

/-- Characterization of `IsSplitAt` in terms of a section of `(t.homTruncLEπ m).app X`. -/
lemma isSplitAt_iff (m : ℤ) (X : C) :
    t.IsSplitAt m X ↔ ∃ s : (t.homTruncLE m).obj X ⟶ X, s ≫ (t.homTruncLEπ m).app X = 𝟙 _ :=
  Iff.rfl

/-- `X` splits at degree `m` if and only if the Postnikov connecting morphism
`t.postnikovConnecting m X` vanishes. -/
theorem isSplitAt_iff_postnikovConnecting_eq_zero (m : ℤ) (X : C) :
    t.IsSplitAt m X ↔ t.postnikovConnecting m X = 0 := by
  have hsplit : t.IsSplitAt m X ↔ IsSplitEpi (t.postnikovTriangle m X).mor₂ :=
    ⟨fun ⟨s, hs⟩ ↦ ⟨⟨{ section_ := s, id := hs }⟩⟩, fun ⟨⟨sp⟩⟩ ↦ ⟨sp.section_, sp.id⟩⟩
  exact hsplit.trans (Triangle.isSplitEpi_mor₂_iff (t.postnikovTriangle_distinguished m X))

/-- `X` splits at degree `m` if and only if the Whitehead cover inclusion
`(t.homTruncGEι (m + 1)).app X : (t.homTruncGE (m + 1)).obj X ⟶ X` admits a retraction. -/
theorem isSplitAt_iff_exists_retraction (m : ℤ) (X : C) :
    t.IsSplitAt m X ↔
      ∃ r : X ⟶ (t.homTruncGE (m + 1)).obj X, (t.homTruncGEι (m + 1)).app X ≫ r = 𝟙 _ := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨r, hr, -⟩ :=
      exists_retraction_of_distTriang_of_section (t.postnikovTriangle_distinguished m X) hs
    exact ⟨r, hr⟩
  · rintro ⟨r, hr⟩
    rw [isSplitAt_iff_postnikovConnecting_eq_zero]
    have hsplit : IsSplitMono ((t.homTruncGEι (m + 1)).app X) :=
      IsSplitMono.mk' { retraction := r, id := hr }
    have hmono : Mono (t.postnikovTriangle m X).mor₁ := by
      change Mono ((t.homTruncGEι (m + 1)).app X)
      infer_instance
    exact (t.postnikovTriangle m X).mor₃_eq_zero_of_mono₁ (t.postnikovTriangle_distinguished m X)
      hmono

/-- `X` splits at degree `m` if and only if `X` decomposes as a binary biproduct
`(t.homTruncLE m).obj X ⊞ (t.homTruncGE (m + 1)).obj X` compatibly with `(t.homTruncLEπ m).app X`
and `(t.homTruncGEι (m + 1)).app X`. -/
theorem isSplitAt_iff_exists_biprodIso (m : ℤ) (X : C) :
    t.IsSplitAt m X ↔
      ∃ e : X ≅ (t.homTruncLE m).obj X ⊞ (t.homTruncGE (m + 1)).obj X,
        e.hom ≫ biprod.fst = (t.homTruncLEπ m).app X ∧
          (t.homTruncGEι (m + 1)).app X ≫ e.hom = biprod.inr := by
  constructor
  · rintro ⟨s, hs⟩
    let ι : (t.homTruncGE (m + 1)).obj X ⟶ X := (t.homTruncGEι (m + 1)).app X
    let π : X ⟶ (t.homTruncLE m).obj X := (t.homTruncLEπ m).app X
    have hT : Triangle.mk ι π (t.postnikovConnecting m X) ∈ distTriang C :=
      t.postnikovTriangle_distinguished m X
    have hs' : s ≫ π = 𝟙 _ := hs
    obtain ⟨r, hr, hsum⟩ := exists_retraction_of_distTriang_of_section hT hs'
    have hιπ : ι ≫ π = 0 := comp_distTriang_mor_zero₁₂ _ hT
    have hsr : s ≫ r = 0 := by
      have hri : r ≫ ι = 𝟙 X - π ≫ s := eq_sub_of_add_eq hsum
      calc
        s ≫ r = s ≫ r ≫ 𝟙 ((t.homTruncGE (m + 1)).obj X) := by rw [comp_id]
        _ = s ≫ r ≫ ι ≫ r := by rw [hr]
        _ = (s ≫ (r ≫ ι)) ≫ r := by simp only [assoc]
        _ = (s ≫ (𝟙 X - π ≫ s)) ≫ r := by rw [hri]
        _ = 0 := by rw [comp_sub, comp_id, reassoc_of% hs', sub_self, zero_comp]
    refine ⟨{
      hom := biprod.lift π r
      inv := biprod.desc s ι
      hom_inv_id := by
        rw [biprod.lift_desc, add_comm, hsum]
      inv_hom_id := by
        apply biprod.hom_ext'
        · apply biprod.hom_ext
          · simp [hs']
          · simp [hsr]
        · apply biprod.hom_ext
          · simp [hιπ]
          · simp [hr] }, biprod.lift_fst _ _, ?_⟩
    change ι ≫ biprod.lift π r = biprod.inr
    apply biprod.hom_ext
    · simp [hιπ]
    · simp [hr]
  · rintro ⟨e, hfst, -⟩
    refine ⟨biprod.inl ≫ e.inv, ?_⟩
    rw [← hfst, assoc, Iso.inv_hom_id_assoc, biprod.inl_fst]

/-- **Four-way characterization of Postnikov splitting** at homological degree `m`:
1. `t.IsSplitAt m X` (existence of a section of `(t.homTruncLEπ m).app X`);
2. vanishing of the Postnikov connecting morphism `t.postnikovConnecting m X = 0`;
3. existence of a retraction of `(t.homTruncGEι (m + 1)).app X`;
4. existence of an isomorphism `X ≅ (t.homTruncLE m).obj X ⊞ (t.homTruncGE (m + 1)).obj X`
   intertwining `(t.homTruncLEπ m).app X` with `biprod.fst` and `(t.homTruncGEι (m + 1)).app X`
   with `biprod.inr`. -/
theorem isSplitAt_tfae (m : ℤ) (X : C) :
    List.TFAE
      [ t.IsSplitAt m X,
        t.postnikovConnecting m X = 0,
        ∃ r : X ⟶ (t.homTruncGE (m + 1)).obj X, (t.homTruncGEι (m + 1)).app X ≫ r = 𝟙 _,
        ∃ e : X ≅ (t.homTruncLE m).obj X ⊞ (t.homTruncGE (m + 1)).obj X,
          e.hom ≫ biprod.fst = (t.homTruncLEπ m).app X ∧
            (t.homTruncGEι (m + 1)).app X ≫ e.hom = biprod.inr ] := by
  tfae_have 1 ↔ 2 := t.isSplitAt_iff_postnikovConnecting_eq_zero m X
  tfae_have 1 ↔ 3 := t.isSplitAt_iff_exists_retraction m X
  tfae_have 1 ↔ 4 := t.isSplitAt_iff_exists_biprodIso m X
  tfae_finish

/-- Every object `X` with `t.IsGE X (-m)` (homologically `≤ m`) splits at degree `m`. -/
theorem isSplitAt_of_isGE (m : ℤ) (X : C) [t.IsGE X (-m)] : t.IsSplitAt m X :=
  ⟨inv ((t.homTruncLEπ m).app X), IsIso.inv_hom_id _⟩

/-- Every object `X` with `t.IsLE X (-(m + 1))` (homologically `≥ m + 1`) splits at degree `m`. -/
theorem isSplitAt_of_isLE (m : ℤ) (X : C) [t.IsLE X (-(m + 1))] : t.IsSplitAt m X :=
  (t.isSplitAt_iff_exists_retraction m X).mpr ⟨inv ((t.homTruncGEι (m + 1)).app X),
    IsIso.hom_inv_id _⟩

/-- Any binary biproduct `A ⊞ B` with `t.IsGE A (-m)` and `t.IsLE B (-(m + 1))` splits at
homological degree `m`. -/
theorem isSplitAt_biprod_of_isGE_of_isLE (m : ℤ) (A B : C)
    [t.IsGE A (-m)] [t.IsLE B (-(m + 1))] :
    t.IsSplitAt m (A ⊞ B) := by
  have hBzero : IsZero ((t.homTruncLE m).obj B) :=
    t.isZero_truncGE_obj_of_isLE (-(m + 1)) (-m) (by lia) B
  let πAB : A ⊞ B ⟶ (t.homTruncLE m).obj (A ⊞ B) := (t.homTruncLEπ m).app (A ⊞ B)
  let πA : A ⟶ (t.homTruncLE m).obj A := (t.homTruncLEπ m).app A
  have : IsIso πA := inferInstance
  refine ⟨(t.homTruncLE m).map biprod.fst ≫ inv πA ≫ biprod.inl, ?_⟩
  apply t.from_homTruncLE_obj_ext
  have hid :
      (t.homTruncLE m).map (biprod.fst : A ⊞ B ⟶ A) ≫
        (t.homTruncLE m).map (biprod.inl : A ⟶ A ⊞ B) = 𝟙 _ := by
    have htotal := congrArg ((t.homTruncLE m).map) (biprod.total (X := A) (Y := B))
    rw [Functor.map_add, Functor.map_id, Functor.map_comp, Functor.map_comp,
      hBzero.eq_of_tgt ((t.homTruncLE m).map biprod.snd) 0, zero_comp, add_zero] at htotal
    exact htotal
  have hnat₁ : πAB ≫ (t.homTruncLE m).map biprod.fst = biprod.fst ≫ πA :=
    (t.homTruncLEπ_naturality m biprod.fst).symm
  have hnat₂ : biprod.inl ≫ πAB = πA ≫ (t.homTruncLE m).map biprod.inl :=
    t.homTruncLEπ_naturality m biprod.inl
  change πAB ≫ ((t.homTruncLE m).map biprod.fst ≫ inv πA ≫ biprod.inl) ≫ πAB = πAB ≫ 𝟙 _
  rw [← assoc, ← assoc, hnat₁, assoc, assoc, assoc, hnat₂, IsIso.inv_hom_id_assoc, ← assoc, ← hnat₁,
    assoc, hid]

end Splitting

/-! ### 3. Permanence, retracts, connected covers, completion families, and fiber factorization -/

section Permanence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Retract inheritance for Postnikov splitting: if `i : X ⟶ Y` and `r : Y ⟶ X` satisfy
`i ≫ r = 𝟙 X` and `Y` splits at `m`, then `X` splits at `m`. -/
theorem isSplitAt_of_retract (t : TStructure C) {m : ℤ} {X Y : C}
    {i : X ⟶ Y} {r : Y ⟶ X} (hir : i ≫ r = 𝟙 X) (hY : t.IsSplitAt m Y) :
    t.IsSplitAt m X := by
  obtain ⟨sY, hsY⟩ := hY
  refine ⟨(t.homTruncLE m).map i ≫ sY ≫ r, ?_⟩
  rw [assoc, assoc, homTruncLEπ_naturality, reassoc_of% hsY, ← Functor.map_comp, hir,
    Functor.map_id]

/-- Isomorphism invariance of `IsSplitAt`. -/
theorem isSplitAt_of_iso (t : TStructure C) {m : ℤ} {X Y : C} (e : X ≅ Y)
    (hX : t.IsSplitAt m X) : t.IsSplitAt m Y :=
  t.isSplitAt_of_retract e.inv_hom_id hX

/-- Isomorphism invariance equivalence for `IsSplitAt`. -/
theorem isSplitAt_iff_of_iso (t : TStructure C) {m : ℤ} {X Y : C} (e : X ≅ Y) :
    t.IsSplitAt m X ↔ t.IsSplitAt m Y :=
  ⟨t.isSplitAt_of_iso e, t.isSplitAt_of_iso e.symm⟩

/-- **Connected-cover permanence**: in a triangulated category `C`, if `a ≤ m` and `X` splits at
degree `m`, then its `a`-connected cover `(t.homTruncGE a).obj X` ($X[a, \infty)$) also splits at
degree `m`. -/
theorem isSplitAt_homTruncGE_of_isSplitAt [IsTriangulated C] (t : TStructure C)
    {a m : ℤ} (ham : a ≤ m) {X : C} (hX : t.IsSplitAt m X) :
    t.IsSplitAt m ((t.homTruncGE a).obj X) := by
  rw [isSplitAt_iff_postnikovConnecting_eq_zero] at hX ⊢
  let ι : (t.homTruncGE a).obj X ⟶ X := (t.homTruncGEι a).app X
  have hnat := t.postnikovConnecting_naturality m ι
  rw [hX, comp_zero] at hnat
  have : IsIso ((t.homTruncGE (m + 1)).map ι) := by
    dsimp [ι]
    rw [homTruncGE_def, homTruncGEι_def]
    exact t.isIso_truncLE_map_truncLEι_app (-(m + 1)) (-a) (by lia) X
  have : IsIso (((t.homTruncGE (m + 1)).map ι)⟦(1 : ℤ)⟧') := inferInstance
  exact (IsIso.comp_right_eq_zero _ _).mp hnat.symm

/-- Transport of Postnikov splitting along any functor `F : C ⥤ D` commuting with `homTruncLE m` on
`X` compatibly with `homTruncLEπ m`. -/
theorem isSplitAt_of_commTrunc {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    {t₁ : TStructure C} {t₂ : TStructure D} (F : C ⥤ D) {m : ℤ} {X : C}
    (e : F.obj ((t₁.homTruncLE m).obj X) ≅ (t₂.homTruncLE m).obj (F.obj X))
    (he : F.map ((t₁.homTruncLEπ m).app X) ≫ e.hom = (t₂.homTruncLEπ m).app (F.obj X))
    (hX : t₁.IsSplitAt m X) :
    t₂.IsSplitAt m (F.obj X) := by
  obtain ⟨s, hs⟩ := hX
  refine ⟨e.inv ≫ F.map s, ?_⟩
  rw [← he, assoc, ← F.map_comp_assoc, hs, F.map_id, id_comp, Iso.inv_hom_id]

/-- **Fiber-orthogonality Hom injectivity**: given a distinguished triangle
`F ⟶[i] Y ⟶[g] P ⟶[w] F⟦1⟧` in `C`, if `Subsingleton (X ⟶ F)`, then postcomposition
`(· ≫ g) : (X ⟶ Y) → (X ⟶ P)` is injective. -/
theorem hom_postcomp_injective_of_distTriang (X : C) {F Y P : C}
    {i : F ⟶ Y} {g : Y ⟶ P} {w : P ⟶ F⟦(1 : ℤ)⟧}
    (hT : Triangle.mk i g w ∈ distTriang C) (hsub : Subsingleton (X ⟶ F)) :
    Function.Injective (fun f : X ⟶ Y ↦ f ≫ g) := by
  intro f₁ f₂ hfg
  have hdiff : (f₁ - f₂) ≫ g = 0 := by
    rw [sub_comp, sub_eq_zero]
    exact hfg
  obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₂ _ hT (f₁ - f₂) hdiff
  dsimp at u hu
  rw [hsub.elim u 0, zero_comp] at hu
  exact sub_eq_zero.mp hu

/-- **Family / completion detection of Postnikov splitting**: let `L : ι → C ⥤ C` be a family of
shift-commuting endofunctors equipped with shift-commuting natural transformations
`η : ∀ i, 𝟭 C ⟶ L i` that commute with `t.homTruncLE m` and `t.homTruncGE (m + 1)` at `X` via
compatible isomorphisms `eLE` and `eGE`. Suppose `c` is a product fan of the family
`fun i ↦ (L i).obj (((t.homTruncGE (m + 1)).obj X)⟦1⟧)` and the canonical diagonal map out of
`((t.homTruncGE (m + 1)).obj X)⟦1⟧` fits into a distinguished triangle with fiber `F` satisfying
`Subsingleton ((t.homTruncLE m).obj X ⟶ F)`. Then `X` splits at `m` if and only if `(L i).obj X`
splits at `m` for every `i : ι`. -/
theorem isSplitAt_iff_forall_completion (t : TStructure C) {m : ℤ} {X : C}
    {ι : Type*} (L : ι → C ⥤ C) [∀ i, (L i).CommShift ℤ]
    (η : ∀ i, 𝟭 C ⟶ L i) [∀ i, NatTrans.CommShift (η i) ℤ]
    (eLE : ∀ i, (L i).obj ((t.homTruncLE m).obj X) ≅ (t.homTruncLE m).obj ((L i).obj X))
    (hLE : ∀ i,
      (L i).map ((t.homTruncLEπ m).app X) ≫ (eLE i).hom =
        (t.homTruncLEπ m).app ((L i).obj X))
    (eGE : ∀ i,
      (L i).obj ((t.homTruncGE (m + 1)).obj X) ≅ (t.homTruncGE (m + 1)).obj ((L i).obj X))
    (hGE : ∀ i,
      (eGE i).hom ≫ (t.homTruncGEι (m + 1)).app ((L i).obj X) =
        (L i).map ((t.homTruncGEι (m + 1)).app X))
    {c : Fan fun i ↦ (L i).obj (((t.homTruncGE (m + 1)).obj X)⟦(1 : ℤ)⟧)}
    (hc : IsLimit c)
    {F : C} {j : F ⟶ ((t.homTruncGE (m + 1)).obj X)⟦(1 : ℤ)⟧} {w : c.pt ⟶ F⟦(1 : ℤ)⟧}
    (hfib : Triangle.mk j
      (hc.lift (Fan.mk (((t.homTruncGE (m + 1)).obj X)⟦(1 : ℤ)⟧)
        fun i ↦ (η i).app (((t.homTruncGE (m + 1)).obj X)⟦(1 : ℤ)⟧)))
      w ∈ distTriang C)
    (horth : Subsingleton ((t.homTruncLE m).obj X ⟶ F)) :
    t.IsSplitAt m X ↔ ∀ i, t.IsSplitAt m ((L i).obj X) := by
  -- Step 1: Forward implication by functorial transport along each `L i`.
  refine ⟨fun hX i ↦ isSplitAt_of_commTrunc (L i) (eLE i) (hLE i) hX, fun hLi ↦ ?_⟩
  -- Step 2: Reduce vanishing of `postnikovConnecting` to vanishing after the product diagonal.
  rw [isSplitAt_iff_postnikovConnecting_eq_zero]
  let Z := (t.homTruncGE (m + 1)).obj X
  let diag := hc.lift (Fan.mk (Z⟦(1 : ℤ)⟧) fun i ↦ (η i).app (Z⟦(1 : ℤ)⟧))
  apply hom_postcomp_injective_of_distTriang ((t.homTruncLE m).obj X) hfib horth
  change t.postnikovConnecting m X ≫ diag = 0 ≫ diag
  rw [zero_comp]
  -- Step 3: Check vanishing on each factor `i` via naturality and shift-commutativity.
  refine hc.hom_ext fun ⟨i⟩ ↦ ?_
  rw [zero_comp, assoc]
  have hfac := hc.fac (Fan.mk (Z⟦(1 : ℤ)⟧) fun k ↦ (η k).app (Z⟦(1 : ℤ)⟧)) ⟨i⟩
  dsimp at hfac
  rw [hfac]
  let fX : X ⟶ (L i).obj X := (η i).app X
  let fZ : Z ⟶ (L i).obj Z := (η i).app Z
  have hmap : fZ ≫ (eGE i).hom = (t.homTruncGE (m + 1)).map fX := by
    apply t.to_homTruncGE_obj_ext
    rw [assoc, hGE i, homTruncGEι_naturality]
    exact ((η i).naturality ((t.homTruncGEι (m + 1)).app X)).symm
  have hshift :
      (η i).app (Z⟦(1 : ℤ)⟧) ≫ ((L i).commShiftIso (1 : ℤ)).hom.app Z ≫
        ((eGE i).hom)⟦(1 : ℤ)⟧' =
        ((t.homTruncGE (m + 1)).map fX)⟦(1 : ℤ)⟧' := by
    have hcomm := NatTrans.shift_app_comm_assoc (η i) (1 : ℤ) Z (((eGE i).hom)⟦(1 : ℤ)⟧')
    simp only [Functor.commShiftIso_id_hom_app, Functor.id_obj, id_comp] at hcomm
    exact hcomm.symm.trans (by
      rw [← Functor.map_comp]
      exact congrArg ((shiftFunctor C (1 : ℤ)).map) hmap)
  have hconn :
      t.postnikovConnecting m X ≫ ((t.homTruncGE (m + 1)).map fX)⟦(1 : ℤ)⟧' = 0 := by
    rw [← t.postnikovConnecting_naturality m fX,
      (t.isSplitAt_iff_postnikovConnecting_eq_zero m ((L i).obj X)).mp (hLi i), comp_zero]
  rw [← hshift, ← assoc, ← assoc] at hconn
  have : IsIso (((eGE i).hom)⟦(1 : ℤ)⟧') := inferInstance
  have hconn' :
      (t.postnikovConnecting m X ≫ (η i).app (Z⟦(1 : ℤ)⟧)) ≫
        ((L i).commShiftIso (1 : ℤ)).hom.app Z = 0 :=
    (IsIso.comp_right_eq_zero _ _).mp hconn
  exact (IsIso.comp_right_eq_zero _ _).mp hconn'

/-- **Splitting via fiber section factorization (sufficiency)**: if `j : F ⟶ X` and
`u : (t.homTruncLE m).obj X ⟶ F` satisfy `u ≫ j ≫ (t.homTruncLEπ m).app X = 𝟙 _`, then `X` splits
at degree `m`. -/
theorem isSplitAt_of_factor_section (t : TStructure C) {m : ℤ} {F X : C} (j : F ⟶ X)
    {u : (t.homTruncLE m).obj X ⟶ F} (hu : u ≫ j ≫ (t.homTruncLEπ m).app X = 𝟙 _) :
    t.IsSplitAt m X :=
  ⟨u ≫ j, by rw [assoc, hu]⟩

/-- **Splitting via fiber section factorization (equivalence)**: if `F ⟶[j] X ⟶[q] R ⟶[w] F⟦1⟧`
is a distinguished triangle and `Subsingleton ((t.homTruncLE m).obj X ⟶ R)`, then `X` splits at
degree `m` if and only if `(t.homTruncLEπ m).app X` admits a section factoring through `j`. -/
theorem isSplitAt_iff_factor_section (t : TStructure C) {m : ℤ} {F X R : C}
    {j : F ⟶ X} {q : X ⟶ R} {w : R ⟶ F⟦(1 : ℤ)⟧}
    (hT : Triangle.mk j q w ∈ distTriang C)
    (horth : Subsingleton ((t.homTruncLE m).obj X ⟶ R)) :
    t.IsSplitAt m X ↔
      ∃ u : (t.homTruncLE m).obj X ⟶ F, u ≫ j ≫ (t.homTruncLEπ m).app X = 𝟙 _ := by
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ t.isSplitAt_of_factor_section j hu⟩
  obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₂ _ hT s (horth.elim (s ≫ q) 0)
  dsimp at u hu
  exact ⟨u, by rw [← assoc, ← hu, hs]⟩

/-- **Null-first-morphism criterion**: in any distinguished triangle `T ∈ distTriang C`, if
`T.mor₃ : T.obj₃ ⟶ T.obj₁⟦1⟧` admits a section `s` (`s ≫ T.mor₃ = 𝟙 (T.obj₁⟦1⟧)`), then
`T.mor₁ = 0`. -/
theorem mor₁_eq_zero_of_isSplitEpi_mor₃ {T : Triangle C} (hT : T ∈ distTriang C)
    (hs : ∃ s : T.obj₁⟦(1 : ℤ)⟧ ⟶ T.obj₃, s ≫ T.mor₃ = 𝟙 (T.obj₁⟦(1 : ℤ)⟧)) :
    T.mor₁ = 0 := by
  obtain ⟨s, hs⟩ := hs
  have hshift : T.mor₁⟦(1 : ℤ)⟧' = 0 := by
    rw [← id_comp (T.mor₁⟦(1 : ℤ)⟧'), ← hs, assoc, comp_distTriang_mor_zero₃₁ T hT, comp_zero]
  exact (shiftFunctor C (1 : ℤ)).map_injective
    (hshift.trans ((shiftFunctor C (1 : ℤ)).map_zero _ _).symm)

end Permanence

/-! ### 4. Concrete examples on derived categories of modules -/

section Witnesses

private lemma not_isZero_of_retract {D : Type*} [Category* D] [Preadditive D]
    {X Y : D} {i : X ⟶ Y} {r : Y ⟶ X} (hir : i ≫ r = 𝟙 X) (hX : ¬ IsZero X) :
    ¬ IsZero Y := fun hY ↦
  hX ((IsZero.iff_id_eq_zero X).mpr (hir.symm.trans (by rw [hY.eq_of_tgt i 0, zero_comp])))

section DerivedIntPositive

private lemma projective_truncGE_int (K : CochainComplex (ModuleCat.{0} ℤ) ℤ) (m : ℤ)
    [K.IsGE (-m)] (hKproj : ∀ n : ℤ, Projective (K.X n)) (n : ℤ) :
    Projective ((K.truncGE (-m - 1)).X n) := by
  let P := K.truncGE (-m - 1)
  rcases lt_trichotomy n (-m - 1) with hn | rfl | hn
  · exact Projective.of_iso
      ((isZero_zero (ModuleCat.{0} ℤ)).iso (P.isZero_of_isStrictlyGE (-m - 1) n hn))
      inferInstance
  · have hprev : (ComplexShape.up ℤ).prev (-m - 1) = -m - 2 := by
      rw [CochainComplex.prev]; lia
    have hnext : (ComplexShape.up ℤ).next (-m - 1) = -m := by
      rw [CochainComplex.next, sub_add_cancel]
    have hex : (K.sc' (-m - 2) (-m - 1) (-m)).Exact :=
      (K.exactAt_iff' (-m - 2) (-m - 1) (-m) hprev hnext).mp
        (K.exactAt_of_isGE (-m) (-m - 1) (by lia))
    have : Mono (K.sc' (-m - 2) (-m - 1) (-m)).fromOpcycles := hex.mono_fromOpcycles
    have hmonoFrom : Mono (K.fromOpcycles (-m - 1) (-m)) := by
      rw [show K.fromOpcycles (-m - 1) (-m) =
        (K.opcyclesIsoSc' (-m - 2) (-m - 1) (-m) hprev hnext).hom ≫
          (K.sc' (-m - 2) (-m - 1) (-m)).fromOpcycles by
        rw [← K.opcyclesIsoSc'_inv_fromOpcycles (-m - 2) (-m - 1) (-m) hprev hnext,
          Iso.hom_inv_id_assoc]]
      exact mono_comp _ _
    let ι : P.X (-m - 1) ⟶ K.X (-m) :=
      (K.truncGEXIsoOpcycles (-m - 1)).hom ≫ K.fromOpcycles (-m - 1) (-m)
    have hinj : Function.Injective ι.hom := (ModuleCat.mono_iff_injective ι).mp (mono_comp _ _)
    have : Projective (K.X (-m)) := hKproj (-m)
    have : Module.Projective ℤ (K.X (-m)) := inferInstance
    have : Module.Free ℤ (P.X (-m - 1)) :=
      Module.Free.of_injective_of_projective_of_isPrincipalIdealRing ι.hom hinj
    have : Module.Projective ℤ (P.X (-m - 1)) := Module.Projective.of_free
    exact inferInstance
  · exact Projective.of_iso (K.truncGEXIso (-m - 1) n hn).symm (hKproj n)

variable [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)]

private lemma not_isZero_singleFunctor_int (n : ℤ) :
    ¬ IsZero ((DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)) :=
  fun h0 ↦ by
    have hZ : IsZero (ModuleCat.of ℤ ℤ) := by
      rw [IsZero.iff_id_eq_zero]
      exact (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) n).map_injective
        ((Functor.map_id _ _).trans ((h0.eq_of_src _ _).trans
          ((DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) n).map_zero _ _).symm))
    exact not_subsingleton ℤ (ModuleCat.isZero_of_iff_subsingleton.mp hZ)

/-- Nonzero biproduct object `ℤ[0] ⊞ ℤ[2]` (placing `ℤ` in cohomological degrees `0` and `-2`,
via `singleFunctor 0` and `singleFunctor (-2)`) in `DerivedCategory (ModuleCat.{0} ℤ)`. -/
@[expose] noncomputable def derivedIntBiprodWitness : DerivedCategory (ModuleCat.{0} ℤ) :=
  (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ) ⊞
    (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) (-2)).obj (ModuleCat.of ℤ ℤ)

/-- Definitional unfolding of `derivedIntBiprodWitness`. -/
theorem derivedIntBiprodWitness_def :
    derivedIntBiprodWitness =
      ((DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ) ⊞
        (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) (-2)).obj (ModuleCat.of ℤ ℤ)) := rfl

/-- The biproduct object `derivedIntBiprodWitness` (`ℤ[0] ⊞ ℤ[2]`, with `ℤ` in cohomological
degrees `0` and `-2`) is nonzero, has both nonzero Postnikov truncation `homTruncLE 1` and
nonzero Whitehead cover `homTruncGE 2`, and splits at homological degree `1` with respect to
`DerivedCategory.TStructure.t`. -/
theorem isSplitAt_one_derivedIntBiprodWitness :
    ¬ IsZero (derivedIntBiprodWitness : DerivedCategory (ModuleCat.{0} ℤ)) ∧
      ¬ IsZero ((DerivedCategory.TStructure.t.homTruncLE 1).obj derivedIntBiprodWitness) ∧
      ¬ IsZero ((DerivedCategory.TStructure.t.homTruncGE 2).obj derivedIntBiprodWitness) ∧
      DerivedCategory.TStructure.t.IsSplitAt 1 derivedIntBiprodWitness := by
  let t : TStructure (DerivedCategory (ModuleCat.{0} ℤ)) := DerivedCategory.TStructure.t
  let A := (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)
  let B := (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) (-2)).obj (ModuleCat.of ℤ ℤ)
  have : t.IsGE A (-1) := t.isGE_of_ge A (-1) 0 (by lia)
  have : t.IsLE B (-(1 + 1)) := t.isLE_of_le B (-2) (-(1 + 1)) (by lia)
  have hA_trunc : ¬ IsZero ((t.homTruncLE 1).obj A) := fun h0 ↦
    not_isZero_singleFunctor_int 0 (h0.of_iso (asIso ((t.homTruncLEπ 1).app A)))
  have hB_trunc : ¬ IsZero ((t.homTruncGE 2).obj B) := fun h0 ↦
    not_isZero_singleFunctor_int (-2) (h0.of_iso (asIso ((t.homTruncGEι 2).app B)).symm)
  let inlAB : A ⟶ derivedIntBiprodWitness := biprod.inl
  let fstAB : derivedIntBiprodWitness ⟶ A := biprod.fst
  let inrAB : B ⟶ derivedIntBiprodWitness := biprod.inr
  let sndAB : derivedIntBiprodWitness ⟶ B := biprod.snd
  have hinl : inlAB ≫ fstAB = 𝟙 A := biprod.inl_fst
  have hinr : inrAB ≫ sndAB = 𝟙 B := biprod.inr_snd
  refine ⟨not_isZero_of_retract hinl (not_isZero_singleFunctor_int 0),
    not_isZero_of_retract (i := (t.homTruncLE 1).map inlAB) (r := (t.homTruncLE 1).map fstAB)
      (by rw [← Functor.map_comp, hinl, Functor.map_id]) hA_trunc,
    not_isZero_of_retract (i := (t.homTruncGE 2).map inrAB) (r := (t.homTruncGE 2).map sndAB)
      (by rw [← Functor.map_comp, hinr, Functor.map_id]) hB_trunc,
    t.isSplitAt_biprod_of_isGE_of_isLE 1 A B⟩

/-- **Hereditary automatic Postnikov splitting over `ℤ`**: every `t`-bounded object
`X : DerivedCategory (ModuleCat.{0} ℤ)` (for instance any finite complex of abelian groups) splits
at every homological degree `m : ℤ` with respect to `DerivedCategory.TStructure.t`, because `ℤ` is
a principal ideal domain (`gl.dim ℤ = 1`), so `(t.homTruncLE m).obj X` admits a projective
representative concentrated in cohomological degrees `≥ -m - 1`, which is strictly orthogonal to
`((t.homTruncGE (m + 1)).obj X)⟦1⟧ ∈ t.le (-m - 2)`. -/
theorem isSplitAt_derivedCategory_int_of_bounded
    {X : DerivedCategory (ModuleCat.{0} ℤ)}
    (hX : DerivedCategory.TStructure.t.bounded X) (m : ℤ) :
    DerivedCategory.TStructure.t.IsSplitAt m X := by
  let t : TStructure (DerivedCategory (ModuleCat.{0} ℤ)) := DerivedCategory.TStructure.t
  rw [t.isSplitAt_iff_postnikovConnecting_eq_zero m X]
  -- Step 1: Replace `(t.homTruncLE m).obj X` by a bounded projective complex `K` in `t.ge (-m)`.
  have hb : t.bounded ((t.homTruncLE m).obj X) := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hX
    have : t.IsGE X a := ha; have : t.IsLE X b := hb
    rw [homTruncLE_def]; exact ⟨⟨a, inferInstance⟩, ⟨b, inferInstance⟩⟩
  obtain ⟨K, d, _, hKproj, ⟨eK⟩⟩ :=
    (DerivedCategory.boundedAboveProjective_iff _).mp
      (DerivedCategory.boundedAboveProjective_of_bounded ⟨(t.homTruncLE m).obj X, hb⟩)
  have : t.IsGE (DerivedCategory.Bounded.ι.obj ⟨(t.homTruncLE m).obj X, hb⟩) (-m) :=
    t.isGE_homTruncLE m X
  have : K.IsGE (-m) := (DerivedCategory.isGE_Q_obj_iff _ _).mp (t.isGE_of_iso eK.symm (-m))
  -- Step 2: Truncate `K` to `P := K.truncGE (-m - 1)`, which stays termwise projective over `ℤ`.
  let P : CochainComplex (ModuleCat.{0} ℤ) ℤ := K.truncGE (-m - 1)
  have : P.IsStrictlyLE (max d (-m - 1)) := by
    rw [CochainComplex.isStrictlyLE_iff]
    exact fun i hi ↦ (K.isZero_of_isStrictlyLE d i (by lia)).of_iso
      (K.truncGEXIso (-m - 1) i (by lia))
  have hPproj : ∀ n : ℤ, Projective (P.X n) := projective_truncGE_int K m hKproj
  have : P.IsKProjective := CochainComplex.isKProjective_of_projective P (max d (-m - 1))
  have : K.IsGE (-m - 1) := K.isGE_of_ge (-m - 1) (-m) (by lia)
  let eP : DerivedCategory.Q.obj P ≅ (t.homTruncLE m).obj X :=
    (asIso (DerivedCategory.Q.map (K.πTruncGE (-m - 1)))).symm ≪≫ eK
  -- Step 3: Lift `postnikovConnecting m X` to a cochain map `P ⟶ L` with disjoint degrees.
  have : (((t.homTruncGE (m + 1)).obj X)⟦(1 : ℤ)⟧).IsLE (-m - 2) :=
    t.isLE_shift ((t.homTruncGE (m + 1)).obj X) (-(m + 1)) 1 (-m - 2) (by lia)
  obtain ⟨L, _, ⟨eL⟩⟩ :=
    DerivedCategory.exists_iso_Q_obj_of_isLE (((t.homTruncGE (m + 1)).obj X)⟦(1 : ℤ)⟧) (-m - 2)
  let φ : DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj P) ⟶
      DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj L) :=
    (DerivedCategory.quotientCompQhIso _).hom.app P ≫ eP.hom ≫
      t.postnikovConnecting m X ≫ eL.hom ≫ (DerivedCategory.quotientCompQhIso _).inv.app L
  obtain ⟨ψbar, hψbar⟩ := (CochainComplex.IsKProjective.Qh_map_bijective P _).surjective φ
  obtain ⟨ψ, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective ψbar
  have hψzero : ψ = 0 := HomologicalComplex.hom_ext _ _ fun n ↦
    (le_or_gt (-m - 1) n).elim
      (fun _ ↦ (L.isZero_of_isStrictlyLE (-m - 2) n (by lia)).eq_of_tgt _ _)
      (fun hn ↦ (P.isZero_of_isStrictlyGE (-m - 1) n hn).eq_of_src _ _)
  have hφzero : φ = 0 := by rw [← hψbar, hψzero, Functor.map_zero, Functor.map_zero]
  dsimp [φ] at hφzero
  have h2 := (IsIso.comp_left_eq_zero _ _).mp ((IsIso.comp_left_eq_zero _ _).mp hφzero)
  have h3 : (t.postnikovConnecting m X ≫ eL.hom) ≫
      (DerivedCategory.quotientCompQhIso _).inv.app L = 0 := by simpa only [assoc] using h2
  exact (IsIso.comp_right_eq_zero _ _).mp ((IsIso.comp_right_eq_zero _ _).mp h3)

end DerivedIntPositive

section DerivedZModFourNegative

private lemma four_smul_id_zmodFour : (4 : ℤ) • 𝟙 (ModuleCat.of (ZMod 4) (ZMod 4)) = 0 := by
  apply ModuleCat.hom_ext; ext1; change (4 : ℤ) • (1 : ZMod 4) = 0; decide

private lemma projective_single_zmodFour (j : ℤ) (k : ℤ) :
    Projective
      (((HomologicalComplex.single (ModuleCat.{0} (ZMod 4)) (ComplexShape.up ℤ) j).obj
        (ModuleCat.of (ZMod 4) (ZMod 4))).X k) := by
  by_cases hk : k = j
  · subst hk
    have : Module.Free (ZMod 4) (ModuleCat.of (ZMod 4) (ZMod 4)) := Module.Free.self (ZMod 4)
    have : Module.Projective (ZMod 4) (ModuleCat.of (ZMod 4) (ZMod 4)) := Module.Projective.of_free
    exact Projective.of_iso
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) k
        (ModuleCat.of (ZMod 4) (ZMod 4))).symm inferInstance
  · exact Projective.of_iso
      ((isZero_zero (ModuleCat.{0} (ZMod 4))).iso
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) j
          (ModuleCat.of (ZMod 4) (ZMod 4)) k hk))
      inferInstance

/-- Multiplication by `2` on `(ZMod 4)[0]` as a cochain map in
`CochainComplex (ModuleCat.{0} (ZMod 4)) ℤ`. -/
@[expose] noncomputable def zmodFourDoubleSingleMap :
    (CochainComplex.singleFunctor (ModuleCat.{0} (ZMod 4)) 0).obj
        (ModuleCat.of (ZMod 4) (ZMod 4)) ⟶
      (CochainComplex.singleFunctor (ModuleCat.{0} (ZMod 4)) 0).obj
        (ModuleCat.of (ZMod 4) (ZMod 4)) :=
  (2 : ℤ) • 𝟙 _

/-- Mapping-cone complex `Cone(ZMod 4 ⟶[2] ZMod 4)` in `CochainComplex (ModuleCat.{0} (ZMod 4)) ℤ`,
supported in cohomological degrees `-1` and `0` with free (hence projective) terms. -/
@[expose] noncomputable def zmodFourConeComplex : CochainComplex (ModuleCat.{0} (ZMod 4)) ℤ :=
  CochainComplex.mappingCone zmodFourDoubleSingleMap

private lemma zmodFourCone_no_cochain_factorization
    (ρ : zmodFourConeComplex ⟶ zmodFourConeComplex.truncLE (-1))
    (hho : ∀ (ζ₁ : (HomologicalComplex.single (ModuleCat.{0} (ZMod 4)) (ComplexShape.up ℤ) (-1)).obj
        (ModuleCat.of (ZMod 4) (ZMod 4)) ⟶ zmodFourConeComplex.truncLE (-1)),
      ζ₁ ≫ zmodFourConeComplex.ιTruncLE (-1) ≫ ρ ≫ zmodFourConeComplex.ιTruncLE (-1) = 0 →
      Nonempty (Homotopy (ζ₁ ≫ zmodFourConeComplex.ιTruncLE (-1)) 0)) : False := by
  -- Step 1: Set `e := ρ ≫ ιTruncLE (-1)`, which vanishes in degree `0`.
  let e : zmodFourConeComplex ⟶ zmodFourConeComplex := ρ ≫ zmodFourConeComplex.ιTruncLE (-1)
  have he0 : e.f 0 = 0 := by
    dsimp [e]
    rw [((zmodFourConeComplex.truncLE (-1)).isZero_of_isStrictlyLE (-1) 0 (by lia)).eq_of_tgt
      (ρ.f 0) 0, zero_comp]
  have hed : e.f (-1) ≫ zmodFourConeComplex.d (-1) 0 = 0 := by rw [e.comm (-1) 0, he0, comp_zero]
  -- Step 2: Identify the degree-`(-1)` summand and differential `d (-1) 0` of the cone complex.
  let S1 : CochainComplex (ModuleCat.{0} (ZMod 4)) ℤ :=
    (HomologicalComplex.single (ModuleCat.{0} (ZMod 4)) (ComplexShape.up ℤ) (-1)).obj
      (ModuleCat.of (ZMod 4) (ZMod 4))
  let w : ((CochainComplex.singleFunctor (ModuleCat.{0} (ZMod 4)) 0).obj
        (ModuleCat.of (ZMod 4) (ZMod 4))).X 0 ⟶ zmodFourConeComplex.X (-1) :=
    (CochainComplex.mappingCone.inl zmodFourDoubleSingleMap).v 0 (-1) (by lia)
  let p : zmodFourConeComplex.X (-1) ⟶
      ((CochainComplex.singleFunctor (ModuleCat.{0} (ZMod 4)) 0).obj
        (ModuleCat.of (ZMod 4) (ZMod 4))).X 0 :=
    (CochainComplex.mappingCone.fst zmodFourDoubleSingleMap).1.v (-1) 0 (by lia)
  let inr0 : ((CochainComplex.singleFunctor (ModuleCat.{0} (ZMod 4)) 0).obj
        (ModuleCat.of (ZMod 4) (ZMod 4))).X 0 ⟶ zmodFourConeComplex.X 0 :=
    (CochainComplex.mappingCone.inr zmodFourDoubleSingleMap).f 0
  have hwp : w ≫ p = 𝟙 _ :=
    CochainComplex.mappingCone.inl_v_fst_v zmodFourDoubleSingleMap 0 (-1) (by lia)
  have hpw : p ≫ w = 𝟙 _ := by
    have hid := CochainComplex.mappingCone.id_X zmodFourDoubleSingleMap (-1) 0 (by lia)
    have hsnd0 :
        (CochainComplex.mappingCone.snd zmodFourDoubleSingleMap).v (-1) (-1) (add_zero (-1)) = 0 :=
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
        (ModuleCat.of (ZMod 4) (ZMod 4)) (-1) (by lia)).eq_of_tgt _ _
    dsimp [zmodFourConeComplex]; simpa [p, w, hsnd0] using hid
  have hwd : w ≫ zmodFourConeComplex.d (-1) 0 = (2 : ℤ) • inr0 := by
    have hd := CochainComplex.mappingCone.inl_v_d zmodFourDoubleSingleMap 0 (-1) 1 (by lia) (by lia)
    have hFd : ((CochainComplex.singleFunctor (ModuleCat.{0} (ZMod 4)) 0).obj
        (ModuleCat.of (ZMod 4) (ZMod 4))).d 0 1 = 0 :=
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
        (ModuleCat.of (ZMod 4) (ZMod 4)) 1 (by lia)).eq_of_tgt _ _
    rw [hFd, zero_comp, sub_zero] at hd
    change w ≫ zmodFourConeComplex.d (-1) 0 = ((2 : ℤ) • 𝟙 _) ≫ inr0 at hd
    rwa [Preadditive.zsmul_comp, id_comp] at hd
  -- Step 3: Build the `2`-multiplication cycle `ζ₀ : S1 ⟶ zmodFourConeComplex` killed by `e`.
  let w0 : ModuleCat.of (ZMod 4) (ZMod 4) ⟶ zmodFourConeComplex.X (-1) :=
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      (ModuleCat.of (ZMod 4) (ZMod 4))).inv ≫ ((2 : ℤ) • w)
  have hw0_d : ∀ (k : ℤ), (ComplexShape.up ℤ).Rel (-1) k →
      w0 ≫ zmodFourConeComplex.d (-1) k = 0 := by
    intro k hk
    have hk0 : k = 0 := by simp only [ComplexShape.up_Rel] at hk; lia
    subst hk0
    have h4S0 : (4 : ℤ) • 𝟙 (((CochainComplex.singleFunctor (ModuleCat.{0} (ZMod 4)) 0).obj
        (ModuleCat.of (ZMod 4) (ZMod 4))).X 0) = 0 := by
      let iso0 := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        (ModuleCat.of (ZMod 4) (ZMod 4))
      rw [← cancel_epi iso0.inv, comp_zero, Preadditive.comp_zsmul, comp_id,
        ← cancel_mono iso0.hom, zero_comp, Preadditive.zsmul_comp, Iso.inv_hom_id,
        four_smul_id_zmodFour]
    have h22 : ((2 : ℤ) • w) ≫ zmodFourConeComplex.d (-1) 0 = 0 := by
      rw [Preadditive.zsmul_comp, hwd, ← mul_smul]; norm_num
      rw [← id_comp inr0, ← Preadditive.zsmul_comp, h4S0, zero_comp]
    dsimp [w0]; rw [assoc, h22, comp_zero]
  let ζ₀ : S1 ⟶ zmodFourConeComplex := HomologicalComplex.mkHomFromSingle w0 hw0_d
  let ζ₁ : S1 ⟶ zmodFourConeComplex.truncLE (-1) :=
    inv (S1.ιTruncLE (-1)) ≫ CochainComplex.truncLEMap ζ₀ (-1)
  have hζ_fac : ζ₁ ≫ zmodFourConeComplex.ιTruncLE (-1) = ζ₀ := by
    dsimp [ζ₁]; rw [assoc, CochainComplex.ιTruncLE_naturality, IsIso.inv_hom_id_assoc]
  have h2e : ((2 : ℤ) • w) ≫ e.f (-1) = 0 := by
    have h2wep : (2 : ℤ) • (w ≫ e.f (-1) ≫ p) = 0 := by
      have hzero : (w ≫ e.f (-1) ≫ p) ≫ (w ≫ zmodFourConeComplex.d (-1) 0) = 0 := by
        rw [assoc, assoc, ← assoc p w, hpw, id_comp, hed, comp_zero]
      rw [hwd, Preadditive.comp_zsmul] at hzero
      let snd0 : zmodFourConeComplex.X 0 ⟶
          ((CochainComplex.singleFunctor (ModuleCat.{0} (ZMod 4)) 0).obj
            (ModuleCat.of (ZMod 4) (ZMod 4))).X 0 :=
        (CochainComplex.mappingCone.snd zmodFourDoubleSingleMap).v 0 0 (add_zero 0)
      have hinr_mono : inr0 ≫ snd0 = 𝟙 _ :=
        CochainComplex.mappingCone.inr_f_snd_v zmodFourDoubleSingleMap 0
      have hsnd : ((2 : ℤ) • ((w ≫ e.f (-1) ≫ p) ≫ inr0)) ≫ snd0 = 0 ≫ snd0 :=
        congrArg (· ≫ snd0) hzero
      rwa [zero_comp, Preadditive.zsmul_comp, assoc, hinr_mono, comp_id] at hsnd
    calc
      ((2 : ℤ) • w) ≫ e.f (-1)
        = (2 : ℤ) • (w ≫ e.f (-1) ≫ 𝟙 _) := by rw [comp_id, Preadditive.zsmul_comp]
      _ = (2 : ℤ) • ((w ≫ e.f (-1) ≫ p) ≫ w) := by rw [← hpw]; simp only [assoc]
      _ = ((2 : ℤ) • (w ≫ e.f (-1) ≫ p)) ≫ w := (Preadditive.zsmul_comp _ _ _).symm
      _ = 0 := by rw [h2wep, zero_comp]
  have hζe_zero : ζ₁ ≫ zmodFourConeComplex.ιTruncLE (-1) ≫ e = 0 := by
    rw [← assoc, hζ_fac]
    apply HomologicalComplex.from_single_hom_ext
    simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f_apply]
    change (HomologicalComplex.mkHomFromSingle w0 hw0_d).f (-1) ≫ e.f (-1) = 0
    rw [HomologicalComplex.mkHomFromSingle_f, assoc]; dsimp [w0]
    rw [assoc, h2e, comp_zero, comp_zero]
  -- Step 4: Any null-homotopy of `ζ₀` forces `2 = 0` in `ZMod 4`, a contradiction.
  obtain ⟨ho⟩ := hho ζ₁ hζe_zero
  rw [hζ_fac] at ho
  have hdNext : dNext (-1) ho.hom = 0 := by
    rw [dNext_eq ho.hom (show (ComplexShape.up ℤ).Rel (-1) 0 by simp),
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (-1)
        (ModuleCat.of (ZMod 4) (ZMod 4)) 0 (by lia)).eq_of_tgt (S1.d (-1) 0) 0, zero_comp]
  have hprevD : prevD (-1) ho.hom = 0 := by
    rw [prevD_eq ho.hom (show (ComplexShape.up ℤ).Rel (-2) (-1) by simp)]
    have hK2 : IsZero (zmodFourConeComplex.X (-2)) := by
      dsimp [zmodFourConeComplex]; rw [CochainComplex.mappingCone.isZero_X_iff]
      exact ⟨HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
          (ModuleCat.of (ZMod 4) (ZMod 4)) (-2 + 1) (by lia),
        HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
          (ModuleCat.of (ZMod 4) (ZMod 4)) (-2) (by lia)⟩
    rw [hK2.eq_of_src (zmodFourConeComplex.d (-2) (-1)) 0, comp_zero]
  have hζ_m1 : ζ₀.f (-1) = 0 := by
    simpa only [hdNext, hprevD, HomologicalComplex.zero_f_apply, add_zero] using ho.comm (-1)
  have h2id : (2 : ℤ) • 𝟙 (ModuleCat.of (ZMod 4) (ZMod 4)) = 0 := by
    have h1 :
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-1)
            (ModuleCat.of (ZMod 4) (ZMod 4))).inv ≫
          ζ₀.f (-1) ≫ p ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
            (ModuleCat.of (ZMod 4) (ZMod 4))).hom = 0 := by rw [hζ_m1, zero_comp, comp_zero]
    change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-1)
        (ModuleCat.of (ZMod 4) (ZMod 4))).inv ≫
      (HomologicalComplex.mkHomFromSingle w0 hw0_d).f (-1) ≫ p ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        (ModuleCat.of (ZMod 4) (ZMod 4))).hom = 0 at h1
    rw [HomologicalComplex.mkHomFromSingle_f, assoc, Iso.inv_hom_id_assoc] at h1
    dsimp [w0] at h1
    rwa [assoc, ← assoc ((2 : ℤ) • w) p, Preadditive.zsmul_comp, hwp, Preadditive.zsmul_comp,
      id_comp, Preadditive.comp_zsmul, Iso.inv_hom_id] at h1
  have hval := congrArg (fun f : ModuleCat.of (ZMod 4) (ZMod 4) ⟶ _ ↦ f (1 : ZMod 4)) h2id
  change (2 : ℤ) • (1 : ZMod 4) = 0 at hval
  exact absurd hval (by decide)

variable [HasDerivedCategory.{w} (ModuleCat.{0} (ZMod 4))]

/-- Non-split object `Q.obj zmodFourConeComplex` in `DerivedCategory (ModuleCat.{0} (ZMod 4))`. -/
@[expose] noncomputable def derivedZModFourConeWitness : DerivedCategory (ModuleCat.{0} (ZMod 4)) :=
  DerivedCategory.Q.obj zmodFourConeComplex

/-- Definitional unfolding of `derivedZModFourConeWitness`. -/
theorem derivedZModFourConeWitness_def :
    (derivedZModFourConeWitness : DerivedCategory (ModuleCat.{0} (ZMod 4))) =
      DerivedCategory.Q.obj zmodFourConeComplex := rfl

private lemma zmodFourCone_no_truncLE_retraction
    (hkproj : zmodFourConeComplex.IsKProjective)
    (r' : DerivedCategory.Q.obj zmodFourConeComplex ⟶
      DerivedCategory.Q.obj (zmodFourConeComplex.truncLE (-1)))
    (hr' : DerivedCategory.Q.map (zmodFourConeComplex.ιTruncLE (-1)) ≫ r' = 𝟙 _) : False := by
  have : zmodFourConeComplex.IsKProjective := hkproj
  let rQh :
      DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj zmodFourConeComplex) ⟶
        DerivedCategory.Qh.obj
          ((HomotopyCategory.quotient _ _).obj (zmodFourConeComplex.truncLE (-1))) :=
    (DerivedCategory.quotientCompQhIso _).hom.app zmodFourConeComplex ≫ r' ≫
      (DerivedCategory.quotientCompQhIso _).inv.app (zmodFourConeComplex.truncLE (-1))
  obtain ⟨ρbar, hρbar⟩ :=
    (CochainComplex.IsKProjective.Qh_map_bijective zmodFourConeComplex _).surjective rQh
  obtain ⟨ρ, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective ρbar
  have hQρ : DerivedCategory.Q.map ρ = r' := by
    have hnat := DerivedCategory.quotientCompQhIso_hom_naturality ρ
    simp only [Functor.comp_obj] at hnat
    rw [← cancel_epi ((DerivedCategory.quotientCompQhIso _).hom.app zmodFourConeComplex), ← hnat,
      hρbar]
    simp [rQh]
  refine zmodFourCone_no_cochain_factorization ρ fun ζ₁ hzero ↦ ?_
  let S1 : CochainComplex (ModuleCat.{0} (ZMod 4)) ℤ :=
    (HomologicalComplex.single (ModuleCat.{0} (ZMod 4)) (ComplexShape.up ℤ) (-1)).obj
      (ModuleCat.of (ZMod 4) (ZMod 4))
  have : ∀ k : ℤ, Projective (S1.X k) := projective_single_zmodFour (-1)
  have : S1.IsKProjective := CochainComplex.isKProjective_of_projective S1 (-1)
  let ζ₀ : S1 ⟶ zmodFourConeComplex := ζ₁ ≫ zmodFourConeComplex.ιTruncLE (-1)
  have hQζ : DerivedCategory.Q.map ζ₀ = 0 := by
    calc
      DerivedCategory.Q.map ζ₀
        = DerivedCategory.Q.map ζ₁ ≫
            (DerivedCategory.Q.map (zmodFourConeComplex.ιTruncLE (-1)) ≫ r') ≫
            DerivedCategory.Q.map (zmodFourConeComplex.ιTruncLE (-1)) := by
            rw [Functor.map_comp, hr', id_comp]
      _ = DerivedCategory.Q.map (ζ₁ ≫ zmodFourConeComplex.ιTruncLE (-1) ≫
            ρ ≫ zmodFourConeComplex.ιTruncLE (-1)) := by
            rw [← hQρ]; simp only [Functor.map_comp, assoc]
      _ = 0 := by rw [hzero, Functor.map_zero]
  have hquot : (HomotopyCategory.quotient _ _).map ζ₀ = 0 := by
    apply (CochainComplex.IsKProjective.Qh_map_bijective S1 _).injective
    rw [Functor.map_zero]
    have hnat := DerivedCategory.quotientCompQhIso_hom_naturality ζ₀
    simp only [Functor.comp_obj] at hnat
    rw [← cancel_mono ((DerivedCategory.quotientCompQhIso _).hom.app zmodFourConeComplex),
      zero_comp, hnat, hQζ, comp_zero]
  exact ⟨HomotopyCategory.homotopyOfEq ζ₀ 0
    (hquot.trans ((HomotopyCategory.quotient _ _).map_zero _ _).symm)⟩

/-- **Negative `[Nontrivial]` witness**: in `DerivedCategory (ModuleCat.{0} (ZMod 4))` with the
canonical `t`-structure `DerivedCategory.TStructure.t`, the object `derivedZModFourConeWitness`
(the mapping cone of multiplication by `2` on `(ZMod 4)[0]`) is nonzero and satisfies
`¬ DerivedCategory.TStructure.t.IsSplitAt 0`. -/
theorem not_isSplitAt_zero_derivedZModFourConeWitness :
    ¬ IsZero (derivedZModFourConeWitness : DerivedCategory (ModuleCat.{0} (ZMod 4))) ∧
      ¬ DerivedCategory.TStructure.t.IsSplitAt 0 derivedZModFourConeWitness := by
  let t : TStructure (DerivedCategory (ModuleCat.{0} (ZMod 4))) := DerivedCategory.TStructure.t
  -- Step 1: Show `zmodFourConeComplex` is bounded above and termwise projective (K-projective).
  have hS0_proj : ∀ k : ℤ, Projective
      (((CochainComplex.singleFunctor (ModuleCat.{0} (ZMod 4)) 0).obj
        (ModuleCat.of (ZMod 4) (ZMod 4))).X k) :=
    projective_single_zmodFour 0
  have : zmodFourConeComplex.IsStrictlyLE 0 :=
    CochainComplex.isStrictlyLE_mappingCone zmodFourDoubleSingleMap 0 0 0
  have hK_proj : ∀ n : ℤ, Projective (zmodFourConeComplex.X n) := fun n ↦ by
    have := hS0_proj (n + 1); have := hS0_proj n
    exact Projective.of_iso
      (HomologicalComplex.homotopyCofiber.XIsoBiprod zmodFourDoubleSingleMap n (n + 1) rfl).symm
      inferInstance
  have hkproj : zmodFourConeComplex.IsKProjective :=
    CochainComplex.isKProjective_of_projective zmodFourConeComplex 0
  -- Step 2: Compare `postnikovTriangle 0` with the canonical `truncLE (-1)` SES triangle.
  have hSES := zmodFourConeComplex.shortComplexTruncLE_shortExact (-1)
  have hTSES := DerivedCategory.triangleOfSES_distinguished hSES
  have hQtruncGE :
      t.IsGE (DerivedCategory.Q.obj (zmodFourConeComplex.shortComplexTruncLE (-1)).X₃) 0 := by
    have : QuasiIso (zmodFourConeComplex.shortComplexTruncLEX₃ToTruncGE (-1) 0 (by lia)) :=
      inferInstance
    exact t.isGE_of_iso (asIso (DerivedCategory.Q.map
      (zmodFourConeComplex.shortComplexTruncLEX₃ToTruncGE (-1) 0 (by lia)))).symm 0
  have hQtruncLE : t.IsLE (DerivedCategory.triangleOfSES hSES).obj₁ (-1) :=
    ⟨zmodFourConeComplex.truncLE (-1), Iso.refl _, inferInstance⟩
  obtain ⟨eTri, heTri⟩ := t.triangle_iso_exists
    (t.postnikovTriangle_distinguished 0 derivedZModFourConeWitness) hTSES (Iso.refl _) (-1) 0
    (t.isLE_of_le ((t.homTruncGE (0 + 1)).obj derivedZModFourConeWitness) (-(0 + 1)) (-1) (by lia))
    (t.isGE_of_ge ((t.homTruncLE 0).obj derivedZModFourConeWitness) 0 (-0) (by lia))
    hQtruncLE hQtruncGE
  -- Step 3: Rule out a retraction of `homTruncGEι 1`, hence both splitting and being zero.
  have hnot_split : ¬ t.IsSplitAt 0 derivedZModFourConeWitness := by
    rw [t.isSplitAt_iff_exists_retraction 0]
    rintro ⟨r, hr⟩
    let ιGE : (t.homTruncGE (0 + 1)).obj derivedZModFourConeWitness ⟶
        DerivedCategory.Q.obj zmodFourConeComplex :=
      (t.homTruncGEι (0 + 1)).app derivedZModFourConeWitness
    let hom1 : (t.homTruncGE (0 + 1)).obj derivedZModFourConeWitness ⟶
        DerivedCategory.Q.obj (zmodFourConeComplex.truncLE (-1)) :=
      eTri.hom.hom₁
    have : IsIso hom1 := by change IsIso eTri.hom.hom₁; infer_instance
    have hcomm1 : ιGE = hom1 ≫ DerivedCategory.Q.map (zmodFourConeComplex.ιTruncLE (-1)) := by
      have hc := eTri.hom.comm₁; rw [heTri] at hc
      change ιGE ≫ 𝟙 (DerivedCategory.Q.obj zmodFourConeComplex) =
        hom1 ≫ DerivedCategory.Q.map (zmodFourConeComplex.ιTruncLE (-1)) at hc
      rwa [comp_id] at hc
    let r0 : DerivedCategory.Q.obj zmodFourConeComplex ⟶
        (t.homTruncGE (0 + 1)).obj derivedZModFourConeWitness := r
    let r' : DerivedCategory.Q.obj zmodFourConeComplex ⟶
        DerivedCategory.Q.obj (zmodFourConeComplex.truncLE (-1)) := r0 ≫ hom1
    have hr' : DerivedCategory.Q.map (zmodFourConeComplex.ιTruncLE (-1)) ≫ r' = 𝟙 _ := by
      apply (cancel_epi hom1).mp
      have hr1 : ιGE ≫ r0 = 𝟙 _ := hr
      calc
        hom1 ≫ DerivedCategory.Q.map (zmodFourConeComplex.ιTruncLE (-1)) ≫ r'
          = ((hom1 ≫ DerivedCategory.Q.map (zmodFourConeComplex.ιTruncLE (-1))) ≫ r0) ≫ hom1 := by
              change hom1 ≫ DerivedCategory.Q.map (zmodFourConeComplex.ιTruncLE (-1)) ≫ r0 ≫ hom1 =
                ((hom1 ≫ DerivedCategory.Q.map (zmodFourConeComplex.ιTruncLE (-1))) ≫ r0) ≫ hom1
              simp only [assoc]
        _ = (ιGE ≫ r0) ≫ hom1 := by rw [hcomm1]
        _ = hom1 ≫ 𝟙 _ := by rw [hr1, id_comp, comp_id]
    exact zmodFourCone_no_truncLE_retraction hkproj r' hr'
  refine ⟨fun h0 ↦ hnot_split ?_, hnot_split⟩
  exact ⟨0, ((t.homTruncLE 0).map_isZero h0).eq_of_src _ _⟩

end DerivedZModFourNegative

end Witnesses

end CategoryTheory.Triangulated.TStructure
