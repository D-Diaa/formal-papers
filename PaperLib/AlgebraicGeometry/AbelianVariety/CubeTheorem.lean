/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.AbelianVariety.LineBundle.CubeIdentity
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

import PaperLib.AlgebraicGeometry.AbelianVariety.CurveDivisor
import PaperLib.AlgebraicGeometry.AbelianVariety.GenericSlice
import PaperLib.AlgebraicGeometry.AbelianVariety.PicardSeesaw
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero
import TauCeti.AlgebraicGeometry.AbelianVariety.Product
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-!
# Theorem of the Cube for Abelian Varieties (Reduction to the Curve Case)

This module defines `CurveCubeStatement`, the statement of the curve Theorem of the Cube over an
algebraically closed field, and proves the full **Theorem of the Cube** for every abelian variety
over an arbitrary field conditionally on `CurveCubeStatement`:

* `TauCeti.AlgebraicGeometry.AbelianVariety.CurveCubeStatement`: on a triple product
  `C ×_Ω Y ×_Ω Z` over an algebraically closed field `Ω` with `C` a smooth proper connected curve
  and `Y, Z` smooth proper geometrically integral varieties, a line bundle trivial on the three
  coordinate slices `{c₀} × Y × Z`, `C × {y₀} × Z`, `C × Y × {z₀}` is trivial.
* `TauCeti.AlgebraicGeometry.AbelianVariety.satisfiesCubeIdentity_of_curveCube`: given
  `CurveCubeStatement`, every line-bundle class `L ∈ Pic(A)` on an abelian variety `A` over a
  field `K` satisfies `SatisfiesCubeIdentity A L` (`cubeDefect A L = 1`).

## Proof outline

1. If `dim A = 0`, then `A ×_K A ×_K A` has Krull dimension `0`, hence is a one-point scheme, and
   `lineBundleClass_eq_one_of_subsingleton` gives `cubeDefect A L = 1`.
2. If `dim A ≥ 1`, `exists_genericCurveSlice` yields an algebraically closed field extension
   `Ω / K`, a smooth proper connected curve `C / Ω` with an `Ω`-point `c₀`, and a `K`-morphism
   `g : C ⟶ A` mapping `c₀` to `0_A` and `genericPoint C` to `genericPoint A`.
3. Pulling back `cubeDefect A L` along `gP : (C ×_Ω A_Ω) ×_Ω A_Ω ⟶ (A ×_K A) ×_K A` gives a line
   bundle trivial on all three slices, so `CurveCubeStatement` forces it to be trivial.
4. Restricting to the generic fiber `Spec K(C) ⟶ Spec K(A)` and applying Picard injectivity under
   field extensions (`lineBundleClass_pullback_injective_of_fieldExtension`) shows that
   `cubeDefect A L` is trivial on the generic fiber of `p₂ : (A ×_K A) ×_K A ⟶ A`.
5. Since `cubeDefect A L` is also trivial along the zero section `x ↦ (0, 0, x)` of `p₂`, the
   generic-fiber seesaw (`lineBundleClass_eq_one_of_pullback_genericPoint_and_section`) concludes
   `cubeDefect A L = 1`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open TopologicalSpace TauCeti TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped CategoryTheory.MonObj AbelianVariety.Hom

universe u

/-- Statement of the curve Theorem of the Cube over an algebraically closed field `Ω`:
a line bundle on `C ×_Ω Y ×_Ω Z` that is trivial on `{c₀} × Y × Z`, `C × {y₀} × Z`,
and `C × Y × {z₀}` is trivial. -/
@[expose] def CurveCubeStatement : Prop :=
  ∀ {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {C Y Z CY P : Scheme.{u}}
    [Scheme.Over C (Spec (.of Ω))] [Scheme.Over Y (Spec (.of Ω))]
    [Scheme.Over Z (Spec (.of Ω))] [Scheme.Over CY (Spec (.of Ω))]
    [Scheme.Over P (Spec (.of Ω))]
    [IsProper (C ↘ Spec (.of Ω))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of Ω))]
    [ConnectedSpace C]
    [IsProper (Y ↘ Spec (.of Ω))] [Smooth (Y ↘ Spec (.of Ω))]
    [GeometricallyIntegral (Y ↘ Spec (.of Ω))]
    [IsProper (Z ↘ Spec (.of Ω))] [Smooth (Z ↘ Spec (.of Ω))]
    [GeometricallyIntegral (Z ↘ Spec (.of Ω))]
    {q₁ : CY ⟶ C} {q₂ : CY ⟶ Y}
    (_ : IsPullback q₁ q₂ (C ↘ Spec (.of Ω)) (Y ↘ Spec (.of Ω)))
    [Scheme.Hom.IsOver q₁ (Spec (.of Ω))] [Scheme.Hom.IsOver q₂ (Spec (.of Ω))]
    {pCY : P ⟶ CY} {pZ : P ⟶ Z}
    (_ : IsPullback pCY pZ (CY ↘ Spec (.of Ω)) (Z ↘ Spec (.of Ω)))
    [Scheme.Hom.IsOver pCY (Spec (.of Ω))] [Scheme.Hom.IsOver pZ (Spec (.of Ω))]
    (c₀ : Spec (.of Ω) ⟶ C) (_ : c₀ ≫ (C ↘ Spec (.of Ω)) = 𝟙 _)
    (y₀ : Spec (.of Ω) ⟶ Y) (_ : y₀ ≫ (Y ↘ Spec (.of Ω)) = 𝟙 _)
    (z₀ : Spec (.of Ω) ⟶ Z) (_ : z₀ ≫ (Z ↘ Spec (.of Ω)) = 𝟙 _)
    {L : LineBundleClass P},
    (∀ {T : Scheme.{u}} (φ : T ⟶ P) (t : T ⟶ Spec (.of Ω)),
      φ ≫ pCY ≫ q₁ = t ≫ c₀ → LineBundleClass.pullback φ L = 1) →
    (∀ {T : Scheme.{u}} (φ : T ⟶ P) (t : T ⟶ Spec (.of Ω)),
      φ ≫ pCY ≫ q₂ = t ≫ y₀ → LineBundleClass.pullback φ L = 1) →
    (∀ {T : Scheme.{u}} (φ : T ⟶ P) (t : T ⟶ Spec (.of Ω)),
      φ ≫ pZ = t ≫ z₀ → LineBundleClass.pullback φ L = 1) →
    L = 1

/-! ### Helper lemmas on `AbelianVariety` products and face triviality of `cubeDefect` -/

section Helpers

variable {K : Type u} [Field K]

/-- The underlying scheme of `prod A B` is a pullback of `A.toScheme` and `B.toScheme` over
`Spec K` via `prod.fst` and `prod.snd`. -/
private lemma isPullback_prod (A B : AbelianVariety K) :
    IsPullback (Hom.toSchemeHom (prod.fst A B)) (Hom.toSchemeHom (prod.snd A B))
      A.toOver.hom B.toOver.hom := by
  have h1 : Hom.toSchemeHom (prod.fst A B) =
      (eqToIso (prod_toScheme A B)).hom ≫ pullback.fst A.toOver.hom B.toOver.hom := by
    simp [Hom.toSchemeHom, Over.fst_left]
  have h2 : Hom.toSchemeHom (prod.snd A B) =
      (eqToIso (prod_toScheme A B)).hom ≫ pullback.snd A.toOver.hom B.toOver.hom := by
    simp [Hom.toSchemeHom, Over.snd_left]
  rw [h1, h2]
  exact (IsPullback.of_hasPullback A.toOver.hom B.toOver.hom).of_iso
    (eqToIso (prod_toScheme A B)).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)

/-- Pulling back `cubeDefect A L` along any scheme morphism `φ : T ⟶ (A ×_K A) ×_K A` such that
at least one of the three coordinates `φ ≫ cubeProj_i` factors through `A.zeroSection` yields
the trivial line-bundle class `1 ∈ Pic(T)`. -/
private lemma pullback_cubeDefect_eq_one_of_coord_zero
    (A : AbelianVariety K) (L : LineBundleClass A.toScheme)
    {T : Scheme.{u}} (φ : T ⟶ (prod (prod A A) A).toScheme)
    (t : T ⟶ Spec (.of K))
    (hcoord : φ ≫ Hom.toSchemeHom (cubeProj₁ A) = t ≫ A.zeroSection ∨
      φ ≫ Hom.toSchemeHom (cubeProj₂ A) = t ≫ A.zeroSection ∨
      φ ≫ Hom.toSchemeHom (cubeProj₃ A) = t ≫ A.zeroSection) :
    LineBundleClass.pullback φ (cubeDefect A L) = 1 := by
  have ht : φ ≫ (prod (prod A A) A).toOver.hom = t := by
    rcases hcoord with h | h | h
    · calc φ ≫ (prod (prod A A) A).toOver.hom
          = φ ≫ Hom.toSchemeHom (cubeProj₁ A) ≫ A.toOver.hom := by
              rw [(Hom.toOverHom (cubeProj₁ A)).w]
        _ = (t ≫ A.zeroSection) ≫ A.toOver.hom := by rw [← Category.assoc, h]
        _ = t := by rw [Category.assoc, A.zeroSection_comp_toOver_hom, Category.comp_id]
    · calc φ ≫ (prod (prod A A) A).toOver.hom
          = φ ≫ Hom.toSchemeHom (cubeProj₂ A) ≫ A.toOver.hom := by
              rw [(Hom.toOverHom (cubeProj₂ A)).w]
        _ = (t ≫ A.zeroSection) ≫ A.toOver.hom := by rw [← Category.assoc, h]
        _ = t := by rw [Category.assoc, A.zeroSection_comp_toOver_hom, Category.comp_id]
    · calc φ ≫ (prod (prod A A) A).toOver.hom
          = φ ≫ Hom.toSchemeHom (cubeProj₃ A) ≫ A.toOver.hom := by
              rw [(Hom.toOverHom (cubeProj₃ A)).w]
        _ = (t ≫ A.zeroSection) ≫ A.toOver.hom := by rw [← Category.assoc, h]
        _ = t := by rw [Category.assoc, A.zeroSection_comp_toOver_hom, Category.comp_id]
  let φO : Over.mk t ⟶ (prod (prod A A) A).toOver := Over.homMk φ ht
  let f₁ : Over.mk t ⟶ A.toOver := φO ≫ Hom.toOverHom (cubeProj₁ A)
  let f₂ : Over.mk t ⟶ A.toOver := φO ≫ Hom.toOverHom (cubeProj₂ A)
  let f₃ : Over.mk t ⟶ A.toOver := φO ≫ Hom.toOverHom (cubeProj₃ A)
  have hmul : ∀ u v : prod (prod A A) A ⟶ A,
      φ ≫ Hom.toSchemeHom (u * v) =
        ((φO ≫ Hom.toOverHom u) * (φO ≫ Hom.toOverHom v)).left := fun u v ↦ by
    have h := congrArg Over.Hom.left (show φO ≫ Hom.toOverHom (u * v) =
        (φO ≫ Hom.toOverHom u) * (φO ≫ Hom.toOverHom v) by
      rw [Hom.toOverHom_mul, MonObj.comp_mul])
    exact h
  have h123 : φ ≫ Hom.toSchemeHom (cubeProj₁ A * cubeProj₂ A * cubeProj₃ A) =
      (f₁ * f₂ * f₃).left := by
    have h := congrArg Over.Hom.left (show φO ≫ Hom.toOverHom
        (cubeProj₁ A * cubeProj₂ A * cubeProj₃ A) = f₁ * f₂ * f₃ by
      simp only [Hom.toOverHom_mul, MonObj.comp_mul, f₁, f₂, f₃])
    exact h
  have hone_left : (1 : Over.mk t ⟶ A.toOver).left = t ≫ A.zeroSection := by
    rw [CategoryTheory.Hom.one_def, Over.comp_left, Over.toUnit_left]
    rfl
  have hpull_one : LineBundleClass.pullback (1 : Over.mk t ⟶ A.toOver).left L = 1 := by
    rw [hone_left, ← LineBundleClass.pullback_comp,
      lineBundleClass_eq_one_of_subsingleton (LineBundleClass.pullback A.zeroSection L),
      LineBundleClass.pullback_one]
  have hdecomp : LineBundleClass.pullback φ (cubeDefect A L) =
      LineBundleClass.pullback (f₁ * f₂ * f₃).left L *
        (LineBundleClass.pullback (f₁ * f₂).left L)⁻¹ *
        (LineBundleClass.pullback (f₁ * f₃).left L)⁻¹ *
        (LineBundleClass.pullback (f₂ * f₃).left L)⁻¹ *
        LineBundleClass.pullback f₁.left L *
        LineBundleClass.pullback f₂.left L *
        LineBundleClass.pullback f₃.left L := by
    simp only [cubeDefect_def, LineBundleClass.pullback_mul, LineBundleClass.pullback_inv,
      LineBundleClass.pullback_comp]
    rw [h123, hmul (cubeProj₁ A) (cubeProj₂ A), hmul (cubeProj₁ A) (cubeProj₃ A),
      hmul (cubeProj₂ A) (cubeProj₃ A)]
    rfl
  rw [hdecomp]
  rcases hcoord with h | h | h
  · have hf₁ : f₁ = 1 := by ext; exact h.trans hone_left.symm
    simp only [hf₁, one_mul, mul_one, hpull_one]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_one]
    abel
  · have hf₂ : f₂ = 1 := by ext; exact h.trans hone_left.symm
    simp only [hf₂, one_mul, mul_one, hpull_one]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_one]
    abel
  · have hf₃ : f₃ = 1 := by ext; exact h.trans hone_left.symm
    simp only [hf₃, mul_one, hpull_one]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_one]
    abel

/-- An abelian variety is regular and Noetherian as a scheme. -/
private lemma isNoetherian_abelianVariety (A : AbelianVariety K) :
    AlgebraicGeometry.IsNoetherian A.toScheme := by
  have _ : CompactSpace A.toScheme := compactSpace_of_universallyClosed A.toOver.hom
  exact {}

private lemma isRegular_abelianVariety (A : AbelianVariety K) :
    IsRegular A.toScheme :=
  ⟨isRegularLocalRing_stalk_of_smooth A.toOver.hom⟩

end Helpers

/-! ### Main Theorem: Theorem of the Cube from `CurveCubeStatement` -/

/-- **Theorem of the Cube for abelian varieties** (conditional on `CurveCubeStatement`).

For every abelian variety `A` over a field `K` and every line-bundle class
`L : LineBundleClass A.toScheme`, the universal cube defect `cubeDefect A L` is trivial, i.e.,
`SatisfiesCubeIdentity A L`. -/
theorem satisfiesCubeIdentity_of_curveCube
    (hCurveCube : CurveCubeStatement.{u})
    {K : Type u} [Field K] (A : AbelianVariety K) (L : LineBundleClass A.toScheme) :
    SatisfiesCubeIdentity A L := by
  rw [satisfiesCubeIdentity_iff]
  let d : ℕ := Module.finrank K A.TangentSpace
  -- Case 1: `dim A = 0` ⇒ `(A × A) × A` is a one-point scheme, so every line bundle is trivial.
  by_cases hd0 : d = 0
  · have hAdim : A.dim = 0 := by
      rw [← finrank_tangentSpace_eq_dim A]
      change (d : WithBot ℕ∞) = 0
      simp [hd0]
    have hPdim : (prod (prod A A) A).dim = 0 := by
      simp [dim_prod, hAdim]
    have _ : Subsingleton (prod (prod A A) A).toScheme :=
      topologicalKrullDim_eq_zero_iff_subsingleton.mp hPdim
    exact lineBundleClass_eq_one_of_subsingleton (cubeDefect A L)
  -- Case 2: `d ≥ 1`. Obtain a dominant smooth proper curve slice `g : C ⟶ A` through `0_A`.
  have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
  let _ : Scheme.Over A.toScheme (Spec (.of K)) := ⟨A.toOver.hom⟩
  have _ : IsProper (A.toScheme ↘ Spec (.of K)) := A.isProper
  have _ : SmoothOfRelativeDimension d (A.toScheme ↘ Spec (.of K)) :=
    AbelianVariety.smoothOfRelativeDimension_finrank_tangentSpace A
  obtain ⟨Ω, _, _, _, C, _, _, _, _, _, c₀, hc₀, g, hg_over, hc₀_g, hg_gen⟩ :=
    exists_genericCurveSlice hd A.zeroSection A.zeroSection_comp_toOver_hom
  let fΩ : Spec (.of Ω) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  change g ≫ A.toOver.hom = (C ↘ Spec (.of Ω)) ≫ fΩ at hg_over
  -- Build `Y = A_Ω`, `CY = C ×_Ω Y`, and `PC = CY ×_Ω Y`.
  let Y : Scheme.{u} := Limits.pullback A.toOver.hom fΩ
  let πA : Y ⟶ A.toScheme := pullback.fst A.toOver.hom fΩ
  let _ : Scheme.Over Y (Spec (.of Ω)) := ⟨pullback.snd A.toOver.hom fΩ⟩
  have _ : IsProper (Y ↘ Spec (.of Ω)) :=
    inferInstanceAs (IsProper (pullback.snd A.toOver.hom fΩ))
  have _ : Smooth (Y ↘ Spec (.of Ω)) :=
    inferInstanceAs (Smooth (pullback.snd A.toOver.hom fΩ))
  have _ : GeometricallyIntegral (Y ↘ Spec (.of Ω)) :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd A.toOver.hom fΩ))
  let y₀ : Spec (.of Ω) ⟶ Y :=
    pullback.lift (fΩ ≫ A.zeroSection) (𝟙 (Spec (.of Ω))) (by
      rw [Category.assoc, A.zeroSection_comp_toOver_hom, Category.comp_id, Category.id_comp])
  have hy₀ : y₀ ≫ (Y ↘ Spec (.of Ω)) = 𝟙 (Spec (.of Ω)) := pullback.lift_snd _ _ _
  have hy₀_πA : y₀ ≫ πA = fΩ ≫ A.zeroSection := pullback.lift_fst _ _ _
  let CY : Scheme.{u} := Limits.pullback (C ↘ Spec (.of Ω)) (Y ↘ Spec (.of Ω))
  let q₁ : CY ⟶ C := pullback.fst (C ↘ Spec (.of Ω)) (Y ↘ Spec (.of Ω))
  let q₂ : CY ⟶ Y := pullback.snd (C ↘ Spec (.of Ω)) (Y ↘ Spec (.of Ω))
  let _ : Scheme.Over CY (Spec (.of Ω)) := ⟨q₁ ≫ (C ↘ Spec (.of Ω))⟩
  have hCY : IsPullback q₁ q₂ (C ↘ Spec (.of Ω)) (Y ↘ Spec (.of Ω)) :=
    IsPullback.of_hasPullback _ _
  have _ : Scheme.Hom.IsOver q₁ (Spec (.of Ω)) := ⟨rfl⟩
  have _ : Scheme.Hom.IsOver q₂ (Spec (.of Ω)) := ⟨hCY.w.symm⟩
  let PC : Scheme.{u} := Limits.pullback (CY ↘ Spec (.of Ω)) (Y ↘ Spec (.of Ω))
  let pCY : PC ⟶ CY := pullback.fst (CY ↘ Spec (.of Ω)) (Y ↘ Spec (.of Ω))
  let pZ : PC ⟶ Y := pullback.snd (CY ↘ Spec (.of Ω)) (Y ↘ Spec (.of Ω))
  let _ : Scheme.Over PC (Spec (.of Ω)) := ⟨pCY ≫ (CY ↘ Spec (.of Ω))⟩
  have hPC : IsPullback pCY pZ (CY ↘ Spec (.of Ω)) (Y ↘ Spec (.of Ω)) :=
    IsPullback.of_hasPullback _ _
  have _ : Scheme.Hom.IsOver pCY (Spec (.of Ω)) := ⟨rfl⟩
  have _ : Scheme.Hom.IsOver pZ (Spec (.of Ω)) := ⟨hPC.w.symm⟩
  -- Construct `gP : PC ⟶ (A ×_K A) ×_K A` sending `(c, y, z) ↦ ((πA y, πA z), g c)`.
  let AA : AbelianVariety K := prod A A
  let P : AbelianVariety K := prod AA A
  have hAA_pb : IsPullback (Hom.toSchemeHom (prod.fst A A)) (Hom.toSchemeHom (prod.snd A A))
      A.toOver.hom A.toOver.hom := isPullback_prod A A
  have hP_pb : IsPullback (Hom.toSchemeHom (prod.fst AA A)) (Hom.toSchemeHom (prod.snd AA A))
      AA.toOver.hom A.toOver.hom := isPullback_prod AA A
  have hπA_w : πA ≫ A.toOver.hom = (Y ↘ Spec (.of Ω)) ≫ fΩ := pullback.condition
  have hPC_Y1 : pCY ≫ q₂ ≫ (Y ↘ Spec (.of Ω)) = PC ↘ Spec (.of Ω) := by
    rw [hCY.w.symm, ← Category.assoc]
    rfl
  have hPC_Y2 : pZ ≫ (Y ↘ Spec (.of Ω)) = PC ↘ Spec (.of Ω) := hPC.w.symm
  have hPC_C : pCY ≫ q₁ ≫ (C ↘ Spec (.of Ω)) = PC ↘ Spec (.of Ω) := by
    rw [← Category.assoc]
    rfl
  let gAA : PC ⟶ AA.toScheme := hAA_pb.lift (pCY ≫ q₂ ≫ πA) (pZ ≫ πA) (by
    calc (pCY ≫ q₂ ≫ πA) ≫ A.toOver.hom
        = (pCY ≫ q₂ ≫ (Y ↘ Spec (.of Ω))) ≫ fΩ := by
            simp only [Category.assoc, hπA_w]
      _ = (PC ↘ Spec (.of Ω)) ≫ fΩ := by rw [hPC_Y1]
      _ = (pZ ≫ (Y ↘ Spec (.of Ω))) ≫ fΩ := by rw [hPC_Y2]
      _ = (pZ ≫ πA) ≫ A.toOver.hom := by simp only [Category.assoc, hπA_w])
  have hgAA_fst : gAA ≫ Hom.toSchemeHom (prod.fst A A) = pCY ≫ q₂ ≫ πA :=
    hAA_pb.lift_fst _ _ _
  have hgAA_snd : gAA ≫ Hom.toSchemeHom (prod.snd A A) = pZ ≫ πA :=
    hAA_pb.lift_snd _ _ _
  have hgAA_over : gAA ≫ AA.toOver.hom = (PC ↘ Spec (.of Ω)) ≫ fΩ := by
    calc gAA ≫ AA.toOver.hom
        = gAA ≫ Hom.toSchemeHom (prod.fst A A) ≫ A.toOver.hom := by
            rw [(Hom.toOverHom (prod.fst A A)).w]
      _ = (pCY ≫ q₂ ≫ πA) ≫ A.toOver.hom := by rw [← Category.assoc, hgAA_fst]
      _ = (pCY ≫ q₂ ≫ (Y ↘ Spec (.of Ω))) ≫ fΩ := by simp only [Category.assoc, hπA_w]
      _ = (PC ↘ Spec (.of Ω)) ≫ fΩ := by rw [hPC_Y1]
  let gP : PC ⟶ P.toScheme := hP_pb.lift gAA (pCY ≫ q₁ ≫ g) (by
    calc gAA ≫ AA.toOver.hom
        = (PC ↘ Spec (.of Ω)) ≫ fΩ := hgAA_over
      _ = (pCY ≫ q₁ ≫ (C ↘ Spec (.of Ω))) ≫ fΩ := by rw [hPC_C]
      _ = (pCY ≫ q₁ ≫ g) ≫ A.toOver.hom := by simp only [Category.assoc, hg_over])
  have hgP_fst : gP ≫ Hom.toSchemeHom (prod.fst AA A) = gAA := hP_pb.lift_fst _ _ _
  have hgP_snd : gP ≫ Hom.toSchemeHom (prod.snd AA A) = pCY ≫ q₁ ≫ g := hP_pb.lift_snd _ _ _
  have hgP_q1 : gP ≫ Hom.toSchemeHom (cubeProj₁ A) = pCY ≫ q₂ ≫ πA := by
    rw [cubeProj₁_def, Hom.toSchemeHom_comp, ← Category.assoc, hgP_fst, hgAA_fst]
  have hgP_q2 : gP ≫ Hom.toSchemeHom (cubeProj₂ A) = pZ ≫ πA := by
    rw [cubeProj₂_def, Hom.toSchemeHom_comp, ← Category.assoc, hgP_fst, hgAA_snd]
  have hgP_q3 : gP ≫ Hom.toSchemeHom (cubeProj₃ A) = pCY ≫ q₁ ≫ g := by
    rw [cubeProj₃_def, hgP_snd]
  -- Step 3: Apply `hCurveCube` to `gP^* (cubeDefect A L)` on `PC = (C ×_Ω A_Ω) ×_Ω A_Ω`.
  have hPC_triv : LineBundleClass.pullback gP (cubeDefect A L) = 1 := by
    refine hCurveCube hCY hPC c₀ hc₀ y₀ hy₀ y₀ hy₀ ?_ ?_ ?_
    · intro T φ t hφ
      rw [LineBundleClass.pullback_comp]
      refine pullback_cubeDefect_eq_one_of_coord_zero A L (φ ≫ gP) (t ≫ fΩ) (Or.inr (Or.inr ?_))
      calc (φ ≫ gP) ≫ Hom.toSchemeHom (cubeProj₃ A)
          = (φ ≫ pCY ≫ q₁) ≫ g := by simp only [Category.assoc, hgP_q3]
        _ = (t ≫ c₀) ≫ g := by rw [hφ]
        _ = (t ≫ fΩ) ≫ A.zeroSection := by simp only [Category.assoc, hc₀_g, fΩ]
    · intro T φ t hφ
      rw [LineBundleClass.pullback_comp]
      refine pullback_cubeDefect_eq_one_of_coord_zero A L (φ ≫ gP) (t ≫ fΩ) (Or.inl ?_)
      calc (φ ≫ gP) ≫ Hom.toSchemeHom (cubeProj₁ A)
          = (φ ≫ pCY ≫ q₂) ≫ πA := by simp only [Category.assoc, hgP_q1]
        _ = (t ≫ y₀) ≫ πA := by rw [hφ]
        _ = (t ≫ fΩ) ≫ A.zeroSection := by simp only [Category.assoc, hy₀_πA]
    · intro T φ t hφ
      rw [LineBundleClass.pullback_comp]
      refine pullback_cubeDefect_eq_one_of_coord_zero A L (φ ≫ gP) (t ≫ fΩ) (Or.inr (Or.inl ?_))
      calc (φ ≫ gP) ≫ Hom.toSchemeHom (cubeProj₂ A)
          = (φ ≫ pZ) ≫ πA := by simp only [Category.assoc, hgP_q2]
        _ = (t ≫ y₀) ≫ πA := by rw [hφ]
        _ = (t ≫ fΩ) ≫ A.zeroSection := by simp only [Category.assoc, hy₀_πA]
  -- Step 4: `(gP, pCY ≫ q₁)` exhibits `PC` as the pullback of `P ⟶ A` along `g : C ⟶ A`.
  let pC : PC ⟶ C := pCY ≫ q₁
  let p₂ : P.toScheme ⟶ A.toScheme := Hom.toSchemeHom (prod.snd AA A)
  have hPC_pb_w : gP ≫ p₂ = pC ≫ g := by
    simp only [p₂, pC, hgP_snd, Category.assoc]
  have hPC_pb_g : IsPullback gP pC p₂ g := by
    let liftPC : ∀ s : PullbackCone p₂ g, s.pt ⟶ PC := fun s ↦
      have hu1_over : (s.fst ≫ Hom.toSchemeHom (cubeProj₁ A)) ≫ A.toOver.hom =
          (s.snd ≫ (C ↘ Spec (.of Ω))) ≫ fΩ := by
        calc (s.fst ≫ Hom.toSchemeHom (cubeProj₁ A)) ≫ A.toOver.hom
            = s.fst ≫ P.toOver.hom := by
                rw [Category.assoc, (Hom.toOverHom (cubeProj₁ A)).w]
          _ = (s.fst ≫ p₂) ≫ A.toOver.hom := by
                rw [Category.assoc, (Hom.toOverHom (prod.snd AA A)).w]
          _ = (s.snd ≫ g) ≫ A.toOver.hom := by rw [s.condition]
          _ = (s.snd ≫ (C ↘ Spec (.of Ω))) ≫ fΩ := by simp only [Category.assoc, hg_over]
      have hu2_over : (s.fst ≫ Hom.toSchemeHom (cubeProj₂ A)) ≫ A.toOver.hom =
          (s.snd ≫ (C ↘ Spec (.of Ω))) ≫ fΩ := by
        calc (s.fst ≫ Hom.toSchemeHom (cubeProj₂ A)) ≫ A.toOver.hom
            = s.fst ≫ P.toOver.hom := by
                rw [Category.assoc, (Hom.toOverHom (cubeProj₂ A)).w]
          _ = (s.fst ≫ p₂) ≫ A.toOver.hom := by
                rw [Category.assoc, (Hom.toOverHom (prod.snd AA A)).w]
          _ = (s.snd ≫ g) ≫ A.toOver.hom := by rw [s.condition]
          _ = (s.snd ≫ (C ↘ Spec (.of Ω))) ≫ fΩ := by simp only [Category.assoc, hg_over]
      let u1Y : s.pt ⟶ Y := pullback.lift (s.fst ≫ Hom.toSchemeHom (cubeProj₁ A))
        (s.snd ≫ (C ↘ Spec (.of Ω))) hu1_over
      let u2Y : s.pt ⟶ Y := pullback.lift (s.fst ≫ Hom.toSchemeHom (cubeProj₂ A))
        (s.snd ≫ (C ↘ Spec (.of Ω))) hu2_over
      have hw1 : s.snd ≫ (C ↘ Spec (.of Ω)) = u1Y ≫ (Y ↘ Spec (.of Ω)) :=
        (pullback.lift_snd _ _ _).symm
      let wCY : s.pt ⟶ CY := pullback.lift s.snd u1Y hw1
      have hw2 : wCY ≫ (CY ↘ Spec (.of Ω)) = u2Y ≫ (Y ↘ Spec (.of Ω)) := by
        change (wCY ≫ q₁) ≫ (C ↘ Spec (.of Ω)) = u2Y ≫ pullback.snd _ _
        rw [pullback.lift_fst, pullback.lift_snd]
      pullback.lift wCY u2Y hw2
    have hlift_pCY (s : PullbackCone p₂ g) : liftPC s ≫ pCY ≫ q₁ = s.snd :=
      (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)
    have hlift_q2 (s : PullbackCone p₂ g) :
        liftPC s ≫ pCY ≫ q₂ ≫ πA = s.fst ≫ Hom.toSchemeHom (cubeProj₁ A) :=
      (pullback.lift_fst_assoc _ _ _ _).trans
        ((pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_fst _ _ _))
    have hlift_pZ (s : PullbackCone p₂ g) :
        liftPC s ≫ pZ ≫ πA = s.fst ≫ Hom.toSchemeHom (cubeProj₂ A) :=
      (pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)
    have hlift_over (s : PullbackCone p₂ g) :
        liftPC s ≫ (PC ↘ Spec (.of Ω)) = s.snd ≫ (C ↘ Spec (.of Ω)) := by
      calc liftPC s ≫ (PC ↘ Spec (.of Ω))
          = (liftPC s ≫ pCY ≫ q₁) ≫ (C ↘ Spec (.of Ω)) := by simp only [← hPC_C, Category.assoc]
        _ = s.snd ≫ (C ↘ Spec (.of Ω)) := by rw [hlift_pCY s]
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hPC_pb_w liftPC
      (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm1 hm2 ↦ ?_))
    · apply hP_pb.hom_ext
      · rw [Category.assoc, hgP_fst]
        apply hAA_pb.hom_ext
        · calc liftPC s ≫ gAA ≫ Hom.toSchemeHom (prod.fst A A)
              = liftPC s ≫ pCY ≫ q₂ ≫ πA := by rw [hgAA_fst]
            _ = s.fst ≫ Hom.toSchemeHom (cubeProj₁ A) := hlift_q2 s
            _ = (s.fst ≫ Hom.toSchemeHom (prod.fst AA A)) ≫ Hom.toSchemeHom (prod.fst A A) := by
                rw [cubeProj₁_def, Hom.toSchemeHom_comp, Category.assoc]
        · calc liftPC s ≫ gAA ≫ Hom.toSchemeHom (prod.snd A A)
              = liftPC s ≫ pZ ≫ πA := by rw [hgAA_snd]
            _ = s.fst ≫ Hom.toSchemeHom (cubeProj₂ A) := hlift_pZ s
            _ = (s.fst ≫ Hom.toSchemeHom (prod.fst AA A)) ≫ Hom.toSchemeHom (prod.snd A A) := by
                rw [cubeProj₂_def, Hom.toSchemeHom_comp, Category.assoc]
      · calc liftPC s ≫ gP ≫ Hom.toSchemeHom (prod.snd AA A)
            = (liftPC s ≫ pCY ≫ q₁) ≫ g := by simp only [Category.assoc, hgP_snd]
          _ = s.snd ≫ g := by rw [hlift_pCY s]
          _ = s.fst ≫ Hom.toSchemeHom (prod.snd AA A) := s.condition.symm
    · exact hlift_pCY s
    · have hm_over : m ≫ (PC ↘ Spec (.of Ω)) = s.snd ≫ (C ↘ Spec (.of Ω)) := by
        calc m ≫ (PC ↘ Spec (.of Ω))
            = (m ≫ pC) ≫ (C ↘ Spec (.of Ω)) := by simp only [pC, ← hPC_C, Category.assoc]
          _ = s.snd ≫ (C ↘ Spec (.of Ω)) := by rw [hm2]
      apply hPC.hom_ext
      · apply hCY.hom_ext
        · calc (m ≫ pCY) ≫ q₁
              = m ≫ pC := by simp only [pC, Category.assoc]
            _ = s.snd := hm2
            _ = (liftPC s ≫ pCY) ≫ q₁ := by rw [Category.assoc, hlift_pCY s]
        · apply pullback.hom_ext
          · calc ((m ≫ pCY) ≫ q₂) ≫ πA
                = (m ≫ gP) ≫ Hom.toSchemeHom (cubeProj₁ A) := by simp only [Category.assoc, hgP_q1]
              _ = s.fst ≫ Hom.toSchemeHom (cubeProj₁ A) := by rw [hm1]
              _ = ((liftPC s ≫ pCY) ≫ q₂) ≫ πA := by simp only [Category.assoc, hlift_q2 s]
          · calc ((m ≫ pCY) ≫ q₂) ≫ (Y ↘ Spec (.of Ω))
                = m ≫ (PC ↘ Spec (.of Ω)) := by simp only [Category.assoc, hPC_Y1]
              _ = s.snd ≫ (C ↘ Spec (.of Ω)) := hm_over
              _ = liftPC s ≫ (PC ↘ Spec (.of Ω)) := (hlift_over s).symm
              _ = ((liftPC s ≫ pCY) ≫ q₂) ≫ (Y ↘ Spec (.of Ω)) := by
                    simp only [Category.assoc, hPC_Y1]
      · apply pullback.hom_ext
        · calc (m ≫ pZ) ≫ πA
              = (m ≫ gP) ≫ Hom.toSchemeHom (cubeProj₂ A) := by simp only [Category.assoc, hgP_q2]
            _ = s.fst ≫ Hom.toSchemeHom (cubeProj₂ A) := by rw [hm1]
            _ = (liftPC s ≫ pZ) ≫ πA := by simp only [Category.assoc, hlift_pZ s]
        · calc (m ≫ pZ) ≫ (Y ↘ Spec (.of Ω))
              = m ≫ (PC ↘ Spec (.of Ω)) := by simp only [Category.assoc, hPC_Y2]
            _ = s.snd ≫ (C ↘ Spec (.of Ω)) := hm_over
            _ = liftPC s ≫ (PC ↘ Spec (.of Ω)) := (hlift_over s).symm
            _ = (liftPC s ≫ pZ) ≫ (Y ↘ Spec (.of Ω)) := by simp only [Category.assoc, hPC_Y2]
  -- Step 5: Restrict to the generic fibers `Pη` over `K(A)` and `PCη` over `K(C)`.
  let ηA : A.toScheme := genericPoint A.toScheme
  let ηC : C := genericPoint C
  let Pη : Scheme.{u} := Limits.pullback p₂ (A.toScheme.fromSpecResidueField ηA)
  let gη : Pη ⟶ P.toScheme := pullback.fst p₂ (A.toScheme.fromSpecResidueField ηA)
  let qη : Pη ⟶ Spec (A.toScheme.residueField ηA) :=
    pullback.snd p₂ (A.toScheme.fromSpecResidueField ηA)
  have hPη : IsPullback gη qη p₂ (A.toScheme.fromSpecResidueField ηA) :=
    IsPullback.of_hasPullback _ _
  let PCη : Scheme.{u} := Limits.pullback pC (C.fromSpecResidueField ηC)
  let jC : PCη ⟶ PC := pullback.fst pC (C.fromSpecResidueField ηC)
  let qCη : PCη ⟶ Spec (C.residueField ηC) := pullback.snd pC (C.fromSpecResidueField ηC)
  have hPCη : IsPullback jC qCη pC (C.fromSpecResidueField ηC) :=
    IsPullback.of_hasPullback _ _
  let kA : Type u := A.toScheme.residueField ηA
  let kC : Type u := C.residueField ηC
  let hResHom : A.toScheme.residueField ηA ⟶ C.residueField ηC :=
    (A.toScheme.residueFieldCongr hg_gen.symm).hom ≫ g.residueFieldMap ηC
  have hRes_comm : Spec.map hResHom ≫ A.toScheme.fromSpecResidueField ηA =
      C.fromSpecResidueField ηC ≫ g := by
    dsimp only [hResHom]
    rw [Spec.map_comp, Category.assoc, Scheme.residueFieldCongr_fromSpecResidueField,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  let _ : Algebra kA kC := hResHom.hom.toAlgebra
  let eKA : CommRingCat.of kA ≅ A.toScheme.residueField ηA :=
    { hom := CommRingCat.ofHom (RingHom.id kA)
      inv := CommRingCat.ofHom (RingHom.id kA)
      hom_inv_id := rfl
      inv_hom_id := rfl }
  let eKC : CommRingCat.of kC ≅ C.residueField ηC :=
    { hom := CommRingCat.ofHom (RingHom.id kC)
      inv := CommRingCat.ofHom (RingHom.id kC)
      hom_inv_id := rfl
      inv_hom_id := rfl }
  let fExt : PCη ⟶ Pη := pullback.lift (jC ≫ gP) (qCη ≫ Spec.map hResHom) (by
    calc (jC ≫ gP) ≫ p₂
        = (jC ≫ pC) ≫ g := by simp only [Category.assoc, hPC_pb_g.w]
      _ = (qCη ≫ C.fromSpecResidueField ηC) ≫ g := by rw [hPCη.w]
      _ = (qCη ≫ Spec.map hResHom) ≫ A.toScheme.fromSpecResidueField ηA := by
            rw [Category.assoc, ← hRes_comm, Category.assoc])
  have hfExt_gη : fExt ≫ gη = jC ≫ gP := pullback.lift_fst _ _ _
  have hfExt_qη : fExt ≫ qη = qCη ≫ Spec.map hResHom := pullback.lift_snd _ _ _
  have hfExt_pb_raw : IsPullback fExt qCη qη (Spec.map hResHom) := by
    have hpaste : IsPullback (jC ≫ gP) qCη p₂ (C.fromSpecResidueField ηC ≫ g) :=
      hPCη.paste_horiz hPC_pb_g
    rw [← hRes_comm] at hpaste
    refine IsPullback.of_right ?_ hfExt_qη hPη
    simpa [hfExt_gη] using hpaste
  let _ : Scheme.Over Pη (Spec (.of kA)) := ⟨qη ≫ Spec.map eKA.hom⟩
  let _ : Scheme.Over PCη (Spec (.of kC)) := ⟨qCη ≫ Spec.map eKC.hom⟩
  have hfExt_pb : IsPullback fExt (PCη ↘ Spec (.of kC)) (Pη ↘ Spec (.of kA))
      (Spec.map (CommRingCat.ofHom (algebraMap kA kC))) := by
    refine hfExt_pb_raw.of_iso (Iso.refl _) (Iso.refl _)
      (Scheme.Spec.mapIso eKC.op) (Scheme.Spec.mapIso eKA.op)
      (by simp) (by simp; rfl) (by simp; rfl) ?_
    change Spec.map hResHom ≫ Spec.map eKA.hom =
      Spec.map eKC.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap kA kC))
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
  -- Verify `Pη / kA` is proper and geometrically integral, hence satisfies Picard injectivity.
  have hPη_AA : IsPullback (gη ≫ Hom.toSchemeHom (prod.fst AA A)) (Pη ↘ Spec (.of kA))
      AA.toOver.hom (Spec.map eKA.inv ≫ A.toScheme.fromSpecResidueField ηA ≫ A.toOver.hom) := by
    have hpaste := hPη.paste_horiz hP_pb
    refine hpaste.of_iso (Iso.refl _) (Iso.refl _) (Scheme.Spec.mapIso eKA.op) (Iso.refl _)
      (by simp) (by simp; rfl) (by simp) ?_
    change (A.toScheme.fromSpecResidueField ηA ≫ A.toOver.hom) ≫ 𝟙 _ =
      Spec.map eKA.hom ≫ (Spec.map eKA.inv ≫ A.toScheme.fromSpecResidueField ηA ≫ A.toOver.hom)
    rw [← Category.assoc, ← Spec.map_comp, eKA.inv_hom_id, Spec.map_id, Category.id_comp,
      Category.comp_id]
  have _ : IsProper (Pη ↘ Spec (.of kA)) := MorphismProperty.of_isPullback hPη_AA AA.isProper
  have _ : GeometricallyIntegral (Pη ↘ Spec (.of kA)) :=
    MorphismProperty.of_isPullback hPη_AA AA.geometricallyIntegral
  have _ : IsIntegral Pη := GeometricallyIntegral.isIntegral_of_subsingleton (Pη ↘ Spec (.of kA))
  have _ : CompactSpace Pη := compactSpace_of_universallyClosed (Pη ↘ Spec (.of kA))
  have _ : QuasiSeparatedSpace Pη := quasiSeparatedSpace_of_quasiSeparated (Pη ↘ Spec (.of kA))
  have hΓPη : Function.Bijective (Pη ↘ Spec (.of kA)).appTop :=
    Pη.appTop_bijective_of_geometricallyReduced_of_geometricallyConnected kA
  have hLη : LineBundleClass.pullback gη (cubeDefect A L) = 1 := by
    apply lineBundleClass_pullback_injective_of_fieldExtension hΓPη hfExt_pb
    rw [LineBundleClass.pullback_one, LineBundleClass.pullback_comp, hfExt_gη,
      ← LineBundleClass.pullback_comp, hPC_triv, LineBundleClass.pullback_one]
  -- Step 6: Apply the Generic-Fiber Seesaw to `P = AA ×_K A` with zero section `x ↦ (0, 0, x)`.
  let σ : A.toScheme ⟶ P.toScheme := Hom.toSchemeHom (prod.lift (prod.lift 1 1) (𝟙 A))
  have hσ : σ ≫ p₂ = 𝟙 A.toScheme := by
    change Hom.toSchemeHom (prod.lift (prod.lift 1 1) (𝟙 A)) ≫
        Hom.toSchemeHom (prod.snd AA A) = 𝟙 A.toScheme
    rw [← Hom.toSchemeHom_comp, prod.lift_snd, Hom.toSchemeHom_id]
  have hLσ : LineBundleClass.pullback σ (cubeDefect A L) = 1 := by
    refine pullback_cubeDefect_eq_one_of_coord_zero A L σ A.toOver.hom (Or.inl ?_)
    change Hom.toSchemeHom (prod.lift (prod.lift 1 1) (𝟙 A)) ≫
        Hom.toSchemeHom (cubeProj₁ A) = A.toOver.hom ≫ A.zeroSection
    rw [← Hom.toSchemeHom_comp, lift_cubeProj₁, Hom.toSchemeHom_one]
  let _ : Scheme.Over AA.toScheme (Spec (.of K)) := ⟨AA.toOver.hom⟩
  have _ : GeometricallyIntegral (AA.toScheme ↘ Spec (.of K)) := AA.geometricallyIntegral
  have _ : AlgebraicGeometry.IsNoetherian A.toScheme := isNoetherian_abelianVariety A
  have _ : IsRegular A.toScheme := isRegular_abelianVariety A
  have _ : AlgebraicGeometry.IsNoetherian P.toScheme := isNoetherian_abelianVariety P
  have _ : IsRegular P.toScheme := isRegular_abelianVariety P
  exact lineBundleClass_eq_one_of_pullback_genericPoint_and_section
    (k := K) (X := AA.toScheme) (S := A.toScheme) (P := P.toScheme) (Pη := Pη)
    hP_pb hPη hσ hLη hLσ

end TauCeti.AlgebraicGeometry.AbelianVariety
