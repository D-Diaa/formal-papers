/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
public import PaperLib.CategoryTheory.Exact.QuillenExact.ObscureAxiom

import PaperLib.CategoryTheory.Exact.WeakIdempotent
import PaperLib.CategoryTheory.Triangulated.TriangleFunctor
import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated

/-!
# The 3×3 Lemma and Weak Idempotent Completeness of Pretriangulated Categories

This module develops three structural foundations for pretriangulated and triangulated
categories, proved unconditionally under standard Lean axioms:

1. **Beilinson–Bernstein–Deligne 3×3 lemma**: completing a commutative square whose four sides
   sit in distinguished triangles to a `3 × 3` diagram of distinguished triangles with commuting
   rows and columns except for a single anti-commuting bottom-right square, together with a
   horseshoe-ready corollary for lifting filtrations across distinguished triangles.
2. **Weak idempotent completeness of pretriangulated categories and retract-closed subcategories**:
   every pretriangulated category is weakly idempotent complete (Le–Chen 2007, Lemma 2.2),
   retract-closed full subcategories of weakly idempotent complete preadditive categories inherit
   weak idempotent completeness, and `PaperLib.CategoryTheory.IsWeaklyIdempotentComplete` is
   equivalent in any preadditive category to complementary-idempotent splitting (`e` splits
   whenever `𝟙 X - e` splits).
3. **Nontrivial homotopy-category witnesses**: explicit non-degenerate witnesses on
   `HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)` for weak idempotent completeness,
   retract-closed subcategories, `CategoryTheory.Triangulated.exists_nine_diagram`, and
   `CategoryTheory.Triangulated.exists_nine_diagram_of_comm_mor₃`.

## Main results

- `CategoryTheory.Triangulated.exists_nine_diagram_full`,
  `CategoryTheory.Triangulated.exists_nine_diagram`,
  `CategoryTheory.Triangulated.exists_nine_diagram_of_comm_mor₃`: Beilinson–Bernstein–Deligne
  `3 × 3` lemma (full-square and standard nine-condition forms) and horseshoe-ready `3 × 3`
  corollary.
- `CategoryTheory.isWeaklyIdempotentComplete_of_pretriangulated`,
  `CategoryTheory.instIsWeaklyIdempotentCompleteOfPretriangulated`,
  `CategoryTheory.isWeaklyIdempotentComplete_fullSubcategory_of_isStableUnderRetracts`,
  `CategoryTheory.instIsWeaklyIdempotentCompleteFullSubcategoryOfIsStableUnderRetracts`,
  `CategoryTheory.isWeaklyIdempotentComplete_iff_idempotent_splits_of_sub_splits`: Le–Chen weak
  idempotent completeness, retract-closed full-subcategory inheritance, and complementary
  idempotent-splitting equivalence.
- `CategoryTheory.Triangulated.nontrivial_homotopyCategory_rat_wic`,
  `CategoryTheory.Triangulated.exists_retractClosed_subcat_wic_homotopyCategory_rat`,
  `CategoryTheory.Triangulated.exists_nontrivial_nine_diagram_homotopyCategory_rat`,
  `CategoryTheory.Triangulated.exists_nontrivial_nine_diagram_of_comm_mor₃_homotopyCategory_rat`:
  concrete non-vacuous homotopy-category witnesses over `ℚ`.

## References

- A. A. Beilinson, J. Bernstein, P. Deligne, and O. Gabber, *Analyse et topologie sur les espaces
  singuliers. I : Faisceaux pervers*, Astérisque **100** (1982; 2nd ed. 2018), Proposition 1.1.11.
- Theo Bühler, *Exact categories*, Expo. Math. **28** (2010), 1–69,
  doi:10.1016/j.exmath.2009.04.004.
- Jue Le and Xiao-Wu Chen, *Karoubianness of a triangulated category*, J. Algebra **310** (2007),
  452–457, Lemma 2.2, doi:10.1016/j.jalgebra.2006.11.027.
- Amnon Neeman, *Triangulated Categories*, Annals of Mathematics Studies **148**, Princeton
  University Press (2001), doi:10.1515/9781400837212.
-/

public section

section NineLemma

namespace CategoryTheory.Triangulated

open Limits Preadditive Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

/-- **Beilinson–Bernstein–Deligne 3×3 lemma (full-square form)**: given a commutative square
`u₁ ≫ g = f ≫ v₁` whose four sides extend to distinguished triangles `hX`, `hY`, `h₁`, `h₂`,
there exist a third column `Triangle.mk h h₂' h₃'` and third row `Triangle.mk w₁ w₂ w₃` that are
distinguished and complete the `3 × 3` diagram so that every square commutes except the
bottom-right square, which anti-commutes (`h₃' ≫ u₃⟦1⟧' = -(w₃ ≫ f₃⟦1⟧')`). -/
theorem exists_nine_diagram_full
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ Z₁ Z₂ : C}
    {u₁ : X₁ ⟶ X₂} {u₂ : X₂ ⟶ X₃} {u₃ : X₃ ⟶ X₁⟦(1 : ℤ)⟧}
    {v₁ : Y₁ ⟶ Y₂} {v₂ : Y₂ ⟶ Y₃} {v₃ : Y₃ ⟶ Y₁⟦(1 : ℤ)⟧}
    {f : X₁ ⟶ Y₁} {f₂ : Y₁ ⟶ Z₁} {f₃ : Z₁ ⟶ X₁⟦(1 : ℤ)⟧}
    {g : X₂ ⟶ Y₂} {g₂ : Y₂ ⟶ Z₂} {g₃ : Z₂ ⟶ X₂⟦(1 : ℤ)⟧}
    (comm : u₁ ≫ g = f ≫ v₁)
    (hX : Triangle.mk u₁ u₂ u₃ ∈ distTriang C)
    (hY : Triangle.mk v₁ v₂ v₃ ∈ distTriang C)
    (h₁ : Triangle.mk f f₂ f₃ ∈ distTriang C)
    (h₂ : Triangle.mk g g₂ g₃ ∈ distTriang C) :
    ∃ (Z₃ : C) (h : X₃ ⟶ Y₃) (h₂' : Y₃ ⟶ Z₃) (h₃' : Z₃ ⟶ X₃⟦(1 : ℤ)⟧)
      (w₁ : Z₁ ⟶ Z₂) (w₂ : Z₂ ⟶ Z₃) (w₃ : Z₃ ⟶ Z₁⟦(1 : ℤ)⟧),
      Triangle.mk h h₂' h₃' ∈ distTriang C ∧
      Triangle.mk w₁ w₂ w₃ ∈ distTriang C ∧
      u₂ ≫ h = g ≫ v₂ ∧
      h ≫ v₃ = u₃ ≫ f⟦(1 : ℤ)⟧' ∧
      v₁ ≫ g₂ = f₂ ≫ w₁ ∧
      g₂ ≫ w₂ = v₂ ≫ h₂' ∧
      h₂' ≫ w₃ = v₃ ≫ f₂⟦(1 : ℤ)⟧' ∧
      f₃ ≫ u₁⟦(1 : ℤ)⟧' = w₁ ≫ g₃ ∧
      g₃ ≫ u₂⟦(1 : ℤ)⟧' = w₂ ≫ h₃' ∧
      h₃' ≫ u₃⟦(1 : ℤ)⟧' = -(w₃ ≫ f₃⟦(1 : ℤ)⟧') := by
  obtain ⟨M, d₂, d₃, hD⟩ := distinguished_cocone_triangle (u₁ ≫ g)
  obtain ⟨p₁, q₁, hp₁_comm, hp₁_d₃, hq₁_g₂, hq₁_g₃, hmem₁⟩ :=
    someOctahedron (rfl : u₁ ≫ g = u₁ ≫ g) hX h₂ hD
  obtain ⟨p₂, q₂, hp₂_comm, hp₂_f₃, hq₂_v₂, hq₂_v₃, hmem₂⟩ :=
    someOctahedron comm.symm h₁ hY hD
  let h : X₃ ⟶ Y₃ := p₁ ≫ q₂
  let w₁ : Z₁ ⟶ Z₂ := p₂ ≫ q₁
  obtain ⟨Z₃, h₂', h₃', hH⟩ := distinguished_cocone_triangle h
  obtain ⟨w₂, w₃, hw₂_comm, hw₂_h₃, hw₃_v₃, hw₃_p₁, hmem₃⟩ :=
    someOctahedron (rfl : p₁ ≫ q₂ = h) hmem₁ (rot_of_distTriang _ hmem₂) hH
  dsimp only [Triangle.mk_obj₁, Triangle.mk_mor₁, Triangle.mk_mor₃] at w₃ hw₃_v₃ hw₃_p₁ hmem₃
  refine ⟨Z₃, h, h₂', h₃', w₁, w₂, w₃, hH, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (rotate_distinguished_triangle (Triangle.mk w₁ w₂ w₃)).mpr ?_
    have hmor : -w₁⟦(1 : ℤ)⟧' = (-p₂⟦(1 : ℤ)⟧') ≫ q₁⟦(1 : ℤ)⟧' := by
      dsimp [w₁]
      rw [Functor.map_comp, neg_comp]
    have hrot : (Triangle.mk w₁ w₂ w₃).rotate =
        Triangle.mk w₂ w₃ ((-p₂⟦(1 : ℤ)⟧') ≫ q₁⟦(1 : ℤ)⟧') := by
      change Triangle.mk w₂ w₃ (-w₁⟦(1 : ℤ)⟧') = _
      rw [hmor]
    exact hrot ▸ hmem₃
  · calc
      u₂ ≫ h = (u₂ ≫ p₁) ≫ q₂ := by rw [Category.assoc]
      _ = (g ≫ d₂) ≫ q₂ := by rw [hp₁_comm]
      _ = g ≫ v₂ := by rw [Category.assoc, hq₂_v₂]
  · calc
      h ≫ v₃ = p₁ ≫ (q₂ ≫ v₃) := by rw [Category.assoc]
      _ = p₁ ≫ (d₃ ≫ f⟦(1 : ℤ)⟧') := by rw [hq₂_v₃]
      _ = u₃ ≫ f⟦(1 : ℤ)⟧' := by rw [← Category.assoc, hp₁_d₃]
  · calc
      v₁ ≫ g₂ = (v₁ ≫ d₂) ≫ q₁ := by rw [← hq₁_g₂, Category.assoc]
      _ = f₂ ≫ w₁ := by rw [← hp₂_comm, Category.assoc]
  · calc
      g₂ ≫ w₂ = d₂ ≫ (q₁ ≫ w₂) := by rw [← hq₁_g₂, Category.assoc]
      _ = v₂ ≫ h₂' := by rw [hw₂_comm, ← Category.assoc, hq₂_v₂]
  · exact hw₃_v₃
  · calc
      f₃ ≫ u₁⟦(1 : ℤ)⟧' = p₂ ≫ (d₃ ≫ u₁⟦(1 : ℤ)⟧') := by rw [← hp₂_f₃, Category.assoc]
      _ = w₁ ≫ g₃ := by rw [hq₁_g₃, ← Category.assoc]
  · exact hw₂_h₃.symm
  · calc
      h₃' ≫ u₃⟦(1 : ℤ)⟧' = (h₃' ≫ p₁⟦(1 : ℤ)⟧') ≫ d₃⟦(1 : ℤ)⟧' := by
        rw [← hp₁_d₃, Functor.map_comp, Category.assoc]
      _ = (w₃ ≫ (-p₂⟦(1 : ℤ)⟧')) ≫ d₃⟦(1 : ℤ)⟧' := by rw [hw₃_p₁]
      _ = -(w₃ ≫ f₃⟦(1 : ℤ)⟧') := by
        rw [Category.assoc, neg_comp, comp_neg, ← Functor.map_comp, hp₂_f₃]

/-- **Beilinson–Bernstein–Deligne 3×3 lemma**: given a commutative square `u₁ ≫ g = f ≫ v₁`
whose four sides extend to distinguished triangles `hX`, `hY`, `h₁`, `h₂`, there exist
distinguished triangles `Triangle.mk h h₂' h₃'` and `Triangle.mk w₁ w₂ w₃` completing the
`3 × 3` diagram with the seven commutativity/anti-commutativity relations. -/
theorem exists_nine_diagram
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ Z₁ Z₂ : C}
    {u₁ : X₁ ⟶ X₂} {u₂ : X₂ ⟶ X₃} {u₃ : X₃ ⟶ X₁⟦(1 : ℤ)⟧}
    {v₁ : Y₁ ⟶ Y₂} {v₂ : Y₂ ⟶ Y₃} {v₃ : Y₃ ⟶ Y₁⟦(1 : ℤ)⟧}
    {f : X₁ ⟶ Y₁} {f₂ : Y₁ ⟶ Z₁} {f₃ : Z₁ ⟶ X₁⟦(1 : ℤ)⟧}
    {g : X₂ ⟶ Y₂} {g₂ : Y₂ ⟶ Z₂} {g₃ : Z₂ ⟶ X₂⟦(1 : ℤ)⟧}
    (comm : u₁ ≫ g = f ≫ v₁)
    (hX : Triangle.mk u₁ u₂ u₃ ∈ distTriang C)
    (hY : Triangle.mk v₁ v₂ v₃ ∈ distTriang C)
    (h₁ : Triangle.mk f f₂ f₃ ∈ distTriang C)
    (h₂ : Triangle.mk g g₂ g₃ ∈ distTriang C) :
    ∃ (Z₃ : C) (h : X₃ ⟶ Y₃) (h₂' : Y₃ ⟶ Z₃) (h₃' : Z₃ ⟶ X₃⟦(1 : ℤ)⟧)
      (w₁ : Z₁ ⟶ Z₂) (w₂ : Z₂ ⟶ Z₃) (w₃ : Z₃ ⟶ Z₁⟦(1 : ℤ)⟧),
      Triangle.mk h h₂' h₃' ∈ distTriang C ∧
      Triangle.mk w₁ w₂ w₃ ∈ distTriang C ∧
      u₂ ≫ h = g ≫ v₂ ∧
      h ≫ v₃ = u₃ ≫ f⟦(1 : ℤ)⟧' ∧
      v₁ ≫ g₂ = f₂ ≫ w₁ ∧
      g₂ ≫ w₂ = v₂ ≫ h₂' ∧
      f₃ ≫ u₁⟦(1 : ℤ)⟧' = w₁ ≫ g₃ ∧
      g₃ ≫ u₂⟦(1 : ℤ)⟧' = w₂ ≫ h₃' ∧
      h₃' ≫ u₃⟦(1 : ℤ)⟧' = -(w₃ ≫ f₃⟦(1 : ℤ)⟧') := by
  obtain ⟨Z₃, h, h₂', h₃', w₁, w₂, w₃, hH, hW, hc₁, hc₂, hc₃, hc₄, _, hc₅, hc₆, hc₇⟩ :=
    exists_nine_diagram_full comm hX hY h₁ h₂
  exact ⟨Z₃, h, h₂', h₃', w₁, w₂, w₃, hH, hW, hc₁, hc₂, hc₃, hc₄, hc₅, hc₆, hc₇⟩

/-- **Horseshoe-ready 3×3 corollary**: given distinguished triangles
`X₁ ⟶ X ⟶ M₀X ⟶ X₁⟦1⟧`, `Z₁ ⟶ Z ⟶ M₀Z ⟶ Z₁⟦1⟧`, and `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` satisfying
`c ≫ u₂⟦1⟧' = 0` (for example whenever `Hom(Z, M₀X⟦1⟧) = 0`), there exist an object `Y₁` and
distinguished triangles `X₁ ⟶ Y₁ ⟶ Z₁ ⟶ X₁⟦1⟧` and `Y₁ ⟶ Y ⟶ M₀X ⊞ M₀Z ⟶ Y₁⟦1⟧`. -/
theorem exists_nine_diagram_of_comm_mor₃
    {X₁ X M₀X Z₁ Z M₀Z Y : C}
    {u₁ : X₁ ⟶ X} {u₂ : X ⟶ M₀X} {u₃ : M₀X ⟶ X₁⟦(1 : ℤ)⟧}
    {v₁ : Z₁ ⟶ Z} {v₂ : Z ⟶ M₀Z} {v₃ : M₀Z ⟶ Z₁⟦(1 : ℤ)⟧}
    {a : X ⟶ Y} {b : Y ⟶ Z} {c : Z ⟶ X⟦(1 : ℤ)⟧}
    (hX : Triangle.mk u₁ u₂ u₃ ∈ distTriang C)
    (hZ : Triangle.mk v₁ v₂ v₃ ∈ distTriang C)
    (hXYZ : Triangle.mk a b c ∈ distTriang C)
    (hc : c ≫ u₂⟦(1 : ℤ)⟧' = 0) :
    ∃ (Y₁ : C) (a₁ : X₁ ⟶ Y₁) (b₁ : Y₁ ⟶ Z₁) (c₁ : Z₁ ⟶ X₁⟦(1 : ℤ)⟧)
      (iY : Y₁ ⟶ Y) (pY : Y ⟶ M₀X ⊞ M₀Z) (qY : M₀X ⊞ M₀Z ⟶ Y₁⟦(1 : ℤ)⟧),
      Triangle.mk a₁ b₁ c₁ ∈ distTriang C ∧
      Triangle.mk iY pY qY ∈ distTriang C := by
  let TXYZ := (Triangle.mk a b c).rotate.rotate
  have hTXYZ : Triangle.mk TXYZ.mor₁ TXYZ.mor₂ TXYZ.mor₃ ∈ distTriang C :=
    rot_of_distTriang _ (rot_of_distTriang _ hXYZ)
  let Tbin := (binaryBiproductTriangle M₀X M₀Z).rotate.rotate
  have hTbin : Triangle.mk Tbin.mor₁ Tbin.mor₂ Tbin.mor₃ ∈ distTriang C :=
    rot_of_distTriang _ (rot_of_distTriang _ (binaryBiproductTriangle_distinguished M₀X M₀Z))
  let TX := (Triangle.shiftFunctor C 1).obj (Triangle.mk u₁ u₂ u₃).rotate
  have hTX : Triangle.mk TX.mor₁ TX.mor₂ TX.mor₃ ∈ distTriang C :=
    Triangle.shift_distinguished _ (rot_of_distTriang _ hX) 1
  let TZ := (Triangle.mk v₁ v₂ v₃).rotate
  have hTZ : Triangle.mk TZ.mor₁ TZ.mor₂ TZ.mor₃ ∈ distTriang C :=
    rot_of_distTriang _ hZ
  have hcomm : TXYZ.mor₁ ≫ TX.mor₁ = TZ.mor₁ ≫ Tbin.mor₁ := by
    change c ≫ ((1 : ℤ).negOnePow • u₂⟦(1 : ℤ)⟧') = v₂ ≫ (0 : M₀Z ⟶ M₀X⟦(1 : ℤ)⟧)
    rw [Int.negOnePow_one, Units.neg_smul, one_smul, Preadditive.comp_neg, hc, neg_zero,
      Limits.comp_zero]
  obtain ⟨Z₃, h, h₂', h₃', w₁, w₂, w₃, hH, hW, _⟩ :=
    exists_nine_diagram hcomm hTXYZ hTbin hTZ hTX
  let Y₁ : C := Z₃⟦(-1 : ℤ)⟧⟦(-1 : ℤ)⟧
  let isoShift1 (A : C) : A ≅ A⟦(1 : ℤ)⟧⟦(-1 : ℤ)⟧ :=
    (shiftEquiv C (1 : ℤ)).unitIso.app A
  let isoDouble (A : C) : A ≅ A⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧⟦(-1 : ℤ)⟧⟦(-1 : ℤ)⟧ :=
    isoShift1 A ≪≫ (shiftFunctor C (-1)).mapIso (isoShift1 (A⟦(1 : ℤ)⟧))
  let Tmid := (Triangle.shiftFunctor C (-1)).obj
    ((Triangle.shiftFunctor C (-1)).obj (Triangle.mk w₁ w₂ w₃).rotate)
  have hTmid : Tmid ∈ distTriang C :=
    Triangle.shift_distinguished _
      (Triangle.shift_distinguished _ (rot_of_distTriang _ hW) (-1)) (-1)
  let e₁ : X₁ ≅ Tmid.obj₁ := isoDouble X₁
  let e₂ : Y₁ ≅ Tmid.obj₂ := Iso.refl Y₁
  let e₃ : Z₁ ≅ Tmid.obj₃ := isoDouble Z₁
  let a₁ : X₁ ⟶ Y₁ := e₁.hom ≫ Tmid.mor₁ ≫ e₂.inv
  let b₁ : Y₁ ⟶ Z₁ := e₂.hom ≫ Tmid.mor₂ ≫ e₃.inv
  let c₁ : Z₁ ⟶ X₁⟦(1 : ℤ)⟧ := e₃.hom ≫ Tmid.mor₃ ≫ e₁.inv⟦(1 : ℤ)⟧'
  have hT₁ : Triangle.mk a₁ b₁ c₁ ∈ distTriang C :=
    isomorphic_distinguished _ hTmid _
      (Triangle.isoMk _ _ e₁ e₂ e₃ (by simp [a₁]) (by simp [b₁]) (by simp [c₁]))
  let Tvert := (Triangle.shiftFunctor C (-1)).obj (Triangle.mk h h₂' h₃').invRotate
  have hTvert : Tvert ∈ distTriang C :=
    Triangle.shift_distinguished _ (inv_rot_of_distTriang _ hH) (-1)
  let f₁ : Y₁ ≅ Tvert.obj₁ := Iso.refl Y₁
  let f₂ : Y ≅ Tvert.obj₂ := isoShift1 Y
  let f₃ : M₀X ⊞ M₀Z ≅ Tvert.obj₃ := isoShift1 (M₀X ⊞ M₀Z)
  let iY : Y₁ ⟶ Y := f₁.hom ≫ Tvert.mor₁ ≫ f₂.inv
  let pY : Y ⟶ M₀X ⊞ M₀Z := f₂.hom ≫ Tvert.mor₂ ≫ f₃.inv
  let qY : M₀X ⊞ M₀Z ⟶ Y₁⟦(1 : ℤ)⟧ := f₃.hom ≫ Tvert.mor₃ ≫ f₁.inv⟦(1 : ℤ)⟧'
  have hT₂ : Triangle.mk iY pY qY ∈ distTriang C :=
    isomorphic_distinguished _ hTvert _
      (Triangle.isoMk _ _ f₁ f₂ f₃ (by simp [iY]) (by simp [pY]) (by simp [qY]))
  exact ⟨Y₁, a₁, b₁, c₁, iY, pY, qY, hT₁, hT₂⟩

end CategoryTheory.Triangulated

end NineLemma

section WeakIdempotent

namespace CategoryTheory

open CategoryTheory.Limits Pretriangulated

universe v u

/-- **Le–Chen Lemma**: every pretriangulated category is weakly idempotent complete. -/
theorem isWeaklyIdempotentComplete_of_pretriangulated
    {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] :
    PaperLib.CategoryTheory.IsWeaklyIdempotentComplete C where
  hasCokernel_of_isSplitMono {X Y} i _ := by
    obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle i
    have hh : h = 0 := by
      have hz := comp_distTriang_mor_zero₃₁ (Triangle.mk i g h) hT
      dsimp at hz
      have hret : i⟦(1 : ℤ)⟧' ≫ (retraction i)⟦(1 : ℤ)⟧' = 𝟙 (X⟦(1 : ℤ)⟧) := by
        rw [← Functor.map_comp, IsSplitMono.id, Functor.map_id]
      calc
        h = h ≫ 𝟙 (X⟦(1 : ℤ)⟧) := (Category.comp_id h).symm
        _ = (h ≫ i⟦(1 : ℤ)⟧') ≫ (retraction i)⟦(1 : ℤ)⟧' := by
              rw [← hret, Category.assoc]
        _ = 0 := by rw [hz, zero_comp]
    obtain ⟨e, hei, hge⟩ := exists_iso_binaryBiproduct_of_distTriang (Triangle.mk i g h) hT hh
    dsimp only [Triangle.mk_obj₁, Triangle.mk_obj₂, Triangle.mk_obj₃,
      Triangle.mk_mor₁, Triangle.mk_mor₂] at e hei hge
    let s : Z ⟶ Y := biprod.inr ≫ e.inv
    have hsg : s ≫ g = 𝟙 Z := by
      simp only [s, hge, Category.assoc, Iso.inv_hom_id_assoc, biprod.inr_snd]
    have hgs : g ≫ s = 𝟙 Y - (e.hom ≫ biprod.fst) ≫ i := by
      have htot : biprod.snd ≫ (biprod.inr : Z ⟶ X ⊞ Z) = 𝟙 (X ⊞ Z) - biprod.fst ≫ biprod.inl :=
        eq_sub_of_add_eq' biprod.total
      calc
        g ≫ s = e.hom ≫ (biprod.snd ≫ biprod.inr) ≫ e.inv := by
          simp only [hge, s, Category.assoc]
        _ = e.hom ≫ (𝟙 (X ⊞ Z) - biprod.fst ≫ biprod.inl) ≫ e.inv := by rw [htot]
        _ = 𝟙 Y - (e.hom ≫ biprod.fst) ≫ (biprod.inl ≫ e.inv) := by
          simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
            Iso.hom_inv_id, Category.assoc]
        _ = 𝟙 Y - (e.hom ≫ biprod.fst) ≫ i := by
          simp only [← hei, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hEpi : Epi g := ⟨fun {T} a b hab ↦ by
      rw [← Category.id_comp a, ← hsg, Category.assoc, hab, ← Category.assoc, hsg,
        Category.id_comp]⟩
    have hig : i ≫ g = 0 := comp_distTriang_mor_zero₁₂ (Triangle.mk i g h) hT
    have hfac : ∀ {T : C} (k : Y ⟶ T), i ≫ k = 0 → g ≫ (s ≫ k) = k := fun {T} k hk ↦ by
      rw [← Category.assoc, hgs, Preadditive.sub_comp, Category.id_comp, Category.assoc, hk,
        comp_zero, sub_zero]
    exact HasColimit.mk ⟨_, CokernelCofork.IsColimit.ofπ g hig (fun k _ ↦ s ≫ k) hfac
      (fun k hk m hm ↦ by rw [← cancel_epi g, hm, hfac k hk])⟩

/-- Low-priority instance equipping every pretriangulated category with weak idempotent
completeness. -/
instance (priority := 50) instIsWeaklyIdempotentCompleteOfPretriangulated
    {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] :
    PaperLib.CategoryTheory.IsWeaklyIdempotentComplete C :=
  isWeaklyIdempotentComplete_of_pretriangulated

/-- A full subcategory `P.FullSubcategory` determined by an object property `P` stable under
retracts in a weakly idempotent complete preadditive category is weakly idempotent complete. -/
theorem isWeaklyIdempotentComplete_fullSubcategory_of_isStableUnderRetracts
    {C : Type u} [Category.{v} C] [Preadditive C]
    [PaperLib.CategoryTheory.IsWeaklyIdempotentComplete C]
    (P : ObjectProperty C) [P.IsStableUnderRetracts] :
    PaperLib.CategoryTheory.IsWeaklyIdempotentComplete P.FullSubcategory := by
  refine ((isWeaklyIdempotentComplete_tfae P.FullSubcategory).out 1 4).mpr ?_
  intro Y X s hs
  have : IsSplitMono s.hom :=
    ⟨⟨(retraction s).hom, congrArg InducedCategory.Hom.hom (IsSplitMono.id s)⟩⟩
  obtain ⟨Q, q, hsq, ⟨sp⟩⟩ := IsWeaklyIdempotentComplete.exists_splitting_of_isSplitMono s.hom
  let Qsub : P.FullSubcategory := ⟨Q, P.prop_of_retract ⟨sp.s, q, sp.s_g⟩ X.property⟩
  let qsub : X ⟶ Qsub := ObjectProperty.homMk q
  have hsqsub : s ≫ qsub = 0 := ObjectProperty.hom_ext _ hsq
  exact ⟨Qsub, qsub, hsqsub, ⟨{
    r := ObjectProperty.homMk sp.r
    s := ObjectProperty.homMk sp.s
    f_r := ObjectProperty.hom_ext _ sp.f_r
    s_g := ObjectProperty.hom_ext _ sp.s_g
    id := ObjectProperty.hom_ext _ sp.id }⟩⟩

/-- Low-priority instance transferring weak idempotent completeness to retract-closed full
subcategories of weakly idempotent complete preadditive categories. -/
instance (priority := 50) instIsWeaklyIdempotentCompleteFullSubcategoryOfIsStableUnderRetracts
    {C : Type u} [Category.{v} C] [Preadditive C]
    [PaperLib.CategoryTheory.IsWeaklyIdempotentComplete C]
    (P : ObjectProperty C) [P.IsStableUnderRetracts] :
    PaperLib.CategoryTheory.IsWeaklyIdempotentComplete P.FullSubcategory :=
  isWeaklyIdempotentComplete_fullSubcategory_of_isStableUnderRetracts P

/-- A preadditive category `C` is weakly idempotent complete if and only if for every idempotent
`e : X ⟶ X` (`e ≫ e = e`), whenever `𝟙 X - e` splits (`𝟙 X - e = r ≫ s` with `s ≫ r = 𝟙 Y`),
`e` also splits (`e = p ≫ i` with `i ≫ p = 𝟙 Z`). -/
theorem isWeaklyIdempotentComplete_iff_idempotent_splits_of_sub_splits
    (C : Type u) [Category.{v} C] [Preadditive C] :
    PaperLib.CategoryTheory.IsWeaklyIdempotentComplete C ↔
      ∀ (X : C) (e : X ⟶ X), e ≫ e = e →
        (∃ (Y : C) (r : X ⟶ Y) (s : Y ⟶ X), 𝟙 X - e = r ≫ s ∧ s ≫ r = 𝟙 Y) →
        (∃ (Z : C) (p : X ⟶ Z) (i : Z ⟶ X), e = p ≫ i ∧ i ≫ p = 𝟙 Z) := by
  refine ⟨fun hwic X e _ ⟨Y, r, s, hsub, hsr⟩ ↦ ?_, fun hsplits ↦ ⟨fun {Y X} s _ ↦ ?_⟩⟩
  · have : IsSplitMono s := ⟨⟨r, hsr⟩⟩
    have : HasCokernel s := hwic.hasCokernel_of_isSplitMono s
    have he_eq : e = 𝟙 X - r ≫ s := by rw [← hsub, sub_sub_cancel]
    have hse : s ≫ e = 0 := by
      rw [he_eq, Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hsr,
        Category.id_comp, sub_self]
    refine ⟨cokernel s, cokernel.π s, cokernel.desc s e hse, (cokernel.π_desc s e hse).symm, ?_⟩
    rw [← cancel_epi (cokernel.π s), ← Category.assoc, cokernel.π_desc, Category.comp_id,
      he_eq, Preadditive.sub_comp, Category.id_comp, Category.assoc, cokernel.condition,
      comp_zero, sub_zero]
  · let r : X ⟶ Y := retraction s
    have hsr : s ≫ r = 𝟙 Y := IsSplitMono.id s
    let e : X ⟶ X := 𝟙 X - r ≫ s
    have he : e ≫ e = e := by
      simp only [e, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
        Category.comp_id, Category.assoc, reassoc_of% hsr, sub_self, sub_zero]
    have hsub : 𝟙 X - e = r ≫ s := sub_sub_cancel (𝟙 X) (r ≫ s)
    obtain ⟨Z, p, i, hpi, hip⟩ := hsplits X e he ⟨Y, r, s, hsub, hsr⟩
    have hMono : Mono i := ⟨fun a b hab ↦ by
      rw [← Category.comp_id a, ← hip, ← Category.assoc, hab, Category.assoc, hip,
        Category.comp_id]⟩
    have hsp : s ≫ p = 0 := by
      rw [← cancel_mono i, Category.assoc, ← hpi, zero_comp]
      simp only [e, Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hsr,
        Category.id_comp, sub_self]
    have hEpi : Epi p := ⟨fun a b hab ↦ by
      rw [← Category.id_comp a, ← hip, Category.assoc, hab, ← Category.assoc, hip,
        Category.id_comp]⟩
    have hfac : ∀ {T : C} (k : X ⟶ T), s ≫ k = 0 → p ≫ (i ≫ k) = k := fun {T} k hk ↦ by
      rw [← Category.assoc, ← hpi]
      simp only [e, Preadditive.sub_comp, Category.id_comp, Category.assoc, hk, comp_zero,
        sub_zero]
    exact HasColimit.mk ⟨_, CokernelCofork.IsColimit.ofπ p hsp (fun k _ ↦ i ≫ k) hfac
      (fun k hk m hm ↦ by rw [← cancel_epi p, hm, hfac k hk])⟩

end CategoryTheory

end WeakIdempotent

section Witnesses

namespace CategoryTheory.Triangulated

open Limits Pretriangulated ZeroObject

private lemma not_isZero_single_rat (n : ℤ) :
    ¬ IsZero ((HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)) :=
  fun h ↦ not_subsingleton ℚ <| ModuleCat.isZero_of_iff_subsingleton.mp <|
    (HomotopyCategory.isZero_singleFunctor_obj_iff n _).mp h

/-- Concrete nontriviality and weak idempotent completeness witness on
`HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)`. -/
theorem nontrivial_homotopyCategory_rat_wic :
    let K := HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)
    Nontrivial K ∧ PaperLib.CategoryTheory.IsWeaklyIdempotentComplete K := by
  intro K
  exact ⟨CategoryTheory.Functor.nontrivial_homotopyCategory_moduleCat ℚ, inferInstance⟩

/-- Concrete nontrivial proper retract-closed subcategory witness for
`CategoryTheory.isWeaklyIdempotentComplete_fullSubcategory_of_isStableUnderRetracts`:
the kernel of degree-`1` homology on `HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)`
is stable under retracts, nontrivial, proper, and weakly idempotent complete. -/
theorem exists_retractClosed_subcat_wic_homotopyCategory_rat :
    let K := HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)
    let P : ObjectProperty K :=
      (HomotopyCategory.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 1).kernel
    P.IsStableUnderRetracts ∧
      Nontrivial P.FullSubcategory ∧
      PaperLib.CategoryTheory.IsWeaklyIdempotentComplete P.FullSubcategory ∧
      ¬ P ((HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)) := by
  intro K P
  have h0 : P 0 := Functor.kernel_zero _
  have hQ0 : P ((HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)) :=
    Functor.kernel_homologyFunctor_singleFunctor_of_ne ℚ (ModuleCat.of ℚ ℚ)
      (i := 1) (j := 0) (by decide)
  have hNontriv : Nontrivial P.FullSubcategory :=
    ⟨⟨0, h0⟩, ⟨_, hQ0⟩, fun h ↦ not_isZero_single_rat 0 <| by
      have hobj : (0 : K) =
          (HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ) :=
        congrArg ObjectProperty.FullSubcategory.obj h
      exact hobj ▸ isZero_zero K⟩
  have hNotP : ¬ P ((HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)) :=
    Functor.not_kernel_homologyFunctor_singleFunctor_self ℚ 1
  exact ⟨inferInstance, hNontriv,
    isWeaklyIdempotentComplete_fullSubcategory_of_isStableUnderRetracts P, hNotP⟩

/-- Explicit non-degenerate application of `CategoryTheory.Triangulated.exists_nine_diagram` on
`HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)` in which every vertex of the resulting
`3 × 3` diagram is non-zero. -/
theorem exists_nontrivial_nine_diagram_homotopyCategory_rat :
    let K := HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)
    let Q : K := (HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
    ∃ (Z₃ : K) (h : Q ⟶ Q) (h₂' : Q ⟶ Z₃) (h₃' : Z₃ ⟶ Q⟦(1 : ℤ)⟧)
      (w₁ : Q ⟶ Q) (w₂ : Q ⟶ Z₃) (w₃ : Z₃ ⟶ Q⟦(1 : ℤ)⟧),
      Triangle.mk h h₂' h₃' ∈ distTriang K ∧
      Triangle.mk w₁ w₂ w₃ ∈ distTriang K ∧
      ¬ IsZero Q ∧ ¬ IsZero Z₃ ∧
      (biprod.snd : Q ⊞ Q ⟶ Q) ≫ h = (biprod.inl : Q ⊞ Q ⟶ (Q ⊞ Q) ⊞ Q) ≫ biprod.snd := by
  intro K Q
  have hQ : ¬ IsZero Q := not_isZero_single_rat 0
  have hcomm : (biprod.inl : Q ⟶ Q ⊞ Q) ≫ (biprod.inl : Q ⊞ Q ⟶ (Q ⊞ Q) ⊞ Q) =
      (biprod.inl : Q ⟶ Q ⊞ Q) ≫ (biprod.inl : Q ⊞ Q ⟶ (Q ⊞ Q) ⊞ Q) := rfl
  obtain ⟨Z₃, h, h₂', h₃', w₁, w₂, w₃, hH, hW, hc₁, _⟩ :=
    exists_nine_diagram hcomm
      (binaryBiproductTriangle_distinguished Q Q)
      (binaryBiproductTriangle_distinguished (Q ⊞ Q) Q)
      (binaryBiproductTriangle_distinguished Q Q)
      (binaryBiproductTriangle_distinguished (Q ⊞ Q) Q)
  have hZ₃ : ¬ IsZero Z₃ := fun hz ↦ hQ <| by
    have : IsIso h := (Triangle.isZero₃_iff_isIso₁ _ hH).mp hz
    have hzero : (biprod.snd : Q ⊞ Q ⟶ Q) ≫ h = 0 := by
      rw [hc₁, biprod.inl_snd]
    have hsnd : (biprod.snd : Q ⊞ Q ⟶ Q) = 0 := (cancel_mono h).mp (by rw [hzero, zero_comp])
    have hid : (𝟙 Q : Q ⟶ Q) = 0 := by
      rw [← (biprod.inr_snd : (biprod.inr : Q ⟶ Q ⊞ Q) ≫ biprod.snd = 𝟙 Q), hsnd, comp_zero]
    exact (IsZero.iff_id_eq_zero Q).mpr hid
  exact ⟨Z₃, h, h₂', h₃', w₁, w₂, w₃, hH, hW, hQ, hZ₃, hc₁⟩

/-- Explicit non-degenerate application of
`CategoryTheory.Triangulated.exists_nine_diagram_of_comm_mor₃` on
`HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)` with `c ≠ 0`, `u₂ ≠ 0`,
`c ≫ u₂⟦1⟧' = 0`, and non-zero middle extension `Y₁` and `Y`. -/
theorem exists_nontrivial_nine_diagram_of_comm_mor₃_homotopyCategory_rat :
    let K := HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)
    let Q₀ : K := (HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
    let Q₂ : K := (HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) 2).obj (ModuleCat.of ℚ ℚ)
    ∃ (Y : K) (a : Q₂ ⊞ Q₀ ⟶ Y) (b : Y ⟶ Q₂ ⊞ Q₂⟦(1 : ℤ)⟧)
      (c : Q₂ ⊞ Q₂⟦(1 : ℤ)⟧ ⟶ (Q₂ ⊞ Q₀)⟦(1 : ℤ)⟧)
      (Y₁ : K) (a₁ : Q₂ ⟶ Y₁) (b₁ : Y₁ ⟶ Q₂) (c₁ : Q₂ ⟶ Q₂⟦(1 : ℤ)⟧)
      (iY : Y₁ ⟶ Y) (pY : Y ⟶ Q₀ ⊞ Q₂⟦(1 : ℤ)⟧) (qY : Q₀ ⊞ Q₂⟦(1 : ℤ)⟧ ⟶ Y₁⟦(1 : ℤ)⟧),
      c ≠ 0 ∧ (biprod.snd : Q₂ ⊞ Q₀ ⟶ Q₀) ≠ 0 ∧ c ≫ (biprod.snd : Q₂ ⊞ Q₀ ⟶ Q₀)⟦(1 : ℤ)⟧' = 0 ∧
      ¬ IsZero Y ∧ ¬ IsZero Y₁ ∧
      Triangle.mk a b c ∈ distTriang K ∧
      Triangle.mk a₁ b₁ c₁ ∈ distTriang K ∧
      Triangle.mk iY pY qY ∈ distTriang K := by
  intro K Q₀ Q₂
  have hQ₀ : ¬ IsZero Q₀ := not_isZero_single_rat 0
  have hQ₂ : ¬ IsZero Q₂ := not_isZero_single_rat 2
  let c : Q₂ ⊞ Q₂⟦(1 : ℤ)⟧ ⟶ (Q₂ ⊞ Q₀)⟦(1 : ℤ)⟧ :=
    biprod.snd ≫ (biprod.inl : Q₂ ⟶ Q₂ ⊞ Q₀)⟦(1 : ℤ)⟧'
  have hc₀ : c ≫ (biprod.snd : Q₂ ⊞ Q₀ ⟶ Q₀)⟦(1 : ℤ)⟧' = 0 := by
    dsimp [c]
    rw [Category.assoc, ← Functor.map_comp, biprod.inl_snd, Functor.map_zero, comp_zero]
  have hcne : c ≠ 0 := fun hcz ↦ hQ₂ <| by
    have hcomp : (biprod.inr : Q₂⟦(1 : ℤ)⟧ ⟶ Q₂ ⊞ Q₂⟦(1 : ℤ)⟧) ≫ c ≫
        (biprod.fst : Q₂ ⊞ Q₀ ⟶ Q₂)⟦(1 : ℤ)⟧' = 𝟙 (Q₂⟦(1 : ℤ)⟧) := by
      dsimp [c]
      rw [← Category.assoc, biprod.inr_snd_assoc, ← Functor.map_comp, biprod.inl_fst,
        Functor.map_id]
    rw [hcz, zero_comp, comp_zero] at hcomp
    have hZeroShift : IsZero (Q₂⟦(1 : ℤ)⟧) := (IsZero.iff_id_eq_zero _).mpr hcomp.symm
    exact ((shiftFunctor K (-1)).map_isZero hZeroShift).of_iso
      ((shiftEquiv K (1 : ℤ)).unitIso.app Q₂)
  have hu₂ne : (biprod.snd : Q₂ ⊞ Q₀ ⟶ Q₀) ≠ 0 := fun hs ↦ hQ₀ <| by
    have hid : (𝟙 Q₀ : Q₀ ⟶ Q₀) = 0 := by
      rw [← (biprod.inr_snd : (biprod.inr : Q₀ ⟶ Q₂ ⊞ Q₀) ≫ biprod.snd = 𝟙 Q₀), hs, comp_zero]
    exact (IsZero.iff_id_eq_zero Q₀).mpr hid
  obtain ⟨Y, a, b, hXYZ⟩ := distinguished_cocone_triangle₂ c
  obtain ⟨Y₁, a₁, b₁, c₁, iY, pY, qY, hT₁, hT₂⟩ :=
    exists_nine_diagram_of_comm_mor₃
      (binaryBiproductTriangle_distinguished Q₂ Q₀)
      (binaryBiproductTriangle_distinguished Q₂ (Q₂⟦(1 : ℤ)⟧))
      hXYZ hc₀
  have hY : ¬ IsZero Y := fun hz ↦ hQ₂ <| by
    have : IsIso c := (Triangle.isZero₂_iff_isIso₃ _ hXYZ).mp hz
    have hzero : (biprod.inl : Q₂ ⟶ Q₂ ⊞ Q₂⟦(1 : ℤ)⟧) ≫ c = 0 := by
      dsimp [c]
      rw [biprod.inl_snd_assoc, zero_comp]
    have hinl : (biprod.inl : Q₂ ⟶ Q₂ ⊞ Q₂⟦(1 : ℤ)⟧) = 0 :=
      (cancel_mono c).mp (by rw [hzero, zero_comp])
    have hid : (𝟙 Q₂ : Q₂ ⟶ Q₂) = 0 := by
      rw [← (biprod.inl_fst : (biprod.inl : Q₂ ⟶ Q₂ ⊞ Q₂⟦(1 : ℤ)⟧) ≫ biprod.fst = 𝟙 Q₂),
        hinl, zero_comp]
    exact (IsZero.iff_id_eq_zero Q₂).mpr hid
  have hY₁ : ¬ IsZero Y₁ := fun hz ↦ by
    have : IsIso c₁ := (Triangle.isZero₂_iff_isIso₃ _ hT₁).mp hz
    have hShiftIso : Q₂⟦(1 : ℤ)⟧ ≅
        (HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ) :=
      ((HomotopyCategory.singleFunctors (ModuleCat.{0} ℚ)).shiftIso 1 1 2 (by decide)).app
        (ModuleCat.of ℚ ℚ)
    have hIso : Q₂ ≅
        (HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ) :=
      asIso c₁ ≪≫ hShiftIso
    have hKer₁ :
        (HomotopyCategory.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 2).kernel
          ((HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)) :=
      Functor.kernel_homologyFunctor_singleFunctor_of_ne ℚ (ModuleCat.of ℚ ℚ)
        (i := 2) (j := 1) (by decide)
    have hKer₂ :
        (HomotopyCategory.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 2).kernel Q₂ :=
      ObjectProperty.prop_of_iso _ hIso.symm hKer₁
    exact Functor.not_kernel_homologyFunctor_singleFunctor_self ℚ 2 hKer₂
  exact ⟨Y, a, b, c, Y₁, a₁, b₁, c₁, iY, pY, qY, hcne, hu₂ne, hc₀, hY, hY₁, hXYZ, hT₁, hT₂⟩

end CategoryTheory.Triangulated

end Witnesses
