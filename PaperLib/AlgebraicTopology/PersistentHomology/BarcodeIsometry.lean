module

public import PaperLib.AlgebraicTopology.PersistentHomology.DisjointSquaresStability

import Mathlib.Basic.ENNReal.Real
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Pullback Interpolation and 1-Parameter Barcode Isometry (`d_I = d_B`)

This module establishes the 1-parameter finite-type persistence **Barcode Isometry Theorem** over
arbitrary division rings (`d_I = d_B`) under standard Lean axioms, building on
`PaperLib.AlgebraicTopology.PersistentHomology.DisjointSquaresStability`:

1. **Pullback-pushforward interpolation diagram `U^s`**: `CategoryTheory.interpSubmodule`,
   `CategoryTheory.interpDiagram`, endpoint isomorphisms `CategoryTheory.interpDiagramZeroIso`
   and `CategoryTheory.interpDiagramDeltaIso`, finite-type preservation
   `CategoryTheory.isFiniteTypeDiagram_interpDiagram`, and continuous interleavings
   `CategoryTheory.interleavingInterpDiagram`.
2. **1-Parameter Barcode Isometry Theorem**: gluing local Disjoint-Squares stability along
   `s ∈ [0, Δ]` via a closed-supremum argument
   (`CategoryTheory.realInterleavingDist_directSum_IocTop_eq_barcodeBottleneckDist`)
   and extension to arbitrary finite-type diagrams via Gabriel decomposition
   (`CategoryTheory.realInterleavingDist_isFiniteTypeDiagram`).
3. **Ray-plus-interval direct-sum corollaries**: explicit interleaving distance formulas
   `CategoryTheory.realInterleavingDist_intervalModule_Ioi_biprod_Ioc` and
   `CategoryTheory.realInterleavingDist_intervalModule_Ioi_biprod_Ioc_zero`.

## Main declarations

- `CategoryTheory.interpSubmodule`, `CategoryTheory.interpSubmodule_def`,
  `CategoryTheory.mem_interpSubmodule_iff`, `CategoryTheory.interpDiagram`,
  `CategoryTheory.interpDiagram_obj`, `CategoryTheory.interpDiagram_map_coe`,
  `CategoryTheory.interpDiagramZeroIso`, `CategoryTheory.interpDiagramDeltaIso`,
  `CategoryTheory.isFiniteTypeDiagram_interpDiagram`, `CategoryTheory.interleavingInterpDiagram`:
  continuous pullback-pushforward interpolation `U^s` for `s ∈ [0, Δ]`.
- `CategoryTheory.realInterleavingDist_directSum_IocTop_eq_barcodeBottleneckDist`: 1-parameter
  finite-type Barcode Isometry Theorem (`d_I = d_B`).
- `CategoryTheory.realInterleavingDist_isFiniteTypeDiagram`: Barcode Isometry for arbitrary
  finite-type persistence modules via Gabriel decomposition.
- `CategoryTheory.realInterleavingDist_intervalModule_Ioi_biprod_Ioc`,
  `CategoryTheory.realInterleavingDist_intervalModule_Ioi_biprod_Ioc_zero`: direct-sum
  stability corollaries with an unbounded ray summand.
-/

public section

namespace CategoryTheory

open Limits PaperLib.CategoryTheory
open scoped NNReal ENNReal ZeroObject

universe u w₁ w₂

section PullbackInterpolationAndIsometry

/-! ### Pullback Interpolation `U^s`, Barcode Isometry Theorem, and Corollaries -/

private lemma interp_sub_le₁ {Δ : ℝ≥0} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (Δ : ℝ)) (x : ℝ) :
    x + (Δ : ℝ) - s ≤ x + s + Preorder.realShiftRay Δ := by
  rw [Preorder.realShiftRay_apply]; linarith [hs.1, hs.2]

private lemma interp_sub_le₂ {Δ : ℝ≥0} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (Δ : ℝ)) (x : ℝ) :
    x + s ≤ x + (Δ : ℝ) - s + Preorder.realShiftRay Δ := by
  rw [Preorder.realShiftRay_apply]; linarith [hs.1, hs.2]

/-- Pointwise pullback-pushforward interpolation submodule `U^s(x)` inside
`V.obj (x + s) × W.obj (x + Δ - s)` for `s ∈ [0, Δ]` and a `Δ`-interleaving `(φ, ψ)`. -/
@[expose] def interpSubmodule {F : Type u} [Ring F] {V W : ℝ ⥤ ModuleCat.{u} F} {Δ : ℝ≥0}
    (I : Interleaving V W (monotone_shift_nonneg Preorder.monotone_realShiftRay Δ))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (Δ : ℝ)) (x : ℝ) :
    Submodule F (V.obj (x + s) × W.obj (x + (Δ : ℝ) - s)) where
  carrier := {p | (I.φ (x + s)).hom p.1 =
      (W.map (homOfLE (by rw [Preorder.realShiftRay_apply]; linarith [hs.1, hs.2]))).hom p.2 ∧
    (I.ψ (x + (Δ : ℝ) - s)).hom p.2 =
      (V.map (homOfLE (by rw [Preorder.realShiftRay_apply]; linarith [hs.1, hs.2]))).hom p.1}
  zero_mem' :=
    ⟨by change (I.φ _).hom 0 = (W.map _).hom 0; rw [map_zero, map_zero],
     by change (I.ψ _).hom 0 = (V.map _).hom 0; rw [map_zero, map_zero]⟩
  add_mem' := fun {p q} hp hq ↦
    ⟨by change (I.φ _).hom (p.1 + q.1) = (W.map _).hom (p.2 + q.2)
        rw [map_add, map_add, hp.1, hq.1],
     by change (I.ψ _).hom (p.2 + q.2) = (V.map _).hom (p.1 + q.1)
        rw [map_add, map_add, hp.2, hq.2]⟩
  smul_mem' := fun c {p} hp ↦
    ⟨by change (I.φ _).hom (c • p.1) = (W.map _).hom (c • p.2)
        rw [map_smul, map_smul, hp.1],
     by change (I.ψ _).hom (c • p.2) = (V.map _).hom (c • p.1)
        rw [map_smul, map_smul, hp.2]⟩

/-- Definitional unfolding of `CategoryTheory.interpSubmodule`. -/
lemma interpSubmodule_def {F : Type u} [Ring F] {V W : ℝ ⥤ ModuleCat.{u} F} {Δ : ℝ≥0}
    (I : Interleaving V W (monotone_shift_nonneg Preorder.monotone_realShiftRay Δ))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (Δ : ℝ)) (x : ℝ) :
    interpSubmodule I hs x =
      { carrier := {p | (I.φ (x + s)).hom p.1 =
          (W.map (homOfLE (by
            rw [Preorder.realShiftRay_apply]; linarith [hs.1, hs.2]))).hom p.2 ∧
          (I.ψ (x + (Δ : ℝ) - s)).hom p.2 =
          (V.map (homOfLE (by
            rw [Preorder.realShiftRay_apply]; linarith [hs.1, hs.2]))).hom p.1}
        zero_mem' :=
          ⟨by change (I.φ _).hom 0 = (W.map _).hom 0; rw [map_zero, map_zero],
           by change (I.ψ _).hom 0 = (V.map _).hom 0; rw [map_zero, map_zero]⟩
        add_mem' := fun {p q} hp hq ↦
          ⟨by change (I.φ _).hom (p.1 + q.1) = (W.map _).hom (p.2 + q.2)
              rw [map_add, map_add, hp.1, hq.1],
           by change (I.ψ _).hom (p.2 + q.2) = (V.map _).hom (p.1 + q.1)
              rw [map_add, map_add, hp.2, hq.2]⟩
        smul_mem' := fun c {p} hp ↦
          ⟨by change (I.φ _).hom (c • p.1) = (W.map _).hom (c • p.2)
              rw [map_smul, map_smul, hp.1],
           by change (I.ψ _).hom (c • p.2) = (V.map _).hom (c • p.1)
              rw [map_smul, map_smul, hp.2]⟩ } := rfl

/-- Membership characterization for `CategoryTheory.interpSubmodule`. -/
@[simp, grind =] lemma mem_interpSubmodule_iff {F : Type u} [Ring F] {V W : ℝ ⥤ ModuleCat.{u} F}
    {Δ : ℝ≥0} (I : Interleaving V W (monotone_shift_nonneg Preorder.monotone_realShiftRay Δ))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (Δ : ℝ)) (x : ℝ)
    (p : V.obj (x + s) × W.obj (x + (Δ : ℝ) - s)) :
    p ∈ interpSubmodule I hs x ↔
      ((I.φ (x + s)).hom p.1 =
        (W.map (homOfLE (by rw [Preorder.realShiftRay_apply]; linarith [hs.1, hs.2]))).hom p.2 ∧
      (I.ψ (x + (Δ : ℝ) - s)).hom p.2 =
        (V.map (homOfLE (by rw [Preorder.realShiftRay_apply]; linarith [hs.1, hs.2]))).hom p.1) :=
  Iff.rfl

/-- Pullback-pushforward interpolation persistence diagram `U^s : ℝ ⥤ ModuleCat.{u} F` for
`s ∈ [0, Δ]` connecting `U^0 ≅ V` to `U^Δ ≅ W`. -/
@[expose] noncomputable def interpDiagram {F : Type u} [Ring F] {V W : ℝ ⥤ ModuleCat.{u} F}
    {Δ : ℝ≥0} (I : Interleaving V W (monotone_shift_nonneg Preorder.monotone_realShiftRay Δ))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (Δ : ℝ)) : ℝ ⥤ ModuleCat.{u} F where
  obj x := ModuleCat.of F (interpSubmodule I hs x)
  map {x y} f := ModuleCat.ofHom
    { toFun := fun ⟨⟨v, w⟩, h⟩ ↦
        ⟨((V.map (homOfLE (add_le_add_left f.le s))).hom v,
          (W.map (homOfLE (by linarith [f.le]))).hom w), by
          rw [mem_interpSubmodule_iff] at h ⊢
          have hφ := congrArg (fun α : V.obj (x + s) ⟶ W.obj (y + s + Preorder.realShiftRay Δ) ↦
            α.hom v) (I.naturality_φ (add_le_add_left f.le s))
          have hψ := congrArg (fun α : W.obj (x + (Δ : ℝ) - s) ⟶
              V.obj (y + (Δ : ℝ) - s + Preorder.realShiftRay Δ) ↦ α.hom w)
            (I.naturality_ψ (show x + (Δ : ℝ) - s ≤ y + (Δ : ℝ) - s by linarith [f.le]))
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hφ hψ
          dsimp only at h ⊢
          refine ⟨?_, ?_⟩
          · rw [hφ, h.1, ← LinearMap.comp_apply ((W.map _).hom),
              ← ModuleCat.hom_comp, ← W.map_comp, ← LinearMap.comp_apply ((W.map _).hom),
              ← ModuleCat.hom_comp, ← W.map_comp]
            exact congrArg (fun α : W.obj _ ⟶ W.obj _ ↦ α.hom w)
              (congrArg W.map (Subsingleton.elim _ _))
          · rw [hψ, h.2, ← LinearMap.comp_apply ((V.map _).hom),
              ← ModuleCat.hom_comp, ← V.map_comp, ← LinearMap.comp_apply ((V.map _).hom),
              ← ModuleCat.hom_comp, ← V.map_comp]
            exact congrArg (fun α : V.obj _ ⟶ V.obj _ ↦ α.hom v)
              (congrArg V.map (Subsingleton.elim _ _))⟩
      map_add' := fun _ _ ↦ Subtype.ext <| Prod.ext (map_add _ _ _) (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext <| Prod.ext (map_smul _ _ _) (map_smul _ _ _) }
  map_id x := ModuleCat.hom_ext <| LinearMap.ext fun ⟨⟨v, w⟩, _⟩ ↦ Subtype.ext <| Prod.ext
    (by
      change (V.map (homOfLE _)).hom v = v
      rw [Subsingleton.elim (homOfLE _) (𝟙 _), V.map_id]; rfl)
    (by
      change (W.map (homOfLE _)).hom w = w
      rw [Subsingleton.elim (homOfLE _) (𝟙 _), W.map_id]; rfl)
  map_comp {x y z} f g := ModuleCat.hom_ext <| LinearMap.ext fun ⟨⟨v, w⟩, _⟩ ↦ Subtype.ext <|
    Prod.ext
      (by
        change (V.map (homOfLE _)).hom v = (V.map (homOfLE _)).hom ((V.map (homOfLE _)).hom v)
        rw [← LinearMap.comp_apply ((V.map _).hom), ← ModuleCat.hom_comp, ← V.map_comp]
        exact congrArg (fun α : V.obj _ ⟶ V.obj _ ↦ α.hom v)
          (congrArg V.map (Subsingleton.elim _ _)))
      (by
        change (W.map (homOfLE _)).hom w = (W.map (homOfLE _)).hom ((W.map (homOfLE _)).hom w)
        rw [← LinearMap.comp_apply ((W.map _).hom), ← ModuleCat.hom_comp, ← W.map_comp]
        exact congrArg (fun α : W.obj _ ⟶ W.obj _ ↦ α.hom w)
          (congrArg W.map (Subsingleton.elim _ _)))

/-- Object evaluation of `CategoryTheory.interpDiagram`. -/
@[simp] lemma interpDiagram_obj {F : Type u} [Ring F] {V W : ℝ ⥤ ModuleCat.{u} F} {Δ : ℝ≥0}
    (I : Interleaving V W (monotone_shift_nonneg Preorder.monotone_realShiftRay Δ))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (Δ : ℝ)) (x : ℝ) :
    (interpDiagram I hs).obj x = ModuleCat.of F (interpSubmodule I hs x) := rfl

/-- Underlying-pair evaluation of transition morphisms in `CategoryTheory.interpDiagram`. -/
lemma interpDiagram_map_coe {F : Type u} [Ring F] {V W : ℝ ⥤ ModuleCat.{u} F} {Δ : ℝ≥0}
    (I : Interleaving V W (monotone_shift_nonneg Preorder.monotone_realShiftRay Δ))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (Δ : ℝ)) {x y : ℝ} (f : x ⟶ y)
    (p : (interpDiagram I hs).obj x) :
    (((interpDiagram I hs).map f).hom p).1 =
      ((V.map (homOfLE (add_le_add_left f.le s))).hom p.1.1,
       (W.map (homOfLE (show x + (Δ : ℝ) - s ≤ y + (Δ : ℝ) - s by linarith [f.le]))).hom p.1.2) :=
  rfl

/-- Natural isomorphism `interpDiagram I (0 ∈ [0, Δ]) ≅ V`. -/
noncomputable def interpDiagramZeroIso {F : Type u} [Ring F]
    {V W : ℝ ⥤ ModuleCat.{u} F} {Δ : ℝ≥0}
    (I : Interleaving V W (monotone_shift_nonneg Preorder.monotone_realShiftRay Δ)) :
    interpDiagram I (Set.left_mem_Icc.mpr (NNReal.coe_nonneg Δ)) ≅ V :=
  let hs0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (Δ : ℝ) := Set.left_mem_Icc.mpr (NNReal.coe_nonneg Δ)
  have hsub0 : ∀ x : ℝ, x + Preorder.realShiftRay Δ = x + (Δ : ℝ) - 0 := fun x ↦ by
    rw [Preorder.realShiftRay_apply, sub_zero]
  NatIso.ofComponents (fun x ↦
    { hom := ModuleCat.ofHom
        { toFun := fun ⟨⟨v, _⟩, _⟩ ↦ (V.map (eqToHom (add_zero x))).hom v
          map_add' := fun _ _ ↦ map_add _ _ _
          map_smul' := fun _ _ ↦ map_smul _ _ _ }
      inv := ModuleCat.ofHom
        { toFun := fun v ↦
            ⟨((V.map (eqToHom (add_zero x).symm)).hom v,
              (W.map (eqToHom (hsub0 x))).hom ((I.φ x).hom v)), by
              rw [mem_interpSubmodule_iff]; dsimp only; refine ⟨?_, ?_⟩
              · have hcomp : V.map (eqToHom (add_zero x).symm) ≫ I.φ (x + 0) =
                    I.φ x ≫ W.map (eqToHom (hsub0 x)) ≫ W.map (homOfLE (interp_sub_le₁ hs0 x)) := by
                  have hn := I.naturality_φ (eqToHom (add_zero x).symm).le
                  rw [show homOfLE (eqToHom (add_zero x).symm).le = eqToHom (add_zero x).symm from
                    Subsingleton.elim _ _] at hn
                  rw [hn, ← W.map_comp]
                  exact congrArg (I.φ x ≫ W.map ·) (Subsingleton.elim _ _)
                simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
                  congrArg (fun α : V.obj x ⟶ W.obj (x + 0 + Preorder.realShiftRay Δ) ↦ α.hom v)
                    hcomp
              · have hcomp : I.φ x ≫ W.map (eqToHom (hsub0 x)) ≫ I.ψ (x + (Δ : ℝ) - 0) =
                    V.map (eqToHom (add_zero x).symm) ≫ V.map (homOfLE (interp_sub_le₂ hs0 x)) := by
                  have hn := I.naturality_ψ (eqToHom (hsub0 x)).le
                  rw [show homOfLE (eqToHom (hsub0 x)).le = eqToHom (hsub0 x) from
                    Subsingleton.elim _ _] at hn
                  rw [hn, ← Category.assoc, I.φ_ψ x]; simp_rw [← V.map_comp]
                  exact congrArg V.map (Subsingleton.elim _ _)
                simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
                  congrArg (fun α : V.obj x ⟶ V.obj (x + (Δ : ℝ) - 0 + Preorder.realShiftRay Δ) ↦
                    α.hom v) hcomp⟩
          map_add' := fun a b ↦ Subtype.ext <| Prod.ext (map_add _ a b)
            (by change (W.map _).hom ((I.φ x).hom (a + b)) = _; rw [map_add, map_add]; rfl)
          map_smul' := fun c a ↦ Subtype.ext <| Prod.ext (map_smul _ c a)
            (by change (W.map _).hom ((I.φ x).hom (c • a)) = c • _; rw [map_smul, map_smul]) }
      hom_inv_id := by
        apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨⟨v, w⟩, h⟩
        refine Subtype.ext <| Prod.ext ?_ ?_
        · change (V.map (eqToHom (add_zero x).symm)).hom
            ((V.map (eqToHom (add_zero x))).hom v) = v
          rw [← LinearMap.comp_apply ((V.map _).hom), ← ModuleCat.hom_comp, ← V.map_comp,
            eqToHom_trans, eqToHom_refl, V.map_id]; rfl
        · change (v, w) ∈ interpSubmodule I hs0 x at h
          rw [mem_interpSubmodule_iff] at h; dsimp only at h
          change (W.map (eqToHom (hsub0 x))).hom
            ((I.φ x).hom ((V.map (eqToHom (add_zero x))).hom v)) = w
          have hn : V.map (eqToHom (add_zero x)) ≫ I.φ x =
              I.φ (x + 0) ≫ W.map (homOfLE (add_le_add_left (eqToHom (add_zero x)).le _)) := by
            simpa [Subsingleton.elim (homOfLE (eqToHom (add_zero x)).le) (eqToHom (add_zero x))]
              using I.naturality_φ (eqToHom (add_zero x)).le
          have h1 := congrArg (fun α : V.obj (x + 0) ⟶ W.obj (x + (Δ : ℝ) - 0) ↦ α.hom v)
            (congrArg (· ≫ W.map (eqToHom (hsub0 x))) hn)
          simp only [Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply] at h1
          rw [h1, h.1, ← LinearMap.comp_apply ((W.map _).hom), ← ModuleCat.hom_comp,
            ← W.map_comp, ← LinearMap.comp_apply ((W.map _).hom), ← ModuleCat.hom_comp,
            ← W.map_comp, Subsingleton.elim (_ ≫ _) (𝟙 _), W.map_id]; rfl
      inv_hom_id := by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro v
        change (V.map (eqToHom (add_zero x))).hom ((V.map (eqToHom (add_zero x).symm)).hom v) = v
        rw [← LinearMap.comp_apply ((V.map _).hom), ← ModuleCat.hom_comp, ← V.map_comp,
          eqToHom_trans, eqToHom_refl, V.map_id]; rfl })
    fun {x y} f ↦ by
      apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨⟨v, _⟩, _⟩
      change (V.map (eqToHom (add_zero y))).hom ((V.map (homOfLE _)).hom v) =
        (V.map f).hom ((V.map (eqToHom (add_zero x))).hom v)
      rw [← LinearMap.comp_apply ((V.map f).hom), ← ModuleCat.hom_comp, ← V.map_comp,
        ← LinearMap.comp_apply ((V.map _).hom), ← ModuleCat.hom_comp, ← V.map_comp]
      exact congrArg (fun α : V.obj (x + 0) ⟶ V.obj y ↦ α.hom v)
        (congrArg V.map (Subsingleton.elim _ _))

/-- Pointwise evaluation of the forward isomorphism `interpDiagramZeroIso I`. -/
lemma interpDiagramZeroIso_hom_app_apply {F : Type u} [Ring F]
    {V W : ℝ ⥤ ModuleCat.{u} F} {Δ : ℝ≥0}
    (I : Interleaving V W (monotone_shift_nonneg Preorder.monotone_realShiftRay Δ))
    (x : ℝ) (p : (interpDiagram I (Set.left_mem_Icc.mpr (NNReal.coe_nonneg Δ))).obj x) :
    ((interpDiagramZeroIso I).hom.app x).hom p = (V.map (eqToHom (add_zero x))).hom p.1.1 := by
  rw [interpDiagramZeroIso, NatIso.ofComponents_hom_app _ _]; rfl

/-- Natural isomorphism `interpDiagram I (Δ ∈ [0, Δ]) ≅ W`. -/
noncomputable def interpDiagramDeltaIso {F : Type u} [Ring F]
    {V W : ℝ ⥤ ModuleCat.{u} F} {Δ : ℝ≥0}
    (I : Interleaving V W (monotone_shift_nonneg Preorder.monotone_realShiftRay Δ)) :
    interpDiagram I (Set.right_mem_Icc.mpr (NNReal.coe_nonneg Δ)) ≅ W :=
  let hsΔ : (Δ : ℝ) ∈ Set.Icc (0 : ℝ) (Δ : ℝ) := Set.right_mem_Icc.mpr (NNReal.coe_nonneg Δ)
  have hshift : ∀ x : ℝ, x + Preorder.realShiftRay Δ = x + (Δ : ℝ) := fun x ↦
    congrArg (x + ·) (Preorder.realShiftRay_apply Δ)
  NatIso.ofComponents (fun x ↦
    { hom := ModuleCat.ofHom
        { toFun := fun ⟨⟨_, w⟩, _⟩ ↦ (W.map (eqToHom (add_sub_cancel_right x (Δ : ℝ)))).hom w
          map_add' := fun _ _ ↦ map_add _ _ _
          map_smul' := fun _ _ ↦ map_smul _ _ _ }
      inv := ModuleCat.ofHom
        { toFun := fun w ↦
            ⟨((V.map (eqToHom (hshift x))).hom ((I.ψ x).hom w),
              (W.map (eqToHom (add_sub_cancel_right x (Δ : ℝ)).symm)).hom w), by
              rw [mem_interpSubmodule_iff]; dsimp only; refine ⟨?_, ?_⟩
              · have hcomp : I.ψ x ≫ V.map (eqToHom (hshift x)) ≫ I.φ (x + (Δ : ℝ)) =
                    W.map (eqToHom (add_sub_cancel_right x (Δ : ℝ)).symm) ≫
                      W.map (homOfLE (interp_sub_le₁ hsΔ x)) := by
                  have hn := I.naturality_φ (eqToHom (hshift x)).le
                  rw [show homOfLE (eqToHom (hshift x)).le = eqToHom (hshift x) from
                    Subsingleton.elim _ _] at hn
                  rw [hn, ← Category.assoc, I.ψ_φ x]; simp_rw [← W.map_comp]
                  exact congrArg W.map (Subsingleton.elim _ _)
                simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
                  congrArg (fun α : W.obj x ⟶ W.obj (x + (Δ : ℝ) + Preorder.realShiftRay Δ) ↦
                    α.hom w) hcomp
              · have hcomp : W.map (eqToHom (add_sub_cancel_right x (Δ : ℝ)).symm) ≫
                    I.ψ (x + (Δ : ℝ) - (Δ : ℝ)) =
                    I.ψ x ≫ V.map (eqToHom (hshift x)) ≫
                      V.map (homOfLE (interp_sub_le₂ hsΔ x)) := by
                  have hn := I.naturality_ψ (eqToHom (add_sub_cancel_right x (Δ : ℝ)).symm).le
                  rw [show homOfLE (eqToHom (add_sub_cancel_right x (Δ : ℝ)).symm).le =
                    eqToHom (add_sub_cancel_right x (Δ : ℝ)).symm from Subsingleton.elim _ _] at hn
                  rw [hn, ← V.map_comp]
                  exact congrArg (I.ψ x ≫ V.map ·) (Subsingleton.elim _ _)
                simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
                  congrArg (fun α : W.obj x ⟶
                    V.obj (x + (Δ : ℝ) - (Δ : ℝ) + Preorder.realShiftRay Δ) ↦ α.hom w) hcomp⟩
          map_add' := fun a b ↦ Subtype.ext <| Prod.ext
            (by change (V.map _).hom ((I.ψ x).hom (a + b)) = _; rw [map_add, map_add]; rfl)
            (map_add _ a b)
          map_smul' := fun c a ↦ Subtype.ext <| Prod.ext
            (by change (V.map _).hom ((I.ψ x).hom (c • a)) = c • _; rw [map_smul, map_smul])
            (map_smul _ c a) }
      hom_inv_id := by
        apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨⟨v, w⟩, h⟩
        refine Subtype.ext <| Prod.ext ?_ ?_
        · change (v, w) ∈ interpSubmodule I hsΔ x at h
          rw [mem_interpSubmodule_iff] at h; dsimp only at h
          change (V.map (eqToHom (hshift x))).hom ((I.ψ x).hom
            ((W.map (eqToHom (add_sub_cancel_right x (Δ : ℝ)))).hom w)) = v
          have hn : W.map (eqToHom (add_sub_cancel_right x (Δ : ℝ))) ≫ I.ψ x =
              I.ψ (x + (Δ : ℝ) - (Δ : ℝ)) ≫
                V.map (homOfLE (add_le_add_left
                  (eqToHom (add_sub_cancel_right x (Δ : ℝ))).le _)) := by
            simpa [Subsingleton.elim (homOfLE (eqToHom (add_sub_cancel_right x (Δ : ℝ))).le)
              (eqToHom (add_sub_cancel_right x (Δ : ℝ)))] using
              I.naturality_ψ (eqToHom (add_sub_cancel_right x (Δ : ℝ))).le
          have h1 := congrArg
            (fun α : W.obj (x + (Δ : ℝ) - (Δ : ℝ)) ⟶ V.obj (x + (Δ : ℝ)) ↦ α.hom w)
            (congrArg (· ≫ V.map (eqToHom (hshift x))) hn)
          simp only [Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply] at h1
          rw [h1, h.2, ← LinearMap.comp_apply ((V.map _).hom), ← ModuleCat.hom_comp,
            ← V.map_comp, ← LinearMap.comp_apply ((V.map _).hom), ← ModuleCat.hom_comp,
            ← V.map_comp, Subsingleton.elim (_ ≫ _) (𝟙 _), V.map_id]; rfl
        · change (W.map (eqToHom (add_sub_cancel_right x (Δ : ℝ)).symm)).hom
            ((W.map (eqToHom (add_sub_cancel_right x (Δ : ℝ)))).hom w) = w
          rw [← LinearMap.comp_apply ((W.map _).hom), ← ModuleCat.hom_comp, ← W.map_comp,
            eqToHom_trans, eqToHom_refl, W.map_id]; rfl
      inv_hom_id := by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro w
        change (W.map (eqToHom (add_sub_cancel_right x (Δ : ℝ)))).hom
          ((W.map (eqToHom (add_sub_cancel_right x (Δ : ℝ)).symm)).hom w) = w
        rw [← LinearMap.comp_apply ((W.map _).hom), ← ModuleCat.hom_comp, ← W.map_comp,
          eqToHom_trans, eqToHom_refl, W.map_id]; rfl })
    fun {x y} f ↦ by
      apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨⟨_, w⟩, _⟩
      change (W.map (eqToHom (add_sub_cancel_right y (Δ : ℝ)))).hom ((W.map (homOfLE _)).hom w) =
        (W.map f).hom ((W.map (eqToHom (add_sub_cancel_right x (Δ : ℝ)))).hom w)
      rw [← LinearMap.comp_apply ((W.map f).hom), ← ModuleCat.hom_comp, ← W.map_comp,
        ← LinearMap.comp_apply ((W.map _).hom), ← ModuleCat.hom_comp, ← W.map_comp]
      exact congrArg (fun α : W.obj (x + (Δ : ℝ) - (Δ : ℝ)) ⟶ W.obj y ↦ α.hom w)
        (congrArg W.map (Subsingleton.elim _ _))

/-- Pointwise evaluation of the forward isomorphism `interpDiagramDeltaIso I`. -/
lemma interpDiagramDeltaIso_hom_app_apply {F : Type u} [Ring F]
    {V W : ℝ ⥤ ModuleCat.{u} F} {Δ : ℝ≥0}
    (I : Interleaving V W (monotone_shift_nonneg Preorder.monotone_realShiftRay Δ))
    (x : ℝ) (p : (interpDiagram I (Set.right_mem_Icc.mpr (NNReal.coe_nonneg Δ))).obj x) :
    ((interpDiagramDeltaIso I).hom.app x).hom p =
      (W.map (eqToHom (add_sub_cancel_right x (Δ : ℝ)))).hom p.1.2 := by
  rw [interpDiagramDeltaIso, NatIso.ofComponents_hom_app _ _]; rfl

/-- If `V` and `W` are finite-type persistence modules over a division ring `F`, then every
interpolation diagram `interpDiagram I hs` (`s ∈ [0, Δ]`) is also of finite type. -/
theorem isFiniteTypeDiagram_interpDiagram {F : Type u} [DivisionRing F]
    {V W : ℝ ⥤ ModuleCat.{u} F} {Δ : ℝ≥0}
    (I : Interleaving V W (monotone_shift_nonneg Preorder.monotone_realShiftRay Δ))
    (hV : IsFiniteTypeDiagram V) (hW : IsFiniteTypeDiagram W)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (Δ : ℝ)) :
    IsFiniteTypeDiagram (interpDiagram I hs) := by
  classical
  rcases hV with ⟨hfinV, TV, ptsV, hzeroV, hisoV⟩
  rcases hW with ⟨hfinW, TW, ptsW, hzeroW, hisoW⟩
  have hfin_pts : ∀ x : ℝ, Module.Finite F ((interpDiagram I hs).obj x) := fun x ↦ by
    let _ := hfinV (x + s); let _ := hfinW (x + (Δ : ℝ) - s)
    let _ : Module.Finite F (V.obj (x + s) × W.obj (x + (Δ : ℝ) - s)) := Module.Finite.prod
    exact FiniteDimensional.of_injective (interpSubmodule I hs x).subtype Subtype.val_injective
  refine ⟨hfin_pts, min (TV - s) (TW - (Δ : ℝ) + s),
    (ptsV.image (fun c ↦ c - s)) ∪ (ptsW.image (fun c ↦ c - (Δ : ℝ) + s)) ∪
    (ptsV.image (fun c ↦ c - (Δ : ℝ) + s - (Δ : ℝ))) ∪
    (ptsW.image (fun c ↦ c - s - (Δ : ℝ))),
    fun x hx ↦ (IsZero.iff_id_eq_zero _).mpr (ModuleCat.hom_ext <| LinearMap.ext fun ⟨⟨v, w⟩, _⟩ ↦
      Subtype.ext <| Prod.ext
        (by
          have hzV := hzeroV (x + s) (by linarith [hx.trans (min_le_left _ _)])
          exact congrArg (fun α : V.obj (x + s) ⟶ V.obj (x + s) ↦ α.hom v)
            ((IsZero.iff_id_eq_zero _).mp hzV))
        (by
          have hzW := hzeroW (x + (Δ : ℝ) - s) (by linarith [hx.trans (min_le_right _ _)])
          exact congrArg (fun α : W.obj (x + (Δ : ℝ) - s) ⟶ W.obj (x + (Δ : ℝ) - s) ↦ α.hom w)
            ((IsZero.iff_id_eq_zero _).mp hzW))),
    fun x y h hpts ↦ ?_⟩
  have hpts₁ : ∀ c ∈ ptsV, c < x + s ∨ y + s ≤ c := fun c hc ↦ by
    rcases hpts (c - s) (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc)))) with hlt | hle
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hpts₂ : ∀ c ∈ ptsW, c < x + (Δ : ℝ) - s ∨ y + (Δ : ℝ) - s ≤ c := fun c hc ↦ by
    rcases hpts (c - (Δ : ℝ) + s) (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc)))) with hlt | hle
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hpts₃ : ∀ c ∈ ptsV, c < x + (Δ : ℝ) - s + Preorder.realShiftRay Δ ∨
      y + (Δ : ℝ) - s + Preorder.realShiftRay Δ ≤ c := fun c hc ↦ by
    rcases hpts (c - (Δ : ℝ) + s - (Δ : ℝ)) (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc))) with hlt | hle
    · exact Or.inl (by simp only [Preorder.realShiftRay_apply]; linarith)
    · exact Or.inr (by simp only [Preorder.realShiftRay_apply]; linarith)
  have hpts₄ : ∀ c ∈ ptsW, c < x + s + Preorder.realShiftRay Δ ∨
      y + s + Preorder.realShiftRay Δ ≤ c := fun c hc ↦ by
    rcases hpts (c - s - (Δ : ℝ))
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc)) with hlt | hle
    · exact Or.inl (by simp only [Preorder.realShiftRay_apply]; linarith)
    · exact Or.inr (by simp only [Preorder.realShiftRay_apply]; linarith)
  have hV_iso : IsIso (V.map (homOfLE (add_le_add_left h s))) := hisoV _ hpts₁
  have hW_iso : IsIso (W.map (homOfLE (show x + (Δ : ℝ) - s ≤ y + (Δ : ℝ) - s by linarith))) :=
    hisoW _ hpts₂
  have hV_sh_iso : IsIso (V.map (homOfLE (show x + (Δ : ℝ) - s + Preorder.realShiftRay Δ ≤
      y + (Δ : ℝ) - s + Preorder.realShiftRay Δ by linarith))) := hisoV _ hpts₃
  have hW_sh_iso : IsIso (W.map (homOfLE (show x + s + Preorder.realShiftRay Δ ≤
      y + s + Preorder.realShiftRay Δ by linarith))) := hisoW _ hpts₄
  let fV := V.map (homOfLE (add_le_add_left h s))
  let fW := W.map (homOfLE (show x + (Δ : ℝ) - s ≤ y + (Δ : ℝ) - s by linarith))
  let fVs := V.map (homOfLE (show x + (Δ : ℝ) - s + Preorder.realShiftRay Δ ≤
    y + (Δ : ℝ) - s + Preorder.realShiftRay Δ by linarith))
  let fWs := W.map (homOfLE (show x + s + Preorder.realShiftRay Δ ≤
    y + s + Preorder.realShiftRay Δ by linarith))
  have hinv_mem : ∀ p : (interpDiagram I hs).obj y,
      ((inv fV).hom p.1.1, (inv fW).hom p.1.2) ∈ interpSubmodule I hs x := by
    rintro ⟨⟨v, w⟩, hp⟩; rw [mem_interpSubmodule_iff] at hp ⊢
    refine ⟨?_, ?_⟩
    · apply (asIso fWs).toLinearEquiv.injective
      change fWs.hom ((I.φ (x + s)).hom ((inv fV).hom v)) =
        fWs.hom ((W.map (homOfLE _)).hom ((inv fW).hom w))
      have hn := congrArg (fun α : V.obj (x + s) ⟶ W.obj (y + s + Preorder.realShiftRay Δ) ↦
        α.hom ((inv fV).hom v)) (I.naturality_φ (add_le_add_left h s))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hn
      change (I.φ (y + s)).hom (fV.hom ((inv fV).hom v)) = _ at hn
      have hvv : fV.hom ((inv fV).hom v) = v :=
        congrArg (fun α : V.obj (y + s) ⟶ V.obj (y + s) ↦ α.hom v) (IsIso.inv_hom_id fV)
      rw [hvv, hp.1] at hn; rw [← hn]
      rw [← LinearMap.comp_apply fWs.hom, ← ModuleCat.hom_comp, ← W.map_comp,
        show (homOfLE _ : x + (Δ : ℝ) - s ⟶ x + s + Preorder.realShiftRay Δ) ≫
            (homOfLE _ : x + s + Preorder.realShiftRay Δ ⟶ y + s + Preorder.realShiftRay Δ) =
          homOfLE (show x + (Δ : ℝ) - s ≤ y + (Δ : ℝ) - s by linarith) ≫
            homOfLE (show y + (Δ : ℝ) - s ≤ y + s + Preorder.realShiftRay Δ by
              simp only [Preorder.realShiftRay_apply]; linarith [hs.1, hs.2]) from
          Subsingleton.elim _ _,
        W.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
      have hww : fW.hom ((inv fW).hom w) = w :=
        congrArg (fun α : W.obj (y + (Δ : ℝ) - s) ⟶ W.obj (y + (Δ : ℝ) - s) ↦ α.hom w)
          (IsIso.inv_hom_id fW)
      change (W.map (homOfLE _)).hom w = (W.map (homOfLE _)).hom (fW.hom ((inv fW).hom w))
      rw [hww]
    · apply (asIso fVs).toLinearEquiv.injective
      change fVs.hom ((I.ψ (x + (Δ : ℝ) - s)).hom ((inv fW).hom w)) =
        fVs.hom ((V.map (homOfLE _)).hom ((inv fV).hom v))
      have hn := congrArg (fun α : W.obj (x + (Δ : ℝ) - s) ⟶
          V.obj (y + (Δ : ℝ) - s + Preorder.realShiftRay Δ) ↦ α.hom ((inv fW).hom w))
        (I.naturality_ψ (show x + (Δ : ℝ) - s ≤ y + (Δ : ℝ) - s by linarith))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hn
      change (I.ψ (y + (Δ : ℝ) - s)).hom (fW.hom ((inv fW).hom w)) = _ at hn
      have hww : fW.hom ((inv fW).hom w) = w :=
        congrArg (fun α : W.obj _ ⟶ W.obj _ ↦ α.hom w) (IsIso.inv_hom_id fW)
      rw [hww, hp.2] at hn; rw [← hn]
      rw [← LinearMap.comp_apply fVs.hom, ← ModuleCat.hom_comp, ← V.map_comp,
        show (homOfLE _ : x + s ⟶ x + (Δ : ℝ) - s + Preorder.realShiftRay Δ) ≫
            (homOfLE _ : x + (Δ : ℝ) - s + Preorder.realShiftRay Δ ⟶
              y + (Δ : ℝ) - s + Preorder.realShiftRay Δ) =
          homOfLE (add_le_add_left h s) ≫
            homOfLE (show y + s ≤ y + (Δ : ℝ) - s + Preorder.realShiftRay Δ by
              simp only [Preorder.realShiftRay_apply]; linarith [hs.1, hs.2]) from
          Subsingleton.elim _ _,
        V.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
      have hvv : fV.hom ((inv fV).hom v) = v :=
        congrArg (fun α : V.obj _ ⟶ V.obj _ ↦ α.hom v) (IsIso.inv_hom_id fV)
      change (V.map (homOfLE _)).hom v = (V.map (homOfLE _)).hom (fV.hom ((inv fV).hom v))
      rw [hvv]
  refine ⟨ModuleCat.ofHom
    { toFun := fun p ↦ ⟨((inv fV).hom p.1.1, (inv fW).hom p.1.2), hinv_mem p⟩
      map_add' := fun _ _ ↦ Subtype.ext <| Prod.ext (map_add _ _ _) (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext <| Prod.ext (map_smul _ _ _) (map_smul _ _ _) }, ?_, ?_⟩
  · refine ModuleCat.hom_ext <| LinearMap.ext fun ⟨⟨v, w⟩, _⟩ ↦ Subtype.ext <| Prod.ext ?_ ?_
    · exact congrArg (fun α : V.obj (x + s) ⟶ V.obj (x + s) ↦ α.hom v) (IsIso.hom_inv_id fV)
    · exact congrArg (fun α : W.obj (x + (Δ : ℝ) - s) ⟶ W.obj (x + (Δ : ℝ) - s) ↦ α.hom w)
        (IsIso.hom_inv_id fW)
  · refine ModuleCat.hom_ext <| LinearMap.ext fun ⟨⟨v, w⟩, _⟩ ↦ Subtype.ext <| Prod.ext ?_ ?_
    · exact congrArg (fun α : V.obj (y + s) ⟶ V.obj (y + s) ↦ α.hom v) (IsIso.inv_hom_id fV)
    · exact congrArg (fun α : W.obj (y + (Δ : ℝ) - s) ⟶ W.obj (y + (Δ : ℝ) - s) ↦ α.hom w)
        (IsIso.inv_hom_id fW)

/-- Explicit `|s - s'|`-interleaving between `interpDiagram I hs` and `interpDiagram I hs'` for
any `s, s' ∈ [0, Δ]`. -/
@[expose] noncomputable def interleavingInterpDiagram {F : Type u} [Ring F]
    {V W : ℝ ⥤ ModuleCat.{u} F} {Δ : ℝ≥0}
    (I : Interleaving V W (monotone_shift_nonneg Preorder.monotone_realShiftRay Δ))
    {s s' : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (Δ : ℝ)) (hs' : s' ∈ Set.Icc (0 : ℝ) (Δ : ℝ)) :
    Interleaving (interpDiagram I hs) (interpDiagram I hs')
      (monotone_shift_nonneg Preorder.monotone_realShiftRay (Real.toNNReal |s - s'|)) where
  φ x := ModuleCat.ofHom
    { toFun := fun ⟨⟨v, w⟩, h⟩ ↦
        ⟨((V.map (homOfLE (by
            rw [Preorder.realShiftRay_apply, Real.coe_toNNReal _ (abs_nonneg _)]
            linarith [le_abs_self (s - s'), neg_le_abs (s - s')]))).hom v,
          (W.map (homOfLE (by
            rw [Preorder.realShiftRay_apply, Real.coe_toNNReal _ (abs_nonneg _)]
            linarith [le_abs_self (s - s'), neg_le_abs (s - s')]))).hom w), by
          rw [mem_interpSubmodule_iff] at h ⊢
          have hφ := congrArg (fun α : V.obj (x + s) ⟶
              W.obj (x + Preorder.realShiftRay (Real.toNNReal |s - s'|) + s' +
                Preorder.realShiftRay Δ) ↦ α.hom v)
            (I.naturality_φ (by
              rw [Preorder.realShiftRay_apply, Real.coe_toNNReal _ (abs_nonneg _)]
              linarith [le_abs_self (s - s'), neg_le_abs (s - s')]))
          have hψ := congrArg (fun α : W.obj (x + (Δ : ℝ) - s) ⟶
              V.obj (x + Preorder.realShiftRay (Real.toNNReal |s - s'|) + (Δ : ℝ) - s' +
                Preorder.realShiftRay Δ) ↦ α.hom w)
            (I.naturality_ψ (by
              rw [Preorder.realShiftRay_apply, Real.coe_toNNReal _ (abs_nonneg _)]
              linarith [le_abs_self (s - s'), neg_le_abs (s - s')]))
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hφ hψ
          dsimp only at h ⊢
          refine ⟨?_, ?_⟩
          · rw [hφ, h.1, ← LinearMap.comp_apply ((W.map _).hom),
              ← ModuleCat.hom_comp, ← W.map_comp, ← LinearMap.comp_apply ((W.map _).hom),
              ← ModuleCat.hom_comp, ← W.map_comp]
            exact congrArg (fun α : W.obj _ ⟶ W.obj _ ↦ α.hom w)
              (congrArg W.map (Subsingleton.elim _ _))
          · rw [hψ, h.2, ← LinearMap.comp_apply ((V.map _).hom),
              ← ModuleCat.hom_comp, ← V.map_comp, ← LinearMap.comp_apply ((V.map _).hom),
              ← ModuleCat.hom_comp, ← V.map_comp]
            exact congrArg (fun α : V.obj _ ⟶ V.obj _ ↦ α.hom v)
              (congrArg V.map (Subsingleton.elim _ _))⟩
      map_add' := fun _ _ ↦ Subtype.ext <| Prod.ext (map_add _ _ _) (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext <| Prod.ext (map_smul _ _ _) (map_smul _ _ _) }
  ψ x := ModuleCat.ofHom
    { toFun := fun ⟨⟨v, w⟩, h⟩ ↦
        ⟨((V.map (homOfLE (by
            rw [Preorder.realShiftRay_apply, Real.coe_toNNReal _ (abs_nonneg _)]
            linarith [le_abs_self (s - s'), neg_le_abs (s - s')]))).hom v,
          (W.map (homOfLE (by
            rw [Preorder.realShiftRay_apply, Real.coe_toNNReal _ (abs_nonneg _)]
            linarith [le_abs_self (s - s'), neg_le_abs (s - s')]))).hom w), by
          rw [mem_interpSubmodule_iff] at h ⊢
          have hφ := congrArg (fun α : V.obj (x + s') ⟶
              W.obj (x + Preorder.realShiftRay (Real.toNNReal |s - s'|) + s +
                Preorder.realShiftRay Δ) ↦ α.hom v)
            (I.naturality_φ (by
              rw [Preorder.realShiftRay_apply, Real.coe_toNNReal _ (abs_nonneg _)]
              linarith [le_abs_self (s - s'), neg_le_abs (s - s')]))
          have hψ := congrArg (fun α : W.obj (x + (Δ : ℝ) - s') ⟶
              V.obj (x + Preorder.realShiftRay (Real.toNNReal |s - s'|) + (Δ : ℝ) - s +
                Preorder.realShiftRay Δ) ↦ α.hom w)
            (I.naturality_ψ (by
              rw [Preorder.realShiftRay_apply, Real.coe_toNNReal _ (abs_nonneg _)]
              linarith [le_abs_self (s - s'), neg_le_abs (s - s')]))
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hφ hψ
          dsimp only at h ⊢
          refine ⟨?_, ?_⟩
          · rw [hφ, h.1, ← LinearMap.comp_apply ((W.map _).hom),
              ← ModuleCat.hom_comp, ← W.map_comp, ← LinearMap.comp_apply ((W.map _).hom),
              ← ModuleCat.hom_comp, ← W.map_comp]
            exact congrArg (fun α : W.obj _ ⟶ W.obj _ ↦ α.hom w)
              (congrArg W.map (Subsingleton.elim _ _))
          · rw [hψ, h.2, ← LinearMap.comp_apply ((V.map _).hom),
              ← ModuleCat.hom_comp, ← V.map_comp, ← LinearMap.comp_apply ((V.map _).hom),
              ← ModuleCat.hom_comp, ← V.map_comp]
            exact congrArg (fun α : V.obj _ ⟶ V.obj _ ↦ α.hom v)
              (congrArg V.map (Subsingleton.elim _ _))⟩
      map_add' := fun _ _ ↦ Subtype.ext <| Prod.ext (map_add _ _ _) (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext <| Prod.ext (map_smul _ _ _) (map_smul _ _ _) }
  naturality_φ {_ _} _ := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨⟨v, w⟩, _⟩
    refine Subtype.ext <| Prod.ext ?_ ?_
    · change (V.map _).hom ((V.map _).hom v) = (V.map _).hom ((V.map _).hom v)
      rw [← LinearMap.comp_apply ((V.map _).hom), ← ModuleCat.hom_comp, ← V.map_comp,
        ← LinearMap.comp_apply ((V.map _).hom), ← ModuleCat.hom_comp, ← V.map_comp]
      exact congrArg (fun α : V.obj _ ⟶ V.obj _ ↦ α.hom v)
        (congrArg V.map (Subsingleton.elim _ _))
    · change (W.map _).hom ((W.map _).hom w) = (W.map _).hom ((W.map _).hom w)
      rw [← LinearMap.comp_apply ((W.map _).hom), ← ModuleCat.hom_comp, ← W.map_comp,
        ← LinearMap.comp_apply ((W.map _).hom), ← ModuleCat.hom_comp, ← W.map_comp]
      exact congrArg (fun α : W.obj _ ⟶ W.obj _ ↦ α.hom w)
        (congrArg W.map (Subsingleton.elim _ _))
  naturality_ψ {_ _} _ := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨⟨v, w⟩, _⟩
    refine Subtype.ext <| Prod.ext ?_ ?_
    · change (V.map _).hom ((V.map _).hom v) = (V.map _).hom ((V.map _).hom v)
      rw [← LinearMap.comp_apply ((V.map _).hom), ← ModuleCat.hom_comp, ← V.map_comp,
        ← LinearMap.comp_apply ((V.map _).hom), ← ModuleCat.hom_comp, ← V.map_comp]
      exact congrArg (fun α : V.obj _ ⟶ V.obj _ ↦ α.hom v)
        (congrArg V.map (Subsingleton.elim _ _))
    · change (W.map _).hom ((W.map _).hom w) = (W.map _).hom ((W.map _).hom w)
      rw [← LinearMap.comp_apply ((W.map _).hom), ← ModuleCat.hom_comp, ← W.map_comp,
        ← LinearMap.comp_apply ((W.map _).hom), ← ModuleCat.hom_comp, ← W.map_comp]
      exact congrArg (fun α : W.obj _ ⟶ W.obj _ ↦ α.hom w)
        (congrArg W.map (Subsingleton.elim _ _))
  φ_ψ _ := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨⟨v, w⟩, _⟩
    refine Subtype.ext <| Prod.ext ?_ ?_
    · change (V.map _).hom ((V.map _).hom v) = (V.map _).hom v
      rw [← LinearMap.comp_apply ((V.map _).hom), ← ModuleCat.hom_comp, ← V.map_comp]
      exact congrArg (fun α : V.obj _ ⟶ V.obj _ ↦ α.hom v)
        (congrArg V.map (Subsingleton.elim _ _))
    · change (W.map _).hom ((W.map _).hom w) = (W.map _).hom w
      rw [← LinearMap.comp_apply ((W.map _).hom), ← ModuleCat.hom_comp, ← W.map_comp]
      exact congrArg (fun α : W.obj _ ⟶ W.obj _ ↦ α.hom w)
        (congrArg W.map (Subsingleton.elim _ _))
  ψ_φ _ := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨⟨v, w⟩, _⟩
    refine Subtype.ext <| Prod.ext ?_ ?_
    · change (V.map _).hom ((V.map _).hom v) = (V.map _).hom v
      rw [← LinearMap.comp_apply ((V.map _).hom), ← ModuleCat.hom_comp, ← V.map_comp]
      exact congrArg (fun α : V.obj _ ⟶ V.obj _ ↦ α.hom v)
        (congrArg V.map (Subsingleton.elim _ _))
    · change (W.map _).hom ((W.map _).hom w) = (W.map _).hom w
      rw [← LinearMap.comp_apply ((W.map _).hom), ← ModuleCat.hom_comp, ← W.map_comp]
      exact congrArg (fun α : W.obj _ ⟶ W.obj _ ↦ α.hom w)
        (congrArg W.map (Subsingleton.elim _ _))

/-- Underlying-pair evaluation of the forward shift map `φ` of `interleavingInterpDiagram`. -/
lemma interleavingInterpDiagram_φ_apply_val {F : Type u} [Ring F]
    {V W : ℝ ⥤ ModuleCat.{u} F} {Δ : ℝ≥0}
    (I : Interleaving V W (monotone_shift_nonneg Preorder.monotone_realShiftRay Δ))
    {s s' : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (Δ : ℝ)) (hs' : s' ∈ Set.Icc (0 : ℝ) (Δ : ℝ))
    (x : ℝ) (p : (interpDiagram I hs).obj x) :
    (((interleavingInterpDiagram I hs hs').φ x).hom p).1 =
      ((V.map (homOfLE (by
          rw [Preorder.realShiftRay_apply, Real.coe_toNNReal _ (abs_nonneg _)]
          linarith [le_abs_self (s - s'), neg_le_abs (s - s')]))).hom p.1.1,
       (W.map (homOfLE (by
          rw [Preorder.realShiftRay_apply, Real.coe_toNNReal _ (abs_nonneg _)]
          linarith [le_abs_self (s - s'), neg_le_abs (s - s')]))).hom p.1.2) :=
  rfl

/-- Underlying-pair evaluation of the backward shift map `ψ` of `interleavingInterpDiagram`. -/
lemma interleavingInterpDiagram_ψ_apply_val {F : Type u} [Ring F]
    {V W : ℝ ⥤ ModuleCat.{u} F} {Δ : ℝ≥0}
    (I : Interleaving V W (monotone_shift_nonneg Preorder.monotone_realShiftRay Δ))
    {s s' : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (Δ : ℝ)) (hs' : s' ∈ Set.Icc (0 : ℝ) (Δ : ℝ))
    (x : ℝ) (p : (interpDiagram I hs').obj x) :
    (((interleavingInterpDiagram I hs hs').ψ x).hom p).1 =
      ((V.map (homOfLE (by
          rw [Preorder.realShiftRay_apply, Real.coe_toNNReal _ (abs_nonneg _)]
          linarith [le_abs_self (s - s'), neg_le_abs (s - s')]))).hom p.1.1,
       (W.map (homOfLE (by
          rw [Preorder.realShiftRay_apply, Real.coe_toNNReal _ (abs_nonneg _)]
          linarith [le_abs_self (s - s'), neg_le_abs (s - s')]))).hom p.1.2) :=
  rfl

private noncomputable def barGap {n : ℕ} (D : Fin n → ℝ × WithTop ℝ) : ℝ :=
  let coords : Finset ℝ := Finset.univ.biUnion fun i ↦
    {(D i).1} ∪ Option.toFinset (D i).2
  let lens : Finset ℝ := Finset.univ.image fun i ↦ match (D i).2 with
    | ⊤ => (1 : ℝ) | (r : ℝ) => r - (D i).1
  let gaps : Finset ℝ := coords.biUnion fun x ↦ coords.image fun y ↦
    if x = y then 1 else |x - y|
  (insert (1 : ℝ) (lens ∪ gaps)).inf' (Finset.insert_nonempty _ _) id

private lemma barGap_pos {n : ℕ} (D : Fin n → ℝ × WithTop ℝ)
    (hDv : ∀ i : Fin n, ((D i).1 : WithTop ℝ) < (D i).2) : 0 < barGap D := by
  dsimp only [barGap]
  rw [Finset.lt_inf'_iff]
  intro r hr
  rcases Finset.mem_insert.mp hr with rfl | hr
  · exact zero_lt_one
  · rcases Finset.mem_union.mp hr with hr | hr
    · rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
      cases hb : (D i).2 with
      | top => simp
      | coe s =>
        have hlt := hDv i; rw [hb, WithTop.coe_lt_coe] at hlt
        simp only [id_eq]; linarith
    · rcases Finset.mem_biUnion.mp hr with ⟨x, _, hr⟩
      rcases Finset.mem_image.mp hr with ⟨y, _, rfl⟩
      split_ifs with hxy
      · exact zero_lt_one
      · exact abs_pos.mpr (sub_ne_zero.mpr hxy)

private lemma barGap_le_len {n : ℕ} (D : Fin n → ℝ × WithTop ℝ) (i : Fin n) (r : ℝ)
    (hr : (D i).2 = (r : WithTop ℝ)) : barGap D ≤ r - (D i).1 := by
  dsimp only [barGap]
  have hmem : (match (D i).2 with | ⊤ => (1 : ℝ) | (s : ℝ) => s - (D i).1) ∈
      insert (1 : ℝ) ((Finset.univ.image fun j ↦ match (D j).2 with
        | ⊤ => (1 : ℝ) | (s : ℝ) => s - (D j).1) ∪
        ((Finset.univ.biUnion fun j ↦ {(D j).1} ∪ Option.toFinset (D j).2).biUnion fun x ↦
          (Finset.univ.biUnion fun j ↦ {(D j).1} ∪ Option.toFinset (D j).2).image fun y ↦
            if x = y then 1 else |x - y|)) :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  exact (Finset.inf'_le id hmem).trans_eq (by rw [id_eq, hr])

private lemma barGap_le_gap {n : ℕ} (D : Fin n → ℝ × WithTop ℝ) (i₁ i₂ : Fin n)
    {x y : ℝ} (hx : x ∈ ({(D i₁).1} ∪ Option.toFinset (D i₁).2 : Finset ℝ))
    (hy : y ∈ ({(D i₂).1} ∪ Option.toFinset (D i₂).2 : Finset ℝ)) (hne : x ≠ y) :
    barGap D ≤ |x - y| := by
  let coords : Finset ℝ := Finset.univ.biUnion fun i ↦ {(D i).1} ∪ Option.toFinset (D i).2
  have hcx : x ∈ coords := Finset.mem_biUnion.mpr ⟨i₁, Finset.mem_univ _, hx⟩
  have hcy : y ∈ coords := Finset.mem_biUnion.mpr ⟨i₂, Finset.mem_univ _, hy⟩
  dsimp only [barGap]
  have hmem : (if x = y then (1 : ℝ) else |x - y|) ∈
      insert (1 : ℝ) ((Finset.univ.image fun j ↦ match (D j).2 with
        | ⊤ => (1 : ℝ) | (s : ℝ) => s - (D j).1) ∪
        (coords.biUnion fun u ↦ coords.image fun v ↦ if u = v then 1 else |u - v|)) :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨x, hcx, Finset.mem_image.mpr ⟨y, hcy, rfl⟩⟩))
  exact (Finset.inf'_le id hmem).trans_eq (by simp [hne])

private lemma barcodeBottleneckDist_eq_zero_of_directSum_iso {F : Type u} [DivisionRing F]
    {ι₁ : Type w₁} {ι₂ : Type w₂}
    (B : ι₁ → ℝ × WithTop ℝ) (C : ι₂ → ℝ × WithTop ℝ)
    (hBv : ∀ i : ι₁, ((B i).1 : WithTop ℝ) < (B i).2)
    (hCv : ∀ j : ι₂, ((C j).1 : WithTop ℝ) < (C j).2)
    [HasCoproduct fun i : ι₁ ↦ intervalModule F (Set.IocTop (B i).1 (B i).2)]
    [HasCoproduct fun j : ι₂ ↦ intervalModule F (Set.IocTop (C j).1 (C j).2)]
    (e : (∐ fun i : ι₁ ↦ intervalModule F (Set.IocTop (B i).1 (B i).2)) ≅
      (∐ fun j : ι₂ ↦ intervalModule F (Set.IocTop (C j).1 (C j).2))) :
    barcodeBottleneckDist B C = 0 := by
  classical
  obtain ⟨σ, hσ⟩ := exists_equiv_of_directSum_intervalModule_iso_of_divisionRing
    (fun i ↦ Set.IocTop (B i).1 (B i).2) (fun j ↦ Set.IocTop (C j).1 (C j).2)
    (fun i ↦ Set.isPosetConnected_IocTop (hBv i))
    (fun j ↦ Set.isPosetConnected_IocTop (hCv j)) ⟨e⟩
  have h_aux : ∀ {a₁ c₁ : ℝ} {b₁ d₁ : WithTop ℝ}, (a₁ : WithTop ℝ) < b₁ →
      (∀ t : ℝ, t ∈ Set.IocTop a₁ b₁ ↔ t ∈ Set.IocTop c₁ d₁) →
      a₁ ≤ c₁ ∧ b₁ ≤ d₁ := by
    intro a₁ c₁ b₁ d₁ ha₁ hiff
    refine ⟨?_, ?_⟩
    · by_contra! hca
      obtain ⟨t₀, ht₀⟩ := Set.nonempty_IocTop_iff.mpr ha₁
      have hc₁ : (c₁ : WithTop ℝ) < d₁ := Set.nonempty_IocTop_iff.mp ⟨t₀, (hiff t₀).mp ht₀⟩
      obtain ⟨t, ht1, ht2⟩ := Set.nonempty_IocTop_iff.mpr
        (lt_min hc₁ (WithTop.coe_lt_coe.mpr hca))
      have ht_in : t ∈ Set.IocTop c₁ d₁ := ⟨ht1, ht2.trans (min_le_left _ _)⟩
      have hta := (hiff t).mpr ht_in
      have hle : (t : WithTop ℝ) ≤ (a₁ : WithTop ℝ) := ht2.trans (min_le_right _ _)
      exact absurd (hta.1.trans_le (WithTop.coe_le_coe.mp hle)) (lt_irrefl _)
    · cases b₁ with
      | top =>
        cases d₁ with
        | top => exact le_rfl
        | coe r =>
          have ht : max a₁ r + 1 ∈ Set.IocTop a₁ ⊤ :=
            ⟨(le_max_left a₁ r).trans_lt (lt_add_one _), le_top⟩
          have htc := (hiff (max a₁ r + 1)).mp ht
          exact absurd (WithTop.coe_le_coe.mp htc.2)
            (not_le_of_gt ((le_max_right a₁ r).trans_lt (lt_add_one _)))
      | coe r =>
        have hr_in : r ∈ Set.IocTop a₁ (r : WithTop ℝ) :=
          ⟨WithTop.coe_lt_coe.mp ha₁, le_rfl⟩
        exact ((hiff r).mp hr_in).2
  have hBC : B = C ∘ σ := funext fun i ↦ by
    have hmem : ∀ t : ℝ, t ∈ Set.IocTop (B i).1 (B i).2 ↔
        t ∈ Set.IocTop (C (σ i)).1 (C (σ i)).2 := fun t ↦ by rw [hσ i]
    have h1 := h_aux (hBv i) hmem
    have h2 := h_aux (hCv (σ i)) fun t ↦ (hmem t).symm
    exact Prod.ext (le_antisymm h1.1 h2.1) (le_antisymm h1.2 h2.2)
  rw [hBC]
  change barcodeBottleneckDist (C ∘ σ) (C ∘ Equiv.refl ι₂) = 0
  rw [barcodeBottleneckDist_comp_equiv, barcodeBottleneckDist_self]

private noncomputable def interleavingCongrIso {F : Type u} [Ring F]
    {V V' W W' : ℝ ⥤ ModuleCat.{u} F} {v : ℝ} {hv : 0 ≤ v}
    (I : Interleaving V W hv) (eV : V' ≅ V) (eW : W ≅ W') : Interleaving V' W' hv :=
  (((Interleaving.ofIso eV).trans I).trans (Interleaving.ofIso eW)).mono
    (by rw [zero_add, add_zero])

/-- **1-Parameter Finite-Type Barcode Isometry Theorem**: over any division ring `F`, for two
finite extended barcodes `B` and `C` with `(B i).1 < (B i).2` and `(C j).1 < (C j).2`,
the 1-parameter interleaving distance equals `barcodeBottleneckDist B C`. -/
theorem realInterleavingDist_directSum_IocTop_eq_barcodeBottleneckDist
    (F : Type u) [DivisionRing F] {ι₁ : Type w₁} {ι₂ : Type w₂} [Finite ι₁] [Finite ι₂]
    (B : ι₁ → ℝ × WithTop ℝ) (C : ι₂ → ℝ × WithTop ℝ)
    (hBv : ∀ i : ι₁, ((B i).1 : WithTop ℝ) < (B i).2)
    (hCv : ∀ j : ι₂, ((C j).1 : WithTop ℝ) < (C j).2)
    [HasCoproduct fun i : ι₁ ↦ intervalModule F (Set.IocTop (B i).1 (B i).2)]
    [HasCoproduct fun j : ι₂ ↦ intervalModule F (Set.IocTop (C j).1 (C j).2)] :
    realInterleavingDist (∐ fun i : ι₁ ↦ intervalModule F (Set.IocTop (B i).1 (B i).2))
      (∐ fun j : ι₂ ↦ intervalModule F (Set.IocTop (C j).1 (C j).2)) =
      barcodeBottleneckDist B C := by
  refine le_antisymm (realInterleavingDist_directSum_IocTop_le_barcodeBottleneckDist F B C) ?_
  rw [realInterleavingDist_def, interleavingDist_def, le_sInf_iff]
  rintro _ ⟨Δ, ⟨I⟩, rfl⟩
  dsimp only
  rw [← ENNReal.ofReal_coe_nnreal]
  let _ := Fintype.ofFinite ι₁; let _ := Fintype.ofFinite ι₂
  let V := ∐ fun i : ι₁ ↦ intervalModule F (Set.IocTop (B i).1 (B i).2)
  let W := ∐ fun j : ι₂ ↦ intervalModule F (Set.IocTop (C j).1 (C j).2)
  have hV : IsFiniteTypeDiagram V := isFiniteTypeDiagram_directSum_IocTop F B
  have hW : IsFiniteTypeDiagram W := isFiniteTypeDiagram_directSum_IocTop F C
  have hdecomp : ∀ t : ℝ, (ht : t ∈ Set.Icc (0 : ℝ) (Δ : ℝ)) →
      ∃ (r : ℕ) (D : Fin r → ℝ × WithTop ℝ), (∀ k, ((D k).1 : WithTop ℝ) < (D k).2) ∧
        Nonempty (interpDiagram I ht ≅ ∐ fun k : Fin r ↦
          intervalModule F (Set.IocTop (D k).1 (D k).2)) :=
    fun t ht ↦ exists_iso_directSum_IocTop_of_isFiniteTypeDiagram
      (isFiniteTypeDiagram_interpDiagram I hV hW ht)
  let rOf (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (Δ : ℝ)) : ℕ := (hdecomp t ht).choose
  let barOf (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (Δ : ℝ)) : Fin (rOf t ht) → ℝ × WithTop ℝ :=
    (hdecomp t ht).choose_spec.choose
  have hbarV (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (Δ : ℝ)) :
      ∀ k, ((barOf t ht k).1 : WithTop ℝ) < (barOf t ht k).2 :=
    (hdecomp t ht).choose_spec.choose_spec.1
  let isoOf (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (Δ : ℝ)) :
      interpDiagram I ht ≅ ∐ fun k : Fin (rOf t ht) ↦
        intervalModule F (Set.IocTop (barOf t ht k).1 (barOf t ht k).2) :=
    Classical.choice (hdecomp t ht).choose_spec.choose_spec.2
  let S : Set ℝ := {t : ℝ | ∃ ht : t ∈ Set.Icc (0 : ℝ) (Δ : ℝ),
    barcodeBottleneckDist B (barOf t ht) ≤ ENNReal.ofReal t}
  have h0_mem : 0 ∈ S := by
    refine ⟨Set.left_mem_Icc.mpr (NNReal.coe_nonneg Δ), ?_⟩
    rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero]
    exact barcodeBottleneckDist_eq_zero_of_directSum_iso B
      (barOf 0 (Set.left_mem_Icc.mpr (NNReal.coe_nonneg Δ))) hBv (hbarV 0 _)
      ((interpDiagramZeroIso I).symm.trans (isoOf 0 _))
  have hS_bdd : BddAbove S := ⟨(Δ : ℝ), fun t ⟨ht, _⟩ ↦ ht.2⟩
  let T : ℝ := sSup S
  have hT_mem_Icc : T ∈ Set.Icc (0 : ℝ) (Δ : ℝ) :=
    ⟨le_csSup hS_bdd h0_mem, csSup_le ⟨0, h0_mem⟩ fun t ⟨ht, _⟩ ↦ ht.2⟩
  have hT_in_S : T ∈ S := by
    by_cases hT0 : T = 0
    · exact hT0 ▸ h0_mem
    · have hTpos : 0 < T := lt_of_le_of_ne hT_mem_Icc.1 (Ne.symm hT0)
      let g := barGap (barOf T hT_mem_Icc)
      have hg : 0 < g := barGap_pos _ (hbarV T hT_mem_Icc)
      obtain ⟨t₀, ⟨ht₀_icc, ht₀_dist⟩, ht₀_gt⟩ :=
        (lt_csSup_iff hS_bdd ⟨0, h0_mem⟩).mp (show max 0 (T - g / 7) < T from
          max_lt hTpos (by linarith))
      have ht₀_le : t₀ ≤ T := le_csSup hS_bdd ⟨ht₀_icc, ht₀_dist⟩
      have hgap_T : (Real.toNNReal |T - t₀| : ℝ) < g / 6 := by
        rw [Real.coe_toNNReal _ (abs_nonneg _), abs_of_nonneg (sub_nonneg.mpr ht₀_le)]
        linarith [le_max_right 0 (T - g / 7)]
      have hI_T : Interleaving
          (∐ fun k : Fin (rOf T hT_mem_Icc) ↦
            intervalModule F (Set.IocTop (barOf T hT_mem_Icc k).1 (barOf T hT_mem_Icc k).2))
          (∐ fun k : Fin (rOf t₀ ht₀_icc) ↦
            intervalModule F (Set.IocTop (barOf t₀ ht₀_icc k).1 (barOf t₀ ht₀_icc k).2))
          (monotone_shift_nonneg Preorder.monotone_realShiftRay (Real.toNNReal |T - t₀|)) :=
        interleavingCongrIso (interleavingInterpDiagram I hT_mem_Icc ht₀_icc)
          (isoOf T hT_mem_Icc).symm (isoOf t₀ ht₀_icc)
      have hd_Tt₀ : barcodeBottleneckDist (barOf T hT_mem_Icc) (barOf t₀ ht₀_icc) ≤
          ENNReal.ofReal (T - t₀) := by
        have hcoe₀ : (Real.toNNReal |T - t₀| : ℝ) = T - t₀ :=
          (Real.coe_toNNReal _ (abs_nonneg _)).trans (abs_of_nonneg (sub_nonneg.mpr ht₀_le))
        simpa only [hcoe₀] using
          barcodeBottleneckDist_le_of_interleaving_of_gap
            (barOf T hT_mem_Icc) (barOf t₀ ht₀_icc) (barGap_le_len _)
            (fun i₁ i₂ x hx y hy ↦ barGap_le_gap _ i₁ i₂ hx hy) hI_T hgap_T
      refine ⟨hT_mem_Icc, (barcodeBottleneckDist_triangle B (barOf t₀ ht₀_icc)
          (barOf T hT_mem_Icc)).trans ?_⟩
      rw [barcodeBottleneckDist_comm (barOf t₀ ht₀_icc) (barOf T hT_mem_Icc)]
      exact (add_le_add ht₀_dist hd_Tt₀).trans_eq
        ((ENNReal.ofReal_add ht₀_icc.1 (sub_nonneg.mpr ht₀_le)).symm.trans (by ring_nf))
  have hT_eq_Delta : T = (Δ : ℝ) := by
    by_contra hne
    have hTlt : T < (Δ : ℝ) := lt_of_le_of_ne hT_mem_Icc.2 hne
    let g := barGap (barOf T hT_mem_Icc)
    have hg : 0 < g := barGap_pos _ (hbarV T hT_mem_Icc)
    let t₁ : ℝ := min (Δ : ℝ) (T + g / 7)
    have hTt₁ : T < t₁ := lt_min hTlt (by linarith)
    have ht₁_icc : t₁ ∈ Set.Icc (0 : ℝ) (Δ : ℝ) :=
      ⟨hT_mem_Icc.1.trans hTt₁.le, min_le_left _ _⟩
    have hgap_t₁ : (Real.toNNReal |T - t₁| : ℝ) < g / 6 := by
      rw [Real.coe_toNNReal _ (abs_nonneg _), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hTt₁.le)]
      linarith [min_le_right (Δ : ℝ) (T + g / 7)]
    have hI_t₁ : Interleaving
        (∐ fun k : Fin (rOf T hT_mem_Icc) ↦
          intervalModule F (Set.IocTop (barOf T hT_mem_Icc k).1 (barOf T hT_mem_Icc k).2))
        (∐ fun k : Fin (rOf t₁ ht₁_icc) ↦
          intervalModule F (Set.IocTop (barOf t₁ ht₁_icc k).1 (barOf t₁ ht₁_icc k).2))
        (monotone_shift_nonneg Preorder.monotone_realShiftRay (Real.toNNReal |T - t₁|)) :=
      interleavingCongrIso (interleavingInterpDiagram I hT_mem_Icc ht₁_icc)
        (isoOf T hT_mem_Icc).symm (isoOf t₁ ht₁_icc)
    have hd_Tt₁ : barcodeBottleneckDist (barOf T hT_mem_Icc) (barOf t₁ ht₁_icc) ≤
        ENNReal.ofReal (t₁ - T) := by
      have hcoe₁ : (Real.toNNReal |T - t₁| : ℝ) = t₁ - T := by
        rw [Real.coe_toNNReal _ (abs_nonneg _), abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr hTt₁.le)]
      simpa only [hcoe₁] using
        barcodeBottleneckDist_le_of_interleaving_of_gap
          (barOf T hT_mem_Icc) (barOf t₁ ht₁_icc) (barGap_le_len _)
          (fun i₁ i₂ x hx y hy ↦ barGap_le_gap _ i₁ i₂ hx hy) hI_t₁ hgap_t₁
    rcases hT_in_S with ⟨hT_icc', hT_dist⟩
    have ht₁_S : t₁ ∈ S := ⟨ht₁_icc, (barcodeBottleneckDist_triangle B
        (barOf T hT_mem_Icc) (barOf t₁ ht₁_icc)).trans
      ((add_le_add hT_dist hd_Tt₁).trans_eq
        ((ENNReal.ofReal_add hT_mem_Icc.1 (sub_nonneg.mpr hTt₁.le)).symm.trans (by ring_nf)))⟩
    exact not_le_of_gt hTt₁ (le_csSup hS_bdd ht₁_S)
  rcases hT_in_S with ⟨hT_icc', hB_Δ⟩
  have hΔ_C : barcodeBottleneckDist (barOf T hT_icc') C = 0 :=
    barcodeBottleneckDist_eq_zero_of_directSum_iso (barOf T hT_icc') C (hbarV T hT_icc') hCv
      ((isoOf T hT_icc').symm.trans (by
        have heq : interpDiagram I hT_icc' =
            interpDiagram I (Set.right_mem_Icc.mpr (NNReal.coe_nonneg Δ)) := by
          clear hB_Δ
          revert hT_icc'
          rw [hT_eq_Delta]
          exact fun _ ↦ rfl
        exact (eqToIso heq).trans (interpDiagramDeltaIso I)))
  exact (barcodeBottleneckDist_triangle B (barOf T hT_icc') C).trans
    ((add_le_add hB_Δ hΔ_C.le).trans_eq (by rw [add_zero, hT_eq_Delta]))

private lemma realInterleavingDist_congr_iso {F : Type u} [Ring F]
    {A A' B B' : ℝ ⥤ ModuleCat.{u} F} (eA : A ≅ A') (eB : B ≅ B') :
    realInterleavingDist A B = realInterleavingDist A' B' := by
  refine le_antisymm ?_ ?_
  · calc realInterleavingDist A B
      _ ≤ realInterleavingDist A A' + realInterleavingDist A' B :=
          realInterleavingDist_triangle A A' B
      _ = realInterleavingDist A' B := by rw [realInterleavingDist_eq_zero_of_iso eA, zero_add]
      _ ≤ realInterleavingDist A' B' + realInterleavingDist B' B :=
          realInterleavingDist_triangle A' B' B
      _ = realInterleavingDist A' B' := by
          rw [realInterleavingDist_eq_zero_of_iso eB.symm, add_zero]
  · calc realInterleavingDist A' B'
      _ ≤ realInterleavingDist A' A + realInterleavingDist A B' :=
          realInterleavingDist_triangle A' A B'
      _ = realInterleavingDist A B' := by rw [realInterleavingDist_eq_zero_of_iso eA.symm, zero_add]
      _ ≤ realInterleavingDist A B + realInterleavingDist B B' :=
          realInterleavingDist_triangle A B B'
      _ = realInterleavingDist A B := by rw [realInterleavingDist_eq_zero_of_iso eB, add_zero]

/-- **Barcode Isometry Theorem for arbitrary finite-type persistence modules**: over any division
ring `F`, if `M` and `N` are finite-type persistence modules decomposing via `D₁` and `D₂`, then
`realInterleavingDist M N = barcodeBottleneckDist D₁ D₂`. -/
theorem realInterleavingDist_isFiniteTypeDiagram {F : Type u} [DivisionRing F]
    {M N : ℝ ⥤ ModuleCat.{u} F} (hM : IsFiniteTypeDiagram M) (hN : IsFiniteTypeDiagram N) :
    ∃ (r₁ r₂ : ℕ) (D₁ : Fin r₁ → ℝ × WithTop ℝ) (D₂ : Fin r₂ → ℝ × WithTop ℝ),
      (∀ i, ((D₁ i).1 : WithTop ℝ) < (D₁ i).2) ∧
      (∀ j, ((D₂ j).1 : WithTop ℝ) < (D₂ j).2) ∧
      Nonempty (M ≅ ∐ fun i : Fin r₁ ↦ intervalModule F (Set.IocTop (D₁ i).1 (D₁ i).2)) ∧
      Nonempty (N ≅ ∐ fun j : Fin r₂ ↦ intervalModule F (Set.IocTop (D₂ j).1 (D₂ j).2)) ∧
      realInterleavingDist M N = barcodeBottleneckDist D₁ D₂ := by
  obtain ⟨r₁, D₁, hD₁, ⟨eM⟩⟩ := exists_iso_directSum_IocTop_of_isFiniteTypeDiagram hM
  obtain ⟨r₂, D₂, hD₂, ⟨eN⟩⟩ := exists_iso_directSum_IocTop_of_isFiniteTypeDiagram hN
  refine ⟨r₁, r₂, D₁, D₂, hD₁, hD₂, ⟨eM⟩, ⟨eN⟩, ?_⟩
  exact (realInterleavingDist_congr_iso eM eN).trans
    (realInterleavingDist_directSum_IocTop_eq_barcodeBottleneckDist F D₁ D₂ hD₁ hD₂)

private noncomputable def coprodFinZeroIsoLocal {C : Type*} [Category* C] [HasZeroMorphisms C]
    [HasZeroObject C] (Z : Fin 0 → C) [HasCoproduct Z] : (∐ Z) ≅ 0 :=
  ((IsZero.iff_id_eq_zero _).mpr (Sigma.hom_ext _ _ fun k ↦ k.elim0)).isoZero

private noncomputable def coprodFinSuccIsoLocal {C : Type*} [Category* C] [HasZeroMorphisms C]
    [HasBinaryBiproducts C] {n : ℕ} (Z : Fin (n + 1) → C)
    [HasCoproduct Z] [HasCoproduct fun k : Fin n ↦ Z k.succ] :
    (∐ fun k : Fin (n + 1) ↦ Z k) ≅ Z 0 ⊞ (∐ fun k : Fin n ↦ Z k.succ) where
  hom := Sigma.desc (Fin.cases biprod.inl fun k ↦ Sigma.ι (fun j : Fin n ↦ Z j.succ) k ≫
    biprod.inr)
  inv := biprod.desc (Sigma.ι Z 0) (Sigma.desc fun k : Fin n ↦ Sigma.ι Z k.succ)
  hom_inv_id := Sigma.hom_ext _ _ (Fin.cases (by simp) fun k ↦ by simp)
  inv_hom_id := biprod.hom_ext' _ _ (by simp)
    (by
      rw [← Category.assoc, biprod.inr_desc, Category.comp_id]
      exact Sigma.hom_ext _ _ fun k ↦ by simp)

private noncomputable def biprodZeroIsoLocal {C : Type*} [Category* C] [HasZeroMorphisms C]
    [HasZeroObject C] [HasBinaryBiproducts C] (X : C) : X ≅ X ⊞ 0 where
  hom := biprod.inl
  inv := biprod.fst
  hom_inv_id := biprod.inl_fst
  inv_hom_id := biprod.hom_ext' _ _ (by simp) ((isZero_zero _).eq_of_src _ _)

private noncomputable def biprodIocTopIsoCoprod {F : Type u} [Ring F]
    (a : ℝ) (b : WithTop ℝ) (c : ℝ) (d : WithTop ℝ) :
    (intervalModule F (Set.IocTop a b) ⊞ intervalModule F (Set.IocTop c d)) ≅
      ∐ fun k : Fin 2 ↦ intervalModule F
        (Set.IocTop (![(a, b), (c, d)] k).1 (![(a, b), (c, d)] k).2) := by
  let Z : Fin 2 → ℝ ⥤ ModuleCat.{u} F := fun k ↦
    intervalModule F (Set.IocTop (![(a, b), (c, d)] k).1 (![(a, b), (c, d)] k).2)
  let Z1 : Fin 1 → ℝ ⥤ ModuleCat.{u} F := fun k ↦ Z k.succ
  have e1 : Z1 0 ⊞ 0 ≅ ∐ Z1 :=
    (biprod.mapIso (Iso.refl _) (coprodFinZeroIsoLocal (fun k : Fin 0 ↦ Z1 k.succ)).symm).trans
      (coprodFinSuccIsoLocal Z1).symm
  exact (biprod.mapIso (Iso.refl _) ((biprodZeroIsoLocal (Z1 0)).trans e1)).trans
    (coprodFinSuccIsoLocal Z).symm

/-- Direct-sum stability with an unbounded ray summand: over any division ring `F`, for `a < b₁`
and `a < b₂`,
`d_I(F_{(a, ∞)} ⊞ F_{(a, b₁]}, F_{(a, ∞)} ⊞ F_{(a, b₂]})` equals
`ENNReal.ofReal (min (max ((b₁ - a) / 2) ((b₂ - a) / 2)) |b₁ - b₂|)`. -/
theorem realInterleavingDist_intervalModule_Ioi_biprod_Ioc (F : Type u) [DivisionRing F]
    {a b₁ b₂ : ℝ} (hb₁ : a < b₁) (hb₂ : a < b₂) :
    realInterleavingDist
        (intervalModule F (Set.Ioi a) ⊞ intervalModule F (Set.Ioc a b₁))
        (intervalModule F (Set.Ioi a) ⊞ intervalModule F (Set.Ioc a b₂)) =
      ENNReal.ofReal (min (max ((b₁ - a) / 2) ((b₂ - a) / 2)) |b₁ - b₂|) := by
  let B : Fin 2 → ℝ × WithTop ℝ := ![(a, ⊤), (a, (b₁ : WithTop ℝ))]
  let C : Fin 2 → ℝ × WithTop ℝ := ![(a, ⊤), (a, (b₂ : WithTop ℝ))]
  have eB : (intervalModule F (Set.Ioi a) ⊞ intervalModule F (Set.Ioc a b₁)) ≅
      ∐ fun k : Fin 2 ↦ intervalModule F (Set.IocTop (B k).1 (B k).2) :=
    (biprod.mapIso (intervalModuleCongr F (Set.IocTop_top a).symm)
      (intervalModuleCongr F (Set.IocTop_coe a b₁).symm)).trans
      (biprodIocTopIsoCoprod a ⊤ a (b₁ : WithTop ℝ))
  have eC : (intervalModule F (Set.Ioi a) ⊞ intervalModule F (Set.Ioc a b₂)) ≅
      ∐ fun k : Fin 2 ↦ intervalModule F (Set.IocTop (C k).1 (C k).2) :=
    (biprod.mapIso (intervalModuleCongr F (Set.IocTop_top a).symm)
      (intervalModuleCongr F (Set.IocTop_coe a b₂).symm)).trans
      (biprodIocTopIsoCoprod a ⊤ a (b₂ : WithTop ℝ))
  rw [realInterleavingDist_congr_iso eB eC,
    realInterleavingDist_directSum_IocTop_eq_barcodeBottleneckDist F B C
      (fun k ↦ by fin_cases k <;> simp [B, WithTop.coe_lt_top, WithTop.coe_lt_coe, hb₁])
      (fun k ↦ by fin_cases k <;> simp [C, WithTop.coe_lt_top, WithTop.coe_lt_coe, hb₂])]
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ by fin_cases i <;> simp
  let m : ℝ := min (max ((b₁ - a) / 2) ((b₂ - a) / 2)) |b₁ - b₂|
  have hm : 0 ≤ m := le_min (le_max_of_le_left (by linarith)) (abs_nonneg _)
  refine le_antisymm ?_ ?_
  · rcases min_cases (max ((b₁ - a) / 2) ((b₂ - a) / 2)) |b₁ - b₂| with ⟨hmeq, _⟩ | ⟨hmeq, _⟩
    · let μ : Fin 2 ≃. Fin 2 :=
        { toFun := fun i ↦ if i = 0 then some 0 else none
          invFun := fun j ↦ if j = 0 then some 0 else none
          inv := fun i j ↦ by
            rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl <;> simp }
      refine barcodeBottleneckDist_le_of_matching (δ := m) ⟨hm, μ, ?_, ?_, ?_⟩
      · intro i j hij
        rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl <;> simp [μ] at hij
        simp [B, C]
      · intro i hi
        rcases hfin2 i with rfl | rfl <;> simp [μ] at hi
        dsimp only [B, m]; rw [Matrix.cons_val_one, Matrix.cons_val_zero, barDiagDist_coe, hmeq]
        exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
      · intro j hj
        rcases hfin2 j with rfl | rfl <;> simp [μ, PEquiv.symm] at hj
        dsimp only [C, m]; rw [Matrix.cons_val_one, Matrix.cons_val_zero, barDiagDist_coe, hmeq]
        exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    · refine barcodeBottleneckDist_le_of_matching (δ := m) ⟨hm, PEquiv.refl (Fin 2),
        fun i j hij ↦ ?_, by simp, by simp⟩
      rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl <;> simp at hij
      · simp [B, C]
      · dsimp only [B, C, m]
        rw [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
          hmeq]
        simp
  · rw [barcodeBottleneckDist_def, le_sInf_iff]
    rintro _ ⟨δ, ⟨hδ, μ, hp, hl, hr⟩, rfl⟩
    rw [ENNReal.ofReal_eq_coe_nnreal hm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    have h0 : μ 0 = some 0 := by
      rcases hopt : μ 0 with _ | j
      · have hd := hl 0 hopt; simp [B] at hd
      · rcases hfin2 j with rfl | rfl
        · rfl
        · have hd := hp 0 1 hopt; simp [B, C] at hd
    rcases h1 : μ 1 with _ | j
    · have hd₁ := hl 1 h1; have hj1 : μ.symm 1 = none := by
        rcases h1' : μ.symm 1 with _ | i
        · rfl
        · rcases hfin2 i with rfl | rfl
          · have := (PEquiv.eq_some_iff μ).mp h1'; simp [h0] at this
          · have := (PEquiv.eq_some_iff μ).mp h1'; simp [h1] at this
      have hd₂ := hr 1 hj1
      simp only [B, C, Matrix.cons_val_one, Matrix.cons_val_zero,
        barDiagDist_coe, ENNReal.ofReal_coe_nnreal] at hd₁ hd₂
      rw [ENNReal.ofReal_eq_coe_nnreal (by linarith), ENNReal.coe_le_coe,
        ← NNReal.coe_le_coe] at hd₁
      rw [ENNReal.ofReal_eq_coe_nnreal (by linarith), ENNReal.coe_le_coe,
        ← NNReal.coe_le_coe] at hd₂
      exact (min_le_left _ _).trans (max_le hd₁ hd₂)
    · rcases hfin2 j with rfl | rfl
      · have := (PEquiv.eq_some_iff μ).mpr h1; rw [(PEquiv.eq_some_iff μ).mpr h0] at this
        simp at this
      · have hd := hp 1 1 h1
        simp only [B, C, Matrix.cons_val_one, Matrix.cons_val_zero,
          barDist_coe_coe, sub_self, abs_zero, max_eq_right (abs_nonneg (b₁ - b₂)),
          ENNReal.ofReal_coe_nnreal] at hd
        rw [ENNReal.ofReal_eq_coe_nnreal (abs_nonneg (b₁ - b₂)), ENNReal.coe_le_coe,
          ← NNReal.coe_le_coe] at hd
        exact (min_le_right _ _).trans hd

/-- Direct-sum stability comparing `F_{(a, ∞)} ⊞ F_{(a, b]}` against `F_{(a, ∞)}`: equals
`ENNReal.ofReal ((b - a) / 2)` for `a < b`. -/
theorem realInterleavingDist_intervalModule_Ioi_biprod_Ioc_zero (F : Type u) [DivisionRing F]
    {a b : ℝ} (hab : a < b) :
    realInterleavingDist
        (intervalModule F (Set.Ioi a) ⊞ intervalModule F (Set.Ioc a b))
        (intervalModule F (Set.Ioi a)) =
      ENNReal.ofReal ((b - a) / 2) := by
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ by fin_cases i <;> simp
  let B : Fin 2 → ℝ × WithTop ℝ := ![(a, ⊤), (a, (b : WithTop ℝ))]
  let C : Fin 1 → ℝ × WithTop ℝ := ![(a, ⊤)]
  have eB : (intervalModule F (Set.Ioi a) ⊞ intervalModule F (Set.Ioc a b)) ≅
      ∐ fun k : Fin 2 ↦ intervalModule F (Set.IocTop (B k).1 (B k).2) :=
    (biprod.mapIso (intervalModuleCongr F (Set.IocTop_top a).symm)
      (intervalModuleCongr F (Set.IocTop_coe a b).symm)).trans
      (biprodIocTopIsoCoprod a ⊤ a (b : WithTop ℝ))
  have eC : intervalModule F (Set.Ioi a) ≅
      ∐ fun k : Fin 1 ↦ intervalModule F (Set.IocTop (C k).1 (C k).2) := by
    let Z : Fin 1 → ℝ ⥤ ModuleCat.{u} F := fun k ↦
      intervalModule F (Set.IocTop (C k).1 (C k).2)
    exact (intervalModuleCongr F (Set.IocTop_top a).symm).trans
      ((biprodZeroIsoLocal (Z 0)).trans
        ((biprod.mapIso (Iso.refl _) (coprodFinZeroIsoLocal (fun k : Fin 0 ↦ Z k.succ)).symm).trans
          (coprodFinSuccIsoLocal Z).symm))
  rw [realInterleavingDist_congr_iso eB eC,
    realInterleavingDist_directSum_IocTop_eq_barcodeBottleneckDist F B C
      (fun k ↦ by rcases hfin2 k with rfl | rfl <;>
        simp [B, WithTop.coe_lt_top, WithTop.coe_lt_coe, hab])
      (fun k ↦ by obtain rfl : k = 0 := Subsingleton.elim k 0; exact WithTop.coe_lt_top a)]
  have hnonneg : 0 ≤ (b - a) / 2 := by linarith
  refine le_antisymm ?_ ?_
  · let μ : Fin 2 ≃. Fin 1 :=
      { toFun := fun i ↦ if i = 0 then some 0 else none
        invFun := fun _ ↦ some 0
        inv := fun i j ↦ by
          obtain rfl : j = 0 := Subsingleton.elim j 0
          rcases hfin2 i with rfl | rfl <;> simp }
    refine barcodeBottleneckDist_le_of_matching (δ := (b - a) / 2) ⟨hnonneg, μ, ?_, ?_, ?_⟩
    · intro i j hij
      obtain rfl : j = 0 := Subsingleton.elim j 0
      rcases hfin2 i with rfl | rfl <;> simp [μ] at hij
      simp [B, C]
    · intro i hi
      rcases hfin2 i with rfl | rfl <;> simp [μ] at hi
      simp [B]
    · intro j hj
      obtain rfl : j = 0 := Subsingleton.elim j 0
      simp [μ, PEquiv.symm] at hj
  · rw [barcodeBottleneckDist_def, le_sInf_iff]
    rintro _ ⟨δ, ⟨hδ, μ, hp, hl, _⟩, rfl⟩
    rw [ENNReal.ofReal_eq_coe_nnreal hnonneg, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    have h0 : μ 0 = some 0 := by
      rcases hopt : μ 0 with _ | j
      · have hd := hl 0 hopt; simp [B] at hd
      · obtain rfl : j = 0 := Subsingleton.elim j 0; rfl
    have h1 : μ 1 = none := by
      rcases hopt : μ 1 with _ | j
      · rfl
      · obtain rfl : j = 0 := Subsingleton.elim j 0
        have := (PEquiv.eq_some_iff μ).mpr hopt
        rw [(PEquiv.eq_some_iff μ).mpr h0] at this; simp at this
    have hd := hl 1 h1
    simp only [B, Matrix.cons_val_one, Matrix.cons_val_zero,
      barDiagDist_coe, ENNReal.ofReal_coe_nnreal] at hd
    rwa [ENNReal.ofReal_eq_coe_nnreal hnonneg, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hd

end PullbackInterpolationAndIsometry

end CategoryTheory

end
