/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.AbelianVariety.CubeTheorem

import PaperLib.AlgebraicGeometry.AbelianVariety.CurveDivisor
import PaperLib.AlgebraicGeometry.AbelianVariety.CurveEval
import PaperLib.AlgebraicGeometry.AbelianVariety.PicardSeesaw
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.LineBundle.Germ
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-!
# Curve Case of the Theorem of the Cube

This module proves `TauCeti.AlgebraicGeometry.AbelianVariety.curveCube_eq_one`, establishing
`CurveCubeStatement`: on a triple product `C ×_Ω Y ×_Ω Z` over an algebraically closed field `Ω`,
with `C` a smooth proper connected curve and `Y, Z` smooth proper geometrically integral varieties,
any line bundle trivial on `{c₀} × Y × Z`, `C × {y₀} × Z`, and `C × Y × {z₀}` is trivial.

## Proof outline

1. Choose a nonspecial divisor line bundle `(L_D, s_D)` on `C` with `H¹(C, L_D) = 0`,
   `h⁰(C, L_D) = 1`, and `s_D(c₀) ≠ 0` (`exists_divisor_h0_one_h1_zero_avoiding`), together with a
   finite morphism `ν : C ⟶ ℙ¹_Ω` (`exists_isFinite_to_projectiveLine_of_smooth_curve`).
2. Set `B := Y ×_Ω Z`, `T := M ⊗ p_C^* L_D` on `P ≅ C ×_Ω B`, and rigidify `T` along the
   section `σ : B ⟶ P` defined by `c₀`.
3. For every point `w ∈ Y × {z₀} ⊂ B`, the fiber `T_w` is isomorphic to `(L_D)_{κ(w)}`, so
   `H¹(P_w, T_w) = 0` and evaluation at `c₀` is bijective on `H⁰(P_w, T_w)`. By
   `exists_open_bijective_evalSection`, there is an open neighborhood `U_w ∋ w` in `B` over which
   evaluation is universally bijective.
4. By properness of `rZ : B ⟶ Z` (the tube lemma), the union `U_good := ⋃_y U_{(y, z₀)}`
   contains the entire generic fiber `Y' := Y_{K(Z)}` of `rZ`.
5. Applying `exists_globalSection_nonvanishing_along_section` over `Y'` produces a global section
   `t` of `T|_{C_{K(Z)} ×_{K(Z)} Y'}` nonvanishing everywhere along `{c₀'} × Y'`.
6. By properness of `πC' : C' ×_{K(Z)} Y' ⟶ C'`, `t` is nonvanishing on the generic fiber of
   `πC'`, so `L` is trivial on the generic fiber of `πC'` as well. Two applications of the
   generic-fiber seesaw (`lineBundleClass_eq_one_of_pullback_genericPoint_and_section`) yield first
   `L|_{P_{K(Z)}} = 1` and then `L = 1`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory TopologicalSpace AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

/-! ### Helper lemmas: residue-field factorization and geometric integrality -/

/-- If `x₀ : Spec k ⟶ X` is a `k`-rational section and `f : Spec L ⟶ X` sends the closed point
of `Spec L` to `x₀ (closedPoint k)`, then `f` factors through `x₀`. -/
private lemma factor_through_section_of_eq_closedPoint
    {k L : Type u} [Field k] [Field L] {X : Scheme.{u}} [Scheme.Over X (Spec (.of k))]
    (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ (X ↘ Spec (.of k)) = 𝟙 _)
    (f : Spec (.of L) ⟶ X)
    (hf : f (IsLocalRing.closedPoint L) = x₀ (IsLocalRing.closedPoint k)) :
    f = (f ≫ (X ↘ Spec (.of k))) ≫ x₀ := by
  let x : X := x₀ (IsLocalRing.closedPoint k)
  let αx : X.residueField x ⟶ CommRingCat.of k :=
    X.descResidueField (Scheme.stalkClosedPointTo x₀)
  have hαx : Spec.map αx ≫ X.fromSpecResidueField x = x₀ :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k X x₀
  let β : CommRingCat.of k ⟶ X.residueField x :=
    Spec.preimage (X.fromSpecResidueField x ≫ (X ↘ Spec (.of k)))
  have hβ : Spec.map β = X.fromSpecResidueField x ≫ (X ↘ Spec (.of k)) :=
    Spec.map_preimage _
  have hβα : β ≫ αx = 𝟙 (CommRingCat.of k) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id, hβ, ← Category.assoc, hαx, hx₀]
  have hαx_surj : Function.Surjective αx.hom := fun a ↦
    ⟨β.hom a, congrArg (fun g : CommRingCat.of k ⟶ CommRingCat.of k ↦ g.hom a) hβα⟩
  have hαx_bij : Function.Bijective αx.hom := ⟨αx.hom.injective, hαx_surj⟩
  have : IsIso αx := (ConcreteCategory.isIso_iff_bijective αx).mpr hαx_bij
  have hfrom : X.fromSpecResidueField x = Spec.map (inv αx) ≫ x₀ := by
    rw [← hαx, ← Category.assoc, ← Spec.map_comp, IsIso.hom_inv_id, Spec.map_id,
      Category.id_comp]
  let αf : X.residueField (f (IsLocalRing.closedPoint L)) ⟶ CommRingCat.of L :=
    X.descResidueField (Scheme.stalkClosedPointTo f)
  have hαf : Spec.map αf ≫ X.fromSpecResidueField (f (IsLocalRing.closedPoint L)) = f :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField L X f
  have hfrom_f : X.fromSpecResidueField (f (IsLocalRing.closedPoint L)) =
      Spec.map (eqToIso (congrArg X.residueField hf)).inv ≫ X.fromSpecResidueField x := by
    have haux : ∀ (y : X) (hy : y = x), X.fromSpecResidueField y =
        Spec.map (eqToIso (congrArg X.residueField hy)).inv ≫ X.fromSpecResidueField x := by
      rintro y rfl
      simp
    exact haux _ hf
  let ψ : Spec (.of L) ⟶ Spec (.of k) :=
    Spec.map αf ≫ Spec.map (eqToIso (congrArg X.residueField hf)).inv ≫ Spec.map (inv αx)
  have hf_eq : f = ψ ≫ x₀ := by
    calc f = Spec.map αf ≫ X.fromSpecResidueField (f (IsLocalRing.closedPoint L)) := hαf.symm
      _ = Spec.map αf ≫ Spec.map (eqToIso (congrArg X.residueField hf)).inv ≫
            X.fromSpecResidueField x := by rw [hfrom_f]
      _ = ψ ≫ x₀ := by rw [hfrom, Category.assoc, Category.assoc]
  have hψ : ψ = f ≫ (X ↘ Spec (.of k)) := by
    rw [hf_eq, Category.assoc, hx₀, Category.comp_id]
  rw [← hψ]
  exact hf_eq

/-- On a fiber product `P = X ×_k Y` over a field `k` with a `k`-point `x₀ : Spec k ⟶ X` and the
associated section `σ : Y ⟶ P`, any point `w : P` with `p₁ w = x₀ (closedPoint k)` lies in the
image of `σ`: specifically `w = σ (p₂ w)`. -/
private lemma eq_section_of_fst_eq_section_closedPoint
    {k : Type u} [Field k] {X Y P : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    {p₁ : P ⟶ X} {p₂ : P ⟶ Y}
    (H : IsPullback p₁ p₂ (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
    (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ (X ↘ Spec (.of k)) = 𝟙 _)
    (σ : Y ⟶ P) (hσ₁ : σ ≫ p₁ = (Y ↘ Spec (.of k)) ≫ x₀)
    (hσ₂ : σ ≫ p₂ = 𝟙 Y)
    (w : P) (hw : p₁ w = x₀ (IsLocalRing.closedPoint k)) :
    w = σ (p₂ w) := by
  let L : Type u := P.residueField w
  let f : Spec (.of L) ⟶ P := P.fromSpecResidueField w
  let ptL : Spec (.of L) := IsLocalRing.closedPoint L
  have hf_pt : f ptL = w :=
    Scheme.fromSpecResidueField_apply w _
  have hf₁_pt : (f ≫ p₁) ptL = x₀ (IsLocalRing.closedPoint k) := by
    rw [Scheme.Hom.comp_apply, hf_pt, hw]
  have hf₁ : f ≫ p₁ = ((f ≫ p₁) ≫ (X ↘ Spec (.of k))) ≫ x₀ :=
    factor_through_section_of_eq_closedPoint x₀ hx₀ (f ≫ p₁) hf₁_pt
  have hf_eq : f = (f ≫ p₂) ≫ σ := by
    apply H.hom_ext
    · rw [Category.assoc, hσ₁, Category.assoc, ← Category.assoc p₂, ← H.w,
        ← Category.assoc, ← Category.assoc]
      exact hf₁
    · rw [Category.assoc, hσ₂, Category.comp_id]
  have hpt := congrArg (fun φ : Spec (.of L) ⟶ P ↦ φ ptL) hf_eq
  rw [hf_pt, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hf_pt] at hpt
  exact hpt

/-- Every smooth morphism is geometrically reduced. -/
private lemma geometricallyReduced_of_smooth {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f] :
    GeometricallyReduced f := by
  refine ⟨fun K _ s Y p₁ p₂ H ↦ ?_⟩
  have : Smooth p₂ := MorphismProperty.of_isPullback H inferInstance
  have : IsRegular (Spec (.of K)) := isRegular_Spec (.of K)
  have : IsRegular Y := IsRegular.of_smooth p₂
  have : ∀ y : Y, _root_.IsReduced (Y.presheaf.stalk y) := fun y ↦ inferInstance
  exact isReduced_of_isReduced_stalk Y

/-- A smooth connected scheme over an algebraically closed field is geometrically integral. -/
private lemma geometricallyIntegral_of_smooth_connected_algClosed
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (C : Scheme.{u}) [Scheme.Over C (Spec (.of Ω))]
    [Smooth (C ↘ Spec (.of Ω))] [ConnectedSpace C] :
    GeometricallyIntegral (C ↘ Spec (.of Ω)) := by
  have : IsRegular (Spec (.of Ω)) := isRegular_Spec (.of Ω)
  have : IsRegular C := IsRegular.of_smooth (C ↘ Spec (.of Ω))
  have : IsIntegral C := isIntegral_of_connected_of_isRegularLocalRing_stalk C
  obtain ⟨c⟩ := ‹ConnectedSpace C›.toNonempty
  obtain ⟨U, hU, hcU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top c)
  have : Nonempty U := ⟨⟨c, hcU⟩⟩
  have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  let A : Type u := Γ(C, U)
  let j : Spec (.of A) ⟶ C := hU.fromSpec
  have : IsOpenImmersion j := inferInstance
  have : Nonempty (Spec (.of A)) := ⟨hU.isoSpec.hom ⟨c, hcU⟩⟩
  have : IsIntegral (Spec (.of A)) := isIntegral_of_isOpenImmersion j
  have : IrreducibleSpace (PrimeSpectrum A) := inferInstance
  have : GeometricallyIrreducible (j ≫ (C ↘ Spec (.of Ω))) :=
    geometricallyIrreducible_Spec_of_isSepClosed
  have hdom : IsDominant j := by
    rw [isDominant_iff, denseRange_iff_closure_range]
    rw [hU.range_fromSpec]
    exact (U.isOpen.dense ⟨c, hcU⟩).closure_eq
  have : GeometricallyIrreducible (C ↘ Spec (.of Ω)) :=
    GeometricallyIrreducible.of_comp_isDominant j (C ↘ Spec (.of Ω))
  have : GeometricallyReduced (C ↘ Spec (.of Ω)) :=
    geometricallyReduced_of_smooth (C ↘ Spec (.of Ω))
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _

/-- Composition of a flat universally-open geometrically-integral morphism with a locally-finite-
type geometrically-integral morphism is geometrically integral. -/
private lemma geometricallyIntegral_comp_of_flat_universallyOpen
    {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S)
    [GeometricallyIntegral f] [Flat f] [UniversallyOpen f]
    [GeometricallyIntegral g] [LocallyOfFiniteType g] :
    GeometricallyIntegral (f ≫ g) := by
  refine ⟨fun K _ s XK p₁ p₂ H ↦ ?_⟩
  let YK : Scheme.{u} := Limits.pullback g s
  let q₁ : YK ⟶ Y := Limits.pullback.fst g s
  let q₂ : YK ⟶ Spec (.of K) := Limits.pullback.snd g s
  have HY : IsPullback q₁ q₂ g s := IsPullback.of_hasPullback g s
  let fK : XK ⟶ YK := HY.lift (p₁ ≫ f) p₂ (by rw [Category.assoc, H.w])
  have hfK₁ : fK ≫ q₁ = p₁ ≫ f := HY.lift_fst _ _ _
  have hfK₂ : fK ≫ q₂ = p₂ := HY.lift_snd _ _ _
  have HXK : IsPullback p₁ fK f q₁ := by
    refine IsPullback.of_bot ?_ hfK₁.symm HY
    simpa only [hfK₂] using H
  have : GeometricallyIntegral fK := MorphismProperty.of_isPullback HXK inferInstance
  have : Flat fK := MorphismProperty.of_isPullback HXK inferInstance
  have : UniversallyOpen fK := MorphismProperty.of_isPullback HXK inferInstance
  have : IsIntegral YK := GeometricallyIntegral.geometrically_isIntegral s q₁ q₂ HY
  have : LocallyOfFiniteType q₂ := MorphismProperty.of_isPullback HY inferInstance
  have : IsLocallyNoetherian YK := LocallyOfFiniteType.isLocallyNoetherian q₂
  exact GeometricallyIntegral.isIntegral_of_isLocallyNoetherian fK

/-- Any nonzero linear functional on a 1-dimensional vector space over a field is bijective. -/
private lemma bijective_of_ne_zero_of_finrank_one
    {κ : Type u} [Field κ] {V : Type u} [AddCommGroup V] [Module κ V]
    [FiniteDimensional κ V] (hdim : Module.finrank κ V = 1)
    (φ : V →ₗ[κ] κ) (v : V) (hv : φ v ≠ 0) :
    Function.Bijective φ := by
  have hsurj : Function.Surjective φ := fun c ↦
    ⟨(c * (φ v)⁻¹) • v, by
      rw [_root_.map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv, mul_one]⟩
  have hcard : Module.finrank κ V = Module.finrank κ κ := by
    rw [hdim, Module.finrank_self]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hcard).mpr hsurj, hsurj⟩

/-! ### Main theorem: Curve Case of the Theorem of the Cube -/

/-- **Curve Theorem of the Cube.** On a triple product `C ×_Ω Y ×_Ω Z` over an algebraically
closed field `Ω`, with `C` a smooth proper connected curve and `Y, Z` smooth proper geometrically
integral varieties, any line bundle trivial on `{c₀} × Y × Z`, `C × {y₀} × Z`, and `C × Y × {z₀}`
is trivial. -/
theorem curveCube_eq_one : CurveCubeStatement.{u} := by
  intro Ω _ _ C Y Z CY P _ _ _ _ _ _ _ _ _ _ _ _ _ _ q₁ q₂ HCY _ _ pCY pZ HP _ _
    c₀ hc₀ y₀ hy₀ z₀ hz₀ L hC hY hZ
  have : Smooth (C ↘ Spec (.of Ω)) := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of Ω))
  have : GeometricallyIntegral (C ↘ Spec (.of Ω)) :=
    geometricallyIntegral_of_smooth_connected_algClosed C
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace (C ↘ Spec (.of Ω))
  have : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated (C ↘ Spec (.of Ω))
  -- Step 1: Represent `L` by an invertible sheaf `M`, obtain `(L_D, s_D)` avoiding `c₀`, and
  -- obtain a finite morphism `ν : C ⟶ ℙ¹_Ω`.
  obtain ⟨M, hM⟩ := LineBundleClass.mk_surjective L
  obtain ⟨L_D, s_D, hLD_H1, hLD_h0, hLD_nv⟩ :=
    exists_divisor_h0_one_h1_zero_avoiding C c₀ hc₀
  have : FiniteDimensional Ω (Cohomology L_D.obj 0) :=
    Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional Ω (Cohomology L_D.obj 1) := inferInstance
  obtain ⟨ν, hν_fin, hν_over⟩ := exists_isFinite_to_projectiveLine_of_smooth_curve (k := Ω) C
  -- Step 2: Reassociate `P ≅ C ×_Ω B` with `B := Y ×_Ω Z`, and define `T := M ⊗ pC^* L_D`.
  let B : Scheme.{u} := Limits.pullback (Y ↘ Spec (.of Ω)) (Z ↘ Spec (.of Ω))
  let rY : B ⟶ Y := Limits.pullback.fst _ _
  let rZ : B ⟶ Z := Limits.pullback.snd _ _
  have HB : IsPullback rY rZ (Y ↘ Spec (.of Ω)) (Z ↘ Spec (.of Ω)) :=
    IsPullback.of_hasPullback _ _
  let : Scheme.Over B (Spec (.of Ω)) := ⟨rZ ≫ (Z ↘ Spec (.of Ω))⟩
  have hB_rY : rY ≫ (Y ↘ Spec (.of Ω)) = B ↘ Spec (.of Ω) := HB.w
  have hB_rZ : rZ ≫ (Z ↘ Spec (.of Ω)) = B ↘ Spec (.of Ω) := rfl
  have : IsProper rZ := MorphismProperty.of_isPullback HB inferInstance
  have : IsLocallyNoetherian (Spec (.of Ω)) := inferInstance
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (Z ↘ Spec (.of Ω))
  have : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian rZ
  let pC : P ⟶ C := pCY ≫ q₁
  let pY : P ⟶ Y := pCY ≫ q₂
  have hpY_w : pY ≫ (Y ↘ Spec (.of Ω)) = pZ ≫ (Z ↘ Spec (.of Ω)) := by
    dsimp only [pY]
    rw [Category.assoc, (Scheme.Hom.isOver_iff (Spec (.of Ω))).mp ‹q₂.IsOver _›, HP.w]
  let pB : P ⟶ B := HB.lift pY pZ hpY_w
  have hpB_rY : pB ≫ rY = pY := HB.lift_fst _ _ _
  have hpB_rZ : pB ≫ rZ = pZ := HB.lift_snd _ _ _
  have hpC_over : pC ≫ (C ↘ Spec (.of Ω)) = P ↘ Spec (.of Ω) := by
    dsimp only [pC]
    rw [Category.assoc, (Scheme.Hom.isOver_iff (Spec (.of Ω))).mp ‹q₁.IsOver _›,
      (Scheme.Hom.isOver_iff (Spec (.of Ω))).mp ‹pCY.IsOver _›]
  have hpB_over : pB ≫ (B ↘ Spec (.of Ω)) = P ↘ Spec (.of Ω) := by
    change pB ≫ rZ ≫ (Z ↘ Spec (.of Ω)) = P ↘ Spec (.of Ω)
    rw [← Category.assoc, hpB_rZ, (Scheme.Hom.isOver_iff (Spec (.of Ω))).mp ‹pZ.IsOver _›]
  have : Scheme.Hom.IsOver pC (Spec (.of Ω)) := ⟨hpC_over⟩
  have : Scheme.Hom.IsOver pB (Spec (.of Ω)) := ⟨hpB_over⟩
  have HCB : IsPullback pC pB (C ↘ Spec (.of Ω)) (B ↘ Spec (.of Ω)) := by
    refine ⟨⟨hpC_over.trans hpB_over.symm⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ HP.lift
        (HCY.lift s.fst (s.snd ≫ rY) (by rw [Category.assoc, hB_rY, s.condition]))
        (s.snd ≫ rZ)
        (by
          have h1 : HCY.lift s.fst (s.snd ≫ rY) (by rw [Category.assoc, hB_rY, s.condition]) ≫
              (CY ↘ Spec (.of Ω)) = s.snd ≫ (B ↘ Spec (.of Ω)) := by
            rw [← (Scheme.Hom.isOver_iff (Spec (.of Ω))).mp ‹q₁.IsOver _›,
              ← Category.assoc, HCY.lift_fst, s.condition]
          rw [h1, Category.assoc, hB_rZ]))
      (fun s ↦ by
        dsimp only [pC]
        rw [← Category.assoc, HP.lift_fst, HCY.lift_fst])
      (fun s ↦ by
        apply HB.hom_ext
        · rw [Category.assoc, hpB_rY]
          dsimp only [pY]
          rw [← Category.assoc, HP.lift_fst, HCY.lift_snd]
        · rw [Category.assoc, hpB_rZ, HP.lift_snd])
      (fun s m hm₁ hm₂ ↦ by
        apply HP.hom_ext
        · apply HCY.hom_ext
          · simpa only [Category.assoc, HP.lift_fst, HCY.lift_fst] using hm₁
          · rw [HP.lift_fst, HCY.lift_snd]
            calc m ≫ pCY ≫ q₂ = m ≫ pB ≫ rY := by rw [hpB_rY]
              _ = (m ≫ pB) ≫ rY := by rw [Category.assoc]
              _ = s.snd ≫ rY := by rw [hm₂]
        · rw [HP.lift_snd, ← hpB_rZ, ← Category.assoc, hm₂])⟩⟩
  -- Define `T := M ⊗ pC^* L_D` and trivialize `σ^* T` along the `c₀`-section `σ : B ⟶ P`.
  let T : InvertibleSheaf P :=
    InvertibleSheaf.tensorProduct M ((InvertibleSheaf.pullback pC).obj L_D)
  let σ : B ⟶ P := HCB.lift ((B ↘ Spec (.of Ω)) ≫ c₀) (𝟙 B)
    (by rw [Category.assoc, hc₀, Category.comp_id, Category.id_comp])
  have hσ_C : σ ≫ pC = (B ↘ Spec (.of Ω)) ≫ c₀ := HCB.lift_fst _ _ _
  have hσ_B : σ ≫ pB = 𝟙 B := HCB.lift_snd _ _ _
  have hσ_T_one : LineBundleClass.pullback σ (LineBundleClass.mk T) = 1 := by
    have hM_σ : LineBundleClass.pullback σ (LineBundleClass.mk M) = 1 := by
      rw [hM]
      exact hC σ (B ↘ Spec (.of Ω)) hσ_C
    have hLD_σ : LineBundleClass.pullback σ
        (LineBundleClass.pullback pC (LineBundleClass.mk L_D)) = 1 := by
      rw [LineBundleClass.pullback_comp, hσ_C, ← LineBundleClass.pullback_comp,
        lineBundleClass_eq_one_of_subsingleton (LineBundleClass.pullback c₀ _),
        LineBundleClass.pullback_one]
    dsimp only [T]
    rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.pullback_mk,
      LineBundleClass.pullback_mul, hM_σ, hLD_σ, mul_one]
  obtain ⟨τ⟩ := LineBundleClass.mk_eq_one_iff.mp
    ((LineBundleClass.pullback_mk σ T).symm.trans hσ_T_one)
  -- Step 3: For every `y : Y`, let `w = ιZ y ∈ Y × {z₀} ⊂ B` and obtain a good open `U_w ∋ w`.
  let ιZ : Y ⟶ B := HB.lift (𝟙 Y) ((Y ↘ Spec (.of Ω)) ≫ z₀)
    (by rw [Category.id_comp, Category.assoc, hz₀, Category.comp_id])
  have hιZ_rY : ιZ ≫ rY = 𝟙 Y := HB.lift_fst _ _ _
  have hιZ_rZ : ιZ ≫ rZ = (Y ↘ Spec (.of Ω)) ≫ z₀ := HB.lift_snd _ _ _
  have hgood_ιZ : ∀ y : Y, ∃ U : B.Opens, ιZ y ∈ U ∧
      ∀ {R' : Type u} [CommRing R'] {X : Scheme.{u}} [Scheme.Over X (Spec (.of R'))]
        (f : Spec (.of R') ⟶ B) (_ : Set.range f ⊆ (U : Set B))
        (g : X ⟶ P) (_ : IsPullback g (X ↘ Spec (.of R')) pB f)
        (σ_X : Spec (.of R') ⟶ X) (hσX : σ_X ≫ g = f ≫ σ)
        (_ : σ_X ≫ (X ↘ Spec (.of R')) = 𝟙 _),
        Function.Bijective (evalSection τ f g σ_X hσX) := fun y ↦ by
    let w : B := ιZ y
    let κ : Type u := B.residueField w
    let fw : Spec (.of κ) ⟶ B := B.fromSpecResidueField w
    let Pb : Scheme.{u} := Limits.pullback pB fw
    let gb : Pb ⟶ P := Limits.pullback.fst _ _
    let πb : Pb ⟶ Spec (.of κ) := Limits.pullback.snd _ _
    have Hpb0 : IsPullback gb πb pB fw := IsPullback.of_hasPullback _ _
    let σb : Spec (.of κ) ⟶ Pb :=
      Hpb0.lift (fw ≫ σ) (𝟙 _)
        (by rw [Category.assoc, hσ_B, Category.comp_id, Category.id_comp])
    have hσb_g : σb ≫ gb = fw ≫ σ := Hpb0.lift_fst _ _ _
    have hσb_π : σb ≫ πb = 𝟙 _ := Hpb0.lift_snd _ _ _
    -- Endow `κ` with an `Ω`-algebra structure and `Pb` with a `Spec (.of κ)`-scheme structure.
    let : Scheme.Over Pb (Spec (.of κ)) := ⟨πb⟩
    let ακ : Ω →+* κ := (Spec.preimage (fw ≫ (B ↘ Spec (.of Ω)))).hom
    let : Algebra Ω κ := ακ.toAlgebra
    have hSpec_ακ :
        Spec.map (CommRingCat.ofHom (algebraMap Ω κ)) = fw ≫ (B ↘ Spec (.of Ω)) :=
      Spec.map_preimage _
    have HCb : IsPullback (gb ≫ pC) (Pb ↘ Spec (.of κ)) (C ↘ Spec (.of Ω))
        (Spec.map (CommRingCat.ofHom (algebraMap Ω κ))) := by
      rw [hSpec_ακ]
      exact Hpb0.paste_horiz HCB
    -- Show `gb ≫ pZ` factors through `z₀`, so `gb^* M` is trivial and
    -- `gb^* T ≅ (gb ≫ pC)^* L_D`.
    let ptκ : Spec (.of κ) := IsLocalRing.closedPoint κ
    let ptΩ : Spec (.of Ω) := IsLocalRing.closedPoint Ω
    have hfw_rZ : (fw ≫ rZ) ptκ = z₀ ptΩ := by
      rw [Scheme.Hom.comp_apply]
      have h1 : fw ptκ = w := Scheme.fromSpecResidueField_apply w _
      rw [h1]
      dsimp only [w]
      rw [← Scheme.Hom.comp_apply, hιZ_rZ, Scheme.Hom.comp_apply,
        Subsingleton.elim ((Y ↘ Spec (.of Ω)) y) ptΩ]
    have hfw_z₀ : fw ≫ rZ = ((fw ≫ rZ) ≫ (Z ↘ Spec (.of Ω))) ≫ z₀ :=
      factor_through_section_of_eq_closedPoint z₀ hz₀ (fw ≫ rZ) hfw_rZ
    have hgb_pZ :
        gb ≫ pZ = ((Pb ↘ Spec (.of κ)) ≫ (fw ≫ rZ) ≫ (Z ↘ Spec (.of Ω))) ≫ z₀ := by
      calc gb ≫ pZ = gb ≫ pB ≫ rZ := by rw [hpB_rZ]
        _ = (gb ≫ pB) ≫ rZ := by rw [Category.assoc]
        _ = ((Pb ↘ Spec (.of κ)) ≫ fw) ≫ rZ := by
            change (gb ≫ pB) ≫ rZ = (πb ≫ fw) ≫ rZ
            rw [Hpb0.w]
        _ = (Pb ↘ Spec (.of κ)) ≫ (fw ≫ rZ) := by rw [Category.assoc]
        _ = (Pb ↘ Spec (.of κ)) ≫ (((fw ≫ rZ) ≫ (Z ↘ Spec (.of Ω))) ≫ z₀) :=
            congrArg ((Pb ↘ Spec (.of κ)) ≫ ·) hfw_z₀
        _ = ((Pb ↘ Spec (.of κ)) ≫ (fw ≫ rZ) ≫ (Z ↘ Spec (.of Ω))) ≫ z₀ := by
            rw [← Category.assoc]
    have hgb_M : LineBundleClass.pullback gb (LineBundleClass.mk M) = 1 := by
      rw [hM]
      exact hZ gb _ hgb_pZ
    have hgb_T_eq : LineBundleClass.mk ((InvertibleSheaf.pullback gb).obj T) =
        LineBundleClass.mk ((InvertibleSheaf.pullback (gb ≫ pC)).obj L_D) := by
      rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk]
      dsimp only [T]
      rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.pullback_mk,
        LineBundleClass.pullback_mul, hgb_M, one_mul, LineBundleClass.pullback_comp]
    obtain ⟨eT⟩ := LineBundleClass.mk_eq_mk_iff.mp hgb_T_eq
    let eT' : (Scheme.Modules.pullback gb).obj T.obj ≅
        (Scheme.Modules.pullback (gb ≫ pC)).obj L_D.obj := eT
    -- Flat base change of `H⁰` and `H¹` for `L_D` from `Spec Ω` to `Spec κ`.
    have : L_D.obj.IsQuasicoherent := L_D.isQuasicoherent_obj
    have : FiniteDimensional κ
        (Cohomology ((Scheme.Modules.pullback (gb ≫ pC)).obj L_D.obj) 0) :=
      finiteDimensional_cohomology_pullback_of_isPullback HCb L_D.obj 0
    have hPb_h0 : Module.finrank κ
        (Cohomology ((Scheme.Modules.pullback (gb ≫ pC)).obj L_D.obj) 0) = 1 :=
      (finrank_cohomology_pullback_eq_of_isPullback HCb L_D.obj 0).trans hLD_h0
    have : FiniteDimensional κ
        (Cohomology ((Scheme.Modules.pullback (gb ≫ pC)).obj L_D.obj) 1) :=
      finiteDimensional_cohomology_pullback_of_isPullback HCb L_D.obj 1
    have hPb_h1 : Module.finrank κ
        (Cohomology ((Scheme.Modules.pullback (gb ≫ pC)).obj L_D.obj) 1) = 0 :=
      (finrank_cohomology_pullback_eq_of_isPullback HCb L_D.obj 1).trans
        Module.finrank_zero_of_subsingleton
    -- Transport cohomology invariants along `eT' : gb^* T ≅ (gb ≫ pC)^* L_D`.
    have : FiniteDimensional κ (Cohomology ((Scheme.Modules.pullback gb).obj T.obj) 0) :=
      Module.Finite.equiv (Scheme.Modules.cohomologyBaseLinearEquivOfIso κ eT' 0).symm
    have hT_h0 : Module.finrank κ (Cohomology ((Scheme.Modules.pullback gb).obj T.obj) 0) = 1 :=
      (Scheme.Modules.cohomologyBaseLinearEquivOfIso κ eT' 0).finrank_eq.trans hPb_h0
    have hT_H1 : Subsingleton (Cohomology ((Scheme.Modules.pullback gb).obj T.obj) 1) :=
      have : Subsingleton
          (Cohomology ((Scheme.Modules.pullback (gb ≫ pC)).obj L_D.obj) 1) :=
        Module.finrank_zero_iff.mp hPb_h1
      (Scheme.Modules.cohomologyBaseLinearEquivOfIso κ eT' 1).toEquiv.subsingleton
    -- Pull `s_D` back to `(gb ≫ pC)^* L_D`, transport to `gb^* T`, and verify nonzero evaluation.
    let s_w : Γ((Scheme.Modules.pullback gb).obj T.obj, ⊤) :=
      eT'.inv.app ⊤ ((gb ≫ pC).pullbackSectionsLE L_D.obj ⊤ ⊤ (top_le_preimage_top _) s_D)
    have hsw_nv : σb ptκ ∈
        ((Scheme.Modules.pullback gb).obj T.obj).nonvanishingLocus s_w := by
      have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Pb
          ((Scheme.Modules.pullback gb).obj T.obj) :=
        ((InvertibleSheaf.pullback gb).obj T).property
      have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Pb
          ((Scheme.Modules.pullback (gb ≫ pC)).obj L_D.obj) :=
        ((InvertibleSheaf.pullback (gb ≫ pC)).obj L_D).property
      change σb ptκ ∈
        ((Scheme.Modules.pullback gb).obj T.obj).nonvanishingLocus (eT'.symm.hom.app ⊤ _)
      rw [Scheme.Modules.nonvanishingLocus_hom_app eT'.symm,
        Scheme.Modules.nonvanishingLocus_pullbackSectionsLE, Opens.mem_inf]
      refine ⟨_root_.trivial, ?_⟩
      change (gb ≫ pC) (σb ptκ) ∈ L_D.obj.nonvanishingLocus s_D
      have hpt : (gb ≫ pC) (σb ptκ) = c₀ ptΩ := by
        rw [← Scheme.Hom.comp_apply, ← Category.assoc, hσb_g, Category.assoc, hσ_C,
          ← Category.assoc, Scheme.Hom.comp_apply,
          Subsingleton.elim ((fw ≫ (B ↘ Spec (.of Ω))) ptκ) ptΩ]
      rw [hpt]
      exact hLD_nv
    have hev_ne : evalSection τ fw gb σb hσb_g s_w ≠ 0 := by
      have hnotMem := (evalSection_notMem_iff_mem_nonvanishingLocus τ fw gb σb hσb_g s_w
        (IsLocalRing.closedPoint κ)).mpr hsw_nv
      intro h0
      rw [h0] at hnotMem
      exact hnotMem (IsLocalRing.closedPoint κ).asIdeal.zero_mem
    have hbij_w : Function.Bijective (evalSection τ fw gb σb hσb_g) := by
      have hσb_π' : σb ≫ (Pb ↘ Spec (.of κ)) = 𝟙 _ := hσb_π
      rw [bijective_evalSection_iff_bijective_evalCohomology τ fw gb σb hσb_g hσb_π']
      let x0 := (Scheme.Modules.cohomologyZeroBaseLinearEquiv κ Pb
        ((Scheme.Modules.pullback gb).obj T.obj)).symm s_w
      have hx0 : evalCohomology τ fw gb σb hσb_g hσb_π' x0 ≠ 0 := by
        rw [evalCohomology_apply τ fw gb σb hσb_g hσb_π' x0, LinearEquiv.apply_symm_apply]
        exact hev_ne
      exact bijective_of_ne_zero_of_finrank_one hT_h0 _ x0 hx0
    exact exists_open_bijective_evalSection ν HCB σ hσ_B T τ w Hpb0 σb hσb_g hσb_π
      hT_H1 hbij_w
  choose U_w hUw_mem hUw_good using hgood_ιZ
  -- Step 4 (Tube lemma): `U_good := ⨆ y, U_w y` contains the generic fiber of `rZ : B ⟶ Z`.
  let U_good : B.Opens := ⨆ y : Y, U_w y
  have hclosed_img : IsClosed (rZ '' (U_good : Set B)ᶜ) :=
    rZ.isClosedMap _ U_good.isOpen.isClosed_compl
  have hz₀_notMem : z₀ (IsLocalRing.closedPoint Ω) ∉ rZ '' (U_good : Set B)ᶜ := by
    rintro ⟨b, hb_compl, hbz⟩
    have hb_eq : b = ιZ (rY b) :=
      eq_section_of_fst_eq_section_closedPoint HB.flip z₀ hz₀ ιZ hιZ_rZ hιZ_rY b hbz
    apply hb_compl
    rw [hb_eq]
    exact Opens.mem_iSup.mpr ⟨rY b, hUw_mem (rY b)⟩
  let V_Z : Z.Opens := ⟨(rZ '' (U_good : Set B)ᶜ)ᶜ, hclosed_img.isOpen_compl⟩
  have : IsIntegral Z := GeometricallyIntegral.isIntegral_of_subsingleton (Z ↘ Spec (.of Ω))
  have hVZ_nonempty : (V_Z : Set Z).Nonempty :=
    ⟨z₀ (IsLocalRing.closedPoint Ω), hz₀_notMem⟩
  have hηZ_mem : genericPoint Z ∈ V_Z := @Scheme.genericPoint_mem Z _ V_Z hVZ_nonempty.to_subtype
  -- Step 5: Base-change `B ⟶ Z` and `P ⟶ B` to the generic fiber `Spec K(Z) ⟶ Z`.
  let ηZ : Z := genericPoint Z
  let K_Z : Type u := Z.residueField ηZ
  let sηZ : Spec (.of K_Z) ⟶ Z := Z.fromSpecResidueField ηZ
  let Y' : Scheme.{u} := Limits.pullback rZ sηZ
  let fY : Y' ⟶ B := Limits.pullback.fst _ _
  let qZ : Y' ⟶ Spec (.of K_Z) := Limits.pullback.snd _ _
  have HY' : IsPullback fY qZ rZ sηZ := IsPullback.of_hasPullback _ _
  let : Scheme.Over Y' (Spec (.of K_Z)) := ⟨qZ⟩
  have HY'_Ω : IsPullback (fY ≫ rY) (Y' ↘ Spec (.of K_Z)) (Y ↘ Spec (.of Ω))
      (sηZ ≫ (Z ↘ Spec (.of Ω))) := HY'.paste_horiz HB
  have : IsProper (Y' ↘ Spec (.of K_Z)) := MorphismProperty.of_isPullback HY'_Ω inferInstance
  have : Smooth (Y' ↘ Spec (.of K_Z)) := MorphismProperty.of_isPullback HY'_Ω inferInstance
  have : GeometricallyIntegral (Y' ↘ Spec (.of K_Z)) :=
    MorphismProperty.of_isPullback HY'_Ω inferInstance
  have : IsSeparated (Limits.terminal.from Y') := by
    rw [← Limits.terminal.comp_from (Y' ↘ Spec (.of K_Z))]
    infer_instance
  let PY : Scheme.{u} := Limits.pullback pB fY
  let gY : PY ⟶ P := Limits.pullback.fst _ _
  let qY : PY ⟶ Y' := Limits.pullback.snd _ _
  have HPY : IsPullback gY qY pB fY := IsPullback.of_hasPullback _ _
  let σY : Y' ⟶ PY := HPY.lift (fY ≫ σ) (𝟙 Y')
    (by rw [Category.assoc, hσ_B, Category.comp_id, Category.id_comp])
  have hσY_g : σY ≫ gY = fY ≫ σ := HPY.lift_fst _ _ _
  have hσY_q : σY ≫ qY = 𝟙 Y' := HPY.lift_snd _ _ _
  -- Every `y' : Y'` maps into `U_good`, so `exists_globalSection_nonvanishing_along_section`
  -- produces a global section `t` of `gY^* T` nonvanishing along `σY`.
  have hgood_Y' : ∀ y' : Y', ∃ W : B.Opens, fY y' ∈ W ∧
      ∀ {R' : Type u} [CommRing R'] {X : Scheme.{u}} [Scheme.Over X (Spec (.of R'))]
        (f : Spec (.of R') ⟶ B) (_ : Set.range f ⊆ (W : Set B))
        (g : X ⟶ P) (_ : IsPullback g (X ↘ Spec (.of R')) pB f)
        (σ_X : Spec (.of R') ⟶ X) (hσX : σ_X ≫ g = f ≫ σ)
        (_ : σ_X ≫ (X ↘ Spec (.of R')) = 𝟙 _),
        Function.Bijective (evalSection τ f g σ_X hσX) := fun y' ↦ by
    have hfY_mem : fY y' ∈ U_good := by
      by_contra hnot
      have hrz : rZ (fY y') = ηZ := by
        rw [← Scheme.Hom.comp_apply, HY'.w, Scheme.Hom.comp_apply,
          Scheme.fromSpecResidueField_apply]
      exact hηZ_mem ⟨fY y', hnot, hrz⟩
    obtain ⟨y, hy⟩ := Opens.mem_iSup.mp hfY_mem
    exact ⟨U_w y, hy, hUw_good y⟩
  obtain ⟨t, ht_nv⟩ := exists_globalSection_nonvanishing_along_section σ hσ_B T τ HPY
    σY hσY_g hσY_q hgood_Y'
  -- Step 6: Identify `PY ≅ C' ×_{K_Z} Y'` where `C' := C ×_Ω Spec K_Z`.
  let C' : Scheme.{u} := Limits.pullback (C ↘ Spec (.of Ω)) (sηZ ≫ (Z ↘ Spec (.of Ω)))
  let pC'_C : C' ⟶ C := Limits.pullback.fst _ _
  have HC' : IsPullback pC'_C (Limits.pullback.snd _ _) (C ↘ Spec (.of Ω))
      (sηZ ≫ (Z ↘ Spec (.of Ω))) := IsPullback.of_hasPullback _ _
  let : Scheme.Over C' (Spec (.of K_Z)) := ⟨Limits.pullback.snd _ _⟩
  have hPY_C_w : (gY ≫ pC) ≫ (C ↘ Spec (.of Ω)) =
      (qY ≫ (Y' ↘ Spec (.of K_Z))) ≫ (sηZ ≫ (Z ↘ Spec (.of Ω))) := by
    calc (gY ≫ pC) ≫ (C ↘ Spec (.of Ω))
        = gY ≫ pB ≫ (B ↘ Spec (.of Ω)) := by rw [Category.assoc, HCB.w]
      _ = (qY ≫ fY) ≫ (rZ ≫ (Z ↘ Spec (.of Ω))) := by rw [← Category.assoc, HPY.w]; rfl
      _ = qY ≫ (fY ≫ rZ) ≫ (Z ↘ Spec (.of Ω)) := by rw [Category.assoc, Category.assoc]
      _ = qY ≫ ((Y' ↘ Spec (.of K_Z)) ≫ sηZ) ≫ (Z ↘ Spec (.of Ω)) := by
          change qY ≫ (fY ≫ rZ) ≫ _ = qY ≫ (qZ ≫ sηZ) ≫ _
          rw [HY'.w]
      _ = (qY ≫ (Y' ↘ Spec (.of K_Z))) ≫ (sηZ ≫ (Z ↘ Spec (.of Ω))) := by
          simp only [Category.assoc]
  let πC' : PY ⟶ C' := HC'.lift (gY ≫ pC) (qY ≫ (Y' ↘ Spec (.of K_Z))) hPY_C_w
  have hπC'_C : πC' ≫ pC'_C = gY ≫ pC := HC'.lift_fst _ _ _
  have hπC'_K : πC' ≫ (C' ↘ Spec (.of K_Z)) = qY ≫ (Y' ↘ Spec (.of K_Z)) :=
    HC'.lift_snd _ _ _
  have HPY_CY : IsPullback qY πC' (Y' ↘ Spec (.of K_Z)) (C' ↘ Spec (.of K_Z)) := by
    have H_outer : IsPullback (gY ≫ pC) qY (C ↘ Spec (.of Ω))
        ((Y' ↘ Spec (.of K_Z)) ≫ (sηZ ≫ (Z ↘ Spec (.of Ω)))) := by
      have H_mid := HPY.paste_horiz HCB
      have hbot : fY ≫ (B ↘ Spec (.of Ω)) =
          (Y' ↘ Spec (.of K_Z)) ≫ (sηZ ≫ (Z ↘ Spec (.of Ω))) := by
        change fY ≫ rZ ≫ (Z ↘ Spec (.of Ω)) = qZ ≫ (sηZ ≫ (Z ↘ Spec (.of Ω)))
        rw [← Category.assoc, HY'.w, Category.assoc]
      simpa only [hbot] using H_mid
    have H_right : IsPullback πC' qY (C' ↘ Spec (.of K_Z)) (Y' ↘ Spec (.of K_Z)) := by
      refine IsPullback.of_right ?_ hπC'_K HC'
      simpa only [hπC'_C] using H_outer
    exact H_right.flip
  -- Establish regularity, Noetherianity, integrality, and properness for `C'`, `Y'`, `PY`.
  have : IsRegular (Spec (.of K_Z)) := isRegular_Spec (.of K_Z)
  have : IsProper (C' ↘ Spec (.of K_Z)) := MorphismProperty.of_isPullback HC' inferInstance
  have : Smooth (C' ↘ Spec (.of K_Z)) := MorphismProperty.of_isPullback HC' inferInstance
  have : GeometricallyIntegral (C' ↘ Spec (.of K_Z)) :=
    MorphismProperty.of_isPullback HC' inferInstance
  have : IsIntegral C' := GeometricallyIntegral.isIntegral_of_subsingleton (C' ↘ Spec (.of K_Z))
  have : AlgebraicGeometry.IsNoetherian C' := isNoetherian_of_finiteType (C' ↘ Spec (.of K_Z))
  have : IsRegular C' := IsRegular.of_smooth (C' ↘ Spec (.of K_Z))
  have : IsProper πC' := MorphismProperty.of_isPullback HPY_CY inferInstance
  have : Smooth πC' := MorphismProperty.of_isPullback HPY_CY inferInstance
  have : Flat πC' := MorphismProperty.of_isPullback HPY_CY inferInstance
  have : UniversallyOpen πC' := MorphismProperty.of_isPullback HPY_CY inferInstance
  have : GeometricallyIntegral πC' := MorphismProperty.of_isPullback HPY_CY inferInstance
  have : IsIntegral PY := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian πC'
  have : AlgebraicGeometry.IsNoetherian PY := isNoetherian_of_finiteType πC'
  have : IsRegular PY := IsRegular.of_smooth πC'
  -- Step 7: Show `t` does not vanish on the generic fiber of `πC' : PY ⟶ C'`.
  let c₀' : Spec (.of K_Z) ⟶ C' :=
    HC'.lift ((sηZ ≫ (Z ↘ Spec (.of Ω))) ≫ c₀) (𝟙 _)
      (by rw [Category.assoc, hc₀, Category.comp_id, Category.id_comp])
  have hc₀'_C : c₀' ≫ pC'_C = (sηZ ≫ (Z ↘ Spec (.of Ω))) ≫ c₀ := HC'.lift_fst _ _ _
  have hc₀'_K : c₀' ≫ (C' ↘ Spec (.of K_Z)) = 𝟙 _ := HC'.lift_snd _ _ _
  have hσY_πC' : σY ≫ πC' = (Y' ↘ Spec (.of K_Z)) ≫ c₀' := by
    apply HC'.hom_ext
    · rw [Category.assoc, hπC'_C, ← Category.assoc, hσY_g, Category.assoc, hσ_C,
        Category.assoc, hc₀'_C]
      change fY ≫ (rZ ≫ (Z ↘ Spec (.of Ω))) ≫ c₀ = qZ ≫ (sηZ ≫ (Z ↘ Spec (.of Ω))) ≫ c₀
      rw [← Category.assoc fY, ← Category.assoc fY, HY'.w]
      simp only [Category.assoc]
    · change (σY ≫ πC') ≫ (C' ↘ Spec (.of K_Z)) =
        ((Y' ↘ Spec (.of K_Z)) ≫ c₀') ≫ (C' ↘ Spec (.of K_Z))
      rw [Category.assoc, hπC'_K, ← Category.assoc, hσY_q, Category.id_comp,
        Category.assoc, hc₀'_K, Category.comp_id]
  have hclosed_nv :
      IsClosed (πC' '' (((Scheme.Modules.pullback gY).obj T.obj).nonvanishingLocus t :
        Set PY)ᶜ) :=
    πC'.isClosedMap _
      (((Scheme.Modules.pullback gY).obj T.obj).nonvanishingLocus t).isOpen.isClosed_compl
  have hc₀'_notMem : c₀' (IsLocalRing.closedPoint K_Z) ∉
      πC' '' (((Scheme.Modules.pullback gY).obj T.obj).nonvanishingLocus t : Set PY)ᶜ := by
    rintro ⟨x, hx_compl, hxc⟩
    have hx_eq : x = σY (qY x) :=
      eq_section_of_fst_eq_section_closedPoint HPY_CY.flip c₀' hc₀'_K σY hσY_πC' hσY_q x hxc
    exact hx_compl (hx_eq ▸ ht_nv (qY x))
  let W_C' : C'.Opens :=
    ⟨(πC' '' (((Scheme.Modules.pullback gY).obj T.obj).nonvanishingLocus t : Set PY)ᶜ)ᶜ,
      hclosed_nv.isOpen_compl⟩
  have hηC'_mem : genericPoint C' ∈ W_C' :=
    @Scheme.genericPoint_mem C' _ W_C' ⟨c₀' (IsLocalRing.closedPoint K_Z), hc₀'_notMem⟩
  -- Pull `t` back to the generic fiber `PYη` of `πC'` and deduce `gη^* (gY^* L) = 1`.
  let PYη : Scheme.{u} := Limits.pullback πC' (C'.fromSpecResidueField (genericPoint C'))
  let gη : PYη ⟶ PY := Limits.pullback.fst _ _
  let qη : PYη ⟶ Spec (C'.residueField (genericPoint C')) := Limits.pullback.snd _ _
  have Hη : IsPullback gη qη πC' (C'.fromSpecResidueField (genericPoint C')) :=
    IsPullback.of_hasPullback _ _
  have hgη_T_one : LineBundleClass.pullback gη
      (LineBundleClass.pullback gY (LineBundleClass.mk T)) = 1 := by
    let TY : PY.Modules := (Scheme.Modules.pullback gY).obj T.obj
    let tη : Γ((Scheme.Modules.pullback gη).obj TY, ⊤) :=
      gη.pullbackSectionsLE TY ⊤ ⊤ (top_le_preimage_top gη) t
    have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible PY TY :=
      ((InvertibleSheaf.pullback gY).obj T).property
    have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible PYη
        ((Scheme.Modules.pullback gη).obj TY) :=
      ((InvertibleSheaf.pullback gη).obj ((InvertibleSheaf.pullback gY).obj T)).property
    have hloc_top : ((Scheme.Modules.pullback gη).obj TY).nonvanishingLocus tη = ⊤ := by
      rw [Scheme.Modules.nonvanishingLocus_pullbackSectionsLE, top_inf_eq]
      ext x
      refine ⟨fun _ ↦ _root_.trivial, fun _ ↦ ?_⟩
      change gη x ∈ TY.nonvanishingLocus t
      by_contra hnot
      have hπx : πC' (gη x) = genericPoint C' := by
        rw [← Scheme.Hom.comp_apply, Hη.w, Scheme.Hom.comp_apply,
          Scheme.fromSpecResidueField_apply]
      exact hηC'_mem ⟨gη x, hnot, hπx⟩
    rw [LineBundleClass.pullback_mk, LineBundleClass.pullback_mk]
    exact lineBundleClass_mk_eq_one_of_nonvanishingLocus_eq_top
      ((InvertibleSheaf.pullback gη).obj ((InvertibleSheaf.pullback gY).obj T)) hloc_top
  have hgη_L_one : LineBundleClass.pullback gη (LineBundleClass.pullback gY L) = 1 := by
    have hT_split :
        LineBundleClass.mk T = L * LineBundleClass.pullback pC (LineBundleClass.mk L_D) := by
      dsimp only [T]
      rw [LineBundleClass.mk_tensorProduct, hM, LineBundleClass.pullback_mk]
    rw [hT_split, LineBundleClass.pullback_mul, LineBundleClass.pullback_mul] at hgη_T_one
    have hLD_η : LineBundleClass.pullback gη (LineBundleClass.pullback gY
        (LineBundleClass.pullback pC (LineBundleClass.mk L_D))) = 1 := by
      rw [LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, Category.assoc,
        ← hπC'_C, ← Category.assoc, Hη.w, Category.assoc, ← LineBundleClass.pullback_comp,
        lineBundleClass_eq_one_of_subsingleton
          (LineBundleClass.pullback (C'.fromSpecResidueField (genericPoint C') ≫ pC'_C) _),
        LineBundleClass.pullback_one]
    rwa [hLD_η, mul_one] at hgη_T_one
  -- Step 8: 1st Generic-Fiber Seesaw on `πC' : PY ⟶ C'` along the `y₀'`-section (`gY^* L = 1`).
  let y₀' : Spec (.of K_Z) ⟶ Y' :=
    HY'_Ω.lift ((sηZ ≫ (Z ↘ Spec (.of Ω))) ≫ y₀) (𝟙 _)
      (by rw [Category.assoc, hy₀, Category.comp_id, Category.id_comp])
  have hy₀'_Y :
      y₀' ≫ fY ≫ rY = (sηZ ≫ (Z ↘ Spec (.of Ω))) ≫ y₀ := HY'_Ω.lift_fst _ _ _
  have hy₀'_K : y₀' ≫ (Y' ↘ Spec (.of K_Z)) = 𝟙 _ := HY'_Ω.lift_snd _ _ _
  let σC' : C' ⟶ PY := HPY_CY.lift ((C' ↘ Spec (.of K_Z)) ≫ y₀') (𝟙 C')
    (by rw [Category.assoc, hy₀'_K, Category.comp_id, Category.id_comp])
  have hσC'_qY : σC' ≫ qY = (C' ↘ Spec (.of K_Z)) ≫ y₀' := HPY_CY.lift_fst _ _ _
  have hσC'_πC' : σC' ≫ πC' = 𝟙 C' := HPY_CY.lift_snd _ _ _
  have hσC'_L : LineBundleClass.pullback σC' (LineBundleClass.pullback gY L) = 1 := by
    rw [LineBundleClass.pullback_comp]
    refine hY (σC' ≫ gY) ((C' ↘ Spec (.of K_Z)) ≫ sηZ ≫ (Z ↘ Spec (.of Ω))) ?_
    calc (σC' ≫ gY) ≫ pCY ≫ q₂
        = σC' ≫ gY ≫ pB ≫ rY := by
          change (σC' ≫ gY) ≫ pY = σC' ≫ gY ≫ pB ≫ rY
          rw [hpB_rY, Category.assoc]
      _ = σC' ≫ (qY ≫ fY) ≫ rY := by rw [← Category.assoc gY, HPY.w]
      _ = (σC' ≫ qY) ≫ fY ≫ rY := by simp only [Category.assoc]
      _ = ((C' ↘ Spec (.of K_Z)) ≫ y₀') ≫ fY ≫ rY := by rw [hσC'_qY]
      _ = (C' ↘ Spec (.of K_Z)) ≫ (y₀' ≫ fY ≫ rY) := by rw [Category.assoc]
      _ = ((C' ↘ Spec (.of K_Z)) ≫ sηZ ≫ (Z ↘ Spec (.of Ω))) ≫ y₀ := by
          rw [hy₀'_Y, ← Category.assoc]
  have hgY_L_one : LineBundleClass.pullback gY L = 1 :=
    lineBundleClass_eq_one_of_pullback_genericPoint_and_section
      HPY_CY Hη hσC'_πC' hgη_L_one hσC'_L
  -- Step 9: 2nd Generic-Fiber Seesaw on `pZ : P ⟶ Z` along `(c₀, y₀)` gives `L = 1`.
  have : GeometricallyIntegral q₂ := MorphismProperty.of_isPullback HCY inferInstance
  have : Flat q₂ := MorphismProperty.of_isPullback HCY inferInstance
  have : UniversallyOpen q₂ := MorphismProperty.of_isPullback HCY inferInstance
  have : GeometricallyIntegral (CY ↘ Spec (.of Ω)) := by
    have hq2 : q₂ ≫ (Y ↘ Spec (.of Ω)) = CY ↘ Spec (.of Ω) :=
      (Scheme.Hom.isOver_iff (Spec (.of Ω))).mp ‹q₂.IsOver _›
    rw [← hq2]
    exact geometricallyIntegral_comp_of_flat_universallyOpen q₂ (Y ↘ Spec (.of Ω))
  have : IsProper q₂ := MorphismProperty.of_isPullback HCY inferInstance
  have : Smooth q₂ := MorphismProperty.of_isPullback HCY inferInstance
  have : IsProper (CY ↘ Spec (.of Ω)) := by
    rw [← (Scheme.Hom.isOver_iff (Spec (.of Ω))).mp ‹q₂.IsOver _›]
    infer_instance
  have : Smooth (CY ↘ Spec (.of Ω)) := by
    rw [← (Scheme.Hom.isOver_iff (Spec (.of Ω))).mp ‹q₂.IsOver _›]
    infer_instance
  have : IsRegular (Spec (.of Ω)) := isRegular_Spec (.of Ω)
  have : AlgebraicGeometry.IsNoetherian Z := isNoetherian_of_finiteType (Z ↘ Spec (.of Ω))
  have : IsRegular Z := IsRegular.of_smooth (Z ↘ Spec (.of Ω))
  have : GeometricallyIntegral pZ := MorphismProperty.of_isPullback HP inferInstance
  have : Flat pZ := MorphismProperty.of_isPullback HP inferInstance
  have : UniversallyOpen pZ := MorphismProperty.of_isPullback HP inferInstance
  have : IsProper pZ := MorphismProperty.of_isPullback HP inferInstance
  have : Smooth pZ := MorphismProperty.of_isPullback HP inferInstance
  have : IsIntegral P := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian pZ
  have : AlgebraicGeometry.IsNoetherian P := isNoetherian_of_finiteType pZ
  have : IsRegular P := IsRegular.of_smooth pZ
  have HηZ : IsPullback gY (qY ≫ qZ) pZ (Z.fromSpecResidueField (genericPoint Z)) := by
    simpa only [hpB_rZ] using HPY.paste_vert HY'
  let cy₀ : Spec (.of Ω) ⟶ CY := HCY.lift c₀ y₀ (by rw [hc₀, hy₀])
  have hcy₀_q₁ : cy₀ ≫ q₁ = c₀ := HCY.lift_fst _ _ _
  have hcy₀_over : cy₀ ≫ (CY ↘ Spec (.of Ω)) = 𝟙 _ := by
    rw [← (Scheme.Hom.isOver_iff (Spec (.of Ω))).mp ‹q₁.IsOver _›, ← Category.assoc,
      hcy₀_q₁, hc₀]
  let σZ : Z ⟶ P := HP.lift ((Z ↘ Spec (.of Ω)) ≫ cy₀) (𝟙 Z)
    (by rw [Category.assoc, hcy₀_over, Category.comp_id, Category.id_comp])
  have hσZ_CY : σZ ≫ pCY = (Z ↘ Spec (.of Ω)) ≫ cy₀ := HP.lift_fst _ _ _
  have hσZ_pZ : σZ ≫ pZ = 𝟙 Z := HP.lift_snd _ _ _
  have hσZ_L : LineBundleClass.pullback σZ L = 1 :=
    hC σZ (Z ↘ Spec (.of Ω)) (by rw [← Category.assoc, hσZ_CY, Category.assoc, hcy₀_q₁])
  exact lineBundleClass_eq_one_of_pullback_genericPoint_and_section HP HηZ hσZ_pZ hgY_L_one hσZ_L

end TauCeti.AlgebraicGeometry.AbelianVariety
