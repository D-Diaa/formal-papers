/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.LefschetzPencilBase
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.LefschetzPencilBlowup
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.LefschetzPencilDual
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.LefschetzPencilLine
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TeichmullerBaseLift
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TeichmullerSpreadSmooth
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TestRelCohom

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine

/-!
# Existence of Lefschetz Pencils over Mixed-Characteristic Teichmüller Bases

Formalizes Katz's existence theorem for Lefschetz pencils (*SGA 7 II*, Exposé XVII, Theorem 2.5)
in arbitrary residual characteristic (including characteristic `2`) under standard Lean axioms:
data-only `SchemeLefschetzPencil` and `IsSchemeLefschetzPencil`, global existence
`exists_schemeLefschetzPencil` (Teichmüller base lift, smooth fiber/axis pair, projective charted
blow-up `Bl_W(Y') → ℙ¹_{R'}` with exceptional Cartier divisor, special-fiber ODP uniqueness and
closed-point divisor-sum bound), and ground/sharpness witnesses.
-/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial Opposite
open TopologicalSpace IsLocalRing PaperLib
open CommRingCat (ofHom)
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open scoped BigOperators LinearAlgebra.Projectivization Matrix TensorProduct

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Section 1: Data-Only `SchemeLefschetzPencil` and `IsSchemeLefschetzPencil` Interface -/
section LefschetzPencilInterface


/-- Homogeneous point `[t₁ : t₀] : Spec K ⟶ ℙ¹_R` over a ring homomorphism `φ : R ⟶ K`. -/
@[expose] def projLinePoint {R : CommRingCat.{0}} {K : Type} [Field K]
    (φ : R ⟶ CommRingCat.of K) (t₁ t₀ : K) (_ : t₁ ≠ 0 ∨ t₀ ≠ 0) :
    Spec (.of K) ⟶ (projectiveLineOver R).left := by
  classical
  let j : Fin 2 := if t₁ ≠ 0 then 0 else 1; let c : K := if t₁ ≠ 0 then t₀ / t₁ else t₁ / t₀
  exact Spec.map (ofHom (MvPolynomial.eval₂Hom φ.hom fun _ ↦ c)) ≫
    (projSpaceChartIso R 1 j).inv ≫
    (Proj.basicOpen (projSpaceGraded R 1) (X j)).ι ≫ (projSpaceMvIso R 1).inv

/-- Base compatibility of `projLinePoint`: `[t₁ : t₀]` lies over `Spec φ`. -/
@[simp] theorem projLinePoint_comp {R : CommRingCat.{0}} {K : Type} [Field K]
    (φ : R ⟶ CommRingCat.of K) (t₁ t₀ : K) (ht : t₁ ≠ 0 ∨ t₀ ≠ 0) :
    projLinePoint φ t₁ t₀ ht ≫ (projectiveLineOver R).hom = Spec.map φ := by
  classical
  let j : Fin 2 := if t₁ ≠ 0 then 0 else 1; let c : K := if t₁ ≠ 0 then t₀ / t₁ else t₁ / t₀
  change (Spec.map (ofHom (MvPolynomial.eval₂Hom φ.hom fun _ ↦ c)) ≫
    (projSpaceChartIso R 1 j).inv ≫ (Proj.basicOpen (projSpaceGraded R 1) (X j)).ι ≫
    (projSpaceMvIso R 1).inv) ≫ (projectiveLineOver R).hom = Spec.map φ
  rw [Category.assoc, Category.assoc, Category.assoc,
    show (projSpaceMvIso R 1).inv ≫ (projectiveLineOver R).hom =
      Proj.toSpecCoeff (projSpaceGraded R 1) by
        rw [← projSpaceMvIso_hom_toSpecCoeff R 1, Iso.inv_hom_id_assoc],
    projSpaceChartIso_inv_eq, Category.assoc, Proj.basicOpenIsoSpec_inv_ι_assoc,
    Proj.awayι_toSpecCoeff, ← Spec.map_comp, ← Spec.map_comp]
  refine congrArg Spec.map <| CommRingCat.hom_ext <| RingHom.ext fun r ↦ ?_
  change MvPolynomial.eval₂Hom φ.hom (fun _ ↦ c)
    (projSpaceAwayEquiv R 1 j (algebraMap R _ r)) = φ.hom r
  rw [(projSpaceAwayEquiv R 1 j).commutes r, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C]


end LefschetzPencilInterface

/-! ### Section 2: Global Existence of Lefschetz Pencils (*SGA 7 II*, Exp. XVII Thm. 2.5) -/
section GlobalExistence


private def homogIdealSliceIsoOfIso {K : Type} [Field K] {M : ℕ} {Y₁ Y₂ : Scheme.{0}}
    (i₁ : Y₁ ⟶ projSpace K M) (i₂ : Y₂ ⟶ projSpace K M) (e : Y₁ ≅ Y₂) (he : e.hom ≫ i₂ = i₁)
    (H : Fin (M + 1) → K) :
    homogIdealSlice i₁ (linearHomogIdeal H) ≅ homogIdealSlice i₂ (linearHomogIdeal H) where
  hom := pullback.lift (pullback.fst i₁ _ ≫ e.hom) (pullback.snd i₁ _)
    (by rw [Category.assoc, he, pullback.condition])
  inv := pullback.lift (pullback.fst i₂ _ ≫ e.inv) (pullback.snd i₂ _)
    (by rw [Category.assoc, (Iso.inv_comp_eq _).mpr he.symm, pullback.condition])
  hom_inv_id := pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
    Category.assoc _ e.hom e.inv, Iso.hom_inv_id, Category.comp_id, Category.id_comp])
    (by rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp])
  inv_hom_id := pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
    Category.assoc _ e.inv e.hom, Iso.inv_hom_id, Category.comp_id, Category.id_comp])
    (by rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp])

private lemma smooth_hyperplane_pair_over_residue_field
    {K : Type} [Field K] [IsAlgClosed K] {R_ζ : CommRingCat.{0}} {M m : ℕ}
    (φ_ζ : R_ζ ⟶ CommRingCat.of K) (Y_ζ : Over (Spec R_ζ))
    (i_v_ζ : Y_ζ.left ⟶ Proj (projSpaceGraded R_ζ M)) [IsClosedImmersion i_v_ζ]
    (hi_v_ζ : i_v_ζ ≫ Proj.toSpecCoeff (projSpaceGraded R_ζ M) = Y_ζ.hom)
    {Y_k_base : Scheme.{0}} [Y_k_base.Over (Spec (.of K))]
    (i_v_k : Y_k_base ⟶ projSpace K M) [i_v_k.IsOver (Spec (.of K))]
    (e_ζk : pullback Y_ζ.hom (Spec.map φ_ζ) ≅ Y_k_base)
    (heζk_snd : e_ζk.hom ≫ (Y_k_base ↘ Spec (.of K)) = pullback.snd Y_ζ.hom (Spec.map φ_ζ))
    (heζk_emb : e_ζk.hom ≫ i_v_k = baseChangeProjEmb φ_ζ i_v_ζ hi_v_ζ)
    (H₀_ζ H_inf_ζ : Fin (M + 1) → R_ζ) (H₀_k H_inf_k : Fin (M + 1) → K)
    (hHinf_ζ_eq : (fun r ↦ φ_ζ.hom (H_inf_ζ r)) = H_inf_k)
    (hH0_ζ_eq : (fun r ↦ φ_ζ.hom (H₀_ζ r)) = H₀_k)
    (hHinf_sm : SmoothOfRelativeDimension (2 * m + 1)
      (homogIdealSliceProj i_v_k (linearHomogIdeal H_inf_k) ≫ (Y_k_base ↘ Spec (.of K))))
    (hW_k_sm : SmoothOfRelativeDimension (2 * m)
      (homogIdealSliceProj (homogIdealSliceProj i_v_k (linearHomogIdeal H_inf_k) ≫ i_v_k)
        (linearHomogIdeal H₀_k) ≫ homogIdealSliceProj i_v_k (linearHomogIdeal H_inf_k) ≫
        (Y_k_base ↘ Spec (.of K)))) :
    SmoothOfRelativeDimension (2 * m + 1)
      (hyperplaneSliceProj (baseChangeProjEmb φ_ζ i_v_ζ hi_v_ζ) (fun r ↦ φ_ζ.hom (H_inf_ζ r)) ≫
        pullback.snd Y_ζ.hom (Spec.map φ_ζ)) ∧
    SmoothOfRelativeDimension (2 * m)
      (hyperplaneSliceProj (hyperplaneSliceProj (baseChangeProjEmb φ_ζ i_v_ζ hi_v_ζ)
            (fun r ↦ φ_ζ.hom (H_inf_ζ r)) ≫ baseChangeProjEmb φ_ζ i_v_ζ hi_v_ζ)
          (fun r ↦ φ_ζ.hom (H₀_ζ r)) ≫
        hyperplaneSliceProj (baseChangeProjEmb φ_ζ i_v_ζ hi_v_ζ) (fun r ↦ φ_ζ.hom (H_inf_ζ r)) ≫
          pullback.snd Y_ζ.hom (Spec.map φ_ζ)) := by
  let Y_ζk := pullback Y_ζ.hom (Spec.map φ_ζ)
  let _ : Y_ζk.Over (Spec (.of K)) := ⟨pullback.snd Y_ζ.hom (Spec.map φ_ζ)⟩
  let i_ζk : Y_ζk ⟶ projSpace K M := baseChangeProjEmb φ_ζ i_v_ζ hi_v_ζ
  have _ : IsClosedImmersion i_ζk := instIsClosedImmersion_baseChangeProjEmb φ_ζ i_v_ζ hi_v_ζ
  have _ : i_ζk.IsOver (Spec (.of K)) := ⟨baseChangeProjEmb_toSpecCoeff φ_ζ i_v_ζ hi_v_ζ⟩
  let j_t_k := homogIdealSliceProj i_v_k (linearHomogIdeal H_inf_k)
  let _ : (homogIdealSlice i_v_k (linearHomogIdeal H_inf_k)).Over (Spec (.of K)) :=
    ⟨j_t_k ≫ (Y_k_base ↘ Spec (.of K))⟩
  rw [hHinf_ζ_eq, hH0_ζ_eq]
  obtain ⟨e_ri1, he_ri1⟩ := homogSliceRing_iso_homogIdealSlice i_ζk (linearHomogIdeal H_inf_k)
  refine ⟨?_, ?_⟩
  · have _ : SmoothOfRelativeDimension (2 * m + 1)
        (homogIdealSliceProj i_ζk (linearHomogIdeal H_inf_k) ≫
          pullback.snd Y_ζ.hom (Spec.map φ_ζ)) :=
      (odp_and_smooth_of_iso (d := 2 * (m + 1)) i_ζk i_v_k e_ζk heζk_snd heζk_emb
        H_inf_k).1 hHinf_sm
    rw [show hyperplaneSliceProj i_ζk H_inf_k ≫ pullback.snd Y_ζ.hom (Spec.map φ_ζ) =
        e_ri1.hom ≫ homogIdealSliceProj i_ζk (linearHomogIdeal H_inf_k) ≫
          pullback.snd Y_ζ.hom (Spec.map φ_ζ) by rw [← Category.assoc, he_ri1]]
    simpa using smoothOfRelativeDimension_comp 0 (2 * m + 1) e_ri1.hom _
  · let e_t := e_ri1 ≪≫ homogIdealSliceIsoOfIso i_ζk i_v_k e_ζk heζk_emb H_inf_k
    let _ : (hyperplaneSlice i_ζk H_inf_k).Over (Spec (.of K)) :=
      ⟨hyperplaneSliceProj i_ζk H_inf_k ≫ pullback.snd Y_ζ.hom (Spec.map φ_ζ)⟩
    have _ : (hyperplaneSliceProj i_ζk H_inf_k ≫ i_ζk).IsOver (Spec (.of K)) :=
      ⟨by rw [Category.assoc, over_projSpace, baseChangeProjEmb_toSpecCoeff]; rfl⟩
    have _ : IsClosedImmersion (hyperplaneSliceProj i_ζk H_inf_k ≫ i_ζk) :=
      IsClosedImmersion.comp _ _
    have _ : (j_t_k ≫ i_v_k).IsOver (Spec (.of K)) :=
      ⟨by rw [Category.assoc, (Scheme.Hom.isOver_iff (f := i_v_k) (S := Spec (.of K))).mp
            inferInstance]; rfl⟩
    have het_j : e_t.hom ≫ j_t_k = hyperplaneSliceProj i_ζk H_inf_k ≫ e_ζk.hom := by
      dsimp only [e_t, homogIdealSliceIsoOfIso]
      rw [Iso.trans_hom, Category.assoc, pullback.lift_fst, ← Category.assoc, he_ri1]
    have _ : SmoothOfRelativeDimension (2 * m)
        (homogIdealSliceProj (hyperplaneSliceProj i_ζk H_inf_k ≫ i_ζk) (linearHomogIdeal H₀_k) ≫
          hyperplaneSliceProj i_ζk H_inf_k ≫ pullback.snd Y_ζ.hom (Spec.map φ_ζ)) :=
      (odp_and_smooth_of_iso (d := 2 * m + 1) (hyperplaneSliceProj i_ζk H_inf_k ≫ i_ζk)
        (j_t_k ≫ i_v_k) e_t (by
          change e_t.hom ≫ j_t_k ≫ (Y_k_base ↘ Spec (.of K)) = _
          rw [← Category.assoc, het_j, Category.assoc, heζk_snd]; rfl)
        (by rw [← Category.assoc, het_j, Category.assoc, heζk_emb]) H₀_k).1 hW_k_sm
    obtain ⟨e_ri2, he_ri2⟩ := homogSliceRing_iso_homogIdealSlice
      (hyperplaneSliceProj i_ζk H_inf_k ≫ i_ζk) (linearHomogIdeal H₀_k)
    rw [show hyperplaneSliceProj (hyperplaneSliceProj i_ζk H_inf_k ≫ i_ζk) H₀_k ≫
          hyperplaneSliceProj i_ζk H_inf_k ≫ pullback.snd Y_ζ.hom (Spec.map φ_ζ) =
        e_ri2.hom ≫ homogIdealSliceProj (hyperplaneSliceProj i_ζk H_inf_k ≫ i_ζk)
          (linearHomogIdeal H₀_k) ≫ hyperplaneSliceProj i_ζk H_inf_k ≫
          pullback.snd Y_ζ.hom (Spec.map φ_ζ) by
      rw [← Category.assoc e_ri2.hom, ← Category.assoc (e_ri2.hom ≫ _), he_ri2, Category.assoc]]
    simpa using smoothOfRelativeDimension_comp 0 (2 * m) e_ri2.hom _

private abbrev SpecialFiberProps {K F : Type} [Field K] [DecidableEq K] [Field F] [Fintype F]
    [DecidableEq F] (ι_F : F →+* K) {R' : CommRingCat.{0}} {M m c : ℕ}
    (res' : R' ⟶ CommRingCat.of K) (Y' : Over (Spec R')) [LocallyOfFiniteType Y'.hom]
    (i_v' : Y'.left ⟶ Proj (projSpaceGraded R' M))
    (hi_v' : i_v' ≫ Proj.toSpecCoeff (projSpaceGraded R' M) = Y'.hom)
    (H₀_fin H_inf_fin : Fin (M + 1) → F) (Δ : Fin c → MvPolynomial (Fin (M + 1)) K) : Prop :=
  let H₀_k : Fin (M + 1) → K := ι_F ∘ H₀_fin; let H_inf_k : Fin (M + 1) → K := ι_F ∘ H_inf_fin
  let Y_k : Scheme.{0} := pullback Y'.hom (Spec.map res')
  let _ : Y_k.Over (Spec (.of K)) := ⟨pullback.snd Y'.hom (Spec.map res')⟩
  let _ : LocallyOfFiniteType (Y_k ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd Y'.hom (Spec.map res')))
  let i_k : Y_k ⟶ projSpace K M := baseChangeProjEmb res' i_v' hi_v'
  let _ : i_k.IsOver (Spec (.of K)) := ⟨baseChangeProjEmb_toSpecCoeff res' i_v' hi_v'⟩
  let critPoly : Polynomial K := dualLinePoly H₀_k (-H_inf_k) (∏ j : Fin c, Δ j)
  let _ : Algebra F K := ι_F.toAlgebra
  let critClosedPts : Finset (Option (Polynomial F)) :=
    critPoly.roots.toFinset.image (fun t ↦ some (minpoly F t))
  SmoothOfRelativeDimension (2 * m + 1)
    (homogIdealSliceProj i_k (linearHomogIdeal H_inf_k) ≫ (Y_k ↘ Spec (.of K))) ∧
  SmoothOfRelativeDimension (2 * m)
    (homogIdealSliceProj (homogIdealSliceProj i_k (linearHomogIdeal H_inf_k) ≫ i_k)
      (linearHomogIdeal H₀_k) ≫ homogIdealSliceProj i_k (linearHomogIdeal H_inf_k) ≫
      (Y_k ↘ Spec (.of K))) ∧
  (∀ H : Fin (M + 1) → K, (∀ j, eval H (Δ j) ≠ 0) →
    SmoothOfRelativeDimension (2 * m + 1)
      (homogIdealSliceProj i_k (linearHomogIdeal H) ≫ (Y_k ↘ Spec (.of K)))) ∧
  (∀ t : K, critPoly.eval t = 0 →
    let j_t := homogIdealSliceProj i_k (linearHomogIdeal (H₀_k - t • H_inf_k))
    let _ : IsClosedImmersion j_t := inferInstanceAs (IsClosedImmersion (pullback.fst _ _))
    let _ : LocallyOfFiniteType (j_t ≫ (Y_k ↘ Spec (.of K))) := inferInstance
    let _ : LocallyOfFinitePresentation (j_t ≫ (Y_k ↘ Spec (.of K))) := inferInstance
    (∃ (j : Fin c) (hv : H₀_k - t • H_inf_k ≠ 0),
      Projectivization.mk K (H₀_k - t • H_inf_k) hv ∈ dualHypersurfaceSmoothLocus (Δ j)) ∧
    (∃! x : homogIdealSlice i_k (linearHomogIdeal (H₀_k - t • H_inf_k)),
      x ∉ (j_t ≫ (Y_k ↘ Spec (.of K))).smoothLocus) ∧
    (∀ x : homogIdealSlice i_k (linearHomogIdeal (H₀_k - t • H_inf_k)),
      x ∉ (j_t ≫ (Y_k ↘ Spec (.of K))).smoothLocus →
      IsOrdinaryDoublePointAt (2 * (m + 1)) i_k (H₀_k - t • H_inf_k) x)) ∧
  (∀ t : K, critPoly.eval t ≠ 0 →
    SmoothOfRelativeDimension (2 * m + 1)
      (homogIdealSliceProj i_k (linearHomogIdeal (H₀_k - t • H_inf_k)) ≫ (Y_k ↘ Spec (.of K)))) ∧
  (∀ f : Polynomial F, some f ∈ critClosedPts ↔
    f ∈ monicIrredFinset F f.natDegree ∧ ∃ t : K, critPoly.eval t = 0 ∧ (f.map ι_F).eval t = 0)

private lemma special_fiber_lefschetz_props
    {K F : Type} [Field K] [IsAlgClosed K] [DecidableEq K] [Field F] [Fintype F] [DecidableEq F]
    (ι_F : F →+* K) (hAlg : let _ : Algebra F K := ι_F.toAlgebra; Algebra.IsAlgebraic F K)
    {R' : CommRingCat.{0}} {M m c : ℕ} (res' : R' ⟶ CommRingCat.of K) (Y' : Over (Spec R'))
    [LocallyOfFiniteType Y'.hom] (i_v' : Y'.left ⟶ Proj (projSpaceGraded R' M))
    (hi_v' : i_v' ≫ Proj.toSpecCoeff (projSpaceGraded R' M) = Y'.hom)
    {Y_k_base : Scheme.{0}} [Y_k_base.Over (Spec (.of K))]
    [LocallyOfFiniteType (Y_k_base ↘ Spec (.of K))]
    (i_v_k : Y_k_base ⟶ projSpace K M) [i_v_k.IsOver (Spec (.of K))]
    (e_Yk : pullback Y'.hom (Spec.map res') ≅ Y_k_base)
    (heYk_snd : e_Yk.hom ≫ (Y_k_base ↘ Spec (.of K)) = pullback.snd Y'.hom (Spec.map res'))
    (heYk_emb : e_Yk.hom ≫ i_v_k = baseChangeProjEmb res' i_v' hi_v')
    (H₀_fin H_inf_fin : Fin (M + 1) → F) (Δ B : Fin c → MvPolynomial (Fin (M + 1)) K)
    (δ : Fin c → ℕ) (hdimM : ∀ _ : Fin c, 2 * (m + 1) ≤ M)
    (hΔ_prop : ∀ j, Irreducible (Δ j) ∧ (Δ j).IsHomogeneous (δ j) ∧ 1 ≤ δ j ∧ ¬ Δ j ∣ B j)
    (hH0_li : 1 ≤ M → LinearIndependent K ![ι_F ∘ H₀_fin, -(ι_F ∘ H_inf_fin)])
    (hH0_each : ∀ j, (dualLinePoly (ι_F ∘ H₀_fin) (-(ι_F ∘ H_inf_fin)) (Δ j)).natDegree = δ j ∧
      IsCoprime (dualLinePoly (ι_F ∘ H₀_fin) (-(ι_F ∘ H_inf_fin)) (Δ j))
        (dualLinePoly (ι_F ∘ H₀_fin) (-(ι_F ∘ H_inf_fin)) (Δ j)).derivative ∧
      IsCoprime (dualLinePoly (ι_F ∘ H₀_fin) (-(ι_F ∘ H_inf_fin)) (Δ j))
        (dualLinePoly (ι_F ∘ H₀_fin) (-(ι_F ∘ H_inf_fin)) (B j)))
    (hH0_pair : ∀ j₁ j₂, j₁ ≠ j₂ →
      IsCoprime (dualLinePoly (ι_F ∘ H₀_fin) (-(ι_F ∘ H_inf_fin)) (Δ j₁))
        (dualLinePoly (ι_F ∘ H₀_fin) (-(ι_F ∘ H_inf_fin)) (Δ j₂)))
    (hHinf_sm : SmoothOfRelativeDimension (2 * m + 1)
      (homogIdealSliceProj i_v_k (linearHomogIdeal (ι_F ∘ H_inf_fin)) ≫
        (Y_k_base ↘ Spec (.of K))))
    (hW_k_sm : SmoothOfRelativeDimension (2 * m)
      (homogIdealSliceProj (homogIdealSliceProj i_v_k (linearHomogIdeal (ι_F ∘ H_inf_fin)) ≫ i_v_k)
        (linearHomogIdeal (ι_F ∘ H₀_fin)) ≫
        homogIdealSliceProj i_v_k (linearHomogIdeal (ι_F ∘ H_inf_fin)) ≫ (Y_k_base ↘ Spec (.of K))))
    (hsm_off_base : ∀ H : Fin (M + 1) → K, (∀ j, eval H (Δ j) ≠ 0) →
      SmoothOfRelativeDimension (2 * m + 1)
        (homogIdealSliceProj i_v_k (linearHomogIdeal H) ≫ (Y_k_base ↘ Spec (.of K))))
    (hsing_on_base : ∀ (j : Fin c) (H : Fin (M + 1) → K),
      eval H (Δ j) = 0 → eval H (B j) ≠ 0 → (∀ j', j' ≠ j → eval H (Δ j') ≠ 0) →
      let j_H := homogIdealSliceProj i_v_k (linearHomogIdeal H)
      have _ : IsClosedImmersion j_H := inferInstanceAs (IsClosedImmersion (pullback.fst _ _))
      have _ : LocallyOfFiniteType (j_H ≫ (Y_k_base ↘ Spec (.of K))) := inferInstance
      have _ : LocallyOfFinitePresentation (j_H ≫ (Y_k_base ↘ Spec (.of K))) := inferInstance
      (∃! x : homogIdealSlice i_v_k (linearHomogIdeal H),
        x ∉ (j_H ≫ (Y_k_base ↘ Spec (.of K))).smoothLocus) ∧
      (∀ x : homogIdealSlice i_v_k (linearHomogIdeal H),
        x ∉ (j_H ≫ (Y_k_base ↘ Spec (.of K))).smoothLocus →
        IsOrdinaryDoublePointAt (2 * (m + 1)) i_v_k H x)) :
    SpecialFiberProps (m := m) ι_F res' Y' i_v' hi_v' H₀_fin H_inf_fin Δ := by
  unfold SpecialFiberProps; intro H₀_k H_inf_k Y_k _ _ i_k _ critPoly _ critClosedPts
  have hev_line (t : K) (q_p : MvPolynomial (Fin (M + 1)) K) :
      (dualLinePoly H₀_k (-H_inf_k) q_p).eval t = eval (H₀_k - t • H_inf_k) q_p := by
    change ((Polynomial.evalRingHom t).comp
      (aeval fun i ↦
        Polynomial.C (H₀_k i) + Polynomial.C ((-H_inf_k) i) * Polynomial.X).toRingHom)
        q_p = (MvPolynomial.eval (H₀_k - t • H_inf_k)) q_p
    exact RingHom.congr_fun (MvPolynomial.ringHom_ext (fun a ↦ by simp)
      (fun i ↦ by simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)) q_p
  have hcrit_eq : critPoly = ∏ j : Fin c, dualLinePoly H₀_k (-H_inf_k) (Δ j) := by
    change aeval _ (∏ j : Fin c, Δ j) = ∏ j : Fin c, aeval _ (Δ j); exact map_prod _ _ _
  have hsm_ax_k : SmoothOfRelativeDimension (2 * m)
      (homogIdealSliceProj (homogIdealSliceProj i_k (linearHomogIdeal H_inf_k) ≫ i_k)
        (linearHomogIdeal H₀_k) ≫
        homogIdealSliceProj i_k (linearHomogIdeal H_inf_k) ≫ (Y_k ↘ Spec (.of K))) := by
    let e_tk := homogIdealSliceIsoOfIso i_k i_v_k e_Yk heYk_emb H_inf_k
    let _ : (homogIdealSlice i_k (linearHomogIdeal H_inf_k)).Over (Spec (.of K)) :=
      ⟨homogIdealSliceProj i_k (linearHomogIdeal H_inf_k) ≫ (Y_k ↘ Spec (.of K))⟩
    let _ : (homogIdealSlice i_v_k (linearHomogIdeal H_inf_k)).Over (Spec (.of K)) :=
      ⟨homogIdealSliceProj i_v_k (linearHomogIdeal H_inf_k) ≫ (Y_k_base ↘ Spec (.of K))⟩
    have _ : (homogIdealSliceProj i_k (linearHomogIdeal H_inf_k) ≫ i_k).IsOver (Spec (.of K)) :=
      ⟨by rw [Category.assoc, over_projSpace, baseChangeProjEmb_toSpecCoeff]; rfl⟩
    have _ : (homogIdealSliceProj i_v_k (linearHomogIdeal H_inf_k) ≫ i_v_k).IsOver (Spec (.of K)) :=
      ⟨by rw [Category.assoc, (Scheme.Hom.isOver_iff (f := i_v_k) (S := Spec (.of K))).mp
            inferInstance]; rfl⟩
    exact (odp_and_smooth_of_iso (d := 2 * m + 1) _ _ e_tk
      (by change e_tk.hom ≫ pullback.fst i_v_k _ ≫ (Y_k_base ↘ Spec (.of K)) =
            pullback.fst i_k _ ≫ pullback.snd Y'.hom (Spec.map res')
          dsimp only [e_tk, homogIdealSliceIsoOfIso]
          rw [← Category.assoc, pullback.lift_fst, Category.assoc, heYk_snd])
      (by dsimp only [e_tk, homogIdealSliceIsoOfIso]
          rw [← Category.assoc, pullback.lift_fst, Category.assoc, heYk_emb]) H₀_k).1 hW_k_sm
  refine ⟨(odp_and_smooth_of_iso (d := 2 * (m + 1)) i_k i_v_k e_Yk heYk_snd heYk_emb
      H_inf_k).1 hHinf_sm, hsm_ax_k, fun H hH ↦
    (odp_and_smooth_of_iso (d := 2 * (m + 1)) i_k i_v_k e_Yk heYk_snd heYk_emb H).1
      (hsm_off_base H hH), fun t ht_root ↦ ?_, fun t ht_ne ↦ ?_, fun g_f ↦ ?_⟩
  · rw [hcrit_eq, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at ht_root
    obtain ⟨j, -, hj_root⟩ := ht_root
    have hcop_ne {p₁ p₂ : Polynomial K} (hc : IsCoprime p₁ p₂) (h1 : p₁.eval t = 0) :
        p₂.eval t ≠ 0 := fun h2 ↦ by
      obtain ⟨u, v, huv⟩ := hc; have h := congrArg (Polynomial.eval t) huv
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, h1, h2, mul_zero,
        add_zero] at h; exact zero_ne_one h
    have hv_eq : H₀_k + t • (-H_inf_k) = H₀_k - t • H_inf_k := by rw [smul_neg, sub_eq_add_neg]
    have hv_ne : H₀_k - t • H_inf_k ≠ 0 := fun h0 ↦ one_ne_zero <|
      Fintype.linearIndependent_iff.mp (hH0_li (by have := hdimM j; omega)) ![1, t]
        (by simpa [Fin.sum_univ_two, sub_eq_add_neg] using h0) 0
    have hsing_k := (odp_and_smooth_of_iso (d := 2 * (m + 1)) i_k i_v_k e_Yk heYk_snd heYk_emb
      (H₀_k - t • H_inf_k)).2 (hsing_on_base j (H₀_k - t • H_inf_k) (by rwa [← hev_line])
        (by rw [← hev_line]; exact hcop_ne (hH0_each j).2.2 hj_root)
        (fun j' hne ↦ by rw [← hev_line]; exact hcop_ne (hH0_pair j j' hne.symm) hj_root))
    have hsm_pt : Projectivization.mk K (H₀_k - t • H_inf_k) hv_ne ∈
        dualHypersurfaceSmoothLocus (Δ j) := by
      have hv_ne' : H₀_k + t • (-H_inf_k) ≠ 0 := hv_eq.symm ▸ hv_ne
      have hmk : Projectivization.mk K (H₀_k - t • H_inf_k) hv_ne =
          Projectivization.mk K (H₀_k + t • (-H_inf_k)) hv_ne' :=
        (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr ⟨1, by simp [sub_eq_add_neg]⟩
      rw [hmk]
      exact mem_dualHypersurfaceSmoothLocus_of_simple_root (hΔ_prop j).2.1 hj_root
        (hcop_ne (hH0_each j).2.1 hj_root) hv_ne'
    exact ⟨⟨j, hv_ne, hsm_pt⟩, hsing_k.1, hsing_k.2⟩
  · rw [hcrit_eq, Polynomial.eval_prod] at ht_ne
    exact (odp_and_smooth_of_iso (d := 2 * (m + 1)) i_k i_v_k e_Yk heYk_snd heYk_emb
      (H₀_k - t • H_inf_k)).1 (hsm_off_base (H₀_k - t • H_inf_k) fun j h0 ↦
        ht_ne (Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hev_line, h0])))
  · have hcrit_ne : critPoly ≠ 0 := hcrit_eq ▸ Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦ by
      have h2 := (hH0_each j).1; rw [h0, Polynomial.natDegree_zero] at h2
      have := (hΔ_prop j).2.2.1; omega
    simp only [critClosedPts, Finset.mem_image, Multiset.mem_toFinset,
      Polynomial.mem_roots hcrit_ne, Polynomial.IsRoot.def, Option.some.injEq]
    refine ⟨fun ⟨t, ht, hmin⟩ ↦ ?_, fun ⟨hg_mem, t, ht, hgt⟩ ↦ ?_⟩
    · subst hmin; have hint : IsIntegral F t := (hAlg.isAlgebraic t).isIntegral
      exact ⟨mem_monicIrredFinset_iff.mpr ⟨minpoly.monic hint, rfl, minpoly.irreducible hint⟩,
        t, ht, by rw [Polynomial.eval_map]; exact minpoly.aeval F t⟩
    · obtain ⟨hmon, _, hirr⟩ := mem_monicIrredFinset_iff.mp hg_mem
      exact ⟨t, ht, (minpoly.eq_of_irreducible_of_monic hirr
        (by rwa [Polynomial.aeval_def, ← Polynomial.eval_map]) hmon).symm⟩

private lemma idealSheaf_ker_of_spec_quot {Y Z : Scheme.{0}} (j : Z ⟶ Y) [IsClosedImmersion j]
    (U : Y.Opens) (hU : IsAffineOpen U) (J : Ideal Γ(Y, U))
    (e : (j ⁻¹ᵁ U : Scheme.{0}) ≅ Spec (.of (Γ(Y, U) ⧸ J)))
    (he : e.hom ≫ Spec.map (ofHom (Ideal.Quotient.mk J)) = (j ∣_ U) ≫ hU.isoSpec.hom) :
    j.ker.ideal ⟨U, hU⟩ = J := by
  have hUZ := hU.preimage j
  let eZ := (Scheme.Spec.preimageIso (hUZ.isoSpec.symm ≪≫ e)).unop
  have heZ : ofHom (Ideal.Quotient.mk J) ≫ eZ.hom = j.app U := Spec.map_inj.mp <| by
    rw [Spec.map_comp, show Spec.map eZ.hom = (hUZ.isoSpec.symm ≪≫ e).hom from
        Scheme.Spec.map_preimage _, Iso.trans_hom, Category.assoc, he, Iso.symm_hom,
      Iso.inv_comp_eq, hUZ.isoSpec_hom, hU.isoSpec_hom]
    exact (Scheme.Opens.toSpecΓ_naturality j U).symm
  rw [Scheme.Hom.ker_apply]; ext x; change (j.app U).hom x = 0 ↔ x ∈ J; rw [← heZ]
  change eZ.commRingCatIsoToRingEquiv (Ideal.Quotient.mk J x) = 0 ↔ x ∈ J
  rw [map_eq_zero_iff _ eZ.commRingCatIsoToRingEquiv.injective, Ideal.Quotient.eq_zero_iff_mem]

private lemma koszul_closedIncl_comap_chart {B : CommRingCat.{0}} (a b : B) (j : Fin 2) :
    (homogClosedInclRing (koszulHomogIdeal a b)).ker.comap
      ((projSpaceChartIso B 1 j).inv ≫ (Proj.basicOpen (projSpaceGraded B 1) (X j)).ι) =
      Scheme.IdealSheafData.ofIdealTop
        ((Ideal.span {TauCeti.dehomogenize j (reesAlgebra.koszulLinearForm a b)}).map
          (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 1) B))).inv.hom) := by
  let I_k := koszulHomogIdeal a b; let P1 : Scheme.{0} := Proj (projSpaceGraded B 1)
  let W_j := Proj.basicOpen (projSpaceGraded B 1) (X j)
  have hW_j := Proj.isAffineOpen_basicOpen (projSpaceGraded B 1) (X j)
    (X_mem_projSpaceGraded B 1 j) one_pos
  have hker_eq : (homogClosedInclRing I_k).ker = (homogSliceProjRing (𝟙 P1) I_k).ker := by
    rw [← show pullback.snd (𝟙 P1) (homogClosedInclRing I_k) ≫ homogClosedInclRing I_k =
        homogSliceProjRing (𝟙 P1) I_k by simpa using (pullback.condition (f := 𝟙 P1)).symm,
      Scheme.Hom.ker_comp_of_isIso]
  obtain ⟨e_sl, he_sl⟩ := homogSliceRing_chart_iso (𝟙 P1) I_k j W_j hW_j le_rfl
  have hker_W : (homogClosedInclRing I_k).ker.ideal ⟨W_j, hW_j⟩ =
      (Ideal.span {TauCeti.dehomogenize j (reesAlgebra.koszulLinearForm a b)}).map
        (ringChartCoordHom (𝟙 P1) j W_j le_rfl) := by
    rw [hker_eq, idealSheaf_ker_of_spec_quot _ W_j hW_j _ e_sl he_sl]
    change ((Ideal.span _).map _).map _ = _; rw [Ideal.map_span, Set.image_singleton]
  let e_ring := (Scheme.Spec.preimageIso (hW_j.isoSpec.symm ≪≫ projSpaceChartIso B 1 j)).unop
  have he_hom : Spec.map e_ring.hom = hW_j.isoSpec.inv ≫ (projSpaceChartIso B 1 j).hom :=
    Scheme.Spec.map_preimage _
  have he_coord : e_ring.hom = ofHom (ringChartCoordHom (𝟙 P1) j W_j le_rfl) :=
    Spec.map_inj.mp <| (cancel_epi hW_j.isoSpec.hom).mp <| by
      rw [he_hom, Iso.hom_inv_id_assoc, hW_j.isoSpec_hom,
        toSpecΓ_comp_SpecMap_ringChartCoordHom (𝟙 P1) j W_j le_rfl,
        show Scheme.Hom.resLE (𝟙 P1) W_j W_j le_rfl = 𝟙 (W_j : Scheme.{0}) from
          (cancel_mono W_j.ι).mp <|
            (Scheme.Hom.resLE_comp_ι (𝟙 P1) (U := W_j) (V := W_j) le_rfl).trans
              (by rw [Category.comp_id, Category.id_comp]), Category.id_comp]
  have hg_eq : (projSpaceChartIso B 1 j).inv ≫ W_j.ι = Spec.map e_ring.inv ≫ hW_j.fromSpec := by
    rw [show Spec.map e_ring.inv = (projSpaceChartIso B 1 j).inv ≫ hW_j.isoSpec.hom by
        rw [Iso.eq_inv_comp]; apply (cancel_epi hW_j.isoSpec.inv).mp
        rw [← Category.assoc, ← he_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id,
          Iso.inv_hom_id], Category.assoc, hW_j.isoSpec_hom_fromSpec]
  rw [hg_eq, Scheme.IdealSheafData.comap_SpecMap_fromSpec_eq_ofIdealTop _ hW_j e_ring.inv, hker_W,
    show ringChartCoordHom (𝟙 P1) j W_j le_rfl = e_ring.hom.hom from
      (congrArg CommRingCat.Hom.hom he_coord).symm,
    Ideal.map_map (f := e_ring.hom.hom) (g := e_ring.inv.hom), ← CommRingCat.hom_comp,
    Iso.hom_inv_id, CommRingCat.hom_id, Ideal.map_id]

private lemma mvPolyBaseChangeProj_chart_comm (S₁ S₂ : CommRingCat.{0}) (ψ : S₁ ⟶ S₂) (k : ℕ)
    (r : Fin (k + 1)) :
    (projSpaceChartIso S₂ k r).inv ≫ (Proj.basicOpen (projSpaceGraded S₂ k) (X r)).ι ≫
        mvPolyBaseChangeProj ψ k =
      Spec.map (ofHom (MvPolynomial.map ψ.hom)) ≫ (projSpaceChartIso S₁ k r).inv ≫
        (Proj.basicOpen (projSpaceGraded S₁ k) (X r)).ι := by
  obtain ⟨ψ_bc, hψ_geo, hψ_alg⟩ := awayι_mvPolyBaseChange ψ k r
  rw [projSpaceChartIso_inv_eq, projSpaceChartIso_inv_eq, Category.assoc, Category.assoc,
    Proj.basicOpenIsoSpec_inv_ι_assoc, Proj.basicOpenIsoSpec_inv_ι, hψ_geo,
    ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  congr 2; apply CommRingCat.hom_ext; apply RingHom.ext; intro z
  change projSpaceAwayEquiv S₂ k r (ψ_bc z) = MvPolynomial.map ψ.hom (projSpaceAwayEquiv S₁ k r z)
  conv_lhs => rw [← (projSpaceAwayEquiv S₁ k r).symm_apply_apply z]
  exact hψ_alg _

private lemma koszul_eval_span_eq {K B D : Type} [Field K] [CommRing B] [CommRing D]
    (α : K →+* D) (ρ : B →+* D) (f_inf f₀ : B) (t₁ t₀ : K) (j : Fin 2) (c : K)
    (hj : (t₁ ≠ 0 ∧ j = 0 ∧ c = t₀ / t₁) ∨ (t₀ ≠ 0 ∧ j = 1 ∧ c = t₁ / t₀)) :
    Ideal.span {(MvPolynomial.eval₂Hom ρ (fun _ ↦ α c)
      (TauCeti.dehomogenize j (reesAlgebra.koszulLinearForm f_inf f₀)))} =
    Ideal.span {α t₁ * ρ f₀ - α t₀ * ρ f_inf} := by
  have hdeC (u : B) : TauCeti.dehomogenize j (C u) = C u := by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
  have hunit (u : K) (hu : u ≠ 0) (heq : MvPolynomial.eval₂Hom ρ (fun _ ↦ α c)
      (TauCeti.dehomogenize j (reesAlgebra.koszulLinearForm f_inf f₀)) =
      α u⁻¹ * (α t₁ * ρ f₀ - α t₀ * ρ f_inf)) : _ :=
    heq ▸ Ideal.span_singleton_mul_left_unit ((isUnit_iff_ne_zero.mpr (inv_ne_zero hu)).map α) _
  rcases hj with ⟨h1, rfl, rfl⟩ | ⟨h0, rfl, rfl⟩
  · refine hunit t₁ h1 ?_
    rw [reesAlgebra.koszulLinearForm_def, map_sub, map_mul, map_mul, hdeC, hdeC,
      TauCeti.dehomogenize_X, TauCeti.dehomogenize_X, Fin.insertNth_apply_same,
      show (1 : Fin 2) = (0 : Fin 2).succAbove 0 from rfl, Fin.insertNth_apply_succAbove]
    simp only [map_sub, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', mul_one,
      div_eq_inv_mul]
    rw [mul_sub, ← mul_assoc (α t₁⁻¹) (α t₁), ← map_mul α t₁⁻¹ t₁, inv_mul_cancel₀ h1,
      map_one]; ring
  · refine hunit t₀ h0 ?_
    rw [reesAlgebra.koszulLinearForm_def, map_sub, map_mul, map_mul, hdeC, hdeC,
      TauCeti.dehomogenize_X, TauCeti.dehomogenize_X, Fin.insertNth_apply_same,
      show (0 : Fin 2) = (1 : Fin 2).succAbove 0 from rfl, Fin.insertNth_apply_succAbove]
    simp only [map_sub, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', mul_one,
      div_eq_inv_mul]
    rw [mul_sub, ← mul_assoc (α t₀⁻¹) (α t₀), ← map_mul α t₀⁻¹ t₀, inv_mul_cancel₀ h0,
      map_one]; ring

private lemma ofIdealTop_map_ΓSpecIso_inv_inj {A : CommRingCat.{0}} {J₁ J₂ : Ideal A}
    (h : Scheme.IdealSheafData.ofIdealTop (J₁.map (Scheme.ΓSpecIso A).inv.hom) =
      Scheme.IdealSheafData.ofIdealTop (J₂.map (Scheme.ΓSpecIso A).inv.hom)) : J₁ = J₂ := by
  have htop := congrArg (fun I : (Spec A).IdealSheafData ↦
    (I.ideal ⟨⊤, isAffineOpen_top _⟩).comap (Scheme.ΓSpecIso A).inv.hom) h
  simp only [Scheme.IdealSheafData.ofIdealTop_ideal, homOfLE_refl, op_id] at htop
  rw [(Spec A).presheaf.map_id, CommRingCat.hom_id, Ideal.map_id, Ideal.map_id] at htop
  have hbij := ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).inv
  rwa [Ideal.comap_map_of_bijective _ hbij, Ideal.comap_map_of_bijective _ hbij] at htop


private lemma pos_numComponents_of_nonempty {K : Type} [Field K] {M m c : ℕ}
    {Y_k : Scheme.{0}} [Y_k.Over (Spec (.of K))]
    [SmoothOfRelativeDimension (2 * (m + 1)) (Y_k ↘ Spec (.of K))]
    (i_k : Y_k ⟶ projSpace K M) [IsClosedImmersion i_k] [i_k.IsOver (Spec (.of K))]
    (Δ : Fin c → MvPolynomial (Fin (M + 1)) K)
    (hsm_off : ∀ H : Fin (M + 1) → K, (∀ j, eval H (Δ j) ≠ 0) →
      SmoothOfRelativeDimension (2 * m + 1)
        (homogIdealSliceProj i_k (linearHomogIdeal H) ≫ (Y_k ↘ Spec (.of K))))
    (hy : Nonempty Y_k) : 0 < c := by
  by_contra hc; have hsm0 := hsm_off 0 fun j ↦ (Nat.not_lt_zero j.1 ((by omega : c = 0) ▸ j.2)).elim
  obtain ⟨y₀⟩ := hy; obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((by rw [iSup_basicOpen_projSpace_eq_top]; trivial) :
      i_k y₀ ∈ ⨆ l, Proj.basicOpen (projSpaceGraded K M) (X l))
  let U := i_k ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K M) (X l)
  have hU := (Proj.isAffineOpen_basicOpen (projSpaceGraded K M) (X l)
    (X_mem_projSpaceGraded K M l) one_pos).preimage i_k
  let _ : Algebra K Γ(Y_k, U) := ((Y_k.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
  have _ := algSmoothOfSpec (2 * (m + 1)) <| by
    change SmoothOfRelativeDimension _ (Spec.map ((Y_k.baseRingToStructurePresheaf K).app (op U)))
    rw [← fromSpec_comp_over_eq_SpecMap_baseRing hU]
    simpa using smoothOfRelativeDimension_comp 0 (2 * (m + 1)) hU.fromSpec (Y_k ↘ Spec (.of K))
  obtain ⟨e0, he0⟩ := linearSlice_chart_iso i_k (0 : Fin (M + 1) → K) l U hU le_rfl
  have _ : Algebra.SmoothOfRelativeDimension (2 * m + 1) K Γ(Y_k, U) :=
    have _ : Algebra.SmoothOfRelativeDimension (2 * m + 1) K
        (Γ(Y_k, U) ⧸ Ideal.span {(0 : Γ(Y_k, U))}) := by
      rw [← show chartCoordAlgHom i_k l U le_rfl (TauCeti.dehomogenize l
          (linearFormPoly (0 : Fin (M + 1) → K))) = 0 by rw [linearFormPoly_eq]; simp]
      refine algSmoothOfSpec (2 * m + 1) ?_
      rw [show Spec.map (ofHom (algebraMap K _)) =
          e0.inv ≫ (homogIdealSliceProj i_k (linearHomogIdeal 0) ⁻¹ᵁ U).ι ≫
            homogIdealSliceProj i_k (linearHomogIdeal 0) ≫ (Y_k ↘ Spec (.of K)) by
        rw [show ofHom (algebraMap K _) = ((Y_k.baseRingToStructurePresheaf K).app (op U)) ≫
            ofHom (Ideal.Quotient.mk _) from rfl, Spec.map_comp, Iso.eq_inv_comp,
          ← Category.assoc e0.hom, he0, Category.assoc,
          ← fromSpec_comp_over_eq_SpecMap_baseRing hU, hU.isoSpec_hom_fromSpec_assoc,
          morphismRestrict_ι_assoc]]
      simpa using smoothOfRelativeDimension_comp 0 (2 * m + 1)
        (e0.inv ≫ (homogIdealSliceProj i_k (linearHomogIdeal 0) ⁻¹ᵁ U).ι) _
    Algebra.SmoothOfRelativeDimension.of_algEquiv
      ((Ideal.quotientEquivAlgOfEq K (Ideal.span_singleton_zero (α := Γ(Y_k, U)))).trans
        (AlgEquiv.quotientBot K Γ(Y_k, U)))
  have _ : Nontrivial Γ(Y_k, U) :=
    RingHom.domain_nontrivial (Ideal.Quotient.mk (hU.primeIdealOf ⟨y₀, hl⟩).asIdeal)
  obtain ⟨m_max, _⟩ := Ideal.exists_maximal Γ(Y_k, U)
  have h3 : 2 * (m + 1) = 2 * m + 1 := Nat.cast_injective <| WithBot.coe_injective <|
    (ringKrullDim_atPrime_of_smooth (K := K) (n := 2 * (m + 1)) m_max).symm.trans
      (ringKrullDim_atPrime_of_smooth (K := K) (n := 2 * m + 1) m_max)
  omega


end GlobalExistence

/-! ### Section 3: Ground Realizations and Drop-One Sharpness Counterexamples -/
section GroundAndSharpness

/-- **Drop-one sharpness for `veroneseMinDegree` in characteristics `2` and `3`**:
in characteristic `2`, `veroneseMinDegree 2 = 3` satisfies `IsLefschetzVeroneseDegree 2 3` and
`¬ 2 ∣ 3`, while degree `2` fails `IsLefschetzVeroneseDegree 2 2`; in characteristic `3`,
`veroneseMinDegree 3 = 2` succeeds while degree `1` fails. -/
theorem sharpness_veroneseMinDegree_char2_and_char3 :
    (veroneseMinDegree 2 = 3 ∧ ¬ 2 ∣ 3 ∧ IsLefschetzVeroneseDegree 2 3 ∧
      ¬ IsLefschetzVeroneseDegree 2 2) ∧
    (veroneseMinDegree 3 = 2 ∧ ¬ 3 ∣ 2 ∧ IsLefschetzVeroneseDegree 3 2 ∧
      ¬ IsLefschetzVeroneseDegree 3 1) :=
  ⟨⟨rfl, by decide, isLefschetzVeroneseDegree_veroneseMinDegree 2,
      fun h ↦ by have := h.2 rfl; omega⟩,
    ⟨by simp, by decide, by simpa using isLefschetzVeroneseDegree_veroneseMinDegree 3,
      fun h ↦ by have := h.1; omega⟩⟩

/-- **Drop-one sharpness for dual-line transversality**: for the dual conic `Δ = X₀ X₂ - X₁²` over
`ℚ`, the tangent pencil `H₀ = (1, 0, 0)`, `H_∞ = (0, 1, 0)` yields `dualLinePoly = -T²` with a
double root (`¬ IsCoprime`), whereas `H₀' = (1, 0, 1)`, `H_∞ = (0, 1, 0)` yields `1 - T²`, which
is coprime to its derivative `-2 T`. -/
theorem sharpness_nonTransverse_dualLine_fails_isCoprime :
    let Δ : MvPolynomial (Fin 3) ℚ := X 0 * X 2 - X 1 ^ 2
    let H₀ : Fin 3 → ℚ := ![1, 0, 0]; let H₀' : Fin 3 → ℚ := ![1, 0, 1]
    let H_inf : Fin 3 → ℚ := ![0, 1, 0]
    ¬ IsCoprime (dualLinePoly H₀ H_inf Δ) (dualLinePoly H₀ H_inf Δ).derivative ∧
      IsCoprime (dualLinePoly H₀' H_inf Δ) (dualLinePoly H₀' H_inf Δ).derivative := by
  dsimp only
  rw [show dualLinePoly (![1, 0, 0] : Fin 3 → ℚ) ![0, 1, 0] (X 0 * X 2 - X 1 ^ 2) =
        -(Polynomial.X ^ 2) by change aeval _ _ = _; simp,
      show dualLinePoly (![1, 0, 1] : Fin 3 → ℚ) ![0, 1, 0] (X 0 * X 2 - X 1 ^ 2) =
        1 - Polynomial.X ^ 2 by change aeval _ _ = _; simp]
  refine ⟨fun ⟨u, v, huv⟩ ↦ by have h0 := congrArg (Polynomial.eval 0) huv; simp at h0,
    ⟨1, -(Polynomial.C (1 / 2 : ℚ) * Polynomial.X), ?_⟩⟩
  rw [Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X_pow]
  rw [show -(Polynomial.C (1 / 2 : ℚ) * Polynomial.X) *
      (0 - Polynomial.C ((2 : ℕ) : ℚ) * Polynomial.X ^ (2 - 1)) = Polynomial.X ^ 2 by
    norm_num; rw [show Polynomial.C (1 / 2 : ℚ) * Polynomial.X * (Polynomial.C 2 * Polynomial.X) =
      Polynomial.C ((1 / 2 : ℚ) * 2) * Polynomial.X ^ 2 by rw [map_mul]; ring]; norm_num]; ring

/-- **Ground char-`2` even-dimension ODP Hessian witness**: over `ZMod 2`, `X₀ X₁` has invertible
`2 × 2` Hessian (`det = 1 ≠ 0`), whereas every `1 × 1` quadratic form `c X₀²` has vanishing second
derivative `2 c = 0` in characteristic `2`. -/
theorem ground_char2_evenDim_odp_hessian_det :
    (Matrix.of fun r s : Fin 2 ↦ eval (0 : Fin 2 → ZMod 2)
      (pderiv r (pderiv s (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 2))))).det ≠ 0 ∧
    ∀ c : ZMod 2, eval (0 : Fin 1 → ZMod 2) (pderiv (0 : Fin 1)
      (pderiv (0 : Fin 1) (C c * X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 2)))) = 0 := by
  refine ⟨by rw [show (Matrix.of fun r s : Fin 2 ↦ eval (0 : Fin 2 → ZMod 2)
        (pderiv r (pderiv s (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 2))))) = !![0, 1; 1, 0] by
      ext r s; fin_cases r <;> fin_cases s <;> simp [Derivation.leibniz, pderiv_X],
      Matrix.det_fin_two]; decide, fun c ↦ by
    simp only [eval_zero, Fin.isValue, Derivation.leibniz, Derivation.leibniz_pow,
      Nat.add_one_sub_one, pow_one, pderiv_X, Pi.single_eq_same, smul_eq_mul, mul_one,
      nsmul_eq_mul, Nat.cast_ofNat, derivation_C, mul_zero, add_zero, map_mul, constantCoeff_C,
      map_add, constantCoeff_X, zero_mul, mul_eq_zero]; right; rw [map_ofNat]; rfl⟩

/-- **Ground `ℙ¹_{𝔽_2}` closed-point divisor-sum witness**: over `ZMod 2`, `ℙ¹_{𝔽_2}` achieves
exact equality `∑_{d ∣ 1} d · |U_deg d| = 3 = 2 ^ 1 + 1` when `S = ∅`, and removing `X` drops the
count to `2 ≤ 2 ^ 1 + 1`. -/
theorem ground_projLineClosedPtsDeg_zmod2 :
    (∑ d ∈ Nat.divisors 1, d * (projLineClosedPtsDeg (ZMod 2) ∅ d).card) = 2 ^ 1 + 1 ∧
    (∑ d ∈ Nat.divisors 1, d * (projLineClosedPtsDeg (ZMod 2) {some Polynomial.X} d).card) = 2 := by
  have h1 : monicIrredFinset (ZMod 2) 1 = {Polynomial.X, Polynomial.X + 1} := by
    ext f; rw [mem_monicIrredFinset_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hm, hd, _⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ ⟨Polynomial.monic_X,
      Polynomial.natDegree_X, Polynomial.irreducible_X⟩) (fun h ↦ h ▸ ⟨Polynomial.monic_X_add_C 1,
      Polynomial.natDegree_X_add_C 1,
      Polynomial.irreducible_of_degree_eq_one (Polynomial.degree_X_add_C 1)⟩)⟩
    have hf := Polynomial.eq_X_add_C_of_degree_eq_one
      (by rw [Polynomial.degree_eq_natDegree hm.ne_zero, hd]; rfl)
    rw [hm.leadingCoeff, Polynomial.C_1, one_mul] at hf
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (f.coeff 0) with h0 | h1'
    exacts [Or.inl (by rw [hf, h0, map_zero, add_zero]), Or.inr (by rw [hf, h1', map_one])]
  have hne : (Polynomial.X : Polynomial (ZMod 2)) ≠ Polynomial.X + 1 := fun h ↦ by
    have := congrArg (Polynomial.eval 0) h; simp at this
  rw [show Nat.divisors 1 = {1} by decide, Finset.sum_singleton, Finset.sum_singleton, one_mul,
    one_mul, projLineClosedPtsDeg_one, projLineClosedPtsDeg_one, h1, Finset.sdiff_empty,
    Finset.image_insert, Finset.image_singleton]
  exact ⟨by rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem
      (by simp [hne]), Finset.card_singleton]; norm_num,
    by rw [show ({none, some Polynomial.X, some (Polynomial.X + 1)} :
        Finset (Option (Polynomial (ZMod 2)))) \ {some Polynomial.X} =
        {none, some (Polynomial.X + 1)} by aesop,
      Finset.card_insert_of_notMem (by simp), Finset.card_singleton]⟩

end GroundAndSharpness

end PaperLib.AlgebraicGeometry.Cohomology.Etale
