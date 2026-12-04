/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.LefschetzPencilBase
public import PaperLib.RingTheory.ReesAlgebra.RegularSequence
public import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.Blowup.BaseChange
import TauCeti.AlgebraicGeometry.Blowup.UniversalProperty
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.Hypersurface
import TauCeti.RingTheory.Smooth.Regular

/-!
# Regular Koszul Blow-Up, Pencil Projection, and Exceptional Divisor

Regular Koszul presentation of the blow-up `Bl_W(Y) → ℙ¹_R` along a smooth codimension-`2` axis
`W = Y ∩ V₊(H_inf) ∩ V₊(H₀)` with smooth fiber `Y_t = Y ∩ V₊(H_inf)`, together with smoothness of
`Bl_W(Y)` and the exceptional Cartier divisor `W ×_R ℙ¹_R ↪ Bl_W(Y)` (*SGA 7 II*, Exposé XVII, §2)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial Opposite
open TopologicalSpace IsLocalRing HomogeneousLocalization PaperLib
open CommRingCat (ofHom)
open TauCeti (dehomogenize)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open scoped BigOperators TensorProduct

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Regular Koszul Blow-Up, Pencil Projection, and Exceptional Divisor -/
section KoszulBlowup

private lemma isMaximal_map_mk_loc {A : Type} [CommRing A] {a : A} {m : Ideal A} [m.IsMaximal]
    (ham : a ∈ m) : (m.map (Ideal.Quotient.mk (Ideal.span {a}))).IsMaximal := by
  let _ : Field (A ⧸ m) := Ideal.Quotient.field m
  let e := DoubleQuot.quotQuotEquivQuotOfLE ((Ideal.span_singleton_le_iff_mem m).mpr ham)
  exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr
    ⟨⟨0, 1, fun h ↦ zero_ne_one (α := A ⧸ m) (by simpa using congrArg e h)⟩, mul_comm, fun {x} hx ↦
      ⟨e.symm (e x)⁻¹, by
        apply e.injective; rw [map_mul, e.apply_symm_apply, map_one,
          mul_inv_cancel₀ fun h0 ↦ hx (e.injective (h0.trans (map_zero e).symm))]⟩⟩

private lemma localHom_map_maximalIdeal_sq {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S]
    [IsLocalRing S] (f : R →+* S) [IsLocalHom f] :
    (maximalIdeal R ^ 2).map f ≤ maximalIdeal S ^ 2 := by
  have h1 : (maximalIdeal R).map f ≤ maximalIdeal S := Ideal.map_le_iff_le_comap.mpr fun z hz ↦
    (mem_maximalIdeal _).mpr fun hu ↦ (mem_maximalIdeal _).mp hz (IsLocalHom.map_nonunit z hu)
  rw [Ideal.map_pow, sq, sq]; exact Ideal.mul_mono h1 h1

private lemma idealSheaf_ker_of_chart_iso {Y Z : Scheme.{0}} (j : Z ⟶ Y) [IsClosedImmersion j]
    (U : Y.Opens) (hU : IsAffineOpen U) (J : Ideal Γ(Y, U))
    (e : (j ⁻¹ᵁ U : Scheme.{0}) ≅ Spec (.of (Γ(Y, U) ⧸ J)))
    (he : e.hom ≫ Spec.map (ofHom (Ideal.Quotient.mk J)) = (j ∣_ U) ≫ hU.isoSpec.hom) :
    j.ker.ideal ⟨U, hU⟩ = J := by
  have hUZ : IsAffineOpen (j ⁻¹ᵁ U) := hU.preimage j
  let eZ : CommRingCat.of (Γ(Y, U) ⧸ J) ≅ Γ(Z, j ⁻¹ᵁ U) :=
    (Scheme.Spec.preimageIso (hUZ.isoSpec.symm ≪≫ e)).unop
  have heZ : ofHom (Ideal.Quotient.mk J) ≫ eZ.hom = j.app U := Spec.map_inj.mp <| by
    have h1 : Spec.map eZ.hom = hUZ.isoSpec.inv ≫ e.hom :=
      Scheme.Spec.map_preimage (hUZ.isoSpec.symm ≪≫ e).hom
    rw [Spec.map_comp, h1, Category.assoc, he, Iso.inv_comp_eq, hUZ.isoSpec_hom, hU.isoSpec_hom]
    exact (Scheme.Opens.toSpecΓ_naturality j U).symm
  rw [Scheme.Hom.ker_apply]; ext x; change (j.app U).hom x = 0 ↔ x ∈ J
  rw [← heZ, CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]
  change eZ.commRingCatIsoToRingEquiv (Ideal.Quotient.mk J x) = 0 ↔ x ∈ J
  rw [map_eq_zero_iff _ eZ.commRingCatIsoToRingEquiv.injective, Ideal.Quotient.eq_zero_iff_mem]

/-- Homogeneous Koszul ideal `(b X₀ - a X₁)` in `B[X₀, X₁]`. -/
@[expose] def koszulHomogIdeal {B : Type} [CommRing B] (a b : B) :
    HomogeneousIdeal (homogeneousSubmodule (Fin 2) B) :=
  ⟨Ideal.span {reesAlgebra.koszulLinearForm a b},
    Ideal.isHomogeneous_span_singleton _ ⟨1, (mem_homogeneousSubmodule 1 _).mpr
      (reesAlgebra.koszulLinearForm_isHomogeneous a b)⟩⟩

private def pairEvalGraded {B : Type} [CommRing B] (a b : B) :
    homogeneousSubmodule (Fin 2) B →+*ᵍ reesAlgebra.grade (Ideal.span ({a, b} : Set B)) where
  toRingHom := (reesAlgebra.pairEval a b).toRingHom
  map_mem {_ _} hP := by
    change reesAlgebra.pairEval a b _ ∈ _; rw [reesAlgebra.pairEval_def]
    exact reesAlgebra.mvPolynomialEval_mem_grade_of_isHomogeneous _ _
      ((mem_homogeneousSubmodule _ _).mp hP)

private lemma projKoszulIsoRees_spec {B : Type} [CommRing B] (a b : B)
    (ha : Function.Injective (a * · : B → B))
    (hb : Function.Injective ((Ideal.Quotient.mk (Ideal.span {a}) b * ·) :
      B ⧸ Ideal.span {a} → B ⧸ Ideal.span {a})) :
    ∃ e : Proj (koszulHomogIdeal a b).quotientGrading ≅
        Proj (reesAlgebra.grade (Ideal.span ({a, b} : Set B))),
      e.hom ≫ Proj.toSpecCoeff (reesAlgebra.grade (Ideal.span ({a, b} : Set B))) =
        Proj.toSpecCoeff (koszulHomogIdeal a b).quotientGrading ∧
      e.hom ≫ Proj.map (pairEvalGraded a b)
          (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (reesAlgebra.pairEval_surjective a b))
        = homogClosedInclRing (koszulHomogIdeal a b) := by
  let I_k := koszulHomogIdeal a b
  let e0 : (MvPolynomial (Fin 2) B ⧸ I_k.toIdeal) ≃ₐ[B]
      reesAlgebra (Ideal.span ({a, b} : Set B)) :=
    (Ideal.quotientEquivAlgOfEq B rfl).trans (reesAlgebra.quotientKoszulEquiv ha hb)
  have he0_mk (P : MvPolynomial (Fin 2) B) :
      e0 (Ideal.Quotient.mk I_k.toIdeal P) = reesAlgebra.pairEval a b P :=
    reesAlgebra.quotientKoszulEquiv_mk ha hb P
  have hfwd : ∀ {d} {x}, x ∈ I_k.quotientGrading d →
      e0 x ∈ reesAlgebra.grade (Ideal.span ({a, b} : Set B)) d := fun {_ _} hx ↦ by
    obtain ⟨P, hP, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    rw [he0_mk P]; exact (pairEvalGraded a b).map_mem hP
  have hbwd : ∀ {d} {y}, y ∈ reesAlgebra.grade (Ideal.span ({a, b} : Set B)) d →
      e0.symm y ∈ I_k.quotientGrading d := fun {d y} hy ↦ by
    obtain ⟨P, hP⟩ := reesAlgebra.pairEval_surjective a b y
    let Pd := MvPolynomial.homogeneousComponent d P
    have hPd_eq : reesAlgebra.pairEval a b Pd = y := by
      apply Subtype.ext; ext k
      have hsum : (y : Polynomial B) = ∑ i ∈ Finset.range (P.totalDegree + 1),
          (reesAlgebra.pairEval a b (MvPolynomial.homogeneousComponent i P) : Polynomial B) := by
        rw [← AddSubmonoidClass.coe_finsetSum, ← map_sum, MvPolynomial.sum_homogeneousComponent, hP]
      have hmem_k (i : ℕ) : (reesAlgebra.pairEval a b (MvPolynomial.homogeneousComponent i P) :
          Polynomial B) = Polynomial.monomial i (aeval (reesAlgebra.pairGenerator a b)
            (MvPolynomial.homogeneousComponent i P)) := by
        rw [reesAlgebra.pairEval_def]
        exact reesAlgebra.coe_mvPolynomialEval_of_isHomogeneous _ _
          (MvPolynomial.homogeneousComponent_isHomogeneous i P)
      rw [hmem_k d]
      by_cases hkd : k = d
      · subst hkd; rw [Polynomial.coeff_monomial_same]
        have hlc := congrArg (Polynomial.lcoeff B k) hsum; rw [map_sum] at hlc
        by_cases hlt : k < P.totalDegree + 1
        · rw [Finset.sum_eq_single k (fun i _ hik ↦ by
              simp [Polynomial.lcoeff_apply, hmem_k i, Polynomial.coeff_monomial, hik.symm])
            (fun h ↦ (h (Finset.mem_range.mpr hlt)).elim)] at hlc
          simpa [Polynomial.lcoeff_apply, hmem_k k] using hlc.symm
        · rw [Finset.sum_eq_zero fun i hi ↦ by
              have hik : i ≠ k := by have := Finset.mem_range.mp hi; omega
              simp [Polynomial.lcoeff_apply, hmem_k i, Polynomial.coeff_monomial, hik.symm]] at hlc
          simpa [Pd, MvPolynomial.homogeneousComponent_eq_zero k P (by omega),
            Polynomial.lcoeff_apply] using hlc.symm
      · obtain ⟨r, -, hr⟩ := reesAlgebra.mem_grade_iff.mp hy
        rw [Polynomial.coeff_monomial_of_ne _ hkd, ← hr, Polynomial.coeff_monomial_of_ne _ hkd]
    have hsymm : e0.symm y = Ideal.Quotient.mk I_k.toIdeal Pd :=
      e0.injective (by rw [e0.apply_symm_apply, he0_mk Pd, hPd_eq])
    rw [hsymm]; exact (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mpr
      ⟨Pd, (mem_homogeneousSubmodule d Pd).mpr
        (MvPolynomial.homogeneousComponent_isHomogeneous d P), rfl⟩
  let f1 : reesAlgebra.grade (Ideal.span ({a, b} : Set B)) →+*ᵍ I_k.quotientGrading :=
    ⟨e0.symm.toRingHom, hbwd⟩
  let f2 : I_k.quotientGrading →+*ᵍ reesAlgebra.grade (Ideal.span ({a, b} : Set B)) :=
    ⟨e0.toRingHom, hfwd⟩
  have h12 : ∀ x, f1 (f2 x) = x := e0.symm_apply_apply
  have h21 : ∀ y, f2 (f1 y) = y := e0.apply_symm_apply
  refine ⟨Proj.mapIso f1 f2 h12 h21, ?_, ?_⟩
  · change (Proj.mapIso f1 f2 h12 h21).hom ≫ _ = _; rw [Proj.mapIso_hom]
    exact Proj.map_toSpecCoeff _ _ _ fun r ↦ Subtype.ext (e0.symm.commutes r)
  · change (Proj.mapIso f1 f2 h12 h21).hom ≫ _ = _; rw [Proj.mapIso_hom, ← Proj.map_comp]
    congr 1; ext P; change e0.symm (reesAlgebra.pairEval a b P) = Ideal.Quotient.mk I_k.toIdeal P
    rw [← he0_mk P, e0.symm_apply_apply]

private lemma proj_map_eq_of_unit_rescaling {R B S : Type} [CommRing R] [CommRing B] [CommRing S]
    [Algebra B S] (ℬ : ℕ → Submodule B S) [GradedAlgebra ℬ]
    (f g : homogeneousSubmodule (Fin 2) R →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant _).map f)
    (hg : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant _).map g)
    (u : Bˣ) (hu : ∀ (d : ℕ) (P : MvPolynomial (Fin 2) R),
      P ∈ homogeneousSubmodule (Fin 2) R d → f P = algebraMap B S (u : B) ^ d * g P) :
    Proj.map f hf = Proj.map g hg := by
  have hcov : ⨆ j : Fin 2, Proj.basicOpen ℬ (g (X j)) = ⊤ := by
    have h2 := congrArg ((Proj.map g hg) ⁻¹ᵁ ·) (iSup_basicOpen_projSpace_eq_top R 1)
    rw [Scheme.Hom.preimage_iSup] at h2; simpa [Proj.map_preimage_basicOpen] using h2
  refine (Scheme.Cover.mkOfCovers (Fin 2) (fun j ↦ (Proj.basicOpen ℬ (g (X j)) : Scheme.{0}))
    (fun j ↦ (Proj.basicOpen ℬ (g (X j))).ι) fun x ↦
      let ⟨j, hj⟩ := Opens.mem_iSup.mp (hcov.ge (Set.mem_univ x)); ⟨j, ⟨x, hj⟩, rfl⟩).hom_ext _ _
    fun j₀ ↦ ?_
  let j : Fin 2 := j₀
  let bG := Proj.basicOpenIsoSpec ℬ (g (X j)) (g.map_mem (X_mem_projSpaceGraded R 1 j)) one_pos
  refine (cancel_epi bG.inv).mp ?_
  change (bG.inv ≫ (Proj.basicOpen ℬ (g (X j))).ι) ≫ Proj.map f hf =
    (bG.inv ≫ (Proj.basicOpen ℬ (g (X j))).ι) ≫ Proj.map g hg
  rw [Proj.basicOpenIsoSpec_inv_ι]
  have hgx : g (X j) = f (X j) * algebraMap B S ((u⁻¹ : Bˣ) : B) := by
    rw [show f (X j) = algebraMap B S (u : B) * g (X j) by
        simpa using hu 1 (X j) (X_mem_projSpaceGraded R 1 j),
      mul_comm (algebraMap B S (u : B)), mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  have huinv_deg : algebraMap B S ((u⁻¹ : Bˣ) : B) ∈ ℬ 0 := by
    simpa [Algebra.algebraMap_eq_smul_one] using
      Submodule.smul_mem (ℬ 0) ((u⁻¹ : Bˣ) : B) (SetLike.one_mem_graded (A := ℬ))
  have haway_eq : Spec.map (ofHom (awayMap ℬ huinv_deg hgx)) ≫
        Proj.awayι ℬ (f (X j)) (f.map_mem (X_mem_projSpaceGraded R 1 j)) one_pos =
      Proj.awayι ℬ (g (X j)) (g.map_mem (X_mem_projSpaceGraded R 1 j)) one_pos :=
    Proj.SpecMap_awayMap_awayι (𝒜 := ℬ) (f_deg := f.map_mem (X_mem_projSpaceGraded R 1 j))
      (hm := one_pos) (g_deg := huinv_deg) (hx := hgx)
  conv_lhs => rw [← haway_eq]
  rw [Category.assoc, Proj.awayι_comp_map f hf one_pos (X j) (X_mem_projSpaceGraded R 1 j),
    Proj.awayι_comp_map g hg one_pos (X j) (X_mem_projSpaceGraded R 1 j),
    ← Category.assoc, ← Spec.map_comp]
  congr 2; apply CommRingCat.hom_ext; ext z
  obtain ⟨m, P, hP, rfl⟩ := Away.mk_surjective
    (homogeneousSubmodule (Fin 2) R) (X_mem_projSpaceGraded R 1 j) z
  refine congrArg HomogeneousLocalization.val ?_
  change awayMap ℬ huinv_deg hgx (Away.map f (X j) _) = Away.map g (X j) _
  rw [Away.map_mk, Away.map_mk, awayMap_mk]; congr 1
  rw [hu m P (by simpa using hP), mul_comm (algebraMap B S (u : B) ^ m), mul_assoc,
    ← mul_pow, ← map_mul, Units.mul_inv, map_one, one_pow, mul_one]

private lemma axisIdeal_chart_and_regular {R : CommRingCat.{0}} {M d : ℕ} {Y : Over (Spec R)}
    (i_Y : Y.left ⟶ Proj (projSpaceGraded R M)) [IsClosedImmersion i_Y]
    [SmoothOfRelativeDimension (d + 2) Y.hom] (H₀ H_inf : Fin (M + 1) → R)
    [SmoothOfRelativeDimension (d + 1) (hyperplaneSliceProj i_Y H_inf ≫ Y.hom)]
    [SmoothOfRelativeDimension d
      (hyperplaneSliceProj (hyperplaneSliceProj i_Y H_inf ≫ i_Y) H₀ ≫
        hyperplaneSliceProj i_Y H_inf ≫ Y.hom)]
    (l : Fin (M + 1)) :
    let U_l : Y.left.Opens := i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded R M) (X l)
    let hU_l : IsAffineOpen U_l :=
      (Proj.isAffineOpen_basicOpen (projSpaceGraded R M) (X l)
        (X_mem_projSpaceGraded R M l) one_pos).preimage i_Y
    let B := Γ(Y.left, U_l)
    let _ : Algebra R B := ((Scheme.ΓSpecIso R).inv ≫ Y.hom.appLE ⊤ U_l le_top).hom.toAlgebra
    let f_inf : B := ringChartCoordHom i_Y l U_l le_rfl (dehomogenize l (linearFormPoly H_inf))
    let f₀ : B := ringChartCoordHom i_Y l U_l le_rfl (dehomogenize l (linearFormPoly H₀))
    let j_W := hyperplaneSliceProj (hyperplaneSliceProj i_Y H_inf ≫ i_Y) H₀ ≫
      hyperplaneSliceProj i_Y H_inf
    have _ : IsClosedImmersion j_W := inferInstance
    j_W.ker.ideal ⟨U_l, hU_l⟩ = Ideal.span ({f_inf, f₀} : Set B) ∧
      (∃ eW : (j_W ⁻¹ᵁ U_l : Scheme.{0}) ≅ Spec (.of (B ⧸ Ideal.span ({f_inf, f₀} : Set B))),
        eW.hom ≫ Spec.map (ofHom (Ideal.Quotient.mk _)) = (j_W ∣_ U_l) ≫ hU_l.isoSpec.hom) ∧
      IsSMulRegular B f_inf ∧
      IsSMulRegular (B ⧸ Ideal.span {f_inf}) (Ideal.Quotient.mk (Ideal.span {f_inf}) f₀) ∧
      Algebra.SmoothOfRelativeDimension (d + 2) R B ∧
      Algebra.SmoothOfRelativeDimension (d + 1) R (B ⧸ Ideal.span {f_inf}) ∧
      Algebra.SmoothOfRelativeDimension d R (B ⧸ Ideal.span ({f_inf, f₀} : Set B)) := by
  let U_l : Y.left.Opens := i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded R M) (X l)
  have hU_l : IsAffineOpen U_l :=
    (Proj.isAffineOpen_basicOpen (projSpaceGraded R M) (X l)
      (X_mem_projSpaceGraded R M l) one_pos).preimage i_Y
  let B := Γ(Y.left, U_l); let φ_B : R ⟶ B := (Scheme.ΓSpecIso R).inv ≫ Y.hom.appLE ⊤ U_l le_top
  let _ : Algebra R B := φ_B.hom.toAlgebra
  let f_inf : B := ringChartCoordHom i_Y l U_l le_rfl (dehomogenize l (linearFormPoly H_inf))
  let f₀ : B := ringChartCoordHom i_Y l U_l le_rfl (dehomogenize l (linearFormPoly H₀))
  let j_t := hyperplaneSliceProj i_Y H_inf; let j_0 := hyperplaneSliceProj (j_t ≫ i_Y) H₀
  let j_W := j_0 ≫ j_t; have hU_spec : hU_l.fromSpec ≫ Y.hom = Spec.map φ_B :=
    fromSpec_comp_eq_SpecMap Y.hom hU_l
  obtain ⟨et0, het0⟩ := homogSliceRing_chart_iso i_Y (linearHomogIdeal H_inf) l U_l hU_l le_rfl
  have hJ_inf : ((linearHomogIdeal H_inf).toIdeal.map (dehomogenize l)).map
      (ringChartCoordHom i_Y l U_l le_rfl) = Ideal.span {f_inf} := by
    rw [linearHomogIdeal_toIdeal, Ideal.map_span, Set.image_singleton, Ideal.map_span,
      Set.image_singleton]
  let et : (j_t ⁻¹ᵁ U_l : Scheme.{0}) ≅ Spec (.of (B ⧸ Ideal.span {f_inf})) :=
    et0 ≪≫ Scheme.Spec.mapIso
      (Ideal.quotientEquivAlgOfEq B hJ_inf.symm).toRingEquiv.toCommRingCatIso.op
  have het : et.hom ≫ Spec.map (ofHom (Ideal.Quotient.mk (Ideal.span {f_inf}))) =
      (j_t ∣_ U_l) ≫ hU_l.isoSpec.hom := by
    dsimp only [et]; rw [Iso.trans_hom, Category.assoc]
    exact (congrArg (et0.hom ≫ ·) (by
      change Spec.map _ ≫ Spec.map _ = _; rw [← Spec.map_comp]; congr 1)).trans het0
  let U_tl : (hyperplaneSlice i_Y H_inf).Opens := j_t ⁻¹ᵁ U_l
  have hU_tl : IsAffineOpen U_tl := hU_l.preimage j_t
  have hU_tl_le : U_tl ≤ (j_t ≫ i_Y) ⁻¹ᵁ Proj.basicOpen (projSpaceGraded R M) (X l) := le_rfl
  obtain ⟨ew0, hew0⟩ :=
    homogSliceRing_chart_iso (j_t ≫ i_Y) (linearHomogIdeal H₀) l U_tl hU_tl hU_tl_le
  let eRing_t : CommRingCat.of (B ⧸ Ideal.span {f_inf}) ≅ Γ(hyperplaneSlice i_Y H_inf, U_tl) :=
    (Scheme.Spec.preimageIso (hU_tl.isoSpec.symm ≪≫ et)).unop
  have heRing_t_spec : Spec.map eRing_t.hom = hU_tl.isoSpec.inv ≫ et.hom :=
    Scheme.Spec.map_preimage (hU_tl.isoSpec.symm ≪≫ et).hom
  have hcoord_t (p : MvPolynomial (Fin M) R) : ringChartCoordHom (j_t ≫ i_Y) l U_tl hU_tl_le p =
      eRing_t.hom.hom (Ideal.Quotient.mk (Ideal.span {f_inf})
        (ringChartCoordHom i_Y l U_l le_rfl p)) := by
    have hres : (j_t ≫ i_Y).resLE (Proj.basicOpen (projSpaceGraded R M) (X l)) U_tl hU_tl_le =
        (j_t ∣_ U_l) ≫ i_Y.resLE (Proj.basicOpen (projSpaceGraded R M) (X l)) U_l le_rfl :=
      (cancel_mono (Proj.basicOpen (projSpaceGraded R M) (X l)).ι).mp <| by
        rw [Category.assoc, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι,
          morphismRestrict_ι_assoc]
    have hspec : hU_tl.isoSpec.hom ≫
          Spec.map (ofHom (ringChartCoordHom (j_t ≫ i_Y) l U_tl hU_tl_le)) =
        hU_tl.isoSpec.hom ≫ Spec.map (ofHom (ringChartCoordHom i_Y l U_l le_rfl) ≫
          ofHom (Ideal.Quotient.mk (Ideal.span {f_inf})) ≫ eRing_t.hom) := by
      conv_lhs =>
        rw [hU_tl.isoSpec_hom, toSpecΓ_comp_SpecMap_ringChartCoordHom, hres, Category.assoc,
          ← toSpecΓ_comp_SpecMap_ringChartCoordHom, ← hU_l.isoSpec_hom, ← Category.assoc, ← het]
      rw [Spec.map_comp, Spec.map_comp, ← Category.assoc, ← Category.assoc, heRing_t_spec,
        Iso.hom_inv_id_assoc]
    exact ConcreteCategory.congr_hom (Spec.map_inj.mp ((cancel_epi hU_tl.isoSpec.hom).mp hspec)) p
  let f₀_bar : B ⧸ Ideal.span {f_inf} := Ideal.Quotient.mk (Ideal.span {f_inf}) f₀
  have hJ_0 : ((linearHomogIdeal H₀).toIdeal.map (dehomogenize l)).map
      (ringChartCoordHom (j_t ≫ i_Y) l U_tl hU_tl_le) =
      (Ideal.span {f₀_bar}).map eRing_t.hom.hom := by
    rw [linearHomogIdeal_toIdeal, Ideal.map_span, Set.image_singleton, Ideal.map_span,
      Set.image_singleton, Ideal.map_span, Set.image_singleton, hcoord_t]
  let eQuot2 : ((B ⧸ Ideal.span {f_inf}) ⧸ Ideal.span {f₀_bar}) ≃+*
      (B ⧸ Ideal.span ({f_inf, f₀} : Set B)) :=
    (Ideal.quotientEquivAlgOfEq B (show Ideal.span {f₀_bar} =
        (Ideal.span {f₀}).map (Ideal.Quotient.mk (Ideal.span {f_inf})) by
          rw [Ideal.map_span, Set.image_singleton])).toRingEquiv.trans <|
      (DoubleQuot.quotQuotEquivQuotSup (Ideal.span {f_inf}) (Ideal.span {f₀})).trans <|
        Ideal.quotEquivOfEq (by rw [← Ideal.span_union, Set.singleton_union])
  let e_t := eRing_t.symm.commRingCatIsoToRingEquiv
  let eRing_W : (Γ(hyperplaneSlice i_Y H_inf, U_tl) ⧸
        ((linearHomogIdeal H₀).toIdeal.map (dehomogenize l)).map
          (ringChartCoordHom (j_t ≫ i_Y) l U_tl hU_tl_le)) ≃+*
      (B ⧸ Ideal.span ({f_inf, f₀} : Set B)) :=
    (Ideal.quotEquivOfEq hJ_0).trans <| (Ideal.quotientEquiv _ _ e_t (by
      rw [Ideal.map_map, show RingHom.comp (e_t : _ →+* _) eRing_t.hom.hom = RingHom.id _ from
        RingHom.ext fun x ↦ eRing_t.commRingCatIsoToRingEquiv.symm_apply_apply x,
        Ideal.map_id])).trans eQuot2
  let eW : (j_W ⁻¹ᵁ U_l : Scheme.{0}) ≅ Spec (.of (B ⧸ Ideal.span ({f_inf, f₀} : Set B))) :=
    ew0 ≪≫ Scheme.Spec.mapIso eRing_W.symm.toCommRingCatIso.op
  have heW : eW.hom ≫ Spec.map (ofHom (Ideal.Quotient.mk _)) = (j_W ∣_ U_l) ≫ hU_l.isoSpec.hom := by
    change (ew0.hom ≫ (Scheme.Spec.mapIso eRing_W.symm.toCommRingCatIso.op).hom) ≫ _ = _
    rw [Category.assoc]
    have h1 : (Scheme.Spec.mapIso eRing_W.symm.toCommRingCatIso.op).hom ≫
          Spec.map (ofHom (Ideal.Quotient.mk (Ideal.span ({f_inf, f₀} : Set B)))) =
        Spec.map (ofHom (Ideal.Quotient.mk _)) ≫ Spec.map eRing_t.hom ≫
          Spec.map (ofHom (Ideal.Quotient.mk (Ideal.span {f_inf}))) := by
      change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _ ≫ Spec.map _
      rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]; apply congrArg Spec.map
      apply CommRingCat.hom_ext; ext b
      change eRing_W.symm (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (eRing_t.hom.hom _)
      apply eRing_W.injective; rw [eRing_W.apply_symm_apply]
      dsimp only [eRing_W, eQuot2, RingEquiv.trans_apply, e_t]
      rw [Ideal.quotEquivOfEq_mk, Ideal.quotientEquiv_mk,
        show eRing_t.symm.commRingCatIsoToRingEquiv (eRing_t.hom.hom
          ((ofHom (Ideal.Quotient.mk (Ideal.span {f_inf}))).hom' b)) =
          Ideal.Quotient.mk (Ideal.span {f_inf}) b from
          eRing_t.commRingCatIsoToRingEquiv.symm_apply_apply _]; rfl
    rw [h1, ← Category.assoc ew0.hom, hew0, Category.assoc, ← Category.assoc hU_tl.isoSpec.hom,
      heRing_t_spec, Iso.hom_inv_id_assoc, het, ← Category.assoc]
    exact congrArg (· ≫ hU_l.isoSpec.hom) ((cancel_mono U_l.ι).mp <| by
      rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, morphismRestrict_ι, Category.assoc]
      exact (morphismRestrict_ι j_W U_l).symm)
  have hsm_of_chart {Z : Scheme.{0}} {k : ℕ} (jZ : Z ⟶ Y.left)
      [SmoothOfRelativeDimension k (jZ ≫ Y.hom)] (J : Ideal B)
      (eZ : (jZ ⁻¹ᵁ U_l : Scheme.{0}) ≅ Spec (.of (B ⧸ J)))
      (heZ : eZ.hom ≫ Spec.map (ofHom (Ideal.Quotient.mk J)) = (jZ ∣_ U_l) ≫ hU_l.isoSpec.hom) :
      Algebra.SmoothOfRelativeDimension k R (B ⧸ J) := by
    have hinv : eZ.inv ≫ (jZ ∣_ U_l) =
        Spec.map (ofHom (Ideal.Quotient.mk J)) ≫ hU_l.isoSpec.inv := by
      have h1 := (Iso.inv_comp_eq eZ).mpr heZ.symm; rwa [← Category.assoc, ← Iso.eq_comp_inv] at h1
    refine algSmoothOfSpec k ?_
    rw [show Spec.map (ofHom (algebraMap R (B ⧸ J))) = (eZ.inv ≫ (jZ ⁻¹ᵁ U_l).ι) ≫ (jZ ≫ Y.hom) by
      rw [Category.assoc, ← morphismRestrict_ι_assoc jZ U_l, ← Category.assoc eZ.inv, hinv,
        Category.assoc, IsAffineOpen.isoSpec_inv_ι_assoc, hU_spec, ← Spec.map_comp]; rfl]
    simpa using smoothOfRelativeDimension_comp 0 k (eZ.inv ≫ (jZ ⁻¹ᵁ U_l).ι) (jZ ≫ Y.hom)
  have hsm_B := smooth_algebra_of_isAffineOpen (d := d + 2) Y.hom hU_l
  have hsm_t := hsm_of_chart (k := d + 1) j_t _ et het
  have _ : SmoothOfRelativeDimension d (j_W ≫ Y.hom) := by
    simpa [j_W, Category.assoc] using
      (inferInstance : SmoothOfRelativeDimension d (j_0 ≫ j_t ≫ Y.hom))
  have hsm_W := hsm_of_chart (k := d) j_W _ eW heW
  have _ : Algebra.SmoothOfRelativeDimension d R ((B ⧸ Ideal.span {f_inf}) ⧸ Ideal.span {f₀_bar}) :=
    Algebra.SmoothOfRelativeDimension.of_algEquiv (({ toRingEquiv := eQuot2, commutes' _ := rfl } :
      ((B ⧸ Ideal.span {f_inf}) ⧸ Ideal.span {f₀_bar}) ≃ₐ[R]
        (B ⧸ Ideal.span ({f_inf, f₀} : Set B))).symm)
  exact ⟨idealSheaf_ker_of_chart_iso j_W U_l hU_l _ eW heW, ⟨eW, heW⟩,
    isSMulRegular_of_smoothOfRelativeDimension_quotient (R := R) (d := d + 1) f_inf,
    isSMulRegular_of_smoothOfRelativeDimension_quotient (R := R) (d := d) f₀_bar,
    hsm_B, hsm_t, hsm_W⟩

private lemma notMem_maximalIdeal_sq_of_smooth_quotient {L A : Type} [Field L] [CommRing A]
    [Algebra L A] {n : ℕ} [Algebra.SmoothOfRelativeDimension (n + 1) L A] (x : A)
    [Algebra.SmoothOfRelativeDimension n L (A ⧸ Ideal.span {x})] (m : Ideal A) [m.IsMaximal]
    (hxm : x ∈ m) :
    algebraMap A (Localization.AtPrime m) x ∉ maximalIdeal (Localization.AtPrime m) ^ 2 := by
  have _ := Algebra.SmoothOfRelativeDimension.smooth (n + 1) (R := L) (S := A)
  have _ : IsRegularRing A := TauCeti.IsRegularRing.of_smooth (R := L) (S := A)
  have _ := Algebra.SmoothOfRelativeDimension.smooth n (R := L) (S := A ⧸ Ideal.span {x})
  have _ : IsRegularRing (A ⧸ Ideal.span {x}) := TauCeti.IsRegularRing.of_smooth (R := L)
  let M : Ideal (A ⧸ Ideal.span {x}) := m.map (Ideal.Quotient.mk (Ideal.span {x}))
  have hM_comap : M.comap (Ideal.Quotient.mk (Ideal.span {x})) = m :=
    (Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective _).trans
      (sup_eq_left.mpr (by
        change RingHom.ker _ ≤ m; rw [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem]; exact hxm))
  have _ : M.IsMaximal := isMaximal_map_mk_loc hxm
  have _ := IsRegularRing.isRegularLocalRing_localization m
  have _ := IsRegularRing.isRegularLocalRing_localization M
  obtain ⟨e⟩ := locQuotientEquivAtPrime x M
  let e_loc : (Localization.AtPrime m ⧸ Ideal.span {algebraMap A (Localization.AtPrime m) x}) ≃+*
      Localization.AtPrime M :=
    (Ideal.quotientEquiv _ _ (Localization.localRingEquiv m (M.comap _) (RingEquiv.refl A)
      hM_comap.symm) (by
        rw [Ideal.map_span, Set.image_singleton]; congr 1
        exact Set.singleton_eq_singleton_iff.mpr (Localization.localRingHom_to_map m (M.comap _)
          (RingHom.id A) hM_comap.symm x).symm)).trans e.toRingEquiv
  have _ : IsRegularLocalRing (Localization.AtPrime m ⧸
      Ideal.span {algebraMap A (Localization.AtPrime m) x}) :=
    IsRegularLocalRing.of_ringEquiv e_loc.symm
  have hx0 : algebraMap A (Localization.AtPrime m) x ≠ 0 := fun h0 ↦ by
    have hsp : Ideal.span {algebraMap A (Localization.AtPrime m) x} = ⊥ :=
      (Ideal.span_singleton_eq_bot).mpr h0
    have h1 := (ringKrullDim_eq_of_ringEquiv ((RingEquiv.quotientBot _).symm.trans <|
      (Ideal.quotEquivOfEq hsp.symm).trans e_loc)).trans
      (ringKrullDim_atPrime_of_smooth (K := L) (n := n) M)
    rw [ringKrullDim_atPrime_of_smooth (K := L) (n := n + 1) m] at h1
    have := Nat.cast_injective (WithBot.coe_injective h1 : ((n + 1 : ℕ) : ℕ∞) = n); omega
  exact (TauCeti.IsRegularLocalRing.quotient_span_singleton_iff
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ m x).mpr hxm) hx0).mp inferInstance

private lemma blowup_chart_smooth_baseChange {R κ L B : Type} [CommRing R] [Field κ] [Field L]
    [IsAlgClosed L] [CommRing B] [Algebra R κ] [Algebra R L] [Algebra κ L] [IsScalarTower R κ L]
    [Algebra R B] {d : ℕ} (f_inf f₀ : B)
    [Algebra.SmoothOfRelativeDimension (d + 2) R B]
    [Algebra.SmoothOfRelativeDimension (d + 1) R (B ⧸ Ideal.span {f_inf})]
    [Algebra.SmoothOfRelativeDimension d R (B ⧸ Ideal.span ({f_inf, f₀} : Set B))] (j : Fin 2) :
    Algebra.SmoothOfRelativeDimension (d + 2) κ
      ((κ ⊗[R] MvPolynomial (Fin 1) B) ⧸
        Ideal.span {(1 : κ) ⊗ₜ[R] dehomogenize j (reesAlgebra.koszulLinearForm f_inf f₀)}) := by
  let P := MvPolynomial (Fin 1) B
  let h_j : P := dehomogenize j (reesAlgebra.koszulLinearForm f_inf f₀)
  let A := L ⊗[R] B; let a : A := (1 : L) ⊗ₜ[R] f_inf; let b : A := (1 : L) ⊗ₜ[R] f₀
  let hL : MvPolynomial (Fin 1) A := dehomogenize j (reesAlgebra.koszulLinearForm a b)
  have _ : Algebra.SmoothOfRelativeDimension (d + 2) L A := inferInstance
  have _ : Algebra.SmoothOfRelativeDimension (d + 3) L (MvPolynomial (Fin 1) A) := by
    simpa [Nat.add_comm 1 (d + 2)] using
      Algebra.SmoothOfRelativeDimension.trans (d + 2) 1 L A (MvPolynomial (Fin 1) A)
  have _ : Algebra.SmoothOfRelativeDimension (d + 1) L (A ⧸ Ideal.span {a}) :=
    Algebra.SmoothOfRelativeDimension.of_algEquiv <|
      (Algebra.TensorProduct.tensorQuotientEquiv (R := R) L B L (Ideal.span {f_inf})).trans
        (Ideal.quotientEquivAlgOfEq L (by rw [Ideal.map_span, Set.image_singleton]; rfl))
  have _ : Algebra.SmoothOfRelativeDimension d L (A ⧸ Ideal.span ({a, b} : Set A)) :=
    Algebra.SmoothOfRelativeDimension.of_algEquiv <|
      (Algebra.TensorProduct.tensorQuotientEquiv (R := R) L B L
        (Ideal.span ({f_inf, f₀} : Set B))).trans (Ideal.quotientEquivAlgOfEq L (by
          rw [Ideal.map_span, Set.image_pair]; rfl))
  have hsm_L : Algebra.SmoothOfRelativeDimension (d + 2) L
      (MvPolynomial (Fin 1) A ⧸ Ideal.span {hL}) := by
    refine smoothOfRelativeDimension_quotient_of_forall_maximal_notMem_sq hL fun M hM hMem ↦ ?_
    have _ : Algebra.Smooth L A := Algebra.SmoothOfRelativeDimension.smooth (d + 2) (R := L)
    have _ : Algebra.FiniteType L A := inferInstance
    have _ : Algebra.FiniteType L (MvPolynomial (Fin 1) A) :=
      Algebra.FiniteType.trans (S := A) inferInstance inferInstance
    obtain ⟨ev, hker⟩ := exists_algHom_ker_eq_of_isMaximal (K := L) M
    let c₀ : L := ev (X 0)
    let evA : A →ₐ[L] L := ev.comp (IsScalarTower.toAlgHom L A (MvPolynomial (Fin 1) A))
    let m : Ideal A := RingHom.ker evA.toRingHom
    have _ : m.IsMaximal := RingHom.ker_isMaximal_of_surjective evA.toRingHom fun c ↦
      ⟨algebraMap L A c, evA.commutes c⟩
    let σ : MvPolynomial (Fin 1) A →ₐ[A] A := MvPolynomial.aeval fun _ ↦ algebraMap L A c₀
    have hcomap : M = m.comap σ.toRingHom := by
      rw [← hker]; ext Q; simp only [Ideal.mem_comap, RingHom.mem_ker, m, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom]
      suffices h : evA (σ Q) = ev Q by rw [h]
      induction Q using MvPolynomial.induction_on' with
      | monomial s r =>
        rw [monomial_eq, map_mul, map_mul, map_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_one, map_pow, map_pow, map_pow, aeval_C, aeval_X, evA.commutes]
        simp [evA, c₀]
      | add Q₁ Q₂ h₁ h₂ => simp [h₁, h₂]
    let σ_loc := Localization.localRingHom M m σ.toRingHom hcomap
    have _ : IsLocalHom σ_loc := Localization.isLocalHom_localRingHom M m σ.toRingHom hcomap
    have hloc_sq (h : MvPolynomial (Fin 1) A)
        (hsq : algebraMap _ (Localization.AtPrime M) h ∈
          maximalIdeal (Localization.AtPrime M) ^ 2) :
        algebraMap A (Localization.AtPrime m) (σ h) ∈
          maximalIdeal (Localization.AtPrime m) ^ 2 := by
      simpa [σ_loc, Localization.localRingHom_to_map] using
        localHom_map_maximalIdeal_sq σ_loc (Ideal.mem_map_of_mem σ_loc hsq)
    have hab_step (ha_m : a ∈ m) (hb_m : b ∈ m) :
        algebraMap A (Localization.AtPrime m) b ∉
          maximalIdeal (Localization.AtPrime m) ^ 2 +
            Ideal.span {algebraMap A (Localization.AtPrime m) a} := by
      let A₁ := A ⧸ Ideal.span {a}; let b₁ : A₁ := Ideal.Quotient.mk (Ideal.span {a}) b
      let eQ : (A₁ ⧸ Ideal.span {b₁}) ≃ₐ[L] (A ⧸ Ideal.span ({a, b} : Set A)) :=
        { toRingEquiv :=
            (Ideal.quotientEquivAlgOfEq A (show Ideal.span {b₁} =
                (Ideal.span {b}).map (Ideal.Quotient.mk (Ideal.span {a})) by
                  rw [Ideal.map_span, Set.image_singleton])).toRingEquiv.trans <|
              (DoubleQuot.quotQuotEquivQuotSup (Ideal.span {a}) (Ideal.span {b})).trans <|
                Ideal.quotEquivOfEq (by rw [← Ideal.span_union, Set.singleton_union])
          commutes' _ := rfl }
      have _ : Algebra.SmoothOfRelativeDimension d L (A₁ ⧸ Ideal.span {b₁}) :=
        Algebra.SmoothOfRelativeDimension.of_algEquiv eQ.symm
      let m₁ : Ideal A₁ := m.map (Ideal.Quotient.mk (Ideal.span {a}))
      have hker_a : RingHom.ker (Ideal.Quotient.mk (Ideal.span {a})) ≤ m := by
        rw [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem]; exact ha_m
      have hm₁_c : m₁.comap (Ideal.Quotient.mk (Ideal.span {a})) = m :=
        (Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective _).trans
          (sup_eq_left.mpr hker_a)
      have _ : m₁.IsMaximal := isMaximal_map_mk_loc ha_m
      let q_loc := Localization.localRingHom m m₁ (Ideal.Quotient.mk (Ideal.span {a})) hm₁_c.symm
      have _ : IsLocalHom q_loc := Localization.isLocalHom_localRingHom _ _ _ _
      intro hmem; apply notMem_maximalIdeal_sq_of_smooth_quotient (L := L) (n := d) b₁ m₁
        (Ideal.mem_map_of_mem _ hb_m)
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hmem
      have hv0 : q_loc v = 0 := by
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hv
        rw [map_mul, Localization.localRingHom_to_map, Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_span_singleton_self a), map_zero, mul_zero]
      have hq_eq : q_loc (algebraMap A (Localization.AtPrime m) b) =
          algebraMap A₁ (Localization.AtPrime m₁) b₁ := Localization.localRingHom_to_map _ _ _ _ b
      rw [← hq_eq, ← huv, map_add, hv0, add_zero]
      exact localHom_map_maximalIdeal_sq q_loc (Ideal.mem_map_of_mem q_loc hu)
    have hCx_m (x : A) : C x ∈ M ↔ x ∈ m := by rw [← hker, RingHom.mem_ker]; rfl
    have hderiv_notMem (x : A) (hx : x ∉ m) (heq : pderiv (R := A) (0 : Fin 1) hL = C x ∨
        pderiv (R := A) (0 : Fin 1) hL = -C x) :
        algebraMap _ (Localization.AtPrime M) hL ∉ maximalIdeal (Localization.AtPrime M) ^ 2 :=
      (pderiv (R := A) (0 : Fin 1)).algebraMap_notMem_maximalIdeal_sq fun hmem ↦ hx <|
        (hCx_m x).mp (heq.elim (fun h ↦ h ▸ hmem) (fun h ↦ neg_mem_iff.mp (h ▸ hmem)))
    fin_cases j
    · have hh0 : hL = C b - C a * X 0 := by simp [hL, reesAlgebra.koszulLinearForm_def]
      by_cases ham : a ∈ m
      · have hbm : b ∈ m := (hCx_m b).mp (by
          rw [show C b = hL + C a * X 0 by rw [hh0]; ring]
          exact M.add_mem hMem (M.mul_mem_right _ ((hCx_m a).mpr ham)))
        intro hsq; apply hab_step ham hbm
        have hσ := hloc_sq hL hsq
        rw [show σ hL = b - algebraMap L A c₀ * a by simp [hh0, σ, mul_comm],
          map_sub, map_mul] at hσ
        exact Submodule.mem_sup.mpr ⟨_, hσ, algebraMap A _ (algebraMap L A c₀) * algebraMap A _ a,
          Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _), by ring⟩
      · exact hderiv_notMem a ham <| Or.inr <| by
          rw [hh0, map_sub, Derivation.leibniz, pderiv_C, pderiv_X_self, pderiv_C]
          simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_sub]
    · have hh1 : hL = C b * X 0 - C a := by simp [hL, reesAlgebra.koszulLinearForm_def]
      by_cases hbm : b ∈ m
      · have ham : a ∈ m := (hCx_m a).mp (by
          rw [show C a = C b * X 0 - hL by rw [hh1]; ring]
          exact M.sub_mem (M.mul_mem_right _ ((hCx_m b).mpr hbm)) hMem)
        intro hsq; have hσ := hloc_sq hL hsq
        rw [show σ hL = algebraMap L A c₀ * b - a by simp [hh1, σ, mul_comm],
          map_sub, map_mul] at hσ
        by_cases hc0 : c₀ = 0
        · rw [hc0, map_zero, map_zero, zero_mul, zero_sub, neg_mem_iff] at hσ
          exact notMem_maximalIdeal_sq_of_smooth_quotient (L := L) (n := d + 1) a m ham hσ
        · apply hab_step ham hbm
          obtain ⟨u, hu_eq⟩ := ((isUnit_iff_ne_zero.mpr hc0).map (algebraMap L A)).map
            (algebraMap A (Localization.AtPrime m))
          refine Submodule.mem_sup.mpr ⟨_,
            Ideal.mul_mem_left _ ((u⁻¹ : (Localization.AtPrime m)ˣ) : Localization.AtPrime m) hσ,
            ((u⁻¹ : (Localization.AtPrime m)ˣ) : Localization.AtPrime m) *
              algebraMap A (Localization.AtPrime m) a,
            Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _), ?_⟩
          rw [← hu_eq]; simp only [mul_sub, ← mul_assoc, Units.inv_mul, one_mul, sub_add_cancel]
      · exact hderiv_notMem b hbm <| Or.inl <| by
          rw [hh1, map_sub, Derivation.leibniz, pderiv_C, pderiv_X_self, pderiv_C]
          simp only [smul_eq_mul, mul_one, mul_zero, add_zero, sub_zero]
  let Q_κ := (κ ⊗[R] P) ⧸ Ideal.span {(1 : κ) ⊗ₜ[R] h_j}
  have _ : Algebra.SmoothOfRelativeDimension (d + 2) L (L ⊗[κ] Q_κ) := by
    let e2 : L ⊗[κ] (κ ⊗[R] P) ≃ₐ[L] MvPolynomial (Fin 1) A :=
      (Algebra.TensorProduct.cancelBaseChange R κ L L P).trans MvPolynomial.rTensorAlgEquiv
    have he2_h : e2 ((1 : L) ⊗ₜ[κ] ((1 : κ) ⊗ₜ[R] h_j)) = hL := by
      dsimp only [e2]
      rw [AlgEquiv.trans_apply, Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]
      ext s; rw [MvPolynomial.coeff_rTensorAlgEquiv_tmul]
      fin_cases j <;> simp [h_j, hL, reesAlgebra.koszulLinearForm_def, a, b, coeff_C, coeff_X,
        TensorProduct.tmul_sub] <;> split_ifs <;> simp
    let e_q : L ⊗[κ] Q_κ ≃ₐ[L] (MvPolynomial (Fin 1) A ⧸ Ideal.span {hL}) :=
      (Algebra.TensorProduct.tensorQuotientEquiv (R := κ) L (κ ⊗[R] P) L
        (Ideal.span {(1 : κ) ⊗ₜ[R] h_j})).trans <|
          Ideal.quotientEquivAlg _ (Ideal.span {hL}) e2 (by
            rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
            change Ideal.span {hL} = Ideal.span {e2 ((1 : L) ⊗ₜ[κ] ((1 : κ) ⊗ₜ[R] h_j))}
            rw [he2_h])
    exact Algebra.SmoothOfRelativeDimension.of_algEquiv e_q.symm
  exact algSmoothOfBaseChangeField (K := κ) (L := L) (Q := Q_κ) (d + 2)

private lemma blowup_chart_smooth {R B : Type} [CommRing R] [IsNoetherianRing R] [CommRing B]
    [Algebra R B] {d : ℕ} (f_inf f₀ : B) [Algebra.SmoothOfRelativeDimension (d + 2) R B]
    [Algebra.SmoothOfRelativeDimension (d + 1) R (B ⧸ Ideal.span {f_inf})]
    [Algebra.SmoothOfRelativeDimension d R (B ⧸ Ideal.span ({f_inf, f₀} : Set B))] (j : Fin 2) :
    Algebra.SmoothOfRelativeDimension (d + 2) R (MvPolynomial (Fin 1) B ⧸
      Ideal.span {dehomogenize j (reesAlgebra.koszulLinearForm f_inf f₀)}) := by
  let P := MvPolynomial (Fin 1) B
  let h_j : P := dehomogenize j (reesAlgebra.koszulLinearForm f_inf f₀)
  have _ : Algebra.SmoothOfRelativeDimension (d + 3) R P := by
    simpa [Nat.add_comm 1 (d + 2)] using Algebra.SmoothOfRelativeDimension.trans (d + 2) 1 R B P
  have hfib (p : Ideal R) [p.IsPrime] : Algebra.SmoothOfRelativeDimension (d + 2) p.ResidueField
      (p.Fiber P ⧸ Ideal.span {(1 : p.ResidueField) ⊗ₜ[R] h_j}) :=
    blowup_chart_smooth_baseChange (R := R) (κ := p.ResidueField)
      (L := AlgebraicClosure p.ResidueField) f_inf f₀ j
  let Q := P ⧸ Ideal.span {h_j}
  choose s hs_nmem hs_sm using fun q : PrimeSpectrum Q ↦
    have _ : (q.asIdeal.comap (algebraMap R Q)).IsPrime := Ideal.IsPrime.comap _
    have _ := hfib (q.asIdeal.comap (algebraMap R Q))
    exists_notMem_smoothOfRelativeDimension_quotient_of_fiber (R := R) (d := d + 2) h_j _ q.asIdeal
      rfl
  let 𝒰 : (Spec (.of Q)).OpenCover := Scheme.Cover.mkOfCovers (PrimeSpectrum Q)
    (fun q ↦ Spec (.of (Localization.Away (s q))))
    (fun q ↦ Spec.map (ofHom (algebraMap Q (Localization.Away (s q))))) fun q ↦
      let ⟨z, hz⟩ : q ∈ Set.range (PrimeSpectrum.comap (algebraMap Q (Localization.Away (s q)))) :=
        (PrimeSpectrum.localization_away_comap_range
          (Localization.Away (s q)) (s q)).symm ▸ hs_nmem q
      ⟨q, z, hz⟩
  have _ (q : 𝒰.I₀) : IsAffine (𝒰.X q) :=
    inferInstanceAs (IsAffine (Spec (.of (Localization.Away (s q)))))
  refine algSmoothOfSpec (d + 2) <|
    HasRingHomProperty.of_source_openCover (P := @SmoothOfRelativeDimension (d + 2)) 𝒰 fun q ↦ ?_
  have _ := hs_sm q
  exact (HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension (d + 2))).mp <| by
    change SmoothOfRelativeDimension (d + 2)
      (Spec.map (ofHom (algebraMap Q (Localization.Away (s q)))) ≫
        Spec.map (ofHom (algebraMap R Q)))
    rw [← Spec.map_comp]; exact specSmoothOfAlg (R := R) (S := Localization.Away (s q)) (d + 2)

private def reesMapGraded {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (I : Ideal A) (J : Ideal B) (hIJ : I.map φ ≤ J) :
    reesAlgebra.grade I →+*ᵍ reesAlgebra.grade J :=
  have hpow : ∀ n : ℕ, (I.map φ) ^ n ≤ J ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih hIJ
  { toRingHom := (Polynomial.mapRingHom φ).restrict (reesAlgebra I) (reesAlgebra J) fun x hx n ↦ by
      rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map]
      exact hpow n (Ideal.map_pow φ I n ▸ Ideal.mem_map_of_mem φ (hx n))
    map_mem := fun {d x} hx ↦ by
      obtain ⟨r, hr, hrx⟩ := reesAlgebra.mem_grade_iff.mp hx
      refine reesAlgebra.mem_grade_iff.mpr ⟨φ r,
        hpow d (Ideal.map_pow φ I d ▸ Ideal.mem_map_of_mem φ hr), ?_⟩
      change Polynomial.monomial d (φ r) = Polynomial.map φ (x : Polynomial A)
      rw [← hrx, Polynomial.map_monomial] }

private def projReesEqIso {B : Type} [CommRing B] {I J : Ideal B} (h : I = J) :
    Proj (reesAlgebra.grade I) ≅ Proj (reesAlgebra.grade J) :=
  eqToIso (congrArg (fun K ↦ Proj (reesAlgebra.grade K)) h)

private lemma projReesEqIso_toSpecCoeff {B : Type} [CommRing B] {I J : Ideal B} (h : I = J) :
    (projReesEqIso h).hom ≫ Proj.toSpecCoeff (reesAlgebra.grade J) =
      Proj.toSpecCoeff (reesAlgebra.grade I) := by subst h; simp [projReesEqIso]

private lemma proj_map_toSpecCoeff_baseChange {R S : CommRingCat.{0}} (φ : R ⟶ S)
    {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra S B]
    (𝒜 : ℕ → Submodule R A) (ℬ : ℕ → Submodule S B) [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    (f : 𝒜 →+*ᵍ ℬ) (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (hR : ∀ r : R, (f.gradedZeroRingHom (algebraMap R (𝒜 0) r) : B) = algebraMap S B (φ r)) :
    Proj.map f hf ≫ Proj.toSpecCoeff 𝒜 = Proj.toSpecCoeff ℬ ≫ Spec.map φ := by
  rw [Proj.toSpecCoeff_def, Proj.map_toSpecZero_assoc, ← Spec.map_comp, Proj.toSpecCoeff_def,
    Category.assoc, ← Spec.map_comp]
  congr 1; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r; exact Subtype.ext (hR r)

private lemma blowup_smooth_of_koszul_charts {R : CommRingCat.{0}} [IsNoetherianRing R] {M d : ℕ}
    {Y : Over (Spec R)} (axisIdeal : Y.left.IdealSheafData) (U : Fin (M + 1) → Y.left.Opens)
    (hU : ∀ l, IsAffineOpen (U l)) (hU_cov : ⨆ l, U l = ⊤) (φ_B : ∀ l, R ⟶ Γ(Y.left, U l))
    (hU_spec : ∀ l, (hU l).fromSpec ≫ Y.hom = Spec.map (φ_B l)) (f_inf f₀ : ∀ l, Γ(Y.left, U l))
    (chart : ∀ l, Proj (koszulHomogIdeal (f_inf l) (f₀ l)).quotientGrading ⟶ axisIdeal.blowup)
    [∀ l, IsOpenImmersion (chart l)]
    (hchart_base : ∀ l, chart l ≫ axisIdeal.blowupToBase =
      Proj.toSpecCoeff (koszulHomogIdeal (f_inf l) (f₀ l)).quotientGrading ≫ (hU l).fromSpec)
    (hchart_range : ∀ l, (chart l).opensRange = axisIdeal.blowupToBase ⁻¹ᵁ U l)
    (hsm_B : ∀ l, let _ := (φ_B l).hom.toAlgebra;
      Algebra.SmoothOfRelativeDimension (d + 2) R Γ(Y.left, U l))
    (hsm_t : ∀ l, let _ := (φ_B l).hom.toAlgebra;
      Algebra.SmoothOfRelativeDimension (d + 1) R (Γ(Y.left, U l) ⧸ Ideal.span {f_inf l}))
    (hsm_W : ∀ l, let _ := (φ_B l).hom.toAlgebra;
      Algebra.SmoothOfRelativeDimension d R
        (Γ(Y.left, U l) ⧸ Ideal.span ({f_inf l, f₀ l} : Set _))) :
    SmoothOfRelativeDimension (d + 2) (axisIdeal.blowupToBase ≫ Y.hom) := by
  let I_k (l : Fin (M + 1)) := koszulHomogIdeal (f_inf l) (f₀ l)
  let covX (p : Fin (M + 1) × Fin 2) : Scheme.{0} :=
    Spec (.of (Away (I_k p.1).quotientGrading (Ideal.Quotient.mk (I_k p.1).toIdeal (X p.2))))
  let covF (p : Fin (M + 1) × Fin 2) : covX p ⟶ axisIdeal.blowup :=
    Proj.awayι (I_k p.1).quotientGrading (Ideal.Quotient.mk _ (X p.2))
      ((I_k p.1).mk_X_mem_quotientGrading p.2) one_pos ≫ chart p.1
  have _ (p : Fin (M + 1) × Fin 2) : IsOpenImmersion (covF p) := IsOpenImmersion.comp _ _
  let 𝒰_aff : axisIdeal.blowup.OpenCover := Scheme.Cover.mkOfCovers (Fin (M + 1) × Fin 2) covX covF
    fun x ↦ by
      obtain ⟨l, hl⟩ := Opens.mem_iSup.mp (hU_cov.ge (Set.mem_univ (axisIdeal.blowupToBase x)))
      obtain ⟨y, hy⟩ : x ∈ Set.range (chart l) := by
        change x ∈ (chart l).opensRange; rw [hchart_range l]; exact hl
      obtain ⟨j, hj⟩ := Opens.mem_iSup.mp
        (((I_k l).iSup_basicOpen_eq_top).ge trivial : y ∈ ⨆ j : Fin 2,
          Proj.basicOpen (I_k l).quotientGrading (Ideal.Quotient.mk _ (X j)))
      obtain ⟨z, hz⟩ : y ∈ (Proj.awayι (I_k l).quotientGrading (Ideal.Quotient.mk _ (X j))
          ((I_k l).mk_X_mem_quotientGrading j) one_pos).opensRange :=
        (Proj.opensRange_awayι (I_k l).quotientGrading (Ideal.Quotient.mk _ (X j))
          ((I_k l).mk_X_mem_quotientGrading j) one_pos).symm ▸ hj
      exact ⟨(l, j), z, by
        change (chart l) ((Proj.awayι (I_k l).quotientGrading (Ideal.Quotient.mk _ (X j)) _ one_pos)
          z) = x; rw [hz, hy]⟩
  have _ (p : 𝒰_aff.I₀) : IsAffine (𝒰_aff.X p) := inferInstanceAs (IsAffine (Spec _))
  refine HasRingHomProperty.of_source_openCover (P := @SmoothOfRelativeDimension (d + 2)) 𝒰_aff
    fun p₀ ↦ (HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension (d + 2))).mp ?_
  let p : Fin (M + 1) × Fin 2 := p₀; let l := p.1; let j := p.2
  let _ : Algebra R Γ(Y.left, U l) := (φ_B l).hom.toAlgebra
  let h_j := dehomogenize j (reesAlgebra.koszulLinearForm (f_inf l) (f₀ l))
  let e_ch := ((I_k l).awayEquivDehomogenize j).trans (Ideal.quotientEquivAlgOfEq Γ(Y.left, U l)
    (by change (Ideal.span _).map _ = _; rw [Ideal.map_span, Set.image_singleton]))
  let Q_j := MvPolynomial (Fin 1) Γ(Y.left, U l) ⧸ Ideal.span {h_j}
  have hcomp : covF p ≫ axisIdeal.blowupToBase ≫ Y.hom =
      Spec.map e_ch.symm.toRingEquiv.toCommRingCatIso.hom ≫
        Spec.map (ofHom (algebraMap R Q_j)) := by
    have h1 : chart l ≫ axisIdeal.blowupToBase ≫ Y.hom =
        Proj.toSpecCoeff (I_k l).quotientGrading ≫ Spec.map (φ_B l) :=
      (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ Y.hom) (hchart_base l)).trans <|
        (Category.assoc _ _ _).trans (congrArg (Proj.toSpecCoeff _ ≫ ·) (hU_spec l))
    let ι_p := Proj.awayι (I_k l).quotientGrading (Ideal.Quotient.mk (I_k l).toIdeal (X j))
      ((I_k l).mk_X_mem_quotientGrading j) one_pos
    have h2 : (ι_p ≫ chart l) ≫ axisIdeal.blowupToBase ≫ Y.hom =
        Spec.map (ofHom (algebraMap Γ(Y.left, U l) _)) ≫ Spec.map (φ_B l) :=
      (Category.assoc ι_p (chart l) _).trans <| (congrArg (ι_p ≫ ·) h1).trans <|
        (Category.assoc ι_p _ _).symm.trans <|
        congrArg (· ≫ Spec.map (φ_B l)) (Proj.awayι_toSpecCoeff _ _ _)
    refine h2.trans ?_; rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r
    exact (e_ch.symm.commutes (φ_B l r)).symm
  have _ := hsm_B l; have _ := hsm_t l; have _ := hsm_W l
  have _ := blowup_chart_smooth (R := R) (d := d) (f_inf l) (f₀ l) j
  have : SmoothOfRelativeDimension (d + 2) (Spec.map (ofHom (algebraMap R Q_j))) :=
    specSmoothOfAlg (R := R) (S := Q_j) (d + 2)
  change SmoothOfRelativeDimension (d + 2) (covF p ≫ axisIdeal.blowupToBase ≫ Y.hom)
  rw [hcomp]; simpa using smoothOfRelativeDimension_comp 0 (d + 2)
    (Spec.map e_ch.symm.toRingEquiv.toCommRingCatIso.hom)
    (Spec.map (ofHom (algebraMap R Q_j)))

private lemma proj_map_koszul_comp_baseChange {R B₁ B₂ : CommRingCat.{0}}
    (φ : R ⟶ B₁) (a b : B₁) (I : Ideal B₂)
    (rMap : reesAlgebra.grade (Ideal.span ({a, b} : Set B₁)) →+*ᵍ reesAlgebra.grade I)
    (hirr : HomogeneousIdeal.irrelevant (reesAlgebra.grade I) ≤
      (HomogeneousIdeal.irrelevant (reesAlgebra.grade (Ideal.span ({a, b} : Set B₁)))).map rMap)
    (hirr_tot : HomogeneousIdeal.irrelevant (reesAlgebra.grade I) ≤
      (HomogeneousIdeal.irrelevant (projSpaceGraded R 1)).map
        (rMap.comp ((pairEvalGraded a b).comp (mvPolyBaseChangeGradedHom φ 1))))
    (e_kos : Proj (koszulHomogIdeal a b).quotientGrading ≅
      Proj (reesAlgebra.grade (Ideal.span ({a, b} : Set B₁))))
    (he_kos_proj : e_kos.hom ≫ Proj.map (pairEvalGraded a b)
      (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (reesAlgebra.pairEval_surjective a b)) =
      homogClosedInclRing (koszulHomogIdeal a b)) :
    (Proj.map rMap hirr ≫ e_kos.inv) ≫ (homogClosedInclRing (koszulHomogIdeal a b) ≫
        mvPolyBaseChangeProj φ 1 ≫ (projSpaceMvIso R 1).inv) =
      Proj.map (rMap.comp ((pairEvalGraded a b).comp (mvPolyBaseChangeGradedHom φ 1)))
        hirr_tot ≫ (projSpaceMvIso R 1).inv := by
  have hirr₁₂ : HomogeneousIdeal.irrelevant (reesAlgebra.grade I) ≤
      (HomogeneousIdeal.irrelevant (projSpaceGraded B₁ 1)).map
        (rMap.comp (pairEvalGraded a b)) := by
    refine hirr.trans ?_; rw [← HomogeneousIdeal.map_map]; apply HomogeneousIdeal.map_mono
    exact HomogeneousIdeal.irrelevant_le_map_of_surjective (pairEvalGraded a b)
      (reesAlgebra.pairEval_surjective a b)
  have h1 : (Proj.map rMap hirr ≫ e_kos.inv) ≫ homogClosedInclRing (koszulHomogIdeal a b) =
      Proj.map (rMap.comp (pairEvalGraded a b)) hirr₁₂ :=
    (Category.assoc _ _ _).trans <| (congrArg (Proj.map rMap hirr ≫ ·)
      ((Iso.inv_comp_eq e_kos).mpr he_kos_proj.symm)).trans (Proj.map_comp _ _ _ _).symm
  have h2 : Proj.map (rMap.comp (pairEvalGraded a b)) hirr₁₂ ≫ mvPolyBaseChangeProj φ 1 =
      Proj.map (rMap.comp ((pairEvalGraded a b).comp (mvPolyBaseChangeGradedHom φ 1))) hirr_tot :=
    (Proj.map_comp _ _ _ _).symm.trans (Proj.map_congr (by ext x; rfl) _ _)
  exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ (projSpaceMvIso R 1).inv) <|
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ mvPolyBaseChangeProj φ 1) h1).trans h2)

private lemma blowup_chart_overlap_lift {R : CommRingCat.{0}} {Y : Over (Spec R)}
    (axisIdeal : Y.left.IdealSheafData) {U V : Y.left.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (hVU : V ≤ U) (φ_U : R ⟶ Γ(Y.left, U)) (a b : Γ(Y.left, U))
    (hker : axisIdeal.ideal ⟨U, hU⟩ = Ideal.span ({a, b} : Set _))
    (e_kos : Proj (koszulHomogIdeal a b).quotientGrading ≅
      Proj (reesAlgebra.grade (Ideal.span ({a, b} : Set _))))
    (he_kos_proj : e_kos.hom ≫ Proj.map (pairEvalGraded a b)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective (pairEvalGraded a b)
          (reesAlgebra.pairEval_surjective a b)) =
      homogClosedInclRing (koszulHomogIdeal a b)) :
    let res := Y.left.presheaf.map (homOfLE hVU).op
    let I_V := axisIdeal.ideal ⟨V, hV⟩
    have hmap : (Ideal.span ({a, b} : Set _)).map res.hom = I_V := by
      rw [← hker]; exact axisIdeal.map_ideal (U := ⟨V, hV⟩) (V := ⟨U, hU⟩) hVU
    let rMap := reesMapGraded res.hom (Ideal.span ({a, b} : Set _)) I_V hmap.le
    ∃ (hirr : HomogeneousIdeal.irrelevant (reesAlgebra.grade I_V) ≤
        (HomogeneousIdeal.irrelevant _).map rMap)
      (hirr_tot : HomogeneousIdeal.irrelevant (reesAlgebra.grade I_V) ≤
        (HomogeneousIdeal.irrelevant (projSpaceGraded R 1)).map
          (rMap.comp ((pairEvalGraded a b).comp (mvPolyBaseChangeGradedHom φ_U 1)))),
      (Proj.map rMap hirr ≫ e_kos.inv) ≫
          ((e_kos.hom ≫ (projReesEqIso hker.symm).hom) ≫ axisIdeal.blowupChart hU) =
        axisIdeal.blowupChart hV ∧
      (Proj.map rMap hirr ≫ e_kos.inv) ≫ (homogClosedInclRing (koszulHomogIdeal a b) ≫
          mvPolyBaseChangeProj φ_U 1 ≫ (projSpaceMvIso R 1).inv) =
        Proj.map (rMap.comp ((pairEvalGraded a b).comp (mvPolyBaseChangeGradedHom φ_U 1)))
          hirr_tot ≫ (projSpaceMvIso R 1).inv := by
  intro res I_V hmap rMap
  have hirr : HomogeneousIdeal.irrelevant (reesAlgebra.grade I_V) ≤
      (HomogeneousIdeal.irrelevant _).map rMap := by
    have hsp : Ideal.span (Set.range (res.hom ∘ reesAlgebra.pairGenerator a b)) = I_V := by
      rw [Set.range_comp, ← Ideal.map_span, reesAlgebra.span_range_pairGenerator, hmap]
    change (HomogeneousIdeal.irrelevant (reesAlgebra.grade I_V)).toIdeal ≤ _
    rw [reesAlgebra.irrelevant_eq_span_monomialDegreeOne hsp, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    let gi := reesAlgebra.monomialDegreeOne (reesAlgebra.pairGenerator_mem_span a b i)
    have hgi : gi ∈ (HomogeneousIdeal.irrelevant
        (reesAlgebra.grade (Ideal.span ({a, b} : Set _)))).toIdeal :=
      HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos
        (reesAlgebra.mem_grade_iff.mpr ⟨_, (pow_one (Ideal.span ({a, b} : Set _))).symm ▸
          reesAlgebra.pairGenerator_mem_span a b i, (reesAlgebra.coe_monomialDegreeOne _).symm⟩)
    have hmem_i : (res.hom ∘ reesAlgebra.pairGenerator a b) i ∈ I_V :=
      hsp ▸ Ideal.subset_span (Set.mem_range_self i)
    have heq : rMap.toRingHom gi = reesAlgebra.monomialDegreeOne hmem_i := Subtype.ext <| by
      change Polynomial.map res.hom (gi : Polynomial _) = _
      rw [reesAlgebra.coe_monomialDegreeOne, Polynomial.map_monomial,
        reesAlgebra.coe_monomialDegreeOne]; rfl
    change reesAlgebra.monomialDegreeOne hmem_i ∈ _
    rw [← heq]; exact Ideal.mem_map_of_mem rMap.toRingHom hgi
  have hirr_tot : HomogeneousIdeal.irrelevant (reesAlgebra.grade I_V) ≤
      (HomogeneousIdeal.irrelevant (projSpaceGraded R 1)).map
        (rMap.comp ((pairEvalGraded a b).comp (mvPolyBaseChangeGradedHom φ_U 1))) := by
    let _ : Algebra R Γ(Y.left, U) := φ_U.hom.toAlgebra
    refine hirr.trans ?_; rw [← HomogeneousIdeal.map_map]; apply HomogeneousIdeal.map_mono
    refine (HomogeneousIdeal.irrelevant_le_map_of_surjective (pairEvalGraded a b)
      (reesAlgebra.pairEval_surjective a b)).trans ?_
    rw [← HomogeneousIdeal.map_map]; apply HomogeneousIdeal.map_mono
    exact HomogeneousIdeal.irrelevant_le_map_of_isBaseChange _ _
      (fun r ↦ by change MvPolynomial.map φ_U.hom (C r) = C (φ_U r); exact MvPolynomial.map_C _ _)
      (mvPolynomial_isBaseChange R Γ(Y.left, U) 1)
  have hr_spec : Proj.map rMap hirr ≫ Proj.toSpecCoeff _ =
      Proj.toSpecCoeff (reesAlgebra.grade I_V) ≫ Spec.map res :=
    proj_map_toSpecCoeff_baseChange res _ _ rMap hirr fun c ↦ Subtype.ext <| by
      change Polynomial.map res.hom (Polynomial.C c) = Polynomial.C (res.hom c)
      exact Polynomial.map_C res.hom
  have h2 : Spec.map res ≫ hU.fromSpec = hV.fromSpec := by
    rw [IsAffineOpen.fromSpec, IsAffineOpen.fromSpec, ← Y.left.homOfLE_ι hVU, ← Category.assoc,
      ← Category.assoc]; congr 1
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    simpa only [IsAffineOpen.isoSpec_hom] using Scheme.Opens.toSpecΓ_SpecMap_presheaf_map V U hVU
  have hbase_eq : ((Proj.map rMap hirr ≫ e_kos.inv) ≫
      ((e_kos.hom ≫ (projReesEqIso hker.symm).hom) ≫ axisIdeal.blowupChart hU)) ≫
        axisIdeal.blowupToBase = axisIdeal.blowupChart hV ≫ axisIdeal.blowupToBase :=
    (congrArg (· ≫ axisIdeal.blowupToBase) <| (Category.assoc _ _ _).trans <|
      (congrArg (Proj.map rMap hirr ≫ ·) <| (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ axisIdeal.blowupChart hU) <| (Category.assoc _ _ _).symm.trans <|
          (congrArg (· ≫ (projReesEqIso hker.symm).hom) e_kos.inv_hom_id).trans
            (Category.id_comp _)))).trans <|
    (Category.assoc _ _ _).trans <| (congrArg (Proj.map rMap hirr ≫ ·) <|
      (Category.assoc _ _ _).trans <| (congrArg ((projReesEqIso hker.symm).hom ≫ ·)
        (axisIdeal.blowupChart_blowupToBase hU)).trans <| (Category.assoc _ _ _).symm.trans <|
      congrArg (· ≫ hU.fromSpec) (projReesEqIso_toSpecCoeff hker.symm)).trans <|
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ hU.fromSpec) hr_spec).trans <|
    (Category.assoc _ _ _).trans <| (congrArg (Proj.toSpecCoeff _ ≫ ·) h2).trans
      (axisIdeal.blowupChart_blowupToBase hV).symm
  exact ⟨hirr, hirr_tot, axisIdeal.blowup_hom_ext hbase_eq (by
      rw [hbase_eq, Scheme.IdealSheafData.comap_comp]
      exact (axisIdeal.isEffectiveCartier_comap_blowupToBase).comap _),
    proj_map_koszul_comp_baseChange φ_U a b I_V rMap hirr hirr_tot e_kos he_kos_proj⟩

private lemma proj_map_rees_pair_eq_of_unit {R B₁ B₂ B₁₂ : CommRingCat.{0}} (φ₁ : R ⟶ B₁)
    (φ₂ : R ⟶ B₂) (res₁ : B₁ ⟶ B₁₂) (res₂ : B₂ ⟶ B₁₂) (hcomm : φ₁ ≫ res₁ = φ₂ ≫ res₂)
    (a₁ b₁ : B₁) (a₂ b₂ : B₂) (I : Ideal B₁₂)
    (h1 : (Ideal.span ({a₁, b₁} : Set B₁)).map res₁.hom ≤ I)
    (h2 : (Ideal.span ({a₂, b₂} : Set B₂)).map res₂.hom ≤ I) (u : B₁₂ˣ)
    (ha : res₁.hom a₁ = (u : B₁₂) * res₂.hom a₂) (hb : res₁.hom b₁ = (u : B₁₂) * res₂.hom b₂)
    (hirr₁ : HomogeneousIdeal.irrelevant (reesAlgebra.grade I) ≤
      (HomogeneousIdeal.irrelevant (projSpaceGraded R 1)).map
        ((reesMapGraded res₁.hom _ I h1).comp ((pairEvalGraded a₁ b₁).comp
          (mvPolyBaseChangeGradedHom φ₁ 1))))
    (hirr₂ : HomogeneousIdeal.irrelevant (reesAlgebra.grade I) ≤
      (HomogeneousIdeal.irrelevant (projSpaceGraded R 1)).map
        ((reesMapGraded res₂.hom _ I h2).comp ((pairEvalGraded a₂ b₂).comp
          (mvPolyBaseChangeGradedHom φ₂ 1)))) :
    Proj.map ((reesMapGraded res₁.hom _ I h1).comp ((pairEvalGraded a₁ b₁).comp
        (mvPolyBaseChangeGradedHom φ₁ 1))) hirr₁ =
      Proj.map ((reesMapGraded res₂.hom _ I h2).comp ((pairEvalGraded a₂ b₂).comp
        (mvPolyBaseChangeGradedHom φ₂ 1))) hirr₂ := by
  refine proj_map_eq_of_unit_rescaling (reesAlgebra.grade I) _ _ hirr₁ hirr₂ u fun k P hP ↦ ?_
  have hPh : P.IsHomogeneous k := (mem_homogeneousSubmodule k P).mp hP; clear hP
  induction hPh using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, mul_add]
  | monomial s c hs =>
    have hdeg : s 0 + s 1 = k := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hs
    have hC_eq : res₁.hom (φ₁.hom c) = res₂.hom (φ₂.hom c) := ConcreteCategory.congr_hom hcomm c
    apply Subtype.ext
    change Polynomial.map res₁.hom ((reesAlgebra.pairEval a₁ b₁ (MvPolynomial.map φ₁.hom
        (monomial s c)) : reesAlgebra _) : Polynomial B₁) =
      ((algebraMap B₁₂ (reesAlgebra I) (u : B₁₂) ^ k : reesAlgebra I) : Polynomial B₁₂) *
        Polynomial.map res₂.hom ((reesAlgebra.pairEval a₂ b₂ (MvPolynomial.map φ₂.hom
          (monomial s c)) : reesAlgebra _) : Polynomial B₂)
    rw [monomial_eq, map_mul, map_mul, map_mul, map_mul,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, map_mul, map_mul,
      map_pow, map_pow, map_pow, map_pow, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
      MvPolynomial.map_C, MvPolynomial.map_C]
    simp only [MvPolynomial.map_X, reesAlgebra.pairEval_X_zero, reesAlgebra.pairEval_X_one,
      ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Subalgebra.coe_mul, Subalgebra.coe_pow,
      Subalgebra.coe_algebraMap, Polynomial.algebraMap_eq, reesAlgebra.coe_monomialDegreeOne,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_monomial, Polynomial.monomial_pow,
      one_mul, map_pow, reesAlgebra.pairGenerator_zero, reesAlgebra.pairGenerator_one, hC_eq,
      ha, hb]
    rw [← hdeg, pow_add, mul_pow, mul_pow]
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, Polynomial.C_pow]; ring

private lemma blowup_pencilProj_of_koszul_charts {R : CommRingCat.{0}} {M : ℕ}
    {Y : Over (Spec R)} (i_Y : Y.left ⟶ Proj (projSpaceGraded R M)) [IsClosedImmersion i_Y]
    (H₀ H_inf : Fin (M + 1) → R) (axisIdeal : Y.left.IdealSheafData)
    (hU : ∀ l : Fin (M + 1), IsAffineOpen (i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded R M) (X l)))
    (hU_cov : ⨆ l : Fin (M + 1), i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded R M) (X l) = ⊤)
    (hU_spec : ∀ l : Fin (M + 1), (hU l).fromSpec ≫ Y.hom =
      Spec.map ((Scheme.ΓSpecIso R).inv ≫ Y.hom.appLE ⊤ _ le_top))
    (hkerW : ∀ l : Fin (M + 1), axisIdeal.ideal ⟨_, hU l⟩ = Ideal.span ({
      ringChartCoordHom i_Y l _ le_rfl (dehomogenize l (linearFormPoly H_inf)),
      ringChartCoordHom i_Y l _ le_rfl (dehomogenize l (linearFormPoly H₀))} : Set _))
    (e_kos : ∀ l : Fin (M + 1), Proj (koszulHomogIdeal
        (ringChartCoordHom i_Y l _ le_rfl (dehomogenize l (linearFormPoly H_inf)))
        (ringChartCoordHom i_Y l _ le_rfl (dehomogenize l (linearFormPoly H₀)))).quotientGrading ≅
      Proj (reesAlgebra.grade (Ideal.span ({
        ringChartCoordHom i_Y l _ le_rfl (dehomogenize l (linearFormPoly H_inf)),
        ringChartCoordHom i_Y l _ le_rfl (dehomogenize l (linearFormPoly H₀))} : Set _))))
    (he_kos_proj : ∀ l, (e_kos l).hom ≫ Proj.map (pairEvalGraded _ _)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (reesAlgebra.pairEval_surjective _ _)) =
      homogClosedInclRing (koszulHomogIdeal _ _))
    (hchart_base : ∀ l : Fin (M + 1),
      (((e_kos l).hom ≫ (projReesEqIso (hkerW l).symm).hom) ≫ axisIdeal.blowupChart (hU l)) ≫
        axisIdeal.blowupToBase =
      Proj.toSpecCoeff (koszulHomogIdeal
        (ringChartCoordHom i_Y l _ le_rfl (dehomogenize l (linearFormPoly H_inf)))
        (ringChartCoordHom i_Y l _ le_rfl (dehomogenize l (linearFormPoly H₀)))).quotientGrading ≫
          (hU l).fromSpec) :
    let U (l : Fin (M + 1)) := i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded R M) (X l)
    let φ_B (l : Fin (M + 1)) : R ⟶ Γ(Y.left, U l) :=
      (Scheme.ΓSpecIso R).inv ≫ Y.hom.appLE ⊤ (U l) le_top
    let f_inf (l : Fin (M + 1)) :=
      ringChartCoordHom i_Y l (U l) le_rfl (dehomogenize l (linearFormPoly H_inf))
    let f₀ (l : Fin (M + 1)) :=
      ringChartCoordHom i_Y l (U l) le_rfl (dehomogenize l (linearFormPoly H₀))
    let chart (l : Fin (M + 1)) :
        Proj (koszulHomogIdeal (f_inf l) (f₀ l)).quotientGrading ⟶ axisIdeal.blowup :=
      ((e_kos l).hom ≫ (projReesEqIso (hkerW l).symm).hom) ≫ axisIdeal.blowupChart (hU l)
    ∃ pencilProj : Over.mk (axisIdeal.blowupToBase ≫ Y.hom) ⟶ projectiveLineOver R,
      ∀ l : Fin (M + 1), chart l ≫ pencilProj.left =
        homogClosedInclRing (koszulHomogIdeal (f_inf l) (f₀ l)) ≫
          mvPolyBaseChangeProj (φ_B l) 1 ≫ (projSpaceMvIso R 1).inv := by
  let U (l : Fin (M + 1)) := i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded R M) (X l)
  let B (l : Fin (M + 1)) : CommRingCat.{0} := Γ(Y.left, U l)
  let φ_B (l : Fin (M + 1)) : R ⟶ B l := (Scheme.ΓSpecIso R).inv ≫ Y.hom.appLE ⊤ (U l) le_top
  let f_inf (l : Fin (M + 1)) : B l :=
    ringChartCoordHom i_Y l (U l) le_rfl (dehomogenize l (linearFormPoly H_inf))
  let f₀ (l : Fin (M + 1)) : B l :=
    ringChartCoordHom i_Y l (U l) le_rfl (dehomogenize l (linearFormPoly H₀))
  let I_k (l : Fin (M + 1)) := koszulHomogIdeal (f_inf l) (f₀ l)
  let chart (l : Fin (M + 1)) : Proj (I_k l).quotientGrading ⟶ axisIdeal.blowup :=
    ((e_kos l).hom ≫ (projReesEqIso (hkerW l).symm).hom) ≫ axisIdeal.blowupChart (hU l)
  have _ (l : Fin (M + 1)) : IsOpenImmersion (chart l) := IsOpenImmersion.comp _ _
  have hchart_range (l : Fin (M + 1)) : (chart l).opensRange = axisIdeal.blowupToBase ⁻¹ᵁ U l :=
    (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (axisIdeal.opensRange_blowupChart (hU l))
  let 𝒰_bl : axisIdeal.blowup.OpenCover := Scheme.Cover.mkOfCovers (Fin (M + 1))
    (fun l ↦ Proj (I_k l).quotientGrading) chart fun x ↦ by
      obtain ⟨l, hl⟩ := Opens.mem_iSup.mp (hU_cov.ge (Set.mem_univ (axisIdeal.blowupToBase x)))
      obtain ⟨y, hy⟩ : x ∈ Set.range (chart l) := by
        change x ∈ (chart l).opensRange; rw [hchart_range l]; exact hl
      exact ⟨l, y, hy⟩
  let g_P (l : Fin (M + 1)) : Proj (I_k l).quotientGrading ⟶ (projectiveLineOver R).left :=
    homogClosedInclRing (I_k l) ≫ mvPolyBaseChangeProj (φ_B l) 1 ≫ (projSpaceMvIso R 1).inv
  have hg_P_over (l : Fin (M + 1)) :
      g_P l ≫ (projectiveLineOver R).hom = chart l ≫ axisIdeal.blowupToBase ≫ Y.hom := by
    dsimp only [g_P]
    rw [Category.assoc, Category.assoc, ← projSpaceMvIso_hom_toSpecCoeff R 1, Iso.inv_hom_id_assoc,
      (isPullback_mvPolyBaseChange (φ_B l) 1).w, ← Category.assoc, homogClosedInclRing_toSpecCoeff,
      ← Category.assoc (chart l), hchart_base l, Category.assoc, hU_spec l]
  have hg_P_glue (l₁ l₂ : Fin (M + 1)) :
      pullback.fst (chart l₁) (chart l₂) ≫ g_P l₁ =
        pullback.snd (chart l₁) (chart l₂) ≫ g_P l₂ := by
    let V := U l₁ ⊓ U l₂
    have hV : IsAffineOpen V := by
      have h12 : (X l₁ * X l₂ : MvPolynomial (Fin (M + 1)) R) ∈ projSpaceGraded R M 2 :=
        SetLike.mul_mem_graded (X_mem_projSpaceGraded R M l₁) (X_mem_projSpaceGraded R M l₂)
      rw [show V = i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded R M) (X l₁ * X l₂) by
        rw [Proj.basicOpen_mul]; rfl]
      exact (Proj.isAffineOpen_basicOpen _ _ h12 two_pos).preimage i_Y
    let I_V := axisIdeal.ideal ⟨V, hV⟩
    have hV_range : Set.range (pullback.fst (chart l₁) (chart l₂) ≫ chart l₁) ⊆
        Set.range (axisIdeal.blowupChart hV) := by
      rintro _ ⟨z, rfl⟩; change (chart l₁) (pullback.fst (chart l₁) (chart l₂) z) ∈
        (axisIdeal.blowupChart hV).opensRange
      rw [axisIdeal.opensRange_blowupChart]
      refine ⟨by change chart l₁ _ ∈ axisIdeal.blowupToBase ⁻¹ᵁ U l₁
                 rw [← hchart_range l₁]; exact ⟨_, rfl⟩, ?_⟩
      have hcond : chart l₁ (pullback.fst (chart l₁) (chart l₂) z) =
          chart l₂ (pullback.snd (chart l₁) (chart l₂) z) := by
        simpa using congrArg (fun φ : pullback (chart l₁) (chart l₂) ⟶ axisIdeal.blowup ↦ φ z)
          pullback.condition
      rw [hcond]; change chart l₂ _ ∈ axisIdeal.blowupToBase ⁻¹ᵁ U l₂
      rw [← hchart_range l₂]; exact ⟨_, rfl⟩
    let α := IsOpenImmersion.lift (axisIdeal.blowupChart hV)
      (pullback.fst (chart l₁) (chart l₂) ≫ chart l₁) hV_range
    have hα := IsOpenImmersion.lift_fac (axisIdeal.blowupChart hV)
      (pullback.fst (chart l₁) (chart l₂) ≫ chart l₁) hV_range
    obtain ⟨_, hirr₁_tot, hf1_ch, hf1_g⟩ := blowup_chart_overlap_lift axisIdeal (hU l₁) hV
      inf_le_left (φ_B l₁) (f_inf l₁) (f₀ l₁) (hkerW l₁) (e_kos l₁) (he_kos_proj l₁)
    obtain ⟨_, hirr₂_tot, hf2_ch, hf2_g⟩ := blowup_chart_overlap_lift axisIdeal (hU l₂) hV
      inf_le_right (φ_B l₂) (f_inf l₂) (f₀ l₂) (hkerW l₂) (e_kos l₂) (he_kos_proj l₂)
    have hp1 : pullback.fst (chart l₁) (chart l₂) = α ≫ _ := (cancel_mono (chart l₁)).mp <|
      ((Category.assoc _ _ _).trans <| (congrArg (α ≫ ·) hf1_ch).trans hα).symm
    have hp2 : pullback.snd (chart l₁) (chart l₂) = α ≫ _ := (cancel_mono (chart l₂)).mp <|
      ((Category.assoc _ _ _).trans <| (congrArg (α ≫ ·) hf2_ch).trans <|
        hα.trans pullback.condition).symm
    obtain ⟨u, hu⟩ := ringChartCoordHom_transition_unit i_Y l₁ l₂
    have hmid := proj_map_rees_pair_eq_of_unit (φ_B l₁) (φ_B l₂)
      (Y.left.presheaf.map (homOfLE (inf_le_left : V ≤ U l₁)).op)
      (Y.left.presheaf.map (homOfLE (inf_le_right : V ≤ U l₂)).op)
      (by simp only [φ_B, Category.assoc, Scheme.Hom.appLE, ← Functor.map_comp, ← op_comp]; congr 2)
      (f_inf l₁) (f₀ l₁) (f_inf l₂) (f₀ l₂) I_V _ _ u (hu H_inf) (hu H₀) hirr₁_tot hirr₂_tot
    exact ((congrArg (· ≫ g_P l₁) hp1).trans <| (Category.assoc α _ _).trans
      (congrArg (α ≫ ·) hf1_g)).trans <| (congrArg (fun φ ↦ α ≫ φ ≫ (projSpaceMvIso R 1).inv)
        hmid).trans ((congrArg (· ≫ g_P l₂) hp2).trans <| (Category.assoc α _ _).trans
          (congrArg (α ≫ ·) hf2_g)).symm
  refine ⟨Over.homMk (𝒰_bl.glueMorphisms g_P hg_P_glue) (𝒰_bl.hom_ext _ _ fun (l : Fin (M + 1)) ↦
      (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ (projectiveLineOver R).hom)
        (𝒰_bl.ι_glueMorphisms g_P hg_P_glue l)).trans (hg_P_over l)),
    fun l ↦ 𝒰_bl.ι_glueMorphisms g_P hg_P_glue l⟩


private lemma ringChartCoordHom_C_eq_base {R : CommRingCat.{0}} {M : ℕ} {Y : Over (Spec R)}
    (i_Y : Y.left ⟶ Proj (projSpaceGraded R M))
    (hi_Y : i_Y ≫ Proj.toSpecCoeff (projSpaceGraded R M) = Y.hom) (l : Fin (M + 1))
    (U : Y.left.Opens) (hU : IsAffineOpen U)
    (hUle : U ≤ i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded R M) (X l)) (r : R) :
    ringChartCoordHom i_Y l U hUle (C r) =
      ((Scheme.ΓSpecIso R).inv ≫ Y.hom.appLE ⊤ U le_top).hom r := by
  let W_l := Proj.basicOpen (projSpaceGraded R M) (X l)
  have hchart_spec : (projSpaceChartIso R M l).hom ≫ Spec.map (ofHom (C : R →+* _)) =
      W_l.ι ≫ Proj.toSpecCoeff (projSpaceGraded R M) := by
    rw [← Iso.eq_inv_comp, projSpaceChartIso_inv_eq, Category.assoc,
      Proj.basicOpenIsoSpec_inv_ι_assoc, Proj.awayι_toSpecCoeff, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro c
    exact ((projSpaceAwayEquiv R M l).commutes c).symm
  have hspec : Spec.map (ofHom (C : R →+* _) ≫ ofHom (ringChartCoordHom i_Y l U hUle)) =
      Spec.map ((Scheme.ΓSpecIso R).inv ≫ Y.hom.appLE ⊤ U le_top) := by
    rw [← cancel_epi hU.isoSpec.hom, Spec.map_comp, ← Category.assoc, hU.isoSpec_hom,
      toSpecΓ_comp_SpecMap_ringChartCoordHom, Category.assoc, hchart_spec,
      Scheme.Hom.resLE_comp_ι_assoc, hi_Y, ← fromSpec_comp_eq_SpecMap Y.hom hU,
      ← hU.isoSpec_hom, hU.isoSpec_hom_fromSpec_assoc]
  exact ConcreteCategory.congr_hom (Spec.map_inj.mp hspec) r


end KoszulBlowup

end PaperLib.AlgebraicGeometry.Cohomology.Etale
