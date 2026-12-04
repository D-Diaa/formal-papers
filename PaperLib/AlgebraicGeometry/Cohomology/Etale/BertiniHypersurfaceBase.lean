/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.BertiniExtensionSlice

import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Smooth.StandardSmooth
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.SchwartzZippel
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth

/-!
# Projective Hypersurface Base Change, Complements, and Finite-Field Bertini Slices

Projective geometry infrastructure supporting scheme-level Bertini hyperplane lifting:
1. Canonical product identification
   `projSpaceProdSpecIso : ℙ^N_R ≅ ProjSpace (Fin (N + 1)) ⨯ Spec R`,
   `hasProjEmbedding_projSpace`, and `exists_closedImmersion_projSpace_of_hasProjEmbedding`.
2. Affine hypersurface complements `hypersurfaceSectionCompl`, `isAffine_hypersurfaceSectionCompl`,
   set-theoretic complementarity and disjointness, and `smoothOfRelativeDimension_projSpace_ring`.
3. General separated quasi-compact smooth `IsCharted` transfers
   `isCharted_of_isSeparated_quasiCompact_smooth` and
   `isCharted_self_of_isSeparated_quasiCompact_smooth`.
4. Base-change compatibility `projHypersurfaceSection_baseChange_iso` and finite-field extension
   quadric Bertini `exists_smooth_quadric_section_over_finiteFieldExt`.

## References
* P. Deligne and N. M. Katz (eds.), *Groupes de monodromie en géométrie algébrique. II* (SGA 7 II),
  LNM 340, Springer-Verlag, 1973, Exp. XVII (pp. 212–253), ISBN 3-540-06433-8, MR0354657,
  Zbl 0258.00005 / 0284.14006.
* B. Poonen, *Bertini theorems over finite fields*, Ann. of Math. (2) 160 (2004), no. 3, 1099–1127,
  MR2144974, Zbl 1084.14025.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial Opposite TopologicalSpace
open PaperLib TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.AbelianVariety
open scoped TensorProduct BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

universe u

/-! ### Section 1: Projective Embeddings, Complements, Base Change, and Charted Transfers -/

section ProjectiveEmbeddingsComplements


/-- Open complement `Y \ (Y ∩ V₊(Q)) = i_Y ⁻¹ᵁ D₊(Q)` of a projective hypersurface section. -/
@[expose] def hypersurfaceSectionCompl {R : Type u} [CommRing R] {N e : ℕ} {Y : Scheme.{u}}
    (i_Y : Y ⟶ projSpace R N) (Q : MvPolynomial (Fin (N + 1)) R) (_hQ : Q.IsHomogeneous e) :
    Y.Opens :=
  i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded R N) Q

/-- For any closed immersion `i_Y : Y ⟶ ℙ^N_R` and homogeneous polynomial `Q` of positive degree
`e ≥ 1`, the open complement `Y \ (Y ∩ V₊(Q))` is an affine scheme. -/
theorem isAffine_hypersurfaceSectionCompl {R : Type u} [CommRing R] {N e : ℕ} (he : 1 ≤ e)
    {Y : Scheme.{u}} (i_Y : Y ⟶ projSpace R N) [IsClosedImmersion i_Y]
    (Q : MvPolynomial (Fin (N + 1)) R) (hQ : Q.IsHomogeneous e) :
    IsAffine (hypersurfaceSectionCompl i_Y Q hQ : Scheme.{u}) :=
  (Proj.isAffineOpen_basicOpen (projSpaceGraded R N) Q
    ((MvPolynomial.mem_homogeneousSubmodule e Q).mpr hQ) he).preimage i_Y

/-- Set-theoretic union of a hypersurface section and its complement is all of `Y`. -/
theorem range_hypersurfaceSection_union_compl {R : Type u} [CommRing R] {N e : ℕ} {Y : Scheme.{u}}
    (i_Y : Y ⟶ projSpace R N) (Q : MvPolynomial (Fin (N + 1)) R) (hQ : Q.IsHomogeneous e) :
    Set.range (projHypersurfaceSectionProj i_Y Q hQ) ∪
        Set.range (hypersurfaceSectionCompl i_Y Q hQ).ι = Set.univ := by
  ext y; simp only [Set.mem_union, Set.mem_univ, iff_true]
  rw [mem_range_projHypersurfaceSectionProj_iff i_Y hQ y, Scheme.Opens.range_ι]
  change Q ∈ (i_Y y).asHomogeneousIdeal ∨ Q ∉ (i_Y y).asHomogeneousIdeal
  exact em _

/-- A hypersurface section and its open complement have disjoint set-theoretic images in `Y`. -/
theorem disjoint_range_hypersurfaceSection_compl {R : Type u} [CommRing R] {N e : ℕ}
    {Y : Scheme.{u}} (i_Y : Y ⟶ projSpace R N) (Q : MvPolynomial (Fin (N + 1)) R)
    (hQ : Q.IsHomogeneous e) :
    Disjoint (Set.range (projHypersurfaceSectionProj i_Y Q hQ))
      (Set.range (hypersurfaceSectionCompl i_Y Q hQ).ι) := by
  rw [Set.disjoint_left]; intro y hy1 hy2
  rw [mem_range_projHypersurfaceSectionProj_iff i_Y hQ y] at hy1
  rw [Scheme.Opens.range_ι] at hy2
  exact hy2 hy1

end ProjectiveEmbeddingsComplements


section HypersurfaceBaseChange

private lemma ker_eq_of_chart_iso' {Y W : Scheme.{0}} (j : W ⟶ Y) [IsClosedImmersion j]
    (U : Y.affineOpens) (f : Γ(Y, U.1))
    (e : (j ⁻¹ᵁ U.1 : Scheme.{0}) ≅ Spec (.of (Γ(Y, U.1) ⧸ Ideal.span {f})))
    (he : e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f}))) =
      (j ∣_ U.1) ≫ U.2.isoSpec.hom) : j.ker.ideal U = Ideal.span {f} := by
  have hUaff : IsAffineOpen U.1 := U.2
  have hpre : IsAffineOpen (j ⁻¹ᵁ U.1) := hUaff.preimage j
  have hspec : (hpre.isoSpec.inv ≫ e.hom) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f}))) =
      Spec.map (j.app U.1) := by
    rw [Category.assoc, he, ← cancel_epi hpre.isoSpec.hom, Iso.hom_inv_id_assoc,
      ← cancel_mono hUaff.fromSpec, Category.assoc, hUaff.isoSpec_hom_fromSpec, morphismRestrict_ι,
      Scheme.Hom.app_eq_appLE, Category.assoc,
      IsAffineOpen.SpecMap_appLE_fromSpec j hUaff hpre le_rfl,
      ← Category.assoc hpre.isoSpec.hom, hpre.isoSpec_hom_fromSpec]
  let φ : CommRingCat.of (Γ(Y, U.1) ⧸ Ideal.span {f}) ≅ Γ(W, j ⁻¹ᵁ U.1) :=
    (Scheme.Spec.preimageIso (hpre.isoSpec.symm ≪≫ e)).unop
  have hφ : Spec.map φ.hom = hpre.isoSpec.inv ≫ e.hom :=
    Scheme.Spec.map_preimage (hpre.isoSpec.symm ≪≫ e).hom
  have hring : CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f})) ≫ φ.hom = j.app U.1 :=
    Spec.map_injective (by rw [Spec.map_comp, hφ]; exact hspec)
  rw [j.ker_apply U, ← hring]; ext x
  simp only [RingHom.mem_ker, CommRingCat.hom_comp, RingHom.comp_apply]
  change φ.commRingCatIsoToRingEquiv (Ideal.Quotient.mk (Ideal.span {f}) x) = 0 ↔ _
  rw [map_eq_zero_iff _ φ.commRingCatIsoToRingEquiv.injective, Ideal.Quotient.eq_zero_iff_mem]

private lemma dehomogenize_map_eq {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) {N : ℕ}
    (l : Fin (N + 1)) (Q : MvPolynomial (Fin (N + 1)) R) :
    TauCeti.dehomogenize l (MvPolynomial.map φ Q) =
      MvPolynomial.map φ (TauCeti.dehomogenize l Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq,
      MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.map_X, hp, TauCeti.dehomogenize_X]; congr 1
    by_cases hjl : j = l
    · subst hjl; simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hjl; simp

private lemma pullback_chart_iso_of_quot {Y Y' W W' : Scheme.{0}} (j : W ⟶ Y) (p : Y' ⟶ Y)
    (j' : W' ⟶ Y') (q : W' ⟶ W) (hpb : IsPullback q j' j p) (U : Y.Opens) (hU : IsAffineOpen U)
    (hU' : IsAffineOpen (p ⁻¹ᵁ U)) (f : Γ(Y, U))
    (e : (j ⁻¹ᵁ U : Scheme.{0}) ≅ Spec (.of (Γ(Y, U) ⧸ Ideal.span {f})))
    (he : e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f}))) =
      (j ∣_ U) ≫ hU.isoSpec.hom) :
    let f' : Γ(Y', p ⁻¹ᵁ U) := (p.appLE U (p ⁻¹ᵁ U) le_rfl).hom f
    ∃ e' : (j' ⁻¹ᵁ (p ⁻¹ᵁ U) : Scheme.{0}) ≅ Spec (.of (Γ(Y', p ⁻¹ᵁ U) ⧸ Ideal.span {f'})),
      e'.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f'}))) =
        (j' ∣_ (p ⁻¹ᵁ U)) ≫ hU'.isoSpec.hom := by
  let U' : Y'.Opens := p ⁻¹ᵁ U
  let f' : Γ(Y', U') := (p.appLE U U' le_rfl).hom f
  have hle : j' ⁻¹ᵁ U' ≤ q ⁻¹ᵁ (j ⁻¹ᵁ U) := fun x hx ↦ by
    change j (q x) ∈ U
    rw [← Scheme.Hom.comp_apply, hpb.w, Scheme.Hom.comp_apply]; exact hx
  let q_U : (j' ⁻¹ᵁ U' : Scheme.{0}) ⟶ (j ⁻¹ᵁ U : Scheme.{0}) := q.resLE (j ⁻¹ᵁ U) (j' ⁻¹ᵁ U') hle
  have hpb_open : IsPullback q_U (j' ∣_ U') (j ∣_ U) (p ∣_ U) := by
    have hcomm : q_U ≫ (j ∣_ U) = (j' ∣_ U') ≫ (p ∣_ U) := by
      rw [← cancel_mono U.ι, Category.assoc, Category.assoc, morphismRestrict_ι, morphismRestrict_ι,
        Scheme.Hom.resLE_comp_ι_assoc, morphismRestrict_ι_assoc, hpb.w]
    have houter : IsPullback (q_U ≫ (j ⁻¹ᵁ U).ι) (j' ∣_ U') j ((p ∣_ U) ≫ U.ι) := by
      rw [Scheme.Hom.resLE_comp_ι, morphismRestrict_ι]
      exact ((isPullback_morphismRestrict j' U').paste_vert hpb.flip).flip
    exact IsPullback.of_bot houter.flip hcomm.symm (isPullback_morphismRestrict j U) |>.flip
  have hmap_p : hU'.isoSpec.hom ≫ Spec.map (p.appLE U U' le_rfl) = (p ∣_ U) ≫ hU.isoSpec.hom := by
    rw [← cancel_mono hU.fromSpec, Category.assoc, Category.assoc, hU.isoSpec_hom_fromSpec,
      morphismRestrict_ι, ← hU'.isoSpec_hom_fromSpec, Category.assoc,
      IsAffineOpen.SpecMap_appLE_fromSpec p hU hU' le_rfl]
  have hpb_spec : IsPullback (q_U ≫ e.hom) ((j' ∣_ U') ≫ hU'.isoSpec.hom)
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f}))))
      (Spec.map (p.appLE U U' le_rfl)) :=
    hpb_open.of_iso (Iso.refl _) e hU'.isoSpec hU.isoSpec (by simp) (by simp)
      (by simpa using he.symm) hmap_p.symm
  let _ : Algebra Γ(Y, U) Γ(Y', U') := (p.appLE U U' le_rfl).hom.toAlgebra
  have hJ : (Ideal.span {f}).map (p.appLE U U' le_rfl).hom = Ideal.span {f'} := by
    rw [Ideal.map_span, Set.image_singleton]
  let htensor : CommRingCat.of (Γ(Y', U') ⧸ Ideal.span {f'}) ≅
      CommRingCat.of (Γ(Y', U') ⊗[Γ(Y, U)] (Γ(Y, U) ⧸ Ideal.span {f})) :=
    ((Ideal.quotEquivOfEq hJ.symm).trans
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot Γ(Y', U')
        (Ideal.span {f})).toRingEquiv).toCommRingCatIso
  refine ⟨hpb_spec.flip.isoPullback ≪≫
    pullbackSpecIso Γ(Y, U) Γ(Y', U') (Γ(Y, U) ⧸ Ideal.span {f}) ≪≫
    Scheme.Spec.mapIso htensor.op, ?_⟩
  simp only [Iso.trans_hom, Category.assoc, Functor.mapIso_hom, Iso.op_hom, Scheme.Spec_map,
    Quiver.Hom.unop_op]
  rw [← Spec.map_comp]
  have hmk : CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f'})) ≫ htensor.hom =
      CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
        (R := Γ(Y, U)) (A := Γ(Y', U')) (B := Γ(Y, U) ⧸ Ideal.span {f})) :=
    CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl)
  rw [hmk, pullbackSpecIso_hom_fst]; exact hpb_spec.flip.isoPullback_hom_fst

/-- **Base change of projective hypersurface sections**: pulling back `Y ∩ V₊(Q)` along `R → S`
is canonically isomorphic over `Y_S` (and hence over `Spec S`) to `Y_S ∩ V₊(Q_S)`. -/
theorem projHypersurfaceSection_baseChange_iso {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {N e : ℕ} {Y : Scheme.{0}} [Y.Over (Spec (.of R))] (i_Y : Y ⟶ projSpace R N)
    [IsClosedImmersion i_Y] [i_Y.IsOver (Spec (.of R))]
    (Q : MvPolynomial (Fin (N + 1)) R) (hQ : Q.IsHomogeneous e) :
    let g_S : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let Y_S := pullback (Y ↘ Spec (.of R)) g_S
    let i_S : Y_S ⟶ projSpace S N :=
      pullback.map (Y ↘ Spec (.of R)) g_S (projSpace R N ↘ Spec (.of R)) g_S i_Y (𝟙 _) (𝟙 _)
        (by simp) (by simp) ≫ (projSpaceBaseChangeIso R S N).inv
    let j_R := projHypersurfaceSectionProj i_Y Q hQ
    let W_bc := pullback (j_R ≫ (Y ↘ Spec (.of R))) g_S
    let W_S := projHypersurfaceSection i_S (MvPolynomial.map (algebraMap R S) Q) (hQ.map _)
    let j_S := projHypersurfaceSectionProj i_S (MvPolynomial.map (algebraMap R S) Q) (hQ.map _)
    let j_bc : W_bc ⟶ Y_S := pullback.lift (pullback.fst _ _ ≫ j_R) (pullback.snd _ _)
      (by rw [Category.assoc, pullback.condition])
    ∃ eIso : W_bc ≅ W_S,
      eIso.hom ≫ j_S = j_bc ∧
      eIso.hom ≫ j_S ≫ pullback.snd (Y ↘ Spec (.of R)) g_S =
        pullback.snd (j_R ≫ (Y ↘ Spec (.of R))) g_S := by
  intro g_S Y_S i_S j_R W_bc W_S j_S j_bc
  have _ : IsAffineHom g_S := isAffineHom_of_isAffine g_S
  have _ : IsAffineHom (pullback.fst (Y ↘ Spec (.of R)) g_S) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip inferInstance
  have hpb_j : IsPullback (pullback.fst (j_R ≫ (Y ↘ Spec (.of R))) g_S) j_bc j_R
      (pullback.fst (Y ↘ Spec (.of R)) g_S) := by
    have houter : IsPullback (pullback.fst (j_R ≫ (Y ↘ Spec (.of R))) g_S)
        (j_bc ≫ pullback.snd (Y ↘ Spec (.of R)) g_S) (j_R ≫ (Y ↘ Spec (.of R))) g_S := by
      rw [pullback.lift_snd]; exact IsPullback.of_hasPullback ..
    exact (IsPullback.of_right houter.flip (by simp [j_bc])
      (IsPullback.of_hasPullback ..).flip).flip
  have _ : IsClosedImmersion j_bc := MorphismProperty.of_isPullback hpb_j inferInstance
  have hpre_eq (l : Fin (N + 1)) :
      pullback.fst (Y ↘ Spec (.of R)) g_S ⁻¹ᵁ (i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded R N) (X l)) =
      i_S ⁻¹ᵁ Proj.basicOpen (projSpaceGraded S N) (X l) := by
    ext x
    change i_Y (pullback.fst (Y ↘ Spec (.of R)) g_S x) ∈ Proj.basicOpen (projSpaceGraded R N) (X l)
      ↔ i_S x ∈ Proj.basicOpen (projSpaceGraded S N) (X l)
    rw [← projSpaceBaseChangeIso_preimage_basicOpen R S N l, Scheme.Hom.mem_preimage]
    have hfst : i_S ≫ (projSpaceBaseChangeIso R S N).hom ≫
        pullback.fst (projSpace R N ↘ Spec (.of R)) g_S =
        pullback.fst (Y ↘ Spec (.of R)) g_S ≫ i_Y := by
      dsimp only [i_S]; rw [Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]
    change _ ↔ (i_S ≫ (projSpaceBaseChangeIso R S N).hom ≫
      pullback.fst (projSpace R N ↘ Spec (.of R)) g_S) x ∈ _
    rw [hfst, Scheme.Hom.comp_apply]
  let Ucov : Fin (N + 1) → Y_S.affineOpens := fun l ↦
    ⟨pullback.fst (Y ↘ Spec (.of R)) g_S ⁻¹ᵁ (i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded R N) (X l)),
      ((Proj.isAffineOpen_basicOpen (projSpaceGraded R N) (X l)
        (X_mem_projSpaceGraded R N l) one_pos).preimage i_Y).preimage _⟩
  have hcov_top : ⨆ l : Fin (N + 1), (Ucov l).1 = ⊤ := top_unique fun z _ ↦ by
    obtain ⟨l, hl⟩ := Opens.mem_iSup.mp ((iSup_basicOpen_projSpace_eq_top R N).symm ▸
      Opens.mem_top (i_Y (pullback.fst (Y ↘ Spec (.of R)) g_S z)))
    exact Opens.mem_iSup.mpr ⟨l, hl⟩
  have hker_eq : j_S.ker = j_bc.ker :=
    Scheme.IdealSheafData.ext_of_iSup_eq_top Ucov hcov_top fun l ↦ by
    let V_l := i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded R N) (X l)
    have hVl : IsAffineOpen V_l := (Proj.isAffineOpen_basicOpen (projSpaceGraded R N) (X l)
      (X_mem_projSpaceGraded R N l) one_pos).preimage i_Y
    obtain ⟨eR, heR⟩ := hypersurfaceSection_chart_iso i_Y Q hQ l V_l hVl le_rfl
    obtain ⟨eBc, heBc⟩ := pullback_chart_iso_of_quot j_R (pullback.fst (Y ↘ Spec (.of R)) g_S)
      j_bc (pullback.fst _ _) hpb_j V_l hVl (Ucov l).2 _ eR heR
    obtain ⟨eS, heS⟩ := hypersurfaceSection_chart_iso i_S (MvPolynomial.map (algebraMap R S) Q)
      (hQ.map _) l (Ucov l).1 (Ucov l).2 (hpre_eq l).le
    rw [ker_eq_of_chart_iso' j_S (Ucov l) _ eS heS, ker_eq_of_chart_iso' j_bc (Ucov l) _ eBc heBc]
    congr 1; rw [Set.singleton_eq_singleton_iff, dehomogenize_map_eq]
    exact chartCoordRingHom_baseChange (S := S) i_Y l V_l hVl le_rfl (TauCeti.dehomogenize l Q)
  have _ : IsIso (IsClosedImmersion.lift j_S j_bc hker_eq.le) :=
    IsClosedImmersion.isIso_lift j_S j_bc hker_eq
  refine ⟨asIso (IsClosedImmersion.lift j_S j_bc hker_eq.le),
    IsClosedImmersion.lift_fac j_S j_bc hker_eq.le, ?_⟩
  rw [asIso_hom, IsClosedImmersion.lift_fac_assoc]; exact pullback.lift_snd ..

private lemma exists_eval_ne_zero_of_deg_lt_card {K σ : Type*} [Field K] [Finite K]
    [Finite σ] {G : MvPolynomial σ K} (hG : G ≠ 0) (hdeg : G.totalDegree < Nat.card K) :
    ∃ t : σ → K, MvPolynomial.eval t G ≠ 0 := by
  by_cases hσ : Nonempty σ
  · have hq_pos : 0 < Nat.card K := Nat.card_pos
    have hm_pos : 0 < Nat.card σ := Nat.card_pos
    have hlt : Nat.card {v : σ → K // MvPolynomial.eval v G = 0} < Nat.card (σ → K) := by
      calc Nat.card {v : σ → K // MvPolynomial.eval v G = 0}
          ≤ G.totalDegree * Nat.card K ^ (Nat.card σ - 1) :=
            MvPolynomial.natCard_affineZero_le_totalDegree_mul_pow hG
        _ < Nat.card K * Nat.card K ^ (Nat.card σ - 1) :=
            Nat.mul_lt_mul_of_pos_right hdeg (pow_pos hq_pos _)
        _ = Nat.card K ^ Nat.card σ := by rw [← pow_succ', Nat.sub_add_cancel hm_pos]
        _ = Nat.card (σ → K) := (Nat.card_fun).symm
    by_contra! hall
    have heq : Nat.card {v : σ → K // MvPolynomial.eval v G = 0} = Nat.card (σ → K) :=
      Nat.card_congr (Equiv.subtypeUnivEquiv hall)
    omega
  · rw [not_nonempty_iff] at hσ; have hG_C := G.eq_C_of_isEmpty
    refine ⟨isEmptyElim, fun h0 ↦ hG ?_⟩
    rw [hG_C] at h0 ⊢; simp only [eval_C] at h0; rw [h0, map_zero]

/-- **Finite-field extension quadric Bertini**: for any smooth projective `K`-scheme `Y ↪ ℙ^N_K`
of relative dimension `d ≥ 1` over a field `K` inside an algebraically closed field `Ω'`,
there exists `B : ℕ` such that for every finite intermediate subfield `K ⊆ K_r ⊆ Ω'` with
`B < Nat.card K_r`, some homogeneous quadric `Q_r ∈ K_r[X₀, …, X_N]_2` cuts out over `Ω'` a
smooth hypersurface section of relative dimension `d - 1` with chartwise nonzerodivisor local
equations. -/
theorem exists_smooth_quadric_section_over_finiteFieldExt {K Ω' : Type} [Field K]
    [Field Ω'] [IsAlgClosed Ω'] [Algebra K Ω'] {N d : ℕ} (hd : 1 ≤ d) {Y : Scheme.{0}}
    [Y.Over (Spec (.of K))] [SmoothOfRelativeDimension d (Y ↘ Spec (.of K))]
    (i_Y : Y ⟶ projSpace K N) [IsClosedImmersion i_Y] [i_Y.IsOver (Spec (.of K))] :
    ∃ B : ℕ, ∀ (K_r : Subfield Ω') [Finite K_r] (_hK : ∀ c : K, algebraMap K Ω' c ∈ K_r),
      B < Nat.card K_r →
      ∃ (Q_r : MvPolynomial (Fin (N + 1)) K_r) (hQr : Q_r.IsHomogeneous 2),
        let Q_Ω : MvPolynomial (Fin (N + 1)) Ω' := MvPolynomial.map K_r.subtype Q_r
        have hQ_Ω : Q_Ω.IsHomogeneous 2 := hQr.map K_r.subtype
        let g_Ω : Spec (.of Ω') ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K Ω'))
        let Y_Ω := pullback (Y ↘ Spec (.of K)) g_Ω
        let i_Ω : Y_Ω ⟶ projSpace Ω' N :=
          pullback.map (Y ↘ Spec (.of K)) g_Ω (projSpace K N ↘ Spec (.of K)) g_Ω i_Y (𝟙 _) (𝟙 _)
            (by simp) (by simp) ≫ (projSpaceBaseChangeIso K Ω' N).inv
        SmoothOfRelativeDimension (d - 1)
          (projHypersurfaceSectionProj i_Ω Q_Ω hQ_Ω ≫ pullback.snd (Y ↘ Spec (.of K)) g_Ω) ∧
        ∀ l : Fin (N + 1),
          IsSMulRegular Γ(Y_Ω, i_Ω ⁻¹ᵁ Proj.basicOpen (projSpaceGraded Ω' N) (X l))
            (chartCoordRingHom i_Ω l (i_Ω ⁻¹ᵁ Proj.basicOpen (projSpaceGraded Ω' N) (X l)) le_rfl
              (TauCeti.dehomogenize l Q_Ω)) := by
  obtain ⟨G, hG_ne, hG⟩ := exists_nonzero_poly_quadric_bertini_baseChange hd i_Y
  refine ⟨G.totalDegree, fun K_r _ hK hcard ↦ ?_⟩
  let φ : K →+* K_r := (algebraMap K Ω').codRestrict K_r.toSubring hK
  have hφ_inj : Function.Injective φ := fun a b hab ↦
    (algebraMap K Ω').injective (congrArg Subtype.val hab)
  let G_r : MvPolynomial (Fin (N + 1) × Fin (N + 1)) K_r := MvPolynomial.map φ G
  have hGr_ne : G_r ≠ 0 := fun h0 ↦ hG_ne
    (MvPolynomial.map_injective φ hφ_inj (by simpa [G_r] using h0))
  have hdeg : G_r.totalDegree < Nat.card K_r := lt_of_le_of_lt
    (Finset.sup_le fun s hs ↦ Finset.le_sup (f := fun s : _ →₀ ℕ ↦ s.sum fun _ e ↦ e)
      (MvPolynomial.support_map_subset φ G hs)) hcard
  obtain ⟨t_r, ht_r⟩ := exists_eval_ne_zero_of_deg_lt_card hGr_ne hdeg
  let t : Fin (N + 1) × Fin (N + 1) → Ω' := fun r ↦ (t_r r : Ω')
  have ht : MvPolynomial.aeval t G ≠ 0 := by
    have hev : MvPolynomial.aeval t G = (MvPolynomial.eval t_r G_r : Ω') := by
      change MvPolynomial.eval₂ (K_r.subtype.comp φ) (fun r ↦ K_r.subtype (t_r r)) G =
        K_r.subtype (MvPolynomial.eval t_r (MvPolynomial.map φ G))
      rw [MvPolynomial.eval_map, ← MvPolynomial.hom_eval₂]
    rw [hev]; exact fun h0 ↦ ht_r (Subtype.ext h0)
  let Q_r : MvPolynomial (Fin (N + 1)) K_r := ∑ r, C (t_r r) * (X r.1 * X r.2)
  have hQr : Q_r.IsHomogeneous 2 := MvPolynomial.IsHomogeneous.sum Finset.univ _ 2 fun r _ ↦
    (isHomogeneous_C _ (t_r r)).mul ((isHomogeneous_X K_r r.1).mul (isHomogeneous_X K_r r.2))
  have hQ_map : MvPolynomial.map K_r.subtype Q_r = ∑ r, C (t r) * (X r.1 * X r.2) := by
    simp [Q_r, t]
  refine ⟨Q_r, hQr, ?_⟩
  have hres := hG Ω' t ht
  dsimp only at hres ⊢
  have htrans : ∀ (Q' : MvPolynomial (Fin (N + 1)) Ω') (hQ' : Q'.IsHomogeneous 2),
      Q' = ∑ r, C (t r) * (X r.1 * X r.2) →
      let g_Ω : Spec (.of Ω') ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K Ω'))
      let Y_Ω := pullback (Y ↘ Spec (.of K)) g_Ω
      let i_Ω : Y_Ω ⟶ projSpace Ω' N :=
        pullback.map (Y ↘ Spec (.of K)) g_Ω (projSpace K N ↘ Spec (.of K)) g_Ω i_Y (𝟙 _) (𝟙 _)
          (by simp) (by simp) ≫ (projSpaceBaseChangeIso K Ω' N).inv
      SmoothOfRelativeDimension (d - 1)
        (projHypersurfaceSectionProj i_Ω Q' hQ' ≫ pullback.snd (Y ↘ Spec (.of K)) g_Ω) ∧
      ∀ l : Fin (N + 1),
        IsSMulRegular Γ(Y_Ω, i_Ω ⁻¹ᵁ Proj.basicOpen (projSpaceGraded Ω' N) (X l))
          (chartCoordRingHom i_Ω l (i_Ω ⁻¹ᵁ Proj.basicOpen (projSpaceGraded Ω' N) (X l)) le_rfl
            (TauCeti.dehomogenize l Q')) := by
    rintro Q' hQ' rfl; exact hres
  exact htrans _ (hQr.map K_r.subtype) hQ_map

end HypersurfaceBaseChange

section ProjSpaceSmooth

/-- Coordinate projective `N`-space `projSpace R N` is smooth of relative dimension `N` over
`Spec R` for every commutative ring `R`. -/
theorem smoothOfRelativeDimension_projSpace_ring (R : Type) [CommRing R] (N : ℕ) :
    SmoothOfRelativeDimension N (projSpace R N ↘ Spec (.of R)) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨l, hl⟩ := Opens.mem_iSup.mp ((iSup_basicOpen_projSpace_eq_top R N).symm ▸
    Opens.mem_top x)
  let V : (projSpace R N).Opens := Proj.basicOpen (projSpaceGraded R N) (X l)
  have hV : IsAffineOpen V := Proj.isAffineOpen_basicOpen (projSpaceGraded R N) (X l)
    (X_mem_projSpaceGraded R N l) one_pos
  have hVU : V ≤ (projSpace R N ↘ Spec (.of R)) ⁻¹ᵁ ⊤ := by
    rw [Scheme.Hom.preimage_top]; exact le_top
  refine ⟨⊤, isAffineOpen_top _, V, hV, hl, hVU, ?_⟩
  have hspec : (projSpaceChartIso R N l).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin N) R))) =
      V.ι ≫ (projSpace R N ↘ Spec (.of R)) := projSpaceChartIso_hom_over R N l
  let eΓ : CommRingCat.of (MvPolynomial (Fin N) R) ≅ Γ(projSpace R N, V) :=
    (Scheme.Spec.preimageIso (hV.isoSpec.symm ≪≫ projSpaceChartIso R N l)).unop
  have heΓ_map : Spec.map eΓ.hom = hV.isoSpec.inv ≫ (projSpaceChartIso R N l).hom := by
    simpa [eΓ] using Scheme.Spec.map_preimage (hV.isoSpec.symm ≪≫ projSpaceChartIso R N l).hom
  have hcomm : CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin N) R)) ≫ eΓ.hom =
      (Scheme.ΓSpecIso (.of R)).inv ≫ (projSpace R N ↘ Spec (.of R)).appLE ⊤ V hVU := by
    apply Spec.map_injective
    rw [Spec.map_comp, heΓ_map, Category.assoc, hspec, ← Category.assoc, hV.isoSpec_inv_ι]
    exact (IsAffineOpen.fromSpec_comp_eq_SpecMap (projSpace R N ↘ Spec (.of R)) hV).trans <| by
      rw [Spec.map_comp]
  have hstd : RingHom.IsStandardSmoothOfRelativeDimension N
      (algebraMap R (MvPolynomial (Fin N) R)) :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap N).mpr
      (by simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using
        (Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial (R := R) (ι := Fin N)))
  have h1 : RingHom.IsStandardSmoothOfRelativeDimension N
      (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin N) R)) ≫ eΓ.hom).hom := by
    have hcoe : (eΓ.commRingCatIsoToRingEquiv : MvPolynomial (Fin N) R →+* Γ(projSpace R N, V)) =
        eΓ.hom.hom := rfl
    have hc := (RingHom.IsStandardSmoothOfRelativeDimension.equiv
      eΓ.commRingCatIsoToRingEquiv).comp hstd
    rw [Nat.zero_add, hcoe] at hc
    exact hc
  have h2 : RingHom.IsStandardSmoothOfRelativeDimension N
      ((Scheme.ΓSpecIso (.of R)).inv ≫ (projSpace R N ↘ Spec (.of R)).appLE ⊤ V hVU).hom := by
    rw [← hcomm]; exact h1
  have hcoe2 : ((Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv :
      Γ(Spec (.of R), ⊤) →+* CommRingCat.of R) = (Scheme.ΓSpecIso (.of R)).hom.hom := rfl
  have h3 := h2.comp (RingHom.IsStandardSmoothOfRelativeDimension.equiv
    (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv)
  rw [Nat.add_zero, hcoe2, ← CommRingCat.hom_comp, Iso.hom_inv_id_assoc] at h3
  exact h3


end ProjSpaceSmooth

end PaperLib.AlgebraicGeometry.Cohomology.Etale
