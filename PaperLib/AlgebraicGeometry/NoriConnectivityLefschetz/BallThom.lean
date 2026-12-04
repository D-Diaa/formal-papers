/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.TubularGysin
import Mathlib.Analysis.Convex.Contractible
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic
import TauCeti.AlgebraicTopology.Cohomology.Sphere.Product

/-!
# Unit Ball Product Thom Isomorphism on `(U, ∅)`

This module proves the base-case `(U, ∅)` vanishing and product Thom isomorphism for the open unit
ball `UnitBall F` in a finite-dimensional real normed space `F`.

## Main declarations

* `AlgebraicGeometry.isZero_singularCohomology_unitBall_prod_empty_lt`: for `0 < δ < 1`, any
  `U : TopCat.{0}`, and `n < Module.finrank ℝ F`, `H^n(B₁(F) × U, (B₁(F) \ K_δ) × U; ℚ) = 0`.
* `AlgebraicGeometry.isIso_relProdCross_unitBall_empty`: relative cross product with
  `thomClassUnitBall F hδ0` is an isomorphism
  `H^m(U, ∅; ℚ) ≅ H^{r + m}(B₁(F) × U, (B₁(F) \ K_δ) × U ∪ B₁(F) × ∅; ℚ)`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology TopologicalSpace Topology TauCeti

namespace AlgebraicGeometry

section BallThomIso

private lemma isOpenEmbedding_unitBallIncl (F : Type 0) [NormedAddCommGroup F] :
    IsOpenEmbedding (unitBallIncl F) :=
  Metric.isOpen_ball.isOpenEmbedding_subtypeVal

private def ofSubsetIsoEq {X : TopCat.{0}} {A B : Set X} (h : A = B) :
    TopPair.ofSubset A ≅ TopPair.ofSubset B where
  hom := TopPair.ofSubsetMap (𝟙 X) (mapsTo_id_of_subset h.subset)
  inv := TopPair.ofSubsetMap (𝟙 X) (mapsTo_id_of_subset h.superset)
  hom_inv_id := (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _
    (mapsTo_id_of_subset Set.Subset.rfl) (Category.comp_id (𝟙 X))).trans
      (TopPair.ofSubsetMap_id _)
  inv_hom_id := (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _
    (mapsTo_id_of_subset Set.Subset.rfl) (Category.comp_id (𝟙 X))).trans
      (TopPair.ofSubsetMap_id _)

private lemma topCat_singularCohomologyMap_comp_apply {X Y Z : TopCat.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (x : Z.singularCohomology ratMod ℚ ratMod n) :
    TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod) (f ≫ g) n x =
      TopCat.singularCohomologyMap f n (TopCat.singularCohomologyMap g n x) := by
  rw [TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply]

private lemma thomClassUnitBall_ne_zero {F : Type 0} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    thomClassUnitBall F hδ0 ≠ 0 := by
  let K : Compacts (TopCat.of (UnitBall F)) :=
    ⟨unitBallClosedBall F δ, isCompact_unitBallClosedBall F hδ1⟩
  have hKmap : ((K.map (unitBallIncl F) (unitBallIncl F).hom.continuous : Compacts (TopCat.of F)) :
      Set (TopCat.of F))ᶜ = (Metric.closedBall (0 : F) δ)ᶜ := by
    refine congrArg compl (Set.ext fun x ↦ ⟨?_, ?_⟩)
    · rintro ⟨⟨y, _⟩, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, Metric.closedBall_subset_ball hδ1 hx⟩, hx, rfl⟩
  let fIncl := TopPair.ofSubsetMap (unitBallIncl F)
    (Set.mapsTo_preimage (unitBallIncl F) ((Metric.closedBall (0 : F) δ)ᶜ : Set (TopCat.of F)))
  have h_exc : IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
      fIncl (Module.finrank ℝ F)) := by
    let e := ofSubsetIsoEq hKmap
    have hfac : fIncl =
        TopPair.ofSubsetMap (unitBallIncl F)
          (TopCat.mapsTo_compl_compacts_map (isOpenEmbedding_unitBallIncl F).injective K) ≫
          e.hom :=
      (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.comp_id _)).symm
    rw [hfac, TopPair.singularCohomologyMap_comp]
    have := TopCat.isIso_singularCohomologyMap_ofSubsetMap_compl_compacts_map
      (R := ratMod) (k := ℚ) (M := ratMod) (isOpenEmbedding_unitBallIncl F) K
      (Module.finrank ℝ F)
    have : IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod) e.hom
        (Module.finrank ℝ F)) :=
      ⟨TopPair.singularCohomologyMap e.inv (Module.finrank ℝ F),
        by rw [← TopPair.singularCohomologyMap_comp, e.inv_hom_id,
          TopPair.singularCohomologyMap_id],
        by rw [← TopPair.singularCohomologyMap_comp, e.hom_inv_id,
          TopPair.singularCohomologyMap_id]⟩
    exact IsIso.comp_isIso
  intro h0
  rw [thomClassUnitBall_def] at h0
  have hball : thomClassBall F hδ0 = 0 :=
    (ConcreteCategory.bijective_of_isIso
      (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
        fIncl (Module.finrank ℝ F))).1 (h0.trans (map_zero _).symm)
  have hkr := singularKronecker_thomClassBall_euclidFundClass F hδ0
  rw [hball, map_zero] at hkr
  change (0 : ℚ) = 1 at hkr
  exact zero_ne_one hkr

/-- Open embedding `j_B : UnitBall F ⟶ SphereComp F` via `unitBallIncl ≫ stereoIncl`. -/
private def unitBallSphereIncl (F : Type 0) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    TopCat.of (UnitBall F) ⟶ TopCat.of (SphereComp F) :=
  unitBallIncl F ≫ stereoIncl F

private lemma isOpenEmbedding_unitBallSphereIncl (F : Type 0) [NormedAddCommGroup F]
    [NormedSpace ℝ F] :
    IsOpenEmbedding (unitBallSphereIncl F) :=
  (isOpenEmbedding_stereoIncl F).comp (isOpenEmbedding_unitBallIncl F)

/-- The open complement `A_S = (stereoIncl F '' closedBall 0 δ)ᶜ` inside `SphereComp F`. -/
private abbrev sphereComplBall (F : Type 0) [NormedAddCommGroup F] [NormedSpace ℝ F] (δ : ℝ) :
    Set (TopCat.of (SphereComp F)) :=
  (stereoIncl F '' Metric.closedBall (0 : F) δ)ᶜ

private lemma isOpen_sphereComplBall (F : Type 0) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (δ : ℝ) :
    IsOpen (sphereComplBall F δ) :=
  ((isCompact_closedBall (0 : F) δ).image (stereoIncl F).hom.continuous).isClosed.isOpen_compl

private lemma sphereInfty_mem_sphereComplBall (F : Type 0) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (δ : ℝ) :
    sphereInfty F ∈ sphereComplBall F δ := by
  rintro ⟨x, _, hx⟩
  exact stereoIncl_ne_infty F x hx

private lemma mapsTo_unitBallSphereIncl (F : Type 0) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (δ : ℝ) :
    Set.MapsTo (unitBallSphereIncl F) (unitBallComplClosedBall F δ) (sphereComplBall F δ) := by
  intro w hw ⟨x, hx, hxw⟩
  have hEq : x = w.1 := (isOpenEmbedding_stereoIncl F).injective hxw
  exact hw (hEq ▸ hx)

private lemma sphereReflect_sq {F : Type 0} [NormedAddCommGroup F] (p : SphereComp F) :
    ‖p.1.1‖ ^ 2 + (-p.1.2) ^ 2 = 1 := by
  rw [neg_sq]
  exact p.2

variable {F : Type 0} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private def stereoReflectInv (p : SphereComp F) : F :=
  (1 / (1 + p.1.2)) • p.1.1

omit [FiniteDimensional ℝ F] in
private lemma sphereComplBall_snd_gt_neg_one {δ : ℝ} (hδ0 : 0 < δ) {p : SphereComp F}
    (hp : p ∈ sphereComplBall F δ) : -1 < p.1.2 := by
  have hge : -1 ≤ p.1.2 := by
    have := p.2
    nlinarith [sq_nonneg ‖p.1.1‖]
  refine lt_of_le_of_ne hge fun hEq ↦ ?_
  have hv0 : p.1.1 = 0 := by
    have h := p.2
    rw [← hEq] at h
    have : ‖p.1.1‖ = 0 := by nlinarith [norm_nonneg p.1.1]
    exact norm_eq_zero.1 this
  have hp0 : p = stereoIncl F 0 := by
    apply Subtype.ext; apply Prod.ext
    · rw [stereoIncl_val_fst]; simp [hv0]
    · rw [stereoIncl_val_snd, norm_zero]; norm_num; exact hEq.symm
  exact hp ⟨0, Metric.mem_closedBall_self hδ0.le, hp0.symm⟩

omit [FiniteDimensional ℝ F] in
private lemma stereoReflectInv_mem_ball {δ : ℝ} (hδ0 : 0 < δ) {p : SphereComp F}
    (hp : p ∈ sphereComplBall F δ) :
    stereoReflectInv p ∈ Metric.ball (0 : F) (1 / δ) := by
  rw [Metric.mem_ball, dist_zero_right]
  by_cases hinf : p = sphereInfty F
  · subst hinf
    have hval : stereoReflectInv (sphereInfty F) = 0 := by
      simp [stereoReflectInv, sphereInfty_val]
    rw [hval, norm_zero]
    positivity
  · have hmem : p ∈ Set.range (stereoIncl F) := by rw [range_stereoIncl]; exact hinf
    obtain ⟨x, rfl⟩ := hmem
    have hgt : δ < ‖x‖ := by
      by_contra hle
      push Not at hle
      exact hp ⟨x, by simpa [Metric.mem_closedBall, dist_zero_right] using hle, rfl⟩
    have hx_pos : 0 < ‖x‖ := hδ0.trans hgt
    have hdenom : 0 < 1 + ‖x‖ ^ 2 := by positivity
    have h1 : 1 + (stereoIncl F x).1.2 = 2 * ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) := by
      rw [stereoIncl_val_snd]; field_simp; ring
    have hval : ‖stereoReflectInv (stereoIncl F x)‖ = 1 / ‖x‖ := by
      rw [stereoReflectInv, h1, stereoIncl_val_fst, smul_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      field_simp
    rw [hval]
    exact one_div_lt_one_div_of_lt hδ0 hgt

omit [FiniteDimensional ℝ F] in
private lemma sphereReflect_of_ball_mem {δ : ℝ} (hδ0 : 0 < δ) {y : F}
    (hy : y ∈ Metric.ball (0 : F) (1 / δ)) :
    (⟨((stereoIncl F y).1.1, -(stereoIncl F y).1.2), sphereReflect_sq (stereoIncl F y)⟩ :
      SphereComp F) ∈ sphereComplBall F δ := by
  rw [Metric.mem_ball, dist_zero_right] at hy
  rintro ⟨x, hx, hEq⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have h2 : (stereoIncl F x).1.2 = -(stereoIncl F y).1.2 :=
    congrArg (fun q : SphereComp F ↦ q.1.2) hEq
  rw [stereoIncl_val_snd, stereoIncl_val_snd, ← neg_div] at h2
  have hpos_x : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hpos_y : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have hmul : (‖x‖ ^ 2 - 1) * (1 + ‖y‖ ^ 2) = -(‖y‖ ^ 2 - 1) * (1 + ‖x‖ ^ 2) :=
    (div_eq_div_iff hpos_x.ne' hpos_y.ne').1 h2
  have hprod : ‖x‖ ^ 2 * ‖y‖ ^ 2 = 1 := by linarith
  have hxy : ‖x‖ * ‖y‖ = 1 := by
    have hsq : (‖x‖ * ‖y‖) ^ 2 = 1 ^ 2 := by rw [mul_pow, one_pow]; exact hprod
    nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg y)]
  have hlt : ‖x‖ * ‖y‖ < 1 := by
    calc ‖x‖ * ‖y‖ ≤ δ * ‖y‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg y)
      _ < δ * (1 / δ) := mul_lt_mul_of_pos_left hy hδ0
      _ = 1 := mul_one_div_cancel hδ0.ne'
  linarith

omit [FiniteDimensional ℝ F] in
/-- Reflection followed by inverse stereographic projection gives a homeomorphism
`sphereComplBall F δ ≃ₜ Metric.ball (0 : F) (1 / δ)`, proving `ContractibleSpace`. -/
private lemma contractibleSpace_sphereComplBall {δ : ℝ} (hδ0 : 0 < δ) :
    ContractibleSpace ↥(sphereComplBall F δ) := by
  let e : ↥(sphereComplBall F δ) ≃ₜ ↥(Metric.ball (0 : F) (1 / δ)) :=
    { toFun := fun p ↦ ⟨stereoReflectInv p.1, stereoReflectInv_mem_ball hδ0 p.2⟩
      invFun := fun y ↦ ⟨⟨((stereoIncl F y.1).1.1, -(stereoIncl F y.1).1.2),
          sphereReflect_sq (stereoIncl F y.1)⟩,
        sphereReflect_of_ball_mem hδ0 y.2⟩
      left_inv := fun p ↦ by
        apply Subtype.ext; apply Subtype.ext
        have hpos : 0 < 1 + p.1.1.2 := by linarith [sphereComplBall_snd_gt_neg_one hδ0 p.2]
        have hnorm_sq : ‖stereoReflectInv p.1‖ ^ 2 = (1 - p.1.1.2) / (1 + p.1.1.2) := by
          rw [stereoReflectInv, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow]
          have hsq : ‖p.1.1.1‖ ^ 2 = 1 - p.1.1.2 ^ 2 := by linarith [p.1.2]
          rw [hsq]; field_simp; ring
        have hdenom : 1 + ‖stereoReflectInv p.1‖ ^ 2 = 2 / (1 + p.1.1.2) := by
          rw [hnorm_sq]; field_simp; ring
        apply Prod.ext
        · change (stereoIncl F (stereoReflectInv p.1)).1.1 = p.1.1.1
          rw [stereoIncl_val_fst, hdenom, stereoReflectInv, smul_smul]
          have hc : 2 / (2 / (1 + p.1.1.2)) * (1 / (1 + p.1.1.2)) = 1 := by field_simp
          rw [hc, one_smul]
        · change -(stereoIncl F (stereoReflectInv p.1)).1.2 = p.1.1.2
          rw [stereoIncl_val_snd, hnorm_sq]
          field_simp; ring
      right_inv := fun y ↦ by
        apply Subtype.ext
        change (1 / (1 + -(stereoIncl F y.1).1.2)) • (stereoIncl F y.1).1.1 = y.1
        have hpos : 0 < 1 + ‖y.1‖ ^ 2 := by positivity
        rw [stereoIncl_val_snd, stereoIncl_val_fst, smul_smul]
        have hc : 1 / (1 + -((‖y.1‖ ^ 2 - 1) / (1 + ‖y.1‖ ^ 2))) *
            (2 / (1 + ‖y.1‖ ^ 2)) = 1 := by
          field_simp; ring
        rw [hc, one_smul]
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hval : Continuous (fun p : ↥(sphereComplBall F δ) ↦ p.1.1) :=
          continuous_subtype_val.comp continuous_subtype_val
        refine Continuous.smul ?_ (continuous_fst.comp hval)
        refine continuous_const.div (continuous_const.add (continuous_snd.comp hval)) fun p ↦ ?_
        linarith [sphereComplBall_snd_gt_neg_one hδ0 p.2]
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        have hs : Continuous (fun y : ↥(Metric.ball (0 : F) (1 / δ)) ↦ (stereoIncl F y.1).1) :=
          continuous_subtype_val.comp ((stereoIncl F).hom.continuous.comp continuous_subtype_val)
        exact (continuous_fst.comp hs).prodMk (continuous_snd.comp hs).neg }
  exact e.contractibleSpace_iff.2
    ((convex_ball (0 : F) (1 / δ)).contractibleSpace (Metric.nonempty_ball.2 (by positivity)))

/-- One-step excision:
`(j_B ⊗ 𝟙 U) : (B₁(F) × U, (B₁(F) \ K_δ) × U) ⟶ (SphereComp F × U, A_S × U)`
induces an isomorphism on relative singular cohomology for EVERY `U : TopCat.{0}`. -/
private lemma isIso_singularCohomologyMap_unitBallSphereProd
    {δ : ℝ} (hδ1 : δ < 1) (U : TopCat.{0}) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
      (TopPair.ofSubsetMap (unitBallSphereIncl F ⊗ₘ 𝟙 U)
        (TopCat.mapsTo_tensorHom_preimage_fst (unitBallSphereIncl F) (𝟙 U)
          (mapsTo_unitBallSphereIncl F δ))) n) := by
  let f := TopPair.ofSubsetMap (unitBallSphereIncl F ⊗ₘ 𝟙 U)
    (TopCat.mapsTo_tensorHom_preimage_fst (unitBallSphereIncl F) (𝟙 U)
      (mapsTo_unitBallSphereIncl F δ))
  have hf_eq : TopPair.Hom.fst f = unitBallSphereIncl F ⊗ₘ 𝟙 U := TopPair.ofSubsetMap_fst _ _
  have hf_open : IsOpenEmbedding (TopPair.Hom.fst f) := by
    rw [hf_eq]
    exact (isOpenEmbedding_unitBallSphereIncl F).prodMap IsOpenEmbedding.id
  refine TopPair.isIso_singularCohomologyMap_of_open_cover f hf_open.isEmbedding ?_
    ![fst (TopCat.of (SphereComp F)) U ⁻¹' sphereComplBall F δ,
      Set.range (TopPair.Hom.fst f)] ?_ ?_ ?_ n
  · rintro ⟨w, u⟩ ⟨⟨⟨p, u'⟩, hp⟩, heq⟩
    rw [hf_eq] at heq
    have hpw : p = unitBallSphereIncl F w := congrArg Prod.fst heq
    have hw : w ∈ unitBallComplClosedBall F δ := fun hmem ↦ by
      apply hp
      rw [hpw]
      exact ⟨w.1, hmem, rfl⟩
    exact ⟨⟨(w, u), hw⟩, rfl⟩
  · intro i
    fin_cases i
    · exact (isOpen_sphereComplBall F δ).preimage
        (fst (TopCat.of (SphereComp F)) U).hom.continuous
    · exact hf_open.isOpen_range
  · refine Set.eq_univ_of_forall fun ⟨p, u⟩ ↦ ?_
    by_cases hp : p ∈ sphereComplBall F δ
    · exact Set.mem_iUnion.2 ⟨0, hp⟩
    · rw [Set.notMem_compl_iff] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      refine Set.mem_iUnion.2 ⟨1, ⟨(⟨x, Metric.closedBall_subset_ball hδ1 hx⟩, u), ?_⟩⟩
      rw [hf_eq]; rfl
  · intro i
    fin_cases i
    · exact Or.inl fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩
    · exact Or.inr fun _ hx ↦ hx

omit [FiniteDimensional ℝ F] in
/-- For `A_S = sphereComplBall F δ`, `snd : A_S × U ⟶ U` is a homotopy equivalence, so the
subspace restriction `i_A^*` satisfies `snd^* ≫ i_A^* = snd_A^*` (an isomorphism), hence
`π : H^n(SphereComp F × U, A_S × U) ⟶ H^n(SphereComp F × U)` is injective
with image `ker(i_A^*)`. -/
private lemma isIso_snd_sphereComplBall_prod {δ : ℝ} (hδ0 : 0 < δ) (U : TopCat.{0}) (n : ℕ) :
    IsIso (TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
      ((TopPair.ofSubset (fst (TopCat.of (SphereComp F)) U ⁻¹' sphereComplBall F δ)).map ≫
        snd (TopCat.of (SphereComp F)) U) n) := by
  have : ContractibleSpace ↥(sphereComplBall F δ) := contractibleSpace_sphereComplBall hδ0
  let P := TopPair.ofSubset (fst (TopCat.of (SphereComp F)) U ⁻¹' sphereComplBall F δ)
  let p_snd : P.snd ⟶ U := P.map ≫ snd (TopCat.of (SphereComp F)) U
  let a₀ : ↥(sphereComplBall F δ) := ⟨sphereInfty F, sphereInfty_mem_sphereComplBall F δ⟩
  let s_U : U ⟶ P.snd := TopCat.ofHom ⟨fun u ↦ ⟨(sphereInfty F, u),
      sphereInfty_mem_sphereComplBall F δ⟩,
    (continuous_const.prodMk continuous_id).subtype_mk _⟩
  have hs_comp : s_U ≫ p_snd = 𝟙 U := by
    apply TopCat.hom_ext; ext u; rfl
  obtain ⟨y₀, ⟨H₀⟩⟩ :=
    (contractible_iff_id_nullhomotopic ↥(sphereComplBall F δ)).1 inferInstance
  obtain ⟨γ⟩ := PathConnectedSpace.joined y₀ a₀
  let H_const : ContinuousMap.Homotopy (ContinuousMap.const ↥(sphereComplBall F δ) y₀)
      (ContinuousMap.const ↥(sphereComplBall F δ) a₀) :=
    { toFun := fun tp ↦ γ tp.1
      continuous_toFun := γ.continuous.comp continuous_fst
      map_zero_left := fun _ ↦ γ.source
      map_one_left := fun _ ↦ γ.target }
  let H_A := H₀.trans H_const
  let H_prod : ContinuousMap.Homotopy (ContinuousMap.id P.snd) (p_snd ≫ s_U).hom :=
    { toFun := fun tp ↦ ⟨((H_A (tp.1, ⟨(tp.2.1).1, tp.2.2⟩)).1, (tp.2.1).2),
        (H_A (tp.1, ⟨(tp.2.1).1, tp.2.2⟩)).2⟩
      continuous_toFun := by
        have hproj : Continuous (fun tp : unitInterval × P.snd ↦ P.map tp.2) :=
          P.map.hom.continuous.comp continuous_snd
        have hA : Continuous (fun tp : unitInterval × P.snd ↦
            H_A (tp.1, ⟨(P.map tp.2).1, tp.2.2⟩)) :=
          H_A.continuous.comp (continuous_fst.prodMk
            ((continuous_fst.comp hproj).subtype_mk _))
        exact ((continuous_subtype_val.comp hA).prodMk (continuous_snd.comp hproj)).subtype_mk _
      map_zero_left := fun x ↦ by
        apply Subtype.ext; apply Prod.ext
        · exact congrArg Subtype.val (H_A.map_zero_left ⟨x.1.1, x.2⟩)
        · rfl
      map_one_left := fun x ↦ by
        apply Subtype.ext; apply Prod.ext
        · exact congrArg Subtype.val (H_A.map_one_left ⟨x.1.1, x.2⟩)
        · rfl }
  refine ⟨TopCat.singularCohomologyMap s_U n, ?_, ?_⟩
  · rw [← TopCat.singularCohomologyMap_comp, hs_comp, TopCat.singularCohomologyMap_id]
  · rw [← TopCat.singularCohomologyMap_comp]
    have hH := TopCat.Homotopy.congr_singularCohomologyMap H_prod ratMod ℚ ratMod n
    exact hH.symm.trans (TopCat.singularCohomologyMap_id P.snd n)

omit [FiniteDimensional ℝ F] in
private lemma mono_singularCohomologyπ_sphereComplBall_prod {δ : ℝ} (hδ0 : 0 < δ)
    (U : TopCat.{0}) (n : ℕ) :
    Mono ((TopPair.ofSubset
        (fst (TopCat.of (SphereComp F)) U ⁻¹' sphereComplBall F δ)).singularCohomologyπ
      ratMod ℚ ratMod n) := by
  let P := TopPair.ofSubset (fst (TopCat.of (SphereComp F)) U ⁻¹' sphereComplBall F δ)
  cases n with
  | zero => infer_instance
  | succ m =>
    have hiso := isIso_snd_sphereComplBall_prod (F := F) hδ0 U m
    have hfac : TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
          (snd (TopCat.of (SphereComp F)) U) m ≫
        TopCat.singularCohomologyMap P.map m =
        TopCat.singularCohomologyMap (P.map ≫ snd (TopCat.of (SphereComp F)) U) m :=
      (TopCat.singularCohomologyMap_comp _ _ m).symm
    have hepi : Epi (TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod) P.map m) :=
      epi_of_epi_fac hfac
    have hδ0' : P.singularCohomologyδ ratMod ℚ ratMod m (m + 1) rfl = 0 :=
      (cancel_epi (TopCat.singularCohomologyMap P.map m)).1
        ((P.singularCohomologyMap_comp_singularCohomologyδ ratMod ℚ ratMod m (m + 1) rfl).trans
          comp_zero.symm)
    exact (P.singularCohomology_exact_relative ratMod ℚ ratMod m (m + 1) rfl).mono_g hδ0'

/-- Base case `(U, ∅)` of Thom vanishing: for `0 < δ < 1`, any `U : TopCat.{0}`, and
`n < Module.finrank ℝ F`, the relative cohomology `H^n(B₁(F) × U, (B₁(F) \ K_δ) × U; ℚ)`
vanishes. -/
theorem isZero_singularCohomology_unitBall_prod_empty_lt
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (U : TopCat.{0}) {n : ℕ}
    (hn : n < Module.finrank ℝ F) :
    IsZero ((TopPair.ofSubset
      (fst (TopCat.of (UnitBall F)) U ⁻¹' unitBallComplClosedBall F δ)).singularCohomology
      ratMod ℚ ratMod n) := by
  obtain ⟨d, hd⟩ : ∃ d, Module.finrank ℝ F = d + 1 :=
    ⟨Module.finrank ℝ F - 1, by omega⟩
  have := isIso_singularCohomologyMap_unitBallSphereProd (F := F) hδ1 U n
  let P := TopPair.ofSubset (fst (TopCat.of (SphereComp F)) U ⁻¹' sphereComplBall F δ)
  suffices hS : IsZero (P.singularCohomology ratMod ℚ ratMod n) from
    hS.of_iso (asIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
      (TopPair.ofSubsetMap (unitBallSphereIncl F ⊗ₘ 𝟙 U)
        (TopCat.mapsTo_tensorHom_preimage_fst (unitBallSphereIncl F) (𝟙 U)
          (mapsTo_unitBallSphereIncl F δ))) n)).symm
  have := mono_singularCohomologyπ_sphereComplBall_prod (F := F) hδ0 U n
  have := isIso_snd_sphereComplBall_prod (F := F) hδ0 U n
  let e_S : TopCat.of (SphereComp F) ≅ TopCat.sphere.{0} (d + 1) :=
    TopCat.isoOfHomeo (sphereCompHomeoTopCatSphere F) ≪≫ eqToIso (by rw [hd])
  have hpath : PathConnectedSpace (TopCat.sphere.{0} (d + 1)) :=
    TauCeti.TopCat.pathConnectedSpace_diskBoundary (by omega)
  have hproj : ∀ p, Projective (((singularHomologyFunctor (ModuleCat.{0} ℚ) p).obj
      (𝟙_ (ModuleCat.{0} ℚ))).obj (TopCat.sphere.{0} (d + 1))) := fun _ ↦
    projective_moduleCat_rat _
  rw [ModuleCat.isZero_iff_subsingleton, subsingleton_iff_forall_eq 0]
  intro x
  apply (ModuleCat.mono_iff_injective (P.singularCohomologyπ ratMod ℚ ratMod n)).1 inferInstance
  rw [map_zero]
  let φ : (TopCat.of (SphereComp F) ⊗ U).singularCohomology ratMod ℚ ratMod n :=
    P.singularCohomologyπ ratMod ℚ ratMod n x
  let mP : P.snd ⟶ TopCat.of (SphereComp F) ⊗ U := P.map
  have hφ_ker : TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod) mP n φ = 0 :=
    ConcreteCategory.congr_hom
      (P.singularCohomologyπ_comp_singularCohomologyMap ratMod ℚ ratMod n) x
  let ψ := TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
    (e_S.inv ⊗ₘ 𝟙 U) n φ
  have hψ_range : ψ ∈ LinearMap.range
      (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℚ)) (k := ℚ) (M := ratMod)
        (snd (TopCat.sphere.{0} (d + 1)) U) n).hom := by
    rw [TopCat.mem_range_singularCohomologyMap_snd_iff]
    intro p q hpq z hp
    obtain _ | p' := p
    · exact absurd rfl hp
    · have hz0 : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) (p' + 1)).obj
          (𝟙_ (ModuleCat.{0} ℚ))).obj (TopCat.sphere.{0} (d + 1))) :=
        TauCeti.isZero_singularHomologyFunctor_topCatSphere_of_ne (𝟙_ (ModuleCat.{0} ℚ))
          (n := d + 1) (q := p') (by omega)
      have : Subsingleton _ := ModuleCat.subsingleton_of_isZero hz0
      rw [Subsingleton.elim z 0, map_zero, LinearMap.zero_apply]
  obtain ⟨b, hb⟩ := hψ_range
  have hφ_snd : φ = TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
      (snd (TopCat.of (SphereComp F)) U) n b := by
    have h1 := congrArg (TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
      (e_S.hom ⊗ₘ 𝟙 U) n) hb.symm
    have hL : TopCat.singularCohomologyMap (e_S.hom ⊗ₘ 𝟙 U) n ψ = φ := by
      dsimp only [ψ]
      rw [← topCat_singularCohomologyMap_comp_apply, MonoidalCategory.tensorHom_comp_tensorHom,
        e_S.hom_inv_id, Category.comp_id, MonoidalCategory.id_tensorHom_id,
        TopCat.singularCohomologyMap_id, ModuleCat.id_apply]
    have hR : TopCat.singularCohomologyMap (e_S.hom ⊗ₘ 𝟙 U) n
        (TopCat.singularCohomologyMap (snd (TopCat.sphere.{0} (d + 1)) U) n b) =
        TopCat.singularCohomologyMap (snd (TopCat.of (SphereComp F)) U) n b := by
      rw [← topCat_singularCohomologyMap_comp_apply, tensorHom_snd, Category.comp_id]
    exact hL.symm.trans (h1.trans hR)
  have hb0 : b = 0 := by
    have : IsIso (TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
        (mP ≫ snd (TopCat.of (SphereComp F)) U) n) :=
      isIso_snd_sphereComplBall_prod (F := F) hδ0 U n
    apply (ConcreteCategory.bijective_of_isIso
      (TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
        (mP ≫ snd (TopCat.of (SphereComp F)) U) n)).1
    rw [topCat_singularCohomologyMap_comp_apply, ← hφ_snd, hφ_ker, map_zero]
  exact hφ_snd.trans (by rw [hb0, map_zero]; rfl)

/-- Base case `(U, ∅)` of the product Thom isomorphism: `relProdCross (thomClassUnitBall F hδ0)`
is an isomorphism
`H^m(U, ∅; ℚ) ≅ H^{r + m}(B₁(F) × U, (B₁(F) \ K_δ) × U ∪ B₁(F) × ∅; ℚ)`. -/
theorem isIso_relProdCross_unitBall_empty {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (U : TopCat.{0}) (m : ℕ) :
    IsIso (ModuleCat.ofHom (relProdCross (TopCat.of (UnitBall F)) U
      (isOpen_unitBallComplClosedBall F δ) isOpen_empty
      (Module.finrank ℝ F) m (Module.finrank ℝ F + m) rfl (thomClassUnitBall F hδ0))) := by
  let B₁ := TopCat.of (UnitBall F)
  let r := Module.finrank ℝ F
  cases hr : r with
  | zero =>
    have hsub : Subsingleton F := Module.finrank_zero_iff.1 hr
    have huniq : Unique (UnitBall F) :=
      { default := unitBallZero F
        uniq := fun x ↦ Subtype.ext ((Subsingleton.elim x.1 0).trans (unitBallZero_val F).symm) }
    have hB_empty : unitBallComplClosedBall F δ = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
      rw [Subsingleton.elim x.1 0]
      exact Metric.mem_closedBall_self hδ0.le
    have hBU_empty : fst B₁ U ⁻¹' unitBallComplClosedBall F δ ∪
        snd B₁ U ⁻¹' (∅ : Set U) = ∅ := by
      rw [hB_empty]; simp
    have hE1 : IsEmpty (TopPair.ofSubset (unitBallComplClosedBall F δ)).snd := by
      rw [hB_empty]; exact Subtype.isEmpty_false
    have hE2 : IsEmpty (TopPair.ofSubset (fst B₁ U ⁻¹' unitBallComplClosedBall F δ ∪
        snd B₁ U ⁻¹' (∅ : Set U))).snd := by
      rw [hBU_empty]; exact Subtype.isEmpty_false
    have hE3 : IsEmpty (TopPair.ofSubset (∅ : Set U)).snd := Subtype.isEmpty_false
    let πB : (TopPair.ofSubset (unitBallComplClosedBall F δ)).singularCohomology
        ratMod ℚ ratMod 0 ⟶ B₁.singularCohomology ratMod ℚ ratMod 0 :=
      (TopPair.ofSubset (unitBallComplClosedBall F δ)).singularCohomologyπ ratMod ℚ ratMod 0
    let πU : (TopPair.ofSubset (∅ : Set U)).singularCohomology ratMod ℚ ratMod m ⟶
        U.singularCohomology ratMod ℚ ratMod m :=
      (TopPair.ofSubset (∅ : Set U)).singularCohomologyπ ratMod ℚ ratMod m
    let πBU : (TopPair.ofSubset (fst B₁ U ⁻¹' unitBallComplClosedBall F δ ∪
          snd B₁ U ⁻¹' (∅ : Set U))).singularCohomology ratMod ℚ ratMod (0 + m) ⟶
        (B₁ ⊗ U).singularCohomology ratMod ℚ ratMod (0 + m) :=
      (TopPair.ofSubset (fst B₁ U ⁻¹' unitBallComplClosedBall F δ ∪
        snd B₁ U ⁻¹' (∅ : Set U))).singularCohomologyπ ratMod ℚ ratMod (0 + m)
    have hπB_iso : IsIso πB := TopPair.isIso_singularCohomologyπ_of_isEmpty _ _ _ _ _
    have hπU_iso : IsIso πU := TopPair.isIso_singularCohomologyπ_of_isEmpty _ _ _ _ _
    have hπBU_iso : IsIso πBU := TopPair.isIso_singularCohomologyπ_of_isEmpty _ _ _ _ _
    let τ₀ : (TopPair.ofSubset (unitBallComplClosedBall F δ)).singularCohomology
        ratMod ℚ ratMod 0 :=
      hr ▸ thomClassUnitBall F hδ0
    have hτ₀_ne : τ₀ ≠ 0 := by
      intro h0
      have hcast0 : ∀ (r' : ℕ) (hrr : r' = 0)
          (τ : (TopPair.ofSubset (unitBallComplClosedBall F δ)).singularCohomology
            ratMod ℚ ratMod r'), (hrr ▸ τ) = 0 → τ = 0 := by
        rintro _ rfl _ h; exact h
      exact thomClassUnitBall_ne_zero hδ0 hδ1 (hcast0 r hr (thomClassUnitBall F hδ0) h0)
    let ePt := TauCeti.singularCohomologyPointZeroIso ratMod ℚ ratMod B₁
    let f₀ : ratMod ⟶ ratMod := ePt.hom (πB τ₀)
    let c : ℚ := f₀.hom 1
    have hf₀ : f₀ = c • 𝟙 ratMod := by
      refine ModuleCat.hom_ext (LinearMap.ext fun q ↦ ?_)
      change f₀.hom q = c * q
      have h1 : f₀.hom q = f₀.hom (q • (1 : ℚ)) := by simp
      rw [h1, map_smul]
      change q * c = c * q
      exact mul_comm q c
    have hc : c ≠ 0 := by
      intro hc0
      have hf0 : f₀ = 0 := by rw [hf₀, hc0, zero_smul]
      have hπ0 : πB τ₀ = 0 :=
        (ConcreteCategory.bijective_of_isIso ePt.hom).1 (hf0.trans (map_zero _).symm)
      exact hτ₀_ne ((ConcreteCategory.bijective_of_isIso πB).1 (hπ0.trans (map_zero _).symm))
    have hα : πB τ₀ = c • ((B₁.singularCochainComplex ratMod ℚ ratMod).homologyπ 0
        (B₁.constSingularCocycle ℚ (𝟙 ratMod))) := by
      have h1 := ePt.hom_inv_id_apply (πB τ₀)
      rw [← h1]
      change ePt.inv f₀ = _
      rw [hf₀, map_smul, TauCeti.singularCohomologyPointZeroIso_inv_apply]
    have hfst_α : TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
        (fst B₁ U) 0 (πB τ₀) =
        c • (((B₁ ⊗ U).singularCochainComplex ratMod ℚ ratMod).homologyπ 0
          ((B₁ ⊗ U).constSingularCocycle ℚ (𝟙 ratMod))) := by
      rw [hα, map_smul, TopCat.singularCohomologyMap_homologyπ_constSingularCocycle]
    let e_snd : B₁ ⊗ U ≅ U :=
      { hom := snd B₁ U
        inv := TopCat.ofHom ⟨fun u ↦ (unitBallZero F, u),
          continuous_const.prodMk continuous_id⟩
        hom_inv_id := TopCat.hom_ext
          (ContinuousMap.ext fun p ↦ Prod.ext (Subsingleton.elim _ _) rfl)
        inv_hom_id := TopCat.hom_ext (ContinuousMap.ext fun _ ↦ rfl) }
    have hsnd_iso : IsIso (TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
        (snd B₁ U) m) :=
      ⟨TopCat.singularCohomologyMap e_snd.inv m,
        by rw [← TopCat.singularCohomologyMap_comp, e_snd.inv_hom_id,
          TopCat.singularCohomologyMap_id],
        by rw [← TopCat.singularCohomologyMap_comp, e_snd.hom_inv_id,
          TopCat.singularCohomologyMap_id]⟩
    -- Compare `πBU ∘ relProdCross = c • (snd^* ∘ πU)`.
    suffices h0 : IsIso (ModuleCat.ofHom (relProdCross B₁ U
        (isOpen_unitBallComplClosedBall F δ) isOpen_empty 0 m (0 + m) rfl τ₀)) by
      have hcast : ∀ (r' : ℕ) (hrr : r' = 0)
          (τ : (TopPair.ofSubset (unitBallComplClosedBall F δ)).singularCohomology
            ratMod ℚ ratMod r'),
          (hrr ▸ τ) = τ₀ →
          IsIso (ModuleCat.ofHom (relProdCross B₁ U
            (isOpen_unitBallComplClosedBall F δ) isOpen_empty r' m (r' + m) rfl τ)) := by
        rintro r' rfl τ rfl; exact h0
      exact hcast r hr (thomClassUnitBall F hδ0) rfl
    let hEq0m : (B₁ ⊗ U).singularCohomology ratMod ℚ ratMod m =
        (B₁ ⊗ U).singularCohomology ratMod ℚ ratMod (0 + m) := by simp
    have hcomp : ModuleCat.ofHom (relProdCross B₁ U
          (isOpen_unitBallComplClosedBall F δ) isOpen_empty 0 m (0 + m) rfl τ₀) ≫ πBU =
        c • (πU ≫ TopCat.singularCohomologyMap (snd B₁ U) m ≫ eqToHom hEq0m) := by
      ext β
      simp only [ConcreteCategory.comp_apply, ModuleCat.hom_ofHom]
      have hπ := TopCat.singularCohomologyπ_singularRelativeCup ℚ
        (λ_ ratMod).inv (λ_ ratMod).hom
        (fst B₁ U ⁻¹' unitBallComplClosedBall F δ) (snd B₁ U ⁻¹' (∅ : Set U))
        (TopCat.isOpen_subtypeVal_preimage_preimage_fst_union (isOpen_unitBallComplClosedBall F δ))
        (TopCat.isOpen_subtypeVal_preimage_preimage_snd_union isOpen_empty) 0 m (0 + m) rfl
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (fst B₁ U) (Set.mapsTo_preimage _ _))
          0 τ₀)
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (snd B₁ U) (Set.mapsTo_preimage _ _))
          m β)
      have h1 := ConcreteCategory.congr_hom
        (TopPair.singularCohomologyπ_naturality (R := ratMod) (k := ℚ) (M := ratMod)
          (TopPair.ofSubsetMap (fst B₁ U) (Set.mapsTo_preimage _ _)) 0) τ₀
      have h2 := ConcreteCategory.congr_hom
        (TopPair.singularCohomologyπ_naturality (R := ratMod) (k := ℚ) (M := ratMod)
          (TopPair.ofSubsetMap (snd B₁ U) (Set.mapsTo_preimage _ _)) m) β
      rw [TopPair.ofSubsetMap_fst] at h1 h2
      simp only [ConcreteCategory.comp_apply] at h1 h2
      change πBU (relProdCross B₁ U (isOpen_unitBallComplClosedBall F δ) isOpen_empty
          0 m (0 + m) rfl τ₀ β) =
        c • (eqToHom hEq0m (TopCat.singularCohomologyMap (snd B₁ U) m (πU β)))
      refine (congrArg πBU (relProdCross_apply B₁ U (isOpen_unitBallComplClosedBall F δ)
        isOpen_empty 0 m (0 + m) rfl τ₀ β)).trans (hπ.trans ?_)
      rw [← h1, ← h2]
      change (B₁ ⊗ U).singularCup ℚ (λ_ ratMod).inv (λ_ ratMod).hom 0 m (0 + m) rfl
          (TopCat.singularCohomologyMap (fst B₁ U) 0 (πB τ₀))
          (TopCat.singularCohomologyMap (snd B₁ U) m (πU β)) = _
      rw [hfst_α, map_smul, LinearMap.smul_apply]
      congr 1
      have h0m : ∀ (k : ℕ) (hk : m = k),
          (B₁ ⊗ U).singularCup ℚ (λ_ ratMod).inv (λ_ ratMod).hom 0 m k (by omega)
            (((B₁ ⊗ U).singularCochainComplex ratMod ℚ ratMod).homologyπ 0
              ((B₁ ⊗ U).constSingularCocycle ℚ (𝟙 ratMod)))
            (TopCat.singularCohomologyMap (snd B₁ U) m (πU β)) =
          eqToHom (by rw [hk] : (B₁ ⊗ U).singularCohomology ratMod ℚ ratMod m =
              (B₁ ⊗ U).singularCohomology ratMod ℚ ratMod k)
            (TopCat.singularCohomologyMap (snd B₁ U) m (πU β)) := by
        rintro _ rfl
        simp only [eqToHom_refl, ModuleCat.id_apply]
        exact (B₁ ⊗ U).singularCup_constSingularCocycle_left ℚ (u := (λ_ ratMod).inv)
          (μ := (λ_ ratMod).hom) (e := 𝟙 ratMod) (η := 𝟙 ratMod) (by simp) (by simp)
          (zero_add m) (TopCat.singularCohomologyMap (snd B₁ U) m (πU β))
      exact h0m (0 + m) (zero_add m).symm
    have hc_iso : IsIso (c • (πU ≫ TopCat.singularCohomologyMap (snd B₁ U) m ≫
        eqToHom hEq0m)) := by
      have hinner : IsIso (πU ≫ TopCat.singularCohomologyMap (snd B₁ U) m ≫ eqToHom hEq0m) :=
        @IsIso.comp_isIso _ _ _ _ _ _ _ hπU_iso
          (@IsIso.comp_isIso _ _ _ _ _ _ _ hsnd_iso inferInstance)
      refine ⟨c⁻¹ • inv (πU ≫ TopCat.singularCohomologyMap (snd B₁ U) m ≫
          eqToHom hEq0m), ?_, ?_⟩
      · rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
          IsIso.hom_inv_id]
      · rw [Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
          IsIso.inv_hom_id]
    have : IsIso (ModuleCat.ofHom (relProdCross B₁ U
        (isOpen_unitBallComplClosedBall F δ) isOpen_empty 0 m (0 + m) rfl τ₀) ≫ πBU) := by
      rw [hcomp]; exact hc_iso
    exact IsIso.of_isIso_comp_right _ πBU
  | succ d =>
    have hcontr : ContractibleSpace ↥(sphereComplBall F δ) :=
      contractibleSpace_sphereComplBall hδ0
    let S := TopCat.of (SphereComp F)
    let j_B := unitBallSphereIncl F
    have hj_maps := mapsTo_unitBallSphereIncl F δ
    -- Excision on `(B₁, B₁ \ K_δ) ⟶ (S, A_S)` (single factor).
    let K_B : Compacts B₁ := ⟨unitBallClosedBall F δ, isCompact_unitBallClosedBall F hδ1⟩
    have hK_S : ((K_B.map j_B j_B.hom.continuous : Compacts S) : Set S)ᶜ =
        sphereComplBall F δ := by
      refine congrArg compl (Set.ext fun p ↦ ⟨?_, ?_⟩)
      · rintro ⟨w, hw, rfl⟩; exact ⟨w.1, hw, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, Metric.closedBall_subset_ball hδ1 hx⟩, hx, rfl⟩
    have hjB_iso : IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
        (TopPair.ofSubsetMap j_B hj_maps) r) := by
      let e := ofSubsetIsoEq hK_S
      have hfac : TopPair.ofSubsetMap j_B hj_maps =
          TopPair.ofSubsetMap j_B
            (TopCat.mapsTo_compl_compacts_map
              (isOpenEmbedding_unitBallSphereIncl F).injective K_B) ≫
            e.hom :=
        (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.comp_id _)).symm
      rw [hfac, TopPair.singularCohomologyMap_comp]
      have := TopCat.isIso_singularCohomologyMap_ofSubsetMap_compl_compacts_map
        (R := ratMod) (k := ℚ) (M := ratMod) (isOpenEmbedding_unitBallSphereIncl F) K_B r
      have : IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod) e.hom r) :=
        ⟨TopPair.singularCohomologyMap e.inv r,
          by rw [← TopPair.singularCohomologyMap_comp, e.inv_hom_id,
            TopPair.singularCohomologyMap_id],
          by rw [← TopPair.singularCohomologyMap_comp, e.hom_inv_id,
            TopPair.singularCohomologyMap_id]⟩
      exact IsIso.comp_isIso
    let τ_S := inv (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
        (TopPair.ofSubsetMap j_B hj_maps) r) (thomClassUnitBall F hδ0)
    have hτ_S_pull : TopPair.singularCohomologyMap (TopPair.ofSubsetMap j_B hj_maps) r τ_S =
        thomClassUnitBall F hδ0 :=
      ConcreteCategory.congr_hom (IsIso.inv_hom_id _) (thomClassUnitBall F hδ0)
    have hτ_S_ne : τ_S ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hτ_S_pull
      exact thomClassUnitBall_ne_zero hδ0 hδ1 hτ_S_pull.symm
    -- Identify `π_S τ_S = c₀ • θ_S` with `c₀ ≠ 0`.
    let e_S : S ≅ TopCat.sphere.{0} (d + 1) :=
      TopCat.isoOfHomeo (sphereCompHomeoTopCatSphere F) ≪≫
        eqToIso (by change TopCat.sphere.{0} r = _; rw [hr])
    let θ_sph : (TopCat.sphere.{0} (d + 1)).singularCohomology ratMod ℚ ratMod (d + 1) :=
      (TauCeti.singularCohomologyTopCatSphereEquiv ℚ ratMod d).symm (1 : ℚ)
    let hSr : S.singularCohomology ratMod ℚ ratMod (d + 1) =
        S.singularCohomology ratMod ℚ ratMod r := by rw [hr]
    let θ_S : S.singularCohomology ratMod ℚ ratMod r :=
      eqToHom hSr (TopCat.singularCohomologyMap e_S.hom (d + 1) θ_sph)
    let P_S := TopPair.ofSubset (sphereComplBall F δ)
    have hπS_mono : Mono (P_S.singularCohomologyπ ratMod ℚ ratMod r) := by
      have hcontrS : ContractibleSpace P_S.snd := hcontr
      have hδ0' : P_S.singularCohomologyδ ratMod ℚ ratMod d r (by omega) = 0 := by
        cases d with
        | zero =>
          obtain ⟨y₀, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic P_S.snd).1 hcontrS
          let cMap : P_S.fst ⟶ P_S.snd := TopCat.ofHom (ContinuousMap.const P_S.fst y₀)
          have hsec : TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod) cMap 0 ≫
              TopCat.singularCohomologyMap P_S.map 0 = 𝟙 _ := by
            have hcomp_c : P_S.map ≫ cMap = TopCat.ofHom (ContinuousMap.const P_S.snd y₀) :=
              TopCat.hom_ext (ContinuousMap.ext fun _ ↦ rfl)
            rw [← TopCat.singularCohomologyMap_comp, hcomp_c]
            have hH := TopCat.Homotopy.congr_singularCohomologyMap H ratMod ℚ ratMod 0
            exact hH.symm.trans (TopCat.singularCohomologyMap_id P_S.snd 0)
          have : Epi (TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
              P_S.map 0) := epi_of_epi_fac hsec
          exact (cancel_epi _).1 <|
            (P_S.singularCohomologyMap_comp_singularCohomologyδ
              ratMod ℚ ratMod 0 r (by omega)).trans comp_zero.symm
        | succ d' =>
          exact (TauCeti.isZero_singularCohomology_of_contractibleSpace ratMod ℚ ratMod
            P_S.snd (Nat.succ_ne_zero d')).eq_of_src _ _
      exact (P_S.singularCohomology_exact_relative ratMod ℚ ratMod d r (by omega)).mono_g hδ0'
    let ω_S : S.singularCohomology ratMod ℚ ratMod r :=
      P_S.singularCohomologyπ ratMod ℚ ratMod r τ_S
    have hω_ne : ω_S ≠ 0 := fun h0 ↦ hτ_S_ne
      ((ModuleCat.mono_iff_injective _).1 hπS_mono (h0.trans (map_zero _).symm))
    let c₀ : ℚ := TauCeti.singularCohomologyTopCatSphereEquiv ℚ ratMod d
      (TopCat.singularCohomologyMap e_S.inv (d + 1) (eqToHom hSr.symm ω_S))
    have hω_eq : ω_S = c₀ • θ_S := by
      have h1 : TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
          e_S.inv (d + 1) (eqToHom hSr.symm ω_S) = c₀ • θ_sph := by
        apply (TauCeti.singularCohomologyTopCatSphereEquiv ℚ ratMod d).injective
        rw [map_smul]
        change c₀ = c₀ * (TauCeti.singularCohomologyTopCatSphereEquiv ℚ ratMod d) θ_sph
        simp [θ_sph]
      have h2 := congrArg (TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
        e_S.hom (d + 1)) h1
      rw [← topCat_singularCohomologyMap_comp_apply, e_S.hom_inv_id,
        TopCat.singularCohomologyMap_id, ModuleCat.id_apply, map_smul] at h2
      have h3 := congrArg (eqToHom hSr) h2
      rw [← ConcreteCategory.comp_apply, eqToHom_trans, eqToHom_refl, ModuleCat.id_apply,
        map_smul] at h3
      exact h3
    have hc₀ : c₀ ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hω_eq; exact hω_ne hω_eq
    -- Prove `relProdCross S U τ_S` is an isomorphism, then transfer along `(j_B ⊗ 𝟙 U)^*`.
    let P_SU := TopPair.ofSubset
      (fst S U ⁻¹' sphereComplBall F δ ∪ snd S U ⁻¹' (∅ : Set U))
    let P_SU0 := TopPair.ofSubset (fst S U ⁻¹' sphereComplBall F δ)
    have hset_eq : (fst S U ⁻¹' sphereComplBall F δ ∪ snd S U ⁻¹' (∅ : Set U)) =
        fst S U ⁻¹' sphereComplBall F δ := by simp
    let e_pair : P_SU ≅ P_SU0 := ofSubsetIsoEq hset_eq
    let πSU : P_SU.singularCohomology ratMod ℚ ratMod (r + m) ⟶
        (S ⊗ U).singularCohomology ratMod ℚ ratMod (r + m) :=
      P_SU.singularCohomologyπ ratMod ℚ ratMod (r + m)
    have hπSU_mono : Mono πSU := by
      let πSU0 : P_SU0.singularCohomology ratMod ℚ ratMod (r + m) ⟶
          (S ⊗ U).singularCohomology ratMod ℚ ratMod (r + m) :=
        P_SU0.singularCohomologyπ ratMod ℚ ratMod (r + m)
      have : Mono πSU0 := mono_singularCohomologyπ_sphereComplBall_prod (F := F) hδ0 U (r + m)
      have hnat := TopPair.singularCohomologyπ_naturality (R := ratMod) (k := ℚ) (M := ratMod)
        e_pair.inv (r + m)
      have hfac : TopPair.singularCohomologyMap e_pair.inv (r + m) ≫ πSU0 = πSU := by
        have hid : ∀ x, TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
            (TopPair.Hom.fst e_pair.inv) (r + m) x = x := by
          intro x
          have hfst : TopPair.Hom.fst e_pair.inv = 𝟙 (S ⊗ U) := by
            dsimp only [e_pair, ofSubsetIsoEq]
            exact TopPair.ofSubsetMap_fst (𝟙 (S ⊗ U)) _
          have hmap : TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
              (TopPair.Hom.fst e_pair.inv) (r + m) =
              𝟙 ((S ⊗ U).singularCohomology ratMod ℚ ratMod (r + m)) := by
            rw [hfst]; exact TopCat.singularCohomologyMap_id (S ⊗ U) (r + m)
          exact ConcreteCategory.congr_hom hmap x
        ext α
        have h := ConcreteCategory.congr_hom hnat.symm α
        simp only [ConcreteCategory.comp_apply] at h ⊢
        exact h.trans (hid _)
      rw [← hfac]
      have hiso_ep : IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
          e_pair.inv (r + m)) :=
        ⟨TopPair.singularCohomologyMap e_pair.hom (r + m),
          by rw [← TopPair.singularCohomologyMap_comp, e_pair.hom_inv_id,
            TopPair.singularCohomologyMap_id],
          by rw [← TopPair.singularCohomologyMap_comp, e_pair.inv_hom_id,
            TopPair.singularCohomologyMap_id]⟩
      have : Mono (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
          e_pair.inv (r + m)) := @IsIso.mono_of_iso _ _ _ _ _ hiso_ep
      exact mono_comp _ _
    have hE_U : IsEmpty (TopPair.ofSubset (∅ : Set U)).snd := Subtype.isEmpty_false
    let πU : (TopPair.ofSubset (∅ : Set U)).singularCohomology ratMod ℚ ratMod m ⟶
        U.singularCohomology ratMod ℚ ratMod m :=
      (TopPair.ofSubset (∅ : Set U)).singularCohomologyπ ratMod ℚ ratMod m
    have hπU_iso : IsIso πU := TopPair.isIso_singularCohomologyπ_of_isEmpty _ _ _ _ _
    -- Compute `π_SU (relProdCross τ_S β) = c₀ • (pr₁^* θ_S ⌣ pr₂^* (πU β))`.
    have hπ_rel : ∀ β, πSU
        (relProdCross S U (isOpen_sphereComplBall F δ) isOpen_empty r m (r + m) rfl τ_S β) =
        c₀ • ((S ⊗ U).singularCup ℚ (λ_ ratMod).inv (λ_ ratMod).hom r m (r + m) rfl
          (TopCat.singularCohomologyMap (fst S U) r θ_S)
          (TopCat.singularCohomologyMap (snd S U) m (πU β))) := by
      intro β
      have hπ := TopCat.singularCohomologyπ_singularRelativeCup ℚ
        (λ_ ratMod).inv (λ_ ratMod).hom
        (fst S U ⁻¹' sphereComplBall F δ) (snd S U ⁻¹' (∅ : Set U))
        (TopCat.isOpen_subtypeVal_preimage_preimage_fst_union (isOpen_sphereComplBall F δ))
        (TopCat.isOpen_subtypeVal_preimage_preimage_snd_union isOpen_empty) r m (r + m) rfl
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (fst S U) (Set.mapsTo_preimage _ _))
          r τ_S)
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (snd S U) (Set.mapsTo_preimage _ _))
          m β)
      have h1 := ConcreteCategory.congr_hom
        (TopPair.singularCohomologyπ_naturality (R := ratMod) (k := ℚ) (M := ratMod)
          (TopPair.ofSubsetMap (fst S U) (Set.mapsTo_preimage _ _)) r) τ_S
      have h2 := ConcreteCategory.congr_hom
        (TopPair.singularCohomologyπ_naturality (R := ratMod) (k := ℚ) (M := ratMod)
          (TopPair.ofSubsetMap (snd S U) (Set.mapsTo_preimage _ _)) m) β
      rw [TopPair.ofSubsetMap_fst] at h1 h2
      simp only [ConcreteCategory.comp_apply] at h1 h2
      refine (congrArg πSU (relProdCross_apply S U (isOpen_sphereComplBall F δ) isOpen_empty
        r m (r + m) rfl τ_S β)).trans (hπ.trans ?_)
      rw [← h1, ← h2]
      change (S ⊗ U).singularCup ℚ (λ_ ratMod).inv (λ_ ratMod).hom r m (r + m) rfl
          (TopCat.singularCohomologyMap (fst S U) r ω_S)
          (TopCat.singularCohomologyMap (snd S U) m (πU β)) = _
      rw [hω_eq, map_smul, map_smul, LinearMap.smul_apply]
    -- Show `relProdCross S U τ_S` is bijective via `singularCohomologySphereProdEquiv`.
    let e_prod := TopCat.singularCohomologySphereProdEquiv (k := ℚ) U d m (d + 1 + m) rfl
    let hSUr : (S ⊗ U).singularCohomology ratMod ℚ ratMod (d + 1 + m) =
        (S ⊗ U).singularCohomology ratMod ℚ ratMod (r + m) := by rw [hr]
    let hUr : U.singularCohomology ratMod ℚ ratMod (d + 1 + m) =
        U.singularCohomology ratMod ℚ ratMod (r + m) := by rw [hr]
    have hS_iso : IsIso (ModuleCat.ofHom (relProdCross S U (isOpen_sphereComplBall F δ)
        isOpen_empty r m (r + m) rfl τ_S)) := by
      rw [ConcreteCategory.isIso_iff_bijective]
      -- Pull back `e_prod (b, c)` along `e_S.hom ⊗ₘ 𝟙 U` and cast `d + 1 + m = r + m`.
      have hpull_eprod : ∀ b c,
          eqToHom hSUr
            (TopCat.singularCohomologyMap (e_S.hom ⊗ₘ 𝟙 U) (d + 1 + m) (e_prod (b, c))) =
          TopCat.singularCohomologyMap (snd S U) (r + m) (eqToHom hUr b) +
            (S ⊗ U).singularCup ℚ (λ_ ratMod).inv (λ_ ratMod).hom r m (r + m) rfl
              (TopCat.singularCohomologyMap (fst S U) r θ_S)
              (TopCat.singularCohomologyMap (snd S U) m c) := by
        intro b c
        have hcup := TopCat.singularCup_naturality (e_S.hom ⊗ₘ 𝟙 U) ℚ (λ_ ratMod).inv
          (λ_ ratMod).hom (d + 1) m (d + 1 + m) rfl
          (TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
            (fst (TopCat.sphere.{0} (d + 1)) U) (d + 1) θ_sph)
          (TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
            (snd (TopCat.sphere.{0} (d + 1)) U) m c)
        rw [TopCat.singularCohomologySphereProdEquiv_apply, map_add, map_add]
        have h1 : TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
            (e_S.hom ⊗ₘ 𝟙 U) (d + 1 + m)
            (TopCat.singularCohomologyMap (snd (TopCat.sphere.{0} (d + 1)) U) (d + 1 + m) b) =
            TopCat.singularCohomologyMap (snd S U) (d + 1 + m) b := by
          rw [← topCat_singularCohomologyMap_comp_apply, tensorHom_snd, Category.comp_id]
        have h2 : TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
            (e_S.hom ⊗ₘ 𝟙 U) (d + 1)
            (TopCat.singularCohomologyMap (fst (TopCat.sphere.{0} (d + 1)) U) (d + 1) θ_sph) =
            TopCat.singularCohomologyMap (fst S U) (d + 1)
              (TopCat.singularCohomologyMap e_S.hom (d + 1) θ_sph) := by
          rw [← topCat_singularCohomologyMap_comp_apply,
            ← topCat_singularCohomologyMap_comp_apply, tensorHom_fst]
        have h3 : TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
            (e_S.hom ⊗ₘ 𝟙 U) m
            (TopCat.singularCohomologyMap (snd (TopCat.sphere.{0} (d + 1)) U) m c) =
            TopCat.singularCohomologyMap (snd S U) m c := by
          rw [← topCat_singularCohomologyMap_comp_apply, tensorHom_snd, Category.comp_id]
        have h_term2 : TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
            (e_S.hom ⊗ₘ 𝟙 U) (d + 1 + m)
            ((TopCat.sphere.{0} (d + 1) ⊗ U).singularCup ℚ (λ_ ratMod).inv (λ_ ratMod).hom
              (d + 1) m (d + 1 + m) rfl
              (TopCat.singularCohomologyMap (fst (TopCat.sphere.{0} (d + 1)) U) (d + 1) θ_sph)
              (TopCat.singularCohomologyMap (snd (TopCat.sphere.{0} (d + 1)) U) m c)) =
            (S ⊗ U).singularCup ℚ (λ_ ratMod).inv (λ_ ratMod).hom (d + 1) m (d + 1 + m) rfl
              (TopCat.singularCohomologyMap (fst S U) (d + 1)
                (TopCat.singularCohomologyMap e_S.hom (d + 1) θ_sph))
              (TopCat.singularCohomologyMap (snd S U) m c) :=
          hcup.symm.trans (congrArg₂
            (fun u v ↦ (S ⊗ U).singularCup ℚ (λ_ ratMod).inv (λ_ ratMod).hom
              (d + 1) m (d + 1 + m) rfl u v)
            h2 h3)
        rw [h1, h_term2]
        -- Substitute `r = d + 1` to clear `eqToHom`.
        have hcast : ∀ (r' : ℕ) (hrr : r' = d + 1),
            eqToHom (by rw [hrr] : (S ⊗ U).singularCohomology ratMod ℚ ratMod (d + 1 + m) =
                (S ⊗ U).singularCohomology ratMod ℚ ratMod (r' + m))
              (TopCat.singularCohomologyMap (snd S U) (d + 1 + m) b) +
            eqToHom (by rw [hrr] : (S ⊗ U).singularCohomology ratMod ℚ ratMod (d + 1 + m) =
                (S ⊗ U).singularCohomology ratMod ℚ ratMod (r' + m))
              ((S ⊗ U).singularCup ℚ (λ_ ratMod).inv (λ_ ratMod).hom (d + 1) m (d + 1 + m) rfl
                (TopCat.singularCohomologyMap (fst S U) (d + 1)
                  (TopCat.singularCohomologyMap e_S.hom (d + 1) θ_sph))
                (TopCat.singularCohomologyMap (snd S U) m c)) =
            TopCat.singularCohomologyMap (snd S U) (r' + m)
              (eqToHom (by rw [hrr] : U.singularCohomology ratMod ℚ ratMod (d + 1 + m) =
                U.singularCohomology ratMod ℚ ratMod (r' + m)) b) +
              (S ⊗ U).singularCup ℚ (λ_ ratMod).inv (λ_ ratMod).hom r' m (r' + m) rfl
                (TopCat.singularCohomologyMap (fst S U) r'
                  (eqToHom (by rw [hrr] : S.singularCohomology ratMod ℚ ratMod (d + 1) =
                    S.singularCohomology ratMod ℚ ratMod r')
                    (TopCat.singularCohomologyMap e_S.hom (d + 1) θ_sph)))
                (TopCat.singularCohomologyMap (snd S U) m c) := by
          rintro _ rfl; simp
        exact hcast r hr
      constructor
      · -- Injective
        intro β₁ β₂ hβ
        have hβ' : relProdCross S U (isOpen_sphereComplBall F δ) isOpen_empty r m (r + m) rfl
            τ_S β₁ = relProdCross S U (isOpen_sphereComplBall F δ) isOpen_empty r m (r + m) rfl
            τ_S β₂ := hβ
        have hsub : relProdCross S U (isOpen_sphereComplBall F δ) isOpen_empty r m (r + m) rfl
            τ_S (β₁ - β₂) = 0 := by
          rw [map_sub, hβ', sub_self]
        have hπ0 := congrArg πSU hsub
        rw [hπ_rel, map_zero] at hπ0
        have hcup0 : (S ⊗ U).singularCup ℚ (λ_ ratMod).inv (λ_ ratMod).hom r m (r + m) rfl
            (TopCat.singularCohomologyMap (fst S U) r θ_S)
            (TopCat.singularCohomologyMap (snd S U) m (πU (β₁ - β₂))) = 0 :=
          (smul_eq_zero.1 hπ0).resolve_left hc₀
        have heq := hpull_eprod 0 (πU (β₁ - β₂))
        rw [map_zero, map_zero, zero_add, hcup0] at heq
        have hpair0 : e_prod (0, πU (β₁ - β₂)) = 0 := by
          have h1 := congrArg (eqToHom hSUr.symm) heq
          rw [← ConcreteCategory.comp_apply, eqToHom_trans, eqToHom_refl, ModuleCat.id_apply,
            map_zero] at h1
          have h2 := congrArg (TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
            (e_S.inv ⊗ₘ 𝟙 U) (d + 1 + m)) h1
          rw [← topCat_singularCohomologyMap_comp_apply,
            MonoidalCategory.tensorHom_comp_tensorHom, e_S.inv_hom_id, Category.comp_id,
            MonoidalCategory.id_tensorHom_id, TopCat.singularCohomologyMap_id,
            ModuleCat.id_apply, map_zero] at h2
          exact h2
        have hc0 : πU (β₁ - β₂) = 0 :=
          congrArg Prod.snd (e_prod.injective (hpair0.trans (map_zero e_prod).symm))
        exact sub_eq_zero.1
          ((ConcreteCategory.bijective_of_isIso πU).1 (hc0.trans (map_zero _).symm))
      · -- Surjective
        intro x
        let φ : (S ⊗ U).singularCohomology ratMod ℚ ratMod (r + m) := πSU x
        let m₀ : P_SU0.snd ⟶ S ⊗ U := P_SU0.map
        let mP : P_SU.snd ⟶ S ⊗ U := P_SU.map
        have hφ_ker : TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
            m₀ (r + m) φ = 0 := by
          have h1 : TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
              mP (r + m) φ = 0 :=
            ConcreteCategory.congr_hom
              (P_SU.singularCohomologyπ_comp_singularCohomologyMap ratMod ℚ ratMod (r + m)) x
          have hmap : TopPair.Hom.snd e_pair.inv ≫ mP = m₀ := by
            apply TopCat.hom_ext; ext y
            exact TopPair.ofSubsetMap_snd_apply (𝟙 (S ⊗ U)) _ y
          rw [← hmap, topCat_singularCohomologyMap_comp_apply, h1, map_zero]
        let bc := e_prod.symm (TopCat.singularCohomologyMap (e_S.inv ⊗ₘ 𝟙 U) (d + 1 + m)
          (eqToHom hSUr.symm φ))
        have hφ_decomp : φ = TopCat.singularCohomologyMap (snd S U) (r + m)
              (eqToHom hUr bc.1) +
            (S ⊗ U).singularCup ℚ (λ_ ratMod).inv (λ_ ratMod).hom r m (r + m) rfl
              (TopCat.singularCohomologyMap (fst S U) r θ_S)
              (TopCat.singularCohomologyMap (snd S U) m bc.2) := by
          have h := hpull_eprod bc.1 bc.2
          rw [e_prod.apply_symm_apply, ← topCat_singularCohomologyMap_comp_apply,
            MonoidalCategory.tensorHom_comp_tensorHom, e_S.hom_inv_id, Category.comp_id,
            MonoidalCategory.id_tensorHom_id, TopCat.singularCohomologyMap_id,
            ModuleCat.id_apply, ← ConcreteCategory.comp_apply, eqToHom_trans, eqToHom_refl,
            ModuleCat.id_apply] at h
          exact h
        -- Show `bc.1 = 0` by restricting `hφ_decomp` along `m₀`.
        have hcup_ker : TopCat.singularCohomologyMap m₀ (r + m)
            ((S ⊗ U).singularCup ℚ (λ_ ratMod).inv (λ_ ratMod).hom r m (r + m) rfl
              (TopCat.singularCohomologyMap (fst S U) r θ_S)
              (TopCat.singularCohomologyMap (snd S U) m bc.2)) = 0 := by
          rw [← TopCat.singularCup_naturality]
          have hfst0 : TopCat.singularCohomologyMap m₀ r
              (TopCat.singularCohomologyMap (fst S U) r θ_S) = 0 := by
            let j_A : TopCat.of ↥(sphereComplBall F δ) ⟶ S :=
              TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
            let q_A : P_SU0.snd ⟶ TopCat.of ↥(sphereComplBall F δ) :=
              TopCat.ofHom ⟨fun y ↦ ⟨y.1.1, y.2⟩,
                (continuous_fst.comp P_SU0.map.hom.continuous).subtype_mk _⟩
            have hfac : m₀ ≫ fst S U = q_A ≫ j_A :=
              TopCat.hom_ext (ContinuousMap.ext fun _ ↦ rfl)
            rw [← topCat_singularCohomologyMap_comp_apply, hfac,
              topCat_singularCohomologyMap_comp_apply]
            have hz := TauCeti.isZero_singularCohomology_of_contractibleSpace ratMod ℚ ratMod
              (TopCat.of ↥(sphereComplBall F δ)) (by omega : r ≠ 0)
            have : Subsingleton _ := ModuleCat.subsingleton_of_isZero hz
            rw [Subsingleton.elim (TopCat.singularCohomologyMap j_A r θ_S) 0, map_zero]
          rw [hfst0, LinearMap.map_zero₂]
        have hb0 : eqToHom hUr bc.1 = 0 := by
          have : IsIso (TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
              (m₀ ≫ snd S U) (r + m)) :=
            isIso_snd_sphereComplBall_prod (F := F) hδ0 U (r + m)
          apply (ConcreteCategory.bijective_of_isIso
            (TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
              (m₀ ≫ snd S U) (r + m))).1
          rw [topCat_singularCohomologyMap_comp_apply, map_zero]
          have hrest := congrArg (TopCat.singularCohomologyMap m₀ (r + m)) hφ_decomp
          rw [hφ_ker, map_add, hcup_ker, add_zero] at hrest
          exact hrest.symm
        rw [hb0, map_zero, zero_add] at hφ_decomp
        refine ⟨c₀⁻¹ • inv πU bc.2, ?_⟩
        apply (ModuleCat.mono_iff_injective πSU).1 hπSU_mono
        change πSU
            (relProdCross S U (isOpen_sphereComplBall F δ) isOpen_empty r m (r + m) rfl τ_S
              (c₀⁻¹ • inv πU bc.2)) = φ
        have hπU_inv : πU (inv πU bc.2) = bc.2 :=
          ConcreteCategory.congr_hom (IsIso.inv_hom_id πU) bc.2
        rw [map_smul, map_smul, hπ_rel, smul_smul, inv_mul_cancel₀ hc₀, one_smul, hπU_inv]
        exact hφ_decomp.symm
    -- Transfer `hS_iso` from `S ⊗ U` to `B₁ ⊗ U` via `relProdCross_naturality` and excision.
    let hmaps_union : Set.MapsTo (j_B ⊗ₘ 𝟙 U)
        (fst B₁ U ⁻¹' unitBallComplClosedBall F δ ∪ snd B₁ U ⁻¹' (∅ : Set U))
        (fst S U ⁻¹' sphereComplBall F δ ∪ snd S U ⁻¹' (∅ : Set U)) :=
      (TopCat.mapsTo_tensorHom_preimage_fst j_B (𝟙 U) hj_maps).union_union
        (TopCat.mapsTo_tensorHom_preimage_snd j_B (𝟙 U)
          (mapsTo_id_of_subset (Set.Subset.rfl : (∅ : Set U) ⊆ ∅)))
    have hnat_map : ModuleCat.ofHom (relProdCross B₁ U (isOpen_unitBallComplClosedBall F δ)
          isOpen_empty r m (r + m) rfl (thomClassUnitBall F hδ0)) =
        ModuleCat.ofHom (relProdCross S U (isOpen_sphereComplBall F δ)
          isOpen_empty r m (r + m) rfl τ_S) ≫
        TopPair.singularCohomologyMap (TopPair.ofSubsetMap (j_B ⊗ₘ 𝟙 U) hmaps_union) (r + m) := by
      ext β
      simp only [ConcreteCategory.comp_apply, ModuleCat.hom_ofHom]
      have hnat := relProdCross_naturality (isOpen_unitBallComplClosedBall F δ) isOpen_empty
        (isOpen_sphereComplBall F δ) isOpen_empty j_B (𝟙 U) hj_maps
        (mapsTo_id_of_subset Set.Subset.rfl) r m (r + m) rfl τ_S β
      rw [hτ_S_pull, TopPair.ofSubsetMap_id, TopPair.singularCohomologyMap_id,
        ModuleCat.id_apply] at hnat
      exact hnat
    have hexc_union : IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
        (TopPair.ofSubsetMap (j_B ⊗ₘ 𝟙 U) hmaps_union) (r + m)) := by
      have hset1 :
          (fst B₁ U ⁻¹' unitBallComplClosedBall F δ ∪ snd B₁ U ⁻¹' (∅ : Set U)) =
          fst B₁ U ⁻¹' unitBallComplClosedBall F δ := by simp
      let e1 := ofSubsetIsoEq hset1
      have hfac : TopPair.ofSubsetMap (j_B ⊗ₘ 𝟙 U) hmaps_union =
          e1.hom ≫ TopPair.ofSubsetMap (j_B ⊗ₘ 𝟙 U)
            (TopCat.mapsTo_tensorHom_preimage_fst j_B (𝟙 U) hj_maps) ≫ e_pair.inv := by
        dsimp only [e1, e_pair, ofSubsetIsoEq]
        rw [← Category.assoc,
          TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _
            (fun x hx ↦ TopCat.mapsTo_tensorHom_preimage_fst j_B (𝟙 U) hj_maps (hset1 ▸ hx))
            (Category.id_comp _)]
        exact (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ hmaps_union
          (Category.comp_id _)).symm
      rw [hfac, TopPair.singularCohomologyMap_comp, TopPair.singularCohomologyMap_comp]
      have := isIso_singularCohomologyMap_unitBallSphereProd (F := F) hδ1 U (r + m)
      have : IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
          e1.hom (r + m)) :=
        ⟨TopPair.singularCohomologyMap e1.inv (r + m),
          by rw [← TopPair.singularCohomologyMap_comp, e1.inv_hom_id,
            TopPair.singularCohomologyMap_id],
          by rw [← TopPair.singularCohomologyMap_comp, e1.hom_inv_id,
            TopPair.singularCohomologyMap_id]⟩
      have : IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
          e_pair.inv (r + m)) :=
        ⟨TopPair.singularCohomologyMap e_pair.hom (r + m),
          by rw [← TopPair.singularCohomologyMap_comp, e_pair.hom_inv_id,
            TopPair.singularCohomologyMap_id],
          by rw [← TopPair.singularCohomologyMap_comp, e_pair.inv_hom_id,
            TopPair.singularCohomologyMap_id]⟩
      exact IsIso.comp_isIso
    rw [hnat_map]
    exact IsIso.comp_isIso

end BallThomIso

end AlgebraicGeometry

end
