/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.BallThom
import Mathlib.Algebra.FiveLemma

/-!
# Tubular Gysin Triple Compatibility and Product Thom Isomorphism

Establishes homological propagation of the tubular Gysin morphism
`thomGysin : ℋ^m(Y; A₀, B₀) ⟶ ℋ^{r + m}(M; A, B)` across closed triples and product tubes.

## Main declarations

* `AlgebraicGeometry.thomGysin_tripleδ`: `thomGysin` commutes with `nbhdTripleδ` up to
  `(-1) ^ dim_ℝ F`.
* `AlgebraicGeometry.epi_and_isIso_thomGysin_total_of_outer_inner`: Four/Five Lemma propagating
  epimorphism and isomorphism of `thomGysin` from `(A, B)` and `(B, C)` to `(A, C)`.
* `AlgebraicGeometry.isZero_singularCohomology_unitBall_prod_lt`,
  `AlgebraicGeometry.isIso_relProdCross_unitBall`: below-fiber vanishing and relative cross-product
  Thom isomorphism on `B₁(F) × U`.
* `AlgebraicGeometry.isZero_nbhdCohomology_of_product`,
  `AlgebraicGeometry.isIso_thomGysin_of_product`: vanishing below `dim_ℝ F` and product-tube Thom
  isomorphism in neighborhood cohomology.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology TopologicalSpace Topology TauCeti

namespace AlgebraicGeometry

/-! ### 1. Triple Compatibility and Four/Five Lemma for Tubular Gysin -/

section TubularGysinTriple

private lemma exact_smul_left {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    [AddCommGroup M₃] [Module ℚ M₁] [Module ℚ M₂] [Module ℚ M₃]
    {f : M₁ →ₗ[ℚ] M₂} {g : M₂ →ₗ[ℚ] M₃} {c : ℚ} (hc : c ≠ 0)
    (h : Function.Exact f g) : Function.Exact (c • f) g := fun x ↦ by
  rw [h x]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨c⁻¹ • a, by simp [← ha, smul_smul, inv_mul_cancel₀ hc]⟩,
    fun ⟨a, ha⟩ ↦ ⟨c • a, by simp [← ha]⟩⟩

private lemma exact_smul_right {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    [AddCommGroup M₃] [Module ℚ M₁] [Module ℚ M₂] [Module ℚ M₃]
    {f : M₁ →ₗ[ℚ] M₂} {g : M₂ →ₗ[ℚ] M₃} {c : ℚ} (hc : c ≠ 0)
    (h : Function.Exact f g) : Function.Exact f (c • g) := fun x ↦
  ⟨fun hx ↦ (h x).1 ((smul_eq_zero.1 hx).resolve_left hc),
    fun hx ↦ by change c • g x = 0; rw [(h x).2 hx, smul_zero]⟩

private lemma exact_of_shortComplex {S : ShortComplex (ModuleCat.{0} ℚ)} (h : S.Exact) :
    Function.Exact S.f.hom S.g.hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 h

private lemma bijective_of_iso {X Y : ModuleCat.{0} ℚ} {f : X ⟶ Y} (h : IsIso f) :
    Function.Bijective f.hom :=
  (ConcreteCategory.isIso_iff_bijective f).1 h

private lemma neg_one_pow_mul_self (r : ℕ) : ((-1 : ℚ) ^ r) * ((-1 : ℚ) ^ r) = 1 := by
  rw [← mul_pow]; norm_num

private lemma neg_one_pow_ne_zero (r : ℕ) : (-1 : ℚ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)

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

private lemma isIso_singularCohomologyMap_of_iso {P Q : TopPair.{0}} (e : P ≅ Q) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod) e.hom n) :=
  ⟨TopPair.singularCohomologyMap e.inv n,
    by rw [← TopPair.singularCohomologyMap_comp, e.inv_hom_id, TopPair.singularCohomologyMap_id],
    by rw [← TopPair.singularCohomologyMap_comp, e.hom_inv_id, TopPair.singularCohomologyMap_id]⟩

private lemma singularCohomologyMap_comp₃ {P₁ P₂ P₃ P₄ : TopPair.{0}}
    (f : P₁ ⟶ P₂) (g : P₂ ⟶ P₃) (h : P₃ ⟶ P₄) (n : ℕ) :
    TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod) (f ≫ g ≫ h) n =
      TopPair.singularCohomologyMap h n ≫ TopPair.singularCohomologyMap g n ≫
        TopPair.singularCohomologyMap f n := by
  rw [TopPair.singularCohomologyMap_comp, TopPair.singularCohomologyMap_comp, Category.assoc]

private lemma singularCohomologyMap_comp₄ {P₁ P₂ P₃ P₄ P₅ : TopPair.{0}}
    (f : P₁ ⟶ P₂) (g : P₂ ⟶ P₃) (h : P₃ ⟶ P₄) (i : P₄ ⟶ P₅) (n : ℕ) :
    TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod) (f ≫ g ≫ h ≫ i) n =
      TopPair.singularCohomologyMap i n ≫ TopPair.singularCohomologyMap h n ≫
        TopPair.singularCohomologyMap g n ≫ TopPair.singularCohomologyMap f n := by
  rw [TopPair.singularCohomologyMap_comp, singularCohomologyMap_comp₃, Category.assoc,
    Category.assoc]

private lemma comp_apply_eq_comp {A B C D : ModuleCat.{0} ℚ}
    {f₁ : A ⟶ B} {g₁ : B ⟶ D} {f₂ : A ⟶ C} {g₂ : C ⟶ D}
    (heq : f₁ ≫ g₁ = f₂ ≫ g₂) (x : A) : g₁ (f₁ x) = g₂ (f₂ x) := by
  simpa only [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom heq x

private lemma tubeTarget_mem_set {F : Type 0} [NormedAddCommGroup F] {Y M : TopCat.{0}}
    {Φ : TopCat.of (UnitBall F × Y) ⟶ M} (hΦ : IsOpenEmbedding Φ)
    {δ : ℝ} {U : Set Y} {x : ↥(TopCat.of (UnitBall F) ⊗ Y)}
    (hx : x ∈ fst (TopCat.of (UnitBall F)) Y ⁻¹' unitBallComplClosedBall F δ ∪
      snd (TopCat.of (UnitBall F)) Y ⁻¹' U) :
    Φ (fst (TopCat.of (UnitBall F)) Y x, snd (TopCat.of (UnitBall F)) Y x) ∈
      (Φ '' (unitBallClosedBall F δ ×ˢ Uᶜ))ᶜ := by
  rintro ⟨⟨w, y⟩, ⟨hw, hyU⟩, heq⟩
  have hxy := hΦ.injective heq
  have h1 : w = fst (TopCat.of (UnitBall F)) Y x := congrArg Prod.fst hxy
  have h2 : y = snd (TopCat.of (UnitBall F)) Y x := congrArg Prod.snd hxy
  rcases hx with hx1 | hx2
  · exact hx1 (by rw [← h1]; exact hw)
  · exact hyU (by rw [h2]; exact hx2)

/-- **Compatibility of `thomGysin` with the triple connecting morphism `nbhdTripleδ`**:
`nbhdTripleδ ≫ thomGysin = (-1)^(dim F) • (thomGysin ≫ nbhdTripleδ)`. -/
theorem thomGysin_tripleδ
    {F : Type 0} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Y M : TopCat.{0}} [CompactSpace Y] [T2Space M]
    {Φ : TopCat.of (UnitBall F × Y) ⟶ M} (hΦ : IsOpenEmbedding Φ)
    {A B C : Set M} (hA : IsClosed A) (hB : IsClosed B) (hC : IsClosed C)
    {A₀ B₀ C₀ : Set Y}
    (hA₀ : zeroSection Φ ⁻¹' A ⊆ A₀) (hB₀ : zeroSection Φ ⁻¹' B ⊆ B₀)
    (hC₀ : zeroSection Φ ⁻¹' C ⊆ C₀)
    (m m' : ℕ) (h : m + 1 = m' := by lia) :
    nbhdTripleδ (X := Y) (A := A₀) (B := B₀) (C := C₀) m m' h ≫
        thomGysin hΦ hA hB hA₀ hB₀ m' =
      ((-1 : ℚ) ^ (Module.finrank ℝ F)) •
        (thomGysin hΦ hB hC hB₀ hC₀ m ≫
          nbhdTripleδ (X := M) (A := A) (B := B) (C := C)
            (Module.finrank ℝ F + m) (Module.finrank ℝ F + m') (by omega)) := by
  subst h
  let r := Module.finrank ℝ F
  refine nbhdCohomology_hom_ext fun P ↦ ?_
  let P_AB : OpenNhdPair Y A₀ B₀ :=
    ⟨Set.univ, P.U, isOpen_univ, P.isOpen_U, Set.subset_univ _, P.subset_U, Set.subset_univ _⟩
  obtain ⟨δ₁, hδ₁⟩ := exists_isTubeRadius Φ hB hC hB₀ hC₀ P
  obtain ⟨δ₂, hδ₂⟩ := exists_isTubeRadius Φ hA hB hA₀ hB₀ P_AB
  let δ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁.pos hδ₂.pos
  have hδ_BC : IsTubeRadius Φ B C P δ := hδ₁.mono_radius hδ_pos (min_le_left _ _)
  have hδ_AB : IsTubeRadius Φ A B P_AB δ := hδ₂.mono_radius hδ_pos (min_le_right _ _)
  let Q_BC := tubeTargetPair Φ P hδ_BC
  let Q_AB := tubeTargetPair Φ P_AB hδ_AB
  let Q_AB' : OpenNhdPair M A B :=
    ⟨Set.univ, Q_BC.U, isOpen_univ, Q_BC.isOpen_U, Set.subset_univ _, Q_BC.subset_U,
      Set.subset_univ _⟩
  have hQAB_U : Q_AB.U = Set.univ := by
    simp [Q_AB, P_AB]
  have hQAB_V : Q_AB.V = Q_BC.U := by
    simp [Q_AB, Q_BC, P_AB]
  have hQAB_le' : Q_AB' ≤ Q_AB := ⟨by rw [hQAB_U], by rw [hQAB_V]⟩
  have := isIso_singularCohomologyMap_tubeExcisionMap hΦ P hδ_BC (r + m)
  have := isIso_singularCohomologyMap_tubeExcisionMap hΦ P_AB hδ_AB (r + (m + 1))
  let B₁ := TopCat.of (UnitBall F)
  let X := B₁ ⊗ Y
  let A_X : Set X := fst B₁ Y ⁻¹' unitBallComplClosedBall F δ
  let V_X : Set X := snd B₁ Y ⁻¹' P.U
  let W_X : Set X := snd B₁ Y ⁻¹' P.V
  have hA_X : IsOpen A_X := (isOpen_unitBallComplClosedBall F δ).preimage (fst B₁ Y).hom.continuous
  have hV_X : IsOpen V_X := P.isOpen_U.preimage (snd B₁ Y).hom.continuous
  have hW_X : IsOpen W_X := P.isOpen_V.preimage (snd B₁ Y).hom.continuous
  have hWV_X : W_X ⊆ V_X := Set.preimage_mono P.V_subset_U
  let T_Y : TopTriple.{0} := TopTriple.ofInclusions P.V_subset_U (Set.subset_univ P.U)
  let T_VW : TopTriple.{0} := TopTriple.ofSubset hWV_X
  let T_AW : TopTriple.{0} := TopTriple.ofSubset (Set.union_subset_union_right A_X hWV_X)
  let T_M : TopTriple.{0} := TopTriple.ofInclusions Q_BC.V_subset_U (Set.subset_univ Q_BC.U)
  let p₂_tr : T_VW ⟶ T_Y :=
    ObjectProperty.homMk
      (ComposableArrows.homMk₂
        (TopCat.ofHom ⟨fun x ↦ ⟨snd B₁ Y x.1, x.2⟩,
          ((snd B₁ Y).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩)
        (TopCat.ofHom ⟨fun x ↦ ⟨snd B₁ Y x.1, x.2⟩,
          ((snd B₁ Y).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩)
        (TopCat.ofHom ⟨fun x ↦ ⟨snd B₁ Y x, trivial⟩,
          (snd B₁ Y).hom.continuous.subtype_mk _⟩)
        (TopCat.hom_ext (ContinuousMap.ext fun _ ↦ Subtype.ext rfl))
        (TopCat.hom_ext (ContinuousMap.ext fun _ ↦ Subtype.ext rfl)))
  let Φ_tr : T_AW ⟶ T_M :=
    ObjectProperty.homMk
      (ComposableArrows.homMk₂
        (TopCat.ofHom ⟨fun x ↦ ⟨Φ (fst B₁ Y x.1, snd B₁ Y x.1),
            (tubeTargetPair_V Φ P hδ_BC).symm ▸ tubeTarget_mem_set hΦ x.2⟩,
          (Φ.hom.continuous.comp
            (((fst B₁ Y).hom.continuous.comp continuous_subtype_val).prodMk
              ((snd B₁ Y).hom.continuous.comp continuous_subtype_val))).subtype_mk _⟩)
        (TopCat.ofHom ⟨fun x ↦ ⟨Φ (fst B₁ Y x.1, snd B₁ Y x.1),
            (tubeTargetPair_U Φ P hδ_BC).symm ▸ tubeTarget_mem_set hΦ x.2⟩,
          (Φ.hom.continuous.comp
            (((fst B₁ Y).hom.continuous.comp continuous_subtype_val).prodMk
              ((snd B₁ Y).hom.continuous.comp continuous_subtype_val))).subtype_mk _⟩)
        (TopCat.ofHom ⟨fun x ↦ ⟨Φ (fst B₁ Y x, snd B₁ Y x), trivial⟩,
          (Φ.hom.continuous.comp
            ((fst B₁ Y).hom.continuous.prodMk (snd B₁ Y).hom.continuous)).subtype_mk _⟩)
        (TopCat.hom_ext (ContinuousMap.ext fun _ ↦ Subtype.ext rfl))
        (TopCat.hom_ext (ContinuousMap.ext fun _ ↦ Subtype.ext rfl)))
  -- Isomorphisms identifying `B₁ ⊗ P.U` with `V_X` and `B₁ ⊗ P_AB.U` with `X`.
  let e_V_hom : B₁ ⊗ TopCat.of ↥P.U ⟶ TopCat.of ↥V_X :=
    TopCat.ofHom ⟨fun x ↦ ⟨(fst B₁ (TopCat.of ↥P.U) x, (snd B₁ (TopCat.of ↥P.U) x).1),
        (snd B₁ (TopCat.of ↥P.U) x).2⟩,
      ((fst B₁ (TopCat.of ↥P.U)).hom.continuous.prodMk
        (continuous_subtype_val.comp (snd B₁ (TopCat.of ↥P.U)).hom.continuous)).subtype_mk _⟩
  let e_V_inv : TopCat.of ↥V_X ⟶ B₁ ⊗ TopCat.of ↥P.U :=
    TopCat.ofHom ⟨fun x ↦ (fst B₁ Y x.1, ⟨snd B₁ Y x.1, x.2⟩),
      ((fst B₁ Y).hom.continuous.comp continuous_subtype_val).prodMk
        (((snd B₁ Y).hom.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  have heV_mapsA : Set.MapsTo e_V_hom
      (fst B₁ (TopCat.of ↥P.U) ⁻¹' unitBallComplClosedBall F δ)
      (Subtype.val ⁻¹' A_X : Set (TopCat.of ↥V_X)) := fun _ hx ↦ hx
  have heV_mapsW : Set.MapsTo e_V_hom
      (snd B₁ (TopCat.of ↥P.U) ⁻¹' (Subtype.val ⁻¹' P.V : Set (TopCat.of ↥P.U)))
      (Subtype.val ⁻¹' W_X : Set (TopCat.of ↥V_X)) := fun _ hx ↦ hx
  let e_in : TopPair.ofSubset
      (fst B₁ (TopCat.of ↥P.U) ⁻¹' unitBallComplClosedBall F δ ∪
        snd B₁ (TopCat.of ↥P.U) ⁻¹' (Subtype.val ⁻¹' P.V : Set (TopCat.of ↥P.U))) ≅
      TopPair.ofSubset
        ((Subtype.val ⁻¹' A_X : Set (TopCat.of ↥V_X)) ∪
          (Subtype.val ⁻¹' W_X : Set (TopCat.of ↥V_X))) :=
    { hom := TopPair.ofSubsetMap e_V_hom (heV_mapsA.union_union heV_mapsW)
      inv := TopPair.ofSubsetMap e_V_inv (fun _ hx ↦ hx)
      hom_inv_id := (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _
        (mapsTo_id_of_subset Set.Subset.rfl)
        (TopCat.hom_ext (ContinuousMap.ext fun _ ↦ rfl))).trans (TopPair.ofSubsetMap_id _)
      inv_hom_id := (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _
        (mapsTo_id_of_subset Set.Subset.rfl)
        (TopCat.hom_ext (ContinuousMap.ext fun _ ↦ Subtype.ext rfl))).trans
          (TopPair.ofSubsetMap_id _) }
  let e_U_hom : B₁ ⊗ TopCat.of ↥P_AB.U ⟶ X :=
    TopCat.ofHom ⟨fun x ↦
        (fst B₁ (TopCat.of ↥P_AB.U) x, (snd B₁ (TopCat.of ↥P_AB.U) x).1),
      (fst B₁ (TopCat.of ↥P_AB.U)).hom.continuous.prodMk
        (continuous_subtype_val.comp (snd B₁ (TopCat.of ↥P_AB.U)).hom.continuous)⟩
  have heU_mapsA : Set.MapsTo e_U_hom
      (fst B₁ (TopCat.of ↥P_AB.U) ⁻¹' unitBallComplClosedBall F δ) A_X := fun _ hx ↦ hx
  have heU_mapsV : Set.MapsTo e_U_hom
      (snd B₁ (TopCat.of ↥P_AB.U) ⁻¹'
        (Subtype.val ⁻¹' P_AB.V : Set (TopCat.of ↥P_AB.U))) V_X :=
    fun _ hx ↦ hx
  let e_out : TopPair.ofSubset
      (fst B₁ (TopCat.of ↥P_AB.U) ⁻¹' unitBallComplClosedBall F δ ∪
        snd B₁ (TopCat.of ↥P_AB.U) ⁻¹'
          (Subtype.val ⁻¹' P_AB.V : Set (TopCat.of ↥P_AB.U))) ⟶
      TopTriple.outerPair.obj T_AW :=
    TopPair.ofSubsetMap e_U_hom (heU_mapsA.union_union heU_mapsV)
  -- Commutativity of `e_in` and `e_out` with `tubeExcisionMap`.
  have hcomp_in : e_in.hom ≫ tripleCupExcisionMap A_X hWV_X ≫ TopTriple.innerPair.map Φ_tr =
      tubeExcisionMap hΦ P hδ_BC := by
    refine TopPair.hom_ext_of_fst _ (by
      ext x
      apply Subtype.ext
      have h1 : TopPair.Hom.fst e_in.hom x = e_V_hom x := TopPair.ofSubsetMap_fst_apply _ _ x
      have h2 := tripleCupExcisionMap_fst_val A_X hWV_X (TopPair.Hom.fst e_in.hom x)
      have h3 : (TopPair.Hom.fst (e_in.hom ≫ tripleCupExcisionMap A_X hWV_X ≫
          TopTriple.innerPair.map Φ_tr) x).1 =
          Φ (fst B₁ Y (TopPair.Hom.fst (tripleCupExcisionMap A_X hWV_X)
              (TopPair.Hom.fst e_in.hom x)).1,
            snd B₁ Y (TopPair.Hom.fst (tripleCupExcisionMap A_X hWV_X)
              (TopPair.Hom.fst e_in.hom x)).1) := rfl
      exact (h3.trans (by rw [h2, h1]; rfl)).trans (tubeExcisionMap_fst_val hΦ P hδ_BC x).symm)
  have hcomp_out : e_out ≫ TopTriple.outerPair.map Φ_tr =
      tubeExcisionMap hΦ P_AB hδ_AB ≫ OpenNhdPair.inclMap hQAB_le' := by
    refine TopPair.hom_ext_of_fst _ (by
      ext x
      apply Subtype.ext
      have h1 : TopPair.Hom.fst e_out x = e_U_hom x := TopPair.ofSubsetMap_fst_apply _ _ x
      have h2 := OpenNhdPair.inclMap_fst_apply hQAB_le'
        (TopPair.Hom.fst (tubeExcisionMap hΦ P_AB hδ_AB) x)
      have h3 : (TopPair.Hom.fst (e_out ≫ TopTriple.outerPair.map Φ_tr) x).1 =
          Φ (fst B₁ Y (TopPair.Hom.fst e_out x), snd B₁ Y (TopPair.Hom.fst e_out x)) := rfl
      exact (h3.trans (by rw [h1]; rfl)).trans
        (h2.trans (tubeExcisionMap_fst_val hΦ P_AB hδ_AB x)).symm)
  -- Rewrite LHS and RHS on an arbitrary class `β₀ ∈ H^m(P.U, P.V; ℚ)`.
  rw [nbhdCohomologyι_tripleδ_assoc,
    nbhdCohomologyι_thomGysin hΦ hA hB hA₀ hB₀ P_AB hδ_AB (m + 1),
    Linear.comp_smul, nbhdCohomologyι_thomGysin_assoc hΦ hB hC hB₀ hC₀ P hδ_BC m]
  ext β₀
  simp only [ConcreteCategory.comp_apply, ModuleCat.hom_smul, LinearMap.smul_apply,
    thomGysinComp_apply]
  let α := TopPair.singularCohomologyMap
    (TopPair.ofSubsetMap (fst B₁ Y) (Set.mapsTo_preimage _ _)) r (thomClassUnitBall F hδ_BC.pos)
  let β := TopPair.singularCohomologyMap (TopTriple.innerPair.map p₂_tr) m β₀
  let γ_M := inv (TopPair.singularCohomologyMap (tubeExcisionMap hΦ P hδ_BC) (r + m))
    (relProdCross B₁ (TopCat.of ↥P.U) (isOpen_unitBallComplClosedBall F δ)
      (P.isOpen_V.preimage continuous_subtype_val) r m (r + m) rfl (thomClassUnitBall F hδ_BC.pos)
      (TopPair.singularCohomologyMap (ofInclusionIsoOfSubset P.V_subset_U).inv m β₀))
  let γ := TopPair.singularCohomologyMap (TopTriple.innerPair.map Φ_tr) (r + m) γ_M
  -- Verify `hγ` for `tripleCohomologyδ_singularRelativeCup` by pulling back along `e_in.hom`.
  have hγ : TopPair.singularCohomologyMap (tripleCupExcisionMap A_X hWV_X) (r + m) γ =
      TopCat.singularRelativeCup ℚ (λ_ ratMod).inv (λ_ ratMod).hom
        (Subtype.val ⁻¹' A_X : Set (TopCat.of ↥V_X))
        (Subtype.val ⁻¹' W_X : Set (TopCat.of ↥V_X))
        ((hA_X.preimage continuous_subtype_val).preimage continuous_subtype_val)
        ((hW_X.preimage continuous_subtype_val).preimage continuous_subtype_val) r m (r + m) rfl
        (TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.subtypeVal V_X))
            (Set.mapsTo_preimage Subtype.val A_X)) r α)
        (TopPair.singularCohomologyMap (ofInclusionIsoOfSubset hWV_X).inv m β) := by
    apply ((ConcreteCategory.isIso_iff_bijective _).1
      (isIso_singularCohomologyMap_of_iso e_in (r + m))).1
    have hL : TopPair.singularCohomologyMap e_in.hom (r + m)
        (TopPair.singularCohomologyMap (tripleCupExcisionMap A_X hWV_X) (r + m) γ) =
        relProdCross B₁ (TopCat.of ↥P.U) (isOpen_unitBallComplClosedBall F δ)
          (P.isOpen_V.preimage continuous_subtype_val) r m (r + m) rfl
          (thomClassUnitBall F hδ_BC.pos)
          (TopPair.singularCohomologyMap (ofInclusionIsoOfSubset P.V_subset_U).inv m β₀) := by
      have h3 : TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
          (TopTriple.innerPair.map Φ_tr) (r + m) ≫
          TopPair.singularCohomologyMap (tripleCupExcisionMap A_X hWV_X) (r + m) ≫
          TopPair.singularCohomologyMap e_in.hom (r + m) =
          TopPair.singularCohomologyMap (tubeExcisionMap hΦ P hδ_BC) (r + m) :=
        (singularCohomologyMap_comp₃ e_in.hom (tripleCupExcisionMap A_X hWV_X)
          (TopTriple.innerPair.map Φ_tr) (r + m)).symm.trans
          (congrArg (fun f ↦ TopPair.singularCohomologyMap f (r + m)) hcomp_in)
      let c := relProdCross B₁ (TopCat.of ↥P.U) (isOpen_unitBallComplClosedBall F δ)
        (P.isOpen_V.preimage continuous_subtype_val) r m (r + m) rfl (thomClassUnitBall F hδ_BC.pos)
        (TopPair.singularCohomologyMap (ofInclusionIsoOfSubset P.V_subset_U).inv m β₀)
      exact (ConcreteCategory.congr_hom h3 γ_M).trans
        (ConcreteCategory.congr_hom
          (IsIso.inv_hom_id (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
            (tubeExcisionMap hΦ P hδ_BC) (r + m))) c)
    have hR := TopCat.singularRelativeCup_naturality (R := ratMod) (S := ratMod) (T := ratMod)
      (M := ratMod) (N := ratMod) (L := ratMod) (k := ℚ) (λ_ ratMod).inv (λ_ ratMod).hom
      (TopCat.isOpen_subtypeVal_preimage_preimage_fst_union (isOpen_unitBallComplClosedBall F δ))
      (TopCat.isOpen_subtypeVal_preimage_preimage_snd_union
        (P.isOpen_V.preimage continuous_subtype_val))
      ((hA_X.preimage continuous_subtype_val).preimage continuous_subtype_val)
      ((hW_X.preimage continuous_subtype_val).preimage continuous_subtype_val)
      e_V_hom heV_mapsA heV_mapsW r m (r + m) rfl
      (TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.subtypeVal V_X))
          (Set.mapsTo_preimage Subtype.val A_X)) r α)
      (TopPair.singularCohomologyMap (ofInclusionIsoOfSubset hWV_X).inv m β)
    have h1 : TopPair.ofSubsetMap e_V_hom heV_mapsA ≫
        TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.subtypeVal V_X))
          (Set.mapsTo_preimage Subtype.val A_X) ≫
        TopPair.ofSubsetMap (fst B₁ Y) (Set.mapsTo_preimage _ _) =
        TopPair.ofSubsetMap (fst B₁ (TopCat.of ↥P.U)) (Set.mapsTo_preimage _ _) :=
      TopPair.hom_ext_of_fst _ (by
        ext x
        have ha := TopPair.ofSubsetMap_fst_apply e_V_hom heV_mapsA x
        have hb := TopPair.ofSubsetMap_fst_apply (TopCat.ofHom (ContinuousMap.subtypeVal V_X))
          (Set.mapsTo_preimage Subtype.val A_X) (e_V_hom x)
        have hc := TopPair.ofSubsetMap_fst_apply (fst B₁ Y)
          (Set.mapsTo_preimage (fst B₁ Y) (unitBallComplClosedBall F δ)) (e_V_hom x).1
        have hd := TopPair.ofSubsetMap_fst_apply (fst B₁ (TopCat.of ↥P.U))
          (Set.mapsTo_preimage (fst B₁ (TopCat.of ↥P.U)) (unitBallComplClosedBall F δ)) x
        exact (congrArg (TopPair.Hom.fst (TopPair.ofSubsetMap (fst B₁ Y) _))
          ((congrArg (TopPair.Hom.fst (TopPair.ofSubsetMap _ _)) ha).trans hb)).trans
          (hc.trans hd.symm))
    have h2 : TopPair.ofSubsetMap e_V_hom heV_mapsW ≫ (ofInclusionIsoOfSubset hWV_X).inv ≫
        TopTriple.innerPair.map p₂_tr =
        TopPair.ofSubsetMap (snd B₁ (TopCat.of ↥P.U)) (Set.mapsTo_preimage _ _) ≫
          (ofInclusionIsoOfSubset P.V_subset_U).inv :=
      TopPair.hom_ext_of_fst _ (by
        ext x
        apply Subtype.ext
        have ha := TopPair.ofSubsetMap_fst_apply e_V_hom heV_mapsW x
        have hb : TopPair.Hom.fst (ofInclusionIsoOfSubset hWV_X).inv (e_V_hom x) = e_V_hom x :=
          congrArg (fun f ↦ f (e_V_hom x)) (ofInclusionIsoOfSubset_inv_fst hWV_X)
        have hc := TopPair.ofSubsetMap_fst_apply (snd B₁ (TopCat.of ↥P.U))
          (Set.mapsTo_preimage (snd B₁ (TopCat.of ↥P.U)) (Subtype.val ⁻¹' P.V)) x
        have hd : TopPair.Hom.fst (ofInclusionIsoOfSubset P.V_subset_U).inv
            (snd B₁ (TopCat.of ↥P.U) x) = snd B₁ (TopCat.of ↥P.U) x :=
          congrArg (fun f ↦ f (snd B₁ (TopCat.of ↥P.U) x))
            (ofInclusionIsoOfSubset_inv_fst P.V_subset_U)
        have hL := congrArg (fun y ↦ (TopPair.Hom.fst (TopTriple.innerPair.map p₂_tr) y).1)
          ((congrArg (TopPair.Hom.fst (ofInclusionIsoOfSubset hWV_X).inv) ha).trans hb)
        have hR := congrArg Subtype.val
          ((congrArg (TopPair.Hom.fst (ofInclusionIsoOfSubset P.V_subset_U).inv) hc).trans hd)
        exact hL.trans hR.symm)
    have hα_eq : TopPair.singularCohomologyMap (TopPair.ofSubsetMap e_V_hom heV_mapsA) r
        (TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.subtypeVal V_X))
            (Set.mapsTo_preimage Subtype.val A_X)) r α) =
        TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap (fst B₁ (TopCat.of ↥P.U)) (Set.mapsTo_preimage _ _)) r
          (thomClassUnitBall F hδ_BC.pos) := by
      dsimp only [α]
      rw [← TopPair.singularCohomologyMap_comp_apply,
        ← TopPair.singularCohomologyMap_comp_apply, Category.assoc, h1]
    have hβ_eq : TopPair.singularCohomologyMap (TopPair.ofSubsetMap e_V_hom heV_mapsW) m
        (TopPair.singularCohomologyMap (ofInclusionIsoOfSubset hWV_X).inv m β) =
        TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap (snd B₁ (TopCat.of ↥P.U)) (Set.mapsTo_preimage _ _)) m
          (TopPair.singularCohomologyMap (ofInclusionIsoOfSubset P.V_subset_U).inv m β₀) := by
      have hmor : TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
          (TopTriple.innerPair.map p₂_tr) m ≫
          TopPair.singularCohomologyMap (ofInclusionIsoOfSubset hWV_X).inv m ≫
          TopPair.singularCohomologyMap (TopPair.ofSubsetMap e_V_hom heV_mapsW) m =
          TopPair.singularCohomologyMap (ofInclusionIsoOfSubset P.V_subset_U).inv m ≫
          TopPair.singularCohomologyMap
            (TopPair.ofSubsetMap (snd B₁ (TopCat.of ↥P.U)) (Set.mapsTo_preimage _ _)) m :=
        ((singularCohomologyMap_comp₃ (TopPair.ofSubsetMap e_V_hom heV_mapsW)
          (ofInclusionIsoOfSubset hWV_X).inv (TopTriple.innerPair.map p₂_tr) m).symm.trans
          (congrArg (fun f ↦ TopPair.singularCohomologyMap f m) h2)).trans
          (TopPair.singularCohomologyMap_comp
            (TopPair.ofSubsetMap (snd B₁ (TopCat.of ↥P.U)) (Set.mapsTo_preimage _ _))
            (ofInclusionIsoOfSubset P.V_subset_U).inv m)
      exact ConcreteCategory.congr_hom hmor β₀
    rw [hα_eq, hβ_eq] at hR
    rw [relProdCross_apply] at hL
    exact hL.trans hR
  -- Apply `tripleCohomologyδ_singularRelativeCup` and pull back along `e_out`.
  have hδ := tripleCohomologyδ_singularRelativeCup hA_X hV_X hW_X hWV_X rfl α β γ hγ
  have hδ_p₂ : tripleCohomologyδ T_VW m (m + 1) rfl β =
      TopPair.singularCohomologyMap (TopTriple.outerPair.map p₂_tr) (m + 1)
        (inclusionsTripleδ P.V_subset_U (Set.subset_univ P.U) m (m + 1) rfl β₀) := by
    rw [inclusionsTripleδ_eq P.V_subset_U (Set.subset_univ P.U) m (m + 1) rfl]
    exact (comp_apply_eq_comp (tripleCohomologyδ_naturality p₂_tr m (m + 1) rfl) β₀).symm
  have hδ_Φ : tripleCohomologyδ T_AW (r + m) (r + (m + 1)) rfl γ =
      TopPair.singularCohomologyMap (TopTriple.outerPair.map Φ_tr) (r + (m + 1))
        (inclusionsTripleδ Q_BC.V_subset_U (Set.subset_univ Q_BC.U) (r + m) (r + (m + 1))
          (by omega) γ_M) := by
    rw [inclusionsTripleδ_eq Q_BC.V_subset_U (Set.subset_univ Q_BC.U) (r + m) (r + (m + 1))
      (by omega)]
    exact (comp_apply_eq_comp
      (tripleCohomologyδ_naturality Φ_tr (r + m) (r + (m + 1)) rfl) γ_M).symm
  have hpull_out : TopPair.singularCohomologyMap (tubeExcisionMap hΦ P_AB hδ_AB) (r + (m + 1))
      (TopPair.singularCohomologyMap (OpenNhdPair.inclMap hQAB_le') (r + (m + 1))
        (inclusionsTripleδ Q_BC.V_subset_U (Set.subset_univ Q_BC.U) (r + m) (r + (m + 1))
          (by omega) γ_M)) =
      ((-1 : ℚ) ^ r) • relProdCross B₁ (TopCat.of ↥P_AB.U)
        (isOpen_unitBallComplClosedBall F δ)
        (P_AB.isOpen_V.preimage continuous_subtype_val) r (m + 1) (r + (m + 1)) rfl
        (thomClassUnitBall F hδ_AB.pos)
        (TopPair.singularCohomologyMap (ofInclusionIsoOfSubset P_AB.V_subset_U).inv (m + 1)
          (inclusionsTripleδ P.V_subset_U (Set.subset_univ P.U) m (m + 1) rfl β₀)) := by
    have hL : TopPair.singularCohomologyMap (tubeExcisionMap hΦ P_AB hδ_AB) (r + (m + 1))
        (TopPair.singularCohomologyMap (OpenNhdPair.inclMap hQAB_le') (r + (m + 1))
          (inclusionsTripleδ Q_BC.V_subset_U (Set.subset_univ Q_BC.U) (r + m) (r + (m + 1))
            (by omega) γ_M)) =
        TopPair.singularCohomologyMap e_out (r + (m + 1))
          (tripleCohomologyδ T_AW (r + m) (r + (m + 1)) rfl γ) := by
      have hmor : TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
          (OpenNhdPair.inclMap hQAB_le') (r + (m + 1)) ≫
          TopPair.singularCohomologyMap (tubeExcisionMap hΦ P_AB hδ_AB) (r + (m + 1)) =
          TopPair.singularCohomologyMap (TopTriple.outerPair.map Φ_tr) (r + (m + 1)) ≫
          TopPair.singularCohomologyMap e_out (r + (m + 1)) :=
        ((TopPair.singularCohomologyMap_comp (tubeExcisionMap hΦ P_AB hδ_AB)
          (OpenNhdPair.inclMap hQAB_le') (r + (m + 1))).symm.trans
          (congrArg (fun f ↦ TopPair.singularCohomologyMap f (r + (m + 1))) hcomp_out.symm)).trans
          (TopPair.singularCohomologyMap_comp e_out (TopTriple.outerPair.map Φ_tr) (r + (m + 1)))
      exact (comp_apply_eq_comp hmor _).trans
        (congrArg (TopPair.singularCohomologyMap e_out (r + (m + 1))).hom hδ_Φ.symm)
    have hR_nat := TopCat.singularRelativeCup_naturality (R := ratMod) (S := ratMod) (T := ratMod)
      (M := ratMod) (N := ratMod) (L := ratMod) (k := ℚ) (λ_ ratMod).inv (λ_ ratMod).hom
      (TopCat.isOpen_subtypeVal_preimage_preimage_fst_union (isOpen_unitBallComplClosedBall F δ))
      (TopCat.isOpen_subtypeVal_preimage_preimage_snd_union
        (P_AB.isOpen_V.preimage continuous_subtype_val))
      (hA_X.preimage continuous_subtype_val) (hV_X.preimage continuous_subtype_val)
      e_U_hom heU_mapsA heU_mapsV r (m + 1) (r + m + 1) (by omega) α
      (tripleCohomologyδ T_VW m (m + 1) rfl β)
    have h1' : TopPair.ofSubsetMap e_U_hom heU_mapsA ≫
        TopPair.ofSubsetMap (fst B₁ Y) (Set.mapsTo_preimage _ _) =
        TopPair.ofSubsetMap (fst B₁ (TopCat.of ↥P_AB.U)) (Set.mapsTo_preimage _ _) := by
      have hfst : e_U_hom ≫ fst B₁ Y = fst B₁ (TopCat.of ↥P_AB.U) :=
        TopCat.hom_ext (ContinuousMap.ext fun _ ↦ rfl)
      exact TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq heU_mapsA
        (Set.mapsTo_preimage _ _) (Set.mapsTo_preimage _ _) hfst
    have h2' : TopPair.ofSubsetMap e_U_hom heU_mapsV ≫ TopTriple.outerPair.map p₂_tr =
        TopPair.ofSubsetMap (snd B₁ (TopCat.of ↥P_AB.U)) (Set.mapsTo_preimage _ _) ≫
          (ofInclusionIsoOfSubset P_AB.V_subset_U).inv :=
      TopPair.hom_ext_of_fst _ (by
        ext x
        apply Subtype.ext
        have ha := TopPair.ofSubsetMap_fst_apply e_U_hom heU_mapsV x
        have hb := TopPair.ofSubsetMap_fst_apply (snd B₁ (TopCat.of ↥P_AB.U))
          (Set.mapsTo_preimage (snd B₁ (TopCat.of ↥P_AB.U)) (Subtype.val ⁻¹' P_AB.V)) x
        have hc : TopPair.Hom.fst (ofInclusionIsoOfSubset P_AB.V_subset_U).inv
            (snd B₁ (TopCat.of ↥P_AB.U) x) = snd B₁ (TopCat.of ↥P_AB.U) x :=
          congrArg (fun f ↦ f (snd B₁ (TopCat.of ↥P_AB.U) x))
            (ofInclusionIsoOfSubset_inv_fst P_AB.V_subset_U)
        have hL := congrArg (fun y ↦ (TopPair.Hom.fst (TopTriple.outerPair.map p₂_tr) y).1) ha
        have hR := congrArg Subtype.val
          ((congrArg (TopPair.Hom.fst (ofInclusionIsoOfSubset P_AB.V_subset_U).inv) hb).trans hc)
        exact hL.trans hR.symm)
    have hα' : TopPair.singularCohomologyMap (TopPair.ofSubsetMap e_U_hom heU_mapsA) r α =
        TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap (fst B₁ (TopCat.of ↥P_AB.U)) (Set.mapsTo_preimage _ _)) r
          (thomClassUnitBall F hδ_AB.pos) := by
      dsimp only [α]
      rw [← TopPair.singularCohomologyMap_comp_apply, h1']
    have hβ' : TopPair.singularCohomologyMap (TopPair.ofSubsetMap e_U_hom heU_mapsV) (m + 1)
        (tripleCohomologyδ T_VW m (m + 1) rfl β) =
        TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap (snd B₁ (TopCat.of ↥P_AB.U)) (Set.mapsTo_preimage _ _)) (m + 1)
          (TopPair.singularCohomologyMap (ofInclusionIsoOfSubset P_AB.V_subset_U).inv (m + 1)
            (inclusionsTripleδ P.V_subset_U (Set.subset_univ P.U) m (m + 1) rfl β₀)) := by
      have hmor : TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
          (TopTriple.outerPair.map p₂_tr) (m + 1) ≫
          TopPair.singularCohomologyMap (TopPair.ofSubsetMap e_U_hom heU_mapsV) (m + 1) =
          TopPair.singularCohomologyMap (ofInclusionIsoOfSubset P_AB.V_subset_U).inv (m + 1) ≫
          TopPair.singularCohomologyMap
            (TopPair.ofSubsetMap (snd B₁ (TopCat.of ↥P_AB.U)) (Set.mapsTo_preimage _ _))
            (m + 1) :=
        ((TopPair.singularCohomologyMap_comp (TopPair.ofSubsetMap e_U_hom heU_mapsV)
          (TopTriple.outerPair.map p₂_tr) (m + 1)).symm.trans
          (congrArg (fun f ↦ TopPair.singularCohomologyMap f (m + 1)) h2')).trans
          (TopPair.singularCohomologyMap_comp
            (TopPair.ofSubsetMap (snd B₁ (TopCat.of ↥P_AB.U)) (Set.mapsTo_preimage _ _))
            (ofInclusionIsoOfSubset P_AB.V_subset_U).inv (m + 1))
      exact (congrArg (TopPair.singularCohomologyMap (TopPair.ofSubsetMap e_U_hom heU_mapsV)
        (m + 1)).hom hδ_p₂).trans (comp_apply_eq_comp hmor _)
    rw [hα', hβ'] at hR_nat
    rw [relProdCross_apply]
    exact hL.trans ((congrArg (TopPair.singularCohomologyMap e_out (r + (m + 1))).hom hδ).trans
      ((map_smul (TopPair.singularCohomologyMap e_out (r + (m + 1))).hom _ _).trans
        (congrArg (((-1 : ℚ) ^ r) • ·) hR_nat.symm)))
  have hinv := congrArg (inv (TopPair.singularCohomologyMap (tubeExcisionMap hΦ P_AB hδ_AB)
      (r + (m + 1)))) hpull_out
  rw [← ConcreteCategory.comp_apply, IsIso.hom_inv_id, ModuleCat.id_apply, map_smul] at hinv
  have hι := congrArg (nbhdCohomologyι (r + (m + 1)) Q_AB) hinv
  rw [map_smul, ← ConcreteCategory.comp_apply,
    singularCohomologyMap_comp_nbhdCohomologyι (r + (m + 1)) hQAB_le'] at hι
  have hδ_M := ConcreteCategory.congr_hom
    (nbhdCohomologyι_tripleδ (X := M) (A := A) (B := B) (C := C)
      (n := r + m) (m := r + (m + 1)) (h := by omega) Q_BC) γ_M
  simp only [ConcreteCategory.comp_apply] at hδ_M
  have hfinal := congrArg (((-1 : ℚ) ^ r) • ·) (hδ_M.trans hι)
  rw [smul_smul, neg_one_pow_mul_self r, one_smul] at hfinal
  exact hfinal.symm

/-- **Four/Five Lemma for `thomGysin` on a closed triple `C ⊆ B ⊆ A`**: if `thomGysin` is an
isomorphism for `m ≥ m₀` and an epimorphism for `m + 1 = m₀` on both the outer pair `(A, B)`
and the inner pair `(B, C)` (with `ℋ^{r-1}(M; B, C) = 0` when `m₀ = 0 < r`), then the same
holds on the total pair `(A, C)`. -/
theorem epi_and_isIso_thomGysin_total_of_outer_inner
    {F : Type 0} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Y M : TopCat.{0}} [CompactSpace Y] [T2Space M]
    {Φ : TopCat.of (UnitBall F × Y) ⟶ M} (hΦ : IsOpenEmbedding Φ)
    {A B C : Set M} (hA : IsClosed A) (hB : IsClosed B) (hC : IsClosed C)
    (hBA : B ⊆ A) (hCB : C ⊆ B)
    {A₀ B₀ C₀ : Set Y} (hBA₀ : B₀ ⊆ A₀) (hCB₀ : C₀ ⊆ B₀)
    (hA₀ : zeroSection Φ ⁻¹' A ⊆ A₀) (hB₀ : zeroSection Φ ⁻¹' B ⊆ B₀)
    (hC₀ : zeroSection Φ ⁻¹' C ⊆ C₀) (m₀ : ℕ)
    (hAB_iso : ∀ m ≥ m₀, IsIso (thomGysin hΦ hA hB hA₀ hB₀ m))
    (hAB_epi : ∀ m, m + 1 = m₀ → Epi (thomGysin hΦ hA hB hA₀ hB₀ m))
    (hBC_iso : ∀ m ≥ m₀, IsIso (thomGysin hΦ hB hC hB₀ hC₀ m))
    (hBC_epi : ∀ m, m + 1 = m₀ → Epi (thomGysin hΦ hB hC hB₀ hC₀ m))
    (hzero : m₀ = 0 → 0 < Module.finrank ℝ F →
      IsZero (nbhdCohomology M B C (Module.finrank ℝ F - 1))) :
    (∀ m ≥ m₀, IsIso (thomGysin hΦ hA hC hA₀ hC₀ m)) ∧
      (∀ m, m + 1 = m₀ → Epi (thomGysin hΦ hA hC hA₀ hC₀ m)) := by
  let r := Module.finrank ℝ F
  let sgn : ℚ := (-1 : ℚ) ^ r
  have hsgn : sgn ≠ 0 := neg_one_pow_ne_zero r
  have hcomm_out : ∀ k, (nbhdCohomologyRes (X := M) Set.Subset.rfl hCB (r + k)).hom.comp
        (thomGysin hΦ hA hB hA₀ hB₀ k).hom =
      (thomGysin hΦ hA hC hA₀ hC₀ k).hom.comp
        (nbhdCohomologyRes (X := Y) Set.Subset.rfl hCB₀ k).hom := fun k ↦
    congrArg ModuleCat.Hom.hom
      (thomGysin_res hΦ hA hB hA hC Set.Subset.rfl hCB hA₀ hB₀ hA₀ hC₀
        Set.Subset.rfl hCB₀ k).symm
  have hcomm_in : ∀ k, (nbhdCohomologyRes (X := M) hBA Set.Subset.rfl (r + k)).hom.comp
        (thomGysin hΦ hA hC hA₀ hC₀ k).hom =
      (thomGysin hΦ hB hC hB₀ hC₀ k).hom.comp
        (nbhdCohomologyRes (X := Y) hBA₀ Set.Subset.rfl k).hom := fun k ↦
    congrArg ModuleCat.Hom.hom
      (thomGysin_res hΦ hA hC hB hC hBA Set.Subset.rfl hA₀ hC₀ hB₀ hC₀
        hBA₀ Set.Subset.rfl k).symm
  have hcomm_δ : ∀ k, (nbhdTripleδ (X := M) (A := A) (B := B) (C := C)
        (r + k) (r + (k + 1)) (by omega)).hom.comp (thomGysin hΦ hB hC hB₀ hC₀ k).hom =
      (thomGysin hΦ hA hB hA₀ hB₀ (k + 1)).hom.comp
        (sgn • (nbhdTripleδ (X := Y) (A := A₀) (B := B₀) (C := C₀)
          k (k + 1) rfl).hom) := by
    intro k
    have h1 := thomGysin_tripleδ hΦ hA hB hC hA₀ hB₀ hC₀ k (k + 1) rfl
    have h2 := congrArg (sgn • ·) h1
    rw [smul_smul, neg_one_pow_mul_self r, one_smul] at h2
    ext x
    have hx := ConcreteCategory.congr_hom h2 x
    simpa [r, ModuleCat.hom_comp, ModuleCat.hom_smul] using hx.symm
  constructor
  · intro m hm
    rw [ConcreteCategory.isIso_iff_bijective]
    cases m with
    | zero =>
      have hm₀ : m₀ = 0 := Nat.le_zero.1 hm
      have hf₀ : Function.Injective (nbhdCohomologyRes (X := Y) Set.Subset.rfl hCB₀ 0).hom :=
        (ModuleCat.mono_iff_injective _).1 (mono_nbhdTriple_zero hBA₀ hCB₀)
      have hg₀ : Function.Injective
          (nbhdCohomologyRes (X := M) (A := A) Set.Subset.rfl hCB (r + 0)).hom := by
        rcases Nat.eq_zero_or_pos r with hr0 | hrpos
        · exact (ModuleCat.mono_iff_injective _).1 (by rw [hr0]; exact mono_nbhdTriple_zero hBA hCB)
        · exact (ModuleCat.mono_iff_injective _).1
            ((nbhdTriple_exact_outer hBA hCB (r - 1) (r + 0) (by omega)).mono_g
              ((hzero hm₀ hrpos).eq_of_src _ _))
      have h0Y : Function.Exact (0 : Unit →ₗ[ℚ] nbhdCohomology Y A₀ B₀ 0)
          (nbhdCohomologyRes (X := Y) Set.Subset.rfl hCB₀ 0).hom := fun y ↦ by
        simp only [Set.mem_range, LinearMap.zero_apply, exists_const]
        exact ⟨fun hy ↦ (hf₀ (hy.trans (map_zero _).symm)).symm,
          fun hy ↦ hy ▸ map_zero _⟩
      have h0M : Function.Exact (0 : Unit →ₗ[ℚ] nbhdCohomology M A B (r + 0))
          (nbhdCohomologyRes (X := M) Set.Subset.rfl hCB (r + 0)).hom := fun y ↦ by
        simp only [Set.mem_range, LinearMap.zero_apply, exists_const]
        exact ⟨fun hy ↦ (hg₀ (hy.trans (map_zero _).symm)).symm,
          fun hy ↦ hy ▸ map_zero _⟩
      exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
        (0 : Unit →ₗ[ℚ] nbhdCohomology Y A₀ B₀ 0)
        (nbhdCohomologyRes (X := Y) Set.Subset.rfl hCB₀ 0).hom
        (nbhdCohomologyRes (X := Y) hBA₀ Set.Subset.rfl 0).hom
        (sgn • (nbhdTripleδ (X := Y) (A := A₀) (B := B₀) (C := C₀) 0 1 rfl).hom)
        (0 : Unit →ₗ[ℚ] nbhdCohomology M A B (r + 0))
        (nbhdCohomologyRes (X := M) Set.Subset.rfl hCB (r + 0)).hom
        (nbhdCohomologyRes (X := M) hBA Set.Subset.rfl (r + 0)).hom
        (nbhdTripleδ (X := M) (A := A) (B := B) (C := C) (r + 0) (r + 1) (by omega)).hom
        (0 : Unit →ₗ[ℚ] Unit)
        (thomGysin hΦ hA hB hA₀ hB₀ 0).hom
        (thomGysin hΦ hA hC hA₀ hC₀ 0).hom
        (thomGysin hΦ hB hC hB₀ hC₀ 0).hom
        (thomGysin hΦ hA hB hA₀ hB₀ 1).hom
        (by ext; simp) (hcomm_out 0) (hcomm_in 0) (hcomm_δ 0)
        h0Y (exact_of_shortComplex (nbhdTriple_exact_total hBA₀ hCB₀ 0))
        (exact_smul_right hsgn (exact_of_shortComplex (nbhdTriple_exact_inner hBA₀ hCB₀ 0 1 rfl)))
        h0M (exact_of_shortComplex (nbhdTriple_exact_total hBA hCB (r + 0)))
        (exact_of_shortComplex (nbhdTriple_exact_inner hBA hCB (r + 0) (r + 1) (by omega)))
        (fun | .unit => ⟨.unit, rfl⟩)
        (bijective_of_iso (hAB_iso 0 hm)) (bijective_of_iso (hBC_iso 0 hm))
        (bijective_of_iso (hAB_iso 1 (by omega))).1
    | succ k =>
      have hBC_k_surj : Function.Surjective (thomGysin hΦ hB hC hB₀ hC₀ k).hom := by
        rcases eq_or_lt_of_le hm with hEq | hLt
        · exact (ModuleCat.epi_iff_surjective _).1 (hBC_epi k hEq.symm)
        · exact (bijective_of_iso (hBC_iso k (Nat.lt_succ_iff.1 hLt))).2
      exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
        (sgn • (nbhdTripleδ (X := Y) (A := A₀) (B := B₀) (C := C₀) k (k + 1) rfl).hom)
        (nbhdCohomologyRes (X := Y) Set.Subset.rfl hCB₀ (k + 1)).hom
        (nbhdCohomologyRes (X := Y) hBA₀ Set.Subset.rfl (k + 1)).hom
        (sgn • (nbhdTripleδ (X := Y) (A := A₀) (B := B₀) (C := C₀)
          (k + 1) (k + 2) rfl).hom)
        (nbhdTripleδ (X := M) (A := A) (B := B) (C := C) (r + k) (r + (k + 1)) (by omega)).hom
        (nbhdCohomologyRes (X := M) Set.Subset.rfl hCB (r + (k + 1))).hom
        (nbhdCohomologyRes (X := M) hBA Set.Subset.rfl (r + (k + 1))).hom
        (nbhdTripleδ (X := M) (A := A) (B := B) (C := C)
          (r + (k + 1)) (r + (k + 2)) (by omega)).hom
        (thomGysin hΦ hB hC hB₀ hC₀ k).hom
        (thomGysin hΦ hA hB hA₀ hB₀ (k + 1)).hom
        (thomGysin hΦ hA hC hA₀ hC₀ (k + 1)).hom
        (thomGysin hΦ hB hC hB₀ hC₀ (k + 1)).hom
        (thomGysin hΦ hA hB hA₀ hB₀ (k + 2)).hom
        (hcomm_δ k) (hcomm_out (k + 1)) (hcomm_in (k + 1)) (hcomm_δ (k + 1))
        (exact_smul_left hsgn (exact_of_shortComplex
          (nbhdTriple_exact_outer hBA₀ hCB₀ k (k + 1) rfl)))
        (exact_of_shortComplex (nbhdTriple_exact_total hBA₀ hCB₀ (k + 1)))
        (exact_smul_right hsgn (exact_of_shortComplex
          (nbhdTriple_exact_inner hBA₀ hCB₀ (k + 1) (k + 2) rfl)))
        (exact_of_shortComplex (nbhdTriple_exact_outer hBA hCB (r + k) (r + (k + 1)) (by omega)))
        (exact_of_shortComplex (nbhdTriple_exact_total hBA hCB (r + (k + 1))))
        (exact_of_shortComplex
          (nbhdTriple_exact_inner hBA hCB (r + (k + 1)) (r + (k + 2)) (by omega)))
        hBC_k_surj (bijective_of_iso (hAB_iso (k + 1) hm))
        (bijective_of_iso (hBC_iso (k + 1) hm)) (bijective_of_iso (hAB_iso (k + 2) (by omega))).1
  · intro m hm
    rw [ModuleCat.epi_iff_surjective]
    exact LinearMap.surjective_of_surjective_of_surjective_of_injective
      (nbhdCohomologyRes (X := Y) Set.Subset.rfl hCB₀ m).hom
      (nbhdCohomologyRes (X := Y) hBA₀ Set.Subset.rfl m).hom
      (sgn • (nbhdTripleδ (X := Y) (A := A₀) (B := B₀) (C := C₀) m (m + 1) rfl).hom)
      (nbhdCohomologyRes (X := M) Set.Subset.rfl hCB (r + m)).hom
      (nbhdCohomologyRes (X := M) hBA Set.Subset.rfl (r + m)).hom
      (nbhdTripleδ (X := M) (A := A) (B := B) (C := C) (r + m) (r + (m + 1)) (by omega)).hom
      (thomGysin hΦ hA hB hA₀ hB₀ m).hom (thomGysin hΦ hA hC hA₀ hC₀ m).hom
      (thomGysin hΦ hB hC hB₀ hC₀ m).hom (thomGysin hΦ hA hB hA₀ hB₀ (m + 1)).hom
      (hcomm_out m) (hcomm_in m) (hcomm_δ m)
      (exact_smul_right hsgn
        (exact_of_shortComplex (nbhdTriple_exact_inner hBA₀ hCB₀ m (m + 1) rfl)))
      (exact_of_shortComplex (nbhdTriple_exact_total hBA hCB (r + m)))
      (exact_of_shortComplex (nbhdTriple_exact_inner hBA hCB (r + m) (r + (m + 1)) (by omega)))
      ((ModuleCat.epi_iff_surjective _).1 (hAB_epi m hm))
      ((ModuleCat.epi_iff_surjective _).1 (hBC_epi m hm))
      (bijective_of_iso (hAB_iso (m + 1) hm.ge)).1

end TubularGysinTriple

/-! ### 2. Product Thom Isomorphism -/

section ProductThomIso

variable {F : Type 0} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
private def unitBallProdSubtypeIso (U : TopCat.{0}) (V : Set U) :
    TopCat.of (UnitBall F) ⊗ TopCat.of ↥V ≅
      TopCat.of ↥(snd (TopCat.of (UnitBall F)) U ⁻¹' V) where
  hom := TopCat.ofHom ⟨fun x ↦
      ⟨(fst (TopCat.of (UnitBall F)) (TopCat.of ↥V) x,
        (snd (TopCat.of (UnitBall F)) (TopCat.of ↥V) x).1),
      (snd (TopCat.of (UnitBall F)) (TopCat.of ↥V) x).2⟩,
    ((fst (TopCat.of (UnitBall F)) (TopCat.of ↥V)).hom.continuous.prodMk
      (continuous_subtype_val.comp
        (snd (TopCat.of (UnitBall F)) (TopCat.of ↥V)).hom.continuous)).subtype_mk _⟩
  inv := TopCat.ofHom ⟨fun x ↦
      (fst (TopCat.of (UnitBall F)) U x.1, ⟨snd (TopCat.of (UnitBall F)) U x.1, x.2⟩),
    ((fst (TopCat.of (UnitBall F)) U).hom.continuous.comp continuous_subtype_val).prodMk
      (((snd (TopCat.of (UnitBall F)) U).hom.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  hom_inv_id := TopCat.hom_ext (ContinuousMap.ext fun _ ↦ rfl)
  inv_hom_id := TopCat.hom_ext (ContinuousMap.ext fun _ ↦ Subtype.ext rfl)

/-- **Product vanishing below fiber dimension**: for `0 < δ < 1`, any `U : TopCat.{0}`, open
`V ⊆ U`, and `n < dim_ℝ F`,
`H^n(B₁(F) × U, (B₁(F) \ K_δ) × U ∪ B₁(F) × V; ℚ) = 0`. -/
theorem isZero_singularCohomology_unitBall_prod_lt
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (U : TopCat.{0}) {V : Set U} (hV : IsOpen V)
    {n : ℕ} (hn : n < Module.finrank ℝ F) :
    IsZero ((TopPair.ofSubset
      (fst (TopCat.of (UnitBall F)) U ⁻¹' unitBallComplClosedBall F δ ∪
        snd (TopCat.of (UnitBall F)) U ⁻¹' V)).singularCohomology ratMod ℚ ratMod n) := by
  let B₁ := TopCat.of (UnitBall F)
  let X : TopCat.{0} := B₁ ⊗ U
  let A_B : Set X := fst B₁ U ⁻¹' unitBallComplClosedBall F δ
  let V_B : Set X := snd B₁ U ⁻¹' V
  let W_B : Set X := ∅
  have hA_B : IsOpen A_B := (isOpen_unitBallComplClosedBall F δ).preimage (fst B₁ U).hom.continuous
  have hV_B : IsOpen V_B := hV.preimage (snd B₁ U).hom.continuous
  let T := TopTriple.ofSubset (Set.union_subset_union_right A_B (Set.empty_subset V_B))
  have htot : IsZero ((TopTriple.totalPair.obj T).singularCohomology ratMod ℚ ratMod n) := by
    have hset : A_B ∪ W_B = A_B := Set.union_empty A_B
    let e : TopTriple.totalPair.obj T ≅ TopPair.ofSubset A_B := ofSubsetIsoEq hset
    exact (isZero_singularCohomology_unitBall_prod_empty_lt hδ0 hδ1 U hn).of_iso
      ((TopPair.singularCohomologyFunctor ratMod ℚ ratMod n).mapIso e.symm.op)
  cases n with
  | zero =>
    exact (Limits.IsZero.iff_id_eq_zero _).2
      ((mono_tripleCohomologyMap_totalToOuter_zero T).right_cancellation (𝟙 _) 0
        (by rw [Category.id_comp, Limits.zero_comp]; exact htot.eq_of_tgt _ 0))
  | succ k =>
    let e_V := unitBallProdSubtypeIso (F := F) U V
    let e_in : TopPair.ofSubset
        (fst B₁ (TopCat.of ↥V) ⁻¹' unitBallComplClosedBall F δ) ≅
        TopPair.ofSubset
          ((Subtype.val ⁻¹' A_B : Set (TopCat.of ↥V_B)) ∪
            (Subtype.val ⁻¹' W_B : Set (TopCat.of ↥V_B))) :=
      { hom := TopPair.ofSubsetMap e_V.hom (fun _ hx ↦ Or.inl hx)
        inv := TopPair.ofSubsetMap e_V.inv (fun _ hx ↦ hx.elim id False.elim)
        hom_inv_id := (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _
          (mapsTo_id_of_subset Set.Subset.rfl) e_V.hom_inv_id).trans (TopPair.ofSubsetMap_id _)
        inv_hom_id := (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _
          (mapsTo_id_of_subset Set.Subset.rfl) e_V.inv_hom_id).trans (TopPair.ofSubsetMap_id _) }
    have hinn : IsZero ((TopTriple.innerPair.obj T).singularCohomology ratMod ℚ ratMod k) :=
      ((isZero_singularCohomology_unitBall_prod_empty_lt hδ0 hδ1 (TopCat.of ↥V)
        (Nat.lt_of_succ_lt hn)).of_iso
        ((TopPair.singularCohomologyFunctor ratMod ℚ ratMod k).mapIso e_in.op)).of_iso
        (@asIso _ _ _ _ _ (isIso_singularCohomologyMap_tripleCupExcisionMap hA_B hV_B isOpen_empty
          (Set.empty_subset V_B) k))
    exact (tripleCohomology_exact_outer T k (k + 1) rfl).isZero_X₂
      (hinn.eq_of_src _ _) (htot.eq_of_tgt _ _)

/-- **Product Thom isomorphism on open pairs `(U, V)`**: for `0 < δ < 1`, any `U : TopCat.{0}`,
open `V ⊆ U`, and `m : ℕ`, relative cross product with `thomClassUnitBall F hδ0` is an
isomorphism
`H^m(U, V; ℚ) ≅ H^{r + m}(B₁(F) × U, (B₁(F) \ K_δ) × U ∪ B₁(F) × V; ℚ)`. -/
theorem isIso_relProdCross_unitBall {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (U : TopCat.{0}) {V : Set U} (hV : IsOpen V) (m : ℕ) :
    IsIso (ModuleCat.ofHom (relProdCross (TopCat.of (UnitBall F)) U
      (isOpen_unitBallComplClosedBall F δ) hV
      (Module.finrank ℝ F) m (Module.finrank ℝ F + m) rfl (thomClassUnitBall F hδ0))) := by
  let B₁ := TopCat.of (UnitBall F)
  let X : TopCat.{0} := B₁ ⊗ U
  let r := Module.finrank ℝ F
  let A_B : Set X := fst B₁ U ⁻¹' unitBallComplClosedBall F δ
  let V_B : Set X := snd B₁ U ⁻¹' V
  let W_B : Set X := ∅
  have hA_B : IsOpen A_B := (isOpen_unitBallComplClosedBall F δ).preimage (fst B₁ U).hom.continuous
  have hV_B : IsOpen V_B := hV.preimage (snd B₁ U).hom.continuous
  let T_U := TopTriple.ofSubset (Set.empty_subset V)
  let T_BU := TopTriple.ofSubset (Set.union_subset_union_right A_B (Set.empty_subset V_B))
  have hexc_iso : ∀ k, IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
      (tripleCupExcisionMap A_B (Set.empty_subset V_B)) k) := fun k ↦
    isIso_singularCohomologyMap_tripleCupExcisionMap hA_B hV_B isOpen_empty
      (Set.empty_subset V_B) k
  -- Identify `T_BU.totalPair` and `T_BU.innerPair` with product pairs.
  have hset_tot : A_B ∪ W_B = A_B ∪ snd B₁ U ⁻¹' (∅ : Set U) := by simp [W_B]
  let e_tot : TopPair.ofSubset (A_B ∪ snd B₁ U ⁻¹' (∅ : Set U)) ≅
      TopTriple.totalPair.obj T_BU :=
    ofSubsetIsoEq hset_tot.symm
  let e_V_top := unitBallProdSubtypeIso (F := F) U V
  let e_in : TopPair.ofSubset
      (fst B₁ (TopCat.of ↥V) ⁻¹' unitBallComplClosedBall F δ ∪
        snd B₁ (TopCat.of ↥V) ⁻¹' (∅ : Set (TopCat.of ↥V))) ≅
      TopPair.ofSubset
        ((Subtype.val ⁻¹' A_B : Set (TopCat.of ↥V_B)) ∪
          (Subtype.val ⁻¹' W_B : Set (TopCat.of ↥V_B))) :=
    { hom := TopPair.ofSubsetMap e_V_top.hom (fun _ hx ↦ hx.elim Or.inl False.elim)
      inv := TopPair.ofSubsetMap e_V_top.inv (fun _ hx ↦ hx.elim Or.inl False.elim)
      hom_inv_id := (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _
        (mapsTo_id_of_subset Set.Subset.rfl) e_V_top.hom_inv_id).trans (TopPair.ofSubsetMap_id _)
      inv_hom_id := (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _
        (mapsTo_id_of_subset Set.Subset.rfl) e_V_top.inv_hom_id).trans (TopPair.ofSubsetMap_id _) }
  let e_U_in : TopPair.ofSubset (∅ : Set (TopCat.of ↥V)) ≅ TopTriple.innerPair.obj T_U :=
    ofSubsetIsoEq Set.preimage_empty.symm ≪≫ (ofInclusionIsoOfSubset (Set.empty_subset V)).symm
  -- Define the three vertical maps of the triple ladder in every degree `k`.
  let φ_out (k : ℕ) : (TopTriple.outerPair.obj T_U).singularCohomology ratMod ℚ ratMod k ⟶
      (TopTriple.outerPair.obj T_BU).singularCohomology ratMod ℚ ratMod (r + k) :=
    ModuleCat.ofHom (relProdCross B₁ U (isOpen_unitBallComplClosedBall F δ) hV r k (r + k) rfl
      (thomClassUnitBall F hδ0))
  let φ_tot (k : ℕ) : (TopTriple.totalPair.obj T_U).singularCohomology ratMod ℚ ratMod k ⟶
      (TopTriple.totalPair.obj T_BU).singularCohomology ratMod ℚ ratMod (r + k) :=
    ModuleCat.ofHom (relProdCross B₁ U (isOpen_unitBallComplClosedBall F δ) isOpen_empty
        r k (r + k) rfl (thomClassUnitBall F hδ0)) ≫
      TopPair.singularCohomologyMap e_tot.inv (r + k)
  let φ_in (k : ℕ) : (TopTriple.innerPair.obj T_U).singularCohomology ratMod ℚ ratMod k ⟶
      (TopTriple.innerPair.obj T_BU).singularCohomology ratMod ℚ ratMod (r + k) :=
    TopPair.singularCohomologyMap e_U_in.hom k ≫
      ModuleCat.ofHom (relProdCross B₁ (TopCat.of ↥V) (isOpen_unitBallComplClosedBall F δ)
        isOpen_empty r k (r + k) rfl (thomClassUnitBall F hδ0)) ≫
      TopPair.singularCohomologyMap e_in.inv (r + k) ≫
      @inv _ _ _ _ _ (hexc_iso (r + k))
  have htot_iso : ∀ k, IsIso (φ_tot k) := fun k ↦
    @IsIso.comp_isIso _ _ _ _ _ _ _
      (isIso_relProdCross_unitBall_empty (F := F) hδ0 hδ1 U k)
      (isIso_singularCohomologyMap_of_iso e_tot.symm (r + k))
  have hinn_iso : ∀ k, IsIso (φ_in k) := fun k ↦
    @IsIso.comp_isIso _ _ _ _ _ _ _ (isIso_singularCohomologyMap_of_iso e_U_in k)
      (@IsIso.comp_isIso _ _ _ _ _ _ _
        (isIso_relProdCross_unitBall_empty (F := F) hδ0 hδ1 (TopCat.of ↥V) k)
        (@IsIso.comp_isIso _ _ _ _ _ _ _ (isIso_singularCohomologyMap_of_iso e_in.symm (r + k))
          (@IsIso.inv_isIso _ _ _ _ _ (hexc_iso (r + k)))))
  -- Check the three squares of the ladder!
  have hcomm_out : ∀ k,
      (TopPair.singularCohomologyMap (TopTriple.totalToOuter.app T_BU) (r + k)).hom.comp
        (φ_out k).hom =
      (φ_tot k).hom.comp
        (TopPair.singularCohomologyMap (TopTriple.totalToOuter.app T_U) k).hom := by
    intro k
    ext β
    simp only [LinearMap.coe_comp, Function.comp_apply, φ_out, φ_tot]
    have hnat := relProdCross_naturality (isOpen_unitBallComplClosedBall F δ) isOpen_empty
      (isOpen_unitBallComplClosedBall F δ) hV (𝟙 B₁) (𝟙 U)
      (mapsTo_id_of_subset Set.Subset.rfl) (mapsTo_id_of_subset (Set.empty_subset V))
      r k (r + k) rfl (thomClassUnitBall F hδ0) β
    rw [TopPair.ofSubsetMap_id, TopPair.singularCohomologyMap_id, ModuleCat.id_apply] at hnat
    have h1 : TopPair.ofSubsetMap (𝟙 U) (mapsTo_id_of_subset (Set.empty_subset V)) =
        TopTriple.totalToOuter.app T_U :=
      (TopTriple.totalToOuter_app_ofSubset (Set.empty_subset V)).symm
    have h2 : e_tot.inv ≫ TopPair.ofSubsetMap (𝟙 B₁ ⊗ₘ 𝟙 U)
        ((TopCat.mapsTo_tensorHom_preimage_fst (𝟙 B₁) (𝟙 U)
            (mapsTo_id_of_subset Set.Subset.rfl)).union_union
          (TopCat.mapsTo_tensorHom_preimage_snd (𝟙 B₁) (𝟙 U)
            (mapsTo_id_of_subset (Set.empty_subset V)))) =
        TopTriple.totalToOuter.app T_BU := by
      rw [TopTriple.totalToOuter_app_ofSubset]
      have hfst : 𝟙 X ≫ (𝟙 B₁ ⊗ₘ 𝟙 U) = 𝟙 X := TopCat.hom_ext (ContinuousMap.ext fun _ ↦ rfl)
      exact TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ hfst
    rw [h1] at hnat
    have h3 := congrArg (TopPair.singularCohomologyMap e_tot.inv (r + k)) hnat
    rw [← TopPair.singularCohomologyMap_comp_apply, h2] at h3
    exact h3.symm
  have hφ_in_cancel : ∀ k,
      φ_in k ≫ TopPair.singularCohomologyMap (tripleCupExcisionMap A_B (Set.empty_subset V_B))
        (r + k) ≫ TopPair.singularCohomologyMap e_in.hom (r + k) =
      TopPair.singularCohomologyMap e_U_in.hom k ≫
        ModuleCat.ofHom (relProdCross B₁ (TopCat.of ↥V) (isOpen_unitBallComplClosedBall F δ)
          isOpen_empty r k (r + k) rfl (thomClassUnitBall F hδ0)) := fun k ↦ by
    have h1 := @IsIso.inv_hom_id _ _ _ _ _ (hexc_iso (r + k))
    have h2 : TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
        e_in.inv (r + k) ≫ TopPair.singularCohomologyMap e_in.hom (r + k) = 𝟙 _ := by
      rw [← TopPair.singularCohomologyMap_comp, e_in.hom_inv_id, TopPair.singularCohomologyMap_id]
    have hstep : (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
          e_in.inv (r + k) ≫ @inv _ _ _ _ _ (hexc_iso (r + k))) ≫
        TopPair.singularCohomologyMap (tripleCupExcisionMap A_B (Set.empty_subset V_B)) (r + k) ≫
        TopPair.singularCohomologyMap e_in.hom (r + k) = 𝟙 _ := by
      rw [Category.assoc, ← Category.assoc (@inv _ _ _ _ _ (hexc_iso (r + k))), h1,
        Category.id_comp, h2]
    dsimp only [φ_in]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hstep).trans (Category.comp_id _))))
  have hcomm_in : ∀ k,
      (TopPair.singularCohomologyMap (TopTriple.innerToTotal.app T_BU) (r + k)).hom.comp
        (φ_tot k).hom =
      (φ_in k).hom.comp
        (TopPair.singularCohomologyMap (TopTriple.innerToTotal.app T_U) k).hom := by
    intro k
    ext β
    apply (bijective_of_iso (hexc_iso (r + k))).1
    apply (bijective_of_iso (isIso_singularCohomologyMap_of_iso e_in (r + k))).1
    let jV : TopCat.of ↥V ⟶ U := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    have hmaps_jV : Set.MapsTo jV (∅ : Set (TopCat.of ↥V)) (∅ : Set U) := fun _ hx ↦ False.elim hx
    have hmaps_BjV : Set.MapsTo (𝟙 B₁ ⊗ₘ jV)
        (fst B₁ (TopCat.of ↥V) ⁻¹' unitBallComplClosedBall F δ ∪
          snd B₁ (TopCat.of ↥V) ⁻¹' (∅ : Set (TopCat.of ↥V)))
        (fst B₁ U ⁻¹' unitBallComplClosedBall F δ ∪ snd B₁ U ⁻¹' (∅ : Set U)) :=
      (TopCat.mapsTo_tensorHom_preimage_fst (𝟙 B₁) jV
        (mapsTo_id_of_subset Set.Subset.rfl)).union_union
        (TopCat.mapsTo_tensorHom_preimage_snd (𝟙 B₁) jV hmaps_jV)
    have hnat := relProdCross_naturality (isOpen_unitBallComplClosedBall F δ) isOpen_empty
      (isOpen_unitBallComplClosedBall F δ) isOpen_empty (𝟙 B₁) jV
      (mapsTo_id_of_subset Set.Subset.rfl) hmaps_jV r k (r + k) rfl
      (thomClassUnitBall F hδ0) β
    rw [TopPair.ofSubsetMap_id, TopPair.singularCohomologyMap_id, ModuleCat.id_apply] at hnat
    have h1 : e_U_in.hom ≫ TopTriple.innerToTotal.app T_U = TopPair.ofSubsetMap jV hmaps_jV := by
      refine TopPair.hom_ext_of_fst _ (TopCat.hom_ext (ContinuousMap.ext fun x ↦ ?_))
      have ha : TopPair.Hom.fst (ofSubsetIsoEq (X := TopCat.of ↥V)
          (Set.preimage_empty (f := (Subtype.val : ↥V → U))).symm).hom x = x :=
        TopPair.ofSubsetMap_fst_apply _ _ x
      have hb : TopPair.Hom.fst (ofInclusionIsoOfSubset (Set.empty_subset V)).inv x = x :=
        congrArg (fun f ↦ f x) (ofInclusionIsoOfSubset_inv_fst (Set.empty_subset V))
      have hc : TopPair.Hom.fst (TopPair.ofSubsetMap jV hmaps_jV) x = jV x :=
        TopPair.ofSubsetMap_fst_apply jV hmaps_jV x
      exact (congrArg Subtype.val ((congrArg
        (TopPair.Hom.fst (ofInclusionIsoOfSubset (Set.empty_subset V)).inv) ha).trans hb)).trans
        hc.symm
    have h2 : e_in.hom ≫ tripleCupExcisionMap A_B (Set.empty_subset V_B) ≫
        TopTriple.innerToTotal.app T_BU ≫ e_tot.inv =
        TopPair.ofSubsetMap (𝟙 B₁ ⊗ₘ jV) hmaps_BjV := by
      refine TopPair.hom_ext_of_fst _ (TopCat.hom_ext (ContinuousMap.ext fun x ↦ ?_))
      have ha : TopPair.Hom.fst e_in.hom x = e_V_top.hom x := TopPair.ofSubsetMap_fst_apply _ _ x
      have hb := tripleCupExcisionMap_fst_val A_B (Set.empty_subset V_B) (e_V_top.hom x)
      have hc : TopPair.Hom.fst e_tot.inv (e_V_top.hom x).1 = (e_V_top.hom x).1 :=
        TopPair.ofSubsetMap_fst_apply _ _ _
      have hd := TopPair.ofSubsetMap_fst_apply (𝟙 B₁ ⊗ₘ jV) hmaps_BjV x
      exact ((congrArg (TopPair.Hom.fst e_tot.inv)
        ((congrArg (fun y ↦ (TopPair.Hom.fst (tripleCupExcisionMap A_B (Set.empty_subset V_B))
          y).1) ha).trans hb)).trans hc).trans hd.symm
    have hLmor : TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
        e_tot.inv (r + k) ≫
        TopPair.singularCohomologyMap (TopTriple.innerToTotal.app T_BU) (r + k) ≫
        TopPair.singularCohomologyMap (tripleCupExcisionMap A_B (Set.empty_subset V_B)) (r + k) ≫
        TopPair.singularCohomologyMap e_in.hom (r + k) =
        TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 B₁ ⊗ₘ jV) hmaps_BjV) (r + k) :=
      (singularCohomologyMap_comp₄ e_in.hom (tripleCupExcisionMap A_B (Set.empty_subset V_B))
        (TopTriple.innerToTotal.app T_BU) e_tot.inv (r + k)).symm.trans
        (congrArg (fun f ↦ TopPair.singularCohomologyMap f (r + k)) h2)
    have hRmor : TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
        (TopTriple.innerToTotal.app T_U) k ≫
        TopPair.singularCohomologyMap e_U_in.hom k =
        TopPair.singularCohomologyMap (TopPair.ofSubsetMap jV hmaps_jV) k :=
      (TopPair.singularCohomologyMap_comp e_U_in.hom (TopTriple.innerToTotal.app T_U) k).symm.trans
        (congrArg (fun f ↦ TopPair.singularCohomologyMap f k) h1)
    have hL := ConcreteCategory.congr_hom hLmor
      (relProdCross B₁ U (isOpen_unitBallComplClosedBall F δ) isOpen_empty
        r k (r + k) rfl (thomClassUnitBall F hδ0) β)
    have hR := (ConcreteCategory.congr_hom (hφ_in_cancel k)
      (TopPair.singularCohomologyMap (TopTriple.innerToTotal.app T_U) k β)).trans
      (congrArg (relProdCross B₁ (TopCat.of ↥V) (isOpen_unitBallComplClosedBall F δ)
        isOpen_empty r k (r + k) rfl (thomClassUnitBall F hδ0))
        (ConcreteCategory.congr_hom hRmor β))
    exact hL.trans (hnat.symm.trans hR.symm)
  let sgn : ℚ := (-1 : ℚ) ^ r
  have hsgn : sgn ≠ 0 := neg_one_pow_ne_zero r
  have hcomm_δ : ∀ k,
      (tripleCohomologyδ T_BU (r + k) (r + (k + 1)) (by omega)).hom.comp (φ_in k).hom =
      (φ_out (k + 1)).hom.comp (sgn • (tripleCohomologyδ T_U k (k + 1) rfl).hom) := by
    intro k
    let p₂_tr : TopTriple.ofSubset (Set.empty_subset V_B) ⟶ T_U :=
      ObjectProperty.homMk
        (ComposableArrows.homMk₂
          (TopCat.ofHom ⟨fun x ↦ ⟨snd B₁ U x.1, x.2⟩,
            ((snd B₁ U).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩)
          (TopCat.ofHom ⟨fun x ↦ ⟨snd B₁ U x.1, x.2⟩,
            ((snd B₁ U).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩)
          (snd B₁ U)
          (TopCat.hom_ext (ContinuousMap.ext fun _ ↦ Subtype.ext rfl))
          (TopCat.hom_ext (ContinuousMap.ext fun _ ↦ rfl)))
    ext β₀
    let α := TopPair.singularCohomologyMap
      (TopPair.ofSubsetMap (fst B₁ U) (Set.mapsTo_preimage _ _)) r (thomClassUnitBall F hδ0)
    let β := TopPair.singularCohomologyMap (TopTriple.innerPair.map p₂_tr) k β₀
    let γ := φ_in k β₀
    have hmapsA : Set.MapsTo e_V_top.hom
        (fst B₁ (TopCat.of ↥V) ⁻¹' unitBallComplClosedBall F δ)
        (Subtype.val ⁻¹' A_B : Set (TopCat.of ↥V_B)) := fun _ hx ↦ hx
    have hmapsV : Set.MapsTo e_V_top.hom
        (snd B₁ (TopCat.of ↥V) ⁻¹' (∅ : Set (TopCat.of ↥V)))
        (Subtype.val ⁻¹' W_B : Set (TopCat.of ↥V_B)) := fun _ hx ↦ False.elim hx
    have hγ : TopPair.singularCohomologyMap (tripleCupExcisionMap A_B (Set.empty_subset V_B))
        (r + k) γ =
        TopCat.singularRelativeCup ℚ (λ_ ratMod).inv (λ_ ratMod).hom
          (Subtype.val ⁻¹' A_B : Set (TopCat.of ↥V_B))
          (Subtype.val ⁻¹' W_B : Set (TopCat.of ↥V_B))
          ((hA_B.preimage continuous_subtype_val).preimage continuous_subtype_val)
          ((isOpen_empty.preimage continuous_subtype_val).preimage continuous_subtype_val)
          r k (r + k) rfl
          (TopPair.singularCohomologyMap
            (TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.subtypeVal V_B))
              (Set.mapsTo_preimage Subtype.val A_B)) r α)
          (TopPair.singularCohomologyMap (ofInclusionIsoOfSubset (Set.empty_subset V_B)).inv k
            β) := by
      apply (bijective_of_iso (isIso_singularCohomologyMap_of_iso e_in (r + k))).1
      have hL : TopPair.singularCohomologyMap e_in.hom (r + k)
          (TopPair.singularCohomologyMap (tripleCupExcisionMap A_B (Set.empty_subset V_B))
            (r + k) γ) =
          relProdCross B₁ (TopCat.of ↥V) (isOpen_unitBallComplClosedBall F δ) isOpen_empty
            r k (r + k) rfl (thomClassUnitBall F hδ0)
            (TopPair.singularCohomologyMap e_U_in.hom k β₀) :=
        ConcreteCategory.congr_hom (hφ_in_cancel k) β₀
      have hR := TopCat.singularRelativeCup_naturality (R := ratMod) (S := ratMod) (T := ratMod)
        (M := ratMod) (N := ratMod) (L := ratMod) (k := ℚ) (λ_ ratMod).inv (λ_ ratMod).hom
        (TopCat.isOpen_subtypeVal_preimage_preimage_fst_union (isOpen_unitBallComplClosedBall F δ))
        (TopCat.isOpen_subtypeVal_preimage_preimage_snd_union isOpen_empty)
        ((hA_B.preimage continuous_subtype_val).preimage continuous_subtype_val)
        ((isOpen_empty.preimage continuous_subtype_val).preimage continuous_subtype_val)
        e_V_top.hom hmapsA hmapsV r k (r + k) rfl
        (TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.subtypeVal V_B))
            (Set.mapsTo_preimage Subtype.val A_B)) r α)
        (TopPair.singularCohomologyMap (ofInclusionIsoOfSubset (Set.empty_subset V_B)).inv k β)
      have h1 : TopPair.ofSubsetMap e_V_top.hom hmapsA ≫
          TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.subtypeVal V_B))
            (Set.mapsTo_preimage Subtype.val A_B) ≫
          TopPair.ofSubsetMap (fst B₁ U) (Set.mapsTo_preimage _ _) =
          TopPair.ofSubsetMap (fst B₁ (TopCat.of ↥V)) (Set.mapsTo_preimage _ _) :=
        TopPair.hom_ext_of_fst _ (by
          ext x
          have ha := TopPair.ofSubsetMap_fst_apply e_V_top.hom hmapsA x
          have hb := TopPair.ofSubsetMap_fst_apply (TopCat.ofHom (ContinuousMap.subtypeVal V_B))
            (Set.mapsTo_preimage Subtype.val A_B) (e_V_top.hom x)
          have hc := TopPair.ofSubsetMap_fst_apply (fst B₁ U)
            (Set.mapsTo_preimage (fst B₁ U) (unitBallComplClosedBall F δ)) (e_V_top.hom x).1
          have hd := TopPair.ofSubsetMap_fst_apply (fst B₁ (TopCat.of ↥V))
            (Set.mapsTo_preimage (fst B₁ (TopCat.of ↥V)) (unitBallComplClosedBall F δ)) x
          exact (congrArg (TopPair.Hom.fst (TopPair.ofSubsetMap (fst B₁ U) _))
            ((congrArg (TopPair.Hom.fst (TopPair.ofSubsetMap _ _)) ha).trans hb)).trans
            (hc.trans hd.symm))
      have h2 : TopPair.ofSubsetMap e_V_top.hom hmapsV ≫
          (ofInclusionIsoOfSubset (Set.empty_subset V_B)).inv ≫
          TopTriple.innerPair.map p₂_tr =
          TopPair.ofSubsetMap (snd B₁ (TopCat.of ↥V))
            (Set.mapsTo_preimage _ _) ≫ e_U_in.hom := by
        refine TopPair.hom_ext_of_fst _ (TopCat.hom_ext (ContinuousMap.ext fun x ↦ Subtype.ext ?_))
        have ha := TopPair.ofSubsetMap_fst_apply e_V_top.hom hmapsV x
        have hb : TopPair.Hom.fst (ofInclusionIsoOfSubset (Set.empty_subset V_B)).inv
            (e_V_top.hom x) = e_V_top.hom x :=
          congrArg (fun f ↦ f (e_V_top.hom x))
            (ofInclusionIsoOfSubset_inv_fst (Set.empty_subset V_B))
        have hc := TopPair.ofSubsetMap_fst_apply (snd B₁ (TopCat.of ↥V))
          (Set.mapsTo_preimage (snd B₁ (TopCat.of ↥V)) (∅ : Set (TopCat.of ↥V))) x
        have hd : TopPair.Hom.fst (ofSubsetIsoEq (X := TopCat.of ↥V)
            (Set.preimage_empty (f := (Subtype.val : ↥V → U))).symm).hom
            (snd B₁ (TopCat.of ↥V) x) = snd B₁ (TopCat.of ↥V) x :=
          TopPair.ofSubsetMap_fst_apply _ _ _
        have he : TopPair.Hom.fst (ofInclusionIsoOfSubset (Set.empty_subset V)).inv
            (snd B₁ (TopCat.of ↥V) x) = snd B₁ (TopCat.of ↥V) x :=
          congrArg (fun f ↦ f (snd B₁ (TopCat.of ↥V) x))
            (ofInclusionIsoOfSubset_inv_fst (Set.empty_subset V))
        have hL := congrArg (fun y ↦ (TopPair.Hom.fst (TopTriple.innerPair.map p₂_tr) y).1)
          ((congrArg (TopPair.Hom.fst (ofInclusionIsoOfSubset (Set.empty_subset V_B)).inv)
            ha).trans hb)
        have hR := congrArg Subtype.val
          ((congrArg (TopPair.Hom.fst (ofInclusionIsoOfSubset (Set.empty_subset V)).inv)
            ((congrArg (TopPair.Hom.fst (ofSubsetIsoEq (X := TopCat.of ↥V)
              (Set.preimage_empty (f := (Subtype.val : ↥V → U))).symm).hom) hc).trans
              hd)).trans he)
        exact hL.trans hR.symm
      have hα_eq : TopPair.singularCohomologyMap (TopPair.ofSubsetMap e_V_top.hom hmapsA) r
          (TopPair.singularCohomologyMap
            (TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.subtypeVal V_B))
              (Set.mapsTo_preimage Subtype.val A_B)) r α) =
          TopPair.singularCohomologyMap
            (TopPair.ofSubsetMap (fst B₁ (TopCat.of ↥V)) (Set.mapsTo_preimage _ _)) r
            (thomClassUnitBall F hδ0) := by
        dsimp only [α]
        rw [← TopPair.singularCohomologyMap_comp_apply,
          ← TopPair.singularCohomologyMap_comp_apply, Category.assoc, h1]
      have hβ_eq : TopPair.singularCohomologyMap (TopPair.ofSubsetMap e_V_top.hom hmapsV) k
          (TopPair.singularCohomologyMap (ofInclusionIsoOfSubset (Set.empty_subset V_B)).inv k
            β) =
          TopPair.singularCohomologyMap
            (TopPair.ofSubsetMap (snd B₁ (TopCat.of ↥V)) (Set.mapsTo_preimage _ _)) k
            (TopPair.singularCohomologyMap e_U_in.hom k β₀) := by
        have hmor : TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
            (TopTriple.innerPair.map p₂_tr) k ≫
            TopPair.singularCohomologyMap (ofInclusionIsoOfSubset (Set.empty_subset V_B)).inv k ≫
            TopPair.singularCohomologyMap (TopPair.ofSubsetMap e_V_top.hom hmapsV) k =
            TopPair.singularCohomologyMap e_U_in.hom k ≫
            TopPair.singularCohomologyMap
              (TopPair.ofSubsetMap (snd B₁ (TopCat.of ↥V)) (Set.mapsTo_preimage _ _)) k :=
          ((singularCohomologyMap_comp₃ (TopPair.ofSubsetMap e_V_top.hom hmapsV)
            (ofInclusionIsoOfSubset (Set.empty_subset V_B)).inv
            (TopTriple.innerPair.map p₂_tr) k).symm.trans
            (congrArg (fun f ↦ TopPair.singularCohomologyMap f k) h2)).trans
            (TopPair.singularCohomologyMap_comp
              (TopPair.ofSubsetMap (snd B₁ (TopCat.of ↥V)) (Set.mapsTo_preimage _ _))
              e_U_in.hom k)
        exact ConcreteCategory.congr_hom hmor β₀
      rw [hα_eq, hβ_eq] at hR
      rw [relProdCross_apply] at hL
      exact hL.trans hR
    have hδ := tripleCohomologyδ_singularRelativeCup hA_B hV_B isOpen_empty
      (Set.empty_subset V_B) rfl α β γ hγ
    have houter : TopTriple.outerPair.map p₂_tr =
        TopPair.ofSubsetMap (snd B₁ U) (Set.mapsTo_preimage _ _) := by
      refine TopPair.hom_ext_of_fst _ (TopCat.hom_ext (ContinuousMap.ext fun x ↦ ?_))
      change snd B₁ U x = TopPair.Hom.fst (TopPair.ofSubsetMap (snd B₁ U) _) x
      rw [TopPair.ofSubsetMap_fst_apply]
    have hδ_p₂ : tripleCohomologyδ (TopTriple.ofSubset (Set.empty_subset V_B)) k (k + 1) rfl β =
        TopPair.singularCohomologyMap (TopPair.ofSubsetMap (snd B₁ U) (Set.mapsTo_preimage _ _))
          (k + 1) (tripleCohomologyδ T_U k (k + 1) rfl β₀) :=
      (ConcreteCategory.congr_hom (tripleCohomologyδ_naturality p₂_tr k (k + 1) rfl) β₀).symm.trans
        (congrArg (fun f ↦ TopPair.singularCohomologyMap f (k + 1)
          (tripleCohomologyδ T_U k (k + 1) rfl β₀)) houter)
    have hrel : relProdCross B₁ U (isOpen_unitBallComplClosedBall F δ) hV r (k + 1)
        (r + (k + 1)) rfl (thomClassUnitBall F hδ0)
        (tripleCohomologyδ T_U k (k + 1) rfl β₀) =
        TopCat.singularRelativeCup ℚ (λ_ ratMod).inv (λ_ ratMod).hom A_B V_B
          (hA_B.preimage continuous_subtype_val) (hV_B.preimage continuous_subtype_val)
          r (k + 1) (r + k + 1) rfl α
          (TopPair.singularCohomologyMap
            (TopPair.ofSubsetMap (snd B₁ U) (Set.mapsTo_preimage _ _)) (k + 1)
            (tripleCohomologyδ T_U k (k + 1) rfl β₀)) :=
      relProdCross_apply _ _ _ _ _ _ _ _ _ _
    have hδ_eq := hδ.trans (congrArg (sgn • ·)
      ((congrArg (TopCat.singularRelativeCup ℚ (λ_ ratMod).inv (λ_ ratMod).hom A_B V_B
        (hA_B.preimage continuous_subtype_val) (hV_B.preimage continuous_subtype_val)
        r (k + 1) (r + k + 1) rfl α) hδ_p₂).trans hrel.symm))
    exact hδ_eq.trans (map_smul (relProdCross B₁ U (isOpen_unitBallComplClosedBall F δ) hV
      r (k + 1) (r + (k + 1)) rfl (thomClassUnitBall F hδ0)) sgn _).symm
  -- Apply the Five Lemma to conclude `IsIso (φ_out m)`.
  change IsIso (φ_out m)
  rw [ConcreteCategory.isIso_iff_bijective]
  cases m with
  | zero =>
    have hf₀ : Function.Injective (TopPair.singularCohomologyMap
        (TopTriple.totalToOuter.app T_U) 0).hom :=
      (ModuleCat.mono_iff_injective _).1 (mono_tripleCohomologyMap_totalToOuter_zero T_U)
    have hg₀ : Function.Injective (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ)
        (M := ratMod) (TopTriple.totalToOuter.app T_BU) (r + 0)).hom := by
      rcases Nat.eq_zero_or_pos r with hr0 | hrpos
      · have hm0 : Mono (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
            (TopTriple.totalToOuter.app T_BU) (r + 0)) := by
          rw [hr0]; exact mono_tripleCohomologyMap_totalToOuter_zero T_BU
        exact (ModuleCat.mono_iff_injective _).1 hm0
      · have hV0 := isZero_singularCohomology_unitBall_prod_empty_lt (F := F) hδ0 hδ1
          (TopCat.of ↥V) (by omega : r - 1 < Module.finrank ℝ F)
        have hsetV : (fst B₁ (TopCat.of ↥V) ⁻¹' unitBallComplClosedBall F δ ∪
            snd B₁ (TopCat.of ↥V) ⁻¹' (∅ : Set (TopCat.of ↥V))) =
            fst B₁ (TopCat.of ↥V) ⁻¹' unitBallComplClosedBall F δ := by simp
        let eV0 : TopPair.ofSubset
            (fst B₁ (TopCat.of ↥V) ⁻¹' unitBallComplClosedBall F δ ∪
              snd B₁ (TopCat.of ↥V) ⁻¹' (∅ : Set (TopCat.of ↥V))) ≅
            TopPair.ofSubset (fst B₁ (TopCat.of ↥V) ⁻¹' unitBallComplClosedBall F δ) :=
          ofSubsetIsoEq hsetV
        have hinn0 : IsZero ((TopTriple.innerPair.obj T_BU).singularCohomology
            ratMod ℚ ratMod (r - 1)) :=
          ((hV0.of_iso ((TopPair.singularCohomologyFunctor ratMod ℚ ratMod (r - 1)).mapIso
            eV0.symm.op)).of_iso
            ((TopPair.singularCohomologyFunctor ratMod ℚ ratMod (r - 1)).mapIso
              e_in.op)).of_iso
            (@asIso _ _ _ _ _ (hexc_iso (r - 1)))
        have hm1 : Mono (TopPair.singularCohomologyMap (TopTriple.totalToOuter.app T_BU) (r + 0)) :=
          (tripleCohomology_exact_outer T_BU (r - 1) (r + 0) (by omega)).mono_g
            (hinn0.eq_of_src _ _)
        exact (ModuleCat.mono_iff_injective _).1 hm1
    exact LinearMap.bijective_of_bijective_of_injective_of_left_exact
      (TopPair.singularCohomologyMap (TopTriple.totalToOuter.app T_U) 0).hom
      (TopPair.singularCohomologyMap (TopTriple.innerToTotal.app T_U) 0).hom
      (TopPair.singularCohomologyMap (TopTriple.totalToOuter.app T_BU) (r + 0)).hom
      (TopPair.singularCohomologyMap (TopTriple.innerToTotal.app T_BU) (r + 0)).hom
      (φ_out 0).hom (φ_tot 0).hom (φ_in 0).hom
      (hcomm_out 0) (hcomm_in 0)
      (exact_of_shortComplex (tripleCohomology_exact_total T_U 0))
      (exact_of_shortComplex (tripleCohomology_exact_total T_BU (r + 0)))
      (bijective_of_iso (htot_iso 0)) (bijective_of_iso (hinn_iso 0)).1 hf₀ hg₀
  | succ k =>
    exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (TopPair.singularCohomologyMap (TopTriple.innerToTotal.app T_U) k).hom
      (sgn • (tripleCohomologyδ T_U k (k + 1) rfl).hom)
      (TopPair.singularCohomologyMap (TopTriple.totalToOuter.app T_U) (k + 1)).hom
      (TopPair.singularCohomologyMap (TopTriple.innerToTotal.app T_U) (k + 1)).hom
      (TopPair.singularCohomologyMap (TopTriple.innerToTotal.app T_BU) (r + k)).hom
      (tripleCohomologyδ T_BU (r + k) (r + (k + 1)) (by omega)).hom
      (TopPair.singularCohomologyMap (TopTriple.totalToOuter.app T_BU) (r + (k + 1))).hom
      (TopPair.singularCohomologyMap (TopTriple.innerToTotal.app T_BU) (r + (k + 1))).hom
      (φ_tot k).hom (φ_in k).hom (φ_out (k + 1)).hom (φ_tot (k + 1)).hom (φ_in (k + 1)).hom
      (hcomm_in k) (hcomm_δ k) (hcomm_out (k + 1)) (hcomm_in (k + 1))
      (exact_smul_right hsgn
        (exact_of_shortComplex (tripleCohomology_exact_inner T_U k (k + 1) rfl)))
      (exact_smul_left hsgn
        (exact_of_shortComplex (tripleCohomology_exact_outer T_U k (k + 1) rfl)))
      (exact_of_shortComplex (tripleCohomology_exact_total T_U (k + 1)))
      (exact_of_shortComplex
        (tripleCohomology_exact_inner T_BU (r + k) (r + (k + 1)) (by omega)))
      (exact_of_shortComplex
        (tripleCohomology_exact_outer T_BU (r + k) (r + (k + 1)) (by omega)))
      (exact_of_shortComplex (tripleCohomology_exact_total T_BU (r + (k + 1))))
      (bijective_of_iso (htot_iso k)).2 (bijective_of_iso (hinn_iso k))
      (bijective_of_iso (htot_iso (k + 1))) (bijective_of_iso (hinn_iso (k + 1))).1

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- Under the product-tube hypotheses, every `δ ∈ (0, 1)` is a valid tube radius for every open
neighborhood pair `P` of `(A₀, B₀)`. -/
private lemma isTubeRadius_of_product {Y M : TopCat.{0}}
    {Φ : TopCat.of (UnitBall F × Y) ⟶ M}
    {A B : Set M} {A₀ B₀ : Set Y}
    (hA_pre : Φ ⁻¹' A = Set.univ ×ˢ A₀) (hB_pre : Φ ⁻¹' B = Set.univ ×ˢ B₀)
    (P : OpenNhdPair Y A₀ B₀) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    IsTubeRadius Φ A B P δ := by
  refine ⟨hδ0, hδ1, ?_, ?_⟩
  · rintro ⟨w, y⟩ ⟨_, hyU⟩ hmem
    exact hyU (P.subset_U ((hA_pre ▸ hmem : (w, y) ∈ Set.univ ×ˢ A₀).2))
  · rintro ⟨w, y⟩ ⟨_, hyV⟩ hmem
    exact hyV (P.subset_V ((hB_pre ▸ hmem : (w, y) ∈ Set.univ ×ˢ B₀).2))

/-- Cofinality of product tube neighborhoods `tubeTargetPair Φ P hδ` inside
`OpenNhdPair M A B`. -/
private lemma exists_tubeTargetPair_ge {Y M : TopCat.{0}}
    [CompactSpace Y] [T2Space Y] [CompactSpace M] [T2Space M]
    {Φ : TopCat.of (UnitBall F × Y) ⟶ M} (hΦ : IsOpenEmbedding Φ)
    {A B : Set M} {A₀ B₀ : Set Y}
    (hA_pre : Φ ⁻¹' A = Set.univ ×ˢ A₀) (hB_pre : Φ ⁻¹' B = Set.univ ×ˢ B₀)
    (hA_out : (Set.range Φ)ᶜ ⊆ A) (hB_out : (Set.range Φ)ᶜ ⊆ B)
    (Q : OpenNhdPair M A B) :
    ∃ (P : OpenNhdPair Y A₀ B₀) (δ : ℝ) (hδ : IsTubeRadius Φ A B P δ),
      Q ≤ tubeTargetPair Φ P hδ := by
  have hQU_range : Q.Uᶜ ⊆ Set.range Φ := fun m hm ↦ by
    by_contra hnot; exact hm (Q.subset_U (hA_out hnot))
  have hQV_range : Q.Vᶜ ⊆ Set.range Φ := fun m hm ↦ by
    by_contra hnot; exact hm (Q.subset_V (hB_out hnot))
  have hK_U : IsCompact (Φ ⁻¹' Q.Uᶜ) :=
    hΦ.isInducing.isCompact_preimage' Q.isOpen_U.isClosed_compl.isCompact hQU_range
  have hK_V : IsCompact (Φ ⁻¹' Q.Vᶜ) :=
    hΦ.isInducing.isCompact_preimage' Q.isOpen_V.isClosed_compl.isCompact hQV_range
  let K_F : Set (UnitBall F) := Prod.fst '' (Φ ⁻¹' Q.Vᶜ)
  have hK_F : IsCompact K_F := hK_V.image continuous_fst
  obtain ⟨δ, hδ0, hδ1, hKF_sub⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ K_F ⊆ unitBallClosedBall F δ := by
    by_cases hne : K_F.Nonempty
    · obtain ⟨w₀, _, hmax⟩ := hK_F.exists_isMaxOn hne
        (continuous_norm.comp continuous_subtype_val).continuousOn
      have hw0 : ‖(w₀ : F)‖ < 1 := mem_ball_zero_iff.1 w₀.2
      let δ := max (1 / 2) ((‖(w₀ : F)‖ + 1) / 2)
      refine ⟨δ, by positivity, max_lt (by norm_num) (by linarith), fun w hw ↦ ?_⟩
      rw [Set.mem_preimage, mem_closedBall_zero_iff]
      have hle : ‖(w : F)‖ ≤ ‖(w₀ : F)‖ := hmax hw
      exact le_trans hle (le_trans (by linarith) (le_max_right _ _))
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1 / 2, by norm_num, by norm_num, by simp [hne]⟩
  let C_U : Set Y := Prod.snd '' (Φ ⁻¹' Q.Uᶜ)
  let C_V : Set Y := Prod.snd '' (Φ ⁻¹' Q.Vᶜ)
  let P : OpenNhdPair Y A₀ B₀ :=
    { U := C_Uᶜ
      V := C_Vᶜ
      isOpen_U := (hK_U.image continuous_snd).isClosed.isOpen_compl
      isOpen_V := (hK_V.image continuous_snd).isClosed.isOpen_compl
      subset_U := fun y hy ⟨⟨w, y'⟩, hmem, hy'⟩ ↦
        hmem (Q.subset_U (show (w, y') ∈ Φ ⁻¹' A by rw [hA_pre]; exact ⟨trivial, hy'.symm ▸ hy⟩))
      subset_V := fun y hy ⟨⟨w, y'⟩, hmem, hy'⟩ ↦
        hmem (Q.subset_V (show (w, y') ∈ Φ ⁻¹' B by rw [hB_pre]; exact ⟨trivial, hy'.symm ▸ hy⟩))
      V_subset_U := Set.compl_subset_compl.2
        (Set.image_mono (Set.preimage_mono (Set.compl_subset_compl.2 Q.V_subset_U))) }
  have hδ : IsTubeRadius Φ A B P δ := isTubeRadius_of_product hA_pre hB_pre P hδ0 hδ1
  refine ⟨P, δ, hδ, ?_, ?_⟩
  · intro m hm
    rw [tubeTargetPair_U] at hm
    by_contra hmU
    obtain ⟨⟨w, y⟩, rfl⟩ := hQU_range hmU
    have hmV : Φ (w, y) ∈ Q.Vᶜ := Set.compl_subset_compl.2 Q.V_subset_U hmU
    exact hm ⟨(w, y), ⟨hKF_sub ⟨(w, y), hmV, rfl⟩,
      Set.notMem_compl_iff.2 ⟨(w, y), hmU, rfl⟩⟩, rfl⟩
  · intro m hm
    rw [tubeTargetPair_V] at hm
    by_contra hmV
    obtain ⟨⟨w, y⟩, rfl⟩ := hQV_range hmV
    exact hm ⟨(w, y), ⟨hKF_sub ⟨(w, y), hmV, rfl⟩,
      Set.notMem_compl_iff.2 ⟨(w, y), hmV, rfl⟩⟩, rfl⟩

/-- **Product-tube vanishing in neighborhood cohomology**: under the compact product-tube
hypotheses, `ℋ^n(M; A, B) = 0` for every `n < dim_ℝ F`. -/
theorem isZero_nbhdCohomology_of_product
    {Y M : TopCat.{0}} [CompactSpace Y] [T2Space Y] [CompactSpace M] [T2Space M]
    {Φ : TopCat.of (UnitBall F × Y) ⟶ M} (hΦ : IsOpenEmbedding Φ)
    {A B : Set M} {A₀ B₀ : Set Y}
    (hA_pre : Φ ⁻¹' A = Set.univ ×ˢ A₀) (hB_pre : Φ ⁻¹' B = Set.univ ×ˢ B₀)
    (hA_out : (Set.range Φ)ᶜ ⊆ A) (hB_out : (Set.range Φ)ᶜ ⊆ B)
    {n : ℕ} (hn : n < Module.finrank ℝ F) :
    IsZero (nbhdCohomology M A B n) := by
  rw [IsZero.iff_id_eq_zero]
  refine nbhdCohomology_hom_ext fun Q ↦ ?_
  rw [Category.comp_id, comp_zero]
  obtain ⟨P, δ, hδ, hQle⟩ := exists_tubeTargetPair_ge hΦ hA_pre hB_pre hA_out hB_out Q
  have := isIso_singularCohomologyMap_tubeExcisionMap hΦ P hδ n
  have hzero_prod := isZero_singularCohomology_unitBall_prod_lt hδ.pos hδ.lt_one
    (TopCat.of ↥P.U) (P.isOpen_V.preimage continuous_subtype_val) hn
  have hzero_target : IsZero ((TopPair.ofInclusion (tubeTargetPair Φ P hδ).V_subset_U
      ).singularCohomology ratMod ℚ ratMod n) :=
    hzero_prod.of_iso (asIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
      (tubeExcisionMap hΦ P hδ) n))
  rw [← singularCohomologyMap_comp_nbhdCohomologyι n hQle,
    hzero_target.eq_of_tgt (TopPair.singularCohomologyMap (OpenNhdPair.inclMap hQle) n) 0,
    zero_comp]

/-- **Product-tube Thom isomorphism**: under the compact product-tube hypotheses,
`thomGysin : ℋ^m(Y; A₀, B₀) ⟶ ℋ^{r + m}(M; A, B)` is an isomorphism in every degree `m`. -/
theorem isIso_thomGysin_of_product
    {Y M : TopCat.{0}} [CompactSpace Y] [T2Space Y] [CompactSpace M] [T2Space M]
    {Φ : TopCat.of (UnitBall F × Y) ⟶ M} (hΦ : IsOpenEmbedding Φ)
    {A B : Set M} (hA : IsClosed A) (hB : IsClosed B)
    {A₀ B₀ : Set Y}
    (hA_pre : Φ ⁻¹' A = Set.univ ×ˢ A₀) (hB_pre : Φ ⁻¹' B = Set.univ ×ˢ B₀)
    (hA_out : (Set.range Φ)ᶜ ⊆ A) (hB_out : (Set.range Φ)ᶜ ⊆ B)
    (hA₀ : zeroSection Φ ⁻¹' A ⊆ A₀) (hB₀ : zeroSection Φ ⁻¹' B ⊆ B₀) (m : ℕ) :
    IsIso (thomGysin hΦ hA hB hA₀ hB₀ m) := by
  let r := Module.finrank ℝ F
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · -- Injective
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨P, _, β, rfl⟩ := exists_nbhdCohomologyι_eq x (⊥ : OpenNhdPair Y A₀ B₀)
    have hδ : IsTubeRadius Φ A B P (1 / 2) :=
      isTubeRadius_of_product hA_pre hB_pre P (by norm_num) (by norm_num)
    have hx' : thomGysinComp hΦ P hδ m β = 0 :=
      (ConcreteCategory.congr_hom (nbhdCohomologyι_thomGysin hΦ hA hB hA₀ hB₀ P hδ m) β).symm.trans
        hx
    rw [thomGysinComp_apply] at hx'
    obtain ⟨Q, hQle, hQzero⟩ := (nbhdCohomologyι_eq_zero_iff _).1 hx'
    obtain ⟨P', δ', hδ', hQ'le⟩ := exists_tubeTargetPair_ge hΦ hA_pre hB_pre hA_out hB_out Q
    let P'' : OpenNhdPair Y A₀ B₀ :=
      ⟨P.U ∩ P'.U, P.V ∩ P'.V, P.isOpen_U.inter P'.isOpen_U, P.isOpen_V.inter P'.isOpen_V,
        Set.subset_inter P.subset_U P'.subset_U, Set.subset_inter P.subset_V P'.subset_V,
        Set.inter_subset_inter P.V_subset_U P'.V_subset_U⟩
    let δ'' := max (1 / 2) δ'
    have hδ''_pos : 0 < δ'' := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hδ''_lt1 : δ'' < 1 := max_lt (by norm_num) hδ'.lt_one
    have hδ'' : IsTubeRadius Φ A B P'' δ'' :=
      isTubeRadius_of_product hA_pre hB_pre P'' hδ''_pos hδ''_lt1
    have hPP'' : P ≤ P'' := ⟨Set.inter_subset_left, Set.inter_subset_left⟩
    have hP'P'' : P' ≤ P'' := ⟨Set.inter_subset_right, Set.inter_subset_right⟩
    have hmono : ∀ {P₁ : OpenNhdPair Y A₀ B₀} {δ₁ : ℝ} (hδ₁ : IsTubeRadius Φ A B P₁ δ₁),
        P₁ ≤ P'' → δ₁ ≤ δ'' → tubeTargetPair Φ P₁ hδ₁ ≤ tubeTargetPair Φ P'' hδ'' := by
      intro P₁ δ₁ hδ₁ hP₁ hle
      rw [OpenNhdPair.le_iff, tubeTargetPair_U, tubeTargetPair_U, tubeTargetPair_V,
        tubeTargetPair_V]
      have hB := Set.preimage_mono (f := (Subtype.val : UnitBall F → F))
        (Metric.closedBall_subset_closedBall (x := (0 : F)) hle)
      exact ⟨Set.compl_subset_compl.2 (Set.image_mono (Set.prod_mono hB
          (Set.compl_subset_compl.2 hP₁.1))),
        Set.compl_subset_compl.2 (Set.image_mono (Set.prod_mono hB
          (Set.compl_subset_compl.2 hP₁.2)))⟩
    have hQQ'' := hmono hδ hPP'' (le_max_left _ _)
    have hQ'Q'' := hmono hδ' hP'P'' (le_max_right _ _)
    -- Compare the image of `β` in `H^{r+m}(Q''.U, Q''.V)` via `(P, 1/2) → (P'', δ'')`.
    have := isIso_singularCohomologyMap_tubeExcisionMap hΦ P hδ (r + m)
    have := isIso_singularCohomologyMap_tubeExcisionMap hΦ P'' hδ'' (r + m)
    have hzero_Q'' : TopPair.singularCohomologyMap (OpenNhdPair.inclMap hQQ'') (r + m)
        (inv (TopPair.singularCohomologyMap (tubeExcisionMap hΦ P hδ) (r + m))
          (relProdCross (TopCat.of (UnitBall F)) (TopCat.of ↥P.U)
            (isOpen_unitBallComplClosedBall F (1 / 2))
            (P.isOpen_V.preimage continuous_subtype_val) r m (r + m) rfl
            (thomClassUnitBall F hδ.pos)
            (TopPair.singularCohomologyMap
              (ofInclusionIsoOfSubset P.V_subset_U).inv m β))) = 0 := by
      have hcomp : OpenNhdPair.inclMap hQQ'' =
          OpenNhdPair.inclMap (hQ'le.trans hQ'Q'') ≫ OpenNhdPair.inclMap hQle :=
        (OpenNhdPair.inclMap_comp hQle (hQ'le.trans hQ'Q'')).symm
      rw [hcomp, TopPair.singularCohomologyMap_comp_apply, hQzero, map_zero]
    -- Show this equals `exc_{P'', δ''}⁻¹ (relProdCross τ_{δ''} (inclMap hPP''^* β))`.
    let fU : TopCat.of ↥P''.U ⟶ TopCat.of ↥P.U :=
      TopCat.ofHom ⟨fun y ↦ ⟨y.1, hPP''.1 y.2⟩, continuous_subtype_val.subtype_mk _⟩
    have hfV : Set.MapsTo fU (Subtype.val ⁻¹' P''.V : Set (TopCat.of ↥P''.U))
        (Subtype.val ⁻¹' P.V : Set (TopCat.of ↥P.U)) := fun _ hx ↦ hPP''.2 hx
    have hincB : Set.MapsTo (𝟙 (TopCat.of (UnitBall F)))
        (unitBallComplClosedBall F δ'') (unitBallComplClosedBall F (1 / 2)) :=
      mapsTo_id_of_subset (Set.preimage_mono
        (Set.compl_subset_compl.2 (Metric.closedBall_subset_closedBall (le_max_left _ _))))
    let φ := TopPair.ofSubsetMap (𝟙 (TopCat.of (UnitBall F)) ⊗ₘ fU)
      ((TopCat.mapsTo_tensorHom_preimage_fst (𝟙 _) fU hincB).union_union
        (TopCat.mapsTo_tensorHom_preimage_snd (𝟙 _) fU hfV))
    have hsq : φ ≫ tubeExcisionMap hΦ P hδ =
        tubeExcisionMap hΦ P'' hδ'' ≫ OpenNhdPair.inclMap hQQ'' := by
      refine TopPair.hom_ext_of_fst _ (by
        ext x
        apply Subtype.ext
        have h1 : TopPair.Hom.fst φ x = (𝟙 (TopCat.of (UnitBall F)) ⊗ₘ fU) x :=
          TopPair.ofSubsetMap_fst_apply _ _ x
        have h2 := OpenNhdPair.inclMap_fst_apply hQQ''
          (TopPair.Hom.fst (tubeExcisionMap hΦ P'' hδ'') x)
        exact ((congrArg (fun p ↦ (TopPair.Hom.fst (tubeExcisionMap hΦ P hδ) p).1) h1).trans
          (tubeExcisionMap_fst_val hΦ P hδ _)).trans
          (h2.trans (tubeExcisionMap_fst_val hΦ P'' hδ'' x)).symm)
    have hpair_inv : TopPair.ofSubsetMap fU hfV ≫ (ofInclusionIsoOfSubset P.V_subset_U).inv =
        (ofInclusionIsoOfSubset P''.V_subset_U).inv ≫ OpenNhdPair.inclMap hPP'' := by
      refine TopPair.hom_ext_of_fst _ (by
        ext x
        apply Subtype.ext
        have ha : TopPair.Hom.fst (TopPair.ofSubsetMap fU hfV) x = fU x :=
          TopPair.ofSubsetMap_fst_apply _ _ x
        have hb : TopPair.Hom.fst (ofInclusionIsoOfSubset P.V_subset_U).inv (fU x) = fU x := by
          rw [ofInclusionIsoOfSubset_inv_fst]; rfl
        have hc : TopPair.Hom.fst (ofInclusionIsoOfSubset P''.V_subset_U).inv x = x := by
          rw [ofInclusionIsoOfSubset_inv_fst]; rfl
        have hd := OpenNhdPair.inclMap_fst_apply hPP'' x
        have hL1 : (TopPair.Hom.fst (TopPair.ofSubsetMap fU hfV ≫
            (ofInclusionIsoOfSubset P.V_subset_U).inv) x).1 =
            (TopPair.Hom.fst (ofInclusionIsoOfSubset P.V_subset_U).inv
              (TopPair.Hom.fst (TopPair.ofSubsetMap fU hfV) x)).1 := rfl
        have hR1 : (TopPair.Hom.fst ((ofInclusionIsoOfSubset P''.V_subset_U).inv ≫
            OpenNhdPair.inclMap hPP'') x).1 =
            (TopPair.Hom.fst (OpenNhdPair.inclMap hPP'')
              (TopPair.Hom.fst (ofInclusionIsoOfSubset P''.V_subset_U).inv x)).1 := rfl
        rw [hL1, hR1, ha, hb, hc, hd]; rfl)
    have hrel_zero : relProdCross (TopCat.of (UnitBall F)) (TopCat.of ↥P''.U)
        (isOpen_unitBallComplClosedBall F δ'') (P''.isOpen_V.preimage continuous_subtype_val)
        r m (r + m) rfl (thomClassUnitBall F hδ''.pos)
        (TopPair.singularCohomologyMap (ofInclusionIsoOfSubset P''.V_subset_U).inv m
          (TopPair.singularCohomologyMap (OpenNhdPair.inclMap hPP'') m β)) = 0 := by
      have h1 := congrArg (TopPair.singularCohomologyMap (tubeExcisionMap hΦ P'' hδ'') (r + m))
        hzero_Q''
      rw [map_zero, ← TopPair.singularCohomologyMap_comp_apply, ← hsq,
        TopPair.singularCohomologyMap_comp_apply, ← ConcreteCategory.comp_apply (inv _),
        IsIso.inv_hom_id, ModuleCat.id_apply] at h1
      have hnat := relProdCross_naturality
        (isOpen_unitBallComplClosedBall F δ'') (P''.isOpen_V.preimage continuous_subtype_val)
        (isOpen_unitBallComplClosedBall F (1 / 2)) (P.isOpen_V.preimage continuous_subtype_val)
        (𝟙 (TopCat.of (UnitBall F))) fU hincB hfV r m (r + m) rfl
        (thomClassUnitBall F hδ.pos)
        (TopPair.singularCohomologyMap (ofInclusionIsoOfSubset P.V_subset_U).inv m β)
      rw [thomClassUnitBall_pullback_le F hδ.pos hδ''.pos (le_max_left _ _),
        ← TopPair.singularCohomologyMap_comp_apply, hpair_inv,
        TopPair.singularCohomologyMap_comp_apply] at hnat
      exact hnat.trans h1
    have := isIso_relProdCross_unitBall (F := F) hδ''.pos hδ''.lt_one (TopCat.of ↥P''.U)
      (P''.isOpen_V.preimage continuous_subtype_val) m
    have hβ_sub0 : TopPair.singularCohomologyMap (ofInclusionIsoOfSubset P''.V_subset_U).inv m
        (TopPair.singularCohomologyMap (OpenNhdPair.inclMap hPP'') m β) = 0 :=
      (ConcreteCategory.bijective_of_isIso (ModuleCat.ofHom
        (relProdCross (TopCat.of (UnitBall F)) (TopCat.of ↥P''.U)
          (isOpen_unitBallComplClosedBall F δ'') (P''.isOpen_V.preimage continuous_subtype_val)
          r m (r + m) rfl (thomClassUnitBall F hδ''.pos)))).1
        (hrel_zero.trans (map_zero _).symm)
    have hβ''0 : TopPair.singularCohomologyMap (OpenNhdPair.inclMap hPP'') m β = 0 := by
      have h := congrArg (TopPair.singularCohomologyMap (ofInclusionIsoOfSubset P''.V_subset_U).hom
        m) hβ_sub0
      rw [← TopPair.singularCohomologyMap_comp_apply, (ofInclusionIsoOfSubset _).hom_inv_id,
        TopPair.singularCohomologyMap_id, ModuleCat.id_apply, map_zero] at h
      exact h
    exact (nbhdCohomologyι_eq_zero_iff β).2 ⟨P'', hPP'', hβ''0⟩
  · -- Surjective
    intro y
    obtain ⟨Q, _, α, rfl⟩ := exists_nbhdCohomologyι_eq y (⊥ : OpenNhdPair M A B)
    obtain ⟨P, δ, hδ, hQle⟩ := exists_tubeTargetPair_ge hΦ hA_pre hB_pre hA_out hB_out Q
    have := isIso_singularCohomologyMap_tubeExcisionMap hΦ P hδ (r + m)
    have := isIso_relProdCross_unitBall (F := F) hδ.pos hδ.lt_one (TopCat.of ↥P.U)
      (P.isOpen_V.preimage continuous_subtype_val) m
    let α' := TopPair.singularCohomologyMap (tubeExcisionMap hΦ P hδ) (r + m)
      (TopPair.singularCohomologyMap (OpenNhdPair.inclMap hQle) (r + m) α)
    obtain ⟨β', hβ'⟩ := (ConcreteCategory.bijective_of_isIso (ModuleCat.ofHom
      (relProdCross (TopCat.of (UnitBall F)) (TopCat.of ↥P.U)
        (isOpen_unitBallComplClosedBall F δ) (P.isOpen_V.preimage continuous_subtype_val)
        r m (r + m) rfl (thomClassUnitBall F hδ.pos)))).2 α'
    let β := TopPair.singularCohomologyMap (ofInclusionIsoOfSubset P.V_subset_U).hom m β'
    refine ⟨nbhdCohomologyι m P β, ?_⟩
    have h1 := ConcreteCategory.congr_hom
      (nbhdCohomologyι_thomGysin hΦ hA hB hA₀ hB₀ P hδ m) β
    rw [thomGysinComp_apply] at h1
    rw [← ConcreteCategory.comp_apply, h1]
    have hβ_inv : TopPair.singularCohomologyMap (ofInclusionIsoOfSubset P.V_subset_U).inv m β =
        β' := by
      dsimp only [β]
      rw [← TopPair.singularCohomologyMap_comp_apply, (ofInclusionIsoOfSubset _).inv_hom_id,
        TopPair.singularCohomologyMap_id, ModuleCat.id_apply]
    dsimp only [ModuleCat.hom_ofHom, r] at hβ'
    rw [hβ_inv, hβ']
    dsimp only [α']
    rw [← ConcreteCategory.comp_apply
        (TopPair.singularCohomologyMap (tubeExcisionMap hΦ P hδ) _),
      IsIso.hom_inv_id, ModuleCat.id_apply, ← ConcreteCategory.comp_apply,
      singularCohomologyMap_comp_nbhdCohomologyι (r + m) hQle]

end ProductThomIso
end AlgebraicGeometry
end
