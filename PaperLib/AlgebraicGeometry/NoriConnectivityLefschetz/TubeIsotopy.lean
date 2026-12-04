/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.SphereTubular

/-!
# Isotopy Invariance, Full Sphere Tube, and Antitone Limit for `thomGysin`

This module provides four topological and homological ingredients for the Vassiliev resolution:

1. **Ambient isotopy invariance (`thomGysin_eq_of_isotopy`)**: if `Ψ : [0, 1] → (M ≃ₜ M)` is a
   jointly continuous ambient isotopy with `Ψ 0 = id` fixing `zeroSection Φ` pointwise, then
   `Φ` and `Ψ 1 ∘ Φ` induce the same `thomGysin` morphism.
2. **Full sphere tubular embedding (`sphereTubeBig`, `sphereTubeBigProd`)**: radial expansion of
   `sphereTubeEmbed` onto `SphereComp (F × H) \ S(F)`, whose complement lies inside the fiber
   sphere `{q | (q.1.1).2 = 0}` and whose `thomGysin` equals that of `sphereTubeEmbedProd`
   (`thomGysin_sphereTubeEmbedProd_eq_big`).
3. **Antitone intersection continuity (`isIso_thomGysin_of_iInter_antitone`)**: if `thomGysin` is
   an isomorphism on `(A, B_n)` for an antitone sequence of closed sets `B_n ↘ B`, then it is an
   isomorphism on `(A, B)`.
4. **Bounded-range Five Lemma (`epi_and_isIso_thomGysin_total_of_outer_inner_range`)**: propagates
   `IsIso` on `[m₀, M_max]` and `Epi` at `m₀ - 1` (`1 ≤ m₀ ≤ M_max`) across a closed triple.

## Main declarations

* `AlgebraicGeometry.thomGysin_eq_of_isotopy`: ambient isotopy invariance of `thomGysin`.
* `AlgebraicGeometry.unitBallToSpace`, `AlgebraicGeometry.spaceToUnitBall`,
  `AlgebraicGeometry.unitBallHomeoSpace`: radial homeomorphism `UnitBall F ≃ₜ F`.
* `AlgebraicGeometry.sphereTubeBig`, `AlgebraicGeometry.sphereTubeBigProd`,
  `AlgebraicGeometry.thomGysin_sphereTubeEmbedProd_eq_big`: full sphere tubular embedding and
  equality of its `thomGysin` morphism with `sphereTubeEmbedProd`.
* `AlgebraicGeometry.isIso_thomGysin_of_iInter_antitone`: antitone intersection continuity for
  `thomGysin` isomorphisms.
* `AlgebraicGeometry.epi_and_isIso_thomGysin_total_of_outer_inner_range`: bounded-range Five Lemma
  for `thomGysin` on closed triples.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicTopology
open TopologicalSpace Topology

namespace AlgebraicGeometry

/-! ### 1. Ambient Isotopy Invariance of `thomGysin` -/

section AmbientIsotopy

variable {F : Type 0} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Ambient isotopy invariance of `thomGysin`**: if `Ψ : unitInterval → (M ≃ₜ M)` is a jointly
continuous isotopy (with jointly continuous inverse) satisfying `Ψ 0 = id` and fixing
`zeroSection Φ` pointwise, then `Φ` and `Φ ≫ Ψ 1` induce the same `thomGysin` morphism. -/
theorem thomGysin_eq_of_isotopy
    {Y M : TopCat.{0}} [CompactSpace Y] [T2Space M]
    {Φ : TopCat.of (UnitBall F × Y) ⟶ M} (hΦ : IsOpenEmbedding Φ)
    (Ψ : unitInterval → (M ≃ₜ M))
    (hΨ_cont : Continuous fun p : unitInterval × M ↦ Ψ p.1 p.2)
    (hΨ_symm_cont : Continuous fun p : unitInterval × M ↦ (Ψ p.1).symm p.2)
    (hΨ0 : ∀ m : M, Ψ 0 m = m)
    (hΨ_zero : ∀ (t : unitInterval) (y : Y), Ψ t (zeroSection Φ y) = zeroSection Φ y)
    {A B : Set M} (hA : IsClosed A) (hB : IsClosed B)
    {A₀ B₀ : Set Y}
    (hA₀ : zeroSection Φ ⁻¹' A ⊆ A₀) (hB₀ : zeroSection Φ ⁻¹' B ⊆ B₀)
    (hA₀' : zeroSection (Φ ≫ TopCat.ofHom ⟨Ψ 1, (Ψ 1).continuous⟩) ⁻¹' A ⊆ A₀)
    (hB₀' : zeroSection (Φ ≫ TopCat.ofHom ⟨Ψ 1, (Ψ 1).continuous⟩) ⁻¹' B ⊆ B₀) (m : ℕ) :
    thomGysin ((Ψ 1).isOpenEmbedding.comp hΦ) hA hB hA₀' hB₀' m =
      thomGysin hΦ hA hB hA₀ hB₀ m := by
  let Φ₁ : TopCat.of (UnitBall F × Y) ⟶ M := Φ ≫ TopCat.ofHom ⟨Ψ 1, (Ψ 1).continuous⟩
  have hΦ₁ : IsOpenEmbedding Φ₁ := (Ψ 1).isOpenEmbedding.comp hΦ
  let r := Module.finrank ℝ F
  refine nbhdCohomology_hom_ext fun P ↦ ?_
  let H : UnitBall F × (unitInterval × Y) → M := fun p ↦ Ψ p.2.1 (Φ (p.1, p.2.2))
  have hH_cont : Continuous H :=
    hΨ_cont.comp ((continuous_fst.comp continuous_snd).prodMk
      (Φ.hom.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
  have hHU_sub : ({unitBallZero F} : Set (UnitBall F)) ×ˢ (Set.univ ×ˢ P.Uᶜ) ⊆ H ⁻¹' Aᶜ := by
    rintro ⟨w, t, y⟩ ⟨hw, -, hy⟩ hA_mem
    rw [Set.mem_singleton_iff] at hw; subst hw
    have h1 : H (unitBallZero F, t, y) = zeroSection Φ y := by
      simpa [H, zeroSection_apply] using hΨ_zero t y
    rw [h1] at hA_mem
    exact hy (P.subset_U (hA₀ hA_mem))
  have hHV_sub : ({unitBallZero F} : Set (UnitBall F)) ×ˢ (Set.univ ×ˢ P.Vᶜ) ⊆ H ⁻¹' Bᶜ := by
    rintro ⟨w, t, y⟩ ⟨hw, -, hy⟩ hB_mem
    rw [Set.mem_singleton_iff] at hw; subst hw
    have h1 : H (unitBallZero F, t, y) = zeroSection Φ y := by
      simpa [H, zeroSection_apply] using hΨ_zero t y
    rw [h1] at hB_mem
    exact hy (P.subset_V (hB₀ hB_mem))
  obtain ⟨W₁, V₁, hW₁_open, -, h0W₁, hV₁_sub, hW₁_sub⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_univ.prod P.isOpen_U.isClosed_compl.isCompact)
    (hA.isOpen_compl.preimage hH_cont) hHU_sub
  obtain ⟨W₂, V₂, hW₂_open, -, h0W₂, hV₂_sub, hW₂_sub⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_univ.prod P.isOpen_V.isClosed_compl.isCompact)
    (hB.isOpen_compl.preimage hH_cont) hHV_sub
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.1 (hW₁_open.inter hW₂_open) (unitBallZero F)
    ⟨h0W₁ rfl, h0W₂ rfl⟩
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (by norm_num)
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hKδ_sub : unitBallClosedBall F δ ⊆ W₁ ∩ W₂ := fun w hw ↦ by
    apply hε_sub
    rw [Metric.mem_ball, Subtype.dist_eq, unitBallZero_val, dist_zero_right]
    have hle : ‖(w : F)‖ ≤ δ := mem_closedBall_zero_iff.1 hw
    exact lt_of_le_of_lt (hle.trans (min_le_left _ _)) (half_lt_self hε_pos)
  have hδ₀ : IsTubeRadius Φ A B P δ := by
    refine ⟨hδ_pos, hδ_lt1, fun ⟨w, y⟩ ⟨hw, hy⟩ ↦ ?_, fun ⟨w, y⟩ ⟨hw, hy⟩ ↦ ?_⟩
    · have h1 := hW₁_sub (a := (w, ((0 : unitInterval), y))) ⟨(hKδ_sub hw).1, hV₁_sub ⟨trivial, hy⟩⟩
      simpa [H, hΨ0] using h1
    · have h1 := hW₂_sub (a := (w, ((0 : unitInterval), y))) ⟨(hKδ_sub hw).2, hV₂_sub ⟨trivial, hy⟩⟩
      simpa [H, hΨ0] using h1
  have hδ₁ : IsTubeRadius Φ₁ A B P δ := by
    refine ⟨hδ_pos, hδ_lt1, fun ⟨w, y⟩ ⟨hw, hy⟩ ↦ ?_, fun ⟨w, y⟩ ⟨hw, hy⟩ ↦ ?_⟩
    · exact hW₁_sub (a := (w, ((1 : unitInterval), y))) ⟨(hKδ_sub hw).1, hV₁_sub ⟨trivial, hy⟩⟩
    · exact hW₂_sub (a := (w, ((1 : unitInterval), y))) ⟨(hKδ_sub hw).2, hV₂_sub ⟨trivial, hy⟩⟩
  let K_U : Set M := H '' (unitBallClosedBall F δ ×ˢ (Set.univ ×ˢ P.Uᶜ))
  let K_V : Set M := H '' (unitBallClosedBall F δ ×ˢ (Set.univ ×ˢ P.Vᶜ))
  have hKU_cl : IsClosed K_U :=
    (((isCompact_unitBallClosedBall F hδ_lt1).prod
      (isCompact_univ.prod P.isOpen_U.isClosed_compl.isCompact)).image hH_cont).isClosed
  have hKV_cl : IsClosed K_V :=
    (((isCompact_unitBallClosedBall F hδ_lt1).prod
      (isCompact_univ.prod P.isOpen_V.isClosed_compl.isCompact)).image hH_cont).isClosed
  let Qstar : OpenNhdPair M A B :=
    { U := K_Uᶜ
      V := K_Vᶜ
      isOpen_U := hKU_cl.isOpen_compl
      isOpen_V := hKV_cl.isOpen_compl
      subset_U := by
        rintro x hx ⟨⟨w, t, y⟩, ⟨hw, -, hy⟩, rfl⟩
        exact hW₁_sub ⟨(hKδ_sub hw).1, hV₁_sub ⟨trivial, hy⟩⟩ hx
      subset_V := by
        rintro x hx ⟨⟨w, t, y⟩, ⟨hw, -, hy⟩, rfl⟩
        exact hW₂_sub ⟨(hKδ_sub hw).2, hV₂_sub ⟨trivial, hy⟩⟩ hx
      V_subset_U := Set.compl_subset_compl.2 (Set.image_mono
        (Set.prod_mono_right (Set.prod_mono_right (Set.compl_subset_compl.2 P.V_subset_U)))) }
  let Q₀ := tubeTargetPair Φ P hδ₀
  let Q₁ := tubeTargetPair Φ₁ P hδ₁
  have hQ₀_le : Q₀ ≤ Qstar := by
    refine ⟨?_, ?_⟩
    · simp only [Q₀, Qstar, tubeTargetPair_U]
      exact Set.compl_subset_compl.2 fun _ ⟨⟨w, y⟩, ⟨hw, hy⟩, h⟩ ↦
        ⟨⟨w, 0, y⟩, ⟨hw, trivial, hy⟩, by simpa [H, hΨ0] using h⟩
    · simp only [Q₀, Qstar, tubeTargetPair_V]
      exact Set.compl_subset_compl.2 fun _ ⟨⟨w, y⟩, ⟨hw, hy⟩, h⟩ ↦
        ⟨⟨w, 0, y⟩, ⟨hw, trivial, hy⟩, by simpa [H, hΨ0] using h⟩
  have hQ₁_le : Q₁ ≤ Qstar := by
    refine ⟨?_, ?_⟩
    · simp only [Q₁, Qstar, tubeTargetPair_U]
      exact Set.compl_subset_compl.2 fun _ ⟨⟨w, y⟩, ⟨hw, hy⟩, h⟩ ↦
        ⟨⟨w, 1, y⟩, ⟨hw, trivial, hy⟩, h⟩
    · simp only [Q₁, Qstar, tubeTargetPair_V]
      exact Set.compl_subset_compl.2 fun _ ⟨⟨w, y⟩, ⟨hw, hy⟩, h⟩ ↦
        ⟨⟨w, 1, y⟩, ⟨hw, trivial, hy⟩, h⟩
  have hsymm_U : ∀ (t : unitInterval) (x : M), x ∈ Qstar.U → (Ψ t).symm x ∈ Q₀.U := by
    intro t x hx
    simp only [Q₀, tubeTargetPair_U]
    rintro ⟨⟨w, y⟩, ⟨hw, hy⟩, heq⟩
    apply hx
    refine ⟨⟨w, t, y⟩, ⟨hw, trivial, hy⟩, ?_⟩
    change Ψ t (Φ (w, y)) = x
    dsimp only at heq
    rw [heq, Homeomorph.apply_symm_apply]
  have hsymm_V : ∀ (t : unitInterval) (x : M), x ∈ Qstar.V → (Ψ t).symm x ∈ Q₀.V := by
    intro t x hx
    simp only [Q₀, tubeTargetPair_V]
    rintro ⟨⟨w, y⟩, ⟨hw, hy⟩, heq⟩
    apply hx
    refine ⟨⟨w, t, y⟩, ⟨hw, trivial, hy⟩, ?_⟩
    change Ψ t (Φ (w, y)) = x
    dsimp only at heq
    rw [heq, Homeomorph.apply_symm_apply]
  have hsymm1_U : ∀ x : M, x ∈ Q₁.U → (Ψ 1).symm x ∈ Q₀.U := by
    intro x hx
    simp only [Q₀, tubeTargetPair_U]
    rintro ⟨⟨w, y⟩, ⟨hw, hy⟩, heq⟩
    simp only [Q₁, tubeTargetPair_U] at hx
    apply hx
    refine ⟨⟨w, y⟩, ⟨hw, hy⟩, ?_⟩
    change Ψ 1 (Φ (w, y)) = x
    dsimp only at heq
    rw [heq, Homeomorph.apply_symm_apply]
  have hsymm1_V : ∀ x : M, x ∈ Q₁.V → (Ψ 1).symm x ∈ Q₀.V := by
    intro x hx
    simp only [Q₀, tubeTargetPair_V]
    rintro ⟨⟨w, y⟩, ⟨hw, hy⟩, heq⟩
    simp only [Q₁, tubeTargetPair_V] at hx
    apply hx
    refine ⟨⟨w, y⟩, ⟨hw, hy⟩, ?_⟩
    change Ψ 1 (Φ (w, y)) = x
    dsimp only at heq
    rw [heq, Homeomorph.apply_symm_apply]
  let φInv : TopPair.ofInclusion Q₁.V_subset_U ⟶ TopPair.ofInclusion Q₀.V_subset_U :=
    TopPair.ofInclusionMap Q₁.V_subset_U Q₀.V_subset_U
      ⟨fun x ↦ ⟨(Ψ 1).symm x.1, hsymm1_U x.1 x.2⟩,
        ((Ψ 1).symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
      (fun x hx ↦ hsymm1_V x.1 hx)
  let g₀ : C(↥Qstar.U, ↥Q₀.U) :=
    ⟨fun x ↦ ⟨x.1, hQ₀_le.1 x.2⟩, continuous_subtype_val.subtype_mk _⟩
  let g₁ : C(↥Qstar.U, ↥Q₀.U) :=
    ⟨fun x ↦ ⟨(Ψ 1).symm x.1, hsymm_U 1 x.1 x.2⟩,
      ((Ψ 1).symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let G : g₀.Homotopy g₁ :=
    { toFun := fun p ↦ ⟨(Ψ p.1).symm p.2.1, hsymm_U p.1 p.2.1 p.2.2⟩
      continuous_toFun :=
        (hΨ_symm_cont.comp (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun x ↦ Subtype.ext (by
        have := congrArg (Ψ 0).symm (hΨ0 x.1)
        simpa [g₀] using this.symm)
      map_one_left := fun _ ↦ rfl }
  have hHpair : TopPair.Homotopy (OpenNhdPair.inclMap hQ₀_le)
      (OpenNhdPair.inclMap hQ₁_le ≫ φInv) := by
    have h0 : TopPair.ofInclusionMap Qstar.V_subset_U Q₀.V_subset_U g₀
        (fun x hx ↦ G.apply_zero x ▸ hsymm_V 0 x.1 hx) = OpenNhdPair.inclMap hQ₀_le :=
      topPair_ofInclusion_hom_ext fun x ↦ by
        rw [ofInclusionMap_fst_val, OpenNhdPair.inclMap_fst_apply]; rfl
    have h1 : TopPair.ofInclusionMap Qstar.V_subset_U Q₀.V_subset_U g₁
        (fun x hx ↦ G.apply_one x ▸ hsymm_V 1 x.1 hx) = OpenNhdPair.inclMap hQ₁_le ≫ φInv :=
      topPair_ofInclusion_hom_ext fun x ↦ by
        rw [topPair_ofInclusion_fst_comp_val, ofInclusionMap_fst_val, ofInclusionMap_fst_val]
        exact congrArg (Ψ 1).symm (OpenNhdPair.inclMap_fst_apply hQ₁_le x).symm
    rw [← h0, ← h1]
    exact TopPair.ofInclusionHomotopy G fun t x hx ↦ hsymm_V t x.1 hx
  have hcohom_hom :
      TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
          (OpenNhdPair.inclMap hQ₀_le) (r + m) =
        TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod) φInv (r + m) ≫
          TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
            (OpenNhdPair.inclMap hQ₁_le) (r + m) := by
    rw [← TopPair.singularCohomologyMap_comp]
    exact hHpair.congr_singularCohomologyMap ratMod ℚ ratMod (r + m)
  have hexc_comm : tubeExcisionMap hΦ₁ P hδ₁ ≫ φInv = tubeExcisionMap hΦ P hδ₀ := by
    refine TopPair.hom_ext_of_fst _ (by
      ext x; apply Subtype.ext
      have h1 : ((TopPair.Hom.fst (tubeExcisionMap hΦ₁ P hδ₁ ≫ φInv)) x).1 =
          ((TopPair.Hom.fst φInv) ((TopPair.Hom.fst (tubeExcisionMap hΦ₁ P hδ₁)) x)).1 := rfl
      have h2 : ((TopPair.Hom.fst φInv) ((TopPair.Hom.fst (tubeExcisionMap hΦ₁ P hδ₁)) x)).1 =
          (Ψ 1).symm ((TopPair.Hom.fst (tubeExcisionMap hΦ₁ P hδ₁)) x).1 :=
        ofInclusionMap_fst_val Q₁.V_subset_U Q₀.V_subset_U _ _ _
      exact (h1.trans (h2.trans
        (congrArg (Ψ 1).symm (tubeExcisionMap_fst_val hΦ₁ P hδ₁ x)))).trans
        (((Ψ 1).symm_apply_apply _).trans (tubeExcisionMap_fst_val hΦ P hδ₀ x).symm))
  have := isIso_singularCohomologyMap_tubeExcisionMap hΦ P hδ₀ (r + m)
  have := isIso_singularCohomologyMap_tubeExcisionMap hΦ₁ P hδ₁ (r + m)
  have hinv_comm :
      inv (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
          (tubeExcisionMap hΦ P hδ₀) (r + m)) ≫
        TopPair.singularCohomologyMap (OpenNhdPair.inclMap hQ₀_le) (r + m) =
      inv (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
          (tubeExcisionMap hΦ₁ P hδ₁) (r + m)) ≫
        TopPair.singularCohomologyMap (OpenNhdPair.inclMap hQ₁_le) (r + m) := by
    rw [hcohom_hom, ← Category.assoc]
    congr 1
    rw [← cancel_epi (TopPair.singularCohomologyMap (tubeExcisionMap hΦ P hδ₀) (r + m)),
      IsIso.hom_inv_id_assoc, ← hexc_comm, TopPair.singularCohomologyMap_comp, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  rw [nbhdCohomologyι_thomGysin hΦ₁ hA hB hA₀' hB₀' P hδ₁ m,
    nbhdCohomologyι_thomGysin hΦ hA hB hA₀ hB₀ P hδ₀ m]
  ext β
  simp only [thomGysinComp_apply]
  rw [← singularCohomologyMap_comp_nbhdCohomologyι (r + m) hQ₀_le,
    ← singularCohomologyMap_comp_nbhdCohomologyι (r + m) hQ₁_le,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply (inv _), ← ConcreteCategory.comp_apply (inv _), hinv_comm]

end AmbientIsotopy

/-! ### 2. Full Sphere Tubular Embedding `sphereTubeBig` -/

section FullSphereTube

variable (F H : Type 0) [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Radial homeomorphism `UnitBall F → F` sending `w` to `(1 - ‖w‖)⁻¹ • w`. -/
def unitBallToSpace (w : UnitBall F) : F :=
  (1 - ‖(w : F)‖)⁻¹ • (w : F)

/-- Inverse radial homeomorphism `F → UnitBall F` sending `v` to `(1 + ‖v‖)⁻¹ • v`. -/
def spaceToUnitBall (v : F) : UnitBall F :=
  ⟨(1 + ‖v‖)⁻¹ • v, by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (by positivity)), inv_mul_lt_iff₀ (by positivity), mul_one]
    linarith⟩

/-- `unitBallToSpace` sends `unitBallZero F` to `0`. -/
@[simp]
lemma unitBallToSpace_zero : unitBallToSpace F (unitBallZero F) = 0 := by
  simp [unitBallToSpace]

/-- `spaceToUnitBall` sends `0` to `unitBallZero F`. -/
@[simp]
lemma spaceToUnitBall_zero : spaceToUnitBall F 0 = unitBallZero F := by
  apply Subtype.ext; simp [spaceToUnitBall]

/-- `unitBallToSpace F` is a left inverse to `spaceToUnitBall F`. -/
@[simp]
lemma unitBallToSpace_spaceToUnitBall (v : F) :
    unitBallToSpace F (spaceToUnitBall F v) = v := by
  have h1 : 0 < 1 + ‖v‖ := by positivity
  have hnorm : ‖(spaceToUnitBall F v : F)‖ = ‖v‖ / (1 + ‖v‖) := by
    simp only [spaceToUnitBall, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h1),
      div_eq_inv_mul]
  have hsub : 1 - ‖(spaceToUnitBall F v : F)‖ = (1 + ‖v‖)⁻¹ := by
    rw [hnorm]; field_simp; ring
  rw [unitBallToSpace, hsub, inv_inv, spaceToUnitBall, smul_smul,
    mul_inv_cancel₀ h1.ne', one_smul]

/-- `spaceToUnitBall F` is a left inverse to `unitBallToSpace F`. -/
@[simp]
lemma spaceToUnitBall_unitBallToSpace (w : UnitBall F) :
    spaceToUnitBall F (unitBallToSpace F w) = w := by
  have hw : ‖(w : F)‖ < 1 := mem_ball_zero_iff.1 w.2
  have h1 : 0 < 1 - ‖(w : F)‖ := sub_pos.2 hw
  have hnorm : ‖unitBallToSpace F w‖ = ‖(w : F)‖ / (1 - ‖(w : F)‖) := by
    simp only [unitBallToSpace, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h1),
      div_eq_inv_mul]
  have hadd : 1 + ‖unitBallToSpace F w‖ = (1 - ‖(w : F)‖)⁻¹ := by
    rw [hnorm]; field_simp; ring
  apply Subtype.ext
  change (1 + ‖unitBallToSpace F w‖)⁻¹ • unitBallToSpace F w = (w : F)
  rw [hadd, inv_inv, unitBallToSpace, smul_smul, mul_inv_cancel₀ h1.ne', one_smul]

/-- Radial homeomorphism `UnitBall F ≃ₜ F`. -/
def unitBallHomeoSpace : UnitBall F ≃ₜ F where
  toFun := unitBallToSpace F
  invFun := spaceToUnitBall F
  left_inv := spaceToUnitBall_unitBallToSpace F
  right_inv := unitBallToSpace_spaceToUnitBall F
  continuous_toFun :=
    ((continuous_const.sub (continuous_norm.comp continuous_subtype_val)).inv₀ fun w ↦
      (sub_pos.2 (mem_ball_zero_iff.1 w.2)).ne').smul continuous_subtype_val
  continuous_invFun :=
    (((continuous_const.add continuous_norm).inv₀ fun v ↦
      (by positivity : (0 : ℝ) < 1 + ‖v‖).ne').smul continuous_id).subtype_mk _

private def fullTubeRadius (v : F) (p : SphereComp H) : ℝ :=
  Real.sqrt (‖(v, (p.1).1)‖ ^ 2 + (p.1).2 ^ 2)

omit [NormedSpace ℝ F] [NormedSpace ℝ H] in
private lemma one_le_fullTubeRadius (v : F) (p : SphereComp H) :
    1 ≤ fullTubeRadius F H v p := by
  rw [fullTubeRadius, Real.le_sqrt (by norm_num) (by positivity)]
  have hle : ‖(p.1).1‖ ^ 2 ≤ ‖(v, (p.1).1)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2
  linarith [p.2]

omit [NormedSpace ℝ F] [NormedSpace ℝ H] in
private lemma fullTubeRadius_pos (v : F) (p : SphereComp H) :
    0 < fullTubeRadius F H v p :=
  lt_of_lt_of_le zero_lt_one (one_le_fullTubeRadius F H v p)

omit [NormedSpace ℝ F] [NormedSpace ℝ H] in
private lemma fullTubeRadius_sq (v : F) (p : SphereComp H) :
    (fullTubeRadius F H v p) ^ 2 = ‖(v, (p.1).1)‖ ^ 2 + (p.1).2 ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma fullTube_norm_eq_one (v : F) (p : SphereComp H) :
    let R := fullTubeRadius F H v p
    ‖R⁻¹ • (v, (p.1).1)‖ ^ 2 + (R⁻¹ * (p.1).2) ^ 2 = 1 := by
  intro R
  have hRpos : 0 < R := fullTubeRadius_pos F H v p
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hRpos), mul_pow, mul_pow, ← mul_add,
    ← fullTubeRadius_sq F H v p, inv_pow, inv_mul_cancel₀ (pow_pos hRpos 2).ne']

/-- The full open tube range `{q ∈ SphereComp (F × H) | 0 < ‖(q.1.1).2‖² + q.1.2²}`. -/
private abbrev fullTubeRange : Set (SphereComp (F × H)) :=
  { q | 0 < ‖(q.1.1).2‖ ^ 2 + q.1.2 ^ 2 }

omit [NormedSpace ℝ F] [NormedSpace ℝ H] in
private lemma isOpen_fullTubeRange : IsOpen (fullTubeRange F H) :=
  isOpen_lt continuous_const
    ((((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).norm).pow 2).add
      ((continuous_snd.comp continuous_subtype_val).pow 2))

private def fullTubeHomeo : F × SphereComp H ≃ₜ ↥(fullTubeRange F H) where
  toFun x :=
    let R := fullTubeRadius F H x.1 x.2
    ⟨⟨(R⁻¹ • (x.1, (x.2.1).1), R⁻¹ * (x.2.1).2), fullTube_norm_eq_one F H x.1 x.2⟩, by
      have hRpos : 0 < R := fullTubeRadius_pos F H x.1 x.2
      change 0 < ‖R⁻¹ • (x.2.1).1‖ ^ 2 + (R⁻¹ * (x.2.1).2) ^ 2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hRpos), mul_pow, mul_pow,
        ← mul_add, x.2.2, mul_one]
      positivity⟩
  invFun q :=
    let s := Real.sqrt (‖(q.1.1.1).2‖ ^ 2 + q.1.1.2 ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.2 q.2
    have hs_sq : s ^ 2 = ‖(q.1.1.1).2‖ ^ 2 + q.1.1.2 ^ 2 := Real.sq_sqrt q.2.le
    (s⁻¹ • (q.1.1.1).1, ⟨(s⁻¹ • (q.1.1.1).2, s⁻¹ * q.1.1.2), by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs_pos), mul_pow, mul_pow,
        ← mul_add, ← hs_sq, inv_pow, inv_mul_cancel₀ (pow_pos hs_pos 2).ne']⟩)
  left_inv := by
    rintro ⟨v, p⟩
    let R := fullTubeRadius F H v p
    have hRpos : 0 < R := fullTubeRadius_pos F H v p
    have hs : Real.sqrt (‖R⁻¹ • (p.1).1‖ ^ 2 + (R⁻¹ * (p.1).2) ^ 2) = R⁻¹ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hRpos), mul_pow, mul_pow, ← mul_add,
        p.2, mul_one, Real.sqrt_sq (inv_pos.2 hRpos).le]
    refine Prod.ext ?_ (Subtype.ext (Prod.ext ?_ ?_))
    · change (Real.sqrt (‖R⁻¹ • (p.1).1‖ ^ 2 + (R⁻¹ * (p.1).2) ^ 2))⁻¹ • (R⁻¹ • v) = v
      rw [hs, inv_inv, smul_smul, mul_inv_cancel₀ hRpos.ne', one_smul]
    · change (Real.sqrt (‖R⁻¹ • (p.1).1‖ ^ 2 + (R⁻¹ * (p.1).2) ^ 2))⁻¹ • (R⁻¹ • (p.1).1) = (p.1).1
      rw [hs, inv_inv, smul_smul, mul_inv_cancel₀ hRpos.ne', one_smul]
    · change (Real.sqrt (‖R⁻¹ • (p.1).1‖ ^ 2 + (R⁻¹ * (p.1).2) ^ 2))⁻¹ * (R⁻¹ * (p.1).2) = (p.1).2
      rw [hs, inv_inv, ← mul_assoc, mul_inv_cancel₀ hRpos.ne', one_mul]
  right_inv := by
    rintro ⟨q, hq⟩
    let s := Real.sqrt (‖(q.1.1).2‖ ^ 2 + q.1.2 ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.2 hq
    have hR : Real.sqrt (‖(s⁻¹ • (q.1.1).1, s⁻¹ • (q.1.1).2)‖ ^ 2 + (s⁻¹ * q.1.2) ^ 2) = s⁻¹ := by
      rw [show (s⁻¹ • (q.1.1).1, s⁻¹ • (q.1.1).2) = s⁻¹ • q.1.1 from rfl, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs_pos), mul_pow, mul_pow, ← mul_add, q.2,
        mul_one, Real.sqrt_sq (inv_pos.2 hs_pos).le]
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
    · change (Real.sqrt (‖(s⁻¹ • (q.1.1).1, s⁻¹ • (q.1.1).2)‖ ^ 2 + (s⁻¹ * q.1.2) ^ 2))⁻¹ •
        (s⁻¹ • (q.1.1).1, s⁻¹ • (q.1.1).2) = q.1.1
      rw [hR, inv_inv, show (s⁻¹ • (q.1.1).1, s⁻¹ • (q.1.1).2) = s⁻¹ • q.1.1 from rfl,
        smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
    · change (Real.sqrt (‖(s⁻¹ • (q.1.1).1, s⁻¹ • (q.1.1).2)‖ ^ 2 + (s⁻¹ * q.1.2) ^ 2))⁻¹ *
        (s⁻¹ * q.1.2) = q.1.2
      rw [hR, inv_inv, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
  continuous_toFun := by
    have hRinv : Continuous (fun x : F × SphereComp H ↦ (fullTubeRadius F H x.1 x.2)⁻¹) := by
      have h1 : Continuous (fun x : F × SphereComp H ↦ (x.1, (x.2.1).1)) :=
        continuous_fst.prodMk (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
      have h2 : Continuous (fun x : F × SphereComp H ↦ (x.2.1).2) :=
        continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
      exact (((h1.norm.pow 2).add (h2.pow 2)).sqrt).inv₀
        fun x ↦ (fullTubeRadius_pos F H x.1 x.2).ne'
    exact (((hRinv.smul (continuous_fst.prodMk
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
      (hRinv.mul (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk
        _).subtype_mk _
  continuous_invFun := by
    have ha : Continuous (fun q : ↥(fullTubeRange F H) ↦ (q.1.1.1).1) :=
      continuous_fst.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
    have hb : Continuous (fun q : ↥(fullTubeRange F H) ↦ (q.1.1.1).2) :=
      continuous_snd.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
    have hc : Continuous (fun q : ↥(fullTubeRange F H) ↦ q.1.1.2) :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
    have hsinv : Continuous (fun q : ↥(fullTubeRange F H) ↦
        (Real.sqrt (‖(q.1.1.1).2‖ ^ 2 + q.1.1.2 ^ 2))⁻¹) :=
      ((hb.norm.pow 2).add (hc.pow 2)).sqrt.inv₀ (fun q ↦ (Real.sqrt_pos.2 q.2).ne')
    exact (hsinv.smul ha).prodMk (((hsinv.smul hb).prodMk (hsinv.mul hc)).subtype_mk _)

/-- Full sphere tubular open embedding `UnitBall F × SphereComp H ⟶ SphereComp (F × H)` covering
all of `SphereComp (F × H)` except the fiber equator `{((u, 0), 0) | ‖u‖ = 1}`. -/
def sphereTubeBig :
    TopCat.of (UnitBall F × TopCat.of (SphereComp H)) ⟶ TopCat.of (SphereComp (F × H)) :=
  TopCat.ofHom
    ⟨fun x ↦ (fullTubeHomeo F H (unitBallToSpace F x.1, x.2)).1,
      continuous_subtype_val.comp ((fullTubeHomeo F H).continuous.comp
        ((unitBallHomeoSpace F).continuous.prodMap continuous_id))⟩

/-- First coordinate of `sphereTubeBig F H (w, p)` in `(F × H) × ℝ`. -/
@[simp]
lemma sphereTubeBig_val_fst (w : UnitBall F) (p : SphereComp H) :
    ((sphereTubeBig F H (w, p) : (F × H) × ℝ)).1 =
      (Real.sqrt (‖(unitBallToSpace F w, (p.1).1)‖ ^ 2 + (p.1).2 ^ 2))⁻¹ •
        (unitBallToSpace F w, (p.1).1) := by rfl

/-- Second coordinate of `sphereTubeBig F H (w, p)` in `(F × H) × ℝ`. -/
@[simp]
lemma sphereTubeBig_val_snd (w : UnitBall F) (p : SphereComp H) :
    ((sphereTubeBig F H (w, p) : (F × H) × ℝ)).2 =
      (Real.sqrt (‖(unitBallToSpace F w, (p.1).1)‖ ^ 2 + (p.1).2 ^ 2))⁻¹ * (p.1).2 := by rfl

/-- `sphereTubeBig F H` is an open embedding into `SphereComp (F × H)`. -/
lemma isOpenEmbedding_sphereTubeBig : IsOpenEmbedding (sphereTubeBig F H) :=
  (isOpen_fullTubeRange F H).isOpenEmbedding_subtypeVal.comp
    ((fullTubeHomeo F H).isOpenEmbedding.comp
      ((unitBallHomeoSpace F).isOpenEmbedding.prodMap IsOpenEmbedding.id))

/-- Precomposing `sphereTubeBig F H` with `spaceToUnitBall F` recovers `sphereTubeEmbed F H`. -/
lemma sphereTubeBig_spaceToUnitBall (w : UnitBall F) (p : SphereComp H) :
    sphereTubeBig F H (spaceToUnitBall F (w : F), p) = sphereTubeEmbed F H (w, p) := by
  apply Subtype.ext; apply Prod.ext
  · rw [sphereTubeBig_val_fst, sphereTubeEmbed_val_fst, unitBallToSpace_spaceToUnitBall]
  · rw [sphereTubeBig_val_snd, sphereTubeEmbed_val_snd, unitBallToSpace_spaceToUnitBall]

/-- The zero section of `sphereTubeBig F H` agrees with that of `sphereTubeEmbed F H`. -/
@[simp]
lemma zeroSection_sphereTubeBig (p : SphereComp H) :
    zeroSection (sphereTubeBig F H) p = zeroSection (sphereTubeEmbed F H) p := by
  have h := sphereTubeBig_spaceToUnitBall F H (unitBallZero F) p
  rw [unitBallZero_val, spaceToUnitBall_zero] at h
  rw [zeroSection_apply, zeroSection_apply]
  exact h

/-- The complement of the range of `sphereTubeBig F H` is the fiber equator. -/
lemma compl_range_sphereTubeBig :
    (Set.range (sphereTubeBig F H))ᶜ =
      { q : SphereComp (F × H) | (q.1.1).2 = 0 ∧ q.1.2 = 0 } := by
  have hrange : Set.range (sphereTubeBig F H) = fullTubeRange F H := by
    change Set.range (Subtype.val ∘ fullTubeHomeo F H ∘
      Prod.map (unitBallHomeoSpace F) id) = fullTubeRange F H
    rw [Set.range_comp, Set.range_comp,
      ((unitBallHomeoSpace F).surjective.prodMap Function.surjective_id).range_eq,
      Set.image_univ, (fullTubeHomeo F H).surjective.range_eq, Set.image_univ, Subtype.range_coe]
  rw [hrange]
  ext q
  change ¬ 0 < ‖(q.1.1).2‖ ^ 2 + q.1.2 ^ 2 ↔ (q.1.1).2 = 0 ∧ q.1.2 = 0
  rw [not_lt]
  constructor
  · intro hle
    have h0 : ‖(q.1.1).2‖ ^ 2 + q.1.2 ^ 2 = 0 := le_antisymm hle (by positivity)
    have h1 : ‖(q.1.1).2‖ ^ 2 = 0 := by nlinarith [sq_nonneg q.1.2, sq_nonneg ‖(q.1.1).2‖]
    have h2 : q.1.2 ^ 2 = 0 := by nlinarith [sq_nonneg ‖(q.1.1).2‖]
    exact ⟨norm_eq_zero.1 (sq_eq_zero_iff.1 h1), sq_eq_zero_iff.1 h2⟩
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

/-- Preimage of `{q | (q.1.1).2 = 0}` under `sphereTubeBig F H` is `univ ×ˢ {0, ∞}`. -/
lemma sphereTubeBig_preimage_fiberSphere :
    sphereTubeBig F H ⁻¹' { q : SphereComp (F × H) | (q.1.1).2 = 0 } =
      Set.univ ×ˢ ({stereoIncl H 0, sphereInfty H} : Set (SphereComp H)) := by
  ext ⟨w, p⟩
  change ((sphereTubeBig F H (w, p)).1.1).2 = 0 ↔
    w ∈ Set.univ ∧ p ∈ ({stereoIncl H 0, sphereInfty H} : Set (SphereComp H))
  simp only [Set.mem_univ, true_and, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hRpos : 0 < fullTubeRadius F H (unitBallToSpace F w) p :=
    fullTubeRadius_pos F H (unitBallToSpace F w) p
  have heq : ((sphereTubeBig F H (w, p)).1.1).2 =
      (fullTubeRadius F H (unitBallToSpace F w) p)⁻¹ • (p.1).1 := rfl
  rw [heq, smul_eq_zero, or_iff_right (inv_ne_zero hRpos.ne')]
  constructor
  · intro hp0
    have ht2 : (p.1).2 ^ 2 = 1 := by simpa [hp0] using p.2
    rcases sq_eq_one_iff.1 ht2 with ht | ht
    · right; apply Subtype.ext; rw [sphereInfty_val]; exact Prod.ext hp0 ht
    · left; apply Subtype.ext; apply Prod.ext
      · rw [stereoIncl_val_fst]; simp [hp0]
      · rw [stereoIncl_val_snd, ht]; norm_num
  · rintro (rfl | rfl)
    · rw [stereoIncl_val_fst]; simp
    · rw [sphereInfty_val]

/-- Explicit stereographic scaling formula for `sphereTubeBig` on finite points `stereoIncl H x`. -/
lemma sphereTubeBig_stereoIncl (w : UnitBall F) (x : H) :
    ∃ (α β : ℝ), 0 < β ∧
      sphereTubeBig F H (w, stereoIncl H x) = stereoIncl (F × H) (α • (w : F), β • x) := by
  let p := stereoIncl H x
  let v := unitBallToSpace F w
  let R := fullTubeRadius F H v p
  have hR1 : 1 ≤ R := one_le_fullTubeRadius F H v p
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hpos : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
  have ht_lt : (p.1).2 < 1 := by
    rw [stereoIncl_val_snd, div_lt_one hpos]; linarith
  have hden : 0 < R - (p.1).2 := by linarith
  have hw_lt : ‖(w : F)‖ < 1 := mem_ball_zero_iff.1 w.2
  refine ⟨(1 / (R - (p.1).2)) * (1 - ‖(w : F)‖)⁻¹, 2 / ((R - (p.1).2) * (1 + ‖x‖ ^ 2)),
    by positivity, ?_⟩
  let z : F × H := (1 / (R - (p.1).2)) • (v, (p.1).1)
  have hz : (((1 / (R - (p.1).2)) * (1 - ‖(w : F)‖)⁻¹) • (w : F),
      (2 / ((R - (p.1).2) * (1 + ‖x‖ ^ 2))) • x) = z := by
    apply Prod.ext
    · simp only [z, v, unitBallToSpace, Prod.smul_mk, smul_smul]
    · dsimp only [z, p]
      rw [Prod.smul_mk, stereoIncl_val_fst, smul_smul]
      congr 1; field_simp
  rw [hz]
  have hRsq : ‖(v, (p.1).1)‖ ^ 2 = R ^ 2 - (p.1).2 ^ 2 := by linarith [fullTubeRadius_sq F H v p]
  have hnz : ‖z‖ ^ 2 = (R + (p.1).2) / (R - (p.1).2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow, hRsq]
    field_simp; ring
  have h1nz : 1 + ‖z‖ ^ 2 = 2 * R / (R - (p.1).2) := by rw [hnz]; field_simp; ring
  apply Subtype.ext; apply Prod.ext
  · rw [sphereTubeBig_val_fst, stereoIncl_val_fst (F × H) z, h1nz]
    change R⁻¹ • (v, (p.1).1) =
      (2 / (2 * R / (R - (p.1).2))) • ((1 / (R - (p.1).2)) • (v, (p.1).1))
    rw [smul_smul]; congr 1; field_simp
  · rw [sphereTubeBig_val_snd, stereoIncl_val_snd (F × H) z, hnz]
    change R⁻¹ * (p.1).2 =
      ((R + (p.1).2) / (R - (p.1).2) - 1) / (1 + (R + (p.1).2) / (R - (p.1).2))
    have h1 : (R + (p.1).2) / (R - (p.1).2) - 1 = 2 * (p.1).2 / (R - (p.1).2) := by
      field_simp; ring
    have h2 : 1 + (R + (p.1).2) / (R - (p.1).2) = 2 * R / (R - (p.1).2) := by
      field_simp; ring
    rw [h1, h2]; field_simp

/-- Product full sphere tubular embedding
`UnitBall F × (SphereComp H × K) ⟶ SphereComp (F × H) × K`. -/
def sphereTubeBigProd (K : TopCat.{0}) :
    TopCat.of (UnitBall F × TopCat.of (SphereComp H × K)) ⟶
      TopCat.of (SphereComp (F × H) × K) :=
  TopCat.ofHom
    ⟨fun x ↦ (sphereTubeBig F H (x.1, x.2.1), x.2.2),
      ((sphereTubeBig F H).hom.continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd)⟩

/-- Evaluation formula for `sphereTubeBigProd F H K` on `(w, (p, k))`. -/
@[simp]
lemma sphereTubeBigProd_apply (K : TopCat.{0}) (w : UnitBall F) (p : SphereComp H) (k : K) :
    sphereTubeBigProd F H K (w, (p, k)) = (sphereTubeBig F H (w, p), k) := by rfl

/-- The zero section of `sphereTubeBigProd F H K` agrees with that of `sphereTubeEmbedProd`. -/
@[simp]
lemma zeroSection_sphereTubeBigProd (K : TopCat.{0}) (p : SphereComp H) (k : K) :
    zeroSection (sphereTubeBigProd F H K) (p, k) =
      zeroSection (sphereTubeEmbedProd F H K) (p, k) := by
  rw [zeroSection_apply, sphereTubeBigProd_apply, zeroSection_sphereTubeEmbedProd_apply,
    ← zeroSection_apply (sphereTubeBig F H), zeroSection_sphereTubeBig]

/-- `sphereTubeBigProd F H K` is an open embedding into `SphereComp (F × H) × K`. -/
lemma isOpenEmbedding_sphereTubeBigProd (K : TopCat.{0}) :
    IsOpenEmbedding (sphereTubeBigProd F H K) := by
  let e : UnitBall F × (SphereComp H × K) ≃ₜ (UnitBall F × SphereComp H) × K :=
    (Homeomorph.prodAssoc (UnitBall F) (SphereComp H) K).symm
  have hcomp : (sphereTubeBigProd F H K :
      UnitBall F × (SphereComp H × K) → SphereComp (F × H) × K) =
      Prod.map (sphereTubeBig F H) id ∘ e := rfl
  rw [hcomp]
  exact ((isOpenEmbedding_sphereTubeBig F H).prodMap IsOpenEmbedding.id).comp e.isOpenEmbedding

/-- Pulling back `thomClassUnitBall` along the radial contraction `w ↦ (1 + ‖w‖)⁻¹ • w` preserves
the Thom class up to radius shrinking `δ ↦ δ / (1 + δ)`. -/
private lemma thomClassUnitBall_pullback_spaceToUnitBall [FiniteDimensional ℝ F]
    {δ : ℝ} (hδ : 0 < δ) :
    let j : TopCat.of (UnitBall F) ⟶ TopCat.of (UnitBall F) :=
      TopCat.ofHom ⟨fun w ↦ spaceToUnitBall F (w : F),
        (unitBallHomeoSpace F).symm.continuous.comp continuous_subtype_val⟩
    let δ' : ℝ := δ / (1 + δ)
    have hδ' : 0 < δ' := by positivity
    have hj_maps : Set.MapsTo j (unitBallComplClosedBall F δ) (unitBallComplClosedBall F δ') := by
      intro w hw
      rw [Set.mem_preimage, Set.mem_compl_iff, mem_closedBall_zero_iff]
      have hw' : δ < ‖(w : F)‖ := lt_of_not_ge (fun hle ↦ hw (mem_closedBall_zero_iff.2 hle))
      have hnorm : ‖(j w : F)‖ = ‖(w : F)‖ / (1 + ‖(w : F)‖) := by
        simp only [j, TopCat.hom_ofHom, ContinuousMap.coe_mk, spaceToUnitBall, norm_smul,
          Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by positivity : (0 : ℝ) < 1 + ‖(w : F)‖)),
          div_eq_inv_mul]
      rw [hnorm, not_le, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    TopPair.singularCohomologyMap (TopPair.ofSubsetMap j hj_maps) (Module.finrank ℝ F)
      (thomClassUnitBall F hδ') = thomClassUnitBall F hδ := by
  intro j δ' hδ' hj_maps
  have hle : δ' ≤ δ := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hid_maps : Set.MapsTo (𝟙 (TopCat.of (UnitBall F)))
      (unitBallComplClosedBall F δ) (unitBallComplClosedBall F δ') :=
    mapsTo_id_of_subset (Set.preimage_mono
      (Set.compl_subset_compl.2 (Metric.closedBall_subset_closedBall hle)))
  let Hhom : (ContinuousMap.id (UnitBall F)).Homotopy j.hom :=
    { toFun := fun p ↦ ⟨(1 + (p.1 : ℝ) * ‖(p.2 : F)‖)⁻¹ • (p.2 : F), by
        have ht0 : (0 : ℝ) ≤ p.1 := p.1.2.1
        have hpos : 0 < 1 + (p.1 : ℝ) * ‖(p.2 : F)‖ := by positivity
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 hpos), inv_mul_lt_iff₀ hpos, mul_one]
        have hw : ‖(p.2 : F)‖ < 1 := mem_ball_zero_iff.1 p.2.2
        nlinarith [norm_nonneg (p.2 : F)]⟩
      continuous_toFun := by
        have hpos : ∀ p : unitInterval × UnitBall F, 1 + (p.1 : ℝ) * ‖(p.2 : F)‖ ≠ 0 := fun p ↦ by
          have ht0 : (0 : ℝ) ≤ p.1 := p.1.2.1
          exact (by positivity : (0 : ℝ) < 1 + (p.1 : ℝ) * ‖(p.2 : F)‖).ne'
        exact (((continuous_const.add ((continuous_subtype_val.comp continuous_fst).mul
            (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)))).inv₀ hpos).smul
          (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      map_zero_left := fun w ↦ Subtype.ext (by simp)
      map_one_left := fun w ↦ Subtype.ext (by simp [j, spaceToUnitBall]) }
  have hH_maps : ∀ (t : unitInterval) (w : UnitBall F),
      w ∈ unitBallComplClosedBall F δ → Hhom (t, w) ∈ unitBallComplClosedBall F δ' := by
    intro t w hw
    have hw' : δ < ‖(w : F)‖ := lt_of_not_ge (fun hle ↦ hw (mem_closedBall_zero_iff.2 hle))
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hpos : 0 < 1 + (t : ℝ) * ‖(w : F)‖ := by positivity
    rw [Set.mem_preimage, Set.mem_compl_iff, mem_closedBall_zero_iff]
    change ¬ ‖(1 + (t : ℝ) * ‖(w : F)‖)⁻¹ • (w : F)‖ ≤ δ'
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos), ← div_eq_inv_mul, not_le,
      div_lt_div_iff₀ (by positivity) hpos]
    have htw : (t : ℝ) * ‖(w : F)‖ ≤ ‖(w : F)‖ := by nlinarith [norm_nonneg (w : F)]
    nlinarith [norm_nonneg (w : F)]
  have hpair := (TopPair.ofSubsetHomotopy Hhom hH_maps).congr_singularCohomologyMap
    ratMod ℚ ratMod (Module.finrank ℝ F)
  have hcohom := ConcreteCategory.congr_hom hpair (thomClassUnitBall F hδ')
  exact hcohom.symm.trans (thomClassUnitBall_pullback_le F hδ' hδ hle)

/-- **Equality of `thomGysin` for `sphereTubeEmbedProd` and `sphereTubeBigProd`**: the radial
expansion `sphereTubeBigProd` induces the exact same `thomGysin` morphism as
`sphereTubeEmbedProd`. -/
theorem thomGysin_sphereTubeEmbedProd_eq_big [FiniteDimensional ℝ F] [FiniteDimensional ℝ H]
    (K : TopCat.{0}) [CompactSpace K] [T2Space K]
    {A B : Set (TopCat.of (SphereComp (F × H) × K))} (hA : IsClosed A) (hB : IsClosed B)
    {A₀ B₀ : Set (TopCat.of (SphereComp H × K))}
    (hA₀ : zeroSection (sphereTubeEmbedProd F H K) ⁻¹' A ⊆ A₀)
    (hB₀ : zeroSection (sphereTubeEmbedProd F H K) ⁻¹' B ⊆ B₀)
    (hA₀' : zeroSection (sphereTubeBigProd F H K) ⁻¹' A ⊆ A₀)
    (hB₀' : zeroSection (sphereTubeBigProd F H K) ⁻¹' B ⊆ B₀) (m : ℕ) :
    thomGysin (isOpenEmbedding_sphereTubeEmbedProd F H K) hA hB hA₀ hB₀ m =
      thomGysin (isOpenEmbedding_sphereTubeBigProd F H K) hA hB hA₀' hB₀' m := by
  let Φ := sphereTubeEmbedProd F H K
  let Φb := sphereTubeBigProd F H K
  have hΦ := isOpenEmbedding_sphereTubeEmbedProd F H K
  have hΦb := isOpenEmbedding_sphereTubeBigProd F H K
  let r := Module.finrank ℝ F
  let j : TopCat.of (UnitBall F) ⟶ TopCat.of (UnitBall F) :=
    TopCat.ofHom ⟨fun w ↦ spaceToUnitBall F (w : F),
      (unitBallHomeoSpace F).symm.continuous.comp continuous_subtype_val⟩
  have hΦ_eq : ∀ w p, Φ (w, p) = Φb (j w, p) := fun w ⟨q, k⟩ ↦ by
    dsimp only [Φ, Φb, j]
    rw [sphereTubeEmbedProd_apply, sphereTubeBigProd_apply]
    exact Prod.ext (sphereTubeBig_spaceToUnitBall F H w q).symm rfl
  refine nbhdCohomology_hom_ext fun P ↦ ?_
  obtain ⟨δ, hδ⟩ := exists_isTubeRadius Φ hA hB hA₀ hB₀ P
  let δ' : ℝ := δ / (1 + δ)
  have hδ'_pos : 0 < δ' := by have := hδ.pos; positivity
  have hδ'_lt1 : δ' < 1 := by
    rw [div_lt_one (by have := hδ.pos; positivity)]; linarith [hδ.pos]
  have hnorm_j : ∀ w : UnitBall F, ‖(j w : F)‖ = ‖(w : F)‖ / (1 + ‖(w : F)‖) := fun w ↦ by
    simp only [j, TopCat.hom_ofHom, ContinuousMap.coe_mk, spaceToUnitBall, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by positivity : (0 : ℝ) < 1 + ‖(w : F)‖)),
      div_eq_inv_mul]
  have hj_le : ∀ w : UnitBall F, w ∈ unitBallClosedBall F δ → j w ∈ unitBallClosedBall F δ' := by
    intro w hw
    have hnorm : ‖(w : F)‖ ≤ δ := mem_closedBall_zero_iff.1 hw
    rw [Set.mem_preimage, mem_closedBall_zero_iff, hnorm_j w,
      div_le_div_iff₀ (by positivity) (by have := hδ.pos; positivity)]
    nlinarith
  have hj_ball : ∀ w' : UnitBall F, w' ∈ unitBallClosedBall F δ' →
      ∃ w ∈ unitBallClosedBall F δ, j w = w' := by
    intro w' hw'
    have hnorm' : ‖(w' : F)‖ ≤ δ' := mem_closedBall_zero_iff.1 hw'
    have hw'_lt : ‖(w' : F)‖ < 1 := mem_ball_zero_iff.1 w'.2
    have h1 : 0 < 1 - ‖(w' : F)‖ := sub_pos.2 hw'_lt
    have hnorm : ‖unitBallToSpace F w'‖ ≤ δ := by
      simp only [unitBallToSpace, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h1),
        ← div_eq_inv_mul, div_le_iff₀ h1]
      have hmul := (le_div_iff₀ (by have := hδ.pos; positivity)).1 hnorm'
      nlinarith
    have hlt1 : ‖unitBallToSpace F w'‖ < 1 := lt_of_le_of_lt hnorm hδ.lt_one
    refine ⟨⟨unitBallToSpace F w', mem_ball_zero_iff.2 hlt1⟩,
      mem_closedBall_zero_iff.2 hnorm, spaceToUnitBall_unitBallToSpace F w'⟩
  have hδb : IsTubeRadius Φb A B P δ' := by
    refine ⟨hδ'_pos, hδ'_lt1, fun ⟨w', y⟩ ⟨hw', hy⟩ ↦ ?_, fun ⟨w', y⟩ ⟨hw', hy⟩ ↦ ?_⟩
    · obtain ⟨w, hw, hwj⟩ := hj_ball w' hw'
      change Φb (w', y) ∈ Aᶜ
      rw [← hwj, ← hΦ_eq w y]
      exact hδ.disjoint_U ⟨hw, hy⟩
    · obtain ⟨w, hw, hwj⟩ := hj_ball w' hw'
      change Φb (w', y) ∈ Bᶜ
      rw [← hwj, ← hΦ_eq w y]
      exact hδ.disjoint_V ⟨hw, hy⟩
  have hQ_eq_U : (tubeTargetPair Φ P hδ).U = (tubeTargetPair Φb P hδb).U := by
    simp only [tubeTargetPair_U]
    congr 1; ext m; constructor
    · rintro ⟨⟨w, y⟩, ⟨hw, hy⟩, rfl⟩
      exact ⟨⟨j w, y⟩, ⟨hj_le w hw, hy⟩, (hΦ_eq w y).symm⟩
    · rintro ⟨⟨w', y⟩, ⟨hw', hy⟩, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hj_ball w' hw'
      exact ⟨⟨w, y⟩, ⟨hw, hy⟩, hΦ_eq w y⟩
  have hQ_eq_V : (tubeTargetPair Φ P hδ).V = (tubeTargetPair Φb P hδb).V := by
    simp only [tubeTargetPair_V]
    congr 1; ext m; constructor
    · rintro ⟨⟨w, y⟩, ⟨hw, hy⟩, rfl⟩
      exact ⟨⟨j w, y⟩, ⟨hj_le w hw, hy⟩, (hΦ_eq w y).symm⟩
    · rintro ⟨⟨w', y⟩, ⟨hw', hy⟩, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hj_ball w' hw'
      exact ⟨⟨w, y⟩, ⟨hw, hy⟩, hΦ_eq w y⟩
  have hQle : tubeTargetPair Φb P hδb ≤ tubeTargetPair Φ P hδ := ⟨hQ_eq_U.le, hQ_eq_V.le⟩
  have hj_maps : Set.MapsTo j (unitBallComplClosedBall F δ) (unitBallComplClosedBall F δ') := by
    intro w hw
    have hw' : δ < ‖(w : F)‖ := lt_of_not_ge (fun hle ↦ hw (mem_closedBall_zero_iff.2 hle))
    rw [Set.mem_preimage, Set.mem_compl_iff, mem_closedBall_zero_iff, hnorm_j w, not_le,
      div_lt_div_iff₀ (by have := hδ.pos; positivity) (by positivity)]
    nlinarith
  have hincV : Set.MapsTo (𝟙 (TopCat.of ↥P.U))
      (Subtype.val ⁻¹' P.V : Set (TopCat.of ↥P.U))
      (Subtype.val ⁻¹' P.V : Set (TopCat.of ↥P.U)) := mapsTo_id_of_subset Set.Subset.rfl
  have hφ_maps :=
    (TopCat.mapsTo_tensorHom_preimage_fst j (𝟙 (TopCat.of ↥P.U)) hj_maps).union_union
      (TopCat.mapsTo_tensorHom_preimage_snd j (𝟙 (TopCat.of ↥P.U)) hincV)
  let φ := TopPair.ofSubsetMap (j ⊗ₘ 𝟙 (TopCat.of ↥P.U)) hφ_maps
  have h_exc_comm : φ ≫ tubeExcisionMap hΦb P hδb =
      tubeExcisionMap hΦ P hδ ≫ OpenNhdPair.inclMap hQle := by
    refine TopPair.hom_ext_of_fst _ (by
      ext x; apply Subtype.ext
      have h1 := TopPair.ofSubsetMap_fst_apply (j ⊗ₘ 𝟙 (TopCat.of ↥P.U)) hφ_maps x
      have h2 := OpenNhdPair.inclMap_fst_apply hQle (TopPair.Hom.fst (tubeExcisionMap hΦ P hδ) x)
      exact ((congrArg (fun p ↦ (TopPair.Hom.fst (tubeExcisionMap hΦb P hδb) p).1) h1).trans
        ((tubeExcisionMap_fst_val hΦb P hδb _).trans (hΦ_eq _ _).symm)).trans
        (h2.trans (tubeExcisionMap_fst_val hΦ P hδ x)).symm)
  have := isIso_singularCohomologyMap_tubeExcisionMap hΦ P hδ (r + m)
  have := isIso_singularCohomologyMap_tubeExcisionMap hΦb P hδb (r + m)
  have h_inv_comm :
      inv (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
          (tubeExcisionMap hΦb P hδb) (r + m)) ≫
        TopPair.singularCohomologyMap (OpenNhdPair.inclMap hQle) (r + m) =
      TopPair.singularCohomologyMap φ (r + m) ≫
        inv (TopPair.singularCohomologyMap (tubeExcisionMap hΦ P hδ) (r + m)) := by
    rw [← cancel_mono (TopPair.singularCohomologyMap (tubeExcisionMap hΦ P hδ) _),
      Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      ← cancel_epi (TopPair.singularCohomologyMap (tubeExcisionMap hΦb P hδb) _),
      IsIso.hom_inv_id_assoc, ← TopPair.singularCohomologyMap_comp,
      ← TopPair.singularCohomologyMap_comp, h_exc_comm]
  rw [nbhdCohomologyι_thomGysin hΦ hA hB hA₀ hB₀ P hδ m,
    nbhdCohomologyι_thomGysin hΦb hA hB hA₀' hB₀' P hδb m]
  ext β
  simp only [thomGysinComp_apply]
  symm
  rw [← singularCohomologyMap_comp_nbhdCohomologyι (r + m) hQle,
    ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply (inv _), h_inv_comm,
    ConcreteCategory.comp_apply]
  congr 2
  have hnat := relProdCross_naturality
    (isOpen_unitBallComplClosedBall F δ) (P.isOpen_V.preimage continuous_subtype_val)
    (isOpen_unitBallComplClosedBall F δ') (P.isOpen_V.preimage continuous_subtype_val)
    j (𝟙 (TopCat.of ↥P.U)) hj_maps hincV r m (r + m) rfl
    (thomClassUnitBall F hδ'_pos)
    (TopPair.singularCohomologyMap (ofInclusionIsoOfSubset P.V_subset_U).inv m β)
  rw [thomClassUnitBall_pullback_spaceToUnitBall F hδ.pos,
    TopPair.ofSubsetMap_id, TopPair.singularCohomologyMap_id] at hnat
  exact hnat.symm

end FullSphereTube

/-! ### 3. Antitone Intersection Continuity for `thomGysin` -/

section AntitoneLimit

variable {F : Type 0} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private lemma exists_subset_of_iInter_antitone {X : Type 0} [TopologicalSpace X] [CompactSpace X]
    {B : ℕ → Set X} (hB_cl : ∀ n, IsClosed (B n)) (hB_anti : Antitone B)
    {V : Set X} (hV_open : IsOpen V) (hsub : (⋂ n, B n) ⊆ V) :
    ∃ n : ℕ, B n ⊆ V := by
  have hcov : Vᶜ ⊆ ⋃ n, (B n)ᶜ := by
    rw [← Set.compl_iInter]; exact Set.compl_subset_compl.2 hsub
  obtain ⟨s, hs⟩ := hV_open.isClosed_compl.isCompact.elim_finite_subcover (fun n ↦ (B n)ᶜ)
    (fun n ↦ (hB_cl n).isOpen_compl) hcov
  let N : ℕ := s.sup id
  refine ⟨N, ?_⟩
  rw [← Set.compl_subset_compl]
  refine hs.trans (Set.iUnion₂_subset fun n hn ↦ ?_)
  exact Set.compl_subset_compl.2 (hB_anti (Finset.le_sup (f := id) hn))

/-- **Antitone intersection continuity of `thomGysin`**: if `B n ↘ B_∞` and `B₀ n ↘ B₀_∞` are
antitone sequences of closed subsets in compact Hausdorff spaces `M` and `Y` such that `thomGysin`
is an isomorphism on `(A, B n)` for every `n`, then `thomGysin` is an isomorphism on `(A, B_∞)`. -/
theorem isIso_thomGysin_of_iInter_antitone
    {Y M : TopCat.{0}} [CompactSpace Y] [CompactSpace M] [T2Space M]
    {Φ : TopCat.of (UnitBall F × Y) ⟶ M} (hΦ : IsOpenEmbedding Φ)
    {A : Set M} (hA : IsClosed A) {A₀ : Set Y} (hA₀ : zeroSection Φ ⁻¹' A ⊆ A₀)
    {B : ℕ → Set M} (hB_cl : ∀ n, IsClosed (B n)) (hB_anti : Antitone B)
    {B₀ : ℕ → Set Y} (hB₀_cl : ∀ n, IsClosed (B₀ n)) (hB₀_anti : Antitone B₀)
    (hB₀_pre : ∀ n, zeroSection Φ ⁻¹' B n ⊆ B₀ n)
    {B_lim : Set M} (hBlim_cl : IsClosed B_lim) (hBlim_eq : (⋂ n, B n) = B_lim)
    {B₀_lim : Set Y} (hB₀lim_eq : (⋂ n, B₀ n) = B₀_lim)
    (hB₀lim_pre : zeroSection Φ ⁻¹' B_lim ⊆ B₀_lim) (m : ℕ)
    (hiso : ∀ n, IsIso (thomGysin hΦ hA (hB_cl n) hA₀ (hB₀_pre n) m)) :
    IsIso (thomGysin hΦ hA hBlim_cl hA₀ hB₀lim_pre m) := by
  let r := Module.finrank ℝ F
  have hB_sub : ∀ n, B_lim ⊆ B n := fun n ↦ hBlim_eq ▸ Set.iInter_subset B n
  have hB₀_sub : ∀ n, B₀_lim ⊆ B₀ n := fun n ↦ hB₀lim_eq ▸ Set.iInter_subset B₀ n
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨P, -, β, rfl⟩ := exists_nbhdCohomologyι_eq x (⊥ : OpenNhdPair Y A₀ B₀_lim)
    obtain ⟨n₁, hn₁⟩ := exists_subset_of_iInter_antitone hB₀_cl hB₀_anti P.isOpen_V
      (hB₀lim_eq.symm ▸ P.subset_V)
    let P₁ : OpenNhdPair Y A₀ (B₀ n₁) :=
      ⟨P.U, P.V, P.isOpen_U, P.isOpen_V, P.subset_U, hn₁, P.V_subset_U⟩
    have hx_res : nbhdCohomologyRes (X := Y) Set.Subset.rfl (hB₀_sub n₁) m
        (nbhdCohomologyι m P₁ β) = nbhdCohomologyι m P β :=
      ConcreteCategory.congr_hom (nbhdCohomologyι_res Set.Subset.rfl (hB₀_sub n₁) m P₁) β
    let y₁ := thomGysin hΦ hA (hB_cl n₁) hA₀ (hB₀_pre n₁) m (nbhdCohomologyι m P₁ β)
    obtain ⟨Q₁, -, α, hy₁_eq⟩ := exists_nbhdCohomologyι_eq y₁ (⊥ : OpenNhdPair M A (B n₁))
    have hy_zero : nbhdCohomologyRes (X := M) Set.Subset.rfl (hB_sub n₁) (r + m) y₁ = 0 := by
      have hnat := ConcreteCategory.congr_hom
        (thomGysin_res hΦ hA (hB_cl n₁) hA hBlim_cl Set.Subset.rfl (hB_sub n₁)
          hA₀ (hB₀_pre n₁) hA₀ hB₀lim_pre Set.Subset.rfl (hB₀_sub n₁) m)
        (nbhdCohomologyι m P₁ β)
      change thomGysin hΦ hA hBlim_cl hA₀ hB₀lim_pre m
        (nbhdCohomologyRes Set.Subset.rfl (hB₀_sub n₁) m (nbhdCohomologyι m P₁ β)) = _ at hnat
      rw [hx_res, hx] at hnat
      exact hnat.symm
    let Q₁' : OpenNhdPair M A B_lim :=
      ⟨Q₁.U, Q₁.V, Q₁.isOpen_U, Q₁.isOpen_V, Q₁.subset_U, (hB_sub n₁).trans Q₁.subset_V,
        Q₁.V_subset_U⟩
    have hα_zero : nbhdCohomologyι (Module.finrank ℝ F + m) Q₁' α = 0 := by
      have h1 := ConcreteCategory.congr_hom
        (nbhdCohomologyι_res Set.Subset.rfl (hB_sub n₁) (Module.finrank ℝ F + m) Q₁) α
      rw [ConcreteCategory.comp_apply, hy₁_eq] at h1
      exact h1.symm.trans hy_zero
    obtain ⟨Q₂, hQ₁₂, hα₂⟩ := (nbhdCohomologyι_eq_zero_iff (P := Q₁') α).1 hα_zero
    obtain ⟨n₂', hn₂'⟩ := exists_subset_of_iInter_antitone hB_cl hB_anti Q₂.isOpen_V
      (hBlim_eq.symm ▸ Q₂.subset_V)
    let n₂ : ℕ := max n₁ n₂'
    have hn₁₂ : n₁ ≤ n₂ := le_max_left _ _
    have hn₂ : B n₂ ⊆ Q₂.V := (hB_anti (le_max_right _ _)).trans hn₂'
    let Q₂' : OpenNhdPair M A (B n₂) :=
      ⟨Q₂.U, Q₂.V, Q₂.isOpen_U, Q₂.isOpen_V, Q₂.subset_U, hn₂, Q₂.V_subset_U⟩
    let Q₁'' : OpenNhdPair M A (B n₂) :=
      ⟨Q₁.U, Q₁.V, Q₁.isOpen_U, Q₁.isOpen_V, Q₁.subset_U, (hB_anti hn₁₂).trans Q₁.subset_V,
        Q₁.V_subset_U⟩
    have hQ₁₂' : Q₁'' ≤ Q₂' := hQ₁₂
    have hincl_eq : OpenNhdPair.inclMap hQ₁₂' = OpenNhdPair.inclMap hQ₁₂ :=
      topPair_ofInclusion_hom_ext fun x ↦ by
        rw [OpenNhdPair.inclMap_fst_apply, OpenNhdPair.inclMap_fst_apply]
    have hy₂_zero : nbhdCohomologyRes (X := M) Set.Subset.rfl (hB_anti hn₁₂)
        (Module.finrank ℝ F + m) y₁ = 0 := by
      have h1 := ConcreteCategory.congr_hom
        (nbhdCohomologyι_res Set.Subset.rfl (hB_anti hn₁₂) (Module.finrank ℝ F + m) Q₁) α
      rw [ConcreteCategory.comp_apply, hy₁_eq] at h1
      rw [h1]
      exact (nbhdCohomologyι_eq_zero_iff (P := Q₁'') α).2 ⟨Q₂', hQ₁₂', hincl_eq.symm ▸ hα₂⟩
    have hnat₂ := ConcreteCategory.congr_hom
      (thomGysin_res hΦ hA (hB_cl n₁) hA (hB_cl n₂) Set.Subset.rfl (hB_anti hn₁₂)
        hA₀ (hB₀_pre n₁) hA₀ (hB₀_pre n₂) Set.Subset.rfl (hB₀_anti hn₁₂) m)
      (nbhdCohomologyι m P₁ β)
    have hx₂_zero : nbhdCohomologyRes (X := Y) Set.Subset.rfl (hB₀_anti hn₁₂) m
        (nbhdCohomologyι m P₁ β) = 0 := by
      have hinj := (ConcreteCategory.isIso_iff_bijective _).1 (hiso n₂)
      apply hinj.1
      rw [map_zero]
      exact hnat₂.trans hy₂_zero
    rw [← hx_res]
    have hcomp := ConcreteCategory.congr_hom
      (nbhdCohomologyRes_comp (X := Y) Set.Subset.rfl (hB₀_anti hn₁₂)
        Set.Subset.rfl (hB₀_sub n₂) m) (nbhdCohomologyι m P₁ β)
    rw [← hcomp]
    change nbhdCohomologyRes Set.Subset.rfl (hB₀_sub n₂) m
      (nbhdCohomologyRes Set.Subset.rfl (hB₀_anti hn₁₂) m (nbhdCohomologyι m P₁ β)) = 0
    rw [hx₂_zero, map_zero]
  · intro y
    obtain ⟨Q, -, α, rfl⟩ := exists_nbhdCohomologyι_eq y (⊥ : OpenNhdPair M A B_lim)
    obtain ⟨n, hn⟩ := exists_subset_of_iInter_antitone hB_cl hB_anti Q.isOpen_V
      (hBlim_eq.symm ▸ Q.subset_V)
    let Qn : OpenNhdPair M A (B n) :=
      ⟨Q.U, Q.V, Q.isOpen_U, Q.isOpen_V, Q.subset_U, hn, Q.V_subset_U⟩
    have hy_res : nbhdCohomologyRes (X := M) Set.Subset.rfl (hB_sub n) (r + m)
        (nbhdCohomologyι (r + m) Qn α) = nbhdCohomologyι (r + m) Q α :=
      ConcreteCategory.congr_hom (nbhdCohomologyι_res Set.Subset.rfl (hB_sub n) (r + m) Qn) α
    obtain ⟨xn, hxn⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 (hiso n)).2
      (nbhdCohomologyι (r + m) Qn α)
    refine ⟨nbhdCohomologyRes (X := Y) Set.Subset.rfl (hB₀_sub n) m xn, ?_⟩
    have hnat := ConcreteCategory.congr_hom
      (thomGysin_res hΦ hA (hB_cl n) hA hBlim_cl Set.Subset.rfl (hB_sub n)
        hA₀ (hB₀_pre n) hA₀ hB₀lim_pre Set.Subset.rfl (hB₀_sub n) m) xn
    change thomGysin hΦ hA hBlim_cl hA₀ hB₀lim_pre m
      (nbhdCohomologyRes Set.Subset.rfl (hB₀_sub n) m xn) = _ at hnat
    rw [hnat]
    change nbhdCohomologyRes Set.Subset.rfl (hB_sub n) (r + m)
      (thomGysin hΦ hA (hB_cl n) hA₀ (hB₀_pre n) m xn) = _
    rw [hxn, hy_res]

end AntitoneLimit

/-! ### 4. Bounded-Range Five Lemma for `thomGysin` -/

section BoundedFiveLemma

variable {F : Type 0} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private lemma exact_smul_left_rat {A B C : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C]
    {f : A →ₗ[ℚ] B} {g : B →ₗ[ℚ] C} {c : ℚ} (hc : c ≠ 0) (h : Function.Exact f g) :
    Function.Exact (c • f) g := fun y ↦ by
  rw [h y]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨c⁻¹ • x, by simp [LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ hc, hx]⟩,
    fun ⟨x, hx⟩ ↦ ⟨c • x, by simpa using hx⟩⟩

private lemma exact_smul_right_rat {A B C : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C]
    {f : A →ₗ[ℚ] B} {g : B →ₗ[ℚ] C} {c : ℚ} (hc : c ≠ 0) (h : Function.Exact f g) :
    Function.Exact f (c • g) := fun y ↦ by
  rw [← h y]
  simp only [LinearMap.smul_apply, smul_eq_zero, or_iff_right hc]

private lemma exact_of_shortComplex_rat {S : ShortComplex (ModuleCat.{0} ℚ)} (h : S.Exact) :
    Function.Exact S.f.hom S.g.hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 h

/-- **Bounded-range Five Lemma for `thomGysin` triples** (`1 ≤ m₀ ≤ M_max`): if `thomGysin` on the
outer pair `(A, B)` is `IsIso` on `[m₀, M_max + 1]` and `Epi` at `m₀ - 1`, and on the inner pair
`(B, C)` is `IsIso` on `[m₀, M_max]` and `Epi` at `m₀ - 1`, then on the total pair `(A, C)` it is
`IsIso` on `[m₀, M_max]` and `Epi` at `m₀ - 1`. -/
theorem epi_and_isIso_thomGysin_total_of_outer_inner_range
    {Y M : TopCat.{0}} [CompactSpace Y] [T2Space M]
    {Φ : TopCat.of (UnitBall F × Y) ⟶ M} (hΦ : IsOpenEmbedding Φ)
    {A B C : Set M} (hA : IsClosed A) (hB : IsClosed B) (hC : IsClosed C)
    (hBA : B ⊆ A) (hCB : C ⊆ B)
    {A₀ B₀ C₀ : Set Y} (hBA₀ : B₀ ⊆ A₀) (hCB₀ : C₀ ⊆ B₀)
    (hA₀ : zeroSection Φ ⁻¹' A ⊆ A₀) (hB₀ : zeroSection Φ ⁻¹' B ⊆ B₀)
    (hC₀ : zeroSection Φ ⁻¹' C ⊆ C₀)
    {m₀ M_max : ℕ} (hm₀ : 1 ≤ m₀) (hmM : m₀ ≤ M_max)
    (hAB_iso : ∀ m, m₀ ≤ m → m ≤ M_max + 1 → IsIso (thomGysin hΦ hA hB hA₀ hB₀ m))
    (hAB_epi : Epi (thomGysin hΦ hA hB hA₀ hB₀ (m₀ - 1)))
    (hBC_iso : ∀ m, m₀ ≤ m → m ≤ M_max → IsIso (thomGysin hΦ hB hC hB₀ hC₀ m))
    (hBC_epi : Epi (thomGysin hΦ hB hC hB₀ hC₀ (m₀ - 1))) :
    (∀ m, m₀ ≤ m → m ≤ M_max → IsIso (thomGysin hΦ hA hC hA₀ hC₀ m)) ∧
      Epi (thomGysin hΦ hA hC hA₀ hC₀ (m₀ - 1)) := by
  let r := Module.finrank ℝ F
  let sgn : ℚ := (-1 : ℚ) ^ r
  have hsgn : sgn ≠ 0 := pow_ne_zero r (by norm_num)
  have hcomm_out : ∀ k, (nbhdCohomologyRes (X := M) (A := A) Set.Subset.rfl hCB (r + k)).hom.comp
        (thomGysin hΦ hA hB hA₀ hB₀ k).hom =
      (thomGysin hΦ hA hC hA₀ hC₀ k).hom.comp
        (nbhdCohomologyRes (X := Y) (A := A₀) Set.Subset.rfl hCB₀ k).hom := fun k ↦ by
    ext x
    have h1 := ConcreteCategory.congr_hom
      (thomGysin_res hΦ hA hB hA hC Set.Subset.rfl hCB hA₀ hB₀ hA₀ hC₀ Set.Subset.rfl hCB₀ k) x
    simpa [ModuleCat.hom_comp] using h1.symm
  have hcomm_in : ∀ k, (nbhdCohomologyRes (X := M) (B := C) hBA Set.Subset.rfl (r + k)).hom.comp
        (thomGysin hΦ hA hC hA₀ hC₀ k).hom =
      (thomGysin hΦ hB hC hB₀ hC₀ k).hom.comp
        (nbhdCohomologyRes (X := Y) (B := C₀) hBA₀ Set.Subset.rfl k).hom := fun k ↦ by
    ext x
    have h1 := ConcreteCategory.congr_hom
      (thomGysin_res hΦ hA hC hB hC hBA Set.Subset.rfl hA₀ hC₀ hB₀ hC₀ hBA₀ Set.Subset.rfl k) x
    simpa [ModuleCat.hom_comp] using h1.symm
  have hcomm_δ : ∀ k,
      (nbhdTripleδ (X := M) (A := A) (B := B) (C := C) (r + k) (r + (k + 1)) (by omega)).hom.comp
        (thomGysin hΦ hB hC hB₀ hC₀ k).hom =
      (thomGysin hΦ hA hB hA₀ hB₀ (k + 1)).hom.comp
        (sgn • (nbhdTripleδ (X := Y) (A := A₀) (B := B₀) (C := C₀) k (k + 1) rfl).hom) := by
    intro k
    have h1 := thomGysin_tripleδ hΦ hA hB hC hA₀ hB₀ hC₀ k (k + 1) rfl
    have h2 := congrArg (sgn • ·) h1
    have hsgn2 : sgn * sgn = 1 := by
      dsimp only [sgn]; rw [← mul_pow]; norm_num
    rw [smul_smul, hsgn2, one_smul] at h2
    ext x
    have hx := ConcreteCategory.congr_hom h2 x
    simpa [r, ModuleCat.hom_comp, ModuleCat.hom_smul] using hx.symm
  constructor
  · intro m hmlo hmhi
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [ConcreteCategory.isIso_iff_bijective]
    have hBC_k_surj : Function.Surjective (thomGysin hΦ hB hC hB₀ hC₀ k).hom := by
      rcases eq_or_lt_of_le hmlo with hEq | hLt
      · have hk : k = m₀ - 1 := by omega
        subst hk; exact (ModuleCat.epi_iff_surjective _).1 hBC_epi
      · exact ((ConcreteCategory.isIso_iff_bijective _).1
          (hBC_iso k (by omega) (by omega))).2
    exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (sgn • (nbhdTripleδ (X := Y) (A := A₀) (B := B₀) (C := C₀) k (k + 1) rfl).hom)
      (nbhdCohomologyRes (X := Y) Set.Subset.rfl hCB₀ (k + 1)).hom
      (nbhdCohomologyRes (X := Y) hBA₀ Set.Subset.rfl (k + 1)).hom
      (sgn • (nbhdTripleδ (X := Y) (A := A₀) (B := B₀) (C := C₀) (k + 1) (k + 2) rfl).hom)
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
      (exact_smul_left_rat hsgn (exact_of_shortComplex_rat
        (nbhdTriple_exact_outer hBA₀ hCB₀ k (k + 1) rfl)))
      (exact_of_shortComplex_rat (nbhdTriple_exact_total hBA₀ hCB₀ (k + 1)))
      (exact_smul_right_rat hsgn (exact_of_shortComplex_rat
        (nbhdTriple_exact_inner hBA₀ hCB₀ (k + 1) (k + 2) rfl)))
      (exact_of_shortComplex_rat
        (nbhdTriple_exact_outer hBA hCB (r + k) (r + (k + 1)) (by omega)))
      (exact_of_shortComplex_rat (nbhdTriple_exact_total hBA hCB (r + (k + 1))))
      (exact_of_shortComplex_rat
        (nbhdTriple_exact_inner hBA hCB (r + (k + 1)) (r + (k + 2)) (by omega)))
      hBC_k_surj ((ConcreteCategory.isIso_iff_bijective _).1 (hAB_iso (k + 1) hmlo (by omega)))
      ((ConcreteCategory.isIso_iff_bijective _).1 (hBC_iso (k + 1) hmlo hmhi))
      ((ConcreteCategory.isIso_iff_bijective _).1 (hAB_iso (k + 2) (by omega) (by omega))).1
  · let k := m₀ - 1
    have hk1 : k + 1 = m₀ := by omega
    rw [ModuleCat.epi_iff_surjective]
    exact LinearMap.surjective_of_surjective_of_surjective_of_injective
      (nbhdCohomologyRes (X := Y) Set.Subset.rfl hCB₀ k).hom
      (nbhdCohomologyRes (X := Y) hBA₀ Set.Subset.rfl k).hom
      (sgn • (nbhdTripleδ (X := Y) (A := A₀) (B := B₀) (C := C₀) k (k + 1) rfl).hom)
      (nbhdCohomologyRes (X := M) Set.Subset.rfl hCB (r + k)).hom
      (nbhdCohomologyRes (X := M) hBA Set.Subset.rfl (r + k)).hom
      (nbhdTripleδ (X := M) (A := A) (B := B) (C := C) (r + k) (r + (k + 1)) (by omega)).hom
      (thomGysin hΦ hA hB hA₀ hB₀ k).hom (thomGysin hΦ hA hC hA₀ hC₀ k).hom
      (thomGysin hΦ hB hC hB₀ hC₀ k).hom (thomGysin hΦ hA hB hA₀ hB₀ (k + 1)).hom
      (hcomm_out k) (hcomm_in k) (hcomm_δ k)
      (exact_smul_right_rat hsgn
        (exact_of_shortComplex_rat (nbhdTriple_exact_inner hBA₀ hCB₀ k (k + 1) rfl)))
      (exact_of_shortComplex_rat (nbhdTriple_exact_total hBA hCB (r + k)))
      (exact_of_shortComplex_rat
        (nbhdTriple_exact_inner hBA hCB (r + k) (r + (k + 1)) (by omega)))
      ((ModuleCat.epi_iff_surjective _).1 hAB_epi)
      ((ModuleCat.epi_iff_surjective _).1 hBC_epi)
      ((ConcreteCategory.isIso_iff_bijective _).1 (hAB_iso (k + 1) (by omega) (by omega))).1

end BoundedFiveLemma

end AlgebraicGeometry

end
