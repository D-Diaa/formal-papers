module

public import PaperLib.Topology.SurfaceMappingClass.PantsTwistMap

/-!
# Hexagon Realization of Surface-Group Automorphisms

This module completes the realization of surface-group isomorphisms and automorphisms via
collar-twisted right-angled hexagon tilings:

* **Full `TileRealization` (`PantsDecomposition.tileRealizationOfMap`)**: combines the
  gluing-compatible collar-twisted tile map (`PantsTwistMap`) with local star embedding across
  all three cases (interior, cuff via left/right `local_cuffStarSide_embed`, and seam-only via
  `pantsCollarTwist_seam_collapse` + `mkGlued_eq_of_refl_seam`).
* **Canonical source homeomorphism (`PantsDecomposition.sourceHomeomorph`)**: specializing to
  `φ = MulEquiv.refl Γ` and `Homeomorph.refl` yields the `Γ`-equivariant global homeomorphism
  `P.sourceHomeomorph : P.GluedSpace ≃ₜ ℍ` lifting `P.sourceMap`.
* **Equivariant homeomorphism realization**:
  - `PantsDecomposition.exists_equivariant_homeomorph_of_map`: realizes any isomorphism
    `φ : Γ ≃* Γ'` preserving hyperbolicity and `IsCCWInwardTriple`.
  - `PantsDecomposition.exists_equivariant_homeomorph_of_boundaryHomeomorph`: deduces
    `IsCCWInwardTriple` from an orientation-preserving boundary homeomorphism.
  - `exists_equivariant_homeomorph_of_pantsDecomposition`: realizes **every** automorphism
    `φ : MulAut Γ` of a discrete cocompact Fuchsian group admitting a `PantsDecomposition`,
    handling orientation-preserving automorphisms directly and orientation-reversing ones via
    `pslConjJSubgroup` and `imaginaryAxisReflection`.
-/

open scoped MatrixGroups UpperHalfPlane Topology Pointwise Real
open Matrix.SpecialLinearGroup Metric Set Filter

namespace TauCeti.UpperHalfPlane

public section

noncomputable section

private theorem fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> simp

namespace PantsDecomposition

variable {Γ Γ' : Subgroup PSL(2, ℝ)} {ι : Type*} [Fintype ι] [Nonempty ι]

/-! ### 1. Full Local Star Embedding and `TileRealization` -/

private theorem twistTileMap_local_star_embed (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2)))
    {Φ : ∀ p : ι, (P.hex p).carrier ≃ₜ ((P.map φ hhyp hccw).hex p).carrier}
    (hΦ : P.MatchesSides φ hhyp hccw Φ) {w : ℝ} (hw : (P.map φ hhyp hccw).IsCollarWidth w)
    (t : P.Tile) :
    ∃ r_inj : ℝ, 0 < r_inj ∧
      (∀ u₁ u₂ : P.Tile,
        P.tileIdx u₁ ∈ P.starTiles t → P.tileIdx u₂ ∈ P.starTiles t →
        dist (P.sourceMap u₁) (P.sourceMap t) ≤ r_inj →
        dist (P.sourceMap u₂) (P.sourceMap t) ≤ r_inj →
        P.twistRaw φ hhyp hccw Φ w u₁ = P.twistRaw φ hhyp hccw Φ w u₂ →
        P.mkGlued u₁ = P.mkGlued u₂) ∧
      (∀ r : ℝ, 0 < r → r ≤ r_inj →
        (P.twistRaw φ hhyp hccw Φ w ''
          {u : P.Tile | P.tileIdx u ∈ P.starTiles t ∧
            dist (P.sourceMap u) (P.sourceMap t) < r}) ∈
          𝓝 (P.twistRaw φ hhyp hccw Φ w t)) := by
  let P' := P.map φ hhyp hccw
  set α := P.cuffTwistShift φ hhyp hccw
  rcases t with ⟨γ, p, b, x⟩
  have htrich : (x : ℍ) ∈ interior (P.hex p).carrier ∨
      (∃ s : Fin 3, (x : ℍ) ∈ (P.hex p).side (cuffSide s)) ∨
      (∃ k : Fin 3, (x : ℍ) ∈ (P.hex p).side (seamSide k) ∧
        ¬ ∃ s : Fin 3, (x : ℍ) ∈ (P.hex p).side (cuffSide s)) := by
    by_cases hc : ∃ s : Fin 3, (x : ℍ) ∈ (P.hex p).side (cuffSide s)
    · exact Or.inr (Or.inl hc)
    · rcases mem_carrier_six_trichotomy (P.hex p) x.2 with hi | hcs | ⟨k, hss⟩
      · exact Or.inl hi
      · exact absurd hcs hc
      · exact Or.inr (Or.inr ⟨k, hss, hc⟩)
  rcases htrich with hint | ⟨s, hcs⟩ | ⟨k, hss, hnocuff⟩
  · -- Case 1: Interior point
    have hstar : P.starTiles ⟨γ, p, b, x⟩ = {(γ, p, b)} :=
      (P.starTiles_interior γ p b x hint).1
    have hΦint : (Φ p x : ℍ) ∈ interior (P'.hex p).carrier :=
      P.matching_mem_interior φ hhyp hccw hΦ p x hint
    let Ψ : ℍ ≃ₜ ℍ :=
      (if b then (geodesicReflection (P'.seam p)).toHomeomorph else Homeomorph.refl ℍ).trans
        ((P'.pantsCollarTwist w α p b).trans (Homeomorph.smul (φ γ : PSL(2, ℝ))))
    have hΨ_eq : ∀ x' : (P.hex p).carrier,
        P.twistRaw φ hhyp hccw Φ w ⟨γ, p, b, x'⟩ = Ψ (Φ p x' : ℍ) := fun x' ↦ by
      rw [P.twistRaw_def, P.twistTileMap_def]; dsimp only [Ψ]
      cases b <;> rfl
    refine ⟨1, one_pos, ?_, ?_⟩
    · intro u₁ u₂ hu₁ hu₂ _ _ heq
      rcases u₁ with ⟨γ₁, p₁, b₁, x₁⟩; rcases u₂ with ⟨γ₂, p₂, b₂, x₂⟩
      rw [hstar] at hu₁ hu₂
      simp only [tileIdx_mk, Set.mem_singleton_iff, Prod.mk.injEq] at hu₁ hu₂
      obtain ⟨hγ₁, hp₁, hb₁⟩ := hu₁; obtain ⟨hγ₂, hp₂, hb₂⟩ := hu₂
      subst p₁; subst b₁; subst p₂; subst b₂; subst γ₁; subst γ₂
      rw [hΨ_eq x₁, hΨ_eq x₂] at heq
      rw [(Φ p).injective (Subtype.ext (Ψ.injective heq))]
    · intro r hr _
      have hcont_inv : ContinuousAt (fun y : (P'.hex p).carrier ↦ ((Φ p).symm y : ℍ)) (Φ p x) :=
        (continuous_subtype_val.comp (Φ p).symm.continuous).continuousAt
      obtain ⟨ρ₁, hρ₁, hinv_ball⟩ := Metric.continuousAt_iff.1 hcont_inv r hr
      obtain ⟨ρ₂, hρ₂, hint_ball⟩ := Metric.isOpen_iff.1 isOpen_interior (Φ p x : ℍ) hΦint
      set ρ := min ρ₁ ρ₂
      have hρ : 0 < ρ := lt_min hρ₁ hρ₂
      have hopen_img : IsOpen (Ψ '' Metric.ball (Φ p x : ℍ) ρ) :=
        Ψ.isOpenMap _ Metric.isOpen_ball
      have hmem_img : P.twistRaw φ hhyp hccw Φ w ⟨γ, p, b, x⟩ ∈
          Ψ '' Metric.ball (Φ p x : ℍ) ρ := by
        rw [hΨ_eq x]; exact Set.mem_image_of_mem _ (Metric.mem_ball_self hρ)
      refine Filter.mem_of_superset (hopen_img.mem_nhds hmem_img) ?_
      rintro _ ⟨y, hy, rfl⟩
      have hy_car : y ∈ (P'.hex p).carrier :=
        interior_subset (hint_ball
          (Metric.mem_ball.2 (lt_of_lt_of_le (Metric.mem_ball.1 hy) (min_le_right _ _))))
      set xu : (P.hex p).carrier := (Φ p).symm ⟨y, hy_car⟩
      have hxu_dist : dist (xu : ℍ) (x : ℍ) < r := by
        have hd_sub : dist (⟨y, hy_car⟩ : (P'.hex p).carrier) (Φ p x) < ρ₁ := by
          rw [Subtype.dist_eq]; exact lt_of_lt_of_le (Metric.mem_ball.1 hy) (min_le_left _ _)
        simpa [xu] using hinv_ball hd_sub
      refine ⟨⟨γ, p, b, xu⟩, ⟨by rw [hstar]; exact P.tileIdx_mk _ _ _ _, ?_⟩, ?_⟩
      · rwa [P.dist_sourceMap_same_tile]
      · rw [hΨ_eq xu]; simp [xu]
  · -- Case 2: Cuff point
    obtain ⟨u₀, hz_L, hz_R, hstar⟩ := P.starTiles_cuff_union γ p b x s hcs
    set g₀ : Γ := γ * P.cuffBase p s b
    set p' := P.partner p s
    set s' := P.partnerSlot p s
    set u₀' : ℝ := P.cuffGlueShift p s - u₀
    obtain ⟨r_L, hr_L, hcol_L, hinj_L, hsurj_L⟩ :=
      P.local_cuffStarSide_embed φ hhyp hccw hΦ hw g₀ p s u₀
    obtain ⟨r_R, hr_R, hcol_R, hinj_R, hsurj_R⟩ :=
      P.local_cuffStarSide_embed φ hhyp hccw hΦ hw (g₀ * P.glueElt p s) p' s' u₀'
    set L' := (φ g₀ : PSL(2, ℝ)) * P'.axis p s
    set L'_R := (φ (g₀ * P.glueElt p s) : PSL(2, ℝ)) * P'.axis p' s'
    have hL'_R_eq : L'_R = L' * pslS *
        ((dilation (-(P'.cuffGlueShift p s)) : SL(2, ℝ)) : PSL(2, ℝ)) := by
      have hax := P'.glueElt_mul_axis_partner p s
      dsimp only [P'] at hax
      rw [P.map_partner φ hhyp hccw p s, P.map_partnerSlot φ hhyp hccw p s,
        P.map_glueElt φ hhyp hccw p s] at hax
      dsimp only [L'_R, L', P', p', s']
      rw [map_mul φ g₀ (P.glueElt p s), Subgroup.coe_mul, mul_assoc]
      simpa [mul_assoc] using congrArg ((φ g₀ : PSL(2, ℝ)) * ·) hax
    have hL'_R_lhp : leftHalfPlane L'_R = rightHalfPlane L' := by
      rw [hL'_R_eq, leftHalfPlane_mul_dilation, leftHalfPlane_mul_pslS]
    have hL'_R_cl : closure (leftHalfPlane L'_R) = closure (rightHalfPlane L') :=
      congrArg closure hL'_R_lhp
    have hL'_R_range : Set.range (geodesicLine L'_R) = Set.range (geodesicLine L') := by
      rw [hL'_R_eq, range_geodesicLine_mul_dilation, range_geodesicLine_mul_pslS]
    have hztgt_L : P.twistRaw φ hhyp hccw Φ w ⟨γ, p, b, x⟩ =
        (φ g₀ : PSL(2, ℝ)) • geodesicLine (P'.axis p s)
          (P.cuffAffine φ hhyp hccw p s u₀ + α p s) := by
      have hγ_eq : g₀ * (P.gen p s) ^ (0 : ℤ) * (P.cuffBase p s b)⁻¹ = γ := by
        dsimp only [g₀]; group
      have h1 := P.twistRaw_cuffSide φ hhyp hccw hΦ hw g₀ p s b 0 x hcs (by rwa [hγ_eq])
      rwa [hγ_eq] at h1
    have hztgt_R : (φ (g₀ * P.glueElt p s) : PSL(2, ℝ)) • geodesicLine (P'.axis p' s')
          (P.cuffAffine φ hhyp hccw p' s' u₀' + α p' s') =
        P.twistRaw φ hhyp hccw Φ w ⟨γ, p, b, x⟩ := by
      rw [hztgt_L, map_mul φ g₀ (P.glueElt p s), Subgroup.coe_mul, mul_smul]
      have hgl₀ := P'.glueElt_smul_geodesicLine_partner p s
        (P.cuffAffine φ hhyp hccw p' s' u₀' + α p' s')
      dsimp only [P'] at hgl₀
      rw [P.map_partner φ hhyp hccw p s, P.map_partnerSlot φ hhyp hccw p s,
        P.map_glueElt φ hhyp hccw p s] at hgl₀
      rw [show (φ (P.glueElt p s) : PSL(2, ℝ)) • geodesicLine (P'.axis p' s')
          (P.cuffAffine φ hhyp hccw p' s' u₀' + α p' s') =
          geodesicLine (P'.axis p s)
            (P'.cuffGlueShift p s - (P.cuffAffine φ hhyp hccw p' s' u₀' + α p' s')) from hgl₀,
        P.cuffAffine_add_cuffTwistShift_partner φ hhyp hccw p s u₀]
    set r_inj := min r_L r_R
    have hr_inj : 0 < r_inj := lt_min hr_L hr_R
    have hcross : ∀ u₁ u₂ : P.Tile,
        P.tileIdx u₁ ∈ P.cuffStarSide g₀ p s u₀ →
        P.tileIdx u₂ ∈ P.cuffStarSide (g₀ * P.glueElt p s) p' s' u₀' →
        dist (P.sourceMap u₁) (P.sourceMap ⟨γ, p, b, x⟩) ≤ r_inj →
        dist (P.sourceMap u₂) (P.sourceMap ⟨γ, p, b, x⟩) ≤ r_inj →
        P.twistRaw φ hhyp hccw Φ w u₁ = P.twistRaw φ hhyp hccw Φ w u₂ →
        P.mkGlued u₁ = P.mkGlued u₂ := by
      intro u₁ u₂ hu₁ hu₂ hd₁ hd₂ heq
      obtain ⟨_, hcl₁, hon₁⟩ := hcol_L u₁ hu₁ (by rw [← hz_L]; exact hd₁.trans (min_le_left _ _))
      obtain ⟨_, hcl₂, hon₂⟩ := hcol_R u₂ hu₂ (by rw [← hz_R]; exact hd₂.trans (min_le_right _ _))
      have hrg : P.twistRaw φ hhyp hccw Φ w u₁ ∈ Set.range (geodesicLine L') := by
        rw [← closure_leftHalfPlane_inter_closure_rightHalfPlane L']
        exact ⟨hcl₁, by rw [← hL'_R_cl, heq]; exact hcl₂⟩
      obtain ⟨n₁, b₁, hγ₁, hp₁, hb₁, hx₁⟩ := hon₁ hrg
      obtain ⟨n₂, b₂, hγ₂, hp₂, hb₂, hx₂⟩ := hon₂ (hL'_R_range.symm ▸ (heq ▸ hrg))
      rcases u₁ with ⟨g₁, p₁, bv₁, x₁⟩; rcases u₂ with ⟨g₂, p₂, bv₂, x₂⟩
      dsimp only at hγ₁ hp₁ hb₁ hx₁ hγ₂ hp₂ hb₂ hx₂ heq
      subst p₁; subst bv₁; subst p₂; subst bv₂; subst g₁; subst g₂
      have hw_of_side : ∀ (g_r : Γ) (q : ι) (sq : Fin 3) (n' : ℤ) (b' : Bool)
          (y : (P.hex q).carrier), (y : ℍ) ∈ (P.hex q).side (cuffSide sq) →
          ∃ w' : ℝ, P.sourceMap ⟨g_r * (P.gen q sq) ^ n' * (P.cuffBase q sq b')⁻¹, q, b', y⟩ =
            (g_r : PSL(2, ℝ)) • geodesicLine (P.axis q sq) w' := by
        intro g_r q sq n' b' y hy
        rw [P.side_cuffSide_eq_image q sq] at hy
        obtain ⟨v, _, hvy⟩ := hy
        cases b'
        · refine ⟨v + n' * translationLength (P.isHyperbolic q sq), ?_⟩
          rw [P.sourceMap_false]
          simp only [cuffBase_def, Bool.false_eq_true, and_false, ↓reduceIte, inv_one, mul_one,
            Subgroup.coe_mul, mul_smul, ← hvy, P.gen_zpow_smul_geodesicLine_axis]
        · refine ⟨(if sq = 1 then 2 * P.cuffOrigin q 1 - v
              else 2 * P.cuffOrigin q sq + translationLength (P.isHyperbolic q sq) - v) +
              n' * translationLength (P.isHyperbolic q sq), ?_⟩
          rw [P.sourceMap_true, Subgroup.coe_mul, Subgroup.coe_mul, mul_smul, mul_smul, ← hvy]
          have hcb : (((P.cuffBase q sq true)⁻¹ : Γ) : PSL(2, ℝ)) =
              ((P.cuffBase q sq true : PSL(2, ℝ)))⁻¹ := rfl
          rw [hcb, P.sourceMap_cuffSide_true q sq v, P.gen_zpow_smul_geodesicLine_axis]
      obtain ⟨w₁, hw₁⟩ := hw_of_side g₀ p s n₁ b₁ x₁ hx₁
      obtain ⟨w₂, hw₂⟩ := hw_of_side (g₀ * P.glueElt p s) p' s' n₂ b₂ x₂ hx₂
      have ht₁ := P.twistRaw_cuffSide φ hhyp hccw hΦ hw g₀ p s b₁ n₁ x₁ hx₁ hw₁
      have ht₂ := P.twistRaw_cuffSide φ hhyp hccw hΦ hw (g₀ * P.glueElt p s) p' s' b₂ n₂ x₂ hx₂ hw₂
      rw [ht₁, ht₂, map_mul φ g₀ (P.glueElt p s), Subgroup.coe_mul, mul_smul] at heq
      have hgl_eq : geodesicLine (P'.axis p s) (P.cuffAffine φ hhyp hccw p s w₁ + α p s) =
          geodesicLine (P'.axis p s)
            (P'.cuffGlueShift p s - (P.cuffAffine φ hhyp hccw p' s' w₂ + α p' s')) := by
        have hcancel := MulAction.injective (φ g₀ : PSL(2, ℝ)) heq
        have hgl₀ := P'.glueElt_smul_geodesicLine_partner p s
          (P.cuffAffine φ hhyp hccw p' s' w₂ + α p' s')
        dsimp only [P'] at hgl₀
        rw [P.map_partner φ hhyp hccw p s, P.map_partnerSlot φ hhyp hccw p s,
          P.map_glueElt φ hhyp hccw p s] at hgl₀
        rwa [hgl₀] at hcancel
      have hparam := (isometry_geodesicLine (P'.axis p s)).injective hgl_eq
      have hparam2 :=
        P.cuffAffine_add_cuffTwistShift_partner φ hhyp hccw p s (P.cuffGlueShift p s - w₂)
      rw [sub_sub_cancel] at hparam2
      have haff_eq : P.cuffAffine φ hhyp hccw p s w₁ =
          P.cuffAffine φ hhyp hccw p s (P.cuffGlueShift p s - w₂) := by linarith
      have hw12 : w₁ = P.cuffGlueShift p s - w₂ := by
        simp only [cuffAffine_def] at haff_eq
        have hslope : 0 < translationLength (P'.isHyperbolic p s) /
            translationLength (P.isHyperbolic p s) :=
          div_pos (translationLength_pos _) (translationLength_pos _)
        have hmul := mul_left_cancel₀ hslope.ne' (by linarith :
          (translationLength (P'.isHyperbolic p s) / translationLength (P.isHyperbolic p s)) *
            (w₁ - P.cuffOrigin p s) =
          (translationLength (P'.isHyperbolic p s) / translationLength (P.isHyperbolic p s)) *
            (P.cuffGlueShift p s - w₂ - P.cuffOrigin p s))
        linarith
      have hsm_eq : P.sourceMap ⟨g₀ * (P.gen p s) ^ n₁ * (P.cuffBase p s b₁)⁻¹, p, b₁, x₁⟩ =
          P.sourceMap ⟨g₀ * P.glueElt p s * (P.gen p' s') ^ n₂ * (P.cuffBase p' s' b₂)⁻¹,
            p', b₂, x₂⟩ := by
        have hg : ((g₀ * P.glueElt p s : Γ) : PSL(2, ℝ)) =
            (g₀ : PSL(2, ℝ)) * (P.glueElt p s : PSL(2, ℝ)) := rfl
        rw [hw₁, hw₂, hw12, hg, mul_smul, P.glueElt_smul_geodesicLine_partner p s]
      have hconj : (P.gen p s) ^ (-n₂) * P.glueElt p s = P.glueElt p s * (P.gen p' s') ^ n₂ := by
        have hpow : P.glueElt p s * (P.gen p' s') ^ n₂ * (P.glueElt p s)⁻¹ =
            (P.gen p s) ^ (-n₂) := by
          simpa [conj_zpow, inv_zpow'] using congrArg (· ^ n₂) (P.glueElt_conj_gen p s)
        calc (P.gen p s) ^ (-n₂) * P.glueElt p s
            = (P.glueElt p s * (P.gen p' s') ^ n₂ * (P.glueElt p s)⁻¹) * P.glueElt p s := by
              rw [hpow]
          _ = P.glueElt p s * (P.gen p' s') ^ n₂ := by group
      have hγ_cuff : g₀ * P.glueElt p s * (P.gen p' s') ^ n₂ * (P.cuffBase p' s' b₂)⁻¹ *
            P.cuffBase p' s' b₂ =
          g₀ * (P.gen p s) ^ n₁ * (P.cuffBase p s b₁)⁻¹ * P.cuffBase p s b₁ *
            (P.gen p s) ^ (-n₁ - n₂) * P.glueElt p s := by
        simp only [mul_assoc, inv_mul_cancel, mul_one]
        rw [← mul_assoc ((P.gen p s) ^ n₁), ← zpow_add,
          show n₁ + (-n₁ - n₂) = -n₂ by ring, ← mul_assoc _ (P.glueElt p s), hconj, mul_assoc]
      exact P.mkGlued_sound (TileStep.cuff _ _ p s b₁ b₂ x₁ x₂ hx₁ hx₂ (-n₁ - n₂) hγ_cuff hsm_eq)
    refine ⟨r_inj, hr_inj, ?_, ?_⟩
    · intro u₁ u₂ hu₁ hu₂ hd₁ hd₂ heq
      rw [hstar] at hu₁ hu₂
      rcases hu₁ with hu₁ | hu₁ <;> rcases hu₂ with hu₂ | hu₂
      · exact hinj_L u₁ u₂ hu₁ hu₂ (by rw [← hz_L]; exact hd₁.trans (min_le_left _ _))
          (by rw [← hz_L]; exact hd₂.trans (min_le_left _ _)) heq
      · exact hcross u₁ u₂ hu₁ hu₂ hd₁ hd₂ heq
      · exact (hcross u₂ u₁ hu₂ hu₁ hd₂ hd₁ heq.symm).symm
      · exact hinj_R u₁ u₂ hu₁ hu₂ (by rw [← hz_R]; exact hd₁.trans (min_le_right _ _))
          (by rw [← hz_R]; exact hd₂.trans (min_le_right _ _)) heq
    · intro r hr hrr
      obtain ⟨ε_L, hε_L, hsub_L⟩ := hsurj_L r hr (hrr.trans (min_le_left _ _))
      obtain ⟨ε_R, hε_R, hsub_R⟩ := hsurj_R r hr (hrr.trans (min_le_right _ _))
      set ε := min ε_L ε_R
      have hε : 0 < ε := lt_min hε_L hε_R
      refine Filter.mem_of_superset (Metric.ball_mem_nhds _ hε) fun w_pt hw_pt ↦ ?_
      have huniv : w_pt ∈ closure (leftHalfPlane L') ∪ closure (rightHalfPlane L') := by
        rw [closure_leftHalfPlane_union_closure_rightHalfPlane]; trivial
      rcases huniv with hL | hR
      · obtain ⟨u, ⟨huS, hud⟩, rfl⟩ := hsub_L
          ⟨by rw [← hztgt_L]; exact Metric.ball_subset_ball (min_le_left _ _) hw_pt, hL⟩
        exact ⟨u, ⟨by rw [hstar]; left; exact huS, by rwa [hz_L]⟩, rfl⟩
      · obtain ⟨u, ⟨huS, hud⟩, rfl⟩ := hsub_R
          ⟨by rw [hztgt_R]; exact Metric.ball_subset_ball (min_le_right _ _) hw_pt,
            by rwa [hL'_R_cl]⟩
        exact ⟨u, ⟨by rw [hstar]; right; exact huS, by rwa [hz_R]⟩, rfl⟩
  · -- Case 3: Seam-only point
    set γF : Γ := if b = false then γ else γ * (P.seamShift p k)⁻¹
    set γT : Γ := γF * P.seamShift p k
    have hstar : P.starTiles ⟨γ, p, b, x⟩ = {(γF, p, false), (γT, p, true)} :=
      (P.starTiles_seam_only γ p b x k hss hnocuff).1
    have hΦx_seam : (Φ p x : ℍ) ∈ (P'.hex p).side (seamSide k) :=
      (P.matching_mem_side_iff φ hhyp hccw hΦ p (seamSide k) x).2 hss
    have hΦx_only : ∀ j : Fin 6, j ≠ seamSide k → (Φ p x : ℍ) ∉ (P'.hex p).side j := by
      intro j hj hmem
      have hx_j := (P.matching_mem_side_iff φ hhyp hccw hΦ p j x).1 hmem
      have hne_cuff : ∀ s' : Fin 3, j ≠ cuffSide s' := fun s' heq ↦ hnocuff ⟨s', heq ▸ hx_j⟩
      have hother_seam : ∃ k' : Fin 3, j = seamSide k' ∧ k' ≠ k := by
        fin_cases j
        · exact absurd (by simp [cuffSide_def]) (hne_cuff 0)
        · exact ⟨0, by simp [seamSide_def], fun h ↦ hj (by subst h; simp [seamSide_def])⟩
        · exact absurd (by simp [cuffSide_def]) (hne_cuff 1)
        · exact ⟨1, by simp [seamSide_def], fun h ↦ hj (by subst h; simp [seamSide_def])⟩
        · exact absurd (by simp [cuffSide_def]) (hne_cuff 2)
        · exact ⟨2, by simp [seamSide_def], fun h ↦ hj (by subst h; simp [seamSide_def])⟩
      obtain ⟨k', rfl, hne⟩ := hother_seam
      have hdisj : Disjoint ((P.hex p).side (seamSide k)) ((P.hex p).side (seamSide k')) := by
        rcases fin3_cases k with rfl | rfl | rfl <;> rcases fin3_cases k' with rfl | rfl | rfl <;>
          simp only [seamSide_def]
        · exact absurd rfl hne.symm
        · exact disjoint_nonadjacent_side (P.hex p) (by decide) (by decide) (by decide)
        · exact disjoint_nonadjacent_side (P.hex p) (by decide) (by decide) (by decide)
        · exact disjoint_nonadjacent_side (P.hex p) (by decide) (by decide) (by decide)
        · exact absurd rfl hne.symm
        · exact disjoint_nonadjacent_side (P.hex p) (by decide) (by decide) (by decide)
        · exact disjoint_nonadjacent_side (P.hex p) (by decide) (by decide) (by decide)
        · exact disjoint_nonadjacent_side (P.hex p) (by decide) (by decide) (by decide)
        · exact absurd rfl hne.symm
      exact Set.disjoint_left.1 hdisj hss hx_j
    obtain ⟨W, hW_open, hW_mem, hW_sub⟩ :=
      (P'.hex p).exists_open_nhds_of_mem_side_only hΦx_seam hΦx_only
    set M' := geodesicBetween ((P'.hex p).vertex (seamSide k)) ((P'.hex p).vertex (seamSide k + 1))
    have hM'_range : Set.range (geodesicLine M') = Set.range (geodesicLine (P'.seamAxis p k)) :=
      P'.range_geodesicLine_seamSide p k
    have hM'_refl : geodesicReflection (P'.seamAxis p k) = geodesicReflection M' :=
      geodesicReflection_eq_of_range_eq hM'_range.symm
    have hΦx_fix : geodesicReflection M' (Φ p x : ℍ) = (Φ p x : ℍ) :=
      (geodesicReflection_apply_eq_self_iff M' _).2
        (hM'_range.symm ▸ P'.side_seamSide_subset_range p k hΦx_seam)
    let Ψ : ℍ ≃ₜ ℍ := (P'.seamLocalTwist w α p k).trans (Homeomorph.smul (φ γF : PSL(2, ℝ)))
    have hcont : ContinuousAt (fun x' : (P.hex p).carrier ↦ (Φ p x' : ℍ)) x :=
      (continuous_subtype_val.comp (Φ p).continuous).continuousAt
    obtain ⟨hw_pos, _, hw_seam⟩ := (P'.isCollarWidth_def w).1 hw
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont w hw_pos
    set r_inj := δ / 2
    have hr_inj : 0 < r_inj := half_pos hδ
    have hsm_F : P.sourceMap ⟨γF, p, false, x⟩ = P.sourceMap ⟨γ, p, b, x⟩ := by
      cases b
      · simp [γF]
      · have := P.sourceMap_eq_of_tileStep (P.tileStep_seam γF p k x hss)
        simpa [γF] using this
    have hsm_T : P.sourceMap ⟨γT, p, true, x⟩ = P.sourceMap ⟨γ, p, b, x⟩ := by
      rw [← P.sourceMap_eq_of_tileStep (P.tileStep_seam γF p k x hss)]; exact hsm_F
    have hcol : ∀ x' : (P.hex p).carrier, dist (x' : ℍ) (x : ℍ) ≤ r_inj →
        P.twistRaw φ hhyp hccw Φ w ⟨γF, p, false, x'⟩ = Ψ (Φ p x' : ℍ) ∧
        P.twistRaw φ hhyp hccw Φ w ⟨γT, p, true, x'⟩ = Ψ (geodesicReflection M' (Φ p x' : ℍ)) := by
      intro x' hx'
      have hdist_Φ : dist (Φ p x' : ℍ) (Φ p x : ℍ) < w :=
        hball (by change dist (x' : ℍ) (x : ℍ) < δ; dsimp only [r_inj] at hx'; linarith)
      have hinf : w ≤ Metric.infDist (Φ p x' : ℍ)
          (Set.range (geodesicLine (P'.axis p (oppCuff k)))) := by
        have h2w := hw_seam p k (Φ p x : ℍ) hΦx_seam
        have hlip := Metric.infDist_le_infDist_add_dist (x := (Φ p x : ℍ)) (y := (Φ p x' : ℍ))
          (s := Set.range (geodesicLine (P'.axis p (oppCuff k))))
        rw [dist_comm] at hlip
        linarith
      obtain ⟨hF, hT⟩ := P'.pantsCollarTwist_seam_collapse hw α p k hinf
      constructor
      · rw [P.twistRaw_def, P.twistTileMap_def]; dsimp only [Ψ]
        simp only [Bool.false_eq_true, ↓reduceIte, Homeomorph.trans_apply, Homeomorph.smul_apply]
        rw [hF]
      · rw [P.twistRaw_def, P.twistTileMap_def]; dsimp only [Ψ, γT]
        simp only [↓reduceIte, map_mul, Subgroup.coe_mul, mul_smul, Homeomorph.trans_apply,
          Homeomorph.smul_apply, ← P.map_seamShift φ hhyp hccw]
        rw [hT, hM'_refl]
    have hraw_t : P.twistRaw φ hhyp hccw Φ w ⟨γ, p, b, x⟩ = Ψ (Φ p x : ℍ) := by
      cases b
      · simpa [γF] using (hcol x (by simp [hr_inj.le])).1
      · simpa [γT, γF, hΦx_fix] using (hcol x (by simp [hr_inj.le])).2
    refine ⟨r_inj, hr_inj, ?_, ?_⟩
    · intro u₁ u₂ hu₁ hu₂ hd₁ hd₂ heq
      rcases u₁ with ⟨g₁, p₁, b₁, x₁⟩; rcases u₂ with ⟨g₂, p₂, b₂, x₂⟩
      rw [hstar] at hu₁ hu₂
      simp only [tileIdx_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hu₁ hu₂
      rcases hu₁ with ⟨h1g, h1p, h1b⟩ | ⟨h1g, h1p, h1b⟩ <;>
      rcases hu₂ with ⟨h2g, h2p, h2b⟩ | ⟨h2g, h2p, h2b⟩ <;>
      (subst p₁; subst b₁; subst p₂; subst b₂; subst g₁; subst g₂)
      · have h1 := (hcol x₁ (by rwa [← P.dist_sourceMap_same_tile γF p false x₁ x, hsm_F])).1
        have h2 := (hcol x₂ (by rwa [← P.dist_sourceMap_same_tile γF p false x₂ x, hsm_F])).1
        rw [h1, h2] at heq
        rw [(Φ p).injective (Subtype.ext (Ψ.injective heq))]
      · have h1 := (hcol x₁ (by rwa [← P.dist_sourceMap_same_tile γF p false x₁ x, hsm_F])).1
        have h2 := (hcol x₂ (by rwa [← P.dist_sourceMap_same_tile γT p true x₂ x, hsm_T])).2
        rw [h1, h2] at heq
        exact P.mkGlued_eq_of_refl_seam φ hhyp hccw hΦ γF p k x₁ x₂ (Ψ.injective heq)
      · have h1 := (hcol x₁ (by rwa [← P.dist_sourceMap_same_tile γT p true x₁ x, hsm_T])).2
        have h2 := (hcol x₂ (by rwa [← P.dist_sourceMap_same_tile γF p false x₂ x, hsm_F])).1
        rw [h1, h2] at heq
        exact (P.mkGlued_eq_of_refl_seam φ hhyp hccw hΦ γF p k x₂ x₁ (Ψ.injective heq.symm)).symm
      · have h1 := (hcol x₁ (by rwa [← P.dist_sourceMap_same_tile γT p true x₁ x, hsm_T])).2
        have h2 := (hcol x₂ (by rwa [← P.dist_sourceMap_same_tile γT p true x₂ x, hsm_T])).2
        rw [h1, h2] at heq
        rw [(Φ p).injective (Subtype.ext ((geodesicReflection M').injective (Ψ.injective heq)))]
    · intro r hr hrr
      have hcont_inv : ContinuousAt (fun y : (P'.hex p).carrier ↦ ((Φ p).symm y : ℍ)) (Φ p x) :=
        (continuous_subtype_val.comp (Φ p).symm.continuous).continuousAt
      obtain ⟨ρ₁, hρ₁, hinv_ball⟩ := Metric.continuousAt_iff.1 hcont_inv r hr
      have hW'_open : IsOpen (W ∩ (geodesicReflection M') ⁻¹' W) :=
        hW_open.inter (hW_open.preimage (geodesicReflection M').continuous)
      have hW'_mem : (Φ p x : ℍ) ∈ W ∩ (geodesicReflection M') ⁻¹' W :=
        ⟨hW_mem, by simpa [hΦx_fix] using hW_mem⟩
      obtain ⟨ρ₂, hρ₂, hW'_ball⟩ := Metric.isOpen_iff.1 hW'_open (Φ p x : ℍ) hW'_mem
      set ρ := min ρ₁ ρ₂
      have hρ : 0 < ρ := lt_min hρ₁ hρ₂
      have hopen_img : IsOpen (Ψ '' Metric.ball (Φ p x : ℍ) ρ) :=
        Ψ.isOpenMap _ Metric.isOpen_ball
      have hmem_img : P.twistRaw φ hhyp hccw Φ w ⟨γ, p, b, x⟩ ∈
          Ψ '' Metric.ball (Φ p x : ℍ) ρ := by
        rw [hraw_t]; exact Set.mem_image_of_mem _ (Metric.mem_ball_self hρ)
      refine Filter.mem_of_superset (hopen_img.mem_nhds hmem_img) ?_
      rintro _ ⟨y, hy, rfl⟩
      have hy_W' := hW'_ball
        (Metric.mem_ball.2 (lt_of_lt_of_le (Metric.mem_ball.1 hy) (min_le_right _ _)))
      have huniv : y ∈ closure (leftHalfPlane M') ∪ closure (rightHalfPlane M') := by
        rw [closure_leftHalfPlane_union_closure_rightHalfPlane]; trivial
      rcases huniv with hyM | hyR
      · have hy_car : y ∈ (P'.hex p).carrier := hW_sub ⟨hy_W'.1, hyM⟩
        set xu : (P.hex p).carrier := (Φ p).symm ⟨y, hy_car⟩
        have hxu_dist : dist (xu : ℍ) (x : ℍ) < r := by
          have hd_sub : dist (⟨y, hy_car⟩ : (P'.hex p).carrier) (Φ p x) < ρ₁ := by
            rw [Subtype.dist_eq]; exact lt_of_lt_of_le hy (min_le_left _ _)
          simpa [xu] using hinv_ball hd_sub
        refine ⟨⟨γF, p, false, xu⟩, ⟨by rw [hstar]; left; exact P.tileIdx_mk _ _ _ _, ?_⟩, ?_⟩
        · rwa [← hsm_F, P.dist_sourceMap_same_tile]
        · rw [(hcol xu (hxu_dist.le.trans hrr)).1]; simp [xu]
      · set y' := geodesicReflection M' y
        have hy'_dist : dist y' (Φ p x : ℍ) < ρ := by
          have : dist y' (Φ p x : ℍ) = dist y (Φ p x : ℍ) := by
            conv_lhs => rw [← hΦx_fix]
            exact (geodesicReflection M').dist_eq y (Φ p x : ℍ)
          rwa [this]
        have hy'_M : y' ∈ closure (leftHalfPlane M') :=
          (refl_mem_closure_leftHalfPlane_iff M' y).2 hyR
        have hy'_car : y' ∈ (P'.hex p).carrier := hW_sub ⟨hy_W'.2, hy'_M⟩
        set xu : (P.hex p).carrier := (Φ p).symm ⟨y', hy'_car⟩
        have hxu_dist : dist (xu : ℍ) (x : ℍ) < r := by
          have hd_sub : dist (⟨y', hy'_car⟩ : (P'.hex p).carrier) (Φ p x) < ρ₁ := by
            rw [Subtype.dist_eq]; exact lt_of_lt_of_le hy'_dist (min_le_left _ _)
          simpa [xu] using hinv_ball hd_sub
        refine ⟨⟨γT, p, true, xu⟩,
          ⟨by rw [hstar]; right; exact Set.mem_singleton_iff.2 (P.tileIdx_mk _ _ _ _), ?_⟩, ?_⟩
        · rwa [← hsm_T, P.dist_sourceMap_same_tile]
        · rw [(hcol xu (hxu_dist.le.trans hrr)).2]
          simp [xu, y', geodesicReflection_geodesicReflection]

/-- Collar-twisted `TileRealization P φ` built from any side-matching family `Φ` and uniform
collar width `w`. -/
def tileRealizationOfMap (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2)))
    (Φ : ∀ p : ι, (P.hex p).carrier ≃ₜ ((P.map φ hhyp hccw).hex p).carrier)
    (hΦ : P.MatchesSides φ hhyp hccw Φ) {w : ℝ} (hw : (P.map φ hhyp hccw).IsCollarWidth w) :
    TileRealization P φ where
  tileMap := P.twistTileMap φ hhyp hccw Φ w
  continuous_tileMap := P.continuous_twistTileMap φ hhyp hccw Φ w
  respects_tileStep {t₁ t₂} h := by
    simpa only [P.twistRaw_def] using P.twistRaw_respects_tileStep φ hhyp hccw hΦ hw h
  local_star_embed t := by
    simpa only [P.twistRaw_def] using P.twistTileMap_local_star_embed φ hhyp hccw hΦ hw t

/-! ### 2. Canonical Source Homeomorphism and Global Equivariant Realization -/

private def reflHexHomeo (P : PantsDecomposition Γ ι) (p : ι) :
    (P.hex p).carrier ≃ₜ ((P.map (MulEquiv.refl Γ) P.isHyperbolic P.isCCW).hex p).carrier :=
  (Homeomorph.refl (P.hex p).carrier).trans
    (P.map_refl.symm ▸ Homeomorph.refl (P.hex p).carrier)

private theorem reflHexHomeo_val (P : PantsDecomposition Γ ι) (p : ι) (x : (P.hex p).carrier) :
    (P.reflHexHomeo p x : ℍ) = (x : ℍ) := by
  have haux : ∀ (Q : PantsDecomposition Γ ι) (hQ : P = Q) (y : (P.hex p).carrier),
      ((hQ ▸ Homeomorph.refl (P.hex p).carrier : (P.hex p).carrier ≃ₜ (Q.hex p).carrier) y : ℍ) =
        (y : ℍ) := by
    rintro _ rfl _; rfl
  exact haux _ P.map_refl.symm x

private theorem reflHexHomeo_matchesSides (P : PantsDecomposition Γ ι) :
    P.MatchesSides (MulEquiv.refl Γ) P.isHyperbolic P.isCCW P.reflHexHomeo := by
  rw [P.matchesSides_def (MulEquiv.refl Γ) P.isHyperbolic P.isCCW P.reflHexHomeo]
  intro p i t _ z w hz
  dsimp only [z, w]
  rw [P.reflHexHomeo_val, P.map_refl]

/-- Canonical identity `TileRealization P (MulEquiv.refl Γ)` whose projection is `P.sourceMap`. -/
def sourceRealization (P : PantsDecomposition Γ ι) : TileRealization P (MulEquiv.refl Γ) :=
  let hw := (P.map (MulEquiv.refl Γ) P.isHyperbolic P.isCCW).exists_uniform_collarWidth
  P.tileRealizationOfMap (MulEquiv.refl Γ) P.isHyperbolic P.isCCW
    P.reflHexHomeo P.reflHexHomeo_matchesSides hw.choose_spec

/-- On every tile `t : P.Tile`, `P.sourceRealization.rawMap t` coincides with `P.sourceMap t`. -/
theorem sourceRealization_rawMap (P : PantsDecomposition Γ ι) (t : P.Tile) :
    P.sourceRealization.rawMap t = P.sourceMap t := by
  rcases t with ⟨γ, p, b, x⟩
  have hPeq : P.map (MulEquiv.refl Γ) P.isHyperbolic P.isCCW = P := P.map_refl
  have hα : ∀ p' s', P.cuffTwistShift (MulEquiv.refl Γ) P.isHyperbolic P.isCCW p' s' = 0 := by
    intro p' s'
    have hτ : translationLength (P.isHyperbolic p' s') ≠ 0 :=
      (translationLength_pos (P.isHyperbolic p' s')).ne'
    rw [P.cuffTwistShift_def (MulEquiv.refl Γ) P.isHyperbolic P.isCCW p' s']
    simp only [hPeq, div_self hτ, one_mul, sub_self, zero_div]
  have htw : ∀ w' z, (P.map (MulEquiv.refl Γ) P.isHyperbolic P.isCCW).pantsCollarTwist w'
      (P.cuffTwistShift (MulEquiv.refl Γ) P.isHyperbolic P.isCCW) p b z = z := fun w' z ↦ by
    simp [pantsCollarTwist_def, cuffTwist_def, hα]
  rw [TileRealization.rawMap_mk]
  change (γ : PSL(2, ℝ)) • P.twistTileMap (MulEquiv.refl Γ) P.isHyperbolic P.isCCW
      P.reflHexHomeo _ p b x = P.sourceMap ⟨γ, p, b, x⟩
  rw [P.twistTileMap_def (MulEquiv.refl Γ) P.isHyperbolic P.isCCW P.reflHexHomeo, htw,
    P.reflHexHomeo_val]
  cases b
  · simp [P.sourceMap_false]
  · simp [P.sourceMap_true, hPeq]

/-- **Source homeomorphism**: for any `PantsDecomposition Γ ι` with discrete `Γ`, the canonical
quotient map `P.GluedSpace → ℍ` lifting `P.sourceMap` is a `Γ`-equivariant global homeomorphism. -/
def sourceHomeomorph (P : PantsDecomposition Γ ι) [DiscreteTopology Γ] : P.GluedSpace ≃ₜ ℍ :=
  P.sourceRealization.homeomorph

/-- `P.sourceHomeomorph` lifts `P.sourceMap`. -/
@[simp]
theorem sourceHomeomorph_mkGlued (P : PantsDecomposition Γ ι) [DiscreteTopology Γ] (t : P.Tile) :
    P.sourceHomeomorph (P.mkGlued t) = P.sourceMap t := by
  rw [sourceHomeomorph, TileRealization.homeomorph_apply, TileRealization.proj_mk,
    P.sourceRealization_rawMap]

/-- `P.sourceHomeomorph` is `Γ`-equivariant. -/
theorem sourceHomeomorph_gluedSmul (P : PantsDecomposition Γ ι) [DiscreteTopology Γ]
    (g : Γ) (q : P.GluedSpace) :
    P.sourceHomeomorph (P.gluedSmul g q) = (g : PSL(2, ℝ)) • P.sourceHomeomorph q :=
  P.sourceRealization.homeomorph_gluedSmul g q

/-- **Equivariant homeomorphism from a matching `PantsDecomposition.map`**: if `φ : Γ ≃* Γ'`
between discrete subgroups carries the cuff generators of `P` to hyperbolic elements whose axes
form counterclockwise inward triples, then `φ` is realized by a `φ`-equivariant global
homeomorphism `ℍ ≃ₜ ℍ`. -/
theorem exists_equivariant_homeomorph_of_map [DiscreteTopology Γ] [DiscreteTopology Γ']
    (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2))) :
    ∃ f : ℍ ≃ₜ ℍ, ∀ (γ : Γ) (z : ℍ), f ((γ : PSL(2, ℝ)) • z) = (φ γ : PSL(2, ℝ)) • f z := by
  let P' := P.map φ hhyp hccw
  have hΦ_ex : ∀ p : ι, ∃ Φ : (P.hex p).carrier ≃ₜ (P'.hex p).carrier,
      ∀ (i : Fin 6) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
        let z := geodesicLine (geodesicBetween ((P.hex p).vertex i) ((P.hex p).vertex (i + 1)))
          (t * dist ((P.hex p).vertex i) ((P.hex p).vertex (i + 1)))
        let w := geodesicLine (geodesicBetween ((P'.hex p).vertex i) ((P'.hex p).vertex (i + 1)))
          (t * dist ((P'.hex p).vertex i) ((P'.hex p).vertex (i + 1)))
        ∀ hz : z ∈ (P.hex p).carrier, (Φ ⟨z, hz⟩ : ℍ) = w := fun p ↦ by
    obtain ⟨Φ, _, hside⟩ :=
      CompactConvexPolygon.exists_homeomorph_matching_sides (P.hex p) (P'.hex p)
    exact ⟨Φ, hside⟩
  obtain ⟨w, hw⟩ := P'.exists_uniform_collarWidth
  have hΦ_match : P.MatchesSides φ hhyp hccw (fun p ↦ (hΦ_ex p).choose) := by
    rw [P.matchesSides_def]; exact fun p ↦ (hΦ_ex p).choose_spec
  let R : TileRealization P φ :=
    P.tileRealizationOfMap φ hhyp hccw (fun p ↦ (hΦ_ex p).choose) hΦ_match hw
  refine ⟨P.sourceHomeomorph.symm.trans R.homeomorph, fun γ z ↦ ?_⟩
  simp only [Homeomorph.trans_apply]
  have hsymm : P.sourceHomeomorph.symm ((γ : PSL(2, ℝ)) • z) =
      P.gluedSmul γ (P.sourceHomeomorph.symm z) := by
    apply P.sourceHomeomorph.injective
    rw [Homeomorph.apply_symm_apply, P.sourceHomeomorph_gluedSmul, Homeomorph.apply_symm_apply]
  rw [hsymm, R.homeomorph_gluedSmul]

/-- **Orientation-preserving boundary realization**: if an isomorphism `φ : Γ ≃* Γ'` between
discrete subgroups preserves hyperbolicity on the cuff generators of `P` and admits an
orientation-preserving boundary homeomorphism `F : OnePoint ℝ ≃ₜ OnePoint ℝ` carrying their
repelling and attracting fixed points, then `φ` is realized by a `φ`-equivariant homeomorphism
`ℍ ≃ₜ ℍ`. -/
theorem exists_equivariant_homeomorph_of_boundaryHomeomorph [DiscreteTopology Γ]
    [DiscreteTopology Γ'] (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    {F : OnePoint ℝ ≃ₜ OnePoint ℝ} (hF : IsOrientationPreservingBoundary F)
    (hrep : ∀ p s, repellingFixedPoint (hhyp p s) = F (repellingFixedPoint (P.isHyperbolic p s)))
    (hatt : ∀ p s,
      attractingFixedPoint (hhyp p s) = F (attractingFixedPoint (P.isHyperbolic p s))) :
    ∃ f : ℍ ≃ₜ ℍ, ∀ (γ : Γ) (z : ℍ), f ((γ : PSL(2, ℝ)) • z) = (φ γ : PSL(2, ℝ)) • f z := by
  refine P.exists_equivariant_homeomorph_of_map φ hhyp fun p ↦ ?_
  refine isCCWInwardTriple_of_boundaryHomeomorph hF (P.isCCW p) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hyperbolicAxis_smul_zero, hyperbolicAxis_smul_zero]; exact hrep p 0
  · rw [hyperbolicAxis_smul_infty, hyperbolicAxis_smul_infty]; exact hatt p 0
  · rw [hyperbolicAxis_smul_zero, hyperbolicAxis_smul_zero]; exact hrep p 1
  · rw [hyperbolicAxis_smul_infty, hyperbolicAxis_smul_infty]; exact hatt p 1
  · rw [hyperbolicAxis_smul_zero, hyperbolicAxis_smul_zero]; exact hrep p 2
  · rw [hyperbolicAxis_smul_infty, hyperbolicAxis_smul_infty]; exact hatt p 2

end PantsDecomposition

private theorem isHyperbolic_pslConjJ {g : PSL(2, ℝ)} (hg : IsHyperbolic g) :
    IsHyperbolic (pslConjJ g) := by
  have hconj := eq_conj_dilation_translationLength hg
  refine (isHyperbolic_def _).2 ⟨pslConjJ (hyperbolicAxis hg), translationLength hg,
    translationLength_pos hg, ?_⟩
  have := congrArg pslConjJ hconj
  simpa [map_mul, map_inv, pslConjJ_dilation] using this

private theorem repellingFixedPoint_pslConjJ {g : PSL(2, ℝ)} (hg : IsHyperbolic g) :
    repellingFixedPoint (isHyperbolic_pslConjJ hg) = UpperHalfPlane.J • repellingFixedPoint hg := by
  have hconj : pslConjJ g = pslConjJ (hyperbolicAxis hg) *
      ((dilation (translationLength hg) : SL(2, ℝ)) : PSL(2, ℝ)) *
      (pslConjJ (hyperbolicAxis hg))⁻¹ := by
    have := congrArg pslConjJ (eq_conj_dilation_translationLength hg)
    simpa [map_mul, map_inv, pslConjJ_dilation] using this
  rw [repellingFixedPoint_eq_of_conj_dilation (translationLength_pos hg) hconj
      (isHyperbolic_pslConjJ hg), ← hyperbolicAxis_smul_zero hg]
  have h0 : (↑(0 : ℝ) : OnePoint ℝ) = UpperHalfPlane.J • (↑(0 : ℝ) : OnePoint ℝ) := by
    rw [J_smul_coe, neg_zero]
  conv_lhs => rw [h0]
  exact (J_smul_smul_onePoint (hyperbolicAxis hg) (↑(0 : ℝ) : OnePoint ℝ)).symm

private theorem attractingFixedPoint_pslConjJ {g : PSL(2, ℝ)} (hg : IsHyperbolic g) :
    attractingFixedPoint (isHyperbolic_pslConjJ hg) =
      UpperHalfPlane.J • attractingFixedPoint hg := by
  have hconj : pslConjJ g = pslConjJ (hyperbolicAxis hg) *
      ((dilation (translationLength hg) : SL(2, ℝ)) : PSL(2, ℝ)) *
      (pslConjJ (hyperbolicAxis hg))⁻¹ := by
    have := congrArg pslConjJ (eq_conj_dilation_translationLength hg)
    simpa [map_mul, map_inv, pslConjJ_dilation] using this
  rw [attractingFixedPoint_eq_of_conj_dilation (translationLength_pos hg) hconj
      (isHyperbolic_pslConjJ hg), ← hyperbolicAxis_smul_infty hg]
  conv_lhs => rw [← J_smul_infty]
  exact (J_smul_smul_onePoint (hyperbolicAxis hg) OnePoint.infty).symm

/-- **Geometric realization of surface-group automorphisms via pants decompositions**:
every automorphism `φ : MulAut Γ` of a discrete cocompact Fuchsian group `Γ ≤ PSL(2, ℝ)` admitting
a `PantsDecomposition Γ ι` is realized by a `φ`-equivariant global homeomorphism `f : ℍ ≃ₜ ℍ`,
handling both orientation-preserving and orientation-reversing boundary actions. -/
theorem exists_equivariant_homeomorph_of_pantsDecomposition {Γ : Subgroup PSL(2, ℝ)}
    [DiscreteTopology Γ] [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)]
    {ι : Type*} [Fintype ι] [Nonempty ι] (P : PantsDecomposition Γ ι) (φ : MulAut Γ) :
    ∃ f : ℍ ≃ₜ ℍ, ∀ (γ : Γ) (z : ℍ), f ((γ : PSL(2, ℝ)) • z) = (φ γ : PSL(2, ℝ)) • f z := by
  set F : OnePoint ℝ ≃ₜ OnePoint ℝ := boundaryHomeomorph Γ φ
  have hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)) := fun p s ↦
    isHyperbolic_map_of_cocompact Γ φ (P.isHyperbolic p s)
  by_cases hF : IsOrientationPreservingBoundary F
  · exact P.exists_equivariant_homeomorph_of_boundaryHomeomorph φ hhyp hF
      (fun p s ↦ (boundaryHomeomorph_repellingFixedPoint Γ φ (P.isHyperbolic p s) (hhyp p s)).symm)
      (fun p s ↦ (boundaryHomeomorph_attractingFixedPoint Γ φ (P.isHyperbolic p s) (hhyp p s)).symm)
  · have hdisc' : DiscreteTopology (pslConjJSubgroup Γ) := discreteTopology_pslConjJSubgroup Γ
    let φ' : Γ ≃* pslConjJSubgroup Γ := φ.trans (pslConjJSubgroupEquiv Γ)
    have hφ'_coe : ∀ γ : Γ, ((φ' γ : pslConjJSubgroup Γ) : PSL(2, ℝ)) =
        pslConjJ (φ γ : PSL(2, ℝ)) := fun γ ↦ coe_pslConjJSubgroupEquiv Γ (φ γ)
    let F' : OnePoint ℝ ≃ₜ OnePoint ℝ := F.trans jOnePointHomeomorph
    have hF_neg : Homeomorph.circleOrientationHom (boundaryToCircle F) = -1 := by
      rw [isOrientationPreservingBoundary_def] at hF
      rcases Int.units_eq_one_or (Homeomorph.circleOrientationHom (boundaryToCircle F)) with h | h
      · exact absurd h hF
      · exact h
    have hF' : IsOrientationPreservingBoundary F' := by
      rw [isOrientationPreservingBoundary_def,
        show boundaryToCircle F' =
            (boundaryToCircle F).trans (boundaryToCircle jOnePointHomeomorph) by
          ext u; simp [boundaryToCircle_def, F'],
        Homeomorph.circleOrientationHom_trans, hF_neg,
        circleOrientationHom_boundaryToCircle_jOnePoint]
      decide
    have hhyp' : ∀ p s, IsHyperbolic ((φ' (P.gen p s) : pslConjJSubgroup Γ) : PSL(2, ℝ)) :=
      fun p s ↦ by
        rw [hφ'_coe]
        exact isHyperbolic_pslConjJ (hhyp p s)
    have hrep' : ∀ p s,
        repellingFixedPoint (hhyp' p s) = F' (repellingFixedPoint (P.isHyperbolic p s)) := by
      intro p s
      have heq : repellingFixedPoint (hhyp' p s) =
          repellingFixedPoint (isHyperbolic_pslConjJ (hhyp p s)) := by
        congr 1; exact hφ'_coe (P.gen p s)
      rw [heq, repellingFixedPoint_pslConjJ (hhyp p s)]
      simp only [F', Homeomorph.trans_apply, jOnePointHomeomorph_apply]
      rw [boundaryHomeomorph_repellingFixedPoint Γ φ (P.isHyperbolic p s) (hhyp p s)]
    have hatt' : ∀ p s,
        attractingFixedPoint (hhyp' p s) = F' (attractingFixedPoint (P.isHyperbolic p s)) := by
      intro p s
      have heq : attractingFixedPoint (hhyp' p s) =
          attractingFixedPoint (isHyperbolic_pslConjJ (hhyp p s)) := by
        congr 1; exact hφ'_coe (P.gen p s)
      rw [heq, attractingFixedPoint_pslConjJ (hhyp p s)]
      simp only [F', Homeomorph.trans_apply, jOnePointHomeomorph_apply]
      rw [boundaryHomeomorph_attractingFixedPoint Γ φ (P.isHyperbolic p s) (hhyp p s)]
    obtain ⟨f', hf'⟩ := @PantsDecomposition.exists_equivariant_homeomorph_of_boundaryHomeomorph
      Γ (pslConjJSubgroup Γ) ι _ _ _ hdisc' P φ' hhyp' F' hF' hrep' hatt'
    refine ⟨f'.trans imaginaryAxisReflection.toHomeomorph, fun γ z ↦ ?_⟩
    simp only [Homeomorph.trans_apply, IsometryEquiv.coe_toHomeomorph]
    rw [hf' γ z, imaginaryAxisReflection_apply, imaginaryAxisReflection_apply, hφ'_coe γ,
      J_smul_smul, pslConjJ_pslConjJ]

end

end

end TauCeti.UpperHalfPlane
