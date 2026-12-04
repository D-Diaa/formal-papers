/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.SurfaceMappingClass.DeckMappingClass
public import PaperLib.Topology.SurfaceMappingClass.EquivariantIsotopy
import PaperLib.Topology.SurfaceMappingClass.CuffSystem
import PaperLib.Topology.SurfaceMappingClass.HyperbolicPants
import PaperLib.Topology.SurfaceMappingClass.PantsExtension

/-!
# Genus `g ≥ 2` Equivariant Baer Isotopy Theorem and Mapping-Class Injectivity

This module assembles the full genus `g ≥ 2` injectivity pillar of the Dehn--Nielsen--Baer theorem
for the closed oriented hyperbolic surface `HyperbolicSurface hg`:

1. **Standard cuff-axis coverage**: every pants boundary generator
   `(standardPantsDecomposition hg).gen p s` is conjugate in `hyperbolicSurfaceGroup hg` to
   `standardCuff hg k` or `(standardCuff hg k)⁻¹`, so fixing all `Γ_g`-translates of the `3g - 3`
   standard cuff axes fixes `P.allCuffAxes`.
2. **Pantswise pasting**: any `Γ_g`-equivariant homeomorphism `f₁ : ℍ ≃ₜ ℍ` fixing `P.allCuffAxes`
   restricts on each pants universal cover `P.pantsCover p` to a `P.pantsSubgroup p`-equivariant
   homeomorphism `f_p : ℍ ≃ₜ ℍ` fixing `(interior (P.pantsCover p))ᶜ` pointwise, hence admits a
   relative `P.pantsSubgroup p`-equivariant ambient isotopy by `PantsExtension`.
3. **Equivariant Baer Isotopy Theorem** (`isEquivariantlyIsotopicToId_hyperbolicSurface`):
   composing the cuff-system straightening isotopy from `CuffSystem` with the glued pantswise
   isotopy from `PantsCuffGeometry.isEquivariantlyIsotopicToId_of_pants_isotopies` yields a
   `Γ_g`-equivariant ambient isotopy from `id` to any `Γ_g`-equivariant homeomorphism `fLift`.
4. **Mapping-Class Injectivity** (`injective_toOutFundamentalGroup_hyperbolicSurface`):
   deduces injectivity of `Homeomorph.MappingClassGroup.toOutFundamentalGroup` for
   `HyperbolicSurface hg` (`g ≥ 2`).
-/

public section

noncomputable section

open scoped Real MatrixGroups Topology unitInterval Pointwise
open Set Topology UpperHalfPlane TauCeti.UpperHalfPlane

namespace TauCeti.UpperHalfPlane

/-- Every `rawPantsElem hg j s` is conjugate in `hyperbolicSurfaceGroup hg` to `standardCuff hg k`
or its inverse for some `k : Fin (3 * g - 3)`. -/
private lemma rawPantsElem_conj_standardCuff {g : ℕ} (hg : 2 ≤ g)
    (j : Fin (2 * g - 2)) (s : Fin 3) :
    ∃ (k : Fin (3 * g - 3)) (c : hyperbolicSurfaceGroup hg),
      rawPantsElem hg j s = c * standardCuff hg k * c⁻¹ ∨
      rawPantsElem hg j s = c * (standardCuff hg k)⁻¹ * c⁻¹ := by
  have hjlt := j.isLt
  have hneck_handle : ∀ i : Fin g, ∃ k : Fin (3 * g - 3),
      handleNeck hg i = standardCuff hg k ∨ handleNeck hg i = (standardCuff hg k)⁻¹ := by
    intro i
    by_cases hg2 : g = 2
    · subst hg2
      refine ⟨⟨2, by omega⟩, ?_⟩
      have hsc2 : standardCuff hg ⟨2, by omega⟩ = handleNeck hg ⟨0, by omega⟩ := by
        simp [standardCuff_def]
      rw [hsc2]
      have hilt := i.isLt
      have hi01 : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
        rcases i with ⟨v, hv⟩
        have : v = 0 ∨ v = 1 := by omega
        rcases this with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
      rcases hi01 with hi0 | hi1
      · exact Or.inl (by rw [hi0])
      · right
        rw [hi1]
        have hlast := prefixNeck_last_eq_one hg
        change prefixNeck hg (0 + 1) (by omega) = 1 at hlast
        rw [prefixNeck_succ, prefixNeck_zero] at hlast
        exact eq_inv_of_mul_eq_one_left hlast
    · refine ⟨⟨g + i.val, by omega⟩, Or.inl ?_⟩
      rw [standardCuff_def]
      have h1 : ¬ g + i.val < g := by omega
      have h2 : g + i.val < 2 * g := by omega
      simp only [h1, ↓reduceDIte, hg2, h2, Nat.add_sub_cancel_left, Fin.eta]
  have hprefix : ∀ (m : ℕ) (hm : m + 1 < g), ∃ k : Fin (3 * g - 3),
      prefixNeck hg m (by omega) = standardCuff hg k ∨
      prefixNeck hg m (by omega) = (standardCuff hg k)⁻¹ := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0
      rw [prefixNeck_zero]
      exact hneck_handle ⟨0, by omega⟩
    · by_cases hml : m = g - 2
      · subst hml
        have hlast := prefixNeck_last_eq_one hg
        have hsucc : prefixNeck hg (g - 1) (by omega) =
            handleNeck hg ⟨g - 1, by omega⟩ * prefixNeck hg (g - 2) (by omega) := by
          have heq : g - 1 = (g - 2) + 1 := by omega
          simpa only [heq] using prefixNeck_succ hg (g - 2) (by omega)
        rw [hsucc] at hlast
        have hinv : prefixNeck hg (g - 2) (by omega) = (handleNeck hg ⟨g - 1, by omega⟩)⁻¹ :=
          eq_inv_of_mul_eq_one_right hlast
        obtain ⟨k, hk | hk⟩ := hneck_handle ⟨g - 1, by omega⟩
        · exact ⟨k, Or.inr (by rw [hinv, hk])⟩
        · exact ⟨k, Or.inl (by rw [hinv, hk, inv_inv])⟩
      · have hg3 : g ≠ 2 := by omega
        refine ⟨⟨2 * g + m - 1, by omega⟩, Or.inl ?_⟩
        rw [standardCuff_def]
        have h1 : ¬ 2 * g + m - 1 < g := by omega
        have h2 : ¬ 2 * g + m - 1 < 2 * g := by omega
        have hidx : 2 * g + m - 1 - 2 * g + 1 = m := by omega
        simp only [h1, ↓reduceDIte, hg3, h2]
        congr 1; exact hidx.symm
  rw [rawPantsElem_def]
  split_ifs with h
  · fin_cases s
    · refine ⟨⟨j.val, by omega⟩, 1, Or.inl ?_⟩
      simp [standardCuff_def, h]
    · refine ⟨⟨j.val, by omega⟩, handleDual hg ⟨j.val, h⟩, Or.inr ?_⟩
      simp [handleCuffConj_def, standardCuff_def, h]
    · obtain ⟨k, hk | hk⟩ := hneck_handle ⟨j.val, h⟩
      · exact ⟨k, 1, Or.inr (by simp [hk])⟩
      · exact ⟨k, 1, Or.inl (by simp [hk])⟩
  · fin_cases s
    · obtain ⟨k, hk | hk⟩ := hprefix (j.val - g) (by omega)
      · exact ⟨k, 1, Or.inl (by simp [hk])⟩
      · exact ⟨k, 1, Or.inr (by simp [hk])⟩
    · obtain ⟨k, hk | hk⟩ := hneck_handle ⟨j.val - g + 1, by omega⟩
      · exact ⟨k, 1, Or.inl (by simp [hk])⟩
      · exact ⟨k, 1, Or.inr (by simp [hk])⟩
    · obtain ⟨k, hk | hk⟩ := hprefix (j.val - g + 1) (by omega)
      · exact ⟨k, 1, Or.inr (by rw [hk, one_mul, inv_one, mul_one])⟩
      · exact ⟨k, 1, Or.inl (by rw [hk, inv_inv, one_mul, inv_one, mul_one])⟩

/-- Every boundary cuff axis of `standardPantsDecomposition hg` coincides with a `Γ_g`-translate of
one of the `3g - 3` standard cuff axes. -/
private lemma exists_standardCuff_axis_eq_pantsAxis {g : ℕ} (hg : 2 ≤ g)
    (γ : hyperbolicSurfaceGroup hg) (p : Fin (2 * g - 3 + 1)) (s : Fin 3) :
    ∃ (k : Fin (3 * g - 3)) (γ' : hyperbolicSurfaceGroup hg),
      (γ : PSL(2, ℝ)) • Set.range (geodesicLine ((standardPantsDecomposition hg).axis p s)) =
        Set.range (geodesicLine ((γ' : PSL(2, ℝ)) *
          hyperbolicAxis (standardCuff_isHyperbolic hg k))) := by
  let P := standardPantsDecomposition hg
  have hgen_conj : ∃ (k : Fin (3 * g - 3)) (c : hyperbolicSurfaceGroup hg),
      P.gen p s = c * standardCuff hg k * c⁻¹ ∨
      P.gen p s = c * (standardCuff hg k)⁻¹ * c⁻¹ := by
    rw [standardPantsDecomposition_gen]
    by_cases hccw : IsRawPantsCCW hg ⟨0, by omega⟩
    · rw [pantsGen_of_ccw hg hccw]
      obtain ⟨k, c, h | h⟩ := rawPantsElem_conj_standardCuff hg ⟨p.val, by omega⟩ (flipSlot s)
      · exact ⟨k, c, Or.inr (by rw [h]; group)⟩
      · exact ⟨k, c, Or.inl (by rw [h]; group)⟩
    · rw [pantsGen_of_not_ccw hg hccw]
      exact rawPantsElem_conj_standardCuff hg ⟨p.val, by omega⟩ s
  obtain ⟨k, c, hconj | hconj⟩ := hgen_conj
  · refine ⟨k, γ * c, ?_⟩
    have hrange : Set.range (geodesicLine (P.axis p s)) =
        (c : PSL(2, ℝ)) •
          Set.range (geodesicLine (hyperbolicAxis (standardCuff_isHyperbolic hg k))) := by
      rw [P.axis_def]
      have hpsl : ((P.gen p s : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) =
          (c : PSL(2, ℝ)) * (standardCuff hg k : PSL(2, ℝ)) * (c : PSL(2, ℝ))⁻¹ := by
        exact_mod_cast hconj
      have hhyp := P.isHyperbolic p s
      have hconj_hyp : IsHyperbolic
          ((c : PSL(2, ℝ)) * (standardCuff hg k : PSL(2, ℝ)) * (c : PSL(2, ℝ))⁻¹) :=
        isHyperbolic_conj (c : PSL(2, ℝ)) (standardCuff_isHyperbolic hg k)
      have hax_eq : hyperbolicAxis hhyp = hyperbolicAxis hconj_hyp := by
        congr 1
      rw [hax_eq, range_geodesicLine_hyperbolicAxis_conj (c : PSL(2, ℝ))
        (standardCuff_isHyperbolic hg k)]
    rw [hrange, ← mul_smul, ← Subgroup.coe_mul, smul_range_geodesicLine]
  · refine ⟨k, γ * c, ?_⟩
    have hrange : Set.range (geodesicLine (P.axis p s)) =
        (c : PSL(2, ℝ)) •
          Set.range (geodesicLine (hyperbolicAxis (standardCuff_isHyperbolic hg k))) := by
      rw [P.axis_def]
      have hpsl : ((P.gen p s : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) =
          (c : PSL(2, ℝ)) * (standardCuff hg k : PSL(2, ℝ))⁻¹ * (c : PSL(2, ℝ))⁻¹ := by
        exact_mod_cast hconj
      have hinv_hyp : IsHyperbolic (standardCuff hg k : PSL(2, ℝ))⁻¹ :=
        isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg
          (inv_ne_one.2 (standardCuff_ne_one hg k))
      have hconj_hyp : IsHyperbolic
          ((c : PSL(2, ℝ)) * (standardCuff hg k : PSL(2, ℝ))⁻¹ * (c : PSL(2, ℝ))⁻¹) :=
        isHyperbolic_conj (c : PSL(2, ℝ)) hinv_hyp
      have hax_eq : hyperbolicAxis (P.isHyperbolic p s) = hyperbolicAxis hconj_hyp := by
        congr 1
      rw [hax_eq, range_geodesicLine_hyperbolicAxis_conj (c : PSL(2, ℝ)) hinv_hyp,
        range_geodesicLine_hyperbolicAxis_inv (standardCuff_isHyperbolic hg k)]
    rw [hrange, ← mul_smul, ← Subgroup.coe_mul, smul_range_geodesicLine]

/-- Paste a `Γ`-equivariant homeomorphism `f₁` fixing `P.allCuffAxes` with the identity outside
`P.pantsCover p`, producing a `P.pantsSubgroup p`-equivariant homeomorphism of `ℍ` fixing
`(interior (P.pantsCover p))ᶜ` pointwise and agreeing with `f₁` on `P.pantsCover p`. -/
private lemma exists_pasted_pants_homeomorph {Γ : Subgroup PSL(2, ℝ)} {ι : Type*}
    [Fintype ι] [Nonempty ι] (P : PantsDecomposition Γ ι) [DiscreteTopology Γ] (p : ι)
    {f₁ : ℍ ≃ₜ ℍ}
    (hf₁_eq : ∀ (γ : Γ) (z : ℍ), f₁ ((γ : PSL(2, ℝ)) • z) = (γ : PSL(2, ℝ)) • f₁ z)
    (hf₁_cuff : ∀ z ∈ P.allCuffAxes, f₁ z = z) :
    ∃ fp : ℍ ≃ₜ ℍ,
      (∀ (g : P.pantsSubgroup p) (z : ℍ),
        fp ((g.1 : PSL(2, ℝ)) • z) = (g.1 : PSL(2, ℝ)) • fp z) ∧
      (∀ z : ℍ, z ∉ interior (P.pantsCover p) → fp z = z) ∧
      (∀ z ∈ P.pantsCover p, fp z = f₁ z) := by
  classical
  let C : Set ℍ := P.pantsCover p
  let D : Set ℍ := (interior C)ᶜ
  have hC_cl : IsClosed C := P.isClosed_pantsCover p
  have hD_cl : IsClosed D := isOpen_interior.isClosed_compl
  have hCD_univ : C ∪ D = Set.univ := by
    ext z; simp only [Set.mem_union, Set.mem_univ, iff_true, D, Set.mem_compl_iff]
    by_cases hz : z ∈ interior C
    · exact Or.inl (interior_subset hz)
    · exact Or.inr hz
  have hfr_eq : C ∩ D = frontier C := by
    rw [frontier, hC_cl.closure_eq]; rfl
  have hf_img : f₁ '' C = C := P.image_pantsCover_eq_of_fix_allCuffAxes hf₁_cuff p
  have hf_mem : ∀ z : ℍ, f₁ z ∈ C ↔ z ∈ C := fun z ↦
    ⟨fun h ↦ (f₁.injective.mem_set_image).1 (hf_img.symm ▸ h),
     fun h ↦ hf_img ▸ ⟨z, h, rfl⟩⟩
  have hfs_mem : ∀ z : ℍ, f₁.symm z ∈ C ↔ z ∈ C := fun z ↦ by
    simpa only [Homeomorph.apply_symm_apply] using (hf_mem (f₁.symm z)).symm
  have hf_fr : ∀ z ∈ frontier C, f₁ z = z :=
    P.fix_frontier_pantsCover_of_fix_allCuffAxes hf₁_cuff p
  have hfs_fr : ∀ z ∈ frontier C, f₁.symm z = z := fun z hz ↦ by
    have := congrArg f₁.symm (hf_fr z hz)
    simpa only [Homeomorph.symm_apply_apply] using this.symm
  let toF : ℍ → ℍ := fun z ↦ if z ∈ C then f₁ z else z
  let invF : ℍ → ℍ := fun z ↦ if z ∈ C then f₁.symm z else z
  have hcont_toF : Continuous toF := by
    refine continuousOn_univ.1 ?_
    rw [← hCD_univ]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hC_cl hD_cl
    · exact f₁.continuous.continuousOn.congr fun z hz ↦ by simp [toF, hz]
    · refine continuous_id.continuousOn.congr fun z hz ↦ ?_
      dsimp only [toF, id]
      split_ifs with hzC
      · exact hf_fr z (hfr_eq ▸ ⟨hzC, hz⟩)
      · rfl
  have hcont_invF : Continuous invF := by
    refine continuousOn_univ.1 ?_
    rw [← hCD_univ]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hC_cl hD_cl
    · exact f₁.symm.continuous.continuousOn.congr fun z hz ↦ by simp [invF, hz]
    · refine continuous_id.continuousOn.congr fun z hz ↦ ?_
      dsimp only [invF, id]
      split_ifs with hzC
      · exact hfs_fr z (hfr_eq ▸ ⟨hzC, hz⟩)
      · rfl
  let fp : ℍ ≃ₜ ℍ :=
    { toFun := toF
      invFun := invF
      left_inv := fun z ↦ by
        dsimp only [toF, invF]
        by_cases hz : z ∈ C
        · simp [hz, (hf_mem z).2 hz]
        · simp [hz]
      right_inv := fun z ↦ by
        dsimp only [toF, invF]
        by_cases hz : z ∈ C
        · simp [hz, (hfs_mem z).2 hz]
        · simp [hz]
      continuous_toFun := hcont_toF
      continuous_invFun := hcont_invF }
  have hsmul_C : ∀ (g : P.pantsSubgroup p) (z : ℍ), (g.1 : PSL(2, ℝ)) • z ∈ C ↔ z ∈ C := by
    intro g z
    dsimp only [C]
    rw [PantsDecomposition.pantsCover_def, Set.mem_iUnion₂, Set.mem_iUnion₂]
    constructor
    · rintro ⟨h, b, u, hu, heq⟩
      refine ⟨g⁻¹ * h, b, u, hu, ?_⟩
      dsimp only at heq ⊢
      have hmul : (((g⁻¹ * h).1 : Γ) : PSL(2, ℝ)) =
          ((g.1 : PSL(2, ℝ)))⁻¹ * (h.1 : PSL(2, ℝ)) := by
        simp [Subgroup.coe_mul]
      rw [hmul, mul_smul, heq, inv_smul_smul]
    · rintro ⟨h, b, u, hu, rfl⟩
      refine ⟨g * h, b, u, hu, ?_⟩
      dsimp only
      have hmul : (((g * h).1 : Γ) : PSL(2, ℝ)) = (g.1 : PSL(2, ℝ)) * (h.1 : PSL(2, ℝ)) := by
        simp [Subgroup.coe_mul]
      rw [hmul, mul_smul]
  refine ⟨fp, fun g z ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · change toF ((g.1 : PSL(2, ℝ)) • z) = (g.1 : PSL(2, ℝ)) • toF z
    dsimp only [toF]
    by_cases hzC : z ∈ C
    · have hgz : (g.1 : PSL(2, ℝ)) • z ∈ C := (hsmul_C g z).2 hzC
      simp only [hgz, hzC, ↓reduceIte, hf₁_eq g.1 z]
    · have hnot : (g.1 : PSL(2, ℝ)) • z ∉ C := fun h ↦ hzC ((hsmul_C g z).1 h)
      simp only [hnot, hzC, ↓reduceIte]
  · change toF z = z
    dsimp only [toF]
    split_ifs with hzC
    · exact hf_fr z (hfr_eq ▸ ⟨hzC, hz⟩)
    · rfl
  · change toF z = f₁ z
    change z ∈ C at hz
    dsimp only [toF]; simp only [hz, ↓reduceIte]

/-- **Genus `g ≥ 2` Equivariant Baer Isotopy Theorem**: every `hyperbolicSurfaceGroup hg`-
equivariant self-homeomorphism of `ℍ` is `hyperbolicSurfaceGroup hg`-equivariantly ambient-isotopic
to `id`. -/
theorem isEquivariantlyIsotopicToId_hyperbolicSurface {g : ℕ} (hg : 2 ≤ g)
    (fLift : ℍ ≃ₜ ℍ)
    (hfLift : ∀ (γ : hyperbolicSurfaceGroup hg) (z : ℍ), fLift (γ • z) = γ • fLift z) :
    IsEquivariantlyIsotopicToId (hyperbolicSurfaceGroup hg) fLift := by
  let Γ := hyperbolicSurfaceGroup hg
  let P := standardPantsDecomposition hg
  let h : Fin (3 * g - 3) → PSL(2, ℝ) := fun k ↦ hyperbolicAxis (standardCuff_isHyperbolic hg k)
  let τ : Fin (3 * g - 3) → ℝ := fun k ↦ translationLength (standardCuff_isHyperbolic hg k)
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_collar_sep_standardCuff hg
  obtain ⟨Φ₁, hΦ₁_eq, hΦ₁_fix⟩ := exists_equivariant_isotopy_fixing_cuffSystem h τ
    (fun k ↦ translationLength_pos (standardCuff_isHyperbolic hg k))
    (standardCuff hg)
    (fun k ↦ eq_conj_dilation_translationLength (standardCuff_isHyperbolic hg k))
    hδ hsep fLift hfLift
  let f₁ : ℍ ≃ₜ ℍ := fLift.trans Φ₁.finalHomeomorph
  have hf₁_eq : ∀ (γ : Γ) (z : ℍ), f₁ ((γ : PSL(2, ℝ)) • z) = (γ : PSL(2, ℝ)) • f₁ z := by
    intro γ z
    change Φ₁.finalHomeomorph (fLift (γ • z)) = γ • Φ₁.finalHomeomorph (fLift z)
    rw [hfLift γ z, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
      TauCeti.AmbientIsotopy.final_apply, (isEquivariantAmbientIsotopy_def Γ Φ₁).1 hΦ₁_eq 1 γ,
      ← TauCeti.AmbientIsotopy.final_apply, ← TauCeti.AmbientIsotopy.finalHomeomorph_apply]
  have hf₁_cuff : ∀ z ∈ P.allCuffAxes, f₁ z = z := by
    intro z hz
    rw [P.allCuffAxes_def] at hz
    rcases Set.mem_iUnion.1 hz with ⟨γ, hz⟩
    rcases Set.mem_iUnion.1 hz with ⟨p, hz⟩
    rcases Set.mem_iUnion.1 hz with ⟨s, hz⟩
    obtain ⟨k, γ', hax⟩ := exists_standardCuff_axis_eq_pantsAxis hg γ p s
    rw [hax] at hz
    exact hΦ₁_fix k γ' z hz
  have hΦ_pants : ∀ p : Fin (2 * g - 3 + 1), ∃ Φ : TauCeti.AmbientIsotopy ℍ,
      (∀ (t : I) (γ : P.pantsSubgroup p) (z : ℍ),
        Φ.toContinuousMap (t, (γ.1 : PSL(2, ℝ)) • z) =
          (γ.1 : PSL(2, ℝ)) • Φ.toContinuousMap (t, z)) ∧
      (∀ (t : I) (z : ℍ), z ∉ interior (P.pantsCover p) → Φ.toContinuousMap (t, z) = z) ∧
      (∀ z ∈ P.pantsCover p, Φ.finalHomeomorph z = f₁ z) := by
    intro p
    obtain ⟨fp, hfp_eq, hfp_out, hfp_in⟩ := exists_pasted_pants_homeomorph P p hf₁_eq hf₁_cuff
    obtain ⟨Φp, hΦp_eq, hΦp_out, hΦp_fin⟩ :=
      P.exists_equivariant_isotopy_of_fix_compl_interior_pantsCover p fp hfp_eq hfp_out
    exact ⟨Φp, hΦp_eq, hΦp_out, fun z hz ↦ by rw [hΦp_fin, hfp_in z hz]⟩
  obtain ⟨Ψ, hΨ_eq, hΨ_fin⟩ :=
    (isEquivariantlyIsotopicToId_def Γ f₁).1
      (P.isEquivariantlyIsotopicToId_of_pants_isotopies hf₁_eq hf₁_cuff hΦ_pants)
  refine (isEquivariantlyIsotopicToId_def Γ fLift).2 ⟨Ψ.trans Φ₁.symm, hΨ_eq.trans hΦ₁_eq.symm, ?_⟩
  refine Homeomorph.ext fun z ↦ ?_
  rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
    TauCeti.AmbientIsotopy.trans_apply]
  have hΨz : Ψ.toContinuousMap (1, z) = Φ₁.toContinuousMap (1, fLift z) := by
    rw [← TauCeti.AmbientIsotopy.final_apply, ← TauCeti.AmbientIsotopy.finalHomeomorph_apply,
      hΨ_fin]
    dsimp only [f₁]
    rw [Homeomorph.trans_apply, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
      TauCeti.AmbientIsotopy.final_apply]
  rw [hΨz]
  exact Φ₁.symm_apply_apply_slice 1 (fLift z)

/-- **Genus `g ≥ 2` Mapping-Class Injectivity (Baer's Theorem)**: the outer automorphism
representation `Mod(Σ_g) → Out(π₁(Σ_g))` is injective on `HyperbolicSurface hg` for all `g ≥ 2`. -/
theorem injective_toOutFundamentalGroup_hyperbolicSurface {g : ℕ} (hg : 2 ≤ g) :
    Function.Injective
      (Homeomorph.MappingClassGroup.toOutFundamentalGroup (hyperbolicSurfaceBasepoint hg)) := by
  refine injective_toOutFundamentalGroup_hyperbolicSurface_of_forall_equivariant_isotopic hg ?_
  intro fLift hfLift
  obtain ⟨Φ, hΦ_eq, hΦ_fin⟩ :=
    (isEquivariantlyIsotopicToId_def (hyperbolicSurfaceGroup hg) fLift).1
      (isEquivariantlyIsotopicToId_hyperbolicSurface hg fLift hfLift)
  exact ⟨Φ, hΦ_fin, (isEquivariantAmbientIsotopy_def _ Φ).1 hΦ_eq⟩

end TauCeti.UpperHalfPlane
