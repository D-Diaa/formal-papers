module

public import PaperLib.Combinatorics.OrientedMatroid.SimplicialConeTopology

import Mathlib.Topology.LocallyConstant.Basic

/-!
# Complete Simplicial Fan Theorem, Regular Realizations, and Realization Hierarchy

This module proves the Basis/Flip/Injectivity characterization of complete simplicial fans over `ℝ`
(both primal and Gale-dual forms) for closed `(r - 1)`-pseudomanifolds, defines the three-tier
realization hierarchy (`IsPolytopalRealization`, `IsGeodesicRealization`,
`IsChirotopalRealization`), establishes the Gale-dual open-cone characterization of regular
(polytopal) realizations, and exhibits concrete `[Nontrivial]` witnesses in `ℝ²`.

## Main declarations

- `OrientedMatroid.isCompleteSimplicialFan_iff_basis_flip_injectivity`,
  `OrientedMatroid.IsGaleTransform.isCompleteSimplicialFan_iff_dual`:
  characterization of complete simplicial fans for closed `(r - 1)`-pseudomanifolds over `ℝ` via
  `(B) ∧ (F) ∧ (I)` in both primal and Gale-dual formulations.
- `OrientedMatroid.IsChirotopalRealization`, `OrientedMatroid.IsGeodesicRealization`,
  `OrientedMatroid.IsPolytopalRealization`:
  chirotopal `(B) ∧ (F)`, geodesic (complete simplicial fan), and regular/polytopal realizations
  (strictly convex piecewise-linear height function on the fan rays).
- `OrientedMatroid.IsGaleTransform.isPolytopalRealization_iff_dualCone_iInter_nonempty`,
  `OrientedMatroid.IsGaleTransform.isPolytopalRealization_iff_dualCone_iInter_interior_nonempty`:
  Gale-dual characterizations of regularity via nonemptiness of
  `⋂ I ∈ facets, relIntConeOfConfig B Iᶜ` and via nonempty interior of
  `⋂ I ∈ facets, coneOfConfig B Iᶜ` in `Fin n → ℝ`.
- `OrientedMatroid.IsPolytopalRealization.isGeodesicRealization`,
  `OrientedMatroid.IsGeodesicRealization.isChirotopalRealization`,
  `OrientedMatroid.IsPolytopalRealization.isChirotopalRealization`:
  the realization hierarchy `Polytopal → Geodesic → Chirotopal`.
- `OrientedMatroid.triangleFacets`, `OrientedMatroid.triangleFacets_isClosedPseudomanifold`,
  `OrientedMatroid.triangleFacets_isPolytopalRealization`,
  `OrientedMatroid.exists_chirotopal_not_geodesic`:
  concrete `ℝ²` witnesses verifying non-vacuity and separation of the realization classes.
-/

@[expose] public section

namespace OrientedMatroid

open scoped Matrix

/-! ### 1. Complete Simplicial Fan Characterization `(B) ∧ (F) ∧ (I)` over `ℝ` -/

section CompleteSimplicialFanTheorem

/-- **Open-cone disjointness from `(B) ∧ (F) ∧ (I)`**: for a closed `(r - 1)`-pseudomanifold
`facets` on `Fin m` and `A : Matrix (Fin r) (Fin m) ℝ` satisfying `(B)`, `(F)`, and `(I)`, the
open facet cones `relIntConeOfConfig A I` are pairwise disjoint for distinct facets `I ≠ J`. -/
private theorem relIntConeOfConfig_disjoint_of_basis_flip_injectivity {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℝ) {facets : Finset (Finset (Fin m))}
    (hpm : IsClosedPseudomanifold r facets)
    (hB : SatisfiesBasisCondition A facets) (hF : SatisfiesFlipCondition A facets)
    (hI_inj : SatisfiesInjectivityCondition A facets) :
    ∀ I ∈ facets, ∀ J ∈ facets, I ≠ J →
      Disjoint (relIntConeOfConfig A I) (relIntConeOfConfig A J) := by
  classical
  have hr : 1 ≤ r := hpm.one_le_rank
  obtain ⟨I₀, hI₀, hI₀_disj⟩ := hI_inj
  obtain ⟨hI₀card, hI₀det⟩ := hB I₀ hI₀
  by_cases hr1 : r = 1
  · subst hr1
    obtain ⟨J₀, ⟨hJ₀, hJ₀ne, -⟩, hJ₀_uniq⟩ :=
      hpm.exists_unique_ridge_neighbor hI₀ (Finset.empty_subset I₀) (by simp)
    have hall : ∀ K ∈ facets, K = I₀ ∨ K = J₀ := fun K hK ↦ by
      by_cases hKI : K = I₀
      · exact Or.inl hKI
      · exact Or.inr (hJ₀_uniq K ⟨hK, hKI, Finset.empty_subset K⟩)
    intro I hI J hJ hne
    rcases hall I hI with rfl | rfl <;> rcases hall J hJ with rfl | rfl
    · exact absurd rfl hne
    · exact (hI₀_disj J hJ hJ₀ne).mono_right (relIntConeOfConfig_subset_coneOfConfig A J)
    · exact ((hI₀_disj I hI hJ₀ne).mono_right (relIntConeOfConfig_subset_coneOfConfig A I)).symm
    · exact absurd rfl hne
  · have hr2 : 2 ≤ r := by omega
    obtain ⟨W₁, hW₁_open, hW₁_dense, hW₁_prop⟩ := isOpen_and_dense_avoid_codimTwo hr2 A hB
    obtain ⟨W₂, _, hW₂_dense, hW₂_prop⟩ :=
      isOpen_and_dense_avoid_ridge_hyperplanes A hpm (0 : Fin r → ℝ)
    have hW_dense : Dense (W₁ ∩ W₂) := hW₁_dense.inter_of_isOpen_left hW₂_dense hW₁_open
    have hopenI₀ := isOpen_relIntConeOfConfig_of_det_ne_zero A hI₀card hI₀det
    have hneI₀ := relIntConeOfConfig_nonempty (K := ℝ) A I₀
    obtain ⟨x₀, hx₀I₀, hx₀W₁, hx₀W₂⟩ :=
      hW_dense.inter_open_nonempty (relIntConeOfConfig A I₀) hopenI₀ hneI₀
    have hx₀_avoid : ∀ I ∈ facets, ∀ τ ⊆ I, τ.card ≤ r - 2 → x₀ ∉ coneOfConfig A τ :=
      hW₁_prop x₀ hx₀W₁
    have hx₀_not_ridge : ∀ I ∈ facets, ∀ R ⊆ I, R.card = r - 1 →
        x₀ ∉ Submodule.span ℝ (A.col '' (R : Set (Fin m))) :=
      fun I hI R hRI hRcard ↦ (hW₂_prop x₀ hx₀W₂ I hI R hRI hRcard).1
    obtain ⟨U₁, hU₁_open, hU₁_dense, hU₁_prop⟩ :=
      isOpen_and_dense_avoid_codimTwo_segment hr2 A hx₀_avoid
    obtain ⟨U₂, _, hU₂_dense, hU₂_prop⟩ :=
      isOpen_and_dense_avoid_ridge_hyperplanes A hpm x₀
    have hU_dense : Dense (U₁ ∩ U₂) := hU₁_dense.inter_of_isOpen_left hU₂_dense hU₁_open
    have hcount_one : ∀ x₁ ∈ U₁ ∩ U₂,
        (facets.filter fun K ↦ x₁ ∈ relIntConeOfConfig A K).card = 1 := by
      intro x₁ ⟨hx₁U₁, hx₁U₂⟩
      let γ : ℝ → (Fin r → ℝ) := fun t ↦ (1 - t) • x₀ + t • x₁
      have hγ_cont : Continuous γ :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      let mult : ℝ → ℕ := fun t ↦ (facets.filter fun K ↦ γ t ∈ relIntConeOfConfig A K).card
      have hmult0 : mult 0 = 1 := by
        have hfilt : (facets.filter fun K ↦ γ 0 ∈ relIntConeOfConfig A K) = {I₀} := by
          ext K
          simp only [Finset.mem_filter, Finset.mem_singleton, γ, sub_zero, one_smul, zero_smul,
            add_zero]
          constructor
          · rintro ⟨hK, hx₀K⟩
            by_contra hne
            exact Set.disjoint_left.mp (hI₀_disj K hK hne) hx₀I₀
              (relIntConeOfConfig_subset_coneOfConfig A K hx₀K)
          · rintro rfl; exact ⟨hI₀, hx₀I₀⟩
        simp [mult, hfilt]
      have hlocal_const : ∀ t₀ ∈ Set.Icc (0 : ℝ) 1,
          ∃ δ > 0, (∀ t₁ t₂ : ℝ, |t₁ - t₀| < δ → |t₂ - t₀| < δ → t₁ ≠ t₀ → t₂ ≠ t₀ →
            mult t₁ = mult t₂) ∧
            ((∀ I ∈ facets, ∀ R ⊆ I, R.card = r - 1 → γ t₀ ∉ coneOfConfig A R) →
              ∀ t : ℝ, |t - t₀| < δ → mult t = mult t₀) := by
        intro t₀ ht₀
        let F_in := facets.filter fun K ↦ γ t₀ ∈ relIntConeOfConfig A K
        let F_out := facets.filter fun K ↦ γ t₀ ∉ coneOfConfig A K
        let F_ridge := facets.filter fun K ↦
          γ t₀ ∈ coneOfConfig A K ∧ γ t₀ ∉ relIntConeOfConfig A K
        have h_in_δ : ∀ K : Finset (Fin m), ∃ δK > 0, K ∈ F_in →
            ∀ t : ℝ, |t - t₀| < δK → γ t ∈ relIntConeOfConfig A K := by
          intro K
          by_cases hK : K ∈ F_in
          · have hKf : K ∈ facets := (Finset.mem_filter.mp hK).1
            obtain ⟨hKcard, hKdet⟩ := hB K hKf
            have hopen := (isOpen_relIntConeOfConfig_of_det_ne_zero A hKcard hKdet).preimage hγ_cont
            obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
              (hopen.mem_nhds (Finset.mem_filter.mp hK).2)
            exact ⟨δ, hδ_pos, fun _ t ht ↦ hδ (by simpa [Real.dist_eq] using ht)⟩
          · exact ⟨1, zero_lt_one, fun h ↦ absurd h hK⟩
        have h_out_δ : ∀ K : Finset (Fin m), ∃ δK > 0, K ∈ F_out →
            ∀ t : ℝ, |t - t₀| < δK → γ t ∉ relIntConeOfConfig A K := by
          intro K
          by_cases hK : K ∈ F_out
          · have hKf : K ∈ facets := (Finset.mem_filter.mp hK).1
            obtain ⟨hKcard, hKdet⟩ := hB K hKf
            have hopen :=
              (isClosed_coneOfConfig_of_det_ne_zero A hKcard hKdet).isOpen_compl.preimage hγ_cont
            obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
              (hopen.mem_nhds (Finset.mem_filter.mp hK).2)
            exact ⟨δ, hδ_pos, fun _ t ht hmem ↦ hδ (by simpa [Real.dist_eq] using ht)
              (relIntConeOfConfig_subset_coneOfConfig A K hmem)⟩
          · exact ⟨1, zero_lt_one, fun h ↦ absurd h hK⟩
        have h_ridge_pair : ∀ K : Finset (Fin m), ∃ (K' : Finset (Fin m)) (δK : ℝ),
            0 < δK ∧ (K ∈ F_ridge →
              K' ∈ F_ridge ∧ K' ≠ K ∧
              (∀ L ∈ facets, K ∩ K' ⊆ L → L = K ∨ L = K') ∧
              (∀ R ⊆ K, R.card = r - 1 → γ t₀ ∈ relIntConeOfConfig A R → R = K ∩ K') ∧
              (∀ t : ℝ, |t - t₀| < δK → t ≠ t₀ →
                (γ t ∈ relIntConeOfConfig A K ∧ γ t ∉ relIntConeOfConfig A K') ∨
                (γ t ∈ relIntConeOfConfig A K' ∧ γ t ∉ relIntConeOfConfig A K))) := by
          intro K
          by_cases hK : K ∈ F_ridge
          · have hKf : K ∈ facets := (Finset.mem_filter.mp hK).1
            have ⟨hyK, hyK_not⟩ := (Finset.mem_filter.mp hK).2
            obtain ⟨hKcard, hKdet⟩ := hB K hKf
            have hy_avoid : ∀ τ ⊆ K, τ.card ≤ r - 2 → γ t₀ ∉ coneOfConfig A τ :=
              fun τ hτK hτcard ↦ hU₁_prop x₁ hx₁U₁ K hKf τ hτK hτcard t₀ ht₀
            rcases mem_ridge_or_relInt_of_not_codimTwo A hKcard hyK hy_avoid with
                hrel | ⟨R, hRK, hRcard, hyR⟩
            · exact absurd hrel hyK_not
            · obtain ⟨K', ⟨hK'f, hK'ne, hRK'⟩, hK'_uniq⟩ :=
                hpm.exists_unique_ridge_neighbor hKf hRK hRcard
              obtain ⟨hK'card, hK'det⟩ := hB K' hK'f
              have hR_eq : R = K ∩ K' := by
                have hsub : R ⊆ K ∩ K' := Finset.subset_inter hRK hRK'
                have hlt : (K ∩ K').card < r := by
                  by_contra hge
                  have hle : (K ∩ K').card ≤ r :=
                    (Finset.card_le_card Finset.inter_subset_left).trans_eq hKcard
                  have h1 : K ∩ K' = K :=
                    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
                  have h2 : K ∩ K' = K' :=
                    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
                  exact hK'ne (h2.symm.trans h1)
                exact Finset.eq_of_subset_of_card_le hsub (by omega)
              have hyR' : γ t₀ ∈ relIntConeOfConfig A (K ∩ K') := hR_eq ▸ hyR
              have hK'_in_ridge : K' ∈ F_ridge := by
                refine Finset.mem_filter.mpr ⟨hK'f, ?_, ?_⟩
                · exact coneOfConfig_mono A Finset.inter_subset_right
                    (relIntConeOfConfig_subset_coneOfConfig A (K ∩ K') hyR')
                · intro hrelK'
                  obtain ⟨c, hcpos, hcsupp, hcy⟩ := hyR'
                  obtain ⟨c', hc'pos, hc'supp, hc'y⟩ := hrelK'
                  have hc_subK' : ∀ k ∉ K', c k = 0 :=
                    fun k hk ↦ hcsupp k fun h ↦ hk (Finset.mem_inter.mp h).2
                  have hcc' := eq_of_mulVec_eq_of_det_orderedSubmatrix_ne_zero hK'card hK'det
                    hc_subK' hc'supp (hcy.trans hc'y.symm)
                  have hcard_lt : (K ∩ K').card < K'.card := by
                    rw [← hR_eq, hRcard, hK'card]; omega
                  obtain ⟨v, hvK', hvnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
                  have h0 : c v = 0 := hcsupp v hvnot
                  have hpos : 0 < c' v := hc'pos v hvK'
                  linarith [congr_fun hcc' v]
              have hadj : RidgeAdj r K K' :=
                ⟨hK'ne.symm, hKcard, hK'card, by rw [← hR_eq, hRcard]⟩
              obtain ⟨i, j, hKK', hK'K⟩ :=
                (ridgeAdj_iff_exists_sdiff_singleton hKcard hK'card).mp hadj
              obtain ⟨φ, hφ_ridge, hφ_neg⟩ := hF K hKf K' hK'f i j hKK' hK'K
              have hφ_dir : φ ⬝ᵥ (x₁ - x₀) ≠ 0 := by
                intro hφ0
                have hnot_span : (x₁ - x₀) ∉ Submodule.span ℝ (A.col '' (R : Set (Fin m))) :=
                  (hU₂_prop x₁ hx₁U₂ K hKf R hRK hRcard).2
                have hiK : i ∈ K := (Finset.mem_sdiff.mp (hKK' ▸ Finset.mem_singleton_self i)).1
                have hiR : i ∉ R := by
                  rw [hR_eq]
                  exact fun h ↦ (Finset.mem_sdiff.mp (hKK' ▸ Finset.mem_singleton_self i)).2
                    (Finset.mem_inter.mp h).2
                have hK_eq_ins : ∀ k ∈ K, k ≠ i → k ∈ R := fun k hk hki ↦ by
                  have hsub : R ⊆ K.erase i := fun x hx ↦
                    Finset.mem_erase.mpr ⟨fun h ↦ hiR (h ▸ hx), hRK hx⟩
                  have heq : R = K.erase i := Finset.eq_of_subset_of_card_le hsub
                    (by rw [Finset.card_erase_of_mem hiK, hKcard, hRcard])
                  rw [heq]; exact Finset.mem_erase.mpr ⟨hki, hk⟩
                let MK := orderedSubmatrix A K hKcard
                have hunitK : IsUnit MK.det := isUnit_iff_ne_zero.mpr hKdet
                let pi : Fin r := (K.orderIsoOfFin hKcard).symm ⟨i, hiK⟩
                have hpi : K.orderEmbOfFin hKcard pi = i :=
                  congr_arg Subtype.val ((K.orderIsoOfFin hKcard).apply_symm_apply ⟨i, hiK⟩)
                have hz : x₁ - x₀ = ∑ a : Fin r, ((MK⁻¹ *ᵥ (x₁ - x₀)) a) •
                    A.col (K.orderEmbOfFin hKcard a) := by
                  have h1 : x₁ - x₀ = MK *ᵥ (MK⁻¹ *ᵥ (x₁ - x₀)) := by
                    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunitK, Matrix.one_mulVec]
                  conv_lhs => rw [h1]
                  ext l
                  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
                    Matrix.col_apply, smul_eq_mul]
                  exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
                have hpi_zero : (MK⁻¹ *ᵥ (x₁ - x₀)) pi = 0 := by
                  have hdot0 : φ ⬝ᵥ (x₁ - x₀) = (φ ⬝ᵥ A.col i) * (MK⁻¹ *ᵥ (x₁ - x₀)) pi := by
                    conv_lhs => rw [hz]
                    rw [dotProduct_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ pi)]
                    have hrest : ∑ a ∈ Finset.univ.erase pi,
                        φ ⬝ᵥ ((MK⁻¹ *ᵥ (x₁ - x₀)) a • A.col (K.orderEmbOfFin hKcard a)) = 0 := by
                      refine Finset.sum_eq_zero fun a ha ↦ ?_
                      have hne_a : a ≠ pi := (Finset.mem_erase.mp ha).1
                      have haK := Finset.orderEmbOfFin_mem K hKcard a
                      have hai : K.orderEmbOfFin hKcard a ≠ i :=
                        fun h ↦ hne_a ((K.orderEmbOfFin hKcard).injective (h.trans hpi.symm))
                      rw [dotProduct_smul, hφ_ridge _ (hR_eq ▸ hK_eq_ins _ haK hai), smul_zero]
                    rw [hrest, add_zero, dotProduct_smul, hpi, smul_eq_mul, mul_comm]
                  rw [hdot0] at hφ0
                  exact (mul_eq_zero.mp hφ0).resolve_left (left_ne_zero_of_mul hφ_neg.ne)
                apply hnot_span
                rw [hz, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ pi), hpi_zero,
                  zero_smul, zero_add]
                refine Submodule.sum_mem _ fun a ha ↦
                  Submodule.smul_mem _ _ (Submodule.subset_span ?_)
                have hne_a : a ≠ pi := (Finset.mem_erase.mp ha).1
                have haK := Finset.orderEmbOfFin_mem K hKcard a
                have hai : K.orderEmbOfFin hKcard a ≠ i :=
                  fun h ↦ hne_a ((K.orderEmbOfFin hKcard).injective (h.trans hpi.symm))
                exact ⟨K.orderEmbOfFin hKcard a, hK_eq_ins _ haK hai, rfl⟩
              obtain ⟨δK, hδK_pos, hδK⟩ :=
                ridge_pair_sides A hKcard hK'card hKdet hK'det hKK' hK'K hφ_ridge hφ_neg hφ_dir hyR'
              refine ⟨K', δK, hδK_pos, fun _ ↦ ⟨hK'_in_ridge, hK'ne, ?_, ?_, hδK⟩⟩
              · intro L hLf hsub
                by_cases hLK : L = K
                · exact Or.inl hLK
                · exact Or.inr (hK'_uniq L ⟨hLf, hLK, hR_eq.symm ▸ hsub⟩)
              · intro R₁ hR₁K _ hyR₁
                obtain ⟨c1, hc1pos, hc1supp, hc1y⟩ := hyR₁
                obtain ⟨c2, hc2pos, hc2supp, hc2y⟩ := hyR'
                have hc1_sub : ∀ k ∉ K, c1 k = 0 := fun k hk ↦ hc1supp k fun h ↦ hk (hR₁K h)
                have hc2_sub : ∀ k ∉ K, c2 k = 0 :=
                  fun k hk ↦ hc2supp k fun h ↦ hk (Finset.mem_inter.mp h).1
                have heq_c := eq_of_mulVec_eq_of_det_orderedSubmatrix_ne_zero hKcard hKdet
                  hc1_sub hc2_sub (hc1y.trans hc2y.symm)
                ext k
                constructor
                · intro hk
                  by_contra hnot
                  have h1 : 0 < c1 k := hc1pos k hk
                  have h2 : c2 k = 0 := hc2supp k hnot
                  linarith [congr_fun heq_c k]
                · intro hk
                  by_contra hnot
                  have h1 : c1 k = 0 := hc1supp k hnot
                  have h2 : 0 < c2 k := hc2pos k hk
                  linarith [congr_fun heq_c k]
          · exact ⟨K, 1, zero_lt_one, fun h ↦ absurd h hK⟩
        choose δ_in hδ_in_pos hδ_in_prop using h_in_δ
        choose δ_out hδ_out_pos hδ_out_prop using h_out_δ
        choose partner δ_r hδ_r_pos h_r_prop using h_ridge_pair
        let δ_all : Finset (Fin m) → ℝ := fun K ↦ min (δ_in K) (min (δ_out K) (δ_r K))
        let Sδ : Finset ℝ := facets.image δ_all
        have hSδ_ne : Sδ.Nonempty := hpm.1.image δ_all
        let δ : ℝ := Sδ.min' hSδ_ne
        have hδ_pos : 0 < δ := by
          rw [Finset.lt_min'_iff]
          intro y hy
          obtain ⟨K, -, rfl⟩ := Finset.mem_image.mp hy
          exact lt_min (hδ_in_pos K) (lt_min (hδ_out_pos K) (hδ_r_pos K))
        have hδ_le_in : ∀ K ∈ facets, δ ≤ δ_in K := fun K hK ↦
          (Finset.min'_le Sδ (δ_all K) (Finset.mem_image_of_mem δ_all hK)).trans (min_le_left _ _)
        have hδ_le_out : ∀ K ∈ facets, δ ≤ δ_out K := fun K hK ↦
          (Finset.min'_le Sδ (δ_all K) (Finset.mem_image_of_mem δ_all hK)).trans
            ((min_le_right _ _).trans (min_le_left _ _))
        have hδ_le_r : ∀ K ∈ facets, δ ≤ δ_r K := fun K hK ↦
          (Finset.min'_le Sδ (δ_all K) (Finset.mem_image_of_mem δ_all hK)).trans
            ((min_le_right _ _).trans (min_le_right _ _))
        have hpartner_invol : ∀ K ∈ F_ridge, partner (partner K) = K := by
          intro K hK
          obtain ⟨hKp_r, _, huniq, -, -⟩ := h_r_prop K hK
          obtain ⟨hKpp_r, hKpp_ne, -, hR_uniq', -⟩ := h_r_prop (partner K) hKp_r
          have hKf : K ∈ facets := (Finset.mem_filter.mp hK).1
          obtain ⟨hKcard, -⟩ := hB K hKf
          have hy_avoid : ∀ τ ⊆ K, τ.card ≤ r - 2 → γ t₀ ∉ coneOfConfig A τ :=
            fun τ hτK hτcard ↦ hU₁_prop x₁ hx₁U₁ K hKf τ hτK hτcard t₀ ht₀
          rcases mem_ridge_or_relInt_of_not_codimTwo A hKcard (Finset.mem_filter.mp hK).2.1
              hy_avoid with hrel | ⟨R, hRK, hRcard, hyR⟩
          · exact absurd hrel (Finset.mem_filter.mp hK).2.2
          · have hReq : R = K ∩ partner K := (h_r_prop K hK).2.2.2.1 R hRK hRcard hyR
            have hR_sub_Kp : R ⊆ partner K := hReq ▸ Finset.inter_subset_right
            have hReq2 : R = partner K ∩ partner (partner K) := hR_uniq' R hR_sub_Kp hRcard hyR
            have hsub_Kpp : K ∩ partner K ⊆ partner (partner K) :=
              hReq ▸ hReq2.symm ▸ Finset.inter_subset_right
            rcases huniq (partner (partner K)) (Finset.mem_filter.mp hKpp_r).1 hsub_Kpp with h1 | h2
            · exact h1
            · exact absurd h2 hKpp_ne
        have htwice_mult : ∀ t : ℝ, |t - t₀| < δ → t ≠ t₀ →
            2 * mult t = 2 * F_in.card + F_ridge.card := by
          intro t ht hne
          let S_t := facets.filter fun K ↦ γ t ∈ relIntConeOfConfig A K
          have hS_t_eq : S_t = F_in ∪ (F_ridge.filter fun K ↦ γ t ∈ relIntConeOfConfig A K) := by
            ext K
            simp only [S_t, F_in, F_ridge, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro ⟨hKf, hmem⟩
              by_cases h1 : γ t₀ ∈ relIntConeOfConfig A K
              · exact Or.inl ⟨hKf, h1⟩
              · by_cases h2 : γ t₀ ∈ coneOfConfig A K
                · exact Or.inr ⟨⟨hKf, h2, h1⟩, hmem⟩
                · exact absurd hmem (hδ_out_prop K (Finset.mem_filter.mpr ⟨hKf, h2⟩) t
                    (ht.trans_le (hδ_le_out K hKf)))
            · rintro (⟨hKf, h1⟩ | ⟨⟨hKf, _, _⟩, hmem⟩)
              · exact ⟨hKf, hδ_in_prop K (Finset.mem_filter.mpr ⟨hKf, h1⟩) t
                  (ht.trans_le (hδ_le_in K hKf))⟩
              · exact ⟨hKf, hmem⟩
          have hdisj_in_r : Disjoint F_in (F_ridge.filter fun K ↦ γ t ∈ relIntConeOfConfig A K) :=
            Finset.disjoint_left.mpr fun K h1 h2 ↦
              (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.2 (Finset.mem_filter.mp h1).2
          let A_t := F_ridge.filter fun K ↦ γ t ∈ relIntConeOfConfig A K
          let B_t := F_ridge.filter fun K ↦ γ t ∉ relIntConeOfConfig A K
          have hcard_S : mult t = F_in.card + A_t.card := by
            change S_t.card = _
            rw [hS_t_eq, Finset.card_union_of_disjoint hdisj_in_r]
          have hcard_AB : A_t.card = B_t.card := by
            refine Finset.card_bij (fun K _ ↦ partner K) ?_ ?_ ?_
            · intro K hK
              have hKr := (Finset.mem_filter.mp hK).1
              have hKf := (Finset.mem_filter.mp hKr).1
              have hKmem := (Finset.mem_filter.mp hK).2
              obtain ⟨hKp_r, -, -, -, hside⟩ := h_r_prop K hKr
              rcases hside t (ht.trans_le (hδ_le_r K hKf)) hne with ⟨_, hnot⟩ | ⟨_, hnot⟩
              · exact Finset.mem_filter.mpr ⟨hKp_r, hnot⟩
              · exact absurd hKmem hnot
            · intro K₁ hK₁ K₂ hK₂ heq
              have h1 := hpartner_invol K₁ (Finset.mem_filter.mp hK₁).1
              have h2 := hpartner_invol K₂ (Finset.mem_filter.mp hK₂).1
              rw [← h1, heq, h2]
            · intro K hK
              have hKr := (Finset.mem_filter.mp hK).1
              have hKf := (Finset.mem_filter.mp hKr).1
              have hKnot := (Finset.mem_filter.mp hK).2
              obtain ⟨hKp_r, -, -, -, hside⟩ := h_r_prop K hKr
              refine ⟨partner K, Finset.mem_filter.mpr ⟨hKp_r, ?_⟩, hpartner_invol K hKr⟩
              rcases hside t (ht.trans_le (hδ_le_r K hKf)) hne with ⟨hmem, _⟩ | ⟨hmem, _⟩
              · exact absurd hmem hKnot
              · exact hmem
          have hsum_AB : A_t.card + B_t.card = F_ridge.card :=
            Finset.card_filter_add_card_filter_not _
          omega
        refine ⟨δ, hδ_pos, fun t₁ t₂ ht₁ ht₂ hne₁ hne₂ ↦ ?_, fun hno_ridge t ht ↦ ?_⟩
        · have h1 := htwice_mult t₁ ht₁ hne₁
          have h2 := htwice_mult t₂ ht₂ hne₂
          omega
        · have hFr_empty : F_ridge = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro K hK
            have hKf := (Finset.mem_filter.mp hK).1
            obtain ⟨hKcard, hKdet⟩ := hB K hKf
            have hy_avoid : ∀ τ ⊆ K, τ.card ≤ r - 2 → γ t₀ ∉ coneOfConfig A τ :=
              fun τ hτK hτcard ↦ hU₁_prop x₁ hx₁U₁ K hKf τ hτK hτcard t₀ ht₀
            rcases mem_ridge_or_relInt_of_not_codimTwo A hKcard
                (Finset.mem_filter.mp hK).2.1 hy_avoid with hrel | ⟨R, hRK, hRcard, hyR⟩
            · exact (Finset.mem_filter.mp hK).2.2 hrel
            · exact hno_ridge K hKf R hRK hRcard
                (relIntConeOfConfig_subset_coneOfConfig A R hyR)
          by_cases hteq : t = t₀
          · rw [hteq]
          · have h2 := htwice_mult t ht hteq
            rw [hFr_empty, Finset.card_empty, add_zero] at h2
            have hF_in_card : F_in.card = mult t₀ := rfl
            omega
      have h0_no_ridge : ∀ I ∈ facets, ∀ R ⊆ I, R.card = r - 1 → γ 0 ∉ coneOfConfig A R := by
        intro I hI R hRI hRcard hmem
        have hsub : coneOfConfig A R ⊆ (Submodule.span ℝ (A.col '' (R : Set (Fin m))) :
            Set (Fin r → ℝ)) := by
          rw [coneOfConfig_eq_coe_hull]; exact PointedCone.hull_le_span ℝ _
        exact hx₀_not_ridge I hI R hRI hRcard (by simpa [γ] using hsub hmem)
      have h1_no_ridge : ∀ I ∈ facets, ∀ R ⊆ I, R.card = r - 1 → γ 1 ∉ coneOfConfig A R := by
        intro I hI R hRI hRcard hmem
        have hsub : coneOfConfig A R ⊆ (Submodule.span ℝ (A.col '' (R : Set (Fin m))) :
            Set (Fin r → ℝ)) := by
          rw [coneOfConfig_eq_coe_hull]; exact PointedCone.hull_le_span ℝ _
        exact (hU₂_prop x₁ hx₁U₂ I hI R hRI hRcard).1 (by simpa [γ] using hsub hmem)
      choose δ_loc hδ_loc_pos hδ_loc_eq hδ_loc_nr using hlocal_const
      let v : ℝ → ℕ := fun t ↦ if ht : t ∈ Set.Icc (0 : ℝ) 1 then
        mult (t + δ_loc t ht / 2) else 0
      have hv_eq : ∀ (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) (t : ℝ),
          |t - t₀| < δ_loc t₀ ht₀ → t ≠ t₀ → mult t = v t₀ := by
        intro t₀ ht₀ t ht hne
        simp only [v, dite_eq_left, ht₀]
        have hpos := hδ_loc_pos t₀ ht₀
        refine hδ_loc_eq t₀ ht₀ t (t₀ + δ_loc t₀ ht₀ / 2) ht ?_ hne (by linarith)
        rw [add_sub_cancel_left, abs_of_pos (half_pos hpos)]
        linarith
      have hv_locally_const : ∀ (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1),
          ∀ (t₁ : ℝ) (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1),
            |t₁ - t₀| < δ_loc t₀ ht₀ → v t₁ = v t₀ := by
        intro t₀ ht₀ t₁ ht₁ hdist
        let d₀ := δ_loc t₀ ht₀
        let d₁ := δ_loc t₁ ht₁
        have hd₁ : 0 < d₁ := hδ_loc_pos t₁ ht₁
        let η := min (d₀ - |t₁ - t₀|) d₁
        have hη_pos : 0 < η := lt_min (sub_pos.mpr hdist) hd₁
        let s : ℝ := if t₁ + η / 3 = t₀ then t₁ - η / 3 else t₁ + η / 3
        have hs_ne_t₁ : s ≠ t₁ := by dsimp [s]; split_ifs <;> linarith
        have hs_ne_t₀ : s ≠ t₀ := by
          dsimp [s]; split_ifs with h
          · linarith
          · exact h
        have hs_t₁ : |s - t₁| < d₁ := by
          have hη_le : η ≤ d₁ := min_le_right _ _
          dsimp [s]; split_ifs
          · rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by linarith)]; linarith
          · rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith
        have hs_t₀ : |s - t₀| < d₀ := by
          have htri : |s - t₀| ≤ |s - t₁| + |t₁ - t₀| := by
            have := abs_add_le (s - t₁) (t₁ - t₀)
            simpa [sub_add_sub_cancel] using this
          have hst₁_le : |s - t₁| ≤ η / 3 := by
            dsimp [s]; split_ifs
            · rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by linarith)]
            · rw [add_sub_cancel_left, abs_of_pos (by linarith)]
          have hη_le : η ≤ d₀ - |t₁ - t₀| := min_le_left _ _
          linarith
        rw [← hv_eq t₁ ht₁ s hs_t₁ hs_ne_t₁, hv_eq t₀ ht₀ s hs_t₀ hs_ne_t₀]
      have hv_const : v 1 = v 0 := by
        let f : Set.Icc (0 : ℝ) 1 → ℕ := fun x ↦ v x.1
        have hf_lc : IsLocallyConstant f := by
          rw [IsLocallyConstant.iff_eventually_eq]
          intro ⟨t₀, ht₀⟩
          have hopen : IsOpen {x : Set.Icc (0 : ℝ) 1 | |x.1 - t₀| < δ_loc t₀ ht₀} :=
            isOpen_lt ((continuous_subtype_val.sub continuous_const).abs) continuous_const
          have hmem : (⟨t₀, ht₀⟩ : Set.Icc (0 : ℝ) 1) ∈
              {x : Set.Icc (0 : ℝ) 1 | |x.1 - t₀| < δ_loc t₀ ht₀} := by
            simp [hδ_loc_pos t₀ ht₀]
          filter_upwards [hopen.mem_nhds hmem] with ⟨t₁, ht₁⟩ hdist
          exact hv_locally_const t₀ ht₀ t₁ ht₁ hdist
        have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
          isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
        exact hf_lc.apply_eq_of_isPreconnected isPreconnected_univ
          (Set.mem_univ (⟨1, ⟨zero_le_one, le_rfl⟩⟩ : Set.Icc (0 : ℝ) 1))
          (Set.mem_univ (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : Set.Icc (0 : ℝ) 1))
      have hv0 : v 0 = mult 0 := by
        have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
        have hpos := hδ_loc_pos 0 h0
        simp only [v, dite_eq_left, h0]
        refine hδ_loc_nr 0 h0 h0_no_ridge (0 + δ_loc 0 h0 / 2) ?_
        rw [add_sub_cancel_left, abs_of_pos (half_pos hpos)]; linarith
      have hv1 : v 1 = mult 1 := by
        have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
        have hpos := hδ_loc_pos 1 h1
        simp only [v, dite_eq_left, h1]
        refine hδ_loc_nr 1 h1 h1_no_ridge (1 + δ_loc 1 h1 / 2) ?_
        rw [add_sub_cancel_left, abs_of_pos (half_pos hpos)]; linarith
      have hmult1 : mult 1 = 1 := by linarith
      simpa [mult, γ] using hmult1
    intro I hI J hJ hne
    rw [Set.disjoint_left]
    intro x hxI hxJ
    obtain ⟨hIcard, hIdet⟩ := hB I hI
    obtain ⟨hJcard, hJdet⟩ := hB J hJ
    have hopen := (isOpen_relIntConeOfConfig_of_det_ne_zero A hIcard hIdet).inter
      (isOpen_relIntConeOfConfig_of_det_ne_zero A hJcard hJdet)
    obtain ⟨x₁, ⟨hx₁I, hx₁J⟩, hx₁U⟩ := hU_dense.inter_open_nonempty _ hopen ⟨x, hxI, hxJ⟩
    have hcard := hcount_one x₁ hx₁U
    have hsub : ({I, J} : Finset (Finset (Fin m))) ⊆
        facets.filter (fun K ↦ x₁ ∈ relIntConeOfConfig A K) := by
      intro K hK
      rcases Finset.mem_insert.mp hK with rfl | hK'
      · exact Finset.mem_filter.mpr ⟨hI, hx₁I⟩
      · rw [Finset.mem_singleton.mp hK']; exact Finset.mem_filter.mpr ⟨hJ, hx₁J⟩
    have h2 : 2 ≤ (facets.filter fun K ↦ x₁ ∈ relIntConeOfConfig A K).card := by
      calc 2 = ({I, J} : Finset (Finset (Fin m))).card := (Finset.card_pair hne).symm
        _ ≤ _ := Finset.card_le_card hsub
    omega

/-- **Face-intersection property from `(B) ∧ (F) ∧ (I)`**: for a closed `(r - 1)`-pseudomanifold
`facets` on `Fin m` and `A : Matrix (Fin r) (Fin m) ℝ` satisfying `(B)`, `(F)`, and `(I)`,
every pair of facets `I, J ∈ facets` satisfies
`coneOfConfig A I ∩ coneOfConfig A J = coneOfConfig A (I ∩ J)`. -/
private theorem coneOfConfig_inter_eq_of_basis_flip_injectivity {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℝ) {facets : Finset (Finset (Fin m))}
    (hpm : IsClosedPseudomanifold r facets)
    (hB : SatisfiesBasisCondition A facets) (hF : SatisfiesFlipCondition A facets)
    (hI_inj : SatisfiesInjectivityCondition A facets) :
    ∀ I ∈ facets, ∀ J ∈ facets,
      coneOfConfig A I ∩ coneOfConfig A J = coneOfConfig A (I ∩ J) := by
  have hdisj := relIntConeOfConfig_disjoint_of_basis_flip_injectivity A hpm hB hF hI_inj
  intro I hI J hJ
  apply Set.Subset.antisymm _ (Set.subset_inter (coneOfConfig_mono A Finset.inter_subset_left)
    (coneOfConfig_mono A Finset.inter_subset_right))
  intro x ⟨hxI, hxJ⟩
  obtain ⟨c, hc0, hcsupp, hcx⟩ := hxI
  let τ : Finset (Fin m) := I.filter fun k ↦ 0 < c k
  have hτI : τ ⊆ I := Finset.filter_subset _ I
  have hxτ : x ∈ relIntConeOfConfig A τ := by
    refine ⟨c, fun k hk ↦ (Finset.mem_filter.mp hk).2, fun k hk ↦ ?_, hcx⟩
    by_cases hkI : k ∈ I
    · have hnotpos : ¬ 0 < c k := fun h ↦ hk (Finset.mem_filter.mpr ⟨hkI, h⟩)
      exact le_antisymm (not_lt.mp hnotpos) (hc0 k)
    · exact hcsupp k hkI
  suffices hτJ : τ ⊆ J by
    exact coneOfConfig_mono A (Finset.subset_inter hτI hτJ)
      (relIntConeOfConfig_subset_coneOfConfig A τ hxτ)
  by_contra hnot_τJ
  obtain ⟨ε, hε_pos, hball⟩ := ball_subset_star_of_basis_flip A hpm hB hF hI hτI hxτ
  obtain ⟨hJcard, hJdet⟩ := hB J hJ
  have hopenJ := (isOpen_relIntConeOfConfig_of_det_ne_zero A hJcard hJdet).inter
    (Metric.isOpen_ball (x := x) (ε := ε))
  have hneJ : (relIntConeOfConfig A J ∩ Metric.ball x ε).Nonempty := by
    obtain ⟨u, huJ⟩ := relIntConeOfConfig_nonempty (K := ℝ) A J
    let t : ℝ := min 1 (ε / (2 * (‖u‖ + 1)))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hε_pos (by positivity))
    refine ⟨x + t • u, ?_, ?_⟩
    · obtain ⟨c1, hc1_0, hc1supp, hc1x⟩ := hxJ
      obtain ⟨c2, hc2pos, hc2supp, hc2u⟩ := huJ
      refine ⟨c1 + t • c2, fun k hk ↦ ?_, fun k hk ↦ ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith [hc1_0 k, mul_pos ht_pos (hc2pos k hk)]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc1supp k hk, hc2supp k hk,
          mul_zero, add_zero]
      · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hc1x, hc2u]
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      have htle : t ≤ ε / (2 * (‖u‖ + 1)) := min_le_right _ _
      have hmul : t * (2 * (‖u‖ + 1)) ≤ ε := (le_div_iff₀ (by positivity)).mp htle
      nlinarith [norm_nonneg u]
  obtain ⟨W, _, hW_dense, hW_prop⟩ :=
    isOpen_and_dense_avoid_ridge_hyperplanes A hpm (0 : Fin r → ℝ)
  obtain ⟨y, ⟨hyJ, hyball⟩, hyW⟩ := hW_dense.inter_open_nonempty _ hopenJ hneJ
  obtain ⟨K, hK_star, hyK⟩ := Set.mem_iUnion₂.mp (hball hyball)
  have hKf : K ∈ facets := (Finset.mem_filter.mp hK_star).1
  have hτK : τ ⊆ K := (Finset.mem_filter.mp hK_star).2
  have hJK_ne : J ≠ K := fun h ↦ hnot_τJ (h ▸ hτK)
  obtain ⟨hKcard, hKdet⟩ := hB K hKf
  have hyK_relInt : y ∈ relIntConeOfConfig A K := by
    rw [mem_coneOfConfig_iff_inv_mulVec_nonneg hKcard hKdet] at hyK
    rw [mem_relIntConeOfConfig_iff_inv_mulVec_pos hKcard hKdet]
    intro a
    refine lt_of_le_of_ne (hyK a) (fun h0 ↦ ?_)
    let v : Fin m := K.orderEmbOfFin hKcard a
    have hvK : v ∈ K := Finset.orderEmbOfFin_mem K hKcard a
    have hRsub : K.erase v ⊆ K := Finset.erase_subset v K
    have hRcard : (K.erase v).card = r - 1 := by rw [Finset.card_erase_of_mem hvK, hKcard]
    apply (hW_prop y hyW K hKf (K.erase v) hRsub hRcard).1
    let MK := orderedSubmatrix A K hKcard
    have hy_sum : y = ∑ b : Fin r, ((MK⁻¹ *ᵥ y) b) • A.col (K.orderEmbOfFin hKcard b) := by
      have h1 : y = MK *ᵥ (MK⁻¹ *ᵥ y) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hKdet),
          Matrix.one_mulVec]
      conv_lhs => rw [h1]
      ext l
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
        Matrix.col_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
    rw [hy_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), ← h0, zero_smul, zero_add]
    refine Submodule.sum_mem _ fun b hb ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    exact ⟨K.orderEmbOfFin hKcard b, Finset.mem_erase.mpr
      ⟨fun h ↦ hba ((K.orderEmbOfFin hKcard).injective h),
        Finset.orderEmbOfFin_mem K hKcard b⟩, rfl⟩
  exact Set.disjoint_left.mp (hdisj J hJ K hKf hJK_ne) hyJ hyK_relInt

/-- **Complete Simplicial Fan Characterization (Primal Form)**:
For a closed `(r - 1)`-pseudomanifold `facets` on `Fin m` and a vector configuration
`A : Matrix (Fin r) (Fin m) ℝ`, `IsCompleteSimplicialFanOfComplex A facets` holds if and only if
the basis condition `(B)`, the flip condition `(F)`, and the injectivity condition `(I)` hold. -/
theorem isCompleteSimplicialFan_iff_basis_flip_injectivity {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℝ) {facets : Finset (Finset (Fin m))}
    (hpm : IsClosedPseudomanifold r facets) :
    IsCompleteSimplicialFanOfComplex A facets ↔
      SatisfiesBasisCondition A facets ∧
      SatisfiesFlipCondition A facets ∧
      SatisfiesInjectivityCondition A facets := by
  constructor
  · intro hfan
    refine ⟨hfan.1, ?_, ?_⟩
    · intro I hI J hJ i j hIJ hJI
      obtain ⟨hIcard, hIdet⟩ := hfan.1 I hI
      obtain ⟨hJcard, hJdet⟩ := hfan.1 J hJ
      have hiI : i ∈ I := (Finset.mem_sdiff.mp (hIJ ▸ Finset.mem_singleton_self i)).1
      have hiJ : i ∉ J := (Finset.mem_sdiff.mp (hIJ ▸ Finset.mem_singleton_self i)).2
      have hjJ : j ∈ J := (Finset.mem_sdiff.mp (hJI ▸ Finset.mem_singleton_self j)).1
      have hjI : j ∉ I := (Finset.mem_sdiff.mp (hJI ▸ Finset.mem_singleton_self j)).2
      let MI := orderedSubmatrix A I hIcard
      have hunitI : IsUnit MI.det := isUnit_iff_ne_zero.mpr hIdet
      let pi : Fin r := (I.orderIsoOfFin hIcard).symm ⟨i, hiI⟩
      have hpi : I.orderEmbOfFin hIcard pi = i :=
        congr_arg Subtype.val ((I.orderIsoOfFin hIcard).apply_symm_apply ⟨i, hiI⟩)
      let φ : Fin r → ℝ := MI⁻¹.row pi
      have hφ_col : ∀ a : Fin r,
          φ ⬝ᵥ A.col (I.orderEmbOfFin hIcard a) = if pi = a then 1 else 0 := by
        intro a
        have hmul := congr_fun (congr_fun (Matrix.nonsing_inv_mul MI hunitI) pi) a
        simpa [φ, MI, Matrix.mul_apply, Matrix.row_apply, Matrix.col_apply,
          orderedSubmatrix_apply, dotProduct, Matrix.one_apply] using hmul
      have hφ_ridge : ∀ k ∈ I ∩ J, φ ⬝ᵥ A.col k = 0 := fun k hk ↦ by
        have hkI : k ∈ I := (Finset.mem_inter.mp hk).1
        let pk : Fin r := (I.orderIsoOfFin hIcard).symm ⟨k, hkI⟩
        have hpk : I.orderEmbOfFin hIcard pk = k :=
          congr_arg Subtype.val ((I.orderIsoOfFin hIcard).apply_symm_apply ⟨k, hkI⟩)
        have hne : pi ≠ pk := fun h ↦ hiJ (by
          have : i = k := hpi.symm.trans (by rw [h, hpk])
          exact this ▸ (Finset.mem_inter.mp hk).2)
        simpa [hpk, hne] using hφ_col pk
      have hφ_i : φ ⬝ᵥ A.col i = 1 := by simpa [hpi] using hφ_col pi
      have hφ_j_ne : φ ⬝ᵥ A.col j ≠ 0 := by
        intro h0
        have hφJ : ∀ k ∈ J, φ ⬝ᵥ A.col k = 0 := fun k hk ↦ by
          by_cases hkj : k = j
          · exact hkj ▸ h0
          · have hkI : k ∈ I := by
              by_contra hkI'
              have : k ∈ J \ I := Finset.mem_sdiff.mpr ⟨hk, hkI'⟩
              rw [hJI, Finset.mem_singleton] at this
              exact hkj this
            exact hφ_ridge k (Finset.mem_inter.mpr ⟨hkI, hk⟩)
        have hvec0 : φ ᵥ* orderedSubmatrix A J hJcard = 0 := by
          ext a
          simpa [Matrix.vecMul, dotProduct, orderedSubmatrix_apply, Matrix.col_apply] using
            hφJ (J.orderEmbOfFin hJcard a) (Finset.orderEmbOfFin_mem J hJcard a)
        have hφ0 : φ = 0 := by
          have := congr_arg (· ᵥ* (orderedSubmatrix A J hJcard)⁻¹) hvec0
          rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hJdet),
            Matrix.vecMul_one, Matrix.zero_vecMul] at this
          exact this
        simp [hφ0] at hφ_i
      have hφ_j_neg : φ ⬝ᵥ A.col j < 0 := by
        by_contra hnot
        have hφ_j_pos : 0 < φ ⬝ᵥ A.col j := lt_of_le_of_ne (not_lt.mp hnot) hφ_j_ne.symm
        obtain ⟨xR, hxR⟩ := relIntConeOfConfig_nonempty (K := ℝ) A (I ∩ J)
        obtain ⟨cR, hcRpos, hcRsupp, hcRx⟩ := hxR
        have hcR_subI : ∀ k ∉ I, cR k = 0 :=
          fun k hk ↦ hcRsupp k fun h ↦ hk (Finset.mem_inter.mp h).1
        have hcoord_xR : MI⁻¹ *ᵥ xR = cR ∘ I.orderEmbOfFin hIcard := by
          rw [← hcRx, mulVec_eq_orderedSubmatrix_mulVec A hIcard hcR_subI, Matrix.mulVec_mulVec,
            Matrix.nonsing_inv_mul _ hunitI, Matrix.one_mulVec]
        have hI_eq_ins : ∀ k ∈ I, k ≠ i → k ∈ I ∩ J := fun k hk hki ↦ by
          refine Finset.mem_inter.mpr ⟨hk, ?_⟩
          by_contra hkJ
          have : k ∈ I \ J := Finset.mem_sdiff.mpr ⟨hk, hkJ⟩
          rw [hIJ, Finset.mem_singleton] at this
          exact hki this
        have hpos_ne_pi : ∀ a : Fin r, a ≠ pi → 0 < (MI⁻¹ *ᵥ xR) a := fun a ha ↦ by
          rw [hcoord_xR, Function.comp_apply]
          have haI := Finset.orderEmbOfFin_mem I hIcard a
          have hai : I.orderEmbOfFin hIcard a ≠ i :=
            fun h ↦ ha ((I.orderEmbOfFin hIcard).injective (h.trans hpi.symm))
          exact hcRpos _ (hI_eq_ins _ haI hai)
        have hzero_pi : (MI⁻¹ *ᵥ xR) pi = 0 := by
          rw [hcoord_xR, Function.comp_apply, hpi]
          exact hcRsupp i fun h ↦ hiJ (Finset.mem_inter.mp h).2
        have hpi_j : (MI⁻¹ *ᵥ A.col j) pi = φ ⬝ᵥ A.col j := rfl
        have hr_pos : 0 < r := hIcard ▸ Finset.card_pos.mpr ⟨i, hiI⟩
        have hne_fin : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr_pos
        have hex_ε : ∀ a : Fin r, ∃ εa > 0, a ≠ pi →
            ∀ ε : ℝ, 0 < ε → ε < εa → 0 < (MI⁻¹ *ᵥ (xR + ε • A.col j)) a := by
          intro a
          by_cases hapi : a = pi
          · exact ⟨1, zero_lt_one, fun h ↦ absurd hapi h⟩
          · have hy := hpos_ne_pi a hapi
            set m_a := (MI⁻¹ *ᵥ A.col j) a
            refine ⟨(MI⁻¹ *ᵥ xR) a / (|m_a| + 1), div_pos hy (by positivity), fun _ ε hε0 hεlt ↦ ?_⟩
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have h1 : ε * (|m_a| + 1) < (MI⁻¹ *ᵥ xR) a :=
              (lt_div_iff₀ (by positivity : (0 : ℝ) < |m_a| + 1)).mp hεlt
            have h2 : -(ε * |m_a|) ≤ ε * m_a := by
              have := neg_abs_le m_a
              nlinarith
            nlinarith
        choose εa hεa_pos hεa_prop using hex_ε
        let Sε : Finset ℝ := Finset.univ.image εa
        have hSε_ne : Sε.Nonempty := (Finset.univ_nonempty_iff.mpr hne_fin).image εa
        let ε : ℝ := (Sε.min' hSε_ne) / 2
        have hmin_pos : 0 < Sε.min' hSε_ne := by
          rw [Finset.lt_min'_iff]
          intro y hy
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
          exact hεa_pos a
        have hε_pos : 0 < ε := half_pos hmin_pos
        have hy_in_I : xR + ε • A.col j ∈ relIntConeOfConfig A I := by
          rw [mem_relIntConeOfConfig_iff_inv_mulVec_pos hIcard hIdet]
          intro a
          by_cases hapi : a = pi
          · subst hapi
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              hzero_pi, zero_add, hpi_j]
            exact mul_pos hε_pos hφ_j_pos
          · refine hεa_prop a hapi ε hε_pos ?_
            have hle : Sε.min' hSε_ne ≤ εa a :=
              Finset.min'_le Sε (εa a) (Finset.mem_image_of_mem εa (Finset.mem_univ a))
            dsimp [ε]
            linarith
        have hy_in_J : xR + ε • A.col j ∈ relIntConeOfConfig A J := by
          refine ⟨cR + ε • Pi.single j (1 : ℝ), fun k hk ↦ ?_, fun k hk ↦ ?_, ?_⟩
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            by_cases hkj : k = j
            · subst hkj
              rw [hcRsupp k fun h ↦ hjI (Finset.mem_inter.mp h).1, zero_add, Pi.single_eq_same,
                mul_one]
              exact hε_pos
            · have hkR : k ∈ I ∩ J := by
                refine Finset.mem_inter.mpr ⟨?_, hk⟩
                by_contra hkI
                have : k ∈ J \ I := Finset.mem_sdiff.mpr ⟨hk, hkI⟩
                rw [hJI, Finset.mem_singleton] at this
                exact hkj this
              rw [Pi.single_eq_of_ne hkj, mul_zero, add_zero]
              exact hcRpos k hkR
          · have hkj : k ≠ j := fun h ↦ hk (h ▸ hjJ)
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              hcRsupp k fun h ↦ hk (Finset.mem_inter.mp h).2,
              Pi.single_eq_of_ne hkj, mul_zero, add_zero]
          · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hcRx]
            congr 2
            ext l
            rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
            · simp [Matrix.col_apply]
            · intro b _ hbj; simp [Pi.single_eq_of_ne hbj]
            · intro hj; exact absurd (Finset.mem_univ j) hj
        have hIJ_ne : I ≠ J := fun h ↦ hiJ (h ▸ hiI)
        have hdisj := ((isCompleteSimplicialFanOfComplex_iff_disjoint_relInt A facets).mp
          hfan).2.2 I hI J hJ I Finset.Subset.rfl J Finset.Subset.rfl hIJ_ne
        exact Set.disjoint_left.mp hdisj hy_in_I hy_in_J
      exact ⟨φ, hφ_ridge, by rw [hφ_i, one_mul]; exact hφ_j_neg⟩
    · obtain ⟨I₀, hI₀⟩ := hpm.1
      refine ⟨I₀, hI₀, fun J hJ hJne ↦ Set.disjoint_left.mpr fun x hxI₀ hxJ ↦ ?_⟩
      obtain ⟨c, hc0, hcsupp, hcx⟩ := hxJ
      let τ : Finset (Fin m) := J.filter fun k ↦ 0 < c k
      have hτJ : τ ⊆ J := Finset.filter_subset _ J
      have hxτ : x ∈ relIntConeOfConfig A τ := by
        refine ⟨c, fun k hk ↦ (Finset.mem_filter.mp hk).2, fun k hk ↦ ?_, hcx⟩
        by_cases hkJ : k ∈ J
        · exact le_antisymm (not_lt.mp fun h ↦ hk (Finset.mem_filter.mpr ⟨hkJ, h⟩)) (hc0 k)
        · exact hcsupp k hkJ
      have hI₀neτ : I₀ ≠ τ := fun h ↦ hJne (Finset.eq_of_subset_of_card_le (h ▸ hτJ)
        (by rw [(hfan.1 J hJ).1, (hfan.1 I₀ hI₀).1])).symm
      have hdisj := ((isCompleteSimplicialFanOfComplex_iff_disjoint_relInt A facets).mp
        hfan).2.2 I₀ hI₀ J hJ I₀ Finset.Subset.rfl τ hτJ hI₀neτ
      exact Set.disjoint_left.mp hdisj hxI₀ hxτ
  · rintro ⟨hB, hF, hI_inj⟩
    exact ⟨hB, iUnion_coneOfConfig_eq_univ_of_basis_flip A hpm hB hF,
      coneOfConfig_inter_eq_of_basis_flip_injectivity A hpm hB hF hI_inj⟩

/-- **Complete Simplicial Fan Characterization (Gale-Dual Form)**:
For a closed `(r - 1)`-pseudomanifold `facets` on `Fin m` (`r + n = m`) and a Gale transform
`B : Matrix (Fin n) (Fin m) ℝ` of `A : Matrix (Fin r) (Fin m) ℝ`, `A` realizes `facets` as a
complete simplicial fan if and only if:
1. `(B*)` every complementary submatrix `orderedSubmatrix B Iᶜ _` (`I ∈ facets`) is nonsingular,
2. `(F*)` for every adjacent facet pair `I, J ∈ facets` (`RidgeAdj r I J`), the dual open cones
   `relIntConeOfConfig B Iᶜ` and `relIntConeOfConfig B Jᶜ` have nonempty intersection, and
3. `(I)` there exists a facet `I ∈ facets` whose open cone `relIntConeOfConfig A I` is disjoint
   from every other facet cone `coneOfConfig A J` (`J ≠ I`). -/
theorem IsGaleTransform.isCompleteSimplicialFan_iff_dual {r n m : ℕ} (hm : r + n = m)
    {A : Matrix (Fin r) (Fin m) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hG : IsGaleTransform A B) {facets : Finset (Finset (Fin m))}
    (hpm : IsClosedPseudomanifold r facets) :
    IsCompleteSimplicialFanOfComplex A facets ↔
      (∀ I ∈ facets, ∃ hIc : Iᶜ.card = n, (orderedSubmatrix B Iᶜ hIc).det ≠ 0) ∧
      (∀ I ∈ facets, ∀ J ∈ facets, RidgeAdj r I J →
        (relIntConeOfConfig B Iᶜ ∩ relIntConeOfConfig B Jᶜ).Nonempty) ∧
      SatisfiesInjectivityCondition A facets := by
  rw [isCompleteSimplicialFan_iff_basis_flip_injectivity A hpm]
  have hBF := hG.satisfiesBasisCondition_and_flipCondition_iff_dualCone hm facets
  tauto

end CompleteSimplicialFanTheorem

/-! ### 2. Realization Hierarchy and Gale-Dual Characterization of Regular (Polytopal) Fans -/

section RealizationHierarchy

/-- A configuration `A : Matrix (Fin r) (Fin m) K` is a **chirotopal realization** of `facets` if
it satisfies the basis condition `(B)` and the determinant/chirotope ridge-flip condition `(F)`. -/
def IsChirotopalRealization {K : Type*} [CommRing K] [LinearOrder K]
    {r m : ℕ} (A : Matrix (Fin r) (Fin m) K) (facets : Finset (Finset (Fin m))) : Prop :=
  SatisfiesBasisCondition A facets ∧ SatisfiesDetFlipCondition A facets

@[simp]
theorem isChirotopalRealization_def {K : Type*} [CommRing K] [LinearOrder K]
    {r m : ℕ} {A : Matrix (Fin r) (Fin m) K} {facets : Finset (Finset (Fin m))} :
    IsChirotopalRealization A facets ↔
      SatisfiesBasisCondition A facets ∧ SatisfiesDetFlipCondition A facets := Iff.rfl

theorem isChirotopalRealization_iff_flip {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {r m : ℕ} (A : Matrix (Fin r) (Fin m) K)
    (facets : Finset (Finset (Fin m))) :
    IsChirotopalRealization A facets ↔
      SatisfiesBasisCondition A facets ∧ SatisfiesFlipCondition A facets :=
  (satisfiesBasisCondition_and_flipCondition_iff_det A facets).symm

theorem IsGaleTransform.isChirotopalRealization_iff_dualCone {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {r n m : ℕ} (hm : r + n = m)
    {A : Matrix (Fin r) (Fin m) K} {B : Matrix (Fin n) (Fin m) K}
    (hG : IsGaleTransform A B) (facets : Finset (Finset (Fin m))) :
    IsChirotopalRealization A facets ↔
      (∀ I ∈ facets, ∃ hIc : Iᶜ.card = n, (orderedSubmatrix B Iᶜ hIc).det ≠ 0) ∧
      (∀ I ∈ facets, ∀ J ∈ facets, RidgeAdj r I J →
        (relIntConeOfConfig B Iᶜ ∩ relIntConeOfConfig B Jᶜ).Nonempty) := by
  rw [isChirotopalRealization_iff_flip]
  exact hG.satisfiesBasisCondition_and_flipCondition_iff_dualCone hm facets

/-- A configuration `A : Matrix (Fin r) (Fin m) K` is a **geodesic (fan) realization** of `facets`
if it realizes `facets` as a complete simplicial fan in `K^r`. -/
def IsGeodesicRealization {K : Type*} [Field K] [LinearOrder K]
    {r m : ℕ} (A : Matrix (Fin r) (Fin m) K) (facets : Finset (Finset (Fin m))) : Prop :=
  IsCompleteSimplicialFanOfComplex A facets

@[simp]
theorem isGeodesicRealization_def {K : Type*} [Field K] [LinearOrder K]
    {r m : ℕ} {A : Matrix (Fin r) (Fin m) K} {facets : Finset (Finset (Fin m))} :
    IsGeodesicRealization A facets ↔ IsCompleteSimplicialFanOfComplex A facets := Iff.rfl

/-- A configuration `A : Matrix (Fin r) (Fin m) K` is a **polytopal (regular) realization** of
`facets` if it realizes `facets` as a complete simplicial fan and admits a strictly convex
piecewise-linear height vector `h : Fin m → K`: for every facet `I ∈ facets`, there is a linear
functional `c : Fin r → K` matching `h` on `I` (`c ⬝ᵥ A.col j = h j`) and strictly below `h` on
all rays outside `I` (`c ⬝ᵥ A.col j < h j`). -/
def IsPolytopalRealization {K : Type*} [Field K] [LinearOrder K]
    {r m : ℕ} (A : Matrix (Fin r) (Fin m) K) (facets : Finset (Finset (Fin m))) : Prop :=
  IsCompleteSimplicialFanOfComplex A facets ∧
    ∃ h : Fin m → K, ∀ I ∈ facets, ∃ c : Fin r → K,
      (∀ j ∈ I, c ⬝ᵥ A.col j = h j) ∧ (∀ j ∉ I, c ⬝ᵥ A.col j < h j)

@[simp]
theorem isPolytopalRealization_def {K : Type*} [Field K] [LinearOrder K]
    {r m : ℕ} {A : Matrix (Fin r) (Fin m) K} {facets : Finset (Finset (Fin m))} :
    IsPolytopalRealization A facets ↔
      IsCompleteSimplicialFanOfComplex A facets ∧
        ∃ h : Fin m → K, ∀ I ∈ facets, ∃ c : Fin r → K,
          (∀ j ∈ I, c ⬝ᵥ A.col j = h j) ∧ (∀ j ∉ I, c ⬝ᵥ A.col j < h j) := Iff.rfl

/-- Every polytopal (regular) realization is a geodesic (complete simplicial fan) realization. -/
theorem IsPolytopalRealization.isGeodesicRealization {K : Type*} [Field K] [LinearOrder K]
    {r m : ℕ} {A : Matrix (Fin r) (Fin m) K}
    {facets : Finset (Finset (Fin m))} (h : IsPolytopalRealization A facets) :
    IsGeodesicRealization A facets := h.1

/-- Over `ℝ`, every geodesic (complete simplicial fan) realization of a closed
`(r - 1)`-pseudomanifold is a chirotopal realization. -/
theorem IsGeodesicRealization.isChirotopalRealization {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) ℝ} {facets : Finset (Finset (Fin m))}
    (hpm : IsClosedPseudomanifold r facets) (h : IsGeodesicRealization A facets) :
    IsChirotopalRealization A facets := by
  rw [isChirotopalRealization_iff_flip]
  have hBFI := (isCompleteSimplicialFan_iff_basis_flip_injectivity A hpm).mp h
  exact ⟨hBFI.1, hBFI.2.1⟩

/-- Over `ℝ`, every polytopal (regular) realization of a closed `(r - 1)`-pseudomanifold is a
chirotopal realization. -/
theorem IsPolytopalRealization.isChirotopalRealization {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) ℝ} {facets : Finset (Finset (Fin m))}
    (hpm : IsClosedPseudomanifold r facets) (h : IsPolytopalRealization A facets) :
    IsChirotopalRealization A facets :=
  h.isGeodesicRealization.isChirotopalRealization hpm

/-- **Gale-Dual Regularity Criterion (Open-Cone Form)**:
For a complete simplicial fan `IsCompleteSimplicialFanOfComplex A facets` over any linearly
ordered field `K` (`r + n = m`) and a Gale transform `B : Matrix (Fin n) (Fin m) K` of `A`, the
fan is regular (`IsPolytopalRealization A facets`) if and only if the intersection of all dual
open facet cones `⋂ I ∈ facets, relIntConeOfConfig B Iᶜ` is nonempty. -/
theorem IsGaleTransform.isPolytopalRealization_iff_dualCone_iInter_nonempty {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] {r n m : ℕ} (hm : r + n = m)
    {A : Matrix (Fin r) (Fin m) K} {B : Matrix (Fin n) (Fin m) K}
    (hG : IsGaleTransform A B) {facets : Finset (Finset (Fin m))}
    (hfan : IsCompleteSimplicialFanOfComplex A facets) :
    IsPolytopalRealization A facets ↔
      (⋂ I ∈ facets, relIntConeOfConfig B Iᶜ).Nonempty := by
  constructor
  · rintro ⟨-, h, hh⟩
    refine ⟨B *ᵥ h, Set.mem_iInter₂.mpr fun I hI ↦ ?_⟩
    obtain ⟨c, hc_eq, hc_lt⟩ := hh I hI
    let d : Fin m → K := fun j ↦ h j - c ⬝ᵥ A.col j
    refine ⟨d, fun j hj ↦ ?_, fun j hj ↦ ?_, ?_⟩
    · have hjI : j ∉ I := Finset.mem_compl.mp hj
      exact sub_pos.mpr (hc_lt j hjI)
    · have hjI : j ∈ I := by simpa using hj
      exact sub_eq_zero.mpr (hc_eq j hjI).symm
    · have hd_eq : d = h - Aᵀ *ᵥ c := by
        ext j
        simp only [d, Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Matrix.col_apply]
        congr 1
        exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
      rw [hd_eq, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hG.symm.2.2, Matrix.zero_mulVec, sub_zero]
  · rintro ⟨w, hw⟩
    refine ⟨hfan, ?_⟩
    have hsurj : Function.Surjective B.mulVecLin := by
      have hrange : LinearMap.range B.mulVecLin = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [Module.finrank_fin_fun]
        have hrk : B.rank = Module.finrank K (LinearMap.range B.mulVecLin) := rfl
        rw [← hrk, hG.2.1]
      exact LinearMap.range_eq_top.mp hrange
    obtain ⟨h, hh_eq⟩ := hsurj w
    have hBh : B *ᵥ h = w := hh_eq
    refine ⟨h, fun I hI ↦ ?_⟩
    obtain ⟨d, hd_pos, hd_supp, hBd⟩ := Set.mem_iInter₂.mp hw I hI
    have hker : h - d ∈ LinearMap.ker B.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, hBh, hBd, sub_self]
    have hspan_eq := ((isGaleTransform_iff_span_row_eq_ker (by omega : n + r = m) hG.2.1 A).mp
      hG.symm).2
    have hspan : h - d ∈ Submodule.span K (Set.range A.row) := hspan_eq ▸ hker
    rw [Submodule.mem_span_range_iff_exists_fun] at hspan
    obtain ⟨c, hc_eq⟩ := hspan
    have hATc : Aᵀ *ᵥ c = h - d := by
      rw [← hc_eq]
      ext j
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.row_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mul_comm]
    refine ⟨c, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have hdj : d j = 0 := hd_supp j (by simp [hj])
      have hj_eq := congr_fun hATc j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.sub_apply, hdj,
        sub_zero] at hj_eq
      rw [← hj_eq]
      exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
    · have hdj : 0 < d j := hd_pos j (Finset.mem_compl.mpr hj)
      have hj_eq : (Aᵀ *ᵥ c) j = h j - d j := by simpa using congr_fun hATc j
      have hdot : c ⬝ᵥ A.col j = (Aᵀ *ᵥ c) j := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.col_apply]
        exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
      rw [hdot, hj_eq]
      linarith

/-- **Gale-Dual Regularity Criterion (Interior Form over `ℝ`)**:
For a complete simplicial fan `IsCompleteSimplicialFanOfComplex A facets` over `ℝ` (`r + n = m`)
and a Gale transform `B : Matrix (Fin n) (Fin m) ℝ` of `A`, the fan is regular
(`IsPolytopalRealization A facets`) if and only if the intersection of closed dual facet cones
`⋂ I ∈ facets, coneOfConfig B Iᶜ` has nonempty topological interior in `Fin n → ℝ`. -/
theorem IsGaleTransform.isPolytopalRealization_iff_dualCone_iInter_interior_nonempty
    {r n m : ℕ} (hm : r + n = m)
    {A : Matrix (Fin r) (Fin m) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hG : IsGaleTransform A B) {facets : Finset (Finset (Fin m))}
    (hfan : IsCompleteSimplicialFanOfComplex A facets) :
    IsPolytopalRealization A facets ↔
      (interior (⋂ I ∈ facets, coneOfConfig B Iᶜ)).Nonempty := by
  rw [hG.isPolytopalRealization_iff_dualCone_iInter_nonempty hm hfan]
  have hBdual := (hG.satisfiesBasisCondition_iff_compl hm facets).mp hfan.1
  have hint_eq : interior (⋂ I ∈ facets, coneOfConfig B Iᶜ) =
      ⋂ I ∈ facets, relIntConeOfConfig B Iᶜ := by
    apply Set.Subset.antisymm
    · intro x hx
      refine Set.mem_iInter₂.mpr fun I hI ↦ ?_
      obtain ⟨hIc, hBdet⟩ := hBdual I hI
      rw [← interior_coneOfConfig_eq_relIntConeOfConfig B hIc hBdet]
      exact interior_mono (Set.biInter_subset_of_mem hI) hx
    · refine interior_maximal (fun x hx ↦ Set.mem_iInter₂.mpr fun I hI ↦
        relIntConeOfConfig_subset_coneOfConfig B Iᶜ (Set.mem_iInter₂.mp hx I hI)) ?_
      have heq : (⋂ I ∈ facets, relIntConeOfConfig B Iᶜ) =
          ⋂ I ∈ (facets : Set (Finset (Fin m))), relIntConeOfConfig B Iᶜ := rfl
      rw [heq]
      refine facets.finite_toSet.isOpen_biInter fun I hI ↦ ?_
      obtain ⟨hIc, hBdet⟩ := hBdual I hI
      exact isOpen_relIntConeOfConfig_of_det_ne_zero B hIc hBdet
  rw [hint_eq]

end RealizationHierarchy

/-! ### 3. Concrete `[Nontrivial]` Witnesses in `ℝ²` -/

section ConcreteWitnesses

/-- Helper evaluating the `2 × 2` ordered submatrix determinant on `{a, b}` with `a < b`. -/
private theorem det_orderedSubmatrix_pair {m : ℕ} (A : Matrix (Fin 2) (Fin m) ℝ)
    {a b : Fin m} (hab : a < b) :
    (orderedSubmatrix A ({a, b} : Finset (Fin m)) (Finset.card_pair hab.ne)).det =
      A 0 a * A 1 b - A 0 b * A 1 a := by
  have hcard : ({a, b} : Finset (Fin m)).card = 2 := Finset.card_pair hab.ne
  let e : Fin 2 ↪o Fin m :=
    OrderEmbedding.ofStrictMono (fun i : Fin 2 ↦ if i = 0 then a else b) (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all)
  have he0 : e 0 = a := rfl
  have he1 : e 1 = b := rfl
  have he_eq : ({a, b} : Finset (Fin m)).orderEmbOfFin hcard = e :=
    (Finset.orderEmbOfFin_unique' hcard (f := e) fun x ↦ by
      fin_cases x
      · simp [he0]
      · simp [he1]).symm
  rw [Matrix.det_fin_two, orderedSubmatrix_apply, orderedSubmatrix_apply, orderedSubmatrix_apply,
    orderedSubmatrix_apply, he_eq, he0, he1]

/-- The 3-facet boundary of a triangle on `Fin 3`, a closed `1`-pseudomanifold. -/
def triangleFacets : Finset (Finset (Fin 3)) :=
  {{0, 1}, {1, 2}, {0, 2}}

/-- `triangleFacets` is a closed `1`-pseudomanifold (`r = 2`). -/
theorem triangleFacets_isClosedPseudomanifold : IsClosedPseudomanifold 2 triangleFacets := by
  refine ⟨⟨{0, 1}, by decide⟩, ?_, ?_, ?_⟩
  · decide
  · intro I hI R hRI hRcard
    revert I R
    decide
  · intro I hI J hJ
    have h01_12 : RidgeAdj 2 ({0, 1} : Finset (Fin 3)) {1, 2} :=
      ⟨by decide, by decide, by decide, by decide⟩
    have h12_02 : RidgeAdj 2 ({1, 2} : Finset (Fin 3)) {0, 2} :=
      ⟨by decide, by decide, by decide, by decide⟩
    have h01_02 : RidgeAdj 2 ({0, 1} : Finset (Fin 3)) {0, 2} :=
      ⟨by decide, by decide, by decide, by decide⟩
    have hI' : I = {0, 1} ∨ I = {1, 2} ∨ I = {0, 2} := by
      simpa [triangleFacets] using hI
    have hJ' : J = {0, 1} ∨ J = {1, 2} ∨ J = {0, 2} := by
      simpa [triangleFacets] using hJ
    rcases hI' with rfl | rfl | rfl <;> rcases hJ' with rfl | rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨by decide, by decide, h01_12⟩
    · exact Relation.ReflTransGen.single ⟨by decide, by decide, h01_02⟩
    · exact Relation.ReflTransGen.single ⟨by decide, by decide, h01_12.symm⟩
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨by decide, by decide, h12_02⟩
    · exact Relation.ReflTransGen.single ⟨by decide, by decide, h01_02.symm⟩
    · exact Relation.ReflTransGen.single ⟨by decide, by decide, h12_02.symm⟩
    · exact Relation.ReflTransGen.refl

/-- Standard 3-ray configuration `![![1, 0, -1], ![0, 1, -1]]` in `ℝ²`. -/
def triangleConfigReal : Matrix (Fin 2) (Fin 3) ℝ :=
  ![![1, 0, -1], ![0, 1, -1]]

/-- Standard Gale transform `![![1, 1, 1]]` of `triangleConfigReal`. -/
def triangleGaleReal : Matrix (Fin 1) (Fin 3) ℝ :=
  ![![1, 1, 1]]

@[simp]
theorem triangleGaleReal_apply (i : Fin 1) (j : Fin 3) : triangleGaleReal i j = 1 := by
  fin_cases i; fin_cases j <;> rfl

@[simp]
theorem triangleFacets_card : triangleFacets.card = 3 := by decide

theorem triangleConfigReal_isGaleTransform :
    IsGaleTransform triangleConfigReal triangleGaleReal := by
  refine ⟨?_, ?_, ?_⟩
  · have hrange : LinearMap.range triangleConfigReal.mulVecLin = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro y
      refine ⟨![y 0, y 1, 0], ?_⟩
      ext i; fin_cases i <;>
        · rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          simp [triangleConfigReal]
    have hrk : triangleConfigReal.rank =
        Module.finrank ℝ (LinearMap.range triangleConfigReal.mulVecLin) := rfl
    rw [hrk, hrange, finrank_top, Module.finrank_fin_fun]
  · have hrange : LinearMap.range triangleGaleReal.mulVecLin = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro y
      refine ⟨![y 0, 0, 0], ?_⟩
      ext i; fin_cases i
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simp [triangleGaleReal]
    have hrk : triangleGaleReal.rank =
        Module.finrank ℝ (LinearMap.range triangleGaleReal.mulVecLin) := rfl
    rw [hrk, hrange, finrank_top, Module.finrank_fin_fun]
  · ext i j
    change ∑ k : Fin 3, triangleConfigReal i k * triangleGaleReal j k = 0
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> norm_num [triangleConfigReal, triangleGaleReal]

/-- `triangleConfigReal` realizes `triangleFacets` as a regular (polytopal) complete simplicial fan
in `ℝ²`, verified via Gale duality (`triangleGaleReal`). -/
theorem triangleFacets_isPolytopalRealization :
    IsPolytopalRealization triangleConfigReal triangleFacets := by
  have hG := triangleConfigReal_isGaleTransform
  have hB : SatisfiesBasisCondition triangleConfigReal triangleFacets := by
    intro I hI
    have hI' : I = {0, 1} ∨ I = {1, 2} ∨ I = {0, 2} := by simpa [triangleFacets] using hI
    rcases hI' with rfl | rfl | rfl
    · refine ⟨Finset.card_pair (by decide : (0 : Fin 3) ≠ 1), ?_⟩
      rw [det_orderedSubmatrix_pair triangleConfigReal (by decide : (0 : Fin 3) < 1)]
      norm_num [triangleConfigReal]
    · refine ⟨Finset.card_pair (by decide : (1 : Fin 3) ≠ 2), ?_⟩
      rw [det_orderedSubmatrix_pair triangleConfigReal (by decide : (1 : Fin 3) < 2)]
      norm_num [triangleConfigReal]
    · refine ⟨Finset.card_pair (by decide : (0 : Fin 3) ≠ 2), ?_⟩
      rw [det_orderedSubmatrix_pair triangleConfigReal (by decide : (0 : Fin 3) < 2)]
      norm_num [triangleConfigReal]
  have hdual_mem : ∀ I ∈ triangleFacets, (fun _ : Fin 1 ↦ (1 : ℝ)) ∈
      relIntConeOfConfig triangleGaleReal Iᶜ := by
    intro I hI
    have hI' : I = {0, 1} ∨ I = {1, 2} ∨ I = {0, 2} := by simpa [triangleFacets] using hI
    rcases hI' with rfl | rfl | rfl
    · refine ⟨Pi.single 2 (1 : ℝ), fun k hk ↦ ?_, fun k hk ↦ ?_, ?_⟩
      · have hk2 : k = 2 := by revert k hk; decide
        simp [hk2]
      · have hk2 : k ≠ 2 := by revert k hk; decide
        simp [Pi.single_eq_of_ne hk2]
      · ext i; fin_cases i; simp [Matrix.mulVec, dotProduct, triangleGaleReal, Fin.sum_univ_three]
    · refine ⟨Pi.single 0 (1 : ℝ), fun k hk ↦ ?_, fun k hk ↦ ?_, ?_⟩
      · have hk0 : k = 0 := by revert k hk; decide
        simp [hk0]
      · have hk0 : k ≠ 0 := by revert k hk; decide
        simp [Pi.single_eq_of_ne hk0]
      · ext i; fin_cases i; simp [Matrix.mulVec, dotProduct, triangleGaleReal, Fin.sum_univ_three]
    · refine ⟨Pi.single 1 (1 : ℝ), fun k hk ↦ ?_, fun k hk ↦ ?_, ?_⟩
      · have hk1 : k = 1 := by revert k hk; decide
        simp [hk1]
      · have hk1 : k ≠ 1 := by revert k hk; decide
        simp [Pi.single_eq_of_ne hk1]
      · ext i; fin_cases i; simp [Matrix.mulVec, dotProduct, triangleGaleReal, Fin.sum_univ_three]
  have hfan : IsCompleteSimplicialFanOfComplex triangleConfigReal triangleFacets := by
    rw [hG.isCompleteSimplicialFan_iff_dual (by omega : 2 + 1 = 3)
      triangleFacets_isClosedPseudomanifold]
    refine ⟨(hG.satisfiesBasisCondition_iff_compl (by omega : 2 + 1 = 3) triangleFacets).mp hB,
      fun I hI J hJ _ ↦ ⟨fun _ ↦ 1, hdual_mem I hI, hdual_mem J hJ⟩, ?_⟩
    refine ⟨{0, 1}, by decide, fun J hJ hJne ↦ Set.disjoint_left.mpr fun x hx01 hxJ ↦ ?_⟩
    obtain ⟨c1, hc1pos, hc1supp, rfl⟩ := hx01
    obtain ⟨c2, hc2_0, hc2supp, hceq⟩ := hxJ
    have hx0_pos : 0 < (triangleConfigReal *ᵥ c1) 0 := by
      have hc12 : c1 2 = 0 := hc1supp 2 (by decide)
      have h0pos : 0 < c1 0 := hc1pos 0 (by decide)
      have heval : (triangleConfigReal *ᵥ c1) 0 = c1 0 := by
        simp [Matrix.mulVec, dotProduct, triangleConfigReal, Fin.sum_univ_three, hc12]
      linarith
    have hx1_pos : 0 < (triangleConfigReal *ᵥ c1) 1 := by
      have hc12 : c1 2 = 0 := hc1supp 2 (by decide)
      have h1pos : 0 < c1 1 := hc1pos 1 (by decide)
      have heval : (triangleConfigReal *ᵥ c1) 1 = c1 1 := by
        simp [Matrix.mulVec, dotProduct, triangleConfigReal, Fin.sum_univ_three, hc12]
      linarith
    have hJ' : J = {1, 2} ∨ J = {0, 2} := by
      have : J = {0, 1} ∨ J = {1, 2} ∨ J = {0, 2} := by simpa [triangleFacets] using hJ
      rcases this with rfl | h | h
      · exact absurd rfl hJne
      · exact Or.inl h
      · exact Or.inr h
    rcases hJ' with rfl | rfl
    · have hc20 : c2 0 = 0 := hc2supp 0 (by decide)
      have heval : (triangleConfigReal *ᵥ c2) 0 = -c2 2 := by
        simp [Matrix.mulVec, dotProduct, triangleConfigReal, Fin.sum_univ_three, hc20]
      linarith [hc2_0 2, congr_fun hceq 0]
    · have hc21 : c2 1 = 0 := hc2supp 1 (by decide)
      have heval : (triangleConfigReal *ᵥ c2) 1 = -c2 2 := by
        simp [Matrix.mulVec, dotProduct, triangleConfigReal, Fin.sum_univ_three, hc21]
      linarith [hc2_0 2, congr_fun hceq 1]
  exact (hG.isPolytopalRealization_iff_dualCone_iInter_nonempty (by omega : 2 + 1 = 3) hfan).mpr
    ⟨fun _ ↦ 1, Set.mem_iInter₂.mpr hdual_mem⟩

/-- Separation witness (`Chirotopal ⊄ Geodesic`): a double-winding `6`-cycle closed
`1`-pseudomanifold in `ℝ²` realized by six rays winding twice around the origin satisfies
`IsChirotopalRealization` (`(B) ∧ (F)`) without being a `IsGeodesicRealization` (since `(I)` fails:
opposite facets generate the exact same open cone). -/
theorem exists_chirotopal_not_geodesic :
    ∃ (A : Matrix (Fin 2) (Fin 6) ℝ) (facets : Finset (Finset (Fin 6))),
      IsClosedPseudomanifold 2 facets ∧
      IsChirotopalRealization A facets ∧
      ¬ IsGeodesicRealization A facets := by
  let facets : Finset (Finset (Fin 6)) := {{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 5}, {0, 5}}
  let A : Matrix (Fin 2) (Fin 6) ℝ :=
    ![![1, 0, -1, 1, 0, -1], ![0, 1, -1, 0, 1, -1]]
  have hpm : IsClosedPseudomanifold 2 facets := by
    refine ⟨⟨{0, 1}, by decide⟩, by decide, ?_, ?_⟩
    · intro I hI R hRI hRcard; revert I R; decide
    · let step : Finset (Fin 6) → Finset (Fin 6) → Prop :=
        fun X Y ↦ X ∈ facets ∧ Y ∈ facets ∧ RidgeAdj 2 X Y
      have h01_12 : step {0, 1} {1, 2} :=
        ⟨by decide, by decide, ⟨by decide, by decide, by decide, by decide⟩⟩
      have h12_23 : step {1, 2} {2, 3} :=
        ⟨by decide, by decide, ⟨by decide, by decide, by decide, by decide⟩⟩
      have h23_34 : step {2, 3} {3, 4} :=
        ⟨by decide, by decide, ⟨by decide, by decide, by decide, by decide⟩⟩
      have h34_45 : step {3, 4} {4, 5} :=
        ⟨by decide, by decide, ⟨by decide, by decide, by decide, by decide⟩⟩
      have h45_05 : step {4, 5} {0, 5} :=
        ⟨by decide, by decide, ⟨by decide, by decide, by decide, by decide⟩⟩
      have hsymm : ∀ X Y, Relation.ReflTransGen step X Y → Relation.ReflTransGen step Y X := by
        intro X Y h
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, hstep.2.2.symm⟩ ih
      have hto01 : ∀ X ∈ facets, Relation.ReflTransGen step {0, 1} X := by
        intro X hX
        have hX' : X = {0, 1} ∨ X = {1, 2} ∨ X = {2, 3} ∨ X = {3, 4} ∨ X = {4, 5} ∨ X = {0, 5} := by
          simpa [facets] using hX
        rcases hX' with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single h01_12
        · exact (Relation.ReflTransGen.single h01_12).tail h12_23
        · exact ((Relation.ReflTransGen.single h01_12).tail h12_23).tail h23_34
        · exact (((Relation.ReflTransGen.single h01_12).tail h12_23).tail h23_34).tail h34_45
        · exact ((((Relation.ReflTransGen.single h01_12).tail h12_23).tail h23_34).tail
            h34_45).tail h45_05
      intro I hI J hJ
      exact (hsymm _ _ (hto01 I hI)).trans (hto01 J hJ)
  have hB : SatisfiesBasisCondition A facets := by
    intro I hI
    have hI' : I = {0, 1} ∨ I = {1, 2} ∨ I = {2, 3} ∨ I = {3, 4} ∨ I = {4, 5} ∨ I = {0, 5} := by
      simpa [facets] using hI
    rcases hI' with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨Finset.card_pair (by decide : (0 : Fin 6) ≠ 1), ?_⟩
      rw [det_orderedSubmatrix_pair A (by decide : (0 : Fin 6) < 1)]; norm_num [A]
    · refine ⟨Finset.card_pair (by decide : (1 : Fin 6) ≠ 2), ?_⟩
      rw [det_orderedSubmatrix_pair A (by decide : (1 : Fin 6) < 2)]; norm_num [A]
    · refine ⟨Finset.card_pair (by decide : (2 : Fin 6) ≠ 3), ?_⟩
      rw [det_orderedSubmatrix_pair A (by decide : (2 : Fin 6) < 3)]; norm_num [A]
    · refine ⟨Finset.card_pair (by decide : (3 : Fin 6) ≠ 4), ?_⟩
      rw [det_orderedSubmatrix_pair A (by decide : (3 : Fin 6) < 4)]; norm_num [A]
    · refine ⟨Finset.card_pair (by decide : (4 : Fin 6) ≠ 5), ?_⟩
      rw [det_orderedSubmatrix_pair A (by decide : (4 : Fin 6) < 5)]; norm_num [A]
    · refine ⟨Finset.card_pair (by decide : (0 : Fin 6) ≠ 5), ?_⟩
      rw [det_orderedSubmatrix_pair A (by decide : (0 : Fin 6) < 5)]; norm_num [A]
  have hF : SatisfiesFlipCondition A facets := by
    intro I hI J hJ i j hIJ hJI
    have hcard_inter : (I ∩ J).card = 1 := by
      have hIcard : I.card = 2 := hpm.2.1 I hI
      have hsum := Finset.card_sdiff_add_card_inter I J
      rw [hIJ, Finset.card_singleton, hIcard] at hsum; omega
    obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp hcard_inter
    let φ : Fin 2 → ℝ := ![-A 1 k, A 0 k]
    refine ⟨φ, fun l hl ↦ ?_, ?_⟩
    · have hlk : l = k := Finset.mem_singleton.mp (hk_eq ▸ hl)
      subst hlk
      simp [φ, dotProduct, Matrix.col_apply, Fin.sum_univ_two]; ring
    · have htriple : (i, j, k) ∈ ({(0, 2, 1), (2, 0, 1), (1, 3, 2), (3, 1, 2),
          (2, 4, 3), (4, 2, 3), (3, 5, 4), (5, 3, 4),
          (4, 0, 5), (0, 4, 5), (5, 1, 0), (1, 5, 0)} : Finset (Fin 6 × Fin 6 × Fin 6)) := by
        revert I J i j k hI hJ hIJ hJI hk_eq
        decide
      have hdot_eval : ∀ x : Fin 6, φ ⬝ᵥ A.col x = -A 1 k * A 0 x + A 0 k * A 1 x := fun x ↦ by
        simp [φ, dotProduct, Matrix.col_apply, Fin.sum_univ_two]
      rw [hdot_eval i, hdot_eval j]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at htriple
      rcases htriple with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        norm_num [A]
  refine ⟨A, facets, hpm, (isChirotopalRealization_iff_flip A facets).mpr ⟨hB, hF⟩, fun hgeo ↦ ?_⟩
  have hinter := hgeo.2.2 {0, 1} (by decide) {3, 4} (by decide)
  have hmem01 : (![1, 1] : Fin 2 → ℝ) ∈ coneOfConfig A {0, 1} := by
    refine ⟨fun k ↦ if k = 0 ∨ k = 1 then 1 else 0, fun k ↦ by dsimp; split_ifs <;> norm_num,
      fun k hk ↦ ?_, ?_⟩
    · have : ¬ (k = 0 ∨ k = 1) := by revert k hk; decide
      simp [this]
    · ext r; fin_cases r <;> simp [Matrix.mulVec, dotProduct, A, Fin.sum_univ_six]
  have hmem34 : (![1, 1] : Fin 2 → ℝ) ∈ coneOfConfig A {3, 4} := by
    refine ⟨fun k ↦ if k = 3 ∨ k = 4 then 1 else 0, fun k ↦ by dsimp; split_ifs <;> norm_num,
      fun k hk ↦ ?_, ?_⟩
    · have : ¬ (k = 3 ∨ k = 4) := by revert k hk; decide
      simp [this]
    · ext r; fin_cases r <;> simp [Matrix.mulVec, dotProduct, A, Fin.sum_univ_six]
  have hmem_empty : (![1, 1] : Fin 2 → ℝ) ∈ coneOfConfig A ({0, 1} ∩ {3, 4}) :=
    hinter ▸ ⟨hmem01, hmem34⟩
  have hempty : ({0, 1} : Finset (Fin 6)) ∩ {3, 4} = ∅ := by decide
  rw [hempty] at hmem_empty
  obtain ⟨c, -, hcsupp, hceq⟩ := hmem_empty
  have hc0 : c = 0 := funext fun k ↦ hcsupp k (Finset.notMem_empty k)
  rw [hc0, Matrix.mulVec_zero] at hceq
  have h01 := congr_fun hceq 0
  norm_num at h01

end ConcreteWitnesses

end OrientedMatroid
