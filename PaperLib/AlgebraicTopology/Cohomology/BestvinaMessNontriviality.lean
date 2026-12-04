module

public import PaperLib.AlgebraicTopology.Cohomology.CompactificationSkeleton
public import PaperLib.AlgebraicTopology.SimplicialComplex.RipsRetraction
import PaperLib.AlgebraicTopology.Cohomology.AlexandroffDimension
import PaperLib.AlgebraicTopology.Cohomology.ASHomotopyInvariance
import PaperLib.AlgebraicTopology.Cohomology.ASTautnessExcision
import PaperLib.AlgebraicTopology.Cohomology.BoundaryDimension
import PaperLib.AlgebraicTopology.Cohomology.CocompactSimpContraction
import PaperLib.AlgebraicTopology.Cohomology.CompactificationSimpBridge
import PaperLib.AlgebraicTopology.Cohomology.CoveringDimVanishing
import PaperLib.AlgebraicTopology.Cohomology.RipsCompactificationContraction

/-!
# Bestvina–Mess Boundary Cohomology Nontriviality

This module completes the unconditional proof of Bestvina–Mess boundary cohomology
(Bestvina–Mess 1991, Corollary 1.4): for an infinite, connected, locally finite, Gromov hyperbolic
simple graph `X` admitting a cocompact isometric action of a group `G`, and every basepoint
`oX : X.WithGraphDist`, there exists `m : ℕ` satisfying
`Metric.HasBestvinaMessBoundaryCohomology X.WithGraphDist oX m`.

The proof runs on the Rips complex `R = X.ripsComplex d` (for `d ≥ d₀` from
`PaperLib.exists_zSetContraction_gromovCompactification_ripsComplex`) and transfers to
`X.WithGraphDist` along the boundary homeomorphism induced by the quasi-isometry
`SimpleGraph.isQuasiIsometry_withGraphDist_ripsComplex`:
1. `Z = Metric.GromovBoundary oR` is compact metrizable (via `Metric.metricSpaceOfVisualDist`),
   nontrivial (`PaperLib.nontrivial_gromovBoundary_of_infinite_cocompact`), and has finite covering
   dimension (`PaperLib.hasFiniteCoveringDim_gromovBoundary_of_cocompact`), so
   `coveringDim Z = ↑n` for a unique `n : ℕ`. Setting `m := n + 1` gives `1 ≤ m`,
   `coveringDim Z = ↑(m - 1)`, and `Subsingleton (ReducedASCohomology Z k)` for all `k > n`
   (`PaperLib.subsingleton_reducedASCohomology_of_hasCoveringDimLE`).
2. When `n = 0`, `Nontrivial (ReducedASCohomology Z 0)` follows directly from
   `PaperLib.nontrivial_reducedASCohomology_zero_of_hasCoveringDimLE_zero`.
3. When `n ≥ 1`, assuming `Subsingleton (ReducedASCohomology Z n)` leads to a contradiction via the
   Bestvina–Mess two-step diagram chase:
   - Contractibility of `Y = Metric.GromovCompactification oR` and the pair exact sequence for
     `(Y, Z_Y)` yield `Subsingleton (RelASCohomology Y Z_Y (k + 1))` for all `k ≥ n`, hence
     `Subsingleton (CompactSimpCohomology _ _ (k + 1))` for all `k ≥ n`
     (`PaperLib.subsingleton_compactSimpCohomology_of_subsingleton_relASCohomology`).
   - Alexandroff's cohomological dimension theorem
     (`PaperLib.exists_isClosed_nontrivial_relASCohomology_of_coveringDim_eq_succ`) and point
     localization (`PaperLib.exists_point_nonzero_local_relASCohomology`) produce a boundary point
     `ξ ∈ Z` and an open neighborhood `U_Z` of `ξ` whose local restriction maps are nonzero.
   - Column 1 (`Z`-set contraction `H : I × Y → Y`) shrinks an ambient open neighborhood `U` of
     `inr oR ξ` to `U' ⊆ U` with `H^n_AS(Y, U'ᶜ) → H^n_AS(Y, Uᶜ)` identically zero.
   - Column 2 (`PaperLib.relASCohomologyIncl_eq_zero_of_combNbhd_subset`) shrinks `U'` further to
     `V ⊆ U'` with `H^{n+1}_AS(Y, Z_Y ∪ Vᶜ) → H^{n+1}_AS(Y, Z_Y ∪ U'ᶜ)` identically zero.
   - Naturality and exactness of the closed triple `(Y, Z_Y ∪ Wᶜ, Wᶜ)` together with closed
     excision `H^n_AS(Z_Y ∪ Wᶜ, Wᶜ) ≃+ H^n_AS(Z, (inr⁻¹ W)ᶜ)` force the restriction
     `H^n_AS(Z, V_Zᶜ) → H^n_AS(Z, U_Zᶜ)` to be zero, contradicting point localization.

## Main declarations

- `PaperLib.exists_hasBestvinaMessBoundaryCohomology`: Bestvina–Mess boundary cohomology for
  infinite connected locally finite cocompact Gromov hyperbolic graphs.

## References

- M. Bestvina and G. Mess, *The boundary of negatively curved groups*, *J. Amer. Math. Soc.*
  4(3) (1991), 469–481, Proposition 2.2, Section 2, and Corollary 1.4.
-/

public section

open Set Topology AlgebraicTopology TauCeti

namespace PaperLib

universe u v

section Helpers

private lemma isRoughlyGeodesicFrom_of_isRoughlyGeodesic' {X : Type*} [PseudoMetricSpace X]
    [Metric.IsRoughlyGeodesic X] (o : X) : Metric.IsRoughlyGeodesicFrom o := by
  obtain ⟨c, hc⟩ := Metric.IsRoughlyGeodesic.exists_isRoughlyGeodesicWith (X := X)
  refine ⟨2 * (3 * c + 1), Metric.IsRoughlyGeodesicFromWith.of_rough_between
    (by linarith [hc.nonneg]) fun x r hr hrx ↦ ?_⟩
  obtain ⟨N, γ, hγ0, hγN, hγ⟩ := hc.2 o x
  let k : ℕ := min ⌊r⌋₊ N; have hk_le : k ≤ N := min_le_right _ _
  have h0N := abs_sub_le_iff.mp (hγ (Nat.zero_le N) le_rfl)
  rw [hγ0, hγN, Nat.cast_zero, sub_zero] at h0N
  have h0k := abs_sub_le_iff.mp (hγ (Nat.zero_le k) hk_le)
  rw [hγ0, Nat.cast_zero, sub_zero] at h0k
  have hkN := abs_sub_le_iff.mp (hγ hk_le le_rfl); rw [hγN] at hkN
  have hk_hi : (k : ℝ) ≤ r := (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hr)
  have hk_lo : r - (c + 1) ≤ (k : ℝ) := by
    rcases le_total ⌊r⌋₊ N with hle | hle
    · rw [show k = ⌊r⌋₊ from min_eq_left hle]; linarith [Nat.lt_floor_add_one r, hc.nonneg]
    · rw [show k = N from min_eq_right hle]; linarith
  exact ⟨γ k, by linarith, by linarith [hc.nonneg], by linarith⟩

private lemma hasBestvinaMessBoundaryCohomology_of_homeomorph' {X₁ X₂ : Type*}
    [PseudoMetricSpace X₁] [PseudoMetricSpace X₂]
    [Metric.IsGromovHyperbolic X₁] [Metric.IsGromovHyperbolic X₂]
    {o₁ : X₁} {o₂ : X₂} {m : ℕ}
    (e : Metric.GromovBoundary o₁ ≃ₜ Metric.GromovBoundary o₂)
    (h : Metric.HasBestvinaMessBoundaryCohomology X₂ o₂ m) :
    Metric.HasBestvinaMessBoundaryCohomology X₁ o₁ m := by
  refine ⟨h.1, e.coveringDim_congr.trans h.2.1, ?_, fun k hk ↦ ?_⟩
  · have _ := h.2.2.1
    exact (e.reducedASCohomologyEquiv (m - 1)).injective.nontrivial
  · have _ := h.2.2.2 k hk
    exact (e.reducedASCohomologyEquiv k).symm.injective.subsingleton

private lemma subsingleton_relASCohomology_empty_of_subsingleton_asCohomology
    {T : Type u} [TopologicalSpace T] {k : ℕ}
    (hT : Subsingleton (ASCohomology T k)) :
    Subsingleton (RelASCohomology T ∅ k) := by
  refine subsingleton_of_forall_eq 0 fun α ↦ ?_
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup T ∅ k) α
  let cAbs : asCocycleSubgroup T k := ⟨c.1.1, congrArg Subtype.val c.2⟩
  have hcAbs0 : QuotientAddGroup.mk' (asCoboundarySubgroup T k) cAbs = 0 := Subsingleton.elim _ _
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hcAbs0
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  cases k with
  | zero =>
    rw [mem_asCoboundarySubgroup_zero_iff] at hcAbs0
    apply AddSubgroup.mem_bot.mpr
    have h0 : c.1.1 = 0 := congrArg Subtype.val hcAbs0
    exact Subtype.ext (Subtype.ext h0)
  | succ q =>
    rw [mem_asCoboundarySubgroup_succ_iff] at hcAbs0
    obtain ⟨b, hb⟩ := hcAbs0
    have hb_rel : b ∈ relASCochainSubgroup T ∅ q := by
      rw [← asRestrict_eq_zero_iff_mem]
      obtain ⟨ψ, rfl⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup T q) b
      change asRestrict T ∅ q (asCochainMk ψ) = 0
      rw [asRestrict_asCochainMk, asCochainMk_eq_zero_iff, isLocallyZeroASCochain_iff_forall]
      intro x; exact x.2.elim
    rw [mem_relASCoboundarySubgroup_succ_iff]
    exact ⟨⟨b, hb_rel⟩, Subtype.ext hb⟩

/-- Pair long exact sequence vanishing: if `H^{k+1}(Y) = 0` and `H^k(B) = 0` for `k ≥ 1` with `B`
closed, then `H^{k+1}_AS(Y, B) = 0`. -/
private lemma subsingleton_relASCohomology_succ_of_subsingleton_reduced
    {Y : Type u} [TopologicalSpace Y] {B : Set Y} (hB : IsClosed B) {m : ℕ}
    (hY : Subsingleton (ReducedASCohomology Y (m + 2)))
    (hB_coh : Subsingleton (ReducedASCohomology B (m + 1))) :
    Subsingleton (RelASCohomology Y B (m + 2)) := by
  have hY0 : Subsingleton (RelASCohomology Y ∅ (m + 2)) :=
    subsingleton_relASCohomology_empty_of_subsingleton_asCohomology hY
  have hB0 : Subsingleton (RelASCohomology B (Subtype.val ⁻¹' (∅ : Set Y)) (m + 1)) :=
    subsingleton_relASCohomology_empty_of_subsingleton_asCohomology hB_coh
  refine subsingleton_of_forall_eq 0 fun α ↦ ?_
  have hincl0 : relASCohomologyIncl (empty_subset B) (m + 2) α = 0 := Subsingleton.elim _ _
  obtain ⟨β, hβ⟩ := (relASTriple_exact_at_YB hB (empty_subset B) (m + 1) α).mp hincl0
  rw [← hβ, Subsingleton.elim β 0, map_zero]

/-- **Column 1 (Z-set Contraction Shrink)**: given a contraction `H : I × Y → Y` of a compact
Hausdorff space `Y` to `y₀` sending `(0, 1] × Y` into `Z_Yᶜ`, every open neighborhood `U` of a
point `p ∈ Z_Y` contains an open neighborhood `U' ⊆ U` of `p` such that
`H^k_AS(Y, U'ᶜ) → H^k_AS(Y, Uᶜ)` is identically zero. -/
private lemma exists_open_subset_relASCohomologyIncl_eq_zero_of_zSetContraction
    {Y : Type u} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {Z_Y : Set Y} {y₀ : Y} (H : C(unitInterval × Y, Y))
    (hH0 : ∀ y : Y, H (0, y) = y) (hH1 : ∀ y : Y, H (1, y) = y₀)
    (hHZ : ∀ (t : unitInterval) (y : Y), t ≠ 0 → H (t, y) ∉ Z_Y)
    {p : Y} (hpZ : p ∈ Z_Y) {U : Set Y} (hUo : IsOpen U) (hpU : p ∈ U) (k : ℕ) :
    ∃ U' : Set Y, IsOpen U' ∧ p ∈ U' ∧ ∃ hU'U : U' ⊆ U,
      ∀ β : RelASCohomology Y U'ᶜ k,
        relASCohomologyIncl (compl_subset_compl.mpr hU'U) k β = 0 := by
  let C : Set Y := (H '' (univ ×ˢ Uᶜ)) ∪ {y₀}
  have hC_closed : IsClosed C := by
    have hcomp : IsCompact (univ ×ˢ Uᶜ : Set (unitInterval × Y)) :=
      (isClosed_univ.prod hUo.isClosed_compl).isCompact
    exact (hcomp.image H.continuous).isClosed.union isClosed_singleton
  have hp_notC : p ∉ C := by
    rintro (⟨⟨t, y⟩, ⟨_, hyU⟩, hEq⟩ | hEq)
    · by_cases ht : t = 0
      · subst ht; rw [hH0] at hEq; exact hyU (hEq ▸ hpU)
      · exact hHZ t y ht (hEq.symm ▸ hpZ)
    · rw [mem_singleton_iff] at hEq
      have h1 : H (1, p) = p := (hH1 p).trans hEq.symm
      exact hHZ 1 p one_ne_zero (h1.symm ▸ hpZ)
  let U' : Set Y := U ∩ Cᶜ
  have hU'o : IsOpen U' := hUo.inter hC_closed.isOpen_compl
  have hpU' : p ∈ U' := ⟨hpU, hp_notC⟩
  have hU'U : U' ⊆ U := inter_subset_left
  have hC_sub_U'c : C ⊆ U'ᶜ := fun y hy hyU' ↦ hyU'.2 hy
  have hHA : ∀ (t : unitInterval) (y : Y), y ∈ Uᶜ → H (t, y) ∈ U'ᶜ := fun t y hy ↦
    hC_sub_U'c (Or.inl ⟨(t, y), ⟨mem_univ t, hy⟩, rfl⟩)
  have hy₀_U'c : y₀ ∈ U'ᶜ := hC_sub_U'c (Or.inr (mem_singleton y₀))
  refine ⟨U', hU'o, hpU', hU'U, fun β ↦ ?_⟩
  have hhom := congrArg (fun f ↦ f β)
    (relASCohomologyMap_eq_of_homotopy (A := Uᶜ) (B := U'ᶜ) hUo.isClosed_compl H hHA k)
  have hmap_eq : ∀ (f₁ f₂ : C(Y, Y)) (hf₁ : f₁ '' Uᶜ ⊆ U'ᶜ) (hf₂ : f₂ '' Uᶜ ⊆ U'ᶜ),
      f₁ = f₂ → relASCohomologyMap f₁ hf₁ k β = relASCohomologyMap f₂ hf₂ k β := by
    rintro f _ _ _ rfl; rfl
  have h0_eq : (⟨fun y ↦ H (0, y), H.continuous.comp (continuous_const.prodMk continuous_id)⟩ :
      C(Y, Y)) = ContinuousMap.id Y := ContinuousMap.ext hH0
  have h1_eq : (⟨fun y ↦ H (1, y), H.continuous.comp (continuous_const.prodMk continuous_id)⟩ :
      C(Y, Y)) = ContinuousMap.const Y y₀ := ContinuousMap.ext hH1
  have hconst_img : ContinuousMap.const Y y₀ '' Uᶜ ⊆ U'ᶜ := by
    rintro _ ⟨_, _, rfl⟩; exact hy₀_U'c
  have hincl_id : relASCohomologyIncl (compl_subset_compl.mpr hU'U) k β =
      relASCohomologyMap (ContinuousMap.id Y)
        (by simpa using compl_subset_compl.mpr hU'U) k β := by
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup Y U'ᶜ k) β
    rw [relASCohomologyIncl_mk, relASCohomologyMap_mk]
  have hHA0 : (⟨fun y ↦ H (0, y),
      H.continuous.comp (continuous_const.prodMk continuous_id)⟩ : C(Y, Y)) '' Uᶜ ⊆ U'ᶜ := by
    rintro _ ⟨y, hy, rfl⟩; exact hHA 0 y hy
  have hHA1 : (⟨fun y ↦ H (1, y),
      H.continuous.comp (continuous_const.prodMk continuous_id)⟩ : C(Y, Y)) '' Uᶜ ⊆ U'ᶜ := by
    rintro _ ⟨y, hy, rfl⟩; exact hHA 1 y hy
  have hlhs : relASCohomologyIncl (compl_subset_compl.mpr hU'U) k β =
      relASCohomologyMap (ContinuousMap.const Y y₀) hconst_img k β := by
    rw [hincl_id, ← hmap_eq _ _ hHA0 _ h0_eq, hhom, hmap_eq _ _ hHA1 _ h1_eq]
  rw [hlhs]
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup Y U'ᶜ k) β
  rw [relASCohomologyMap_mk]
  have hc_const0 : asCochainMap (ContinuousMap.const Y y₀) k c.1.1 = 0 := by
    let cy₀ : C(Y, (U'ᶜ : Set Y)) := ContinuousMap.const Y ⟨y₀, hy₀_U'c⟩
    have hcomp_map : ContinuousMap.const Y y₀ =
        (⟨Subtype.val, continuous_subtype_val⟩ : C((U'ᶜ : Set Y), Y)).comp cy₀ := rfl
    have hfac := DFunLike.congr_fun
      (asCochainMap_comp (⟨Subtype.val, continuous_subtype_val⟩ : C((U'ᶜ : Set Y), Y)) cy₀ k) c.1.1
    rw [hcomp_map, hfac]
    change asCochainMap cy₀ k (asRestrict Y U'ᶜ k c.1.1) = 0
    rw [(asRestrict_eq_zero_iff_mem U'ᶜ k c.1.1).mpr c.1.2, map_zero]
  have hsub0 : (⟨⟨asCochainMap (ContinuousMap.const Y y₀) k c.1.1,
      asCochainMap_mem_relASCochainSubgroup _ hconst_img k c.1.2⟩,
      by rw [mem_relASCocycleSubgroup_iff]; ext1
         change asCoboundary Y k (asCochainMap (ContinuousMap.const Y y₀) k c.1.1) = 0
         rw [hc_const0, map_zero]⟩ : relASCocycleSubgroup Y Uᶜ k) = 0 :=
    Subtype.ext (Subtype.ext hc_const0)
  rw [hsub0, map_zero]

/-- Metric separation inside a Gromov compactification neighborhood of a boundary point `inr o ξ`.
-/
private lemma exists_open_subset_metric_sep_at_inr {X : Type u} [PseudoMetricSpace X]
    [Metric.IsGromovHyperbolic X] (o : X) (ξ : Metric.GromovBoundary o)
    {U' : Set (Metric.GromovCompactification o)} (hU'o : IsOpen U')
    (hξU' : Metric.GromovCompactification.inr o ξ ∈ U') (D : ℕ) :
    ∃ V : Set (Metric.GromovCompactification o), IsOpen V ∧
      Metric.GromovCompactification.inr o ξ ∈ V ∧ V ⊆ U' ∧
      ∀ x y : X, Metric.GromovCompactification.inl o x ∈ V → dist x y ≤ (D : ℝ) →
        Metric.GromovCompactification.inl o y ∈ U' := by
  obtain ⟨r, hr⟩ := Metric.mem_nhds_inr_iff.mp (hU'o.mem_nhds hξU')
  let r' : ℝ := max r 0 + (D : ℝ) + 1
  obtain ⟨W, hWsub, hWo, hξW⟩ := mem_nhds_iff.mp (Metric.gromovNbhd_mem_nhds o ξ r')
  refine ⟨U' ∩ W, hU'o.inter hWo, ⟨hξU', hξW⟩, inter_subset_left, fun x y hxV hxy ↦ hr ?_⟩
  have hxNbhd : Metric.GromovCompactification.inl o x ∈ Metric.gromovNbhd o ξ r' := hWsub hxV.2
  rw [Metric.mem_gromovNbhd_iff] at hxNbhd ⊢
  have hlt : ENNReal.ofReal (max r 0) + ENNReal.ofReal (dist x y) <
      Metric.extGromovProduct o (.inl o y) (.inr o ξ) + ENNReal.ofReal (dist x y) := by
    rw [← ENNReal.ofReal_add (le_max_right r 0) dist_nonneg]
    have hreal : max r 0 + dist x y < r' := by dsimp only [r']; linarith
    have hr'pos : 0 < r' := by dsimp only [r']; positivity
    exact ((ENNReal.ofReal_lt_ofReal_iff hr'pos).mpr hreal).trans
      (hxNbhd.trans_le (Metric.extGromovProduct_inl_le_add_dist o x y (.inr o ξ)))
  have hmax : ENNReal.ofReal (max r 0) < Metric.extGromovProduct o (.inl o y) (.inr o ξ) :=
    (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).mp hlt
  exact (ENNReal.ofReal_le_ofReal (le_max_left r 0)).trans_lt hmax

/-- Closed excision identification
`H^k_AS(Z_Y ∪ Wᶜ, Wᶜ) →+ H^k_AS(Z, (inr o ⁻¹' W)ᶜ)` is bijective for any open `W ⊆ Y`. -/
private lemma boundaryExcisionMap_bijective {X : Type u} [PseudoMetricSpace X]
    [Metric.IsGromovHyperbolic X] (o : X)
    [CompactSpace (Metric.GromovCompactification o)]
    [T2Space (Metric.GromovCompactification o)]
    (W : Set (Metric.GromovCompactification o)) (hWo : IsOpen W) (k : ℕ) :
    let Y := Metric.GromovCompactification o
    let Z := Metric.GromovBoundary o
    let ZY : Set Y := range (Metric.GromovCompactification.inr o)
    let jW : C(Z, (ZY ∪ Wᶜ : Set Y)) :=
      ⟨fun ξ ↦ ⟨Metric.GromovCompactification.inr o ξ, Or.inl ⟨ξ, rfl⟩⟩,
        (Metric.isClosedEmbedding_inr o).continuous.subtype_mk _⟩
    let hjW : jW '' (Metric.GromovCompactification.inr o ⁻¹' W)ᶜ ⊆ Subtype.val ⁻¹' Wᶜ :=
      fun _ ⟨_, hξ, hEq⟩ ↦ hEq ▸ hξ
    Function.Bijective (relASCohomologyMap jW hjW k) := by
  intro Y Z ZY jW hjW
  have hZYclosed : IsClosed ZY := (Metric.isClosedEmbedding_inr o).isClosed_range
  have hTclosed : IsClosed (ZY ∪ Wᶜ) := hZYclosed.union hWo.isClosed_compl
  have _ : CompactSpace (ZY ∪ Wᶜ : Set Y) := isCompact_iff_compactSpace.mp hTclosed.isCompact
  let F₁ : Set (ZY ∪ Wᶜ : Set Y) := Subtype.val ⁻¹' ZY
  let F₂ : Set (ZY ∪ Wᶜ : Set Y) := Subtype.val ⁻¹' Wᶜ
  have hF₁ : IsClosed F₁ := hZYclosed.preimage continuous_subtype_val
  have hF₂ : IsClosed F₂ := hWo.isClosed_compl.preimage continuous_subtype_val
  have hcov : F₁ ∪ F₂ = univ := eq_univ_of_forall fun y ↦ y.2
  have hres_bij : Function.Bijective
      (relASCohomologyRestrict (Z := (ZY ∪ Wᶜ : Set Y)) (A := F₂) (B := F₁) k) :=
    relASCohomologyRestrict_bijective_of_union_eq_univ hF₁ hF₂ hcov k
  -- Homeomorphism `e : Z ≃ₜ F₁` factoring `jW = Subtype.val ∘ e`.
  have hEmb : Topology.IsEmbedding (fun ξ : Z ↦ (⟨⟨Metric.GromovCompactification.inr o ξ,
      Or.inl ⟨ξ, rfl⟩⟩, ⟨ξ, rfl⟩⟩ : F₁)) := by
    have h1 := (Metric.isClosedEmbedding_inr o).isEmbedding
    exact Topology.IsEmbedding.of_comp
      ((h1.continuous.subtype_mk _).subtype_mk _)
      (continuous_subtype_val.comp continuous_subtype_val) h1
  have hSurj : Function.Surjective (fun ξ : Z ↦ (⟨⟨Metric.GromovCompactification.inr o ξ,
      Or.inl ⟨ξ, rfl⟩⟩, ⟨ξ, rfl⟩⟩ : F₁)) := by
    rintro ⟨⟨y, hy⟩, ⟨ξ, hξ⟩⟩
    exact ⟨ξ, Subtype.ext (Subtype.ext hξ)⟩
  let e : Z ≃ₜ F₁ := hEmb.toHomeomorphOfSurjective hSurj
  let eC : C(Z, F₁) := ⟨e, e.continuous⟩
  let eSymmC : C(F₁, Z) := ⟨e.symm, e.symm.continuous⟩
  have he_img : eC '' (Metric.GromovCompactification.inr o ⁻¹' W)ᶜ ⊆
      Subtype.val ⁻¹' F₂ := by
    rintro _ ⟨ξ, hξ, rfl⟩; exact hξ
  have he_symm_img : eSymmC '' (Subtype.val ⁻¹' F₂) ⊆
      (Metric.GromovCompactification.inr o ⁻¹' W)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' : e (e.symm x) = x := e.apply_symm_apply x
    have hval : Metric.GromovCompactification.inr o (e.symm x) = x.1.1 :=
      congrArg (fun u : F₁ ↦ u.1.1) hx'
    exact show Metric.GromovCompactification.inr o (e.symm x) ∉ W by rw [hval]; exact hx
  have he_bij : Function.Bijective (relASCohomologyMap eC he_img k) := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨relASCohomologyMap eSymmC he_symm_img k, fun α ↦ ?_, fun β ↦ ?_⟩
    · have hcomp1 : (eC.comp eSymmC) '' (Subtype.val ⁻¹' F₂) ⊆ Subtype.val ⁻¹' F₂ := by
        rintro _ ⟨x, hx, rfl⟩; exact he_img ⟨_, he_symm_img ⟨x, hx, rfl⟩, rfl⟩
      rw [← relASCohomologyMap_comp eC eSymmC he_img he_symm_img hcomp1 k]
      have hid : eC.comp eSymmC = ContinuousMap.id F₁ :=
        ContinuousMap.ext fun x ↦ e.apply_symm_apply x
      exact (by
        have h : ∀ (f₁ f₂ : C(F₁, F₁)) (hf₁ : f₁ '' (Subtype.val ⁻¹' F₂) ⊆ Subtype.val ⁻¹' F₂)
            (hf₂ : f₂ '' (Subtype.val ⁻¹' F₂) ⊆ Subtype.val ⁻¹' F₂),
            f₁ = f₂ → relASCohomologyMap f₁ hf₁ k α = relASCohomologyMap f₂ hf₂ k α := by
          rintro f _ _ _ rfl; rfl
        rw [h _ (ContinuousMap.id F₁) _ (by simp) hid]
        exact relASCohomologyMap_id _ k α)
    · have hcomp2 : (eSymmC.comp eC) '' (Metric.GromovCompactification.inr o ⁻¹' W)ᶜ ⊆
          (Metric.GromovCompactification.inr o ⁻¹' W)ᶜ := by
        rintro _ ⟨ξ, hξ, rfl⟩; exact he_symm_img ⟨_, he_img ⟨ξ, hξ, rfl⟩, rfl⟩
      rw [← relASCohomologyMap_comp eSymmC eC he_symm_img he_img hcomp2 k]
      have hid : eSymmC.comp eC = ContinuousMap.id Z :=
        ContinuousMap.ext fun ξ ↦ e.symm_apply_apply ξ
      exact (by
        have h : ∀ (f₁ f₂ : C(Z, Z))
            (hf₁ : f₁ '' (Metric.GromovCompactification.inr o ⁻¹' W)ᶜ ⊆
              (Metric.GromovCompactification.inr o ⁻¹' W)ᶜ)
            (hf₂ : f₂ '' (Metric.GromovCompactification.inr o ⁻¹' W)ᶜ ⊆
              (Metric.GromovCompactification.inr o ⁻¹' W)ᶜ),
            f₁ = f₂ → relASCohomologyMap f₁ hf₁ k β = relASCohomologyMap f₂ hf₂ k β := by
          rintro f _ _ _ rfl; rfl
        rw [h _ (ContinuousMap.id Z) _ (by simp) hid]
        exact relASCohomologyMap_id _ k β)
  have hcomp_eq : (relASCohomologyMap jW hjW k : RelASCohomology (ZY ∪ Wᶜ : Set Y) F₂ k → _) =
      (relASCohomologyMap eC he_img k) ∘
        (relASCohomologyRestrict (Z := (ZY ∪ Wᶜ : Set Y)) (A := F₂) (B := F₁) k) := by
    funext α
    exact (relASCohomologyMap_comp_restrict eC he_img jW hjW
      (fun _ ↦ rfl) k α).symm
  rw [hcomp_eq]
  exact he_bij.comp hres_bij

end Helpers

section MainTheorem

/-- **Bestvina–Mess Boundary Cohomology Existence** (Bestvina–Mess 1991, Corollary 1.4): for any
infinite, connected, locally finite, Gromov hyperbolic simple graph `X` admitting a cocompact
isometric action of a group `G`, and every basepoint `oX : X.WithGraphDist`, there exists `m : ℕ`
satisfying `Metric.HasBestvinaMessBoundaryCohomology X.WithGraphDist oX m`. -/
theorem exists_hasBestvinaMessBoundaryCohomology
    {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Infinite V]
    [Metric.IsGromovHyperbolic X.WithGraphDist]
    {G : Type v} [Group G] [MulAction G V] [X.IsIsometricAction G]
    (hcoc : Finite (MulAction.orbitRel.Quotient G V))
    (oX : X.WithGraphDist) :
    ∃ m : ℕ, Metric.HasBestvinaMessBoundaryCohomology X.WithGraphDist oX m := by
  classical
  -- Step 1: Choose `d ≥ d₀ ≥ 1` with a Z-set contraction on `GromovCompactification oR`.
  obtain ⟨d₀, hd₀, hZset⟩ := exists_zSetContraction_gromovCompactification_ripsComplex X
  let d : ℕ := d₀
  have hd : 1 ≤ d := hd₀
  let R := X.ripsComplex d
  have _ : Fact R.oneSkeleton.Connected :=
    ⟨SimpleGraph.oneSkeleton_ripsComplex_connected X hconn.out hd⟩
  have _ : Metric.IsGromovHyperbolic R.oneSkeleton.WithGraphDist :=
    SimpleGraph.isGromovHyperbolic_oneSkeleton_ripsComplex X hd
  let _ : R.oneSkeleton.LocallyFinite := fun v ↦ by
    have hfin := rips_star_finite X d v
    have hsub : R.oneSkeleton.neighborSet v ⊆ ⋃ τ ∈ {τ ∈ R.faces | v ∈ τ}, (τ : Set V) := by
      intro w hw
      have hpair : ({v, w} : Finset V) ∈ R.faces :=
        (AbstractSimplicialComplex.oneSkeleton_adj.mp hw).2
      exact Set.mem_biUnion ⟨hpair, Finset.mem_insert_self v {w}⟩
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
    exact (hfin.biUnion fun τ _ ↦ τ.finite_toSet).subset hsub |>.fintype
  have _ : ProperSpace R.SimplicialMetric :=
    AbstractSimplicialComplex.properSpace_simplicialMetric_of_locallyFinite R
  let oR : R.SimplicialMetric := AbstractSimplicialComplex.SimplicialMetric.vertex R oX.toVert
  have _ : Metric.IsRoughlyGeodesicFrom oR := isRoughlyGeodesicFrom_of_isRoughlyGeodesic' oR
  let Y := Metric.GromovCompactification oR
  let Z := Metric.GromovBoundary oR
  let ZY : Set Y := range (Metric.GromovCompactification.inr oR)
  have _ : CompactSpace Y := Metric.compactSpace_gromovCompactification oR
  have _ : CompactSpace ZY :=
    isCompact_iff_compactSpace.mp (Metric.isClosedEmbedding_inr oR).isClosed_range.isCompact
  let eZY : Z ≃ₜ ZY :=
    (Topology.IsEmbedding.of_comp
      ((Metric.isClosedEmbedding_inr oR).continuous.subtype_mk (fun ξ ↦ ⟨ξ, rfl⟩))
      continuous_subtype_val (Metric.isClosedEmbedding_inr oR).isEmbedding).toHomeomorphOfSurjective
      (fun ⟨_, ξ, hξ⟩ ↦ ⟨ξ, Subtype.ext hξ⟩)
  have _ : CompactSpace Z := eZY.symm.compactSpace
  -- Quasi-isometry homeomorphism `eBdry : GromovBoundary oX ≃ₜ GromovBoundary oR`.
  let ι : X.WithGraphDist → R.SimplicialMetric :=
    fun w ↦ AbstractSimplicialComplex.SimplicialMetric.vertex R w.toVert
  have hιQI : Metric.IsQuasiIsometry (d : ℝ) 3 ι :=
    SimpleGraph.isQuasiIsometry_withGraphDist_ripsComplex X hd
  let eBdry : Metric.GromovBoundary oX ≃ₜ Z := Metric.gromovBoundaryHomeomorph hιQI oX oR
  -- Transfer finite covering dimension and nontriviality from `GromovBoundary oX` to `Z`.
  have hfinDimX : HasFiniteCoveringDim (Metric.GromovBoundary oX) :=
    hasFiniteCoveringDim_gromovBoundary_of_cocompact X hcoc oX
  have _ : Nontrivial (Metric.GromovBoundary oX) :=
    nontrivial_gromovBoundary_of_infinite_cocompact X hcoc oX
  have _ : Nontrivial Z := eBdry.injective.nontrivial
  have hfinDimZ : HasFiniteCoveringDim Z := by
    obtain ⟨D, hD⟩ := hfinDimX
    exact ⟨D, (eBdry.hasCoveringDimLE D).mp hD⟩
  -- Pick the exact covering dimension `n : ℕ` of `Z`, so `m := n + 1`.
  let n : ℕ := Nat.find hfinDimZ
  have hdim_n : HasCoveringDimLE Z n := Nat.find_spec hfinDimZ
  have hcovDimZ : coveringDim Z = (n : WithBot ℕ∞) := by
    refine coveringDim_eq n hdim_n ?_
    cases hn : n with
    | zero => exact hasCoveringDimLT_zero_iff.not.mpr (not_isEmpty_of_nonempty Z)
    | succ k =>
      have hmin := Nat.find_min hfinDimZ (show k < n by omega)
      exact hmin
  refine ⟨n + 1, hasBestvinaMessBoundaryCohomology_of_homeomorph' eBdry
    ⟨Nat.succ_pos n, by simpa using hcovDimZ, ?_, fun k hk ↦ ?_⟩⟩
  · -- Prove `Nontrivial (ReducedASCohomology Z n)`.
    simp only [Nat.add_sub_cancel]
    cases hn : n with
    | zero =>
      rw [hn] at hdim_n
      exact nontrivial_reducedASCohomology_zero_of_hasCoveringDimLE_zero hdim_n
    | succ n' =>
      -- Assume `Subsingleton (ReducedASCohomology Z (n' + 1))` and derive a contradiction.
      by_contra hnot_nt
      have hSub_top : Subsingleton (ReducedASCohomology Z (n' + 1)) :=
        not_nontrivial_iff_subsingleton.mp hnot_nt
      have hSub_Z_ge : ∀ k : ℕ, n' + 1 ≤ k → Subsingleton (ReducedASCohomology Z k) := fun k hk ↦ by
        rcases eq_or_lt_of_le hk with rfl | hlt
        · exact hSub_top
        · exact subsingleton_reducedASCohomology_of_hasCoveringDimLE (hn ▸ hdim_n) hlt
      -- Obtain Z-set contraction `H : I × Y → Y` and contractibility of `Y`.
      obtain ⟨H, hH0, hH1, hH_inl⟩ := hZset d hd le_rfl oR
      have hHZ : ∀ (t : unitInterval) (y : Y), t ≠ 0 → H (t, y) ∉ ZY := by
        intro t y ht ⟨ξ, hξ⟩
        obtain ⟨x, hx⟩ := hH_inl t y ht
        exact Metric.GromovCompactification.inl_ne_inr x ξ (hx.trans hξ.symm)
      have _ : ContractibleSpace Y := (contractible_iff_id_nullhomotopic Y).mpr
        ⟨Metric.GromovCompactification.inl oR oR,
          ⟨{ toContinuousMap := H, map_zero_left := hH0, map_one_left := hH1 }⟩⟩
      have hZY_closed : IsClosed ZY := (Metric.isClosedEmbedding_inr oR).isClosed_range
      have hSub_rel : ∀ k : ℕ, n' + 1 ≤ k → Subsingleton (RelASCohomology Y ZY (k + 1)) := by
        intro k hk
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
        have hY_coh : Subsingleton (ReducedASCohomology Y (j + 2)) :=
          subsingleton_reducedASCohomology_of_contractibleSpace (j + 2)
        have hZ_coh : Subsingleton (ReducedASCohomology Z (j + 1)) := hSub_Z_ge (j + 1) hk
        have hZY_coh : Subsingleton (ReducedASCohomology ZY (j + 1)) :=
          (eZY.reducedASCohomologyEquiv (j + 1)).injective.subsingleton
        exact subsingleton_relASCohomology_succ_of_subsingleton_reduced hZY_closed hY_coh hZY_coh
      have hSub_simp : ∀ k : ℕ, n' + 1 ≤ k →
          Subsingleton (CompactSimpCohomology (isSubcomplex_faces R) (rips_star_finite X d)
            (k + 1)) := fun k hk ↦
        subsingleton_compactSimpCohomology_of_subsingleton_relASCohomology R
          (rips_star_finite X d) oR (k + 1) (hSub_rel k hk)
      -- Column 2 uniform separation radius `D : ℕ`.
      obtain ⟨D, hCol2⟩ :=
        relASCohomologyIncl_eq_zero_of_combNbhd_subset X hcoc d hd oR (n' + 1) hSub_simp
      -- Alexandroff theorem + visual-metric point localization on `Z`.
      have hnot_n' : ¬ HasCoveringDimLE Z n' := Nat.find_min hfinDimZ (by omega)
      obtain ⟨A, hAclosed, hAnt⟩ :=
        exists_isClosed_nontrivial_relASCohomology_of_coveringDim_eq_succ (hn ▸ hdim_n) hnot_n'
      obtain ⟨δR, hδR⟩ :=
        Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := R.SimplicialMetric)
      have hden : 0 < 2 * δR + 1 := by linarith [hδR.nonneg]
      let aR : ℝ := Real.log 2 / (2 * δR + 1)
      have haR : 0 < aR := div_pos (Real.log_pos one_lt_two) hden
      have haδR : 2 * aR * δR ≤ Real.log 2 := by
        have hmul : aR * (2 * δR + 1) = Real.log 2 := div_mul_cancel₀ _ hden.ne'
        nlinarith [hδR.nonneg]
      let _ : MetricSpace Z := Metric.metricSpaceOfVisualDist hδR oR haR haδR
      obtain ⟨ξ, U_Z, hUZo, hξUZ, hloc⟩ :=
        exists_point_nonzero_local_relASCohomology (hn ▸ hdim_n) hAclosed hAnt
      -- Lift `U_Z` to an open neighborhood `U` of `p := inr oR ξ` in `Y`.
      obtain ⟨U, hUo, hUpre⟩ := (Metric.isClosedEmbedding_inr oR).isInducing.isOpen_iff.mp hUZo
      have hpU : Metric.GromovCompactification.inr oR ξ ∈ U := by
        have : ξ ∈ Metric.GromovCompactification.inr oR ⁻¹' U := hUpre.symm ▸ hξUZ
        exact this
      -- Column 1 shrink: `U' ⊆ U` with `H^{n'+1}_AS(Y, U'ᶜ) → H^{n'+1}_AS(Y, Uᶜ)` zero.
      obtain ⟨U', hU'o, hpU', hU'U, hCol1⟩ :=
        exists_open_subset_relASCohomologyIncl_eq_zero_of_zSetContraction H hH0 hH1 hHZ
          ⟨ξ, rfl⟩ hUo hpU (n' + 1)
      -- Column 2 shrink: `V ⊆ U'` with metric separation `D`.
      obtain ⟨V, hVo, hpV, hVU', hsep⟩ :=
        exists_open_subset_metric_sep_at_inr oR ξ hU'o hpU' D
      let V_Z : Set Z := Metric.GromovCompactification.inr oR ⁻¹' V
      have hVZo : IsOpen V_Z := hVo.preimage (Metric.isClosedEmbedding_inr oR).continuous
      have hξVZ : ξ ∈ V_Z := hpV
      have hVZ_UZ : V_Z ⊆ U_Z := by
        rw [← hUpre]; exact preimage_mono (hVU'.trans hU'U)
      obtain ⟨γ_Z, hγ_Z_ne⟩ := hloc V_Z hVZo hξVZ hVZ_UZ
      -- Excision lift of `γ_Z` to `H^{n'+1}_AS(Z_Y ∪ Vᶜ, Vᶜ)`.
      let jV : C(Z, (ZY ∪ Vᶜ : Set Y)) :=
        ⟨fun ζ ↦ ⟨Metric.GromovCompactification.inr oR ζ, Or.inl ⟨ζ, rfl⟩⟩,
          (Metric.isClosedEmbedding_inr oR).continuous.subtype_mk _⟩
      have hjV : jV '' V_Zᶜ ⊆ Subtype.val ⁻¹' Vᶜ := fun _ ⟨_, hζ, hEq⟩ ↦ hEq ▸ hζ
      obtain ⟨γ_V, hγ_V⟩ := (boundaryExcisionMap_bijective oR V hVo (n' + 1)).2 γ_Z
      -- Restrict along `Z_Y ∪ U'ᶜ ⊆ Z_Y ∪ Vᶜ` and `Z_Y ∪ Uᶜ ⊆ Z_Y ∪ U'ᶜ`.
      let incVU' : C((ZY ∪ U'ᶜ : Set Y), (ZY ∪ Vᶜ : Set Y)) :=
        ⟨fun y ↦ ⟨y.1, union_subset_union_right ZY (compl_subset_compl.mpr hVU') y.2⟩,
          continuous_subtype_val.subtype_mk _⟩
      have hincVU' : incVU' '' (Subtype.val ⁻¹' U'ᶜ) ⊆ Subtype.val ⁻¹' Vᶜ := by
        rintro _ ⟨y, hy, rfl⟩; exact compl_subset_compl.mpr hVU' hy
      let γ_U' : RelASCohomology (ZY ∪ U'ᶜ : Set Y) (Subtype.val ⁻¹' U'ᶜ) (n' + 1) :=
        relASCohomologyMap incVU' hincVU' (n' + 1) γ_V
      -- Connecting homomorphism vanishes on `γ_U'` by naturality + Column 2!
      have hZYV_cl : IsClosed (ZY ∪ Vᶜ) := hZY_closed.union hVo.isClosed_compl
      have hZYU'_cl : IsClosed (ZY ∪ U'ᶜ) := hZY_closed.union hU'o.isClosed_compl
      have hδ_zero : relASTripleConnectingHom hZYU'_cl subset_union_right (n' + 1) γ_U' = 0 := by
        have hnat := relASTripleConnectingHom_natural hZYU'_cl hZYV_cl
          subset_union_right subset_union_right (ContinuousMap.id Y)
          (by simpa using union_subset_union_right ZY (compl_subset_compl.mpr hVU'))
          (by simpa using compl_subset_compl.mpr hVU') (n' + 1) γ_V
        have hCol2_app := hCol2 U' V hU'o hVo hVU' hsep
          (relASTripleConnectingHom hZYV_cl subset_union_right (n' + 1) γ_V)
        have hid_incl : relASCohomologyMap (ContinuousMap.id Y)
            (by simpa using union_subset_union_right ZY (compl_subset_compl.mpr hVU')) (n' + 1 + 1)
            (relASTripleConnectingHom hZYV_cl subset_union_right (n' + 1) γ_V) =
            relASCohomologyIncl (union_subset_union_right ZY (compl_subset_compl.mpr hVU'))
              (n' + 1 + 1)
              (relASTripleConnectingHom hZYV_cl subset_union_right (n' + 1) γ_V) := by
          generalize relASTripleConnectingHom hZYV_cl subset_union_right (n' + 1) γ_V = ω
          obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective
            (relASCoboundarySubgroup Y (ZY ∪ Vᶜ) (n' + 1 + 1)) ω
          rw [relASCohomologyMap_mk, relASCohomologyIncl_mk]
        exact hnat.symm.trans (hid_incl.trans hCol2_app)
      -- By exactness of triple `(Y, Z_Y ∪ U'ᶜ, U'ᶜ)`, lift `γ_U'` to `β ∈ H^{n'+1}_AS(Y, U'ᶜ)`.
      obtain ⟨β, hβ⟩ :=
        (relASTriple_exact_at_BA hZYU'_cl subset_union_right (n' + 1) γ_U').mp hδ_zero
      -- Push `γ_U'` further to `Z_Y ∪ Uᶜ`: it is zero by Column 1!
      let incU'U : C((ZY ∪ Uᶜ : Set Y), (ZY ∪ U'ᶜ : Set Y)) :=
        ⟨fun y ↦ ⟨y.1, union_subset_union_right ZY (compl_subset_compl.mpr hU'U) y.2⟩,
          continuous_subtype_val.subtype_mk _⟩
      have hincU'U : incU'U '' (Subtype.val ⁻¹' Uᶜ) ⊆ Subtype.val ⁻¹' U'ᶜ := by
        rintro _ ⟨y, hy, rfl⟩; exact compl_subset_compl.mpr hU'U hy
      have hγ_U_zero : relASCohomologyMap incU'U hincU'U (n' + 1) γ_U' = 0 := by
        rw [← hβ]
        have hcomm : relASCohomologyMap incU'U hincU'U (n' + 1)
            (relASCohomologyRestrict (A := U'ᶜ) (B := ZY ∪ U'ᶜ) (n' + 1) β) =
            relASCohomologyRestrict (A := Uᶜ) (B := ZY ∪ Uᶜ) (n' + 1)
              (relASCohomologyIncl (compl_subset_compl.mpr hU'U) (n' + 1) β) := by
          obtain ⟨c, rfl⟩ :=
            QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup Y U'ᶜ (n' + 1)) β
          rw [relASCohomologyRestrict_mk, relASCohomologyMap_mk, relASCohomologyIncl_mk,
            relASCohomologyRestrict_mk]
          congr 1; apply Subtype.ext; apply Subtype.ext
          dsimp only
          rw [asCochainMap_id]
          change (asCochainMap incU'U (n' + 1)).comp
            (asCochainMap ⟨Subtype.val, continuous_subtype_val⟩ (n' + 1)) c.1.1 =
            asCochainMap ⟨Subtype.val, continuous_subtype_val⟩ (n' + 1) c.1.1
          rw [← asCochainMap_comp]; rfl
        rw [hcomm, hCol1 β, map_zero]
      -- Pull `hγ_U_zero` back to `Z` via `jU` to contradict `hγ_Z_ne`!
      let jU : C(Z, (ZY ∪ Uᶜ : Set Y)) :=
        ⟨fun ζ ↦ ⟨Metric.GromovCompactification.inr oR ζ, Or.inl ⟨ζ, rfl⟩⟩,
          (Metric.isClosedEmbedding_inr oR).continuous.subtype_mk _⟩
      have hjU : jU '' U_Zᶜ ⊆ Subtype.val ⁻¹' Uᶜ := by
        rintro _ ⟨ζ, hζ, rfl⟩
        change Metric.GromovCompactification.inr oR ζ ∉ U
        intro hmem; exact hζ (hUpre ▸ hmem)
      have hfinal : relASCohomologyIncl (compl_subset_compl.mpr hVZ_UZ) (n' + 1) γ_Z = 0 := by
        rw [← hγ_V]
        have hcomp_j : relASCohomologyIncl (compl_subset_compl.mpr hVZ_UZ) (n' + 1)
            (relASCohomologyMap jV hjV (n' + 1) γ_V) =
            relASCohomologyMap jU hjU (n' + 1)
              (relASCohomologyMap incU'U hincU'U (n' + 1) γ_U') := by
          dsimp only [γ_U']
          obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective
            (relASCoboundarySubgroup (ZY ∪ Vᶜ : Set Y) (Subtype.val ⁻¹' Vᶜ) (n' + 1)) γ_V
          rw [relASCohomologyMap_mk, relASCohomologyIncl_mk, relASCohomologyMap_mk,
            relASCohomologyMap_mk, relASCohomologyMap_mk]
          congr 1; apply Subtype.ext; apply Subtype.ext
          dsimp only
          rw [asCochainMap_id]
          change asCochainMap jV (n' + 1) c.1.1 =
            (asCochainMap jU (n' + 1)).comp
              ((asCochainMap incU'U (n' + 1)).comp (asCochainMap incVU' (n' + 1))) c.1.1
          rw [← asCochainMap_comp, ← asCochainMap_comp]; rfl
        rw [hcomp_j, hγ_U_zero, map_zero]
      exact hγ_Z_ne hfinal
  · -- Vanishing above `n`: `k > n` implies `Subsingleton (ReducedASCohomology Z k)`.
    exact subsingleton_reducedASCohomology_of_hasCoveringDimLE hdim_n (by omega)

end MainTheorem

end PaperLib
