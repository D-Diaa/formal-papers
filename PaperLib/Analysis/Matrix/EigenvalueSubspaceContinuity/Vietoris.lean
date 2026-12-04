/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.EigenvalueSubspaceContinuity.Projector
public import PaperLib.Analysis.Matrix.EigenvalueSubspaceContinuity.SymMatrix
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.Sets.VietorisTopology

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Hemicontinuity, Vietoris Continuity, and Rayleigh-Form Continuity of Eigenspaces

Upper hemicontinuity of unit merged eigenspaces `Matrix.normMergedEigenspaceMap` and degenerate
singleton eigenspaces `Matrix.normEigenspaceIncMap` at any isolated eigenvalue cluster, lower
hemicontinuity and full Vietoris continuity into `TopologicalSpace.Compacts` when
`spectralSaturation hA I = I`, continuity of Rayleigh-form suprema and infima over unit merged
eigenspaces, and concrete `Fin 2` and `Fin 3` sharpness and non-vacuity witnesses.

## Main declarations

- `Matrix.normMergedEigenspaceMap`, `Matrix.normEigenspaceIncMap`,
  `Matrix.normMergedEigenspaceCompacts`.
- `Matrix.upperHemicontinuousWithinAt_normMergedEigenspace`,
  `Matrix.upperHemicontinuousWithinAt_normEigenspaceInc`,
  `Matrix.lowerHemicontinuousWithinAt_normMergedEigenspace`,
  `Matrix.continuousWithinAt_normMergedEigenspace`.
- `Matrix.continuousWithinAt_sSup_inner_normMergedEigenspace`,
  `Matrix.continuousWithinAt_sInf_inner_normMergedEigenspace`.
- `Matrix.not_lowerHemicontinuousWithinAt_normEigenspaceInc_fin_two`,
  `Matrix.nontrivial_separated_cluster_continuity_witness`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace Matrix Real

namespace Matrix

section HemicontinuityAndRayleigh

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma norm_smul_inv_sub_le_four_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {w y : E} (hw : ‖w‖ = 1) (hyw : ‖y - w‖ ≤ 1 / 2) :
    ‖‖y‖⁻¹ • y - w‖ ≤ 4 * ‖y - w‖ ∧ ‖‖y‖⁻¹ • y‖ = 1 := by
  have h1 : 1 - ‖y - w‖ ≤ ‖y‖ := by
    have htr : ‖w‖ ≤ ‖w - y‖ + ‖y‖ := by simpa using norm_add_le (w - y) y
    rw [hw, norm_sub_rev] at htr
    linarith
  have hy_ge : 1 / 2 ≤ ‖y‖ := by linarith
  have hy_pos : 0 < ‖y‖ := by linarith
  have hnorm1 : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
  refine ⟨?_, hnorm1⟩
  have hsplit : ‖y‖⁻¹ • y - w = ‖y‖⁻¹ • (y - w) + (‖y‖⁻¹ - 1) • w := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  have hinv_sub : |‖y‖⁻¹ - 1| = ‖y‖⁻¹ * |1 - ‖y‖| := by
    have hmul : ‖y‖⁻¹ - 1 = ‖y‖⁻¹ * (1 - ‖y‖) := by
      rw [mul_sub, mul_one, inv_mul_cancel₀ hy_pos.ne']
    rw [hmul, abs_mul, abs_of_pos (inv_pos.mpr hy_pos)]
  have habs_norm : |1 - ‖y‖| ≤ ‖y - w‖ := by
    rw [← hw, abs_sub_comm]
    simpa [dist_eq_norm] using abs_norm_sub_norm_le y w
  calc ‖‖y‖⁻¹ • y - w‖
      = ‖‖y‖⁻¹ • (y - w) + (‖y‖⁻¹ - 1) • w‖ := by rw [hsplit]
    _ ≤ ‖‖y‖⁻¹ • (y - w)‖ + ‖(‖y‖⁻¹ - 1) • w‖ := norm_add_le _ _
    _ = ‖y‖⁻¹ * ‖y - w‖ + |‖y‖⁻¹ - 1| * ‖w‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_pos)]
    _ = ‖y‖⁻¹ * ‖y - w‖ + ‖y‖⁻¹ * |1 - ‖y‖| := by rw [hinv_sub, hw, mul_one]
    _ ≤ 2 * ‖y - w‖ + 2 * ‖y - w‖ := by
        have hinv_le : ‖y‖⁻¹ ≤ 2 := by
          rw [inv_le_iff_one_le_mul₀ hy_pos]
          linarith
        gcongr
    _ = 4 * ‖y - w‖ := by ring

/-- Totalized unit merged eigenspace correspondence on `{B | B.IsHermitian}`. -/
noncomputable def normMergedEigenspaceMap (I : Set (Fin (Fintype.card ι)))
    (B : Matrix ι ι ℝ) : Set (EuclideanSpace ℝ ι) := by
  classical
  exact if hB : B.IsHermitian then normMergedEigenspace hB I else ∅

theorem normMergedEigenspaceMap_of_isHermitian (I : Set (Fin (Fintype.card ι)))
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    normMergedEigenspaceMap I B = normMergedEigenspace hB I := by
  classical
  exact dite_eq_left hB

/-- Totalized unit `p`-th ascending eigenspace correspondence on `{B | B.IsHermitian}`. -/
noncomputable def normEigenspaceIncMap (p : Fin (Fintype.card ι))
    (B : Matrix ι ι ℝ) : Set (EuclideanSpace ℝ ι) := by
  classical
  exact if hB : B.IsHermitian then normEigenspaceInc hB p else ∅

theorem normEigenspaceIncMap_of_isHermitian (p : Fin (Fintype.card ι))
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    normEigenspaceIncMap p B = normEigenspaceInc hB p := by
  classical
  exact dite_eq_left hB

@[simp]
theorem normMergedEigenspaceMap_singleton (p : Fin (Fintype.card ι)) (B : Matrix ι ι ℝ) :
    normMergedEigenspaceMap {p} B = normEigenspaceIncMap p B := by
  dsimp [normMergedEigenspaceMap, normEigenspaceIncMap]
  split_ifs <;> simp

/-- Compact-valued Vietoris correspondence for `normMergedEigenspace` on `{B | B.IsHermitian}`. -/
noncomputable def normMergedEigenspaceCompacts (I : Set (Fin (Fintype.card ι)))
    (B : Matrix ι ι ℝ) : TopologicalSpace.Compacts (EuclideanSpace ℝ ι) := by
  classical
  exact if hB : B.IsHermitian then
    ⟨normMergedEigenspace hB I, isCompact_normMergedEigenspace hB I⟩
  else ⊥

theorem coe_normMergedEigenspaceCompacts_of_isHermitian (I : Set (Fin (Fintype.card ι)))
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    (normMergedEigenspaceCompacts I B : Set (EuclideanSpace ℝ ι)) =
      normMergedEigenspace hB I := by
  classical
  rw [normMergedEigenspaceCompacts, dite_eq_left hB]
  rfl

theorem coe_normMergedEigenspaceCompacts_eq_map (I : Set (Fin (Fintype.card ι)))
    (B : Matrix ι ι ℝ) :
    (normMergedEigenspaceCompacts I B : Set (EuclideanSpace ℝ ι)) =
      normMergedEigenspaceMap I B := by
  dsimp [normMergedEigenspaceCompacts, normMergedEigenspaceMap]
  split_ifs <;> simp

/-- **Upper hemicontinuity of `normMergedEigenspace`**: whenever `I` is spectrally isolated at `A`
with gap `δ > 0` (even when `I` is not saturated), `normMergedEigenspaceMap I` is upper
hemicontinuous at `A` within `{B | B.IsHermitian}`. -/
theorem upperHemicontinuousWithinAt_normMergedEigenspace {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (I : Set (Fin (Fintype.card ι))) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ p ∈ I, ∀ q ∉ spectralSaturation hA I,
      δ ≤ |hA.eigenvaluesInc p - hA.eigenvaluesInc q|) :
    UpperHemicontinuousWithinAt (normMergedEigenspaceMap I)
      {B : Matrix ι ι ℝ | B.IsHermitian} A := by
  rw [upperHemicontinuousWithinAt_iff_forall_isOpen]
  intro V hV hAV
  rw [normMergedEigenspaceMap_of_isHermitian I hA] at hAV
  set S := spectralSaturation hA I
  have hSV : normMergedEigenspace hA S ⊆ V := by rwa [normMergedEigenspace_spectralSaturation]
  obtain ⟨ε, hε, hthick⟩ :=
    (isCompact_normMergedEigenspace hA S).exists_thickening_subset_open hV hSV
  let ε₁ : ℝ := min ε (1 / 2)
  have hε₁ : 0 < ε₁ := lt_min hε (by positivity)
  filter_upwards [eventually_norm_starProjection_mergedEigenspace_sub_lt hA I hδ hgap
    (by positivity : 0 < ε₁ / 5)] with B ⟨hB, hproj_lt⟩
  rw [normMergedEigenspaceMap_of_isHermitian I hB]
  intro v hv
  obtain ⟨hv_sub, hv_norm⟩ := (mem_normMergedEigenspace_iff hB S).mp
    (normMergedEigenspace_mono hB (subset_spectralSaturation hA I) hv)
  let y : EuclideanSpace ℝ ι := (mergedEigenspace hA S).starProjection v
  have hyv_eq : y - v =
      ((mergedEigenspace hA S).starProjection - (mergedEigenspace hB S).starProjection) v := by
    simp [y, Submodule.starProjection_eq_self_iff.mpr hv_sub]
  have hyv_lt : ‖y - v‖ < ε₁ / 5 := by
    dsimp [S] at hyv_eq
    rw [hyv_eq]
    exact (ContinuousLinearMap.le_opNorm _ v).trans_lt (by simpa [hv_norm] using hproj_lt)
  have hε₁_half : ε₁ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨hwv_le, hw_norm⟩ := norm_smul_inv_sub_le_four_mul (y := y) hv_norm (by linarith)
  let w : EuclideanSpace ℝ ι := ‖y‖⁻¹ • y
  have hw_mem : w ∈ normMergedEigenspace hA S :=
    (mem_normMergedEigenspace_iff hA S).mpr
      ⟨Submodule.smul_mem _ _ ((mergedEigenspace hA S).starProjection_apply_mem v), hw_norm⟩
  have hdist_vw : dist v w < ε := by
    rw [dist_comm, dist_eq_norm]
    have hε₁_le : ε₁ ≤ ε := min_le_left _ _
    linarith
  exact hthick (Metric.mem_thickening_iff.mpr ⟨w, hw_mem, hdist_vw⟩)

/-- **Upper hemicontinuity of `normEigenspaceInc`** at any isolated eigenvalue (including
repeated/degenerate eigenvalues with multiplicity > 1). -/
theorem upperHemicontinuousWithinAt_normEigenspaceInc {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (p : Fin (Fintype.card ι)) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ q ∉ spectralSaturation hA {p},
      δ ≤ |hA.eigenvaluesInc p - hA.eigenvaluesInc q|) :
    UpperHemicontinuousWithinAt (normEigenspaceIncMap p)
      {B : Matrix ι ι ℝ | B.IsHermitian} A := by
  have h := upperHemicontinuousWithinAt_normMergedEigenspace hA {p} hδ
    (fun p' hp' q hq ↦ by rw [Set.mem_singleton_iff.mp hp']; exact hgap q hq)
  convert h using 1
  ext B v
  rw [normMergedEigenspaceMap_singleton]

/-- **Lower hemicontinuity of `normMergedEigenspace`** when `I` is saturated
(`spectralSaturation hA I = I`) and spectrally isolated at `A` with gap `δ > 0`. -/
theorem lowerHemicontinuousWithinAt_normMergedEigenspace {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (I : Set (Fin (Fintype.card ι))) {δ : ℝ} (hδ : 0 < δ)
    (hsat : spectralSaturation hA I = I)
    (hgap : ∀ p ∈ I, ∀ q ∉ I, δ ≤ |hA.eigenvaluesInc p - hA.eigenvaluesInc q|) :
    LowerHemicontinuousWithinAt (normMergedEigenspaceMap I)
      {B : Matrix ι ι ℝ | B.IsHermitian} A := by
  rw [lowerHemicontinuousWithinAt_iff]
  intro V hV ⟨v₀, hv₀A, hv₀V⟩
  rw [normMergedEigenspaceMap_of_isHermitian I hA] at hv₀A
  obtain ⟨hv₀_sub, hv₀_norm⟩ := (mem_normMergedEigenspace_iff hA I).mp hv₀A
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV v₀ hv₀V
  let ε₁ : ℝ := min ε (1 / 2)
  have hε₁ : 0 < ε₁ := lt_min hε (by positivity)
  have hgap' : ∀ p ∈ I, ∀ q ∉ spectralSaturation hA I,
      δ ≤ |hA.eigenvaluesInc p - hA.eigenvaluesInc q| := fun p hp q hq ↦ hgap p hp q (hsat ▸ hq)
  filter_upwards [eventually_norm_starProjection_mergedEigenspace_sub_lt hA I hδ hgap'
    (by positivity : 0 < ε₁ / 5)] with B ⟨hB, hproj_lt⟩
  rw [hsat] at hproj_lt
  let y : EuclideanSpace ℝ ι := (mergedEigenspace hB I).starProjection v₀
  have hyv_eq : y - v₀ =
      ((mergedEigenspace hB I).starProjection - (mergedEigenspace hA I).starProjection) v₀ := by
    simp [y, Submodule.starProjection_eq_self_iff.mpr hv₀_sub]
  have hyv_lt : ‖y - v₀‖ < ε₁ / 5 := by
    rw [hyv_eq]
    exact (ContinuousLinearMap.le_opNorm _ v₀).trans_lt
      (by simpa [hv₀_norm, norm_sub_rev] using hproj_lt)
  have hε₁_half : ε₁ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨hvv₀_le, hv_norm⟩ := norm_smul_inv_sub_le_four_mul (y := y) hv₀_norm (by linarith)
  let v : EuclideanSpace ℝ ι := ‖y‖⁻¹ • y
  have hv_mem : v ∈ normMergedEigenspaceMap I B := by
    rw [normMergedEigenspaceMap_of_isHermitian I hB, mem_normMergedEigenspace_iff]
    exact ⟨Submodule.smul_mem _ _ ((mergedEigenspace hB I).starProjection_apply_mem v₀), hv_norm⟩
  have hv_ball : v ∈ Metric.ball v₀ ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hε₁_le : ε₁ ≤ ε := min_le_left _ _
    linarith
  exact ⟨v, hv_mem, hball hv_ball⟩

/-- Equivalence between `ContinuousWithinAt` into `TopologicalSpace.Compacts Y` (Vietoris
topology) and joint upper and lower hemicontinuity of the underlying set-valued map. -/
private theorem continuousWithinAt_compacts_iff_hemicontinuousWithinAt
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F : X → TopologicalSpace.Compacts Y} {s : Set X} {x₀ : X} :
    ContinuousWithinAt F s x₀ ↔
      UpperHemicontinuousWithinAt (fun x ↦ (F x : Set Y)) s x₀ ∧
        LowerHemicontinuousWithinAt (fun x ↦ (F x : Set Y)) s x₀ := by
  let _ : TopologicalSpace (Set Y) := TopologicalSpace.vietoris Y
  rw [TopologicalSpace.Compacts.isEmbedding_coe.continuousWithinAt_iff, ContinuousWithinAt,
    tendsto_nhds]
  rw [upperHemicontinuousWithinAt_iff_forall_isOpen, lowerHemicontinuousWithinAt_iff]
  constructor
  · intro h
    refine ⟨fun U hU hFU ↦ ?_, fun V hV hFV ↦ ?_⟩
    · exact h U.powerset (TopologicalSpace.isOpen_generateFrom_of_mem (.inl ⟨U, hU, rfl⟩)) hFU
    · exact h {t | (t ∩ V).Nonempty}
        (TopologicalSpace.isOpen_generateFrom_of_mem (.inr ⟨V, hV, rfl⟩)) hFV
  · rintro ⟨huhc, hlhc⟩ S hS hFS
    revert hFS
    induction hS with
    | basic T hT =>
        intro hFT
        rcases hT with ⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩
        · exact huhc U hU hFT
        · exact hlhc V hV hFT
    | univ => intro _; simp
    | inter T₁ T₂ _ _ ih₁ ih₂ =>
        intro hF
        exact Filter.inter_mem (ih₁ hF.1) (ih₂ hF.2)
    | sUnion 𝒜 _ ih =>
        intro hF
        obtain ⟨T, hT, hFT⟩ := hF
        exact mem_of_superset (ih T hT hFT)
          (Set.preimage_mono (Set.subset_sUnion_of_mem hT))

/-- **Full Vietoris continuity of `normMergedEigenspace`** when `I` is saturated
(`spectralSaturation hA I = I`) and spectrally isolated at `A` with gap `δ > 0`. -/
theorem continuousWithinAt_normMergedEigenspace {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (I : Set (Fin (Fintype.card ι))) {δ : ℝ} (hδ : 0 < δ)
    (hsat : spectralSaturation hA I = I)
    (hgap : ∀ p ∈ I, ∀ q ∉ I, δ ≤ |hA.eigenvaluesInc p - hA.eigenvaluesInc q|) :
    ContinuousWithinAt (normMergedEigenspaceCompacts I)
      {B : Matrix ι ι ℝ | B.IsHermitian} A := by
  rw [continuousWithinAt_compacts_iff_hemicontinuousWithinAt]
  have heq : (fun B ↦ (normMergedEigenspaceCompacts I B : Set (EuclideanSpace ℝ ι))) =
      normMergedEigenspaceMap I := by
    ext B v
    rw [coe_normMergedEigenspaceCompacts_eq_map]
  rw [heq]
  exact ⟨upperHemicontinuousWithinAt_normMergedEigenspace hA I hδ
      (fun p hp q hq ↦ hgap p hp q (hsat ▸ hq)),
    lowerHemicontinuousWithinAt_normMergedEigenspace hA I hδ hsat hgap⟩

private theorem continuousWithinAt_sSup_image_of_hemicontinuousWithinAt
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {Γ : X → Set Y} {f : X → Y → ℝ} {s : Set X} {x₀ : X}
    (hx₀ : x₀ ∈ s)
    (huhc : UpperHemicontinuousWithinAt Γ s x₀)
    (hlhc : LowerHemicontinuousWithinAt Γ s x₀)
    (hne₀ : (Γ x₀).Nonempty)
    (hcomp : ∀ᶠ x in 𝓝[s] x₀, IsCompact (Γ x))
    (hf : ContinuousOn (Function.uncurry f) (s ×ˢ Set.univ)) :
    ContinuousWithinAt (fun x ↦ sSup ((fun y ↦ f x y) '' Γ x)) s x₀ := by
  have hcomp₀ : IsCompact (Γ x₀) := hcomp.self_of_nhdsWithin hx₀
  have hcont_slice : ∀ x ∈ s, ContinuousOn (f x) (Γ x) := fun x hx ↦
    (hf.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y _ ↦ ⟨hx, Set.mem_univ y⟩)).mono (Set.subset_univ _)
  have hf₀ : ContinuousOn (f x₀) (Γ x₀) := hcont_slice x₀ hx₀
  have hbdd₀ : BddAbove ((fun y ↦ f x₀ y) '' Γ x₀) :=
    (hcomp₀.image_of_continuousOn hf₀).bddAbove
  have hbdd : ∀ᶠ x in 𝓝[s] x₀, BddAbove ((fun y ↦ f x y) '' Γ x) := by
    filter_upwards [hcomp, self_mem_nhdsWithin] with x hx_comp hxs
    exact (hx_comp.image_of_continuousOn (hcont_slice x hxs)).bddAbove
  have hne : ∀ᶠ x in 𝓝[s] x₀, (Γ x).Nonempty := by
    have hev := lowerHemicontinuousWithinAt_iff.mp hlhc Set.univ isOpen_univ
      (by simpa using hne₀)
    simpa using hev
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hupper : ∀ᶠ x in 𝓝[s] x₀,
      sSup ((fun y ↦ f x y) '' Γ x) ≤ sSup ((fun y ↦ f x₀ y) '' Γ x₀) + ε / 2 := by
    classical
    have hloc : ∀ y : Γ x₀, ∃ (W_y : Set X) (O_y : Set Y),
        IsOpen W_y ∧ IsOpen O_y ∧ x₀ ∈ W_y ∧ y.1 ∈ O_y ∧
        ∀ x ∈ W_y ∩ s, ∀ y' ∈ O_y, f x y' < sSup ((fun z ↦ f x₀ z) '' Γ x₀) + ε / 2 := by
      intro y
      have hfy_lt : f x₀ y.1 < sSup ((fun z ↦ f x₀ z) '' Γ x₀) + ε / 2 :=
        lt_add_of_le_of_pos (le_csSup hbdd₀ ⟨y.1, y.2, rfl⟩) (half_pos hε)
      have hev := (hf (x₀, y.1) ⟨hx₀, Set.mem_univ y.1⟩).eventually (Iio_mem_nhds hfy_lt)
      rw [nhdsWithin_prod_eq, nhdsWithin_univ] at hev
      obtain ⟨W₀, hW₀, O₀, hO₀, hWO⟩ := Filter.eventually_prod_iff.1 hev
      obtain ⟨W₁, hW₁_open, hx₀W₁, hW₁s⟩ := mem_nhdsWithin.mp hW₀
      obtain ⟨O₁, hO₁, hO₁_open, hyO₁⟩ := mem_nhds_iff.mp hO₀
      exact ⟨W₁, O₁, hW₁_open, hO₁_open, hx₀W₁, hyO₁,
        fun x hx y' hy' ↦ hWO (hW₁s hx) (hO₁ hy')⟩
    choose W_y O_y hW_open hO_open hx₀W hyO hlt using hloc
    obtain ⟨t, ht_cov⟩ := hcomp₀.elim_finite_subcover O_y hO_open
      (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyO ⟨y, hy⟩⟩)
    let W_open : Set X := ⋂ z ∈ t, W_y z
    have hW_mem : W_open ∩ s ∈ 𝓝[s] x₀ := Filter.inter_mem
      (nhdsWithin_le_nhds ((isOpen_biInter_finset fun z _ ↦ hW_open z).mem_nhds
        (Set.mem_iInter₂.mpr fun z _ ↦ hx₀W z))) self_mem_nhdsWithin
    let O : Set Y := ⋃ z ∈ t, O_y z
    have hO_open : IsOpen O := isOpen_biUnion fun z _ ↦ hO_open z
    filter_upwards [hW_mem, huhc.forall_isOpen O hO_open ht_cov, hne] with x hxW hxUO hxne
    refine csSup_le (hxne.image _) ?_
    rintro _ ⟨y', hy', rfl⟩
    obtain ⟨z, hzt, hy'O⟩ := Set.mem_iUnion₂.mp (hxUO hy')
    exact (hlt z x ⟨Set.mem_iInter₂.mp hxW.1 z hzt, hxW.2⟩ y' hy'O).le
  have hlower : ∀ᶠ x in 𝓝[s] x₀,
      sSup ((fun y ↦ f x₀ y) '' Γ x₀) - ε / 2 < sSup ((fun y ↦ f x y) '' Γ x) := by
    obtain ⟨y₀, hy₀, hy₀_max⟩ := hcomp₀.exists_isMaxOn hne₀ hf₀
    have hmax_eq : sSup ((fun y ↦ f x₀ y) '' Γ x₀) = f x₀ y₀ := by
      refine IsGreatest.csSup_eq ⟨⟨y₀, hy₀, rfl⟩, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact hy₀_max hy
    have hlt_y₀ : sSup ((fun y ↦ f x₀ y) '' Γ x₀) - ε / 2 < f x₀ y₀ := by
      rw [hmax_eq]
      linarith
    have hev := (hf (x₀, y₀) ⟨hx₀, Set.mem_univ y₀⟩).eventually (Ioi_mem_nhds hlt_y₀)
    rw [nhdsWithin_prod_eq, nhdsWithin_univ] at hev
    obtain ⟨W, hW, O, hO, hWO⟩ := Filter.eventually_prod_iff.1 hev
    obtain ⟨V, hVO, hV_open, hy₀V⟩ := mem_nhds_iff.mp hO
    have hev_U : ∀ᶠ x in 𝓝[s] x₀, (Γ x ∩ V).Nonempty :=
      lowerHemicontinuousWithinAt_iff.mp hlhc V hV_open ⟨y₀, hy₀, hy₀V⟩
    filter_upwards [hW, hev_U, hbdd] with x hxW ⟨y, hyΓ, hyV⟩ hxbdd
    exact (hWO hxW (hVO hyV)).trans_le (le_csSup hxbdd ⟨y, hyΓ, rfl⟩)
  filter_upwards [hupper, hlower] with x hup hlow
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

private lemma continuous_rayleigh_form :
    Continuous (fun p : Matrix ι ι ℝ × EuclideanSpace ℝ ι ↦ ⟪p.2, p.1.toEuclideanLin p.2⟫_ℝ) := by
  have heq : (fun p : Matrix ι ι ℝ × EuclideanSpace ℝ ι ↦ ⟪p.2, p.1.toEuclideanLin p.2⟫_ℝ) =
      fun p ↦ ∑ i : ι, p.2.ofLp i * ∑ j : ι, p.1 i j * p.2.ofLp j := by
    ext ⟨B, v⟩
    simp [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [heq]
  fun_prop

private lemma continuousWithinAt_rayleigh_opt {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (I : Set (Fin (Fintype.card ι))) {δ : ℝ} (hδ : 0 < δ)
    (hsat : spectralSaturation hA I = I)
    (hgap : ∀ p ∈ I, ∀ q ∉ I, δ ≤ |hA.eigenvaluesInc p - hA.eigenvaluesInc q|) (s : ℝ) :
    ContinuousWithinAt
      (fun B : Matrix ι ι ℝ ↦
        sSup ((fun v ↦ s * ⟪v, B.toEuclideanLin v⟫_ℝ) '' normMergedEigenspaceMap I B))
      {B : Matrix ι ι ℝ | B.IsHermitian} A := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · have hconst : ∀ B ∈ {B : Matrix ι ι ℝ | B.IsHermitian},
        sSup ((fun v ↦ s * ⟪v, B.toEuclideanLin v⟫_ℝ) '' normMergedEigenspaceMap ∅ B) = 0 := by
      intro B hB
      rw [normMergedEigenspaceMap_of_isHermitian ∅ hB, normMergedEigenspace_empty]
      simp
    exact (continuousWithinAt_const (b := (0 : ℝ))).congr
      (fun B hB ↦ hconst B hB) (hconst A hA)
  · have huhc := upperHemicontinuousWithinAt_normMergedEigenspace hA I hδ
      (fun p hp q hq ↦ hgap p hp q (hsat ▸ hq))
    have hlhc := lowerHemicontinuousWithinAt_normMergedEigenspace hA I hδ hsat hgap
    have hne₀ : (normMergedEigenspaceMap I A).Nonempty := by
      rw [normMergedEigenspaceMap_of_isHermitian I hA]
      exact nonempty_normMergedEigenspace hA hI
    have hcomp : ∀ᶠ B in 𝓝[{B : Matrix ι ι ℝ | B.IsHermitian}] A,
        IsCompact (normMergedEigenspaceMap I B) := by
      filter_upwards [self_mem_nhdsWithin] with B hB
      rw [normMergedEigenspaceMap_of_isHermitian I hB]
      exact isCompact_normMergedEigenspace hB I
    exact continuousWithinAt_sSup_image_of_hemicontinuousWithinAt hA huhc hlhc hne₀ hcomp
      (continuous_const.mul continuous_rayleigh_form).continuousOn

/-- **Continuity of Rayleigh-form suprema** over `normMergedEigenspace` at a saturated
spectrally isolated cluster `I` of `A` within `{B | B.IsHermitian}`. -/
theorem continuousWithinAt_sSup_inner_normMergedEigenspace {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (I : Set (Fin (Fintype.card ι))) {δ : ℝ} (hδ : 0 < δ)
    (hsat : spectralSaturation hA I = I)
    (hgap : ∀ p ∈ I, ∀ q ∉ I, δ ≤ |hA.eigenvaluesInc p - hA.eigenvaluesInc q|) :
    ContinuousWithinAt
      (fun B : Matrix ι ι ℝ ↦
        sSup ((fun v ↦ ⟪v, B.toEuclideanLin v⟫_ℝ) '' normMergedEigenspaceMap I B))
      {B : Matrix ι ι ℝ | B.IsHermitian} A := by
  simpa using continuousWithinAt_rayleigh_opt hA I hδ hsat hgap 1

/-- **Continuity of Rayleigh-form infima** over `normMergedEigenspace` at a saturated
spectrally isolated cluster `I` of `A` within `{B | B.IsHermitian}`. -/
theorem continuousWithinAt_sInf_inner_normMergedEigenspace {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (I : Set (Fin (Fintype.card ι))) {δ : ℝ} (hδ : 0 < δ)
    (hsat : spectralSaturation hA I = I)
    (hgap : ∀ p ∈ I, ∀ q ∉ I, δ ≤ |hA.eigenvaluesInc p - hA.eigenvaluesInc q|) :
    ContinuousWithinAt
      (fun B : Matrix ι ι ℝ ↦
        sInf ((fun v ↦ ⟪v, B.toEuclideanLin v⟫_ℝ) '' normMergedEigenspaceMap I B))
      {B : Matrix ι ι ℝ | B.IsHermitian} A := by
  have heq : (fun B : Matrix ι ι ℝ ↦
        sInf ((fun v ↦ ⟪v, B.toEuclideanLin v⟫_ℝ) '' normMergedEigenspaceMap I B)) =
      fun B : Matrix ι ι ℝ ↦
        -sSup ((fun v ↦ (-1 : ℝ) * ⟪v, B.toEuclideanLin v⟫_ℝ) '' normMergedEigenspaceMap I B) := by
    ext B
    rw [Real.sInf_def]
    congr 2
    ext r
    simp [Set.mem_image, neg_eq_iff_eq_neg]
  rw [heq]
  exact (continuousWithinAt_rayleigh_opt hA I hδ hsat hgap (-1)).neg

end HemicontinuityAndRayleigh

section Witnesses

open scoped Matrix.Norms.L2Operator

/-- **Sharpness of spectral saturation for lower hemicontinuity**: at `0`,
the singleton index set `{0}` is not spectrally saturated (`spectralSaturation hA {0} = {0, 1}`),
and `normEigenspaceIncMap 0` fails to be lower hemicontinuous at `0` within
`{B : Matrix (Fin 2) (Fin 2) ℝ | B.IsHermitian}`. -/
theorem not_lowerHemicontinuousWithinAt_normEigenspaceInc_fin_two :
    ¬ LowerHemicontinuousWithinAt
        (normEigenspaceIncMap (⟨0, by simp⟩ : Fin (Fintype.card (Fin 2))))
        {B : Matrix (Fin 2) (Fin 2) ℝ | B.IsHermitian} 0 := by
  intro hlhc
  let k₀ : Fin (Fintype.card (Fin 2)) := ⟨0, by simp⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_mem : e₀ ∈ normEigenspaceIncMap k₀ 0 := by
    rw [normEigenspaceIncMap_of_isHermitian _ Matrix.isHermitian_zero,
      mem_normEigenspaceInc_iff, mem_eigenspaceInc_iff]
    refine ⟨?_, by simp [e₀]⟩
    have h0 : (0 : SymMatrix (Fin 2)) = diagSymMatrix (fun _ : Fin 2 ↦ (0 : ℝ)) := by
      ext i j; simp
    have heig0 : (Matrix.isHermitian_zero :
        Matrix.IsHermitian (0 : Matrix (Fin 2) (Fin 2) ℝ)).eigenvaluesInc k₀ = 0 := by
      change eigValInc (0 : Fin 2) (0 : SymMatrix (Fin 2)) = 0
      rw [h0]
      exact eigValInc_diagSymMatrix monotone_const 0
    rw [heig0, zero_smul]
    ext i
    simp
  have hev := lowerHemicontinuousWithinAt_iff.mp hlhc (Metric.ball e₀ (1 / 2))
    Metric.isOpen_ball ⟨e₀, he₀_mem, Metric.mem_ball_self (by norm_num)⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hB_prop⟩ := hev
  let t : ℝ := min (δ / 8) (1 / 2)
  have ht_pos : 0 < t := lt_min (by positivity) (by norm_num)
  let d : Fin 2 → ℝ := ![t, -t]
  let B : Matrix (Fin 2) (Fin 2) ℝ := (diagSymMatrix d).val
  have hB_herm : B.IsHermitian := SymMatrix.isHermitian (diagSymMatrix d)
  have hB_dist : dist B 0 < δ := by
    rw [dist_zero_right]
    have hop : ‖B‖ ≤ ‖diagSymMatrix d‖ := l2_opNorm_le_symMatrix_norm (diagSymMatrix d)
    have hsym_sq : ‖diagSymMatrix d‖ ^ 2 ≤ (2 * t) ^ 2 := by
      rw [SymMatrix.norm_sq_eq]
      simp only [Fin.sum_univ_two, diagSymMatrix_apply, ↓reduceIte]
      rw [ite_eq_right (by decide : (0 : Fin 2) ≠ 1),
        ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      dsimp [d]
      nlinarith
    have hsym_le : ‖diagSymMatrix d‖ ≤ 2 * t := le_of_sq_le_sq hsym_sq (by positivity)
    have ht_le : t ≤ δ / 8 := min_le_left _ _
    linarith
  obtain ⟨v, hv_mem, hv_ball⟩ := hB_prop hB_dist hB_herm
  rw [normEigenspaceIncMap_of_isHermitian _ hB_herm, mem_normEigenspaceInc_iff,
    mem_eigenspaceInc_iff] at hv_mem
  have hd_anti : Antitone d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [d]
    linarith
  have heig_B0 : hB_herm.eigenvaluesInc k₀ = -t := by
    have h0 := eigenvalues₀_diagSymMatrix_of_antitone hd_anti ⟨1, by simp⟩
    change (SymMatrix.isHermitian (diagSymMatrix d)).eigenvalues₀ ⟨1, by simp⟩ = -t at h0
    exact h0
  have hv0 : v.ofLp 0 = 0 := by
    have hcoord := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) hv_mem.1
    change ((diagSymMatrix d).val.toEuclideanLin v).ofLp 0 =
      (hB_herm.eigenvaluesInc k₀ • v).ofLp 0 at hcoord
    rw [diagSymMatrix_toEuclideanLin_apply, PiLp.smul_apply, smul_eq_mul, heig_B0] at hcoord
    dsimp [d] at hcoord
    nlinarith
  have hnorm_ge : (1 : ℝ) ≤ ‖v - e₀‖ := by
    have hcomp : |(v - e₀).ofLp 0| ≤ ‖v - e₀‖ := PiLp.norm_apply_le (v - e₀) 0
    have hval : |(v - e₀).ofLp 0| = 1 := by
      simp [e₀, hv0]
    linarith
  rw [Metric.mem_ball, dist_eq_norm] at hv_ball
  linarith

/-- **Nontrivial separated-cluster continuity witness on `SymMatrix (Fin 3)`**:
for `A = diag(0, 0, 3)` and cluster `I = {0, 1}`, `I` is spectrally saturated of dimension `2`
with spectral gap `3`, so projector continuity, Vietoris continuity, and Rayleigh-form
`sSup` continuity all hold at `A`. -/
theorem nontrivial_separated_cluster_continuity_witness :
    let d : Fin 3 → ℝ := ![0, 0, 3]
    let A : SymMatrix (Fin 3) := diagSymMatrix d
    let hA : A.val.IsHermitian := SymMatrix.isHermitian A
    let I : Set (Fin (Fintype.card (Fin 3))) := {⟨0, by simp⟩, ⟨1, by simp⟩}
    spectralSaturation hA I = I ∧
      Module.finrank ℝ (mergedEigenspace hA I) = 2 ∧
      ContinuousWithinAt (projMergedEigenspace I)
        {B : Matrix (Fin 3) (Fin 3) ℝ | B.IsHermitian} A.val ∧
      ContinuousWithinAt (normMergedEigenspaceCompacts I)
        {B : Matrix (Fin 3) (Fin 3) ℝ | B.IsHermitian} A.val ∧
      ContinuousWithinAt
        (fun B : Matrix (Fin 3) (Fin 3) ℝ ↦
          sSup ((fun v ↦ ⟪v, B.toEuclideanLin v⟫_ℝ) '' normMergedEigenspaceMap I B))
        {B : Matrix (Fin 3) (Fin 3) ℝ | B.IsHermitian} A.val := by
  intro d A hA I
  have hd_mono : Monotone d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [d]
  have heig0 : hA.eigenvaluesInc ⟨0, by simp⟩ = 0 := by
    change eigValInc 0 A = 0
    rw [eigValInc_diagSymMatrix hd_mono 0]
    rfl
  have heig1 : hA.eigenvaluesInc ⟨1, by simp⟩ = 0 := by
    change eigValInc 1 A = 0
    rw [eigValInc_diagSymMatrix hd_mono 1]
    rfl
  have heig2 : hA.eigenvaluesInc ⟨2, by simp⟩ = 3 := by
    change eigValInc 2 A = 3
    rw [eigValInc_diagSymMatrix hd_mono 2]
    rfl
  have hsat : spectralSaturation hA I = I := by
    refine subset_antisymm ?_ (subset_spectralSaturation hA I)
    intro q hq
    obtain ⟨p, hp, hqp⟩ := (mem_spectralSaturation_iff hA I).mp hq
    fin_cases q
    · exact .inl rfl
    · exact .inr rfl
    · exfalso
      rcases hp with rfl | rfl <;> linarith
  have hgap : ∀ p ∈ I, ∀ q ∉ I, (3 : ℝ) ≤ |hA.eigenvaluesInc p - hA.eigenvaluesInc q| := by
    intro p hp q hq
    fin_cases q
    · exact absurd (.inl rfl) hq
    · exact absurd (.inr rfl) hq
    · rcases hp with rfl | rfl
      · rw [heig0, heig2]; norm_num
      · rw [heig1, heig2]; norm_num
  have hfin : Module.finrank ℝ (mergedEigenspace hA I) = 2 := by
    rw [finrank_mergedEigenspace, hsat]
    have hne : (⟨0, by simp⟩ : Fin (Fintype.card (Fin 3))) ≠ ⟨1, by simp⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    exact Set.ncard_pair hne
  exact ⟨hsat, hfin,
    continuousWithinAt_starProjection_mergedEigenspace_of_saturated hA I (by norm_num) hsat hgap,
    continuousWithinAt_normMergedEigenspace hA I (by norm_num) hsat hgap,
    continuousWithinAt_sSup_inner_normMergedEigenspace hA I (by norm_num) hsat hgap⟩

end Witnesses

end Matrix
