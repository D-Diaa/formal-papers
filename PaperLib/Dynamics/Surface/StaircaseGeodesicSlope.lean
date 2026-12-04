module

public import PaperLib.Dynamics.Surface.LambdaStaircaseGenerators
import all PaperLib.Dynamics.Surface.AffineVeechSymmetry

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.Topology.Connected.Basic

/-!
# Flat Geodesics and Horizontal Seam Crossings on Hooper's `λ`-Staircase

This module develops flat geodesics, cylinder coordinates, and horizontal seam crossing analysis
on `lambdaStaircaseSurface lam hlam` (`2 ≤ lam`), providing the geometric engine for the
Euclidean-algorithm slope reduction of its orientation-preserving affine symmetry group.

## Main results

* `PaperLib.Dynamics.IsFlatGeodesicOn`, `PaperLib.Dynamics.IsFlatGeodesic`,
  `PaperLib.Dynamics.isFlatGeodesic_comp_affine`, `PaperLib.Dynamics.isFlatGeodesicOn_eq_of_eq`:
  flat geodesic curves, affine covariance, and uniqueness on connected intervals.
* `PaperLib.Dynamics.cylPt`, `PaperLib.Dynamics.horizCoreGeodesic`: flat cylinder coordinates
  `(X mod W_n, Y)` on `staircaseHorizCyl n` and periodic horizontal core geodesics.
* `PaperLib.Dynamics.hSeam_crossing_local`, `PaperLib.Dynamics.finite_hCross_Icc`,
  `PaperLib.Dynamics.nonempty_hCross_Ico`, `PaperLib.Dynamics.segment_between_hCross`:
  local crossing structure, finiteness/nonemptiness of horizontal seam crossings on a period, and
  exact cylinder-segment transit formulas between consecutive crossings.

## References

* W. P. Hooper, P. Hubert, and B. Weiss, *Dynamics on the infinite staircase*,
  *Discrete Contin. Dyn. Syst.* **33** (2013), no. 9, 4341–4355,
  DOI `10.3934/dcds.2013.33.4341`.
* W. P. Hooper, *The invariant measures of some infinite interval exchange maps*,
  *Geom. Topol.* **19** (2015), 1895–2038, DOI `10.2140/gt.2015.19.1895`.
-/

public section
noncomputable section

open Complex Filter Function Set Topology TauCeti.RiemannSurface
open scoped ContDiff Manifold

namespace PaperLib.Dynamics
open _root_.Dynamics

/-! ### 1. Flat Geodesics on `lambdaStaircaseSurface` -/

/-- A continuous curve `γ : ℝ → InfiniteStaircaseRegular` is a flat geodesic of velocity `v` on
`s : Set ℝ` if in every chart `lambdaChartIdx lam hlam i` around `γ t₀` (`t₀ ∈ s`), it evolves
locally by `t ↦ φ(γ t₀) + (t - t₀) · vecToComplex v`. -/
@[expose]
def IsFlatGeodesicOn {lam : ℝ} (hlam : 2 ≤ lam) (v : Fin 2 → ℝ) (s : Set ℝ)
    (γ : ℝ → InfiniteStaircaseRegular) : Prop :=
  ContinuousOn γ s ∧ ∀ t₀ ∈ s, ∀ i : ℤ × Fin 4,
    γ t₀ ∈ (lambdaChartIdx lam hlam i).source →
    ∀ᶠ t in 𝓝 t₀, γ t ∈ (lambdaChartIdx lam hlam i).source ∧
      lambdaChartIdx lam hlam i (γ t) =
        lambdaChartIdx lam hlam i (γ t₀) + ((t - t₀ : ℝ) : ℂ) * vecToComplex v

/-- Global flat geodesic on `ℝ`. -/
abbrev IsFlatGeodesic {lam : ℝ} (hlam : 2 ≤ lam) (v : Fin 2 → ℝ)
    (γ : ℝ → InfiniteStaircaseRegular) : Prop :=
  IsFlatGeodesicOn hlam v Set.univ γ

theorem isFlatGeodesicOn_of_exists_chart {lam : ℝ} (hlam : 2 ≤ lam) {v : Fin 2 → ℝ}
    {s : Set ℝ} (hs : IsOpen s) {γ : ℝ → InfiniteStaircaseRegular}
    (hcont : ContinuousOn γ s)
    (hloc : ∀ t₀ ∈ s, ∃ i : ℤ × Fin 4, γ t₀ ∈ (lambdaChartIdx lam hlam i).source ∧
      ∀ᶠ t in 𝓝 t₀, lambdaChartIdx lam hlam i (γ t) =
        lambdaChartIdx lam hlam i (γ t₀) + ((t - t₀ : ℝ) : ℂ) * vecToComplex v) :
    IsFlatGeodesicOn hlam v s γ := by
  refine ⟨hcont, fun t₀ ht₀ j hj ↦ ?_⟩
  obtain ⟨i, hi, heq_i⟩ := hloc t₀ ht₀
  have hcont₀ : ContinuousAt γ t₀ := hcont.continuousAt (hs.mem_nhds ht₀)
  have hmem_i : ∀ᶠ t in 𝓝 t₀, γ t ∈ (lambdaChartIdx lam hlam i).source :=
    hcont₀.preimage_mem_nhds ((lambdaChartIdx lam hlam i).open_source.mem_nhds hi)
  have hmem_j : ∀ᶠ t in 𝓝 t₀, γ t ∈ (lambdaChartIdx lam hlam j).source :=
    hcont₀.preimage_mem_nhds ((lambdaChartIdx lam hlam j).open_source.mem_nhds hj)
  have ht := mem_translationGroupoid_iff.mp
    (flatChart_symm_trans_mem_translationGroupoid
      (isFlatChart_lambdaCarrierChart hlam i) (isFlatChart_lambdaCarrierChart hlam j))
  have hsrc : lambdaChartIdx lam hlam i (γ t₀) ∈
      ((lambdaCarrierChart lam hlam i).symm.trans (lambdaCarrierChart lam hlam j)).source :=
    ⟨(lambdaChartIdx lam hlam i).map_source hi, by
      change (lambdaChartIdx lam hlam i).symm (lambdaChartIdx lam hlam i (γ t₀)) ∈
        (lambdaChartIdx lam hlam j).source
      rwa [(lambdaChartIdx lam hlam i).left_inv hi]⟩
  obtain ⟨c, hc⟩ := ht _ hsrc
  have htend : Tendsto (fun t ↦ lambdaChartIdx lam hlam i (γ t))
      (𝓝 t₀) (𝓝 (lambdaChartIdx lam hlam i (γ t₀))) :=
    ((lambdaChartIdx lam hlam i).continuousOn.continuousAt
      ((lambdaChartIdx lam hlam i).open_source.mem_nhds hi)).comp hcont₀
  have hc_t : ∀ᶠ t in 𝓝 t₀,
      lambdaChartIdx lam hlam j ((lambdaChartIdx lam hlam i).symm
        (lambdaChartIdx lam hlam i (γ t))) = lambdaChartIdx lam hlam i (γ t) + c :=
    htend.eventually hc
  have hc₀ : lambdaChartIdx lam hlam j (γ t₀) = lambdaChartIdx lam hlam i (γ t₀) + c := by
    have h0 := hc.self_of_nhds
    change lambdaChartIdx lam hlam j ((lambdaChartIdx lam hlam i).symm
      (lambdaChartIdx lam hlam i (γ t₀))) = _ at h0
    rwa [(lambdaChartIdx lam hlam i).left_inv hi] at h0
  filter_upwards [hmem_i, hmem_j, heq_i, hc_t] with t hti htj hti_eq hct
  refine ⟨htj, ?_⟩
  rw [(lambdaChartIdx lam hlam i).left_inv hti] at hct
  rw [hct, hti_eq, hc₀]; ring

theorem isFlatGeodesicOn_mono {lam : ℝ} (hlam : 2 ≤ lam) {v : Fin 2 → ℝ}
    {s₁ s₂ : Set ℝ} {γ : ℝ → InfiniteStaircaseRegular}
    (h : IsFlatGeodesicOn hlam v s₂ γ) (hsub : s₁ ⊆ s₂) :
    IsFlatGeodesicOn hlam v s₁ γ :=
  ⟨h.1.mono hsub, fun t₀ ht₀ ↦ h.2 t₀ (hsub ht₀)⟩

theorem isFlatGeodesic_shift {lam : ℝ} (hlam : 2 ≤ lam) {v : Fin 2 → ℝ}
    {γ : ℝ → InfiniteStaircaseRegular} (hγ : IsFlatGeodesic hlam v γ) (s : ℝ) :
    IsFlatGeodesic hlam v (fun t ↦ γ (t + s)) := by
  refine ⟨(continuousOn_univ.mp hγ.1).comp (continuous_id.add continuous_const) |>.continuousOn,
    fun t₀ _ i hi ↦ ?_⟩
  have h0 := hγ.2 (t₀ + s) trivial i hi
  have htend : Tendsto (fun t : ℝ ↦ t + s) (𝓝 t₀) (𝓝 (t₀ + s)) :=
    (continuous_id.add continuous_const).continuousAt
  filter_upwards [htend.eventually h0] with t ⟨hsrc, heq⟩
  refine ⟨hsrc, ?_⟩
  rw [heq, show t + s - (t₀ + s) = t - t₀ by ring]

theorem isFlatGeodesic_comp_affine {lam : ℝ} (hlam : 2 ≤ lam)
    {f : InfiniteStaircaseRegular ≃ₜ InfiniteStaircaseRegular} {A : GL (Fin 2) ℝ}
    (hf : IsAffineOneFormHomeomorph (lambdaStaircaseSurface lam hlam).form
      (transportRegularHomeo lam hlam f) A)
    {v : Fin 2 → ℝ} {γ : ℝ → InfiniteStaircaseRegular} (hγ : IsFlatGeodesic hlam v γ) :
    IsFlatGeodesic hlam (A.val.mulVec v) (f ∘ γ) := by
  have hcont : Continuous (f ∘ γ) := f.continuous.comp (continuousOn_univ.mp hγ.1)
  refine isFlatGeodesicOn_of_exists_chart hlam isOpen_univ hcont.continuousOn fun t₀ _ ↦ ?_
  obtain ⟨i₁, hi₁⟩ := exists_lambdaChartIdx_mem_source lam hlam (γ t₀)
  obtain ⟨i₂, hi₂⟩ := exists_lambdaChartIdx_mem_source lam hlam (f (γ t₀))
  refine ⟨i₂, hi₂, ?_⟩
  have hnot0 : (⟨γ t₀⟩ : LambdaStaircaseCarrier lam hlam) ∉
      oneFormZeroSet (lambdaStaircaseSurface lam hlam).form := by
    rw [oneFormZeroSet_lambdaStaircaseSurface]; exact Set.notMem_empty _
  obtain ⟨u, hu⟩ := hf.2 hnot0
    (lambdaCarrierChart lam hlam i₁) (lambdaCarrierChart lam hlam i₂)
    (isFlatChart_lambdaCarrierChart hlam i₁)
    (isFlatChart_lambdaCarrierChart hlam i₂) hi₁ hi₂
  have hγ_loc := hγ.2 t₀ trivial i₁ hi₁
  have htend : Tendsto (fun t ↦ lambdaChartIdx lam hlam i₁ (γ t))
      (𝓝 t₀) (𝓝 (lambdaChartIdx lam hlam i₁ (γ t₀))) :=
    ((lambdaChartIdx lam hlam i₁).continuousOn.continuousAt
      ((lambdaChartIdx lam hlam i₁).open_source.mem_nhds hi₁)).comp
        (continuousOn_univ.mp hγ.1).continuousAt
  have hu_t : ∀ᶠ t in 𝓝 t₀,
      lambdaChartIdx lam hlam i₂ (f ((lambdaChartIdx lam hlam i₁).symm
        (lambdaChartIdx lam hlam i₁ (γ t)))) =
        vecToComplex (A.val.mulVec (complexToVec (lambdaChartIdx lam hlam i₁ (γ t))) + u) :=
    htend.eventually hu
  have hu₀ : lambdaChartIdx lam hlam i₂ (f (γ t₀)) =
      vecToComplex (A.val.mulVec (complexToVec (lambdaChartIdx lam hlam i₁ (γ t₀))) + u) := by
    have h0 := hu.self_of_nhds
    change lambdaChartIdx lam hlam i₂ (f ((lambdaChartIdx lam hlam i₁).symm
      (lambdaChartIdx lam hlam i₁ (γ t₀)))) = _ at h0
    rwa [(lambdaChartIdx lam hlam i₁).left_inv hi₁] at h0
  filter_upwards [hγ_loc, hu_t] with t ⟨htsrc, hteq⟩ hut
  rw [(lambdaChartIdx lam hlam i₁).left_inv htsrc] at hut
  change lambdaChartIdx lam hlam i₂ (f (γ t)) =
    lambdaChartIdx lam hlam i₂ (f (γ t₀)) +
      ((t - t₀ : ℝ) : ℂ) * vecToComplex (A.val.mulVec v)
  rw [hut, hteq, hu₀]
  apply Complex.ext <;>
    simp only [vecToComplex_apply, complexToVec_apply, Pi.add_apply, add_re, add_im, ofReal_re,
      ofReal_im, mul_re, mul_im, zero_mul, sub_zero, add_zero, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

theorem isFlatGeodesicOn_eq_of_eq {lam : ℝ} (hlam : 2 ≤ lam) {v : Fin 2 → ℝ}
    {s : Set ℝ} (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    {γ₁ γ₂ : ℝ → InfiniteStaircaseRegular}
    (h₁ : IsFlatGeodesicOn hlam v s γ₁) (h₂ : IsFlatGeodesicOn hlam v s γ₂)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) (heq₀ : γ₁ t₀ = γ₂ t₀) :
    ∀ t ∈ s, γ₁ t = γ₂ t := by
  let U : Set ℝ := {t ∈ s | γ₁ t = γ₂ t}
  let V : Set ℝ := {t ∈ s | γ₁ t ≠ γ₂ t}
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨hts, hteq⟩
    obtain ⟨i, hi⟩ := exists_lambdaChartIdx_mem_source lam hlam (γ₁ t)
    have h1 := h₁.2 t hts i hi
    have h2 := h₂.2 t hts i (hteq ▸ hi)
    filter_upwards [hs_open.mem_nhds hts, h1, h2] with r hrs ⟨hr1, heq1⟩ ⟨hr2, heq2⟩
    refine ⟨hrs, (lambdaChartIdx lam hlam i).injOn hr1 hr2 ?_⟩
    rw [heq1, heq2, hteq]
  have hV_open : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨hts, htne⟩
    have hc1 : ContinuousAt γ₁ t := h₁.1.continuousAt (hs_open.mem_nhds hts)
    have hc2 : ContinuousAt γ₂ t := h₂.1.continuousAt (hs_open.mem_nhds hts)
    obtain ⟨U₁, U₂, hU₁, hU₂, h1, h2, hdisj⟩ := t2_separation htne
    filter_upwards [hs_open.mem_nhds hts, hc1.preimage_mem_nhds (hU₁.mem_nhds h1),
      hc2.preimage_mem_nhds (hU₂.mem_nhds h2)] with r hrs hr1 hr2
    exact ⟨hrs, fun hEq ↦ Set.disjoint_left.mp hdisj hr1 (hEq ▸ hr2)⟩
  have hsub : s ⊆ U ∪ V := fun t ht ↦ by
    by_cases h : γ₁ t = γ₂ t
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr ⟨ht, h⟩
  have hVempty : (s ∩ V).Nonempty → False := fun hVn ↦ by
    obtain ⟨t, _, htU, htV⟩ :=
      hs_conn U V hU_open hV_open hsub ⟨t₀, ht₀, ht₀, heq₀⟩ hVn
    exact htV.2 htU.2
  intro t ht
  by_contra hne
  exact hVempty ⟨t, ht, ht, hne⟩

/-! ### 2. Cylinder Coordinates `cylPt` and Horizontal Core Geodesics -/

/-- Open horizontal cylinder `staircaseHorizCyl n` equals the union of the interior and vertical
seam chart sources on step `n`. -/
theorem staircaseHorizCyl_eq_union_charts {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) :
    staircaseHorizCyl n =
      (lambdaChartInt lam hlam n).source ∪ (lambdaChartVert lam hlam n).source := by
  ext q; obtain ⟨p, rfl⟩ := staircaseRegMk_surjective q
  constructor
  · rintro ⟨x, y, hy, hq⟩
    have hnv : ¬ isStaircaseVertexPt (n, x, y) := fun ⟨_, h⟩ ↦ by
      rcases h with h | h <;> linarith [hy.1, hy.2]
    let p' : StaircaseRegPt := ⟨(n, x, y), hnv⟩
    have hp_eq : staircaseRegMk p = staircaseRegMk p' :=
      Subtype.ext (hq.trans (staircaseRegMk_val p').symm)
    rw [hp_eq, Set.mem_union, mem_lambdaChartInt_source_iff, mem_lambdaChartVert_source_iff]
    by_cases hx0 : x.1 = 0 ∨ x.1 = 2
    · exact Or.inr ⟨rfl, by rcases hx0 with h | h <;> linarith, hy⟩
    · push Not at hx0
      exact Or.inl ⟨rfl, ⟨lt_of_le_of_ne x.2.1 hx0.1.symm, lt_of_le_of_ne x.2.2 hx0.2⟩, hy⟩
  · rintro (h | h)
    · rw [mem_lambdaChartInt_source_iff] at h
      refine ⟨p.1.2.1, p.1.2.2, h.2.2, ?_⟩
      rw [staircaseRegMk_val]; congr 1; exact Prod.ext h.1 rfl
    · rw [mem_lambdaChartVert_source_iff] at h
      refine ⟨p.1.2.1, p.1.2.2, h.2.2, ?_⟩
      rw [staircaseRegMk_val]; congr 1; exact Prod.ext h.1 rfl

theorem isOpen_staircaseHorizCyl (n : ℤ) : IsOpen (staircaseHorizCyl n) := by
  rw [staircaseHorizCyl_eq_union_charts (lam := 2) le_rfl n]
  exact (lambdaChartInt 2 le_rfl n).open_source.union (lambdaChartVert 2 le_rfl n).open_source

theorem isClosed_staircaseHSeam : IsClosed staircaseHSeam := by
  rw [← isOpen_compl_iff, staircaseHSeam_compl_eq_iUnion_horizCyl]
  exact isOpen_iUnion isOpen_staircaseHorizCyl

/-- Flat cylinder point `cylPt hlam n X hY ∈ staircaseHorizCyl n` with horizontal coordinate
`X mod W_n` and vertical coordinate `Y ∈ (0, H_n)`. -/
@[expose]
def cylPt {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) (X : ℝ) {Y : ℝ}
    (hY : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n)) : InfiniteStaircaseRegular :=
  let W := lambdaStepWidth lam n
  let X' := Int.fract (X / W) * W
  have hW : 0 < W := lambdaStepWidth_pos hlam n
  have hH : 0 < lambdaStepHeight lam n := lambdaStepHeight_pos hlam n
  have hX' : X' ∈ Set.Ico 0 W :=
    ⟨mul_nonneg (Int.fract_nonneg _) hW.le,
      (mul_lt_iff_lt_one_left hW).mpr (Int.fract_lt_one _)⟩
  have hr : 0 < lambdaStaircaseRoot lam := lambdaStaircaseRoot_pos hlam
  have hx : lambdaStaircaseStepXInv lam n X' ∈ Set.Icc (0 : ℝ) 2 := by
    have hp1 : 0 < lambdaStaircaseRoot lam ^ (2 * n) := zpow_pos hr _
    have hp2 : 0 < lambdaStaircaseRoot lam ^ (2 * n - 2) := zpow_pos hr _
    rw [lambdaStaircaseStepXInv_eq]
    split_ifs with h
    · exact ⟨div_nonneg hX'.1 hp1.le, ((div_le_one hp1).mpr h).trans (by norm_num)⟩
    · have hW' : X' < lambdaStaircaseRoot lam ^ (2 * n) +
          lambdaStaircaseRoot lam ^ (2 * n - 2) := hX'.2
      have h1 : 0 ≤ (X' - lambdaStaircaseRoot lam ^ (2 * n)) /
          lambdaStaircaseRoot lam ^ (2 * n - 2) := div_nonneg (by linarith) hp2.le
      have h2 : (X' - lambdaStaircaseRoot lam ^ (2 * n)) /
          lambdaStaircaseRoot lam ^ (2 * n - 2) ≤ 1 := (div_le_one hp2).mpr (by linarith)
      exact ⟨by linarith, by linarith⟩
  have hy : Y / lambdaStepHeight lam n ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hY.1 hH, (div_lt_one hH).mpr hY.2⟩
  staircaseRegMk ⟨(n, ⟨lambdaStaircaseStepXInv lam n X', hx⟩,
    ⟨Y / lambdaStepHeight lam n, Set.Ioo_subset_Icc_self hy⟩),
    fun ⟨_, h⟩ ↦ by rcases h with h | h <;> linarith [hy.1, hy.2]⟩

/-- Explicit quotient representative of `cylPt`. -/
theorem cylPt_eq_staircaseRegMk {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) (X : ℝ) {Y : ℝ}
    (hY : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n)) :
    ∃ hx hy hreg, cylPt hlam n X hY = staircaseRegMk
      ⟨(n, ⟨lambdaStaircaseStepXInv lam n
        (Int.fract (X / lambdaStepWidth lam n) * lambdaStepWidth lam n), hx⟩,
        ⟨Y / lambdaStepHeight lam n, hy⟩), hreg⟩ :=
  ⟨_, _, _, rfl⟩

theorem cylPt_mem_horizCyl {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) (X : ℝ) {Y : ℝ}
    (hY : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n)) :
    cylPt hlam n X hY ∈ staircaseHorizCyl n := by
  have hH : 0 < lambdaStepHeight lam n := lambdaStepHeight_pos hlam n
  exact ⟨_, _, ⟨div_pos hY.1 hH, (div_lt_one hH).mpr hY.2⟩, staircaseRegMk_val _⟩

theorem cylPt_add_zsmul_width {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) (X : ℝ) (k : ℤ) {Y : ℝ}
    (hY : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n)) :
    cylPt hlam n (X + (k : ℝ) * lambdaStepWidth lam n) hY = cylPt hlam n X hY := by
  have hW : lambdaStepWidth lam n ≠ 0 := (lambdaStepWidth_pos hlam n).ne'
  have hfr : Int.fract ((X + (k : ℝ) * lambdaStepWidth lam n) / lambdaStepWidth lam n) =
      Int.fract (X / lambdaStepWidth lam n) := by
    rw [add_div, mul_div_cancel_right₀ _ hW, Int.fract_add_intCast]
  unfold cylPt; simp only [hfr]

private lemma lambdaStaircaseStepXInv_lt_two {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) {X : ℝ}
    (hX : X < lambdaStepWidth lam n) : lambdaStaircaseStepXInv lam n X < 2 := by
  have hr : 0 < lambdaStaircaseRoot lam := lambdaStaircaseRoot_pos hlam
  have hp1 : 0 < lambdaStaircaseRoot lam ^ (2 * n) := zpow_pos hr _
  have hp2 : 0 < lambdaStaircaseRoot lam ^ (2 * n - 2) := zpow_pos hr _
  rw [lambdaStaircaseStepXInv_eq]
  split_ifs with h
  · exact ((div_le_one hp1).mpr h).trans_lt one_lt_two
  · have hW : X < lambdaStaircaseRoot lam ^ (2 * n) + lambdaStaircaseRoot lam ^ (2 * n - 2) := hX
    have hlt : (X - lambdaStaircaseRoot lam ^ (2 * n)) /
        lambdaStaircaseRoot lam ^ (2 * n - 2) < 1 := (div_lt_one hp2).mpr (by linarith)
    linarith

theorem cylPt_eq_iff {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) {X₁ X₂ Y₁ Y₂ : ℝ}
    (hY₁ : Y₁ ∈ Set.Ioo 0 (lambdaStepHeight lam n))
    (hY₂ : Y₂ ∈ Set.Ioo 0 (lambdaStepHeight lam n)) :
    cylPt hlam n X₁ hY₁ = cylPt hlam n X₂ hY₂ ↔
      (∃ k : ℤ, X₁ - X₂ = (k : ℝ) * lambdaStepWidth lam n) ∧ Y₁ = Y₂ := by
  have hW : 0 < lambdaStepWidth lam n := lambdaStepWidth_pos hlam n
  have hH : 0 < lambdaStepHeight lam n := lambdaStepHeight_pos hlam n
  constructor
  · intro heq
    unfold cylPt at heq
    have hX1 : Int.fract (X₁ / lambdaStepWidth lam n) * lambdaStepWidth lam n <
        lambdaStepWidth lam n :=
      (mul_lt_iff_lt_one_left hW).mpr (Int.fract_lt_one _)
    have hX2 : Int.fract (X₂ / lambdaStepWidth lam n) * lambdaStepWidth lam n <
        lambdaStepWidth lam n :=
      (mul_lt_iff_lt_one_left hW).mpr (Int.fract_lt_one _)
    have hx1_lt2 := lambdaStaircaseStepXInv_lt_two hlam n hX1
    have hx2_lt2 := lambdaStaircaseStepXInv_lt_two hlam n hX2
    have hy1_gt0 : 0 < Y₁ / lambdaStepHeight lam n := div_pos hY₁.1 hH
    have hy1_lt1 : Y₁ / lambdaStepHeight lam n < 1 := (div_lt_one hH).mpr hY₁.2
    have hy2_gt0 : 0 < Y₂ / lambdaStepHeight lam n := div_pos hY₂.1 hH
    have hy2_lt1 : Y₂ / lambdaStepHeight lam n < 1 := (div_lt_one hH).mpr hY₂.2
    rcases staircaseRegMk_eq_iff.mp heq with h | hr | hr
    · have hxEq : lambdaStaircaseStepXInv lam n
          (Int.fract (X₁ / lambdaStepWidth lam n) * lambdaStepWidth lam n) =
        lambdaStaircaseStepXInv lam n
          (Int.fract (X₂ / lambdaStepWidth lam n) * lambdaStepWidth lam n) :=
        congrArg (fun p : ℤ × Set.Icc (0 : ℝ) 2 × Set.Icc (0 : ℝ) 1 ↦ p.2.1.1) h
      have hyEq : Y₁ / lambdaStepHeight lam n = Y₂ / lambdaStepHeight lam n :=
        congrArg (fun p : ℤ × Set.Icc (0 : ℝ) 2 × Set.Icc (0 : ℝ) 1 ↦ p.2.2.1) h
      have hXEq : Int.fract (X₁ / lambdaStepWidth lam n) * lambdaStepWidth lam n =
          Int.fract (X₂ / lambdaStepWidth lam n) * lambdaStepWidth lam n := by
        have := congrArg (lambdaStaircaseStepX lam n) hxEq
        rwa [lambdaStaircaseStepX_right_inv hlam n, lambdaStaircaseStepX_right_inv hlam n] at this
      have hfrEq : Int.fract (X₁ / lambdaStepWidth lam n) =
          Int.fract (X₂ / lambdaStepWidth lam n) := mul_right_cancel₀ hW.ne' hXEq
      refine ⟨⟨⌊X₁ / lambdaStepWidth lam n⌋ - ⌊X₂ / lambdaStepWidth lam n⌋, ?_⟩,
        (div_left_inj₀ hH.ne').mp hyEq⟩
      have hsub : X₁ / lambdaStepWidth lam n - X₂ / lambdaStepWidth lam n =
          ((⌊X₁ / lambdaStepWidth lam n⌋ - ⌊X₂ / lambdaStepWidth lam n⌋ : ℤ) : ℝ) := by
        rw [Int.cast_sub]; unfold Int.fract at hfrEq; linarith
      rw [← sub_div, div_eq_iff hW.ne'] at hsub; exact hsub
    · rcases generalizedStaircaseRel_iff.mp hr with
        ⟨-, -, h2, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
      · exact absurd h2 hx2_lt2.ne
      · exact absurd h1 hy1_lt1.ne
      · exact absurd h1 hy1_lt1.ne
    · rcases generalizedStaircaseRel_iff.mp hr with
        ⟨-, -, h2, -⟩ | ⟨-, h0, -⟩ | ⟨-, h0, -⟩
      · exact absurd h2 hx1_lt2.ne
      · exact absurd h0 hy1_gt0.ne'
      · exact absurd h0 hy1_gt0.ne'
  · rintro ⟨⟨k, hk⟩, rfl⟩
    have hX : X₁ = X₂ + (k : ℝ) * lambdaStepWidth lam n := by linarith
    rw [hX, cylPt_add_zsmul_width]

theorem cylPt_mem_lambdaChartInt {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) {X Y : ℝ}
    (hX : X ∈ Set.Ioo 0 (lambdaStepWidth lam n))
    (hY : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n)) :
    cylPt hlam n X hY ∈ (lambdaChartInt lam hlam n).source ∧
      lambdaChartInt lam hlam n (cylPt hlam n X hY) = (X : ℂ) + (Y : ℂ) * Complex.I := by
  have hW : 0 < lambdaStepWidth lam n := lambdaStepWidth_pos hlam n
  have hH : 0 < lambdaStepHeight lam n := lambdaStepHeight_pos hlam n
  have hfr : Int.fract (X / lambdaStepWidth lam n) * lambdaStepWidth lam n = X := by
    rw [Int.fract_eq_self.mpr ⟨div_nonneg hX.1.le hW.le, (div_lt_one hW).mpr hX.2⟩,
      div_mul_cancel₀ _ hW.ne']
  have hxIoo : lambdaStaircaseStepXInv lam n X ∈ Set.Ioo (0 : ℝ) 2 :=
    lambdaStaircaseStepXInv_mem_Ioo hlam n hX
  have hyIoo : Y / lambdaStepHeight lam n ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hY.1 hH, (div_lt_one hH).mpr hY.2⟩
  unfold cylPt
  refine ⟨?_, ?_⟩
  · rw [mem_lambdaChartInt_source_iff]; dsimp only; rw [hfr]; exact ⟨rfl, hxIoo, hyIoo⟩
  · rw [lambdaChartInt_apply_mk hlam n rfl (by dsimp only; rwa [hfr]) hyIoo]
    dsimp only; rw [hfr, lambdaStaircaseStepX_right_inv hlam n, mul_div_cancel₀ _ hH.ne']

theorem cylPt_mem_lambdaChartVert {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) {X Y : ℝ}
    (hX : X ∈ Set.Ioo (-(lambdaStaircaseRoot lam ^ (2 * n - 2)))
      (lambdaStaircaseRoot lam ^ (2 * n)))
    (hY : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n)) :
    cylPt hlam n X hY ∈ (lambdaChartVert lam hlam n).source ∧
      lambdaChartVert lam hlam n (cylPt hlam n X hY) = (X : ℂ) + (Y : ℂ) * Complex.I := by
  have hr : 0 < lambdaStaircaseRoot lam := lambdaStaircaseRoot_pos hlam
  have hL : 0 < lambdaStaircaseRoot lam ^ (2 * n) := zpow_pos hr _
  have hR : 0 < lambdaStaircaseRoot lam ^ (2 * n - 2) := zpow_pos hr _
  have hW : 0 < lambdaStepWidth lam n := lambdaStepWidth_pos hlam n
  have hH : 0 < lambdaStepHeight lam n := lambdaStepHeight_pos hlam n
  have hW_eq : lambdaStepWidth lam n =
      lambdaStaircaseRoot lam ^ (2 * n) + lambdaStaircaseRoot lam ^ (2 * n - 2) := rfl
  have hyIoo : Y / lambdaStepHeight lam n ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hY.1 hH, (div_lt_one hH).mpr hY.2⟩
  by_cases h0 : 0 ≤ X
  · have hfr : Int.fract (X / lambdaStepWidth lam n) * lambdaStepWidth lam n = X := by
      rw [Int.fract_eq_self.mpr ⟨div_nonneg h0 hW.le, (div_lt_one hW).mpr (by linarith [hX.2])⟩,
        div_mul_cancel₀ _ hW.ne']
    have hx_val : lambdaStaircaseStepXInv lam n X = X / lambdaStaircaseRoot lam ^ (2 * n) := by
      rw [lambdaStaircaseStepXInv_eq]; simp only [hX.2.le, ↓reduceIte]
    have hx_lt1 : lambdaStaircaseStepXInv lam n X < 1 := by
      rw [hx_val]; exact (div_lt_one hL).mpr hX.2
    have hinv_eq : lambdaStaircaseStepXInv lam n
        (Int.fract (X / lambdaStepWidth lam n) * lambdaStepWidth lam n) =
        X / lambdaStaircaseRoot lam ^ (2 * n) := by rw [hfr, hx_val]
    have hle1 : X / lambdaStaircaseRoot lam ^ (2 * n) ≤ 1 := (div_le_one hL).mpr hX.2.le
    unfold cylPt
    refine ⟨?_, ?_⟩
    · rw [mem_lambdaChartVert_source_iff]; dsimp only; rw [hfr]
      exact ⟨rfl, hx_lt1.ne, hyIoo⟩
    · rw [lambdaChartVert_apply_mk hlam n rfl (by dsimp only; rw [hfr]; exact hx_lt1.ne) hyIoo]
      dsimp only
      simp only [hinv_eq, hle1, ↓reduceIte, mul_div_cancel₀ _ hL.ne',
        mul_div_cancel₀ _ hH.ne']
  · push Not at h0
    have hXW : X + lambdaStepWidth lam n ∈ Set.Ioo (lambdaStaircaseRoot lam ^ (2 * n))
        (lambdaStepWidth lam n) := ⟨by linarith [hX.1], by linarith⟩
    have hfr : Int.fract (X / lambdaStepWidth lam n) * lambdaStepWidth lam n =
        X + lambdaStepWidth lam n := by
      have h1 : Int.fract ((X + lambdaStepWidth lam n) / lambdaStepWidth lam n) =
          (X + lambdaStepWidth lam n) / lambdaStepWidth lam n :=
        Int.fract_eq_self.mpr ⟨div_nonneg (by linarith [hXW.1]) hW.le,
          (div_lt_one hW).mpr hXW.2⟩
      have h2 : Int.fract ((X + lambdaStepWidth lam n) / lambdaStepWidth lam n) =
          Int.fract (X / lambdaStepWidth lam n) := by
        rw [add_div, div_self hW.ne', Int.fract_add_one]
      rw [← h2, h1, div_mul_cancel₀ _ hW.ne']
    have hx_val : lambdaStaircaseStepXInv lam n (X + lambdaStepWidth lam n) =
        2 + X / lambdaStaircaseRoot lam ^ (2 * n - 2) := by
      rw [lambdaStaircaseStepXInv_eq]
      simp only [not_le.mpr hXW.1, ↓reduceIte]
      rw [show X + lambdaStepWidth lam n - lambdaStaircaseRoot lam ^ (2 * n) =
        X + lambdaStaircaseRoot lam ^ (2 * n - 2) by rw [hW_eq]; ring,
        add_div, div_self hR.ne']; ring
    have hx_gt1 : 1 < lambdaStaircaseStepXInv lam n (X + lambdaStepWidth lam n) := by
      rw [hx_val]
      have : -1 < X / lambdaStaircaseRoot lam ^ (2 * n - 2) :=
        (lt_div_iff₀ hR).mpr (by linarith [hX.1])
      linarith
    have hinv_eq : lambdaStaircaseStepXInv lam n
        (Int.fract (X / lambdaStepWidth lam n) * lambdaStepWidth lam n) =
        2 + X / lambdaStaircaseRoot lam ^ (2 * n - 2) := by rw [hfr, hx_val]
    have hnotle1 : ¬ (2 + X / lambdaStaircaseRoot lam ^ (2 * n - 2) ≤ 1) :=
      not_le.mpr (by rwa [← hx_val])
    unfold cylPt
    refine ⟨?_, ?_⟩
    · rw [mem_lambdaChartVert_source_iff]; dsimp only; rw [hfr]
      exact ⟨rfl, hx_gt1.ne', hyIoo⟩
    · rw [lambdaChartVert_apply_mk hlam n rfl (by dsimp only; rw [hfr]; exact hx_gt1.ne') hyIoo]
      dsimp only
      simp only [hinv_eq, hnotle1, ↓reduceIte,
        show 2 + X / lambdaStaircaseRoot lam ^ (2 * n - 2) - 2 =
          X / lambdaStaircaseRoot lam ^ (2 * n - 2) by ring,
        mul_div_cancel₀ _ hR.ne', mul_div_cancel₀ _ hH.ne']

theorem exists_cylPt_of_mem_horizCyl {lam : ℝ} (hlam : 2 ≤ lam) {n : ℤ}
    {q : InfiniteStaircaseRegular} (hq : q ∈ staircaseHorizCyl n) :
    ∃ (X : ℝ) (Y : ℝ) (hY : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n)),
      X ∈ Set.Ico 0 (lambdaStepWidth lam n) ∧ q = cylPt hlam n X hY := by
  have hW : 0 < lambdaStepWidth lam n := lambdaStepWidth_pos hlam n
  have hH : 0 < lambdaStepHeight lam n := lambdaStepHeight_pos hlam n
  obtain ⟨x, y, hy, hqval⟩ := hq
  have hY : lambdaStepHeight lam n * y.1 ∈ Set.Ioo 0 (lambdaStepHeight lam n) :=
    ⟨mul_pos hH hy.1, by nlinarith [hy.2]⟩
  have hr : 0 < lambdaStaircaseRoot lam := lambdaStaircaseRoot_pos hlam
  have hX_Icc : lambdaStaircaseStepX lam n x.1 ∈ Set.Icc 0 (lambdaStepWidth lam n) := by
    have hp1 : 0 < lambdaStaircaseRoot lam ^ (2 * n) := zpow_pos hr _
    have hp2 : 0 < lambdaStaircaseRoot lam ^ (2 * n - 2) := zpow_pos hr _
    rw [lambdaStaircaseStepX_eq, lambdaStepWidth_eq]; split_ifs with h
    · exact ⟨by nlinarith [x.2.1], by nlinarith [x.2.1]⟩
    · exact ⟨by nlinarith, by nlinarith [x.2.2]⟩
  by_cases hx2 : x.1 = 2
  · refine ⟨0, lambdaStepHeight lam n * y.1, hY, ⟨le_rfl, hW⟩, ?_⟩
    have hnv : ¬ isStaircaseVertexPt (n, x, y) := fun ⟨_, h⟩ ↦ by
      rcases h with h | h <;> linarith [hy.1, hy.2]
    have hq_mk : q = staircaseRegMk ⟨(n, x, y), hnv⟩ :=
      Subtype.ext (hqval.trans (staircaseRegMk_val ⟨(n, x, y), hnv⟩).symm)
    rw [hq_mk]; unfold cylPt; symm
    refine mk_rel_reg' (Or.inl ⟨rfl, ?_, hx2, Subtype.ext ?_⟩)
    · dsimp only; rw [zero_div, Int.fract_zero, zero_mul]
      calc lambdaStaircaseStepXInv lam n 0
          = lambdaStaircaseStepXInv lam n (lambdaStaircaseStepX lam n 0) := by
              simp [lambdaStaircaseStepX_eq]
        _ = 0 := lambdaStaircaseStepXInv_left_inv hlam n 0
    · dsimp only; exact mul_div_cancel_left₀ _ hH.ne'
  · have hx_lt2 : x.1 < 2 := lt_of_le_of_ne x.2.2 hx2
    have hX_lt : lambdaStaircaseStepX lam n x.1 < lambdaStepWidth lam n := by
      have hp1 : 0 < lambdaStaircaseRoot lam ^ (2 * n) := zpow_pos hr _
      have hp2 : 0 < lambdaStaircaseRoot lam ^ (2 * n - 2) := zpow_pos hr _
      rw [lambdaStaircaseStepX_eq, lambdaStepWidth_eq]; split_ifs with h
      · nlinarith
      · nlinarith
    refine ⟨lambdaStaircaseStepX lam n x.1, lambdaStepHeight lam n * y.1, hY,
      ⟨hX_Icc.1, hX_lt⟩, ?_⟩
    have hfr : Int.fract (lambdaStaircaseStepX lam n x.1 / lambdaStepWidth lam n) *
        lambdaStepWidth lam n = lambdaStaircaseStepX lam n x.1 := by
      rw [Int.fract_eq_self.mpr ⟨div_nonneg hX_Icc.1 hW.le, (div_lt_one hW).mpr hX_lt⟩,
        div_mul_cancel₀ _ hW.ne']
    apply Subtype.ext; rw [hqval]; unfold cylPt; rw [staircaseRegMk_val]
    congr 1; refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · dsimp only; rw [hfr, lambdaStaircaseStepXInv_left_inv hlam n]
    · dsimp only; exact (mul_div_cancel_left₀ _ hH.ne').symm

theorem cylPt_mem_vSeam_iff {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) (X : ℝ) {Y : ℝ}
    (hY : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n)) :
    cylPt hlam n X hY ∈ staircaseVSeam ↔
      ∃ k : ℤ, X = (k : ℝ) * lambdaStepWidth lam n ∨
        X = (k : ℝ) * lambdaStepWidth lam n + lambdaStaircaseRoot lam ^ (2 * n) := by
  have hW : 0 < lambdaStepWidth lam n := lambdaStepWidth_pos hlam n
  have hH : 0 < lambdaStepHeight lam n := lambdaStepHeight_pos hlam n
  have hX' : Int.fract (X / lambdaStepWidth lam n) * lambdaStepWidth lam n ∈
      Set.Ico 0 (lambdaStepWidth lam n) :=
    ⟨mul_nonneg (Int.fract_nonneg _) hW.le,
      (mul_lt_iff_lt_one_left hW).mpr (Int.fract_lt_one _)⟩
  have hdecomp : X = (⌊X / lambdaStepWidth lam n⌋ : ℝ) * lambdaStepWidth lam n +
      Int.fract (X / lambdaStepWidth lam n) * lambdaStepWidth lam n := by
    have := Int.floor_add_fract (X / lambdaStepWidth lam n)
    have hmul := congrArg (· * lambdaStepWidth lam n) this
    rw [div_mul_cancel₀ _ hW.ne', add_mul] at hmul; exact hmul.symm
  constructor
  · rintro ⟨p, hp, hpx⟩
    unfold cylPt at hp
    have hx_v : lambdaStaircaseStepXInv lam n
        (Int.fract (X / lambdaStepWidth lam n) * lambdaStepWidth lam n) = 0 ∨
      lambdaStaircaseStepXInv lam n
        (Int.fract (X / lambdaStepWidth lam n) * lambdaStepWidth lam n) = 1 ∨
      lambdaStaircaseStepXInv lam n
        (Int.fract (X / lambdaStepWidth lam n) * lambdaStepWidth lam n) = 2 := by
      rcases staircaseRegMk_eq_iff.mp hp with heq | hr | hr
      · rwa [heq] at hpx
      · rcases generalizedStaircaseRel_iff.mp hr with
          ⟨-, -, h2, -⟩ | ⟨-, hy0, -⟩ | ⟨-, hy0, -⟩
        · exact Or.inr (Or.inr h2)
        · exact absurd hy0 (div_pos hY.1 hH).ne'
        · exact absurd hy0 (div_pos hY.1 hH).ne'
      · rcases generalizedStaircaseRel_iff.mp hr with
          ⟨-, h0, -, -⟩ | ⟨hy1, -⟩ | ⟨hy1, -⟩
        · exact Or.inl h0
        · exact absurd hy1 ((div_lt_one hH).mpr hY.2).ne
        · exact absurd hy1 ((div_lt_one hH).mpr hY.2).ne
    have hlt2 := lambdaStaircaseStepXInv_lt_two hlam n hX'.2
    rcases hx_v with h0 | h1 | h2
    · have hX0 : Int.fract (X / lambdaStepWidth lam n) * lambdaStepWidth lam n = 0 := by
        have := congrArg (lambdaStaircaseStepX lam n) h0
        rw [lambdaStaircaseStepX_right_inv hlam n] at this
        simpa [lambdaStaircaseStepX_eq] using this
      exact ⟨⌊X / lambdaStepWidth lam n⌋, Or.inl (by linarith)⟩
    · have hXL : Int.fract (X / lambdaStepWidth lam n) * lambdaStepWidth lam n =
          lambdaStaircaseRoot lam ^ (2 * n) := by
        have := congrArg (lambdaStaircaseStepX lam n) h1
        rw [lambdaStaircaseStepX_right_inv hlam n] at this
        simpa [lambdaStaircaseStepX_eq] using this
      exact ⟨⌊X / lambdaStepWidth lam n⌋, Or.inr (by linarith)⟩
    · exact absurd h2 hlt2.ne
  · rintro ⟨k, rfl | rfl⟩
    · refine ⟨_, rfl, Or.inl ?_⟩
      dsimp only
      rw [mul_div_cancel_right₀ _ hW.ne', Int.fract_intCast, zero_mul]
      calc lambdaStaircaseStepXInv lam n 0
          = lambdaStaircaseStepXInv lam n (lambdaStaircaseStepX lam n 0) := by
              simp [lambdaStaircaseStepX_eq]
        _ = 0 := lambdaStaircaseStepXInv_left_inv hlam n 0
    · refine ⟨_, rfl, Or.inr (Or.inl ?_)⟩
      dsimp only
      have hr : 0 < lambdaStaircaseRoot lam := lambdaStaircaseRoot_pos hlam
      have hL : 0 < lambdaStaircaseRoot lam ^ (2 * n) := zpow_pos hr _
      have hR : 0 < lambdaStaircaseRoot lam ^ (2 * n - 2) := zpow_pos hr _
      have hLlt : lambdaStaircaseRoot lam ^ (2 * n) < lambdaStepWidth lam n := by
        rw [lambdaStepWidth_eq]; linarith
      rw [add_div, mul_div_cancel_right₀ _ hW.ne', add_comm, Int.fract_add_intCast,
        Int.fract_eq_self.mpr ⟨div_nonneg hL.le hW.le, (div_lt_one hW).mpr hLlt⟩,
        div_mul_cancel₀ _ hW.ne']
      calc lambdaStaircaseStepXInv lam n (lambdaStaircaseRoot lam ^ (2 * n))
          = lambdaStaircaseStepXInv lam n (lambdaStaircaseStepX lam n 1) := by
              simp [lambdaStaircaseStepX_eq]
        _ = 1 := lambdaStaircaseStepXInv_left_inv hlam n 1

/-- Flat cylinder curve `t ↦ cylPt hlam n (X₀ + a * t) (Y₀ + c * t)` is a flat geodesic on any
open interval `s` where `Y₀ + c * t ∈ (0, H_n)`. -/
theorem isFlatGeodesicOn_cylCurve {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ)
    (X₀ Y₀ a c : ℝ) {s : Set ℝ} (hs : IsOpen s)
    (hY : ∀ t ∈ s, Y₀ + c * t ∈ Set.Ioo 0 (lambdaStepHeight lam n))
    {γ : ℝ → InfiniteStaircaseRegular}
    (hγ : ∀ t (ht : t ∈ s), γ t = cylPt hlam n (X₀ + a * t) (hY t ht)) :
    IsFlatGeodesicOn hlam ![a, c] s γ := by
  have hr : 0 < lambdaStaircaseRoot lam := lambdaStaircaseRoot_pos hlam
  have hL : 0 < lambdaStaircaseRoot lam ^ (2 * n) := zpow_pos hr _
  have hR : 0 < lambdaStaircaseRoot lam ^ (2 * n - 2) := zpow_pos hr _
  have hW : 0 < lambdaStepWidth lam n := lambdaStepWidth_pos hlam n
  have hchart_at : ∀ t₀ ∈ s, ∃ i : ℤ × Fin 4, γ t₀ ∈ (lambdaChartIdx lam hlam i).source ∧
      ContinuousAt γ t₀ ∧ ∀ᶠ t in 𝓝 t₀, lambdaChartIdx lam hlam i (γ t) =
        lambdaChartIdx lam hlam i (γ t₀) +
          ((t - t₀ : ℝ) : ℂ) * vecToComplex ![a, c] := by
    intro t₀ ht₀
    let k : ℤ := ⌊(X₀ + a * t₀) / lambdaStepWidth lam n⌋
    let X' : ℝ → ℝ := fun t ↦ X₀ + a * t - (k : ℝ) * lambdaStepWidth lam n
    have hX'₀ : X' t₀ ∈ Set.Ico 0 (lambdaStepWidth lam n) := by
      have := Int.floor_add_fract ((X₀ + a * t₀) / lambdaStepWidth lam n)
      have hmul := congrArg (· * lambdaStepWidth lam n) this
      rw [div_mul_cancel₀ _ hW.ne', add_mul] at hmul
      have hEq : X' t₀ = Int.fract ((X₀ + a * t₀) / lambdaStepWidth lam n) *
          lambdaStepWidth lam n := by dsimp only [X', k]; linarith
      rw [hEq]
      exact ⟨mul_nonneg (Int.fract_nonneg _) hW.le,
        (mul_lt_iff_lt_one_left hW).mpr (Int.fract_lt_one _)⟩
    have hX'_cont : Continuous X' := by fun_prop
    have hγ_X' : ∀ t (ht : t ∈ s), γ t = cylPt hlam n (X' t) (hY t ht) := fun t ht ↦ by
      rw [hγ t ht, show X' t = (X₀ + a * t) + ((-k : ℤ) : ℝ) * lambdaStepWidth lam n by
        dsimp only [X']; push_cast; ring, cylPt_add_zsmul_width]
    let zf : ℝ → ℂ := fun t ↦ (X' t : ℂ) + ((Y₀ + c * t : ℝ) : ℂ) * Complex.I
    have hzf_cont : ContinuousAt zf t₀ := (by fun_prop : Continuous zf).continuousAt
    by_cases h0 : 0 < X' t₀
    · have hopen : ∀ᶠ t in 𝓝 t₀, t ∈ s ∧ X' t ∈ Set.Ioo 0 (lambdaStepWidth lam n) :=
        Filter.inter_mem (hs.mem_nhds ht₀)
          (hX'_cont.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ⟨h0, hX'₀.2⟩))
      refine ⟨(n, 0), ?_, ?_, ?_⟩
      · rw [hγ_X' t₀ ht₀]
        exact (cylPt_mem_lambdaChartInt hlam n ⟨h0, hX'₀.2⟩ (hY t₀ ht₀)).1
      · have hloc_symm : γ =ᶠ[𝓝 t₀] fun t ↦ (lambdaChartInt lam hlam n).symm (zf t) := by
          filter_upwards [hopen] with t ⟨ht, hXt⟩
          have hpair := cylPt_mem_lambdaChartInt hlam n hXt (hY t ht)
          dsimp only [zf]
          rw [hγ_X' t ht, ← hpair.2, (lambdaChartInt lam hlam n).left_inv hpair.1]
        have hmem_t : zf t₀ ∈ (lambdaChartInt lam hlam n).target := by
          have hpair := cylPt_mem_lambdaChartInt hlam n ⟨h0, hX'₀.2⟩ (hY t₀ ht₀)
          dsimp only [zf]
          rw [← hpair.2]; exact (lambdaChartInt lam hlam n).map_source hpair.1
        have hcont_rhs : ContinuousAt (fun t ↦ (lambdaChartInt lam hlam n).symm (zf t)) t₀ :=
          ((lambdaChartInt lam hlam n).continuousOn_invFun.continuousAt
            ((lambdaChartInt lam hlam n).open_target.mem_nhds hmem_t)).comp hzf_cont
        exact hcont_rhs.congr hloc_symm.symm
      · filter_upwards [hopen] with t ⟨ht, hXt⟩
        change lambdaChartInt lam hlam n (γ t) =
          lambdaChartInt lam hlam n (γ t₀) + ((t - t₀ : ℝ) : ℂ) * vecToComplex ![a, c]
        rw [hγ_X' t ht, hγ_X' t₀ ht₀, (cylPt_mem_lambdaChartInt hlam n hXt (hY t ht)).2,
          (cylPt_mem_lambdaChartInt hlam n ⟨h0, hX'₀.2⟩ (hY t₀ ht₀)).2]
        apply Complex.ext <;> simp [X'] <;> ring
    · have hX'0_eq : X' t₀ = 0 := le_antisymm (not_lt.mp h0) hX'₀.1
      have hX'0_vert : X' t₀ ∈ Set.Ioo (-(lambdaStaircaseRoot lam ^ (2 * n - 2)))
          (lambdaStaircaseRoot lam ^ (2 * n)) := ⟨by linarith, by linarith⟩
      have hopen : ∀ᶠ t in 𝓝 t₀, t ∈ s ∧
          X' t ∈ Set.Ioo (-(lambdaStaircaseRoot lam ^ (2 * n - 2)))
            (lambdaStaircaseRoot lam ^ (2 * n)) :=
        Filter.inter_mem (hs.mem_nhds ht₀)
          (hX'_cont.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hX'0_vert))
      refine ⟨(n, 1), ?_, ?_, ?_⟩
      · rw [hγ_X' t₀ ht₀]
        exact (cylPt_mem_lambdaChartVert hlam n hX'0_vert (hY t₀ ht₀)).1
      · have hloc_symm : γ =ᶠ[𝓝 t₀] fun t ↦ (lambdaChartVert lam hlam n).symm (zf t) := by
          filter_upwards [hopen] with t ⟨ht, hXt⟩
          have hpair := cylPt_mem_lambdaChartVert hlam n hXt (hY t ht)
          dsimp only [zf]
          rw [hγ_X' t ht, ← hpair.2, (lambdaChartVert lam hlam n).left_inv hpair.1]
        have hmem_t : zf t₀ ∈ (lambdaChartVert lam hlam n).target := by
          have hpair := cylPt_mem_lambdaChartVert hlam n hX'0_vert (hY t₀ ht₀)
          dsimp only [zf]
          rw [← hpair.2]; exact (lambdaChartVert lam hlam n).map_source hpair.1
        have hcont_rhs :
            ContinuousAt (fun t ↦ (lambdaChartVert lam hlam n).symm (zf t)) t₀ :=
          ((lambdaChartVert lam hlam n).continuousOn_invFun.continuousAt
            ((lambdaChartVert lam hlam n).open_target.mem_nhds hmem_t)).comp hzf_cont
        exact hcont_rhs.congr hloc_symm.symm
      · filter_upwards [hopen] with t ⟨ht, hXt⟩
        change lambdaChartVert lam hlam n (γ t) =
          lambdaChartVert lam hlam n (γ t₀) + ((t - t₀ : ℝ) : ℂ) * vecToComplex ![a, c]
        rw [hγ_X' t ht, hγ_X' t₀ ht₀, (cylPt_mem_lambdaChartVert hlam n hXt (hY t ht)).2,
          (cylPt_mem_lambdaChartVert hlam n hX'0_vert (hY t₀ ht₀)).2]
        apply Complex.ext <;> simp [X'] <;> ring
  refine isFlatGeodesicOn_of_exists_chart hlam hs
    (fun t₀ ht₀ ↦ (hchart_at t₀ ht₀).choose_spec.2.1.continuousWithinAt) fun t₀ ht₀ ↦ ?_
  obtain ⟨i, hi, _, hloc⟩ := hchart_at t₀ ht₀
  exact ⟨i, hi, hloc⟩

/-- Horizontal core geodesic in `staircaseHorizCyl n` at height `Y ∈ (0, H_n)`, traveling with
velocity `(1, 0)` and period `lambdaStepWidth lam n`. -/
@[expose]
def horizCoreGeodesic {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) {Y : ℝ}
    (hY : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n)) (t : ℝ) : InfiniteStaircaseRegular :=
  cylPt hlam n t hY

/-- Formula for `horizCoreGeodesic` in cylinder coordinates. -/
@[simp] theorem horizCoreGeodesic_apply {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) {Y : ℝ}
    (hY : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n)) (t : ℝ) :
    horizCoreGeodesic hlam n hY t = cylPt hlam n t hY := rfl

theorem horizCoreGeodesic_isFlatGeodesic {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) {Y : ℝ}
    (hY : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n)) :
    IsFlatGeodesic hlam ![1, 0] (horizCoreGeodesic hlam n hY) :=
  isFlatGeodesicOn_cylCurve hlam n 0 Y 1 0 isOpen_univ
    (fun _ _ ↦ by simpa using hY) (fun t _ ↦ by simp [horizCoreGeodesic])

theorem horizCoreGeodesic_periodic {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) {Y : ℝ}
    (hY : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n)) (t : ℝ) :
    horizCoreGeodesic hlam n hY (t + lambdaStepWidth lam n) = horizCoreGeodesic hlam n hY t := by
  unfold horizCoreGeodesic
  simpa using cylPt_add_zsmul_width hlam n t 1 hY

theorem horizCoreGeodesic_not_mem_hSeam {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) {Y : ℝ}
    (hY : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n)) (t : ℝ) :
    horizCoreGeodesic hlam n hY t ∉ staircaseHSeam := by
  have hmem := cylPt_mem_horizCyl hlam n t hY
  have hc : horizCoreGeodesic hlam n hY t ∈ staircaseHSeamᶜ := by
    rw [staircaseHSeam_compl_eq_iUnion_horizCyl]; exact Set.mem_iUnion.mpr ⟨n, hmem⟩
  exact hc

/-! ### 3. Horizontal Seam Crossing Analysis for `c > 0` -/

private lemma hSeam_mem_horizChart {lam : ℝ} (hlam : 2 ≤ lam) {q : InfiniteStaircaseRegular}
    (hq : q ∈ staircaseHSeam) :
    (∃ n : ℤ, q ∈ (lambdaChartHorizL lam hlam n).source ∧
      (lambdaChartHorizL lam hlam n q).im = 0 ∧
      (lambdaChartHorizL lam hlam n q).re ∈ Set.Ioo 0 (lambdaStaircaseRoot lam ^ (2 * n))) ∨
    (∃ n : ℤ, q ∈ (lambdaChartHorizR lam hlam n).source ∧
      (lambdaChartHorizR lam hlam n q).im = 0 ∧
      (lambdaChartHorizR lam hlam n q).re ∈
        Set.Ioo 0 (lambdaStaircaseRoot lam ^ (2 * n - 2))) := by
  have hr : 0 < lambdaStaircaseRoot lam := lambdaStaircaseRoot_pos hlam
  obtain ⟨p, rfl, hy⟩ := hq
  have hxne : p.1.2.1.1 ≠ 0 ∧ p.1.2.1.1 ≠ 1 ∧ p.1.2.1.1 ≠ 2 :=
    ⟨fun h ↦ p.2 ⟨Or.inl h, hy⟩, fun h ↦ p.2 ⟨Or.inr (Or.inl h), hy⟩,
      fun h ↦ p.2 ⟨Or.inr (Or.inr h), hy⟩⟩
  rcases hy with hy0 | hy1
  · by_cases hx1 : p.1.2.1.1 < 1
    · right
      have hsrc : (p.1.1 = (p.1.1 + 1) - 1 ∧ p.1.2.1.1 ∈ Set.Ioo (0 : ℝ) 1 ∧
          p.1.2.2.1 ∈ Set.Ico (0 : ℝ) 1) :=
        ⟨by omega, ⟨lt_of_le_of_ne p.1.2.1.2.1 hxne.1.symm, hx1⟩, ⟨by linarith, by linarith⟩⟩
      refine ⟨p.1.1 + 1, (mem_lambdaChartHorizR_source_iff hlam _ p).mpr (Or.inr hsrc), ?_, ?_⟩
      · rw [lambdaChartHorizR_apply_mk hlam _ (Or.inr hsrc)]
        simp only [show p.1.1 ≠ p.1.1 + 1 by omega, ↓reduceIte, hy0, mul_zero, ofReal_zero,
          zero_mul, add_zero, ofReal_im]
      · rw [lambdaChartHorizR_apply_mk hlam _ (Or.inr hsrc)]
        have hp : 0 < lambdaStaircaseRoot lam ^ (2 * (p.1.1 + 1) - 2) := zpow_pos hr _
        simp only [show p.1.1 ≠ p.1.1 + 1 by omega, ↓reduceIte, add_re, ofReal_re, mul_re,
          I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
        exact ⟨mul_pos hp hsrc.2.1.1, by nlinarith [hsrc.2.1.2]⟩
    · left
      have hsrc : (p.1.1 = (p.1.1 - 1) + 1 ∧ p.1.2.1.1 ∈ Set.Ioo (1 : ℝ) 2 ∧
          p.1.2.2.1 ∈ Set.Ico (0 : ℝ) 1) :=
        ⟨by omega, ⟨lt_of_le_of_ne (not_lt.mp hx1) hxne.2.1.symm,
          lt_of_le_of_ne p.1.2.1.2.2 hxne.2.2⟩, ⟨by linarith, by linarith⟩⟩
      refine ⟨p.1.1 - 1, (mem_lambdaChartHorizL_source_iff hlam _ p).mpr (Or.inr hsrc), ?_, ?_⟩
      · rw [lambdaChartHorizL_apply_mk hlam _ (Or.inr hsrc)]
        simp only [show p.1.1 ≠ p.1.1 - 1 by omega, ↓reduceIte, hy0, mul_zero, ofReal_zero,
          zero_mul, add_zero, ofReal_im]
      · rw [lambdaChartHorizL_apply_mk hlam _ (Or.inr hsrc)]
        have hp : 0 < lambdaStaircaseRoot lam ^ (2 * (p.1.1 - 1)) := zpow_pos hr _
        simp only [show p.1.1 ≠ p.1.1 - 1 by omega, ↓reduceIte, add_re, ofReal_re, mul_re,
          I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
        exact ⟨mul_pos hp (by linarith [hsrc.2.1.1]), by nlinarith [hsrc.2.1.2]⟩
  · by_cases hx1 : p.1.2.1.1 < 1
    · left
      have hsrc : (p.1.1 = p.1.1 ∧ p.1.2.1.1 ∈ Set.Ioo (0 : ℝ) 1 ∧
          p.1.2.2.1 ∈ Set.Ioc (0 : ℝ) 1) :=
        ⟨rfl, ⟨lt_of_le_of_ne p.1.2.1.2.1 hxne.1.symm, hx1⟩, ⟨by linarith, by linarith⟩⟩
      refine ⟨p.1.1, (mem_lambdaChartHorizL_source_iff hlam _ p).mpr (Or.inl hsrc), ?_, ?_⟩
      · rw [lambdaChartHorizL_apply_mk hlam _ (Or.inl hsrc)]
        simp only [↓reduceIte, hy1, sub_self, mul_zero, ofReal_zero, zero_mul, add_zero,
          ofReal_im]
      · rw [lambdaChartHorizL_apply_mk hlam _ (Or.inl hsrc)]
        have hp : 0 < lambdaStaircaseRoot lam ^ (2 * p.1.1) := zpow_pos hr _
        simp only [↓reduceIte, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
          mul_one, sub_self, add_zero]
        exact ⟨mul_pos hp hsrc.2.1.1, by nlinarith [hsrc.2.1.2]⟩
    · right
      have hsrc : (p.1.1 = p.1.1 ∧ p.1.2.1.1 ∈ Set.Ioo (1 : ℝ) 2 ∧
          p.1.2.2.1 ∈ Set.Ioc (0 : ℝ) 1) :=
        ⟨rfl, ⟨lt_of_le_of_ne (not_lt.mp hx1) hxne.2.1.symm,
          lt_of_le_of_ne p.1.2.1.2.2 hxne.2.2⟩, ⟨by linarith, by linarith⟩⟩
      refine ⟨p.1.1, (mem_lambdaChartHorizR_source_iff hlam _ p).mpr (Or.inl hsrc), ?_, ?_⟩
      · rw [lambdaChartHorizR_apply_mk hlam _ (Or.inl hsrc)]
        simp only [↓reduceIte, hy1, sub_self, mul_zero, ofReal_zero, zero_mul, add_zero,
          ofReal_im]
      · rw [lambdaChartHorizR_apply_mk hlam _ (Or.inl hsrc)]
        have hp : 0 < lambdaStaircaseRoot lam ^ (2 * p.1.1 - 2) := zpow_pos hr _
        simp only [↓reduceIte, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
          mul_one, sub_self, add_zero]
        exact ⟨mul_pos hp (by linarith [hsrc.2.1.1]), by nlinarith [hsrc.2.1.2]⟩

private lemma horizL_chart_cylPt {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ)
    {q : InfiniteStaircaseRegular} (hq : q ∈ (lambdaChartHorizL lam hlam n).source) :
    let z := lambdaChartHorizL lam hlam n q
    (z.im < 0 → ∃ hY : lambdaStepHeight lam n + z.im ∈ Set.Ioo 0 (lambdaStepHeight lam n),
        q = cylPt hlam n z.re hY ∧ z.re ∈ Set.Ioo 0 (lambdaStaircaseRoot lam ^ (2 * n))) ∧
    (0 < z.im → ∃ hY : z.im ∈ Set.Ioo 0 (lambdaStepHeight lam (n + 1)),
        q = cylPt hlam (n + 1) (lambdaStaircaseRoot lam ^ (2 * (n + 1)) + z.re) hY ∧
        z.re ∈ Set.Ioo 0 (lambdaStaircaseRoot lam ^ (2 * n))) := by
  have hr : 0 < lambdaStaircaseRoot lam := lambdaStaircaseRoot_pos hlam
  have hHn : 0 < lambdaStepHeight lam n := lambdaStepHeight_pos hlam n
  have hHn1 : 0 < lambdaStepHeight lam (n + 1) := lambdaStepHeight_pos hlam (n + 1)
  have hLn : 0 < lambdaStaircaseRoot lam ^ (2 * n) := zpow_pos hr _
  obtain ⟨p, rfl⟩ := staircaseRegMk_surjective q
  have hsrc := (mem_lambdaChartHorizL_source_iff hlam n p).mp hq
  have hval := lambdaChartHorizL_apply_mk hlam n hsrc
  constructor
  · intro him
    rcases hsrc with ⟨h1, hx, hy⟩ | ⟨h1, hx, hy⟩
    · rw [hval] at him ⊢
      simp only [h1, ↓reduceIte, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re,
        I_im, mul_zero, mul_one, sub_self, add_zero, zero_add] at him ⊢
      have hy_lt : p.1.2.2.1 < 1 := by nlinarith
      have hY : lambdaStepHeight lam n + lambdaStepHeight lam n * (p.1.2.2.1 - 1) ∈
          Set.Ioo 0 (lambdaStepHeight lam n) := by
        rw [show lambdaStepHeight lam n + lambdaStepHeight lam n * (p.1.2.2.1 - 1) =
          lambdaStepHeight lam n * p.1.2.2.1 by ring]
        exact ⟨mul_pos hHn hy.1, by nlinarith⟩
      have hX_Ioo : lambdaStaircaseRoot lam ^ (2 * n) * p.1.2.1.1 ∈
          Set.Ioo 0 (lambdaStepWidth lam n) := by
        have hR : 0 < lambdaStaircaseRoot lam ^ (2 * n - 2) := zpow_pos hr _
        rw [lambdaStepWidth_eq]; exact ⟨mul_pos hLn hx.1, by nlinarith [hx.2]⟩
      refine ⟨hY, ?_, mul_pos hLn hx.1, by nlinarith [hx.2]⟩
      have hInt_p : staircaseRegMk p ∈ (lambdaChartInt lam hlam n).source :=
        (mem_lambdaChartInt_source_iff hlam n p).mpr ⟨h1, ⟨hx.1, hx.2.trans one_lt_two⟩,
          ⟨hy.1, hy_lt⟩⟩
      have hpair := cylPt_mem_lambdaChartInt hlam n hX_Ioo hY
      refine (lambdaChartInt lam hlam n).injOn hInt_p hpair.1 ?_
      rw [lambdaChartInt_apply_mk hlam n h1 ⟨hx.1, hx.2.trans one_lt_two⟩ ⟨hy.1, hy_lt⟩,
        hpair.2]
      apply Complex.ext
      · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, lambdaStaircaseStepX_eq, hx.2.le, ↓reduceIte]
      · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add]; ring
    · rw [hval] at him
      simp only [show p.1.1 ≠ n by omega, ↓reduceIte, add_im, ofReal_im, mul_im, ofReal_re,
        I_im, mul_one, I_re, mul_zero, add_zero, zero_add] at him
      nlinarith [hy.1]
  · intro him
    rcases hsrc with ⟨h1, hx, hy⟩ | ⟨h1, hx, hy⟩
    · rw [hval] at him
      simp only [h1, ↓reduceIte, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
        mul_zero, add_zero, zero_add] at him
      nlinarith [hy.2]
    · rw [hval] at him ⊢
      simp only [show p.1.1 ≠ n by omega, ↓reduceIte, add_re, add_im, ofReal_re, ofReal_im,
        mul_re, mul_im, I_re, I_im, mul_zero, mul_one, sub_self, add_zero, zero_add] at him ⊢
      have hy_gt : 0 < p.1.2.2.1 := by nlinarith
      have hY : lambdaStepHeight lam (n + 1) * p.1.2.2.1 ∈
          Set.Ioo 0 (lambdaStepHeight lam (n + 1)) :=
        ⟨mul_pos hHn1 hy_gt, by nlinarith [hy.2]⟩
      have hexp : 2 * (n + 1) - 2 = 2 * n := by omega
      have hX_Ioo : lambdaStaircaseRoot lam ^ (2 * (n + 1)) +
          lambdaStaircaseRoot lam ^ (2 * n) * (p.1.2.1.1 - 1) ∈
          Set.Ioo 0 (lambdaStepWidth lam (n + 1)) := by
        have hL1 : 0 < lambdaStaircaseRoot lam ^ (2 * (n + 1)) := zpow_pos hr _
        rw [lambdaStepWidth_eq]; rw [hexp]
        exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
      refine ⟨hY, ?_, mul_pos hLn (by linarith [hx.1]), by nlinarith [hx.2]⟩
      have hInt_p : staircaseRegMk p ∈ (lambdaChartInt lam hlam (n + 1)).source :=
        (mem_lambdaChartInt_source_iff hlam (n + 1) p).mpr
          ⟨h1, ⟨zero_lt_one.trans hx.1, hx.2⟩, ⟨hy_gt, hy.2⟩⟩
      have hpair := cylPt_mem_lambdaChartInt hlam (n + 1) hX_Ioo hY
      refine (lambdaChartInt lam hlam (n + 1)).injOn hInt_p hpair.1 ?_
      rw [lambdaChartInt_apply_mk hlam (n + 1) h1 ⟨zero_lt_one.trans hx.1, hx.2⟩
        ⟨hy_gt, hy.2⟩, hpair.2]
      apply Complex.ext
      · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, lambdaStaircaseStepX_eq, not_le.mpr hx.1, ↓reduceIte, hexp]
      · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add]

private lemma horizR_chart_cylPt {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ)
    {q : InfiniteStaircaseRegular} (hq : q ∈ (lambdaChartHorizR lam hlam n).source) :
    let z := lambdaChartHorizR lam hlam n q
    (z.im < 0 → ∃ hY : lambdaStepHeight lam n + z.im ∈ Set.Ioo 0 (lambdaStepHeight lam n),
        q = cylPt hlam n (lambdaStaircaseRoot lam ^ (2 * n) + z.re) hY ∧
        z.re ∈ Set.Ioo 0 (lambdaStaircaseRoot lam ^ (2 * n - 2))) ∧
    (0 < z.im → ∃ hY : z.im ∈ Set.Ioo 0 (lambdaStepHeight lam (n - 1)),
        q = cylPt hlam (n - 1) z.re hY ∧
        z.re ∈ Set.Ioo 0 (lambdaStaircaseRoot lam ^ (2 * n - 2))) := by
  have hr : 0 < lambdaStaircaseRoot lam := lambdaStaircaseRoot_pos hlam
  have hHn : 0 < lambdaStepHeight lam n := lambdaStepHeight_pos hlam n
  have hHn1 : 0 < lambdaStepHeight lam (n - 1) := lambdaStepHeight_pos hlam (n - 1)
  have hRn : 0 < lambdaStaircaseRoot lam ^ (2 * n - 2) := zpow_pos hr _
  obtain ⟨p, rfl⟩ := staircaseRegMk_surjective q
  have hsrc := (mem_lambdaChartHorizR_source_iff hlam n p).mp hq
  have hval := lambdaChartHorizR_apply_mk hlam n hsrc
  constructor
  · intro him
    rcases hsrc with ⟨h1, hx, hy⟩ | ⟨h1, hx, hy⟩
    · rw [hval] at him ⊢
      simp only [h1, ↓reduceIte, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re,
        I_im, mul_zero, mul_one, sub_self, add_zero, zero_add] at him ⊢
      have hy_lt : p.1.2.2.1 < 1 := by nlinarith
      have hY : lambdaStepHeight lam n + lambdaStepHeight lam n * (p.1.2.2.1 - 1) ∈
          Set.Ioo 0 (lambdaStepHeight lam n) := by
        rw [show lambdaStepHeight lam n + lambdaStepHeight lam n * (p.1.2.2.1 - 1) =
          lambdaStepHeight lam n * p.1.2.2.1 by ring]
        exact ⟨mul_pos hHn hy.1, by nlinarith⟩
      have hX_Ioo : lambdaStaircaseRoot lam ^ (2 * n) +
          lambdaStaircaseRoot lam ^ (2 * n - 2) * (p.1.2.1.1 - 1) ∈
          Set.Ioo 0 (lambdaStepWidth lam n) := by
        have hLn : 0 < lambdaStaircaseRoot lam ^ (2 * n) := zpow_pos hr _
        rw [lambdaStepWidth_eq]; exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
      refine ⟨hY, ?_, mul_pos hRn (by linarith [hx.1]), by nlinarith [hx.2]⟩
      have hInt_p : staircaseRegMk p ∈ (lambdaChartInt lam hlam n).source :=
        (mem_lambdaChartInt_source_iff hlam n p).mpr ⟨h1, ⟨zero_lt_one.trans hx.1, hx.2⟩,
          ⟨hy.1, hy_lt⟩⟩
      have hpair := cylPt_mem_lambdaChartInt hlam n hX_Ioo hY
      refine (lambdaChartInt lam hlam n).injOn hInt_p hpair.1 ?_
      rw [lambdaChartInt_apply_mk hlam n h1 ⟨zero_lt_one.trans hx.1, hx.2⟩ ⟨hy.1, hy_lt⟩,
        hpair.2]
      apply Complex.ext
      · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, lambdaStaircaseStepX_eq, not_le.mpr hx.1, ↓reduceIte]
      · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add]; ring
    · rw [hval] at him
      simp only [show p.1.1 ≠ n by omega, ↓reduceIte, add_im, ofReal_im, mul_im, ofReal_re,
        I_im, mul_one, I_re, mul_zero, add_zero, zero_add] at him
      nlinarith [hy.1]
  · intro him
    rcases hsrc with ⟨h1, hx, hy⟩ | ⟨h1, hx, hy⟩
    · rw [hval] at him
      simp only [h1, ↓reduceIte, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
        mul_zero, add_zero, zero_add] at him
      nlinarith [hy.2]
    · rw [hval] at him ⊢
      simp only [show p.1.1 ≠ n by omega, ↓reduceIte, add_re, add_im, ofReal_re, ofReal_im,
        mul_re, mul_im, I_re, I_im, mul_zero, mul_one, sub_self, add_zero, zero_add] at him ⊢
      have hy_gt : 0 < p.1.2.2.1 := by nlinarith
      have hY : lambdaStepHeight lam (n - 1) * p.1.2.2.1 ∈
          Set.Ioo 0 (lambdaStepHeight lam (n - 1)) :=
        ⟨mul_pos hHn1 hy_gt, by nlinarith [hy.2]⟩
      have hexp : 2 * (n - 1) = 2 * n - 2 := by omega
      have hX_Ioo : lambdaStaircaseRoot lam ^ (2 * n - 2) * p.1.2.1.1 ∈
          Set.Ioo 0 (lambdaStepWidth lam (n - 1)) := by
        have hR1 : 0 < lambdaStaircaseRoot lam ^ (2 * (n - 1) - 2) := zpow_pos hr _
        have hlt : lambdaStaircaseRoot lam ^ (2 * n - 2) * p.1.2.1.1 <
            lambdaStaircaseRoot lam ^ (2 * n - 2) := by nlinarith [hx.2, hRn]
        rw [lambdaStepWidth_eq]; rw [hexp] at hR1 ⊢
        exact ⟨mul_pos hRn hx.1, by linarith⟩
      refine ⟨hY, ?_, mul_pos hRn hx.1, by nlinarith [hx.2]⟩
      have hInt_p : staircaseRegMk p ∈ (lambdaChartInt lam hlam (n - 1)).source :=
        (mem_lambdaChartInt_source_iff hlam (n - 1) p).mpr ⟨h1, ⟨hx.1, hx.2.trans one_lt_two⟩,
          ⟨hy_gt, hy.2⟩⟩
      have hpair := cylPt_mem_lambdaChartInt hlam (n - 1) hX_Ioo hY
      refine (lambdaChartInt lam hlam (n - 1)).injOn hInt_p hpair.1 ?_
      rw [lambdaChartInt_apply_mk hlam (n - 1) h1 ⟨hx.1, hx.2.trans one_lt_two⟩
        ⟨hy_gt, hy.2⟩, hpair.2]
      apply Complex.ext
      · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, lambdaStaircaseStepX_eq, hx.2.le, ↓reduceIte, hexp]
      · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add]

/-- Local crossing structure at `t₀` where a geodesic of velocity `(a, c)` (`c > 0`) crosses
`staircaseHSeam`. -/
theorem hSeam_crossing_local {lam : ℝ} (hlam : 2 ≤ lam) {a c : ℝ} (hc : 0 < c)
    {γ : ℝ → InfiniteStaircaseRegular} (hγ : IsFlatGeodesic hlam ![a, c] γ)
    {t₀ : ℝ} (ht₀ : γ t₀ ∈ staircaseHSeam) :
    ∃ (ε : ℝ) (nIn nOut : ℤ) (uIn uOut : ℝ),
      0 < ε ∧
      (∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε), t ≠ t₀ → γ t ∉ staircaseHSeam) ∧
      ((nOut = nIn + 1 ∧ uIn ∈ Set.Ioo 0 (lambdaStaircaseRoot lam ^ (2 * nIn)) ∧
          uOut ∈ Set.Ioo (lambdaStaircaseRoot lam ^ (2 * nOut)) (lambdaStepWidth lam nOut)) ∨
        (nOut = nIn - 1 ∧
          uIn ∈ Set.Ioo (lambdaStaircaseRoot lam ^ (2 * nIn)) (lambdaStepWidth lam nIn) ∧
          uOut ∈ Set.Ioo 0 (lambdaStaircaseRoot lam ^ (2 * nOut)))) ∧
      (∀ t ∈ Set.Ioo (t₀ - ε) t₀,
        ∃ hY : lambdaStepHeight lam nIn + c * (t - t₀) ∈ Set.Ioo 0 (lambdaStepHeight lam nIn),
          γ t = cylPt hlam nIn (uIn + a * (t - t₀)) hY) ∧
      (∀ t ∈ Set.Ioo t₀ (t₀ + ε),
        ∃ hY : c * (t - t₀) ∈ Set.Ioo 0 (lambdaStepHeight lam nOut),
          γ t = cylPt hlam nOut (uOut + a * (t - t₀)) hY) := by
  rcases hSeam_mem_horizChart hlam ht₀ with ⟨n, hsrc, him0, hre0⟩ | ⟨n, hsrc, him0, hre0⟩
  · have hloc := hγ.2 t₀ trivial (n, 2) hsrc
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hloc
    let u0 := (lambdaChartHorizL lam hlam n (γ t₀)).re
    have hexp : 2 * (n + 1) - 2 = 2 * n := by omega
    have hre_im : ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε),
        γ t ∈ (lambdaChartHorizL lam hlam n).source ∧
        (lambdaChartHorizL lam hlam n (γ t)).re = u0 + a * (t - t₀) ∧
        (lambdaChartHorizL lam hlam n (γ t)).im = c * (t - t₀) := fun t ht ↦ by
      have hdist : dist t t₀ < ε := by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      obtain ⟨hts, hteq⟩ := hball hdist
      have hteq' : lambdaChartHorizL lam hlam n (γ t) =
          lambdaChartHorizL lam hlam n (γ t₀) +
            ((t - t₀ : ℝ) : ℂ) * vecToComplex ![a, c] := hteq
      refine ⟨hts, ?_, ?_⟩
      · rw [hteq']; simp only [add_re, mul_re, ofReal_re, ofReal_im, vecToComplex_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, sub_zero, u0]; ring
      · rw [hteq']; simp only [add_im, him0, zero_add, mul_im, ofReal_re, ofReal_im,
          vecToComplex_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero]
        ring
    refine ⟨ε, n, n + 1, u0, lambdaStaircaseRoot lam ^ (2 * (n + 1)) + u0, hε, ?_,
      Or.inl ⟨rfl, hre0, by
        rw [lambdaStepWidth_eq]; rw [hexp]
        exact ⟨by linarith [hre0.1], by linarith [hre0.2]⟩⟩, ?_, ?_⟩
    · intro t ht hne
      obtain ⟨hts, _, him⟩ := hre_im t ht
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨hY, hq, _⟩ := (horizL_chart_cylPt hlam n hts).1 (by rw [him]; nlinarith)
        have hm := cylPt_mem_horizCyl hlam n (lambdaChartHorizL lam hlam n (γ t)).re hY
        rw [← hq] at hm
        have hc' : γ t ∈ staircaseHSeamᶜ := by
          rw [staircaseHSeam_compl_eq_iUnion_horizCyl]; exact Set.mem_iUnion.mpr ⟨n, hm⟩
        exact hc'
      · obtain ⟨hY, hq, _⟩ := (horizL_chart_cylPt hlam n hts).2 (by rw [him]; nlinarith)
        have hm := cylPt_mem_horizCyl hlam (n + 1)
          (lambdaStaircaseRoot lam ^ (2 * (n + 1)) + (lambdaChartHorizL lam hlam n (γ t)).re) hY
        rw [← hq] at hm
        have hc' : γ t ∈ staircaseHSeamᶜ := by
          rw [staircaseHSeam_compl_eq_iUnion_horizCyl]; exact Set.mem_iUnion.mpr ⟨n + 1, hm⟩
        exact hc'
    · intro t ht
      obtain ⟨hts, hre, him⟩ := hre_im t ⟨ht.1, ht.2.trans (by linarith)⟩
      obtain ⟨hY, hq, _⟩ := (horizL_chart_cylPt hlam n hts).1 (by rw [him]; nlinarith [ht.2])
      have hY' : lambdaStepHeight lam n + c * (t - t₀) ∈
          Set.Ioo 0 (lambdaStepHeight lam n) := by rwa [← him]
      refine ⟨hY', ?_⟩
      rw [hq, cylPt_eq_iff]
      exact ⟨⟨0, by simp [hre]⟩, by simp [him]⟩
    · intro t ht
      obtain ⟨hts, hre, him⟩ := hre_im t ⟨(by linarith : t₀ - ε < t₀).trans ht.1, ht.2⟩
      obtain ⟨hY, hq, _⟩ := (horizL_chart_cylPt hlam n hts).2 (by rw [him]; nlinarith [ht.1])
      have hY' : c * (t - t₀) ∈ Set.Ioo 0 (lambdaStepHeight lam (n + 1)) := by rwa [← him]
      refine ⟨hY', ?_⟩
      rw [hq, cylPt_eq_iff]
      exact ⟨⟨0, by simp [hre]; ring⟩, by simp [him]⟩
  · have hloc := hγ.2 t₀ trivial (n, 3) hsrc
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hloc
    let u0 := (lambdaChartHorizR lam hlam n (γ t₀)).re
    have hexp : 2 * (n - 1) = 2 * n - 2 := by omega
    have hre_im : ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε),
        γ t ∈ (lambdaChartHorizR lam hlam n).source ∧
        (lambdaChartHorizR lam hlam n (γ t)).re = u0 + a * (t - t₀) ∧
        (lambdaChartHorizR lam hlam n (γ t)).im = c * (t - t₀) := fun t ht ↦ by
      have hdist : dist t t₀ < ε := by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      obtain ⟨hts, hteq⟩ := hball hdist
      have hteq' : lambdaChartHorizR lam hlam n (γ t) =
          lambdaChartHorizR lam hlam n (γ t₀) +
            ((t - t₀ : ℝ) : ℂ) * vecToComplex ![a, c] := hteq
      refine ⟨hts, ?_, ?_⟩
      · rw [hteq']; simp only [add_re, mul_re, ofReal_re, ofReal_im, vecToComplex_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, sub_zero, u0]; ring
      · rw [hteq']; simp only [add_im, him0, zero_add, mul_im, ofReal_re, ofReal_im,
          vecToComplex_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero]
        ring
    refine ⟨ε, n, n - 1, lambdaStaircaseRoot lam ^ (2 * n) + u0, u0, hε, ?_,
      Or.inr ⟨rfl, by
        rw [lambdaStepWidth_eq]; exact ⟨by linarith [hre0.1], by linarith [hre0.2]⟩,
        by rw [hexp]; exact hre0⟩, ?_, ?_⟩
    · intro t ht hne
      obtain ⟨hts, _, him⟩ := hre_im t ht
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨hY, hq, _⟩ := (horizR_chart_cylPt hlam n hts).1 (by rw [him]; nlinarith)
        have hm := cylPt_mem_horizCyl hlam n
          (lambdaStaircaseRoot lam ^ (2 * n) + (lambdaChartHorizR lam hlam n (γ t)).re) hY
        rw [← hq] at hm
        have hc' : γ t ∈ staircaseHSeamᶜ := by
          rw [staircaseHSeam_compl_eq_iUnion_horizCyl]; exact Set.mem_iUnion.mpr ⟨n, hm⟩
        exact hc'
      · obtain ⟨hY, hq, _⟩ := (horizR_chart_cylPt hlam n hts).2 (by rw [him]; nlinarith)
        have hm := cylPt_mem_horizCyl hlam (n - 1) (lambdaChartHorizR lam hlam n (γ t)).re hY
        rw [← hq] at hm
        have hc' : γ t ∈ staircaseHSeamᶜ := by
          rw [staircaseHSeam_compl_eq_iUnion_horizCyl]; exact Set.mem_iUnion.mpr ⟨n - 1, hm⟩
        exact hc'
    · intro t ht
      obtain ⟨hts, hre, him⟩ := hre_im t ⟨ht.1, ht.2.trans (by linarith)⟩
      obtain ⟨hY, hq, _⟩ := (horizR_chart_cylPt hlam n hts).1 (by rw [him]; nlinarith [ht.2])
      have hY' : lambdaStepHeight lam n + c * (t - t₀) ∈
          Set.Ioo 0 (lambdaStepHeight lam n) := by rwa [← him]
      refine ⟨hY', ?_⟩
      rw [hq, cylPt_eq_iff]
      exact ⟨⟨0, by simp [hre]; ring⟩, by simp [him]⟩
    · intro t ht
      obtain ⟨hts, hre, him⟩ := hre_im t ⟨(by linarith : t₀ - ε < t₀).trans ht.1, ht.2⟩
      obtain ⟨hY, hq, _⟩ := (horizR_chart_cylPt hlam n hts).2 (by rw [him]; nlinarith [ht.1])
      have hY' : c * (t - t₀) ∈ Set.Ioo 0 (lambdaStepHeight lam (n - 1)) := by rwa [← him]
      refine ⟨hY', ?_⟩
      rw [hq, cylPt_eq_iff]
      exact ⟨⟨0, by simp [hre]⟩, by simp [him]⟩

theorem cylPt_chart_im {lam : ℝ} (hlam : 2 ≤ lam) {n : ℤ} {q : InfiniteStaircaseRegular}
    (hq : q ∈ staircaseHorizCyl n) :
    ∃ (e : OpenPartialHomeomorph InfiniteStaircaseRegular ℂ) (Y₀ : ℝ),
      Y₀ ∈ Set.Ioo 0 (lambdaStepHeight lam n) ∧
      q ∈ e.source ∧ (e q).im = Y₀ ∧
      ∀ (X Y : ℝ) (hY : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n)),
        cylPt hlam n X hY ∈ e.source → (e (cylPt hlam n X hY)).im = Y := by
  have hH : 0 < lambdaStepHeight lam n := lambdaStepHeight_pos hlam n
  have hr : 0 < lambdaStaircaseRoot lam := lambdaStaircaseRoot_pos hlam
  obtain ⟨X₀, Y₀, hY₀, hX₀, hq_eq⟩ := exists_cylPt_of_mem_horizCyl hlam hq
  by_cases hXpos : 0 < X₀
  · have hpair := cylPt_mem_lambdaChartInt hlam n ⟨hXpos, hX₀.2⟩ hY₀
    refine ⟨lambdaChartInt lam hlam n, Y₀, hY₀, hq_eq ▸ hpair.1, ?_,
      fun X Y hY hsrc ↦ ?_⟩
    · rw [hq_eq, hpair.2]; simp
    · unfold cylPt at hsrc ⊢
      have hs := (mem_lambdaChartInt_source_iff hlam n _).mp hsrc
      rw [lambdaChartInt_apply_mk hlam n hs.1 hs.2.1 hs.2.2]
      simp [mul_div_cancel₀ _ hH.ne']
  · have hXzero : X₀ = 0 := le_antisymm (not_lt.mp hXpos) hX₀.1
    have hXvert : X₀ ∈ Set.Ioo (-(lambdaStaircaseRoot lam ^ (2 * n - 2)))
        (lambdaStaircaseRoot lam ^ (2 * n)) := by
      rw [hXzero]; exact ⟨neg_lt_zero.mpr (zpow_pos hr _), zpow_pos hr _⟩
    have hpair := cylPt_mem_lambdaChartVert hlam n hXvert hY₀
    refine ⟨lambdaChartVert lam hlam n, Y₀, hY₀, hq_eq ▸ hpair.1, ?_,
      fun X Y hY hsrc ↦ ?_⟩
    · rw [hq_eq, hpair.2]; simp
    · unfold cylPt at hsrc ⊢
      have hs := (mem_lambdaChartVert_source_iff hlam n _).mp hsrc
      rw [lambdaChartVert_apply_mk hlam n hs.1 hs.2.1 hs.2.2]
      simp [mul_div_cancel₀ _ hH.ne']

private lemma not_mem_horizCyl_of_tendsto_top {lam : ℝ} (hlam : 2 ≤ lam) {n : ℤ}
    {X₀ Y₀ a c t₀ tMax : ℝ} (ht₀ : t₀ < tMax)
    {γ : ℝ → InfiniteStaircaseRegular} (hcont : ContinuousAt γ tMax)
    (hγ_eq : ∀ t ∈ Set.Ioo t₀ tMax,
      ∃ hY : Y₀ + c * t ∈ Set.Ioo 0 (lambdaStepHeight lam n),
        γ t = cylPt hlam n (X₀ + a * t) hY)
    (htop : Y₀ + c * tMax = lambdaStepHeight lam n) :
    γ tMax ∉ staircaseHorizCyl n := by
  intro hmem
  obtain ⟨e, Ys, hYs, hsrc, him_eq, hchart_im⟩ := cylPt_chart_im hlam hmem
  have he_cont : ContinuousAt (fun t ↦ (e (γ t)).im) tMax :=
    Complex.continuous_im.continuousAt.comp
      ((e.continuousOn.continuousAt (e.open_source.mem_nhds hsrc)).comp hcont)
  have ht1 : Tendsto (fun t ↦ (e (γ t)).im) (𝓝[<] tMax) (𝓝 Ys) := by
    rw [← him_eq]; exact he_cont.tendsto.mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun t ↦ Y₀ + c * t) (𝓝[<] tMax) (𝓝 (lambdaStepHeight lam n)) := by
    rw [← htop]
    exact (by fun_prop : Continuous fun t ↦ Y₀ + c * t).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hev : (fun t ↦ (e (γ t)).im) =ᶠ[𝓝[<] tMax] (fun t ↦ Y₀ + c * t) := by
    have hmem_src : ∀ᶠ t in 𝓝[<] tMax, γ t ∈ e.source :=
      nhdsWithin_le_nhds (hcont.preimage_mem_nhds (e.open_source.mem_nhds hsrc))
    have hIoo : ∀ᶠ t in 𝓝[<] tMax, t ∈ Set.Ioo t₀ tMax := Ioo_mem_nhdsLT ht₀
    filter_upwards [hmem_src, hIoo] with t ht_src ht_Ioo
    obtain ⟨hY, hγt⟩ := hγ_eq t ht_Ioo
    rw [hγt] at ht_src ⊢
    exact hchart_im _ _ hY ht_src
  have hEq : Ys = lambdaStepHeight lam n := tendsto_nhds_unique ht1 (ht2.congr' hev.symm)
  exact hYs.2.ne hEq

theorem finite_hCross_Icc {lam : ℝ} (hlam : 2 ≤ lam) {a c T : ℝ} (hc : 0 < c)
    {γ : ℝ → InfiniteStaircaseRegular} (hγ : IsFlatGeodesic hlam ![a, c] γ) :
    {t ∈ Set.Icc 0 T | γ t ∈ staircaseHSeam}.Finite := by
  let K : Set ℝ := Set.Icc 0 T ∩ γ ⁻¹' staircaseHSeam
  have hK_comp : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_staircaseHSeam.preimage (continuousOn_univ.mp hγ.1))
  have hcov : ∀ t : ℝ, ∃ U : Set ℝ,
      IsOpen U ∧ (t ∈ K → t ∈ U ∧ U ∩ K = {t}) := fun t ↦ by
    by_cases ht : t ∈ K
    · obtain ⟨ε, _, _, _, _, hε, hiso, _⟩ := hSeam_crossing_local hlam hc hγ ht.2
      refine ⟨Set.Ioo (t - ε) (t + ε), isOpen_Ioo,
        fun _ ↦ ⟨⟨by linarith, by linarith⟩, ?_⟩⟩
      ext r; constructor
      · rintro ⟨hrU, hrK⟩
        by_contra hne
        exact hiso r hrU hne hrK.2
      · rintro rfl; exact ⟨⟨by linarith, by linarith⟩, ht⟩
    · exact ⟨Set.univ, isOpen_univ, fun h ↦ absurd h ht⟩
  choose U hUo hUK using hcov
  obtain ⟨b', hb'sub, hb'fin, hcov'⟩ := hK_comp.elim_finite_subcover_image
    (fun t _ ↦ hUo t) (fun t ht ↦ Set.mem_iUnion₂.mpr ⟨t, ht, (hUK t ht).1⟩)
  have hsub : K ⊆ b' := fun t ht ↦ by
    obtain ⟨r, hrb', htr⟩ := Set.mem_iUnion₂.mp (hcov' ht)
    have hrK : r ∈ K := hb'sub hrb'
    have hEq : t = r := Set.mem_singleton_iff.mp ((hUK r hrK).2 ▸ ⟨htr, ht⟩)
    rwa [hEq]
  exact hb'fin.subset hsub

theorem nonempty_hCross_Ico {lam : ℝ} (hlam : 2 ≤ lam) {a c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    {γ : ℝ → InfiniteStaircaseRegular} (hγ : IsFlatGeodesic hlam ![a, c] γ)
    (hper : ∀ t, γ (t + T) = γ t) :
    {t ∈ Set.Ico 0 T | γ t ∈ staircaseHSeam}.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hnever : ∀ t : ℝ, γ t ∉ staircaseHSeam := fun t hmem ↦ by
    let k : ℤ := ⌊t / T⌋
    let t' : ℝ := t - (k : ℝ) * T
    have ht' : t' ∈ Set.Ico 0 T := by
      have := Int.floor_add_fract (t / T)
      have hmul := congrArg (· * T) this
      rw [div_mul_cancel₀ _ hT.ne', add_mul] at hmul
      have hEq : t' = Int.fract (t / T) * T := by dsimp only [t', k]; linarith
      rw [hEq]
      exact ⟨mul_nonneg (Int.fract_nonneg _) hT.le,
        (mul_lt_iff_lt_one_left hT).mpr (Int.fract_lt_one _)⟩
    have hper_z : ∀ m : ℤ, ∀ r : ℝ, γ (r + (m : ℝ) * T) = γ r := by
      intro m; induction m using Int.induction_on with
      | zero => intro r; simp
      | succ n ih =>
        intro r
        have hstep : r + (((n : ℤ) + 1 : ℤ) : ℝ) * T = (r + ((n : ℤ) : ℝ) * T) + T := by
          push_cast; ring
        rw [hstep, hper, ih]
      | pred n ih =>
        intro r
        have hstep := hper (r + (((-(n : ℤ) - 1 : ℤ) : ℝ) * T))
        have hrew : r + (((-(n : ℤ) - 1 : ℤ) : ℝ) * T) + T =
            r + ((-(n : ℤ) : ℤ) : ℝ) * T := by push_cast; ring
        rw [hrew, ih] at hstep
        exact hstep.symm
    have hEq : γ t' = γ t := by
      have h1 := hper_z k t'
      rw [show t' + (k : ℝ) * T = t by dsimp only [t']; ring] at h1
      exact h1.symm
    have : t' ∈ ({t ∈ Set.Ico 0 T | γ t ∈ staircaseHSeam} : Set ℝ) :=
      ⟨ht', hEq.symm ▸ hmem⟩
    rw [hemp] at this; exact this
  have h0_cyl : γ 0 ∈ ⋃ n : ℤ, staircaseHorizCyl n := by
    rw [← staircaseHSeam_compl_eq_iUnion_horizCyl]; exact hnever 0
  obtain ⟨n, hn0⟩ := Set.mem_iUnion.mp h0_cyl
  have hall_n : ∀ t : ℝ, γ t ∈ staircaseHorizCyl n := by
    let U : Set ℝ := γ ⁻¹' staircaseHorizCyl n
    let V : Set ℝ := γ ⁻¹' (⋃ m ≠ n, staircaseHorizCyl m)
    have hU : IsOpen U := (isOpen_staircaseHorizCyl n).preimage (continuousOn_univ.mp hγ.1)
    have hV : IsOpen V :=
      (isOpen_iUnion fun m ↦ isOpen_iUnion fun _ ↦ isOpen_staircaseHorizCyl m).preimage
        (continuousOn_univ.mp hγ.1)
    have hcov : Set.univ ⊆ U ∪ V := fun t _ ↦ by
      have hm : γ t ∈ ⋃ m : ℤ, staircaseHorizCyl m := by
        rw [← staircaseHSeam_compl_eq_iUnion_horizCyl]; exact hnever t
      obtain ⟨m, hmt⟩ := Set.mem_iUnion.mp hm
      by_cases hmn : m = n
      · exact Or.inl (show γ t ∈ staircaseHorizCyl n from hmn ▸ hmt)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨m, hmn, hmt⟩)
    intro t
    by_contra hnt
    have hVt : t ∈ V := (hcov trivial).resolve_left hnt
    obtain ⟨r, _, hrU, hrV⟩ :=
      isPreconnected_univ U V hU hV hcov ⟨0, trivial, hn0⟩ ⟨t, trivial, hVt⟩
    obtain ⟨m, hmn, hrm⟩ := Set.mem_iUnion₂.mp hrV
    exact Set.disjoint_left.mp (staircaseHorizCyl_disjoint hmn) hrm hrU
  obtain ⟨X₀, Y₀, hY₀, _, hγ0⟩ := exists_cylPt_of_mem_horizCyl hlam hn0
  let tMax : ℝ := (lambdaStepHeight lam n - Y₀) / c
  have htMax_pos : 0 < tMax := div_pos (by linarith [hY₀.2]) hc
  let I : Set ℝ := Set.Ioo (-(Y₀ / c)) tMax
  have hY_I : ∀ t ∈ I, Y₀ + c * t ∈ Set.Ioo 0 (lambdaStepHeight lam n) := fun t ht ↦ by
    have h1 : -Y₀ < c * t := by
      have := mul_lt_mul_of_pos_left ht.1 hc
      rwa [mul_neg, mul_div_cancel₀ _ hc.ne'] at this
    have h2 : c * t < lambdaStepHeight lam n - Y₀ := by
      have := mul_lt_mul_of_pos_left ht.2 hc
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    exact ⟨by linarith, by linarith⟩
  let γc : ℝ → InfiniteStaircaseRegular := fun t ↦
    if h : t ∈ I then cylPt hlam n (X₀ + a * t) (hY_I t h) else γ 0
  have hγc_eq : ∀ t (ht : t ∈ I), γc t = cylPt hlam n (X₀ + a * t) (hY_I t ht) :=
    fun t ht ↦ by dsimp only [γc]; split_ifs; rfl
  have hγc_geo : IsFlatGeodesicOn hlam ![a, c] I γc :=
    isFlatGeodesicOn_cylCurve hlam n X₀ Y₀ a c isOpen_Ioo hY_I hγc_eq
  have h0I : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr (div_pos hY₀.1 hc), htMax_pos⟩
  have hEq0 : γ 0 = γc 0 := by simp [γc, h0I, hγ0]
  have hEqI : ∀ t ∈ I, γ t = γc t :=
    isFlatGeodesicOn_eq_of_eq hlam isOpen_Ioo isPreconnected_Ioo
      (isFlatGeodesicOn_mono hlam hγ (Set.subset_univ I)) hγc_geo h0I hEq0
  have hnot_cyl : γ tMax ∉ staircaseHorizCyl n :=
    not_mem_horizCyl_of_tendsto_top hlam (X₀ := X₀) (Y₀ := Y₀) (a := a) (c := c)
      ((neg_lt_zero.mpr (div_pos hY₀.1 hc)).trans htMax_pos)
      (continuousOn_univ.mp hγ.1).continuousAt
      (fun t ht ↦ ⟨hY_I t ht, (hEqI t ht).trans (hγc_eq t ht)⟩)
      (by dsimp only [tMax]; rw [mul_div_cancel₀ _ hc.ne']; ring)
  exact hnot_cyl (hall_n tMax)

theorem segment_between_hCross {lam : ℝ} (hlam : 2 ≤ lam) {a c t₁ t₂ uOut₁ uIn₂ : ℝ}
    {n₁ n₂ : ℤ} (hc : 0 < c) (ht : t₁ < t₂)
    {γ : ℝ → InfiniteStaircaseRegular} (hγ : IsFlatGeodesic hlam ![a, c] γ)
    (hno : ∀ t ∈ Set.Ioo t₁ t₂, γ t ∉ staircaseHSeam)
    (hright : ∃ ε > 0, ∀ t ∈ Set.Ioo t₁ (t₁ + ε),
      ∃ hY : c * (t - t₁) ∈ Set.Ioo 0 (lambdaStepHeight lam n₁),
        γ t = cylPt hlam n₁ (uOut₁ + a * (t - t₁)) hY)
    (hleft : ∃ ε > 0, ∀ t ∈ Set.Ioo (t₂ - ε) t₂,
      ∃ hY : lambdaStepHeight lam n₂ + c * (t - t₂) ∈ Set.Ioo 0 (lambdaStepHeight lam n₂),
        γ t = cylPt hlam n₂ (uIn₂ + a * (t - t₂)) hY) :
    n₁ = n₂ ∧
    t₂ - t₁ = lambdaStepHeight lam n₁ / c ∧
    (∃ k : ℤ, uIn₂ - uOut₁ = (a / c) * lambdaStepHeight lam n₁ +
        (k : ℝ) * lambdaStepWidth lam n₁) ∧
    (∀ t ∈ Set.Ioo t₁ t₂,
      ∃ hY : c * (t - t₁) ∈ Set.Ioo 0 (lambdaStepHeight lam n₁),
        γ t = cylPt hlam n₁ (uOut₁ + a * (t - t₁)) hY) := by
  obtain ⟨ε₁, hε₁, hr_eq⟩ := hright
  obtain ⟨ε₂, hε₂, hl_eq⟩ := hleft
  have hH₁ : 0 < lambdaStepHeight lam n₁ := lambdaStepHeight_pos hlam n₁
  let tA : ℝ := (t₁ + min t₂ (t₁ + ε₁)) / 2
  have htA_Ioo : tA ∈ Set.Ioo t₁ t₂ :=
    ⟨by dsimp only [tA]; linarith [lt_min ht (show t₁ < t₁ + ε₁ by linarith)],
     by dsimp only [tA]; linarith [min_le_left t₂ (t₁ + ε₁)]⟩
  have htA_r : tA ∈ Set.Ioo t₁ (t₁ + ε₁) :=
    ⟨htA_Ioo.1, by dsimp only [tA]; linarith [min_le_right t₂ (t₁ + ε₁)]⟩
  have htA_cyl : γ tA ∈ staircaseHorizCyl n₁ := by
    obtain ⟨hY, hγtA⟩ := hr_eq tA htA_r
    rw [hγtA]; exact cylPt_mem_horizCyl hlam n₁ _ hY
  have hall_n₁ : ∀ t ∈ Set.Ioo t₁ t₂, γ t ∈ staircaseHorizCyl n₁ := by
    let U : Set ℝ := γ ⁻¹' staircaseHorizCyl n₁
    let V : Set ℝ := γ ⁻¹' (⋃ m ≠ n₁, staircaseHorizCyl m)
    have hU : IsOpen U := (isOpen_staircaseHorizCyl n₁).preimage (continuousOn_univ.mp hγ.1)
    have hV : IsOpen V :=
      (isOpen_iUnion fun m ↦ isOpen_iUnion fun _ ↦ isOpen_staircaseHorizCyl m).preimage
        (continuousOn_univ.mp hγ.1)
    have hcov : Set.Ioo t₁ t₂ ⊆ U ∪ V := fun t ht' ↦ by
      have hm : γ t ∈ ⋃ m : ℤ, staircaseHorizCyl m := by
        rw [← staircaseHSeam_compl_eq_iUnion_horizCyl]; exact hno t ht'
      obtain ⟨m, hmt⟩ := Set.mem_iUnion.mp hm
      by_cases hmn : m = n₁
      · exact Or.inl (show γ t ∈ staircaseHorizCyl n₁ from hmn ▸ hmt)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨m, hmn, hmt⟩)
    intro t ht'
    by_contra hnt
    have hVt : t ∈ V := (hcov ht').resolve_left hnt
    obtain ⟨r, _, hrU, hrV⟩ :=
      isPreconnected_Ioo U V hU hV hcov ⟨tA, htA_Ioo, htA_cyl⟩ ⟨t, ht', hVt⟩
    obtain ⟨m, hmn, hrm⟩ := Set.mem_iUnion₂.mp hrV
    exact Set.disjoint_left.mp (staircaseHorizCyl_disjoint hmn) hrm hrU
  let tB : ℝ := (max t₁ (t₂ - ε₂) + t₂) / 2
  have htB_Ioo : tB ∈ Set.Ioo t₁ t₂ :=
    ⟨by dsimp only [tB]; linarith [le_max_left t₁ (t₂ - ε₂)],
     by dsimp only [tB]; linarith [max_lt ht (show t₂ - ε₂ < t₂ by linarith)]⟩
  have htB_l : tB ∈ Set.Ioo (t₂ - ε₂) t₂ :=
    ⟨by dsimp only [tB]; linarith [le_max_right t₁ (t₂ - ε₂)], htB_Ioo.2⟩
  have hn_eq : n₁ = n₂ := by
    obtain ⟨hY, hγtB⟩ := hl_eq tB htB_l
    have h1 := hall_n₁ tB htB_Ioo
    have h2 : γ tB ∈ staircaseHorizCyl n₂ := by
      rw [hγtB]; exact cylPt_mem_horizCyl hlam n₂ _ hY
    by_contra hne
    exact Set.disjoint_left.mp (staircaseHorizCyl_disjoint hne) h1 h2
  subst hn_eq
  let tEnd : ℝ := min t₂ (t₁ + lambdaStepHeight lam n₁ / c)
  have htEnd_gt : t₁ < tEnd := lt_min ht (by linarith [div_pos hH₁ hc])
  have hY_End : ∀ t ∈ Set.Ioo t₁ tEnd,
      (-c * t₁) + c * t ∈ Set.Ioo 0 (lambdaStepHeight lam n₁) := fun t ht' ↦ by
    have h2 : c * (t - t₁) < lambdaStepHeight lam n₁ := by
      have hlt : t - t₁ < lambdaStepHeight lam n₁ / c := by
        linarith [ht'.2, min_le_right t₂ (t₁ + lambdaStepHeight lam n₁ / c)]
      have := mul_lt_mul_of_pos_left hlt hc
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    exact ⟨by nlinarith [ht'.1], by linarith⟩
  let γc : ℝ → InfiniteStaircaseRegular := fun t ↦
    if h : t ∈ Set.Ioo t₁ tEnd then
      cylPt hlam n₁ ((uOut₁ - a * t₁) + a * t) (hY_End t h)
    else γ t₁
  have hγc_eq : ∀ t (ht' : t ∈ Set.Ioo t₁ tEnd),
      γc t = cylPt hlam n₁ ((uOut₁ - a * t₁) + a * t) (hY_End t ht') :=
    fun t ht' ↦ by dsimp only [γc]; split_ifs; rfl
  have hγc_geo : IsFlatGeodesicOn hlam ![a, c] (Set.Ioo t₁ tEnd) γc :=
    isFlatGeodesicOn_cylCurve hlam n₁ (uOut₁ - a * t₁) (-c * t₁) a c isOpen_Ioo hY_End hγc_eq
  let tC : ℝ := (t₁ + min tEnd (t₁ + ε₁)) / 2
  have htC_End : tC ∈ Set.Ioo t₁ tEnd :=
    ⟨by dsimp only [tC]; linarith [lt_min htEnd_gt (show t₁ < t₁ + ε₁ by linarith)],
     by dsimp only [tC]; linarith [min_le_left tEnd (t₁ + ε₁)]⟩
  have htC_r : tC ∈ Set.Ioo t₁ (t₁ + ε₁) :=
    ⟨htC_End.1, by dsimp only [tC]; linarith [min_le_right tEnd (t₁ + ε₁)]⟩
  have hEq_tC : γ tC = γc tC := by
    obtain ⟨hYr, hγr⟩ := hr_eq tC htC_r
    rw [hγc_eq tC htC_End, hγr, cylPt_eq_iff]
    exact ⟨⟨0, by ring⟩, by ring⟩
  have hEq_End : ∀ t ∈ Set.Ioo t₁ tEnd, γ t = γc t :=
    isFlatGeodesicOn_eq_of_eq hlam isOpen_Ioo isPreconnected_Ioo
      (isFlatGeodesicOn_mono hlam hγ (Set.subset_univ _)) hγc_geo htC_End hEq_tC
  have ht₂_le : t₂ ≤ t₁ + lambdaStepHeight lam n₁ / c := by
    by_contra hgt
    push Not at hgt
    have htEnd_eq : tEnd = t₁ + lambdaStepHeight lam n₁ / c := min_eq_right hgt.le
    have htEnd_Ioo : tEnd ∈ Set.Ioo t₁ t₂ := ⟨htEnd_gt, htEnd_eq ▸ hgt⟩
    have hnot := not_mem_horizCyl_of_tendsto_top hlam
      (X₀ := uOut₁ - a * t₁) (Y₀ := -c * t₁) (a := a) (c := c) htEnd_gt
      (continuousOn_univ.mp hγ.1).continuousAt
      (fun t ht' ↦ ⟨hY_End t ht', (hEq_End t ht').trans (hγc_eq t ht')⟩)
      (by rw [htEnd_eq, mul_add, mul_div_cancel₀ _ hc.ne']; ring)
    exact hnot (hall_n₁ tEnd htEnd_Ioo)
  have htEnd_eq : tEnd = t₂ := min_eq_left ht₂_le
  have hEq_full : ∀ t ∈ Set.Ioo t₁ t₂,
      ∃ hY : c * (t - t₁) ∈ Set.Ioo 0 (lambdaStepHeight lam n₁),
        γ t = cylPt hlam n₁ (uOut₁ + a * (t - t₁)) hY := fun t ht' ↦ by
    have htE : t ∈ Set.Ioo t₁ tEnd := htEnd_eq.symm ▸ ht'
    have hY' : c * (t - t₁) ∈ Set.Ioo 0 (lambdaStepHeight lam n₁) := by
      have := hY_End t htE; rwa [show -c * t₁ + c * t = c * (t - t₁) by ring] at this
    refine ⟨hY', ?_⟩
    have h1 := (hEq_End t htE).trans (hγc_eq t htE)
    rw [h1, cylPt_eq_iff]
    exact ⟨⟨0, by ring⟩, by ring⟩
  obtain ⟨hY1, hγ1⟩ := hEq_full tB htB_Ioo
  obtain ⟨hY2, hγ2⟩ := hl_eq tB htB_l
  have hcmp := (cylPt_eq_iff hlam n₁ hY1 hY2).mp (hγ1.symm.trans hγ2)
  have hdt : t₂ - t₁ = lambdaStepHeight lam n₁ / c := by
    rw [eq_div_iff hc.ne']; linarith [hcmp.2]
  obtain ⟨k, hk⟩ := hcmp.1
  refine ⟨rfl, hdt, ⟨-k, ?_⟩, hEq_full⟩
  push_cast
  have hmul : (a / c) * lambdaStepHeight lam n₁ = a * (t₂ - t₁) := by
    rw [hdt]; field_simp [hc.ne']
  linarith

end PaperLib.Dynamics
