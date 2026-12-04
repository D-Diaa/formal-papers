module

public import PaperLib.Topology.Semicontinuity.SetValued.Basic

import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Closed-Graph Upper Hemicontinuity under Compact Range and Compact Images

This module establishes the compact-range closed-graph upper hemicontinuity theorems for set-valued
mappings `S : X → Set Y` between general topological spaces (Berge, *Topological Spaces*, Chapter
VI, §1; Aubin–Frankowska, *Set-Valued Analysis*, Proposition 1.4.8), together with compact-image
preservation (Aubin–Frankowska, Proposition 1.4.9) and non-proper metric-space witnesses:

- **Compact-range closed-graph theorems**:
  `PaperLib.SetValued.upperHemicontinuousWithinAt_of_isClosed_graphOn_of_isCompact`,
  `PaperLib.SetValued.upperHemicontinuousAt_of_isClosed_graphOn_of_isCompact`,
  `PaperLib.SetValued.upperHemicontinuousOn_of_isClosed_graphOn_of_isCompact`,
  `PaperLib.SetValued.upperHemicontinuousOn_of_isClosed_graphOn_of_subset_isCompact`, and
  `PaperLib.SetValued.upperHemicontinuous_of_isClosed_graphOn_of_subset_isCompact` deduce upper
  hemicontinuity from closedness of `graphOn A S` and compactness of an enclosing set `K ⊆ Y`,
  requiring zero metric, properness, countability, or separation hypotheses on `X` or `Y`.
- **Compact fibers and compact-image preservation**:
  `PaperLib.SetValued.isCompact_apply_of_isClosed_graphOn_of_subset_isCompact` and
  `PaperLib.SetValued.isCompact_imageOn_of_upperHemicontinuousOn` show that closed-graph
  compact-range correspondences have compact fibers and that upper hemicontinuous
  compact-valued correspondences preserve compact sets.
- **Sharpness witnesses on `Set.Ioi (0 : ℝ)`**:
  `PaperLib.SetValued.not_properSpace_Ioi`, `PaperLib.SetValued.compactRangeIntervalMap`,
  `PaperLib.SetValued.boundedNonCompactMap`,
  `PaperLib.SetValued.exists_nonProper_closedGraph_compactRange_upperHemicontinuous`, and
  `PaperLib.SetValued.exists_closedGraph_bounded_not_upperHemicontinuousAt` exhibit a
  genuinely set-valued compact-range correspondence into the non-proper metric space `(0, ∞)`
  and prove that global metric boundedness with closed graph and nonempty compact fibers does
  not suffice for upper hemicontinuity when `Y` is not proper.

## Main definitions

- `PaperLib.SetValued.compactRangeIntervalMap`, `PaperLib.SetValued.boundedNonCompactMap`.

## Main results

- `PaperLib.SetValued.upperHemicontinuousWithinAt_of_isClosed_graphOn_of_isCompact`,
  `PaperLib.SetValued.upperHemicontinuousAt_of_isClosed_graphOn_of_isCompact`,
  `PaperLib.SetValued.upperHemicontinuousOn_of_isClosed_graphOn_of_isCompact`.
- `PaperLib.SetValued.upperHemicontinuousOn_of_isClosed_graphOn_of_subset_isCompact`,
  `PaperLib.SetValued.upperHemicontinuous_of_isClosed_graphOn_of_subset_isCompact`,
  `PaperLib.SetValued.isCompact_apply_of_isClosed_graphOn_of_subset_isCompact`.
- `PaperLib.SetValued.isCompact_imageOn_of_upperHemicontinuousOn`.
- `PaperLib.SetValued.not_properSpace_Ioi`,
  `PaperLib.SetValued.exists_nonProper_closedGraph_compactRange_upperHemicontinuous`,
  `PaperLib.SetValued.exists_closedGraph_bounded_not_upperHemicontinuousAt`.

## References

- J.-P. Aubin and H. Frankowska, *Set-Valued Analysis*, Birkhäuser, Boston, 2009,
  doi:10.1007/978-0-8176-4848-0.
- C. D. Aliprantis and K. C. Border, *Infinite Dimensional Analysis: A Hitchhiker's Guide*,
  Springer-Verlag, Berlin, 2006, doi:10.1007/978-3-662-03961-8.
- C. Berge, *Topological Spaces*, Chapter VI, §1.
-/

public section

open Filter Set Topology

namespace PaperLib.SetValued

/-! ### Closed-graph upper hemicontinuity under compact range -/

section CompactRange

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Closed-graph upper hemicontinuity under local compact range**: if `graphOn A S` is closed
in `X × Y` and `S` maps `U₀ ∩ A` into a compact subset `K ⊆ Y` for some open neighborhood `U₀` of
`x₀`, then `S` is upper hemicontinuous at `x₀` within `A`. No countability, separation, or metric
assumptions on `X` or `Y` are required. -/
theorem upperHemicontinuousWithinAt_of_isClosed_graphOn_of_isCompact
    {A : Set X} {S : X → Set Y} (hG : IsClosed (graphOn A S)) {x₀ : X}
    (hcomp : ∃ U₀ : Set X, ∃ K : Set Y,
      IsOpen U₀ ∧ x₀ ∈ U₀ ∧ IsCompact K ∧ imageOn (U₀ ∩ A) S ⊆ K) :
    UpperHemicontinuousWithinAt S A x₀ := by
  classical
  rw [upperHemicontinuousWithinAt_iff_forall_isOpen]
  intro V hV hSV
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  obtain ⟨U₀, K, hU₀_open, hx₀_U₀, hK_compact, hK_sub⟩ := hcomp
  have hfreq : ∃ᶠ x in 𝓝[A] x₀, x ∈ U₀ ∩ A ∧ ¬ S x ⊆ V :=
    (hnot.and_eventually (Filter.inter_mem (nhdsWithin_le_nhds (hU₀_open.mem_nhds hx₀_U₀))
      self_mem_nhdsWithin)).mono fun x ⟨hnsub, hxUA⟩ ↦ ⟨hxUA, hnsub⟩
  have hne : NeBot (𝓝[A] x₀ ⊓ 𝓟 {x | x ∈ U₀ ∩ A ∧ ¬ S x ⊆ V}) :=
    Filter.frequently_iff_neBot.mp hfreq
  obtain ⟨𝒰, h𝒰_le⟩ := Ultrafilter.exists_le (𝓝[A] x₀ ⊓ 𝓟 {x | x ∈ U₀ ∩ A ∧ ¬ S x ⊆ V})
  have h𝒰_nhds : (𝒰 : Filter X) ≤ 𝓝 x₀ :=
    h𝒰_le.trans (inf_le_left.trans nhdsWithin_le_nhds)
  have h𝒰_mem : ∀ᶠ x in 𝒰, x ∈ U₀ ∩ A ∧ ¬ S x ⊆ V :=
    (h𝒰_le.trans inf_le_right) (mem_principal_self _)
  obtain ⟨_, hx_wit⟩ := h𝒰_mem.exists
  obtain ⟨y_wit, _, _⟩ := Set.not_subset.mp hx_wit.2
  have hy_ex : ∀ x, ∃ y, (x ∈ U₀ ∩ A ∧ ¬ S x ⊆ V) → y ∈ S x ∧ y ∉ V := fun x ↦ by
    by_cases hx : x ∈ U₀ ∩ A ∧ ¬ S x ⊆ V
    · obtain ⟨y, hyS, hyV⟩ := Set.not_subset.mp hx.2
      exact ⟨y, fun _ ↦ ⟨hyS, hyV⟩⟩
    · exact ⟨y_wit, fun h ↦ absurd h hx⟩
  choose y hy_spec using hy_ex
  have hK_le : Filter.map y 𝒰 ≤ 𝓟 K :=
    le_principal_iff.mpr <| h𝒰_mem.mono fun x hx ↦
      hK_sub (mem_imageOn_iff.mpr ⟨x, hx.1, (hy_spec x hx).1⟩)
  obtain ⟨y₀, _, hy₀_le⟩ := hK_compact.ultrafilter_le_nhds (𝒰.map y) hK_le
  have hpair_lim : Tendsto (fun x ↦ (x, y x)) 𝒰 (𝓝 (x₀, y₀)) :=
    (tendsto_id'.mpr h𝒰_nhds).prodMk_nhds hy₀_le
  have hmem_graph : (x₀, y₀) ∈ graphOn A S :=
    hG.mem_of_tendsto hpair_lim
      (h𝒰_mem.mono fun x hx ↦ mem_graphOn_iff.mpr ⟨hx.1.2, (hy_spec x hx).1⟩)
  have hy₀_not_V : y₀ ∈ Vᶜ :=
    hV.isClosed_compl.mem_of_tendsto hy₀_le (h𝒰_mem.mono fun x hx ↦ (hy_spec x hx).2)
  exact hy₀_not_V (hSV (mem_graphOn_iff.mp hmem_graph).2)

/-- Whole-domain closed-graph upper hemicontinuity at `x₀ : X` under local compact range: if
`graphOn Set.univ S` is closed in `X × Y` and `imageOn U₀ S ⊆ K` for some open neighborhood `U₀`
of `x₀` and compact set `K ⊆ Y`, then `S` is upper hemicontinuous at `x₀`. -/
theorem upperHemicontinuousAt_of_isClosed_graphOn_of_isCompact
    {S : X → Set Y} (hG : IsClosed (graphOn Set.univ S)) {x₀ : X}
    (hcomp : ∃ U₀ : Set X, ∃ K : Set Y,
      IsOpen U₀ ∧ x₀ ∈ U₀ ∧ IsCompact K ∧ imageOn U₀ S ⊆ K) :
    UpperHemicontinuousAt S x₀ := by
  rw [← upperHemicontinuousWithinAt_univ_iff]
  obtain ⟨U₀, K, hU₀_open, hx₀_U₀, hK_compact, hK_sub⟩ := hcomp
  exact upperHemicontinuousWithinAt_of_isClosed_graphOn_of_isCompact hG
    ⟨U₀, K, hU₀_open, hx₀_U₀, hK_compact, by simpa only [Set.inter_univ] using hK_sub⟩

/-- Pointwise closed-graph upper hemicontinuity under local compact range on `D ⊆ A`. -/
theorem upperHemicontinuousOn_of_isClosed_graphOn_of_isCompact
    {A D : Set X} {S : X → Set Y} (hG : IsClosed (graphOn A S)) (hDA : D ⊆ A)
    (hcomp : ∀ x ∈ D, ∃ U₀ : Set X, ∃ K : Set Y,
      IsOpen U₀ ∧ x ∈ U₀ ∧ IsCompact K ∧ imageOn (U₀ ∩ A) S ⊆ K) :
    UpperHemicontinuousOn S D :=
  fun x hx ↦
    (upperHemicontinuousWithinAt_of_isClosed_graphOn_of_isCompact hG (hcomp x hx)).mono hDA

/-- Global compact-range closed-graph upper hemicontinuity on `D ⊆ A`: if `graphOn A S` is closed
in `X × Y` and `imageOn A S` is contained in a compact set `K ⊆ Y`, then `S` is upper
hemicontinuous on `D`. -/
theorem upperHemicontinuousOn_of_isClosed_graphOn_of_subset_isCompact
    {A D : Set X} {S : X → Set Y} (hG : IsClosed (graphOn A S)) (hDA : D ⊆ A)
    {K : Set Y} (hK : IsCompact K) (himg : imageOn A S ⊆ K) :
    UpperHemicontinuousOn S D :=
  upperHemicontinuousOn_of_isClosed_graphOn_of_isCompact hG hDA fun x _ ↦
    ⟨Set.univ, K, isOpen_univ, Set.mem_univ x, hK,
      (imageOn_mono Set.inter_subset_right).trans himg⟩

/-- **Aubin–Frankowska closed-graph theorem (Proposition 1.4.8)**: if `graphOn Set.univ S` is
closed in `X × Y` and `imageOn Set.univ S` is contained in a compact set `K ⊆ Y`, then `S` is
upper hemicontinuous on all of `X`. -/
theorem upperHemicontinuous_of_isClosed_graphOn_of_subset_isCompact
    {S : X → Set Y} (hG : IsClosed (graphOn Set.univ S))
    {K : Set Y} (hK : IsCompact K) (himg : imageOn Set.univ S ⊆ K) :
    UpperHemicontinuous S :=
  upperHemicontinuousOn_univ_iff.mp
    (upperHemicontinuousOn_of_isClosed_graphOn_of_subset_isCompact hG subset_rfl hK himg)

/-- If `graphOn A S` is closed in `X × Y` and `imageOn A S` is contained in a compact set
`K ⊆ Y`, then every fiber `S x` for `x ∈ A` is compact in `Y`. -/
theorem isCompact_apply_of_isClosed_graphOn_of_subset_isCompact
    {A : Set X} {S : X → Set Y} (hG : IsClosed (graphOn A S))
    {K : Set Y} (hK : IsCompact K) (himg : imageOn A S ⊆ K) {x : X} (hx : x ∈ A) :
    IsCompact (S x) :=
  hK.of_isClosed_subset (isClosed_apply_of_isClosed_graphOn hG hx)
    (fun _ hy ↦ himg (mem_imageOn_iff.mpr ⟨x, hx, hy⟩))

/-- **Compact-image preservation under upper hemicontinuity**: if `K ⊆ X` is compact, `S` is upper
hemicontinuous on `K`, and `S x` is compact for every `x ∈ K`, then `imageOn K S` is compact in
`Y`. -/
theorem isCompact_imageOn_of_upperHemicontinuousOn
    {K : Set X} {S : X → Set Y} (hK : IsCompact K)
    (huhc : UpperHemicontinuousOn S K) (hS : ∀ x ∈ K, IsCompact (S x)) :
    IsCompact (imageOn K S) := by
  classical
  refine isCompact_iff_finite_subcover.mpr fun {ι} U hU_open hcov ↦ ?_
  have hfib : ∀ x : X, ∃ t : Finset ι, x ∈ K → S x ⊆ ⋃ i ∈ t, U i := fun x ↦ by
    by_cases hx : x ∈ K
    · have hsub : S x ⊆ ⋃ i, U i :=
        Set.Subset.trans (fun y hy ↦ mem_imageOn_iff.mpr ⟨x, hx, hy⟩) hcov
      obtain ⟨t, ht⟩ := isCompact_iff_finite_subcover.mp (hS x hx) U hU_open hsub
      exact ⟨t, fun _ ↦ ht⟩
    · exact ⟨∅, fun h ↦ absurd h hx⟩
  choose t ht_spec using hfib
  have hnhds : ∀ x : X, ∃ V : Set X,
      IsOpen V ∧ (x ∈ K → x ∈ V ∧ ∀ x' ∈ V ∩ K, S x' ⊆ ⋃ i ∈ t x, U i) := fun x ↦ by
    by_cases hx : x ∈ K
    · have hW_open : IsOpen (⋃ i ∈ t x, U i) :=
        isOpen_biUnion fun i _ ↦ hU_open i
      have hev := (upperHemicontinuousWithinAt_iff_forall_isOpen.mp (huhc x hx))
        (⋃ i ∈ t x, U i) hW_open (ht_spec x hx)
      rw [Filter.Eventually, mem_nhdsWithin] at hev
      obtain ⟨V, hV_open, hxV, hVK⟩ := hev
      exact ⟨V, hV_open, fun _ ↦ ⟨hxV, hVK⟩⟩
    · exact ⟨Set.univ, isOpen_univ, fun h ↦ absurd h hx⟩
  choose V hV_open hV_spec using hnhds
  have hK_cov : K ⊆ ⋃ x ∈ K, V x := fun x hx ↦
    Set.mem_biUnion hx (hV_spec x hx).1
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hK.elim_finite_subcover_image
    (fun x _ ↦ hV_open x) hK_cov
  refine ⟨hs_fin.toFinset.biUnion t, fun y hy ↦ ?_⟩
  obtain ⟨x', hx'K, hyS⟩ := mem_imageOn_iff.mp hy
  have hx'_mem := hs_cov hx'K
  simp only [Set.mem_iUnion, exists_prop] at hx'_mem
  obtain ⟨x, hxs, hx'V⟩ := hx'_mem
  have hyW := (hV_spec x (hs_sub hxs)).2 x' ⟨hx'V, hx'K⟩ hyS
  simp only [Set.mem_iUnion] at hyW ⊢
  obtain ⟨i, hit, hyU⟩ := hyW
  exact ⟨i, Finset.mem_biUnion.mpr ⟨x, hs_fin.mem_toFinset.mpr hxs, hit⟩, hyU⟩

end CompactRange

/-! ### Non-proper metric witnesses and sharpness of compact range -/

section Witnesses

/-- Compact-range multi-valued correspondence `x ↦ {y ∈ (0, ∞) | 1 ≤ y ≤ 1 + min 1 |x|}` into the
non-proper metric space `Set.Ioi (0 : ℝ)`. -/
def compactRangeIntervalMap (x : ℝ) : Set (Set.Ioi (0 : ℝ)) :=
  {y : Set.Ioi (0 : ℝ) | 1 ≤ (y : ℝ) ∧ (y : ℝ) ≤ 1 + min 1 |x|}

/-- Definitional equality for `PaperLib.SetValued.compactRangeIntervalMap`. -/
theorem compactRangeIntervalMap_def (x : ℝ) :
    compactRangeIntervalMap x =
      {y : Set.Ioi (0 : ℝ) | 1 ≤ (y : ℝ) ∧ (y : ℝ) ≤ 1 + min 1 |x|} := by rfl

@[simp, grind =]
theorem mem_compactRangeIntervalMap_iff {x : ℝ} {y : Set.Ioi (0 : ℝ)} :
    y ∈ compactRangeIntervalMap x ↔ 1 ≤ (y : ℝ) ∧ (y : ℝ) ≤ 1 + min 1 |x| := by rfl

/-- Globally bounded non-compact-range correspondence
`x ↦ {y ∈ (0, ∞) | y = 2 ∨ y = min 1 |x|}` into `Set.Ioi (0 : ℝ)`. -/
def boundedNonCompactMap (x : ℝ) : Set (Set.Ioi (0 : ℝ)) :=
  {y : Set.Ioi (0 : ℝ) | (y : ℝ) = 2 ∨ (y : ℝ) = min 1 |x|}

/-- Definitional equality for `PaperLib.SetValued.boundedNonCompactMap`. -/
theorem boundedNonCompactMap_def (x : ℝ) :
    boundedNonCompactMap x =
      {y : Set.Ioi (0 : ℝ) | (y : ℝ) = 2 ∨ (y : ℝ) = min 1 |x|} := by rfl

@[simp, grind =]
theorem mem_boundedNonCompactMap_iff {x : ℝ} {y : Set.Ioi (0 : ℝ)} :
    y ∈ boundedNonCompactMap x ↔ (y : ℝ) = 2 ∨ (y : ℝ) = min 1 |x| := by rfl

/-- The open half-line `Set.Ioi (0 : ℝ)` with the subspace metric is not a `ProperSpace`: the
closed metric ball of radius `1` around `1` equals `(0, 2]`, which is not compact. -/
theorem not_properSpace_Ioi : ¬ ProperSpace (Set.Ioi (0 : ℝ)) := by
  intro hprop
  let y₁ : Set.Ioi (0 : ℝ) := ⟨1, zero_lt_one⟩
  have hcomp_sub : IsCompact (Metric.closedBall y₁ 1) :=
    ProperSpace.isCompact_closedBall y₁ 1
  have hcomp_real : IsCompact (Subtype.val '' Metric.closedBall y₁ 1) :=
    hcomp_sub.image continuous_subtype_val
  have hclosed_real : IsClosed (Subtype.val '' Metric.closedBall y₁ 1) :=
    hcomp_real.isClosed
  have hseq_mem : ∀ n : ℕ, ((1 : ℝ) / ((n : ℝ) + 1)) ∈ Subtype.val '' Metric.closedBall y₁ 1 := by
    intro n
    have hpos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    have hle1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ⟨⟨(1 : ℝ) / ((n : ℝ) + 1), hpos⟩, ?_, rfl⟩
    rw [Metric.mem_closedBall, Subtype.dist_eq, Real.dist_eq, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact (div_lt_comm₀ hε hn_pos).mp (by linarith)
  have h0_mem : (0 : ℝ) ∈ Subtype.val '' Metric.closedBall y₁ 1 :=
    hclosed_real.mem_of_tendsto hlim (Filter.Eventually.of_forall hseq_mem)
  rcases h0_mem with ⟨⟨z, hz_pos⟩, _, hz_eq⟩
  linarith [Set.mem_Ioi.mp hz_pos]

/-- Positive benchmark on a non-proper codomain: `compactRangeIntervalMap` maps `ℝ` into the
non-proper metric space `Set.Ioi (0 : ℝ)` with closed graph, compact enclosing set, upper
hemicontinuity on `ℝ`, compact image over `[-1, 1]`, and genuinely multi-valued fibers away from
`0`. -/
theorem exists_nonProper_closedGraph_compactRange_upperHemicontinuous :
    ¬ ProperSpace (Set.Ioi (0 : ℝ)) ∧
    IsClosed (graphOn Set.univ compactRangeIntervalMap) ∧
    UpperHemicontinuous compactRangeIntervalMap ∧
    IsCompact (imageOn (Set.Icc (-1 : ℝ) 1) compactRangeIntervalMap) ∧
    ∃ y₁ y₂ : Set.Ioi (0 : ℝ), y₁ ≠ y₂ ∧
      y₁ ∈ compactRangeIntervalMap 1 ∧ y₂ ∈ compactRangeIntervalMap 1 := by
  let K : Set (Set.Ioi (0 : ℝ)) := {y : Set.Ioi (0 : ℝ) | 1 ≤ (y : ℝ) ∧ (y : ℝ) ≤ 2}
  have hK_eq : K = (fun t : ℝ ↦
      (⟨max 1 t, lt_of_lt_of_le zero_lt_one (le_max_left 1 t)⟩ : Set.Ioi (0 : ℝ))) ''
        Set.Icc 1 2 := by
    ext ⟨y, hy⟩
    simp only [K, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc, Subtype.ext_iff]
    refine ⟨fun h ↦ ⟨y, h, max_eq_right h.1⟩, ?_⟩
    rintro ⟨t, ht, heq⟩
    change max 1 t = y at heq
    rw [← heq, max_eq_right ht.1]
    exact ht
  have hK_comp : IsCompact K := by
    rw [hK_eq]
    exact isCompact_Icc.image ((continuous_const.max continuous_id).subtype_mk _)
  have himg_K : imageOn Set.univ compactRangeIntervalMap ⊆ K := by
    intro y hy
    obtain ⟨x, _, hyx⟩ := mem_imageOn_iff.mp hy
    exact ⟨hyx.1, by linarith [hyx.2, min_le_left (1 : ℝ) |x|]⟩
  have hclosed : IsClosed (graphOn Set.univ compactRangeIntervalMap) := by
    have heq : graphOn Set.univ compactRangeIntervalMap =
        {p : ℝ × Set.Ioi (0 : ℝ) |
          1 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 1 + min 1 |p.1|} := by
      ext ⟨x, y⟩
      simp
    rw [heq]
    exact (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)).inter
      (isClosed_le (continuous_subtype_val.comp continuous_snd)
        (continuous_const.add (continuous_const.min continuous_fst.abs)))
  have huhc : UpperHemicontinuous compactRangeIntervalMap :=
    upperHemicontinuous_of_isClosed_graphOn_of_subset_isCompact hclosed hK_comp himg_K
  refine ⟨not_properSpace_Ioi, hclosed, huhc, ?_, ?_⟩
  · exact isCompact_imageOn_of_upperHemicontinuousOn isCompact_Icc
      (huhc.upperHemicontinuousOn _) fun x _ ↦
        isCompact_apply_of_isClosed_graphOn_of_subset_isCompact hclosed hK_comp himg_K
          (Set.mem_univ x)
  · refine ⟨⟨1, zero_lt_one⟩, ⟨2, by norm_num⟩, ?_, ?_, ?_⟩
    · intro h
      have hv : (1 : ℝ) = 2 := congrArg Subtype.val h
      norm_num at hv
    · simp
    · simp only [mem_compactRangeIntervalMap_iff, abs_one, min_self]
      norm_num

/-- Sharpness witness for compact range in non-proper metric spaces: `boundedNonCompactMap` has
closed graph over `ℝ`, nonempty compact fibers everywhere, and globally bounded range in
`Set.Ioi (0 : ℝ)`, yet fails to be upper hemicontinuous at `0`. -/
theorem exists_closedGraph_bounded_not_upperHemicontinuousAt :
    IsClosed (graphOn Set.univ boundedNonCompactMap) ∧
    (∀ x : ℝ, (boundedNonCompactMap x).Nonempty ∧ IsCompact (boundedNonCompactMap x)) ∧
    Bornology.IsBounded (imageOn Set.univ boundedNonCompactMap) ∧
    ¬ UpperHemicontinuousAt boundedNonCompactMap 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have heq : graphOn Set.univ boundedNonCompactMap =
        {p : ℝ × Set.Ioi (0 : ℝ) | (p.2 : ℝ) = 2} ∪
          {p : ℝ × Set.Ioi (0 : ℝ) | (p.2 : ℝ) = min 1 |p.1|} := by
      ext ⟨x, y⟩
      simp [Set.mem_union]
    rw [heq]
    exact (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const).union
      (isClosed_eq (continuous_subtype_val.comp continuous_snd)
        (continuous_const.min continuous_fst.abs))
  · intro x
    let y₂ : Set.Ioi (0 : ℝ) := ⟨2, by norm_num⟩
    refine ⟨⟨y₂, Or.inl rfl⟩, ?_⟩
    by_cases hx : x = 0
    · subst hx
      have hfib : boundedNonCompactMap 0 = {y₂} := by
        ext ⟨y, hy⟩
        simp only [mem_boundedNonCompactMap_iff, abs_zero, min_eq_right zero_le_one,
          Set.mem_singleton_iff, Subtype.ext_iff, y₂]
        exact ⟨fun h ↦ h.resolve_right (Set.mem_Ioi.mp hy).ne', fun h ↦ Or.inl h⟩
      rw [hfib]
      exact isCompact_singleton
    · have hm_pos : 0 < min (1 : ℝ) |x| := lt_min zero_lt_one (abs_pos.mpr hx)
      let y_m : Set.Ioi (0 : ℝ) := ⟨min 1 |x|, hm_pos⟩
      have hfib : boundedNonCompactMap x = {y₂, y_m} := by
        ext ⟨y, hy⟩
        simp only [mem_boundedNonCompactMap_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          Subtype.ext_iff, y₂, y_m]
      rw [hfib]
      exact (Set.finite_singleton y_m |>.insert y₂).isCompact
  · let y₁ : Set.Ioi (0 : ℝ) := ⟨1, zero_lt_one⟩
    refine Metric.isBounded_closedBall (x := y₁) (r := 1) |>.subset fun y hy ↦ ?_
    obtain ⟨x, _, hcases⟩ := mem_imageOn_iff.mp hy
    rw [Metric.mem_closedBall, Subtype.dist_eq, Real.dist_eq, abs_le]
    have hy_pos : (0 : ℝ) < (y : ℝ) := y.2
    rcases hcases with hy2 | hymin
    · exact ⟨by linarith, by linarith⟩
    · have hle1 : (y : ℝ) ≤ 1 := hymin.trans_le (min_le_left 1 |x|)
      exact ⟨by linarith, by linarith⟩
  · intro huhc
    let V : Set (Set.Ioi (0 : ℝ)) := {y : Set.Ioi (0 : ℝ) | (3 / 2 : ℝ) < (y : ℝ)}
    have hV_open : IsOpen V :=
      isOpen_lt continuous_const continuous_subtype_val
    have hS0 : boundedNonCompactMap 0 ⊆ V := by
      intro ⟨y, hy⟩ hmem
      simp only [mem_boundedNonCompactMap_iff, abs_zero, min_eq_right zero_le_one] at hmem
      rcases hmem with rfl | rfl
      · change (3 / 2 : ℝ) < 2
        norm_num
      · exact absurd rfl (Set.mem_Ioi.mp hy).ne'
    rw [← upperHemicontinuousWithinAt_univ_iff] at huhc
    have hev := (upperHemicontinuousWithinAt_iff_forall_isOpen.mp huhc) V hV_open hS0
    rw [nhdsWithin_univ, Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hball⟩ := hev
    let t : ℝ := min (ε / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (half_pos hε) (by norm_num)
    have ht_le_half : t ≤ 1 / 2 := min_le_right _ _
    have ht_lt_ε : dist t 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    let y_t : Set.Ioi (0 : ℝ) := ⟨t, ht_pos⟩
    have hy_mem : y_t ∈ boundedNonCompactMap t := by
      right
      change t = min 1 |t|
      rw [abs_of_pos ht_pos, min_eq_right (by linarith)]
    have hy_V : y_t ∈ V := hball ht_lt_ε hy_mem
    change (3 / 2 : ℝ) < t at hy_V
    linarith

end Witnesses

end PaperLib.SetValued
