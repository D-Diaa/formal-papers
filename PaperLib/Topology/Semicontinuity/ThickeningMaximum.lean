module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Berge's Maximum Theorem (Upper Semicontinuity), Real Infima, and Metric Criteria

This module develops the upper semicontinuity half of Berge's maximum theorem
(Berge, *Topological Spaces*, Theorem 2, p. 116) directly on Mathlib's
`UpperHemicontinuousWithinAt` / `UpperHemicontinuousOn` / `UpperHemicontinuousAt` /
`UpperHemicontinuous` correspondences and `UpperSemicontinuous*` objectives, together with
infimum stability for real-valued upper semicontinuous families and the metric-thickening
characterization of upper hemicontinuity into compact metric spaces:

1. **Berge's upper semicontinuity theorem (`EReal`, complete densely ordered lattices, and `ℝ`)**:
   - `UpperHemicontinuousWithinAt.upperSemicontinuousWithinAt_iSup` and its `EReal` specialization
     `UpperHemicontinuousWithinAt.upperSemicontinuousWithinAt_iSup_ereal` (together with `On`, `At`,
     and global variants): if `Γ` is upper hemicontinuous at `x₀` within `S`, `Γ x₀` is compact
     (possibly empty), and `φ` is upper semicontinuous within `S ×ˢ Set.univ` at `(x₀, y)` for
     each `y ∈ Γ x₀`, then `x ↦ ⨆ y ∈ Γ x, φ (x, y)` is upper semicontinuous within `S` at `x₀`.
   - `UpperHemicontinuousWithinAt.eventually_bddAbove_image`,
     `UpperHemicontinuousWithinAt.upperSemicontinuousWithinAt_sSup`, and `On` / `At` / global
     `sSup` counterparts for `ℝ`-valued objectives, guarded against totalized empty/unbounded real
     suprema, plus product (`E × P`) and constant-compact-set corollaries.
2. **Infimum stability of real-valued upper semicontinuous families**:
   - `upperSemicontinuousWithinAt_iInf_real`, `upperSemicontinuousAt_iInf_real`,
     `upperSemicontinuousOn_iInf_real`, `upperSemicontinuous_iInf_real` for nonempty indexed
     families bounded below at `x₀` and locally bounded below, along with `sInf` and
     `{ε : ℝ // 0 < ε}` specializations.
3. **Metric-thickening characterization and compact interval correspondences**:
   - `IsClosed.exists_thickening_subset_open`,
     `upperHemicontinuousWithinAt_iff_forall_thickening`,
     `upperHemicontinuousAt_iff_forall_thickening`,
     `upperHemicontinuousAt_iff_seq_thickening_of_isCompact`, and
     `upperHemicontinuousAt_iff_seq_thickening` (sequential `Metric.thickening` characterization of
     upper hemicontinuity into a compact metric space under first-countability).
   - `upperHemicontinuousWithinAt_Icc`, `upperHemicontinuousAt_Icc`, `upperHemicontinuousOn_Icc`,
     `upperHemicontinuous_Icc`: moving interval correspondences `x ↦ Set.Icc (a x) (b x)` with
     lower semicontinuous left endpoint and upper semicontinuous right endpoint.
4. **Non-vacuity and hypothesis-sharpness witnesses**:
   - Moving interval `Γ(x) = [0, (1 + x) / 2]` on `[0, 1]` with both continuous and discontinuous
     upper semicontinuous objectives.
   - Sharpness witness 1: necessity of compactness of `Γ x₀` (`Γ(x) = Set.univ`,
     `φ(x, y) = -(x * y - 1)^2` in `ℝ` and `EReal`).
   - Sharpness witness 2: necessity of upper hemicontinuity of `Γ` (jumping singleton in
     `Set.Icc (0 : ℝ) 1`).
   - Sharpness witness 3: necessity of `x₀ ∈ S` or `BddAbove` at `x₀` for totalized real
     `sSup` in `UpperHemicontinuousWithinAt`.

## Main declarations

* `UpperHemicontinuousWithinAt.upperSemicontinuousWithinAt_iSup`,
  `UpperHemicontinuousOn.upperSemicontinuousOn_iSup`,
  `UpperHemicontinuousAt.upperSemicontinuousAt_iSup`,
  `UpperHemicontinuous.upperSemicontinuous_iSup`,
  `UpperHemicontinuousWithinAt.upperSemicontinuousWithinAt_iSup_ereal`,
  `UpperHemicontinuousOn.upperSemicontinuousOn_iSup_ereal`,
  `UpperHemicontinuousAt.upperSemicontinuousAt_iSup_ereal`,
  `UpperHemicontinuous.upperSemicontinuous_iSup_ereal`.
* `UpperHemicontinuousWithinAt.eventually_bddAbove_image`,
  `UpperHemicontinuousAt.eventually_bddAbove_image`,
  `UpperHemicontinuousWithinAt.upperSemicontinuousWithinAt_sSup_of_bddAbove`,
  `UpperHemicontinuousWithinAt.upperSemicontinuousWithinAt_sSup`,
  `UpperHemicontinuousWithinAt.upperSemicontinuousWithinAt_sSup_of_uscAt`,
  `UpperHemicontinuousOn.upperSemicontinuousOn_sSup`,
  `UpperHemicontinuousOn.upperSemicontinuousOn_sSup_of_uscOn`,
  `UpperHemicontinuousOn.upperSemicontinuousOn_sSup_of_continuousOn`,
  `UpperHemicontinuousAt.upperSemicontinuousAt_sSup`,
  `UpperHemicontinuous.upperSemicontinuous_sSup`,
  `UpperHemicontinuous.upperSemicontinuous_sSup_of_usc`,
  `UpperHemicontinuous.upperSemicontinuous_sSup_of_continuous`,
  `UpperHemicontinuousAt.upperSemicontinuousAt_sSup_prod_snd`,
  `UpperHemicontinuous.upperSemicontinuous_sSup_prod_snd`,
  `IsCompact.upperSemicontinuousWithinAt_sSup`,
  `IsCompact.upperSemicontinuousOn_sSup`,
  `IsCompact.upperSemicontinuousAt_sSup`,
  `IsCompact.upperSemicontinuous_sSup`,
  `IsCompact.continuous_sSup_uncurry`.
* `Semicontinuity.upperSemicontinuousWithinAt_iInf_real`,
  `Semicontinuity.upperSemicontinuousAt_iInf_real`,
  `Semicontinuity.upperSemicontinuousOn_iInf_real`,
  `Semicontinuity.upperSemicontinuous_iInf_real`,
  `Semicontinuity.upperSemicontinuousWithinAt_sInf_real`,
  `Semicontinuity.upperSemicontinuousAt_sInf_real`,
  `Semicontinuity.upperSemicontinuousOn_sInf_real`,
  `Semicontinuity.upperSemicontinuous_sInf_real`,
  `Semicontinuity.upperSemicontinuousWithinAt_iInf_pos_real`,
  `Semicontinuity.upperSemicontinuousAt_iInf_pos_real`,
  `Semicontinuity.upperSemicontinuousOn_iInf_pos_real`,
  `Semicontinuity.upperSemicontinuous_iInf_pos_real`.
* `IsClosed.exists_thickening_subset_open`,
  `Semicontinuity.upperHemicontinuousWithinAt_iff_forall_thickening`,
  `Semicontinuity.upperHemicontinuousAt_iff_forall_thickening`,
  `Semicontinuity.upperHemicontinuousAt_iff_seq_thickening_of_isCompact`,
  `Semicontinuity.upperHemicontinuousAt_iff_seq_thickening`,
  `Semicontinuity.upperHemicontinuousWithinAt_iff_seq_thickening`,
  `Semicontinuity.upperHemicontinuousWithinAt_Icc`,
  `Semicontinuity.upperHemicontinuousAt_Icc`,
  `Semicontinuity.upperHemicontinuousOn_Icc`,
  `Semicontinuity.upperHemicontinuous_Icc`.
* `Semicontinuity.movingInterval`, `Semicontinuity.upperHemicontinuous_movingInterval`,
  `Semicontinuity.upperSemicontinuous_sSup_movingInterval_step`,
  `Semicontinuity.noncompactWitnessObj`,
  `Semicontinuity.not_upperSemicontinuousAt_sSup_noncompactWitnessObj`,
  `Semicontinuity.not_upperSemicontinuousAt_iSup_ereal_noncompactWitnessObj`,
  `Semicontinuity.jumpCorrespondence`,
  `Semicontinuity.not_upperHemicontinuousAt_jumpCorrespondence_zero`,
  `Semicontinuity.not_upperSemicontinuousAt_sSup_jumpCorrespondence`,
  `Semicontinuity.not_upperSemicontinuousAt_iSup_ereal_jumpCorrespondence`,
  `Semicontinuity.unboundedBoundaryObj`,
  `Semicontinuity.not_upperSemicontinuousWithinAt_sSup_unboundedBoundaryObj`.
-/

@[expose] public section

open Filter Set Topology

section BergeLattice

variable {X Y β : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Berge's upper semicontinuity theorem** into any densely ordered complete lattice (such as
`EReal`): if `Γ` is upper hemicontinuous at `x₀` within `S`, `Γ x₀` is compact (possibly empty),
and `φ` is upper semicontinuous within `S ×ˢ Set.univ` at `(x₀, y)` for every `y ∈ Γ x₀`, then
`x ↦ ⨆ y ∈ Γ x, φ (x, y)` is upper semicontinuous within `S` at `x₀`. -/
theorem UpperHemicontinuousWithinAt.upperSemicontinuousWithinAt_iSup
    [CompleteLinearOrder β] [DenselyOrdered β]
    {S : Set X} {Γ : X → Set Y} {φ : X × Y → β} {x₀ : X}
    (hΓ : UpperHemicontinuousWithinAt Γ S x₀) (hK : IsCompact (Γ x₀))
    (hφ : ∀ y ∈ Γ x₀, UpperSemicontinuousWithinAt φ (S ×ˢ Set.univ) (x₀, y)) :
    UpperSemicontinuousWithinAt (fun x ↦ ⨆ y ∈ Γ x, φ (x, y)) S x₀ := by
  intro c hc
  obtain ⟨b, hbi, hbc⟩ := exists_between hc
  have hn : φ ⁻¹' Iio b ∈ 𝓝ˢ[S ×ˢ Set.univ] ({x₀} ×ˢ Γ x₀) := by
    rw [mem_nhdsSetWithin_iff_forall]
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hx' : x = x₀ := mem_singleton_iff.mp hx
    rw [hx']
    exact hφ y hy b ((le_iSup₂ (f := fun y _ ↦ φ (x₀, y)) y hy).trans_lt hbi)
  obtain ⟨U, hU, V, hV, hUV⟩ := generalized_tube_lemma' isCompact_singleton hK hn
  rw [nhdsSetWithin_singleton] at hU
  rw [nhdsSetWithin_univ] at hV
  filter_upwards [hU, hΓ V hV] with x hxU hxV
  refine (iSup₂_le fun y hy ↦ ?_).trans_lt hbc
  exact (hUV (mk_mem_prod hxU (subset_of_mem_nhdsSet hxV hy))).le

/-- **Berge's upper semicontinuity theorem (`On` form in densely ordered complete lattices)**:
if `Γ` is upper hemicontinuous on `S` with compact (possibly empty) values on `S`, and `φ` is
upper semicontinuous within `S ×ˢ Set.univ` at `(x, y)` for all `x ∈ S` and `y ∈ Γ x`, then
`x ↦ ⨆ y ∈ Γ x, φ (x, y)` is upper semicontinuous on `S`. -/
theorem UpperHemicontinuousOn.upperSemicontinuousOn_iSup
    [CompleteLinearOrder β] [DenselyOrdered β]
    {S : Set X} {Γ : X → Set Y} {φ : X × Y → β}
    (hΓ : UpperHemicontinuousOn Γ S) (hK : ∀ x ∈ S, IsCompact (Γ x))
    (hφ : ∀ x ∈ S, ∀ y ∈ Γ x, UpperSemicontinuousWithinAt φ (S ×ˢ Set.univ) (x, y)) :
    UpperSemicontinuousOn (fun x ↦ ⨆ y ∈ Γ x, φ (x, y)) S :=
  fun x hx ↦ UpperHemicontinuousWithinAt.upperSemicontinuousWithinAt_iSup
    (hΓ x hx) (hK x hx) (hφ x hx)

/-- **Berge's upper semicontinuity theorem (`At` form in densely ordered complete lattices)**:
if `Γ` is upper hemicontinuous at `x₀`, `Γ x₀` is compact (possibly empty), and `φ` is upper
semicontinuous at `(x₀, y)` for every `y ∈ Γ x₀`, then `x ↦ ⨆ y ∈ Γ x, φ (x, y)` is upper
semicontinuous at `x₀`. -/
theorem UpperHemicontinuousAt.upperSemicontinuousAt_iSup
    [CompleteLinearOrder β] [DenselyOrdered β]
    {Γ : X → Set Y} {φ : X × Y → β} {x₀ : X}
    (hΓ : UpperHemicontinuousAt Γ x₀) (hK : IsCompact (Γ x₀))
    (hφ : ∀ y ∈ Γ x₀, UpperSemicontinuousAt φ (x₀, y)) :
    UpperSemicontinuousAt (fun x ↦ ⨆ y ∈ Γ x, φ (x, y)) x₀ := by
  rw [← upperSemicontinuousWithinAt_univ_iff]
  refine UpperHemicontinuousWithinAt.upperSemicontinuousWithinAt_iSup
    (UpperHemicontinuousAt.upperHemicontinuousWithinAt Set.univ hΓ) hK ?_
  intro y hy
  rw [univ_prod_univ, upperSemicontinuousWithinAt_univ_iff]
  exact hφ y hy

/-- **Berge's upper semicontinuity theorem (global form in densely ordered complete lattices)**:
if `Γ` is upper hemicontinuous with compact (possibly empty) values and `φ` is upper
semicontinuous at `(x, y)` for all `x` and `y ∈ Γ x`, then `x ↦ ⨆ y ∈ Γ x, φ (x, y)` is upper
semicontinuous. -/
theorem UpperHemicontinuous.upperSemicontinuous_iSup
    [CompleteLinearOrder β] [DenselyOrdered β]
    {Γ : X → Set Y} {φ : X × Y → β}
    (hΓ : UpperHemicontinuous Γ) (hK : ∀ x, IsCompact (Γ x))
    (hφ : ∀ x, ∀ y ∈ Γ x, UpperSemicontinuousAt φ (x, y)) :
    UpperSemicontinuous (fun x ↦ ⨆ y ∈ Γ x, φ (x, y)) :=
  fun x ↦ UpperHemicontinuousAt.upperSemicontinuousAt_iSup (hΓ x) (hK x) (hφ x)

/-- **Berge's upper semicontinuity theorem (`EReal`, `WithinAt` form)**: if `Γ` is upper
hemicontinuous at `x₀` within `S`, `Γ x₀` is compact (possibly empty), and `φ : X × Y → EReal`
is upper semicontinuous within `S ×ˢ Set.univ` at `(x₀, y)` for every `y ∈ Γ x₀`, then
`x ↦ ⨆ y ∈ Γ x, φ (x, y)` is upper semicontinuous within `S` at `x₀`. -/
theorem UpperHemicontinuousWithinAt.upperSemicontinuousWithinAt_iSup_ereal
    {S : Set X} {Γ : X → Set Y} {φ : X × Y → EReal} {x₀ : X}
    (hΓ : UpperHemicontinuousWithinAt Γ S x₀) (hK : IsCompact (Γ x₀))
    (hφ : ∀ y ∈ Γ x₀, UpperSemicontinuousWithinAt φ (S ×ˢ Set.univ) (x₀, y)) :
    UpperSemicontinuousWithinAt (fun x ↦ ⨆ y ∈ Γ x, φ (x, y)) S x₀ :=
  UpperHemicontinuousWithinAt.upperSemicontinuousWithinAt_iSup hΓ hK hφ

/-- **Berge's upper semicontinuity theorem (`EReal`, `On` form)**: if `Γ` is upper hemicontinuous
on `S` with compact (possibly empty) values on `S`, and `φ : X × Y → EReal` is upper
semicontinuous within `S ×ˢ Set.univ` at `(x, y)` for all `x ∈ S` and `y ∈ Γ x`, then
`x ↦ ⨆ y ∈ Γ x, φ (x, y)` is upper semicontinuous on `S`. -/
theorem UpperHemicontinuousOn.upperSemicontinuousOn_iSup_ereal
    {S : Set X} {Γ : X → Set Y} {φ : X × Y → EReal}
    (hΓ : UpperHemicontinuousOn Γ S) (hK : ∀ x ∈ S, IsCompact (Γ x))
    (hφ : ∀ x ∈ S, ∀ y ∈ Γ x, UpperSemicontinuousWithinAt φ (S ×ˢ Set.univ) (x, y)) :
    UpperSemicontinuousOn (fun x ↦ ⨆ y ∈ Γ x, φ (x, y)) S :=
  UpperHemicontinuousOn.upperSemicontinuousOn_iSup hΓ hK hφ

/-- **Berge's upper semicontinuity theorem (`EReal`, `At` form)**: if `Γ` is upper hemicontinuous
at `x₀`, `Γ x₀` is compact (possibly empty), and `φ : X × Y → EReal` is upper semicontinuous at
`(x₀, y)` for every `y ∈ Γ x₀`, then `x ↦ ⨆ y ∈ Γ x, φ (x, y)` is upper semicontinuous at `x₀`. -/
theorem UpperHemicontinuousAt.upperSemicontinuousAt_iSup_ereal
    {Γ : X → Set Y} {φ : X × Y → EReal} {x₀ : X}
    (hΓ : UpperHemicontinuousAt Γ x₀) (hK : IsCompact (Γ x₀))
    (hφ : ∀ y ∈ Γ x₀, UpperSemicontinuousAt φ (x₀, y)) :
    UpperSemicontinuousAt (fun x ↦ ⨆ y ∈ Γ x, φ (x, y)) x₀ :=
  UpperHemicontinuousAt.upperSemicontinuousAt_iSup hΓ hK hφ

/-- **Berge's upper semicontinuity theorem (`EReal`, global form)**: if `Γ` is upper
hemicontinuous with compact (possibly empty) values and `φ : X × Y → EReal` is upper
semicontinuous at `(x, y)` for all `x` and `y ∈ Γ x`, then `x ↦ ⨆ y ∈ Γ x, φ (x, y)` is upper
semicontinuous. -/
theorem UpperHemicontinuous.upperSemicontinuous_iSup_ereal
    {Γ : X → Set Y} {φ : X × Y → EReal}
    (hΓ : UpperHemicontinuous Γ) (hK : ∀ x, IsCompact (Γ x))
    (hφ : ∀ x, ∀ y ∈ Γ x, UpperSemicontinuousAt φ (x, y)) :
    UpperSemicontinuous (fun x ↦ ⨆ y ∈ Γ x, φ (x, y)) :=
  UpperHemicontinuous.upperSemicontinuous_iSup hΓ hK hφ

end BergeLattice

section BergeReal

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private lemma exists_nhdsWithin_nhdsSet_lt_real
    {S : Set X} {K : Set Y} {φ : X × Y → ℝ} {x₀ : X}
    (hK : IsCompact K)
    (hφ : ∀ y ∈ K, UpperSemicontinuousWithinAt φ (S ×ˢ Set.univ) (x₀, y)) :
    ∃ U ∈ 𝓝[S] x₀, ∃ V ∈ 𝓝ˢ K, ∃ M : ℝ, ∀ x ∈ U, ∀ y ∈ V, φ (x, y) < M := by
  classical
  have hlocal : ∀ y : Y, ∃ (U : Set X) (V : Set Y),
      U ∈ 𝓝[S] x₀ ∧ IsOpen V ∧ (y ∈ K → y ∈ V ∧ ∀ x ∈ U, ∀ y' ∈ V, φ (x, y') < φ (x₀, y) + 1) :=
    fun y ↦ by
      by_cases hy : y ∈ K
      · have hmem : φ ⁻¹' Iio (φ (x₀, y) + 1) ∈ 𝓝[S ×ˢ Set.univ] (x₀, y) :=
          hφ y hy (φ (x₀, y) + 1) (lt_add_one _)
        rw [nhdsWithin_prod_eq, nhdsWithin_univ, Filter.mem_prod_iff] at hmem
        obtain ⟨U, hU, W, hW, hsub⟩ := hmem
        obtain ⟨V, hVW, hVopen, hyV⟩ := mem_nhds_iff.mp hW
        exact ⟨U, V, hU, hVopen, fun _ ↦ ⟨hyV, fun x hx y' hy' ↦ hsub (mk_mem_prod hx (hVW hy'))⟩⟩
      · exact ⟨Set.univ, ∅, Filter.univ_mem, isOpen_empty, fun h ↦ (hy h).elim⟩
  choose U V hU hVopen hspec using hlocal
  obtain ⟨t, ht_sub, ht_fin, ht_cover⟩ := hK.elim_finite_subcover_image
    (fun y _ ↦ hVopen y) (fun y hy ↦ mem_biUnion hy (hspec y hy).1)
  refine ⟨⋂ y ∈ t, U y, (biInter_mem ht_fin).mpr fun y _ ↦ hU y, ⋃ y ∈ t, V y,
    (isOpen_biUnion fun y _ ↦ hVopen y).mem_nhdsSet.mpr ht_cover,
    ∑ y ∈ ht_fin.toFinset, max (φ (x₀, y) + 1) 0, fun x hx y' hy' ↦ ?_⟩
  obtain ⟨y, hyt, hy'V⟩ := mem_iUnion₂.mp hy'
  have hlt := (hspec y (ht_sub hyt)).2 x (mem_iInter₂.mp hx y hyt) y' hy'V
  have hle : φ (x₀, y) + 1 ≤ ∑ z ∈ ht_fin.toFinset, max (φ (x₀, z) + 1) 0 :=
    (le_max_left _ 0).trans <| Finset.single_le_sum (fun z _ ↦ le_max_right (φ (x₀, z) + 1) 0)
      (ht_fin.mem_toFinset.mpr hyt)
  exact hlt.trans_le hle

/-- If `Γ` is upper hemicontinuous at `x₀` within `S`, `Γ x₀` is compact, and `φ : X × Y → ℝ`
is upper semicontinuous within `S ×ˢ Set.univ` at `(x₀, y)` for every `y ∈ Γ x₀`, then
`y ↦ φ (x, y)` is eventually bounded above on `Γ x` as `x → x₀` within `S`. -/
theorem UpperHemicontinuousWithinAt.eventually_bddAbove_image
    {S : Set X} {Γ : X → Set Y} {φ : X × Y → ℝ} {x₀ : X}
    (hΓ : UpperHemicontinuousWithinAt Γ S x₀) (hK : IsCompact (Γ x₀))
    (hφ : ∀ y ∈ Γ x₀, UpperSemicontinuousWithinAt φ (S ×ˢ Set.univ) (x₀, y)) :
    ∀ᶠ x in 𝓝[S] x₀, BddAbove ((fun y ↦ φ (x, y)) '' Γ x) := by
  obtain ⟨U, hU, V, hV, M, hM⟩ := exists_nhdsWithin_nhdsSet_lt_real hK hφ
  filter_upwards [hU, hΓ V hV] with x hxU hxV
  refine ⟨M, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (hM x hxU y (subset_of_mem_nhdsSet hxV hy)).le

/-- If `Γ` is upper hemicontinuous at `x₀`, `Γ x₀` is compact, and `φ : X × Y → ℝ` is upper
semicontinuous at `(x₀, y)` for every `y ∈ Γ x₀`, then `y ↦ φ (x, y)` is eventually bounded
above on `Γ x` as `x → x₀`. -/
theorem UpperHemicontinuousAt.eventually_bddAbove_image
    {Γ : X → Set Y} {φ : X × Y → ℝ} {x₀ : X}
    (hΓ : UpperHemicontinuousAt Γ x₀) (hK : IsCompact (Γ x₀))
    (hφ : ∀ y ∈ Γ x₀, UpperSemicontinuousAt φ (x₀, y)) :
    ∀ᶠ x in 𝓝 x₀, BddAbove ((fun y ↦ φ (x, y)) '' Γ x) := by
  rw [← nhdsWithin_univ]
  refine UpperHemicontinuousWithinAt.eventually_bddAbove_image
    (UpperHemicontinuousAt.upperHemicontinuousWithinAt Set.univ hΓ) hK ?_
  intro y hy
  rw [univ_prod_univ, upperSemicontinuousWithinAt_univ_iff]
  exact hφ y hy

private lemma bddAbove_image_of_mem_of_isCompact
    {S : Set X} {K : Set Y} {φ : X × Y → ℝ} {x₀ : X}
    (hx₀ : x₀ ∈ S) (hK : IsCompact K)
    (hφ : ∀ y ∈ K, UpperSemicontinuousWithinAt φ (S ×ˢ Set.univ) (x₀, y)) :
    BddAbove ((fun y ↦ φ (x₀, y)) '' K) := by
  obtain ⟨U, hU, V, hV, M, hM⟩ := exists_nhdsWithin_nhdsSet_lt_real hK hφ
  refine ⟨M, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (hM x₀ (mem_of_mem_nhdsWithin hx₀ hU) y (subset_of_mem_nhdsSet hV hy)).le

/-- **Berge's upper semicontinuity theorem (`ℝ` `sSup`, `WithinAt` form with explicit upper bound
at `x₀`)**: if `Γ` is upper hemicontinuous at `x₀` within `S`, `Γ x₀` is compact, `y ↦ φ (x₀, y)`
is bounded above on `Γ x₀`, `Γ x` is eventually nonempty in `𝓝[S] x₀`, and `φ` is upper
semicontinuous within `S ×ˢ Set.univ` at `(x₀, y)` for every `y ∈ Γ x₀`, then
`x ↦ sSup ((fun y ↦ φ (x, y)) '' Γ x)` is upper semicontinuous within `S` at `x₀`. -/
theorem UpperHemicontinuousWithinAt.upperSemicontinuousWithinAt_sSup_of_bddAbove
    {S : Set X} {Γ : X → Set Y} {φ : X × Y → ℝ} {x₀ : X}
    (hΓ : UpperHemicontinuousWithinAt Γ S x₀) (hK : IsCompact (Γ x₀))
    (hbdd₀ : BddAbove ((fun y ↦ φ (x₀, y)) '' Γ x₀))
    (hne : ∀ᶠ x in 𝓝[S] x₀, (Γ x).Nonempty)
    (hφ : ∀ y ∈ Γ x₀, UpperSemicontinuousWithinAt φ (S ×ˢ Set.univ) (x₀, y)) :
    UpperSemicontinuousWithinAt (fun x ↦ sSup ((fun y ↦ φ (x, y)) '' Γ x)) S x₀ := by
  intro c hc
  obtain ⟨b, hbi, hbc⟩ := exists_between hc
  have hn : φ ⁻¹' Iio b ∈ 𝓝ˢ[S ×ˢ Set.univ] ({x₀} ×ˢ Γ x₀) := by
    rw [mem_nhdsSetWithin_iff_forall]
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rcases mem_singleton_iff.mp hx with rfl
    exact hφ y hy b ((le_csSup hbdd₀ ⟨y, hy, rfl⟩).trans_lt hbi)
  obtain ⟨U, hU, V, hV, hUV⟩ := generalized_tube_lemma' isCompact_singleton hK hn
  rw [nhdsSetWithin_singleton] at hU
  rw [nhdsSetWithin_univ] at hV
  filter_upwards [hU, hΓ V hV, hne] with x hxU hxV hxne
  refine (csSup_le (hxne.image _) ?_).trans_lt hbc
  rintro _ ⟨y, hy, rfl⟩
  exact (hUV (mk_mem_prod hxU (subset_of_mem_nhdsSet hxV hy))).le

/-- **Berge's upper semicontinuity theorem (`ℝ` `sSup`, `WithinAt` form at `x₀ ∈ S`)**: if `Γ` is
upper hemicontinuous at `x₀ ∈ S` within `S`, `Γ x₀` is compact, `Γ x` is eventually nonempty in
`𝓝[S] x₀`, and `φ` is upper semicontinuous within `S ×ˢ Set.univ` at `(x₀, y)` for every
`y ∈ Γ x₀`, then `x ↦ sSup ((fun y ↦ φ (x, y)) '' Γ x)` is upper semicontinuous within `S` at
`x₀`. The hypothesis `x₀ ∈ S` ensures boundedness above on `Γ x₀` against totalized real
suprema. -/
theorem UpperHemicontinuousWithinAt.upperSemicontinuousWithinAt_sSup
    {S : Set X} {Γ : X → Set Y} {φ : X × Y → ℝ} {x₀ : X}
    (hΓ : UpperHemicontinuousWithinAt Γ S x₀) (hx₀ : x₀ ∈ S) (hK : IsCompact (Γ x₀))
    (hne : ∀ᶠ x in 𝓝[S] x₀, (Γ x).Nonempty)
    (hφ : ∀ y ∈ Γ x₀, UpperSemicontinuousWithinAt φ (S ×ˢ Set.univ) (x₀, y)) :
    UpperSemicontinuousWithinAt (fun x ↦ sSup ((fun y ↦ φ (x, y)) '' Γ x)) S x₀ :=
  hΓ.upperSemicontinuousWithinAt_sSup_of_bddAbove hK
    (bddAbove_image_of_mem_of_isCompact hx₀ hK hφ) hne hφ

/-- **Berge's upper semicontinuity theorem (`ℝ` `sSup`, `WithinAt` form with ambient `At`
regularity of `φ`)**: when `φ` is upper semicontinuous at `(x₀, y)` in the ambient product space
for each `y ∈ Γ x₀`, `x₀ ∈ S` is not needed. -/
theorem UpperHemicontinuousWithinAt.upperSemicontinuousWithinAt_sSup_of_uscAt
    {S : Set X} {Γ : X → Set Y} {φ : X × Y → ℝ} {x₀ : X}
    (hΓ : UpperHemicontinuousWithinAt Γ S x₀) (hK : IsCompact (Γ x₀))
    (hne : ∀ᶠ x in 𝓝[S] x₀, (Γ x).Nonempty)
    (hφ : ∀ y ∈ Γ x₀, UpperSemicontinuousAt φ (x₀, y)) :
    UpperSemicontinuousWithinAt (fun x ↦ sSup ((fun y ↦ φ (x, y)) '' Γ x)) S x₀ := by
  have hφ' : ∀ y ∈ Γ x₀, UpperSemicontinuousWithinAt φ (Set.univ ×ˢ Set.univ) (x₀, y) := by
    intro y hy
    rw [univ_prod_univ, upperSemicontinuousWithinAt_univ_iff]
    exact hφ y hy
  exact hΓ.upperSemicontinuousWithinAt_sSup_of_bddAbove hK
    (bddAbove_image_of_mem_of_isCompact (mem_univ x₀) hK hφ') hne
    fun y hy ↦ (hφ y hy).upperSemicontinuousWithinAt (S ×ˢ Set.univ)

/-- **Berge's upper semicontinuity theorem (`ℝ` `sSup`, `On` form)**: if `Γ` is upper
hemicontinuous on `S` with nonempty compact values on `S`, and `φ : X × Y → ℝ` is upper
semicontinuous within `S ×ˢ Set.univ` at `(x, y)` for all `x ∈ S` and `y ∈ Γ x`, then
`x ↦ sSup ((fun y ↦ φ (x, y)) '' Γ x)` is upper semicontinuous on `S`. -/
theorem UpperHemicontinuousOn.upperSemicontinuousOn_sSup
    {S : Set X} {Γ : X → Set Y} {φ : X × Y → ℝ}
    (hΓ : UpperHemicontinuousOn Γ S) (hK : ∀ x ∈ S, IsCompact (Γ x))
    (hne : ∀ x ∈ S, (Γ x).Nonempty)
    (hφ : ∀ x ∈ S, ∀ y ∈ Γ x, UpperSemicontinuousWithinAt φ (S ×ˢ Set.univ) (x, y)) :
    UpperSemicontinuousOn (fun x ↦ sSup ((fun y ↦ φ (x, y)) '' Γ x)) S :=
  fun x hx ↦ UpperHemicontinuousWithinAt.upperSemicontinuousWithinAt_sSup
    (hΓ x hx) hx (hK x hx) (eventually_nhdsWithin_of_forall hne) (hφ x hx)

/-- **Berge's upper semicontinuity theorem (`ℝ` `sSup`, `On` form for `UpperSemicontinuousOn`)**:
if `Γ` is upper hemicontinuous on `S` with nonempty compact values on `S`, and `φ : X × Y → ℝ` is
upper semicontinuous on `S ×ˢ Set.univ`, then `x ↦ sSup ((fun y ↦ φ (x, y)) '' Γ x)` is upper
semicontinuous on `S`. -/
theorem UpperHemicontinuousOn.upperSemicontinuousOn_sSup_of_uscOn
    {S : Set X} {Γ : X → Set Y} {φ : X × Y → ℝ}
    (hΓ : UpperHemicontinuousOn Γ S) (hK : ∀ x ∈ S, IsCompact (Γ x))
    (hne : ∀ x ∈ S, (Γ x).Nonempty)
    (hφ : UpperSemicontinuousOn φ (S ×ˢ Set.univ)) :
    UpperSemicontinuousOn (fun x ↦ sSup ((fun y ↦ φ (x, y)) '' Γ x)) S :=
  UpperHemicontinuousOn.upperSemicontinuousOn_sSup hΓ hK hne fun x hx y _ ↦ hφ (x, y) ⟨hx, trivial⟩

/-- **Berge's upper semicontinuity theorem (`ℝ` `sSup`, `On` form for `ContinuousOn`)**: if `Γ`
is upper hemicontinuous on `S` with nonempty compact values on `S`, and `φ : X × Y → ℝ` is
continuous on `S ×ˢ Set.univ`, then `x ↦ sSup ((fun y ↦ φ (x, y)) '' Γ x)` is upper
semicontinuous on `S`. -/
theorem UpperHemicontinuousOn.upperSemicontinuousOn_sSup_of_continuousOn
    {S : Set X} {Γ : X → Set Y} {φ : X × Y → ℝ}
    (hΓ : UpperHemicontinuousOn Γ S) (hK : ∀ x ∈ S, IsCompact (Γ x))
    (hne : ∀ x ∈ S, (Γ x).Nonempty)
    (hφ : ContinuousOn φ (S ×ˢ Set.univ)) :
    UpperSemicontinuousOn (fun x ↦ sSup ((fun y ↦ φ (x, y)) '' Γ x)) S :=
  UpperHemicontinuousOn.upperSemicontinuousOn_sSup_of_uscOn hΓ hK hne hφ.upperSemicontinuousOn

/-- **Berge's upper semicontinuity theorem (`ℝ` `sSup`, `At` form)**: if `Γ` is upper
hemicontinuous at `x₀`, `Γ x₀` is compact, `Γ x` is eventually nonempty near `x₀`, and
`φ : X × Y → ℝ` is upper semicontinuous at `(x₀, y)` for every `y ∈ Γ x₀`, then
`x ↦ sSup ((fun y ↦ φ (x, y)) '' Γ x)` is upper semicontinuous at `x₀`. -/
theorem UpperHemicontinuousAt.upperSemicontinuousAt_sSup
    {Γ : X → Set Y} {φ : X × Y → ℝ} {x₀ : X}
    (hΓ : UpperHemicontinuousAt Γ x₀) (hK : IsCompact (Γ x₀))
    (hne : ∀ᶠ x in 𝓝 x₀, (Γ x).Nonempty)
    (hφ : ∀ y ∈ Γ x₀, UpperSemicontinuousAt φ (x₀, y)) :
    UpperSemicontinuousAt (fun x ↦ sSup ((fun y ↦ φ (x, y)) '' Γ x)) x₀ := by
  rw [← upperSemicontinuousWithinAt_univ_iff]
  rw [← nhdsWithin_univ] at hne
  exact UpperHemicontinuousWithinAt.upperSemicontinuousWithinAt_sSup_of_uscAt
    (UpperHemicontinuousAt.upperHemicontinuousWithinAt Set.univ hΓ) hK hne hφ

/-- **Berge's upper semicontinuity theorem (`ℝ` `sSup`, global form)**: if `Γ` is upper
hemicontinuous with nonempty compact values and `φ : X × Y → ℝ` is upper semicontinuous at
`(x, y)` for all `x` and `y ∈ Γ x`, then `x ↦ sSup ((fun y ↦ φ (x, y)) '' Γ x)` is upper
semicontinuous. -/
theorem UpperHemicontinuous.upperSemicontinuous_sSup
    {Γ : X → Set Y} {φ : X × Y → ℝ}
    (hΓ : UpperHemicontinuous Γ) (hK : ∀ x, IsCompact (Γ x))
    (hne : ∀ x, (Γ x).Nonempty)
    (hφ : ∀ x, ∀ y ∈ Γ x, UpperSemicontinuousAt φ (x, y)) :
    UpperSemicontinuous (fun x ↦ sSup ((fun y ↦ φ (x, y)) '' Γ x)) :=
  fun x ↦ UpperHemicontinuousAt.upperSemicontinuousAt_sSup (hΓ x) (hK x) (.of_forall hne) (hφ x)

/-- Global `UpperSemicontinuous` specialization of `UpperHemicontinuous.upperSemicontinuous_sSup`.
-/
theorem UpperHemicontinuous.upperSemicontinuous_sSup_of_usc
    {Γ : X → Set Y} {φ : X × Y → ℝ}
    (hΓ : UpperHemicontinuous Γ) (hK : ∀ x, IsCompact (Γ x))
    (hne : ∀ x, (Γ x).Nonempty) (hφ : UpperSemicontinuous φ) :
    UpperSemicontinuous (fun x ↦ sSup ((fun y ↦ φ (x, y)) '' Γ x)) :=
  UpperHemicontinuous.upperSemicontinuous_sSup hΓ hK hne fun x y _ ↦
    hφ.upperSemicontinuousAt (x, y)

/-- Global `Continuous` objective specialization of
`UpperHemicontinuous.upperSemicontinuous_sSup`. -/
theorem UpperHemicontinuous.upperSemicontinuous_sSup_of_continuous
    {Γ : X → Set Y} {φ : X × Y → ℝ}
    (hΓ : UpperHemicontinuous Γ) (hK : ∀ x, IsCompact (Γ x))
    (hne : ∀ x, (Γ x).Nonempty) (hφ : Continuous φ) :
    UpperSemicontinuous (fun x ↦ sSup ((fun y ↦ φ (x, y)) '' Γ x)) :=
  UpperHemicontinuous.upperSemicontinuous_sSup_of_usc hΓ hK hne hφ.upperSemicontinuous

section ProductAndConstantCorollaries

/-- Parametric supremum along a correspondence `K : P → Set Y` depending only on the second factor
of a product `E × P` is upper semicontinuous at `(e₀, p₀)`. -/
theorem UpperHemicontinuousAt.upperSemicontinuousAt_sSup_prod_snd
    {E P : Type*} [TopologicalSpace E] [TopologicalSpace P]
    {K : P → Set Y} {φ : (E × P) × Y → ℝ} {e₀ : E} {p₀ : P}
    (hK_uhc : UpperHemicontinuousAt K p₀) (hK_comp : IsCompact (K p₀))
    (hne : ∀ᶠ p in 𝓝 p₀, (K p).Nonempty)
    (hφ : ∀ y ∈ K p₀, UpperSemicontinuousAt φ ((e₀, p₀), y)) :
    UpperSemicontinuousAt (fun ep : E × P ↦ sSup ((fun y ↦ φ (ep, y)) '' K ep.2)) (e₀, p₀) := by
  have hΓ : UpperHemicontinuousAt (fun ep : E × P ↦ K ep.2) (e₀, p₀) :=
    UpperHemicontinuousAt.comp hK_uhc continuous_snd.continuousAt
  have hne' : ∀ᶠ ep : E × P in 𝓝 (e₀, p₀), (K ep.2).Nonempty :=
    (continuous_snd.tendsto (e₀, p₀)).eventually hne
  exact UpperHemicontinuousAt.upperSemicontinuousAt_sSup hΓ hK_comp hne' hφ

/-- Parametric supremum along a correspondence `K : P → Set Y` depending only on the second factor
of a product `E × P` is globally upper semicontinuous. -/
theorem UpperHemicontinuous.upperSemicontinuous_sSup_prod_snd
    {E P : Type*} [TopologicalSpace E] [TopologicalSpace P]
    {K : P → Set Y} {φ : (E × P) × Y → ℝ}
    (hK_uhc : UpperHemicontinuous K) (hK_comp : ∀ p, IsCompact (K p))
    (hne : ∀ p, (K p).Nonempty) (hφ : UpperSemicontinuous φ) :
    UpperSemicontinuous (fun ep : E × P ↦ sSup ((fun y ↦ φ (ep, y)) '' K ep.2)) :=
  (hK_uhc.comp continuous_snd).upperSemicontinuous_sSup_of_usc (fun ep ↦ hK_comp ep.2)
    (fun ep ↦ hne ep.2) hφ

/-- Parametric supremum `x ↦ sSup ((fun t ↦ ψ (t, x)) '' K)` over a fixed nonempty compact set
`K : Set T` is upper semicontinuous within `S` at `x₀ ∈ S`. -/
theorem IsCompact.upperSemicontinuousWithinAt_sSup
    {T : Type*} [TopologicalSpace T] {K : Set T} {S : Set X} {ψ : T × X → ℝ} {x₀ : X}
    (hK : IsCompact K) (hne : K.Nonempty) (hx₀ : x₀ ∈ S)
    (hψ : ∀ t ∈ K, UpperSemicontinuousWithinAt ψ (Set.univ ×ˢ S) (t, x₀)) :
    UpperSemicontinuousWithinAt (fun x ↦ sSup ((fun t ↦ ψ (t, x)) '' K)) S x₀ := by
  refine UpperHemicontinuousWithinAt.const.upperSemicontinuousWithinAt_sSup
    (φ := fun p : X × T ↦ ψ (p.2, p.1)) hx₀ hK (.of_forall fun _ ↦ hne) fun t ht ↦ ?_
  exact (hψ t ht).comp (g := Prod.swap) (c := (x₀, t))
    continuous_swap.continuousWithinAt fun p hp ↦ ⟨trivial, hp.1⟩

/-- Parametric supremum `x ↦ sSup ((fun t ↦ ψ (t, x)) '' K)` over a fixed nonempty compact set
`K : Set T` is upper semicontinuous on `S`. -/
theorem IsCompact.upperSemicontinuousOn_sSup
    {T : Type*} [TopologicalSpace T] {K : Set T} {S : Set X} {ψ : T × X → ℝ}
    (hK : IsCompact K) (hne : K.Nonempty)
    (hψ : ∀ x ∈ S, ∀ t ∈ K, UpperSemicontinuousWithinAt ψ (Set.univ ×ˢ S) (t, x)) :
    UpperSemicontinuousOn (fun x ↦ sSup ((fun t ↦ ψ (t, x)) '' K)) S :=
  fun x hx ↦ hK.upperSemicontinuousWithinAt_sSup hne hx (hψ x hx)

/-- Parametric supremum `x ↦ sSup ((fun t ↦ ψ (t, x)) '' K)` over a fixed nonempty compact set
`K : Set T` is upper semicontinuous at `x₀`. -/
theorem IsCompact.upperSemicontinuousAt_sSup
    {T : Type*} [TopologicalSpace T] {K : Set T} {ψ : T × X → ℝ} {x₀ : X}
    (hK : IsCompact K) (hne : K.Nonempty)
    (hψ : ∀ t ∈ K, UpperSemicontinuousAt ψ (t, x₀)) :
    UpperSemicontinuousAt (fun x ↦ sSup ((fun t ↦ ψ (t, x)) '' K)) x₀ := by
  refine UpperHemicontinuousAt.const.upperSemicontinuousAt_sSup
    (φ := fun p : X × T ↦ ψ (p.2, p.1)) hK (.of_forall fun _ ↦ hne) fun t ht ↦ ?_
  exact (hψ t ht).comp (g := Prod.swap) (c := (x₀, t)) continuous_swap.continuousAt

/-- Parametric supremum `x ↦ sSup ((fun t ↦ ψ (t, x)) '' K)` over a fixed nonempty compact set
`K : Set T` is globally upper semicontinuous whenever `ψ : T × X → ℝ` is jointly upper
semicontinuous. -/
theorem IsCompact.upperSemicontinuous_sSup
    {T : Type*} [TopologicalSpace T] {K : Set T} {ψ : T × X → ℝ}
    (hK : IsCompact K) (hne : K.Nonempty) (hψ : UpperSemicontinuous ψ) :
    UpperSemicontinuous (fun x ↦ sSup ((fun t ↦ ψ (t, x)) '' K)) :=
  fun x ↦ hK.upperSemicontinuousAt_sSup hne fun t _ ↦ hψ.upperSemicontinuousAt (t, x)

/-- Parametric supremum `x ↦ sSup ((fun t ↦ ψ (t, x)) '' K)` over a fixed compact set `K : Set T`
is continuous whenever `ψ : T × X → ℝ` is jointly continuous. -/
theorem IsCompact.continuous_sSup_uncurry
    {T : Type*} [TopologicalSpace T] {K : Set T} {ψ : T × X → ℝ}
    (hK : IsCompact K) (hψ : Continuous ψ) :
    Continuous (fun x ↦ sSup ((fun t ↦ ψ (t, x)) '' K)) :=
  IsCompact.continuous_sSup (f := fun x t ↦ ψ (t, x)) hK (hψ.comp continuous_swap)

end ProductAndConstantCorollaries

end BergeReal

namespace Semicontinuity

section RealInfimum

variable {ι X : Type*} [TopologicalSpace X]

/-- **Infimum stability of real upper semicontinuous functions (`WithinAt` form)**: for a nonempty
indexed family `f : ι → X → ℝ`, if each `f i` is upper semicontinuous within `S` at `x₀`,
`{f i x₀}` is bounded below, and `{f i x}` is bounded below eventually in `𝓝[S] x₀`, then
`x ↦ ⨅ i, f i x` is upper semicontinuous within `S` at `x₀`. -/
theorem upperSemicontinuousWithinAt_iInf_real [Nonempty ι] {f : ι → X → ℝ}
    {S : Set X} {x₀ : X}
    (hf : ∀ i, UpperSemicontinuousWithinAt (f i) S x₀)
    (hbdd₀ : BddBelow (Set.range fun i ↦ f i x₀))
    (hbdd : ∀ᶠ x in 𝓝[S] x₀, BddBelow (Set.range fun i ↦ f i x)) :
    UpperSemicontinuousWithinAt (fun x ↦ ⨅ i, f i x) S x₀ := by
  intro c hc
  obtain ⟨i₀, hi₀⟩ := (ciInf_lt_iff hbdd₀).mp hc
  let c' : ℝ := (f i₀ x₀ + c) / 2
  have hfc' : f i₀ x₀ < c' := by dsimp [c']; linarith
  have hc'c : c' < c := by dsimp [c']; linarith
  filter_upwards [hf i₀ c' hfc', hbdd] with x hx hbx
  exact ((ciInf_le hbx i₀).trans_lt hx).trans hc'c

/-- **Infimum stability of real upper semicontinuous functions (`At` form)**: for a nonempty
indexed family `f : ι → X → ℝ`, if each `f i` is upper semicontinuous at `x₀`, `{f i x₀}` is
bounded below, and `{f i x}` is eventually bounded below near `x₀`, then `x ↦ ⨅ i, f i x` is
upper semicontinuous at `x₀`. -/
theorem upperSemicontinuousAt_iInf_real [Nonempty ι] {f : ι → X → ℝ} {x₀ : X}
    (hf : ∀ i, UpperSemicontinuousAt (f i) x₀)
    (hbdd₀ : BddBelow (Set.range fun i ↦ f i x₀))
    (hbdd : ∀ᶠ x in 𝓝 x₀, BddBelow (Set.range fun i ↦ f i x)) :
    UpperSemicontinuousAt (fun x ↦ ⨅ i, f i x) x₀ := by
  rw [← upperSemicontinuousWithinAt_univ_iff]
  rw [← nhdsWithin_univ] at hbdd
  exact upperSemicontinuousWithinAt_iInf_real
    (fun i ↦ (hf i).upperSemicontinuousWithinAt Set.univ) hbdd₀ hbdd

/-- **Infimum stability of real upper semicontinuous functions (`On` form)**: if each `f i` is
upper semicontinuous on `S` and `{f i x}` is bounded below at every `x ∈ S`, then
`x ↦ ⨅ i, f i x` is upper semicontinuous on `S`. -/
theorem upperSemicontinuousOn_iInf_real [Nonempty ι] {f : ι → X → ℝ} {S : Set X}
    (hf : ∀ i, UpperSemicontinuousOn (f i) S)
    (hbdd : ∀ x ∈ S, BddBelow (Set.range fun i ↦ f i x)) :
    UpperSemicontinuousOn (fun x ↦ ⨅ i, f i x) S :=
  fun x hx ↦ upperSemicontinuousWithinAt_iInf_real (fun i ↦ hf i x hx) (hbdd x hx)
    (eventually_nhdsWithin_of_forall hbdd)

/-- **Infimum stability of real upper semicontinuous functions (global form)**: if each `f i` is
upper semicontinuous and `{f i x}` is pointwise bounded below everywhere, then `x ↦ ⨅ i, f i x`
is upper semicontinuous. -/
theorem upperSemicontinuous_iInf_real [Nonempty ι] {f : ι → X → ℝ}
    (hf : ∀ i, UpperSemicontinuous (f i))
    (hbdd : ∀ x, BddBelow (Set.range fun i ↦ f i x)) :
    UpperSemicontinuous (fun x ↦ ⨅ i, f i x) :=
  fun x ↦ upperSemicontinuousAt_iInf_real (fun i ↦ hf i x) (hbdd x) (.of_forall hbdd)

/-- `sInf` specialization of `upperSemicontinuousWithinAt_iInf_real` for a nonempty set `ℱ` of
real-valued functions. -/
theorem upperSemicontinuousWithinAt_sInf_real {ℱ : Set (X → ℝ)} (hℱ : ℱ.Nonempty)
    {S : Set X} {x₀ : X}
    (hf : ∀ g ∈ ℱ, UpperSemicontinuousWithinAt g S x₀)
    (hbdd₀ : BddBelow ((fun g ↦ g x₀) '' ℱ))
    (hbdd : ∀ᶠ x in 𝓝[S] x₀, BddBelow ((fun g ↦ g x) '' ℱ)) :
    UpperSemicontinuousWithinAt (fun x ↦ sInf ((fun g ↦ g x) '' ℱ)) S x₀ := by
  have : Nonempty ℱ := hℱ.to_subtype
  simp only [image_eq_range] at hbdd₀ hbdd ⊢
  simp only [sInf_range]
  exact upperSemicontinuousWithinAt_iInf_real (fun g : ℱ ↦ hf g.1 g.2) hbdd₀ hbdd

/-- `sInf` specialization of `upperSemicontinuousAt_iInf_real` for a nonempty set `ℱ` of
real-valued functions. -/
theorem upperSemicontinuousAt_sInf_real {ℱ : Set (X → ℝ)} (hℱ : ℱ.Nonempty) {x₀ : X}
    (hf : ∀ g ∈ ℱ, UpperSemicontinuousAt g x₀)
    (hbdd₀ : BddBelow ((fun g ↦ g x₀) '' ℱ))
    (hbdd : ∀ᶠ x in 𝓝 x₀, BddBelow ((fun g ↦ g x) '' ℱ)) :
    UpperSemicontinuousAt (fun x ↦ sInf ((fun g ↦ g x) '' ℱ)) x₀ := by
  rw [← upperSemicontinuousWithinAt_univ_iff]
  rw [← nhdsWithin_univ] at hbdd
  exact upperSemicontinuousWithinAt_sInf_real hℱ
    (fun g hg ↦ (hf g hg).upperSemicontinuousWithinAt Set.univ) hbdd₀ hbdd

/-- `sInf` specialization of `upperSemicontinuousOn_iInf_real` for a nonempty set `ℱ` of
real-valued functions. -/
theorem upperSemicontinuousOn_sInf_real {ℱ : Set (X → ℝ)} (hℱ : ℱ.Nonempty) {S : Set X}
    (hf : ∀ g ∈ ℱ, UpperSemicontinuousOn g S)
    (hbdd : ∀ x ∈ S, BddBelow ((fun g ↦ g x) '' ℱ)) :
    UpperSemicontinuousOn (fun x ↦ sInf ((fun g ↦ g x) '' ℱ)) S :=
  fun x hx ↦ upperSemicontinuousWithinAt_sInf_real hℱ (fun g hg ↦ hf g hg x hx) (hbdd x hx)
    (eventually_nhdsWithin_of_forall hbdd)

/-- `sInf` specialization of `upperSemicontinuous_iInf_real` for a nonempty set `ℱ` of
real-valued functions. -/
theorem upperSemicontinuous_sInf_real {ℱ : Set (X → ℝ)} (hℱ : ℱ.Nonempty)
    (hf : ∀ g ∈ ℱ, UpperSemicontinuous g)
    (hbdd : ∀ x, BddBelow ((fun g ↦ g x) '' ℱ)) :
    UpperSemicontinuous (fun x ↦ sInf ((fun g ↦ g x) '' ℱ)) :=
  fun x ↦ upperSemicontinuousAt_sInf_real hℱ (fun g hg ↦ hf g hg x) (hbdd x) (.of_forall hbdd)

/-- Positive-parameter infimum `⨅ ε : {ε : ℝ // 0 < ε}, f ε.1 x` preserves upper
semicontinuity within `S` at `x₀`. -/
theorem upperSemicontinuousWithinAt_iInf_pos_real {f : ℝ → X → ℝ} {S : Set X} {x₀ : X}
    (hf : ∀ ε > 0, UpperSemicontinuousWithinAt (f ε) S x₀)
    (hbdd₀ : BddBelow (Set.range fun ε : {ε : ℝ // 0 < ε} ↦ f ε.1 x₀))
    (hbdd : ∀ᶠ x in 𝓝[S] x₀, BddBelow (Set.range fun ε : {ε : ℝ // 0 < ε} ↦ f ε.1 x)) :
    UpperSemicontinuousWithinAt (fun x ↦ ⨅ ε : {ε : ℝ // 0 < ε}, f ε.1 x) S x₀ := by
  have : Nonempty {ε : ℝ // 0 < ε} := ⟨⟨1, zero_lt_one⟩⟩
  exact upperSemicontinuousWithinAt_iInf_real (fun ε ↦ hf ε.1 ε.2) hbdd₀ hbdd

/-- Positive-parameter infimum `⨅ ε : {ε : ℝ // 0 < ε}, f ε.1 x` preserves upper
semicontinuity at `x₀`. -/
theorem upperSemicontinuousAt_iInf_pos_real {f : ℝ → X → ℝ} {x₀ : X}
    (hf : ∀ ε > 0, UpperSemicontinuousAt (f ε) x₀)
    (hbdd₀ : BddBelow (Set.range fun ε : {ε : ℝ // 0 < ε} ↦ f ε.1 x₀))
    (hbdd : ∀ᶠ x in 𝓝 x₀, BddBelow (Set.range fun ε : {ε : ℝ // 0 < ε} ↦ f ε.1 x)) :
    UpperSemicontinuousAt (fun x ↦ ⨅ ε : {ε : ℝ // 0 < ε}, f ε.1 x) x₀ := by
  have : Nonempty {ε : ℝ // 0 < ε} := ⟨⟨1, zero_lt_one⟩⟩
  exact upperSemicontinuousAt_iInf_real (fun ε ↦ hf ε.1 ε.2) hbdd₀ hbdd

/-- Positive-parameter infimum `⨅ ε : {ε : ℝ // 0 < ε}, f ε.1 x` preserves upper
semicontinuity on `S`. -/
theorem upperSemicontinuousOn_iInf_pos_real {f : ℝ → X → ℝ} {S : Set X}
    (hf : ∀ ε > 0, UpperSemicontinuousOn (f ε) S)
    (hbdd : ∀ x ∈ S, BddBelow (Set.range fun ε : {ε : ℝ // 0 < ε} ↦ f ε.1 x)) :
    UpperSemicontinuousOn (fun x ↦ ⨅ ε : {ε : ℝ // 0 < ε}, f ε.1 x) S := by
  have : Nonempty {ε : ℝ // 0 < ε} := ⟨⟨1, zero_lt_one⟩⟩
  exact upperSemicontinuousOn_iInf_real (fun ε ↦ hf ε.1 ε.2) hbdd

/-- Positive-parameter infimum `⨅ ε : {ε : ℝ // 0 < ε}, f ε.1 x` preserves global upper
semicontinuity. -/
theorem upperSemicontinuous_iInf_pos_real {f : ℝ → X → ℝ}
    (hf : ∀ ε > 0, UpperSemicontinuous (f ε))
    (hbdd : ∀ x, BddBelow (Set.range fun ε : {ε : ℝ // 0 < ε} ↦ f ε.1 x)) :
    UpperSemicontinuous (fun x ↦ ⨅ ε : {ε : ℝ // 0 < ε}, f ε.1 x) := by
  have : Nonempty {ε : ℝ // 0 < ε} := ⟨⟨1, zero_lt_one⟩⟩
  exact upperSemicontinuous_iInf_real (fun ε ↦ hf ε.1 ε.2) hbdd

end RealInfimum

end Semicontinuity

/-- In a compact pseudo-metric space, every closed set `K` contained in an open set `V` admits a
positive open thickening `Metric.thickening δ K ⊆ V`. -/
theorem IsClosed.exists_thickening_subset_open {Y : Type*} [PseudoMetricSpace Y] [CompactSpace Y]
    {K V : Set Y} (hK : IsClosed K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ δ > 0, Metric.thickening δ K ⊆ V :=
  hK.isCompact.exists_thickening_subset_open hV hKV

namespace Semicontinuity

section MetricThickeningCriterion

/-- **Metric-thickening characterization of `UpperHemicontinuousWithinAt`**: if `Γ x₀` is compact
in a pseudo-metric space `Y`, then `Γ` is upper hemicontinuous at `x₀` within `S` if and only if
for every `δ > 0`, `Γ x ⊆ Metric.thickening δ (Γ x₀)` eventually as `x → x₀` within `S`. -/
theorem upperHemicontinuousWithinAt_iff_forall_thickening
    {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {Γ : X → Set Y} {S : Set X} {x₀ : X} (hK : IsCompact (Γ x₀)) :
    UpperHemicontinuousWithinAt Γ S x₀ ↔
      ∀ δ > 0, ∀ᶠ x in 𝓝[S] x₀, Γ x ⊆ Metric.thickening δ (Γ x₀) := by
  refine ⟨fun hΓ δ hδ ↦ ?_, fun h ↦ .of_forall_isOpen fun V hV hKV ↦ ?_⟩
  · exact hΓ.forall_isOpen _ Metric.isOpen_thickening (Metric.self_subset_thickening hδ _)
  · obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hV hKV
    filter_upwards [h δ hδ] with x hx
    exact hx.trans hsub

/-- **Metric-thickening characterization of `UpperHemicontinuousAt`**: if `Γ x₀` is compact in a
pseudo-metric space `Y`, then `Γ` is upper hemicontinuous at `x₀` if and only if for every
`δ > 0`, `Γ x ⊆ Metric.thickening δ (Γ x₀)` eventually as `x → x₀`. -/
theorem upperHemicontinuousAt_iff_forall_thickening
    {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {Γ : X → Set Y} {x₀ : X} (hK : IsCompact (Γ x₀)) :
    UpperHemicontinuousAt Γ x₀ ↔
      ∀ δ > 0, ∀ᶠ x in 𝓝 x₀, Γ x ⊆ Metric.thickening δ (Γ x₀) := by
  simpa [upperHemicontinuousWithinAt_univ_iff] using
    upperHemicontinuousWithinAt_iff_forall_thickening (S := Set.univ) hK

/-- **Sequential metric characterization of `UpperHemicontinuousAt` (compact fiber form)**:
if `X` is first-countable, `Y` is a pseudo-metric space, and `Γ x₀` is compact, then
`UpperHemicontinuousAt Γ x₀` holds if and only if for every sequence `x n → x₀` and every `δ > 0`,
`Γ (x n) ⊆ Metric.thickening δ (Γ x₀)` holds eventually. -/
theorem upperHemicontinuousAt_iff_seq_thickening_of_isCompact
    {X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X] [PseudoMetricSpace Y]
    {Γ : X → Set Y} {x₀ : X} (hK : IsCompact (Γ x₀)) :
    UpperHemicontinuousAt Γ x₀ ↔
      ∀ x : ℕ → X, Tendsto x atTop (𝓝 x₀) →
        ∀ δ > 0, ∀ᶠ n in atTop, Γ (x n) ⊆ Metric.thickening δ (Γ x₀) := by
  rw [upperHemicontinuousAt_iff_forall_thickening hK]
  refine ⟨fun h x hx δ hδ ↦ hx.eventually (h δ hδ), fun h δ hδ ↦ ?_⟩
  by_contra hnot
  obtain ⟨x, hx, hxnot⟩ := exists_seq_forall_of_frequently (Filter.not_eventually.mp hnot)
  obtain ⟨n, hn⟩ := (h x hx δ hδ).exists
  exact hxnot n hn

/-- **Sequential metric characterization of `UpperHemicontinuousAt`** into a compact metric space:
if `X` is first-countable, `Y` is a compact metric space, and `Γ x₀` is closed, then
`UpperHemicontinuousAt Γ x₀` holds if and only if for every sequence `x n → x₀` and every `δ > 0`,
`Γ (x n) ⊆ Metric.thickening δ (Γ x₀)` holds eventually. -/
theorem upperHemicontinuousAt_iff_seq_thickening
    {X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [MetricSpace Y] [CompactSpace Y]
    {Γ : X → Set Y} {x₀ : X} (hclosed : IsClosed (Γ x₀)) :
    UpperHemicontinuousAt Γ x₀ ↔
      ∀ x : ℕ → X, Tendsto x atTop (𝓝 x₀) →
        ∀ δ > 0, ∀ᶠ n in atTop, Γ (x n) ⊆ Metric.thickening δ (Γ x₀) :=
  upperHemicontinuousAt_iff_seq_thickening_of_isCompact hclosed.isCompact

/-- **Sequential metric characterization of `UpperHemicontinuousWithinAt`** into a compact metric
space: if `X` is first-countable, `Y` is a compact metric space, and `Γ x₀` is closed, then
`UpperHemicontinuousWithinAt Γ S x₀` holds if and only if for every sequence `x` in `S` tending
to `x₀` and every `δ > 0`, `Γ (x n) ⊆ Metric.thickening δ (Γ x₀)` holds eventually. -/
theorem upperHemicontinuousWithinAt_iff_seq_thickening
    {X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [MetricSpace Y] [CompactSpace Y]
    {Γ : X → Set Y} {S : Set X} {x₀ : X} (hclosed : IsClosed (Γ x₀)) :
    UpperHemicontinuousWithinAt Γ S x₀ ↔
      ∀ x : ℕ → X, (∀ n, x n ∈ S) → Tendsto x atTop (𝓝 x₀) →
        ∀ δ > 0, ∀ᶠ n in atTop, Γ (x n) ⊆ Metric.thickening δ (Γ x₀) := by
  rw [upperHemicontinuousWithinAt_iff_forall_thickening hclosed.isCompact]
  refine ⟨fun h x hxS hx δ hδ ↦ ?_, fun h δ hδ ↦ ?_⟩
  · have hx' : Tendsto x atTop (𝓝[S] x₀) :=
      tendsto_nhdsWithin_iff.mpr ⟨hx, .of_forall hxS⟩
    exact hx'.eventually (h δ hδ)
  · by_contra hnot
    obtain ⟨x, hx, hxnot⟩ := exists_seq_forall_of_frequently (Filter.not_eventually.mp hnot)
    obtain ⟨hx_nhds, hx_mem⟩ := tendsto_nhdsWithin_iff.mp hx
    obtain ⟨N, hN⟩ := eventually_atTop.mp hx_mem
    have hshift : Tendsto (fun n ↦ x (n + N)) atTop (𝓝 x₀) :=
      hx_nhds.comp (tendsto_add_atTop_nat N)
    obtain ⟨n, hn⟩ := (h (fun n ↦ x (n + N)) (fun n ↦ hN (n + N) (Nat.le_add_left N n))
      hshift δ hδ).exists
    exact hxnot (n + N) hn

end MetricThickeningCriterion

section CompactIntervalCorrespondence

variable {X : Type*} [TopologicalSpace X]

/-- **Moving compact interval correspondence (`WithinAt` form)**: if `a` is lower semicontinuous
within `S` at `x₀` and `b` is upper semicontinuous within `S` at `x₀`, then
`x ↦ Set.Icc (a x) (b x)` is upper hemicontinuous within `S` at `x₀`. -/
theorem upperHemicontinuousWithinAt_Icc {a b : X → ℝ} {S : Set X} {x₀ : X}
    (ha : LowerSemicontinuousWithinAt a S x₀) (hb : UpperSemicontinuousWithinAt b S x₀) :
    UpperHemicontinuousWithinAt (fun x ↦ Set.Icc (a x) (b x)) S x₀ := by
  refine .of_forall_isOpen fun U hU hsub ↦ ?_
  rcases le_or_gt (a x₀) (b x₀) with hle | hlt
  · obtain ⟨δ, hδ, hthick⟩ := isCompact_Icc.exists_thickening_subset_open hU hsub
    filter_upwards [ha (a x₀ - δ) (sub_lt_self _ hδ),
      hb (b x₀ + δ) (lt_add_of_pos_right _ hδ)] with x hax hbx y hy
    refine hthick (Metric.mem_thickening_iff.mpr ⟨max (a x₀) (min y (b x₀)),
      ⟨le_max_left _ _, max_le hle (min_le_right _ _)⟩, ?_⟩)
    rw [Real.dist_eq, abs_lt]
    rcases le_total y (b x₀) with hyb | hby
    · rw [min_eq_left hyb]
      rcases le_total (a x₀) y with hay | hya
      · rw [max_eq_right hay, sub_self]
        exact ⟨neg_lt_zero.mpr hδ, hδ⟩
      · rw [max_eq_left hya]
        exact ⟨by linarith [hy.1], by linarith⟩
    · rw [min_eq_right hby, max_eq_right hle]
      exact ⟨by linarith, by linarith [hy.2]⟩
  · let m : ℝ := (a x₀ + b x₀) / 2
    have hma : m < a x₀ := by dsimp [m]; linarith
    have hbm : b x₀ < m := by dsimp [m]; linarith
    filter_upwards [ha m hma, hb m hbm] with x hax hbx y hy
    exact absurd (hy.1.trans hy.2) (not_le_of_gt (hbx.trans hax))

/-- **Moving compact interval correspondence (`At` form)**: if `a` is lower semicontinuous at `x₀`
and `b` is upper semicontinuous at `x₀`, then `x ↦ Set.Icc (a x) (b x)` is upper hemicontinuous
at `x₀`. -/
theorem upperHemicontinuousAt_Icc {a b : X → ℝ} {x₀ : X}
    (ha : LowerSemicontinuousAt a x₀) (hb : UpperSemicontinuousAt b x₀) :
    UpperHemicontinuousAt (fun x ↦ Set.Icc (a x) (b x)) x₀ := by
  rw [← upperHemicontinuousWithinAt_univ_iff]
  exact upperHemicontinuousWithinAt_Icc (ha.lowerSemicontinuousWithinAt Set.univ)
    (hb.upperSemicontinuousWithinAt Set.univ)

/-- **Moving compact interval correspondence (`On` form)**: if `a` is lower semicontinuous on `S`
and `b` is upper semicontinuous on `S`, then `x ↦ Set.Icc (a x) (b x)` is upper hemicontinuous
on `S`. -/
theorem upperHemicontinuousOn_Icc {a b : X → ℝ} {S : Set X}
    (ha : LowerSemicontinuousOn a S) (hb : UpperSemicontinuousOn b S) :
    UpperHemicontinuousOn (fun x ↦ Set.Icc (a x) (b x)) S :=
  fun x hx ↦ upperHemicontinuousWithinAt_Icc (ha x hx) (hb x hx)

/-- **Moving compact interval correspondence (global form)**: if `a` is lower semicontinuous and
`b` is upper semicontinuous, then `x ↦ Set.Icc (a x) (b x)` is upper hemicontinuous. -/
theorem upperHemicontinuous_Icc {a b : X → ℝ}
    (ha : LowerSemicontinuous a) (hb : UpperSemicontinuous b) :
    UpperHemicontinuous (fun x ↦ Set.Icc (a x) (b x)) :=
  fun x ↦ upperHemicontinuousAt_Icc (ha x) (hb x)

end CompactIntervalCorrespondence

section Witnesses

/-! ### Positive witness: moving interval `Γ(x) = [0, (1 + x) / 2]` on `[0, 1]` -/

/-- Moving subinterval `Γ(x) = [0, (1 + x) / 2]` inside the compact interval `[0, 1]`. -/
def movingInterval (x : Set.Icc (0 : ℝ) 1) : Set (Set.Icc (0 : ℝ) 1) :=
  {y | (y : ℝ) ≤ (1 + (x : ℝ)) / 2}

/-- Definitional unfolding of `movingInterval`. -/
theorem movingInterval_def (x : Set.Icc (0 : ℝ) 1) :
    movingInterval x = {y : Set.Icc (0 : ℝ) 1 | (y : ℝ) ≤ (1 + (x : ℝ)) / 2} :=
  rfl

/-- Membership characterization for `movingInterval`. -/
@[simp, grind =]
theorem mem_movingInterval_iff {x y : Set.Icc (0 : ℝ) 1} :
    y ∈ movingInterval x ↔ (y : ℝ) ≤ (1 + (x : ℝ)) / 2 :=
  Iff.rfl

/-- Every fiber `movingInterval x` is nonempty (containing `0`). -/
theorem nonempty_movingInterval (x : Set.Icc (0 : ℝ) 1) : (movingInterval x).Nonempty :=
  ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, by simp only [mem_movingInterval_iff]; linarith [x.2.1]⟩

/-- Every fiber `movingInterval x` is closed in `Set.Icc (0 : ℝ) 1`. -/
theorem isClosed_movingInterval (x : Set.Icc (0 : ℝ) 1) : IsClosed (movingInterval x) :=
  isClosed_le continuous_subtype_val continuous_const

/-- Every fiber `movingInterval x` is compact in `Set.Icc (0 : ℝ) 1`. -/
theorem isCompact_movingInterval (x : Set.Icc (0 : ℝ) 1) : IsCompact (movingInterval x) :=
  (isClosed_movingInterval x).isCompact

/-- The moving interval correspondence `x ↦ [0, (1 + x) / 2]` is upper hemicontinuous on
`Set.Icc (0 : ℝ) 1`. -/
theorem upperHemicontinuous_movingInterval : UpperHemicontinuous movingInterval := by
  have hpre : movingInterval = fun x : Set.Icc (0 : ℝ) 1 ↦
      ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' Set.Icc (0 : ℝ) ((1 + (x : ℝ)) / 2)) := by
    ext x y
    simp [mem_movingInterval_iff, y.2.1]
  rw [hpre]
  have hcont : Continuous (fun x : Set.Icc (0 : ℝ) 1 ↦ (1 + (x : ℝ)) / 2) :=
    (continuous_const.add continuous_subtype_val).div_const 2
  have hIcc := upperHemicontinuous_Icc (lowerSemicontinuous_const (z := (0 : ℝ)))
    hcont.upperSemicontinuous
  have hcl : IsClosed (range (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)) := by
    rw [Subtype.range_coe_subtype]
    exact isClosed_Icc
  exact hIcc.isInducing_comp IsInducing.subtypeVal hcl

/-- Exact supremum evaluation of the coordinate objective on `movingInterval`. -/
theorem sSup_movingInterval_coe (x : Set.Icc (0 : ℝ) 1) :
    sSup ((fun y : Set.Icc (0 : ℝ) 1 ↦ (y : ℝ)) '' movingInterval x) = (1 + (x : ℝ)) / 2 := by
  have htop_mem : (⟨(1 + (x : ℝ)) / 2,
      ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩ : Set.Icc (0 : ℝ) 1) ∈ movingInterval x :=
    mem_movingInterval_iff.mpr le_rfl
  refine le_antisymm (csSup_le ((nonempty_movingInterval x).image _) ?_)
    (le_csSup ⟨(1 + (x : ℝ)) / 2, ?_⟩ ⟨_, htop_mem, rfl⟩)
  · rintro _ ⟨y, hy, rfl⟩; exact hy
  · rintro _ ⟨y, hy, rfl⟩; exact hy

/-- For the discontinuous closed-interval indicator `y ↦ 1_{[3/4, 1]}(y)` on `movingInterval x`,
the supremum value function is upper semicontinuous on `Set.Icc (0 : ℝ) 1`. -/
theorem upperSemicontinuous_sSup_movingInterval_step :
    UpperSemicontinuous (fun x : Set.Icc (0 : ℝ) 1 ↦
      sSup ((fun y : Set.Icc (0 : ℝ) 1 ↦
        if (3 / 4 : ℝ) ≤ (y : ℝ) then (1 : ℝ) else 0) '' movingInterval x)) := by
  let ψ : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → ℝ :=
    Set.indicator {p | (3 / 4 : ℝ) ≤ (p.2 : ℝ)} (fun _ ↦ 1)
  have hclosed : IsClosed {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 | (3 / 4 : ℝ) ≤ (p.2 : ℝ)} :=
    isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)
  have husc : UpperSemicontinuous ψ := hclosed.upperSemicontinuous_indicator zero_le_one
  simpa [ψ, Set.indicator_apply, Set.mem_ofPred_eq] using
    upperHemicontinuous_movingInterval.upperSemicontinuous_sSup_of_usc
      isCompact_movingInterval nonempty_movingInterval husc

/-- Exact value evaluation of `sSup` for the discontinuous step objective on `movingInterval`: it
equals `0` for `x < 1 / 2` and `1` for `x ≥ 1 / 2`. -/
theorem sSup_movingInterval_step_eq (x : Set.Icc (0 : ℝ) 1) :
    sSup ((fun y : Set.Icc (0 : ℝ) 1 ↦
      if (3 / 4 : ℝ) ≤ (y : ℝ) then (1 : ℝ) else 0) '' movingInterval x) =
      if (1 / 2 : ℝ) ≤ (x : ℝ) then 1 else 0 := by
  by_cases hx : (1 / 2 : ℝ) ≤ (x : ℝ)
  · simp only [hx, ↓reduceIte]
    have hmem : (⟨3 / 4, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1) ∈ movingInterval x := by
      simp only [mem_movingInterval_iff]
      linarith
    refine le_antisymm (csSup_le ((nonempty_movingInterval x).image _) ?_)
      (le_csSup ⟨1, ?_⟩ ⟨_, hmem, by norm_num⟩)
    · rintro _ ⟨y, _, rfl⟩; dsimp only; split_ifs <;> norm_num
    · rintro _ ⟨y, _, rfl⟩; dsimp only; split_ifs <;> norm_num
  · simp only [hx, ↓reduceIte]
    refine le_antisymm (csSup_le ((nonempty_movingInterval x).image _) ?_)
      (le_csSup ⟨0, ?_⟩ ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩,
        by simp only [mem_movingInterval_iff]; linarith [x.2.1], by norm_num⟩)
    · rintro _ ⟨y, hy, rfl⟩
      have hlt : ¬ (3 / 4 : ℝ) ≤ (y : ℝ) := by
        have hy' : (y : ℝ) ≤ (1 + (x : ℝ)) / 2 := hy
        linarith [not_le.mp hx]
      simp [hlt]
    · rintro _ ⟨y, hy, rfl⟩
      have hlt : ¬ (3 / 4 : ℝ) ≤ (y : ℝ) := by
        have hy' : (y : ℝ) ≤ (1 + (x : ℝ)) / 2 := hy
        linarith [not_le.mp hx]
      simp [hlt]

/-! ### Sharpness witness 1: compactness of `Γ x₀` is essential -/

/-- Objective `φ (x, y) = -(x * y - 1)^2` demonstrating that compactness of `Γ x₀` cannot be
dropped in Berge's upper semicontinuity theorem (even for closed, upper hemicontinuous `Γ = univ`
and continuous bounded-above `φ`). -/
def noncompactWitnessObj (p : ℝ × ℝ) : ℝ :=
  -(p.1 * p.2 - 1) ^ 2

/-- Definitional unfolding of `noncompactWitnessObj`. -/
theorem noncompactWitnessObj_def :
    noncompactWitnessObj = fun p : ℝ × ℝ ↦ -(p.1 * p.2 - 1) ^ 2 :=
  rfl

/-- Pointwise evaluation formula for `noncompactWitnessObj`. -/
@[simp, grind =]
theorem noncompactWitnessObj_apply (x y : ℝ) :
    noncompactWitnessObj (x, y) = -(x * y - 1) ^ 2 :=
  rfl

/-- `noncompactWitnessObj` is jointly continuous on `ℝ × ℝ`. -/
theorem continuous_noncompactWitnessObj : Continuous noncompactWitnessObj :=
  (((continuous_fst.mul continuous_snd).sub continuous_const).pow 2).neg

/-- `noncompactWitnessObj` is everywhere nonpositive. -/
theorem noncompactWitnessObj_nonpos (p : ℝ × ℝ) : noncompactWitnessObj p ≤ 0 :=
  neg_nonpos.mpr (sq_nonneg _)

/-- For every `x : ℝ`, `y ↦ noncompactWitnessObj (x, y)` is bounded above on `Set.univ`. -/
theorem bddAbove_image_noncompactWitnessObj (x : ℝ) :
    BddAbove ((fun y ↦ noncompactWitnessObj (x, y)) '' Set.univ) :=
  ⟨0, by rintro _ ⟨y, _, rfl⟩; exact noncompactWitnessObj_nonpos (x, y)⟩

/-- At `x = 0`, `sSup ((fun y ↦ noncompactWitnessObj (0, y)) '' Set.univ) = -1`. -/
theorem sSup_image_noncompactWitnessObj_zero :
    sSup ((fun y ↦ noncompactWitnessObj (0, y)) '' Set.univ) = -1 := by
  have himg : (fun y ↦ noncompactWitnessObj (0, y)) '' Set.univ = {-1} := by
    ext r
    simp [noncompactWitnessObj_apply]
  rw [himg, csSup_singleton]

/-- For `x ≠ 0`, `sSup ((fun y ↦ noncompactWitnessObj (x, y)) '' Set.univ) = 0`. -/
theorem sSup_image_noncompactWitnessObj_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    sSup ((fun y ↦ noncompactWitnessObj (x, y)) '' Set.univ) = 0 := by
  refine le_antisymm (csSup_le (Set.univ_nonempty.image _) ?_)
    (le_csSup (bddAbove_image_noncompactWitnessObj x) ⟨x⁻¹, trivial, ?_⟩)
  · rintro _ ⟨y, _, rfl⟩; exact noncompactWitnessObj_nonpos (x, y)
  · simp [noncompactWitnessObj_apply, mul_inv_cancel₀ hx]

/-- Sharpness witness 1 (`ℝ`): even though `Γ x = Set.univ` is closed and upper hemicontinuous and
`noncompactWitnessObj` is continuous and bounded above by `0`, `x ↦ sSup (φ(x, ·) '' Set.univ)`
jumps from `-1` at `0` to `0` for `x ≠ 0` and fails `UpperSemicontinuousAt` at `0`. -/
theorem not_upperSemicontinuousAt_sSup_noncompactWitnessObj :
    ¬ UpperSemicontinuousAt
      (fun x ↦ sSup ((fun y ↦ noncompactWitnessObj (x, y)) '' Set.univ)) 0 := by
  intro h
  have h0lt : sSup ((fun y ↦ noncompactWitnessObj (0, y)) '' Set.univ) < (-1 / 2 : ℝ) := by
    rw [sSup_image_noncompactWitnessObj_zero]; norm_num
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (h (-1 / 2) h0lt)
  have hx0 : δ / 2 ≠ 0 := ne_of_gt (half_pos hδ)
  have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hlt : sSup ((fun y ↦ noncompactWitnessObj (δ / 2, y)) '' Set.univ) < -1 / 2 := hball hmem
  rw [sSup_image_noncompactWitnessObj_of_ne_zero hx0] at hlt
  norm_num at hlt

/-- Sharpness witness 1 (`EReal`): without compactness of `Γ 0 = Set.univ`, the extended-real
supremum `x ↦ ⨆ y ∈ Set.univ, (noncompactWitnessObj (x, y) : EReal)` fails
`UpperSemicontinuousAt` at `0`. -/
theorem not_upperSemicontinuousAt_iSup_ereal_noncompactWitnessObj :
    ¬ UpperSemicontinuousAt
      (fun x ↦ ⨆ y ∈ (Set.univ : Set ℝ), (noncompactWitnessObj (x, y) : EReal)) 0 := by
  intro h
  have h0 : (⨆ y ∈ (Set.univ : Set ℝ), (noncompactWitnessObj (0, y) : EReal)) = (-1 : EReal) := by
    refine le_antisymm (iSup₂_le fun y _ ↦ ?_) (le_iSup₂_of_le (0 : ℝ) trivial ?_)
    · simp [noncompactWitnessObj_apply]
    · simp [noncompactWitnessObj_apply]
  have h0lt : (⨆ y ∈ (Set.univ : Set ℝ), (noncompactWitnessObj (0, y) : EReal)) <
      ((-1 / 2 : ℝ) : EReal) := by
    rw [h0]; exact EReal.coe_lt_coe_iff.mpr (by norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (h ((-1 / 2 : ℝ) : EReal) h0lt)
  have hx0 : δ / 2 ≠ 0 := ne_of_gt (half_pos hδ)
  have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hlt : (⨆ y ∈ (Set.univ : Set ℝ), (noncompactWitnessObj (δ / 2, y) : EReal)) <
      ((-1 / 2 : ℝ) : EReal) := hball hmem
  have hge : (0 : EReal) ≤
      ⨆ y ∈ (Set.univ : Set ℝ), (noncompactWitnessObj (δ / 2, y) : EReal) := by
    have hval : (noncompactWitnessObj (δ / 2, (δ / 2)⁻¹) : EReal) = 0 := by
      rw [noncompactWitnessObj_apply, mul_inv_cancel₀ hx0]
      norm_num
    exact hval ▸ le_iSup₂ (f := fun y _ ↦ (noncompactWitnessObj (δ / 2, y) : EReal))
      (δ / 2)⁻¹ trivial
  have hlt' := EReal.coe_lt_coe_iff.mp (hge.trans_lt hlt)
  norm_num at hlt'

/-! ### Sharpness witness 2: upper hemicontinuity of `Γ` is essential -/

/-- Jumping singleton correspondence in the compact metric space `Set.Icc (0 : ℝ) 1`, taking value
`{0}` at `0` and `{1}` for `x ≠ 0`. -/
noncomputable def jumpCorrespondence (x : ℝ) : Set (Set.Icc (0 : ℝ) 1) :=
  if x = 0 then {⟨0, left_mem_Icc.mpr zero_le_one⟩} else {⟨1, right_mem_Icc.mpr zero_le_one⟩}

/-- Definitional unfolding of `jumpCorrespondence`. -/
theorem jumpCorrespondence_def (x : ℝ) :
    jumpCorrespondence x =
      if x = 0 then {⟨0, left_mem_Icc.mpr zero_le_one⟩}
      else {⟨1, right_mem_Icc.mpr zero_le_one⟩} :=
  rfl

/-- Evaluation of `jumpCorrespondence` at `0`. -/
@[simp, grind =]
theorem jumpCorrespondence_zero :
    jumpCorrespondence 0 = {⟨0, left_mem_Icc.mpr zero_le_one⟩} := by
  simp [jumpCorrespondence]

/-- Evaluation of `jumpCorrespondence` away from `0`. -/
@[simp]
theorem jumpCorrespondence_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    jumpCorrespondence x = {⟨1, right_mem_Icc.mpr zero_le_one⟩} := by
  simp [jumpCorrespondence, hx]

/-- Every fiber `jumpCorrespondence x` is nonempty. -/
theorem nonempty_jumpCorrespondence (x : ℝ) : (jumpCorrespondence x).Nonempty := by
  by_cases hx : x = 0 <;> simp [hx]

/-- Every fiber `jumpCorrespondence x` is compact. -/
theorem isCompact_jumpCorrespondence (x : ℝ) : IsCompact (jumpCorrespondence x) := by
  by_cases hx : x = 0 <;> simp [hx]

/-- `jumpCorrespondence` fails `UpperHemicontinuousAt` at `0`. -/
theorem not_upperHemicontinuousAt_jumpCorrespondence_zero :
    ¬ UpperHemicontinuousAt jumpCorrespondence 0 := by
  intro h
  let V : Set (Set.Icc (0 : ℝ) 1) := {y | (y : ℝ) < 1 / 2}
  have hV_open : IsOpen V := isOpen_lt continuous_subtype_val continuous_const
  have hsub : jumpCorrespondence 0 ⊆ V := by
    simp only [jumpCorrespondence_zero, singleton_subset_iff]
    norm_num [V]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (h.forall_isOpen V hV_open hsub)
  have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hsub' : jumpCorrespondence (δ / 2) ⊆ V := hball hmem
  rw [jumpCorrespondence_of_ne_zero (ne_of_gt (half_pos hδ)), singleton_subset_iff] at hsub'
  norm_num [V] at hsub'

/-- Sharpness witness 2 (`ℝ`): in compact `Set.Icc (0 : ℝ) 1`, for `jumpCorrespondence` and
continuous `φ (x, y) = (y : ℝ)`, the `sSup` value function jumps from `0` at `0` to `1` away from
`0`, failing `UpperSemicontinuousAt` at `0`. -/
theorem not_upperSemicontinuousAt_sSup_jumpCorrespondence :
    ¬ UpperSemicontinuousAt
      (fun x ↦ sSup ((fun y : Set.Icc (0 : ℝ) 1 ↦ (y : ℝ)) '' jumpCorrespondence x)) 0 := by
  intro h
  have h0 : sSup ((fun y : Set.Icc (0 : ℝ) 1 ↦ (y : ℝ)) '' jumpCorrespondence 0) = 0 := by
    simp
  have h0lt : sSup ((fun y : Set.Icc (0 : ℝ) 1 ↦ (y : ℝ)) '' jumpCorrespondence 0) < (1 / 2 : ℝ) :=
    by rw [h0]; norm_num
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (h (1 / 2) h0lt)
  have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hlt : sSup ((fun y : Set.Icc (0 : ℝ) 1 ↦ (y : ℝ)) '' jumpCorrespondence (δ / 2)) < 1 / 2 :=
    hball hmem
  rw [jumpCorrespondence_of_ne_zero (ne_of_gt (half_pos hδ))] at hlt
  simp at hlt
  norm_num at hlt

/-- Sharpness witness 2 (`EReal`): without upper hemicontinuity of `jumpCorrespondence`, the
extended-real supremum `x ↦ ⨆ y ∈ jumpCorrespondence x, ((y : ℝ) : EReal)` fails
`UpperSemicontinuousAt` at `0`. -/
theorem not_upperSemicontinuousAt_iSup_ereal_jumpCorrespondence :
    ¬ UpperSemicontinuousAt
      (fun x ↦ ⨆ y ∈ jumpCorrespondence x, ((y : ℝ) : EReal)) 0 := by
  intro h
  have h0 : (⨆ y ∈ jumpCorrespondence 0, ((y : ℝ) : EReal)) = (0 : EReal) := by
    simp
  have h0lt : (⨆ y ∈ jumpCorrespondence 0, ((y : ℝ) : EReal)) < ((1 / 2 : ℝ) : EReal) := by
    rw [h0]; exact EReal.coe_lt_coe_iff.mpr (by norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (h ((1 / 2 : ℝ) : EReal) h0lt)
  have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hlt : (⨆ y ∈ jumpCorrespondence (δ / 2), ((y : ℝ) : EReal)) < ((1 / 2 : ℝ) : EReal) :=
    hball hmem
  rw [jumpCorrespondence_of_ne_zero (ne_of_gt (half_pos hδ))] at hlt
  simp only [mem_singleton_iff, iSup_iSup_eq_left, EReal.coe_one] at hlt
  have hlt' := EReal.coe_lt_coe_iff.mp hlt
  norm_num at hlt'

/-! ### Sharpness witness 3: `x₀ ∈ S` or `BddAbove` at `x₀` is essential for totalized real `sSup`
-/

/-- Boundary objective demonstrating why
`UpperHemicontinuousWithinAt.upperSemicontinuousWithinAt_sSup` requires either `x₀ ∈ S` or
`BddAbove` on `Γ x₀`: on `S = Set.Ioi 0` with `x₀ = 0 ∉ S` and constant compact `Γ x = [0, 1]`,
`φ` is `1` on `S ×ˢ Set.univ` and unbounded above on `{0} ×ˢ [0, 1]`, so Lean's totalized real
`sSup` evaluates to `0` at `0` while equaling `1` on `S`. -/
noncomputable def unboundedBoundaryObj (p : ℝ × ℝ) : ℝ :=
  if p.1 ≤ 0 then (if p.2 ≤ 0 then 2 else max 2 (1 / p.2)) else 1

/-- Definitional unfolding of `unboundedBoundaryObj`. -/
theorem unboundedBoundaryObj_def :
    unboundedBoundaryObj =
      fun p : ℝ × ℝ ↦ if p.1 ≤ 0 then (if p.2 ≤ 0 then 2 else max 2 (1 / p.2)) else 1 :=
  rfl

/-- Pointwise evaluation formula for `unboundedBoundaryObj`. -/
@[simp, grind =]
theorem unboundedBoundaryObj_apply (x y : ℝ) :
    unboundedBoundaryObj (x, y) =
      if x ≤ 0 then (if y ≤ 0 then 2 else max 2 (1 / y)) else 1 :=
  rfl

/-- `unboundedBoundaryObj` is upper semicontinuous within `Set.Ioi 0 ×ˢ Set.univ` at `(0, y)`
for every `y ∈ Set.Icc (0 : ℝ) 1`. -/
theorem upperSemicontinuousWithinAt_unboundedBoundaryObj (y : ℝ) :
    UpperSemicontinuousWithinAt unboundedBoundaryObj (Set.Ioi 0 ×ˢ Set.univ) (0, y) := by
  intro c hc
  have hge : 2 ≤ unboundedBoundaryObj (0, y) := by
    rw [unboundedBoundaryObj_apply]
    simp only [le_refl, ↓reduceIte]
    split_ifs
    · exact le_rfl
    · exact le_max_left _ _
  have hc1 : 1 < c := by linarith
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hx : ¬ p.1 ≤ 0 := not_le_of_gt hp.1
  change unboundedBoundaryObj (p.1, p.2) < c
  simp only [unboundedBoundaryObj_apply, hx, ↓reduceIte]
  exact hc1

/-- At `x₀ = 0 ∉ Set.Ioi 0`, `y ↦ unboundedBoundaryObj (0, y)` is not bounded above on `[0, 1]`. -/
theorem not_bddAbove_image_unboundedBoundaryObj_zero :
    ¬ BddAbove ((fun y ↦ unboundedBoundaryObj (0, y)) '' Set.Icc (0 : ℝ) 1) := by
  rintro ⟨M, hM⟩
  let N : ℝ := max M 1 + 1
  have hN_pos : 0 < N := by positivity
  have hy_mem : N⁻¹ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨inv_nonneg.mpr hN_pos.le, ?_⟩
    exact inv_le_one_of_one_le₀ (by linarith [le_max_right M 1])
  have hle : unboundedBoundaryObj (0, N⁻¹) ≤ M := hM ⟨N⁻¹, hy_mem, rfl⟩
  rw [unboundedBoundaryObj_apply] at hle
  simp only [le_refl, ↓reduceIte, not_le.mpr (inv_pos.mpr hN_pos), one_div, inv_inv] at hle
  linarith [le_max_right (2 : ℝ) N, le_max_left M 1]

/-- Without `x₀ ∈ S` or `BddAbove` at `x₀`, the totalized real `sSup` fails
`UpperSemicontinuousWithinAt` on `S = Set.Ioi 0` at `x₀ = 0`. -/
theorem not_upperSemicontinuousWithinAt_sSup_unboundedBoundaryObj :
    ¬ UpperSemicontinuousWithinAt
      (fun x ↦ sSup ((fun y ↦ unboundedBoundaryObj (x, y)) '' Set.Icc (0 : ℝ) 1))
      (Set.Ioi 0) 0 := by
  intro h
  have h0 : sSup ((fun y ↦ unboundedBoundaryObj (0, y)) '' Set.Icc (0 : ℝ) 1) = 0 :=
    Real.sSup_of_not_bddAbove not_bddAbove_image_unboundedBoundaryObj_zero
  have h0lt : sSup ((fun y ↦ unboundedBoundaryObj (0, y)) '' Set.Icc (0 : ℝ) 1) < (1 / 2 : ℝ) := by
    rw [h0]; norm_num
  have hS : (Set.Ioi (0 : ℝ)) ∈ 𝓝[Set.Ioi (0 : ℝ)] 0 := self_mem_nhdsWithin
  have hne : (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨x, hxlt, hxpos⟩ := ((h (1 / 2) h0lt).and hS).exists
  have himg : (fun y ↦ unboundedBoundaryObj (x, y)) '' Set.Icc (0 : ℝ) 1 = {1} := by
    ext r
    simp only [Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, _, rfl⟩
      simp only [unboundedBoundaryObj_apply, not_le_of_gt hxpos, ↓reduceIte]
    · rintro rfl
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simp only [unboundedBoundaryObj_apply, not_le_of_gt hxpos, ↓reduceIte]
  change sSup ((fun y ↦ unboundedBoundaryObj (x, y)) '' Set.Icc (0 : ℝ) 1) < 1 / 2 at hxlt
  rw [himg, csSup_singleton] at hxlt
  norm_num at hxlt

end Witnesses

end Semicontinuity
