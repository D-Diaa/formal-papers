module

public import PaperLib.Topology.Coarse.AsymptoticDimension

/-!
# Metric Covers and the Bell–Dranishnikov Characterization of Asymptotic Dimension

This module develops reusable metric cover invariants on pseudometric spaces `PseudoMetricSpace X`
and establishes the Bell–Dranishnikov five-way equivalence characterizing Gromov asymptotic
dimension `CoarseSpace.HasAsymptoticDimLE` for the metric coarse structure
`CoarseSpace.ofPseudoMetricSpace X`.

We introduce cover families `Metric.IsCoverFamily`, cover refinement `Metric.CoverRefines`, point
multiplicity `Metric.HasPointMultiplicityLE`, uniform diameter bounds `Metric.IsBoundedCover`
(explicitly guarding `Metric.diam` against unbounded sets), closed-ball scale multiplicity
`Metric.HasScaleMultiplicityLE`, Lebesgue numbers `Metric.HasLebesgueNumberGE`, scale-disjoint
families `Metric.IsScaleDisjointFamily`, finite metric colorings `Metric.HasMetricColoring`, and
closed metric thickenings `Metric.thicken`, together with exact bridges to the abstract coarse
invariants in `PaperLib.Topology.Coarse.AsymptoticDimension`.

The core geometric construction is the linear coloring theorem
`Metric.exists_metricColoring_of_lebesgue_pointMultiplicity`, which converts a uniformly
`D`-bounded cover of point multiplicity at most `n + 1` and Lebesgue number at least
`4 * (n + 1) * r` into an `(n + 1)`-coloring at scale `r` with the exact same diameter bound `D`.
Combining this with thickening yields the five-way Bell–Dranishnikov TFAE
`CoarseSpace.hasAsymptoticDimLE_ofPseudoMetricSpace_tfae` and a two-scale thickening corollary,
together with positive and negative witnesses on `ℝ`.

## Main declarations

- `Metric.IsCoverFamily`, `Metric.CoverRefines`, `Metric.HasPointMultiplicityLE`.
- `Metric.IsBoundedCover`, `Metric.isBoundedCover_iff_isBounded_and_diam_le`,
  `Metric.exists_isBoundedCover_iff_isUniformlyBoundedFamily`.
- `Metric.HasScaleMultiplicityLE`, `Metric.hasScaleMultiplicityLE_iff_hasCoarseMultiplicityLE`.
- `Metric.HasLebesgueNumberGE`, `Metric.hasLebesgueNumberGE_of_forall_closedBall`,
  `Metric.forall_closedBall_of_hasLebesgueNumberGE`.
- `Metric.IsScaleDisjointFamily`, `Metric.isScaleDisjointFamily_iff_isScaleDisjoint`,
  `Metric.HasMetricColoring`, `Metric.thicken`.
- `Metric.exists_metricColoring_of_lebesgue_pointMultiplicity`.
- `CoarseSpace.hasAsymptoticDimLE_ofPseudoMetricSpace_tfae`,
  `CoarseSpace.hasAsymptoticDimLE_ofPseudoMetricSpace_iff_refines`,
  `CoarseSpace.hasAsymptoticDimLE_ofPseudoMetricSpace_iff_lebesgue`,
  `CoarseSpace.hasAsymptoticDimLE_ofPseudoMetricSpace_iff_scaleMultiplicity`,
  `CoarseSpace.hasAsymptoticDimLE_ofPseudoMetricSpace_iff_coloring`,
  `CoarseSpace.HasAsymptoticDimLE.exists_cover_two_scales`.
- `Metric.exists_hasMetricColoring_one_real`, `Metric.not_forall_hasMetricColoring_zero_real`.
-/

@[expose] public section

open Set
open scoped SetRel

namespace Metric

private lemma encard_biUnion_finset_le {α ι : Type*} (s : Finset ι) (f : ι → Set α) :
    (⋃ i ∈ s, f i).encard ≤ ∑ i ∈ s, (f i).encard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.encard_union_le _ _).trans (add_le_add le_rfl ih)

section SetCovers

variable {X : Type*}

/-- A family `𝒰 : Set (Set X)` is a **cover family** of `X` if every `x : X` belongs to some
`U ∈ 𝒰`. -/
def IsCoverFamily (𝒰 : Set (Set X)) : Prop :=
  ∀ x : X, ∃ U ∈ 𝒰, x ∈ U

theorem isCoverFamily_def (𝒰 : Set (Set X)) :
    IsCoverFamily 𝒰 ↔ ∀ x : X, ∃ U ∈ 𝒰, x ∈ U := .rfl

@[simp, grind =] theorem isCoverFamily_iff_sUnion_eq_univ {𝒰 : Set (Set X)} :
    IsCoverFamily 𝒰 ↔ ⋃₀ 𝒰 = Set.univ := by
  simp [IsCoverFamily, Set.eq_univ_iff_forall]

/-- Equivalence between `IsCoverFamily 𝒰` and `(Set.univ : Set X) ⊆ ⋃ U : 𝒰, (U : Set X)`. -/
theorem isCoverFamily_iff_univ_subset_iUnion {𝒰 : Set (Set X)} :
    IsCoverFamily 𝒰 ↔ (Set.univ : Set X) ⊆ ⋃ U : 𝒰, (U : Set X) := by
  simp [IsCoverFamily, Set.subset_def]

/-- Monotonicity of `IsCoverFamily` under enlargement of the cover. -/
theorem IsCoverFamily.mono {𝒰 𝒱 : Set (Set X)} (h : IsCoverFamily 𝒰) (hsub : 𝒰 ⊆ 𝒱) :
    IsCoverFamily 𝒱 := fun x ↦
  let ⟨U, hU, hx⟩ := h x
  ⟨U, hsub hU, hx⟩

/-- A `Set.range`-indexed cover covers `X` iff every point lies in some `U i`. -/
theorem isCoverFamily_range {ι : Type*} {U : ι → Set X} :
    IsCoverFamily (Set.range U) ↔ ∀ x : X, ∃ i : ι, x ∈ U i := by
  simp [IsCoverFamily]

/-- A cover `𝒰` **refines** a cover `𝒱` if every member `U ∈ 𝒰` is contained in some `V ∈ 𝒱`. -/
def CoverRefines (𝒰 𝒱 : Set (Set X)) : Prop :=
  ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, U ⊆ V

theorem coverRefines_def (𝒰 𝒱 : Set (Set X)) :
    CoverRefines 𝒰 𝒱 ↔ ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, U ⊆ V := .rfl

@[simp] theorem coverRefines_refl (𝒰 : Set (Set X)) : CoverRefines 𝒰 𝒰 :=
  fun U hU ↦ ⟨U, hU, Subset.rfl⟩

/-- Transitivity of `CoverRefines`. -/
theorem CoverRefines.trans {𝒰 𝒱 𝒲 : Set (Set X)} (h₁ : CoverRefines 𝒰 𝒱)
    (h₂ : CoverRefines 𝒱 𝒲) : CoverRefines 𝒰 𝒲 := fun U hU ↦
  let ⟨V, hV, hUV⟩ := h₁ U hU
  let ⟨W, hW, hVW⟩ := h₂ V hV
  ⟨W, hW, hUV.trans hVW⟩

/-- Any subcover `𝒰 ⊆ 𝒱` refines `𝒱`. -/
theorem CoverRefines.of_subset {𝒰 𝒱 : Set (Set X)} (h : 𝒰 ⊆ 𝒱) : CoverRefines 𝒰 𝒱 :=
  fun U hU ↦ ⟨U, h hU, Subset.rfl⟩

/-- If `𝒰` covers `X` and refines `𝒱`, then `𝒱` also covers `X`. -/
theorem CoverRefines.isCoverFamily {𝒰 𝒱 : Set (Set X)} (h : CoverRefines 𝒰 𝒱)
    (h𝒰 : IsCoverFamily 𝒰) : IsCoverFamily 𝒱 := fun x ↦
  let ⟨U, hU, hx⟩ := h𝒰 x
  let ⟨V, hV, hUV⟩ := h U hU
  ⟨V, hV, hUV hx⟩

/-- A family `𝒰 : Set (Set X)` has **point multiplicity at most `m`** if every `x : X` belongs to
at most `m` members of `𝒰` (measured by `Set.encard`). -/
def HasPointMultiplicityLE (m : ℕ) (𝒰 : Set (Set X)) : Prop :=
  ∀ x : X, {U ∈ 𝒰 | x ∈ U}.encard ≤ m

theorem hasPointMultiplicityLE_def (m : ℕ) (𝒰 : Set (Set X)) :
    HasPointMultiplicityLE m 𝒰 ↔ ∀ x : X, {U ∈ 𝒰 | x ∈ U}.encard ≤ m := .rfl

/-- `HasPointMultiplicityLE m 𝒰` holds iff at every `x : X`, `{U ∈ 𝒰 | x ∈ U}` is finite and has
natural cardinality `Set.ncard` at most `m`. -/
theorem hasPointMultiplicityLE_iff_finite_ncard_le {m : ℕ} {𝒰 : Set (Set X)} :
    HasPointMultiplicityLE m 𝒰 ↔
      ∀ x : X, {U ∈ 𝒰 | x ∈ U}.Finite ∧ {U ∈ 𝒰 | x ∈ U}.ncard ≤ m := by
  simp_rw [hasPointMultiplicityLE_def, Set.encard_le_coe_iff_finite_ncard_le]

/-- Monotonicity of `HasPointMultiplicityLE` in the multiplicity bound `m`. -/
theorem HasPointMultiplicityLE.mono_nat {m₁ m₂ : ℕ} {𝒰 : Set (Set X)}
    (h : HasPointMultiplicityLE m₁ 𝒰) (hm : m₁ ≤ m₂) : HasPointMultiplicityLE m₂ 𝒰 :=
  fun x ↦ (h x).trans (Nat.cast_le.mpr hm)

/-- Passing to a subfamily preserves `HasPointMultiplicityLE`. -/
theorem HasPointMultiplicityLE.subset {m : ℕ} {𝒰 𝒱 : Set (Set X)}
    (h : HasPointMultiplicityLE m 𝒱) (hsub : 𝒰 ⊆ 𝒱) : HasPointMultiplicityLE m 𝒰 :=
  fun x ↦ (Set.encard_mono (show {U ∈ 𝒰 | x ∈ U} ⊆ {U ∈ 𝒱 | x ∈ U} from
    fun _ hU ↦ ⟨hsub hU.1, hU.2⟩)).trans (h x)

/-- Inserting `∅` into a cover does not change its point multiplicity. -/
theorem HasPointMultiplicityLE.insert_empty {m : ℕ} {𝒰 : Set (Set X)}
    (h : HasPointMultiplicityLE m 𝒰) : HasPointMultiplicityLE m (insert ∅ 𝒰) := fun x ↦ by
  refine (Set.encard_mono (show {U ∈ insert ∅ 𝒰 | x ∈ U} ⊆ {U ∈ 𝒰 | x ∈ U} from ?_)).trans (h x)
  rintro U ⟨rfl | hU, hx⟩
  · exact hx.elim
  · exact ⟨hU, hx⟩

/-- Deduplicating an indexed family `U : ι → Set X` to `Set.range U` preserves point multiplicity
bounds. -/
theorem hasPointMultiplicityLE_range_of_indexed {ι : Type*} {m : ℕ} {U : ι → Set X}
    (h : ∀ x : X, {i : ι | x ∈ U i}.encard ≤ m) :
    HasPointMultiplicityLE m (Set.range U) := fun x ↦ by
  have hsub : {V ∈ Set.range U | x ∈ V} ⊆ U '' {i : ι | x ∈ U i} := by
    rintro _ ⟨⟨i, rfl⟩, hx⟩
    exact ⟨i, hx, rfl⟩
  exact (Set.encard_mono hsub).trans ((Set.encard_image_le U _).trans (h x))

end SetCovers

section MetricCoverPredicates

variable {X : Type*} [PseudoMetricSpace X]

/-- A family `𝒰 : Set (Set X)` is **uniformly `D`-bounded** if every member `U ∈ 𝒰` satisfies
`dist x y ≤ D` for all `x, y ∈ U`. This explicitly guards against `Metric.diam` returning `0` on
unbounded sets. -/
def IsBoundedCover (D : ℝ) (𝒰 : Set (Set X)) : Prop :=
  ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D

theorem isBoundedCover_def (D : ℝ) (𝒰 : Set (Set X)) :
    IsBoundedCover D 𝒰 ↔ ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D := .rfl

/-- Monotonicity of `IsBoundedCover` in the diameter bound `D`. -/
theorem IsBoundedCover.mono_bound {D₁ D₂ : ℝ} {𝒰 : Set (Set X)} (h : IsBoundedCover D₁ 𝒰)
    (hD : D₁ ≤ D₂) : IsBoundedCover D₂ 𝒰 :=
  fun U hU x hx y hy ↦ (h U hU x hx y hy).trans hD

/-- Passing to a subfamily preserves `IsBoundedCover`. -/
theorem IsBoundedCover.subset {D : ℝ} {𝒰 𝒱 : Set (Set X)} (h : IsBoundedCover D 𝒱)
    (hsub : 𝒰 ⊆ 𝒱) : IsBoundedCover D 𝒰 :=
  fun U hU ↦ h U (hsub hU)

/-- Inserting `∅` into a cover preserves `IsBoundedCover D`. -/
theorem IsBoundedCover.insert_empty {D : ℝ} {𝒰 : Set (Set X)} (h : IsBoundedCover D 𝒰) :
    IsBoundedCover D (insert ∅ 𝒰) := by
  rintro U (rfl | hU) x hx
  · exact hx.elim
  · exact h U hU x hx

/-- The union of two `D`-bounded covers is `D`-bounded. -/
theorem IsBoundedCover.union {D : ℝ} {𝒰 𝒱 : Set (Set X)} (h𝒰 : IsBoundedCover D 𝒰)
    (h𝒱 : IsBoundedCover D 𝒱) : IsBoundedCover D (𝒰 ∪ 𝒱) := by
  rintro U (hU | hU)
  · exact h𝒰 U hU
  · exact h𝒱 U hU

/-- Characterization of `IsBoundedCover D` on a `Set.range`-indexed family. -/
theorem isBoundedCover_range {ι : Type*} {D : ℝ} {U : ι → Set X} :
    IsBoundedCover D (Set.range U) ↔ ∀ i : ι, ∀ x ∈ U i, ∀ y ∈ U i, dist x y ≤ D := by
  simp [IsBoundedCover]

/-- For `0 ≤ D`, `IsBoundedCover D 𝒰` is equivalent to every `U ∈ 𝒰` being metrically bounded
with `Metric.diam U ≤ D`. -/
theorem isBoundedCover_iff_isBounded_and_diam_le {D : ℝ} (hD : 0 ≤ D) {𝒰 : Set (Set X)} :
    IsBoundedCover D 𝒰 ↔ ∀ U ∈ 𝒰, Bornology.IsBounded U ∧ Metric.diam U ≤ D :=
  ⟨fun h U hU ↦ ⟨Metric.isBounded_iff.mpr ⟨D, h U hU⟩,
      Metric.diam_le_of_forall_dist_le hD (h U hU)⟩,
    fun h U hU _ hx _ hy ↦ (Metric.dist_le_diam_of_mem (h U hU).1 hx hy).trans (h U hU).2⟩

/-- Bridge between `CoarseSpace.IsUniformlyBoundedFamily` on `CoarseSpace.ofPseudoMetricSpace X`
and `Metric.IsBoundedCover`. -/
theorem exists_isBoundedCover_iff_isUniformlyBoundedFamily {𝒰 : Set (Set X)} :
    @CoarseSpace.IsUniformlyBoundedFamily X 𝒰 (CoarseSpace.ofPseudoMetricSpace X) Subtype.val ↔
      ∃ D : ℝ, 0 ≤ D ∧ IsBoundedCover D 𝒰 := by
  rw [@CoarseSpace.isUniformlyBoundedFamily_iff X 𝒰 (CoarseSpace.ofPseudoMetricSpace X),
    CoarseSpace.isControlled_ofPseudoMetricSpace_iff]
  refine ⟨fun ⟨D, hD, h⟩ ↦ ⟨D, hD, fun U hU x hx y hy ↦
      h (x, y) (mem_iUnion.mpr ⟨⟨U, hU⟩, hx, hy⟩)⟩,
    fun ⟨D, hD, h⟩ ↦ ⟨D, hD, fun p hp ↦ ?_⟩⟩
  rcases mem_iUnion.mp hp with ⟨⟨U, hU⟩, hx, hy⟩
  exact h U hU p.1 hx p.2 hy

/-- A family `𝒰 : Set (Set X)` has **`r`-multiplicity at most `m`** if every closed ball
`Metric.closedBall x r` meets at most `m` members of `𝒰` (measured by `Set.encard`). -/
def HasScaleMultiplicityLE (r : ℝ) (m : ℕ) (𝒰 : Set (Set X)) : Prop :=
  ∀ x : X, {U ∈ 𝒰 | (Metric.closedBall x r ∩ U).Nonempty}.encard ≤ m

theorem hasScaleMultiplicityLE_def (r : ℝ) (m : ℕ) (𝒰 : Set (Set X)) :
    HasScaleMultiplicityLE r m 𝒰 ↔
      ∀ x : X, {U ∈ 𝒰 | (Metric.closedBall x r ∩ U).Nonempty}.encard ≤ m := .rfl

/-- `HasScaleMultiplicityLE r m 𝒰` holds iff at every `x : X`, the active set of members meeting
`Metric.closedBall x r` is finite and has `Set.ncard` at most `m`. -/
theorem hasScaleMultiplicityLE_iff_finite_ncard_le {r : ℝ} {m : ℕ} {𝒰 : Set (Set X)} :
    HasScaleMultiplicityLE r m 𝒰 ↔
      ∀ x : X, {U ∈ 𝒰 | (Metric.closedBall x r ∩ U).Nonempty}.Finite ∧
        {U ∈ 𝒰 | (Metric.closedBall x r ∩ U).Nonempty}.ncard ≤ m := by
  simp_rw [hasScaleMultiplicityLE_def, Set.encard_le_coe_iff_finite_ncard_le]

/-- Monotonicity of `HasScaleMultiplicityLE` in the multiplicity bound `m`. -/
theorem HasScaleMultiplicityLE.mono_nat {r : ℝ} {m₁ m₂ : ℕ} {𝒰 : Set (Set X)}
    (h : HasScaleMultiplicityLE r m₁ 𝒰) (hm : m₁ ≤ m₂) : HasScaleMultiplicityLE r m₂ 𝒰 :=
  fun x ↦ (h x).trans (Nat.cast_le.mpr hm)

/-- Antitonicity of `HasScaleMultiplicityLE` in the radius `r`. -/
theorem HasScaleMultiplicityLE.anti_radius {r₁ r₂ : ℝ} {m : ℕ} {𝒰 : Set (Set X)}
    (h : HasScaleMultiplicityLE r₂ m 𝒰) (hr : r₁ ≤ r₂) : HasScaleMultiplicityLE r₁ m 𝒰 :=
  fun x ↦ (Set.encard_mono
    (show {U ∈ 𝒰 | (Metric.closedBall x r₁ ∩ U).Nonempty} ⊆
        {U ∈ 𝒰 | (Metric.closedBall x r₂ ∩ U).Nonempty} from
      fun _ ⟨hU, hne⟩ ↦
        ⟨hU, hne.mono (inter_subset_inter_left _ (Metric.closedBall_subset_closedBall hr))⟩)).trans
    (h x)

/-- Passing to a subfamily preserves `HasScaleMultiplicityLE`. -/
theorem HasScaleMultiplicityLE.subset {r : ℝ} {m : ℕ} {𝒰 𝒱 : Set (Set X)}
    (h : HasScaleMultiplicityLE r m 𝒱) (hsub : 𝒰 ⊆ 𝒱) : HasScaleMultiplicityLE r m 𝒰 :=
  fun x ↦ (Set.encard_mono
    (show {U ∈ 𝒰 | (Metric.closedBall x r ∩ U).Nonempty} ⊆
        {U ∈ 𝒱 | (Metric.closedBall x r ∩ U).Nonempty} from
      fun _ hU ↦ ⟨hsub hU.1, hU.2⟩)).trans (h x)

/-- For `0 ≤ r`, `HasScaleMultiplicityLE r m 𝒰` implies `HasPointMultiplicityLE m 𝒰`. -/
theorem HasScaleMultiplicityLE.hasPointMultiplicityLE {r : ℝ} {m : ℕ} {𝒰 : Set (Set X)}
    (h : HasScaleMultiplicityLE r m 𝒰) (hr : 0 ≤ r) : HasPointMultiplicityLE m 𝒰 :=
  fun x ↦ (Set.encard_mono
    (show {U ∈ 𝒰 | x ∈ U} ⊆ {U ∈ 𝒰 | (Metric.closedBall x r ∩ U).Nonempty} from
      fun _ ⟨hU, hx⟩ ↦ ⟨hU, ⟨x, Metric.mem_closedBall_self hr, hx⟩⟩)).trans (h x)

/-- Exact equivalence between `Metric.HasScaleMultiplicityLE r m 𝒰` and
`CoarseSpace.HasCoarseMultiplicityLE {p | dist p.1 p.2 ≤ r} m Subtype.val`. -/
theorem hasScaleMultiplicityLE_iff_hasCoarseMultiplicityLE {r : ℝ} {m : ℕ} {𝒰 : Set (Set X)} :
    HasScaleMultiplicityLE r m 𝒰 ↔
      CoarseSpace.HasCoarseMultiplicityLE {p : X × X | dist p.1 p.2 ≤ r} m
        (Subtype.val : 𝒰 → Set X) := by
  let E : SetRel X X := {p : X × X | dist p.1 p.2 ≤ r}
  have himg : ∀ x : X, E.image {x} = Metric.closedBall x r := by
    intro x
    ext y
    simp [E, SetRel.mem_image, Metric.mem_closedBall, dist_comm]
  have heq : ∀ x : X,
      (Subtype.val : 𝒰 → Set X) '' {U : 𝒰 | (E.image {x} ∩ (U : Set X)).Nonempty} =
        {U ∈ 𝒰 | (Metric.closedBall x r ∩ U).Nonempty} := by
    intro x
    ext U
    simp only [himg x, mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right,
      exists_prop]
  rw [hasScaleMultiplicityLE_def, CoarseSpace.hasCoarseMultiplicityLE_def]
  refine forall_congr' fun x ↦ ?_
  rw [← heq x, Subtype.val_injective.encard_image]

/-- Closed-ball `r`-multiplicity bounds open-ball `r`-multiplicity. -/
theorem HasScaleMultiplicityLE.encard_inter_ball_le {r : ℝ} {m : ℕ} {𝒰 : Set (Set X)}
    (h : HasScaleMultiplicityLE r m 𝒰) (x : X) :
    {U ∈ 𝒰 | (Metric.ball x r ∩ U).Nonempty}.encard ≤ m :=
  (Set.encard_mono
    (show {U ∈ 𝒰 | (Metric.ball x r ∩ U).Nonempty} ⊆
        {U ∈ 𝒰 | (Metric.closedBall x r ∩ U).Nonempty} from
      fun _ ⟨hU, hne⟩ ↦
        ⟨hU, hne.mono (inter_subset_inter_left _ Metric.ball_subset_closedBall)⟩)).trans (h x)

/-- Open-ball `r'`-multiplicity for `r < r'` implies closed-ball `r`-multiplicity. -/
theorem hasScaleMultiplicityLE_of_forall_encard_inter_ball_le {r r' : ℝ} {m : ℕ}
    {𝒰 : Set (Set X)} (hr : r < r')
    (h : ∀ x : X, {U ∈ 𝒰 | (Metric.ball x r' ∩ U).Nonempty}.encard ≤ m) :
    HasScaleMultiplicityLE r m 𝒰 := fun x ↦
  (Set.encard_mono
    (show {U ∈ 𝒰 | (Metric.closedBall x r ∩ U).Nonempty} ⊆
        {U ∈ 𝒰 | (Metric.ball x r' ∩ U).Nonempty} from
      fun _ ⟨hU, hne⟩ ↦
        ⟨hU, hne.mono (inter_subset_inter_left _ (Metric.closedBall_subset_ball hr))⟩)).trans (h x)

/-- Deduplicating an indexed family `U : ι → Set X` to `Set.range U` preserves scale multiplicity
bounds. -/
theorem hasScaleMultiplicityLE_range_of_indexed {ι : Type*} {r : ℝ} {m : ℕ} {U : ι → Set X}
    (h : ∀ x : X, {i : ι | (Metric.closedBall x r ∩ U i).Nonempty}.encard ≤ m) :
    HasScaleMultiplicityLE r m (Set.range U) := fun x ↦ by
  have hsub : {V ∈ Set.range U | (Metric.closedBall x r ∩ V).Nonempty} ⊆
      U '' {i : ι | (Metric.closedBall x r ∩ U i).Nonempty} := by
    rintro _ ⟨⟨i, rfl⟩, hne⟩
    exact ⟨i, hne, rfl⟩
  exact (Set.encard_mono hsub).trans ((Set.encard_image_le U _).trans (h x))

/-- A family `𝒰 : Set (Set X)` has **Lebesgue number at least `r`** if every nonempty subset
`B ⊆ X` with pairwise distances at most `r` is contained in some member `U ∈ 𝒰`. -/
def HasLebesgueNumberGE (r : ℝ) (𝒰 : Set (Set X)) : Prop :=
  ∀ B : Set X, B.Nonempty → (∀ x ∈ B, ∀ y ∈ B, dist x y ≤ r) → ∃ U ∈ 𝒰, B ⊆ U

theorem hasLebesgueNumberGE_def (r : ℝ) (𝒰 : Set (Set X)) :
    HasLebesgueNumberGE r 𝒰 ↔
      ∀ B : Set X, B.Nonempty → (∀ x ∈ B, ∀ y ∈ B, dist x y ≤ r) → ∃ U ∈ 𝒰, B ⊆ U := .rfl

/-- Antitonicity of `HasLebesgueNumberGE` in the Lebesgue number `r`. -/
theorem HasLebesgueNumberGE.anti_radius {r₁ r₂ : ℝ} {𝒰 : Set (Set X)}
    (h : HasLebesgueNumberGE r₂ 𝒰) (hr : r₁ ≤ r₂) : HasLebesgueNumberGE r₁ 𝒰 :=
  fun B hne hB ↦ h B hne fun x hx y hy ↦ (hB x hx y hy).trans hr

/-- Enlarging a cover preserves `HasLebesgueNumberGE`. -/
theorem HasLebesgueNumberGE.mono_cover {r : ℝ} {𝒰 𝒱 : Set (Set X)}
    (h : HasLebesgueNumberGE r 𝒰) (hsub : 𝒰 ⊆ 𝒱) : HasLebesgueNumberGE r 𝒱 :=
  fun B hne hB ↦ let ⟨U, hU, hBU⟩ := h B hne hB; ⟨U, hsub hU, hBU⟩

/-- If every closed ball `Metric.closedBall x r` is contained in some member of `𝒰`, then `𝒰` has
Lebesgue number at least `r`. -/
theorem hasLebesgueNumberGE_of_forall_closedBall {r : ℝ} {𝒰 : Set (Set X)}
    (h : ∀ x : X, ∃ U ∈ 𝒰, Metric.closedBall x r ⊆ U) : HasLebesgueNumberGE r 𝒰 := by
  rintro B ⟨x₀, hx₀⟩ hB
  obtain ⟨U, hU, hball⟩ := h x₀
  exact ⟨U, hU, fun y hy ↦ hball (Metric.mem_closedBall.mpr (hB y hy x₀ hx₀))⟩

/-- If `𝒰` has Lebesgue number at least `2 * r` with `0 ≤ r`, then every closed ball
`Metric.closedBall x r` is contained in some member of `𝒰`. -/
theorem forall_closedBall_of_hasLebesgueNumberGE {r : ℝ} {𝒰 : Set (Set X)}
    (h : HasLebesgueNumberGE (2 * r) 𝒰) (hr : 0 ≤ r) (x : X) :
    ∃ U ∈ 𝒰, Metric.closedBall x r ⊆ U := by
  refine h (Metric.closedBall x r) ⟨x, Metric.mem_closedBall_self hr⟩ fun y hy z hz ↦ ?_
  calc dist y z ≤ dist y x + dist x z := dist_triangle y x z
    _ = dist y x + dist z x := by rw [dist_comm x z]
    _ ≤ r + r := add_le_add (Metric.mem_closedBall.mp hy) (Metric.mem_closedBall.mp hz)
    _ = 2 * r := (two_mul r).symm

/-- A cover with nonnegative Lebesgue number `r ≥ 0` covers `X`. -/
theorem HasLebesgueNumberGE.isCoverFamily {r : ℝ} {𝒰 : Set (Set X)}
    (h : HasLebesgueNumberGE r 𝒰) (hr : 0 ≤ r) : IsCoverFamily 𝒰 := fun x ↦ by
  obtain ⟨U, hU, hsub⟩ := h {x} (singleton_nonempty x) (by simp [hr])
  exact ⟨U, hU, hsub (mem_singleton x)⟩

/-- A family `𝒰 : Set (Set X)` is **`r`-disjoint** if distinct members `U, V ∈ 𝒰` satisfy
`r < dist x y` for all `x ∈ U` and `y ∈ V`. -/
def IsScaleDisjointFamily (r : ℝ) (𝒰 : Set (Set X)) : Prop :=
  𝒰.Pairwise fun U V ↦ ∀ x ∈ U, ∀ y ∈ V, r < dist x y

theorem isScaleDisjointFamily_def (r : ℝ) (𝒰 : Set (Set X)) :
    IsScaleDisjointFamily r 𝒰 ↔
      𝒰.Pairwise fun U V ↦ ∀ x ∈ U, ∀ y ∈ V, r < dist x y := .rfl

/-- Pointwise characterization of `IsScaleDisjointFamily`. -/
theorem isScaleDisjointFamily_iff {r : ℝ} {𝒰 : Set (Set X)} :
    IsScaleDisjointFamily r 𝒰 ↔
      ∀ ⦃U V : Set X⦄, U ∈ 𝒰 → V ∈ 𝒰 → U ≠ V → ∀ x ∈ U, ∀ y ∈ V, r < dist x y :=
  ⟨fun h _ _ hU hV hne ↦ h hU hV hne, fun h _ hU _ hV hne ↦ h hU hV hne⟩

/-- Antitonicity of `IsScaleDisjointFamily` in the separation scale `r`. -/
theorem IsScaleDisjointFamily.anti_radius {r₁ r₂ : ℝ} {𝒰 : Set (Set X)}
    (h : IsScaleDisjointFamily r₂ 𝒰) (hr : r₁ ≤ r₂) : IsScaleDisjointFamily r₁ 𝒰 :=
  fun _ hU _ hV hne x hx y hy ↦ lt_of_le_of_lt hr (h hU hV hne x hx y hy)

/-- Passing to a subfamily preserves `IsScaleDisjointFamily`. -/
theorem IsScaleDisjointFamily.subset {r : ℝ} {𝒰 𝒱 : Set (Set X)}
    (h : IsScaleDisjointFamily r 𝒱) (hsub : 𝒰 ⊆ 𝒱) : IsScaleDisjointFamily r 𝒰 :=
  h.mono hsub

/-- Under `IsScaleDisjointFamily r 𝒰`, two members containing points at distance `≤ r` coincide. -/
theorem IsScaleDisjointFamily.eq_of_dist_le {r : ℝ} {𝒰 : Set (Set X)}
    (h : IsScaleDisjointFamily r 𝒰) {U V : Set X} (hU : U ∈ 𝒰) (hV : V ∈ 𝒰)
    {x y : X} (hx : x ∈ U) (hy : y ∈ V) (hxy : dist x y ≤ r) : U = V := by
  by_contra hne
  exact (h hU hV hne x hx y hy).not_ge hxy

/-- Exact equivalence between `Metric.IsScaleDisjointFamily r 𝒰` and
`CoarseSpace.IsScaleDisjoint {p | dist p.1 p.2 ≤ r} Subtype.val`. -/
theorem isScaleDisjointFamily_iff_isScaleDisjoint {r : ℝ} {𝒰 : Set (Set X)} :
    IsScaleDisjointFamily r 𝒰 ↔
      CoarseSpace.IsScaleDisjoint {p : X × X | dist p.1 p.2 ≤ r}
        (Subtype.val : 𝒰 → Set X) := by
  rw [CoarseSpace.isScaleDisjoint_iff, isScaleDisjointFamily_iff]
  constructor
  · rintro h ⟨U, hU⟩ ⟨V, hV⟩ x y hne hx hy hxy
    exact (h hU hV (fun hUV ↦ hne (Subtype.ext hUV)) x hx y hy).not_ge hxy
  · intro h U V hU hV hne x hx y hy
    exact lt_of_not_ge (h (i := ⟨U, hU⟩) (j := ⟨V, hV⟩) (fun h' ↦ hne (congrArg Subtype.val h'))
      hx hy)

/-- Deduplicating an indexed family `U : ι → Set X` to `Set.range U` preserves `r`-disjointness. -/
theorem isScaleDisjointFamily_range_of_indexed {ι : Type*} {r : ℝ} {U : ι → Set X}
    (h : Pairwise fun i j ↦ ∀ x ∈ U i, ∀ y ∈ U j, r < dist x y) :
    IsScaleDisjointFamily r (Set.range U) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne x hx y hy
  exact h (fun hij ↦ hne (congrArg U hij)) x hx y hy

/-- An **`(n + 1)`-metric coloring at scale `r` and diameter `D`** is a family
`𝒰 : Fin (n + 1) → Set (Set X)` of `n + 1` color classes such that each color class is uniformly
`D`-bounded and `r`-disjoint, and the union of all color classes covers `X`. -/
def HasMetricColoring (r D : ℝ) (n : ℕ) (𝒰 : Fin (n + 1) → Set (Set X)) : Prop :=
  (∀ i, IsBoundedCover D (𝒰 i)) ∧ (∀ i, IsScaleDisjointFamily r (𝒰 i)) ∧
    IsCoverFamily (⋃ i, 𝒰 i)

theorem hasMetricColoring_def (r D : ℝ) (n : ℕ) (𝒰 : Fin (n + 1) → Set (Set X)) :
    HasMetricColoring r D n 𝒰 ↔
      (∀ i, IsBoundedCover D (𝒰 i)) ∧ (∀ i, IsScaleDisjointFamily r (𝒰 i)) ∧
        IsCoverFamily (⋃ i, 𝒰 i) := .rfl

/-- Antitonicity of `HasMetricColoring` in the separation scale `r`. -/
theorem HasMetricColoring.anti_radius {r₁ r₂ D : ℝ} {n : ℕ} {𝒰 : Fin (n + 1) → Set (Set X)}
    (h : HasMetricColoring r₂ D n 𝒰) (hr : r₁ ≤ r₂) : HasMetricColoring r₁ D n 𝒰 :=
  ⟨h.1, fun i ↦ (h.2.1 i).anti_radius hr, h.2.2⟩

/-- Monotonicity of `HasMetricColoring` in the diameter bound `D`. -/
theorem HasMetricColoring.mono_bound {r D₁ D₂ : ℝ} {n : ℕ} {𝒰 : Fin (n + 1) → Set (Set X)}
    (h : HasMetricColoring r D₁ n 𝒰) (hD : D₁ ≤ D₂) : HasMetricColoring r D₂ n 𝒰 :=
  ⟨fun i ↦ (h.1 i).mono_bound hD, h.2.1, h.2.2⟩

/-- The union of all color classes in a metric coloring is uniformly `D`-bounded. -/
theorem HasMetricColoring.isBoundedCover_iUnion {r D : ℝ} {n : ℕ} {𝒰 : Fin (n + 1) → Set (Set X)}
    (h : HasMetricColoring r D n 𝒰) : IsBoundedCover D (⋃ i, 𝒰 i) := by
  rintro U hU
  rcases mem_iUnion.mp hU with ⟨i, hi⟩
  exact h.1 i U hi

/-- A metric coloring at scale `2 * r` has `r`-multiplicity at most `n + 1` on its union. -/
theorem HasMetricColoring.hasScaleMultiplicityLE_iUnion {r D : ℝ} {n : ℕ}
    {𝒰 : Fin (n + 1) → Set (Set X)} (h : HasMetricColoring (2 * r) D n 𝒰) :
    HasScaleMultiplicityLE r (n + 1) (⋃ i, 𝒰 i) := fun x ↦ by
  let S : Fin (n + 1) → Set (Set X) :=
    fun i ↦ {U ∈ 𝒰 i | (Metric.closedBall x r ∩ U).Nonempty}
  have hS_le : ∀ i : Fin (n + 1), (S i).encard ≤ 1 := fun i ↦
    Set.encard_le_one_iff.mpr fun U V ⟨hU, y₁, hy₁B, hy₁U⟩ ⟨hV, y₂, hy₂B, hy₂V⟩ ↦
      (h.2.1 i).eq_of_dist_le hU hV hy₁U hy₂V <| by
        calc dist y₁ y₂ ≤ dist y₁ x + dist x y₂ := dist_triangle y₁ x y₂
          _ = dist y₁ x + dist y₂ x := by rw [dist_comm x y₂]
          _ ≤ r + r := add_le_add (Metric.mem_closedBall.mp hy₁B) (Metric.mem_closedBall.mp hy₂B)
          _ = 2 * r := (two_mul r).symm
  have hsub : {U ∈ ⋃ i, 𝒰 i | (Metric.closedBall x r ∩ U).Nonempty} ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin (n + 1))), S i := by
    rintro U ⟨hU, hne⟩
    rcases mem_iUnion.mp hU with ⟨i, hi⟩
    exact mem_biUnion (Finset.mem_univ i) ⟨hi, hne⟩
  calc {U ∈ ⋃ i, 𝒰 i | (Metric.closedBall x r ∩ U).Nonempty}.encard
      ≤ (⋃ i ∈ (Finset.univ : Finset (Fin (n + 1))), S i).encard := Set.encard_mono hsub
    _ ≤ ∑ i : Fin (n + 1), (S i).encard := encard_biUnion_finset_le Finset.univ S
    _ ≤ ∑ _i : Fin (n + 1), (1 : ENat) := Finset.sum_le_sum fun i _ ↦ hS_le i
    _ = ((n + 1 : ℕ) : ENat) := by simp

/-- A metric coloring with `0 ≤ D` induces a `CoarseSpace.HasScaleColoring` on
`CoarseSpace.ofPseudoMetricSpace X` at scale `{p | dist p.1 p.2 ≤ r}`. -/
theorem HasMetricColoring.hasScaleColoring {r D : ℝ} {n : ℕ} {𝒰 : Fin (n + 1) → Set (Set X)}
    (h : HasMetricColoring r D n 𝒰) (hD : 0 ≤ D) :
    @CoarseSpace.HasScaleColoring X (CoarseSpace.ofPseudoMetricSpace X)
      {p : X × X | dist p.1 p.2 ≤ r} n Set.univ := by
  refine ⟨𝒰,
    fun i ↦ exists_isBoundedCover_iff_isUniformlyBoundedFamily.mpr ⟨D, hD, h.1 i⟩,
    fun i ↦ isScaleDisjointFamily_iff_isScaleDisjoint.mp (h.2.1 i), ?_⟩
  intro x _
  obtain ⟨U, hU, hx⟩ := h.2.2 x
  rcases mem_iUnion.mp hU with ⟨i, hi⟩
  exact mem_iUnion₂.mpr ⟨i, ⟨U, hi⟩, hx⟩

/-- The **closed `s`-thickening** of a subset `U ⊆ X`: the set of points at distance at most `s`
from some point of `U`. -/
def thicken (s : ℝ) (U : Set X) : Set X :=
  {x : X | ∃ u ∈ U, dist x u ≤ s}

theorem thicken_def (s : ℝ) (U : Set X) :
    thicken s U = {x : X | ∃ u ∈ U, dist x u ≤ s} := rfl

@[simp, grind =] theorem mem_thicken {s : ℝ} {U : Set X} {x : X} :
    x ∈ thicken s U ↔ ∃ u ∈ U, dist x u ≤ s := .rfl

@[simp] theorem thicken_empty (s : ℝ) : thicken s (∅ : Set X) = ∅ := by
  ext x; simp

/-- For `0 ≤ s`, every set is contained in its `s`-thickening. -/
theorem subset_thicken {s : ℝ} (hs : 0 ≤ s) (U : Set X) : U ⊆ thicken s U :=
  fun x hx ↦ ⟨x, hx, by simpa using hs⟩

/-- Monotonicity of `thicken` in the thickening radius `s`. -/
theorem thicken_mono_radius {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (U : Set X) :
    thicken s₁ U ⊆ thicken s₂ U :=
  fun _ ⟨u, hu, hdu⟩ ↦ ⟨u, hu, hdu.trans hs⟩

/-- Monotonicity of `thicken` in the set `U`. -/
theorem thicken_mono_set {s : ℝ} {U V : Set X} (h : U ⊆ V) :
    thicken s U ⊆ thicken s V :=
  fun _ ⟨u, hu, hdu⟩ ↦ ⟨u, h hu, hdu⟩

/-- If `u ∈ U`, then `Metric.closedBall u s` is contained in `thicken s U`. -/
theorem closedBall_subset_thicken {s : ℝ} {U : Set X} {u : X} (hu : u ∈ U) :
    Metric.closedBall u s ⊆ thicken s U :=
  fun _ hx ↦ ⟨u, hu, Metric.mem_closedBall.mp hx⟩

/-- Thickening a `D`-bounded cover by `s` yields a `(D + 2 * s)`-bounded cover. -/
theorem isBoundedCover_image_thicken {D s : ℝ} {𝒲 : Set (Set X)} (h : IsBoundedCover D 𝒲) :
    IsBoundedCover (D + 2 * s) (thicken s '' 𝒲) := by
  rintro _ ⟨W, hW, rfl⟩ x ⟨u, hu, hxu⟩ y ⟨v, hv, hyv⟩
  calc dist x y ≤ dist x u + dist u v + dist v y := dist_triangle4 x u v y
    _ = dist x u + dist u v + dist y v := by rw [dist_comm v y]
    _ ≤ s + D + s := add_le_add (add_le_add hxu (h W hW u hu v hv)) hyv
    _ = D + 2 * s := by ring

/-- Thickening a cover family by `s` produces a cover with Lebesgue number at least `s`. -/
theorem hasLebesgueNumberGE_image_thicken {s : ℝ} {𝒲 : Set (Set X)} (h : IsCoverFamily 𝒲) :
    HasLebesgueNumberGE s (thicken s '' 𝒲) :=
  hasLebesgueNumberGE_of_forall_closedBall fun x ↦
    let ⟨W, hW, hx⟩ := h x
    ⟨thicken s W, mem_image_of_mem _ hW, closedBall_subset_thicken hx⟩

/-- Thickening a cover of `(r + s)`-multiplicity at most `m` by `s` yields a cover of
`r`-multiplicity at most `m`. -/
theorem hasScaleMultiplicityLE_image_thicken {r s : ℝ} {m : ℕ} {𝒲 : Set (Set X)}
    (h : HasScaleMultiplicityLE (r + s) m 𝒲) :
    HasScaleMultiplicityLE r m (thicken s '' 𝒲) := fun x ↦ by
  have hsub : {U ∈ thicken s '' 𝒲 | (Metric.closedBall x r ∩ U).Nonempty} ⊆
      thicken s '' {W ∈ 𝒲 | (Metric.closedBall x (r + s) ∩ W).Nonempty} := by
    rintro _ ⟨⟨W, hW, rfl⟩, y, hyB, w, hw, hyw⟩
    refine ⟨W, ⟨hW, w, ?_, hw⟩, rfl⟩
    rw [Metric.mem_closedBall] at hyB ⊢
    calc dist w x ≤ dist w y + dist y x := dist_triangle w y x
      _ = dist y w + dist y x := by rw [dist_comm w y]
      _ ≤ s + r := add_le_add hyw hyB
      _ = r + s := add_comm s r
  exact (Set.encard_mono hsub).trans ((Set.encard_image_le (thicken s) _).trans (h x))

/-- Thickening a cover of `s`-multiplicity at most `m` by `s` yields a cover of point multiplicity
at most `m`. -/
theorem hasPointMultiplicityLE_image_thicken {s : ℝ} {m : ℕ} {𝒲 : Set (Set X)}
    (h : HasScaleMultiplicityLE s m 𝒲) :
    HasPointMultiplicityLE m (thicken s '' 𝒲) :=
  (hasScaleMultiplicityLE_image_thicken (r := 0) (s := s) (by simpa using h)).hasPointMultiplicityLE
    le_rfl

end MetricCoverPredicates

section LinearColoring

variable {X : Type*} [PseudoMetricSpace X]

private noncomputable def coverDepth (L : ℝ) (W : Set X) (x : X) : ℝ := by
  classical exact if Wᶜ.Nonempty then min L (Metric.infDist x Wᶜ) else L

private lemma mem_of_coverDepth_pos {L : ℝ} (hL : 0 ≤ L) {W : Set X} {x : X}
    (hpos : 0 < coverDepth L W x) : x ∈ W := by
  classical
  by_contra hx
  have hx' : x ∈ Wᶜ := hx
  have hne : Wᶜ.Nonempty := ⟨x, hx'⟩
  have hzero : coverDepth L W x = 0 := by
    simp [coverDepth, hne, Metric.infDist_zero_of_mem hx', hL]
  linarith

private lemma coverDepth_eq_of_closedBall_subset {L : ℝ} {W : Set X} {x : X}
    (hball : Metric.closedBall x L ⊆ W) : coverDepth L W x = L := by
  classical
  unfold coverDepth
  split_ifs with hne
  · apply min_eq_left
    rw [Metric.le_infDist hne]
    intro y hy
    by_contra hlt
    exact hy (hball (Metric.mem_closedBall.mpr (by rw [dist_comm]; exact le_of_not_ge hlt)))
  · rfl

private lemma coverDepth_le_add_dist {L : ℝ} (W : Set X) (x y : X) :
    coverDepth L W x ≤ coverDepth L W y + dist x y := by
  classical
  unfold coverDepth
  split_ifs
  · rw [← min_add_add_right]
    exact le_min ((min_le_left _ _).trans (le_add_of_nonneg_right dist_nonneg))
      ((min_le_right _ _).trans Metric.infDist_le_infDist_add_dist)
  · exact le_add_of_nonneg_right dist_nonneg

private lemma exists_gap_index {δ : ℝ} {n : ℕ} {𝒲 : Set (Set X)} {x : X}
    (hδ : 0 < δ) (hMult : HasPointMultiplicityLE (n + 1) 𝒲)
    (hball : ∃ W₀ ∈ 𝒲, Metric.closedBall x ((n + 1 : ℝ) * δ) ⊆ W₀) :
    ∃ j : Fin (n + 1), ∀ W ∈ 𝒲,
      coverDepth ((n + 1 : ℝ) * δ) W x ≤ (j : ℝ) * δ ∨
        ((j.val + 1 : ℕ) : ℝ) * δ ≤ coverDepth ((n + 1 : ℝ) * δ) W x := by
  classical
  set L : ℝ := (n + 1 : ℝ) * δ
  have hL : 0 < L := by positivity
  obtain ⟨W₀, hW₀, hW₀ball⟩ := hball
  let A : Set (Set X) := {W ∈ 𝒲 | x ∈ W}
  obtain ⟨hAfin, hAcard⟩ := (hasPointMultiplicityLE_iff_finite_ncard_le.mp hMult) x
  have hAcard' : A.ncard ≤ n + 1 := hAcard
  let B : Set (Set X) := {W ∈ 𝒲 | 0 < coverDepth L W x ∧ coverDepth L W x < L}
  have hBsubA : B ⊆ A := fun W ⟨hW, hpos, _⟩ ↦ ⟨hW, mem_of_coverDepth_pos hL.le hpos⟩
  have hBfin : B.Finite := hAfin.subset hBsubA
  have hW₀A : W₀ ∈ A := ⟨hW₀, hW₀ball (Metric.mem_closedBall_self hL.le)⟩
  have hW₀notB : W₀ ∉ B := fun ⟨_, _, hlt⟩ ↦
    hlt.ne (coverDepth_eq_of_closedBall_subset hW₀ball)
  have hBcard : B.ncard ≤ n := by
    have hins : insert W₀ B ⊆ A := Set.insert_subset hW₀A hBsubA
    have hle := Set.ncard_le_ncard hins hAfin
    rw [Set.ncard_insert_of_notMem hW₀notB hBfin] at hle
    omega
  let hit : Set (Fin (n + 1)) :=
    {j | ∃ W ∈ B, (j : ℝ) * δ < coverDepth L W x ∧ coverDepth L W x < ((j.val + 1 : ℕ) : ℝ) * δ}
  have hnot_univ : hit ≠ Set.univ := by
    intro huniv
    have hf : ∀ j : Fin (n + 1),
        ∃ W ∈ B, (j : ℝ) * δ < coverDepth L W x ∧
          coverDepth L W x < ((j.val + 1 : ℕ) : ℝ) * δ := fun j ↦ by
      have hj : j ∈ hit := huniv.symm ▸ mem_univ j
      exact hj
    choose f hfB hf₁ hf₂ using hf
    have hinj : Function.Injective f := by
      have hlt_absurd : ∀ {a b : Fin (n + 1)}, f a = f b → a.val < b.val → False := by
        intro a b hab hlt
        have hle : ((a.val + 1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hlt
        have h1 : coverDepth L (f a) x < (b : ℝ) * δ :=
          (hf₂ a).trans_le (mul_le_mul_of_nonneg_right hle hδ.le)
        have h2 : (b : ℝ) * δ < coverDepth L (f a) x := hab ▸ hf₁ b
        linarith
      intro j₁ j₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hlt_absurd heq hlt
      · exact hlt_absurd heq.symm hgt
    have hsub : Set.range f ⊆ B := by rintro _ ⟨j, rfl⟩; exact hfB j
    have hcard : n + 1 ≤ B.ncard := by
      have h1 : (Set.range f).ncard = n + 1 := by
        rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
          Nat.card_eq_fintype_card, Fintype.card_fin]
      exact h1 ▸ Set.ncard_le_ncard hsub hBfin
    omega
  obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), j ∉ hit := by
    by_contra hall
    push Not at hall
    exact hnot_univ (Set.eq_univ_iff_forall.mpr hall)
  refine ⟨j, fun W hW ↦ ?_⟩
  by_cases hpos : 0 < coverDepth L W x
  · by_cases hlt : coverDepth L W x < L
    · have hnot : ¬ ((j : ℝ) * δ < coverDepth L W x ∧
          coverDepth L W x < ((j.val + 1 : ℕ) : ℝ) * δ) := fun hpair ↦
        hj ⟨W, ⟨hW, hpos, hlt⟩, hpair⟩
      rcases le_or_gt (coverDepth L W x) ((j : ℝ) * δ) with hle | hgt
      · exact Or.inl hle
      · exact Or.inr (le_of_not_gt fun hlt' ↦ hnot ⟨hgt, hlt'⟩)
    · refine Or.inr ?_
      have hjle : ((j.val + 1 : ℕ) : ℝ) ≤ (n + 1 : ℝ) := by
        have : j.val + 1 ≤ n + 1 := j.isLt
        exact_mod_cast this
      exact (mul_le_mul_of_nonneg_right hjle hδ.le).trans (le_of_not_gt hlt)
  · exact Or.inl ((le_of_not_gt hpos).trans (mul_nonneg (Nat.cast_nonneg j.val) hδ.le))

/-- **Fundamental Linear Coloring Theorem**: any uniformly `D`-bounded cover `𝒲` of point
multiplicity at most `n + 1` and Lebesgue number at least `4 * (n + 1) * r` (`r > 0`) admits an
`(n + 1)`-metric coloring at scale `r` with the exact same diameter bound `D`. -/
theorem exists_metricColoring_of_lebesgue_pointMultiplicity {r D : ℝ} {n : ℕ} {𝒲 : Set (Set X)}
    (hr : 0 < r) (hBdd : IsBoundedCover D 𝒲) (hMult : HasPointMultiplicityLE (n + 1) 𝒲)
    (hLeb : HasLebesgueNumberGE (4 * (n + 1 : ℝ) * r) 𝒲) :
    ∃ 𝒰 : Fin (n + 1) → Set (Set X), HasMetricColoring r D n 𝒰 := by
  classical
  set δ : ℝ := 2 * r
  have hδ : 0 < δ := by positivity
  set L : ℝ := (n + 1 : ℝ) * δ
  have hL : 0 < L := by positivity
  have h2L : 2 * L = 4 * (n + 1 : ℝ) * r := by simp [L, δ]; ring
  have hball : ∀ x : X, ∃ W ∈ 𝒲, Metric.closedBall x L ⊆ W :=
    forall_closedBall_of_hasLebesgueNumberGE (h2L.symm ▸ hLeb) hL.le
  let cell : Set (Set X) → Set X := fun S ↦
    {x : X | ∃ j : Fin (n + 1),
      (∀ W ∈ S, ((j.val + 1 : ℕ) : ℝ) * δ ≤ coverDepth L W x) ∧
      (∀ W ∈ 𝒲, W ∉ S → coverDepth L W x ≤ (j : ℝ) * δ)}
  let 𝒰 : Fin (n + 1) → Set (Set X) := fun k ↦
    {U : Set X | ∃ S : Set (Set X), S ⊆ 𝒲 ∧ S.encard = ((k.val + 1 : ℕ) : ENat) ∧ U = cell S}
  refine ⟨𝒰, ?_, ?_, ?_⟩
  · intro k U ⟨S, hSsub, hScard, hUeq⟩
    subst hUeq
    have hSne : S.Nonempty := by
      rw [← Set.encard_pos, hScard]
      exact_mod_cast Nat.succ_pos k.val
    obtain ⟨W, hWS⟩ := hSne
    intro x ⟨jx, hjx, _⟩ y ⟨jy, hjy, _⟩
    have hxW : x ∈ W := mem_of_coverDepth_pos hL.le <|
      lt_of_lt_of_le (by positivity) (hjx W hWS)
    have hyW : y ∈ W := mem_of_coverDepth_pos hL.le <|
      lt_of_lt_of_le (by positivity) (hjy W hWS)
    exact hBdd W (hSsub hWS) x hxW y hyW
  · intro k U ⟨S₁, hS₁sub, hS₁card, hUeq⟩ V ⟨S₂, hS₂sub, hS₂card, hVeq⟩ hne
    subst hUeq hVeq
    have hSne : S₁ ≠ S₂ := fun h ↦ hne (congrArg cell h)
    have hS₁fin : S₁.Finite := Set.finite_of_encard_eq_coe hS₁card
    have hS₂fin : S₂.Finite := Set.finite_of_encard_eq_coe hS₂card
    have hS₁ncard : S₁.ncard = k.val + 1 := by rw [Set.ncard_def, hS₁card]; rfl
    have hS₂ncard : S₂.ncard = k.val + 1 := by rw [Set.ncard_def, hS₂card]; rfl
    have hnot12 : ¬ S₁ ⊆ S₂ := fun hsub ↦
      hSne (Set.eq_of_subset_of_ncard_le hsub (by omega) hS₂fin)
    have hnot21 : ¬ S₂ ⊆ S₁ := fun hsub ↦
      hSne (Set.eq_of_subset_of_ncard_le hsub (by omega) hS₁fin).symm
    obtain ⟨W₁, hW₁S₁, hW₁notS₂⟩ := Set.not_subset.mp hnot12
    obtain ⟨W₂, hW₂S₂, hW₂notS₁⟩ := Set.not_subset.mp hnot21
    have hsep : ∀ {W : Set X} {a b : X} {ja jb : Fin (n + 1)}, jb.val ≤ ja.val →
        ((ja.val + 1 : ℕ) : ℝ) * δ ≤ coverDepth L W a →
        coverDepth L W b ≤ (jb : ℝ) * δ → r < dist a b := by
      intro W a b ja jb hle h1 h2
      have hjle : (jb : ℝ) ≤ (ja : ℝ) := by exact_mod_cast hle
      have h3 : coverDepth L W a ≤ coverDepth L W b + dist a b := coverDepth_le_add_dist W a b
      push_cast at h1
      nlinarith
    rintro x ⟨j₁, hj₁_in, hj₁_out⟩ y ⟨j₂, hj₂_in, hj₂_out⟩
    rcases le_or_gt j₂.val j₁.val with hle | hlt
    · exact hsep hle (hj₁_in W₁ hW₁S₁) (hj₂_out W₁ (hS₁sub hW₁S₁) hW₁notS₂)
    · rw [dist_comm]
      exact hsep hlt.le (hj₂_in W₂ hW₂S₂) (hj₁_out W₂ (hS₂sub hW₂S₂) hW₂notS₁)
  · intro x
    obtain ⟨j, hj⟩ := exists_gap_index hδ hMult (hball x)
    let S : Set (Set X) := {W ∈ 𝒲 | ((j.val + 1 : ℕ) : ℝ) * δ ≤ coverDepth L W x}
    have hSsub : S ⊆ 𝒲 := fun _ hW ↦ hW.1
    have hSsubA : S ⊆ {W ∈ 𝒲 | x ∈ W} := fun W ⟨hW, hdep⟩ ↦
      ⟨hW, mem_of_coverDepth_pos hL.le (lt_of_lt_of_le (by positivity) hdep)⟩
    obtain ⟨hAfin, hAcard⟩ := (hasPointMultiplicityLE_iff_finite_ncard_le.mp hMult) x
    have hSfin : S.Finite := hAfin.subset hSsubA
    have hSncard_le : S.ncard ≤ n + 1 := (Set.ncard_le_ncard hSsubA hAfin).trans hAcard
    obtain ⟨W₀, hW₀, hW₀ball⟩ := hball x
    have hW₀S : W₀ ∈ S := by
      refine ⟨hW₀, ?_⟩
      rw [coverDepth_eq_of_closedBall_subset hW₀ball]
      have hjle : ((j.val + 1 : ℕ) : ℝ) ≤ (n + 1 : ℝ) := by
        have : j.val + 1 ≤ n + 1 := j.isLt
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_right hjle hδ.le
    have hSpos : 0 < S.ncard := (Set.ncard_pos hSfin).mpr ⟨W₀, hW₀S⟩
    let k : Fin (n + 1) := ⟨S.ncard - 1, by omega⟩
    have hScard : S.encard = ((k.val + 1 : ℕ) : ENat) := by
      rw [hSfin.encard_eq_coe_toFinset_card, ← Set.ncard_eq_toFinset_card S hSfin]
      have hk : k.val + 1 = S.ncard := by simp [k]; omega
      rw [hk]
    refine ⟨cell S, mem_iUnion.mpr ⟨k, S, hSsub, hScard, rfl⟩, j, fun W hW ↦ hW.2,
      fun W hW hnotS ↦ ?_⟩
    rcases hj W hW with hle | hge
    · exact hle
    · exact (hnotS ⟨hW, hge⟩).elim

end LinearColoring

end Metric

namespace CoarseSpace

section BellDranishnikovTFAE

/-- **Bell–Dranishnikov five-way characterization of Gromov asymptotic dimension** on any
pseudometric space `X` equipped with `CoarseSpace.ofPseudoMetricSpace X`:
`HasAsymptoticDimLE n X` is equivalent to:
1. every uniformly bounded cover admits a uniformly bounded refinement of point multiplicity
   `≤ n + 1`,
2. existence of uniformly bounded covers of point multiplicity `≤ n + 1` and arbitrarily large
   Lebesgue number `r > 0`,
3. existence of uniformly bounded covers of `r`-multiplicity `≤ n + 1` at every scale `r > 0`,
4. existence of `(n + 1)`-metric colorings at every scale `r > 0`. -/
theorem hasAsymptoticDimLE_ofPseudoMetricSpace_tfae (n : ℕ) (X : Type*) [PseudoMetricSpace X] :
    List.TFAE [
      @HasAsymptoticDimLE n X (ofPseudoMetricSpace X),
      ∀ 𝒱 : Set (Set X), (∃ D, 0 ≤ D ∧ Metric.IsBoundedCover D 𝒱) →
        ∃ D', 0 ≤ D' ∧ ∃ 𝒰 : Set (Set X),
          Metric.IsCoverFamily 𝒰 ∧ Metric.IsBoundedCover D' 𝒰 ∧
          Metric.CoverRefines 𝒱 𝒰 ∧ Metric.HasPointMultiplicityLE (n + 1) 𝒰,
      ∀ r : ℝ, 0 < r → ∃ D : ℝ, 0 ≤ D ∧ ∃ 𝒰 : Set (Set X),
        Metric.IsBoundedCover D 𝒰 ∧ Metric.HasPointMultiplicityLE (n + 1) 𝒰 ∧
        Metric.HasLebesgueNumberGE r 𝒰,
      ∀ r : ℝ, 0 < r → ∃ D : ℝ, 0 ≤ D ∧ ∃ 𝒰 : Set (Set X),
        Metric.IsCoverFamily 𝒰 ∧ Metric.IsBoundedCover D 𝒰 ∧
        Metric.HasScaleMultiplicityLE r (n + 1) 𝒰,
      ∀ r : ℝ, 0 < r → ∃ D : ℝ, 0 ≤ D ∧ ∃ 𝒰 : Fin (n + 1) → Set (Set X),
        Metric.HasMetricColoring r D n 𝒰
    ] := by
  tfae_have 1 → 4 := by
    intro h r hr
    have hE : @IsControlled X (ofPseudoMetricSpace X) {p : X × X | dist p.1 p.2 ≤ r} :=
      isControlled_ofPseudoMetricSpace_iff.mpr ⟨r, hr.le, fun _ hp ↦ hp⟩
    obtain ⟨𝒞, hBdd, hMult, hCov⟩ := h _ hE
    obtain ⟨D, hD, hDBdd⟩ := Metric.exists_isBoundedCover_iff_isUniformlyBoundedFamily.mp hBdd
    exact ⟨D, hD, 𝒞, Metric.isCoverFamily_iff_univ_subset_iUnion.mpr hCov, hDBdd,
      Metric.hasScaleMultiplicityLE_iff_hasCoarseMultiplicityLE.mpr hMult⟩
  tfae_have 4 → 3 := by
    intro h r hr
    obtain ⟨D, hD, 𝒲, hCov, hBdd, hMult⟩ := h r hr
    exact ⟨D + 2 * r, by linarith, Metric.thicken r '' 𝒲,
      Metric.isBoundedCover_image_thicken hBdd,
      Metric.hasPointMultiplicityLE_image_thicken hMult,
      Metric.hasLebesgueNumberGE_image_thicken hCov⟩
  tfae_have 3 → 2 := by
    intro h 𝒱 ⟨D, hD, h𝒱Bdd⟩
    obtain ⟨D', hD', 𝒰, hBdd, hMult, hLeb⟩ := h (D + 1) (by linarith)
    refine ⟨D', hD', insert ∅ 𝒰,
      (hLeb.isCoverFamily (by linarith)).mono (subset_insert ∅ 𝒰),
      hBdd.insert_empty, ?_, hMult.insert_empty⟩
    intro V hV
    rcases V.eq_empty_or_nonempty with rfl | hVne
    · exact ⟨∅, mem_insert ∅ 𝒰, Subset.rfl⟩
    · obtain ⟨U, hU, hVU⟩ := hLeb V hVne fun x hx y hy ↦ (h𝒱Bdd V hV x hx y hy).trans (by linarith)
      exact ⟨U, mem_insert_of_mem ∅ hU, hVU⟩
  tfae_have 2 → 3 := by
    intro h r hr
    let 𝒱 : Set (Set X) := {B : Set X | ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ r}
    have h𝒱Bdd : Metric.IsBoundedCover r 𝒱 := fun _ hB ↦ hB
    obtain ⟨D', hD', 𝒰, _, hBdd, hRef, hMult⟩ := h 𝒱 ⟨r, hr.le, h𝒱Bdd⟩
    exact ⟨D', hD', 𝒰, hBdd, hMult, fun B _ hB ↦ hRef B hB⟩
  tfae_have 3 → 5 := by
    intro h r hr
    obtain ⟨D, hD, 𝒲, hBdd, hMult, hLeb⟩ := h (4 * (n + 1 : ℝ) * r) (by positivity)
    obtain ⟨𝒰, hCol⟩ :=
      Metric.exists_metricColoring_of_lebesgue_pointMultiplicity hr hBdd hMult hLeb
    exact ⟨D, hD, 𝒰, hCol⟩
  tfae_have 5 → 1 := by
    intro h
    refine @hasAsymptoticDimLE_of_forall_hasScaleColoring X (ofPseudoMetricSpace X) n fun E hE ↦ ?_
    obtain ⟨R, hR, hER⟩ := isControlled_ofPseudoMetricSpace_iff.mp hE
    obtain ⟨D, hD, 𝒰, hCol⟩ := h (R + 1) (by linarith)
    have hColR : Metric.HasMetricColoring R D n 𝒰 := hCol.anti_radius (by linarith)
    obtain ⟨C, hBdd, hDisj, hCov⟩ := hColR.hasScaleColoring hD
    exact ⟨C, hBdd, fun c ↦ (hDisj c).anti_rel fun p hp ↦ hER p hp, hCov⟩
  tfae_finish

/-- Refinement characterization of `HasAsymptoticDimLE` on a pseudometric space. -/
theorem hasAsymptoticDimLE_ofPseudoMetricSpace_iff_refines {n : ℕ} {X : Type*}
    [PseudoMetricSpace X] :
    @HasAsymptoticDimLE n X (ofPseudoMetricSpace X) ↔
      ∀ 𝒱 : Set (Set X), (∃ D, 0 ≤ D ∧ Metric.IsBoundedCover D 𝒱) →
        ∃ D', 0 ≤ D' ∧ ∃ 𝒰 : Set (Set X),
          Metric.IsCoverFamily 𝒰 ∧ Metric.IsBoundedCover D' 𝒰 ∧
          Metric.CoverRefines 𝒱 𝒰 ∧ Metric.HasPointMultiplicityLE (n + 1) 𝒰 :=
  (hasAsymptoticDimLE_ofPseudoMetricSpace_tfae n X).out 1 2

/-- Lebesgue-number characterization of `HasAsymptoticDimLE` on a pseudometric space. -/
theorem hasAsymptoticDimLE_ofPseudoMetricSpace_iff_lebesgue {n : ℕ} {X : Type*}
    [PseudoMetricSpace X] :
    @HasAsymptoticDimLE n X (ofPseudoMetricSpace X) ↔
      ∀ r : ℝ, 0 < r → ∃ D : ℝ, 0 ≤ D ∧ ∃ 𝒰 : Set (Set X),
        Metric.IsBoundedCover D 𝒰 ∧ Metric.HasPointMultiplicityLE (n + 1) 𝒰 ∧
        Metric.HasLebesgueNumberGE r 𝒰 :=
  (hasAsymptoticDimLE_ofPseudoMetricSpace_tfae n X).out 1 3

/-- Scale-multiplicity characterization of `HasAsymptoticDimLE` on a pseudometric space. -/
theorem hasAsymptoticDimLE_ofPseudoMetricSpace_iff_scaleMultiplicity {n : ℕ} {X : Type*}
    [PseudoMetricSpace X] :
    @HasAsymptoticDimLE n X (ofPseudoMetricSpace X) ↔
      ∀ r : ℝ, 0 < r → ∃ D : ℝ, 0 ≤ D ∧ ∃ 𝒰 : Set (Set X),
        Metric.IsCoverFamily 𝒰 ∧ Metric.IsBoundedCover D 𝒰 ∧
        Metric.HasScaleMultiplicityLE r (n + 1) 𝒰 :=
  (hasAsymptoticDimLE_ofPseudoMetricSpace_tfae n X).out 1 4

/-- Metric-coloring characterization of `HasAsymptoticDimLE` on a pseudometric space. -/
theorem hasAsymptoticDimLE_ofPseudoMetricSpace_iff_coloring {n : ℕ} {X : Type*}
    [PseudoMetricSpace X] :
    @HasAsymptoticDimLE n X (ofPseudoMetricSpace X) ↔
      ∀ r : ℝ, 0 < r → ∃ D : ℝ, 0 ≤ D ∧ ∃ 𝒰 : Fin (n + 1) → Set (Set X),
        Metric.HasMetricColoring r D n 𝒰 :=
  (hasAsymptoticDimLE_ofPseudoMetricSpace_tfae n X).out 1 5

/-- **Two-scale cover corollary**: if `HasAsymptoticDimLE n X` holds for `ofPseudoMetricSpace X`,
then for any `r > 0` and `s ≥ 0` there exists a uniformly bounded cover simultaneously having
`r`-multiplicity at most `n + 1` and Lebesgue number at least `s`. -/
theorem HasAsymptoticDimLE.exists_cover_two_scales {n : ℕ} {X : Type*} [PseudoMetricSpace X]
    (h : @HasAsymptoticDimLE n X (ofPseudoMetricSpace X)) {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ 𝒰 : Set (Set X),
      Metric.IsBoundedCover D 𝒰 ∧ Metric.HasScaleMultiplicityLE r (n + 1) 𝒰 ∧
      Metric.HasLebesgueNumberGE s 𝒰 := by
  obtain ⟨D₀, hD₀, 𝒲, hCov, hBdd, hMult⟩ :=
    hasAsymptoticDimLE_ofPseudoMetricSpace_iff_scaleMultiplicity.mp h (r + s) (by linarith)
  exact ⟨D₀ + 2 * s, by linarith, Metric.thicken s '' 𝒲,
    Metric.isBoundedCover_image_thicken hBdd,
    Metric.hasScaleMultiplicityLE_image_thicken hMult,
    Metric.hasLebesgueNumberGE_image_thicken hCov⟩

end BellDranishnikovTFAE

end CoarseSpace

namespace Metric

section Witnesses

/-- Positive witness on `ℝ`: the real line admits a `2`-metric coloring at every scale `r > 0`. -/
theorem exists_hasMetricColoring_one_real :
    ∀ r : ℝ, 0 < r → ∃ D : ℝ, 0 ≤ D ∧ ∃ 𝒰 : Fin 2 → Set (Set ℝ),
      HasMetricColoring r D 1 𝒰 :=
  CoarseSpace.hasAsymptoticDimLE_ofPseudoMetricSpace_iff_coloring.mp
    CoarseSpace.hasAsymptoticDimLE_one_real

/-- Negative witness on `ℝ`: the real line does not admit a `1`-metric coloring at every scale
`r > 0`. -/
theorem not_forall_hasMetricColoring_zero_real :
    ¬ ∀ r : ℝ, 0 < r → ∃ D : ℝ, 0 ≤ D ∧ ∃ 𝒰 : Fin 1 → Set (Set ℝ),
      HasMetricColoring r D 0 𝒰 := fun h ↦
  ((@CoarseSpace.asymptoticDim_eq_one_iff ℝ (CoarseSpace.ofPseudoMetricSpace ℝ)).mp
    CoarseSpace.asymptoticDim_ofPseudoMetricSpace_real).2
    (CoarseSpace.hasAsymptoticDimLE_ofPseudoMetricSpace_iff_coloring.mpr h)

end Witnesses

end Metric
