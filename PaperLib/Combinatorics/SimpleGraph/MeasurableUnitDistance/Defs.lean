module

public import PaperLib.Combinatorics.SmallUnitDistance.MoserSpindle
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Measurable Unit-Distance Colorings, Weakly Proper Partitions, and Cube Densities

This module develops the foundational definitions and structural equivalences in Lean with standard
axioms for Lebesgue-measurable proper colorings, weakly proper measurable partitions, and
centered-cube upper densities on Euclidean spaces `EuclideanSpace ℝ (Fin d)`:

1. **Lebesgue-measurable unit-distance colorings and measurable chromatic number**:
   `PaperLib.MeasureTheory.IsLebesgueProperUnitColoring`,
   `PaperLib.MeasureTheory.AdmitsLebesgueProperUnitColoring`, and
   `PaperLib.MeasureTheory.measurableUnitChromaticNumber`, together with equivalence with
   `NullMeasurable`, comparison against the ordinary unit-distance chromatic number, and exact
   evaluations in dimensions `0` and `1`.
2. **Completed Lebesgue partitions, Borel representatives, and weakly proper partitions**:
   `PaperLib.MeasureTheory.IsLebesguePartition`, `PaperLib.MeasureTheory.IsBorelPartition`,
   `PaperLib.MeasureTheory.IsLebesguePartition.exists_isBorelPartition_ae_eq`,
   `PaperLib.MeasureTheory.IsWeaklyProperUnitPartition`, null-modification invariance
   (`PaperLib.MeasureTheory.IsWeaklyProperUnitPartition.congr_ae`), product-measure
   characterization for Borel partitions
   (`PaperLib.MeasureTheory.isWeaklyProperUnitPartition_iff_ae_prod_compl`), and the planar
   weak-transfer property (`PaperLib.MeasureTheory.PlanarWeakTransfer`).
3. **Centered closed cubes, upper cube density, and maximum unit-avoiding density**:
   `PaperLib.MeasureTheory.centeredClosedCube`, `PaperLib.MeasureTheory.upperCubeDensity`, and
   `PaperLib.MeasureTheory.maxUnitAvoidingDensity`, with cube volume `(2 * L) ^ d`,
   null-modification invariance, Borel-kernel supremum equivalence
   (`PaperLib.MeasureTheory.maxUnitAvoidingDensity_eq_sSup_measurableSet`), and conull covering
   upper-density bounds (`PaperLib.MeasureTheory.one_le_sum_upperCubeDensity_of_ae_univ`,
   `PaperLib.MeasureTheory.one_le_mul_maxUnitAvoidingDensity_of_conull_indep`).

## Main declarations

- `PaperLib.MeasureTheory.IsLebesgueProperUnitColoring`,
  `PaperLib.MeasureTheory.AdmitsLebesgueProperUnitColoring`,
  `PaperLib.MeasureTheory.measurableUnitChromaticNumber`
- `PaperLib.MeasureTheory.chromaticNumber_unitDistGraph_le_measurableUnitChromaticNumber`,
  `PaperLib.MeasureTheory.measurableUnitChromaticNumber_le_iff`,
  `PaperLib.MeasureTheory.measurableUnitChromaticNumber_eq_chromaticNumber_of_forall_imp`,
  `PaperLib.MeasureTheory.measurableUnitChromaticNumber_zero`,
  `PaperLib.MeasureTheory.measurableUnitChromaticNumber_one`
- `PaperLib.MeasureTheory.IsLebesguePartition`, `PaperLib.MeasureTheory.IsBorelPartition`,
  `PaperLib.MeasureTheory.IsLebesguePartition.exists_isBorelPartition_ae_eq`
- `PaperLib.MeasureTheory.IsWeaklyProperUnitPartition`,
  `PaperLib.MeasureTheory.IsWeaklyProperUnitPartition.congr_ae`,
  `PaperLib.MeasureTheory.isWeaklyProperUnitPartition_iff_ae_prod_compl`,
  `PaperLib.MeasureTheory.IsLebesgueProperUnitColoring.isWeaklyProperUnitPartition`,
  `PaperLib.MeasureTheory.PlanarWeakTransfer`
- `PaperLib.MeasureTheory.centeredClosedCube`,
  `PaperLib.MeasureTheory.volume_centeredClosedCube`,
  `PaperLib.MeasureTheory.upperCubeDensity`,
  `PaperLib.MeasureTheory.upperCubeDensity_congr_ae`,
  `PaperLib.MeasureTheory.one_le_sum_upperCubeDensity_of_ae_univ`
- `PaperLib.MeasureTheory.maxUnitAvoidingDensity`,
  `PaperLib.MeasureTheory.maxUnitAvoidingDensity_eq_sSup_measurableSet`,
  `PaperLib.MeasureTheory.one_le_mul_maxUnitAvoidingDensity_of_conull_indep`
-/

public section

open MeasureTheory
open scoped ENNReal Function

namespace PaperLib.MeasureTheory

/-! ### 1. Lebesgue-measurable proper unit-distance colorings and measurable chromatic number -/

section Colorings

/-- A `k`-coloring `c : ℝ^d → Fin k` is a Lebesgue-measurable proper unit-distance coloring if no
two points at Euclidean distance `1` receive the same color and every color fiber `c ⁻¹' {i}` is
Lebesgue null-measurable. -/
def IsLebesgueProperUnitColoring (d k : ℕ) (c : EuclideanSpace ℝ (Fin d) → Fin k) : Prop :=
  (∀ ⦃x y : EuclideanSpace ℝ (Fin d)⦄, dist x y = 1 → c x ≠ c y) ∧
    ∀ i : Fin k, NullMeasurableSet (c ⁻¹' {i}) volume

/-- Definitional expansion of `PaperLib.MeasureTheory.IsLebesgueProperUnitColoring`. -/
theorem isLebesgueProperUnitColoring_def (d k : ℕ)
    (c : EuclideanSpace ℝ (Fin d) → Fin k) :
    IsLebesgueProperUnitColoring d k c =
      ((∀ ⦃x y : EuclideanSpace ℝ (Fin d)⦄, dist x y = 1 → c x ≠ c y) ∧
        ∀ i : Fin k, NullMeasurableSet (c ⁻¹' {i}) volume) := by rfl

/-- Unfolding equivalence for `PaperLib.MeasureTheory.IsLebesgueProperUnitColoring`. -/
@[grind =]
theorem isLebesgueProperUnitColoring_iff {d k : ℕ}
    {c : EuclideanSpace ℝ (Fin d) → Fin k} :
    IsLebesgueProperUnitColoring d k c ↔
      (∀ ⦃x y : EuclideanSpace ℝ (Fin d)⦄, dist x y = 1 → c x ≠ c y) ∧
        ∀ i : Fin k, NullMeasurableSet (c ⁻¹' {i}) volume := Iff.rfl

/-- Characterization of `IsLebesgueProperUnitColoring` using `NullMeasurable c volume`. -/
theorem isLebesgueProperUnitColoring_iff_nullMeasurable {d k : ℕ}
    {c : EuclideanSpace ℝ (Fin d) → Fin k} :
    IsLebesgueProperUnitColoring d k c ↔
      (∀ ⦃x y : EuclideanSpace ℝ (Fin d)⦄, dist x y = 1 → c x ≠ c y) ∧
        NullMeasurable c volume := by
  refine and_congr_right' ⟨fun h s _ ↦ ?_, fun h i ↦ h (measurableSet_singleton i)⟩
  have hs : c ⁻¹' s = ⋃ i ∈ ({j : Fin k | j ∈ s} : Set (Fin k)), c ⁻¹' {i} := by
    ext x
    simp
  rw [hs]
  exact NullMeasurableSet.biUnion (Set.toFinite _).countable fun i _ ↦ h i

/-- Underlying graph coloring of `SimpleGraph.unitDistGraph` associated to a Lebesgue-measurable
proper unit-distance coloring. -/
noncomputable def IsLebesgueProperUnitColoring.toColoring {d k : ℕ}
    {c : EuclideanSpace ℝ (Fin d) → Fin k}
    (hc : IsLebesgueProperUnitColoring d k c) :
    (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin d))).Coloring (Fin k) :=
  SimpleGraph.Coloring.mk c fun hxy ↦ hc.1 hxy

/-- Every Lebesgue-measurable proper `k`-coloring witnesses ordinary `k`-colorability of the
ambient unit-distance graph. -/
theorem IsLebesgueProperUnitColoring.colorable {d k : ℕ} {c : EuclideanSpace ℝ (Fin d) → Fin k}
    (hc : IsLebesgueProperUnitColoring d k c) :
    (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin d))).Colorable k :=
  ⟨hc.toColoring⟩

/-- Postcomposing a Lebesgue-measurable proper `k`-coloring with `Fin.castLE` produces a
Lebesgue-measurable proper `k'`-coloring whenever `k ≤ k'`. -/
theorem IsLebesgueProperUnitColoring.mono {d k k' : ℕ} (h : k ≤ k')
    {c : EuclideanSpace ℝ (Fin d) → Fin k} (hc : IsLebesgueProperUnitColoring d k c) :
    IsLebesgueProperUnitColoring d k' (Fin.castLE h ∘ c) := by
  refine ⟨fun x y hxy heq ↦ hc.1 hxy ((Fin.castLE_injective h) heq), fun j ↦ ?_⟩
  by_cases hj : (j : ℕ) < k
  · have hpre : (Fin.castLE h ∘ c) ⁻¹' {j} = c ⁻¹' {⟨j, hj⟩} := by
      ext x
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff, Fin.ext_iff,
        Fin.val_castLE]
    rw [hpre]
    exact hc.2 ⟨j, hj⟩
  · have hpre : (Fin.castLE h ∘ c) ⁻¹' {j} = ∅ := by
      ext x
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      intro hx
      have hlt : ((Fin.castLE h (c x)) : ℕ) < k := (c x).isLt
      rw [hx] at hlt
      exact hj hlt
    rw [hpre]
    exact MeasurableSet.empty.nullMeasurableSet

/-- `EuclideanSpace ℝ (Fin d)` admits a Lebesgue-measurable proper `k`-coloring of its
unit-distance graph. -/
def AdmitsLebesgueProperUnitColoring (d k : ℕ) : Prop :=
  ∃ c : EuclideanSpace ℝ (Fin d) → Fin k, IsLebesgueProperUnitColoring d k c

/-- Definitional expansion of `PaperLib.MeasureTheory.AdmitsLebesgueProperUnitColoring`. -/
theorem admitsLebesgueProperUnitColoring_def (d k : ℕ) :
    AdmitsLebesgueProperUnitColoring d k =
      ∃ c : EuclideanSpace ℝ (Fin d) → Fin k, IsLebesgueProperUnitColoring d k c := by rfl

/-- Unfolding equivalence for `PaperLib.MeasureTheory.AdmitsLebesgueProperUnitColoring`. -/
@[grind =]
theorem admitsLebesgueProperUnitColoring_iff {d k : ℕ} :
    AdmitsLebesgueProperUnitColoring d k ↔
      ∃ c : EuclideanSpace ℝ (Fin d) → Fin k, IsLebesgueProperUnitColoring d k c := Iff.rfl

/-- Existence of a Lebesgue-measurable proper `k`-coloring implies ordinary `k`-colorability of the
unit-distance graph. -/
theorem AdmitsLebesgueProperUnitColoring.colorable {d k : ℕ}
    (h : AdmitsLebesgueProperUnitColoring d k) :
    (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin d))).Colorable k :=
  let ⟨_, hc⟩ := h; hc.colorable

/-- Upward monotonicity in the number of colors for `AdmitsLebesgueProperUnitColoring`. -/
theorem AdmitsLebesgueProperUnitColoring.mono {d k k' : ℕ} (h : k ≤ k')
    (hc : AdmitsLebesgueProperUnitColoring d k) :
    AdmitsLebesgueProperUnitColoring d k' :=
  let ⟨c, hc⟩ := hc; ⟨Fin.castLE h ∘ c, hc.mono h⟩

/-- No Euclidean space `ℝ^d` admits a Lebesgue-measurable proper `0`-coloring. -/
theorem not_admitsLebesgueProperUnitColoring_zero (d : ℕ) :
    ¬ AdmitsLebesgueProperUnitColoring d 0 :=
  fun ⟨c, _⟩ ↦ Fin.elim0 (c 0)

/-- The measurable chromatic number `χ_m(ℝ^d)` of the Euclidean unit-distance graph on `ℝ^d`,
valued in `ℕ∞` (equal to `⊤` if no finite Lebesgue-measurable proper coloring exists). -/
noncomputable def measurableUnitChromaticNumber (d : ℕ) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : AdmitsLebesgueProperUnitColoring d k), (k : ℕ∞)

/-- Definitional expansion of `PaperLib.MeasureTheory.measurableUnitChromaticNumber`. -/
theorem measurableUnitChromaticNumber_def (d : ℕ) :
    measurableUnitChromaticNumber d =
      ⨅ (k : ℕ) (_ : AdmitsLebesgueProperUnitColoring d k), (k : ℕ∞) := by rfl

/-- The ordinary unit-distance chromatic number is bounded above by the measurable unit-distance
chromatic number in every dimension `d`. -/
theorem chromaticNumber_unitDistGraph_le_measurableUnitChromaticNumber (d : ℕ) :
    (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin d))).chromaticNumber ≤
      measurableUnitChromaticNumber d :=
  le_iInf₂ fun _ hk ↦ hk.colorable.chromaticNumber_le

/-- For finite `k : ℕ`, `measurableUnitChromaticNumber d ≤ k` iff `ℝ^d` admits a
Lebesgue-measurable proper `k`-coloring. -/
theorem measurableUnitChromaticNumber_le_iff {d k : ℕ} :
    measurableUnitChromaticNumber d ≤ (k : ℕ∞) ↔ AdmitsLebesgueProperUnitColoring d k := by
  refine ⟨fun hle ↦ ?_, fun hk ↦ iInf₂_le k hk⟩
  have hne : measurableUnitChromaticNumber d ≠ ⊤ :=
    (hle.trans_lt (ENat.natCast_lt_top k)).ne
  have hex : ∃ m : ℕ, AdmitsLebesgueProperUnitColoring d m := by
    by_contra hno
    push Not at hno
    apply hne
    rw [measurableUnitChromaticNumber]
    exact iInf_eq_top.mpr fun m ↦ iInf_eq_top.mpr fun hm ↦ absurd hm (hno m)
  let S : Set ℕ := {m : ℕ | AdmitsLebesgueProperUnitColoring d m}
  have hS : S.Nonempty := hex
  have hmin : sInf S ∈ S := Nat.sInf_mem hS
  have hsInf_le : sInf S ≤ k := by
    have hcast : ((sInf S : ℕ) : ℕ∞) ≤ measurableUnitChromaticNumber d :=
      le_iInf₂ fun m hm ↦ Nat.cast_le.mpr (Nat.sInf_le hm)
    exact Nat.cast_le.mp (hcast.trans hle)
  exact hmin.mono hsInf_le

/-- If every positive color count `k > 0` for which `unitDistGraph (ℝ^d)` is `k`-colorable also
admits a Lebesgue-measurable proper `k`-coloring, then `χ(ℝ^d) = χ_m(ℝ^d)`. -/
theorem measurableUnitChromaticNumber_eq_chromaticNumber_of_forall_imp {d : ℕ}
    (h : ∀ ⦃k : ℕ⦄, 0 < k →
      (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin d))).Colorable k →
      AdmitsLebesgueProperUnitColoring d k) :
    (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin d))).chromaticNumber =
      measurableUnitChromaticNumber d := by
  refine le_antisymm (chromaticNumber_unitDistGraph_le_measurableUnitChromaticNumber d) ?_
  let G := SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin d))
  rcases eq_or_ne G.chromaticNumber ⊤ with htop | hfin
  · simp [G, htop]
  · obtain ⟨m, hm⟩ := SimpleGraph.chromaticNumber_ne_top_iff_exists.mp hfin
    let k := G.chromaticNumber.toNat
    have hk_eq : (k : ℕ∞) = G.chromaticNumber := ENat.natCast_toNat hfin
    have hk_col : G.Colorable k := G.colorable_chromaticNumber hm
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · obtain ⟨C⟩ := h0 ▸ hk_col
        exact Fin.elim0 (C 0)
      · exact hpos
    rw [← hk_eq, measurableUnitChromaticNumber_le_iff]
    exact h hk_pos hk_col

/-- Exact ordinary chromatic number of the zero-dimensional unit-distance graph: `χ(ℝ^0) = 1`. -/
theorem chromaticNumber_unitDistGraph_euclidean_zero :
    (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin 0))).chromaticNumber = 1 := by
  have heq : ((1 : ℕ∞) : ℕ∞) = (0 : ℕ) + 1 := rfl
  rw [heq, SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable]
  refine ⟨?_, fun ⟨C⟩ ↦ Fin.elim0 (C 0)⟩
  rw [← Nat.cast_one, ← SimpleGraph.chromaticNumber_le_iff_colorable]
  exact SimpleGraph.chromaticNumber_le_one_of_subsingleton _

/-- Exact measurable chromatic number in dimension `0`: `χ_m(ℝ^0) = 1`. -/
@[simp, grind =]
theorem measurableUnitChromaticNumber_zero : measurableUnitChromaticNumber 0 = 1 := by
  apply le_antisymm
  · rw [← Nat.cast_one, measurableUnitChromaticNumber_le_iff]
    refine ⟨fun _ ↦ 0, fun x y hxy ↦ ?_, fun i ↦ ?_⟩
    · rw [Subsingleton.elim x y, dist_self] at hxy
      exact absurd hxy zero_ne_one
    · have hpre : (fun _ : EuclideanSpace ℝ (Fin 0) ↦ (0 : Fin 1)) ⁻¹' {i} = Set.univ := by
        ext x
        simp [Subsingleton.elim i 0]
      rw [hpre]
      exact MeasurableSet.univ.nullMeasurableSet
  · rw [← chromaticNumber_unitDistGraph_euclidean_zero]
    exact chromaticNumber_unitDistGraph_le_measurableUnitChromaticNumber 0

private noncomputable def euclideanOneIsoReal : EuclideanSpace ℝ (Fin 1) ≃ᵢ ℝ where
  toFun x := x 0
  invFun r := WithLp.toLp 2 (fun _ ↦ r)
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  isometry_toFun x y := by
    simp only [edist_dist, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

/-- Exact measurable chromatic number in dimension `1`: `χ_m(ℝ^1) = 2`. -/
@[simp, grind =]
theorem measurableUnitChromaticNumber_one : measurableUnitChromaticNumber 1 = 2 := by
  apply le_antisymm
  · rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, measurableUnitChromaticNumber_le_iff]
    let g : ℤ → Fin 2 := fun z ↦ ⟨(z % 2).toNat, by omega⟩
    let c : EuclideanSpace ℝ (Fin 1) → Fin 2 := fun x ↦ g ⌊x 0⌋
    have hc_meas : Measurable c :=
      (measurable_of_countable g).comp
        (Int.measurable_floor.comp (EuclideanSpace.proj 0).continuous.measurable)
    refine ⟨c, isLebesgueProperUnitColoring_iff_nullMeasurable.mpr ⟨?_, hc_meas.nullMeasurable⟩⟩
    intro x y hxy heq
    have hval : (⌊x 0⌋ % 2).toNat = (⌊y 0⌋ % 2).toNat := congrArg Fin.val heq
    have hmod : ⌊x 0⌋ % 2 = ⌊y 0⌋ % 2 := by
      have hx : 0 ≤ ⌊x 0⌋ % 2 := Int.emod_nonneg _ (by norm_num)
      have hy : 0 ≤ ⌊y 0⌋ % 2 := Int.emod_nonneg _ (by norm_num)
      omega
    have hd : |x 0 - y 0| = 1 := by
      have h1 : dist (euclideanOneIsoReal x) (euclideanOneIsoReal y) = 1 := by
        rwa [euclideanOneIsoReal.isometry.dist_eq]
      rw [Real.dist_eq] at h1
      exact h1
    rw [abs_eq (by positivity)] at hd
    rcases hd with hsub | hsub
    · rw [show y 0 = x 0 - 1 by linarith, Int.floor_sub_one] at hmod; omega
    · rw [show y 0 = x 0 + 1 by linarith, Int.floor_add_one] at hmod; omega
  · rw [← SimpleGraph.chromaticNumber_unitDistGraph_euclidean_one]
    exact chromaticNumber_unitDistGraph_le_measurableUnitChromaticNumber 1

end Colorings

/-! ### 2. Completed Lebesgue partitions, Borel representatives, and weakly proper partitions -/

section Partitions

/-- A `k`-family `B : Fin k → Set α` is a `μ`-null-measurable (completed Lebesgue) partition of
`α` if its parts are `μ`-null-measurable, pairwise disjoint, and cover `Set.univ`. -/
def IsLebesguePartition {α : Type*} [MeasurableSpace α] (μ : Measure α) {k : ℕ}
    (B : Fin k → Set α) : Prop :=
  (∀ i, NullMeasurableSet (B i) μ) ∧ Pairwise (Disjoint on B) ∧ (⋃ i, B i) = Set.univ

/-- Definitional expansion of `PaperLib.MeasureTheory.IsLebesguePartition`. -/
theorem isLebesguePartition_def {α : Type*} [MeasurableSpace α] (μ : Measure α) {k : ℕ}
    (B : Fin k → Set α) :
    IsLebesguePartition μ B =
      ((∀ i, NullMeasurableSet (B i) μ) ∧ Pairwise (Disjoint on B) ∧ (⋃ i, B i) = Set.univ) := by
  rfl

/-- Unfolding equivalence for `PaperLib.MeasureTheory.IsLebesguePartition`. -/
@[grind =]
theorem isLebesguePartition_iff {α : Type*} [MeasurableSpace α] {μ : Measure α} {k : ℕ}
    {B : Fin k → Set α} :
    IsLebesguePartition μ B ↔
      (∀ i, NullMeasurableSet (B i) μ) ∧ Pairwise (Disjoint on B) ∧ (⋃ i, B i) = Set.univ :=
  Iff.rfl

/-- A `k`-family `B : Fin k → Set α` is a Borel (strictly measurable) partition of `α` if its
parts are measurable sets, pairwise disjoint, and cover `Set.univ`. -/
def IsBorelPartition {α : Type*} [MeasurableSpace α] {k : ℕ} (B : Fin k → Set α) : Prop :=
  (∀ i, MeasurableSet (B i)) ∧ Pairwise (Disjoint on B) ∧ (⋃ i, B i) = Set.univ

/-- Definitional expansion of `PaperLib.MeasureTheory.IsBorelPartition`. -/
theorem isBorelPartition_def {α : Type*} [MeasurableSpace α] {k : ℕ} (B : Fin k → Set α) :
    IsBorelPartition B =
      ((∀ i, MeasurableSet (B i)) ∧ Pairwise (Disjoint on B) ∧ (⋃ i, B i) = Set.univ) := by rfl

/-- Unfolding equivalence for `PaperLib.MeasureTheory.IsBorelPartition`. -/
@[grind =]
theorem isBorelPartition_iff {α : Type*} [MeasurableSpace α] {k : ℕ} {B : Fin k → Set α} :
    IsBorelPartition B ↔
      (∀ i, MeasurableSet (B i)) ∧ Pairwise (Disjoint on B) ∧ (⋃ i, B i) = Set.univ := Iff.rfl

/-- Every Borel partition is a `μ`-null-measurable partition for every measure `μ`. -/
theorem IsBorelPartition.isLebesguePartition {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {k : ℕ} {B : Fin k → Set α} (hB : IsBorelPartition B) :
    IsLebesguePartition μ B :=
  ⟨fun i ↦ (hB.1 i).nullMeasurableSet, hB.2.1, hB.2.2⟩

/-- Every `μ`-null-measurable `k`-partition (`0 < k`) admits a Borel `k`-partition representative
agreeing `μ`-almost everywhere on each part. -/
theorem IsLebesguePartition.exists_isBorelPartition_ae_eq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {k : ℕ} (hk : 0 < k) {B : Fin k → Set α} (hB : IsLebesguePartition μ B) :
    ∃ B' : Fin k → Set α, IsBorelPartition B' ∧ ∀ i, B' i =ᵐ[μ] B i := by
  choose M hM_sub hM_meas hM_ae using fun i ↦ (hB.1 i).exists_measurable_subset_ae_eq
  have hM_disj : Pairwise (Disjoint on M) :=
    fun i j hij ↦ (hB.2.1 hij).mono (hM_sub i) (hM_sub j)
  let N : Set α := (⋃ j, M j)ᶜ
  have hN_meas : MeasurableSet N := (MeasurableSet.iUnion hM_meas).compl
  have hN_sub : N ⊆ ⋃ j, B j \ M j := by
    intro x hx
    have hxB : x ∈ ⋃ j, B j := hB.2.2.symm ▸ Set.mem_univ x
    rcases Set.mem_iUnion.mp hxB with ⟨j, hxj⟩
    exact Set.mem_iUnion.mpr ⟨j, hxj, fun hxM ↦ hx (Set.mem_iUnion.mpr ⟨j, hxM⟩)⟩
  have hN_null : μ N = 0 := by
    refine nonpos_iff_eq_zero.mp ?_
    calc
      μ N ≤ μ (⋃ j, B j \ M j) := measure_mono hN_sub
      _ ≤ ∑ j : Fin k, μ (B j \ M j) := measure_iUnion_fintype_le μ _
      _ = 0 := Finset.sum_eq_zero fun j _ ↦ ae_subset.mp (hM_ae j).symm.subset
  have hN_ae_empty : N =ᵐ[μ] (∅ : Set α) := ae_eq_empty.mpr hN_null
  let i₀ : Fin k := ⟨0, hk⟩
  let B' : Fin k → Set α := fun i ↦ if i = i₀ then M i ∪ N else M i
  refine ⟨B', ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    by_cases hi : i = i₀
    · subst hi
      simp only [B', ↓reduceIte]
      exact (hM_meas i₀).union hN_meas
    · simp only [B', hi, ↓reduceIte]
      exact hM_meas i
  · intro i j hij
    have hdisj_N : ∀ r : Fin k, Disjoint N (M r) :=
      fun r ↦ Set.disjoint_left.mpr fun x hxN hxMr ↦ hxN (Set.mem_iUnion.mpr ⟨r, hxMr⟩)
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · exact absurd (hi.trans hj.symm) hij
    · subst hi
      simp only [B', hj, ↓reduceIte, Function.onFun]
      exact (hM_disj hij).union_left (hdisj_N j)
    · subst hj
      simp only [B', hi, ↓reduceIte, Function.onFun]
      exact (hM_disj hij).union_right (hdisj_N i).symm
    · simp only [B', hi, hj, ↓reduceIte, Function.onFun]
      exact hM_disj hij
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : x ∈ ⋃ j, M j
    · rcases Set.mem_iUnion.mp hx with ⟨j, hxj⟩
      refine ⟨j, ?_⟩
      by_cases hj : j = i₀
      · subst hj
        exact Or.inl hxj
      · simp [B', hj, hxj]
    · exact ⟨i₀, Or.inr hx⟩
  · intro i
    by_cases hi : i = i₀
    · subst hi
      simp only [B', ↓reduceIte]
      simpa only [Set.union_empty] using (hM_ae i₀).union hN_ae_empty
    · simp only [B', hi, ↓reduceIte]
      exact hM_ae i

/-- A `k`-family `B : Fin k → Set (ℝ^d)` is a weakly proper measurable unit-distance partition if
it is a completed Lebesgue partition of `ℝ^d` and for every color `i` and every radius `R > 0`,
the ball-sphere unit-distance incidence integral vanishes. -/
def IsWeaklyProperUnitPartition (d : ℕ) {k : ℕ}
    (B : Fin k → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsLebesguePartition volume B ∧
    ∀ (i : Fin k) (R : ℝ), 0 < R →
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (B i).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x *
            (B i).indicator 1 (x + (u : EuclideanSpace ℝ (Fin d)))
          ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ∂volume = 0

/-- Definitional expansion of `PaperLib.MeasureTheory.IsWeaklyProperUnitPartition`. -/
theorem isWeaklyProperUnitPartition_def (d : ℕ) {k : ℕ}
    (B : Fin k → Set (EuclideanSpace ℝ (Fin d))) :
    IsWeaklyProperUnitPartition d B =
      (IsLebesguePartition volume B ∧
        ∀ (i : Fin k) (R : ℝ), 0 < R →
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
            ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
              (B i).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x *
                (B i).indicator 1 (x + (u : EuclideanSpace ℝ (Fin d)))
              ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
            ∂volume = 0) := by rfl

/-- Unfolding equivalence for `PaperLib.MeasureTheory.IsWeaklyProperUnitPartition`. -/
@[grind =]
theorem isWeaklyProperUnitPartition_iff {d : ℕ} {k : ℕ}
    {B : Fin k → Set (EuclideanSpace ℝ (Fin d))} :
    IsWeaklyProperUnitPartition d B ↔
      IsLebesguePartition volume B ∧
        ∀ (i : Fin k) (R : ℝ), 0 < R →
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
            ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
              (B i).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x *
                (B i).indicator 1 (x + (u : EuclideanSpace ℝ (Fin d)))
              ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
            ∂volume = 0 := Iff.rfl

/-- Every Lebesgue-measurable proper `k`-coloring of `ℝ^d` induces a weakly proper measurable
`k`-partition via its color fibers `i ↦ c ⁻¹' {i}`. -/
theorem IsLebesgueProperUnitColoring.isWeaklyProperUnitPartition {d k : ℕ}
    {c : EuclideanSpace ℝ (Fin d) → Fin k} (hc : IsLebesgueProperUnitColoring d k c) :
    IsWeaklyProperUnitPartition d (fun i ↦ c ⁻¹' {i}) := by
  refine ⟨⟨hc.2, ?_, ?_⟩, fun i R _ ↦ ?_⟩
  · intro i j hij
    exact Set.disjoint_left.mpr fun x hxi hxj ↦ hij (hxi.symm.trans hxj)
  · ext x
    simp
  · have hzero : ∀ (x : EuclideanSpace ℝ (Fin d))
        (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
        (c ⁻¹' {i}).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x *
          (c ⁻¹' {i}).indicator 1 (x + (u : EuclideanSpace ℝ (Fin d))) = 0 := by
      intro x u
      by_cases hx : x ∈ c ⁻¹' {i}
      · have hdist : dist x (x + (u : EuclideanSpace ℝ (Fin d))) = 1 := by
          rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
          exact norm_eq_of_mem_sphere u
        have hxu : x + (u : EuclideanSpace ℝ (Fin d)) ∉ c ⁻¹' {i} :=
          fun h ↦ hc.1 hdist (hx.trans h.symm)
        rw [Set.indicator_of_notMem hxu, mul_zero]
      · rw [Set.indicator_of_notMem hx, zero_mul]
    simp [hzero]

/-- Null-modification invariance of `IsWeaklyProperUnitPartition`: if `B` is weakly proper and `B'`
is a completed Lebesgue partition satisfying `B' i =ᵐ[volume] B i` for every `i`, then `B'` is
also weakly proper. -/
theorem IsWeaklyProperUnitPartition.congr_ae {d k : ℕ}
    {B B' : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    (hB : IsWeaklyProperUnitPartition d B) (hpart : IsLebesguePartition volume B')
    (hae : ∀ i : Fin k, B' i =ᵐ[volume] B i) :
    IsWeaklyProperUnitPartition d B' := by
  let E := EuclideanSpace ℝ (Fin d)
  let σ : Measure (Metric.sphere (0 : E) 1) := TauCeti.Probability.uniformSphereMeasure E
  refine ⟨hpart, fun i R hR ↦ ?_⟩
  have hsymm : volume (symmDiff (B' i) (B i)) = 0 := by
    have h1 : volume (B' i \ B i) = 0 := ae_subset.mp (hae i).subset
    have h2 : volume (B i \ B' i) = 0 := ae_subset.mp (hae i).symm.subset
    exact nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans (by simp [h1, h2]))
  obtain ⟨Z, hZ_sub, hZ_meas, hZ_zero⟩ := exists_measurable_superset_of_null hsymm
  let S₁ : Set (E × Metric.sphere (0 : E) 1) := Z ×ˢ Set.univ
  let S₂ : Set (E × Metric.sphere (0 : E) 1) :=
    (fun p : E × Metric.sphere (0 : E) 1 ↦ p.1 + (p.2 : E)) ⁻¹' Z
  have hS₂_meas : MeasurableSet S₂ :=
    (continuous_fst.add (continuous_subtype_val.comp continuous_snd)).measurable hZ_meas
  have hS₁_null : (volume.prod σ) S₁ = 0 := by
    rw [Measure.prod_prod, hZ_zero, zero_mul]
  have hS₂_null : (volume.prod σ) S₂ = 0 := by
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap hS₂_meas,
      Measure.measure_prod_null (measurable_swap hS₂_meas)]
    refine Filter.Eventually.of_forall fun u ↦ ?_
    change volume ((fun x : E ↦ x + (u : E)) ⁻¹' Z) = 0
    rw [measure_preimage_add_right, hZ_zero]
  have hU_null : (volume.prod σ) (S₁ ∪ S₂) = 0 :=
    nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans (by simp [hS₁_null, hS₂_null]))
  have hae_prod : ∀ᵐ p : E × Metric.sphere (0 : E) 1 ∂volume.prod σ, p ∉ S₁ ∪ S₂ := by
    rw [ae_iff]
    have hset : {p : E × Metric.sphere (0 : E) 1 | ¬ p ∉ S₁ ∪ S₂} = S₁ ∪ S₂ := by
      ext p; exact not_not
    rwa [hset]
  have hae_x : ∀ᵐ x : E ∂volume, ∀ᵐ u : Metric.sphere (0 : E) 1 ∂σ, (x, u) ∉ S₁ ∪ S₂ :=
    Measure.ae_ae_of_ae_prod hae_prod
  have hZ_ae : ∀ᵐ x : E ∂volume, x ∉ Z := by
    rw [ae_iff]
    have hset : {x : E | ¬ x ∉ Z} = Z := by ext x; exact not_not
    rwa [hset]
  have hinner_ae : (fun x : E ↦ ∫ u : Metric.sphere (0 : E) 1,
        (B' i).indicator (1 : E → ℝ) x * (B' i).indicator 1 (x + (u : E)) ∂σ) =ᵐ[volume]
      (fun x : E ↦ ∫ u : Metric.sphere (0 : E) 1,
        (B i).indicator (1 : E → ℝ) x * (B i).indicator 1 (x + (u : E)) ∂σ) := by
    filter_upwards [hZ_ae, hae_x] with x hxZ hxu
    have hx_eq : (B' i).indicator (1 : E → ℝ) x = (B i).indicator 1 x := by
      have hiff : x ∈ B' i ↔ x ∈ B i :=
        ⟨fun h' ↦ by_contra fun h ↦ hxZ (hZ_sub (Or.inl ⟨h', h⟩)),
          fun h ↦ by_contra fun h' ↦ hxZ (hZ_sub (Or.inr ⟨h, h'⟩))⟩
      by_cases hm : x ∈ B i
      · simp [hm, hiff.mpr hm]
      · simp [hm, mt hiff.mp hm]
    refine integral_congr_ae ?_
    filter_upwards [hxu] with u hnot
    have hxuZ : x + (u : E) ∉ Z := fun hmem ↦ hnot (Or.inr hmem)
    have hxu_eq : (B' i).indicator (1 : E → ℝ) (x + (u : E)) =
        (B i).indicator 1 (x + (u : E)) := by
      have hiff : x + (u : E) ∈ B' i ↔ x + (u : E) ∈ B i :=
        ⟨fun h' ↦ by_contra fun h ↦ hxuZ (hZ_sub (Or.inl ⟨h', h⟩)),
          fun h ↦ by_contra fun h' ↦ hxuZ (hZ_sub (Or.inr ⟨h, h'⟩))⟩
      by_cases hm : x + (u : E) ∈ B i
      · simp [hm, hiff.mpr hm]
      · simp [hm, mt hiff.mp hm]
    rw [hx_eq, hxu_eq]
  rw [integral_congr_ae (ae_restrict_of_ae hinner_ae)]
  exact hB.2 i R hR

/-- For `1 ≤ d` and any Borel `k`-partition `B` of `ℝ^d`, `B` is a weakly proper unit-distance
partition iff for every color `i`, `(volume.prod σ_d)`-almost every pair `(x, u)` avoids having
both `x ∈ B i` and `x + u ∈ B i`. -/
theorem isWeaklyProperUnitPartition_iff_ae_prod_compl {d k : ℕ} (hd : 1 ≤ d)
    {B : Fin k → Set (EuclideanSpace ℝ (Fin d))} (hB : IsBorelPartition B) :
    IsWeaklyProperUnitPartition d B ↔
      ∀ i : Fin k,
        ∀ᵐ p : EuclideanSpace ℝ (Fin d) × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
          ∂volume.prod (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))),
          ¬ (p.1 ∈ B i ∧ p.1 + (p.2 : EuclideanSpace ℝ (Fin d)) ∈ B i) := by
  let E := EuclideanSpace ℝ (Fin d)
  let σ : Measure (Metric.sphere (0 : E) 1) := TauCeti.Probability.uniformSphereMeasure E
  have hNontriv : Nontrivial E := by
    refine Module.nontrivial_of_finrank_pos (R := ℝ) ?_
    rw [finrank_euclideanSpace_fin]
    exact hd
  let _ : IsProbabilityMeasure σ := TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
  rw [isWeaklyProperUnitPartition_iff, and_iff_right (hB.isLebesguePartition volume)]
  refine forall_congr' fun i ↦ ?_
  let A : Set (E × Metric.sphere (0 : E) 1) :=
    {p | p.1 ∈ B i ∧ p.1 + (p.2 : E) ∈ B i}
  have hA_meas : MeasurableSet A := by
    have h1 : MeasurableSet {p : E × Metric.sphere (0 : E) 1 | p.1 ∈ B i} :=
      measurable_fst (hB.1 i)
    have h2 : MeasurableSet {p : E × Metric.sphere (0 : E) 1 | p.1 + (p.2 : E) ∈ B i} :=
      (continuous_fst.add (continuous_subtype_val.comp continuous_snd)).measurable (hB.1 i)
    exact h1.inter h2
  let F : E × Metric.sphere (0 : E) 1 → ℝ :=
    fun p ↦ (B i).indicator (1 : E → ℝ) p.1 * (B i).indicator 1 (p.1 + (p.2 : E))
  have hF_ind : F = A.indicator 1 := by
    ext ⟨x, u⟩
    by_cases hx : x ∈ B i <;> by_cases hxu : x + (u : E) ∈ B i <;>
      simp [F, A, hx, hxu]
  have hF_meas : Measurable F := hF_ind ▸ measurable_const.indicator hA_meas
  have hball_eq : ∀ (R : ℝ), 0 < R →
      ((∫ x in Metric.ball (0 : E) R, ∫ u : Metric.sphere (0 : E) 1, F (x, u) ∂σ ∂volume = 0) ↔
        (volume.prod σ) (A ∩ (Metric.ball (0 : E) R ×ˢ Set.univ)) = 0) := by
    intro R _
    let μR := volume.restrict (Metric.ball (0 : E) R)
    have hfin_ball : volume (Metric.ball (0 : E) R) < ⊤ := ProperSpace.isCompact_closedBall 0 R
      |>.measure_lt_top |> lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
    let _ : IsFiniteMeasure μR := ⟨by simpa [μR] using hfin_ball⟩
    have hInt : Integrable F (μR.prod σ) := by
      refine Integrable.of_bound hF_meas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun p ↦ ?_)
      rw [hF_ind]
      by_cases hp : p ∈ A <;> simp [hp]
    have hfub : ∫ x, ∫ u, F (x, u) ∂σ ∂μR = ∫ p, F p ∂(μR.prod σ) :=
      (integral_prod F hInt).symm
    have hnonneg : ∀ p, 0 ≤ F p := fun p ↦ by
      rw [hF_ind]
      by_cases hp : p ∈ A <;> simp [hp]
    rw [show (∫ x in Metric.ball (0 : E) R, ∫ u, F (x, u) ∂σ ∂volume) =
        ∫ x, ∫ u, F (x, u) ∂σ ∂μR from rfl, hfub,
      integral_eq_zero_iff_of_nonneg hnonneg hInt]
    have hae_iff : (F =ᵐ[μR.prod σ] 0) ↔ (μR.prod σ) A = 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      have hset :
          {p : E × Metric.sphere (0 : E) 1 |
            ¬ F p = (0 : E × Metric.sphere (0 : E) 1 → ℝ) p} = A := by
        ext p
        rw [hF_ind]
        by_cases hp : p ∈ A <;> simp [hp]
      rw [hset]
    rw [hae_iff, Measure.restrict_prod_eq_prod_univ,
      Measure.restrict_apply hA_meas]
  refine ⟨fun hR ↦ ?_, fun hae R hR ↦ ?_⟩
  · have hA_null : (volume.prod σ) A = 0 := by
      have hcov : A = ⋃ n : ℕ, A ∩ (Metric.ball (0 : E) ((n : ℝ) + 1) ×ˢ Set.univ) := by
        ext ⟨x, u⟩
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_prod, Metric.mem_ball,
          dist_zero_right, Set.mem_univ, and_true]
        refine ⟨fun hp ↦ ?_, fun ⟨_, hp, _⟩ ↦ hp⟩
        obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
        exact ⟨n, hp, hn.trans (by linarith)⟩
      rw [hcov]
      refine measure_iUnion_null fun n ↦ ?_
      exact (hball_eq ((n : ℝ) + 1) (by positivity)).mp (hR ((n : ℝ) + 1) (by positivity))
    exact ae_iff.mpr (by simpa [A] using hA_null)
  · have hA_null : (volume.prod σ) A = 0 := by simpa [A, ae_iff] using hae
    exact (hball_eq R hR).mpr (measure_mono_null Set.inter_subset_left hA_null)

/-- The planar weak-transfer property: every positive `k` for which the planar unit-distance graph
`unitDistGraph (ℝ^2)` is `k`-colorable admits a weakly proper measurable `k`-partition of `ℝ^2`. -/
def PlanarWeakTransfer : Prop :=
  ∀ ⦃k : ℕ⦄, 0 < k →
    (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin 2))).Colorable k →
    ∃ B : Fin k → Set (EuclideanSpace ℝ (Fin 2)), IsWeaklyProperUnitPartition 2 B

/-- Definitional expansion of `PaperLib.MeasureTheory.PlanarWeakTransfer`. -/
theorem planarWeakTransfer_def :
    PlanarWeakTransfer =
      (∀ ⦃k : ℕ⦄, 0 < k →
        (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin 2))).Colorable k →
        ∃ B : Fin k → Set (EuclideanSpace ℝ (Fin 2)), IsWeaklyProperUnitPartition 2 B) := by rfl

/-- Unfolding equivalence for `PaperLib.MeasureTheory.PlanarWeakTransfer`. -/
@[grind =]
theorem planarWeakTransfer_iff :
    PlanarWeakTransfer ↔
      ∀ ⦃k : ℕ⦄, 0 < k →
        (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin 2))).Colorable k →
        ∃ B : Fin k → Set (EuclideanSpace ℝ (Fin 2)), IsWeaklyProperUnitPartition 2 B := Iff.rfl

end Partitions

/-! ### 3. Centered closed cubes, upper cube density, and maximum unit-avoiding density -/

section Densities

/-- The centered closed cube `[-L, L]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def centeredClosedCube (d : ℕ) (L : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j : Fin d, x j ∈ Set.Icc (-L) L}

/-- Definitional expansion of `PaperLib.MeasureTheory.centeredClosedCube`. -/
theorem centeredClosedCube_def (d : ℕ) (L : ℝ) :
    centeredClosedCube d L =
      {x : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, x j ∈ Set.Icc (-L) L} := by rfl

/-- Coordinatewise membership equivalence for `PaperLib.MeasureTheory.centeredClosedCube`. -/
@[grind =]
theorem mem_centeredClosedCube_iff {d : ℕ} {L : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ centeredClosedCube d L ↔ ∀ j : Fin d, x j ∈ Set.Icc (-L) L := Iff.rfl

/-- Every centered closed cube `centeredClosedCube d L` is Borel measurable. -/
theorem measurableSet_centeredClosedCube (d : ℕ) (L : ℝ) :
    MeasurableSet (centeredClosedCube d L) := by
  have heq : centeredClosedCube d L =
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-L) L) := by
    ext x
    exact ⟨fun h j _ ↦ h j, fun h j ↦ h j trivial⟩
  rw [heq]
  exact (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)

/-- For `0 ≤ L`, the Lebesgue volume of `centeredClosedCube d L` is `(2 * L) ^ d`. -/
theorem volume_centeredClosedCube {d : ℕ} {L : ℝ} (hL : 0 ≤ L) :
    volume (centeredClosedCube d L) = ENNReal.ofReal ((2 * L) ^ d) := by
  have heq : centeredClosedCube d L =
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
        Set.Icc (fun _ : Fin d ↦ -L) (fun _ : Fin d ↦ L) := by
    ext x
    exact ⟨fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩,
      fun h j ↦ ⟨h.1 j, h.2 j⟩⟩
  rw [heq, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp only [sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity)]

/-- The centered-cube upper density `limsup_{L → ∞} vol(B ∩ [-L, L]^d) / (2 * L)^d` of a subset
`B ⊆ ℝ^d`. -/
noncomputable def upperCubeDensity {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  Filter.limsup (fun L : ℝ ↦ (volume (B ∩ centeredClosedCube d L)).toReal / (2 * L) ^ d)
    Filter.atTop

/-- Definitional expansion of `PaperLib.MeasureTheory.upperCubeDensity`. -/
theorem upperCubeDensity_def {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d))) :
    upperCubeDensity B =
      Filter.limsup (fun L : ℝ ↦ (volume (B ∩ centeredClosedCube d L)).toReal / (2 * L) ^ d)
        Filter.atTop := by rfl

private theorem cubeRatio_nonneg {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d))) {L : ℝ}
    (hL : 0 ≤ L) :
    0 ≤ (volume (B ∩ centeredClosedCube d L)).toReal / (2 * L) ^ d :=
  div_nonneg ENNReal.toReal_nonneg (pow_nonneg (by positivity) d)

private theorem cubeRatio_le_one {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d))) {L : ℝ}
    (hL : 0 < L) :
    (volume (B ∩ centeredClosedCube d L)).toReal / (2 * L) ^ d ≤ 1 := by
  have hpos : 0 < (2 * L) ^ d := pow_pos (by positivity) d
  rw [div_le_one hpos]
  have hvol : volume (B ∩ centeredClosedCube d L) ≤ ENNReal.ofReal ((2 * L) ^ d) :=
    (measure_mono Set.inter_subset_right).trans (volume_centeredClosedCube hL.le).le
  have hfin : ENNReal.ofReal ((2 * L) ^ d) ≠ ⊤ := ENNReal.ofReal_ne_top
  exact (ENNReal.toReal_mono hfin hvol).trans_eq (ENNReal.toReal_ofReal hpos.le)

private theorem isBoundedUnder_le_cubeRatio {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d))) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun L : ℝ ↦ (volume (B ∩ centeredClosedCube d L)).toReal / (2 * L) ^ d) :=
  ⟨1, Filter.eventually_map.mpr <|
    Filter.eventually_atTop.mpr ⟨1, fun _ hL ↦ cubeRatio_le_one B (by linarith)⟩⟩

private theorem isCoboundedUnder_le_cubeRatio {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d))) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun L : ℝ ↦ (volume (B ∩ centeredClosedCube d L)).toReal / (2 * L) ^ d) :=
  Filter.IsCoboundedUnder.of_frequently_ge
    ((Filter.eventually_atTop.mpr ⟨0, fun _ hL ↦ cubeRatio_nonneg B hL⟩).frequently)

private theorem isBoundedUnder_ge_cubeRatio {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d))) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun L : ℝ ↦ (volume (B ∩ centeredClosedCube d L)).toReal / (2 * L) ^ d) :=
  ⟨0, Filter.eventually_map.mpr <|
    Filter.eventually_atTop.mpr ⟨0, fun _ hL ↦ cubeRatio_nonneg B hL⟩⟩

/-- Centered-cube upper density is always nonnegative. -/
theorem upperCubeDensity_nonneg {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ upperCubeDensity B :=
  Filter.le_limsup_of_frequently_le
    ((Filter.eventually_atTop.mpr ⟨0, fun _ hL ↦ cubeRatio_nonneg B hL⟩).frequently)
    (isBoundedUnder_le_cubeRatio B)

/-- Centered-cube upper density never exceeds `1`. -/
theorem upperCubeDensity_le_one {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d))) :
    upperCubeDensity B ≤ 1 :=
  Filter.limsup_le_of_le (isCoboundedUnder_le_cubeRatio B)
    (Filter.eventually_atTop.mpr ⟨1, fun _ hL ↦ cubeRatio_le_one B (by linarith)⟩)

/-- The empty set has centered-cube upper density `0`. -/
@[simp, grind =]
theorem upperCubeDensity_empty (d : ℕ) :
    upperCubeDensity (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  simp [upperCubeDensity, Filter.limsup_const]

/-- The ambient Euclidean space `ℝ^d` has centered-cube upper density `1`. -/
@[simp, grind =]
theorem upperCubeDensity_univ (d : ℕ) :
    upperCubeDensity (Set.univ : Set (EuclideanSpace ℝ (Fin d))) = 1 := by
  have hev : (fun L : ℝ ↦ (volume ((Set.univ : Set (EuclideanSpace ℝ (Fin d))) ∩
        centeredClosedCube d L)).toReal / (2 * L) ^ d) =ᶠ[Filter.atTop] fun _ ↦ (1 : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun L hL ↦ ?_⟩
    have hpos : 0 < (2 * L) ^ d := pow_pos (by linarith) d
    dsimp only
    rw [Set.univ_inter, volume_centeredClosedCube (by linarith), ENNReal.toReal_ofReal hpos.le,
      div_self hpos.ne']
  rw [upperCubeDensity, Filter.limsup_congr hev, Filter.limsup_const]

/-- Null-modification invariance of centered-cube upper density: sets agreeing `volume`-almost
everywhere have identical upper cube density. -/
theorem upperCubeDensity_congr_ae {d : ℕ} {B₁ B₂ : Set (EuclideanSpace ℝ (Fin d))}
    (h : B₁ =ᵐ[volume] B₂) :
    upperCubeDensity B₁ = upperCubeDensity B₂ := by
  simp only [upperCubeDensity]
  congr 1
  ext L
  rw [measure_congr (h.inter Filter.EventuallyEqSet.rfl)]

/-- Finite subadditivity of `Filter.limsup` for a `Finset` sum of real functions uniformly
eventually bounded in `[0, 1]` along `Filter.atTop`. -/
private theorem limsup_finset_sum_le_of_unit_bounds {ι : Type*} (s : Finset ι) (u : ι → ℝ → ℝ)
    (h0 : ∀ i ∈ s, ∀ᶠ L : ℝ in Filter.atTop, 0 ≤ u i L)
    (h1 : ∀ i ∈ s, ∀ᶠ L : ℝ in Filter.atTop, u i L ≤ 1) :
    Filter.limsup (fun L : ℝ ↦ ∑ i ∈ s, u i L) Filter.atTop ≤
      ∑ i ∈ s, Filter.limsup (u i) Filter.atTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Filter.limsup_const]
  | @insert a s ha ih =>
    have ha0 : ∀ᶠ L : ℝ in Filter.atTop, 0 ≤ u a L := h0 a (Finset.mem_insert_self a s)
    have ha1 : ∀ᶠ L : ℝ in Filter.atTop, u a L ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, ∀ᶠ L : ℝ in Filter.atTop, 0 ≤ u i L :=
      fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, ∀ᶠ L : ℝ in Filter.atTop, u i L ≤ 1 :=
      fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi)
    have ha_ge : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (u a) :=
      ⟨0, Filter.eventually_map.mpr ha0⟩
    have ha_le : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (u a) :=
      ⟨1, Filter.eventually_map.mpr ha1⟩
    have hs_nonneg : ∀ᶠ L : ℝ in Filter.atTop, 0 ≤ ∑ i ∈ s, u i L := by
      have hall : ∀ᶠ L : ℝ in Filter.atTop, ∀ i : s, 0 ≤ u i.1 L :=
        Filter.eventually_all.mpr fun i ↦ hs0 i.1 i.2
      exact hall.mono fun L hL ↦ by
        rw [← Finset.sum_attach s]
        exact Finset.sum_nonneg fun i _ ↦ hL i
    have hs_upper : ∀ᶠ L : ℝ in Filter.atTop, ∑ i ∈ s, u i L ≤ s.card := by
      have hall : ∀ᶠ L : ℝ in Filter.atTop, ∀ i : s, u i.1 L ≤ 1 :=
        Filter.eventually_all.mpr fun i ↦ hs1 i.1 i.2
      exact hall.mono fun L hL ↦ by
        rw [← Finset.sum_attach s]
        calc
          ∑ i ∈ s.attach, u i.1 L ≤ ∑ _i ∈ s.attach, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ hL i
          _ = s.card := by simp
    have hsum_cob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun L ↦ ∑ i ∈ s, u i L) :=
      Filter.IsCoboundedUnder.of_frequently_ge hs_nonneg.frequently
    have hsum_le : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun L ↦ ∑ i ∈ s, u i L) :=
      ⟨s.card, Filter.eventually_map.mpr hs_upper⟩
    simp_rw [Finset.sum_insert ha]
    exact (limsup_add_le ha_ge ha_le hsum_cob hsum_le).trans
      (add_le_add_right (ih hs0 hs1) _)

/-- Conull covering upper-density bound: if `k` Lebesgue-measurable subsets `C : Fin k → Set (ℝ^d)`
have conull union (`volume (⋃ i, C i)ᶜ = 0`), then `1 ≤ ∑ i, upperCubeDensity (C i)`. -/
theorem one_le_sum_upperCubeDensity_of_ae_univ {d k : ℕ}
    {C : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    (hC : ∀ i : Fin k, NullMeasurableSet (C i) volume)
    (huniv : volume (⋃ i : Fin k, C i)ᶜ = 0) :
    1 ≤ ∑ i : Fin k, upperCubeDensity (C i) := by
  choose M _ _ hM_ae using fun i ↦ (hC i).exists_measurable_subset_ae_eq
  have hM_univ : volume (⋃ i : Fin k, M i)ᶜ = 0 := by
    have hsub : (⋃ i : Fin k, M i)ᶜ ⊆ (⋃ i : Fin k, C i)ᶜ ∪ ⋃ i : Fin k, C i \ M i := by
      intro x hx
      by_cases hxC : x ∈ ⋃ i, C i
      · rcases Set.mem_iUnion.mp hxC with ⟨i, hxi⟩
        exact Or.inr (Set.mem_iUnion.mpr ⟨i, hxi, fun hxM ↦ hx (Set.mem_iUnion.mpr ⟨i, hxM⟩)⟩)
      · exact Or.inl hxC
    refine nonpos_iff_eq_zero.mp ?_
    calc
      volume (⋃ i, M i)ᶜ ≤ volume ((⋃ i, C i)ᶜ ∪ ⋃ i, C i \ M i) := measure_mono hsub
      _ ≤ volume (⋃ i, C i)ᶜ + volume (⋃ i, C i \ M i) := measure_union_le _ _
      _ = volume (⋃ i, C i \ M i) := by rw [huniv, zero_add]
      _ ≤ ∑ i : Fin k, volume (C i \ M i) := measure_iUnion_fintype_le volume _
      _ = 0 := Finset.sum_eq_zero fun i _ ↦ ae_subset.mp (hM_ae i).symm.subset
  let u : Fin k → ℝ → ℝ :=
    fun i L ↦ (volume (M i ∩ centeredClosedCube d L)).toReal / (2 * L) ^ d
  have hsum_ge_one : ∀ᶠ L : ℝ in Filter.atTop, 1 ≤ ∑ i : Fin k, u i L := by
    refine Filter.eventually_atTop.mpr ⟨1, fun L hL ↦ ?_⟩
    have hL0 : 0 < L := by linarith
    have hpos : 0 < (2 * L) ^ d := pow_pos (by positivity) d
    have hsub : centeredClosedCube d L ⊆ (⋃ i, M i)ᶜ ∪ ⋃ i, M i ∩ centeredClosedCube d L := by
      intro x hx
      by_cases hxU : x ∈ ⋃ i, M i
      · rcases Set.mem_iUnion.mp hxU with ⟨i, hxi⟩
        exact Or.inr (Set.mem_iUnion.mpr ⟨i, hxi, hx⟩)
      · exact Or.inl hxU
    have hvol_le : ENNReal.ofReal ((2 * L) ^ d) ≤
        ∑ i : Fin k, volume (M i ∩ centeredClosedCube d L) := by
      calc
        ENNReal.ofReal ((2 * L) ^ d) = volume (centeredClosedCube d L) :=
          (volume_centeredClosedCube hL0.le).symm
        _ ≤ volume ((⋃ i, M i)ᶜ ∪ ⋃ i, M i ∩ centeredClosedCube d L) := measure_mono hsub
        _ ≤ volume (⋃ i, M i)ᶜ + volume (⋃ i, M i ∩ centeredClosedCube d L) :=
          measure_union_le _ _
        _ = volume (⋃ i, M i ∩ centeredClosedCube d L) := by rw [hM_univ, zero_add]
        _ ≤ ∑ i : Fin k, volume (M i ∩ centeredClosedCube d L) :=
          measure_iUnion_fintype_le volume _
    have hterm_ne_top : ∀ i : Fin k, volume (M i ∩ centeredClosedCube d L) ≠ ⊤ := fun i ↦
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((measure_mono Set.inter_subset_right).trans (volume_centeredClosedCube hL0.le).le)
    have hsum_ne_top : (∑ i : Fin k, volume (M i ∩ centeredClosedCube d L)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun i _ ↦ hterm_ne_top i
    have hreal_le : (2 * L) ^ d ≤
        ∑ i : Fin k, (volume (M i ∩ centeredClosedCube d L)).toReal := by
      have h1 := ENNReal.toReal_mono hsum_ne_top hvol_le
      rwa [ENNReal.toReal_ofReal hpos.le,
        ENNReal.toReal_sum (fun i _ ↦ hterm_ne_top i)] at h1
    rw [← Finset.sum_div, one_le_div hpos]
    exact hreal_le
  have hsum_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun L ↦ ∑ i : Fin k, u i L) := by
    refine ⟨k, Filter.eventually_map.mpr ?_⟩
    refine Filter.eventually_atTop.mpr ⟨1, fun L hL ↦ ?_⟩
    calc
      ∑ i : Fin k, u i L ≤ ∑ _i : Fin k, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ cubeRatio_le_one (M i) (by linarith)
      _ = k := by simp
  calc
    (1 : ℝ) ≤ Filter.limsup (fun L ↦ ∑ i : Fin k, u i L) Filter.atTop :=
      Filter.le_limsup_of_frequently_le hsum_ge_one.frequently hsum_bdd
    _ ≤ ∑ i : Fin k, Filter.limsup (u i) Filter.atTop :=
      limsup_finset_sum_le_of_unit_bounds Finset.univ u
        (fun i _ ↦ Filter.eventually_atTop.mpr ⟨0, fun _ hL ↦ cubeRatio_nonneg (M i) hL⟩)
        (fun i _ ↦ Filter.eventually_atTop.mpr ⟨1, fun _ hL ↦ cubeRatio_le_one (M i) (by linarith)⟩)
    _ = ∑ i : Fin k, upperCubeDensity (M i) := rfl
    _ = ∑ i : Fin k, upperCubeDensity (C i) :=
      Finset.sum_congr rfl fun i _ ↦ upperCubeDensity_congr_ae (hM_ae i)

/-- The maximum centered-cube upper density `m_1(ℝ^d)` over all Lebesgue-measurable
unit-distance-avoiding subsets of `ℝ^d`. -/
noncomputable def maxUnitAvoidingDensity (d : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ B : Set (EuclideanSpace ℝ (Fin d)),
    NullMeasurableSet B volume ∧
      (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin d))).IsIndepSet B ∧
      r = upperCubeDensity B}

/-- Definitional expansion of `PaperLib.MeasureTheory.maxUnitAvoidingDensity`. -/
theorem maxUnitAvoidingDensity_def (d : ℕ) :
    maxUnitAvoidingDensity d =
      sSup {r : ℝ | ∃ B : Set (EuclideanSpace ℝ (Fin d)),
        NullMeasurableSet B volume ∧
          (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin d))).IsIndepSet B ∧
          r = upperCubeDensity B} := by rfl

private theorem nonempty_unitAvoidingDensities (d : ℕ) :
    {r : ℝ | ∃ B : Set (EuclideanSpace ℝ (Fin d)),
      NullMeasurableSet B volume ∧
        (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin d))).IsIndepSet B ∧
        r = upperCubeDensity B}.Nonempty :=
  ⟨0, ∅, MeasurableSet.empty.nullMeasurableSet, Set.pairwise_empty _,
    (upperCubeDensity_empty d).symm⟩

private theorem bddAbove_unitAvoidingDensities (d : ℕ) :
    BddAbove {r : ℝ | ∃ B : Set (EuclideanSpace ℝ (Fin d)),
      NullMeasurableSet B volume ∧
        (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin d))).IsIndepSet B ∧
        r = upperCubeDensity B} :=
  ⟨1, fun _ ⟨B, _, _, hr⟩ ↦ hr ▸ upperCubeDensity_le_one B⟩

/-- Every Lebesgue-measurable unit-distance-avoiding subset of `ℝ^d` has upper cube density at
most `maxUnitAvoidingDensity d`. -/
theorem upperCubeDensity_le_maxUnitAvoidingDensity {d : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin d))} (hmeas : NullMeasurableSet B volume)
    (hindep : (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin d))).IsIndepSet B) :
    upperCubeDensity B ≤ maxUnitAvoidingDensity d :=
  le_csSup (bddAbove_unitAvoidingDensities d) ⟨B, hmeas, hindep, rfl⟩

/-- `maxUnitAvoidingDensity d` is nonnegative for every dimension `d`. -/
theorem maxUnitAvoidingDensity_nonneg (d : ℕ) : 0 ≤ maxUnitAvoidingDensity d := by
  simpa [upperCubeDensity_empty] using
    upperCubeDensity_le_maxUnitAvoidingDensity (d := d) (B := ∅)
      MeasurableSet.empty.nullMeasurableSet (Set.pairwise_empty _)

/-- `maxUnitAvoidingDensity d` is at most `1` for every dimension `d`. -/
theorem maxUnitAvoidingDensity_le_one (d : ℕ) : maxUnitAvoidingDensity d ≤ 1 :=
  csSup_le (nonempty_unitAvoidingDensities d) fun _ ⟨B, _, _, hr⟩ ↦ hr ▸ upperCubeDensity_le_one B

/-- Restricting the supremum in `maxUnitAvoidingDensity d` from Lebesgue-measurable sets to Borel
sets produces the same value via Borel kernels `B' ⊆ B`. -/
theorem maxUnitAvoidingDensity_eq_sSup_measurableSet (d : ℕ) :
    maxUnitAvoidingDensity d =
      sSup {r : ℝ | ∃ B : Set (EuclideanSpace ℝ (Fin d)),
        MeasurableSet B ∧
          (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin d))).IsIndepSet B ∧
          r = upperCubeDensity B} := by
  let S_borel : Set ℝ := {r : ℝ | ∃ B : Set (EuclideanSpace ℝ (Fin d)),
    MeasurableSet B ∧
      (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin d))).IsIndepSet B ∧
      r = upperCubeDensity B}
  have hne : S_borel.Nonempty :=
    ⟨0, ∅, MeasurableSet.empty, Set.pairwise_empty _, (upperCubeDensity_empty d).symm⟩
  have hbdd : BddAbove S_borel :=
    ⟨1, fun _ ⟨B, _, _, hr⟩ ↦ hr ▸ upperCubeDensity_le_one B⟩
  apply le_antisymm
  · refine csSup_le (nonempty_unitAvoidingDensities d) ?_
    rintro r ⟨B, hmeas, hindep, rfl⟩
    obtain ⟨B', hB'_sub, hB'_meas, hB'_ae⟩ := hmeas.exists_measurable_subset_ae_eq
    have hB'_indep : (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin d))).IsIndepSet B' :=
      hindep.mono hB'_sub
    rw [upperCubeDensity_congr_ae hB'_ae.symm]
    exact le_csSup hbdd ⟨B', hB'_meas, hB'_indep, rfl⟩
  · refine csSup_le hne ?_
    rintro r ⟨B, hmeas, hindep, rfl⟩
    exact upperCubeDensity_le_maxUnitAvoidingDensity hmeas.nullMeasurableSet hindep

/-- Conull unit-avoiding covering bound: if `k` Lebesgue-measurable unit-distance-avoiding subsets
of `ℝ^d` have conull union (`volume (⋃ i, C i)ᶜ = 0`), then `1 ≤ k * maxUnitAvoidingDensity d`. -/
theorem one_le_mul_maxUnitAvoidingDensity_of_conull_indep {d k : ℕ}
    {C : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : ∀ i : Fin k, NullMeasurableSet (C i) volume)
    (hindep : ∀ i : Fin k,
      (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin d))).IsIndepSet (C i))
    (huniv : volume (⋃ i : Fin k, C i)ᶜ = 0) :
    1 ≤ (k : ℝ) * maxUnitAvoidingDensity d := by
  calc
    (1 : ℝ) ≤ ∑ i : Fin k, upperCubeDensity (C i) :=
      one_le_sum_upperCubeDensity_of_ae_univ hmeas huniv
    _ ≤ ∑ _i : Fin k, maxUnitAvoidingDensity d :=
      Finset.sum_le_sum fun i _ ↦ upperCubeDensity_le_maxUnitAvoidingDensity (hmeas i) (hindep i)
    _ = (k : ℝ) * maxUnitAvoidingDensity d := by simp

end Densities

end PaperLib.MeasureTheory
