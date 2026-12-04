module

public import PaperLib.SetTheory.Descriptive.CantorEngelking
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Bounded Gaps, Newhouse Thickness, Gap Presentations, and Binary Subdivision Trees

This module develops the foundational theory of bounded gaps, Newhouse bridges, Newhouse thickness,
gap presentations with lateral thicknesses, and binary interval subdivision trees for subsets of
`ℝ`:

1. **Bounded gaps and set reflection (`PaperLib.Topology.IsBoundedGap`,
   `PaperLib.Topology.reflectSet`)**:
   characterization and pairwise disjointness of bounded gaps, existence of an enclosing bounded
   gap around any point of `Cᶜ` bracketed by elements of a closed set `C`, reflection symmetry
   `y ↦ x - y` (preserving closedness, Cantor sets, and bounded gaps), and finiteness of bounded
   gaps of length `> δ > 0` contained in any bounded interval `[L, U]`.
2. **Gap lengths and maximum gap (`PaperLib.Topology.gapLengths`, `PaperLib.Topology.maxgap`)**:
   attainment and positivity of `maxgap C` for every Cantor set `C ⊆ ℝ`, and reflection invariance
   `maxgap (reflectSet x C) = maxgap C`.
3. **Newhouse bridges, Newhouse thickness, and binary subdivision trees
   (`PaperLib.Topology.IsNewhouseBridge`, `PaperLib.Topology.bridgeLength`,
   `PaperLib.Topology.newhouseThickness`, `PaperLib.Topology.BinarySubdivisionTree`)**:
   extended-nonnegative-real (`ℝ≥0∞`) bridge lengths and thickness (handling both bounded and
   unbounded subsets without totalization artifacts), reflection invariance, characterization of
   thickness lower bounds, the bridge-crossing lemmas
   (`exists_isBoundedGap_right_of_le_bridgeLength`, `exists_isBoundedGap_left_of_le_bridgeLength`),
   laminar retained-interval comparison, and `PaperLib.Topology.BinarySubdivisionTree` with a
   concrete middle-third Cantor tree instance.
4. **Gap presentations and lateral thicknesses (`PaperLib.Topology.GapPresentation`)**:
   enumerations of bounded gaps, presentation bridges (`GapPresentation.presBridge`), left and right
   lateral thicknesses (`GapPresentation.leftLateralThickness`,
   `GapPresentation.rightLateralThickness`), reflection symmetry swapping left and right lateral
   thicknesses, and presentation bridge-crossing lemmas.

## Main declarations

- `PaperLib.Topology.IsBoundedGap`, `PaperLib.Topology.isBoundedGap_def`,
  `PaperLib.Topology.isBoundedGap_iff`, `PaperLib.Topology.IsBoundedGap.disjoint`,
  `PaperLib.Topology.exists_isBoundedGap_of_not_mem`, `PaperLib.Topology.reflectSet`,
  `PaperLib.Topology.mem_reflectSet`, `PaperLib.Topology.isClosed_reflectSet`,
  `PaperLib.Topology.isCantorSet_reflectSet`, `PaperLib.Topology.IsBoundedGap.reflectSet`,
  `PaperLib.Topology.setOf_isBoundedGap_sub_Icc_finite`.
- `PaperLib.Topology.gapLengths`, `PaperLib.Topology.mem_gapLengths`, `PaperLib.Topology.maxgap`,
  `PaperLib.Topology.exists_isBoundedGap_maxgap_of_isCantorSet`,
  `PaperLib.Topology.maxgap_pos_of_isCantorSet`, `PaperLib.Topology.maxgap_reflectSet`.
- `PaperLib.Topology.IsNewhouseBridge`, `PaperLib.Topology.isNewhouseBridge_true_iff`,
  `PaperLib.Topology.isNewhouseBridge_false_iff`, `PaperLib.Topology.bridgeLength`,
  `PaperLib.Topology.newhouseThickness`, `PaperLib.Topology.bridgeLength_reflectSet`,
  `PaperLib.Topology.newhouseThickness_reflectSet`,
  `PaperLib.Topology.le_newhouseThickness_of_forall`,
  `PaperLib.Topology.newhouseThickness_mul_le_bridgeLength`,
  `PaperLib.Topology.exists_isBoundedGap_right_of_le_bridgeLength`,
  `PaperLib.Topology.exists_isBoundedGap_left_of_le_bridgeLength`,
  `PaperLib.Topology.ofReal_mul_le_bridgeLength_of_retained`,
  `PaperLib.Topology.BinarySubdivisionTree`.
- `PaperLib.Topology.GapPresentation`, `PaperLib.Topology.GapPresentation.presBridge`,
  `PaperLib.Topology.GapPresentation.leftLateralThickness`,
  `PaperLib.Topology.GapPresentation.rightLateralThickness`,
  `PaperLib.Topology.GapPresentation.reflect`.
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace PaperLib.Topology

section BoundedGaps

/-- A pair `(a, b)` is a **bounded gap** of `C ⊆ ℝ` (`PaperLib.Topology.IsBoundedGap C a b`) if
`a < b`, both endpoints `a` and `b` belong to `C`, and the open interval `(a, b)` is disjoint
from `C`. -/
def IsBoundedGap (C : Set ℝ) (a b : ℝ) : Prop :=
  a < b ∧ a ∈ C ∧ b ∈ C ∧ Set.Ioo a b ⊆ Cᶜ

/-- Definitional unfolding of `PaperLib.Topology.IsBoundedGap`. -/
lemma isBoundedGap_def (C : Set ℝ) (a b : ℝ) :
    IsBoundedGap C a b = (a < b ∧ a ∈ C ∧ b ∈ C ∧ Set.Ioo a b ⊆ Cᶜ) := by rfl

/-- Characterization of `PaperLib.Topology.IsBoundedGap`. -/
@[grind =]
theorem isBoundedGap_iff {C : Set ℝ} {a b : ℝ} :
    IsBoundedGap C a b ↔ a < b ∧ a ∈ C ∧ b ∈ C ∧ Set.Ioo a b ⊆ Cᶜ := Iff.rfl

/-- A bounded gap `(a, b)` satisfies `a < b`. -/
theorem IsBoundedGap.lt {C : Set ℝ} {a b : ℝ} (h : IsBoundedGap C a b) : a < b :=
  h.1

/-- The left endpoint of a bounded gap of `C` belongs to `C`. -/
theorem IsBoundedGap.left_mem {C : Set ℝ} {a b : ℝ} (h : IsBoundedGap C a b) : a ∈ C :=
  h.2.1

/-- The right endpoint of a bounded gap of `C` belongs to `C`. -/
theorem IsBoundedGap.right_mem {C : Set ℝ} {a b : ℝ} (h : IsBoundedGap C a b) : b ∈ C :=
  h.2.2.1

/-- The open interval of a bounded gap of `C` is contained in `Cᶜ`. -/
theorem IsBoundedGap.Ioo_subset_compl {C : Set ℝ} {a b : ℝ} (h : IsBoundedGap C a b) :
    Set.Ioo a b ⊆ Cᶜ :=
  h.2.2.2

/-- No point in the open interval of a bounded gap of `C` belongs to `C`. -/
theorem IsBoundedGap.not_mem_of_mem_Ioo {C : Set ℝ} {a b x : ℝ} (h : IsBoundedGap C a b)
    (hx : x ∈ Set.Ioo a b) : x ∉ C :=
  h.2.2.2 hx

/-- Distinct bounded gaps of the same set `C ⊆ ℝ` have disjoint open intervals. -/
theorem IsBoundedGap.disjoint {C : Set ℝ} {a₁ b₁ a₂ b₂ : ℝ} (h₁ : IsBoundedGap C a₁ b₁)
    (h₂ : IsBoundedGap C a₂ b₂) (hne : (a₁, b₁) ≠ (a₂, b₂)) :
    Disjoint (Set.Ioo a₁ b₁) (Set.Ioo a₂ b₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have ha : a₁ = a₂ := by
    rcases lt_trichotomy a₁ a₂ with hlt | rfl | hlt
    · exact False.elim (h₁.not_mem_of_mem_Ioo ⟨hlt, hx₂.1.trans hx₁.2⟩ h₂.left_mem)
    · rfl
    · exact False.elim (h₂.not_mem_of_mem_Ioo ⟨hlt, hx₁.1.trans hx₂.2⟩ h₁.left_mem)
  have hb : b₁ = b₂ := by
    rcases lt_trichotomy b₁ b₂ with hlt | rfl | hlt
    · exact False.elim (h₂.not_mem_of_mem_Ioo ⟨hx₂.1.trans hx₁.2, hlt⟩ h₁.right_mem)
    · rfl
    · exact False.elim (h₁.not_mem_of_mem_Ioo ⟨hx₁.1.trans hx₂.2, hlt⟩ h₂.right_mem)
  exact hne (Prod.ext ha hb)

/-- Two bounded gaps of `C` sharing a point of their open intervals are identical. -/
private lemma IsBoundedGap.eq_of_mem_Ioo {C : Set ℝ} {a₁ b₁ a₂ b₂ x : ℝ}
    (h₁ : IsBoundedGap C a₁ b₁) (h₂ : IsBoundedGap C a₂ b₂)
    (hx₁ : x ∈ Set.Ioo a₁ b₁) (hx₂ : x ∈ Set.Ioo a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  by_contra hne
  have hne' : (a₁, b₁) ≠ (a₂, b₂) := fun h ↦ hne ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  exact (Set.disjoint_left.mp (h₁.disjoint h₂ hne')) hx₁ hx₂

/-- If `C ⊆ ℝ` is closed and `x ∉ C` lies between `l ∈ C` and `u ∈ C`, then `x` belongs to a
bounded gap `(a, b)` of `C` contained in `[l, u]`. -/
theorem exists_isBoundedGap_of_not_mem {C : Set ℝ} (hC : IsClosed C) {x l u : ℝ}
    (hl : l ∈ C) (hu : u ∈ C) (hx_not : x ∉ C) (hlu : l ≤ x ∧ x ≤ u) :
    ∃ a b, IsBoundedGap C a b ∧ x ∈ Set.Ioo a b ∧ l ≤ a ∧ b ≤ u := by
  let S₁ : Set ℝ := C ∩ Set.Iic x
  let S₂ : Set ℝ := C ∩ Set.Ici x
  have hS₁_ne : S₁.Nonempty := ⟨l, hl, hlu.1⟩
  have hS₂_ne : S₂.Nonempty := ⟨u, hu, hlu.2⟩
  have hS₁_bdd : BddAbove S₁ := ⟨x, fun _ hy ↦ hy.2⟩
  have hS₂_bdd : BddBelow S₂ := ⟨x, fun _ hy ↦ hy.2⟩
  let a : ℝ := sSup S₁
  let b : ℝ := sInf S₂
  have ha_mem : a ∈ S₁ := (hC.inter isClosed_Iic).csSup_mem hS₁_ne hS₁_bdd
  have hb_mem : b ∈ S₂ := (hC.inter isClosed_Ici).csInf_mem hS₂_ne hS₂_bdd
  have hax : a < x := lt_of_le_of_ne ha_mem.2 fun h ↦ hx_not (h ▸ ha_mem.1)
  have hxb : x < b := lt_of_le_of_ne hb_mem.2 fun h ↦ hx_not (h.symm ▸ hb_mem.1)
  refine ⟨a, b, ⟨hax.trans hxb, ha_mem.1, hb_mem.1, fun y hy hyC ↦ ?_⟩,
    ⟨hax, hxb⟩, le_csSup hS₁_bdd ⟨hl, hlu.1⟩, csInf_le hS₂_bdd ⟨hu, hlu.2⟩⟩
  rcases lt_trichotomy y x with hyx | rfl | hyx
  · exact absurd (le_csSup hS₁_bdd ⟨hyC, hyx.le⟩) (not_le_of_gt hy.1)
  · exact hx_not hyC
  · exact absurd (csInf_le hS₂_bdd ⟨hyC, hyx.le⟩) (not_le_of_gt hy.2)

/-- Reflection of a subset `C ⊆ ℝ` across `x / 2`, sending `y` to `x - y`. -/
def reflectSet (x : ℝ) (C : Set ℝ) : Set ℝ :=
  (fun y ↦ x - y) ⁻¹' C

/-- Definitional unfolding of `PaperLib.Topology.reflectSet`. -/
lemma reflectSet_def (x : ℝ) (C : Set ℝ) :
    reflectSet x C = (fun y ↦ x - y) ⁻¹' C := by rfl

/-- Membership characterization for `PaperLib.Topology.reflectSet`. -/
@[simp, grind =]
theorem mem_reflectSet {x : ℝ} {C : Set ℝ} {y : ℝ} :
    y ∈ reflectSet x C ↔ x - y ∈ C := Iff.rfl

/-- Reflection preserves closed subsets of `ℝ`. -/
theorem isClosed_reflectSet {C : Set ℝ} (hC : IsClosed C) (x : ℝ) :
    IsClosed (reflectSet x C) :=
  hC.preimage (continuous_const.sub continuous_id)

/-- Reflection preserves Cantor sets in `ℝ`. -/
theorem isCantorSet_reflectSet {C : Set ℝ}
    (hC : Descriptive.IsCantorSet C) (x : ℝ) :
    Descriptive.IsCantorSet (reflectSet x C) :=
  ((Homeomorph.subLeft x).isCantorSet_preimage_iff (C := C)).mpr hC

/-- Reflection maps bounded gaps `(a, b)` of `C` bijectively onto bounded gaps `(x - b, x - a)` of
`reflectSet x C`. -/
theorem IsBoundedGap.reflectSet {C : Set ℝ} (x : ℝ) {a b : ℝ} :
    IsBoundedGap C a b ↔ IsBoundedGap (PaperLib.Topology.reflectSet x C) (x - b) (x - a) := by
  simp only [isBoundedGap_iff, mem_reflectSet, sub_sub_cancel]
  refine ⟨fun ⟨hab, ha, hb, hsub⟩ ↦ ⟨by linarith, hb, ha, fun y hy ↦ ?_⟩,
    fun ⟨hab, hb, ha, hsub⟩ ↦ ⟨by linarith, ha, hb, fun y hy ↦ ?_⟩⟩
  · exact hsub ⟨by linarith [hy.2], by linarith [hy.1]⟩
  · have hy' : x - y ∈ PaperLib.Topology.reflectSet x C → False := fun h ↦
      hsub ⟨by linarith [hy.2], by linarith [hy.1]⟩ h
    simpa [mem_reflectSet, sub_sub_cancel] using hy'

/-- Disjointness of `Icc u v` and `Ioo a b` is preserved by reflection `y ↦ x - y`. -/
private lemma disjoint_Icc_Ioo_reflect (x u v a b : ℝ) :
    Disjoint (Set.Icc (x - v) (x - u)) (Set.Ioo (x - b) (x - a)) ↔
      Disjoint (Set.Icc u v) (Set.Ioo a b) := by
  simp only [Set.disjoint_left, Set.mem_Icc, Set.mem_Ioo]
  refine ⟨fun h z hzu hzab ↦
    False.elim (h (a := x - z) ⟨by linarith [hzu.2], by linarith [hzu.1]⟩
      ⟨by linarith [hzab.2], by linarith [hzab.1]⟩),
    fun h z hzu hzab ↦
    False.elim (h (a := x - z) ⟨by linarith [hzu.2], by linarith [hzu.1]⟩
      ⟨by linarith [hzab.2], by linarith [hzab.1]⟩)⟩

/-- For any `δ > 0` and any bounded interval `[L, U]`, the set of bounded gaps `(a, b)` of `C`
contained in `[L, U]` with length `b - a > δ` is finite. -/
theorem setOf_isBoundedGap_sub_Icc_finite {C : Set ℝ} {L U δ : ℝ} (hδ : 0 < δ) :
    {p : ℝ × ℝ | IsBoundedGap C p.1 p.2 ∧ L ≤ p.1 ∧ p.2 ≤ U ∧ δ < p.2 - p.1}.Finite := by
  let S : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | IsBoundedGap C p.1 p.2 ∧ L ≤ p.1 ∧ p.2 ≤ U ∧ δ < p.2 - p.1}
  let N : ℕ := Nat.floor ((U - L) / δ) + 1
  let f : S → Set.Iio N := fun p ↦
    ⟨Nat.floor ((p.1.1 - L) / δ), Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (by linarith [p.2.2.1, p.2.2.2.1, p.2.2.2.2]) hδ.le))⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ heq
    have hfl : Nat.floor ((a₁ - L) / δ) = Nat.floor ((a₂ - L) / δ) :=
      congrArg Subtype.val heq
    by_contra hne
    have hne' : (a₁, b₁) ≠ (a₂, b₂) := fun h ↦ hne (Subtype.ext h)
    have hdisj : Disjoint (Set.Ioo a₁ b₁) (Set.Ioo a₂ b₂) := h₁.1.disjoint h₂.1 hne'
    have hsep : b₁ ≤ a₂ ∨ b₂ ≤ a₁ := by
      by_contra hnot
      push Not at hnot
      let m := max a₁ a₂
      let M := min b₁ b₂
      have hmM : m < M := lt_min (max_lt h₁.1.lt hnot.1) (max_lt hnot.2 h₂.1.lt)
      have hz₁ : (m + M) / 2 ∈ Set.Ioo a₁ b₁ :=
        ⟨(le_max_left a₁ a₂).trans_lt (by linarith), (by linarith : (m + M) / 2 < M).trans_le
          (min_le_left b₁ b₂)⟩
      have hz₂ : (m + M) / 2 ∈ Set.Ioo a₂ b₂ :=
        ⟨(le_max_right a₁ a₂).trans_lt (by linarith), (by linarith : (m + M) / 2 < M).trans_le
          (min_le_right b₁ b₂)⟩
      exact (Set.disjoint_left.mp hdisj) hz₁ hz₂
    have hlt_step : ∀ u v : ℝ × ℝ, L ≤ u.1 → δ < u.2 - u.1 → u.2 ≤ v.1 →
        Nat.floor ((u.1 - L) / δ) < Nat.floor ((v.1 - L) / δ) := by
      intro u v huL huδ huv
      rw [Nat.floor_lt (div_nonneg (sub_nonneg.mpr huL) hδ.le)]
      have hdiv : (u.1 - L) / δ + 1 < (v.1 - L) / δ := by
        rw [div_add_one hδ.ne', div_lt_div_iff_of_pos_right hδ]
        linarith
      linarith [Nat.lt_floor_add_one ((v.1 - L) / δ)]
    rcases hsep with hle | hle
    · exact (hlt_step (a₁, b₁) (a₂, b₂) h₁.2.1 h₁.2.2.2 hle).ne hfl
    · exact (hlt_step (a₂, b₂) (a₁, b₁) h₂.2.1 h₂.2.2.2 hle).ne hfl.symm
  exact Set.finite_coe_iff.mp (Finite.of_injective f hf)

end BoundedGaps

section GapLengths

/-- The set of lengths `b - a` of bounded gaps `(a, b)` of `C ⊆ ℝ`. -/
def gapLengths (C : Set ℝ) : Set ℝ :=
  {l : ℝ | ∃ a b : ℝ, IsBoundedGap C a b ∧ l = b - a}

/-- Definitional unfolding of `PaperLib.Topology.gapLengths`. -/
lemma gapLengths_def (C : Set ℝ) :
    gapLengths C = {l : ℝ | ∃ a b : ℝ, IsBoundedGap C a b ∧ l = b - a} := by rfl

/-- Membership characterization for `PaperLib.Topology.gapLengths`. -/
@[simp, grind =]
theorem mem_gapLengths {C : Set ℝ} {l : ℝ} :
    l ∈ gapLengths C ↔ ∃ a b : ℝ, IsBoundedGap C a b ∧ l = b - a := Iff.rfl

/-- The supremum of the lengths of bounded gaps of `C ⊆ ℝ`. -/
noncomputable def maxgap (C : Set ℝ) : ℝ :=
  sSup (gapLengths C)

/-- Definitional unfolding of `PaperLib.Topology.maxgap`. -/
lemma maxgap_def (C : Set ℝ) :
    maxgap C = sSup (gapLengths C) := by rfl

/-- Every Cantor set in `ℝ` admits at least one bounded gap. -/
theorem exists_isBoundedGap_of_isCantorSet {C : Set ℝ}
    (hC : Descriptive.IsCantorSet C) :
    ∃ a b : ℝ, IsBoundedGap C a b := by
  obtain ⟨x₀, hx₀⟩ := hC.nonempty
  obtain ⟨y₀, ⟨-, hy₀⟩, hyx⟩ := preperfect_iff_nhds.mp hC.preperfect x₀ hx₀ Set.univ Filter.univ_mem
  let l := min y₀ x₀
  let u := max y₀ x₀
  have hl : l ∈ C := min_rec' (· ∈ C) hy₀ hx₀
  have hu : u ∈ C := max_rec' (· ∈ C) hy₀ hx₀
  have hlu : l < u := min_lt_max.mpr hyx
  have hx_not : ∃ x ∈ Set.Icc l u, x ∉ C := by
    by_contra hall
    push Not at hall
    have hsub : Set.Icc l u ⊆ C := fun x hx ↦ hall x hx
    have hss : (Set.Icc l u).Subsingleton :=
      hC.isTotallyDisconnected (Set.Icc l u) hsub isPreconnected_Icc
    exact hlu.ne (hss ⟨le_rfl, hlu.le⟩ ⟨hlu.le, le_rfl⟩)
  obtain ⟨x, hx_Icc, hxC⟩ := hx_not
  obtain ⟨a, b, hab, -⟩ := exists_isBoundedGap_of_not_mem hC.isClosed hl hu hxC hx_Icc
  exact ⟨a, b, hab⟩

/-- Every Cantor set `C ⊆ ℝ` has a bounded gap attaining `maxgap C`. -/
theorem exists_isBoundedGap_maxgap_of_isCantorSet {C : Set ℝ}
    (hC : Descriptive.IsCantorSet C) :
    ∃ a b : ℝ, IsBoundedGap C a b ∧ maxgap C = b - a ∧
      ∀ a' b', IsBoundedGap C a' b' → b' - a' ≤ b - a := by
  obtain ⟨a₀, b₀, hab₀⟩ := exists_isBoundedGap_of_isCantorSet hC
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : ℝ)).mp hC.isCompact.isBounded
  have hC_sub : ∀ z ∈ C, -r ≤ z ∧ z ≤ r := fun z hz ↦ by
    have hz' : |z| < r := by simpa [Real.dist_eq] using hr hz
    exact ⟨neg_le_of_abs_le hz'.le, le_of_abs_le hz'.le⟩
  have hne : (gapLengths C).Nonempty := ⟨b₀ - a₀, a₀, b₀, hab₀, rfl⟩
  have hbdd : BddAbove (gapLengths C) := by
    refine ⟨r - (-r), ?_⟩
    rintro l ⟨a, b, hab, rfl⟩
    linarith [(hC_sub a hab.left_mem).1, (hC_sub b hab.right_mem).2]
  have hpos_sup : 0 < maxgap C :=
    (sub_pos.mpr hab₀.lt).trans_le (le_csSup hbdd ⟨a₀, b₀, hab₀, rfl⟩)
  let δ : ℝ := maxgap C / 2
  have hδ : 0 < δ := half_pos hpos_sup
  let S : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | IsBoundedGap C p.1 p.2 ∧ -r ≤ p.1 ∧ p.2 ≤ r ∧ δ < p.2 - p.1}
  have hS_fin : S.Finite := setOf_isBoundedGap_sub_Icc_finite hδ
  obtain ⟨l₁, ⟨a₁, b₁, hab₁, rfl⟩, hl₁⟩ := exists_lt_of_lt_csSup hne (half_lt_self hpos_sup)
  have hS_ne : S.Nonempty :=
    ⟨(a₁, b₁), hab₁, (hC_sub a₁ hab₁.left_mem).1, (hC_sub b₁ hab₁.right_mem).2, hl₁⟩
  let T : Set ℝ := (fun p : ℝ × ℝ ↦ p.2 - p.1) '' S
  have hT_fin : T.Finite := hS_fin.image _
  have hT_ne : T.Nonempty := hS_ne.image _
  have hT_bdd : BddAbove T := hT_fin.bddAbove
  have hmax_mem : sSup T ∈ T := hT_fin.isClosed.csSup_mem hT_ne hT_bdd
  obtain ⟨⟨a, b⟩, habS, hab_eq⟩ := hmax_mem
  have hsup_eq : maxgap C = b - a := by
    dsimp only at hab_eq
    rw [hab_eq]
    refine le_antisymm (csSup_le hne ?_) (csSup_le hT_ne ?_)
    · rintro l ⟨a', b', hab', rfl⟩
      by_cases hlt : δ < b' - a'
      · exact le_csSup hT_bdd ⟨(a', b'), ⟨hab', (hC_sub a' hab'.left_mem).1,
          (hC_sub b' hab'.right_mem).2, hlt⟩, rfl⟩
      · exact (le_of_not_gt hlt).trans (habS.2.2.2.le.trans (le_csSup hT_bdd ⟨(a, b), habS, rfl⟩))
    · rintro l ⟨⟨a', b'⟩, hab'S, rfl⟩
      exact le_csSup hbdd ⟨a', b', hab'S.1, rfl⟩
  refine ⟨a, b, habS.1, hsup_eq, fun a' b' hab' ↦ ?_⟩
  rw [← hsup_eq]
  exact le_csSup hbdd ⟨a', b', hab', rfl⟩

/-- Every Cantor set `C ⊆ ℝ` has strictly positive `maxgap C`. -/
theorem maxgap_pos_of_isCantorSet {C : Set ℝ} (hC : Descriptive.IsCantorSet C) :
    0 < maxgap C := by
  obtain ⟨a, b, hab, hmax, _⟩ := exists_isBoundedGap_maxgap_of_isCantorSet hC
  rw [hmax]
  exact sub_pos.mpr hab.lt

/-- Reflection invariance of `maxgap`: `maxgap (reflectSet x C) = maxgap C`. -/
theorem maxgap_reflectSet {C : Set ℝ} (x : ℝ) :
    maxgap (reflectSet x C) = maxgap C := by
  have hgap : gapLengths (reflectSet x C) = gapLengths C := by
    ext l
    simp only [mem_gapLengths]
    refine ⟨fun ⟨a, b, hab, hl⟩ ↦ ⟨x - b, x - a, ?_, by linarith⟩,
      fun ⟨a, b, hab, hl⟩ ↦ ⟨x - b, x - a, (IsBoundedGap.reflectSet x).mp hab, by linarith⟩⟩
    have hab' : IsBoundedGap (reflectSet x C) (x - (x - a)) (x - (x - b)) := by
      simpa [sub_sub_cancel] using hab
    exact (IsBoundedGap.reflectSet x).mpr hab'
  simp only [maxgap_def, hgap]

end GapLengths

section NewhouseThickness

/-- A point `l : ℝ` defines a **Newhouse bridge** for the bounded gap `(a, b)` of `C ⊆ ℝ` on side
`isRight : Bool` (`PaperLib.Topology.IsNewhouseBridge C a b l isRight`) if:
- for `isRight = true`: `b ≤ l`, some element of `C` lies in `[l, ∞)`, and `[b, l]` is disjoint
  from every bounded gap `(a', b')` of `C` of length `b' - a' ≥ b - a`;
- for `isRight = false`: `l ≤ a`, some element of `C` lies in `(-∞, l]`, and `[l, a]` is disjoint
  from every bounded gap `(a', b')` of `C` of length `b' - a' ≥ b - a`. -/
def IsNewhouseBridge (C : Set ℝ) (a b l : ℝ) (isRight : Bool) : Prop :=
  if isRight then
    b ≤ l ∧ (∃ c ∈ C, l ≤ c) ∧
      ∀ a' b', IsBoundedGap C a' b' → b - a ≤ b' - a' →
        Disjoint (Set.Icc b l) (Set.Ioo a' b')
  else
    l ≤ a ∧ (∃ c ∈ C, c ≤ l) ∧
      ∀ a' b', IsBoundedGap C a' b' → b - a ≤ b' - a' →
        Disjoint (Set.Icc l a) (Set.Ioo a' b')

/-- Definitional unfolding of `PaperLib.Topology.IsNewhouseBridge`. -/
lemma isNewhouseBridge_def (C : Set ℝ) (a b l : ℝ) (isRight : Bool) :
    IsNewhouseBridge C a b l isRight =
      if isRight then
        b ≤ l ∧ (∃ c ∈ C, l ≤ c) ∧
          ∀ a' b', IsBoundedGap C a' b' → b - a ≤ b' - a' →
            Disjoint (Set.Icc b l) (Set.Ioo a' b')
      else
        l ≤ a ∧ (∃ c ∈ C, c ≤ l) ∧
          ∀ a' b', IsBoundedGap C a' b' → b - a ≤ b' - a' →
            Disjoint (Set.Icc l a) (Set.Ioo a' b') :=
  by rfl

/-- Characterization of right Newhouse bridges (`isRight = true`). -/
@[grind =]
theorem isNewhouseBridge_true_iff {C : Set ℝ} {a b l : ℝ} :
    IsNewhouseBridge C a b l true ↔
      b ≤ l ∧ (∃ c ∈ C, l ≤ c) ∧
        ∀ a' b', IsBoundedGap C a' b' → b - a ≤ b' - a' →
          Disjoint (Set.Icc b l) (Set.Ioo a' b') :=
  Iff.rfl

/-- Characterization of left Newhouse bridges (`isRight = false`). -/
@[grind =]
theorem isNewhouseBridge_false_iff {C : Set ℝ} {a b l : ℝ} :
    IsNewhouseBridge C a b l false ↔
      l ≤ a ∧ (∃ c ∈ C, c ≤ l) ∧
        ∀ a' b', IsBoundedGap C a' b' → b - a ≤ b' - a' →
          Disjoint (Set.Icc l a) (Set.Ioo a' b') :=
  Iff.rfl

/-- Reflection symmetry of Newhouse bridges across `x / 2`. -/
theorem IsNewhouseBridge.reflectSet {C : Set ℝ} (x : ℝ) {a b l : ℝ} {isRight : Bool} :
    IsNewhouseBridge C a b l isRight ↔
      IsNewhouseBridge (PaperLib.Topology.reflectSet x C) (x - b) (x - a) (x - l) (!isRight) := by
  have hgap : ∀ (P : ℝ → ℝ → Prop),
      (∀ a' b', IsBoundedGap (PaperLib.Topology.reflectSet x C) a' b' → P a' b') ↔
        (∀ a' b', IsBoundedGap C a' b' → P (x - b') (x - a')) := by
    intro P
    refine ⟨fun h a' b' hab' ↦ h (x - b') (x - a') ((IsBoundedGap.reflectSet x).mp hab'),
      fun h a' b' hab' ↦ ?_⟩
    have hab'' : IsBoundedGap C (x - b') (x - a') :=
      (IsBoundedGap.reflectSet x).mpr (by simpa [sub_sub_cancel] using hab')
    simpa [sub_sub_cancel] using h (x - b') (x - a') hab''
  cases isRight
  · simp only [Bool.not_false, isNewhouseBridge_false_iff, isNewhouseBridge_true_iff, hgap]
    refine ⟨fun ⟨hla, ⟨c, hc, hcl⟩, hdisj⟩ ↦ ⟨by linarith, ⟨x - c, by simpa using hc,
      by linarith⟩, fun a' b' hab' hlen ↦ (disjoint_Icc_Ioo_reflect x l a a' b').mpr
        (hdisj a' b' hab' (by linarith))⟩,
      fun ⟨hla, ⟨c, hc, hcl⟩, hdisj⟩ ↦ ⟨by linarith, ⟨x - c, hc, by linarith⟩,
        fun a' b' hab' hlen ↦ (disjoint_Icc_Ioo_reflect x l a a' b').mp
          (hdisj a' b' hab' (by linarith))⟩⟩
  · simp only [Bool.not_true, isNewhouseBridge_true_iff, isNewhouseBridge_false_iff, hgap]
    refine ⟨fun ⟨hbl, ⟨c, hc, hlc⟩, hdisj⟩ ↦ ⟨by linarith, ⟨x - c, by simpa using hc,
      by linarith⟩, fun a' b' hab' hlen ↦ (disjoint_Icc_Ioo_reflect x b l a' b').mpr
        (hdisj a' b' hab' (by linarith))⟩,
      fun ⟨hbl, ⟨c, hc, hlc⟩, hdisj⟩ ↦ ⟨by linarith, ⟨x - c, hc, by linarith⟩,
        fun a' b' hab' hlen ↦ (disjoint_Icc_Ioo_reflect x b l a' b').mp
          (hdisj a' b' hab' (by linarith))⟩⟩

/-- The extended length `bridgeLength C a b isRight : ℝ≥0∞` of the maximal Newhouse bridge
adjacent to `(a, b)` on side `isRight`. -/
noncomputable def bridgeLength (C : Set ℝ) (a b : ℝ) (isRight : Bool) : ℝ≥0∞ :=
  ⨆ l : ℝ, ⨆ (_ : IsNewhouseBridge C a b l isRight),
    ENNReal.ofReal (if isRight then l - b else a - l)

/-- Definitional unfolding of `PaperLib.Topology.bridgeLength`. -/
lemma bridgeLength_def (C : Set ℝ) (a b : ℝ) (isRight : Bool) :
    bridgeLength C a b isRight =
      ⨆ l : ℝ, ⨆ (_ : IsNewhouseBridge C a b l isRight),
        ENNReal.ofReal (if isRight then l - b else a - l) :=
  by rfl

/-- The **Newhouse thickness** `newhouseThickness C : ℝ≥0∞` of `C ⊆ ℝ`, defined as the infimum of
`bridgeLength C a b isRight / ENNReal.ofReal (b - a)` over all bounded gaps `(a, b)` of `C` and
both sides `isRight : Bool`. -/
noncomputable def newhouseThickness (C : Set ℝ) : ℝ≥0∞ :=
  ⨅ a : ℝ, ⨅ b : ℝ, ⨅ (_ : IsBoundedGap C a b), ⨅ isRight : Bool,
    bridgeLength C a b isRight / ENNReal.ofReal (b - a)

/-- Definitional unfolding of `PaperLib.Topology.newhouseThickness`. -/
lemma newhouseThickness_def (C : Set ℝ) :
    newhouseThickness C =
      ⨅ a : ℝ, ⨅ b : ℝ, ⨅ (_ : IsBoundedGap C a b), ⨅ isRight : Bool,
        bridgeLength C a b isRight / ENNReal.ofReal (b - a) :=
  by rfl

/-- Helper equating suprema of `ENNReal.ofReal` over reflected bridge predicates. -/
private lemma iSup_ofReal_reflect {P Q : ℝ → Prop} {f g : ℝ → ℝ} (x : ℝ)
    (hpq : ∀ l, P l ↔ Q (x - l)) (hfg : ∀ l, f l = g (x - l)) :
    (⨆ l : ℝ, ⨆ (_ : P l), ENNReal.ofReal (f l)) =
      ⨆ l : ℝ, ⨆ (_ : Q l), ENNReal.ofReal (g l) := by
  refine le_antisymm (iSup₂_le fun l hl ↦ ?_) (iSup₂_le fun l hl ↦ ?_)
  · rw [hfg l]
    exact le_iSup_of_le (x - l) (le_iSup_of_le ((hpq l).mp hl) le_rfl)
  · have h1 : f (x - l) = g l := by simpa [sub_sub_cancel] using hfg (x - l)
    rw [← h1]
    exact le_iSup_of_le (x - l)
      (le_iSup_of_le ((hpq (x - l)).mpr (by simpa [sub_sub_cancel] using hl)) le_rfl)

/-- Reflection invariance of bridge length: reflecting `C` across `x / 2` swaps left and right
Newhouse bridges while preserving their extended lengths. -/
theorem bridgeLength_reflectSet {C : Set ℝ} (x a b : ℝ) (isRight : Bool) :
    bridgeLength (reflectSet x C) (x - b) (x - a) (!isRight) =
      bridgeLength C a b isRight := by
  symm
  refine iSup_ofReal_reflect x (fun l ↦ IsNewhouseBridge.reflectSet x) fun l ↦ ?_
  cases isRight <;> simp

/-- Reflection invariance of Newhouse thickness: `newhouseThickness (reflectSet x C) =
newhouseThickness C`. -/
theorem newhouseThickness_reflectSet {C : Set ℝ} (x : ℝ) :
    newhouseThickness (reflectSet x C) = newhouseThickness C := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun a b ↦ le_iInf₂ fun hab isRight ↦ ?_
    have hab' : IsBoundedGap (reflectSet x C) (x - b) (x - a) :=
      (IsBoundedGap.reflectSet x).mp hab
    have hbr := bridgeLength_reflectSet (C := C) x a b isRight
    have hlen : (x - a) - (x - b) = b - a := by ring
    have hle : newhouseThickness (reflectSet x C) ≤
        bridgeLength (reflectSet x C) (x - b) (x - a) (!isRight) /
          ENNReal.ofReal ((x - a) - (x - b)) :=
      iInf_le_of_le (x - b) (iInf_le_of_le (x - a) (iInf_le_of_le hab' (iInf_le _ (!isRight))))
    rwa [hbr, hlen] at hle
  · refine le_iInf₂ fun a b ↦ le_iInf₂ fun hab isRight ↦ ?_
    have hab' : IsBoundedGap C (x - b) (x - a) :=
      (IsBoundedGap.reflectSet x).mpr (by simpa [sub_sub_cancel] using hab)
    have hbr : bridgeLength (reflectSet x C) a b isRight =
        bridgeLength C (x - b) (x - a) (!isRight) := by
      simpa [sub_sub_cancel, Bool.not_not] using
        bridgeLength_reflectSet (C := C) x (x - b) (x - a) (!isRight)
    have hlen : (x - a) - (x - b) = b - a := by ring
    have hle : newhouseThickness C ≤
        bridgeLength C (x - b) (x - a) (!isRight) / ENNReal.ofReal ((x - a) - (x - b)) :=
      iInf_le_of_le (x - b) (iInf_le_of_le (x - a) (iInf_le_of_le hab' (iInf_le _ (!isRight))))
    rwa [← hbr, hlen] at hle

/-- Lower bound criterion for Newhouse thickness: if `τ * ENNReal.ofReal (b - a) ≤
bridgeLength C a b isRight` for every bounded gap `(a, b)` and both sides `isRight`, then
`τ ≤ newhouseThickness C`. -/
theorem le_newhouseThickness_of_forall {C : Set ℝ} {τ : ℝ≥0∞}
    (h : ∀ a b, IsBoundedGap C a b → ∀ isRight : Bool,
      τ * ENNReal.ofReal (b - a) ≤ bridgeLength C a b isRight) :
    τ ≤ newhouseThickness C := by
  refine le_iInf₂ fun a b ↦ le_iInf₂ fun hab isRight ↦ ?_
  have hpos : ENNReal.ofReal (b - a) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab.lt)).ne'
  exact (ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top)).mpr
    (h a b hab isRight)

/-- Fundamental inequality relating Newhouse thickness and bridge length: for any bounded gap
`(a, b)` of `C` and any side `isRight : Bool`, `newhouseThickness C * ENNReal.ofReal (b - a) ≤
bridgeLength C a b isRight`. -/
theorem newhouseThickness_mul_le_bridgeLength {C : Set ℝ} {a b : ℝ}
    (hab : IsBoundedGap C a b) (isRight : Bool) :
    newhouseThickness C * ENNReal.ofReal (b - a) ≤ bridgeLength C a b isRight :=
  ENNReal.mul_le_of_le_div
    (iInf_le_of_le a (iInf_le_of_le b (iInf_le_of_le hab (iInf_le _ isRight))))

/-- Right bridge-crossing lemma: if `C` is closed, `(a, b)` is a bounded gap of `C`,
`ENNReal.ofReal d ≤ bridgeLength C a b true` with `0 < d`, `b + d ∉ C`, and some `c ∈ C` satisfies
`b + d ≤ c`, then `b + d` lies inside a strictly shorter bounded gap `(a', b')` of `C` with
`b ≤ a'`. -/
theorem exists_isBoundedGap_right_of_le_bridgeLength {C : Set ℝ} (hC : IsClosed C)
    {a b d : ℝ} (hab : IsBoundedGap C a b) (hd : 0 < d)
    (hbridge : ENNReal.ofReal d ≤ bridgeLength C a b true)
    (hx_not : b + d ∉ C) (hc : ∃ c ∈ C, b + d ≤ c) :
    ∃ a' b', IsBoundedGap C a' b' ∧ b ≤ a' ∧ b + d ∈ Set.Ioo a' b' ∧ b' - a' < b - a := by
  obtain ⟨c, hcC, hle⟩ := hc
  obtain ⟨a', b', ha'b', hmem, hba', -⟩ :=
    exists_isBoundedGap_of_not_mem hC hab.right_mem hcC hx_not ⟨by linarith, hle⟩
  refine ⟨a', b', ha'b', hba', hmem, ?_⟩
  by_contra hlen
  push Not at hlen
  have hlt_enn : ENNReal.ofReal (a' - b) < bridgeLength C a b true :=
    (ENNReal.ofReal_lt_ofReal_iff hd).mpr (by linarith [hmem.1]) |>.trans_le hbridge
  obtain ⟨l, hl⟩ := lt_iSup_iff.mp hlt_enn
  obtain ⟨hl_bridge, hl_gt⟩ := lt_iSup_iff.mp hl
  have hal : a' < l := by
    have hpos : 0 < l - b := ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le hl_gt)
    linarith [(ENNReal.ofReal_lt_ofReal_iff hpos).mp hl_gt]
  have hdisj := (isNewhouseBridge_true_iff.mp hl_bridge).2.2 a' b' ha'b' hlen
  let z := (a' + min l b') / 2
  have hz_lt : a' < min l b' := lt_min hal ha'b'.lt
  exact (Set.disjoint_left.mp hdisj)
    ⟨by dsimp [z]; linarith, (by dsimp [z]; linarith : z < min l b').le.trans (min_le_left l b')⟩
    ⟨by dsimp [z]; linarith, (by dsimp [z]; linarith : z < min l b').trans_le (min_le_right l b')⟩

/-- Left bridge-crossing lemma: if `C` is closed, `(a, b)` is a bounded gap of `C`,
`ENNReal.ofReal d ≤ bridgeLength C a b false` with `0 < d`, `a - d ∉ C`, and some `c ∈ C` satisfies
`c ≤ a - d`, then `a - d` lies inside a strictly shorter bounded gap `(a', b')` of `C` with
`b' ≤ a`. -/
theorem exists_isBoundedGap_left_of_le_bridgeLength {C : Set ℝ} (hC : IsClosed C)
    {a b d : ℝ} (hab : IsBoundedGap C a b) (hd : 0 < d)
    (hbridge : ENNReal.ofReal d ≤ bridgeLength C a b false)
    (hx_not : a - d ∉ C) (hc : ∃ c ∈ C, c ≤ a - d) :
    ∃ a' b', IsBoundedGap C a' b' ∧ b' ≤ a ∧ a - d ∈ Set.Ioo a' b' ∧ b' - a' < b - a := by
  have hab' : IsBoundedGap (reflectSet 0 C) (0 - b) (0 - a) :=
    (IsBoundedGap.reflectSet 0).mp hab
  have hbr' : ENNReal.ofReal d ≤ bridgeLength (reflectSet 0 C) (0 - b) (0 - a) true := by
    rw [← Bool.not_false, bridgeLength_reflectSet]
    exact hbridge
  obtain ⟨c, hcC, hcle⟩ := hc
  obtain ⟨a', b', ha'b', hle', hmem', hlen'⟩ :=
    exists_isBoundedGap_right_of_le_bridgeLength (isClosed_reflectSet hC 0) hab' hd hbr'
      (by
        intro hx
        rw [mem_reflectSet] at hx
        exact hx_not (by convert hx using 1; ring))
      ⟨-c, by simpa [mem_reflectSet] using hcC, by linarith⟩
  refine ⟨-b', -a', ?_, by linarith, ⟨by linarith [hmem'.2], by linarith [hmem'.1]⟩,
    by linarith⟩
  exact (IsBoundedGap.reflectSet 0).mpr (by simpa [sub_zero, neg_neg] using ha'b')

/-- Laminar retained-interval bridge-length comparison lemma: if every bounded gap `(a, b)` of `C`
admits left and right retained endpoints `L a b, R a b ∈ C` of lengths `a - L a b ≥ c * (b - a)`
and `R a b - b ≥ c * (b - a)` satisfying laminar nesting, then every Newhouse bridge of `(a, b)`
has length at least `ENNReal.ofReal (c * (b - a))`. -/
theorem ofReal_mul_le_bridgeLength_of_retained {C : Set ℝ} {c : ℝ} (L R : ℝ → ℝ → ℝ)
    (hret : ∀ a b, IsBoundedGap C a b →
      L a b ∈ C ∧ R a b ∈ C ∧ L a b ≤ a ∧ b ≤ R a b ∧
        c * (b - a) ≤ a - L a b ∧ c * (b - a) ≤ R a b - b)
    (hlam : ∀ a b, IsBoundedGap C a b → ∀ a' b', IsBoundedGap C a' b' →
      (b ≤ a' → b' ≤ R a b → b ≤ L a' b') ∧ (L a b ≤ a' → b' ≤ a → R a' b' ≤ a))
    {a b : ℝ} (hab : IsBoundedGap C a b) (isRight : Bool) :
    ENNReal.ofReal (c * (b - a)) ≤ bridgeLength C a b isRight := by
  have hright_aux : ∀ (D : Set ℝ) (L' R' : ℝ → ℝ → ℝ),
      (∀ u v, IsBoundedGap D u v →
        L' u v ∈ D ∧ R' u v ∈ D ∧ L' u v ≤ u ∧ v ≤ R' u v ∧
          c * (v - u) ≤ u - L' u v ∧ c * (v - u) ≤ R' u v - v) →
      (∀ u v, IsBoundedGap D u v → ∀ u' v', IsBoundedGap D u' v' →
        v ≤ u' → v' ≤ R' u v → v ≤ L' u' v') →
      ∀ u v, IsBoundedGap D u v → ENNReal.ofReal (c * (v - u)) ≤ bridgeLength D u v true := by
    intro D L' R' hret' hlam' u v huv
    rcases le_or_gt c 0 with hc | hc
    · have hnonpos : c * (v - u) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (sub_pos.mpr huv.lt).le
      simp [ENNReal.ofReal_of_nonpos hnonpos]
    · obtain ⟨_, hRu, _, hvRu, _, hlenR⟩ := hret' u v huv
      let l := v + c * (v - u)
      have hl_bridge : IsNewhouseBridge D u v l true := by
        refine isNewhouseBridge_true_iff.mpr
          ⟨by nlinarith [huv.lt], ⟨R' u v, hRu, by linarith⟩, fun u' v' hu'v' hlen ↦ ?_⟩
        rw [Set.disjoint_left]
        intro z hzIcc hzIoo
        have hvu' : v ≤ u' := by
          by_contra hlt
          exact hu'v'.not_mem_of_mem_Ioo ⟨not_le.mp hlt, hzIoo.2.trans_le' hzIcc.1⟩ huv.right_mem
        have hv'Ru : v' ≤ R' u v := by
          by_contra hlt
          exact hu'v'.not_mem_of_mem_Ioo
            ⟨hzIoo.1.trans_le (hzIcc.2.trans (by linarith)), not_le.mp hlt⟩ hRu
        have hvu'_lam : v ≤ L' u' v' := hlam' u v huv u' v' hu'v' hvu' hv'Ru
        have hlenL' := (hret' u' v' hu'v').2.2.2.2.1
        have hcu : c * (v - u) ≤ c * (v' - u') := mul_le_mul_of_nonneg_left hlen hc.le
        linarith [hzIcc.2, hzIoo.1]
      have heq : ENNReal.ofReal (c * (v - u)) =
          ENNReal.ofReal (if true = true then l - v else u - l) := by
        dsimp [l]; simp
      rw [heq]
      exact le_iSup_of_le l (le_iSup_of_le hl_bridge le_rfl)
  cases isRight
  · rw [← bridgeLength_reflectSet (C := C) 0 a b false]
    have hab' : IsBoundedGap (reflectSet 0 C) (0 - b) (0 - a) := (IsBoundedGap.reflectSet 0).mp hab
    have hret' : ∀ u v, IsBoundedGap (reflectSet 0 C) u v →
        (-R (0 - v) (0 - u)) ∈ reflectSet 0 C ∧ (-L (0 - v) (0 - u)) ∈ reflectSet 0 C ∧
          -R (0 - v) (0 - u) ≤ u ∧ v ≤ -L (0 - v) (0 - u) ∧
          c * (v - u) ≤ u - (-R (0 - v) (0 - u)) ∧ c * (v - u) ≤ (-L (0 - v) (0 - u)) - v := by
      intro u v huv
      obtain ⟨hL, hR, hLu, hvR, hlenL, hlenR⟩ :=
        hret (0 - v) (0 - u) ((IsBoundedGap.reflectSet 0).mpr (by simpa [sub_sub_cancel] using huv))
      exact ⟨by simpa [mem_reflectSet] using hR, by simpa [mem_reflectSet] using hL,
        by linarith, by linarith, by linarith, by linarith⟩
    have hlam' : ∀ u v, IsBoundedGap (reflectSet 0 C) u v →
        ∀ u' v', IsBoundedGap (reflectSet 0 C) u' v' →
        v ≤ u' → v' ≤ -L (0 - v) (0 - u) → v ≤ -R (0 - v') (0 - u') := by
      intro u v huv u' v' hu'v' hvu' hv'L
      have hRle := (hlam (0 - v) (0 - u)
        ((IsBoundedGap.reflectSet 0).mpr (by simpa [sub_sub_cancel] using huv))
        (0 - v') (0 - u')
        ((IsBoundedGap.reflectSet 0).mpr (by simpa [sub_sub_cancel] using hu'v'))).2
        (by linarith) (by linarith)
      linarith
    have hres := hright_aux (reflectSet 0 C) (fun u v ↦ -R (0 - v) (0 - u))
      (fun u v ↦ -L (0 - v) (0 - u)) hret' hlam' (0 - b) (0 - a) hab'
    have heq : ENNReal.ofReal (c * ((0 - a) - (0 - b))) = ENNReal.ofReal (c * (b - a)) := by
      congr 1; ring
    exact heq ▸ hres
  · exact hright_aux C L R hret (fun u v huv u' v' hu'v' ↦ (hlam u v huv u' v' hu'v').1) a b hab

end NewhouseThickness

section BinarySubdivisionTrees

/-- A **binary subdivision tree** on `ℝ` (`PaperLib.Topology.BinarySubdivisionTree`) assigns to
each finite binary word `w : List Bool` a non-degenerate closed interval `[left w, right w]` whose
left and right sub-intervals `[left (w ++ [false]), right (w ++ [false])]` and
`[left (w ++ [true]), right (w ++ [true])]` share the outer endpoints of `w`, leave an open gap
`(right (w ++ [false]), left (w ++ [true]))`, and shrink uniformly to diameter `0` as
`w.length → ∞`. -/
structure BinarySubdivisionTree where
  /-- Left endpoint of the retained interval indexed by `w : List Bool`. -/
  left : List Bool → ℝ
  /-- Right endpoint of the retained interval indexed by `w : List Bool`. -/
  right : List Bool → ℝ
  /-- Every retained interval is non-degenerate (`left w < right w`). -/
  left_lt_right : ∀ w, left w < right w
  /-- Left child shares the left endpoint of its parent. -/
  left_false : ∀ w, left (w ++ [false]) = left w
  /-- Right child shares the right endpoint of its parent. -/
  right_true : ∀ w, right (w ++ [true]) = right w
  /-- Left and right children are separated by an open middle gap. -/
  gap_lt : ∀ w, right (w ++ [false]) < left (w ++ [true])
  /-- Interval diameters tend to `0` uniformly in the word length. -/
  diam_tendsto : ∀ ε > 0, ∃ N : ℕ, ∀ w : List Bool, N ≤ w.length → right w - left w < ε

/-- The closed interval `[T.left w, T.right w]` indexed by `w : List Bool`. -/
def BinarySubdivisionTree.interval (T : BinarySubdivisionTree) (w : List Bool) : Set ℝ :=
  Set.Icc (T.left w) (T.right w)

/-- Definitional unfolding of `PaperLib.Topology.BinarySubdivisionTree.interval`. -/
lemma BinarySubdivisionTree.interval_def (T : BinarySubdivisionTree) (w : List Bool) :
    T.interval w = Set.Icc (T.left w) (T.right w) :=
  by rfl

/-- Left endpoint of the open gap removed from `T.interval w`. -/
def BinarySubdivisionTree.gapLeft (T : BinarySubdivisionTree) (w : List Bool) : ℝ :=
  T.right (w ++ [false])

/-- Right endpoint of the open gap removed from `T.interval w`. -/
def BinarySubdivisionTree.gapRight (T : BinarySubdivisionTree) (w : List Bool) : ℝ :=
  T.left (w ++ [true])

/-- Union of the `2 ^ n` retained closed intervals of `T` at depth `n`. -/
def BinarySubdivisionTree.levelSet (T : BinarySubdivisionTree) (n : ℕ) : Set ℝ :=
  ⋃ (w : List Bool) (_ : w.length = n), T.interval w

/-- The limit set `⋂ n, T.levelSet n` generated by a binary subdivision tree `T`. -/
def BinarySubdivisionTree.limitSet (T : BinarySubdivisionTree) : Set ℝ :=
  ⋂ n : ℕ, T.levelSet n

/-- Every point of `T.limitSet` lies in the root interval `[T.left [], T.right []]`. -/
theorem BinarySubdivisionTree.limitSet_subset_root_interval (T : BinarySubdivisionTree) :
    T.limitSet ⊆ Set.Icc (T.left []) (T.right []) := fun _ hx ↦
  (Set.mem_iInter.mp hx 0 |> Set.mem_iUnion₂.mp).elim fun _ ⟨hw, hxw⟩ ↦
    List.length_eq_zero_iff.mp hw ▸ hxw

private lemma BinarySubdivisionTree.interval_append_subset (T : BinarySubdivisionTree)
    (w : List Bool) (b : Bool) : T.interval (w ++ [b]) ⊆ T.interval w := by
  intro x hx
  cases b
  · refine ⟨T.left_false w ▸ hx.1, hx.2.trans ?_⟩
    exact (T.gap_lt w).le.trans ((T.left_lt_right (w ++ [true])).le.trans (T.right_true w).le)
  · refine ⟨?_, T.right_true w ▸ hx.2⟩
    exact ((T.left_false w).symm.le.trans (T.left_lt_right (w ++ [false])).le).trans
      ((T.gap_lt w).le.trans hx.1)

private lemma BinarySubdivisionTree.interval_prefix_subset (T : BinarySubdivisionTree)
    {u w : List Bool} (h : u <+: w) : T.interval w ⊆ T.interval u := by
  obtain ⟨t, rfl⟩ := h
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t b ih =>
    rw [← List.append_assoc]
    exact (T.interval_append_subset (u ++ t) b).trans ih

private lemma BinarySubdivisionTree.interval_append_cons_subset (T : BinarySubdivisionTree)
    (w : List Bool) (b : Bool) (t : List Bool) :
    T.interval (w ++ b :: t) ⊆ T.interval (w ++ [b]) :=
  T.interval_prefix_subset ⟨t, by simp⟩

private lemma BinarySubdivisionTree.gap_mem_interval (T : BinarySubdivisionTree)
    (w : List Bool) :
    T.gapLeft w ∈ T.interval w ∧ T.gapRight w ∈ T.interval w :=
  ⟨⟨T.left_false w ▸ (T.left_lt_right (w ++ [false])).le,
    (T.gap_lt w).le.trans ((T.left_lt_right (w ++ [true])).le.trans (T.right_true w).le)⟩,
   ⟨(T.left_false w).symm.le.trans ((T.left_lt_right (w ++ [false])).le.trans (T.gap_lt w).le),
    T.right_true w ▸ (T.left_lt_right (w ++ [true])).le⟩⟩

private lemma list_take_append_getElem_prefix {α : Type*} (l : List α) (i : ℕ)
    (hi : i < l.length) : l.take i ++ [l[i]] <+: l := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.take_succ_cons, List.cons_append, List.getElem_cons_succ,
        List.cons_prefix_cons, true_and]
      exact ih i (Nat.succ_lt_succ_iff.mp hi)

private lemma BinarySubdivisionTree.disjoint_interval_of_not_prefix (T : BinarySubdivisionTree)
    {u w : List Bool} (huw : ¬ u <+: w) (hwu : ¬ w <+: u) :
    Disjoint (T.interval u) (T.interval w) := by
  classical
  have hex : ∃ i : ℕ, ∃ (h1 : i < u.length) (h2 : i < w.length), u[i] ≠ w[i] := by
    by_contra hno
    push Not at hno
    rcases le_total u.length w.length with hlen | hlen
    · exact huw (List.prefix_iff_getElem.mpr ⟨hlen, fun i h1 ↦ hno i h1 (h1.trans_le hlen)⟩)
    · exact hwu (List.prefix_iff_getElem.mpr
        ⟨hlen, fun i h1 ↦ (hno i (h1.trans_le hlen) h1).symm⟩)
  let i := Nat.find hex
  obtain ⟨hiu, hiw, hine⟩ := Nat.find_spec hex
  have htake : u.take i = w.take i := by
    refine List.ext_getElem (by
      rw [List.length_take, List.length_take, Nat.min_eq_left hiu.le, Nat.min_eq_left hiw.le])
      fun j hj1 hj2 ↦ ?_
    have hji : j < i := lt_of_lt_of_le hj1 (List.length_take_le _ _)
    by_contra hne
    exact Nat.find_min hex hji ⟨hji.trans hiu, hji.trans hiw, by simpa using hne⟩
  let p := u.take i
  have hpu : p ++ [u[i]] <+: u := list_take_append_getElem_prefix u i hiu
  have hpw : p ++ [w[i]] <+: w := by
    dsimp [p]
    rw [htake]
    exact list_take_append_getElem_prefix w i hiw
  have hdisj : Disjoint (T.interval (p ++ [u[i]])) (T.interval (p ++ [w[i]])) := by
    rw [Set.disjoint_left]
    intro x hxu hxw
    cases hu_val : u[i] <;> cases hw_val : w[i]
    · exact hine (hu_val.trans hw_val.symm)
    · rw [hu_val] at hxu; rw [hw_val] at hxw
      exact (T.gap_lt p).not_ge (hxw.1.trans hxu.2)
    · rw [hu_val] at hxu; rw [hw_val] at hxw
      exact (T.gap_lt p).not_ge (hxu.1.trans hxw.2)
    · exact hine (hu_val.trans hw_val.symm)
  exact hdisj.mono (T.interval_prefix_subset hpu) (T.interval_prefix_subset hpw)

private lemma BinarySubdivisionTree.left_replicate_false (T : BinarySubdivisionTree)
    (w : List Bool) (k : ℕ) : T.left (w ++ List.replicate k false) = T.left w := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ', ← List.append_assoc, T.left_false, ih]

private lemma BinarySubdivisionTree.right_replicate_true (T : BinarySubdivisionTree)
    (w : List Bool) (k : ℕ) : T.right (w ++ List.replicate k true) = T.right w := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ', ← List.append_assoc, T.right_true, ih]

/-- Every left endpoint `T.left w` belongs to `T.limitSet`. -/
theorem BinarySubdivisionTree.left_mem_limitSet (T : BinarySubdivisionTree) (w : List Bool) :
    T.left w ∈ T.limitSet := by
  refine Set.mem_iInter.mpr fun n ↦ ?_
  rcases le_total n w.length with hle | hle
  · refine Set.mem_iUnion₂.mpr ⟨w.take n, List.length_take_of_le hle, ?_⟩
    exact T.interval_prefix_subset (List.take_prefix n w) ⟨le_rfl, (T.left_lt_right w).le⟩
  · let u := w ++ List.replicate (n - w.length) false
    refine Set.mem_iUnion₂.mpr ⟨u, by simp [u, hle], ?_⟩
    rw [← T.left_replicate_false w (n - w.length)]
    exact ⟨le_rfl, (T.left_lt_right u).le⟩

/-- Every right endpoint `T.right w` belongs to `T.limitSet`. -/
theorem BinarySubdivisionTree.right_mem_limitSet (T : BinarySubdivisionTree) (w : List Bool) :
    T.right w ∈ T.limitSet := by
  refine Set.mem_iInter.mpr fun n ↦ ?_
  rcases le_total n w.length with hle | hle
  · refine Set.mem_iUnion₂.mpr ⟨w.take n, List.length_take_of_le hle, ?_⟩
    exact T.interval_prefix_subset (List.take_prefix n w) ⟨(T.left_lt_right w).le, le_rfl⟩
  · let u := w ++ List.replicate (n - w.length) true
    refine Set.mem_iUnion₂.mpr ⟨u, by simp [u, hle], ?_⟩
    rw [← T.right_replicate_true w (n - w.length)]
    exact ⟨(T.left_lt_right u).le, le_rfl⟩

/-- Every node `w : List Bool` of `T` defines a bounded gap `(T.gapLeft w, T.gapRight w)` of
`T.limitSet`. -/
theorem BinarySubdivisionTree.isBoundedGap_gap (T : BinarySubdivisionTree) (w : List Bool) :
    IsBoundedGap T.limitSet (T.gapLeft w) (T.gapRight w) := by
  refine ⟨T.gap_lt w, T.right_mem_limitSet (w ++ [false]),
    T.left_mem_limitSet (w ++ [true]), fun x hx hx_lim ↦ ?_⟩
  obtain ⟨u, hu_len, hxu⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hx_lim (w.length + 1))
  by_cases huf : u = w ++ [false]
  · rw [huf] at hxu; exact hx.1.not_ge hxu.2
  · by_cases hut : u = w ++ [true]
    · rw [hut] at hxu; exact hx.2.not_ge hxu.1
    · have hnot1 : ¬ u <+: w := fun h ↦ by have := h.length_le; omega
      have hnot2 : ¬ w <+: u := by
        rintro ⟨t, rfl⟩
        have ht : t.length = 1 := by simp at hu_len; omega
        obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp ht
        cases b <;> simp_all
      exact (Set.disjoint_left.mp (T.disjoint_interval_of_not_prefix hnot1 hnot2)) hxu
        ⟨(T.gap_mem_interval w).1.1.trans hx.1.le, hx.2.le.trans (T.gap_mem_interval w).2.2⟩

/-- Characterization of bounded gaps of `T.limitSet`: `(a, b)` is a bounded gap of `T.limitSet`
if and only if `(a, b) = (T.gapLeft w, T.gapRight w)` for a unique `w : List Bool`. -/
theorem BinarySubdivisionTree.isBoundedGap_limitSet_iff (T : BinarySubdivisionTree)
    {a b : ℝ} :
    IsBoundedGap T.limitSet a b ↔ ∃ w : List Bool, a = T.gapLeft w ∧ b = T.gapRight w := by
  refine ⟨fun hab ↦ ?_, fun ⟨w, ha, hb⟩ ↦ ha ▸ hb ▸ T.isBoundedGap_gap w⟩
  classical
  let x := (a + b) / 2
  have hx_gap : x ∈ Set.Ioo a b := ⟨by dsimp [x]; linarith [hab.lt],
    by dsimp [x]; linarith [hab.lt]⟩
  have hex : ∃ n : ℕ, x ∉ T.levelSet n := by
    by_contra hall; push Not at hall
    exact hab.not_mem_of_mem_Ioo hx_gap (Set.mem_iInter.mpr hall)
  let n := Nat.find hex
  have hn_not : x ∉ T.levelSet n := Nat.find_spec hex
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := by omega
    rw [hn_eq] at hn_not
    obtain ⟨wa, hwa_len, hxa⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hab.left_mem 0)
    obtain ⟨wb, hwb_len, hxb⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hab.right_mem 0)
    rw [List.length_eq_zero_iff.mp hwa_len] at hxa
    rw [List.length_eq_zero_iff.mp hwb_len] at hxb
    exact hn_not (Set.mem_iUnion₂.mpr ⟨[], rfl, ⟨by dsimp [x]; linarith [hxa.1, hxb.1],
      by dsimp [x]; linarith [hxa.2, hxb.2]⟩⟩)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
  have hk_mem : x ∈ T.levelSet k := by
    by_contra hno
    exact Nat.find_min hex (by omega : k < n) hno
  obtain ⟨w, hw_len, hxw⟩ := Set.mem_iUnion₂.mp hk_mem
  have hnot_f : x ∉ T.interval (w ++ [false]) := fun h ↦
    hn_not (hk ▸ Set.mem_iUnion₂.mpr ⟨w ++ [false], by simp [hw_len], h⟩)
  have hnot_t : x ∉ T.interval (w ++ [true]) := fun h ↦
    hn_not (hk ▸ Set.mem_iUnion₂.mpr ⟨w ++ [true], by simp [hw_len], h⟩)
  have hx_wgap : x ∈ Set.Ioo (T.gapLeft w) (T.gapRight w) :=
    ⟨by by_contra hle; exact hnot_f ⟨T.left_false w ▸ hxw.1, not_lt.mp hle⟩,
     by by_contra hle; exact hnot_t ⟨not_lt.mp hle, T.right_true w ▸ hxw.2⟩⟩
  obtain ⟨ha_eq, hb_eq⟩ := hab.eq_of_mem_Ioo (T.isBoundedGap_gap w) hx_gap hx_wgap
  exact ⟨w, ha_eq, hb_eq⟩

private lemma BinarySubdivisionTree.gap_inj (T : BinarySubdivisionTree) :
    Function.Injective (fun w : List Bool ↦ (T.gapLeft w, T.gapRight w)) := by
  have hpref : ∀ u w : List Bool, u <+: w → u ≠ w →
      ¬ (T.gapLeft u = T.gapLeft w ∧ T.gapRight u = T.gapRight w) := by
    rintro u w ⟨t, rfl⟩ hne ⟨h1, h2⟩
    cases t with
    | nil => exact hne (by simp)
    | cons b t =>
      have hlt := T.gap_lt u
      cases b
      · have hmem := (T.interval_append_cons_subset u false t (T.gap_mem_interval _).2).2
        dsimp [BinarySubdivisionTree.gapLeft, BinarySubdivisionTree.gapRight] at *; linarith
      · have hmem := (T.interval_append_cons_subset u true t (T.gap_mem_interval _).1).1
        dsimp [BinarySubdivisionTree.gapLeft, BinarySubdivisionTree.gapRight] at *; linarith
  intro u w heq
  have h12 : T.gapLeft u = T.gapLeft w ∧ T.gapRight u = T.gapRight w :=
    ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  by_contra hne
  by_cases huw : u <+: w
  · exact hpref u w huw hne h12
  · by_cases hwu : w <+: u
    · exact hpref w u hwu (Ne.symm hne) ⟨h12.1.symm, h12.2.symm⟩
    · exact (Set.disjoint_left.mp (T.disjoint_interval_of_not_prefix huw hwu))
        (T.gap_mem_interval u).1 (h12.1 ▸ (T.gap_mem_interval w).1)

/-- The limit set `T.limitSet` of any `BinarySubdivisionTree` is a Cantor set in `ℝ`. -/
theorem BinarySubdivisionTree.isCantorSet_limitSet (T : BinarySubdivisionTree) :
    Descriptive.IsCantorSet T.limitSet := by
  classical
  have hfin_len : ∀ n : ℕ, ({w : List Bool | w.length = n}).Finite := fun n ↦ by
    let e : {w : List Bool // w.length = n} ≃ (Fin n → Bool) :=
      { toFun := fun ⟨w, hw⟩ i ↦ w[i.1]'(by omega)
        invFun := fun f ↦ ⟨List.ofFn f, List.length_ofFn⟩
        left_inv := fun ⟨w, hw⟩ ↦ Subtype.ext
          (List.ext_getElem (by simp [hw]) fun i hi1 hi2 ↦ by simp)
        right_inv := fun f ↦ funext fun i ↦ by simp }
    exact Set.finite_coe_iff.mpr (Finite.of_equiv (Fin n → Bool) e.symm)
  have hclosed : IsClosed T.limitSet :=
    isClosed_iInter fun n ↦ (hfin_len n).isClosed_biUnion fun _ _ ↦ isClosed_Icc
  have hcomp : IsCompact T.limitSet :=
    isCompact_Icc.of_isClosed_subset hclosed T.limitSet_subset_root_interval
  have hperf : Perfect T.limitSet := by
    refine ⟨hclosed, preperfect_iff_nhds.mpr fun x hx U hU ↦ ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨N, hN⟩ := T.diam_tendsto ε hε
    obtain ⟨w, hw, hxw⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hx N)
    have hdiam : T.right w - T.left w < ε := hN w hw.ge
    by_cases hxl : x = T.left w
    · refine ⟨T.right w, ⟨hball ?_, T.right_mem_limitSet w⟩,
        fun heq ↦ (T.left_lt_right w).ne (hxl.symm.trans heq.symm)⟩
      rw [Metric.mem_ball, Real.dist_eq, hxl, abs_of_nonneg (sub_nonneg.mpr (T.left_lt_right w).le)]
      exact hdiam
    · refine ⟨T.left w, ⟨hball ?_, T.left_mem_limitSet w⟩, Ne.symm hxl⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxw.1)]
      linarith [hxw.2]
  have htdisc : IsTotallyDisconnected T.limitSet := by
    intro S hS_sub hS_conn x hxS y hyS
    by_contra hxy
    obtain ⟨N, hN⟩ := T.diam_tendsto |x - y| (abs_sub_pos.mpr hxy)
    obtain ⟨w, hw, hxw⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp (hS_sub hxS) N)
    let F : Set ℝ := ⋃ (u : List Bool) (_ : u.length = N ∧ u ≠ w), T.interval u
    have hF_fin : ({u : List Bool | u.length = N ∧ u ≠ w}).Finite :=
      (hfin_len N).subset fun _ hu ↦ hu.1
    have hF_closed : IsClosed F := hF_fin.isClosed_biUnion fun _ _ ↦ isClosed_Icc
    have hdisj : Disjoint (T.interval w) F := by
      rw [Set.disjoint_iUnion₂_right]
      intro u hu
      exact T.disjoint_interval_of_not_prefix
        (fun h ↦ hu.2 (h.eq_of_length (by omega)).symm)
        (fun h ↦ hu.2 (h.eq_of_length (by omega)))
    have hcov : S ⊆ T.interval w ∪ F := fun z hz ↦ by
      obtain ⟨u, hu_len, hzu⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp (hS_sub hz) N)
      by_cases huw : u = w
      · exact Or.inl (huw ▸ hzu)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨u, ⟨hu_len, huw⟩, hzu⟩)
    have hyw : y ∈ T.interval w := by
      by_contra hy_not
      have hcov_compl : S ⊆ Fᶜ ∪ (T.interval w)ᶜ := fun z _ ↦
        if hzw : z ∈ T.interval w then Or.inl (fun h ↦ Set.disjoint_left.mp hdisj hzw h)
        else Or.inr hzw
      obtain ⟨z, hzS, hzF, hzw⟩ := hS_conn Fᶜ (T.interval w)ᶜ hF_closed.isOpen_compl
        isClosed_Icc.isOpen_compl hcov_compl
        ⟨x, hxS, fun hxF ↦ Set.disjoint_left.mp hdisj hxw hxF⟩ ⟨y, hyS, hy_not⟩
      exact (hcov hzS).elim hzw hzF
    exact (hN w hw.ge).not_ge
      (abs_sub_le_iff.mpr ⟨by linarith [hxw.2, hyw.1], by linarith [hyw.2, hxw.1]⟩)
  exact ⟨⟨T.left [], T.left_mem_limitSet []⟩, hcomp, hperf, htdisc⟩

private lemma prefix_of_prefix_append_singleton {α : Type*} {w' w : List α} {b : α}
    (h : w' <+: w ++ [b]) (hne : w' ≠ w ++ [b]) : w' <+: w := by
  obtain ⟨t, ht⟩ := h
  induction t using List.reverseRecOn with
  | nil => exact False.elim (hne (by simpa using ht))
  | append_singleton t a _ =>
    rw [← List.append_assoc] at ht
    exact ⟨t, List.append_inj_left' ht (by simp)⟩

private lemma BinarySubdivisionTree.laminar_children (T : BinarySubdivisionTree)
    (w w' : List Bool) :
    (T.gapRight w ≤ T.gapLeft w' → T.gapRight w' ≤ T.right w → T.gapRight w ≤ T.left w') ∧
    (T.left w ≤ T.gapLeft w' → T.gapRight w' ≤ T.gapLeft w → T.right w' ≤ T.gapLeft w) := by
  refine ⟨fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_⟩
  · have hmem : T.gapLeft w' ∈ T.interval (w ++ [true]) :=
      ⟨h1, (T.gap_lt w').le.trans (h2.trans (T.right_true w).symm.le)⟩
    by_cases hprefix : w ++ [true] <+: w'
    · exact (T.interval_prefix_subset hprefix ⟨le_rfl, (T.left_lt_right w').le⟩).1
    · have hnot : ¬ w' <+: w ++ [true] := fun h ↦ by
        obtain ⟨s, hs⟩ :=
          prefix_of_prefix_append_singleton h (fun heq ↦ hprefix (heq ▸ List.prefix_rfl))
        rw [← hs] at h1 h2
        cases s with
        | nil =>
          simp only [List.append_nil] at h1
          exact (T.gap_lt w').not_ge h1
        | cons b s =>
          cases b
          · have hrg :=
              (T.interval_append_cons_subset w' false s ⟨(T.left_lt_right _).le, le_rfl⟩).2
            exact (T.gap_lt w').not_ge (h2.trans hrg)
          · have hlg :=
              (T.interval_append_cons_subset w' true s ⟨le_rfl, (T.left_lt_right _).le⟩).1
            have hle1 : T.left (w' ++ true :: s) ≤ T.gapLeft (w' ++ true :: s) :=
              T.left_false _ ▸ (T.left_lt_right _).le
            exact (T.gap_lt w').not_ge
              (hlg.trans (hle1.trans ((T.gap_lt (w' ++ true :: s)).le.trans h1)))
      exact False.elim ((Set.disjoint_left.mp (T.disjoint_interval_of_not_prefix hprefix hnot))
        hmem (T.gap_mem_interval w').1)
  · have hmem : T.gapRight w' ∈ T.interval (w ++ [false]) :=
      ⟨T.left_false w ▸ (h1.trans (T.gap_lt w').le), h2⟩
    by_cases hprefix : w ++ [false] <+: w'
    · exact (T.interval_prefix_subset hprefix ⟨(T.left_lt_right w').le, le_rfl⟩).2
    · have hnot : ¬ w' <+: w ++ [false] := fun h ↦ by
        obtain ⟨s, hs⟩ :=
          prefix_of_prefix_append_singleton h (fun heq ↦ hprefix (heq ▸ List.prefix_rfl))
        rw [← hs] at h1 h2
        cases s with
        | nil =>
          simp only [List.append_nil] at h2
          exact (T.gap_lt w').not_ge h2
        | cons b s =>
          cases b
          · have hrg :=
              (T.interval_append_cons_subset w' false s ⟨(T.left_lt_right _).le, le_rfl⟩).2
            have hle2 : T.gapRight (w' ++ false :: s) ≤ T.right (w' ++ false :: s) :=
              T.right_true _ ▸ (T.left_lt_right _).le
            exact (T.gap_lt w').not_ge
              (h2.trans ((T.gap_lt (w' ++ false :: s)).le.trans (hle2.trans hrg)))
          · have hlg :=
              (T.interval_append_cons_subset w' true s ⟨le_rfl, (T.left_lt_right _).le⟩).1
            exact (T.gap_lt w').not_ge (hlg.trans h1)
      exact False.elim ((Set.disjoint_left.mp (T.disjoint_interval_of_not_prefix hprefix hnot))
        hmem (T.gap_mem_interval w').2)

/-- Subdivision-tree bridge-length comparison theorem: if every node `w` of `T` has both adjacent
retained intervals `[T.left w, T.gapLeft w]` and `[T.gapRight w, T.right w]` of length at least
`c * (T.gapRight w - T.gapLeft w)`, then every Newhouse bridge of `T.limitSet` has extended length
at least `ENNReal.ofReal (c * (b - a))`. -/
theorem BinarySubdivisionTree.ofReal_mul_le_bridgeLength (T : BinarySubdivisionTree) {c : ℝ}
    (hc : ∀ w : List Bool,
      c * (T.gapRight w - T.gapLeft w) ≤ T.gapLeft w - T.left w ∧
      c * (T.gapRight w - T.gapLeft w) ≤ T.right w - T.gapRight w)
    {a b : ℝ} (hab : IsBoundedGap T.limitSet a b) (isRight : Bool) :
    ENNReal.ofReal (c * (b - a)) ≤ bridgeLength T.limitSet a b isRight := by
  classical
  let wOf : ℝ → ℝ → List Bool := fun u v ↦
    if h : IsBoundedGap T.limitSet u v then Classical.choose ((T.isBoundedGap_limitSet_iff).mp h)
    else []
  have hwOf : ∀ u v (h : IsBoundedGap T.limitSet u v),
      u = T.gapLeft (wOf u v) ∧ v = T.gapRight (wOf u v) := fun u v h ↦ by
    dsimp [wOf]; rw [dite_eq_left h]
    exact Classical.choose_spec ((T.isBoundedGap_limitSet_iff).mp h)
  refine ofReal_mul_le_bridgeLength_of_retained (fun u v ↦ T.left (wOf u v))
    (fun u v ↦ T.right (wOf u v)) ?_ ?_ hab isRight
  · intro u v huv
    obtain ⟨hu_eq, hv_eq⟩ := hwOf u v huv
    set w := wOf u v
    rw [hu_eq, hv_eq]
    exact ⟨T.left_mem_limitSet w, T.right_mem_limitSet w,
      T.left_false w ▸ (T.left_lt_right (w ++ [false])).le,
      T.right_true w ▸ (T.left_lt_right (w ++ [true])).le, (hc w).1, (hc w).2⟩
  · intro u v huv u' v' hu'v'
    obtain ⟨hu_eq, hv_eq⟩ := hwOf u v huv
    obtain ⟨hu'_eq, hv'_eq⟩ := hwOf u' v' hu'v'
    set w := wOf u v
    set w' := wOf u' v'
    rw [hu_eq, hv_eq, hu'_eq, hv'_eq]
    exact T.laminar_children w w'

/-- Subdivision-tree Newhouse thickness lower bound: if every node `w` of `T` has both adjacent
retained intervals of length at least `c * (T.gapRight w - T.gapLeft w)`, then
`ENNReal.ofReal c ≤ newhouseThickness T.limitSet`. -/
theorem BinarySubdivisionTree.ofReal_le_newhouseThickness (T : BinarySubdivisionTree) {c : ℝ}
    (hc : ∀ w : List Bool,
      c * (T.gapRight w - T.gapLeft w) ≤ T.gapLeft w - T.left w ∧
      c * (T.gapRight w - T.gapLeft w) ≤ T.right w - T.gapRight w) :
    ENNReal.ofReal c ≤ newhouseThickness T.limitSet := by
  refine le_newhouseThickness_of_forall fun a b hab isRight ↦ ?_
  rw [← ENNReal.ofReal_mul' (sub_pos.mpr hab.lt).le]
  exact T.ofReal_mul_le_bridgeLength hc hab isRight

end BinarySubdivisionTrees

section GapPresentations

/-- A **gap presentation** (`PaperLib.Topology.GapPresentation C`) of `C ⊆ ℝ` is a bijective
enumeration `gap : ℕ → ℝ × ℝ` of all bounded gaps of `C`. -/
structure GapPresentation (C : Set ℝ) where
  /-- Enumeration of the bounded gaps of `C`. -/
  gap : ℕ → ℝ × ℝ
  /-- Every entry `gap n` is a bounded gap of `C`. -/
  isGap : ∀ n, IsBoundedGap C (gap n).1 (gap n).2
  /-- Distinct indices enumerate distinct bounded gaps. -/
  injective : Function.Injective gap
  /-- Every bounded gap of `C` appears in the enumeration. -/
  surjective : ∀ a b, IsBoundedGap C a b → ∃ n, gap n = (a, b)

/-- A point `l : ℝ` defines a **presentation bridge** at step `n` of `U : GapPresentation C` on
side `isRight : Bool` (`U.IsBridge n l isRight`) if `[b, l]` (respectively `[l, a]`) is bounded
on the far side by an element of `C` and is disjoint from every earlier gap `U.gap k` (`k < n`). -/
def GapPresentation.IsBridge {C : Set ℝ} (U : GapPresentation C) (n : ℕ) (l : ℝ)
    (isRight : Bool) : Prop :=
  if isRight then
    (U.gap n).2 ≤ l ∧ (∃ c ∈ C, l ≤ c) ∧
      ∀ k < n, Disjoint (Set.Icc (U.gap n).2 l) (Set.Ioo (U.gap k).1 (U.gap k).2)
  else
    l ≤ (U.gap n).1 ∧ (∃ c ∈ C, c ≤ l) ∧
      ∀ k < n, Disjoint (Set.Icc l (U.gap n).1) (Set.Ioo (U.gap k).1 (U.gap k).2)

/-- Definitional unfolding of `PaperLib.Topology.GapPresentation.IsBridge`. -/
lemma GapPresentation.isBridge_def {C : Set ℝ} (U : GapPresentation C) (n : ℕ) (l : ℝ)
    (isRight : Bool) :
    U.IsBridge n l isRight =
      if isRight then
        (U.gap n).2 ≤ l ∧ (∃ c ∈ C, l ≤ c) ∧
          ∀ k < n, Disjoint (Set.Icc (U.gap n).2 l) (Set.Ioo (U.gap k).1 (U.gap k).2)
      else
        l ≤ (U.gap n).1 ∧ (∃ c ∈ C, c ≤ l) ∧
          ∀ k < n, Disjoint (Set.Icc l (U.gap n).1) (Set.Ioo (U.gap k).1 (U.gap k).2) :=
  by rfl

/-- Characterization of right presentation bridges (`isRight = true`). -/
@[grind =]
theorem GapPresentation.isBridge_true_iff {C : Set ℝ} (U : GapPresentation C) (n : ℕ) (l : ℝ) :
    U.IsBridge n l true ↔
      (U.gap n).2 ≤ l ∧ (∃ c ∈ C, l ≤ c) ∧
        ∀ k < n, Disjoint (Set.Icc (U.gap n).2 l) (Set.Ioo (U.gap k).1 (U.gap k).2) :=
  Iff.rfl

/-- Characterization of left presentation bridges (`isRight = false`). -/
@[grind =]
theorem GapPresentation.isBridge_false_iff {C : Set ℝ} (U : GapPresentation C) (n : ℕ) (l : ℝ) :
    U.IsBridge n l false ↔
      l ≤ (U.gap n).1 ∧ (∃ c ∈ C, c ≤ l) ∧
        ∀ k < n, Disjoint (Set.Icc l (U.gap n).1) (Set.Ioo (U.gap k).1 (U.gap k).2) :=
  Iff.rfl

/-- Extended length `U.presBridge n isRight : ℝ≥0∞` of the maximal presentation bridge at step
`n` on side `isRight`. -/
noncomputable def GapPresentation.presBridge {C : Set ℝ} (U : GapPresentation C)
    (n : ℕ) (isRight : Bool) : ℝ≥0∞ :=
  ⨆ l : ℝ, ⨆ (_ : U.IsBridge n l isRight),
    ENNReal.ofReal (if isRight then l - (U.gap n).2 else (U.gap n).1 - l)

/-- Definitional unfolding of `PaperLib.Topology.GapPresentation.presBridge`. -/
lemma GapPresentation.presBridge_def {C : Set ℝ} (U : GapPresentation C)
    (n : ℕ) (isRight : Bool) :
    U.presBridge n isRight =
      ⨆ l : ℝ, ⨆ (_ : U.IsBridge n l isRight),
        ENNReal.ofReal (if isRight then l - (U.gap n).2 else (U.gap n).1 - l) :=
  by rfl

/-- Left lateral thickness `U.leftLateralThickness : ℝ≥0∞` of a gap presentation `U`, defined as
the infimum of `U.presBridge n false / ENNReal.ofReal ((U.gap n).2 - (U.gap n).1)` over `n : ℕ`. -/
noncomputable def GapPresentation.leftLateralThickness {C : Set ℝ} (U : GapPresentation C) :
    ℝ≥0∞ :=
  ⨅ n : ℕ, U.presBridge n false / ENNReal.ofReal ((U.gap n).2 - (U.gap n).1)

/-- Definitional unfolding of `PaperLib.Topology.GapPresentation.leftLateralThickness`. -/
lemma GapPresentation.leftLateralThickness_def {C : Set ℝ} (U : GapPresentation C) :
    U.leftLateralThickness =
      ⨅ n : ℕ, U.presBridge n false / ENNReal.ofReal ((U.gap n).2 - (U.gap n).1) := by rfl

/-- Right lateral thickness `U.rightLateralThickness : ℝ≥0∞` of a gap presentation `U`, defined as
the infimum of `U.presBridge n true / ENNReal.ofReal ((U.gap n).2 - (U.gap n).1)` over `n : ℕ`. -/
noncomputable def GapPresentation.rightLateralThickness {C : Set ℝ} (U : GapPresentation C) :
    ℝ≥0∞ :=
  ⨅ n : ℕ, U.presBridge n true / ENNReal.ofReal ((U.gap n).2 - (U.gap n).1)

/-- Definitional unfolding of `PaperLib.Topology.GapPresentation.rightLateralThickness`. -/
lemma GapPresentation.rightLateralThickness_def {C : Set ℝ} (U : GapPresentation C) :
    U.rightLateralThickness =
      ⨅ n : ℕ, U.presBridge n true / ENNReal.ofReal ((U.gap n).2 - (U.gap n).1) := by rfl

/-- Reflection of a gap presentation `U : GapPresentation C` across `x / 2`. -/
def GapPresentation.reflect {C : Set ℝ} (U : GapPresentation C) (x : ℝ) :
    GapPresentation (reflectSet x C) where
  gap n := (x - (U.gap n).2, x - (U.gap n).1)
  isGap n := by exact (IsBoundedGap.reflectSet x).mp (U.isGap n)
  injective := by
    intro m n h
    exact U.injective (Prod.ext (by linarith [(Prod.ext_iff.mp h).2])
      (by linarith [(Prod.ext_iff.mp h).1]))
  surjective a b hab := by
    obtain ⟨n, hn⟩ := U.surjective (x - b) (x - a)
      ((IsBoundedGap.reflectSet x).mpr (by simpa [sub_sub_cancel] using hab))
    exact ⟨n, by rw [hn]; ext <;> ring⟩

/-- Formula for the `n`-th gap of `U.reflect x`. -/
@[simp]
theorem GapPresentation.reflect_gap {C : Set ℝ} (U : GapPresentation C) (x : ℝ) (n : ℕ) :
    (U.reflect x).gap n = (x - (U.gap n).2, x - (U.gap n).1) :=
  by rfl

/-- Reflection symmetry for presentation bridges: `l` is a presentation bridge of `U` on side
`isRight` if and only if `x - l` is a presentation bridge of `U.reflect x` on side `!isRight`. -/
theorem GapPresentation.isBridge_reflect {C : Set ℝ} (U : GapPresentation C) (x : ℝ)
    (n : ℕ) (l : ℝ) (isRight : Bool) :
    U.IsBridge n l isRight ↔ (U.reflect x).IsBridge n (x - l) (!isRight) := by
  cases isRight
  · simp only [Bool.not_false, GapPresentation.isBridge_false_iff,
      GapPresentation.isBridge_true_iff, GapPresentation.reflect_gap, mem_reflectSet]
    refine ⟨fun ⟨hla, ⟨c, hc, hcl⟩, hdisj⟩ ↦ ⟨by linarith, ⟨x - c, by simpa using hc,
      by linarith⟩, fun k hk ↦ (disjoint_Icc_Ioo_reflect x l (U.gap n).1 (U.gap k).1
        (U.gap k).2).mpr (hdisj k hk)⟩,
      fun ⟨hla, ⟨c, hc, hcl⟩, hdisj⟩ ↦ ⟨by linarith, ⟨x - c, hc, by linarith⟩,
        fun k hk ↦ (disjoint_Icc_Ioo_reflect x l (U.gap n).1 (U.gap k).1 (U.gap k).2).mp
          (hdisj k hk)⟩⟩
  · simp only [Bool.not_true, GapPresentation.isBridge_true_iff,
      GapPresentation.isBridge_false_iff, GapPresentation.reflect_gap, mem_reflectSet]
    refine ⟨fun ⟨hbl, ⟨c, hc, hlc⟩, hdisj⟩ ↦ ⟨by linarith, ⟨x - c, by simpa using hc,
      by linarith⟩, fun k hk ↦ (disjoint_Icc_Ioo_reflect x (U.gap n).2 l (U.gap k).1
        (U.gap k).2).mpr (hdisj k hk)⟩,
      fun ⟨hbl, ⟨c, hc, hlc⟩, hdisj⟩ ↦ ⟨by linarith, ⟨x - c, hc, by linarith⟩,
        fun k hk ↦ (disjoint_Icc_Ioo_reflect x (U.gap n).2 l (U.gap k).1 (U.gap k).2).mp
          (hdisj k hk)⟩⟩

/-- Reflection symmetry for presentation bridge lengths. -/
theorem GapPresentation.presBridge_reflect {C : Set ℝ} (U : GapPresentation C) (x : ℝ)
    (n : ℕ) (isRight : Bool) :
    (U.reflect x).presBridge n (!isRight) = U.presBridge n isRight := by
  symm
  refine iSup_ofReal_reflect x (fun l ↦ U.isBridge_reflect x n l isRight) fun l ↦ ?_
  cases isRight <;> simp

/-- Reflection swaps left lateral thickness with right lateral thickness. -/
theorem GapPresentation.leftLateralThickness_reflect {C : Set ℝ}
    (U : GapPresentation C) (x : ℝ) :
    (U.reflect x).leftLateralThickness = U.rightLateralThickness := by
  simp only [GapPresentation.leftLateralThickness, GapPresentation.rightLateralThickness]
  refine iInf_congr fun n ↦ ?_
  rw [← Bool.not_true, U.presBridge_reflect x n true]
  simp

/-- Reflection swaps right lateral thickness with left lateral thickness. -/
theorem GapPresentation.rightLateralThickness_reflect {C : Set ℝ}
    (U : GapPresentation C) (x : ℝ) :
    (U.reflect x).rightLateralThickness = U.leftLateralThickness := by
  simp only [GapPresentation.leftLateralThickness, GapPresentation.rightLateralThickness]
  refine iInf_congr fun n ↦ ?_
  rw [← Bool.not_false, U.presBridge_reflect x n false]
  simp

/-- Comparison between Newhouse bridge lengths and presentation bridge lengths when the
enumeration `U.gap` has non-increasing gap lengths. -/
theorem GapPresentation.bridgeLength_le_presBridge_of_antitone {C : Set ℝ}
    (U : GapPresentation C) (hanti : Antitone (fun n ↦ (U.gap n).2 - (U.gap n).1))
    (n : ℕ) (isRight : Bool) :
    bridgeLength C (U.gap n).1 (U.gap n).2 isRight ≤ U.presBridge n isRight := by
  unfold GapPresentation.presBridge
  refine iSup₂_le fun l hl ↦ ?_
  have hbr : U.IsBridge n l isRight := by
    cases isRight
    · obtain ⟨hla, hc, hdisj⟩ := isNewhouseBridge_false_iff.mp hl
      exact (U.isBridge_false_iff n l).mpr
        ⟨hla, hc, fun k hk ↦ hdisj (U.gap k).1 (U.gap k).2 (U.isGap k) (hanti hk.le)⟩
    · obtain ⟨hbl, hc, hdisj⟩ := isNewhouseBridge_true_iff.mp hl
      exact (U.isBridge_true_iff n l).mpr
        ⟨hbl, hc, fun k hk ↦ hdisj (U.gap k).1 (U.gap k).2 (U.isGap k) (hanti hk.le)⟩
  exact le_iSup_of_le l (le_iSup_of_le hbr le_rfl)

/-- Right presentation bridge-crossing lemma: if `C` is closed, `ENNReal.ofReal d ≤
U.presBridge n true` with `0 < d`, `(U.gap n).2 + d ∉ C`, and some `c ∈ C` satisfies
`(U.gap n).2 + d ≤ c`, then `(U.gap n).2 + d` lies in `U.gap m` for some `m > n`. -/
theorem GapPresentation.exists_mem_gap_right_of_le_presBridge {C : Set ℝ}
    (hC : IsClosed C) (U : GapPresentation C) {n : ℕ} {d : ℝ} (hd : 0 < d)
    (hbridge : ENNReal.ofReal d ≤ U.presBridge n true)
    (hx_not : (U.gap n).2 + d ∉ C) (hc : ∃ c ∈ C, (U.gap n).2 + d ≤ c) :
    ∃ m : ℕ, n < m ∧ (U.gap n).2 + d ∈ Set.Ioo (U.gap m).1 (U.gap m).2 := by
  obtain ⟨c, hcC, hle⟩ := hc
  obtain ⟨a', b', ha'b', hmem, hba', -⟩ :=
    exists_isBoundedGap_of_not_mem hC (U.isGap n).right_mem hcC hx_not ⟨by linarith, hle⟩
  obtain ⟨m, hm⟩ := U.surjective a' b' ha'b'
  refine ⟨m, ?_, by simpa [hm] using hmem⟩
  by_contra hmn
  push Not at hmn
  have hne : m ≠ n := fun heq ↦ by
    rw [heq] at hm
    have hb_eq : (U.gap n).2 = b' := congrArg Prod.snd hm
    linarith [hmem.2]
  have hlt_mn : m < n := Nat.lt_of_le_of_ne hmn hne
  have ha'_eq : (U.gap m).1 = a' := congrArg Prod.fst hm
  have hb'_eq : (U.gap m).2 = b' := congrArg Prod.snd hm
  have hlt_enn : ENNReal.ofReal (a' - (U.gap n).2) < U.presBridge n true :=
    (ENNReal.ofReal_lt_ofReal_iff hd).mpr (by linarith [hmem.1]) |>.trans_le hbridge
  obtain ⟨l, hl⟩ := lt_iSup_iff.mp hlt_enn
  obtain ⟨hl_bridge, hl_gt⟩ := lt_iSup_iff.mp hl
  have hal : a' < l := by
    have hpos : 0 < l - (U.gap n).2 := ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le hl_gt)
    linarith [(ENNReal.ofReal_lt_ofReal_iff hpos).mp hl_gt]
  have hdisj := (U.isBridge_true_iff n l).mp hl_bridge |>.2.2 m hlt_mn
  rw [ha'_eq, hb'_eq] at hdisj
  let z := (a' + min l b') / 2
  have hz_lt : a' < min l b' := lt_min hal ha'b'.lt
  exact (Set.disjoint_left.mp hdisj)
    ⟨by dsimp [z]; linarith, (by dsimp [z]; linarith : z < min l b').le.trans (min_le_left l b')⟩
    ⟨by dsimp [z]; linarith, (by dsimp [z]; linarith : z < min l b').trans_le (min_le_right l b')⟩

/-- Left presentation bridge-crossing lemma: if `C` is closed, `ENNReal.ofReal d ≤
U.presBridge n false` with `0 < d`, `(U.gap n).1 - d ∉ C`, and some `c ∈ C` satisfies
`c ≤ (U.gap n).1 - d`, then `(U.gap n).1 - d` lies in `U.gap m` for some `m > n`. -/
theorem GapPresentation.exists_mem_gap_left_of_le_presBridge {C : Set ℝ}
    (hC : IsClosed C) (U : GapPresentation C) {n : ℕ} {d : ℝ} (hd : 0 < d)
    (hbridge : ENNReal.ofReal d ≤ U.presBridge n false)
    (hx_not : (U.gap n).1 - d ∉ C) (hc : ∃ c ∈ C, c ≤ (U.gap n).1 - d) :
    ∃ m : ℕ, n < m ∧ (U.gap n).1 - d ∈ Set.Ioo (U.gap m).1 (U.gap m).2 := by
  have hbr' : ENNReal.ofReal d ≤ (U.reflect 0).presBridge n true := by
    simpa using (U.presBridge_reflect 0 n false).symm ▸ hbridge
  obtain ⟨c, hcC, hcle⟩ := hc
  obtain ⟨m, hm_lt, hmem⟩ :=
    (U.reflect 0).exists_mem_gap_right_of_le_presBridge (isClosed_reflectSet hC 0) hd hbr'
      (fun hx ↦ hx_not (by
        rw [mem_reflectSet, GapPresentation.reflect_gap] at hx
        convert hx using 1; ring))
      ⟨-c, by simpa [mem_reflectSet] using hcC, by simp; linarith⟩
  refine ⟨m, hm_lt, ?_⟩
  simp only [GapPresentation.reflect_gap, Set.mem_Ioo] at hmem ⊢
  exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩

end GapPresentations

section ConcreteConstructions

/-- Endpoints `(left, right)` of the middle-third Cantor interval indexed by `w : List Bool`. -/
noncomputable def middleThirdEndpoints (w : List Bool) : ℝ × ℝ :=
  w.foldl (fun p b ↦
    if b then (p.2 - (p.2 - p.1) / 3, p.2) else (p.1, p.1 + (p.2 - p.1) / 3)) (0, 1)

private lemma middleThirdEndpoints_append (w : List Bool) (b : Bool) :
    middleThirdEndpoints (w ++ [b]) =
      if b then
        ((middleThirdEndpoints w).2 -
          ((middleThirdEndpoints w).2 - (middleThirdEndpoints w).1) / 3,
          (middleThirdEndpoints w).2)
      else
        ((middleThirdEndpoints w).1,
          (middleThirdEndpoints w).1 +
            ((middleThirdEndpoints w).2 - (middleThirdEndpoints w).1) / 3) := by
  simp [middleThirdEndpoints]

private lemma middleThirdEndpoints_sub (w : List Bool) :
    (middleThirdEndpoints w).2 - (middleThirdEndpoints w).1 = (1 / 3 : ℝ) ^ w.length := by
  induction w using List.reverseRecOn with
  | nil => norm_num [middleThirdEndpoints]
  | append_singleton w b ih =>
    rw [List.length_append, List.length_singleton, pow_succ, ← ih, middleThirdEndpoints_append]
    cases b <;> dsimp <;> ring

private lemma middleThirdEndpoints_lt (w : List Bool) :
    (middleThirdEndpoints w).1 < (middleThirdEndpoints w).2 :=
  sub_pos.mp (by rw [middleThirdEndpoints_sub]; positivity)

/-- Canonical `BinarySubdivisionTree` for the middle-third Cantor set on `[0, 1]`. -/
noncomputable def middleThirdTree : BinarySubdivisionTree where
  left w := (middleThirdEndpoints w).1
  right w := (middleThirdEndpoints w).2
  left_lt_right w := by exact middleThirdEndpoints_lt w
  left_false w := by simp [middleThirdEndpoints_append]
  right_true w := by simp [middleThirdEndpoints_append]
  gap_lt w := by
    have hlt := middleThirdEndpoints_lt w
    simp [middleThirdEndpoints_append]
    linarith
  diam_tendsto ε hε := by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 3 : ℝ) < 1)
    exact ⟨N, fun w hw ↦ by
      rw [middleThirdEndpoints_sub]
      exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hw).trans_lt hN⟩

/-- Left endpoint of the root interval of `middleThirdTree`. -/
@[simp]
theorem middleThirdTree_left_nil : middleThirdTree.left [] = 0 := by
  simp [middleThirdTree, middleThirdEndpoints]

/-- Right endpoint of the root interval of `middleThirdTree`. -/
@[simp]
theorem middleThirdTree_right_nil : middleThirdTree.right [] = 1 := by
  simp [middleThirdTree, middleThirdEndpoints]

/-- Left endpoint of the root gap of `middleThirdTree`. -/
@[simp]
theorem middleThirdTree_gapLeft_nil : middleThirdTree.gapLeft [] = 1 / 3 := by
  norm_num [BinarySubdivisionTree.gapLeft, middleThirdTree, middleThirdEndpoints]

/-- Right endpoint of the root gap of `middleThirdTree`. -/
@[simp]
theorem middleThirdTree_gapRight_nil : middleThirdTree.gapRight [] = 2 / 3 := by
  norm_num [BinarySubdivisionTree.gapRight, middleThirdTree, middleThirdEndpoints]

/-- Length of the `w`-th middle-third gap equals `(1 / 3) ^ (w.length + 1)`. -/
theorem middleThirdTree_gap_sub (w : List Bool) :
    middleThirdTree.gapRight w - middleThirdTree.gapLeft w = (1 / 3 : ℝ) ^ (w.length + 1) := by
  have hl : middleThirdTree.gapLeft w = (middleThirdEndpoints w).1 +
      ((middleThirdEndpoints w).2 - (middleThirdEndpoints w).1) / 3 := by
    simp [BinarySubdivisionTree.gapLeft, middleThirdTree, middleThirdEndpoints_append]
  have hr : middleThirdTree.gapRight w = (middleThirdEndpoints w).2 -
      ((middleThirdEndpoints w).2 - (middleThirdEndpoints w).1) / 3 := by
    simp [BinarySubdivisionTree.gapRight, middleThirdTree, middleThirdEndpoints_append]
  rw [hl, hr, pow_succ, ← middleThirdEndpoints_sub]
  ring

/-- Benchmark lower bound: the middle-third Cantor subdivision tree has Newhouse thickness at least
`1`. -/
theorem one_le_newhouseThickness_middleThirdTree :
    1 ≤ newhouseThickness middleThirdTree.limitSet := by
  have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
  rw [h1]
  refine middleThirdTree.ofReal_le_newhouseThickness fun w ↦ ?_
  simp only [BinarySubdivisionTree.gapLeft, BinarySubdivisionTree.gapRight, middleThirdTree,
    middleThirdEndpoints_append]
  dsimp
  constructor <;> linarith

/-- Bijective encoding from `ℕ` to finite binary words `List Bool`. -/
def natToBoolList : ℕ → List Bool
  | 0 => []
  | n + 1 => decide (n % 2 = 1) :: natToBoolList (n / 2)

/-- Bijective decoding from finite binary words `List Bool` to `ℕ`. -/
def boolListToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => 2 * boolListToNat bs + (if b then 2 else 1)

/-- Left inverse property for `PaperLib.Topology.natToBoolList` and
`PaperLib.Topology.boolListToNat`. -/
@[simp]
theorem natToBoolList_boolListToNat (w : List Bool) :
    natToBoolList (boolListToNat w) = w := by
  induction w with
  | nil => simp [boolListToNat, natToBoolList]
  | cons b w ih =>
    cases b <;> simp only [boolListToNat, natToBoolList, Bool.false_eq_true, ↓reduceIte]
    · have h1 : (2 * boolListToNat w) % 2 = 0 := by omega
      have h2 : (2 * boolListToNat w) / 2 = boolListToNat w := by omega
      simp [h1, h2, ih]
    · have h1 : (2 * boolListToNat w + 1) % 2 = 1 := by omega
      have h2 : (2 * boolListToNat w + 1) / 2 = boolListToNat w := by omega
      simp [h1, h2, ih]

/-- Right inverse property for `PaperLib.Topology.natToBoolList` and
`PaperLib.Topology.boolListToNat`. -/
@[simp]
theorem boolListToNat_natToBoolList (n : ℕ) :
    boolListToNat (natToBoolList n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [natToBoolList, boolListToNat]
    | succ n =>
      rw [natToBoolList, boolListToNat, ih (n / 2) (Nat.lt_succ_of_le (Nat.div_le_self n 2))]
      by_cases h : n % 2 = 1 <;> simp [h] <;> omega

/-- Canonical `GapPresentation` for the limit set of any `BinarySubdivisionTree`. -/
def BinarySubdivisionTree.gapPresentation (T : BinarySubdivisionTree) :
    GapPresentation T.limitSet where
  gap n := (T.gapLeft (natToBoolList n), T.gapRight (natToBoolList n))
  isGap n := T.isBoundedGap_gap (natToBoolList n)
  injective m n h := by simpa using congrArg boolListToNat (T.gap_inj h)
  surjective a b hab := by
    obtain ⟨w, rfl, rfl⟩ := T.isBoundedGap_limitSet_iff.mp hab
    exact ⟨boolListToNat w, by simp⟩

end ConcreteConstructions

end PaperLib.Topology
