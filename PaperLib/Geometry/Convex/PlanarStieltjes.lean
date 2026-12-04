module

public import PaperLib.Geometry.Convex.PlanarArcLength
public import Mathlib.MeasureTheory.Measure.Stieltjes

import PaperLib.MeasureTheory.Measure.Lattice
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Planar Arc-Length Functions and Stieltjes Measure Lattice

This module constructs the midpoint-regular planar arc-length semimodule `Convex.PlanarArcLength θ`
on $(-\theta, \theta)$, its locally finite Borel measure bijection via `PlanarArcLength.measure`
and `PlanarArcLength.ofMeasure`, the precedence preorder `Convex.Precedes`, and the distributive
measure-lattice infimum `Convex.arcLengthInf` together with additive complements
`Convex.subArcLengthInf`. All declarations remain strictly under standard Lean axioms.

## Main declarations

- `Convex.PlanarArcLength`: bundled functions on `ℝ` supported on `Set.Ioo (-θ) θ`, monotone and
  midpoint-regular on `Set.Ioo (-θ) θ` and vanishing at `0`, with `AddCommMonoid` and `Module ℝ≥0`
  instances and `Convex.PlanarArcLength.ext_on_Ioo`.
- `Convex.PlanarArcLength.measure`, `Convex.PlanarArcLength.ofMeasure`,
  `Convex.PlanarArcLength.ofMeasure_measure`, `Convex.PlanarArcLength.measure_ofMeasure`,
  `Convex.PlanarArcLength.sub_eq_measureReal`: locally finite Borel measure correspondence on
  `Set.Ioo (-θ) θ` and midpoint-regular increment formula.
- `Convex.Precedes`, `Convex.precedes_iff_measure_le`, `Convex.arcLengthInf`,
  `Convex.subArcLengthInf`: precedence partial order, measure-dominance equivalence, and
  distributive infimum (`Convex.add_arcLengthInf`) with additive complement
  (`Convex.subArcLengthInf_add_arcLengthInf`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace NNReal ENNReal Pointwise RealInnerProductSpace

namespace Convex


/-! ### 1. Midpoint-regular planar arc-length semimodule -/

section PlanarArcLengthSemimodule

private lemma bddBelow_Ioo_right {θ : ℝ} {g : ℝ → ℝ} (hg : MonotoneOn g (Set.Ioo (-θ) θ))
    {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) : BddBelow (g '' Set.Ioo t θ) :=
  ⟨g t, fun _ ⟨_, hs, h⟩ ↦ h ▸ hg ht ⟨ht.1.trans hs.1, hs.2⟩ hs.1.le⟩

private lemma bddAbove_Ioo_left {θ : ℝ} {g : ℝ → ℝ} (hg : MonotoneOn g (Set.Ioo (-θ) θ))
    {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) : BddAbove (g '' Set.Ioo (-θ) t) :=
  ⟨g t, fun _ ⟨_, hs, h⟩ ↦ h ▸ hg ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2.le⟩

private lemma tendsto_nhdsGT_sInf_of_monotoneOn {θ : ℝ} {g : ℝ → ℝ}
    (hg : MonotoneOn g (Set.Ioo (-θ) θ)) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    Tendsto g (𝓝[>] t) (𝓝 (sInf (g '' Set.Ioo t θ))) :=
  (hg.mono (Set.Ioo_subset_Ioo_left ht.1.le)).tendsto_nhdsWithin_Ioo_right
    (Set.nonempty_Ioo.mpr ht.2) (bddBelow_Ioo_right hg ht)

private lemma tendsto_nhdsLT_sSup_of_monotoneOn {θ : ℝ} {g : ℝ → ℝ}
    (hg : MonotoneOn g (Set.Ioo (-θ) θ)) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    Tendsto g (𝓝[<] t) (𝓝 (sSup (g '' Set.Ioo (-θ) t))) :=
  (hg.mono (Set.Ioo_subset_Ioo_right ht.2.le)).tendsto_nhdsWithin_Ioo_left
    (Set.nonempty_Ioo.mpr ht.1) (bddAbove_Ioo_left hg ht)

private lemma sInf_Ioo_eq_of_tendsto {θ : ℝ} {g : ℝ → ℝ} (hg : MonotoneOn g (Set.Ioo (-θ) θ))
    {t L : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) (h : Tendsto g (𝓝[>] t) (𝓝 L)) :
    sInf (g '' Set.Ioo t θ) = L :=
  tendsto_nhds_unique (tendsto_nhdsGT_sInf_of_monotoneOn hg ht) h

private lemma sSup_Ioo_eq_of_tendsto {θ : ℝ} {g : ℝ → ℝ} (hg : MonotoneOn g (Set.Ioo (-θ) θ))
    {t L : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) (h : Tendsto g (𝓝[<] t) (𝓝 L)) :
    sSup (g '' Set.Ioo (-θ) t) = L :=
  tendsto_nhds_unique (tendsto_nhdsLT_sSup_of_monotoneOn hg ht) h

/-- Midpoint-regular monotone functions on `Set.Ioo (-θ) θ` vanishing at `0` and extended by `0`
outside `Set.Ioo (-θ) θ`. -/
structure PlanarArcLength (θ : ℝ) where
  /-- Underlying function `ℝ → ℝ`. -/
  toFun : ℝ → ℝ
  monotoneOn' : MonotoneOn toFun (Set.Ioo (-θ) θ)
  map_zero' : toFun 0 = 0
  midpoint_reg' : ∀ t ∈ Set.Ioo (-θ) θ,
    toFun t = (sInf (toFun '' Set.Ioo t θ) + sSup (toFun '' Set.Ioo (-θ) t)) / 2
  eq_zero_of_notMem' : ∀ t ∉ Set.Ioo (-θ) θ, toFun t = 0

namespace PlanarArcLength

instance instFunLike {θ : ℝ} : FunLike (PlanarArcLength θ) ℝ ℝ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext] theorem ext {θ : ℝ} {f g : PlanarArcLength θ} (h : ∀ t, f t = g t) : f = g :=
  DFunLike.ext f g h

theorem eq_zero_of_notMem {θ : ℝ} (f : PlanarArcLength θ) {t : ℝ} (ht : t ∉ Set.Ioo (-θ) θ) :
    f t = 0 :=
  f.eq_zero_of_notMem' t ht

/-- Two elements of `PlanarArcLength θ` are equal iff they agree on `Set.Ioo (-θ) θ`. -/
theorem ext_on_Ioo {θ : ℝ} {f g : PlanarArcLength θ}
    (h : ∀ t ∈ Set.Ioo (-θ) θ, f t = g t) : f = g := by
  ext t; by_cases ht : t ∈ Set.Ioo (-θ) θ
  · exact h t ht
  · rw [f.eq_zero_of_notMem ht, g.eq_zero_of_notMem ht]

theorem monotoneOn {θ : ℝ} (f : PlanarArcLength θ) : MonotoneOn f (Set.Ioo (-θ) θ) :=
  f.monotoneOn'

@[simp, grind =] theorem map_zero {θ : ℝ} (f : PlanarArcLength θ) : f 0 = 0 := f.map_zero'

theorem midpoint_reg {θ : ℝ} (f : PlanarArcLength θ) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    f t = (sInf (f '' Set.Ioo t θ) + sSup (f '' Set.Ioo (-θ) t)) / 2 :=
  f.midpoint_reg' t ht

instance instZero {θ : ℝ} : Zero (PlanarArcLength θ) where
  zero := {
    toFun := 0
    monotoneOn' := fun _ _ _ _ _ ↦ le_rfl
    map_zero' := rfl
    midpoint_reg' := fun t ht ↦ by
      have h1 : ((0 : ℝ → ℝ) '' Set.Ioo t θ) = {0} := (Set.nonempty_Ioo.mpr ht.2).image_const 0
      have h2 : ((0 : ℝ → ℝ) '' Set.Ioo (-θ) t) = {0} := (Set.nonempty_Ioo.mpr ht.1).image_const 0
      change (0 : ℝ) = _; rw [h1, h2]; simp
    eq_zero_of_notMem' := fun _ _ ↦ rfl
  }

@[simp, grind =] theorem zero_apply {θ : ℝ} (t : ℝ) : (0 : PlanarArcLength θ) t = 0 := by rfl

instance instInhabited {θ : ℝ} : Inhabited (PlanarArcLength θ) := ⟨0⟩

instance instAdd {θ : ℝ} : Add (PlanarArcLength θ) where
  add f g := {
    toFun := fun t ↦ f t + g t
    monotoneOn' := fun _ ha _ hb hab ↦
      add_le_add (f.monotoneOn ha hb hab) (g.monotoneOn ha hb hab)
    map_zero' := by simp
    midpoint_reg' := fun t ht ↦ by
      have hm : MonotoneOn (fun s ↦ f s + g s) (Set.Ioo (-θ) θ) :=
        fun _ ha _ hb hab ↦ add_le_add (f.monotoneOn ha hb hab) (g.monotoneOn ha hb hab)
      rw [sInf_Ioo_eq_of_tendsto hm ht ((tendsto_nhdsGT_sInf_of_monotoneOn f.monotoneOn ht).add
          (tendsto_nhdsGT_sInf_of_monotoneOn g.monotoneOn ht)),
        sSup_Ioo_eq_of_tendsto hm ht ((tendsto_nhdsLT_sSup_of_monotoneOn f.monotoneOn ht).add
          (tendsto_nhdsLT_sSup_of_monotoneOn g.monotoneOn ht)),
        f.midpoint_reg ht, g.midpoint_reg ht]
      ring
    eq_zero_of_notMem' := fun t ht ↦ by simp [f.eq_zero_of_notMem ht, g.eq_zero_of_notMem ht]
  }

@[simp, grind =] theorem add_apply {θ : ℝ} (f g : PlanarArcLength θ) (t : ℝ) :
    (f + g) t = f t + g t := by rfl

instance instAddCommMonoid {θ : ℝ} : AddCommMonoid (PlanarArcLength θ) where
  nsmul := nsmulRec
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  add_comm _ _ := ext fun _ ↦ add_comm _ _

instance instSMulNNReal {θ : ℝ} : SMul ℝ≥0 (PlanarArcLength θ) where
  smul c f := {
    toFun := fun t ↦ (c : ℝ) * f t
    monotoneOn' := fun _ ha _ hb hab ↦ mul_le_mul_of_nonneg_left (f.monotoneOn ha hb hab) c.2
    map_zero' := by simp
    midpoint_reg' := fun t ht ↦ by
      have hm : MonotoneOn (fun s ↦ (c : ℝ) * f s) (Set.Ioo (-θ) θ) :=
        fun _ ha _ hb hab ↦ mul_le_mul_of_nonneg_left (f.monotoneOn ha hb hab) c.2
      rw [sInf_Ioo_eq_of_tendsto hm ht
          ((tendsto_nhdsGT_sInf_of_monotoneOn f.monotoneOn ht).const_mul (c : ℝ)),
        sSup_Ioo_eq_of_tendsto hm ht
          ((tendsto_nhdsLT_sSup_of_monotoneOn f.monotoneOn ht).const_mul (c : ℝ)),
        f.midpoint_reg ht]
      ring
    eq_zero_of_notMem' := fun t ht ↦ by simp [f.eq_zero_of_notMem ht]
  }

@[simp, grind =] theorem smul_apply {θ : ℝ} (c : ℝ≥0) (f : PlanarArcLength θ) (t : ℝ) :
    (c • f) t = (c : ℝ) * f t := by rfl

instance instModuleNNReal {θ : ℝ} : Module ℝ≥0 (PlanarArcLength θ) where
  one_smul _ := ext fun _ ↦ one_mul _
  mul_smul _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  smul_zero _ := ext fun _ ↦ mul_zero _
  smul_add _ _ _ := ext fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_mul _ _ _
  zero_smul _ := ext fun _ ↦ zero_mul _

end PlanarArcLength

end PlanarArcLengthSemimodule

/-! ### 2. Locally finite Borel measure bijection, precedence, and lattice infimum -/

section MeasureLattice

/-- Precedence order on `PlanarArcLength θ`: `Precedes f g` iff `g - f` is monotone on
`Set.Ioo (-θ) θ`. -/
def Precedes {θ : ℝ} (f g : PlanarArcLength θ) : Prop :=
  MonotoneOn (fun t ↦ g t - f t) (Set.Ioo (-θ) θ)

/-- Definitional unfolding of `Convex.Precedes`. -/
theorem precedes_def {θ : ℝ} (f g : PlanarArcLength θ) :
    Precedes f g = MonotoneOn (fun t ↦ g t - f t) (Set.Ioo (-θ) θ) := by rfl

@[simp, grind =] theorem precedes_iff {θ : ℝ} {f g : PlanarArcLength θ} :
    Precedes f g ↔ MonotoneOn (fun t ↦ g t - f t) (Set.Ioo (-θ) θ) := by rfl

/-- Pointwise difference `g - f` as an element of `PlanarArcLength θ` when `Precedes f g`. -/
def PlanarArcLength.subOfPrecedes {θ : ℝ} {f g : PlanarArcLength θ}
    (h : Precedes f g) : PlanarArcLength θ where
  toFun := fun t ↦ g t - f t
  monotoneOn' := h
  map_zero' := by simp
  midpoint_reg' := fun t ht ↦ by
    have hg_eq : ∀ s, g s = f s + (g s - f s) := fun s ↦ (add_sub_cancel _ _).symm
    have hR := sInf_Ioo_eq_of_tendsto g.monotoneOn ht (by
      simpa [← hg_eq] using (tendsto_nhdsGT_sInf_of_monotoneOn f.monotoneOn ht).add
        (tendsto_nhdsGT_sInf_of_monotoneOn h ht))
    have hL := sSup_Ioo_eq_of_tendsto g.monotoneOn ht (by
      simpa [← hg_eq] using (tendsto_nhdsLT_sSup_of_monotoneOn f.monotoneOn ht).add
        (tendsto_nhdsLT_sSup_of_monotoneOn h ht))
    linarith [f.midpoint_reg ht, g.midpoint_reg ht]
  eq_zero_of_notMem' := fun t ht ↦ by simp [f.eq_zero_of_notMem ht, g.eq_zero_of_notMem ht]

@[simp, grind =] theorem PlanarArcLength.subOfPrecedes_apply {θ : ℝ} {f g : PlanarArcLength θ}
    (h : Precedes f g) (t : ℝ) : PlanarArcLength.subOfPrecedes h t = g t - f t := by rfl

@[simp] theorem PlanarArcLength.add_subOfPrecedes {θ : ℝ} {f g : PlanarArcLength θ}
    (h : Precedes f g) : f + PlanarArcLength.subOfPrecedes h = g := by ext t; simp

local instance instCompactIccSpaceIooPlanarStieltjes (a b : ℝ) :
    CompactIccSpace (Set.Ioo a b) where
  isCompact_Icc {x y} := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, show Subtype.val '' Set.Icc x y =
      Set.Icc (x : ℝ) (y : ℝ) from by
        ext z; simp only [Set.mem_image, Set.mem_Icc, Subtype.exists]
        exact ⟨fun ⟨_, _, hw, hzw⟩ ↦ hzw ▸ hw, fun hz ↦
          ⟨z, ⟨lt_of_lt_of_le x.2.1 hz.1, lt_of_le_of_lt hz.2 y.2.2⟩, hz, rfl⟩⟩]
    exact isCompact_Icc

local instance instDenselyOrderedIooPlanarStieltjes (a b : ℝ) :
    DenselyOrdered (Set.Ioo a b) where
  dense x y hxy :=
    ⟨⟨((x : ℝ) + y) / 2, ⟨by linarith [x.2.1, y.2.1], by linarith [x.2.2, y.2.2]⟩⟩,
      Subtype.mk_lt_mk.mpr (by linarith [Subtype.mk_lt_mk.mp hxy]),
      Subtype.mk_lt_mk.mpr (by linarith [Subtype.mk_lt_mk.mp hxy])⟩

private lemma stieltjesIoo_mono_aux {θ : ℝ} {g : ℝ → ℝ} (hg : MonotoneOn g (Set.Ioo (-θ) θ))
    {x y : Set.Ioo (-θ) θ} (hxy : x ≤ y) :
    sInf (g '' Set.Ioo (x : ℝ) θ) ≤ sInf (g '' Set.Ioo (y : ℝ) θ) := by
  rcases eq_or_lt_of_le (Subtype.coe_le_coe.mpr hxy) with heq | hlt
  · simp [heq]
  · refine csInf_le_csInf (bddBelow_Ioo_right hg x.2) ((Set.nonempty_Ioo.mpr y.2.2).image _) ?_
    exact Set.image_mono (Set.Ioo_subset_Ioo_left hlt.le)

private noncomputable def stieltjesIoo {θ : ℝ} (f : PlanarArcLength θ) :
    StieltjesFunction (Set.Ioo (-θ) θ) where
  toFun x := sInf (f '' Set.Ioo (x : ℝ) θ)
  mono' _ _ hxy := stieltjesIoo_mono_aux f.monotoneOn hxy
  right_continuous' x := by
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    obtain ⟨_, ⟨s₀, hs₀, rfl⟩, hs₀_lt⟩ := exists_lt_of_csInf_lt
      ((Set.nonempty_Ioo.mpr x.2.2).image f) (lt_add_of_pos_right _ hε)
    refine ⟨s₀ - x, sub_pos.mpr hs₀.1, fun y hy hd ↦ ?_⟩
    have hxy : (x : ℝ) ≤ y := Subtype.coe_le_coe.mpr hy
    have hys₀ : (y : ℝ) < s₀ := by
      have : |(y : ℝ) - x| < s₀ - x := hd
      rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at this; linarith
    have hge := stieltjesIoo_mono_aux f.monotoneOn hy
    let m : ℝ := ((y : ℝ) + s₀) / 2
    have hle := ((csInf_le (bddBelow_Ioo_right f.monotoneOn y.2)
      ⟨m, ⟨by dsimp [m]; linarith, by dsimp [m]; linarith [hs₀.2]⟩, rfl⟩).trans
      (f.monotoneOn ⟨by dsimp [m]; linarith [y.2.1], by dsimp [m]; linarith [hs₀.2]⟩
        ⟨x.2.1.trans hs₀.1, hs₀.2⟩ (by dsimp [m]; linarith))).trans_lt hs₀_lt
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]; linarith

private lemma leftLim_stieltjesIoo {θ : ℝ} (f : PlanarArcLength θ) (x : Set.Ioo (-θ) θ) :
    Function.leftLim (stieltjesIoo f) x = sSup (f '' Set.Ioo (-θ) (x : ℝ)) := by
  have : (𝓝[<] x).NeBot := nhdsLT_neBot_of_exists_lt ⟨⟨(-θ + x) / 2,
    ⟨by linarith [x.2.1], by linarith [x.2.1, x.2.2]⟩⟩,
    Subtype.mk_lt_mk.mpr (by linarith [x.2.1])⟩
  refine tendsto_nhds_unique ((stieltjesIoo f).mono.tendsto_leftLim x) ?_
  rw [tendsto_order]; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨_, ⟨s₀, hs₀, rfl⟩, has₀⟩ :=
      exists_lt_of_lt_csSup ((Set.nonempty_Ioo.mpr x.2.1).image f) ha
    filter_upwards [Ioo_mem_nhdsLT (Subtype.mk_lt_mk.mpr hs₀.2 :
      (⟨s₀, ⟨hs₀.1, hs₀.2.trans x.2.2⟩⟩ : Set.Ioo (-θ) θ) < x)] with y hy
    exact has₀.trans_le (le_csInf ((Set.nonempty_Ioo.mpr y.2.2).image f) fun _ ⟨_, hu, h⟩ ↦ h ▸
      f.monotoneOn ⟨hs₀.1, hs₀.2.trans x.2.2⟩ ⟨y.2.1.trans hu.1, hu.2⟩
        ((Subtype.mk_lt_mk.mp hy.1).trans hu.1).le)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    let m : ℝ := ((y : ℝ) + x) / 2
    have hyx : (y : ℝ) < x := Subtype.mk_lt_mk.mp hy
    exact ((csInf_le (bddBelow_Ioo_right f.monotoneOn y.2)
      ⟨m, ⟨by dsimp [m]; linarith, by dsimp [m]; linarith [x.2.2]⟩, rfl⟩).trans
      (le_csSup (bddAbove_Ioo_left f.monotoneOn x.2)
        ⟨m, ⟨by dsimp [m]; linarith [y.2.1], by dsimp [m]; linarith⟩, rfl⟩)).trans_lt hb

/-- The locally finite Borel measure on `ℝ` concentrated on `Set.Ioo (-θ) θ` associated with
`f : PlanarArcLength θ` (zero when `θ ≤ 0`). -/
noncomputable def PlanarArcLength.measure {θ : ℝ} (f : PlanarArcLength θ) : Measure ℝ := by
  classical exact if 0 < θ then (stieltjesIoo f).measure.map Subtype.val else 0

private lemma measurableEmbedding_coe_Ioo (θ : ℝ) :
    MeasurableEmbedding (Subtype.val : Set.Ioo (-θ) θ → ℝ) :=
  MeasurableEmbedding.subtype_coe isOpen_Ioo.measurableSet

private lemma measure_apply_eq_stieltjesIoo {θ : ℝ} (hθ0 : 0 < θ) (f : PlanarArcLength θ)
    (S : Set ℝ) : f.measure S = (stieltjesIoo f).measure (Subtype.val ⁻¹' S) := by
  classical
  simp only [PlanarArcLength.measure, ite_eq_left_iff.mpr fun h ↦ (h hθ0).elim]
  exact (measurableEmbedding_coe_Ioo θ).map_apply _ _

@[simp] theorem PlanarArcLength.measure_compl_Ioo {θ : ℝ} (f : PlanarArcLength θ) :
    f.measure (Set.Ioo (-θ) θ)ᶜ = 0 := by
  by_cases hθ0 : 0 < θ
  · rw [measure_apply_eq_stieltjesIoo hθ0,
      show (Subtype.val : Set.Ioo (-θ) θ → ℝ) ⁻¹' (Set.Ioo (-θ) θ)ᶜ = ∅ from by ext x; simp,
      measure_empty]
  · simp [PlanarArcLength.measure, hθ0]

theorem PlanarArcLength.measure_Ioc {θ : ℝ} (f : PlanarArcLength θ) {a b : ℝ}
    (ha : a ∈ Set.Ioo (-θ) θ) (hb : b ∈ Set.Ioo (-θ) θ) :
    f.measure (Set.Ioc a b) =
      ENNReal.ofReal (sInf (f '' Set.Ioo b θ) - sInf (f '' Set.Ioo a θ)) := by
  rw [measure_apply_eq_stieltjesIoo (by linarith [ha.1, ha.2])]
  exact (StieltjesFunction.measure_Ioc (stieltjesIoo f) ⟨a, ha⟩ ⟨b, hb⟩)

theorem PlanarArcLength.measure_Ioo {θ : ℝ} (f : PlanarArcLength θ) {a b : ℝ}
    (ha : a ∈ Set.Ioo (-θ) θ) (hb : b ∈ Set.Ioo (-θ) θ) :
    f.measure (Set.Ioo a b) =
      ENNReal.ofReal (sSup (f '' Set.Ioo (-θ) b) - sInf (f '' Set.Ioo a θ)) := by
  rw [measure_apply_eq_stieltjesIoo (by linarith [ha.1, ha.2])]
  rw [show (Subtype.val : Set.Ioo (-θ) θ → ℝ) ⁻¹' Set.Ioo a b =
      Set.Ioo (⟨a, ha⟩ : Set.Ioo (-θ) θ) ⟨b, hb⟩ from rfl,
    StieltjesFunction.measure_Ioo, leftLim_stieltjesIoo]; rfl

theorem PlanarArcLength.measure_Icc {θ : ℝ} (f : PlanarArcLength θ) {a b : ℝ}
    (ha : a ∈ Set.Ioo (-θ) θ) (hb : b ∈ Set.Ioo (-θ) θ) :
    f.measure (Set.Icc a b) =
      ENNReal.ofReal (sInf (f '' Set.Ioo b θ) - sSup (f '' Set.Ioo (-θ) a)) := by
  rw [measure_apply_eq_stieltjesIoo (by linarith [ha.1, ha.2])]
  rw [show (Subtype.val : Set.Ioo (-θ) θ → ℝ) ⁻¹' Set.Icc a b =
      Set.Icc (⟨a, ha⟩ : Set.Ioo (-θ) θ) ⟨b, hb⟩ from rfl,
    StieltjesFunction.measure_Icc, leftLim_stieltjesIoo]; rfl

theorem PlanarArcLength.measure_Ico {θ : ℝ} (f : PlanarArcLength θ) {a b : ℝ}
    (ha : a ∈ Set.Ioo (-θ) θ) (hb : b ∈ Set.Ioo (-θ) θ) :
    f.measure (Set.Ico a b) =
      ENNReal.ofReal (sSup (f '' Set.Ioo (-θ) b) - sSup (f '' Set.Ioo (-θ) a)) := by
  rw [measure_apply_eq_stieltjesIoo (by linarith [ha.1, ha.2])]
  rw [show (Subtype.val : Set.Ioo (-θ) θ → ℝ) ⁻¹' Set.Ico a b =
      Set.Ico (⟨a, ha⟩ : Set.Ioo (-θ) θ) ⟨b, hb⟩ from rfl,
    StieltjesFunction.measure_Ico, leftLim_stieltjesIoo, leftLim_stieltjesIoo]

theorem PlanarArcLength.measure_singleton {θ : ℝ} (f : PlanarArcLength θ) {t : ℝ}
    (ht : t ∈ Set.Ioo (-θ) θ) :
    f.measure {t} =
      ENNReal.ofReal (sInf (f '' Set.Ioo t θ) - sSup (f '' Set.Ioo (-θ) t)) := by
  rw [measure_apply_eq_stieltjesIoo (by linarith [ht.1, ht.2])]
  rw [show (Subtype.val : Set.Ioo (-θ) θ → ℝ) ⁻¹' {t} = {(⟨t, ht⟩ : Set.Ioo (-θ) θ)} by
      ext x; simp [Subtype.ext_iff],
    StieltjesFunction.measure_singleton, leftLim_stieltjesIoo]; rfl

theorem PlanarArcLength.measure_Icc_ne_top {θ : ℝ} (f : PlanarArcLength θ) {a b : ℝ}
    (ha : -θ < a) (hb : b < θ) : f.measure (Set.Icc a b) ≠ ⊤ := by
  rcases le_or_gt a b with hab | hab
  · rw [f.measure_Icc ⟨ha, hab.trans_lt hb⟩ ⟨ha.trans_le hab, hb⟩]; exact ENNReal.ofReal_ne_top
  · rw [Set.Icc_eq_empty (not_le.mpr hab), measure_empty]; exact ENNReal.zero_ne_top

instance PlanarArcLength.instSigmaFiniteMeasure {θ : ℝ} (f : PlanarArcLength θ) :
    SigmaFinite f.measure := by
  by_cases hθ0 : 0 < θ
  · refine ⟨⟨{
      set := fun | 0 => (Set.Ioo (-θ) θ)ᶜ
                 | k + 1 => Set.Icc (-(θ * ((k : ℝ) + 1) / ((k : ℝ) + 2)))
                              (θ * ((k : ℝ) + 1) / ((k : ℝ) + 2))
      set_mem := fun _ ↦ trivial
      finite := fun
        | 0 => by simp
        | k + 1 => by
          have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
          have hlt : θ * ((k : ℝ) + 1) / ((k : ℝ) + 2) < θ := by rw [div_lt_iff₀ hk]; nlinarith
          exact (f.measure_Icc_ne_top (neg_lt_neg hlt) hlt).lt_top
      spanning := by
        ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        by_cases hx : x ∈ Set.Ioo (-θ) θ
        · obtain ⟨k, hk⟩ := exists_nat_gt (2 * |x| / (θ - |x|))
          have hax : |x| < θ := abs_lt.mpr hx
          have hmul : 2 * |x| < (k : ℝ) * (θ - |x|) := (div_lt_iff₀ (sub_pos.mpr hax)).mp hk
          refine ⟨k + 1, abs_le.mp ((le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)).mpr
            (by nlinarith [abs_nonneg x]))⟩
        · exact ⟨0, hx⟩ }⟩⟩
  · have : f.measure = 0 := by simp [PlanarArcLength.measure, hθ0]
    rw [this]; infer_instance

@[simp] theorem PlanarArcLength.measure_zero {θ : ℝ} :
    (0 : PlanarArcLength θ).measure = 0 := by
  by_cases hθ0 : 0 < θ
  · have hst : stieltjesIoo (0 : PlanarArcLength θ) = 0 := by
      ext x
      have hconst : Tendsto (0 : PlanarArcLength θ) (𝓝[>] (x : ℝ)) (𝓝 0) :=
        (tendsto_const_nhds (x := (0 : ℝ))).congr fun s ↦ (PlanarArcLength.zero_apply s).symm
      exact sInf_Ioo_eq_of_tendsto (0 : PlanarArcLength θ).monotoneOn x.2 hconst
    simp [PlanarArcLength.measure, hθ0, hst]
  · simp [PlanarArcLength.measure, hθ0]

theorem PlanarArcLength.measure_add {θ : ℝ} (f g : PlanarArcLength θ) :
    (f + g).measure = f.measure + g.measure := by
  by_cases hθ0 : 0 < θ
  · have hst : stieltjesIoo (f + g) = stieltjesIoo f + stieltjesIoo g := by
      ext x; exact sInf_Ioo_eq_of_tendsto (f + g).monotoneOn x.2
        ((tendsto_nhdsGT_sInf_of_monotoneOn f.monotoneOn x.2).add
          (tendsto_nhdsGT_sInf_of_monotoneOn g.monotoneOn x.2))
    ext S _; rw [measure_apply_eq_stieltjesIoo hθ0, hst, StieltjesFunction.measure_add]
    simp [measure_apply_eq_stieltjesIoo hθ0]
  · simp [PlanarArcLength.measure, hθ0]

theorem PlanarArcLength.measure_smul {θ : ℝ} (c : ℝ≥0) (f : PlanarArcLength θ) :
    (c • f).measure = c • f.measure := by
  by_cases hθ0 : 0 < θ
  · have hst : stieltjesIoo (c • f) = c • stieltjesIoo f := by
      ext x; exact sInf_Ioo_eq_of_tendsto (c • f).monotoneOn x.2
        ((tendsto_nhdsGT_sInf_of_monotoneOn f.monotoneOn x.2).const_mul (c : ℝ))
    ext S _; rw [measure_apply_eq_stieltjesIoo hθ0, hst, StieltjesFunction.measure_smul]
    simp [measure_apply_eq_stieltjesIoo hθ0]
  · simp [PlanarArcLength.measure, hθ0]

private noncomputable def rawOfMeasure (θ : ℝ) (μ : Measure ℝ) (t : ℝ) : ℝ := by
  classical
  exact if t ∈ Set.Ioo (-θ) θ then
    if 0 < t then (1 / 2 : ℝ) * μ.real {0} + μ.real (Set.Ioo 0 t) + (1 / 2 : ℝ) * μ.real {t}
    else if t < 0 then
      -((1 / 2 : ℝ) * μ.real {t} + μ.real (Set.Ioo t 0) + (1 / 2 : ℝ) * μ.real {0})
    else 0
  else 0

private lemma measureReal_union_le {μ : Measure ℝ} {A B C : Set ℝ} (hAB : Disjoint A B)
    (hB : MeasurableSet B) (hC : μ C ≠ ⊤) (hAC : A ⊆ C) (hBC : B ⊆ C) :
    μ.real (A ∪ B) = μ.real A + μ.real B :=
  measureReal_union hAB hB (ne_top_of_le_ne_top hC (measure_mono hAC))
    (ne_top_of_le_ne_top hC (measure_mono hBC))

private lemma measureReal_Ioo_split (μ : Measure ℝ) {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (hfin : μ (Set.Icc a c) ≠ ⊤) :
    μ.real (Set.Ioo a c) = μ.real (Set.Ioo a b) + μ.real {b} + μ.real (Set.Ioo b c) := by
  have hun : Set.Ioo a c = (Set.Ioo a b ∪ {b}) ∪ Set.Ioo b c := by
    rw [Set.Ioo_union_right hab, Set.Ioc_union_Ioo_eq_Ioo hab.le hbc]
  have hd1 : Disjoint (Set.Ioo a b) {b} :=
    Set.disjoint_singleton_right.mpr fun (h : b ∈ Set.Ioo a b) ↦ lt_irrefl b h.2
  have hd2 : Disjoint (Set.Ioo a b ∪ {b}) (Set.Ioo b c) := Set.disjoint_union_left.mpr
    ⟨Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_irrefl _ (h1.2.trans h2.1),
      Set.disjoint_singleton_left.mpr fun (h : b ∈ Set.Ioo b c) ↦ lt_irrefl b h.1⟩
  have hsub1 : Set.Ioo a b ∪ {b} ⊆ Set.Icc a c := by
    rintro x (hx | rfl)
    · exact ⟨hx.1.le, (hx.2.trans hbc).le⟩
    · exact ⟨hab.le, hbc.le⟩
  rw [hun, measureReal_union_le hd2 isOpen_Ioo.measurableSet hfin hsub1
      (fun _ hx ↦ ⟨(hab.trans hx.1).le, hx.2.le⟩),
    measureReal_union_le hd1 (measurableSet_singleton b) hfin
      (fun _ hx ↦ ⟨hx.1.le, (hx.2.trans hbc).le⟩)
      (Set.singleton_subset_iff.mpr ⟨hab.le, hbc.le⟩)]

private lemma rawOfMeasure_sub {θ : ℝ} (hθ0 : 0 < θ) {μ : Measure ℝ}
    (hfin : ∀ a b, -θ < a → b < θ → μ (Set.Icc a b) ≠ ⊤)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Ioo (-θ) θ) (ht₂ : t₂ ∈ Set.Ioo (-θ) θ) (hlt : t₁ < t₂) :
    rawOfMeasure θ μ t₂ - rawOfMeasure θ μ t₁ =
      (1 / 2 : ℝ) * μ.real {t₁} + μ.real (Set.Ioo t₁ t₂) + (1 / 2 : ℝ) * μ.real {t₂} := by
  classical
  have h0 : (0 : ℝ) ∈ Set.Ioo (-θ) θ := ⟨neg_lt_zero.mpr hθ0, hθ0⟩
  simp only [rawOfMeasure, ht₁, ht₂, ↓reduceIte]
  rcases lt_trichotomy 0 t₁ with h01 | rfl | h10
  · simp only [h01, h01.trans hlt, ↓reduceIte,
      measureReal_Ioo_split μ h01 hlt (hfin 0 t₂ h0.1 ht₂.2)]; ring
  · simp only [hlt, lt_irrefl (0 : ℝ), ↓reduceIte]; ring
  · rcases lt_trichotomy 0 t₂ with h02 | rfl | h20
    · simp only [h02, not_lt.mpr h10.le, h10, ↓reduceIte,
        measureReal_Ioo_split μ h10 h02 (hfin t₁ t₂ ht₁.1 ht₂.2)]; ring
    · simp only [lt_irrefl (0 : ℝ), not_lt.mpr hlt.le, hlt, ↓reduceIte]; ring
    · simp only [not_lt.mpr h20.le, h20, not_lt.mpr h10.le, h10, ↓reduceIte,
        measureReal_Ioo_split μ hlt h20 (hfin t₁ 0 ht₁.1 h0.2)]; ring

private lemma monotoneOn_rawOfMeasure {θ : ℝ} (hθ0 : 0 < θ) {μ : Measure ℝ}
    (hfin : ∀ a b, -θ < a → b < θ → μ (Set.Icc a b) ≠ ⊤) :
    MonotoneOn (rawOfMeasure θ μ) (Set.Ioo (-θ) θ) := fun t₁ ht₁ t₂ ht₂ hle ↦ by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have := rawOfMeasure_sub hθ0 hfin ht₁ ht₂ hlt
    have : 0 ≤ (1 / 2 : ℝ) * μ.real {t₁} + μ.real (Set.Ioo t₁ t₂) +
      (1 / 2 : ℝ) * μ.real {t₂} := by positivity
    linarith

private lemma tendsto_measure_iInter_zero_Ioc {θ : ℝ} {μ : Measure ℝ}
    (hfin : ∀ a b, -θ < a → b < θ → μ (Set.Icc a b) ≠ ⊤) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    Tendsto (fun s ↦ μ.real (Set.Ioc t s)) (𝓝[>] t) (𝓝 0) := by
  let b := (t + θ) / 2
  have htb : t < b := by dsimp [b]; linarith [ht.2]
  let seq : ℕ → Set ℝ := fun n ↦ Set.Ioc t (t + (b - t) / ((n : ℝ) + 1))
  have hemp : (⋂ n : ℕ, seq n) = ∅ := by
    ext x; simp only [seq, Set.mem_iInter, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false,
      not_forall]
    by_cases hxt : t < x
    · obtain ⟨n, hn⟩ := exists_nat_gt ((b - t) / (x - t))
      exact ⟨n, fun h ↦ by
        have h1 := (div_lt_iff₀ (sub_pos.mpr hxt)).mp hn
        have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
          (by nlinarith [sub_pos.mpr hxt] : b - t < (x - t) * ((n : ℝ) + 1))
        linarith [h.2]⟩
    · exact ⟨0, fun h ↦ hxt h.1⟩
  have hm := tendsto_measure_iInter_atTop (μ := μ) (s := seq) (fun _ ↦ nullMeasurableSet_Ioc)
    (fun m n hmn ↦ Set.Ioc_subset_Ioc_right (add_le_add_right
      (div_le_div_of_nonneg_left (sub_pos.mpr htb).le (by positivity : (0 : ℝ) < (m : ℝ) + 1)
        (by exact_mod_cast Nat.add_le_add_right hmn 1)) t))
    ⟨0, ne_top_of_le_ne_top (hfin t b ht.1 (by dsimp [b]; linarith [ht.2])) (measure_mono
      fun x hx ↦ ⟨hx.1.le, by
        have hx2 : x ≤ t + (b - t) / ((0 : ℕ) + 1 : ℝ) := hx.2
        norm_num at hx2; linarith⟩)⟩
  rw [hemp, measure_empty] at hm
  refine (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (ENNReal.tendsto_nhds_zero.mpr ?_)
  intro ε hε; obtain ⟨N, hN⟩ := (ENNReal.tendsto_nhds_zero.mp hm ε hε).exists
  filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right t
    (div_pos (sub_pos.mpr htb) (by positivity : (0 : ℝ) < (N : ℝ) + 1)))] with s hs
  exact (measure_mono (Set.Ioc_subset_Ioc_right hs.2.le)).trans hN

private lemma tendsto_measure_iInter_zero_Ico {θ : ℝ} {μ : Measure ℝ}
    (hfin : ∀ a b, -θ < a → b < θ → μ (Set.Icc a b) ≠ ⊤) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    Tendsto (fun s ↦ μ.real (Set.Ico s t)) (𝓝[<] t) (𝓝 0) := by
  let a := (-θ + t) / 2
  have hat : a < t := by dsimp [a]; linarith [ht.1]
  let seq : ℕ → Set ℝ := fun n ↦ Set.Ico (t - (t - a) / ((n : ℝ) + 1)) t
  have hemp : (⋂ n : ℕ, seq n) = ∅ := by
    ext x; simp only [seq, Set.mem_iInter, Set.mem_Ico, Set.mem_empty_iff_false, iff_false,
      not_forall]
    by_cases hxt : x < t
    · obtain ⟨n, hn⟩ := exists_nat_gt ((t - a) / (t - x))
      exact ⟨n, fun h ↦ by
        have h1 := (div_lt_iff₀ (sub_pos.mpr hxt)).mp hn
        have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
          (by nlinarith [sub_pos.mpr hxt] : t - a < (t - x) * ((n : ℝ) + 1))
        linarith [h.1]⟩
    · exact ⟨0, fun h ↦ hxt h.2⟩
  have hm := tendsto_measure_iInter_atTop (μ := μ) (s := seq) (fun _ ↦ nullMeasurableSet_Ico)
    (fun m n hmn ↦ Set.Ico_subset_Ico_left (sub_le_sub_left
      (div_le_div_of_nonneg_left (sub_pos.mpr hat).le (by positivity : (0 : ℝ) < (m : ℝ) + 1)
        (by exact_mod_cast Nat.add_le_add_right hmn 1)) t))
    ⟨0, ne_top_of_le_ne_top (hfin a t (by dsimp [a]; linarith [ht.1]) ht.2) (measure_mono fun x hx ↦
      ⟨by have hx1 : t - (t - a) / ((0 : ℕ) + 1 : ℝ) ≤ x := hx.1; norm_num at hx1; linarith,
        hx.2.le⟩)⟩
  rw [hemp, measure_empty] at hm
  refine (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (ENNReal.tendsto_nhds_zero.mpr ?_)
  intro ε hε; obtain ⟨N, hN⟩ := (ENNReal.tendsto_nhds_zero.mp hm ε hε).exists
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self t
    (div_pos (sub_pos.mpr hat) (by positivity : (0 : ℝ) < (N : ℝ) + 1)))] with s hs
  exact (measure_mono (Set.Ico_subset_Ico_left hs.1.le)).trans hN

private lemma measureReal_Ioo_add_half_le_Ioc {θ : ℝ} {μ : Measure ℝ}
    (hfin : ∀ a b, -θ < a → b < θ → μ (Set.Icc a b) ≠ ⊤)
    {t s : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) (hs : s ∈ Set.Ioo (-θ) θ) (hts : t < s) :
    μ.real (Set.Ioo t s) + (1 / 2 : ℝ) * μ.real {s} ≤ μ.real (Set.Ioc t s) := by
  rw [← Set.Ioo_union_right hts, measureReal_union_le (by simp) (measurableSet_singleton s)
    (hfin t s ht.1 hs.2) Set.Ioo_subset_Icc_self (Set.singleton_subset_iff.mpr ⟨hts.le, le_rfl⟩)]
  linarith [measureReal_nonneg (μ := μ) (s := {s})]

private lemma measureReal_half_add_Ioo_le_Ico {θ : ℝ} {μ : Measure ℝ}
    (hfin : ∀ a b, -θ < a → b < θ → μ (Set.Icc a b) ≠ ⊤)
    {s t : ℝ} (hs : s ∈ Set.Ioo (-θ) θ) (ht : t ∈ Set.Ioo (-θ) θ) (hst : s < t) :
    (1 / 2 : ℝ) * μ.real {s} + μ.real (Set.Ioo s t) ≤ μ.real (Set.Ico s t) := by
  rw [← Set.Ioo_union_left hst, measureReal_union_le (by simp) (measurableSet_singleton s)
    (hfin s t hs.1 ht.2) Set.Ioo_subset_Icc_self (Set.singleton_subset_iff.mpr ⟨le_rfl, hst.le⟩)]
  linarith [measureReal_nonneg (μ := μ) (s := {s})]

private lemma tendsto_rawOfMeasure_nhdsGT {θ : ℝ} (hθ0 : 0 < θ) {μ : Measure ℝ}
    (hfin : ∀ a b, -θ < a → b < θ → μ (Set.Icc a b) ≠ ⊤) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    Tendsto (rawOfMeasure θ μ) (𝓝[>] t)
      (𝓝 (rawOfMeasure θ μ t + (1 / 2 : ℝ) * μ.real {t})) := by
  have h1 : Tendsto (fun s ↦ μ.real (Set.Ioo t s) + (1 / 2 : ℝ) * μ.real {s}) (𝓝[>] t) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_measure_iInter_zero_Ioc hfin ht)
      (Eventually.of_forall fun _ ↦ add_nonneg measureReal_nonneg
        (mul_nonneg (by positivity) measureReal_nonneg))
      (Eventually.mono (Ioo_mem_nhdsGT ht.2) fun s hs ↦
        measureReal_Ioo_add_half_le_Ioc hfin ht ⟨ht.1.trans hs.1, hs.2⟩ hs.1)
  have h2 := (tendsto_const_nhds (x := rawOfMeasure θ μ t + (1 / 2 : ℝ) * μ.real {t})).add h1
  rw [add_zero] at h2
  refine h2.congr' (Eventually.mono (Ioo_mem_nhdsGT ht.2) fun s hs ↦ ?_)
  linarith [rawOfMeasure_sub hθ0 hfin ht ⟨ht.1.trans hs.1, hs.2⟩ hs.1]

private lemma tendsto_rawOfMeasure_nhdsLT {θ : ℝ} (hθ0 : 0 < θ) {μ : Measure ℝ}
    (hfin : ∀ a b, -θ < a → b < θ → μ (Set.Icc a b) ≠ ⊤) {t : ℝ} (ht : t ∈ Set.Ioo (-θ) θ) :
    Tendsto (rawOfMeasure θ μ) (𝓝[<] t)
      (𝓝 (rawOfMeasure θ μ t - (1 / 2 : ℝ) * μ.real {t})) := by
  have h1 : Tendsto (fun s ↦ (1 / 2 : ℝ) * μ.real {s} + μ.real (Set.Ioo s t)) (𝓝[<] t) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_measure_iInter_zero_Ico hfin ht)
      (Eventually.of_forall fun _ ↦ add_nonneg
        (mul_nonneg (by positivity) measureReal_nonneg) measureReal_nonneg)
      (Eventually.mono (Ioo_mem_nhdsLT ht.1) fun s hs ↦
        measureReal_half_add_Ioo_le_Ico hfin ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2)
  have h2 := (tendsto_const_nhds (x := rawOfMeasure θ μ t - (1 / 2 : ℝ) * μ.real {t})).sub h1
  rw [sub_zero] at h2
  refine h2.congr' (Eventually.mono (Ioo_mem_nhdsLT ht.1) fun s hs ↦ ?_)
  linarith [rawOfMeasure_sub hθ0 hfin ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2]

/-- Reconstructs a `PlanarArcLength θ` from a Borel measure `μ` on `ℝ` when `0 < θ` and `μ` is
finite on compact subintervals of `Set.Ioo (-θ) θ` (returning `0` otherwise). -/
noncomputable def PlanarArcLength.ofMeasure {θ : ℝ} (hθ0 : 0 < θ) (μ : Measure ℝ) :
    PlanarArcLength θ := by
  classical
  exact if hfin : ∀ a b, -θ < a → b < θ → μ (Set.Icc a b) ≠ ⊤ then {
    toFun := rawOfMeasure θ μ
    monotoneOn' := monotoneOn_rawOfMeasure hθ0 hfin
    map_zero' := by simp [rawOfMeasure, hθ0]
    midpoint_reg' := fun t ht ↦ by
      have hm := monotoneOn_rawOfMeasure hθ0 hfin
      rw [sInf_Ioo_eq_of_tendsto hm ht (tendsto_rawOfMeasure_nhdsGT hθ0 hfin ht),
        sSup_Ioo_eq_of_tendsto hm ht (tendsto_rawOfMeasure_nhdsLT hθ0 hfin ht)]
      ring
    eq_zero_of_notMem' := fun t ht ↦ by simp [rawOfMeasure, ht]
  } else 0

private lemma ofMeasure_apply_eq_rawOfMeasure {θ : ℝ} (hθ0 : 0 < θ) {μ : Measure ℝ}
    (hfin : ∀ a b, -θ < a → b < θ → μ (Set.Icc a b) ≠ ⊤) (t : ℝ) :
    PlanarArcLength.ofMeasure hθ0 μ t = rawOfMeasure θ μ t := by
  dsimp only [PlanarArcLength.ofMeasure]; split_ifs; rfl

theorem PlanarArcLength.ofMeasure_apply_of_pos {θ : ℝ} (hθ0 : 0 < θ) {μ : Measure ℝ}
    (hfin : ∀ a b, -θ < a → b < θ → μ (Set.Icc a b) ≠ ⊤) {t : ℝ}
    (ht0 : 0 < t) (htθ : t < θ) :
    PlanarArcLength.ofMeasure hθ0 μ t =
      (1 / 2 : ℝ) * μ.real {0} + μ.real (Set.Ioo 0 t) + (1 / 2 : ℝ) * μ.real {t} := by
  rw [ofMeasure_apply_eq_rawOfMeasure hθ0 hfin]
  simp [rawOfMeasure, (by linarith : -θ < t), htθ, ht0]

theorem PlanarArcLength.ofMeasure_apply_of_neg {θ : ℝ} (hθ0 : 0 < θ) {μ : Measure ℝ}
    (hfin : ∀ a b, -θ < a → b < θ → μ (Set.Icc a b) ≠ ⊤) {t : ℝ}
    (htθ : -θ < t) (ht0 : t < 0) :
    PlanarArcLength.ofMeasure hθ0 μ t =
      -((1 / 2 : ℝ) * μ.real {t} + μ.real (Set.Ioo t 0) + (1 / 2 : ℝ) * μ.real {0}) := by
  rw [ofMeasure_apply_eq_rawOfMeasure hθ0 hfin]
  simp [rawOfMeasure, htθ, (by linarith : t < θ), not_lt.mpr ht0.le, ht0]

/-- Reconstructing `f : PlanarArcLength θ` from `f.measure` recovers `f` (`0 < θ`). -/
@[simp] theorem PlanarArcLength.ofMeasure_measure {θ : ℝ} (hθ0 : 0 < θ)
    (f : PlanarArcLength θ) : PlanarArcLength.ofMeasure hθ0 f.measure = f := by
  have hfin : ∀ a b, -θ < a → b < θ → f.measure (Set.Icc a b) ≠ ⊤ :=
    fun _ _ ha hb ↦ f.measure_Icc_ne_top ha hb
  have h0 : (0 : ℝ) ∈ Set.Ioo (-θ) θ := ⟨neg_lt_zero.mpr hθ0, hθ0⟩
  have hmid0 : sInf (f '' Set.Ioo 0 θ) + sSup (f '' Set.Ioo (-θ) 0) = 0 := by
    have := f.midpoint_reg h0; rw [f.map_zero] at this; linarith
  have hpt {s : ℝ} (hs : s ∈ Set.Ioo (-θ) θ) :
      f.measure.real {s} = sInf (f '' Set.Ioo s θ) - sSup (f '' Set.Ioo (-θ) s) := by
    have hle : sSup (f '' Set.Ioo (-θ) s) ≤ sInf (f '' Set.Ioo s θ) :=
      (csSup_le ((Set.nonempty_Ioo.mpr hs.1).image f) fun _ ⟨_, hu, h⟩ ↦
        h ▸ f.monotoneOn ⟨hu.1, hu.2.trans hs.2⟩ hs hu.2.le).trans
        (le_csInf ((Set.nonempty_Ioo.mpr hs.2).image f) fun _ ⟨_, hv, h⟩ ↦
          h ▸ f.monotoneOn hs ⟨hs.1.trans hv.1, hv.2⟩ hv.1.le)
    simp [Measure.real, f.measure_singleton hs, ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
  refine ext_on_Ioo fun t ht ↦ ?_
  rcases lt_trichotomy 0 t with ht_pos | rfl | ht_neg
  · rw [ofMeasure_apply_of_pos hθ0 hfin ht_pos ht.2, hpt h0, hpt ht]
    have h0t : sInf (f '' Set.Ioo 0 θ) ≤ sSup (f '' Set.Ioo (-θ) t) :=
      (csInf_le (bddBelow_Ioo_right f.monotoneOn h0) ⟨t / 2, ⟨by linarith, by linarith [ht.2]⟩,
        rfl⟩).trans (le_csSup (bddAbove_Ioo_left f.monotoneOn ht)
          ⟨t / 2, ⟨by linarith [ht.1], by linarith⟩, rfl⟩)
    simp only [Measure.real, f.measure_Ioo h0 ht, ENNReal.toReal_ofReal (sub_nonneg.mpr h0t)]
    linarith [f.midpoint_reg ht]
  · simp
  · rw [ofMeasure_apply_of_neg hθ0 hfin ht.1 ht_neg, hpt h0, hpt ht]
    have ht0 : sInf (f '' Set.Ioo t θ) ≤ sSup (f '' Set.Ioo (-θ) 0) :=
      (csInf_le (bddBelow_Ioo_right f.monotoneOn ht) ⟨t / 2, ⟨by linarith, by linarith [hθ0]⟩,
        rfl⟩).trans (le_csSup (bddAbove_Ioo_left f.monotoneOn h0)
          ⟨t / 2, ⟨by linarith [ht.1], by linarith⟩, rfl⟩)
    simp only [Measure.real, f.measure_Ioo ht h0, ENNReal.toReal_ofReal (sub_nonneg.mpr ht0)]
    linarith [f.midpoint_reg ht]

/-- Taking the Stieltjes measure of `PlanarArcLength.ofMeasure hθ0 μ` recovers `μ` whenever `μ`
vanishes outside `Set.Ioo (-θ) θ` and is finite on compact subintervals of `Set.Ioo (-θ) θ`. -/
theorem PlanarArcLength.measure_ofMeasure {θ : ℝ} (hθ0 : 0 < θ) {μ : Measure ℝ}
    (hsupp : μ (Set.Ioo (-θ) θ)ᶜ = 0)
    (hfin : ∀ a b, -θ < a → b < θ → μ (Set.Icc a b) ≠ ⊤) :
    (PlanarArcLength.ofMeasure hθ0 μ).measure = μ := by
  set f := PlanarArcLength.ofMeasure hθ0 μ
  have hf_eq : ∀ t, f t = rawOfMeasure θ μ t := ofMeasure_apply_eq_rawOfMeasure hθ0 hfin
  let ν : Measure (Set.Ioo (-θ) θ) := μ.comap Subtype.val
  have hν_apply (S : Set (Set.Ioo (-θ) θ)) : ν S = μ (Subtype.val '' S) :=
    (measurableEmbedding_coe_Ioo θ).comap_apply μ S
  have : IsLocallyFiniteMeasure ν := ⟨fun x ↦ by
    let a := (-θ + x) / 2; let b := ((x : ℝ) + θ) / 2
    have hax : a < x := by dsimp [a]; linarith [x.2.1]
    have hxb : (x : ℝ) < b := by dsimp [b]; linarith [x.2.2]
    refine ⟨Set.Icc ⟨a, ⟨by dsimp [a]; linarith [x.2.1], hax.trans x.2.2⟩⟩
        ⟨b, ⟨x.2.1.trans hxb, by dsimp [b]; linarith [x.2.2]⟩⟩,
      Icc_mem_nhds (Subtype.mk_lt_mk.mpr hax) (Subtype.mk_lt_mk.mpr hxb), ?_⟩
    rw [hν_apply]
    exact lt_of_le_of_lt (measure_mono fun _ ⟨_, hy, h⟩ ↦ h ▸ ⟨hy.1, hy.2⟩)
      (hfin a b (by dsimp [a]; linarith [x.2.1]) (by dsimp [b]; linarith [x.2.2])).lt_top⟩
  have hst_eq : (stieltjesIoo f).measure = ν := by
    refine Measure.ext_of_Icc _ _ fun x y hxy ↦ ?_
    have himg : Subtype.val '' Set.Icc x y = Set.Icc (x : ℝ) (y : ℝ) := by
      ext z; simp only [Set.mem_image, Set.mem_Icc, Subtype.exists]
      exact ⟨fun ⟨_, _, hw, hzw⟩ ↦ hzw ▸ hw, fun hz ↦
        ⟨z, ⟨lt_of_lt_of_le x.2.1 hz.1, lt_of_le_of_lt hz.2 y.2.2⟩, hz, rfl⟩⟩
    rw [StieltjesFunction.measure_Icc, leftLim_stieltjesIoo, hν_apply, himg]
    change ENNReal.ofReal (sInf (f '' Set.Ioo (y : ℝ) θ) - sSup (f '' Set.Ioo (-θ) (x : ℝ))) =
      μ (Set.Icc (x : ℝ) (y : ℝ))
    have hR : sInf (f '' Set.Ioo (y : ℝ) θ) =
        rawOfMeasure θ μ y + (1 / 2 : ℝ) * μ.real {(y : ℝ)} :=
      sInf_Ioo_eq_of_tendsto f.monotoneOn y.2
        (by simpa [funext hf_eq] using tendsto_rawOfMeasure_nhdsGT hθ0 hfin y.2)
    have hL : sSup (f '' Set.Ioo (-θ) (x : ℝ)) =
        rawOfMeasure θ μ x - (1 / 2 : ℝ) * μ.real {(x : ℝ)} :=
      sSup_Ioo_eq_of_tendsto f.monotoneOn x.2
        (by simpa [funext hf_eq] using tendsto_rawOfMeasure_nhdsLT hθ0 hfin x.2)
    rw [hR, hL]
    rcases eq_or_lt_of_le (Subtype.coe_le_coe.mpr hxy) with heq | hlt
    · simp only [heq, Set.Icc_self]
      rw [show rawOfMeasure θ μ y + (1 / 2 : ℝ) * μ.real {(y : ℝ)} -
          (rawOfMeasure θ μ y - (1 / 2 : ℝ) * μ.real {(y : ℝ)}) = μ.real {(y : ℝ)} by ring,
        Measure.real,
        ENNReal.ofReal_toReal (ne_top_of_le_ne_top (hfin y y y.2.1 y.2.2) (by simp))]
    · have hsub := rawOfMeasure_sub hθ0 hfin x.2 y.2 hlt
      have hd2 : Disjoint (Set.Ioo (x : ℝ) (y : ℝ) ∪ {(x : ℝ)}) {(y : ℝ)} :=
        Set.disjoint_singleton_right.mpr fun h ↦
          h.elim (fun h1 ↦ ne_of_gt h1.2 rfl) (fun h1 ↦ ne_of_lt hlt h1.symm)
      have hicc : μ.real (Set.Icc (x : ℝ) (y : ℝ)) =
          μ.real {(x : ℝ)} + μ.real (Set.Ioo (x : ℝ) (y : ℝ)) + μ.real {(y : ℝ)} := by
        rw [← Set.Ico_union_right hlt.le, ← Set.Ioo_union_left hlt,
          measureReal_union_le hd2 (measurableSet_singleton _) (hfin x y x.2.1 y.2.2)
            (fun z (hz : z ∈ Set.Ioo (x : ℝ) (y : ℝ) ∪ {(x : ℝ)}) ↦
              hz.elim (fun h1 ↦ ⟨h1.1.le, h1.2.le⟩)
                (fun h1 ↦ Set.mem_Icc.mpr ⟨h1 ▸ le_rfl, h1 ▸ hlt.le⟩))
            (Set.singleton_subset_iff.mpr ⟨hlt.le, le_rfl⟩),
          measureReal_union_le
            (Set.disjoint_singleton_right.mpr fun (h : (x : ℝ) ∈ Set.Ioo (x : ℝ) (y : ℝ)) ↦
              lt_irrefl _ h.1)
            (measurableSet_singleton _) (hfin x y x.2.1 y.2.2) Set.Ioo_subset_Icc_self
            (Set.singleton_subset_iff.mpr (Set.mem_Icc.mpr ⟨le_rfl, show (x : ℝ) ≤ y from hlt.le⟩))]
        ring
      rw [show rawOfMeasure θ μ y + (1 / 2 : ℝ) * μ.real {(y : ℝ)} -
          (rawOfMeasure θ μ x - (1 / 2 : ℝ) * μ.real {(x : ℝ)}) =
          μ.real (Set.Icc (x : ℝ) (y : ℝ)) by linarith,
        Measure.real, ENNReal.ofReal_toReal (hfin x y x.2.1 y.2.2)]
  ext S hS
  rw [measure_apply_eq_stieltjesIoo hθ0, hst_eq, hν_apply,
    Subtype.image_preimage_coe (Set.Ioo (-θ) θ) S, Set.inter_comm]
  conv_rhs => rw [← Set.inter_union_sdiff S (Set.Ioo (-θ) θ)]
  rw [measure_union (Disjoint.mono_left Set.inter_subset_right disjoint_sdiff_self_right)
    (hS.diff isOpen_Ioo.measurableSet),
    measure_mono_null (Set.sdiff_subset_compl S (Set.Ioo (-θ) θ)) hsupp, add_zero]

/-- Increment formula for `f : PlanarArcLength θ` on `-θ < t₁ < t₂ < θ`. -/
theorem PlanarArcLength.sub_eq_measureReal {θ : ℝ} (f : PlanarArcLength θ) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Ioo (-θ) θ) (ht₂ : t₂ ∈ Set.Ioo (-θ) θ) (hlt : t₁ < t₂) :
    f t₂ - f t₁ = (1 / 2 : ℝ) * f.measure.real {t₁} + f.measure.real (Set.Ioo t₁ t₂) +
      (1 / 2 : ℝ) * f.measure.real {t₂} := by
  have hθ0 : 0 < θ := by linarith [ht₁.1, ht₁.2]
  have hrf (s : ℝ) : f s = rawOfMeasure θ f.measure s := by
    conv_lhs => rw [← PlanarArcLength.ofMeasure_measure hθ0 f]
    exact ofMeasure_apply_eq_rawOfMeasure hθ0 (fun _ _ ha hb ↦ f.measure_Icc_ne_top ha hb) s
  rw [hrf t₁, hrf t₂]
  exact rawOfMeasure_sub hθ0 (fun _ _ ha hb ↦ f.measure_Icc_ne_top ha hb) ht₁ ht₂ hlt

/-- Characterization of `Convex.Precedes` by measure dominance:
`Precedes f g ↔ f.measure ≤ g.measure`. -/
theorem precedes_iff_measure_le {θ : ℝ} (f g : PlanarArcLength θ) :
    Precedes f g ↔ f.measure ≤ g.measure := by
  refine ⟨fun hfg ↦ by
    rw [← PlanarArcLength.add_subOfPrecedes hfg, PlanarArcLength.measure_add]
    exact Measure.le_add_right le_rfl, fun hle t₁ ht₁ t₂ ht₂ ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact le_rfl
  · have hθ0 : 0 < θ := by linarith [ht₁.1, ht₁.2]
    have hrf (k : PlanarArcLength θ) (s : ℝ) : k s = rawOfMeasure θ k.measure s := by
      conv_lhs => rw [← PlanarArcLength.ofMeasure_measure hθ0 k]
      exact ofMeasure_apply_eq_rawOfMeasure hθ0 (fun _ _ ha hb ↦ k.measure_Icc_ne_top ha hb) s
    have hsub_f := rawOfMeasure_sub hθ0 (fun _ _ ha hb ↦ f.measure_Icc_ne_top ha hb) ht₁ ht₂ hlt
    have hsub_g := rawOfMeasure_sub hθ0 (fun _ _ ha hb ↦ g.measure_Icc_ne_top ha hb) ht₁ ht₂ hlt
    have hfin_g := g.measure_Icc_ne_top ht₁.1 ht₂.2
    have hm1 := ENNReal.toReal_mono (ne_top_of_le_ne_top hfin_g
      (measure_mono (Set.singleton_subset_iff.mpr ⟨le_rfl, hlt.le⟩))) (hle {t₁})
    have hm2 := ENNReal.toReal_mono (ne_top_of_le_ne_top hfin_g
      (measure_mono Set.Ioo_subset_Icc_self)) (hle (Set.Ioo t₁ t₂))
    have hm3 := ENNReal.toReal_mono (ne_top_of_le_ne_top hfin_g
      (measure_mono (Set.singleton_subset_iff.mpr ⟨hlt.le, le_rfl⟩))) (hle {t₂})
    dsimp only; dsimp only [Measure.real] at hsub_f hsub_g
    rw [hrf f t₁, hrf f t₂, hrf g t₁, hrf g t₂]; linarith

theorem precedes_refl {θ : ℝ} (f : PlanarArcLength θ) : Precedes f f :=
  (precedes_iff_measure_le f f).mpr le_rfl

theorem precedes_trans {θ : ℝ} {f g h : PlanarArcLength θ}
    (hfg : Precedes f g) (hgh : Precedes g h) : Precedes f h :=
  (precedes_iff_measure_le f h).mpr
    (((precedes_iff_measure_le f g).mp hfg).trans ((precedes_iff_measure_le g h).mp hgh))

theorem precedes_antisymm {θ : ℝ} {f g : PlanarArcLength θ}
    (hfg : Precedes f g) (hgf : Precedes g f) : f = g := by
  by_cases hθ0 : 0 < θ
  · have hmeq : f.measure = g.measure :=
      le_antisymm ((precedes_iff_measure_le f g).mp hfg) ((precedes_iff_measure_le g f).mp hgf)
    rw [← PlanarArcLength.ofMeasure_measure hθ0 f, ← PlanarArcLength.ofMeasure_measure hθ0 g,
      hmeq]
  · exact PlanarArcLength.ext_on_Ioo fun _ ht ↦ (by exfalso; linarith [ht.1, ht.2])

/-- Measure-lattice infimum of two planar arc-length functions (`0 < θ`). -/
noncomputable def arcLengthInf {θ : ℝ} (hθ0 : 0 < θ) (f g : PlanarArcLength θ) :
    PlanarArcLength θ :=
  PlanarArcLength.ofMeasure hθ0 (f.measure ⊓ g.measure)

/-- Definitional unfolding of `Convex.arcLengthInf`. -/
theorem arcLengthInf_def {θ : ℝ} (hθ0 : 0 < θ) (f g : PlanarArcLength θ) :
    arcLengthInf hθ0 f g = PlanarArcLength.ofMeasure hθ0 (f.measure ⊓ g.measure) := by rfl

@[simp] theorem measure_arcLengthInf {θ : ℝ} (hθ0 : 0 < θ) (f g : PlanarArcLength θ) :
    (arcLengthInf hθ0 f g).measure = f.measure ⊓ g.measure :=
  PlanarArcLength.measure_ofMeasure hθ0
    (le_antisymm ((inf_le_left (a := f.measure) (b := g.measure) _).trans f.measure_compl_Ioo.le)
      bot_le)
    (fun _ _ ha hb ↦ ne_top_of_le_ne_top (f.measure_Icc_ne_top ha hb)
      (inf_le_left (a := f.measure) (b := g.measure) _))

theorem arcLengthInf_le_left {θ : ℝ} (hθ0 : 0 < θ) (f g : PlanarArcLength θ) :
    Precedes (arcLengthInf hθ0 f g) f := by
  rw [precedes_iff_measure_le, measure_arcLengthInf]; exact inf_le_left

theorem arcLengthInf_le_right {θ : ℝ} (hθ0 : 0 < θ) (f g : PlanarArcLength θ) :
    Precedes (arcLengthInf hθ0 f g) g := by
  rw [precedes_iff_measure_le, measure_arcLengthInf]; exact inf_le_right

theorem le_arcLengthInf {θ : ℝ} (hθ0 : 0 < θ) {k f g : PlanarArcLength θ}
    (hkf : Precedes k f) (hkg : Precedes k g) : Precedes k (arcLengthInf hθ0 f g) := by
  rw [precedes_iff_measure_le, measure_arcLengthInf]
  exact le_inf ((precedes_iff_measure_le k f).mp hkf) ((precedes_iff_measure_le k g).mp hkg)

theorem add_arcLengthInf {θ : ℝ} (hθ0 : 0 < θ) (h f g : PlanarArcLength θ) :
    h + arcLengthInf hθ0 f g = arcLengthInf hθ0 (h + f) (h + g) := by
  refine precedes_antisymm ?_ ?_ <;>
    rw [precedes_iff_measure_le, PlanarArcLength.measure_add, measure_arcLengthInf,
      measure_arcLengthInf, PlanarArcLength.measure_add, PlanarArcLength.measure_add,
      MeasureTheory.Measure.add_inf_add_left]

/-- Residual arc-length complement `f - arcLengthInf hθ0 f g` as an element of
`PlanarArcLength θ`. -/
noncomputable def subArcLengthInf {θ : ℝ} (hθ0 : 0 < θ) (f g : PlanarArcLength θ) :
    PlanarArcLength θ :=
  PlanarArcLength.subOfPrecedes (arcLengthInf_le_left hθ0 f g)

@[simp, grind =] theorem subArcLengthInf_apply {θ : ℝ} (hθ0 : 0 < θ)
    (f g : PlanarArcLength θ) (t : ℝ) :
    subArcLengthInf hθ0 f g t = f t - arcLengthInf hθ0 f g t := by rfl

@[simp] theorem subArcLengthInf_add_arcLengthInf {θ : ℝ} (hθ0 : 0 < θ)
    (f g : PlanarArcLength θ) :
    subArcLengthInf hθ0 f g + arcLengthInf hθ0 f g = f := by
  rw [add_comm]; exact PlanarArcLength.add_subOfPrecedes (arcLengthInf_le_left hθ0 f g)

theorem zero_precedes_subArcLengthInf {θ : ℝ} (hθ0 : 0 < θ) (f g : PlanarArcLength θ) :
    Precedes 0 (subArcLengthInf hθ0 f g) := by
  rw [precedes_iff_measure_le, PlanarArcLength.measure_zero]; exact bot_le

end MeasureLattice

end Convex
