module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Order.AtTopBotIxx

/-!
# Metric Enlargements, Inner Shrinkages, and Sets Bounded Away

This module develops the metric and measure-theoretic API for closed metric enlargements
(`Metric.cthickening r E`), dual inner shrinkages
`Metric.innerShrinkage r E := (Metric.cthickening r Eᶜ)ᶜ`, and uniform positive separation
between sets (`Metric.IsBoundedAway A B`), together with measure continuity along `r ↓ 0`,
null-frontier radii, and interval/half-line witnesses on `ℝ`. It re-exports
`TauCeti.mem_cthickening_iff_infDist_le` (while `Metric.mem_cthickening_iff_infDist_le` is
provided by `PaperLib.Geometry.MetricMagnitude.HeineBorel`).

## Main declarations

- `cthickening` bridges: `Metric.cthickening_univ`, `Metric.cthickening_subset_of_nonpos`,
  `Metric.cthickening_eq_preimage_infDist`, `Metric.mem_cthickening_iff_forall_lt`.
- Inner shrinkages: `Metric.innerShrinkage`, `Metric.innerShrinkage_def`,
  `Metric.mem_innerShrinkage_iff`, `Metric.compl_innerShrinkage`, `Metric.isOpen_innerShrinkage`,
  `Metric.innerShrinkage_subset`, `Metric.innerShrinkage_subset_interior`,
  `Metric.innerShrinkage_anti`, `Metric.innerShrinkage_subset_of_subset`,
  `Metric.innerShrinkage_of_nonpos`, `Metric.innerShrinkage_zero`, `Metric.innerShrinkage_univ`,
  `Metric.innerShrinkage_empty`, `Metric.innerShrinkage_inter`,
  `Metric.iUnion_innerShrinkage_eq_interior`, `Metric.mem_innerShrinkage_iff_lt_infDist`,
  `Metric.mem_innerShrinkage_iff_exists_closedBall_subset`,
  `Metric.mem_innerShrinkage_iff_exists_ball_subset`,
  `Metric.ball_subset_innerShrinkage_of_ball_subset`, `Metric.thickening_innerShrinkage_subset`,
  `Metric.thickening_innerShrinkage_subset_innerShrinkage`,
  `Metric.cthickening_innerShrinkage_subset`.
- Bounded away: `Metric.IsBoundedAway`, `Metric.isBoundedAway_def`, `Metric.IsBoundedAway.symm`,
  `Metric.isBoundedAway_symm`, `Metric.isBoundedAway_empty_left`,
  `Metric.isBoundedAway_empty_right`, `Metric.IsBoundedAway.disjoint`, `Metric.IsBoundedAway.mono`,
  `Metric.isBoundedAway_iff_disjoint_cthickening`, `Metric.isBoundedAway_iff_disjoint_thickening`,
  `Metric.isBoundedAway_iff_subset_innerShrinkage`, `Metric.isBoundedAway_iff_pos_iInf`,
  `Metric.isBoundedAway_iff_disjoint_cthickening_both`, `Metric.isBoundedAway_closure_left`,
  `Metric.isBoundedAway_closure_right`, `Metric.isBoundedAway_closure_iff`,
  `Metric.isBoundedAway_union_left`, `Metric.isBoundedAway_union_right`,
  `Metric.IsCompact.isBoundedAway_of_isClosed_disjoint`,
  `Metric.isBoundedAway_of_subset_compl_cthickening`.
- Measure continuity & null frontiers: `Metric.tendsto_measure_cthickening_closure`,
  `Metric.tendsto_measure_innerShrinkage_interior`, `Metric.exists_null_frontier_cthickening`,
  `Metric.countable_frontier_cthickening_measure_pos_nnreal`,
  `Metric.countable_frontier_cthickening_measure_pos`,
  `Metric.exists_null_frontier_cthickening_pos`.
- Real witnesses: `Metric.innerShrinkage_Icc_real`, `Metric.cthickening_Icc_real`,
  `Metric.isBoundedAway_Iic_Ici_real_iff`, `Metric.isBoundedAway_Iic_Ici_real`,
  `Metric.not_isBoundedAway_Iio_Ioi_real`,
  `Metric.not_countable_frontier_cthickening_measure_pos_dirac`.
-/

noncomputable section

public section

namespace Metric

open Set Filter Topology MeasureTheory ENNReal
open scoped Topology ENNReal NNReal

/-! ### Bridging `Metric.cthickening` and `Metric.infDist` -/

section CthickeningBridges

/-- The closed `r`-thickening of `univ` is `univ`. -/
theorem cthickening_univ {X : Type*} [PseudoEMetricSpace X] (r : ℝ) :
    cthickening r (univ : Set X) = univ :=
  eq_univ_of_univ_subset (self_subset_cthickening _)

/-- Any nonpositive-radius closed thickening of `E` is contained in `cthickening r₂ E`. -/
theorem cthickening_subset_of_nonpos {X : Type*} [PseudoEMetricSpace X]
    {r₁ : ℝ} (hr₁ : r₁ ≤ 0) (r₂ : ℝ) (E : Set X) : cthickening r₁ E ⊆ cthickening r₂ E := by
  rw [cthickening_of_nonpos hr₁]; exact closure_subset_cthickening r₂ E

/-- For `r ≥ 0` and nonempty `E`, `cthickening r E = (fun x ↦ infDist x E) ⁻¹' Iic r`. -/
theorem cthickening_eq_preimage_infDist {X : Type*} [PseudoMetricSpace X]
    {r : ℝ} {E : Set X} (hE : E.Nonempty) (hr : 0 ≤ r) :
    cthickening r E = (fun x ↦ infDist x E) ⁻¹' Iic r := by
  ext x; exact TauCeti.mem_cthickening_iff_infDist_le hE hr

/-- For `r ≥ 0`, `x ∈ cthickening r E` iff `∀ ε > 0, ∃ y ∈ E, dist x y < r + ε`. -/
theorem mem_cthickening_iff_forall_lt {X : Type*} [PseudoMetricSpace X]
    {x : X} {r : ℝ} {E : Set X} (hr : 0 ≤ r) :
    x ∈ cthickening r E ↔ ∀ ε : ℝ, 0 < ε → ∃ y ∈ E, dist x y < r + ε := by
  constructor
  · intro hx ε hε
    exact mem_thickening_iff.mp (cthickening_subset_thickening'
      (add_pos_of_nonneg_of_pos hr hε) (lt_add_of_pos_right r hε) E hx)
  · intro h; obtain ⟨y, hy, -⟩ := h 1 zero_lt_one
    rw [TauCeti.mem_cthickening_iff_infDist_le ⟨y, hy⟩ hr]
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨z, hz, hxz⟩ := h ε hε; exact (infDist_le_dist_of_mem hz).trans_lt hxz

end CthickeningBridges

/-! ### Inner Shrinkages -/

section InnerShrinkage

section PseudoEMetric
variable {X : Type*} [PseudoEMetricSpace X]

/-- Closed-enlargement dual inner `r`-shrinkage `innerShrinkage r E := (cthickening r Eᶜ)ᶜ`. -/
def innerShrinkage (r : ℝ) (E : Set X) : Set X := (cthickening r Eᶜ)ᶜ

/-- Definitional unfolding of `Metric.innerShrinkage`. -/
theorem innerShrinkage_def (r : ℝ) (E : Set X) :
    innerShrinkage r E = (cthickening r Eᶜ)ᶜ := by rfl

/-- Membership characterization of `Metric.innerShrinkage` via `Metric.infEDist`. -/
@[simp]
theorem mem_innerShrinkage_iff {x : X} {r : ℝ} {E : Set X} :
    x ∈ innerShrinkage r E ↔ ENNReal.ofReal r < infEDist x Eᶜ := by
  simp [innerShrinkage_def, mem_cthickening_iff]

/-- Complement of `innerShrinkage r E` is `cthickening r Eᶜ`. -/
theorem compl_innerShrinkage (r : ℝ) (E : Set X) :
    (innerShrinkage r E)ᶜ = cthickening r Eᶜ := by rw [innerShrinkage_def, compl_compl]

/-- The inner `r`-shrinkage of any set is open. -/
theorem isOpen_innerShrinkage (r : ℝ) (E : Set X) : IsOpen (innerShrinkage r E) := by
  rw [innerShrinkage_def]; exact isClosed_cthickening.isOpen_compl

/-- The inner `r`-shrinkage of `E` is contained in `E`. -/
theorem innerShrinkage_subset (r : ℝ) (E : Set X) : innerShrinkage r E ⊆ E := by
  intro x hx; by_contra hxE; exact hx (self_subset_cthickening Eᶜ hxE)

/-- The inner `r`-shrinkage of `E` is contained in `interior E`. -/
theorem innerShrinkage_subset_interior (r : ℝ) (E : Set X) : innerShrinkage r E ⊆ interior E :=
  interior_maximal (innerShrinkage_subset r E) (isOpen_innerShrinkage r E)

/-- The inner `r`-shrinkage is antitone in the radius `r`. -/
@[gcongr]
theorem innerShrinkage_anti {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) (E : Set X) :
    innerShrinkage r₂ E ⊆ innerShrinkage r₁ E := by
  rw [innerShrinkage_def, innerShrinkage_def]; exact compl_subset_compl.mpr (cthickening_mono h Eᶜ)

/-- The inner `r`-shrinkage is monotone in the set `E`. -/
@[gcongr]
theorem innerShrinkage_subset_of_subset (r : ℝ) {E₁ E₂ : Set X} (h : E₁ ⊆ E₂) :
    innerShrinkage r E₁ ⊆ innerShrinkage r E₂ := by
  rw [innerShrinkage_def, innerShrinkage_def]
  exact compl_subset_compl.mpr (cthickening_subset_of_subset r (compl_subset_compl.mpr h))

/-- For `r ≤ 0`, `innerShrinkage r E = interior E`. -/
theorem innerShrinkage_of_nonpos {r : ℝ} (hr : r ≤ 0) (E : Set X) :
    innerShrinkage r E = interior E := by
  rw [innerShrinkage_def, cthickening_of_nonpos hr, closure_compl, compl_compl]

/-- At radius zero, `innerShrinkage 0 E = interior E`. -/
@[simp]
theorem innerShrinkage_zero (E : Set X) : innerShrinkage 0 E = interior E :=
  innerShrinkage_of_nonpos le_rfl E

/-- The inner `r`-shrinkage of `univ` is `univ`. -/
@[simp]
theorem innerShrinkage_univ (r : ℝ) : innerShrinkage r (univ : Set X) = univ := by
  rw [innerShrinkage_def, compl_univ, cthickening_empty, compl_empty]

/-- The inner `r`-shrinkage of `∅` is `∅`. -/
@[simp]
theorem innerShrinkage_empty (r : ℝ) : innerShrinkage r (∅ : Set X) = ∅ := by
  rw [innerShrinkage_def, compl_empty, cthickening_univ, compl_univ]

/-- The inner `r`-shrinkage distributes over binary intersections. -/
theorem innerShrinkage_inter (r : ℝ) (E₁ E₂ : Set X) :
    innerShrinkage r (E₁ ∩ E₂) = innerShrinkage r E₁ ∩ innerShrinkage r E₂ := by
  rw [innerShrinkage_def, compl_inter, cthickening_union, compl_union]; rfl

/-- The union of `innerShrinkage δ E` over `δ > 0` equals `interior E`. -/
theorem iUnion_innerShrinkage_eq_interior (E : Set X) :
    (⋃ (δ : ℝ) (_ : 0 < δ), innerShrinkage δ E) = interior E := by
  refine Subset.antisymm (iUnion₂_subset fun δ _ ↦ innerShrinkage_subset_interior δ E) ?_
  intro x hx
  have hx_not_cl : x ∉ closure Eᶜ := by
    rwa [← mem_compl_iff, ← interior_eq_compl_closure_compl]
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := exists_real_pos_lt_infEDist_of_notMem_closure hx_not_cl
  exact mem_iUnion₂.mpr ⟨δ, hδ_pos, mem_innerShrinkage_iff.mpr hδ_lt⟩

/-- The open `r`-thickening of `innerShrinkage r E` is contained in `E`. -/
theorem thickening_innerShrinkage_subset (r : ℝ) (E : Set X) :
    thickening r (innerShrinkage r E) ⊆ E := by
  intro y hy; by_contra hyE
  obtain ⟨x, hx, hxy⟩ := (mem_thickening_iff_exists_edist_lt _ _).mp hy
  rw [edist_comm] at hxy
  exact ((mem_innerShrinkage_iff.mp hx).trans_le (infEDist_le_edist_of_mem hyE)).not_ge hxy.le

/-- For `0 ≤ r₁ ≤ r₂`, `thickening r₁ (innerShrinkage r₂ E) ⊆ innerShrinkage (r₂ - r₁) E`. -/
theorem thickening_innerShrinkage_subset_innerShrinkage {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂) (E : Set X) :
    thickening r₁ (innerShrinkage r₂ E) ⊆ innerShrinkage (r₂ - r₁) E := by
  intro y hy; obtain ⟨x, hx, hyx⟩ := (mem_thickening_iff_exists_edist_lt _ _).mp hy
  rw [mem_innerShrinkage_iff] at hx ⊢
  have hxy_fin : edist x y ≠ ⊤ := by rw [edist_comm]; exact hyx.ne_top
  have hsum : ENNReal.ofReal (r₂ - r₁) + edist x y < infEDist x Eᶜ := by
    refine (ENNReal.add_lt_add_left ENNReal.ofReal_ne_top (by rwa [edist_comm])).trans ?_
    rwa [← ENNReal.ofReal_add (sub_nonneg.mpr hle) hr₁, sub_add_cancel]
  have htri : ENNReal.ofReal (r₂ - r₁) + edist x y < infEDist y Eᶜ + edist x y :=
    (hsum.trans_le infEDist_le_edist_add_infEDist).trans_eq (add_comm _ _)
  exact (ENNReal.add_lt_add_iff_right hxy_fin).mp htri

/-- For `r₁ < r₂` with `0 < r₂`, `cthickening r₁ (innerShrinkage r₂ E) ⊆ E`. -/
theorem cthickening_innerShrinkage_subset {r₁ r₂ : ℝ} (hr₂ : 0 < r₂) (hlt : r₁ < r₂) (E : Set X) :
    cthickening r₁ (innerShrinkage r₂ E) ⊆ E :=
  (cthickening_subset_thickening' hr₂ hlt (innerShrinkage r₂ E)).trans
    (thickening_innerShrinkage_subset r₂ E)

end PseudoEMetric

section PseudoMetric
variable {X : Type*} [PseudoMetricSpace X]

/-- For `r ≥ 0` and `Eᶜ.Nonempty`, `x ∈ innerShrinkage r E ↔ r < infDist x Eᶜ`. -/
theorem mem_innerShrinkage_iff_lt_infDist {x : X} {r : ℝ} {E : Set X}
    (hEc : Eᶜ.Nonempty) (hr : 0 ≤ r) : x ∈ innerShrinkage r E ↔ r < infDist x Eᶜ := by
  rw [mem_innerShrinkage_iff, infDist,
    ENNReal.ofReal_lt_iff_lt_toReal (by simp [hr]) (infEDist_ne_top hEc)]

/-- For `r ≥ 0`, `x ∈ innerShrinkage r E` iff `∃ δ, r < δ ∧ closedBall x δ ⊆ E`. -/
theorem mem_innerShrinkage_iff_exists_closedBall_subset {x : X} {r : ℝ} {E : Set X} (hr : 0 ≤ r) :
    x ∈ innerShrinkage r E ↔ ∃ δ : ℝ, r < δ ∧ closedBall x δ ⊆ E := by
  constructor
  · intro hx
    rcases Eᶜ.eq_empty_or_nonempty with hEc | hEc
    · exact ⟨r + 1, lt_add_one r, (compl_empty_iff.mp hEc) ▸ subset_univ _⟩
    · rw [mem_innerShrinkage_iff_lt_infDist hEc hr] at hx
      obtain ⟨δ, hrδ, hδ_lt⟩ := exists_between hx
      exact ⟨δ, hrδ,
        (disjoint_closedBall_of_lt_infDist hδ_lt).subset_compl_right.trans_eq (compl_compl E)⟩
  · rintro ⟨δ, hrδ, hsub⟩; rw [mem_innerShrinkage_iff]
    refine (ENNReal.ofReal_lt_ofReal_iff (hr.trans_lt hrδ)).mpr hrδ |>.trans_le ?_
    refine le_infEDist.mpr fun y hy ↦ ?_
    have hnot : y ∉ closedBall x δ := fun hyb ↦ hy (hsub hyb)
    rw [mem_closedBall, not_le, dist_comm] at hnot
    rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hnot.le

/-- For `r ≥ 0`, `x ∈ innerShrinkage r E` iff `∃ δ, r < δ ∧ ball x δ ⊆ E`. -/
theorem mem_innerShrinkage_iff_exists_ball_subset {x : X} {r : ℝ} {E : Set X} (hr : 0 ≤ r) :
    x ∈ innerShrinkage r E ↔ ∃ δ : ℝ, r < δ ∧ ball x δ ⊆ E := by
  constructor
  · intro hx; obtain ⟨δ, hrδ, hsub⟩ := (mem_innerShrinkage_iff_exists_closedBall_subset hr).mp hx
    exact ⟨δ, hrδ, ball_subset_closedBall.trans hsub⟩
  · rintro ⟨δ, hrδ, hsub⟩; obtain ⟨δ', hrδ', hδ'δ⟩ := exists_between hrδ
    exact (mem_innerShrinkage_iff_exists_closedBall_subset hr).mpr
      ⟨δ', hrδ', (closedBall_subset_ball hδ'δ).trans hsub⟩

/-- If `ball x (r + ε) ⊆ E` with `0 ≤ r`, then `ball x ε ⊆ innerShrinkage r E`. -/
theorem ball_subset_innerShrinkage_of_ball_subset {x : X} {r ε : ℝ} {E : Set X}
    (hr : 0 ≤ r) (h : ball x (r + ε) ⊆ E) : ball x ε ⊆ innerShrinkage r E := by
  intro y hy; rw [mem_ball] at hy
  refine (mem_innerShrinkage_iff_exists_ball_subset hr).mpr
    ⟨r + (ε - dist y x), lt_add_of_pos_right r (sub_pos.mpr hy), fun z hz ↦ h ?_⟩
  rw [mem_ball] at hz ⊢; linarith [dist_triangle z y x]

end PseudoMetric

end InnerShrinkage

/-! ### Sets Bounded Away -/

section BoundedAway

section BoundedAwayPseudoEMetric
variable {X : Type*} [PseudoEMetricSpace X]

/-- Two subsets `A, B` of a pseudo-emetric space are *bounded away* if there exists `δ > 0`
such that `ENNReal.ofReal δ ≤ edist a b` for all `a ∈ A` and `b ∈ B`. -/
def IsBoundedAway (A B : Set X) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ A, ∀ b ∈ B, ENNReal.ofReal δ ≤ edist a b

/-- Definitional unfolding of `Metric.IsBoundedAway`. -/
theorem isBoundedAway_def (A B : Set X) :
    IsBoundedAway A B ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ A, ∀ b ∈ B, ENNReal.ofReal δ ≤ edist a b := by rfl

/-- Symmetry of `Metric.IsBoundedAway`. -/
theorem IsBoundedAway.symm {A B : Set X} (h : IsBoundedAway A B) : IsBoundedAway B A := by
  obtain ⟨δ, hδ, hab⟩ := h; exact ⟨δ, hδ, fun b hb a ha ↦ edist_comm a b ▸ hab a ha b hb⟩

/-- Symmetry equivalence for `Metric.IsBoundedAway`. -/
theorem isBoundedAway_symm {A B : Set X} : IsBoundedAway A B ↔ IsBoundedAway B A :=
  ⟨IsBoundedAway.symm, IsBoundedAway.symm⟩

/-- The empty set is bounded away from every set on the left. -/
@[simp]
theorem isBoundedAway_empty_left (B : Set X) : IsBoundedAway (∅ : Set X) B :=
  ⟨1, zero_lt_one, fun _ ha ↦ False.elim ha⟩

/-- The empty set is bounded away from every set on the right. -/
@[simp]
theorem isBoundedAway_empty_right (A : Set X) : IsBoundedAway A (∅ : Set X) :=
  ⟨1, zero_lt_one, fun _ _ _ hb ↦ False.elim hb⟩

/-- Sets bounded away from each other are disjoint. -/
theorem IsBoundedAway.disjoint {A B : Set X} (h : IsBoundedAway A B) : Disjoint A B := by
  obtain ⟨δ, hδ, hab⟩ := h; refine disjoint_left.mpr fun x hxA hxB ↦ ?_
  have hle := hab x hxA x hxB
  rw [edist_self, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle; exact hδ.not_ge hle

/-- Monotonicity of `Metric.IsBoundedAway` under subsets. -/
theorem IsBoundedAway.mono {A₁ A₂ B₁ B₂ : Set X}
    (h : IsBoundedAway A₂ B₂) (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) : IsBoundedAway A₁ B₁ := by
  obtain ⟨δ, hδ, hab⟩ := h; exact ⟨δ, hδ, fun a ha b hb ↦ hab a (hA ha) b (hB hb)⟩

/-- `A` and `B` are bounded away iff `∃ δ > 0, Disjoint (cthickening δ A) B`. -/
theorem isBoundedAway_iff_disjoint_cthickening {A B : Set X} :
    IsBoundedAway A B ↔ ∃ δ : ℝ, 0 < δ ∧ Disjoint (cthickening δ A) B := by
  constructor
  · rintro ⟨δ, hδ, hab⟩
    refine ⟨δ / 2, half_pos hδ, disjoint_left.mpr fun b hbA hbB ↦ ?_⟩
    have hlt : infEDist b A < ENNReal.ofReal δ := (mem_cthickening_iff.mp hbA).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr (half_lt_self hδ))
    obtain ⟨a, haA, hba⟩ := infEDist_lt_iff.mp hlt
    rw [edist_comm] at hba; exact hba.not_ge (hab a haA b hbB)
  · rintro ⟨δ, hδ, hdisj⟩; refine ⟨δ, hδ, fun a haA b hbB ↦ ?_⟩
    have hnot : b ∉ cthickening δ A := disjoint_right.mp hdisj hbB
    rw [mem_cthickening_iff, not_le] at hnot
    exact hnot.le.trans ((infEDist_le_edist_of_mem haA).trans_eq (edist_comm b a))

/-- `A` and `B` are bounded away iff `∃ δ > 0, Disjoint (thickening δ A) B`. -/
theorem isBoundedAway_iff_disjoint_thickening {A B : Set X} :
    IsBoundedAway A B ↔ ∃ δ : ℝ, 0 < δ ∧ Disjoint (thickening δ A) B := by
  constructor
  · rintro ⟨δ, hδ, hab⟩
    refine ⟨δ, hδ, disjoint_left.mpr fun b hbA hbB ↦ ?_⟩
    obtain ⟨a, haA, hba⟩ := (mem_thickening_iff_exists_edist_lt A b).mp hbA
    rw [edist_comm] at hba; exact hba.not_ge (hab a haA b hbB)
  · rintro ⟨δ, hδ, hdisj⟩; refine ⟨δ, hδ, fun a haA b hbB ↦ ?_⟩
    have hnot : b ∉ thickening δ A := disjoint_right.mp hdisj hbB
    rw [mem_thickening_iff_infEDist_lt, not_lt] at hnot
    exact hnot.trans ((infEDist_le_edist_of_mem haA).trans_eq (edist_comm b a))

/-- `A` and `B` are bounded away iff `∃ δ > 0, A ⊆ innerShrinkage δ Bᶜ`. -/
theorem isBoundedAway_iff_subset_innerShrinkage {A B : Set X} :
    IsBoundedAway A B ↔ ∃ δ : ℝ, 0 < δ ∧ A ⊆ innerShrinkage δ Bᶜ := by
  rw [isBoundedAway_symm, isBoundedAway_iff_disjoint_cthickening]
  refine exists_congr fun δ ↦ and_congr_right fun _ ↦ ?_
  rw [innerShrinkage_def, compl_compl, subset_compl_iff_disjoint_right, disjoint_comm]

/-- `A` and `B` are bounded away iff `∃ δ > 0, Disjoint (cthickening δ A) (cthickening δ B)`. -/
theorem isBoundedAway_iff_disjoint_cthickening_both {A B : Set X} :
    IsBoundedAway A B ↔ ∃ δ : ℝ, 0 < δ ∧ Disjoint (cthickening δ A) (cthickening δ B) := by
  constructor
  · rintro ⟨δ, hδ, hab⟩
    refine ⟨δ / 3, by positivity, disjoint_left.mpr fun x hxA hxB ↦ ?_⟩
    have hhalf : 0 < δ / 2 := half_pos hδ; have h32 : δ / 3 < δ / 2 := by linarith
    obtain ⟨a, haA, hxa⟩ :=
      (mem_thickening_iff_exists_edist_lt A x).mp (cthickening_subset_thickening' hhalf h32 A hxA)
    obtain ⟨b, hbB, hxb⟩ :=
      (mem_thickening_iff_exists_edist_lt B x).mp (cthickening_subset_thickening' hhalf h32 B hxB)
    have htri : edist a b < ENNReal.ofReal δ :=
      (edist_triangle a x b).trans_lt <| (edist_comm a x ▸ ENNReal.add_lt_add hxa hxb).trans_eq <|
        by rw [← ENNReal.ofReal_add hhalf.le hhalf.le, add_halves]
    exact htri.not_ge (hab a haA b hbB)
  · rintro ⟨δ, hδ, hdisj⟩
    exact isBoundedAway_iff_disjoint_cthickening.mpr
      ⟨δ, hδ, hdisj.mono_right (self_subset_cthickening B)⟩

/-- Replacing `A` by `closure A` preserves `IsBoundedAway A B`. -/
theorem isBoundedAway_closure_left {A B : Set X} :
    IsBoundedAway (closure A) B ↔ IsBoundedAway A B := by
  simp_rw [isBoundedAway_iff_disjoint_cthickening, cthickening_closure]

/-- Replacing `B` by `closure B` preserves `IsBoundedAway A B`. -/
theorem isBoundedAway_closure_right {A B : Set X} :
    IsBoundedAway A (closure B) ↔ IsBoundedAway A B := by
  rw [isBoundedAway_symm, isBoundedAway_closure_left, isBoundedAway_symm]

/-- Replacing `A` and `B` by their closures preserves `IsBoundedAway A B`. -/
theorem isBoundedAway_closure_iff {A B : Set X} :
    IsBoundedAway (closure A) (closure B) ↔ IsBoundedAway A B := by
  rw [isBoundedAway_closure_left, isBoundedAway_closure_right]

/-- `IsBoundedAway (A₁ ∪ A₂) B ↔ IsBoundedAway A₁ B ∧ IsBoundedAway A₂ B`. -/
theorem isBoundedAway_union_left {A₁ A₂ B : Set X} :
    IsBoundedAway (A₁ ∪ A₂) B ↔ IsBoundedAway A₁ B ∧ IsBoundedAway A₂ B := by
  constructor
  · exact fun h ↦ ⟨h.mono subset_union_left Subset.rfl, h.mono subset_union_right Subset.rfl⟩
  · rintro ⟨⟨δ₁, hδ₁, h₁⟩, ⟨δ₂, hδ₂, h₂⟩⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun a ha b hb ↦ ?_⟩
    rcases ha with ha₁ | ha₂
    · exact (ENNReal.ofReal_le_ofReal (min_le_left δ₁ δ₂)).trans (h₁ a ha₁ b hb)
    · exact (ENNReal.ofReal_le_ofReal (min_le_right δ₁ δ₂)).trans (h₂ a ha₂ b hb)

/-- `IsBoundedAway A (B₁ ∪ B₂) ↔ IsBoundedAway A B₁ ∧ IsBoundedAway A B₂`. -/
theorem isBoundedAway_union_right {A B₁ B₂ : Set X} :
    IsBoundedAway A (B₁ ∪ B₂) ↔ IsBoundedAway A B₁ ∧ IsBoundedAway A B₂ := by
  rw [isBoundedAway_symm, isBoundedAway_union_left, isBoundedAway_symm,
    isBoundedAway_symm (A := B₂)]

/-- A compact set and a disjoint closed set are bounded away from each other. -/
theorem IsCompact.isBoundedAway_of_isClosed_disjoint {K F : Set X}
    (hK : IsCompact K) (hF : IsClosed F) (hKF : Disjoint K F) : IsBoundedAway K F :=
  isBoundedAway_iff_disjoint_cthickening_both.mpr (hKF.exists_cthickenings hK hF)

/-- If `0 < δ` and `A ⊆ (cthickening δ B)ᶜ`, then `IsBoundedAway A B`. -/
theorem isBoundedAway_of_subset_compl_cthickening {A B : Set X} {δ : ℝ}
    (hδ : 0 < δ) (hA : A ⊆ (cthickening δ B)ᶜ) : IsBoundedAway A B :=
  isBoundedAway_symm.mpr <| isBoundedAway_iff_disjoint_cthickening.mpr
    ⟨δ, hδ, (subset_compl_iff_disjoint_right.mp hA).symm⟩

end BoundedAwayPseudoEMetric

/-- For nonempty `A, B` in a pseudometric space,
`IsBoundedAway A B ↔ 0 < ⨅ p : A × B, dist p.1.1 p.2.1`. -/
theorem isBoundedAway_iff_pos_iInf {X : Type*} [PseudoMetricSpace X]
    {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) :
    IsBoundedAway A B ↔ 0 < ⨅ p : A × B, dist p.1.1 p.2.1 := by
  obtain ⟨a₀, ha₀⟩ := hA; obtain ⟨b₀, hb₀⟩ := hB
  have hne : Nonempty (A × B) := ⟨⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩⟩
  have hbdd : BddBelow (range fun p : A × B ↦ dist p.1.1 p.2.1) :=
    ⟨0, forall_mem_range.mpr fun _ ↦ dist_nonneg⟩
  constructor
  · rintro ⟨δ, hδ, hab⟩; refine hδ.trans_le (le_ciInf fun p ↦ ?_)
    have h := hab p.1.1 p.1.2 p.2.1 p.2.2
    rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h
  · intro hpos; refine ⟨⨅ p : A × B, dist p.1.1 p.2.1, hpos, fun a ha b hb ↦ ?_⟩
    rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (ciInf_le hbdd ⟨⟨a, ha⟩, ⟨b, hb⟩⟩)

end BoundedAway

/-! ### Measure Continuity of Enlargements and Null Frontiers -/

section MeasureContinuity

/-- For a finite Borel measure `μ`, `μ (cthickening δ F) → μ (closure F)` as `δ → 0⁺`. -/
theorem tendsto_measure_cthickening_closure {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (F : Set X) :
    Tendsto (fun δ : ℝ ↦ μ (cthickening δ F)) (𝓝[>] 0) (𝓝 (μ (closure F))) := by
  have ht := tendsto_measure_biInter_gt (μ := μ) (s := fun r : ℝ ↦ cthickening r F) (a := 0)
    (fun r _ ↦ isClosed_cthickening.measurableSet.nullMeasurableSet)
    (fun _ _ _ hij ↦ cthickening_mono hij F) ⟨1, zero_lt_one, measure_ne_top μ _⟩
  rwa [← closure_eq_iInter_cthickening F] at ht

/-- For any measure `μ`, `μ (innerShrinkage δ E) → μ (interior E)` as `δ → 0⁺`. -/
theorem tendsto_measure_innerShrinkage_interior {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) (E : Set X) :
    Tendsto (fun δ : ℝ ↦ μ (innerShrinkage δ E)) (𝓝[>] 0) (𝓝 (μ (interior E))) := by
  have hanti : Antitone fun δ : Ioi (0 : ℝ) ↦ innerShrinkage δ.1 E :=
    fun _ _ h ↦ innerShrinkage_anti h E
  have hunion : (⋃ δ : Ioi (0 : ℝ), innerShrinkage δ.1 E) = interior E := by
    rw [← iUnion_innerShrinkage_eq_interior E]; ext x; simp
  have ht := tendsto_measure_iUnion_atBot (μ := μ) hanti
  rw [hunion] at ht; exact (tendsto_comp_coe_Ioi_atBot (a := (0 : ℝ))).mp ht

/-- For an `SFinite` Borel measure `μ`, `{r : ℝ≥0 | 0 < μ (frontier (cthickening r E))}` is
countable. -/
theorem countable_frontier_cthickening_measure_pos_nnreal {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [SFinite μ] (E : Set X) :
    ({r : ℝ≥0 | 0 < μ (frontier (cthickening r E))}).Countable :=
  Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ)
    (fun _ ↦ isClosed_frontier.measurableSet) (frontier_cthickening_disjoint E)

/-- For an `SFinite` Borel measure `μ`, `{r : ℝ | 0 ≤ r ∧ 0 < μ (frontier (cthickening r E))}`
is countable. (Nonnegativity is sharp because all `r ≤ 0` share `closure E`.) -/
theorem countable_frontier_cthickening_measure_pos {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [SFinite μ] (E : Set X) :
    ({r : ℝ | 0 ≤ r ∧ 0 < μ (frontier (cthickening r E))}).Countable := by
  have hsub : {r : ℝ | 0 ≤ r ∧ 0 < μ (frontier (cthickening r E))} ⊆
      ((↑) : ℝ≥0 → ℝ) '' {r : ℝ≥0 | 0 < μ (frontier (cthickening r E))} := by
    rintro r ⟨hr, hpos⟩; exact ⟨⟨r, hr⟩, hpos, rfl⟩
  exact ((countable_frontier_cthickening_measure_pos_nnreal μ E).image _).mono hsub

/-- For an `SFinite` Borel measure `μ` and `a < b` with `0 < b`, there exists `δ ∈ Ioo a b` with
`μ (frontier (cthickening δ E)) = 0`. -/
theorem exists_null_frontier_cthickening {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [SFinite μ] (E : Set X)
    {a b : ℝ} (hab : a < b) (hb : 0 < b) : ∃ δ ∈ Ioo a b, μ (frontier (cthickening δ E)) = 0 := by
  let a' : ℝ := max a 0
  have ha'b : a' < b := max_lt hab hb
  by_contra hnone; push Not at hnone
  have hsub : Ioo a' b ⊆ {r : ℝ | 0 ≤ r ∧ 0 < μ (frontier (cthickening r E))} := fun δ hδ ↦
    ⟨(le_max_right a 0).trans hδ.1.le,
      pos_iff_ne_zero.mpr (hnone δ ⟨(le_max_left a 0).trans_lt hδ.1, hδ.2⟩)⟩
  have hcnt : (Ioo a' b).Countable := (countable_frontier_cthickening_measure_pos μ E).mono hsub
  rw [Cardinal.Real.Ioo_countable_iff] at hcnt; exact ha'b.not_ge hcnt

/-- For an `SFinite` Borel measure `μ` and `ε > 0`,
`∃ δ ∈ Ioo 0 ε, μ (frontier (cthickening δ E)) = 0`. -/
theorem exists_null_frontier_cthickening_pos {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [SFinite μ] (E : Set X)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ ∈ Ioo 0 ε, μ (frontier (cthickening δ E)) = 0 :=
  exists_null_frontier_cthickening μ E hε hε

end MeasureContinuity

/-! ### Concrete Witnesses on `ℝ` -/

section RealWitnesses

/-- For `0 ≤ r` and `a b : ℝ`, `innerShrinkage r (Icc a b) = Ioo (a + r) (b - r)`. -/
theorem innerShrinkage_Icc_real {a b r : ℝ} (hr : 0 ≤ r) :
    innerShrinkage r (Icc a b) = Ioo (a + r) (b - r) := by
  ext x; constructor
  · intro hx
    have hx_mem : x ∈ Icc a b := innerShrinkage_subset r (Icc a b) hx
    obtain ⟨δ, hrδ, hball⟩ := (mem_innerShrinkage_iff_exists_ball_subset hr).mp hx
    have hleft : a + r < x := by
      by_contra hle; rw [not_lt] at hle
      have hdist : dist (a - (δ - r) / 2) x < δ := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [hx_mem.1])]; linarith
      linarith [(hball (mem_ball.mpr hdist)).1]
    have hright : x < b - r := by
      by_contra hle; rw [not_lt] at hle
      have hdist : dist (b + (δ - r) / 2) x < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hx_mem.2])]; linarith
      linarith [(hball (mem_ball.mpr hdist)).2]
    exact ⟨hleft, hright⟩
  · rintro ⟨hx1, hx2⟩
    refine (mem_innerShrinkage_iff_exists_ball_subset hr).mpr
      ⟨min (x - a) (b - x), lt_min (by linarith) (by linarith), fun y hy ↦ ?_⟩
    rw [mem_ball, Real.dist_eq, abs_sub_lt_iff] at hy
    exact ⟨by linarith [min_le_left (x - a) (b - x), hy.2],
      by linarith [min_le_right (x - a) (b - x), hy.1]⟩

/-- For `a ≤ b` and `0 ≤ r`, `cthickening r (Icc a b) = Icc (a - r) (b + r)`. -/
theorem cthickening_Icc_real {a b r : ℝ} (hab : a ≤ b) (hr : 0 ≤ r) :
    cthickening r (Icc a b) = Icc (a - r) (b + r) := by
  have hne : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab⟩
  ext x; rw [TauCeti.mem_cthickening_iff_infDist_le hne hr]; constructor
  · intro hx
    have ha : a - x ≤ infDist x (Icc a b) := (le_infDist hne).mpr fun y hy ↦ by
      rw [Real.dist_eq, abs_sub_comm]
      exact (by linarith [hy.1] : a - x ≤ y - x).trans (le_abs_self _)
    have hb : x - b ≤ infDist x (Icc a b) := (le_infDist hne).mpr fun y hy ↦ by
      rw [Real.dist_eq]; exact (by linarith [hy.2] : x - b ≤ x - y).trans (le_abs_self _)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx1, hx2⟩
    refine (infDist_le_dist_of_mem (y := max a (min x b))
      (mem_Icc.mpr ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩)).trans ?_
    rw [Real.dist_eq, abs_le]
    rcases le_total x b with hxb | hbx
    · rcases le_total a x with hax | hxa
      · rw [show max a (min x b) = x by simp [hxb, hax], sub_self]; exact ⟨neg_nonpos.mpr hr, hr⟩
      · rw [show max a (min x b) = a by simp [hxa]]; exact ⟨by linarith, by linarith⟩
    · rw [show max a (min x b) = b by simp [hbx, hab]]; exact ⟨by linarith, by linarith⟩

/-- On `ℝ`, `Iic a` and `Ici b` are bounded away iff `a < b`. -/
theorem isBoundedAway_Iic_Ici_real_iff {a b : ℝ} : IsBoundedAway (Iic a) (Ici b) ↔ a < b := by
  constructor
  · intro h; by_contra hba; rw [not_lt] at hba
    exact h.disjoint.notMem_of_mem_left (mem_Iic.mpr hba) self_mem_Ici
  · intro hab; refine ⟨b - a, sub_pos.mpr hab, fun x hx y hy ↦ ?_⟩
    rw [edist_dist, Real.dist_eq, abs_sub_comm]
    have hle : b - a ≤ y - x := by linarith [mem_Iic.mp hx, mem_Ici.mp hy]
    exact ENNReal.ofReal_le_ofReal (hle.trans (le_abs_self _))

/-- On `ℝ`, the closed half-lines `Iic 0` and `Ici 1` are bounded away. -/
theorem isBoundedAway_Iic_Ici_real : IsBoundedAway (Iic (0 : ℝ)) (Ici (1 : ℝ)) :=
  isBoundedAway_Iic_Ici_real_iff.mpr zero_lt_one

/-- On `ℝ`, the disjoint open half-lines `Iio 0` and `Ioi 0` are not bounded away. -/
theorem not_isBoundedAway_Iio_Ioi_real : ¬ IsBoundedAway (Iio (0 : ℝ)) (Ioi (0 : ℝ)) := by
  rintro ⟨δ, hδ, hab⟩
  have hle := hab (-(δ / 3)) (mem_Iio.mpr (by linarith)) (δ / 3) (mem_Ioi.mpr (by linarith))
  rw [edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg, Real.dist_eq,
    show -(δ / 3) - δ / 3 = -(2 * δ / 3) by ring, abs_neg, abs_of_pos (by positivity)] at hle
  linarith

/-- Sharpness witness for `countable_frontier_cthickening_measure_pos`: for `Measure.dirac (1 : ℝ)`
and `E = Icc (-1 : ℝ) 1`, all nonpositive radii `r ≤ 0` give positive-measure frontier, so the
unrestricted set `{r : ℝ | 0 < μ (frontier (cthickening r E))}` is uncountable. -/
theorem not_countable_frontier_cthickening_measure_pos_dirac :
    ¬ ({r : ℝ |
        0 < Measure.dirac (1 : ℝ) (frontier (cthickening r (Icc (-1 : ℝ) 1)))}).Countable := by
  intro hcnt
  have hmem : (1 : ℝ) ∈ frontier (Icc (-1 : ℝ) 1) := by
    rw [frontier_eq_closure_inter_closure, isClosed_Icc.closure_eq, closure_compl, interior_Icc]
    exact ⟨⟨by norm_num, le_rfl⟩, fun h ↦ absurd h.2 (lt_irrefl 1)⟩
  have hIoo : (Ioo (-1 : ℝ) 0).Countable := hcnt.mono fun r hr ↦ by
    rw [mem_ofPred_eq, cthickening_of_nonpos hr.2.le, isClosed_Icc.closure_eq,
      Measure.dirac_apply' _ isClosed_frontier.measurableSet, indicator_of_mem hmem, Pi.one_apply]
    exact zero_lt_one
  rw [Cardinal.Real.Ioo_countable_iff] at hIoo; norm_num at hIoo

end RealWitnesses

end Metric
