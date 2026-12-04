/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# One-Dimensional Quasiconvexity, Martos Interval Decomposition, and Measure Supports

This module develops the one-dimensional structural theory of Mathlib's `QuasiconcaveOn` and
`QuasiconvexOn` predicates on real intervals, together with reciprocal and negation dualities,
Borel measurability, and topological support characterization for quasiconcave Lebesgue densities.

## Main results

* `PaperLib.Convex.quasiconcaveOn_iff_min_le_Ioo`, `PaperLib.Convex.quasiconvexOn_iff_le_max_Ioo`:
  open-weight `(0, 1)` characterizations of quasiconcavity and quasiconvexity on real subsets.
* `PaperLib.Convex.quasiconcaveOn_iff_exists_partition`,
  `PaperLib.Convex.quasiconvexOn_iff_exists_partition`: Martos' interval decomposition theorem
  characterizing quasiconcavity (resp. quasiconvexity) on `I : Set ℝ` by an ordered convex
  partition `I = A ∪ B` on which `f` is monotone on `A` and antitone on `B` (resp. antitone on `A`
  and monotone on `B`).
* `PaperLib.QuasiconcaveOn.exists_ereal_mode_strict`,
  `PaperLib.QuasiconvexOn.exists_ereal_mode_strict`,
  `PaperLib.Convex.quasiconcaveOn_of_monotoneOn_Iic_of_antitoneOn_Ici`,
  `PaperLib.Convex.quasiconvexOn_of_antitoneOn_Iic_of_monotoneOn_Ici`,
  `PaperLib.Convex.quasiconcaveOn_of_ereal_mode`,
  `PaperLib.Convex.quasiconvexOn_of_ereal_mode`: extended-real mode existence and closed-piece
  unimodal converses.
* `PaperLib.Convex.quasiconcaveOn_inv_iff_quasiconvexOn`,
  `PaperLib.Convex.quasiconvexOn_inv_iff_quasiconcaveOn`,
  `PaperLib.Convex.quasiconcaveOn_neg_iff`, `PaperLib.Convex.quasiconvexOn_neg_iff`,
  `PaperLib.Convex.quasiconcaveOn_neg_ereal_iff`, `PaperLib.Convex.quasiconvexOn_neg_ereal_iff`:
  reciprocal `ℝ≥0∞` and additive negation dualities.
* `PaperLib.QuasiconcaveOn.convex_pos`, `PaperLib.QuasiconcaveOn.measurable`,
  `PaperLib.QuasiconvexOn.measurable`, `PaperLib.QuasiconcaveOn.measurable_restrict`,
  `PaperLib.QuasiconvexOn.measurable_restrict`,
  `PaperLib.MeasureTheory.support_withDensity_eq_closure_pos_of_quasiconcaveOn`:
  convexity of positivity sets, Borel measurability of all one-dimensional quasiconcave and
  quasiconvex functions, and topological support identification
  `(volume.withDensity f).support = closure {x : ℝ | 0 < f x}` with convexity, nonemptiness, and
  mode containment.
* `PaperLib.Convex.quasiconcaveOn_neg_abs`, `PaperLib.Convex.not_quasiconcaveOn_bimodal_sum`,
  `PaperLib.Convex.quasilinearOn_cube_not_concaveOn`: unimodality and separation results.

## References

* Constantin P. Niculescu and Lars-Erik Persson, *Convex Functions and Their Applications*,
  Springer, 2018, DOI `10.1007/978-3-319-78337-6`.
* R. Tyrrell Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  DOI `10.1515/9781400873173`.
* Kenneth J. Arrow and Alain C. Enthoven, "Quasi-Concave Programming", *Econometrica* (1961),
  DOI `10.2307/1911819`.
* Jean-Pierre Crouzeix and Jacques A. Ferland, "Criteria for quasi-convexity and
  pseudo-convexity: Relationships and comparisons", *Mathematical Programming* (1982),
  DOI `10.1007/bf01583788`.
* Josip E. Pečarić, Frank Proschan, and Y. L. Tong, *Convex Functions, Partial Orderings, and
  Statistical Applications*, Academic Press, 1992, DOI `10.1016/s0076-5392(08)x6162-4`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PaperLib

namespace Convex

/-! ### 1. Open-weight `(0, 1)` characterization -/

section OpenWeight

variable {β : Type*} [LinearOrder β] {I : Set ℝ} {f : ℝ → β}

/-- A function `f : ℝ → β` into a linear order is quasiconvex on `I : Set ℝ` if and only if
`I` is convex and `f (w * x + (1 - w) * y) ≤ max (f x) (f y)` for all `x, y ∈ I` and
`w ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem quasiconvexOn_iff_le_max_Ioo :
    QuasiconvexOn ℝ I f ↔
      Convex ℝ I ∧ ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → ∀ ⦃w : ℝ⦄, w ∈ Set.Ioo (0 : ℝ) 1 →
        f (w * x + (1 - w) * y) ≤ max (f x) (f y) := by
  rw [quasiconvexOn_iff_le_max]
  refine ⟨fun ⟨hI, h⟩ ↦ ⟨hI, fun x hx y hy w hw ↦ ?_⟩,
    fun ⟨hI, h⟩ ↦ ⟨hI, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  · simpa only [smul_eq_mul] using h hx hy hw.1.le (sub_nonneg.mpr hw.2.le) (add_sub_cancel w 1)
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      simp [hb1]
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        simp [ha1]
      · have ha_lt : a < 1 := by linarith
        have hb_eq : b = 1 - a := by linarith
        simpa only [smul_eq_mul, hb_eq] using h hx hy ⟨ha_pos, ha_lt⟩

/-- A function `f : ℝ → β` into a linear order is quasiconcave on `I : Set ℝ` if and only if
`I` is convex and `min (f x) (f y) ≤ f (w * x + (1 - w) * y)` for all `x, y ∈ I` and
`w ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem quasiconcaveOn_iff_min_le_Ioo :
    QuasiconcaveOn ℝ I f ↔
      Convex ℝ I ∧ ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → ∀ ⦃w : ℝ⦄, w ∈ Set.Ioo (0 : ℝ) 1 →
        min (f x) (f y) ≤ f (w * x + (1 - w) * y) :=
  quasiconvexOn_iff_le_max_Ioo (β := βᵒᵈ)

end OpenWeight

/-! ### 2. Martos interval decomposition -/

section MartosPartition

variable {β : Type*} [LinearOrder β] {I : Set ℝ} {f : ℝ → β}

/-- **Martos' interval decomposition for quasiconcave functions**: `f : ℝ → β` is quasiconcave on
`I : Set ℝ` if and only if `I` is convex and partitions into two disjoint convex pieces `A` and
`B` with `A < B` pointwise such that `f` is monotone on `A` and antitone on `B`. -/
theorem quasiconcaveOn_iff_exists_partition :
    QuasiconcaveOn ℝ I f ↔
      Convex ℝ I ∧ ∃ A B : Set ℝ, A ∪ B = I ∧ Disjoint A B ∧ (∀ x ∈ A, ∀ y ∈ B, x < y) ∧
        Convex ℝ A ∧ Convex ℝ B ∧ MonotoneOn f A ∧ AntitoneOn f B := by
  constructor
  · intro hf
    have hI : Convex ℝ I := hf.convex
    let A : Set ℝ := {x ∈ I | ∃ z ∈ I, x < z ∧ f x < f z}
    let B : Set ℝ := {x ∈ I | ∀ z ∈ I, x < z → f z ≤ f x}
    have hAB_union : A ∪ B = I := by
      ext x
      simp only [A, B, mem_union, mem_ofPred_eq]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases h : ∃ z ∈ I, x < z ∧ f x < f z
        · exact Or.inl ⟨hx, h⟩
        · push Not at h
          exact Or.inr ⟨hx, h⟩
    have hAB_disj : Disjoint A B := by
      rw [Set.disjoint_left]
      rintro x ⟨_, z, hz, hxz, hfz⟩ ⟨_, hB⟩
      exact not_lt_of_ge (hB z hz hxz) hfz
    have hAB_ord : ∀ x ∈ A, ∀ y ∈ B, x < y := by
      rintro x ⟨_, z, hz, hxz, hfxz⟩ y ⟨hy, hyB⟩
      by_contra hle
      push Not at hle
      have hyz : y < z := hle.trans_lt hxz
      have hfzy : f z ≤ f y := hyB z hz hyz
      have hmin : min (f y) (f z) ≤ f x := by
        have hmem_seg : x ∈ segment ℝ y z := by
          rw [segment_eq_uIcc, uIcc_of_le hyz.le]
          exact ⟨hle, hxz.le⟩
        obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hmem_seg
        simpa only [hcomb] using (quasiconcaveOn_iff_min_le.mp hf).2 hy hz ha hb hab
      rw [min_eq_right hfzy] at hmin
      exact not_lt_of_ge hmin hfxz
    have hA_conv : Convex ℝ A := by
      rw [convex_iff_ordConnected]
      refine ⟨fun x₁ hx₁ x₂ hx₂ w hw ↦ ?_⟩
      have hwI : w ∈ I := hI.ordConnected.out hx₁.1 hx₂.1 hw
      rw [← hAB_union] at hwI
      rcases hwI with hwA | hwB
      · exact hwA
      · exfalso
        exact not_lt_of_ge hw.2 (hAB_ord x₂ hx₂ w hwB)
    have hB_conv : Convex ℝ B := by
      rw [convex_iff_ordConnected]
      refine ⟨fun y₁ hy₁ y₂ hy₂ w hw ↦ ?_⟩
      have hwI : w ∈ I := hI.ordConnected.out hy₁.1 hy₂.1 hw
      rw [← hAB_union] at hwI
      rcases hwI with hwA | hwB
      · exfalso
        exact not_lt_of_ge hw.1 (hAB_ord w hwA y₁ hy₁)
      · exact hwB
    have hA_mono : MonotoneOn f A := by
      intro x₁ hx₁ x₂ hx₂ hx₁₂
      rcases hx₁₂.eq_or_lt with rfl | hx₁₂'
      · exact le_rfl
      obtain ⟨_, z, hzI, hx₂z, hfx₂z⟩ := hx₂
      have hmin : min (f x₁) (f z) ≤ f x₂ := by
        have hmem_seg : x₂ ∈ segment ℝ x₁ z := by
          rw [segment_eq_uIcc, uIcc_of_le (hx₁₂'.trans hx₂z).le]
          exact ⟨hx₁₂'.le, hx₂z.le⟩
        obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hmem_seg
        simpa only [hcomb] using (quasiconcaveOn_iff_min_le.mp hf).2 hx₁.1 hzI ha hb hab
      exact (min_le_iff.mp hmin).resolve_right (not_le_of_gt hfx₂z)
    have hB_anti : AntitoneOn f B := by
      intro y₁ hy₁ y₂ hy₂ hy₁₂
      rcases hy₁₂.eq_or_lt with rfl | hy₁₂'
      · exact le_rfl
      exact hy₁.2 y₂ hy₂.1 hy₁₂'
    exact ⟨hI, A, B, hAB_union, hAB_disj, hAB_ord, hA_conv, hB_conv, hA_mono, hB_anti⟩
  · rintro ⟨hI, A, B, hAB_union, _, hAB_ord, _, _, hA_mono, hB_anti⟩
    rw [quasiconcaveOn_iff_min_le]
    have hstep : ∀ {x y a b : ℝ}, x ∈ I → y ∈ I → 0 ≤ a → 0 ≤ b → a + b = 1 → x ≤ y →
        min (f x) (f y) ≤ f (a • x + b • y) := by
      intro x y a b hx hy ha hb hab hxy
      set z : ℝ := a • x + b • y
      have hz_mem : z ∈ Set.Icc x y := by
        have hseg : z ∈ segment ℝ x y := ⟨a, b, ha, hb, hab, rfl⟩
        rwa [segment_eq_uIcc, uIcc_of_le hxy] at hseg
      have hzI : z ∈ I := hI.ordConnected.out hx hy hz_mem
      have hzAB : z ∈ A ∪ B := hAB_union.symm ▸ hzI
      rcases hzAB with hzA | hzB
      · have hxA : x ∈ A := by
          rcases (hAB_union.symm ▸ hx : x ∈ A ∪ B) with hxA | hxB
          · exact hxA
          · exact absurd (hAB_ord z hzA x hxB) (not_lt_of_ge hz_mem.1)
        exact (min_le_left _ _).trans (hA_mono hxA hzA hz_mem.1)
      · have hyB : y ∈ B := by
          rcases (hAB_union.symm ▸ hy : y ∈ A ∪ B) with hyA | hyB
          · exact absurd (hAB_ord y hyA z hzB) (not_lt_of_ge hz_mem.2)
          · exact hyB
        exact (min_le_right _ _).trans (hB_anti hzB hyB hz_mem.2)
    refine ⟨hI, fun x hx y hy a b ha hb hab ↦ ?_⟩
    rcases le_total x y with hxy | hyx
    · exact hstep hx hy ha hb hab hxy
    · rw [add_comm (a • x) (b • y), min_comm]
      exact hstep hy hx hb ha (add_comm a b ▸ hab) hyx

/-- **Martos' interval decomposition for quasiconvex functions**: `f : ℝ → β` is quasiconvex on
`I : Set ℝ` if and only if `I` is convex and partitions into two disjoint convex pieces `A` and
`B` with `A < B` pointwise such that `f` is antitone on `A` and monotone on `B`. -/
theorem quasiconvexOn_iff_exists_partition :
    QuasiconvexOn ℝ I f ↔
      Convex ℝ I ∧ ∃ A B : Set ℝ, A ∪ B = I ∧ Disjoint A B ∧ (∀ x ∈ A, ∀ y ∈ B, x < y) ∧
        Convex ℝ A ∧ Convex ℝ B ∧ AntitoneOn f A ∧ MonotoneOn f B :=
  quasiconcaveOn_iff_exists_partition (β := βᵒᵈ)

end MartosPartition

end Convex

/-! ### 3. Mode characterization and unimodal converses -/

section ModeCharacterization

variable {β : Type*} [LinearOrder β] {I : Set ℝ} {f : ℝ → β}

/-- Every quasiconcave function `f : ℝ → β` on `I : Set ℝ` admits an extended-real mode `ν : EReal`
such that `f` is monotone on `{x ∈ I | (x : EReal) < ν}` and antitone on
`{x ∈ I | ν < (x : EReal)}`. -/
theorem QuasiconcaveOn.exists_ereal_mode_strict (hf : QuasiconcaveOn ℝ I f) :
    ∃ ν : EReal, MonotoneOn f {x ∈ I | (x : EReal) < ν} ∧
      AntitoneOn f {x ∈ I | ν < (x : EReal)} := by
  obtain ⟨_, A, B, hAB_union, hAB_disj, hAB_ord, _, _, hA_mono, hB_anti⟩ :=
    Convex.quasiconcaveOn_iff_exists_partition.mp hf
  rcases A.eq_empty_or_nonempty with rfl | hA_ne
  · refine ⟨⊥, ?_, ?_⟩
    · simp [MonotoneOn]
    · have hsub : {x ∈ I | (⊥ : EReal) < (x : EReal)} ⊆ B := by
        rintro x ⟨hx, _⟩
        simpa [← hAB_union] using hx
      exact hB_anti.mono hsub
  · rcases B.eq_empty_or_nonempty with rfl | hB_ne
    · refine ⟨⊤, ?_, ?_⟩
      · have hsub : {x ∈ I | (x : EReal) < ⊤} ⊆ A := by
          rintro x ⟨hx, _⟩
          simpa [← hAB_union] using hx
        exact hA_mono.mono hsub
      · simp [AntitoneOn]
    · obtain ⟨y₀, hy₀⟩ := hB_ne
      have hA_bdd : BddAbove A := ⟨y₀, fun x hx ↦ (hAB_ord x hx y₀ hy₀).le⟩
      let ν₀ : ℝ := sSup A
      refine ⟨(ν₀ : EReal), ?_, ?_⟩
      · have hsub : {x ∈ I | (x : EReal) < (ν₀ : EReal)} ⊆ A := by
          rintro x ⟨hxI, hx_lt⟩
          rw [EReal.coe_lt_coe_iff] at hx_lt
          obtain ⟨a, ha, hxa⟩ := exists_lt_of_lt_csSup hA_ne hx_lt
          rcases (hAB_union.symm ▸ hxI : x ∈ A ∪ B) with hxA | hxB
          · exact hxA
          · exact absurd (hAB_ord a ha x hxB) (not_lt_of_gt hxa)
        exact hA_mono.mono hsub
      · have hsub : {x ∈ I | (ν₀ : EReal) < (x : EReal)} ⊆ B := by
          rintro x ⟨hxI, hx_gt⟩
          rw [EReal.coe_lt_coe_iff] at hx_gt
          rcases (hAB_union.symm ▸ hxI : x ∈ A ∪ B) with hxA | hxB
          · exact absurd (le_csSup hA_bdd hxA) (not_le_of_gt hx_gt)
          · exact hxB
        exact hB_anti.mono hsub

/-- Every quasiconvex function `f : ℝ → β` on `I : Set ℝ` admits an extended-real mode `ν : EReal`
such that `f` is antitone on `{x ∈ I | (x : EReal) < ν}` and monotone on
`{x ∈ I | ν < (x : EReal)}`. -/
theorem QuasiconvexOn.exists_ereal_mode_strict (hf : QuasiconvexOn ℝ I f) :
    ∃ ν : EReal, AntitoneOn f {x ∈ I | (x : EReal) < ν} ∧
      MonotoneOn f {x ∈ I | ν < (x : EReal)} :=
  QuasiconcaveOn.exists_ereal_mode_strict (β := βᵒᵈ) hf

end ModeCharacterization

namespace Convex

section ModeConverses

variable {β : Type*} [LinearOrder β] {I : Set ℝ} {f : ℝ → β}

/-- A function on a convex set `I : Set ℝ` that is monotone on `I ∩ Set.Iic ν` and antitone on
`I ∩ Set.Ici ν` is quasiconcave on `I`. -/
theorem quasiconcaveOn_of_monotoneOn_Iic_of_antitoneOn_Ici (hI : Convex ℝ I) {ν : ℝ}
    (hL : MonotoneOn f (I ∩ Set.Iic ν)) (hR : AntitoneOn f (I ∩ Set.Ici ν)) :
    QuasiconcaveOn ℝ I f := by
  rw [quasiconcaveOn_iff_exists_partition]
  refine ⟨hI, I ∩ Set.Iic ν, I ∩ Set.Ioi ν, ?_, ?_, ?_, hI.inter (convex_Iic ν),
    hI.inter (convex_Ioi ν), hL, hR.mono (inter_subset_inter_right _ Ioi_subset_Ici_self)⟩
  · ext x
    simp only [mem_union, mem_inter_iff, mem_Iic, mem_Ioi]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases le_or_gt x ν with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  · rw [Set.disjoint_left]
    rintro x ⟨_, h1⟩ ⟨_, h2⟩
    exact not_le_of_gt h2 h1
  · rintro x ⟨_, hx⟩ y ⟨_, hy⟩
    exact hx.trans_lt hy

/-- A function on a convex set `I : Set ℝ` that is antitone on `I ∩ Set.Iic ν` and monotone on
`I ∩ Set.Ici ν` is quasiconvex on `I`. -/
theorem quasiconvexOn_of_antitoneOn_Iic_of_monotoneOn_Ici (hI : Convex ℝ I) {ν : ℝ}
    (hL : AntitoneOn f (I ∩ Set.Iic ν)) (hR : MonotoneOn f (I ∩ Set.Ici ν)) :
    QuasiconvexOn ℝ I f :=
  quasiconcaveOn_of_monotoneOn_Iic_of_antitoneOn_Ici (β := βᵒᵈ) hI hL hR

/-- Extended-real mode converse for quasiconcavity: if `I : Set ℝ` is convex and `ν : EReal`
satisfies `MonotoneOn f {x ∈ I | (x : EReal) ≤ ν}` and `AntitoneOn f {x ∈ I | ν ≤ (x : EReal)}`,
then `QuasiconcaveOn ℝ I f`. -/
theorem quasiconcaveOn_of_ereal_mode (hI : Convex ℝ I) {ν : EReal}
    (hL : MonotoneOn f {x ∈ I | (x : EReal) ≤ ν})
    (hR : AntitoneOn f {x ∈ I | ν ≤ (x : EReal)}) :
    QuasiconcaveOn ℝ I f := by
  cases ν with
  | bot =>
    have hI_anti : AntitoneOn f I := hR.mono fun x hx ↦ ⟨hx, bot_le⟩
    exact hI_anti.quasiconcaveOn hI
  | top =>
    have hI_mono : MonotoneOn f I := hL.mono fun x hx ↦ ⟨hx, le_top⟩
    exact hI_mono.quasiconcaveOn hI
  | coe r =>
    have hL' : MonotoneOn f (I ∩ Set.Iic r) :=
      hL.mono fun x hx ↦ ⟨hx.1, EReal.coe_le_coe_iff.mpr hx.2⟩
    have hR' : AntitoneOn f (I ∩ Set.Ici r) :=
      hR.mono fun x hx ↦ ⟨hx.1, EReal.coe_le_coe_iff.mpr hx.2⟩
    exact quasiconcaveOn_of_monotoneOn_Iic_of_antitoneOn_Ici hI hL' hR'

/-- Extended-real mode converse for quasiconvexity: if `I : Set ℝ` is convex and `ν : EReal`
satisfies `AntitoneOn f {x ∈ I | (x : EReal) ≤ ν}` and `MonotoneOn f {x ∈ I | ν ≤ (x : EReal)}`,
then `QuasiconvexOn ℝ I f`. -/
theorem quasiconvexOn_of_ereal_mode (hI : Convex ℝ I) {ν : EReal}
    (hL : AntitoneOn f {x ∈ I | (x : EReal) ≤ ν})
    (hR : MonotoneOn f {x ∈ I | ν ≤ (x : EReal)}) :
    QuasiconvexOn ℝ I f :=
  quasiconcaveOn_of_ereal_mode (β := βᵒᵈ) hI hL hR

end ModeConverses

/-! ### 4. Reciprocal and negation duality -/

section Duality

variable {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E]

/-- Reciprocal duality on `ℝ≥0∞`: `x ↦ (f x)⁻¹` is quasiconcave on `I` if and only if `f` is
quasiconvex on `I`. -/
theorem quasiconcaveOn_inv_iff_quasiconvexOn {I : Set E} {f : E → ℝ≥0∞} :
    QuasiconcaveOn 𝕜 I (fun x ↦ (f x)⁻¹) ↔ QuasiconvexOn 𝕜 I f := by
  have hanti : Antitone (Inv.inv : ℝ≥0∞ → ℝ≥0∞) := fun _ _ h ↦ ENNReal.inv_le_inv.mpr h
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.antitone_comp hanti⟩
  simpa only [Function.comp_def, inv_inv] using hf.antitone_comp hanti

/-- Reciprocal duality on `ℝ≥0∞`: `x ↦ (f x)⁻¹` is quasiconvex on `I` if and only if `f` is
quasiconcave on `I`. -/
theorem quasiconvexOn_inv_iff_quasiconcaveOn {I : Set E} {f : E → ℝ≥0∞} :
    QuasiconvexOn 𝕜 I (fun x ↦ (f x)⁻¹) ↔ QuasiconcaveOn 𝕜 I f := by
  simpa only [inv_inv] using (quasiconcaveOn_inv_iff_quasiconvexOn (𝕜 := 𝕜) (I := I)
    (f := fun x ↦ (f x)⁻¹)).symm

section OrderedAddCommGroup

variable {β : Type*} [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]

/-- Negation duality: `-f` is quasiconcave on `I` if and only if `f` is quasiconvex on `I`. -/
theorem quasiconcaveOn_neg_iff {I : Set E} {f : E → β} :
    QuasiconcaveOn 𝕜 I (-f) ↔ QuasiconvexOn 𝕜 I f := by
  refine ⟨fun hf r ↦ ?_, fun hf r ↦ ?_⟩
  · convert hf (-r) using 1
    ext x
    simp only [mem_ofPred_eq, Pi.neg_apply, neg_le_neg_iff]
  · convert hf (-r) using 1
    ext x
    simp only [mem_ofPred_eq, Pi.neg_apply, le_neg]

/-- Negation duality: `-f` is quasiconvex on `I` if and only if `f` is quasiconcave on `I`. -/
theorem quasiconvexOn_neg_iff {I : Set E} {f : E → β} :
    QuasiconvexOn 𝕜 I (-f) ↔ QuasiconcaveOn 𝕜 I f := by
  simpa only [neg_neg] using (quasiconcaveOn_neg_iff (𝕜 := 𝕜) (I := I) (f := -f)).symm

end OrderedAddCommGroup

/-- Negation duality on `EReal`: `-f` is quasiconcave on `I` if and only if `f` is quasiconvex
on `I`. -/
theorem quasiconcaveOn_neg_ereal_iff {I : Set E} {f : E → EReal} :
    QuasiconcaveOn 𝕜 I (-f) ↔ QuasiconvexOn 𝕜 I f := by
  refine ⟨fun hf r ↦ ?_, fun hf r ↦ ?_⟩
  · convert hf (-r) using 1
    ext x
    simp only [mem_ofPred_eq, Pi.neg_apply, EReal.neg_le_neg_iff]
  · convert hf (-r) using 1
    ext x
    simp only [mem_ofPred_eq, Pi.neg_apply, EReal.le_neg]

/-- Negation duality on `EReal`: `-f` is quasiconvex on `I` if and only if `f` is quasiconcave
on `I`. -/
theorem quasiconvexOn_neg_ereal_iff {I : Set E} {f : E → EReal} :
    QuasiconvexOn 𝕜 I (-f) ↔ QuasiconcaveOn 𝕜 I f := by
  simpa only [neg_neg] using (quasiconcaveOn_neg_ereal_iff (𝕜 := 𝕜) (I := I) (f := -f)).symm

end Duality

end Convex

/-! ### 5. Positive sets and Borel measurability -/

section PositivityAndMeasurability

/-- The strict positivity locus `{x ∈ I | 0 < f x}` of a quasiconcave function is convex. -/
theorem QuasiconcaveOn.convex_pos {𝕜 E β : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E] [LinearOrder β] [Zero β] {I : Set E} {f : E → β}
    (hf : QuasiconcaveOn 𝕜 I f) : Convex 𝕜 {x ∈ I | 0 < f x} :=
  hf.convex_gt 0

variable {β : Type*} [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
  [LinearOrder β] [OrderTopology β] [SecondCountableTopology β]

/-- Every globally quasiconcave function `f : ℝ → β` into a second-countable linearly ordered Borel
space with the order topology (such as `ℝ`, `ℝ≥0∞`, or `EReal`) is Borel measurable. -/
theorem QuasiconcaveOn.measurable {f : ℝ → β} (hf : QuasiconcaveOn ℝ Set.univ f) :
    Measurable f := by
  refine measurable_of_Ici fun r ↦ ?_
  have hconv : Convex ℝ (f ⁻¹' Set.Ici r) := by
    convert hf r using 1
    ext x
    simp
  exact hconv.ordConnected.measurableSet

/-- Every globally quasiconvex function `f : ℝ → β` into a second-countable linearly ordered Borel
space with the order topology (such as `ℝ`, `ℝ≥0∞`, or `EReal`) is Borel measurable. -/
theorem QuasiconvexOn.measurable {f : ℝ → β} (hf : QuasiconvexOn ℝ Set.univ f) :
    Measurable f := by
  refine measurable_of_Iic fun r ↦ ?_
  have hconv : Convex ℝ (f ⁻¹' Set.Iic r) := by
    convert hf r using 1
    ext x
    simp
  exact hconv.ordConnected.measurableSet

/-- Restriction of a quasiconcave function `f : ℝ → β` to its domain `I` is Borel measurable. -/
theorem QuasiconcaveOn.measurable_restrict {I : Set ℝ} {f : ℝ → β}
    (hf : QuasiconcaveOn ℝ I f) : Measurable (I.domRestrict f) := by
  refine measurable_of_Ici fun r ↦ ?_
  have hpre : (I.domRestrict f) ⁻¹' Set.Ici r = Subtype.val ⁻¹' {x ∈ I | r ≤ f x} := by
    ext ⟨x, hx⟩
    simp
  rw [hpre]
  exact (hf r).ordConnected.measurableSet.preimage measurable_subtype_coe

/-- Restriction of a quasiconvex function `f : ℝ → β` to its domain `I` is Borel measurable. -/
theorem QuasiconvexOn.measurable_restrict {I : Set ℝ} {f : ℝ → β}
    (hf : QuasiconvexOn ℝ I f) : Measurable (I.domRestrict f) := by
  refine measurable_of_Iic fun r ↦ ?_
  have hpre : (I.domRestrict f) ⁻¹' Set.Iic r = Subtype.val ⁻¹' {x ∈ I | f x ≤ r} := by
    ext ⟨x, hx⟩
    simp
  rw [hpre]
  exact (hf r).ordConnected.measurableSet.preimage measurable_subtype_coe

end PositivityAndMeasurability

/-! ### 6. Topological support of quasiconcave Lebesgue densities -/

namespace MeasureTheory

/-- **Support of a quasiconcave Lebesgue density**: if `f : ℝ → ℝ≥0∞` is quasiconcave on `ℝ`
with `0 < ∫⁻ x, f x ∂volume`, then `(volume.withDensity f).support = closure {x : ℝ | 0 < f x}`,
the closure is nonempty and convex, and every real mode `ν` of `f` lies in `closure {x | 0 < f x}`.
-/
theorem support_withDensity_eq_closure_pos_of_quasiconcaveOn {f : ℝ → ℝ≥0∞}
    (hf : QuasiconcaveOn ℝ Set.univ f) (hint : 0 < ∫⁻ x, f x ∂volume) :
    (volume.withDensity f).support = closure {x : ℝ | 0 < f x} ∧
      (closure {x : ℝ | 0 < f x}).Nonempty ∧
      Convex ℝ (volume.withDensity f).support ∧
      ∀ ν : ℝ, MonotoneOn f (Set.Iio ν) → AntitoneOn f (Set.Ioi ν) →
        ν ∈ closure {x : ℝ | 0 < f x} := by
  let S : Set ℝ := {x : ℝ | 0 < f x}
  have hS_eq : S = {x ∈ Set.univ | (0 : ℝ≥0∞) < f x} := by
    ext x
    simp [S]
  have hS_conv : Convex ℝ S := by
    rw [hS_eq]
    exact PaperLib.QuasiconcaveOn.convex_pos hf
  have hS_supp : Function.support f = S := by
    ext x
    simp [S, Function.mem_support, pos_iff_ne_zero]
  have hf_meas : Measurable f := PaperLib.QuasiconcaveOn.measurable hf
  have hint_ne : (interior S).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : S.Subsingleton := by
      intro x hx y hy
      by_contra hne
      rcases lt_or_gt_of_ne hne with hxy | hyx
      · obtain ⟨z, hz⟩ := nonempty_Ioo.mpr hxy
        have hIoo_sub : Set.Ioo x y ⊆ S :=
          Ioo_subset_Icc_self.trans (hS_conv.ordConnected.out hx hy)
        have hz_int : z ∈ interior S := interior_maximal hIoo_sub isOpen_Ioo hz
        rw [hemp] at hz_int
        exact hz_int
      · obtain ⟨z, hz⟩ := nonempty_Ioo.mpr hyx
        have hIoo_sub : Set.Ioo y x ⊆ S :=
          Ioo_subset_Icc_self.trans (hS_conv.ordConnected.out hy hx)
        have hz_int : z ∈ interior S := interior_maximal hIoo_sub isOpen_Ioo hz
        rw [hemp] at hz_int
        exact hz_int
    have hvol : volume S = 0 := hsub.countable.measure_zero volume
    have hae : f =ᵐ[volume] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      convert hvol using 2
      ext x
      simp [S, pos_iff_ne_zero]
    rw [lintegral_congr_ae hae] at hint
    simp at hint
  have hS_sub_cl : S ⊆ closure (interior S) := by
    intro x hx
    obtain ⟨y, hy⟩ := hint_ne
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · have hIoo_sub : Set.Ioo x y ⊆ interior S := interior_maximal
        (Ioo_subset_Icc_self.trans (hS_conv.ordConnected.out hx (interior_subset hy))) isOpen_Ioo
      have hx_cl : x ∈ closure (Set.Ioo x y) := by
        rw [closure_Ioo hxy.ne]
        exact left_mem_Icc.mpr hxy.le
      exact closure_mono hIoo_sub hx_cl
    · exact subset_closure hy
    · have hIoo_sub : Set.Ioo y x ⊆ interior S := interior_maximal
        (Ioo_subset_Icc_self.trans (hS_conv.ordConnected.out (interior_subset hy) hx)) isOpen_Ioo
      have hx_cl : x ∈ closure (Set.Ioo y x) := by
        rw [closure_Ioo hyx.ne]
        exact right_mem_Icc.mpr hyx.le
      exact closure_mono hIoo_sub hx_cl
  have hcl_eq : closure (interior S) = closure S :=
    Subset.antisymm (closure_mono interior_subset) (closure_minimal hS_sub_cl isClosed_closure)
  have hsupp : (volume.withDensity f).support = closure S := by
    rw [← hcl_eq]
    refine Measure.support_withDensity_eq_closure_of_subset hf_meas isOpen_interior ?_ ?_
    · rw [hS_supp]
      exact interior_subset
    · rw [hS_supp]
      exact hS_sub_cl
  have hne_cl : (closure S).Nonempty := by
    obtain ⟨y, hy⟩ := hint_ne
    exact ⟨y, subset_closure (interior_subset hy)⟩
  have hconv_supp : Convex ℝ (volume.withDensity f).support := by
    rw [hsupp]
    exact hS_conv.closure
  refine ⟨hsupp, hne_cl, hconv_supp, fun ν hL hR ↦ ?_⟩
  by_contra hν
  rw [Metric.mem_closure_iff] at hν
  push Not at hν
  obtain ⟨ε, hε_pos, hε⟩ := hν
  have hball_zero : ∀ x : ℝ, dist x ν < ε → f x = 0 := by
    intro x hx
    by_contra hne
    exact absurd (hε x (pos_iff_ne_zero.mpr hne)) (not_le_of_gt (by rwa [dist_comm]))
  have hm_left : f (ν - ε / 2) = 0 := hball_zero _ (by
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε_pos)]
    exact half_lt_self hε_pos)
  have hm_right : f (ν + ε / 2) = 0 := hball_zero _ (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε_pos)]
    exact half_lt_self hε_pos)
  have hf_zero : f = 0 := by
    ext x
    rcases lt_trichotomy x ν with hx_lt | hx_eq | hx_gt
    · rcases le_or_gt (ν - ε / 2) x with h1 | h1
      · exact hball_zero x (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx_lt)]; linarith)
      · exact le_bot_iff.mp ((hL hx_lt (by linarith : ν - ε / 2 < ν) h1.le).trans hm_left.le)
    · rw [hx_eq]
      exact hball_zero ν (by simpa using hε_pos)
    · rcases le_or_gt x (ν + ε / 2) with h1 | h1
      · exact hball_zero x (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx_gt)]; linarith)
      · exact le_bot_iff.mp ((hR (by linarith : ν < ν + ε / 2) hx_gt h1.le).trans hm_right.le)
  rw [hf_zero] at hint
  simp at hint

end MeasureTheory

/-! ### 7. Non-vacuity, support, and separation witnesses -/

namespace Convex

/-- Non-vacuity witness: `x ↦ -|x|` is quasiconcave on `ℝ` with mode `0`. -/
theorem quasiconcaveOn_neg_abs : QuasiconcaveOn ℝ Set.univ (fun x : ℝ ↦ -|x|) := by
  refine quasiconcaveOn_of_monotoneOn_Iic_of_antitoneOn_Ici convex_univ (ν := 0) ?_ ?_
  · intro x hx y hy hxy
    simp only [mem_inter_iff, mem_univ, mem_Iic, true_and] at hx hy
    dsimp only
    rw [abs_of_nonpos hx, abs_of_nonpos hy, neg_neg, neg_neg]
    exact hxy
  · intro x hx y hy hxy
    simp only [mem_inter_iff, mem_univ, mem_Ici, true_and] at hx hy
    dsimp only
    rw [abs_of_nonneg hx, abs_of_nonneg hy, neg_le_neg_iff]
    exact hxy

/-- Support non-vacuity witness: the triangular tent density `x ↦ ENNReal.ofReal (max (1 - |x|) 0)`
is quasiconcave on `ℝ` with positive total integral and topological support `Set.Icc (-1) 1`. -/
private theorem quasiconcaveOn_tent_support_witness :
    let f : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (max (1 - |x|) 0)
    QuasiconcaveOn ℝ Set.univ f ∧
      0 < ∫⁻ x, f x ∂volume ∧
      (volume.withDensity f).support = Set.Icc (-1) 1 := by
  intro f
  have hreal_qc : QuasiconcaveOn ℝ Set.univ (fun x : ℝ ↦ max (1 - |x|) 0) :=
    (quasiconcaveOn_neg_abs.monotone_comp
      (fun _ _ h ↦ max_le_max (add_le_add_right h 1) le_rfl))
  have hqc : QuasiconcaveOn ℝ Set.univ f :=
    hreal_qc.monotone_comp (g := ENNReal.ofReal) fun _ _ h ↦ ENNReal.ofReal_le_ofReal h
  have hpos_set : {x : ℝ | 0 < f x} = Set.Ioo (-1) 1 := by
    ext x
    simp only [mem_ofPred_eq, f, ENNReal.ofReal_pos, lt_max_iff, sub_pos, lt_self_iff_false,
      or_false]
    exact abs_lt
  have hint_pos : 0 < ∫⁻ x, f x ∂volume := by
    calc
      0 < ∫⁻ _ in Set.Ioo (-1 / 2 : ℝ) (1 / 2), (1 / 2 : ℝ≥0∞) := by
        rw [setLIntegral_const, Real.volume_Ioo]
        norm_num
      _ ≤ ∫⁻ x in Set.Ioo (-1 / 2 : ℝ) (1 / 2), f x := by
        refine setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_
        have habs : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hle : (1 / 2 : ℝ) ≤ max (1 - |x|) 0 := le_trans (by linarith) (le_max_left _ _)
        simpa [f] using ENNReal.ofReal_le_ofReal hle
      _ ≤ ∫⁻ x, f x ∂volume := setLIntegral_le_lintegral _ _
  have hsupp :=
    (PaperLib.MeasureTheory.support_withDensity_eq_closure_pos_of_quasiconcaveOn hqc hint_pos).1
  rw [hpos_set, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)] at hsupp
  exact ⟨hqc, hint_pos, hsupp⟩

/-- Separation witness: a bimodal sum `x ↦ max (1 - |x + 2|) 0 + max (1 - |x - 2|) 0` of two
quasiconcave functions on `ℝ` fails `QuasiconcaveOn ℝ Set.univ`. -/
theorem not_quasiconcaveOn_bimodal_sum :
    let f₁ : ℝ → ℝ := fun x ↦ max (1 - |x + 2|) 0
    let f₂ : ℝ → ℝ := fun x ↦ max (1 - |x - 2|) 0
    QuasiconcaveOn ℝ Set.univ f₁ ∧ QuasiconcaveOn ℝ Set.univ f₂ ∧
      ¬ QuasiconcaveOn ℝ Set.univ (fun x ↦ f₁ x + f₂ x) := by
  intro f₁ f₂
  have hqc1 : QuasiconcaveOn ℝ Set.univ f₁ := by
    refine quasiconcaveOn_of_monotoneOn_Iic_of_antitoneOn_Ici convex_univ (ν := -2) ?_ ?_
    · intro x hx y hy hxy
      simp only [mem_inter_iff, mem_univ, mem_Iic, true_and] at hx hy
      dsimp only [f₁]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      exact max_le_max (by linarith) le_rfl
    · intro x hx y hy hxy
      simp only [mem_inter_iff, mem_univ, mem_Ici, true_and] at hx hy
      dsimp only [f₁]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      exact max_le_max (by linarith) le_rfl
  have hqc2 : QuasiconcaveOn ℝ Set.univ f₂ := by
    refine quasiconcaveOn_of_monotoneOn_Iic_of_antitoneOn_Ici convex_univ (ν := 2) ?_ ?_
    · intro x hx y hy hxy
      simp only [mem_inter_iff, mem_univ, mem_Iic, true_and] at hx hy
      dsimp only [f₂]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      exact max_le_max (by linarith) le_rfl
    · intro x hx y hy hxy
      simp only [mem_inter_iff, mem_univ, mem_Ici, true_and] at hx hy
      dsimp only [f₂]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      exact max_le_max (by linarith) le_rfl
  refine ⟨hqc1, hqc2, fun hsum ↦ ?_⟩
  have hmin := (quasiconcaveOn_iff_min_le_Ioo.mp hsum).2 (mem_univ (-2 : ℝ)) (mem_univ (2 : ℝ))
    (w := 1 / 2) ⟨by norm_num, by norm_num⟩
  dsimp only [f₁, f₂] at hmin
  norm_num at hmin

/-- Separation witness: `x ↦ x ^ 3` is quasilinear (hence both quasiconcave and quasiconvex) on
`ℝ` without being convex or concave on `ℝ`. -/
theorem quasilinearOn_cube_not_concaveOn :
    QuasilinearOn ℝ Set.univ (fun x : ℝ ↦ x ^ 3) ∧
      ¬ ConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 3) ∧
      ¬ ConcaveOn ℝ Set.univ (fun x : ℝ ↦ x ^ 3) := by
  have hmono : Monotone (fun x : ℝ ↦ x ^ 3) := (Odd.strictMono_pow (by decide : Odd 3)).monotone
  refine ⟨hmono.quasilinearOn, fun hconv ↦ ?_, fun hconc ↦ ?_⟩
  · have h := hconv.2 (mem_univ (-2 : ℝ)) (mem_univ (0 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul] at h
    norm_num at h
  · have h := hconc.2 (mem_univ (0 : ℝ)) (mem_univ (2 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul] at h
    norm_num at h

end Convex

end PaperLib
