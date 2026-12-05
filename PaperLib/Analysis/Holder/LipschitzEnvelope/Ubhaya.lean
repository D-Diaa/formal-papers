/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Holder.LipschitzEnvelope.Basic

import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Ubhaya's Best Antitone Uniform Approximation on `[0, 1]`

Real-interval theory of Ubhaya's one-sided antitone envelopes on `[0, 1]`
(`namespace PaperLib.Real`), bridged to `PaperLib.Real.ubhayaTransformedLower`,
`PaperLib.Real.ubhayaTransformedUpper`, and `PaperLib.Real.ubhayaTransformedAvg` from
`PaperLib.Analysis.Holder.LipschitzEnvelope.Basic`:

1. **Definitions and bridges**: `PaperLib.Real.ubhayaUpper`, `PaperLib.Real.ubhayaLower`,
   `PaperLib.Real.ubhayaMean`, and `PaperLib.Real.ubhayaBoxMean`, with exact bridges to the
   transformed Pasch–Hausdorff envelopes on `Set.Icc 0 1`.
2. **Bounds, antitonicity, and best antitone $L_\infty$-approximation**: pointwise sandwich
   inequalities, antitonicity on `[0, 1]`, the exact half-gap uniform error formula
   `PaperLib.Real.uniformNormOn_sub_ubhayaMean_eq`, and best uniform approximation among all
   antitone functions (`PaperLib.Real.uniformNormOn_sub_ubhayaMean_le`) and box-constrained
   antitone functions (`PaperLib.Real.uniformNormOn_sub_ubhayaBoxMean_le`).
3. **Continuity and perturbation stability**: `ContinuousOn` preservation on `[0, 1]` for all four
   envelopes, and $1$-Lipschitz stability under uniform perturbations of `G`, yielding
   `PaperLib.Real.abs_uniformNormOn_sub_ubhayaBoxMean_sub_le`.
4. **Closed-form profiles for piecewise monotone/antitone functions**: explicit formulas on
   `[0, 1]` for antitone, monotone, monotone–antitone (unimodal), monotone–antitone–monotone, and
   antitone–monotone–antitone profiles, plus internal witnesses on `ℝ`.

## Main declarations

* `PaperLib.Real.ubhayaUpper`, `PaperLib.Real.ubhayaLower`, `PaperLib.Real.ubhayaMean`,
  `PaperLib.Real.ubhayaBoxMean`, `PaperLib.Real.ubhayaTransformedLower_Icc_eq_ubhayaLower`,
  `PaperLib.Real.ubhayaTransformedUpper_Icc_eq_ubhayaUpper`,
  `PaperLib.Real.ubhayaTransformedAvg_Icc_eq_ubhayaMean`.
* `PaperLib.Real.ubhayaLower_le_self`, `PaperLib.Real.self_le_ubhayaUpper`,
  `PaperLib.Real.ubhayaLower_le_apply`, `PaperLib.Real.apply_le_ubhayaUpper`,
  `PaperLib.Real.ubhayaLower_le_ubhayaUpper`, `PaperLib.Real.ubhayaBoxMean_mem_Icc`,
  `PaperLib.Real.ubhayaMean_const`, `PaperLib.Real.ubhayaUpper_le_of_bddAbove`,
  `PaperLib.Real.le_ubhayaLower_of_bddBelow`, `PaperLib.Real.antitoneOn_ubhayaUpper`,
  `PaperLib.Real.antitoneOn_ubhayaLower`, `PaperLib.Real.antitoneOn_ubhayaMean`,
  `PaperLib.Real.antitoneOn_ubhayaBoxMean`.
* `PaperLib.Real.uniformNormOn_sub_ubhayaMean_eq`,
  `PaperLib.Real.uniformNormOn_sub_ubhayaMean_le`,
  `PaperLib.Real.uniformNormOn_sub_ubhayaBoxMean_le`.
* `PaperLib.Real.continuousOn_ubhayaUpper`, `PaperLib.Real.continuousOn_ubhayaLower`,
  `PaperLib.Real.continuousOn_ubhayaMean`, `PaperLib.Real.continuousOn_ubhayaBoxMean`,
  `PaperLib.Real.abs_ubhayaUpper_sub_le`, `PaperLib.Real.abs_ubhayaLower_sub_le`,
  `PaperLib.Real.abs_ubhayaMean_sub_le`, `PaperLib.Real.abs_ubhayaBoxMean_sub_le`,
  `PaperLib.Real.abs_uniformNormOn_sub_ubhayaBoxMean_sub_le`.
* `PaperLib.Real.ubhayaUpper_of_antitoneOn`, `PaperLib.Real.ubhayaLower_of_antitoneOn`,
  `PaperLib.Real.ubhayaMean_of_antitoneOn`, `PaperLib.Real.ubhayaUpper_of_monotoneOn`,
  `PaperLib.Real.ubhayaLower_of_monotoneOn`, `PaperLib.Real.ubhayaMean_of_monotoneOn`,
  `PaperLib.Real.ubhayaUpper_of_monotoneOn_antitoneOn`,
  `PaperLib.Real.ubhayaLower_of_monotoneOn_antitoneOn`,
  `PaperLib.Real.ubhayaUpper_of_mono_anti_mono`, `PaperLib.Real.ubhayaLower_of_mono_anti_mono`,
  `PaperLib.Real.ubhayaUpper_of_anti_mono_anti`, `PaperLib.Real.ubhayaLower_of_anti_mono_anti`.

## References

* V. A. Ubhaya, *Isotone optimization, I*, J. Approx. Theory **12** (1974), no. 2, 146–159,
  doi:10.1016/0021-9045(74)90044-6.
* V. A. Ubhaya, *Isotone optimization. II*, J. Approx. Theory **12** (1974), no. 4, 315–331,
  doi:10.1016/0021-9045(74)90075-6.
* N. Weaver, *Lipschitz Algebras*, World Scientific, 1999, doi:10.1142/4100.
* J. Heinonen, *Lectures on Analysis on Metric Spaces*, Springer, 2001,
  doi:10.1007/978-1-4613-0131-8.
* Ş. Cobzaş, R. Miculescu, and A. Nicolae, *Lipschitz Functions*, Springer, 2019,
  doi:10.1007/978-3-030-16489-8.
-/

public section

open Set Topology

namespace PaperLib

namespace Real

/-! ### Ubhaya's antitone envelopes on `[0, 1]` -/

section Definitions

/-- Ubhaya's least antitone majorant of `G` on `[0, 1]`: `U(G)(x) = sup_{y ∈ [x, 1]} G(y)`. -/
noncomputable def ubhayaUpper (G : ℝ → ℝ) (x : ℝ) : ℝ := sSup (G '' Set.Icc x 1)

/-- Ubhaya's greatest antitone minorant of `G` on `[0, 1]`: `L(G)(x) = inf_{y ∈ [0, x]} G(y)`. -/
noncomputable def ubhayaLower (G : ℝ → ℝ) (x : ℝ) : ℝ := sInf (G '' Set.Icc 0 x)

/-- Ubhaya's best uniform antitone approximant of `G` on `[0, 1]`:
`M(G)(x) = (L(G)(x) + U(G)(x)) / 2`. -/
noncomputable def ubhayaMean (G : ℝ → ℝ) (x : ℝ) : ℝ := (ubhayaLower G x + ubhayaUpper G x) / 2

/-- Box-clamped Ubhaya mean of `G` into `[A, B]`:
`M_{A,B}(G)(x) = max (min (M(G)(x)) B) A`. -/
noncomputable def ubhayaBoxMean (A B : ℝ) (G : ℝ → ℝ) (x : ℝ) : ℝ :=
  max (min (ubhayaMean G x) B) A

theorem ubhayaUpper_def (G : ℝ → ℝ) : ubhayaUpper G = fun x ↦ sSup (G '' Set.Icc x 1) := by rfl

theorem ubhayaUpper_apply (G : ℝ → ℝ) (x : ℝ) :
    ubhayaUpper G x = sSup (G '' Set.Icc x 1) := by rfl

theorem ubhayaLower_def (G : ℝ → ℝ) : ubhayaLower G = fun x ↦ sInf (G '' Set.Icc 0 x) := by rfl

theorem ubhayaLower_apply (G : ℝ → ℝ) (x : ℝ) :
    ubhayaLower G x = sInf (G '' Set.Icc 0 x) := by rfl

theorem ubhayaMean_def (G : ℝ → ℝ) :
    ubhayaMean G = fun x ↦ (ubhayaLower G x + ubhayaUpper G x) / 2 := by rfl

@[grind =]
theorem ubhayaMean_apply (G : ℝ → ℝ) (x : ℝ) :
    ubhayaMean G x = (ubhayaLower G x + ubhayaUpper G x) / 2 := by rfl

theorem ubhayaBoxMean_def (A B : ℝ) (G : ℝ → ℝ) :
    ubhayaBoxMean A B G = fun x ↦ max (min (ubhayaMean G x) B) A := by rfl

@[grind =]
theorem ubhayaBoxMean_apply (A B : ℝ) (G : ℝ → ℝ) (x : ℝ) :
    ubhayaBoxMean A B G x = max (min (ubhayaMean G x) B) A := by rfl

private theorem Icc_inter_Iic_eq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Set.Icc (0 : ℝ) 1 ∩ Set.Iic x = Set.Icc 0 x := by
  ext y; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
  exact ⟨fun ⟨⟨h0, _⟩, hyx⟩ ↦ ⟨h0, hyx⟩, fun ⟨h0, hyx⟩ ↦ ⟨⟨h0, hyx.trans hx.2⟩, hyx⟩⟩

private theorem Icc_inter_Ici_eq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Set.Icc (0 : ℝ) 1 ∩ Set.Ici x = Set.Icc x 1 := by
  ext y; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]
  exact ⟨fun ⟨⟨_, h1⟩, hxy⟩ ↦ ⟨hxy, h1⟩, fun ⟨hxy, h1⟩ ↦ ⟨⟨hx.1.trans hxy, h1⟩, hxy⟩⟩

/-- Bridge on `[0, 1]`: `ubhayaTransformedLower L [0, 1] f x` equals `ubhayaLower (f - L·id) x`. -/
theorem ubhayaTransformedLower_Icc_eq_ubhayaLower (L : ℝ) (f : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ubhayaTransformedLower L (Set.Icc 0 1) f x = ubhayaLower (fun y ↦ f y - L * y) x := by
  rw [ubhayaTransformedLower_apply, ubhayaLower_apply, Icc_inter_Iic_eq hx]

/-- Bridge on `[0, 1]`: `ubhayaTransformedUpper L [0, 1] f x` equals `ubhayaUpper (f - L·id) x`. -/
theorem ubhayaTransformedUpper_Icc_eq_ubhayaUpper (L : ℝ) (f : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ubhayaTransformedUpper L (Set.Icc 0 1) f x = ubhayaUpper (fun y ↦ f y - L * y) x := by
  rw [ubhayaTransformedUpper_apply, ubhayaUpper_apply, Icc_inter_Ici_eq hx]

/-- Bridge on `[0, 1]`: `ubhayaTransformedAvg L [0, 1] f x` equals `ubhayaMean (f - L·id) x`. -/
theorem ubhayaTransformedAvg_Icc_eq_ubhayaMean (L : ℝ) (f : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ubhayaTransformedAvg L (Set.Icc 0 1) f x = ubhayaMean (fun y ↦ f y - L * y) x := by
  rw [ubhayaTransformedAvg_apply, ubhayaMean_apply,
    ubhayaTransformedLower_Icc_eq_ubhayaLower L f hx,
    ubhayaTransformedUpper_Icc_eq_ubhayaUpper L f hx]

end Definitions

/-! ### Bounds and antitonicity -/

section BoundsAndMonotonicity

private theorem bddAbove_Icc_right {G : ℝ → ℝ}
    (hG : BddAbove (G '' Set.Icc 0 1)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    BddAbove (G '' Set.Icc x 1) :=
  hG.mono (Set.image_mono (Set.Icc_subset_Icc_left hx.1))

private theorem bddBelow_Icc_left {G : ℝ → ℝ}
    (hG : BddBelow (G '' Set.Icc 0 1)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    BddBelow (G '' Set.Icc 0 x) :=
  hG.mono (Set.image_mono (Set.Icc_subset_Icc_right hx.2))

theorem ubhayaLower_le_apply {G : ℝ → ℝ} (hG : BddBelow (G '' Set.Icc 0 1))
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc 0 x) :
    ubhayaLower G x ≤ G y := csInf_le (bddBelow_Icc_left hG hx) ⟨y, hy, rfl⟩

theorem apply_le_ubhayaUpper {G : ℝ → ℝ} (hG : BddAbove (G '' Set.Icc 0 1))
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc x 1) :
    G y ≤ ubhayaUpper G x := le_csSup (bddAbove_Icc_right hG hx) ⟨y, hy, rfl⟩

theorem ubhayaLower_le_self {G : ℝ → ℝ} (hG : BddBelow (G '' Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : ubhayaLower G x ≤ G x :=
  ubhayaLower_le_apply hG hx ⟨hx.1, le_rfl⟩

theorem self_le_ubhayaUpper {G : ℝ → ℝ} (hG : BddAbove (G '' Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : G x ≤ ubhayaUpper G x :=
  apply_le_ubhayaUpper hG hx ⟨le_rfl, hx.2⟩

theorem ubhayaLower_le_ubhayaUpper {G : ℝ → ℝ}
    (hGl : BddBelow (G '' Set.Icc 0 1)) (hGu : BddAbove (G '' Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : ubhayaLower G x ≤ ubhayaUpper G x :=
  (ubhayaLower_le_self hGl hx).trans (self_le_ubhayaUpper hGu hx)

theorem ubhayaUpper_le_of_bddAbove {G : ℝ → ℝ} {M : ℝ}
    (hM : ∀ y ∈ Set.Icc (0 : ℝ) 1, G y ≤ M) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ubhayaUpper G x ≤ M := by
  have hne : (Set.Icc x (1 : ℝ)).Nonempty := ⟨x, le_rfl, hx.2⟩
  refine csSup_le (hne.image G) ?_
  rintro _ ⟨y, hy, rfl⟩; exact hM y ⟨hx.1.trans hy.1, hy.2⟩

theorem le_ubhayaLower_of_bddBelow {G : ℝ → ℝ} {m : ℝ}
    (hm : ∀ y ∈ Set.Icc (0 : ℝ) 1, m ≤ G y) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    m ≤ ubhayaLower G x := by
  have hne : (Set.Icc (0 : ℝ) x).Nonempty := ⟨x, hx.1, le_rfl⟩
  refine le_csInf (hne.image G) ?_
  rintro _ ⟨y, hy, rfl⟩; exact hm y ⟨hy.1, hy.2.trans hx.2⟩

theorem ubhayaBoxMean_mem_Icc {A B : ℝ} (hAB : A ≤ B) (G : ℝ → ℝ) (x : ℝ) :
    ubhayaBoxMean A B G x ∈ Set.Icc A B :=
  ⟨le_max_right _ _, max_le (min_le_right _ _) hAB⟩

theorem ubhayaMean_const (c : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ubhayaMean (fun _ ↦ c) x = c := by
  have h1 : ubhayaLower (fun _ ↦ c) x = c := by
    have hne : (Set.Icc (0 : ℝ) x).Nonempty := ⟨x, hx.1, le_rfl⟩
    rw [ubhayaLower_apply, hne.image_const, csInf_singleton]
  have h2 : ubhayaUpper (fun _ ↦ c) x = c := by
    have hne : (Set.Icc x (1 : ℝ)).Nonempty := ⟨x, le_rfl, hx.2⟩
    rw [ubhayaUpper_apply, hne.image_const, csSup_singleton]
  rw [ubhayaMean_apply, h1, h2]; ring

/-- `ubhayaUpper G` is antitone on `[0, 1]` whenever `G` is bounded above on `[0, 1]`. -/
theorem antitoneOn_ubhayaUpper {G : ℝ → ℝ} (hG : BddAbove (G '' Set.Icc 0 1)) :
    AntitoneOn (ubhayaUpper G) (Set.Icc 0 1) := by
  intro x₁ hx₁ x₂ hx₂ hle
  have hne : (Set.Icc x₂ (1 : ℝ)).Nonempty := ⟨x₂, le_rfl, hx₂.2⟩
  exact csSup_le_csSup (bddAbove_Icc_right hG hx₁) (hne.image G)
    (Set.image_mono (Set.Icc_subset_Icc_left hle))

/-- `ubhayaLower G` is antitone on `[0, 1]` whenever `G` is bounded below on `[0, 1]`. -/
theorem antitoneOn_ubhayaLower {G : ℝ → ℝ} (hG : BddBelow (G '' Set.Icc 0 1)) :
    AntitoneOn (ubhayaLower G) (Set.Icc 0 1) := by
  intro x₁ hx₁ x₂ hx₂ hle
  have hne : (Set.Icc (0 : ℝ) x₁).Nonempty := ⟨x₁, hx₁.1, le_rfl⟩
  exact csInf_le_csInf (bddBelow_Icc_left hG hx₂) (hne.image G)
    (Set.image_mono (Set.Icc_subset_Icc_right hle))

/-- `ubhayaMean G` is antitone on `[0, 1]` whenever `G` is bounded on `[0, 1]`. -/
theorem antitoneOn_ubhayaMean {G : ℝ → ℝ}
    (hGl : BddBelow (G '' Set.Icc 0 1)) (hGu : BddAbove (G '' Set.Icc 0 1)) :
    AntitoneOn (ubhayaMean G) (Set.Icc 0 1) := fun _ hx₁ _ hx₂ hle ↦ by
  simp only [ubhayaMean_apply]
  linarith [antitoneOn_ubhayaLower hGl hx₁ hx₂ hle, antitoneOn_ubhayaUpper hGu hx₁ hx₂ hle]

/-- `ubhayaBoxMean A B G` is antitone on `[0, 1]` whenever `G` is bounded on `[0, 1]`. -/
theorem antitoneOn_ubhayaBoxMean (A B : ℝ) {G : ℝ → ℝ}
    (hGl : BddBelow (G '' Set.Icc 0 1)) (hGu : BddAbove (G '' Set.Icc 0 1)) :
    AntitoneOn (ubhayaBoxMean A B G) (Set.Icc 0 1) := fun _ hx₁ _ hx₂ hle ↦
  max_le_max_right A (min_le_min_right B (antitoneOn_ubhayaMean hGl hGu hx₁ hx₂ hle))

end BoundsAndMonotonicity

/-! ### Best uniform antitone approximation -/

section BestAntitoneApproximation

private theorem bdd_envelopes_of_bdd {G : ℝ → ℝ}
    (hGl : BddBelow (G '' Set.Icc 0 1)) (hGu : BddAbove (G '' Set.Icc 0 1)) :
    ∃ m M : ℝ, (∀ x ∈ Set.Icc (0 : ℝ) 1, G x ∈ Set.Icc m M) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ubhayaLower G x ∈ Set.Icc m M) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ubhayaUpper G x ∈ Set.Icc m M) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ubhayaMean G x ∈ Set.Icc m M) := by
  rcases hGl with ⟨m, hm⟩; rcases hGu with ⟨M, hM⟩
  have hm' : ∀ x ∈ Set.Icc (0 : ℝ) 1, m ≤ G x := fun x hx ↦ hm ⟨x, hx, rfl⟩
  have hM' : ∀ x ∈ Set.Icc (0 : ℝ) 1, G x ≤ M := fun x hx ↦ hM ⟨x, hx, rfl⟩
  refine ⟨m, M, fun x hx ↦ ⟨hm' x hx, hM' x hx⟩,
    fun x hx ↦ ⟨le_ubhayaLower_of_bddBelow hm' hx,
      (ubhayaLower_le_self ⟨m, hm⟩ hx).trans (hM' x hx)⟩,
    fun x hx ↦ ⟨(hm' x hx).trans (self_le_ubhayaUpper ⟨M, hM⟩ hx),
      ubhayaUpper_le_of_bddAbove hM' hx⟩,
    fun x hx ↦ ?_⟩
  have h1 := le_ubhayaLower_of_bddBelow hm' hx
  have h2 := (ubhayaLower_le_self ⟨m, hm⟩ hx).trans (hM' x hx)
  have h3 := (hm' x hx).trans (self_le_ubhayaUpper ⟨M, hM⟩ hx)
  have h4 := ubhayaUpper_le_of_bddAbove hM' hx
  rw [ubhayaMean_apply]; exact ⟨by linarith, by linarith⟩

private theorem ubhaya_gap_le_two_mul {G h : ℝ → ℝ}
    (hGl : BddBelow (G '' Set.Icc 0 1)) (hGu : BddAbove (G '' Set.Icc 0 1))
    (hh_anti : AntitoneOn h (Set.Icc 0 1)) :
    Metric.uniformNormOn (Set.Icc 0 1) (fun x ↦ ubhayaUpper G x - ubhayaLower G x) ≤
      2 * Metric.uniformNormOn (Set.Icc 0 1) (fun x ↦ G x - h x) := by
  have hI : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num, by norm_num⟩
  rcases bdd_envelopes_of_bdd hGl hGu with ⟨m, M, hG_Icc, hL_Icc, hU_Icc, _⟩
  have hh_bdd : BddAbove ((fun x ↦ |h x|) '' Set.Icc 0 1) :=
    Metric.bddAbove_abs_image_of_mem_Icc fun x hx ↦
      ⟨hh_anti hx ⟨by norm_num, by norm_num⟩ hx.2, hh_anti ⟨by norm_num, by norm_num⟩ hx hx.1⟩
  have hGh_bdd := Metric.bddAbove_abs_sub_of_bdd
    (Metric.bddAbove_abs_image_of_mem_Icc hG_Icc) hh_bdd
  have hgap_bdd := Metric.bddAbove_abs_sub_of_bdd
    (Metric.bddAbove_abs_image_of_mem_Icc hU_Icc) (Metric.bddAbove_abs_image_of_mem_Icc hL_Icc)
  set E := Metric.uniformNormOn (Set.Icc 0 1) (fun y ↦ G y - h y)
  refine (Metric.uniformNormOn_le_iff hI hgap_bdd).mpr fun x hx ↦ ?_
  have hE : ∀ y ∈ Set.Icc (0 : ℝ) 1, |G y - h y| ≤ E :=
    fun y hy ↦ Metric.abs_le_uniformNormOn hGh_bdd hy
  have hne_r : (Set.Icc x (1 : ℝ)).Nonempty := ⟨x, le_rfl, hx.2⟩
  have hne_l : (Set.Icc (0 : ℝ) x).Nonempty := ⟨x, hx.1, le_rfl⟩
  have hU_le : ubhayaUpper G x ≤ h x + E := csSup_le (hne_r.image G) <| by
    rintro _ ⟨y, hy, rfl⟩
    have hyI : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.trans hy.1, hy.2⟩
    linarith [(abs_le.mp (hE y hyI)).2, hh_anti hx hyI hy.1]
  have hL_ge : h x - E ≤ ubhayaLower G x := le_csInf (hne_l.image G) <| by
    rintro _ ⟨y, hy, rfl⟩
    have hyI : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hx.2⟩
    linarith [(abs_le.mp (hE y hyI)).1, hh_anti hyI hx hy.2]
  rw [abs_of_nonneg (sub_nonneg.mpr (ubhayaLower_le_ubhayaUpper hGl hGu hx))]; linarith

/-- Exact half-gap formula for Ubhaya's antitone approximation error on `[0, 1]`:
`‖G - M(G)‖_{[0,1]} = ‖U(G) - L(G)‖_{[0,1]} / 2`. -/
theorem uniformNormOn_sub_ubhayaMean_eq {G : ℝ → ℝ}
    (hGl : BddBelow (G '' Set.Icc 0 1)) (hGu : BddAbove (G '' Set.Icc 0 1)) :
    Metric.uniformNormOn (Set.Icc 0 1) (fun x ↦ G x - ubhayaMean G x) =
      Metric.uniformNormOn (Set.Icc 0 1) (fun x ↦ ubhayaUpper G x - ubhayaLower G x) / 2 := by
  have hI : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num, by norm_num⟩
  rcases bdd_envelopes_of_bdd hGl hGu with ⟨m, M, hG_Icc, hL_Icc, hU_Icc, hM_Icc⟩
  have herr_bdd := Metric.bddAbove_abs_sub_of_bdd
    (Metric.bddAbove_abs_image_of_mem_Icc hG_Icc) (Metric.bddAbove_abs_image_of_mem_Icc hM_Icc)
  have hgap_bdd := Metric.bddAbove_abs_sub_of_bdd
    (Metric.bddAbove_abs_image_of_mem_Icc hU_Icc) (Metric.bddAbove_abs_image_of_mem_Icc hL_Icc)
  apply le_antisymm
  · refine (Metric.uniformNormOn_le_iff hI herr_bdd).mpr fun x hx ↦ ?_
    have hpt : |G x - ubhayaMean G x| ≤ (ubhayaUpper G x - ubhayaLower G x) / 2 := by
      rw [ubhayaMean_apply, abs_le]
      exact ⟨by linarith [ubhayaLower_le_self hGl hx], by linarith [self_le_ubhayaUpper hGu hx]⟩
    have hgap : ubhayaUpper G x - ubhayaLower G x ≤
        Metric.uniformNormOn (Set.Icc 0 1) (fun y ↦ ubhayaUpper G y - ubhayaLower G y) :=
      (le_abs_self _).trans (Metric.abs_le_uniformNormOn hgap_bdd hx)
    linarith
  · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    linarith [ubhaya_gap_le_two_mul hGl hGu (antitoneOn_ubhayaMean hGl hGu)]

/-- Best unconstrained antitone approximation theorem on `[0, 1]`: for any antitone function `h`
on `[0, 1]`, `‖G - M(G)‖_{[0,1]} ≤ ‖G - h‖_{[0,1]}`. -/
theorem uniformNormOn_sub_ubhayaMean_le {G h : ℝ → ℝ}
    (hGl : BddBelow (G '' Set.Icc 0 1)) (hGu : BddAbove (G '' Set.Icc 0 1))
    (hh_anti : AntitoneOn h (Set.Icc 0 1)) :
    Metric.uniformNormOn (Set.Icc 0 1) (fun x ↦ G x - ubhayaMean G x) ≤
      Metric.uniformNormOn (Set.Icc 0 1) (fun x ↦ G x - h x) := by
  rw [uniformNormOn_sub_ubhayaMean_eq hGl hGu, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith [ubhaya_gap_le_two_mul hGl hGu hh_anti]

/-- Best box-constrained antitone approximation theorem on `[0, 1]`: for any `A ≤ B` and any
antitone function `h` on `[0, 1]` taking values in `[A, B]`,
`‖G - M_{A,B}(G)‖_{[0,1]} ≤ ‖G - h‖_{[0,1]}`. -/
theorem uniformNormOn_sub_ubhayaBoxMean_le {A B : ℝ} {G h : ℝ → ℝ}
    (hAB : A ≤ B) (hGl : BddBelow (G '' Set.Icc 0 1)) (hGu : BddAbove (G '' Set.Icc 0 1))
    (hh_anti : AntitoneOn h (Set.Icc 0 1)) (hh_box : ∀ x ∈ Set.Icc (0 : ℝ) 1, h x ∈ Set.Icc A B) :
    Metric.uniformNormOn (Set.Icc 0 1) (fun x ↦ G x - ubhayaBoxMean A B G x) ≤
      Metric.uniformNormOn (Set.Icc 0 1) (fun x ↦ G x - h x) := by
  have hI : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num, by norm_num⟩
  rcases bdd_envelopes_of_bdd hGl hGu with ⟨m, M, hG_Icc, _, _, hM_Icc⟩
  have hG_bdd := Metric.bddAbove_abs_image_of_mem_Icc hG_Icc
  have hGbox_bdd := Metric.bddAbove_abs_sub_of_bdd hG_bdd
    (Metric.bddAbove_abs_image_of_mem_Icc fun x _ ↦ ubhayaBoxMean_mem_Icc hAB G x)
  have hGM_bdd := Metric.bddAbove_abs_sub_of_bdd hG_bdd
    (Metric.bddAbove_abs_image_of_mem_Icc hM_Icc)
  have hGh_bdd := Metric.bddAbove_abs_sub_of_bdd hG_bdd
    (Metric.bddAbove_abs_image_of_mem_Icc hh_box)
  have hbest := uniformNormOn_sub_ubhayaMean_le hGl hGu hh_anti
  refine (Metric.uniformNormOn_le_iff hI hGbox_bdd).mpr fun x hx ↦ ?_
  have hGM_le : |G x - ubhayaMean G x| ≤ Metric.uniformNormOn (Set.Icc 0 1) (fun y ↦ G y - h y) :=
    (Metric.abs_le_uniformNormOn hGM_bdd hx).trans hbest
  have hGh_le : |G x - h x| ≤ Metric.uniformNormOn (Set.Icc 0 1) (fun y ↦ G y - h y) :=
    Metric.abs_le_uniformNormOn hGh_bdd hx
  have hh_mem := hh_box x hx
  rw [ubhayaBoxMean_apply]
  by_cases hlt : ubhayaMean G x < A
  · rw [min_eq_left (hlt.le.trans hAB), max_eq_right hlt.le]
    rw [abs_le] at hGM_le hGh_le ⊢; exact ⟨by linarith [hh_mem.1], by linarith⟩
  · push Not at hlt
    by_cases hgt : B < ubhayaMean G x
    · rw [min_eq_right hgt.le, max_eq_left hAB]
      rw [abs_le] at hGM_le hGh_le ⊢; exact ⟨by linarith, by linarith [hh_mem.2]⟩
    · push Not at hgt; rw [min_eq_left hgt, max_eq_left hlt]; exact hGM_le

end BestAntitoneApproximation

/-! ### Continuity on `[0, 1]` -/

section Continuity

/-- If `G` is continuous on `[0, 1]`, then `ubhayaUpper G` is continuous on `[0, 1]`. -/
@[fun_prop]
theorem continuousOn_ubhayaUpper {G : ℝ → ℝ} (hG : ContinuousOn G (Set.Icc 0 1)) :
    ContinuousOn (ubhayaUpper G) (Set.Icc 0 1) := by
  have hGu : BddAbove (G '' Set.Icc 0 1) := (isCompact_Icc.image_of_continuousOn hG).bddAbove
  have huc : UniformContinuousOn G (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hG
  rw [_root_.Metric.continuousOn_iff]
  intro x hx ε hε
  rcases _root_.Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε) with ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ, hδ_pos, fun y hy hdist ↦ ?_⟩
  rw [_root_.Real.dist_eq] at hdist ⊢
  wlog hle : x ≤ y generalizing x y
  · rw [abs_sub_comm]; exact this y hy x hx (by rwa [abs_sub_comm]) (le_of_not_ge hle)
  have hdiff_nn : 0 ≤ ubhayaUpper G x - ubhayaUpper G y :=
    sub_nonneg.mpr (antitoneOn_ubhayaUpper hGu hx hy hle)
  rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
  have hne : (Set.Icc x (1 : ℝ)).Nonempty := ⟨x, le_rfl, hx.2⟩
  have hle_half : ubhayaUpper G x ≤ ubhayaUpper G y + ε / 2 := by
    refine csSup_le (hne.image G) ?_
    rintro _ ⟨t, ht, rfl⟩
    by_cases hyt : y ≤ t
    · have h1 : G t ≤ ubhayaUpper G y := apply_le_ubhayaUpper hGu hy ⟨hyt, ht.2⟩
      linarith
    · have hty : t ≤ y := le_of_not_ge hyt
      have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.trans ht.1, ht.2⟩
      have hty_dist : dist t y < δ := by
        rw [_root_.Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hty)]
        have hxy : y - x < δ := by rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
        linarith [ht.1]
      have hGt : |G t - G y| < ε / 2 := by
        simpa only [_root_.Real.dist_eq] using hδ t htI y hy hty_dist
      have hGy : G y ≤ ubhayaUpper G y := self_le_ubhayaUpper hGu hy
      linarith [(abs_le.mp hGt.le).2]
  linarith

/-- If `G` is continuous on `[0, 1]`, then `ubhayaLower G` is continuous on `[0, 1]`. -/
@[fun_prop]
theorem continuousOn_ubhayaLower {G : ℝ → ℝ} (hG : ContinuousOn G (Set.Icc 0 1)) :
    ContinuousOn (ubhayaLower G) (Set.Icc 0 1) := by
  have hGl : BddBelow (G '' Set.Icc 0 1) := (isCompact_Icc.image_of_continuousOn hG).bddBelow
  have huc : UniformContinuousOn G (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hG
  rw [_root_.Metric.continuousOn_iff]
  intro x hx ε hε
  rcases _root_.Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε) with ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ, hδ_pos, fun y hy hdist ↦ ?_⟩
  rw [_root_.Real.dist_eq] at hdist ⊢
  wlog hle : x ≤ y generalizing x y
  · rw [abs_sub_comm]; exact this y hy x hx (by rwa [abs_sub_comm]) (le_of_not_ge hle)
  have hdiff_nn : 0 ≤ ubhayaLower G x - ubhayaLower G y :=
    sub_nonneg.mpr (antitoneOn_ubhayaLower hGl hx hy hle)
  rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
  have hne : (Set.Icc (0 : ℝ) y).Nonempty := ⟨y, hy.1, le_rfl⟩
  have hge_half : ubhayaLower G x - ε / 2 ≤ ubhayaLower G y := by
    refine le_csInf (hne.image G) ?_
    rintro _ ⟨t, ht, rfl⟩
    by_cases htx : t ≤ x
    · have h1 : ubhayaLower G x ≤ G t := ubhayaLower_le_apply hGl hx ⟨ht.1, htx⟩
      linarith
    · have hxt : x ≤ t := le_of_not_ge htx
      have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hy.2⟩
      have htx_dist : dist t x < δ := by
        rw [_root_.Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxt)]
        have hxy : y - x < δ := by rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
        linarith [ht.2]
      have hGt : |G t - G x| < ε / 2 := by
        simpa only [_root_.Real.dist_eq] using hδ t htI x hx htx_dist
      have hGx : ubhayaLower G x ≤ G x := ubhayaLower_le_self hGl hx
      linarith [(abs_le.mp hGt.le).1]
  linarith

/-- If `G` is continuous on `[0, 1]`, then `ubhayaMean G` is continuous on `[0, 1]`. -/
@[fun_prop]
theorem continuousOn_ubhayaMean {G : ℝ → ℝ} (hG : ContinuousOn G (Set.Icc 0 1)) :
    ContinuousOn (ubhayaMean G) (Set.Icc 0 1) := by
  have hsum : ContinuousOn (fun x ↦ ubhayaLower G x + ubhayaUpper G x) (Set.Icc 0 1) :=
    ContinuousOn.add (continuousOn_ubhayaLower hG) (continuousOn_ubhayaUpper hG)
  have hmul : ContinuousOn (fun x ↦ (ubhayaLower G x + ubhayaUpper G x) * (2 : ℝ)⁻¹)
      (Set.Icc 0 1) := ContinuousOn.mul hsum continuousOn_const
  simpa only [ubhayaMean_def, div_eq_mul_inv] using hmul

/-- If `G` is continuous on `[0, 1]`, then `ubhayaBoxMean A B G` is continuous on `[0, 1]`. -/
@[fun_prop]
theorem continuousOn_ubhayaBoxMean (A B : ℝ) {G : ℝ → ℝ} (hG : ContinuousOn G (Set.Icc 0 1)) :
    ContinuousOn (ubhayaBoxMean A B G) (Set.Icc 0 1) :=
  ContinuousOn.sup (ContinuousOn.inf (continuousOn_ubhayaMean hG) continuousOn_const)
    continuousOn_const

end Continuity

/-! ### Perturbation stability -/

section PerturbationStability

/-- Uniform $1$-Lipschitz stability of `ubhayaUpper`:
`|U(G₁)(x) - U(G₂)(x)| ≤ ‖G₁ - G₂‖_{[0,1]}`. -/
theorem abs_ubhayaUpper_sub_le {G₁ G₂ : ℝ → ℝ}
    (h1 : BddAbove (G₁ '' Set.Icc 0 1)) (h2 : BddAbove (G₂ '' Set.Icc 0 1))
    (hdiff : BddAbove ((fun y ↦ |G₁ y - G₂ y|) '' Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |ubhayaUpper G₁ x - ubhayaUpper G₂ x| ≤
      Metric.uniformNormOn (Set.Icc 0 1) (fun y ↦ G₁ y - G₂ y) := by
  set D := Metric.uniformNormOn (Set.Icc 0 1) (fun y ↦ G₁ y - G₂ y)
  have hne : (Set.Icc x (1 : ℝ)).Nonempty := ⟨x, le_rfl, hx.2⟩
  have hle1 : ubhayaUpper G₁ x ≤ ubhayaUpper G₂ x + D := csSup_le (hne.image G₁) <| by
    rintro _ ⟨y, hy, rfl⟩
    have hyI : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.trans hy.1, hy.2⟩
    have hD : |G₁ y - G₂ y| ≤ D := Metric.abs_le_uniformNormOn hdiff hyI
    linarith [(abs_le.mp hD).2, apply_le_ubhayaUpper h2 hx hy]
  have hle2 : ubhayaUpper G₂ x ≤ ubhayaUpper G₁ x + D := csSup_le (hne.image G₂) <| by
    rintro _ ⟨y, hy, rfl⟩
    have hyI : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.trans hy.1, hy.2⟩
    have hD : |G₁ y - G₂ y| ≤ D := Metric.abs_le_uniformNormOn hdiff hyI
    linarith [(abs_le.mp hD).1, apply_le_ubhayaUpper h1 hx hy]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Uniform $1$-Lipschitz stability of `ubhayaLower`:
`|L(G₁)(x) - L(G₂)(x)| ≤ ‖G₁ - G₂‖_{[0,1]}`. -/
theorem abs_ubhayaLower_sub_le {G₁ G₂ : ℝ → ℝ}
    (h1 : BddBelow (G₁ '' Set.Icc 0 1)) (h2 : BddBelow (G₂ '' Set.Icc 0 1))
    (hdiff : BddAbove ((fun y ↦ |G₁ y - G₂ y|) '' Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |ubhayaLower G₁ x - ubhayaLower G₂ x| ≤
      Metric.uniformNormOn (Set.Icc 0 1) (fun y ↦ G₁ y - G₂ y) := by
  set D := Metric.uniformNormOn (Set.Icc 0 1) (fun y ↦ G₁ y - G₂ y)
  have hne : (Set.Icc (0 : ℝ) x).Nonempty := ⟨x, hx.1, le_rfl⟩
  have hge1 : ubhayaLower G₂ x - D ≤ ubhayaLower G₁ x := le_csInf (hne.image G₁) <| by
    rintro _ ⟨y, hy, rfl⟩
    have hyI : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hx.2⟩
    have hD : |G₁ y - G₂ y| ≤ D := Metric.abs_le_uniformNormOn hdiff hyI
    linarith [(abs_le.mp hD).1, ubhayaLower_le_apply h2 hx hy]
  have hge2 : ubhayaLower G₁ x - D ≤ ubhayaLower G₂ x := le_csInf (hne.image G₂) <| by
    rintro _ ⟨y, hy, rfl⟩
    have hyI : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hx.2⟩
    have hD : |G₁ y - G₂ y| ≤ D := Metric.abs_le_uniformNormOn hdiff hyI
    linarith [(abs_le.mp hD).2, ubhayaLower_le_apply h1 hx hy]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Uniform $1$-Lipschitz stability of `ubhayaMean`:
`|M(G₁)(x) - M(G₂)(x)| ≤ ‖G₁ - G₂‖_{[0,1]}`. -/
theorem abs_ubhayaMean_sub_le {G₁ G₂ : ℝ → ℝ}
    (h1l : BddBelow (G₁ '' Set.Icc 0 1)) (h1u : BddAbove (G₁ '' Set.Icc 0 1))
    (h2l : BddBelow (G₂ '' Set.Icc 0 1)) (h2u : BddAbove (G₂ '' Set.Icc 0 1))
    (hdiff : BddAbove ((fun y ↦ |G₁ y - G₂ y|) '' Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |ubhayaMean G₁ x - ubhayaMean G₂ x| ≤
      Metric.uniformNormOn (Set.Icc 0 1) (fun y ↦ G₁ y - G₂ y) := by
  have hl := abs_ubhayaLower_sub_le h1l h2l hdiff hx
  have hu := abs_ubhayaUpper_sub_le h1u h2u hdiff hx
  rw [ubhayaMean_apply, ubhayaMean_apply]
  rw [abs_le] at hl hu ⊢
  exact ⟨by linarith, by linarith⟩

/-- Uniform $1$-Lipschitz stability of `ubhayaBoxMean`:
`|M_{A,B}(G₁)(x) - M_{A,B}(G₂)(x)| ≤ ‖G₁ - G₂‖_{[0,1]}`. -/
theorem abs_ubhayaBoxMean_sub_le (A B : ℝ) {G₁ G₂ : ℝ → ℝ}
    (h1l : BddBelow (G₁ '' Set.Icc 0 1)) (h1u : BddAbove (G₁ '' Set.Icc 0 1))
    (h2l : BddBelow (G₂ '' Set.Icc 0 1)) (h2u : BddAbove (G₂ '' Set.Icc 0 1))
    (hdiff : BddAbove ((fun y ↦ |G₁ y - G₂ y|) '' Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |ubhayaBoxMean A B G₁ x - ubhayaBoxMean A B G₂ x| ≤
      Metric.uniformNormOn (Set.Icc 0 1) (fun y ↦ G₁ y - G₂ y) := by
  rw [ubhayaBoxMean_apply, ubhayaBoxMean_apply]
  have h1 : |max (min (ubhayaMean G₁ x) B) A - max (min (ubhayaMean G₂ x) B) A| ≤
      |min (ubhayaMean G₁ x) B - min (ubhayaMean G₂ x) B| := by
    simpa [sub_self, abs_zero] using
      abs_max_sub_max_le_max (min (ubhayaMean G₁ x) B) A (min (ubhayaMean G₂ x) B) A
  have h2 : |min (ubhayaMean G₁ x) B - min (ubhayaMean G₂ x) B| ≤
      |ubhayaMean G₁ x - ubhayaMean G₂ x| := by
    simpa [sub_self, abs_zero] using
      abs_min_sub_min_le_max (ubhayaMean G₁ x) B (ubhayaMean G₂ x) B
  exact (h1.trans h2).trans (abs_ubhayaMean_sub_le h1l h1u h2l h2u hdiff hx)

/-- Perturbation bound for the box-constrained Ubhaya approximation error:
`|‖G₁ - M_{A,B}(G₁)‖_{[0,1]} - ‖G₂ - M_{A,B}(G₂)‖_{[0,1]}| ≤ 2 · ‖G₁ - G₂‖_{[0,1]}`. -/
theorem abs_uniformNormOn_sub_ubhayaBoxMean_sub_le {A B : ℝ} (hAB : A ≤ B) {G₁ G₂ : ℝ → ℝ}
    (h1l : BddBelow (G₁ '' Set.Icc 0 1)) (h1u : BddAbove (G₁ '' Set.Icc 0 1))
    (h2l : BddBelow (G₂ '' Set.Icc 0 1)) (h2u : BddAbove (G₂ '' Set.Icc 0 1)) :
    |Metric.uniformNormOn (Set.Icc 0 1) (fun x ↦ G₁ x - ubhayaBoxMean A B G₁ x) -
        Metric.uniformNormOn (Set.Icc 0 1) (fun x ↦ G₂ x - ubhayaBoxMean A B G₂ x)| ≤
      2 * Metric.uniformNormOn (Set.Icc 0 1) (fun x ↦ G₁ x - G₂ x) := by
  have hI : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num, by norm_num⟩
  rcases bdd_envelopes_of_bdd h1l h1u with ⟨m₁, M₁, hG₁_Icc, _, _, _⟩
  rcases bdd_envelopes_of_bdd h2l h2u with ⟨m₂, M₂, hG₂_Icc, _, _, _⟩
  have hG₁_bdd := Metric.bddAbove_abs_image_of_mem_Icc hG₁_Icc
  have hG₂_bdd := Metric.bddAbove_abs_image_of_mem_Icc hG₂_Icc
  have hdiff := Metric.bddAbove_abs_sub_of_bdd hG₁_bdd hG₂_bdd
  have hbox₁_bdd : BddAbove ((fun x ↦ |ubhayaBoxMean A B G₁ x|) '' Set.Icc 0 1) :=
    Metric.bddAbove_abs_image_of_mem_Icc fun x _ ↦ ubhayaBoxMean_mem_Icc hAB G₁ x
  have hbox₂_bdd : BddAbove ((fun x ↦ |ubhayaBoxMean A B G₂ x|) '' Set.Icc 0 1) :=
    Metric.bddAbove_abs_image_of_mem_Icc fun x _ ↦ ubhayaBoxMean_mem_Icc hAB G₂ x
  have herr₁_bdd := Metric.bddAbove_abs_sub_of_bdd hG₁_bdd hbox₁_bdd
  have herr₂_bdd := Metric.bddAbove_abs_sub_of_bdd hG₂_bdd hbox₂_bdd
  have herr_diff := Metric.bddAbove_abs_sub_of_bdd herr₁_bdd herr₂_bdd
  refine (Metric.abs_uniformNormOn_sub_le hI herr₁_bdd herr₂_bdd).trans ?_
  refine (Metric.uniformNormOn_le_iff hI herr_diff).mpr fun x hx ↦ ?_
  have h1 : |G₁ x - G₂ x| ≤ Metric.uniformNormOn (Set.Icc 0 1) (fun y ↦ G₁ y - G₂ y) :=
    Metric.abs_le_uniformNormOn hdiff hx
  have h2 := abs_ubhayaBoxMean_sub_le A B h1l h1u h2l h2u hdiff hx
  have htri : |(G₁ x - ubhayaBoxMean A B G₁ x) - (G₂ x - ubhayaBoxMean A B G₂ x)| ≤
      |G₁ x - G₂ x| + |ubhayaBoxMean A B G₁ x - ubhayaBoxMean A B G₂ x| := by
    calc |(G₁ x - ubhayaBoxMean A B G₁ x) - (G₂ x - ubhayaBoxMean A B G₂ x)|
        = |(G₁ x - G₂ x) - (ubhayaBoxMean A B G₁ x - ubhayaBoxMean A B G₂ x)| := by ring_nf
      _ ≤ |G₁ x - G₂ x| + |ubhayaBoxMean A B G₁ x - ubhayaBoxMean A B G₂ x| := abs_sub _ _
  linarith

end PerturbationStability

/-! ### Closed-form profiles for monotone, antitone, and piecewise monotone/antitone functions -/

section PiecewiseProfiles

/-- If `G` is antitone on `[0, 1]`, then `ubhayaUpper G x = G x` on `[0, 1]`. -/
theorem ubhayaUpper_of_antitoneOn {G : ℝ → ℝ} (hG : AntitoneOn G (Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : ubhayaUpper G x = G x := by
  have hne : (Set.Icc x (1 : ℝ)).Nonempty := ⟨x, le_rfl, hx.2⟩
  have hbdd : BddAbove (G '' Set.Icc 0 1) :=
    ⟨G 0, by rintro _ ⟨y, hy, rfl⟩; exact hG ⟨by norm_num, by norm_num⟩ hy hy.1⟩
  refine le_antisymm (csSup_le (hne.image G) ?_) (self_le_ubhayaUpper hbdd hx)
  rintro _ ⟨y, hy, rfl⟩; exact hG hx ⟨hx.1.trans hy.1, hy.2⟩ hy.1

/-- If `G` is antitone on `[0, 1]`, then `ubhayaLower G x = G x` on `[0, 1]`. -/
theorem ubhayaLower_of_antitoneOn {G : ℝ → ℝ} (hG : AntitoneOn G (Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : ubhayaLower G x = G x := by
  have hne : (Set.Icc (0 : ℝ) x).Nonempty := ⟨x, hx.1, le_rfl⟩
  have hbdd : BddBelow (G '' Set.Icc 0 1) :=
    ⟨G 1, by rintro _ ⟨y, hy, rfl⟩; exact hG hy ⟨by norm_num, by norm_num⟩ hy.2⟩
  refine le_antisymm (ubhayaLower_le_self hbdd hx) (le_csInf (hne.image G) ?_)
  rintro _ ⟨y, hy, rfl⟩; exact hG ⟨hy.1, hy.2.trans hx.2⟩ hx hy.2

/-- If `G` is antitone on `[0, 1]`, then `ubhayaMean G x = G x` on `[0, 1]`. -/
theorem ubhayaMean_of_antitoneOn {G : ℝ → ℝ} (hG : AntitoneOn G (Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : ubhayaMean G x = G x := by
  rw [ubhayaMean_apply, ubhayaLower_of_antitoneOn hG hx, ubhayaUpper_of_antitoneOn hG hx]; ring

/-- If `G` is monotone on `[0, 1]`, then `ubhayaUpper G x = G 1` on `[0, 1]`. -/
theorem ubhayaUpper_of_monotoneOn {G : ℝ → ℝ} (hG : MonotoneOn G (Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : ubhayaUpper G x = G 1 := by
  have hne : (Set.Icc x (1 : ℝ)).Nonempty := ⟨x, le_rfl, hx.2⟩
  have hbdd : BddAbove (G '' Set.Icc 0 1) :=
    ⟨G 1, by rintro _ ⟨y, hy, rfl⟩; exact hG hy ⟨by norm_num, by norm_num⟩ hy.2⟩
  refine le_antisymm (csSup_le (hne.image G) ?_) (apply_le_ubhayaUpper hbdd hx ⟨hx.2, le_rfl⟩)
  rintro _ ⟨y, hy, rfl⟩; exact hG ⟨hx.1.trans hy.1, hy.2⟩ ⟨by norm_num, by norm_num⟩ hy.2

/-- If `G` is monotone on `[0, 1]`, then `ubhayaLower G x = G 0` on `[0, 1]`. -/
theorem ubhayaLower_of_monotoneOn {G : ℝ → ℝ} (hG : MonotoneOn G (Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : ubhayaLower G x = G 0 := by
  have hne : (Set.Icc (0 : ℝ) x).Nonempty := ⟨x, hx.1, le_rfl⟩
  have hbdd : BddBelow (G '' Set.Icc 0 1) :=
    ⟨G 0, by rintro _ ⟨y, hy, rfl⟩; exact hG ⟨by norm_num, by norm_num⟩ hy hy.1⟩
  refine le_antisymm (ubhayaLower_le_apply hbdd hx ⟨le_rfl, hx.1⟩) (le_csInf (hne.image G) ?_)
  rintro _ ⟨y, hy, rfl⟩; exact hG ⟨by norm_num, by norm_num⟩ ⟨hy.1, hy.2.trans hx.2⟩ hy.1

/-- If `G` is monotone on `[0, 1]`, then `ubhayaMean G x = (G 0 + G 1) / 2` on `[0, 1]`. -/
theorem ubhayaMean_of_monotoneOn {G : ℝ → ℝ} (hG : MonotoneOn G (Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : ubhayaMean G x = (G 0 + G 1) / 2 := by
  rw [ubhayaMean_apply, ubhayaLower_of_monotoneOn hG hx, ubhayaUpper_of_monotoneOn hG hx]

/-- Unimodal upper profile: if `G` is monotone on `[0, t₀]` and antitone on `[t₀, 1]`, then
`ubhayaUpper G x = G (max x t₀)` for all `x ∈ [0, 1]`. -/
theorem ubhayaUpper_of_monotoneOn_antitoneOn {G : ℝ → ℝ} {t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1)
    (h1 : MonotoneOn G (Set.Icc 0 t₀)) (h2 : AntitoneOn G (Set.Icc t₀ 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : ubhayaUpper G x = G (max x t₀) := by
  have hne : (Set.Icc x (1 : ℝ)).Nonempty := ⟨x, le_rfl, hx.2⟩
  have hbdd : BddAbove (G '' Set.Icc 0 1) := ⟨G t₀, by
    rintro _ ⟨y, hy, rfl⟩
    rcases le_total y t₀ with hyt | hty
    · exact h1 ⟨hy.1, hyt⟩ ⟨ht₀.1, le_rfl⟩ hyt
    · exact h2 ⟨le_rfl, ht₀.2⟩ ⟨hty, hy.2⟩ hty⟩
  apply le_antisymm
  · refine csSup_le (hne.image G) ?_
    rintro _ ⟨y, hy, rfl⟩
    by_cases hxt : x ≤ t₀
    · rw [max_eq_right hxt]
      rcases le_total y t₀ with hyt | hty
      · exact h1 ⟨hx.1.trans hy.1, hyt⟩ ⟨ht₀.1, le_rfl⟩ hyt
      · exact h2 ⟨le_rfl, ht₀.2⟩ ⟨hty, hy.2⟩ hty
    · have htx : t₀ ≤ x := le_of_not_ge hxt
      rw [max_eq_left htx]
      exact h2 ⟨htx, hx.2⟩ ⟨htx.trans hy.1, hy.2⟩ hy.1
  · exact apply_le_ubhayaUpper hbdd hx ⟨le_max_left x t₀, max_le hx.2 ht₀.2⟩

/-- Unimodal lower profile: if `G` is monotone on `[0, t₀]` and antitone on `[t₀, 1]`, then
`ubhayaLower G x = min (G 0) (G x)` for all `x ∈ [0, 1]`. -/
theorem ubhayaLower_of_monotoneOn_antitoneOn {G : ℝ → ℝ} {t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1)
    (h1 : MonotoneOn G (Set.Icc 0 t₀)) (h2 : AntitoneOn G (Set.Icc t₀ 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : ubhayaLower G x = min (G 0) (G x) := by
  have hne : (Set.Icc (0 : ℝ) x).Nonempty := ⟨x, hx.1, le_rfl⟩
  have hbdd : BddBelow (G '' Set.Icc 0 1) := ⟨min (G 0) (G 1), by
    rintro _ ⟨y, hy, rfl⟩
    rcases le_total y t₀ with hyt | hty
    · exact (min_le_left _ _).trans (h1 ⟨le_rfl, ht₀.1⟩ ⟨hy.1, hyt⟩ hy.1)
    · exact (min_le_right _ _).trans (h2 ⟨hty, hy.2⟩ ⟨ht₀.2, le_rfl⟩ hy.2)⟩
  apply le_antisymm
  · exact le_min (ubhayaLower_le_apply hbdd hx ⟨le_rfl, hx.1⟩) (ubhayaLower_le_self hbdd hx)
  · refine le_csInf (hne.image G) ?_
    rintro _ ⟨y, hy, rfl⟩
    rcases le_total y t₀ with hyt | hty
    · exact (min_le_left _ _).trans (h1 ⟨le_rfl, ht₀.1⟩ ⟨hy.1, hyt⟩ hy.1)
    · exact (min_le_right _ _).trans (h2 ⟨hty, hy.2.trans hx.2⟩ ⟨hty.trans hy.2, hx.2⟩ hy.2)

/-- 3-piece monotone–antitone–monotone upper profile: if `0 ≤ a ≤ b ≤ 1` and `G` is monotone on
`[0, a]`, antitone on `[a, b]`, and monotone on `[b, 1]`, then for `x ∈ [0, 1]`,
`ubhayaUpper G x = max (G (max x a)) (G 1)` for `x ≤ b` and `G 1` for `b ≤ x`. -/
theorem ubhayaUpper_of_mono_anti_mono {G : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (h1 : MonotoneOn G (Set.Icc 0 a)) (h2 : AntitoneOn G (Set.Icc a b))
    (h3 : MonotoneOn G (Set.Icc b 1)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ubhayaUpper G x = if x ≤ b then max (G (max x a)) (G 1) else G 1 := by
  have hne : (Set.Icc x (1 : ℝ)).Nonempty := ⟨x, le_rfl, hx.2⟩
  have hbdd : BddAbove (G '' Set.Icc 0 1) := ⟨max (G a) (G 1), by
    rintro _ ⟨y, hy, rfl⟩
    rcases le_total y a with hya | hay
    · exact (h1 ⟨hy.1, hya⟩ ⟨ha, le_rfl⟩ hya).trans (le_max_left _ _)
    · rcases le_total y b with hyb | hby
      · exact (h2 ⟨le_rfl, hab⟩ ⟨hay, hyb⟩ hay).trans (le_max_left _ _)
      · exact (h3 ⟨hby, hy.2⟩ ⟨hb, le_rfl⟩ hy.2).trans (le_max_right _ _)⟩
  split_ifs with hxb
  · apply le_antisymm
    · refine csSup_le (hne.image G) ?_
      rintro _ ⟨y, hy, rfl⟩
      rcases le_total y b with hyb | hby
      · by_cases hxa : x ≤ a
        · rw [max_eq_right hxa]
          rcases le_total y a with hya | hay
          · exact (h1 ⟨hx.1.trans hy.1, hya⟩ ⟨ha, le_rfl⟩ hya).trans (le_max_left _ _)
          · exact (h2 ⟨le_rfl, hab⟩ ⟨hay, hyb⟩ hay).trans (le_max_left _ _)
        · have hax : a ≤ x := le_of_not_ge hxa
          rw [max_eq_left hax]
          exact (h2 ⟨hax, hxb⟩ ⟨hax.trans hy.1, hyb⟩ hy.1).trans (le_max_left _ _)
      · exact (h3 ⟨hby, hy.2⟩ ⟨hb, le_rfl⟩ hy.2).trans (le_max_right _ _)
    · exact max_le
        (apply_le_ubhayaUpper hbdd hx ⟨le_max_left x a, (max_le hxb hab).trans hb⟩)
        (apply_le_ubhayaUpper hbdd hx ⟨hx.2, le_rfl⟩)
  · have hbx : b ≤ x := le_of_not_ge hxb
    apply le_antisymm
    · refine csSup_le (hne.image G) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact h3 ⟨hbx.trans hy.1, hy.2⟩ ⟨hb, le_rfl⟩ hy.2
    · exact apply_le_ubhayaUpper hbdd hx ⟨hx.2, le_rfl⟩

/-- 3-piece monotone–antitone–monotone lower profile: if `0 ≤ a ≤ b ≤ 1` and `G` is monotone on
`[0, a]`, antitone on `[a, b]`, and monotone on `[b, 1]`, then for `x ∈ [0, 1]`,
`ubhayaLower G x = G 0` for `x ≤ a` and `min (G 0) (G (min x b))` for `a ≤ x`. -/
theorem ubhayaLower_of_mono_anti_mono {G : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (h1 : MonotoneOn G (Set.Icc 0 a)) (h2 : AntitoneOn G (Set.Icc a b))
    (h3 : MonotoneOn G (Set.Icc b 1)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ubhayaLower G x = if x ≤ a then G 0 else min (G 0) (G (min x b)) := by
  have hne : (Set.Icc (0 : ℝ) x).Nonempty := ⟨x, hx.1, le_rfl⟩
  have hbdd : BddBelow (G '' Set.Icc 0 1) := ⟨min (G 0) (G b), by
    rintro _ ⟨y, hy, rfl⟩
    rcases le_total y a with hya | hay
    · exact (min_le_left _ _).trans (h1 ⟨le_rfl, ha⟩ ⟨hy.1, hya⟩ hy.1)
    · rcases le_total y b with hyb | hby
      · exact (min_le_right _ _).trans (h2 ⟨hay, hyb⟩ ⟨hab, le_rfl⟩ hyb)
      · exact (min_le_right _ _).trans (h3 ⟨le_rfl, hb⟩ ⟨hby, hy.2⟩ hby)⟩
  split_ifs with hxa
  · apply le_antisymm
    · exact ubhayaLower_le_apply hbdd hx ⟨le_rfl, hx.1⟩
    · refine le_csInf (hne.image G) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact h1 ⟨le_rfl, ha⟩ ⟨hy.1, hy.2.trans hxa⟩ hy.1
  · have hax : a ≤ x := le_of_not_ge hxa
    apply le_antisymm
    · exact le_min (ubhayaLower_le_apply hbdd hx ⟨le_rfl, hx.1⟩)
        (ubhayaLower_le_apply hbdd hx ⟨le_min hx.1 (ha.trans hab), min_le_left x b⟩)
    · refine le_csInf (hne.image G) ?_
      rintro _ ⟨y, hy, rfl⟩
      rcases le_total y a with hya | hay
      · exact (min_le_left _ _).trans (h1 ⟨le_rfl, ha⟩ ⟨hy.1, hya⟩ hy.1)
      · rcases le_total y b with hyb | hby
        · exact (min_le_right _ _).trans
            (h2 ⟨hay, hyb⟩ ⟨le_min hax hab, min_le_right x b⟩ (le_min hy.2 hyb))
        · have hbx : b ≤ x := hby.trans hy.2
          rw [min_eq_right hbx]
          exact (min_le_right _ _).trans (h3 ⟨le_rfl, hb⟩ ⟨hby, hy.2.trans hx.2⟩ hby)

/-- 3-piece antitone–monotone–antitone upper profile: if `0 ≤ a ≤ b ≤ 1` and `G` is antitone on
`[0, a]`, monotone on `[a, b]`, and antitone on `[b, 1]`, then for `x ∈ [0, 1]`,
`ubhayaUpper G x = max (G x) (G b)` for `x ≤ b` and `G x` for `b ≤ x`. -/
theorem ubhayaUpper_of_anti_mono_anti {G : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (h1 : AntitoneOn G (Set.Icc 0 a)) (h2 : MonotoneOn G (Set.Icc a b))
    (h3 : AntitoneOn G (Set.Icc b 1)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ubhayaUpper G x = if x ≤ b then max (G x) (G b) else G x := by
  have hne : (Set.Icc x (1 : ℝ)).Nonempty := ⟨x, le_rfl, hx.2⟩
  have hbdd : BddAbove (G '' Set.Icc 0 1) := ⟨max (G 0) (G b), by
    rintro _ ⟨y, hy, rfl⟩
    rcases le_total y a with hya | hay
    · exact (h1 ⟨le_rfl, ha⟩ ⟨hy.1, hya⟩ hy.1).trans (le_max_left _ _)
    · rcases le_total y b with hyb | hby
      · exact (h2 ⟨hay, hyb⟩ ⟨hab, le_rfl⟩ hyb).trans (le_max_right _ _)
      · exact (h3 ⟨le_rfl, hb⟩ ⟨hby, hy.2⟩ hby).trans (le_max_right _ _)⟩
  split_ifs with hxb
  · apply le_antisymm
    · refine csSup_le (hne.image G) ?_
      rintro _ ⟨y, hy, rfl⟩
      rcases le_total y a with hya | hay
      · exact (h1 ⟨hx.1, hy.1.trans hya⟩ ⟨hx.1.trans hy.1, hya⟩ hy.1).trans (le_max_left _ _)
      · rcases le_total y b with hyb | hby
        · exact (h2 ⟨hay, hyb⟩ ⟨hab, le_rfl⟩ hyb).trans (le_max_right _ _)
        · exact (h3 ⟨le_rfl, hb⟩ ⟨hby, hy.2⟩ hby).trans (le_max_right _ _)
    · exact max_le (self_le_ubhayaUpper hbdd hx) (apply_le_ubhayaUpper hbdd hx ⟨hxb, hb⟩)
  · have hbx : b ≤ x := le_of_not_ge hxb
    apply le_antisymm
    · refine csSup_le (hne.image G) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact h3 ⟨hbx, hx.2⟩ ⟨hbx.trans hy.1, hy.2⟩ hy.1
    · exact self_le_ubhayaUpper hbdd hx

/-- 3-piece antitone–monotone–antitone lower profile: if `0 ≤ a ≤ b ≤ 1` and `G` is antitone on
`[0, a]`, monotone on `[a, b]`, and antitone on `[b, 1]`, then for `x ∈ [0, 1]`,
`ubhayaLower G x = G x` for `x ≤ a`, and `min (G a) (G x)` for `a ≤ x`. -/
theorem ubhayaLower_of_anti_mono_anti {G : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (h1 : AntitoneOn G (Set.Icc 0 a)) (h2 : MonotoneOn G (Set.Icc a b))
    (h3 : AntitoneOn G (Set.Icc b 1)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ubhayaLower G x = if x ≤ a then G x else min (G a) (G x) := by
  have hne : (Set.Icc (0 : ℝ) x).Nonempty := ⟨x, hx.1, le_rfl⟩
  have hbdd : BddBelow (G '' Set.Icc 0 1) := ⟨min (G a) (G 1), by
    rintro _ ⟨y, hy, rfl⟩
    rcases le_total y a with hya | hay
    · exact (min_le_left _ _).trans (h1 ⟨hy.1, hya⟩ ⟨ha, le_rfl⟩ hya)
    · rcases le_total y b with hyb | hby
      · exact (min_le_left _ _).trans (h2 ⟨le_rfl, hab⟩ ⟨hay, hyb⟩ hay)
      · exact (min_le_right _ _).trans (h3 ⟨hby, hy.2⟩ ⟨hb, le_rfl⟩ hy.2)⟩
  split_ifs with hxa
  · apply le_antisymm
    · exact ubhayaLower_le_self hbdd hx
    · refine le_csInf (hne.image G) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact h1 ⟨hy.1, hy.2.trans hxa⟩ ⟨hx.1, hxa⟩ hy.2
  · have hax : a ≤ x := le_of_not_ge hxa
    apply le_antisymm
    · exact le_min (ubhayaLower_le_apply hbdd hx ⟨ha, hax⟩) (ubhayaLower_le_self hbdd hx)
    · refine le_csInf (hne.image G) ?_
      rintro _ ⟨y, hy, rfl⟩
      rcases le_total y a with hya | hay
      · exact (min_le_left _ _).trans (h1 ⟨hy.1, hya⟩ ⟨ha, le_rfl⟩ hya)
      · rcases le_total y b with hyb | hby
        · exact (min_le_left _ _).trans (h2 ⟨le_rfl, hab⟩ ⟨hay, hyb⟩ hay)
        · exact (min_le_right _ _).trans (h3 ⟨hby, hy.2.trans hx.2⟩ ⟨hby.trans hy.2, hx.2⟩ hy.2)

end PiecewiseProfiles

/-! ### Internal witnesses on `ℝ` -/

section Witnesses

/-- Internal positive witness on `ℝ`: the identity function on `[0, 1]` has constant Ubhaya
mean `1 / 2` and approximation error `1 / 2`. -/
private theorem exists_ubhayaMean_eq_half_real :
    ∃ G : ℝ → ℝ, (∀ x ∈ Set.Icc (0 : ℝ) 1, ubhayaMean G x = 1 / 2) ∧
      Metric.uniformNormOn (Set.Icc 0 1) (fun x ↦ G x - ubhayaMean G x) = 1 / 2 := by
  have hmono : MonotoneOn (id : ℝ → ℝ) (Set.Icc 0 1) := fun _ _ _ _ h ↦ h
  have hI : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num, by norm_num⟩
  have hmean : ∀ x ∈ Set.Icc (0 : ℝ) 1, ubhayaMean id x = 1 / 2 := fun x hx ↦ by
    rw [ubhayaMean_of_monotoneOn hmono hx]; norm_num
  have hbdd : BddAbove ((fun x ↦ |id x - ubhayaMean id x|) '' Set.Icc 0 1) :=
    ⟨1 / 2, by rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [hmean x hx, id_eq, abs_le]
               exact ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  refine ⟨id, hmean, le_antisymm ?_ ?_⟩
  · refine (Metric.uniformNormOn_le_iff hI hbdd).mpr fun x hx ↦ ?_
    rw [hmean x hx, id_eq, abs_le]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · have h0 := Metric.abs_le_uniformNormOn hbdd (x := (0 : ℝ)) ⟨by norm_num, by norm_num⟩
    rw [hmean 0 ⟨by norm_num, by norm_num⟩, id_eq] at h0; norm_num at h0; exact h0

/-- Internal negative witness on `ℝ`: the identity function on `[0, 1]` is not antitone. -/
private theorem exists_not_antitoneOn_Icc_real :
    ∃ G : ℝ → ℝ, ¬ AntitoneOn G (Set.Icc 0 1) := by
  refine ⟨id, fun h ↦ ?_⟩
  have hle := h (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
    ⟨by norm_num, by norm_num⟩ (by norm_num : (0 : ℝ) ≤ 1)
  norm_num at hle

end Witnesses

end Real

end PaperLib
