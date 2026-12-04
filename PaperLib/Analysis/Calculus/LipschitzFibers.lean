/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Order.Interval.Set.Union
import TauCeti.Analysis.ConstantSpeed

/-!
# Finite Fibers of Bounded-Variation and Lipschitz Functions

Wells' 1975 finite-fiber theorem for continuous curves of bounded variation and locally or globally
Lipschitz functions on real intervals, together with illustrative examples and boundary cases.

If `γ : ℝ → X` is continuous on `[a, b]` and has bounded variation on `[a, b]`, then along
uniform partitions of `[a, b]` into `n + 1` intervals, the Borel measurable subarc-counting
functions `N n y = ∑ i ∈ Finset.range (n + 1), (γ '' Icc (u n i) (u n (i + 1))).indicator 1 y`
satisfy `((Icc a b ∩ γ ⁻¹' {y}).encard : ℝ≥0∞) ≤ liminf (fun n ↦ N n y) atTop` everywhere, and
Fatou's lemma bounds the `μH[1]`-integral of this measurable `liminf` by
`eVariationOn γ (Icc a b) < ⊤`.
Hence `μH[1]`-almost every fiber `Icc a b ∩ γ ⁻¹' {y}` is finite. Specializing via
`MeasureTheory.hausdorffMeasure_real` and compactness yields Lebesgue almost-everywhere finite
fibers for `LipschitzOnWith` and `LocallyLipschitzOn` maps on compact intervals, and simultaneously
for all compact initial segments `[a, s]` when `g` is locally Lipschitz on `[a, ∞)`.

## Main declarations

* `ContinuousOn.ae_finite_preimage_singleton_of_boundedVariationOn`,
  `ContinuousOn.ae_finite_preimage_singleton_uIcc_of_boundedVariationOn`,
  `ContinuousOn.ae_finite_preimage_singleton_volume_of_boundedVariationOn`,
  `ContinuousOn.ae_forall_Icc_finite_preimage_singleton_of_locallyBoundedVariationOn`:
  Wells' finite-fiber theorem for continuous bounded-variation curves (`μH[1]` and `volume`).
* `LipschitzOnWith.ae_finite_preimage_singleton_hausdorff`,
  `LipschitzOnWith.ae_finite_preimage_singleton`,
  `LipschitzOnWith.ae_finite_preimage_singleton_uIcc`,
  `LipschitzOnWith.ae_finite_preimage_singleton_of_isBounded`,
  `LipschitzWith.ae_finite_preimage_singleton_Icc`,
  `LipschitzWith.ae_finite_preimage_singleton_subtype_of_isBounded`,
  `LipschitzWith.ae_forall_Icc_finite_preimage_singleton`:
  almost-everywhere finite fibers for Lipschitz maps on bounded sets, bounded intervals, and all
  compact intervals.
* `LocallyLipschitzOn.ae_finite_preimage_singleton_Icc_hausdorff`,
  `LocallyLipschitzOn.ae_finite_preimage_singleton_Icc`,
  `LocallyLipschitzOn.ae_finite_preimage_singleton_uIcc`,
  `LocallyLipschitzOn.ae_forall_Icc_finite_preimage_singleton_hausdorff`,
  `LocallyLipschitzOn.ae_forall_Icc_finite_preimage_singleton`,
  `LocallyLipschitz.ae_forall_Icc_finite_preimage_singleton`:
  almost-everywhere finite fibers for locally Lipschitz maps on compact intervals and half-lines.
* `ae_finite_preimage_singleton_sq_Icc`,
  `infinite_preimage_sin_Ici_of_mem_Ioo`,
  `not_ae_finite_preimage_sin_Ici`,
  `continuousOn_zero_mul_sin_inv`,
  `infinite_preimage_zero_mul_sin_inv`,
  `not_boundedVariationOn_zero_mul_sin_inv`:
  examples illustrating bounded-domain hypotheses (`Real.sin` on `[0, ∞)`) and the damped
  topologist's sine function on `[0, 1]` (continuous, infinite fiber at `0`, not of bounded
  variation).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Continuous curves of bounded variation -/

namespace ContinuousOn

section FiniteFibers

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {γ : ℝ → X} {a b : ℝ}

omit [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem card_le_sum_indicator_image_Icc {n : ℕ} {u : ℕ → ℝ} (hu : Monotone u) {δ : ℝ}
    (hmesh : ∀ i, u (i + 1) - u i ≤ δ) {y : X} {F : Finset ℝ}
    (hF : (F : Set ℝ) ⊆ Icc (u 0) (u (n + 1)) ∩ γ ⁻¹' {y})
    (hsep : ∀ s ∈ F, ∀ t ∈ F, s ≠ t → δ < |s - t|) :
    (F.card : ℝ≥0∞) ≤
      ∑ i ∈ Finset.range (n + 1), (γ '' Icc (u i) (u (i + 1))).indicator 1 y := by
  classical
  have hcov (t : ℝ) (ht : t ∈ Icc (u 0) (u (n + 1))) :
      ∃ i < n + 1, t ∈ Icc (u i) (u (i + 1)) := by
    rcases ht.1.eq_or_lt with rfl | h
    · exact ⟨0, n.succ_pos, le_rfl, hu (Nat.zero_le 1)⟩
    · obtain ⟨i, hi, hti⟩ := mem_iUnion₂.mp (Ioc_subset_biUnion_Ioc (n + 1) u ⟨h, ht.2⟩)
      exact ⟨i, Finset.mem_range.mp hi, Ioc_subset_Icc_self hti⟩
  choose! idx hidx hmem using hcov
  calc
    (F.card : ℝ≥0∞) ≤
        ((Finset.range (n + 1)).filter fun i ↦ y ∈ γ '' Icc (u i) (u (i + 1))).card := by
      refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn idx (fun t ht ↦ ?_) ?_)
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (hidx t (hF ht).1), t, hmem t (hF ht).1, (hF ht).2⟩
      · intro s hs t ht hst
        by_contra hne
        have hs' := hmem s (hF hs).1
        have ht' := hmem t (hF ht).1
        rw [hst] at hs'
        refine (hsep s hs t ht hne).not_ge ((abs_sub_le_iff.mpr ⟨?_, ?_⟩).trans (hmesh (idx t)))
        · linarith [hs'.2, ht'.1]
        · linarith [hs'.1, ht'.2]
    _ = _ := by simp [Set.indicator_apply, Finset.sum_boole]

omit [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem encard_le_liminf_sum_indicator_image_Icc {u : ℕ → ℕ → ℝ}
    (hu : ∀ n, Monotone (u n)) (hu0 : ∀ n, u n 0 = a) (hun : ∀ n, u n (n + 1) = b)
    {δ : ℕ → ℝ} (hmesh : ∀ n i, u n (i + 1) - u n i ≤ δ n) (hδ : Tendsto δ atTop (𝓝 0))
    (y : X) :
    ((Icc a b ∩ γ ⁻¹' {y}).encard : ℝ≥0∞) ≤ liminf (fun n ↦
      ∑ i ∈ Finset.range (n + 1), (γ '' Icc (u n i) (u n (i + 1))).indicator 1 y) atTop := by
  have hfin (F : Finset ℝ) (hF : (F : Set ℝ) ⊆ Icc a b ∩ γ ⁻¹' {y}) : (F.card : ℝ≥0∞) ≤
      liminf (fun n ↦ ∑ i ∈ Finset.range (n + 1),
        (γ '' Icc (u n i) (u n (i + 1))).indicator 1 y) atTop := by
    have hsep : ∀ᶠ n in atTop, ∀ s ∈ F, ∀ t ∈ F, s ≠ t → δ n < |s - t| := by
      simp only [Finset.eventually_all]
      intro s _ t _
      by_cases hst : s = t
      · exact .of_forall fun _ h ↦ absurd hst h
      · exact (hδ.eventually (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr hst)))).mono
          fun _ h _ ↦ h
    refine le_liminf_of_le (by isBoundedDefault) (hsep.mono fun n hn ↦ ?_)
    exact card_le_sum_indicator_image_Icc (hu n) (hmesh n) (by rwa [hu0, hun]) hn
  rcases (Icc a b ∩ γ ⁻¹' {y}).finite_or_infinite with hS | hS
  · simpa [hS.encard_eq_coe_toFinset_card] using hfin hS.toFinset (by simp)
  · rw [hS.encard_eq, ENat.toENNReal_top, top_le_iff]
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_ge (r : ℝ)
    obtain ⟨F, hF, rfl⟩ := hS.exists_subset_card_eq k
    exact le_trans (by exact_mod_cast hk) (hfin F hF)

private theorem lintegral_sum_indicator_image_Icc_le {n : ℕ} {u : ℕ → ℝ} (hu : Monotone u)
    (hK : ∀ i < n, MeasurableSet (γ '' Icc (u i) (u (i + 1)))) :
    ∫⁻ y, ∑ i ∈ Finset.range n, (γ '' Icc (u i) (u (i + 1))).indicator 1 y ∂μH[1] ≤
      eVariationOn γ (Icc (u 0) (u n)) := by
  have hK' (i : ℕ) (hi : i ∈ Finset.range n) := hK i (Finset.mem_range.mp hi)
  calc
    _ = ∑ i ∈ Finset.range n, μH[1] (γ '' Icc (u i) (u (i + 1))) := by
      rw [lintegral_finsetSum _ fun i hi ↦ measurable_one.indicator (hK' i hi)]
      exact Finset.sum_congr rfl fun i hi ↦ lintegral_indicator_one (hK' i hi)
    _ ≤ ∑ i ∈ Finset.range n, eVariationOn γ (Icc (u i) (u (i + 1))) :=
      Finset.sum_le_sum fun i _ ↦ eVariationOn.hausdorffMeasure_image_le γ _
    _ = _ := eVariationOn.sum' γ hu

/-- **Wells' finite-fiber theorem** for continuous curves of bounded variation: if `γ : ℝ → X`
is continuous on `[a, b]` and has bounded variation on `[a, b]`, then for `μH[1]`-almost every
`y : X`, the preimage `Icc a b ∩ γ ⁻¹' {y}` is finite. -/
theorem ae_finite_preimage_singleton_of_boundedVariationOn (hγ : ContinuousOn γ (Icc a b))
    (hbv : BoundedVariationOn γ (Icc a b)) :
    ∀ᵐ y ∂μH[1], (Icc a b ∩ γ ⁻¹' {y}).Finite := by
  rcases lt_or_ge b a with hab | hab
  · exact Eventually.of_forall fun y ↦ by simp [Icc_eq_empty_of_lt hab]
  let δ (n : ℕ) : ℝ := (b - a) / (n + 1 : ℕ)
  let u (n i : ℕ) : ℝ := a + i * δ n
  have hu (n : ℕ) : Monotone (u n) :=
    (Nat.mono_cast.mul_const (div_nonneg (sub_nonneg.mpr hab) (n + 1).cast_nonneg)).const_add a
  have hu0 (n : ℕ) : u n 0 = a := by simp [u]
  have hun (n : ℕ) : u n (n + 1) = b := by simp only [u, δ]; field_simp; ring
  have hmesh (n i : ℕ) : u n (i + 1) - u n i ≤ δ n := by simp only [u]; push_cast; linarith
  have hδ : Tendsto δ atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (b - a)).comp (tendsto_add_atTop_nat 1)
  have hK (n i : ℕ) (hi : i < n + 1) : MeasurableSet (γ '' Icc (u n i) (u n (i + 1))) :=
    (isCompact_Icc.image_of_continuousOn (hγ.mono (Icc_subset_Icc
      ((hu0 n).symm.le.trans (hu n i.zero_le)) ((hu n hi).trans (hun n).le)))).measurableSet
  let N (n : ℕ) (y : X) : ℝ≥0∞ :=
    ∑ i ∈ Finset.range (n + 1), (γ '' Icc (u n i) (u n (i + 1))).indicator 1 y
  have hN (n : ℕ) : Measurable (N n) :=
    Finset.measurable_sum _ fun i hi ↦ measurable_one.indicator (hK n i (Finset.mem_range.mp hi))
  have hlim_lt_top : ∫⁻ y, liminf (N · y) atTop ∂μH[1] < ⊤ := by
    calc
      ∫⁻ y, liminf (N · y) atTop ∂μH[1]
        ≤ liminf (fun n ↦ ∫⁻ y, N n y ∂μH[1]) atTop := lintegral_liminf_le hN
      _ ≤ eVariationOn γ (Icc a b) := liminf_le_of_frequently_le' <| .of_forall fun n ↦ by
          simpa only [hu0, hun] using lintegral_sum_indicator_image_Icc_le (hu n) (hK n)
      _ < ⊤ := hbv.lt_top
  filter_upwards [ae_lt_top (Measurable.liminf hN) hlim_lt_top.ne] with y hy
  have hcard : ((Icc a b ∩ γ ⁻¹' {y}).encard : ℝ≥0∞) < ⊤ :=
    (encard_le_liminf_sum_indicator_image_Icc hu hu0 hun hmesh hδ y).trans_lt hy
  rw [← Set.encard_lt_top_iff, lt_top_iff_ne_top]
  intro htop
  rw [htop, ENat.toENNReal_top] at hcard
  exact (lt_irrefl (⊤ : ℝ≥0∞)) hcard

/-- Unordered-interval version of `ContinuousOn.ae_finite_preimage_singleton_of_boundedVariationOn`:
if `γ : ℝ → X` is continuous and has bounded variation on `uIcc a b`, then `μH[1]`-almost every
fiber `uIcc a b ∩ γ ⁻¹' {y}` is finite. -/
theorem ae_finite_preimage_singleton_uIcc_of_boundedVariationOn (hγ : ContinuousOn γ (uIcc a b))
    (hbv : BoundedVariationOn γ (uIcc a b)) :
    ∀ᵐ y ∂μH[1], (uIcc a b ∩ γ ⁻¹' {y}).Finite := by
  rw [uIcc] at hγ hbv ⊢
  exact hγ.ae_finite_preimage_singleton_of_boundedVariationOn hbv

/-- Continuous curves on `[a, ∞)` with locally bounded variation have finite fibers on every
initial segment `[a, s]` simultaneously, for `μH[1]`-almost every target point. -/
theorem ae_forall_Icc_finite_preimage_singleton_of_locallyBoundedVariationOn
    {a : ℝ} (hγ : ContinuousOn γ (Ici a)) (hbv : LocallyBoundedVariationOn γ (Ici a)) :
    ∀ᵐ y ∂μH[1], ∀ s ≥ a, (Icc a s ∩ γ ⁻¹' {y}).Finite := by
  have hstep (n : ℕ) : ∀ᵐ y ∂μH[1], (Icc a (a + n) ∩ γ ⁻¹' {y}).Finite := by
    have hsub : Icc a (a + n) ⊆ Ici a := Icc_subset_Ici_self
    have hbv_n : BoundedVariationOn γ (Icc a (a + n)) := by
      have hloc := hbv a (a + n) self_mem_Ici (le_add_of_nonneg_right n.cast_nonneg)
      rwa [inter_eq_right.mpr hsub] at hloc
    exact (hγ.mono hsub).ae_finite_preimage_singleton_of_boundedVariationOn hbv_n
  filter_upwards [ae_all_iff.mpr hstep] with y hy s hs
  obtain ⟨n, hn⟩ := exists_nat_ge (s - a)
  have hsub : Icc a s ∩ γ ⁻¹' {y} ⊆ Icc a (a + n) ∩ γ ⁻¹' {y} :=
    inter_subset_inter_left _ (Icc_subset_Icc_right (by linarith))
  exact (hy n).subset hsub

end FiniteFibers

/-- Real-valued Lebesgue-measure version of
`ContinuousOn.ae_finite_preimage_singleton_of_boundedVariationOn`: if `f : ℝ → ℝ` is continuous and
has bounded variation on `[a, b]`, then for Lebesgue-almost every `r : ℝ`, `Icc a b ∩ f ⁻¹' {r}`
is finite. -/
theorem ae_finite_preimage_singleton_volume_of_boundedVariationOn {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hbv : BoundedVariationOn f (Icc a b)) :
    ∀ᵐ r ∂volume, (Icc a b ∩ f ⁻¹' {r}).Finite := by
  rw [← MeasureTheory.hausdorffMeasure_real]
  exact hf.ae_finite_preimage_singleton_of_boundedVariationOn hbv

end ContinuousOn

/-! ### 2. Lipschitz and locally Lipschitz functions -/

namespace LipschitzOnWith

/-- If `g : ℝ → X` is Lipschitz on `[a, b]`, then for `μH[1]`-almost every `y : X`, the fiber
`Icc a b ∩ g ⁻¹' {y}` is finite. -/
theorem ae_finite_preimage_singleton_hausdorff {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {g : ℝ → X} {K : ℝ≥0} {a b : ℝ} (hg : LipschitzOnWith K g (Icc a b)) :
    ∀ᵐ y ∂μH[1], (Icc a b ∩ g ⁻¹' {y}).Finite :=
  hg.continuousOn.ae_finite_preimage_singleton_of_boundedVariationOn
    (hg.comp_boundedVariationOn (mapsTo_id _) (BoundedVariationOn.id_Icc a b))

/-- If `g : ℝ → ℝ` is Lipschitz on `[a, b]`, then for Lebesgue-almost every `r : ℝ`, the fiber
`Icc a b ∩ g ⁻¹' {r}` is finite. -/
theorem ae_finite_preimage_singleton {g : ℝ → ℝ} {K : ℝ≥0} {a b : ℝ}
    (hg : LipschitzOnWith K g (Icc a b)) :
    ∀ᵐ r ∂volume, (Icc a b ∩ g ⁻¹' {r}).Finite := by
  rw [← MeasureTheory.hausdorffMeasure_real]
  exact hg.ae_finite_preimage_singleton_hausdorff

/-- Unordered-interval version of `LipschitzOnWith.ae_finite_preimage_singleton`: if
`g : ℝ → ℝ` is Lipschitz on `uIcc a b`, then for Lebesgue-almost every `r : ℝ`, the fiber
`uIcc a b ∩ g ⁻¹' {r}` is finite. -/
theorem ae_finite_preimage_singleton_uIcc {g : ℝ → ℝ} {K : ℝ≥0} {a b : ℝ}
    (hg : LipschitzOnWith K g (uIcc a b)) :
    ∀ᵐ r ∂volume, (uIcc a b ∩ g ⁻¹' {r}).Finite := by
  rw [uIcc] at hg ⊢
  exact hg.ae_finite_preimage_singleton

/-- If `s ⊆ ℝ` is any bounded set (for instance, any bounded open, half-open, or closed interval)
and `g : ℝ → ℝ` is Lipschitz on `s`, then for Lebesgue-almost every `r : ℝ`, the fiber
`s ∩ g ⁻¹' {r}` is finite. -/
theorem ae_finite_preimage_singleton_of_isBounded {s : Set ℝ} {g : ℝ → ℝ} {K : ℝ≥0}
    (hs : Bornology.IsBounded s) (hg : LipschitzOnWith K g s) :
    ∀ᵐ r ∂volume, (s ∩ g ⁻¹' {r}).Finite := by
  obtain ⟨G, hG_lip, hEq⟩ := hg.extend_real
  obtain ⟨R, hR⟩ := hs.subset_closedBall 0
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hR
  filter_upwards [(hG_lip.lipschitzOnWith (s := Icc (-R) R)).ae_finite_preimage_singleton] with r hr
  refine hr.subset fun t ⟨ht_s, ht_r⟩ ↦ ⟨hR ht_s, ?_⟩
  simp only [mem_preimage, mem_singleton_iff] at ht_r ⊢
  rw [← hEq ht_s, ht_r]

end LipschitzOnWith

namespace LipschitzWith

/-- A globally Lipschitz function `g : ℝ → ℝ` has finite fibers on any fixed closed interval
`[a, b]` for Lebesgue-almost every target value `r : ℝ`. -/
theorem ae_finite_preimage_singleton_Icc {g : ℝ → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) (a b : ℝ) :
    ∀ᵐ r ∂volume, (Icc a b ∩ g ⁻¹' {r}).Finite :=
  (hg.lipschitzOnWith (s := Icc a b)).ae_finite_preimage_singleton

/-- If `s ⊆ ℝ` is any bounded set and `g : s → ℝ` is a Lipschitz function on the subtype `s`,
then for Lebesgue-almost every `r : ℝ`, the fiber `g ⁻¹' {r}` is finite. -/
theorem ae_finite_preimage_singleton_subtype_of_isBounded {s : Set ℝ} {g : s → ℝ} {K : ℝ≥0}
    (hs : Bornology.IsBounded s) (hg : LipschitzWith K g) :
    ∀ᵐ r ∂volume, (g ⁻¹' {r}).Finite := by
  classical
  let g_ext : ℝ → ℝ := fun t ↦ if ht : t ∈ s then g ⟨t, ht⟩ else 0
  have hlip_ext : LipschitzOnWith K g_ext s := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    simp only [g_ext, hx, hy, ↓reduceDIte]
    exact hg.dist_le_mul ⟨x, hx⟩ ⟨y, hy⟩
  filter_upwards [hlip_ext.ae_finite_preimage_singleton_of_isBounded hs] with r hr
  refine (hr.preimage Subtype.val_injective.injOn).subset fun x hx ↦ ?_
  simpa only [mem_preimage, mem_inter_iff, Subtype.coe_prop, true_and, mem_singleton_iff,
    g_ext, ↓reduceDIte] using hx

end LipschitzWith

namespace LocallyLipschitzOn

/-- If `g : ℝ → X` is locally Lipschitz on `[a, b]`, then for `μH[1]`-almost every `y : X`,
the fiber `Icc a b ∩ g ⁻¹' {y}` is finite. -/
theorem ae_finite_preimage_singleton_Icc_hausdorff {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {g : ℝ → X} {a b : ℝ} (hg : LocallyLipschitzOn (Icc a b) g) :
    ∀ᵐ y ∂μH[1], (Icc a b ∩ g ⁻¹' {y}).Finite := by
  obtain ⟨K, hK⟩ := hg.exists_lipschitzOnWith_of_compact isCompact_Icc
  exact hK.ae_finite_preimage_singleton_hausdorff

/-- If `g : ℝ → ℝ` is locally Lipschitz on `[a, b]`, then for Lebesgue-almost every `r : ℝ`,
the fiber `Icc a b ∩ g ⁻¹' {r}` is finite. -/
theorem ae_finite_preimage_singleton_Icc {g : ℝ → ℝ} {a b : ℝ}
    (hg : LocallyLipschitzOn (Icc a b) g) :
    ∀ᵐ r ∂volume, (Icc a b ∩ g ⁻¹' {r}).Finite := by
  rw [← MeasureTheory.hausdorffMeasure_real]
  exact hg.ae_finite_preimage_singleton_Icc_hausdorff

/-- Unordered-interval version of `LocallyLipschitzOn.ae_finite_preimage_singleton_Icc`. -/
theorem ae_finite_preimage_singleton_uIcc {g : ℝ → ℝ} {a b : ℝ}
    (hg : LocallyLipschitzOn (uIcc a b) g) :
    ∀ᵐ r ∂volume, (uIcc a b ∩ g ⁻¹' {r}).Finite := by
  rw [uIcc] at hg ⊢
  exact hg.ae_finite_preimage_singleton_Icc

/-- If `g : ℝ → X` is locally Lipschitz on `[a, ∞)`, then for `μH[1]`-almost every `y : X`,
every compact initial fiber `Icc a s ∩ g ⁻¹' {y}` (`s ≥ a`) is simultaneously finite. -/
theorem ae_forall_Icc_finite_preimage_singleton_hausdorff {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {g : ℝ → X} {a : ℝ} (hg : LocallyLipschitzOn (Ici a) g) :
    ∀ᵐ y ∂μH[1], ∀ s ≥ a, (Icc a s ∩ g ⁻¹' {y}).Finite := by
  have hstep (n : ℕ) : ∀ᵐ y ∂μH[1], (Icc a (a + n) ∩ g ⁻¹' {y}).Finite :=
    (hg.mono Icc_subset_Ici_self).ae_finite_preimage_singleton_Icc_hausdorff
  filter_upwards [ae_all_iff.mpr hstep] with y hy s _
  obtain ⟨n, hn⟩ := exists_nat_ge (s - a)
  exact (hy n).subset (inter_subset_inter_left _ (Icc_subset_Icc_right (by linarith)))

/-- If `g : ℝ → ℝ` is locally Lipschitz on `[a, ∞)`, then for Lebesgue-almost every `r : ℝ`,
every compact initial fiber `Icc a s ∩ g ⁻¹' {r}` (`s ≥ a`) is simultaneously finite. -/
theorem ae_forall_Icc_finite_preimage_singleton {g : ℝ → ℝ} {a : ℝ}
    (hg : LocallyLipschitzOn (Ici a) g) :
    ∀ᵐ r ∂volume, ∀ s ≥ a, (Icc a s ∩ g ⁻¹' {r}).Finite := by
  rw [← MeasureTheory.hausdorffMeasure_real]
  exact hg.ae_forall_Icc_finite_preimage_singleton_hausdorff

end LocallyLipschitzOn

namespace LocallyLipschitz

/-- A locally Lipschitz function `g : ℝ → ℝ` has finite fibers on every bounded interval
`Icc a b` simultaneously, for Lebesgue-almost every target value `r : ℝ`. -/
theorem ae_forall_Icc_finite_preimage_singleton {g : ℝ → ℝ} (hg : LocallyLipschitz g) :
    ∀ᵐ r ∂volume, ∀ a b : ℝ, (Icc a b ∩ g ⁻¹' {r}).Finite := by
  have hstep (n : ℕ) : ∀ᵐ r ∂volume, (Icc (-(n : ℝ)) n ∩ g ⁻¹' {r}).Finite :=
    (hg.locallyLipschitzOn (s := Icc (-(n : ℝ)) n)).ae_finite_preimage_singleton_Icc
  filter_upwards [ae_all_iff.mpr hstep] with r hr a b
  obtain ⟨n, hn⟩ := exists_nat_ge (max |a| |b|)
  have ha : -(n : ℝ) ≤ a := by
    have := (le_max_left |a| |b|).trans hn
    linarith [abs_le.mp this]
  have hb : b ≤ n := by
    have := (le_max_right |a| |b|).trans hn
    exact (abs_le.mp this).2
  exact (hr n).subset (inter_subset_inter_left _ (Icc_subset_Icc ha hb))

end LocallyLipschitz

/-- A globally Lipschitz function `g : ℝ → ℝ` has finite fibers on every bounded interval
`Icc a b` simultaneously, for Lebesgue-almost every target value `r : ℝ`. -/
theorem LipschitzWith.ae_forall_Icc_finite_preimage_singleton {g : ℝ → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) :
    ∀ᵐ r ∂volume, ∀ a b : ℝ, (Icc a b ∩ g ⁻¹' {r}).Finite :=
  hg.locallyLipschitz.ae_forall_Icc_finite_preimage_singleton

/-! ### 3. Examples and boundary cases -/

section Examples

/-- Example: the quadratic map `t ↦ t ^ 2` is `2`-Lipschitz on `[0, 1]` and hence has finite
fibers on `[0, 1]` for Lebesgue-almost every `r : ℝ`. -/
theorem ae_finite_preimage_singleton_sq_Icc :
    ∀ᵐ r ∂volume, (Icc (0 : ℝ) 1 ∩ (fun t : ℝ ↦ t ^ 2) ⁻¹' {r}).Finite := by
  have hlip : LipschitzOnWith 2 (fun t : ℝ ↦ t ^ 2) (Icc (0 : ℝ) 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    simp only [Real.dist_eq, NNReal.coe_ofNat]
    have hfac : |x ^ 2 - y ^ 2| = |x + y| * |x - y| := by
      rw [show x ^ 2 - y ^ 2 = (x + y) * (x - y) by ring, abs_mul]
    have hsum : |x + y| ≤ 2 := by
      rw [abs_of_nonneg (by linarith [hx.1, hy.1])]
      linarith [hx.2, hy.2]
    rw [hfac]
    exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
  exact hlip.ae_finite_preimage_singleton

/-- Sharpness of the compact-interval hypothesis: for every `r ∈ (-1, 1)`, the half-line fiber
`Ici 0 ∩ Real.sin ⁻¹' {r}` is infinite, even though `Real.sin` is globally `1`-Lipschitz. -/
theorem infinite_preimage_sin_Ici_of_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    (Ici (0 : ℝ) ∩ Real.sin ⁻¹' {r}).Infinite := by
  let x : ℕ → ℝ := fun n ↦ Real.arcsin r + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi)
  have hmono : StrictMono x := by
    intro m n hmn
    dsimp only [x]
    gcongr
  refine Set.infinite_of_injective_forall_mem hmono.injective fun n ↦ ⟨?_, ?_⟩
  · have harc : -(Real.pi / 2) ≤ Real.arcsin r := (Real.arcsin_mem_Icc r).1
    have hpi : Real.pi / 2 ≤ ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
      nlinarith [Real.pi_pos]
    simp only [x, mem_Ici]
    exact le_trans (by linarith) (add_le_add harc hpi)
  · simp only [x, mem_preimage, mem_singleton_iff]
    rw [Real.sin_periodic.nat_mul (n + 1) (Real.arcsin r), Real.sin_arcsin hr.1.le hr.2.le]

/-- Counterexample showing that boundedness of the domain cannot be dropped: `Real.sin` is
`1`-Lipschitz on `ℝ`, `Ioo (-1) 1` has positive Lebesgue measure, and the fiber
`Ici 0 ∩ Real.sin ⁻¹' {r}` is infinite on all of `Ioo (-1) 1`. -/
theorem not_ae_finite_preimage_sin_Ici :
    LipschitzWith 1 Real.sin ∧
      0 < volume (Ioo (-1 : ℝ) 1) ∧
      ¬ ∀ᵐ r ∂volume, (Ici (0 : ℝ) ∩ Real.sin ⁻¹' {r}).Finite := by
  refine ⟨Real.lipschitzWith_sin, ?_, fun hae ↦ ?_⟩
  · rw [Real.volume_Ioo]
    norm_num
  · have hsub : Ioo (-1 : ℝ) 1 ⊆ {r : ℝ | ¬ (Ici (0 : ℝ) ∩ Real.sin ⁻¹' {r}).Finite} :=
      fun r hr hfin ↦ (infinite_preimage_sin_Ici_of_mem_Ioo hr) hfin
    have hzero : volume (Ioo (-1 : ℝ) 1) = 0 :=
      measure_mono_null hsub (ae_iff.mp hae)
    rw [Real.volume_Ioo] at hzero
    norm_num at hzero

/-- The damped topologist's sine function `t ↦ if t = 0 then 0 else t * Real.sin t⁻¹` is
continuous on `[0, 1]` (indeed everywhere on `ℝ`). -/
theorem continuousOn_zero_mul_sin_inv :
    ContinuousOn (fun t : ℝ ↦ if t = 0 then 0 else t * Real.sin t⁻¹) (Icc 0 1) := by
  refine Continuous.continuousOn ?_
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    simp only [ContinuousAt, ↓reduceIte]
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun s ↦ ?_)
      (by simpa using continuous_abs.tendsto (0 : ℝ))
    by_cases hs : s = 0
    · simp [hs]
    · simp only [hs, ↓reduceIte, sub_zero, Real.norm_eq_abs, abs_mul]
      simpa using mul_le_of_le_one_right (abs_nonneg s) (Real.abs_sin_le_one s⁻¹)
  · have hcont : ContinuousAt (fun s : ℝ ↦ s * Real.sin s⁻¹) t :=
      continuousAt_id.mul (Real.continuous_sin.continuousAt.comp (continuousAt_inv₀ ht))
    refine hcont.congr ?_
    filter_upwards [isOpen_ne.mem_nhds ht] with s hs
    simp [hs]

/-- The continuous function `t ↦ if t = 0 then 0 else t * Real.sin t⁻¹` on `[0, 1]` has an
infinite fiber at `0` (so almost-everywhere finite fibers cannot in general be strengthened to
everywhere finite fibers on a compact interval). -/
theorem infinite_preimage_zero_mul_sin_inv :
    (Icc (0 : ℝ) 1 ∩
      (fun t : ℝ ↦ if t = 0 then 0 else t * Real.sin t⁻¹) ⁻¹' {0}).Infinite := by
  let t : ℕ → ℝ := fun n ↦ (((n + 1 : ℕ) : ℝ) * Real.pi)⁻¹
  have hanti : StrictAnti t := by
    intro m n hmn
    dsimp only [t]
    have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) * Real.pi := by positivity
    refine inv_strictAnti₀ hpos ?_
    gcongr
  refine Set.infinite_of_injective_forall_mem hanti.injective fun n ↦ ⟨⟨?_, ?_⟩, ?_⟩
  · positivity
  · have hge : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * Real.pi := by
      have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
      nlinarith [Real.two_le_pi]
    exact inv_le_one_of_one_le₀ hge
  · have hne : t n ≠ 0 := by positivity
    simp only [mem_preimage, mem_singleton_iff, hne, ↓reduceIte, mul_eq_zero]
    right
    simpa [t, Nat.cast_add, Nat.cast_one] using Real.sin_nat_mul_pi (n + 1)

/-- The damped topologist's sine function `t ↦ if t = 0 then 0 else t * Real.sin t⁻¹` fails to
have bounded variation on `[0, 1]`. -/
theorem not_boundedVariationOn_zero_mul_sin_inv :
    ¬ BoundedVariationOn (fun t : ℝ ↦ if t = 0 then 0 else t * Real.sin t⁻¹) (Icc 0 1) := by
  let f : ℝ → ℝ := fun t ↦ if t = 0 then 0 else t * Real.sin t⁻¹
  intro hbv
  have hsum_bound : ∀ N : ℕ,
      (∑ j ∈ Finset.range N, (3 * Real.pi)⁻¹ * (1 / ((j + 1 : ℕ) : ℝ))) ≤
        (eVariationOn f (Icc 0 1)).toReal := by
    intro N
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    let u (i : ℕ) : ℝ :=
      if i ≤ N then ((2 * ((N - i : ℕ) : ℝ) + 1) * Real.pi)⁻¹ else Real.pi⁻¹
    have hu_mono : Monotone u := by
      intro i j hij
      dsimp only [u]
      split_ifs with hi hj hj
      · have hpos : (0 : ℝ) < (2 * ((N - j : ℕ) : ℝ) + 1) * Real.pi := by positivity
        refine (inv_le_inv₀ (by positivity) hpos).mpr ?_
        gcongr
      · have hpos : (0 : ℝ) < Real.pi := Real.pi_pos
        refine (inv_le_inv₀ (by positivity) hpos).mpr ?_
        nlinarith [Real.pi_pos]
      · omega
      · exact le_rfl
    have hu0 : 0 ≤ u 0 := by dsimp only [u]; split_ifs <;> positivity
    have huN : u N ≤ 1 := by
      dsimp only [u]
      simp only [le_refl, ↓reduceIte, Nat.sub_self, Nat.cast_zero, mul_zero, zero_add, one_mul]
      exact inv_le_one_of_one_le₀ (one_le_two.trans Real.two_le_pi)
    have hvar_sub :
        (∑ i ∈ Finset.range N, ((2 * ((N - i : ℕ) : ℝ) + 1) * Real.pi)⁻¹) ≤
          (eVariationOn f (Icc (u 0) (u N))).toReal := by
      have hterm (i : ℕ) (hi : i < N) :
          ENNReal.ofReal ((2 * ((N - i : ℕ) : ℝ) + 1) * Real.pi)⁻¹ ≤
            eVariationOn f (Icc (u i) (u (i + 1))) := by
        let k : ℕ := N - i
        have hk : 1 ≤ k := by omega
        let s : ℝ := ((2 * (k : ℝ) - 1 / 2) * Real.pi)⁻¹
        have hs_pos : 0 < s := by
          have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
          have hden : 0 < (2 * (k : ℝ) - 1 / 2) * Real.pi := by nlinarith [Real.pi_pos]
          exact inv_pos.mpr hden
        have hui : u i = ((2 * (k : ℝ) + 1) * Real.pi)⁻¹ := by
          simp [u, k, hi.le]
        have hui1 : u (i + 1) = ((2 * ((k - 1 : ℕ) : ℝ) + 1) * Real.pi)⁻¹ := by
          have hsub : N - (i + 1) = k - 1 := by omega
          simp [u, hi, hsub]
        have hs_mem : s ∈ Icc (u i) (u (i + 1)) := by
          rw [hui, hui1]
          have hsub_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
          rw [hsub_eq]
          have hden1 : 0 < (2 * (k : ℝ) - 1 / 2) * Real.pi := by
            have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
            nlinarith [Real.pi_pos]
          have hden2 : 0 < (2 * ((k : ℝ) - 1) + 1) * Real.pi := by
            have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
            nlinarith [Real.pi_pos]
          constructor
          · exact (inv_le_inv₀ (by positivity) hden1).mpr (by nlinarith [Real.pi_pos])
          · exact (inv_le_inv₀ hden1 hden2).mpr (by nlinarith [Real.pi_pos])
        have hui_mem : u i ∈ Icc (u i) (u (i + 1)) := left_mem_Icc.mpr (hu_mono i.le_succ)
        have hfs : f s = -s := by
          have hs_ne : s ≠ 0 := hs_pos.ne'
          have hsin : Real.sin s⁻¹ = -1 := by
            have hinv : s⁻¹ = -(Real.pi / 2) + ((k : ℤ) : ℝ) * (2 * Real.pi) := by
              dsimp only [s]
              rw [inv_inv]
              push_cast
              ring
            rw [hinv, Real.sin_add_int_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
          simp [f, hs_ne, hsin]
        have hfui : f (u i) = 0 := by
          have hui_ne : u i ≠ 0 := by rw [hui]; positivity
          have hsin : Real.sin (u i)⁻¹ = 0 := by
            rw [hui, inv_inv]
            simpa [Nat.cast_add, Nat.cast_mul] using Real.sin_nat_mul_pi (2 * k + 1)
          simp [f, hui_ne, hsin]
        have hdist : ((2 * (k : ℝ) + 1) * Real.pi)⁻¹ ≤ dist (f s) (f (u i)) := by
          rw [hfs, hfui, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hs_pos]
          exact (inv_le_inv₀ (by positivity) (by
            have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
            nlinarith [Real.pi_pos])).mpr (by nlinarith [Real.pi_pos])
        have hed := (eVariationOn.edist_le f hs_mem hui_mem).trans_eq' (edist_dist (f s) (f (u i)))
        exact (ENNReal.ofReal_le_ofReal hdist).trans hed
      have hsum_enn :
          (∑ i ∈ Finset.range N, ENNReal.ofReal ((2 * ((N - i : ℕ) : ℝ) + 1) * Real.pi)⁻¹) ≤
            eVariationOn f (Icc (u 0) (u N)) := by
        rw [← eVariationOn.sum' f hu_mono]
        exact Finset.sum_le_sum fun i hi ↦ hterm i (Finset.mem_range.mp hi)
      have hbv_sub : eVariationOn f (Icc (u 0) (u N)) ≠ ⊤ :=
        ne_top_of_le_ne_top hbv (eVariationOn.mono f (Icc_subset_Icc hu0 huN))
      have htoReal := ENNReal.toReal_mono hbv_sub hsum_enn
      rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)] at htoReal
      refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) htoReal
      rw [ENNReal.toReal_ofReal (by positivity)]
    have hmono_var :
        (eVariationOn f (Icc (u 0) (u N))).toReal ≤ (eVariationOn f (Icc 0 1)).toReal :=
      ENNReal.toReal_mono hbv (eVariationOn.mono f (Icc_subset_Icc hu0 huN))
    have hreidx :
        ∑ j ∈ Finset.range N, (3 * Real.pi)⁻¹ * (1 / ((j + 1 : ℕ) : ℝ)) ≤
          ∑ i ∈ Finset.range N, ((2 * ((N - i : ℕ) : ℝ) + 1) * Real.pi)⁻¹ := by
      have href :
          ∑ i ∈ Finset.range N, ((2 * ((N - i : ℕ) : ℝ) + 1) * Real.pi)⁻¹ =
            ∑ j ∈ Finset.range N, ((2 * ((j + 1 : ℕ) : ℝ) + 1) * Real.pi)⁻¹ := by
        rw [← Finset.sum_range_reflect (fun i ↦ ((2 * ((N - i : ℕ) : ℝ) + 1) * Real.pi)⁻¹) N]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' : j < N := Finset.mem_range.mp hj
        have hsub : N - (N - 1 - j) = j + 1 := by omega
        rw [hsub]
      rw [href]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj1 : (1 : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.succ_pos j
      have hden : (2 * ((j + 1 : ℕ) : ℝ) + 1) * Real.pi ≤
          3 * Real.pi * ((j + 1 : ℕ) : ℝ) := by nlinarith [Real.pi_pos]
      have hle := (inv_le_inv₀ (by positivity) (by positivity)).mpr hden
      refine le_trans ?_ hle
      rw [one_div, ← mul_inv]
    exact hreidx.trans (hvar_sub.trans hmono_var)
  have htend :
      Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (3 * Real.pi)⁻¹ * (1 / ((j + 1 : ℕ) : ℝ)))
        atTop atTop := by
    have hharm := Real.tendsto_sum_range_one_div_nat_succ_atTop
    have hconst : (0 : ℝ) < (3 * Real.pi)⁻¹ := by positivity
    simpa only [Finset.mul_sum, Nat.cast_add, Nat.cast_one] using
      hharm.const_mul_atTop hconst
  obtain ⟨N, hN⟩ := (htend.eventually_gt_atTop (eVariationOn f (Icc 0 1)).toReal).exists
  exact (hsum_bound N).not_gt hN

end Examples
