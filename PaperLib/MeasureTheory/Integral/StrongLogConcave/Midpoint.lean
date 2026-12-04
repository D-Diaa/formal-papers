/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Integral.StrongLogConcave.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.Probability.Quantile
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Cdf.Density

/-!
# Weighted Midpoint Coupling for Strongly Log-Concave Measures

This file constructs the Knothe--Rosenblatt monotone coupling between any two measurable
positive-mass restrictions of a strongly log-concave probability measure on a finite-dimensional
real inner product space `E`, establishing the weighted midpoint inequality with the sharp
strong-convexity factor `exp (κ * ‖x - z‖ ^ 2 / 8)`.

## Main declarations

* `MeasureTheory.lintegral_comp_mul_deriv_le`: one-dimensional monotone area inequality
  `∫⁻ s in Ioo 0 1, w (H s) * ENNReal.ofReal (deriv H s) ≤ ∫⁻ u, w u`.
* `MeasureTheory.lintegral_midpoint_div_sqrt_density_le_oneDim`: one-dimensional quantile midpoint
  inequality for pairs of real probability densities.
* `MeasureTheory.exists_knotheRosenblatt_midpoint_coupling`: inductive Knothe--Rosenblatt midpoint
  coupling on `Fin d → ℝ`.
* `MeasureTheory.StrongConvexOn.exists_weightedMidpointCoupling`: given
  `StrongConvexOn Set.univ κ V` (`0 < κ`) and measurable sets `U_minus U_plus : Set E` with
  positive `logConcaveMeasure V`-mass, there exists a coupling `π` of the normalized restrictions
  `μ_minus` and `μ_plus` supported a.e. on `U_minus ×ˢ U_plus` such that for every measurable
  `g : E → ℝ≥0∞`,
  `√((ρ U_minus) * (ρ U_plus)) * ∫⁻ xz, g (2⁻¹ • (xz.1 + xz.2)) * exp (κ ‖xz.1 - xz.2‖² / 8) ∂π`
  is bounded above by `∫⁻ g ∂ρ`, and for any measurable `P` containing the midpoint `π`-a.e.,
  the right-hand side tightens to `∫⁻ x in P, g x ∂ρ`.
-/

public section

open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1D Monotone Derivative Area Inequality -/

section MonotoneArea

/-- For an open set `U ⊆ ℝ`, any two connected components of `U` are equal or disjoint. -/
private theorem connectedComponentIn_eq_or_disjoint {U : Set ℝ} {x y : ℝ} :
    connectedComponentIn U x = connectedComponentIn U y ∨
      Disjoint (connectedComponentIn U x) (connectedComponentIn U y) := by
  by_cases h : (connectedComponentIn U x ∩ connectedComponentIn U y).Nonempty
  · obtain ⟨z, hzx, hzy⟩ := h
    have hx : connectedComponentIn U z = connectedComponentIn U x :=
      (connectedComponentIn_eq hzx).symm
    have hy : connectedComponentIn U z = connectedComponentIn U y :=
      (connectedComponentIn_eq hzy).symm
    exact Or.inl (hx.symm.trans hy)
  · exact Or.inr (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h))

/-- Every open subset `U ⊆ ℝ` is the union of a countable pairwise-disjoint collection of
nonempty open `OrdConnected` subsets (its connected components). -/
private theorem isOpen_eq_sUnion_countable_components {U : Set ℝ} (hU : IsOpen U) :
    ∃ 𝒞 : Set (Set ℝ), 𝒞.Countable ∧ 𝒞.Pairwise Disjoint ∧
      (∀ C ∈ 𝒞, IsOpen C ∧ OrdConnected C ∧ C.Nonempty) ∧ ⋃₀ 𝒞 = U := by
  set 𝒞 : Set (Set ℝ) := {C : Set ℝ | ∃ x ∈ U, C = connectedComponentIn U x}
  have hmem_prop : ∀ C ∈ 𝒞, IsOpen C ∧ OrdConnected C ∧ C.Nonempty := by
    rintro C ⟨x, hxU, rfl⟩
    exact ⟨hU.connectedComponentIn (x := x),
      isPreconnected_iff_ordConnected.mp isPreconnected_connectedComponentIn,
      ⟨x, mem_connectedComponentIn hxU⟩⟩
  have hdisj : 𝒞.Pairwise Disjoint := by
    rintro C₁ ⟨x₁, _, rfl⟩ C₂ ⟨x₂, _, rfl⟩ hne
    exact connectedComponentIn_eq_or_disjoint.resolve_left hne
  have hcount : 𝒞.Countable := by
    have hsub : 𝒞 ⊆ Set.range (fun q : ℚ ↦ connectedComponentIn U (q : ℝ)) := by
      rintro C ⟨x, hxU, rfl⟩
      have hopenC : IsOpen (connectedComponentIn U x) := hU.connectedComponentIn (x := x)
      obtain ⟨q, hqC⟩ :=
        Rat.denseRange_cast.exists_mem_open hopenC ⟨x, mem_connectedComponentIn hxU⟩
      exact ⟨q, (connectedComponentIn_eq hqC).symm⟩
    exact (Set.countable_range _).mono hsub
  have hunion : ⋃₀ 𝒞 = U := by
    ext x
    simp only [mem_sUnion, 𝒞, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨C, ⟨y, _, rfl⟩, hx⟩
      exact connectedComponentIn_subset U y hx
    · intro hxU
      exact ⟨connectedComponentIn U x, ⟨x, hxU, rfl⟩, mem_connectedComponentIn hxU⟩
  exact ⟨𝒞, hcount, hdisj, hmem_prop, hunion⟩

/-- For `H : ℝ → ℝ` monotone on `Ioo 0 1` and any `OrdConnected` set `C ⊆ ℝ`,
`∫⁻ s in H ⁻¹' C ∩ Ioo 0 1, ENNReal.ofReal (deriv H s) ≤ volume C`. -/
private theorem setLIntegral_deriv_preimage_ordConnected_le {H : ℝ → ℝ}
    (hH : MonotoneOn H (Ioo (0 : ℝ) 1)) {C : Set ℝ} (hC_ord : OrdConnected C) :
    ∫⁻ s in H ⁻¹' C ∩ Ioo (0 : ℝ) 1, ENNReal.ofReal (deriv H s) ≤ volume C := by
  set J : Set ℝ := H ⁻¹' C ∩ Ioo (0 : ℝ) 1
  by_cases hJ_sub : J.Subsingleton
  · have hzero : volume J = 0 := hJ_sub.countable.measure_zero volume
    rw [Measure.restrict_eq_zero.mpr hzero, lintegral_zero_measure]
    exact zero_le
  have hJ_ord : OrdConnected J := by
    refine ⟨fun a ha b hb x hx ↦ ?_⟩
    have hx_Ioo : x ∈ Ioo (0 : ℝ) 1 := ordConnected_Ioo.out ha.2 hb.2 hx
    exact ⟨hC_ord.out ha.1 hb.1 ⟨hH ha.2 hx_Ioo hx.1, hH hx_Ioo hb.2 hx.2⟩, hx_Ioo⟩
  have hJ_bddBelow : BddBelow J := ⟨0, fun s hs ↦ hs.2.1.le⟩
  have hJ_bddAbove : BddAbove J := ⟨1, fun s hs ↦ hs.2.2.le⟩
  obtain ⟨s₁, hs₁, s₂, hs₂, hs₁₂⟩ : ∃ s₁ ∈ J, ∃ s₂ ∈ J, s₁ < s₂ := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Set.not_subsingleton_iff.mp hJ_sub
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact ⟨x, hx, y, hy, hlt⟩
    · exact ⟨y, hy, x, hx, hgt⟩
  set a := sInf J
  set b := sSup J
  have hab : a < b :=
    (csInf_le hJ_bddBelow hs₁).trans_lt (hs₁₂.trans_le (le_csSup hJ_bddAbove hs₂))
  have hJ_sub_Icc : J ⊆ Icc a b :=
    fun s hs ↦ ⟨csInf_le hJ_bddBelow hs, le_csSup hJ_bddAbove hs⟩
  have hIoo_sub_J : Ioo a b ⊆ J := by
    intro s hs
    obtain ⟨u, huJ, hua⟩ := exists_lt_of_csInf_lt ⟨s₁, hs₁⟩ hs.1
    obtain ⟨v, hvJ, hbv⟩ := exists_lt_of_lt_csSup ⟨s₂, hs₂⟩ hs.2
    exact hJ_ord.out huJ hvJ ⟨hua.le, hbv.le⟩
  -- For every closed subinterval `[u, v] ⊆ Ioo a b`, `∫_u^v deriv H ≤ volume C`.
  have hIcc_le : ∀ u v : ℝ, a < u → u ≤ v → v < b →
      ∫⁻ s in Icc u v, ENNReal.ofReal (deriv H s) ≤ volume C := by
    intro u v hau huv hvb
    have huJ : u ∈ J := hIoo_sub_J ⟨hau, huv.trans_lt hvb⟩
    have hvJ : v ∈ J := hIoo_sub_J ⟨hau.trans_le huv, hvb⟩
    have hIcc_Ioo : Icc u v ⊆ Ioo (0 : ℝ) 1 := fun s hs ↦
      (hIoo_sub_J ⟨hau.trans_le hs.1, hs.2.trans_lt hvb⟩).2
    have hmono_uv : MonotoneOn H (uIcc u v) := by
      rw [uIcc_of_le huv]
      exact hH.mono hIcc_Ioo
    have hint_uv : IntervalIntegrable (deriv H) volume u v := hmono_uv.intervalIntegrable_deriv
    have hmem_uIcc := hmono_uv.intervalIntegral_deriv_mem_uIcc
    rw [uIcc_of_le (sub_nonneg.mpr (hH huJ.2 hvJ.2 huv))] at hmem_uIcc
    have hderiv_nn : ∀ᵐ s ∂volume.restrict (Ioc u v), 0 ≤ deriv H s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsIoo : s ∈ Ioo (0 : ℝ) 1 := hIcc_Ioo ⟨hs.1.le, hs.2⟩
      have hnhds : Ioo (0 : ℝ) 1 ∈ 𝓝 s := isOpen_Ioo.mem_nhds hsIoo
      have hacc : AccPt s (𝓟 (Ioo (0 : ℝ) 1)) := by
        rw [accPt_principal_iff_nhdsWithin]
        have heq : 𝓝[Ioo (0 : ℝ) 1 \ {s}] s = 𝓝[Set.univ \ {s}] s := by
          rw [nhdsWithin_eq_iff_eventuallyEqSet]
          filter_upwards [hnhds] with y hy
          simp [hy]
        rw [heq]
        exact accPt_principal_iff_nhdsWithin.mp (PerfectSpace.univ_preperfect s (mem_univ s))
      by_cases hdiff : DifferentiableAt ℝ H s
      · exact hdiff.hasDerivAt.hasDerivWithinAt.nonneg_of_monotoneOn hacc hH
      · simp [deriv_zero_of_not_differentiableAt hdiff]
    have hlint_eq : ∫⁻ s in Icc u v, ENNReal.ofReal (deriv H s) =
        ENNReal.ofReal (∫ s in u..v, deriv H s) := by
      rw [← restrict_Ioc_eq_restrict_Icc, intervalIntegral.integral_of_le huv]
      exact (ofReal_integral_eq_lintegral_ofReal hint_uv.1 hderiv_nn).symm
    rw [hlint_eq]
    calc ENNReal.ofReal (∫ s in u..v, deriv H s)
        ≤ ENNReal.ofReal (H v - H u) := ENNReal.ofReal_le_ofReal hmem_uIcc.2
      _ = volume (Ioo (H u) (H v)) := Real.volume_Ioo.symm
      _ ≤ volume C := measure_mono fun y hy ↦ hC_ord.out huJ.1 hvJ.1 ⟨hy.1.le, hy.2.le⟩
  -- Exhaust `Ioo a b` by compact intervals `[u_n, v_n]` and apply monotone convergence.
  set m : ℝ := (a + b) / 2
  set u : ℕ → ℝ := fun n ↦ a + (m - a) / ((n : ℝ) + 2)
  set v : ℕ → ℝ := fun n ↦ b - (b - m) / ((n : ℝ) + 2)
  have hIoo_eq : Ioo a b = ⋃ n : ℕ, Icc (u n) (v n) := by
    ext s
    simp only [mem_Ioo, mem_iUnion, mem_Icc]
    constructor
    · intro ⟨has, hsb⟩
      obtain ⟨n₁, hn₁⟩ := exists_nat_gt ((m - a) / (s - a))
      obtain ⟨n₂, hn₂⟩ := exists_nat_gt ((b - m) / (b - s))
      refine ⟨max n₁ n₂, ?_, ?_⟩
      · have h1 : (m - a) / ((max n₁ n₂ : ℕ) + 2 : ℝ) ≤ s - a := by
          rw [div_le_iff₀ (by positivity)]
          have h2 := (div_lt_iff₀ (sub_pos.mpr has)).mp hn₁
          have hcast : (n₁ : ℝ) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast le_max_left n₁ n₂
          nlinarith [sub_pos.mpr has]
        simp only [u]; linarith
      · have h1 : (b - m) / ((max n₁ n₂ : ℕ) + 2 : ℝ) ≤ b - s := by
          rw [div_le_iff₀ (by positivity)]
          have h2 := (div_lt_iff₀ (sub_pos.mpr hsb)).mp hn₂
          have hcast : (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast le_max_right n₁ n₂
          nlinarith [sub_pos.mpr hsb]
        simp only [v]; linarith
    · rintro ⟨n, hu, hv⟩
      have hma : 0 < m - a := by simp only [m]; linarith
      have hbm : 0 < b - m := by simp only [m]; linarith
      have h1 : 0 < (m - a) / ((n : ℝ) + 2) := div_pos hma (by positivity)
      have h2 : 0 < (b - m) / ((n : ℝ) + 2) := div_pos hbm (by positivity)
      simp only [u, v] at hu hv
      exact ⟨by linarith, by linarith⟩
  have hmono_sets : Monotone (fun n : ℕ ↦ Icc (u n) (v n)) := by
    intro i j hij s ⟨hs1, hs2⟩
    have hma : 0 < m - a := by simp only [m]; linarith
    have hbm : 0 < b - m := by simp only [m]; linarith
    have hij' : ((i : ℝ) + 2) ≤ (j : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hij 2
    have hu_le : u j ≤ u i := by
      simp only [u]
      linarith [div_le_div_of_nonneg_left hma.le (by positivity) hij']
    have hv_le : v i ≤ v j := by
      simp only [v]
      linarith [div_le_div_of_nonneg_left hbm.le (by positivity) hij']
    exact ⟨hu_le.trans hs1, hs2.trans hv_le⟩
  have hJ_le_Ioo : ∫⁻ s in J, ENNReal.ofReal (deriv H s) ≤
      ∫⁻ s in Ioo a b, ENNReal.ofReal (deriv H s) := by
    calc ∫⁻ s in J, ENNReal.ofReal (deriv H s)
        ≤ ∫⁻ s in Icc a b, ENNReal.ofReal (deriv H s) := lintegral_mono_set hJ_sub_Icc
      _ = ∫⁻ s in Ioo a b, ENNReal.ofReal (deriv H s) := by
          rw [restrict_Ioo_eq_restrict_Icc]
  refine hJ_le_Ioo.trans ?_
  rw [hIoo_eq, ← lintegral_indicator (MeasurableSet.iUnion fun _ ↦ measurableSet_Icc)]
  have hsup : (⋃ n : ℕ, Icc (u n) (v n)).indicator (fun s ↦ ENNReal.ofReal (deriv H s)) =
      fun s ↦ ⨆ n : ℕ, (Icc (u n) (v n)).indicator (fun t ↦ ENNReal.ofReal (deriv H t)) s := by
    ext s
    by_cases hs : s ∈ ⋃ n : ℕ, Icc (u n) (v n)
    · rw [Set.indicator_of_mem hs]
      obtain ⟨N, hN⟩ := mem_iUnion.mp hs
      refine le_antisymm ?_ (iSup_le fun n ↦ ?_)
      · exact le_iSup_of_le N (by rw [Set.indicator_of_mem hN])
      · by_cases hn : s ∈ Icc (u n) (v n) <;> simp [hn]
    · rw [Set.indicator_of_notMem hs]
      symm
      rw [ENNReal.iSup_eq_zero]
      intro n
      have hnot : s ∉ Icc (u n) (v n) := fun h ↦ hs (mem_iUnion.mpr ⟨n, h⟩)
      simp [hnot]
  rw [hsup, lintegral_iSup]
  · refine iSup_le fun n ↦ ?_
    rw [lintegral_indicator measurableSet_Icc]
    have hma : 0 < m - a := by simp only [m]; linarith
    have hbm : 0 < b - m := by simp only [m]; linarith
    have hau : a < u n := by simp only [u]; linarith [div_pos hma (by positivity : (0 : ℝ) < n + 2)]
    have hvb : v n < b := by simp only [v]; linarith [div_pos hbm (by positivity : (0 : ℝ) < n + 2)]
    have huv : u n ≤ v n := by
      have h1 : (m - a) / ((n : ℝ) + 2) < m - a :=
        div_lt_self hma (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have h2 : (b - m) / ((n : ℝ) + 2) < b - m :=
        div_lt_self hbm (by linarith [Nat.cast_nonneg (α := ℝ) n])
      simp only [u, v]; linarith
    exact hIcc_le (u n) (v n) hau huv hvb
  · intro n
    exact (measurable_deriv H).ennreal_ofReal.indicator measurableSet_Icc
  · intro i j hij s
    dsimp only
    by_cases hs : s ∈ Icc (u i) (v i)
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (hmono_sets hij hs)]
    · rw [Set.indicator_of_notMem hs]; exact zero_le

/-- **1D Monotone Area Inequality**: for any `H : ℝ → ℝ` measurable and monotone on
`Ioo (0 : ℝ) 1`, and any measurable `w : ℝ → ℝ≥0∞`,
`∫⁻ s in Ioo (0 : ℝ) 1, w (H s) * ENNReal.ofReal (deriv H s) ≤ ∫⁻ u : ℝ, w u`. -/
theorem lintegral_comp_mul_deriv_le {H : ℝ → ℝ} (hHm : Measurable H)
    (hH : MonotoneOn H (Ioo (0 : ℝ) 1)) {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ s in Ioo (0 : ℝ) 1, w (H s) * ENNReal.ofReal (deriv H s) ≤ ∫⁻ u : ℝ, w u := by
  set ν : Measure ℝ :=
    ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun s ↦ ENNReal.ofReal (deriv H s))).map H
  have hν_le_open : ∀ U : Set ℝ, IsOpen U → ν U ≤ volume U := by
    intro U hU
    obtain ⟨𝒞, hcount, hdisj, hprop, hunion⟩ := isOpen_eq_sUnion_countable_components hU
    rw [← hunion, measure_sUnion hcount hdisj (fun C hC ↦ (hprop C hC).1.measurableSet),
      measure_sUnion hcount hdisj (fun C hC ↦ (hprop C hC).1.measurableSet)]
    refine tsum_le_tsum fun ⟨C, hC⟩ ↦ ?_
    have hCm : MeasurableSet C := (hprop C hC).1.measurableSet
    simp only [ν, Measure.map_apply hHm hCm, withDensity_apply _ (hHm hCm),
      Measure.restrict_restrict (hHm hCm)]
    exact setLIntegral_deriv_preimage_ordConnected_le hH (hprop C hC).2.1
  have hν_le : ν ≤ volume := by
    refine Measure.le_intro fun s _ _ ↦ ?_
    rw [s.measure_eq_iInf_isOpen volume]
    refine le_iInf fun U ↦ le_iInf fun hsU ↦ le_iInf fun hU ↦ ?_
    exact (measure_mono hsU).trans (hν_le_open U hU)
  have h1 :
      ∫⁻ s in Ioo (0 : ℝ) 1, w (H s) * ENNReal.ofReal (deriv H s) = ∫⁻ u : ℝ, w u ∂ν := by
    simp only [ν]
    rw [lintegral_map hw hHm]
    have h2 := lintegral_withDensity_eq_lintegral_mul (volume.restrict (Ioo (0 : ℝ) 1))
      (measurable_deriv H).ennreal_ofReal (hw.comp hHm)
    change ∫⁻ s in Ioo (0 : ℝ) 1, w (H s) * ENNReal.ofReal (deriv H s) =
      ∫⁻ a, (w ∘ H) a ∂(volume.restrict (Ioo (0 : ℝ) 1)).withDensity
        (fun x ↦ ENNReal.ofReal (deriv H x))
    rw [h2]
    refine lintegral_congr fun s ↦ mul_comm _ _
  rw [h1]
  exact lintegral_mono' hν_le le_rfl

end MonotoneArea

/-! ### 1D Quantile Midpoint Coupling Inequality -/

section OneDimQuantile

/-- **1D Quantile Midpoint Inequality**: given measurable probability densities `p₁, p₂ : ℝ → ℝ`
(`0 ≤ pᵢ`, `∫ pᵢ = 1`) with laws `μᵢ = volume.withDensity (ENNReal.ofReal ∘ pᵢ)`, the monotone
quantile coupling `(μ₁.quantile, μ₂.quantile)` on `Ioo (0 : ℝ) 1` satisfies:
1. `0 < p₁ (μ₁.quantile s) ∧ 0 < p₂ (μ₂.quantile s)` for a.e. `s ∈ Ioo 0 1`;
2. for every measurable `w : ℝ → ℝ≥0∞`,
   `∫⁻ s in Ioo 0 1, w (2⁻¹ * (μ₁.quantile s + μ₂.quantile s)) / √(p₁ · p₂) ≤ ∫⁻ u, w u`. -/
theorem lintegral_midpoint_div_sqrt_density_le_oneDim {p₁ p₂ : ℝ → ℝ}
    (hp₁_m : Measurable p₁) (hp₂_m : Measurable p₂)
    (hp₁_nn : ∀ x, 0 ≤ p₁ x) (hp₂_nn : ∀ x, 0 ≤ p₂ x)
    (hp₁_int : ∫ x : ℝ, p₁ x = 1) (hp₂_int : ∫ x : ℝ, p₂ x = 1) :
    (∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1),
      0 < p₁ ((volume.withDensity (fun x ↦ ENNReal.ofReal (p₁ x))).quantile s) ∧
      0 < p₂ ((volume.withDensity (fun x ↦ ENNReal.ofReal (p₂ x))).quantile s)) ∧
    ∀ {w : ℝ → ℝ≥0∞}, Measurable w →
      ∫⁻ s in Ioo (0 : ℝ) 1,
        w ((2 : ℝ)⁻¹ *
          ((volume.withDensity (fun x ↦ ENNReal.ofReal (p₁ x))).quantile s +
            (volume.withDensity (fun x ↦ ENNReal.ofReal (p₂ x))).quantile s)) /
          ENNReal.ofReal (Real.sqrt
            (p₁ ((volume.withDensity (fun x ↦ ENNReal.ofReal (p₁ x))).quantile s) *
              p₂ ((volume.withDensity (fun x ↦ ENNReal.ofReal (p₂ x))).quantile s))) ≤
      ∫⁻ u : ℝ, w u := by
  set μ₁ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (p₁ x))
  set μ₂ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (p₂ x))
  have h_one : ∀ {p : ℝ → ℝ} (hpm : Measurable p) (hpnn : ∀ x, 0 ≤ p x)
      (hpint : ∫ x : ℝ, p x = 1),
      let μ := volume.withDensity (fun x ↦ ENNReal.ofReal (p x))
      IsProbabilityMeasure μ ∧
      (∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1),
        DifferentiableAt ℝ μ.quantile s ∧ 0 < p (μ.quantile s) ∧
        p (μ.quantile s) * deriv μ.quantile s = 1) := by
    intro p hpm hpnn hpint μ
    have hpi : Integrable p volume := by
      by_contra hnot
      have h0 := integral_undef hnot
      linarith
    have hprob : IsProbabilityMeasure μ := by
      refine ⟨?_⟩
      simp only [μ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      rw [← ofReal_integral_eq_lintegral_ofReal hpi (.of_forall hpnn), hpint, ENNReal.ofReal_one]
    have hnoatom : NullSingletonClass μ := by simp only [μ]; infer_instance
    have hac : μ ≪ volume := withDensity_absolutelyContinuous volume _
    have hcdf_ae : ∀ᵐ x ∂volume, HasDerivAt (cdf μ) (p x) x :=
      TauCeti.Probability.ae_hasDerivAt_cdf_of_eq_withDensity rfl hpm.aemeasurable (.of_forall hpnn)
    have hcdf_μ : ∀ᵐ x ∂μ, HasDerivAt (cdf μ) (p x) x := hac hcdf_ae
    have hmp : MeasurePreserving μ.quantile (volume.restrict (Ioo (0 : ℝ) 1)) μ :=
      Measure.measurePreserving_quantile μ
    have hcdf_s : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1),
        HasDerivAt (cdf μ) (p (μ.quantile s)) (μ.quantile s) :=
      hmp.quasiMeasurePreserving.ae hcdf_μ
    have hdiff_s : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1), DifferentiableAt ℝ μ.quantile s := by
      filter_upwards [(Measure.monotoneOn_quantile μ).ae_differentiableWithinAt measurableSet_Ioo,
        ae_restrict_mem measurableSet_Ioo] with s hs hsIoo
      exact hs.differentiableAt (Ioo_mem_nhds hsIoo.1 hsIoo.2)
    refine ⟨hprob, ?_⟩
    filter_upwards [hdiff_s, hcdf_s, ae_restrict_mem measurableSet_Ioo] with s hds hcs hsIoo
    have hcomp : HasDerivAt (fun t ↦ cdf μ (μ.quantile t))
        (p (μ.quantile s) * deriv μ.quantile s) s :=
      hcs.comp s hds.hasDerivAt
    have hcomp_id : HasDerivAt (fun t ↦ cdf μ (μ.quantile t)) 1 s := by
      refine (hasDerivAt_id s).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hsIoo.1 hsIoo.2] with t ht
      exact Measure.cdf_quantile_of_noAtoms μ ht.1 ht.2
    have hprod : p (μ.quantile s) * deriv μ.quantile s = 1 := hcomp.unique hcomp_id
    have hp_pos : 0 < p (μ.quantile s) := by
      have hne : p (μ.quantile s) ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hprod; norm_num at hprod
      exact lt_of_le_of_ne (hpnn _) hne.symm
    exact ⟨hds, hp_pos, hprod⟩
  obtain ⟨hprob₁, hae₁⟩ := h_one hp₁_m hp₁_nn hp₁_int
  obtain ⟨hprob₂, hae₂⟩ := h_one hp₂_m hp₂_nn hp₂_int
  refine ⟨?_, ?_⟩
  · filter_upwards [hae₁, hae₂] with s h₁ h₂ using ⟨h₁.2.1, h₂.2.1⟩
  · intro w hw
    set H : ℝ → ℝ := fun s ↦ (2 : ℝ)⁻¹ * (μ₁.quantile s + μ₂.quantile s)
    have hHm : Measurable H :=
      measurable_const.mul ((Measure.measurable_quantile μ₁).add (Measure.measurable_quantile μ₂))
    have hH_mono : MonotoneOn H (Ioo (0 : ℝ) 1) := fun a ha b hb hab ↦ by
      simp only [H]
      have h1 := Measure.monotoneOn_quantile μ₁ ha hb hab
      have h2 := Measure.monotoneOn_quantile μ₂ ha hb hab
      linarith
    have hae_le : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1),
        w (H s) / ENNReal.ofReal (Real.sqrt (p₁ (μ₁.quantile s) * p₂ (μ₂.quantile s))) ≤
          w (H s) * ENNReal.ofReal (deriv H s) := by
      filter_upwards [hae₁, hae₂] with s ⟨hd₁, hp₁_pos, hprod₁⟩ ⟨hd₂, hp₂_pos, hprod₂⟩
      have hdH : deriv H s = (2 : ℝ)⁻¹ * (deriv μ₁.quantile s + deriv μ₂.quantile s) :=
        ((hd₁.hasDerivAt.add hd₂.hasDerivAt).const_mul (2 : ℝ)⁻¹).deriv
      have hd₁_pos : 0 < deriv μ₁.quantile s := by
        have h1 : deriv μ₁.quantile s = (p₁ (μ₁.quantile s))⁻¹ :=
          eq_inv_of_mul_eq_one_right hprod₁
        rw [h1]; exact inv_pos.mpr hp₁_pos
      have hd₂_pos : 0 < deriv μ₂.quantile s := by
        have h2 : deriv μ₂.quantile s = (p₂ (μ₂.quantile s))⁻¹ :=
          eq_inv_of_mul_eq_one_right hprod₂
        rw [h2]; exact inv_pos.mpr hp₂_pos
      have hamgm : (Real.sqrt (p₁ (μ₁.quantile s) * p₂ (μ₂.quantile s)))⁻¹ ≤ deriv H s := by
        rw [hdH]
        have hprod_eq : deriv μ₁.quantile s * deriv μ₂.quantile s =
            (p₁ (μ₁.quantile s) * p₂ (μ₂.quantile s))⁻¹ := by
          have h1 : deriv μ₁.quantile s = (p₁ (μ₁.quantile s))⁻¹ :=
            eq_inv_of_mul_eq_one_right hprod₁
          have h2 : deriv μ₂.quantile s = (p₂ (μ₂.quantile s))⁻¹ :=
            eq_inv_of_mul_eq_one_right hprod₂
          rw [h1, h2, mul_inv]
        have hsq : Real.sqrt (deriv μ₁.quantile s * deriv μ₂.quantile s) ≤
            (2 : ℝ)⁻¹ * (deriv μ₁.quantile s + deriv μ₂.quantile s) := by
          have h1 : (Real.sqrt (deriv μ₁.quantile s) - Real.sqrt (deriv μ₂.quantile s)) ^ 2 ≥ 0 :=
            sq_nonneg _
          have h2 : Real.sqrt (deriv μ₁.quantile s) ^ 2 = deriv μ₁.quantile s :=
            Real.sq_sqrt hd₁_pos.le
          have h3 : Real.sqrt (deriv μ₂.quantile s) ^ 2 = deriv μ₂.quantile s :=
            Real.sq_sqrt hd₂_pos.le
          rw [Real.sqrt_mul hd₁_pos.le]
          nlinarith
        rw [hprod_eq, Real.sqrt_inv] at hsq
        exact hsq
      have hsqrt_pos : 0 < Real.sqrt (p₁ (μ₁.quantile s) * p₂ (μ₂.quantile s)) :=
        Real.sqrt_pos.mpr (mul_pos hp₁_pos hp₂_pos)
      rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos hsqrt_pos]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hamgm) _
    exact (lintegral_mono_ae hae_le).trans (lintegral_comp_mul_deriv_le hHm hH_mono hw)

end OneDimQuantile

/-! ### Inductive Knothe--Rosenblatt Coupling on `Fin d → ℝ` -/

section KnotheRosenblatt

/-- Coordinate-0 slice measurable equivalence `(Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ)`. -/
private noncomputable def sliceEquiv (m : ℕ) : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0

/-- Marginal slice integral along coordinate `0` on `Fin (m + 1) → ℝ`. -/
private noncomputable def sliceBarP {m : ℕ} (p : (Fin (m + 1) → ℝ) → ℝ)
    (y : Fin m → ℝ) : ℝ :=
  (∫⁻ t : ℝ, ENNReal.ofReal (p ((sliceEquiv m).symm (t, y)))).toReal

/-- Set of fibers `y : Fin m → ℝ` whose slice lintegral is finite. -/
private noncomputable def sliceGood {m : ℕ} (p : (Fin (m + 1) → ℝ) → ℝ) : Set (Fin m → ℝ) :=
  {y | (∫⁻ t : ℝ, ENNReal.ofReal (p ((sliceEquiv m).symm (t, y)))) < ∞}

/-- Conditional slice density along coordinate `0` (falling back to `N(0, 1)` on zero slices). -/
private noncomputable def sliceCondQ {m : ℕ} (p : (Fin (m + 1) → ℝ) → ℝ)
    (y : Fin m → ℝ) (t : ℝ) : ℝ :=
  if 0 < sliceBarP p y then (sliceBarP p y)⁻¹ * p ((sliceEquiv m).symm (t, y))
  else gaussianPDFReal 0 1 t

/-- Conditional slice probability measure along coordinate `0` (with `N(0, 1)` fallback). -/
private noncomputable def sliceCondMeasure {m : ℕ} (p : (Fin (m + 1) → ℝ) → ℝ)
    (y : Fin m → ℝ) : Measure ℝ :=
  if (∫⁻ t : ℝ, ENNReal.ofReal (p ((sliceEquiv m).symm (t, y)))) < ∞ then
    volume.withDensity (fun t ↦ ENNReal.ofReal (sliceCondQ p y t))
  else gaussianReal 0 1

private theorem sliceCondMeasure_of_mem {m : ℕ} {p : (Fin (m + 1) → ℝ) → ℝ}
    {y : Fin m → ℝ} (hy : y ∈ sliceGood p) :
    sliceCondMeasure p y = volume.withDensity (fun t ↦ ENNReal.ofReal (sliceCondQ p y t)) := by
  have h : (∫⁻ t : ℝ, ENNReal.ofReal (p ((sliceEquiv m).symm (t, y)))) < ∞ := hy
  simp [sliceCondMeasure, h]

/-- Clamp `s : ℝ` into `Ioo (0 : ℝ) 1` (defaulting to `2⁻¹` outside `Ioo 0 1`). -/
private noncomputable def clampIoo (s : ℝ) : Ioo (0 : ℝ) 1 :=
  if hs : s ∈ Ioo (0 : ℝ) 1 then ⟨s, hs⟩ else ⟨(2 : ℝ)⁻¹, by norm_num⟩

private theorem measurable_clampIoo : Measurable clampIoo := by
  refine Measurable.subtype_mk ?_
  have hval : (fun s : ℝ ↦ (clampIoo s : ℝ)) =
      fun s ↦ if s ∈ Ioo (0 : ℝ) 1 then s else (2 : ℝ)⁻¹ := by
    ext s; simp only [clampIoo]; split_ifs <;> rfl
  exact hval ▸ Measurable.ite measurableSet_Ioo measurable_id measurable_const

/-- One-step Knothe--Rosenblatt slice transport `(y, s) ↦ ((sliceEquiv m).symm (Q_y(s), y))`. -/
private noncomputable def sliceQuantileMap {m : ℕ} (p : (Fin (m + 1) → ℝ) → ℝ)
    (ys : (Fin m → ℝ) × ℝ) : Fin (m + 1) → ℝ :=
  (sliceEquiv m).symm ((sliceCondMeasure p ys.1).quantile (clampIoo ys.2), ys.1)

private theorem sliceCondQ_of_pos {m : ℕ} {p : (Fin (m + 1) → ℝ) → ℝ}
    {y : Fin m → ℝ} (hy : 0 < sliceBarP p y) (t : ℝ) :
    sliceCondQ p y t = (sliceBarP p y)⁻¹ * p ((sliceEquiv m).symm (t, y)) := by
  simp [sliceCondQ, hy]

/-- Marginal/conditional decomposition helper for a probability density on `Fin (m + 1) → ℝ`. -/
private theorem density_slice_decomp {m : ℕ} {p : (Fin (m + 1) → ℝ) → ℝ}
    (hpm : Measurable p) (hpnn : ∀ x, 0 ≤ p x) (hpint : ∫ x, p x = 1) :
    Measurable (sliceBarP p) ∧ (∀ y, 0 ≤ sliceBarP p y) ∧ (∫ y : Fin m → ℝ, sliceBarP p y = 1) ∧
    Measurable (Function.uncurry (sliceCondQ p)) ∧
    (∀ y t, 0 ≤ sliceCondQ p y t) ∧
    (∀ y, y ∈ sliceGood p → 0 < sliceBarP p y → ∫ t : ℝ, sliceCondQ p y t = 1) ∧
    (∀ᵐ y ∂volume, y ∈ sliceGood p) ∧
    MeasurableSet (sliceGood p) ∧
    Measurable (sliceCondMeasure p) ∧
    (∀ y, IsProbabilityMeasure (sliceCondMeasure p y)) := by
  have hmp_esymm : MeasurePreserving (sliceEquiv m).symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) 0).symm
  have hpi : Integrable p volume := by
    by_contra hnot; have := integral_undef hnot; linarith
  have hlint_p : ∫⁻ x, ENNReal.ofReal (p x) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hpi (.of_forall hpnn), hpint, ENNReal.ofReal_one]
  have hcomp_m : Measurable (fun q : ℝ × (Fin m → ℝ) ↦
      ENNReal.ofReal (p ((sliceEquiv m).symm q))) :=
    (hpm.comp (sliceEquiv m).symm.measurable).ennreal_ofReal
  set G : (Fin m → ℝ) → ℝ≥0∞ := fun y ↦
    ∫⁻ t : ℝ, ENNReal.ofReal (p ((sliceEquiv m).symm (t, y)))
  have hG_m : Measurable G := hcomp_m.lintegral_prod_left'
  have hG_int : ∫⁻ y : Fin m → ℝ, G y = 1 := by
    have h1 := hmp_esymm.lintegral_comp_emb (sliceEquiv m).symm.measurableEmbedding
      (fun x : Fin (m + 1) → ℝ ↦ ENNReal.ofReal (p x))
    rw [← hlint_p, ← h1, lintegral_prod_symm _ hcomp_m.aemeasurable]
  have hG_ae_lt : ∀ᵐ y : Fin m → ℝ, y ∈ sliceGood p :=
    ae_lt_top hG_m (hG_int.symm ▸ ENNReal.one_lt_top).ne
  have hgood_m : MeasurableSet (sliceGood p) := measurableSet_lt hG_m measurable_const
  have hbarP_m : Measurable (sliceBarP p) := hG_m.ennreal_toReal
  have hbarP_nn : ∀ y, 0 ≤ sliceBarP p y := fun _ ↦ ENNReal.toReal_nonneg
  have hbarP_lint : ∫⁻ y : Fin m → ℝ, ENNReal.ofReal (sliceBarP p y) = 1 := by
    rw [← hG_int]
    refine lintegral_congr_ae ?_
    filter_upwards [hG_ae_lt] with y hy
    exact ENNReal.ofReal_toReal hy.ne
  have hbarP_integrable : Integrable (sliceBarP p) volume := by
    refine ⟨hbarP_m.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have : (fun y ↦ ‖sliceBarP p y‖ₑ) = fun y ↦ ENNReal.ofReal (sliceBarP p y) := by
      ext y; exact Real.eNorm_eq_ofReal (hbarP_nn y)
    rw [this, hbarP_lint]; exact ENNReal.one_lt_top
  have hbarP_int : ∫ y : Fin m → ℝ, sliceBarP p y = 1 := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hbarP_integrable (.of_forall hbarP_nn)
    rw [hbarP_lint] at h1
    exact ENNReal.ofReal_eq_one.mp h1
  have hcondQ_m : Measurable (Function.uncurry (sliceCondQ p)) := by
    have hset : MeasurableSet {q : (Fin m → ℝ) × ℝ | 0 < sliceBarP p q.1} :=
      measurableSet_lt measurable_const (hbarP_m.comp measurable_fst)
    have h1 : Measurable (fun q : (Fin m → ℝ) × ℝ ↦
        (sliceBarP p q.1)⁻¹ * p ((sliceEquiv m).symm (q.2, q.1))) :=
      ((hbarP_m.comp measurable_fst).inv).mul
        (hpm.comp ((sliceEquiv m).symm.measurable.comp (measurable_snd.prodMk measurable_fst)))
    have h2 : Measurable (fun q : (Fin m → ℝ) × ℝ ↦ gaussianPDFReal 0 1 q.2) :=
      (measurable_gaussianPDFReal 0 1).comp measurable_snd
    exact Measurable.ite hset h1 h2
  have hcondQ_nn : ∀ y t, 0 ≤ sliceCondQ p y t := fun y t ↦ by
    simp only [sliceCondQ]
    split_ifs with hpos
    · exact mul_nonneg (inv_nonneg.mpr hpos.le) (hpnn _)
    · exact gaussianPDFReal_nonneg 0 1 t
  have hcondQ_int : ∀ y, y ∈ sliceGood p → 0 < sliceBarP p y →
      ∫ t : ℝ, sliceCondQ p y t = 1 := by
    intro y hy_lt hy_pos
    have heq : sliceCondQ p y = fun t ↦
        (sliceBarP p y)⁻¹ * p ((sliceEquiv m).symm (t, y)) := by
      ext t; exact sliceCondQ_of_pos hy_pos t
    rw [heq, integral_const_mul]
    have hint_t : Integrable (fun t : ℝ ↦ p ((sliceEquiv m).symm (t, y))) volume := by
      refine ⟨(hpm.comp ((sliceEquiv m).symm.measurable.comp
        (measurable_id.prodMk measurable_const))).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have : (fun t ↦ ‖p ((sliceEquiv m).symm (t, y))‖ₑ) =
          fun t ↦ ENNReal.ofReal (p ((sliceEquiv m).symm (t, y))) := by
        ext t; exact Real.eNorm_eq_ofReal (hpnn _)
      rw [this]; exact hy_lt
    have h1 := ofReal_integral_eq_lintegral_ofReal hint_t (.of_forall fun t ↦ hpnn _)
    have h2 : ∫ t : ℝ, p ((sliceEquiv m).symm (t, y)) = sliceBarP p y := by
      have := congrArg ENNReal.toReal h1
      rw [ENNReal.toReal_ofReal (integral_nonneg fun t ↦ hpnn _)] at this
      exact this
    rw [h2, inv_mul_cancel₀ hy_pos.ne']
  have hν_m : Measurable (sliceCondMeasure p) := by
    have hwd : Measurable (fun y : Fin m → ℝ ↦
        volume.withDensity (fun t ↦ ENNReal.ofReal (sliceCondQ p y t))) :=
      measurable_withDensity (f := fun y t ↦ ENNReal.ofReal (sliceCondQ p y t))
        hcondQ_m.ennreal_ofReal
    exact Measurable.ite hgood_m hwd measurable_const
  have hν_prob : ∀ y, IsProbabilityMeasure (sliceCondMeasure p y) := by
    intro y
    by_cases hy_good : y ∈ sliceGood p
    · rw [sliceCondMeasure_of_mem hy_good]
      by_cases hy_pos : 0 < sliceBarP p y
      · refine ⟨?_⟩
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        have hint_q : Integrable (sliceCondQ p y) volume := by
          have heq : sliceCondQ p y = fun t ↦
              (sliceBarP p y)⁻¹ * p ((sliceEquiv m).symm (t, y)) := by
            ext t; exact sliceCondQ_of_pos hy_pos t
          rw [heq]
          refine Integrable.const_mul ?_ _
          refine ⟨(hpm.comp ((sliceEquiv m).symm.measurable.comp
            (measurable_id.prodMk measurable_const))).aestronglyMeasurable, ?_⟩
          rw [HasFiniteIntegral]
          have : (fun t ↦ ‖p ((sliceEquiv m).symm (t, y))‖ₑ) =
              fun t ↦ ENNReal.ofReal (p ((sliceEquiv m).symm (t, y))) := by
            ext t; exact Real.eNorm_eq_ofReal (hpnn _)
          rw [this]; exact hy_good
        rw [← ofReal_integral_eq_lintegral_ofReal hint_q (.of_forall (hcondQ_nn y)),
          hcondQ_int y hy_good hy_pos, ENNReal.ofReal_one]
      · have hdens_eq : (fun t : ℝ ↦ ENNReal.ofReal (sliceCondQ p y t)) =
            fun t ↦ ENNReal.ofReal (gaussianPDFReal 0 1 t) := by
          ext t; simp only [sliceCondQ, ite_eq_right_iff.mpr fun h ↦ (hy_pos h).elim]
        have hν_eq : volume.withDensity (fun t ↦ ENNReal.ofReal (sliceCondQ p y t)) =
            gaussianReal 0 1 := by
          rw [hdens_eq, gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def]
        rw [hν_eq]; infer_instance
    · have hnot : ¬ (∫⁻ t : ℝ, ENNReal.ofReal (p ((sliceEquiv m).symm (t, y)))) < ∞ := hy_good
      have hν_eq : sliceCondMeasure p y = gaussianReal 0 1 := by simp [sliceCondMeasure, hnot]
      rw [hν_eq]; infer_instance
  exact ⟨hbarP_m, hbarP_nn, hbarP_int, hcondQ_m, hcondQ_nn, hcondQ_int,
    hG_ae_lt, hgood_m, hν_m, hν_prob⟩

/-- Disintegration pushforward for one coordinate slice of a probability density on
`Fin (m + 1) → ℝ`: pushing the product of the marginal law on `Fin m → ℝ` with uniform `Ioo 0 1`
through `sliceQuantileMap p` recovers `volume.withDensity (ENNReal.ofReal ∘ p)`. -/
private theorem density_slice_pushforward {m : ℕ} {p : (Fin (m + 1) → ℝ) → ℝ}
    (hpm : Measurable p) (hpnn : ∀ x, 0 ≤ p x) (hpint : ∫ x : Fin (m + 1) → ℝ, p x = 1) :
    Measurable (sliceQuantileMap p) ∧
    ((volume.withDensity (fun y ↦ ENNReal.ofReal (sliceBarP p y))).prod
      (volume.restrict (Ioo (0 : ℝ) 1))).map (sliceQuantileMap p) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (p x)) := by
  have hmp_esymm : MeasurePreserving (sliceEquiv m).symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) 0).symm
  obtain ⟨hbarP_m, _, _, _, _, _, hG_ae, _, hν_m, hν_prob⟩ := density_slice_decomp hpm hpnn hpint
  have hQ_m : Measurable (fun ys : (Fin m → ℝ) × ℝ ↦
      (sliceCondMeasure p ys.1).quantile (clampIoo ys.2)) :=
    (Measure.measurable_quantile_cdf_family (sliceCondMeasure p) hν_m hν_prob).comp
      (measurable_fst.prodMk (measurable_clampIoo.comp measurable_snd))
  have hFm : Measurable (sliceQuantileMap p) :=
    (sliceEquiv m).symm.measurable.comp (hQ_m.prodMk measurable_fst)
  refine ⟨hFm, ?_⟩
  set U : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hU_prob : IsProbabilityMeasure U := ⟨by simp [U]⟩
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hFm hs, withDensity_apply _ hs]
  have h1 : ((volume.withDensity (fun y ↦ ENNReal.ofReal (sliceBarP p y))).prod U)
        (sliceQuantileMap p ⁻¹' s) =
      ∫⁻ y : Fin m → ℝ, ENNReal.ofReal (sliceBarP p y) *
        ∫⁻ t : ℝ, (sliceQuantileMap p ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) (y, t) ∂U ∂volume := by
    have hprod := lintegral_prod
      (μ := volume.withDensity (fun y ↦ ENNReal.ofReal (sliceBarP p y))) (ν := U)
      (fun q : (Fin m → ℝ) × ℝ ↦
        (sliceQuantileMap p ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) q)
      (measurable_const.indicator (hFm hs)).aemeasurable
    have h1a : ((volume.withDensity (fun y ↦ ENNReal.ofReal (sliceBarP p y))).prod U)
          (sliceQuantileMap p ⁻¹' s) =
        ∫⁻ q, (sliceQuantileMap p ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) q
          ∂((volume.withDensity (fun y ↦ ENNReal.ofReal (sliceBarP p y))).prod U) :=
      (lintegral_indicator_one (hFm hs)).symm
    rw [h1a, hprod]
    exact lintegral_withDensity_eq_lintegral_mul _ hbarP_m.ennreal_ofReal
      ((measurable_const.indicator (hFm hs)).lintegral_prod_right')
  rw [h1]
  have h2 : ∫⁻ x in s, ENNReal.ofReal (p x) ∂volume =
      ∫⁻ y : Fin m → ℝ, ∫⁻ t : ℝ, s.indicator (fun x ↦ ENNReal.ofReal (p x))
        ((sliceEquiv m).symm (t, y)) ∂volume ∂volume := by
    rw [← lintegral_indicator hs]
    have hcomp := hmp_esymm.lintegral_comp_emb (sliceEquiv m).symm.measurableEmbedding
      (s.indicator (fun x ↦ ENNReal.ofReal (p x)))
    rw [← hcomp]
    exact lintegral_prod_symm
      (fun a ↦ s.indicator (fun x ↦ ENNReal.ofReal (p x)) ((sliceEquiv m).symm a))
      ((hpm.ennreal_ofReal.indicator hs).comp (sliceEquiv m).symm.measurable).aemeasurable
  rw [h2]
  refine lintegral_congr_ae ?_
  filter_upwards [hG_ae] with y hy_good
  have hslice_lt : (∫⁻ t : ℝ, ENNReal.ofReal (p ((sliceEquiv m).symm (t, y)))) < ∞ := hy_good
  set A : Set ℝ := {t : ℝ | (sliceEquiv m).symm (t, y) ∈ s}
  have hset_meas : MeasurableSet A :=
    ((sliceEquiv m).symm.measurable.comp (measurable_id.prodMk measurable_const)) hs
  have hinner_eq : ∫⁻ t : ℝ, (sliceQuantileMap p ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) (y, t) ∂U =
      (sliceCondMeasure p y) A := by
    have hmap_ν := Measure.map_quantile_volume_Ioo (sliceCondMeasure p y)
    have h_ae_clamp : ∀ᵐ u ∂U,
        (sliceQuantileMap p ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) (y, u) =
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((sliceCondMeasure p y).quantile u) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hF_u : sliceQuantileMap p (y, u) =
          (sliceEquiv m).symm ((sliceCondMeasure p y).quantile u, y) := by
        simp [sliceQuantileMap, clampIoo, hu]
      by_cases hmem : (sliceEquiv m).symm ((sliceCondMeasure p y).quantile u, y) ∈ s
      · have hmemL : (y, u) ∈ sliceQuantileMap p ⁻¹' s := by
          change sliceQuantileMap p (y, u) ∈ s; rw [hF_u]; exact hmem
        have hmemR : (sliceCondMeasure p y).quantile u ∈ A := hmem
        rw [Set.indicator_of_mem hmemL, Set.indicator_of_mem hmemR]
      · have hmemL : (y, u) ∉ sliceQuantileMap p ⁻¹' s := by
          change sliceQuantileMap p (y, u) ∉ s; rw [hF_u]; exact hmem
        have hmemR : (sliceCondMeasure p y).quantile u ∉ A := hmem
        rw [Set.indicator_of_notMem hmemL, Set.indicator_of_notMem hmemR]
    rw [lintegral_congr_ae h_ae_clamp,
      ← lintegral_map (measurable_const.indicator hset_meas)
        (Measure.measurable_quantile (sliceCondMeasure p y)),
      show U.map (sliceCondMeasure p y).quantile = sliceCondMeasure p y from hmap_ν]
    exact lintegral_indicator_one hset_meas
  rw [hinner_eq]
  by_cases hy_pos : 0 < sliceBarP p y
  · have hν_y := sliceCondMeasure_of_mem hy_good
    calc ENNReal.ofReal (sliceBarP p y) * (sliceCondMeasure p y) A
        = ENNReal.ofReal (sliceBarP p y) *
            ∫⁻ t : ℝ, A.indicator (fun t ↦ ENNReal.ofReal (sliceCondQ p y t)) t ∂volume := by
          rw [hν_y, withDensity_apply _ hset_meas, lintegral_indicator hset_meas]
      _ = ∫⁻ t : ℝ, ENNReal.ofReal (sliceBarP p y) *
            A.indicator (fun t ↦ ENNReal.ofReal (sliceCondQ p y t)) t ∂volume :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne).symm
      _ = ∫⁻ t : ℝ, s.indicator (fun x ↦ ENNReal.ofReal (p x))
            ((sliceEquiv m).symm (t, y)) ∂volume := by
          refine lintegral_congr fun t ↦ ?_
          by_cases hmem : (sliceEquiv m).symm (t, y) ∈ s
          · have hmem' : t ∈ A := hmem
            rw [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem, sliceCondQ_of_pos hy_pos]
            rw [← ENNReal.ofReal_mul hy_pos.le, ← mul_assoc, mul_inv_cancel₀ hy_pos.ne', one_mul]
          · have hmem' : t ∉ A := hmem
            rw [Set.indicator_of_notMem hmem', Set.indicator_of_notMem hmem, mul_zero]
  · have hbar0 : sliceBarP p y = 0 := le_antisymm (not_lt.mp hy_pos) ENNReal.toReal_nonneg
    have hG0 : ∫⁻ t : ℝ, ENNReal.ofReal (p ((sliceEquiv m).symm (t, y))) = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hbar0 |>.resolve_right hslice_lt.ne
    rw [hbar0, ENNReal.ofReal_zero, zero_mul]
    symm
    have hle0 : ∫⁻ t : ℝ, s.indicator (fun x ↦ ENNReal.ofReal (p x))
          ((sliceEquiv m).symm (t, y)) ≤
        ∫⁻ t : ℝ, ENNReal.ofReal (p ((sliceEquiv m).symm (t, y))) :=
      lintegral_mono fun t ↦ Set.indicator_le_self s (fun x ↦ ENNReal.ofReal (p x)) _
    rw [hG0] at hle0
    exact le_antisymm hle0 zero_le

/-- **Inductive Knothe--Rosenblatt midpoint coupling on `Fin d → ℝ`**: given measurable
probability densities `p₁, p₂ : (Fin d → ℝ) → ℝ` (`0 ≤ pᵢ`, `∫ pᵢ = 1`) with laws
`μᵢ = volume.withDensity (ENNReal.ofReal ∘ pᵢ)`, there exists a coupling `π` of `μ₁` and `μ₂`
such that `0 < p₁ xz.1 ∧ 0 < p₂ xz.2` for `π`-a.e. `xz`, and for every measurable
`w : (Fin d → ℝ) → ℝ≥0∞`,
`∫⁻ xz, w (2⁻¹ • (xz.1 + xz.2)) / ENNReal.ofReal (√(p₁ xz.1 * p₂ xz.2)) ∂π ≤ ∫⁻ u, w u`. -/
theorem exists_knotheRosenblatt_midpoint_coupling (d : ℕ) {p₁ p₂ : (Fin d → ℝ) → ℝ}
    (hp₁_m : Measurable p₁) (hp₂_m : Measurable p₂)
    (hp₁_nn : ∀ x, 0 ≤ p₁ x) (hp₂_nn : ∀ x, 0 ≤ p₂ x)
    (hp₁_int : ∫ x : Fin d → ℝ, p₁ x = 1)
    (hp₂_int : ∫ x : Fin d → ℝ, p₂ x = 1) :
    ∃ π : Measure ((Fin d → ℝ) × (Fin d → ℝ)),
      TauCeti.IsCoupling π
        (volume.withDensity (fun x ↦ ENNReal.ofReal (p₁ x)))
        (volume.withDensity (fun x ↦ ENNReal.ofReal (p₂ x))) ∧
      (∀ᵐ xz ∂π, 0 < p₁ xz.1 ∧ 0 < p₂ xz.2) ∧
      ∀ {w : (Fin d → ℝ) → ℝ≥0∞}, Measurable w →
        ∫⁻ xz, w ((2 : ℝ)⁻¹ • (xz.1 + xz.2)) /
            ENNReal.ofReal (Real.sqrt (p₁ xz.1 * p₂ xz.2)) ∂π ≤
          ∫⁻ u : Fin d → ℝ, w u := by
  revert p₁ p₂ hp₁_m hp₂_m hp₁_nn hp₂_nn hp₁_int hp₂_int
  induction d with
  | zero =>
    intro p₁ p₂ _ _ _ _ hp₁_int hp₂_int
    have hvol : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac 0 := volume_pi_eq_dirac 0
    have hp₁_0 : p₁ 0 = 1 := by simpa [hvol] using hp₁_int
    have hp₂_0 : p₂ 0 = 1 := by simpa [hvol] using hp₂_int
    have hμ₁ : volume.withDensity (fun x : Fin 0 → ℝ ↦ ENNReal.ofReal (p₁ x)) =
        Measure.dirac 0 := by
      refine Measure.ext fun s hs ↦ ?_
      rw [withDensity_apply _ hs, hvol, ← lintegral_indicator hs, lintegral_dirac,
        Measure.dirac_apply' _ hs]
      by_cases h0 : (0 : Fin 0 → ℝ) ∈ s
      · simp only [Set.indicator_of_mem h0, hp₁_0, ENNReal.ofReal_one]; rfl
      · simp only [Set.indicator_of_notMem h0]
    have hμ₂ : volume.withDensity (fun x : Fin 0 → ℝ ↦ ENNReal.ofReal (p₂ x)) =
        Measure.dirac 0 := by
      refine Measure.ext fun s hs ↦ ?_
      rw [withDensity_apply _ hs, hvol, ← lintegral_indicator hs, lintegral_dirac,
        Measure.dirac_apply' _ hs]
      by_cases h0 : (0 : Fin 0 → ℝ) ∈ s
      · simp only [Set.indicator_of_mem h0, hp₂_0, ENNReal.ofReal_one]; rfl
      · simp only [Set.indicator_of_notMem h0]
    refine ⟨Measure.dirac (0, 0), ?_, ?_, ?_⟩
    · rw [hμ₁, hμ₂]; exact TauCeti.isCoupling_dirac_dirac 0 0
    · rw [ae_dirac_iff (by measurability)]
      change 0 < p₁ 0 ∧ 0 < p₂ 0
      rw [hp₁_0, hp₂_0]
      exact ⟨zero_lt_one, zero_lt_one⟩
    · intro w _
      rw [lintegral_dirac, hvol, lintegral_dirac]
      have hzero : (2 : ℝ)⁻¹ • ((0 : Fin 0 → ℝ) + 0) = 0 := Subsingleton.elim _ _
      rw [hzero, hp₁_0, hp₂_0, mul_one, Real.sqrt_one, ENNReal.ofReal_one, div_one]
  | succ m ih =>
    intro p₁ p₂ hp₁_m hp₂_m hp₁_nn hp₂_nn hp₁_int hp₂_int
    have hmp_e : MeasurePreserving (sliceEquiv m) volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) 0
    have hmp_esymm : MeasurePreserving (sliceEquiv m).symm (volume.prod volume) volume := hmp_e.symm
    obtain ⟨hbarP₁_m, hbarP₁_nn, hbarP₁_int, hcondQ₁_m, hcondQ₁_nn, hcondQ₁_int, hG₁_ae, _, _, _⟩ :=
      density_slice_decomp hp₁_m hp₁_nn hp₁_int
    obtain ⟨hbarP₂_m, hbarP₂_nn, hbarP₂_int, hcondQ₂_m, hcondQ₂_nn, hcondQ₂_int, hG₂_ae, _, _, _⟩ :=
      density_slice_decomp hp₂_m hp₂_nn hp₂_int
    obtain ⟨hF₁_m, hpush₁⟩ := density_slice_pushforward hp₁_m hp₁_nn hp₁_int
    obtain ⟨hF₂_m, hpush₂⟩ := density_slice_pushforward hp₂_m hp₂_nn hp₂_int
    -- Apply the induction hypothesis to `(sliceBarP p₁, sliceBarP p₂)` on `Fin m → ℝ`.
    obtain ⟨π_m, hπm_coup, hπm_pos, hπm_ineq⟩ :=
      ih hbarP₁_m hbarP₂_m hbarP₁_nn hbarP₂_nn hbarP₁_int hbarP₂_int
    set U : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
    have hU_prob : IsProbabilityMeasure U := ⟨by simp [U]⟩
    set μ₁ : Measure (Fin (m + 1) → ℝ) := volume.withDensity (fun x ↦ ENNReal.ofReal (p₁ x))
    set μ₂ : Measure (Fin (m + 1) → ℝ) := volume.withDensity (fun x ↦ ENNReal.ofReal (p₂ x))
    set barμ₁ : Measure (Fin m → ℝ) := volume.withDensity (fun y ↦ ENNReal.ofReal (sliceBarP p₁ y))
    set barμ₂ : Measure (Fin m → ℝ) := volume.withDensity (fun y ↦ ENNReal.ofReal (sliceBarP p₂ y))
    -- Define the lifted coupling `π` on `(Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)`.
    set Φ : ((Fin m → ℝ) × (Fin m → ℝ)) × ℝ → (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
      fun w ↦ (sliceQuantileMap p₁ (w.1.1, w.2), sliceQuantileMap p₂ (w.1.2, w.2))
    have hΦ_m : Measurable Φ :=
      (hF₁_m.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
        (hF₂_m.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    set π : Measure ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) := (π_m.prod U).map Φ
    have hπ_coup : TauCeti.IsCoupling π μ₁ μ₂ := by
      rw [← hpush₁, ← hpush₂]
      exact hπm_coup.map_prod U hF₁_m hF₂_m
    -- `π_m`-a.e. `(y₁, y₂)` has finite positive slice integrals.
    have hπm_good : ∀ᵐ yz ∂π_m,
        yz.1 ∈ sliceGood p₁ ∧ yz.2 ∈ sliceGood p₂ ∧
        0 < sliceBarP p₁ yz.1 ∧ 0 < sliceBarP p₂ yz.2 := by
      have hg₁ : ∀ᵐ y ∂barμ₁, y ∈ sliceGood p₁ :=
        (withDensity_absolutelyContinuous volume _) hG₁_ae
      have hg₂ : ∀ᵐ y ∂barμ₂, y ∈ sliceGood p₂ :=
        (withDensity_absolutelyContinuous volume _) hG₂_ae
      filter_upwards [hπm_coup.measurePreserving_fst.quasiMeasurePreserving.ae hg₁,
        hπm_coup.measurePreserving_snd.quasiMeasurePreserving.ae hg₂, hπm_pos] with yz h1 h2 h3
      exact ⟨h1, h2, h3.1, h3.2⟩
    -- Helper: `(sliceEquiv m).symm` is linear, so midpoints pass through `(sliceEquiv m).symm`.
    have he_symm_mid : ∀ (t₁ t₂ : ℝ) (y₁ y₂ : Fin m → ℝ),
        (2 : ℝ)⁻¹ • ((sliceEquiv m).symm (t₁, y₁) + (sliceEquiv m).symm (t₂, y₂)) =
          (sliceEquiv m).symm ((2 : ℝ)⁻¹ * (t₁ + t₂), (2 : ℝ)⁻¹ • (y₁ + y₂)) := by
      intro t₁ t₂ y₁ y₂
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [sliceEquiv, MeasurableEquiv.piFinSuccAbove]
      · simp [sliceEquiv, MeasurableEquiv.piFinSuccAbove, mul_add]
    -- Almost-everywhere positivity of `(p₁ xz.1, p₂ xz.2)` under `π`.
    have hπ_pos : ∀ᵐ xz ∂π, 0 < p₁ xz.1 ∧ 0 < p₂ xz.2 := by
      have hset_m : MeasurableSet
          {xz : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) | 0 < p₁ xz.1 ∧ 0 < p₂ xz.2} :=
        (measurableSet_lt measurable_const (hp₁_m.comp measurable_fst)).inter
          (measurableSet_lt measurable_const (hp₂_m.comp measurable_snd))
      have hpre_m : MeasurableSet
          {w : ((Fin m → ℝ) × (Fin m → ℝ)) × ℝ | 0 < p₁ (Φ w).1 ∧ 0 < p₂ (Φ w).2} :=
        hΦ_m hset_m
      have hmap_ae :
          (∀ᵐ xz ∂(π_m.prod U).map Φ, 0 < p₁ xz.1 ∧ 0 < p₂ xz.2) ↔
            ∀ᵐ w ∂π_m.prod U, 0 < p₁ (Φ w).1 ∧ 0 < p₂ (Φ w).2 :=
        ae_map_iff (μ := π_m.prod U) hΦ_m.aemeasurable hset_m
      rw [show π = (π_m.prod U).map Φ from rfl, hmap_ae]
      have hprod_ae :
          (∀ᵐ w ∂π_m.prod U, 0 < p₁ (Φ w).1 ∧ 0 < p₂ (Φ w).2) ↔
            ∀ᵐ yz ∂π_m, ∀ᵐ s ∂U, 0 < p₁ (Φ (yz, s)).1 ∧ 0 < p₂ (Φ (yz, s)).2 :=
        Measure.ae_prod_iff_ae_ae hpre_m
      rw [hprod_ae]
      filter_upwards [hπm_good] with yz ⟨hg₁, hg₂, hp₁_y, hp₂_y⟩
      have h1d := lintegral_midpoint_div_sqrt_density_le_oneDim
        (hcondQ₁_m.comp (measurable_const.prodMk measurable_id))
        (hcondQ₂_m.comp (measurable_const.prodMk measurable_id))
        (hcondQ₁_nn yz.1) (hcondQ₂_nn yz.2)
        (hcondQ₁_int yz.1 hg₁ hp₁_y) (hcondQ₂_int yz.2 hg₂ hp₂_y)
      filter_upwards [h1d.1, ae_restrict_mem measurableSet_Ioo] with s hs hsIoo
      have hν₁_y := sliceCondMeasure_of_mem hg₁
      have hν₂_y := sliceCondMeasure_of_mem hg₂
      set q₁ := (volume.withDensity (fun t ↦ ENNReal.ofReal (sliceCondQ p₁ yz.1 t))).quantile s
      set q₂ := (volume.withDensity (fun t ↦ ENNReal.ofReal (sliceCondQ p₂ yz.2 t))).quantile s
      have hF₁_val : sliceQuantileMap p₁ (yz.1, s) = (sliceEquiv m).symm (q₁, yz.1) := by
        simp [sliceQuantileMap, clampIoo, hsIoo, hν₁_y, q₁]
      have hF₂_val : sliceQuantileMap p₂ (yz.2, s) = (sliceEquiv m).symm (q₂, yz.2) := by
        simp [sliceQuantileMap, clampIoo, hsIoo, hν₂_y, q₂]
      have hpos₁ : 0 < (sliceBarP p₁ yz.1)⁻¹ * p₁ (sliceQuantileMap p₁ (yz.1, s)) := by
        rw [hF₁_val, ← sliceCondQ_of_pos hp₁_y q₁]; exact hs.1
      have hpos₂ : 0 < (sliceBarP p₂ yz.2)⁻¹ * p₂ (sliceQuantileMap p₂ (yz.2, s)) := by
        rw [hF₂_val, ← sliceCondQ_of_pos hp₂_y q₂]; exact hs.2
      exact ⟨pos_of_mul_pos_right hpos₁ (inv_nonneg.mpr hp₁_y.le),
        pos_of_mul_pos_right hpos₂ (inv_nonneg.mpr hp₂_y.le)⟩
    -- Main weighted midpoint integral inequality for `π`.
    refine ⟨π, hπ_coup, hπ_pos, fun {w} hw ↦ ?_⟩
    set midF : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) → ℝ≥0∞ :=
      fun xz ↦ w ((2 : ℝ)⁻¹ • (xz.1 + xz.2)) / ENNReal.ofReal (Real.sqrt (p₁ xz.1 * p₂ xz.2))
    have hmid_m : Measurable midF :=
      (hw.comp ((measurable_fst.add measurable_snd).const_smul (2 : ℝ)⁻¹)).div
        ((Real.continuous_sqrt.measurable.comp
          ((hp₁_m.comp measurable_fst).mul (hp₂_m.comp measurable_snd))).ennreal_ofReal)
    have h_lhs_eq : ∫⁻ xz, midF xz ∂π =
        ∫⁻ yz : (Fin m → ℝ) × (Fin m → ℝ), ∫⁻ s : ℝ, midF (Φ (yz, s)) ∂U ∂π_m := by
      rw [show π = (π_m.prod U).map Φ from rfl, lintegral_map hmid_m hΦ_m]
      exact lintegral_prod (fun x ↦ midF (Φ x)) (hmid_m.comp hΦ_m).aemeasurable
    change ∫⁻ xz, midF xz ∂π ≤ _
    rw [h_lhs_eq]
    -- Define the sliced weight `barW : (Fin m → ℝ) → ℝ≥0∞` on `Fin m → ℝ`.
    set barW : (Fin m → ℝ) → ℝ≥0∞ := fun y ↦ ∫⁻ t : ℝ, w ((sliceEquiv m).symm (t, y)) ∂volume
    have hbarW_m : Measurable barW :=
      (hw.comp (sliceEquiv m).symm.measurable).lintegral_prod_left'
    have hslice_le : ∀ᵐ yz ∂π_m,
        ∫⁻ s : ℝ, midF (Φ (yz, s)) ∂U ≤
          barW ((2 : ℝ)⁻¹ • (yz.1 + yz.2)) /
            ENNReal.ofReal (Real.sqrt (sliceBarP p₁ yz.1 * sliceBarP p₂ yz.2)) := by
      filter_upwards [hπm_good] with yz ⟨hg₁, hg₂, hp₁_y, hp₂_y⟩
      have h1d := lintegral_midpoint_div_sqrt_density_le_oneDim
        (hcondQ₁_m.comp (measurable_const.prodMk measurable_id))
        (hcondQ₂_m.comp (measurable_const.prodMk measurable_id))
        (hcondQ₁_nn yz.1) (hcondQ₂_nn yz.2)
        (hcondQ₁_int yz.1 hg₁ hp₁_y) (hcondQ₂_int yz.2 hg₂ hp₂_y)
      set w_y : ℝ → ℝ≥0∞ := fun t ↦
        w ((sliceEquiv m).symm (t, (2 : ℝ)⁻¹ • (yz.1 + yz.2)))
      have hw_y_m : Measurable w_y :=
        hw.comp ((sliceEquiv m).symm.measurable.comp (measurable_id.prodMk measurable_const))
      have h1d_w := h1d.2 hw_y_m
      have hν₁_y := sliceCondMeasure_of_mem hg₁
      have hν₂_y := sliceCondMeasure_of_mem hg₂
      set c_y : ℝ≥0∞ := (ENNReal.ofReal (Real.sqrt (sliceBarP p₁ yz.1 * sliceBarP p₂ yz.2)))⁻¹
      have hc_ne_top : c_y ≠ ∞ := ENNReal.inv_ne_top.mpr
        (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (mul_pos hp₁_y hp₂_y))).ne'
      set μ₁_y : Measure ℝ := volume.withDensity (fun t ↦ ENNReal.ofReal (sliceCondQ p₁ yz.1 t))
      set μ₂_y : Measure ℝ := volume.withDensity (fun t ↦ ENNReal.ofReal (sliceCondQ p₂ yz.2 t))
      have hfactor : ∀ᵐ s ∂U,
          midF (Φ (yz, s)) =
          c_y * (w_y ((2 : ℝ)⁻¹ * (μ₁_y.quantile s + μ₂_y.quantile s)) /
            ENNReal.ofReal (Real.sqrt
              (sliceCondQ p₁ yz.1 (μ₁_y.quantile s) *
                sliceCondQ p₂ yz.2 (μ₂_y.quantile s)))) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hsIoo
        set t₁ := μ₁_y.quantile s
        set t₂ := μ₂_y.quantile s
        have hF₁_val : sliceQuantileMap p₁ (yz.1, s) = (sliceEquiv m).symm (t₁, yz.1) := by
          simp [sliceQuantileMap, clampIoo, hsIoo, hν₁_y, t₁, μ₁_y]
        have hF₂_val : sliceQuantileMap p₂ (yz.2, s) = (sliceEquiv m).symm (t₂, yz.2) := by
          simp [sliceQuantileMap, clampIoo, hsIoo, hν₂_y, t₂, μ₂_y]
        change w ((2 : ℝ)⁻¹ •
              (sliceQuantileMap p₁ (yz.1, s) + sliceQuantileMap p₂ (yz.2, s))) /
            ENNReal.ofReal (Real.sqrt
              (p₁ (sliceQuantileMap p₁ (yz.1, s)) * p₂ (sliceQuantileMap p₂ (yz.2, s)))) = _
        rw [hF₁_val, hF₂_val, he_symm_mid]
        have hprod_sqrt : Real.sqrt (p₁ ((sliceEquiv m).symm (t₁, yz.1)) *
              p₂ ((sliceEquiv m).symm (t₂, yz.2))) =
            Real.sqrt (sliceBarP p₁ yz.1 * sliceBarP p₂ yz.2) *
              Real.sqrt (sliceCondQ p₁ yz.1 t₁ * sliceCondQ p₂ yz.2 t₂) := by
          rw [← Real.sqrt_mul (mul_pos hp₁_y hp₂_y).le]
          congr 1
          rw [sliceCondQ_of_pos hp₁_y, sliceCondQ_of_pos hp₂_y]
          field_simp [hp₁_y.ne', hp₂_y.ne']
        rw [hprod_sqrt, ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          div_eq_mul_inv, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr
            (Real.sqrt_pos.mpr (mul_pos hp₁_y hp₂_y))).ne')
            (Or.inl ENNReal.ofReal_lt_top.ne),
          div_eq_mul_inv]
        simp only [c_y, w_y]
        ring
      have hfactor_int : ∫⁻ s : ℝ, midF (Φ (yz, s)) ∂U =
          c_y * ∫⁻ s : ℝ,
            w_y ((2 : ℝ)⁻¹ * (μ₁_y.quantile s + μ₂_y.quantile s)) /
            ENNReal.ofReal (Real.sqrt
              (sliceCondQ p₁ yz.1 (μ₁_y.quantile s) *
                sliceCondQ p₂ yz.2 (μ₂_y.quantile s))) ∂U := by
        rw [lintegral_congr_ae hfactor, lintegral_const_mul' _ _ hc_ne_top]
      calc ∫⁻ s : ℝ, midF (Φ (yz, s)) ∂U
          = c_y * ∫⁻ s : ℝ,
              w_y ((2 : ℝ)⁻¹ * (μ₁_y.quantile s + μ₂_y.quantile s)) /
              ENNReal.ofReal (Real.sqrt
                (sliceCondQ p₁ yz.1 (μ₁_y.quantile s) *
                  sliceCondQ p₂ yz.2 (μ₂_y.quantile s))) ∂U := hfactor_int
        _ ≤ c_y * ∫⁻ t : ℝ, w_y t ∂volume := mul_le_mul_right h1d_w _
        _ = barW ((2 : ℝ)⁻¹ • (yz.1 + yz.2)) /
              ENNReal.ofReal (Real.sqrt (sliceBarP p₁ yz.1 * sliceBarP p₂ yz.2)) := by
            simp only [c_y, barW, w_y, div_eq_mul_inv]
            exact mul_comm _
              (∫⁻ t : ℝ, w ((sliceEquiv m).symm (t, (2 : ℝ)⁻¹ • (yz.1 + yz.2))))
    calc ∫⁻ yz : (Fin m → ℝ) × (Fin m → ℝ), ∫⁻ s : ℝ, midF (Φ (yz, s)) ∂U ∂π_m
        ≤ ∫⁻ yz : (Fin m → ℝ) × (Fin m → ℝ),
            barW ((2 : ℝ)⁻¹ • (yz.1 + yz.2)) /
              ENNReal.ofReal (Real.sqrt (sliceBarP p₁ yz.1 * sliceBarP p₂ yz.2)) ∂π_m :=
          lintegral_mono_ae hslice_le
      _ ≤ ∫⁻ y : Fin m → ℝ, barW y ∂volume := hπm_ineq hbarW_m
      _ = ∫⁻ u : Fin (m + 1) → ℝ, w u ∂volume := by
          have h1 := hmp_esymm.lintegral_comp_emb (sliceEquiv m).symm.measurableEmbedding w
          rw [← h1]
          exact (lintegral_prod_symm (fun a ↦ w ((sliceEquiv m).symm a))
            (hw.comp (sliceEquiv m).symm.measurable).aemeasurable).symm

end KnotheRosenblatt

/-! ### Weighted Midpoint Coupling for Strongly Log-Concave Measures on `E` -/

section WeightedMidpoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Weighted midpoint coupling** for strongly log-concave probability measures: let `V : E → ℝ`
satisfy `StrongConvexOn Set.univ κ V` (`0 < κ`), and let `U_minus, U_plus : Set E` be measurable
sets with positive `logConcaveMeasure V`-mass. Writing `ρ = logConcaveMeasure V`,
`μ_minus = (ρ U_minus)⁻¹ • ρ.restrict U_minus`, and
`μ_plus = (ρ U_plus)⁻¹ • ρ.restrict U_plus`, there exists a coupling `π` of `μ_minus` and
`μ_plus` supported a.e. on `U_minus ×ˢ U_plus` such that:
1. for every measurable `g : E → ℝ≥0∞`,
   `√((ρ U_minus) * (ρ U_plus)) * ∫⁻ xz, g (2⁻¹ • (xz.1 + xz.2)) * exp (κ ‖xz.1 - xz.2‖² / 8) ∂π`
   is bounded above by `∫⁻ g ∂ρ`;
2. if in addition `P : Set E` is measurable and `∀ᵐ xz ∂π, (2 : ℝ)⁻¹ • (xz.1 + xz.2) ∈ P`, then
   the right-hand side tightens to `∫⁻ x in P, g x ∂ρ`. -/
theorem StrongConvexOn.exists_weightedMidpointCoupling {κ : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V)
    {U_minus U_plus : Set E} (hUm : MeasurableSet U_minus) (hUp : MeasurableSet U_plus)
    (hUm_pos : 0 < logConcaveMeasure V U_minus) (hUp_pos : 0 < logConcaveMeasure V U_plus) :
    ∃ π : Measure (E × E),
      TauCeti.IsCoupling π
        ((logConcaveMeasure V U_minus)⁻¹ • (logConcaveMeasure V).restrict U_minus)
        ((logConcaveMeasure V U_plus)⁻¹ • (logConcaveMeasure V).restrict U_plus) ∧
      (∀ᵐ xz ∂π, xz.1 ∈ U_minus ∧ xz.2 ∈ U_plus) ∧
      (∀ {g : E → ℝ≥0∞}, Measurable g →
        ENNReal.ofReal (Real.sqrt ((logConcaveMeasure V U_minus).toReal *
            (logConcaveMeasure V U_plus).toReal)) *
          ∫⁻ xz, g ((2 : ℝ)⁻¹ • (xz.1 + xz.2)) *
            ENNReal.ofReal (Real.exp (κ * ‖xz.1 - xz.2‖ ^ 2 / 8)) ∂π ≤
          ∫⁻ x, g x ∂(logConcaveMeasure V)) ∧
      (∀ {P : Set E}, MeasurableSet P →
        (∀ᵐ xz ∂π, (2 : ℝ)⁻¹ • (xz.1 + xz.2) ∈ P) →
        ∀ {g : E → ℝ≥0∞}, Measurable g →
          ENNReal.ofReal (Real.sqrt ((logConcaveMeasure V U_minus).toReal *
              (logConcaveMeasure V U_plus).toReal)) *
            ∫⁻ xz, g ((2 : ℝ)⁻¹ • (xz.1 + xz.2)) *
              ENNReal.ofReal (Real.exp (κ * ‖xz.1 - xz.2‖ ^ 2 / 8)) ∂π ≤
            ∫⁻ x in P, g x ∂(logConcaveMeasure V)) := by
  set ρ := logConcaveMeasure V
  set f := logConcaveDensity V
  have hρ_prob : IsProbabilityMeasure ρ := hV.isProbabilityMeasure_logConcaveMeasure hκ
  have hα_ne_top : ρ U_minus ≠ ∞ := measure_ne_top ρ U_minus
  have hβ_ne_top : ρ U_plus ≠ ∞ := measure_ne_top ρ U_plus
  set α := (ρ U_minus).toReal
  set β := (ρ U_plus).toReal
  have hα_pos : 0 < α := ENNReal.toReal_pos hUm_pos.ne' hα_ne_top
  have hβ_pos : 0 < β := ENNReal.toReal_pos hUp_pos.ne' hβ_ne_top
  set d := Module.finrank ℝ E
  set b := stdOrthonormalBasis ℝ E
  set Φ : (Fin d → ℝ) ≃ᵐ E :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans b.repr.symm.toHomeomorph.toMeasurableEquiv
  have hΦ_mp : MeasurePreserving Φ volume volume :=
    (b.repr.symm.measurePreserving).comp (PiLp.volume_preserving_toLp (Fin d))
  have hΦ_add : ∀ x y : Fin d → ℝ, Φ (x + y) = Φ x + Φ y := fun x y ↦ by
    simp only [Φ, MeasurableEquiv.trans_apply, MeasurableEquiv.toLp_apply,
      Homeomorph.toMeasurableEquiv_coe, LinearIsometryEquiv.coe_toHomeomorph,
      WithLp.toLp_add, map_add]
  have hΦ_smul : ∀ (c : ℝ) (x : Fin d → ℝ), Φ (c • x) = c • Φ x := fun c x ↦ by
    simp only [Φ, MeasurableEquiv.trans_apply, MeasurableEquiv.toLp_apply,
      Homeomorph.toMeasurableEquiv_coe, LinearIsometryEquiv.coe_toHomeomorph,
      WithLp.toLp_smul, map_smul]
  set q₁ : E → ℝ := U_minus.indicator (fun x ↦ α⁻¹ * f x)
  set q₂ : E → ℝ := U_plus.indicator (fun x ↦ β⁻¹ * f x)
  set p₁ : (Fin d → ℝ) → ℝ := fun u ↦ q₁ (Φ u)
  set p₂ : (Fin d → ℝ) → ℝ := fun u ↦ q₂ (Φ u)
  have hf_m : Measurable f := hV.continuous_logConcaveDensity.measurable
  have hf_pos : ∀ x, 0 < f x := hV.logConcaveDensity_pos hκ
  have hq₁_m : Measurable q₁ := (measurable_const.mul hf_m).indicator hUm
  have hq₂_m : Measurable q₂ := (measurable_const.mul hf_m).indicator hUp
  have hp₁_m : Measurable p₁ := hq₁_m.comp Φ.measurable
  have hp₂_m : Measurable p₂ := hq₂_m.comp Φ.measurable
  have hq₁_nn : ∀ x, 0 ≤ q₁ x := fun x ↦ by
    by_cases hx : x ∈ U_minus
    · simp only [q₁, Set.indicator_of_mem hx]
      exact mul_nonneg (inv_nonneg.mpr hα_pos.le) (hf_pos x).le
    · simp [q₁, hx]
  have hq₂_nn : ∀ x, 0 ≤ q₂ x := fun x ↦ by
    by_cases hx : x ∈ U_plus
    · simp only [q₂, Set.indicator_of_mem hx]
      exact mul_nonneg (inv_nonneg.mpr hβ_pos.le) (hf_pos x).le
    · simp [q₂, hx]
  have hp₁_nn : ∀ u, 0 ≤ p₁ u := fun u ↦ hq₁_nn (Φ u)
  have hp₂_nn : ∀ u, 0 ≤ p₂ u := fun u ↦ hq₂_nn (Φ u)
  have hwith_eq : ∀ {U : Set E} (hUm' : MeasurableSet U) (hUpos : 0 < ρ U),
      (ρ U)⁻¹ • ρ.restrict U =
        volume.withDensity
          (fun x ↦ ENNReal.ofReal (U.indicator (fun y ↦ (ρ U).toReal⁻¹ * f y) x)) := by
    intro U hUm' hUpos
    have hUne : ρ U ≠ ∞ := measure_ne_top ρ U
    have hUtoR : 0 < (ρ U).toReal := ENNReal.toReal_pos hUpos.ne' hUne
    refine Measure.ext fun s hs ↦ ?_
    simp only [smul_apply, smul_eq_mul, Measure.restrict_apply hs, withDensity_apply _ hs]
    rw [show ρ (s ∩ U) = ∫⁻ x in s ∩ U, ENNReal.ofReal (f x) ∂volume by
      rw [show ρ = logConcaveMeasure V from rfl, logConcaveMeasure_def,
        withDensity_apply _ (hs.inter hUm')]]
    rw [← lintegral_indicator (hs.inter hUm'), ← lintegral_indicator hs,
      ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hUpos.ne')]
    refine lintegral_congr fun x ↦ ?_
    by_cases hxs : x ∈ s
    · by_cases hxU : x ∈ U
      · simp only [Set.indicator_of_mem (show x ∈ s ∩ U from ⟨hxs, hxU⟩),
          Set.indicator_of_mem hxs, Set.indicator_of_mem hxU]
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr hUtoR.le),
          ENNReal.ofReal_inv_of_pos hUtoR, ENNReal.ofReal_toReal hUne]
      · simp [Set.indicator, hxs, hxU]
    · simp [Set.indicator, hxs]
  have hμ₁_eq : (ρ U_minus)⁻¹ • ρ.restrict U_minus =
      volume.withDensity (fun x ↦ ENNReal.ofReal (q₁ x)) := hwith_eq hUm hUm_pos
  have hμ₂_eq : (ρ U_plus)⁻¹ • ρ.restrict U_plus =
      volume.withDensity (fun x ↦ ENNReal.ofReal (q₂ x)) := hwith_eq hUp hUp_pos
  have hq_int : ∀ {U : Set E} (hUm' : MeasurableSet U) (hUpos : 0 < ρ U),
      ∫ x : E, U.indicator (fun y ↦ (ρ U).toReal⁻¹ * f y) x ∂volume = 1 := by
    intro U hUm' hUpos
    have hUne : ρ U ≠ ∞ := measure_ne_top ρ U
    have hUtoR : 0 < (ρ U).toReal := ENNReal.toReal_pos hUpos.ne' hUne
    have hint : Integrable (U.indicator (fun y ↦ (ρ U).toReal⁻¹ * f y)) volume :=
      ((hV.integrable_logConcaveDensity hκ).const_mul _).indicator hUm'
    have hnn : ∀ x, 0 ≤ U.indicator (fun y ↦ (ρ U).toReal⁻¹ * f y) x := fun x ↦ by
      by_cases hx : x ∈ U
      · simp only [Set.indicator_of_mem hx]
        exact mul_nonneg (inv_nonneg.mpr hUtoR.le) (hf_pos x).le
      · simp [hx]
    have h1 := ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn)
    have hlint :
        ∫⁻ x : E, ENNReal.ofReal (U.indicator (fun y ↦ (ρ U).toReal⁻¹ * f y) x) = 1 := by
      have h2 := congrArg (fun m : Measure E ↦ m Set.univ) (hwith_eq hUm' hUpos)
      simp only [smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h2
      rw [ENNReal.inv_mul_cancel hUpos.ne' hUne] at h2
      exact h2.symm
    rw [hlint] at h1
    exact ENNReal.ofReal_eq_one.mp h1
  have hp₁_int : ∫ u : Fin d → ℝ, p₁ u = 1 := by
    rw [hΦ_mp.integral_comp' (g := q₁)]
    exact hq_int hUm hUm_pos
  have hp₂_int : ∫ u : Fin d → ℝ, p₂ u = 1 := by
    rw [hΦ_mp.integral_comp' (g := q₂)]
    exact hq_int hUp hUp_pos
  obtain ⟨π₀, hπ₀_coup, hπ₀_pos, hπ₀_ineq⟩ :=
    exists_knotheRosenblatt_midpoint_coupling d hp₁_m hp₂_m hp₁_nn hp₂_nn hp₁_int hp₂_int
  set π : Measure (E × E) := π₀.map (Prod.map Φ Φ)
  have hmap_with : ∀ {q : E → ℝ} (hqm : Measurable q),
      (volume.withDensity (fun u : Fin d → ℝ ↦ ENNReal.ofReal (q (Φ u)))).map Φ =
        volume.withDensity (fun x : E ↦ ENNReal.ofReal (q x)) := by
    intro q _
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply Φ.measurable hs, withDensity_apply _ (Φ.measurable hs),
      withDensity_apply _ hs, ← lintegral_indicator (Φ.measurable hs), ← lintegral_indicator hs]
    have h1 := hΦ_mp.lintegral_comp_emb Φ.measurableEmbedding
      (s.indicator (fun x : E ↦ ENNReal.ofReal (q x)))
    rw [← h1]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : Φ u ∈ s <;> simp [hu]
  have hπ_coup : TauCeti.IsCoupling π
      ((ρ U_minus)⁻¹ • ρ.restrict U_minus) ((ρ U_plus)⁻¹ • ρ.restrict U_plus) := by
    rw [hμ₁_eq, hμ₂_eq, ← hmap_with hq₁_m, ← hmap_with hq₂_m]
    exact hπ₀_coup.map Φ.measurable Φ.measurable
  have hπ_supp : ∀ᵐ xz ∂π, xz.1 ∈ U_minus ∧ xz.2 ∈ U_plus := by
    rw [show π = π₀.map (Prod.map Φ Φ) from rfl,
      ae_map_iff (Φ.measurable.prodMap Φ.measurable).aemeasurable (hUm.prod hUp)]
    filter_upwards [hπ₀_pos] with uv ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have hnot' : Φ uv.1 ∉ U_minus := hnot
      have h0 : p₁ uv.1 = 0 := by simp [p₁, q₁, hnot']
      linarith
    · by_contra hnot
      have hnot' : Φ uv.2 ∉ U_plus := hnot
      have h0 : p₂ uv.2 = 0 := by simp [p₂, q₂, hnot']
      linarith
  have hmain : ∀ {g : E → ℝ≥0∞}, Measurable g →
      ENNReal.ofReal (Real.sqrt (α * β)) *
        ∫⁻ xz, g ((2 : ℝ)⁻¹ • (xz.1 + xz.2)) *
          ENNReal.ofReal (Real.exp (κ * ‖xz.1 - xz.2‖ ^ 2 / 8)) ∂π ≤
        ∫⁻ x, g x ∂ρ := by
    intro g hg
    have hint_m : Measurable (fun xz : E × E ↦
        g ((2 : ℝ)⁻¹ • (xz.1 + xz.2)) * ENNReal.ofReal (Real.exp (κ * ‖xz.1 - xz.2‖ ^ 2 / 8))) :=
      (hg.comp ((measurable_fst.add measurable_snd).const_smul (2 : ℝ)⁻¹)).mul
        ((Real.continuous_exp.comp (((continuous_fst.sub continuous_snd).norm.pow 2).const_mul κ
          |>.div_const 8)).measurable.ennreal_ofReal)
    have hmap_lhs : ∫⁻ xz, g ((2 : ℝ)⁻¹ • (xz.1 + xz.2)) *
          ENNReal.ofReal (Real.exp (κ * ‖xz.1 - xz.2‖ ^ 2 / 8)) ∂π =
        ∫⁻ uv, g (Φ ((2 : ℝ)⁻¹ • (uv.1 + uv.2))) *
          ENNReal.ofReal (Real.exp (κ * ‖Φ uv.1 - Φ uv.2‖ ^ 2 / 8)) ∂π₀ := by
      rw [show π = π₀.map (Prod.map Φ Φ) from rfl,
        lintegral_map hint_m (Φ.measurable.prodMap Φ.measurable)]
      refine lintegral_congr fun ⟨u, v⟩ ↦ ?_
      simp only [Prod.map_apply, hΦ_smul, hΦ_add]
    rw [hmap_lhs, ← lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
    set w : (Fin d → ℝ) → ℝ≥0∞ := fun u ↦ g (Φ u) * ENNReal.ofReal (f (Φ u))
    have hw_m : Measurable w := (hg.comp Φ.measurable).mul (hf_m.comp Φ.measurable).ennreal_ofReal
    have hpt : ∀ᵐ uv ∂π₀,
        ENNReal.ofReal (Real.sqrt (α * β)) *
          (g (Φ ((2 : ℝ)⁻¹ • (uv.1 + uv.2))) *
            ENNReal.ofReal (Real.exp (κ * ‖Φ uv.1 - Φ uv.2‖ ^ 2 / 8))) ≤
        w ((2 : ℝ)⁻¹ • (uv.1 + uv.2)) / ENNReal.ofReal (Real.sqrt (p₁ uv.1 * p₂ uv.2)) := by
      filter_upwards [hπ₀_pos] with uv ⟨hp1, hp2⟩
      set x := Φ uv.1
      set z := Φ uv.2
      have hxU : x ∈ U_minus := by
        by_contra hnot
        have h0 : p₁ uv.1 = 0 := by simp [p₁, q₁, x, hnot]
        linarith
      have hzU : z ∈ U_plus := by
        by_contra hnot
        have h0 : p₂ uv.2 = 0 := by simp [p₂, q₂, z, hnot]
        linarith
      have hp1_eq : p₁ uv.1 = α⁻¹ * f x := by simp [p₁, q₁, x, hxU]
      have hp2_eq : p₂ uv.2 = β⁻¹ * f z := by simp [p₂, q₂, z, hzU]
      have hmid_V : V ((2 : ℝ)⁻¹ • (x + z)) ≤
          (V x + V z) / 2 - κ / 8 * ‖x - z‖ ^ 2 := by
        have h := hV.midpoint_le x z
        simpa [smul_add] using h
      have hf_mid : Real.sqrt (f x * f z) * Real.exp (κ * ‖x - z‖ ^ 2 / 8) ≤
          f ((2 : ℝ)⁻¹ • (x + z)) := by
        have hZ_pos : 0 < logConcavePartition V := hV.logConcavePartition_pos hκ
        have hsqrt_f : Real.sqrt (f x * f z) =
            (logConcavePartition V)⁻¹ * Real.exp (-(V x + V z) / 2) := by
          simp only [f, logConcaveDensity_def]
          have h1 : (logConcavePartition V)⁻¹ * Real.exp (-V x) *
              ((logConcavePartition V)⁻¹ * Real.exp (-V z)) =
              ((logConcavePartition V)⁻¹ * Real.exp (-(V x + V z) / 2)) ^ 2 := by
            rw [mul_pow, ← Real.exp_nat_mul]
            have : (logConcavePartition V)⁻¹ * Real.exp (-V x) *
                ((logConcavePartition V)⁻¹ * Real.exp (-V z)) =
                (logConcavePartition V)⁻¹ ^ 2 * (Real.exp (-V x) * Real.exp (-V z)) := by ring
            rw [this, ← Real.exp_add]
            congr 2; ring
          rw [h1, Real.sqrt_sq (by positivity)]
        rw [hsqrt_f, mul_assoc, ← Real.exp_add, show f ((2 : ℝ)⁻¹ • (x + z)) =
          (logConcavePartition V)⁻¹ * Real.exp (-V ((2 : ℝ)⁻¹ • (x + z))) from
            logConcaveDensity_apply V _]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
          (inv_nonneg.mpr hZ_pos.le)
      have hsqrt_p : Real.sqrt (p₁ uv.1 * p₂ uv.2) =
          (Real.sqrt (α * β))⁻¹ * Real.sqrt (f x * f z) := by
        rw [hp1_eq, hp2_eq, show α⁻¹ * f x * (β⁻¹ * f z) = (α * β)⁻¹ * (f x * f z) by
          rw [mul_inv]; ring, Real.sqrt_mul (inv_nonneg.mpr (mul_pos hα_pos hβ_pos).le),
          Real.sqrt_inv]
      have hmid_Φ : Φ ((2 : ℝ)⁻¹ • (uv.1 + uv.2)) = (2 : ℝ)⁻¹ • (x + z) := by
        rw [hΦ_smul, hΦ_add]
      have hsqrt_p_pos : 0 < Real.sqrt (p₁ uv.1 * p₂ uv.2) :=
        Real.sqrt_pos.mpr (mul_pos hp1 hp2)
      have hreal_ineq : Real.sqrt (α * β) * Real.exp (κ * ‖x - z‖ ^ 2 / 8) ≤
          f ((2 : ℝ)⁻¹ • (x + z)) / Real.sqrt (p₁ uv.1 * p₂ uv.2) := by
        rw [le_div_iff₀ hsqrt_p_pos, hsqrt_p]
        have : Real.sqrt (α * β) * Real.exp (κ * ‖x - z‖ ^ 2 / 8) *
            ((Real.sqrt (α * β))⁻¹ * Real.sqrt (f x * f z)) =
            Real.sqrt (f x * f z) * Real.exp (κ * ‖x - z‖ ^ 2 / 8) := by
          have hne : Real.sqrt (α * β) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hα_pos hβ_pos)).ne'
          field_simp [hne]
        linarith
      simp only [w, hmid_Φ]
      have h1 : ENNReal.ofReal (Real.sqrt (α * β)) *
          (g ((2 : ℝ)⁻¹ • (x + z)) * ENNReal.ofReal (Real.exp (κ * ‖x - z‖ ^ 2 / 8))) =
          g ((2 : ℝ)⁻¹ • (x + z)) *
            ENNReal.ofReal (Real.sqrt (α * β) * Real.exp (κ * ‖x - z‖ ^ 2 / 8)) := by
        rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]; ring
      have h2 : g ((2 : ℝ)⁻¹ • (x + z)) * ENNReal.ofReal (f ((2 : ℝ)⁻¹ • (x + z))) /
          ENNReal.ofReal (Real.sqrt (p₁ uv.1 * p₂ uv.2)) =
          g ((2 : ℝ)⁻¹ • (x + z)) *
            ENNReal.ofReal (f ((2 : ℝ)⁻¹ • (x + z)) / Real.sqrt (p₁ uv.1 * p₂ uv.2)) := by
        rw [ENNReal.ofReal_div_of_pos hsqrt_p_pos, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
      rw [h1, h2]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hreal_ineq) _
    calc ∫⁻ uv, ENNReal.ofReal (Real.sqrt (α * β)) *
            (g (Φ ((2 : ℝ)⁻¹ • (uv.1 + uv.2))) *
              ENNReal.ofReal (Real.exp (κ * ‖Φ uv.1 - Φ uv.2‖ ^ 2 / 8))) ∂π₀
        ≤ ∫⁻ uv, w ((2 : ℝ)⁻¹ • (uv.1 + uv.2)) /
            ENNReal.ofReal (Real.sqrt (p₁ uv.1 * p₂ uv.2)) ∂π₀ := lintegral_mono_ae hpt
      _ ≤ ∫⁻ u : Fin d → ℝ, w u ∂volume := hπ₀_ineq hw_m
      _ = ∫⁻ x : E, g x * ENNReal.ofReal (f x) ∂volume :=
          hΦ_mp.lintegral_comp_emb Φ.measurableEmbedding (fun x ↦ g x * ENNReal.ofReal (f x))
      _ = ∫⁻ x : E, g x ∂ρ := by
          have hρ_def : ρ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) :=
            logConcaveMeasure_def V
          rw [hρ_def, lintegral_withDensity_eq_lintegral_mul _ hf_m.ennreal_ofReal hg]
          refine lintegral_congr fun x ↦ mul_comm _ _
  refine ⟨π, hπ_coup, hπ_supp, hmain, ?_⟩
  intro P hPm haeP g hg
  have hcongr : ∫⁻ xz, g ((2 : ℝ)⁻¹ • (xz.1 + xz.2)) *
        ENNReal.ofReal (Real.exp (κ * ‖xz.1 - xz.2‖ ^ 2 / 8)) ∂π =
      ∫⁻ xz, P.indicator g ((2 : ℝ)⁻¹ • (xz.1 + xz.2)) *
        ENNReal.ofReal (Real.exp (κ * ‖xz.1 - xz.2‖ ^ 2 / 8)) ∂π := by
    refine lintegral_congr_ae ?_
    filter_upwards [haeP] with xz hxz
    rw [Set.indicator_of_mem hxz]
  rw [hcongr]
  calc ENNReal.ofReal (Real.sqrt (α * β)) *
          ∫⁻ xz, P.indicator g ((2 : ℝ)⁻¹ • (xz.1 + xz.2)) *
            ENNReal.ofReal (Real.exp (κ * ‖xz.1 - xz.2‖ ^ 2 / 8)) ∂π
      ≤ ∫⁻ x, P.indicator g x ∂ρ := hmain (hg.indicator hPm)
    _ = ∫⁻ x in P, g x ∂ρ := lintegral_indicator hPm g

end WeightedMidpoint

end MeasureTheory
