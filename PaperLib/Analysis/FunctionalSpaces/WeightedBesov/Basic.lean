/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FunctionalSpaces.WeightedBesov.LocalApWeight
public import PaperLib.Analysis.FunctionalSpaces.WeightedBesov.Reproducing

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.MetricSpace.Cauchy
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# Weighted Besov Spaces $\mathcal{B}^{s, w}_{p, q}(\varphi_0)$

Rychkov's weighted Besov spaces $\mathcal{B}^{s, w}_{p, q}(\varphi_0)$ on
`EuclideanSpace ℝ (Fin d)` inside `𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)`.

## Main declarations

* `TestFunction.stdRychkovKernel`, `TestFunction.isRychkovKernel_stdRychkovKernel`:
  canonical Rychkov kernel of order `1` on `EuclideanSpace ℝ (Fin d)`.
* `Distribution.weightedBesovTerm`, `Distribution.weightedBesovENorm`,
  `Distribution.MemWeightedBesov`, `Distribution.eq_zero_of_weightedBesovENorm_eq_zero`:
  dyadic weighted Besov term, extended norm, membership predicate, and definiteness.
* `Distribution.ellq_le_of_le_tsum_sub`: discrete Young convolution inequality on `ℓ^q(ℕ)`.
* `Distribution.exists_tendsto_weightedBesovENorm_of_cauchy`: completeness of `weightedBesovENorm`
  for continuous strictly positive weights, `1 ≤ p ≤ ∞`, and `1 ≤ q ≤ ∞`.
* `Distribution.WeightedBesovSpace`: bundled Banach space in `𝓓'(⊤, ℝ)` with `AddCommGroup`,
  `Module ℝ`, `NormedAddCommGroup`, `NormedSpace ℝ`, and `CompleteSpace`.
* `TestFunction.memWeightedBesov_expWeight`, `TestFunction.memWeightedBesov_rychkovPolyWeight`,
  `Distribution.not_memWeightedBesov_one`: positive and negative nontriviality witnesses.
* `Distribution.exists_weightedBesovENorm_expWeight_equiv`,
  `Distribution.exists_weightedBesovENorm_rychkovPolyWeight_equiv`:
  norm equivalence across admissible Rychkov kernels for exponential and polynomial weights.
* `Distribution.weightedBesovENorm_expWeight_le_rychkovPolyWeight`: exponential-to-polynomial
  weight change.
* `Distribution.weightedBesovENorm_interpol_le`: logarithmic interpolation in `(s, p, q)`.
* `Distribution.exists_weightedBesovENorm_embed_le`:
  Besov embedding `B^{κ, μ}_{p, ∞} ↪ B^{κ', μ'}_{p', ∞}`.
-/

@[expose] public section
noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set TopologicalSpace
open scoped Convolution Distributions ENNReal NNReal Topology

/-! ### Canonical fixed Rychkov kernel -/
namespace TestFunction
/-- Canonical fixed Rychkov admissible kernel of vanishing-moment order `1` on
`EuclideanSpace ℝ (Fin d)`. -/
def stdRychkovKernel (d : ℕ) : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) :=
  Classical.choose (exists_isRychkovKernel d 1)
/-- `stdRychkovKernel d` is a Rychkov admissible kernel of order `1`. -/
theorem isRychkovKernel_stdRychkovKernel (d : ℕ) : IsRychkovKernel 1 (stdRychkovKernel d) :=
  Classical.choose_spec (exists_isRychkovKernel d 1)
end TestFunction

namespace Distribution
local notation "E[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "𝓓R[" d "]" => 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)
local notation "𝓓'R[" d "]" => 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)

/-! ### Private `eLpNorm`, Fatou, and convolution-decay helpers -/
section PrivateHelpers
private lemma eLpNorm_tsum_enorm_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) {g : ℕ → α → ℝ≥0∞} (hg : ∀ ℓ, AEMeasurable (g ℓ) μ) :
    eLpNorm (fun x ↦ ∑' ℓ : ℕ, g ℓ x) p μ ≤ ∑' ℓ : ℕ, eLpNorm (g ℓ) p μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'; have hpr := ENNReal.toReal_pos hp0 hp_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (AEMeasurable.tsum hg).aestronglyMeasurable]
  simp only [eNorm_eq_self]
  have hmono : Monotone fun N x ↦ (∑ ℓ ∈ Finset.range N, g ℓ x) ^ p.toReal := fun _ _ hmn x ↦
    ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono hmn)) hpr.le
  have hiSup (x : α) : (∑' ℓ : ℕ, g ℓ x) ^ p.toReal =
      ⨆ N : ℕ, (∑ ℓ ∈ Finset.range N, g ℓ x) ^ p.toReal := by
    rw [ENNReal.tsum_eq_iSup_nat]
    exact le_antisymm (le_of_tendsto (ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
      (tendsto_atTop_iSup fun _ _ hmn ↦ Finset.sum_le_sum_of_subset (Finset.range_mono hmn)))
      (eventually_atTop.mpr ⟨0, fun N _ ↦ le_iSup _ N⟩)) (iSup_le fun N ↦
        ENNReal.rpow_le_rpow (le_iSup (fun n ↦ ∑ ℓ ∈ Finset.range n, g ℓ x) N) hpr.le)
  rw [show ∫⁻ x, (∑' ℓ : ℕ, g ℓ x) ^ p.toReal ∂μ =
      ⨆ N : ℕ, ∫⁻ x, (∑ ℓ ∈ Finset.range N, g ℓ x) ^ p.toReal ∂μ by
    simp_rw [hiSup]
    exact lintegral_iSup' (fun N ↦ (Finset.aemeasurable_fun_sum _ fun ℓ _ ↦ hg ℓ).pow_const _)
      (Filter.Eventually.of_forall fun x _ _ hmn ↦ hmono hmn x)]
  refine (le_of_tendsto (ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
    (tendsto_atTop_iSup fun _ _ hmn ↦ lintegral_mono fun x ↦ hmono hmn x))
    (eventually_atTop.mpr ⟨0, fun N _ ↦ le_iSup _ N⟩)).trans (iSup_le fun N ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [show (∫⁻ x, (∑ ℓ ∈ Finset.range N, g ℓ x) ^ p.toReal ∂μ) ^ (1 / p.toReal) =
      eLpNorm (∑ ℓ ∈ Finset.range N, g ℓ) p μ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
      (Finset.aemeasurable_sum _ fun ℓ _ ↦ hg ℓ).aestronglyMeasurable]; simp]
  exact (eLpNorm_sum_le hp).trans (sum_le_tsum (Finset.range N))
private lemma eLpNormEssSup_count_eq_iSup {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ≥0∞) : eLpNormEssSup f Measure.count = ⨆ x : α, f x := by
  refine le_antisymm (eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun x ↦ by
    rw [eNorm_eq_self]; exact le_iSup f x)) (iSup_le fun x ↦ ?_); by_contra hx
  have hle := measure_mono (μ := Measure.count) (Set.singleton_subset_iff.mpr
    (show x ∈ {y | ¬‖f y‖ₑ ≤ eLpNormEssSup f Measure.count} by simpa [eNorm_eq_self] using hx))
  rw [ae_iff.mp ae_le_eLpNormEssSup, nonpos_iff_eq_zero,
    Measure.count_singleton' (measurableSet_singleton x)] at hle; exact one_ne_zero hle
private lemma ennreal_rpow_liminf_le {r : ℝ} (hr : 0 < r) (u : ℕ → ℝ≥0∞) :
    (liminf u atTop) ^ r ≤ liminf (fun m ↦ u m ^ r) atTop := by
  rw [liminf_eq, liminf_eq]
  have hsSup : sSup {a : ℝ≥0∞ | ∀ᶠ m in atTop, a ≤ u m} ≤
      (sSup {b : ℝ≥0∞ | ∀ᶠ m in atTop, b ≤ u m ^ r}) ^ (1 / r) := sSup_le fun a ha ↦
    (by rw [← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one] :
      a = (a ^ r) ^ (1 / r)).trans_le <| ENNReal.rpow_le_rpow
        (le_sSup (ha.mono fun _ hm ↦ ENNReal.rpow_le_rpow hm hr.le)) (by positivity)
  exact (ENNReal.rpow_le_rpow hsSup hr.le).trans_eq <| by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one]
private lemma ennreal_const_mul_liminf_le {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ∞)
    (u : ℕ → ℝ≥0∞) : c * liminf u atTop ≤ liminf (fun m ↦ c * u m) atTop := by
  rw [liminf_eq, liminf_eq]
  have hsSup : sSup {a : ℝ≥0∞ | ∀ᶠ m in atTop, a ≤ u m} ≤
      c⁻¹ * sSup {b : ℝ≥0∞ | ∀ᶠ m in atTop, b ≤ c * u m} := sSup_le fun a ha ↦
    (by rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul] : a = c⁻¹ * (c * a)).trans_le <|
      mul_le_mul_right (le_sSup (s := {b : ℝ≥0∞ | ∀ᶠ m in atTop, b ≤ c * u m})
        (ha.mono fun _ hm ↦ mul_le_mul_right hm c)) c⁻¹
  exact (mul_le_mul_right hsSup c).trans_eq
    (by rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hctop, one_mul])
private lemma tsum_int_exp_decay_le {A γ : ℝ} (hA : 0 ≤ A) (hγ : 0 < γ) :
    ∑' k : ℤ, ENNReal.ofReal (A * (2 : ℝ) ^ (-γ * |(k : ℝ)|)) ≤
      ENNReal.ofReal (A * (2 * (1 - (2 : ℝ) ^ (-γ))⁻¹)) := by
  set r : ℝ := (2 : ℝ) ^ (-γ); have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let a : ℤ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (A * (2 : ℝ) ^ (-γ * |(k : ℝ)|))
  have ha_pos (n : ℕ) : a (n : ℤ) = ENNReal.ofReal (A * r ^ n) := by
    dsimp only [a, r]; rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n),
      ← Real.rpow_natCast ((2 : ℝ) ^ (-γ)), ← Real.rpow_mul two_pos.le]
  have ha_neg (n : ℕ) : a (-((n : ℤ) + 1)) = ENNReal.ofReal (A * r ^ (n + 1)) := by
    dsimp only [a, r]; rw [show -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
      Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _),
      ← Real.rpow_natCast ((2 : ℝ) ^ (-γ)), ← Real.rpow_mul two_pos.le]
  have hgeom : ∑' n : ℕ, ENNReal.ofReal (A * r ^ n) = ENNReal.ofReal (A * (1 - r)⁻¹) := by
    simp_rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_pow hr_pos.le, ENNReal.tsum_mul_left,
      ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hr_pos.le,
      ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hr_lt1)]
  have hsplit := tsum_of_nat_of_neg_add_one (f := a)
    (CompleteLattice.summable (f := fun n : ℕ ↦ a n))
    (CompleteLattice.summable (f := fun n : ℕ ↦ a (-((n : ℤ) + 1))))
  calc ∑' k : ℤ, a k = (∑' n : ℕ, a n) + ∑' n : ℕ, a (-((n : ℤ) + 1)) := by simp only [← hsplit]
    _ = (∑' n : ℕ, ENNReal.ofReal (A * r ^ n)) + ∑' n : ℕ, ENNReal.ofReal (A * r ^ (n + 1)) := by
        simp_rw [ha_pos, ha_neg]
    _ ≤ (∑' n : ℕ, ENNReal.ofReal (A * r ^ n)) + ∑' n : ℕ, ENNReal.ofReal (A * r ^ n) :=
        add_le_add_right (tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hr_pos.le hr_lt1.le (Nat.le_succ n)) hA)) _
    _ = ENNReal.ofReal (A * (2 * (1 - r)⁻¹)) := by
        rw [hgeom, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact congrArg ENNReal.ofReal (by ring)
private lemma exists_conv_rychkovBlock_support_and_decay {d L₁ L₂ : ℕ} {φ₀ ψ₀ ψ : 𝓓R[d]}
    (hφ₀ : TestFunction.IsRychkovKernel L₁ φ₀) (hψ : TestFunction.HasVanishingMoments L₂ ψ)
    {r : ℝ≥0∞} (hr : 1 ≤ r) :
    let ψBlock : ℕ → 𝓓R[d] := fun ℓ ↦ if ℓ = 0 then ψ₀ else TestFunction.dyadicRescale ℓ ψ
    ∃ (K M : ℝ), 0 < K ∧ 0 < M ∧
      (∀ (j ℓ : ℕ) (x : E[d]), K ≤ ‖x‖ →
        TestFunction.conv (TestFunction.rychkovBlock φ₀ j) (ψBlock ℓ) x = 0) ∧
      (∀ (j ℓ : ℕ), ℓ ≤ j → eLpNorm (TestFunction.conv (TestFunction.rychkovBlock φ₀ j)
        (ψBlock ℓ) : E[d] → ℝ) r volume ≤ ENNReal.ofReal (M * (2 : ℝ) ^ ((d * ℓ : ℝ) *
          (1 - r.toReal⁻¹)) * (2 : ℝ) ^ (-((L₁ + 1 : ℕ) : ℝ) * ((j - ℓ : ℕ) : ℝ)))) ∧
      (∀ (j ℓ : ℕ), j ≤ ℓ → eLpNorm (TestFunction.conv (TestFunction.rychkovBlock φ₀ j)
        (ψBlock ℓ) : E[d] → ℝ) r volume ≤ ENNReal.ofReal (M * (2 : ℝ) ^ ((d * j : ℝ) *
          (1 - r.toReal⁻¹)) * (2 : ℝ) ^ (-((L₂ + 1 : ℕ) : ℝ) * ((ℓ - j : ℕ) : ℝ)))) := by
  intro ψBlock; have hφ₀_vm := (TestFunction.isRychkovKernel_iff.mp hφ₀).2
  obtain ⟨Rφ₀, hRφ₀⟩ := φ₀.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  obtain ⟨Rφ, hRφ⟩ :=
    (TestFunction.rychkovDiff φ₀).hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  obtain ⟨Rψ₀, hRψ₀⟩ := ψ₀.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  obtain ⟨Rψ, hRψ⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  set R₁ := max (max Rφ₀ Rφ) 0; set R₂ := max (max Rψ₀ Rψ) 0; set K := R₁ + R₂ + 1
  have hsupp (j ℓ : ℕ) (x : E[d]) (hx : K ≤ ‖x‖) :
      TestFunction.conv (TestFunction.rychkovBlock φ₀ j) (ψBlock ℓ) x = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    rcases TestFunction.tsupport_conv_subset _ _ hmem with ⟨u, hu, v, hv, rfl⟩
    have huR : ‖u‖ ≤ R₁ := mem_closedBall_zero_iff.mp <| by
      rcases eq_or_ne j 0 with rfl | hj0
      · exact (hRφ₀.trans (closedBall_subset_closedBall
          ((le_max_left Rφ₀ Rφ).trans (le_max_left _ 0)))) (by simpa using hu)
      · exact TestFunction.tsupport_dyadicRescale_subset_closedBall j
          (hRφ.trans (closedBall_subset_closedBall ((le_max_right Rφ₀ Rφ).trans (le_max_left _ 0))))
          (by simpa [TestFunction.rychkovBlock_def, hj0] using hu)
    have hvR : ‖v‖ ≤ R₂ := mem_closedBall_zero_iff.mp <| by
      rcases eq_or_ne ℓ 0 with rfl | hℓ0
      · exact (hRψ₀.trans (closedBall_subset_closedBall
          ((le_max_left Rψ₀ Rψ).trans (le_max_left _ 0)))) (by simpa [ψBlock] using hv)
      · exact TestFunction.tsupport_dyadicRescale_subset_closedBall ℓ
          (hRψ.trans (closedBall_subset_closedBall ((le_max_right Rψ₀ Rψ).trans (le_max_left _ 0))))
          (by simpa [ψBlock, hℓ0] using hv)
    linarith [(norm_add_le u v).trans (add_le_add huR hvR)]
  obtain ⟨D₁, -, hD₁⟩ :=
    TestFunction.exists_eLpNorm_dyadicRescale_conv_le ψ₀ (TestFunction.rychkovDiff φ₀) hφ₀_vm
  obtain ⟨D₂, -, hD₂⟩ :=
    TestFunction.exists_eLpNorm_dyadicRescale_conv_le ψ (TestFunction.rychkovDiff φ₀) hφ₀_vm
  obtain ⟨D₃, -, hD₃⟩ := TestFunction.exists_eLpNorm_dyadicRescale_conv_le φ₀ ψ hψ
  obtain ⟨D₄, -, hD₄⟩ :=
    TestFunction.exists_eLpNorm_dyadicRescale_conv_le (TestFunction.rychkovDiff φ₀) ψ hψ
  set D₀ := (eLpNorm (TestFunction.conv φ₀ ψ₀ : E[d] → ℝ) r volume).toReal
  have hD₀_fin : eLpNorm (TestFunction.conv φ₀ ψ₀ : E[d] → ℝ) r volume ≠ ∞ :=
    ((TestFunction.conv φ₀ ψ₀).continuous.memLp_of_hasCompactSupport
      (TestFunction.conv φ₀ ψ₀).hasCompactSupport (p := r) (μ := volume)).eLpNorm_ne_top
  set M := max (max (max D₀ D₁) (max D₂ D₃)) (max D₄ 1)
  have hmono_M {D α β : ℝ} (hDM : D ≤ M) : ENNReal.ofReal (D * (2 : ℝ) ^ α * (2 : ℝ) ^ β) ≤
      ENNReal.ofReal (M * (2 : ℝ) ^ α * (2 : ℝ) ^ β) := ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDM (by positivity)) (by positivity))
  have h00 : eLpNorm (TestFunction.conv φ₀ ψ₀ : E[d] → ℝ) r volume ≤ ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal hD₀_fin]; exact ENNReal.ofReal_le_ofReal
      ((le_max_left D₀ D₁).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨K, M, by linarith [le_max_right (max Rφ₀ Rφ) 0, le_max_right (max Rψ₀ Rψ) 0],
    lt_of_lt_of_le zero_lt_one ((le_max_right D₄ 1).trans (le_max_right _ _)), hsupp,
    fun j ℓ hℓj ↦ ?_, fun j ℓ hjℓ ↦ ?_⟩
  · rcases eq_or_ne j 0 with rfl | hj0
    · obtain rfl : ℓ = 0 := Nat.eq_zero_of_le_zero hℓj; simpa [ψBlock] using h00
    · rw [show TestFunction.rychkovBlock φ₀ j = TestFunction.dyadicRescale j
        (TestFunction.rychkovDiff φ₀) by simp [TestFunction.rychkovBlock_def, hj0],
        TestFunction.conv_comm]
      rcases eq_or_ne ℓ 0 with rfl | hℓ0
      · simpa [ψBlock, TestFunction.dyadicRescale_zero] using (hD₁ 0 j (Nat.zero_le j) r hr).trans
          (hmono_M ((le_max_right D₀ D₁).trans ((le_max_left _ _).trans (le_max_left _ _))))
      · simpa [ψBlock, hℓ0] using (hD₂ ℓ j hℓj r hr).trans (hmono_M
          ((le_max_left D₂ D₃).trans ((le_max_right _ _).trans (le_max_left _ _))))
  · rcases eq_or_ne ℓ 0 with rfl | hℓ0
    · obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjℓ; simpa [ψBlock] using h00
    · rcases eq_or_ne j 0 with rfl | hj0
      · simpa [ψBlock, hℓ0, TestFunction.dyadicRescale_zero] using (hD₃ 0 ℓ (Nat.zero_le ℓ) r
          hr).trans (hmono_M ((le_max_right D₂ D₃).trans ((le_max_right _ _).trans
            (le_max_left _ _))))
      · rw [show TestFunction.rychkovBlock φ₀ j = TestFunction.dyadicRescale j
          (TestFunction.rychkovDiff φ₀) by simp [TestFunction.rychkovBlock_def, hj0]]
        simpa [ψBlock, hℓ0] using (hD₄ j ℓ hjℓ r hr).trans (hmono_M
          ((le_max_left D₄ 1).trans (le_max_right _ _)))
private lemma eLpNorm_testConv_le_tsum_of_reproducing {d : ℕ} {φ₀ ψ₀ : 𝓓R[d]}
    {ηBlock : ℕ → 𝓓R[d]} {w : E[d] → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) (f : 𝓓'R[d])
    (j : ℕ) (hrep : ∀ x, Tendsto (fun N ↦ ∑ ℓ ∈ Finset.range (N + 1),
      ((TestFunction.conv (TestFunction.rychkovBlock φ₀ j) (ηBlock ℓ) : E[d] → ℝ)
        ⋆[mul ℝ ℝ, volume] testConv (TestFunction.rychkovBlock ψ₀ ℓ) f) x)
      atTop (𝓝 (testConv (TestFunction.rychkovBlock φ₀ j) f x))) :
    eLpNorm (testConv (TestFunction.rychkovBlock φ₀ j) f) p (weightedVolume w) ≤
      ∑' ℓ : ℕ, eLpNorm ((TestFunction.conv (TestFunction.rychkovBlock φ₀ j) (ηBlock ℓ) : E[d] → ℝ)
        ⋆[mul ℝ ℝ, volume] testConv (TestFunction.rychkovBlock ψ₀ ℓ) f) p (weightedVolume w) := by
  have hmeas (ℓ : ℕ) : AEStronglyMeasurable ((TestFunction.conv (TestFunction.rychkovBlock φ₀ j)
      (ηBlock ℓ) : E[d] → ℝ) ⋆[mul ℝ ℝ, volume] testConv (TestFunction.rychkovBlock ψ₀ ℓ) f)
      (weightedVolume w) := ((TestFunction.conv _ _).continuous.aestronglyMeasurable.convolution
        (mul ℝ ℝ) (continuous_testConv _ f).aestronglyMeasurable).mono_ac
          (withDensity_absolutelyContinuous _ _)
  exact (eLpNorm_mono_eNorm (continuous_testConv _ f).aestronglyMeasurable fun x ↦ by
      rw [eNorm_eq_self]
      exact le_of_tendsto (continuous_eNorm.continuousAt.tendsto.comp (hrep x))
        (eventually_atTop.mpr ⟨0, fun N _ ↦ (eNorm_sum_le _ _).trans
          (sum_le_tsum (Finset.range (N + 1)))⟩)).trans <|
    (eLpNorm_tsum_enorm_le hp hp_top fun ℓ ↦ (hmeas ℓ).eNorm).trans_eq
      (tsum_congr fun ℓ ↦ eLpNorm_eNorm _ (hmeas ℓ))
private lemma eLpNorm_le_of_support_closedBall {d : ℕ} {g : E[d] → ℝ} (hg : Continuous g)
    {R B : ℝ} (hB : 0 ≤ B) (hsupp : tsupport g ⊆ closedBall 0 R) (hpt : ∀ x, |g x| ≤ B)
    {p' : ℝ≥0∞} (hp' : 1 ≤ p') :
    eLpNorm g p' volume ≤ ENNReal.ofReal (max 1 (volume.real (closedBall (0 : E[d]) R)) * B) := by
  set S := closedBall (0 : E[d]) R; set Vp := max 1 (volume.real S)
  have hVp : 1 ≤ Vp := le_max_left 1 _
  rcases eq_or_ne p' ∞ with rfl | hp'_top
  · rw [eLpNorm_exponent_top hg.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal ((hpt x).trans (le_mul_of_one_le_left hB hVp)))
  · have hp'0 : p' ≠ 0 := (zero_lt_one.trans_le hp').ne'
    have hp'_r : 1 ≤ p'.toReal := by simpa using ENNReal.toReal_mono hp'_top hp'
    have hp'_pos : 0 < p'.toReal := zero_lt_one.trans_le hp'_r
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp'0 hp'_top hg.aestronglyMeasurable]
    have hlint : ∫⁻ x, ‖g x‖ₑ ^ p'.toReal ≤ ENNReal.ofReal B ^ p'.toReal * volume S :=
      (lintegral_mono (g := S.indicator (fun _ ↦ ENNReal.ofReal B ^ p'.toReal)) fun x ↦ by
        by_cases hx : x ∈ S
        · rw [Set.indicator_of_mem hx, Real.eNorm_eq_ofReal_abs]
          exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hpt x)) hp'_pos.le
        · have h0 : g x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h)
          rw [Set.indicator_of_notMem hx, h0, eNorm_zero,
            ENNReal.zero_rpow_of_pos hp'_pos]).trans_eq
        (by rw [lintegral_indicator isClosed_closedBall.measurableSet, setLIntegral_const])
    have hvol_pow : volume S ^ (1 / p'.toReal) ≤ ENNReal.ofReal Vp := by
      rw [← ENNReal.ofReal_toReal measure_closedBall_lt_top.ne, ← Measure.real_def,
        ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_; rcases le_total (volume.real S) 1 with hle | hge
      · exact (Real.rpow_le_one measureReal_nonneg hle (by positivity)).trans hVp
      · exact (Real.rpow_le_rpow_of_exponent_le hge (div_le_one_of_le₀ hp'_r hp'_pos.le)).trans
          (by rw [Real.rpow_one]; exact le_max_right 1 _)
    refine (ENNReal.rpow_le_rpow hlint (by positivity)).trans <| (by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp'_pos.ne', ENNReal.rpow_one] : _ = ENNReal.ofReal B * _).trans_le <|
      (mul_le_mul_right hvol_pow _).trans_eq (by rw [← ENNReal.ofReal_mul hB, mul_comm])
end PrivateHelpers
/-! ### Extended weighted Besov norm and basic algebraic properties -/
section BasicDefs
variable {d : ℕ} (φ₀ : 𝓓R[d]) (w : E[d] → ℝ)
/-- The `j`-th dyadic weighted Besov term `2^{js} ‖φ_j ⋆ f‖_{L^p(w)}` for a distribution `f` on
`EuclideanSpace ℝ (Fin d)`. -/
def weightedBesovTerm (s : ℝ) (p : ℝ≥0∞) (f : 𝓓'R[d]) (j : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) *
    eLpNorm (testConv (TestFunction.rychkovBlock φ₀ j) f) p (weightedVolume w)
theorem weightedBesovTerm_def (s : ℝ) (p : ℝ≥0∞) (f : 𝓓'R[d]) (j : ℕ) :
    weightedBesovTerm φ₀ w s p f j = ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) *
      eLpNorm (testConv (TestFunction.rychkovBlock φ₀ j) f) p (weightedVolume w) := rfl
/-- Extended weighted Besov norm `‖f‖_{B^{s, w}_{p, q}(φ₀)}` in `ℝ≥0∞`. -/
def weightedBesovENorm (s : ℝ) (p q : ℝ≥0∞) (f : 𝓓'R[d]) : ℝ≥0∞ :=
  if q = ∞ then ⨆ j : ℕ, weightedBesovTerm φ₀ w s p f j else if q = 0 then 0
  else (∑' j : ℕ, weightedBesovTerm φ₀ w s p f j ^ q.toReal) ^ (1 / q.toReal)
theorem weightedBesovENorm_def (s : ℝ) (p q : ℝ≥0∞) (f : 𝓓'R[d]) :
    weightedBesovENorm φ₀ w s p q f = if q = ∞ then ⨆ j : ℕ, weightedBesovTerm φ₀ w s p f j
      else if q = 0 then 0
      else (∑' j : ℕ, weightedBesovTerm φ₀ w s p f j ^ q.toReal) ^ (1 / q.toReal) := rfl
/-- Membership predicate for the weighted Besov space `B^{s, w}_{p, q}(φ₀)`. -/
def MemWeightedBesov (s : ℝ) (p q : ℝ≥0∞) (f : 𝓓'R[d]) : Prop :=
  weightedBesovENorm φ₀ w s p q f < ∞
@[simp, grind =] theorem memWeightedBesov_iff (s : ℝ) (p q : ℝ≥0∞) (f : 𝓓'R[d]) :
    MemWeightedBesov φ₀ w s p q f ↔ weightedBesovENorm φ₀ w s p q f < ∞ := Iff.rfl
@[simp, grind =] theorem weightedBesovENorm_top (s : ℝ) (p : ℝ≥0∞) (f : 𝓓'R[d]) :
    weightedBesovENorm φ₀ w s p ∞ f = ⨆ j : ℕ, weightedBesovTerm φ₀ w s p f j := by
  simp [weightedBesovENorm_def]
@[simp, grind =] theorem weightedBesovENorm_zero_exp (s : ℝ) (p : ℝ≥0∞) (f : 𝓓'R[d]) :
    weightedBesovENorm φ₀ w s p 0 f = 0 := by simp [weightedBesovENorm_def]
theorem weightedBesovENorm_of_ne_zero_ne_top (s : ℝ) (p : ℝ≥0∞) {q : ℝ≥0∞}
    (hq0 : q ≠ 0) (hq_top : q ≠ ∞) (f : 𝓓'R[d]) :
    weightedBesovENorm φ₀ w s p q f =
      (∑' j : ℕ, weightedBesovTerm φ₀ w s p f j ^ q.toReal) ^ (1 / q.toReal) := by
  simp [weightedBesovENorm_def, hq0, hq_top]
/-- The extended weighted Besov norm equals the `ℓ^q(ℕ)` `eLpNorm` of `weightedBesovTerm` with
respect to `Measure.count`. -/
theorem weightedBesovENorm_eq_eLpNorm_count (s : ℝ) (p q : ℝ≥0∞) (f : 𝓓'R[d]) :
    weightedBesovENorm φ₀ w s p q f = eLpNorm (weightedBesovTerm φ₀ w s p f) q Measure.count := by
  rcases eq_or_ne q ∞ with rfl | hq_top
  · rw [weightedBesovENorm_top, eLpNorm_exponent_top (Measurable.aestronglyMeasurable
      (measurable_of_countable _)), eLpNormEssSup_count_eq_iSup]
  · rcases eq_or_ne q 0 with rfl | hq0
    · rw [weightedBesovENorm_zero_exp,
        eLpNorm_exponent_zero (Measurable.aestronglyMeasurable (measurable_of_countable _))]
    · rw [weightedBesovENorm_of_ne_zero_ne_top _ _ _ _ hq0 hq_top,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top
          (Measurable.aestronglyMeasurable (measurable_of_countable _)), lintegral_count]; simp
@[simp, grind =] theorem weightedBesovTerm_zero (s : ℝ) (p : ℝ≥0∞) (j : ℕ) :
    weightedBesovTerm φ₀ w s p 0 j = 0 := by simp [weightedBesovTerm_def]
@[simp, grind =] theorem weightedBesovENorm_zero (s : ℝ) (p q : ℝ≥0∞) :
    weightedBesovENorm φ₀ w s p q 0 = 0 := by
  rw [weightedBesovENorm_eq_eLpNorm_count,
    show weightedBesovTerm φ₀ w s p 0 = 0 from funext fun j ↦ weightedBesovTerm_zero φ₀ w s p j,
    eLpNorm_zero]
@[simp, grind =] theorem weightedBesovTerm_neg (s : ℝ) (p : ℝ≥0∞) (f : 𝓓'R[d]) (j : ℕ) :
    weightedBesovTerm φ₀ w s p (-f) j = weightedBesovTerm φ₀ w s p f j := by
  rw [weightedBesovTerm_def, weightedBesovTerm_def,
    show testConv (TestFunction.rychkovBlock φ₀ j) (-f) =
      -testConv (TestFunction.rychkovBlock φ₀ j) f by
        rw [← neg_one_smul ℝ f, testConv_smul, neg_one_smul], eLpNorm_neg]
@[simp, grind =] theorem weightedBesovENorm_neg (s : ℝ) (p q : ℝ≥0∞) (f : 𝓓'R[d]) :
    weightedBesovENorm φ₀ w s p q (-f) = weightedBesovENorm φ₀ w s p q f := by
  rw [weightedBesovENorm_eq_eLpNorm_count, weightedBesovENorm_eq_eLpNorm_count]
  congr 1; funext j; exact weightedBesovTerm_neg φ₀ w s p f j
/-- Positive homogeneity of `weightedBesovTerm` under real scalar multiplication. -/
theorem weightedBesovTerm_smul (s : ℝ) (p : ℝ≥0∞) (c : ℝ) (f : 𝓓'R[d]) (j : ℕ) :
    weightedBesovTerm φ₀ w s p (c • f) j = ‖c‖ₑ * weightedBesovTerm φ₀ w s p f j := by
  rw [weightedBesovTerm_def, weightedBesovTerm_def, testConv_smul, eLpNorm_const_smul]; ring
/-- Positive homogeneity of `weightedBesovENorm` under real scalar multiplication for `0 < q`. -/
theorem weightedBesovENorm_smul (s : ℝ) (p : ℝ≥0∞) {q : ℝ≥0∞} (hq : 0 < q) (c : ℝ) (f : 𝓓'R[d]) :
    weightedBesovENorm φ₀ w s p q (c • f) = ‖c‖ₑ * weightedBesovENorm φ₀ w s p q f := by
  rcases eq_or_ne q ∞ with rfl | hq_top
  · simp only [weightedBesovENorm_top, weightedBesovTerm_smul, ENNReal.mul_iSup]
  · have hqr := ENNReal.toReal_pos hq.ne' hq_top
    rw [weightedBesovENorm_of_ne_zero_ne_top _ _ _ _ hq.ne' hq_top,
      weightedBesovENorm_of_ne_zero_ne_top _ _ _ _ hq.ne' hq_top]
    simp_rw [weightedBesovTerm_smul, ENNReal.mul_rpow_of_nonneg _ _ hqr.le, ENNReal.tsum_mul_left,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / q.toReal), ← ENNReal.rpow_mul,
      mul_one_div_cancel hqr.ne', ENNReal.rpow_one]
/-- Triangle inequality for `weightedBesovTerm` when `1 ≤ p`. -/
theorem weightedBesovTerm_add_le (s : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) (f g : 𝓓'R[d]) (j : ℕ) :
    weightedBesovTerm φ₀ w s p (f + g) j ≤
      weightedBesovTerm φ₀ w s p f j + weightedBesovTerm φ₀ w s p g j := by
  rw [weightedBesovTerm_def, weightedBesovTerm_def, weightedBesovTerm_def, testConv_add, ← mul_add]
  gcongr; exact eLpNorm_add_le hp
/-- Triangle inequality for `weightedBesovENorm` when `1 ≤ p` and `1 ≤ q`. -/
theorem weightedBesovENorm_add_le (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (f g : 𝓓'R[d]) :
    weightedBesovENorm φ₀ w s p q (f + g) ≤
      weightedBesovENorm φ₀ w s p q f + weightedBesovENorm φ₀ w s p q g := by
  rw [weightedBesovENorm_eq_eLpNorm_count, weightedBesovENorm_eq_eLpNorm_count,
    weightedBesovENorm_eq_eLpNorm_count]
  exact (eLpNorm_mono_eNorm (Measurable.aestronglyMeasurable (measurable_of_countable _)) fun j ↦ by
    simpa [eNorm_eq_self] using weightedBesovTerm_add_le φ₀ w s hp f g j).trans (eLpNorm_add_le hq)
/-- Subtraction triangle inequality for `weightedBesovENorm` when `1 ≤ p` and `1 ≤ q`. -/
theorem weightedBesovENorm_sub_le (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (f g : 𝓓'R[d]) :
    weightedBesovENorm φ₀ w s p q (f - g) ≤
      weightedBesovENorm φ₀ w s p q f + weightedBesovENorm φ₀ w s p q g := by
  rw [sub_eq_add_neg, ← weightedBesovENorm_neg φ₀ w s p q g]
  exact weightedBesovENorm_add_le φ₀ w s hp hq f (-g)
/-- Each individual dyadic term is bounded by the full weighted Besov extended norm when `0 < q`. -/
theorem weightedBesovTerm_le_weightedBesovENorm (s : ℝ) (p : ℝ≥0∞) {q : ℝ≥0∞} (hq : 0 < q)
    (f : 𝓓'R[d]) (j : ℕ) : weightedBesovTerm φ₀ w s p f j ≤ weightedBesovENorm φ₀ w s p q f := by
  rcases eq_or_ne q ∞ with rfl | hq_top
  · rw [weightedBesovENorm_top]; exact le_iSup _ j
  · have hqr := ENNReal.toReal_pos hq.ne' hq_top
    rw [weightedBesovENorm_of_ne_zero_ne_top _ _ _ _ hq.ne' hq_top]
    exact (by rw [← ENNReal.rpow_mul, mul_one_div_cancel hqr.ne', ENNReal.rpow_one] :
        weightedBesovTerm φ₀ w s p f j =
          (weightedBesovTerm φ₀ w s p f j ^ q.toReal) ^ (1 / q.toReal)).trans_le <|
      ENNReal.rpow_le_rpow (le_tsum (f := fun k ↦ weightedBesovTerm φ₀ w s p f k ^ q.toReal) j)
        (by positivity)

/-- Monotonicity of `weightedBesovENorm` in the fine index `0 < q₁ ≤ q₂`. -/
theorem weightedBesovENorm_mono_q (s : ℝ) (p : ℝ≥0∞) {q₁ q₂ : ℝ≥0∞}
    (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) (f : 𝓓'R[d]) :
    weightedBesovENorm φ₀ w s p q₂ f ≤ weightedBesovENorm φ₀ w s p q₁ f := by
  rcases eq_or_ne q₂ ∞ with rfl | hq₂_top
  · rw [weightedBesovENorm_top]
    exact iSup_le fun j ↦ weightedBesovTerm_le_weightedBesovENorm φ₀ w s p hq₁ f j
  · have hq₁_top : q₁ ≠ ∞ := ne_top_of_le_ne_top hq₂_top hq
    have hq₂0 : 0 < q₂ := hq₁.trans_le hq; have hq₁_r := ENNReal.toReal_pos hq₁.ne' hq₁_top
    have hq₂_r := ENNReal.toReal_pos hq₂0.ne' hq₂_top; have hle_r := ENNReal.toReal_mono hq₂_top hq
    rw [weightedBesovENorm_of_ne_zero_ne_top _ _ _ _ hq₂0.ne' hq₂_top,
      weightedBesovENorm_of_ne_zero_ne_top _ _ _ _ hq₁.ne' hq₁_top]
    set M := (∑' j : ℕ, weightedBesovTerm φ₀ w s p f j ^ q₁.toReal) ^ (1 / q₁.toReal)
    rcases eq_or_ne M 0 with hM0 | hM0
    · have hzero (j : ℕ) : weightedBesovTerm φ₀ w s p f j = 0 := le_antisymm
        ((weightedBesovTerm_le_weightedBesovENorm φ₀ w s p hq₁ f j).trans_eq <| by
          rw [weightedBesovENorm_of_ne_zero_ne_top _ _ _ _ hq₁.ne' hq₁_top]; exact hM0) zero_le
      simp [hzero, ENNReal.zero_rpow_of_pos hq₂_r, ENNReal.zero_rpow_of_pos (inv_pos.mpr hq₂_r)]
    · rcases eq_or_ne M ∞ with hMtop | hMtop
      · rw [hMtop]; exact le_top
      · have hsum_eq : ∑' j : ℕ, weightedBesovTerm φ₀ w s p f j ^ q₁.toReal = M ^ q₁.toReal := by
          dsimp only [M]; rw [← ENNReal.rpow_mul, one_div_mul_cancel hq₁_r.ne', ENNReal.rpow_one]
        have hterm_le (j : ℕ) : weightedBesovTerm φ₀ w s p f j ≤ M := by
          have := weightedBesovTerm_le_weightedBesovENorm φ₀ w s p hq₁ f j
          rwa [weightedBesovENorm_of_ne_zero_ne_top _ _ _ _ hq₁.ne' hq₁_top] at this
        refine (ENNReal.rpow_le_rpow ((tsum_congr fun j ↦ (ENNReal.rpow_add_of_nonneg _ _
          (sub_nonneg.mpr hle_r) hq₁_r.le).symm.trans (by rw [sub_add_cancel])).symm.trans_le <|
          (tsum_le_tsum fun j ↦ mul_le_mul_left (ENNReal.rpow_le_rpow (hterm_le j)
            (sub_nonneg.mpr hle_r)) _).trans_eq <| by rw [ENNReal.tsum_mul_left, hsum_eq,
              ← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hle_r) hq₁_r.le,
              sub_add_cancel]) (by positivity)).trans_eq <| by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hq₂_r.ne', ENNReal.rpow_one]

/-- Monotonicity of `weightedBesovENorm` in the smoothness index `s₁ ≤ s₂`. -/
theorem weightedBesovENorm_mono_s {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (p q : ℝ≥0∞) (f : 𝓓'R[d]) :
    weightedBesovENorm φ₀ w s₁ p q f ≤ weightedBesovENorm φ₀ w s₂ p q f := by
  rw [weightedBesovENorm_eq_eLpNorm_count, weightedBesovENorm_eq_eLpNorm_count]
  refine eLpNorm_mono_eNorm (Measurable.aestronglyMeasurable (measurable_of_countable _)) fun j ↦ ?_
  rw [eNorm_eq_self, eNorm_eq_self, weightedBesovTerm_def, weightedBesovTerm_def]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg j)))) _
end BasicDefs

section BasicWeightAndDefinite
variable {d : ℕ}

/-- Monotonicity of `weightedBesovENorm` under pointwise weight domination `w₁ x ≤ C * w₂ x`. -/
theorem weightedBesovENorm_mono_weight (φ₀ : 𝓓R[d]) {w₁ w₂ : E[d] → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ x, w₁ x ≤ C * w₂ x) (s : ℝ) (p : ℝ≥0∞) {q : ℝ≥0∞} (hq : 0 < q) (f : 𝓓'R[d]) :
    weightedBesovENorm φ₀ w₁ s p q f ≤
      ENNReal.ofReal (C ^ (1 / p.toReal)) * weightedBesovENorm φ₀ w₂ s p q f := by
  have hterm (j : ℕ) : weightedBesovTerm φ₀ w₁ s p f j ≤
      ENNReal.ofReal (C ^ (1 / p.toReal)) * weightedBesovTerm φ₀ w₂ s p f j := by
    rw [weightedBesovTerm_def, weightedBesovTerm_def, mul_left_comm]
    gcongr; exact eLpNorm_weightedVolume_mono_weight hC hle _
  rcases eq_or_ne q ∞ with rfl | hq_top
  · rw [weightedBesovENorm_top, weightedBesovENorm_top, ENNReal.mul_iSup]; exact iSup_mono hterm
  · have hqr := ENNReal.toReal_pos hq.ne' hq_top
    rw [weightedBesovENorm_of_ne_zero_ne_top _ _ _ _ hq.ne' hq_top,
      weightedBesovENorm_of_ne_zero_ne_top _ _ _ _ hq.ne' hq_top]
    exact (ENNReal.rpow_le_rpow (tsum_le_tsum fun j ↦ ENNReal.rpow_le_rpow (hterm j) hqr.le)
      (by positivity)).trans_eq <| by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hqr.le, ENNReal.tsum_mul_left,
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / q.toReal),
          ← ENNReal.rpow_mul, mul_one_div_cancel hqr.ne', ENNReal.rpow_one]

/-- Monotonicity of `weightedBesovENorm` in the exponential weight parameter `μ₁ ≤ μ₂`. -/
theorem weightedBesovENorm_expWeight_mono (φ₀ : 𝓓R[d]) {μ₁ μ₂ : ℝ} (hμ : μ₁ ≤ μ₂)
    (s : ℝ) (p : ℝ≥0∞) {q : ℝ≥0∞} (hq : 0 < q) (f : 𝓓'R[d]) :
    weightedBesovENorm φ₀ (expWeight μ₂) s p q f ≤
      weightedBesovENorm φ₀ (expWeight μ₁) s p q f := by
  have h := weightedBesovENorm_mono_weight φ₀ (C := 1) zero_le_one
    (fun x ↦ (expWeight_anti hμ x).trans_eq (one_mul _).symm) s p hq f
  rwa [Real.one_rpow, ENNReal.ofReal_one, one_mul] at h

/-- Definiteness of `weightedBesovENorm`: if `∫ φ₀ ≠ 0`, `w > 0` is `AEMeasurable`, `0 < p`,
`0 < q`, and `weightedBesovENorm φ₀ w s p q f = 0`, then `f = 0`. -/
theorem eq_zero_of_weightedBesovENorm_eq_zero {φ₀ : 𝓓R[d]} (hφ₀ : ∫ x, φ₀ x ≠ 0)
    {w : E[d] → ℝ} (hw : AEMeasurable w volume) (hw_pos : ∀ x, 0 < w x)
    {s : ℝ} {p q : ℝ≥0∞} (hp : 0 < p) (hq : 0 < q) {f : 𝓓'R[d]}
    (hf : weightedBesovENorm φ₀ w s p q f = 0) : f = 0 := by
  have hconv_zero (j : ℕ) : testConv (TestFunction.rychkovBlock φ₀ j) f = 0 := by
    have hterm0 : weightedBesovTerm φ₀ w s p f j = 0 := le_antisymm
      ((weightedBesovTerm_le_weightedBesovENorm φ₀ w s p hq f j).trans_eq hf) zero_le
    rw [weightedBesovTerm_def, mul_eq_zero] at hterm0
    have hae_w := (eLpNorm_eq_zero_iff hp.ne').mp
      (hterm0.resolve_left (ENNReal.ofReal_pos.mpr (by positivity)).ne')
    exact (Continuous.ae_eq_iff_eq volume (continuous_testConv _ f) continuous_zero).mp <| by
      rw [Filter.EventuallyEq, weightedVolume_def, ae_withDensity_iff' hw.ennreal_ofReal] at hae_w
      filter_upwards [hae_w] with x hx; exact hx (ENNReal.ofReal_pos.mpr (hw_pos x)).ne'
  obtain ⟨ψ₀, ψ, -, -, -, hrep, -⟩ := TestFunction.exists_localReproducingFormula 0 hφ₀
  ext χ; have hlim := hrep f χ
  have hconst : (fun N ↦ ∑ j ∈ Finset.range (N + 1), ∫ x, testConv (TestFunction.conv
      (TestFunction.rychkovBlock φ₀ j) (if j = 0 then ψ₀ else TestFunction.dyadicRescale j ψ)) f
      x * χ x) = fun _ ↦ (0 : ℝ) := by
    funext N; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hzero_fn (x : E[d]) : testConv (TestFunction.conv (TestFunction.rychkovBlock φ₀ j)
        (if j = 0 then ψ₀ else TestFunction.dyadicRescale j ψ)) f x = 0 := by
      rw [TestFunction.conv_comm, ← testConv_conv, hconv_zero j]; simp
    simp_rw [hzero_fn, zero_mul, integral_zero]
  rw [hconst] at hlim; exact tendsto_nhds_unique hlim tendsto_const_nhds
end BasicWeightAndDefinite
/-! ### Discrete Young inequality on $\ell^q(\mathbb{N})$ -/
section DiscreteYoung
/-- Discrete Young convolution inequality on `ℓ^q(ℕ)`: if `1 ≤ q ≤ ∞`, `a : ℤ → ℝ≥0∞`, and
`b, c : ℕ → ℝ≥0∞` satisfy `b j ≤ ∑' ℓ, a (j - ℓ) * c ℓ` for all `j : ℕ`, then
`‖b‖_{ℓ^q(ℕ)} ≤ (∑' k : ℤ, a k) * ‖c‖_{ℓ^q(ℕ)}`. -/
theorem ellq_le_of_le_tsum_sub {q : ℝ≥0∞} (hq : 1 ≤ q) {a : ℤ → ℝ≥0∞} {b c : ℕ → ℝ≥0∞}
    (h : ∀ j : ℕ, b j ≤ ∑' ℓ : ℕ, a ((j : ℤ) - (ℓ : ℤ)) * c ℓ) :
    eLpNorm b q Measure.count ≤ (∑' k : ℤ, a k) * eLpNorm c q Measure.count := by
  let cZ : ℤ → ℝ≥0∞ := fun z ↦ if 0 ≤ z then c z.toNat else 0
  let bZ : ℤ → ℝ≥0∞ := fun z ↦ if 0 ≤ z then b z.toNat else 0
  have hpt (z : ℤ) : bZ z ≤ (a ⋆ₗ[Measure.count] cZ) z := by
    by_cases hz : 0 ≤ z
    · simp only [bZ, hz, ↓reduceIte, lconvolution_def, lintegral_count]; refine (h z.toNat).trans ?_
      calc ∑' ℓ : ℕ, a ((z.toNat : ℤ) - (ℓ : ℤ)) * c ℓ
          = ∑' ℓ : ℕ, a (z - (ℓ : ℤ)) * cZ (-(z - (ℓ : ℤ)) + z) := tsum_congr fun ℓ ↦ by
            rw [Int.toNat_of_nonneg hz, show -(z - (ℓ : ℤ)) + z = (ℓ : ℤ) by abel]; simp [cZ]
        _ ≤ ∑' k : ℤ, a k * cZ (-k + z) := tsum_comp_le_tsum_of_injective
            (fun _ _ heq ↦ Int.ofNat.inj (sub_right_inj.mp heq)) (fun k ↦ a k * cZ (-k + z))
    · simp [bZ, hz]
  have heq_norm (u : ℕ → ℝ≥0∞) :
      eLpNorm (fun z : ℤ ↦ if 0 ≤ z then u z.toNat else 0) q Measure.count =
        eLpNorm u q Measure.count := by
    rcases eq_or_ne q ∞ with rfl | hq_top
    · rw [eLpNorm_exponent_top (Measurable.aestronglyMeasurable (measurable_of_countable _)),
        eLpNorm_exponent_top (Measurable.aestronglyMeasurable (measurable_of_countable _)),
        eLpNormEssSup_count_eq_iSup, eLpNormEssSup_count_eq_iSup]
      refine le_antisymm (iSup_le fun z ↦ ?_) (iSup_le fun j ↦ le_iSup_of_le (j : ℤ) (by simp))
      by_cases hz : 0 ≤ z; · simp only [hz, ↓reduceIte]; exact le_iSup u z.toNat
      · simp [hz]
    · have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'; have hqr := ENNReal.toReal_pos hq0 hq_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top
          (Measurable.aestronglyMeasurable (measurable_of_countable _)),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top
          (Measurable.aestronglyMeasurable (measurable_of_countable _)),
        lintegral_count, lintegral_count]; congr 1; simp only [eNorm_eq_self]
      have hsupp : Function.support (fun z : ℤ ↦ (if 0 ≤ z then u z.toNat else 0) ^ q.toReal) ⊆
          Set.range (fun n : ℕ ↦ (n : ℤ)) := fun z hz ↦ by
        rw [Function.mem_support] at hz; by_cases hzn : 0 ≤ z
        · exact ⟨z.toNat, Int.toNat_of_nonneg hzn⟩
        · simp [hzn, ENNReal.zero_rpow_of_pos hqr] at hz
      rw [← tsum_subtype_eq_of_support_subset hsupp]
      let e : ℕ ≃ Set.range (fun n : ℕ ↦ (n : ℤ)) := Equiv.ofBijective (fun n ↦ ⟨(n : ℤ), ⟨n, rfl⟩⟩)
        ⟨fun _ _ h ↦ Int.ofNat.inj (Subtype.ext_iff.mp h), fun ⟨_, n, hn⟩ ↦ ⟨n, Subtype.ext hn⟩⟩
      rw [← e.tsum_eq]
      exact tsum_congr fun n ↦ by have he : (e n : ℤ) = (n : ℤ) := rfl; simp [he]
  have hyoung := eLpNorm_lconvolution_le (μ := (Measure.count : Measure ℤ)) (f := a) (g := cZ)
    (p := 1) (q := q) (r := q) le_rfl hq (by simp)
    (Measurable.aemeasurable (measurable_of_countable a))
    (Measurable.aemeasurable (measurable_of_countable cZ))
  have ha1 : eLpNorm a 1 (Measure.count : Measure ℤ) = ∑' k : ℤ, a k := by
    rw [eLpNorm_one_eq_lintegral_eNorm
      (Measurable.aestronglyMeasurable (measurable_of_countable a)), lintegral_count]; simp
  rw [← heq_norm b, ← heq_norm c, ← ha1]
  exact (eLpNorm_mono_eNorm (Measurable.aestronglyMeasurable (measurable_of_countable bZ))
    fun z ↦ by simpa [eNorm_eq_self] using hpt z).trans hyoung
end DiscreteYoung
/-! ### Completeness of weighted Besov spaces -/
section Completeness
variable {d : ℕ}
private lemma conv_reflect_dyadicRescale_bound {L : ℕ} {ψ : 𝓓R[d]}
    (hψ : TestFunction.HasVanishingMoments L ψ) {R : ℝ}
    (hψR : tsupport (ψ : E[d] → ℝ) ⊆ closedBall 0 R) {χ : 𝓓R[d]} {N : ℝ}
    (hχ : ∀ z, ‖iteratedFDeriv ℝ (L + 1) (χ : E[d] → ℝ) z‖ ≤ N) (j : ℕ) (x : E[d]) :
    |TestFunction.conv (TestFunction.reflect (TestFunction.dyadicRescale j ψ)) χ x| ≤
      ((L + 1).factorial : ℝ)⁻¹ * R ^ (L + 1) * (∫ y, |ψ y|) *
        (2 : ℝ) ^ (-((L + 1 : ℕ) : ℝ) * (j : ℝ)) * N := by
  have hchange : TestFunction.conv (TestFunction.reflect (TestFunction.dyadicRescale j ψ)) χ x =
      ∫ y, (TestFunction.reflect ψ) y * χ (x - ((2 : ℝ) ^ j)⁻¹ • y) := by
    rw [TestFunction.reflect_dyadicRescale, TestFunction.conv_apply_eq_integral,
      show (fun t ↦ TestFunction.dyadicRescale j (TestFunction.reflect ψ) t * χ (x - t)) =
        fun t ↦ (2 : ℝ) ^ (d * j) * (TestFunction.reflect ψ ((2 : ℝ) ^ j • t) *
          χ (x - ((2 : ℝ) ^ j)⁻¹ • ((2 : ℝ) ^ j • t))) by
        ext t; rw [TestFunction.dyadicRescale_apply, inv_smul_smul₀ (by positivity)]; ring,
      integral_const_mul, Measure.integral_comp_smul volume
        (fun y ↦ TestFunction.reflect ψ y * χ (x - ((2 : ℝ) ^ j)⁻¹ • y)) ((2 : ℝ) ^ j)]
    simp only [finrank_euclideanSpace_fin, smul_eq_mul, abs_inv, abs_pow, abs_two, ← pow_mul,
      mul_comm j d]; rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hvm_ref : TestFunction.HasVanishingMoments L (TestFunction.reflect ψ) := by
    rw [TestFunction.hasVanishingMoments_iff]; intro r hr
    rw [show (fun x ↦ TestFunction.monomial r x * TestFunction.reflect ψ x) =
        fun x ↦ (-1 : ℝ) ^ (∑ i, r i) * (TestFunction.monomial r (-x) * ψ (-x)) by
        ext y; rw [TestFunction.reflect_apply, ← neg_one_smul ℝ y, TestFunction.monomial_smul,
          ← mul_assoc, ← mul_assoc, ← mul_pow, show (-1 : ℝ) * (-1 : ℝ) = 1 by norm_num,
          one_pow, one_mul],
      integral_const_mul, integral_neg_eq_self (fun y ↦ TestFunction.monomial r y * ψ y) volume,
      TestFunction.hasVanishingMoments_iff.mp hψ r hr, mul_zero]
  have hsupp_ref : tsupport (TestFunction.reflect ψ : E[d] → ℝ) ⊆ closedBall 0 R := by
    rw [TestFunction.tsupport_reflect]; intro y hy; rw [Set.mem_neg] at hy
    rw [mem_closedBall_zero_iff, ← norm_neg]; exact mem_closedBall_zero_iff.mp (hψR hy)
  have hpow : (((2 : ℝ) ^ j)⁻¹) ^ (L + 1) = (2 : ℝ) ^ (-((L + 1 : ℕ) : ℝ) * (j : ℝ)) := by
    rw [inv_pow, ← pow_mul, mul_comm j (L + 1), ← Real.rpow_natCast,
      ← Real.rpow_neg (by positivity), Nat.cast_mul, neg_mul]
  rw [hchange]
  have hbound := TestFunction.abs_integral_mul_comp_le_of_hasVanishingMoments hvm_ref hsupp_ref
    (χ.contDiff.of_le (by exact_mod_cast le_top)) (x := x) (h := ((2 : ℝ) ^ j)⁻¹) (M := N)
    (by positivity) (fun z _ ↦ hχ z)
  rw [show ∫ y, |TestFunction.reflect ψ y| = ∫ y, |ψ y| from by
    simp_rw [TestFunction.reflect_apply]; exact integral_neg_eq_self (fun y ↦ |ψ y|) volume,
    hpow] at hbound; exact hbound.trans_eq (by ring)

private lemma eLpNorm_indicator_closedBall_le_weightedVolume {d : ℕ} {w : E[d] → ℝ}
    (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {B : Set (E[d])} (hB : IsClosed B) {m : ℝ} (hm_pos : 0 < m) (hm_min : ∀ x ∈ B, m ≤ w x)
    {F : E[d] → ℝ} (hF : Continuous F) :
    eLpNorm (B.indicator F) p volume ≤
      ENNReal.ofReal (m ^ (-(1 / p.toReal))) * eLpNorm F p (weightedVolume w) := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp only [ENNReal.toReal_top, div_zero, neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
      eLpNorm_weightedVolume_top_eq hw_cont.measurable.aemeasurable hw_pos]
    exact eLpNorm_mono_eNorm (hF.aestronglyMeasurable.indicator hB.measurableSet) fun x ↦ by
      by_cases hx : x ∈ B <;> simp [hx]
  · rw [eLpNorm_weightedVolume_eq_mul_rpow hw_cont.measurable.aemeasurable hw_pos
      (zero_lt_one.trans_le hp) hp_top]
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p
      (hF.aestronglyMeasurable.indicator hB.measurableSet) (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx, eNorm_mul,
        Real.eNorm_eq_ofReal (Real.rpow_nonneg (hw_pos x).le _),
        ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hm_pos.le _)]
      have h1 : 1 ≤ m ^ (-(1 / p.toReal)) * w x ^ (1 / p.toReal) := by
        rw [Real.rpow_neg hm_pos.le, inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos hm_pos _)]
        exact Real.rpow_le_rpow hm_pos.le (hm_min x hx) (by positivity)
      exact (one_mul _).symm.trans_le (mul_le_mul_left (ENNReal.one_le_ofReal.mpr h1) ‖F x‖ₑ)
    · simp [Set.indicator_of_notMem hx]

private lemma exists_dist_pairing_le_weightedBesovENorm {φ₀ : 𝓓R[d]} (hφ₀ : ∫ x, φ₀ x ≠ 0)
    {w : E[d] → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x) (s : ℝ) {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (K : Compacts (E[d])) :
    ∃ (L : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (f : 𝓓'R[d]) (χ : 𝓓^{⊤}_{K}(E[d], ℝ)),
      weightedBesovENorm φ₀ w s p q f ≠ ∞ →
      |f (TestFunction.ofSupportedIn (subset_univ _) χ)| ≤
        C * (weightedBesovENorm φ₀ w s p q f).toReal *
          ContDiffMapSupportedIn.supSeminorm ℝ (E[d]) ℝ ⊤ K (L + 1) χ := by
  set L := Nat.ceil (max 0 (-s))
  have hLs : 0 < ((L + 1 : ℕ) : ℝ) + s := by
    have : -s ≤ (L : ℝ) := (le_max_right 0 (-s)).trans (Nat.le_ceil _); push_cast; linarith
  obtain ⟨ψ₀, ψ, hψ_vm, -, -, hrep, -⟩ := TestFunction.exists_localReproducingFormula L hφ₀
  let ψBlock : ℕ → 𝓓R[d] := fun j ↦ if j = 0 then ψ₀ else TestFunction.dyadicRescale j ψ
  obtain ⟨R₀, hR₀⟩ := ψ₀.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  obtain ⟨R₁, hR₁⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  obtain ⟨R₂, hR₂⟩ := K.isCompact.isBounded.subset_closedBall 0
  set R := max (max R₀ R₁) 0; set RK := max R₂ 0; set B := closedBall (0 : E[d]) (R + RK)
  have hψ₀R : tsupport (ψ₀ : E[d] → ℝ) ⊆ closedBall 0 R :=
    hR₀.trans (closedBall_subset_closedBall ((le_max_left R₀ R₁).trans (le_max_left _ 0)))
  have hψR : tsupport (ψ : E[d] → ℝ) ⊆ closedBall 0 R :=
    hR₁.trans (closedBall_subset_closedBall ((le_max_right R₀ R₁).trans (le_max_left _ 0)))
  have hKRK : (K : Set (E[d])) ⊆ closedBall 0 RK :=
    hR₂.trans (closedBall_subset_closedBall (le_max_left R₂ 0))
  obtain ⟨y₀, -, hy₀_min⟩ := (isCompact_closedBall (0 : E[d]) (R + RK)).exists_isMinOn
    ⟨0, mem_closedBall_self (by linarith [le_max_right (max R₀ R₁) 0, le_max_right R₂ 0])⟩
    hw_cont.continuousOn
  set m := w y₀; have hm_pos : 0 < m := hw_pos y₀; set p' := p.conjExponent
  have hholder : ENNReal.HolderConjugate p p' := ENNReal.HolderConjugate.conjExponent hp
  have hp'_ge1 : 1 ≤ p' := ENNReal.inv_le_one.mp (le_add_self.trans hholder.inv_add_inv_eq_one.le)
  set C₀ := ∫ y, |ψ₀ y|; set C₁ := ((L + 1).factorial : ℝ)⁻¹ * R ^ (L + 1) * (∫ y, |ψ y|)
  have hC₀_nn : 0 ≤ C₀ := integral_nonneg fun _ ↦ abs_nonneg _
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg (mul_nonneg (by positivity)
    (pow_nonneg (le_max_right _ _) _)) (integral_nonneg fun _ ↦ abs_nonneg _)
  set r : ℝ := (2 : ℝ) ^ (-(((L + 1 : ℕ) : ℝ) + s)); have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set S := C₀ + C₁ * (1 - r)⁻¹; set Vp := max 1 (volume.real B)
  have hS_nn : 0 ≤ S := by have : 0 < 1 - r := sub_pos.mpr hr_lt1; positivity
  set C := m ^ (-(1 / p.toReal)) * Vp * S
  refine ⟨L, C, by positivity, fun f χ hf_fin ↦ ?_⟩
  set χT : 𝓓R[d] := TestFunction.ofSupportedIn (subset_univ _) χ
  set Nχ := ContDiffMapSupportedIn.supSeminorm ℝ (E[d]) ℝ ⊤ K (L + 1) χ
  have hNχ_nn : 0 ≤ Nχ := apply_nonneg _ χ; set Mf := (weightedBesovENorm φ₀ w s p q f).toReal
  have hχ_bound (i : ℕ) (hi : i ≤ L + 1) (z : E[d]) : ‖iteratedFDeriv ℝ i (χT : E[d] → ℝ) z‖ ≤ Nχ :=
    (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm ℝ (by simp)).trans
      (Seminorm.le_def.mp (Finset.le_sup (f := ContDiffMapSupportedIn.seminorm ℝ (E[d]) ℝ ⊤ K)
        (Finset.mem_Iic.mpr hi)) χ)
  have hterm_est (j : ℕ) :
      |∫ x, testConv (TestFunction.conv (TestFunction.rychkovBlock φ₀ j) (ψBlock j)) f x * χT x| ≤
        m ^ (-(1 / p.toReal)) * Vp * Mf * Nχ * (if j = 0 then C₀ else C₁ * r ^ j) := by
    rw [show ∫ x, testConv (TestFunction.conv (TestFunction.rychkovBlock φ₀ j) (ψBlock j)) f x *
          χT x = ∫ x, testConv (TestFunction.rychkovBlock φ₀ j) f x *
            TestFunction.conv (TestFunction.reflect (ψBlock j)) χT x by
          rw [ofFun_testConv_apply, ofFun_testConv_apply, TestFunction.reflect_conv,
            TestFunction.conv_assoc]]
    set g := TestFunction.conv (TestFunction.reflect (ψBlock j)) χT
    have hg_supp : tsupport (g : E[d] → ℝ) ⊆ B := (TestFunction.tsupport_conv_subset _ _).trans
      fun z ⟨u, hu, v, hv, hzv⟩ ↦ hzv ▸ mem_closedBall_zero_iff.mpr ((norm_add_le u v).trans
        (add_le_add (by
          rw [TestFunction.tsupport_reflect, Set.mem_neg] at hu; rw [← norm_neg]
          rcases eq_or_ne j 0 with rfl | hj0
          · exact mem_closedBall_zero_iff.mp (hψ₀R (by simpa [ψBlock] using hu))
          · exact mem_closedBall_zero_iff.mp
              (TestFunction.tsupport_dyadicRescale_subset_closedBall j
                hψR (by simpa [ψBlock, hj0] using hu)))
          (mem_closedBall_zero_iff.mp (hKRK (closure_minimal (fun y hy ↦ by
            by_contra hyK; exact hy (χ.zero_on_compl hyK)) K.isCompact.isClosed hv)))))
    set Bj := (if j = 0 then C₀ else C₁ * (2 : ℝ) ^ (-((L + 1 : ℕ) : ℝ) * (j : ℝ))) * Nχ
    have hBj_nn : 0 ≤ Bj := by dsimp only [Bj]; split_ifs <;> positivity
    have hg_pt (x : E[d]) : |g x| ≤ Bj := by
      rcases eq_or_ne j 0 with rfl | hj0
      · simp only [Bj, ↓reduceIte, g, ψBlock, TestFunction.conv_apply_eq_integral,
          TestFunction.reflect_apply, ← Real.norm_eq_abs]
        calc ‖∫ t, ψ₀ (-t) * χT (x - t)‖ ≤ ∫ t, |ψ₀ (-t)| * Nχ := norm_integral_le_of_norm_le
              (((ψ₀.continuous.comp continuous_neg).abs.integrable_of_hasCompactSupport
                (ψ₀.hasCompactSupport.comp_homeomorph (Homeomorph.neg _)).norm).mul_const Nχ)
              (ae_of_all _ fun t ↦ by
                rw [Real.norm_eq_abs, abs_mul]
                exact mul_le_mul_of_nonneg_left (by
                  have h0 := hχ_bound 0 (Nat.zero_le _) (x - t)
                  rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0) (abs_nonneg _))
          _ = C₀ * Nχ := by rw [integral_mul_const, integral_neg_eq_self (fun t ↦ |ψ₀ t|) volume]
      · simp only [Bj, hj0, ↓reduceIte, g, ψBlock]
        exact conv_reflect_dyadicRescale_bound hψ_vm hψR (hχ_bound (L + 1) le_rfl) j x
    set F := testConv (TestFunction.rychkovBlock φ₀ j) f
    have hFp_le := eLpNorm_indicator_closedBall_le_weightedVolume hw_cont hw_pos hp
      isClosed_closedBall hm_pos (fun _ hx ↦ hy₀_min hx) (continuous_testConv _ f) (F := F)
    have hg_Lp' := eLpNorm_le_of_support_closedBall g.continuous hBj_nn hg_supp hg_pt hp'_ge1
    have hF_term : eLpNorm F p (weightedVolume w) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * s)) * ENNReal.ofReal Mf :=
      (by rw [weightedBesovTerm_def, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← Real.rpow_add two_pos, neg_mul, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one,
          one_mul] :
        eLpNorm F p (weightedVolume w) = ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * s)) *
          weightedBesovTerm φ₀ w s p f j).trans_le <| (ENNReal.ofReal_toReal hf_fin) ▸
            mul_le_mul_right (weightedBesovTerm_le_weightedBesovENorm φ₀ w s p
              (zero_lt_one.trans_le hq) f j) _
    have hFp_bound : eLpNorm (B.indicator F) p volume ≤ ENNReal.ofReal (m ^ (-(1 / p.toReal))) *
        (ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * s)) * ENNReal.ofReal Mf) := hFp_le.trans (by gcongr)
    have htriple : ENNReal.HolderTriple p p' 1 := ⟨by rw [hholder.inv_add_inv_eq_one, inv_one]⟩
    have hfg_meas : AEStronglyMeasurable (fun x ↦ B.indicator F x * g x) volume :=
      ((continuous_testConv _ f).aestronglyMeasurable.indicator
        isClosed_closedBall.measurableSet).mul g.continuous.aestronglyMeasurable
    have hL1 : ENNReal.ofReal |∫ x, F x * g x| ≤ ENNReal.ofReal (m ^ (-(1 / p.toReal)) * Vp *
        Mf * Nχ * (if j = 0 then C₀ else C₁ * r ^ j)) :=
      ((Real.eNorm_eq_ofReal_abs _).symm.trans_le (eNorm_integral_le_lintegral_eNorm _)).trans <|
      (by rw [eLpNorm_one_eq_lintegral_eNorm hfg_meas]; refine lintegral_congr fun x ↦ ?_
          by_cases hx : x ∈ B; · simp [Set.indicator_of_mem hx]
          · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hg_supp h)] :
        _ = eLpNorm (fun x ↦ B.indicator F x * g x) 1 volume).trans_le <|
      (eLpNorm_le_eLpNorm_mul_eLpNorm_of_pos (p := p) (q := p') (fun a b : ℝ ↦ a * b) 1
        continuous_mul (Filter.Eventually.of_forall fun _ ↦ by simp) zero_lt_one).trans <|
      (by simp only [ENNReal.coe_one, one_mul]; gcongr : _ ≤ ENNReal.ofReal (m ^ (-(1 / p.toReal)))
        * (ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * s)) * ENNReal.ofReal Mf) *
        ENNReal.ofReal (Vp * Bj)).trans_eq <| by
        rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(j : ℝ) * s)),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hm_pos.le _),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; rcases eq_or_ne j 0 with rfl | hj0
        · simp only [↓reduceIte, Bj, CharP.cast_eq_zero, neg_zero, zero_mul, Real.rpow_zero,
            one_mul]; ring
        · simp only [hj0, ↓reduceIte, Bj, r]; rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
          have h2 : (2 : ℝ) ^ (-(((L + 1 : ℕ) : ℝ) + s) * (j : ℝ)) =
              (2 : ℝ) ^ (-(j : ℝ) * s) * (2 : ℝ) ^ (-((L + 1 : ℕ) : ℝ) * (j : ℝ)) := by
            rw [← Real.rpow_add two_pos]; congr 1; ring
          rw [h2]; ring
    have hj_nn : 0 ≤ (if j = 0 then C₀ else C₁ * r ^ j) := by split_ifs <;> positivity
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hL1
  refine le_of_tendsto (continuous_abs.continuousAt.tendsto.comp (hrep f χT))
    (eventually_atTop.mpr ⟨0, fun N _ ↦ ?_⟩)
  have hsum_le : ∑ j ∈ Finset.range (N + 1), (if j = 0 then C₀ else C₁ * r ^ j) ≤ S := by
    rw [Finset.sum_range_succ']; simp only [↓reduceIte, Nat.succ_ne_zero]; rw [add_comm]
    dsimp only [S]; gcongr; rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((by rw [Finset.sum_range_succ']; linarith [pow_zero r] :
      ∑ k ∈ Finset.range N, r ^ (k + 1) ≤ ∑ k ∈ Finset.range (N + 1), r ^ k).trans ?_) hC₁_nn
    rw [geom_sum_eq hr_lt1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, ← one_div]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le (N + 1)])
      (sub_pos.mpr hr_lt1).le
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm_est j)).trans <|
    (Finset.mul_sum ..).symm.trans_le <|
      (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by dsimp only [C]; ring)

/-- **Completeness of weighted Besov spaces.** For `φ₀` with `∫ φ₀ ≠ 0`, continuous strictly
positive `w`, `1 ≤ p ≤ ∞`, and `1 ≤ q ≤ ∞`, every Cauchy sequence in `weightedBesovENorm`
converges in `weightedBesovENorm` to a unique distribution `g`, preserving `MemWeightedBesov`. -/
theorem exists_tendsto_weightedBesovENorm_of_cauchy {φ₀ : 𝓓R[d]} (hφ₀ : ∫ x, φ₀ x ≠ 0)
    {w : E[d] → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x) (s : ℝ) {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {f : ℕ → 𝓓'R[d]}
    (hf_cauchy : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      weightedBesovENorm φ₀ w s p q (f m - f n) < ε) :
    ∃ g : 𝓓'R[d], Tendsto (fun n ↦ weightedBesovENorm φ₀ w s p q (f n - g)) atTop (𝓝 0) ∧
      ((∀ n, MemWeightedBesov φ₀ w s p q (f n)) → MemWeightedBesov φ₀ w s p q g) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp; have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hpair_cauchy (χ : 𝓓R[d]) : CauchySeq (fun n ↦ f n χ) := by
    let K : Compacts (E[d]) := ⟨tsupport χ, χ.hasCompactSupport⟩
    let χK : 𝓓^{⊤}_{K}(E[d], ℝ) :=
      ContDiffMapSupportedIn.of_support_subset χ.contDiff subset_closure
    have hχK : TestFunction.ofSupportedIn (subset_univ _) χK = χ := by ext x; rfl
    obtain ⟨L, C, hC_nn, hbound⟩ :=
      exists_dist_pairing_le_weightedBesovENorm hφ₀ hw_cont hw_pos s hp hq K
    set Nχ := ContDiffMapSupportedIn.supSeminorm ℝ (E[d]) ℝ ⊤ K (L + 1) χK
    have hNχ_nn : 0 ≤ Nχ := apply_nonneg _ χK; rw [Metric.cauchySeq_iff]; intro ε hε
    set δ := ε / (C * Nχ + 1); have hδ_pos : 0 < δ := div_pos hε (by positivity)
    obtain ⟨N, hN⟩ := hf_cauchy (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ_pos)
    refine ⟨N, fun m hm n hn ↦ ?_⟩; have hlt := hN m hm n hn
    have hfin : weightedBesovENorm φ₀ w s p q (f m - f n) ≠ ∞ :=
      (hlt.trans ENNReal.ofReal_lt_top).ne
    have hreal : (weightedBesovENorm φ₀ w s p q (f m - f n)).toReal < δ := by
      have h1 := (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hlt
      rwa [ENNReal.toReal_ofReal hδ_pos.le] at h1
    rw [Real.dist_eq, show f m χ - f n χ =
      (f m - f n) (TestFunction.ofSupportedIn (subset_univ _) χK) by rw [hχK]; rfl]
    refine (hbound (f m - f n) χK hfin).trans_lt ?_
    have h1 := mul_le_mul_of_nonneg_left hreal.le (mul_nonneg hC_nn hNχ_nn)
    have h2 : (C * Nχ + 1) * δ = ε := mul_div_cancel₀ ε (by positivity)
    nlinarith
  choose gFun hg_lim using fun χ ↦ cauchySeq_tendsto_of_complete (hpair_cauchy χ)
  have hg_add (χ₁ χ₂ : 𝓓R[d]) : gFun (χ₁ + χ₂) = gFun χ₁ + gFun χ₂ :=
    tendsto_nhds_unique (hg_lim (χ₁ + χ₂)) (by simpa [map_add] using (hg_lim χ₁).add (hg_lim χ₂))
  have hg_smul (c : ℝ) (χ : 𝓓R[d]) : gFun (c • χ) = c • gFun χ :=
    tendsto_nhds_unique (hg_lim (c • χ))
      (by simpa [map_smul] using (tendsto_const_nhds (x := c)).smul (hg_lim χ))
  have hg_cont (K : Compacts (E[d])) (hK : (K : Set (E[d])) ⊆ (⊤ : Opens (E[d]))) :
      Continuous (gFun ∘ TestFunction.ofSupportedIn hK) := by
    obtain ⟨L, C, hC_nn, hbound⟩ :=
      exists_dist_pairing_le_weightedBesovENorm hφ₀ hw_cont hw_pos s hp hq K
    obtain ⟨N₀, hN₀⟩ := hf_cauchy 1 one_pos
    let Φ : 𝓓^{⊤}_{K}(E[d], ℝ) → 𝓓R[d] := TestFunction.ofSupportedIn hK
    let diffCLM : 𝓓^{⊤}_{K}(E[d], ℝ) →L[ℝ] ℝ := ContDiffMapSupportedIn.mkCLMtoNormedSpace ℝ
      (fun χK ↦ gFun (Φ χK) - f N₀ (Φ χK))
      (fun χ₁ χ₂ ↦ by
        change gFun (Φ χ₁ + Φ χ₂) - f N₀ (Φ χ₁ + Φ χ₂) = _; rw [hg_add, map_add]; ring)
      (fun c χK ↦ by
        change gFun (c • Φ χK) - f N₀ (c • Φ χK) = _
        rw [hg_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring)
      ⟨Finset.Iic (L + 1), C, hC_nn, fun χK ↦ by
        change |gFun (Φ χK) - f N₀ (Φ χK)| ≤
          C * ContDiffMapSupportedIn.supSeminorm ℝ (E[d]) ℝ ⊤ K (L + 1) χK
        refine le_of_tendsto (continuous_abs.continuousAt.tendsto.comp
          ((hg_lim (Φ χK)).sub (tendsto_const_nhds (x := f N₀ (Φ χK)))))
          (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
        have hlt := hN₀ n hn N₀ le_rfl
        have hle1 : (weightedBesovENorm φ₀ w s p q (f n - f N₀)).toReal ≤ 1 := by
          simpa using ENNReal.toReal_mono ENNReal.one_ne_top hlt.le
        exact (hbound (f n - f N₀) χK (hlt.trans ENNReal.one_lt_top).ne).trans
          (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC_nn hle1) (apply_nonneg _ χK))⟩
    rw [show (gFun ∘ Φ) = fun χK ↦ diffCLM χK + f N₀ (Φ χK) by
      ext χK; simp [diffCLM, ContDiffMapSupportedIn.mkCLMtoNormedSpace]]
    exact diffCLM.continuous.add ((f N₀).continuous.comp (TestFunction.continuous_ofSupportedIn hK))
  let g : 𝓓'R[d] := TestFunction.mkCLM ℝ gFun hg_add hg_smul hg_cont
  have hconv_tendsto (n j : ℕ) (x : E[d]) :
      Tendsto (fun m ↦ ‖testConv (TestFunction.rychkovBlock φ₀ j) (f n - f m) x‖ₑ) atTop
        (𝓝 ‖testConv (TestFunction.rychkovBlock φ₀ j) (f n - g) x‖ₑ) :=
    continuous_eNorm.continuousAt.tendsto.comp <| by
      simp only [testConv_apply]; exact tendsto_const_nhds.sub (hg_lim _)
  have hfatou (n N : ℕ) (δ : ℝ≥0∞)
      (hmn : ∀ m ≥ N, weightedBesovENorm φ₀ w s p q (f n - f m) ≤ δ) :
      weightedBesovENorm φ₀ w s p q (f n - g) ≤ δ := by
    have hterm_liminf (j : ℕ) : weightedBesovTerm φ₀ w s p (f n - g) j ≤
        liminf (fun m ↦ weightedBesovTerm φ₀ w s p (f n - f m) j) atTop := by
      rcases eq_or_ne p ∞ with rfl | hp_top
      · simp only [weightedBesovTerm_def,
          eLpNorm_weightedVolume_top_eq hw_cont.measurable.aemeasurable hw_pos,
          eLpNorm_exponent_top (continuous_testConv _ _).aestronglyMeasurable]
        refine (mul_le_mul_right (eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun x ↦
          ((hconv_tendsto n j x).liminf_eq).symm.trans_le (liminf_le_liminf (.of_forall fun m ↦ ?_)
            (by isBoundedDefault) (by isBoundedDefault)))) _).trans
          (ennreal_const_mul_liminf_le (ENNReal.ofReal_pos.mpr (by positivity)).ne'
            ENNReal.ofReal_ne_top _)
        let H := testConv (TestFunction.rychkovBlock φ₀ j) (f n - f m)
        have hzero : volume {y | eLpNormEssSup H volume < ‖H y‖ₑ} = 0 := by
          simpa only [not_not] using ae_iff.mp
            ((ae_le_eLpNormEssSup (μ := volume) (f := H)).mono fun _ hy ↦ not_lt.mpr hy)
        by_contra! hlt
        exact ((isOpen_lt continuous_const (continuous_testConv _ _).eNorm).measure_pos volume
          ⟨x, hlt⟩).ne' hzero
      · have hpr := ENNReal.toReal_pos hp0.ne' hp_top
        rw [weightedBesovTerm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0.ne' hp_top
          (continuous_testConv _ _).aestronglyMeasurable]
        have hfatou_int : ∫⁻ x, ‖testConv (TestFunction.rychkovBlock φ₀ j) (f n - g) x‖ₑ ^ p.toReal
              ∂weightedVolume w ≤ liminf (fun m ↦ ∫⁻ x,
                ‖testConv (TestFunction.rychkovBlock φ₀ j) (f n - f m) x‖ₑ ^ p.toReal
                ∂weightedVolume w) atTop :=
          (lintegral_congr fun x ↦ ((ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
            (hconv_tendsto n j x)).liminf_eq).symm).trans_le <| lintegral_liminf_le fun _ ↦
              ((continuous_testConv _ _).eNorm.measurable).pow_const p.toReal
        refine ((mul_le_mul_right (ENNReal.rpow_le_rpow hfatou_int (by positivity)) _).trans
          (mul_le_mul_right (ennreal_rpow_liminf_le (by positivity) _) _)).trans <|
          (ennreal_const_mul_liminf_le (ENNReal.ofReal_pos.mpr (by positivity)).ne'
            ENNReal.ofReal_ne_top _).trans_eq ?_
        congr 1; funext m; rw [weightedBesovTerm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal
          hp0.ne' hp_top (continuous_testConv _ _).aestronglyMeasurable]
    rcases eq_or_ne q ∞ with rfl | hq_top
    · rw [weightedBesovENorm_top]
      exact iSup_le fun j ↦ (hterm_liminf j).trans <| liminf_le_of_frequently_le'
        (Filter.Eventually.frequently (eventually_atTop.mpr ⟨N, fun m hm ↦
          (weightedBesovTerm_le_weightedBesovENorm φ₀ w s p hq0 (f n - f m) j).trans (hmn m hm)⟩))
    · have hqr := ENNReal.toReal_pos hq0.ne' hq_top
      rw [weightedBesovENorm_of_ne_zero_ne_top _ _ _ _ hq0.ne' hq_top]
      have htsum_le : ∑' j : ℕ, weightedBesovTerm φ₀ w s p (f n - g) j ^ q.toReal ≤ δ ^ q.toReal :=
        ((tsum_le_tsum fun j ↦ (ENNReal.rpow_le_rpow (hterm_liminf j) hqr.le).trans
          (ennreal_rpow_liminf_le hqr _)).trans_eq (lintegral_count _).symm).trans <|
          (lintegral_liminf_le fun _ ↦ measurable_of_countable _).trans <|
            liminf_le_of_frequently_le' (Filter.Eventually.frequently (eventually_atTop.mpr
              ⟨N, fun m hm ↦ by
                rw [lintegral_count]
                exact (by rw [weightedBesovENorm_of_ne_zero_ne_top _ _ _ _ hq0.ne' hq_top,
                    ← ENNReal.rpow_mul, one_div_mul_cancel hqr.ne', ENNReal.rpow_one] :
                  ∑' j : ℕ, weightedBesovTerm φ₀ w s p (f n - f m) j ^ q.toReal =
                    weightedBesovENorm φ₀ w s p q (f n - f m) ^ q.toReal).trans_le
                  (ENNReal.rpow_le_rpow (hmn m hm) hqr.le)⟩))
      exact (ENNReal.rpow_le_rpow htsum_le (by positivity)).trans_eq <| by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hqr.ne', ENNReal.rpow_one]
  refine ⟨g, ENNReal.tendsto_atTop_zero.mpr fun ε hε ↦ ?_, fun hmem ↦ ?_⟩
  · obtain ⟨N, hN⟩ := hf_cauchy ε hε
    exact ⟨N, fun n hn ↦ hfatou n N ε fun m hm ↦ (hN n hn m hm).le⟩
  · obtain ⟨N, hN⟩ := hf_cauchy 1 one_pos
    have hdiff := hfatou N N 1 fun m hm ↦ (hN N le_rfl m hm).le
    rw [memWeightedBesov_iff, show g = f N - (f N - g) by abel]
    exact (weightedBesovENorm_sub_le φ₀ w s hp hq (f N) (f N - g)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hmem N, hdiff.trans_lt ENNReal.one_lt_top⟩)
end Completeness

/-! ### Bundled Banach space `WeightedBesovSpace` -/
/-- The bundled weighted Besov space `B^{s, w}_{p, q}(φ₀)` realized as distributions in `𝓓'(⊤, ℝ)`
with finite extended weighted Besov norm. -/
structure WeightedBesovSpace {d : ℕ} (φ₀ : 𝓓R[d]) (w : E[d] → ℝ) (s : ℝ) (p q : ℝ≥0∞) where
  /-- The underlying distribution in `𝓓'(⊤, ℝ)`. -/
  toDistr : 𝓓'R[d]
  /-- Finiteness of the extended weighted Besov norm. -/
  memWeightedBesov' : MemWeightedBesov φ₀ w s p q toDistr
namespace WeightedBesovSpace
section Algebraic
variable {d : ℕ} {φ₀ : 𝓓R[d]} {w : E[d] → ℝ} {s : ℝ} {p q : ℝ≥0∞}
/-- Two elements of `WeightedBesovSpace` coincide iff their underlying distributions coincide. -/
@[ext] theorem ext {f g : WeightedBesovSpace φ₀ w s p q} (h : f.toDistr = g.toDistr) : f = g := by
  cases f; cases g; congr
/-- Every element of `WeightedBesovSpace` satisfies `MemWeightedBesov`. -/
theorem memWeightedBesov (f : WeightedBesovSpace φ₀ w s p q) :
    MemWeightedBesov φ₀ w s p q f.toDistr := f.memWeightedBesov'
/-- Zero distribution in `WeightedBesovSpace`. -/
instance instZero : Zero (WeightedBesovSpace φ₀ w s p q) := ⟨⟨0, by simp [memWeightedBesov_iff]⟩⟩
/-- Negation on `WeightedBesovSpace`. -/
instance instNeg : Neg (WeightedBesovSpace φ₀ w s p q) :=
  ⟨fun f ↦ ⟨-f.toDistr, by simpa [memWeightedBesov_iff] using f.memWeightedBesov⟩⟩
@[simp, grind =] theorem toDistr_zero : (0 : WeightedBesovSpace φ₀ w s p q).toDistr = 0 := rfl
@[simp, grind =] theorem toDistr_neg (f : WeightedBesovSpace φ₀ w s p q) :
    (-f).toDistr = -f.toDistr := rfl
end Algebraic
section SMul
variable {d : ℕ} {φ₀ : 𝓓R[d]} {w : E[d] → ℝ} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ q)]
/-- Real scalar multiplication on `WeightedBesovSpace` for `1 ≤ q`. -/
instance instSMulReal : SMul ℝ (WeightedBesovSpace φ₀ w s p q) :=
  ⟨fun c f ↦ ⟨c • f.toDistr, by
    rw [memWeightedBesov_iff,
      weightedBesovENorm_smul φ₀ w s p (zero_lt_one.trans_le Fact.out) c f.toDistr]
    exact ENNReal.mul_lt_top eNorm_lt_top f.memWeightedBesov⟩⟩
/-- Natural-number scalar multiplication on `WeightedBesovSpace`. -/
instance instSMulNat : SMul ℕ (WeightedBesovSpace φ₀ w s p q) := ⟨fun n f ↦ (n : ℝ) • f⟩
/-- Integer scalar multiplication on `WeightedBesovSpace`. -/
instance instSMulInt : SMul ℤ (WeightedBesovSpace φ₀ w s p q) := ⟨fun n f ↦ (n : ℝ) • f⟩
@[simp, grind =] theorem toDistr_smul (c : ℝ) (f : WeightedBesovSpace φ₀ w s p q) :
    (c • f).toDistr = c • f.toDistr := rfl
@[simp, grind =] theorem toDistr_nsmul (n : ℕ) (f : WeightedBesovSpace φ₀ w s p q) :
    (n • f).toDistr = n • f.toDistr := Nat.cast_smul_eq_nsmul ℝ n f.toDistr
@[simp, grind =] theorem toDistr_zsmul (n : ℤ) (f : WeightedBesovSpace φ₀ w s p q) :
    (n • f).toDistr = n • f.toDistr := Int.cast_smul_eq_zsmul ℝ n f.toDistr
end SMul
section NormedGroup
variable {d : ℕ} {φ₀ : 𝓓R[d]} {w : E[d] → ℝ} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
/-- Addition on `WeightedBesovSpace` for `1 ≤ p` and `1 ≤ q`. -/
instance instAdd : Add (WeightedBesovSpace φ₀ w s p q) :=
  ⟨fun f g ↦ ⟨f.toDistr + g.toDistr,
    (weightedBesovENorm_add_le φ₀ w s Fact.out Fact.out f.toDistr g.toDistr).trans_lt
      (ENNReal.add_lt_top.mpr ⟨f.memWeightedBesov, g.memWeightedBesov⟩)⟩⟩
/-- Subtraction on `WeightedBesovSpace` for `1 ≤ p` and `1 ≤ q`. -/
instance instSub : Sub (WeightedBesovSpace φ₀ w s p q) :=
  ⟨fun f g ↦ ⟨f.toDistr - g.toDistr,
    (weightedBesovENorm_sub_le φ₀ w s Fact.out Fact.out f.toDistr g.toDistr).trans_lt
      (ENNReal.add_lt_top.mpr ⟨f.memWeightedBesov, g.memWeightedBesov⟩)⟩⟩
@[simp, grind =] theorem toDistr_add (f g : WeightedBesovSpace φ₀ w s p q) :
    (f + g).toDistr = f.toDistr + g.toDistr := rfl
@[simp, grind =] theorem toDistr_sub (f g : WeightedBesovSpace φ₀ w s p q) :
    (f - g).toDistr = f.toDistr - g.toDistr := rfl
/-- Additive commutative group structure on `WeightedBesovSpace`. -/
instance instAddCommGroup : AddCommGroup (WeightedBesovSpace φ₀ w s p q) :=
  Function.Injective.addCommGroup toDistr (fun _ _ ↦ ext) toDistr_zero toDistr_add
    toDistr_neg toDistr_sub (fun f n ↦ toDistr_nsmul n f) (fun f n ↦ toDistr_zsmul n f)
/-- Real vector space structure on `WeightedBesovSpace`. -/
instance instModule : Module ℝ (WeightedBesovSpace φ₀ w s p q) :=
  Function.Injective.module ℝ
    ({ toFun := toDistr, map_zero' := toDistr_zero, map_add' := toDistr_add } :
      WeightedBesovSpace φ₀ w s p q →+ 𝓓'R[d]) (fun _ _ ↦ ext) toDistr_smul
end NormedGroup
section BanachSpace
variable {d : ℕ} {φ₀ : 𝓓R[d]} {w : E[d] → ℝ} {s : ℝ} {p q : ℝ≥0∞}
  [Fact (∫ x, φ₀ x ≠ 0)] [Fact (AEMeasurable w volume)] [Fact (∀ x, 0 < w x)]
  [Fact (1 ≤ p)] [Fact (1 ≤ q)]
/-- Normed additive commutative group structure on `WeightedBesovSpace`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (WeightedBesovSpace φ₀ w s p q) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun f ↦ (weightedBesovENorm φ₀ w s p q f.toDistr).toReal
      map_zero' := by simp
      add_le' := fun f g ↦ by
        rw [toDistr_add, ← ENNReal.toReal_add f.memWeightedBesov.ne g.memWeightedBesov.ne]
        exact ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨f.memWeightedBesov.ne, g.memWeightedBesov.ne⟩)
          (weightedBesovENorm_add_le φ₀ w s Fact.out Fact.out f.toDistr g.toDistr)
      neg' := fun f ↦ by simp
      eq_zero_of_map_eq_zero' := fun f hf ↦ ext <|
        eq_zero_of_weightedBesovENorm_eq_zero Fact.out Fact.out Fact.out
          (zero_lt_one.trans_le Fact.out) (zero_lt_one.trans_le Fact.out)
          (((ENNReal.toReal_eq_zero_iff _).mp hf).resolve_right f.memWeightedBesov.ne) }
/-- Definitional expansion of the norm on `WeightedBesovSpace`. -/
theorem norm_def (f : WeightedBesovSpace φ₀ w s p q) :
    ‖f‖ = (weightedBesovENorm φ₀ w s p q f.toDistr).toReal := rfl
@[simp, grind =] theorem enorm_eq (f : WeightedBesovSpace φ₀ w s p q) :
    ‖f‖ₑ = weightedBesovENorm φ₀ w s p q f.toDistr := by
  rw [← ofReal_norm, norm_def, ENNReal.ofReal_toReal f.memWeightedBesov.ne]
/-- Real normed vector space structure on `WeightedBesovSpace`. -/
instance instNormedSpace : NormedSpace ℝ (WeightedBesovSpace φ₀ w s p q) where
  toModule := inferInstance
  norm_smul_le c f := by
    rw [norm_def, toDistr_smul,
      weightedBesovENorm_smul φ₀ w s p (zero_lt_one.trans_le Fact.out) c f.toDistr,
      ENNReal.toReal_mul, norm_def, toReal_eNorm]
/-- Banach-space completeness of `WeightedBesovSpace` when `w` is continuous. -/
instance instCompleteSpace [Fact (Continuous w)] :
    CompleteSpace (WeightedBesovSpace φ₀ w s p q) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hwcauchy : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      weightedBesovENorm φ₀ w s p q ((u m).toDistr - (u n).toDistr) < ε := by
    intro ε hε; rcases eq_or_ne ε ∞ with rfl | hε_top
    · exact ⟨0, fun m _ n _ ↦ (u m - u n).memWeightedBesov⟩
    · obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε.toReal (ENNReal.toReal_pos hε.ne' hε_top)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hlt : ‖u m - u n‖ < ε.toReal := by simpa [dist_eq_norm] using hN m hm n hn
      rw [norm_def, toDistr_sub] at hlt
      exact (ENNReal.toReal_lt_toReal (u m - u n).memWeightedBesov.ne hε_top).mp hlt
  obtain ⟨g, hlim, hmem⟩ := exists_tendsto_weightedBesovENorm_of_cauchy
    Fact.out Fact.out Fact.out s Fact.out Fact.out hwcauchy
  refine ⟨⟨g, hmem fun n ↦ (u n).memWeightedBesov⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp hlim) (ENNReal.ofReal (ε / 2))
    (ENNReal.ofReal_pos.mpr (half_pos hε))
  exact ⟨N, fun n hn ↦ by
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN n hn)
    rw [ENNReal.toReal_ofReal (half_pos hε).le] at hreal
    rw [dist_eq_norm, norm_def]; exact lt_of_le_of_lt hreal (half_lt_self hε)⟩
end BanachSpace
end WeightedBesovSpace
/-! ### Norm equivalence across admissible Rychkov kernels -/
section NormEquiv
variable {d : ℕ}
private theorem exists_weightedBesovENorm_le_of_reproducing_young {L₁ : ℕ} {φ₀ ψ₀ : 𝓓R[d]}
    (hφ₀ : TestFunction.IsRychkovKernel L₁ φ₀) (hψ₀ : ∫ x, ψ₀ x ≠ 0)
    {s₁ s₂ : ℝ} (hs₁ : s₁ < (L₁ + 1 : ℕ)) {r : ℝ≥0∞} (hr : 1 ≤ r)
    (hs_eq : s₂ = s₁ + (d : ℝ) * (1 - r.toReal⁻¹)) {W : Type*} (w₁ w₂ : W → E[d] → ℝ)
    (p₁ p₂ q : W → ℝ≥0∞) (hp₁ : ∀ i, 1 ≤ p₁ i) (hp₁_top : ∀ i, p₁ i ≠ ∞) (hq : ∀ i, 1 ≤ q i)
    (B : ℝ → ℝ) (hB_pos : ∀ K > 0, 0 < B K)
    (hconv_bound : ∀ (K : ℝ), 0 < K → ∀ (i : W) (φ g : E[d] → ℝ),
      AEStronglyMeasurable φ volume → AEStronglyMeasurable g volume → (∀ x, K ≤ ‖x‖ → φ x = 0) →
      eLpNorm (φ ⋆[mul ℝ ℝ, volume] g) (p₁ i) (weightedVolume (w₁ i)) ≤
        ENNReal.ofReal (B K) * eLpNorm φ r volume * eLpNorm g (p₂ i) (weightedVolume (w₂ i))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : W) (f : 𝓓'R[d]),
      weightedBesovENorm φ₀ (w₁ i) s₁ (p₁ i) (q i) f ≤
        ENNReal.ofReal C * weightedBesovENorm ψ₀ (w₂ i) s₂ (p₂ i) (q i) f := by
  set L := Nat.ceil (max 0 (-s₂))
  have hLs_pos : 0 < ((L + 1 : ℕ) : ℝ) + s₂ := by
    have : -s₂ ≤ (L : ℝ) := (le_max_right 0 (-s₂)).trans (Nat.le_ceil _); push_cast; linarith
  obtain ⟨η₀, η, hη_vm, -, -, -, hrep_pt⟩ := TestFunction.exists_localReproducingFormula L hψ₀
  let ηBlock : ℕ → 𝓓R[d] := fun ℓ ↦ if ℓ = 0 then η₀ else TestFunction.dyadicRescale ℓ η
  obtain ⟨K, M, hK_pos, hM_pos, hsupp, hdec_le, hdec_ge⟩ :=
    exists_conv_rychkovBlock_support_and_decay (ψ₀ := η₀) hφ₀ hη_vm hr
  set γ := min (((L₁ + 1 : ℕ) : ℝ) - s₁) (((L + 1 : ℕ) : ℝ) + s₂)
  have hγ_pos : 0 < γ := lt_min (sub_pos.mpr hs₁) hLs_pos
  have hLr_decay (j ℓ : ℕ) : ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s₁ - (ℓ : ℝ) * s₂)) *
        eLpNorm (TestFunction.conv (TestFunction.rychkovBlock φ₀ j) (ηBlock ℓ) : E[d] → ℝ)
          r volume ≤ ENNReal.ofReal (M * (2 : ℝ) ^ (-γ * |((j : ℤ) - (ℓ : ℤ) : ℝ)|)) := by
    have hcombine (k₀ diff : ℕ) (σ₁ σ₂ : ℝ) (hγσ : γ ≤ σ₁ - σ₂) (hd : (j : ℝ) * s₁ - (ℓ : ℝ) * s₂ +
          (d * k₀ : ℝ) * (1 - r.toReal⁻¹) + (-σ₁) * (diff : ℝ) = -((σ₁ - σ₂) * (diff : ℝ)))
        (habs : |((j : ℤ) - (ℓ : ℤ) : ℝ)| = (diff : ℝ))
        (hdec : eLpNorm (TestFunction.conv (TestFunction.rychkovBlock φ₀ j) (ηBlock ℓ) : E[d] → ℝ)
          r volume ≤ ENNReal.ofReal (M * (2 : ℝ) ^ ((d * k₀ : ℝ) * (1 - r.toReal⁻¹)) *
            (2 : ℝ) ^ (-σ₁ * (diff : ℝ)))) :
        ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s₁ - (ℓ : ℝ) * s₂)) *
          eLpNorm (TestFunction.conv (TestFunction.rychkovBlock φ₀ j) (ηBlock ℓ) : E[d] → ℝ)
            r volume ≤ ENNReal.ofReal (M * (2 : ℝ) ^ (-γ * |((j : ℤ) - (ℓ : ℤ) : ℝ)|)) := by
      refine (mul_le_mul_right hdec _).trans <| (by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
        rw [show (2 : ℝ) ^ ((j : ℝ) * s₁ - (ℓ : ℝ) * s₂) * (M * (2 : ℝ) ^ ((d * k₀ : ℝ) *
              (1 - r.toReal⁻¹)) * (2 : ℝ) ^ (-σ₁ * (diff : ℝ))) = M * ((2 : ℝ) ^ ((j : ℝ) * s₁ -
              (ℓ : ℝ) * s₂) * (2 : ℝ) ^ ((d * k₀ : ℝ) * (1 - r.toReal⁻¹)) *
              (2 : ℝ) ^ (-σ₁ * (diff : ℝ))) by ring,
          ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, hd] :
        _ = ENNReal.ofReal (M * (2 : ℝ) ^ (-((σ₁ - σ₂) * (diff : ℝ))))).trans_le <| by
          rw [habs]; exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by nlinarith [Nat.cast_nonneg (α := ℝ) diff])) hM_pos.le)
    rcases le_total ℓ j with hℓj | hjℓ
    · refine hcombine ℓ (j - ℓ) ((L₁ + 1 : ℕ) : ℝ) s₁ (min_le_left _ _) ?_ ?_ (hdec_le j ℓ hℓj)
      · rw [hs_eq, Nat.cast_sub hℓj]; ring
      · simp only [Int.cast_natCast]
        rw [Nat.cast_sub hℓj, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hℓj))]
    · refine hcombine j (ℓ - j) ((L + 1 : ℕ) : ℝ) (-s₂) ?_ ?_ ?_ (hdec_ge j ℓ hjℓ)
      · exact (min_le_right (((L₁ + 1 : ℕ) : ℝ) - s₁) (((L + 1 : ℕ) : ℝ) + s₂)).trans_eq
          (by push_cast; ring)
      · rw [hs_eq, Nat.cast_sub hjℓ]; ring
      · simp only [Int.cast_natCast]
        rw [← abs_neg, neg_sub, ← Nat.cast_sub hjℓ, abs_of_nonneg (Nat.cast_nonneg _)]
  set A := B K * M; have hA_pos : 0 < A := mul_pos (hB_pos K hK_pos) hM_pos
  have hr_lt1 : (2 : ℝ) ^ (-γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set C := A * (2 * (1 - (2 : ℝ) ^ (-γ))⁻¹)
  refine ⟨C, by have : 0 < 1 - (2 : ℝ) ^ (-γ) := sub_pos.mpr hr_lt1; positivity, fun i f ↦ ?_⟩
  let a : ℤ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (A * (2 : ℝ) ^ (-γ * |(k : ℝ)|))
  have ha_sum : ∑' k : ℤ, a k ≤ ENNReal.ofReal C := tsum_int_exp_decay_le hA_pos.le hγ_pos
  have hterm_le (j : ℕ) : weightedBesovTerm φ₀ (w₁ i) s₁ (p₁ i) f j ≤
      ∑' ℓ : ℕ, a ((j : ℤ) - (ℓ : ℤ)) * weightedBesovTerm ψ₀ (w₂ i) s₂ (p₂ i) f ℓ := by
    rw [weightedBesovTerm_def]
    refine ((mul_le_mul_right (eLpNorm_testConv_le_tsum_of_reproducing (hp₁ i) (hp₁_top i) f j
      (fun x ↦ hrep_pt f (TestFunction.rychkovBlock φ₀ j) x) (w := w₁ i)) _).trans_eq
        ENNReal.tsum_mul_left.symm).trans (tsum_le_tsum fun ℓ ↦ ?_)
    have hconv := hconv_bound K hK_pos i
      (TestFunction.conv (TestFunction.rychkovBlock φ₀ j) (ηBlock ℓ) : E[d] → ℝ)
      (testConv (TestFunction.rychkovBlock ψ₀ ℓ) f)
      (TestFunction.conv _ _).continuous.aestronglyMeasurable
      (continuous_testConv _ f).aestronglyMeasurable (hsupp j ℓ)
    have h2eq : ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s₁)) =
        ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s₁ - (ℓ : ℝ) * s₂)) *
          ENNReal.ofReal ((2 : ℝ) ^ ((ℓ : ℝ) * s₂)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]; congr 2; ring
    refine (mul_le_mul_right hconv _).trans <| (by rw [h2eq, weightedBesovTerm_def]; ring :
      _ = ENNReal.ofReal (B K) * (ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s₁ - (ℓ : ℝ) * s₂)) *
            eLpNorm (TestFunction.conv (TestFunction.rychkovBlock φ₀ j) (ηBlock ℓ) : E[d] → ℝ)
              r volume) * weightedBesovTerm ψ₀ (w₂ i) s₂ (p₂ i) f ℓ).trans_le <|
      (mul_le_mul_left (mul_le_mul_right (hLr_decay j ℓ) _) _).trans_eq (by
        simp only [a, A, Int.cast_sub, Int.cast_natCast]
        rw [← ENNReal.ofReal_mul (hB_pos K hK_pos).le, mul_assoc])
  rw [weightedBesovENorm_eq_eLpNorm_count, weightedBesovENorm_eq_eLpNorm_count]
  exact (ellq_le_of_le_tsum_sub (hq i) hterm_le).trans (by gcongr)

private theorem exists_weightedBesovENorm_equiv_of_reproducing {L₁ L₂ : ℕ} {φ₀ ψ₀ : 𝓓R[d]}
    (hφ₀ : TestFunction.IsRychkovKernel L₁ φ₀) (hψ₀ : TestFunction.IsRychkovKernel L₂ ψ₀)
    {s : ℝ} (hs₁ : s < (L₁ + 1 : ℕ)) (hs₂ : s < (L₂ + 1 : ℕ)) {W : Type*} (w : W → E[d] → ℝ)
    (p q : W → ℝ≥0∞) (hp : ∀ i, 1 ≤ p i) (hp_top : ∀ i, p i ≠ ∞) (hq : ∀ i, 1 ≤ q i)
    (B : ℝ → ℝ) (hB_pos : ∀ K > 0, 0 < B K)
    (hconv : ∀ (K : ℝ), 0 < K → ∀ (i : W) (φ g : E[d] → ℝ),
      AEStronglyMeasurable φ volume → AEStronglyMeasurable g volume → (∀ x, K ≤ ‖x‖ → φ x = 0) →
      eLpNorm (φ ⋆[mul ℝ ℝ, volume] g) (p i) (weightedVolume (w i)) ≤
        ENNReal.ofReal (B K) * eLpNorm φ 1 volume * eLpNorm g (p i) (weightedVolume (w i))) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (i : W) (f : 𝓓'R[d]),
      ENNReal.ofReal c * weightedBesovENorm ψ₀ (w i) s (p i) (q i) f ≤
          weightedBesovENorm φ₀ (w i) s (p i) (q i) f ∧
        weightedBesovENorm φ₀ (w i) s (p i) (q i) f ≤
          ENNReal.ofReal C * weightedBesovENorm ψ₀ (w i) s (p i) (q i) f := by
  obtain ⟨C₁, hC₁, hle₁⟩ := exists_weightedBesovENorm_le_of_reproducing_young
    hφ₀ (TestFunction.isRychkovKernel_iff.mp hψ₀).1 (s₂ := s) hs₁ (r := 1) le_rfl (by simp)
    w w p p q hp hp_top hq B hB_pos hconv
  obtain ⟨C₂, hC₂, hle₂⟩ := exists_weightedBesovENorm_le_of_reproducing_young
    hψ₀ (TestFunction.isRychkovKernel_iff.mp hφ₀).1 (s₂ := s) hs₂ (r := 1) le_rfl (by simp)
    w w p p q hp hp_top hq B hB_pos hconv
  refine ⟨C₂⁻¹, C₁, inv_pos.mpr hC₂, hC₁, fun i f ↦ ⟨?_, hle₁ i f⟩⟩
  exact (mul_le_mul_right (hle₂ i f) _).trans_eq <| by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hC₂).le,
      inv_mul_cancel₀ hC₂.ne', ENNReal.ofReal_one, one_mul]

/-- **Norm equivalence across admissible Rychkov kernels for exponential weights.**
For Rychkov kernels `φ₀` of order `L₁` and `ψ₀` of order `L₂`, smoothness `s < min(L₁ + 1, L₂ + 1)`,
and `0 ≤ μ_star`, the weighted Besov norms `weightedBesovENorm φ₀ (expWeight μ) s p q` and
`weightedBesovENorm ψ₀ (expWeight μ) s p q` are uniformly equivalent for all `0 ≤ μ ≤ μ_star`,
`1 ≤ p < ∞`, `1 ≤ q ≤ ∞`, and all distributions `f`. -/
theorem exists_weightedBesovENorm_expWeight_equiv {L₁ L₂ : ℕ} {φ₀ ψ₀ : 𝓓R[d]}
    (hφ₀ : TestFunction.IsRychkovKernel L₁ φ₀) (hψ₀ : TestFunction.IsRychkovKernel L₂ ψ₀)
    {s : ℝ} (hs₁ : s < (L₁ + 1 : ℕ)) (hs₂ : s < (L₂ + 1 : ℕ))
    {μ_star : ℝ} (hμ_star : 0 ≤ μ_star) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (μ : ℝ), 0 ≤ μ → μ ≤ μ_star →
      ∀ (p q : ℝ≥0∞), 1 ≤ p → p ≠ ∞ → 1 ≤ q → ∀ (f : 𝓓'R[d]),
        ENNReal.ofReal c * weightedBesovENorm ψ₀ (expWeight μ) s p q f ≤
            weightedBesovENorm φ₀ (expWeight μ) s p q f ∧
          weightedBesovENorm φ₀ (expWeight μ) s p q f ≤
            ENNReal.ofReal C * weightedBesovENorm ψ₀ (expWeight μ) s p q f := by
  let W := {t : ℝ × ℝ≥0∞ × ℝ≥0∞ // 0 ≤ t.1 ∧ t.1 ≤ μ_star ∧ 1 ≤ t.2.1 ∧ t.2.1 ≠ ∞ ∧ 1 ≤ t.2.2}
  obtain ⟨c, C, hc, hC, h⟩ := exists_weightedBesovENorm_equiv_of_reproducing hφ₀ hψ₀ hs₁ hs₂
    (fun i : W ↦ expWeight i.1.1) (fun i : W ↦ i.1.2.1) (fun i : W ↦ i.1.2.2)
    (fun i ↦ i.2.2.2.1) (fun i ↦ i.2.2.2.2.1) (fun i ↦ i.2.2.2.2.2)
    (fun K ↦ Real.exp (μ_star * K)) (fun _ _ ↦ Real.exp_pos _)
    (fun K hK i φ g hφ hg hsupp ↦ by
      have hexp_le : Real.exp (μ_star * K / i.1.2.1.toReal) ≤ Real.exp (μ_star * K) :=
        Real.exp_le_exp.mpr (div_le_self (mul_nonneg hμ_star hK.le)
          (by simpa using ENNReal.toReal_mono i.2.2.2.2.1 i.2.2.2.1))
      exact (eLpNorm_convolution_expWeight_le i.2.2.2.1 i.2.2.2.2.1 i.2.1 i.2.2.1 hφ hg hsupp).trans
        (by gcongr))
  exact ⟨c, C, hc, hC, fun μ hμ hμle p q hp hp_top hq f ↦ h ⟨(μ, p, q), hμ, hμle, hp, hp_top, hq⟩ f⟩

/-- **Norm equivalence across admissible Rychkov kernels for polynomial weights.**
For Rychkov kernels `φ₀` of order `L₁` and `ψ₀` of order `L₂`, and smoothness
`s < min(L₁ + 1, L₂ + 1)`, the polynomial-weighted Besov norms for `φ₀` and `ψ₀` with weight
`rychkovPolyWeight d` are uniformly equivalent for all `1 ≤ p < ∞`, `1 ≤ q ≤ ∞`, and all `f`. -/
theorem exists_weightedBesovENorm_rychkovPolyWeight_equiv {L₁ L₂ : ℕ} {φ₀ ψ₀ : 𝓓R[d]}
    (hφ₀ : TestFunction.IsRychkovKernel L₁ φ₀) (hψ₀ : TestFunction.IsRychkovKernel L₂ ψ₀)
    {s : ℝ} (hs₁ : s < (L₁ + 1 : ℕ)) (hs₂ : s < (L₂ + 1 : ℕ)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (p q : ℝ≥0∞), 1 ≤ p → p ≠ ∞ → 1 ≤ q → ∀ (f : 𝓓'R[d]),
      ENNReal.ofReal c * weightedBesovENorm ψ₀ (rychkovPolyWeight d) s p q f ≤
          weightedBesovENorm φ₀ (rychkovPolyWeight d) s p q f ∧
        weightedBesovENorm φ₀ (rychkovPolyWeight d) s p q f ≤
          ENNReal.ofReal C * weightedBesovENorm ψ₀ (rychkovPolyWeight d) s p q f := by
  let W := {t : ℝ≥0∞ × ℝ≥0∞ // 1 ≤ t.1 ∧ t.1 ≠ ∞ ∧ 1 ≤ t.2}
  obtain ⟨c, C, hc, hC, h⟩ := exists_weightedBesovENorm_equiv_of_reproducing hφ₀ hψ₀ hs₁ hs₂
    (fun _ : W ↦ rychkovPolyWeight d) (fun i : W ↦ i.1.1) (fun i : W ↦ i.1.2)
    (fun i ↦ i.2.1) (fun i ↦ i.2.2.1) (fun i ↦ i.2.2.2)
    (fun K ↦ (2 : ℝ) ^ d * (1 + K ^ (d + 1))) (fun K hK ↦ by positivity)
    (fun K hK i φ g hφ hg hsupp ↦ by
      have hp_ge1 : 1 ≤ i.1.1.toReal := by simpa using ENNReal.toReal_mono i.2.2.1 i.2.1
      have hPpow : ((2 : ℝ) ^ d * (1 + K ^ (d + 1))) ^ (1 / i.1.1.toReal) ≤
          (2 : ℝ) ^ d * (1 + K ^ (d + 1)) :=
        (Real.rpow_le_rpow_of_exponent_le (by
          nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := d), pow_nonneg hK.le (d + 1)])
          (div_le_one_of_le₀ hp_ge1 (zero_lt_one.trans_le hp_ge1).le)).trans_eq (Real.rpow_one _)
      exact (eLpNorm_convolution_rychkovPolyWeight_le_of_support
        i.2.1 i.2.2.1 hK.le hφ hg hsupp).trans (by gcongr))
  exact ⟨c, C, hc, hC, fun p q hp hp_top hq f ↦ h ⟨(p, q), hp, hp_top, hq⟩ f⟩
end NormEquiv
/-! ### Weight change, interpolation, and Besov embedding -/
section Properties
variable {d : ℕ}
/-- **Exponential-to-polynomial weight change.** For `0 < μ ≤ μ_star`, `1 ≤ p < ∞`, `1 ≤ q ≤ ∞`,
and `s : ℝ`, the exponential-weighted Besov norm is bounded by the polynomial-weighted Besov norm
with explicit constant `(2 * (μ_star ^ (d + 1) + (d + 1)!)) ^ (1 / p) * μ ^ (-(d + 1) / p)`. -/
theorem weightedBesovENorm_expWeight_le_rychkovPolyWeight (φ₀ : 𝓓R[d]) {μ μ_star : ℝ}
    (hμ : 0 < μ) (hμle : μ ≤ μ_star) (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hq : 1 ≤ q) (f : 𝓓'R[d]) :
    weightedBesovENorm φ₀ (expWeight μ) s p q f ≤
      ENNReal.ofReal ((2 * (μ_star ^ (d + 1) + ((d + 1).factorial : ℝ))) ^ (1 / p.toReal) *
          μ ^ (-((d + 1 : ℕ) : ℝ) / p.toReal)) *
        weightedBesovENorm φ₀ (rychkovPolyWeight d) s p q f := by
  have hp_pos := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  have hμ_star : 0 ≤ μ_star := hμ.le.trans hμle
  refine (weightedBesovENorm_mono_weight φ₀ (by positivity)
    (fun x ↦ expWeight_le_rychkovPolyWeight_mul hμ hμle x) s p
    (zero_lt_one.trans_le hq) f).trans_eq ?_
  congr 2; rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hμ.le, mul_one_div]

/-- **Interpolation inequality for weighted Besov norms.** For any spatial weight `w`,
`θ ∈ [0, 1]`, `1 ≤ p, p₀, p₁ < ∞`, `1 ≤ q, q₀, q₁ ≤ ∞` satisfying
`s = (1 - θ) * s₀ + θ * s₁`, `p.toReal⁻¹ = (1 - θ) * p₀.toReal⁻¹ + θ * p₁.toReal⁻¹`, and
`q.toReal⁻¹ = (1 - θ) * q₀.toReal⁻¹ + θ * q₁.toReal⁻¹`, we have
`‖f‖_{B^{s, w}_{p, q}} ≤ ‖f‖_{B^{s₀, w}_{p₀, q₀}} ^ (1 - θ) * ‖f‖_{B^{s₁, w}_{p₁, q₁}} ^ θ`. -/
theorem weightedBesovENorm_interpol_le (φ₀ : 𝓓R[d]) (w : E[d] → ℝ)
    {s s₀ s₁ θ : ℝ} {p p₀ p₁ q q₀ q₁ : ℝ≥0∞} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hp : 1 ≤ p) (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁)
    (hp_top : p ≠ ∞) (hp₀_top : p₀ ≠ ∞) (hp₁_top : p₁ ≠ ∞)
    (hq : 1 ≤ q) (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁) (hs : s = (1 - θ) * s₀ + θ * s₁)
    (hp_inv : p.toReal⁻¹ = (1 - θ) * p₀.toReal⁻¹ + θ * p₁.toReal⁻¹)
    (hq_inv : q.toReal⁻¹ = (1 - θ) * q₀.toReal⁻¹ + θ * q₁.toReal⁻¹) (f : 𝓓'R[d]) :
    weightedBesovENorm φ₀ w s p q f ≤
      weightedBesovENorm φ₀ w s₀ p₀ q₀ f ^ (1 - θ) *
        weightedBesovENorm φ₀ w s₁ p₁ q₁ f ^ θ := by
  have hθ0 : 0 ≤ θ := hθ.1; have h1θ0 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
  have hterm (j : ℕ) : weightedBesovTerm φ₀ w s p f j ≤
      weightedBesovTerm φ₀ w s₀ p₀ f j ^ (1 - θ) * weightedBesovTerm φ₀ w s₁ p₁ f j ^ θ := by
    rw [weightedBesovTerm_def, weightedBesovTerm_def, weightedBesovTerm_def,
      ENNReal.mul_rpow_of_nonneg _ _ h1θ0, ENNReal.mul_rpow_of_nonneg _ _ hθ0]
    have h2 : ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) =
        ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s₀)) ^ (1 - θ) *
          ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s₁)) ^ θ := by
      rw [ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_mul two_pos.le,
        ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]; congr 2; rw [hs]; ring
    rw [h2]; exact (mul_le_mul_right (eLpNorm_weightedVolume_interpol_le (w := w) hp₀ hp₁ hp hp₀_top
      hp₁_top hp_top hθ hp_inv _) _).trans_eq (by ring)
  have hinv_enn (r : ℝ≥0∞) (hr : 1 ≤ r) : r⁻¹ = ENNReal.ofReal r.toReal⁻¹ := by
    rcases eq_or_ne r ∞ with rfl | hr_top; · simp
    · rw [ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos (zero_lt_one.trans_le hr).ne' hr_top),
        ENNReal.ofReal_toReal hr_top]
  have hq_enn : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹ := by
    rw [hinv_enn q hq, hinv_enn q₀ hq₀, hinv_enn q₁ hq₁, hq_inv,
      ENNReal.ofReal_add (mul_nonneg h1θ0 (inv_nonneg.mpr ENNReal.toReal_nonneg))
        (mul_nonneg hθ0 (inv_nonneg.mpr ENNReal.toReal_nonneg)),
      ENNReal.ofReal_mul h1θ0, ENNReal.ofReal_mul hθ0]
  rcases hθ.1.eq_or_lt with rfl | hθ_pos
  · rw [sub_zero, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_zero, zero_mul, add_zero,
      inv_inj] at hq_enn
    rw [hq_enn, sub_zero, ENNReal.rpow_one, ENNReal.rpow_zero, mul_one,
      weightedBesovENorm_eq_eLpNorm_count, weightedBesovENorm_eq_eLpNorm_count]
    exact eLpNorm_mono_eNorm (Measurable.aestronglyMeasurable (measurable_of_countable _))
      fun j ↦ by simpa [eNorm_eq_self] using hterm j
  · rcases hθ.2.eq_or_lt with rfl | hθ_lt1
    · rw [sub_self, ENNReal.ofReal_zero, zero_mul, zero_add, ENNReal.ofReal_one, one_mul,
        inv_inj] at hq_enn
      rw [hq_enn, sub_self, ENNReal.rpow_zero, ENNReal.rpow_one, one_mul,
        weightedBesovENorm_eq_eLpNorm_count, weightedBesovENorm_eq_eLpNorm_count]
      exact eLpNorm_mono_eNorm (Measurable.aestronglyMeasurable (measurable_of_countable _))
        fun j ↦ by simpa [eNorm_eq_self] using hterm j
    · have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt1
      have hr₀ : q₀ / ENNReal.ofReal (1 - θ) * ENNReal.ofReal (1 - θ) = q₀ :=
        ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr h1θ_pos).ne' ENNReal.ofReal_ne_top
      have hr₁ : q₁ / ENNReal.ofReal θ * ENNReal.ofReal θ = q₁ :=
        ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hθ_pos).ne' ENNReal.ofReal_ne_top
      have htriple : ENNReal.HolderTriple (q₀ / ENNReal.ofReal (1 - θ))
          (q₁ / ENNReal.ofReal θ) q := ⟨by
        rw [hq_enn, ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top)
            (Or.inl (ENNReal.ofReal_pos.mpr h1θ_pos).ne'),
          ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top)
            (Or.inl (ENNReal.ofReal_pos.mpr hθ_pos).ne'), div_eq_mul_inv, div_eq_mul_inv]⟩
      rw [weightedBesovENorm_eq_eLpNorm_count, weightedBesovENorm_eq_eLpNorm_count,
        weightedBesovENorm_eq_eLpNorm_count]
      refine (eLpNorm_mono_eNorm (Measurable.aestronglyMeasurable (measurable_of_countable _))
        (g := (fun j ↦ weightedBesovTerm φ₀ w s₀ p₀ f j ^ (1 - θ)) *
          (fun j ↦ weightedBesovTerm φ₀ w s₁ p₁ f j ^ θ))
        fun j ↦ by simpa [eNorm_eq_self] using hterm j).trans <|
        (eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal (p := q₀ / ENNReal.ofReal (1 - θ))
          (q := q₁ / ENNReal.ofReal θ) (Measurable.aestronglyMeasurable (measurable_of_countable _))
          (Measurable.aestronglyMeasurable (measurable_of_countable _))).trans_eq ?_
      have h0 := eLpNorm_eNorm_rpow (weightedBesovTerm φ₀ w s₀ p₀ f)
        (Measurable.aestronglyMeasurable (measurable_of_countable _)) h1θ_pos
        (p := q₀ / ENNReal.ofReal (1 - θ)) (μ := Measure.count)
      have h1 := eLpNorm_eNorm_rpow (weightedBesovTerm φ₀ w s₁ p₁ f)
        (Measurable.aestronglyMeasurable (measurable_of_countable _)) hθ_pos
        (p := q₁ / ENNReal.ofReal θ) (μ := Measure.count)
      simp only [eNorm_eq_self, hr₀, hr₁] at h0 h1; rw [h0, h1]
/-- **Weighted Besov embedding.** For a Rychkov admissible kernel `φ₀` of order `L`,
`1 < p < p' < ∞`, `κ' < L + 1`, `κ = κ' + d * (p⁻¹ - p'⁻¹)`, and `0 ≤ μ_star`, there exists
`C > 0` such that for all `0 ≤ μ`, `μ' ≤ μ_star` with `μ' = (p' / p) * μ` and all distributions
`f`, `‖f‖_{B^{κ', μ'}_{p', ∞}(φ₀)} ≤ C * ‖f‖_{B^{κ, μ}_{p, ∞}(φ₀)}`. -/
theorem exists_weightedBesovENorm_embed_le {L : ℕ} {φ₀ : 𝓓R[d]}
    (hφ₀ : TestFunction.IsRychkovKernel L φ₀) {p p' : ℝ≥0∞} (hp : 1 < p) (hpp' : p < p')
    (hp'_top : p' ≠ ∞) {κ κ' : ℝ} (hκ'L : κ' < (L + 1 : ℕ))
    (hκ_eq : κ = κ' + (d : ℝ) * (p.toReal⁻¹ - p'.toReal⁻¹)) {μ_star : ℝ} (hμ_star : 0 ≤ μ_star) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ μ' : ℝ), 0 ≤ μ → μ' ≤ μ_star → μ' = (p'.toReal / p.toReal) * μ →
      ∀ (f : 𝓓'R[d]), weightedBesovENorm φ₀ (expWeight μ') κ' p' ∞ f ≤
        ENNReal.ofReal C * weightedBesovENorm φ₀ (expWeight μ) κ p ∞ f := by
  have hp_top : p ≠ ∞ := (hpp'.trans_le le_top).ne; have hp1 : 1 ≤ p := hp.le
  have hp'1 : 1 ≤ p' := (hp.trans hpp').le
  have hp_r : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp
  have hp'_r : p.toReal < p'.toReal := (ENNReal.toReal_lt_toReal hp_top hp'_top).mpr hpp'
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_r
  have hp'_pos : 0 < p'.toReal := hp_pos.trans hp'_r
  set r_inv := 1 - (p.toReal⁻¹ - p'.toReal⁻¹)
  have hr_inv_pos : 0 < r_inv := by linarith [inv_lt_one_of_one_lt₀ hp_r, inv_pos.mpr hp'_pos]
  set r : ℝ≥0∞ := ENNReal.ofReal r_inv⁻¹
  have hr1 : 1 ≤ r := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((one_le_inv₀ hr_inv_pos).mpr
      (by linarith [inv_strictAnti₀ hp_pos hp'_r]))
  have h1r : 1 - r.toReal⁻¹ = p.toReal⁻¹ - p'.toReal⁻¹ := by
    rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hr_inv_pos.le), inv_inv]; dsimp only [r_inv]; ring
  have hyoung : r⁻¹ + p⁻¹ = 1 + p'⁻¹ := by
    rw [show r⁻¹ = ENNReal.ofReal r_inv by rw [show r = ENNReal.ofReal r_inv⁻¹ from rfl,
          ← ENNReal.ofReal_inv_of_pos (inv_pos.mpr hr_inv_pos), inv_inv],
        show p⁻¹ = ENNReal.ofReal p.toReal⁻¹ by
          rw [ENNReal.ofReal_inv_of_pos hp_pos, ENNReal.ofReal_toReal hp_top],
        show p'⁻¹ = ENNReal.ofReal p'.toReal⁻¹ by
          rw [ENNReal.ofReal_inv_of_pos hp'_pos, ENNReal.ofReal_toReal hp'_top],
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_add hr_inv_pos.le (inv_nonneg.mpr hp_pos.le),
        ← ENNReal.ofReal_add zero_le_one (inv_nonneg.mpr hp'_pos.le)]
    congr 1; dsimp only [r_inv]; ring
  let W := {t : ℝ × ℝ // 0 ≤ t.1 ∧ t.2 ≤ μ_star ∧ t.2 = (p'.toReal / p.toReal) * t.1}
  obtain ⟨C, hC_pos, hle⟩ := exists_weightedBesovENorm_le_of_reproducing_young
    hφ₀ (TestFunction.isRychkovKernel_iff.mp hφ₀).1 (s₂ := κ) hκ'L hr1 (by rw [h1r]; exact hκ_eq)
    (fun i : W ↦ expWeight i.1.2) (fun i : W ↦ expWeight i.1.1) (fun _ : W ↦ p')
    (fun _ : W ↦ p) (fun _ : W ↦ ∞) (fun _ ↦ hp'1) (fun _ ↦ hp'_top) (fun _ ↦ le_top)
    (fun K ↦ Real.exp (μ_star * K)) (fun _ _ ↦ Real.exp_pos _)
    (fun K hK i φ g hφ hg hsupp ↦ by
      have hμ'_nn : 0 ≤ i.1.2 := by rw [i.2.2.2]; have := i.2.1; positivity
      have hμ_ratio : i.1.2 / p'.toReal = i.1.1 / p.toReal := by
        rw [i.2.2.2]; field_simp [hp'_pos.ne', hp_pos.ne']
      have hexp_le : Real.exp (μ_star * K / p'.toReal) ≤ Real.exp (μ_star * K) :=
        Real.exp_le_exp.mpr (div_le_self (mul_nonneg hμ_star hK.le) (by linarith))
      exact (eLpNorm_convolution_expWeight_le_young hr1 hp1 hp'1 hp_top hp'_top hyoung hμ'_nn
        i.2.2.1 hμ_ratio hφ hg hsupp).trans (by gcongr))
  exact ⟨C, hC_pos, fun μ μ' hμ hμ'le hμ'_eq f ↦ hle ⟨(μ, μ'), hμ, hμ'le, hμ'_eq⟩ f⟩
end Properties
end Distribution
/-! ### Positive and negative nontriviality witnesses -/
namespace TestFunction
variable {d : ℕ}
private theorem memWeightedBesov_of_le_volume {L : ℕ}
    {φ₀ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)} (hφ₀ : IsRychkovKernel L φ₀)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ∀ x, w x ≤ 1)
    {s : ℝ} (hs : s < (L + 1 : ℕ)) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    Distribution.MemWeightedBesov φ₀ w s p q
      (Distribution.ofFun (⊤ : Opens (EuclideanSpace ℝ (Fin d))) χ volume ⊤) := by
  have hmeas_le : weightedVolume w ≤ volume := weightedVolume_def w ▸
    (withDensity_mono (Filter.Eventually.of_forall fun x ↦
      (ENNReal.ofReal_le_ofReal (hw x)).trans_eq ENNReal.ofReal_one)).trans_eq withDensity_one
  obtain ⟨C, hC_nn, hC⟩ := exists_eLpNorm_dyadicRescale_conv_le χ (rychkovDiff φ₀)
    (isRychkovKernel_iff.mp hφ₀).2
  have h0_fin : eLpNorm (conv φ₀ χ : EuclideanSpace ℝ (Fin d) → ℝ) p volume < ∞ :=
    ((conv φ₀ χ).continuous.memLp_of_hasCompactSupport
      (conv φ₀ χ).hasCompactSupport (p := p) (μ := volume)).eLpNorm_lt_top
  set r : ℝ := (2 : ℝ) ^ (-(((L + 1 : ℕ) : ℝ) - s)); have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hterm_bound (j : ℕ) : Distribution.weightedBesovTerm φ₀ w s p
        (Distribution.ofFun (⊤ : Opens (EuclideanSpace ℝ (Fin d))) χ volume ⊤) j ≤
        if j = 0 then eLpNorm (conv φ₀ χ : EuclideanSpace ℝ (Fin d) → ℝ) p volume
        else ENNReal.ofReal (C * r ^ j) := by
    rw [Distribution.weightedBesovTerm_def,
      Distribution.testConv_ofFun _ χ.continuous.locallyIntegrable]
    rcases eq_or_ne j 0 with rfl | hj0
    · simpa [← conv_def] using eLpNorm_mono_measure _ hmeas_le
    · simp only [hj0, ↓reduceIte]
      rw [show (rychkovBlock φ₀ j : EuclideanSpace ℝ (Fin d) → ℝ) ⋆[mul ℝ ℝ, volume]
          (χ : EuclideanSpace ℝ (Fin d) → ℝ) = (conv (dyadicRescale 0 χ)
            (dyadicRescale j (rychkovDiff φ₀)) : EuclideanSpace ℝ (Fin d) → ℝ) by
        rw [dyadicRescale_zero, conv_comm,
          show rychkovBlock φ₀ j = dyadicRescale j (rychkovDiff φ₀) by
            simp [rychkovBlock_def, hj0], conv_def]]
      have hdec := hC 0 j (Nat.zero_le j) p hp
      simp only [CharP.cast_eq_zero, mul_zero, zero_mul, Real.rpow_zero, mul_one,
        Nat.sub_zero] at hdec
      refine ((mul_le_mul_right (eLpNorm_mono_measure _ hmeas_le) _).trans
        (mul_le_mul_right hdec _)).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, mul_left_comm,
        ← Real.rpow_add two_pos]; congr 2; ring
  rw [Distribution.memWeightedBesov_iff]
  refine (Distribution.weightedBesovENorm_mono_q φ₀ w s p zero_lt_one hq _).trans_lt ?_
  rw [Distribution.weightedBesovENorm_of_ne_zero_ne_top _ _ _ _ one_ne_zero ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one, ENNReal.rpow_one, div_one]
  refine ((tsum_eq_add_tsum_ite (f := Distribution.weightedBesovTerm φ₀ w s p
      (Distribution.ofFun (⊤ : Opens (EuclideanSpace ℝ (Fin d))) χ volume ⊤)) 0).trans_le <|
    add_le_add (by simpa using hterm_bound 0) (tsum_le_tsum fun j ↦ by
      by_cases hj : j = 0; · simp [hj]
      · simpa [hj] using hterm_bound j)).trans_lt (ENNReal.add_lt_top.mpr ⟨h0_fin, ?_⟩)
  simp_rw [ENNReal.ofReal_mul hC_nn, ENNReal.ofReal_pow hr_pos.le, ENNReal.tsum_mul_left,
    ENNReal.tsum_geometric]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr
    (by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hr_lt1)))

/-- Positive witness: every test function `χ ∈ 𝓓(⊤, ℝ)` belongs to the exponential-weighted Besov
space `MemWeightedBesov φ₀ (expWeight μ) s p q` whenever `IsRychkovKernel L φ₀`, `0 ≤ μ`,
`s < L + 1`, `1 ≤ p`, and `1 ≤ q`. -/
theorem memWeightedBesov_expWeight {L : ℕ}
    {φ₀ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)} (hφ₀ : IsRychkovKernel L φ₀)
    {μ : ℝ} (hμ : 0 ≤ μ) {s : ℝ} (hs : s < (L + 1 : ℕ)) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    Distribution.MemWeightedBesov φ₀ (expWeight μ) s p q
      (Distribution.ofFun (⊤ : Opens (EuclideanSpace ℝ (Fin d))) χ volume ⊤) :=
  memWeightedBesov_of_le_volume hφ₀ (expWeight_le_one hμ) hs hp hq χ

/-- Positive witness: every test function `χ ∈ 𝓓(⊤, ℝ)` belongs to the polynomial-weighted Besov
space `MemWeightedBesov φ₀ (rychkovPolyWeight d) s p q` whenever `IsRychkovKernel L φ₀`,
`s < L + 1`, `1 ≤ p`, and `1 ≤ q`. -/
theorem memWeightedBesov_rychkovPolyWeight {L : ℕ}
    {φ₀ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)} (hφ₀ : IsRychkovKernel L φ₀)
    {s : ℝ} (hs : s < (L + 1 : ℕ)) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    Distribution.MemWeightedBesov φ₀ (rychkovPolyWeight d) s p q
      (Distribution.ofFun (⊤ : Opens (EuclideanSpace ℝ (Fin d))) χ volume ⊤) :=
  memWeightedBesov_of_le_volume hφ₀ (rychkovPolyWeight_le_one d) hs hp hq χ
end TestFunction

namespace Distribution
/-- Negative witness: on `EuclideanSpace ℝ (Fin 1)`, the constant distribution `1` does not belong
to the unweighted Besov space `MemWeightedBesov (stdRychkovKernel 1) (expWeight 0) 0 2 2`. -/
theorem not_memWeightedBesov_one :
    ¬ MemWeightedBesov (TestFunction.stdRychkovKernel 1) (expWeight 0) 0 2 2
      (ofFun (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) (fun _ ↦ (1 : ℝ)) volume ⊤) := by
  rw [memWeightedBesov_iff, not_lt, top_le_iff]
  refine le_antisymm le_top (le_trans ?_ (weightedBesovTerm_le_weightedBesovENorm
    (TestFunction.stdRychkovKernel 1) (expWeight 0) 0 2 (by norm_num : (0 : ℝ≥0∞) < 2) _ 0))
  rw [weightedBesovTerm_def, TestFunction.rychkovBlock_zero, CharP.cast_eq_zero, zero_mul,
    Real.rpow_zero, ENNReal.ofReal_one, one_mul,
    testConv_ofFun _ continuous_const.locallyIntegrable,
    show ((TestFunction.stdRychkovKernel 1 : EuclideanSpace ℝ (Fin 1) → ℝ) ⋆[mul ℝ ℝ, volume]
      fun _ ↦ (1 : ℝ)) = fun _ ↦ ∫ x, TestFunction.stdRychkovKernel 1 x by
        ext x; simp [convolution_def],
    show weightedVolume (expWeight (d := 1) 0) = volume by rw [weightedVolume_def]; simp,
    eLpNorm_const' (∫ x, TestFunction.stdRychkovKernel 1 x)
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ ∞)]
  have hvol_top : (volume : Measure (EuclideanSpace ℝ (Fin 1))) Set.univ = ∞ :=
    eq_top_iff.mpr <| le_of_forall_lt fun b hb ↦ by
      have hr : 0 < b.toReal + 1 := by linarith [ENNReal.toReal_nonneg (a := b)]
      have hcube := volume_apLocCube (d := 1) (fun _ ↦ (0 : ℝ)) hr.le; rw [pow_one] at hcube
      exact ((ENNReal.ofReal_toReal hb.ne).symm.trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith))).trans_le
        (hcube.symm.trans_le (measure_mono (subset_univ _)))
  rw [hvol_top, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / (2 : ℝ≥0∞).toReal)]
  exact (ENNReal.mul_top (eNorm_ne_zero.mpr (TestFunction.isRychkovKernel_iff.mp
    (TestFunction.isRychkovKernel_stdRychkovKernel 1)).1)).ge
end Distribution
end
